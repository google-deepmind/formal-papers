/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MellinTransform.Plancherel
public import PaperLib.NumberTheory.RiemannHypothesis.ConditionalBounds
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Critical-Line Zeta Ratio Estimates and Reciprocal Zeta Growth under RH

This module establishes the critical-line analytic ingredients needed for Báez-Duarte–Bagchi
Möbius mollification under `RiemannHypothesis`, proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Uniform critical-line ratio bound** (`RiemannHypothesis.exists_norm_riemannZeta_half_le`):
   using the local partial-fraction expansion of `logDeriv riemannZeta` (`ZetaLogDeriv`) and
   monotonicity along horizontal segments $\sigma \mapsto \log\|\zeta(\sigma + it)\| + K(t)\sigma$,
   for every $\varepsilon > 0$ there exist $\delta_0 \in (0, 1/4]$ and $C > 0$ such that
   $\|\zeta(\frac{1}{2} + it)\| \le C (1 + |t|)^\varepsilon \|\zeta(\frac{1}{2} + \delta + it)\|$
   uniformly for all $0 < \delta \le \delta_0$ and all $t \in \mathbb{R}$.
2. **$L^2$ convergence of the mollified ratio**
   (`RiemannHypothesis.exists_delta_memLp_and_tendsto_zetaRatioSubDiv_Lp`):
   since $\{t \in \mathbb{R} : \zeta(\frac{1}{2} + it) = 0\}$ is countable (hence Lebesgue-null),
   dominated convergence against $L^2(\mathbb{R}, \nu_{\mathrm{M}})$ shows that
   $(\zeta(\frac{1}{2} + it) / \zeta(\frac{1}{2} + \delta + it) - 1) / (\frac{1}{2} + it) \to 0$
   in `MeasureTheory.Lp ℂ 2 mellinVerticalMeasure` as $\delta \to 0^+$.
3. **Holomorphic reciprocal zeta and zero-order vertical growth** (`RiemannHypothesis.invZeta`):
   under `RiemannHypothesis`, `invZeta w := (w - 1) / riemannZeta₁ w` is holomorphic on
   $\mathrm{Re}(w) > \frac{1}{2}$, satisfies $\|\mathrm{invZeta}(w)\| \ll_{\sigma_0, \varepsilon}
   (1 + |\mathrm{Im}(w)|)^\varepsilon$ uniformly on $\mathrm{Re}(w) \ge \sigma_0 > \frac{1}{2}$,
   and satisfies $\zeta(1 + \delta)^{-1} \to 0$ as $\delta \to 0^+$.

## References

* Christopher Felder, *Forward operator monoids*, arXiv:2409.16489 (2024) (source licensed under
  CC BY 4.0).
-/

open Complex Filter Metric Real Set Topology MeasureTheory
open scoped InnerProductSpace

namespace RiemannHypothesis

private lemma half_add_im_ne_one {σ : ℝ} (hσ : σ < 1) (t : ℝ) :
    (σ : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
  have := congrArg Complex.re h
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, one_re] at this
  linarith

private lemma half_add_im_ne_zero {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    (σ : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
  have := congrArg Complex.re h
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, zero_re] at this
  linarith

private lemma integrable_one_add_abs_rpow_neg {p : ℝ} (hp : 1 < p) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-p)) volume := by
  simpa [Real.norm_eq_abs] using
    integrable_one_add_norm (E := ℝ) (μ := (volume : Measure ℝ)) (by simpa using hp)

private lemma quarter_one_add_abs_le_norm_half_add (t : ℝ) :
    (1 + |t|) / 4 ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ := by
  have hre : (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ := by
    have h1 := Complex.abs_re_le_norm ((1 / 2 : ℂ) + (t : ℂ) * I)
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using h1
  have him : |t| ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ := by
    have h1 := Complex.abs_im_le_norm ((1 / 2 : ℂ) + (t : ℂ) * I)
    simpa using h1
  linarith

private lemma re_logDeriv_riemannZeta_ge (hRH : RiemannHypothesis) {C₀ : ℝ}
    (hld : ∀ (t : ℝ) (s : ℂ),
      s ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) 3 → s ≠ 1 → riemannZeta s ≠ 0 →
      ‖logDeriv riemannZeta s + (s - 1)⁻¹ -
        ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4,
          (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)‖ ≤ C₀ * Real.log (|t| + 2))
    {u : ℝ} (hu_lo : 1 / 2 < u) (hu_hi : u ≤ 3 / 4) (t : ℝ) :
    -(4 + C₀ * Real.log (|t| + 2)) ≤ (logDeriv riemannZeta ((u : ℂ) + (t : ℂ) * I)).re := by
  set s : ℂ := (u : ℂ) + (t : ℂ) * I
  set S : Finset ℂ := RiemannZeta.zetaZerosInClosedBall ((2 : ℂ) + (t : ℂ) * I) 4
  have hs_ball : s ∈ closedBall ((2 : ℂ) + (t : ℂ) * I) 3 := by
    rw [mem_closedBall, dist_eq_norm, show s - ((2 : ℂ) + (t : ℂ) * I) = ((u - 2 : ℝ) : ℂ) by
      apply Complex.ext <;> simp [s]]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hs_ne1 : s ≠ 1 := half_add_im_ne_one (σ := u) (by linarith) t
  have hs_nz : riemannZeta s ≠ 0 :=
    _root_.riemannZeta_ne_zero_of_half_lt_re hRH (by simpa [s] using hu_lo) hs_ne1
  have hrem := hld t s hs_ball hs_ne1 hs_nz
  set R : ℂ := logDeriv riemannZeta s + (s - 1)⁻¹ -
    ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)
  have hR_re : -‖R‖ ≤ R.re := neg_le.mpr ((neg_le_abs R.re).trans (Complex.abs_re_le_norm R))
  have hR_bd : -(C₀ * Real.log (|t| + 2)) ≤ R.re := (neg_le_neg hrem).trans hR_re
  have hinv1_bd : -((s - 1)⁻¹).re ≥ -4 := by
    have hs1_ge : (1 / 4 : ℝ) ≤ ‖s - 1‖ := by
      have hre_s : (s - 1).re = u - 1 := by simp [s]
      have hre1 : (1 - u : ℝ) = |(s - 1).re| := by
        rw [hre_s, abs_of_nonpos (by linarith)]; ring
      calc (1 / 4 : ℝ) ≤ 1 - u := by linarith
        _ = |(s - 1).re| := hre1
        _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm (s - 1)
    have hnorm_inv : ‖(s - 1)⁻¹‖ ≤ 4 := by
      rw [norm_inv, inv_le_comm₀ (by positivity) (by positivity)]
      linarith
    have h1 : ((s - 1)⁻¹).re ≤ 4 :=
      (le_abs_self ((s - 1)⁻¹).re).trans ((Complex.abs_re_le_norm _).trans hnorm_inv)
    linarith
  have hsum_nonneg : 0 ≤ (∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun ρ hρ ↦ ?_
    have hζ₁0 : riemannZeta₁ ρ = 0 := (RiemannZeta.mem_zetaZerosInClosedBall.mp hρ).2
    have hρ_re : ρ.re ≤ 1 / 2 := by
      rcases RiemannZeta.re_le_neg_two_or_mem_Ioo_of_riemannZeta₁_eq_zero hζ₁0 with hle | hstrip
      · linarith
      · have hρ1 : ρ ≠ 1 := fun h1 ↦ by rw [h1] at hstrip; simp at hstrip
        have hζ0 : riemannZeta ρ = 0 := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mp hζ₁0
        have heq := (riemannHypothesis_iff_strip.mp hRH) ρ hstrip.1 hstrip.2 hζ0
        linarith
    have hdiff_re : 0 < (s - ρ).re := by simp only [s, sub_re, add_re, ofReal_re, mul_re,
      I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]; linarith
    rw [div_eq_mul_inv, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, Complex.inv_re]
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hdiff_re.le (Complex.normSq_nonneg _))
  have hEq : logDeriv riemannZeta s =
      R - (s - 1)⁻¹ + ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ) := by
    dsimp only [R]; ring
  rw [hEq, Complex.add_re, Complex.sub_re]
  linarith

private lemma hasDerivAt_log_norm_riemannZeta_add (hRH : RiemannHypothesis)
    {u : ℝ} (hu_lo : 1 / 2 < u) (hu_hi : u < 1) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.log ‖riemannZeta ((x : ℂ) + (t : ℂ) * I)‖)
      (logDeriv riemannZeta ((u : ℂ) + (t : ℂ) * I)).re u := by
  set s : ℂ := (u : ℂ) + (t : ℂ) * I
  set g : ℝ → ℂ := fun x ↦ riemannZeta ((x : ℂ) + (t : ℂ) * I)
  set d : ℂ := deriv riemannZeta s
  have hs_ne1 : s ≠ 1 := half_add_im_ne_one (σ := u) hu_hi t
  have hs_nz : g u ≠ 0 :=
    _root_.riemannZeta_ne_zero_of_half_lt_re hRH (by simpa [s] using hu_lo) hs_ne1
  have hg_complex : HasDerivAt (fun z : ℂ ↦ riemannZeta (z + (t : ℂ) * I)) d (u : ℂ) := by
    have h1 := ((differentiableAt_riemannZeta hs_ne1).hasDerivAt).comp (u : ℂ)
      ((hasDerivAt_id' (u : ℂ)).add_const ((t : ℂ) * I))
    dsimp only [d]
    simpa only [Function.comp_def, mul_one] using h1
  have hg : HasDerivAt g d u := hg_complex.comp_ofReal
  have hre : HasDerivAt (fun x : ℝ ↦ (g x).re) d.re u :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hg
  have him : HasDerivAt (fun x : ℝ ↦ (g x).im) d.im u :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hg
  have hnsq : HasDerivAt (fun x : ℝ ↦ (g x).re ^ 2 + (g x).im ^ 2)
      (2 * ((g u).re * d.re + (g u).im * d.im)) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (g x).re ^ 2) (2 * (g u).re ^ 1 * d.re) u := hre.pow 2
    have h2 : HasDerivAt (fun x : ℝ ↦ (g x).im ^ 2) (2 * (g u).im ^ 1 * d.im) u := him.pow 2
    simpa only [pow_one, mul_assoc] using (by
      convert h1.add h2 using 1; ring : HasDerivAt (fun x ↦ (g x).re ^ 2 + (g x).im ^ 2) _ u)
  have hnsq_eq : (fun x : ℝ ↦ (g x).re ^ 2 + (g x).im ^ 2) = fun x : ℝ ↦ ‖g x‖ ^ 2 := by
    ext x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [hnsq_eq] at hnsq
  have hlog_sq : HasDerivAt (fun x : ℝ ↦ Real.log (‖g x‖ ^ 2))
      ((2 * ((g u).re * d.re + (g u).im * d.im)) / ‖g u‖ ^ 2) u :=
    hnsq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hs_nz))
  have hhalf := hlog_sq.const_mul (1 / 2 : ℝ)
  have hfun_eq : (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log (‖g x‖ ^ 2)) =
      fun x : ℝ ↦ Real.log ‖g x‖ := by
    ext x
    rw [Real.log_pow, Nat.cast_ofNat]
    ring
  rw [hfun_eq] at hhalf
  have hderiv_eq : (1 / 2 : ℝ) * ((2 * ((g u).re * d.re + (g u).im * d.im)) / ‖g u‖ ^ 2) =
      (logDeriv riemannZeta s).re := by
    rw [logDeriv_apply, Complex.div_re, Complex.normSq_eq_norm_sq]
    dsimp only [d, g, s]
    ring
  rwa [hderiv_eq] at hhalf

public section

/-- **Uniform critical-line ratio bound under RH**: for every $\varepsilon > 0$, there exist
$\delta_0 \in (0, 1/4]$ and $C > 0$ such that
$\|\zeta(1/2 + i t)\| \le C (1 + |t|)^\varepsilon \|\zeta(1/2 + \delta + i t)\|$
uniformly for all $\delta \in (0, \delta_0]$ and $t \in \mathbb{R}$. -/
theorem exists_norm_riemannZeta_half_le (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ t : ℝ,
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          C * (1 + |t|) ^ ε * ‖riemannZeta ((1 / 2 + δ : ℂ) + (t : ℂ) * I)‖ := by
  obtain ⟨C₀, hC₀, hld⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_sub_sum_le
  set δ₀ : ℝ := min (1 / 4) (ε / C₀)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (div_pos hε hC₀)
  have hδ₀_le : δ₀ ≤ 1 / 4 := min_le_left _ _
  refine ⟨δ₀, hδ₀_pos, hδ₀_le, Real.exp 1 * 2 ^ ε, by positivity, fun δ hδ hδle t ↦ ?_⟩
  set K : ℝ := 4 + C₀ * Real.log (|t| + 2)
  set f : ℝ → ℝ := fun u ↦ Real.log ‖riemannZeta ((u : ℂ) + (t : ℂ) * I)‖ + K * u
  have hderiv_f : ∀ u ∈ Set.Ioo (1 / 2 : ℝ) (3 / 4 : ℝ),
      HasDerivAt f ((logDeriv riemannZeta ((u : ℂ) + (t : ℂ) * I)).re + K) u := fun u hu ↦ by
    dsimp only [f]
    exact ((hasDerivAt_log_norm_riemannZeta_add hRH hu.1 (by linarith [hu.2]) t).add
      ((hasDerivAt_id u).const_mul K)).congr_deriv (by ring)
  have hdiff_on : DifferentiableOn ℝ f (Set.Ioo (1 / 2 : ℝ) (3 / 4 : ℝ)) := fun u hu ↦
    (hderiv_f u hu).differentiableAt.differentiableWithinAt
  have hderiv_nn : ∀ u ∈ interior (Set.Ioo (1 / 2 : ℝ) (3 / 4 : ℝ)), 0 ≤ deriv f u := by
    rw [interior_Ioo]
    intro u hu
    rw [(hderiv_f u hu).deriv]
    have hge := re_logDeriv_riemannZeta_ge hRH hld hu.1 hu.2.le t
    dsimp only [K]
    linarith
  have hcont_on : ContinuousOn f (Set.Ioc (1 / 2 : ℝ) (3 / 4 : ℝ)) := fun u hu ↦ by
    have h1 : ContinuousAt (fun x : ℝ ↦ riemannZeta ((x : ℂ) + (t : ℂ) * I)) u :=
      ContinuousAt.comp (g := riemannZeta) (f := fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I)
        (differentiableAt_riemannZeta
          (half_add_im_ne_one (σ := u) (by linarith [hu.2]) t)).continuousAt (by fun_prop)
    have hnz : riemannZeta ((u : ℂ) + (t : ℂ) * I) ≠ 0 :=
      _root_.riemannZeta_ne_zero_of_half_lt_re hRH (by simpa using hu.1)
        (half_add_im_ne_one (σ := u) (by linarith [hu.2]) t)
    exact ((h1.norm.log (norm_ne_zero_iff.mpr hnz)).add
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hmono : MonotoneOn f (Set.Ioc (1 / 2 : ℝ) (3 / 4 : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Ioc _ _) hcont_on
      (by rw [interior_Ioc]; exact hdiff_on)
      (by rw [interior_Ioc]; simpa [interior_Ioo] using hderiv_nn)
  set g : ℝ → ℝ := fun u ↦ ‖riemannZeta ((u : ℂ) + (t : ℂ) * I)‖ * Real.exp (K * u)
  have hg_mono : ∀ u ∈ Set.Ioo (1 / 2 : ℝ) (1 / 2 + δ),
      g u ≤ g (1 / 2 + δ) := fun u hu ↦ by
    have hu_mem : u ∈ Set.Ioc (1 / 2 : ℝ) (3 / 4 : ℝ) := ⟨hu.1, by linarith [hu.2, hδle]⟩
    have hd_mem : 1 / 2 + δ ∈ Set.Ioc (1 / 2 : ℝ) (3 / 4 : ℝ) := ⟨by linarith, by linarith⟩
    have hfle := hmono hu_mem hd_mem hu.2.le
    have hexp := Real.exp_le_exp.mpr hfle
    have hgu_nz : ‖riemannZeta ((u : ℂ) + (t : ℂ) * I)‖ ≠ 0 := norm_ne_zero_iff.mpr
      (_root_.riemannZeta_ne_zero_of_half_lt_re hRH (by simpa using hu.1)
        (half_add_im_ne_one (σ := u) (by linarith [hu.2, hδle]) t))
    have hgd_nz : ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≠ 0 := norm_ne_zero_iff.mpr
      (_root_.riemannZeta_ne_zero_of_half_lt_re hRH (by simp; linarith)
        (half_add_im_ne_one (σ := 1 / 2 + δ) (by linarith) t))
    dsimp only [f, g] at hexp ⊢
    rw [Real.exp_add, Real.exp_add, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) hgu_nz.symm),
      Real.exp_log (lt_of_le_of_ne (norm_nonneg _) hgd_nz.symm)] at hexp
    exact hexp
  have hg_cont : ContinuousAt g (1 / 2) := by
    have hζc : ContinuousAt (fun x : ℝ ↦ riemannZeta ((x : ℂ) + (t : ℂ) * I)) (1 / 2) :=
      ContinuousAt.comp (g := riemannZeta) (f := fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I)
        (differentiableAt_riemannZeta
          (half_add_im_ne_one (σ := 1 / 2) (by norm_num) t)).continuousAt (by fun_prop)
    exact hζc.norm.mul (by fun_prop : ContinuousAt (fun u : ℝ ↦ Real.exp (K * u)) (1 / 2))
  have hg_le : g (1 / 2) ≤ g (1 / 2 + δ) :=
    le_of_tendsto hg_cont.continuousWithinAt.tendsto
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith : (1 / 2 : ℝ) < 1 / 2 + δ)) hg_mono)
  have hexp_half_pos : 0 < Real.exp (K * (1 / 2)) := Real.exp_pos _
  have hnorm_le_exp : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp (K * δ) * ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
    have h1 : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ * Real.exp (K * (1 / 2)) ≤
        (Real.exp (K * δ) * ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖) *
          Real.exp (K * (1 / 2)) := by
      calc ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ * Real.exp (K * (1 / 2))
          = g (1 / 2) := by dsimp only [g]; push_cast; rfl
        _ ≤ g (1 / 2 + δ) := hg_le
        _ = ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ *
              Real.exp (K * (1 / 2 + δ)) := rfl
        _ = (Real.exp (K * δ) * ‖riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖) *
              Real.exp (K * (1 / 2)) := by rw [mul_add, Real.exp_add]; ring
    exact le_of_mul_le_mul_right h1 hexp_half_pos
  have hKδ_le : Real.exp (K * δ) ≤ Real.exp 1 * 2 ^ ε * (1 + |t|) ^ ε := by
    have h4δ : 4 * δ ≤ 1 := by linarith [hδle.trans hδ₀_le]
    have hCδ : C₀ * δ ≤ ε := by
      calc C₀ * δ ≤ C₀ * δ₀ := mul_le_mul_of_nonneg_left hδle hC₀.le
        _ ≤ C₀ * (ε / C₀) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC₀.le
        _ = ε := mul_div_cancel₀ ε hC₀.ne'
    have hlog_nn : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
    have hlog2_pos : 0 < |t| + 2 := by positivity
    calc Real.exp (K * δ)
        = Real.exp (4 * δ) * Real.exp (C₀ * δ * Real.log (|t| + 2)) := by
          dsimp only [K]; rw [add_mul, Real.exp_add]; ring_nf
      _ = Real.exp (4 * δ) * (|t| + 2) ^ (C₀ * δ) := by
          rw [mul_comm (C₀ * δ), ← Real.rpow_def_of_pos hlog2_pos]
      _ ≤ Real.exp 1 * (|t| + 2) ^ ε := by
          gcongr
          linarith [abs_nonneg t]
      _ ≤ Real.exp 1 * (2 * (1 + |t|)) ^ ε := by
          gcongr; linarith [abs_nonneg t]
      _ = Real.exp 1 * 2 ^ ε * (1 + |t|) ^ ε := by
          rw [Real.mul_rpow zero_le_two (by positivity)]; ring
  have hcast_eq : (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) = ((1 / 2 + δ : ℂ) + (t : ℂ) * I) := by
    push_cast; rfl
  rw [← hcast_eq]
  exact hnorm_le_exp.trans
    (mul_le_mul_of_nonneg_right hKδ_le (norm_nonneg _))

/-- The set of ordinates $t \in \mathbb{R}$ where $\zeta(1/2 + i t) = 0$ is countable, and hence
has Lebesgue measure zero. -/
theorem countable_setOf_riemannZeta_half_eq_zero :
    Set.Countable {t : ℝ | riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) = 0} := by
  have hsub : {t : ℝ | riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) = 0} ⊆
      ⋃ n : ℕ, Complex.im '' (RiemannZeta.zetaZerosInBox 0 (n : ℝ) : Set ℂ) := by
    intro t ht
    simp only [Set.mem_iUnion, Set.mem_image, SetLike.mem_coe, RiemannZeta.mem_zetaZerosInBox]
    refine ⟨Nat.ceil |t|, (1 / 2 : ℂ) + (t : ℂ) * I,
      ⟨ht, by norm_num, by norm_num, by simpa using Nat.le_ceil |t|⟩, by simp⟩
  refine (Set.countable_iUnion fun n ↦ (Finset.finite_toSet _).image _ |>.countable).mono hsub

/-- The critical-line zero set $\{t \in \mathbb{R} : \zeta(1/2 + i t) = 0\}$ is null for
Lebesgue measure. -/
theorem volume_setOf_riemannZeta_half_eq_zero :
    volume {t : ℝ | riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) = 0} = 0 :=
  countable_setOf_riemannZeta_half_eq_zero.measure_zero volume

end

private lemma memLp_one_add_abs_rpow_mellinVerticalMeasure {p : ℝ} (hp : p < -1 / 2) :
    MemLp (fun t : ℝ ↦ (1 + |t|) ^ p) 2 mellinVerticalMeasure := by
  rw [memLp_two_mellinVerticalMeasure_iff, MeasureTheory.memLp_two_iff_integrable_sq
    ((Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inl (by positivity))).aestronglyMeasurable)]
  refine (integrable_one_add_abs_rpow_neg (p := -2 * p) (by linarith)).congr ?_
  filter_upwards with t
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  norm_num; ring

private lemma lp_norm_sq_eq_inv_two_pi_integral {f : ℝ → ℂ}
    (hf : MemLp f 2 mellinVerticalMeasure) :
    ‖hf.toLp f‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖f t‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def]
  have hcoe : (fun t : ℝ ↦ ⟪(hf.toLp f : ℝ → ℂ) t, (hf.toLp f : ℝ → ℂ) t⟫_ℂ) =ᵐ[
      mellinVerticalMeasure] fun t : ℝ ↦ ((‖f t‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht, RCLike.inner_apply', mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [integral_congr_ae hcoe, mellinVerticalMeasure_def, integral_smul_measure]
  have hint : Integrable (fun t : ℝ ↦ ((‖f t‖ ^ 2 : ℝ) : ℂ)) volume := by
    have hf_vol : MemLp f 2 volume := memLp_two_mellinVerticalMeasure_iff.mp hf
    have hnorm : Integrable (fun t : ℝ ↦ ‖f t‖ ^ 2) volume :=
      (MeasureTheory.memLp_two_iff_integrable_sq hf_vol.norm.aestronglyMeasurable).mp hf_vol.norm
    exact hnorm.ofReal
  have hre : (∫ t : ℝ, ((‖f t‖ ^ 2 : ℝ) : ℂ)).re = ∫ t : ℝ, ‖f t‖ ^ 2 := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
      (Complex.reCLM.integral_comp_comm hint).symm
  simp only [ENNReal.toReal_ofReal (inv_pos.mpr Real.two_pi_pos).le, Complex.real_smul]
  rw [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, hre]

public section

/-- For any $\varepsilon > 0$, under `RiemannHypothesis`, $\zeta(1/2 + it)$ grows at most like
$(1 + |t|)^\varepsilon$ for all $t \in \mathbb{R}$. -/
theorem exists_norm_riemannZeta_half_add_im_le (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ ε := by
  obtain ⟨C₁, hC₁, hbd⟩ := hRH.exists_norm_riemannZeta_le_of_half_le_re hε
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2)).exists_bound_of_continuousOn
    (fun t _ ↦ ((differentiableAt_riemannZeta (by
      rw [h12]; exact half_add_im_ne_one (by norm_num) t)).continuousAt.comp
      (by fun_prop : ContinuousAt (fun x : ℝ ↦ (1 / 2 : ℂ) + (x : ℂ) * I) t)).continuousWithinAt)
  refine ⟨max C₁ (max M₀ 1), by positivity, fun t ↦ ?_⟩
  by_cases ht : |t| ≤ 2
  · have h1 := hM₀ t (abs_le.mp ht)
    have hmem : (1 : ℝ) ≤ (1 + |t|) ^ ε := Real.one_le_rpow (by linarith [abs_nonneg t]) hε.le
    calc ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖
        ≤ M₀ := h1
      _ ≤ max C₁ (max M₀ 1) * 1 := by
          rw [mul_one]; exact le_trans (le_max_left M₀ 1) (le_max_right C₁ _)
      _ ≤ max C₁ (max M₀ 1) * (1 + |t|) ^ ε := by gcongr
  · push Not at ht
    have h1 := hbd (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) (by simp) (by simp; linarith)
    rw [← h12] at h1
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero] at h1
    have hrpow : |t| ^ ε ≤ (1 + |t|) ^ ε :=
      Real.rpow_le_rpow (abs_nonneg t) (by linarith) hε.le
    calc ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖
        ≤ C₁ * |t| ^ ε := by simpa using h1
      _ ≤ max C₁ (max M₀ 1) * (1 + |t|) ^ ε := by
          gcongr; exact le_max_left _ _

/-- Square-integrability of $t \mapsto \zeta(1/2 + it) / (1/2 + it)$ with respect to
`mellinVerticalMeasure` under `RiemannHypothesis`. -/
theorem memLp_zetaHalfDiv_mellinVerticalMeasure (hRH : RiemannHypothesis) :
    MemLp (fun t : ℝ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) / ((1 / 2 : ℂ) + (t : ℂ) * I))
      2 mellinVerticalMeasure := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_riemannZeta_half_add_im_le hRH (by norm_num : (0 : ℝ) < 1 / 8)
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hcont : Continuous (fun t : ℝ ↦
      riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) / ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    refine Continuous.div ?_ (by fun_prop) fun t ↦ by
      rw [h12]; exact half_add_im_ne_zero (by norm_num) t
    exact continuous_iff_continuousAt.mpr fun t ↦
      (differentiableAt_riemannZeta (by
        rw [h12]; exact half_add_im_ne_one (by norm_num) t)).continuousAt.comp
        (by fun_prop : ContinuousAt (fun x : ℝ ↦ (1 / 2 : ℂ) + (x : ℂ) * I) t)
  refine ((memLp_one_add_abs_rpow_mellinVerticalMeasure (p := -7 / 8) (by norm_num)).const_mul
    (4 * C)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_div]
  have hden : (1 + |t|) / 4 ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ :=
    quarter_one_add_abs_le_norm_half_add t
  have h1 : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ / ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ ≤
      (C * (1 + |t|) ^ (1 / 8 : ℝ)) / ((1 + |t|) / 4) :=
    div_le_div₀ (by positivity) (hbd t) (by positivity) hden
  refine h1.trans_eq ?_
  have hrp : (1 + |t|) ^ (1 / 8 : ℝ) / (1 + |t|) = (1 + |t|) ^ (-7 / 8 : ℝ) := by
    have hp : (0 : ℝ) < 1 + |t| := by positivity
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp]
    congr 1; norm_num
  have hp : (0 : ℝ) < 1 + |t| := by positivity
  calc (C * (1 + |t|) ^ (1 / 8 : ℝ)) / ((1 + |t|) / 4)
      = 4 * C * ((1 + |t|) ^ (1 / 8 : ℝ) / (1 + |t|)) := by field_simp
    _ = 4 * C * (1 + |t|) ^ (-7 / 8 : ℝ) := by rw [hrp]

/-- Under `RiemannHypothesis`, there exists $\delta_0 \in (0, 1/4]$ such that the critical-line
mollification error
$t \mapsto (\zeta(1/2 + it) / \zeta(1/2 + \delta + it) - 1) / (1/2 + it)$
lies in $L^2(\mathbb{R}, \nu_{\mathrm{M}})$ for every $\delta \in (0, \delta_0]$ and can be made
arbitrarily small in $L^2$-norm for arbitrarily small $\delta > 0$. -/
theorem exists_delta_memLp_and_tendsto_zetaRatioSubDiv_Lp (hRH : RiemannHypothesis) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧
      (∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
        MemLp (fun t : ℝ ↦
          (riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) /
            riemannZeta ((1 / 2 + δ : ℂ) + (t : ℂ) * I) - 1) /
            ((1 / 2 : ℂ) + (t : ℂ) * I)) 2 mellinVerticalMeasure) ∧
      (∀ {δ₁ : ℝ}, 0 < δ₁ → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ δ₁ ∧
        ∀ hmem : MemLp (fun t : ℝ ↦
            (riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) /
              riemannZeta ((1 / 2 + δ : ℂ) + (t : ℂ) * I) - 1) /
              ((1 / 2 : ℂ) + (t : ℂ) * I)) 2 mellinVerticalMeasure,
          ‖hmem.toLp _‖ < ε) := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, C, hC, hratio⟩ :=
    exists_norm_riemannZeta_half_le hRH (by norm_num : (0 : ℝ) < 1 / 8)
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hcont_fn : ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      Continuous (fun t : ℝ ↦
        (riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) /
          riemannZeta ((1 / 2 + δ : ℂ) + (t : ℂ) * I) - 1) /
          ((1 / 2 : ℂ) + (t : ℂ) * I)) := fun {δ} hδ hδle ↦ by
    refine Continuous.div (Continuous.sub (Continuous.div ?_ ?_ fun t ↦ ?_) continuous_const)
      (by fun_prop) fun t ↦ by rw [h12]; exact half_add_im_ne_zero (by norm_num) t
    · exact continuous_iff_continuousAt.mpr fun t ↦
        (differentiableAt_riemannZeta (by
          rw [h12]; exact half_add_im_ne_one (by norm_num) t)).continuousAt.comp
          (by fun_prop : ContinuousAt (fun x : ℝ ↦ (1 / 2 : ℂ) + (x : ℂ) * I) t)
    · exact continuous_iff_continuousAt.mpr fun t ↦
        (differentiableAt_riemannZeta (by
          rw [show (1 / 2 + (δ : ℂ)) = ((1 / 2 + δ : ℝ) : ℂ) by push_cast; rfl]
          exact half_add_im_ne_one (by linarith) t)).continuousAt.comp
          (by fun_prop : ContinuousAt (fun x : ℝ ↦ (1 / 2 + (δ : ℂ)) + (x : ℂ) * I) t)
    · refine _root_.riemannZeta_ne_zero_of_half_lt_re hRH (by
        rw [show ((1 / 2 + (δ : ℂ) + (t : ℂ) * I).re) = 1 / 2 + δ by
          rw [show (1 / 2 + (δ : ℂ)) = ((1 / 2 + δ : ℝ) : ℂ) by push_cast; rfl]; simp]
        linarith) ?_
      rw [show (1 / 2 + (δ : ℂ)) = ((1 / 2 + δ : ℝ) : ℂ) by push_cast; rfl]
      exact half_add_im_ne_one (by linarith) t
  have hbd_fn : ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ → ∀ t : ℝ,
      ‖(riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) /
          riemannZeta ((1 / 2 + δ : ℂ) + (t : ℂ) * I) - 1) /
          ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
        4 * (C + 1) * (1 + |t|) ^ (-7 / 8 : ℝ) := fun {δ} hδ hδle t ↦ by
    rw [norm_div]
    have hζ_nz : riemannZeta ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I) ≠ 0 := by
      refine _root_.riemannZeta_ne_zero_of_half_lt_re hRH (by
        rw [show ((1 / 2 + (δ : ℂ) + (t : ℂ) * I).re) = 1 / 2 + δ by
          rw [show (1 / 2 + (δ : ℂ)) = ((1 / 2 + δ : ℝ) : ℂ) by push_cast; rfl]; simp]
        linarith) ?_
      rw [show (1 / 2 + (δ : ℂ)) = ((1 / 2 + δ : ℝ) : ℂ) by push_cast; rfl]
      exact half_add_im_ne_one (by linarith) t
    have hquot : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) /
        riemannZeta ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ (1 / 8 : ℝ) := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hζ_nz)]
      exact hratio δ hδ hδle t
    have hnum : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) /
        riemannZeta ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I) - 1‖ ≤
        (C + 1) * (1 + |t|) ^ (1 / 8 : ℝ) := by
      have h1 : (1 : ℝ) ≤ (1 + |t|) ^ (1 / 8 : ℝ) :=
        Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
      calc ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) /
              riemannZeta ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I) - 1‖
          ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) /
              riemannZeta ((1 / 2 + (δ : ℂ)) + (t : ℂ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ C * (1 + |t|) ^ (1 / 8 : ℝ) + 1 := by simp only [norm_one]; linarith
        _ ≤ (C + 1) * (1 + |t|) ^ (1 / 8 : ℝ) := by nlinarith
    have hden : (1 + |t|) / 4 ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ :=
      quarter_one_add_abs_le_norm_half_add t
    have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
    refine hdiv.trans_eq ?_
    have hrp : (1 + |t|) ^ (1 / 8 : ℝ) / (1 + |t|) = (1 + |t|) ^ (-7 / 8 : ℝ) := by
      have hp : (0 : ℝ) < 1 + |t| := by positivity
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp]
      congr 1; norm_num
    have hp : (0 : ℝ) < 1 + |t| := by positivity
    calc ((C + 1) * (1 + |t|) ^ (1 / 8 : ℝ)) / ((1 + |t|) / 4)
        = 4 * (C + 1) * ((1 + |t|) ^ (1 / 8 : ℝ) / (1 + |t|)) := by field_simp
      _ = 4 * (C + 1) * (1 + |t|) ^ (-7 / 8 : ℝ) := by rw [hrp]
  have hmem_fn : ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
      MemLp (fun t : ℝ ↦
        (riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) /
          riemannZeta ((1 / 2 + δ : ℂ) + (t : ℂ) * I) - 1) /
          ((1 / 2 : ℂ) + (t : ℂ) * I)) 2 mellinVerticalMeasure := fun {δ} hδ hδle ↦
    ((memLp_one_add_abs_rpow_mellinVerticalMeasure (p := -7 / 8) (by norm_num)).const_mul
      (4 * (C + 1))).mono' (hcont_fn hδ hδle).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ hbd_fn hδ hδle t)
  refine ⟨δ₀, hδ₀_pos, hδ₀_le, hmem_fn, fun {δ₁} hδ₁ ε hε ↦ ?_⟩
  let d₀ : ℝ := min δ₀ δ₁
  have hd₀_pos : 0 < d₀ := lt_min hδ₀_pos hδ₁
  let seqδ : ℕ → ℝ := fun n ↦ d₀ / ((n + 1 : ℕ) : ℝ)
  have hseq_pos : ∀ n : ℕ, 0 < seqδ n := fun n ↦ div_pos hd₀_pos (by positivity)
  have hseq_le_d₀ : ∀ n : ℕ, seqδ n ≤ d₀ := fun n ↦ div_le_self hd₀_pos.le (by
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact this)
  have hseq_le : ∀ n : ℕ, seqδ n ≤ δ₀ := fun n ↦ (hseq_le_d₀ n).trans (min_le_left _ _)
  have hseq_le₁ : ∀ n : ℕ, seqδ n ≤ δ₁ := fun n ↦ (hseq_le_d₀ n).trans (min_le_right _ _)
  let F : ℕ → ℝ → ℝ := fun n t ↦
    ‖(riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) /
        riemannZeta ((1 / 2 + seqδ n : ℂ) + (t : ℂ) * I) - 1) /
        ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
  let bound : ℝ → ℝ := fun t ↦ (4 * (C + 1)) ^ 2 * (1 + |t|) ^ (-7 / 4 : ℝ)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦
    ((hcont_fn (hseq_pos n) (hseq_le n)).norm.pow 2).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrable_one_add_abs_rpow_neg (p := 7 / 4) (by norm_num)).congr
      (Eventually.of_forall fun t ↦ by norm_num) |>.const_mul ((4 * (C + 1)) ^ 2)
  have hF_le : ∀ n : ℕ, ∀ᵐ t ∂volume, ‖F n t‖ ≤ bound t := fun n ↦
    Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hbd_fn (hseq_pos n) (hseq_le n) t) 2
      refine h1.trans_eq ?_
      rw [mul_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; norm_num
  have hnz_ae : ∀ᵐ t : ℝ ∂volume, riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 :=
    ae_iff.mpr (by simpa only [ne_eq, not_not] using volume_setOf_riemannZeta_half_eq_zero)
  have hseq_lim : Tendsto seqδ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hF_lim : ∀ᵐ t : ℝ ∂volume, Tendsto (fun n ↦ F n t) atTop (𝓝 0) := by
    filter_upwards [hnz_ae] with t ht
    have hpt_lim : Tendsto (fun n ↦ ((1 / 2 + (seqδ n : ℂ)) + (t : ℂ) * I)) atTop
        (𝓝 ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
      have h0 : Tendsto (fun n ↦ (1 / 2 : ℂ) + (seqδ n : ℂ) + (t : ℂ) * I) atTop
          (𝓝 ((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) + (t : ℂ) * I)) :=
        ((tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp
          hseq_lim)).add tendsto_const_nhds)
      simpa using h0
    have hζ_cont : ContinuousAt riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) :=
      (differentiableAt_riemannZeta (by
        rw [h12]; exact half_add_im_ne_one (by norm_num) t)).continuousAt
    have hζ_lim := hζ_cont.tendsto.comp hpt_lim
    have hq_lim := (tendsto_const_nhds (x := riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I))).div
      hζ_lim ht
    rw [div_self ht] at hq_lim
    have hg_lim :=
      (hq_lim.sub (tendsto_const_nhds (x := (1 : ℂ)))).div_const ((1 / 2 : ℂ) + (t : ℂ) * I)
    have hn_lim := (hg_lim.norm.pow 2)
    simpa [F] using hn_lim
  have hint_lim : Tendsto (fun n ↦ ∫ t : ℝ, F n t) atTop (𝓝 0) := by
    simpa using MeasureTheory.tendsto_integral_of_dominated_convergence bound hF_meas
      hbound_int hF_le hF_lim
  have hscaled_lim : Tendsto (fun n ↦ (2 * Real.pi)⁻¹ * ∫ t : ℝ, F n t) atTop (𝓝 0) := by
    simpa using hint_lim.const_mul (2 * Real.pi)⁻¹
  obtain ⟨N, hN⟩ := (hscaled_lim.eventually (gt_mem_nhds (pow_pos hε 2))).exists
  refine ⟨seqδ N, hseq_pos N, hseq_le N, hseq_le₁ N, fun hmem ↦ ?_⟩
  have hsq_eq := lp_norm_sq_eq_inv_two_pi_integral hmem
  have hsq_lt : ‖hmem.toLp _‖ ^ 2 < ε ^ 2 := by
    simpa only [F, hsq_eq] using hN
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

/-- Holomorphic continuation of $1 / \zeta(w)$ to $\{w \in \mathbb{C} : \mathrm{Re}(w) > 1/2\}$
under `RiemannHypothesis`, defined by $(w - 1) / \zeta_1(w)$. -/
noncomputable def invZeta (w : ℂ) : ℂ :=
  (w - 1) / riemannZeta₁ w

theorem invZeta_def (w : ℂ) : invZeta w = (w - 1) / riemannZeta₁ w := by rfl

@[simp]
theorem invZeta_one : invZeta 1 = 0 := by simp [invZeta_def]

theorem invZeta_eq_inv_riemannZeta {w : ℂ} (hw : w ≠ 1) :
    invZeta w = (riemannZeta w)⁻¹ := by
  rw [invZeta, riemannZeta_eq_inv_sub_mul hw, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]

theorem differentiableOn_invZeta (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ invZeta {w : ℂ | 1 / 2 < w.re} := by
  intro w hw
  have hnz : riemannZeta₁ w ≠ 0 := by
    by_cases hw1 : w = 1
    · subst hw1; simp [riemannZeta₁_one]
    · exact (RiemannZeta.riemannZeta₁_eq_zero_iff hw1).not.mpr
        (_root_.riemannZeta_ne_zero_of_half_lt_re hRH hw hw1)
  exact ((differentiableAt_id.sub_const 1).div
    (differentiable_riemannZeta₁ w) hnz).differentiableWithinAt

theorem invZeta_eq_LSeries_moebius {w : ℂ} (hw : 1 < w.re) :
    invZeta w = LSeries (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) w := by
  have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_re] at hw; exact lt_irrefl 1 hw
  rw [invZeta_eq_inv_riemannZeta hw1]
  symm
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hw]
  exact ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hw

/-- Under `RiemannHypothesis`, for every $\sigma_0 > 1/2$ and $\varepsilon > 0$,
$\|\mathrm{invZeta}(w)\| \le C (1 + |\mathrm{Im}(w)|)^\varepsilon$ uniformly on
$\{w \in \mathbb{C} : \sigma_0 \le \mathrm{Re}(w)\}$. -/
theorem exists_norm_invZeta_le_of_half_lt_re (hRH : RiemannHypothesis) {σ₀ ε : ℝ}
    (hσ₀ : 1 / 2 < σ₀) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, σ₀ ≤ w.re → ‖invZeta w‖ ≤ C * (1 + |w.im|) ^ ε := by
  obtain ⟨α, hα0, hα1, C₁, hC₁, hlog⟩ := hRH.exists_norm_logZeta_le_log_rpow hσ₀
  set U₀ : ℝ := (C₁ / ε) ^ (1 / (1 - α))
  have hU₀_pos : 0 < U₀ := Real.rpow_pos_of_pos (div_pos hC₁ hε) _
  set K : ℝ := C₁ * U₀ ^ α
  have hsublin : ∀ u : ℝ, 0 ≤ u → C₁ * u ^ α ≤ ε * u + K := fun u hu ↦ by
    rcases le_or_gt u U₀ with hle | hgt
    · have h1 : C₁ * u ^ α ≤ K :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu hle hα0.le) hC₁.le
      linarith [mul_nonneg hε.le hu]
    · have h1 : C₁ / ε ≤ u ^ (1 - α) := by
        have hU : U₀ ^ (1 - α) = C₁ / ε := by
          dsimp only [U₀]
          rw [← Real.rpow_mul (div_pos hC₁ hε).le, one_div_mul_cancel (by linarith), Real.rpow_one]
        rw [← hU]
        exact Real.rpow_le_rpow hU₀_pos.le hgt.le (by linarith)
      have h2 : C₁ * u ^ α ≤ ε * u := by
        have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg hε.le (Real.rpow_nonneg hu α))
        have hlhs : ε * u ^ α * (C₁ / ε) = C₁ * u ^ α := by field_simp [hε.ne']
        have hrhs : ε * u ^ α * u ^ (1 - α) = ε * u := by
          rw [mul_assoc, ← Real.rpow_add (hU₀_pos.trans hgt), add_sub_cancel, Real.rpow_one]
        rwa [hlhs, hrhs] at hmul
      linarith [show 0 ≤ K by positivity]
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.reProdIm isCompact_Icc :
    IsCompact (Icc σ₀ 2 ×ℂ Icc (-4 : ℝ) 4)).exists_bound_of_continuousOn
      ((differentiableOn_invZeta hRH).continuousOn.mono fun w hw ↦ by
        simp only [mem_ofPred_eq]; linarith [hw.1.1])
  set C : ℝ := max 4 (max M₀ (Real.exp K))
  have hpos_im : ∀ w : ℂ, σ₀ ≤ w.re → 4 ≤ w.im → ‖invZeta w‖ ≤ Real.exp K * (1 + |w.im|) ^ ε := by
    intro w hw_re hw_im
    have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_im] at hw_im; linarith
    rw [invZeta_eq_inv_riemannZeta hw1, norm_inv,
      ← hRH.exp_logZeta (lt_of_lt_of_le hσ₀ hw_re) (by linarith), Complex.norm_exp,
      ← Real.exp_neg]
    calc Real.exp (-(hRH.logZeta w).re)
        ≤ Real.exp ‖hRH.logZeta w‖ :=
          Real.exp_le_exp.mpr ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
      _ ≤ Real.exp (C₁ * (Real.log w.im) ^ α) := Real.exp_le_exp.mpr (hlog w hw_re hw_im)
      _ ≤ Real.exp (ε * Real.log w.im + K) :=
          Real.exp_le_exp.mpr (hsublin _ (Real.log_nonneg (by linarith)))
      _ = Real.exp K * w.im ^ ε := by
          rw [Real.exp_add, mul_comm, Real.rpow_def_of_pos (by linarith), mul_comm ε]
      _ ≤ Real.exp K * (1 + |w.im|) ^ ε := by
          gcongr
          rw [abs_of_nonneg (by linarith)]
          linarith
  refine ⟨C, by positivity, fun w hw_re ↦ ?_⟩
  by_cases hw2 : 2 ≤ w.re
  · have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_re] at hw2; linarith
    have hinv := RiemannZeta.inv_norm_riemannZeta_le_four_of_two_le_re hw2
    rw [← norm_inv, ← invZeta_eq_inv_riemannZeta hw1] at hinv
    have h1 : (1 : ℝ) ≤ (1 + |w.im|) ^ ε :=
      Real.one_le_rpow (by linarith [abs_nonneg w.im]) hε.le
    calc ‖invZeta w‖ ≤ 4 := hinv
      _ ≤ C * 1 := by rw [mul_one]; exact le_max_left _ _
      _ ≤ C * (1 + |w.im|) ^ ε := by gcongr
  · push Not at hw2
    by_cases him4 : |w.im| ≤ 4
    · have h1 := hM₀ w ⟨⟨hw_re, hw2.le⟩, abs_le.mp him4⟩
      have hge1 : (1 : ℝ) ≤ (1 + |w.im|) ^ ε :=
        Real.one_le_rpow (by linarith [abs_nonneg w.im]) hε.le
      calc ‖invZeta w‖ ≤ M₀ := h1
        _ ≤ C * 1 := by
            rw [mul_one]
            exact le_trans (le_max_left _ _) (le_max_right _ _)
        _ ≤ C * (1 + |w.im|) ^ ε := by gcongr
    · push Not at him4
      rcases le_total 0 w.im with hnn | hnp
      · rw [abs_of_nonneg hnn] at him4
        exact (hpos_im w hw_re him4.le).trans
          (mul_le_mul_of_nonneg_right
            (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity))
      · rw [abs_of_nonpos hnp] at him4
        have hw1 : w ≠ 1 := fun h ↦ by rw [h, one_im, neg_zero] at him4; linarith
        have hcw1 : (starRingEnd ℂ) w ≠ 1 := fun h ↦ by
          have := congrArg Complex.im h
          simp only [conj_im, one_im] at this
          linarith
        have hconj_norm : ‖invZeta w‖ = ‖invZeta ((starRingEnd ℂ) w)‖ := by
          rw [invZeta_eq_inv_riemannZeta hw1, invZeta_eq_inv_riemannZeta hcw1,
            riemannZeta_conj, norm_inv, norm_inv, Complex.norm_conj]
        rw [hconj_norm]
        have hbd := hpos_im ((starRingEnd ℂ) w) (by simpa using hw_re) (by simpa using him4.le)
        simp only [conj_im, abs_neg] at hbd
        exact hbd.trans (mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity))

/-- Along the real axis to the right of $1$, $\zeta(1 + \delta)^{-1} \to 0$ as $\delta \to 0^+$. -/
theorem tendsto_inv_riemannZeta_one_add_zero :
    Tendsto (fun δ : ℝ ↦ (riemannZeta (1 + (δ : ℂ)))⁻¹) (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun δ : ℝ ↦ (riemannZeta (1 + (δ : ℂ)))⁻¹) =ᶠ[𝓝[>] 0]
      fun δ : ℝ ↦ invZeta (1 + (δ : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hne1 : (1 : ℂ) + (δ : ℂ) ≠ 1 := fun h ↦ by
      have hre : (1 : ℝ) + δ = 1 := by simpa using congrArg Complex.re h
      exact (ne_of_gt (hδ : 0 < δ)) (by linarith)
    exact (invZeta_eq_inv_riemannZeta hne1).symm
  refine Tendsto.congr' hev.symm ?_
  have hcont : ContinuousAt (fun δ : ℝ ↦ invZeta (1 + (δ : ℂ))) 0 := by
    have hnum : ContinuousAt (fun δ : ℝ ↦ ((1 : ℂ) + (δ : ℂ)) - 1) 0 :=
      ((continuousAt_const.add Complex.continuous_ofReal.continuousAt).sub continuousAt_const)
    have hden : ContinuousAt (fun δ : ℝ ↦ riemannZeta₁ ((1 : ℂ) + (δ : ℂ))) 0 :=
      (differentiable_riemannZeta₁.continuous.continuousAt).comp
        (continuousAt_const.add Complex.continuous_ofReal.continuousAt)
    have hnz : riemannZeta₁ ((1 : ℂ) + ((0 : ℝ) : ℂ)) ≠ 0 := by
      simp [riemannZeta₁_one]
    exact hnum.div hden hnz
  have hval : invZeta ((1 : ℂ) + ((0 : ℝ) : ℂ)) = 0 := by
    simp [invZeta, riemannZeta₁_one]
  exact (hval ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds

end

end RiemannHypothesis

