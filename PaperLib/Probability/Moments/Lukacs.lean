/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Lukacs's Analytic Characteristic Function and Moment-Generating Function Theorem

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module formalizes
Lukacs's theorem characterizing finite Borel measures on $\mathbb{R}$ whose characteristic
function admits a complex-differentiable extension to an open disk $B(0, r)$ around the origin:

1. **Second-moment extraction via Fatou's lemma**: symmetric second differences
   $-(f(h) + f(-h) - 2 f(0)) / h^2$ have real part $\int 2(1 - \cos(hx))/h^2\,\mathrm{d}\nu$,
   yielding $x^2 \in L^1(\nu)$ (`MemLp id 2 ν`) via Fatou's lemma and
   $\int x^2\,\mathrm{d}\nu = -\mathrm{Re}\,f''(0)$ via dominated convergence.
2. **All-order moment extraction by induction**: applying the second-moment step inductively to the
   finite density measures $\nu.\mathrm{withDensity}(x \mapsto x^{2k})$ yields integrability of
   all polynomial moments $x^n$ and $|x|^n$, together with the iterated derivative representation
   $f^{(n)}(t) = i^n \int x^n e^{itx}\,\mathrm{d}\nu(x)$ on $(-r, r)$ and at $0$.
3. **Exponential integrability and analytic continuation**: evaluating the complex Taylor series of
   $f$ at $\pm i s$ ($0 \le s < r$) and applying Tonelli's theorem gives summability of the even
   moment series, $\cosh(sx) \in L^1(\nu)$, exponential integrability of $x \mapsto e^{s|x|}$
   ($s < r$) and $x \mapsto e^{ux}$ ($|u| < r$), and analytic continuation
   $f(z) = \int e^{izx}\,\mathrm{d}\nu(x)$ on $B(0, r)$ (and on the strip $|\mathrm{Im}(z)| < r$).
4. **Concrete witnesses**: the standard Gaussian `gaussianReal 0 1` on $B(0, 1)$, and the explicit
   dyadic heavy-tailed probability measure `PaperLib.ProbabilityTheory.dyadicHeavyTailMeasure`
   whose first moment diverges and whose characteristic function admits no complex-differentiable
   extension to any disk $B(0, r)$.

## Main definitions

* `PaperLib.ProbabilityTheory.dyadicHeavyTailMeasure`: explicit dyadic heavy-tailed Borel
  probability measure $\sum_{n=0}^{\infty} 2^{-(n+1)} \delta_{2^n}$ on $\mathbb{R}$.

## Main results

* `PaperLib.ProbabilityTheory.integrable_sq_of_charFun_analytic`,
  `PaperLib.ProbabilityTheory.memLp_two_of_charFun_analytic`,
  `PaperLib.ProbabilityTheory.integral_sq_of_charFun_analytic`: second-moment extraction via Fatou's
  lemma and dominated convergence.
* `PaperLib.ProbabilityTheory.integrable_pow_two_mul_of_charFun_analytic`,
  `PaperLib.ProbabilityTheory.integrable_abs_pow_of_charFun_analytic`,
  `PaperLib.ProbabilityTheory.integrable_pow_of_charFun_analytic`,
  `PaperLib.ProbabilityTheory.memLp_id_nat_of_charFun_analytic`,
  `PaperLib.ProbabilityTheory.iteratedDeriv_charFun_eq`,
  `PaperLib.ProbabilityTheory.iteratedDeriv_charFun_zero_eq`: all-order moment integrability and
  iterated derivative formulas.
* `PaperLib.ProbabilityTheory.summable_even_moment_series_of_charFun_analytic`,
  `PaperLib.ProbabilityTheory.lintegral_cosh_lt_top_of_charFun_analytic`,
  `PaperLib.ProbabilityTheory.integrable_exp_abs_of_charFun_analytic`,
  `PaperLib.ProbabilityTheory.integrable_exp_mul_of_charFun_analytic`,
  `PaperLib.ProbabilityTheory.Ioo_subset_interior_integrableExpSet_of_charFun_analytic`,
  `PaperLib.ProbabilityTheory.eq_complexMGF_of_charFun_analytic`,
  `PaperLib.ProbabilityTheory.eq_integral_exp_of_charFun_analytic`,
  `PaperLib.ProbabilityTheory.mgf_eq_of_charFun_analytic`,
  `PaperLib.ProbabilityTheory.eq_integral_exp_on_strip_of_charFun_analytic`: exponential
  integrability and analytic continuation on $B(0, r)$ and the strip $|\mathrm{Im}(z)| < r$.
* `PaperLib.ProbabilityTheory.differentiableOn_gaussianCharFun`,
  `PaperLib.ProbabilityTheory.charFun_gaussianReal_zero_one_eq`,
  `PaperLib.ProbabilityTheory.lintegral_enorm_id_dyadicHeavyTailMeasure_eq_top`,
  `PaperLib.ProbabilityTheory.not_integrable_id_dyadicHeavyTailMeasure`,
  `PaperLib.ProbabilityTheory.not_exists_differentiableOn_charFun_dyadicHeavyTailMeasure`:
  Gaussian verification and heavy-tailed sharpness counterexample.

## References

* E. Lukacs, *Characteristic Functions*, 2nd ed., Griffin, London, 1970.
* N. G. Ushakov, *Selected Topics in Characteristic Functions*, De Gruyter, Berlin, 1999,
  `doi:10.1515/9783110935981`, ISBN `9789067643078`.
* A. Gut, *Probability: A Graduate Course*, Springer, New York, 2012,
  `doi:10.1007/978-1-4614-4708-5`, ISBN `9781461447078`.
* A. N. Shiryaev, *Probability*, Springer, New York, 1996,
  `doi:10.1007/978-1-4757-2539-1`, ISBN `9781475725414`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  `doi:10.1007/978-3-030-61871-1`, ISBN `9783030618711`.
* Jobst Ziebell, *$\theta$-splitting Densities and Reflection Positivity*, arXiv:2308.01051
  (2023) (source licensed under CC BY 4.0).

## Tags

characteristic function, Lukacs theorem, moment-generating function, analytic continuation, moments
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Complex

open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology Nat

namespace PaperLib.ProbabilityTheory

section AnalyticHelpers

private lemma iteratedDeriv_comp_ofReal_eq {r : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) (n : ℕ) :
    ∀ {t : ℝ}, t ∈ Set.Ioo (-r) r →
      iteratedDeriv n (fun u : ℝ ↦ f (u : ℂ)) t = iteratedDeriv n f (t : ℂ) := by
  have han : AnalyticOnNhd ℂ f (Metric.ball 0 r) := hf.analyticOnNhd Metric.isOpen_ball
  induction n with
  | zero =>
    intro t _
    rfl
  | succ n ih =>
    intro t ht
    have hmem : ∀ᶠ u : ℝ in 𝓝 t, u ∈ Set.Ioo (-r) r := isOpen_Ioo.mem_nhds ht
    have hev : iteratedDeriv n (fun u : ℝ ↦ f (u : ℂ)) =ᶠ[𝓝 t]
        fun u : ℝ ↦ iteratedDeriv n f (u : ℂ) :=
      hmem.mono fun _ hu ↦ ih hu
    have ht_ball : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa [Metric.mem_ball, Complex.norm_real, abs_lt] using ht
    have hdC : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f (t : ℂ)) (t : ℂ) := by
      have hA : AnalyticAt ℂ (iteratedDeriv n f) (t : ℂ) := by
        rw [iteratedDeriv_eq_iterate]
        exact han.iterated_deriv n (t : ℂ) ht_ball
      rw [iteratedDeriv_succ]
      exact hA.differentiableAt.hasDerivAt
    rw [iteratedDeriv_succ, hev.deriv_eq, hdC.comp_ofReal.deriv]

end AnalyticHelpers

section SecondMomentExtraction

private lemma two_mul_one_sub_cos_div_sq_eq {h x : ℝ} (hh : h ≠ 0) :
    2 * (1 - Real.cos (h * x)) / h ^ 2 = (Real.sin (x * (h / 2)) / (h / 2)) ^ 2 := by
  have h1 : 1 - Real.cos (h * x) = 2 * Real.sin (x * (h / 2)) ^ 2 := by
    have hsin := Real.sin_sq_eq_half_sub (x * (h / 2))
    have harg : 2 * (x * (h / 2)) = h * x := by ring
    rw [harg] at hsin
    linarith
  rw [h1]
  have hh2 : h / 2 ≠ 0 := div_ne_zero hh two_ne_zero
  field_simp [hh, hh2]

private lemma two_mul_one_sub_cos_div_sq_nonneg (h x : ℝ) :
    0 ≤ 2 * (1 - Real.cos (h * x)) / h ^ 2 := by
  have hcos : 0 ≤ 1 - Real.cos (h * x) := sub_nonneg.mpr (Real.cos_le_one _)
  positivity

private lemma two_mul_one_sub_cos_div_sq_le_sq {h x : ℝ} (hh : h ≠ 0) :
    2 * (1 - Real.cos (h * x)) / h ^ 2 ≤ x ^ 2 := by
  rw [two_mul_one_sub_cos_div_sq_eq hh, div_pow]
  have hh2 : 0 < (h / 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hh two_ne_zero)
  refine (div_le_iff₀ hh2).mpr ?_
  calc
    Real.sin (x * (h / 2)) ^ 2 ≤ (x * (h / 2)) ^ 2 := Real.sin_sq_le_sq
    _ = x ^ 2 * (h / 2) ^ 2 := by ring

private lemma tendsto_two_mul_one_sub_cos_div_sq (x : ℝ) :
    Tendsto (fun h : ℝ ↦ 2 * (1 - Real.cos (h * x)) / h ^ 2) (𝓝[>] 0) (𝓝 (x ^ 2)) := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.sin (x * t)) x 0 := by
    have hmul : HasDerivAt (fun t : ℝ ↦ x * t) x 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul x
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (x * 0)).comp (0 : ℝ) hmul
  have hslope : Tendsto (fun t : ℝ ↦ Real.sin (x * t) / t) (𝓝[≠] 0) (𝓝 x) := by
    have h0 := hasDerivAt_iff_tendsto_slope.mp hderiv
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _ht
    rw [slope_def_field]
    simp only [mul_zero, Real.sin_zero, sub_zero]
  have hhalf : Tendsto (fun h : ℝ ↦ h / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_id.div_const (2 : ℝ)).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact div_ne_zero (ne_of_gt hh) two_ne_zero
  have hsq : Tendsto (fun h : ℝ ↦ (Real.sin (x * (h / 2)) / (h / 2)) ^ 2) (𝓝[>] 0) (𝓝 (x ^ 2)) :=
    (hslope.comp hhalf).pow 2
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (two_mul_one_sub_cos_div_sq_eq (ne_of_gt hh)).symm

private lemma integrable_cexp_mul_I (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * x * Complex.I)) ν := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hrew : (t : ℂ) * x * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I := by push_cast; rfl
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

private lemma re_neg_second_diff_eq_integral {ν : Measure ℝ} [IsFiniteMeasure ν] {r : ℝ}
    {f : ℂ → ℂ} (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t)
    {h : ℝ} (hh0 : 0 < h) (hhr : h < r) :
    (-(f h + f (-h) - 2 * f 0) / (h : ℂ) ^ 2).re =
      ∫ x : ℝ, 2 * (1 - Real.cos (h * x)) / h ^ 2 ∂ν := by
  have hh_mem : h ∈ Set.Ioo (-r) r := ⟨by linarith, hhr⟩
  have hneg_mem : -h ∈ Set.Ioo (-r) r := ⟨by linarith, by linarith⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith, by linarith⟩
  have hf1 : f h = ∫ x : ℝ, Complex.exp ((h : ℂ) * x * Complex.I) ∂ν := by
    rw [← hchar h hh_mem, charFun_apply_real]
  have hf2 : f (-h) = ∫ x : ℝ, Complex.exp ((-h : ℂ) * x * Complex.I) ∂ν := by
    rw [← Complex.ofReal_neg, ← hchar (-h) hneg_mem, charFun_apply_real]
  have hf20 : 2 * f 0 = ∫ _ : ℝ, (2 : ℂ) ∂ν := by
    rw [← Complex.ofReal_zero, ← hchar 0 h0_mem, charFun_apply_real]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, integral_const,
      Measure.real, Complex.real_smul, one_mul, mul_comm]
  have hint1 := integrable_cexp_mul_I ν h
  have hint2 : Integrable (fun x : ℝ ↦ Complex.exp ((-h : ℂ) * x * Complex.I)) ν := by
    simpa [Complex.ofReal_neg] using integrable_cexp_mul_I ν (-h)
  have hint0 : Integrable (fun _ : ℝ ↦ (2 : ℂ)) ν := integrable_const (2 : ℂ)
  have hint_all :
      Integrable (fun x : ℝ ↦
        (-(Complex.exp ((h : ℂ) * x * Complex.I) +
          Complex.exp ((-h : ℂ) * x * Complex.I) - 2)) / (h : ℂ) ^ 2) ν :=
    (((hint1.add hint2).sub hint0).neg).div_const _
  have hsum :
      -(f h + f (-h) - 2 * f 0) / (h : ℂ) ^ 2 =
        ∫ x : ℝ,
          (-(Complex.exp ((h : ℂ) * x * Complex.I) +
            Complex.exp ((-h : ℂ) * x * Complex.I) - 2)) / (h : ℂ) ^ 2 ∂ν := by
    have hint12 :
        Integrable (fun x : ℝ ↦
          Complex.exp ((h : ℂ) * x * Complex.I) + Complex.exp ((-h : ℂ) * x * Complex.I)) ν :=
      hint1.add hint2
    rw [hf1, hf2, hf20, ← integral_add hint1 hint2, ← integral_sub hint12 hint0,
      ← integral_neg, ← integral_div]
  rw [hsum, ← RCLike.re_eq_complex_re, ← integral_re hint_all]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hcast : (h : ℂ) ^ 2 = ((h ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [RCLike.re_eq_complex_re, hcast, Complex.div_ofReal_re, Complex.neg_re, Complex.sub_re,
    Complex.add_re]
  have hre1 : (Complex.exp ((h : ℂ) * x * Complex.I)).re = Real.cos (h * x) := by
    have harg : (h : ℂ) * x * Complex.I = ((h * x : ℝ) : ℂ) * Complex.I := by push_cast; rfl
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hre2 : (Complex.exp ((-h : ℂ) * x * Complex.I)).re = Real.cos (h * x) := by
    have harg : (-h : ℂ) * x * Complex.I = ((-(h * x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [hre1, hre2]
  simp only [Complex.re_ofNat]
  ring

private lemma tendsto_second_diff_of_differentiableOn {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) :
    Tendsto (fun h : ℝ ↦ (f h + f (-h) - 2 * f 0) / (h : ℂ) ^ 2)
      (𝓝[>] 0) (𝓝 (iteratedDeriv 2 f 0)) := by
  let g : ℝ → ℂ := fun t ↦ f (t : ℂ)
  have hg_cd : ContDiffOn ℝ 2 g (Set.Ioo (-r) r) := by
    have hc : ContDiffOn ℂ 2 f (Metric.ball 0 r) := hf.contDiffOn Metric.isOpen_ball
    refine (hc.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn fun t ht ↦ ?_
    simpa [Metric.mem_ball, Complex.norm_real, abs_lt] using ht
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have htay :
      Tendsto (fun h : ℝ ↦ (h ^ 2)⁻¹ • (g h - taylorWithinEval g 2 (Set.Ioo (-r) r) 0 h))
        (𝓝 0) (𝓝 0) := by
    have ht0 := taylor_tendsto (convex_Ioo (-r) r) h0_mem hg_cd
    rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds h0_mem)] at ht0
    simpa only [sub_zero] using ht0
  have hneg_tend : Tendsto (fun h : ℝ ↦ -h) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0 : ℝ)
  have htay_neg :
      Tendsto (fun h : ℝ ↦ ((-h) ^ 2)⁻¹ • (g (-h) - taylorWithinEval g 2 (Set.Ioo (-r) r) 0 (-h)))
        (𝓝 0) (𝓝 0) :=
    htay.comp hneg_tend
  have hsum :
      Tendsto (fun h : ℝ ↦
        (h ^ 2)⁻¹ • (g h - taylorWithinEval g 2 (Set.Ioo (-r) r) 0 h) +
        ((-h) ^ 2)⁻¹ • (g (-h) - taylorWithinEval g 2 (Set.Ioo (-r) r) 0 (-h)))
        (𝓝 0) (𝓝 0) := by
    simpa using htay.add htay_neg
  have hiter1 : iteratedDerivWithin 1 g (Set.Ioo (-r) r) 0 = iteratedDeriv 1 g 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo (-r) r)
      ((hg_cd.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)).of_le (by norm_num)) h0_mem
  have hiter2_w : iteratedDerivWithin 2 g (Set.Ioo (-r) r) 0 = iteratedDeriv 2 g 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo (-r) r)
      ((hg_cd.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)).of_le (by norm_num)) h0_mem
  have hiter2 : iteratedDeriv 2 g 0 = iteratedDeriv 2 f 0 :=
    iteratedDeriv_comp_ofReal_eq hf 2 h0_mem
  have hrew : ∀ᶠ h : ℝ in 𝓝[>] 0,
      (h ^ 2)⁻¹ • (g h - taylorWithinEval g 2 (Set.Ioo (-r) r) 0 h) +
        ((-h) ^ 2)⁻¹ • (g (-h) - taylorWithinEval g 2 (Set.Ioo (-r) r) 0 (-h)) =
      (f h + f (-h) - 2 * f 0) / (h : ℂ) ^ 2 - iteratedDeriv 2 f 0 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_ne : h ≠ 0 := ne_of_gt hh
    have hc_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_ne
    have hpoly (t : ℝ) :
        taylorWithinEval g 2 (Set.Ioo (-r) r) 0 t =
          f 0 + t • iteratedDeriv 1 g 0 + ((2 : ℝ)⁻¹ * t ^ 2) • iteratedDeriv 2 f 0 := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
        Finset.sum_singleton]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, sub_zero, mul_one, one_mul,
        iteratedDerivWithin_zero, one_smul, Nat.factorial_one, pow_one, hiter1,
        Nat.factorial_two, Nat.cast_ofNat, hiter2_w, hiter2, g, Complex.ofReal_zero]
    rw [hpoly h, hpoly (-h), neg_sq]
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_neg, g]
    field_simp [hc_ne]
    ring
  have hlim_sub :
      Tendsto (fun h : ℝ ↦ (f h + f (-h) - 2 * f 0) / (h : ℂ) ^ 2 - iteratedDeriv 2 f 0)
        (𝓝[>] 0) (𝓝 0) :=
    (hsum.mono_left nhdsWithin_le_nhds).congr' hrew
  simpa using hlim_sub.add (tendsto_const_nhds (x := iteratedDeriv 2 f 0))

private lemma tendsto_re_neg_second_diff {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) :
    Tendsto (fun h : ℝ ↦ (-(f h + f (-h) - 2 * f 0) / (h : ℂ) ^ 2).re)
      (𝓝[>] 0) (𝓝 (-(iteratedDeriv 2 f 0).re)) := by
  have ht := (Complex.continuous_re.tendsto _).comp
    (tendsto_second_diff_of_differentiableOn hr hf).neg
  refine ht.congr fun h ↦ ?_
  dsimp only [Function.comp_apply]
  congr 1
  ring

/-- **Second-moment extraction via Fatou's lemma**: if a finite Borel measure `ν` on `ℝ` has
characteristic function agreeing on `(-r, r)` (`0 < r`) with a complex-differentiable function
on `Metric.ball 0 r`, then `x ↦ x ^ 2` is `ν`-integrable. -/
theorem integrable_sq_of_charFun_analytic {ν : Measure ℝ} [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t) :
    Integrable (fun x : ℝ ↦ x ^ 2) ν := by
  -- Step 1: Apply Fatou's lemma to the nonnegative second-difference kernels as `h → 0⁺`.
  let kernel : ℝ → ℝ → ℝ≥0∞ := fun h x ↦ ENNReal.ofReal (2 * (1 - Real.cos (h * x)) / h ^ 2)
  have hkernel_meas : ∀ h : ℝ, Measurable (kernel h) := fun h ↦
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hfatou :
      ∫⁻ x : ℝ, liminf (fun h ↦ kernel h x) (𝓝[>] 0) ∂ν ≤
        liminf (fun h ↦ ∫⁻ x : ℝ, kernel h x ∂ν) (𝓝[>] 0) :=
    lintegral_liminf_le hkernel_meas
  have hlhs : ∀ x : ℝ, liminf (fun h ↦ kernel h x) (𝓝[>] 0) = ENNReal.ofReal (x ^ 2) :=
    fun x ↦ ((ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_two_mul_one_sub_cos_div_sq x)).liminf_eq
  -- Step 2: Identify the RHS `liminf` with `-(iteratedDeriv 2 f 0).re` via Taylor expansion.
  have hdiff_tend :
      Tendsto (fun h : ℝ ↦ ENNReal.ofReal ((-(f h + f (-h) - 2 * f 0) / (h : ℂ) ^ 2).re))
        (𝓝[>] 0) (𝓝 (ENNReal.ofReal (-(iteratedDeriv 2 f 0).re))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_re_neg_second_diff hr hf)
  have hrhs_ev :
      (fun h : ℝ ↦ ∫⁻ x : ℝ, kernel h x ∂ν) =ᶠ[𝓝[>] 0]
        fun h : ℝ ↦ ENNReal.ofReal ((-(f h + f (-h) - 2 * f 0) / (h : ℂ) ^ 2).re) := by
    have hIoo : Set.Ioo (0 : ℝ) r ∈ 𝓝[>] 0 :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hr))
    filter_upwards [hIoo] with h hh
    have hint_φ : Integrable (fun x : ℝ ↦ 2 * (1 - Real.cos (h * x)) / h ^ 2) ν := by
      refine (integrable_const (4 / h ^ 2)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (two_mul_one_sub_cos_div_sq_nonneg h x)]
      have hcos : 1 - Real.cos (h * x) ≤ 2 := by linarith [Real.neg_one_le_cos (h * x)]
      calc
        2 * (1 - Real.cos (h * x)) / h ^ 2 ≤ 2 * 2 / h ^ 2 := by gcongr
        _ = 4 / h ^ 2 := by ring
    rw [re_neg_second_diff_eq_integral hchar hh.1 hh.2,
      ofReal_integral_eq_lintegral_ofReal hint_φ
        (ae_of_all _ fun x ↦ two_mul_one_sub_cos_div_sq_nonneg h x)]
  have hrhs :
      liminf (fun h ↦ ∫⁻ x : ℝ, kernel h x ∂ν) (𝓝[>] 0) =
        ENNReal.ofReal (-(iteratedDeriv 2 f 0).re) :=
    (Filter.liminf_congr hrhs_ev).trans hdiff_tend.liminf_eq
  -- Step 3: Conclude `HasFiniteIntegral` from the finite `ENNReal.ofReal` bound.
  simp_rw [hlhs, hrhs] at hfatou
  refine ⟨(continuous_pow 2).aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  have henorm : (fun x : ℝ ↦ ‖x ^ 2‖ₑ) = fun x : ℝ ↦ ENNReal.ofReal (x ^ 2) :=
    funext fun x ↦ Real.eNorm_eq_ofReal (sq_nonneg x)
  rw [henorm]
  exact hfatou.trans_lt ENNReal.ofReal_lt_top

/-- Under the analytic characteristic function hypothesis on `Metric.ball 0 r` (`0 < r`),
the identity function belongs to `L²(ν)`. -/
theorem memLp_two_of_charFun_analytic {ν : Measure ℝ} [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t) :
    MemLp id 2 ν :=
  (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr
    (integrable_sq_of_charFun_analytic hr hf hchar)

/-- **Second-moment evaluation**: under the analytic characteristic function hypothesis on
`Metric.ball 0 r` (`0 < r`), `∫ x, x ^ 2 ∂ν = -(iteratedDeriv 2 f 0).re`. -/
theorem integral_sq_of_charFun_analytic {ν : Measure ℝ} [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t) :
    ∫ x : ℝ, x ^ 2 ∂ν = -(iteratedDeriv 2 f 0).re := by
  -- Step 1: Dominate the second-difference integrands along `seq n = r / (n + 2)` by `x ^ 2`.
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) ν :=
    integrable_sq_of_charFun_analytic hr hf hchar
  let seq : ℕ → ℝ := fun n ↦ r / ((n : ℝ) + 2)
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ div_pos hr (by positivity)
  have hseq_lt : ∀ n : ℕ, seq n < r := fun n ↦ div_lt_self hr (by linarith)
  have hseq_tend : Tendsto seq atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hseq_pos⟩
    have hadd : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine ht.congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, one_div]
      ring_nf
    simpa only [seq, div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hadd
  -- Step 2: Apply dominated convergence and equate the limit with `-(iteratedDeriv 2 f 0).re`.
  have hdom_tend :
      Tendsto (fun n : ℕ ↦ ∫ x : ℝ, 2 * (1 - Real.cos (seq n * x)) / seq n ^ 2 ∂ν)
        atTop (𝓝 (∫ x : ℝ, x ^ 2 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ x ^ 2)
      (fun n ↦ (by fun_prop)) hsq_int (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ (tendsto_two_mul_one_sub_cos_div_sq x).comp hseq_tend)
    rw [Real.norm_of_nonneg (two_mul_one_sub_cos_div_sq_nonneg (seq n) x)]
    exact two_mul_one_sub_cos_div_sq_le_sq (ne_of_gt (hseq_pos n))
  have hdiff_tend :
      Tendsto (fun n : ℕ ↦ (-(f (seq n) + f (-seq n) - 2 * f 0) / (seq n : ℂ) ^ 2).re)
        atTop (𝓝 (-(iteratedDeriv 2 f 0).re)) :=
    (tendsto_re_neg_second_diff hr hf).comp hseq_tend
  have heq :
      (fun n : ℕ ↦ ∫ x : ℝ, 2 * (1 - Real.cos (seq n * x)) / seq n ^ 2 ∂ν) =
        fun n : ℕ ↦ (-(f (seq n) + f (-seq n) - 2 * f 0) / (seq n : ℂ) ^ 2).re :=
    funext fun n ↦ (re_neg_second_diff_eq_integral hchar (hseq_pos n) (hseq_lt n)).symm
  rw [heq] at hdom_tend
  exact tendsto_nhds_unique hdom_tend hdiff_tend

end SecondMomentExtraction

section AllOrderMoments

private lemma memLp_id_of_integrable_pow_two_mul {ν : Measure ℝ}
    {k : ℕ} (hk : Integrable (fun x : ℝ ↦ x ^ (2 * k)) ν) :
    MemLp (id : ℝ → ℝ) (2 * k : ℕ) ν := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ν := by simpa using hk
    have : IsFiniteMeasure ν := (integrable_const_iff.mp h1).resolve_left one_ne_zero
    simpa using (memLp_zero_iff.mpr ⟨aestronglyMeasurable_id, measure_lt_top ν _⟩)
  · have hp_ne_zero : ((2 * k : ℕ) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (by omega : 2 * k ≠ 0)
    have hp_ne_top : ((2 * k : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    refine (integrable_norm_rpow_iff (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) ν)
      hp_ne_zero hp_ne_top).mp ?_
    refine hk.congr (ae_of_all _ fun x ↦ ?_)
    simp only [id_eq, Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast]
    rw [pow_mul, pow_mul, sq_abs]

/-- **All-order even-moment extraction by induction**: if `charFun ν` agrees on `(-r, r)`
(`0 < r`) with a complex-differentiable function on `Metric.ball 0 r`, then `x ↦ x ^ (2 * k)` is
`ν`-integrable for every `k : ℕ`. -/
theorem integrable_pow_two_mul_of_charFun_analytic {ν : Measure ℝ} [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ (2 * k)) ν := by
  induction k with
  | zero => simp
  | succ k ih =>
    -- Step 1: Form the finite weighted measure `w * ν` with density `x ↦ x ^ (2 * k)`.
    let w : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (x ^ (2 * k))
    have hw_meas : Measurable w :=
      ENNReal.measurable_ofReal.comp (continuous_pow (2 * k)).measurable
    have hw_nonneg : ∀ x : ℝ, 0 ≤ x ^ (2 * k) := fun x ↦ by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg x) k
    have hμ_fin : IsFiniteMeasure (ν.withDensity w) := isFiniteMeasure_withDensity_ofReal ih.2
    have hmem : MemLp (id : ℝ → ℝ) (2 * k : ℕ) ν := memLp_id_of_integrable_pow_two_mul ih
    -- Step 2: Show `charFun (ν.withDensity w)` agrees on `(-r, r)` with `(-1)^k f^{(2k)}`.
    let g : ℂ → ℂ := fun z ↦ (-1 : ℂ) ^ k * iteratedDeriv (2 * k) f z
    have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 r) := by
      have hd : DifferentiableOn ℂ (iteratedDeriv (2 * k) f) (Metric.ball 0 r) := by
        rw [iteratedDeriv_eq_iterate]
        exact ((hf.analyticOnNhd Metric.isOpen_ball).iterated_deriv (2 * k)).differentiableOn
      exact hd.const_mul ((-1 : ℂ) ^ k)
    have hg_char : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun (ν.withDensity w) t = g t := by
      intro t ht
      have hcf_dens : charFun (ν.withDensity w) t =
          ∫ x : ℝ, (x : ℂ) ^ (2 * k) * Complex.exp ((t : ℂ) * x * Complex.I) ∂ν := by
        rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul hw_meas
          (ae_of_all _ fun x ↦ ENNReal.ofReal_lt_top)]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [w]
        rw [ENNReal.toReal_ofReal (hw_nonneg x), Complex.real_smul]
        push_cast
        rfl
      have h_ev : (fun u : ℝ ↦ f (u : ℂ)) =ᶠ[𝓝 t] charFun ν := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
        exact (hchar u hu).symm
      have hderiv_f : iteratedDeriv (2 * k) f (t : ℂ) =
          (Complex.I : ℂ) ^ (2 * k) *
            ∫ x : ℝ, (x : ℂ) ^ (2 * k) * Complex.exp ((t : ℂ) * x * Complex.I) ∂ν := by
        rw [← iteratedDeriv_comp_ofReal_eq hf (2 * k) ht, h_ev.iteratedDeriv_eq,
          MeasureTheory.iteratedDeriv_charFun hmem]
      have hI_pow : (Complex.I : ℂ) ^ (2 * k) = (-1 : ℂ) ^ k := by
        rw [pow_mul, Complex.I_sq]
      rw [hcf_dens]
      dsimp only [g]
      rw [hderiv_f, hI_pow, ← mul_assoc, ← mul_pow]
      norm_num
    -- Step 3: Apply second-moment extraction to `ν.withDensity w` to obtain `x ^ (2 * (k + 1))`.
    have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (ν.withDensity w) :=
      integrable_sq_of_charFun_analytic hr hg_diff hg_char
    rw [integrable_withDensity_iff_integrable_smul₀' hw_meas.aemeasurable
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hsq
    refine hsq.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [w]
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hw_nonneg x)]
    ring

/-- Under the analytic characteristic function hypothesis on `Metric.ball 0 r` (`0 < r`),
`x ↦ |x| ^ n` is `ν`-integrable for every `n : ℕ`. -/
theorem integrable_abs_pow_of_charFun_analytic {ν : Measure ℝ} [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t) (n : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ n) ν := by
  have heven : Integrable (fun x : ℝ ↦ ‖id x‖ ^ (2 * n)) ν := by
    refine (integrable_pow_two_mul_of_charFun_analytic hr hf hchar n).congr
      (ae_of_all _ fun x ↦ ?_)
    simp only [id_eq, Real.norm_eq_abs]
    rw [pow_mul, pow_mul, sq_abs]
  have hle : Integrable (fun x : ℝ ↦ ‖id x‖ ^ n) ν :=
    integrable_norm_pow_of_le aestronglyMeasurable_id (Nat.le_mul_of_pos_left n two_pos) heven
  simpa only [id_eq, Real.norm_eq_abs] using hle

/-- **All-order moment extraction**: if `charFun ν` agrees on `(-r, r)` (`0 < r`) with a
complex-differentiable function on `Metric.ball 0 r`, then `x ↦ x ^ n` is `ν`-integrable for
every `n : ℕ`. -/
theorem integrable_pow_of_charFun_analytic {ν : Measure ℝ} [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) ν := by
  refine (integrable_abs_pow_of_charFun_analytic hr hf hchar n).mono'
    (continuous_pow n).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]

/-- Under the analytic characteristic function hypothesis on `Metric.ball 0 r` (`0 < r`),
`id` belongs to `Lⁿ(ν)` for every `n : ℕ`. -/
theorem memLp_id_nat_of_charFun_analytic {ν : Measure ℝ} [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t) (n : ℕ) :
    MemLp id n ν := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (memLp_zero_iff.mpr ⟨aestronglyMeasurable_id, measure_lt_top ν _⟩)
  · have hn0 : ((n : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    have hnt : ((n : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    refine (integrable_norm_rpow_iff aestronglyMeasurable_id hn0 hnt).mp ?_
    simpa only [id_eq, Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast] using
      integrable_abs_pow_of_charFun_analytic hr hf hchar n

/-- **Iterated derivative representation of an analytic characteristic function**: for every `n : ℕ`
and `t ∈ (-r, r)`, `iteratedDeriv n f t = I ^ n * ∫ x, (x : ℂ) ^ n * exp (t * x * I) ∂ν`. -/
theorem iteratedDeriv_charFun_eq {ν : Measure ℝ} [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t)
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo (-r) r) :
    iteratedDeriv n f t =
      (Complex.I : ℂ) ^ n * ∫ x : ℝ, (x : ℂ) ^ n * Complex.exp ((t : ℂ) * x * Complex.I) ∂ν := by
  have h_ev : (fun u : ℝ ↦ f (u : ℂ)) =ᶠ[𝓝 t] charFun ν := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact (hchar u hu).symm
  rw [← iteratedDeriv_comp_ofReal_eq hf n ht, h_ev.iteratedDeriv_eq,
    MeasureTheory.iteratedDeriv_charFun (memLp_id_nat_of_charFun_analytic hr hf hchar n)]

/-- **Moment extraction at zero**: for every `n : ℕ`,
`iteratedDeriv n f 0 = I ^ n * ∫ x, (x : ℂ) ^ n ∂ν`. -/
theorem iteratedDeriv_charFun_zero_eq {ν : Measure ℝ} [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t) (n : ℕ) :
    iteratedDeriv n f 0 = (Complex.I : ℂ) ^ n * ∫ x : ℝ, (x : ℂ) ^ n ∂ν := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  simpa using iteratedDeriv_charFun_eq hr hf hchar n h0

end AllOrderMoments

section ExponentialIntegrabilityAndContinuation

private lemma even_taylor_avg_coeff (s : ℝ) (n : ℕ) :
    (((-(s : ℂ) * Complex.I) ^ n * (Complex.I : ℂ) ^ n +
      ((s : ℂ) * Complex.I) ^ n * (Complex.I : ℂ) ^ n) / 2).re =
      if Even n then s ^ n else 0 := by
  have h1 : (-(s : ℂ) * Complex.I) ^ n * (Complex.I : ℂ) ^ n = (s : ℂ) ^ n := by
    rw [← mul_pow]
    congr 1
    calc
      (-(s : ℂ) * Complex.I) * Complex.I = -(s : ℂ) * (Complex.I * Complex.I) := by ring
      _ = -(s : ℂ) * (-1) := by rw [← sq, Complex.I_sq]
      _ = (s : ℂ) := by ring
  have h2 : ((s : ℂ) * Complex.I) ^ n * (Complex.I : ℂ) ^ n = (-s : ℂ) ^ n := by
    rw [← mul_pow]
    congr 1
    calc
      ((s : ℂ) * Complex.I) * Complex.I = (s : ℂ) * (Complex.I * Complex.I) := by ring
      _ = (s : ℂ) * (-1) := by rw [← sq, Complex.I_sq]
      _ = (-s : ℂ) := by ring
  rw [h1, h2]
  have hcast : (((s : ℂ) ^ n + (-s : ℂ) ^ n) / 2) = (((s ^ n + (-s) ^ n) / 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.ofReal_re]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hev : Even (k + k) := ⟨k, rfl⟩
    have hpow : (-s) ^ (k + k) = s ^ (k + k) := by
      rw [← two_mul, pow_mul, neg_sq, ← pow_mul]
    simp only [hev, ↓reduceIte, hpow]
    ring
  · have hnot : ¬ Even (2 * k + 1) := by
      rw [Nat.not_even_iff_odd]
      exact ⟨k, rfl⟩
    simp only [hnot, ↓reduceIte, Odd.neg_pow ⟨k, rfl⟩]
    ring

/-- **Even moment series convergence**: for `0 ≤ s < r`, evaluating the complex Taylor series of
`f` at `±(s : ℂ) * I` yields `HasSum` (and `Summable`) of the even-moment Taylor series
`k ↦ s ^ (2 * k) / ((2 * k)! : ℝ) * ∫ x, x ^ (2 * k) ∂ν` with sum
`((f ((s : ℂ) * I) + f (-(s : ℂ) * I)) / 2).re`. -/
theorem summable_even_moment_series_of_charFun_analytic {ν : Measure ℝ} [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < r) :
    HasSum (fun k : ℕ ↦ s ^ (2 * k) / ((2 * k)! : ℝ) * ∫ x : ℝ, x ^ (2 * k) ∂ν)
      (((f ((s : ℂ) * Complex.I) + f (-(s : ℂ) * Complex.I)) / 2).re) ∧
      Summable (fun k : ℕ ↦ s ^ (2 * k) / ((2 * k)! : ℝ) * ∫ x : ℝ, x ^ (2 * k) ∂ν) := by
  -- Step 1: Average the complex Taylor expansions of `f` at `±(s : ℂ) * I` and take real parts.
  have hz_neg : -(s : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, Complex.norm_mul, Complex.norm_real, abs_of_nonneg hs0] using hs
  have hz_pos : (s : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, Complex.norm_mul, Complex.norm_real, abs_of_nonneg hs0] using hs
  have hsum_neg := Complex.hasSum_taylorSeries_on_ball hf hz_neg
  have hsum_pos := Complex.hasSum_taylorSeries_on_ball hf hz_pos
  have hsum_avg :
      HasSum (fun n : ℕ ↦
        ((n ! : ℂ)⁻¹ • (-(s : ℂ) * Complex.I - 0) ^ n • iteratedDeriv n f 0 +
          (n ! : ℂ)⁻¹ • ((s : ℂ) * Complex.I - 0) ^ n • iteratedDeriv n f 0) / 2)
        ((f ((s : ℂ) * Complex.I) + f (-(s : ℂ) * Complex.I)) / 2) := by
    rw [add_comm (f ((s : ℂ) * Complex.I))]
    exact (hsum_neg.add hsum_pos).div_const 2
  have hsum_re := Complex.reCLM.hasSum hsum_avg
  -- Step 2: Simplify the `n`-th real Taylor coefficient using `iteratedDeriv_charFun_zero_eq`.
  let term : ℕ → ℝ := fun n ↦
    if Even n then s ^ n / (n ! : ℝ) * ∫ x : ℝ, x ^ n ∂ν else 0
  have hsum_term :
      HasSum term (((f ((s : ℂ) * Complex.I) + f (-(s : ℂ) * Complex.I)) / 2).re) := by
    refine hsum_re.congr_fun fun n ↦ ?_
    rw [Complex.reCLM_apply]
    simp only [sub_zero, smul_eq_mul, iteratedDeriv_charFun_zero_eq hr hf hchar n]
    have hpow_int : ∫ x : ℝ, (x : ℂ) ^ n ∂ν = ((∫ x : ℝ, x ^ n ∂ν : ℝ) : ℂ) := by
      have hx_eq : (fun x : ℝ ↦ (x : ℂ) ^ n) = fun x : ℝ ↦ ((x ^ n : ℝ) : ℂ) := by
        ext x; push_cast; rfl
      rw [hx_eq, integral_complex_ofReal]
    rw [hpow_int]
    have hcoeff :
        ((n ! : ℂ)⁻¹ * ((-(s : ℂ) * Complex.I) ^ n * ((Complex.I : ℂ) ^ n *
            ((∫ x : ℝ, x ^ n ∂ν : ℝ) : ℂ))) +
          (n ! : ℂ)⁻¹ * (((s : ℂ) * Complex.I) ^ n * ((Complex.I : ℂ) ^ n *
            ((∫ x : ℝ, x ^ n ∂ν : ℝ) : ℂ)))) / 2 =
        (((((-(s : ℂ) * Complex.I) ^ n * (Complex.I : ℂ) ^ n +
            ((s : ℂ) * Complex.I) ^ n * (Complex.I : ℂ) ^ n) / 2) *
          (((∫ x : ℝ, x ^ n ∂ν : ℝ) : ℂ) / (n ! : ℂ)))) := by
      ring
    rw [hcoeff]
    have hreal_rhs :
        ((∫ x : ℝ, x ^ n ∂ν : ℝ) : ℂ) / (n ! : ℂ) =
          (((∫ x : ℝ, x ^ n ∂ν) / (n ! : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal_rhs]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      even_taylor_avg_coeff]
    dsimp only [term]
    split_ifs <;> ring
  -- Step 3: Restrict `HasSum` to even indices `2 * k`.
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun k₁ k₂ h ↦ by
    dsimp only at h
    omega
  have hzero : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 * k), term n = 0 := by
    intro n hn
    have hnot : ¬ Even n := by
      rintro ⟨k, rfl⟩
      exact hn ⟨k, two_mul k⟩
    simp only [term, hnot, ↓reduceIte]
  have hsum_even :
      HasSum (fun k : ℕ ↦ term (2 * k))
        (((f ((s : ℂ) * Complex.I) + f (-(s : ℂ) * Complex.I)) / 2).re) :=
    (Function.Injective.hasSum_iff hinj hzero).mpr hsum_term
  have hsum_final :
      HasSum (fun k : ℕ ↦ s ^ (2 * k) / ((2 * k)! : ℝ) * ∫ x : ℝ, x ^ (2 * k) ∂ν)
        (((f ((s : ℂ) * Complex.I) + f (-(s : ℂ) * Complex.I)) / 2).re) := by
    refine hsum_even.congr_fun fun k ↦ ?_
    simp only [term, even_two_mul, ↓reduceIte]
  exact ⟨hsum_final, hsum_final.summable⟩

/-- **Tonelli bound for hyperbolic cosine**: for `0 ≤ s < r`, `Real.cosh (s * x)` has finite
Lebesgue integral against `ν`. -/
theorem lintegral_cosh_lt_top_of_charFun_analytic {ν : Measure ℝ} [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < r) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.cosh (s * x)) ∂ν < ⊤ := by
  -- Step 1: Expand `ENNReal.ofReal (cosh (s * x))` into its nonnegative even-power `tsum`.
  have hsum := (summable_even_moment_series_of_charFun_analytic hr hf hchar hs0 hs).2
  have hterm_nn : ∀ (k : ℕ) (x : ℝ), 0 ≤ (s * x) ^ (2 * k) / ((2 * k)! : ℝ) := fun k x ↦
    div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k) (Nat.cast_nonneg _)
  have hcosh_tsum : ∀ x : ℝ, ENNReal.ofReal (Real.cosh (s * x)) =
      ∑' k : ℕ, ENNReal.ofReal ((s * x) ^ (2 * k) / ((2 * k)! : ℝ)) := fun x ↦ by
    rw [Real.cosh_eq_tsum (s * x)]
    exact ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hterm_nn k x) (Real.hasSum_cosh (s * x)).summable
  have hlint_term : ∀ k : ℕ,
      ∫⁻ x : ℝ, ENNReal.ofReal ((s * x) ^ (2 * k) / ((2 * k)! : ℝ)) ∂ν =
        ENNReal.ofReal (s ^ (2 * k) / ((2 * k)! : ℝ) * ∫ x : ℝ, x ^ (2 * k) ∂ν) := fun k ↦ by
    have hrew : (fun x : ℝ ↦ (s * x) ^ (2 * k) / ((2 * k)! : ℝ)) =
        fun x : ℝ ↦ (s ^ (2 * k) / ((2 * k)! : ℝ)) * x ^ (2 * k) := by
      ext x; rw [mul_pow]; ring
    have hint_k : Integrable (fun x : ℝ ↦ (s * x) ^ (2 * k) / ((2 * k)! : ℝ)) ν := by
      rw [hrew]
      exact (integrable_pow_two_mul_of_charFun_analytic hr hf hchar k).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ (hterm_nn k)), hrew,
      integral_const_mul]
  have hterm_int_nn : ∀ k : ℕ, 0 ≤ s ^ (2 * k) / ((2 * k)! : ℝ) * ∫ x : ℝ, x ^ (2 * k) ∂ν :=
    fun k ↦ mul_nonneg (div_nonneg (pow_nonneg hs0 _) (Nat.cast_nonneg _))
      (integral_nonneg fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) k)
  -- Step 2: Swap `∫⁻` and `∑'` by Tonelli's theorem and bound by `ENNReal.ofReal`.
  calc
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.cosh (s * x)) ∂ν
      = ∫⁻ x : ℝ, ∑' k : ℕ, ENNReal.ofReal ((s * x) ^ (2 * k) / ((2 * k)! : ℝ)) ∂ν :=
        lintegral_congr hcosh_tsum
    _ = ∑' k : ℕ, ∫⁻ x : ℝ, ENNReal.ofReal ((s * x) ^ (2 * k) / ((2 * k)! : ℝ)) ∂ν := by
        refine lintegral_tsum fun k ↦ ?_
        have hm : Measurable (fun x : ℝ ↦ (s * x) ^ (2 * k) / ((2 * k)! : ℝ)) := by fun_prop
        exact hm.ennreal_ofReal.aemeasurable
    _ = ∑' k : ℕ, ENNReal.ofReal (s ^ (2 * k) / ((2 * k)! : ℝ) * ∫ x : ℝ, x ^ (2 * k) ∂ν) :=
        tsum_congr hlint_term
    _ = ENNReal.ofReal (∑' k : ℕ, s ^ (2 * k) / ((2 * k)! : ℝ) * ∫ x : ℝ, x ^ (2 * k) ∂ν) :=
        (ENNReal.ofReal_tsum_of_nonneg hterm_int_nn hsum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Two-sided exponential integrability**: if `charFun ν` agrees on `(-r, r)` (`0 < r`) with a
complex-differentiable function on `Metric.ball 0 r`, then `x ↦ Real.exp (s * |x|)` is
`ν`-integrable for every `s < r`. -/
theorem integrable_exp_abs_of_charFun_analytic {ν : Measure ℝ} [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t) {s : ℝ} (hs : s < r) :
    Integrable (fun x : ℝ ↦ Real.exp (s * |x|)) ν := by
  rcases le_total 0 s with hs0 | hs0
  · have hlint := lintegral_cosh_lt_top_of_charFun_analytic hr hf hchar hs0 hs
    have hcosh_int : Integrable (fun x : ℝ ↦ Real.cosh (s * x)) ν := by
      refine ⟨(Real.continuous_cosh.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
        hasFiniteIntegral_iff_eNorm.mpr ?_⟩
      simpa only [Real.eNorm_eq_ofReal (Real.cosh_pos _).le] using hlint
    refine (hcosh_int.const_mul 2).mono'
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.cosh_eq]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-(s * x))]
    · rw [abs_of_nonpos hx, mul_neg]; linarith [Real.exp_pos (s * x)]
  · refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hs0 (abs_nonneg x))

/-- **Exponential moment integrability on `(-r, r)`**: if `charFun ν` agrees on `(-r, r)`
(`0 < r`) with a complex-differentiable function on `Metric.ball 0 r`, then `x ↦ Real.exp (u * x)`
is `ν`-integrable for every `u` with `|u| < r`. -/
theorem integrable_exp_mul_of_charFun_analytic {ν : Measure ℝ} [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t) {u : ℝ} (hu : |u| < r) :
    Integrable (fun x : ℝ ↦ Real.exp (u * x)) ν := by
  refine (integrable_exp_abs_of_charFun_analytic hr hf hchar hu).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (abs_mul u x))

/-- The open interval `Set.Ioo (-r) r` is contained in `interior (integrableExpSet id ν)`. -/
theorem Ioo_subset_interior_integrableExpSet_of_charFun_analytic {ν : Measure ℝ}
    [IsFiniteMeasure ν] {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t) :
    Set.Ioo (-r) r ⊆ interior (integrableExpSet id ν) := by
  refine interior_maximal (fun u hu ↦ ?_) isOpen_Ioo
  exact integrable_exp_mul_of_charFun_analytic hr hf hchar (abs_lt.mpr hu)

private lemma eq_complexMGF_on_convex_of_charFun_analytic {ν : Measure ℝ} [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} {S : Set ℂ} (hS_open : IsOpen S) (hS_conv : Convex ℝ S)
    (hball_sub : Metric.ball (0 : ℂ) r ⊆ S) (hS_strip : ∀ w ∈ S, |w.im| < r)
    (hf : DifferentiableOn ℂ f S) (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t)
    {z : ℂ} (hz : z ∈ S) :
    f z = complexMGF id ν (Complex.I * z) := by
  have hIoo_sub : Set.Ioo (-r) r ⊆ interior (integrableExpSet id ν) :=
    Ioo_subset_interior_integrableExpSet_of_charFun_analytic hr (hf.mono hball_sub) hchar
  let g : ℂ → ℂ := fun w ↦ complexMGF id ν (Complex.I * w)
  have hf_an : AnalyticOnNhd ℂ f S := hf.analyticOnNhd hS_open
  have hg_an : AnalyticOnNhd ℂ g S := fun w hw ↦ by
    have him : -r < w.im ∧ w.im < r := abs_lt.mp (hS_strip w hw)
    have hw_re : (Complex.I * w).re ∈ interior (integrableExpSet id ν) := by
      refine hIoo_sub ?_
      simpa [Complex.mul_re, Complex.I_re, Complex.I_im] using
        (⟨by linarith [him.2], by linarith [him.1]⟩ : -w.im ∈ Set.Ioo (-r) r)
    exact (analyticAt_complexMGF hw_re).comp (analyticAt_const.mul analyticAt_id)
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), f w = g w := by
    have hreal : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), f (t : ℂ) = g (t : ℂ) := by
      have hIoo : Set.Ioo (-r) r ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr, hr⟩
      filter_upwards [nhdsWithin_le_nhds hIoo] with t ht
      dsimp only [g]
      rw [mul_comm Complex.I (t : ℂ), complexMGF_id_mul_I, hchar t ht]
    have hofReal : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ hx ↦ by simpa using hx
    exact hofReal.frequently hreal.frequently
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an hS_conv.isPreconnected
    (hball_sub (Metric.mem_ball_self hr)) hfreq hz

/-- **Analytic continuation to `complexMGF`**: for every `z ∈ Metric.ball 0 r`,
`f z = complexMGF id ν (Complex.I * z)`. -/
theorem eq_complexMGF_of_charFun_analytic {ν : Measure ℝ} [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t)
    {z : ℂ} (hz : z ∈ Metric.ball 0 r) :
    f z = complexMGF id ν (Complex.I * z) :=
  eq_complexMGF_on_convex_of_charFun_analytic hr Metric.isOpen_ball (convex_ball (0 : ℂ) r)
    Set.Subset.rfl
    (fun w hw ↦ (Complex.abs_im_le_norm w).trans_lt (by simpa [Metric.mem_ball] using hw))
    hf hchar hz

/-- **Lukacs's analytic continuation theorem**: for every `z ∈ Metric.ball 0 r`,
`f z = ∫ x : ℝ, Complex.exp (Complex.I * z * x) ∂ν`. -/
theorem eq_integral_exp_of_charFun_analytic {ν : Measure ℝ} [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t)
    {z : ℂ} (hz : z ∈ Metric.ball 0 r) :
    f z = ∫ x : ℝ, Complex.exp (Complex.I * z * x) ∂ν := by
  simpa only [complexMGF, id_eq] using eq_complexMGF_of_charFun_analytic hr hf hchar hz

/-- Under the analytic characteristic function hypothesis on `Metric.ball 0 r` (`0 < r`),
for every `u : ℝ` with `|u| < r`, `mgf id ν u = (f (-(u : ℂ) * Complex.I)).re`. -/
theorem mgf_eq_of_charFun_analytic {ν : Measure ℝ} [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t) {u : ℝ} (hu : |u| < r) :
    mgf id ν u = (f (-(u : ℂ) * Complex.I)).re := by
  have hz : -(u : ℂ) * Complex.I ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, Complex.norm_mul, Complex.norm_real] using hu
  have h1 := eq_complexMGF_of_charFun_analytic hr hf hchar hz
  have hmul : Complex.I * (-(u : ℂ) * Complex.I) = (u : ℂ) := by
    calc
      Complex.I * (-(u : ℂ) * Complex.I) = -(u : ℂ) * Complex.I ^ 2 := by ring
      _ = (u : ℂ) := by rw [Complex.I_sq]; ring
  rw [hmul, complexMGF_ofReal] at h1
  rw [h1, Complex.ofReal_re]

/-- **Full strip continuation**: if `charFun ν` agrees on `(-r, r)` (`0 < r`) with a function `f`
complex-differentiable on the open horizontal strip `{z : ℂ | |z.im| < r}`, then
`f z = ∫ x : ℝ, Complex.exp (Complex.I * z * x) ∂ν` on the entire strip. -/
theorem eq_integral_exp_on_strip_of_charFun_analytic {ν : Measure ℝ} [IsFiniteMeasure ν]
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | |z.im| < r})
    (hchar : ∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun ν t = f t)
    {z : ℂ} (hz : |z.im| < r) :
    f z = ∫ x : ℝ, Complex.exp (Complex.I * z * x) ∂ν := by
  let S : Set ℂ := {w : ℂ | |w.im| < r}
  have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hS_conv : Convex ℝ S := by
    have heq : S = Complex.imLm ⁻¹' Set.Ioo (-r) r := by
      ext w
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Complex.imLm_coe, Set.mem_Ioo, abs_lt]
    rw [heq]
    exact (convex_Ioo (-r) r).linear_preimage Complex.imLm
  have hball_sub : Metric.ball (0 : ℂ) r ⊆ S := fun w hw ↦
    (Complex.abs_im_le_norm w).trans_lt (by simpa [Metric.mem_ball] using hw)
  simpa only [complexMGF, id_eq] using eq_complexMGF_on_convex_of_charFun_analytic hr hS_open
    hS_conv hball_sub (fun _ hw ↦ hw) hf hchar hz

end ExponentialIntegrabilityAndContinuation

section Witnesses

/-- The analytic extension `z ↦ Complex.exp (-z ^ 2 / 2)` of the standard Gaussian characteristic
function is complex-differentiable on `Metric.ball 0 1`. -/
theorem differentiableOn_gaussianCharFun :
    DifferentiableOn ℂ (fun z : ℂ ↦ Complex.exp (-z ^ 2 / 2)) (Metric.ball 0 1) := by
  intro z _
  exact ((differentiable_id.pow 2).neg.div_const 2).cexp.differentiableAt.differentiableWithinAt

/-- The characteristic function of `gaussianReal 0 1` agrees on `Set.Ioo (-1) 1` with
`z ↦ Complex.exp (-z ^ 2 / 2)`. -/
theorem charFun_gaussianReal_zero_one_eq :
    ∀ t : ℝ, t ∈ Set.Ioo (-1) 1 →
      charFun (gaussianReal 0 1) t = Complex.exp (-(t : ℂ) ^ 2 / 2) := by
  intro t _
  rw [charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one, one_mul,
    zero_sub]
  congr 1
  ring

private theorem gaussianReal_zero_one_lukacs_witness :
    (∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) (gaussianReal 0 1)) ∧
      (∀ u : ℝ, |u| < 1 → Integrable (fun x : ℝ ↦ Real.exp (u * x)) (gaussianReal 0 1)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        Complex.exp (-z ^ 2 / 2) =
          ∫ x : ℝ, Complex.exp (Complex.I * z * x) ∂(gaussianReal 0 1)) ∧
      ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hr : (0 : ℝ) < 1 := one_pos
  have hf := differentiableOn_gaussianCharFun
  have hchar := charFun_gaussianReal_zero_one_eq
  refine ⟨integrable_pow_of_charFun_analytic hr hf hchar,
    fun u hu ↦ integrable_exp_mul_of_charFun_analytic hr hf hchar hu,
    fun z hz ↦ eq_integral_exp_of_charFun_analytic hr hf hchar hz, ?_⟩
  rw [integral_sq_of_charFun_analytic hr hf hchar]
  have hd1 : deriv (fun z : ℂ ↦ Complex.exp (-z ^ 2 / 2)) =
      fun z : ℂ ↦ -z * Complex.exp (-z ^ 2 / 2) := by
    ext z
    have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_id z).fun_pow 2
    have hpow : HasDerivAt (fun w : ℂ ↦ -w ^ 2 / 2) (-z) z := by
      convert h2.neg.div_const (2 : ℂ) using 1
      ring
    convert hpow.cexp.deriv using 1
    ring
  have hd2 : iteratedDeriv 2 (fun z : ℂ ↦ Complex.exp (-z ^ 2 / 2)) 0 = -1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w ^ 2 / 2)) 0 0 := by
      have h2 : HasDerivAt (fun w : ℂ ↦ w ^ 2) 0 (0 : ℂ) := by
        simpa using (hasDerivAt_id (0 : ℂ)).fun_pow 2
      have hpow : HasDerivAt (fun w : ℂ ↦ -w ^ 2 / 2) 0 0 := by
        convert h2.neg.div_const (2 : ℂ) using 1
        ring
      simpa using hpow.cexp
    have hprod := (hasDerivAt_id (0 : ℂ)).neg.fun_mul hexp
    have hprod' : HasDerivAt (fun w : ℂ ↦ -w * Complex.exp (-w ^ 2 / 2)) (-1) 0 := by
      simpa using hprod
    exact hprod'.deriv
  rw [hd2]
  norm_num

/-- Explicit dyadic heavy-tailed probability measure `∑' n, 2⁻¹ ^ (n + 1) • dirac (2 ^ n)` on
`ℝ`, whose first moment diverges while having total mass `1`. -/
@[expose] noncomputable def dyadicHeavyTailMeasure : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac ((2 : ℝ) ^ n)

/-- Definitional expansion of `dyadicHeavyTailMeasure` as a countable sum of weighted Dirac
measures. -/
lemma dyadicHeavyTailMeasure_def :
    dyadicHeavyTailMeasure =
      Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac ((2 : ℝ) ^ n) := rfl

/-- Evaluation of `dyadicHeavyTailMeasure` on an arbitrary set `s : Set ℝ`. -/
@[simp]
lemma dyadicHeavyTailMeasure_apply (s : Set ℝ) :
    dyadicHeavyTailMeasure s =
      ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) * Measure.dirac ((2 : ℝ) ^ n) s := by
  rw [dyadicHeavyTailMeasure_def, Measure.sum_apply_of_countable]
  simp only [smul_apply, smul_eq_mul]

/-- `dyadicHeavyTailMeasure` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureDyadicHeavyTailMeasure :
    IsProbabilityMeasure dyadicHeavyTailMeasure where
  measure_univ := by
    rw [dyadicHeavyTailMeasure_apply]
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      mul_one, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (by simp) (by simp)

/-- The Lebesgue integral of `x ↦ ‖id x‖ₑ` against `dyadicHeavyTailMeasure` is `⊤`. -/
theorem lintegral_enorm_id_dyadicHeavyTailMeasure_eq_top :
    ∫⁻ x : ℝ, ‖id x‖ₑ ∂dyadicHeavyTailMeasure = ⊤ := by
  rw [dyadicHeavyTailMeasure_def, lintegral_sum_measure]
  have hterm : ∀ n : ℕ,
      ∫⁻ x : ℝ, ‖id x‖ₑ ∂(((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac ((2 : ℝ) ^ n)) =
        (2 : ℝ≥0∞)⁻¹ := fun n ↦ by
    rw [lintegral_smul_measure, lintegral_dirac, id_eq,
      Real.eNorm_eq_ofReal (pow_nonneg zero_le_two n), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat, pow_succ', smul_eq_mul, mul_assoc, ← mul_pow,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_pow, mul_one]
  simp_rw [hterm]
  exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp)

/-- `id` is not integrable with respect to `dyadicHeavyTailMeasure`. -/
theorem not_integrable_id_dyadicHeavyTailMeasure :
    ¬ Integrable id dyadicHeavyTailMeasure := by
  intro hint
  have hfin : ∫⁻ x : ℝ, ‖id x‖ₑ ∂dyadicHeavyTailMeasure < ⊤ := by
    simpa [id_eq] using hasFiniteIntegral_iff_eNorm.mp
      (hint.hasFiniteIntegral : HasFiniteIntegral id dyadicHeavyTailMeasure)
  exact hfin.ne lintegral_enorm_id_dyadicHeavyTailMeasure_eq_top

/-- **Sharpness witness**: the characteristic function of `dyadicHeavyTailMeasure` admits no
complex-differentiable extension to `Metric.ball 0 r` for any `r > 0`. -/
theorem not_exists_differentiableOn_charFun_dyadicHeavyTailMeasure {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) :
    ¬ (∀ t : ℝ, t ∈ Set.Ioo (-r) r → charFun dyadicHeavyTailMeasure t = f t) := by
  intro hchar
  have hint := integrable_pow_of_charFun_analytic hr hf hchar 1
  have hid : Integrable (fun x : ℝ ↦ x) dyadicHeavyTailMeasure := by
    simpa only [pow_one] using hint
  exact not_integrable_id_dyadicHeavyTailMeasure hid

end Witnesses

end PaperLib.ProbabilityTheory
