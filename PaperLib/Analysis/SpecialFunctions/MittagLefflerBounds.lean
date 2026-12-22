module

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.LaplaceTransform.Quadrant.Defs
import PaperLib.Probability.Distributions.MittagLeffler
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Pollard Branch-Cut Representation and Uniform Liu--Yamamoto Bounds for Mittag-Leffler Functions

Establishes the Pollard / Gorenflo--Mainardi positive branch-cut integral representation and the
uniform two-sided Liu--Yamamoto algebraic decay bounds for the one-parameter Mittag-Leffler
function $E_\alpha = E_{\alpha, 1}$ on the negative real axis $(-\infty, 0]$:

1. **Pollard / Gorenflo--Mainardi branch-cut integral representation**: for $0 < \alpha < 1$ and
   $\chi > 0$,
   $$E_\alpha(-\chi) = \frac{\sin(\pi \alpha)}{\pi} \int_0^\infty
   \frac{\chi\, u^{\alpha - 1} e^{-u}}{u^{2\alpha} + 2 u^\alpha \chi \cos(\pi\alpha)
   + \chi^2}\,du,$$
   proved via log-polar Cauchy--Goursat integration of a meromorphic exponential kernel on
   $[-M, M] \times [-\pi, \pi]$, Fubini's theorem, and Lerch's Laplace uniqueness theorem.
2. **Uniform two-sided Liu--Yamamoto bounds**: on any compact subinterval $[\alpha_0, \alpha_1]
   \subset (0, 1)$, there exist constants $0 < C_1, C_2$ such that for all
   $\alpha \in [\alpha_0, \alpha_1]$ and $\chi \ge 0$,
   $$\frac{C_1}{\Gamma(1 - \alpha)(1 + \chi)} \le E_\alpha(-\chi) \le
   \frac{C_2}{\Gamma(1 - \alpha)(1 + \chi)}.$$

## Main declarations

* `Real.mittagLefflerOne_neg_eq_branchCutIntegral`: positive branch-cut integral representation of
  $E_\alpha(-\chi)$ for $0 < \alpha < 1$ and $\chi > 0$.
* `Real.exists_div_Gamma_mul_le_mittagLefflerOne_neg`,
  `Real.exists_mittagLefflerOne_neg_le_div_Gamma_mul`,
  `Real.exists_two_sided_mittagLefflerOne_neg_bound`: uniform two-sided Liu--Yamamoto decay bounds.
* `Real.mittagLefflerOne_half_neg_branchCut_witness`: concrete evaluation witness of the branch-cut
  integral at $\alpha = 1 / 2$ and $\chi = 1$.

## References

* Kishor D. Kucche, Sagar T. Sutar, *Analysis of Nonlinear Fractional Differential Equations
  Involving Atangana-Baleanu-Caputo Derivative*, arXiv:2007.09132 (2020) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Interval NNReal Real Topology

namespace Real

/-! ### Elementary Helpers -/

private lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(a * u))) (Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine (((integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_exp_neg_Ioi 0)).comp_mul_left' ha.ne').congr (ae_of_all _ fun u ↦ ?_)
  by_cases hu : 0 < u
  · simp [hu, mul_pos ha hu]
  · have hau : ¬ 0 < a * u := fun h ↦ hu ((mul_pos_iff_of_pos_left ha).mp h)
    simp [hu, hau]

private lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(a * u)) = a⁻¹ := by
  have h := MeasureTheory.integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x)) 0 ha
  simpa only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] using h

private lemma eq_of_continuousOn_Ioi_of_ae_eq {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (hae : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g) {t : ℝ} (ht : 0 < t) :
    f t = g t := by
  by_contra hne
  have hopen : IsOpen (Ioi (0 : ℝ) ∩ {x : ℝ | f x ≠ g x}) := by
    have hsub : {x : ℝ | f x ≠ g x} = (fun x ↦ f x - g x) ⁻¹' {0}ᶜ := by ext x; simp [sub_eq_zero]
    rw [hsub]
    exact (hf.sub hg).isOpen_inter_preimage isOpen_Ioi isClosed_singleton.isOpen_compl
  have hpos : 0 < volume (Ioi (0 : ℝ) ∩ {x : ℝ | f x ≠ g x}) :=
    hopen.measure_pos volume ⟨t, ht, hne⟩
  have hnull : volume (Ioi (0 : ℝ) ∩ {x : ℝ | f x ≠ g x}) = 0 := by
    rw [inter_comm, ← Measure.restrict_apply' measurableSet_Ioi]; exact ae_iff.mp hae
  exact hpos.ne' hnull

private lemma Gamma_le_inv_of_mem_Ioc {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Real.Gamma α ≤ α⁻¹ := by
  have hconv := Real.convexOn_Gamma.2 (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
    (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2)) (sub_nonneg.mpr hα1) hα0.le (by ring)
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      one_mul]
  simp only [smul_eq_mul, Real.Gamma_one, hG2, mul_one] at hconv
  rw [show 1 - α + α * 2 = α + 1 by ring] at hconv
  have hle1 : Real.Gamma (α + 1) ≤ 1 := by linarith
  rw [Real.Gamma_add_one hα0.ne'] at hle1
  rw [← one_div, le_div_iff₀ hα0, mul_comm]
  exact hle1

private lemma one_add_cos_pi_mul_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < 1 + Real.cos (π * α) := by
  have hlt : Real.cos π < Real.cos (π * α) :=
    Real.strictAntiOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
      ⟨Real.pi_pos.le, le_rfl⟩ (by nlinarith [Real.pi_pos])
  rw [Real.cos_pi] at hlt; linarith

private lemma sin_pi_mul_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < Real.sin (π * α) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

private lemma branchCutDenom_lower (α a b : ℝ) :
    (1 + Real.cos (π * α)) / 2 * (a + b) ^ 2 ≤
      a ^ 2 + 2 * a * b * Real.cos (π * α) + b ^ 2 := by
  have hsq : 0 ≤ (1 - Real.cos (π * α)) / 2 * (a - b) ^ 2 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) zero_le_two) (sq_nonneg _)
  have hid : a ^ 2 + 2 * a * b * Real.cos (π * α) + b ^ 2 =
      (1 + Real.cos (π * α)) / 2 * (a + b) ^ 2 +
        (1 - Real.cos (π * α)) / 2 * (a - b) ^ 2 := by ring
  linarith

private lemma branchCutDenom_ge_rpow {α u b : ℝ} (hu : 0 < u) :
    (1 + Real.cos (π * α)) / 2 * (u ^ α + b) ^ 2 ≤
      u ^ (2 * α) + 2 * u ^ α * b * Real.cos (π * α) + b ^ 2 := by
  have h2 : u ^ (2 * α) = (u ^ α) ^ 2 := by
    rw [← Real.rpow_natCast (u ^ α), ← Real.rpow_mul hu.le]; congr 1; ring
  rw [h2]; exact branchCutDenom_lower α (u ^ α) b

private lemma branchCutDenom_pos {α u b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) (hb : 0 < b) :
    0 < u ^ (2 * α) + 2 * u ^ α * b * Real.cos (π * α) + b ^ 2 := by
  have hc := one_add_cos_pi_mul_pos hα0 hα1
  have hlow := branchCutDenom_ge_rpow (α := α) (b := b) hu
  have hpos : 0 < (1 + Real.cos (π * α)) / 2 * (u ^ α + b) ^ 2 := by
    have := Real.rpow_pos_of_pos hu α; positivity
  linarith

private lemma branchCutDenom_one_pos {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) :
    0 < r ^ (2 * α) + 2 * r ^ α * Real.cos (π * α) + 1 := by
  simpa [mul_one, one_pow] using branchCutDenom_pos hα0 hα1 hr zero_lt_one

/-! ### Spectral Kernel and Log-Polar Cauchy--Goursat Stieltjes Evaluation -/

private noncomputable def mlSpectralKernel (α r : ℝ) : ℝ :=
  (Real.sin (π * α) / π) *
    (r ^ (α - 1) / (r ^ (2 * α) + 2 * r ^ α * Real.cos (π * α) + 1))

private lemma mlSpectralKernel_nonneg {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) :
    0 ≤ mlSpectralKernel α r := by
  have hsin := sin_pi_mul_pos hα0 hα1
  have hden := branchCutDenom_one_pos hα0 hα1 hr
  dsimp only [mlSpectralKernel]; positivity

private lemma integrableOn_mlSpectralKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (mlSpectralKernel α) (Ioi 0) := by
  have hsin := sin_pi_mul_pos hα0 hα1
  have hc := one_add_cos_pi_mul_pos hα0 hα1
  set C : ℝ := (Real.sin (π * α) / π) * (2 / (1 + Real.cos (π * α)))
  have hmeas : AEStronglyMeasurable (mlSpectralKernel α) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine continuousOn_const.mul ((ContinuousOn.rpow_const continuousOn_id
      fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne').div ?_ fun r hr ↦
        (branchCutDenom_one_pos hα0 hα1 (mem_Ioi.mp hr)).ne')
    exact ((ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne').add
      ((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
        fun r hr ↦ Or.inl (mem_Ioi.mp hr).ne')).mul continuousOn_const)).add continuousOn_const
  have h1 : IntegrableOn (mlSpectralKernel α) (Ioc 0 1) := by
    have hpow : IntegrableOn (fun r : ℝ ↦ C * r ^ (α - 1)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < α - 1))).const_mul C
    refine hpow.mono' (hmeas.mono_set Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_of_nonneg (mlSpectralKernel_nonneg hα0 hα1 hr.1)]
    have hge1 : (1 + Real.cos (π * α)) / 2 ≤ r ^ (2 * α) + 2 * r ^ α * Real.cos (π * α) + 1 := by
      have hd : (1 + Real.cos (π * α)) / 2 * (r ^ α + 1) ^ 2 ≤
          r ^ (2 * α) + 2 * r ^ α * Real.cos (π * α) + 1 := by
        simpa [mul_one, one_pow] using branchCutDenom_ge_rpow (α := α) (b := 1) hr.1
      have : (1 : ℝ) ≤ (r ^ α + 1) ^ 2 := by have := Real.rpow_nonneg hr.1.le α; nlinarith
      nlinarith
    dsimp only [mlSpectralKernel, C]
    calc (Real.sin (π * α) / π) *
            (r ^ (α - 1) / (r ^ (2 * α) + 2 * r ^ α * Real.cos (π * α) + 1))
        ≤ (Real.sin (π * α) / π) * (r ^ (α - 1) / ((1 + Real.cos (π * α)) / 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.rpow_nonneg hr.1.le _)
            (by positivity) hge1) (by positivity)
      _ = (Real.sin (π * α) / π) * (2 / (1 + Real.cos (π * α))) * r ^ (α - 1) := by
          field_simp [hc.ne', Real.pi_ne_zero]
  have h2 : IntegrableOn (mlSpectralKernel α) (Ioi 1) := by
    have hpow : IntegrableOn (fun r : ℝ ↦ C * r ^ (-α - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) zero_lt_one).const_mul C
    refine hpow.mono' (hmeas.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := lt_trans zero_lt_one hr
    rw [Real.norm_of_nonneg (mlSpectralKernel_nonneg hα0 hα1 hr0)]
    have hge : (1 + Real.cos (π * α)) / 2 * (r ^ α) ^ 2 ≤
        r ^ (2 * α) + 2 * r ^ α * Real.cos (π * α) + 1 := by
      have hd : (1 + Real.cos (π * α)) / 2 * (r ^ α + 1) ^ 2 ≤
          r ^ (2 * α) + 2 * r ^ α * Real.cos (π * α) + 1 := by
        simpa [mul_one, one_pow] using branchCutDenom_ge_rpow (α := α) (b := 1) hr0
      have : (r ^ α) ^ 2 ≤ (r ^ α + 1) ^ 2 := by have := Real.rpow_nonneg hr0.le α; nlinarith
      nlinarith
    have h2pow : r ^ (α - 1) / (r ^ α) ^ 2 = r ^ (-α - 1) := by
      rw [← Real.rpow_natCast (r ^ α), ← Real.rpow_mul hr0.le, ← Real.rpow_sub hr0]; congr 1; ring
    dsimp only [mlSpectralKernel, C]
    calc (Real.sin (π * α) / π) *
            (r ^ (α - 1) / (r ^ (2 * α) + 2 * r ^ α * Real.cos (π * α) + 1))
        ≤ (Real.sin (π * α) / π) * (r ^ (α - 1) / ((1 + Real.cos (π * α)) / 2 * (r ^ α) ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.rpow_nonneg hr0.le _)
            (by positivity) hge) (by positivity)
      _ = (Real.sin (π * α) / π) * (2 / (1 + Real.cos (π * α))) *
            (r ^ (α - 1) / (r ^ α) ^ 2) := by field_simp [hc.ne', Real.pi_ne_zero]
      _ = (Real.sin (π * α) / π) * (2 / (1 + Real.cos (π * α))) * r ^ (-α - 1) := by rw [h2pow]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]; exact h1.union h2

private lemma integrableOn_mlSpectralKernel_div_add {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs : 0 < s) :
    IntegrableOn (fun r : ℝ ↦ mlSpectralKernel α r / (s + r)) (Ioi 0) := by
  have hK := integrableOn_mlSpectralKernel hα0 hα1
  refine (hK.const_mul s⁻¹).mono'
    (hK.1.mul (measurable_const.add measurable_id).inv.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := mem_Ioi.mp hr
  rw [Real.norm_of_nonneg (div_nonneg (mlSpectralKernel_nonneg hα0 hα1 hr0) (by linarith)),
    div_eq_mul_inv, mul_comm s⁻¹]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hs (by linarith))
    (mlSpectralKernel_nonneg hα0 hα1 hr0)

private lemma cexp_mul_add_one_ne_zero_of_abs_im_le_pi {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {w : ℂ} (hw : |w.im| ≤ π) :
    Complex.exp ((α : ℂ) * w) + 1 ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp ((α : ℂ) * w) = Complex.exp ((π : ℂ) * Complex.I) by
      rw [Complex.exp_pi_mul_I]; exact eq_neg_of_add_eq_zero_left h)
  have him := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.add_im, Complex.I_im, mul_one, Complex.I_re, mul_zero, Complex.intCast_im,
    Complex.intCast_re, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, sub_zero] at him
  have habs1 : |α * w.im| < π := by
    rw [abs_mul, abs_of_pos hα0]
    exact (mul_le_mul_of_nonneg_left hw hα0.le).trans_lt (by nlinarith [Real.pi_pos])
  have hk_abs : (1 : ℝ) ≤ |1 + 2 * (k : ℝ)| := by
    have hki : (1 : ℤ) ≤ |1 + 2 * k| := by
      rcases le_or_gt 0 k with hk0 | hk0
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg (by omega)]; omega
    exact_mod_cast hki
  have habs2 : π ≤ |α * w.im| := by
    rw [show α * w.im = (1 + 2 * (k : ℝ)) * π by linarith, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  linarith

private lemma cexp_sub_ofReal_ne_zero_of_abs_im_le_pi {s : ℝ} (hs : 0 < s)
    {w : ℂ} (hw : |w.im| ≤ π) (hne : w ≠ (Real.log s : ℂ)) :
    Complex.exp w - (s : ℂ) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp w = Complex.exp (Real.log s : ℂ) by
      rw [← Complex.ofReal_exp, Real.exp_log hs]; exact sub_eq_zero.mp h)
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one,
    add_zero, zero_mul, Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, sub_zero] at him
  have hk0 : k = 0 := by
    have hle : |(k : ℝ)| * (2 * π) ≤ π := by
      have h2pi : (0 : ℝ) < 2 * π := by positivity
      have : |w.im| = |(k : ℝ)| * (2 * π) := by
        rw [show w.im = (k : ℝ) * (2 * π) by linarith, abs_mul, abs_of_pos h2pi]
      linarith
    have hki : |k| < 1 := by exact_mod_cast (by nlinarith [Real.pi_pos] : |(k : ℝ)| < 1)
    rcases le_or_gt 0 k with h0 | h0
    · rw [abs_of_nonneg h0] at hki; omega
    · rw [abs_of_neg h0] at hki; omega
  subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at hk; exact hne hk

private noncomputable def mlLogKernel (α s : ℝ) (w : ℂ) : ℂ :=
  if w = (Real.log s : ℂ) then
    ((α : ℂ) * ((s ^ α : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) + 1) ^ 2) / (s : ℂ)
  else
    (Complex.exp ((α : ℂ) * w) / (Complex.exp ((α : ℂ) * w) + 1) -
      ((s ^ α / (s ^ α + 1) : ℝ) : ℂ)) / (Complex.exp w - (s : ℂ))

private lemma mlLogKernel_continuousAt_log {α s : ℝ} (hs : 0 < s) :
    ContinuousAt (mlLogKernel α s) (Real.log s : ℂ) := by
  set w₀ : ℂ := (Real.log s : ℂ)
  set c₀ : ℂ := ((s ^ α / (s ^ α + 1) : ℝ) : ℂ)
  let N : ℂ → ℂ := fun w ↦ Complex.exp ((α : ℂ) * w) / (Complex.exp ((α : ℂ) * w) + 1) - c₀
  let D : ℂ → ℂ := fun w ↦ Complex.exp w - (s : ℂ)
  have hew₀ : Complex.exp w₀ = (s : ℂ) := by rw [← Complex.ofReal_exp, Real.exp_log hs]
  have heαw₀ : Complex.exp ((α : ℂ) * w₀) = ((s ^ α : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hs, mul_comm]
  have hsα_ne : ((s ^ α : ℝ) : ℂ) + 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by have := Real.rpow_pos_of_pos hs α; positivity)
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp ((α : ℂ) * w))
      (Complex.exp ((α : ℂ) * w₀) * (α : ℂ)) w₀ := by
    have hmul : HasDerivAt (fun w : ℂ ↦ (α : ℂ) * w) (α : ℂ) w₀ := by
      simpa using (hasDerivAt_id w₀).const_mul (α : ℂ)
    exact (Complex.hasDerivAt_exp ((α : ℂ) * w₀)).comp w₀ hmul
  have hdN : HasDerivAt N ((α : ℂ) * ((s ^ α : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) + 1) ^ 2) w₀ := by
    refine ((h1.div (h1.add_const 1) (by rw [heαw₀]; exact hsα_ne)).sub_const c₀).congr_deriv ?_
    rw [heαw₀]; ring
  have hdD : HasDerivAt D (s : ℂ) w₀ := by
    have h := (Complex.hasDerivAt_exp w₀).sub_const (s : ℂ)
    rwa [hew₀] at h
  have hN_sl : Tendsto (fun w : ℂ ↦ (w - w₀)⁻¹ * N w) (𝓝[≠] w₀)
      (𝓝 ((α : ℂ) * ((s ^ α : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) + 1) ^ 2)) := by
    have hNw₀ : N w₀ = 0 := by dsimp only [N, c₀]; rw [heαw₀]; push_cast; ring
    refine (hasDerivAt_iff_tendsto_slope.mp hdN).congr fun w ↦ ?_
    rw [slope_def_field, hNw₀, sub_zero, div_eq_inv_mul]
  have hD_sl : Tendsto (fun w : ℂ ↦ (w - w₀)⁻¹ * D w) (𝓝[≠] w₀) (𝓝 (s : ℂ)) := by
    have hDw₀ : D w₀ = 0 := by dsimp only [D]; rw [hew₀, sub_self]
    refine (hasDerivAt_iff_tendsto_slope.mp hdD).congr fun w ↦ ?_
    rw [slope_def_field, hDw₀, sub_zero, div_eq_inv_mul]
  have hval : mlLogKernel α s w₀ =
      ((α : ℂ) * ((s ^ α : ℝ) : ℂ) / (((s ^ α : ℝ) : ℂ) + 1) ^ 2) / (s : ℂ) := by
    simp [mlLogKernel, w₀]
  have hnhds : Tendsto (mlLogKernel α s) (𝓝[≠] w₀) (𝓝 (mlLogKernel α s w₀)) := by
    rw [hval]
    refine (hN_sl.div hD_sl (Complex.ofReal_ne_zero.mpr hs.ne')).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hne : w ≠ w₀ := Set.mem_compl_singleton_iff.mp hw
    dsimp only [mlLogKernel, Pi.div_apply, N, D, c₀]
    rw [ite_eq_right hne]
    field_simp [sub_ne_zero.mpr hne]
  exact continuousAt_iff_punctured_nhds.mpr hnhds

private lemma mlLogKernel_differentiableAt {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s)
    {w : ℂ} (hw : |w.im| ≤ π) (hne : w ≠ (Real.log s : ℂ)) :
    DifferentiableAt ℂ (mlLogKernel α s) w := by
  have h1 : DifferentiableAt ℂ (fun z ↦ Complex.exp ((α : ℂ) * z)) w :=
    Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_id.const_mul (α : ℂ))
  have hd := ((h1.div (h1.add_const 1)
    (cexp_mul_add_one_ne_zero_of_abs_im_le_pi hα0 hα1 hw)).sub_const
    ((s ^ α / (s ^ α + 1) : ℝ) : ℂ)).div
    (Complex.differentiable_exp.differentiableAt.sub_const (s : ℂ))
    (cexp_sub_ofReal_ne_zero_of_abs_im_le_pi hs hw hne)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hne] with z hz
  dsimp only [mlLogKernel, Pi.div_apply, Pi.sub_apply]; rw [ite_eq_right hz]

private lemma mlLogKernel_horiz_diff {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) (x : ℝ) :
    mlLogKernel α s ((x : ℂ) + (-π : ℝ) * Complex.I) -
        mlLogKernel α s ((x : ℂ) + (π : ℝ) * Complex.I) =
      2 * Complex.I * (Real.sin (π * α) : ℂ) *
        ((Real.exp (α * x) / ((Real.exp x + s) *
          (Real.exp (2 * α * x) + 2 * Real.exp (α * x) * Real.cos (π * α) + 1)) : ℝ) : ℂ) := by
  have hne1 : (x : ℂ) + (-π : ℝ) * Complex.I ≠ (Real.log s : ℂ) := fun h ↦ by
    have := congrArg Complex.im h; simp [Real.pi_ne_zero] at this
  have hne2 : (x : ℂ) + (π : ℝ) * Complex.I ≠ (Real.log s : ℂ) := fun h ↦ by
    have := congrArg Complex.im h; simp [Real.pi_ne_zero] at this
  dsimp only [mlLogKernel]; rw [ite_eq_right hne1, ite_eq_right hne2]
  set a : ℂ := (Real.exp (α * x) : ℂ)
  set e : ℂ := Complex.exp (((π * α : ℝ) : ℂ) * Complex.I)
  set e' : ℂ := Complex.exp (-(((π * α : ℝ) : ℂ) * Complex.I))
  have hex1 : Complex.exp ((x : ℂ) + (-π : ℝ) * Complex.I) = -(Real.exp x : ℂ) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
      Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg, mul_one]
  have hex2 : Complex.exp ((x : ℂ) + (π : ℝ) * Complex.I) = -(Real.exp x : ℂ) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_pi_mul_I, mul_neg, mul_one]
  have hαx1 : Complex.exp ((α : ℂ) * ((x : ℂ) + (-π : ℝ) * Complex.I)) = a * e' := by
    dsimp only [a, e']
    rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 2; push_cast; ring
  have hαx2 : Complex.exp ((α : ℂ) * ((x : ℂ) + (π : ℝ) * Complex.I)) = a * e := by
    dsimp only [a, e]
    rw [mul_add, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 2; push_cast; ring
  have hE1 : a * e' + 1 ≠ 0 := by
    rw [← hαx1]
    exact cexp_mul_add_one_ne_zero_of_abs_im_le_pi hα0 hα1 (by simp [abs_of_pos Real.pi_pos])
  have hE2 : a * e + 1 ≠ 0 := by
    rw [← hαx2]
    exact cexp_mul_add_one_ne_zero_of_abs_im_le_pi hα0 hα1 (by simp [abs_of_pos Real.pi_pos])
  have hDpos : (Real.exp x : ℂ) + (s : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hprod : (a * e' + 1) * (a * e + 1) =
      ((Real.exp (2 * α * x) + 2 * Real.exp (α * x) * Real.cos (π * α) + 1 : ℝ) : ℂ) := by
    have he_inv : e' * e = 1 := by
      dsimp only [e, e']; rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hcos : e + e' = 2 * (Real.cos (π * α) : ℂ) := by
      dsimp only [e, e']; rw [Complex.ofReal_cos, Complex.cos, ← neg_mul]; ring
    have hsq : a * a = (Real.exp (2 * α * x) : ℂ) := by
      dsimp only [a]; rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    rw [Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_one]
    change (a * e' + 1) * (a * e + 1) =
      (Real.exp (2 * α * x) : ℂ) + 2 * a * (Real.cos (π * α) : ℂ) + 1
    linear_combination a * a * he_inv + a * hcos + hsq
  have hsin : e - e' = 2 * Complex.I * (Real.sin (π * α) : ℂ) := by
    dsimp only [e, e']
    rw [Complex.ofReal_sin, Complex.sin, ← neg_mul]
    linear_combination -(Complex.exp (-((π * α : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((π * α : ℝ) : ℂ) * Complex.I)) * Complex.I_sq
  have hrhs : ((Real.exp (α * x) / ((Real.exp x + s) *
      (Real.exp (2 * α * x) + 2 * Real.exp (α * x) * Real.cos (π * α) + 1)) : ℝ) : ℂ) =
      a / (((Real.exp x : ℂ) + (s : ℂ)) * ((a * e' + 1) * (a * e + 1))) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, ← hprod]
  have hneg_den : -(Real.exp x : ℂ) - (s : ℂ) = -((Real.exp x : ℂ) + (s : ℂ)) := by ring
  rw [hex1, hex2, hαx1, hαx2, hneg_den, hrhs]
  field_simp [hDpos, hE1, hE2]
  linear_combination a * hsin

private lemma tendsto_mlLogKernel_edges {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    Tendsto (fun M : ℝ ↦ Complex.I • ∫ y : ℝ in (-π)..π, mlLogKernel α s ((M : ℂ) + y * Complex.I))
        atTop (𝓝 0) ∧
    Tendsto (fun M : ℝ ↦ Complex.I • ∫ y : ℝ in (-π)..π, mlLogKernel α s ((-M : ℝ) + y * Complex.I))
        atTop (𝓝 (2 * (π : ℂ) * Complex.I * (((s ^ α / (s ^ α + 1) : ℝ) : ℂ) / (s : ℂ)))) := by
  set c₀ : ℂ := ((s ^ α / (s ^ α + 1) : ℝ) : ℂ)
  constructor
  · rw [show (0 : ℂ) = Complex.I • (0 : ℂ) by simp]
    refine tendsto_const_nhds.smul (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    have hdom_r : Tendsto (fun M : ℝ ↦ 2 * (2 + ‖c₀‖) * Real.exp (-M) * (2 * π))
        atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
        (2 * (2 + ‖c₀‖))).mul_const (2 * π)
    refine squeeze_zero_norm' ?_ hdom_r
    filter_upwards [eventually_ge_atTop (max (max (|Real.log s| + 1) (Real.log (2 * s)))
      (Real.log 2 / α))] with M hM
    have hM1 : |Real.log s| + 1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
    have heM : 2 * s ≤ Real.exp M := by
      rw [← Real.exp_log (by positivity : 0 < 2 * s)]
      exact Real.exp_le_exp.mpr (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM)
    have heαM : 2 ≤ Real.exp (α * M) := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr (by
        have := le_trans (le_max_right _ _) hM; rw [div_le_iff₀ hα0] at this; linarith)
    rw [norm_norm]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ ↦ mlLogKernel α s ((M : ℂ) + (y : ℂ) * Complex.I))
      (a := -π) (b := π) (C := 2 * (2 + ‖c₀‖) * Real.exp (-M)) fun y _ ↦ ?_
    · simpa [abs_of_pos (by linarith [Real.pi_pos] : 0 < π - -π),
        show π - -π = 2 * π by ring] using hle
    · set z : ℂ := (M : ℂ) + (y : ℂ) * Complex.I
      have hne : z ≠ (Real.log s : ℂ) := fun h ↦ by
        have hre := congrArg Complex.re h; simp [z] at hre; linarith [le_abs_self (Real.log s)]
      dsimp only [mlLogKernel]; rw [ite_eq_right hne, norm_div]
      have hD : Real.exp M / 2 ≤ ‖Complex.exp z - (s : ℂ)‖ := by
        have htri := norm_sub_norm_le (Complex.exp z) (s : ℂ)
        rw [Complex.norm_exp, show z.re = M by simp [z], Complex.norm_real,
          Real.norm_of_nonneg hs.le] at htri
        linarith
      have hE : Real.exp (α * M) / 2 ≤ ‖Complex.exp ((α : ℂ) * z) + 1‖ := by
        have htri := norm_sub_norm_le (Complex.exp ((α : ℂ) * z)) (-1 : ℂ)
        rw [sub_neg_eq_add, Complex.norm_exp, show ((α : ℂ) * z).re = α * M by simp [z],
          norm_neg, norm_one] at htri
        linarith
      have hN : ‖Complex.exp ((α : ℂ) * z) / (Complex.exp ((α : ℂ) * z) + 1) - c₀‖ ≤
          2 + ‖c₀‖ := by
        refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
        rw [norm_div, Complex.norm_exp, show ((α : ℂ) * z).re = α * M by simp [z],
          div_le_iff₀ (lt_of_lt_of_le (by positivity) hE)]
        linarith
      calc ‖Complex.exp ((α : ℂ) * z) / (Complex.exp ((α : ℂ) * z) + 1) - c₀‖ /
              ‖Complex.exp z - (s : ℂ)‖
          ≤ (2 + ‖c₀‖) / (Real.exp M / 2) := div_le_div₀ (by positivity) hN (by positivity) hD
        _ = 2 * (2 + ‖c₀‖) * Real.exp (-M) := by rw [Real.exp_neg]; field_simp
  · have hconst : 2 * (π : ℂ) * Complex.I * (c₀ / (s : ℂ)) =
        Complex.I • ∫ _y : ℝ in (-π)..π, (c₀ / (s : ℂ)) := by
      simp only [intervalIntegral.integral_const, Complex.real_smul, smul_eq_mul]; push_cast; ring
    rw [hconst]; refine tendsto_const_nhds.smul ?_
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun M : ℝ ↦
        ((4 / s) * Real.exp (-(α * M)) + (2 * ‖c₀‖ / s ^ 2) * Real.exp (-M)) * (2 * π))
        atTop (𝓝 0) := by
      have h1 := (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα0))).const_mul (4 / s)
      have h2 := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (2 * ‖c₀‖ / s ^ 2)
      simpa using (h1.add h2).mul_const (2 * π)
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_ge_atTop (max (max (|Real.log s| + 1) (Real.log (2 / s)))
      (Real.log 2 / α))] with M hM
    have hM1 : |Real.log s| + 1 ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
    have heM : Real.exp (-M) ≤ s / 2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos M)]
      have hle : 2 / s ≤ Real.exp M := by
        rw [← Real.exp_log (by positivity : 0 < 2 / s)]
        exact Real.exp_le_exp.mpr (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM)
      have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ s / 2)
      have hl : s / 2 * (2 / s) = 1 := by field_simp [hs.ne']
      linarith
    have heαM : Real.exp (-(α * M)) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have hle : 2 ≤ Real.exp (α * M) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        exact Real.exp_le_exp.mpr (by
          have := le_trans (le_max_right _ _) hM; rw [div_le_iff₀ hα0] at this; linarith)
      linarith
    have hint_q : IntervalIntegrable
        (fun y : ℝ ↦ mlLogKernel α s ((-M : ℝ) + (y : ℂ) * Complex.I)) volume (-π) π := by
      have hline : Continuous (fun y : ℝ ↦ ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
      refine ContinuousOn.intervalIntegrable fun y hy ↦ ?_
      rw [uIcc_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at hy
      have hne : ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I ≠ (Real.log s : ℂ) := fun h ↦ by
        have hre := congrArg Complex.re h; simp at hre; linarith [neg_le_abs (Real.log s)]
      have hcont_at : ContinuousAt
          (fun y : ℝ ↦ mlLogKernel α s (((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I)) y :=
        ContinuousAt.comp (g := mlLogKernel α s)
          (f := fun y : ℝ ↦ ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I)
          (mlLogKernel_differentiableAt hα0 hα1 hs (by simpa using abs_le.mpr hy) hne).continuousAt
          hline.continuousAt
      exact hcont_at.continuousWithinAt
    rw [norm_norm, ← intervalIntegral.integral_sub hint_q intervalIntegrable_const]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ ↦ mlLogKernel α s ((-M : ℝ) + (y : ℂ) * Complex.I) - c₀ / (s : ℂ))
      (a := -π) (b := π)
      (C := (4 / s) * Real.exp (-(α * M)) + (2 * ‖c₀‖ / s ^ 2) * Real.exp (-M)) fun y _ ↦ ?_
    · simpa [abs_of_pos (by linarith [Real.pi_pos] : 0 < π - -π),
        show π - -π = 2 * π by ring] using hle
    · set z : ℂ := ((-M : ℝ) : ℂ) + (y : ℂ) * Complex.I
      have hne : z ≠ (Real.log s : ℂ) := fun h ↦ by
        have hre := congrArg Complex.re h; simp [z] at hre; linarith [neg_le_abs (Real.log s)]
      have hαz_re : ((α : ℂ) * z).re = -(α * M) := by simp [z, mul_neg]
      have hD : s / 2 ≤ ‖Complex.exp z - (s : ℂ)‖ := by
        have htri := norm_sub_norm_le (s : ℂ) (Complex.exp z)
        rw [norm_sub_rev, Complex.norm_exp, show z.re = -M by simp [z], Complex.norm_real,
          Real.norm_of_nonneg hs.le] at htri
        linarith
      have hE : 1 / 2 ≤ ‖Complex.exp ((α : ℂ) * z) + 1‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (-Complex.exp ((α : ℂ) * z))
        rw [sub_neg_eq_add, add_comm, norm_neg, norm_one, Complex.norm_exp, hαz_re] at htri
        linarith
      have hDne : Complex.exp z - (s : ℂ) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hD)
      have hEne : Complex.exp ((α : ℂ) * z) + 1 ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hE)
      have hsplit : mlLogKernel α s z - c₀ / (s : ℂ) =
          Complex.exp ((α : ℂ) * z) /
              ((Complex.exp z - (s : ℂ)) * (Complex.exp ((α : ℂ) * z) + 1)) -
            c₀ * Complex.exp z / ((s : ℂ) * (Complex.exp z - (s : ℂ))) := by
        dsimp only [mlLogKernel]; rw [ite_eq_right hne]
        field_simp [hDne, hEne, Complex.ofReal_ne_zero.mpr hs.ne']; ring
      rw [hsplit]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div, norm_mul, Complex.norm_exp, hαz_re]
        calc Real.exp (-(α * M)) /
                (‖Complex.exp z - (s : ℂ)‖ * ‖Complex.exp ((α : ℂ) * z) + 1‖)
            ≤ Real.exp (-(α * M)) / (s / 2 * (1 / 2)) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
                (mul_le_mul hD hE (by positivity) (norm_nonneg _))
          _ = 4 / s * Real.exp (-(α * M)) := by ring
      · rw [norm_div, norm_mul, norm_mul, Complex.norm_exp, show z.re = -M by simp [z],
          (show ‖(s : ℂ)‖ = s by rw [Complex.norm_real, Real.norm_of_nonneg hs.le])]
        calc ‖c₀‖ * Real.exp (-M) / (s * ‖Complex.exp z - (s : ℂ)‖)
            ≤ ‖c₀‖ * Real.exp (-M) / (s * (s / 2)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hD hs.le)
          _ = 2 * ‖c₀‖ / s ^ 2 * Real.exp (-M) := by ring

private lemma integral_mlSpectralKernel_div_add {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs : 0 < s) :
    (∫ r in Ioi (0 : ℝ), mlSpectralKernel α r / (s + r)) = s ^ (α - 1) / (s ^ α + 1) := by
  let h : ℝ → ℝ := fun x ↦ Real.exp (α * x) / ((Real.exp x + s) *
    (Real.exp (2 * α * x) + 2 * Real.exp (α * x) * Real.cos (π * α) + 1))
  have himg : Real.exp '' univ = Ioi (0 : ℝ) := by
    ext r; simp only [mem_image, mem_univ, true_and, mem_Ioi]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ Real.exp_pos x, fun hr ↦ ⟨Real.log r, Real.exp_log hr⟩⟩
  have hcov_eq : ∀ x : ℝ, |Real.exp x| • (mlSpectralKernel α (Real.exp x) / (s + Real.exp x)) =
      (Real.sin (π * α) / π) * h x := fun x ↦ by
    have hexp := Real.exp_pos x
    have h1 : Real.exp x ^ (α - 1) = Real.exp (α * x) / Real.exp x := by
      rw [Real.rpow_def_of_pos hexp, Real.log_exp, mul_sub, mul_one, Real.exp_sub, mul_comm x α]
    have h2 : Real.exp x ^ α = Real.exp (α * x) := by
      rw [Real.rpow_def_of_pos hexp, Real.log_exp, mul_comm]
    have h3 : Real.exp x ^ (2 * α) = Real.exp (2 * α * x) := by
      rw [Real.rpow_def_of_pos hexp, Real.log_exp, mul_comm]
    dsimp only [mlSpectralKernel, h]; rw [smul_eq_mul, abs_of_pos hexp, h1, h2, h3]
    field_simp [hexp.ne']; ring
  have hh_int : Integrable h volume := by
    have hcov := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn
      (fun r : ℝ ↦ mlSpectralKernel α r / (s + r))).mp
      (by rw [himg]; exact integrableOn_mlSpectralKernel_div_add hα0 hα1 hs)
    rw [integrableOn_univ] at hcov
    refine (hcov.const_mul (π / Real.sin (π * α))).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [hcov_eq x]; field_simp [(sin_pi_mul_pos hα0 hα1).ne', Real.pi_ne_zero]
  have hrect : ∀ M : ℝ,
      (∫ x : ℝ in (-M)..M, mlLogKernel α s ((x : ℂ) + (-π : ℝ) * Complex.I)) -
      (∫ x : ℝ in (-M)..M, mlLogKernel α s ((x : ℂ) + (π : ℝ) * Complex.I)) +
      Complex.I • (∫ y : ℝ in (-π)..π, mlLogKernel α s ((M : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y : ℝ in (-π)..π, mlLogKernel α s ((-M : ℝ) + (y : ℂ) * Complex.I)) = 0 :=
    fun M ↦ by
      have hpi : -π ≤ π := by linarith [Real.pi_pos]
      exact Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
        (mlLogKernel α s) ⟨-M, -π⟩ ⟨M, π⟩ {(Real.log s : ℂ)} (countable_singleton _)
        (fun w hw ↦ by
          rw [Complex.mem_reProdIm, uIcc_of_le hpi] at hw
          by_cases heq : w = (Real.log s : ℂ)
          · subst heq; exact (mlLogKernel_continuousAt_log hs).continuousWithinAt
          · exact (mlLogKernel_differentiableAt hα0 hα1 hs (abs_le.mpr hw.2)
              heq).continuousAt.continuousWithinAt)
        (fun w hw ↦ by
          have h2 := hw.1.2
          rw [min_eq_left hpi, max_eq_right hpi] at h2
          exact mlLogKernel_differentiableAt hα0 hα1 hs
            (abs_le.mpr ⟨h2.1.le, h2.2.le⟩) (by simpa using hw.2))
  have hhoriz : Tendsto (fun M : ℝ ↦
        (∫ x : ℝ in (-M)..M, mlLogKernel α s ((x : ℂ) + (-π : ℝ) * Complex.I)) -
        (∫ x : ℝ in (-M)..M, mlLogKernel α s ((x : ℂ) + (π : ℝ) * Complex.I)))
      atTop (𝓝 (2 * Complex.I * (Real.sin (π * α) : ℂ) * ((∫ x : ℝ, h x : ℝ) : ℂ))) := by
    have ht := (tendsto_const_nhds (x := 2 * Complex.I * (Real.sin (π * α) : ℂ))).mul
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (intervalIntegral_tendsto_integral hh_int tendsto_neg_atTop_atBot tendsto_id))
    refine ht.congr fun M ↦ ?_
    have hc_edge : ∀ c : ℝ, c ≠ 0 → |c| ≤ π →
        IntervalIntegrable (fun x : ℝ ↦ mlLogKernel α s ((x : ℂ) + (c : ℂ) * Complex.I))
          volume (-M) M := fun c hc hcpi ↦ by
      have hline : Continuous (fun x : ℝ ↦ (x : ℂ) + (c : ℂ) * Complex.I) := by fun_prop
      refine ContinuousOn.intervalIntegrable fun x _ ↦ ?_
      have hne : (x : ℂ) + (c : ℂ) * Complex.I ≠ (Real.log s : ℂ) := fun heq ↦ by
        have := congrArg Complex.im heq; simp [hc] at this
      have hcont_at : ContinuousAt
          (fun x : ℝ ↦ mlLogKernel α s ((x : ℂ) + (c : ℂ) * Complex.I)) x :=
        ContinuousAt.comp (g := mlLogKernel α s)
          (f := fun x : ℝ ↦ (x : ℂ) + (c : ℂ) * Complex.I)
          (mlLogKernel_differentiableAt hα0 hα1 hs (by simpa using hcpi) hne).continuousAt
          hline.continuousAt
      exact hcont_at.continuousWithinAt
    rw [← intervalIntegral.integral_sub (hc_edge (-π) (neg_ne_zero.mpr Real.pi_ne_zero)
        (by simp [abs_of_pos Real.pi_pos]))
      (hc_edge π Real.pi_ne_zero (by simp [abs_of_pos Real.pi_pos]))]
    simp_rw [mlLogKernel_horiz_diff hα0 hα1 hs, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
    rfl
  obtain ⟨hright, hleft⟩ := tendsto_mlLogKernel_edges hα0 hα1 hs
  have heq_c : 2 * Complex.I * (Real.sin (π * α) : ℂ) * ((∫ x : ℝ, h x : ℝ) : ℂ) =
      2 * (π : ℂ) * Complex.I * (((s ^ α / (s ^ α + 1) : ℝ) : ℂ) / (s : ℂ)) := by
    have huniq := tendsto_nhds_unique ((hhoriz.add hright).sub hleft)
      (tendsto_const_nhds.congr fun M ↦ (hrect M).symm)
    rw [add_zero] at huniq; exact sub_eq_zero.mp huniq
  have hc_cancel : (Real.sin (π * α) : ℂ) * ((∫ x : ℝ, h x : ℝ) : ℂ) =
      (π : ℂ) * (((s ^ α / (s ^ α + 1) : ℝ) : ℂ) / (s : ℂ)) :=
    mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by linear_combination heq_c)
  have hr := congrArg Complex.re hc_cancel
  rw [← Complex.ofReal_mul, Complex.ofReal_re, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    Complex.ofReal_re] at hr
  rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
    setIntegral_univ, integral_congr_ae (ae_of_all _ hcov_eq), integral_const_mul]
  have hpow : s ^ α / s = s ^ (α - 1) := by rw [Real.rpow_sub hs, Real.rpow_one]
  calc (Real.sin (π * α) / π) * ∫ x : ℝ, h x
      = (Real.sin (π * α) * ∫ x : ℝ, h x) / π := by ring
    _ = (π * (s ^ α / (s ^ α + 1) / s)) / π := by rw [hr]
    _ = (s ^ α / s) / (s ^ α + 1) := by field_simp [Real.pi_ne_zero, hs.ne']
    _ = s ^ (α - 1) / (s ^ α + 1) := by rw [hpow]

/-! ### Pollard / Gorenflo--Mainardi Branch-Cut Representation -/

private lemma mittagLefflerOne_neg_rpow_eq_integral_mlSpectralKernel {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    mittagLefflerOne α (-t ^ α) =
      ∫ r in Ioi (0 : ℝ), Real.exp (-t * r) * mlSpectralKernel α r := by
  let g : ℝ → ℝ := fun u ↦ ∫ r in Ioi (0 : ℝ), Real.exp (-u * r) * mlSpectralKernel α r
  have hK_int := integrableOn_mlSpectralKernel hα0 hα1
  have hK_meas : Measurable (mlSpectralKernel α) :=
    measurable_const.mul ((measurable_id.pow_const (α - 1)).div
      (((measurable_id.pow_const (2 * α)).add
        ((measurable_const.mul (measurable_id.pow_const α)).mul measurable_const)).add
        measurable_const))
  have hg_cont : ContinuousOn g (Ioi 0) :=
    continuousOn_of_dominated
      (fun u _ ↦ (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hK_int.1)
      (fun u hu ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (mlSpectralKernel_nonneg hα0 hα1 (mem_Ioi.mp hr)))]
        exact mul_le_of_le_one_left (mlSpectralKernel_nonneg hα0 hα1 (mem_Ioi.mp hr))
          (Real.exp_le_one_iff.mpr (by nlinarith [(mem_Ioi.mp hu).le, (mem_Ioi.mp hr).le])))
      hK_int
      (ae_of_all _ fun _ ↦
        ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul
          continuous_const).continuousOn)
  have hg_lap : ∀ s : ℝ, 0 < s →
      IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * g u) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * g u) = s ^ (α - 1) / (s ^ α + 1) := fun s hs ↦ by
    have hgu_int : ∀ u > 0,
        IntegrableOn (fun r : ℝ ↦ Real.exp (-u * r) * mlSpectralKernel α r) (Ioi 0) :=
      fun u hu ↦ hK_int.mono' ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hK_int.1) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (mlSpectralKernel_nonneg hα0 hα1 (mem_Ioi.mp hr)))]
        exact mul_le_of_le_one_left (mlSpectralKernel_nonneg hα0 hα1 (mem_Ioi.mp hr))
          (Real.exp_le_one_iff.mpr (by nlinarith [hu.le, (mem_Ioi.mp hr).le])))
    have hint_g : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u) * g u) (Ioi 0) := by
      refine ((integrableOn_exp_neg_mul_Ioi hs).mul_const
        (∫ r in Ioi (0 : ℝ), mlSpectralKernel α r)).mono'
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
          (hg_cont.aestronglyMeasurable measurableSet_Ioi)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hgnn : 0 ≤ g u := setIntegral_nonneg measurableSet_Ioi fun r hr ↦
        mul_nonneg (Real.exp_pos _).le (mlSpectralKernel_nonneg hα0 hα1 (mem_Ioi.mp hr))
      have hgle : g u ≤ ∫ r in Ioi (0 : ℝ), mlSpectralKernel α r :=
        setIntegral_mono_on (hgu_int u (mem_Ioi.mp hu)) hK_int measurableSet_Ioi fun r hr ↦
          mul_le_of_le_one_left (mlSpectralKernel_nonneg hα0 hα1 (mem_Ioi.mp hr))
            (Real.exp_le_one_iff.mpr (by nlinarith [(mem_Ioi.mp hu).le, (mem_Ioi.mp hr).le]))
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hgnn), neg_mul]
      exact mul_le_mul_of_nonneg_left hgle (Real.exp_pos _).le
    refine ⟨hint_g, ?_⟩
    let F : ℝ → ℝ → ℝ := fun u r ↦ Real.exp (-(s + r) * u) * mlSpectralKernel α r
    have hprod_int : Integrable (Function.uncurry F)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hm : Measurable (Function.uncurry F) :=
        (Real.measurable_exp.comp
          ((measurable_const.add measurable_snd).neg.mul measurable_fst)).mul
          (hK_meas.comp measurable_snd)
      rw [integrable_prod_iff' hm.aestronglyMeasurable]
      refine ⟨by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        exact IntegrableOn.congr_fun
          ((integrableOn_exp_neg_mul_Ioi (by linarith [mem_Ioi.mp hr] : 0 < s + r)).mul_const
            (mlSpectralKernel α r))
          (fun u _ ↦ by dsimp only [Function.uncurry_apply_pair, F]; rw [neg_mul])
          measurableSet_Ioi, ?_⟩
      refine (integrableOn_mlSpectralKernel_div_add hα0 hα1 hs).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hsr : 0 < s + r := by linarith [mem_Ioi.mp hr]
      have hcongr : (∫ u in Ioi (0 : ℝ), ‖Function.uncurry F (u, r)‖) =
          (∫ u in Ioi (0 : ℝ), Real.exp (-((s + r) * u))) * mlSpectralKernel α r := by
        rw [← integral_mul_const]
        refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
        dsimp only [Function.uncurry_apply_pair, F]
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (mlSpectralKernel_nonneg hα0 hα1 (mem_Ioi.mp hr))), neg_mul]
      rw [hcongr, integral_exp_neg_mul_Ioi hsr, inv_mul_eq_div]
    have hlhs : (∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * g u) =
        ∫ u in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), F u r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      dsimp only [g, F]; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hlhs, integral_integral_swap hprod_int, ← integral_mlSpectralKernel_div_add hα0 hα1 hs]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hsr : 0 < s + r := by linarith [mem_Ioi.mp hr]
    dsimp only [F]
    rw [integral_mul_const, show (∫ u in Ioi (0 : ℝ), Real.exp (-(s + r) * u)) = (s + r)⁻¹ by
      simpa only [neg_mul] using integral_exp_neg_mul_Ioi hsr, inv_mul_eq_div]
  have hbound : ∀ n : ℕ, |(-1 : ℝ)| < ((2 : ℝ) + n) ^ α := fun n ↦ by
    rw [abs_neg, abs_one]
    exact Real.one_lt_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hα0
  have h1_base : IntegrableOn (fun u : ℝ ↦
      Real.exp (-(2 : ℝ) * u) * mittagLefflerOne α (-u ^ α)) (Ioi 0) := by
    simpa only [neg_one_mul] using
      integrableOn_exp_neg_mul_mittagLefflerOne (w := -1) hα0 (by norm_num : (0 : ℝ) < 2)
        (by simpa using hbound 0)
  have hdiff_int : IntegrableOn (fun u : ℝ ↦
      Real.exp (-((2 : ℝ) * u)) • (mittagLefflerOne α (-u ^ α) - g u)) (Ioi 0) :=
    IntegrableOn.congr_fun (h1_base.sub (hg_lap 2 (by norm_num)).1)
      (fun _ _ ↦ by simp only [Pi.sub_apply, smul_eq_mul, neg_mul]; ring) measurableSet_Ioi
  have hdiff_lap : ∀ n : ℕ, (∫ u in Ioi (0 : ℝ), Real.exp (-(((2 : ℝ) + n) * u)) •
      (mittagLefflerOne α (-u ^ α) - g u)) = 0 := fun n ↦ by
    have hs : 0 < (2 : ℝ) + n := by positivity
    have h1_int : IntegrableOn (fun u : ℝ ↦
        Real.exp (-((2 : ℝ) + n) * u) * mittagLefflerOne α (-u ^ α)) (Ioi 0) := by
      simpa only [neg_one_mul] using
        integrableOn_exp_neg_mul_mittagLefflerOne (w := -1) hα0 hs (hbound n)
    have hcongr : (∫ u in Ioi (0 : ℝ), Real.exp (-(((2 : ℝ) + n) * u)) •
          (mittagLefflerOne α (-u ^ α) - g u)) =
        ∫ u in Ioi (0 : ℝ), (Real.exp (-((2 : ℝ) + n) * u) * mittagLefflerOne α (-u ^ α) -
          Real.exp (-((2 : ℝ) + n) * u) * g u) :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp only [smul_eq_mul, neg_mul]; ring
    have h1_val : (∫ u in Ioi (0 : ℝ), Real.exp (-((2 : ℝ) + n) * u) *
        mittagLefflerOne α (-u ^ α)) = ((2 : ℝ) + n) ^ (α - 1) / (((2 : ℝ) + n) ^ α + 1) := by
      simpa only [neg_one_mul, sub_neg_eq_add] using
        integral_exp_neg_mul_mittagLefflerOne (w := -1) hα0 hs (hbound n)
    rw [hcongr, integral_sub h1_int (hg_lap _ hs).1, h1_val, (hg_lap _ hs).2, sub_self]
  have hae : (fun u : ℝ ↦ mittagLefflerOne α (-u ^ α)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    filter_upwards [ae_eq_zero_of_laplace_eq_zero_nat hdiff_int hdiff_lap] with u hu
    exact sub_eq_zero.mp hu
  exact eq_of_continuousOn_Ioi_of_ae_eq
    ((contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
      (ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne').neg)
    hg_cont hae ht

/-- Pollard / Gorenflo--Mainardi positive branch-cut integral representation of the one-parameter
Mittag-Leffler function on the negative real axis: for $0 < \alpha < 1$ and $\chi > 0$,
$$E_\alpha(-\chi) = \frac{\sin(\pi \alpha)}{\pi} \int_0^\infty
\frac{\chi\, u^{\alpha - 1} e^{-u}}{u^{2\alpha} + 2 u^\alpha \chi \cos(\pi\alpha)
+ \chi^2}\,du.$$ -/
theorem mittagLefflerOne_neg_eq_branchCutIntegral {α χ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hχ : 0 < χ) :
    mittagLefflerOne α (-χ) = (Real.sin (π * α) / π) *
      ∫ u in Ioi (0 : ℝ),
        χ * u ^ (α - 1) * Real.exp (-u) /
          (u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2) := by
  set t : ℝ := χ ^ (1 / α)
  have ht : 0 < t := Real.rpow_pos_of_pos hχ _
  have htα : t ^ α = χ := by rw [← Real.rpow_mul hχ.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have h1 := mittagLefflerOne_neg_rpow_eq_integral_mlSpectralKernel hα0 hα1 ht
  rw [htα] at h1; rw [h1]
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ χ * u ^ (α - 1) * Real.exp (-u) /
      (u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2)) 0 ht
  simp only [mul_zero, smul_eq_mul] at hchg
  have hpull : (Real.sin (π * α) / π) *
      ∫ u in Ioi (0 : ℝ), χ * u ^ (α - 1) * Real.exp (-u) /
        (u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2) =
      ∫ r in Ioi (0 : ℝ), ((Real.sin (π * α) / π) * t) *
        (χ * (t * r) ^ (α - 1) * Real.exp (-(t * r)) /
          ((t * r) ^ (2 * α) + 2 * (t * r) ^ α * χ * Real.cos (π * α) + χ ^ 2)) := by
    rw [integral_const_mul, hchg, ← mul_assoc, mul_assoc (Real.sin (π * α) / π),
      mul_inv_cancel₀ ht.ne', mul_one]
  rw [hpull]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := mem_Ioi.mp hr
  have h2α : t ^ (2 * α) = χ ^ 2 := by
    rw [show 2 * α = α * (2 : ℕ) by norm_num; ring, Real.rpow_mul ht.le, Real.rpow_natCast, htα]
  have ht1 : t * t ^ (α - 1) = χ := by
    rw [← htα, ← Real.rpow_one_add' ht.le (by linarith : 1 + (α - 1) ≠ 0)]; congr 1; ring
  rw [Real.mul_rpow ht.le hr0.le, Real.mul_rpow ht.le hr0.le, Real.mul_rpow ht.le hr0.le,
    htα, h2α, neg_mul]
  dsimp only [mlSpectralKernel]
  have hden1 : r ^ (2 * α) + 2 * r ^ α * Real.cos (π * α) + 1 ≠ 0 :=
    (branchCutDenom_one_pos hα0 hα1 hr0).ne'
  rw [show χ ^ 2 * r ^ (2 * α) + 2 * (χ * r ^ α) * χ * Real.cos (π * α) + χ ^ 2 =
    χ ^ 2 * (r ^ (2 * α) + 2 * r ^ α * Real.cos (π * α) + 1) by ring]
  have hL : Real.exp (-(t * r)) * ((Real.sin (π * α) / π) *
      (r ^ (α - 1) / (r ^ (2 * α) + 2 * r ^ α * Real.cos (π * α) + 1))) =
      ((Real.sin (π * α) / π) * (t * t ^ (α - 1))) *
        (χ * r ^ (α - 1) * Real.exp (-(t * r)) /
          (χ ^ 2 * (r ^ (2 * α) + 2 * r ^ α * Real.cos (π * α) + 1))) := by
    rw [ht1]; field_simp [hden1, hχ.ne', Real.pi_ne_zero]
  rw [hL]; ring

/-! ### Uniform Two-Sided Liu--Yamamoto Bounds -/

private lemma integrableOn_branchCutIntegrand {α χ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hχ : 0 < χ) :
    IntegrableOn (fun u : ℝ ↦ χ * u ^ (α - 1) * Real.exp (-u) /
      (u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2)) (Ioi 0) := by
  have hc := one_add_cos_pi_mul_pos hα0 hα1
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ χ * u ^ (α - 1) * Real.exp (-u) /
      (u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2)) (volume.restrict (Ioi 0)) :=
    (((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne')).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn).div
      ((((ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne').add
        (((continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun u hu ↦ Or.inl (mem_Ioi.mp hu).ne')).mul continuousOn_const).mul
          continuousOn_const)).add continuousOn_const))
      fun u hu ↦ (branchCutDenom_pos hα0 hα1 (mem_Ioi.mp hu) hχ).ne').aestronglyMeasurable
      measurableSet_Ioi
  refine ((Real.GammaIntegral_convergent hα0).const_mul (2 / ((1 + Real.cos (π * α)) * χ))).mono'
    hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := mem_Ioi.mp hu
  have hden_ge : (1 + Real.cos (π * α)) / 2 * χ ^ 2 ≤
      u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2 := by
    have hd := branchCutDenom_ge_rpow (α := α) (b := χ) hu0
    have : χ ^ 2 ≤ (u ^ α + χ) ^ 2 := by have := Real.rpow_nonneg hu0.le α; nlinarith
    nlinarith
  have hnum_nn : 0 ≤ χ * u ^ (α - 1) * Real.exp (-u) :=
    mul_nonneg (mul_nonneg hχ.le (Real.rpow_nonneg hu0.le _)) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg (div_nonneg hnum_nn (branchCutDenom_pos hα0 hα1 hu0 hχ).le)]
  calc χ * u ^ (α - 1) * Real.exp (-u) /
          (u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2)
      ≤ χ * u ^ (α - 1) * Real.exp (-u) / ((1 + Real.cos (π * α)) / 2 * χ ^ 2) :=
        div_le_div_of_nonneg_left hnum_nn (by positivity) hden_ge
    _ = 2 / ((1 + Real.cos (π * α)) * χ) * (Real.exp (-u) * u ^ (α - 1)) := by
        field_simp [hc.ne', hχ.ne']

private lemma sin_pi_div_pi_eq_inv_Gamma_mul {α : ℝ} :
    Real.sin (π * α) / π = (Real.Gamma α * Real.Gamma (1 - α))⁻¹ := by
  rw [Real.Gamma_mul_Gamma_one_sub α, inv_div]

private lemma antitoneOn_mittagLefflerOne_neg_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    AntitoneOn (fun χ : ℝ ↦ mittagLefflerOne α (-χ)) (Ici 0) := by
  have hK_int := integrableOn_mlSpectralKernel hα0 hα1
  have hIoi : AntitoneOn (fun χ : ℝ ↦ mittagLefflerOne α (-χ)) (Ioi 0) := by
    intro x hx y hy hxy; dsimp only
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hy0 : 0 < y := mem_Ioi.mp hy
    have htx : (x ^ (1 / α)) ^ α = x := by
      rw [← Real.rpow_mul hx0.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    have hty : (y ^ (1 / α)) ^ α = y := by
      rw [← Real.rpow_mul hy0.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    have hrx := mittagLefflerOne_neg_rpow_eq_integral_mlSpectralKernel hα0 hα1
      (Real.rpow_pos_of_pos hx0 (1 / α))
    have hry := mittagLefflerOne_neg_rpow_eq_integral_mlSpectralKernel hα0 hα1
      (Real.rpow_pos_of_pos hy0 (1 / α))
    rw [htx] at hrx; rw [hty] at hry; rw [hrx, hry]
    have hint : ∀ u > 0,
        IntegrableOn (fun r : ℝ ↦ Real.exp (-u * r) * mlSpectralKernel α r) (Ioi 0) :=
      fun u hu ↦ hK_int.mono' ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hK_int.1) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
          (mlSpectralKernel_nonneg hα0 hα1 (mem_Ioi.mp hr)))]
        exact mul_le_of_le_one_left (mlSpectralKernel_nonneg hα0 hα1 (mem_Ioi.mp hr))
          (Real.exp_le_one_iff.mpr (by nlinarith [hu.le, (mem_Ioi.mp hr).le])))
    have htle : x ^ (1 / α) ≤ y ^ (1 / α) :=
      Real.rpow_le_rpow hx0.le hxy (div_nonneg zero_le_one hα0.le)
    exact setIntegral_mono_on (hint _ (Real.rpow_pos_of_pos hy0 _))
      (hint _ (Real.rpow_pos_of_pos hx0 _)) measurableSet_Ioi fun r hr ↦
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [htle, (mem_Ioi.mp hr).le]))
        (mlSpectralKernel_nonneg hα0 hα1 (mem_Ioi.mp hr))
  intro x hx y hy hxy
  rcases (mem_Ici.mp hx).eq_or_lt with rfl | hxpos
  · rcases (mem_Ici.mp hy).eq_or_lt with rfl | hypos
    · exact le_rfl
    · have hcont : Continuous (fun t : ℝ ↦ mittagLefflerOne α (-t)) :=
        (contDiff_mittagLefflerOne hα0).continuous.comp continuous_neg
      have htend : Tendsto (fun t : ℝ ↦ mittagLefflerOne α (-t)) (𝓝[>] 0)
          (𝓝 (mittagLefflerOne α (-0))) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT hypos] with t ht
      exact hIoi ht.1 hypos ht.2.le
  · exact hIoi hxpos (lt_of_lt_of_le hxpos hxy) hxy

/-- Uniform lower Liu--Yamamoto bound on any compact subinterval $[\alpha_0, \alpha_1] \subset
(0, 1)$: there exists $C_1 > 0$ such that for all $\alpha \in [\alpha_0, \alpha_1]$ and
$\chi \ge 0$,
$$\frac{C_1}{\Gamma(1 - \alpha)(1 + \chi)} \le E_\alpha(-\chi).$$ -/
theorem exists_div_Gamma_mul_le_mittagLefflerOne_neg {α₀ α₁ : ℝ}
    (hα₀ : 0 < α₀) (hα₀₁ : α₀ ≤ α₁) (hα₁ : α₁ < 1) :
    ∃ C₁ > 0, ∀ α ∈ Icc α₀ α₁, ∀ χ ≥ 0,
      C₁ / (Real.Gamma (1 - α) * (1 + χ)) ≤ mittagLefflerOne α (-χ) := by
  refine ⟨α₀ * Real.exp (-1) / 8, by positivity, fun α hα χ hχ ↦ ?_⟩
  have hα0 : 0 < α := lt_of_lt_of_le hα₀ hα.1
  have hα1 : α < 1 := lt_of_le_of_lt hα.2 hα₁
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hge1 : ∀ y : ℝ, 1 ≤ y →
      α₀ * Real.exp (-1) / 4 / (Real.Gamma (1 - α) * (1 + y)) ≤ mittagLefflerOne α (-y) := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
    rw [mittagLefflerOne_neg_eq_branchCutIntegral hα0 hα1 hy0, sin_pi_div_pi_eq_inv_Gamma_mul]
    have hint := integrableOn_branchCutIntegrand hα0 hα1 hy0
    have hsub : (∫ u in Ioc (0 : ℝ) 1, y * u ^ (α - 1) * Real.exp (-u) /
          (u ^ (2 * α) + 2 * u ^ α * y * Real.cos (π * α) + y ^ 2)) ≤
        ∫ u in Ioi (0 : ℝ), y * u ^ (α - 1) * Real.exp (-u) /
          (u ^ (2 * α) + 2 * u ^ α * y * Real.cos (π * α) + y ^ 2) :=
      setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        div_nonneg (mul_nonneg (mul_nonneg hy0.le (Real.rpow_nonneg (mem_Ioi.mp hu).le _))
          (Real.exp_pos _).le) (branchCutDenom_pos hα0 hα1 (mem_Ioi.mp hu) hy0).le)
        Ioc_subset_Ioi_self.eventuallySubset
    have hconst : Real.exp (-1) / (4 * (1 + y)) ≤
        ∫ u in Ioc (0 : ℝ) 1, y * u ^ (α - 1) * Real.exp (-u) /
          (u ^ (2 * α) + 2 * u ^ α * y * Real.cos (π * α) + y ^ 2) := by
      have h1 : ∫ _u in Ioc (0 : ℝ) 1, (Real.exp (-1) / (4 * (1 + y))) =
          Real.exp (-1) / (4 * (1 + y)) := by simp
      rw [← h1]
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (hint.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu ↦ ?_
      have huα_le : u ^ α ≤ 1 := Real.rpow_le_one hu.1.le hu.2 hα0.le
      have huα1_ge : 1 ≤ u ^ (α - 1) := by
        calc (1 : ℝ) = 1 ^ (α - 1) := (Real.one_rpow _).symm
          _ ≤ u ^ (α - 1) := Real.rpow_le_rpow_of_nonpos hu.1 hu.2 (by linarith : α - 1 ≤ 0)
      have hden_le : u ^ (2 * α) + 2 * u ^ α * y * Real.cos (π * α) + y ^ 2 ≤ 4 * y ^ 2 := by
        have h2 : u ^ (2 * α) = (u ^ α) ^ 2 := by
          rw [← Real.rpow_natCast (u ^ α), ← Real.rpow_mul hu.1.le]; congr 1; ring
        have huα_nn : 0 ≤ u ^ α := Real.rpow_nonneg hu.1.le _
        rw [h2]
        nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * u ^ α) hy0.le)
          (sub_nonneg.mpr (Real.cos_le_one (π * α)))]
      calc Real.exp (-1) / (4 * (1 + y))
          ≤ Real.exp (-1) / (4 * y) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) (by linarith)
        _ = y * 1 * Real.exp (-1) / (4 * y ^ 2) := by field_simp [hy0.ne']
        _ ≤ y * u ^ (α - 1) * Real.exp (-u) /
              (u ^ (2 * α) + 2 * u ^ α * y * Real.cos (π * α) + y ^ 2) := by
            refine div_le_div₀ (by positivity) ?_ (branchCutDenom_pos hα0 hα1 hu.1 hy0) hden_le
            have hexp_le : Real.exp (-1) ≤ Real.exp (-u) :=
              Real.exp_le_exp.mpr (by linarith [hu.2])
            have hmul := mul_le_mul huα1_ge hexp_le (Real.exp_pos _).le (by linarith)
            nlinarith
    have hα_inv : α₀ ≤ (Real.Gamma α)⁻¹ :=
      hα.1.trans ((le_inv_comm₀ hα0 hGα).mpr (Gamma_le_inv_of_mem_Ioc hα0 hα1.le))
    calc α₀ * Real.exp (-1) / 4 / (Real.Gamma (1 - α) * (1 + y))
        = α₀ * (Real.Gamma (1 - α))⁻¹ * (Real.exp (-1) / (4 * (1 + y))) := by
          field_simp [hG1α.ne', (by linarith : 1 + y ≠ 0)]
      _ ≤ (Real.Gamma α)⁻¹ * (Real.Gamma (1 - α))⁻¹ *
            ∫ u in Ioi (0 : ℝ), y * u ^ (α - 1) * Real.exp (-u) /
              (u ^ (2 * α) + 2 * u ^ α * y * Real.cos (π * α) + y ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hα_inv (inv_nonneg.mpr hG1α.le))
            (hconst.trans hsub) (by positivity) (by positivity)
      _ = (Real.Gamma α * Real.Gamma (1 - α))⁻¹ *
            ∫ u in Ioi (0 : ℝ), y * u ^ (α - 1) * Real.exp (-u) /
              (u ^ (2 * α) + 2 * u ^ α * y * Real.cos (π * α) + y ^ 2) := by rw [mul_inv]
  rcases le_total 1 χ with hχ1 | hχ1
  · calc α₀ * Real.exp (-1) / 8 / (Real.Gamma (1 - α) * (1 + χ))
        ≤ α₀ * Real.exp (-1) / 4 / (Real.Gamma (1 - α) * (1 + χ)) :=
          div_le_div_of_nonneg_right
            (by linarith [mul_pos hα₀ (Real.exp_pos (-1))]) (by positivity)
      _ ≤ mittagLefflerOne α (-χ) := hge1 χ hχ1
  · calc α₀ * Real.exp (-1) / 8 / (Real.Gamma (1 - α) * (1 + χ))
        ≤ α₀ * Real.exp (-1) / 8 / (Real.Gamma (1 - α) * 1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith) hG1α.le)
      _ = α₀ * Real.exp (-1) / 4 / (Real.Gamma (1 - α) * (1 + 1)) := by ring
      _ ≤ mittagLefflerOne α (-1) := hge1 1 le_rfl
      _ ≤ mittagLefflerOne α (-χ) :=
          antitoneOn_mittagLefflerOne_neg_of_lt_one hα0 hα1 (mem_Ici.mpr hχ)
            (mem_Ici.mpr zero_le_one) hχ1

/-- Uniform upper Liu--Yamamoto bound on any compact subinterval $[\alpha_0, \alpha_1] \subset
(0, 1)$: there exists $C_2 > 0$ such that for all $\alpha \in [\alpha_0, \alpha_1]$ and
$\chi \ge 0$,
$$E_\alpha(-\chi) \le \frac{C_2}{\Gamma(1 - \alpha)(1 + \chi)}.$$ -/
theorem exists_mittagLefflerOne_neg_le_div_Gamma_mul {α₀ α₁ : ℝ}
    (hα₀ : 0 < α₀) (hα₀₁ : α₀ ≤ α₁) (hα₁ : α₁ < 1) :
    ∃ C₂ > 0, ∀ α ∈ Icc α₀ α₁, ∀ χ ≥ 0,
      mittagLefflerOne α (-χ) ≤ C₂ / (Real.Gamma (1 - α) * (1 + χ)) := by
  have hc₁ : 0 < 1 + Real.cos (π * α₁) :=
    one_add_cos_pi_mul_pos (lt_of_lt_of_le hα₀ hα₀₁) hα₁
  set C₂ : ℝ := max (2 / (1 - α₁)) (4 / (1 + Real.cos (π * α₁)))
  refine ⟨C₂, lt_of_lt_of_le (div_pos two_pos (sub_pos.mpr hα₁)) (le_max_left _ _),
    fun α hα χ hχ ↦ ?_⟩
  have hα0 : 0 < α := lt_of_lt_of_le hα₀ hα.1
  have hα1 : α < 1 := lt_of_le_of_lt hα.2 hα₁
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  rcases le_total χ 1 with hχ1 | hχ1
  · have hG_le : Real.Gamma (1 - α) ≤ (1 - α₁)⁻¹ :=
      (Gamma_le_inv_of_mem_Ioc (sub_pos.mpr hα1) (by linarith)).trans
        (inv_anti₀ (sub_pos.mpr hα₁) (by linarith [hα.2]))
    have hprod : Real.Gamma (1 - α) * (1 + χ) ≤ 2 / (1 - α₁) := by
      calc Real.Gamma (1 - α) * (1 + χ) ≤ (1 - α₁)⁻¹ * 2 :=
            mul_le_mul hG_le (by linarith) (by linarith) (by positivity)
        _ = 2 / (1 - α₁) := by ring
    calc mittagLefflerOne α (-χ) ≤ 1 :=
          ProbabilityTheory.mittagLefflerOne_neg_le_one ⟨hα0, hα1.le⟩ hχ
      _ ≤ (2 / (1 - α₁)) / (Real.Gamma (1 - α) * (1 + χ)) :=
          (one_le_div (by positivity)).mpr hprod
      _ ≤ C₂ / (Real.Gamma (1 - α) * (1 + χ)) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hχ0 : 0 < χ := lt_of_lt_of_le zero_lt_one hχ1
    rw [mittagLefflerOne_neg_eq_branchCutIntegral hα0 hα1 hχ0, sin_pi_div_pi_eq_inv_Gamma_mul]
    have hcos_ge : Real.cos (π * α₁) ≤ Real.cos (π * α) :=
      Real.antitoneOn_cos ⟨by positivity, by nlinarith [Real.pi_pos]⟩
        ⟨by nlinarith [Real.pi_pos, hα₀, hα₀₁], by nlinarith [Real.pi_pos]⟩
        (by nlinarith [Real.pi_pos, hα.2])
    have hmono : (∫ u in Ioi (0 : ℝ), χ * u ^ (α - 1) * Real.exp (-u) /
          (u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2)) ≤
        ∫ u in Ioi (0 : ℝ), (2 / ((1 + Real.cos (π * α₁)) * χ)) *
          (Real.exp (-u) * u ^ (α - 1)) := by
      refine setIntegral_mono_on (integrableOn_branchCutIntegrand hα0 hα1 hχ0)
        ((Real.GammaIntegral_convergent hα0).const_mul _) measurableSet_Ioi fun u hu ↦ ?_
      have hu0 : 0 < u := mem_Ioi.mp hu
      have hden_ge : (1 + Real.cos (π * α₁)) / 2 * χ ^ 2 ≤
          u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2 := by
        have hd := branchCutDenom_ge_rpow (α := α) (b := χ) hu0
        have hsq : χ ^ 2 ≤ (u ^ α + χ) ^ 2 := by have := Real.rpow_nonneg hu0.le α; nlinarith
        have hstep : (1 + Real.cos (π * α₁)) / 2 * χ ^ 2 ≤
            (1 + Real.cos (π * α)) / 2 * (u ^ α + χ) ^ 2 :=
          mul_le_mul (by linarith) hsq (sq_nonneg χ) (by linarith)
        linarith
      have hnum_nn : 0 ≤ χ * u ^ (α - 1) * Real.exp (-u) :=
        mul_nonneg (mul_nonneg hχ0.le (Real.rpow_nonneg hu0.le _)) (Real.exp_pos _).le
      calc χ * u ^ (α - 1) * Real.exp (-u) /
              (u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2)
          ≤ χ * u ^ (α - 1) * Real.exp (-u) / ((1 + Real.cos (π * α₁)) / 2 * χ ^ 2) :=
            div_le_div_of_nonneg_left hnum_nn (by positivity) hden_ge
        _ = 2 / ((1 + Real.cos (π * α₁)) * χ) * (Real.exp (-u) * u ^ (α - 1)) := by
            field_simp [hc₁.ne', hχ0.ne']
    rw [integral_const_mul, ← Real.Gamma_eq_integral hα0] at hmono
    have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (mul_pos hGα hG1α).le)
    have hcancel : (Real.Gamma α * Real.Gamma (1 - α))⁻¹ *
        (2 / ((1 + Real.cos (π * α₁)) * χ) * Real.Gamma α) =
        2 / (1 + Real.cos (π * α₁)) / (Real.Gamma (1 - α) * χ) := by
      field_simp [hGα.ne', hG1α.ne', hc₁.ne', hχ0.ne']
    rw [hcancel] at hmul
    calc (Real.Gamma α * Real.Gamma (1 - α))⁻¹ *
            ∫ u in Ioi (0 : ℝ), χ * u ^ (α - 1) * Real.exp (-u) /
              (u ^ (2 * α) + 2 * u ^ α * χ * Real.cos (π * α) + χ ^ 2)
        ≤ 2 / (1 + Real.cos (π * α₁)) / (Real.Gamma (1 - α) * χ) := hmul
      _ ≤ 4 / (1 + Real.cos (π * α₁)) / (Real.Gamma (1 - α) * (1 + χ)) := by
          rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_pos hc₁ hG1α]
      _ ≤ C₂ / (Real.Gamma (1 - α) * (1 + χ)) :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Combined uniform two-sided Liu--Yamamoto bound on any compact subinterval
$[\alpha_0, \alpha_1] \subset (0, 1)$: there exist $C_1, C_2 > 0$ such that for all
$\alpha \in [\alpha_0, \alpha_1]$ and $\chi \ge 0$,
$$\frac{C_1}{\Gamma(1 - \alpha)(1 + \chi)} \le E_\alpha(-\chi) \le
\frac{C_2}{\Gamma(1 - \alpha)(1 + \chi)}.$$ -/
theorem exists_two_sided_mittagLefflerOne_neg_bound {α₀ α₁ : ℝ}
    (hα₀ : 0 < α₀) (hα₀₁ : α₀ ≤ α₁) (hα₁ : α₁ < 1) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ α ∈ Icc α₀ α₁, ∀ χ ≥ 0,
      C₁ / (Real.Gamma (1 - α) * (1 + χ)) ≤ mittagLefflerOne α (-χ) ∧
      mittagLefflerOne α (-χ) ≤ C₂ / (Real.Gamma (1 - α) * (1 + χ)) := by
  obtain ⟨C₁, hC₁, hlow⟩ := exists_div_Gamma_mul_le_mittagLefflerOne_neg hα₀ hα₀₁ hα₁
  obtain ⟨C₂, hC₂, hup⟩ := exists_mittagLefflerOne_neg_le_div_Gamma_mul hα₀ hα₀₁ hα₁
  exact ⟨C₁, hC₁, C₂, hC₂, fun α hα χ hχ ↦ ⟨hlow α hα χ hχ, hup α hα χ hχ⟩⟩

/-- Concrete branch-cut integral witness at $\alpha = 1 / 2$ and $\chi = 1$:
$E_{1/2}(-1) = \pi^{-1} \int_0^\infty \frac{u^{-1/2} e^{-u}}{u + 1}\,du$. -/
theorem mittagLefflerOne_half_neg_branchCut_witness :
    mittagLefflerOne (1 / 2) (-1) =
      π⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ (-(1 / 2) : ℝ) * Real.exp (-u) / (u + 1) := by
  have h := mittagLefflerOne_neg_eq_branchCutIntegral (α := 1 / 2) (χ := 1)
    (by norm_num) (by norm_num) one_pos
  rw [show π * (1 / 2 : ℝ) = π / 2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two] at h
  rw [h, one_div]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
    show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
  ring

end Real
