module

public import PaperLib.Analysis.Fourier.MuntzSzaszReal
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Fourier.Continuous

/-!
# Real-Exponent Müntz–Szász and Zalik's Gaussian-Translate Completeness Theorems

This module completes the real-exponent Müntz–Szász completeness theorem on compact positive
intervals $[A, B]$ ($0 < A < B$) in $C([A, B], \mathbb{C})$ and $L^p([A, B], \mathbb{C})$
($1 \le p < \infty$) by proving the necessity of the divergence condition
$\sum_{\omega \in \Omega \setminus \{0\}} |\omega|^{-1} = \infty$, and deduces Zalik's
completeness theorem for countable families of Gaussian translates
$\{t \mapsto e^{-c(t - \omega)^2} : \omega \in \Omega\}$ on $[a, b]$ ($a < b$, $c > 0$).

## Main declarations

* `MuntzSzasz.exists_continuous_weight_orthogonal_rpow`, `MuntzSzasz.dense_span_rpow_Icc_iff_*`:
  damped Weierstrass weight and real-exponent M\"untz--Sz\'asz completeness in $C([A, B])$ and
  $L^p([A, B])$.
* `Gabor.gaussianTranslateContinuousMap*`, `Gabor.gaussianTranslateLp*`,
  `Gabor.not_summable_inv_abs_sub`, `Gabor.dense_span_gaussian_translate_Icc_iff_*`,
  `Gabor.dense_span_gaussian_translate_Icc_nat`,
  `Gabor.not_dense_span_gaussian_translate_Icc_two_pow`: Gaussian translates, divergence shift
  invariance, Zalik's theorem, and dense/non-dense witnesses.

## References

* Matthias Wellershoff, *Injectivity of sampled Gabor phase retrieval in spaces with general
  integrability conditions*, arXiv:2112.10136 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal FourierTransform

namespace MuntzSzasz

section NecessityHelpers

private noncomputable def sincSinh (c : ℝ) (z : ℂ) : ℂ := dslope Complex.sinh 0 ((c : ℂ) * z)

private lemma differentiable_sincSinh (c : ℝ) : Differentiable ℂ (sincSinh c) :=
  (differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).2
    Complex.differentiable_sinh.differentiableOn)).comp (differentiable_id.const_mul (c : ℂ))

private lemma sincSinh_zero (c : ℝ) : sincSinh c 0 = 1 := by
  simp [sincSinh, dslope_same, Complex.deriv_sinh]

private lemma sincSinh_apply_of_ne {c : ℝ} (hc : c ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    sincSinh c z = Complex.sinh ((c : ℂ) * z) / ((c : ℂ) * z) := by
  simp [sincSinh, dslope_of_ne _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) hz), slope_def_field]

private lemma sincSinh_eq_integral (c : ℝ) (z : ℂ) :
    sincSinh c z = ∫ t in (0 : ℝ)..1, Complex.cosh ((t : ℂ) * ((c : ℂ) * z)) := by
  set w : ℂ := (c : ℂ) * z
  by_cases hw : w = 0
  · simp [sincSinh, w, hw, dslope_same, Complex.deriv_sinh]
  · have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Complex.sinh ((s : ℂ) * w) / w) (Complex.cosh ((t : ℂ) * w)) t :=
      fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * w) w t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
        simpa [mul_div_cancel_right₀ _ hw] using
          ((Complex.hasDerivAt_sinh ((t : ℂ) * w)).comp t h1).div_const w
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Complex.continuous_cosh.comp
        (Complex.continuous_ofReal.mul continuous_const)).intervalIntegrable 0 1),
      sincSinh, dslope_of_ne _ hw, slope_def_field]; simp [w]

private lemma norm_cosh_le_exp_abs_re (u : ℂ) : ‖Complex.cosh u‖ ≤ Real.exp |u.re| := by
  rw [Complex.cosh]
  have h1 : ‖Complex.exp u‖ ≤ Real.exp |u.re| := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (le_abs_self _)
  have h2 : ‖Complex.exp (-u)‖ ≤ Real.exp |u.re| := by
    rw [Complex.norm_exp, Complex.neg_re]; exact Real.exp_le_exp.mpr (neg_le_abs _)
  simpa using (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (by linarith : (‖Complex.exp u‖ + ‖Complex.exp (-u)‖) / 2 ≤ Real.exp |u.re|)

private lemma norm_sincSinh_le_abs_re {c : ℝ} (hc : 0 ≤ c) (z : ℂ) :
    ‖sincSinh c z‖ ≤ Real.exp (c * |z.re|) := by
  rw [sincSinh_eq_integral]
  have hbd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      ‖Complex.cosh ((t : ℂ) * ((c : ℂ) * z))‖ ≤ Real.exp (c * |z.re|) := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    refine (norm_cosh_le_exp_abs_re _).trans (Real.exp_le_exp.mpr ?_)
    have hre : ((t : ℂ) * ((c : ℂ) * z)).re = t * (c * z.re) := by simp
    rw [hre, abs_mul, abs_of_nonneg ht.1, abs_mul, abs_of_nonneg hc]
    nlinarith [ht.2, mul_nonneg hc (abs_nonneg z.re)]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
    hbd t (Set.uIoc_subset_uIcc ht)

private lemma norm_sincSinh_le {c : ℝ} (hc : 0 ≤ c) (z : ℂ) :
    ‖sincSinh c z‖ ≤ Real.exp (c * ‖z‖) :=
  (norm_sincSinh_le_abs_re hc z).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) hc))

private lemma norm_sincSinh_le_div_abs_im {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z.im ≠ 0) :
    ‖sincSinh c z‖ ≤ Real.exp (c * |z.re|) / (c * |z.im|) := by
  rw [sincSinh_apply_of_ne hc.ne' (fun h ↦ hz (by simp [h])), norm_div]
  have hnum : ‖Complex.sinh ((c : ℂ) * z)‖ ≤ Real.exp (c * |z.re|) := by
    rw [Complex.sinh]
    have h1 : ‖Complex.exp ((c : ℂ) * z)‖ ≤ Real.exp (c * |z.re|) := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr
        (by simpa using mul_le_mul_of_nonneg_left (le_abs_self z.re) hc.le)
    have h2 : ‖Complex.exp (-((c : ℂ) * z))‖ ≤ Real.exp (c * |z.re|) := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr
        (by simpa using mul_le_mul_of_nonneg_left (neg_le_abs z.re) hc.le)
    have htri : ‖(Complex.exp ((c : ℂ) * z) - Complex.exp (-((c : ℂ) * z))) / 2‖ ≤
        (‖Complex.exp ((c : ℂ) * z)‖ + ‖Complex.exp (-((c : ℂ) * z))‖) / 2 := by
      simpa using div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hden : c * |z.im| ≤ ‖(c : ℂ) * z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) hc.le
  exact div_le_div₀ (Real.exp_pos _).le hnum (mul_pos hc (abs_pos.mpr hz)) hden

private lemma norm_sincSinh_sub_one_le {c : ℝ} (hc : 0 ≤ c) {z : ℂ} (hz : c * ‖z‖ ≤ 1) :
    ‖sincSinh c z - 1‖ ≤ (c * ‖z‖) ^ 2 * Real.exp 1 := by
  have h1int : (1 : ℂ) = ∫ _t in (0 : ℝ)..1, (1 : ℂ) := by simp
  have hsub := intervalIntegral.integral_sub
    ((Complex.continuous_cosh.comp (Complex.continuous_ofReal.mul
      (continuous_const : Continuous fun _ : ℝ ↦ (c : ℂ) * z))).intervalIntegrable 0 1)
    (intervalIntegrable_const (μ := volume) (c := (1 : ℂ)))
  dsimp [Function.comp_def] at hsub; rw [sincSinh_eq_integral, h1int, ← hsub]
  have hbd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      ‖Complex.cosh ((t : ℂ) * ((c : ℂ) * z)) - 1‖ ≤ (c * ‖z‖) ^ 2 * Real.exp 1 := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    set u : ℂ := (t : ℂ) * ((c : ℂ) * z)
    have hunorm : ‖u‖ ≤ c * ‖z‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1,
        Complex.norm_real, Real.norm_of_nonneg hc]
      nlinarith [ht.2, mul_nonneg hc (norm_nonneg z)]
    have hcosh_id : Complex.cosh u - 1 =
        ((Complex.exp u - 1 - u) + (Complex.exp (-u) - 1 - (-u))) / 2 := by rw [Complex.cosh]; ring
    have ht1 := Complex.norm_exp_sub_one_sub_id_le (hunorm.trans hz)
    have ht2 := Complex.norm_exp_sub_one_sub_id_le (by simpa using hunorm.trans hz : ‖-u‖ ≤ 1)
    rw [norm_neg] at ht2
    have hhalf : ‖Complex.cosh u - 1‖ ≤ ‖u‖ ^ 2 := by
      rw [hcosh_id]
      have htri : ‖((Complex.exp u - 1 - u) + (Complex.exp (-u) - 1 - (-u))) / 2‖ ≤
          (‖Complex.exp u - 1 - u‖ + ‖Complex.exp (-u) - 1 - (-u)‖) / 2 := by
        simpa using div_le_div_of_nonneg_right
          (norm_add_le (Complex.exp u - 1 - u) (Complex.exp (-u) - 1 - (-u)))
          (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    have hsq : ‖u‖ ^ 2 ≤ (c * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg u) hunorm 2
    nlinarith [Real.one_le_exp zero_le_one, sq_nonneg (c * ‖z‖)]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
    hbd t (Set.uIoc_subset_uIcc ht)

private lemma sincSinh_I_mul_eq {c : ℝ} (hc : 0 < c) {y : ℝ} (hy : y ≠ 0) :
    sincSinh c (Complex.I * (y : ℂ)) = ((Real.sin (c * y) / (c * y) : ℝ) : ℂ) := by
  rw [sincSinh_apply_of_ne hc.ne' (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy))]
  have harg : (c : ℂ) * (Complex.I * (y : ℂ)) = ((c * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.sinh_mul_I, ← Complex.ofReal_sin, Complex.ofReal_div, Complex.ofReal_mul]
  have hcy : ((c * y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hc.ne' hy)
  field_simp [hcy, Complex.I_ne_zero]

private lemma sincSinh_ofReal_ne_zero {c : ℝ} (hc : 0 < c) (x : ℝ) : sincSinh c (x : ℂ) ≠ 0 := by
  by_cases hx : x = 0
  · simp [hx, sincSinh_zero]
  · rw [sincSinh_apply_of_ne hc.ne' (Complex.ofReal_ne_zero.mpr hx)]
    have hcx : c * x ≠ 0 := mul_ne_zero hc.ne' hx
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh, ← Complex.ofReal_div, Complex.ofReal_ne_zero]
    exact div_ne_zero (mt Real.sinh_eq_zero.mp hcx) hcx

private lemma sin_le_sub_cube_five {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let h1 : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hh1_diff : Differentiable ℝ h1 := by simp only [h1]; fun_prop
  have hh1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ h1 t := fun t ht ↦ by
    simpa [h1] using (monotoneOn_of_deriv_nonneg (convex_Ici 0) hh1_diff.continuous.continuousOn
      hh1_diff.differentiableOn fun s hs ↦ by
        rw [interior_Ici] at hs
        have hd : deriv h1 s = Real.sin s - (s - s ^ 3 / 6) := by
          simp (disch := fun_prop) [h1]; ring
        rw [hd]; linarith [Real.sin_ge_sub_cube hs.le]) (by simp) ht ht
  let h2 : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hh2_diff : Differentiable ℝ h2 := by simp only [h2]; fun_prop
  have hm2 : MonotoneOn h2 (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hh2_diff.continuous.continuousOn
      hh2_diff.differentiableOn fun s hs ↦ by
        rw [interior_Ici] at hs
        have hd : deriv h2 s = h1 s := by simp (disch := fun_prop) [h2, h1]; ring
        rw [hd]; exact hh1 s hs.le
  simpa [h2] using hm2 (by simp) hx hx

private lemma abs_sin_div_pow_nine_mul_one_add_sq_le_one (t : ℝ) :
    (if t = 0 then (1 : ℝ) else |Real.sin t / t|) ^ 9 * (1 + t ^ 2) ≤ 1 := by
  split_ifs with ht
  · simp [ht]
  · have hpos : 0 < |t| := abs_pos.mpr ht
    by_cases h2 : 2 ≤ |t|
    · have hsin : |Real.sin t / t| ≤ 1 / |t| := by
        rw [abs_div]; exact div_le_div_of_nonneg_right (Real.abs_sin_le_one t) hpos.le
      have ht9 : 1 + t ^ 2 ≤ |t| ^ 9 := by
        have hp7 : (2 : ℝ) ^ 7 ≤ |t| ^ 7 := pow_le_pow_left₀ (by norm_num) h2 7
        have h9 : |t| ^ 9 = |t| ^ 2 * |t| ^ 7 := by ring
        rw [← sq_abs t] at *; nlinarith [sq_nonneg |t|]
      calc |Real.sin t / t| ^ 9 * (1 + t ^ 2)
          ≤ (1 / |t|) ^ 9 * |t| ^ 9 :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hsin 9) ht9 (by positivity) (by positivity)
        _ = 1 := by field_simp [hpos.ne']
    · push Not at h2
      have hsin_le : |Real.sin t| ≤ |t| * (1 - t ^ 2 / 8) := by
        have habs_sin : |Real.sin t| = Real.sin |t| := by
          rcases lt_trichotomy t 0 with hlt | rfl | hgt
          · have hlt_pi : -t < π := by rw [abs_of_neg hlt] at h2; linarith [Real.pi_gt_three]
            rw [abs_of_neg hlt, ← abs_neg, ← Real.sin_neg,
              abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) hlt_pi)]
          · contradiction
          · have hlt_pi : t < π := by rw [abs_of_pos hgt] at h2; linarith [Real.pi_gt_three]
            rw [abs_of_pos hgt, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hgt hlt_pi)]
        rw [habs_sin]; have h4 : |t| ^ 2 ≤ 4 := by nlinarith
        have h5 : |t| ^ 5 ≤ 4 * |t| ^ 3 := by
          calc |t| ^ 5 = |t| ^ 2 * |t| ^ 3 := by ring
            _ ≤ 4 * |t| ^ 3 := mul_le_mul_of_nonneg_right h4 (by positivity)
        have hsin_taylor := sin_le_sub_cube_five hpos.le
        nlinarith [sq_abs t]
      have hdiv_le : |Real.sin t / t| ≤ 1 - t ^ 2 / 8 := by rw [abs_div, div_le_iff₀ hpos]; linarith
      let u : ℝ := t ^ 2 / 8; have hu0 : 0 ≤ u := by dsimp [u]; positivity
      have hu1 : u ≤ 1 := by
        have : t ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith
        dsimp [u]; linarith
      have hbern : 1 + t ^ 2 ≤ (1 + u) ^ 9 := by
        have h9u : 1 + 9 * u ≤ (1 + u) ^ 9 := by
          simpa [mul_comm] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ u) 9
        dsimp [u] at h9u ⊢; linarith [sq_nonneg t]
      calc |Real.sin t / t| ^ 9 * (1 + t ^ 2)
          ≤ (1 - u) ^ 9 * (1 + u) ^ 9 :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hdiv_le 9) hbern
              (by positivity) (pow_nonneg (by linarith) 9)
        _ = (1 - u ^ 2) ^ 9 := by rw [← mul_pow]; ring_nf
        _ ≤ 1 := by
            calc (1 - u ^ 2) ^ 9 ≤ 1 ^ 9 := pow_le_pow_left₀ (by nlinarith) (by nlinarith) 9
              _ = 1 := one_pow 9

private noncomputable def weierstrassFactor (ω : ℝ) (z : ℂ) : ℂ :=
  (sincSinh |ω|⁻¹ z) ^ 9 * ((1 - z / (ω : ℂ)) * Complex.exp (z / (ω : ℂ)))

private lemma differentiable_weierstrassFactor (ω : ℝ) : Differentiable ℂ (weierstrassFactor ω) :=
  ((differentiable_sincSinh |ω|⁻¹).pow 9).mul
    (((differentiable_const 1).sub (differentiable_id.div_const _)).mul
      (Complex.differentiable_exp.comp (differentiable_id.div_const _)))

private lemma weierstrassFactor_self_eq_zero {ω : ℝ} (hω : ω ≠ 0) :
    weierstrassFactor ω (ω : ℂ) = 0 := by
  simp [weierstrassFactor, div_self (Complex.ofReal_ne_zero.mpr hω)]

private lemma weierstrassFactor_ofReal_ne_zero {ω x : ℝ} (hω : ω ≠ 0) (hx : x ≠ ω) :
    weierstrassFactor ω (x : ℂ) ≠ 0 :=
  mul_ne_zero (pow_ne_zero 9 (sincSinh_ofReal_ne_zero (inv_pos.mpr (abs_pos.mpr hω)) x))
    (mul_ne_zero (fun hsub ↦ hx (Complex.ofReal_injective
      ((div_eq_one_iff_eq (Complex.ofReal_ne_zero.mpr hω)).mp (sub_eq_zero.mp hsub).symm)))
      (Complex.exp_ne_zero _))

private lemma norm_weierstrassFactor_le_exp {ω : ℝ} (hω : ω ≠ 0) (z : ℂ) :
    ‖weierstrassFactor ω z‖ ≤ Real.exp (11 * |ω|⁻¹ * ‖z‖) := by
  have habs_pos : 0 < |ω| := abs_pos.mpr hω
  have h1 : ‖sincSinh |ω|⁻¹ z‖ ^ 9 ≤ Real.exp (9 * |ω|⁻¹ * ‖z‖) := by
    calc ‖sincSinh |ω|⁻¹ z‖ ^ 9 ≤ (Real.exp (|ω|⁻¹ * ‖z‖)) ^ 9 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sincSinh_le (inv_nonneg.mpr habs_pos.le) z) 9
      _ = Real.exp (9 * |ω|⁻¹ * ‖z‖) := by rw [← Real.exp_natCast_mul]; ring_nf
  have h2 : ‖1 - z / (ω : ℂ)‖ ≤ Real.exp (|ω|⁻¹ * ‖z‖) := by
    have hsub : ‖1 - z / (ω : ℂ)‖ ≤ 1 + |ω|⁻¹ * ‖z‖ := by
      simpa [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul] using
        norm_sub_le (1 : ℂ) (z / (ω : ℂ))
    linarith [Real.add_one_le_exp (|ω|⁻¹ * ‖z‖)]
  have h3 : ‖Complex.exp (z / (ω : ℂ))‖ ≤ Real.exp (|ω|⁻¹ * ‖z‖) := by
    rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
    calc (z / (ω : ℂ)).re ≤ ‖z / (ω : ℂ)‖ := Complex.re_le_norm _
      _ = |ω|⁻¹ * ‖z‖ := by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
  rw [weierstrassFactor, norm_mul, norm_pow, norm_mul, ← mul_assoc]
  calc ‖sincSinh |ω|⁻¹ z‖ ^ 9 * ‖1 - z / (ω : ℂ)‖ * ‖Complex.exp (z / (ω : ℂ))‖
      ≤ Real.exp (9 * |ω|⁻¹ * ‖z‖) * Real.exp (|ω|⁻¹ * ‖z‖) * Real.exp (|ω|⁻¹ * ‖z‖) := by gcongr
    _ = Real.exp (11 * |ω|⁻¹ * ‖z‖) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

private lemma norm_weierstrassFactor_I_mul_le_one {ω : ℝ} (hω : ω ≠ 0) (y : ℝ) :
    ‖weierstrassFactor ω (Complex.I * (y : ℂ))‖ ≤ 1 := by
  have hinv_pos : 0 < |ω|⁻¹ := inv_pos.mpr (abs_pos.mpr hω)
  have hexp1 : ‖Complex.exp ((Complex.I * (y : ℂ)) / (ω : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, div_eq_mul_inv, ← Complex.ofReal_inv]; simp
  have hlin_sq : ‖1 - (Complex.I * (y : ℂ)) / (ω : ℂ)‖ ^ 2 = 1 + (|ω|⁻¹ * y) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, div_eq_mul_inv, ← Complex.ofReal_inv]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.ofReal_re, Complex.I_im, one_mul, Complex.ofReal_im, mul_zero, sub_self, sub_zero,
      Complex.sub_im, Complex.one_im, zero_add, Complex.mul_im, zero_sub]
    have hsq : ω⁻¹ ^ 2 = |ω|⁻¹ ^ 2 := by rw [inv_pow, inv_pow, sq_abs]
    calc 1 + -(y * ω⁻¹) * -(y * ω⁻¹) = 1 + y ^ 2 * |ω|⁻¹ ^ 2 := by rw [← hsq]; ring
      _ = 1 + (|ω|⁻¹ * y) ^ 2 := by ring
  set s : ℝ := if |ω|⁻¹ * y = 0 then 1 else |Real.sin (|ω|⁻¹ * y) / (|ω|⁻¹ * y)|
  have hsinc_eq : ‖sincSinh |ω|⁻¹ (Complex.I * (y : ℂ))‖ = s := by
    by_cases hy : y = 0
    · simp [s, hy, sincSinh_zero]
    · have hne : |ω|⁻¹ * y ≠ 0 := mul_ne_zero hinv_pos.ne' hy
      simp only [s, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]
      rw [sincSinh_I_mul_eq hinv_pos hy, Complex.norm_real, Real.norm_eq_abs]
  have hs0 : 0 ≤ s := by dsimp [s]; split_ifs <;> positivity
  have hs1 : s ≤ 1 := by
    dsimp [s]; split_ifs
    · exact le_rfl
    · rw [abs_div]; exact div_le_one_of_le₀ Real.abs_sin_le_abs (abs_nonneg _)
  have hsq : ‖weierstrassFactor ω (Complex.I * (y : ℂ))‖ ^ 2 ≤ 1 := by
    rw [weierstrassFactor, norm_mul, norm_pow, norm_mul, hexp1, mul_one, mul_pow, ← pow_mul,
      hsinc_eq, hlin_sq, show s ^ 18 * (1 + (|ω|⁻¹ * y) ^ 2) =
        (s ^ 9 * (1 + (|ω|⁻¹ * y) ^ 2)) * s ^ 9 by ring]
    exact (mul_le_mul (abs_sin_div_pow_nine_mul_one_add_sq_le_one (|ω|⁻¹ * y))
      (pow_le_pow_left₀ hs0 hs1 9) (pow_nonneg hs0 9) zero_le_one).trans (by norm_num)
  nlinarith [norm_nonneg (weierstrassFactor ω (Complex.I * (y : ℂ)))]

private lemma norm_weierstrassFactor_strip_le {ω X : ℝ} (hX : 0 ≤ X)
    (hωX : 2 * (X + 1) ≤ |ω|) {z : ℂ} (hzX : |z.re| ≤ X) :
    ‖weierstrassFactor ω z‖ ≤ Real.exp (Real.exp 55 * X / |ω|) := by
  have habs_pos : 0 < |ω| := by linarith
  have hω0 : ω ≠ 0 := abs_pos.mp habs_pos
  have hinv_pos : 0 < |ω|⁻¹ := inv_pos.mpr habs_pos
  have hX_half : |ω|⁻¹ * X ≤ 1 / 2 := by rw [inv_mul_le_iff₀ habs_pos]; linarith
  by_cases him : 3 ≤ |ω|⁻¹ * |z.im|
  · have hzim0 : z.im ≠ 0 := fun h0 ↦ by simp [h0] at him; linarith
    have hsinc : ‖sincSinh |ω|⁻¹ z‖ ≤ Real.exp (1 / 2) / (|ω|⁻¹ * |z.im|) :=
      (norm_sincSinh_le_div_abs_im hinv_pos hzim0).trans (div_le_div_of_nonneg_right
        (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hzX hinv_pos.le).trans hX_half))
        (by positivity))
    have hlin : ‖1 - z / (ω : ℂ)‖ ≤ 2 * (|ω|⁻¹ * |z.im|) := by
      have h1 : ‖1 - z / (ω : ℂ)‖ ≤ 1 + |ω|⁻¹ * (|z.re| + |z.im|) := by
        calc ‖1 - z / (ω : ℂ)‖ ≤ 1 + |ω|⁻¹ * ‖z‖ := by
              simpa [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul] using
                norm_sub_le (1 : ℂ) (z / (ω : ℂ))
          _ ≤ 1 + |ω|⁻¹ * (|z.re| + |z.im|) := by gcongr; exact Complex.norm_le_abs_re_add_abs_im z
      have := (mul_le_mul_of_nonneg_left hzX hinv_pos.le).trans hX_half
      linarith
    have hexp : ‖Complex.exp (z / (ω : ℂ))‖ ≤ Real.exp (1 / 2) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hre : (z / (ω : ℂ)).re = z.re * ω⁻¹ := by rw [div_eq_mul_inv, ← Complex.ofReal_inv]; simp
      rw [hre]
      calc z.re * ω⁻¹ ≤ |ω|⁻¹ * |z.re| := by
            rw [← abs_inv, ← abs_mul, mul_comm]; exact le_abs_self _
        _ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hzX hinv_pos.le).trans hX_half
    have hexp10 : (Real.exp (1 / 2)) ^ 10 = Real.exp 5 := by rw [← Real.exp_natCast_mul]; norm_num
    have hexp5 : Real.exp 5 ≤ 3 ^ 5 := by
      calc Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ 3 ^ 5 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) 5
    rw [weierstrassFactor, norm_mul, norm_pow, norm_mul, ← mul_assoc]
    calc ‖sincSinh |ω|⁻¹ z‖ ^ 9 * ‖1 - z / (ω : ℂ)‖ * ‖Complex.exp (z / (ω : ℂ))‖
        ≤ (Real.exp (1 / 2) / (|ω|⁻¹ * |z.im|)) ^ 9 * (2 * (|ω|⁻¹ * |z.im|)) *
            Real.exp (1 / 2) := by
          have := pow_le_pow_left₀ (norm_nonneg _) hsinc 9; gcongr
      _ = 2 * (Real.exp (1 / 2)) ^ 10 / (|ω|⁻¹ * |z.im|) ^ 8 := by
          have ht0 : |ω|⁻¹ * |z.im| ≠ 0 := by linarith
          field_simp [ht0]
      _ ≤ 2 * 3 ^ 5 / 3 ^ 8 := by
          rw [hexp10]; exact div_le_div₀ (by positivity) (by linarith) (by positivity)
            (pow_le_pow_left₀ (by norm_num) him 8)
      _ ≤ Real.exp (Real.exp 55 * X / |ω|) :=
          (by norm_num : (2 : ℝ) * 3 ^ 5 / 3 ^ 8 ≤ 1).trans (Real.one_le_exp (by positivity))
  · push Not at him
    let γ : ℝ → ℂ := fun s ↦ (s : ℂ) * (z.re : ℂ) + Complex.I * (z.im : ℂ)
    have hγ1 : γ 1 = z := by
      simp only [γ, Complex.ofReal_one, one_mul]; rw [mul_comm Complex.I]; exact Complex.re_add_im z
    have hderiv_bound : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun t : ℝ ↦ weierstrassFactor ω (γ t))
          (deriv (weierstrassFactor ω) (γ s) * (z.re : ℂ)) (Set.Icc 0 1) s ∧
        ‖deriv (weierstrassFactor ω) (γ s) * (z.re : ℂ)‖ ≤ Real.exp 55 * X / |ω| := by
      intro s hs
      have hγ_deriv : HasDerivAt γ (z.re : ℂ) s := by
        simpa [γ] using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const
          (z.re : ℂ)).add_const (Complex.I * (z.im : ℂ))
      refine ⟨(((differentiable_weierstrassFactor ω (γ s)).hasDerivAt).comp s
        hγ_deriv).hasDerivWithinAt, ?_⟩
      have hsphere : ∀ w ∈ Metric.sphere (γ s) |ω|, ‖weierstrassFactor ω w‖ ≤ Real.exp 55 := by
        intro w hw; rw [mem_sphere_iff_norm] at hw
        have hzim : |z.im| ≤ 3 * |ω| := by linarith [(inv_mul_lt_iff₀ habs_pos).mp him]
        have hs_re : s * |z.re| ≤ 1 * X := mul_le_mul hs.2 hzX (abs_nonneg _) zero_le_one
        have hγ_norm : ‖γ s‖ ≤ 4 * |ω| := by
          calc ‖γ s‖ ≤ ‖(s : ℂ) * (z.re : ℂ)‖ + ‖Complex.I * (z.im : ℂ)‖ := norm_add_le _ _
            _ = |s| * |z.re| + |z.im| := by simp [Complex.norm_real, Real.norm_eq_abs]
            _ ≤ 4 * |ω| := by rw [abs_of_nonneg hs.1]; linarith
        have hw_norm : ‖w‖ ≤ 5 * |ω| := by
          calc ‖w‖ = ‖(w - γ s) + γ s‖ := by ring_nf
            _ ≤ ‖w - γ s‖ + ‖γ s‖ := norm_add_le _ _
            _ ≤ 5 * |ω| := by linarith
        refine (norm_weierstrassFactor_le_exp hω0 w).trans (Real.exp_le_exp.mpr ?_)
        calc 11 * |ω|⁻¹ * ‖w‖ ≤ 11 * |ω|⁻¹ * (5 * |ω|) := by gcongr
          _ = 55 * (|ω|⁻¹ * |ω|) := by ring
          _ = 55 := by rw [inv_mul_cancel₀ habs_pos.ne', mul_one]
      have hcderiv : ‖deriv (weierstrassFactor ω) (γ s)‖ ≤ Real.exp 55 / |ω| := by
        rw [← Complex.cderiv_eq_deriv isOpen_univ
          (differentiable_weierstrassFactor ω).differentiableOn habs_pos (Set.subset_univ _)]
        exact Complex.norm_cderiv_le habs_pos hsphere
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖deriv (weierstrassFactor ω) (γ s)‖ * |z.re|
          ≤ (Real.exp 55 / |ω|) * X := mul_le_mul hcderiv hzX (abs_nonneg _) (by positivity)
        _ = Real.exp 55 * X / |ω| := by ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hderiv_bound s hs).1) (fun s hs ↦ (hderiv_bound s hs).2)
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hγ0 : γ 0 = Complex.I * (z.im : ℂ) := by simp [γ]
    rw [hγ1, hγ0, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
    calc ‖weierstrassFactor ω z‖
        ≤ ‖weierstrassFactor ω (Complex.I * (z.im : ℂ))‖ +
            ‖weierstrassFactor ω z - weierstrassFactor ω (Complex.I * (z.im : ℂ))‖ :=
          norm_le_insert' _ _
      _ ≤ 1 + Real.exp 55 * X / |ω| :=
          add_le_add (norm_weierstrassFactor_I_mul_le_one hω0 z.im) hmvt
      _ ≤ Real.exp (Real.exp 55 * X / |ω|) := by
          linarith [Real.add_one_le_exp (Real.exp 55 * X / |ω|)]

private lemma norm_weierstrassFactor_sub_one_le {ω : ℝ} (hω : ω ≠ 0)
    {z : ℂ} (hz : ‖z‖ ≤ |ω| / 2) :
    ‖weierstrassFactor ω z - 1‖ ≤ 21000 * (|ω|⁻¹ * ‖z‖) ^ 2 := by
  have habs_pos : 0 < |ω| := abs_pos.mpr hω
  set u : ℝ := |ω|⁻¹ * ‖z‖
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu_half : u ≤ 1 / 2 := by dsimp [u]; rw [inv_mul_le_iff₀ habs_pos]; linarith
  have hu1 : u ≤ 1 := hu_half.trans (by norm_num)
  have hu_sq : u ^ 2 ≤ 1 / 4 := by nlinarith
  have hexp1_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  set A : ℂ := sincSinh |ω|⁻¹ z
  have hA_sub : ‖A - 1‖ ≤ 3 * u ^ 2 := by
    have := norm_sincSinh_sub_one_le (inv_nonneg.mpr habs_pos.le) hu1; nlinarith [sq_nonneg u]
  have hA_norm : ‖A‖ ≤ 2 := by linarith [norm_le_insert' A 1, norm_one (α := ℂ)]
  have hA9_sub : ‖A ^ 9 - 1‖ ≤ 6912 * u ^ 2 := by
    have hgeom : A ^ 9 - 1 = (A - 1) * ∑ k ∈ Finset.range 9, A ^ k := by
      simpa [mul_comm] using (geom_sum₂_mul A (1 : ℂ) 9).symm
    have hsum_le : ‖∑ k ∈ Finset.range 9, A ^ k‖ ≤ 9 * 2 ^ 8 := by
      calc ‖∑ k ∈ Finset.range 9, A ^ k‖
          ≤ ∑ k ∈ Finset.range 9, ‖A‖ ^ k := by
            simpa only [norm_pow] using norm_sum_le (Finset.range 9) (fun k ↦ A ^ k)
        _ ≤ ∑ _k ∈ Finset.range 9, (2 : ℝ) ^ 8 := Finset.sum_le_sum fun k hk ↦
            (pow_le_pow_left₀ (norm_nonneg _) hA_norm k).trans
              (pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        _ = 9 * 2 ^ 8 := by simp
    rw [hgeom, norm_mul]
    calc ‖A - 1‖ * ‖∑ k ∈ Finset.range 9, A ^ k‖
        ≤ (3 * u ^ 2) * (9 * 2 ^ 8) := mul_le_mul hA_sub hsum_le (norm_nonneg _) (by positivity)
      _ = 6912 * u ^ 2 := by ring
  set w : ℂ := z / (ω : ℂ)
  have hwnorm : ‖w‖ = u := by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
  set B : ℂ := (1 - w) * Complex.exp w
  have hB_sub : ‖B - 1‖ ≤ 6 * u ^ 2 := by
    have hBid : B - 1 = (Complex.exp w - 1 - w) - w * (Complex.exp w - 1) := by dsimp [B]; ring
    have ht1 : ‖Complex.exp w - 1 - w‖ ≤ u ^ 2 := by
      simpa [hwnorm] using Complex.norm_exp_sub_one_sub_id_le (hwnorm.le.trans hu1)
    have ht2 : ‖Complex.exp w - 1‖ ≤ 2 * u := by
      have htri := norm_add_le (Complex.exp w - 1 - w) w
      simp only [sub_add_cancel, hwnorm] at htri; nlinarith
    rw [hBid]
    calc ‖(Complex.exp w - 1 - w) - w * (Complex.exp w - 1)‖
        ≤ ‖Complex.exp w - 1 - w‖ + ‖w‖ * ‖Complex.exp w - 1‖ := by
          simpa [norm_mul] using norm_sub_le (Complex.exp w - 1 - w) (w * (Complex.exp w - 1))
      _ ≤ u ^ 2 + u * (2 * u) := by rw [hwnorm]; gcongr
      _ ≤ 6 * u ^ 2 := by nlinarith
  have hB_norm : ‖B‖ ≤ 3 := by linarith [norm_le_insert' B 1, norm_one (α := ℂ)]
  have hAB : weierstrassFactor ω z - 1 = (A ^ 9 - 1) * B + (B - 1) := by
    dsimp [weierstrassFactor, A, B, w]; ring
  calc ‖weierstrassFactor ω z - 1‖
      ≤ ‖A ^ 9 - 1‖ * ‖B‖ + ‖B - 1‖ := by rw [hAB, ← norm_mul]; exact norm_add_le _ _
    _ ≤ (6912 * u ^ 2) * 3 + 6 * u ^ 2 := by gcongr
    _ ≤ 21000 * u ^ 2 := by nlinarith [sq_nonneg u]

private noncomputable def weierstrassProd (S : Set ℝ) (z : ℂ) : ℂ :=
  ∏' ω : S, weierstrassFactor ω.val z

private lemma hasProdUniformlyOn_weierstrassProd {S : Set ℝ} (hS0 : ∀ ω ∈ S, ω ≠ 0)
    (hsum : Summable (fun ω : S ↦ |ω.val|⁻¹)) {R : ℝ} (hR : 0 < R) :
    HasProdUniformlyOn (fun ω : S ↦ fun z ↦ weierstrassFactor ω.val z)
      (weierstrassProd S) (Metric.closedBall 0 R) := by
  have hconv : HasProdUniformlyOn (fun ω : S ↦ fun z ↦ 1 + (weierstrassFactor ω.val z - 1))
      (fun z ↦ ∏' ω : S, (1 + (weierstrassFactor ω.val z - 1))) (Metric.closedBall 0 R) := by
    refine Summable.hasProdUniformlyOn_one_add (isCompact_closedBall 0 R)
      (hsum.mul_left (21000 * R ^ 2)) ?_ fun ω ↦
      ((differentiable_weierstrassFactor ω.val).continuous.sub continuous_const).continuousOn
    filter_upwards [hsum.tendsto_cofinite_zero.eventually_le_const (lt_min zero_lt_one
      (div_pos one_pos (mul_pos two_pos hR)))] with ω hω z hz
    have habs_pos : 0 < |ω.val| := abs_pos.mpr (hS0 ω.val ω.property)
    have hle1 : |ω.val|⁻¹ ≤ 1 := hω.trans (min_le_left _ _)
    have hleR : ‖z‖ ≤ |ω.val| / 2 := by
      rw [mem_closedBall_zero_iff] at hz
      have h1 : |ω.val|⁻¹ * (2 * R) ≤ 1 := (mul_le_mul_of_nonneg_right (hω.trans (min_le_right _ _))
        (by positivity)).trans (le_of_eq (one_div_mul_cancel (ne_of_gt (mul_pos two_pos hR))))
      rw [inv_mul_le_iff₀ habs_pos] at h1; linarith
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    calc ‖weierstrassFactor ω.val z - 1‖
        ≤ 21000 * (|ω.val|⁻¹ * ‖z‖) ^ 2 :=
          norm_weierstrassFactor_sub_one_le (hS0 ω.val ω.property) hleR
      _ ≤ 21000 * R ^ 2 * (|ω.val|⁻¹ * |ω.val|⁻¹) := by
          have : (|ω.val|⁻¹ * ‖z‖) ^ 2 ≤ (|ω.val|⁻¹ * R) ^ 2 := by gcongr
          nlinarith
      _ ≤ 21000 * R ^ 2 * |ω.val|⁻¹ := by
          have : |ω.val|⁻¹ * |ω.val|⁻¹ ≤ 1 * |ω.val|⁻¹ := by gcongr
          nlinarith [sq_nonneg R]
  have hfn : (fun ω : S ↦ fun z ↦ 1 + (weierstrassFactor ω.val z - 1)) =
      fun ω : S ↦ fun z ↦ weierstrassFactor ω.val z := by ext ω z; ring
  have heq : (fun z ↦ ∏' ω : S, (1 + (weierstrassFactor ω.val z - 1))) = weierstrassProd S := by
    ext z; simp only [weierstrassProd, add_sub_cancel]
  rwa [hfn, heq] at hconv

private lemma differentiable_weierstrassProd {S : Set ℝ} (hS0 : ∀ ω ∈ S, ω ≠ 0)
    (hsum : Summable (fun ω : S ↦ |ω.val|⁻¹)) : Differentiable ℂ (weierstrassProd S) := by
  intro z₀
  have hp := hasProdUniformlyOn_iff_tendstoUniformlyOn.mp
    (hasProdUniformlyOn_weierstrassProd hS0 hsum
      (add_pos_of_nonneg_of_pos (norm_nonneg z₀) two_pos))
  have htend :
      TendstoLocallyUniformlyOn (fun F : Finset S ↦ fun z ↦ ∏ ω ∈ F, weierstrassFactor ω.val z)
        (weierstrassProd S) (SummationFilter.unconditional S).filter (Metric.ball z₀ 1) :=
    (hp.mono fun z hz ↦ by
      rw [mem_ball, dist_eq_norm] at hz; rw [mem_closedBall_zero_iff]
      calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ ‖z₀‖ + 2 := by linarith).tendstoLocallyUniformlyOn
  refine (htend.differentiableOn (Eventually.of_forall fun F ↦ ?_)
    Metric.isOpen_ball).differentiableAt (Metric.ball_mem_nhds z₀ zero_lt_one)
  have hdiffF : Differentiable ℂ (fun z ↦ ∏ ω ∈ F, weierstrassFactor ω.val z) := by
    induction F using Finset.induction_on with
    | empty => simp [differentiable_const]
    | insert ω F hω ih =>
      intro z; simp_rw [Finset.prod_insert hω]
      exact (differentiable_weierstrassFactor ω.val z).mul (ih z)
  exact hdiffF.differentiableOn

private lemma weierstrassProd_eq_zero_of_mem {S : Set ℝ} (hS0 : ∀ ω ∈ S, ω ≠ 0)
    (hsum : Summable (fun ω : S ↦ |ω.val|⁻¹)) {ω₀ : ℝ} (hω₀ : ω₀ ∈ S) :
    weierstrassProd S (ω₀ : ℂ) = 0 := by
  set R₀ : ℝ := ‖(ω₀ : ℂ)‖ + 1
  have hR₀ : 0 < R₀ := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hp := (hasProdUniformlyOn_weierstrassProd hS0 hsum hR₀).hasProd
    (mem_closedBall_zero_iff.mpr (le_add_of_nonneg_right zero_le_one))
  have hp0 : HasProd (fun ω : S ↦ weierstrassFactor ω.val (ω₀ : ℂ)) 0 := by
    rw [HasProd, SummationFilter.unconditional_filter]
    have hev : ∀ᶠ F : Finset S in atTop, (∏ ω ∈ F, weierstrassFactor ω.val (ω₀ : ℂ)) = 0 :=
      Filter.eventually_atTop.mpr ⟨{⟨ω₀, hω₀⟩}, fun F hF ↦
        Finset.prod_eq_zero (s := F) (i := ⟨ω₀, hω₀⟩) (hF (Finset.mem_singleton_self _))
          (weierstrassFactor_self_eq_zero (hS0 ω₀ hω₀))⟩
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact hp.unique hp0

private lemma weierstrassProd_ofReal_ne_zero {S : Set ℝ} (hS0 : ∀ ω ∈ S, ω ≠ 0)
    (hsum : Summable (fun ω : S ↦ |ω.val|⁻¹)) {x : ℝ} (hx : x ∉ S) :
    weierstrassProd S (x : ℂ) ≠ 0 := by
  let a : S → ℂ := fun ω ↦ weierstrassFactor ω.val (x : ℂ)
  have ha_ne : ∀ ω : S, a ω ≠ 0 := fun ω ↦
    weierstrassFactor_ofReal_ne_zero (hS0 ω.val ω.property) (fun h ↦ hx (h ▸ ω.property))
  set R₀ : ℝ := ‖(x : ℂ)‖ + 1
  have hR₀ : 0 < R₀ := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hp := (hasProdUniformlyOn_weierstrassProd hS0 hsum hR₀).hasProd
    (mem_closedBall_zero_iff.mpr (le_add_of_nonneg_right zero_le_one))
  have hsum_a : Summable (fun ω : S ↦ ‖a ω - 1‖) := by
    refine Summable.of_norm_bounded_eventually (g := fun ω : S ↦ 21000 * |x| ^ 2 * |ω.val|⁻¹)
      (hsum.mul_left _) ?_
    filter_upwards [hsum.tendsto_cofinite_zero.eventually_le_const (lt_min zero_lt_one
      (div_pos one_pos (by positivity : 0 < 2 * (|x| + 1))))] with ω hω
    have habs_pos : 0 < |ω.val| := abs_pos.mpr (hS0 ω.val ω.property)
    have hle : ‖(x : ℂ)‖ ≤ |ω.val| / 2 := by
      have h1 : |ω.val|⁻¹ * (2 * (|x| + 1)) ≤ 1 := (mul_le_mul_of_nonneg_right
        (hω.trans (min_le_right _ _)) (by positivity)).trans
        (le_of_eq (one_div_mul_cancel (ne_of_gt (by positivity : 0 < 2 * (|x| + 1)))))
      rw [inv_mul_le_iff₀ habs_pos] at h1; rw [Complex.norm_real, Real.norm_eq_abs]; linarith
    have hle1 : |ω.val|⁻¹ ≤ 1 := hω.trans (min_le_left _ _)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖a ω - 1‖ ≤ 21000 * (|ω.val|⁻¹ * |x|) ^ 2 := by
          simpa [a] using norm_weierstrassFactor_sub_one_le (hS0 ω.val ω.property) hle
      _ = 21000 * |x| ^ 2 * (|ω.val|⁻¹ * |ω.val|⁻¹) := by ring
      _ ≤ 21000 * |x| ^ 2 * |ω.val|⁻¹ := by
          have : |ω.val|⁻¹ * |ω.val|⁻¹ ≤ 1 * |ω.val|⁻¹ := by gcongr
          nlinarith [sq_nonneg |x|]
  have hev_half : ∀ᶠ ω : S in cofinite, ‖a ω - 1‖ ≤ 1 / 2 :=
    hsum_a.tendsto_cofinite_zero.eventually_le_const (by norm_num)
  rw [Filter.eventually_cofinite] at hev_half
  let F₀ : Finset S := hev_half.toFinset
  let c₀ : ℝ := ‖∏ ω ∈ F₀, a ω‖ * Real.exp (-2 * ∑' ω : S, ‖a ω - 1‖)
  have hc₀_pos : 0 < c₀ := mul_pos
    (norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun ω _ ↦ ha_ne ω)) (Real.exp_pos _)
  have hlow : ∀ᶠ F : Finset S in atTop, c₀ ≤ ‖∏ ω ∈ F, a ω‖ := by
    refine Filter.eventually_atTop.mpr ⟨F₀, fun F hF ↦ ?_⟩
    rw [← Finset.prod_sdiff hF, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc Real.exp (-2 * ∑' ω : S, ‖a ω - 1‖)
        ≤ Real.exp (-2 * ∑ ω ∈ F \ F₀, ‖a ω - 1‖) := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (hsum_a.sum_le_tsum (F \ F₀) fun _ _ ↦ norm_nonneg _)
            (by norm_num))
      _ = ∏ ω ∈ F \ F₀, Real.exp (-2 * ‖a ω - 1‖) := by rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ ∏ ω ∈ F \ F₀, ‖a ω‖ := by
          gcongr with ω hω
          have hle_half : ‖a ω - 1‖ ≤ 1 / 2 := by
            by_contra hgt
            exact (Finset.mem_sdiff.mp hω).2 (hev_half.mem_toFinset.mpr hgt)
          set r : ℝ := ‖a ω - 1‖
          have hr0 : 0 ≤ r := norm_nonneg _
          have hexp_le : Real.exp (-2 * r) ≤ 1 - r := by
            rw [show -2 * r = -(2 * r) by ring, Real.exp_neg, inv_eq_one_div,
              div_le_iff₀ (Real.exp_pos _)]
            nlinarith [Real.add_one_le_exp (2 * r)]
          have hnorm_a : 1 - r ≤ ‖a ω‖ := by
            simpa [r, norm_sub_rev] using norm_sub_norm_le (1 : ℂ) (1 - a ω)
          exact hexp_le.trans hnorm_a
      _ = ‖∏ ω ∈ F \ F₀, a ω‖ := (norm_prod _ _).symm
  exact norm_pos_iff.mp (hc₀_pos.trans_le (ge_of_tendsto hp.norm hlow))

private lemma norm_weierstrassProd_le_exp {S : Set ℝ} (hS0 : ∀ ω ∈ S, ω ≠ 0)
    (hsum : Summable (fun ω : S ↦ |ω.val|⁻¹)) (z : ℂ) :
    ‖weierstrassProd S z‖ ≤ Real.exp (11 * (∑' ω : S, |ω.val|⁻¹) * ‖z‖) := by
  set R₀ : ℝ := ‖z‖ + 1
  have hR₀ : 0 < R₀ := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hp := (hasProdUniformlyOn_weierstrassProd hS0 hsum hR₀).hasProd
    (mem_closedBall_zero_iff.mpr (le_add_of_nonneg_right zero_le_one))
  refine le_of_tendsto hp.norm (Eventually.of_forall fun F ↦ ?_)
  calc ‖∏ ω ∈ F, weierstrassFactor ω.val z‖
      = ∏ ω ∈ F, ‖weierstrassFactor ω.val z‖ := norm_prod _ _
    _ ≤ ∏ ω ∈ F, Real.exp (11 * |ω.val|⁻¹ * ‖z‖) := by
        gcongr with ω _
        exact norm_weierstrassFactor_le_exp (hS0 ω.val ω.property) z
    _ = Real.exp (11 * (∑ ω ∈ F, |ω.val|⁻¹) * ‖z‖) := by
        rw [← Real.exp_sum]; congr 1; simp [Finset.mul_sum, Finset.sum_mul]
    _ ≤ Real.exp (11 * (∑' ω : S, |ω.val|⁻¹) * ‖z‖) := by
        gcongr; exact hsum.sum_le_tsum F fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _)

private lemma exists_strip_bound_weierstrassProd {S : Set ℝ} (hS0 : ∀ ω ∈ S, ω ≠ 0)
    (hsum : Summable (fun ω : S ↦ |ω.val|⁻¹)) {X : ℝ} (hX : 0 ≤ X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |z.re| ≤ X → ‖weierstrassProd S z‖ ≤ C := by
  have hev : ∀ᶠ ω : S in cofinite, 2 * (X + 1) ≤ |ω.val| := by
    filter_upwards [hsum.tendsto_cofinite_zero.eventually_le_const
      (div_pos one_pos (by positivity : 0 < 2 * (X + 1)))] with ω hω
    have habs_pos : 0 < |ω.val| := abs_pos.mpr (hS0 ω.val ω.property)
    have h1 : |ω.val|⁻¹ * (2 * (X + 1)) ≤ 1 := (mul_le_mul_of_nonneg_right hω (by positivity)).trans
      (le_of_eq (one_div_mul_cancel (ne_of_gt (by positivity : 0 < 2 * (X + 1)))))
    rw [inv_mul_le_iff₀ habs_pos, mul_one] at h1; exact h1
  rw [Filter.eventually_cofinite] at hev
  let F₀ : Finset S := hev.toFinset
  let C₀ : ℝ := (∏ ω ∈ F₀, (2 + |ω.val|⁻¹ * X) * Real.exp (11 * (|ω.val|⁻¹ * X + 1))) *
    Real.exp (Real.exp 55 * X * ∑' ω : S, |ω.val|⁻¹)
  refine ⟨C₀, by positivity, fun z hzX ↦ ?_⟩
  set R₀ : ℝ := ‖z‖ + 1
  have hR₀ : 0 < R₀ := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hp := (hasProdUniformlyOn_weierstrassProd hS0 hsum hR₀).hasProd
    (mem_closedBall_zero_iff.mpr (le_add_of_nonneg_right zero_le_one))
  refine le_of_tendsto hp.norm (Filter.eventually_atTop.mpr ⟨F₀, fun F hF ↦ ?_⟩)
  rw [← Finset.prod_sdiff hF, norm_mul, mul_comm]
  have hF₀_bd : ‖∏ ω ∈ F₀, weierstrassFactor ω.val z‖ ≤
      ∏ ω ∈ F₀, (2 + |ω.val|⁻¹ * X) * Real.exp (11 * (|ω.val|⁻¹ * X + 1)) := by
    rw [norm_prod]
    gcongr with ω _
    have habs_pos : 0 < |ω.val| := abs_pos.mpr (hS0 ω.val ω.property)
    have hinv_pos : 0 < |ω.val|⁻¹ := inv_pos.mpr habs_pos
    by_cases him1 : 1 ≤ |ω.val|⁻¹ * |z.im|
    · have hzim0 : z.im ≠ 0 := fun h0 ↦ by rw [h0, abs_zero, mul_zero] at him1; linarith
      have hs2 : ‖1 - z / (ω.val : ℂ)‖ ≤ (2 + |ω.val|⁻¹ * X) * (|ω.val|⁻¹ * |z.im|) := by
        have h1 : ‖1 - z / (ω.val : ℂ)‖ ≤ 1 + |ω.val|⁻¹ * (|z.re| + |z.im|) := by
          calc ‖1 - z / (ω.val : ℂ)‖ ≤ 1 + |ω.val|⁻¹ * ‖z‖ := by
                simpa [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul] using
                  norm_sub_le (1 : ℂ) (z / (ω.val : ℂ))
            _ ≤ 1 + |ω.val|⁻¹ * (|z.re| + |z.im|) := by
                gcongr; exact Complex.norm_le_abs_re_add_abs_im z
        have : |ω.val|⁻¹ * |z.re| ≤ |ω.val|⁻¹ * X := mul_le_mul_of_nonneg_left hzX hinv_pos.le
        nlinarith [mul_nonneg hinv_pos.le hX]
      have hs3 : ‖Complex.exp (z / (ω.val : ℂ))‖ ≤ Real.exp (|ω.val|⁻¹ * X) := by
        rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
        have hre : (z / (ω.val : ℂ)).re = z.re * ω.val⁻¹ := by
          rw [div_eq_mul_inv, ← Complex.ofReal_inv]; simp
        rw [hre]
        calc z.re * ω.val⁻¹ ≤ |ω.val|⁻¹ * |z.re| := by
              rw [← abs_inv, ← abs_mul, mul_comm]; exact le_abs_self _
          _ ≤ |ω.val|⁻¹ * X := mul_le_mul_of_nonneg_left hzX hinv_pos.le
      have h9 : ‖sincSinh |ω.val|⁻¹ z‖ ^ 9 ≤
          Real.exp (9 * |ω.val|⁻¹ * X) / (|ω.val|⁻¹ * |z.im|) := by
        have hbase : ‖sincSinh |ω.val|⁻¹ z‖ ≤ Real.exp (|ω.val|⁻¹ * X) / (|ω.val|⁻¹ * |z.im|) :=
          (norm_sincSinh_le_div_abs_im hinv_pos hzim0).trans (div_le_div_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzX hinv_pos.le)) (by positivity))
        calc ‖sincSinh |ω.val|⁻¹ z‖ ^ 9
            ≤ (Real.exp (|ω.val|⁻¹ * X) / (|ω.val|⁻¹ * |z.im|)) ^ 9 :=
              pow_le_pow_left₀ (norm_nonneg _) hbase 9
          _ = Real.exp (9 * |ω.val|⁻¹ * X) / (|ω.val|⁻¹ * |z.im|) ^ 9 := by
              rw [div_pow, ← Real.exp_natCast_mul]; ring_nf
          _ ≤ Real.exp (9 * |ω.val|⁻¹ * X) / (|ω.val|⁻¹ * |z.im|) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
                (le_self_pow₀ him1 (by omega))
      rw [weierstrassFactor, norm_mul, norm_pow, norm_mul, ← mul_assoc]
      calc ‖sincSinh |ω.val|⁻¹ z‖ ^ 9 * ‖1 - z / (ω.val : ℂ)‖ * ‖Complex.exp (z / (ω.val : ℂ))‖
          ≤ (Real.exp (9 * |ω.val|⁻¹ * X) / (|ω.val|⁻¹ * |z.im|)) *
              ((2 + |ω.val|⁻¹ * X) * (|ω.val|⁻¹ * |z.im|)) * Real.exp (|ω.val|⁻¹ * X) := by gcongr
        _ = (2 + |ω.val|⁻¹ * X) * (Real.exp (9 * |ω.val|⁻¹ * X) * Real.exp (|ω.val|⁻¹ * X)) := by
            have ht0 : |ω.val|⁻¹ * |z.im| ≠ 0 := by linarith
            field_simp [ht0]
        _ ≤ (2 + |ω.val|⁻¹ * X) * Real.exp (11 * (|ω.val|⁻¹ * X + 1)) := by
            rw [← Real.exp_add]; gcongr; linarith [mul_nonneg hinv_pos.le hX]
    · push Not at him1
      have hzim : |z.im| ≤ |ω.val| := by linarith [(inv_mul_lt_iff₀ habs_pos).mp him1]
      have hzn : ‖z‖ ≤ X + |ω.val| := (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)
      calc ‖weierstrassFactor ω.val z‖ ≤ Real.exp (11 * |ω.val|⁻¹ * ‖z‖) :=
            norm_weierstrassFactor_le_exp (hS0 ω.val ω.property) z
        _ ≤ Real.exp (11 * |ω.val|⁻¹ * (X + |ω.val|)) := by gcongr
        _ = Real.exp (11 * (|ω.val|⁻¹ * X + 1)) := by
            rw [show 11 * |ω.val|⁻¹ * (X + |ω.val|) =
                11 * (|ω.val|⁻¹ * X) + 11 * (|ω.val|⁻¹ * |ω.val|) by
              ring, inv_mul_cancel₀ habs_pos.ne']; ring_nf
        _ ≤ (2 + |ω.val|⁻¹ * X) * Real.exp (11 * (|ω.val|⁻¹ * X + 1)) := by
            nlinarith [Real.exp_pos (11 * (|ω.val|⁻¹ * X + 1)), mul_nonneg hinv_pos.le hX]
  have htail_bd : ‖∏ ω ∈ F \ F₀, weierstrassFactor ω.val z‖ ≤
      Real.exp (Real.exp 55 * X * ∑' ω : S, |ω.val|⁻¹) := by
    rw [norm_prod]
    calc ∏ ω ∈ F \ F₀, ‖weierstrassFactor ω.val z‖
        ≤ ∏ ω ∈ F \ F₀, Real.exp (Real.exp 55 * X / |ω.val|) := by
          gcongr with ω hω
          exact norm_weierstrassFactor_strip_le hX
            (by by_contra hlt; exact (Finset.mem_sdiff.mp hω).2 (hev.mem_toFinset.mpr hlt)) hzX
      _ = Real.exp (Real.exp 55 * X * ∑ ω ∈ F \ F₀, |ω.val|⁻¹) := by
          rw [← Real.exp_sum]; congr 1; simp [div_eq_mul_inv, Finset.mul_sum]
      _ ≤ Real.exp (Real.exp 55 * X * ∑' ω : S, |ω.val|⁻¹) := by
          gcongr; exact hsum.sum_le_tsum (F \ F₀) fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _)
  exact mul_le_mul hF₀_bd htail_bd (norm_nonneg _) (by positivity)

private lemma exists_finset_prod_sub_bounds (F : Finset ℝ) {L : ℝ} (hL : 0 < L) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
      ‖∏ ω ∈ F, (z - (ω : ℂ))‖ ≤ C * Real.exp ((L / 4) * ‖z‖)) ∧
    (∀ X : ℝ, 0 ≤ X → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |z.re| ≤ X →
      ‖∏ ω ∈ F, (z - (ω : ℂ))‖ ≤ C * (1 + |z.im|) ^ F.card) := by
  refine ⟨?_, ?_⟩
  · set δ : ℝ := (L / 4) / ((F.card : ℝ) + 1)
    have hδ_pos : 0 < δ := by positivity
    have hprod_nonneg : 0 ≤ ∏ ω ∈ F, (1 + |ω|) := Finset.prod_nonneg fun _ _ ↦ by positivity
    refine ⟨(∏ ω ∈ F, (1 + |ω|)) * (1 / δ + 1) ^ F.card, by positivity, fun z ↦ ?_⟩
    have h1 : ‖∏ ω ∈ F, (z - (ω : ℂ))‖ ≤ (∏ ω ∈ F, (1 + |ω|)) * (1 + ‖z‖) ^ F.card := by
      rw [norm_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      gcongr with ω _
      have hsub : ‖z - (ω : ℂ)‖ ≤ ‖z‖ + |ω| :=
        (norm_sub_le z (ω : ℂ)).trans (by rw [Complex.norm_real, Real.norm_eq_abs])
      nlinarith [abs_nonneg ω, norm_nonneg z]
    have h2 : 1 + ‖z‖ ≤ (1 / δ + 1) * (1 + δ * ‖z‖) := by
      have hmul_δ : (1 / δ) * (δ * ‖z‖) = ‖z‖ := by
        rw [one_div, ← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul]
      have hpos_δ : 0 ≤ 1 / δ := by positivity
      nlinarith [mul_nonneg hδ_pos.le (norm_nonneg z)]
    have h3 : (1 + δ * ‖z‖) ^ F.card ≤ Real.exp ((L / 4) * ‖z‖) := by
      calc (1 + δ * ‖z‖) ^ F.card ≤ (Real.exp (δ * ‖z‖)) ^ F.card :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (δ * ‖z‖)]) F.card
        _ = Real.exp ((F.card : ℝ) * δ * ‖z‖) := by rw [← Real.exp_natCast_mul, mul_assoc]
        _ ≤ Real.exp ((L / 4) * ‖z‖) := Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (by linarith) hδ_pos.le).trans
              (mul_div_cancel₀ (L / 4) (by positivity : ((F.card : ℝ) + 1) ≠ 0)).le)
              (norm_nonneg z))
    calc ‖∏ ω ∈ F, (z - (ω : ℂ))‖
        ≤ (∏ ω ∈ F, (1 + |ω|)) * ((1 / δ + 1) * (1 + δ * ‖z‖)) ^ F.card :=
          h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 F.card)
            hprod_nonneg)
      _ = ((∏ ω ∈ F, (1 + |ω|)) * (1 / δ + 1) ^ F.card) * (1 + δ * ‖z‖) ^ F.card := by
          rw [mul_pow]; ring
      _ ≤ ((∏ ω ∈ F, (1 + |ω|)) * (1 / δ + 1) ^ F.card) * Real.exp ((L / 4) * ‖z‖) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  · intro X hX
    refine ⟨∏ ω ∈ F, (1 + |ω| + X), Finset.prod_nonneg fun _ _ ↦ by positivity, fun z hzX ↦ ?_⟩
    rw [norm_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    gcongr with ω _
    have h1 : ‖z - (ω : ℂ)‖ ≤ (|z.re| + |z.im|) + |ω| :=
      (norm_sub_le z (ω : ℂ)).trans
        (by rw [Complex.norm_real, Real.norm_eq_abs]; gcongr
            exact Complex.norm_le_abs_re_add_abs_im z)
    nlinarith [abs_nonneg ω, abs_nonneg z.im]

private lemma exists_entire_expType_vanish_of_summable {L : ℝ} (hL : 0 < L)
    {Ω : Set ℝ} (hΩ : Ω.Countable)
    (hsum : Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.val|⁻¹)) :
    ∃ H : ℂ → ℂ,
      Differentiable ℂ H ∧
      (∀ ω ∈ Ω, H (ω : ℂ) = 0) ∧
      (∃ x₀ : ℝ, H (x₀ : ℂ) ≠ 0) ∧
      (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ z : ℂ, ‖H z‖ ≤ C₀ * Real.exp (L * ‖z‖)) ∧
      (∀ X : ℝ, 0 ≤ X → ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ z : ℂ, |z.re| ≤ X → ‖H z‖ ≤ C₁ / (1 + z.im ^ 2)) := by
  classical
  let ι := {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0}
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : Finset ι, (∑' ω : ι, |ω.val|⁻¹) - L / 44 < ∑ ω ∈ F₁, |ω.val|⁻¹ :=
    ((tendsto_order.mp (Summable.hasSum hsum)).1 _
      (sub_lt_self _ (by positivity : 0 < L / 44))).exists
  let F_vals : Finset ℝ := F₁.image Subtype.val ∪ if 0 ∈ Ω then {0} else ∅
  let S : Set ℝ := Ω \ (F_vals : Set ℝ)
  have hS0 : ∀ ω ∈ S, ω ≠ 0 := fun ω hω h0 ↦ by
    rcases hω with ⟨h0Ω, hnot⟩; subst h0
    exact hnot (Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp [h0Ω])))
  let emb : S → ι := fun ω ↦ ⟨ω.val, ω.property.1, hS0 ω.val ω.property⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : ι → ℝ) h)
  have hS_sum : Summable (fun ω : S ↦ |ω.val|⁻¹) := hsum.comp_injective hemb_inj
  have hS_tsum : 11 * (∑' ω : S, |ω.val|⁻¹) ≤ L / 4 := by
    have hdisj : ∀ ω : S, emb ω ∉ F₁ := fun ω hmem ↦
      ω.property.2 (Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨emb ω, hmem, rfl⟩)))
    have hcompl : (∑' ω : S, |ω.val|⁻¹) ≤ ∑' ω : {x : ι // x ∉ F₁}, |ω.val.val|⁻¹ :=
      hS_sum.tsum_le_tsum_of_inj (fun ω : S ↦ (⟨emb ω, hdisj ω⟩ : {x : ι | x ∉ F₁}))
        (fun _ _ h ↦ hemb_inj (congrArg Subtype.val h))
        (fun _ _ ↦ inv_nonneg.mpr (abs_nonneg _)) (fun _ ↦ le_rfl)
        (hsum.subtype (fun x : ι ↦ x ∉ F₁))
    have hsplit_sum := hsum.sum_add_tsum_compl (s := F₁)
    change (∑' ω : S, |ω.val|⁻¹) ≤ ∑' x : ↑(F₁ : Set ι)ᶜ, |x.val.val|⁻¹ at hcompl
    linarith
  obtain ⟨⟨CP, hCP, hP_exp⟩, hP_strip_ex⟩ := exists_finset_prod_sub_bounds F_vals hL
  set m : ℕ := F_vals.card
  set k : ℕ := m + 2
  set r : ℝ := L / 2
  have hr_pos : 0 < r := div_pos hL two_pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hrk_pos : 0 < r / k := div_pos hr_pos hk_pos
  let P : ℂ → ℂ := fun z ↦ ∏ ω ∈ F_vals, (z - (ω : ℂ))
  let M : ℂ → ℂ := fun z ↦ (sincSinh (r / k) z) ^ k
  let H : ℂ → ℂ := fun z ↦ P z * weierstrassProd S z * M z
  have hP_diff : Differentiable ℂ P := by
    dsimp only [P]
    induction F_vals using Finset.induction_on with
    | empty => simp [differentiable_const]
    | insert ω F hω ih =>
      intro z; simp_rw [Finset.prod_insert hω]
      exact ((differentiable_id.sub_const (ω : ℂ)) z).mul (ih z)
  refine ⟨H, (hP_diff.mul (differentiable_weierstrassProd hS0 hS_sum)).mul
    ((differentiable_sincSinh (r / k)).pow k), ?_, ?_, ?_, ?_⟩
  · intro ω hω
    by_cases hmem : ω ∈ F_vals
    · change (∏ j ∈ F_vals, ((ω : ℂ) - (j : ℂ))) * weierstrassProd S (ω : ℂ) * M (ω : ℂ) = 0
      rw [Finset.prod_eq_zero hmem (sub_self (ω : ℂ))]; simp only [zero_mul]
    · simp only [H, weierstrassProd_eq_zero_of_mem hS0 hS_sum ⟨hω, Finset.mem_coe.not.mpr hmem⟩,
        mul_zero, zero_mul]
  · obtain ⟨x₀, hx₀⟩ : (Ω ∪ (F_vals : Set ℝ))ᶜ.Nonempty := by
      rw [Set.nonempty_compl]; intro huniv
      exact ENNReal.zero_ne_top
        (((huniv ▸ (hΩ.union F_vals.countable_toSet)).measure_zero volume).symm.trans
          Real.volume_univ)
    refine ⟨x₀, mul_ne_zero (mul_ne_zero ?_
      (weierstrassProd_ofReal_ne_zero hS0 hS_sum fun h ↦ hx₀ (Or.inl h.1)))
      (pow_ne_zero k (sincSinh_ofReal_ne_zero hrk_pos x₀))⟩
    exact Finset.prod_ne_zero_iff.mpr fun ω hω hsub ↦
      hx₀ (Or.inr ((Complex.ofReal_injective (sub_eq_zero.mp hsub)) ▸ hω))
  · refine ⟨CP, hCP, fun z ↦ ?_⟩
    have hG_bd : ‖weierstrassProd S z‖ ≤ Real.exp ((L / 4) * ‖z‖) :=
      (norm_weierstrassProd_le_exp hS0 hS_sum z).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hS_tsum (norm_nonneg z)))
    have hM_bd : ‖M z‖ ≤ Real.exp ((L / 2) * ‖z‖) := by
      rw [norm_pow, ← show (k : ℝ) * (r / k * ‖z‖) = (L / 2) * ‖z‖ by
        rw [← mul_assoc, mul_div_cancel₀ r hk_pos.ne'], Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sincSinh_le hrk_pos.le z) k
    rw [norm_mul, norm_mul]
    calc ‖P z‖ * ‖weierstrassProd S z‖ * ‖M z‖
        ≤ (CP * Real.exp ((L / 4) * ‖z‖)) * Real.exp ((L / 4) * ‖z‖) *
            Real.exp ((L / 2) * ‖z‖) := by gcongr; exact hP_exp z
      _ = CP * (Real.exp ((L / 4) * ‖z‖) * Real.exp ((L / 4) * ‖z‖) *
            Real.exp ((L / 2) * ‖z‖)) := by ring
      _ = CP * Real.exp (L * ‖z‖) := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  · intro X hX
    obtain ⟨CG, hCG, hG_strip⟩ := exists_strip_bound_weierstrassProd hS0 hS_sum hX
    obtain ⟨CPX, hCPX_nonneg, hP_strip⟩ := hP_strip_ex X hX
    set cM : ℝ := r / k
    set CMX : ℝ := (Real.exp (r * X) * (2 + 2 * cM⁻¹)) ^ k
    have hCMX_nonneg : 0 ≤ CMX :=
      pow_nonneg (mul_nonneg (Real.exp_pos _).le (by have := inv_nonneg.mpr hrk_pos.le; linarith)) k
    refine ⟨CPX * CG * CMX, mul_nonneg (mul_nonneg hCPX_nonneg hCG) hCMX_nonneg, fun z hzX ↦ ?_⟩
    have hM_strip : ‖M z‖ * (1 + |z.im|) ^ k ≤ CMX := by
      have hsinc_1 : ‖sincSinh cM z‖ * (1 + |z.im|) ≤ Real.exp (r * X) * (2 + 2 * cM⁻¹) := by
        have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have hre_bd : cM * |z.re| ≤ r * X :=
          mul_le_mul (div_le_self hr_pos.le hk_ge_one) hzX (abs_nonneg _) hr_pos.le
        have hcM_inv : 0 ≤ cM⁻¹ := inv_nonneg.mpr hrk_pos.le
        by_cases him1 : |z.im| ≤ 1
        · calc ‖sincSinh cM z‖ * (1 + |z.im|) ≤ Real.exp (cM * |z.re|) * 2 :=
                mul_le_mul (norm_sincSinh_le_abs_re hrk_pos.le z) (by linarith)
                  (add_nonneg zero_le_one (abs_nonneg _)) (Real.exp_pos _).le
            _ ≤ Real.exp (r * X) * (2 + 2 * cM⁻¹) := by
                nlinarith [Real.exp_pos (r * X), Real.exp_le_exp.mpr hre_bd]
        · push Not at him1
          have hzim0 : z.im ≠ 0 := fun h0 ↦ by simp [h0] at him1; linarith
          calc ‖sincSinh cM z‖ * (1 + |z.im|)
              ≤ (Real.exp (cM * |z.re|) / (cM * |z.im|)) * (2 * |z.im|) :=
                mul_le_mul (norm_sincSinh_le_div_abs_im hrk_pos hzim0) (by linarith)
                  (add_nonneg zero_le_one (abs_nonneg _))
                  (div_nonneg (Real.exp_pos _).le (mul_nonneg hrk_pos.le (abs_nonneg _)))
            _ = Real.exp (cM * |z.re|) * (2 * cM⁻¹) * (|z.im| * |z.im|⁻¹) := by
                rw [div_eq_mul_inv, mul_inv]; ring
            _ = Real.exp (cM * |z.re|) * (2 * cM⁻¹) := by
                rw [mul_inv_cancel₀ (abs_ne_zero.mpr hzim0), mul_one]
            _ ≤ Real.exp (r * X) * (2 + 2 * cM⁻¹) := by
                nlinarith [Real.exp_pos (r * X), Real.exp_le_exp.mpr hre_bd]
      rw [norm_pow, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (add_nonneg zero_le_one (abs_nonneg _)))
        hsinc_1 k
    have hprod_le : ‖H z‖ * (1 + z.im ^ 2) ≤ CPX * CG * CMX := by
      have h1 : ‖H z‖ * ((1 + |z.im|) ^ m * (1 + |z.im|) ^ 2) ≤
          (CPX * CG * CMX) * (1 + |z.im|) ^ m := by
        calc ‖H z‖ * ((1 + |z.im|) ^ m * (1 + |z.im|) ^ 2)
            = (‖P z‖ * ‖weierstrassProd S z‖) * (‖M z‖ * (1 + |z.im|) ^ k) := by
              rw [norm_mul, norm_mul]; simp only [k]; rw [pow_add]; ring
          _ ≤ (CPX * (1 + |z.im|) ^ m) * CG * CMX := by
              gcongr
              · exact hP_strip z hzX
              · exact hG_strip z hzX
          _ = (CPX * CG * CMX) * (1 + |z.im|) ^ m := by ring
      have h2 : ‖H z‖ * (1 + |z.im|) ^ 2 ≤ CPX * CG * CMX :=
        le_of_mul_le_mul_right (by linarith)
          (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)) m)
      have hsq_le : 1 + z.im ^ 2 ≤ (1 + |z.im|) ^ 2 := by
        rw [← sq_abs z.im]; nlinarith [abs_nonneg z.im]
      exact (mul_le_mul_of_nonneg_left hsq_le (norm_nonneg _)).trans h2
    exact (le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).mpr hprod_le

end NecessityHelpers

section MainTheorems

/-- **Paley–Wiener annihilating weight for summable real-exponent sets**:
if `0 < A < B` and `Ω ⊆ ℝ` is countable with `∑_{ω ∈ Ω \ {0}} |ω|⁻¹ < ∞`, then there exists a
nonzero continuous weight `w ∈ C(Set.Icc A B, ℂ)` orthogonal to `x ↦ (x : ℂ) ^ (ω : ℂ)` on
`Set.Icc A B` for every `ω ∈ Ω`. -/
theorem exists_continuous_weight_orthogonal_rpow {A B : ℝ} (hA : 0 < A) (hAB : A < B)
    {Ω : Set ℝ} (hΩ : Ω.Countable)
    (hsum : Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.val|⁻¹)) :
    ∃ w : C(Set.Icc A B, ℂ), w ≠ 0 ∧
      ∀ ω ∈ Ω, (∫ x in Set.Icc A B, ((x : ℂ) ^ (ω : ℂ)) * extendIccZero w x) = 0 := by
  let L : ℝ := (Real.log B - Real.log A) / 2
  let m : ℝ := (Real.log A + Real.log B) / 2
  have hL : 0 < L := div_pos (sub_pos.mpr (Real.log_lt_log hA hAB)) two_pos
  have hmL_sub : m - L = Real.log A := by dsimp [m, L]; ring
  have hmL_add : m + L = Real.log B := by dsimp [m, L]; ring
  obtain ⟨H, hH_diff, hH_van, ⟨x₀, hx₀⟩, ⟨C₀, _, hH_exp⟩, hH_strip⟩ :=
    exists_entire_expType_vanish_of_summable hL hΩ hsum
  let h : ℝ → ℂ := fun y ↦ H (-2 * π * Complex.I * (y : ℂ))
  have hh_cont : Continuous h := hH_diff.continuous.comp (by fun_prop)
  obtain ⟨C₁₀, hC₁₀, hH_im⟩ := hH_strip 0 le_rfl
  have hh_int : Integrable h volume := by
    refine (integrable_inv_one_add_sq.const_mul C₁₀).mono' hh_cont.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ ?_)
    have h1 := hH_im (-2 * π * Complex.I * (y : ℂ)) (by simp)
    rw [show (-2 * π * Complex.I * (y : ℂ)).im = -2 * π * y by simp] at h1
    have hden : 1 + y ^ 2 ≤ 1 + (-2 * π * y) ^ 2 := by
      have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
      nlinarith [sq_nonneg y, mul_nonneg (sub_nonneg.mpr h2pi) (sq_nonneg y)]
    calc ‖h y‖ ≤ C₁₀ / (1 + (-2 * π * y) ^ 2) := h1
      _ ≤ C₁₀ / (1 + y ^ 2) := div_le_div_of_nonneg_left hC₁₀ (by positivity) hden
      _ = C₁₀ * (1 + y ^ 2)⁻¹ := div_eq_mul_inv _ _
  let g : ℝ → ℂ := 𝓕⁻ h
  have hg_cont : Continuous g := hh_int.continuous_fourierInv
  have hg_supp : ∀ u : ℝ, L < |u| → g u = 0 := fun u hu ↦
    paleyWiener_support_le hH_diff hL hH_exp hH_strip hu
  have hg_ind : (Set.Icc (-L) L).indicator g = g := by
    ext u; by_cases hu : u ∈ Set.Icc (-L) L
    · simp [hu]
    · rw [Set.indicator_of_notMem hu]
      exact (hg_supp u (not_le.mp fun hle ↦ hu (abs_le.mp hle))).symm
  have hg_int : Integrable g volume := by
    rw [← hg_ind]; exact (integrable_indicator_iff measurableSet_Icc).mpr hg_cont.integrableOn_Icc
  have hfourier_g : 𝓕 g = h := by
    have hfh : 𝓕 h = fun u ↦ g (-u) := by
      ext u; rw [fourier_real_eq_integral_exp_smul, show g (-u) = (𝓕⁻ h) (-u) from rfl,
        Real.fourierInv_eq_fourier_neg, fourier_real_eq_integral_exp_smul]
      congr with y; simp only [smul_eq_mul]; congr 2; push_cast; ring
    exact hh_cont.fourier_fourierInv_eq hh_int (by rw [hfh]; exact hg_int.comp_neg)
  let w : C(Set.Icc A B, ℂ) :=
    ⟨fun x : Set.Icc A B ↦ g (Real.log x.val - m) * ((x.val : ℂ)⁻¹), by
      refine (hg_cont.comp ((Real.continuousOn_log.comp_continuous continuous_subtypeVal
        fun x ↦ (lt_of_lt_of_le hA x.property.1).ne').sub continuous_const)).mul ?_
      exact (Complex.continuous_ofReal.comp continuous_subtypeVal).inv₀
        fun x ↦ Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le hA x.property.1).ne'⟩
  let F : ℂ → ℂ := fun z ↦ ∫ u in Set.Icc (-L) L, Complex.exp (z * ((u + m : ℝ) : ℂ)) * g u
  let G : ℂ → ℂ := fun z ↦ Complex.exp (z * (m : ℂ)) * H z
  have hcov : ∀ z : ℂ, (∫ x in Set.Icc A B, ((x : ℂ) ^ z) * extendIccZero w x) = F z := by
    intro z; let φ : ℝ → ℝ := fun u ↦ Real.exp (u + m)
    have hφ_img : φ '' Set.Icc (-L) L = Set.Icc A B := by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨by rw [← Real.exp_log hA, ← hmL_sub]; exact Real.exp_le_exp.mpr (by linarith [hu.1]),
          by rw [← Real.exp_log (hA.trans hAB), ← hmL_add]
             exact Real.exp_le_exp.mpr (by linarith [hu.2])⟩
      · intro hx; have hx_pos : 0 < x := lt_of_lt_of_le hA hx.1
        exact ⟨Real.log x - m, ⟨by linarith [Real.log_le_log hA hx.1],
          by linarith [Real.log_le_log hx_pos hx.2]⟩, by simp [φ, Real.exp_log hx_pos]⟩
    have hφ_deriv :
        ∀ u ∈ Set.Icc (-L) L, HasDerivWithinAt φ (Real.exp (u + m)) (Set.Icc (-L) L) u :=
      fun u _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ x + m) 1 u := (hasDerivAt_id u).add_const m
        simpa only [Function.comp_def, mul_one] using
          ((Real.hasDerivAt_exp (u + m)).comp u h1).hasDerivWithinAt
    rw [← hφ_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      hφ_deriv (fun _ _ _ _ h ↦ add_right_cancel (Real.exp_injective h))]
    refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
    rw [abs_of_pos (Real.exp_pos _), extendIccZero_of_mem w (hφ_img ▸ ⟨u, hu, rfl⟩),
      Complex.real_smul]
    dsimp [w, φ]; rw [Real.log_exp, add_sub_cancel_right]
    have hne : ((Real.exp (u + m) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
    calc ((Real.exp (u + m) : ℝ) : ℂ) *
            (Complex.exp (((u + m : ℝ) : ℂ) * z) * (g u * ((Real.exp (u + m) : ℝ) : ℂ)⁻¹))
        = Complex.exp (((u + m : ℝ) : ℂ) * z) * g u *
            (((Real.exp (u + m) : ℝ) : ℂ) * ((Real.exp (u + m) : ℝ) : ℂ)⁻¹) := by ring
      _ = Complex.exp (z * ((u + m : ℝ) : ℂ)) * g u := by
          rw [mul_inv_cancel₀ hne, mul_one, mul_comm (((u + m : ℝ) : ℂ)) z]
  have hFG_im : ∀ y : ℝ, F (-2 * π * Complex.I * (y : ℂ)) = G (-2 * π * Complex.I * (y : ℂ)) := by
    intro y
    have hHy : H (-2 * π * Complex.I * (y : ℂ)) =
        ∫ u in Set.Icc (-L) L, Complex.exp (-2 * π * Complex.I * (u : ℂ) * (y : ℂ)) * g u := by
      have h1 : (𝓕 g) y = H (-2 * π * Complex.I * (y : ℂ)) := congrFun hfourier_g y
      rw [fourier_real_eq_integral_exp_smul] at h1
      rw [← h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
      · congr with u; simp only [smul_eq_mul]; congr 2; push_cast; ring
      · intro u hu; simp [hg_supp u (not_le.mp fun hle ↦ hu (abs_le.mp hle))]
    dsimp [F, G]; rw [hHy, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hFG : F = G := by
    have hdiff_FG : Differentiable ℂ (fun z ↦ F z - G z) :=
      (differentiable_int_exp_mul_Icc hg_cont).sub
        ((Complex.differentiable_exp.comp (differentiable_id.mul_const (m : ℂ))).mul hH_diff)
    have hanal : AnalyticOnNhd ℂ (fun z ↦ F z - G z) Set.univ := fun z _ ↦ hdiff_FG.analyticAt z
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F z - G z = 0 := by
      rw [Filter.frequently_iff_seq_forall]
      refine ⟨fun n : ℕ ↦ -2 * π * Complex.I * (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ), ?_, fun n ↦ ?_⟩
      · rw [tendsto_nhdsWithin_iff]; refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
        · have ht : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ)⁻¹ : ℝ)) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).const_mul
            (-2 * π * Complex.I)
        · simp [Real.pi_ne_zero, Nat.cast_add_one_ne_zero]
      · rw [sub_eq_zero]; exact hFG_im _
    exact funext fun z ↦ sub_eq_zero.mp
      (hanal.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 0) hfreq
        (mem_univ z))
  refine ⟨w, ?_, fun ω hω ↦ ?_⟩
  · intro hw0
    exact mul_ne_zero (Complex.exp_ne_zero _) hx₀
      ((congrFun hFG (x₀ : ℂ)).symm.trans (by rw [← hcov (x₀ : ℂ)]; simp [hw0, extendIccZero_def]))
  · rw [hcov (ω : ℂ), congrFun hFG (ω : ℂ)]; simp [G, hH_van ω hω]

/-- **Real-exponent Müntz–Szász completeness theorem (`C([A, B], ℂ)`)**:
if `0 < A < B` and `Ω ⊆ ℝ` is countable, then `span_ℂ {x ↦ x^ω : ω ∈ Ω}` is dense in
`C(Set.Icc A B, ℂ)` if and only if `∑_{ω ∈ Ω \ {0}} |ω|⁻¹ = ∞`. -/
theorem dense_span_rpow_Icc_iff_continuous {A B : ℝ} (hA : 0 < A) (hAB : A < B)
    {Ω : Set ℝ} (hΩ : Ω.Countable) :
    Submodule.topologicalClosure (Submodule.span ℂ
      (Set.range (rpowContinuousMap A B ∘ Subtype.val : Ω → C(Set.Icc A B, ℂ)))) = ⊤ ↔
    ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.val|⁻¹) := by
  refine ⟨fun hdense hsum ↦ ?_, dense_span_rpow_Icc_of_not_summable hA hAB.le hΩ⟩
  obtain ⟨w, hw_ne, hw_orth⟩ := exists_continuous_weight_orthogonal_rpow hA hAB hΩ hsum
  exact not_dense_span_continuous_of_exists_orthogonal hAB _ hw_ne (fun ω ↦ by
    rw [← hw_orth ω.val ω.property]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    rw [Function.comp_apply, extendIccZero_of_mem _ hx, rpowContinuousMap_apply hA]) hdense

/-- **Real-exponent Müntz–Szász completeness theorem (`L^p([A, B], ℂ)`)**:
if `0 < A < B`, `1 ≤ p < ∞`, and `Ω ⊆ ℝ` is countable, then `span_ℂ {x ↦ x^ω : ω ∈ Ω}` is dense
in `Lp ℂ p (volume.restrict (Set.Icc A B))` if and only if `∑_{ω ∈ Ω \ {0}} |ω|⁻¹ = ∞`. -/
theorem dense_span_rpow_Icc_iff_lp {A B : ℝ} (hA : 0 < A) (hAB : A < B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {Ω : Set ℝ} (hΩ : Ω.Countable) :
    Submodule.topologicalClosure (Submodule.span ℂ
      (Set.range (rpowLp A B p ∘ Subtype.val : Ω →
        Lp ℂ p (volume.restrict (Set.Icc A B))))) = ⊤ ↔
    ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.val|⁻¹) := by
  refine ⟨fun hdense hsum ↦ ?_, dense_span_rpow_Icc_lp_of_not_summable hA hAB.le hp hΩ⟩
  obtain ⟨w, hw_ne, hw_orth⟩ := exists_continuous_weight_orthogonal_rpow hA hAB hΩ hsum
  exact not_dense_span_lp_of_exists_orthogonal hAB _ hw_ne (fun ω ↦ by
    rw [← hw_orth ω.val ω.property]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [ae_imp_of_ae_restrict (rpowLp_coeFn_ae_eq hA p ω.val)] with x hx hmem
    rw [Function.comp_apply, hx hmem]) hdense

end MainTheorems

end MuntzSzasz

namespace Gabor

section Definitions

/-- The continuous Gaussian translate `t ↦ Complex.exp (-c * (t.val - ω) ^ 2)` on `Set.Icc a b`. -/
noncomputable def gaussianTranslateContinuousMap (a b c ω : ℝ) : C(Set.Icc a b, ℂ) :=
  ⟨fun t : Set.Icc a b ↦ Complex.exp (-(c : ℂ) * ((t.val : ℂ) - (ω : ℂ)) ^ 2), by fun_prop⟩

/-- Definitional equation for `Gabor.gaussianTranslateContinuousMap`. -/
theorem gaussianTranslateContinuousMap_def (a b c ω : ℝ) :
    gaussianTranslateContinuousMap a b c ω =
      ⟨fun t : Set.Icc a b ↦ Complex.exp (-(c : ℂ) * ((t.val : ℂ) - (ω : ℂ)) ^ 2), by fun_prop⟩ :=
  rfl

/-- Evaluation of `Gabor.gaussianTranslateContinuousMap a b c ω` at `t ∈ Set.Icc a b`. -/
@[simp, grind =]
theorem gaussianTranslateContinuousMap_apply (a b c ω : ℝ) (t : Set.Icc a b) :
    gaussianTranslateContinuousMap a b c ω t =
      Complex.exp (-(c : ℂ) * ((t.val : ℂ) - (ω : ℂ)) ^ 2) :=
  rfl

/-- The `L^p(Set.Icc a b)` element corresponding to `t ↦ Complex.exp (-c * (t - ω) ^ 2)`. -/
noncomputable def gaussianTranslateLp (a b : ℝ) (p : ℝ≥0∞) (c ω : ℝ) :
    Lp ℂ p (volume.restrict (Set.Icc a b)) :=
  (MuntzSzasz.memLp_extendIccZero p (gaussianTranslateContinuousMap a b c ω)).toLp
    (MuntzSzasz.extendIccZero (gaussianTranslateContinuousMap a b c ω))

/-- Definitional equation for `Gabor.gaussianTranslateLp`. -/
theorem gaussianTranslateLp_def (a b : ℝ) (p : ℝ≥0∞) (c ω : ℝ) :
    gaussianTranslateLp a b p c ω =
      (MuntzSzasz.memLp_extendIccZero p (gaussianTranslateContinuousMap a b c ω)).toLp
        (MuntzSzasz.extendIccZero (gaussianTranslateContinuousMap a b c ω)) :=
  rfl

/-- Almost-everywhere equality between `Gabor.gaussianTranslateLp` and
`t ↦ Complex.exp (-c * (t - ω) ^ 2)` on `Set.Icc a b`. -/
theorem gaussianTranslateLp_coeFn_ae_eq (a b : ℝ) (p : ℝ≥0∞) (c ω : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      (gaussianTranslateLp a b p c ω : ℝ → ℂ) t =
        Complex.exp (-(c : ℂ) * ((t : ℂ) - (ω : ℂ)) ^ 2) := by
  rw [gaussianTranslateLp_def]
  filter_upwards [(MuntzSzasz.memLp_extendIccZero p
      (gaussianTranslateContinuousMap a b c ω)).coeFn_toLp,
    ae_restrict_mem measurableSet_Icc] with t h1 ht
  rw [h1, MuntzSzasz.extendIccZero_of_mem _ ht, gaussianTranslateContinuousMap_apply]

end Definitions

section Helpers

private noncomputable def expIcc {a b : ℝ} (t : Set.Icc a b) : Set.Icc (Real.exp a) (Real.exp b) :=
  ⟨Real.exp t.val, ⟨Real.exp_le_exp.mpr t.property.1, Real.exp_le_exp.mpr t.property.2⟩⟩

private lemma summable_inv_abs_sub_imp {Ω : Set ℝ} {a b : ℝ}
    (hsum : Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ a} ↦ |ω.val - a|⁻¹)) :
    Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ b} ↦ |ω.val - b|⁻¹) := by
  let R : ℝ := 2 * (|a| + |b| + 1)
  have hR : 0 < R := by positivity
  have hba : |b - a| ≤ |a| + |b| := (abs_sub b a).trans (add_comm _ _).le
  have hfar : Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ b ∧ R ≤ |ω - b|} ↦ |ω.val - b|⁻¹) := by
    have hne_a : ∀ ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ b ∧ R ≤ |ω - b|}, ω.val ≠ a := fun ω h0 ↦ by
      have : |ω.val - b| = |b - a| := by rw [h0, abs_sub_comm]
      linarith [ω.property.2.2]
    let emb : {ω : ℝ // ω ∈ Ω ∧ ω ≠ b ∧ R ≤ |ω - b|} → {ω : ℝ // ω ∈ Ω ∧ ω ≠ a} :=
      fun ω ↦ ⟨ω.val, ω.property.1, hne_a ω⟩
    have hemb : Function.Injective emb := fun _ _ h ↦
      Subtype.ext (congrArg (fun x : {ω : ℝ // ω ∈ Ω ∧ ω ≠ a} ↦ x.val) h)
    refine ((hsum.comp_injective hemb).mul_left 2).of_nonneg_of_le (fun _ ↦ by positivity)
      fun ω ↦ ?_
    have htri : |ω.val - a| ≤ |ω.val - b| + |b - a| := by
      simpa [sub_add_sub_cancel] using abs_add_le (ω.val - b) (b - a)
    have hhalf : |ω.val - a| ≤ 2 * |ω.val - b| := by
      have := ω.property.2.2; dsimp [R] at this; linarith
    have hapos : 0 < |ω.val - a| := abs_pos.mpr (sub_ne_zero.mpr (hne_a ω))
    have hbpos : 0 < |ω.val - b| := abs_pos.mpr (sub_ne_zero.mpr ω.property.2.1)
    dsimp [Function.comp_def, emb]
    rw [← one_div |ω.val - b|, ← one_div |ω.val - a|, mul_one_div, div_le_div_iff₀ hbpos hapos]
    linarith
  have hnear : Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ b ∧ |ω - b| < R} ↦ |ω.val - b|⁻¹) := by
    let M : ℝ := R + |a| + |b| + 1
    have hM : 0 < M := by positivity
    have hev := hsum.tendsto_cofinite_zero.eventually_lt_const (inv_pos.mpr hM)
    rw [Filter.eventually_cofinite] at hev
    let F₀ : Finset {ω : ℝ // ω ∈ Ω ∧ ω ≠ a} := hev.toFinset
    have hsub : Set.range (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ b ∧ |ω - b| < R} ↦ ω.val) ⊆
        insert a ((F₀.image Subtype.val : Finset ℝ) : Set ℝ) := by
      rintro _ ⟨ω, rfl⟩
      by_cases ha : ω.val = a
      · exact Or.inl ha
      · refine Or.inr (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨⟨ω.val, ω.property.1, ha⟩, ?_, rfl⟩))
        refine hev.mem_toFinset.mpr fun hlt ↦ ?_
        have htri : |ω.val - a| ≤ |ω.val - b| + (|a| + |b|) := by
          simpa [sub_add_sub_cancel] using (abs_add_le (ω.val - b) (b - a)).trans (by linarith)
        have hltM : |ω.val - a| < M := by have := ω.property.2.2; dsimp [M]; linarith
        linarith [(inv_lt_inv₀ hM (abs_pos.mpr (sub_ne_zero.mpr ha))).mpr hltM]
    have hfin_img : (Set.range (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ b ∧ |ω - b| < R} ↦ ω.val)).Finite :=
      ((F₀.image Subtype.val).finite_toSet.insert a).subset hsub
    have : Finite {ω : ℝ // ω ∈ Ω ∧ ω ≠ b ∧ |ω - b| < R} :=
      @Finite.of_injective _ _ hfin_img.to_subtype
        (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ b ∧ |ω - b| < R} ↦
          (⟨ω.val, ⟨ω, rfl⟩⟩ : Set.range (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ b ∧ |ω - b| < R} ↦ ω.val)))
        (fun _ _ h ↦ Subtype.ext (congrArg (fun x : Set.range _ ↦ x.val) h))
    exact Summable.of_finite
  let e : {ω : ℝ // ω ∈ Ω ∧ ω ≠ b} ≃
      {ω : ℝ // ω ∈ Ω ∧ ω ≠ b ∧ R ≤ |ω - b|} ⊕ {ω : ℝ // ω ∈ Ω ∧ ω ≠ b ∧ |ω - b| < R} :=
    { toFun := fun ω ↦ if h : R ≤ |ω.val - b| then Sum.inl ⟨ω.val, ω.property.1, ω.property.2, h⟩
        else Sum.inr ⟨ω.val, ω.property.1, ω.property.2, not_le.mp h⟩
      invFun := fun s ↦ match s with
        | Sum.inl ω => ⟨ω.val, ω.property.1, ω.property.2.1⟩
        | Sum.inr ω => ⟨ω.val, ω.property.1, ω.property.2.1⟩
      left_inv := fun ω ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by rcases s with ω | ω <;> simp [ω.property.2.2, not_le.mpr] }
  have hsum_lr : Summable
      (fun s : {ω : ℝ // ω ∈ Ω ∧ ω ≠ b ∧ R ≤ |ω - b|} ⊕ {ω : ℝ // ω ∈ Ω ∧ ω ≠ b ∧ |ω - b| < R} ↦
        match s with | Sum.inl ω => |ω.val - b|⁻¹ | Sum.inr ω => |ω.val - b|⁻¹) :=
    Summable.sum _ hfar hnear
  refine ((Equiv.summable_iff e).mpr hsum_lr).congr fun ω ↦ ?_
  dsimp only [Function.comp_def, e, Equiv.coe_fn_mk]; split_ifs <;> rfl

private lemma summable_inv_abs_mul_iff {c : ℝ} (hc : 0 < c) (Ω : Set ℝ) :
    Summable (fun μ : {μ : ℝ // μ ∈ (fun ω : ℝ ↦ 2 * c * ω) '' Ω ∧ μ ≠ 0} ↦ |μ.val|⁻¹) ↔
    Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.val|⁻¹) := by
  have h2c : 0 < 2 * c := by positivity
  let e : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ≃
      {μ : ℝ // μ ∈ (fun ω : ℝ ↦ 2 * c * ω) '' Ω ∧ μ ≠ 0} :=
    { toFun := fun ω ↦ ⟨2 * c * ω.val, ⟨ω.val, ω.property.1, rfl⟩, mul_ne_zero h2c.ne' ω.property.2⟩
      invFun := fun μ ↦ ⟨(2 * c)⁻¹ * μ.val, by
        rcases μ.property.1 with ⟨ω, hω, hωμ⟩
        rw [← hωμ, inv_mul_cancel_left₀ h2c.ne']; exact hω,
        mul_ne_zero (inv_ne_zero h2c.ne') μ.property.2⟩
      left_inv := fun ω ↦ Subtype.ext (inv_mul_cancel_left₀ h2c.ne' ω.val)
      right_inv := fun μ ↦ Subtype.ext (mul_inv_cancel_left₀ h2c.ne' μ.val) }
  rw [← Equiv.summable_iff e]
  have heq : ((fun μ : {μ : ℝ // μ ∈ (fun ω : ℝ ↦ 2 * c * ω) '' Ω ∧ μ ≠ 0} ↦ |μ.val|⁻¹) ∘ e) =
      fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ (2 * c)⁻¹ * |ω.val|⁻¹ := by
    ext ω; dsimp [Function.comp_def, e]; rw [abs_mul, abs_of_pos h2c, mul_inv, mul_comm]
  rw [heq]
  exact ⟨fun h ↦ (h.mul_left (2 * c)).congr fun ω ↦ mul_inv_cancel_left₀ h2c.ne' _,
    fun h ↦ h.mul_left (2 * c)⁻¹⟩

private lemma exists_continuous_weight_orthogonal_gaussian {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    {Ω : Set ℝ} (hΩ : Ω.Countable)
    (hsum : Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.val|⁻¹)) :
    ∃ w : C(Set.Icc a b, ℂ), w ≠ 0 ∧
      ∀ ω ∈ Ω, (∫ t in Set.Icc a b,
        Complex.exp (-(c : ℂ) * ((t : ℂ) - (ω : ℂ)) ^ 2) * MuntzSzasz.extendIccZero w t) = 0 := by
  let A : ℝ := Real.exp a
  let B : ℝ := Real.exp b
  have hA : 0 < A := Real.exp_pos a
  have hAB : A < B := Real.exp_lt_exp.mpr hab
  obtain ⟨w, hw_ne, hw_orth⟩ := MuntzSzasz.exists_continuous_weight_orthogonal_rpow hA hAB
    (hΩ.image _) ((summable_inv_abs_mul_iff hc Ω).mpr hsum)
  let wG : C(Set.Icc a b, ℂ) :=
    ⟨fun t : Set.Icc a b ↦
      w (expIcc t) * ((Real.exp t.val : ℝ) : ℂ) * Complex.exp ((c : ℂ) * (t.val : ℂ) ^ 2), by
      refine ((w.continuous.comp (Continuous.subtype_mk (Real.continuous_exp.comp
        continuous_subtypeVal) _)).mul (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp continuous_subtypeVal))).mul (by fun_prop)⟩
  refine ⟨wG, ?_, fun ω hω ↦ ?_⟩
  · intro hwG0
    apply hw_ne; ext x
    have hx_pos : 0 < x.val := lt_of_lt_of_le hA x.property.1
    let t : Set.Icc a b := ⟨Real.log x.val,
      ⟨(Real.le_log_iff_exp_le hx_pos).mpr x.property.1,
        (Real.log_le_iff_le_exp hx_pos).mpr x.property.2⟩⟩
    have h0 : w (expIcc t) * ((Real.exp t.val : ℝ) : ℂ) *
        Complex.exp ((c : ℂ) * (t.val : ℂ) ^ 2) = 0 :=
      congrFun (congrArg DFunLike.coe hwG0) t
    rw [show expIcc t = x from Subtype.ext (Real.exp_log hx_pos)] at h0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (Complex.exp_ne_zero _))).resolve_right
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  · have himg : Real.exp '' Set.Icc a b = Set.Icc A B := by
      ext x; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨Real.exp_le_exp.mpr ht.1, Real.exp_le_exp.mpr ht.2⟩
      · intro hx; have hx_pos : 0 < x := lt_of_lt_of_le hA hx.1
        exact ⟨Real.log x, ⟨(Real.le_log_iff_exp_le hx_pos).mpr hx.1,
          (Real.log_le_iff_le_exp hx_pos).mpr hx.2⟩, Real.exp_log hx_pos⟩
    have hint_eq : (∫ t in Set.Icc a b,
        Complex.exp (-(c : ℂ) * ((t : ℂ) - (ω : ℂ)) ^ 2) * MuntzSzasz.extendIccZero wG t) =
        Complex.exp (-(c : ℂ) * (ω : ℂ) ^ 2) *
          ∫ x in Set.Icc A B, ((x : ℂ) ^ ((2 * c * ω : ℝ) : ℂ)) * MuntzSzasz.extendIccZero w x := by
      conv_rhs =>
        rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
          (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn,
          ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      have hmem : Real.exp t ∈ Set.Icc A B := ⟨Real.exp_le_exp.mpr ht.1, Real.exp_le_exp.mpr ht.2⟩
      rw [abs_of_pos (Real.exp_pos t), MuntzSzasz.extendIccZero_of_mem wG ht,
        MuntzSzasz.extendIccZero_of_mem w hmem, Complex.real_smul]
      dsimp [wG, expIcc]
      have hcpow : ((Real.exp t : ℝ) : ℂ) ^ ((2 * c * ω : ℝ) : ℂ) =
          Complex.exp (((2 * c * ω : ℝ) : ℂ) * (t : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
          ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, mul_comm]
      rw [hcpow]
      have hexp_alg : Complex.exp (-(c : ℂ) * ((t : ℂ) - (ω : ℂ)) ^ 2) *
          Complex.exp ((c : ℂ) * (t : ℂ) ^ 2) =
          Complex.exp (-(c : ℂ) * (ω : ℂ) ^ 2) *
            Complex.exp (((2 * c * ω : ℝ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      calc Complex.exp (-(c : ℂ) * ((t : ℂ) - (ω : ℂ)) ^ 2) *
              (w ⟨Real.exp t, hmem⟩ * ((Real.exp t : ℝ) : ℂ) * Complex.exp ((c : ℂ) * (t : ℂ) ^ 2))
          = ((Real.exp t : ℝ) : ℂ) * w ⟨Real.exp t, hmem⟩ *
              (Complex.exp (-(c : ℂ) * ((t : ℂ) - (ω : ℂ)) ^ 2) *
                Complex.exp ((c : ℂ) * (t : ℂ) ^ 2)) := by ring
        _ = Complex.exp (-(c : ℂ) * (ω : ℂ) ^ 2) *
              (((Real.exp t : ℝ) : ℂ) *
                (Complex.exp (((2 * c * ω : ℝ) : ℂ) * (t : ℂ)) * w ⟨Real.exp t, hmem⟩)) := by
            rw [hexp_alg]; ring
    rw [hint_eq, hw_orth (2 * c * ω) ⟨ω, hω, rfl⟩, mul_zero]

end Helpers

section MainTheorems

/-- Translation invariance of the Müntz divergence condition: for any `Ω : Set ℝ` and `t₀ : ℝ`,
`∑_{ω ∈ Ω \ {t₀}} |ω - t₀|⁻¹ = ∞` if and only if `∑_{ω ∈ Ω \ {0}} |ω|⁻¹ = ∞`. -/
theorem not_summable_inv_abs_sub (Ω : Set ℝ) (t₀ : ℝ) :
    (¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ t₀} ↦ |ω.val - t₀|⁻¹)) ↔
    (¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.val|⁻¹)) :=
  not_iff_not.mpr
    ⟨fun h ↦ by simpa only [sub_zero] using summable_inv_abs_sub_imp (a := t₀) (b := 0) h,
     fun h ↦ summable_inv_abs_sub_imp (a := 0) (b := t₀) (by simpa only [sub_zero] using h)⟩

/-- **Zalik's Gaussian-translate completeness theorem (`C([a, b], ℂ)`)**:
if `a < b`, `0 < c`, and `Ω ⊆ ℝ` is countable, then
`span_ℂ {t ↦ exp(-c(t - ω)^2) : ω ∈ Ω}` is dense in `C(Set.Icc a b, ℂ)` if and only if
`∑_{ω ∈ Ω \ {0}} |ω|⁻¹ = ∞`. -/
theorem dense_span_gaussian_translate_Icc_iff_continuous {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    {Ω : Set ℝ} (hΩ : Ω.Countable) :
    Submodule.topologicalClosure (Submodule.span ℂ
      (Set.range (gaussianTranslateContinuousMap a b c ∘ Subtype.val :
        Ω → C(Set.Icc a b, ℂ)))) = ⊤ ↔
    ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.val|⁻¹) := by
  constructor
  · intro hdense hsum
    obtain ⟨wG, hwG_ne, hwG_orth⟩ := exists_continuous_weight_orthogonal_gaussian hab hc hΩ hsum
    exact MuntzSzasz.not_dense_span_continuous_of_exists_orthogonal hab _ hwG_ne (fun ω ↦ by
      rw [← hwG_orth ω.val ω.property]
      refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      rw [Function.comp_apply, MuntzSzasz.extendIccZero_of_mem _ ht,
        gaussianTranslateContinuousMap_apply]) hdense
  · intro hdiv
    let A : ℝ := Real.exp a; let B : ℝ := Real.exp b
    have hA : 0 < A := Real.exp_pos a; have hAB : A < B := Real.exp_lt_exp.mpr hab
    let Ω' : Set ℝ := (fun ω : ℝ ↦ 2 * c * ω) '' Ω
    have hdiv' : ¬ Summable (fun μ : {μ : ℝ // μ ∈ Ω' ∧ μ ≠ 0} ↦ |μ.val|⁻¹) :=
      fun hsum' ↦ hdiv ((summable_inv_abs_mul_iff hc Ω).mp hsum')
    let Φ : C(Set.Icc A B, ℂ) →L[ℂ] C(Set.Icc a b, ℂ) :=
      LinearMap.mkContinuous
        { toFun := fun g ↦ ⟨fun t : Set.Icc a b ↦
            Complex.exp (-(c : ℂ) * (t.val : ℂ) ^ 2) * g (expIcc t),
            (by fun_prop : Continuous fun t : Set.Icc a b ↦
              Complex.exp (-(c : ℂ) * (t.val : ℂ) ^ 2)).mul
              (g.continuous.comp (Continuous.subtype_mk
                (Real.continuous_exp.comp continuous_subtypeVal) _))⟩
          map_add' := fun _ _ ↦ by ext t; simp [mul_add]
          map_smul' := fun _ _ ↦ by ext t; simp [smul_eq_mul, mul_left_comm] }
        (Real.exp (|c| * max (a ^ 2) (b ^ 2)))
        (fun g ↦ by
          rw [ContinuousMap.norm_le _ (by positivity)]; intro t
          change ‖Complex.exp (-(c : ℂ) * (t.val : ℂ) ^ 2) * g (expIcc t)‖ ≤ _
          rw [norm_mul, Complex.norm_exp]
          have hre : (-(c : ℂ) * (t.val : ℂ) ^ 2).re = -c * t.val ^ 2 := by
            rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
          have hsq : t.val ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
            rcases le_or_gt 0 t.val with ht0 | ht0
            · exact (pow_le_pow_left₀ ht0 t.property.2 2).trans (le_max_right _ _)
            · simpa using (pow_le_pow_left₀ (by linarith) (by linarith [t.property.1]) 2 :
                (-t.val) ^ 2 ≤ (-a) ^ 2).trans (le_max_left _ _)
          have hbd : (-(c : ℂ) * (t.val : ℂ) ^ 2).re ≤ |c| * max (a ^ 2) (b ^ 2) := by
            rw [hre]; nlinarith [neg_le_abs c, abs_nonneg c, sq_nonneg t.val]
          exact mul_le_mul (Real.exp_le_exp.mpr hbd) (g.norm_coe_le_norm _)
            (norm_nonneg _) (Real.exp_pos _).le)
    have hΦ_surj : Function.Surjective Φ := by
      intro f
      have hlog : Continuous fun x : Set.Icc A B ↦ Real.log x.val :=
        Real.continuousOn_log.comp_continuous continuous_subtypeVal
          fun x ↦ (lt_of_lt_of_le hA x.property.1).ne'
      refine ⟨⟨fun x : Set.Icc A B ↦
        Complex.exp ((c : ℂ) * ((Real.log x.val : ℝ) : ℂ) ^ 2) *
          f ⟨Real.log x.val,
            ⟨(Real.le_log_iff_exp_le (lt_of_lt_of_le hA x.property.1)).mpr x.property.1,
            (Real.log_le_iff_le_exp (lt_of_lt_of_le hA x.property.1)).mpr x.property.2⟩⟩, by
        exact (Complex.continuous_exp.comp (continuous_const.mul
          ((Complex.continuous_ofReal.comp hlog).pow 2))).mul
          (f.continuous.comp (Continuous.subtype_mk hlog _))⟩, ?_⟩
      ext t
      simp only [Φ, expIcc, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousMap.coe_mk, Real.log_exp]
      rw [← mul_assoc, ← Complex.exp_add, show -(c : ℂ) * (t.val : ℂ) ^ 2 +
        (c : ℂ) * (t.val : ℂ) ^ 2 = 0 by ring, Complex.exp_zero, one_mul]
    let S_rpow := Submodule.span ℂ
      (Set.range (MuntzSzasz.rpowContinuousMap A B ∘ Subtype.val : Ω' → C(Set.Icc A B, ℂ)))
    let S_gauss := Submodule.span ℂ
      (Set.range (gaussianTranslateContinuousMap a b c ∘ Subtype.val : Ω → C(Set.Icc a b, ℂ)))
    have hcont_dense : Dense (S_rpow : Set C(Set.Icc A B, ℂ)) := dense_iff_closure_eq.mpr
      (congrArg SetLike.coe (MuntzSzasz.dense_span_rpow_Icc_of_not_summable hA hAB.le
        (hΩ.image _) hdiv'))
    have himg_sub : Φ '' (S_rpow : Set C(Set.Icc A B, ℂ)) ⊆ (S_gauss : Set C(Set.Icc a b, ℂ)) := by
      rintro _ ⟨g, hg, rfl⟩
      have hmap : S_rpow.map Φ.toLinearMap ≤ S_gauss := by
        rw [Submodule.map_span_le]
        rintro _ ⟨⟨_, ⟨ω, hω, rfl⟩⟩, rfl⟩
        have hrel : Φ.toLinearMap (MuntzSzasz.rpowContinuousMap A B (2 * c * ω)) =
            Complex.exp ((c : ℂ) * (ω : ℂ) ^ 2) • gaussianTranslateContinuousMap a b c ω := by
          ext t
          change Complex.exp (-(c : ℂ) * (t.val : ℂ) ^ 2) *
            MuntzSzasz.rpowContinuousMap A B (2 * c * ω) (expIcc t) =
            Complex.exp ((c : ℂ) * (ω : ℂ) ^ 2) * gaussianTranslateContinuousMap a b c ω t
          rw [MuntzSzasz.rpowContinuousMap_apply hA, gaussianTranslateContinuousMap_apply]
          dsimp [expIcc]
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
            ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, mul_comm,
            ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        change Φ.toLinearMap (MuntzSzasz.rpowContinuousMap A B (2 * c * ω)) ∈ S_gauss
        rw [hrel]; exact S_gauss.smul_mem _ (Submodule.subset_span ⟨⟨ω, hω⟩, rfl⟩)
      exact hmap (Submodule.mem_map_of_mem hg)
    exact SetLike.coe_injective (dense_iff_closure_eq.mp
      ((hΦ_surj.denseRange.dense_image Φ.continuous hcont_dense).mono himg_sub))

/-- **Zalik's Gaussian-translate completeness theorem (`L^p([a, b], ℂ)`)**:
if `a < b`, `0 < c`, `1 ≤ p < ∞`, and `Ω ⊆ ℝ` is countable, then
`span_ℂ {t ↦ exp(-c(t - ω)^2) : ω ∈ Ω}` is dense in `Lp ℂ p (volume.restrict (Set.Icc a b))`
if and only if `∑_{ω ∈ Ω \ {0}} |ω|⁻¹ = ∞`. -/
theorem dense_span_gaussian_translate_Icc_iff_lp {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {Ω : Set ℝ} (hΩ : Ω.Countable) :
    Submodule.topologicalClosure (Submodule.span ℂ
      (Set.range (gaussianTranslateLp a b p c ∘ Subtype.val :
        Ω → Lp ℂ p (volume.restrict (Set.Icc a b))))) = ⊤ ↔
    ¬ Summable (fun ω : {ω : ℝ // ω ∈ Ω ∧ ω ≠ 0} ↦ |ω.val|⁻¹) := by
  constructor
  · intro hdense hsum
    obtain ⟨wG, hwG_ne, hwG_orth⟩ := exists_continuous_weight_orthogonal_gaussian hab hc hΩ hsum
    exact MuntzSzasz.not_dense_span_lp_of_exists_orthogonal hab _ hwG_ne (fun ω ↦ by
      rw [← hwG_orth ω.val ω.property]
      refine setIntegral_congr_ae measurableSet_Icc ?_
      filter_upwards [ae_imp_of_ae_restrict (gaussianTranslateLp_coeFn_ae_eq a b p c ω.val)] with
        t ht hmem
      rw [Function.comp_apply, ht hmem]) hdense
  · intro hdiv
    let S_cont := Submodule.span ℂ
      (Set.range (gaussianTranslateContinuousMap a b c ∘ Subtype.val : Ω → C(Set.Icc a b, ℂ)))
    let S_lp := Submodule.span ℂ
      (Set.range (gaussianTranslateLp a b p c ∘ Subtype.val :
        Ω → Lp ℂ p (volume.restrict (Set.Icc a b))))
    have hcont_dense : Dense (S_cont : Set C(Set.Icc a b, ℂ)) := dense_iff_closure_eq.mpr
      (congrArg SetLike.coe ((dense_span_gaussian_translate_Icc_iff_continuous hab hc hΩ).mpr hdiv))
    have himg_sub : (MuntzSzasz.toLpIcc a b p) '' (S_cont : Set C(Set.Icc a b, ℂ)) ⊆
        (S_lp : Set _) := by
      rintro _ ⟨f, hf, rfl⟩
      have hmap : S_cont.map (MuntzSzasz.toLpIcc a b p).toLinearMap ≤ S_lp := by
        rw [Submodule.map_span_le]; rintro _ ⟨ω, rfl⟩; exact Submodule.subset_span ⟨ω, rfl⟩
      exact hmap (Submodule.mem_map_of_mem hf)
    exact SetLike.coe_injective (dense_iff_closure_eq.mp
      (((MuntzSzasz.denseRange_toLpIcc a b p hp).dense_image
        (MuntzSzasz.toLpIcc a b p).continuous hcont_dense).mono himg_sub))

/-- **Positive completeness witness**: integer-centered Gaussian translates
`{t ↦ exp(-c(t - n)^2) : n ∈ ℕ}` have dense complex linear span in `C([a, b], ℂ)` for every
`a < b` and `c > 0` (by harmonic series divergence). -/
theorem dense_span_gaussian_translate_Icc_nat {a b c : ℝ} (hab : a < b) (hc : 0 < c) :
    Submodule.topologicalClosure (Submodule.span ℂ
      (Set.range (gaussianTranslateContinuousMap a b c ∘ Subtype.val :
        (Set.range (Nat.cast : ℕ → ℝ)) → C(Set.Icc a b, ℂ)))) = ⊤ := by
  rw [dense_span_gaussian_translate_Icc_iff_continuous hab hc (Set.countable_range _)]; intro hsum
  let emb : {n : ℕ // n ≠ 0} → {ω : ℝ // ω ∈ Set.range (Nat.cast : ℕ → ℝ) ∧ ω ≠ 0} :=
    fun n ↦ ⟨(n.val : ℝ), ⟨n.val, rfl⟩, Nat.cast_ne_zero.mpr n.property⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    Subtype.ext (Nat.cast_injective (congrArg Subtype.val h))
  have hsub : Summable (fun n : {n : ℕ // n ≠ 0} ↦ ((n.val : ℝ))⁻¹) := by
    refine (hsum.comp_injective hemb_inj).congr fun n ↦ ?_
    have hn0 : (0 : ℝ) ≤ (n.val : ℝ) := Nat.cast_nonneg n.val; simp [emb, abs_of_nonneg hn0]
  have hsub_ind : Summable ({n : ℕ | n ≠ 0}.indicator fun n : ℕ ↦ ((n : ℝ))⁻¹) :=
    (summable_subtype_iff_indicator (s := {n : ℕ | n ≠ 0})).mp hsub
  refine Real.not_summable_natCast_inv (hsub_ind.congr fun n ↦ ?_)
  by_cases hn : n = 0 <;> simp [Set.indicator, hn]

/-- **Negative completeness witness**: lacunary dyadic Gaussian translates
`{t ↦ exp(-c(t - 2^n)^2) : n ∈ ℕ}` fail to be dense in `C([a, b], ℂ)` for every `a < b` and
`c > 0` (by convergence of `∑ 2⁻ⁿ`). -/
theorem not_dense_span_gaussian_translate_Icc_two_pow {a b c : ℝ} (hab : a < b) (hc : 0 < c) :
    Submodule.topologicalClosure (Submodule.span ℂ
      (Set.range (gaussianTranslateContinuousMap a b c ∘ Subtype.val :
        (Set.range (fun n : ℕ ↦ (2 : ℝ) ^ n)) → C(Set.Icc a b, ℂ)))) ≠ ⊤ := by
  rw [ne_eq, dense_span_gaussian_translate_Icc_iff_continuous hab hc (Set.countable_range _),
    not_not]
  let f : ℕ → {ω : ℝ // ω ∈ Set.range (fun n : ℕ ↦ (2 : ℝ) ^ n) ∧ ω ≠ 0} :=
    fun n ↦ ⟨(2 : ℝ) ^ n, ⟨n, rfl⟩, pow_ne_zero n two_ne_zero⟩
  have hsurj : Function.Surjective f := by rintro ⟨_, ⟨n, rfl⟩, _⟩; exact ⟨n, rfl⟩
  have hinj : Function.Injective f := fun m n h ↦ by
    have h1 : ((2 ^ m : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by simpa [f] using congrArg Subtype.val h
    exact Nat.pow_right_injective le_rfl (Nat.cast_injective h1)
  rw [← Equiv.summable_iff (Equiv.ofBijective f ⟨hinj, hsurj⟩)]
  refine summable_geometric_two.congr fun n ↦ ?_
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  change (1 / 2 : ℝ) ^ n = |(f n).val|⁻¹; dsimp only [f]; rw [abs_of_pos hpos, one_div, inv_pow]

end MainTheorems

end Gabor
