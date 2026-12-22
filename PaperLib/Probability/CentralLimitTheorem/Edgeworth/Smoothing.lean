module

public import PaperLib.Probability.CentralLimitTheorem.Edgeworth.Basic
public import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Kernel
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF

import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Parseval
import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing

/-!
# Fejér–Sinc Fourier Smoothing Identity for the Edgeworth Correction

This module computes the exact Fourier transform of `ProbabilityTheory.edgeworthDensityFactor`,
lifts it via Fubini's theorem to the convolution with `ProbabilityTheory.fejerSincKernel`, and
derives the first-order Edgeworth Fourier smoothing inequality
`ProbabilityTheory.abs_cdf_sub_edgeworthApprox_le_smoothing`.

## Main declarations

* `ProbabilityTheory.integral_edgeworthDensityFactor_mul_cexp`: exact Fourier transform
  `∫ z, (edgeworthDensityFactor z : ℂ) * Complex.exp (Complex.I * t * z) =
    t ^ 2 * Complex.exp (-(t ^ 2 / 2))`.
* `ProbabilityTheory.ofReal_fejerSincKernel_eq_inv_two_pi_mul_setIntegral_Icc`: band-limited
  complex Fourier representation of `fejerSincKernel T y` on `[-T, T]`.
* `ProbabilityTheory.ofReal_integral_edgeworthDensityFactor_mul_fejerSincKernel`: Parseval–Fubini
  identity for `edgeworthDensityFactor * fejerSincKernel T`.
* `ProbabilityTheory.abs_cdf_sub_edgeworthApprox_le_smoothing`: first-order Edgeworth smoothing
  inequality over `0..T`.

## References

* Zoe Shapcott, *Approximating the distribution of the $L_q$-norm of a random point in a
  $d$-dimensional cube*, arXiv:2312.05932 (2023) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

private lemma gaussianPDFReal_zero_one_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  congr 2; ring

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  rw [funext gaussianPDFReal_zero_one_eq]; fun_prop

private lemma hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  simp_rw [funext gaussianPDFReal_zero_one_eq]
  have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x := by
    convert (((hasDerivAt_pow 2 x).div_const 2).neg) using 1; ring
  convert (hd.exp).const_mul (√(2 * Real.pi))⁻¹ using 1; ring

private lemma integrable_abs_mul_gaussianPDFReal :
    Integrable (fun x : ℝ ↦ |x| * gaussianPDFReal 0 1 x) := by
  have hbase : Integrable (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 4))) := by
    refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).congr ?_
    exact ae_of_all _ fun x ↦ congrArg Real.exp (by ring)
  have hdom : Integrable (fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * (8 * Real.exp (-(x ^ 2 / 4)))) :=
    (hbase.const_mul 8).const_mul _
  refine hdom.mono'
    (continuous_abs.mul continuous_gaussianPDFReal_zero_one).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs,
    abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x), gaussianPDFReal_zero_one_eq]
  have hexp : 1 + x ^ 2 / 4 ≤ Real.exp (x ^ 2 / 4) := by
    simpa [add_comm] using Real.add_one_le_exp (x ^ 2 / 4)
  have hx : |x| ≤ 8 * Real.exp (x ^ 2 / 4) := by
    nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  have hsplit : Real.exp (-(x ^ 2 / 2)) =
      Real.exp (-(x ^ 2 / 4)) * Real.exp (-(x ^ 2 / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |x| * ((√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
      = (√(2 * Real.pi))⁻¹ * (|x| * Real.exp (-(x ^ 2 / 4)) * Real.exp (-(x ^ 2 / 4))) := by
        rw [hsplit]; ring
    _ ≤ (√(2 * Real.pi))⁻¹ *
        (8 * Real.exp (x ^ 2 / 4) * Real.exp (-(x ^ 2 / 4)) * Real.exp (-(x ^ 2 / 4))) := by
        gcongr
    _ = (√(2 * Real.pi))⁻¹ * (8 * Real.exp (-(x ^ 2 / 4))) := by
        rw [mul_assoc 8, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Exact Fourier transform of `edgeworthDensityFactor`:
`∫ z, (edgeworthDensityFactor z : ℂ) * exp (I * t * z) = t ^ 2 * exp (-(t ^ 2 / 2))`. -/
public theorem integral_edgeworthDensityFactor_mul_cexp (t : ℝ) :
    ∫ z : ℝ, ((edgeworthDensityFactor z : ℝ) : ℂ) * Complex.exp (Complex.I * t * z) =
      (t : ℂ) ^ 2 * Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
  have hgauss : ∫ z : ℝ, ((gaussianPDFReal 0 1 z : ℝ) : ℂ) * Complex.exp (Complex.I * t * z) =
      Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
    have h1 : charFun (gaussianReal 0 1) t = Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
      rw [charFun_gaussianReal]; congr 1; simp
    rw [← h1, charFun_apply_real, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def,
      integral_withDensity_eq_integral_toReal_smul
        continuous_gaussianPDFReal_zero_one.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 z), Complex.real_smul]
    congr 2; ring
  let Φ : ℝ → ℂ := fun z ↦
    ((z : ℂ) + Complex.I * t) * ((gaussianPDFReal 0 1 z : ℝ) : ℂ) *
      Complex.exp (Complex.I * t * z)
  let Φ' : ℝ → ℂ := fun z ↦
    (((edgeworthDensityFactor z : ℝ) : ℂ) -
        (t : ℂ) ^ 2 * ((gaussianPDFReal 0 1 z : ℝ) : ℂ)) *
      Complex.exp (Complex.I * t * z)
  have hderiv : ∀ z : ℝ, HasDerivAt Φ (Φ' z) z := fun z ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + Complex.I * t) 1 z :=
      (Complex.ofRealCLM.hasDerivAt).add_const _
    have h2 : HasDerivAt (fun u : ℝ ↦ ((gaussianPDFReal 0 1 u : ℝ) : ℂ))
        (((-z * gaussianPDFReal 0 1 z : ℝ) : ℂ)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_gaussianPDFReal_zero_one z)
    have h3 : HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * t * u))
        (Complex.I * t * Complex.exp (Complex.I * t * z)) z := by
      have hl : HasDerivAt (fun u : ℝ ↦ Complex.I * t * (u : ℂ)) (Complex.I * t) z := by
        simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * t))
      convert hl.cexp using 1; ring
    refine ((h1.mul h2).mul h3).congr_deriv ?_
    simp only [Pi.mul_apply, Φ', edgeworthDensityFactor_def]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hexp1 : ∀ z : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) * (z : ℂ))‖ = 1 := fun z ↦ by
    rw [show Complex.I * (t : ℂ) * (z : ℂ) = ((t * z : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hΦ_cont : Continuous Φ :=
    ((Complex.continuous_ofReal.add continuous_const).mul
      (Complex.continuous_ofReal.comp continuous_gaussianPDFReal_zero_one)).mul (by fun_prop)
  have hΦ_int : Integrable Φ := by
    refine (integrable_abs_mul_gaussianPDFReal.add
      ((integrable_gaussianPDFReal 0 1).const_mul |t|)).mono'
      hΦ_cont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    simp only [Φ, Pi.add_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z), hexp1 z, mul_one]
    have hzt : ‖(z : ℂ) + Complex.I * (t : ℂ)‖ ≤ |z| + |t| := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    calc ‖(z : ℂ) + Complex.I * (t : ℂ)‖ * gaussianPDFReal 0 1 z
        ≤ (|z| + |t|) * gaussianPDFReal 0 1 z :=
          mul_le_mul_of_nonneg_right hzt (gaussianPDFReal_nonneg 0 1 z)
      _ = |z| * gaussianPDFReal 0 1 z + |t| * gaussianPDFReal 0 1 z := by ring
  have hedg_cexp_int : Integrable (fun z : ℝ ↦
      ((edgeworthDensityFactor z : ℝ) : ℂ) * Complex.exp (Complex.I * t * z)) := by
    have hc : Continuous (fun z : ℝ ↦
        ((edgeworthDensityFactor z : ℝ) : ℂ) * Complex.exp (Complex.I * t * z)) :=
      (Complex.continuous_ofReal.comp continuous_edgeworthDensityFactor).mul (by fun_prop)
    refine integrable_edgeworthDensityFactor.norm.mono' hc.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp1 z, mul_one]
  have hpdf_cexp_int : Integrable (fun z : ℝ ↦
      ((gaussianPDFReal 0 1 z : ℝ) : ℂ) * Complex.exp (Complex.I * t * z)) := by
    have hc : Continuous (fun z : ℝ ↦
        ((gaussianPDFReal 0 1 z : ℝ) : ℂ) * Complex.exp (Complex.I * t * z)) :=
      (Complex.continuous_ofReal.comp continuous_gaussianPDFReal_zero_one).mul (by fun_prop)
    refine (integrable_gaussianPDFReal 0 1).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z),
      hexp1 z, mul_one]
  have hΦ'_eq : Φ' = fun z : ℝ ↦
      ((edgeworthDensityFactor z : ℝ) : ℂ) * Complex.exp (Complex.I * t * z) -
        (t : ℂ) ^ 2 * (((gaussianPDFReal 0 1 z : ℝ) : ℂ) * Complex.exp (Complex.I * t * z)) := by
    ext z; simp only [Φ']; ring
  have hΦ'_int : Integrable Φ' := hΦ'_eq ▸ hedg_cexp_int.sub (hpdf_cexp_int.const_mul _)
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hΦ'_int hΦ_int
  rw [hΦ'_eq, integral_sub hedg_cexp_int (hpdf_cexp_int.const_mul _), integral_const_mul,
    hgauss] at h0
  exact sub_eq_zero.mp h0

/-- Complex band-limited Fourier integral representation of `fejerSincKernel T y` for `0 < T`. -/
public theorem ofReal_fejerSincKernel_eq_inv_two_pi_mul_setIntegral_Icc
    {T : ℝ} (hT : 0 < T) (y : ℝ) :
    (fejerSincKernel T y : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t in Set.Icc (-T) T, ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * t * y) := by
  let h : ℝ → ℂ := fun t ↦ ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * t * y)
  have hcont : Continuous h := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-T) 0) (hcont.intervalIntegrable 0 T)]
  have hneg : ∫ t in (-T)..(0 : ℝ), h t = ∫ t in (0 : ℝ)..T, h (-t) := by
    rw [show (∫ t in (-T)..(0 : ℝ), h t) = ∫ t in (-T)..(0 : ℝ), h (-(-t)) by
        refine intervalIntegral.integral_congr fun t _ ↦ by simp only [neg_neg],
      intervalIntegral.integral_comp_neg (fun t ↦ h (-t)), neg_zero, neg_neg]
  rw [hneg, ← intervalIntegral.integral_add
    ((show Continuous (fun t : ℝ ↦ h (-t)) by fun_prop).intervalIntegrable 0 T)
    (hcont.intervalIntegrable 0 T)]
  have hpair : Set.EqOn (fun t : ℝ ↦ h (-t) + h t)
      (fun t : ℝ ↦ ((2 * ((1 - t / T) * Real.cos (t * y)) : ℝ) : ℂ)) (Set.uIcc 0 T) := by
    intro t ht
    have ht_nn : 0 ≤ t := (Set.uIcc_of_le hT.le ▸ ht).1
    simp only [h, abs_neg, abs_of_nonneg ht_nn, Complex.ofReal_neg]
    rw [show -Complex.I * -(t : ℂ) * (y : ℂ) = ((t * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -Complex.I * (t : ℂ) * (y : ℂ) = -((t * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  rw [intervalIntegral.integral_congr hpair, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    fejerSincKernel_eq_inv_pi_mul_intervalIntegral_cos T y, Complex.ofReal_mul, Complex.ofReal_inv]
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  field_simp [h2ne, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  congr 2
  ext t
  rw [mul_comm t y]

/-- Parseval–Fubini Fourier identity for the convolution of `edgeworthDensityFactor` with
`fejerSincKernel T`. -/
public theorem ofReal_integral_edgeworthDensityFactor_mul_fejerSincKernel
    {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ((∫ y : ℝ, edgeworthDensityFactor (x - y) * fejerSincKernel T y : ℝ) : ℂ) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t in Set.Icc (-T) T,
          Complex.exp (-Complex.I * t * x) * ((t : ℂ) ^ 2 * Complex.exp (-((t : ℂ) ^ 2 / 2))) *
            (1 - (|t| / T : ℝ)) := by
  let μT : Measure ℝ := volume.restrict (Set.Icc (-T) T)
  have hμT_fin : IsFiniteMeasure μT := ⟨by simp [μT]⟩
  let F : ℝ → ℝ → ℂ := fun y t ↦
    ((edgeworthDensityFactor (x - y) : ℝ) : ℂ) * ((1 - |t| / T : ℝ) : ℂ) *
      Complex.exp (-Complex.I * t * y)
  have hF_meas : Measurable (Function.uncurry F) := by dsimp only [Function.uncurry, F]; fun_prop
  have hF_int : Integrable (Function.uncurry F) (volume.prod μT) := by
    refine ((integrable_edgeworthDensityFactor.comp_sub_left x).norm.comp_fst μT).mono'
      hF_meas.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Icc)] with p hp
    have htent : |1 - |p.2| / T| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hT).mpr (abs_le.mpr hp)))]
      exact sub_le_self 1 (div_nonneg (abs_nonneg p.2) hT.le)
    have hexp1 : ‖Complex.exp (-Complex.I * (p.2 : ℂ) * (p.1 : ℂ))‖ = 1 := by
      rw [show -Complex.I * (p.2 : ℂ) * (p.1 : ℂ) =
          ((-p.2 * p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    simp only [Function.uncurry, F, norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp1, mul_one]
    exact mul_le_of_le_one_right (abs_nonneg _) htent
  have hinner_t : ∀ y : ℝ,
      (2 * Real.pi : ℂ)⁻¹ * (∫ t : ℝ, F y t ∂μT) =
        ((edgeworthDensityFactor (x - y) * fejerSincKernel T y : ℝ) : ℂ) := fun y ↦ by
    rw [show (fun t : ℝ ↦ F y t) = fun t : ℝ ↦ ((edgeworthDensityFactor (x - y) : ℝ) : ℂ) *
          (((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * t * y)) by
            ext t; simp only [F]; ring,
      integral_const_mul,
      show (2 * Real.pi : ℂ)⁻¹ * (((edgeworthDensityFactor (x - y) : ℝ) : ℂ) *
        ∫ t : ℝ, ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * t * y) ∂μT) =
        ((edgeworthDensityFactor (x - y) : ℝ) : ℂ) * ((2 * Real.pi : ℂ)⁻¹ *
          ∫ t in Set.Icc (-T) T, ((1 - |t| / T : ℝ) : ℂ) * Complex.exp (-Complex.I * t * y)) by
        ring,
      ← ofReal_fejerSincKernel_eq_inv_two_pi_mul_setIntegral_Icc hT y, Complex.ofReal_mul]
  have hinner_y : ∀ t : ℝ, ∫ y : ℝ, F y t =
      Complex.exp (-Complex.I * t * x) * ((t : ℂ) ^ 2 * Complex.exp (-((t : ℂ) ^ 2 / 2))) *
        (1 - (|t| / T : ℝ)) := fun t ↦ by
    have hfactor : (fun z : ℝ ↦ F (x - z) t) = fun z : ℝ ↦
        (Complex.exp (-Complex.I * t * x) * ((1 - |t| / T : ℝ) : ℂ)) *
          (((edgeworthDensityFactor z : ℝ) : ℂ) * Complex.exp (Complex.I * t * z)) := by
      ext z; simp only [F, sub_sub_cancel]
      rw [show -Complex.I * (t : ℂ) * ((x - z : ℝ) : ℂ) =
          (-Complex.I * (t : ℂ) * (x : ℂ)) + (Complex.I * (t : ℂ) * (z : ℂ)) by push_cast; ring,
        Complex.exp_add]
      ring
    rw [← integral_sub_left_eq_self (fun y ↦ F y t) volume x, hfactor, integral_const_mul,
      integral_edgeworthDensityFactor_mul_cexp t]
    push_cast; ring
  rw [← integral_complex_ofReal]
  simp_rw [← hinner_t, integral_const_mul]
  rw [MeasureTheory.integral_integral_swap hF_int]
  simp_rw [hinner_y]; rfl

private lemma setIntegral_Icc_even_eq_two_mul_intervalIntegral {g : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hg_even : ∀ t : ℝ, g (-t) = g t) :
    ∫ t in Set.Icc (-T) T, g t = 2 * ∫ t in (0 : ℝ)..T, g t := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  by_cases hg_int : IntervalIntegrable g volume 0 T
  · have hg_fn : (fun t : ℝ ↦ g (-t)) = g := funext hg_even
    have hg_neg : IntervalIntegrable g volume (-T) 0 := by
      rw [IntervalIntegrable.iff_comp_neg, neg_zero, neg_neg, hg_fn]
      exact hg_int.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals hg_neg hg_int,
      show ∫ t in (-T)..(0 : ℝ), g t = ∫ t in (0 : ℝ)..T, g (-t) by
        rw [show (fun t : ℝ ↦ g t) = fun t : ℝ ↦ g (-(-t)) by ext t; simp,
          intervalIntegral.integral_comp_neg (fun t ↦ g (-t)), neg_zero, neg_neg],
      hg_fn, two_mul]
  · have hg_not : ¬ IntervalIntegrable g volume (-T) T := fun h ↦
      hg_int (h.mono_set (Set.uIcc_subset_uIcc (by simp [hT]) (by simp [hT])))
    rw [intervalIntegral.integral_undef hg_not, intervalIntegral.integral_undef hg_int, mul_zero]

/-- **First-order Edgeworth Fejér–Fourier smoothing inequality** over `0..T`. -/
public theorem abs_cdf_sub_edgeworthApprox_le_smoothing (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (κ₃ σ : ℝ) (n : ℕ) {T : ℝ} (hT : 0 < T)
    (hint : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ / t)
      (Set.Ioc 0 T))
    (x : ℝ) :
    |cdf μ x - edgeworthApprox κ₃ σ n x| ≤
      2 / Real.pi *
          (∫ t in (0 : ℝ)..T,
            ‖charFun μ t - Complex.exp (-((t : ℂ) ^ 2 / 2)) *
              (1 + (Complex.I * t) ^ 3 * ((κ₃ / (6 * σ ^ 3 * √(n : ℝ)) : ℝ) : ℂ))‖ / t) +
        24 * ((√(2 * Real.pi))⁻¹ + 2 * |κ₃ / (6 * σ ^ 3 * √(n : ℝ))|) / (Real.pi * T) := by
  let c : ℝ := κ₃ / (6 * σ ^ 3 * √(n : ℝ))
  let D : ℝ → ℂ := fun t ↦
    charFun μ t - Complex.exp (-((t : ℂ) ^ 2 / 2)) * (1 + (Complex.I * t) ^ 3 * (c : ℂ))
  have hcexp : ∀ t : ℝ, charFun (gaussianReal 0 1) t = Complex.exp (-((t : ℂ) ^ 2 / 2)) :=
    fun t ↦ by rw [charFun_gaussianReal]; congr 1; simp
  have hint_Icc : IntegrableOn (fun t : ℝ ↦ ‖charFun μ t - charFun (gaussianReal 0 1) t‖ / |t|)
      (Set.Icc (-T) T) := by
    rw [integrableOn_Icc_charFun_sub_div_abs_iff_Ioc μ (gaussianReal 0 1) hT.le]
    simpa only [hcexp] using hint
  have hD_even : ∀ t : ℝ, ‖D (-t)‖ / |-t| = ‖D t‖ / |t| := fun t ↦ by
    have hconj : D (-t) = starRingEnd ℂ (D t) := by
      simp only [D, map_sub, map_mul, map_add, map_one, map_pow, Complex.ofReal_neg,
        charFun_neg, Complex.conj_I, Complex.conj_ofReal]
      have hc1 : Complex.exp (-((-(t : ℂ)) ^ 2 / 2)) = (Real.exp (-(t ^ 2 / 2)) : ℂ) := by
        rw [neg_sq, Complex.ofReal_exp]; push_cast; rfl
      have hc2 : Complex.exp (-((t : ℂ) ^ 2 / 2)) = (Real.exp (-(t ^ 2 / 2)) : ℂ) := by
        rw [Complex.ofReal_exp]; push_cast; rfl
      rw [hc1, hc2, Complex.conj_ofReal]; ring
    rw [hconj, RCLike.norm_conj, abs_neg]
  have hconv : ∀ w : ℝ,
      |∫ y : ℝ, (cdf μ (w - y) - edgeworthApprox κ₃ σ n (w - y)) * fejerSincKernel T y| ≤
        Real.pi⁻¹ * ∫ t in (0 : ℝ)..T, ‖D t‖ / t := by
    intro w
    have hint1 : Integrable (fun y : ℝ ↦
        (cdf μ (w - y) - cdf (gaussianReal 0 1) (w - y)) * fejerSincKernel T y) := by
      simp_rw [sub_mul]
      exact (integrable_cdf_sub_mul_fejerSincKernel μ T w).sub
        (integrable_cdf_sub_mul_fejerSincKernel (gaussianReal 0 1) T w)
    have hint2 : Integrable (fun y : ℝ ↦
        (c * edgeworthDensityFactor (w - y)) * fejerSincKernel T y) := by
      rw [show (fun y : ℝ ↦ (c * edgeworthDensityFactor (w - y)) * fejerSincKernel T y) =
          fun y : ℝ ↦ c * (edgeworthDensityFactor (w - y) * fejerSincKernel T y) by ext y; ring]
      refine ((integrable_fejerSincKernel T).norm.mono'
        (((continuous_edgeworthDensityFactor.comp (continuous_const.sub continuous_id)).mul
          (continuous_fejerSincKernel T)).aestronglyMeasurable)
        (ae_of_all _ fun y ↦ ?_)).const_mul c
      dsimp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply, id_eq]
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_edgeworthDensityFactor_le (w - y))
    have hsplit_int : ∫ y : ℝ, (cdf μ (w - y) - edgeworthApprox κ₃ σ n (w - y)) *
        fejerSincKernel T y =
        (∫ y : ℝ, (cdf μ (w - y) - cdf (gaussianReal 0 1) (w - y)) * fejerSincKernel T y) -
          c * ∫ y : ℝ, edgeworthDensityFactor (w - y) * fejerSincKernel T y := by
      rw [show (fun y : ℝ ↦ (cdf μ (w - y) - edgeworthApprox κ₃ σ n (w - y)) *
              fejerSincKernel T y) =
          fun y : ℝ ↦ (cdf μ (w - y) - cdf (gaussianReal 0 1) (w - y)) * fejerSincKernel T y -
            (c * edgeworthDensityFactor (w - y)) * fejerSincKernel T y by
              ext y; simp only [edgeworthApprox_def, c]; ring,
        integral_sub hint1 hint2, ← integral_const_mul]
      congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ by ring)
    have hid_c : ((∫ y : ℝ, (cdf μ (w - y) - edgeworthApprox κ₃ σ n (w - y)) *
          fejerSincKernel T y : ℝ) : ℂ) =
        (2 * Real.pi : ℂ)⁻¹ * ∫ t in Set.Icc (-T) T,
          Complex.exp (-Complex.I * t * w) * (D t / (-Complex.I * t)) * (1 - (|t| / T : ℝ)) := by
      have hring : ∀ A B : ℂ,
          (2 * Real.pi : ℂ)⁻¹ * A - (c : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * B) =
            (2 * Real.pi : ℂ)⁻¹ * (A - (c : ℂ) * B) := fun _ _ ↦ by ring
      rw [hsplit_int, Complex.ofReal_sub, Complex.ofReal_mul,
        ofReal_integral_cdf_sub_cdf_mul_fejerSincKernel μ (gaussianReal 0 1) hT hint_Icc w,
        ofReal_integral_edgeworthDensityFactor_mul_fejerSincKernel hT w, hring]
      congr 1
      rw [← integral_const_mul]
      have hI1 := integrableOn_Icc_cexp_mul_charFun_sub_div hT hint_Icc w
      have hI2 : IntegrableOn (fun t : ℝ ↦ (c : ℂ) * (Complex.exp (-Complex.I * t * w) *
            ((t : ℂ) ^ 2 * Complex.exp (-((t : ℂ) ^ 2 / 2))) * (1 - (|t| / T : ℝ))))
          (Set.Icc (-T) T) := (by fun_prop : Continuous _).continuousOn.integrableOn_Icc
      rw [← integral_sub hI1 hI2]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      rw [hcexp t]
      by_cases ht0 : t = 0
      · subst ht0; simp [D]
      · have ht_ne : (-Complex.I * (t : ℂ)) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ht0)
        have hI3 : (Complex.I * (t : ℂ)) ^ 3 / (-Complex.I * (t : ℂ)) = (t : ℂ) ^ 2 := by
          rw [mul_pow, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
          field_simp [ht_ne]
        simp only [D]; rw [← hI3]; field_simp [ht_ne]; ring
    have hD_int_Icc : IntegrableOn (fun t : ℝ ↦ ‖D t‖ / |t|) (Set.Icc (-T) T) := by
      have hterm : IntegrableOn (fun t : ℝ ↦ |c| * |t| ^ 2 * Real.exp (-(t ^ 2 / 2)))
          (Set.Icc (-T) T) := (by fun_prop : Continuous _).continuousOn.integrableOn_Icc
      refine (hint_Icc.add hterm).mono'
        ((((measurable_charFun.sub (by fun_prop)).norm).div
          continuous_abs.measurable).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (abs_nonneg t))]
      have htri : ‖D t‖ ≤ ‖charFun μ t - charFun (gaussianReal 0 1) t‖ +
          |c| * |t| ^ 3 * Real.exp (-(t ^ 2 / 2)) := by
        rw [show D t = (charFun μ t - charFun (gaussianReal 0 1) t) -
            Complex.exp (-((t : ℂ) ^ 2 / 2)) * ((Complex.I * t) ^ 3 * (c : ℂ)) by
              rw [hcexp t]; dsimp only [D]; ring]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [show -((t : ℂ) ^ 2 / 2) = ((-(t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
        exact le_of_eq (by ring)
      by_cases ht0 : t = 0
      · subst ht0; simp [D]
      · rw [div_le_iff₀ (abs_pos.mpr ht0), add_mul, div_mul_cancel₀ _ (abs_pos.mpr ht0).ne']
        exact htri.trans (add_le_add le_rfl (le_of_eq (by ring)))
    have hnorm := congrArg Norm.norm hid_c
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.two_pi_pos] at hnorm
    rw [hnorm]
    have hbd1 : ‖∫ t in Set.Icc (-T) T, Complex.exp (-Complex.I * t * w) *
          (D t / (-Complex.I * t)) * (1 - (|t| / T : ℝ))‖ ≤
        ∫ t in Set.Icc (-T) T, ‖D t‖ / |t| := by
      have hsub_le : ∀ s ∈ Set.Icc (-T) T,
          ‖Complex.exp (-Complex.I * (s : ℂ) * (w : ℂ)) * (D s / (-Complex.I * s)) *
            (1 - (|s| / T : ℝ))‖ ≤ ‖D s‖ / |s| := fun s hs ↦ by
        have hexp1 : ‖Complex.exp (-Complex.I * (s : ℂ) * (w : ℂ))‖ = 1 := by
          rw [show -Complex.I * (s : ℂ) * (w : ℂ) =
              ((-s * w : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have htent : ‖(1 : ℂ) - ((|s| / T : ℝ) : ℂ)‖ ≤ 1 := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ((div_le_one hT).mpr (abs_le.mpr hs)))]
          exact sub_le_self 1 (div_nonneg (abs_nonneg s) hT.le)
        rw [norm_mul, norm_mul, hexp1, one_mul, norm_div, neg_mul, norm_neg,
          norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (div_nonneg (norm_nonneg _) (abs_nonneg _)) htent
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ?_ hD_int_Icc
        measurableSet_Icc hsub_le)
      exact hD_int_Icc.mono' (by fun_prop : Measurable _).aestronglyMeasurable (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_norm]; exact hsub_le s hs)
    calc (2 * Real.pi)⁻¹ * ‖∫ t in Set.Icc (-T) T, _‖
        ≤ (2 * Real.pi)⁻¹ * ∫ t in Set.Icc (-T) T, ‖D t‖ / |t| :=
          mul_le_mul_of_nonneg_left hbd1 (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = (2 * Real.pi)⁻¹ * (2 * ∫ t in (0 : ℝ)..T, ‖D t‖ / |t|) := by
          rw [setIntegral_Icc_even_eq_two_mul_intervalIntegral hT.le hD_even]
      _ = Real.pi⁻¹ * ∫ t in (0 : ℝ)..T, ‖D t‖ / t := by
          rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
            setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [abs_of_pos ht.1]]
          ring
  have hB_nn : 0 ≤ Real.pi⁻¹ * ∫ t in (0 : ℝ)..T, ‖D t‖ / t :=
    mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
      (intervalIntegral.integral_nonneg hT.le fun t ht ↦ div_nonneg (norm_nonneg _) ht.1)
  have hes := abs_sub_le_of_fejerSincKernel_conv_le (monotone_cdf μ)
    (abs_cdf_sub_edgeworthApprox_le μ κ₃ σ n) (by positivity)
    (abs_edgeworthApprox_sub_le κ₃ σ n) hT hB_nn hconv x
  exact hes.trans_eq (by dsimp only [c, D]; ring)

end ProbabilityTheory
