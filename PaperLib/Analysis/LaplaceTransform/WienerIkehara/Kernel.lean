module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Bandlimited Schwartz Weight and Complex Laplace–Gamma Identity

This module constructs the non-negative 1D bandlimited Schwartz weight
$w_1 \in \mathcal{S}(\mathbb{R})$ with frequency support contained in $[-1, 1]$ and proves the
holomorphic continuation of Euler's Laplace–Gamma integral to the open right half-planes
$\mathrm{Re}\,s > 0$ and $\mathrm{Re}\,w > 0$.

## Main declarations

- `LaplaceTransform.bandlimitedWeight1D`: non-negative 1D bandlimited Schwartz weight $w_1$
  associated with unit frequency cutoff $[-1, 1]$.
- `LaplaceTransform.bandlimitedWeight1D_nonneg`,
  `LaplaceTransform.continuous_bandlimitedWeight1D`,
  `LaplaceTransform.integrable_bandlimitedWeight1D`,
  `LaplaceTransform.integral_bandlimitedWeight1D_pos`,
  `LaplaceTransform.fourierIntegral_bandlimitedWeight1D_eq_zero`,
  `LaplaceTransform.bandlimitedWeight1D_decay`: positivity, integrability, strict mass positivity,
  spectral support inside $[-1, 1]$, and arbitrary polynomial decay of $w_1$.
- `LaplaceTransform.bandlimitedPower1D`, `LaplaceTransform.integrable_bandlimitedPower1D`:
  polynomially weighted bandlimited weight $v \mapsto w_1(v)(1 + |v|)^s$ and its integrability.
- `LaplaceTransform.integral_cpow_mul_exp_neg_mul_Ioi_complex`: complex Laplace–Gamma identity
  $\int_0^\infty x^{s - 1} \mathrm{e}^{-w x}\,\mathrm{d}x = w^{-s} \Gamma(s)$ for
  $\mathrm{Re}\,s > 0$ and $\mathrm{Re}\,w > 0$.

## References

* Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori, *Self-exciting negative
  binomial distribution process and critical properties of intensity distribution*,
  arXiv:2301.06726 (2023) (source licensed under CC BY 4.0).
-/

public section

section BandlimitedWeightAndComplexGamma

open Complex Filter FourierTransform MeasureTheory Set
open scoped ComplexOrder ContDiff Convolution SchwartzMap Topology

namespace LaplaceTransform

private noncomputable def bump1D : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by positivity, by norm_num⟩

private noncomputable def bump1DSchwartz : 𝓢(ℝ, ℂ) :=
  (bump1D.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump1D.contDiff)

private noncomputable def autoBumpSchwartz : 𝓢(ℝ, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) bump1DSchwartz bump1DSchwartz

private noncomputable def schwartzBandlimited1D : 𝓢(ℝ, ℂ) :=
  𝓕⁻ autoBumpSchwartz

private lemma bump1DSchwartz_apply (v : ℝ) : bump1DSchwartz v = (bump1D v : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ v

private lemma fourierInv_bump1DSchwartz_eq_re (v : ℝ) :
    𝓕⁻ bump1DSchwartz v = ((𝓕⁻ bump1DSchwartz v).re : ℂ) := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  exact TauCeti.fourier_eq_re_of_map_neg_eq_conj (bump1DSchwartz : ℝ → ℂ)
    (fun x ↦ by simp [bump1DSchwartz_apply, bump1D.neg]) (-v)

private lemma schwartzBandlimited1D_eq_sq (v : ℝ) :
    schwartzBandlimited1D v = (((𝓕⁻ bump1DSchwartz v).re ^ 2 : ℝ) : ℂ) := by
  dsimp only [schwartzBandlimited1D, autoBumpSchwartz]
  rw [SchwartzMap.fourierInv_convolution_apply, ContinuousLinearMap.mul_apply']
  conv_lhs => rw [fourierInv_bump1DSchwartz_eq_re v]
  rw [← Complex.ofReal_mul, ← sq]

/-- Non-negative 1D bandlimited Schwartz weight $w_1 \in \mathcal{S}(\mathbb{R})$ associated with
unit frequency cutoff $[-1, 1]$, defined as the real part of the inverse Fourier transform of the
smooth autocorrelation of an even bump supported in $(-1 / 2, 1 / 2)$. -/
noncomputable def bandlimitedWeight1D (v : ℝ) : ℝ :=
  (schwartzBandlimited1D v).re

private lemma ofReal_bandlimitedWeight1D (v : ℝ) :
    (bandlimitedWeight1D v : ℂ) = schwartzBandlimited1D v := by
  change ((schwartzBandlimited1D v).re : ℂ) = schwartzBandlimited1D v
  rw [schwartzBandlimited1D_eq_sq, Complex.ofReal_re]

/-- The 1D bandlimited Schwartz weight $w_1$ is non-negative everywhere on $\mathbb{R}$. -/
theorem bandlimitedWeight1D_nonneg (v : ℝ) : 0 ≤ bandlimitedWeight1D v := by
  change 0 ≤ (schwartzBandlimited1D v).re
  rw [schwartzBandlimited1D_eq_sq, Complex.ofReal_re]
  exact sq_nonneg _

/-- The 1D bandlimited Schwartz weight $w_1$ is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_bandlimitedWeight1D : Continuous bandlimitedWeight1D :=
  Complex.continuous_re.comp schwartzBandlimited1D.continuous

/-- The 1D bandlimited Schwartz weight $w_1$ is Bochner integrable on $\mathbb{R}$. -/
theorem integrable_bandlimitedWeight1D : Integrable bandlimitedWeight1D :=
  Complex.reCLM.integrable_comp schwartzBandlimited1D.integrable

private lemma autoBumpSchwartz_eq_zero_of_one_le_abs {u : ℝ} (hu : 1 ≤ |u|) :
    autoBumpSchwartz u = 0 := by
  rw [autoBumpSchwartz, SchwartzMap.convolution_apply, MeasureTheory.convolution_def]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only [ContinuousLinearMap.mul_apply']
  simp_rw [bump1DSchwartz_apply]
  by_cases ht : |t| < 1 / 2
  · have htu : 1 / 2 ≤ |u - t| := by
      have htri := abs_sub_abs_le_abs_sub u t
      linarith
    have h0 : bump1D (u - t) = 0 := by
      apply Function.notMem_support.mp
      rw [bump1D.support_eq, Real.ball_eq_Ioo, zero_sub, zero_add, mem_Ioo, ← abs_lt]
      exact not_lt.mpr htu
    simp [h0]
  · have h0 : bump1D t = 0 := by
      apply Function.notMem_support.mp
      rw [bump1D.support_eq, Real.ball_eq_Ioo, zero_sub, zero_add, mem_Ioo, ← abs_lt]
      exact ht
    simp [h0]

private lemma autoBumpSchwartz_zero_re_pos : 0 < (autoBumpSchwartz 0).re := by
  rw [autoBumpSchwartz, SchwartzMap.convolution_apply, MeasureTheory.convolution_def]
  have hcongr : (fun t : ℝ ↦ ContinuousLinearMap.mul ℂ ℂ (bump1DSchwartz t)
      (bump1DSchwartz (0 - t))) = fun t : ℝ ↦ (((bump1D t) ^ 2 : ℝ) : ℂ) := by
    ext t
    simp [bump1DSchwartz_apply, bump1D.neg, sq]
  rw [hcongr]
  have hreal : (∫ t : ℝ, (((bump1D t) ^ 2 : ℝ) : ℂ)) =
      ((∫ t : ℝ, (bump1D t) ^ 2 : ℝ) : ℂ) := integral_ofReal
  rw [hreal, Complex.ofReal_re]
  refine (integral_pos_iff_support_of_nonneg (fun t ↦ sq_nonneg _) ?_).mpr ?_
  · exact (bump1D.continuous.pow 2).integrable_of_hasCompactSupport
      (bump1D.hasCompactSupport.comp_left (sq_eq_zero_iff.mpr rfl))
  · have hsub : Metric.ball (0 : ℝ) (1 / 2) ⊆ Function.support (fun t ↦ (bump1D t) ^ 2) := by
      intro t ht
      rw [Function.mem_support]
      refine pow_ne_zero 2 ?_
      rw [← Function.mem_support, bump1D.support_eq]
      exact ht
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume 0 (by norm_num)) (measure_mono hsub)

private lemma fourier_schwartzBandlimited1D_eq (u : ℝ) :
    (∫ v : ℝ, (bandlimitedWeight1D v : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * u * v)) = autoBumpSchwartz u := by
  have hinv : 𝓕 schwartzBandlimited1D = autoBumpSchwartz :=
    FourierInvPair.fourier_fourierInv_eq autoBumpSchwartz
  have hval : 𝓕 (schwartzBandlimited1D : ℝ → ℂ) u = autoBumpSchwartz u := by
    rw [← SchwartzMap.fourier_coe, hinv]
  rw [← hval, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  rw [ofReal_bandlimitedWeight1D, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-- The 1D bandlimited Schwartz weight $w_1$ has strictly positive total integral over
$\mathbb{R}$. -/
theorem integral_bandlimitedWeight1D_pos : 0 < ∫ t : ℝ, bandlimitedWeight1D t := by
  have h0 := fourier_schwartzBandlimited1D_eq 0
  have hleft : (∫ v : ℝ, (bandlimitedWeight1D v : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (0 : ℝ) * v)) =
      ((∫ t : ℝ, bandlimitedWeight1D t : ℝ) : ℂ) := by
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    exact integral_ofReal
  rw [hleft] at h0
  have hre := congr_arg Complex.re h0
  rw [Complex.ofReal_re] at hre
  exact hre.symm ▸ autoBumpSchwartz_zero_re_pos

/-- The Fourier integral of $w_1$ vanishes for all frequencies $u \in \mathbb{R}$ with
$|u| \ge 1$. -/
theorem fourierIntegral_bandlimitedWeight1D_eq_zero {u : ℝ} (hu : 1 ≤ |u|) :
    (∫ v : ℝ, (bandlimitedWeight1D v : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * u * v)) = 0 := by
  rw [fourier_schwartzBandlimited1D_eq, autoBumpSchwartz_eq_zero_of_one_le_abs hu]

/-- Rapid polynomial decay of $w_1$: for every real exponent $E \in \mathbb{R}$, there exists
$C > 0$ such that $w_1(v) \le C (1 + |v|)^{-E}$ for all $v \in \mathbb{R}$. -/
theorem bandlimitedWeight1D_decay (E : ℝ) :
    ∃ C > 0, ∀ v : ℝ, bandlimitedWeight1D v ≤ C * (1 + |v|) ^ (-E) := by
  let k : ℕ := ⌈max E 0⌉₊
  let S : ℝ := (Finset.Iic (k, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2)
    schwartzBandlimited1D
  have hS_nn : 0 ≤ S := by
    have h00 : (0, 0) ∈ Finset.Iic (k, 0) :=
      Finset.mem_Iic.mpr ⟨Nat.zero_le k, le_rfl⟩
    exact (apply_nonneg (SchwartzMap.seminorm ℝ 0 0) schwartzBandlimited1D).trans
      (Finset.le_sup (f := fun m : ℕ × ℕ ↦ SchwartzMap.seminorm ℝ m.1 m.2) h00
        schwartzBandlimited1D)
  refine ⟨2 ^ k * S + 1, by positivity, fun v ↦ ?_⟩
  have hdec := schwartzBandlimited1D.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0))
    le_rfl le_rfl v
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hdec
  have hre_le : bandlimitedWeight1D v ≤ ‖schwartzBandlimited1D v‖ :=
    Complex.re_le_norm (schwartzBandlimited1D v)
  have hpos : 0 < 1 + |v| := by positivity
  have h1 : 1 ≤ 1 + |v| := by linarith [abs_nonneg v]
  have hk_ge : E ≤ (k : ℝ) := (le_max_left E 0).trans (Nat.le_ceil _)
  have hrpow_le : (1 + |v|) ^ (-(k : ℝ)) ≤ (1 + |v|) ^ (-E) :=
    Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg hk_ge)
  have hbd1 : bandlimitedWeight1D v ≤ (2 ^ k * S + 1) * (1 + |v|) ^ (-(k : ℝ)) := by
    rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos k)]
    calc
      bandlimitedWeight1D v * (1 + |v|) ^ k
        ≤ ‖schwartzBandlimited1D v‖ * (1 + |v|) ^ k :=
          mul_le_mul_of_nonneg_right hre_le (pow_nonneg hpos.le k)
      _ = (1 + |v|) ^ k * ‖schwartzBandlimited1D v‖ := mul_comm _ _
      _ ≤ 2 ^ k * S := hdec
      _ ≤ 2 ^ k * S + 1 := by linarith
  exact hbd1.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))

/-- Polynomially weighted bandlimited weight $v \mapsto w_1(v)(1 + |v|)^s$. -/
@[expose] noncomputable def bandlimitedPower1D (s v : ℝ) : ℝ :=
  bandlimitedWeight1D v * (1 + |v|) ^ s

/-- Unfolding lemma for `LaplaceTransform.bandlimitedPower1D`. -/
lemma bandlimitedPower1D_def (s : ℝ) :
    bandlimitedPower1D s = fun v : ℝ ↦ bandlimitedWeight1D v * (1 + |v|) ^ s :=
  rfl

/-- Pointwise evaluation of `LaplaceTransform.bandlimitedPower1D`. -/
@[simp, grind =]
lemma bandlimitedPower1D_apply (s v : ℝ) :
    bandlimitedPower1D s v = bandlimitedWeight1D v * (1 + |v|) ^ s :=
  rfl

/-- For every real exponent $s \in \mathbb{R}$, the polynomially weighted function
`bandlimitedPower1D s` is Bochner integrable on $\mathbb{R}$. -/
theorem integrable_bandlimitedPower1D (s : ℝ) : Integrable (bandlimitedPower1D s) := by
  obtain ⟨C, hC_pos, hC⟩ := bandlimitedWeight1D_decay (s + 2)
  have hdom : Integrable (fun v : ℝ ↦ C * (1 + ‖v‖) ^ (-2 : ℝ)) :=
    (integrable_one_add_norm (E := ℝ) (r := 2) (by simp)).const_mul C
  refine hdom.mono' ?_ (Eventually.of_forall fun v ↦ ?_)
  · refine (continuous_bandlimitedWeight1D.mul ?_).aestronglyMeasurable
    exact (continuous_const.add continuous_abs).rpow_const fun x ↦
      Or.inl (ne_of_gt (by linarith [abs_nonneg x] : 0 < 1 + |x|))
  · have hpos : 0 < 1 + |v| := by positivity
    rw [bandlimitedPower1D_apply, Real.norm_of_nonneg
      (mul_nonneg (bandlimitedWeight1D_nonneg v) (Real.rpow_pos_of_pos hpos s).le),
      Real.norm_eq_abs]
    calc
      bandlimitedWeight1D v * (1 + |v|) ^ s
        ≤ (C * (1 + |v|) ^ (-(s + 2))) * (1 + |v|) ^ s :=
          mul_le_mul_of_nonneg_right (hC v) (Real.rpow_pos_of_pos hpos s).le
      _ = C * ((1 + |v|) ^ (-(s + 2)) * (1 + |v|) ^ s) := by ring
      _ = C * (1 + |v|) ^ (-2 : ℝ) := by
          congr 1; rw [← Real.rpow_add hpos]; congr 1; ring

/-- **Complex Laplace–Gamma Identity**: for all $s, w \in \mathbb{C}$ with $\mathrm{Re}\,s > 0$ and
$\mathrm{Re}\,w > 0$,
$\int_0^\infty x^{s - 1} \mathrm{e}^{-w x}\,\mathrm{d}x = w^{-s} \Gamma(s)$. -/
theorem integral_cpow_mul_exp_neg_mul_Ioi_complex {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (s - 1) * Complex.exp (-w * (x : ℂ))) =
      w ^ (-s) * Complex.Gamma s := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let K : ℂ → ℝ → ℂ := fun z x ↦ (x : ℂ) ^ (s - 1) * Complex.exp (-z * (x : ℂ))
  let F : ℂ → ℂ := fun z ↦ ∫ x : ℝ, K z x ∂μ
  let G : ℂ → ℂ := fun z ↦ z ^ (-s) * Complex.Gamma s
  have hU_open : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmeas_cpow : ∀ z : ℂ, AEStronglyMeasurable (K z) μ := by
    intro z
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x (hx : 0 < x) ↦
      Or.inl (by simpa using hx)).mul (by fun_prop)
  have hF_diff : DifferentiableOn ℂ F {z : ℂ | 0 < z.re} := by
    intro w₀ hw₀
    have hw₀_pos : 0 < w₀.re := hw₀
    let S : Set ℂ := {z : ℂ | w₀.re / 2 < z.re}
    have hS_open : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
    have hS_nhds : S ∈ 𝓝 w₀ := hS_open.mem_nhds (half_lt_self hw₀_pos)
    let bound : ℝ → ℝ := fun x ↦ x ^ ((s.re + 1) - 1) * Real.exp (-(w₀.re / 2 * x))
    have hbound_int : Integrable bound μ :=
      TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith) (half_pos hw₀_pos)
    have hint₀ : Integrable (K w₀) μ := by
      refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs hw₀_pos).mono' (hmeas_cpow w₀) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      dsimp only [K]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re,
        Complex.norm_exp]
      have hre : (-w₀ * (x : ℂ)).re = -(w₀.re * x) := by simp
      rw [hre]
    let F' : ℂ → ℝ → ℂ := fun z x ↦ -(x : ℂ) ^ s * Complex.exp (-z * (x : ℂ))
    have hmeas' : AEStronglyMeasurable (F' w₀) μ := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x (hx : 0 < x) ↦
        Or.inl (by simpa using hx)).neg.mul (by fun_prop)
    have hderiv_le : ∀ᵐ x ∂μ, ∀ z ∈ S, ‖F' z x‖ ≤ bound x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) z
        (hz : w₀.re / 2 < z.re)
      dsimp only [F', bound]
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp,
        add_sub_cancel_right]
      have hre : (-z * (x : ℂ)).re = -(z.re * x) := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (Real.rpow_pos_of_pos hx s.re).le
    have hderiv : ∀ᵐ x ∂μ, ∀ z ∈ S, HasDerivAt (fun z : ℂ ↦ K z x) (F' z x) z := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) z _
      have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      have hlin : HasDerivAt (fun y : ℂ ↦ -y * (x : ℂ)) (-(x : ℂ)) z :=
        (((hasDerivAt_id z).neg).mul_const (x : ℂ)).congr_deriv (by ring)
      refine (hlin.cexp.const_mul ((x : ℂ) ^ (s - 1))).congr_deriv ?_
      dsimp only [F']
      have hpow : (x : ℂ) ^ (s - 1) * (x : ℂ) = (x : ℂ) ^ s := by
        nth_rw 2 [← Complex.cpow_one (x : ℂ)]
        rw [← Complex.cpow_add _ _ hx_ne, sub_add_cancel]
      linear_combination -Complex.exp (-z * (x : ℂ)) * hpow
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := K) (F' := F') hS_nhds
      (Eventually.of_forall hmeas_cpow) hint₀ hmeas' hderiv_le hbound_int
      hderiv).2.differentiableAt.differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re} := fun z hz ↦
    ((differentiableAt_id.cpow_const (Or.inl hz)).mul_const
      (Complex.Gamma s)).differentiableWithinAt
  have hF_anal : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re} := hF_diff.analyticOnNhd hU_open
  have hG_anal : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := hG_diff.analyticOnNhd hU_open
  have hpre : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h1_mem : (1 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hreal : ∀ r : ℝ, 0 < r → F r = G r := by
    intro r hr
    dsimp only [F, G, K, μ]
    have hint := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr
    have hcongr : (∫ x : ℝ in Ioi 0, (x : ℂ) ^ (s - 1) * Complex.exp (-(r : ℂ) * (x : ℂ))) =
        ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) * Complex.exp (-((r : ℂ) * (t : ℂ))) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [neg_mul]
    rw [hcongr, hint, one_div]
    congr 1
    rw [Complex.cpow_neg, Complex.inv_cpow_eq_ite]
    have harg : (r : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hr.le]
      exact Real.pi_ne_zero.symm
    simp [harg]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z := by
    have htend : Tendsto (fun n : ℕ ↦ (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop
        (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp h1
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, ← Complex.ofReal_one,
          Complex.ofReal_inj]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    exact htend.frequently (Frequently.of_forall fun n ↦ hreal _ (by positivity))
  exact hF_anal.eqOn_of_preconnected_of_frequently_eq hG_anal hpre h1_mem hfreq hw

end LaplaceTransform

end BandlimitedWeightAndComplexGamma
