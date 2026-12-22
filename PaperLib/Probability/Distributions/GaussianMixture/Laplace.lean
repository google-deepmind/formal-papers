/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.GaussianMixture.Basic
public import TauCeti.Probability.Distributions.Laplace.Basic
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Andrews–Mallows Gaussian Scale Mixture Representation of the Laplace Distribution

This module establishes the Andrews–Mallows (1974) normal-exponential variance-mixture identity
for centered univariate Laplace distributions: if $W \sim \mathrm{Exp}(\delta^2 / 2)$ with rate
$\lambda = \delta^2 / 2 > 0$ and $Z \sim \mathcal{N}(0, 1)$ is independent of $W$, then
$X = \sqrt{W}\,Z$ follows the centered Laplace law $\mathrm{Laplace}(0, \delta^{-1})$ with density
$x \mapsto \frac{\delta}{2} e^{-\delta |x|}$.

## Main results

- `ProbabilityTheory.laplace_eq_integral_gaussian_exp`: the pointwise normal–exponential scale
  mixture integral identity
  $\frac{\delta}{2} e^{-\delta |x|} = \int_0^\infty (2\pi w)^{-1/2} e^{-x^2/(2w)} \cdot
  \frac{\delta^2}{2} e^{-(\delta^2/2)w}\,\mathrm{d}w$ for all $\delta > 0$ and $x \in \mathbb{R}$.
- `ProbabilityTheory.laplacePDFReal_eq_integral_gaussianPDFReal`: density identity expressing
  `TauCeti.Probability.laplacePDFReal 0 δ⁻¹ x` as the integral of `gaussianPDFReal 0 (toNNReal w) x`
  against `ProbabilityTheory.exponentialPDFReal (δ ^ 2 / 2) w`.
- `ProbabilityTheory.laplaceMeasure_eq_gaussianScaleMixture`: exact kernel representation of
  `TauCeti.Probability.laplaceMeasure 0 b` (`b > 0`) as `gaussianScaleMixture` with mixing scale
  law `(expMeasure (1 / (2 * b ^ 2))).map Real.sqrt`.
- `ProbabilityTheory.isGaussianMixture_laplaceMeasure`: every centered Laplace distribution
  `TauCeti.Probability.laplaceMeasure 0 b` with `b > 0` satisfies `IsGaussianMixture`.
- `ProbabilityTheory.not_isGaussian_laplaceMeasure`: no centered Laplace distribution with `b > 0`
  is a Gaussian distribution.
- `ProbabilityTheory.exists_laplaceMeasure_isGaussianMixture`: concrete non-vacuity witness
  (`b = 1`).

## References

- D. F. Andrews and C. L. Mallows, *Scale mixtures of normal distributions*, J. Roy. Statist. Soc.
  Ser. B 36 (1974), 99–102.
* Rafael Flock, Yiqiu Dong, Felipe Uribe, Olivier Zahm, *Continuous Gaussian mixture solution
  for linear Bayesian inversion with application to Laplace priors*, arXiv:2408.16594 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### 1. Pointwise normal–exponential scale mixture integral -/

section DensityIdentity

/-- Auxiliary inverse-Gaussian normalization integral on `(0, ∞)`:
`∫ v in Ioi 0, exp (-(v - y / v)^2 / 2) = √(2π) / 2` for every `y > 0`. -/
private lemma integral_Ioi_exp_neg_sub_inv_sq {y : ℝ} (hy : 0 < y) :
    ∫ v in Ioi (0 : ℝ), Real.exp (-(v - y / v) ^ 2 / 2) = Real.sqrt (2 * Real.pi) / 2 := by
  let f : ℝ → ℝ := fun v ↦ Real.exp (-(v - y / v) ^ 2 / 2)
  have hf_meas : Measurable f := by
    refine Real.measurable_exp.comp (Measurable.div_const (Measurable.neg ?_) 2)
    exact (measurable_id.sub (measurable_const.div measurable_id)).pow_const 2
  -- First, apply the substitution `s = v - y / v`, which maps `(0, ∞)` bijectively onto `ℝ`.
  let φ : ℝ → ℝ := fun v ↦ v - y / v
  let φ' : ℝ → ℝ := fun v ↦ 1 + y / v ^ 2
  have hφ_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' v) (Ioi 0) v := by
    intro v hv
    have hv0 : v ≠ 0 := ne_of_gt hv
    have hdiv : HasDerivAt (fun u : ℝ ↦ y / u) (-y / v ^ 2) v := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hv0).const_mul y
    have hsub : HasDerivAt φ (1 + y / v ^ 2) v := by
      convert (hasDerivAt_id v).sub hdiv using 1
      · ext u; simp [φ, sub_eq_add_neg]
      · ring
    exact hsub.hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi 0) := by
    intro u hu v hv huv
    have hu0 : 0 < u := hu
    have hv0 : 0 < v := hv
    have h1 : (u - v) * (1 + y / (u * v)) = 0 := by
      have : u - y / u = v - y / v := huv
      field_simp [hu0.ne', hv0.ne'] at this ⊢
      linarith
    rcases mul_eq_zero.mp h1 with hsub | hpos
    · linarith
    · exfalso
      have : 0 < 1 + y / (u * v) := by positivity
      linarith
  have hφ_img : φ '' Ioi 0 = univ := by
    ext s
    simp only [mem_image, mem_Ioi, mem_univ, iff_true]
    have hdisc : 0 < s ^ 2 + 4 * y := by positivity
    let v : ℝ := (s + Real.sqrt (s ^ 2 + 4 * y)) / 2
    have hv_pos : 0 < v := by
      have hs_lt : |s| < Real.sqrt (s ^ 2 + 4 * y) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
      have : -s ≤ |s| := neg_le_abs s
      dsimp only [v]
      linarith
    refine ⟨v, hv_pos, ?_⟩
    have hsq : Real.sqrt (s ^ 2 + 4 * y) ^ 2 = s ^ 2 + 4 * y := Real.sq_sqrt hdisc.le
    have hden : s + Real.sqrt (s ^ 2 + 4 * y) ≠ 0 := by
      have h2v : 0 < 2 * v := by linarith
      dsimp only [v] at h2v
      linarith
    dsimp only [φ, v]
    field_simp [hv_pos.ne', hden]
    nlinarith
  have hgauss : (∫ s : ℝ, Real.exp (-s ^ 2 / 2)) = Real.sqrt (2 * Real.pi) := by
    have h0 := integral_gaussian (1 / 2 : ℝ)
    have h1 : (fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * s ^ 2)) =
        fun s : ℝ ↦ Real.exp (-s ^ 2 / 2) := by
      ext s; congr 1; ring
    rw [h1] at h0
    have h2 : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rwa [h2] at h0
  have hsum_int :
      (∫ v in Ioi (0 : ℝ), (1 + y / v ^ 2) * f v) = Real.sqrt (2 * Real.pi) := by
    have himg := integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hφ_deriv hφ_inj (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2))
    rw [hφ_img, setIntegral_univ, hgauss] at himg
    rw [himg]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := hv
    have hφ'_pos : 0 < φ' v := by dsimp only [φ']; positivity
    rw [abs_of_pos hφ'_pos, smul_eq_mul]
  -- Second, show `∫ v in Ioi 0, (y / v^2) * f v = ∫ v in Ioi 0, f v` via `v ↦ y / v`.
  let ψ : ℝ → ℝ := fun v ↦ y / v
  let ψ' : ℝ → ℝ := fun v ↦ -y / v ^ 2
  have hψ_deriv : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt ψ (ψ' v) (Ioi 0) v := by
    intro v hv
    have hdiv : HasDerivAt ψ (ψ' v) v := by
      simpa [ψ, ψ', div_eq_mul_inv] using (hasDerivAt_inv (ne_of_gt hv)).const_mul y
    exact hdiv.hasDerivWithinAt
  have hψ_inj : InjOn ψ (Ioi 0) := by
    intro u hu v hv huv
    dsimp only [ψ] at huv
    field_simp [ne_of_gt hu, ne_of_gt hv] at huv
    exact huv.symm
  have hψ_img : ψ '' Ioi 0 = Ioi 0 := by
    ext t
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨v, hv, rfl⟩; positivity
    · intro ht
      refine ⟨y / t, by positivity, ?_⟩
      dsimp only [ψ]; field_simp [ht.ne']
  have hinv_eq : (∫ v in Ioi (0 : ℝ), (y / v ^ 2) * f v) = ∫ v in Ioi (0 : ℝ), f v := by
    have himg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hψ_deriv hψ_inj f
    rw [hψ_img] at himg
    rw [himg]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := hv
    have habs : |ψ' v| = y / v ^ 2 := by
      have hneg : ψ' v ≤ 0 := by
        dsimp only [ψ']; rw [neg_div]; exact neg_nonpos.mpr (by positivity)
      rw [abs_of_nonpos hneg]
      dsimp only [ψ']; ring
    rw [habs, smul_eq_mul]
    congr 1
    dsimp only [f, ψ]
    congr 1
    have hsub : y / v - y / (y / v) = -(v - y / v) := by
      field_simp [hv0.ne', hy.ne']; ring
    rw [hsub, neg_sq]
  -- Combine the two pieces via integrability of `(1 + y / v^2) * f v`.
  have hint_sum : IntegrableOn (fun v : ℝ ↦ (1 + y / v ^ 2) * f v) (Ioi 0) := by
    have himg_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) (φ '' Ioi 0) := by
      rw [hφ_img, integrableOn_univ]
      have h0 := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      refine h0.congr (ae_of_all _ fun s ↦ ?_)
      dsimp only; congr 1; ring
    have hpre := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hφ_deriv
      hφ_inj (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2))).mp himg_int
    refine hpre.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
    have hv0 : 0 < v := hv
    have hφ'_pos : 0 < φ' v := by dsimp only [φ']; positivity
    simp only [abs_of_pos hφ'_pos, smul_eq_mul, φ', φ, f]
  have hint_f : IntegrableOn f (Ioi 0) := by
    refine hint_sum.mono' hf_meas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_
    have hv0 : 0 < v := hv
    have hf_nn : 0 ≤ f v := Real.exp_nonneg _
    rw [Real.norm_of_nonneg hf_nn]
    nlinarith [show 0 ≤ y / v ^ 2 by positivity]
  have hint_yf : IntegrableOn (fun v : ℝ ↦ (y / v ^ 2) * f v) (Ioi 0) := by
    have hsub : (fun v : ℝ ↦ (y / v ^ 2) * f v) =
        fun v : ℝ ↦ (1 + y / v ^ 2) * f v - f v := by
      ext v; ring
    rw [hsub]
    exact hint_sum.sub hint_f
  have hadd :
      (∫ v in Ioi (0 : ℝ), (1 + y / v ^ 2) * f v) =
        (∫ v in Ioi (0 : ℝ), f v) + ∫ v in Ioi (0 : ℝ), (y / v ^ 2) * f v := by
    have hsplit : (fun v : ℝ ↦ (1 + y / v ^ 2) * f v) =
        fun v : ℝ ↦ f v + (y / v ^ 2) * f v := by
      ext v; ring
    rw [hsplit, integral_add hint_f hint_yf]
  rw [hadd, hinv_eq] at hsum_int
  linarith

/-- Nonzero-`x` case of the Andrews–Mallows normal–exponential integral identity. -/
private lemma integral_Ioi_gaussian_exp_of_ne_zero {δ x : ℝ} (hδ : 0 < δ) (hx : x ≠ 0) :
    ∫ w in Ioi (0 : ℝ),
      (1 / Real.sqrt (2 * Real.pi * w)) * Real.exp (-x ^ 2 / (2 * w)) *
        (δ ^ 2 / 2 * Real.exp (-(δ ^ 2 / 2) * w)) =
      δ / 2 * Real.exp (-δ * |x|) := by
  -- Step 1: Substitute `w = u^2` (`u > 0`).
  let sqMap : ℝ → ℝ := fun u ↦ u ^ 2
  have hsq_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt sqMap (2 * u) (Ioi 0) u :=
    fun u _ ↦ by simpa [sqMap] using (hasDerivAt_pow 2 u).hasDerivWithinAt
  have hsq_inj : InjOn sqMap (Ioi 0) := by
    intro u hu v hv huv
    dsimp only [sqMap] at huv
    nlinarith [show (0 : ℝ) < u from hu, show (0 : ℝ) < v from hv]
  have hsq_img : sqMap '' Ioi 0 = Ioi 0 := by
    ext w
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; dsimp only [sqMap]; positivity
    · intro hw
      refine ⟨Real.sqrt w, Real.sqrt_pos.mpr hw, ?_⟩
      dsimp only [sqMap]; exact Real.sq_sqrt hw.le
  let G : ℝ → ℝ := fun w ↦
    (1 / Real.sqrt (2 * Real.pi * w)) * Real.exp (-x ^ 2 / (2 * w)) *
      (δ ^ 2 / 2 * Real.exp (-(δ ^ 2 / 2) * w))
  have hstep1 : (∫ w in Ioi (0 : ℝ), G w) =
      ∫ u in Ioi (0 : ℝ),
        (δ ^ 2 / Real.sqrt (2 * Real.pi)) *
          Real.exp (-(δ ^ 2 / 2) * u ^ 2 - x ^ 2 / (2 * u ^ 2)) := by
    have himg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hsq_deriv hsq_inj G
    rw [hsq_img] at himg
    rw [himg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := hu
    rw [abs_of_pos (by positivity : 0 < 2 * u), smul_eq_mul]
    dsimp only [G, sqMap]
    have hsqrt : Real.sqrt (2 * Real.pi * u ^ 2) = Real.sqrt (2 * Real.pi) * u := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hu0.le]
    rw [hsqrt]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    calc 2 * u * (1 / (Real.sqrt (2 * Real.pi) * u) * Real.exp (-x ^ 2 / (2 * u ^ 2)) *
          (δ ^ 2 / 2 * Real.exp (-(δ ^ 2 / 2) * u ^ 2)))
        = (δ ^ 2 / Real.sqrt (2 * Real.pi)) *
            (Real.exp (-x ^ 2 / (2 * u ^ 2)) * Real.exp (-(δ ^ 2 / 2) * u ^ 2)) := by
          field_simp [hu0.ne', hpi]
      _ = (δ ^ 2 / Real.sqrt (2 * Real.pi)) *
            Real.exp (-(δ ^ 2 / 2) * u ^ 2 - x ^ 2 / (2 * u ^ 2)) := by
          rw [← Real.exp_add]
          congr 2; ring
  -- Step 2: Rescale `v = δ * u` (`u = v / δ`).
  let mulMap : ℝ → ℝ := fun u ↦ δ * u
  have hmul_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt mulMap δ (Ioi 0) u :=
    fun u _ ↦ by simpa [mulMap] using ((hasDerivAt_id u).const_mul δ).hasDerivWithinAt
  have hmul_inj : InjOn mulMap (Ioi 0) := by
    intro u _ v _ huv
    dsimp only [mulMap] at huv
    exact mul_left_cancel₀ hδ.ne' huv
  have hmul_img : mulMap '' Ioi 0 = Ioi 0 := by
    ext v
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; dsimp only [mulMap]; positivity
    · intro hv
      refine ⟨v / δ, by positivity, ?_⟩
      dsimp only [mulMap]; field_simp [hδ.ne']
  let y : ℝ := δ * |x|
  have hy : 0 < y := mul_pos hδ (abs_pos.mpr hx)
  have hstep2 :
      (∫ u in Ioi (0 : ℝ),
        (δ ^ 2 / Real.sqrt (2 * Real.pi)) *
          Real.exp (-(δ ^ 2 / 2) * u ^ 2 - x ^ 2 / (2 * u ^ 2))) =
      (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-δ * |x|) *
        ∫ v in Ioi (0 : ℝ), Real.exp (-(v - y / v) ^ 2 / 2) := by
    let H : ℝ → ℝ := fun v ↦
      (δ / Real.sqrt (2 * Real.pi)) * Real.exp (-δ * |x|) * Real.exp (-(v - y / v) ^ 2 / 2)
    have himg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hmul_deriv hmul_inj H
    rw [hmul_img, integral_const_mul] at himg
    rw [himg]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := hu
    rw [abs_of_pos hδ, smul_eq_mul]
    dsimp only [H, mulMap, y]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have hexp : -(δ ^ 2 / 2) * u ^ 2 - x ^ 2 / (2 * u ^ 2) =
        -δ * |x| + -(δ * u - δ * |x| / (δ * u)) ^ 2 / 2 := by
      have hxsq : |x| ^ 2 = x ^ 2 := sq_abs x
      field_simp [hδ.ne', hu0.ne']
      linarith [hxsq]
    calc (δ ^ 2 / Real.sqrt (2 * Real.pi)) *
          Real.exp (-(δ ^ 2 / 2) * u ^ 2 - x ^ 2 / (2 * u ^ 2))
        = δ * ((δ / Real.sqrt (2 * Real.pi)) *
            Real.exp (-δ * |x| + -(δ * u - δ * |x| / (δ * u)) ^ 2 / 2)) := by
          rw [← hexp]; field_simp [hpi]
      _ = δ * ((δ / Real.sqrt (2 * Real.pi)) * Real.exp (-δ * |x|) *
            Real.exp (-(δ * u - δ * |x| / (δ * u)) ^ 2 / 2)) := by
          rw [Real.exp_add]; ring
  rw [hstep1, hstep2, integral_Ioi_exp_neg_sub_inv_sq hy]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  field_simp [hpi]

/-- Zero-`x` case of the Andrews–Mallows normal–exponential integral identity. -/
private lemma integral_Ioi_gaussian_exp_zero {δ : ℝ} (hδ : 0 < δ) :
    ∫ w in Ioi (0 : ℝ),
      (1 / Real.sqrt (2 * Real.pi * w)) * Real.exp (-0 ^ 2 / (2 * w)) *
        (δ ^ 2 / 2 * Real.exp (-(δ ^ 2 / 2) * w)) =
      δ / 2 * Real.exp (-δ * |0|) := by
  have hcongr :
      (∫ w in Ioi (0 : ℝ),
        (1 / Real.sqrt (2 * Real.pi * w)) * Real.exp (-0 ^ 2 / (2 * w)) *
          (δ ^ 2 / 2 * Real.exp (-(δ ^ 2 / 2) * w))) =
      (δ ^ 2 / (2 * Real.sqrt (2 * Real.pi))) *
        ∫ w in Ioi (0 : ℝ), w ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ ^ 2 / 2) * w) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
    have hw0 : 0 < w := hw
    have hsqrt : Real.sqrt (2 * Real.pi * w) = Real.sqrt (2 * Real.pi) * Real.sqrt w :=
      Real.sqrt_mul (by positivity) w
    have hrpow : w ^ (-(1 / 2 : ℝ)) = (Real.sqrt w)⁻¹ := by
      rw [Real.rpow_neg hw0.le, ← Real.sqrt_eq_rpow]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one, hsqrt, hrpow]
    ring
  rw [hcongr]
  have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -(1 / 2 : ℝ)) (b := δ ^ 2 / 2)
    one_pos (by norm_num) (by positivity)
  have hgam' : (∫ w in Ioi (0 : ℝ), w ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ ^ 2 / 2) * w)) =
      (δ ^ 2 / 2) ^ (-(-(1 / 2 : ℝ) + 1) / 1) * (1 / 1) *
        Real.Gamma ((-(1 / 2 : ℝ) + 1) / 1) := by
    simpa [Real.rpow_one] using hgam
  rw [hgam']
  have hexp1 : (-(-(1 / 2 : ℝ) + 1) / 1) = -(1 / 2 : ℝ) := by norm_num
  have hexp2 : ((-(1 / 2 : ℝ) + 1) / 1) = (1 / 2 : ℝ) := by norm_num
  rw [hexp1, hexp2, Real.Gamma_one_half_eq,
    Real.rpow_neg (by positivity : 0 ≤ δ ^ 2 / 2), ← Real.sqrt_eq_rpow]
  have hsqrt_div : Real.sqrt (δ ^ 2 / 2) = δ / Real.sqrt 2 := by
    rw [Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ.le]
  have hsqrt_2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by positivity) Real.pi
  rw [hsqrt_div, hsqrt_2pi]
  simp only [abs_zero, mul_zero, Real.exp_zero, mul_one, one_div]
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp [hδ.ne', h2, hpi]

/-- **Andrews–Mallows normal–exponential integral identity.** For every rate parameter `δ > 0`
and every `x : ℝ`, the centered Laplace density `(δ / 2) * exp (-δ * |x|)` equals the integral
on `(0, ∞)` of the centered Gaussian density of variance `w` against the exponential density of
rate `δ ^ 2 / 2`. -/
theorem laplace_eq_integral_gaussian_exp {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    δ / 2 * Real.exp (-δ * |x|) =
      ∫ w in Ioi (0 : ℝ),
        (1 / Real.sqrt (2 * Real.pi * w)) * Real.exp (-x ^ 2 / (2 * w)) *
          (δ ^ 2 / 2 * Real.exp (-(δ ^ 2 / 2) * w)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact (integral_Ioi_gaussian_exp_zero hδ).symm
  · exact (integral_Ioi_gaussian_exp_of_ne_zero hδ hx).symm

private lemma exponentialPDFReal_eq_zero_of_neg {r w : ℝ} (hr : 0 < r) (hw : w < 0) :
    exponentialPDFReal r w = 0 := by
  have h0 : exponentialPDF r w = 0 := exponentialPDF_of_neg hw
  rw [exponentialPDF, ENNReal.ofReal_eq_zero] at h0
  exact le_antisymm h0 (exponentialPDFReal_nonneg hr w)

private lemma exponentialPDFReal_eq_of_pos {r w : ℝ} (hw : 0 < w) :
    exponentialPDFReal r w = r * Real.exp (-(r * w)) := by
  rw [exponentialPDFReal, gammaPDFReal]
  simp [hw.le]

/-- Density form of the Andrews–Mallows identity in terms of `TauCeti.Probability.laplacePDFReal`,
`ProbabilityTheory.gaussianPDFReal`, and `ProbabilityTheory.exponentialPDFReal`. -/
theorem laplacePDFReal_eq_integral_gaussianPDFReal {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    TauCeti.Probability.laplacePDFReal 0 δ⁻¹ x =
      ∫ w, gaussianPDFReal 0 (Real.toNNReal w) x * exponentialPDFReal (δ ^ 2 / 2) w := by
  have hb : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hlam : 0 < δ ^ 2 / 2 := by positivity
  rw [TauCeti.Probability.laplacePDFReal_of_pos hb]
  have hlhs : (2 * δ⁻¹)⁻¹ * Real.exp (-|x - 0| / δ⁻¹) = δ / 2 * Real.exp (-δ * |x|) := by
    simp only [sub_zero, div_inv_eq_mul]
    congr 1
    · field_simp [hδ.ne']
    · congr 1; ring
  have hIio : (∫ w in Iio (0 : ℝ),
      gaussianPDFReal 0 (Real.toNNReal w) x * exponentialPDFReal (δ ^ 2 / 2) w) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
    rw [exponentialPDFReal_eq_zero_of_neg hlam hw, mul_zero]
  have hIic : (∫ w in Iic (0 : ℝ),
      gaussianPDFReal 0 (Real.toNNReal w) x * exponentialPDFReal (δ ^ 2 / 2) w) = 0 := by
    rw [← setIntegral_congr_set Iio_ae_eq_Iic, hIio]
  have hint : Integrable
      (fun w ↦ gaussianPDFReal 0 (Real.toNNReal w) x * exponentialPDFReal (δ ^ 2 / 2) w) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · rw [← integrableOn_congr_set_ae Iio_ae_eq_Iic]
      exact integrableOn_zero.congr_fun
        (fun w hw ↦ by rw [exponentialPDFReal_eq_zero_of_neg hlam hw, mul_zero])
        measurableSet_Iio
    · have hdom : IntegrableOn (fun w : ℝ ↦ (1 / Real.sqrt (2 * Real.pi * w)) *
          ((δ ^ 2 / 2) * Real.exp (-(δ ^ 2 / 2) * w))) (Ioi 0) := by
        have hgam := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2 : ℝ))
          (b := δ ^ 2 / 2) (by norm_num) one_pos (by positivity)
        have hconst : IntegrableOn (fun w : ℝ ↦
            ((δ ^ 2 / 2) / Real.sqrt (2 * Real.pi)) *
              (w ^ (-(1 / 2 : ℝ)) * Real.exp (-(δ ^ 2 / 2) * w))) (Ioi 0) :=
          (hgam.congr_fun (fun w _ ↦ by simp [Real.rpow_one]) measurableSet_Ioi).const_mul _
        refine hconst.congr_fun (fun w hw ↦ ?_) measurableSet_Ioi
        have hw0 : 0 < w := hw
        have hsqrt : Real.sqrt (2 * Real.pi * w) = Real.sqrt (2 * Real.pi) * Real.sqrt w :=
          Real.sqrt_mul (by positivity) w
        have hrpow : w ^ (-(1 / 2 : ℝ)) = (Real.sqrt w)⁻¹ := by
          rw [Real.rpow_neg hw0.le, ← Real.sqrt_eq_rpow]
        dsimp only
        rw [hsqrt, hrpow]
        ring
      have hmeas_prod : AEStronglyMeasurable
          (fun w ↦ gaussianPDFReal 0 (Real.toNNReal w) x * exponentialPDFReal (δ ^ 2 / 2) w)
          (volume.restrict (Ioi 0)) :=
        ((measurable_uncurry_gaussianPDFReal.comp
          (measurable_const.prodMk
            (continuous_real_toNNReal.measurable.prodMk measurable_const))).mul
          (measurable_exponentialPDFReal _)).aestronglyMeasurable
      refine hdom.mono' hmeas_prod
        (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦ ?_)
      have hw0 : 0 < w := hw
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
        (exponentialPDFReal_nonneg hlam w)),
        gaussianPDFReal_def, exponentialPDFReal_eq_of_pos hw0]
      simp only [sub_zero, Real.coe_toNNReal w hw0.le, one_div, neg_mul]
      have hexp_le : Real.exp (-x ^ 2 / (2 * w)) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
        positivity
      have hfac_nn : 0 ≤ (Real.sqrt (2 * Real.pi * w))⁻¹ *
          ((δ ^ 2 / 2) * Real.exp (-((δ ^ 2 / 2) * w))) := by positivity
      calc (Real.sqrt (2 * Real.pi * w))⁻¹ * Real.exp (-x ^ 2 / (2 * w)) *
            ((δ ^ 2 / 2) * Real.exp (-((δ ^ 2 / 2) * w)))
          = Real.exp (-x ^ 2 / (2 * w)) *
              ((Real.sqrt (2 * Real.pi * w))⁻¹ *
                ((δ ^ 2 / 2) * Real.exp (-((δ ^ 2 / 2) * w)))) := by
            ring
        _ ≤ 1 * ((Real.sqrt (2 * Real.pi * w))⁻¹ *
              ((δ ^ 2 / 2) * Real.exp (-((δ ^ 2 / 2) * w)))) :=
            mul_le_mul_of_nonneg_right hexp_le hfac_nn
        _ = (Real.sqrt (2 * Real.pi * w))⁻¹ *
              ((δ ^ 2 / 2) * Real.exp (-((δ ^ 2 / 2) * w))) := one_mul _
  rw [hlhs, laplace_eq_integral_gaussian_exp hδ x,
    ← integral_add_compl measurableSet_Iic hint, compl_Iic, hIic, zero_add]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  have hw0 : 0 < w := hw
  rw [gaussianPDFReal_def, exponentialPDFReal_eq_of_pos hw0]
  simp only [sub_zero, Real.coe_toNNReal w hw0.le, one_div, neg_mul]

/-- Expectation form of the Andrews–Mallows identity against `expMeasure (1 / (2 * b ^ 2))`. -/
theorem laplacePDFReal_eq_integral_expMeasure {b : ℝ} (hb : 0 < b) (x : ℝ) :
    TauCeti.Probability.laplacePDFReal 0 b x =
      ∫ w, gaussianPDFReal 0 (Real.toNNReal w) x ∂expMeasure (1 / (2 * b ^ 2)) := by
  have hlam : 0 < 1 / (2 * b ^ 2) := by positivity
  have hδ : 0 < b⁻¹ := inv_pos.mpr hb
  have h1 := laplacePDFReal_eq_integral_gaussianPDFReal hδ x
  rw [inv_inv] at h1
  have h2 : (b⁻¹) ^ 2 / 2 = 1 / (2 * b ^ 2) := by field_simp [hb.ne']
  rw [h2] at h1
  rw [h1, TauCeti.Probability.integral_expMeasure_eq hlam]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]

end DensityIdentity

/-! ### 2. Gaussian scale mixture representation of Laplace measures -/

section MeasureRepresentation

private lemma isProbabilityMeasure_map_sqrt_expMeasure {b : ℝ} (hb : 0 < b) :
    IsProbabilityMeasure ((expMeasure (1 / (2 * b ^ 2))).map Real.sqrt) ∧
      ((expMeasure (1 / (2 * b ^ 2))).map Real.sqrt) (Iic 0) = 0 := by
  have hlam : 0 < 1 / (2 * b ^ 2) := by positivity
  have _ : IsProbabilityMeasure (expMeasure (1 / (2 * b ^ 2))) :=
    isProbabilityMeasure_expMeasure hlam
  refine ⟨⟨by rw [Measure.map_apply Real.continuous_sqrt.measurable MeasurableSet.univ,
    preimage_univ, measure_univ]⟩, ?_⟩
  rw [Measure.map_apply Real.continuous_sqrt.measurable measurableSet_Iic]
  have hpre : Real.sqrt ⁻¹' Iic 0 = Iic (0 : ℝ) := by
    ext w
    simp only [mem_preimage, mem_Iic, Real.sqrt_le_iff]
    norm_num
  rw [hpre]
  have hae := TauCeti.Probability.ae_pos_expMeasure (1 / (2 * b ^ 2))
  rw [ae_iff] at hae
  convert hae using 2
  ext w; simp

/-- Exact scale-mixture representation: for every `b > 0`, `TauCeti.Probability.laplaceMeasure 0 b`
equals `gaussianScaleMixture ((expMeasure (1 / (2 * b ^ 2))).map Real.sqrt)`. -/
theorem laplaceMeasure_eq_gaussianScaleMixture {b : ℝ} (hb : 0 < b) :
    TauCeti.Probability.laplaceMeasure 0 b =
      gaussianScaleMixture ((expMeasure (1 / (2 * b ^ 2))).map Real.sqrt) := by
  obtain ⟨_, hν_pos⟩ := isProbabilityMeasure_map_sqrt_expMeasure hb
  rw [gaussianScaleMixture_eq_withDensity hν_pos,
    TauCeti.Probability.laplaceMeasure_eq_withDensity]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [TauCeti.Probability.laplacePDF_eq_ofReal]
  congr 1
  have hmeas_gx : Measurable fun t : ℝ ↦ gaussianPDFReal 0 (Real.toNNReal (t ^ 2)) x :=
    measurable_uncurry_gaussianPDFReal.comp
      (measurable_const.prodMk
        ((continuous_real_toNNReal.comp (continuous_pow 2)).measurable.prodMk measurable_const))
  rw [laplacePDFReal_eq_integral_expMeasure hb x,
    integral_map Real.continuous_sqrt.measurable.aemeasurable hmeas_gx.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure (1 / (2 * b ^ 2))] with w hw
  rw [Real.sq_sqrt hw.le]

/-- **Andrews–Mallows theorem.** Every centered univariate Laplace distribution
`TauCeti.Probability.laplaceMeasure 0 b` with scale `b > 0` is a scale mixture of centered
Gaussian distributions (`IsGaussianMixture`). -/
theorem isGaussianMixture_laplaceMeasure {b : ℝ} (hb : 0 < b) :
    IsGaussianMixture (TauCeti.Probability.laplaceMeasure 0 b) := by
  obtain ⟨hprob_ν, hν_pos⟩ := isProbabilityMeasure_map_sqrt_expMeasure hb
  exact ⟨_, hprob_ν, hν_pos, laplaceMeasure_eq_gaussianScaleMixture hb⟩

/-- No centered Laplace distribution with `b > 0` is a real Gaussian distribution (excess kurtosis
is `3`, i.e., `E[X^4] = 24 b^4 = 6 (E[X^2])^2` rather than `3 (E[X^2])^2`). -/
theorem not_isGaussian_laplaceMeasure {b : ℝ} (hb : 0 < b) :
    ¬ ∃ (m : ℝ) (v : ℝ≥0), TauCeti.Probability.laplaceMeasure 0 b = gaussianReal m v := by
  rintro ⟨m, v, hmv⟩
  have hmean := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) hmv
  rw [TauCeti.Probability.integral_id_laplaceMeasure hb 0, integral_id_gaussianReal] at hmean
  subst hmean
  have hm2 := congrArg (fun μ : Measure ℝ ↦ ∫ x, |x| ^ (2 : ℝ) ∂μ) hmv
  have hm4 := congrArg (fun μ : Measure ℝ ↦ ∫ x, |x| ^ (4 : ℝ) ∂μ) hmv
  have hlap2 : (∫ x, |x| ^ (2 : ℝ) ∂TauCeti.Probability.laplaceMeasure 0 b) = 2 * b ^ 2 := by
    have h := TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hb 0 2
    have h2 : Nat.factorial 2 = 2 := by decide
    simpa [h2] using h
  have hlap4 : (∫ x, |x| ^ (4 : ℝ) ∂TauCeti.Probability.laplaceMeasure 0 b) = 24 * b ^ 4 := by
    have h := TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hb 0 4
    have h4 : Nat.factorial 4 = 24 := by decide
    simpa [h4] using h
  have hg2 : (∫ x, |x| ^ (2 : ℝ) ∂gaussianReal 0 v) = (v : ℝ) := by
    rw [integral_rpow_abs_gaussianReal v (by norm_num), stdGaussianAbsMoment_eq_gamma (by norm_num)]
    have hgam : Real.Gamma ((2 + 1) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      have : ((2 + 1) / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    rw [hgam]
    have h22 : (2 : ℝ) / 2 = 1 := by norm_num
    rw [h22, Real.rpow_one]
    have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp [hpi]
    ring
  have hg4 : (∫ x, |x| ^ (4 : ℝ) ∂gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
    rw [integral_rpow_abs_gaussianReal v (by norm_num), stdGaussianAbsMoment_eq_gamma (by norm_num)]
    have hgam : Real.Gamma ((4 + 1) / 2) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      have h1 : ((4 + 1) / 2 : ℝ) = ((1 / 2 : ℝ) + 1) + 1 := by norm_num
      rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]
      ring
    rw [hgam]
    have h42 : (4 : ℝ) / 2 = (2 : ℕ) := by norm_num
    rw [h42, Real.rpow_natCast, Real.rpow_natCast]
    have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp [hpi]
    ring
  rw [hlap2, hg2] at hm2
  rw [hlap4, hg4, ← hm2] at hm4
  have hb4 : 0 < b ^ 4 := by positivity
  linarith [show 3 * (2 * b ^ 2) ^ 2 = 12 * b ^ 4 by ring]

/-- Non-vacuity witness: the standard centered Laplace measure `laplaceMeasure 0 1` is a Gaussian
scale mixture. -/
theorem exists_laplaceMeasure_isGaussianMixture :
    ∃ b : ℝ, 0 < b ∧ IsGaussianMixture (TauCeti.Probability.laplaceMeasure 0 b) :=
  ⟨1, zero_lt_one, isGaussianMixture_laplaceMeasure zero_lt_one⟩

end MeasureRepresentation

end ProbabilityTheory
