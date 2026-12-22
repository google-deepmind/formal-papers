/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Distributions.HermiteCovariance
public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
public import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Bussgang Linearization and Bivariate Gaussian Covariance Theorem

This module formalizes piecewise-clipped standard Gaussian expectations, the univariate Bussgang
linear decomposition $h(X) = \alpha X + w_d(X)$ with Stein derivative representations for the
Bussgang gain $\alpha = \mathbb{E}[X h(X)]$, and Bussgang's bivariate Gaussian covariance theorem
$\mathrm{Cov}(h(X), Y) = \alpha \rho$ for square-integrable nonlinearities.

## Main declarations

- **Piecewise-clipped Gaussian expectations**: `ProbabilityTheory.clippedLift`,
  `ProbabilityTheory.clippedLift_def`, `ProbabilityTheory.clippedLift_apply`,
  `ProbabilityTheory.clippedLift_of_le`, `ProbabilityTheory.clippedLift_of_ge`,
  `ProbabilityTheory.clippedLift_of_mem_Icc`, `ProbabilityTheory.clippedLift_sq`,
  `ProbabilityTheory.continuous_clippedLift`, `ProbabilityTheory.exists_bound_clippedLift`,
  `ProbabilityTheory.memLp_two_clippedLift_gaussianReal`,
  `ProbabilityTheory.integrable_clippedLift_gaussianReal`,
  `ProbabilityTheory.integrable_mul_clippedLift_gaussianReal`,
  `ProbabilityTheory.integrable_sq_clippedLift_gaussianReal`,
  `ProbabilityTheory.integral_clippedLift_gaussianReal`,
  `ProbabilityTheory.integral_mul_clippedLift_gaussianReal`,
  `ProbabilityTheory.integral_sq_clippedLift_gaussianReal`.
- **Univariate Bussgang decomposition & Stein formulas**: `ProbabilityTheory.bussgangGain`,
  `ProbabilityTheory.bussgangGain_def`,
  `ProbabilityTheory.bussgangGain_eq_gaussianHermiteCoeff_one`,
  `ProbabilityTheory.bussgangNoise`, `ProbabilityTheory.bussgangNoise_def`,
  `ProbabilityTheory.bussgangNoise_apply`, `ProbabilityTheory.memLp_two_bussgangNoise`,
  `ProbabilityTheory.bussgang_orthogonality`, `ProbabilityTheory.bussgang_orthogonality_iff`,
  `ProbabilityTheory.bussgang_noise_variance_eq`,
  `ProbabilityTheory.bussgang_noise_variance_nonneg`,
  `ProbabilityTheory.bussgangGain_sq_le_variance`,
  `ProbabilityTheory.bussgangGain_eq_integral_deriv`,
  `ProbabilityTheory.bussgangGain_clippedLift_eq_integral_deriv`.
- **Bivariate Gaussian Bussgang covariance theorem**:
  `ProbabilityTheory.bussgang_bivariate_covariance`,
  `ProbabilityTheory.bussgang_bivariate_integral_mul`,
  `ProbabilityTheory.bussgang_bivariate_noise_covariance`,
  `ProbabilityTheory.bussgang_bivariate_noise_integral_mul`,
  `ProbabilityTheory.bussgang_bivariate_residual_integral_mul`,
  `ProbabilityTheory.bussgang_bivariate_residual_covariance`.

## References

* Shenjie Huang, Yichen Li, Cheng Chen, Mohammad Dehghani Soltani, Robert Henderson, et al.,
  *Performance Analysis of SPAD-Based Optical Wireless Communication with OFDM*,
  arXiv:2206.02062 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Half-Line Standard Gaussian Tail Integrals -/

section HalfLineGaussianIntegrals

private lemma hasDerivAt_neg_gaussianPDFReal (x : ℝ) :
    HasDerivAt (fun t ↦ -gaussianPDFReal 0 1 t) (x * gaussianPDFReal 0 1 x) x := by
  have h := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).neg
  refine h.congr_deriv ?_
  simp only [sub_zero, NNReal.coe_one, div_one]
  ring

private lemma tendsto_gaussianPDFReal_zero_one_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hexp : Tendsto (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
      atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (hsq.atTop_div_const zero_lt_two))).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  exact hexp.congr fun x ↦ (TauCeti.Probability.gaussianPDFReal_zero_one x).symm

private lemma tendsto_gaussianPDFReal_zero_one_atBot :
    Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
  have h := tendsto_gaussianPDFReal_zero_one_atTop.comp tendsto_neg_atBot_atTop
  exact h.congr fun x ↦ TauCeti.Probability.gaussianPDFReal_zero_neg 1 x

private lemma integrable_mul_gaussianPDFReal_zero_one :
    Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) volume := by
  have hx : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 ENNReal.one_ne_top).integrable le_rfl
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    one_ne_zero] at hx
  exact hx.congr (Eventually.of_forall fun _ ↦ by simp [mul_comm])

private lemma intervalIntegral_mul_gaussianPDFReal (a b : ℝ) :
    ∫ x in a..b, x * gaussianPDFReal 0 1 x =
      gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b := by
  have hcont : Continuous (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) :=
    continuous_id.mul (by rw [gaussianPDFReal_def]; fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_neg_gaussianPDFReal x) (hcont.intervalIntegrable a b)]
  ring

private lemma integral_Iic_gaussianPDFReal_zero_one (a : ℝ) :
    ∫ x in Set.Iic a, gaussianPDFReal 0 1 x = gaussianQ (-a) := by
  rw [TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero a,
    gaussianQ_eq_erfc_div_two, TauCeti.Real.erfc_def, neg_div, TauCeti.Real.erf_neg]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  ring

private lemma integral_Ioi_gaussianPDFReal_zero_one (b : ℝ) :
    ∫ x in Set.Ioi b, gaussianPDFReal 0 1 x = gaussianQ b :=
  (gaussianQ_eq_integral_gaussianPDFReal b).symm

private lemma integral_Iic_mul_gaussianPDFReal_zero_one (a : ℝ) :
    ∫ x in Set.Iic a, x * gaussianPDFReal 0 1 x = -gaussianPDFReal 0 1 a := by
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Iic (μ := volume)
    (f := fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) a
    integrable_mul_gaussianPDFReal_zero_one.integrableOn (a := id) tendsto_id
  have hsub : Tendsto (fun t : ℝ ↦ gaussianPDFReal 0 1 t - gaussianPDFReal 0 1 a)
      atBot (𝓝 (-gaussianPDFReal 0 1 a)) := by
    simpa using tendsto_gaussianPDFReal_zero_one_atBot.sub
      (tendsto_const_nhds (x := gaussianPDFReal 0 1 a))
  exact tendsto_nhds_unique hlim
    (hsub.congr fun t ↦ (intervalIntegral_mul_gaussianPDFReal t a).symm)

private lemma integral_Ioi_mul_gaussianPDFReal_zero_one (b : ℝ) :
    ∫ x in Set.Ioi b, x * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 b := by
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (μ := volume)
    (f := fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) b
    integrable_mul_gaussianPDFReal_zero_one.integrableOn (b := id) tendsto_id
  have hsub : Tendsto (fun t : ℝ ↦ gaussianPDFReal 0 1 b - gaussianPDFReal 0 1 t)
      atTop (𝓝 (gaussianPDFReal 0 1 b)) := by
    simpa using (tendsto_const_nhds (x := gaussianPDFReal 0 1 b)).sub
      tendsto_gaussianPDFReal_zero_one_atTop
  exact tendsto_nhds_unique hlim
    (hsub.congr fun t ↦ (intervalIntegral_mul_gaussianPDFReal b t).symm)

end HalfLineGaussianIntegrals

/-! ### 2. Piecewise-Clipped Whole-Line Gaussian Integrals -/

section ClippedGaussianIntegrals

/-- Piecewise-clipped extension of `h : ℝ → ℝ` outside `[κb, κt]`, taking `h κb` on `(-∞, κb]`
and `h κt` on `[κt, ∞)` when `κb ≤ κt`. -/
def clippedLift (κb κt : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ κb then h κb else if κt ≤ x then h κt else h x

/-- Function-level defining equality for `clippedLift`. -/
theorem clippedLift_def (κb κt : ℝ) (h : ℝ → ℝ) :
    clippedLift κb κt h = fun x ↦ if x ≤ κb then h κb else if κt ≤ x then h κt else h x := by
  rfl

/-- Pointwise defining equality for `clippedLift`. -/
@[simp, grind =]
theorem clippedLift_apply (κb κt : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    clippedLift κb κt h x = if x ≤ κb then h κb else if κt ≤ x then h κt else h x := by
  rfl

/-- Value of `clippedLift` on the lower clipped region `x ≤ κb`. -/
theorem clippedLift_of_le {κb κt : ℝ} (h : ℝ → ℝ) {x : ℝ} (hx : x ≤ κb) :
    clippedLift κb κt h x = h κb := by
  simp [clippedLift_apply, hx]

/-- Value of `clippedLift` on the upper clipped region `κt ≤ x` when `κb ≤ κt`. -/
theorem clippedLift_of_ge {κb κt : ℝ} (hκ : κb ≤ κt) (h : ℝ → ℝ) {x : ℝ} (hx : κt ≤ x) :
    clippedLift κb κt h x = h κt := by
  rw [clippedLift_apply]
  split_ifs with h1
  · rw [le_antisymm hκ (hx.trans h1)]
  · rfl

/-- Value of `clippedLift` on the unclipped interval `[κb, κt]`. -/
theorem clippedLift_of_mem_Icc {κb κt : ℝ} (h : ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc κb κt) :
    clippedLift κb κt h x = h x := by
  rw [clippedLift_apply]
  split_ifs with h1 h2
  · rw [le_antisymm h1 hx.1]
  · rw [le_antisymm hx.2 h2]
  · rfl

/-- Squaring commutes with `clippedLift`. -/
theorem clippedLift_sq (κb κt : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    clippedLift κb κt h x ^ 2 = clippedLift κb κt (fun y ↦ h y ^ 2) x := by
  rw [clippedLift_apply, clippedLift_apply]
  split_ifs <;> rfl

private lemma clippedLift_eq_comp_clamp {κb κt : ℝ} (hκ : κb ≤ κt) (h : ℝ → ℝ) (x : ℝ) :
    clippedLift κb κt h x = h (max κb (min κt x)) := by
  rw [clippedLift_apply]
  split_ifs with h1 h2
  · have hmin : min κt x = x := min_eq_right (h1.trans hκ)
    rw [hmin, max_eq_left h1]
  · have hmin : min κt x = κt := min_eq_left h2
    rw [hmin, max_eq_right hκ]
  · have h1' : κb < x := lt_of_not_ge h1
    have h2' : x < κt := lt_of_not_ge h2
    rw [min_eq_right h2'.le, max_eq_right h1'.le]

/-- A clipped lift of a function continuous on `[κb, κt]` is continuous on all of `ℝ`. -/
@[fun_prop]
theorem continuous_clippedLift {κb κt : ℝ} (hκ : κb ≤ κt) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc κb κt)) : Continuous (clippedLift κb κt h) := by
  have hfn : clippedLift κb κt h = fun x ↦ h (max κb (min κt x)) :=
    funext (clippedLift_eq_comp_clamp hκ h)
  rw [hfn]
  refine hh.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) ?_
  intro x
  exact ⟨le_max_left _ _, max_le hκ (min_le_left _ _)⟩

/-- The clipped lift of a function continuous on `[κb, κt]` is uniformly bounded on `ℝ`. -/
theorem exists_bound_clippedLift {κb κt : ℝ} (hκ : κb ≤ κt) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc κb κt)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |clippedLift κb κt h x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hh.norm
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  rw [clippedLift_eq_comp_clamp hκ h x]
  have hmem : max κb (min κt x) ∈ Set.Icc κb κt := ⟨le_max_left _ _, max_le hκ (min_le_left _ _)⟩
  have hle : ‖h (max κb (min κt x))‖ ≤ C :=
    hC (Set.mem_image_of_mem (fun y ↦ ‖h y‖) hmem)
  rw [Real.norm_eq_abs] at hle
  exact hle.trans (le_max_left C 0)

/-- The clipped lift of a function continuous on `[κb, κt]` lies in `L²(N(0, 1))`. -/
theorem memLp_two_clippedLift_gaussianReal {κb κt : ℝ} (hκ : κb ≤ κt) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc κb κt)) :
    MemLp (clippedLift κb κt h) 2 (gaussianReal 0 1) := by
  obtain ⟨C, _, hC⟩ := exists_bound_clippedLift hκ hh
  exact MemLp.of_bound (continuous_clippedLift hκ hh).aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hC x)

/-- The clipped lift of a function continuous on `[κb, κt]` is integrable under `N(0, 1)`. -/
theorem integrable_clippedLift_gaussianReal {κb κt : ℝ} (hκ : κb ≤ κt) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc κb κt)) :
    Integrable (clippedLift κb κt h) (gaussianReal 0 1) :=
  (memLp_two_clippedLift_gaussianReal hκ hh).integrable one_le_two

/-- `x * clippedLift κb κt h x` is integrable under `N(0, 1)` when `h` is continuous on
`[κb, κt]`. -/
theorem integrable_mul_clippedLift_gaussianReal {κb κt : ℝ} (hκ : κb ≤ κt) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc κb κt)) :
    Integrable (fun x ↦ x * clippedLift κb κt h x) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_mul
    (memLp_two_clippedLift_gaussianReal hκ hh)

/-- `clippedLift κb κt h x ^ 2` is integrable under `N(0, 1)` when `h` is continuous on
`[κb, κt]`. -/
theorem integrable_sq_clippedLift_gaussianReal {κb κt : ℝ} (hκ : κb ≤ κt) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc κb κt)) :
    Integrable (fun x ↦ clippedLift κb κt h x ^ 2) (gaussianReal 0 1) :=
  (memLp_two_clippedLift_gaussianReal hκ hh).integrable_sq

private lemma integral_split_three {κb κt : ℝ} (hκ : κb ≤ κt) {g : ℝ → ℝ}
    (hg : Integrable g volume) :
    ∫ x, g x = (∫ x in Set.Iic κb, g x) + (∫ x in κb..κt, g x) + ∫ x in Set.Ioi κt, g x := by
  have hdisj1 : Disjoint (Set.Iic κt) (Set.Ioi κt) := Set.Iic_disjoint_Ioi le_rfl
  have h1 : ∫ x, g x = (∫ x in Set.Iic κt, g x) + ∫ x in Set.Ioi κt, g x := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := κt),
      setIntegral_union hdisj1 measurableSet_Ioi hg.integrableOn hg.integrableOn]
  have hdisj2 : Disjoint (Set.Iic κb) (Set.Ioc κb κt) :=
    Set.disjoint_left.mpr fun x hxb hxo ↦ (not_le_of_gt hxo.1) hxb
  have hunion : Set.Iic κb ∪ Set.Ioc κb κt = Set.Iic κt := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc]
    constructor
    · rintro (hx | ⟨_, hx⟩)
      · exact hx.trans hκ
      · exact hx
    · intro hx
      rcases le_or_gt x κb with hxb | hbx
      · exact Or.inl hxb
      · exact Or.inr ⟨hbx, hx⟩
  have h2 : ∫ x in Set.Iic κt, g x = (∫ x in Set.Iic κb, g x) + ∫ x in Set.Ioc κb κt, g x := by
    rw [← hunion, setIntegral_union hdisj2 measurableSet_Ioc hg.integrableOn hg.integrableOn]
  rw [h1, h2, intervalIntegral.integral_of_le hκ]

/-- Whole-line standard Gaussian expectation of a piecewise-clipped nonlinearity:
`∫ x, clippedLift κb κt h x ∂N(0, 1) = h κb * Q (-κb) + h κt * Q κt + ∫ x in κb..κt, h x * φ x`. -/
theorem integral_clippedLift_gaussianReal {κb κt : ℝ} (hκ : κb ≤ κt) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc κb κt)) :
    ∫ x, clippedLift κb κt h x ∂(gaussianReal 0 1) =
      h κb * gaussianQ (-κb) + h κt * gaussianQ κt +
        ∫ x in κb..κt, h x * gaussianPDFReal 0 1 x := by
  have hi : Integrable (fun x ↦ clippedLift κb κt h x * gaussianPDFReal 0 1 x) volume := by
    have h0 := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).1 (integrable_clippedLift_gaussianReal hκ hh)
    exact h0.congr (Eventually.of_forall fun _ ↦ by simp [mul_comm])
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hcomm : ∫ x, gaussianPDFReal 0 1 x • clippedLift κb κt h x =
      ∫ x, clippedLift κb κt h x * gaussianPDFReal 0 1 x :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [mul_comm])
  rw [hcomm, integral_split_three hκ hi]
  have hleft : ∫ x in Set.Iic κb, clippedLift κb κt h x * gaussianPDFReal 0 1 x =
      h κb * gaussianQ (-κb) := by
    have hcongr : ∫ x in Set.Iic κb, clippedLift κb κt h x * gaussianPDFReal 0 1 x =
        ∫ x in Set.Iic κb, h κb * gaussianPDFReal 0 1 x :=
      setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by rw [clippedLift_of_le h hx]
    rw [hcongr, integral_const_mul, integral_Iic_gaussianPDFReal_zero_one]
  have hright : ∫ x in Set.Ioi κt, clippedLift κb κt h x * gaussianPDFReal 0 1 x =
      h κt * gaussianQ κt := by
    have hcongr : ∫ x in Set.Ioi κt, clippedLift κb κt h x * gaussianPDFReal 0 1 x =
        ∫ x in Set.Ioi κt, h κt * gaussianPDFReal 0 1 x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [clippedLift_of_ge hκ h (le_of_lt hx)]
    rw [hcongr, integral_const_mul, integral_Ioi_gaussianPDFReal_zero_one]
  have hmid : ∫ x in κb..κt, clippedLift κb κt h x * gaussianPDFReal 0 1 x =
      ∫ x in κb..κt, h x * gaussianPDFReal 0 1 x := by
    rw [intervalIntegral.integral_of_le hκ, intervalIntegral.integral_of_le hκ]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
      rw [clippedLift_of_mem_Icc h (Set.Ioc_subset_Icc_self hx)]
  rw [hleft, hright, hmid]
  ring

/-- Whole-line standard Gaussian first-moment reduction for a piecewise-clipped nonlinearity:
`E[X · clippedLift κb κt h X] = h κt * φ κt - h κb * φ κb + ∫ x in κb..κt, x * h x * φ x`. -/
theorem integral_mul_clippedLift_gaussianReal {κb κt : ℝ} (hκ : κb ≤ κt) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc κb κt)) :
    ∫ x, x * clippedLift κb κt h x ∂(gaussianReal 0 1) =
      h κt * gaussianPDFReal 0 1 κt - h κb * gaussianPDFReal 0 1 κb +
        ∫ x in κb..κt, x * h x * gaussianPDFReal 0 1 x := by
  have hi : Integrable (fun x ↦ (x * clippedLift κb κt h x) * gaussianPDFReal 0 1 x) volume := by
    have h0 := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).1 (integrable_mul_clippedLift_gaussianReal hκ hh)
    exact h0.congr (Eventually.of_forall fun _ ↦ by simp [mul_comm])
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hcomm : ∫ x, gaussianPDFReal 0 1 x • (x * clippedLift κb κt h x) =
      ∫ x, (x * clippedLift κb κt h x) * gaussianPDFReal 0 1 x :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [mul_comm])
  rw [hcomm, integral_split_three hκ hi]
  have hleft : ∫ x in Set.Iic κb, (x * clippedLift κb κt h x) * gaussianPDFReal 0 1 x =
      -(h κb * gaussianPDFReal 0 1 κb) := by
    have hcongr : ∫ x in Set.Iic κb, (x * clippedLift κb κt h x) * gaussianPDFReal 0 1 x =
        ∫ x in Set.Iic κb, h κb * (x * gaussianPDFReal 0 1 x) :=
      setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
        rw [clippedLift_of_le h hx]; ring
    rw [hcongr, integral_const_mul, integral_Iic_mul_gaussianPDFReal_zero_one]
    ring
  have hright : ∫ x in Set.Ioi κt, (x * clippedLift κb κt h x) * gaussianPDFReal 0 1 x =
      h κt * gaussianPDFReal 0 1 κt := by
    have hcongr : ∫ x in Set.Ioi κt, (x * clippedLift κb κt h x) * gaussianPDFReal 0 1 x =
        ∫ x in Set.Ioi κt, h κt * (x * gaussianPDFReal 0 1 x) :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [clippedLift_of_ge hκ h (le_of_lt hx)]; ring
    rw [hcongr, integral_const_mul, integral_Ioi_mul_gaussianPDFReal_zero_one]
  have hmid : ∫ x in κb..κt, (x * clippedLift κb κt h x) * gaussianPDFReal 0 1 x =
      ∫ x in κb..κt, x * h x * gaussianPDFReal 0 1 x := by
    rw [intervalIntegral.integral_of_le hκ, intervalIntegral.integral_of_le hκ]
    exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
      rw [clippedLift_of_mem_Icc h (Set.Ioc_subset_Icc_self hx)]
  rw [hleft, hright, hmid]
  ring

/-- Whole-line standard Gaussian second-moment reduction for a piecewise-clipped nonlinearity. -/
theorem integral_sq_clippedLift_gaussianReal {κb κt : ℝ} (hκ : κb ≤ κt) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc κb κt)) :
    ∫ x, clippedLift κb κt h x ^ 2 ∂(gaussianReal 0 1) =
      h κb ^ 2 * gaussianQ (-κb) + h κt ^ 2 * gaussianQ κt +
        ∫ x in κb..κt, h x ^ 2 * gaussianPDFReal 0 1 x := by
  have hfun : (fun x ↦ clippedLift κb κt h x ^ 2) = clippedLift κb κt (fun y ↦ h y ^ 2) :=
    funext (clippedLift_sq κb κt h)
  rw [hfun]
  exact integral_clippedLift_gaussianReal hκ (hh.pow 2)

end ClippedGaussianIntegrals

/-! ### 3. Univariate Bussgang Gain, Distortion Noise, and Stein Derivative Formulas -/

section BussgangUnivariate

/-- The Bussgang linear gain factor `α = ∫ x, x * h x ∂N(0, 1)` of a nonlinearity `h : ℝ → ℝ`
under the standard Gaussian input law. -/
def bussgangGain (h : ℝ → ℝ) : ℝ :=
  ∫ x, x * h x ∂(gaussianReal 0 1)

/-- Defining integral formula for `bussgangGain`. -/
theorem bussgangGain_def (h : ℝ → ℝ) :
    bussgangGain h = ∫ x, x * h x ∂(gaussianReal 0 1) := by
  rfl

/-- The Bussgang gain equals the first unnormalized Gaussian Hermite coefficient. -/
theorem bussgangGain_eq_gaussianHermiteCoeff_one (h : ℝ → ℝ) :
    bussgangGain h = gaussianHermiteCoeff h 1 := by
  rw [bussgangGain_def, gaussianHermiteCoeff_one]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm x (h x))

/-- The Bussgang distortion noise `w_d(x) = h(x) - α x` associated with `h : ℝ → ℝ`. -/
def bussgangNoise (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  h x - bussgangGain h * x

/-- Function-level defining equality for `bussgangNoise`. -/
theorem bussgangNoise_def (h : ℝ → ℝ) :
    bussgangNoise h = fun x ↦ h x - bussgangGain h * x := by
  rfl

/-- Pointwise defining equality for `bussgangNoise`. -/
@[simp, grind =]
theorem bussgangNoise_apply (h : ℝ → ℝ) (x : ℝ) :
    bussgangNoise h x = h x - bussgangGain h * x := by
  rfl

/-- The Bussgang distortion noise of a square-integrable nonlinearity is square-integrable under
`N(0, 1)`. -/
theorem memLp_two_bussgangNoise {h : ℝ → ℝ} (hh : MemLp h 2 (gaussianReal 0 1)) :
    MemLp (bussgangNoise h) 2 (gaussianReal 0 1) := by
  rw [bussgangNoise_def]
  exact hh.sub ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).const_mul _)

/-- **Bussgang orthogonality**: the Bussgang distortion noise is uncorrelated with the standard
Gaussian input whenever `x * h x` is integrable. -/
theorem bussgang_orthogonality {h : ℝ → ℝ}
    (hh : Integrable (fun x ↦ x * h x) (gaussianReal 0 1)) :
    ∫ x, x * bussgangNoise h x ∂(gaussianReal 0 1) = 0 := by
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1 2
  have hsq : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hfn : (fun x : ℝ ↦ x * bussgangNoise h x) =
      fun x : ℝ ↦ x * h x - bussgangGain h * x ^ 2 := by
    ext x; rw [bussgangNoise_apply]; ring
  rw [hfn, integral_sub hh (hx2.const_mul _), integral_const_mul, hsq, ← bussgangGain_def]
  ring

/-- **Uniqueness characterization of the Bussgang gain**: `E[X (h(X) - α X)] = 0` holds if and
only if `α = bussgangGain h`. -/
theorem bussgang_orthogonality_iff {h : ℝ → ℝ}
    (hh : Integrable (fun x ↦ x * h x) (gaussianReal 0 1)) (α : ℝ) :
    ∫ x, x * (h x - α * x) ∂(gaussianReal 0 1) = 0 ↔ α = bussgangGain h := by
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1 2
  have hsq : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hfn : (fun x : ℝ ↦ x * (h x - α * x)) = fun x : ℝ ↦ x * h x - α * x ^ 2 := by
    ext x; ring
  rw [hfn, integral_sub hh (hx2.const_mul _), integral_const_mul, hsq, ← bussgangGain_def]
  rw [mul_one, sub_eq_zero, eq_comm]

/-- **Bussgang noise variance identity**: for `h ∈ L²(N(0, 1))`,
`Var[w_d] = E[h(X)²] - (E[h(X)])² - α²`. -/
theorem bussgang_noise_variance_eq {h : ℝ → ℝ} (hh : MemLp h 2 (gaussianReal 0 1)) :
    Var[bussgangNoise h; gaussianReal 0 1] =
      ∫ x, h x ^ 2 ∂(gaussianReal 0 1) - (∫ x, h x ∂(gaussianReal 0 1)) ^ 2 -
        bussgangGain h ^ 2 := by
  have hnoise : MemLp (bussgangNoise h) 2 (gaussianReal 0 1) := memLp_two_bussgangNoise hh
  have hid : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top
  have hmean_x : ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 := by simp [integral_id_gaussianReal]
  have hmean_noise : ∫ x, bussgangNoise h x ∂(gaussianReal 0 1) =
      ∫ x, h x ∂(gaussianReal 0 1) := by
    rw [bussgangNoise_def, integral_sub (hh.integrable one_le_two)
      ((hid.integrable one_le_two).const_mul _), integral_const_mul, hmean_x, mul_zero, sub_zero]
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
    TauCeti.integrable_pow_gaussianReal 0 1 2
  have hsq_x : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hxh : Integrable (fun x : ℝ ↦ x * h x) (gaussianReal 0 1) := hid.integrable_mul hh
  have hsq_fn : (fun x : ℝ ↦ bussgangNoise h x ^ 2) =
      fun x : ℝ ↦ (h x ^ 2 - 2 * bussgangGain h * (x * h x)) + bussgangGain h ^ 2 * x ^ 2 := by
    ext x; rw [bussgangNoise_apply]; ring
  have h1 : Integrable (fun x : ℝ ↦ h x ^ 2 - 2 * bussgangGain h * (x * h x))
      (gaussianReal 0 1) :=
    (hh.integrable_sq.sub (hxh.const_mul (2 * bussgangGain h))).congr
      (Eventually.of_forall fun _ ↦ Pi.sub_apply _ _ _)
  have hsq_noise : ∫ x, bussgangNoise h x ^ 2 ∂(gaussianReal 0 1) =
      (∫ x, h x ^ 2 ∂(gaussianReal 0 1)) - bussgangGain h ^ 2 := by
    rw [hsq_fn, integral_add h1 (hx2.const_mul _),
      integral_sub hh.integrable_sq (hxh.const_mul _), integral_const_mul, integral_const_mul,
      hsq_x, ← bussgangGain_def]
    ring
  rw [variance_eq_sub hnoise]
  change (∫ x, bussgangNoise h x ^ 2 ∂(gaussianReal 0 1)) -
      (∫ x, bussgangNoise h x ∂(gaussianReal 0 1)) ^ 2 = _
  rw [hsq_noise, hmean_noise]
  ring

/-- Nonnegativity of the Bussgang distortion noise variance. -/
theorem bussgang_noise_variance_nonneg (h : ℝ → ℝ) :
    0 ≤ Var[bussgangNoise h; gaussianReal 0 1] :=
  variance_nonneg _ _

/-- **Bussgang variance lower bound**: for `h ∈ L²(N(0, 1))`, the squared Bussgang gain is bounded
above by the variance `E[h(X)²] - (E[h(X)])²`. -/
theorem bussgangGain_sq_le_variance {h : ℝ → ℝ} (hh : MemLp h 2 (gaussianReal 0 1)) :
    bussgangGain h ^ 2 ≤
      ∫ x, h x ^ 2 ∂(gaussianReal 0 1) - (∫ x, h x ∂(gaussianReal 0 1)) ^ 2 := by
  have h0 : 0 ≤ Var[bussgangNoise h; gaussianReal 0 1] := variance_nonneg _ _
  rw [bussgang_noise_variance_eq hh] at h0
  exact sub_nonneg.mp h0

/-- **Stein derivative formula for the Bussgang gain**: if `h` is differentiable with `x * h x` and
`deriv h` integrable under `N(0, 1)`, then `bussgangGain h = E[h'(X)]`. -/
theorem bussgangGain_eq_integral_deriv {h : ℝ → ℝ} (hd : Differentiable ℝ h)
    (hxh : Integrable (fun x ↦ x * h x) (gaussianReal 0 1))
    (hdh : Integrable (deriv h) (gaussianReal 0 1)) :
    bussgangGain h = ∫ x, deriv h x ∂(gaussianReal 0 1) := by
  rw [bussgangGain_def]
  exact TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal h hd hxh hdh

/-- **Stein derivative formula for a piecewise-clipped nonlinearity**: for `κb ≤ κt` and `h`
differentiable on `[κb, κt]` with derivative `h'` such that `h' * φ` is interval-integrable on
`κb..κt`, `bussgangGain (clippedLift κb κt h) = ∫ x in κb..κt, h' x * φ x`. -/
theorem bussgangGain_clippedLift_eq_integral_deriv {κb κt : ℝ} (hκ : κb ≤ κt) {h h' : ℝ → ℝ}
    (hh : ∀ x ∈ Set.Icc κb κt, HasDerivAt h (h' x) x)
    (hh' : IntervalIntegrable (fun x ↦ h' x * gaussianPDFReal 0 1 x) volume κb κt) :
    bussgangGain (clippedLift κb κt h) = ∫ x in κb..κt, h' x * gaussianPDFReal 0 1 x := by
  have hcont : ContinuousOn h (Set.Icc κb κt) := fun x hx ↦
    (hh x hx).continuousAt.continuousWithinAt
  have hφc : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def]; fun_prop
  have hnegφ : Continuous (fun x : ℝ ↦ -x * gaussianPDFReal 0 1 x) :=
    continuous_neg.mul hφc
  have hprod_cont : ContinuousOn (fun x ↦ h x * (-x * gaussianPDFReal 0 1 x)) (Set.Icc κb κt) :=
    hcont.fun_mul hnegφ.continuousOn
  have hleft_int : IntervalIntegrable (fun x ↦ h x * (-x * gaussianPDFReal 0 1 x))
      volume κb κt :=
    hprod_cont.intervalIntegrable_of_Icc hκ
  have hderiv : ∀ x ∈ Set.uIcc κb κt,
      HasDerivAt (fun t ↦ h t * gaussianPDFReal 0 1 t)
        (h' x * gaussianPDFReal 0 1 x + h x * (-x * gaussianPDFReal 0 1 x)) x := by
    intro x hx
    have hφd : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
      simpa only [sub_zero, NNReal.coe_one, div_one] using
        TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
    exact (hh x (by rwa [Set.uIcc_of_le hκ] at hx)).fun_mul hφd
  have hsum_int : IntervalIntegrable
      (fun x ↦ h' x * gaussianPDFReal 0 1 x + h x * (-x * gaussianPDFReal 0 1 x))
      volume κb κt := by
    simpa only [Pi.add_apply] using hh'.add hleft_int
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hsum_int
  rw [intervalIntegral.integral_add hh' hleft_int] at hftc
  have hneg : ∫ x in κb..κt, h x * (-x * gaussianPDFReal 0 1 x) =
      -∫ x in κb..κt, x * h x * gaussianPDFReal 0 1 x := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hneg] at hftc
  rw [bussgangGain_def, integral_mul_clippedLift_gaussianReal hκ hcont]
  linarith

end BussgangUnivariate

/-! ### 4. Bivariate Gaussian Bussgang Covariance Theorem -/

section BivariateBussgang

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {ρ : ℝ} {h : ℝ → ℝ}

private lemma memLp_id_std : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) :=
  memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top

private lemma memLp_fst_biv (ρ : ℝ) {f : ℝ → ℝ} (hf : MemLp f 2 (gaussianReal 0 1)) :
    MemLp (fun p : ℝ × ℝ ↦ f p.1) 2 (bivariateStdGaussian ρ) :=
  hf.comp_measurePreserving (measurePreserving_fst_bivariateStdGaussian ρ)

private lemma memLp_snd_biv {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) {f : ℝ → ℝ}
    (hf : MemLp f 2 (gaussianReal 0 1)) :
    MemLp (fun p : ℝ × ℝ ↦ f p.2) 2 (bivariateStdGaussian ρ) :=
  hf.comp_measurePreserving (measurePreserving_snd_bivariateStdGaussian hρ)

private lemma integral_fst_biv (ρ : ℝ) :
    ∫ p : ℝ × ℝ, p.1 ∂(bivariateStdGaussian ρ) = 0 := by
  simpa [integral_id_gaussianReal] using
    (measurePreserving_fst_bivariateStdGaussian ρ).hasLaw.integral_comp (f := id)
      memLp_id_std.aestronglyMeasurable

private lemma integral_snd_biv {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ p : ℝ × ℝ, p.2 ∂(bivariateStdGaussian ρ) = 0 := by
  simpa [integral_id_gaussianReal] using
    (measurePreserving_snd_bivariateStdGaussian hρ).hasLaw.integral_comp (f := id)
      memLp_id_std.aestronglyMeasurable

/-- **Bussgang bivariate covariance theorem**: for a standard bivariate Gaussian pair `(X, Y)` with
correlation `ρ ∈ [-1, 1]` and `h ∈ L²(N(0, 1))`, `cov[h(X), Y] = bussgangGain h * ρ`. -/
theorem bussgang_bivariate_covariance
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (bivariateStdGaussian ρ) P)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (hh : MemLp h 2 (gaussianReal 0 1)) :
    cov[fun ω ↦ h (X ω), Y; P] = bussgangGain h * ρ := by
  have hcov := hXY.covariance_eq_tsum_gaussianHermiteCoeff hρ hh memLp_id_std
  change cov[fun ω ↦ h (X ω), Y; P] = _ at hcov
  rw [hcov]
  have hterm : (fun k : ℕ ↦
      gaussianHermiteCoeff h (k + 1) * gaussianHermiteCoeff (fun y : ℝ ↦ y) (k + 1) /
        ((k + 1).factorial : ℝ) * ρ ^ (k + 1)) =
      fun k : ℕ ↦ if k = 0 then bussgangGain h * ρ else 0 := by
    ext k
    have hid_eq : (fun y : ℝ ↦ y) = fun y : ℝ ↦ Polynomial.aeval y (Polynomial.hermite 1) := by
      ext y; simp
    rw [hid_eq, gaussianHermiteCoeff_hermite 1 (k + 1)]
    by_cases hk : k = 0
    · subst hk
      simp [bussgangGain_eq_gaussianHermiteCoeff_one]
    · simp [hk]
  rw [hterm, tsum_ite_eq]

/-- **Bussgang bivariate cross-moment identity**: for a standard bivariate Gaussian pair `(X, Y)`
with correlation `ρ ∈ [-1, 1]` and `h ∈ L²(N(0, 1))`, `E[h(X) Y] = bussgangGain h * ρ`. -/
theorem bussgang_bivariate_integral_mul
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (bivariateStdGaussian ρ) P)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (hh : MemLp h 2 (gaussianReal 0 1)) :
    ∫ ω, h (X ω) * Y ω ∂P = bussgangGain h * ρ := by
  have hh1 := memLp_fst_biv ρ hh
  have h2 := memLp_snd_biv hρ memLp_id_std
  have hcomp : ∫ ω, h (X ω) * Y ω ∂P =
      ∫ p : ℝ × ℝ, h p.1 * p.2 ∂(bivariateStdGaussian ρ) :=
    hXY.integral_comp (f := fun p : ℝ × ℝ ↦ h p.1 * p.2)
      (hh1.aestronglyMeasurable.mul h2.aestronglyMeasurable)
  have hcov_eq := covariance_eq_sub hh1 h2
  simp only [Pi.mul_apply] at hcov_eq
  have hcov_val : cov[fun p : ℝ × ℝ ↦ h p.1, fun p : ℝ × ℝ ↦ p.2; bivariateStdGaussian ρ] =
      bussgangGain h * ρ := by
    simpa using bussgang_bivariate_covariance
      (X := Prod.fst) (Y := Prod.snd) HasLaw.id hρ hh
  rw [hcov_val, integral_snd_biv hρ, mul_zero, sub_zero] at hcov_eq
  rw [hcomp, ← hcov_eq]

/-- The Bussgang distortion noise `bussgangNoise h (X ω)` is uncorrelated with `Y`. -/
theorem bussgang_bivariate_noise_covariance
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (bivariateStdGaussian ρ) P)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (hh : MemLp h 2 (gaussianReal 0 1)) :
    cov[fun ω ↦ bussgangNoise h (X ω), Y; P] = 0 := by
  rw [bussgang_bivariate_covariance hXY hρ (memLp_two_bussgangNoise hh),
    bussgangGain_def, bussgang_orthogonality (memLp_id_std.integrable_mul hh), zero_mul]

/-- The cross-moment `E[bussgangNoise h (X) * Y]` vanishes for a standard bivariate Gaussian pair
`(X, Y)`. -/
theorem bussgang_bivariate_noise_integral_mul
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (bivariateStdGaussian ρ) P)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (hh : MemLp h 2 (gaussianReal 0 1)) :
    ∫ ω, bussgangNoise h (X ω) * Y ω ∂P = 0 := by
  rw [bussgang_bivariate_integral_mul hXY hρ (memLp_two_bussgangNoise hh),
    bussgangGain_def, bussgang_orthogonality (memLp_id_std.integrable_mul hh), zero_mul]

/-- `h(X)` is orthogonal to the Gaussian innovation `Y - ρ X` in `L²(P)`. -/
theorem bussgang_bivariate_residual_integral_mul
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (bivariateStdGaussian ρ) P)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (hh : MemLp h 2 (gaussianReal 0 1)) :
    ∫ ω, h (X ω) * (Y ω - ρ * X ω) ∂P = 0 := by
  have hh1 := memLp_fst_biv ρ hh
  have h1 := memLp_fst_biv ρ memLp_id_std
  have h2 := memLp_snd_biv hρ memLp_id_std
  have hres : MemLp (fun p : ℝ × ℝ ↦ p.2 - ρ * p.1) 2 (bivariateStdGaussian ρ) :=
    h2.sub (h1.const_mul ρ)
  have hcomp : ∫ ω, h (X ω) * (Y ω - ρ * X ω) ∂P =
      ∫ p : ℝ × ℝ, h p.1 * (p.2 - ρ * p.1) ∂(bivariateStdGaussian ρ) :=
    hXY.integral_comp (f := fun p : ℝ × ℝ ↦ h p.1 * (p.2 - ρ * p.1))
      (hh1.aestronglyMeasurable.mul hres.aestronglyMeasurable)
  have hfn : (fun p : ℝ × ℝ ↦ h p.1 * (p.2 - ρ * p.1)) =
      fun p : ℝ × ℝ ↦ h p.1 * p.2 - ρ * (p.1 * h p.1) := by
    ext p; ring
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ h p.1 * p.2) (bivariateStdGaussian ρ) :=
    (hh1.integrable_mul h2).congr (Eventually.of_forall fun p ↦ Pi.mul_apply _ _ p)
  have hint2 : Integrable (fun p : ℝ × ℝ ↦ p.1 * h p.1) (bivariateStdGaussian ρ) :=
    (h1.integrable_mul hh1).congr (Eventually.of_forall fun p ↦ Pi.mul_apply _ _ p)
  have h12_val : ∫ p : ℝ × ℝ, h p.1 * p.2 ∂(bivariateStdGaussian ρ) = bussgangGain h * ρ := by
    simpa using bussgang_bivariate_integral_mul
      (X := Prod.fst) (Y := Prod.snd) HasLaw.id hρ hh
  have h1h_val : ∫ p : ℝ × ℝ, p.1 * h p.1 ∂(bivariateStdGaussian ρ) = bussgangGain h := by
    have hmp := (measurePreserving_fst_bivariateStdGaussian ρ).hasLaw.integral_comp
      (f := fun x ↦ x * h x) (memLp_id_std.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    simpa [bussgangGain_def] using hmp
  rw [hcomp, hfn, integral_sub hint1 (hint2.const_mul ρ), integral_const_mul, h12_val, h1h_val]
  ring

/-- Covariance of `h(X)` with the Gaussian innovation `Y - ρ X` vanishes. -/
theorem bussgang_bivariate_residual_covariance
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (bivariateStdGaussian ρ) P)
    (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) (hh : MemLp h 2 (gaussianReal 0 1)) :
    cov[fun ω ↦ h (X ω), fun ω ↦ Y ω - ρ * X ω; P] = 0 := by
  have hh1 := memLp_fst_biv ρ hh
  have h1 := memLp_fst_biv ρ memLp_id_std
  have h2 := memLp_snd_biv hρ memLp_id_std
  have hres : MemLp (fun p : ℝ × ℝ ↦ p.2 - ρ * p.1) 2 (bivariateStdGaussian ρ) :=
    h2.sub (h1.const_mul ρ)
  have hcov_comp := hXY.covariance_fun_comp hh1.aemeasurable hres.aemeasurable
  have hEres : ∫ p : ℝ × ℝ, (p.2 - ρ * p.1) ∂(bivariateStdGaussian ρ) = 0 := by
    rw [integral_sub (h2.integrable one_le_two) ((h1.integrable one_le_two).const_mul ρ),
      integral_const_mul, integral_fst_biv ρ, integral_snd_biv hρ, mul_zero, sub_zero]
  have hmul : ∫ p : ℝ × ℝ, h p.1 * (p.2 - ρ * p.1) ∂(bivariateStdGaussian ρ) = 0 := by
    simpa using bussgang_bivariate_residual_integral_mul
      (X := Prod.fst) (Y := Prod.snd) HasLaw.id hρ hh
  have hcov_sub := covariance_eq_sub hh1 hres
  simp only [Pi.mul_apply] at hcov_sub
  change cov[fun ω ↦ h (X ω), fun ω ↦ Y ω - ρ * X ω; P] = 0
  rw [hcov_comp, hcov_sub, hmul, hEres, mul_zero, sub_zero]

end BivariateBussgang

end ProbabilityTheory

end
