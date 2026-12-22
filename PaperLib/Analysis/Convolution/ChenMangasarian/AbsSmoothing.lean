module

public import PaperLib.Analysis.Convolution.ChenMangasarian.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Symmetric Chen–Mangasarian Absolute-Value Smoothing and Single-Crossing Order

This module develops the symmetric Chen–Mangasarian calculus for $\phi_\rho(\mu, x)$ and
single-crossing stochastic dominance order:

1. **Symmetric identities and absolute-value smoothing calculus**: half-mass and zero-mean
   identities, sharp `BoxProjection.IsMaxZeroSmoothingWith` constant $\kappa(\rho) / 2$,
   decomposition $\phi_\rho(\mu, x) = \widehat{\phi}_\rho(\mu, x) + \widehat{\phi}_\rho(\mu, -x)$,
   evenness, strict positivity, uniform approximation $0 \le \phi_\rho(\mu, x) - |x| \le
   \kappa(\rho)\mu$, derivative formula $\partial_x \phi_\rho(\mu, x) = 2\,\mathrm{sign}(x)
   \int_0^{|x|/\mu} \rho(s)\,\mathrm{d}s$ with range bounds `[-1, 1]` and `(-1, 1)`, $C^1$/$C^2$
   regularity, second derivative formulas, gradient-consistency and kernel-concentration limits,
   and an FTC uniqueness characterization for even smooth functions matching the origin value and
   positive-half-line derivative of `cmAbsSmooth ρ μ`.
2. **Single-crossing dominance and smoothing order**: CDF dominance on $[0, \infty)$ induced by
   a single crossing threshold $s_0 \ge 0$ and the resulting pointwise ordering of `cmAbsSmooth`
   and first moments.
3. **Symmetric and dominance witnesses**: `unitTentKernel`, `wideBoxKernel`,
   `isSymmetricSmoothingDensity_unitTentKernel`, `isSymmetricSmoothingDensity_wideBoxKernel`, and
   `cmAbsSmooth_unitTentKernel_le_wideBoxKernel`.

## Main declarations

- `MeasureTheory.cmAbsSmooth_zero`,
  `MeasureTheory.IsSymmetricSmoothingDensity.isMaxZeroSmoothingWith_cmPlusSmooth`,
  `MeasureTheory.IsSymmetricSmoothingDensity.cmAbsSmooth_eq_add`,
  `MeasureTheory.IsSymmetricSmoothingDensity.cmAbsSmooth_neg`,
  `MeasureTheory.IsSymmetricSmoothingDensity.cmAbsSmooth_sub_abs_mem_Icc`,
  `MeasureTheory.IsSymmetricSmoothingDensity.cmAbsSmooth_pos`,
  `MeasureTheory.IsSymmetricSmoothingDensity.hasDerivAt_cmAbsSmooth`,
  `MeasureTheory.IsSymmetricSmoothingDensity.deriv_cmAbsSmooth_eq`,
  `MeasureTheory.IsSymmetricSmoothingDensity.deriv_cmAbsSmooth_zero`,
  `MeasureTheory.IsSymmetricSmoothingDensity.abs_deriv_cmAbsSmooth_le_one`,
  `MeasureTheory.IsSymmetricSmoothingDensity.abs_deriv_cmAbsSmooth_lt_one`,
  `MeasureTheory.IsSymmetricSmoothingDensity.contDiff_one_cmAbsSmooth`,
  `MeasureTheory.IsSymmetricSmoothingDensity.convexOn_cmAbsSmooth`,
  `MeasureTheory.IsSymmetricSmoothingDensity.hasDerivAt_deriv_cmAbsSmooth`,
  `MeasureTheory.IsSymmetricSmoothingDensity.iteratedDeriv_two_cmAbsSmooth`,
  `MeasureTheory.IsSymmetricSmoothingDensity.iteratedDeriv_two_cmAbsSmooth_of_continuousOn`,
  `MeasureTheory.IsSymmetricSmoothingDensity.contDiff_two_cmAbsSmooth`,
  `MeasureTheory.IsSymmetricSmoothingDensity.tendsto_cmAbsSmooth`,
  `MeasureTheory.IsSymmetricSmoothingDensity.tendsto_deriv_cmAbsSmooth_of_ne_zero`,
  `MeasureTheory.IsSymmetricSmoothingDensity.tendsto_iteratedDeriv_two_cmAbsSmooth_of_ne_zero`,
  `MeasureTheory.IsSymmetricSmoothingDensity.cmAbsSmooth_eq_of_hasDerivAt`.
- `MeasureTheory.IsSymmetricSmoothingDensity.setIntegral_Icc_le_of_singleCrossing`,
  `MeasureTheory.IsSymmetricSmoothingDensity.cmAbsSmooth_le_of_setIntegral_Icc_le`,
  `MeasureTheory.IsSymmetricSmoothingDensity.cmFirstMoment_le_of_setIntegral_Icc_le`,
  `MeasureTheory.IsSymmetricSmoothingDensity.cmAbsSmooth_le_of_singleCrossing`,
  `MeasureTheory.IsSymmetricSmoothingDensity.cmFirstMoment_le_of_singleCrossing`.
- `MeasureTheory.unitTentKernel`, `MeasureTheory.wideBoxKernel`,
  `MeasureTheory.isSymmetricSmoothingDensity_unitTentKernel`,
  `MeasureTheory.isSymmetricSmoothingDensity_wideBoxKernel`,
  `MeasureTheory.cmAbsSmooth_unitTentKernel_le_wideBoxKernel`.

## References

* Jan Harold Alcantara, Chieu Thanh Nguyen, Takayuki Okuno, Akiko Takeda, Jein-Shan Chen,
  *Unified Smoothing Approach for Best Hyperparameter Selection Problem Using a Bilevel
  Optimization Strategy*, arXiv:2110.12630 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Set Topology

/-! ### Section 1: Symmetric Densities and Absolute-Value Smoothing -/

section SymmetricCalculus

/-- Origin value $\phi_\rho(\mu, 0) = \kappa(\rho)\,\mu$ for any kernel $\rho$ and $\mu > 0$. -/
theorem cmAbsSmooth_zero (ρ : ℝ → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    cmAbsSmooth ρ μ 0 = cmFirstMoment ρ * μ := by
  rw [cmAbsSmooth_apply, cmFirstMoment_apply]
  have hcongr : (fun t : ℝ ↦ |0 - t| * cmRescaledKernel ρ μ t) =
      fun t : ℝ ↦ (fun s : ℝ ↦ |s| * ρ s) (t / μ) := by
    ext t; dsimp only; rw [zero_sub, abs_neg, cmRescaledKernel_apply, abs_div, abs_of_pos hμ]; ring
  rw [hcongr, Measure.integral_comp_div (fun s ↦ |s| * ρ s) μ, smul_eq_mul, abs_of_pos hμ,
    mul_comm]

namespace IsSymmetricSmoothingDensity
variable {ρ : ℝ → ℝ}
/-- Half-mass identity $\int_{(-\infty, 0]} \rho(x)\,\mathrm{d}x = 1/2$ for symmetric
densities. -/
theorem integral_Iic_zero (hρ : IsSymmetricSmoothingDensity ρ) :
    ∫ x in Iic (0 : ℝ), ρ x = 1 / 2 := by
  have heq : ∫ x in Iic (0 : ℝ), ρ x = ∫ x in Ioi (0 : ℝ), ρ x := by
    simpa only [neg_zero, hρ.neg_eq] using integral_comp_neg_Iic (0 : ℝ) ρ
  have hsum : (∫ x in Iic (0 : ℝ), ρ x) + (∫ x in Ioi (0 : ℝ), ρ x) = 1 := by
    rw [intervalIntegral.integral_Iic_add_Ioi hρ.isFirstMomentDensity.integrable.integrableOn
      hρ.isFirstMomentDensity.integrable.integrableOn, hρ.isFirstMomentDensity.integral_eq_one]
  linarith

/-- Half-mass identity $\int_{[0, \infty)} \rho(x)\,\mathrm{d}x = 1/2$ for symmetric
densities. -/
theorem integral_Ici_zero (hρ : IsSymmetricSmoothingDensity ρ) :
    ∫ x in Ici (0 : ℝ), ρ x = 1 / 2 := by
  rw [integral_Ici_eq_integral_Ioi]
  have hsum : (∫ x in Iic (0 : ℝ), ρ x) + (∫ x in Ioi (0 : ℝ), ρ x) = 1 := by
    rw [intervalIntegral.integral_Iic_add_Ioi hρ.isFirstMomentDensity.integrable.integrableOn
      hρ.isFirstMomentDensity.integrable.integrableOn, hρ.isFirstMomentDensity.integral_eq_one]
  linarith [hρ.integral_Iic_zero]

/-- Zero-mean identity $\int_{\mathbb{R}} x\,\rho(x)\,\mathrm{d}x = 0$ for symmetric
densities. -/
theorem integral_id_mul (hρ : IsSymmetricSmoothingDensity ρ) : ∫ x : ℝ, x * ρ x = 0 := by
  have hcomp := integral_comp_neg_Iic (0 : ℝ) (fun x : ℝ ↦ x * ρ x)
  have hneg : ∫ x in Iic (0 : ℝ), (-x) * ρ (-x) = -(∫ x in Iic (0 : ℝ), x * ρ x) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Iic fun x _ ↦ by rw [hρ.neg_eq, neg_mul]
  rw [neg_zero, hneg] at hcomp
  have hsum := intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
    hρ.isFirstMomentDensity.integrable_id_mul.integrableOn
    hρ.isFirstMomentDensity.integrable_id_mul.integrableOn
  linarith

/-- Exact half-moment identity $D_1(\rho) = \kappa(\rho) / 2$ for symmetric densities. -/
theorem cmLowerMoment_eq (hρ : IsSymmetricSmoothingDensity ρ) :
    cmLowerMoment ρ = cmFirstMoment ρ / 2 := by
  have heq : cmLowerMoment ρ = ∫ x in Ioi (0 : ℝ), |x| * ρ x := by
    rw [cmLowerMoment_apply]
    simpa only [neg_zero, abs_neg, hρ.neg_eq] using
      integral_comp_neg_Iic (0 : ℝ) (fun x : ℝ ↦ |x| * ρ x)
  have hsum : (∫ x in Iic (0 : ℝ), |x| * ρ x) + (∫ x in Ioi (0 : ℝ), |x| * ρ x) =
      ∫ x : ℝ, |x| * ρ x :=
    intervalIntegral.integral_Iic_add_Ioi
      hρ.isFirstMomentDensity.integrable_abs_mul.integrableOn
      hρ.isFirstMomentDensity.integrable_abs_mul.integrableOn
  rw [← cmLowerMoment_apply, ← cmFirstMoment_apply] at hsum
  linarith

/-- Strict positivity $D_1(\rho) > 0$ for symmetric smoothing densities. -/
theorem cmLowerMoment_pos (hρ : IsSymmetricSmoothingDensity ρ) : 0 < cmLowerMoment ρ := by
  rw [hρ.cmLowerMoment_eq]; exact half_pos hρ.isFirstMomentDensity.cmFirstMoment_pos

/-- Vanishing positive mean excess $D_2(\rho) = 0$ for symmetric densities. -/
theorem cmPosMeanExcess_eq_zero (hρ : IsSymmetricSmoothingDensity ρ) : cmPosMeanExcess ρ = 0 := by
  rw [cmPosMeanExcess_apply, hρ.integral_id_mul, max_self]

/-- Tight one-sided uniform error bound for symmetric densities:
$0 \le \widehat{\phi}_\rho(\mu, x) - \max(x, 0) \le \frac{\kappa(\rho)}{2}\,\mu$. -/
theorem cmPlusSmooth_sub_max_mem_Icc (hρ : IsSymmetricSmoothingDensity ρ) {μ : ℝ} (hμ : 0 < μ)
    (x : ℝ) :
    cmPlusSmooth ρ μ x - max x 0 ∈ Icc (0 : ℝ) (cmFirstMoment ρ / 2 * μ) := by
  have hmem := hρ.isFirstMomentDensity.cmPlusSmooth_sub_max_mem_Icc hμ x
  rwa [hρ.cmPosMeanExcess_eq_zero, neg_zero, zero_mul, hρ.cmLowerMoment_eq] at hmem

/-- Sharp `BoxProjection.IsMaxZeroSmoothingWith` constant $\kappa(\rho) / 2$ for symmetric
smoothing densities. -/
theorem isMaxZeroSmoothingWith_cmPlusSmooth (hρ : IsSymmetricSmoothingDensity ρ) :
    BoxProjection.IsMaxZeroSmoothingWith (fun t μ ↦ cmPlusSmooth ρ μ t)
      (cmFirstMoment ρ / 2) := by
  have hbase := hρ.isFirstMomentDensity.isMaxZeroSmoothingWith_cmPlusSmooth
  have hκ := half_pos hρ.isFirstMomentDensity.cmFirstMoment_pos
  refine ⟨hκ, hbase.2.1, fun t μ hμ ↦ ?_, hbase.2.2.2⟩
  have hmem := hρ.cmPlusSmooth_sub_max_mem_Icc hμ t
  exact abs_le.mpr ⟨by linarith [hmem.1, mul_nonneg hκ.le hμ.le], hmem.2⟩

/-- Decomposition $\phi_\rho(\mu, x) = \widehat{\phi}_\rho(\mu, x) +
\widehat{\phi}_\rho(\mu, -x)$ for symmetric smoothing densities. -/
theorem cmAbsSmooth_eq_add (hρ : IsSymmetricSmoothingDensity ρ) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmAbsSmooth ρ μ x = cmPlusSmooth ρ μ x + cmPlusSmooth ρ μ (-x) := by
  have hker_even : ∀ t : ℝ, cmRescaledKernel ρ μ (-t) = cmRescaledKernel ρ μ t := fun t ↦ by
    simp only [cmRescaledKernel_apply, neg_div, hρ.neg_eq]
  have hint_pos : ∀ z : ℝ,
      Integrable (fun t : ℝ ↦ max (z - t) 0 * cmRescaledKernel ρ μ t) volume := fun z ↦ by
    refine (hρ.isFirstMomentDensity.integrable_abs_sub_mul_cmRescaledKernel hμ z).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (hρ.isFirstMomentDensity.integrable_cmRescaledKernel hμ).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    have hnn := hρ.isFirstMomentDensity.cmRescaledKernel_nonneg hμ t
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _), abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) hnn
  have hsplit : (fun t : ℝ ↦ |x - t| * cmRescaledKernel ρ μ t) =
      fun t : ℝ ↦ max (x - t) 0 * cmRescaledKernel ρ μ t +
        max (-x - (-t)) 0 * cmRescaledKernel ρ μ (-t) := by
    ext t; rw [hker_even t, ← add_mul]; congr 1
    rcases le_or_gt 0 (x - t) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith), add_zero]
    · rw [abs_of_neg h, max_eq_right h.le, max_eq_left (by linarith), zero_add]; ring
  rw [cmAbsSmooth_apply, hsplit, integral_add (hint_pos x), cmPlusSmooth_eq_integral_max,
    cmPlusSmooth_eq_integral_max]
  · congr 1
    simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] using
      Measure.integral_comp_mul_left (fun u : ℝ ↦ max (-x - u) 0 * cmRescaledKernel ρ μ u) (-1)
  · have hcomp : (fun t : ℝ ↦ max (-x - (-t)) 0 * cmRescaledKernel ρ μ (-t)) =
        fun t ↦ (fun u : ℝ ↦ max (-x - u) 0 * cmRescaledKernel ρ μ u) ((-1) * t) := by
      ext t; simp
    rw [hcomp]
    exact (hint_pos (-x)).comp_mul_left' (by norm_num)

/-- Evenness $\phi_\rho(\mu, -x) = \phi_\rho(\mu, x)$ for symmetric smoothing densities. -/
theorem cmAbsSmooth_neg (hρ : IsSymmetricSmoothingDensity ρ) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmAbsSmooth ρ μ (-x) = cmAbsSmooth ρ μ x := by
  rw [hρ.cmAbsSmooth_eq_add hμ (-x), hρ.cmAbsSmooth_eq_add hμ x, neg_neg, add_comm]

/-- Two-sided uniform approximation bound for $\phi_\rho(\mu, x)$:
$0 \le \phi_\rho(\mu, x) - |x| \le \kappa(\rho)\,\mu$. -/
theorem cmAbsSmooth_sub_abs_mem_Icc (hρ : IsSymmetricSmoothingDensity ρ) {μ : ℝ} (hμ : 0 < μ)
    (x : ℝ) :
    cmAbsSmooth ρ μ x - |x| ∈ Icc (0 : ℝ) (cmFirstMoment ρ * μ) := by
  have h1 := hρ.cmPlusSmooth_sub_max_mem_Icc hμ x
  have h2 := hρ.cmPlusSmooth_sub_max_mem_Icc hμ (-x)
  have habs : |x| = max x 0 + max (-x) 0 := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero]
    · rw [abs_of_neg hx, max_eq_right hx.le, max_eq_left (neg_pos.mpr hx).le, zero_add]
  rw [hρ.cmAbsSmooth_eq_add hμ x, habs]
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- Strict positivity $\phi_\rho(\mu, x) > 0$ for all $x \in \mathbb{R}$ and $\mu > 0$. -/
theorem cmAbsSmooth_pos (hρ : IsSymmetricSmoothingDensity ρ) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    0 < cmAbsSmooth ρ μ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [cmAbsSmooth_zero ρ hμ]; exact mul_pos hρ.isFirstMomentDensity.cmFirstMoment_pos hμ
  · exact (abs_pos.mpr hx).trans_le (sub_nonneg.mp (hρ.cmAbsSmooth_sub_abs_mem_Icc hμ x).1)

private lemma hasDerivAt_cmAbsSmooth_sub (hρ : IsSymmetricSmoothingDensity ρ) {μ : ℝ} (hμ : 0 < μ)
    (x : ℝ) :
    HasDerivAt (cmAbsSmooth ρ μ)
      (deriv (cmPlusSmooth ρ μ) x - deriv (cmPlusSmooth ρ μ) (-x)) x := by
  have h1 := hρ.isFirstMomentDensity.hasDerivAt_cmPlusSmooth_div hμ x
  have h2 := (hρ.isFirstMomentDensity.hasDerivAt_cmPlusSmooth_div hμ (-x)).comp x
    (hasDerivAt_neg x)
  dsimp only [Function.comp_def] at h2
  refine (h1.fun_add h2).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ hρ.cmAbsSmooth_eq_add hμ y) |>.congr_deriv ?_
  rw [hρ.isFirstMomentDensity.deriv_cmPlusSmooth_eq_div hμ x,
    hρ.isFirstMomentDensity.deriv_cmPlusSmooth_eq_div hμ (-x)]
  ring

/-- Derivative of $\phi_\rho(\mu, \cdot)$:
$\partial_x \phi_\rho(\mu, x) = 2\,\mathrm{sign}(x)\int_0^{|x|/\mu} \rho(s)\,\mathrm{d}s$. -/
theorem hasDerivAt_cmAbsSmooth (hρ : IsSymmetricSmoothingDensity ρ) {μ : ℝ} (hμ : 0 < μ)
    (x : ℝ) :
    HasDerivAt (cmAbsSmooth ρ μ) (2 * Real.sign x * ∫ s in Icc (0 : ℝ) (|x| / μ), ρ s) x := by
  refine (hρ.hasDerivAt_cmAbsSmooth_sub hμ x).congr_deriv ?_
  rw [hρ.isFirstMomentDensity.deriv_cmPlusSmooth_eq_div hμ x,
    hρ.isFirstMomentDensity.deriv_cmPlusSmooth_eq_div hμ (-x), neg_div]
  have hsym_cdf : ∀ a : ℝ, ∫ s in Iic (-a), ρ s = 1 - ∫ s in Iic a, ρ s := fun a ↦ by
    have hcomp := integral_comp_neg_Iic (-a) ρ
    simp only [neg_neg, hρ.neg_eq] at hcomp
    have hsum : (∫ s in Iic a, ρ s) + (∫ s in Ioi a, ρ s) = 1 := by
      rw [intervalIntegral.integral_Iic_add_Ioi hρ.isFirstMomentDensity.integrable.integrableOn
        hρ.isFirstMomentDensity.integrable.integrableOn, hρ.isFirstMomentDensity.integral_eq_one]
    linarith [hcomp, hsum]
  have hdiff_Icc : ∀ {a : ℝ}, 0 ≤ a →
      (∫ s in Iic a, ρ s) - ∫ s in Iic (-a), ρ s = 2 * ∫ s in Icc (0 : ℝ) a, ρ s := fun {a} ha ↦ by
    rw [hsym_cdf a]
    have hsplit : (∫ s in Iic (0 : ℝ), ρ s) + (∫ s in Ioc (0 : ℝ) a, ρ s) =
        ∫ s in Iic a, ρ s := by
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hρ.isFirstMomentDensity.integrable.integrableOn
        hρ.isFirstMomentDensity.integrable.integrableOn, Iic_union_Ioc_eq_Iic ha]
    rw [hρ.integral_Iic_zero] at hsplit
    rw [integral_Icc_eq_integral_Ioc]
    linarith
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx, abs_of_neg hx, neg_div]
    have hpos_val := hdiff_Icc (div_nonneg (neg_nonneg.mpr hx.le) hμ.le)
    rw [neg_div, neg_neg] at hpos_val
    linarith
  · simp [Real.sign_zero]
  · rw [Real.sign_of_pos hx, abs_of_pos hx, mul_one]
    exact hdiff_Icc (div_nonneg hx.le hμ.le)

/-- Closed-form `deriv` of $\phi_\rho(\mu, \cdot)$. -/
theorem deriv_cmAbsSmooth_eq (hρ : IsSymmetricSmoothingDensity ρ) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    deriv (cmAbsSmooth ρ μ) x = 2 * Real.sign x * ∫ s in Icc (0 : ℝ) (|x| / μ), ρ s :=
  (hρ.hasDerivAt_cmAbsSmooth hμ x).deriv

/-- Vanishing of the derivative at $0$: $\partial_x \phi_\rho(\mu, 0) = 0$. -/
theorem deriv_cmAbsSmooth_zero (hρ : IsSymmetricSmoothingDensity ρ) {μ : ℝ} (hμ : 0 < μ) :
    deriv (cmAbsSmooth ρ μ) 0 = 0 := by
  rw [hρ.deriv_cmAbsSmooth_eq hμ 0, Real.sign_zero, mul_zero, zero_mul]

/-- Range bound $\partial_x \phi_\rho(\mu, x) \in [-1, 1]$ for symmetric smoothing densities. -/
theorem deriv_cmAbsSmooth_mem_Icc (hρ : IsSymmetricSmoothingDensity ρ) {μ : ℝ} (hμ : 0 < μ)
    (x : ℝ) :
    deriv (cmAbsSmooth ρ μ) x ∈ Icc (-1 : ℝ) 1 := by
  rw [hρ.deriv_cmAbsSmooth_eq hμ x]
  have hint_nn : 0 ≤ ∫ s in Icc (0 : ℝ) (|x| / μ), ρ s :=
    setIntegral_nonneg measurableSet_Icc fun s _ ↦ hρ.isFirstMomentDensity.nonneg s
  have hint_le : ∫ s in Icc (0 : ℝ) (|x| / μ), ρ s ≤ 1 / 2 := by
    calc ∫ s in Icc (0 : ℝ) (|x| / μ), ρ s ≤ ∫ s in Ici (0 : ℝ), ρ s :=
          setIntegral_mono_set hρ.isFirstMomentDensity.integrable.integrableOn
            (Eventually.of_forall hρ.isFirstMomentDensity.nonneg)
            (Eventually.of_forall fun _ hs ↦ hs.1)
      _ = 1 / 2 := hρ.integral_Ici_zero
  rcases Real.sign_apply_eq x with hs | hs | hs <;> rw [hs] <;> constructor <;> linarith

/-- Absolute derivative bound $|\partial_x \phi_\rho(\mu, x)| \le 1$ for symmetric smoothing
densities. -/
theorem abs_deriv_cmAbsSmooth_le_one (hρ : IsSymmetricSmoothingDensity ρ) {μ : ℝ} (hμ : 0 < μ)
    (x : ℝ) :
    |deriv (cmAbsSmooth ρ μ) x| ≤ 1 :=
  abs_le.mpr (hρ.deriv_cmAbsSmooth_mem_Icc hμ x)

/-- Strict absolute derivative bound $|\partial_x \phi_\rho(\mu, x)| < 1$ when $\rho > 0$
everywhere. -/
theorem abs_deriv_cmAbsSmooth_lt_one (hρ : IsSymmetricSmoothingDensity ρ)
    (hpos : ∀ s : ℝ, 0 < ρ s) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    |deriv (cmAbsSmooth ρ μ) x| < 1 := by
  rw [hρ.deriv_cmAbsSmooth_eq hμ x, abs_mul, abs_mul, abs_of_pos two_pos]
  have hint_nn : 0 ≤ ∫ s in Icc (0 : ℝ) (|x| / μ), ρ s :=
    setIntegral_nonneg measurableSet_Icc fun s _ ↦ (hpos s).le
  have hint_lt : ∫ s in Icc (0 : ℝ) (|x| / μ), ρ s < 1 / 2 := by
    have hsplit : (∫ s in Icc (0 : ℝ) (|x| / μ), ρ s) + ∫ s in Ioi (|x| / μ), ρ s = 1 / 2 := by
      rw [← setIntegral_union (Disjoint.mono_left Icc_subset_Iic_self (Iic_disjoint_Ioi le_rfl))
        measurableSet_Ioi hρ.isFirstMomentDensity.integrable.integrableOn
        hρ.isFirstMomentDensity.integrable.integrableOn,
        Icc_union_Ioi_eq_Ici (div_nonneg (abs_nonneg x) hμ.le), hρ.integral_Ici_zero]
    have htail_pos : 0 < ∫ s in Ioi (|x| / μ), ρ s := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun s ↦ (hpos s).le) hρ.isFirstMomentDensity.integrable.integrableOn]
      have hsupp : Function.support ρ ∩ Ioi (|x| / μ) = Ioi (|x| / μ) := by
        ext s; simp [(hpos s).ne']
      rw [hsupp, Real.volume_Ioi]
      exact bot_lt_top
    linarith
  have hmul_lt : 2 * |∫ s in Icc (0 : ℝ) (|x| / μ), ρ s| < 1 := by
    rw [abs_of_nonneg hint_nn]; linarith
  have hsign : |Real.sign x| ≤ 1 := by
    rcases Real.sign_apply_eq x with hs | hs | hs <;> rw [hs] <;> norm_num
  calc 2 * |Real.sign x| * |∫ s in Icc (0 : ℝ) (|x| / μ), ρ s|
      = |Real.sign x| * (2 * |∫ s in Icc (0 : ℝ) (|x| / μ), ρ s|) := by ring
    _ ≤ 1 * (2 * |∫ s in Icc (0 : ℝ) (|x| / μ), ρ s|) :=
        mul_le_mul_of_nonneg_right hsign (by positivity)
    _ < 1 := by linarith

/-- Global $C^1$ regularity of $x \mapsto \phi_\rho(\mu, x)$ for $\mu > 0$. -/
theorem contDiff_one_cmAbsSmooth (hρ : IsSymmetricSmoothingDensity ρ) {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ 1 (cmAbsSmooth ρ μ) := by
  have heq : cmAbsSmooth ρ μ = fun x : ℝ ↦ cmPlusSmooth ρ μ x + cmPlusSmooth ρ μ (-x) :=
    funext fun x ↦ hρ.cmAbsSmooth_eq_add hμ x
  rw [heq]
  exact (hρ.isFirstMomentDensity.contDiff_one_cmPlusSmooth hμ).add
    ((hρ.isFirstMomentDensity.contDiff_one_cmPlusSmooth hμ).comp contDiff_neg)

/-- Global convexity of $x \mapsto \phi_\rho(\mu, x)$ on $\mathbb{R}$ for $\mu > 0$. -/
theorem convexOn_cmAbsSmooth (hρ : IsSymmetricSmoothingDensity ρ) {μ : ℝ} (hμ : 0 < μ) :
    ConvexOn ℝ univ (cmAbsSmooth ρ μ) := by
  have heq : cmAbsSmooth ρ μ = fun x : ℝ ↦ cmPlusSmooth ρ μ x + cmPlusSmooth ρ μ (-x) :=
    funext fun x ↦ hρ.cmAbsSmooth_eq_add hμ x
  rw [heq]
  exact (hρ.isFirstMomentDensity.convexOn_cmPlusSmooth hμ).add
    ((hρ.isFirstMomentDensity.convexOn_cmPlusSmooth hμ).comp_linearMap (-LinearMap.id))

/-- Second derivative of $\phi_\rho(\mu, \cdot)$ at a continuity point $x_0 / \mu$ of $\rho$:
$\partial_{xx} \phi_\rho(\mu, x_0) = 2\,\rho_\mu(x_0)$. -/
theorem hasDerivAt_deriv_cmAbsSmooth (hρ : IsSymmetricSmoothingDensity ρ) {μ : ℝ} (hμ : 0 < μ)
    {x₀ : ℝ} (hcont : ContinuousAt ρ (x₀ / μ)) :
    HasDerivAt (deriv (cmAbsSmooth ρ μ)) (2 * cmRescaledKernel ρ μ x₀) x₀ := by
  have hneg_cont : ContinuousAt ρ (-x₀ / μ) := by
    have heq : (fun s : ℝ ↦ ρ (-s)) = ρ := funext fun s ↦ hρ.neg_eq s
    have hcont' : ContinuousAt ρ (-(-(x₀ / μ))) := by rwa [neg_neg]
    have hcomp := hcont'.comp (f := fun s : ℝ ↦ -s) (continuous_neg.continuousAt (x := -(x₀ / μ)))
    change ContinuousAt (fun s ↦ ρ (-s)) (-(x₀ / μ)) at hcomp
    rw [heq, ← neg_div] at hcomp
    exact hcomp
  have hd1 := hρ.isFirstMomentDensity.hasDerivAt_deriv_cmPlusSmooth hμ hcont
  have hd2 := (hρ.isFirstMomentDensity.hasDerivAt_deriv_cmPlusSmooth hμ hneg_cont).comp x₀
    (hasDerivAt_neg x₀)
  dsimp only [Function.comp_def] at hd2
  have hderiv_eq : deriv (cmAbsSmooth ρ μ) =
      fun x : ℝ ↦ deriv (cmPlusSmooth ρ μ) x - deriv (cmPlusSmooth ρ μ) (-x) :=
    funext fun x ↦ (hρ.hasDerivAt_cmAbsSmooth_sub hμ x).deriv
  have hker_neg : cmRescaledKernel ρ μ (-x₀) = cmRescaledKernel ρ μ x₀ := by
    rw [cmRescaledKernel_apply, cmRescaledKernel_apply, neg_div, hρ.neg_eq]
  rw [hderiv_eq]
  convert hd1.fun_sub hd2 using 1
  rw [hker_neg]; ring

/-- Second iterated derivative formula $\partial_{xx} \phi_\rho(\mu, x_0) = 2\,\rho_\mu(x_0)$ at
a continuity point $x_0 / \mu$ of $\rho$. -/
theorem iteratedDeriv_two_cmAbsSmooth (hρ : IsSymmetricSmoothingDensity ρ) {μ : ℝ} (hμ : 0 < μ)
    {x₀ : ℝ} (hcont : ContinuousAt ρ (x₀ / μ)) :
    iteratedDeriv 2 (cmAbsSmooth ρ μ) x₀ = 2 * cmRescaledKernel ρ μ x₀ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hρ.hasDerivAt_deriv_cmAbsSmooth hμ hcont).deriv

/-- Continuity of a symmetric smoothing density on $[0, \infty)$ extends to global continuity
on $\mathbb{R}$. -/
theorem continuous_of_continuousOn_Ici (hρ : IsSymmetricSmoothingDensity ρ)
    (hcont : ContinuousOn ρ (Ici 0)) : Continuous ρ := by
  have heq : ρ = fun x : ℝ ↦ ρ |x| := funext fun x ↦ by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, hρ.neg_eq]
  rw [heq]
  exact hcont.comp_continuous continuous_abs fun x ↦ abs_nonneg x

/-- Global second derivative formula $\partial_{xx} \phi_\rho(\mu, x) = \frac{2}{\mu}\,\rho(x/\mu)$
for densities continuous on $[0, \infty)$. -/
theorem iteratedDeriv_two_cmAbsSmooth_of_continuousOn (hρ : IsSymmetricSmoothingDensity ρ)
    (hcont : ContinuousOn ρ (Ici 0)) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    iteratedDeriv 2 (cmAbsSmooth ρ μ) x = (2 / μ) * ρ (x / μ) := by
  have hglobal : Continuous ρ := hρ.continuous_of_continuousOn_Ici hcont
  rw [hρ.iteratedDeriv_two_cmAbsSmooth hμ hglobal.continuousAt, cmRescaledKernel_apply]
  ring

/-- Global $C^2$ regularity of $x \mapsto \phi_\rho(\mu, x)$ whenever $\rho$ is continuous on
$[0, \infty)$. -/
theorem contDiff_two_cmAbsSmooth (hρ : IsSymmetricSmoothingDensity ρ)
    (hcont : ContinuousOn ρ (Ici 0)) {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ 2 (cmAbsSmooth ρ μ) := by
  have hglobal : Continuous ρ := hρ.continuous_of_continuousOn_Ici hcont
  have heq : cmAbsSmooth ρ μ = fun x : ℝ ↦ cmPlusSmooth ρ μ x + cmPlusSmooth ρ μ (-x) :=
    funext fun x ↦ hρ.cmAbsSmooth_eq_add hμ x
  rw [heq]
  exact (hρ.isFirstMomentDensity.contDiff_two_cmPlusSmooth hglobal hμ).add
    ((hρ.isFirstMomentDensity.contDiff_two_cmPlusSmooth hglobal hμ).comp contDiff_neg)

/-- FTC uniqueness characterization of `cmAbsSmooth ρ μ`: any even function `g` continuous on
`[0, ∞)` satisfying `g 0 = cmFirstMoment ρ * μ` and
`HasDerivAt g (2 * ∫ s in Icc 0 (x / μ), ρ s) x` for all `x > 0` coincides everywhere with
`cmAbsSmooth ρ μ`. -/
theorem cmAbsSmooth_eq_of_hasDerivAt (hρ : IsSymmetricSmoothingDensity ρ) {μ : ℝ} (hμ : 0 < μ)
    {g : ℝ → ℝ} (heven : ∀ x : ℝ, g (-x) = g x) (hg0 : g 0 = cmFirstMoment ρ * μ)
    (hcont : ContinuousOn g (Ici 0))
    (hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (2 * ∫ s in Icc (0 : ℝ) (x / μ), ρ s) x) :
    ∀ x : ℝ, cmAbsSmooth ρ μ x = g x := by
  have hdiff_pos : ∀ x : ℝ, 0 < x → cmAbsSmooth ρ μ x = g x := fun x hx ↦ by
    let Δ : ℝ → ℝ := fun t ↦ cmAbsSmooth ρ μ t - g t
    have hΔ_cont : ContinuousOn Δ (Ici 0) :=
      (hρ.contDiff_one_cmAbsSmooth hμ).continuous.continuousOn.sub hcont
    have hΔ_const : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → Δ a = Δ b := fun {a b} ha hab ↦ by
      have hderiv_zero : ∀ t ∈ Ico a b, HasDerivWithinAt Δ 0 (Ici t) t := fun t ht ↦ by
        have ht0 : 0 < t := ha.trans_le ht.1
        have hd1 := hρ.hasDerivAt_cmAbsSmooth hμ t
        have hd2 := hderiv t ht0
        rw [Real.sign_of_pos ht0, mul_one, abs_of_pos ht0] at hd1
        simpa only [sub_self] using (hd1.fun_sub hd2).hasDerivWithinAt
      exact (constant_of_has_deriv_right_zero (hΔ_cont.mono (Icc_subset_Ici_self.trans
        (Ici_subset_Ici.mpr ha.le))) hderiv_zero b ⟨hab, le_rfl⟩).symm
    have hΔ_at0 : Tendsto Δ (𝓝[>] (0 : ℝ)) (𝓝 (Δ 0)) :=
      (hΔ_cont (0 : ℝ) (le_rfl : (0 : ℝ) ∈ Ici 0)).tendsto.mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hΔ_atx : Tendsto (fun t : ℝ ↦ Δ t) (𝓝[>] (0 : ℝ)) (𝓝 (Δ x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx] with t ht
      exact (hΔ_const ht.1 ht.2.le).symm
    have hΔx_eq : Δ x = Δ 0 := tendsto_nhds_unique hΔ_atx hΔ_at0
    have hΔ0 : Δ 0 = 0 := by dsimp only [Δ]; rw [cmAbsSmooth_zero ρ hμ, hg0, sub_self]
    linarith [hΔx_eq, hΔ0]
  have hdiff_nonneg : ∀ x : ℝ, 0 ≤ x → cmAbsSmooth ρ μ x = g x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · rw [cmAbsSmooth_zero ρ hμ, hg0]
    · exact hdiff_pos x hx_pos
  intro x
  rcases le_or_gt 0 x with hx | hx
  · exact hdiff_nonneg x hx
  · rw [← hρ.cmAbsSmooth_neg hμ x, ← heven x]
    exact hdiff_nonneg (-x) (neg_nonneg.mpr hx.le)

/-- Convergence $\phi_\rho(\mu_k, x_k) \to |x|$ whenever $x_k \to x$ and $\mu_k \to 0^+$. -/
theorem tendsto_cmAbsSmooth (hρ : IsSymmetricSmoothingDensity ρ) {ι : Type*} {l : Filter ι}
    {xk μk : ι → ℝ} {x : ℝ} (hxk : Tendsto xk l (𝓝 x))
    (hμ_pos : ∀ᶠ k in l, 0 < μk k) (hμk : Tendsto μk l (𝓝 0)) :
    Tendsto (fun k ↦ cmAbsSmooth ρ (μk k) (xk k)) l (𝓝 |x|) := by
  have habs := continuous_abs.continuousAt.tendsto.comp hxk
  have hdiff : Tendsto (fun k ↦ cmAbsSmooth ρ (μk k) (xk k) - |xk k|) l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (g := fun k ↦ cmFirstMoment ρ * μk k) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
    · filter_upwards [hμ_pos] with k hk
      have hmem := hρ.cmAbsSmooth_sub_abs_mem_Icc hk (xk k)
      rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]; exact hmem.2
    · simpa [mul_zero] using hμk.const_mul (cmFirstMoment ρ)
  simpa using hdiff.add habs

/-- First-derivative convergence $\partial_x \phi_\rho(\mu_k, x_k) \to \mathrm{sign}(x)$ for
$x \ne 0$ whenever $x_k \to x$ and $\mu_k \to 0^+$. -/
theorem tendsto_deriv_cmAbsSmooth_of_ne_zero (hρ : IsSymmetricSmoothingDensity ρ)
    {ι : Type*} {l : Filter ι} {xk μk : ι → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hxk : Tendsto xk l (𝓝 x)) (hμ_pos : ∀ᶠ k in l, 0 < μk k) (hμk : Tendsto μk l (𝓝 0)) :
    Tendsto (fun k ↦ deriv (cmAbsSmooth ρ (μk k)) (xk k)) l (𝓝 (Real.sign x)) := by
  have heq : ∀ᶠ k in l, deriv (cmAbsSmooth ρ (μk k)) (xk k) =
      deriv (cmPlusSmooth ρ (μk k)) (xk k) - deriv (cmPlusSmooth ρ (μk k)) (-xk k) :=
    hμ_pos.mono fun k hk ↦ (hρ.hasDerivAt_cmAbsSmooth_sub hk (xk k)).deriv
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [Real.sign_of_neg hlt]
    simpa only [zero_sub] using
      (hρ.isFirstMomentDensity.tendsto_deriv_cmPlusSmooth_of_neg hlt hxk hμ_pos hμk).sub
      (hρ.isFirstMomentDensity.tendsto_deriv_cmPlusSmooth_of_pos (neg_pos.mpr hlt) hxk.neg
        hμ_pos hμk)
  · rw [Real.sign_of_pos hgt]
    simpa only [sub_zero] using
      (hρ.isFirstMomentDensity.tendsto_deriv_cmPlusSmooth_of_pos hgt hxk hμ_pos hμk).sub
      (hρ.isFirstMomentDensity.tendsto_deriv_cmPlusSmooth_of_neg (neg_lt_zero.mpr hgt) hxk.neg
        hμ_pos hμk)

/-- Kernel concentration away from $0$: if $\rho$ is symmetric and antitone on $[0, \infty)$,
then $\rho_{\mu_k}(x_k) \to 0$ whenever $x_k \to x \ne 0$ and $\mu_k \to 0^+$. -/
theorem tendsto_cmRescaledKernel_of_antitoneOn (hρ : IsSymmetricSmoothingDensity ρ)
    (hanti : AntitoneOn ρ (Ici 0)) {ι : Type*} {l : Filter ι} {xk μk : ι → ℝ} {x : ℝ}
    (hx : x ≠ 0) (hxk : Tendsto xk l (𝓝 x)) (hμ_pos : ∀ᶠ k in l, 0 < μk k)
    (hμk : Tendsto μk l (𝓝 0)) :
    Tendsto (fun k ↦ cmRescaledKernel ρ (μk k) (xk k)) l (𝓝 0) := by
  have hx_abs : 0 < |x| := abs_pos.mpr hx
  have hdiv : Tendsto (fun k ↦ |x| / (4 * μk k)) l atTop := by
    rw [tendsto_atTop]
    intro M
    have hM1 : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    filter_upwards [hμ_pos,
      hμk.eventually (Iic_mem_nhds (div_pos hx_abs (mul_pos (by norm_num : (0 : ℝ) < 4) hM1)))]
      with k hk_pos hμk_mem
    have hden : 0 < 4 * μk k := mul_pos (by norm_num) hk_pos
    rw [le_div_iff₀ hden]
    calc M * (4 * μk k) ≤ max M 1 * (4 * μk k) :=
          mul_le_mul_of_nonneg_right (le_max_left M 1) hden.le
      _ = (4 * max M 1) * μk k := by ring
      _ ≤ (4 * max M 1) * (|x| / (4 * max M 1)) :=
          mul_le_mul_of_nonneg_left hμk_mem (mul_pos (by norm_num : (0 : ℝ) < 4) hM1).le
      _ = |x| := mul_div_cancel₀ |x| (mul_pos (by norm_num : (0 : ℝ) < 4) hM1).ne'
  have hIci : Tendsto (fun k ↦ ∫ s in Ici (|x| / (4 * μk k)), ρ s) l (𝓝 0) :=
    (tendsto_integral_Ici_zero (f := ρ) (μ := volume) (a := id) tendsto_id).comp hdiv
  have hbound : Tendsto (fun k ↦ (4 / |x|) * ∫ s in Ici (|x| / (4 * μk k)), ρ s) l (𝓝 0) := by
    simpa [mul_zero] using hIci.const_mul (4 / |x|)
  refine squeeze_zero' (hμ_pos.mono fun k hk ↦
    hρ.isFirstMomentDensity.cmRescaledKernel_nonneg hk (xk k)) ?_ hbound
  have hxk_abs : ∀ᶠ k in l, |x| / 2 ≤ |xk k| :=
    (continuous_abs.continuousAt.tendsto.comp hxk).eventually (Ici_mem_nhds (half_lt_self hx_abs))
  filter_upwards [hμ_pos, hxk_abs] with k hk_pos hk_abs
  set a := |xk k| / (2 * μk k)
  set b := |xk k| / μk k
  have ha0 : 0 ≤ a := div_nonneg (abs_nonneg _) (mul_nonneg zero_le_two hk_pos.le)
  have hab : a ≤ b := by
    change |xk k| / (2 * μk k) ≤ |xk k| / μk k
    rw [show |xk k| / (2 * μk k) = (|xk k| / μk k) / 2 by ring]
    exact half_le_self (div_nonneg (abs_nonneg _) hk_pos.le)
  have hρ_eq : ρ (xk k / μk k) = ρ b := by
    rcases le_or_gt 0 (xk k) with h | h
    · rw [show b = |xk k| / μk k from rfl, abs_of_nonneg h]
    · rw [show b = |xk k| / μk k from rfl, abs_of_neg h, neg_div, hρ.neg_eq]
  have hlow : |x| / (4 * μk k) ≤ a := by
    calc |x| / (4 * μk k) = (|x| / 2) / (2 * μk k) := by ring
      _ ≤ |xk k| / (2 * μk k) :=
        div_le_div_of_nonneg_right hk_abs (mul_nonneg zero_le_two hk_pos.le)
  have hlen : |x| / (4 * μk k) ≤ b - a := by
    have hba : b - a = a := by dsimp only [a, b]; ring
    rwa [hba]
  have hint_lower : (b - a) * ρ b ≤ ∫ s in Icc a b, ρ s := by
    have hmono : ∫ _ in Icc a b, ρ b ≤ ∫ s in Icc a b, ρ s :=
      setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
        hρ.isFirstMomentDensity.integrable.integrableOn measurableSet_Icc fun s hs ↦
          hanti (ha0.trans hs.1) (ha0.trans hab) hs.2
    rwa [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul] at hmono
  have hint_upper : ∫ s in Icc a b, ρ s ≤ ∫ s in Ici (|x| / (4 * μk k)), ρ s :=
    setIntegral_mono_set hρ.isFirstMomentDensity.integrable.integrableOn
      (Eventually.of_forall hρ.isFirstMomentDensity.nonneg)
      (Eventually.of_forall fun s hs ↦ hlow.trans hs.1)
  have hmul_le : (|x| / (4 * μk k)) * ρ b ≤ ∫ s in Ici (|x| / (4 * μk k)), ρ s :=
    (mul_le_mul_of_nonneg_right hlen (hρ.isFirstMomentDensity.nonneg b)).trans
      (hint_lower.trans hint_upper)
  rw [cmRescaledKernel_apply, hρ_eq]
  calc (μk k)⁻¹ * ρ b = (4 / |x|) * ((|x| / (4 * μk k)) * ρ b) := by
        field_simp [hx_abs.ne', hk_pos.ne']
    _ ≤ (4 / |x|) * ∫ s in Ici (|x| / (4 * μk k)), ρ s :=
        mul_le_mul_of_nonneg_left hmul_le (by positivity)

/-- Second-derivative convergence $\partial_{xx} \phi_\rho(\mu_k, x_k) \to 0$ for $x \ne 0$ when
$\rho$ is symmetric, continuous on $[0, \infty)$, and antitone on $[0, \infty)$. -/
theorem tendsto_iteratedDeriv_two_cmAbsSmooth_of_ne_zero (hρ : IsSymmetricSmoothingDensity ρ)
    (hcont : ContinuousOn ρ (Ici 0)) (hanti : AntitoneOn ρ (Ici 0))
    {ι : Type*} {l : Filter ι} {xk μk : ι → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hxk : Tendsto xk l (𝓝 x)) (hμ_pos : ∀ᶠ k in l, 0 < μk k) (hμk : Tendsto μk l (𝓝 0)) :
    Tendsto (fun k ↦ iteratedDeriv 2 (cmAbsSmooth ρ (μk k)) (xk k)) l (𝓝 0) := by
  have hglobal : Continuous ρ := hρ.continuous_of_continuousOn_Ici hcont
  have hlim : Tendsto (fun k ↦ 2 * cmRescaledKernel ρ (μk k) (xk k)) l (𝓝 0) := by
    simpa [mul_zero] using
      (hρ.tendsto_cmRescaledKernel_of_antitoneOn hanti hx hxk hμ_pos hμk).const_mul (2 : ℝ)
  exact hlim.congr' (hμ_pos.mono fun k hk ↦ by
    dsimp only; exact (hρ.iteratedDeriv_two_cmAbsSmooth hk hglobal.continuousAt).symm)

end IsSymmetricSmoothingDensity

end SymmetricCalculus

/-! ### Section 2: Single-Crossing Dominance and Induced Smoothing Order -/

section Dominance

namespace IsSymmetricSmoothingDensity

/-- Single-crossing CDF dominance on $[0, \infty)$: if two symmetric smoothing densities
$\rho_A, \rho_B$ cross once at $s_0$ with $\rho_B \le \rho_A$ on $[0, s_0]$ and
$\rho_A \le \rho_B$ on $[s_0, \infty)$, then $\int_0^S \rho_B \le \int_0^S \rho_A$ for all
$S \ge 0$. -/
theorem setIntegral_Icc_le_of_singleCrossing {ρA ρB : ℝ → ℝ}
    (hA : IsSymmetricSmoothingDensity ρA) (hB : IsSymmetricSmoothingDensity ρB)
    {s₀ : ℝ} (hle : ∀ s ∈ Icc (0 : ℝ) s₀, ρB s ≤ ρA s)
    (hge : ∀ s ∈ Ici s₀, ρA s ≤ ρB s) :
    ∀ ⦃S : ℝ⦄, 0 ≤ S → ∫ s in Icc (0 : ℝ) S, ρB s ≤ ∫ s in Icc (0 : ℝ) S, ρA s := by
  intro S hS
  rcases le_or_gt S s₀ with hleS | hgtS
  · exact setIntegral_mono_on hB.isFirstMomentDensity.integrable.integrableOn
      hA.isFirstMomentDensity.integrable.integrableOn measurableSet_Icc fun s hs ↦
        hle s ⟨hs.1, hs.2.trans hleS⟩
  · have htail : ∫ s in Ioi S, ρA s ≤ ∫ s in Ioi S, ρB s :=
      setIntegral_mono_on hA.isFirstMomentDensity.integrable.integrableOn
        hB.isFirstMomentDensity.integrable.integrableOn measurableSet_Ioi fun s hs ↦
          hge s (hgtS.le.trans (mem_Ioi.mp hs).le)
    have hsplit : ∀ {σ : ℝ → ℝ}, IsSymmetricSmoothingDensity σ →
        (∫ s in Icc (0 : ℝ) S, σ s) + (∫ s in Ioi S, σ s) = 1 / 2 := fun hσ ↦ by
      rw [← setIntegral_union (Disjoint.mono_left Icc_subset_Iic_self (Iic_disjoint_Ioi le_rfl))
        measurableSet_Ioi hσ.isFirstMomentDensity.integrable.integrableOn
        hσ.isFirstMomentDensity.integrable.integrableOn,
        Icc_union_Ioi_eq_Ici hS, hσ.integral_Ici_zero]
    linarith [hsplit hA, hsplit hB]

private lemma tendsto_cmAbsSmooth_sub_id_atTop {ρ : ℝ → ℝ} (hρ : IsSymmetricSmoothingDensity ρ)
    {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun y : ℝ ↦ cmAbsSmooth ρ μ y - y) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ cmPlusSmooth ρ μ (-y)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun y : ℝ ↦ -y / μ) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (Tendsto.atTop_div_const hμ tendsto_id)).congr fun y ↦ by
        dsimp only [Function.comp_def]; rw [id_eq, neg_div]
    have hIic : Tendsto (fun y : ℝ ↦ μ * ∫ s in Iic (-y / μ), |s| * ρ s) atTop (𝓝 0) := by
      simpa [mul_zero] using ((tendsto_integral_Iic_zero (f := fun s ↦ |s| * ρ s) (μ := volume)
        (a := id) tendsto_id).comp hdiv).const_mul μ
    refine squeeze_zero' (g := fun y ↦ μ * ∫ s in Iic (-y / μ), |s| * ρ s) ?_ ?_ hIic
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y _
      rw [cmPlusSmooth_eq_mul_integral_Iic ρ hμ (-y)]
      exact mul_nonneg hμ.le (setIntegral_nonneg measurableSet_Iic fun s hs ↦
        mul_nonneg (sub_nonneg.mpr hs) (hρ.isFirstMomentDensity.nonneg s))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
      rw [cmPlusSmooth_eq_mul_integral_Iic ρ hμ (-y)]
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
        (((hρ.isFirstMomentDensity.integrable.const_mul (-y / μ)).sub
          hρ.isFirstMomentDensity.integrable_id_mul).integrableOn.congr_fun
            (fun s _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Iic)
        hρ.isFirstMomentDensity.integrable_abs_mul.integrableOn measurableSet_Iic fun s hs ↦ ?_)
        hμ.le
      have hneg_y : -y / μ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) hμ.le
      rw [abs_of_nonpos (hs.trans hneg_y)]
      exact mul_le_mul_of_nonneg_right (by linarith [hneg_y]) (hρ.isFirstMomentDensity.nonneg s)
  have h2 : Tendsto (fun y : ℝ ↦ cmPlusSmooth ρ μ y - y) atTop (𝓝 0) := by
    have hIci : Tendsto (fun y : ℝ ↦ μ * ∫ s in Ici (y / μ), |s| * ρ s) atTop (𝓝 0) := by
      simpa [mul_zero] using ((tendsto_integral_Ici_zero (f := fun s ↦ |s| * ρ s) (μ := volume)
        (a := id) tendsto_id).comp (Tendsto.atTop_div_const hμ tendsto_id)).const_mul μ
    refine squeeze_zero' (g := fun y ↦ μ * ∫ s in Ici (y / μ), |s| * ρ s) ?_ ?_ hIci
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hmem := hρ.cmPlusSmooth_sub_max_mem_Icc hμ y
      rw [max_eq_left hy.le] at hmem; exact hmem.1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hy_eq : y = μ * (y / μ) := (mul_div_cancel₀ y hμ.ne').symm
      have hsplit_ρ : (∫ s in Iic (y / μ), ρ s) + (∫ s in Ioi (y / μ), ρ s) = 1 := by
        rw [intervalIntegral.integral_Iic_add_Ioi hρ.isFirstMomentDensity.integrable.integrableOn
          hρ.isFirstMomentDensity.integrable.integrableOn, hρ.isFirstMomentDensity.integral_eq_one]
      have hmul_ρ := congr_arg ((y / μ) * ·) hsplit_ρ
      rw [mul_add, mul_one] at hmul_ρ
      have hsplit_id : (∫ s in Iic (y / μ), s * ρ s) + (∫ s in Ioi (y / μ), s * ρ s) = 0 := by
        rw [intervalIntegral.integral_Iic_add_Ioi
          hρ.isFirstMomentDensity.integrable_id_mul.integrableOn
          hρ.isFirstMomentDensity.integrable_id_mul.integrableOn, hρ.integral_id_mul]
      have hlin := hρ.isFirstMomentDensity.setIntegral_Iic_sub_mul_eq (y / μ)
      have hsub_tail : ∫ s in Ioi (y / μ), (s - y / μ) * ρ s =
          (∫ s in Ioi (y / μ), s * ρ s) - (y / μ) * ∫ s in Ioi (y / μ), ρ s := by
        rw [show (fun s ↦ (s - y / μ) * ρ s) = fun s ↦ s * ρ s - (y / μ) * ρ s by ext s; ring,
          integral_sub hρ.isFirstMomentDensity.integrable_id_mul.integrableOn
            (hρ.isFirstMomentDensity.integrable.integrableOn.const_mul (y / μ)),
          integral_const_mul]
      have htail_eq : cmPlusSmooth ρ μ y - y = μ * ∫ s in Ioi (y / μ), (s - y / μ) * ρ s := by
        rw [cmPlusSmooth_eq_mul_integral_Iic ρ hμ y]
        conv_lhs => rhs; rw [hy_eq]
        rw [← mul_sub, hlin, hsub_tail]; congr 1; linarith
      rw [htail_eq]
      refine mul_le_mul_of_nonneg_left ?_ hμ.le
      refine (setIntegral_mono_on
        ((hρ.isFirstMomentDensity.integrable_id_mul.sub
          (hρ.isFirstMomentDensity.integrable.const_mul (y / μ))).integrableOn.congr_fun
            (fun s _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi)
        hρ.isFirstMomentDensity.integrable_abs_mul.integrableOn measurableSet_Ioi fun s hs ↦ ?_)
        |>.trans_eq (integral_Ici_eq_integral_Ioi (μ := volume)).symm
      rw [abs_of_nonneg ((div_nonneg hy.le hμ.le).trans (mem_Ioi.mp hs).le)]
      exact mul_le_mul_of_nonneg_right (by linarith [div_nonneg hy.le hμ.le])
        (hρ.isFirstMomentDensity.nonneg s)
  have hadd := h2.add h1
  rw [add_zero] at hadd
  exact hadd.congr fun y ↦ by rw [hρ.cmAbsSmooth_eq_add hμ y]; ring

/-- CDF dominance $\int_0^S \rho_B \le \int_0^S \rho_A$ for all $S \ge 0$ implies pointwise
dominance $|x| \le \phi_{\rho_A}(\mu, x) \le \phi_{\rho_B}(\mu, x)$ for all $\mu > 0$ and
$x \in \mathbb{R}$. -/
theorem cmAbsSmooth_le_of_setIntegral_Icc_le {ρA ρB : ℝ → ℝ}
    (hA : IsSymmetricSmoothingDensity ρA) (hB : IsSymmetricSmoothingDensity ρB)
    (hdom : ∀ ⦃S : ℝ⦄, 0 ≤ S → ∫ s in Icc (0 : ℝ) S, ρB s ≤ ∫ s in Icc (0 : ℝ) S, ρA s)
    {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    |x| ≤ cmAbsSmooth ρA μ x ∧ cmAbsSmooth ρA μ x ≤ cmAbsSmooth ρB μ x := by
  refine ⟨sub_nonneg.mp (hA.cmAbsSmooth_sub_abs_mem_Icc hμ x).1, ?_⟩
  let Δ : ℝ → ℝ := fun z ↦ cmAbsSmooth ρB μ z - cmAbsSmooth ρA μ z
  have hΔ_deriv : ∀ z : ℝ, HasDerivAt Δ
      (2 * Real.sign z * ((∫ s in Icc (0 : ℝ) (|z| / μ), ρB s) -
        ∫ s in Icc (0 : ℝ) (|z| / μ), ρA s)) z := fun z ↦ by
    convert (hB.hasDerivAt_cmAbsSmooth hμ z).fun_sub (hA.hasDerivAt_cmAbsSmooth hμ z) using 1
    ring
  have hΔ_anti : AntitoneOn Δ (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      ((hB.contDiff_one_cmAbsSmooth hμ).continuous.continuousOn.sub
        (hA.contDiff_one_cmAbsSmooth hμ).continuous.continuousOn)
      (fun z _ ↦ (hΔ_deriv z).differentiableAt.differentiableWithinAt) fun z hz ↦ ?_
    rw [interior_Ici] at hz
    rw [(hΔ_deriv z).deriv, Real.sign_of_pos hz, mul_one]
    linarith [hdom (div_nonneg (abs_nonneg z) hμ.le)]
  have hΔ_lim : Tendsto Δ atTop (𝓝 0) := by
    have hsub := (tendsto_cmAbsSmooth_sub_id_atTop hB hμ).sub
      (tendsto_cmAbsSmooth_sub_id_atTop hA hμ)
    rw [sub_zero] at hsub
    exact hsub.congr fun y ↦ by dsimp only [Δ]; ring
  have hΔ_abs : 0 ≤ Δ |x| := le_of_tendsto hΔ_lim
    ((eventually_ge_atTop |x|).mono fun y hy ↦ hΔ_anti (abs_nonneg x) ((abs_nonneg x).trans hy) hy)
  have hΔ_eq : Δ |x| = Δ x := by
    dsimp only [Δ]
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, hB.cmAbsSmooth_neg hμ x, hA.cmAbsSmooth_neg hμ x]
  rw [hΔ_eq] at hΔ_abs
  dsimp only [Δ] at hΔ_abs
  linarith

/-- CDF dominance $\int_0^S \rho_B \le \int_0^S \rho_A$ for all $S \ge 0$ implies the
first-moment ordering $\kappa(\rho_A) \le \kappa(\rho_B)$. -/
theorem cmFirstMoment_le_of_setIntegral_Icc_le {ρA ρB : ℝ → ℝ}
    (hA : IsSymmetricSmoothingDensity ρA) (hB : IsSymmetricSmoothingDensity ρB)
    (hdom : ∀ ⦃S : ℝ⦄, 0 ≤ S → ∫ s in Icc (0 : ℝ) S, ρB s ≤ ∫ s in Icc (0 : ℝ) S, ρA s) :
    cmFirstMoment ρA ≤ cmFirstMoment ρB := by
  have hle := (cmAbsSmooth_le_of_setIntegral_Icc_le hA hB hdom zero_lt_one 0).2
  simpa only [cmAbsSmooth_zero ρA zero_lt_one, cmAbsSmooth_zero ρB zero_lt_one, mul_one] using hle

/-- Single-crossing pointwise smoothing dominance:
$|x| \le \phi_{\rho_A}(\mu, x) \le \phi_{\rho_B}(\mu, x)$. -/
theorem cmAbsSmooth_le_of_singleCrossing {ρA ρB : ℝ → ℝ}
    (hA : IsSymmetricSmoothingDensity ρA) (hB : IsSymmetricSmoothingDensity ρB)
    {s₀ : ℝ} (hle : ∀ s ∈ Icc (0 : ℝ) s₀, ρB s ≤ ρA s)
    (hge : ∀ s ∈ Ici s₀, ρA s ≤ ρB s) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    |x| ≤ cmAbsSmooth ρA μ x ∧ cmAbsSmooth ρA μ x ≤ cmAbsSmooth ρB μ x :=
  cmAbsSmooth_le_of_setIntegral_Icc_le hA hB
    (setIntegral_Icc_le_of_singleCrossing hA hB hle hge) hμ x

/-- Single-crossing first-moment ordering $\kappa(\rho_A) \le \kappa(\rho_B)$. -/
theorem cmFirstMoment_le_of_singleCrossing {ρA ρB : ℝ → ℝ}
    (hA : IsSymmetricSmoothingDensity ρA) (hB : IsSymmetricSmoothingDensity ρB)
    {s₀ : ℝ} (hle : ∀ s ∈ Icc (0 : ℝ) s₀, ρB s ≤ ρA s)
    (hge : ∀ s ∈ Ici s₀, ρA s ≤ ρB s) :
    cmFirstMoment ρA ≤ cmFirstMoment ρB :=
  cmFirstMoment_le_of_setIntegral_Icc_le hA hB
    (setIntegral_Icc_le_of_singleCrossing hA hB hle hge)

end IsSymmetricSmoothingDensity

end Dominance

/-! ### Section 3: Symmetric and Single-Crossing Witnesses -/

section Witnesses

/-- Symmetric tent (triangular) probability density $\rho_{\mathrm{tent}}(x) = \max(1 - |x|, 0)$
supported on $[-1, 1]$. -/
def unitTentKernel (x : ℝ) : ℝ := max (1 - |x|) 0

/-- Definitional formula for `MeasureTheory.unitTentKernel`. -/
theorem unitTentKernel_def : unitTentKernel = fun x : ℝ ↦ max (1 - |x|) 0 := by rfl

/-- Pointwise evaluation of `MeasureTheory.unitTentKernel`. -/
@[simp, grind =] theorem unitTentKernel_apply (x : ℝ) : unitTentKernel x = max (1 - |x|) 0 := by rfl

/-- Global continuity of `unitTentKernel`. -/
theorem continuous_unitTentKernel : Continuous unitTentKernel := by
  rw [unitTentKernel_def]; fun_prop

/-- Monotone decay of `unitTentKernel` on $[0, \infty)$. -/
theorem antitoneOn_unitTentKernel_Ici : AntitoneOn unitTentKernel (Ici 0) :=
  fun x hx y hy hxy ↦ by
    rw [unitTentKernel_apply, unitTentKernel_apply, abs_of_nonneg hx, abs_of_nonneg hy]
    exact max_le_max (sub_le_sub_left hxy 1) le_rfl

/-- Active positive witness: `unitTentKernel` is a symmetric smoothing density. -/
theorem isSymmetricSmoothingDensity_unitTentKernel :
    IsSymmetricSmoothingDensity unitTentKernel := by
  have hsupp : unitTentKernel = (Icc (-1 : ℝ) 1).indicator unitTentKernel := by
    ext x
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, unitTentKernel_apply, max_eq_right]
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx <;> linarith [neg_le_abs x, le_abs_self x]
  have hint : Integrable unitTentKernel volume := by
    rw [hsupp]
    exact continuous_unitTentKernel.continuousOn.integrableOn_Icc.integrable_indicator
      measurableSet_Icc
  have hint_abs : Integrable (fun x : ℝ ↦ |x| * unitTentKernel x) volume := by
    refine hint.mono' ((continuous_abs.aestronglyMeasurable).mul hint.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ unitTentKernel x := le_max_right _ _
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hnn]
    by_cases hx : |x| ≤ 1
    · exact mul_le_of_le_one_left hnn hx
    · rw [unitTentKernel_apply, max_eq_right (by linarith [not_le.mp hx]), mul_zero]
  have hint_eq : ∫ x : ℝ, unitTentKernel x = 1 := by
    rw [show unitTentKernel = fun x ↦ (fun u : ℝ ↦ max (1 - u) 0) |x| from rfl,
      integral_comp_abs]
    have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hint_Ioi : IntegrableOn (fun x : ℝ ↦ max (1 - x) 0) (Ioi 0) :=
      hint.integrableOn.congr_fun (fun x hx ↦ by
        rw [unitTentKernel_apply, abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
    rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_Ioi.mono_set Ioc_subset_Ioi_self) (hint_Ioi.mono_set (Ioi_subset_Ioi zero_le_one))]
    have hzero : ∫ x in Ioi (1 : ℝ), max (1 - x) 0 = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
        max_eq_right (sub_nonpos.mpr (mem_Ioi.mp hx).le)
    have h01 : ∫ x in Ioc (0 : ℝ) 1, max (1 - x) 0 = ∫ x in (0 : ℝ)..1, (1 - x) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ max_eq_left (sub_nonneg.mpr hx.2)
    have hlin : ∫ x in (0 : ℝ)..1, (1 - x) = 1 / 2 := by
      have hftc : ∀ x ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - x) x := fun x _ ↦ by
        convert (hasDerivAt_id' x).fun_sub ((hasDerivAt_pow 2 x).div_const 2) using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
      norm_num
    rw [hzero, add_zero, h01, hlin]; norm_num
  exact isSymmetricSmoothingDensity_iff.mpr
    ⟨isFirstMomentDensity_iff.mpr ⟨hint, fun x ↦ le_max_right _ _, hint_eq, hint_abs⟩,
      fun x ↦ by simp only [unitTentKernel_apply, abs_neg]⟩

/-- Uniform symmetric box density $\rho_{\mathrm{box}}(x) = \frac{1}{4}\mathbf{1}_{[-2, 2]}(x)$
supported on $[-2, 2]$. -/
def wideBoxKernel (x : ℝ) : ℝ := if |x| ≤ 2 then 1 / 4 else 0

/-- Definitional formula for `MeasureTheory.wideBoxKernel`. -/
theorem wideBoxKernel_def :
    wideBoxKernel = fun x : ℝ ↦ if |x| ≤ 2 then (1 / 4 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `MeasureTheory.wideBoxKernel`. -/
@[simp, grind =]
theorem wideBoxKernel_apply (x : ℝ) :
    wideBoxKernel x = if |x| ≤ 2 then (1 / 4 : ℝ) else 0 := by rfl

/-- Active positive witness: `wideBoxKernel` is a symmetric smoothing density. -/
theorem isSymmetricSmoothingDensity_wideBoxKernel :
    IsSymmetricSmoothingDensity wideBoxKernel := by
  have hsupp : wideBoxKernel = (Icc (-2 : ℝ) 2).indicator (fun _ ↦ (1 / 4 : ℝ)) := by
    ext x
    by_cases hx : |x| ≤ 2
    · simp [wideBoxKernel_apply, hx, abs_le.mp hx]
    · simp [wideBoxKernel_apply, hx, show x ∉ Icc (-2 : ℝ) 2 from fun h ↦ hx (abs_le.mpr h)]
  have hint : Integrable wideBoxKernel volume := by
    rw [hsupp]
    exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hint_abs : Integrable (fun x : ℝ ↦ |x| * wideBoxKernel x) volume := by
    refine (hint.const_mul (2 : ℝ)).mono'
      ((continuous_abs.aestronglyMeasurable).mul hint.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ wideBoxKernel x := by rw [wideBoxKernel_apply]; split_ifs <;> norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hnn]
    by_cases hx : |x| ≤ 2
    · exact mul_le_mul_of_nonneg_right hx hnn
    · simp [wideBoxKernel_apply, hx]
  have hint_eq : ∫ x : ℝ, wideBoxKernel x = 1 := by
    rw [hsupp, integral_indicator measurableSet_Icc, setIntegral_const,
      Real.volume_real_Icc_of_le (by norm_num : (-2 : ℝ) ≤ 2), smul_eq_mul]
    norm_num
  exact isSymmetricSmoothingDensity_iff.mpr
    ⟨isFirstMomentDensity_iff.mpr
        ⟨hint, fun x ↦ by rw [wideBoxKernel_apply]; split_ifs <;> norm_num, hint_eq, hint_abs⟩,
      fun x ↦ by simp only [wideBoxKernel_apply, abs_neg]⟩

/-- Active single-crossing dominance witness between `unitTentKernel` and `wideBoxKernel`
with crossing threshold $s_0 = 3/4$: $\phi_{\mathrm{tent}}(\mu, x) \le
\phi_{\mathrm{box}}(\mu, x)$ and $\kappa(\rho_{\mathrm{tent}}) \le
\kappa(\rho_{\mathrm{box}})$. -/
theorem cmAbsSmooth_unitTentKernel_le_wideBoxKernel {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmAbsSmooth unitTentKernel μ x ≤ cmAbsSmooth wideBoxKernel μ x ∧
      cmFirstMoment unitTentKernel ≤ cmFirstMoment wideBoxKernel := by
  have hle : ∀ s ∈ Icc (0 : ℝ) (3 / 4), wideBoxKernel s ≤ unitTentKernel s := fun s hs ↦ by
    rw [wideBoxKernel_apply, unitTentKernel_apply, abs_of_nonneg hs.1]
    split_ifs with hs2
    · exact le_trans (by linarith [hs.2]) (le_max_left _ _)
    · exact le_max_right _ _
  have hge : ∀ s ∈ Ici (3 / 4 : ℝ), unitTentKernel s ≤ wideBoxKernel s := fun s hs ↦ by
    rw [unitTentKernel_apply, wideBoxKernel_apply,
      abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 3 / 4).trans hs)]
    split_ifs with hs2
    · exact max_le (by linarith [mem_Ici.mp hs]) (by norm_num)
    · rw [max_eq_right (by linarith [not_le.mp hs2])]
  exact ⟨(IsSymmetricSmoothingDensity.cmAbsSmooth_le_of_singleCrossing
      isSymmetricSmoothingDensity_unitTentKernel isSymmetricSmoothingDensity_wideBoxKernel
      hle hge hμ x).2,
    IsSymmetricSmoothingDensity.cmFirstMoment_le_of_singleCrossing
      isSymmetricSmoothingDensity_unitTentKernel isSymmetricSmoothingDensity_wideBoxKernel
      hle hge⟩

end Witnesses

end MeasureTheory
