module

public import PaperLib.Analysis.Convolution.PiecewiseSmoothing
public import PaperLib.Optimization.BoxProjection.MaxSmoothing
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Chen–Mangasarian Smoothing Densities and Plus-Function Calculus

This module develops the foundational definitions and general plus-function convolution calculus
for one-dimensional Chen–Mangasarian smoothing with respect to a first-moment probability density
$\rho \in L^1(\mathbb{R})$ ($\rho \ge 0$, $\int \rho = 1$, $\int |x|\rho(x)\,\mathrm{d}x < \infty$):

1. **First-moment and symmetric smoothing densities**: `MeasureTheory.IsFirstMomentDensity`,
   `MeasureTheory.IsSymmetricSmoothingDensity`, moment invariants `cmFirstMoment`, `cmLowerMoment`,
   `cmPosMeanExcess`, rescaled kernels `cmRescaledKernel`, and Chen–Mangasarian smoothings
   `cmPlusSmooth` and `cmAbsSmooth`.
2. **General plus-function calculus**: representation via `lowerTruncLinearIntegral`, $C^1$
   regularity and convexity, exact two-sided uniform error bounds
   $-D_2(\rho)\mu \le \widehat{\phi}_\rho(\mu, x) - \max(x, 0) \le D_1(\rho)\mu$, $C^2$
   regularity for continuous densities, positivity of the first moment $\kappa(\rho) > 0$,
   gradient-consistency limits as $\mu \to 0^+$, and realization of
   `BoxProjection.IsMaxZeroSmoothing` / `BoxProjection.IsMaxZeroSmoothingWith`.
3. **Asymmetric and heavy-tailed witnesses**: strict asymmetry separation (`causalExpDensity`)
   and a heavy-tailed unit-integral probability density lacking a finite first moment
   (`paretoTwoDensity`).

## Main declarations

- `MeasureTheory.IsFirstMomentDensity`, `MeasureTheory.IsSymmetricSmoothingDensity`,
  `MeasureTheory.cmFirstMoment`, `MeasureTheory.cmLowerMoment`, `MeasureTheory.cmPosMeanExcess`,
  `MeasureTheory.cmRescaledKernel`, `MeasureTheory.cmPlusSmooth`, `MeasureTheory.cmAbsSmooth`.
- `MeasureTheory.cmPlusSmooth_eq_lowerTruncLinearIntegral`,
  `MeasureTheory.cmPlusSmooth_eq_integral_max`, `MeasureTheory.cmPlusSmooth_eq_mul_integral_Iic`,
  `MeasureTheory.IsFirstMomentDensity.hasDerivAt_cmPlusSmooth_div`,
  `MeasureTheory.IsFirstMomentDensity.contDiff_one_cmPlusSmooth`,
  `MeasureTheory.IsFirstMomentDensity.convexOn_cmPlusSmooth`,
  `MeasureTheory.IsFirstMomentDensity.cmPlusSmooth_sub_max_mem_Icc`,
  `MeasureTheory.IsFirstMomentDensity.contDiff_two_cmPlusSmooth`,
  `MeasureTheory.IsFirstMomentDensity.cmFirstMoment_pos`,
  `MeasureTheory.IsFirstMomentDensity.isMaxZeroSmoothingWith_cmPlusSmooth`,
  `MeasureTheory.IsFirstMomentDensity.isMaxZeroSmoothing_cmPlusSmooth`.
- `MeasureTheory.isFirstMomentDensity_causalExpDensity`,
  `MeasureTheory.not_isSymmetricSmoothingDensity_causalExpDensity`,
  `MeasureTheory.paretoTwoDensity`, `MeasureTheory.paretoTwoDensity_integral_eq_one`,
  `MeasureTheory.not_isFirstMomentDensity_paretoTwoDensity`.

## References

* Jan Harold Alcantara, Chieu Thanh Nguyen, Takayuki Okuno, Akiko Takeda, Jein-Shan Chen,
  *Unified Smoothing Approach for Best Hyperparameter Selection Problem Using a Bilevel
  Optimization Strategy*, arXiv:2110.12630 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter Set Topology

/-! ### Section 1: Smoothing Densities, Moments, and Rescaled Smoothings -/

section Defs

/-- A first-moment probability density on $\mathbb{R}$: $\rho \in L^1(\mathbb{R})$,
$\rho \ge 0$, $\int_{\mathbb{R}} \rho(x)\,\mathrm{d}x = 1$, and
$x \mapsto |x|\,\rho(x)$ is Lebesgue integrable. -/
def IsFirstMomentDensity (ρ : ℝ → ℝ) : Prop :=
  Integrable ρ volume ∧ (∀ x : ℝ, 0 ≤ ρ x) ∧ (∫ x : ℝ, ρ x = 1) ∧
    Integrable (fun x : ℝ ↦ |x| * ρ x) volume

/-- Definitional formula for `MeasureTheory.IsFirstMomentDensity`. -/
theorem isFirstMomentDensity_def :
    IsFirstMomentDensity = fun ρ : ℝ → ℝ ↦
      Integrable ρ volume ∧ (∀ x : ℝ, 0 ≤ ρ x) ∧ (∫ x : ℝ, ρ x = 1) ∧
        Integrable (fun x : ℝ ↦ |x| * ρ x) volume := by rfl

/-- Characterization of `MeasureTheory.IsFirstMomentDensity`. -/
@[simp, grind =]
theorem isFirstMomentDensity_iff {ρ : ℝ → ℝ} :
    IsFirstMomentDensity ρ ↔
      Integrable ρ volume ∧ (∀ x : ℝ, 0 ≤ ρ x) ∧ (∫ x : ℝ, ρ x = 1) ∧
        Integrable (fun x : ℝ ↦ |x| * ρ x) volume := by rfl

namespace IsFirstMomentDensity
variable {ρ : ℝ → ℝ}
/-- Lebesgue integrability of a first-moment probability density. -/
theorem integrable (hρ : IsFirstMomentDensity ρ) : Integrable ρ volume := by exact hρ.1

/-- Nonnegativity of a first-moment probability density. -/
theorem nonneg (hρ : IsFirstMomentDensity ρ) (x : ℝ) : 0 ≤ ρ x := by exact hρ.2.1 x

/-- Unit-mass normalization of a first-moment probability density. -/
theorem integral_eq_one (hρ : IsFirstMomentDensity ρ) : ∫ x : ℝ, ρ x = 1 := by exact hρ.2.2.1

/-- Integrability of the absolute first moment $x \mapsto |x|\,\rho(x)$. -/
theorem integrable_abs_mul (hρ : IsFirstMomentDensity ρ) :
    Integrable (fun x : ℝ ↦ |x| * ρ x) volume := by exact hρ.2.2.2

/-- Integrability of the signed first moment $x \mapsto x\,\rho(x)$. -/
theorem integrable_id_mul (hρ : IsFirstMomentDensity ρ) :
    Integrable (fun x : ℝ ↦ x * ρ x) volume := by
  refine hρ.integrable_abs_mul.mono'
    (continuous_id.aestronglyMeasurable.mul hρ.integrable.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.nonneg x)]
end IsFirstMomentDensity

/-- First absolute moment $\kappa(\rho) = \int_{\mathbb{R}} |x|\,\rho(x)\,\mathrm{d}x$. -/
def cmFirstMoment (ρ : ℝ → ℝ) : ℝ := ∫ x : ℝ, |x| * ρ x

/-- Definitional formula for `MeasureTheory.cmFirstMoment`. -/
theorem cmFirstMoment_def : cmFirstMoment = fun ρ : ℝ → ℝ ↦ ∫ x : ℝ, |x| * ρ x := by rfl

/-- Pointwise evaluation of `MeasureTheory.cmFirstMoment`. -/
@[simp, grind =]
theorem cmFirstMoment_apply (ρ : ℝ → ℝ) : cmFirstMoment ρ = ∫ x : ℝ, |x| * ρ x := by rfl

/-- Nonnegativity of `cmFirstMoment ρ` when $\rho \ge 0$. -/
theorem cmFirstMoment_nonneg {ρ : ℝ → ℝ} (hρ : ∀ x : ℝ, 0 ≤ ρ x) : 0 ≤ cmFirstMoment ρ := by
  exact integral_nonneg fun x ↦ mul_nonneg (abs_nonneg x) (hρ x)

/-- Lower half-line absolute moment $D_1(\rho) = \int_{(-\infty, 0]} |x|\,\rho(x)\,\mathrm{d}x$. -/
def cmLowerMoment (ρ : ℝ → ℝ) : ℝ := ∫ x in Iic (0 : ℝ), |x| * ρ x

/-- Definitional formula for `MeasureTheory.cmLowerMoment`. -/
theorem cmLowerMoment_def :
    cmLowerMoment = fun ρ : ℝ → ℝ ↦ ∫ x in Iic (0 : ℝ), |x| * ρ x := by rfl

/-- Pointwise evaluation of `MeasureTheory.cmLowerMoment`. -/
@[simp, grind =]
theorem cmLowerMoment_apply (ρ : ℝ → ℝ) :
    cmLowerMoment ρ = ∫ x in Iic (0 : ℝ), |x| * ρ x := by rfl

/-- Nonnegativity of `cmLowerMoment ρ` when $\rho \ge 0$. -/
theorem cmLowerMoment_nonneg {ρ : ℝ → ℝ} (hρ : ∀ x : ℝ, 0 ≤ ρ x) : 0 ≤ cmLowerMoment ρ := by
  exact setIntegral_nonneg measurableSet_Iic fun x _ ↦ mul_nonneg (abs_nonneg x) (hρ x)

/-- Positive mean excess $D_2(\rho) = \max\!\left(\int_{\mathbb{R}} x\,\rho(x)\,\mathrm{d}x,\,
0\right)$. -/
def cmPosMeanExcess (ρ : ℝ → ℝ) : ℝ := max (∫ x : ℝ, x * ρ x) 0

/-- Definitional formula for `MeasureTheory.cmPosMeanExcess`. -/
theorem cmPosMeanExcess_def :
    cmPosMeanExcess = fun ρ : ℝ → ℝ ↦ max (∫ x : ℝ, x * ρ x) 0 := by rfl

/-- Pointwise evaluation of `MeasureTheory.cmPosMeanExcess`. -/
@[simp, grind =]
theorem cmPosMeanExcess_apply (ρ : ℝ → ℝ) :
    cmPosMeanExcess ρ = max (∫ x : ℝ, x * ρ x) 0 := by rfl

/-- Nonnegativity of `cmPosMeanExcess ρ`. -/
theorem cmPosMeanExcess_nonneg (ρ : ℝ → ℝ) : 0 ≤ cmPosMeanExcess ρ := by exact le_max_right _ _

/-- A symmetric smoothing density: a first-moment probability density satisfying
$\rho(-x) = \rho(x)$ for all $x \in \mathbb{R}$. -/
def IsSymmetricSmoothingDensity (ρ : ℝ → ℝ) : Prop :=
  IsFirstMomentDensity ρ ∧ ∀ x : ℝ, ρ (-x) = ρ x

/-- Definitional formula for `MeasureTheory.IsSymmetricSmoothingDensity`. -/
theorem isSymmetricSmoothingDensity_def :
    IsSymmetricSmoothingDensity = fun ρ : ℝ → ℝ ↦
      IsFirstMomentDensity ρ ∧ ∀ x : ℝ, ρ (-x) = ρ x := by rfl

/-- Characterization of `MeasureTheory.IsSymmetricSmoothingDensity`. -/
@[simp, grind =]
theorem isSymmetricSmoothingDensity_iff {ρ : ℝ → ℝ} :
    IsSymmetricSmoothingDensity ρ ↔ IsFirstMomentDensity ρ ∧ ∀ x : ℝ, ρ (-x) = ρ x := by rfl

namespace IsSymmetricSmoothingDensity
variable {ρ : ℝ → ℝ}
/-- Extraction of `IsFirstMomentDensity` from `IsSymmetricSmoothingDensity`. -/
theorem isFirstMomentDensity (hρ : IsSymmetricSmoothingDensity ρ) :
    IsFirstMomentDensity ρ := by exact hρ.1

/-- Pointwise evenness $\rho(-x) = \rho(x)$. -/
theorem neg_eq (hρ : IsSymmetricSmoothingDensity ρ) (x : ℝ) : ρ (-x) = ρ x := by exact hρ.2 x

/-- Functional evenness `Function.Even ρ`. -/
theorem even (hρ : IsSymmetricSmoothingDensity ρ) : Function.Even ρ := by exact hρ.2
end IsSymmetricSmoothingDensity

/-- Rescaled Chen–Mangasarian kernel $\rho_\mu(x) = \mu^{-1}\,\rho(x / \mu)$. -/
def cmRescaledKernel (ρ : ℝ → ℝ) (μ x : ℝ) : ℝ := μ⁻¹ * ρ (x / μ)

/-- Definitional formula for `MeasureTheory.cmRescaledKernel`. -/
theorem cmRescaledKernel_def :
    cmRescaledKernel = fun (ρ : ℝ → ℝ) (μ x : ℝ) ↦ μ⁻¹ * ρ (x / μ) := by rfl

/-- Pointwise evaluation of `MeasureTheory.cmRescaledKernel`. -/
@[simp, grind =]
theorem cmRescaledKernel_apply (ρ : ℝ → ℝ) (μ x : ℝ) :
    cmRescaledKernel ρ μ x = μ⁻¹ * ρ (x / μ) := by rfl

/-- Chen–Mangasarian plus-function smoothing
$\widehat{\phi}_\rho(\mu, x) = \int_{-\infty}^x (x - t)\,\rho_\mu(t)\,\mathrm{d}t$. -/
def cmPlusSmooth (ρ : ℝ → ℝ) (μ x : ℝ) : ℝ :=
  ∫ t in Iic x, (x - t) * cmRescaledKernel ρ μ t

/-- Definitional formula for `MeasureTheory.cmPlusSmooth`. -/
theorem cmPlusSmooth_def :
    cmPlusSmooth = fun (ρ : ℝ → ℝ) (μ x : ℝ) ↦
      ∫ t in Iic x, (x - t) * cmRescaledKernel ρ μ t := by rfl

/-- Pointwise evaluation of `MeasureTheory.cmPlusSmooth`. -/
@[simp, grind =]
theorem cmPlusSmooth_apply (ρ : ℝ → ℝ) (μ x : ℝ) :
    cmPlusSmooth ρ μ x = ∫ t in Iic x, (x - t) * cmRescaledKernel ρ μ t := by rfl

/-- Chen–Mangasarian absolute-value smoothing
$\phi_\rho(\mu, x) = \int_{\mathbb{R}} |x - t|\,\rho_\mu(t)\,\mathrm{d}t$. -/
def cmAbsSmooth (ρ : ℝ → ℝ) (μ x : ℝ) : ℝ := ∫ t : ℝ, |x - t| * cmRescaledKernel ρ μ t

/-- Definitional formula for `MeasureTheory.cmAbsSmooth`. -/
theorem cmAbsSmooth_def :
    cmAbsSmooth =
      fun (ρ : ℝ → ℝ) (μ x : ℝ) ↦ ∫ t : ℝ, |x - t| * cmRescaledKernel ρ μ t := by rfl

/-- Pointwise evaluation of `MeasureTheory.cmAbsSmooth`. -/
@[simp, grind =]
theorem cmAbsSmooth_apply (ρ : ℝ → ℝ) (μ x : ℝ) :
    cmAbsSmooth ρ μ x = ∫ t : ℝ, |x - t| * cmRescaledKernel ρ μ t := by rfl

end Defs

/-! ### Section 2: General Plus-Function Calculus and `IsMaxZeroSmoothing` -/

section PlusCalculus

private lemma setIntegral_Iic_rescaled_eq {f : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    (∫ t in Iic x, f (t / μ)) = μ * ∫ s in Iic (x / μ), f s := by
  have hind : (Iic x).indicator (fun t ↦ f (t / μ)) =
      fun t ↦ (Iic (x / μ)).indicator f (t / μ) := by
    ext t
    by_cases ht : t ≤ x
    · simp [ht, div_le_div_of_nonneg_right ht hμ.le]
    · simp [ht, show ¬ t / μ ≤ x / μ from fun h ↦ ht ((div_le_div_iff_of_pos_right hμ).mp h)]
  rw [← integral_indicator measurableSet_Iic, hind, Measure.integral_comp_div,
    integral_indicator measurableSet_Iic, smul_eq_mul, abs_of_pos hμ]

private lemma setIntegral_Iic_cmRescaledKernel {ρ : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    (∫ t in Iic x, cmRescaledKernel ρ μ t) = ∫ s in Iic (x / μ), ρ s := by
  simp_rw [cmRescaledKernel_apply]
  rw [setIntegral_Iic_rescaled_eq (f := fun s ↦ μ⁻¹ * ρ s) hμ x, integral_const_mul,
    ← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]

private lemma hasDerivAt_setIntegral_Iic_of_continuousAt {ρ : ℝ → ℝ} (hρ : Integrable ρ volume)
    {z₀ : ℝ} (hcont : ContinuousAt ρ z₀) :
    HasDerivAt (fun z : ℝ ↦ ∫ s in Iic z, ρ s) (ρ z₀) z₀ := by
  have hftc : HasDerivAt (fun z : ℝ ↦ (∫ s in Iic z₀, ρ s) + ∫ s in z₀..z, ρ s) (ρ z₀) z₀ := by
    simpa only [zero_add] using (hasDerivAt_const z₀ (∫ s in Iic z₀, ρ s)).fun_add
      (intervalIntegral.integral_hasDerivAt_right hρ.intervalIntegrable
        hρ.aestronglyMeasurable.stronglyMeasurableAtFilter hcont)
  exact hftc.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    linarith [intervalIntegral.integral_Iic_sub_Iic (f := ρ) (μ := volume)
      (a := z₀) (b := z) hρ.integrableOn hρ.integrableOn])

private lemma continuous_setIntegral_Iic {ρ : ℝ → ℝ} (hρ : Integrable ρ volume) :
    Continuous (fun z : ℝ ↦ ∫ s in Iic z, ρ s) := by
  have hcont : Continuous (fun z : ℝ ↦ (∫ s in Iic (0 : ℝ), ρ s) + ∫ s in (0 : ℝ)..z, ρ s) :=
    continuous_const.add
      (intervalIntegral.continuous_primitive (fun _ _ ↦ hρ.intervalIntegrable) 0)
  exact hcont.congr fun z ↦ by
    linarith [intervalIntegral.integral_Iic_sub_Iic (f := ρ) (μ := volume)
      (a := (0 : ℝ)) (b := z) hρ.integrableOn hρ.integrableOn]

private lemma tendsto_div_atTop_of_pos {ι : Type*} {l : Filter ι} {xk μk : ι → ℝ} {x : ℝ}
    (hx : 0 < x) (hxk : Tendsto xk l (𝓝 x)) (hμ_pos : ∀ᶠ k in l, 0 < μk k)
    (hμk : Tendsto μk l (𝓝 0)) :
    Tendsto (fun k ↦ xk k / μk k) l atTop := by
  rw [tendsto_atTop]
  intro M
  have hM1 : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  filter_upwards [hxk.eventually (Ici_mem_nhds (half_lt_self hx)),
    hμ_pos, hμk.eventually (Iic_mem_nhds (div_pos (half_pos hx) hM1))] with k hxk_mem hk_pos hμk_mem
  rw [le_div_iff₀ hk_pos]
  have hprod : max M 1 * μk k ≤ x / 2 :=
    (mul_le_mul_of_nonneg_left hμk_mem hM1.le).trans_eq (mul_div_cancel₀ (x / 2) hM1.ne')
  exact (mul_le_mul_of_nonneg_right (le_max_left M 1) hk_pos.le).trans (hprod.trans hxk_mem)

private lemma tendsto_div_atBot_of_neg {ι : Type*} {l : Filter ι} {xk μk : ι → ℝ} {x : ℝ}
    (hx : x < 0) (hxk : Tendsto xk l (𝓝 x)) (hμ_pos : ∀ᶠ k in l, 0 < μk k)
    (hμk : Tendsto μk l (𝓝 0)) :
    Tendsto (fun k ↦ xk k / μk k) l atBot :=
  (tendsto_neg_atTop_atBot.comp
    (tendsto_div_atTop_of_pos (neg_pos.mpr hx) hxk.neg hμ_pos hμk)).congr fun k ↦ by
      dsimp only [Function.comp_def]; rw [neg_div, neg_neg]

private lemma eq_of_tendsto_of_mapClusterPt {u : ℕ → ℝ} {a b : ℝ} (ht : Tendsto u atTop (𝓝 a))
    (hc : MapClusterPt b atTop u) : b = a := by
  by_contra hne
  have hpos : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hmem := Metric.isClosed_closedBall.mem_of_mapClusterPt hc
    (ht.eventually (Metric.closedBall_mem_nhds a (half_pos hpos)))
  rw [Metric.mem_closedBall, Real.dist_eq] at hmem
  linarith

/-- Representation of `cmPlusSmooth` in terms of `lowerTruncLinearIntegral`. -/
theorem cmPlusSmooth_eq_lowerTruncLinearIntegral (ρ : ℝ → ℝ) (μ x : ℝ) :
    cmPlusSmooth ρ μ x = lowerTruncLinearIntegral (cmRescaledKernel ρ μ) x := by
  rw [cmPlusSmooth_apply, lowerTruncLinearIntegral_apply]

/-- Full-line max-convolution representation
$\widehat{\phi}_\rho(\mu, x) = \int_{\mathbb{R}} \max(x - t, 0)\,\rho_\mu(t)\,\mathrm{d}t$. -/
theorem cmPlusSmooth_eq_integral_max (ρ : ℝ → ℝ) (μ x : ℝ) :
    cmPlusSmooth ρ μ x = ∫ t : ℝ, max (x - t) 0 * cmRescaledKernel ρ μ t := by
  rw [cmPlusSmooth_apply, ← integral_indicator measurableSet_Iic]
  congr 1 with t
  by_cases ht : t ∈ Iic x
  · rw [indicator_of_mem ht, max_eq_left (sub_nonneg.mpr ht)]
  · rw [indicator_of_notMem ht, max_eq_right (sub_nonpos.mpr (not_le.mp ht).le), zero_mul]

/-- Rescaled half-line integral formula for $\mu > 0$:
$\widehat{\phi}_\rho(\mu, x) = \mu \int_{(-\infty, x/\mu]} (x/\mu - s)\,\rho(s)\,\mathrm{d}s$. -/
theorem cmPlusSmooth_eq_mul_integral_Iic (ρ : ℝ → ℝ) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmPlusSmooth ρ μ x = μ * ∫ s in Iic (x / μ), (x / μ - s) * ρ s := by
  rw [cmPlusSmooth_apply]
  have hcongr : (fun t : ℝ ↦ (x - t) * cmRescaledKernel ρ μ t) =
      fun t : ℝ ↦ (x / μ - t / μ) * ρ (t / μ) := by
    ext t; rw [cmRescaledKernel_apply]; field_simp [hμ.ne']
  rw [hcongr, setIntegral_Iic_rescaled_eq (f := fun s ↦ (x / μ - s) * ρ s) hμ x]

/-- Rescaled `lowerTruncLinearIntegral` formula for $\mu > 0$. -/
theorem cmPlusSmooth_eq_mul_lowerTruncLinearIntegral (ρ : ℝ → ℝ) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmPlusSmooth ρ μ x = μ * lowerTruncLinearIntegral ρ (x / μ) := by
  rw [cmPlusSmooth_eq_mul_integral_Iic ρ hμ x, lowerTruncLinearIntegral_apply]

namespace IsFirstMomentDensity
variable {ρ : ℝ → ℝ}
/-- Nonnegativity of the rescaled kernel $\rho_\mu$ for $\mu > 0$. -/
theorem cmRescaledKernel_nonneg (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    0 ≤ cmRescaledKernel ρ μ t := mul_nonneg (inv_nonneg.mpr hμ.le) (hρ.nonneg (t / μ))

/-- Lebesgue integrability of the rescaled kernel $\rho_\mu$ for $\mu > 0$. -/
theorem integrable_cmRescaledKernel (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ) :
    Integrable (cmRescaledKernel ρ μ) volume := (hρ.integrable.comp_div hμ.ne').const_mul μ⁻¹

/-- Unit-mass normalization of $\rho_\mu$ for $\mu > 0$. -/
theorem integral_cmRescaledKernel (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ) :
    ∫ t : ℝ, cmRescaledKernel ρ μ t = 1 := by
  simp_rw [cmRescaledKernel_apply]
  rw [integral_const_mul, Measure.integral_comp_div, smul_eq_mul, abs_of_pos hμ,
    hρ.integral_eq_one, mul_one, inv_mul_cancel₀ hμ.ne']

/-- Integrability of $t \mapsto |t|\,\rho_\mu(t)$ for $\mu > 0$. -/
theorem integrable_abs_mul_cmRescaledKernel (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun t : ℝ ↦ |t| * cmRescaledKernel ρ μ t) volume := by
  have hcongr : (fun t : ℝ ↦ |t| * cmRescaledKernel ρ μ t) = fun t ↦ |t / μ| * ρ (t / μ) := by
    ext t; rw [cmRescaledKernel_apply, abs_div, abs_of_pos hμ]; ring
  rw [hcongr]; exact hρ.integrable_abs_mul.comp_div hμ.ne'

/-- Integrability of $t \mapsto t\,\rho_\mu(t)$ for $\mu > 0$. -/
theorem integrable_id_mul_cmRescaledKernel (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun t : ℝ ↦ t * cmRescaledKernel ρ μ t) volume := by
  refine (hρ.integrable_abs_mul_cmRescaledKernel hμ).mono'
    (continuous_id.aestronglyMeasurable.mul
      (hρ.integrable_cmRescaledKernel hμ).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ.cmRescaledKernel_nonneg hμ t)]

/-- Integrability of the absolute-value convolution integrand $t \mapsto |x - t|\,\rho_\mu(t)$
for $\mu > 0$. -/
theorem integrable_abs_sub_mul_cmRescaledKernel (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ)
    (x : ℝ) :
    Integrable (fun t : ℝ ↦ |x - t| * cmRescaledKernel ρ μ t) volume := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ |x - t| * cmRescaledKernel ρ μ t) volume :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (hρ.integrable_cmRescaledKernel hμ).aestronglyMeasurable
  refine (((hρ.integrable_cmRescaledKernel hμ).const_mul |x|).add
      (hρ.integrable_abs_mul_cmRescaledKernel hμ)).mono' hmeas (Eventually.of_forall fun t ↦ ?_)
  have hnn := hρ.cmRescaledKernel_nonneg hμ t
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hnn]
  calc |x - t| * cmRescaledKernel ρ μ t
      ≤ (|x| + |t|) * cmRescaledKernel ρ μ t := mul_le_mul_of_nonneg_right (abs_sub x t) hnn
    _ = _ := add_mul _ _ _

/-- First derivative of $\widehat{\phi}_\rho(\mu, \cdot)$ via the rescaled kernel CDF. -/
theorem hasDerivAt_cmPlusSmooth (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    HasDerivAt (cmPlusSmooth ρ μ) (∫ t in Iic x, cmRescaledKernel ρ μ t) x :=
  (hasDerivAt_lowerTruncLinearIntegral (hρ.integrable_cmRescaledKernel hμ)
    (hρ.integrable_id_mul_cmRescaledKernel hμ) x).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ cmPlusSmooth_eq_lowerTruncLinearIntegral ρ μ z)

/-- First derivative of $\widehat{\phi}_\rho(\mu, \cdot)$ in unscaled density coordinates:
$\partial_x \widehat{\phi}_\rho(\mu, x) = \int_{(-\infty, x/\mu]} \rho(s)\,\mathrm{d}s$. -/
theorem hasDerivAt_cmPlusSmooth_div (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    HasDerivAt (cmPlusSmooth ρ μ) (∫ s in Iic (x / μ), ρ s) x := by
  rw [← setIntegral_Iic_cmRescaledKernel hμ x]; exact hρ.hasDerivAt_cmPlusSmooth hμ x

/-- Closed-form `deriv` of $\widehat{\phi}_\rho(\mu, \cdot)$ via $\rho_\mu$. -/
theorem deriv_cmPlusSmooth_eq (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    deriv (cmPlusSmooth ρ μ) x = ∫ t in Iic x, cmRescaledKernel ρ μ t :=
  (hρ.hasDerivAt_cmPlusSmooth hμ x).deriv

/-- Closed-form `deriv` of $\widehat{\phi}_\rho(\mu, \cdot)$ via $\rho$. -/
theorem deriv_cmPlusSmooth_eq_div (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    deriv (cmPlusSmooth ρ μ) x = ∫ s in Iic (x / μ), ρ s :=
  (hρ.hasDerivAt_cmPlusSmooth_div hμ x).deriv

/-- Range bound $\partial_x \widehat{\phi}_\rho(\mu, x) \in [0, 1]$ for $\mu > 0$. -/
theorem deriv_cmPlusSmooth_mem_Icc (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    deriv (cmPlusSmooth ρ μ) x ∈ Icc (0 : ℝ) 1 := by
  rw [hρ.deriv_cmPlusSmooth_eq_div hμ x]
  refine ⟨setIntegral_nonneg measurableSet_Iic fun s _ ↦ hρ.nonneg s, ?_⟩
  calc ∫ s in Iic (x / μ), ρ s ≤ ∫ s : ℝ, ρ s :=
        setIntegral_le_integral hρ.integrable (Eventually.of_forall hρ.nonneg)
    _ = 1 := hρ.integral_eq_one

/-- Continuity of $x \mapsto \partial_x \widehat{\phi}_\rho(\mu, x)$. -/
theorem continuous_deriv_cmPlusSmooth (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ) :
    Continuous (deriv (cmPlusSmooth ρ μ)) :=
  ((continuous_setIntegral_Iic hρ.integrable).comp (continuous_id.div_const μ)).congr fun x ↦
    (hρ.deriv_cmPlusSmooth_eq_div hμ x).symm

/-- Global $C^1$ regularity of $x \mapsto \widehat{\phi}_\rho(\mu, x)$ for $\mu > 0$. -/
theorem contDiff_one_cmPlusSmooth (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ 1 (cmPlusSmooth ρ μ) :=
  contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hρ.hasDerivAt_cmPlusSmooth_div hμ x).differentiableAt,
      hρ.continuous_deriv_cmPlusSmooth hμ⟩

/-- Global convexity of $x \mapsto \widehat{\phi}_\rho(\mu, x)$ on $\mathbb{R}$ for $\mu > 0$. -/
theorem convexOn_cmPlusSmooth (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ) :
    ConvexOn ℝ univ (cmPlusSmooth ρ μ) := by
  refine MonotoneOn.convexOn_of_deriv convex_univ
    (hρ.contDiff_one_cmPlusSmooth hμ).continuous.continuousOn ?_ ?_
  · rw [interior_univ]
    exact fun x _ ↦ (hρ.hasDerivAt_cmPlusSmooth_div hμ x).differentiableAt.differentiableWithinAt
  · intro x _ y _ hxy
    rw [hρ.deriv_cmPlusSmooth_eq_div hμ x, hρ.deriv_cmPlusSmooth_eq_div hμ y]
    exact setIntegral_mono_set hρ.integrable.integrableOn (Eventually.of_forall hρ.nonneg)
      (Eventually.of_forall (Iic_subset_Iic.mpr (div_le_div_of_nonneg_right hxy hμ.le)))

/-- Linearized lower-half-line integral expansion
$\int_{(-\infty, u]} (u - s)\,\rho(s)\,\mathrm{d}s = u \int_{(-\infty, u]} \rho(s)\,\mathrm{d}s -
\int_{(-\infty, u]} s\,\rho(s)\,\mathrm{d}s$. -/
theorem setIntegral_Iic_sub_mul_eq (hρ : IsFirstMomentDensity ρ) (u : ℝ) :
    ∫ s in Iic u, (u - s) * ρ s = u * (∫ s in Iic u, ρ s) - ∫ s in Iic u, s * ρ s := by
  rw [show (fun s ↦ (u - s) * ρ s) = fun s ↦ u * ρ s - s * ρ s by ext s; ring,
    integral_sub (hρ.integrable.integrableOn.const_mul u) hρ.integrable_id_mul.integrableOn,
    integral_const_mul]

/-- Two-sided uniform approximation bound for $\widehat{\phi}_\rho(\mu, x)$:
$-D_2(\rho)\,\mu \le \widehat{\phi}_\rho(\mu, x) - \max(x, 0) \le D_1(\rho)\,\mu$. -/
theorem cmPlusSmooth_sub_max_mem_Icc (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    cmPlusSmooth ρ μ x - max x 0 ∈ Icc (-cmPosMeanExcess ρ * μ) (cmLowerMoment ρ * μ) := by
  rw [cmPlusSmooth_eq_mul_integral_Iic ρ hμ x]
  set u : ℝ := x / μ
  have hx : x = μ * u := (mul_div_cancel₀ x hμ.ne').symm
  rcases le_or_gt u 0 with hu | hu
  · have hxmax : max x 0 = 0 :=
      max_eq_right (by rw [hx]; exact mul_nonpos_of_nonneg_of_nonpos hμ.le hu)
    rw [hxmax, sub_zero]
    constructor
    · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (cmPosMeanExcess_nonneg ρ)) hμ.le).trans
        (mul_nonneg hμ.le (setIntegral_nonneg measurableSet_Iic fun s hs ↦
          mul_nonneg (sub_nonneg.mpr hs) (hρ.nonneg s)))
    · rw [mul_comm (cmLowerMoment ρ) μ]
      refine mul_le_mul_of_nonneg_left ?_ hμ.le
      have hsub : ∫ s in Iic u, (u - s) * ρ s ≤ ∫ s in Iic u, |s| * ρ s := by
        refine setIntegral_mono_on
          (((hρ.integrable.const_mul u).sub hρ.integrable_id_mul).integrableOn.congr_fun
            (fun s _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Iic)
          hρ.integrable_abs_mul.integrableOn measurableSet_Iic fun s hs ↦ ?_
        rw [abs_of_nonpos (hs.trans hu)]
        exact mul_le_mul_of_nonneg_right (by linarith) (hρ.nonneg s)
      exact hsub.trans (setIntegral_mono_set hρ.integrable_abs_mul.integrableOn
        (Eventually.of_forall fun s ↦ mul_nonneg (abs_nonneg s) (hρ.nonneg s))
        (Eventually.of_forall (Iic_subset_Iic.mpr hu)))
  · have hxmax : max x 0 = μ * u := by
      rw [max_eq_left (by rw [hx]; exact mul_nonneg hμ.le hu.le), hx]
    rw [hxmax, ← mul_sub]
    have hsplit_ρ : (∫ s in Iic u, ρ s) + (∫ s in Ioi u, ρ s) = 1 := by
      rw [intervalIntegral.integral_Iic_add_Ioi hρ.integrable.integrableOn
        hρ.integrable.integrableOn, hρ.integral_eq_one]
    have hsplit_id : (∫ s in Iic u, s * ρ s) + (∫ s in Ioi u, s * ρ s) = ∫ s : ℝ, s * ρ s :=
      intervalIntegral.integral_Iic_add_Ioi hρ.integrable_id_mul.integrableOn
        hρ.integrable_id_mul.integrableOn
    have hmul_ρ := congr_arg (u * ·) hsplit_ρ
    rw [mul_add, mul_one] at hmul_ρ
    have hid_sub : (∫ s in Iic u, (u - s) * ρ s) - u =
        -(∫ s in Iic u, s * ρ s) - u * ∫ s in Ioi u, ρ s := by
      rw [setIntegral_Iic_sub_mul_eq hρ u]; linarith
    constructor
    · rw [show -cmPosMeanExcess ρ * μ = μ * (-cmPosMeanExcess ρ) by ring]
      refine mul_le_mul_of_nonneg_left ?_ hμ.le
      have htail : 0 ≤ ∫ s in Ioi u, (s - u) * ρ s :=
        setIntegral_nonneg measurableSet_Ioi fun s hs ↦
          mul_nonneg (sub_nonneg.mpr (mem_Ioi.mp hs).le) (hρ.nonneg s)
      have htail_eq : ∫ s in Ioi u, (s - u) * ρ s =
          (∫ s in Ioi u, s * ρ s) - u * ∫ s in Ioi u, ρ s := by
        rw [show (fun s ↦ (s - u) * ρ s) = fun s ↦ s * ρ s - u * ρ s by ext s; ring,
          integral_sub hρ.integrable_id_mul.integrableOn
            (hρ.integrable.integrableOn.const_mul u), integral_const_mul]
      have hmean : -(∫ s : ℝ, s * ρ s) ≥ -cmPosMeanExcess ρ := neg_le_neg (le_max_left _ _)
      linarith [hid_sub, hsplit_id, htail, htail_eq, hmean]
    · rw [mul_comm (cmLowerMoment ρ) μ]
      refine mul_le_mul_of_nonneg_left ?_ hμ.le
      have hsplit_0u : (∫ s in Iic (0 : ℝ), s * ρ s) + (∫ s in Ioc (0 : ℝ) u, s * ρ s) =
          ∫ s in Iic u, s * ρ s := by
        rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hρ.integrable_id_mul.integrableOn hρ.integrable_id_mul.integrableOn,
          Iic_union_Ioc_eq_Iic hu.le]
      have hneg_Iic0 : -(∫ s in Iic (0 : ℝ), s * ρ s) = cmLowerMoment ρ := by
        rw [cmLowerMoment_apply, ← integral_neg]
        exact setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by rw [abs_of_nonpos hs, neg_mul]
      have hIoc_nn : 0 ≤ ∫ s in Ioc (0 : ℝ) u, s * ρ s :=
        setIntegral_nonneg measurableSet_Ioc fun s hs ↦ mul_nonneg hs.1.le (hρ.nonneg s)
      have hIoi_nn : 0 ≤ u * ∫ s in Ioi u, ρ s :=
        mul_nonneg hu.le (setIntegral_nonneg measurableSet_Ioi fun s _ ↦ hρ.nonneg s)
      linarith [hid_sub, hsplit_0u, hneg_Iic0, hIoc_nn, hIoi_nn]

/-- Second derivative of $\widehat{\phi}_\rho(\mu, \cdot)$ at a continuity point $x_0 / \mu$
of $\rho$. -/
theorem hasDerivAt_deriv_cmPlusSmooth (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ)
    {x₀ : ℝ} (hcont : ContinuousAt ρ (x₀ / μ)) :
    HasDerivAt (deriv (cmPlusSmooth ρ μ)) (cmRescaledKernel ρ μ x₀) x₀ := by
  have hd := (hasDerivAt_setIntegral_Iic_of_continuousAt hρ.integrable hcont).comp x₀
    ((hasDerivAt_id' x₀).div_const μ)
  rw [cmRescaledKernel_apply, mul_comm]
  refine (hd.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ hρ.deriv_cmPlusSmooth_eq_div hμ x)).congr_deriv ?_
  rw [one_div]

/-- Second iterated derivative formula at a continuity point $x_0 / \mu$ of $\rho$. -/
theorem iteratedDeriv_two_cmPlusSmooth (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ)
    {x₀ : ℝ} (hcont : ContinuousAt ρ (x₀ / μ)) :
    iteratedDeriv 2 (cmPlusSmooth ρ μ) x₀ = cmRescaledKernel ρ μ x₀ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hρ.hasDerivAt_deriv_cmPlusSmooth hμ hcont).deriv

/-- Global $C^2$ regularity of $x \mapsto \widehat{\phi}_\rho(\mu, x)$ when $\rho$ is
continuous. -/
theorem contDiff_two_cmPlusSmooth (hρ : IsFirstMomentDensity ρ) (hcont : Continuous ρ)
    {μ : ℝ} (hμ : 0 < μ) :
    ContDiff ℝ 2 (cmPlusSmooth ρ μ) := by
  change ContDiff ℝ ((1 : ℕ∞) + 1) (cmPlusSmooth ρ μ)
  rw [contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hρ.hasDerivAt_cmPlusSmooth_div hμ x).differentiableAt,
    fun htop ↦ absurd htop (by decide), contDiff_one_iff_deriv.mpr
      ⟨fun x ↦ (hρ.hasDerivAt_deriv_cmPlusSmooth hμ hcont.continuousAt).differentiableAt, ?_⟩⟩
  have hderiv2 : deriv (deriv (cmPlusSmooth ρ μ)) = cmRescaledKernel ρ μ :=
    funext fun x ↦ (hρ.hasDerivAt_deriv_cmPlusSmooth hμ hcont.continuousAt).deriv
  rw [hderiv2]
  exact continuous_const.mul (hcont.comp (continuous_id.div_const μ))

/-- Strict positivity of the first absolute moment $\kappa(\rho) > 0$. -/
theorem cmFirstMoment_pos (hρ : IsFirstMomentDensity ρ) : 0 < cmFirstMoment ρ := by
  refine lt_of_le_of_ne (cmFirstMoment_nonneg hρ.nonneg) fun heq ↦ ?_
  have hzero : (fun x : ℝ ↦ |x| * ρ x) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (abs_nonneg x) (hρ.nonneg x))
      hρ.integrable_abs_mul).mp heq.symm
  have hρ_ae : ρ =ᵐ[volume] 0 := by
    filter_upwards [hzero, mem_ae_iff.mpr (by simp : volume ({(0 : ℝ)}ᶜ)ᶜ = 0)] with x hx hne
    exact (mul_eq_zero.mp hx).resolve_left (abs_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hne))
  have hint0 : ∫ x : ℝ, ρ x = 0 := by rw [integral_congr_ae hρ_ae]; simp
  linarith [hρ.integral_eq_one]

/-- Domination $D_1(\rho) \le \kappa(\rho)$. -/
theorem cmLowerMoment_le_cmFirstMoment (hρ : IsFirstMomentDensity ρ) :
    cmLowerMoment ρ ≤ cmFirstMoment ρ :=
  setIntegral_le_integral hρ.integrable_abs_mul
    (Eventually.of_forall fun x ↦ mul_nonneg (abs_nonneg x) (hρ.nonneg x))

/-- Domination $D_2(\rho) \le \kappa(\rho)$. -/
theorem cmPosMeanExcess_le_cmFirstMoment (hρ : IsFirstMomentDensity ρ) :
    cmPosMeanExcess ρ ≤ cmFirstMoment ρ :=
  max_le (integral_mono hρ.integrable_id_mul hρ.integrable_abs_mul
    fun x ↦ mul_le_mul_of_nonneg_right (le_abs_self x) (hρ.nonneg x))
    (cmFirstMoment_nonneg hρ.nonneg)

/-- Symmetric uniform bound $|\widehat{\phi}_\rho(\mu, x) - \max(x, 0)| \le \kappa(\rho)\,\mu$. -/
theorem abs_cmPlusSmooth_sub_max_le (hρ : IsFirstMomentDensity ρ) {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    |cmPlusSmooth ρ μ x - max x 0| ≤ cmFirstMoment ρ * μ := by
  have hmem := hρ.cmPlusSmooth_sub_max_mem_Icc hμ x
  refine abs_le.mpr ⟨?_, hmem.2.trans (mul_le_mul_of_nonneg_right
    hρ.cmLowerMoment_le_cmFirstMoment hμ.le)⟩
  calc -(cmFirstMoment ρ * μ) = -cmFirstMoment ρ * μ := by ring
    _ ≤ -cmPosMeanExcess ρ * μ :=
      mul_le_mul_of_nonneg_right (neg_le_neg hρ.cmPosMeanExcess_le_cmFirstMoment) hμ.le
    _ ≤ cmPlusSmooth ρ μ x - max x 0 := hmem.1

/-- Joint convergence $\widehat{\phi}_\rho(\mu_k, x_k) \to \max(x, 0)$ whenever $x_k \to x$ and
$\mu_k \to 0^+$. -/
theorem tendsto_cmPlusSmooth (hρ : IsFirstMomentDensity ρ) {ι : Type*} {l : Filter ι}
    {xk μk : ι → ℝ} {x : ℝ} (hxk : Tendsto xk l (𝓝 x))
    (hμ_pos : ∀ᶠ k in l, 0 < μk k) (hμk : Tendsto μk l (𝓝 0)) :
    Tendsto (fun k ↦ cmPlusSmooth ρ (μk k) (xk k)) l (𝓝 (max x 0)) := by
  have hmax : Tendsto (fun k ↦ max (xk k) 0) l (𝓝 (max x 0)) :=
    (continuous_id.max continuous_const).continuousAt.tendsto.comp hxk
  have hdiff : Tendsto (fun k ↦ cmPlusSmooth ρ (μk k) (xk k) - max (xk k) 0) l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (g := fun k ↦ cmFirstMoment ρ * μk k) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hμ_pos.mono fun k hk ↦ by
        simpa [Real.norm_eq_abs] using hρ.abs_cmPlusSmooth_sub_max_le hk (xk k))
      (by simpa [mul_zero] using hμk.const_mul (cmFirstMoment ρ)))
  simpa using hdiff.add hmax

/-- Gradient consistency for $x > 0$: $\partial_x \widehat{\phi}_\rho(\mu_k, x_k) \to 1$. -/
theorem tendsto_deriv_cmPlusSmooth_of_pos (hρ : IsFirstMomentDensity ρ) {ι : Type*} {l : Filter ι}
    {xk μk : ι → ℝ} {x : ℝ} (hx : 0 < x) (hxk : Tendsto xk l (𝓝 x))
    (hμ_pos : ∀ᶠ k in l, 0 < μk k) (hμk : Tendsto μk l (𝓝 0)) :
    Tendsto (fun k ↦ deriv (cmPlusSmooth ρ (μk k)) (xk k)) l (𝓝 1) := by
  have hdiv := tendsto_div_atTop_of_pos hx hxk hμ_pos hμk
  have hIci : Tendsto (fun k ↦ ∫ s in Ici (xk k / μk k), ρ s) l (𝓝 0) :=
    (tendsto_integral_Ici_zero (f := ρ) (μ := volume) (a := id) tendsto_id).comp hdiv
  have hlim : Tendsto (fun k ↦ (1 : ℝ) - ∫ s in Ici (xk k / μk k), ρ s) l (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hIci
  refine hlim.congr' (hμ_pos.mono fun k hk ↦ ?_)
  dsimp only
  rw [hρ.deriv_cmPlusSmooth_eq_div hk (xk k)]
  have hsum : (∫ s in Iic (xk k / μk k), ρ s) + (∫ s in Ici (xk k / μk k), ρ s) = 1 := by
    rw [integral_Ici_eq_integral_Ioi, intervalIntegral.integral_Iic_add_Ioi
      hρ.integrable.integrableOn hρ.integrable.integrableOn, hρ.integral_eq_one]
  linarith

/-- Gradient consistency for $x < 0$: $\partial_x \widehat{\phi}_\rho(\mu_k, x_k) \to 0$. -/
theorem tendsto_deriv_cmPlusSmooth_of_neg (hρ : IsFirstMomentDensity ρ) {ι : Type*} {l : Filter ι}
    {xk μk : ι → ℝ} {x : ℝ} (hx : x < 0) (hxk : Tendsto xk l (𝓝 x))
    (hμ_pos : ∀ᶠ k in l, 0 < μk k) (hμk : Tendsto μk l (𝓝 0)) :
    Tendsto (fun k ↦ deriv (cmPlusSmooth ρ (μk k)) (xk k)) l (𝓝 0) := by
  have hdiv := tendsto_div_atBot_of_neg hx hxk hμ_pos hμk
  have hIic : Tendsto (fun k ↦ ∫ s in Iic (xk k / μk k), ρ s) l (𝓝 0) :=
    (tendsto_integral_Iic_zero (f := ρ) (μ := volume) (a := id) tendsto_id).comp hdiv
  exact hIic.congr' (hμ_pos.mono fun k hk ↦ by
    dsimp only; exact (hρ.deriv_cmPlusSmooth_eq_div hk (xk k)).symm)

/-- Every cluster point of $\partial_x \widehat{\phi}_\rho(\mu_k, x_k)$ belongs to $[0, 1] =
\partial \max(0, 0)$. -/
theorem mem_Icc_of_mapClusterPt_deriv_cmPlusSmooth (hρ : IsFirstMomentDensity ρ) {ι : Type*}
    {l : Filter ι} {xk μk : ι → ℝ} (hμ_pos : ∀ᶠ k in l, 0 < μk k) {g : ℝ}
    (hg : MapClusterPt g l fun k ↦ deriv (cmPlusSmooth ρ (μk k)) (xk k)) :
    g ∈ Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_mapClusterPt hg
    (hμ_pos.mono fun k hk ↦ hρ.deriv_cmPlusSmooth_mem_Icc hk (xk k))

/-- Realization of `BoxProjection.IsMaxZeroSmoothingWith` with constant $\kappa(\rho)$ for every
first-moment probability density. -/
theorem isMaxZeroSmoothingWith_cmPlusSmooth (hρ : IsFirstMomentDensity ρ) :
    BoxProjection.IsMaxZeroSmoothingWith (fun t μ ↦ cmPlusSmooth ρ μ t) (cmFirstMoment ρ) := by
  refine ⟨hρ.cmFirstMoment_pos, fun μ hμ ↦ hρ.contDiff_one_cmPlusSmooth hμ,
    fun t μ hμ ↦ hρ.abs_cmPlusSmooth_sub_max_le hμ t, fun t s μ hs hμ_pos hμ g hg ↦ ?_⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [BoxProjection.clarkeSubdiff_max_zero_of_neg ht]
    simpa using eq_of_tendsto_of_mapClusterPt
      (hρ.tendsto_deriv_cmPlusSmooth_of_neg ht hs (Eventually.of_forall hμ_pos) hμ) hg
  · rw [BoxProjection.clarkeSubdiff_max_zero_zero]
    simpa using hρ.mem_Icc_of_mapClusterPt_deriv_cmPlusSmooth (Eventually.of_forall hμ_pos) hg
  · rw [BoxProjection.clarkeSubdiff_max_zero_of_pos ht]
    simpa using eq_of_tendsto_of_mapClusterPt
      (hρ.tendsto_deriv_cmPlusSmooth_of_pos ht hs (Eventually.of_forall hμ_pos) hμ) hg

/-- Every first-moment probability density defines a Chen–Mangasarian smoothing function
`BoxProjection.IsMaxZeroSmoothing` for $\max(\cdot, 0)$. -/
theorem isMaxZeroSmoothing_cmPlusSmooth (hρ : IsFirstMomentDensity ρ) :
    BoxProjection.IsMaxZeroSmoothing (fun t μ ↦ cmPlusSmooth ρ μ t) :=
  hρ.isMaxZeroSmoothingWith_cmPlusSmooth.isMaxZeroSmoothing

end IsFirstMomentDensity

end PlusCalculus

/-! ### Section 3: Asymmetric and Heavy-Tailed Witnesses -/

section Witnesses

/-- Active asymmetric witness: `causalExpDensity` is a first-moment probability density that is
not symmetric. -/
theorem isFirstMomentDensity_causalExpDensity : IsFirstMomentDensity causalExpDensity := by
  have heq : causalExpDensity =ᵐ[volume] (Ioi (0 : ℝ)).indicator (fun w ↦ Real.exp (-w)) := by
    filter_upwards [mem_ae_iff.mpr (by simp : volume ({(0 : ℝ)}ᶜ)ᶜ = 0)] with w hw
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hw) with hlt | hgt
    · simp [causalExpDensity_apply, not_le.mpr hlt, not_lt.mpr hlt.le]
    · simp [causalExpDensity_apply, hgt.le, hgt]
  have hint : Integrable causalExpDensity volume :=
    ((integrableOn_exp_neg_Ioi 0).integrable_indicator measurableSet_Ioi).congr heq.symm
  have hint_eq : ∫ x : ℝ, causalExpDensity x = 1 := by
    rw [integral_congr_ae heq, integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi_zero]
  have hint_abs : Integrable (fun x : ℝ ↦ |x| * causalExpDensity x) volume := by
    have hmul : (fun x : ℝ ↦ |x| * causalExpDensity x) =ᵐ[volume]
        (Ioi (0 : ℝ)).indicator (fun x : ℝ ↦ x * Real.exp (-x)) := by
      filter_upwards [mem_ae_iff.mpr (by simp : volume ({(0 : ℝ)}ᶜ)ᶜ = 0)] with w hw
      rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hw) with hlt | hgt
      · simp [causalExpDensity_apply, not_le.mpr hlt, not_lt.mpr hlt.le]
      · simp [causalExpDensity_apply, hgt.le, hgt, abs_of_pos hgt]
    have hdom : IntegrableOn (fun x : ℝ ↦ 2 * Real.exp ((-1 / 2) * x)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) 0).const_mul 2
    have hpow : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x)) (Ioi 0) := by
      refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := mem_Ioi.mp hx
      have hexp : x ≤ 2 * Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx0.le (Real.exp_pos _).le)]
      calc x * Real.exp (-x) ≤ (2 * Real.exp (x / 2)) * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = 2 * Real.exp ((-1 / 2) * x) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    exact (hpow.integrable_indicator measurableSet_Ioi).congr hmul.symm
  exact ⟨hint, fun x ↦ by rw [causalExpDensity_apply]; split_ifs <;> [exact (Real.exp_pos _).le;
    exact le_rfl], hint_eq, hint_abs⟩

/-- Separation witness: `causalExpDensity` fails `IsSymmetricSmoothingDensity`. -/
theorem not_isSymmetricSmoothingDensity_causalExpDensity :
    ¬ IsSymmetricSmoothingDensity causalExpDensity := by
  intro h
  have heq := h.neg_eq 1
  simp only [causalExpDensity_apply, show ¬ (0 : ℝ) ≤ -1 by norm_num, ↓reduceIte,
    show (0 : ℝ) ≤ 1 by norm_num] at heq
  exact (Real.exp_pos (-1)).ne heq

/-- Heavy-tailed symmetric probability density $\rho_{\mathrm{tail}}(x) =
\frac{1}{2 x^2}\mathbf{1}_{|x| \ge 1}$ of unit integral that lacks a finite first moment. -/
def paretoTwoDensity (x : ℝ) : ℝ := if 1 ≤ |x| then (2 * x ^ 2)⁻¹ else 0

/-- Definitional formula for `MeasureTheory.paretoTwoDensity`. -/
theorem paretoTwoDensity_def :
    paretoTwoDensity = fun x : ℝ ↦ if 1 ≤ |x| then (2 * x ^ 2)⁻¹ else 0 := by rfl

/-- Pointwise evaluation of `MeasureTheory.paretoTwoDensity`. -/
@[simp, grind =]
theorem paretoTwoDensity_apply (x : ℝ) :
    paretoTwoDensity x = if 1 ≤ |x| then (2 * x ^ 2)⁻¹ else 0 := by rfl

/-- Unit-mass normalization $\int_{\mathbb{R}} \rho_{\mathrm{tail}}(x)\,\mathrm{d}x = 1$. -/
theorem paretoTwoDensity_integral_eq_one : ∫ x : ℝ, paretoTwoDensity x = 1 := by
  have heq : paretoTwoDensity =
      fun x : ℝ ↦ (fun u : ℝ ↦ if 1 ≤ u then (2 * u ^ 2)⁻¹ else 0) |x| := by
    ext x; simp only [paretoTwoDensity_apply, sq_abs]
  rw [heq, integral_comp_abs]
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hint1 : IntegrableOn (fun x : ℝ ↦ (2 : ℝ)⁻¹ * x ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul (2 : ℝ)⁻¹
  have hcongr1 : EqOn (fun x : ℝ ↦ if 1 ≤ x then (2 * x ^ 2)⁻¹ else 0)
      (fun x : ℝ ↦ (2 : ℝ)⁻¹ * x ^ (-2 : ℝ)) (Ioi 1) := fun x hx ↦ by
    have hx1 : 1 ≤ x := (mem_Ioi.mp hx).le
    have hx0 : 0 < x := lt_trans zero_lt_one (mem_Ioi.mp hx)
    dsimp only
    simp only [hx1, ↓reduceIte]
    rw [Real.rpow_neg hx0.le, Real.rpow_two, mul_inv, mul_comm]
  have hae : (fun x : ℝ ↦ if 1 ≤ x then (2 * x ^ 2)⁻¹ else 0) =ᵐ[volume.restrict (Ioc 0 1)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (mem_ae_iff.mpr (by simp : volume ({(1 : ℝ)}ᶜ)ᶜ = 0))] with x hx hne
    simp [not_le.mpr (lt_of_le_of_ne hx.2 (Set.mem_compl_singleton_iff.mp hne))]
  have hint_full : IntegrableOn (fun x : ℝ ↦ if 1 ≤ x then (2 * x ^ 2)⁻¹ else 0) (Ioi 0) := by
    rw [hsplit]
    exact IntegrableOn.union (Integrable.congr integrableOn_zero hae.symm)
      (hint1.congr_fun hcongr1.symm measurableSet_Ioi)
  rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint_full.mono_set Ioc_subset_Ioi_self) (hint_full.mono_set (Ioi_subset_Ioi zero_le_one)),
    integral_congr_ae hae, show ∫ _ in Ioc (0 : ℝ) 1, (0 : ℝ → ℝ) _ = 0 from integral_zero _ _,
    zero_add, setIntegral_congr_fun measurableSet_Ioi hcongr1, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]
  norm_num

/-- Negative witness: `paretoTwoDensity` is a nonnegative probability density of integral `1`
that fails `IsFirstMomentDensity` because its first absolute moment diverges. -/
theorem not_isFirstMomentDensity_paretoTwoDensity : ¬ IsFirstMomentDensity paretoTwoDensity := by
  intro h
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ (2 : ℝ)⁻¹ * x ^ (-1 : ℝ)) (Ioi 1) := by
    refine h.integrable_abs_mul.integrableOn.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    have hx1 : 1 ≤ x := (mem_Ioi.mp hx).le
    have hx0 : 0 < x := lt_trans zero_lt_one (mem_Ioi.mp hx)
    dsimp only
    rw [paretoTwoDensity_apply, abs_of_pos hx0]
    simp only [hx1, ↓reduceIte]
    rw [Real.rpow_neg_one]
    field_simp [hx0.ne']
  have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioi 1) :=
    IntegrableOn.congr_fun (hint_Ioi.const_mul (2 : ℝ)) (fun x _ ↦ by ring) measurableSet_Ioi
  have hlt := (integrableOn_Ioi_rpow_iff (s := (-1 : ℝ)) (t := (1 : ℝ)) zero_lt_one).mp hrpow
  norm_num at hlt

end Witnesses

end MeasureTheory
