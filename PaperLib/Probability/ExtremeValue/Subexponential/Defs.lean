/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ExtremeValue.TailEquivalence
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Pareto

import Mathlib.MeasureTheory.Group.IntegralConvolution

/-!
# Subexponential Densities and Distributions: Foundational Definitions

Foundational definitions and structural APIs for probability densities on `ℝ`, long-tailed
functions (`ℒ_γ` and `ℒ`) and `α`-insensitivity, almost decreasing (`𝒟`) and asymptotically
non-increasing (`𝒜`) tail classes, and `γ`-subexponential densities and probability distributions
(`𝒮_γ` and `𝒮`) together with Esscher exponential tilting, formalized under standard Lean axioms.

## Main definitions

* **Probability densities & measure bridge**: `PaperLib.ProbabilityTheory.IsProbDensity`,
  `PaperLib.ProbabilityTheory.IsPosProbDensity`, `PaperLib.ProbabilityTheory.IsNegProbDensity`,
  `PaperLib.ProbabilityTheory.densityMeasure`, `PaperLib.ProbabilityTheory.upperTailProb`.
* **Long-tailed class `ℒ_γ` & `α`-insensitivity**:
  `PaperLib.ProbabilityTheory.IsLongTailedGamma`, `PaperLib.ProbabilityTheory.IsLongTailedFn`,
  `PaperLib.ProbabilityTheory.IsInsensitive`.
* **Almost decreasing (`𝒟`) & asymptotically non-increasing (`𝒜`)**:
  `PaperLib.ProbabilityTheory.IsAlmostDecreasing`,
  `PaperLib.ProbabilityTheory.IsAsymptoticNonIncreasing`.
* **`γ`-Subexponential classes (`𝒮_γ`, `𝒮`) & exponential tilt**:
  `PaperLib.ProbabilityTheory.expMoment`, `PaperLib.ProbabilityTheory.measureExpMoment`,
  `PaperLib.ProbabilityTheory.IsSubexpDensityGamma`,
  `PaperLib.ProbabilityTheory.IsSubexpDensity`,
  `PaperLib.ProbabilityTheory.IsSubexpMeasureGamma`,
  `PaperLib.ProbabilityTheory.IsSubexpMeasure` (factored onto
  `ProbabilityTheory.HasSubexponentialRightTail`), `PaperLib.ProbabilityTheory.expTilt`.

## Main results

* **Density & convolution bridge**:
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_densityMeasure`,
  `PaperLib.ProbabilityTheory.upperTailProb_eq_measureReal_Ioi`,
  `PaperLib.ProbabilityTheory.upperTailProb_densityMeasure`,
  `PaperLib.ProbabilityTheory.convolution_comm_real`,
  `PaperLib.ProbabilityTheory.convolution_eq_integral_sub`,
  `PaperLib.ProbabilityTheory.convolution_nonneg`,
  `PaperLib.ProbabilityTheory.convolution_eq_zero_of_lt_zero`,
  `PaperLib.ProbabilityTheory.convolution_eq_setIntegral_Icc_of_pos`,
  `PaperLib.ProbabilityTheory.convolution_eq_setIntegral_Ioc_of_pos`,
  `PaperLib.ProbabilityTheory.convolution_eq_intervalIntegral_of_pos`,
  `PaperLib.ProbabilityTheory.measurable_convolution`,
  `PaperLib.ProbabilityTheory.isProbDensity_convolution`,
  `PaperLib.ProbabilityTheory.isPosProbDensity_convolution`,
  `PaperLib.ProbabilityTheory.densityMeasure_conv`.
* **Long-tailed & insensitivity stability**:
  `PaperLib.ProbabilityTheory.isLongTailedFn_iff`,
  `PaperLib.ProbabilityTheory.isLongTailedFn_upperTailProb_iff`,
  `PaperLib.ProbabilityTheory.hasLongRightTail_iff_isLongTailedFn_upperTailProb`,
  `PaperLib.ProbabilityTheory.IsLongTailedGamma.eventually_pos`,
  `PaperLib.ProbabilityTheory.IsLongTailedGamma.const_mul`,
  `PaperLib.ProbabilityTheory.IsLongTailedFn.shift_add`,
  `PaperLib.ProbabilityTheory.IsLongTailedFn.of_isEquivalent`,
  `PaperLib.ProbabilityTheory.IsInsensitive.eventually_pos_alpha`,
  `PaperLib.ProbabilityTheory.IsInsensitive.const_mul`,
  `PaperLib.ProbabilityTheory.IsInsensitive.of_isEquivalent`,
  `PaperLib.ProbabilityTheory.IsInsensitive.mono`.
* **Monotonicity hierarchy (`𝒜 ⊆ 𝒟`)**:
  `PaperLib.ProbabilityTheory.IsAlmostDecreasing.const_mul`,
  `PaperLib.ProbabilityTheory.IsAlmostDecreasing.of_isEquivalent`,
  `PaperLib.ProbabilityTheory.IsAlmostDecreasing.of_antitoneOn`,
  `PaperLib.ProbabilityTheory.IsAsymptoticNonIncreasing.isAlmostDecreasing`,
  `PaperLib.ProbabilityTheory.IsAsymptoticNonIncreasing.of_antitoneOn`,
  `PaperLib.ProbabilityTheory.IsAsymptoticNonIncreasing.const_mul`.
* **Exponential moments & Esscher tilting**:
  `PaperLib.ProbabilityTheory.measureExpMoment_densityMeasure`,
  `PaperLib.ProbabilityTheory.expMoment_zero`,
  `PaperLib.ProbabilityTheory.expMoment_pos_of_isProbDensity`,
  `PaperLib.ProbabilityTheory.isSubexpDensity_iff`,
  `PaperLib.ProbabilityTheory.isSubexpMeasure_iff_hasSubexponentialRightTail`,
  `PaperLib.ProbabilityTheory.isSubexpMeasure_iff`,
  `PaperLib.ProbabilityTheory.isProbDensity_expTilt`,
  `PaperLib.ProbabilityTheory.isPosProbDensity_expTilt`,
  `PaperLib.ProbabilityTheory.integrable_exp_mul_expTilt`,
  `PaperLib.ProbabilityTheory.expMoment_expTilt_eq_inv`,
  `PaperLib.ProbabilityTheory.expTilt_convolution_eq`.
* **Benchmark witnesses**: `PaperLib.ProbabilityTheory.isLongTailedGamma_exponentialPDFReal`,
  `PaperLib.ProbabilityTheory.not_isLongTailedFn_exponentialPDFReal`,
  `PaperLib.ProbabilityTheory.isLongTailedFn_paretoPDFReal`,
  `PaperLib.ProbabilityTheory.isAsymptoticNonIncreasing_paretoPDFReal`.

## References

* S. Foss, D. Korshunov, and S. Zachary, *An Introduction to Heavy-Tailed and Subexponential
  Distributions*, 2nd ed., Springer, 2013 (`doi:10.1007/978-1-4614-7101-1`).
* N. H. Bingham, C. M. Goldie, and J. L. Teugels, *Regular Variation*, Cambridge University
  Press, 1989 (`doi:10.1017/cbo9780511721434`).
* V. P. Chistyakov, *A theorem on sums of independent positive random variables and its
  applications to branching random processes*, Theory Probab. Appl. 9 (1964), 640-648
  (`doi:10.1137/1109088`).
* C. Klüppelberg, *Subexponential distributions and integrated tails*, J. Appl. Probab. 25 (1988),
  132-141 (`doi:10.1017/s0021900200040705`).
* C. Klüppelberg, *Subexponential distributions and characterizations of related classes*,
  Probab. Theory Related Fields 82 (1989), 259-269 (`doi:10.1007/bf00354763`).
* T. Watanabe and K. Yamamuro, *Ratio of the tail of an infinitely divisible distribution on the
  line to that of its Lévy measure*, Electron. J. Probab. 15 (2010), 1-35
  (`doi:10.1214/ejp.v15-732`).
* M. Matsui, *Subexponentiality of densities of infinitely divisible distributions*,
  Electron. J. Probab. 28 (2023), 1-29.
* Muneya Matsui, Toshiro Watanabe, *On convolution closure properties of subexponentiality
  approaching from densities*, arXiv:2308.16727 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory _root_.ProbabilityTheory Filter Set
open scoped Topology Convolution ENNReal MeasureTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Probability Densities, Convolutions, and Measure Bridge -/

section Densities

variable {f g h : ℝ → ℝ}

/-- A real-valued function `f : ℝ → ℝ` is a probability density on `ℝ` with respect to Lebesgue
measure if it is Borel measurable, pointwise nonnegative, Lebesgue integrable, and integrates to
`1`. Including `Integrable f volume` explicitly guards Bochner integral totalization. -/
def IsProbDensity (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x, f x = 1

theorem isProbDensity_def (f : ℝ → ℝ) :
    IsProbDensity f ↔ Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x, f x = 1 :=
  Iff.rfl

@[grind =] theorem isProbDensity_iff :
    IsProbDensity f ↔ Measurable f ∧ (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ∫ x, f x = 1 :=
  Iff.rfl

theorem IsProbDensity.measurable (hf : IsProbDensity f) : Measurable f := hf.1

theorem IsProbDensity.nonneg (hf : IsProbDensity f) (x : ℝ) : 0 ≤ f x := hf.2.1 x

theorem IsProbDensity.integrable (hf : IsProbDensity f) : Integrable f volume := hf.2.2.1

theorem IsProbDensity.integral_eq_one (hf : IsProbDensity f) : ∫ x, f x = 1 := hf.2.2.2

theorem IsProbDensity.aemeasurable (hf : IsProbDensity f) : AEMeasurable f volume :=
  hf.measurable.aemeasurable

theorem IsProbDensity.aestronglyMeasurable (hf : IsProbDensity f) :
    AEStronglyMeasurable f volume :=
  hf.measurable.aestronglyMeasurable

/-- A convex combination `x ↦ p * f x + (1 - p) * g x` of probability densities is a probability
density for `0 ≤ p` and `p ≤ 1`. -/
theorem isProbDensity_convex_comb (hf : IsProbDensity f) (hg : IsProbDensity g)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbDensity (fun x ↦ p * f x + (1 - p) * g x) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  refine ⟨(hf.measurable.const_mul p).add (hg.measurable.const_mul (1 - p)),
    fun x ↦ add_nonneg (mul_nonneg hp₀ (hf.nonneg x)) (mul_nonneg h1p (hg.nonneg x)),
    (hf.integrable.const_mul p).add (hg.integrable.const_mul (1 - p)), ?_⟩
  rw [integral_add (hf.integrable.const_mul p) (hg.integrable.const_mul (1 - p)),
    integral_const_mul, integral_const_mul, hf.integral_eq_one, hg.integral_eq_one,
    mul_one, mul_one, add_sub_cancel]

/-- A probability density supported on the nonnegative half-line `ℝ_+ = [0, ∞)`, i.e., vanishing on
`(-∞, 0)`. -/
def IsPosProbDensity (f : ℝ → ℝ) : Prop :=
  IsProbDensity f ∧ ∀ x < 0, f x = 0

theorem isPosProbDensity_def (f : ℝ → ℝ) :
    IsPosProbDensity f ↔ IsProbDensity f ∧ ∀ x < 0, f x = 0 :=
  Iff.rfl

@[grind =] theorem isPosProbDensity_iff :
    IsPosProbDensity f ↔ IsProbDensity f ∧ ∀ x < 0, f x = 0 :=
  Iff.rfl

theorem IsPosProbDensity.isProbDensity (hf : IsPosProbDensity f) : IsProbDensity f := hf.1

theorem IsPosProbDensity.eq_zero_of_neg (hf : IsPosProbDensity f) {x : ℝ} (hx : x < 0) :
    f x = 0 := hf.2 x hx

/-- A convex combination of densities on `[0, ∞)` is a density on `[0, ∞)`. -/
theorem isPosProbDensity_convex_comb (hf : IsPosProbDensity f) (hg : IsPosProbDensity g)
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsPosProbDensity (fun x ↦ p * f x + (1 - p) * g x) :=
  ⟨isProbDensity_convex_comb hf.1 hg.1 hp₀ hp₁, fun x hx ↦ by
    dsimp only
    rw [hf.2 x hx, hg.2 x hx, mul_zero, mul_zero, add_zero]⟩

/-- A probability density supported on the negative half-line `ℝ_- = (-∞, 0)`, i.e., vanishing on
`[0, ∞)`. -/
def IsNegProbDensity (f : ℝ → ℝ) : Prop :=
  IsProbDensity f ∧ ∀ x ≥ 0, f x = 0

theorem isNegProbDensity_def (f : ℝ → ℝ) :
    IsNegProbDensity f ↔ IsProbDensity f ∧ ∀ x ≥ 0, f x = 0 :=
  Iff.rfl

@[grind =] theorem isNegProbDensity_iff :
    IsNegProbDensity f ↔ IsProbDensity f ∧ ∀ x ≥ 0, f x = 0 :=
  Iff.rfl

theorem IsNegProbDensity.isProbDensity (hf : IsNegProbDensity f) : IsProbDensity f := hf.1

theorem IsNegProbDensity.eq_zero_of_nonneg (hf : IsNegProbDensity f) {x : ℝ} (hx : 0 ≤ x) :
    f x = 0 := hf.2 x hx

/-- The Borel measure on `ℝ` with density `f` relative to Lebesgue `volume`. -/
noncomputable def densityMeasure (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (f x))

theorem densityMeasure_def (f : ℝ → ℝ) :
    densityMeasure f = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  rfl

/-- If `f` is a probability density on `ℝ`, then `densityMeasure f` is a probability measure. -/
theorem isProbabilityMeasure_densityMeasure (hf : IsProbDensity f) :
    IsProbabilityMeasure (densityMeasure f) :=
  ⟨by
    rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrable (Eventually.of_forall hf.nonneg),
      hf.integral_eq_one, ENNReal.ofReal_one]⟩

/-- For a probability density `f` and measurable set `s`, the real mass of `s` under
`densityMeasure f` equals the set integral `∫ t in s, f t`. -/
theorem densityMeasure_real_apply (hf : IsProbDensity f) {s : Set ℝ} (hs : MeasurableSet s) :
    (densityMeasure f).real s = ∫ t in s, f t := by
  rw [Measure.real, densityMeasure_def, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn
      (ae_restrict_of_ae (Eventually.of_forall hf.nonneg)),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun x _ ↦ hf.nonneg x)]

/-- The upper tail (survival) probability `F̄(x) = 1 - cdf μ x` of a Borel measure `μ` on `ℝ`. -/
noncomputable def upperTailProb (μ : Measure ℝ) (x : ℝ) : ℝ :=
  1 - cdf μ x

theorem upperTailProb_def (μ : Measure ℝ) (x : ℝ) : upperTailProb μ x = 1 - cdf μ x := by
  rfl

@[simp] theorem upperTailProb_nonneg (μ : Measure ℝ) (x : ℝ) :
    0 ≤ upperTailProb μ x :=
  sub_nonneg.mpr (cdf_le_one μ x)

theorem upperTailProb_le_one (μ : Measure ℝ) (x : ℝ) : upperTailProb μ x ≤ 1 :=
  sub_le_self 1 (cdf_nonneg μ x)

theorem antitone_upperTailProb (μ : Measure ℝ) : Antitone (upperTailProb μ) :=
  fun _ _ hxy ↦ sub_le_sub_left (monotone_cdf μ hxy) 1

theorem measurable_upperTailProb (μ : Measure ℝ) : Measurable (upperTailProb μ) :=
  (antitone_upperTailProb μ).measurable

/-- For a probability measure `μ` on `ℝ`, `upperTailProb μ x = μ.real (Ioi x)`. -/
theorem upperTailProb_eq_measureReal_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ] (x : ℝ) :
    upperTailProb μ x = μ.real (Ioi x) :=
  (Measure.measureReal_Ioi_eq_one_sub_cdf μ x).symm

/-- For a probability density `f`, the upper tail probability of `densityMeasure f` at `x` is the
upper tail integral `∫ t in Ioi x, f t`. -/
theorem upperTailProb_densityMeasure (hf : IsProbDensity f) (x : ℝ) :
    upperTailProb (densityMeasure f) x = ∫ t in Ioi x, f t := by
  have := isProbabilityMeasure_densityMeasure hf
  rw [upperTailProb_eq_measureReal_Ioi, densityMeasure_real_apply hf measurableSet_Ioi]

/-- Evaluation of real function convolution `(f ⋆ g) x` as `∫ y, f (x - y) * g y`. -/
theorem convolution_eq_integral_sub (f g : ℝ → ℝ) (x : ℝ) :
    (f ⋆ g) x = ∫ y, f (x - y) * g y := by
  rw [convolution_lsmul]
  simp_rw [smul_eq_mul]
  rw [← integral_sub_left_eq_self (fun t ↦ f t * g (x - t)) volume x]
  simp_rw [sub_sub_cancel]

/-- Commutativity of real function convolution `(f ⋆ g) x = (g ⋆ f) x`. -/
theorem convolution_comm_real (f g : ℝ → ℝ) (x : ℝ) : (f ⋆ g) x = (g ⋆ f) x := by
  rw [convolution_eq_integral_sub, convolution_lsmul]
  simp_rw [smul_eq_mul, mul_comm]

/-- Pointwise nonnegativity of the convolution of nonnegative functions on `ℝ`. -/
theorem convolution_nonneg (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : ℝ) :
    0 ≤ (f ⋆ g) x :=
  integral_nonneg fun t ↦ mul_nonneg (hf t) (hg (x - t))

/-- If `f` and `g` vanish on `(-∞, 0)`, then `(f ⋆ g) x = 0` for `x < 0`. -/
theorem convolution_eq_zero_of_lt_zero (hf : ∀ x < 0, f x = 0) (hg : ∀ x < 0, g x = 0)
    {x : ℝ} (hx : x < 0) : (f ⋆ g) x = 0 := by
  rw [convolution_eq_integral_sub]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.zero_apply]
  by_cases hy : y < 0
  · rw [hg y hy, mul_zero]
  · push Not at hy
    rw [hf (x - y) (by linarith), zero_mul]

/-- For functions vanishing on `(-∞, 0)` and any `x : ℝ`,
`(f ⋆ g) x = ∫ y in Icc 0 x, f (x - y) * g y`. -/
theorem convolution_eq_setIntegral_Icc_of_pos (hf : ∀ x < 0, f x = 0) (hg : ∀ x < 0, g x = 0)
    (x : ℝ) :
    (f ⋆ g) x = ∫ y in Icc 0 x, f (x - y) * g y := by
  rw [convolution_eq_integral_sub, ← integral_indicator measurableSet_Icc]
  congr 1 with y
  by_cases hy : y ∈ Icc 0 x
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    simp only [mem_Icc, not_and_or, not_le] at hy
    rcases hy with hy | hy
    · rw [hg y hy, mul_zero]
    · rw [hf (x - y) (sub_neg.mpr hy), zero_mul]

/-- For functions vanishing on `(-∞, 0)` and any `x : ℝ`,
`(f ⋆ g) x = ∫ y in Ioc 0 x, f (x - y) * g y`. -/
theorem convolution_eq_setIntegral_Ioc_of_pos (hf : ∀ x < 0, f x = 0) (hg : ∀ x < 0, g x = 0)
    (x : ℝ) :
    (f ⋆ g) x = ∫ y in Ioc 0 x, f (x - y) * g y := by
  rw [convolution_eq_setIntegral_Icc_of_pos hf hg x, integral_Icc_eq_integral_Ioc]

/-- For functions vanishing on `(-∞, 0)` and `0 ≤ x`,
`(f ⋆ g) x = ∫ y in (0 : ℝ)..x, f (x - y) * g y`. -/
theorem convolution_eq_intervalIntegral_of_pos (hf : ∀ x < 0, f x = 0) (hg : ∀ x < 0, g x = 0)
    {x : ℝ} (hx : 0 ≤ x) :
    (f ⋆ g) x = ∫ y in (0 : ℝ)..x, f (x - y) * g y := by
  rw [convolution_eq_setIntegral_Ioc_of_pos hf hg x, intervalIntegral.integral_of_le hx]

/-- Borel measurability of `(f ⋆ g)` when `f` and `g` are Borel measurable on `ℝ`. -/
theorem measurable_convolution (hf : Measurable f) (hg : Measurable g) :
    Measurable (f ⋆ g) := by
  have hprod : Measurable (fun p : ℝ × ℝ ↦ f p.2 * g (p.1 - p.2)) :=
    (hf.comp measurable_snd).mul (hg.comp (measurable_fst.sub measurable_snd))
  exact hprod.stronglyMeasurable.integral_prod_right'.measurable

/-- Scalar multiplication on the left in real convolution. -/
theorem convolution_smul_left (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    ((fun t ↦ c * f t) ⋆ g) x = c * (f ⋆ g) x := by
  simp_rw [convolution_eq_integral_sub, mul_assoc, integral_const_mul]

/-- Scalar multiplication on the right in real convolution. -/
theorem convolution_smul_right (c : ℝ) (f g : ℝ → ℝ) (x : ℝ) :
    (f ⋆ (fun t ↦ c * g t)) x = c * (f ⋆ g) x := by
  simp_rw [convolution_eq_integral_sub, mul_left_comm _ c, integral_const_mul]

/-- Pointwise left additivity of real convolution under integrability of `y ↦ f (x - y) * h y` and
`y ↦ g (x - y) * h y`. -/
theorem convolution_add_left_at {x : ℝ}
    (hfh : Integrable (fun y ↦ f (x - y) * h y) volume)
    (hgh : Integrable (fun y ↦ g (x - y) * h y) volume) :
    ((fun t ↦ f t + g t) ⋆ h) x = (f ⋆ h) x + (g ⋆ h) x := by
  simp_rw [convolution_eq_integral_sub, add_mul]
  exact integral_add hfh hgh

/-- Pointwise right additivity of real convolution under integrability of `y ↦ f (x - y) * g y` and
`y ↦ f (x - y) * h y`. -/
theorem convolution_add_right_at {x : ℝ}
    (hfg : Integrable (fun y ↦ f (x - y) * g y) volume)
    (hfh : Integrable (fun y ↦ f (x - y) * h y) volume) :
    (f ⋆ (fun t ↦ g t + h t)) x = (f ⋆ g) x + (f ⋆ h) x := by
  simp_rw [convolution_eq_integral_sub, mul_add]
  exact integral_add hfg hfh

private lemma lintegral_ofReal_convolution_integrand_eq_one
    (hf : IsProbDensity f) (hg : IsProbDensity g) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (f (x - y) * g y) = 1 := by
  have hf1 : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable (Eventually.of_forall hf.nonneg),
      hf.integral_eq_one, ENNReal.ofReal_one]
  have hg1 : ∫⁻ y, ENNReal.ofReal (g y) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hg.integrable (Eventually.of_forall hg.nonneg),
      hg.integral_eq_one, ENNReal.ofReal_one]
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (f (p.1 - p.2) * g p.2)) :=
    ((hf.measurable.comp (measurable_fst.sub measurable_snd)).mul
      (hg.measurable.comp measurable_snd)).ennreal_ofReal
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hinner_eq : ∀ y, ∫⁻ x, ENNReal.ofReal (f (x - y) * g y) = ENNReal.ofReal (g y) := by
    intro y
    simp_rw [ENNReal.ofReal_mul' (hg.nonneg y)]
    have hm : Measurable (fun x ↦ ENNReal.ofReal (f (x - y))) :=
      hf.measurable.ennreal_ofReal.comp (measurable_id.sub_const y)
    rw [lintegral_mul_const _ hm]
    have hshift : ∫⁻ x, ENNReal.ofReal (f (x - y)) = 1 := by
      have hsub := lintegral_sub_right_eq_self (fun x ↦ ENNReal.ofReal (f x)) y (μ := volume)
      simpa only [← hf1] using hsub
    rw [hshift, one_mul]
  simp_rw [hinner_eq, hg1]

/-- The convolution `f ⋆ g` of two probability densities on `ℝ` is a probability density, proved
via Tonelli's theorem (`lintegral_ofReal_convolution_integrand_eq_one`). -/
theorem isProbDensity_convolution (hf : IsProbDensity f) (hg : IsProbDensity g) :
    IsProbDensity (f ⋆ g) := by
  have htonelli := lintegral_ofReal_convolution_integrand_eq_one hf hg
  have hint : Integrable (f ⋆ g) volume :=
    hf.integrable.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg.integrable
  refine ⟨measurable_convolution hf.measurable hg.measurable,
    convolution_nonneg hf.nonneg hg.nonneg, hint, ?_⟩
  have hae_int : ∀ᵐ x ∂volume, Integrable (fun y ↦ f (x - y) * g y) volume := by
    filter_upwards [hf.integrable.ae_convolution_exists
      (ContinuousLinearMap.lsmul ℝ ℝ) hg.integrable] with x hx
    simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hx.integrable_swap
  have hlin : ∫⁻ x, ENNReal.ofReal ((f ⋆ g) x) = 1 := by
    refine (lintegral_congr_ae (hae_int.mono fun x hx ↦ ?_)).trans htonelli
    rw [convolution_eq_integral_sub,
      ofReal_integral_eq_lintegral_ofReal hx
        (Eventually.of_forall fun y ↦ mul_nonneg (hf.nonneg (x - y)) (hg.nonneg y))]
  have hofReal : ENNReal.ofReal (∫ x, (f ⋆ g) x) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (convolution_nonneg hf.nonneg hg.nonneg)), hlin]
  have hnn : 0 ≤ ∫ x, (f ⋆ g) x := integral_nonneg (convolution_nonneg hf.nonneg hg.nonneg)
  have htr := congr_arg ENNReal.toReal hofReal
  rwa [ENNReal.toReal_ofReal hnn, ENNReal.toReal_one] at htr

/-- The convolution `f ⋆ g` of two probability densities on `[0, ∞)` is a probability density on
`[0, ∞)`. -/
theorem isPosProbDensity_convolution (hf : IsPosProbDensity f) (hg : IsPosProbDensity g) :
    IsPosProbDensity (f ⋆ g) :=
  ⟨isProbDensity_convolution hf.1 hg.1, fun _ hx ↦ convolution_eq_zero_of_lt_zero hf.2 hg.2 hx⟩

/-- Measure-density convolution bridge:
`(densityMeasure f) ∗ (densityMeasure g) = densityMeasure (f ⋆ g)`. -/
theorem densityMeasure_conv (hf : IsProbDensity f) (hg : IsProbDensity g) :
    (densityMeasure f) ∗ (densityMeasure g) = densityMeasure (f ⋆ g) := by
  have : IsProbabilityMeasure (densityMeasure g) := isProbabilityMeasure_densityMeasure hg
  ext s hs
  rw [densityMeasure_def (f ⋆ g), withDensity_apply _ hs, ← lintegral_indicator hs,
    ← lintegral_indicator_one hs, Measure.lintegral_conv (measurable_one.indicator hs)]
  have hf_meas : Measurable (fun x ↦ ENNReal.ofReal (f x)) := hf.measurable.ennreal_ofReal
  have hg_meas : Measurable (fun y ↦ ENNReal.ofReal (g y)) := hg.measurable.ennreal_ofReal
  have hinner : ∀ x, ∫⁻ y, s.indicator 1 (x + y) ∂(densityMeasure g) =
      ∫⁻ y, ENNReal.ofReal (g y) * s.indicator 1 (x + y) := fun x ↦
    lintegral_withDensity_eq_lintegral_mul volume hg_meas
      (measurable_one.indicator hs |>.comp (measurable_const_add x))
  simp_rw [hinner]
  have houter_meas : Measurable (fun x ↦ ∫⁻ y, ENNReal.ofReal (g y) * s.indicator 1 (x + y)) := by
    have hp : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (g p.2) * s.indicator 1 (p.1 + p.2)) :=
      (hg_meas.comp measurable_snd).mul ((measurable_one.indicator hs).comp measurable_add)
    exact hp.lintegral_prod_right'
  rw [densityMeasure_def f, lintegral_withDensity_eq_lintegral_mul volume hf_meas houter_meas]
  have hcmul : ∀ x, ENNReal.ofReal (f x) * ∫⁻ y, ENNReal.ofReal (g y) * s.indicator 1 (x + y) =
      ∫⁻ y, ENNReal.ofReal (f x) * (ENNReal.ofReal (g y) * s.indicator 1 (x + y)) := fun x ↦
    (lintegral_const_mul _
      (hg_meas.mul ((measurable_one.indicator hs).comp (measurable_const_add x)))).symm
  simp_rw [Pi.mul_apply, hcmul]
  have hprod_meas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (f p.1) * (ENNReal.ofReal (g p.2) * s.indicator 1 (p.1 + p.2))) :=
    (hf_meas.comp measurable_fst).mul
      ((hg_meas.comp measurable_snd).mul ((measurable_one.indicator hs).comp measurable_add))
  rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
  have hsub : ∀ y, ∫⁻ x, ENNReal.ofReal (f x) * (ENNReal.ofReal (g y) * s.indicator 1 (x + y)) =
      ∫⁻ z, ENNReal.ofReal (f (z - y) * g y) * s.indicator 1 z := by
    intro y
    rw [← lintegral_add_right_eq_self
      (fun z ↦ ENNReal.ofReal (f (z - y) * g y) * s.indicator 1 z) y]
    congr 1 with x
    rw [add_sub_cancel_right, ENNReal.ofReal_mul (hf.nonneg x), mul_assoc]
  simp_rw [hsub]
  have hprod_meas2 : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (f (p.2 - p.1) * g p.1) * s.indicator 1 p.2) :=
    (((hf.measurable.comp (measurable_snd.sub measurable_fst)).mul
      (hg.measurable.comp measurable_fst)).ennreal_ofReal).mul
      ((measurable_one.indicator hs).comp measurable_snd)
  rw [lintegral_lintegral_swap hprod_meas2.aemeasurable]
  have hae_int : ∀ᵐ z ∂volume, Integrable (fun y ↦ f (z - y) * g y) volume := by
    filter_upwards [hf.integrable.ae_convolution_exists
      (ContinuousLinearMap.lsmul ℝ ℝ) hg.integrable] with z hz
    simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hz.integrable_swap
  refine lintegral_congr_ae (hae_int.mono fun z hz ↦ ?_)
  by_cases hzs : z ∈ s
  · simp only [indicator_of_mem hzs, Pi.one_apply, mul_one]
    rw [convolution_eq_integral_sub,
      ofReal_integral_eq_lintegral_ofReal hz
        (Eventually.of_forall fun y ↦ mul_nonneg (hf.nonneg (z - y)) (hg.nonneg y))]
  · simp [indicator_of_notMem hzs]

end Densities

/-! ### 2. Long-Tailed Class $\mathcal{L}_\gamma$ and $\alpha$-Insensitivity -/

section LongTailed

variable {γ c : ℝ} {α β f g : ℝ → ℝ}

/-- A nonnegative Borel measurable function `α : ℝ → ℝ` belongs to the class `ℒ_γ` (`γ ≥ 0`) if
`α(x - y) / α(x) → exp(γ * y)` as `x → ∞` for every `y : ℝ`, and, when `γ > 0`, the convergence is
uniform in `y ≤ y'` for every `y' > 0`. -/
def IsLongTailedGamma (γ : ℝ) (α : ℝ → ℝ) : Prop :=
  0 ≤ γ ∧ Measurable α ∧ (∀ x, 0 ≤ α x) ∧
    (∀ y : ℝ, Tendsto (fun x ↦ α (x - y) / α x) atTop (𝓝 (Real.exp (γ * y)))) ∧
    (0 < γ → ∀ y' > 0, ∀ ε > 0, ∀ᶠ x in atTop, ∀ y ≤ y',
      |α (x - y) / α x - Real.exp (γ * y)| ≤ ε)

theorem isLongTailedGamma_def (γ : ℝ) (α : ℝ → ℝ) :
    IsLongTailedGamma γ α ↔
      0 ≤ γ ∧ Measurable α ∧ (∀ x, 0 ≤ α x) ∧
        (∀ y : ℝ, Tendsto (fun x ↦ α (x - y) / α x) atTop (𝓝 (Real.exp (γ * y)))) ∧
        (0 < γ → ∀ y' > 0, ∀ ε > 0, ∀ᶠ x in atTop, ∀ y ≤ y',
          |α (x - y) / α x - Real.exp (γ * y)| ≤ ε) :=
  Iff.rfl

@[grind =] theorem isLongTailedGamma_iff :
    IsLongTailedGamma γ α ↔
      0 ≤ γ ∧ Measurable α ∧ (∀ x, 0 ≤ α x) ∧
        (∀ y : ℝ, Tendsto (fun x ↦ α (x - y) / α x) atTop (𝓝 (Real.exp (γ * y)))) ∧
        (0 < γ → ∀ y' > 0, ∀ ε > 0, ∀ᶠ x in atTop, ∀ y ≤ y',
          |α (x - y) / α x - Real.exp (γ * y)| ≤ ε) :=
  Iff.rfl

theorem IsLongTailedGamma.gamma_nonneg (h : IsLongTailedGamma γ α) : 0 ≤ γ := h.1

theorem IsLongTailedGamma.measurable (h : IsLongTailedGamma γ α) : Measurable α := h.2.1

theorem IsLongTailedGamma.nonneg (h : IsLongTailedGamma γ α) (x : ℝ) : 0 ≤ α x := h.2.2.1 x

theorem IsLongTailedGamma.tendsto_shift (h : IsLongTailedGamma γ α) (y : ℝ) :
    Tendsto (fun x ↦ α (x - y) / α x) atTop (𝓝 (Real.exp (γ * y))) := h.2.2.2.1 y

theorem IsLongTailedGamma.uniform_le (h : IsLongTailedGamma γ α) (hγ : 0 < γ)
    {y' : ℝ} (hy' : 0 < y') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ y ≤ y', |α (x - y) / α x - Real.exp (γ * y)| ≤ ε :=
  h.2.2.2.2 hγ y' hy' ε hε

/-- Every `α ∈ ℒ_γ` is eventually strictly positive (`α x > 0` for all sufficiently large `x`),
since `α (x - 0) / α x → 1` prevents `α x = 0` (where totalized division gives `0 / 0 = 0`). -/
theorem IsLongTailedGamma.eventually_pos (h : IsLongTailedGamma γ α) :
    ∀ᶠ x in atTop, 0 < α x := by
  have h0 := h.tendsto_shift 0
  rw [mul_zero, Real.exp_zero] at h0
  filter_upwards [h0.eventually (Ioi_mem_nhds zero_lt_one)] with x hx
  by_contra! hle
  have heq : α x = 0 := le_antisymm hle (h.nonneg x)
  simp [heq] at hx

/-- Positive scalar multiples preserve membership in `ℒ_γ`. -/
theorem IsLongTailedGamma.const_mul (h : IsLongTailedGamma γ α) (hc : 0 < c) :
    IsLongTailedGamma γ (fun x ↦ c * α x) := by
  refine ⟨h.gamma_nonneg, h.measurable.const_mul c, fun x ↦ mul_nonneg hc.le (h.nonneg x),
    fun y ↦ (h.tendsto_shift y).congr fun x ↦ by rw [mul_div_mul_left _ _ hc.ne'],
    fun hγ y' hy' ε hε ↦ (h.uniform_le hγ hy' hε).mono fun x hx y hy ↦ ?_⟩
  rw [mul_div_mul_left _ _ hc.ne']
  exact hx y hy

/-- The long-tailed function class `ℒ := ℒ_0` of nonnegative Borel measurable functions satisfying
`α(x - y) / α(x) → 1` as `x → ∞` for all `y : ℝ`. -/
def IsLongTailedFn (α : ℝ → ℝ) : Prop :=
  IsLongTailedGamma 0 α

theorem isLongTailedFn_def (α : ℝ → ℝ) :
    IsLongTailedFn α ↔ IsLongTailedGamma 0 α :=
  Iff.rfl

/-- Characterization of `IsLongTailedFn α`: Borel measurability, nonnegativity, and
`α(x - y) / α(x) → 1` as `x → ∞` for every `y : ℝ`. -/
@[grind =] theorem isLongTailedFn_iff :
    IsLongTailedFn α ↔
      Measurable α ∧ (∀ x, 0 ≤ α x) ∧ ∀ y : ℝ, Tendsto (fun x ↦ α (x - y) / α x) atTop (𝓝 1) := by
  rw [isLongTailedFn_def, isLongTailedGamma_iff]
  simp only [le_refl, zero_mul, Real.exp_zero, lt_irrefl, IsEmpty.forall_iff, and_true, true_and]

theorem IsLongTailedFn.measurable (h : IsLongTailedFn α) : Measurable α := h.2.1

theorem IsLongTailedFn.nonneg (h : IsLongTailedFn α) (x : ℝ) : 0 ≤ α x := h.2.2.1 x

theorem IsLongTailedFn.eventually_pos (h : IsLongTailedFn α) : ∀ᶠ x in atTop, 0 < α x :=
  IsLongTailedGamma.eventually_pos h

theorem IsLongTailedFn.const_mul (h : IsLongTailedFn α) (hc : 0 < c) :
    IsLongTailedFn (fun x ↦ c * α x) :=
  IsLongTailedGamma.const_mul h hc

/-- Additive-shift form of `IsLongTailedFn`: `α (x + y) / α x → 1` as `x → ∞` for every `y : ℝ`. -/
theorem IsLongTailedFn.shift_add (h : IsLongTailedFn α) (y : ℝ) :
    Tendsto (fun x ↦ α (x + y) / α x) atTop (𝓝 1) := by
  simpa [sub_neg_eq_add] using (isLongTailedFn_iff.mp h).2.2 (-y)

/-- Tail-equivalence stability of `IsLongTailedFn`: if `α ∈ ℒ`, `β` is nonnegative and measurable,
and `β x / α x → c` with `0 < c`, then `β ∈ ℒ`. -/
theorem IsLongTailedFn.of_isEquivalent (hβ_meas : Measurable β) (hβ_nn : ∀ x, 0 ≤ β x)
    (hα : IsLongTailedFn α) (hc : 0 < c)
    (heq : Tendsto (fun x ↦ β x / α x) atTop (𝓝 c)) :
    IsLongTailedFn β := by
  rw [isLongTailedFn_iff]
  refine ⟨hβ_meas, hβ_nn, fun y ↦ ?_⟩
  have hshift_eq : Tendsto (fun x ↦ β (x - y) / α (x - y)) atTop (𝓝 c) :=
    (heq.comp (tendsto_atTop_add_const_right atTop (-y) tendsto_id)).congr fun x ↦ by
      simp [sub_eq_add_neg]
  have hα_shift := (isLongTailedFn_iff.mp hα).2.2 y
  have hcomb : Tendsto (fun x ↦ (β (x - y) / α (x - y)) * (α (x - y) / α x) * (β x / α x)⁻¹)
      atTop (𝓝 (c * 1 * c⁻¹)) :=
    (hshift_eq.mul hα_shift).mul (heq.inv₀ hc.ne')
  rw [mul_one, mul_inv_cancel₀ hc.ne'] at hcomb
  have hβ_pos : ∀ᶠ x in atTop, 0 < β x := by
    filter_upwards [hα.eventually_pos,
      heq.eventually (Ioi_mem_nhds (half_lt_self hc))] with x _ hβx
    by_contra! hle
    have h0 : β x = 0 := le_antisymm hle (hβ_nn x)
    simp [h0] at hβx
    linarith [half_pos hc]
  have hα_pos_shift : ∀ᶠ x in atTop, 0 < α (x - y) :=
    ((tendsto_atTop_add_const_right atTop (-y) tendsto_id).eventually
      hα.eventually_pos).mono fun x hx ↦ by simpa [sub_eq_add_neg] using hx
  refine hcomb.congr' ?_
  filter_upwards [hα.eventually_pos, hα_pos_shift, hβ_pos] with x hαx hαxy _
  field_simp [hαx.ne', hαxy.ne']

/-- For any Borel measure `μ` on `ℝ`, `upperTailProb μ` belongs to `IsLongTailedFn` if and only
if `cdf μ` satisfies `ProbabilityTheory.IsLongTailed`. -/
theorem isLongTailedFn_upperTailProb_iff {μ : Measure ℝ} :
    IsLongTailedFn (upperTailProb μ) ↔ _root_.ProbabilityTheory.IsLongTailed (cdf μ) := by
  rw [isLongTailedFn_iff, _root_.ProbabilityTheory.isLongTailed_iff]
  refine ⟨fun ⟨hmeas, hnn, hlim⟩ ↦ ⟨isCdf_cdf μ, ?_, hlim⟩, fun ⟨_, _, hlim⟩ ↦
    ⟨measurable_upperTailProb μ, upperTailProb_nonneg μ, hlim⟩⟩
  have hev : ∀ᶠ x in atTop, 0 < upperTailProb μ x :=
    (isLongTailedFn_iff.mpr ⟨hmeas, hnn, hlim⟩).eventually_pos
  exact hasInfiniteRightEndpoint_iff.mpr fun x ↦ by
    rw [← sub_pos]
    rcases (hev.and (eventually_ge_atTop x)).exists with ⟨y, hy, hxy⟩
    exact hy.trans_le (antitone_upperTailProb μ hxy)

/-- For a Borel measure `μ` on `ℝ`, `HasLongRightTail μ` holds if and only if `μ` is a
probability measure with `IsLongTailedFn (upperTailProb μ)`. -/
theorem hasLongRightTail_iff_isLongTailedFn_upperTailProb {μ : Measure ℝ} :
    _root_.ProbabilityTheory.HasLongRightTail μ ↔
      IsProbabilityMeasure μ ∧ IsLongTailedFn (upperTailProb μ) := by
  rw [_root_.ProbabilityTheory.hasLongRightTail_iff_isLongTailed]
  exact ⟨fun ⟨hμ, hlt⟩ ↦ ⟨hμ, isLongTailedFn_upperTailProb_iff.mpr hlt⟩,
    fun ⟨hμ, hlt⟩ ↦ ⟨hμ, isLongTailedFn_upperTailProb_iff.mp hlt⟩⟩

/-- A function `f : ℝ → ℝ` is `α`-*insensitive* (for a scale function `α : ℝ → ℝ`) if `α(x) → ∞`,
`α(x) < x / 2` eventually, and `sup_{|y| ≤ α(x)} |f(x - y) / f(x) - 1| → 0` as `x → ∞`. -/
def IsInsensitive (f α : ℝ → ℝ) : Prop :=
  Tendsto α atTop atTop ∧ (∀ᶠ x in atTop, α x < x / 2) ∧
    ∀ ε > 0, ∀ᶠ x in atTop, ∀ y, |y| ≤ α x → |f (x - y) / f x - 1| ≤ ε

theorem isInsensitive_def (f α : ℝ → ℝ) :
    IsInsensitive f α ↔
      Tendsto α atTop atTop ∧ (∀ᶠ x in atTop, α x < x / 2) ∧
        ∀ ε > 0, ∀ᶠ x in atTop, ∀ y, |y| ≤ α x → |f (x - y) / f x - 1| ≤ ε :=
  Iff.rfl

@[grind =] theorem isInsensitive_iff :
    IsInsensitive f α ↔
      Tendsto α atTop atTop ∧ (∀ᶠ x in atTop, α x < x / 2) ∧
        ∀ ε > 0, ∀ᶠ x in atTop, ∀ y, |y| ≤ α x → |f (x - y) / f x - 1| ≤ ε :=
  Iff.rfl

theorem IsInsensitive.tendsto_atTop (h : IsInsensitive f α) : Tendsto α atTop atTop := h.1

theorem IsInsensitive.eventually_lt_half (h : IsInsensitive f α) :
    ∀ᶠ x in atTop, α x < x / 2 := h.2.1

theorem IsInsensitive.eventually_abs_sub_le (h : IsInsensitive f α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ y, |y| ≤ α x → |f (x - y) / f x - 1| ≤ ε := h.2.2 ε hε

/-- If `f` is `α`-insensitive, then `α x > 0` eventually. -/
theorem IsInsensitive.eventually_pos_alpha (h : IsInsensitive f α) :
    ∀ᶠ x in atTop, 0 < α x :=
  h.tendsto_atTop.eventually (eventually_gt_atTop 0)

/-- If `f` is `α`-insensitive, then `f x ≠ 0` eventually. -/
theorem IsInsensitive.eventually_ne_zero (h : IsInsensitive f α) :
    ∀ᶠ x in atTop, f x ≠ 0 := by
  filter_upwards [h.eventually_pos_alpha, h.eventually_abs_sub_le (by norm_num : (0 : ℝ) < 1 / 2)]
    with x hαx hx hf0
  have := hx 0 (by simp [hαx.le])
  simp [hf0] at this
  linarith

/-- Positive scalar multiplication preserves `α`-insensitivity. -/
theorem IsInsensitive.const_mul (h : IsInsensitive f α) (hc : 0 < c) :
    IsInsensitive (fun x ↦ c * f x) α :=
  ⟨h.tendsto_atTop, h.eventually_lt_half, fun ε hε ↦
    (h.eventually_abs_sub_le hε).mono fun x hx y hy ↦ by
      rw [mul_div_mul_left _ _ hc.ne']
      exact hx y hy⟩

/-- Asymptotic equivalence preserves `α`-insensitivity: if `g x / f x → c` (`0 < c`) as `x → ∞` and
`f` is `α`-insensitive, then `g` is `α`-insensitive. -/
theorem IsInsensitive.of_isEquivalent (hf : IsInsensitive f α) (hc : 0 < c)
    (heq : Tendsto (fun x ↦ g x / f x) atTop (𝓝 c)) :
    IsInsensitive g α := by
  refine ⟨hf.tendsto_atTop, hf.eventually_lt_half, fun ε hε ↦ ?_⟩
  let η : ℝ := min ε 1
  have hη : 0 < η := lt_min hε zero_lt_one
  have hη_le_eps : η ≤ ε := min_le_left _ _
  have hη_le_one : η ≤ 1 := min_le_right _ _
  let δ : ℝ := min (c / 2) (c * η / 12)
  have hδ : 0 < δ := lt_min (half_pos hc) (by positivity)
  have hδ_le_eta : δ ≤ c * η / 12 := min_le_right _ _
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp heq δ hδ
  have hlarge : ∀ᶠ x in atTop, max 0 M ≤ x / 2 := by
    filter_upwards [eventually_ge_atTop (2 * max 0 M)] with x hx
    linarith
  filter_upwards [hf.eventually_lt_half, hf.eventually_ne_zero,
    hf.eventually_abs_sub_le (by positivity : 0 < η / 4), hlarge] with x hα_half hfx hfx_ins hxM
  intro y hy
  have hx_nonneg : 0 ≤ x / 2 := (le_max_left 0 M).trans hxM
  have hx_ge : M ≤ x := by linarith [le_max_right 0 M]
  have hxy_ge : M ≤ x - y := by
    have hle_half : y ≤ x / 2 := (le_abs_self y).trans (hy.trans_lt hα_half).le
    linarith [le_max_right 0 M]
  have hg_x : |g x / f x - c| < δ := by simpa [Real.dist_eq] using hM x hx_ge
  have hg_xy : |g (x - y) / f (x - y) - c| < δ := by simpa [Real.dist_eq] using hM (x - y) hxy_ge
  have hgx_lb : c / 2 < g x / f x := by
    linarith [(abs_lt.mp hg_x).1, min_le_left (c / 2) (c * η / 12)]
  have hgx_pos : 0 < g x / f x := (half_pos hc).trans hgx_lb
  have hgx_ne : g x ≠ 0 := fun h0 ↦ by simp [h0] at hgx_pos
  have hf_bound : |f (x - y) / f x - 1| ≤ η / 4 := hfx_ins y hy
  have hfxy_ne : f (x - y) ≠ 0 := by
    intro h0
    simp [h0] at hf_bound
    linarith
  have hf_ratio_le : |f (x - y) / f x| ≤ 5 / 4 := by
    have := abs_le.mp hf_bound
    rw [abs_le]
    constructor <;> linarith
  have hident : g (x - y) / g x - 1 =
      ((g (x - y) / f (x - y) - c) * (f (x - y) / f x) +
        c * (f (x - y) / f x - 1) + (c - g x / f x)) / (g x / f x) := by
    field_simp [hfx, hfxy_ne, hgx_ne]
    ring
  rw [hident, abs_div, abs_of_pos hgx_pos]
  have hnum1 : |(g (x - y) / f (x - y) - c) * (f (x - y) / f x)| ≤ 5 * c * η / 48 := by
    rw [abs_mul]
    calc |g (x - y) / f (x - y) - c| * |f (x - y) / f x|
        ≤ δ * (5 / 4) := mul_le_mul hg_xy.le hf_ratio_le (abs_nonneg _) hδ.le
      _ ≤ (c * η / 12) * (5 / 4) := by gcongr
      _ = 5 * c * η / 48 := by ring
  have hnum2 : |c * (f (x - y) / f x - 1)| ≤ c * η / 4 := by
    rw [abs_mul, abs_of_pos hc]
    calc c * |f (x - y) / f x - 1| ≤ c * (η / 4) := by gcongr
      _ = c * η / 4 := by ring
  have hnum3 : |c - g x / f x| ≤ c * η / 12 := by
    rw [abs_sub_comm]
    exact hg_x.le.trans hδ_le_eta
  have hnum : |(g (x - y) / f (x - y) - c) * (f (x - y) / f x) +
      c * (f (x - y) / f x - 1) + (c - g x / f x)| ≤ c * η / 2 := by
    calc |(g (x - y) / f (x - y) - c) * (f (x - y) / f x) +
          c * (f (x - y) / f x - 1) + (c - g x / f x)|
        ≤ |(g (x - y) / f (x - y) - c) * (f (x - y) / f x) + c * (f (x - y) / f x - 1)| +
            |c - g x / f x| := abs_add_le _ _
      _ ≤ |(g (x - y) / f (x - y) - c) * (f (x - y) / f x)| +
            |c * (f (x - y) / f x - 1)| + |c - g x / f x| := by
          gcongr; exact abs_add_le _ _
      _ ≤ 5 * c * η / 48 + c * η / 4 + c * η / 12 := by linarith
      _ ≤ c * η / 2 := by nlinarith [hc.le, hη.le]
  calc |(g (x - y) / f (x - y) - c) * (f (x - y) / f x) +
        c * (f (x - y) / f x - 1) + (c - g x / f x)| / (g x / f x)
      ≤ (c * η / 2) / (c / 2) :=
        div_le_div₀ (by positivity) hnum (half_pos hc) hgx_lb.le
    _ = η := by field_simp [hc.ne']
    _ ≤ ε := hη_le_eps

/-- Shrinking the scale function preserves insensitivity: if `f` is `α`-insensitive, `β → ∞`, and
eventually `β x ≤ α x`, then `f` is `β`-insensitive. -/
theorem IsInsensitive.mono (hf : IsInsensitive f α) {β : ℝ → ℝ}
    (hβ_top : Tendsto β atTop atTop) (hβα : ∀ᶠ x in atTop, β x ≤ α x) :
    IsInsensitive f β := by
  refine ⟨hβ_top, ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hf.eventually_lt_half, hβα] with x hx hle using hle.trans_lt hx
  · filter_upwards [hf.eventually_abs_sub_le hε, hβα] with x hx hle y hy
      using hx y (hy.trans hle)

end LongTailed

/-! ### 3. Almost Decreasing ($\mathcal{D}$) and Asymptotically Non-Increasing ($\mathcal{A}$) -/

section MonotonicityClasses

variable {c : ℝ} {α β : ℝ → ℝ}

/-- A function `α : ℝ → ℝ` is *almost decreasing* (`α ∈ 𝒟`) if it is pointwise nonnegative and
there exist `x₀ > 0` and `K > 0` such that `α(x + y) ≤ K * α(x)` for all `x > x₀` and `y > 0`. -/
def IsAlmostDecreasing (α : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ α x) ∧ ∃ x₀ > 0, ∃ K > 0, ∀ x > x₀, ∀ y > 0, α (x + y) ≤ K * α x

theorem isAlmostDecreasing_def (α : ℝ → ℝ) :
    IsAlmostDecreasing α ↔
      (∀ x, 0 ≤ α x) ∧ ∃ x₀ > 0, ∃ K > 0, ∀ x > x₀, ∀ y > 0, α (x + y) ≤ K * α x :=
  Iff.rfl

@[grind =] theorem isAlmostDecreasing_iff :
    IsAlmostDecreasing α ↔
      (∀ x, 0 ≤ α x) ∧ ∃ x₀ > 0, ∃ K > 0, ∀ x > x₀, ∀ y > 0, α (x + y) ≤ K * α x :=
  Iff.rfl

theorem IsAlmostDecreasing.nonneg (h : IsAlmostDecreasing α) (x : ℝ) : 0 ≤ α x := h.1 x

/-- Positive scalar multiplication preserves `IsAlmostDecreasing`. -/
theorem IsAlmostDecreasing.const_mul (h : IsAlmostDecreasing α) (hc : 0 < c) :
    IsAlmostDecreasing (fun x ↦ c * α x) := by
  rcases h with ⟨hnn, x₀, hx₀, K, hK, hbound⟩
  refine ⟨fun x ↦ mul_nonneg hc.le (hnn x), x₀, hx₀, K, hK, fun x hx y hy ↦ ?_⟩
  calc c * α (x + y) ≤ c * (K * α x) := mul_le_mul_of_nonneg_left (hbound x hx y hy) hc.le
    _ = K * (c * α x) := by ring

/-- Tail equivalence preserves `IsAlmostDecreasing`: if `α ∈ 𝒟`, `β ≥ 0`, and `β x / α x → c`
(`0 < c`), then `β ∈ 𝒟`. -/
theorem IsAlmostDecreasing.of_isEquivalent (hβ_nn : ∀ x, 0 ≤ β x) (hα : IsAlmostDecreasing α)
    (hc : 0 < c) (heq : Tendsto (fun x ↦ β x / α x) atTop (𝓝 c)) :
    IsAlmostDecreasing β := by
  rcases hα with ⟨hα_nn, x₀, hx₀, K, hK, hbound⟩
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp heq (c / 2) (half_pos hc)
  refine ⟨hβ_nn, max x₀ M, lt_of_lt_of_le hx₀ (le_max_left _ _), 3 * K, by positivity,
    fun x hx y hy ↦ ?_⟩
  have hx0 : x₀ < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hxM : M ≤ x := (le_max_right _ _).trans hx.le
  have hxyM : M ≤ x + y := by linarith
  have hβx : |β x / α x - c| < c / 2 := by simpa [Real.dist_eq] using hM x hxM
  have hβxy : |β (x + y) / α (x + y) - c| < c / 2 := by simpa [Real.dist_eq] using hM (x + y) hxyM
  have hlb_x : c / 2 < β x / α x := by linarith [(abs_lt.mp hβx).1]
  have hub_xy : β (x + y) / α (x + y) < 3 * c / 2 := by linarith [(abs_lt.mp hβxy).2]
  have hαx_pos : 0 < α x := by
    by_contra! hle
    have h0 : α x = 0 := le_antisymm hle (hα_nn x)
    simp [h0] at hlb_x
    linarith
  have hβx_ge : (c / 2) * α x ≤ β x := (le_div_iff₀ hαx_pos).mp hlb_x.le
  by_cases hαxy_pos : 0 < α (x + y)
  · have hβxy_le : β (x + y) ≤ (3 * c / 2) * α (x + y) := (div_le_iff₀ hαxy_pos).mp hub_xy.le
    calc β (x + y) ≤ (3 * c / 2) * α (x + y) := hβxy_le
      _ ≤ (3 * c / 2) * (K * α x) := by gcongr; exact hbound x hx0 y hy
      _ = 3 * K * ((c / 2) * α x) := by ring
      _ ≤ 3 * K * β x := by gcongr
  · have hαxy0 : α (x + y) = 0 := le_antisymm (not_lt.mp hαxy_pos) (hα_nn (x + y))
    have h0 : |0 - c| < c / 2 := by simpa [hαxy0] using hβxy
    rw [zero_sub, abs_neg, abs_of_pos hc] at h0
    linarith

/-- Any nonnegative function that is antitone on `[x₀, ∞)` (`x₀ > 0`) is almost decreasing (with
constant `K = 1`). -/
theorem IsAlmostDecreasing.of_antitoneOn (hnn : ∀ x, 0 ≤ α x) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hanti : AntitoneOn α (Ici x₀)) :
    IsAlmostDecreasing α :=
  ⟨hnn, x₀, hx₀, 1, zero_lt_one, fun x hx y hy ↦ by
    rw [one_mul]
    exact hanti (mem_Ici.mpr hx.le) (mem_Ici.mpr (by linarith)) (by linarith)⟩

/-- A function `α : ℝ → ℝ` is *asymptotic to a non-increasing function* (`α ∈ 𝒜`, Bingham, Goldie,
and Teugels 1989) if it is nonnegative and there exists `x₀ > 0` such that `α` is bounded above and
strictly positive on `[x₀, ∞)`, with `sup_{t ≥ x} α(t) / α(x) → 1` and
`inf_{x₀ ≤ t ≤ x} α(t) / α(x) → 1` as `x → ∞`. Explicit `BddAbove` and positivity hypotheses guard
conditionally complete lattice defaults on `ℝ`. -/
def IsAsymptoticNonIncreasing (α : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ α x) ∧ ∃ x₀ > 0, BddAbove (α '' Ici x₀) ∧ (∀ x ≥ x₀, 0 < α x) ∧
    Tendsto (fun x ↦ sSup (α '' Ici x) / α x) atTop (𝓝 1) ∧
    Tendsto (fun x ↦ sInf (α '' Icc x₀ x) / α x) atTop (𝓝 1)

theorem isAsymptoticNonIncreasing_def (α : ℝ → ℝ) :
    IsAsymptoticNonIncreasing α ↔
      (∀ x, 0 ≤ α x) ∧ ∃ x₀ > 0, BddAbove (α '' Ici x₀) ∧ (∀ x ≥ x₀, 0 < α x) ∧
        Tendsto (fun x ↦ sSup (α '' Ici x) / α x) atTop (𝓝 1) ∧
        Tendsto (fun x ↦ sInf (α '' Icc x₀ x) / α x) atTop (𝓝 1) :=
  Iff.rfl

@[grind =] theorem isAsymptoticNonIncreasing_iff :
    IsAsymptoticNonIncreasing α ↔
      (∀ x, 0 ≤ α x) ∧ ∃ x₀ > 0, BddAbove (α '' Ici x₀) ∧ (∀ x ≥ x₀, 0 < α x) ∧
        Tendsto (fun x ↦ sSup (α '' Ici x) / α x) atTop (𝓝 1) ∧
        Tendsto (fun x ↦ sInf (α '' Icc x₀ x) / α x) atTop (𝓝 1) :=
  Iff.rfl

/-- Every function in `𝒜` is almost decreasing (`𝒜 ⊆ 𝒟`). -/
theorem IsAsymptoticNonIncreasing.isAlmostDecreasing (h : IsAsymptoticNonIncreasing α) :
    IsAlmostDecreasing α := by
  rcases h with ⟨hnn, x₀, hx₀, hbdd, hpos, hsup, _⟩
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hsup 1 zero_lt_one
  refine ⟨hnn, max x₀ M, lt_of_lt_of_le hx₀ (le_max_left _ _), 2, two_pos, fun x hx y hy ↦ ?_⟩
  have hx0 : x₀ ≤ x := (le_max_left _ _).trans hx.le
  have hxM : M ≤ x := (le_max_right _ _).trans hx.le
  have hbdd_x : BddAbove (α '' Ici x) := hbdd.mono (image_mono (Ici_subset_Ici.mpr hx0))
  have hle_sup : α (x + y) ≤ sSup (α '' Ici x) :=
    le_csSup hbdd_x ⟨x + y, mem_Ici.mpr (by linarith), rfl⟩
  have hdist : |sSup (α '' Ici x) / α x - 1| < 1 := by simpa [Real.dist_eq] using hM x hxM
  have hdiv_lt : sSup (α '' Ici x) / α x < 2 := by linarith [(abs_lt.mp hdist).2]
  have hsup_le : sSup (α '' Ici x) ≤ 2 * α x := (div_lt_iff₀ (hpos x hx0)).mp hdiv_lt |>.le
  exact hle_sup.trans hsup_le

/-- Every nonnegative function that is strictly positive and antitone on `[x₀, ∞)` (`x₀ > 0`)
belongs to `𝒜`. -/
theorem IsAsymptoticNonIncreasing.of_antitoneOn (hnn : ∀ x, 0 ≤ α x) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hpos : ∀ x ≥ x₀, 0 < α x) (hanti : AntitoneOn α (Ici x₀)) :
    IsAsymptoticNonIncreasing α := by
  refine ⟨hnn, x₀, hx₀, ⟨α x₀, ?_⟩, hpos, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hanti (mem_Ici.mpr le_rfl) ht ht
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop x₀] with x hx
    have hsup_eq : sSup (α '' Ici x) = α x := by
      refine le_antisymm (csSup_le ⟨α x, x, le_rfl, rfl⟩ ?_)
        (le_csSup ⟨α x₀, ?_⟩ ⟨x, le_rfl, rfl⟩)
      · rintro _ ⟨t, ht, rfl⟩
        exact hanti hx (hx.trans ht) ht
      · rintro _ ⟨t, ht, rfl⟩
        exact hanti (mem_Ici.mpr le_rfl) (hx.trans ht) (hx.trans ht)
    rw [hsup_eq, div_self (hpos x hx).ne']
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop x₀] with x hx
    have hinf_eq : sInf (α '' Icc x₀ x) = α x := by
      refine le_antisymm
        (csInf_le ⟨0, ?_⟩ ⟨x, ⟨hx, le_rfl⟩, rfl⟩)
        (le_csInf ⟨α x, x, ⟨hx, le_rfl⟩, rfl⟩ ?_)
      · rintro _ ⟨t, -, rfl⟩
        exact hnn t
      · rintro _ ⟨t, ht, rfl⟩
        exact hanti ht.1 hx ht.2
    rw [hinf_eq, div_self (hpos x hx).ne']

/-- Positive scalar multiplication preserves `IsAsymptoticNonIncreasing`. -/
theorem IsAsymptoticNonIncreasing.const_mul (h : IsAsymptoticNonIncreasing α) (hc : 0 < c) :
    IsAsymptoticNonIncreasing (fun x ↦ c * α x) := by
  rcases h with ⟨hnn, x₀, hx₀, ⟨B, hB⟩, hpos, hsup, hinf⟩
  refine ⟨fun x ↦ mul_nonneg hc.le (hnn x), x₀, hx₀, ⟨c * B, ?_⟩,
    fun x hx ↦ mul_pos hc (hpos x hx), ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact mul_le_mul_of_nonneg_left (hB ⟨t, ht, rfl⟩) hc.le
  · refine hsup.congr' ?_
    filter_upwards [eventually_ge_atTop x₀] with x hx
    have hbdd_x : BddAbove (α '' Ici x) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact hB ⟨t, hx.trans ht, rfl⟩
    have hbdd_cx : BddAbove ((fun t ↦ c * α t) '' Ici x) := by
      refine ⟨c * B, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact mul_le_mul_of_nonneg_left (hB ⟨t, hx.trans ht, rfl⟩) hc.le
    have hsup_mul : sSup ((fun t ↦ c * α t) '' Ici x) = c * sSup (α '' Ici x) := by
      refine le_antisymm (csSup_le ⟨c * α x, x, le_rfl, rfl⟩ ?_) ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hbdd_x ⟨t, ht, rfl⟩) hc.le
      · rw [← le_div_iff₀' hc]
        refine csSup_le ⟨α x, x, le_rfl, rfl⟩ ?_
        rintro _ ⟨t, ht, rfl⟩
        rw [le_div_iff₀' hc]
        exact le_csSup hbdd_cx ⟨t, ht, rfl⟩
    rw [hsup_mul, mul_div_mul_left _ _ hc.ne']
  · refine hinf.congr' ?_
    filter_upwards [eventually_ge_atTop x₀] with x hx
    have hbdd_x : BddBelow (α '' Icc x₀ x) := ⟨0, fun _ ⟨t, _, ht_eq⟩ ↦ ht_eq ▸ hnn t⟩
    have hbdd_cx : BddBelow ((fun t ↦ c * α t) '' Icc x₀ x) :=
      ⟨0, fun _ ⟨t, _, ht_eq⟩ ↦ ht_eq ▸ mul_nonneg hc.le (hnn t)⟩
    have hinf_mul : sInf ((fun t ↦ c * α t) '' Icc x₀ x) = c * sInf (α '' Icc x₀ x) := by
      refine le_antisymm ?_ (le_csInf ⟨c * α x, x, ⟨hx, le_rfl⟩, rfl⟩ ?_)
      · rw [← div_le_iff₀' hc]
        refine le_csInf ⟨α x, x, ⟨hx, le_rfl⟩, rfl⟩ ?_
        rintro _ ⟨t, ht, rfl⟩
        rw [div_le_iff₀' hc]
        exact csInf_le hbdd_cx ⟨t, ht, rfl⟩
      · rintro _ ⟨t, ht, rfl⟩
        exact mul_le_mul_of_nonneg_left (csInf_le hbdd_x ⟨t, ht, rfl⟩) hc.le
    rw [hinf_mul, mul_div_mul_left _ _ hc.ne']

end MonotonicityClasses

/-! ### 4. $\gamma$-Subexponential Densities & Distributions ($\mathcal{S}_\gamma$, $\mathcal{S}$)
and Exponential Tilt -/

section SubexponentialAndTilt

variable {γ : ℝ} {f g : ℝ → ℝ} {μ : Measure ℝ}

/-- The exponential `γ`-moment `f̂(γ) := ∫ x, exp(γ * x) * f(x)` of a density `f : ℝ → ℝ`. -/
noncomputable def expMoment (f : ℝ → ℝ) (γ : ℝ) : ℝ :=
  ∫ x, Real.exp (γ * x) * f x

theorem expMoment_def (f : ℝ → ℝ) (γ : ℝ) :
    expMoment f γ = ∫ x, Real.exp (γ * x) * f x := by
  rfl

/-- The exponential `γ`-moment `∫ x, exp(γ * x) ∂μ` of a Borel measure `μ` on `ℝ`. -/
noncomputable def measureExpMoment (μ : Measure ℝ) (γ : ℝ) : ℝ :=
  ∫ x, Real.exp (γ * x) ∂μ

theorem measureExpMoment_def (μ : Measure ℝ) (γ : ℝ) :
    measureExpMoment μ γ = ∫ x, Real.exp (γ * x) ∂μ := by
  rfl

/-- For a probability density `f`, the exponential `γ`-moment of `densityMeasure f` equals
`expMoment f γ`. -/
theorem measureExpMoment_densityMeasure (hf : IsProbDensity f) (γ : ℝ) :
    measureExpMoment (densityMeasure f) γ = expMoment f γ := by
  rw [measureExpMoment_def, expMoment_def, densityMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hf.nonneg x), smul_eq_mul, mul_comm]

/-- At `γ = 0`, `expMoment f 0 = 1` for every probability density `f`. -/
theorem expMoment_zero (hf : IsProbDensity f) : expMoment f 0 = 1 := by
  simpa [expMoment_def] using hf.integral_eq_one

/-- At `γ = 0`, `measureExpMoment μ 0 = 1` for every probability measure `μ`. -/
@[simp] theorem measureExpMoment_zero [IsProbabilityMeasure μ] : measureExpMoment μ 0 = 1 := by
  simp [measureExpMoment_def]

/-- Strict positivity of `expMoment f γ` for any probability density `f` with finite exponential
`γ`-moment. -/
theorem expMoment_pos_of_isProbDensity (hf : IsProbDensity f)
    (hint : Integrable (fun x ↦ Real.exp (γ * x) * f x) volume) :
    0 < expMoment f γ := by
  rw [expMoment_def, integral_pos_iff_support_of_nonneg
    (fun x ↦ mul_nonneg (Real.exp_pos _).le (hf.nonneg x)) hint]
  have hsupp : Function.support (fun x ↦ Real.exp (γ * x) * f x) = Function.support f := by
    ext x
    simp
  rw [hsupp, ← integral_pos_iff_support_of_nonneg hf.nonneg hf.integrable, hf.integral_eq_one]
  exact zero_lt_one

/-- A probability density `f` on `ℝ` is `γ`-*subexponential* (`f ∈ 𝒮_γ`) if `f ∈ ℒ_γ`, `f` has a
finite exponential `γ`-moment (`Integrable (fun x ↦ exp(γ * x) * f x) volume`), and
`(f ⋆ f)(x) / (2 * f̂(γ) * f(x)) → 1` as `x → ∞`. -/
def IsSubexpDensityGamma (γ : ℝ) (f : ℝ → ℝ) : Prop :=
  IsProbDensity f ∧ IsLongTailedGamma γ f ∧
    Integrable (fun x ↦ Real.exp (γ * x) * f x) volume ∧
    Tendsto (fun x ↦ (f ⋆ f) x / (2 * expMoment f γ * f x)) atTop (𝓝 1)

theorem isSubexpDensityGamma_def (γ : ℝ) (f : ℝ → ℝ) :
    IsSubexpDensityGamma γ f ↔
      IsProbDensity f ∧ IsLongTailedGamma γ f ∧
        Integrable (fun x ↦ Real.exp (γ * x) * f x) volume ∧
        Tendsto (fun x ↦ (f ⋆ f) x / (2 * expMoment f γ * f x)) atTop (𝓝 1) :=
  Iff.rfl

@[grind =] theorem isSubexpDensityGamma_iff :
    IsSubexpDensityGamma γ f ↔
      IsProbDensity f ∧ IsLongTailedGamma γ f ∧
        Integrable (fun x ↦ Real.exp (γ * x) * f x) volume ∧
        Tendsto (fun x ↦ (f ⋆ f) x / (2 * expMoment f γ * f x)) atTop (𝓝 1) :=
  Iff.rfl

/-- A probability density `f` on `ℝ` is *subexponential* (`f ∈ 𝒮 := 𝒮_0`). -/
def IsSubexpDensity (f : ℝ → ℝ) : Prop :=
  IsSubexpDensityGamma 0 f

theorem isSubexpDensity_def (f : ℝ → ℝ) :
    IsSubexpDensity f ↔ IsSubexpDensityGamma 0 f :=
  Iff.rfl

/-- Characterization of `IsSubexpDensity f`: `f` is a probability density in `ℒ` satisfying
`(f ⋆ f)(x) / (2 * f(x)) → 1` as `x → ∞`. -/
@[grind =] theorem isSubexpDensity_iff :
    IsSubexpDensity f ↔
      IsProbDensity f ∧ IsLongTailedFn f ∧
        Tendsto (fun x ↦ (f ⋆ f) x / (2 * f x)) atTop (𝓝 1) := by
  rw [isSubexpDensity_def, isSubexpDensityGamma_def, ← isLongTailedFn_def]
  constructor
  · rintro ⟨hf, hlt, -, hconv⟩
    rw [expMoment_zero hf, mul_one] at hconv
    exact ⟨hf, hlt, hconv⟩
  · rintro ⟨hf, hlt, hconv⟩
    refine ⟨hf, hlt, ?_, ?_⟩
    · simpa using hf.integrable
    · rwa [expMoment_zero hf, mul_one]

/-- A Borel probability measure `μ` on `ℝ` is `γ`-*subexponential* (`μ ∈ 𝒮_γ`) if its upper tail
`upperTailProb μ` belongs to `ℒ_γ`, `x ↦ exp(γ * x)` is `μ`-integrable, and
`upperTailProb (μ ∗ μ) x / (2 * measureExpMoment μ γ * upperTailProb μ x) → 1` as `x → ∞`. -/
def IsSubexpMeasureGamma (γ : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ IsLongTailedGamma γ (upperTailProb μ) ∧
    Integrable (fun x ↦ Real.exp (γ * x)) μ ∧
    Tendsto (fun x ↦ upperTailProb (μ ∗ μ) x / (2 * measureExpMoment μ γ * upperTailProb μ x))
      atTop (𝓝 1)

theorem isSubexpMeasureGamma_def (γ : ℝ) (μ : Measure ℝ) :
    IsSubexpMeasureGamma γ μ ↔
      IsProbabilityMeasure μ ∧ IsLongTailedGamma γ (upperTailProb μ) ∧
        Integrable (fun x ↦ Real.exp (γ * x)) μ ∧
        Tendsto (fun x ↦ upperTailProb (μ ∗ μ) x / (2 * measureExpMoment μ γ * upperTailProb μ x))
          atTop (𝓝 1) :=
  Iff.rfl

@[grind =] theorem isSubexpMeasureGamma_iff :
    IsSubexpMeasureGamma γ μ ↔
      IsProbabilityMeasure μ ∧ IsLongTailedGamma γ (upperTailProb μ) ∧
        Integrable (fun x ↦ Real.exp (γ * x)) μ ∧
        Tendsto (fun x ↦ upperTailProb (μ ∗ μ) x / (2 * measureExpMoment μ γ * upperTailProb μ x))
          atTop (𝓝 1) :=
  Iff.rfl

/-- A Borel probability measure `μ` on `ℝ` is *subexponential* (`μ ∈ 𝒮 := 𝒮_0`), factored onto
`ProbabilityTheory.HasSubexponentialRightTail`. -/
def IsSubexpMeasure (μ : Measure ℝ) : Prop :=
  _root_.ProbabilityTheory.HasSubexponentialRightTail μ

/-- Definitional bridge from `IsSubexpMeasure` to `HasSubexponentialRightTail`. -/
theorem isSubexpMeasure_iff_hasSubexponentialRightTail (μ : Measure ℝ) :
    IsSubexpMeasure μ ↔ _root_.ProbabilityTheory.HasSubexponentialRightTail μ :=
  Iff.rfl

theorem isSubexpMeasure_def (μ : Measure ℝ) :
    IsSubexpMeasure μ ↔ IsSubexpMeasureGamma 0 μ := by
  rw [isSubexpMeasure_iff_hasSubexponentialRightTail,
    _root_.ProbabilityTheory.hasSubexponentialRightTail_iff_tendsto,
    hasLongRightTail_iff_isLongTailedFn_upperTailProb, isSubexpMeasureGamma_def,
    ← isLongTailedFn_def]
  constructor
  · rintro ⟨⟨hμ, hlt⟩, hconv⟩
    let _ := hμ
    refine ⟨hμ, hlt, by simp, ?_⟩
    have h := hconv.div_const (2 : ℝ)
    rw [div_self two_ne_zero] at h
    exact h.congr fun x ↦ by
      rw [upperTailProb_def, upperTailProb_def, measureExpMoment_zero, mul_one, div_div, mul_comm]
  · rintro ⟨hμ, hlt, -, hconv⟩
    let _ := hμ
    refine ⟨⟨hμ, hlt⟩, ?_⟩
    rw [measureExpMoment_zero, mul_one] at hconv
    have h := hconv.const_mul (2 : ℝ)
    rw [mul_one] at h
    exact h.congr fun x ↦ by
      rw [upperTailProb_def, upperTailProb_def, mul_div_assoc', mul_div_mul_left _ _ two_ne_zero]

/-- Characterization of `IsSubexpMeasure μ`: `μ` is a probability measure whose upper tail belongs
to `ℒ` and satisfies `upperTailProb (μ ∗ μ) x / (2 * upperTailProb μ x) → 1` as `x → ∞`. -/
@[grind =] theorem isSubexpMeasure_iff :
    IsSubexpMeasure μ ↔
      IsProbabilityMeasure μ ∧ IsLongTailedFn (upperTailProb μ) ∧
        Tendsto (fun x ↦ upperTailProb (μ ∗ μ) x / (2 * upperTailProb μ x)) atTop (𝓝 1) := by
  rw [isSubexpMeasure_def, isSubexpMeasureGamma_def, ← isLongTailedFn_def]
  constructor
  · rintro ⟨hμ, hlt, -, hconv⟩
    rw [measureExpMoment_zero, mul_one] at hconv
    exact ⟨hμ, hlt, hconv⟩
  · rintro ⟨hμ, hlt, hconv⟩
    refine ⟨hμ, hlt, ?_, ?_⟩
    · simp
    · rwa [measureExpMoment_zero, mul_one]

/-- The Esscher *exponential tilt* `f_γ(x) := exp(-γ * x) * f(x) / f̂(-γ)` of a density `f`. -/
noncomputable def expTilt (γ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-γ * x) * f x / expMoment f (-γ)

theorem expTilt_def (γ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    expTilt γ f x = Real.exp (-γ * x) * f x / expMoment f (-γ) := by
  rfl

/-- If `f` is a probability density with finite exponential `(-γ)`-moment, then `expTilt γ f` is a
probability density on `ℝ`. -/
theorem isProbDensity_expTilt (hf : IsProbDensity f)
    (hint : Integrable (fun x ↦ Real.exp (-γ * x) * f x) volume) :
    IsProbDensity (expTilt γ f) := by
  have hmom_pos : 0 < expMoment f (-γ) := expMoment_pos_of_isProbDensity hf hint
  refine ⟨(((measurable_id.const_mul (-γ)).exp).mul hf.measurable).div_const _,
    fun x ↦ div_nonneg (mul_nonneg (Real.exp_pos _).le (hf.nonneg x)) hmom_pos.le,
    hint.div_const _, ?_⟩
  simp_rw [expTilt_def, integral_div, ← expMoment_def]
  exact div_self hmom_pos.ne'

/-- If `f` is a probability density on `[0, ∞)` with finite exponential `(-γ)`-moment, then
`expTilt γ f` is a probability density on `[0, ∞)`. -/
theorem isPosProbDensity_expTilt (hf : IsPosProbDensity f)
    (hint : Integrable (fun x ↦ Real.exp (-γ * x) * f x) volume) :
    IsPosProbDensity (expTilt γ f) :=
  ⟨isProbDensity_expTilt hf.1 hint, fun x hx ↦ by rw [expTilt_def, hf.2 x hx, mul_zero, zero_div]⟩

/-- For any probability density `f`, `x ↦ exp(γ * x) * expTilt γ f x` is Lebesgue integrable. -/
theorem integrable_exp_mul_expTilt (hf : IsProbDensity f) (γ : ℝ) :
    Integrable (fun x ↦ Real.exp (γ * x) * expTilt γ f x) volume := by
  have heq : (fun x ↦ Real.exp (γ * x) * expTilt γ f x) = fun x ↦ f x / expMoment f (-γ) := by
    ext x
    rw [expTilt_def, mul_div_assoc', ← mul_assoc, ← Real.exp_add,
      show γ * x + -γ * x = 0 by ring, Real.exp_zero, one_mul]
  rw [heq]
  exact hf.integrable.div_const _

/-- For any positive-half probability density `f` and `γ ≥ 0`, `x ↦ exp(-γ * x) * f x` is
Lebesgue integrable (since `exp(-γ * x) ≤ 1` on `[0, ∞)`). -/
theorem integrable_exp_neg_mul_of_isPosProbDensity (hf : IsPosProbDensity f) (hγ : 0 ≤ γ) :
    Integrable (fun x ↦ Real.exp (-γ * x) * f x) volume := by
  refine hf.1.integrable.mono'
    (((measurable_id.const_mul (-γ)).exp).mul hf.1.measurable).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf.1.nonneg x))]
  by_cases hx : x < 0
  · simp [hf.2 x hx]
  · push Not at hx
    calc Real.exp (-γ * x) * f x ≤ 1 * f x :=
          mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (hf.1.nonneg x)
      _ = f x := one_mul _

/-- Reciprocal moment identity for the exponential tilt:
`expMoment (expTilt γ f) γ = (expMoment f (-γ))⁻¹`. -/
theorem expMoment_expTilt_eq_inv (hf : IsProbDensity f) :
    expMoment (expTilt γ f) γ = (expMoment f (-γ))⁻¹ := by
  rw [expMoment_def]
  have heq : (fun x ↦ Real.exp (γ * x) * expTilt γ f x) = fun x ↦ f x / expMoment f (-γ) := by
    ext x
    rw [expTilt_def, mul_div_assoc', ← mul_assoc, ← Real.exp_add,
      show γ * x + -γ * x = 0 by ring, Real.exp_zero, one_mul]
  rw [heq, integral_div, hf.integral_eq_one, one_div]

/-- Convolution commutes with exponential tilting:
`(expTilt γ f ⋆ expTilt γ g) x = expTilt γ (f ⋆ g) x` whenever `x ↦ exp(-γ * x) * f x` and
`x ↦ exp(-γ * x) * g x` are Lebesgue integrable. -/
theorem expTilt_convolution_eq
    (hint_f : Integrable (fun x ↦ Real.exp (-γ * x) * f x) volume)
    (hint_g : Integrable (fun x ↦ Real.exp (-γ * x) * g x) volume) (x : ℝ) :
    (expTilt γ f ⋆ expTilt γ g) x = expTilt γ (f ⋆ g) x := by
  have hmom_conv : expMoment (f ⋆ g) (-γ) = expMoment f (-γ) * expMoment g (-γ) := by
    have hpt : (fun z ↦ Real.exp (-γ * z) * (f ⋆ g) z) =
        ((fun u ↦ Real.exp (-γ * u) * f u) ⋆ (fun v ↦ Real.exp (-γ * v) * g v)) := by
      ext z
      rw [convolution_eq_integral_sub, convolution_eq_integral_sub, ← integral_const_mul]
      congr 1 with y
      have hexp : Real.exp (-γ * z) = Real.exp (-γ * (z - y)) * Real.exp (-γ * y) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
    rw [expMoment_def, hpt,
      integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hint_f hint_g,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul, ← expMoment_def, ← expMoment_def]
  rw [convolution_eq_integral_sub, expTilt_def, hmom_conv]
  have hrew : (fun y ↦ expTilt γ f (x - y) * expTilt γ g y) =
      fun y ↦ (Real.exp (-γ * x) / (expMoment f (-γ) * expMoment g (-γ))) *
        (f (x - y) * g y) := by
    ext y
    simp only [expTilt_def]
    have hexp : Real.exp (-γ * (x - y)) * Real.exp (-γ * y) = Real.exp (-γ * x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc (Real.exp (-γ * (x - y)) * f (x - y) / expMoment f (-γ)) *
          (Real.exp (-γ * y) * g y / expMoment g (-γ))
        = (Real.exp (-γ * (x - y)) * Real.exp (-γ * y)) * (f (x - y) * g y) /
            (expMoment f (-γ) * expMoment g (-γ)) := by ring
      _ = (Real.exp (-γ * x) / (expMoment f (-γ) * expMoment g (-γ))) *
            (f (x - y) * g y) := by rw [hexp]; ring
  rw [hrew, integral_const_mul, ← convolution_eq_integral_sub]
  ring

end SubexponentialAndTilt

/-! ### 5. Canonical Benchmark Witnesses (Exponential and Pareto Densities) -/

section Benchmarks

private lemma exponentialPDFReal_eq_ite {r : ℝ} (hr : 0 < r) (x : ℝ) :
    exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  have h := exponentialPDF_eq r x
  unfold exponentialPDF at h
  have hnn : 0 ≤ if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
    split_ifs <;> positivity
  have htr := congr_arg ENNReal.toReal h
  rwa [ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hr x),
    ENNReal.toReal_ofReal hnn] at htr

/-- The exponential density `exponentialPDFReal r` (`r > 0`) belongs to `ℒ_r` (in particular, the
unit-rate exponential density `e^{-x} 1_{[0, ∞)}` belongs to `IsLongTailedGamma 1`). -/
theorem isLongTailedGamma_exponentialPDFReal {r : ℝ} (hr : 0 < r) :
    IsLongTailedGamma r (exponentialPDFReal r) := by
  refine ⟨hr.le, measurable_exponentialPDFReal r, exponentialPDFReal_nonneg hr,
    fun y ↦ ?_, fun _ y' hy' ε hε ↦ ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max 0 y)] with x hx
    have hx0 : 0 ≤ x := (le_max_left 0 y).trans hx
    have hxy0 : 0 ≤ x - y := sub_nonneg.mpr ((le_max_right 0 y).trans hx)
    rw [exponentialPDFReal_eq_ite hr (x - y), exponentialPDFReal_eq_ite hr x,
      ite_eq_left hxy0, ite_eq_left hx0, mul_div_mul_left _ _ hr.ne', ← Real.exp_sub]
    congr 1
    ring
  · filter_upwards [eventually_ge_atTop y'] with x hx y hy
    have hx0 : 0 ≤ x := hy'.le.trans hx
    have hxy0 : 0 ≤ x - y := sub_nonneg.mpr (hy.trans hx)
    rw [exponentialPDFReal_eq_ite hr (x - y), exponentialPDFReal_eq_ite hr x,
      ite_eq_left hxy0, ite_eq_left hx0, mul_div_mul_left _ _ hr.ne', ← Real.exp_sub,
      show -(r * (x - y)) - -(r * x) = r * y by ring, sub_self, abs_zero]
    exact hε.le

/-- The exponential density `exponentialPDFReal r` (`r > 0`) is *not* long-tailed (`∉ ℒ_0`),
witnessing the strictness of `γ > 0` versus `γ = 0`. -/
theorem not_isLongTailedFn_exponentialPDFReal {r : ℝ} (hr : 0 < r) :
    ¬ IsLongTailedFn (exponentialPDFReal r) := by
  intro hlt
  have h1 := (isLongTailedFn_iff.mp hlt).2.2 1
  have h2 := (isLongTailedGamma_exponentialPDFReal hr).tendsto_shift 1
  have heq : (1 : ℝ) = Real.exp (r * 1) := tendsto_nhds_unique h1 h2
  have hgt : 1 < Real.exp (r * 1) := Real.one_lt_exp_iff.mpr (by linarith)
  linarith

/-- The Pareto density `paretoPDFReal t r` (`t > 0`, `r > 0`, e.g., `2 x^{-3} 1_{[1, ∞)}` for
`t = 1, r = 2`) belongs to `IsLongTailedFn` (`ℒ`). -/
theorem isLongTailedFn_paretoPDFReal {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    IsLongTailedFn (paretoPDFReal t r) := by
  rw [isLongTailedFn_iff]
  refine ⟨measurable_paretoPDFReal t r, paretoPDFReal_nonneg ht.le hr.le, fun y ↦ ?_⟩
  have hbase : Tendsto (fun x : ℝ ↦ 1 - y / x) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop tendsto_id)
  have hrpow : Tendsto (fun x : ℝ ↦ (1 - y / x) ^ (-(r + 1))) atTop (𝓝 1) := by
    simpa using hbase.rpow_const (Or.inl one_ne_zero)
  refine hrpow.congr' ?_
  filter_upwards [eventually_ge_atTop (max t (t + y))] with x hx
  have hxt : t ≤ x := (le_max_left _ _).trans hx
  have hxyt : t ≤ x - y := by linarith [(le_max_right t (t + y)).trans hx]
  have hx_pos : 0 < x := ht.trans_le hxt
  have hxy_pos : 0 < x - y := ht.trans_le hxyt
  have hcoef : r * t ^ r ≠ 0 := (mul_pos hr (Real.rpow_pos_of_pos ht r)).ne'
  rw [paretoPDFReal, paretoPDFReal, ite_eq_left hxyt, ite_eq_left hxt,
    mul_div_mul_left _ _ hcoef, ← Real.div_rpow hxy_pos.le hx_pos.le, sub_div, div_self hx_pos.ne']

/-- The Pareto density `paretoPDFReal t r` (`t > 0`, `r > 0`) belongs to `IsAsymptoticNonIncreasing`
(`𝒜`), hence also to `IsAlmostDecreasing` (`𝒟`). -/
theorem isAsymptoticNonIncreasing_paretoPDFReal {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    IsAsymptoticNonIncreasing (paretoPDFReal t r) := by
  refine IsAsymptoticNonIncreasing.of_antitoneOn (paretoPDFReal_nonneg ht.le hr.le) ht
    (fun x hx ↦ paretoPDFReal_pos ht hr hx) fun x hx y hy hxy ↦ ?_
  have hxt : t ≤ x := hx
  have hyt : t ≤ y := hy
  rw [paretoPDFReal, paretoPDFReal, ite_eq_left hxt, ite_eq_left hyt]
  have hx_pos : 0 < x := ht.trans_le hx
  have hcoef_nn : 0 ≤ r * t ^ r := mul_nonneg hr.le (Real.rpow_pos_of_pos ht r).le
  refine mul_le_mul_of_nonneg_left ?_ hcoef_nn
  rw [Real.rpow_neg (ht.trans_le hy).le, Real.rpow_neg hx_pos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos _)
    (Real.rpow_le_rpow hx_pos.le hxy (by linarith))

end Benchmarks

end PaperLib.ProbabilityTheory
