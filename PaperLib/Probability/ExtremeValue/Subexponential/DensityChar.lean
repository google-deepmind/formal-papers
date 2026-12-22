/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ExtremeValue.Subexponential.Defs
public import TauCeti.Probability.Distributions.Weibull.Basic

import PaperLib.Probability.ExtremeValue.Subexponential.LongTailed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Integral Characterizations, Tail-Equivalence Closure, and Weibull Subexponentiality

Integral characterizations of the subexponential density class $\mathcal{S}$ via five-region
convolution decompositions on $\mathbb{R}$ and three-region decompositions on $[0, \infty)$,
tail-equivalence closure and positive-half conditional lifting for $\mathcal{S}$ under the almost
decreasing class $\mathcal{D}$, positive scale invariance, and the sharp subexponentiality
characterization of Weibull probability densities and distributions ($0 < k < 1$ versus $k \ge 1$),
formalized under standard Lean axioms following Foss, Korshunov, and Zachary (2013),
Klüppelberg (1989), and Matsui (2023).

## Main definitions

This module builds on `PaperLib.Probability.ExtremeValue.Subexponential.Defs` (in particular
`PaperLib.ProbabilityTheory.IsProbDensity`, `PaperLib.ProbabilityTheory.IsPosProbDensity`,
`PaperLib.ProbabilityTheory.IsLongTailedFn`, `PaperLib.ProbabilityTheory.IsInsensitive`,
`PaperLib.ProbabilityTheory.IsAlmostDecreasing`,
`PaperLib.ProbabilityTheory.IsAsymptoticNonIncreasing`,
`PaperLib.ProbabilityTheory.IsSubexpDensity`, `PaperLib.ProbabilityTheory.IsSubexpMeasure`, and
`PaperLib.ProbabilityTheory.densityMeasure`).

## Main results

* **Five-region convolution decompositions & integral characterizations of $\mathcal{S}$**:
  `PaperLib.ProbabilityTheory.convolution_five_regions`,
  `PaperLib.ProbabilityTheory.convolution_self_five_regions`,
  `PaperLib.ProbabilityTheory.convolution_pos_three_regions`,
  `PaperLib.ProbabilityTheory.convolution_self_pos_two_regions`,
  `PaperLib.ProbabilityTheory.isSubexpDensity_iff_middle_integral_pos`,
  `PaperLib.ProbabilityTheory.isSubexpDensity_iff_middle_and_neg_integral`,
  `PaperLib.ProbabilityTheory.tendsto_setIntegral_Iic_neg_zero`,
  `PaperLib.ProbabilityTheory.tendsto_neg_tail_convolution_div_zero_of_isAlmostDecreasing`,
  `PaperLib.ProbabilityTheory.isSubexpDensity_iff_middle_integral_of_isAlmostDecreasing`.
* **Tail-equivalence closure, positive-half lift, & positive scale invariance**:
  `PaperLib.ProbabilityTheory.IsSubexpDensity.of_isEquivalent_pos`,
  `PaperLib.ProbabilityTheory.IsSubexpDensity.of_isEquivalent_of_isAlmostDecreasing`,
  `PaperLib.ProbabilityTheory.isSubexpDensity_iff_pos_part_of_isAlmostDecreasing`,
  `PaperLib.ProbabilityTheory.isSubexpDensity_of_pos_part_of_isAlmostDecreasing`,
  `PaperLib.ProbabilityTheory.IsProbDensity.scale_div`,
  `PaperLib.ProbabilityTheory.IsPosProbDensity.scale_div`,
  `PaperLib.ProbabilityTheory.IsLongTailedFn.scale_div`,
  `PaperLib.ProbabilityTheory.IsAlmostDecreasing.scale_div`,
  `PaperLib.ProbabilityTheory.IsSubexpDensity.scale_div`.
* **Weibull probability densities and distributions (`0 < k < 1` vs. `k ≥ 1`)**:
  `PaperLib.ProbabilityTheory.isPosProbDensity_weibullPDFReal`,
  `PaperLib.ProbabilityTheory.densityMeasure_weibullPDFReal`,
  `PaperLib.ProbabilityTheory.antitoneOn_weibullPDFReal`,
  `PaperLib.ProbabilityTheory.isAsymptoticNonIncreasing_weibullPDFReal`,
  `PaperLib.ProbabilityTheory.isAlmostDecreasing_weibullPDFReal`,
  `PaperLib.ProbabilityTheory.isLongTailedFn_weibullPDFReal`,
  `PaperLib.ProbabilityTheory.isSubexpDensity_weibullPDFReal`,
  `PaperLib.ProbabilityTheory.isSubexpMeasure_weibullMeasure`,
  `PaperLib.ProbabilityTheory.not_isLongTailedFn_weibullPDFReal_of_ge_one`,
  `PaperLib.ProbabilityTheory.not_isSubexpDensity_weibullPDFReal_of_ge_one`,
  `PaperLib.ProbabilityTheory.isLongTailedFn_weibullPDFReal_iff`,
  `PaperLib.ProbabilityTheory.isSubexpDensity_weibullPDFReal_iff`.

## References

* S. Foss, D. Korshunov, and S. Zachary, *An Introduction to Heavy-Tailed and Subexponential
  Distributions*, 2nd ed., Springer, 2013 (`doi:10.1007/978-1-4614-7101-1`).
* S. Asmussen, *Applied Probability and Queues*, 2nd ed., Springer, 2003
  (`doi:10.1007/b97236`).
* V. P. Chistyakov, *A theorem on sums of independent positive random variables and its
  applications to branching random processes*, Theory Probab. Appl. 9 (1964), 640-648
  (`doi:10.1137/1109088`).
* C. Klüppelberg, *Subexponential distributions and integrated tails*, J. Appl. Probab. 25 (1988),
  132-141 (`doi:10.1017/s0021900200040705`).
* C. Klüppelberg, *Subexponential distributions and characterizations of related classes*,
  Probab. Theory Related Fields 82 (1989), 259-269 (`doi:10.1007/bf00354763`).
* M. Matsui, *Subexponentiality of densities of infinitely divisible distributions*,
  Electron. J. Probab. 28 (2023), 1-29.
* Muneya Matsui, Toshiro Watanabe, *On convolution closure properties of subexponentiality
  approaching from densities*, arXiv:2308.16727 (2023) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory _root_.ProbabilityTheory Filter Set
open scoped Topology Convolution ENNReal MeasureTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Five-Region Convolution Decompositions and Integral Characterizations of $\mathcal{S}$ -/

section ConvolutionDecompositions

variable {f g α : ℝ → ℝ}

private lemma setIntegral_Icc_sub_left (φ : ℝ → ℝ) (x b c : ℝ) :
    ∫ y in Icc b c, φ y = ∫ u in Icc (x - c) (x - b), φ (x - u) := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    ← integral_sub_left_eq_self (fun y ↦ (Icc b c).indicator φ y) volume x]
  congr 1 with u
  simp only [indicator_apply, mem_Icc]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    exact h2 ⟨by linarith [h1.2], by linarith [h1.1]⟩
  · exfalso
    exact h1 ⟨by linarith [h2.2], by linarith [h2.1]⟩
  · rfl

private lemma setIntegral_Ioi_sub_left (φ : ℝ → ℝ) (x b : ℝ) :
    ∫ y in Ioi b, φ y = ∫ u in Iic (x - b), φ (x - u) := by
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Iio,
    ← integral_sub_left_eq_self (fun y ↦ (Ioi b).indicator φ y) volume x]
  congr 1 with u
  simp only [indicator_apply, mem_Ioi, mem_Iio]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; linarith
  · exfalso; linarith
  · rfl

private lemma setIntegral_split_Iic_Ioc {φ : ℝ → ℝ} (hφ : Integrable φ volume)
    {b c : ℝ} (hbc : b ≤ c) :
    ∫ y in Iic c, φ y = (∫ y in Iic b, φ y) + (∫ y in Ioc b c, φ y) := by
  have hdisj : Disjoint (Iic b) (Ioc b c) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2.1
  rw [← setIntegral_union hdisj measurableSet_Ioc hφ.integrableOn hφ.integrableOn,
    Iic_union_Ioc_eq_Iic hbc]

private lemma setIntegral_split_Iic_Ioi_dc {φ : ℝ → ℝ} (hφ : Integrable φ volume) (b : ℝ) :
    ∫ y, φ y = (∫ y in Iic b, φ y) + (∫ y in Ioi b, φ y) := by
  have hdisj : Disjoint (Iic b) (Ioi b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2
  rw [← setIntegral_union hdisj measurableSet_Ioi hφ.integrableOn hφ.integrableOn,
    Iic_union_Ioi, setIntegral_univ]

/-- Five-region decomposition of the real convolution `(f ⋆ g) x` across `(-∞, -a]`, `[-a, a]`,
`[a, x - a]`, `[x - a, x + a]`, and `[x + a, ∞)` for `0 ≤ a` and `a ≤ x / 2`, using `u = x - y` on
the upper two regions. -/
theorem convolution_five_regions {x a : ℝ}
    (hint : Integrable (fun y ↦ f (x - y) * g y) volume) (ha₀ : 0 ≤ a) (ha : a ≤ x / 2) :
    (f ⋆ g) x =
      (∫ y in Iic (-a), f (x - y) * g y) +
      (∫ y in Icc (-a) a, f (x - y) * g y) +
      (∫ y in Icc a (x - a), f (x - y) * g y) +
      (∫ y in Icc (-a) a, g (x - y) * f y) +
      (∫ y in Iic (-a), g (x - y) * f y) := by
  rw [convolution_eq_integral_sub, setIntegral_split_Iic_Ioi_dc hint (x + a),
    setIntegral_split_Iic_Ioc hint (by linarith : x - a ≤ x + a),
    setIntegral_split_Iic_Ioc hint (by linarith : a ≤ x - a),
    setIntegral_split_Iic_Ioc hint (by linarith : -a ≤ a),
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc]
  have h4 : ∫ y in Icc (x - a) (x + a), f (x - y) * g y =
      ∫ u in Icc (-a) a, g (x - u) * f u := by
    rw [setIntegral_Icc_sub_left (fun y ↦ f (x - y) * g y) x (x - a) (x + a),
      show x - (x + a) = -a by ring, show x - (x - a) = a by ring]
    congr 1 with u
    rw [sub_sub_cancel, mul_comm]
  have h5 : ∫ y in Ioi (x + a), f (x - y) * g y =
      ∫ u in Iic (-a), g (x - u) * f u := by
    rw [setIntegral_Ioi_sub_left (fun y ↦ f (x - y) * g y) x (x + a),
      show x - (x + a) = -a by ring]
    congr 1 with u
    rw [sub_sub_cancel, mul_comm]
  rw [h4, h5]

/-- Symmetric five-region decomposition of `(f ⋆ f) x` on `ℝ` for `0 ≤ a` and `a ≤ x / 2`. -/
theorem convolution_self_five_regions {x a : ℝ}
    (hint : Integrable (fun y ↦ f (x - y) * f y) volume) (ha₀ : 0 ≤ a) (ha : a ≤ x / 2) :
    (f ⋆ f) x =
      2 * (∫ y in Icc (-a) a, f (x - y) * f y) +
      (∫ y in Icc a (x - a), f (x - y) * f y) +
      2 * (∫ y in Iic (-a), f (x - y) * f y) := by
  rw [convolution_five_regions hint ha₀ ha]
  ring

private lemma setIntegral_Iic_neg_eq_zero_of_neg {φ ψ : ℝ → ℝ} {x a : ℝ}
    (hψ : ∀ t < 0, ψ t = 0) (ha₀ : 0 ≤ a) :
    ∫ y in Iic (-a), φ (x - y) * ψ y = 0 := by
  rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [indicator_apply, mem_Iio, Pi.zero_apply]
  split_ifs with hy
  · rw [hψ y (by linarith), mul_zero]
  · rfl

private lemma setIntegral_Icc_neg_eq_Icc_zero_of_neg {φ ψ : ℝ → ℝ} {x a : ℝ}
    (hψ : ∀ t < 0, ψ t = 0) (ha₀ : 0 ≤ a) :
    ∫ y in Icc (-a) a, φ (x - y) * ψ y = ∫ y in Icc 0 a, φ (x - y) * ψ y := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  congr 1 with y
  simp only [indicator_apply, mem_Icc]
  split_ifs with h1 h2 h2
  · rfl
  · have hy_neg : y < 0 := not_le.mp ((not_and_or.mp h2).resolve_right (not_not.mpr h1.2))
    rw [hψ y hy_neg, mul_zero]
  · exfalso
    exact h1 ⟨by linarith [h2.1], h2.2⟩
  · rfl

/-- Three-region decomposition of `(f ⋆ g) x` for functions vanishing on `(-∞, 0)` with `0 ≤ a`
and `a ≤ x / 2`. -/
theorem convolution_pos_three_regions {x a : ℝ}
    (hf : ∀ t < 0, f t = 0) (hg : ∀ t < 0, g t = 0)
    (hint : Integrable (fun y ↦ f (x - y) * g y) volume) (ha₀ : 0 ≤ a) (ha : a ≤ x / 2) :
    (f ⋆ g) x =
      (∫ y in Icc 0 a, f (x - y) * g y) +
      (∫ y in Icc a (x - a), f (x - y) * g y) +
      (∫ y in Icc 0 a, g (x - y) * f y) := by
  rw [convolution_five_regions hint ha₀ ha,
    setIntegral_Iic_neg_eq_zero_of_neg hg ha₀,
    setIntegral_Iic_neg_eq_zero_of_neg hf ha₀,
    setIntegral_Icc_neg_eq_Icc_zero_of_neg hg ha₀,
    setIntegral_Icc_neg_eq_Icc_zero_of_neg hf ha₀]
  ring

/-- Symmetric two-term decomposition of `(f ⋆ f) x` for a positive-half probability density `f`
with `0 ≤ a` and `a ≤ x / 2`. -/
theorem convolution_self_pos_two_regions {x a : ℝ}
    (hf : IsPosProbDensity f) (hint : Integrable (fun y ↦ f (x - y) * f y) volume)
    (ha₀ : 0 ≤ a) (ha : a ≤ x / 2) :
    (f ⋆ f) x =
      2 * (∫ y in Icc 0 a, f (x - y) * f y) +
      (∫ y in Icc a (x - a), f (x - y) * f y) := by
  rw [convolution_pos_three_regions (fun _ ↦ hf.eq_zero_of_neg) (fun _ ↦ hf.eq_zero_of_neg)
    hint ha₀ ha]
  ring

/-- **Middle-integral characterization of subexponential densities on $[0, \infty)$**: for any
positive-half probability density `f ∈ ℒ` that is `α`-insensitive, `f ∈ 𝒮` if and only if the
normalized middle convolution integral `(∫ y in Icc (α x) (x - α x), f (x - y) * f y) / f x` tends
to `0` as `x → ∞`. -/
theorem isSubexpDensity_iff_middle_integral_pos
    (hf : IsPosProbDensity f) (hlt : IsLongTailedFn f) (hins : IsInsensitive f α) :
    IsSubexpDensity f ↔
      Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x), f (x - y) * f y) / f x) atTop (𝓝 0) := by
  have hI1 : Tendsto (fun x ↦ (∫ y in Icc 0 (α x), f (x - y) * f y) / f x) atTop (𝓝 1) :=
    tendsto_setIntegral_Icc_nonneg_insensitive hf hins hf.isProbDensity.measurable
      hf.isProbDensity.nonneg
  have hev_eq : ∀ᶠ x in atTop,
      (f ⋆ f) x / (2 * f x) =
        (∫ y in Icc 0 (α x), f (x - y) * f y) / f x +
        (1 / 2 : ℝ) * ((∫ y in Icc (α x) (x - α x), f (x - y) * f y) / f x) := by
    filter_upwards [hins.eventually_pos_alpha, hins.eventually_lt_half, hlt.eventually_pos,
      eventually_integrable_convolution_integrand hf.isProbDensity hf.isProbDensity hlt hlt] with
      x hα_pos hα_half hfx_pos hint
    rw [convolution_self_pos_two_regions hf hint hα_pos.le hα_half.le]
    field_simp [hfx_pos.ne']
  rw [isSubexpDensity_iff]
  constructor
  · rintro ⟨-, -, hconv⟩
    have hdiff : Tendsto (fun x ↦ 2 * ((f ⋆ f) x / (2 * f x) -
        (∫ y in Icc 0 (α x), f (x - y) * f y) / f x)) atTop (𝓝 (2 * (1 - 1))) :=
      (hconv.sub hI1).const_mul 2
    rw [sub_self, mul_zero] at hdiff
    refine hdiff.congr' (hev_eq.mono fun x hx ↦ ?_)
    rw [hx]
    ring
  · intro hmid
    refine ⟨hf.isProbDensity, hlt, ?_⟩
    have hsum : Tendsto (fun x ↦ (∫ y in Icc 0 (α x), f (x - y) * f y) / f x +
        (1 / 2 : ℝ) * ((∫ y in Icc (α x) (x - α x), f (x - y) * f y) / f x))
        atTop (𝓝 (1 + (1 / 2 : ℝ) * 0)) :=
      hI1.add (hmid.const_mul (1 / 2 : ℝ))
    rw [mul_zero, add_zero] at hsum
    exact hsum.congr' (hev_eq.mono fun x hx ↦ hx.symm)

/-- **Two-sided integral characterization of subexponential densities on $\mathbb{R}$**: for any
probability density `f ∈ ℒ` that is `α`-insensitive, `f ∈ 𝒮` if and only if both the normalized
middle integral `(∫ y in Icc (α x) (x - α x), f (x - y) * f y) / f x` and the normalized negative
tail integral `(∫ y in Iic (-α x), f (x - y) * f y) / f x` tend to `0` as `x → ∞`. -/
theorem isSubexpDensity_iff_middle_and_neg_integral
    (hf : IsProbDensity f) (hlt : IsLongTailedFn f) (hins : IsInsensitive f α) :
    IsSubexpDensity f ↔
      Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x), f (x - y) * f y) / f x) atTop (𝓝 0) ∧
        Tendsto (fun x ↦ (∫ y in Iic (-α x), f (x - y) * f y) / f x) atTop (𝓝 0) := by
  have hI1 : Tendsto (fun x ↦ (∫ y in Icc (-α x) (α x), f (x - y) * f y) / f x) atTop (𝓝 1) :=
    tendsto_setIntegral_Icc_insensitive hf hins hf.measurable hf.nonneg
  let J₂ : ℝ → ℝ := fun x ↦ (∫ y in Icc (α x) (x - α x), f (x - y) * f y) / f x
  let J₃ : ℝ → ℝ := fun x ↦ (∫ y in Iic (-α x), f (x - y) * f y) / f x
  have hJ₂_nn : ∀ x, 0 ≤ J₂ x := fun x ↦ div_nonneg
    (setIntegral_nonneg measurableSet_Icc fun y _ ↦ mul_nonneg (hf.nonneg _) (hf.nonneg _))
    (hf.nonneg x)
  have hJ₃_nn : ∀ x, 0 ≤ J₃ x := fun x ↦ div_nonneg
    (setIntegral_nonneg measurableSet_Iic fun y _ ↦ mul_nonneg (hf.nonneg _) (hf.nonneg _))
    (hf.nonneg x)
  have hev_eq : ∀ᶠ x in atTop,
      (f ⋆ f) x / (2 * f x) =
        (∫ y in Icc (-α x) (α x), f (x - y) * f y) / f x + (1 / 2 : ℝ) * J₂ x + J₃ x := by
    filter_upwards [hins.eventually_pos_alpha, hins.eventually_lt_half, hlt.eventually_pos,
      eventually_integrable_convolution_integrand hf hf hlt hlt] with
      x hα_pos hα_half hfx_pos hint
    dsimp only [J₂, J₃]
    rw [convolution_self_five_regions hint hα_pos.le hα_half.le]
    field_simp [hfx_pos.ne']
  rw [isSubexpDensity_iff]
  constructor
  · rintro ⟨-, -, hconv⟩
    have hrem : Tendsto (fun x ↦ (1 / 2 : ℝ) * J₂ x + J₃ x) atTop (𝓝 0) := by
      have hsub : Tendsto (fun x ↦ (f ⋆ f) x / (2 * f x) -
          (∫ y in Icc (-α x) (α x), f (x - y) * f y) / f x) atTop (𝓝 (1 - 1)) :=
        hconv.sub hI1
      rw [sub_self] at hsub
      refine hsub.congr' (hev_eq.mono fun x hx ↦ ?_)
      rw [hx]
      ring
    refine ⟨?_, ?_⟩
    · have h2rem : Tendsto (fun x ↦ 2 * ((1 / 2 : ℝ) * J₂ x + J₃ x)) atTop (𝓝 0) := by
        simpa using hrem.const_mul 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2rem
        (Eventually.of_forall hJ₂_nn)
        (Eventually.of_forall fun x ↦ by linarith [hJ₃_nn x])
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrem
        (Eventually.of_forall hJ₃_nn)
        (Eventually.of_forall fun x ↦ by linarith [hJ₂_nn x])
  · rintro ⟨hmid, hneg⟩
    refine ⟨hf, hlt, ?_⟩
    have hsum : Tendsto (fun x ↦ (∫ y in Icc (-α x) (α x), f (x - y) * f y) / f x +
        (1 / 2 : ℝ) * J₂ x + J₃ x) atTop (𝓝 (1 + (1 / 2 : ℝ) * 0 + 0)) :=
      (hI1.add (hmid.const_mul (1 / 2 : ℝ))).add hneg
    rw [mul_zero, add_zero, add_zero] at hsum
    exact hsum.congr' (hev_eq.mono fun x hx ↦ hx.symm)

/-- For any Lebesgue-integrable function `g : ℝ → ℝ` and scale `α(x) → ∞`, the lower-tail integral
`∫ y in Iic (-α x), g y` tends to `0` as `x → ∞`. -/
theorem tendsto_setIntegral_Iic_neg_zero (hg : Integrable g volume) (hα : Tendsto α atTop atTop) :
    Tendsto (fun x ↦ ∫ y in Iic (-α x), g y) atTop (𝓝 0) := by
  have hM : Tendsto (fun M : ℝ ↦ ∫ y in Iic (-M), g y) atTop (𝓝 0) := by
    rw [show (fun M : ℝ ↦ ∫ y in Iic (-M), g y) = fun M ↦ ∫ y, (Iic (-M)).indicator g y from
      funext fun M ↦ (integral_indicator measurableSet_Iic).symm]
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖g y‖)
        (l := atTop) (F := fun M y ↦ (Iic (-M)).indicator g y) (f := fun _ ↦ (0 : ℝ))
        (Eventually.of_forall fun _ ↦
          (aestronglyMeasurable_indicator_iff measurableSet_Iic).mpr
            hg.aestronglyMeasurable.restrict)
        (Eventually.of_forall fun M ↦ Eventually.of_forall fun y ↦ by
          by_cases hy : y ∈ Iic (-M) <;> simp [hy])
        hg.norm
        (Eventually.of_forall fun y ↦ tendsto_const_nhds.congr' <|
          (eventually_gt_atTop (-y)).mono fun M hMy ↦
            (indicator_of_notMem (not_le.mpr (neg_lt.mp hMy)) g).symm)
  exact hM.comp hα

/-- If `f` is an almost decreasing (`∈ 𝒟`), eventually strictly positive probability density, `g` is
a probability density, and `α(x) → ∞`, then the normalized negative-tail convolution integral
`(∫ y in Iic (-α x), f (x - y) * g y) / f x` tends to `0` as `x → ∞`. -/
theorem tendsto_neg_tail_convolution_div_zero_of_isAlmostDecreasing
    (hf : IsProbDensity f) (hg : IsProbDensity g) (hfd : IsAlmostDecreasing f)
    (hα : Tendsto α atTop atTop) (hpos : ∀ᶠ x in atTop, 0 < f x) :
    Tendsto (fun x ↦ (∫ y in Iic (-α x), f (x - y) * g y) / f x) atTop (𝓝 0) := by
  rcases isAlmostDecreasing_iff.mp hfd with ⟨_, x₀, _, K, _, hbound⟩
  have htail : Tendsto (fun x ↦ K * ∫ y in Iic (-α x), g y) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_setIntegral_Iic_neg_zero hg.integrable hα).const_mul K
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
    (Eventually.of_forall fun x ↦ div_nonneg
      (setIntegral_nonneg measurableSet_Iic fun y _ ↦ mul_nonneg (hf.nonneg _) (hg.nonneg _))
      (hf.nonneg x)) ?_
  filter_upwards [eventually_gt_atTop x₀, hα.eventually (eventually_gt_atTop 0), hpos] with
    x hx hαx hfx_pos
  have hpt : ∀ y ∈ Iic (-α x), f (x - y) * g y ≤ K * f x * g y := fun y hy ↦ by
    have hy_neg : 0 < -y := by linarith [mem_Iic.mp hy]
    have hxy : f (x - y) ≤ K * f x := by
      simpa only [sub_eq_add_neg] using hbound x hx (-y) hy_neg
    exact mul_le_mul_of_nonneg_right hxy (hg.nonneg y)
  have hint_on : IntegrableOn (fun y ↦ f (x - y) * g y) (Iic (-α x)) volume := by
    refine (hg.integrable.const_mul (K * f x)).integrableOn.mono'
      (((hf.measurable.comp (measurable_const.sub measurable_id)).mul
        hg.measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg _) (hg.nonneg _))]
    exact hpt y hy
  rw [div_le_iff₀ hfx_pos]
  calc ∫ y in Iic (-α x), f (x - y) * g y
      ≤ ∫ y in Iic (-α x), K * f x * g y :=
        setIntegral_mono_on hint_on (hg.integrable.const_mul (K * f x)).integrableOn
          measurableSet_Iic hpt
    _ = (K * ∫ y in Iic (-α x), g y) * f x := by
        rw [integral_const_mul]
        ring

/-- For an almost decreasing (`∈ 𝒟`) probability density `f ∈ ℒ` on `ℝ` that is `α`-insensitive,
`f ∈ 𝒮` if and only if the normalized middle integral tends to `0`. -/
theorem isSubexpDensity_iff_middle_integral_of_isAlmostDecreasing
    (hf : IsProbDensity f) (hlt : IsLongTailedFn f) (hfd : IsAlmostDecreasing f)
    (hins : IsInsensitive f α) :
    IsSubexpDensity f ↔
      Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x), f (x - y) * f y) / f x) atTop (𝓝 0) := by
  rw [isSubexpDensity_iff_middle_and_neg_integral hf hlt hins]
  exact and_iff_left (tendsto_neg_tail_convolution_div_zero_of_isAlmostDecreasing
    hf hf hfd hins.tendsto_atTop hlt.eventually_pos)

end ConvolutionDecompositions

/-! ### 2. Tail-Equivalence Closure, Conditional Positive-Half Lift, and Scale Invariance -/

section TailEquivalenceAndScale

variable {f g h hPlus : ℝ → ℝ}

private lemma tendsto_middle_integral_zero_of_isEquivalent
    (hf : IsProbDensity f) (hg : IsProbDensity g)
    (hfl : IsLongTailedFn f) (hgl : IsLongTailedFn g)
    {α : ℝ → ℝ} (hα_top : Tendsto α atTop atTop)
    {c : ℝ} (hc : 0 < c) (heq : Tendsto (fun x ↦ g x / f x) atTop (𝓝 c))
    (hmid_f : Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x), f (x - y) * f y) / f x)
      atTop (𝓝 0)) :
    Tendsto (fun x ↦ (∫ y in Icc (α x) (x - α x), g (x - y) * g y) / g x) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp heq (c / 2) (half_pos hc)
  have hub_fn : Tendsto (fun x ↦ 8 * c *
      ((∫ y in Icc (α x) (x - α x), f (x - y) * f y) / f x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hmid_f.const_mul (8 * c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_fn
    (Eventually.of_forall fun x ↦ div_nonneg
      (setIntegral_nonneg measurableSet_Icc fun y _ ↦ mul_nonneg (hg.nonneg _) (hg.nonneg _))
      (hg.nonneg x)) ?_
  filter_upwards [eventually_ge_atTop M, hα_top.eventually (eventually_ge_atTop M),
    hfl.eventually_pos,
    eventually_integrable_convolution_integrand hf hf hfl hfl,
    eventually_integrable_convolution_integrand hg hg hgl hgl] with
    x hxM hαM hfx_pos hint_f hint_g
  have hbounds : ∀ t ≥ M, (c / 2) * f t ≤ g t ∧ g t ≤ 2 * c * f t := fun t ht ↦ by
    have hdist : |g t / f t - c| < c / 2 := by simpa [Real.dist_eq] using hM t ht
    have hlb : c / 2 < g t / f t := by linarith [(abs_lt.mp hdist).1]
    have hub : g t / f t < 2 * c := by linarith [(abs_lt.mp hdist).2, hc]
    have hft_pos : 0 < f t := by
      by_contra! hle
      have h0 : f t = 0 := le_antisymm hle (hf.nonneg t)
      simp [h0] at hlb
      linarith
    exact ⟨(le_div_iff₀ hft_pos).mp hlb.le, (div_le_iff₀ hft_pos).mp hub.le⟩
  have hgx_lb : (c / 2) * f x ≤ g x := (hbounds x hxM).1
  have hpt : ∀ y ∈ Icc (α x) (x - α x),
      g (x - y) * g y ≤ 4 * c ^ 2 * (f (x - y) * f y) := fun y hy ↦ by
    have hy_ub : g y ≤ 2 * c * f y := (hbounds y (hαM.trans hy.1)).2
    have hxy_ub : g (x - y) ≤ 2 * c * f (x - y) :=
      (hbounds (x - y) (by linarith [hy.2])).2
    calc g (x - y) * g y
        ≤ (2 * c * f (x - y)) * (2 * c * f y) :=
          mul_le_mul hxy_ub hy_ub (hg.nonneg y)
            (mul_nonneg (by positivity) (hf.nonneg (x - y)))
      _ = 4 * c ^ 2 * (f (x - y) * f y) := by ring
  have hint_le : ∫ y in Icc (α x) (x - α x), g (x - y) * g y ≤
      4 * c ^ 2 * ∫ y in Icc (α x) (x - α x), f (x - y) * f y := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hint_g.integrableOn
      (hint_f.const_mul (4 * c ^ 2)).integrableOn measurableSet_Icc hpt
  have hint_f_nn : 0 ≤ ∫ y in Icc (α x) (x - α x), f (x - y) * f y :=
    setIntegral_nonneg measurableSet_Icc fun y _ ↦ mul_nonneg (hf.nonneg _) (hf.nonneg _)
  calc (∫ y in Icc (α x) (x - α x), g (x - y) * g y) / g x
      ≤ (4 * c ^ 2 * ∫ y in Icc (α x) (x - α x), f (x - y) * f y) / ((c / 2) * f x) :=
        div_le_div₀ (mul_nonneg (by positivity) hint_f_nn) hint_le
          (mul_pos (half_pos hc) hfx_pos) hgx_lb
    _ = 8 * c * ((∫ y in Icc (α x) (x - α x), f (x - y) * f y) / f x) := by
        field_simp [hc.ne', hfx_pos.ne']
        ring

/-- **Tail-equivalence closure of subexponential densities on $[0, \infty)$**: if `f` and `g` are
positive-half probability densities, `f ∈ 𝒮`, and `g(x) / f(x) → c` as `x → ∞` for some `0 < c`,
then `g ∈ 𝒮`. -/
theorem IsSubexpDensity.of_isEquivalent_pos
    (hf : IsPosProbDensity f) (hg : IsPosProbDensity g) (hfs : IsSubexpDensity f)
    {c : ℝ} (hc : 0 < c) (heq : Tendsto (fun x ↦ g x / f x) atTop (𝓝 c)) :
    IsSubexpDensity g := by
  have hfl : IsLongTailedFn f := (isSubexpDensity_iff.mp hfs).2.1
  have hgl : IsLongTailedFn g :=
    IsLongTailedFn.of_isEquivalent hg.isProbDensity.measurable hg.isProbDensity.nonneg hfl hc heq
  obtain ⟨α, hins_f⟩ := hfl.exists_isInsensitive
  have hins_g : IsInsensitive g α := IsInsensitive.of_isEquivalent hins_f hc heq
  have hmid_f := (isSubexpDensity_iff_middle_integral_pos hf hfl hins_f).mp hfs
  exact (isSubexpDensity_iff_middle_integral_pos hg hgl hins_g).mpr
    (tendsto_middle_integral_zero_of_isEquivalent hf.isProbDensity hg.isProbDensity
      hfl hgl hins_f.tendsto_atTop hc heq hmid_f)

/-- **Tail-equivalence closure of subexponential densities on $\mathbb{R}$ under $\mathcal{D}$**:
if `f` and `g` are probability densities on `ℝ`, `f ∈ 𝒮 ∩ 𝒟`, and `g(x) / f(x) → c` as `x → ∞` for
some `0 < c`, then `g ∈ 𝒮`. -/
theorem IsSubexpDensity.of_isEquivalent_of_isAlmostDecreasing
    (hf : IsProbDensity f) (hg : IsProbDensity g) (hfs : IsSubexpDensity f)
    (hfd : IsAlmostDecreasing f) {c : ℝ} (hc : 0 < c)
    (heq : Tendsto (fun x ↦ g x / f x) atTop (𝓝 c)) :
    IsSubexpDensity g := by
  have hfl : IsLongTailedFn f := (isSubexpDensity_iff.mp hfs).2.1
  have hgl : IsLongTailedFn g :=
    IsLongTailedFn.of_isEquivalent hg.measurable hg.nonneg hfl hc heq
  have hgd : IsAlmostDecreasing g :=
    IsAlmostDecreasing.of_isEquivalent hg.nonneg hfd hc heq
  obtain ⟨α, hins_f⟩ := hfl.exists_isInsensitive
  have hins_g : IsInsensitive g α := IsInsensitive.of_isEquivalent hins_f hc heq
  have hmid_f := ((isSubexpDensity_iff_middle_and_neg_integral hf hfl hins_f).mp hfs).1
  exact (isSubexpDensity_iff_middle_integral_of_isAlmostDecreasing hg hgl hgd hins_g).mpr
    (tendsto_middle_integral_zero_of_isEquivalent hf hg hfl hgl hins_f.tendsto_atTop hc heq hmid_f)

/-- **Positive-half equivalence for two-sided almost decreasing densities**: if `h` is an almost
decreasing probability density on `ℝ` and `hPlus` is a positive-half probability density satisfying
`h x = c * hPlus x` for all `x ≥ 0` with `0 < c`, then `h ∈ 𝒮` if and only if `hPlus ∈ 𝒮`. -/
theorem isSubexpDensity_iff_pos_part_of_isAlmostDecreasing
    (hh : IsProbDensity h) (hhd : IsAlmostDecreasing h) (hhp : IsPosProbDensity hPlus)
    {c : ℝ} (hc : 0 < c) (heq : ∀ x ≥ 0, h x = c * hPlus x) :
    IsSubexpDensity h ↔ IsSubexpDensity hPlus := by
  constructor
  · intro hhs
    have hhl : IsLongTailedFn h := (isSubexpDensity_iff.mp hhs).2.1
    have hlim : Tendsto (fun x ↦ hPlus x / h x) atTop (𝓝 c⁻¹) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ), hhl.eventually_pos] with x hx0 hhx_pos
      have hhx_eq := heq x hx0
      have hhpx_pos : 0 < hPlus x := by
        by_contra! hle
        have h0 : hPlus x = 0 := le_antisymm hle (hhp.isProbDensity.nonneg x)
        rw [h0, mul_zero] at hhx_eq
        linarith
      rw [hhx_eq]
      field_simp [hc.ne', hhpx_pos.ne']
    exact IsSubexpDensity.of_isEquivalent_of_isAlmostDecreasing
      hh hhp.isProbDensity hhs hhd (inv_pos.mpr hc) hlim
  · intro hhs_plus
    have hhpl : IsLongTailedFn hPlus := (isSubexpDensity_iff.mp hhs_plus).2.1
    have hlim_fwd : Tendsto (fun x ↦ h x / hPlus x) atTop (𝓝 c) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ), hhpl.eventually_pos] with x hx0 hhpx_pos
      rw [heq x hx0, mul_div_cancel_right₀ _ hhpx_pos.ne']
    have hlim_inv : Tendsto (fun x ↦ hPlus x / h x) atTop (𝓝 c⁻¹) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ), hhpl.eventually_pos] with x hx0 hhpx_pos
      rw [heq x hx0]
      field_simp [hc.ne', hhpx_pos.ne']
    have hhpd : IsAlmostDecreasing hPlus :=
      IsAlmostDecreasing.of_isEquivalent hhp.isProbDensity.nonneg hhd (inv_pos.mpr hc) hlim_inv
    exact IsSubexpDensity.of_isEquivalent_of_isAlmostDecreasing
      hhp.isProbDensity hh hhs_plus hhpd hc hlim_fwd

/-- **Conditional positive-half lift to $\mathbb{R}$**: if `h ∈ 𝒟` is an almost decreasing
probability density on `ℝ` matching `c * hPlus` (`0 < c`) on `[0, ∞)` for a positive-half
subexponential density `hPlus ∈ 𝒮`, then `h ∈ 𝒮`. -/
theorem isSubexpDensity_of_pos_part_of_isAlmostDecreasing
    (hh : IsProbDensity h) (hhd : IsAlmostDecreasing h)
    (hhp : IsPosProbDensity hPlus) (hhs : IsSubexpDensity hPlus)
    {c : ℝ} (hc : 0 < c) (heq : ∀ x ≥ 0, h x = c * hPlus x) :
    IsSubexpDensity h :=
  (isSubexpDensity_iff_pos_part_of_isAlmostDecreasing hh hhd hhp hc heq).mpr hhs

/-- Positive scale dilation `x ↦ lam⁻¹ * f (x / lam)` (`0 < lam`) preserves `IsProbDensity`. -/
theorem IsProbDensity.scale_div (hf : IsProbDensity f) {lam : ℝ} (hlam : 0 < lam) :
    IsProbDensity (fun x ↦ lam⁻¹ * f (x / lam)) := by
  refine isProbDensity_iff.mpr
    ⟨(hf.measurable.comp (measurable_id.div_const lam)).const_mul lam⁻¹,
      fun x ↦ mul_nonneg (inv_nonneg.mpr hlam.le) (hf.nonneg _),
      ((integrable_comp_div_iff f hlam.ne').mpr hf.integrable).const_mul lam⁻¹, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hlam, smul_eq_mul,
    hf.integral_eq_one, mul_one, inv_mul_cancel₀ hlam.ne']

/-- Positive scale dilation `x ↦ lam⁻¹ * f (x / lam)` (`0 < lam`) preserves `IsPosProbDensity`. -/
theorem IsPosProbDensity.scale_div (hf : IsPosProbDensity f) {lam : ℝ} (hlam : 0 < lam) :
    IsPosProbDensity (fun x ↦ lam⁻¹ * f (x / lam)) :=
  isPosProbDensity_iff.mpr ⟨hf.isProbDensity.scale_div hlam, fun x hx ↦ by
    rw [hf.eq_zero_of_neg (div_neg_of_neg_of_pos hx hlam), mul_zero]⟩

/-- Positive scale dilation `x ↦ lam⁻¹ * f (x / lam)` (`0 < lam`) preserves `IsLongTailedFn`. -/
theorem IsLongTailedFn.scale_div (hf : IsLongTailedFn f) {lam : ℝ} (hlam : 0 < lam) :
    IsLongTailedFn (fun x ↦ lam⁻¹ * f (x / lam)) := by
  rw [isLongTailedFn_iff]
  refine ⟨(hf.measurable.comp (measurable_id.div_const lam)).const_mul lam⁻¹,
    fun x ↦ mul_nonneg (inv_nonneg.mpr hlam.le) (hf.nonneg _), fun y ↦ ?_⟩
  have hcomp : Tendsto (fun x : ℝ ↦ f (x / lam - y / lam) / f (x / lam)) atTop (𝓝 1) :=
    ((isLongTailedFn_iff.mp hf).2.2 (y / lam)).comp (tendsto_id.atTop_div_const hlam)
  refine hcomp.congr fun x ↦ ?_
  rw [mul_div_mul_left _ _ (inv_ne_zero hlam.ne'), sub_div]

/-- Positive scale dilation `x ↦ lam⁻¹ * f (x / lam)` (`0 < lam`) preserves
`IsAlmostDecreasing`. -/
theorem IsAlmostDecreasing.scale_div (hf : IsAlmostDecreasing f) {lam : ℝ} (hlam : 0 < lam) :
    IsAlmostDecreasing (fun x ↦ lam⁻¹ * f (x / lam)) := by
  rcases isAlmostDecreasing_iff.mp hf with ⟨hnn, x₀, hx₀, K, hK, hbound⟩
  refine isAlmostDecreasing_iff.mpr ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hlam.le) (hnn _),
    lam * x₀, mul_pos hlam hx₀, K, hK, fun x hx y hy ↦ ?_⟩
  rw [add_div]
  have hx_div : x₀ < x / lam := (lt_div_iff₀' hlam).mpr hx
  have hy_div : 0 < y / lam := div_pos hy hlam
  calc lam⁻¹ * f (x / lam + y / lam)
      ≤ lam⁻¹ * (K * f (x / lam)) :=
        mul_le_mul_of_nonneg_left (hbound _ hx_div _ hy_div) (inv_nonneg.mpr hlam.le)
    _ = K * (lam⁻¹ * f (x / lam)) := by ring

/-- Positive scale dilation `x ↦ lam⁻¹ * f (x / lam)` (`0 < lam`) preserves `IsSubexpDensity`. -/
theorem IsSubexpDensity.scale_div (hf : IsSubexpDensity f) {lam : ℝ} (hlam : 0 < lam) :
    IsSubexpDensity (fun x ↦ lam⁻¹ * f (x / lam)) := by
  rcases isSubexpDensity_iff.mp hf with ⟨hfd, hfl, hconv⟩
  rw [isSubexpDensity_iff]
  refine ⟨hfd.scale_div hlam, hfl.scale_div hlam, ?_⟩
  have hself_conv : ∀ x : ℝ,
      ((fun t ↦ lam⁻¹ * f (t / lam)) ⋆ (fun t ↦ lam⁻¹ * f (t / lam))) x =
        lam⁻¹ * (f ⋆ f) (x / lam) := fun x ↦ by
    rw [convolution_eq_integral_sub]
    have hrew : (fun y ↦ lam⁻¹ * f ((x - y) / lam) * (lam⁻¹ * f (y / lam))) =
        fun y ↦ (lam⁻¹ * lam⁻¹) * (f (x / lam - y / lam) * f (y / lam)) := by
      ext y
      rw [sub_div]
      ring
    rw [hrew, integral_const_mul,
      Measure.integral_comp_div (fun v ↦ f (x / lam - v) * f v) lam,
      abs_of_pos hlam, smul_eq_mul, ← convolution_eq_integral_sub]
    field_simp [hlam.ne']
  have hcomp : Tendsto (fun x : ℝ ↦ (f ⋆ f) (x / lam) / (2 * f (x / lam))) atTop (𝓝 1) :=
    hconv.comp (tendsto_id.atTop_div_const hlam)
  refine hcomp.congr fun x ↦ ?_
  rw [hself_conv x, show 2 * (lam⁻¹ * f (x / lam)) = lam⁻¹ * (2 * f (x / lam)) by ring,
    mul_div_mul_left _ _ (inv_ne_zero hlam.ne')]

end TailEquivalenceAndScale

/-! ### 3. Sharp Subexponentiality of Weibull Probability Densities and Distributions -/

section WeibullSubexponentiality

private lemma weibullPDFReal_eq_scale_div {k lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    TauCeti.Probability.weibullPDFReal k lam x =
      lam⁻¹ * TauCeti.Probability.weibullPDFReal k 1 (x / lam) := by
  by_cases hk : 0 < k
  · by_cases hx : 0 < x
    · have hx_div : 0 < x / lam := div_pos hx hlam
      rw [TauCeti.Probability.weibullPDFReal_of_pos hk hlam hx,
        TauCeti.Probability.weibullPDFReal_of_pos hk zero_lt_one hx_div,
        div_one, div_one]
      ring
    · push Not at hx
      have hx_div : x / lam ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx hlam.le
      rw [TauCeti.Probability.weibullPDFReal_of_nonpos hx,
        TauCeti.Probability.weibullPDFReal_of_nonpos hx_div, mul_zero]
  · push Not at hk
    rw [TauCeti.Probability.weibullPDFReal_of_shape_nonpos hk,
      TauCeti.Probability.weibullPDFReal_of_shape_nonpos hk, mul_zero]

/-- For every shape `0 < k` and scale `0 < lam`, `TauCeti.Probability.weibullPDFReal k lam` is a
positive-half probability density (`IsPosProbDensity`). -/
theorem isPosProbDensity_weibullPDFReal {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    IsPosProbDensity (TauCeti.Probability.weibullPDFReal k lam) :=
  isPosProbDensity_iff.mpr
    ⟨isProbDensity_iff.mpr
      ⟨TauCeti.Probability.measurable_weibullPDFReal k lam,
       TauCeti.Probability.weibullPDFReal_nonneg k lam,
       TauCeti.Probability.integrable_weibullPDFReal k lam,
       TauCeti.Probability.integral_weibullPDFReal hk hlam⟩,
     fun _ hx ↦ TauCeti.Probability.weibullPDFReal_of_nonpos hx.le k lam⟩

/-- The induced density measure of `TauCeti.Probability.weibullPDFReal k lam` coincides with the
canonical Weibull measure `TauCeti.Probability.weibullMeasure k lam`. -/
theorem densityMeasure_weibullPDFReal (k lam : ℝ) :
    densityMeasure (TauCeti.Probability.weibullPDFReal k lam) =
      TauCeti.Probability.weibullMeasure k lam := by
  rw [densityMeasure_def, TauCeti.Probability.weibullMeasure_def]
  congr 1 with x
  exact (TauCeti.Probability.weibullPDF_eq_ofReal k lam x).symm

/-- For heavy-tailed shape `0 < k < 1` and scale `0 < lam`, the Weibull density
`TauCeti.Probability.weibullPDFReal k lam` is antitone on `(0, ∞)`. -/
theorem antitoneOn_weibullPDFReal {k lam : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hlam : 0 < lam) :
    AntitoneOn (TauCeti.Probability.weibullPDFReal k lam) (Ioi 0) := by
  intro x hx y hy hxy
  rw [TauCeti.Probability.weibullPDFReal_of_pos hk0 hlam hx,
    TauCeti.Probability.weibullPDFReal_of_pos hk0 hlam hy]
  have hxl : 0 < x / lam := div_pos hx hlam
  have hyl : 0 < y / lam := div_pos hy hlam
  have hxyl : x / lam ≤ y / lam := div_le_div_of_nonneg_right hxy hlam.le
  have hrpow : (y / lam) ^ (k - 1) ≤ (x / lam) ^ (k - 1) := by
    have hneg : k - 1 = -(1 - k) := by ring
    rw [hneg, Real.rpow_neg hyl.le, Real.rpow_neg hxl.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hxl (1 - k))
      (Real.rpow_le_rpow hxl.le hxyl (sub_nonneg.mpr hk1.le))
  have hexp : Real.exp (-(y / lam) ^ k) ≤ Real.exp (-(x / lam) ^ k) :=
    Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow hxl.le hxyl hk0.le))
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hrpow hexp (Real.exp_pos _).le (Real.rpow_pos_of_pos hxl _).le)
    (div_nonneg hk0.le hlam.le)

/-- For `0 < k < 1` and `0 < lam`, `TauCeti.Probability.weibullPDFReal k lam` belongs to the
asymptotically non-increasing class `𝒜` (`IsAsymptoticNonIncreasing`). -/
theorem isAsymptoticNonIncreasing_weibullPDFReal {k lam : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hlam : 0 < lam) :
    IsAsymptoticNonIncreasing (TauCeti.Probability.weibullPDFReal k lam) :=
  IsAsymptoticNonIncreasing.of_antitoneOn
    (TauCeti.Probability.weibullPDFReal_nonneg k lam) zero_lt_one
    (fun _ hx ↦ (TauCeti.Probability.weibullPDFReal_pos_iff hk0 hlam).mpr
      (zero_lt_one.trans_le hx))
    ((antitoneOn_weibullPDFReal hk0 hk1 hlam).mono fun _ ht ↦ zero_lt_one.trans_le ht)

/-- For `0 < k < 1` and `0 < lam`, `TauCeti.Probability.weibullPDFReal k lam` belongs to the almost
decreasing class `𝒟` (`IsAlmostDecreasing`). -/
theorem isAlmostDecreasing_weibullPDFReal {k lam : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (hlam : 0 < lam) :
    IsAlmostDecreasing (TauCeti.Probability.weibullPDFReal k lam) :=
  (isAsymptoticNonIncreasing_weibullPDFReal hk0 hk1 hlam).isAlmostDecreasing

private lemma abs_rpow_sub_rpow_le {k a u v : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (ha : 0 < a)
    (hu : a ≤ u) (hv : a ≤ v) :
    |v ^ k - u ^ k| ≤ k * a ^ (k - 1) * |v - u| := by
  have hderiv : ∀ t ∈ Ici a,
      HasDerivWithinAt (fun t : ℝ ↦ t ^ k) (k * t ^ (k - 1)) (Ici a) t := fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl (ha.trans_le ht).ne')).hasDerivWithinAt
  have hbound : ∀ t ∈ Ici a, ‖k * t ^ (k - 1)‖ ≤ k * a ^ (k - 1) := fun t ht ↦ by
    have ht_pos : 0 < t := ha.trans_le ht
    rw [Real.norm_of_nonneg (mul_nonneg hk0.le (Real.rpow_pos_of_pos ht_pos _).le)]
    refine mul_le_mul_of_nonneg_left ?_ hk0.le
    rw [show k - 1 = -(1 - k) by ring, Real.rpow_neg ht_pos.le, Real.rpow_neg ha.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha (1 - k))
      (Real.rpow_le_rpow ha.le ht (sub_nonneg.mpr hk1.le))
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Ici a) hu hv

private lemma weibullPDFReal_one_div_eq {k u v : ℝ} (hk0 : 0 < k) (hu : 0 < u) (hv : 0 < v) :
    TauCeti.Probability.weibullPDFReal k 1 u / TauCeti.Probability.weibullPDFReal k 1 v =
      (u / v) ^ (k - 1) * Real.exp (v ^ k - u ^ k) := by
  rw [TauCeti.Probability.weibullPDFReal_of_pos hk0 zero_lt_one hu,
    TauCeti.Probability.weibullPDFReal_of_pos hk0 zero_lt_one hv,
    div_one, div_one, div_one, Real.div_rpow hu.le hv.le, Real.exp_sub,
    Real.exp_neg, Real.exp_neg]
  field_simp [hk0.ne', (Real.rpow_pos_of_pos hv (k - 1)).ne',
    (Real.exp_pos (u ^ k)).ne', (Real.exp_pos (v ^ k)).ne']

private lemma mul_rpow_half_mul_rpow_sub {k x : ℝ} (hx0 : 0 < x) :
    k * (x / 2) ^ (k - 1) * x ^ ((1 - k) / 2) =
      k * 2 ^ (1 - k) * x ^ (-((1 - k) / 2)) := by
  have hhalf : (x / 2) ^ (k - 1) = 2 ^ (1 - k) * x ^ (k - 1) := by
    rw [div_eq_mul_inv, Real.mul_rpow hx0.le (by norm_num),
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      show -(k - 1) = 1 - k by ring, mul_comm]
  have hxpow : x ^ (k - 1) * x ^ ((1 - k) / 2) = x ^ (-((1 - k) / 2)) := by
    rw [← Real.rpow_add hx0]
    congr 1; ring
  calc k * (x / 2) ^ (k - 1) * x ^ ((1 - k) / 2)
      = k * 2 ^ (1 - k) * (x ^ (k - 1) * x ^ ((1 - k) / 2)) := by rw [hhalf]; ring
    _ = k * 2 ^ (1 - k) * x ^ (-((1 - k) / 2)) := by rw [hxpow]

private lemma isLongTailedFn_weibullPDFReal_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    IsLongTailedFn (TauCeti.Probability.weibullPDFReal k 1) := by
  rw [isLongTailedFn_iff]
  refine ⟨TauCeti.Probability.measurable_weibullPDFReal k 1,
    TauCeti.Probability.weibullPDFReal_nonneg k 1, fun y ↦ ?_⟩
  have hpow : Tendsto (fun x : ℝ ↦ (1 - y / x) ^ (k - 1)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun x : ℝ ↦ 1 - y / x) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := y)).div_atTop tendsto_id)
    simpa using hbase.rpow_const (Or.inl one_ne_zero)
  have hexp_arg : Tendsto (fun x : ℝ ↦ x ^ k - (x - y) ^ k) atTop (𝓝 0) := by
    have hub : Tendsto (fun x : ℝ ↦ k * (2 ^ (1 - k) * |y|) * x ^ (-(1 - k)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr hk1)).const_mul (k * (2 ^ (1 - k) * |y|))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 * |y|))] with x hx
    have hx_pos : 0 < x := by linarith [le_max_left 2 (2 * |y|)]
    have hxy_ge : x / 2 ≤ x - y := by
      have : y ≤ |y| := le_abs_self y
      linarith [le_max_right 2 (2 * |y|)]
    rw [Real.norm_eq_abs]
    calc |x ^ k - (x - y) ^ k|
        ≤ k * (x / 2) ^ (k - 1) * |x - (x - y)| :=
          abs_rpow_sub_rpow_le hk0 hk1 (half_pos hx_pos) hxy_ge (half_le_self hx_pos.le)
      _ = k * (2 ^ (1 - k) * |y|) * x ^ (-(1 - k)) := by
          rw [show x - (x - y) = y by ring, div_eq_mul_inv,
            Real.mul_rpow hx_pos.le (by norm_num),
            show ((2 : ℝ)⁻¹) ^ (k - 1) = 2 ^ (1 - k) by
              rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
              congr 1; ring,
            show k - 1 = -(1 - k) by ring]
          ring
  have hprod : Tendsto (fun x : ℝ ↦ (1 - y / x) ^ (k - 1) * Real.exp (x ^ k - (x - y) ^ k))
      atTop (𝓝 1) := by
    simpa using hpow.mul (Real.continuous_exp.continuousAt.tendsto.comp hexp_arg)
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 y)] with x hx
  have hx0 : 0 < x := lt_of_le_of_lt (le_max_left 0 y) hx
  have hxy0 : 0 < x - y := sub_pos.mpr (lt_of_le_of_lt (le_max_right 0 y) hx)
  rw [weibullPDFReal_one_div_eq hk0 hxy0 hx0, sub_div, div_self hx0.ne']

/-- For heavy-tailed shape `0 < k < 1` and scale `0 < lam`, the Weibull density
`TauCeti.Probability.weibullPDFReal k lam` is long-tailed (`∈ ℒ`). -/
theorem isLongTailedFn_weibullPDFReal {k lam : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hlam : 0 < lam) :
    IsLongTailedFn (TauCeti.Probability.weibullPDFReal k lam) := by
  have heq : TauCeti.Probability.weibullPDFReal k lam =
      fun x ↦ lam⁻¹ * TauCeti.Probability.weibullPDFReal k 1 (x / lam) :=
    funext (weibullPDFReal_eq_scale_div hlam)
  rw [heq]
  exact (isLongTailedFn_weibullPDFReal_one hk0 hk1).scale_div hlam

private lemma isInsensitive_weibullPDFReal_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    IsInsensitive (TauCeti.Probability.weibullPDFReal k 1)
      (fun x ↦ x ^ ((1 - k) / 2)) := by
  let β : ℝ := (1 - k) / 2
  have hβ0 : 0 < β := by dsimp [β]; linarith
  have h1mβ : 0 < 1 - β := by dsimp [β]; linarith
  have hlt_half : ∀ᶠ x : ℝ in atTop, x ^ β < x / 2 := by
    have hlim : Tendsto (fun x : ℝ ↦ x ^ (-(1 - β))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop h1mβ
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx hlt
    have hrew : x ^ β = x * x ^ (-(1 - β)) := by
      rw [← Real.rpow_one_add' hx.le (by linarith)]
      congr 1; ring
    rw [hrew]
    nlinarith
  refine isInsensitive_iff.mpr ⟨tendsto_rpow_atTop hβ0, hlt_half, fun ε hε ↦ ?_⟩
  let η : ℝ := min (ε / 3) (1 / 2)
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hpow_cont : ContinuousAt (fun t : ℝ ↦ t ^ (k - 1)) 1 :=
    Real.continuousAt_rpow_const 1 (k - 1) (Or.inl one_ne_zero)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hpow_cont η hη0
  have hexp_cont : ContinuousAt Real.exp 0 := Real.continuous_exp.continuousAt
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hexp_cont η hη0
  have hlim1 : Tendsto (fun x : ℝ ↦ x ^ (-(1 - β))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop h1mβ
  have hlim2 : Tendsto (fun x : ℝ ↦ k * 2 ^ (1 - k) * x ^ (-β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hβ0).const_mul (k * 2 ^ (1 - k))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlt_half,
    hlim1.eventually (Iio_mem_nhds hδ₁_pos),
    hlim2.eventually (Iio_mem_nhds hδ₂_pos)] with x hx0 hxhalf hx1 hx2 y hy
  have hxy_ge : x / 2 ≤ x - y := by linarith [(abs_le.mp hy).2]
  have hxy0 : 0 < x - y := (half_pos hx0).trans_le hxy_ge
  rw [weibullPDFReal_one_div_eq hk0 hxy0 hx0]
  have hdist1 : |((x - y) / x) ^ (k - 1) - 1| < η := by
    have hd : |(x - y) / x - 1| < δ₁ := by
      rw [sub_div, div_self hx0.ne', sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos hx0]
      calc |y| / x ≤ x ^ β / x := div_le_div_of_nonneg_right hy hx0.le
        _ = x ^ (-(1 - β)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hx0]
            congr 1; ring
        _ < δ₁ := hx1
    simpa [Real.dist_eq] using hδ₁ hd
  have hdist2 : |Real.exp (x ^ k - (x - y) ^ k) - 1| < η := by
    have hd : |x ^ k - (x - y) ^ k| < δ₂ := by
      calc |x ^ k - (x - y) ^ k|
          ≤ k * (x / 2) ^ (k - 1) * |x - (x - y)| :=
            abs_rpow_sub_rpow_le hk0 hk1 (half_pos hx0) hxy_ge (half_le_self hx0.le)
        _ ≤ k * (x / 2) ^ (k - 1) * x ^ β := by
            rw [show x - (x - y) = y by ring]
            exact mul_le_mul_of_nonneg_left hy
              (mul_nonneg hk0.le (Real.rpow_pos_of_pos (half_pos hx0) _).le)
        _ = k * 2 ^ (1 - k) * x ^ (-β) := mul_rpow_half_mul_rpow_sub hx0
        _ < δ₂ := hx2
    simpa [Real.dist_eq] using hδ₂ (by simpa [Real.dist_eq] using hd)
  let A : ℝ := ((x - y) / x) ^ (k - 1)
  let B : ℝ := Real.exp (x ^ k - (x - y) ^ k)
  have hA_ub : |A| ≤ 3 / 2 := by
    rw [abs_le]
    have := abs_lt.mp hdist1
    have hη_half : η ≤ 1 / 2 := min_le_right _ _
    constructor <;> linarith
  calc |A * B - 1|
      = |A * (B - 1) + (A - 1)| := by ring_nf
    _ ≤ |A * (B - 1)| + |A - 1| := abs_add_le _ _
    _ = |A| * |B - 1| + |A - 1| := by rw [abs_mul]
    _ ≤ (3 / 2) * η + η := by nlinarith [abs_nonneg (B - 1), hA_ub, hdist2.le, hdist1.le]
    _ ≤ 3 * η := by linarith
    _ ≤ ε := by linarith [min_le_left (ε / 3) (1 / 2)]

private lemma rpow_add_rpow_ge_endpoints {k x a y : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (ha0 : 0 ≤ a) (hay : a ≤ y) (hyx : y ≤ x - a) :
    a ^ k + (x - a) ^ k ≤ (x - y) ^ k + y ^ k := by
  rcases eq_or_lt_of_le (hay.trans hyx) with heq | hlt
  · have hya : y = a := le_antisymm (hyx.trans_eq heq.symm) hay
    rw [hya, add_comm]
  · have hconc := Real.concaveOn_rpow hk0 hk1
    let L : ℝ := (x - a) - a
    have hL : 0 < L := sub_pos.mpr hlt
    let θ : ℝ := (y - a) / L
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hay) hL.le
    have h1θ0 : 0 ≤ 1 - θ := by
      dsimp [θ, L]
      rw [sub_div' hL.ne']
      exact div_nonneg (by linarith) hL.le
    have ha_mem : a ∈ Ici (0 : ℝ) := ha0
    have hxa_mem : x - a ∈ Ici (0 : ℝ) := ha0.trans hlt.le
    have hy_comb : (1 - θ) • a + θ • (x - a) = y := by
      simp only [smul_eq_mul, θ, L]
      field_simp [hL.ne']
      ring
    have hxy_comb : θ • a + (1 - θ) • (x - a) = x - y := by
      simp only [smul_eq_mul, θ, L]
      field_simp [hL.ne']
      ring
    have h1 := hconc.2 ha_mem hxa_mem h1θ0 hθ0 (by ring)
    have h2 := hconc.2 ha_mem hxa_mem hθ0 h1θ0 (by ring)
    rw [hy_comb] at h1
    rw [hxy_comb] at h2
    simp only [smul_eq_mul] at h1 h2
    linarith

private lemma tendsto_mul_exp_neg_half_rpow_zero {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun x : ℝ ↦ x * Real.exp (-(1 / 2 : ℝ) * x ^ θ)) atTop (𝓝 0) := by
  let m : ℕ := Nat.ceil (θ⁻¹)
  have hm_ge : θ⁻¹ ≤ (m : ℝ) := Nat.le_ceil _
  have hu_top : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ θ) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) (tendsto_rpow_atTop hθ)
  have hdom : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ (θ⁻¹) *
      (((1 / 2 : ℝ) * x ^ θ) ^ m * Real.exp (-((1 / 2 : ℝ) * x ^ θ)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp hu_top).const_mul ((2 : ℝ) ^ (θ⁻¹))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact mul_nonneg hx (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (0 : ℝ),
      hu_top.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hu1
    have hx_eq : x = (2 : ℝ) ^ (θ⁻¹) * ((1 / 2 : ℝ) * x ^ θ) ^ (θ⁻¹) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx θ), ← mul_assoc,
        ← Real.mul_rpow (by norm_num) (by norm_num),
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.one_rpow, one_mul,
        ← Real.rpow_mul hx, mul_inv_cancel₀ hθ.ne', Real.rpow_one]
    have hupow : ((1 / 2 : ℝ) * x ^ θ) ^ (θ⁻¹) ≤ ((1 / 2 : ℝ) * x ^ θ) ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hu1 hm_ge
    rw [show -(1 / 2 : ℝ) * x ^ θ = -((1 / 2 : ℝ) * x ^ θ) by ring]
    calc x * Real.exp (-((1 / 2 : ℝ) * x ^ θ))
        = (2 : ℝ) ^ (θ⁻¹) * ((1 / 2 : ℝ) * x ^ θ) ^ (θ⁻¹) *
            Real.exp (-((1 / 2 : ℝ) * x ^ θ)) := by rw [← hx_eq]
      _ ≤ (2 : ℝ) ^ (θ⁻¹) * (((1 / 2 : ℝ) * x ^ θ) ^ m *
            Real.exp (-((1 / 2 : ℝ) * x ^ θ))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hupow (Real.exp_pos _).le)
            (Real.rpow_nonneg (by norm_num) _)

private lemma isSubexpDensity_weibullPDFReal_one {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    IsSubexpDensity (TauCeti.Probability.weibullPDFReal k 1) := by
  let w : ℝ → ℝ := TauCeti.Probability.weibullPDFReal k 1
  let β : ℝ := (1 - k) / 2
  let α : ℝ → ℝ := fun x ↦ x ^ β
  have hβ0 : 0 < β := by dsimp [β]; linarith
  have hθ0 : 0 < k * β := mul_pos hk0 hβ0
  have hwp : IsPosProbDensity w := isPosProbDensity_weibullPDFReal hk0 zero_lt_one
  have hwl : IsLongTailedFn w := isLongTailedFn_weibullPDFReal_one hk0 hk1
  have hins : IsInsensitive w α := isInsensitive_weibullPDFReal_one hk0 hk1
  rw [isSubexpDensity_iff_middle_integral_pos hwp hwl hins]
  have hub_lim : Tendsto (fun x : ℝ ↦ k * 2 ^ (1 - k) *
      (x * Real.exp (-(1 / 2 : ℝ) * x ^ (k * β)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_mul_exp_neg_half_rpow_zero hθ0).const_mul (k * 2 ^ (1 - k))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim
    (Eventually.of_forall fun x ↦ div_nonneg
      (setIntegral_nonneg measurableSet_Icc fun y _ ↦
        mul_nonneg (hwp.isProbDensity.nonneg _) (hwp.isProbDensity.nonneg _))
      (hwp.isProbDensity.nonneg x)) ?_
  have hdiff_zero : Tendsto (fun x : ℝ ↦ k * 2 ^ (1 - k) * x ^ (-β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hβ0).const_mul (k * 2 ^ (1 - k))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hins.eventually_lt_half,
    (tendsto_rpow_atTop hβ0).eventually (eventually_ge_atTop (1 : ℝ)),
    (tendsto_rpow_atTop hθ0).eventually (eventually_ge_atTop (2 : ℝ)),
    hdiff_zero.eventually (Iio_mem_nhds zero_lt_one),
    eventually_integrable_convolution_integrand hwp.isProbDensity hwp.isProbDensity hwl hwl] with
    x hx0 hxhalf hα1 hxθ2 hdiff1 hint
  have hwx_pos : 0 < w x :=
    (TauCeti.Probability.weibullPDFReal_pos_iff hk0 zero_lt_one).mpr hx0
  have hxk_diff : x ^ k - (x - α x) ^ k ≤ (1 / 2 : ℝ) * (α x) ^ k := by
    have hxy_ge : x / 2 ≤ x - α x := by linarith
    have hmvt : |x ^ k - (x - α x) ^ k| ≤ k * 2 ^ (1 - k) * x ^ (-β) := by
      calc |x ^ k - (x - α x) ^ k|
          ≤ k * (x / 2) ^ (k - 1) * |x - (x - α x)| :=
            abs_rpow_sub_rpow_le hk0 hk1 (half_pos hx0) hxy_ge (half_le_self hx0.le)
        _ = k * (x / 2) ^ (k - 1) * x ^ β := by
            rw [show x - (x - α x) = x ^ β by dsimp [α]; ring,
              abs_of_nonneg (Real.rpow_nonneg hx0.le β)]
        _ = k * 2 ^ (1 - k) * x ^ (-β) := mul_rpow_half_mul_rpow_sub hx0
    have hαk_eq : (α x) ^ k = x ^ (k * β) := by
      dsimp [α]
      rw [← Real.rpow_mul hx0.le, mul_comm]
    have hd1 : k * 2 ^ (1 - k) * x ^ (-β) < 1 := hdiff1
    have ht2 : (2 : ℝ) ≤ x ^ (k * β) := hxθ2
    linarith [le_abs_self (x ^ k - (x - α x) ^ k), hmvt, hd1, ht2, hαk_eq]
  have hpt : ∀ y ∈ Icc (α x) (x - α x),
      w (x - y) * w y ≤
        (k * 2 ^ (1 - k) * Real.exp (-(1 / 2 : ℝ) * x ^ (k * β))) * w x := fun y hy ↦ by
    have ha1_le : (1 : ℝ) ≤ α x := hα1
    have hy0 : 0 < y := zero_lt_one.trans_le (ha1_le.trans hy.1)
    have hxy0 : 0 < x - y := zero_lt_one.trans_le (ha1_le.trans (by linarith [hy.2]))
    dsimp only [w]
    rw [TauCeti.Probability.weibullPDFReal_of_pos hk0 zero_lt_one hxy0,
      TauCeti.Probability.weibullPDFReal_of_pos hk0 zero_lt_one hy0,
      TauCeti.Probability.weibullPDFReal_of_pos hk0 zero_lt_one hx0]
    simp only [div_one]
    have hrpow_prod : (x - y) ^ (k - 1) * y ^ (k - 1) ≤ 2 ^ (1 - k) * x ^ (k - 1) := by
      have hrpow_anti : ∀ {u v : ℝ}, 0 < u → u ≤ v → v ^ (k - 1) ≤ u ^ (k - 1) :=
        fun {u v} hu huv ↦ by
          rw [show k - 1 = -(1 - k) by ring, Real.rpow_neg (hu.trans_le huv).le,
            Real.rpow_neg hu.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hu (1 - k))
            (Real.rpow_le_rpow hu.le huv (sub_nonneg.mpr hk1.le))
      have hhalf_eq : (x / 2) ^ (k - 1) = 2 ^ (1 - k) * x ^ (k - 1) := by
        rw [div_eq_mul_inv, Real.mul_rpow hx0.le (by norm_num),
          show ((2 : ℝ)⁻¹) ^ (k - 1) = 2 ^ (1 - k) by
            rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
            congr 1; ring,
          mul_comm]
      by_cases hy_half : y ≤ x / 2
      · have h1 : (x - y) ^ (k - 1) ≤ (x / 2) ^ (k - 1) :=
          hrpow_anti (half_pos hx0) (by linarith)
        have h2 : y ^ (k - 1) ≤ 1 := by
          simpa using hrpow_anti zero_lt_one (ha1_le.trans hy.1)
        calc (x - y) ^ (k - 1) * y ^ (k - 1)
            ≤ (x / 2) ^ (k - 1) * 1 :=
              mul_le_mul h1 h2 (Real.rpow_nonneg hy0.le _) (Real.rpow_nonneg (half_pos hx0).le _)
          _ = 2 ^ (1 - k) * x ^ (k - 1) := by rw [mul_one, hhalf_eq]
      · push Not at hy_half
        have h1 : y ^ (k - 1) ≤ (x / 2) ^ (k - 1) :=
          hrpow_anti (half_pos hx0) hy_half.le
        have h2 : (x - y) ^ (k - 1) ≤ 1 := by
          simpa using hrpow_anti zero_lt_one (ha1_le.trans (by linarith [hy.2]))
        calc (x - y) ^ (k - 1) * y ^ (k - 1)
            ≤ 1 * (x / 2) ^ (k - 1) :=
              mul_le_mul h2 h1 (Real.rpow_nonneg hy0.le _) zero_le_one
          _ = 2 ^ (1 - k) * x ^ (k - 1) := by rw [one_mul, hhalf_eq]
    have hexp_prod : Real.exp (-(x - y) ^ k) * Real.exp (-(y ^ k)) ≤
        Real.exp (-(1 / 2 : ℝ) * x ^ (k * β)) * Real.exp (-(x ^ k)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hconc := rpow_add_rpow_ge_endpoints hk0.le hk1.le
        (zero_le_one.trans ha1_le) hy.1 hy.2
      have hαk_eq : (α x) ^ k = x ^ (k * β) := by
        dsimp [α]
        rw [← Real.rpow_mul hx0.le, mul_comm]
      linarith
    calc (k * (x - y) ^ (k - 1) * Real.exp (-(x - y) ^ k)) *
          (k * y ^ (k - 1) * Real.exp (-y ^ k))
        = k ^ 2 * ((x - y) ^ (k - 1) * y ^ (k - 1)) *
            (Real.exp (-(x - y) ^ k) * Real.exp (-y ^ k)) := by ring
      _ ≤ k ^ 2 * (2 ^ (1 - k) * x ^ (k - 1)) *
            (Real.exp (-(1 / 2 : ℝ) * x ^ (k * β)) * Real.exp (-x ^ k)) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hrpow_prod (sq_nonneg k))
            hexp_prod
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            (by positivity)
      _ = (k * 2 ^ (1 - k) * Real.exp (-(1 / 2 : ℝ) * x ^ (k * β))) *
            (k * x ^ (k - 1) * Real.exp (-x ^ k)) := by ring
  rw [div_le_iff₀ hwx_pos]
  let C : ℝ := k * 2 ^ (1 - k) * Real.exp (-(1 / 2 : ℝ) * x ^ (k * β))
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  have ha1_le : (1 : ℝ) ≤ α x := hα1
  calc ∫ y in Icc (α x) (x - α x), w (x - y) * w y
      ≤ ∫ _y in Icc (α x) (x - α x), C * w x :=
        setIntegral_mono_on hint.integrableOn
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt
    _ = volume.real (Icc (α x) (x - α x)) * (C * w x) := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ x * (C * w x) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hC_nn hwx_pos.le)
        rw [Real.volume_real_Icc, max_eq_left (by linarith : 0 ≤ x - α x - α x)]
        linarith [zero_le_one.trans ha1_le]
    _ = (k * 2 ^ (1 - k) * (x * Real.exp (-(1 / 2 : ℝ) * x ^ (k * β)))) * w x := by
        dsimp [C]; ring

/-- **Subexponentiality of Weibull probability densities**: for every heavy-tailed shape
`0 < k < 1` and scale `0 < lam`, `TauCeti.Probability.weibullPDFReal k lam` is subexponential
(`IsSubexpDensity`). -/
theorem isSubexpDensity_weibullPDFReal {k lam : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hlam : 0 < lam) :
    IsSubexpDensity (TauCeti.Probability.weibullPDFReal k lam) := by
  have heq : TauCeti.Probability.weibullPDFReal k lam =
      fun x ↦ lam⁻¹ * TauCeti.Probability.weibullPDFReal k 1 (x / lam) :=
    funext (weibullPDFReal_eq_scale_div hlam)
  rw [heq]
  exact (isSubexpDensity_weibullPDFReal_one hk0 hk1).scale_div hlam

/-- **Subexponentiality of Weibull distributions**: for every heavy-tailed shape `0 < k < 1` and
scale `0 < lam`, `TauCeti.Probability.weibullMeasure k lam` is a subexponential probability measure
(`IsSubexpMeasure`). -/
theorem isSubexpMeasure_weibullMeasure {k lam : ℝ} (hk0 : 0 < k) (hk1 : k < 1) (hlam : 0 < lam) :
    IsSubexpMeasure (TauCeti.Probability.weibullMeasure k lam) := by
  rw [← densityMeasure_weibullPDFReal]
  exact (isSubexpDensity_weibullPDFReal hk0 hk1 hlam).isSubexpMeasure_densityMeasure

/-- **Light-tailed Weibull sharpness (`1 ≤ k`)**: for every shape `1 ≤ k` and scale `0 < lam`,
`TauCeti.Probability.weibullPDFReal k lam` is *not* long-tailed (`∉ ℒ`). -/
theorem not_isLongTailedFn_weibullPDFReal_of_ge_one {k lam : ℝ} (hk : 1 ≤ k) (hlam : 0 < lam) :
    ¬ IsLongTailedFn (TauCeti.Probability.weibullPDFReal k lam) := by
  intro hlt
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hlt1 : IsLongTailedFn (TauCeti.Probability.weibullPDFReal k 1) := by
    have hsc := hlt.scale_div (inv_pos.mpr hlam)
    have heq_fn : (fun x ↦ (lam⁻¹)⁻¹ * TauCeti.Probability.weibullPDFReal k lam (x / lam⁻¹)) =
        TauCeti.Probability.weibullPDFReal k 1 := by
      ext x
      rw [div_inv_eq_mul, weibullPDFReal_eq_scale_div hlam (x * lam),
        inv_inv, mul_div_cancel_right₀ x hlam.ne', ← mul_assoc,
        mul_inv_cancel₀ hlam.ne', one_mul]
    rwa [heq_fn] at hsc
  have hshift := (isLongTailedFn_iff.mp hlt1).2.2 1
  have hpow : Tendsto (fun x : ℝ ↦ (1 - 1 / x) ^ (k - 1)) atTop (𝓝 1) := by
    have hbase : Tendsto (fun x : ℝ ↦ 1 - 1 / x) atTop (𝓝 1) := by
      simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    simpa using hbase.rpow_const (Or.inl one_ne_zero)
  obtain ⟨X, hX⟩ := eventually_atTop.mp <|
    (eventually_ge_atTop (2 : ℝ)).and <|
      (hshift.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))).and
        (hpow.eventually (Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)))
  rcases hX X le_rfl with ⟨hX2, hrat_lt, hpow_gt⟩
  have hX0 : 0 < X := by linarith
  have hX1 : 0 < X - 1 := by linarith
  have hdiff_ge : 1 ≤ X ^ k - (X - 1) ^ k := by
    have hx_split : X ^ k = X ^ (k - 1) * X := by
      rw [← Real.rpow_add_one hX0.ne', sub_add_cancel]
    have hxm1_split : (X - 1) ^ k = (X - 1) ^ (k - 1) * (X - 1) := by
      rw [← Real.rpow_add_one hX1.ne', sub_add_cancel]
    have hmono : (X - 1) ^ (k - 1) ≤ X ^ (k - 1) :=
      Real.rpow_le_rpow hX1.le (by linarith) (sub_nonneg.mpr hk)
    have hge1 : 1 ≤ X ^ (k - 1) := by
      simpa using Real.rpow_le_rpow zero_le_one (by linarith : (1 : ℝ) ≤ X) (sub_nonneg.mpr hk)
    calc (1 : ℝ) ≤ X ^ (k - 1) := hge1
      _ = X ^ (k - 1) * X - X ^ (k - 1) * (X - 1) := by ring
      _ ≤ X ^ (k - 1) * X - (X - 1) ^ (k - 1) * (X - 1) := by
          gcongr
      _ = X ^ k - (X - 1) ^ k := by rw [← hx_split, ← hxm1_split]
  have hexp_ge : 2 ≤ Real.exp (X ^ k - (X - 1) ^ k) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact h2.trans (Real.exp_le_exp.mpr hdiff_ge)
  rw [weibullPDFReal_one_div_eq hk0 hX1 hX0, sub_div, div_self hX0.ne'] at hrat_lt
  nlinarith

/-- For every shape `1 ≤ k` and scale `0 < lam`, `TauCeti.Probability.weibullPDFReal k lam` is
*not* subexponential (`∉ 𝒮`). -/
theorem not_isSubexpDensity_weibullPDFReal_of_ge_one {k lam : ℝ} (hk : 1 ≤ k) (hlam : 0 < lam) :
    ¬ IsSubexpDensity (TauCeti.Probability.weibullPDFReal k lam) := fun hsub ↦
  not_isLongTailedFn_weibullPDFReal_of_ge_one hk hlam (isSubexpDensity_iff.mp hsub).2.1

/-- **Sharp characterization of long-tailed Weibull densities**: for `0 < k` and `0 < lam`,
`TauCeti.Probability.weibullPDFReal k lam ∈ ℒ` if and only if `k < 1`. -/
theorem isLongTailedFn_weibullPDFReal_iff {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    IsLongTailedFn (TauCeti.Probability.weibullPDFReal k lam) ↔ k < 1 :=
  ⟨fun hlt ↦ lt_of_not_ge fun hge ↦ not_isLongTailedFn_weibullPDFReal_of_ge_one hge hlam hlt,
   fun hk1 ↦ isLongTailedFn_weibullPDFReal hk hk1 hlam⟩

/-- **Sharp characterization of subexponential Weibull densities**: for `0 < k` and `0 < lam`,
`TauCeti.Probability.weibullPDFReal k lam ∈ 𝒮` if and only if `k < 1`. -/
theorem isSubexpDensity_weibullPDFReal_iff {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) :
    IsSubexpDensity (TauCeti.Probability.weibullPDFReal k lam) ↔ k < 1 :=
  ⟨fun hsub ↦ lt_of_not_ge fun hge ↦ not_isSubexpDensity_weibullPDFReal_of_ge_one hge hlam hsub,
   fun hk1 ↦ isSubexpDensity_weibullPDFReal hk hk1 hlam⟩

end WeibullSubexponentiality

end PaperLib.ProbabilityTheory
