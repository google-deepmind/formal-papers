module

public import PaperLib.InformationTheory.FDivergence.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Centered Hockey-Stick ($E_\gamma$) Divergence

This module defines the centered Hockey-stick divergence $E_\gamma(\mu \Vert \nu)$ for order
$\gamma \in \mathbb{R}$ on general measurable spaces, establishes its nonnegativity,
self-divergence vanishing, total-variation bridge at $\gamma = 1$, finite-alphabet $\ell^1$ and
positive-excess representations, convexity on $[0, 1]$ and $[1, \infty)$, support-interval
vanishing and linear upper bounds, integral representations for $C^2$ convex $f$-divergences and
power functions, and a Bernoulli non-vacuity witness on `Bool`.

## Main declarations

* `PaperLib.InformationTheory.hockeyStickDivReal`,
  `PaperLib.InformationTheory.hockeyStickDivReal_def`,
  `PaperLib.InformationTheory.hockeyStickDiv`,
  `PaperLib.InformationTheory.hockeyStickDiv_def`,
  `PaperLib.InformationTheory.hockeyStickDivReal_of_neg`,
  `PaperLib.InformationTheory.hockeyStickDivReal_of_nonneg`: centered real-valued and
  extended-nonnegative Hockey-stick divergences $E_\gamma(\mu \Vert \nu)$.
* `PaperLib.InformationTheory.hockeyStickDivReal_nonneg`,
  `PaperLib.InformationTheory.toReal_hockeyStickDiv`,
  `PaperLib.InformationTheory.hockeyStickDivReal_self`,
  `PaperLib.InformationTheory.hockeyStickDiv_self`,
  `PaperLib.InformationTheory.hockeyStickDivReal_one_eq_tvDist_div_two`,
  `PaperLib.InformationTheory.hockeyStickDiv_one_eq_tvDist_div_two`,
  `PaperLib.InformationTheory.hockeyStickDivReal_zero`: nonnegativity, self-divergence vanishing,
  total-variation specialization at $\gamma = 1$, and order-zero vanishing.
* `PaperLib.InformationTheory.hockeyStickDivReal_eq_sum_of_fintype`,
  `PaperLib.InformationTheory.hockeyStickDivReal_pmf`,
  `PaperLib.InformationTheory.hockeyStickDivReal_pmf_eq_sum_sub_of_le_one`,
  `PaperLib.InformationTheory.hockeyStickDivReal_pmf_eq_sum_sub_of_one_le`: finite-alphabet
  $\ell^1$ summation formulas and positive-excess identities on `PMF X`.
* `PaperLib.InformationTheory.convexOn_hockeyStickDivReal_Icc`,
  `PaperLib.InformationTheory.convexOn_hockeyStickDivReal_Ici`,
  `PaperLib.InformationTheory.hockeyStickDivReal_pmf_eq_zero_of_le`,
  `PaperLib.InformationTheory.hockeyStickDivReal_pmf_eq_zero_of_nonneg_le`,
  `PaperLib.InformationTheory.hockeyStickDivReal_pmf_eq_zero_of_ge`,
  `PaperLib.InformationTheory.hockeyStickDivReal_pmf_eq_zero_of_ge_le`,
  `PaperLib.InformationTheory.hockeyStickDivReal_pmf_le_left`,
  `PaperLib.InformationTheory.hockeyStickDivReal_pmf_le_right`: convexity on $[0, 1]$ and
  $[1, \infty)$, likelihood-ratio support-interval vanishing, and linear total-variation upper
  bounds.
* `PaperLib.InformationTheory.fDiv_toReal_eq_intervalIntegral_hockeyStickDiv`,
  `PaperLib.InformationTheory.sum_rpow_sub_one_eq_intervalIntegral`: integral representations for
  $C^2$ convex $f$-divergences and power divergences on finite alphabets.
* `PaperLib.InformationTheory.exists_bool_hockeyStickDivReal_pos`: non-vacuity witness on `Bool`.

## References

* Leonhard Grosse, Sara Saeidian, Tobias J. Oechtering, Mikael Skoglund, *Bounds on the privacy
  amplification of arbitrary channels via the contraction of $f_α$-divergence*, arXiv:2501.11473
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### Definition and basic properties -/

section Basic

variable {X : Type*} [MeasurableSpace X]

/-- Centered real-valued Hockey-stick divergence
`E_γ(μ ‖ ν) = (tvDist μ (ENNReal.ofReal γ • ν) - |1 - γ|) / 2` for `0 ≤ γ`, and `0` for
`γ < 0`. -/
noncomputable def hockeyStickDivReal (γ : ℝ) (μ ν : Measure X) : ℝ :=
  if 0 ≤ γ then (tvDist μ (ENNReal.ofReal γ • ν) - |1 - γ|) / 2 else 0

/-- Definitional unfolding of `hockeyStickDivReal`. -/
theorem hockeyStickDivReal_def (γ : ℝ) (μ ν : Measure X) :
    hockeyStickDivReal γ μ ν =
      if 0 ≤ γ then (tvDist μ (ENNReal.ofReal γ • ν) - |1 - γ|) / 2 else 0 := by rfl

/-- Centered extended-nonnegative Hockey-stick divergence
`ENNReal.ofReal (hockeyStickDivReal γ μ ν)`. -/
noncomputable def hockeyStickDiv (γ : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  ENNReal.ofReal (hockeyStickDivReal γ μ ν)

/-- Definitional unfolding of `hockeyStickDiv`. -/
theorem hockeyStickDiv_def (γ : ℝ) (μ ν : Measure X) :
    hockeyStickDiv γ μ ν = ENNReal.ofReal (hockeyStickDivReal γ μ ν) := by rfl

/-- For negative order `γ < 0`, `hockeyStickDivReal γ μ ν` vanishes. -/
@[simp, grind =]
theorem hockeyStickDivReal_of_neg {γ : ℝ} (hγ : γ < 0) (μ ν : Measure X) :
    hockeyStickDivReal γ μ ν = 0 := by
  rw [hockeyStickDivReal_def, ite_eq_right (not_le.mpr hγ)]

/-- For nonnegative order `0 ≤ γ`, `hockeyStickDivReal γ μ ν` equals
`(tvDist μ (ENNReal.ofReal γ • ν) - |1 - γ|) / 2`. -/
theorem hockeyStickDivReal_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (μ ν : Measure X) :
    hockeyStickDivReal γ μ ν = (tvDist μ (ENNReal.ofReal γ • ν) - |1 - γ|) / 2 := by
  rw [hockeyStickDivReal_def, ite_eq_left hγ]

/-- For negative order `γ < 0`, `hockeyStickDiv γ μ ν` vanishes. -/
@[simp, grind =]
theorem hockeyStickDiv_of_neg {γ : ℝ} (hγ : γ < 0) (μ ν : Measure X) :
    hockeyStickDiv γ μ ν = 0 := by
  rw [hockeyStickDiv_def, hockeyStickDivReal_of_neg hγ, ENNReal.ofReal_zero]

private lemma measureReal_smul_ofReal {γ : ℝ} (hγ : 0 ≤ γ) (ν : Measure X) (s : Set X) :
    (ENNReal.ofReal γ • ν).real s = γ * ν.real s := by
  rw [Measure.real, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ]
  rfl

/-- **Nonnegativity**: for probability measures `μ` and `ν`, `0 ≤ hockeyStickDivReal γ μ ν` for all
`γ : ℝ`. -/
theorem hockeyStickDivReal_nonneg (γ : ℝ) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    0 ≤ hockeyStickDivReal γ μ ν := by
  rcases lt_or_ge γ 0 with hγ | hγ
  · rw [hockeyStickDivReal_of_neg hγ]
  · rw [hockeyStickDivReal_of_nonneg hγ]
    have : IsFiniteMeasure (ENNReal.ofReal γ • ν) := ν.smul_finite ENNReal.ofReal_ne_top
    have htv := abs_measureReal_sub_le_tvDist (μ := μ) (ν := ENNReal.ofReal γ • ν)
      MeasurableSet.univ
    rw [measureReal_smul_ofReal hγ, probReal_univ, probReal_univ, mul_one] at htv
    linarith

/-- Converting `hockeyStickDiv γ μ ν` to `ℝ` recovers `hockeyStickDivReal γ μ ν` for probability
measures `μ` and `ν`. -/
@[simp, grind =]
theorem toReal_hockeyStickDiv (γ : ℝ) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (hockeyStickDiv γ μ ν).toReal = hockeyStickDivReal γ μ ν :=
  ENNReal.toReal_ofReal (hockeyStickDivReal_nonneg γ μ ν)

/-- **Self-divergence vanishing**: for any probability measure `μ` and order `γ : ℝ`,
`hockeyStickDivReal γ μ μ = 0`. -/
@[simp, grind =]
theorem hockeyStickDivReal_self (γ : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] :
    hockeyStickDivReal γ μ μ = 0 := by
  rcases lt_or_ge γ 0 with hγ | hγ
  · exact hockeyStickDivReal_of_neg hγ μ μ
  · rw [hockeyStickDivReal_of_nonneg hγ]
    have : IsFiniteMeasure (ENNReal.ofReal γ • μ) := μ.smul_finite ENNReal.ofReal_ne_top
    rcases le_total γ 1 with hγ1 | hγ1
    · have hle : ENNReal.ofReal γ • μ ≤ μ := by
        rw [Measure.le_iff]
        intro s _
        rw [smul_apply, smul_eq_mul]
        exact mul_le_of_le_one_left (zero_le : 0 ≤ μ s) (ENNReal.ofReal_le_one.mpr hγ1)
      rw [tvDist_of_ge hle, measureReal_smul_ofReal hγ, probReal_univ, mul_one,
        abs_of_nonneg (sub_nonneg.mpr hγ1)]
      ring
    · have hge : μ ≤ ENNReal.ofReal γ • μ := by
        rw [Measure.le_iff]
        intro s _
        rw [smul_apply, smul_eq_mul]
        exact le_mul_of_one_le_left (zero_le : 0 ≤ μ s) (ENNReal.one_le_ofReal.mpr hγ1)
      rw [tvDist_of_le hge, measureReal_smul_ofReal hγ, probReal_univ, mul_one,
        abs_of_nonpos (sub_nonpos.mpr hγ1)]
      ring

/-- **Self-divergence vanishing** for `hockeyStickDiv`. -/
@[simp, grind =]
theorem hockeyStickDiv_self (γ : ℝ) (μ : Measure X) [IsProbabilityMeasure μ] :
    hockeyStickDiv γ μ μ = 0 := by
  rw [hockeyStickDiv_def, hockeyStickDivReal_self, ENNReal.ofReal_zero]

/-- **Total-variation bridge at `γ = 1`**: `hockeyStickDivReal 1 μ ν = tvDist μ ν / 2`. -/
@[simp, grind =]
theorem hockeyStickDivReal_one_eq_tvDist_div_two (μ ν : Measure X) :
    hockeyStickDivReal 1 μ ν = tvDist μ ν / 2 := by
  rw [hockeyStickDivReal_of_nonneg zero_le_one]
  simp

/-- **Total-variation bridge at `γ = 1`**:
`hockeyStickDiv 1 μ ν = ENNReal.ofReal (tvDist μ ν / 2)`. -/
@[simp, grind =]
theorem hockeyStickDiv_one_eq_tvDist_div_two (μ ν : Measure X) :
    hockeyStickDiv 1 μ ν = ENNReal.ofReal (tvDist μ ν / 2) := by
  rw [hockeyStickDiv_def, hockeyStickDivReal_one_eq_tvDist_div_two]

/-- **Order-zero vanishing**: for any probability measure `μ`, `hockeyStickDivReal 0 μ ν = 0`. -/
@[simp, grind =]
theorem hockeyStickDivReal_zero (μ ν : Measure X) [IsProbabilityMeasure μ] :
    hockeyStickDivReal 0 μ ν = 0 := by
  rw [hockeyStickDivReal_of_nonneg le_rfl]
  simp

/-- **Order-zero vanishing** for `hockeyStickDiv`. -/
@[simp, grind =]
theorem hockeyStickDiv_zero (μ ν : Measure X) [IsProbabilityMeasure μ] :
    hockeyStickDiv 0 μ ν = 0 := by
  rw [hockeyStickDiv_def, hockeyStickDivReal_zero, ENNReal.ofReal_zero]

end Basic

/-! ### Finite-alphabet summation and excess formulas -/

section FiniteAlphabet

private lemma pmf_toMeasure_real_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (P : PMF X) (x : X) :
    P.toMeasure.real {x} = (P x).toReal := by
  rw [Measure.real, PMF.toMeasure_apply_singleton P x (measurableSet_singleton x)]

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **Finite-alphabet $\ell^1$ formula**: for finite measures `μ, ν` and `0 ≤ γ`,
`hockeyStickDivReal γ μ ν` equals half the $\ell^1$ distance between `μ` and `γ • ν` minus
`(1 / 2) * |1 - γ|`. -/
theorem hockeyStickDivReal_eq_sum_of_fintype (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {γ : ℝ} (hγ : 0 ≤ γ) :
    hockeyStickDivReal γ μ ν =
      (1 / 2 : ℝ) * (∑ x : X, |μ.real {x} - γ * ν.real {x}|) - (1 / 2 : ℝ) * |1 - γ| := by
  have : IsFiniteMeasure (ENNReal.ofReal γ • ν) := ν.smul_finite ENNReal.ofReal_ne_top
  rw [hockeyStickDivReal_of_nonneg hγ, tvDist_eq_tsum_abs_singleton, tsum_fintype]
  simp_rw [measureReal_smul_ofReal hγ]
  ring

/-- **Finite-alphabet $\ell^1$ formula for `PMF`**: for `P Q : PMF X` and `0 ≤ γ`,
`hockeyStickDivReal γ P.toMeasure Q.toMeasure` equals
`(1 / 2) * (∑ x, |(P x).toReal - γ * (Q x).toReal|) - (1 / 2) * |1 - γ|`. -/
theorem hockeyStickDivReal_pmf (P Q : PMF X) {γ : ℝ} (hγ : 0 ≤ γ) :
    hockeyStickDivReal γ P.toMeasure Q.toMeasure =
      (1 / 2 : ℝ) * (∑ x : X, |(P x).toReal - γ * (Q x).toReal|) - (1 / 2 : ℝ) * |1 - γ| := by
  rw [hockeyStickDivReal_eq_sum_of_fintype P.toMeasure Q.toMeasure hγ]
  simp_rw [pmf_toMeasure_real_singleton]

/-- **Positive-excess identity for `0 ≤ γ ≤ 1`**:
`hockeyStickDivReal γ P.toMeasure Q.toMeasure = ∑ x, max (γ * (Q x).toReal - (P x).toReal) 0`. -/
theorem hockeyStickDivReal_pmf_eq_sum_sub_of_le_one (P Q : PMF X)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    hockeyStickDivReal γ P.toMeasure Q.toMeasure =
      ∑ x : X, max (γ * (Q x).toReal - (P x).toReal) 0 := by
  rw [hockeyStickDivReal_pmf P Q hγ0, abs_of_nonneg (sub_nonneg.mpr hγ1)]
  have hpt : ∀ x : X, |(P x).toReal - γ * (Q x).toReal| =
      2 * max (γ * (Q x).toReal - (P x).toReal) 0 + ((P x).toReal - γ * (Q x).toReal) := by
    intro x
    rcases le_total ((P x).toReal) (γ * (Q x).toReal) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    P.sum_toReal_eq_one, Q.sum_toReal_eq_one]
  ring

/-- **Positive-excess identity for `1 ≤ γ`**:
`hockeyStickDivReal γ P.toMeasure Q.toMeasure = ∑ x, max ((P x).toReal - γ * (Q x).toReal) 0`. -/
theorem hockeyStickDivReal_pmf_eq_sum_sub_of_one_le (P Q : PMF X) {γ : ℝ} (hγ1 : 1 ≤ γ) :
    hockeyStickDivReal γ P.toMeasure Q.toMeasure =
      ∑ x : X, max ((P x).toReal - γ * (Q x).toReal) 0 := by
  rw [hockeyStickDivReal_pmf P Q (zero_le_one.trans hγ1), abs_of_nonpos (sub_nonpos.mpr hγ1)]
  have hpt : ∀ x : X, |(P x).toReal - γ * (Q x).toReal| =
      2 * max ((P x).toReal - γ * (Q x).toReal) 0 - ((P x).toReal - γ * (Q x).toReal) := by
    intro x
    rcases le_total ((P x).toReal) (γ * (Q x).toReal) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum,
    P.sum_toReal_eq_one, Q.sum_toReal_eq_one]
  ring

end FiniteAlphabet

/-! ### Convexity and support-interval bounds -/

section ConvexityAndBounds

private lemma sum_abs_measureReal_sub_le_tvDist {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (P : Finpartition (⟨.univ, .univ⟩ : Subtype (MeasurableSet (α := X)))) :
    ∑ p ∈ P.parts, |μ.real p - ν.real p| ≤ tvDist μ ν := by
  have hle : ∑ p ∈ P.parts, ‖μ.real p - ν.real p‖ₑ ≤ etvDist μ ν := by
    rw [etvDist_eq_iSup_finPartition_eNorm]
    exact le_iSup (fun Q : Finpartition (⟨.univ, .univ⟩ : Subtype (MeasurableSet (α := X))) ↦
      ∑ p ∈ Q.parts, ‖μ.real p - ν.real p‖ₑ) P
  have hreal := ENNReal.toReal_mono (etvDist_ne_top μ ν) hle
  rw [ENNReal.toReal_sum (fun _ _ ↦ eNorm_ne_top)] at hreal
  rw [tvDist]
  simpa only [toReal_eNorm, Real.norm_eq_abs] using hreal

private lemma convexOn_tvDist_smul_Ici {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun γ ↦ tvDist μ (ENNReal.ofReal γ • ν)) := by
  refine ⟨convex_Ici 0, fun γ₁ hγ₁ γ₂ hγ₂ u v hu hv huv ↦ ?_⟩
  set γ : ℝ := u * γ₁ + v * γ₂
  have hγ : 0 ≤ γ := add_nonneg (mul_nonneg hu hγ₁) (mul_nonneg hv hγ₂)
  have : IsFiniteMeasure (ENNReal.ofReal γ • ν) := ν.smul_finite ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal γ₁ • ν) := ν.smul_finite ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (ENNReal.ofReal γ₂ • ν) := ν.smul_finite ENNReal.ofReal_ne_top
  dsimp only
  rw [tvDist_eq_iSup_finPartition_abs]
  refine ciSup_le fun P ↦ ?_
  have hterm : ∀ p ∈ P.parts, |μ.real p - (ENNReal.ofReal γ • ν).real p| ≤
      u * |μ.real p - (ENNReal.ofReal γ₁ • ν).real p| +
        v * |μ.real p - (ENNReal.ofReal γ₂ • ν).real p| := by
    intro p _
    rw [measureReal_smul_ofReal hγ, measureReal_smul_ofReal hγ₁, measureReal_smul_ofReal hγ₂]
    have hsplit : μ.real p - γ * ν.real p =
        u * (μ.real p - γ₁ * ν.real p) + v * (μ.real p - γ₂ * ν.real p) := by
      calc μ.real p - γ * ν.real p
          = (u + v) * μ.real p - (u * γ₁ + v * γ₂) * ν.real p := by rw [huv, one_mul]
        _ = u * (μ.real p - γ₁ * ν.real p) + v * (μ.real p - γ₂ * ν.real p) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
  calc ∑ p ∈ P.parts, |μ.real p - (ENNReal.ofReal γ • ν).real p|
      ≤ ∑ p ∈ P.parts, (u * |μ.real p - (ENNReal.ofReal γ₁ • ν).real p| +
          v * |μ.real p - (ENNReal.ofReal γ₂ • ν).real p|) := Finset.sum_le_sum hterm
    _ = u * (∑ p ∈ P.parts, |μ.real p - (ENNReal.ofReal γ₁ • ν).real p|) +
          v * (∑ p ∈ P.parts, |μ.real p - (ENNReal.ofReal γ₂ • ν).real p|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ u * tvDist μ (ENNReal.ofReal γ₁ • ν) + v * tvDist μ (ENNReal.ofReal γ₂ • ν) :=
        add_le_add (mul_le_mul_of_nonneg_left (sum_abs_measureReal_sub_le_tvDist _ _ P) hu)
          (mul_le_mul_of_nonneg_left (sum_abs_measureReal_sub_le_tvDist _ _ P) hv)

/-- **Convexity on `[0, 1]`**: for probability measures `μ` and `ν`,
`γ ↦ hockeyStickDivReal γ μ ν` is convex on `Set.Icc 0 1`. -/
theorem convexOn_hockeyStickDivReal_Icc {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun γ ↦ hockeyStickDivReal γ μ ν) := by
  refine ⟨convex_Icc 0 1, fun γ₁ hγ₁ γ₂ hγ₂ u v hu hv huv ↦ ?_⟩
  set γ : ℝ := u * γ₁ + v * γ₂
  have hγ : γ ∈ Set.Icc (0 : ℝ) 1 := convex_Icc (0 : ℝ) 1 hγ₁ hγ₂ hu hv huv
  have htv := (convexOn_tvDist_smul_Ici μ ν).2 hγ₁.1 hγ₂.1 hu hv huv
  simp only [smul_eq_mul] at htv ⊢
  rw [hockeyStickDivReal_of_nonneg hγ.1, hockeyStickDivReal_of_nonneg hγ₁.1,
    hockeyStickDivReal_of_nonneg hγ₂.1, abs_of_nonneg (sub_nonneg.mpr hγ.2),
    abs_of_nonneg (sub_nonneg.mpr hγ₁.2), abs_of_nonneg (sub_nonneg.mpr hγ₂.2)]
  have : 1 - γ = u * (1 - γ₁) + v * (1 - γ₂) := by
    calc 1 - γ = (u + v) * 1 - (u * γ₁ + v * γ₂) := by rw [huv, one_mul]
      _ = u * (1 - γ₁) + v * (1 - γ₂) := by ring
  linarith

/-- **Convexity on `[1, ∞)`**: for probability measures `μ` and `ν`,
`γ ↦ hockeyStickDivReal γ μ ν` is convex on `Set.Ici 1`. -/
theorem convexOn_hockeyStickDivReal_Ici {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ConvexOn ℝ (Set.Ici (1 : ℝ)) (fun γ ↦ hockeyStickDivReal γ μ ν) := by
  refine ⟨convex_Ici 1, fun γ₁ hγ₁ γ₂ hγ₂ u v hu hv huv ↦ ?_⟩
  set γ : ℝ := u * γ₁ + v * γ₂
  have hγ : γ ∈ Set.Ici (1 : ℝ) := convex_Ici (1 : ℝ) hγ₁ hγ₂ hu hv huv
  have htv := (convexOn_tvDist_smul_Ici μ ν).2 (zero_le_one.trans hγ₁) (zero_le_one.trans hγ₂)
    hu hv huv
  simp only [smul_eq_mul] at htv ⊢
  rw [hockeyStickDivReal_of_nonneg (zero_le_one.trans hγ),
    hockeyStickDivReal_of_nonneg (zero_le_one.trans hγ₁),
    hockeyStickDivReal_of_nonneg (zero_le_one.trans hγ₂),
    abs_of_nonpos (sub_nonpos.mpr hγ), abs_of_nonpos (sub_nonpos.mpr hγ₁),
    abs_of_nonpos (sub_nonpos.mpr hγ₂)]
  have : γ - 1 = u * (γ₁ - 1) + v * (γ₂ - 1) := by
    calc γ - 1 = (u * γ₁ + v * γ₂) - (u + v) * 1 := by rw [huv, one_mul]
      _ = u * (γ₁ - 1) + v * (γ₂ - 1) := by ring
  linarith

variable {X : Type*} [MeasurableSpace X]

/-- **Lower support-interval vanishing**: if `0 ≤ v ≤ 1` and `v * (Q x).toReal ≤ (P x).toReal` for
all `x`, then `hockeyStickDivReal v P.toMeasure Q.toMeasure = 0`. -/
theorem hockeyStickDivReal_pmf_eq_zero_of_le (P Q : PMF X) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hv : ∀ x, v * (Q x).toReal ≤ (P x).toReal) :
    hockeyStickDivReal v P.toMeasure Q.toMeasure = 0 := by
  have hle : ENNReal.ofReal v • Q.toMeasure ≤ P.toMeasure := by
    rw [Measure.le_iff]
    intro s hs
    rw [smul_apply, smul_eq_mul, PMF.toMeasure_apply (p := Q) hs, PMF.toMeasure_apply (p := P) hs,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x ↦ ?_
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        ← ENNReal.ofReal_toReal (Q.apply_ne_top x),
        ← ENNReal.ofReal_toReal (P.apply_ne_top x), ← ENNReal.ofReal_mul hv0]
      exact ENNReal.ofReal_le_ofReal (hv x)
    · simp [hx]
  have : IsFiniteMeasure (ENNReal.ofReal v • Q.toMeasure) :=
    Q.toMeasure.smul_finite ENNReal.ofReal_ne_top
  rw [hockeyStickDivReal_of_nonneg hv0, tvDist_of_ge hle, measureReal_smul_ofReal hv0,
    probReal_univ, probReal_univ, mul_one, abs_of_nonneg (sub_nonneg.mpr hv1)]
  ring

/-- **Sub-threshold vanishing**: if `v ≤ 1`, `v * (Q x).toReal ≤ (P x).toReal` for all `x`, and
`0 ≤ γ ≤ v`, then `hockeyStickDivReal γ P.toMeasure Q.toMeasure = 0`. -/
theorem hockeyStickDivReal_pmf_eq_zero_of_nonneg_le (P Q : PMF X) {v γ : ℝ} (hv1 : v ≤ 1)
    (hv : ∀ x, v * (Q x).toReal ≤ (P x).toReal) (hγ0 : 0 ≤ γ) (hγv : γ ≤ v) :
    hockeyStickDivReal γ P.toMeasure Q.toMeasure = 0 :=
  hockeyStickDivReal_pmf_eq_zero_of_le P Q hγ0 (hγv.trans hv1) fun x ↦
    (mul_le_mul_of_nonneg_right hγv ENNReal.toReal_nonneg).trans (hv x)

/-- **Upper support-interval vanishing**: if `1 ≤ u` and `(P x).toReal ≤ u * (Q x).toReal` for all
`x`, then `hockeyStickDivReal u P.toMeasure Q.toMeasure = 0`. -/
theorem hockeyStickDivReal_pmf_eq_zero_of_ge (P Q : PMF X) {u : ℝ} (hu1 : 1 ≤ u)
    (hu : ∀ x, (P x).toReal ≤ u * (Q x).toReal) :
    hockeyStickDivReal u P.toMeasure Q.toMeasure = 0 := by
  have hu0 : 0 ≤ u := zero_le_one.trans hu1
  have hge : P.toMeasure ≤ ENNReal.ofReal u • Q.toMeasure := by
    rw [Measure.le_iff]
    intro s hs
    rw [smul_apply, smul_eq_mul, PMF.toMeasure_apply (p := Q) hs, PMF.toMeasure_apply (p := P) hs,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun x ↦ ?_
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
        ← ENNReal.ofReal_toReal (Q.apply_ne_top x),
        ← ENNReal.ofReal_toReal (P.apply_ne_top x), ← ENNReal.ofReal_mul hu0]
      exact ENNReal.ofReal_le_ofReal (hu x)
    · simp [hx]
  have : IsFiniteMeasure (ENNReal.ofReal u • Q.toMeasure) :=
    Q.toMeasure.smul_finite ENNReal.ofReal_ne_top
  rw [hockeyStickDivReal_of_nonneg hu0, tvDist_of_le hge, measureReal_smul_ofReal hu0,
    probReal_univ, probReal_univ, mul_one, abs_of_nonpos (sub_nonpos.mpr hu1)]
  ring

/-- **Super-threshold vanishing**: if `1 ≤ u`, `(P x).toReal ≤ u * (Q x).toReal` for all `x`, and
`u ≤ γ`, then `hockeyStickDivReal γ P.toMeasure Q.toMeasure = 0`. -/
theorem hockeyStickDivReal_pmf_eq_zero_of_ge_le (P Q : PMF X) {u γ : ℝ} (hu1 : 1 ≤ u)
    (hu : ∀ x, (P x).toReal ≤ u * (Q x).toReal) (huγ : u ≤ γ) :
    hockeyStickDivReal γ P.toMeasure Q.toMeasure = 0 :=
  hockeyStickDivReal_pmf_eq_zero_of_ge P Q (hu1.trans huγ) fun x ↦
    (hu x).trans (mul_le_mul_of_nonneg_right huγ ENNReal.toReal_nonneg)

/-- **Left linear total-variation upper bound**: if `0 ≤ v < 1` and
`v * (Q x).toReal ≤ (P x).toReal` for all `x`, then for `γ ∈ Set.Icc v 1`,
`E_γ(P ‖ Q) ≤ ((γ - v) / (1 - v)) * (tvDist P.toMeasure Q.toMeasure / 2)`. -/
theorem hockeyStickDivReal_pmf_le_left (P Q : PMF X) {v γ : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1)
    (hv : ∀ x, v * (Q x).toReal ≤ (P x).toReal) (hγ : γ ∈ Set.Icc v 1) :
    hockeyStickDivReal γ P.toMeasure Q.toMeasure ≤
      ((γ - v) / (1 - v)) * (tvDist P.toMeasure Q.toMeasure / 2) := by
  have h1v : 0 < 1 - v := sub_pos.mpr hv1
  set a : ℝ := (1 - γ) / (1 - v)
  set b : ℝ := (γ - v) / (1 - v)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hγ.2) h1v.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hγ.1) h1v.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, show 1 - γ + (γ - v) = 1 - v by ring, div_self h1v.ne']
  have hcomb : a • v + b • (1 : ℝ) = γ := by
    change a * v + b * 1 = γ
    dsimp [a, b]
    field_simp [h1v.ne']
    ring
  have hcvx := (convexOn_hockeyStickDivReal_Icc P.toMeasure Q.toMeasure).2
    ⟨hv0, hv1.le⟩ ⟨zero_le_one, le_rfl⟩ ha hb hab
  dsimp only at hcvx
  rw [hcomb, hockeyStickDivReal_pmf_eq_zero_of_le P Q hv0 hv1.le hv,
    hockeyStickDivReal_one_eq_tvDist_div_two] at hcvx
  simpa [b] using hcvx

/-- **Right linear total-variation upper bound**: if `1 < u` and
`(P x).toReal ≤ u * (Q x).toReal` for all `x`, then for `γ ∈ Set.Icc 1 u`,
`E_γ(P ‖ Q) ≤ ((u - γ) / (u - 1)) * (tvDist P.toMeasure Q.toMeasure / 2)`. -/
theorem hockeyStickDivReal_pmf_le_right (P Q : PMF X) {u γ : ℝ} (hu1 : 1 < u)
    (hu : ∀ x, (P x).toReal ≤ u * (Q x).toReal) (hγ : γ ∈ Set.Icc 1 u) :
    hockeyStickDivReal γ P.toMeasure Q.toMeasure ≤
      ((u - γ) / (u - 1)) * (tvDist P.toMeasure Q.toMeasure / 2) := by
  have hu1_pos : 0 < u - 1 := sub_pos.mpr hu1
  set a : ℝ := (u - γ) / (u - 1)
  set b : ℝ := (γ - 1) / (u - 1)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hγ.2) hu1_pos.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hγ.1) hu1_pos.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    rw [← add_div, show u - γ + (γ - 1) = u - 1 by ring, div_self hu1_pos.ne']
  have hcomb : a • (1 : ℝ) + b • u = γ := by
    change a * 1 + b * u = γ
    dsimp [a, b]
    field_simp [hu1_pos.ne']
    ring
  have hcvx := (convexOn_hockeyStickDivReal_Ici P.toMeasure Q.toMeasure).2
    le_rfl hu1.le ha hb hab
  dsimp only at hcvx
  rw [hcomb, hockeyStickDivReal_pmf_eq_zero_of_ge P Q hu1.le hu,
    hockeyStickDivReal_one_eq_tvDist_div_two] at hcvx
  simpa [a] using hcvx

end ConvexityAndBounds

/-! ### Integral representations for $C^2$ convex $f$-divergences and power functions -/

section IntegralRepresentations

private lemma convexOn_sub_deriv_one_mul {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f)
    (hf1 : f 1 = 0) (hdiff1 : DifferentiableAt ℝ f 1) {t : ℝ} (ht : 0 < t) :
    deriv f 1 * (t - 1) ≤ f t := by
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have hsl := hf_cvx.slope_le_deriv ht (zero_lt_one : (0 : ℝ) < 1) hlt hdiff1
    rw [slope_def_field, hf1, zero_sub] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
    linarith
  · simp [hf1]
  · have hsl := hf_cvx.deriv_le_slope (zero_lt_one : (0 : ℝ) < 1) ht hgt hdiff1
    rw [slope_def_field, hf1, sub_zero] at hsl
    have hmul := mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le
    rwa [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul

private lemma tendsto_mul_deriv_nhdsGT_zero {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f)
    (hf_diff : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f x) (hf_cont0 : ContinuousAt f 0) :
    Tendsto (fun ε : ℝ ↦ ε * deriv f ε) (𝓝[>] 0) (𝓝 0) := by
  have h_upper : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ε * deriv f ε ≤ f (2 * ε) - f ε := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hsl := hf_cvx.deriv_le_slope hε0 (by positivity : (0 : ℝ) < 2 * ε)
      (by linarith) (hf_diff ε hε0)
    rw [slope_def_field, show 2 * ε - ε = ε by ring] at hsl
    have hmul := mul_le_mul_of_nonneg_left hsl hε0.le
    rwa [mul_div_cancel₀ _ hε0.ne'] at hmul
  have h_lower : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, 2 * (f ε - f (ε / 2)) ≤ ε * deriv f ε := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hsl := hf_cvx.slope_le_deriv (by positivity : (0 : ℝ) < ε / 2) hε0
      (by linarith) (hf_diff ε hε0)
    rw [slope_def_field, show ε - ε / 2 = ε / 2 by ring] at hsl
    have hmul := mul_le_mul_of_nonneg_left hsl (by positivity : 0 ≤ ε / 2)
    rw [mul_div_cancel₀ _ (by positivity : ε / 2 ≠ 0)] at hmul
    linarith
  have hlim2 : Tendsto (fun ε : ℝ ↦ f (2 * ε) - f ε) (𝓝[>] 0) (𝓝 0) := by
    have ht2 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2 : ℝ)).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have ht1 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf_cont0.tendsto.mono_left nhdsWithin_le_nhds
    simpa using (hf_cont0.tendsto.comp ht2).sub ht1
  have hlim_half : Tendsto (fun ε : ℝ ↦ 2 * (f ε - f (ε / 2))) (𝓝[>] 0) (𝓝 0) := by
    have ht_half : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.div_const (2 : ℝ)).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have ht1 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf_cont0.tendsto.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.mul (ht1.sub (hf_cont0.tendsto.comp ht_half))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_half hlim2
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) h_lower)
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) h_upper)

private lemma fDivShifted_deriv_one_eq_ofReal {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f) (hf1 : f 1 = 0)
    (hf_diff : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f x)
    (hf_cont0 : ContinuousAt f 0) {t : ℝ} (ht : 0 ≤ t) :
    fDivShifted f (deriv f 1) t = ENNReal.ofReal (f t - deriv f 1 * (t - 1)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · set a : ℝ := deriv f 1
    set g : ℝ → ℝ := fun u ↦ f u - a * (u - 1)
    have ha : ∀ u > 0, a * (u - 1) ≤ f u :=
      fun u hu ↦ convexOn_sub_deriv_one_mul hf_cvx hf1 (hf_diff 1 zero_lt_one) hu
    have hg_cont0 : ContinuousAt g 0 :=
      hf_cont0.sub (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
    have hg0_nn : 0 ≤ g 0 := by
      have htend : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := hg_cont0.tendsto.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto htend
        (Eventually.mono self_mem_nhdsWithin fun u hu ↦ sub_nonneg.mpr (ha u hu))
    apply le_antisymm
    · rw [fDivShifted_of_nonpos f a le_rfl]
      refine iSup_le fun s ↦ ENNReal.ofReal_le_ofReal ?_
      have hs0 : 0 < s.val := s.property.1
      have hs1 : s.val < 1 := s.property.2
      have hs_le : g s.val ≤ (1 - s.val) * g 0 := by
        have htend_lhs : Tendsto (fun _ : ℝ ↦ g s.val) (𝓝[>] 0) (𝓝 (g s.val)) := tendsto_const_nhds
        have htend_rhs : Tendsto (fun ε : ℝ ↦ ((1 - s.val) / (1 - ε)) * g ε)
            (𝓝[>] 0) (𝓝 ((1 - s.val) * g 0)) := by
          have hrat : Tendsto (fun ε : ℝ ↦ (1 - s.val) / (1 - ε)) (𝓝[>] 0) (𝓝 (1 - s.val)) := by
            have hcont : ContinuousAt (fun ε : ℝ ↦ (1 - s.val) / (1 - ε)) 0 :=
              continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
            simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
          exact hrat.mul (hg_cont0.tendsto.mono_left nhdsWithin_le_nhds)
        refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
        filter_upwards [Ioo_mem_nhdsGT hs0] with ε hε
        have hε1 : 0 < 1 - ε := sub_pos.mpr (hε.2.trans hs1)
        set u : ℝ := (1 - s.val) / (1 - ε)
        set v : ℝ := (s.val - ε) / (1 - ε)
        have huv : u + v = 1 := by
          dsimp [u, v]
          rw [← add_div, show 1 - s.val + (s.val - ε) = 1 - ε by ring, div_self hε1.ne']
        have hcomb : u * ε + v * 1 = s.val := by
          dsimp [u, v]
          field_simp [hε1.ne']
          ring
        have hcvx_s := hf_cvx.2 hε.1 (zero_lt_one : (0 : ℝ) < 1)
          (div_nonneg (sub_nonneg.mpr hs1.le) hε1.le)
          (div_nonneg (sub_nonneg.mpr hε.2.le) hε1.le) huv
        simp only [smul_eq_mul] at hcvx_s
        rw [hcomb, hf1] at hcvx_s
        have hlin : a * (s.val - 1) = u * (a * (ε - 1)) := by
          dsimp [u]
          field_simp [hε1.ne']
          ring
        dsimp [g]
        linarith
      exact hs_le.trans (mul_le_of_le_one_left hg0_nn (by linarith))
    · have htend : Tendsto (fun s : ℝ ↦ ENNReal.ofReal (g s)) (𝓝[>] 0)
          (𝓝 (ENNReal.ofReal (g 0))) :=
        (ENNReal.continuous_ofReal.tendsto (g 0)).comp
          (hg_cont0.tendsto.mono_left nhdsWithin_le_nhds)
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      rw [fDivShifted_of_nonpos f a le_rfl]
      exact le_iSup (fun u : Set.Ioo (0 : ℝ) 1 ↦ ENNReal.ofReal (g u)) ⟨s, hs⟩
  · exact fDivShifted_of_pos f (deriv f 1) ht_pos

private lemma pmf_eq_zero_of_not_pos {X : Type*} (P Q : PMF X)
    (hPQ : ∀ x, Q x = 0 → P x = 0) {x : X} (hx : ¬ (0 : ℝ) < (Q x).toReal) :
    Q x = 0 ∧ P x = 0 := by
  have hQx0 : (Q x).toReal = 0 := le_antisymm (not_lt.mp hx) ENNReal.toReal_nonneg
  have hQ0 : Q x = 0 :=
    ((ENNReal.toReal_eq_zero_iff (Q x)).mp hQx0).resolve_right (Q.apply_ne_top x)
  exact ⟨hQ0, hPQ x hQ0⟩

private lemma fDiv_toReal_eq_sum_filter {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f)
    (hf1 : f 1 = 0) (hf_diff : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f x)
    (hf_cont0 : ContinuousAt f 0) (P Q : PMF X) (hPQ : ∀ x, Q x = 0 → P x = 0) :
    (fDiv f P.toMeasure Q.toMeasure).toReal =
      ∑ x ∈ Finset.univ.filter (fun x : X ↦ (0 : ℝ) < (Q x).toReal),
        (Q x).toReal * (f ((P x).toReal / (Q x).toReal) -
          deriv f 1 * ((P x).toReal / (Q x).toReal - 1)) := by
  have hPQ_ac : P.toMeasure ≪ Q.toMeasure := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_
    rw [PMF.toMeasure_apply (p := Q) hs, tsum_eq_zero_iff] at hQs
    rw [PMF.toMeasure_apply (p := P) hs, tsum_eq_zero_iff]
    intro x
    by_cases hx : x ∈ s
    · have hQx : Q x = 0 := by simpa [hx] using hQs x
      simp [hx, hPQ x hQx]
    · simp [hx]
  have ha : ∀ t > 0, deriv f 1 * (t - 1) ≤ f t :=
    fun t ht ↦ convexOn_sub_deriv_one_mul hf_cvx hf1 (hf_diff 1 zero_lt_one) ht
  rw [fDiv_eq_lintegral_of_subgrad hf_cvx hf1 ha hPQ_ac, lintegral_fintype]
  set S : Finset X := Finset.univ.filter (fun x : X ↦ (0 : ℝ) < (Q x).toReal)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ (0 : ℝ) < (Q x).toReal)]
  have hzero : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ (0 : ℝ) < (Q x).toReal),
      fDivShifted f (deriv f 1) ((P.toMeasure.rnDeriv Q.toMeasure x).toReal) *
        Q.toMeasure {x} = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hQx0 := (pmf_eq_zero_of_not_pos P Q hPQ (Finset.mem_filter.mp hx).2).1
    rw [PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x), hQx0, mul_zero]
  rw [hzero, add_zero]
  have hterm : ∀ x ∈ S,
      fDivShifted f (deriv f 1) ((P.toMeasure.rnDeriv Q.toMeasure x).toReal) * Q.toMeasure {x} =
        ENNReal.ofReal ((Q x).toReal * (f ((P x).toReal / (Q x).toReal) -
          deriv f 1 * ((P x).toReal / (Q x).toReal - 1))) := by
    intro x hx
    have hQx_pos : 0 < (Q x).toReal := (Finset.mem_filter.mp hx).2
    have hQx_ne : Q.toMeasure {x} ≠ 0 := by
      rw [PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x)]
      exact fun h ↦ by simp [h] at hQx_pos
    have hrn : (P.toMeasure.rnDeriv Q.toMeasure x).toReal = (P x).toReal / (Q x).toReal := by
      rw [Measure.rnDeriv_eq_measure_singleton_div hQx_ne (measure_ne_top Q.toMeasure {x}),
        ENNReal.toReal_div, PMF.toMeasure_apply_singleton P x (measurableSet_singleton x),
        PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x)]
    rw [hrn, fDivShifted_deriv_one_eq_ofReal hf_cvx hf1 hf_diff hf_cont0 (by positivity),
      PMF.toMeasure_apply_singleton Q x (measurableSet_singleton x),
      ← ENNReal.ofReal_toReal (Q.apply_ne_top x), mul_comm,
      ← ENNReal.ofReal_mul hQx_pos.le, ENNReal.toReal_ofReal hQx_pos.le]
  rw [Finset.sum_congr rfl hterm]
  have hnn : ∀ x ∈ S, 0 ≤ (Q x).toReal * (f ((P x).toReal / (Q x).toReal) -
      deriv f 1 * ((P x).toReal / (Q x).toReal - 1)) := by
    intro x hx
    have hQx_pos : 0 < (Q x).toReal := (Finset.mem_filter.mp hx).2
    refine mul_nonneg hQx_pos.le ?_
    rcases eq_or_lt_of_le (div_nonneg ENNReal.toReal_nonneg hQx_pos.le) with hr0 | hr_pos
    · rw [← hr0]
      have htend : Tendsto (fun u : ℝ ↦ f u - deriv f 1 * (u - 1)) (𝓝[>] 0)
          (𝓝 (f 0 - deriv f 1 * (0 - 1))) :=
        (hf_cont0.sub (continuousAt_const.mul
          (continuousAt_id.sub continuousAt_const))).tendsto.mono_left nhdsWithin_le_nhds
      exact ge_of_tendsto htend (Eventually.mono self_mem_nhdsWithin fun u hu ↦
        sub_nonneg.mpr (ha u hu))
    · exact sub_nonneg.mpr (ha _ hr_pos)
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]

private noncomputable def hsKernel (t γ : ℝ) : ℝ :=
  if γ ≤ 1 then max (γ - t) 0 else max (t - γ) 0

private lemma hsKernel_nonneg (t γ : ℝ) : 0 ≤ hsKernel t γ := by
  unfold hsKernel
  split_ifs <;> exact le_max_right _ _

private lemma measurable_hsKernel (t : ℝ) : Measurable (hsKernel t) := by
  unfold hsKernel
  exact Measurable.ite measurableSet_Iic ((measurable_id.sub measurable_const).max measurable_const)
    ((measurable_const.sub measurable_id).max measurable_const)

private lemma hockeyStickDivReal_pmf_eq_sum_hsKernel {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P Q : PMF X) (hPQ : ∀ x, Q x = 0 → P x = 0)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    hockeyStickDivReal γ P.toMeasure Q.toMeasure =
      ∑ x ∈ Finset.univ.filter (fun x : X ↦ (0 : ℝ) < (Q x).toReal),
        (Q x).toReal * hsKernel ((P x).toReal / (Q x).toReal) γ := by
  rcases le_or_gt γ 1 with hγ1 | hγ1
  · rw [hockeyStickDivReal_pmf_eq_sum_sub_of_le_one P Q hγ hγ1,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ (0 : ℝ) < (Q x).toReal)]
    have hzero : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ (0 : ℝ) < (Q x).toReal),
        max (γ * (Q x).toReal - (P x).toReal) 0 = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨hQ0, hP0⟩ := pmf_eq_zero_of_not_pos P Q hPQ (Finset.mem_filter.mp hx).2
      simp [hQ0, hP0]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hQx : 0 < (Q x).toReal := (Finset.mem_filter.mp hx).2
    unfold hsKernel
    rw [ite_eq_left hγ1,
      show γ * (Q x).toReal - (P x).toReal = (Q x).toReal * (γ - (P x).toReal / (Q x).toReal) by
        field_simp [hQx.ne']]
    conv_lhs => rw [show (0 : ℝ) = (Q x).toReal * 0 by simp]
    rw [← mul_max_of_nonneg _ _ hQx.le]
  · rw [hockeyStickDivReal_pmf_eq_sum_sub_of_one_le P Q hγ1.le,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X ↦ (0 : ℝ) < (Q x).toReal)]
    have hzero : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ (0 : ℝ) < (Q x).toReal),
        max ((P x).toReal - γ * (Q x).toReal) 0 = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨hQ0, hP0⟩ := pmf_eq_zero_of_not_pos P Q hPQ (Finset.mem_filter.mp hx).2
      simp [hQ0, hP0]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hQx : 0 < (Q x).toReal := (Finset.mem_filter.mp hx).2
    unfold hsKernel
    rw [ite_eq_right (not_le.mpr hγ1),
      show (P x).toReal - γ * (Q x).toReal = (Q x).toReal * ((P x).toReal / (Q x).toReal - γ) by
        field_simp [hQx.ne']]
    conv_lhs => rw [show (0 : ℝ) = (Q x).toReal * 0 by simp]
    rw [← mul_max_of_nonneg _ _ hQx.le]

private lemma second_deriv_nonneg_of_convexOn {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f)
    (hf_diff1 : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f x)
    (hf_diff2 : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (deriv f) x)
    {γ : ℝ} (hγ : 0 < γ) :
    0 ≤ deriv (deriv f) γ := by
  have hmono : MonotoneOn (deriv f) (Set.Ioi 0) := hf_cvx.monotoneOn_deriv hf_diff1
  have htend : Tendsto (fun h : ℝ ↦ (deriv f (γ + h) - deriv f γ) / h) (𝓝[>] 0)
      (𝓝 (deriv (deriv f) γ)) := by
    simpa [slope_def_field, div_eq_inv_mul] using
      (hf_diff2 γ hγ).hasDerivAt.tendsto_slope_zero_right
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hγ0 : 0 < γ := hγ
  have hh0 : 0 < h := hh
  have hγh : γ + h ∈ Set.Ioi (0 : ℝ) := by simp only [mem_Ioi]; linarith
  exact div_nonneg (sub_nonneg.mpr (hmono hγ0 hγh (by linarith))) hh0.le

private lemma contDiffOn_Ioi_deriv {f : ℝ → ℝ} (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi (0 : ℝ))) :
    (∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f x) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (deriv f) x) ∧
      ContinuousOn (deriv (deriv f)) (Set.Ioi (0 : ℝ)) := by
  have hf_diff1_on : DifferentiableOn ℝ f (Set.Ioi (0 : ℝ)) :=
    hf_c2.differentiableOn (by norm_num)
  have hf'_c1 : ContDiffOn ℝ 1 (deriv f) (Set.Ioi (0 : ℝ)) :=
    hf_c2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hf_diff2_on : DifferentiableOn ℝ (deriv f) (Set.Ioi (0 : ℝ)) :=
    hf'_c1.differentiableOn (by norm_num)
  have hf''_cont : ContinuousOn (deriv (deriv f)) (Set.Ioi (0 : ℝ)) :=
    hf'_c1.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  exact ⟨fun x hx ↦ hf_diff1_on.differentiableAt (isOpen_Ioi.mem_nhds hx),
    fun x hx ↦ hf_diff2_on.differentiableAt (isOpen_Ioi.mem_nhds hx), hf''_cont⟩

private lemma uIcc_subset_uIcc_of_le {a b c d : ℝ} (hab : a ≤ b) (hca : c ≤ a) (hbd : b ≤ d) :
    Set.uIcc a b ⊆ Set.uIcc c d := by
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le (hca.trans (hab.trans hbd))]
  exact Set.Icc_subset_Icc hca hbd

private lemma intervalIntegral_hsKernel_mul_eq_zero {g : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hzero : ∀ γ ∈ Set.Ioc a b, hsKernel t γ = 0) :
    ∫ γ in a..b, hsKernel t γ * g γ = 0 := by
  rw [intervalIntegral.integral_of_le hab]
  refine setIntegral_eq_zero_of_forall_eq_zero fun γ hγ ↦ ?_
  rw [hzero γ hγ, zero_mul]

private lemma intervalIntegral_hsKernel_mul_second_deriv {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f) (hf1 : f 1 = 0)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi (0 : ℝ))) (hf_cont0 : ContinuousAt f 0)
    {M t : ℝ} (hM1 : 1 ≤ M) (ht0 : 0 ≤ t) (htM : t ≤ M)
    (hint : IntervalIntegrable (fun γ ↦ hsKernel t γ * deriv (deriv f) γ) volume 0 M) :
    ∫ γ in (0 : ℝ)..M, hsKernel t γ * deriv (deriv f) γ = f t - deriv f 1 * (t - 1) := by
  obtain ⟨hf_diff1, hf_diff2, hf''_cont⟩ := contDiffOn_Ioi_deriv hf_c2
  have hF_deriv : ∀ t₀ : ℝ, ∀ γ ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x ↦ (x - t₀) * deriv f x - f x) ((γ - t₀) * deriv (deriv f) γ) γ := by
    intro t₀ γ hγ
    have h1 := ((hasDerivAt_id γ).sub_const t₀).fun_mul (hf_diff2 γ hγ).hasDerivAt
    exact (h1.fun_sub (hf_diff1 γ hγ).hasDerivAt).congr_deriv (by dsimp; ring)
  have hG_deriv : ∀ t₀ : ℝ, ∀ γ ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x ↦ (t₀ - x) * deriv f x + f x) ((t₀ - γ) * deriv (deriv f) γ) γ := by
    intro t₀ γ hγ
    have h1 := ((hasDerivAt_const γ t₀).sub (hasDerivAt_id γ)).fun_mul (hf_diff2 γ hγ).hasDerivAt
    exact (h1.fun_add (hf_diff1 γ hγ).hasDerivAt).congr_deriv (by dsimp; ring)
  have hint01 : IntervalIntegrable (fun γ ↦ hsKernel t γ * deriv (deriv f) γ) volume 0 1 :=
    hint.mono_set (uIcc_subset_uIcc_of_le zero_le_one le_rfl hM1)
  have hint1M : IntervalIntegrable (fun γ ↦ hsKernel t γ * deriv (deriv f) γ) volume 1 M :=
    hint.mono_set (uIcc_subset_uIcc_of_le hM1 zero_le_one le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint01 hint1M]
  rcases le_or_gt t 1 with ht1 | ht1
  · have h1M_zero : ∫ γ in (1 : ℝ)..M, hsKernel t γ * deriv (deriv f) γ = 0 :=
      intervalIntegral_hsKernel_mul_eq_zero hM1 fun γ hγ ↦ by
        unfold hsKernel
        rw [ite_eq_right (not_le.mpr hγ.1), max_eq_right (sub_nonpos.mpr (ht1.trans hγ.1.le))]
    rw [h1M_zero, add_zero]
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · have h01_eq : ∫ γ in (0 : ℝ)..1, hsKernel 0 γ * deriv (deriv f) γ =
          ∫ γ in (0 : ℝ)..1, γ * deriv (deriv f) γ := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_of_le zero_le_one]
        refine setIntegral_congr_fun measurableSet_Ioc fun γ hγ ↦ ?_
        unfold hsKernel
        rw [ite_eq_left hγ.2, sub_zero, max_eq_left hγ.1.le]
      have hint_id : IntervalIntegrable (fun γ ↦ γ * deriv (deriv f) γ) volume 0 1 := by
        refine ⟨hint01.1.congr_fun (fun γ hγ ↦ ?_) measurableSet_Ioc, by simp⟩
        unfold hsKernel
        dsimp only
        rw [ite_eq_left hγ.2, sub_zero, max_eq_left hγ.1.le]
      have ha_lim : Tendsto (fun γ : ℝ ↦ γ * deriv f γ - f γ) (𝓝[>] 0) (𝓝 (0 - f 0)) :=
        (tendsto_mul_deriv_nhdsGT_zero hf_cvx hf_diff1 hf_cont0).sub
          (hf_cont0.tendsto.mono_left nhdsWithin_le_nhds)
      have hb_lim : Tendsto (fun γ : ℝ ↦ γ * deriv f γ - f γ) (𝓝[<] 1)
          (𝓝 (1 * deriv f 1 - f 1)) := by
        have hcont1 : ContinuousAt (fun γ : ℝ ↦ γ * deriv f γ - f γ) 1 :=
          (continuousAt_id.mul (hf_diff2 1 zero_lt_one).continuousAt).sub
            (hf_diff1 1 zero_lt_one).continuousAt
        exact hcont1.tendsto.mono_left nhdsWithin_le_nhds
      rw [h01_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
        (fun γ hγ ↦ by simpa using hF_deriv 0 γ hγ.1) hint_id ha_lim hb_lim, hf1]
      ring
    · have hint0t : IntervalIntegrable (fun γ ↦ hsKernel t γ * deriv (deriv f) γ) volume 0 t :=
        hint01.mono_set (uIcc_subset_uIcc_of_le ht0 le_rfl ht1)
      have hintt1 : IntervalIntegrable (fun γ ↦ hsKernel t γ * deriv (deriv f) γ) volume t 1 :=
        hint01.mono_set (uIcc_subset_uIcc_of_le ht1 ht0 le_rfl)
      rw [← intervalIntegral.integral_add_adjacent_intervals hint0t hintt1]
      have h0t_zero : ∫ γ in (0 : ℝ)..t, hsKernel t γ * deriv (deriv f) γ = 0 :=
        intervalIntegral_hsKernel_mul_eq_zero ht0 fun γ hγ ↦ by
          unfold hsKernel
          rw [ite_eq_left (hγ.2.trans ht1), max_eq_right (sub_nonpos.mpr hγ.2)]
      have ht1_eq : ∫ γ in t..1, hsKernel t γ * deriv (deriv f) γ =
          ∫ γ in t..1, (γ - t) * deriv (deriv f) γ := by
        rw [intervalIntegral.integral_of_le ht1, intervalIntegral.integral_of_le ht1]
        refine setIntegral_congr_fun measurableSet_Ioc fun γ hγ ↦ ?_
        unfold hsKernel
        rw [ite_eq_left hγ.2, max_eq_left (sub_nonneg.mpr hγ.1.le)]
      have hcont_sub : ContinuousOn (fun γ ↦ (γ - t) * deriv (deriv f) γ) (Set.uIcc t 1) := by
        refine (continuousOn_id.sub continuousOn_const).mul (hf''_cont.mono fun γ hγ ↦ ?_)
        rw [Set.uIcc_of_le ht1] at hγ
        exact ht_pos.trans_le hγ.1
      rw [h0t_zero, zero_add, ht1_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun γ hγ ↦ hF_deriv t γ (by rw [Set.uIcc_of_le ht1] at hγ; exact ht_pos.trans_le hγ.1))
        hcont_sub.intervalIntegrable, hf1]
      ring
  · have h01_zero : ∫ γ in (0 : ℝ)..1, hsKernel t γ * deriv (deriv f) γ = 0 :=
      intervalIntegral_hsKernel_mul_eq_zero zero_le_one fun γ hγ ↦ by
        unfold hsKernel
        rw [ite_eq_left hγ.2, max_eq_right (sub_nonpos.mpr (hγ.2.trans ht1.le))]
    rw [h01_zero, zero_add]
    have hint1t : IntervalIntegrable (fun γ ↦ hsKernel t γ * deriv (deriv f) γ) volume 1 t :=
      hint1M.mono_set (uIcc_subset_uIcc_of_le ht1.le le_rfl htM)
    have hinttM : IntervalIntegrable (fun γ ↦ hsKernel t γ * deriv (deriv f) γ) volume t M :=
      hint1M.mono_set (uIcc_subset_uIcc_of_le htM ht1.le le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1t hinttM]
    have htM_zero : ∫ γ in t..M, hsKernel t γ * deriv (deriv f) γ = 0 :=
      intervalIntegral_hsKernel_mul_eq_zero htM fun γ hγ ↦ by
        unfold hsKernel
        rw [ite_eq_right (not_le.mpr (ht1.trans hγ.1)), max_eq_right (sub_nonpos.mpr hγ.1.le)]
    have h1t_eq : ∫ γ in (1 : ℝ)..t, hsKernel t γ * deriv (deriv f) γ =
        ∫ γ in (1 : ℝ)..t, (t - γ) * deriv (deriv f) γ := by
      rw [intervalIntegral.integral_of_le ht1.le, intervalIntegral.integral_of_le ht1.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun γ hγ ↦ ?_
      unfold hsKernel
      rw [ite_eq_right (not_le.mpr hγ.1), max_eq_left (sub_nonneg.mpr hγ.2)]
    have hcont_sub : ContinuousOn (fun γ ↦ (t - γ) * deriv (deriv f) γ) (Set.uIcc 1 t) := by
      refine (continuousOn_const.sub continuousOn_id).mul (hf''_cont.mono fun γ hγ ↦ ?_)
      rw [Set.uIcc_of_le ht1.le] at hγ
      exact zero_lt_one.trans_le hγ.1
    rw [htM_zero, add_zero, h1t_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun γ hγ ↦ hG_deriv t γ
        (by rw [Set.uIcc_of_le ht1.le] at hγ; exact zero_lt_one.trans_le hγ.1))
      hcont_sub.intervalIntegrable, hf1]
    ring

/-- **Integral representation for $C^2$ convex $f$-divergences**: for a finite alphabet `X`,
`P, Q : PMF X` with `∀ x, Q x = 0 → P x = 0` and `(P x).toReal ≤ M * (Q x).toReal` (`1 ≤ M`),
and a generator `f` convex and $C^2$ on `(0, ∞)` with `f 1 = 0` and continuous at `0`,
`(fDiv f P.toMeasure Q.toMeasure).toReal = ∫ γ in (0 : ℝ)..M, E_γ(P ‖ Q) * deriv (deriv f) γ`. -/
theorem fDiv_toReal_eq_intervalIntegral_hockeyStickDiv {X : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {f : ℝ → ℝ}
    (hf_cvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f) (hf1 : f 1 = 0)
    (hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi (0 : ℝ))) (hf_cont0 : ContinuousAt f 0)
    (P Q : PMF X) (hPQ : ∀ x, Q x = 0 → P x = 0) {M : ℝ} (hM1 : 1 ≤ M)
    (hPM : ∀ x, (P x).toReal ≤ M * (Q x).toReal)
    (hint : IntervalIntegrable
      (fun γ ↦ hockeyStickDivReal γ P.toMeasure Q.toMeasure * deriv (deriv f) γ) volume 0 M) :
    (fDiv f P.toMeasure Q.toMeasure).toReal =
      ∫ γ in (0 : ℝ)..M, hockeyStickDivReal γ P.toMeasure Q.toMeasure * deriv (deriv f) γ := by
  have : Fintype X := Fintype.ofFinite X
  obtain ⟨hf_diff1, hf_diff2, hf''_cont⟩ := contDiffOn_Ioi_deriv hf_c2
  set S : Finset X := Finset.univ.filter (fun x : X ↦ (0 : ℝ) < (Q x).toReal)
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hint_term : ∀ x ∈ S, IntervalIntegrable
      (fun γ ↦ (Q x).toReal * hsKernel ((P x).toReal / (Q x).toReal) γ * deriv (deriv f) γ)
      volume 0 M := by
    intro x hx
    have hQx : 0 < (Q x).toReal := (Finset.mem_filter.mp hx).2
    refine hint.mono_fun' ?_ ?_
    · have haes_k : AEStronglyMeasurable
          (fun γ ↦ (Q x).toReal * hsKernel ((P x).toReal / (Q x).toReal) γ)
          (volume.restrict (Set.uIoc 0 M)) :=
        (measurable_const.mul (measurable_hsKernel _)).aestronglyMeasurable
      have haes_f : AEStronglyMeasurable (deriv (deriv f)) (volume.restrict (Set.uIoc 0 M)) := by
        rw [aestronglyMeasurable_iff_aemeasurable]
        exact (hf''_cont.aemeasurable measurableSet_Ioi).mono_set
          (by rw [Set.uIoc_of_le hM0]; exact Set.Ioc_subset_Ioi_self)
      exact haes_k.mul haes_f
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with γ hγ
      rw [Set.uIoc_of_le hM0] at hγ
      have hf''_nn : 0 ≤ deriv (deriv f) γ :=
        second_deriv_nonneg_of_convexOn hf_cvx hf_diff1 hf_diff2 hγ.1
      have hterm_nn : 0 ≤ (Q x).toReal * hsKernel ((P x).toReal / (Q x).toReal) γ *
          deriv (deriv f) γ :=
        mul_nonneg (mul_nonneg hQx.le (hsKernel_nonneg _ _)) hf''_nn
      rw [Real.norm_of_nonneg hterm_nn, hockeyStickDivReal_pmf_eq_sum_hsKernel P Q hPQ hγ.1.le,
        Finset.sum_mul]
      exact Finset.single_le_sum (f := fun y : X ↦
        (Q y).toReal * hsKernel ((P y).toReal / (Q y).toReal) γ * deriv (deriv f) γ)
        (fun y hy ↦ mul_nonneg (mul_nonneg (Finset.mem_filter.mp hy).2.le
          (hsKernel_nonneg _ _)) hf''_nn) hx
  have hint_k : ∀ x ∈ S, IntervalIntegrable
      (fun γ ↦ hsKernel ((P x).toReal / (Q x).toReal) γ * deriv (deriv f) γ) volume 0 M := by
    intro x hx
    have hQx : 0 < (Q x).toReal := (Finset.mem_filter.mp hx).2
    simpa [mul_assoc, hQx.ne'] using (hint_term x hx).const_mul ((Q x).toReal)⁻¹
  have hint_eq : ∫ γ in (0 : ℝ)..M,
      hockeyStickDivReal γ P.toMeasure Q.toMeasure * deriv (deriv f) γ =
      ∫ γ in (0 : ℝ)..M, ∑ x ∈ S,
        (Q x).toReal * hsKernel ((P x).toReal / (Q x).toReal) γ * deriv (deriv f) γ := by
    rw [intervalIntegral.integral_of_le hM0, intervalIntegral.integral_of_le hM0]
    refine setIntegral_congr_fun measurableSet_Ioc fun γ hγ ↦ ?_
    rw [hockeyStickDivReal_pmf_eq_sum_hsKernel P Q hPQ hγ.1.le, Finset.sum_mul]
  rw [hint_eq, intervalIntegral.integral_finsetSum hint_term,
    fDiv_toReal_eq_sum_filter hf_cvx hf1 hf_diff1 hf_cont0 P Q hPQ]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hQx : 0 < (Q x).toReal := (Finset.mem_filter.mp hx).2
  have hr0 : 0 ≤ (P x).toReal / (Q x).toReal := div_nonneg ENNReal.toReal_nonneg hQx.le
  have hrM : (P x).toReal / (Q x).toReal ≤ M := (div_le_iff₀ hQx).mpr (hPM x)
  simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [intervalIntegral_hsKernel_mul_second_deriv hf_cvx hf1 hf_c2 hf_cont0 hM1 hr0 hrM
    (hint_k x hx)]

/-- **Power-function integral representation**: for `1 < α`, `P, Q : PMF X` with
`∀ x, Q x = 0 → P x = 0` and `(P x).toReal ≤ M * (Q x).toReal` (`1 ≤ M`), the support-filtered
sum `∑ x, (Q x).toReal * (((P x).toReal / (Q x).toReal) ^ α - 1)` equals
`α * (α - 1) * ∫ γ in (0 : ℝ)..M, E_γ(P ‖ Q) * γ ^ (α - 2)`. -/
theorem sum_rpow_sub_one_eq_intervalIntegral {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {α : ℝ} (hα : 1 < α)
    (P Q : PMF X) (hPQ : ∀ x, Q x = 0 → P x = 0) {M : ℝ} (hM1 : 1 ≤ M)
    (hPM : ∀ x, (P x).toReal ≤ M * (Q x).toReal) :
    ∑ x ∈ Finset.univ.filter (fun x : X ↦ (0 : ℝ) < (Q x).toReal),
        (Q x).toReal * (((P x).toReal / (Q x).toReal) ^ α - 1) =
      α * (α - 1) *
        ∫ γ in (0 : ℝ)..M, hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2) := by
  let f : ℝ → ℝ := fun t ↦ t ^ α - 1
  have hf_cvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f := by
    have hpow := (convexOn_rpow hα.le).subset (Set.Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
    refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
    have h := hpow.2 hx hy hu hv huv
    simp only [smul_eq_mul, f] at h ⊢
    linarith
  have hf1 : f 1 = 0 := by simp [f]
  have hf_c2 : ContDiffOn ℝ 2 f (Set.Ioi (0 : ℝ)) := fun x hx ↦
    ((Real.contDiffAt_rpow_const_of_ne hx.ne').sub contDiffAt_const).contDiffWithinAt
  have hf_cont0 : ContinuousAt f 0 :=
    (continuousAt_id.rpow_const (Or.inr (by linarith))).sub continuousAt_const
  have hf_deriv1 : deriv f = fun x : ℝ ↦ α * x ^ (α - 1) := by
    ext x
    dsimp [f]
    rw [deriv_sub_const, Real.deriv_rpow_const]
  have hf_deriv2 : deriv (deriv f) = fun x : ℝ ↦ α * (α - 1) * x ^ (α - 2) := by
    ext x
    rw [hf_deriv1, deriv_const_mul_field, Real.deriv_rpow_const, show α - 1 - 1 = α - 2 by ring,
      mul_assoc]
  have hcont_hs_Ici : ContinuousOn (fun γ ↦ hockeyStickDivReal γ P.toMeasure Q.toMeasure)
      (Set.Ici (0 : ℝ)) := by
    have hcont : Continuous (fun γ : ℝ ↦
        (1 / 2 : ℝ) * (∑ x : X, |(P x).toReal - γ * (Q x).toReal|) - (1 / 2 : ℝ) * |1 - γ|) := by
      fun_prop
    exact hcont.continuousOn.congr fun γ hγ ↦ hockeyStickDivReal_pmf P Q hγ
  have hint_rpow : IntervalIntegrable
      (fun γ ↦ hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2)) volume 0 M := by
    have hint01 : IntervalIntegrable
        (fun γ ↦ hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2)) volume 0 1 := by
      have hpow_int : IntervalIntegrable (fun γ : ℝ ↦ γ ^ (α - 1)) volume 0 1 :=
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).intervalIntegrable 0 1
      refine hpow_int.mono_fun' ?_ ?_
      · have haes_hs : AEStronglyMeasurable (fun γ ↦ hockeyStickDivReal γ P.toMeasure Q.toMeasure)
            (volume.restrict (Set.uIoc 0 1)) := by
          rw [aestronglyMeasurable_iff_aemeasurable]
          exact (hcont_hs_Ici.aemeasurable measurableSet_Ici).mono_set
            (by rw [Set.uIoc_of_le zero_le_one]
                exact Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self)
        have haes_pow : AEStronglyMeasurable (fun γ : ℝ ↦ γ ^ (α - 2))
            (volume.restrict (Set.uIoc 0 1)) :=
          (measurable_id.pow_const _).aestronglyMeasurable
        exact haes_hs.mul haes_pow
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with γ hγ
        rw [Set.uIoc_of_le zero_le_one] at hγ
        have hhs_nn : 0 ≤ hockeyStickDivReal γ P.toMeasure Q.toMeasure :=
          hockeyStickDivReal_nonneg γ P.toMeasure Q.toMeasure
        have hhs_le : hockeyStickDivReal γ P.toMeasure Q.toMeasure ≤ γ := by
          rw [hockeyStickDivReal_pmf_eq_sum_sub_of_le_one P Q hγ.1.le hγ.2]
          calc ∑ x : X, max (γ * (Q x).toReal - (P x).toReal) 0
              ≤ ∑ x : X, γ * (Q x).toReal :=
                Finset.sum_le_sum fun x _ ↦ max_le (sub_le_self _ ENNReal.toReal_nonneg)
                  (mul_nonneg hγ.1.le ENNReal.toReal_nonneg)
            _ = γ := by rw [← Finset.mul_sum, Q.sum_toReal_eq_one, mul_one]
        have hpow_nn : 0 ≤ γ ^ (α - 2) := Real.rpow_nonneg hγ.1.le _
        rw [Real.norm_of_nonneg (mul_nonneg hhs_nn hpow_nn)]
        calc hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2)
            ≤ γ * γ ^ (α - 2) := mul_le_mul_of_nonneg_right hhs_le hpow_nn
          _ = γ ^ (α - 1) := by
              nth_rw 1 [← Real.rpow_one γ]
              rw [← Real.rpow_add hγ.1]
              ring_nf
    have hint1M : IntervalIntegrable
        (fun γ ↦ hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2)) volume 1 M := by
      have hcont_hs : ContinuousOn (fun γ ↦ hockeyStickDivReal γ P.toMeasure Q.toMeasure)
          (Set.Icc 1 M) :=
        hcont_hs_Ici.mono (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr zero_le_one))
      have hcont_pow : ContinuousOn (fun γ : ℝ ↦ γ ^ (α - 2)) (Set.Icc 1 M) :=
        continuousOn_id.rpow_const fun γ hγ ↦ Or.inl (zero_lt_one.trans_le hγ.1).ne'
      exact (hcont_hs.mul hcont_pow).intervalIntegrable_of_Icc hM1
    exact hint01.trans hint1M
  have hint_f : IntervalIntegrable
      (fun γ ↦ hockeyStickDivReal γ P.toMeasure Q.toMeasure * deriv (deriv f) γ) volume 0 M := by
    rw [hf_deriv2]
    simpa [mul_assoc, mul_left_comm] using hint_rpow.const_mul (α * (α - 1))
  have hfDiv_eq := fDiv_toReal_eq_intervalIntegral_hockeyStickDiv hf_cvx hf1 hf_c2 hf_cont0
    P Q hPQ hM1 hPM hint_f
  obtain ⟨hf_diff1, _, _⟩ := contDiffOn_Ioi_deriv hf_c2
  rw [fDiv_toReal_eq_sum_filter hf_cvx hf1 hf_diff1 hf_cont0 P Q hPQ] at hfDiv_eq
  set S : Finset X := Finset.univ.filter (fun x : X ↦ (0 : ℝ) < (Q x).toReal)
  have hcancel : ∑ x ∈ S, (Q x).toReal * ((P x).toReal / (Q x).toReal - 1) = 0 := by
    have hpt : ∀ x ∈ S, (Q x).toReal * ((P x).toReal / (Q x).toReal - 1) =
        (P x).toReal - (Q x).toReal := fun x hx ↦ by
      have hQx : 0 < (Q x).toReal := (Finset.mem_filter.mp hx).2
      field_simp [hQx.ne']
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : X ↦ (0 : ℝ) < (Q x).toReal) (fun x : X ↦ (P x).toReal - (Q x).toReal)
    have hzero : ∑ x ∈ Finset.univ.filter (fun x : X ↦ ¬ (0 : ℝ) < (Q x).toReal),
        ((P x).toReal - (Q x).toReal) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      obtain ⟨hQ0, hP0⟩ := pmf_eq_zero_of_not_pos P Q hPQ (Finset.mem_filter.mp hx).2
      simp [hQ0, hP0]
    have huniv : ∑ x : X, ((P x).toReal - (Q x).toReal) = 0 := by
      rw [Finset.sum_sub_distrib, P.sum_toReal_eq_one, Q.sum_toReal_eq_one, sub_self]
    rw [Finset.sum_congr rfl hpt]
    change ∑ x ∈ Finset.univ.filter (fun x : X ↦ (0 : ℝ) < (Q x).toReal),
      ((P x).toReal - (Q x).toReal) = 0
    linarith
  have hsum_eq : ∑ x ∈ S, (Q x).toReal *
      (f ((P x).toReal / (Q x).toReal) - deriv f 1 * ((P x).toReal / (Q x).toReal - 1)) =
      ∑ x ∈ S, (Q x).toReal * (((P x).toReal / (Q x).toReal) ^ α - 1) := by
    have hpt : ∀ x ∈ S, (Q x).toReal *
        (f ((P x).toReal / (Q x).toReal) - deriv f 1 * ((P x).toReal / (Q x).toReal - 1)) =
        (Q x).toReal * (((P x).toReal / (Q x).toReal) ^ α - 1) -
          deriv f 1 * ((Q x).toReal * ((P x).toReal / (Q x).toReal - 1)) := fun x _ ↦ by
      dsimp [f]
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hcancel, mul_zero,
      sub_zero]
  have hint_eq : ∫ γ in (0 : ℝ)..M,
      hockeyStickDivReal γ P.toMeasure Q.toMeasure * deriv (deriv f) γ =
      α * (α - 1) * ∫ γ in (0 : ℝ)..M,
        hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2) := by
    rw [hf_deriv2]
    have hpt : ∀ γ : ℝ, hockeyStickDivReal γ P.toMeasure Q.toMeasure *
        (α * (α - 1) * γ ^ (α - 2)) =
        (α * (α - 1)) * (hockeyStickDivReal γ P.toMeasure Q.toMeasure * γ ^ (α - 2)) :=
      fun γ ↦ by ring
    simp_rw [hpt, intervalIntegral.integral_const_mul]
  exact hsum_eq.symm.trans (hfDiv_eq.trans hint_eq)

end IntegralRepresentations

/-! ### Non-vacuity witness on `Bool` -/

section Witnesses

/-- **Non-vacuity witness on `Bool`**: there exist Bernoulli probability mass functions `P, Q` on
`Bool` and `γ > 0` such that `hockeyStickDivReal γ P.toMeasure P.toMeasure = 0` and
`0 < hockeyStickDivReal γ P.toMeasure Q.toMeasure`, while
`hockeyStickDivReal (1 / 2) P.toMeasure Q.toMeasure = 0` and
`hockeyStickDivReal (3 / 2) P.toMeasure Q.toMeasure = 0`. -/
theorem exists_bool_hockeyStickDivReal_pos :
    ∃ (P Q : PMF Bool) (γ : ℝ), 0 < γ ∧
      hockeyStickDivReal γ P.toMeasure P.toMeasure = 0 ∧
      0 < hockeyStickDivReal γ P.toMeasure Q.toMeasure ∧
      hockeyStickDivReal (1 / 2) P.toMeasure Q.toMeasure = 0 ∧
      hockeyStickDivReal (3 / 2) P.toMeasure Q.toMeasure = 0 := by
  let p : Bool → ℝ := fun b ↦ if b then 3 / 4 else 1 / 4
  have hp_sum : ∑ b : Bool, ENNReal.ofReal (p b) = 1 := by
    rw [Fintype.sum_bool]
    dsimp [p]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let P : PMF Bool := PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (p b)) hp_sum
  have hq_sum : ∑ _ : Bool, ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let Q : PMF Bool := PMF.ofFintype (fun _ : Bool ↦ ENNReal.ofReal (1 / 2 : ℝ)) hq_sum
  have hPt : (P true).toReal = 3 / 4 := by
    change (ENNReal.ofReal (p true)).toReal = 3 / 4
    dsimp [p]
    rw [ENNReal.toReal_ofReal (by norm_num)]
  have hPf : (P false).toReal = 1 / 4 := by
    change (ENNReal.ofReal (p false)).toReal = 1 / 4
    dsimp [p]
    rw [ENNReal.toReal_ofReal (by norm_num)]
  have hQt : (Q true).toReal = 1 / 2 := by
    change (ENNReal.ofReal (1 / 2 : ℝ)).toReal = 1 / 2
    rw [ENNReal.toReal_ofReal (by norm_num)]
  have hQf : (Q false).toReal = 1 / 2 := by
    change (ENNReal.ofReal (1 / 2 : ℝ)).toReal = 1 / 2
    rw [ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨P, Q, 1, zero_lt_one, hockeyStickDivReal_self 1 P.toMeasure, ?_, ?_, ?_⟩
  · rw [hockeyStickDivReal_pmf_eq_sum_sub_of_le_one P Q zero_le_one le_rfl, Fintype.sum_bool,
      hPt, hPf, hQt, hQf]
    norm_num
  · refine hockeyStickDivReal_pmf_eq_zero_of_le P Q (by norm_num) (by norm_num) fun b ↦ ?_
    cases b <;> simp only [hPt, hPf, hQt, hQf] <;> norm_num
  · refine hockeyStickDivReal_pmf_eq_zero_of_ge P Q (by norm_num) fun b ↦ ?_
    cases b <;> simp only [hPt, hPf, hQt, hQf] <;> norm_num

end Witnesses

end PaperLib.InformationTheory
