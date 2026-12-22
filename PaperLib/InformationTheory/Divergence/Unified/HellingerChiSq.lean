module

public import PaperLib.InformationTheory.FDivergence.Csiszar
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.Renyi.Hellinger
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import PaperLib.InformationTheory.Renyi.DataProcessing
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Unified Hellinger and Pearson Chi-Squared Divergences

This module provides a unified API for the Hellinger affinity, the two standard
normalizations of squared Hellinger distance (`hellingerSqUnit ∈ [0, 1]` and
`hellingerSqTwo ∈ [0, 2]`), and the Pearson `χ²`-divergence on general measurable spaces,
finite probability vectors, probability mass functions, Bernoulli distributions, and
one-dimensional Gaussian distributions.

## Main declarations

- `InformationTheory.UnifiedDiv.hellingerAffinity`,
  `InformationTheory.UnifiedDiv.hellingerSqUnit`,
  `InformationTheory.UnifiedDiv.hellingerSqTwo`,
  `InformationTheory.UnifiedDiv.chiSqDivMeasure`: measure-theoretic definitions and bridges
  resolving the factor-of-`1/2` normalization convention for squared Hellinger distance.
- `InformationTheory.UnifiedDiv.hellingerAffinityFinite`,
  `InformationTheory.UnifiedDiv.hellingerSqUnitFinite`,
  `InformationTheory.UnifiedDiv.hellingerSqTwoFinite`,
  `InformationTheory.UnifiedDiv.chiSqDivFinite`: finite-sum counterparts.
- `InformationTheory.UnifiedDiv.sqrt_hellingerSqTwo_triangle`,
  `InformationTheory.UnifiedDiv.sqrt_hellingerSqUnit_triangle`: metric triangle inequalities
  for Hellinger distances via the `L²(μ + ν + ξ)` Minkowski inequality.
- `InformationTheory.UnifiedDiv.hellingerAffinity_prod`,
  `InformationTheory.UnifiedDiv.hellingerAffinity_pi`,
  `InformationTheory.UnifiedDiv.one_add_chiSqDivMeasure_prod`,
  `InformationTheory.UnifiedDiv.one_add_chiSqDivMeasure_pi`: exact product tensorization
  identities and Markov-kernel data-processing inequalities.
- `InformationTheory.UnifiedDiv.hellingerAffinity_bernoulliMeasure`,
  `InformationTheory.UnifiedDiv.chiSqDivMeasure_bernoulliMeasure`,
  `InformationTheory.UnifiedDiv.hellingerAffinity_gaussianReal`,
  `InformationTheory.UnifiedDiv.chiSqDivMeasure_gaussianReal`,
  `InformationTheory.UnifiedDiv.chiSqDivMeasure_gaussianReal_eq_top_of_ge`:
  closed-form Bernoulli and Gaussian evaluations and the sharp variance threshold `2 v₂ ≤ v₁`.
- `InformationTheory.UnifiedDiv.exists_gaussian_hellinger_chiSq_witness`:
  concrete non-vacuity witness exhibiting positive finite Hellinger and `χ²` values alongside
  the infinite `χ²` threshold.
-/

public section

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal BigOperators

namespace InformationTheory.UnifiedDiv

/-! ### Section 1: Primary Definitions -/

/-- The Hellinger affinity (Bhattacharyya coefficient) of two measures `μ` and `ν`,
defined as `∫ √((dμ/d(μ + ν)) * (dν/d(μ + ν))) d(μ + ν)`. -/
noncomputable def hellingerAffinity {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ :=
  InformationTheory.hellingerAffinity μ ν

/-- Unfolding lemma for `hellingerAffinity`. -/
theorem hellingerAffinity_def {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    hellingerAffinity μ ν = InformationTheory.hellingerAffinity μ ν := by rfl

/-- The squared Hellinger distance in the `[0, 2]` normalization,
defined as `∫ (√(dμ/d(μ + ν)) - √(dν/d(μ + ν)))² d(μ + ν)`. -/
noncomputable def hellingerSqTwo {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ :=
  InformationTheory.hellingerSq μ ν

/-- Unfolding lemma for `hellingerSqTwo`. -/
theorem hellingerSqTwo_def {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    hellingerSqTwo μ ν = InformationTheory.hellingerSq μ ν := by rfl

/-- The squared Hellinger distance in the `[0, 1]` unit normalization,
defined as `(1 / 2) * ∫ (√(dμ/d(μ + ν)) - √(dν/d(μ + ν)))² d(μ + ν)`. -/
noncomputable def hellingerSqUnit {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ :=
  (1 / 2 : ℝ) * hellingerSqTwo μ ν

/-- Unfolding lemma for `hellingerSqUnit`. -/
theorem hellingerSqUnit_def {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    hellingerSqUnit μ ν = (1 / 2 : ℝ) * hellingerSqTwo μ ν := by rfl

/-- The Pearson `χ²`-divergence of `μ` with respect to `ν` as an extended nonnegative real. -/
noncomputable def chiSqDivMeasure {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ≥0∞ :=
  InformationTheory.chiSqDiv μ ν

/-- Unfolding lemma for `chiSqDivMeasure`. -/
theorem chiSqDivMeasure_def {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    chiSqDivMeasure μ ν = InformationTheory.chiSqDiv μ ν := by rfl

/-- The finite-sum Hellinger affinity `∑ x, √(p x * q x)` of two real-valued vectors. -/
noncomputable def hellingerAffinityFinite {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x : α, Real.sqrt (p x * q x)

/-- Unfolding lemma for `hellingerAffinityFinite`. -/
theorem hellingerAffinityFinite_def {α : Type*} [Fintype α] (p q : α → ℝ) :
    hellingerAffinityFinite p q = ∑ x : α, Real.sqrt (p x * q x) := by rfl

/-- The finite-sum squared Hellinger distance in the `[0, 1]` normalization. -/
noncomputable def hellingerSqUnitFinite {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2

/-- Unfolding lemma for `hellingerSqUnitFinite`. -/
theorem hellingerSqUnitFinite_def {α : Type*} [Fintype α] (p q : α → ℝ) :
    hellingerSqUnitFinite p q =
      (1 / 2 : ℝ) * ∑ x : α, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 := by rfl

/-- The finite-sum squared Hellinger distance in the `[0, 2]` normalization. -/
noncomputable def hellingerSqTwoFinite {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x : α, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2

/-- Unfolding lemma for `hellingerSqTwoFinite`. -/
theorem hellingerSqTwoFinite_def {α : Type*} [Fintype α] (p q : α → ℝ) :
    hellingerSqTwoFinite p q = ∑ x : α, (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 := by rfl

/-- The finite-sum Pearson `χ²`-divergence `∑ x, (p x - q x)² / q x`. -/
noncomputable def chiSqDivFinite {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x : α, (p x - q x) ^ 2 / q x

/-- Unfolding lemma for `chiSqDivFinite`. -/
theorem chiSqDivFinite_def {α : Type*} [Fintype α] (p q : α → ℝ) :
    chiSqDivFinite p q = ∑ x : α, (p x - q x) ^ 2 / q x := by rfl

/-! ### Section 2: Hellinger Schism Bridges, Dominating-Measure Invariance & Basic Properties -/

section BridgesAndBasics

variable {X : Type*} [MeasurableSpace X]

/-- Exact factor-of-`2` bridge from unit-normalized to `[0, 2]`-normalized squared Hellinger
distance. -/
theorem hellingerSqTwo_eq_two_mul_hellingerSqUnit (μ ν : Measure X) :
    hellingerSqTwo μ ν = 2 * hellingerSqUnit μ ν := by
  rw [hellingerSqUnit_def]; ring

/-- Exact factor-of-`1/2` bridge from `[0, 2]`-normalized to unit-normalized squared Hellinger
distance. -/
theorem hellingerSqUnit_eq_half_hellingerSqTwo (μ ν : Measure X) :
    hellingerSqUnit μ ν = (1 / 2 : ℝ) * hellingerSqTwo μ ν :=
  hellingerSqUnit_def μ ν

/-- For probability measures, `hellingerSqUnit μ ν = 1 - hellingerAffinity μ ν`. -/
theorem hellingerSqUnit_eq_one_sub_hellingerAffinity (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerSqUnit μ ν = 1 - hellingerAffinity μ ν := by
  rw [hellingerSqUnit_def, hellingerSqTwo_def, hellingerAffinity_def,
    InformationTheory.hellingerSq_eq_two_mul_one_sub_hellingerAffinity]
  ring

/-- For probability measures, `hellingerSqTwo μ ν = 2 * (1 - hellingerAffinity μ ν)`. -/
theorem hellingerSqTwo_eq_two_mul_one_sub_hellingerAffinity (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerSqTwo μ ν = 2 * (1 - hellingerAffinity μ ν) := by
  rw [hellingerSqTwo_def, hellingerAffinity_def,
    InformationTheory.hellingerSq_eq_two_mul_one_sub_hellingerAffinity]

/-- Bridge between `hellingerSqUnit` and `InformationTheory.ehellingerSq`. -/
theorem ofReal_hellingerSqUnit_eq_ehellingerSq (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ENNReal.ofReal (hellingerSqUnit μ ν) = InformationTheory.ehellingerSq μ ν := by
  have h2 := InformationTheory.two_mul_ehellingerSq_eq_ofReal_hellingerSq (μ := μ) (ν := ν)
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) * (2 : ℝ≥0∞) = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  rw [hellingerSqUnit_def, hellingerSqTwo_def, ENNReal.ofReal_mul (by norm_num), ← h2,
    ← mul_assoc, hhalf, one_mul]

/-- Bridge between `hellingerAffinity` and `InformationTheory.ehellingerAffinity`. -/
theorem ofReal_hellingerAffinity_eq_ehellingerAffinity (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ENNReal.ofReal (hellingerAffinity μ ν) = InformationTheory.ehellingerAffinity μ ν := by
  rw [hellingerAffinity_def, InformationTheory.ehellingerAffinity_eq_ofReal_hellingerAffinity]

/-- Bridge between `hellingerSqTwo` and Csiszár's `f`-divergence for `t ↦ (√t - 1)²`. -/
theorem ofReal_hellingerSqTwo_eq_csiszarFDiv (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ENNReal.ofReal (hellingerSqTwo μ ν) =
      InformationTheory.csiszarFDiv (fun t : ℝ ↦ (Real.sqrt t - 1) ^ 2) μ ν := by
  rw [hellingerSqTwo_def, InformationTheory.csiszarFDiv_sqrt_sub_one_sq]

/-- Dominating-measure representation of `hellingerAffinity`. -/
theorem hellingerAffinity_eq_integral_of_ac {μ ν lam : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite lam]
    (hμ : μ ≪ lam) (hν : ν ≪ lam) :
    hellingerAffinity μ ν =
      ∫ x, Real.sqrt ((μ.rnDeriv lam x).toReal * (ν.rnDeriv lam x).toReal) ∂lam := by
  rw [hellingerAffinity_def, InformationTheory.hellingerAffinity_eq_integral_of_ac hμ hν]

/-- Dominating-measure representation of `hellingerSqTwo`. -/
theorem hellingerSqTwo_eq_integral_of_ac {μ ν lam : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite lam]
    (hμ : μ ≪ lam) (hν : ν ≪ lam) :
    hellingerSqTwo μ ν =
      ∫ x, (Real.sqrt (μ.rnDeriv lam x).toReal - Real.sqrt (ν.rnDeriv lam x).toReal) ^ 2 ∂lam := by
  rw [hellingerSqTwo_def, InformationTheory.hellingerSq_eq_integral_of_ac hμ hν]

/-- Dominating-measure representation of `hellingerSqUnit`. -/
theorem hellingerSqUnit_eq_half_integral_of_ac {μ ν lam : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SigmaFinite lam]
    (hμ : μ ≪ lam) (hν : ν ≪ lam) :
    hellingerSqUnit μ ν =
      (1 / 2 : ℝ) *
        ∫ x, (Real.sqrt (μ.rnDeriv lam x).toReal -
          Real.sqrt (ν.rnDeriv lam x).toReal) ^ 2 ∂lam := by
  rw [hellingerSqUnit_def, hellingerSqTwo_eq_integral_of_ac hμ hν]

/-- The Hellinger affinity of a probability measure with itself is `1`. -/
@[simp, grind =]
theorem hellingerAffinity_self (μ : Measure X) [IsProbabilityMeasure μ] :
    hellingerAffinity μ μ = 1 := by
  rw [hellingerAffinity_def, InformationTheory.hellingerAffinity_self]; simp

/-- Symmetry of the Hellinger affinity. -/
theorem hellingerAffinity_comm (μ ν : Measure X) :
    hellingerAffinity μ ν = hellingerAffinity ν μ := by
  rw [hellingerAffinity_def, hellingerAffinity_def, InformationTheory.hellingerAffinity_comm]

/-- Nonnegativity of the Hellinger affinity. -/
theorem hellingerAffinity_nonneg (μ ν : Measure X) : 0 ≤ hellingerAffinity μ ν := by
  rw [hellingerAffinity_def]; exact InformationTheory.hellingerAffinity_nonneg μ ν

/-- Upper bound `hellingerAffinity μ ν ≤ 1` for probability measures. -/
theorem hellingerAffinity_le_one (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerAffinity μ ν ≤ 1 := by
  rw [hellingerAffinity_def]; exact InformationTheory.hellingerAffinity_le_one (μ := μ) (ν := ν)

/-- The Hellinger affinity vanishes if and only if the measures are mutually singular. -/
theorem hellingerAffinity_eq_zero_iff {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerAffinity μ ν = 0 ↔ μ ⟂ₘ ν := by
  have hnonneg := hellingerAffinity_nonneg μ ν
  rw [← InformationTheory.hellingerIntegral_eq_zero_iff (α := (1 / 2 : ℝ))
    (by norm_num) (by norm_num), ← InformationTheory.ehellingerAffinity_def,
    ← ofReal_hellingerAffinity_eq_ehellingerAffinity μ ν, ENNReal.ofReal_eq_zero]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h hnonneg⟩

/-- For probability measures, the Hellinger affinity equals `1` if and only if `μ = ν`. -/
theorem hellingerAffinity_eq_one_iff {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerAffinity μ ν = 1 ↔ μ = ν := by
  have h := hellingerSqTwo_eq_two_mul_one_sub_hellingerAffinity μ ν
  rw [← InformationTheory.hellingerSq_eq_zero_iff (μ := μ) (ν := ν), ← hellingerSqTwo_def, h]
  exact ⟨fun h1 ↦ by rw [h1]; ring, fun h0 ↦ by linarith⟩

/-- The unit-normalized squared Hellinger distance of a measure with itself is `0`. -/
@[simp, grind =]
theorem hellingerSqUnit_self (μ : Measure X) : hellingerSqUnit μ μ = 0 := by
  rw [hellingerSqUnit_def, hellingerSqTwo_def, InformationTheory.hellingerSq_self, mul_zero]

/-- Symmetry of the unit-normalized squared Hellinger distance. -/
theorem hellingerSqUnit_comm (μ ν : Measure X) :
    hellingerSqUnit μ ν = hellingerSqUnit ν μ := by
  rw [hellingerSqUnit_def, hellingerSqUnit_def, hellingerSqTwo_def, hellingerSqTwo_def,
    InformationTheory.hellingerSq_comm]

/-- Nonnegativity of the unit-normalized squared Hellinger distance. -/
theorem hellingerSqUnit_nonneg (μ ν : Measure X) : 0 ≤ hellingerSqUnit μ ν := by
  rw [hellingerSqUnit_def, hellingerSqTwo_def]
  exact mul_nonneg (by norm_num) (InformationTheory.hellingerSq_nonneg μ ν)

/-- Upper bound `hellingerSqUnit μ ν ≤ 1` for probability measures. -/
theorem hellingerSqUnit_le_one (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerSqUnit μ ν ≤ 1 := by
  rw [hellingerSqUnit_eq_one_sub_hellingerAffinity]; linarith [hellingerAffinity_nonneg μ ν]

/-- Definiteness of `hellingerSqUnit` for finite measures. -/
theorem hellingerSqUnit_eq_zero_iff {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerSqUnit μ ν = 0 ↔ μ = ν := by
  rw [hellingerSqUnit_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    hellingerSqTwo_def, InformationTheory.hellingerSq_eq_zero_iff]

/-- The `[0, 2]`-normalized squared Hellinger distance of a measure with itself is `0`. -/
@[simp, grind =]
theorem hellingerSqTwo_self (μ : Measure X) : hellingerSqTwo μ μ = 0 := by
  rw [hellingerSqTwo_def, InformationTheory.hellingerSq_self]

/-- Symmetry of the `[0, 2]`-normalized squared Hellinger distance. -/
theorem hellingerSqTwo_comm (μ ν : Measure X) :
    hellingerSqTwo μ ν = hellingerSqTwo ν μ := by
  rw [hellingerSqTwo_def, hellingerSqTwo_def, InformationTheory.hellingerSq_comm]

/-- Nonnegativity of the `[0, 2]`-normalized squared Hellinger distance. -/
theorem hellingerSqTwo_nonneg (μ ν : Measure X) : 0 ≤ hellingerSqTwo μ ν := by
  rw [hellingerSqTwo_def]; exact InformationTheory.hellingerSq_nonneg μ ν

/-- Upper bound `hellingerSqTwo μ ν ≤ 2` for probability measures. -/
theorem hellingerSqTwo_le_two (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerSqTwo μ ν ≤ 2 := by
  rw [hellingerSqTwo_def]; exact InformationTheory.hellingerSq_le_two (μ := μ) (ν := ν)

/-- Definiteness of `hellingerSqTwo` for finite measures. -/
theorem hellingerSqTwo_eq_zero_iff {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerSqTwo μ ν = 0 ↔ μ = ν := by
  rw [hellingerSqTwo_def, InformationTheory.hellingerSq_eq_zero_iff]

end BridgesAndBasics

/-! ### Section 3: Metric Axioms for Hellinger Distances -/

section MetricAxioms

variable {X : Type*} [MeasurableSpace X]

/-- Nonnegativity of the unit-normalized Hellinger distance `√(hellingerSqUnit μ ν)`. -/
theorem sqrt_hellingerSqUnit_nonneg (μ ν : Measure X) :
    0 ≤ Real.sqrt (hellingerSqUnit μ ν) :=
  Real.sqrt_nonneg _

/-- The unit-normalized Hellinger distance of a measure to itself is `0`. -/
theorem sqrt_hellingerSqUnit_self (μ : Measure X) :
    Real.sqrt (hellingerSqUnit μ μ) = 0 := by
  rw [hellingerSqUnit_self, Real.sqrt_zero]

/-- Symmetry of the unit-normalized Hellinger distance. -/
theorem sqrt_hellingerSqUnit_comm (μ ν : Measure X) :
    Real.sqrt (hellingerSqUnit μ ν) = Real.sqrt (hellingerSqUnit ν μ) := by
  rw [hellingerSqUnit_comm]

/-- Definiteness of the unit-normalized Hellinger distance for finite measures. -/
theorem sqrt_hellingerSqUnit_eq_zero_iff {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Real.sqrt (hellingerSqUnit μ ν) = 0 ↔ μ = ν := by
  rw [Real.sqrt_eq_zero (hellingerSqUnit_nonneg μ ν), hellingerSqUnit_eq_zero_iff]

/-- Elementary `L²` Cauchy-Schwarz inequality via nonnegative quadratic forms. -/
private theorem integral_mul_le_sqrt_mul_sqrt {lam : Measure X} {a b : X → ℝ}
    (ha2 : Integrable (fun x ↦ a x ^ 2) lam) (hb2 : Integrable (fun x ↦ b x ^ 2) lam)
    (hab : Integrable (fun x ↦ a x * b x) lam) :
    ∫ x, a x * b x ∂lam ≤
      Real.sqrt (∫ x, a x ^ 2 ∂lam) * Real.sqrt (∫ x, b x ^ 2 ∂lam) := by
  set A : ℝ := ∫ x, a x ^ 2 ∂lam
  set B : ℝ := ∫ x, a x * b x ∂lam
  set C : ℝ := ∫ x, b x ^ 2 ∂lam
  have hA : 0 ≤ A := integral_nonneg fun x ↦ sq_nonneg (a x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have h1 : Integrable (fun x ↦ t ^ 2 * a x ^ 2) lam := ha2.const_mul (t ^ 2)
    have h2 : Integrable (fun x ↦ 2 * t * (a x * b x)) lam := hab.const_mul (2 * t)
    have h12 : Integrable (fun x ↦ t ^ 2 * a x ^ 2 - 2 * t * (a x * b x)) lam := h1.sub h2
    have hnn : 0 ≤ ∫ x, (t * a x - b x) ^ 2 ∂lam := integral_nonneg fun x ↦ sq_nonneg _
    have hpt : (fun x ↦ (t * a x - b x) ^ 2) =
        fun x ↦ (t ^ 2 * a x ^ 2 - 2 * t * (a x * b x)) + b x ^ 2 := by ext x; ring
    rw [hpt, integral_add h12 hb2, integral_sub h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    linarith
  rcases hA.eq_or_lt with hA0 | hApos
  · have hB0 : B = 0 := by
      by_contra hBne
      have h1 := hquad ((C + 1) / (2 * B))
      rw [← hA0] at h1
      have hcalc : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hBne]
      linarith
    rw [hB0, ← hA0, Real.sqrt_zero, zero_mul]
  · have hdisc : B ^ 2 ≤ A * C := by
      have h1 := hquad (B / A)
      have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp [ne_of_gt hApos]; ring
      rw [hsimp, div_nonneg_iff] at h1
      rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩ <;> linarith
    calc
      B ≤ Real.sqrt (B ^ 2) := by rw [Real.sqrt_sq_eq_abs]; exact le_abs_self B
      _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hdisc
      _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

/-- Triangle inequality for the `[0, 2]`-normalized Hellinger distance via the `L²(μ + ν + ξ)`
Minkowski inequality. -/
theorem sqrt_hellingerSqTwo_triangle (μ ν ξ : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ] :
    Real.sqrt (hellingerSqTwo μ ξ) ≤
      Real.sqrt (hellingerSqTwo μ ν) + Real.sqrt (hellingerSqTwo ν ξ) := by
  set lam : Measure X := μ + ν + ξ
  have hμ : μ ≪ lam := Measure.absolutelyContinuous_of_le
    ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl))
  have hν : ν ≪ lam := Measure.absolutelyContinuous_of_le
    ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl))
  have hξ : ξ ≪ lam := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  set f : X → ℝ := fun x ↦ Real.sqrt (μ.rnDeriv lam x).toReal
  set g : X → ℝ := fun x ↦ Real.sqrt (ν.rnDeriv lam x).toReal
  set h : X → ℝ := fun x ↦ Real.sqrt (ξ.rnDeriv lam x).toReal
  set a : X → ℝ := fun x ↦ f x - g x
  set b : X → ℝ := fun x ↦ g x - h x
  have hf_m : Measurable f := ((μ.measurable_rnDeriv lam).ennreal_toReal).sqrt
  have hg_m : Measurable g := ((ν.measurable_rnDeriv lam).ennreal_toReal).sqrt
  have hh_m : Measurable h := ((ξ.measurable_rnDeriv lam).ennreal_toReal).sqrt
  have hf2 : Integrable (fun x ↦ f x ^ 2) lam := by
    simpa only [f, Real.sq_sqrt ENNReal.toReal_nonneg] using
      (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := lam))
  have hg2 : Integrable (fun x ↦ g x ^ 2) lam := by
    simpa only [g, Real.sq_sqrt ENNReal.toReal_nonneg] using
      (Measure.integrable_toReal_rnDeriv (μ := ν) (ν := lam))
  have hh2 : Integrable (fun x ↦ h x ^ 2) lam := by
    simpa only [h, Real.sq_sqrt ENNReal.toReal_nonneg] using
      (Measure.integrable_toReal_rnDeriv (μ := ξ) (ν := lam))
  have ha2 : Integrable (fun x ↦ a x ^ 2) lam := by
    refine ((hf2.add hg2).const_mul 2).mono' ((hf_m.sub hg_m).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply, a]
    nlinarith [sq_nonneg (f x + g x)]
  have hb2 : Integrable (fun x ↦ b x ^ 2) lam := by
    refine ((hg2.add hh2).const_mul 2).mono' ((hg_m.sub hh_m).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply, b]
    nlinarith [sq_nonneg (g x + h x)]
  have hab : Integrable (fun x ↦ a x * b x) lam := by
    refine (ha2.add hb2).mono' ((hf_m.sub hg_m).mul (hg_m.sub hh_m)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply]
    constructor <;> nlinarith [sq_nonneg (a x - b x), sq_nonneg (a x + b x)]
  have hcs := integral_mul_le_sqrt_mul_sqrt ha2 hb2 hab
  have hμξ : hellingerSqTwo μ ξ = ∫ x, (a x + b x) ^ 2 ∂lam := by
    rw [hellingerSqTwo_eq_integral_of_ac hμ hξ]
    congr 1; ext x; simp only [a, b]; ring
  have hμν : hellingerSqTwo μ ν = ∫ x, a x ^ 2 ∂lam := hellingerSqTwo_eq_integral_of_ac hμ hν
  have hνξ : hellingerSqTwo ν ξ = ∫ x, b x ^ 2 ∂lam := hellingerSqTwo_eq_integral_of_ac hν hξ
  have hexpand : ∫ x, (a x + b x) ^ 2 ∂lam =
      (∫ x, a x ^ 2 ∂lam) + 2 * (∫ x, a x * b x ∂lam) + (∫ x, b x ^ 2 ∂lam) := by
    have h2ab : Integrable (fun x ↦ 2 * (a x * b x)) lam := hab.const_mul 2
    have ha2_add : Integrable (fun x ↦ a x ^ 2 + 2 * (a x * b x)) lam := ha2.add h2ab
    have hpt : (fun x ↦ (a x + b x) ^ 2) = fun x ↦ (a x ^ 2 + 2 * (a x * b x)) + b x ^ 2 := by
      ext x; ring
    rw [hpt, integral_add ha2_add hb2, integral_add ha2 h2ab, integral_const_mul]
  have hbound : hellingerSqTwo μ ξ ≤
      (Real.sqrt (hellingerSqTwo μ ν) + Real.sqrt (hellingerSqTwo ν ξ)) ^ 2 := by
    rw [hμξ, hexpand, ← hμν, ← hνξ]
    rw [← hμν, ← hνξ] at hcs
    nlinarith [Real.sq_sqrt (hellingerSqTwo_nonneg μ ν), Real.sq_sqrt (hellingerSqTwo_nonneg ν ξ)]
  calc
    Real.sqrt (hellingerSqTwo μ ξ)
        ≤ Real.sqrt ((Real.sqrt (hellingerSqTwo μ ν) + Real.sqrt (hellingerSqTwo ν ξ)) ^ 2) :=
          Real.sqrt_le_sqrt hbound
    _ = Real.sqrt (hellingerSqTwo μ ν) + Real.sqrt (hellingerSqTwo ν ξ) :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Triangle inequality for the unit-normalized Hellinger distance `√(hellingerSqUnit μ ν)`. -/
theorem sqrt_hellingerSqUnit_triangle (μ ν ξ : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ] :
    Real.sqrt (hellingerSqUnit μ ξ) ≤
      Real.sqrt (hellingerSqUnit μ ν) + Real.sqrt (hellingerSqUnit ν ξ) := by
  have h := mul_le_mul_of_nonneg_left (sqrt_hellingerSqTwo_triangle μ ν ξ)
    (Real.sqrt_nonneg (1 / 2 : ℝ))
  simp only [hellingerSqUnit_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

end MetricAxioms

/-! ### Section 4: Exact Product Tensorization & Data Processing for Hellinger -/

section HellingerProductAndDPI

/-- Exact multiplicativity of Hellinger affinity on product measures. -/
theorem hellingerAffinity_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂] :
    hellingerAffinity (μ₁.prod μ₂) (ν₁.prod ν₂) =
      hellingerAffinity μ₁ ν₁ * hellingerAffinity μ₂ ν₂ := by
  have h_enn : ENNReal.ofReal (hellingerAffinity (μ₁.prod μ₂) (ν₁.prod ν₂)) =
      ENNReal.ofReal (hellingerAffinity μ₁ ν₁ * hellingerAffinity μ₂ ν₂) := by
    rw [ENNReal.ofReal_mul (hellingerAffinity_nonneg μ₁ ν₁),
      ofReal_hellingerAffinity_eq_ehellingerAffinity,
      ofReal_hellingerAffinity_eq_ehellingerAffinity,
      ofReal_hellingerAffinity_eq_ehellingerAffinity,
      InformationTheory.ehellingerAffinity_def, InformationTheory.ehellingerAffinity_def,
      InformationTheory.ehellingerAffinity_def]
    exact InformationTheory.hellingerIntegral_prod_of_le_one (μ₁ := μ₁) (ν₁ := ν₁)
      (μ₂ := μ₂) (ν₂ := ν₂) (α := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  exact (ENNReal.ofReal_eq_ofReal_iff (hellingerAffinity_nonneg _ _)
    (mul_nonneg (hellingerAffinity_nonneg _ _) (hellingerAffinity_nonneg _ _))).mp h_enn

/-- Exact product tensorization of `1 - hellingerSqUnit` for probability measures. -/
theorem one_sub_hellingerSqUnit_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₂] :
    1 - hellingerSqUnit (μ₁.prod μ₂) (ν₁.prod ν₂) =
      (1 - hellingerSqUnit μ₁ ν₁) * (1 - hellingerSqUnit μ₂ ν₂) := by
  rw [hellingerSqUnit_eq_one_sub_hellingerAffinity,
    hellingerSqUnit_eq_one_sub_hellingerAffinity,
    hellingerSqUnit_eq_one_sub_hellingerAffinity]
  simp only [sub_sub_cancel]
  exact hellingerAffinity_prod μ₁ ν₁ μ₂ ν₂

/-- Invariance of `hellingerAffinity` under measurable equivalences. -/
private theorem hellingerAffinity_map_measurableEquiv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    hellingerAffinity (μ.map e) (ν.map e) = hellingerAffinity μ ν := by
  have h1 : InformationTheory.hellingerIntegral (1 / 2 : ℝ) μ ν ≤
      InformationTheory.hellingerIntegral (1 / 2 : ℝ) (μ.map e) (ν.map e) :=
    InformationTheory.hellingerIntegral_le_map (μ := μ) (ν := ν) (by norm_num) (by norm_num)
      e.measurable
  have h2 : InformationTheory.hellingerIntegral (1 / 2 : ℝ) (μ.map e) (ν.map e) ≤
      InformationTheory.hellingerIntegral (1 / 2 : ℝ)
        ((μ.map e).map e.symm) ((ν.map e).map e.symm) :=
    InformationTheory.hellingerIntegral_le_map (μ := μ.map e) (ν := ν.map e)
      (by norm_num) (by norm_num) e.symm.measurable
  have hμsym : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable]; simp
  have hνsym : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable]; simp
  rw [hμsym, hνsym] at h2
  have heq : InformationTheory.ehellingerAffinity (μ.map e) (ν.map e) =
      InformationTheory.ehellingerAffinity μ ν := by
    rw [InformationTheory.ehellingerAffinity_def, InformationTheory.ehellingerAffinity_def]
    exact le_antisymm h2 h1
  rw [← ofReal_hellingerAffinity_eq_ehellingerAffinity,
    ← ofReal_hellingerAffinity_eq_ehellingerAffinity] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff (hellingerAffinity_nonneg _ _)
    (hellingerAffinity_nonneg _ _)).mp heq

/-- Product tensorization of `hellingerAffinity` over `Fin n`. -/
private theorem hellingerAffinity_pi_fin : ∀ (n : ℕ) {X : Fin n → Type*}
    [∀ i, MeasurableSpace (X i)] (μ ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
    hellingerAffinity (Measure.pi μ) (Measure.pi ν) =
      ∏ i : Fin n, hellingerAffinity (μ i) (ν i)
  | 0, X, _, μ, ν, _, _ => by
      have huniq : Measure.pi μ = Measure.pi ν := by
        ext s hs
        by_cases hne : s.Nonempty
        · obtain ⟨y, hy⟩ := hne
          have hs_univ : s = Set.univ := by
            ext x; simp [Subsingleton.elim x y, hy]
          rw [hs_univ, measure_univ, measure_univ]
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, measure_empty]
      rw [huniq, hellingerAffinity_self, Fin.prod_univ_zero]
  | n + 1, X, _, μ, ν, _, _ => by
      let e := MeasurableEquiv.piFinSuccAbove X 0
      have hmpμ := MeasureTheory.measurePreserving_piFinSuccAbove μ 0
      have hmpν := MeasureTheory.measurePreserving_piFinSuccAbove ν 0
      have h1 : hellingerAffinity (Measure.pi μ) (Measure.pi ν) =
          hellingerAffinity ((μ 0).prod (Measure.pi fun i : Fin n ↦ μ (Fin.succAbove 0 i)))
            ((ν 0).prod (Measure.pi fun i : Fin n ↦ ν (Fin.succAbove 0 i))) := by
        rw [← hmpμ.map_eq, ← hmpν.map_eq]
        exact (hellingerAffinity_map_measurableEquiv (Measure.pi μ) (Measure.pi ν) e).symm
      rw [h1, hellingerAffinity_prod, hellingerAffinity_pi_fin n, Fin.prod_univ_succ]
      congr 1

/-- Exact multiplicativity of Hellinger affinity on arbitrary finite products of probability
measures. -/
theorem hellingerAffinity_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    hellingerAffinity (Measure.pi μ) (Measure.pi ν) =
      ∏ i : ι, hellingerAffinity (μ i) (ν i) := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e := MeasurableEquiv.piCongrLeft X σ
  have hmpμ := MeasureTheory.measurePreserving_piCongrLeft μ σ
  have hmpν := MeasureTheory.measurePreserving_piCongrLeft ν σ
  rw [← hmpμ.map_eq, ← hmpν.map_eq,
    hellingerAffinity_map_measurableEquiv _ _ e, hellingerAffinity_pi_fin]
  exact Fintype.prod_equiv σ (fun i ↦ hellingerAffinity (μ (σ i)) (ν (σ i)))
    (fun j ↦ hellingerAffinity (μ j) (ν j)) (fun _ ↦ rfl)

/-- Exact product power identity for `1 - hellingerSqUnit` on `n`-fold i.i.d. product measures. -/
theorem one_sub_hellingerSqUnit_pi_const {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    1 - hellingerSqUnit (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) =
      (1 - hellingerSqUnit μ ν) ^ n := by
  rw [hellingerSqUnit_eq_one_sub_hellingerAffinity,
    hellingerSqUnit_eq_one_sub_hellingerAffinity]
  simp only [sub_sub_cancel]
  rw [hellingerAffinity_pi]
  simp

/-- Subadditivity of `hellingerSqUnit` on `n`-fold i.i.d. product measures via Bernoulli's
inequality. -/
theorem hellingerSqUnit_pi_const_le_mul {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (n : ℕ) :
    hellingerSqUnit (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) ≤
      (n : ℝ) * hellingerSqUnit μ ν := by
  have hpow := one_sub_hellingerSqUnit_pi_const μ ν n
  set h : ℝ := hellingerSqUnit μ ν
  have hh0 : 0 ≤ h := hellingerSqUnit_nonneg μ ν
  have hh1 : h ≤ 1 := hellingerSqUnit_le_one μ ν
  have hbern : ∀ m : ℕ, 1 - (m : ℝ) * h ≤ (1 - h) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        push_cast
        have hstep : (1 - (k : ℝ) * h) * (1 - h) ≤ (1 - h) ^ k * (1 - h) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        have hkh : 0 ≤ (k : ℝ) * h ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg h)
        rw [pow_succ]; nlinarith
  linarith [hbern n]

/-- Convexity of `t ↦ (√t - 1)²` on `(0, ∞)`. -/
private theorem convexOn_sqrt_sub_one_sq :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (Real.sqrt t - 1) ^ 2) := by
  have hsqrt : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) :=
    Real.concaveOn_rpow (by norm_num) (by norm_num)
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hconc := hsqrt.2 (le_of_lt hx) (le_of_lt hy) ha hb hab
  simp only [smul_eq_mul, ← Real.sqrt_eq_rpow] at hconc ⊢
  have hxy : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha (le_of_lt hx))
    (mul_nonneg hb (le_of_lt hy))
  nlinarith [Real.sq_sqrt (le_of_lt hx), Real.sq_sqrt (le_of_lt hy), Real.sq_sqrt hxy]

/-- Data-processing inequality for `hellingerSqTwo` under a Markov kernel. -/
theorem hellingerSqTwo_comp_right_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    hellingerSqTwo (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ hellingerSqTwo μ ν := by
  have hle : ENNReal.ofReal (hellingerSqTwo (κ ∘ₘ μ) (κ ∘ₘ ν)) ≤
      ENNReal.ofReal (hellingerSqTwo μ ν) := by
    rw [ofReal_hellingerSqTwo_eq_csiszarFDiv, ofReal_hellingerSqTwo_eq_csiszarFDiv]
    exact InformationTheory.csiszarFDiv_comp_right_le convexOn_sqrt_sub_one_sq (by norm_num) μ ν κ
  exact (ENNReal.ofReal_le_ofReal_iff (hellingerSqTwo_nonneg μ ν)).mp hle

/-- Data-processing inequality for `hellingerSqUnit` under a Markov kernel. -/
theorem hellingerSqUnit_comp_right_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    hellingerSqUnit (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ hellingerSqUnit μ ν := by
  rw [hellingerSqUnit_def, hellingerSqUnit_def]
  exact mul_le_mul_of_nonneg_left (hellingerSqTwo_comp_right_le μ ν κ) (by norm_num)

/-- Data-processing monotonicity for `hellingerAffinity` under a Markov kernel. -/
theorem hellingerAffinity_le_comp_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    hellingerAffinity μ ν ≤ hellingerAffinity (κ ∘ₘ μ) (κ ∘ₘ ν) := by
  have h := hellingerSqUnit_comp_right_le μ ν κ
  rw [hellingerSqUnit_eq_one_sub_hellingerAffinity,
    hellingerSqUnit_eq_one_sub_hellingerAffinity] at h
  linarith

end HellingerProductAndDPI

/-! ### Section 5: Pearson Chi-Squared Divergence API & Exact Product Identity -/

section ChiSqAPI

variable {X : Type*} [MeasurableSpace X]

/-- Integral representation of `chiSqDivMeasure` when `μ ≪ ν`. -/
theorem chiSqDivMeasure_of_ac {μ ν : Measure X} (h : μ ≪ ν) :
    chiSqDivMeasure μ ν = ∫⁻ x, ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) ∂ν := by
  rw [chiSqDivMeasure_def, InformationTheory.chiSqDiv_of_ac h]

/-- Value `⊤` of `chiSqDivMeasure` when `¬ μ ≪ ν`. -/
theorem chiSqDivMeasure_of_not_ac {μ ν : Measure X} (h : ¬ μ ≪ ν) :
    chiSqDivMeasure μ ν = ⊤ := by
  rw [chiSqDivMeasure_def, InformationTheory.chiSqDiv_of_not_ac h]

/-- The Pearson `χ²`-divergence of a `σ`-finite measure with itself is `0`. -/
@[simp, grind =]
theorem chiSqDivMeasure_self (μ : Measure X) [SigmaFinite μ] :
    chiSqDivMeasure μ μ = 0 := by
  rw [chiSqDivMeasure_def, InformationTheory.chiSqDiv_self]

/-- Definiteness of `chiSqDivMeasure` for `σ`-finite measures. -/
theorem chiSqDivMeasure_eq_zero_iff {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν] :
    chiSqDivMeasure μ ν = 0 ↔ μ = ν := by
  rw [chiSqDivMeasure_def, InformationTheory.chiSqDiv_eq_zero_iff]

/-- Bridge between `chiSqDivMeasure` and Csiszár's `f`-divergence for `t ↦ (t - 1)²`. -/
theorem chiSqDivMeasure_eq_csiszarFDiv (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    chiSqDivMeasure μ ν = InformationTheory.csiszarFDiv (fun t : ℝ ↦ (t - 1) ^ 2) μ ν := by
  rw [chiSqDivMeasure_def, InformationTheory.csiszarFDiv_sub_one_sq]

/-- Bridge between `chiSqDivMeasure μ ν + 1` and the order-`2` Hellinger integral. -/
theorem chiSqDivMeasure_add_one_eq_hellingerIntegral_two (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    chiSqDivMeasure μ ν + 1 = InformationTheory.hellingerIntegral 2 μ ν := by
  rw [chiSqDivMeasure_def, InformationTheory.hellingerIntegral_two_eq_chiSqDiv_add_one]

/-- Convexity of `t ↦ (t - 1)²` on `(0, ∞)`. -/
private theorem convexOn_sub_one_sq :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ (t - 1) ^ 2) := by
  refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - 1) ^ 2 =
      a * b * (x - y) ^ 2 := by
    have hb' : b = 1 - a := by linarith
    rw [hb']; ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

/-- Data-processing inequality for `chiSqDivMeasure` under a Markov kernel. -/
theorem chiSqDivMeasure_comp_right_le {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    chiSqDivMeasure (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ chiSqDivMeasure μ ν := by
  rw [chiSqDivMeasure_eq_csiszarFDiv, chiSqDivMeasure_eq_csiszarFDiv]
  exact InformationTheory.csiszarFDiv_comp_right_le convexOn_sub_one_sq (by norm_num) μ ν κ

/-- Data-processing inequality for `chiSqDivMeasure` under a measurable pushforward. -/
theorem chiSqDivMeasure_map_le {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : X → Y} (hg : Measurable g) :
    chiSqDivMeasure (μ.map g) (ν.map g) ≤ chiSqDivMeasure μ ν := by
  have : IsProbabilityMeasure (μ.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map g) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  rw [chiSqDivMeasure_eq_csiszarFDiv, chiSqDivMeasure_eq_csiszarFDiv]
  exact InformationTheory.csiszarFDiv_map_le convexOn_sub_one_sq (by norm_num) μ ν hg

/-- Invariance of `chiSqDivMeasure` under measurable equivalences. -/
private theorem chiSqDivMeasure_map_measurableEquiv {Y : Type*} [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : X ≃ᵐ Y) :
    chiSqDivMeasure (μ.map e) (ν.map e) = chiSqDivMeasure μ ν := by
  have : IsProbabilityMeasure (μ.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  have h1 := chiSqDivMeasure_map_le μ ν e.measurable
  have h2 := chiSqDivMeasure_map_le (μ.map e) (ν.map e) e.symm.measurable
  have hμsym : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable]; simp
  have hνsym : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable]; simp
  rw [hμsym, hνsym] at h2
  exact le_antisymm h1 h2

/-- Unconditional product identity for `1 + chiSqDivMeasure` in `ℝ≥0∞`. -/
theorem one_add_chiSqDivMeasure_prod {Y : Type*} [MeasurableSpace Y]
    (P₁ Q₁ : Measure X) (P₂ Q₂ : Measure Y)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂] :
    1 + chiSqDivMeasure (P₁.prod P₂) (Q₁.prod Q₂) =
      (1 + chiSqDivMeasure P₁ Q₁) * (1 + chiSqDivMeasure P₂ Q₂) := by
  rw [add_comm 1 (chiSqDivMeasure (P₁.prod P₂) (Q₁.prod Q₂)),
    add_comm 1 (chiSqDivMeasure P₁ Q₁), add_comm 1 (chiSqDivMeasure P₂ Q₂),
    chiSqDivMeasure_add_one_eq_hellingerIntegral_two,
    chiSqDivMeasure_add_one_eq_hellingerIntegral_two,
    chiSqDivMeasure_add_one_eq_hellingerIntegral_two]
  exact InformationTheory.hellingerIntegral_prod_of_one_lt (α := 2) (by norm_num)
    (IsProbabilityMeasure.ne_zero P₁) (IsProbabilityMeasure.ne_zero P₂)

/-- Finite real-valued product identity for `1 + (chiSqDivMeasure _ _).toReal`. -/
theorem one_add_toReal_chiSqDivMeasure_prod {Y : Type*} [MeasurableSpace Y]
    (P₁ Q₁ : Measure X) (P₂ Q₂ : Measure Y)
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂]
    (h₁ : chiSqDivMeasure P₁ Q₁ ≠ ⊤) (h₂ : chiSqDivMeasure P₂ Q₂ ≠ ⊤) :
    1 + (chiSqDivMeasure (P₁.prod P₂) (Q₁.prod Q₂)).toReal =
      (1 + (chiSqDivMeasure P₁ Q₁).toReal) * (1 + (chiSqDivMeasure P₂ Q₂).toReal) := by
  have hprod := one_add_chiSqDivMeasure_prod P₁ Q₁ P₂ Q₂
  have hne1 : 1 + chiSqDivMeasure P₁ Q₁ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, h₁⟩
  have hne2 : 1 + chiSqDivMeasure P₂ Q₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, h₂⟩
  have hne12 : chiSqDivMeasure (P₁.prod P₂) (Q₁.prod Q₂) ≠ ⊤ := by
    intro htop; rw [htop, add_top] at hprod; exact ENNReal.mul_ne_top hne1 hne2 hprod.symm
  have htoReal := congrArg ENNReal.toReal hprod
  rwa [ENNReal.toReal_add ENNReal.one_ne_top hne12, ENNReal.toReal_mul,
    ENNReal.toReal_add ENNReal.one_ne_top h₁, ENNReal.toReal_add ENNReal.one_ne_top h₂,
    ENNReal.toReal_one] at htoReal

/-- Product identity for `1 + chiSqDivMeasure` over `Fin n`. -/
private theorem one_add_chiSqDivMeasure_pi_fin : ∀ (n : ℕ) {Y : Fin n → Type*}
    [∀ i, MeasurableSpace (Y i)] (P Q : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)],
    1 + chiSqDivMeasure (Measure.pi P) (Measure.pi Q) =
      ∏ i : Fin n, (1 + chiSqDivMeasure (P i) (Q i))
  | 0, Y, _, P, Q, _, _ => by
      have huniq : Measure.pi P = Measure.pi Q := by
        ext s hs
        by_cases hne : s.Nonempty
        · obtain ⟨y, hy⟩ := hne
          have hs_univ : s = Set.univ := by ext x; simp [Subsingleton.elim x y, hy]
          rw [hs_univ, measure_univ, measure_univ]
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, measure_empty]
      rw [huniq, chiSqDivMeasure_self, add_zero, Fin.prod_univ_zero]
  | n + 1, Y, _, P, Q, _, _ => by
      let e := MeasurableEquiv.piFinSuccAbove Y 0
      have hmpP := MeasureTheory.measurePreserving_piFinSuccAbove P 0
      have hmpQ := MeasureTheory.measurePreserving_piFinSuccAbove Q 0
      have h1 : chiSqDivMeasure (Measure.pi P) (Measure.pi Q) =
          chiSqDivMeasure ((P 0).prod (Measure.pi fun i : Fin n ↦ P (Fin.succAbove 0 i)))
            ((Q 0).prod (Measure.pi fun i : Fin n ↦ Q (Fin.succAbove 0 i))) := by
        rw [← hmpP.map_eq, ← hmpQ.map_eq]
        exact (chiSqDivMeasure_map_measurableEquiv (Measure.pi P) (Measure.pi Q) e).symm
      rw [h1, one_add_chiSqDivMeasure_prod, one_add_chiSqDivMeasure_pi_fin n, Fin.prod_univ_succ]
      congr 1

/-- Exact multiplicativity of `1 + chiSqDivMeasure` on arbitrary finite products of probability
measures. -/
theorem one_add_chiSqDivMeasure_pi {ι : Type*} [Fintype ι] {Y : ι → Type*}
    [∀ i, MeasurableSpace (Y i)] (P Q : ∀ i, Measure (Y i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    1 + chiSqDivMeasure (Measure.pi P) (Measure.pi Q) =
      ∏ i : ι, (1 + chiSqDivMeasure (P i) (Q i)) := by
  let σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let e := MeasurableEquiv.piCongrLeft Y σ
  have hmpP := MeasureTheory.measurePreserving_piCongrLeft P σ
  have hmpQ := MeasureTheory.measurePreserving_piCongrLeft Q σ
  rw [← hmpP.map_eq, ← hmpQ.map_eq,
    chiSqDivMeasure_map_measurableEquiv _ _ e, one_add_chiSqDivMeasure_pi_fin]
  exact Fintype.prod_equiv σ (fun i ↦ 1 + chiSqDivMeasure (P (σ i)) (Q (σ i)))
    (fun j ↦ 1 + chiSqDivMeasure (P j) (Q j)) (fun _ ↦ rfl)

/-- Exact product power identity for `1 + chiSqDivMeasure` on `n`-fold i.i.d. product measures. -/
theorem one_add_chiSqDivMeasure_pi_const (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (n : ℕ) :
    1 + chiSqDivMeasure (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q) =
      (1 + chiSqDivMeasure P Q) ^ n := by
  rw [one_add_chiSqDivMeasure_pi]; simp

end ChiSqAPI

/-! ### Section 6: Finite & PMF Specializations -/

section FiniteAndPMF

/-- Any measure on a space with measurable singletons is absolutely continuous with respect to
counting measure. -/
private theorem ac_count_of_singleton {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) : μ ≪ Measure.count := by
  intro s hs
  have hs_empty : s = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hne
    have h1 : (1 : ℝ≥0∞) ≤ Measure.count s :=
      (by simp : (1 : ℝ≥0∞) = Measure.count ({x} : Set X)).trans_le
        (measure_mono (Set.singleton_subset_iff.mpr hx))
    rw [hs] at h1; exact absurd h1 (by simp)
  rw [hs_empty, measure_empty]

/-- On a finite measurable space with measurable singletons, every finite measure has
Radon-Nikodym derivative `x ↦ μ {x}` with respect to counting measure. -/
private theorem rnDeriv_count_eq {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) :
    ∀ x : X, μ.rnDeriv Measure.count x = μ {x} := by
  classical
  have := Fintype.ofFinite X
  have hwith : Measure.count.withDensity (fun x ↦ μ {x}) = μ := by
    ext s hs
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_count]
    have hsum : (∑' x : X, s.indicator (fun x ↦ μ {x}) x) =
        ∑ x ∈ Finset.univ.filter (· ∈ s), μ {x} := by
      rw [tsum_fintype]
      simp [Set.indicator_apply, ← Finset.sum_filter]
    rw [hsum, ← measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]
    congr 1; ext x; simp
  have hae : μ.rnDeriv Measure.count =ᵐ[Measure.count] fun x ↦ μ {x} := by
    simpa [hwith] using Measure.rnDeriv_withDensity (ν := (Measure.count : Measure X))
      (measurable_of_finite (fun x : X ↦ μ {x}))
  intro x
  by_contra hne
  have h1 : (1 : ℝ≥0∞) ≤ Measure.count {y : X | μ.rnDeriv Measure.count y ≠ μ {y}} :=
    (by simp : (1 : ℝ≥0∞) = Measure.count ({x} : Set X)).trans_le
      (measure_mono (Set.singleton_subset_iff.mpr hne))
  have h0 : Measure.count {y : X | μ.rnDeriv Measure.count y ≠ μ {y}} = 0 := hae
  rw [h0] at h1; exact absurd h1 (by simp)

/-- Finite-space evaluation of `hellingerAffinity` via singleton masses. -/
theorem hellingerAffinity_eq_hellingerAffinityFinite {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerAffinity μ ν =
      hellingerAffinityFinite (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x}) := by
  rw [hellingerAffinity_eq_integral_of_ac (ac_count_of_singleton μ) (ac_count_of_singleton ν),
    MeasureTheory.integral_count, hellingerAffinityFinite_def]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [rnDeriv_count_eq μ x, rnDeriv_count_eq ν x, Measure.real_def, Measure.real_def]

/-- Finite-space evaluation of `hellingerSqTwo` via singleton masses. -/
theorem hellingerSqTwo_eq_hellingerSqTwoFinite {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerSqTwo μ ν =
      hellingerSqTwoFinite (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x}) := by
  rw [hellingerSqTwo_eq_integral_of_ac (ac_count_of_singleton μ) (ac_count_of_singleton ν),
    MeasureTheory.integral_count, hellingerSqTwoFinite_def]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [rnDeriv_count_eq μ x, rnDeriv_count_eq ν x, Measure.real_def, Measure.real_def]

/-- Finite-space evaluation of `hellingerSqUnit` via singleton masses. -/
theorem hellingerSqUnit_eq_hellingerSqUnitFinite {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hellingerSqUnit μ ν =
      hellingerSqUnitFinite (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x}) := by
  rw [hellingerSqUnit_def, hellingerSqTwo_eq_hellingerSqTwoFinite,
    hellingerSqUnitFinite_def, hellingerSqTwoFinite_def]

/-- Specialization of `hellingerAffinity` to probability mass functions on a finite space. -/
theorem hellingerAffinity_pmf_toMeasure {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) :
    hellingerAffinity p.toMeasure q.toMeasure =
      hellingerAffinityFinite (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) := by
  rw [hellingerAffinity_eq_hellingerAffinityFinite]
  congr 1 <;> ext x <;> rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton x)]

/-- Specialization of `hellingerSqUnit` to probability mass functions on a finite space. -/
theorem hellingerSqUnit_pmf_toMeasure {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) :
    hellingerSqUnit p.toMeasure q.toMeasure =
      hellingerSqUnitFinite (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) := by
  rw [hellingerSqUnit_eq_hellingerSqUnitFinite]
  congr 1 <;> ext x <;> rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton x)]

/-- Specialization of `hellingerSqTwo` to probability mass functions on a finite space. -/
theorem hellingerSqTwo_pmf_toMeasure {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) :
    hellingerSqTwo p.toMeasure q.toMeasure =
      hellingerSqTwoFinite (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal) := by
  rw [hellingerSqTwo_eq_hellingerSqTwoFinite]
  congr 1 <;> ext x <;> rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton x)]

/-- Nonnegativity of `chiSqDivFinite` when `q` is nonnegative. -/
theorem chiSqDivFinite_nonneg {α : Type*} [Fintype α] {p q : α → ℝ} (hq : ∀ x, 0 ≤ q x) :
    0 ≤ chiSqDivFinite p q := by
  rw [chiSqDivFinite_def]; exact Finset.sum_nonneg fun x _ ↦ div_nonneg (sq_nonneg _) (hq x)

/-- The finite Pearson `χ²`-divergence of a vector with itself is `0`. -/
@[simp, grind =]
theorem chiSqDivFinite_self {α : Type*} [Fintype α] (p : α → ℝ) :
    chiSqDivFinite p p = 0 := by
  rw [chiSqDivFinite_def]; simp

/-- Definiteness of `chiSqDivFinite` under nonnegativity and support domination. -/
theorem chiSqDivFinite_eq_zero_iff {α : Type*} [Fintype α] {p q : α → ℝ}
    (hq : ∀ x, 0 ≤ q x) (hac : ∀ x, q x = 0 → p x = 0) :
    chiSqDivFinite p q = 0 ↔ p = q := by
  constructor
  · intro hzero
    rw [chiSqDivFinite_def, Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦
      div_nonneg (sq_nonneg _) (hq x))] at hzero
    ext x
    by_cases hqx : q x = 0
    · rw [hqx, hac x hqx]
    · have hx := hzero x (Finset.mem_univ x)
      rcases div_eq_zero_iff.mp hx with hsq | hq0
      · linarith [sq_eq_zero_iff.mp hsq]
      · exact absurd hq0 hqx
  · intro h; rw [h, chiSqDivFinite_self]

/-- Second-moment expansion of `chiSqDivFinite` for normalized vectors with support domination. -/
theorem chiSqDivFinite_eq_sum_sq_div_sub_one {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∑ x : α, p x = 1) (hq : ∑ x : α, q x = 1) (hac : ∀ x, q x = 0 → p x = 0) :
    chiSqDivFinite p q = (∑ x : α, p x ^ 2 / q x) - 1 := by
  rw [chiSqDivFinite_def]
  have hterm : ∀ x : α, (p x - q x) ^ 2 / q x = p x ^ 2 / q x - 2 * p x + q x := by
    intro x
    by_cases hqx : q x = 0
    · rw [hqx, hac x hqx]; simp
    · field_simp [hqx]; ring
  calc
    ∑ x : α, (p x - q x) ^ 2 / q x
        = ∑ x : α, (p x ^ 2 / q x - 2 * p x + q x) := Finset.sum_congr rfl fun x _ ↦ hterm x
    _ = (∑ x : α, p x ^ 2 / q x) - 2 * (∑ x : α, p x) + ∑ x : α, q x := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ x : α, p x ^ 2 / q x) - 1 := by rw [hp, hq]; ring

/-- Exact product identity for `1 + chiSqDivFinite` on normalized probability vectors. -/
theorem one_add_chiSqDivFinite_prod {α β : Type*} [Fintype α] [Fintype β]
    {p₁ q₁ : α → ℝ} {p₂ q₂ : β → ℝ}
    (hp₁ : ∑ x : α, p₁ x = 1) (hq₁ : ∑ x : α, q₁ x = 1)
    (hp₂ : ∑ y : β, p₂ y = 1) (hq₂ : ∑ y : β, q₂ y = 1)
    (hac₁ : ∀ x, q₁ x = 0 → p₁ x = 0) (hac₂ : ∀ y, q₂ y = 0 → p₂ y = 0) :
    1 + chiSqDivFinite (fun xy : α × β ↦ p₁ xy.1 * p₂ xy.2)
        (fun xy : α × β ↦ q₁ xy.1 * q₂ xy.2) =
      (1 + chiSqDivFinite p₁ q₁) * (1 + chiSqDivFinite p₂ q₂) := by
  have hp12 : ∑ xy : α × β, p₁ xy.1 * p₂ xy.2 = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hp₂, mul_one, hp₁]
  have hq12 : ∑ xy : α × β, q₁ xy.1 * q₂ xy.2 = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hq₂, mul_one, hq₁]
  have hac12 : ∀ xy : α × β, q₁ xy.1 * q₂ xy.2 = 0 → p₁ xy.1 * p₂ xy.2 = 0 := by
    intro xy h
    rcases mul_eq_zero.mp h with h1 | h2
    · rw [hac₁ xy.1 h1, zero_mul]
    · rw [hac₂ xy.2 h2, mul_zero]
  rw [chiSqDivFinite_eq_sum_sq_div_sub_one hp12 hq12 hac12,
    chiSqDivFinite_eq_sum_sq_div_sub_one hp₁ hq₁ hac₁,
    chiSqDivFinite_eq_sum_sq_div_sub_one hp₂ hq₂ hac₂]
  simp only [add_sub_cancel]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    rw [mul_pow, mul_div_mul_comm]

/-- Finite-space evaluation of `chiSqDivMeasure` via `chiSqDivFinite` under support domination. -/
theorem chiSqDivMeasure_eq_ofReal_chiSqDivFinite {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hac : ∀ x : X, ν.real {x} = 0 → μ.real {x} = 0) :
    chiSqDivMeasure μ ν =
      ENNReal.ofReal (chiSqDivFinite (fun x ↦ μ.real {x}) (fun x ↦ ν.real {x})) := by
  classical
  have hμν : μ ≪ ν := by
    intro s hs
    have hzero : ∀ x ∈ s, μ {x} = 0 := by
      intro x hx
      have hνx : ν {x} = 0 := le_antisymm
        ((measure_mono (Set.singleton_subset_iff.mpr hx)).trans hs.le) zero_le
      have hμr : μ.real {x} = 0 := hac x (by rw [Measure.real_def, hνx, ENNReal.toReal_zero])
      rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hμr
      exact hμr.resolve_right (measure_ne_top μ _)
    have hs_eq : s = ⋃ x ∈ Finset.univ.filter (· ∈ s), ({x} : Set X) := by ext x; simp
    rw [hs_eq, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]
    exact Finset.sum_eq_zero fun x hx ↦ hzero x (Finset.mem_filter.mp hx).2
  rw [chiSqDivMeasure_of_ac hμν, lintegral_countable', tsum_fintype, chiSqDivFinite_def,
    ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ div_nonneg (sq_nonneg _) measureReal_nonneg)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hνx : ν {x} = 0
  · have hνr : ν.real {x} = 0 := by rw [Measure.real_def, hνx, ENNReal.toReal_zero]
    rw [hνx, mul_zero, hνr, div_zero, ENNReal.ofReal_zero]
  · have hν_ne_top : ν {x} ≠ ⊤ := measure_ne_top ν _
    have hνr_pos : 0 < ν.real {x} := by
      rw [Measure.real_def]; exact ENNReal.toReal_pos hνx hν_ne_top
    have hrn : μ.rnDeriv ν x = μ {x} / ν {x} := by
      have h1 : ∫⁻ y in ({x} : Set X), μ.rnDeriv ν y ∂ν = μ {x} :=
        Measure.setLIntegral_rnDeriv hμν {x}
      rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
        mul_comm] at h1
      have hdiv : μ.rnDeriv ν x * ν {x} / ν {x} = μ {x} / ν {x} := by rw [h1]
      rwa [ENNReal.mul_div_cancel_right hνx hν_ne_top] at hdiv
    have hνeq : ν {x} = ENNReal.ofReal (ν.real {x}) := by
      rw [Measure.real_def, ENNReal.ofReal_toReal hν_ne_top]
    rw [hrn, ENNReal.toReal_div, ← Measure.real_def, ← Measure.real_def, hνeq,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; field_simp [ne_of_gt hνr_pos]

/-- Specialization of `chiSqDivMeasure` to probability mass functions on a finite space. -/
theorem chiSqDivMeasure_pmf_toMeasure {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p q : PMF X) (hac : ∀ x : X, q x = 0 → p x = 0) :
    chiSqDivMeasure p.toMeasure q.toMeasure =
      ENNReal.ofReal (chiSqDivFinite (fun x ↦ (p x).toReal) (fun x ↦ (q x).toReal)) := by
  have hac' : ∀ x : X, q.toMeasure.real {x} = 0 → p.toMeasure.real {x} = 0 := by
    intro x hx
    rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)] at hx ⊢
    rw [ENNReal.toReal_eq_zero_iff] at hx
    rw [hac x (hx.resolve_right (PMF.apply_ne_top q x)), ENNReal.toReal_zero]
  rw [chiSqDivMeasure_eq_ofReal_chiSqDivFinite p.toMeasure q.toMeasure hac']
  congr 1; congr 1 <;> ext x <;> rw [Measure.real_def, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton x)]

end FiniteAndPMF

/-! ### Section 7: Closed-Form Bernoulli and Gaussian Evaluations & Non-Vacuity -/

section BernoulliAndGaussian

private lemma bernoulliMeasure_real_true (p : unitInterval) :
    (bernoulliMeasure true false p).real ({true} : Set Bool) = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
    (Set.mem_singleton true) (by simp)

private lemma bernoulliMeasure_real_false (p : unitInterval) :
    (bernoulliMeasure true false p).real ({false} : Set Bool) = 1 - (p : ℝ) :=
  bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
    (by simp) (Set.mem_singleton false)

/-- Closed-form Hellinger affinity of two Bernoulli probability measures on `Bool`. -/
theorem hellingerAffinity_bernoulliMeasure (p q : unitInterval) :
    hellingerAffinity (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      Real.sqrt ((p : ℝ) * (q : ℝ)) + Real.sqrt ((1 - (p : ℝ)) * (1 - (q : ℝ))) := by
  rw [hellingerAffinity_eq_hellingerAffinityFinite, hellingerAffinityFinite_def,
    Fintype.sum_bool, bernoulliMeasure_real_true, bernoulliMeasure_real_false,
    bernoulliMeasure_real_true, bernoulliMeasure_real_false]

/-- Closed-form unit-normalized squared Hellinger distance of two Bernoulli measures on `Bool`. -/
theorem hellingerSqUnit_bernoulliMeasure (p q : unitInterval) :
    hellingerSqUnit (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      1 - (Real.sqrt ((p : ℝ) * (q : ℝ)) + Real.sqrt ((1 - (p : ℝ)) * (1 - (q : ℝ)))) := by
  rw [hellingerSqUnit_eq_one_sub_hellingerAffinity, hellingerAffinity_bernoulliMeasure]

/-- Closed-form Pearson `χ²`-divergence of two Bernoulli probability measures on `Bool`. -/
theorem chiSqDivMeasure_bernoulliMeasure (p q : unitInterval)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    chiSqDivMeasure (bernoulliMeasure true false p) (bernoulliMeasure true false q) =
      ENNReal.ofReal (((p : ℝ) - (q : ℝ)) ^ 2 / ((q : ℝ) * (1 - (q : ℝ)))) := by
  have hac : ∀ b : Bool, (bernoulliMeasure true false q).real {b} = 0 →
      (bernoulliMeasure true false p).real {b} = 0 := by
    intro b hb
    cases b
    · rw [bernoulliMeasure_real_false] at hb; linarith
    · rw [bernoulliMeasure_real_true] at hb; linarith
  rw [chiSqDivMeasure_eq_ofReal_chiSqDivFinite _ _ hac, chiSqDivFinite_def, Fintype.sum_bool,
    bernoulliMeasure_real_true, bernoulliMeasure_real_false,
    bernoulliMeasure_real_true, bernoulliMeasure_real_false]
  congr 1
  field_simp [ne_of_gt hq0, ne_of_gt (sub_pos.mpr hq1)]
  ring

/-- Closed-form Hellinger affinity of two non-degenerate one-dimensional Gaussian measures. -/
theorem hellingerAffinity_gaussianReal (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    hellingerAffinity (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      Real.sqrt (2 * Real.sqrt ((v₁ : ℝ) * (v₂ : ℝ)) / ((v₁ : ℝ) + (v₂ : ℝ))) *
        Real.exp (-((m₁ - m₂) ^ 2 / (4 * ((v₁ : ℝ) + (v₂ : ℝ))))) := by
  have hv1_pos : (0 : ℝ) < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv2_pos : (0 : ℝ) < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hsum_pos : (0 : ℝ) < (v₁ : ℝ) + (v₂ : ℝ) := add_pos hv1_pos hv2_pos
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [hellingerAffinity_eq_integral_of_ac (lam := volume)
    (gaussianReal_absolutelyContinuous m₁ hv₁) (gaussianReal_absolutelyContinuous m₂ hv₂)]
  have hae : (fun x : ℝ ↦ Real.sqrt (((gaussianReal m₁ v₁).rnDeriv volume x).toReal *
        ((gaussianReal m₂ v₂).rnDeriv volume x).toReal)) =ᵐ[volume]
      fun x : ℝ ↦ Real.sqrt (gaussianPDFReal m₁ v₁ x * gaussianPDFReal m₂ v₂ x) := by
    filter_upwards [rnDeriv_gaussianReal m₁ v₁, rnDeriv_gaussianReal m₂ v₂] with x hx1 hx2
    rw [hx1, hx2, toReal_gaussianPDF, toReal_gaussianPDF]
  rw [integral_congr_ae hae]
  set b : ℝ := ((v₁ : ℝ) + (v₂ : ℝ)) / (4 * (v₁ : ℝ) * (v₂ : ℝ))
  set c : ℝ := ((v₂ : ℝ) * m₁ + (v₁ : ℝ) * m₂) / ((v₁ : ℝ) + (v₂ : ℝ))
  set C : ℝ := (m₁ - m₂) ^ 2 / (4 * ((v₁ : ℝ) + (v₂ : ℝ)))
  set A : ℝ := Real.sqrt ((Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ *
    (Real.sqrt (2 * Real.pi * (v₂ : ℝ)))⁻¹)
  have hb_pos : 0 < b := by positivity
  have hpt : ∀ x : ℝ,
      Real.sqrt (gaussianPDFReal m₁ v₁ x * gaussianPDFReal m₂ v₂ x) =
        (A * Real.exp (-C)) * Real.exp (-b * (x - c) ^ 2) := by
    intro x
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    have hmul :
        (Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ * Real.exp (-(x - m₁) ^ 2 / (2 * (v₁ : ℝ))) *
          ((Real.sqrt (2 * Real.pi * (v₂ : ℝ)))⁻¹ * Real.exp (-(x - m₂) ^ 2 / (2 * (v₂ : ℝ)))) =
        ((Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (v₂ : ℝ)))⁻¹) *
          Real.exp (-(x - m₁) ^ 2 / (2 * (v₁ : ℝ)) + -(x - m₂) ^ 2 / (2 * (v₂ : ℝ))) := by
      rw [Real.exp_add]; ring
    rw [hmul, Real.sqrt_mul (by positivity), ← Real.exp_half]
    have hexp :
        (-(x - m₁) ^ 2 / (2 * (v₁ : ℝ)) + -(x - m₂) ^ 2 / (2 * (v₂ : ℝ))) / 2 =
          -C + -b * (x - c) ^ 2 := by
      simp only [b, c, C]
      field_simp [ne_of_gt hv1_pos, ne_of_gt hv2_pos, ne_of_gt hsum_pos]; ring
    rw [hexp, Real.exp_add]; ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-b * y ^ 2)) c,
    integral_gaussian]
  have hpref : A * Real.sqrt (Real.pi / b) =
      Real.sqrt (2 * Real.sqrt ((v₁ : ℝ) * (v₂ : ℝ)) / ((v₁ : ℝ) + (v₂ : ℝ))) := by
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      ← Real.sqrt_sq (Real.sqrt_nonneg _)]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    have hsqrt_prod :
        Real.sqrt (2 * Real.pi * (v₁ : ℝ)) * Real.sqrt (2 * Real.pi * (v₂ : ℝ)) =
          2 * Real.pi * Real.sqrt ((v₁ : ℝ) * (v₂ : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity),
        show 2 * Real.pi * (v₁ : ℝ) * (2 * Real.pi * (v₂ : ℝ)) =
          (2 * Real.pi) ^ 2 * ((v₁ : ℝ) * (v₂ : ℝ)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    simp only [b]
    rw [← mul_inv, hsqrt_prod]
    field_simp [ne_of_gt hpi_pos, ne_of_gt hsum_pos, ne_of_gt (Real.sqrt_pos.mpr (by positivity))]
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (v₁ : ℝ) * (v₂ : ℝ))]
  calc
    A * Real.exp (-C) * Real.sqrt (Real.pi / b)
        = (A * Real.sqrt (Real.pi / b)) * Real.exp (-C) := by ring
    _ = Real.sqrt (2 * Real.sqrt ((v₁ : ℝ) * (v₂ : ℝ)) / ((v₁ : ℝ) + (v₂ : ℝ))) *
          Real.exp (-C) := by rw [hpref]

/-- Closed-form Hellinger affinity of two equal-variance Gaussian measures. -/
theorem hellingerAffinity_gaussianReal_same_var (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    hellingerAffinity (gaussianReal m₁ v) (gaussianReal m₂ v) =
      Real.exp (-((m₁ - m₂) ^ 2 / (8 * (v : ℝ)))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [hellingerAffinity_gaussianReal m₁ m₂ hv hv,
    show 2 * Real.sqrt ((v : ℝ) * (v : ℝ)) / ((v : ℝ) + (v : ℝ)) = 1 by
      rw [Real.sqrt_mul_self (le_of_lt hv_pos)]; field_simp [ne_of_gt hv_pos]; ring,
    Real.sqrt_one, one_mul]
  congr 2; ring

/-- Closed-form unit-normalized squared Hellinger distance of equal-variance Gaussian measures. -/
theorem hellingerSqUnit_gaussianReal_same_var (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    hellingerSqUnit (gaussianReal m₁ v) (gaussianReal m₂ v) =
      1 - Real.exp (-((m₁ - m₂) ^ 2 / (8 * (v : ℝ)))) := by
  rw [hellingerSqUnit_eq_one_sub_hellingerAffinity,
    hellingerAffinity_gaussianReal_same_var m₁ m₂ hv]

/-- Helper representation of the order-`2` Hellinger integral of two non-degenerate Gaussians as
a Lebesgue integral of `p₁² / p₂`. -/
private theorem hellingerIntegral_two_gaussianReal (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    InformationTheory.hellingerIntegral 2 (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      ∫⁻ x : ℝ, ENNReal.ofReal (gaussianPDFReal m₁ v₁ x ^ 2 / gaussianPDFReal m₂ v₂ x) := by
  have hac : gaussianReal m₁ v₁ ≪ gaussianReal m₂ v₂ :=
    (gaussianReal_absolutelyContinuous m₁ hv₁).trans
      (gaussianReal_absolutelyContinuous' m₂ hv₂)
  rw [InformationTheory.hellingerIntegral_of_one_lt_of_ac (by norm_num) hac]
  have hdens2 : gaussianReal m₂ v₂ = volume.withDensity (gaussianPDF m₂ v₂) :=
    gaussianReal_of_var_ne_zero m₂ hv₂
  have hrn : (gaussianReal m₁ v₁).rnDeriv (gaussianReal m₂ v₂) =ᵐ[volume]
      fun x ↦ gaussianPDF m₁ v₁ x / gaussianPDF m₂ v₂ x := by
    rw [hdens2]
    have h1 := Measure.rnDeriv_withDensity_right (gaussianReal m₁ v₁) (volume : Measure ℝ)
      (measurable_gaussianPDF m₂ v₂).aemeasurable
      (Filter.Eventually.of_forall fun x ↦ ne_of_gt (gaussianPDF_pos m₂ hv₂ x))
      (Filter.Eventually.of_forall fun x ↦ gaussianPDF_ne_top)
    filter_upwards [h1, rnDeriv_gaussianReal m₁ v₁] with x hx1 hx2
    rw [hx1, hx2, mul_comm, div_eq_mul_inv]
  have hrn_q : (gaussianReal m₁ v₁).rnDeriv (gaussianReal m₂ v₂) =ᵐ[gaussianReal m₂ v₂]
      fun x ↦ gaussianPDF m₁ v₁ x / gaussianPDF m₂ v₂ x :=
    (gaussianReal_absolutelyContinuous m₂ hv₂).ae_eq hrn
  have hmeas_int : AEMeasurable
      (fun x : ℝ ↦ (gaussianPDF m₁ v₁ x / gaussianPDF m₂ v₂ x) ^ (2 : ℝ)) volume :=
    (((measurable_gaussianPDF m₁ v₁).div (measurable_gaussianPDF m₂ v₂)).pow_const 2).aemeasurable
  rw [lintegral_congr_ae (hrn_q.mono fun x hx ↦ by rw [hx]), hdens2,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF m₂ v₂).aemeasurable hmeas_int]
  refine lintegral_congr fun x ↦ ?_
  have hp1_pos : 0 < gaussianPDFReal m₁ v₁ x := gaussianPDFReal_pos m₁ v₁ x hv₁
  have hp2_pos : 0 < gaussianPDFReal m₂ v₂ x := gaussianPDFReal_pos m₂ v₂ x hv₂
  rw [gaussianPDF_def, gaussianPDF_def]
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_div_of_pos hp2_pos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp [ne_of_gt hp2_pos]

/-- Closed-form Pearson `χ²`-divergence of two Gaussian measures in the finite regime `v₁ < 2 v₂`.
-/
theorem chiSqDivMeasure_gaussianReal (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv : (v₁ : ℝ) < 2 * (v₂ : ℝ)) :
    chiSqDivMeasure (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      ENNReal.ofReal
        ((v₂ : ℝ) / Real.sqrt ((v₁ : ℝ) * (2 * (v₂ : ℝ) - (v₁ : ℝ))) *
          Real.exp ((m₁ - m₂) ^ 2 / (2 * (v₂ : ℝ) - (v₁ : ℝ))) - 1) := by
  have hv1_pos : (0 : ℝ) < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv2_pos : (0 : ℝ) < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hd_pos : (0 : ℝ) < 2 * (v₂ : ℝ) - (v₁ : ℝ) := sub_pos.mpr hv
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  set d : ℝ := 2 * (v₂ : ℝ) - (v₁ : ℝ)
  set b : ℝ := d / (2 * (v₁ : ℝ) * (v₂ : ℝ))
  set c : ℝ := (2 * (v₂ : ℝ) * m₁ - (v₁ : ℝ) * m₂) / d
  set E : ℝ := (m₁ - m₂) ^ 2 / d
  set A : ℝ := Real.sqrt (2 * Real.pi * (v₂ : ℝ)) / (2 * Real.pi * (v₁ : ℝ))
  have hb_pos : 0 < b := by positivity
  have hpt : ∀ x : ℝ,
      gaussianPDFReal m₁ v₁ x ^ 2 / gaussianPDFReal m₂ v₂ x =
        (A * Real.exp E) * Real.exp (-b * (x - c) ^ 2) := by
    intro x
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    have hsq1 : ((Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹) ^ 2 = (2 * Real.pi * (v₁ : ℝ))⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
    have hexp_alg :
        2 * (-(x - m₁) ^ 2 / (2 * (v₁ : ℝ))) - -(x - m₂) ^ 2 / (2 * (v₂ : ℝ)) =
          E + -b * (x - c) ^ 2 := by
      simp only [b, c, E, d]
      field_simp [ne_of_gt hv1_pos, ne_of_gt hv2_pos, ne_of_gt hd_pos]; ring
    rw [mul_pow, hsq1, ← Real.exp_natCast_mul]
    push_cast
    rw [mul_div_mul_comm, ← Real.exp_sub, hexp_alg, Real.exp_add]
    simp only [A]; field_simp [ne_of_gt hv1_pos, ne_of_gt hpi_pos]
  have hint_pos : Integrable (fun x : ℝ ↦ (A * Real.exp E) * Real.exp (-b * (x - c) ^ 2)) :=
    ((integrable_exp_neg_mul_sq hb_pos).comp_sub_right c).const_mul (A * Real.exp E)
  have hH2 : InformationTheory.hellingerIntegral 2 (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) =
      ENNReal.ofReal ((v₂ : ℝ) / Real.sqrt ((v₁ : ℝ) * d) * Real.exp E) := by
    rw [hellingerIntegral_two_gaussianReal m₁ m₂ hv₁ hv₂]
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_pos
      (Filter.Eventually.of_forall fun x ↦ by positivity)]
    congr 1
    rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-b * y ^ 2)) c,
      integral_gaussian]
    have hpref : A * Real.sqrt (Real.pi / b) = (v₂ : ℝ) / Real.sqrt ((v₁ : ℝ) * d) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ A * Real.sqrt (Real.pi / b)),
        ← Real.sqrt_sq (by positivity : 0 ≤ (v₂ : ℝ) / Real.sqrt ((v₁ : ℝ) * d))]
      congr 1
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        div_pow, Real.sq_sqrt (by positivity)]
      simp only [b]
      field_simp [ne_of_gt hv1_pos, ne_of_gt hv2_pos, ne_of_gt hd_pos, ne_of_gt hpi_pos]
    calc
      A * Real.exp E * Real.sqrt (Real.pi / b) = (A * Real.sqrt (Real.pi / b)) * Real.exp E := by
        ring
      _ = (v₂ : ℝ) / Real.sqrt ((v₁ : ℝ) * d) * Real.exp E := by rw [hpref]
  have hadd := chiSqDivMeasure_add_one_eq_hellingerIntegral_two
    (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)
  rw [hH2] at hadd
  have hone_le : (1 : ℝ) ≤ (v₂ : ℝ) / Real.sqrt ((v₁ : ℝ) * d) * Real.exp E := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((v₂ : ℝ) / Real.sqrt ((v₁ : ℝ) * d) * Real.exp E) := by
      rw [← hadd]; exact le_add_self
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have hchi_eq : chiSqDivMeasure (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) + 1 =
      ENNReal.ofReal ((v₂ : ℝ) / Real.sqrt ((v₁ : ℝ) * d) * Real.exp E - 1) + 1 := by
    rw [hadd, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hone_le) zero_le_one,
      sub_add_cancel]
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp hchi_eq

/-- Closed-form Pearson `χ²`-divergence of two equal-variance Gaussian measures. -/
theorem chiSqDivMeasure_gaussianReal_same_var (m₁ m₂ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    chiSqDivMeasure (gaussianReal m₁ v) (gaussianReal m₂ v) =
      ENNReal.ofReal (Real.exp ((m₁ - m₂) ^ 2 / (v : ℝ)) - 1) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  rw [chiSqDivMeasure_gaussianReal m₁ m₂ hv hv (by linarith)]
  congr 1
  rw [show 2 * (v : ℝ) - (v : ℝ) = (v : ℝ) by ring, Real.sqrt_mul_self (le_of_lt hv_pos),
    div_self (ne_of_gt hv_pos), one_mul]

/-- Sharp threshold: the Pearson `χ²`-divergence of two Gaussian measures is `⊤` whenever
`2 v₂ ≤ v₁`. -/
theorem chiSqDivMeasure_gaussianReal_eq_top_of_ge (m₁ m₂ : ℝ) {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hv : 2 * (v₂ : ℝ) ≤ (v₁ : ℝ)) :
    chiSqDivMeasure (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) = ⊤ := by
  have hv1_pos : (0 : ℝ) < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv2_pos : (0 : ℝ) < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  set Q : ℝ := ((v₁ : ℝ) - 2 * (v₂ : ℝ)) / (2 * (v₁ : ℝ) * (v₂ : ℝ))
  set L : ℝ := 2 * m₁ / (v₁ : ℝ) - m₂ / (v₂ : ℝ)
  set K : ℝ := m₂ ^ 2 / (2 * (v₂ : ℝ)) - m₁ ^ 2 / (v₁ : ℝ)
  set A : ℝ := Real.sqrt (2 * Real.pi * (v₂ : ℝ)) / (2 * Real.pi * (v₁ : ℝ))
  have hQ_nn : 0 ≤ Q := div_nonneg (sub_nonneg.mpr hv) (by positivity)
  have hA_pos : 0 < A := by positivity
  have hpt : ∀ x : ℝ,
      gaussianPDFReal m₁ v₁ x ^ 2 / gaussianPDFReal m₂ v₂ x =
        A * Real.exp (Q * x ^ 2 + L * x + K) := by
    intro x
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    have hsq1 : ((Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹) ^ 2 = (2 * Real.pi * (v₁ : ℝ))⁻¹ := by
      rw [inv_pow, Real.sq_sqrt (by positivity)]
    have hexp_alg :
        2 * (-(x - m₁) ^ 2 / (2 * (v₁ : ℝ))) - -(x - m₂) ^ 2 / (2 * (v₂ : ℝ)) =
          Q * x ^ 2 + L * x + K := by
      simp only [Q, L, K]; field_simp [ne_of_gt hv1_pos, ne_of_gt hv2_pos]; ring
    rw [mul_pow, hsq1, ← Real.exp_natCast_mul]
    push_cast
    rw [mul_div_mul_comm, ← Real.exp_sub, hexp_alg]
    simp only [A]; field_simp [ne_of_gt hv1_pos, ne_of_gt hpi_pos]
  set c₀ : ℝ := A * Real.exp K
  have hc0_pos : 0 < c₀ := mul_pos hA_pos (Real.exp_pos K)
  have hray : ∀ (s : Set ℝ), MeasurableSet s → volume s = ⊤ →
      (∀ x ∈ s, 0 ≤ L * x) →
      ∫⁻ x : ℝ, ENNReal.ofReal (gaussianPDFReal m₁ v₁ x ^ 2 / gaussianPDFReal m₂ v₂ x) = ⊤ := by
    intro s hs hvol hLx
    have hle : ENNReal.ofReal c₀ * volume s ≤
        ∫⁻ x : ℝ, ENNReal.ofReal (gaussianPDFReal m₁ v₁ x ^ 2 / gaussianPDFReal m₂ v₂ x) := by
      calc
        ENNReal.ofReal c₀ * volume s = ∫⁻ _ in s, ENNReal.ofReal c₀ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ x in s, ENNReal.ofReal (gaussianPDFReal m₁ v₁ x ^ 2 / gaussianPDFReal m₂ v₂ x) := by
              refine setLIntegral_mono' hs fun x hx ↦ ?_
              rw [hpt x]
              refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
                (le_of_lt hA_pos))
              nlinarith [mul_nonneg hQ_nn (sq_nonneg x), hLx x hx]
        _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (gaussianPDFReal m₁ v₁ x ^ 2 / gaussianPDFReal m₂ v₂ x) :=
              setLIntegral_le_lintegral _ _
    rw [hvol, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc0_pos).ne'] at hle
    exact top_unique hle
  have hH2_top :
      InformationTheory.hellingerIntegral 2 (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) = ⊤ := by
    rw [hellingerIntegral_two_gaussianReal m₁ m₂ hv₁ hv₂]
    by_cases hL : 0 ≤ L
    · exact hray (Set.Ioi 0) measurableSet_Ioi Real.volume_Ioi fun x hx ↦
        mul_nonneg hL (le_of_lt hx)
    · push Not at hL
      exact hray (Set.Iio 0) measurableSet_Iio Real.volume_Iio fun x hx ↦
        mul_nonneg_of_nonpos_of_nonpos (le_of_lt hL) (le_of_lt hx)
  have hadd := chiSqDivMeasure_add_one_eq_hellingerIntegral_two
    (gaussianReal m₁ v₁) (gaussianReal m₂ v₂)
  rw [hH2_top] at hadd
  by_contra hne
  exact ENNReal.add_ne_top.mpr ⟨hne, ENNReal.one_ne_top⟩ hadd

/-- Non-vacuity witness showing concrete positive finite Gaussian Hellinger and `χ²` values
alongside the sharp `2 v₂ ≤ v₁` infinite `χ²`-divergence threshold. -/
theorem exists_gaussian_hellinger_chiSq_witness :
    ∃ (m₁ m₂ : ℝ) (v₁ v₂ v₃ : ℝ≥0),
      v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ v₃ ≠ 0 ∧
      0 < hellingerAffinity (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ∧
      hellingerAffinity (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) < 1 ∧
      0 < hellingerSqUnit (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ∧
      0 < chiSqDivMeasure (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) ∧
      chiSqDivMeasure (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) < ⊤ ∧
      chiSqDivMeasure (gaussianReal m₁ v₃) (gaussianReal m₂ v₂) = ⊤ := by
  refine ⟨0, 1, 1, 1, 2, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hellingerAffinity_gaussianReal_same_var (0 : ℝ) 1 (v := (1 : ℝ≥0)) (by norm_num)]
    exact Real.exp_pos _
  · rw [hellingerAffinity_gaussianReal_same_var (0 : ℝ) 1 (v := (1 : ℝ≥0)) (by norm_num),
      Real.exp_lt_one_iff]
    norm_num
  · rw [hellingerSqUnit_gaussianReal_same_var (0 : ℝ) 1 (v := (1 : ℝ≥0)) (by norm_num)]
    have hlt : Real.exp (-(((0 : ℝ) - 1) ^ 2 / (8 * ((1 : ℝ≥0) : ℝ)))) < 1 := by
      rw [Real.exp_lt_one_iff]; norm_num
    linarith
  · rw [chiSqDivMeasure_gaussianReal_same_var (0 : ℝ) 1 (v := (1 : ℝ≥0)) (by norm_num),
      ENNReal.ofReal_pos]
    have hgt : (1 : ℝ) < Real.exp (((0 : ℝ) - 1) ^ 2 / ((1 : ℝ≥0) : ℝ)) := by
      rw [Real.one_lt_exp_iff]; norm_num
    linarith
  · rw [chiSqDivMeasure_gaussianReal_same_var (0 : ℝ) 1 (v := (1 : ℝ≥0)) (by norm_num)]
    exact ENNReal.ofReal_lt_top
  · exact chiSqDivMeasure_gaussianReal_eq_top_of_ge (0 : ℝ) 1 (v₁ := (2 : ℝ≥0)) (v₂ := (1 : ℝ≥0))
      (by norm_num) (by norm_num) (by norm_num)

end BernoulliAndGaussian

end InformationTheory.UnifiedDiv

end
