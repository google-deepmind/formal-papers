module

public import PaperLib.Probability.Coupling.StochasticOrder
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.MeasureTheory.Measure.Weighted

import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# One-Dimensional Natural Exponential Families, MLRP, and Conjugate Updating

This module develops the measure-theoretic foundations for one-dimensional natural (linear)
exponential families, monotone likelihood-ratio dominance (`IsLikelihoodRatioDominated`) and its
implication to first-order stochastic dominance (`IsStochasticallyDominated`), general conjugate
prior updating via likelihood-weighted measures (`MeasureTheory.Measure.weighted`), and the
geometric–beta conjugacy correspondence including the exact Jacobian change of variables between
the natural-parameter prior on `(-∞, 0)` and `betaMeasure`.

## Main declarations

* `ProbabilityTheory.natExpFamilyDensity`, `ProbabilityTheory.natExpFamilyMeasure`: density and
  `withDensity` measure of a one-parameter natural exponential family.
* `ProbabilityTheory.isLikelihoodRatioDominated_natExpFamilyDensity`,
  `ProbabilityTheory.isLikelihoodRatioDominated_natExpFamilyDensity_real`,
  `ProbabilityTheory.isLikelihoodRatioDominated_natExpFamilyDensity_nat`,
  `ProbabilityTheory.isStochasticallyDominated_natExpFamilyMeasure_real`,
  `ProbabilityTheory.isStochasticallyDominated_map_natCast_natExpFamilyMeasure_nat`: MLRP and
  first-order stochastic dominance for natural exponential families on ordered spaces, `ℝ`, and `ℕ`.
* `ProbabilityTheory.natExpFamilyConjugateFactor`,
  `ProbabilityTheory.prod_natExpFamilyDensity_mul_conjugateFactor`,
  `ProbabilityTheory.natExpFamilyPosterior_weighted`,
  `ProbabilityTheory.natExpFamilyPosterior_weighted_eq_withDensity`: general conjugate prior
  factorization and likelihood-weighted posterior measure updating.
* `ProbabilityTheory.geomNatParam`, `ProbabilityTheory.geomLogPartition`,
  `ProbabilityTheory.geometricMeasure_real_singleton_eq_natExpFamily`,
  `ProbabilityTheory.natExpFamilyMeasure_geomNatParam_eq_geometricMeasure`: natural exponential
  family parameterization of `geometricMeasure`.
* `ProbabilityTheory.weighted_betaMeasure_pow_mul_one_sub_pow`,
  `ProbabilityTheory.weighted_betaMeasure_geometric`,
  `ProbabilityTheory.integral_id_betaMeasure_add`,
  `ProbabilityTheory.geomExpFamilyPriorDensity`,
  `ProbabilityTheory.map_withDensity_geomExpFamilyPriorDensity_eq_betaMeasure`,
  `ProbabilityTheory.integral_one_sub_exp_geomExpFamilyPriorDensity`: beta–geometric likelihood
  updating and the Jacobian bridge between natural-parameter priors on `(-∞, 0)` and
  `betaMeasure`.

## References

* Peter Verleijsdonk, Collin Drent, Stella Kapodistria, Willem van Jaarsveld, *Maintenance
  Optimization for Asset Networks with Unknown Degradation Parameters*, arXiv:2410.18246 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### One-Dimensional Natural Exponential Family Densities and Measures -/

section NaturalExpFamily

/-- Density of a one-parameter natural exponential family with base carrier function `h`,
sufficient statistic `T`, log-partition function `A`, and natural parameter `ϕ`:
`h x * Real.exp (ϕ * T x - A ϕ)`. -/
noncomputable def natExpFamilyDensity {α : Type*} (h T : α → ℝ) (A : ℝ → ℝ) (ϕ : ℝ)
    (x : α) : ℝ :=
  h x * Real.exp (ϕ * T x - A ϕ)

/-- Definitional function equality for `natExpFamilyDensity`. -/
theorem natExpFamilyDensity_def {α : Type*} (h T : α → ℝ) (A : ℝ → ℝ) (ϕ : ℝ) :
    natExpFamilyDensity h T A ϕ = fun x ↦ h x * Real.exp (ϕ * T x - A ϕ) := by rfl

/-- Pointwise evaluation of `natExpFamilyDensity`. -/
@[simp, grind =]
theorem natExpFamilyDensity_apply {α : Type*} (h T : α → ℝ) (A : ℝ → ℝ) (ϕ : ℝ) (x : α) :
    natExpFamilyDensity h T A ϕ x = h x * Real.exp (ϕ * T x - A ϕ) := by rfl

/-- Nonnegativity of `natExpFamilyDensity` when the base factor `h x` is nonnegative. -/
theorem natExpFamilyDensity_nonneg {α : Type*} {h : α → ℝ} (T : α → ℝ) (A : ℝ → ℝ) (ϕ : ℝ)
    {x : α} (hx : 0 ≤ h x) : 0 ≤ natExpFamilyDensity h T A ϕ x :=
  mul_nonneg hx (Real.exp_pos _).le

/-- Strict positivity of `natExpFamilyDensity` when the base factor `h x` is positive. -/
theorem natExpFamilyDensity_pos {α : Type*} {h : α → ℝ} (T : α → ℝ) (A : ℝ → ℝ) (ϕ : ℝ)
    {x : α} (hx : 0 < h x) : 0 < natExpFamilyDensity h T A ϕ x :=
  mul_pos hx (Real.exp_pos _)

/-- Measurability of `natExpFamilyDensity` in the sample variable when `h` and `T` are
measurable. -/
@[fun_prop]
theorem measurable_natExpFamilyDensity {α : Type*} [MeasurableSpace α] {h T : α → ℝ}
    (hh : Measurable h) (hT : Measurable T) (A : ℝ → ℝ) (ϕ : ℝ) :
    Measurable (natExpFamilyDensity h T A ϕ) :=
  hh.mul (Real.measurable_exp.comp ((measurable_const.mul hT).sub measurable_const))

/-- Measurability of `natExpFamilyDensity` in the natural parameter `ϕ` when `A` is
measurable. -/
@[fun_prop]
theorem measurable_natExpFamilyDensity_param {α : Type*} (h T : α → ℝ) {A : ℝ → ℝ}
    (hA : Measurable A) (x : α) : Measurable (fun ϕ ↦ natExpFamilyDensity h T A ϕ x) :=
  measurable_const.mul (Real.measurable_exp.comp ((measurable_id.mul measurable_const).sub hA))

/-- Measure on `α` induced by weighting a reference measure `ρ` by `natExpFamilyDensity`. -/
noncomputable def natExpFamilyMeasure {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    (h T : α → ℝ) (A : ℝ → ℝ) (ϕ : ℝ) : Measure α :=
  ρ.withDensity (fun x ↦ ENNReal.ofReal (natExpFamilyDensity h T A ϕ x))

/-- Definitional equality for `natExpFamilyMeasure`. -/
theorem natExpFamilyMeasure_def {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    (h T : α → ℝ) (A : ℝ → ℝ) (ϕ : ℝ) :
    natExpFamilyMeasure ρ h T A ϕ =
      ρ.withDensity (fun x ↦ ENNReal.ofReal (natExpFamilyDensity h T A ϕ x)) := by rfl

/-- Set measure formula for `natExpFamilyMeasure`. -/
theorem natExpFamilyMeasure_apply {α : Type*} [MeasurableSpace α] (ρ : Measure α)
    (h T : α → ℝ) (A : ℝ → ℝ) (ϕ : ℝ) {s : Set α} (hs : MeasurableSet s) :
    natExpFamilyMeasure ρ h T A ϕ s =
      ∫⁻ x in s, ENNReal.ofReal (natExpFamilyDensity h T A ϕ x) ∂ρ :=
  withDensity_apply _ hs

/-- Singleton `ℝ≥0∞`-mass of `natExpFamilyMeasure` with respect to counting measure on `ℕ`. -/
theorem natExpFamilyMeasure_count_singleton (h T : ℕ → ℝ) (A : ℝ → ℝ) (ϕ : ℝ) (k : ℕ) :
    natExpFamilyMeasure Measure.count h T A ϕ {k} =
      ENNReal.ofReal (natExpFamilyDensity h T A ϕ k) := by
  rw [natExpFamilyMeasure_apply _ _ _ _ _ (measurableSet_singleton k),
    Measure.restrict_singleton, Measure.count_singleton, one_smul,
    lintegral_dirac' _ (measurable_of_countable _)]

/-- Singleton real mass of `natExpFamilyMeasure` with respect to counting measure on `ℕ` when
`0 ≤ h k`. -/
theorem natExpFamilyMeasure_count_real_singleton {h : ℕ → ℝ} (T : ℕ → ℝ) (A : ℝ → ℝ) (ϕ : ℝ)
    {k : ℕ} (hk : 0 ≤ h k) :
    (natExpFamilyMeasure Measure.count h T A ϕ).real {k} = natExpFamilyDensity h T A ϕ k := by
  rw [measureReal_def, natExpFamilyMeasure_count_singleton,
    ENNReal.toReal_ofReal (natExpFamilyDensity_nonneg T A ϕ hk)]

/-- Counting-measure `natExpFamilyMeasure` on `ℕ` is a probability measure whenever `h ≥ 0` and
the density sums to `1`. -/
theorem isProbabilityMeasure_natExpFamilyMeasure_count {h : ℕ → ℝ} (hh : ∀ k, 0 ≤ h k)
    (T : ℕ → ℝ) (A : ℝ → ℝ) (ϕ : ℝ) (hsum : HasSum (natExpFamilyDensity h T A ϕ) 1) :
    IsProbabilityMeasure (natExpFamilyMeasure Measure.count h T A ϕ) where
  measure_univ := by
    rw [natExpFamilyMeasure_apply _ _ _ _ _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_count, ← ENNReal.ofReal_one, ← hsum.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun k ↦ natExpFamilyDensity_nonneg T A ϕ (hh k)) hsum.summable]

end NaturalExpFamily

/-! ### Monotone Likelihood Ratio Property and Stochastic Dominance -/

section MLRPAndStochasticOrder

/-- General monotone likelihood-ratio dominance for one-parameter natural exponential families:
when `h ≥ 0` and `T` is monotone on a preorder `α`, `ϕ₁ ≤ ϕ₂` implies
`IsLikelihoodRatioDominated (natExpFamilyDensity h T A ϕ₁) (natExpFamilyDensity h T A ϕ₂)`. -/
theorem isLikelihoodRatioDominated_natExpFamilyDensity {α : Type*} [Preorder α]
    {h T : α → ℝ} (hh : ∀ x, 0 ≤ h x) (hT : Monotone T) (A : ℝ → ℝ) {ϕ₁ ϕ₂ : ℝ}
    (hϕ : ϕ₁ ≤ ϕ₂) :
    IsLikelihoodRatioDominated (natExpFamilyDensity h T A ϕ₁)
      (natExpFamilyDensity h T A ϕ₂) := by
  refine isLikelihoodRatioDominated_iff.2
    ⟨fun x ↦ natExpFamilyDensity_nonneg T A ϕ₁ (hh x),
     fun x ↦ natExpFamilyDensity_nonneg T A ϕ₂ (hh x), fun x y hxy ↦ ?_⟩
  simp only [natExpFamilyDensity_apply]
  have hexp :
      Real.exp (ϕ₁ * T y - A ϕ₁) * Real.exp (ϕ₂ * T x - A ϕ₂) ≤
        Real.exp (ϕ₁ * T x - A ϕ₁) * Real.exp (ϕ₂ * T y - A ϕ₂) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hdiff : 0 ≤ (ϕ₂ - ϕ₁) * (T y - T x) :=
      mul_nonneg (sub_nonneg.2 hϕ) (sub_nonneg.2 (hT hxy))
    linarith
  calc
    h y * Real.exp (ϕ₁ * T y - A ϕ₁) * (h x * Real.exp (ϕ₂ * T x - A ϕ₂)) =
        (h x * h y) * (Real.exp (ϕ₁ * T y - A ϕ₁) * Real.exp (ϕ₂ * T x - A ϕ₂)) := by ring
    _ ≤ (h x * h y) * (Real.exp (ϕ₁ * T x - A ϕ₁) * Real.exp (ϕ₂ * T y - A ϕ₂)) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg (hh x) (hh y))
    _ = h x * Real.exp (ϕ₁ * T x - A ϕ₁) * (h y * Real.exp (ϕ₂ * T y - A ϕ₂)) := by ring

/-- Monotone likelihood-ratio dominance on `ℝ` with linear sufficient statistic `T = id`. -/
theorem isLikelihoodRatioDominated_natExpFamilyDensity_real {h : ℝ → ℝ} (hh : ∀ x, 0 ≤ h x)
    (A : ℝ → ℝ) {ϕ₁ ϕ₂ : ℝ} (hϕ : ϕ₁ ≤ ϕ₂) :
    IsLikelihoodRatioDominated (natExpFamilyDensity h id A ϕ₁)
      (natExpFamilyDensity h id A ϕ₂) :=
  isLikelihoodRatioDominated_natExpFamilyDensity hh monotone_id A hϕ

/-- Monotone likelihood-ratio dominance on `ℕ` with linear sufficient statistic `T = Nat.cast`. -/
theorem isLikelihoodRatioDominated_natExpFamilyDensity_nat {h : ℕ → ℝ} (hh : ∀ k, 0 ≤ h k)
    (A : ℝ → ℝ) {ϕ₁ ϕ₂ : ℝ} (hϕ : ϕ₁ ≤ ϕ₂) :
    IsLikelihoodRatioDominated (natExpFamilyDensity h Nat.cast A ϕ₁)
      (natExpFamilyDensity h Nat.cast A ϕ₂) :=
  isLikelihoodRatioDominated_natExpFamilyDensity hh Nat.mono_cast A hϕ

/-- First-order stochastic dominance for finite equal-mass natural exponential family measures on a
linearly ordered measurable space with monotone measurable sufficient statistic `T`. -/
theorem isStochasticallyDominated_natExpFamilyMeasure_of_univ_eq {α : Type*} [MeasurableSpace α]
    [LinearOrder α] (ρ : Measure α) {h T : α → ℝ} (hh : ∀ x, 0 ≤ h x) (hh_meas : Measurable h)
    (hT : Monotone T) (hT_meas : Measurable T) (A : ℝ → ℝ) {ϕ₁ ϕ₂ : ℝ} (hϕ : ϕ₁ ≤ ϕ₂)
    [hm : IsFiniteMeasure (natExpFamilyMeasure ρ h T A ϕ₁)]
    (hmass : natExpFamilyMeasure ρ h T A ϕ₁ univ = natExpFamilyMeasure ρ h T A ϕ₂ univ) :
    IsStochasticallyDominated (natExpFamilyMeasure ρ h T A ϕ₁)
      (natExpFamilyMeasure ρ h T A ϕ₂) := by
  let _ : IsFiniteMeasure
      (ρ.withDensity fun x ↦ ENNReal.ofReal (natExpFamilyDensity h T A ϕ₁ x)) :=
    natExpFamilyMeasure_def ρ h T A ϕ₁ ▸ hm
  have hlr := isLikelihoodRatioDominated_natExpFamilyDensity hh hT A hϕ
  exact hlr.isStochasticallyDominated_withDensity
    (measurable_natExpFamilyDensity hh_meas hT_meas A ϕ₁)
    (measurable_natExpFamilyDensity hh_meas hT_meas A ϕ₂) hmass

/-- First-order stochastic dominance for natural exponential family probability measures on a
linearly ordered measurable space with monotone measurable sufficient statistic `T`. -/
theorem isStochasticallyDominated_natExpFamilyMeasure {α : Type*} [MeasurableSpace α]
    [LinearOrder α] (ρ : Measure α) {h T : α → ℝ} (hh : ∀ x, 0 ≤ h x) (hh_meas : Measurable h)
    (hT : Monotone T) (hT_meas : Measurable T) (A : ℝ → ℝ) {ϕ₁ ϕ₂ : ℝ} (hϕ : ϕ₁ ≤ ϕ₂)
    [IsProbabilityMeasure (natExpFamilyMeasure ρ h T A ϕ₁)]
    [IsProbabilityMeasure (natExpFamilyMeasure ρ h T A ϕ₂)] :
    IsStochasticallyDominated (natExpFamilyMeasure ρ h T A ϕ₁)
      (natExpFamilyMeasure ρ h T A ϕ₂) :=
  isStochasticallyDominated_natExpFamilyMeasure_of_univ_eq ρ hh hh_meas hT hT_meas A hϕ
    (by rw [measure_univ, measure_univ])

/-- First-order stochastic dominance on `ℝ` for finite equal-mass linear natural exponential family
measures (`T = id`). -/
theorem isStochasticallyDominated_natExpFamilyMeasure_real_of_univ_eq (ρ : Measure ℝ)
    {h : ℝ → ℝ} (hh : ∀ x, 0 ≤ h x) (hh_meas : Measurable h) (A : ℝ → ℝ) {ϕ₁ ϕ₂ : ℝ}
    (hϕ : ϕ₁ ≤ ϕ₂) [IsFiniteMeasure (natExpFamilyMeasure ρ h id A ϕ₁)]
    (hmass : natExpFamilyMeasure ρ h id A ϕ₁ univ = natExpFamilyMeasure ρ h id A ϕ₂ univ) :
    IsStochasticallyDominated (natExpFamilyMeasure ρ h id A ϕ₁)
      (natExpFamilyMeasure ρ h id A ϕ₂) :=
  isStochasticallyDominated_natExpFamilyMeasure_of_univ_eq ρ hh hh_meas monotone_id measurable_id A
    hϕ hmass

/-- First-order stochastic dominance on `ℝ` for linear natural exponential family probability
measures (`T = id`). -/
theorem isStochasticallyDominated_natExpFamilyMeasure_real (ρ : Measure ℝ) {h : ℝ → ℝ}
    (hh : ∀ x, 0 ≤ h x) (hh_meas : Measurable h) (A : ℝ → ℝ) {ϕ₁ ϕ₂ : ℝ} (hϕ : ϕ₁ ≤ ϕ₂)
    [IsProbabilityMeasure (natExpFamilyMeasure ρ h id A ϕ₁)]
    [IsProbabilityMeasure (natExpFamilyMeasure ρ h id A ϕ₂)] :
    IsStochasticallyDominated (natExpFamilyMeasure ρ h id A ϕ₁)
      (natExpFamilyMeasure ρ h id A ϕ₂) :=
  isStochasticallyDominated_natExpFamilyMeasure_real_of_univ_eq ρ hh hh_meas A hϕ
    (by rw [measure_univ, measure_univ])

/-- First-order stochastic dominance on `ℕ` for counting-measure natural exponential family
probability laws (`T = Nat.cast`) when both densities sum to `1`. -/
theorem isStochasticallyDominated_natExpFamilyMeasure_nat {h : ℕ → ℝ} (hh : ∀ k, 0 ≤ h k)
    (A : ℝ → ℝ) {ϕ₁ ϕ₂ : ℝ} (hϕ : ϕ₁ ≤ ϕ₂)
    (hp₁ : HasSum (natExpFamilyDensity h Nat.cast A ϕ₁) 1)
    (hp₂ : HasSum (natExpFamilyDensity h Nat.cast A ϕ₂) 1) :
    IsStochasticallyDominated (natExpFamilyMeasure Measure.count h Nat.cast A ϕ₁)
      (natExpFamilyMeasure Measure.count h Nat.cast A ϕ₂) := by
  let _ := isProbabilityMeasure_natExpFamilyMeasure_count hh Nat.cast A ϕ₁ hp₁
  let _ := isProbabilityMeasure_natExpFamilyMeasure_count hh Nat.cast A ϕ₂ hp₂
  exact isStochasticallyDominated_natExpFamilyMeasure Measure.count hh Measurable.of_discrete
    Nat.mono_cast Measurable.of_discrete A hϕ

/-- First-order stochastic dominance on `ℝ` for the `Nat.cast` pushforwards of counting-measure
natural exponential family probability laws on `ℕ` (`T = Nat.cast`) when both densities sum to
`1`. -/
theorem isStochasticallyDominated_map_natCast_natExpFamilyMeasure_nat {h : ℕ → ℝ}
    (hh : ∀ k, 0 ≤ h k) (A : ℝ → ℝ) {ϕ₁ ϕ₂ : ℝ} (hϕ : ϕ₁ ≤ ϕ₂)
    (hp₁ : HasSum (natExpFamilyDensity h Nat.cast A ϕ₁) 1)
    (hp₂ : HasSum (natExpFamilyDensity h Nat.cast A ϕ₂) 1) :
    IsStochasticallyDominated
      ((natExpFamilyMeasure Measure.count h Nat.cast A ϕ₁).map (Nat.cast : ℕ → ℝ))
      ((natExpFamilyMeasure Measure.count h Nat.cast A ϕ₂).map (Nat.cast : ℕ → ℝ)) :=
  isStochasticallyDominated_map_cast_of_pmf_lr hp₁ hp₂
    (isLikelihoodRatioDominated_natExpFamilyDensity_nat hh A hϕ)

/-- Dual monotone likelihood-ratio dominance for one-parameter natural exponential families:
when `h ≥ 0` and `T` is antitone on a preorder `α`, `ϕ₁ ≤ ϕ₂` implies
`IsLikelihoodRatioDominated (natExpFamilyDensity h T A ϕ₂) (natExpFamilyDensity h T A ϕ₁)`. -/
theorem isLikelihoodRatioDominated_natExpFamilyDensity_antitone {α : Type*} [Preorder α]
    {h T : α → ℝ} (hh : ∀ x, 0 ≤ h x) (hT : Antitone T) (A : ℝ → ℝ) {ϕ₁ ϕ₂ : ℝ}
    (hϕ : ϕ₁ ≤ ϕ₂) :
    IsLikelihoodRatioDominated (natExpFamilyDensity h T A ϕ₂)
      (natExpFamilyDensity h T A ϕ₁) := by
  refine isLikelihoodRatioDominated_iff.2
    ⟨fun x ↦ natExpFamilyDensity_nonneg T A ϕ₂ (hh x),
     fun x ↦ natExpFamilyDensity_nonneg T A ϕ₁ (hh x), fun x y hxy ↦ ?_⟩
  simp only [natExpFamilyDensity_apply]
  have hexp :
      Real.exp (ϕ₂ * T y - A ϕ₂) * Real.exp (ϕ₁ * T x - A ϕ₁) ≤
        Real.exp (ϕ₂ * T x - A ϕ₂) * Real.exp (ϕ₁ * T y - A ϕ₁) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hdiff : 0 ≤ (ϕ₂ - ϕ₁) * (T x - T y) :=
      mul_nonneg (sub_nonneg.2 hϕ) (sub_nonneg.2 (hT hxy))
    linarith
  calc
    h y * Real.exp (ϕ₂ * T y - A ϕ₂) * (h x * Real.exp (ϕ₁ * T x - A ϕ₁)) =
        (h x * h y) * (Real.exp (ϕ₂ * T y - A ϕ₂) * Real.exp (ϕ₁ * T x - A ϕ₁)) := by ring
    _ ≤ (h x * h y) * (Real.exp (ϕ₂ * T x - A ϕ₂) * Real.exp (ϕ₁ * T y - A ϕ₁)) :=
        mul_le_mul_of_nonneg_left hexp (mul_nonneg (hh x) (hh y))
    _ = h x * Real.exp (ϕ₂ * T x - A ϕ₂) * (h y * Real.exp (ϕ₁ * T y - A ϕ₁)) := by ring

/-- Dual first-order stochastic dominance for finite equal-mass natural exponential family
measures on a linearly ordered measurable space with antitone measurable sufficient statistic
`T`: `ϕ₁ ≤ ϕ₂` implies `natExpFamilyMeasure ρ h T A ϕ₂ ≤_st natExpFamilyMeasure ρ h T A ϕ₁`. -/
theorem isStochasticallyDominated_natExpFamilyMeasure_of_univ_eq_antitone {α : Type*}
    [MeasurableSpace α] [LinearOrder α] (ρ : Measure α) {h T : α → ℝ} (hh : ∀ x, 0 ≤ h x)
    (hh_meas : Measurable h) (hT : Antitone T) (hT_meas : Measurable T) (A : ℝ → ℝ)
    {ϕ₁ ϕ₂ : ℝ} (hϕ : ϕ₁ ≤ ϕ₂) [hm : IsFiniteMeasure (natExpFamilyMeasure ρ h T A ϕ₂)]
    (hmass : natExpFamilyMeasure ρ h T A ϕ₂ univ = natExpFamilyMeasure ρ h T A ϕ₁ univ) :
    IsStochasticallyDominated (natExpFamilyMeasure ρ h T A ϕ₂)
      (natExpFamilyMeasure ρ h T A ϕ₁) := by
  let _ : IsFiniteMeasure
      (ρ.withDensity fun x ↦ ENNReal.ofReal (natExpFamilyDensity h T A ϕ₂ x)) :=
    natExpFamilyMeasure_def ρ h T A ϕ₂ ▸ hm
  have hlr := isLikelihoodRatioDominated_natExpFamilyDensity_antitone hh hT A hϕ
  exact hlr.isStochasticallyDominated_withDensity
    (measurable_natExpFamilyDensity hh_meas hT_meas A ϕ₂)
    (measurable_natExpFamilyDensity hh_meas hT_meas A ϕ₁) hmass

/-- Dual first-order stochastic dominance for natural exponential family probability measures on
a linearly ordered measurable space with antitone measurable sufficient statistic `T`. -/
theorem isStochasticallyDominated_natExpFamilyMeasure_antitone {α : Type*} [MeasurableSpace α]
    [LinearOrder α] (ρ : Measure α) {h T : α → ℝ} (hh : ∀ x, 0 ≤ h x) (hh_meas : Measurable h)
    (hT : Antitone T) (hT_meas : Measurable T) (A : ℝ → ℝ) {ϕ₁ ϕ₂ : ℝ} (hϕ : ϕ₁ ≤ ϕ₂)
    [IsProbabilityMeasure (natExpFamilyMeasure ρ h T A ϕ₁)]
    [IsProbabilityMeasure (natExpFamilyMeasure ρ h T A ϕ₂)] :
    IsStochasticallyDominated (natExpFamilyMeasure ρ h T A ϕ₂)
      (natExpFamilyMeasure ρ h T A ϕ₁) :=
  isStochasticallyDominated_natExpFamilyMeasure_of_univ_eq_antitone ρ hh hh_meas hT hT_meas A hϕ
    (by rw [measure_univ, measure_univ])

end MLRPAndStochasticOrder

/-! ### General Conjugate Prior Updating for Natural Exponential Families -/

section ConjugatePrior

/-- Unnormalized conjugate prior kernel factor `Real.exp (a * ϕ - b * A ϕ)` for a
one-parameter natural exponential family with log-partition function `A`. -/
noncomputable def natExpFamilyConjugateFactor (A : ℝ → ℝ) (a b ϕ : ℝ) : ℝ :=
  Real.exp (a * ϕ - b * A ϕ)

/-- Definitional function equality for `natExpFamilyConjugateFactor`. -/
theorem natExpFamilyConjugateFactor_def (A : ℝ → ℝ) (a b : ℝ) :
    natExpFamilyConjugateFactor A a b = fun ϕ ↦ Real.exp (a * ϕ - b * A ϕ) := by rfl

/-- Pointwise evaluation of `natExpFamilyConjugateFactor`. -/
@[simp, grind =]
theorem natExpFamilyConjugateFactor_apply (A : ℝ → ℝ) (a b ϕ : ℝ) :
    natExpFamilyConjugateFactor A a b ϕ = Real.exp (a * ϕ - b * A ϕ) := by rfl

/-- Strict positivity of `natExpFamilyConjugateFactor`. -/
theorem natExpFamilyConjugateFactor_pos (A : ℝ → ℝ) (a b ϕ : ℝ) :
    0 < natExpFamilyConjugateFactor A a b ϕ :=
  Real.exp_pos _

/-- Nonnegativity of `natExpFamilyConjugateFactor`. -/
theorem natExpFamilyConjugateFactor_nonneg (A : ℝ → ℝ) (a b ϕ : ℝ) :
    0 ≤ natExpFamilyConjugateFactor A a b ϕ :=
  (natExpFamilyConjugateFactor_pos A a b ϕ).le

/-- Measurability of `natExpFamilyConjugateFactor` when `A` is measurable. -/
@[fun_prop]
theorem measurable_natExpFamilyConjugateFactor {A : ℝ → ℝ} (hA : Measurable A) (a b : ℝ) :
    Measurable (natExpFamilyConjugateFactor A a b) :=
  Real.measurable_exp.comp ((measurable_const.mul measurable_id).sub (measurable_const.mul hA))

/-- Algebraic conjugate factorization of `n` i.i.d. exponential-family observations against a
conjugate prior factor: the product updates hyperparameters `(a, b)` to
`(a + ∑ i, T (x i), b + n)`. -/
theorem prod_natExpFamilyDensity_mul_conjugateFactor {α : Type*} (h T : α → ℝ) (A : ℝ → ℝ)
    (a b ϕ : ℝ) {n : ℕ} (x : Fin n → α) :
    (∏ i : Fin n, natExpFamilyDensity h T A ϕ (x i)) *
        natExpFamilyConjugateFactor A a b ϕ =
      (∏ i : Fin n, h (x i)) *
        natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ := by
  simp only [natExpFamilyDensity_apply, natExpFamilyConjugateFactor_apply,
    Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

private lemma withDensity_mul_prod_natExpFamily_eq_smul {α : Type*} (ν : Measure ℝ)
    {g₀ : ℝ → ℝ} (h T : α → ℝ) {A : ℝ → ℝ} (a b : ℝ) {n : ℕ} (x : Fin n → α)
    (hg₀_nonneg : ∀ ϕ, 0 ≤ g₀ ϕ) (hg₀_meas : Measurable g₀) (hA_meas : Measurable A)
    (hh_nonneg : ∀ i, 0 ≤ h (x i)) :
    (ν.withDensity
        (fun ϕ ↦ ENNReal.ofReal (g₀ ϕ * natExpFamilyConjugateFactor A a b ϕ))).withDensity
        (fun ϕ ↦ ((∏ i : Fin n, natExpFamilyDensity h T A ϕ (x i)).toNNReal : ℝ≥0∞)) =
      ENNReal.ofReal (∏ i : Fin n, h (x i)) •
        ν.withDensity (fun ϕ ↦ ENNReal.ofReal
          (g₀ ϕ * natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ)) := by
  have hf_meas : Measurable fun ϕ ↦
      ENNReal.ofReal (g₀ ϕ * natExpFamilyConjugateFactor A a b ϕ) :=
    (hg₀_meas.mul (measurable_natExpFamilyConjugateFactor hA_meas a b)).ennreal_ofReal
  have hw_meas : Measurable fun ϕ ↦
      ((∏ i : Fin n, natExpFamilyDensity h T A ϕ (x i)).toNNReal : ℝ≥0∞) := by
    refine Measurable.coe_nnreal_ennreal (Measurable.real_toNNReal ?_)
    exact Finset.measurable_prod _ fun i _ ↦
      measurable_natExpFamilyDensity_param h T hA_meas (x i)
  have hpost_meas : Measurable fun ϕ ↦
      ENNReal.ofReal
        (g₀ ϕ * natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ) :=
    (hg₀_meas.mul
      (measurable_natExpFamilyConjugateFactor hA_meas (a + ∑ i : Fin n, T (x i))
        (b + n))).ennreal_ofReal
  rw [← withDensity_mul ν hf_meas hw_meas,
    ← withDensity_smul (ENNReal.ofReal (∏ i : Fin n, h (x i))) hpost_meas]
  congr 1
  ext ϕ
  have hc_nn : 0 ≤ ∏ i : Fin n, h (x i) := Finset.prod_nonneg fun i _ ↦ hh_nonneg i
  have hprior_nn : 0 ≤ g₀ ϕ * natExpFamilyConjugateFactor A a b ϕ :=
    mul_nonneg (hg₀_nonneg ϕ) (natExpFamilyConjugateFactor_nonneg A a b ϕ)
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  change ENNReal.ofReal (g₀ ϕ * natExpFamilyConjugateFactor A a b ϕ) *
      ENNReal.ofReal (∏ i : Fin n, natExpFamilyDensity h T A ϕ (x i)) =
    ENNReal.ofReal (∏ i : Fin n, h (x i)) *
      ENNReal.ofReal
        (g₀ ϕ * natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ)
  rw [← ENNReal.ofReal_mul hprior_nn, ← ENNReal.ofReal_mul hc_nn]
  congr 1
  calc
    g₀ ϕ * natExpFamilyConjugateFactor A a b ϕ *
        ∏ i : Fin n, natExpFamilyDensity h T A ϕ (x i) =
        g₀ ϕ * ((∏ i : Fin n, natExpFamilyDensity h T A ϕ (x i)) *
          natExpFamilyConjugateFactor A a b ϕ) := by ring
    _ = g₀ ϕ * ((∏ i : Fin n, h (x i)) *
          natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ) := by
        rw [prod_natExpFamilyDensity_mul_conjugateFactor]
    _ = (∏ i : Fin n, h (x i)) *
          (g₀ ϕ * natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ) := by
        ring

/-- Marginal-likelihood integral identity for a natural exponential family conjugate prior:
integrating the joint likelihood `∏ i, natExpFamilyDensity h T A ϕ (x i)` against the
unnormalized `(a, b)` conjugate measure equals `ENNReal.ofReal (∏ i, h (x i))` times the updated
`(a + ∑ i, T (x i), b + n)` conjugate normalizing integral. -/
theorem lintegral_prod_natExpFamilyDensity_conjugate {α : Type*} (ν : Measure ℝ) {g₀ : ℝ → ℝ}
    (h T : α → ℝ) {A : ℝ → ℝ} (a b : ℝ) {n : ℕ} (x : Fin n → α)
    (hg₀_nonneg : ∀ ϕ, 0 ≤ g₀ ϕ) (hg₀_meas : Measurable g₀) (hA_meas : Measurable A)
    (hh_nonneg : ∀ i, 0 ≤ h (x i)) :
    ∫⁻ ϕ, ((∏ i : Fin n, natExpFamilyDensity h T A ϕ (x i)).toNNReal : ℝ≥0∞)
        ∂(ν.withDensity (fun ϕ ↦ ENNReal.ofReal (g₀ ϕ * natExpFamilyConjugateFactor A a b ϕ))) =
      ENNReal.ofReal (∏ i : Fin n, h (x i)) *
        ∫⁻ ϕ, ENNReal.ofReal (g₀ ϕ *
          natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ) ∂ν := by
  have hwith := withDensity_mul_prod_natExpFamily_eq_smul ν h T a b x hg₀_nonneg hg₀_meas hA_meas
    hh_nonneg
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hwith, _root_.smul_apply,
    smul_eq_mul, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]

/-- Normalized marginal-likelihood identity for a conjugate prior `C⁻¹ • μ_{a, b}`: integrating the
joint likelihood equals `ENNReal.ofReal (∏ i, h (x i)) * C(a', b') / C`. -/
theorem lintegral_prod_natExpFamilyDensity_normalized {α : Type*} (ν : Measure ℝ)
    (h T : α → ℝ) {A : ℝ → ℝ} (a b : ℝ) {n : ℕ} (x : Fin n → α)
    (hA_meas : Measurable A) (hh_nonneg : ∀ i, 0 ≤ h (x i)) (C : ℝ≥0∞) :
    ∫⁻ ϕ, ((∏ i : Fin n, natExpFamilyDensity h T A ϕ (x i)).toNNReal : ℝ≥0∞)
        ∂(C⁻¹ • ν.withDensity (fun ϕ ↦ ENNReal.ofReal (natExpFamilyConjugateFactor A a b ϕ))) =
      ENNReal.ofReal (∏ i : Fin n, h (x i)) *
        (∫⁻ ϕ, ENNReal.ofReal
          (natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ) ∂ν) / C := by
  rw [lintegral_smul_measure, smul_eq_mul]
  have hbase := lintegral_prod_natExpFamilyDensity_conjugate ν (g₀ := fun _ ↦ (1 : ℝ)) h T a b x
    (fun _ ↦ zero_le_one) measurable_const hA_meas hh_nonneg
  simp only [one_mul] at hbase
  rw [hbase, div_eq_mul_inv, mul_comm C⁻¹]

/-- Strict positivity of the conjugate normalizing integral: whenever the reference measure `ν` is
nonzero, `∫⁻ ϕ, ENNReal.ofReal (natExpFamilyConjugateFactor A a b ϕ) ∂ν > 0` for every `(a, b)`
(in particular, whenever `0 < C(a₀, b₀)` for some `(a₀, b₀)`). -/
theorem lintegral_natExpFamilyConjugateFactor_pos (ν : Measure ℝ) {A : ℝ → ℝ}
    (hA_meas : Measurable A) (a b : ℝ) (hν : ν ≠ 0) :
    0 < ∫⁻ ϕ, ENNReal.ofReal (natExpFamilyConjugateFactor A a b ϕ) ∂ν := by
  refine pos_iff_ne_zero.2 fun hzero ↦ hν ?_
  have hmeas : Measurable fun ϕ ↦ ENNReal.ofReal (natExpFamilyConjugateFactor A a b ϕ) :=
    (measurable_natExpFamilyConjugateFactor hA_meas a b).ennreal_ofReal
  have hae : (fun ϕ ↦ ENNReal.ofReal (natExpFamilyConjugateFactor A a b ϕ)) =ᵐ[ν] 0 :=
    (lintegral_eq_zero_iff hmeas).1 hzero
  rw [← Measure.measure_univ_eq_zero]
  refine measure_mono_null (fun ϕ _ ↦ ?_) hae
  exact (ENNReal.ofReal_pos.2 (natExpFamilyConjugateFactor_pos A a b ϕ)).ne'

/-- Finiteness equivalence for the marginal likelihood under a natural exponential family conjugate
prior: when `∀ i, 0 < h (x i)`, the marginal-likelihood integral against the `(a, b)` conjugate
measure is finite if and only if the updated `(a + ∑ i, T (x i), b + n)` normalizing integral is
finite. -/
theorem lintegral_prod_natExpFamilyDensity_lt_top_iff {α : Type*} (ν : Measure ℝ) {g₀ : ℝ → ℝ}
    (h T : α → ℝ) {A : ℝ → ℝ} (a b : ℝ) {n : ℕ} (x : Fin n → α)
    (hg₀_nonneg : ∀ ϕ, 0 ≤ g₀ ϕ) (hg₀_meas : Measurable g₀) (hA_meas : Measurable A)
    (hh_pos : ∀ i, 0 < h (x i)) :
    (∫⁻ ϕ, ((∏ i : Fin n, natExpFamilyDensity h T A ϕ (x i)).toNNReal : ℝ≥0∞)
        ∂(ν.withDensity (fun ϕ ↦ ENNReal.ofReal
          (g₀ ϕ * natExpFamilyConjugateFactor A a b ϕ))) < ∞) ↔
      (∫⁻ ϕ, ENNReal.ofReal (g₀ ϕ *
        natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ) ∂ν < ∞) := by
  rw [lintegral_prod_natExpFamilyDensity_conjugate ν h T a b x hg₀_nonneg hg₀_meas hA_meas
    fun i ↦ (hh_pos i).le]
  have hc_pos : 0 < ∏ i : Fin n, h (x i) := Finset.prod_pos fun i _ ↦ hh_pos i
  have hc_ne0 : ENNReal.ofReal (∏ i : Fin n, h (x i)) ≠ 0 := (ENNReal.ofReal_pos.2 hc_pos).ne'
  exact ⟨fun hlt ↦ lt_top_iff_ne_top.2 fun htop ↦ by
      rw [htop, ENNReal.mul_top hc_ne0] at hlt; exact lt_irrefl ∞ hlt,
    fun hlt ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt⟩

/-- Measure-level Bayes posterior updating for a natural exponential family conjugate prior:
weighting the `(a, b)` conjugate prior by `n` observations `x : Fin n → α` yields the normalized
`(a + ∑ i, T (x i), b + n)` conjugate prior. -/
theorem natExpFamilyPosterior_weighted {α : Type*} (ν : Measure ℝ) {g₀ : ℝ → ℝ}
    (h T : α → ℝ) {A : ℝ → ℝ} (a b : ℝ) {n : ℕ} (x : Fin n → α)
    (hg₀_nonneg : ∀ ϕ, 0 ≤ g₀ ϕ) (hg₀_meas : Measurable g₀) (hA_meas : Measurable A)
    (hh_pos : ∀ i, 0 < h (x i)) :
    (ν.withDensity (fun ϕ ↦ ENNReal.ofReal (g₀ ϕ * natExpFamilyConjugateFactor A a b ϕ))).weighted
        (fun ϕ ↦ (∏ i : Fin n, natExpFamilyDensity h T A ϕ (x i)).toNNReal) =
      (ν.withDensity (fun ϕ ↦ ENNReal.ofReal
        (g₀ ϕ * natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ))).weighted
        (fun _ ↦ (1 : ℝ≥0)) := by
  let μ_prior := ν.withDensity (fun ϕ ↦ ENNReal.ofReal (g₀ ϕ * natExpFamilyConjugateFactor A a b ϕ))
  let μ_post := ν.withDensity (fun ϕ ↦ ENNReal.ofReal
    (g₀ ϕ * natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ))
  let w : ℝ → ℝ≥0 := fun ϕ ↦ (∏ i : Fin n, natExpFamilyDensity h T A ϕ (x i)).toNNReal
  let c : ℝ≥0∞ := ENNReal.ofReal (∏ i : Fin n, h (x i))
  have hc_pos : 0 < ∏ i : Fin n, h (x i) := Finset.prod_pos fun i _ ↦ hh_pos i
  have hc_ne0 : c ≠ 0 := (ENNReal.ofReal_pos.2 hc_pos).ne'
  have hc_ne_top : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hwith : μ_prior.withDensity (fun ϕ ↦ (w ϕ : ℝ≥0∞)) = c • μ_post :=
    withDensity_mul_prod_natExpFamily_eq_smul ν h T a b x hg₀_nonneg hg₀_meas hA_meas
      fun i ↦ (hh_pos i).le
  have hZ : ∫⁻ ϕ, (w ϕ : ℝ≥0∞) ∂μ_prior = c * μ_post univ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hwith, _root_.smul_apply,
      smul_eq_mul]
  rw [Measure.weighted_def, Measure.weighted_def, hZ, hwith]
  have hZ_post : ∫⁻ _, ((1 : ℝ≥0) : ℝ≥0∞) ∂μ_post = μ_post univ := by simp
  have h1fn : (fun _ : ℝ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) = 1 := rfl
  have hwith_one : μ_post.withDensity (fun _ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) = μ_post := by
    rw [h1fn, withDensity_one]
  rw [hZ_post, hwith_one]
  rcases eq_or_ne (μ_post univ) 0 with hz | hz
  · have hμ_zero : μ_post = 0 := Measure.measure_univ_eq_zero.1 hz
    simp only [hμ_zero, smul_zero]
  rcases eq_or_ne (μ_post univ) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top hc_ne0, ENNReal.inv_top, zero_smul, zero_smul]
  rw [smul_smul, ENNReal.mul_inv (Or.inl hc_ne0) (Or.inl hc_ne_top)]
  calc
    (c⁻¹ * (μ_post univ)⁻¹ * c) • μ_post = ((μ_post univ)⁻¹ * (c⁻¹ * c)) • μ_post := by
      rw [mul_assoc, mul_comm c⁻¹ _, mul_assoc, mul_comm c c⁻¹]
    _ = (μ_post univ)⁻¹ • μ_post := by
      rw [ENNReal.inv_mul_cancel hc_ne0 hc_ne_top, mul_one]

/-- When the updated conjugate normalizing integral is positive and finite, the likelihood-weighted
posterior `natExpFamilyPosterior_weighted` is a probability measure. -/
theorem isProbabilityMeasure_natExpFamilyPosterior {α : Type*} (ν : Measure ℝ) {g₀ : ℝ → ℝ}
    (h T : α → ℝ) {A : ℝ → ℝ} (a b : ℝ) {n : ℕ} (x : Fin n → α)
    (hg₀_nonneg : ∀ ϕ, 0 ≤ g₀ ϕ) (hg₀_meas : Measurable g₀) (hA_meas : Measurable A)
    (hh_pos : ∀ i, 0 < h (x i))
    (hpos : 0 < ∫⁻ ϕ, ENNReal.ofReal
      (g₀ ϕ * natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ) ∂ν)
    (hfin : ∫⁻ ϕ, ENNReal.ofReal
      (g₀ ϕ * natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ) ∂ν ≠ ∞) :
    IsProbabilityMeasure
      ((ν.withDensity (fun ϕ ↦ ENNReal.ofReal
        (g₀ ϕ * natExpFamilyConjugateFactor A a b ϕ))).weighted
        (fun ϕ ↦ (∏ i : Fin n, natExpFamilyDensity h T A ϕ (x i)).toNNReal)) := by
  rw [natExpFamilyPosterior_weighted ν h T a b x hg₀_nonneg hg₀_meas hA_meas hh_pos,
    Measure.isProbabilityMeasure_weighted_iff]
  exact ⟨by simpa [withDensity_apply _ MeasurableSet.univ] using hpos,
    by simpa [withDensity_apply _ MeasurableSet.univ] using hfin⟩

/-- Normalized `withDensity` form of `natExpFamilyPosterior_weighted`: for positive prior and
posterior normalizing constants `H₀` and `H₁` such that the updated `withDensity` measure is a
probability measure, likelihood weighting maps the prior directly to the normalized posterior. -/
theorem natExpFamilyPosterior_weighted_eq_withDensity {α : Type*} (ν : Measure ℝ) {g₀ : ℝ → ℝ}
    (h T : α → ℝ) {A : ℝ → ℝ} (a b : ℝ) {n : ℕ} (x : Fin n → α) {H₀ H₁ : ℝ}
    (hH₀ : 0 < H₀) (hH₁ : 0 < H₁) (hg₀_nonneg : ∀ ϕ, 0 ≤ g₀ ϕ) (hg₀_meas : Measurable g₀)
    (hA_meas : Measurable A) (hh_pos : ∀ i, 0 < h (x i))
    [IsProbabilityMeasure (ν.withDensity (fun ϕ ↦ ENNReal.ofReal
      (H₁ * (g₀ ϕ * natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ))))] :
    (ν.withDensity (fun ϕ ↦ ENNReal.ofReal
        (H₀ * (g₀ ϕ * natExpFamilyConjugateFactor A a b ϕ)))).weighted
        (fun ϕ ↦ (∏ i : Fin n, natExpFamilyDensity h T A ϕ (x i)).toNNReal) =
      ν.withDensity (fun ϕ ↦ ENNReal.ofReal
        (H₁ * (g₀ ϕ * natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ))) := by
  have hg₀' : ∀ ϕ, 0 ≤ H₀ * g₀ ϕ := fun ϕ ↦ mul_nonneg hH₀.le (hg₀_nonneg ϕ)
  have h1 := natExpFamilyPosterior_weighted ν h T a b x hg₀' (measurable_const.mul hg₀_meas)
    hA_meas hh_pos
  have h1' :
      (ν.withDensity (fun ϕ ↦
          ENNReal.ofReal (H₀ * (g₀ ϕ * natExpFamilyConjugateFactor A a b ϕ)))).weighted
          (fun ϕ ↦ (∏ i : Fin n, natExpFamilyDensity h T A ϕ (x i)).toNNReal) =
        (ν.withDensity (fun ϕ ↦ ENNReal.ofReal
          (H₀ * (g₀ ϕ * natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i))
            (b + n) ϕ)))).weighted (fun _ ↦ (1 : ℝ≥0)) := by
    simpa only [mul_assoc] using h1
  rw [h1']
  let μ₀ := ν.withDensity (fun ϕ ↦ ENNReal.ofReal
    (g₀ ϕ * natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ))
  let μ₁ := ν.withDensity (fun ϕ ↦ ENNReal.ofReal
    (H₁ * (g₀ ϕ * natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ)))
  have hpost_meas : Measurable fun ϕ ↦ ENNReal.ofReal
      (g₀ ϕ * natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ) :=
    (hg₀_meas.mul
      (measurable_natExpFamilyConjugateFactor hA_meas (a + ∑ i : Fin n, T (x i))
        (b + n))).ennreal_ofReal
  have hsmul₀ : ν.withDensity (fun ϕ ↦ ENNReal.ofReal
      (H₀ * (g₀ ϕ * natExpFamilyConjugateFactor A (a + ∑ i : Fin n, T (x i)) (b + n) ϕ))) =
      ENNReal.ofReal H₀ • μ₀ := by
    rw [← withDensity_smul (ENNReal.ofReal H₀) hpost_meas]
    congr 1; ext ϕ
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hH₀.le]
  have hsmul₁ : μ₁ = ENNReal.ofReal H₁ • μ₀ := by
    dsimp only [μ₁]
    rw [← withDensity_smul (ENNReal.ofReal H₁) hpost_meas]
    congr 1; ext ϕ
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hH₁.le]
  have hweighted_smul : ∀ {r : ℝ≥0∞}, r ≠ 0 → r ≠ ∞ →
      (r • μ₀).weighted (fun _ ↦ (1 : ℝ≥0)) = μ₀.weighted (fun _ ↦ (1 : ℝ≥0)) := by
    intro r hr0 hrtop
    have h1fn : (fun _ : ℝ ↦ ((1 : ℝ≥0) : ℝ≥0∞)) = 1 := rfl
    rw [Measure.weighted_def, Measure.weighted_def, lintegral_smul_measure, smul_eq_mul,
      withDensity_smul_measure, h1fn, withDensity_one, smul_smul,
      ENNReal.mul_inv (Or.inl hr0) (Or.inl hrtop)]
    congr 1
    rw [mul_comm r⁻¹, mul_assoc, ENNReal.inv_mul_cancel hr0 hrtop, mul_one]
  rw [hsmul₀, hweighted_smul (ENNReal.ofReal_pos.2 hH₀).ne' ENNReal.ofReal_ne_top,
    ← hweighted_smul (ENNReal.ofReal_pos.2 hH₁).ne' ENNReal.ofReal_ne_top, ← hsmul₁]
  exact Measure.weighted_one μ₁

end ConjugatePrior

/-! ### Geometric Distribution and Beta–Geometric Conjugacy -/

section GeometricBetaConjugacy

/-- Natural parameter `ϕ = Real.log (1 - p)` for the geometric family with success probability
`p ∈ (0, 1)`. -/
noncomputable def geomNatParam (p : ℝ) : ℝ := Real.log (1 - p)

/-- Definitional function equality for `geomNatParam`. -/
theorem geomNatParam_def : geomNatParam = fun p ↦ Real.log (1 - p) := by rfl

/-- Pointwise evaluation of `geomNatParam`. -/
@[simp, grind =]
theorem geomNatParam_apply (p : ℝ) : geomNatParam p = Real.log (1 - p) := by rfl

/-- For `p ∈ (0, 1)`, the geometric natural parameter `geomNatParam p` is strictly negative. -/
theorem geomNatParam_neg_of_mem_Ioo {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : geomNatParam p < 0 :=
  Real.log_neg (sub_pos.2 hp.2) (by linarith [hp.1])

/-- `geomNatParam` is antitone on `Ioo (0 : ℝ) 1`: larger success probability `p` gives smaller
natural parameter `Real.log (1 - p)`. -/
theorem geomNatParam_antitoneOn_Ioo : AntitoneOn geomNatParam (Ioo (0 : ℝ) 1) := by
  intro p₁ hp₁ p₂ hp₂ hp
  exact Real.log_le_log (sub_pos.2 hp₂.2) (by linarith)

/-- Log-partition function `A(ϕ) = -Real.log (1 - Real.exp ϕ)` for the geometric natural
exponential family on `(-∞, 0)`. -/
noncomputable def geomLogPartition (ϕ : ℝ) : ℝ := -Real.log (1 - Real.exp ϕ)

/-- Definitional function equality for `geomLogPartition`. -/
theorem geomLogPartition_def : geomLogPartition = fun ϕ ↦ -Real.log (1 - Real.exp ϕ) := by rfl

/-- Pointwise evaluation of `geomLogPartition`. -/
@[simp, grind =]
theorem geomLogPartition_apply (ϕ : ℝ) : geomLogPartition ϕ = -Real.log (1 - Real.exp ϕ) := by rfl

/-- `geomLogPartition` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_geomLogPartition : Measurable geomLogPartition :=
  (Real.measurable_log.comp (measurable_const.sub Real.measurable_exp)).neg

/-- Evaluation of `geomLogPartition` at `geomNatParam p` for `0 < p < 1`. -/
theorem geomLogPartition_geomNatParam {p : ℝ} (hp1 : p < 1) :
    geomLogPartition (geomNatParam p) = -Real.log p := by
  rw [geomLogPartition_apply, geomNatParam_apply, Real.exp_log (sub_pos.2 hp1), sub_sub_cancel]

/-- For `p : unitInterval` with `0 < (p : ℝ) < 1`, the geometric PMF coincides with the natural
exponential family density with `h ≡ 1`, `T = Nat.cast`, `A = geomLogPartition`, and
`ϕ = geomNatParam p`. -/
theorem geometricMeasure_real_singleton_eq_natExpFamily (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (k : ℕ) :
    (geometricMeasure p).real {k} =
      natExpFamilyDensity (fun _ : ℕ ↦ 1) Nat.cast geomLogPartition (geomNatParam p) k := by
  have hp_ne : p ≠ 0 := unitInterval.pos_iff_ne_zero.1 (unitInterval.coe_pos.1 hp0)
  rw [geometricMeasure_real_singleton hp_ne, natExpFamilyDensity_apply, one_mul,
    geomLogPartition_geomNatParam hp1, geomNatParam_apply, sub_neg_eq_add, Real.exp_add,
    Real.exp_log hp0, ← Real.rpow_def_of_pos (sub_pos.2 hp1) k, Real.rpow_natCast]

/-- For `p : unitInterval` with `0 < (p : ℝ) < 1`, the geometric natural exponential family
density sums to `1`. -/
theorem hasSum_one_natExpFamilyDensity_geomNatParam (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    HasSum (natExpFamilyDensity (fun _ : ℕ ↦ 1) Nat.cast geomLogPartition (geomNatParam p)) 1 := by
  have hp_ne : p ≠ 0 := unitInterval.pos_iff_ne_zero.1 (unitInterval.coe_pos.1 hp0)
  refine (hasSum_one_geometricMeasure hp_ne).congr_fun fun k ↦ ?_
  rw [← geometricMeasure_real_singleton hp_ne,
    geometricMeasure_real_singleton_eq_natExpFamily p hp0 hp1 k]

/-- For `p : unitInterval` with `0 < (p : ℝ) < 1`, `natExpFamilyMeasure` with `ρ = Measure.count`,
`h ≡ 1`, `T = Nat.cast`, `A = geomLogPartition`, and `ϕ = geomNatParam p` equals
`geometricMeasure p`. -/
theorem natExpFamilyMeasure_geomNatParam_eq_geometricMeasure (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    natExpFamilyMeasure Measure.count (fun _ : ℕ ↦ 1) Nat.cast geomLogPartition (geomNatParam p) =
      geometricMeasure p := by
  have hp_ne : p ≠ 0 := unitInterval.pos_iff_ne_zero.1 (unitInterval.coe_pos.1 hp0)
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [natExpFamilyMeasure_count_singleton,
    ← geometricMeasure_real_singleton_eq_natExpFamily p hp0 hp1 k,
    geometricMeasure_real_singleton hp_ne, geometricMeasure_singleton hp_ne]

/-- First-order stochastic dominance for geometric distributions on `ℝ`: if
`0 < (p₂ : ℝ) ≤ (p₁ : ℝ) < 1`, then `(geometricMeasure p₁).map Nat.cast` is stochastically
dominated by `(geometricMeasure p₂).map Nat.cast`. -/
theorem isStochasticallyDominated_map_natCast_geometricMeasure_of_le {p₁ p₂ : unitInterval}
    (hp₂ : 0 < (p₂ : ℝ)) (hp : (p₂ : ℝ) ≤ (p₁ : ℝ)) (hp₁ : (p₁ : ℝ) < 1) :
    IsStochasticallyDominated ((geometricMeasure p₁).map (Nat.cast : ℕ → ℝ))
      ((geometricMeasure p₂).map (Nat.cast : ℕ → ℝ)) := by
  have hp₁0 : 0 < (p₁ : ℝ) := hp₂.trans_le hp
  have hp₂1 : (p₂ : ℝ) < 1 := hp.trans_lt hp₁
  rw [← natExpFamilyMeasure_geomNatParam_eq_geometricMeasure p₁ hp₁0 hp₁,
    ← natExpFamilyMeasure_geomNatParam_eq_geometricMeasure p₂ hp₂ hp₂1]
  exact isStochasticallyDominated_map_natCast_natExpFamilyMeasure_nat (fun _ ↦ zero_le_one)
    geomLogPartition (geomNatParam_antitoneOn_Ioo ⟨hp₂, hp₂1⟩ ⟨hp₁0, hp₁⟩ hp)
    (hasSum_one_natExpFamilyDensity_geomNatParam p₁ hp₁0 hp₁)
    (hasSum_one_natExpFamilyDensity_geomNatParam p₂ hp₂ hp₂1)

/-- Beta–geometric likelihood-weighted posterior: weighting `betaMeasure a b` (`a, b > 0`) by
`p ↦ (p ^ k * (1 - p) ^ z).toNNReal` yields `betaMeasure (a + k) (b + z)`. -/
theorem weighted_betaMeasure_pow_mul_one_sub_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k z : ℕ) :
    (betaMeasure a b).weighted (fun p ↦ (p ^ k * (1 - p) ^ z).toNNReal) =
      betaMeasure (a + k) (b + z) := by
  have hak : 0 < a + (k : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)
  have hbz : 0 < b + (z : ℝ) := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg z)
  let _ := isProbabilityMeasureBeta hak hbz
  let c_real : ℝ := beta (a + k) (b + z) / beta a b
  have hc_pos : 0 < c_real := div_pos (beta_pos hak hbz) (beta_pos ha hb)
  refine Measure.weighted_eq_of_withDensity_eq_smul
    (ENNReal.ofReal_pos.2 hc_pos).ne' ENNReal.ofReal_ne_top ?_
  rw [TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo a b,
    TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo (a + k) (b + z)]
  have hw_meas : Measurable fun p : ℝ ↦ ((p ^ k * (1 - p) ^ z).toNNReal : ℝ≥0∞) :=
    (((measurable_id.pow_const k).mul
      ((measurable_const.sub measurable_id).pow_const z)).real_toNNReal).coe_nnreal_ennreal
  have hpdf_meas : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  have hpdf'_meas : Measurable (betaPDF (a + k) (b + z)) :=
    (measurable_betaPDFReal (a + k) (b + z)).ennreal_ofReal
  rw [← withDensity_mul (volume.restrict (Ioo (0 : ℝ) 1)) hpdf_meas hw_meas,
    ← withDensity_smul (ENNReal.ofReal c_real) hpdf'_meas]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with p hp
  have hp0 : 0 < p := hp.1
  have hp1 : 0 < 1 - p := sub_pos.2 hp.2
  have hpdf_nn : 0 ≤ betaPDFReal a b p := TauCeti.Probability.betaPDFReal_nonneg ha hb p
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  change ENNReal.ofReal (betaPDFReal a b p) * ENNReal.ofReal (p ^ k * (1 - p) ^ z) =
    ENNReal.ofReal c_real * ENNReal.ofReal (betaPDFReal (a + k) (b + z) p)
  rw [← ENNReal.ofReal_mul hpdf_nn, ← ENNReal.ofReal_mul hc_pos.le]
  congr 1
  rw [betaPDFReal, ite_eq_left ⟨hp.1, hp.2⟩, betaPDFReal, ite_eq_left ⟨hp.1, hp.2⟩]
  have hpow1 : p ^ (a - 1) * p ^ k = p ^ (a + (k : ℝ) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hp0]
    congr 1; ring
  have hpow2 : (1 - p) ^ (b - 1) * (1 - p) ^ z = (1 - p) ^ (b + (z : ℝ) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hp1]
    congr 1; ring
  have hba : beta a b ≠ 0 := (beta_pos ha hb).ne'
  have hbk : beta (a + k) (b + z) ≠ 0 := (beta_pos hak hbz).ne'
  calc
    1 / beta a b * p ^ (a - 1) * (1 - p) ^ (b - 1) * (p ^ k * (1 - p) ^ z) =
        1 / beta a b * ((p ^ (a - 1) * p ^ k) * ((1 - p) ^ (b - 1) * (1 - p) ^ z)) := by ring
    _ = c_real * (1 / beta (a + k) (b + z) * p ^ (a + k - 1) * (1 - p) ^ (b + z - 1)) := by
      rw [hpow1, hpow2]
      dsimp [c_real]
      field_simp [hba, hbk]

/-- Sample-product form of beta–geometric conjugacy: weighting `betaMeasure a b` (`a, b > 0`) by
the joint geometric likelihood `p ↦ (∏ i : Fin k, (1 - p) ^ x i * p).toNNReal` yields
`betaMeasure (a + k) (b + ∑ i, x i)`. -/
theorem weighted_betaMeasure_geometric {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k : ℕ}
    (x : Fin k → ℕ) :
    (betaMeasure a b).weighted (fun p ↦ (∏ i : Fin k, (1 - p) ^ x i * p).toNNReal) =
      betaMeasure (a + k) (b + ∑ i : Fin k, x i) := by
  have hcongr :
      (fun p : ℝ ↦ (∏ i : Fin k, (1 - p) ^ x i * p).toNNReal) =
        fun p : ℝ ↦ (p ^ k * (1 - p) ^ (∑ i : Fin k, x i)).toNNReal := by
    ext p
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, mul_comm]
  rw [hcongr, weighted_betaMeasure_pow_mul_one_sub_pow ha hb k (∑ i : Fin k, x i), Nat.cast_sum]

/-- Mean of the updated beta distribution `betaMeasure (a + k) (b + z)` for `a, b > 0`. -/
theorem integral_id_betaMeasure_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k z : ℕ) :
    ∫ p, p ∂betaMeasure (a + k) (b + z) = (a + k) / (a + k + b + z) := by
  have hak : 0 < a + (k : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)
  have hbz : 0 < b + (z : ℝ) := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg z)
  rw [TauCeti.Probability.integral_id_betaMeasure hak hbz]
  congr 1; ring

/-- Posterior mean under the beta–geometric likelihood-weighted posterior for `a, b > 0`. -/
theorem integral_id_weighted_betaMeasure_pow_mul_one_sub_pow {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (k z : ℕ) :
    ∫ p, p ∂(betaMeasure a b).weighted (fun p ↦ (p ^ k * (1 - p) ^ z).toNNReal) =
      (a + k) / (a + k + b + z) := by
  rw [weighted_betaMeasure_pow_mul_one_sub_pow ha hb k z, integral_id_betaMeasure_add ha hb k z]

/-- Unnormalized conjugate prior density on `(-∞, 0)` for the geometric natural parameter `ϕ`,
vanishing outside `Iio 0`. -/
noncomputable def geomExpFamilyPriorDensity (a b ϕ : ℝ) : ℝ :=
  if ϕ < 0 then Real.exp (a * ϕ - b * geomLogPartition ϕ) else 0

/-- Definitional function equality for `geomExpFamilyPriorDensity`. -/
theorem geomExpFamilyPriorDensity_def (a b : ℝ) :
    geomExpFamilyPriorDensity a b =
      fun ϕ ↦ if ϕ < 0 then Real.exp (a * ϕ - b * geomLogPartition ϕ) else 0 := by rfl

/-- Pointwise evaluation of `geomExpFamilyPriorDensity`. -/
@[simp, grind =]
theorem geomExpFamilyPriorDensity_apply (a b ϕ : ℝ) :
    geomExpFamilyPriorDensity a b ϕ =
      if ϕ < 0 then Real.exp (a * ϕ - b * geomLogPartition ϕ) else 0 := by rfl

/-- On `(-∞, 0)`, `geomExpFamilyPriorDensity a b` equals
`natExpFamilyConjugateFactor geomLogPartition a b`. -/
theorem geomExpFamilyPriorDensity_eq_conjugateFactor_of_neg {a b ϕ : ℝ} (hϕ : ϕ < 0) :
    geomExpFamilyPriorDensity a b ϕ = natExpFamilyConjugateFactor geomLogPartition a b ϕ := by
  rw [geomExpFamilyPriorDensity_apply, ite_eq_left hϕ, natExpFamilyConjugateFactor_apply]

/-- Nonnegativity of `geomExpFamilyPriorDensity`. -/
theorem geomExpFamilyPriorDensity_nonneg (a b ϕ : ℝ) : 0 ≤ geomExpFamilyPriorDensity a b ϕ := by
  rw [geomExpFamilyPriorDensity_apply]
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- `geomExpFamilyPriorDensity a b` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_geomExpFamilyPriorDensity (a b : ℝ) :
    Measurable (geomExpFamilyPriorDensity a b) := by
  change Measurable fun ϕ ↦ if ϕ < 0 then Real.exp (a * ϕ - b * geomLogPartition ϕ) else 0
  refine Measurable.ite measurableSet_Iio ?_ measurable_const
  exact Real.measurable_exp.comp
    ((measurable_const.mul measurable_id).sub (measurable_const.mul measurable_geomLogPartition))

private lemma one_sub_exp_image_Iio :
    (fun ϕ : ℝ ↦ 1 - Real.exp ϕ) '' Iio (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  ext p
  refine ⟨?_, ?_⟩
  · rintro ⟨ϕ, hϕ, rfl⟩
    exact ⟨sub_pos.2 (Real.exp_lt_one_iff.2 hϕ), sub_lt_self 1 (Real.exp_pos ϕ)⟩
  · rintro ⟨hp0, hp1⟩
    refine ⟨Real.log (1 - p), Real.log_neg (sub_pos.2 hp1) (by linarith), ?_⟩
    dsimp only
    rw [Real.exp_log (sub_pos.2 hp1), sub_sub_cancel]

/-- **Jacobian bridge between natural-parameter conjugate priors and beta laws.** Pushing forward
the normalized geometric natural-parameter density
`geomExpFamilyPriorDensity a b ϕ / beta (b + 1) a` against `volume.restrict (Iio 0)` along
`ϕ ↦ 1 - Real.exp ϕ` yields `betaMeasure (b + 1) a`. -/
theorem map_withDensity_geomExpFamilyPriorDensity_eq_betaMeasure {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b + 1) :
    ((volume.restrict (Iio (0 : ℝ))).withDensity
        (fun ϕ ↦ ENNReal.ofReal (geomExpFamilyPriorDensity a b ϕ / beta (b + 1) a))).map
        (fun ϕ ↦ 1 - Real.exp ϕ) =
      betaMeasure (b + 1) a := by
  have hbeta_pos : 0 < beta (b + 1) a := beta_pos hb ha
  have hderiv : ∀ ϕ ∈ Iio (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ 1 - Real.exp t) (-Real.exp ϕ) (Iio 0) ϕ := fun ϕ _ ↦
    ((Real.hasDerivAt_exp ϕ).const_sub (1 : ℝ)).hasDerivWithinAt
  have hinj : InjOn (fun ϕ : ℝ ↦ 1 - Real.exp ϕ) (Iio 0) := fun ϕ₁ _ ϕ₂ _ hEq ↦
    Real.exp_injective (by linarith)
  have hjac := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Iio hderiv hinj
    (f := betaPDF (b + 1) a)
  rw [one_sub_exp_image_Iio, ← TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo] at hjac
  rw [← hjac]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with ϕ hϕ
  have hϕ_neg : ϕ < 0 := mem_Iio.1 hϕ
  have hexp_pos : 0 < Real.exp ϕ := Real.exp_pos ϕ
  have hexp_lt : Real.exp ϕ < 1 := Real.exp_lt_one_iff.2 hϕ_neg
  have h1mexp_pos : 0 < 1 - Real.exp ϕ := sub_pos.2 hexp_lt
  have h1mexp_lt : 1 - Real.exp ϕ < 1 := sub_lt_self 1 hexp_pos
  rw [abs_neg, abs_of_pos hexp_pos]
  change _ = ENNReal.ofReal (Real.exp ϕ) * ENNReal.ofReal (betaPDFReal (b + 1) a (1 - Real.exp ϕ))
  rw [← ENNReal.ofReal_mul hexp_pos.le]
  congr 1
  rw [betaPDFReal, ite_eq_left ⟨h1mexp_pos, h1mexp_lt⟩, geomExpFamilyPriorDensity_apply,
    ite_eq_left hϕ_neg, geomLogPartition_apply, mul_neg, sub_neg_eq_add, Real.exp_add]
  have hexp_rpow_a : (Real.exp ϕ) ^ a = Real.exp (a * ϕ) := by
    rw [Real.rpow_def_of_pos hexp_pos, Real.log_exp, mul_comm]
  have hexp_rpow_b : (1 - Real.exp ϕ) ^ b = Real.exp (b * Real.log (1 - Real.exp ϕ)) := by
    rw [Real.rpow_def_of_pos h1mexp_pos, mul_comm]
  have hpow_a : Real.exp ϕ * (1 - (1 - Real.exp ϕ)) ^ (a - 1) = (Real.exp ϕ) ^ a := by
    rw [sub_sub_cancel]
    conv_lhs => lhs; rw [← Real.rpow_one (Real.exp ϕ)]
    rw [← Real.rpow_add hexp_pos]
    congr 1; ring
  calc
    Real.exp (a * ϕ) * Real.exp (b * Real.log (1 - Real.exp ϕ)) / beta (b + 1) a =
        (Real.exp ϕ) ^ a * (1 - Real.exp ϕ) ^ b / beta (b + 1) a := by
      rw [hexp_rpow_a, hexp_rpow_b]
    _ = Real.exp ϕ *
        (1 / beta (b + 1) a * (1 - Real.exp ϕ) ^ (b + 1 - 1) *
          (1 - (1 - Real.exp ϕ)) ^ (a - 1)) := by
      rw [add_sub_cancel_right]
      calc
        (Real.exp ϕ) ^ a * (1 - Real.exp ϕ) ^ b / beta (b + 1) a =
            (1 / beta (b + 1) a) * (1 - Real.exp ϕ) ^ b * (Real.exp ϕ) ^ a := by
          field_simp [hbeta_pos.ne']
        _ = (1 / beta (b + 1) a) * (1 - Real.exp ϕ) ^ b *
              (Real.exp ϕ * (1 - (1 - Real.exp ϕ)) ^ (a - 1)) := by rw [hpow_a]
        _ = Real.exp ϕ *
              (1 / beta (b + 1) a * (1 - Real.exp ϕ) ^ b *
                (1 - (1 - Real.exp ϕ)) ^ (a - 1)) := by ring

/-- The normalized geometric natural-parameter conjugate measure on `Iio 0` is a probability
measure for `a > 0` and `b + 1 > 0`. -/
theorem isProbabilityMeasure_withDensity_geomExpFamilyPriorDensity {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b + 1) :
    IsProbabilityMeasure ((volume.restrict (Iio (0 : ℝ))).withDensity
      (fun ϕ ↦ ENNReal.ofReal (geomExpFamilyPriorDensity a b ϕ / beta (b + 1) a))) where
  measure_univ := by
    let _ := isProbabilityMeasureBeta hb ha
    have hm : Measurable (fun ϕ : ℝ ↦ 1 - Real.exp ϕ) :=
      measurable_const.sub Real.measurable_exp
    rw [← preimage_univ (f := fun ϕ : ℝ ↦ 1 - Real.exp ϕ),
      ← Measure.map_apply hm MeasurableSet.univ,
      map_withDensity_geomExpFamilyPriorDensity_eq_betaMeasure ha hb, measure_univ]

/-- Expectation of the success probability `1 - Real.exp ϕ` under the normalized natural-parameter
conjugate prior on `Iio 0`: `∫ ϕ, (1 - Real.exp ϕ) ∂μ = (b + 1) / (a + b + 1)`. -/
theorem integral_one_sub_exp_geomExpFamilyPriorDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b + 1) :
    ∫ ϕ, (1 - Real.exp ϕ) ∂((volume.restrict (Iio (0 : ℝ))).withDensity
        (fun ϕ ↦ ENNReal.ofReal (geomExpFamilyPriorDensity a b ϕ / beta (b + 1) a))) =
      (b + 1) / (a + b + 1) := by
  have hm : AEMeasurable (fun ϕ : ℝ ↦ 1 - Real.exp ϕ)
      ((volume.restrict (Iio (0 : ℝ))).withDensity
        (fun ϕ ↦ ENNReal.ofReal (geomExpFamilyPriorDensity a b ϕ / beta (b + 1) a))) :=
    (measurable_const.sub Real.measurable_exp).aemeasurable
  have hid := integral_map (f := fun p : ℝ ↦ p) hm aestronglyMeasurable_id
  rw [map_withDensity_geomExpFamilyPriorDensity_eq_betaMeasure ha hb,
    TauCeti.Probability.integral_id_betaMeasure hb ha] at hid
  rw [← hid]
  congr 1; ring

/-- Mean of the pushforward measure along `ϕ ↦ 1 - Real.exp ϕ` from the normalized
natural-parameter conjugate prior on `Iio 0`. -/
theorem integral_id_map_geomExpFamilyPriorDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b + 1) :
    ∫ p, p ∂(((volume.restrict (Iio (0 : ℝ))).withDensity
        (fun ϕ ↦ ENNReal.ofReal (geomExpFamilyPriorDensity a b ϕ / beta (b + 1) a))).map
        (fun ϕ ↦ 1 - Real.exp ϕ)) =
      (b + 1) / (a + b + 1) := by
  rw [map_withDensity_geomExpFamilyPriorDensity_eq_betaMeasure ha hb,
    TauCeti.Probability.integral_id_betaMeasure hb ha]
  congr 1; ring

/-- Natural-parameter Bayes update for `geomExpFamilyPriorDensity`: weighting the normalized
`(a, b)` prior on `Iio 0` by `k` geometric observations `x : Fin k → ℕ` yields the normalized
`(a + ∑ i, x i, b + k)` prior on `Iio 0`. -/
theorem weighted_geomExpFamilyPriorDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b + 1)
    {k : ℕ} (x : Fin k → ℕ) :
    ((volume.restrict (Iio (0 : ℝ))).withDensity
        (fun ϕ ↦ ENNReal.ofReal (geomExpFamilyPriorDensity a b ϕ / beta (b + 1) a))).weighted
        (fun ϕ ↦ (∏ i : Fin k,
          natExpFamilyDensity (fun _ : ℕ ↦ 1) Nat.cast geomLogPartition ϕ (x i)).toNNReal) =
      (volume.restrict (Iio (0 : ℝ))).withDensity (fun ϕ ↦ ENNReal.ofReal
        (geomExpFamilyPriorDensity (a + ∑ i : Fin k, (x i : ℝ)) (b + k) ϕ /
          beta (b + k + 1) (a + ∑ i : Fin k, (x i : ℝ)))) := by
  have ha' : 0 < a + ∑ i : Fin k, (x i : ℝ) :=
    add_pos_of_pos_of_nonneg ha (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (x i))
  have hb' : 0 < b + k + 1 := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  let _ := isProbabilityMeasure_withDensity_geomExpFamilyPriorDensity ha' hb'
  have hcongr_prior :
      (volume.restrict (Iio (0 : ℝ))).withDensity
          (fun ϕ ↦ ENNReal.ofReal (geomExpFamilyPriorDensity a b ϕ / beta (b + 1) a)) =
        (volume.restrict (Iio (0 : ℝ))).withDensity (fun ϕ ↦ ENNReal.ofReal
          ((1 / beta (b + 1) a) *
            ((1 : ℝ) * natExpFamilyConjugateFactor geomLogPartition a b ϕ))) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with ϕ hϕ
    rw [geomExpFamilyPriorDensity_eq_conjugateFactor_of_neg (mem_Iio.1 hϕ), one_mul]
    ring_nf
  have hcongr_post :
      (volume.restrict (Iio (0 : ℝ))).withDensity (fun ϕ ↦ ENNReal.ofReal
          (geomExpFamilyPriorDensity (a + ∑ i : Fin k, (x i : ℝ)) (b + k) ϕ /
            beta (b + k + 1) (a + ∑ i : Fin k, (x i : ℝ)))) =
        (volume.restrict (Iio (0 : ℝ))).withDensity (fun ϕ ↦ ENNReal.ofReal
          ((1 / beta (b + k + 1) (a + ∑ i : Fin k, (x i : ℝ))) *
            ((1 : ℝ) * natExpFamilyConjugateFactor geomLogPartition
              (a + ∑ i : Fin k, (x i : ℝ)) (b + k) ϕ))) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with ϕ hϕ
    rw [geomExpFamilyPriorDensity_eq_conjugateFactor_of_neg (mem_Iio.1 hϕ), one_mul]
    ring_nf
  rw [hcongr_prior, hcongr_post]
  let _ : IsProbabilityMeasure ((volume.restrict (Iio (0 : ℝ))).withDensity (fun ϕ ↦
      ENNReal.ofReal ((1 / beta (b + k + 1) (a + ∑ i : Fin k, (x i : ℝ))) *
        ((1 : ℝ) * natExpFamilyConjugateFactor geomLogPartition
          (a + ∑ i : Fin k, (x i : ℝ)) (b + k) ϕ)))) := by
    rw [← hcongr_post]
    infer_instance
  exact natExpFamilyPosterior_weighted_eq_withDensity (volume.restrict (Iio (0 : ℝ)))
    (fun _ : ℕ ↦ 1) Nat.cast a b x (one_div_pos.2 (beta_pos hb ha))
    (one_div_pos.2 (beta_pos hb' ha')) (fun _ ↦ zero_le_one) measurable_const
    measurable_geomLogPartition (fun _ ↦ one_pos)

/-- Pushing forward the natural-parameter geometric Bayes posterior along `ϕ ↦ 1 - Real.exp ϕ`
yields `betaMeasure (b + k + 1) (a + ∑ i, x i)`. -/
theorem map_weighted_geomExpFamilyPriorDensity_eq_betaMeasure {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b + 1) {k : ℕ} (x : Fin k → ℕ) :
    (((volume.restrict (Iio (0 : ℝ))).withDensity
        (fun ϕ ↦ ENNReal.ofReal (geomExpFamilyPriorDensity a b ϕ / beta (b + 1) a))).weighted
        (fun ϕ ↦ (∏ i : Fin k,
          natExpFamilyDensity (fun _ : ℕ ↦ 1) Nat.cast geomLogPartition ϕ (x i)).toNNReal)).map
        (fun ϕ ↦ 1 - Real.exp ϕ) =
      betaMeasure (b + k + 1) (a + ∑ i : Fin k, (x i : ℝ)) := by
  have ha' : 0 < a + ∑ i : Fin k, (x i : ℝ) :=
    add_pos_of_pos_of_nonneg ha (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (x i))
  have hb' : 0 < b + k + 1 := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  rw [weighted_geomExpFamilyPriorDensity ha hb x]
  exact map_withDensity_geomExpFamilyPriorDensity_eq_betaMeasure ha' (by linarith)

/-- Converse Jacobian transport: pushing forward `betaMeasure a b` along `geomNatParam`
(`p ↦ Real.log (1 - p)`) recovers the normalized Diaconis–Ylvisaker conjugate prior
`geomExpFamilyPriorDensity b (a - 1)` on `Iio 0`. -/
theorem map_betaMeasure_geomNatParam_eq_withDensity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (betaMeasure a b).map geomNatParam =
      (volume.restrict (Iio (0 : ℝ))).withDensity
        (fun ϕ ↦ ENNReal.ofReal (geomExpFamilyPriorDensity b (a - 1) ϕ / beta a b)) := by
  have ha' : 0 < (a - 1) + 1 := by linarith
  have hpush := map_withDensity_geomExpFamilyPriorDensity_eq_betaMeasure hb ha'
  rw [sub_add_cancel] at hpush
  have hg : Measurable geomNatParam := by
    rw [geomNatParam_def]
    exact Real.measurable_log.comp (measurable_const.sub measurable_id)
  have hf : Measurable (fun ϕ : ℝ ↦ 1 - Real.exp ϕ) := measurable_const.sub Real.measurable_exp
  rw [← hpush, Measure.map_map hg hf]
  have hcomp : geomNatParam ∘ (fun ϕ : ℝ ↦ 1 - Real.exp ϕ) = id := by
    funext ϕ; simp [geomNatParam, Real.log_exp]
  rw [hcomp, Measure.map_id]

/-- Updating the pullback prior `geomExpFamilyPriorDensity b (a - 1)` by `k` geometric observations
`x : Fin k → ℕ` and pushing forward along `ϕ ↦ 1 - Real.exp ϕ` recovers `betaMeasure (a + k)
(b + ∑ i, x i)`. -/
theorem map_weighted_geomExpFamilyPriorDensity_sub_one_eq_betaMeasure {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {k : ℕ} (x : Fin k → ℕ) :
    (((volume.restrict (Iio (0 : ℝ))).withDensity
        (fun ϕ ↦ ENNReal.ofReal (geomExpFamilyPriorDensity b (a - 1) ϕ / beta a b))).weighted
        (fun ϕ ↦ (∏ i : Fin k,
          natExpFamilyDensity (fun _ : ℕ ↦ 1) Nat.cast geomLogPartition ϕ (x i)).toNNReal)).map
        (fun ϕ ↦ 1 - Real.exp ϕ) =
      betaMeasure (a + k) (b + ∑ i : Fin k, (x i : ℝ)) := by
  have ha' : 0 < (a - 1) + 1 := by linarith
  have h := map_weighted_geomExpFamilyPriorDensity_eq_betaMeasure hb ha' x
  have h1 : a - 1 + 1 = a := by ring
  have h2 : a - 1 + (k : ℝ) + 1 = a + k := by ring
  simpa only [h1, h2] using h

end GeometricBetaConjugacy

end ProbabilityTheory
