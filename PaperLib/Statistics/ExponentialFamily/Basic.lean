module

public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Multivariate Exponential Families and Weighted Maximum Likelihood

Canonical multivariate exponential families on $(\mathcal{X}, \mathcal{F})$ with base measure
$\mu$, nonnegative measurable carrier density $a : \mathcal{X} \to \mathbb{R}$, and measurable
sufficient statistic $T : \mathcal{X} \to (\mathrm{Fin}\,q \to \mathbb{R})$, covering probability
normalization, convexity of the natural parameter domain, moment integrability, differentiation
under the integral sign, positive definiteness of the covariance matrix and strict convexity under
minimality, weighted maximum likelihood optimality, and a 1D Gaussian location witness.

## Main declarations

- Core definitions and normalization: `ProbabilityTheory.expFamilyIntegrand`,
  `ProbabilityTheory.partitionFn`, `ProbabilityTheory.logPartition`,
  `ProbabilityTheory.naturalParamDomain`, `ProbabilityTheory.convex_naturalParamDomain`,
  `ProbabilityTheory.expFamilyPDFReal`, `ProbabilityTheory.integral_expFamilyPDFReal_eq_one`,
  `ProbabilityTheory.expFamilyMeasure`, `ProbabilityTheory.isProbabilityMeasure_expFamilyMeasure`.
- Mean parameter, covariance, and minimality: `ProbabilityTheory.expFamilyMeanParam`,
  `ProbabilityTheory.expFamilyCovMatrix`, `ProbabilityTheory.IsMinimalExpFamily`,
  `ProbabilityTheory.integrable_abs_coord_mul_expFamilyIntegrand`,
  `ProbabilityTheory.integrable_coord_expFamilyMeasure`,
  `ProbabilityTheory.integrable_coord_mul_coord_expFamilyMeasure`,
  `ProbabilityTheory.dotProduct_mulVec_expFamilyCovMatrix`,
  `ProbabilityTheory.posDef_expFamilyCovMatrix_of_minimal`.
- Differentiation and convexity: `ProbabilityTheory.hasFDerivAt_partitionFn`,
  `ProbabilityTheory.hasDerivAt_partitionFn_update`, `ProbabilityTheory.hasFDerivAt_logPartition`,
  `ProbabilityTheory.partialDeriv_logPartition_eq_meanParam`,
  `ProbabilityTheory.hasFDerivAt_expFamilyMeanParam`,
  `ProbabilityTheory.partialDeriv_expFamilyMeanParam_eq_cov`,
  `ProbabilityTheory.injOn_expFamilyMeanParam`, `ProbabilityTheory.convexOn_logPartition`,
  `ProbabilityTheory.strictConvexOn_logPartition`.
- Weighted maximum likelihood: `ProbabilityTheory.expFamilyLogLik`,
  `ProbabilityTheory.weightedExpFamilyLogLik`, `ProbabilityTheory.weightedExpFamilyLogLik_eq`,
  `ProbabilityTheory.hasFDerivAt_expFamilyLogLik`,
  `ProbabilityTheory.isMaxOn_weightedExpFamilyLogLik_iff_meanParam_eq`,
  `ProbabilityTheory.unique_isMaxOn_weightedExpFamilyLogLik_of_minimal`.
- One-dimensional Gaussian location witness: `ProbabilityTheory.gaussianLocCarrier`,
  `ProbabilityTheory.gaussianLocStat`, `ProbabilityTheory.naturalParamDomain_gaussianLoc`,
  `ProbabilityTheory.logPartition_gaussianLoc`, `ProbabilityTheory.expFamilyMeasure_gaussianLoc`,
  `ProbabilityTheory.expFamilyMeanParam_gaussianLoc`,
  `ProbabilityTheory.expFamilyCovMatrix_gaussianLoc`,
  `ProbabilityTheory.isMinimalExpFamily_gaussianLoc`.

## References

* Djemel Ziou, Issam Fakir, *Deriving Lehmer and H\"older means as maximum weighted likelihood
  estimates for the multivariate exponential family*, arXiv:2405.00964 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Metric Set
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {q : ℕ}

/-! ### Core definitions and probability normalization -/

section CoreDefinitions

/-- Unnormalized exponential-family integrand `a(x) * exp (∑ j, η j * T x j)`. -/
noncomputable def expFamilyIntegrand (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ) (η : Fin q → ℝ)
    (x : 𝒳) : ℝ := a x * Real.exp (∑ j : Fin q, η j * T x j)

omit [MeasurableSpace 𝒳] in
lemma expFamilyIntegrand_def (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ) (η : Fin q → ℝ) :
    expFamilyIntegrand a T η = fun x ↦ a x * Real.exp (∑ j : Fin q, η j * T x j) := rfl

omit [MeasurableSpace 𝒳] in @[simp, grind =]
lemma expFamilyIntegrand_apply (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ) (η : Fin q → ℝ) (x : 𝒳) :
    expFamilyIntegrand a T η x = a x * Real.exp (∑ j : Fin q, η j * T x j) := rfl

omit [MeasurableSpace 𝒳] in /-- Nonnegativity of `expFamilyIntegrand` when `a x ≥ 0`. -/
lemma expFamilyIntegrand_nonneg {a : 𝒳 → ℝ} {T : 𝒳 → Fin q → ℝ} {η : Fin q → ℝ} {x : 𝒳}
    (ha : 0 ≤ a x) : 0 ≤ expFamilyIntegrand a T η x := mul_nonneg ha (Real.exp_pos _).le

/-- Measurability of `expFamilyIntegrand` when `a` and `T` are measurable. -/
lemma measurable_expFamilyIntegrand {a : 𝒳 → ℝ} {T : 𝒳 → Fin q → ℝ} (ha : Measurable a)
    (hT : Measurable T) (η : Fin q → ℝ) : Measurable (expFamilyIntegrand a T η) :=
  ha.mul (Real.continuous_exp.measurable.comp (Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply j).comp hT)))

/-- Partition function `Z(η) = ∫ x, expFamilyIntegrand a T η x ∂μ`. -/
noncomputable def partitionFn (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (η : Fin q → ℝ) : ℝ := ∫ x, expFamilyIntegrand a T η x ∂μ

lemma partitionFn_def (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ) (η : Fin q → ℝ) :
    partitionFn μ a T η = ∫ x, expFamilyIntegrand a T η x ∂μ := rfl

lemma partitionFn_apply (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ) (η : Fin q → ℝ) :
    partitionFn μ a T η = ∫ x, expFamilyIntegrand a T η x ∂μ := rfl

/-- Nonnegativity of `partitionFn` when `a` is everywhere nonnegative. -/
lemma partitionFn_nonneg (μ : Measure 𝒳) {a : 𝒳 → ℝ} (ha : ∀ x, 0 ≤ a x)
    (T : 𝒳 → Fin q → ℝ) (η : Fin q → ℝ) : 0 ≤ partitionFn μ a T η :=
  integral_nonneg fun x ↦ expFamilyIntegrand_nonneg (ha x)

/-- Log-partition (cumulant generating) function `A(η) = Real.log (partitionFn μ a T η)`. -/
noncomputable def logPartition (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (η : Fin q → ℝ) : ℝ := Real.log (partitionFn μ a T η)

lemma logPartition_def (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ) (η : Fin q → ℝ) :
    logPartition μ a T η = Real.log (partitionFn μ a T η) := rfl

lemma logPartition_apply (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ) (η : Fin q → ℝ) :
    logPartition μ a T η = Real.log (partitionFn μ a T η) := rfl

/-- Natural parameter domain
`{η | Integrable (expFamilyIntegrand a T η) μ ∧ 0 < partitionFn μ a T η}`. -/
def naturalParamDomain (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ) : Set (Fin q → ℝ) :=
  {η | Integrable (expFamilyIntegrand a T η) μ ∧ 0 < partitionFn μ a T η}

lemma naturalParamDomain_def (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ) :
    naturalParamDomain μ a T =
      {η | Integrable (expFamilyIntegrand a T η) μ ∧ 0 < partitionFn μ a T η} := rfl

@[simp, grind =] lemma mem_naturalParamDomain_iff (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (η : Fin q → ℝ) :
    η ∈ naturalParamDomain μ a T ↔
      Integrable (expFamilyIntegrand a T η) μ ∧ 0 < partitionFn μ a T η := Iff.rfl

/-- Convexity of `naturalParamDomain μ a T` when `a` is measurable and nonnegative and `T` is
measurable. -/
theorem convex_naturalParamDomain (μ : Measure 𝒳) {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) :
    Convex ℝ (naturalParamDomain μ a T) := by
  intro η₀ ⟨hη₀_int, hη₀_pos⟩ η₁ ⟨hη₁_int, _⟩ u v hu hv huv; set η : Fin q → ℝ := u • η₀ + v • η₁
  have hη_int : Integrable (expFamilyIntegrand a T η) μ := by
    refine Integrable.mono' ((hη₀_int.const_mul u).add (hη₁_int.const_mul v))
      (measurable_expFamilyIntegrand ha_meas hT η).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (expFamilyIntegrand_nonneg (ha_nn x))]
    have hsum : (∑ j : Fin q, η j * T x j) =
        u * (∑ j : Fin q, η₀ j * T x j) + v * (∑ j : Fin q, η₁ j * T x j) := by
      simp only [η, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]; exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun j _ ↦ by ring) (Finset.sum_congr rfl fun j _ ↦ by ring)
    have hexp : Real.exp (∑ j : Fin q, η j * T x j) ≤ u * Real.exp (∑ j : Fin q, η₀ j * T x j) +
        v * Real.exp (∑ j : Fin q, η₁ j * T x j) := by
      rw [hsum]; simpa only [smul_eq_mul] using convexOn_exp.2 (mem_univ _) (mem_univ _) hu hv huv
    calc expFamilyIntegrand a T η x = a x * Real.exp (∑ j : Fin q, η j * T x j) := rfl
      _ ≤ a x * (u * Real.exp (∑ j : Fin q, η₀ j * T x j) +
            v * Real.exp (∑ j : Fin q, η₁ j * T x j)) := mul_le_mul_of_nonneg_left hexp (ha_nn x)
      _ = u * expFamilyIntegrand a T η₀ x + v * expFamilyIntegrand a T η₁ x := by
        simp only [expFamilyIntegrand_apply]; ring
  refine ⟨hη_int, ?_⟩; by_contra! hle
  have hae0 : ∀ᵐ x ∂μ, expFamilyIntegrand a T η x = 0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x ↦ expFamilyIntegrand_nonneg (ha_nn x)) hη_int).mp
      (le_antisymm hle (partitionFn_nonneg μ ha_nn T η))
  have ha0 : ∀ᵐ x ∂μ, a x = 0 := hae0.mono fun x hx ↦ by
    rw [expFamilyIntegrand_apply, mul_eq_zero] at hx; exact hx.resolve_right (Real.exp_pos _).ne'
  exact hη₀_pos.ne' (integral_eq_zero_of_ae (ha0.mono fun x hx ↦
    show expFamilyIntegrand a T η₀ x = 0 by rw [expFamilyIntegrand_apply, hx, zero_mul]))

/-- Canonical exponential-family probability density `a(x) * exp (∑ j, η j * T x j - A(η))` with
respect to `μ`. -/
noncomputable def expFamilyPDFReal (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (η : Fin q → ℝ) (x : 𝒳) : ℝ :=
  a x * Real.exp (∑ j : Fin q, η j * T x j - logPartition μ a T η)

lemma expFamilyPDFReal_def (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ) (η : Fin q → ℝ) :
    expFamilyPDFReal μ a T η =
      fun x ↦ a x * Real.exp (∑ j : Fin q, η j * T x j - logPartition μ a T η) := rfl

@[simp, grind =] lemma expFamilyPDFReal_apply (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (η : Fin q → ℝ) (x : 𝒳) :
    expFamilyPDFReal μ a T η x =
      a x * Real.exp (∑ j : Fin q, η j * T x j - logPartition μ a T η) := rfl

/-- Nonnegativity of `expFamilyPDFReal` when `a x ≥ 0`. -/
lemma expFamilyPDFReal_nonneg (μ : Measure 𝒳) {a : 𝒳 → ℝ} (T : 𝒳 → Fin q → ℝ)
    (η : Fin q → ℝ) {x : 𝒳} (ha : 0 ≤ a x) : 0 ≤ expFamilyPDFReal μ a T η x :=
  mul_nonneg ha (Real.exp_pos _).le

/-- Measurability of `expFamilyPDFReal` when `a` and `T` are measurable. -/
lemma measurable_expFamilyPDFReal (μ : Measure 𝒳) {a : 𝒳 → ℝ} (ha : Measurable a)
    {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) (η : Fin q → ℝ) :
    Measurable (expFamilyPDFReal μ a T η) :=
  ha.mul (Real.continuous_exp.measurable.comp ((Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul ((measurable_pi_apply j).comp hT)).sub measurable_const))

/-- Normalized density identity `expFamilyPDFReal μ a T η x = expFamilyIntegrand a T η x /
partitionFn μ a T η`. -/
lemma expFamilyPDFReal_eq_div {μ : Measure 𝒳} {a : 𝒳 → ℝ} {T : 𝒳 → Fin q → ℝ}
    {η : Fin q → ℝ} (hη : η ∈ naturalParamDomain μ a T) (x : 𝒳) :
    expFamilyPDFReal μ a T η x = expFamilyIntegrand a T η x / partitionFn μ a T η := by
  rw [expFamilyPDFReal_apply, expFamilyIntegrand_apply, Real.exp_sub, logPartition_apply,
    Real.exp_log hη.2, mul_div_assoc']

/-- Integrability of `expFamilyPDFReal μ a T η` with respect to `μ`. -/
lemma integrable_expFamilyPDFReal {μ : Measure 𝒳} {a : 𝒳 → ℝ} {T : 𝒳 → Fin q → ℝ}
    {η : Fin q → ℝ} (hη : η ∈ naturalParamDomain μ a T) :
    Integrable (expFamilyPDFReal μ a T η) μ := by
  rw [show expFamilyPDFReal μ a T η = fun x ↦ expFamilyIntegrand a T η x / partitionFn μ a T η
    from funext (expFamilyPDFReal_eq_div hη)]; exact hη.1.div_const (partitionFn μ a T η)

/-- Total integral of `expFamilyPDFReal μ a T η` equals `1` for `η ∈ naturalParamDomain μ a T`. -/
theorem integral_expFamilyPDFReal_eq_one {μ : Measure 𝒳} {a : 𝒳 → ℝ} {T : 𝒳 → Fin q → ℝ}
    {η : Fin q → ℝ} (hη : η ∈ naturalParamDomain μ a T) :
    ∫ x, expFamilyPDFReal μ a T η x ∂μ = 1 := by
  rw [show expFamilyPDFReal μ a T η = fun x ↦ expFamilyIntegrand a T η x / partitionFn μ a T η
    from funext (expFamilyPDFReal_eq_div hη), integral_div, ← partitionFn_def, div_self hη.2.ne']

/-- Exponential-family probability measure `μ.withDensity (fun x ↦ ENNReal.ofReal
(expFamilyPDFReal μ a T η x))`. -/
noncomputable def expFamilyMeasure (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (η : Fin q → ℝ) : Measure 𝒳 :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (expFamilyPDFReal μ a T η x))

lemma expFamilyMeasure_def (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ) (η : Fin q → ℝ) :
    expFamilyMeasure μ a T η =
      μ.withDensity (fun x ↦ ENNReal.ofReal (expFamilyPDFReal μ a T η x)) := rfl

/-- `expFamilyMeasure μ a T η` is a probability measure for every `η ∈ naturalParamDomain μ a T`. -/
theorem isProbabilityMeasure_expFamilyMeasure {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} {η : Fin q → ℝ}
    (hη : η ∈ naturalParamDomain μ a T) :
    IsProbabilityMeasure (expFamilyMeasure μ a T η) := by
  refine ⟨?_⟩; rw [expFamilyMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (integrable_expFamilyPDFReal hη)
      (ae_of_all _ fun x ↦ expFamilyPDFReal_nonneg μ T η (ha_nn x)),
    integral_expFamilyPDFReal_eq_one hη, ENNReal.ofReal_one]

/-- Integrability equivalence against `expFamilyMeasure μ a T η`. -/
lemma integrable_expFamilyMeasure_iff {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) (η : Fin q → ℝ) {f : 𝒳 → ℝ} :
    Integrable f (expFamilyMeasure μ a T η) ↔
      Integrable (fun x ↦ expFamilyPDFReal μ a T η x * f x) μ := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (expFamilyPDFReal μ a T η x)) :=
    ENNReal.measurable_ofReal.comp (measurable_expFamilyPDFReal μ ha_meas hT η)
  rw [expFamilyMeasure_def,
    integrable_withDensity_iff hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrable_congr (ae_of_all _ fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (expFamilyPDFReal_nonneg μ T η (ha_nn x)), mul_comm])

/-- Integral identity against `expFamilyMeasure μ a T η`. -/
lemma integral_expFamilyMeasure_eq {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) (η : Fin q → ℝ) (f : 𝒳 → ℝ) :
    ∫ x, f x ∂expFamilyMeasure μ a T η = ∫ x, expFamilyPDFReal μ a T η x * f x ∂μ := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (expFamilyPDFReal μ a T η x)) :=
    ENNReal.measurable_ofReal.comp (measurable_expFamilyPDFReal μ ha_meas hT η)
  rw [expFamilyMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (expFamilyPDFReal_nonneg μ T η (ha_nn x)), smul_eq_mul])

/-- Unnormalized integral identity against `expFamilyMeasure μ a T η`. -/
lemma integral_expFamilyMeasure_eq_div {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {η : Fin q → ℝ} (hη : η ∈ naturalParamDomain μ a T) (f : 𝒳 → ℝ) :
    ∫ x, f x ∂expFamilyMeasure μ a T η =
      (partitionFn μ a T η)⁻¹ * ∫ x, expFamilyIntegrand a T η x * f x ∂μ := by
  rw [integral_expFamilyMeasure_eq ha_meas ha_nn hT η f, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [expFamilyPDFReal_eq_div hη x]; ring)

end CoreDefinitions

/-! ### Mean parameter map, covariance matrix, and minimality -/

section MeanCovMinimality

/-- Mean parameter map `μ_T(η)_j = ∫ x, T x j ∂expFamilyMeasure μ a T η`. -/
noncomputable def expFamilyMeanParam (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (η : Fin q → ℝ) (j : Fin q) : ℝ := ∫ x, T x j ∂expFamilyMeasure μ a T η

lemma expFamilyMeanParam_def (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ) (η : Fin q → ℝ) :
    expFamilyMeanParam μ a T η = fun j ↦ ∫ x, T x j ∂expFamilyMeasure μ a T η := rfl

@[simp, grind =] lemma expFamilyMeanParam_apply (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (η : Fin q → ℝ) (j : Fin q) :
    expFamilyMeanParam μ a T η j = ∫ x, T x j ∂expFamilyMeasure μ a T η := rfl

/-- Expression for `expFamilyMeanParam μ a T η j` as a normalized unnormalized moment. -/
lemma expFamilyMeanParam_eq_div {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {η : Fin q → ℝ} (hη : η ∈ naturalParamDomain μ a T) (j : Fin q) :
    expFamilyMeanParam μ a T η j =
      (partitionFn μ a T η)⁻¹ * ∫ x, T x j * expFamilyIntegrand a T η x ∂μ := by
  rw [expFamilyMeanParam_apply, integral_expFamilyMeasure_eq_div ha_meas ha_nn hT hη]
  simp_rw [mul_comm (expFamilyIntegrand a T η _) (T _ j)]

/-- Sufficient-statistic covariance matrix `Σ_T(η)_{i, j}` under `expFamilyMeasure μ a T η`. -/
noncomputable def expFamilyCovMatrix (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (η : Fin q → ℝ) (i j : Fin q) : ℝ := ∫ x, (T x i - expFamilyMeanParam μ a T η i) *
    (T x j - expFamilyMeanParam μ a T η j) ∂expFamilyMeasure μ a T η

lemma expFamilyCovMatrix_def (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ) (η : Fin q → ℝ) :
    expFamilyCovMatrix μ a T η = fun i j ↦ ∫ x, (T x i - expFamilyMeanParam μ a T η i) *
        (T x j - expFamilyMeanParam μ a T η j) ∂expFamilyMeasure μ a T η := rfl

@[simp, grind =] lemma expFamilyCovMatrix_apply (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (η : Fin q → ℝ) (i j : Fin q) :
    expFamilyCovMatrix μ a T η i j = ∫ x, (T x i - expFamilyMeanParam μ a T η i) *
        (T x j - expFamilyMeanParam μ a T η j) ∂expFamilyMeasure μ a T η := rfl

/-- Symmetry of the exponential-family covariance matrix. -/
lemma expFamilyCovMatrix_comm (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (η : Fin q → ℝ) (i j : Fin q) :
    expFamilyCovMatrix μ a T η i j = expFamilyCovMatrix μ a T η j i := by
  simp only [expFamilyCovMatrix_apply, mul_comm]

/-- Minimality predicate for an exponential family on `Ω`: no nonzero linear combination of the
coordinates of `T` is `expFamilyMeasure μ a T η`-almost surely constant for any `η ∈ Ω`. -/
def IsMinimalExpFamily (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (Ω : Set (Fin q → ℝ)) : Prop := ∀ η ∈ Ω, ∀ y : Fin q → ℝ,
    (∃ c : ℝ, ∀ᵐ x ∂expFamilyMeasure μ a T η, ∑ j : Fin q, y j * T x j = c) → y = 0

lemma isMinimalExpFamily_def (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (Ω : Set (Fin q → ℝ)) : IsMinimalExpFamily μ a T Ω = (∀ η ∈ Ω, ∀ y : Fin q → ℝ,
        (∃ c : ℝ, ∀ᵐ x ∂expFamilyMeasure μ a T η, ∑ j : Fin q, y j * T x j = c) → y = 0) := rfl

@[simp, grind =] lemma isMinimalExpFamily_iff (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (Ω : Set (Fin q → ℝ)) : IsMinimalExpFamily μ a T Ω ↔ ∀ η ∈ Ω, ∀ y : Fin q → ℝ,
        (∃ c : ℝ, ∀ᵐ x ∂expFamilyMeasure μ a T η, ∑ j : Fin q, y j * T x j = c) → y = 0 :=
  Iff.rfl

end MeanCovMinimality

/-! ### Moment integrability, covariance identities, and differentiation under the integral -/

section MomentsAndDerivatives

private lemma abs_pow_le_exp_add_exp_neg {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ^ m ≤ C * (Real.exp (δ * t) + Real.exp (-δ * t)) := by
  by_cases hm : m = 0
  · subst hm; refine ⟨1, zero_le_one, fun t ↦ ?_⟩; rw [pow_zero, one_mul]
    rcases le_total 0 t with ht | ht
    · linarith [Real.one_le_exp (mul_nonneg hδ.le ht), Real.exp_pos (-δ * t)]
    · have h1 : (1 : ℝ) ≤ Real.exp (-δ * t) := by
        rw [neg_mul, ← mul_neg]; exact Real.one_le_exp (mul_nonneg hδ.le (neg_nonneg.mpr ht))
      linarith [h1, Real.exp_pos (δ * t)]
  · set ε : ℝ := δ / (m : ℝ)
    have hε : 0 < ε := div_pos hδ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
    refine ⟨(ε⁻¹) ^ m, by positivity, fun t ↦ ?_⟩
    have hpow : (ε * |t|) ^ m ≤ Real.exp (δ * |t|) := by
      calc (ε * |t|) ^ m ≤ (Real.exp (ε * |t|)) ^ m := pow_le_pow_left₀ (by positivity)
            ((le_add_of_le_of_nonneg le_rfl zero_le_one).trans (Real.add_one_le_exp _)) m
        _ = Real.exp (δ * |t|) := by rw [← Real.exp_natCast_mul]; congr 1; simp only [ε]; field_simp
    have hexp_abs : Real.exp (δ * |t|) ≤ Real.exp (δ * t) + Real.exp (-δ * t) := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-δ * t)]
      · rw [abs_of_nonpos ht, mul_neg, ← neg_mul]; linarith [Real.exp_pos (δ * t)]
    calc |t| ^ m = (ε⁻¹) ^ m * (ε * |t|) ^ m := by
          rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow, one_mul]
      _ ≤ (ε⁻¹) ^ m * (Real.exp (δ * t) + Real.exp (-δ * t)) :=
        mul_le_mul_of_nonneg_left (hpow.trans hexp_abs) (by positivity)

omit [MeasurableSpace 𝒳] in
private lemma sum_add_smul_single (η : Fin q → ℝ) (t : ℝ) (j : Fin q) (v : Fin q → ℝ) :
    (∑ k : Fin q, (η k + (t • Pi.single (M := fun _ : Fin q ↦ ℝ) j (1 : ℝ)) k) * v k) =
      (∑ k : Fin q, η k * v k) + t * v j := by
  simp only [Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  congr 1; rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
    (fun hm ↦ absurd (Finset.mem_univ j) hm)]; simp

/-- Polynomial moments `|T x j| ^ m * expFamilyIntegrand a T η x` are `μ`-integrable on any open
subset `Ω ⊆ naturalParamDomain μ a T`. -/
theorem integrable_abs_coord_mul_expFamilyIntegrand {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    {η : Fin q → ℝ} (hη : η ∈ Ω) (j : Fin q) (m : ℕ) :
    Integrable (fun x ↦ |T x j| ^ m * expFamilyIntegrand a T η x) μ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ η hη
  set δ : ℝ := r / 2; have hδ : 0 < δ := half_pos hr
  have hnorm_single : ‖δ • Pi.single j (1 : ℝ)‖ ≤ δ := by
    rw [pi_norm_le_iff_of_nonneg hδ.le]
    intro i; by_cases hij : i = j <;> simp [hij, abs_of_pos hδ, hδ.le]
  set η_pos : Fin q → ℝ := η + δ • Pi.single j (1 : ℝ)
  set η_neg : Fin q → ℝ := η + (-δ) • Pi.single j (1 : ℝ)
  have hηp_mem : η_pos ∈ naturalParamDomain μ a T := hΩ_sub (hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hnorm_single.trans_lt (half_lt_self hr)))
  have hηn_mem : η_neg ∈ naturalParamDomain μ a T := hΩ_sub (hball (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, neg_smul, norm_neg]
    exact hnorm_single.trans_lt (half_lt_self hr)))
  obtain ⟨C, _, hC⟩ := abs_pow_le_exp_add_exp_neg hδ m
  refine Integrable.mono' ((hηp_mem.1.add hηn_mem.1).const_mul C)
    (((continuous_abs.measurable.comp ((measurable_pi_apply j).comp hT)).pow_const m).mul
      (measurable_expFamilyIntegrand ha_meas hT η)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) m)
    (expFamilyIntegrand_nonneg (ha_nn x)))]
  have hexp_sum : expFamilyIntegrand a T η x * (Real.exp (δ * T x j) + Real.exp (-δ * T x j)) =
      expFamilyIntegrand a T η_pos x + expFamilyIntegrand a T η_neg x := by
    rw [expFamilyIntegrand_apply, expFamilyIntegrand_apply, expFamilyIntegrand_apply]
    dsimp only [η_pos, η_neg, Pi.add_apply]
    rw [sum_add_smul_single, sum_add_smul_single, Real.exp_add, Real.exp_add]; ring
  calc |T x j| ^ m * expFamilyIntegrand a T η x
      ≤ C * (Real.exp (δ * T x j) + Real.exp (-δ * T x j)) * expFamilyIntegrand a T η x :=
        mul_le_mul_of_nonneg_right (hC (T x j)) (expFamilyIntegrand_nonneg (ha_nn x))
    _ = C * (expFamilyIntegrand a T η_pos x + expFamilyIntegrand a T η_neg x) := by
        rw [mul_assoc, mul_comm (Real.exp (δ * T x j) + Real.exp (-δ * T x j)), hexp_sum]

private lemma integrable_coord_mul_expFamilyIntegrand {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    {η : Fin q → ℝ} (hη : η ∈ Ω) (j : Fin q) :
    Integrable (fun x ↦ T x j * expFamilyIntegrand a T η x) μ :=
  Integrable.mono' (integrable_abs_coord_mul_expFamilyIntegrand ha_meas ha_nn hT hΩ hΩ_sub hη j 1)
    (((measurable_pi_apply j).comp hT).mul
      (measurable_expFamilyIntegrand ha_meas hT η)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [norm_mul, pow_one, Real.norm_eq_abs,
        Real.norm_of_nonneg (expFamilyIntegrand_nonneg (ha_nn x))])

private lemma integrable_coord_mul_coord_mul_expFamilyIntegrand {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    {η : Fin q → ℝ} (hη : η ∈ Ω) (i j : Fin q) :
    Integrable (fun x ↦ T x i * T x j * expFamilyIntegrand a T η x) μ := by
  refine Integrable.mono'
    ((integrable_abs_coord_mul_expFamilyIntegrand ha_meas ha_nn hT hΩ hΩ_sub hη i 2).add
      (integrable_abs_coord_mul_expFamilyIntegrand ha_meas ha_nn hT hΩ hΩ_sub hη j 2))
    ((((measurable_pi_apply i).comp hT).mul ((measurable_pi_apply j).comp hT)).mul
      (measurable_expFamilyIntegrand ha_meas hT η)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_of_nonneg (expFamilyIntegrand_nonneg (ha_nn x))]
  have hsq : |T x i| * |T x j| ≤ |T x i| ^ 2 + |T x j| ^ 2 := by
    rcases le_total |T x i| |T x j| with h | h <;> nlinarith [sq_nonneg |T x i|, sq_nonneg |T x j|]
  dsimp only [Pi.add_apply]; nlinarith [expFamilyIntegrand_nonneg (η := η) (T := T) (ha_nn x)]

/-- Integrability of `T x j` under `expFamilyMeasure μ a T η`. -/
theorem integrable_coord_expFamilyMeasure {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η : Fin q → ℝ} (hη : η ∈ Ω)
    (j : Fin q) :
    Integrable (fun x ↦ T x j) (expFamilyMeasure μ a T η) := by
  rw [integrable_expFamilyMeasure_iff ha_meas ha_nn hT η, show (fun x ↦ expFamilyPDFReal μ a T η x *
      T x j) = fun x ↦ (partitionFn μ a T η)⁻¹ * (T x j * expFamilyIntegrand a T η x)
    from funext fun x ↦ by rw [expFamilyPDFReal_eq_div (hΩ_sub hη) x]; ring]
  exact (integrable_coord_mul_expFamilyIntegrand ha_meas ha_nn hT hΩ hΩ_sub hη j).const_mul _

/-- Integrability of quadratic products `T x i * T x j` under `expFamilyMeasure μ a T η`. -/
theorem integrable_coord_mul_coord_expFamilyMeasure {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    {η : Fin q → ℝ} (hη : η ∈ Ω) (i j : Fin q) :
    Integrable (fun x ↦ T x i * T x j) (expFamilyMeasure μ a T η) := by
  rw [integrable_expFamilyMeasure_iff ha_meas ha_nn hT η, show (fun x ↦ expFamilyPDFReal μ a T η x *
      (T x i * T x j)) = fun x ↦ (partitionFn μ a T η)⁻¹ *
      (T x i * T x j * expFamilyIntegrand a T η x)
    from funext fun x ↦ by rw [expFamilyPDFReal_eq_div (hΩ_sub hη) x]; ring]
  exact (integrable_coord_mul_coord_mul_expFamilyIntegrand
    ha_meas ha_nn hT hΩ hΩ_sub hη i j).const_mul _

/-- Second-moment formula for `expFamilyCovMatrix μ a T η i j`. -/
theorem expFamilyCovMatrix_eq_integral_mul_sub {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    {η : Fin q → ℝ} (hη : η ∈ Ω) (i j : Fin q) :
    expFamilyCovMatrix μ a T η i j = (∫ x, T x i * T x j ∂expFamilyMeasure μ a T η) -
        expFamilyMeanParam μ a T η i * expFamilyMeanParam μ a T η j := by
  have hprob := isProbabilityMeasure_expFamilyMeasure ha_nn (hΩ_sub hη)
  have hi := integrable_coord_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη i
  have hj := integrable_coord_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη j
  have hij := integrable_coord_mul_coord_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη i j
  let μi := expFamilyMeanParam μ a T η i; let μj := expFamilyMeanParam μ a T η j
  have h1 : Integrable (fun x ↦ T x i * T x j - μi * T x j) (expFamilyMeasure μ a T η) :=
    hij.sub (hj.const_mul μi)
  have h2 : Integrable (fun x ↦ μj * T x i - μi * μj) (expFamilyMeasure μ a T η) :=
    (hi.const_mul μj).sub (integrable_const _)
  rw [expFamilyCovMatrix_apply]; change ∫ x, (T x i - μi) * (T x j - μj) ∂_ = _
  rw [show (fun x ↦ (T x i - μi) * (T x j - μj)) =
      fun x ↦ (T x i * T x j - μi * T x j) - (μj * T x i - μi * μj) from funext fun x ↦ by ring,
    integral_sub h1 h2, integral_sub hij (hj.const_mul μi),
    integral_sub (hi.const_mul μj) (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, μi, μj,
    expFamilyMeanParam_apply]; ring

private lemma integrable_centered_quad_term {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η : Fin q → ℝ} (hη : η ∈ Ω)
    (y : Fin q → ℝ) (i j : Fin q) :
    Integrable (fun x ↦ y i * ((T x i - expFamilyMeanParam μ a T η i) *
      (T x j - expFamilyMeanParam μ a T η j)) * y j) (expFamilyMeasure μ a T η) := by
  have hprob := isProbabilityMeasure_expFamilyMeasure ha_nn (hΩ_sub hη)
  have hi := integrable_coord_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη i
  have hj := integrable_coord_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη j
  have hij := integrable_coord_mul_coord_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη i j
  set μT := expFamilyMeanParam μ a T η
  rw [show (fun x ↦ y i * ((T x i - μT i) * (T x j - μT j)) * y j) =
      fun x ↦ (y i * y j) * ((T x i * T x j - μT i * T x j) - (μT j * T x i - μT i * μT j))
    from funext fun x ↦ by ring]
  exact ((hij.sub (hj.const_mul (μT i))).sub
    ((hi.const_mul (μT j)).sub (integrable_const _))).const_mul _

omit [MeasurableSpace 𝒳] in
private lemma centered_quad_sq_eq (T : 𝒳 → Fin q → ℝ) (μT y : Fin q → ℝ) (x : 𝒳) :
    (∑ j : Fin q, y j * (T x j - μT j)) ^ 2 =
      ∑ i : Fin q, ∑ j : Fin q, y i * ((T x i - μT i) * (T x j - μT j)) * y j := by
  rw [sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form identity expressing `∑ i, ∑ j, y i * expFamilyCovMatrix μ a T η i j * y j` as
the variance of `∑ j, y j * T x j` under `expFamilyMeasure μ a T η`. -/
theorem dotProduct_mulVec_expFamilyCovMatrix {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    {η : Fin q → ℝ} (hη : η ∈ Ω) (y : Fin q → ℝ) :
    ∑ i : Fin q, ∑ j : Fin q, y i * expFamilyCovMatrix μ a T η i j * y j =
      ∫ x, (∑ j : Fin q, y j * (T x j - expFamilyMeanParam μ a T η j)) ^ 2
        ∂expFamilyMeasure μ a T η := by
  have hint_ij := integrable_centered_quad_term ha_meas ha_nn hT hΩ hΩ_sub hη y
  have hpull : ∀ i j : Fin q, y i * expFamilyCovMatrix μ a T η i j * y j =
      ∫ x, y i * ((T x i - expFamilyMeanParam μ a T η i) *
        (T x j - expFamilyMeanParam μ a T η j)) * y j ∂expFamilyMeasure μ a T η := by
    intro i j; rw [expFamilyCovMatrix_apply, ← integral_const_mul, ← integral_mul_const]
  simp_rw [hpull]
  rw [Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j).symm,
    ← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  exact integral_congr_ae (ae_of_all _ fun x ↦ (centered_quad_sq_eq T _ y x).symm)

/-- Positive semidefiniteness of the exponential-family covariance matrix. -/
theorem dotProduct_mulVec_expFamilyCovMatrix_nonneg {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    {η : Fin q → ℝ} (hη : η ∈ Ω) (y : Fin q → ℝ) :
    0 ≤ ∑ i : Fin q, ∑ j : Fin q, y i * expFamilyCovMatrix μ a T η i j * y j := by
  rw [dotProduct_mulVec_expFamilyCovMatrix ha_meas ha_nn hT hΩ hΩ_sub hη y]
  exact integral_nonneg fun x ↦ sq_nonneg _

/-- Positive definiteness of the covariance matrix on open parameter domains of a minimal
exponential family. -/
theorem posDef_expFamilyCovMatrix_of_minimal {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    (hmin : IsMinimalExpFamily μ a T Ω) {η : Fin q → ℝ} (hη : η ∈ Ω) {y : Fin q → ℝ}
    (hy : y ≠ 0) :
    0 < ∑ i : Fin q, ∑ j : Fin q, y i * expFamilyCovMatrix μ a T η i j * y j := by
  by_contra! hle
  have h0 : ∑ i : Fin q, ∑ j : Fin q, y i * expFamilyCovMatrix μ a T η i j * y j = 0 :=
    le_antisymm hle (dotProduct_mulVec_expFamilyCovMatrix_nonneg ha_meas ha_nn hT hΩ hΩ_sub hη y)
  rw [dotProduct_mulVec_expFamilyCovMatrix ha_meas ha_nn hT hΩ hΩ_sub hη y] at h0
  set P := expFamilyMeasure μ a T η; set μT := expFamilyMeanParam μ a T η
  have hint_sq : Integrable (fun x ↦ (∑ j : Fin q, y j * (T x j - μT j)) ^ 2) P := by
    simp_rw [centered_quad_sq_eq T μT y]
    exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      integrable_centered_quad_term ha_meas ha_nn hT hΩ hΩ_sub hη y i j
  have hae0 : ∀ᵐ x ∂P, (∑ j : Fin q, y j * (T x j - μT j)) ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg _) hint_sq).mp h0
  have hae_const : ∀ᵐ x ∂P, ∑ j : Fin q, y j * T x j = ∑ j : Fin q, y j * μT j :=
    hae0.mono fun x hx ↦ by
      rw [sq_eq_zero_iff] at hx
      simp only [mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hx; exact hx
  exact hy (hmin η hη y ⟨∑ j : Fin q, y j * μT j, hae_const⟩)

private noncomputable def suffStatLinear (T : 𝒳 → Fin q → ℝ) (x : 𝒳) : (Fin q → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin q, T x j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j

omit [MeasurableSpace 𝒳] in
private lemma suffStatLinear_apply (T : 𝒳 → Fin q → ℝ) (x : 𝒳) (y : Fin q → ℝ) :
    suffStatLinear T x y = ∑ j : Fin q, y j * T x j := by
  simp only [suffStatLinear, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, mul_comm]

omit [MeasurableSpace 𝒳] in
private lemma smul_suffStatLinear_eq (c : ℝ) (T : 𝒳 → Fin q → ℝ) (x : 𝒳) :
    c • suffStatLinear T x = ∑ j : Fin q, (T x j * c) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j := by
  ext y; rw [smul_apply, suffStatLinear_apply]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

omit [MeasurableSpace 𝒳] in
private lemma hasFDerivAt_expFamilyIntegrand (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (η : Fin q → ℝ) (x : 𝒳) :
    HasFDerivAt (fun η' ↦ expFamilyIntegrand a T η' x)
      (expFamilyIntegrand a T η x • suffStatLinear T x) η := by
  have hlin : HasFDerivAt (fun η' : Fin q → ℝ ↦ ∑ j : Fin q, η' j * T x j)
      (suffStatLinear T x) η := by
    rw [show (fun η' : Fin q → ℝ ↦ ∑ j : Fin q, η' j * T x j) = fun η' ↦ suffStatLinear T x η'
      from funext fun η' ↦ (suffStatLinear_apply T x η').symm]
    exact (suffStatLinear T x).hasFDerivAt
  simpa only [expFamilyIntegrand_apply, smul_smul] using hlin.exp.const_mul (a x)

omit [MeasurableSpace 𝒳] in private lemma norm_suffStatLinear_le (T : 𝒳 → Fin q → ℝ) (x : 𝒳) :
    ‖suffStatLinear T x‖ ≤ ∑ j : Fin q, |T x j| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]; refine mul_le_of_le_one_right (abs_nonneg _)
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_)
  rw [one_mul, ContinuousLinearMap.proj_apply]; exact norm_le_pi_norm y j

private def cornerEta (η₀ : Fin q → ℝ) (δ : ℝ) (s : Finset (Fin q)) : Fin q → ℝ :=
  fun j ↦ η₀ j + if j ∈ s then δ else -δ

omit [MeasurableSpace 𝒳] in
private lemma cornerEta_mem_of_ball {Ω : Set (Fin q → ℝ)} {η : Fin q → ℝ} {r δ : ℝ}
    (hball : Metric.ball η r ⊆ Ω) (hδ : 0 ≤ δ) (h3 : 3 * δ ≤ r) (hpos : 0 < r)
    (s : Finset (Fin q)) : cornerEta η δ s ∈ Ω := by
  have hnorm : ‖cornerEta η δ s - η‖ ≤ δ := by
    rw [pi_norm_le_iff_of_nonneg hδ]; intro j
    simp only [cornerEta, Pi.sub_apply, add_sub_cancel_left]; split_ifs <;> simp [abs_of_nonneg hδ]
  exact hball (by rw [mem_ball, dist_eq_norm]; exact hnorm.trans_lt (by linarith))

omit [MeasurableSpace 𝒳] in
private lemma expFamilyIntegrand_le_sum_cornerEta {a : 𝒳 → ℝ} (ha_nn : ∀ x, 0 ≤ a x)
    (T : 𝒳 → Fin q → ℝ) {η₀ η : Fin q → ℝ} {δ : ℝ} (hη : ‖η - η₀‖ ≤ δ) (x : 𝒳) :
    expFamilyIntegrand a T η x ≤ ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
        expFamilyIntegrand a T (cornerEta η₀ δ s) x := by
  have hcoord : ∀ j : Fin q,
      Real.exp ((η j - η₀ j) * T x j) ≤ Real.exp (δ * T x j) + Real.exp (-δ * T x j) := by
    intro j; have hj : |η j - η₀ j| ≤ δ := (norm_le_pi_norm (η - η₀) j).trans hη
    rcases le_total 0 (T x j) with ht | ht
    · linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hj) ht),
        Real.exp_pos (-δ * T x j)]
    · have hneg : -(η j - η₀ j) ≤ δ := (neg_le_abs _).trans hj
      linarith [Real.exp_le_exp.mpr (by nlinarith : (η j - η₀ j) * T x j ≤ -δ * T x j),
        Real.exp_pos (δ * T x j)]
  have hprod : Real.exp (∑ j : Fin q, (η j - η₀ j) * T x j) ≤
      ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
        Real.exp (∑ j : Fin q, (if j ∈ s then δ else -δ) * T x j) := by
    rw [Real.exp_sum]
    calc ∏ j : Fin q, Real.exp ((η j - η₀ j) * T x j)
        ≤ ∏ j : Fin q, (Real.exp (δ * T x j) + Real.exp (-δ * T x j)) :=
          Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) (fun j _ ↦ hcoord j)
      _ = ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
            (∏ j ∈ s, Real.exp (δ * T x j)) * (∏ j ∈ Finset.univ \ s, Real.exp (-δ * T x j)) :=
          Finset.prod_add (fun j ↦ Real.exp (δ * T x j)) (fun j ↦ Real.exp (-δ * T x j)) _
      _ = ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
            Real.exp (∑ j : Fin q, (if j ∈ s then δ else -δ) * T x j) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]; congr 1
          rw [← Finset.sum_sdiff (Finset.mem_powerset.mp hs), add_comm]; exact congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_sdiff.mp hj).2])
            (Finset.sum_congr rfl fun j hj ↦ by simp [hj])
  calc expFamilyIntegrand a T η x
      = expFamilyIntegrand a T η₀ x * Real.exp (∑ j : Fin q, (η j - η₀ j) * T x j) := by
        simp only [expFamilyIntegrand_apply, mul_assoc, ← Real.exp_add, ← Finset.sum_add_distrib]
        congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ expFamilyIntegrand a T η₀ x * ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
          Real.exp (∑ j : Fin q, (if j ∈ s then δ else -δ) * T x j) :=
        mul_le_mul_of_nonneg_left hprod (expFamilyIntegrand_nonneg (ha_nn x))
    _ = ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
          expFamilyIntegrand a T (cornerEta η₀ δ s) x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [expFamilyIntegrand_apply, cornerEta, mul_assoc, ← Real.exp_add,
          ← Finset.sum_add_distrib]; congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma aesm_and_integral_proj_sum {μ : Measure 𝒳} {c : Fin q → 𝒳 → ℝ}
    (hc : ∀ j, Integrable (c j) μ) : AEStronglyMeasurable (fun x ↦ ∑ j : Fin q, c j x •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j) μ ∧
      (∫ x, ∑ j : Fin q, c j x •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j ∂μ) =
        ∑ j : Fin q, (∫ x, c j x ∂μ) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j := by
  refine ⟨?_, ?_⟩
  · classical
    induction (Finset.univ : Finset (Fin q)) using Finset.induction_on with
    | empty => exact aestronglyMeasurable_zero
    | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]; exact ((hc j).aestronglyMeasurable.smul_const _).add ih
  · rw [integral_finsetSum Finset.univ fun j _ ↦ (hc j).smul_const _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_smul_const _ _

omit [MeasurableSpace 𝒳] in
private lemma hasDerivAt_update_of_hasFDerivAt_proj {f : (Fin q → ℝ) → ℝ} {c : Fin q → ℝ}
    {η : Fin q → ℝ} (hf : HasFDerivAt f (∑ k : Fin q, c k •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) k) η) (j : Fin q) :
    HasDerivAt (fun t ↦ f (Function.update η j t)) (c j) (η j) := by
  rw [← Function.update_eq_self j η] at hf
  refine (hf.comp (η j) (hasFDerivAt_update η (η j))).hasDerivAt.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.pi_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
    (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]; simp

private lemma integrable_cornerEta_sum_mul {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η : Fin q → ℝ} {r δ : ℝ}
    (hball : Metric.ball η r ⊆ Ω) (hδ : 0 ≤ δ) (h3 : 3 * δ ≤ r) (hr : 0 < r)
    (j : Fin q) (m : ℕ) : Integrable (fun x ↦ ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
      |T x j| ^ m * expFamilyIntegrand a T (cornerEta η δ s) x) μ :=
  integrable_finsetSum _ fun s _ ↦ integrable_abs_coord_mul_expFamilyIntegrand ha_meas ha_nn
    hT hΩ hΩ_sub (cornerEta_mem_of_ball hball hδ h3 hr s) j m

/-- Fréchet differentiability of `partitionFn μ a T` on any open subset
`Ω ⊆ naturalParamDomain μ a T`. -/
theorem hasFDerivAt_partitionFn {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η : Fin q → ℝ} (hη : η ∈ Ω) :
    HasFDerivAt (partitionFn μ a T) (∑ j : Fin q, (∫ x, T x j * expFamilyIntegrand a T η x ∂μ) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j) η := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ η hη
  set δ : ℝ := r / 3; have hδ : 0 < δ := by positivity
  have h3δ : 3 * δ ≤ r := by dsimp only [δ]; linarith
  let F : (Fin q → ℝ) → 𝒳 → ℝ := fun η' x ↦ expFamilyIntegrand a T η' x
  let F' : (Fin q → ℝ) → 𝒳 → (Fin q → ℝ) →L[ℝ] ℝ :=
    fun η' x ↦ expFamilyIntegrand a T η' x • suffStatLinear T x
  let bound : 𝒳 → ℝ := fun x ↦ ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
    ∑ j : Fin q, |T x j| * expFamilyIntegrand a T (cornerEta η δ s) x
  have hF_meas : ∀ᶠ η' in 𝓝 η, AEStronglyMeasurable (F η') μ := Eventually.of_forall fun η' ↦
      (measurable_expFamilyIntegrand ha_meas hT η').aestronglyMeasurable
  have hF'_eq : F' η = fun x ↦ ∑ j : Fin q, (T x j * expFamilyIntegrand a T η x) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j :=
    funext fun x ↦ smul_suffStatLinear_eq (expFamilyIntegrand a T η x) T x
  obtain ⟨hF'_meas, hint_eq⟩ := aesm_and_integral_proj_sum
    (integrable_coord_mul_expFamilyIntegrand ha_meas ha_nn hT hΩ hΩ_sub hη)
  rw [← hF'_eq] at hF'_meas hint_eq
  have h_bound : ∀ᵐ x ∂μ, ∀ η' ∈ Metric.ball η δ, ‖F' η' x‖ ≤ bound x := by
    refine ae_of_all _ fun x η' hη' ↦ ?_; rw [mem_ball, dist_eq_norm] at hη'
    calc ‖F' η' x‖ = expFamilyIntegrand a T η' x * ‖suffStatLinear T x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (expFamilyIntegrand_nonneg (ha_nn x))]
      _ ≤ (∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
            expFamilyIntegrand a T (cornerEta η δ s) x) * ∑ j : Fin q, |T x j| :=
          mul_le_mul (expFamilyIntegrand_le_sum_cornerEta ha_nn T hη'.le x)
            (norm_suffStatLinear_le T x) (norm_nonneg _)
            (Finset.sum_nonneg fun s _ ↦ expFamilyIntegrand_nonneg (ha_nn x))
      _ = bound x := by
          dsimp only [bound]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have h_bound_int : Integrable bound μ := by
    simp_rw [bound, Finset.sum_comm (s := (Finset.univ : Finset (Fin q)).powerset)]
    exact integrable_finsetSum _ fun j _ ↦ by
      simpa only [pow_one] using integrable_cornerEta_sum_mul ha_meas ha_nn hT hΩ hΩ_sub hball
        hδ.le h3δ hr j 1
  have h_res := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds η hδ) hF_meas
    (hΩ_sub hη).1 hF'_meas h_bound h_bound_int
    (ae_of_all _ fun x η' _ ↦ hasFDerivAt_expFamilyIntegrand a T η' x)
  rwa [hint_eq] at h_res

/-- Partial derivative of `partitionFn μ a T` along coordinate `j` at `η ∈ Ω`. -/
theorem hasDerivAt_partitionFn_update {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η : Fin q → ℝ} (hη : η ∈ Ω)
    (j : Fin q) :
    HasDerivAt (fun t ↦ partitionFn μ a T (Function.update η j t))
      (∫ x, T x j * expFamilyIntegrand a T η x ∂μ) (η j) :=
  hasDerivAt_update_of_hasFDerivAt_proj (hasFDerivAt_partitionFn ha_meas ha_nn hT hΩ hΩ_sub hη) j

/-- Fréchet differentiability of `logPartition μ a T` on any open subset
`Ω ⊆ naturalParamDomain μ a T`, with gradient given by `expFamilyMeanParam μ a T η`. -/
theorem hasFDerivAt_logPartition {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η : Fin q → ℝ} (hη : η ∈ Ω) :
    HasFDerivAt (logPartition μ a T) (∑ j : Fin q, expFamilyMeanParam μ a T η j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j) η := by
  have hlog := (hasFDerivAt_partitionFn ha_meas ha_nn hT hΩ hΩ_sub hη).log (hΩ_sub hη).2.ne'
  refine hlog.congr_fderiv ?_
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, ← expFamilyMeanParam_eq_div ha_meas ha_nn hT (hΩ_sub hη) j]

/-- Partial derivative identity `HasDerivAt (fun t ↦ logPartition μ a T (Function.update η j t))
(expFamilyMeanParam μ a T η j) (η j)`. -/
theorem partialDeriv_logPartition_eq_meanParam {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    {η : Fin q → ℝ} (hη : η ∈ Ω) (j : Fin q) :
    HasDerivAt (fun t ↦ logPartition μ a T (Function.update η j t))
      (expFamilyMeanParam μ a T η j) (η j) :=
  hasDerivAt_update_of_hasFDerivAt_proj (hasFDerivAt_logPartition ha_meas ha_nn hT hΩ hΩ_sub hη) j

/-- Fréchet differentiability of the `j`-th mean parameter `η' ↦ expFamilyMeanParam μ a T η' j`
on any open subset `Ω ⊆ naturalParamDomain μ a T`. -/
theorem hasFDerivAt_expFamilyMeanParam {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η : Fin q → ℝ} (hη : η ∈ Ω)
    (j : Fin q) :
    HasFDerivAt (fun η' ↦ expFamilyMeanParam μ a T η' j)
      (∑ i : Fin q, expFamilyCovMatrix μ a T η i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) i) η := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ η hη
  set δ : ℝ := r / 3; have hδ : 0 < δ := by positivity
  have h3δ : 3 * δ ≤ r := by dsimp only [δ]; linarith
  let M : (Fin q → ℝ) → ℝ := fun η' ↦ ∫ x, T x j * expFamilyIntegrand a T η' x ∂μ
  let G : (Fin q → ℝ) → 𝒳 → ℝ := fun η' x ↦ T x j * expFamilyIntegrand a T η' x
  let G' : (Fin q → ℝ) → 𝒳 → (Fin q → ℝ) →L[ℝ] ℝ :=
    fun η' x ↦ (T x j * expFamilyIntegrand a T η' x) • suffStatLinear T x
  let bound : 𝒳 → ℝ := fun x ↦ ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
    ∑ i : Fin q, (|T x j| ^ 2 + |T x i| ^ 2) * expFamilyIntegrand a T (cornerEta η δ s) x
  have hG_meas : ∀ᶠ η' in 𝓝 η, AEStronglyMeasurable (G η') μ := Eventually.of_forall fun η' ↦
      (((measurable_pi_apply j).comp hT).mul
        (measurable_expFamilyIntegrand ha_meas hT η')).aestronglyMeasurable
  have hG'_eq : G' η = fun x ↦ ∑ i : Fin q, (T x j * T x i * expFamilyIntegrand a T η x) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) i := by
    ext x y; simp only [G', smul_suffStatLinear_eq, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨hG'_meas, hM'_eq⟩ := aesm_and_integral_proj_sum
    (integrable_coord_mul_coord_mul_expFamilyIntegrand ha_meas ha_nn hT hΩ hΩ_sub hη j)
  rw [← hG'_eq] at hG'_meas hM'_eq
  have h_bound : ∀ᵐ x ∂μ, ∀ η' ∈ Metric.ball η δ, ‖G' η' x‖ ≤ bound x := by
    refine ae_of_all _ fun x η' hη' ↦ ?_; rw [mem_ball, dist_eq_norm] at hη'
    have h1 : |T x j| * ‖suffStatLinear T x‖ ≤ ∑ i : Fin q, (|T x j| ^ 2 + |T x i| ^ 2) := by
      calc |T x j| * ‖suffStatLinear T x‖ ≤ |T x j| * ∑ i : Fin q, |T x i| :=
            mul_le_mul_of_nonneg_left (norm_suffStatLinear_le T x) (abs_nonneg _)
        _ = ∑ i : Fin q, |T x j| * |T x i| := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin q, (|T x j| ^ 2 + |T x i| ^ 2) := Finset.sum_le_sum fun i _ ↦ by
            rcases le_total |T x j| |T x i| with hij | hij <;>
              nlinarith [sq_nonneg |T x j|, sq_nonneg |T x i|]
    calc ‖G' η' x‖ = |T x j| * ‖suffStatLinear T x‖ * expFamilyIntegrand a T η' x := by
          rw [norm_smul, norm_mul, Real.norm_eq_abs,
            Real.norm_of_nonneg (expFamilyIntegrand_nonneg (ha_nn x))]; ring
      _ ≤ (∑ i : Fin q, (|T x j| ^ 2 + |T x i| ^ 2)) *
            ∑ s ∈ (Finset.univ : Finset (Fin q)).powerset,
              expFamilyIntegrand a T (cornerEta η δ s) x :=
          mul_le_mul h1 (expFamilyIntegrand_le_sum_cornerEta ha_nn T hη'.le x)
            (expFamilyIntegrand_nonneg (ha_nn x)) (by positivity)
      _ = bound x := by
          dsimp only [bound]; rw [Finset.sum_mul, Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have h_bound_int : Integrable bound μ := by
    simp_rw [bound, Finset.sum_comm (s := (Finset.univ : Finset (Fin q)).powerset)]
    refine integrable_finsetSum _ fun i _ ↦ ?_
    simp_rw [add_mul, Finset.sum_add_distrib]
    exact (integrable_cornerEta_sum_mul ha_meas ha_nn hT hΩ hΩ_sub hball hδ.le h3δ hr j 2).add
      (integrable_cornerEta_sum_mul ha_meas ha_nn hT hΩ hΩ_sub hball hδ.le h3δ hr i 2)
  have h_diff : ∀ᵐ x ∂μ, ∀ η' ∈ Metric.ball η δ, HasFDerivAt (G · x) (G' η' x) η' := by
    refine ae_of_all _ fun x η' _ ↦ ?_
    convert (hasFDerivAt_expFamilyIntegrand a T η' x).const_mul (T x j) using 1
    ext y; simp only [G', smul_apply, smul_eq_mul]; ring
  have hM := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds η hδ) hG_meas
    (integrable_coord_mul_expFamilyIntegrand ha_meas ha_nn hT hΩ hΩ_sub hη j)
    hG'_meas h_bound h_bound_int h_diff
  have hZ := hasFDerivAt_partitionFn ha_meas ha_nn hT hΩ hΩ_sub hη
  have hZ_pos : 0 < partitionFn μ a T η := (hΩ_sub hη).2
  have hquot := ((hasDerivAt_inv hZ_pos.ne').comp_hasFDerivAt η hZ).mul hM
  have h_ev : (fun η' ↦ (partitionFn μ a T η')⁻¹ * M η') =ᶠ[𝓝 η]
      fun η' ↦ expFamilyMeanParam μ a T η' j := by
    filter_upwards [hΩ.mem_nhds hη] with η' hη'
    exact (expFamilyMeanParam_eq_div ha_meas ha_nn hT (hΩ_sub hη') j).symm
  refine (hquot.congr_of_eventuallyEq h_ev.symm).congr_fderiv ?_
  rw [hM'_eq, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, smul_smul, smul_smul, ← add_smul]; congr 1
  rw [expFamilyCovMatrix_eq_integral_mul_sub ha_meas ha_nn hT hΩ hΩ_sub hη i j,
    integral_expFamilyMeasure_eq_div ha_meas ha_nn hT (hΩ_sub hη),
    expFamilyMeanParam_eq_div ha_meas ha_nn hT (hΩ_sub hη) i,
    expFamilyMeanParam_eq_div ha_meas ha_nn hT (hΩ_sub hη) j,
    show (∫ x, expFamilyIntegrand a T η x * (T x i * T x j) ∂μ) =
      ∫ x, T x j * T x i * expFamilyIntegrand a T η x ∂μ
      from integral_congr_ae (ae_of_all _ fun x ↦ by ring)]
  have hZ_ne : partitionFn μ a T η ≠ 0 := hZ_pos.ne'
  dsimp only [Function.comp_def, M]; field_simp; ring

/-- Partial derivative identity `HasDerivAt (fun t ↦ expFamilyMeanParam μ a T
(Function.update η i t) j) (expFamilyCovMatrix μ a T η i j) (η i)`. -/
theorem partialDeriv_expFamilyMeanParam_eq_cov {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    {η : Fin q → ℝ} (hη : η ∈ Ω) (i j : Fin q) :
    HasDerivAt (fun t ↦ expFamilyMeanParam μ a T (Function.update η i t) j)
      (expFamilyCovMatrix μ a T η i j) (η i) := hasDerivAt_update_of_hasFDerivAt_proj
    (hasFDerivAt_expFamilyMeanParam ha_meas ha_nn hT hΩ hΩ_sub hη j) i

end MomentsAndDerivatives

/-! ### Monotone gradient, strict convexity, and injectivity of the mean map -/

section ConvexityAndInjectivity

private lemma expFamilyPDFReal_ratio {μ : Measure 𝒳} {a : 𝒳 → ℝ} {T : 𝒳 → Fin q → ℝ}
    {η₁ η₂ : Fin q → ℝ} (hη₁ : η₁ ∈ naturalParamDomain μ a T)
    (hη₂ : η₂ ∈ naturalParamDomain μ a T) (x : 𝒳) :
    expFamilyPDFReal μ a T η₂ x = (partitionFn μ a T η₁ / partitionFn μ a T η₂) *
      (expFamilyPDFReal μ a T η₁ x * Real.exp (∑ j : Fin q, (η₂ j - η₁ j) * T x j)) := by
  rw [expFamilyPDFReal_eq_div hη₂ x, expFamilyPDFReal_eq_div hη₁ x,
    expFamilyIntegrand_apply, expFamilyIntegrand_apply]
  have hsum : (∑ j : Fin q, η₁ j * T x j) + (∑ j : Fin q, (η₂ j - η₁ j) * T x j) =
      ∑ j : Fin q, η₂ j * T x j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hZ₁_ne : partitionFn μ a T η₁ ≠ 0 := hη₁.2.ne'
  calc a x * Real.exp (∑ j : Fin q, η₂ j * T x j) / partitionFn μ a T η₂
      = (partitionFn μ a T η₁ / partitionFn μ a T η₂) *
          ((a x * (Real.exp (∑ j : Fin q, η₁ j * T x j) *
            Real.exp (∑ j : Fin q, (η₂ j - η₁ j) * T x j))) / partitionFn μ a T η₁) := by
        rw [← Real.exp_add, hsum]; field_simp
    _ = (partitionFn μ a T η₁ / partitionFn μ a T η₂) *
          (a x * Real.exp (∑ j : Fin q, η₁ j * T x j) / partitionFn μ a T η₁ *
            Real.exp (∑ j : Fin q, (η₂ j - η₁ j) * T x j)) := by ring

private lemma integrable_inner_suffStat {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η : Fin q → ℝ} (hη : η ∈ Ω)
    (v : Fin q → ℝ) :
    Integrable (fun x ↦ ∑ j : Fin q, v j * T x j) (expFamilyMeasure μ a T η) :=
  integrable_finsetSum Finset.univ fun j _ ↦
    (integrable_coord_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη j).const_mul _

private lemma integral_inner_suffStat {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η : Fin q → ℝ} (hη : η ∈ Ω)
    (v : Fin q → ℝ) : ∫ x, (∑ j : Fin q, v j * T x j) ∂expFamilyMeasure μ a T η =
      ∑ j : Fin q, v j * expFamilyMeanParam μ a T η j := by
  rw [integral_finsetSum Finset.univ fun j _ ↦
    (integrable_coord_expFamilyMeasure ha_meas ha_nn hT hΩ hΩ_sub hη j).const_mul _]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _

private lemma integrable_mul_exp_inner {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η₁ η₂ : Fin q → ℝ} (hη₁ : η₁ ∈ Ω) (hη₂ : η₂ ∈ Ω)
    {f : 𝒳 → ℝ} (hf : Integrable f (expFamilyMeasure μ a T η₂)) :
    Integrable (fun x ↦ f x * Real.exp (∑ j : Fin q, (η₂ j - η₁ j) * T x j))
      (expFamilyMeasure μ a T η₁) := by
  rw [integrable_expFamilyMeasure_iff ha_meas ha_nn hT η₂] at hf
  rw [integrable_expFamilyMeasure_iff ha_meas ha_nn hT η₁]
  have hZ₁_ne : partitionFn μ a T η₁ ≠ 0 := (hΩ_sub hη₁).2.ne'
  have hZ₂_ne : partitionFn μ a T η₂ ≠ 0 := (hΩ_sub hη₂).2.ne'
  rw [show (fun x ↦ expFamilyPDFReal μ a T η₁ x *
        (f x * Real.exp (∑ j : Fin q, (η₂ j - η₁ j) * T x j))) =
      fun x ↦ (partitionFn μ a T η₂ / partitionFn μ a T η₁) *
        (expFamilyPDFReal μ a T η₂ x * f x)
    from funext fun x ↦ by rw [expFamilyPDFReal_ratio (hΩ_sub hη₁) (hΩ_sub hη₂) x]; field_simp]
  exact hf.const_mul _

private lemma integrable_and_integral_sub_mul_exp_sub {P : Measure 𝒳} [IsProbabilityMeasure P]
    {g : 𝒳 → ℝ} (hg : Integrable g P) (hexp : Integrable (fun x ↦ Real.exp (g x)) P)
    (hg_exp : Integrable (fun x ↦ g x * Real.exp (g x)) P) :
    Integrable (fun x ↦ (g x - ∫ y, g y ∂P) * (Real.exp (g x) - Real.exp (∫ y, g y ∂P))) P ∧
      ∫ x, (g x - ∫ y, g y ∂P) * (Real.exp (g x) - Real.exp (∫ y, g y ∂P)) ∂P =
        (∫ x, g x * Real.exp (g x) ∂P) - (∫ y, g y ∂P) * ∫ x, Real.exp (g x) ∂P := by
  set c : ℝ := ∫ y, g y ∂P
  have ha : Integrable (fun x ↦ (g x - c) * Real.exp (g x)) P :=
    (hg_exp.sub (hexp.const_mul c)).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  have hb : Integrable (fun x ↦ (g x - c) * Real.exp c) P :=
    (hg.sub (integrable_const c)).mul_const _
  rw [show (fun x ↦ (g x - c) * (Real.exp (g x) - Real.exp c)) =
      fun x ↦ (g x - c) * Real.exp (g x) - (g x - c) * Real.exp c from funext fun x ↦ by ring]
  refine ⟨ha.sub hb, ?_⟩
  have h_zero : ∫ x, (g x - c) * Real.exp c ∂P = 0 := by
    rw [integral_mul_const, integral_sub hg (integrable_const c), integral_const]; simp [c]
  have h_sub1 : ∫ x, (g x - c) * Real.exp (g x) ∂P =
      ∫ x, g x * Real.exp (g x) ∂P - c * ∫ x, Real.exp (g x) ∂P := by
    rw [← integral_const_mul, ← integral_sub hg_exp (hexp.const_mul c)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [integral_sub ha hb, h_zero, sub_zero, h_sub1]

/-- Monotone gradient identity for exponential families on open parameter sets. -/
theorem inner_sub_expFamilyMeanParam_eq {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η₁ η₂ : Fin q → ℝ}
    (hη₁ : η₁ ∈ Ω) (hη₂ : η₂ ∈ Ω) :
    ∑ j : Fin q, (η₂ j - η₁ j) * (expFamilyMeanParam μ a T η₂ j - expFamilyMeanParam μ a T η₁ j) =
      (partitionFn μ a T η₁ / partitionFn μ a T η₂) * ∫ x, ((∑ j : Fin q, (η₂ j - η₁ j) * T x j) -
          ∫ y, (∑ j : Fin q, (η₂ j - η₁ j) * T y j) ∂expFamilyMeasure μ a T η₁) *
          (Real.exp (∑ j : Fin q, (η₂ j - η₁ j) * T x j) -
            Real.exp (∫ y, (∑ j : Fin q, (η₂ j - η₁ j) * T y j) ∂expFamilyMeasure μ a T η₁))
          ∂expFamilyMeasure μ a T η₁ := by
  set P₁ := expFamilyMeasure μ a T η₁; set P₂ := expFamilyMeasure μ a T η₂
  set Z₁ := partitionFn μ a T η₁; set Z₂ := partitionFn μ a T η₂
  let g : 𝒳 → ℝ := fun x ↦ ∑ j : Fin q, (η₂ j - η₁ j) * T x j
  have hprob₁ := isProbabilityMeasure_expFamilyMeasure ha_nn (hΩ_sub hη₁)
  have hprob₂ := isProbabilityMeasure_expFamilyMeasure ha_nn (hΩ_sub hη₂)
  have hg_int₁ : Integrable g P₁ := integrable_inner_suffStat ha_meas ha_nn hT hΩ hΩ_sub hη₁ _
  have h_lhs : ∑ j : Fin q, (η₂ j - η₁ j) *
      (expFamilyMeanParam μ a T η₂ j - expFamilyMeanParam μ a T η₁ j) =
      (∫ x, g x ∂P₂) - ∫ x, g x ∂P₁ := by
    rw [show ∫ x, g x ∂P₂ = ∑ j : Fin q, (η₂ j - η₁ j) * expFamilyMeanParam μ a T η₂ j
        from integral_inner_suffStat ha_meas ha_nn hT hΩ hΩ_sub hη₂ _,
      show ∫ x, g x ∂P₁ = ∑ j : Fin q, (η₂ j - η₁ j) * expFamilyMeanParam μ a T η₁ j
        from integral_inner_suffStat ha_meas ha_nn hT hΩ hΩ_sub hη₁ _, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h_bridge : ∀ f : 𝒳 → ℝ, ∫ x, f x ∂P₂ = (Z₁ / Z₂) * ∫ x, Real.exp (g x) * f x ∂P₁ := by
    intro f; rw [integral_expFamilyMeasure_eq ha_meas ha_nn hT η₂ f,
      integral_expFamilyMeasure_eq ha_meas ha_nn hT η₁ (fun x ↦ Real.exp (g x) * f x),
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [expFamilyPDFReal_ratio (hΩ_sub hη₁) (hΩ_sub hη₂) x]; ring)
  have hint_g_exp := integrable_mul_exp_inner ha_meas ha_nn hT hΩ_sub hη₁ hη₂
    (integrable_inner_suffStat ha_meas ha_nn hT hΩ hΩ_sub hη₂ (η₂ - η₁))
  have hint_exp : Integrable (fun x ↦ Real.exp (g x)) P₁ := by
    simpa only [one_mul] using integrable_mul_exp_inner ha_meas ha_nn hT hΩ_sub hη₁ hη₂
      (integrable_const (1 : ℝ))
  have h1_eq : (1 : ℝ) = (Z₁ / Z₂) * ∫ x, Real.exp (g x) ∂P₁ := by
    simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
      mul_one] using h_bridge (fun _ ↦ 1)
  have hg_eq : ∫ x, g x ∂P₂ = (Z₁ / Z₂) * ∫ x, g x * Real.exp (g x) ∂P₁ := by
    simpa only [mul_comm (Real.exp (g _)) (g _)] using h_bridge g
  change _ = (Z₁ / Z₂) *
    ∫ x, (g x - ∫ y, g y ∂P₁) * (Real.exp (g x) - Real.exp (∫ y, g y ∂P₁)) ∂P₁
  rw [(integrable_and_integral_sub_mul_exp_sub hg_int₁ hint_exp hint_g_exp).2, mul_sub, ← hg_eq,
    ← mul_assoc, mul_comm (Z₁ / Z₂) _, mul_assoc, ← h1_eq, mul_one, h_lhs]

/-- Nonnegativity of the gradient inner product `∑ j, (η₂ j - η₁ j) * (μ_T(η₂) j - μ_T(η₁) j)`
on any open subset `Ω ⊆ naturalParamDomain μ a T`. -/
theorem inner_sub_expFamilyMeanParam_nonneg {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) {η₁ η₂ : Fin q → ℝ}
    (hη₁ : η₁ ∈ Ω) (hη₂ : η₂ ∈ Ω) : 0 ≤ ∑ j : Fin q,
      (η₂ j - η₁ j) * (expFamilyMeanParam μ a T η₂ j - expFamilyMeanParam μ a T η₁ j) := by
  rw [inner_sub_expFamilyMeanParam_eq ha_meas ha_nn hT hΩ hΩ_sub hη₁ hη₂]
  refine mul_nonneg (div_nonneg (hΩ_sub hη₁).2.le (hΩ_sub hη₂).2.le) (integral_nonneg fun x ↦ ?_)
  rcases le_total (∫ y, ∑ j : Fin q, (η₂ j - η₁ j) * T y j ∂expFamilyMeasure μ a T η₁)
      (∑ j : Fin q, (η₂ j - η₁ j) * T x j) with h | h
  · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.exp_le_exp.mpr h))
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
      (sub_nonpos.mpr (Real.exp_le_exp.mpr h))

/-- Strict positivity of the gradient inner product `∑ j, (η₂ j - η₁ j) * (μ_T(η₂) j - μ_T(η₁) j)`
for distinct `η₁ ≠ η₂` in an open minimal parameter set `Ω`. -/
theorem inner_sub_expFamilyMeanParam_pos_of_minimal {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    (hmin : IsMinimalExpFamily μ a T Ω) {η₁ η₂ : Fin q → ℝ} (hη₁ : η₁ ∈ Ω) (hη₂ : η₂ ∈ Ω)
    (hne : η₁ ≠ η₂) :
    0 < ∑ j : Fin q,
      (η₂ j - η₁ j) * (expFamilyMeanParam μ a T η₂ j - expFamilyMeanParam μ a T η₁ j) := by
  by_contra! hle
  have h0 : ∑ j : Fin q, (η₂ j - η₁ j) *
      (expFamilyMeanParam μ a T η₂ j - expFamilyMeanParam μ a T η₁ j) = 0 :=
    le_antisymm hle (inner_sub_expFamilyMeanParam_nonneg ha_meas ha_nn hT hΩ hΩ_sub hη₁ hη₂)
  rw [inner_sub_expFamilyMeanParam_eq ha_meas ha_nn hT hΩ hΩ_sub hη₁ hη₂] at h0
  set P₁ := expFamilyMeasure μ a T η₁; set P₂ := expFamilyMeasure μ a T η₂
  have hprob₁ := isProbabilityMeasure_expFamilyMeasure ha_nn (hΩ_sub hη₁)
  have hprob₂ := isProbabilityMeasure_expFamilyMeasure ha_nn (hΩ_sub hη₂)
  let g : 𝒳 → ℝ := fun x ↦ ∑ j : Fin q, (η₂ j - η₁ j) * T x j; let c : ℝ := ∫ y, g y ∂P₁
  have hint0 : ∫ x, (g x - c) * (Real.exp (g x) - Real.exp c) ∂P₁ = 0 :=
    (mul_eq_zero.mp h0).resolve_left (div_pos (hΩ_sub hη₁).2 (hΩ_sub hη₂).2).ne'
  have hint_exp : Integrable (fun x ↦ Real.exp (g x)) P₁ := by
    simpa only [one_mul] using integrable_mul_exp_inner ha_meas ha_nn hT hΩ_sub hη₁ hη₂
      (integrable_const (1 : ℝ))
  have hint_prod := (integrable_and_integral_sub_mul_exp_sub
    (integrable_inner_suffStat ha_meas ha_nn hT hΩ hΩ_sub hη₁ _) hint_exp
    (integrable_mul_exp_inner ha_meas ha_nn hT hΩ_sub hη₁ hη₂
      (integrable_inner_suffStat ha_meas ha_nn hT hΩ hΩ_sub hη₂ (η₂ - η₁)))).1
  have hnn_prod : 0 ≤ᵐ[P₁] fun x ↦ (g x - c) * (Real.exp (g x) - Real.exp c) :=
    ae_of_all _ fun x ↦ by
      rcases le_total c (g x) with h | h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.exp_le_exp.mpr h))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (Real.exp_le_exp.mpr h))
  have hae_eq : ∀ᵐ x ∂P₁, ∑ j : Fin q, (η₂ j - η₁ j) * T x j = c :=
    ((integral_eq_zero_iff_of_nonneg_ae hnn_prod hint_prod).mp hint0).mono fun x hx ↦ by
      rcases mul_eq_zero.mp hx with h1 | h2
      · exact sub_eq_zero.mp h1
      · exact Real.exp_injective (sub_eq_zero.mp h2)
  exact hne (sub_eq_zero.mp (hmin η₁ hη₁ (η₂ - η₁) ⟨c, hae_eq⟩)).symm

/-- Injectivity of the mean parameter map `expFamilyMeanParam μ a T` on any open minimal
parameter domain `Ω`. -/
theorem injOn_expFamilyMeanParam {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    (hmin : IsMinimalExpFamily μ a T Ω) :
    Set.InjOn (expFamilyMeanParam μ a T) Ω := by
  intro η₁ hη₁ η₂ hη₂ heq; by_contra hne
  have hpos := inner_sub_expFamilyMeanParam_pos_of_minimal ha_meas ha_nn hT hΩ hΩ_sub hmin
    hη₁ hη₂ hne
  have h0 : ∑ j : Fin q,
      (η₂ j - η₁ j) * (expFamilyMeanParam μ a T η₂ j - expFamilyMeanParam μ a T η₁ j) = 0 := by
    rw [heq]; simp only [sub_self, mul_zero, Finset.sum_const_zero]
  linarith

private lemma line_mem_of_convex {Ω : Set (Fin q → ℝ)} (hΩ_conv : Convex ℝ Ω)
    {η₀ η₁ : Fin q → ℝ} (hη₀ : η₀ ∈ Ω) (hη₁ : η₁ ∈ Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    η₀ + t • (η₁ - η₀) ∈ Ω := by
  rw [show η₀ + t • (η₁ - η₀) = (1 - t) • η₀ + t • η₁ from by module]
  exact hΩ_conv hη₀ hη₁ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private lemma line_inner_sub_eq (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (η₀ η₁ : Fin q → ℝ) (s t : ℝ) :
    ∑ j : Fin q, ((η₀ + t • (η₁ - η₀)) j - (η₀ + s • (η₁ - η₀)) j) *
      (expFamilyMeanParam μ a T (η₀ + t • (η₁ - η₀)) j -
        expFamilyMeanParam μ a T (η₀ + s • (η₁ - η₀)) j) =
      (t - s) * ((∑ j : Fin q, (η₁ j - η₀ j) * expFamilyMeanParam μ a T (η₀ + t • (η₁ - η₀)) j) -
        (∑ j : Fin q, (η₁ j - η₀ j) * expFamilyMeanParam μ a T (η₀ + s • (η₁ - η₀)) j)) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; ring

private lemma hasDerivAt_logPartition_line {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    {η₀ η₁ : Fin q → ℝ} (hη₀ : η₀ ∈ Ω) (hη₁ : η₁ ∈ Ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ logPartition μ a T (η₀ + s • (η₁ - η₀)))
      (∑ j : Fin q, (η₁ j - η₀ j) * expFamilyMeanParam μ a T (η₀ + t • (η₁ - η₀)) j) t := by
  have hf := hasFDerivAt_logPartition ha_meas ha_nn hT hΩ hΩ_sub
    (line_mem_of_convex hΩ_conv hη₀ hη₁ ht)
  have hline : HasDerivAt (fun s : ℝ ↦ η₀ + s • (η₁ - η₀)) ((1 : ℝ) • (η₁ - η₀)) t :=
    ((hasDerivAt_id t).smul_const (η₁ - η₀)).const_add η₀
  refine (hf.comp t hline.hasFDerivAt).hasDerivAt.congr_deriv ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

omit [MeasurableSpace 𝒳] in
private lemma line_combo_eq_add (η₀ η₁ : Fin q → ℝ) {u v : ℝ} (huv : u + v = 1) :
    u • η₀ + v • η₁ = η₀ + (u * 0 + v * 1) • (η₁ - η₀) := by rw [eq_sub_of_add_eq huv]; module

/-- Convexity of `logPartition μ a T` on any open convex subset `Ω ⊆ naturalParamDomain μ a T`. -/
theorem convexOn_logPartition {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) :
    ConvexOn ℝ Ω (logPartition μ a T) := by
  refine ⟨hΩ_conv, fun η₀ hη₀ η₁ hη₁ u v hu hv huv ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ logPartition μ a T (η₀ + t • (η₁ - η₀))
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (∑ j : Fin q, (η₁ j - η₀ j) *
      expFamilyMeanParam μ a T (η₀ + t • (η₁ - η₀)) j) t :=
    fun t ht ↦ hasDerivAt_logPartition_line ha_meas ha_nn hT hΩ hΩ_conv hΩ_sub hη₀ hη₁ ht
  have hφ_mono : MonotoneOn (deriv φ) (interior (Icc 0 1)) := by
    intro s hs t ht hst; rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    have hs' := interior_subset hs; have ht' := interior_subset ht
    rw [(hφ_deriv s hs').deriv, (hφ_deriv t ht').deriv]
    have h_inner := inner_sub_expFamilyMeanParam_nonneg ha_meas ha_nn hT hΩ hΩ_sub
      (line_mem_of_convex hΩ_conv hη₀ hη₁ hs') (line_mem_of_convex hΩ_conv hη₀ hη₁ ht')
    rw [line_inner_sub_eq] at h_inner
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h_inner (sub_pos.mpr hlt))
  have hconv_φ := hφ_mono.convexOn_of_deriv (convex_Icc 0 1)
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  simpa only [φ, ← line_combo_eq_add η₀ η₁ huv, smul_eq_mul, zero_smul, add_zero, one_smul,
    add_sub_cancel] using
    hconv_φ.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) hu hv huv

/-- Strict convexity of `logPartition μ a T` on any open convex minimal parameter domain
`Ω ⊆ naturalParamDomain μ a T`. -/
theorem strictConvexOn_logPartition {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    (hmin : IsMinimalExpFamily μ a T Ω) :
    StrictConvexOn ℝ Ω (logPartition μ a T) := by
  refine ⟨hΩ_conv, fun η₀ hη₀ η₁ hη₁ hne u v hu hv huv ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ logPartition μ a T (η₀ + t • (η₁ - η₀))
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (∑ j : Fin q, (η₁ j - η₀ j) *
      expFamilyMeanParam μ a T (η₀ + t • (η₁ - η₀)) j) t :=
    fun t ht ↦ hasDerivAt_logPartition_line ha_meas ha_nn hT hΩ hΩ_conv hΩ_sub hη₀ hη₁ ht
  have hφ_smono : StrictMonoOn (deriv φ) (interior (Icc 0 1)) := by
    intro s hs t ht hst; have hs' := interior_subset hs; have ht' := interior_subset ht
    rw [(hφ_deriv s hs').deriv, (hφ_deriv t ht').deriv]; have hts_pos : 0 < t - s := sub_pos.mpr hst
    have hη_ne : η₀ + s • (η₁ - η₀) ≠ η₀ + t • (η₁ - η₀) := by
      intro heq
      have hsub_zero : (t - s) • (η₁ - η₀) = 0 := by
        rw [show (t - s) • (η₁ - η₀) = (η₀ + t • (η₁ - η₀)) - (η₀ + s • (η₁ - η₀))
          from by module, heq, sub_self]
      rcases smul_eq_zero.mp hsub_zero with hts0 | hdiff0
      · exact hts_pos.ne' hts0
      · exact hne (sub_eq_zero.mp hdiff0).symm
    have h_inner := inner_sub_expFamilyMeanParam_pos_of_minimal ha_meas ha_nn hT hΩ hΩ_sub hmin
      (line_mem_of_convex hΩ_conv hη₀ hη₁ hs') (line_mem_of_convex hΩ_conv hη₀ hη₁ ht') hη_ne
    rw [line_inner_sub_eq] at h_inner; exact sub_pos.mp (pos_of_mul_pos_right h_inner hts_pos.le)
  have hsconv_φ := hφ_smono.strictConvexOn_of_deriv (convex_Icc 0 1)
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
  simpa only [φ, ← line_combo_eq_add η₀ η₁ huv, smul_eq_mul, zero_smul, add_zero, one_smul,
    add_sub_cancel] using hsconv_φ.2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_ne_one hu hv huv

end ConvexityAndInjectivity

/-! ### Weighted maximum likelihood estimation -/

section WeightedMLE

/-- Canonical exponential-family log-likelihood objective `∑ j, η j * tbar j - logPartition μ a T η`
for target sufficient statistic `tbar`. -/
noncomputable def expFamilyLogLik (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (tbar : Fin q → ℝ) (η : Fin q → ℝ) : ℝ := (∑ j : Fin q, η j * tbar j) - logPartition μ a T η

lemma expFamilyLogLik_def (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (tbar : Fin q → ℝ) (η : Fin q → ℝ) :
    expFamilyLogLik μ a T tbar η = (∑ j : Fin q, η j * tbar j) - logPartition μ a T η := rfl

@[simp, grind =] lemma expFamilyLogLik_apply (μ : Measure 𝒳) (a : 𝒳 → ℝ) (T : 𝒳 → Fin q → ℝ)
    (tbar : Fin q → ℝ) (η : Fin q → ℝ) :
    expFamilyLogLik μ a T tbar η = (∑ j : Fin q, η j * tbar j) - logPartition μ a T η := rfl

/-- Weighted empirical log-likelihood objective over a finite sample `s` with weights `w`. -/
noncomputable def weightedExpFamilyLogLik {ι : Type*} (μ : Measure 𝒳) (a : 𝒳 → ℝ)
    (T : 𝒳 → Fin q → ℝ) (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι) (η : Fin q → ℝ) : ℝ :=
  ∑ i ∈ s, w i * (Real.log (a (x i)) + (∑ j : Fin q, η j * T (x i) j) - logPartition μ a T η)

lemma weightedExpFamilyLogLik_def {ι : Type*} (μ : Measure 𝒳) (a : 𝒳 → ℝ)
    (T : 𝒳 → Fin q → ℝ) (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι) (η : Fin q → ℝ) :
    weightedExpFamilyLogLik μ a T w x s η = ∑ i ∈ s, w i *
        (Real.log (a (x i)) + (∑ j : Fin q, η j * T (x i) j) - logPartition μ a T η) := rfl

@[simp, grind =] lemma weightedExpFamilyLogLik_apply {ι : Type*} (μ : Measure 𝒳) (a : 𝒳 → ℝ)
    (T : 𝒳 → Fin q → ℝ) (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι) (η : Fin q → ℝ) :
    weightedExpFamilyLogLik μ a T w x s η = ∑ i ∈ s, w i *
        (Real.log (a (x i)) + (∑ j : Fin q, η j * T (x i) j) - logPartition μ a T η) := rfl

/-- Reduction of `weightedExpFamilyLogLik` to `expFamilyLogLik` evaluated at the weighted average
sufficient statistic when `∑ i ∈ s, w i ≠ 0`. -/
theorem weightedExpFamilyLogLik_eq {ι : Type*} (μ : Measure 𝒳) (a : 𝒳 → ℝ)
    (T : 𝒳 → Fin q → ℝ) (w : ι → ℝ) (x : ι → 𝒳) {s : Finset ι}
    (hW : ∑ i ∈ s, w i ≠ 0) (η : Fin q → ℝ) :
    weightedExpFamilyLogLik μ a T w x s η = (∑ i ∈ s, w i * Real.log (a (x i))) + (∑ i ∈ s, w i) *
          expFamilyLogLik μ a T (fun j ↦ (∑ i ∈ s, w i * T (x i) j) / ∑ i ∈ s, w i) η := by
  rw [weightedExpFamilyLogLik_apply, expFamilyLogLik_apply]
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.mul_sum]; rw [Finset.sum_comm (s := s) (t := Finset.univ)]
  have h_term : ∀ j : Fin q, ∑ i ∈ s, w i * (η j * T (x i) j) =
      (∑ i ∈ s, w i) * (η j * ((∑ i ∈ s, w i * T (x i) j) / ∑ i ∈ s, w i)) := by
    intro j; rw [show (∑ i ∈ s, w i * (η j * T (x i) j)) = ∑ i ∈ s, η j * (w i * T (x i) j)
      from Finset.sum_congr rfl fun i _ ↦ by ring, ← Finset.mul_sum]; field_simp
  rw [Finset.sum_congr rfl fun j _ ↦ h_term j]; ring

/-- Fréchet differentiability of `expFamilyLogLik μ a T tbar` on any open subset
`Ω ⊆ naturalParamDomain μ a T`. -/
theorem hasFDerivAt_expFamilyLogLik {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) (tbar : Fin q → ℝ)
    {η : Fin q → ℝ} (hη : η ∈ Ω) :
    HasFDerivAt (expFamilyLogLik μ a T tbar)
      (∑ j : Fin q, (tbar j - expFamilyMeanParam μ a T η j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j) η := by
  have hlin : HasFDerivAt (fun η' : Fin q → ℝ ↦ ∑ j : Fin q, η' j * tbar j)
      (∑ j : Fin q, tbar j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j) η := by
    rw [show (fun η' : Fin q → ℝ ↦ ∑ j : Fin q, η' j * tbar j) = fun η' ↦ (∑ j : Fin q, tbar j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q ↦ ℝ) j) η'
      from funext fun η' ↦ by
        simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]]
    exact ContinuousLinearMap.hasFDerivAt _
  have hsub := hlin.sub (hasFDerivAt_logPartition ha_meas ha_nn hT hΩ hΩ_sub hη)
  change HasFDerivAt (expFamilyLogLik μ a T tbar) _ η at hsub
  refine hsub.congr_fderiv ?_
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm

private lemma concaveOn_linear_sum {Ω : Set (Fin q → ℝ)} (hΩ_conv : Convex ℝ Ω) (tbar : Fin q → ℝ) :
    ConcaveOn ℝ Ω (fun η : Fin q → ℝ ↦ ∑ j : Fin q, η j * tbar j) := by
  refine ⟨hΩ_conv, fun η₀ _ η₁ _ u v _ _ _ ↦ ?_⟩
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum]; exact le_of_eq (congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun j _ ↦ by ring) (Finset.sum_congr rfl fun j _ ↦ by ring))

/-- Concavity of `expFamilyLogLik μ a T tbar` on any open convex subset
`Ω ⊆ naturalParamDomain μ a T`. -/
theorem concaveOn_expFamilyLogLik {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    (tbar : Fin q → ℝ) :
    ConcaveOn ℝ Ω (expFamilyLogLik μ a T tbar) :=
  (concaveOn_linear_sum hΩ_conv tbar).sub (convexOn_logPartition ha_meas ha_nn hT hΩ hΩ_conv hΩ_sub)

/-- Strict concavity of `expFamilyLogLik μ a T tbar` on any open convex minimal parameter domain
`Ω ⊆ naturalParamDomain μ a T`. -/
theorem strictConcaveOn_expFamilyLogLik {μ : Measure 𝒳} {a : 𝒳 → ℝ} (ha_meas : Measurable a)
    (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T) {Ω : Set (Fin q → ℝ)}
    (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩ_sub : Ω ⊆ naturalParamDomain μ a T)
    (hmin : IsMinimalExpFamily μ a T Ω) (tbar : Fin q → ℝ) :
    StrictConcaveOn ℝ Ω (expFamilyLogLik μ a T tbar) :=
  (concaveOn_linear_sum hΩ_conv tbar).sub_strictConvexOn
    (strictConvexOn_logPartition ha_meas ha_nn hT hΩ hΩ_conv hΩ_sub hmin)

/-- First-order optimality (score / moment-matching equation) for `expFamilyLogLik`: on an open
convex subset `Ω ⊆ naturalParamDomain μ a T`, `η₀ ∈ Ω` maximizes `expFamilyLogLik μ a T tbar`
over `Ω` if and only if `expFamilyMeanParam μ a T η₀ = tbar`. -/
theorem isMaxOn_expFamilyLogLik_iff_meanParam_eq {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) (tbar : Fin q → ℝ) {η₀ : Fin q → ℝ} (hη₀ : η₀ ∈ Ω) :
    IsMaxOn (expFamilyLogLik μ a T tbar) Ω η₀ ↔ expFamilyMeanParam μ a T η₀ = tbar := by
  constructor
  · intro hmax; have hf0 : fderiv ℝ (expFamilyLogLik μ a T tbar) η₀ = 0 :=
      (hmax.isLocalMax (hΩ.mem_nhds hη₀)).fderiv_eq_zero
    rw [(hasFDerivAt_expFamilyLogLik ha_meas ha_nn hT hΩ hΩ_sub tbar hη₀).fderiv] at hf0
    ext j; have hj := DFunLike.congr_fun hf0 (Pi.single j 1)
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, zero_apply] at hj
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun hm ↦ absurd (Finset.mem_univ j) hm)] at hj
    simp only [Pi.single_apply, ↓reduceIte, mul_one] at hj; exact (sub_eq_zero.mp hj).symm
  · intro heq η hη; let φ : ℝ → ℝ := fun t ↦ logPartition μ a T (η₀ + t • (η - η₀))
    have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (∑ j : Fin q, (η j - η₀ j) *
        expFamilyMeanParam μ a T (η₀ + t • (η - η₀)) j) t :=
      fun t ht ↦ hasDerivAt_logPartition_line ha_meas ha_nn hT hΩ hΩ_conv hΩ_sub hη₀ hη ht
    obtain ⟨c, hc, hc_slope⟩ := exists_deriv_eq_slope φ zero_lt_one
      (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hφ_deriv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
    rw [sub_zero, div_one] at hc_slope; have hc' := Ioo_subset_Icc_self hc
    have h_inner := inner_sub_expFamilyMeanParam_nonneg ha_meas ha_nn hT hΩ hΩ_sub hη₀
      (line_mem_of_convex hΩ_conv hη₀ hη hc')
    have h_eq : ∑ j : Fin q, ((η₀ + c • (η - η₀)) j - η₀ j) *
        (expFamilyMeanParam μ a T (η₀ + c • (η - η₀)) j - expFamilyMeanParam μ a T η₀ j) =
        c * ((∑ j : Fin q, (η j - η₀ j) * expFamilyMeanParam μ a T (η₀ + c • (η - η₀)) j) -
          (∑ j : Fin q, (η j - η₀ j) * expFamilyMeanParam μ a T η₀ j)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; ring
    rw [h_eq] at h_inner
    have h_deriv_le : ∑ j : Fin q, (η j - η₀ j) * expFamilyMeanParam μ a T η₀ j ≤
        ∑ j : Fin q, (η j - η₀ j) * expFamilyMeanParam μ a T (η₀ + c • (η - η₀)) j :=
      sub_nonneg.mp (nonneg_of_mul_nonneg_right h_inner hc.1)
    have hφ0 : φ 0 = logPartition μ a T η₀ := by simp [φ]
    have hφ1 : φ 1 = logPartition μ a T η := by simp [φ]
    rw [← (hφ_deriv c hc').deriv, hc_slope, hφ1, hφ0] at h_deriv_le
    change expFamilyLogLik μ a T tbar η ≤ expFamilyLogLik μ a T tbar η₀
    rw [expFamilyLogLik_apply, expFamilyLogLik_apply, ← heq]
    simp only [sub_mul, Finset.sum_sub_distrib] at h_deriv_le; linarith

omit [MeasurableSpace 𝒳] in
private lemma linear_combo_aff_eq {u v C₀ W a₀ a₁ : ℝ} (huv : u + v = 1) :
    u * (C₀ + W * a₀) + v * (C₀ + W * a₁) = C₀ + W * (u * a₀ + v * a₁) := by
  calc u * (C₀ + W * a₀) + v * (C₀ + W * a₁) = (u + v) * C₀ + W * (u * a₀ + v * a₁) := by ring
    _ = C₀ + W * (u * a₀ + v * a₁) := by rw [huv, one_mul]

/-- Concavity of `weightedExpFamilyLogLik` on any open convex subset `Ω ⊆ naturalParamDomain μ a T`
under nonnegative weights with positive sum. -/
theorem concaveOn_weightedExpFamilyLogLik {ι : Type*} {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι)
    (hW : 0 < ∑ i ∈ s, w i) :
    ConcaveOn ℝ Ω (weightedExpFamilyLogLik μ a T w x s) := by
  have hconv := concaveOn_expFamilyLogLik ha_meas ha_nn hT hΩ hΩ_conv hΩ_sub
    (fun j ↦ (∑ i ∈ s, w i * T (x i) j) / ∑ i ∈ s, w i)
  refine ⟨hΩ_conv, fun η₀ hη₀ η₁ hη₁ u v hu hv huv ↦ ?_⟩
  simp_rw [weightedExpFamilyLogLik_eq μ a T w x hW.ne']
  have hle := hconv.2 hη₀ hη₁ hu hv huv; simp only [smul_eq_mul] at hle ⊢
  have hmul := mul_le_mul_of_nonneg_left hle hW.le; rw [linear_combo_aff_eq huv]; linarith

/-- Strict concavity of `weightedExpFamilyLogLik` on any open convex minimal parameter domain
`Ω ⊆ naturalParamDomain μ a T` under nonnegative weights with positive sum. -/
theorem strictConcaveOn_weightedExpFamilyLogLik {ι : Type*} {μ : Measure 𝒳} {a : 𝒳 → ℝ}
    (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ} (hT : Measurable T)
    {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) (hmin : IsMinimalExpFamily μ a T Ω)
    (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι) (hW : 0 < ∑ i ∈ s, w i) :
    StrictConcaveOn ℝ Ω (weightedExpFamilyLogLik μ a T w x s) := by
  have hsconv := strictConcaveOn_expFamilyLogLik ha_meas ha_nn hT hΩ hΩ_conv hΩ_sub hmin
    (fun j ↦ (∑ i ∈ s, w i * T (x i) j) / ∑ i ∈ s, w i)
  refine ⟨hΩ_conv, fun η₀ hη₀ η₁ hη₁ hne u v hu hv huv ↦ ?_⟩
  simp_rw [weightedExpFamilyLogLik_eq μ a T w x hW.ne']
  have hlt := hsconv.2 hη₀ hη₁ hne hu hv huv; simp only [smul_eq_mul] at hlt ⊢
  have hmul := mul_lt_mul_of_pos_left hlt hW; rw [linear_combo_aff_eq huv]; linarith

/-- Score / moment-matching characterization for `weightedExpFamilyLogLik`: on an open convex
subset `Ω ⊆ naturalParamDomain μ a T`, `η₀ ∈ Ω` maximizes `weightedExpFamilyLogLik μ a T w x s`
over `Ω` if and only if `expFamilyMeanParam μ a T η₀` equals the weighted empirical average of
`T`. -/
theorem isMaxOn_weightedExpFamilyLogLik_iff_meanParam_eq {ι : Type*} {μ : Measure 𝒳}
    {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ}
    (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι)
    (hW : 0 < ∑ i ∈ s, w i) {η₀ : Fin q → ℝ} (hη₀ : η₀ ∈ Ω) :
    IsMaxOn (weightedExpFamilyLogLik μ a T w x s) Ω η₀ ↔
      expFamilyMeanParam μ a T η₀ = fun j ↦ (∑ i ∈ s, w i * T (x i) j) / ∑ i ∈ s, w i := by
  set C : ℝ := ∑ i ∈ s, w i * Real.log (a (x i)); set W : ℝ := ∑ i ∈ s, w i
  set L : (Fin q → ℝ) → ℝ := expFamilyLogLik μ a T (fun j ↦ (∑ i ∈ s, w i * T (x i) j) / W)
  have h_eq : weightedExpFamilyLogLik μ a T w x s = fun η ↦ C + W * L η :=
    funext (weightedExpFamilyLogLik_eq μ a T w x hW.ne')
  rw [← isMaxOn_expFamilyLogLik_iff_meanParam_eq ha_meas ha_nn hT hΩ hΩ_conv hΩ_sub _ hη₀, h_eq]
  refine ⟨fun h η hη ↦ ?_, fun h η hη ↦ ?_⟩
  · have h1 : C + W * L η ≤ C + W * L η₀ := h hη; exact (mul_le_mul_iff_left₀ hW).mp (by linarith)
  · have h1 : W * L η ≤ W * L η₀ := mul_le_mul_of_nonneg_left (h hη) hW.le
    change C + W * L η ≤ C + W * L η₀; linarith

/-- Uniqueness of the weighted maximum likelihood estimator on an open convex minimal parameter
domain `Ω`. -/
theorem unique_isMaxOn_weightedExpFamilyLogLik_of_minimal {ι : Type*} {μ : Measure 𝒳}
    {a : 𝒳 → ℝ} (ha_meas : Measurable a) (ha_nn : ∀ x, 0 ≤ a x) {T : 𝒳 → Fin q → ℝ}
    (hT : Measurable T) {Ω : Set (Fin q → ℝ)} (hΩ : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_sub : Ω ⊆ naturalParamDomain μ a T) (hmin : IsMinimalExpFamily μ a T Ω)
    (w : ι → ℝ) (x : ι → 𝒳) (s : Finset ι) (hW : 0 < ∑ i ∈ s, w i)
    {η₁ η₂ : Fin q → ℝ} (hη₁ : η₁ ∈ Ω) (hη₂ : η₂ ∈ Ω)
    (hmax₁ : IsMaxOn (weightedExpFamilyLogLik μ a T w x s) Ω η₁)
    (hmax₂ : IsMaxOn (weightedExpFamilyLogLik μ a T w x s) Ω η₂) :
    η₁ = η₂ := by
  have h1 := (isMaxOn_weightedExpFamilyLogLik_iff_meanParam_eq ha_meas ha_nn hT hΩ hΩ_conv
    hΩ_sub w x s hW hη₁).mp hmax₁
  have h2 := (isMaxOn_weightedExpFamilyLogLik_iff_meanParam_eq ha_meas ha_nn hT hΩ hΩ_conv
    hΩ_sub w x s hW hη₂).mp hmax₂
  exact injOn_expFamilyMeanParam ha_meas ha_nn hT hΩ hΩ_sub hmin hη₁ hη₂ (h1.trans h2.symm)

end WeightedMLE

/-! ### Concrete witness: one-dimensional Gaussian location family -/

section GaussianWitness

/-- Carrier density `a(x) = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)` for the
one-dimensional Gaussian location exponential family with respect to Lebesgue measure. -/
noncomputable def gaussianLocCarrier (x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)

lemma gaussianLocCarrier_def :
    gaussianLocCarrier = fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := rfl

@[simp, grind =] lemma gaussianLocCarrier_apply (x : ℝ) :
    gaussianLocCarrier x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := rfl

/-- Sufficient statistic `T(x) = fun _ : Fin 1 ↦ x` for the one-dimensional Gaussian location
exponential family. -/
def gaussianLocStat (x : ℝ) : Fin 1 → ℝ := fun _ ↦ x

lemma gaussianLocStat_def : gaussianLocStat = fun (x : ℝ) (_ : Fin 1) ↦ x := rfl

@[simp, grind =] lemma gaussianLocStat_apply (x : ℝ) (j : Fin 1) : gaussianLocStat x j = x := rfl

/-- Exact factorization of the one-dimensional Gaussian location exponential integrand in terms
of `gaussianPDFReal (η 0) 1`. -/
lemma gaussianLoc_expFamilyIntegrand_eq (η : Fin 1 → ℝ) (x : ℝ) :
    expFamilyIntegrand gaussianLocCarrier gaussianLocStat η x =
      Real.exp (η 0 ^ 2 / 2) * gaussianPDFReal (η 0) 1 x := by
  rw [expFamilyIntegrand_apply, gaussianLocCarrier_apply, gaussianPDFReal_def]
  simp only [Fin.sum_univ_one, Fin.isValue, gaussianLocStat_apply, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add, show -x ^ 2 / 2 + η 0 * x = η 0 ^ 2 / 2 + -(x - η 0) ^ 2 / 2
    from by ring, Real.exp_add]; ring

private lemma partitionFn_gaussianLoc (η : Fin 1 → ℝ) :
    partitionFn volume gaussianLocCarrier gaussianLocStat η = Real.exp (η 0 ^ 2 / 2) := by
  rw [partitionFn_apply, funext (gaussianLoc_expFamilyIntegrand_eq η), integral_const_mul,
    integral_gaussianPDFReal_eq_one (η 0) one_ne_zero, mul_one]

/-- The natural parameter domain of the one-dimensional Gaussian location family is all of
`Fin 1 → ℝ`. -/
theorem naturalParamDomain_gaussianLoc :
    naturalParamDomain volume gaussianLocCarrier gaussianLocStat = Set.univ := by
  ext η; simp only [mem_naturalParamDomain_iff, Set.mem_univ, iff_true]
  refine ⟨?_, by rw [partitionFn_gaussianLoc]; exact Real.exp_pos _⟩
  rw [funext (gaussianLoc_expFamilyIntegrand_eq η)]
  exact (integrable_gaussianPDFReal (η 0) 1).const_mul _

/-- The log-partition function of the one-dimensional Gaussian location family is `η 0 ^ 2 / 2`. -/
theorem logPartition_gaussianLoc (η : Fin 1 → ℝ) :
    logPartition volume gaussianLocCarrier gaussianLocStat η = η 0 ^ 2 / 2 := by
  rw [logPartition_apply, partitionFn_gaussianLoc, Real.log_exp]

/-- The induced probability measure of the one-dimensional Gaussian location family at `η` is
`gaussianReal (η 0) 1`. -/
theorem expFamilyMeasure_gaussianLoc (η : Fin 1 → ℝ) :
    expFamilyMeasure volume gaussianLocCarrier gaussianLocStat η = gaussianReal (η 0) 1 := by
  have hη : η ∈ naturalParamDomain volume gaussianLocCarrier gaussianLocStat := by
    rw [naturalParamDomain_gaussianLoc]; exact Set.mem_univ η
  have h_pdf : expFamilyPDFReal volume gaussianLocCarrier gaussianLocStat η =
      gaussianPDFReal (η 0) 1 := by
    ext x; rw [expFamilyPDFReal_eq_div hη x, gaussianLoc_expFamilyIntegrand_eq η x,
      partitionFn_gaussianLoc, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
  rw [expFamilyMeasure_def, h_pdf, gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianPDF_def]

/-- The mean parameter of the one-dimensional Gaussian location family at `η` is `η 0`. -/
theorem expFamilyMeanParam_gaussianLoc (η : Fin 1 → ℝ) (j : Fin 1) :
    expFamilyMeanParam volume gaussianLocCarrier gaussianLocStat η j = η 0 := by
  rw [expFamilyMeanParam_apply, expFamilyMeasure_gaussianLoc η]
  simp only [gaussianLocStat_apply, integral_id_gaussianReal]

/-- The covariance matrix entry of the one-dimensional Gaussian location family at `η` is `1`. -/
theorem expFamilyCovMatrix_gaussianLoc (η : Fin 1 → ℝ) (i j : Fin 1) :
    expFamilyCovMatrix volume gaussianLocCarrier gaussianLocStat η i j = 1 := by
  rw [expFamilyCovMatrix_apply, expFamilyMeasure_gaussianLoc η]
  simp only [gaussianLocStat_apply, expFamilyMeanParam_gaussianLoc]
  have hvar := variance_fun_id_gaussianReal (μ := η 0) (v := (1 : ℝ≥0))
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa only [sq, NNReal.coe_one] using hvar

/-- The one-dimensional Gaussian location family is minimal on `Set.univ`. -/
theorem isMinimalExpFamily_gaussianLoc :
    IsMinimalExpFamily volume gaussianLocCarrier gaussianLocStat Set.univ := by
  intro η _ y ⟨c, hc⟩
  have ha_meas : Measurable gaussianLocCarrier :=
    measurable_const.mul (Real.continuous_exp.measurable.comp (by fun_prop))
  have ha_nn : ∀ x, 0 ≤ gaussianLocCarrier x := fun x ↦ by rw [gaussianLocCarrier_apply]; positivity
  have hquad := dotProduct_mulVec_expFamilyCovMatrix (μ := volume) ha_meas ha_nn
    (Measurable.of_eval fun _ ↦ measurable_id : Measurable gaussianLocStat) isOpen_univ
    (by rw [naturalParamDomain_gaussianLoc]) (Set.mem_univ η) y
  have hprob : IsProbabilityMeasure
      (expFamilyMeasure volume gaussianLocCarrier gaussianLocStat η) := by
    rw [expFamilyMeasure_gaussianLoc η]; infer_instance
  have hc' : ∀ᵐ x ∂expFamilyMeasure volume gaussianLocCarrier gaussianLocStat η,
      y 0 * gaussianLocStat x 0 = c := hc.mono fun x hx ↦ by simpa [Fin.sum_univ_one] using hx
  have hc_eq : c = y 0 * η 0 := by
    have h_int : ∫ x, y 0 * gaussianLocStat x 0
        ∂expFamilyMeasure volume gaussianLocCarrier gaussianLocStat η = c := by
      rw [integral_congr_ae hc', integral_const]; simp
    rw [← h_int, integral_const_mul, ← expFamilyMeanParam_apply, expFamilyMeanParam_gaussianLoc]
  have hae0 : ∀ᵐ x ∂expFamilyMeasure volume gaussianLocCarrier gaussianLocStat η,
      (∑ j : Fin 1, y j * (gaussianLocStat x j -
        expFamilyMeanParam volume gaussianLocCarrier gaussianLocStat η j)) ^ 2 = 0 := by
    filter_upwards [hc'] with x hx
    simp only [Fin.sum_univ_one, Fin.isValue, gaussianLocStat_apply,
      expFamilyMeanParam_gaussianLoc] at hx ⊢
    rw [mul_sub, hx, hc_eq, sub_self, sq_eq_zero_iff]
  rw [integral_congr_ae hae0, integral_zero] at hquad
  simp only [Fin.sum_univ_one, Fin.isValue, expFamilyCovMatrix_gaussianLoc, mul_one] at hquad
  ext j; rw [Fin.eq_zero j]; exact mul_self_eq_zero.mp (by linarith)

end GaussianWitness

end ProbabilityTheory
