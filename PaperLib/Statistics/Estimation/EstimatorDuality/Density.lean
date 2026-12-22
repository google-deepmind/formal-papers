module

public import PaperLib.Statistics.Estimation.EstimatorDuality.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.WithDensity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Dominated Density Models for Unbiasedness and Bayes Estimation

Explicit density-level constructions and integral formulas for dominated statistical models where
both the sampling kernel and the prior admit densities with respect to `SFinite` dominating
measures, together with a concrete Bernoulli–Uniform witness exhibiting non-trivial nullspace
components and strict Bayes-risk reduction.

## Main declarations

- `PaperLib.ProbabilityTheory.densityKernel`,
  `PaperLib.ProbabilityTheory.isMarkovKernel_densityKernel`,
  `PaperLib.ProbabilityTheory.isMarkovKernel_densityKernel_of_integral`,
  `PaperLib.ProbabilityTheory.densityPrior`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_densityPrior`,
  `PaperLib.ProbabilityTheory.isProbabilityMeasure_densityPrior_of_integral`,
  `PaperLib.ProbabilityTheory.marginalDensity`, `PaperLib.ProbabilityTheory.posteriorDensity`:
  dominated model constructions and measurability/integrability bridges.
- `PaperLib.ProbabilityTheory.ae_integrable_likelihood_mul_prior`,
  `PaperLib.ProbabilityTheory.marginalModelMeasure_densityPrior_densityKernel_eq`,
  `PaperLib.ProbabilityTheory.integrable_marginalDensity`,
  `PaperLib.ProbabilityTheory.integral_marginalDensity_eq_one`,
  `PaperLib.ProbabilityTheory.ae_pos_marginalDensity`,
  `PaperLib.ProbabilityTheory.ae_integral_posteriorDensity_eq_one`,
  `PaperLib.ProbabilityTheory.ae_integrable_mul_density_of_memLp_marginal`,
  `PaperLib.ProbabilityTheory.coeFn_unbiasedOp_density_ae_eq_integral`,
  `PaperLib.ProbabilityTheory.ae_integrable_mul_posteriorDensity_of_memLp_prior`,
  `PaperLib.ProbabilityTheory.coeFn_bayesOp_density_ae_eq_integral`: integral formulas for
  dominated models on arbitrary measurable spaces without standard Borel hypotheses.
- `PaperLib.ProbabilityTheory.bernoulliLikelihood`,
  `PaperLib.ProbabilityTheory.marginalDensity_bernoulliUniform`,
  `PaperLib.ProbabilityTheory.marginalModelMeasure_bernoulliUniform`,
  `PaperLib.ProbabilityTheory.posteriorDensity_bernoulliUniform`,
  `PaperLib.ProbabilityTheory.coeFn_unbiasedOp_bernoulliUniform_ae_eq`,
  `PaperLib.ProbabilityTheory.coeFn_bayesOp_bernoulliUniform`,
  `PaperLib.ProbabilityTheory.ker_unbiasedOp_bernoulliUniform_eq_bot`,
  `PaperLib.ProbabilityTheory.mem_range_unbiasedOp_bernoulliUniform_iff`,
  `PaperLib.ProbabilityTheory.finrank_range_unbiasedOp_bernoulliUniform`,
  `PaperLib.ProbabilityTheory.isClosed_range_unbiasedOp_bernoulliUniform`,
  `PaperLib.ProbabilityTheory.range_unbiasedOp_bernoulliUniform_ne_top`,
  `PaperLib.ProbabilityTheory.range_bayesOp_bernoulliUniform_eq_top`,
  `PaperLib.ProbabilityTheory.mem_ker_bayesOp_bernoulliUniform_iff`,
  `PaperLib.ProbabilityTheory.bernoulliUniformProj_spec`: concrete Bernoulli–Uniform model,
  posterior densities, and range/kernel/projection characterizations.

## References

- E. L. Lehmann and G. Casella, *Theory of Point Estimation*, Springer, 1998.
- L. Wasserman, *All of Statistics: A Concise Course in Statistical Inference*, Springer, 2004.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace PaperLib.ProbabilityTheory

/-! ### Dominated density kernels, priors, marginal densities, and posterior densities -/

section KernelAndPrior

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- Kernel on `X` parameterized by `Θ` with density `p θ` relative to `μ`. -/
@[expose] noncomputable def densityKernel (μ : Measure X) [SFinite μ] (p : Θ → X → ℝ) :
    Kernel Θ X :=
  Kernel.withDensity (Kernel.const Θ μ) fun θ x ↦ ENNReal.ofReal (p θ x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.densityKernel`. -/
@[grind =] theorem densityKernel_def (μ : Measure X) [SFinite μ] (p : Θ → X → ℝ) :
    densityKernel μ p = Kernel.withDensity (Kernel.const Θ μ) fun θ x ↦ ENNReal.ofReal (p θ x) :=
  rfl

/-- `PaperLib.ProbabilityTheory.densityKernel μ p` is always an s-finite kernel. -/
instance instIsSFiniteKernelDensityKernel (μ : Measure X) [SFinite μ] (p : Θ → X → ℝ) :
    IsSFiniteKernel (densityKernel μ p) :=
  Kernel.IsSFiniteKernel.withDensity _ fun _ _ ↦ ENNReal.ofReal_ne_top

/-- Fiberwise evaluation of `PaperLib.ProbabilityTheory.densityKernel μ p` when
`Function.uncurry p` is measurable. -/
@[grind =] theorem densityKernel_apply {μ : Measure X} [SFinite μ] {p : Θ → X → ℝ}
    (hp : Measurable (Function.uncurry p)) (θ : Θ) :
    densityKernel μ p θ = μ.withDensity fun x ↦ ENNReal.ofReal (p θ x) := by
  rw [densityKernel_def, Kernel.withDensity_apply _ hp.ennreal_ofReal, Kernel.const_apply]

/-- `PaperLib.ProbabilityTheory.densityKernel μ p` is a Markov kernel when `Function.uncurry p` is
measurable and every fiber has `μ`-lintegral `1`. -/
theorem isMarkovKernel_densityKernel {μ : Measure X} [SFinite μ] {p : Θ → X → ℝ}
    (hp : Measurable (Function.uncurry p)) (hp_int : ∀ θ, ∫⁻ x, ENNReal.ofReal (p θ x) ∂μ = 1) :
    IsMarkovKernel (densityKernel μ p) :=
  ⟨fun θ ↦ ⟨by rw [densityKernel_apply hp θ, withDensity_apply _ .univ, Measure.restrict_univ,
    hp_int θ]⟩⟩

/-- `PaperLib.ProbabilityTheory.densityKernel μ p` is a Markov kernel when `p` is jointly
measurable, nonnegative, and `μ`-integrable with integral `1` on every fiber. -/
theorem isMarkovKernel_densityKernel_of_integral {μ : Measure X} [SFinite μ] {p : Θ → X → ℝ}
    (hp : Measurable (Function.uncurry p)) (hp_nonneg : ∀ θ x, 0 ≤ p θ x)
    (hp_int : ∀ θ, Integrable (p θ) μ) (hp_eq : ∀ θ, ∫ x, p θ x ∂μ = 1) :
    IsMarkovKernel (densityKernel μ p) :=
  isMarkovKernel_densityKernel hp fun θ ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hp_int θ) (ae_of_all _ (hp_nonneg θ)), hp_eq θ,
      ENNReal.ofReal_one]

/-- Integrability with respect to `PaperLib.ProbabilityTheory.densityKernel μ p θ` is equivalent to
`μ`-integrability against `p θ`. -/
theorem integrable_densityKernel_iff {μ : Measure X} [SFinite μ] {p : Θ → X → ℝ}
    (hp : Measurable (Function.uncurry p)) (hp_nonneg : ∀ θ x, 0 ≤ p θ x) (θ : Θ) {f : X → ℝ} :
    Integrable f (densityKernel μ p θ) ↔ Integrable (fun x ↦ f x * p θ x) μ := by
  have hpθ : Measurable (p θ) := hp.comp measurable_prodMk_left
  rw [densityKernel_apply hp θ, TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    hpθ.aemeasurable (ae_of_all _ (hp_nonneg θ))]
  simp_rw [smul_eq_mul, mul_comm (p θ _)]

/-- Bochner integration against `PaperLib.ProbabilityTheory.densityKernel μ p θ`. -/
theorem integral_densityKernel {μ : Measure X} [SFinite μ] {p : Θ → X → ℝ}
    (hp : Measurable (Function.uncurry p)) (hp_nonneg : ∀ θ x, 0 ≤ p θ x) (θ : Θ) (f : X → ℝ) :
    ∫ x, f x ∂(densityKernel μ p θ) = ∫ x, f x * p θ x ∂μ := by
  have hpθ : Measurable (p θ) := hp.comp measurable_prodMk_left
  rw [densityKernel_apply hp θ, TauCeti.MeasureTheory.integral_withDensity_ofReal
    hpθ.aemeasurable (ae_of_all _ (hp_nonneg θ))]
  simp_rw [smul_eq_mul, mul_comm (p θ _)]

omit [MeasurableSpace X] in
/-- Prior measure on `Θ` with density `π_d` relative to `ν`. -/
@[expose] noncomputable def densityPrior (ν : Measure Θ) (π_d : Θ → ℝ) : Measure Θ :=
  ν.withDensity fun θ ↦ ENNReal.ofReal (π_d θ)

omit [MeasurableSpace X] in
/-- Definitional unfolding of `PaperLib.ProbabilityTheory.densityPrior`. -/
@[grind =] theorem densityPrior_def (ν : Measure Θ) (π_d : Θ → ℝ) :
    densityPrior ν π_d = ν.withDensity fun θ ↦ ENNReal.ofReal (π_d θ) := rfl

omit [MeasurableSpace X] in
/-- `PaperLib.ProbabilityTheory.densityPrior ν π_d` is a probability measure when
`ENNReal.ofReal ∘ π_d` has `ν`-lintegral `1`. -/
theorem isProbabilityMeasure_densityPrior {ν : Measure Θ} {π_d : Θ → ℝ}
    (hπ_int : ∫⁻ θ, ENNReal.ofReal (π_d θ) ∂ν = 1) : IsProbabilityMeasure (densityPrior ν π_d) :=
  ⟨by rw [densityPrior_def, withDensity_apply _ .univ, Measure.restrict_univ, hπ_int]⟩

omit [MeasurableSpace X] in
/-- `PaperLib.ProbabilityTheory.densityPrior ν π_d` is a probability measure when `π_d` is
nonnegative and `ν`-integrable with integral `1`. -/
theorem isProbabilityMeasure_densityPrior_of_integral {ν : Measure Θ} {π_d : Θ → ℝ}
    (hπ_nonneg : ∀ θ, 0 ≤ π_d θ) (hπ_int : Integrable π_d ν) (hπ_eq : ∫ θ, π_d θ ∂ν = 1) :
    IsProbabilityMeasure (densityPrior ν π_d) :=
  isProbabilityMeasure_densityPrior <| by
    rw [← ofReal_integral_eq_lintegral_ofReal hπ_int (ae_of_all _ hπ_nonneg), hπ_eq,
      ENNReal.ofReal_one]

omit [MeasurableSpace X] in
/-- Integrability with respect to `PaperLib.ProbabilityTheory.densityPrior ν π_d` is equivalent to
`ν`-integrability against `π_d`. -/
theorem integrable_densityPrior_iff {ν : Measure Θ} {π_d : Θ → ℝ} (hπ : Measurable π_d)
    (hπ_nonneg : ∀ θ, 0 ≤ π_d θ) {f : Θ → ℝ} :
    Integrable f (densityPrior ν π_d) ↔ Integrable (fun θ ↦ f θ * π_d θ) ν := by
  rw [densityPrior_def, TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hπ.aemeasurable
    (ae_of_all _ hπ_nonneg)]
  simp_rw [smul_eq_mul, mul_comm (π_d _)]

omit [MeasurableSpace X] in
/-- Bochner integration against `PaperLib.ProbabilityTheory.densityPrior ν π_d`. -/
theorem integral_densityPrior {ν : Measure Θ} {π_d : Θ → ℝ} (hπ : Measurable π_d)
    (hπ_nonneg : ∀ θ, 0 ≤ π_d θ) (f : Θ → ℝ) :
    ∫ θ, f θ ∂(densityPrior ν π_d) = ∫ θ, f θ * π_d θ ∂ν := by
  rw [densityPrior_def, TauCeti.MeasureTheory.integral_withDensity_ofReal hπ.aemeasurable
    (ae_of_all _ hπ_nonneg)]
  simp_rw [smul_eq_mul, mul_comm (π_d _)]

end KernelAndPrior

section MarginalAndPosterior

variable {X Θ : Type*} [MeasurableSpace Θ]

/-- Marginal data density `x ↦ ∫ θ, p θ x * π_d θ ∂ν`. -/
@[expose] noncomputable def marginalDensity (ν : Measure Θ) (p : Θ → X → ℝ) (π_d : Θ → ℝ)
    (x : X) : ℝ :=
  ∫ θ, p θ x * π_d θ ∂ν

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.marginalDensity`. -/
@[grind =] theorem marginalDensity_def (ν : Measure Θ) (p : Θ → X → ℝ) (π_d : Θ → ℝ) (x : X) :
    marginalDensity ν p π_d x = ∫ θ, p θ x * π_d θ ∂ν := rfl

/-- Nonnegativity of `PaperLib.ProbabilityTheory.marginalDensity`. -/
theorem marginalDensity_nonneg (ν : Measure Θ) {p : Θ → X → ℝ} (hp_nonneg : ∀ θ x, 0 ≤ p θ x)
    {π_d : Θ → ℝ} (hπ_nonneg : ∀ θ, 0 ≤ π_d θ) (x : X) : 0 ≤ marginalDensity ν p π_d x :=
  integral_nonneg fun θ ↦ mul_nonneg (hp_nonneg θ x) (hπ_nonneg θ)

/-- Measurability of `PaperLib.ProbabilityTheory.marginalDensity`. -/
theorem measurable_marginalDensity [MeasurableSpace X] {ν : Measure Θ} [SFinite ν]
    {p : Θ → X → ℝ} (hp : Measurable (Function.uncurry p)) {π_d : Θ → ℝ} (hπ : Measurable π_d) :
    Measurable (marginalDensity ν p π_d) :=
  (hp.mul (hπ.comp measurable_fst)).stronglyMeasurable.integral_prod_left.measurable

/-- Posterior parameter density `θ ↦ p θ x * π_d θ / marginalDensity ν p π_d x` (totalized to
`0` when `marginalDensity ν p π_d x = 0`). -/
@[expose] noncomputable def posteriorDensity (ν : Measure Θ) (p : Θ → X → ℝ) (π_d : Θ → ℝ)
    (x : X) (θ : Θ) : ℝ := p θ x * π_d θ / marginalDensity ν p π_d x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.posteriorDensity`. -/
@[grind =] theorem posteriorDensity_def (ν : Measure Θ) (p : Θ → X → ℝ) (π_d : Θ → ℝ)
    (x : X) (θ : Θ) :
    posteriorDensity ν p π_d x θ = p θ x * π_d θ / marginalDensity ν p π_d x := rfl

/-- Nonnegativity of `PaperLib.ProbabilityTheory.posteriorDensity`. -/
theorem posteriorDensity_nonneg (ν : Measure Θ) {p : Θ → X → ℝ} (hp_nonneg : ∀ θ x, 0 ≤ p θ x)
    {π_d : Θ → ℝ} (hπ_nonneg : ∀ θ, 0 ≤ π_d θ) (x : X) (θ : Θ) :
    0 ≤ posteriorDensity ν p π_d x θ :=
  div_nonneg (mul_nonneg (hp_nonneg θ x) (hπ_nonneg θ))
    (marginalDensity_nonneg ν hp_nonneg hπ_nonneg x)

/-- Joint measurability of `PaperLib.ProbabilityTheory.posteriorDensity` on `X × Θ`. -/
theorem measurable_posteriorDensity [MeasurableSpace X] {ν : Measure Θ} [SFinite ν]
    {p : Θ → X → ℝ} (hp : Measurable (Function.uncurry p)) {π_d : Θ → ℝ} (hπ : Measurable π_d) :
    Measurable fun q : X × Θ ↦ posteriorDensity ν p π_d q.1 q.2 :=
  ((hp.comp measurable_swap).mul (hπ.comp measurable_snd)).div
    ((measurable_marginalDensity hp hπ).comp measurable_fst)

/-- Every fiber `posteriorDensity ν p π_d x` is `ν`-integrable. -/
theorem integrable_posteriorDensity (ν : Measure Θ) (p : Θ → X → ℝ) (π_d : Θ → ℝ) (x : X) :
    Integrable (posteriorDensity ν p π_d x) ν := by
  by_cases hm : marginalDensity ν p π_d x = 0
  · have hzero : posteriorDensity ν p π_d x = fun _ ↦ 0 := by
      ext θ; rw [posteriorDensity_def, hm, div_zero]
    rw [hzero]; exact integrable_zero _ _ _
  · have hint : Integrable (fun θ ↦ p θ x * π_d θ) ν := by
      by_contra hni; exact hm ((marginalDensity_def ν p π_d x).trans (integral_undef hni))
    exact hint.div_const (marginalDensity ν p π_d x)

/-- Normalization `∫ θ, posteriorDensity ν p π_d x θ ∂ν = 1` whenever
`marginalDensity ν p π_d x ≠ 0`. -/
theorem integral_posteriorDensity_eq_one {ν : Measure Θ} {p : Θ → X → ℝ} {π_d : Θ → ℝ} {x : X}
    (hm : marginalDensity ν p π_d x ≠ 0) : ∫ θ, posteriorDensity ν p π_d x θ ∂ν = 1 := by
  simp only [posteriorDensity_def, integral_div, ← marginalDensity_def]; exact div_self hm

end MarginalAndPosterior

/-! ### Integral formulas for dominated density models -/

section Formulas

variable {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]

/-- Any `f ∈ L²(marginalModelMeasure)` satisfies `x ↦ f x * p θ x ∈ L¹(μ)` for
`densityPrior ν π_d`-almost every `θ`. -/
theorem ae_integrable_mul_density_of_memLp_marginal {μ : Measure X} [SFinite μ] {ν : Measure Θ}
    {p : Θ → X → ℝ} (hp : Measurable (Function.uncurry p)) (hp_nonneg : ∀ θ x, 0 ≤ p θ x)
    (hp_int : ∀ θ, Integrable (p θ) μ) (hp_eq : ∀ θ, ∫ x, p θ x ∂μ = 1)
    {π_d : Θ → ℝ} (hπ_nonneg : ∀ θ, 0 ≤ π_d θ) (hπ_int : Integrable π_d ν)
    (hπ_eq : ∫ θ, π_d θ ∂ν = 1) {f : X → ℝ}
    (hf : MemLp f 2 (marginalModelMeasure (densityPrior ν π_d) (densityKernel μ p))) :
    ∀ᵐ θ ∂densityPrior ν π_d, Integrable (fun x ↦ f x * p θ x) μ := by
  have hprob := isProbabilityMeasure_densityPrior_of_integral hπ_nonneg hπ_int hπ_eq
  have hmark := isMarkovKernel_densityKernel_of_integral hp hp_nonneg hp_int hp_eq
  exact (ae_integrable_of_memLp_marginal hf).mono fun θ hθ ↦
    (integrable_densityKernel_iff hp hp_nonneg θ).mp hθ

/-- Integral representation of `unbiasedOp (densityPrior ν π_d) (densityKernel μ p) δ` on
arbitrary measurable spaces. -/
theorem coeFn_unbiasedOp_density_ae_eq_integral {μ : Measure X} [SFinite μ] {ν : Measure Θ}
    {p : Θ → X → ℝ} (hp : Measurable (Function.uncurry p)) (hp_nonneg : ∀ θ x, 0 ≤ p θ x)
    (hp_int : ∀ θ, Integrable (p θ) μ) (hp_eq : ∀ θ, ∫ x, p θ x ∂μ = 1)
    {π_d : Θ → ℝ} (hπ_nonneg : ∀ θ, 0 ≤ π_d θ) (hπ_int : Integrable π_d ν)
    (hπ_eq : ∫ θ, π_d θ ∂ν = 1)
    (δ : Lp ℝ 2 (marginalModelMeasure (densityPrior ν π_d) (densityKernel μ p))) :
    (@unbiasedOp _ _ _ _ (densityPrior ν π_d)
        (isProbabilityMeasure_densityPrior_of_integral hπ_nonneg hπ_int hπ_eq)
        (densityKernel μ p) (isMarkovKernel_densityKernel_of_integral hp hp_nonneg hp_int hp_eq)
        δ : Θ → ℝ) =ᵐ[densityPrior ν π_d] fun θ ↦ ∫ x, δ x * p θ x ∂μ := by
  have hprob := isProbabilityMeasure_densityPrior_of_integral hπ_nonneg hπ_int hπ_eq
  have hmark := isMarkovKernel_densityKernel_of_integral hp hp_nonneg hp_int hp_eq
  filter_upwards [coeFn_unbiasedOp_ae_eq_integral (densityPrior ν π_d) (densityKernel μ p) δ]
    with θ hθ
  rw [hθ, integral_densityKernel hp hp_nonneg θ]

section Dominated

variable {μ : Measure X} [SFinite μ] {ν : Measure Θ} [SFinite ν]
  {p : Θ → X → ℝ} (hp : Measurable (Function.uncurry p)) (hp_nonneg : ∀ θ x, 0 ≤ p θ x)
  (hp_int : ∀ θ, Integrable (p θ) μ) (hp_eq : ∀ θ, ∫ x, p θ x ∂μ = 1)
  {π_d : Θ → ℝ} (hπ : Measurable π_d) (hπ_nonneg : ∀ θ, 0 ≤ π_d θ) (hπ_int : Integrable π_d ν)

include hp hp_nonneg hp_int hp_eq hπ hπ_nonneg hπ_int

/-- For `μ`-almost every `x`, `θ ↦ p θ x * π_d θ` is `ν`-integrable. -/
theorem ae_integrable_likelihood_mul_prior :
    ∀ᵐ x ∂μ, Integrable (fun θ ↦ p θ x * π_d θ) ν := by
  have hmeas : Measurable fun q : X × Θ ↦ ENNReal.ofReal (p q.2 q.1 * π_d q.2) :=
    ((hp.comp measurable_swap).mul (hπ.comp measurable_snd)).ennreal_ofReal
  have hton : ∫⁻ x, (∫⁻ θ, ENNReal.ofReal (p θ x * π_d θ) ∂ν) ∂μ < ∞ := by
    rw [← lintegral_prod _ hmeas.aemeasurable, lintegral_prod_symm _ hmeas.aemeasurable]
    have hswap : ∫⁻ θ, ∫⁻ x, ENNReal.ofReal (p θ x * π_d θ) ∂μ ∂ν =
        ∫⁻ θ, ENNReal.ofReal (π_d θ) ∂ν := by
      refine lintegral_congr fun θ ↦ ?_
      have hpθ : Measurable (p θ) := hp.comp measurable_prodMk_left
      simp_rw [mul_comm (p θ _), ENNReal.ofReal_mul (hπ_nonneg θ)]
      rw [lintegral_const_mul _ hpθ.ennreal_ofReal,
        ← ofReal_integral_eq_lintegral_ofReal (hp_int θ) (ae_of_all _ (hp_nonneg θ)),
        hp_eq θ, ENNReal.ofReal_one, mul_one]
    rw [hswap, ← ofReal_integral_eq_lintegral_ofReal hπ_int (ae_of_all _ hπ_nonneg)]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top hmeas.lintegral_prod_right' hton.ne] with x hx
  refine ⟨((hp.comp measurable_prodMk_right).mul hπ).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (hp_nonneg _ x) (hπ_nonneg _))]
    using hx

/-- In a dominated model, the marginal data measure equals `μ.withDensity` against
`PaperLib.ProbabilityTheory.marginalDensity`. -/
theorem marginalModelMeasure_densityPrior_densityKernel_eq :
    marginalModelMeasure (densityPrior ν π_d) (densityKernel μ p) =
      μ.withDensity fun x ↦ ENNReal.ofReal (marginalDensity ν p π_d x) := by
  ext s hs
  rw [marginalModelMeasure_def, Measure.bind_apply hs (Kernel.aemeasurable _),
    withDensity_apply _ hs]
  have h_ae : (fun x ↦ ENNReal.ofReal (marginalDensity ν p π_d x)) =ᵐ[μ]
      fun x ↦ ∫⁻ θ, ENNReal.ofReal (p θ x * π_d θ) ∂ν := by
    filter_upwards [ae_integrable_likelihood_mul_prior hp hp_nonneg hp_int hp_eq hπ hπ_nonneg
      hπ_int] with x hx
    rw [marginalDensity_def, ofReal_integral_eq_lintegral_ofReal hx
      (ae_of_all _ fun θ ↦ mul_nonneg (hp_nonneg θ x) (hπ_nonneg θ))]
  rw [lintegral_congr_ae (ae_restrict_of_ae h_ae)]
  have h1 : ∀ θ, (densityKernel μ p θ) s = ∫⁻ x in s, ENNReal.ofReal (p θ x) ∂μ := fun θ ↦ by
    rw [densityKernel_apply hp θ, withDensity_apply _ hs]
  simp_rw [h1]
  rw [densityPrior_def, lintegral_withDensity_eq_lintegral_mul _ hπ.ennreal_ofReal]
  swap; · exact hp.ennreal_ofReal.lintegral_prod_right'
  simp only [Pi.mul_apply]
  have hprod : ∫⁻ θ, (ENNReal.ofReal (π_d θ) * ∫⁻ x in s, ENNReal.ofReal (p θ x) ∂μ) ∂ν =
      ∫⁻ θ, ∫⁻ x in s, ENNReal.ofReal (p θ x * π_d θ) ∂μ ∂ν := by
    refine lintegral_congr fun θ ↦ ?_
    have hpθ : Measurable (p θ) := hp.comp measurable_prodMk_left
    rw [← lintegral_const_mul _ hpθ.ennreal_ofReal]
    exact lintegral_congr fun x ↦ by rw [mul_comm (p θ x), ENNReal.ofReal_mul (hπ_nonneg θ)]
  rw [hprod]
  exact lintegral_lintegral_swap ((hp.mul (hπ.comp measurable_fst)).ennreal_ofReal.aemeasurable)

/-- Under the marginal measure, `marginalDensity ν p π_d x` is strictly positive almost everywhere.
-/
theorem ae_pos_marginalDensity :
    ∀ᵐ x ∂marginalModelMeasure (densityPrior ν π_d) (densityKernel μ p),
      0 < marginalDensity ν p π_d x := by
  rw [marginalModelMeasure_densityPrior_densityKernel_eq hp hp_nonneg hp_int hp_eq
    hπ hπ_nonneg hπ_int, ae_withDensity_iff (measurable_marginalDensity hp hπ).ennreal_ofReal]
  exact ae_of_all _ fun _ hx ↦ ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx)

/-- Under the marginal measure, `posteriorDensity ν p π_d x` integrates to `1` almost everywhere. -/
theorem ae_integral_posteriorDensity_eq_one :
    ∀ᵐ x ∂marginalModelMeasure (densityPrior ν π_d) (densityKernel μ p),
      ∫ θ, posteriorDensity ν p π_d x θ ∂ν = 1 :=
  (ae_pos_marginalDensity hp hp_nonneg hp_int hp_eq hπ hπ_nonneg hπ_int).mono fun _ hx ↦
    integral_posteriorDensity_eq_one hx.ne'

omit hπ_int in
private lemma integrable_mul_likelihood_prior_prod {f : Θ → ℝ} (hf_meas : Measurable f)
    (hf_int : Integrable (fun θ ↦ ‖f θ‖ * π_d θ) ν) :
    Integrable (fun q : X × Θ ↦ f q.2 * (p q.2 q.1 * π_d q.2)) (μ.prod ν) := by
  rw [integrable_prod_iff']
  · refine ⟨ae_of_all _ fun θ ↦ ((hp_int θ).const_mul (f θ * π_d θ)).congr
      (ae_of_all _ fun x ↦ by ring), ?_⟩
    have heq : (fun θ ↦ ∫ x, ‖f θ * (p θ x * π_d θ)‖ ∂μ) = fun θ ↦ ‖f θ‖ * π_d θ := by
      ext θ
      have hnorm : (fun x ↦ ‖f θ * (p θ x * π_d θ)‖) = fun x ↦ (‖f θ‖ * π_d θ) * p θ x := by
        ext x; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hp_nonneg θ x),
          abs_of_nonneg (hπ_nonneg θ), Real.norm_eq_abs]; ring
      rw [hnorm, integral_const_mul, hp_eq θ, mul_one]
    rwa [heq]
  · exact ((hf_meas.comp measurable_snd).mul
      ((hp.comp measurable_swap).mul (hπ.comp measurable_snd))).aestronglyMeasurable

omit hπ_int in
private lemma ae_integrable_mul_likelihood_prior_of_integrable {f : Θ → ℝ}
    (hf : Integrable f (densityPrior ν π_d)) :
    ∀ᵐ x ∂μ, Integrable (fun θ ↦ f θ * (p θ x * π_d θ)) ν := by
  let f' := hf.aestronglyMeasurable.mk f
  have hf_ae : f =ᵐ[densityPrior ν π_d] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hmul_ae : (fun θ ↦ f θ * π_d θ) =ᵐ[ν] fun θ ↦ f' θ * π_d θ := by
    rw [densityPrior_def, EventuallyEq, ae_withDensity_iff hπ.ennreal_ofReal] at hf_ae
    filter_upwards [hf_ae] with θ hθ
    by_cases h0 : π_d θ = 0
    · simp [h0]
    · exact congrArg (· * π_d θ)
        (hθ (ENNReal.ofReal_pos.mpr ((hπ_nonneg θ).lt_of_ne' h0)).ne')
  have hint := integrable_mul_likelihood_prior_prod hp hp_nonneg hp_int hp_eq hπ hπ_nonneg
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    ((integrable_densityPrior_iff hπ hπ_nonneg).mp (hf.congr hf_ae).norm)
  filter_upwards [hint.prod_right_ae] with x hx
  exact hx.congr (hmul_ae.mono fun θ hθ ↦ by dsimp only; linear_combination -p θ x * hθ)

section Normalized

variable (hπ_eq : ∫ θ, π_d θ ∂ν = 1)
include hπ_eq

/-- The marginal density is `μ`-integrable. -/
theorem integrable_marginalDensity : Integrable (marginalDensity ν p π_d) μ := by
  have hprob := isProbabilityMeasure_densityPrior_of_integral hπ_nonneg hπ_int hπ_eq
  have hmark := isMarkovKernel_densityKernel_of_integral hp hp_nonneg hp_int hp_eq
  exact TauCeti.MeasureTheory.integrable_of_eq_withDensity
    (marginalModelMeasure_densityPrior_densityKernel_eq hp hp_nonneg hp_int hp_eq hπ hπ_nonneg
      hπ_int)
    (measurable_marginalDensity hp hπ).aemeasurable
    (ae_of_all _ (marginalDensity_nonneg ν hp_nonneg hπ_nonneg))

/-- The marginal density integrates to `1` against `μ`. -/
theorem integral_marginalDensity_eq_one : ∫ x, marginalDensity ν p π_d x ∂μ = 1 := by
  have hprob := isProbabilityMeasure_densityPrior_of_integral hπ_nonneg hπ_int hπ_eq
  have hmark := isMarkovKernel_densityKernel_of_integral hp hp_nonneg hp_int hp_eq
  have hm_eq := marginalModelMeasure_densityPrior_densityKernel_eq hp hp_nonneg hp_int hp_eq
    hπ hπ_nonneg hπ_int
  have huniv : ∫⁻ x, ENNReal.ofReal (marginalDensity ν p π_d x) ∂μ = 1 := by
    rw [← Measure.restrict_univ (μ := μ), ← withDensity_apply _ .univ, ← hm_eq, measure_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_marginalDensity hp hp_nonneg hp_int hp_eq hπ hπ_nonneg hπ_int hπ_eq)
    (ae_of_all _ (marginalDensity_nonneg ν hp_nonneg hπ_nonneg))] at huniv
  exact ENNReal.ofReal_eq_one.mp huniv

/-- Any `f ∈ L²(densityPrior ν π_d)` satisfies `θ ↦ f θ * posteriorDensity ν p π_d x θ ∈ L¹(ν)`
for `marginalModelMeasure`-almost every `x`. -/
theorem ae_integrable_mul_posteriorDensity_of_memLp_prior {f : Θ → ℝ}
    (hf : MemLp f 2 (densityPrior ν π_d)) :
    ∀ᵐ x ∂marginalModelMeasure (densityPrior ν π_d) (densityKernel μ p),
      Integrable (fun θ ↦ f θ * posteriorDensity ν p π_d x θ) ν := by
  have hprob := isProbabilityMeasure_densityPrior_of_integral hπ_nonneg hπ_int hπ_eq
  have hac : marginalModelMeasure (densityPrior ν π_d) (densityKernel μ p) ≪ μ := by
    rw [marginalModelMeasure_densityPrior_densityKernel_eq hp hp_nonneg hp_int hp_eq
      hπ hπ_nonneg hπ_int]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [hac.ae_le (ae_integrable_mul_likelihood_prior_of_integrable hp hp_nonneg hp_int
    hp_eq hπ hπ_nonneg (hf.integrable one_le_two))] with x hx
  simpa only [posteriorDensity_def, mul_div_assoc] using hx.div_const (marginalDensity ν p π_d x)

omit [MeasurableSpace X] [SFinite μ] [SFinite ν] hp hp_int hp_eq hπ hπ_int hπ_eq in
private lemma sq_integral_posterior_le {x : X} (hm : 0 < marginalDensity ν p π_d x) {γ : Θ → ℝ}
    (hγ1 : Integrable (fun θ ↦ γ θ * (p θ x * π_d θ)) ν)
    (hγ2 : Integrable (fun θ ↦ γ θ ^ 2 * (p θ x * π_d θ)) ν) :
    (∫ θ, γ θ * posteriorDensity ν p π_d x θ ∂ν) ^ 2 * marginalDensity ν p π_d x ≤
      ∫ θ, γ θ ^ 2 * (p θ x * π_d θ) ∂ν := by
  let q : Θ → ℝ := posteriorDensity ν p π_d x
  let m : ℝ := ∫ θ, γ θ * q θ ∂ν
  have hγq1 : Integrable (fun θ ↦ γ θ * q θ) ν := by
    simpa only [q, posteriorDensity_def, mul_div_assoc] using hγ1.div_const _
  have hγq2 : Integrable (fun θ ↦ γ θ ^ 2 * q θ) ν := by
    simpa only [q, posteriorDensity_def, mul_div_assoc] using hγ2.div_const _
  have hnonneg : 0 ≤ ∫ θ, (γ θ ^ 2 * q θ - 2 * m * (γ θ * q θ) + m ^ 2 * q θ) ∂ν :=
    integral_nonneg fun θ ↦ by
      rw [show γ θ ^ 2 * q θ - 2 * m * (γ θ * q θ) + m ^ 2 * q θ = (γ θ - m) ^ 2 * q θ by ring]
      exact mul_nonneg (sq_nonneg _) (posteriorDensity_nonneg ν hp_nonneg hπ_nonneg x θ)
  have hsub : ∫ θ, (γ θ ^ 2 * q θ - 2 * m * (γ θ * q θ)) ∂ν =
      (∫ θ, γ θ ^ 2 * q θ ∂ν) - 2 * m * m := by
    rw [integral_sub hγq2 (hγq1.const_mul (2 * m)), integral_const_mul]
  rw [integral_add (f := fun θ ↦ γ θ ^ 2 * q θ - 2 * m * (γ θ * q θ))
      (g := fun θ ↦ m ^ 2 * q θ) (hγq2.sub (hγq1.const_mul (2 * m)))
      ((integrable_posteriorDensity ν p π_d x).const_mul (m ^ 2)), hsub,
    integral_const_mul, integral_posteriorDensity_eq_one hm.ne'] at hnonneg
  have hsq : m ^ 2 ≤ ∫ θ, γ θ ^ 2 * q θ ∂ν := by linarith
  have heq : (fun θ ↦ γ θ ^ 2 * q θ) =
      fun θ ↦ (γ θ ^ 2 * (p θ x * π_d θ)) / marginalDensity ν p π_d x := by
    ext θ; simp only [q, posteriorDensity_def, mul_div_assoc]
  rw [heq, integral_div] at hsq
  exact (le_div_iff₀ hm).mp hsq

/-- Posterior-density integral representation of
`bayesOp (densityPrior ν π_d) (densityKernel μ p) γ` on arbitrary measurable spaces (no standard
Borel assumptions needed). -/
theorem coeFn_bayesOp_density_ae_eq_integral (γ : Lp ℝ 2 (densityPrior ν π_d)) :
    (@bayesOp _ _ _ _ (densityPrior ν π_d)
        (isProbabilityMeasure_densityPrior_of_integral hπ_nonneg hπ_int hπ_eq)
        (densityKernel μ p) (isMarkovKernel_densityKernel_of_integral hp hp_nonneg hp_int hp_eq)
        γ : X → ℝ) =ᵐ[marginalModelMeasure (densityPrior ν π_d) (densityKernel μ p)]
      fun x ↦ ∫ θ, γ θ * posteriorDensity ν p π_d x θ ∂ν := by
  have hprob := isProbabilityMeasure_densityPrior_of_integral hπ_nonneg hπ_int hπ_eq
  have hmark := isMarkovKernel_densityKernel_of_integral hp hp_nonneg hp_int hp_eq
  let π := densityPrior ν π_d
  let P := densityKernel μ p
  let m := marginalModelMeasure π P
  let m_d := marginalDensity ν p π_d
  let q := posteriorDensity ν p π_d
  let g : X → ℝ := fun x ↦ ∫ θ, γ θ * q x θ ∂ν
  have hγ_meas : Measurable (γ : Θ → ℝ) := (Lp.stronglyMeasurable γ).measurable
  have hm_d_meas : Measurable m_d := measurable_marginalDensity hp hπ
  have hm_d_nn : 0 ≤ᵐ[μ] m_d := ae_of_all _ (marginalDensity_nonneg ν hp_nonneg hπ_nonneg)
  have hg_sm : StronglyMeasurable g :=
    ((hγ_meas.comp measurable_snd).mul
      (measurable_posteriorDensity hp hπ)).stronglyMeasurable.integral_prod_right
  have hm_eq : m = μ.withDensity fun x ↦ ENNReal.ofReal (m_d x) :=
    marginalModelMeasure_densityPrior_densityKernel_eq hp hp_nonneg hp_int hp_eq hπ hπ_nonneg
      hπ_int
  have hG2_prod := integrable_mul_likelihood_prior_prod hp hp_nonneg hp_int hp_eq hπ hπ_nonneg
    (hγ_meas.pow_const 2)
    ((integrable_densityPrior_iff hπ hπ_nonneg).mp (Lp.memLp γ).integrable_sq.norm)
  have hg1_ae := ae_integrable_mul_likelihood_prior_of_integrable hp hp_nonneg hp_int hp_eq hπ
    hπ_nonneg ((Lp.memLp γ).integrable one_le_two)
  have hg_memLp : MemLp g 2 m := by
    rw [memLp_two_iff_integrable_sq hg_sm.aestronglyMeasurable, hm_eq,
      TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hm_d_meas.aemeasurable hm_d_nn]
    simp_rw [smul_eq_mul, mul_comm (m_d _)]
    refine hG2_prod.integral_prod_left.mono'
      ((hg_sm.pow 2).mul hm_d_meas.stronglyMeasurable).aestronglyMeasurable ?_
    filter_upwards [hg1_ae, hG2_prod.prod_right_ae] with x hx1 hx2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
      (marginalDensity_nonneg ν hp_nonneg hπ_nonneg x))]
    rcases (marginalDensity_nonneg ν hp_nonneg hπ_nonneg x).eq_or_lt with hm0 | hmpos
    · rw [← hm0, mul_zero]; exact integral_nonneg fun θ ↦
        mul_nonneg (sq_nonneg _) (mul_nonneg (hp_nonneg θ x) (hπ_nonneg θ))
    · exact sq_integral_posterior_le hp_nonneg hπ_nonneg hmpos hx1 hx2
  let δ₀ : Lp ℝ 2 m := hg_memLp.toLp g
  have h_eq : bayesOp π P γ = δ₀ := by
    refine ext_inner_right ℝ fun δ ↦ ?_
    have hδ_meas : Measurable (δ : X → ℝ) := (Lp.stronglyMeasurable δ).measurable
    have hδ2_int : Integrable (fun x ↦ δ x ^ 2 * m_d x) μ := by
      have hsq : Integrable (fun x ↦ δ x ^ 2) m := (Lp.memLp δ).integrable_sq
      rw [hm_eq, TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hm_d_meas.aemeasurable
        hm_d_nn] at hsq
      simpa only [smul_eq_mul, mul_comm (m_d _)] using hsq
    have hG1_prod :
        Integrable (fun z : X × Θ ↦ δ z.1 ^ 2 * (p z.2 z.1 * π_d z.2)) (μ.prod ν) := by
      rw [integrable_prod_iff]
      · refine ⟨(ae_integrable_likelihood_mul_prior hp hp_nonneg hp_int hp_eq hπ hπ_nonneg
            hπ_int).mono fun x hx ↦ hx.const_mul (δ x ^ 2), ?_⟩
        have heq : (fun x ↦ ∫ θ, ‖δ x ^ 2 * (p θ x * π_d θ)‖ ∂ν) = fun x ↦ δ x ^ 2 * m_d x := by
          ext x
          have hnorm : (fun θ ↦ ‖δ x ^ 2 * (p θ x * π_d θ)‖) =
              fun θ ↦ δ x ^ 2 * (p θ x * π_d θ) := by
            ext θ; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _)
              (mul_nonneg (hp_nonneg θ x) (hπ_nonneg θ)))]
          rw [hnorm, integral_const_mul]; rfl
        rwa [heq]
      · exact (((hδ_meas.pow_const 2).comp measurable_fst).mul
          ((hp.comp measurable_swap).mul (hπ.comp measurable_snd))).aestronglyMeasurable
    let F : X × Θ → ℝ := fun z ↦ δ z.1 * γ z.2 * (p z.2 z.1 * π_d z.2)
    have hF_prod : Integrable F (μ.prod ν) := by
      refine (hG1_prod.add hG2_prod).mono' (((hδ_meas.comp measurable_fst).mul
        (hγ_meas.comp measurable_snd)).mul
        ((hp.comp measurable_swap).mul (hπ.comp measurable_snd))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      have hpw : 0 ≤ p z.2 z.1 * π_d z.2 := mul_nonneg (hp_nonneg z.2 z.1) (hπ_nonneg z.2)
      have hab : |δ z.1 * γ z.2| ≤ δ z.1 ^ 2 + γ z.2 ^ 2 := by
        nlinarith [sq_nonneg (|δ z.1| - |γ z.2|), abs_mul (δ z.1) (γ z.2), sq_abs (δ z.1),
          sq_abs (γ z.2), sq_nonneg (δ z.1), sq_nonneg (γ z.2)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpw]
      calc |δ z.1 * γ z.2| * (p z.2 z.1 * π_d z.2)
          ≤ (δ z.1 ^ 2 + γ z.2 ^ 2) * (p z.2 z.1 * π_d z.2) :=
            mul_le_mul_of_nonneg_right hab hpw
        _ = ((fun z : X × Θ ↦ δ z.1 ^ 2 * (p z.2 z.1 * π_d z.2)) +
              fun z : X × Θ ↦ γ z.2 ^ 2 * (p z.2 z.1 * π_d z.2)) z := by
            dsimp only [Pi.add_apply]; ring
    have hlhs : ⟪bayesOp π P γ, δ⟫_ℝ = ∫ z : X × Θ, F z ∂(μ.prod ν) := by
      rw [← inner_unbiasedOp_eq_inner_bayesOp, L2.inner_def]
      have hae_π : (fun θ ↦ inner ℝ (γ θ) ((unbiasedOp π P δ : Θ → ℝ) θ)) =ᵐ[π]
          fun θ ↦ (∫ x, δ x * p θ x ∂μ) * γ θ :=
        (coeFn_unbiasedOp_density_ae_eq_integral hp hp_nonneg hp_int hp_eq hπ_nonneg hπ_int hπ_eq
          δ).mono fun θ hθ ↦ by
            dsimp only; rw [hθ, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
              RCLike.re_to_real]
      rw [integral_congr_ae hae_π, integral_densityPrior hπ hπ_nonneg]
      have hswap : ∫ θ, ((∫ x, δ x * p θ x ∂μ) * γ θ) * π_d θ ∂ν =
          ∫ θ, ∫ x, F (x, θ) ∂μ ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
        dsimp only; rw [mul_assoc, ← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [F]; ring)
      rw [hswap, ← integral_prod_symm _ hF_prod]
    have hrhs : ⟪δ₀, δ⟫_ℝ = ∫ z : X × Θ, F z ∂(μ.prod ν) := by
      rw [L2.inner_def]
      have hae_m : (fun x ↦ inner ℝ (δ₀ x) (δ x)) =ᵐ[m] fun x ↦ g x * δ x :=
        hg_memLp.coeFn_toLp.mono fun x hx ↦ by
          dsimp only; rw [hx, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
            RCLike.re_to_real, mul_comm]
      rw [integral_congr_ae hae_m, hm_eq, TauCeti.MeasureTheory.integral_withDensity_ofReal
        hm_d_meas.aemeasurable hm_d_nn, integral_prod _ hF_prod]
      refine integral_congr_ae ?_
      filter_upwards [ae_integrable_likelihood_mul_prior hp hp_nonneg hp_int hp_eq
        hπ hπ_nonneg hπ_int] with x hxm
      rw [smul_eq_mul]
      rcases (marginalDensity_nonneg ν hp_nonneg hπ_nonneg x).eq_or_lt with hm0 | hmpos
      · have hzero : (fun θ ↦ p θ x * π_d θ) =ᵐ[ν] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae
            (ae_of_all _ fun θ ↦ mul_nonneg (hp_nonneg θ x) (hπ_nonneg θ)) hxm).mp hm0.symm
        have hFzero : (fun θ ↦ F (x, θ)) =ᵐ[ν] fun _ ↦ 0 :=
          hzero.mono fun θ hθ ↦ by dsimp only; simp [F, hθ]
        have hF0 : ∫ θ, F (x, θ) ∂ν = 0 := by rw [integral_congr_ae hFzero, integral_zero]
        dsimp only [m_d]; rw [← hm0, zero_mul, hF0]
      · have hF_eq : (fun θ ↦ F (x, θ)) = fun θ ↦ (m_d x * δ x) * (γ θ * q x θ) := by
          ext θ
          have hdiv : q x θ * m_d x = p θ x * π_d θ := by
            simp only [q, posteriorDensity_def]; exact div_mul_cancel₀ _ hmpos.ne'
          calc F (x, θ) = δ x * γ θ * (q x θ * m_d x) := by simp only [F, hdiv]
            _ = _ := by ring
        rw [hF_eq, integral_const_mul]; dsimp only [g, m_d]; ring
    exact hlhs.trans hrhs.symm
  exact (Lp.ext_iff.mp h_eq).trans hg_memLp.coeFn_toLp

end Normalized

end Dominated

end Formulas

/-! ### Concrete Bernoulli–Uniform positive witness -/

section BernoulliUniform

/-- Clamped Bernoulli likelihood density `p(θ, true) = clamp_{[0,1]}(θ)` and
`p(θ, false) = 1 - clamp_{[0,1]}(θ)`. -/
@[expose] def bernoulliLikelihood (θ : ℝ) (x : Bool) : ℝ :=
  if x then max 0 (min 1 θ) else 1 - max 0 (min 1 θ)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.bernoulliLikelihood`. -/
@[grind =] theorem bernoulliLikelihood_def (θ : ℝ) (x : Bool) :
    bernoulliLikelihood θ x = if x then max 0 (min 1 θ) else 1 - max 0 (min 1 θ) := rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.bernoulliLikelihood` at `false`. -/
@[simp, grind =] theorem bernoulliLikelihood_false (θ : ℝ) :
    bernoulliLikelihood θ false = 1 - max 0 (min 1 θ) := rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.bernoulliLikelihood` at `true`. -/
@[simp, grind =] theorem bernoulliLikelihood_true (θ : ℝ) :
    bernoulliLikelihood θ true = max 0 (min 1 θ) := rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.bernoulliLikelihood` at `false` for `θ ∈ [0, 1]`. -/
theorem bernoulliLikelihood_false_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    bernoulliLikelihood θ false = 1 - θ := by
  rw [bernoulliLikelihood_false, min_eq_right hθ.2, max_eq_right hθ.1]

/-- Evaluation of `PaperLib.ProbabilityTheory.bernoulliLikelihood` at `true` for `θ ∈ [0, 1]`. -/
theorem bernoulliLikelihood_true_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    bernoulliLikelihood θ true = θ := by
  rw [bernoulliLikelihood_true, min_eq_right hθ.2, max_eq_right hθ.1]

/-- Nonnegativity of `PaperLib.ProbabilityTheory.bernoulliLikelihood`. -/
theorem bernoulliLikelihood_nonneg (θ : ℝ) (x : Bool) : 0 ≤ bernoulliLikelihood θ x := by
  have h0 : 0 ≤ max 0 (min 1 θ) := le_max_left _ _
  have h1 : max 0 (min 1 θ) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  cases x <;> simp only [bernoulliLikelihood_false, bernoulliLikelihood_true] <;> linarith

/-- Joint measurability of `Function.uncurry PaperLib.ProbabilityTheory.bernoulliLikelihood`. -/
theorem measurable_bernoulliLikelihood : Measurable (Function.uncurry bernoulliLikelihood) := by
  have hclamp : Measurable fun z : ℝ × Bool ↦ max 0 (min 1 z.1) :=
    (continuous_const.max (continuous_const.min continuous_fst)).measurable
  exact Measurable.ite (measurable_snd (measurableSet_singleton true))
    hclamp (measurable_const.sub hclamp)

private lemma integral_count_bool (f : Bool → ℝ) :
    ∫ x, f x ∂(Measure.count : Measure Bool) = f false + f true := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]; ring

/-- Every parameter fiber of `PaperLib.ProbabilityTheory.bernoulliLikelihood` integrates to `1`
under `Measure.count`. -/
theorem integral_bernoulliLikelihood_count (θ : ℝ) :
    ∫ x, bernoulliLikelihood θ x ∂(Measure.count : Measure Bool) = 1 := by
  rw [integral_count_bool, bernoulliLikelihood_false, bernoulliLikelihood_true]; ring

private lemma densityPrior_indicator_Ioo_eq :
    densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1) = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [densityPrior_def, ← withDensity_indicator_one measurableSet_Ioo]
  congr 1; ext θ; by_cases h : θ ∈ Ioo (0 : ℝ) 1 <;> simp [h]

private lemma integrable_indicator_Ioo_one :
    Integrable (Set.indicator (Ioo (0 : ℝ) 1) (1 : ℝ → ℝ)) volume :=
  (integrable_indicator_iff measurableSet_Ioo).mpr <|
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma integral_Ioo_poly4 (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    ∫ θ in Ioo (0 : ℝ) 1, (c₀ + c₁ * θ + c₂ * θ ^ 2 + c₃ * θ ^ 3 + c₄ * θ ^ 4) ∂volume =
      c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hi (k : ℕ) : IntervalIntegrable (fun θ : ℝ ↦ θ ^ k) volume 0 1 :=
    (continuous_pow k).intervalIntegrable 0 1
  have hc : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ c₁ * θ) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add
      (((hc.add h1).add ((hi 2).const_mul c₂)).add ((hi 3).const_mul c₃)) ((hi 4).const_mul c₄),
    intervalIntegral.integral_add ((hc.add h1).add ((hi 2).const_mul c₂)) ((hi 3).const_mul c₃),
    intervalIntegral.integral_add (hc.add h1) ((hi 2).const_mul c₂),
    intervalIntegral.integral_add hc h1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp only [integral_id, integral_pow]; ring

private lemma integral_Ioo_ae_poly4 {u : ℝ → ℝ} (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (hu : u =ᵐ[densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)]
      fun θ ↦ c₀ + c₁ * θ + c₂ * θ ^ 2 + c₃ * θ ^ 3 + c₄ * θ ^ 4) :
    ∫ θ, u θ ∂densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1) =
      c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 := by
  rw [densityPrior_indicator_Ioo_eq] at hu ⊢; rw [integral_congr_ae hu, integral_Ioo_poly4]

private lemma intervalIntegral_Ioo_ae_poly4 {u : ℝ → ℝ} (c₀ c₁ c₂ c₃ c₄ : ℝ)
    (hu : u =ᵐ[densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)]
      fun θ ↦ c₀ + c₁ * θ + c₂ * θ ^ 2 + c₃ * θ ^ 3 + c₄ * θ ^ 4) :
    ∫ θ in (0 : ℝ)..1, u θ = c₀ + c₁ / 2 + c₂ / 3 + c₃ / 4 + c₄ / 5 := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← densityPrior_indicator_Ioo_eq]
  exact integral_Ioo_ae_poly4 c₀ c₁ c₂ c₃ c₄ hu

private lemma indicator_Ioo_nonneg (θ : ℝ) :
    0 ≤ Set.indicator (Ioo (0 : ℝ) 1) (1 : ℝ → ℝ) θ := by
  by_cases h : θ ∈ Ioo (0 : ℝ) 1 <;> simp [h]

private lemma integral_indicator_Ioo_one :
    ∫ θ, Set.indicator (Ioo (0 : ℝ) 1) (1 : ℝ → ℝ) θ ∂volume = 1 := by
  rw [integral_indicator measurableSet_Ioo]; simp

/-- The uniform density `Set.indicator (Ioo 0 1) 1` induces a probability prior on `ℝ`. -/
theorem isProbabilityMeasure_bernoulliUniformPrior :
    IsProbabilityMeasure (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)) :=
  isProbabilityMeasure_densityPrior_of_integral indicator_Ioo_nonneg integrable_indicator_Ioo_one
    integral_indicator_Ioo_one

/-- `PaperLib.ProbabilityTheory.densityKernel Measure.count bernoulliLikelihood` is a Markov
kernel. -/
theorem isMarkovKernel_bernoulliLikelihood :
    IsMarkovKernel (densityKernel Measure.count bernoulliLikelihood) :=
  isMarkovKernel_densityKernel_of_integral measurable_bernoulliLikelihood bernoulliLikelihood_nonneg
    (fun _ ↦ Integrable.of_finite) integral_bernoulliLikelihood_count

/-- Marginal density of the Bernoulli–Uniform model equals `1 / 2` on both `false` and `true`. -/
theorem marginalDensity_bernoulliUniform (x : Bool) :
    marginalDensity volume bernoulliLikelihood (Set.indicator (Ioo (0 : ℝ) 1) 1) x = 1 / 2 := by
  rw [marginalDensity_def]
  have hmul : (fun θ ↦ bernoulliLikelihood θ x * Set.indicator (Ioo (0 : ℝ) 1) 1 θ) =
      (Ioo (0 : ℝ) 1).indicator fun θ ↦ bernoulliLikelihood θ x := by
    ext θ; by_cases h : θ ∈ Ioo (0 : ℝ) 1 <;> simp [h]
  rw [hmul, integral_indicator measurableSet_Ioo]
  cases x
  · have hc : EqOn (fun θ ↦ bernoulliLikelihood θ false)
        (fun θ ↦ 1 + (-1) * θ + 0 * θ ^ 2 + 0 * θ ^ 3 + 0 * θ ^ 4) (Ioo (0 : ℝ) 1) :=
      fun θ hθ ↦ by
        dsimp only; rw [bernoulliLikelihood_false_of_mem_Icc (Ioo_subset_Icc_self hθ)]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hc, integral_Ioo_poly4]; norm_num
  · have hc : EqOn (fun θ ↦ bernoulliLikelihood θ true)
        (fun θ ↦ 0 + 1 * θ + 0 * θ ^ 2 + 0 * θ ^ 3 + 0 * θ ^ 4) (Ioo (0 : ℝ) 1) :=
      fun θ hθ ↦ by
        dsimp only; rw [bernoulliLikelihood_true_of_mem_Icc (Ioo_subset_Icc_self hθ)]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hc, integral_Ioo_poly4]; norm_num

/-- The marginal data measure of the Bernoulli–Uniform model assigns mass `1 / 2` to both
`false` and `true`. -/
theorem marginalModelMeasure_bernoulliUniform :
    (marginalModelMeasure (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        (densityKernel Measure.count bernoulliLikelihood)) {false} = 1 / 2 ∧
      (marginalModelMeasure (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        (densityKernel Measure.count bernoulliLikelihood)) {true} = 1 / 2 := by
  rw [marginalModelMeasure_densityPrior_densityKernel_eq measurable_bernoulliLikelihood
    bernoulliLikelihood_nonneg (fun _ ↦ Integrable.of_finite) integral_bernoulliLikelihood_count
    (measurable_one.indicator measurableSet_Ioo) indicator_Ioo_nonneg integrable_indicator_Ioo_one]
  simp_rw [marginalDensity_bernoulliUniform]
  constructor <;>
  · rw [withDensity_apply _ (measurableSet_singleton _), lintegral_const,
      Measure.restrict_apply .univ, univ_inter, Measure.count_singleton, mul_one,
      one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ← one_div]

/-- Posterior densities `π(θ | false) = 2 * (1 - θ)` and `π(θ | true) = 2 * θ` for
`θ ∈ Ioo (0 : ℝ) 1` in the Bernoulli–Uniform model. -/
theorem posteriorDensity_bernoulliUniform {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    posteriorDensity volume bernoulliLikelihood (Set.indicator (Ioo (0 : ℝ) 1) 1) false θ =
      2 * (1 - θ) ∧
    posteriorDensity volume bernoulliLikelihood (Set.indicator (Ioo (0 : ℝ) 1) 1) true θ =
      2 * θ := by
  simp only [posteriorDensity_def, marginalDensity_bernoulliUniform,
    Set.indicator_of_mem hθ, Pi.one_apply, mul_one,
    bernoulliLikelihood_false_of_mem_Icc (Ioo_subset_Icc_self hθ),
    bernoulliLikelihood_true_of_mem_Icc (Ioo_subset_Icc_self hθ)]
  constructor <;> ring

private lemma eq_of_ae_eq_marginal_bernoulliUniform {f g : Bool → ℝ}
    (h : f =ᵐ[marginalModelMeasure (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
      (densityKernel Measure.count bernoulliLikelihood)] g) (x : Bool) : f x = g x := by
  by_contra hne
  have hs := measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp h)
  rcases marginalModelMeasure_bernoulliUniform with ⟨h0, h1⟩
  cases x
  · rw [h0] at hs; simp at hs
  · rw [h1] at hs; simp at hs

/-- Unbiasedness operator formula `(1 - θ) * δ false + θ * δ true` for the Bernoulli–Uniform
model. -/
theorem coeFn_unbiasedOp_bernoulliUniform_ae_eq
    (δ : Lp ℝ 2 (marginalModelMeasure (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
      (densityKernel Measure.count bernoulliLikelihood))) :
    (@unbiasedOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood) isMarkovKernel_bernoulliLikelihood
        δ : ℝ → ℝ) =ᵐ[densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)]
      fun θ ↦ (1 - θ) * δ false + θ * δ true := by
  have hae := coeFn_unbiasedOp_density_ae_eq_integral measurable_bernoulliLikelihood
    bernoulliLikelihood_nonneg (fun _ ↦ Integrable.of_finite) integral_bernoulliLikelihood_count
    indicator_Ioo_nonneg integrable_indicator_Ioo_one integral_indicator_Ioo_one δ
  have hmem : ∀ᵐ θ ∂densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1), θ ∈ Ioo (0 : ℝ) 1 := by
    rw [densityPrior_indicator_Ioo_eq]; exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hae, hmem] with θ hθ hIoo
  rw [hθ, integral_count_bool, bernoulliLikelihood_false_of_mem_Icc (Ioo_subset_Icc_self hIoo),
    bernoulliLikelihood_true_of_mem_Icc (Ioo_subset_Icc_self hIoo)]
  ring

/-- Bayes operator integral formulas for the Bernoulli–Uniform model on `false` and `true`. -/
theorem coeFn_bayesOp_bernoulliUniform
    (γ : Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))) :
    (@bayesOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood) isMarkovKernel_bernoulliLikelihood
        γ : Bool → ℝ) false = 2 * ∫ θ in (0 : ℝ)..1, (1 - θ) * γ θ ∧
      (@bayesOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood) isMarkovKernel_bernoulliLikelihood
        γ : Bool → ℝ) true = 2 * ∫ θ in (0 : ℝ)..1, θ * γ θ := by
  have hae := coeFn_bayesOp_density_ae_eq_integral measurable_bernoulliLikelihood
    bernoulliLikelihood_nonneg (fun _ ↦ Integrable.of_finite) integral_bernoulliLikelihood_count
    (measurable_one.indicator measurableSet_Ioo) indicator_Ioo_nonneg integrable_indicator_Ioo_one
    integral_indicator_Ioo_one γ
  have hval (x : Bool) :
      (@bayesOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
          isProbabilityMeasure_bernoulliUniformPrior
          (densityKernel Measure.count bernoulliLikelihood) isMarkovKernel_bernoulliLikelihood
          γ : Bool → ℝ) x =
        ∫ θ in (0 : ℝ)..1, (if x then 2 * θ else 2 * (1 - θ)) * γ θ := by
    rw [eq_of_ae_eq_marginal_bernoulliUniform hae x, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only; rw [posteriorDensity_def, marginalDensity_bernoulliUniform]
    by_cases hθ : θ ∈ Ioo (0 : ℝ) 1
    · cases x
      · simp only [indicator_of_mem hθ, Pi.one_apply, Bool.false_eq_true, ↓reduceIte]
        rw [bernoulliLikelihood_false_of_mem_Icc (Ioo_subset_Icc_self hθ)]; ring
      · simp only [indicator_of_mem hθ, Pi.one_apply, ↓reduceIte]
        rw [bernoulliLikelihood_true_of_mem_Icc (Ioo_subset_Icc_self hθ)]; ring
    · simp [indicator_of_notMem hθ]
  refine ⟨?_, ?_⟩
  · rw [hval false, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      simp only [Bool.false_eq_true, ↓reduceIte]; ring
  · rw [hval true, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by simp only [↓reduceIte]; ring

/-- The unbiasedness operator of the Bernoulli–Uniform model is injective. -/
theorem ker_unbiasedOp_bernoulliUniform_eq_bot :
    (@unbiasedOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
      isProbabilityMeasure_bernoulliUniformPrior
      (densityKernel Measure.count bernoulliLikelihood) isMarkovKernel_bernoulliLikelihood).ker =
      ⊥ := by
  have hprob := isProbabilityMeasure_bernoulliUniformPrior
  have hmark := isMarkovKernel_bernoulliLikelihood
  rw [Submodule.eq_bot_iff]; intro δ hδ
  change unbiasedOp _ _ δ = 0 at hδ
  have hsq : ∫ θ, ((unbiasedOp (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
      (densityKernel Measure.count bernoulliLikelihood) δ : ℝ → ℝ) θ) ^ 2
      ∂densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1) = 0 := by
    rw [hδ]
    have hzero : (fun θ ↦ ((0 : Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))) :
        ℝ → ℝ) θ ^ 2) =ᵐ[densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)] fun _ ↦ 0 :=
      (Lp.coeFn_zero ℝ 2 _).mono fun θ hθ ↦ by dsimp only; rw [hθ, Pi.zero_apply]; norm_num
    rw [integral_congr_ae hzero, integral_zero]
  rw [integral_Ioo_ae_poly4 (δ false ^ 2) (2 * δ false * (δ true - δ false))
      ((δ true - δ false) ^ 2) 0 0 ((coeFn_unbiasedOp_bernoulliUniform_ae_eq δ).mono
    fun θ hθ ↦ by dsimp only; rw [hθ]; ring)] at hsq
  have : (δ false + (δ true - δ false) / 2) ^ 2 + (δ true - δ false) ^ 2 / 12 = 0 := by
    linarith [hsq]
  have hdiff : δ true - δ false = 0 := by nlinarith [sq_nonneg (δ false + (δ true - δ false) / 2)]
  have h0 : δ false = 0 := by nlinarith [sq_nonneg (δ true - δ false)]
  have h1 : δ true = 0 := by linarith
  rw [Lp.ext_iff]
  exact (Lp.coeFn_zero ℝ 2 (marginalModelMeasure _ _)).mono fun b hb ↦ by
    rw [hb, Pi.zero_apply]; cases b <;> assumption

private lemma memLp_bernoulliUniformPrior_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)) := by
  rw [densityPrior_indicator_Ioo_eq, memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  exact ((hf.pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self

private lemma memLp_bernoulliUniformMarginal (f : Bool → ℝ) :
    MemLp f 2 (marginalModelMeasure (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
      (densityKernel Measure.count bernoulliLikelihood)) := by
  have hprob := isProbabilityMeasure_bernoulliUniformPrior
  have hmark := isMarkovKernel_bernoulliLikelihood
  exact (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
    Integrable.of_finite

/-- Range characterization of `unbiasedOp` in the Bernoulli–Uniform model: `γ` lies in the range
iff `γ` equals `fun θ ↦ a + b * θ` almost everywhere under the uniform `(0, 1)` prior for some
`a b : ℝ`. -/
theorem mem_range_unbiasedOp_bernoulliUniform_iff
    (γ : Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))) :
    γ ∈ (@unbiasedOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood)
        isMarkovKernel_bernoulliLikelihood).range ↔
      ∃ a b : ℝ, (γ : ℝ → ℝ) =ᵐ[densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)]
        fun θ ↦ a + b * θ := by
  have hprob := isProbabilityMeasure_bernoulliUniformPrior
  have hmark := isMarkovKernel_bernoulliLikelihood
  constructor
  · rintro ⟨δ, hδ⟩
    refine ⟨δ false, δ true - δ false, ?_⟩
    have hγ : (γ : ℝ → ℝ) =ᵐ[densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)]
        (unbiasedOp _ _ δ : ℝ → ℝ) := by rw [← hδ]; rfl
    filter_upwards [hγ, coeFn_unbiasedOp_bernoulliUniform_ae_eq δ] with θ h1 h2; rw [h1, h2]; ring
  · rintro ⟨a, b, hγ⟩
    let fδ : Bool → ℝ := fun x ↦ if x then a + b else a
    have hfδ := memLp_bernoulliUniformMarginal fδ
    refine ⟨hfδ.toLp fδ, ?_⟩; change unbiasedOp _ _ (hfδ.toLp fδ) = γ; rw [Lp.ext_iff]
    have hpt (x : Bool) : (hfδ.toLp fδ : Bool → ℝ) x = fδ x :=
      eq_of_ae_eq_marginal_bernoulliUniform hfδ.coeFn_toLp x
    filter_upwards [coeFn_unbiasedOp_bernoulliUniform_ae_eq (hfδ.toLp fδ), hγ] with θ hu hθ
    rw [hu, hpt false, hpt true, hθ]; simp only [fδ, Bool.false_eq_true, ↓reduceIte]; ring

private noncomputable def bernoulliUniformMarginalEquiv :
    Lp ℝ 2 (marginalModelMeasure (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
      (densityKernel Measure.count bernoulliLikelihood)) ≃ₗ[ℝ] (Bool → ℝ) where
  toFun δ := δ
  map_add' δ₁ δ₂ := funext fun b ↦ eq_of_ae_eq_marginal_bernoulliUniform (Lp.coeFn_add δ₁ δ₂) b
  map_smul' c δ := funext fun b ↦ by
    simpa only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] using
      eq_of_ae_eq_marginal_bernoulliUniform (Lp.coeFn_smul c δ) b
  invFun f := (memLp_bernoulliUniformMarginal f).toLp f
  left_inv δ := Lp.ext_iff.mpr (memLp_bernoulliUniformMarginal (δ : Bool → ℝ)).coeFn_toLp
  right_inv f := funext fun b ↦
    eq_of_ae_eq_marginal_bernoulliUniform (memLp_bernoulliUniformMarginal f).coeFn_toLp b

/-- The range of `unbiasedOp` in the Bernoulli–Uniform model has dimension `2`. -/
theorem finrank_range_unbiasedOp_bernoulliUniform :
    Module.finrank ℝ (@unbiasedOp _ _ _ _
        (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood)
        isMarkovKernel_bernoulliLikelihood).range = 2 := by
  have hinj := LinearMap.ker_eq_bot.mp ker_unbiasedOp_bernoulliUniform_eq_bot
  rw [LinearMap.finrank_range_of_inj hinj, bernoulliUniformMarginalEquiv.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_bool]

/-- The range of `unbiasedOp` in the Bernoulli–Uniform model is closed in `Lp ℝ 2 π`. -/
theorem isClosed_range_unbiasedOp_bernoulliUniform :
    IsClosed ((@unbiasedOp _ _ _ _
        (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood)
        isMarkovKernel_bernoulliLikelihood).range :
      Set (Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)))) := by
  have _ := isProbabilityMeasure_bernoulliUniformPrior
  have _ := isMarkovKernel_bernoulliLikelihood
  have _ : FiniteDimensional ℝ (Lp ℝ 2 (marginalModelMeasure _ _)) :=
    bernoulliUniformMarginalEquiv.symm.finiteDimensional
  exact isClosed_range_unbiasedOp_of_finiteDimensional_data _ _

/-- The Bayes operator of the Bernoulli–Uniform model is surjective onto `Lp ℝ 2 m`. -/
theorem range_bayesOp_bernoulliUniform_eq_top :
    (@bayesOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood)
        isMarkovKernel_bernoulliLikelihood).range = ⊤ := by
  have hprob := isProbabilityMeasure_bernoulliUniformPrior
  have hmark := isMarkovKernel_bernoulliLikelihood
  have _ : FiniteDimensional ℝ (Lp ℝ 2 (marginalModelMeasure _ _)) :=
    bernoulliUniformMarginalEquiv.symm.finiteDimensional
  have hclosed := isClosed_range_bayesOp_of_finiteDimensional
    (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
    (densityKernel Measure.count bernoulliLikelihood)
  rw [← hclosed.submodule_topologicalClosure_eq, topologicalClosure_range_bayesOp_eq_top_iff]
  exact ker_unbiasedOp_bernoulliUniform_eq_bot

private lemma intervalIntegrable_bernoulliUniform
    (γ : Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))) :
    IntervalIntegrable (γ : ℝ → ℝ) volume 0 1 ∧
      IntervalIntegrable (fun θ ↦ θ * (γ : ℝ → ℝ) θ) volume 0 1 := by
  have hprob := isProbabilityMeasure_bernoulliUniformPrior
  have hIoo : volume.restrict (Ioo (0 : ℝ) 1) = volume.restrict (Ioc (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have h1 : Integrable (γ : ℝ → ℝ) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [← hIoo, ← densityPrior_indicator_Ioo_eq]; exact (Lp.memLp γ).integrable one_le_two
  have h2 : Integrable (fun θ ↦ θ * (γ : ℝ → ℝ) θ) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    rw [← hIoo, ← densityPrior_indicator_Ioo_eq]
    exact (memLp_bernoulliUniformPrior_of_continuous continuous_id).integrable_mul (Lp.memLp γ)
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h1,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h2⟩

private lemma intervalIntegral_one_sub_mul_bernoulliUniform
    (γ : Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))) :
    ∫ θ in (0 : ℝ)..1, (1 - θ) * (γ : ℝ → ℝ) θ =
      (∫ θ in (0 : ℝ)..1, (γ : ℝ → ℝ) θ) - ∫ θ in (0 : ℝ)..1, θ * (γ : ℝ → ℝ) θ := by
  rcases intervalIntegrable_bernoulliUniform γ with ⟨hi0, hi1⟩
  rw [show (fun θ ↦ (1 - θ) * (γ : ℝ → ℝ) θ) = fun θ ↦ (γ : ℝ → ℝ) θ - θ * (γ : ℝ → ℝ) θ by
      ext θ; ring,
    intervalIntegral.integral_sub hi0 hi1]

/-- Null-space characterization of `bayesOp` in the Bernoulli–Uniform model: `γ` lies in the
kernel iff its zeroth and first moments on `[0, 1]` vanish. -/
theorem mem_ker_bayesOp_bernoulliUniform_iff
    (γ : Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))) :
    γ ∈ (@bayesOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood)
        isMarkovKernel_bernoulliLikelihood).ker ↔
      (∫ θ in (0 : ℝ)..1, (γ : ℝ → ℝ) θ = 0) ∧
        (∫ θ in (0 : ℝ)..1, θ * (γ : ℝ → ℝ) θ = 0) := by
  have hprob := isProbabilityMeasure_bernoulliUniformPrior
  have _ := isMarkovKernel_bernoulliLikelihood
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Lp.ext_iff]
  rcases coeFn_bayesOp_bernoulliUniform γ with ⟨h0, h1⟩
  rw [intervalIntegral_one_sub_mul_bernoulliUniform] at h0
  constructor
  · intro hker
    have hae : (bayesOp _ _ γ : Bool → ℝ) =ᵐ[marginalModelMeasure _ _] fun _ ↦ (0 : ℝ) :=
      hker.trans (Lp.coeFn_zero ℝ 2 _)
    have hf := eq_of_ae_eq_marginal_bernoulliUniform hae false
    have ht := eq_of_ae_eq_marginal_bernoulliUniform hae true
    rw [h0] at hf; rw [h1] at ht; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hc0, hc1⟩
    rw [hc0, hc1, sub_zero, mul_zero] at h0; rw [hc1, mul_zero] at h1
    filter_upwards [Lp.coeFn_zero ℝ 2 (marginalModelMeasure _ _)] with b hb
    rw [hb, Pi.zero_apply]; cases b <;> assumption

/-- Explicit orthogonal projection onto `range(unbiasedOp)` in the Bernoulli–Uniform model:
for every `γ : Lp ℝ 2 π`, there exists a unique `γ_e ∈ range(unbiasedOp)` with
`γ - γ_e ∈ ker(bayesOp)`, given both by `(4 * c₀ - 6 * c₁) + (-6 * c₀ + 12 * c₁) * θ` and
by `(2 * δ_π false - δ_π true) + 3 * (δ_π true - δ_π false) * θ`. -/
theorem bernoulliUniformProj_spec
    (γ : Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))) :
    let π := densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)
    let P := densityKernel Measure.count bernoulliLikelihood
    let c₀ := ∫ θ in (0 : ℝ)..1, (γ : ℝ → ℝ) θ
    let c₁ := ∫ θ in (0 : ℝ)..1, θ * (γ : ℝ → ℝ) θ
    let δ_π := @bayesOp _ _ _ _ π isProbabilityMeasure_bernoulliUniformPrior P
      isMarkovKernel_bernoulliLikelihood γ
    (∃! γ_e : Lp ℝ 2 π,
      γ_e ∈ (@unbiasedOp _ _ _ _ π isProbabilityMeasure_bernoulliUniformPrior P
        isMarkovKernel_bernoulliLikelihood).range ∧
      γ - γ_e ∈ (@bayesOp _ _ _ _ π isProbabilityMeasure_bernoulliUniformPrior P
        isMarkovKernel_bernoulliLikelihood).ker) ∧
      ∀ γ_e : Lp ℝ 2 π,
        γ_e ∈ (@unbiasedOp _ _ _ _ π isProbabilityMeasure_bernoulliUniformPrior P
          isMarkovKernel_bernoulliLikelihood).range →
        γ - γ_e ∈ (@bayesOp _ _ _ _ π isProbabilityMeasure_bernoulliUniformPrior P
          isMarkovKernel_bernoulliLikelihood).ker →
        (γ_e : ℝ → ℝ) =ᵐ[π] (fun θ ↦ (4 * c₀ - 6 * c₁) + (-6 * c₀ + 12 * c₁) * θ) ∧
        (γ_e : ℝ → ℝ) =ᵐ[π]
          fun θ ↦ (2 * (δ_π : Bool → ℝ) false - (δ_π : Bool → ℝ) true) +
            3 * ((δ_π : Bool → ℝ) true - (δ_π : Bool → ℝ) false) * θ := by
  have hprob := isProbabilityMeasure_bernoulliUniformPrior
  have hmark := isMarkovKernel_bernoulliLikelihood
  intro π P c₀ c₁ δ_π
  let a₀ : ℝ := 4 * c₀ - 6 * c₁
  let a₁ : ℝ := -6 * c₀ + 12 * c₁
  let f_e : ℝ → ℝ := fun θ ↦ a₀ + a₁ * θ
  have hf_e : MemLp f_e 2 π := memLp_bernoulliUniformPrior_of_continuous (by fun_prop)
  let γ_e : Lp ℝ 2 π := hf_e.toLp f_e
  have hγe_ae : (γ_e : ℝ → ℝ) =ᵐ[π] f_e := hf_e.coeFn_toLp
  have hγe_range : γ_e ∈ (unbiasedOp π P).range :=
    (mem_range_unbiasedOp_bernoulliUniform_iff γ_e).mpr ⟨a₀, a₁, hγe_ae⟩
  rcases intervalIntegrable_bernoulliUniform γ with ⟨hi0, hi1⟩
  have hdiff_ae : ((γ - γ_e : Lp ℝ 2 π) : ℝ → ℝ) =ᵐ[π] fun θ ↦ (γ : ℝ → ℝ) θ - f_e θ :=
    (Lp.coeFn_sub γ γ_e).trans <| hγe_ae.mono fun θ hge ↦ by simp [Pi.sub_apply, hge]
  have hθdiff_ae : (fun θ ↦ θ * ((γ - γ_e : Lp ℝ 2 π) : ℝ → ℝ) θ) =ᵐ[π]
      fun θ ↦ θ * (γ : ℝ → ℝ) θ - θ * f_e θ :=
    hdiff_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ]; ring
  have hIoo_ae {u v : ℝ → ℝ} (h : u =ᵐ[π] v) : ∫ θ in (0 : ℝ)..1, u θ = ∫ θ in (0 : ℝ)..1, v θ := by
    dsimp only [π] at h; rw [densityPrior_indicator_Ioo_eq] at h
    simp_rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae h
  have hγe_ker : γ - γ_e ∈ (bayesOp π P).ker := by
    rw [mem_ker_bayesOp_bernoulliUniform_iff]
    refine ⟨?_, ?_⟩
    · rw [hIoo_ae hdiff_ae, intervalIntegral.integral_sub hi0
          ((by fun_prop : Continuous f_e).intervalIntegrable 0 1),
        intervalIntegral_Ioo_ae_poly4 (u := f_e) a₀ a₁ 0 0 0
          (ae_of_all _ fun θ ↦ by dsimp [f_e]; ring)]
      dsimp only [a₀, a₁, c₀, c₁]; ring
    · rw [hIoo_ae hθdiff_ae, intervalIntegral.integral_sub hi1
          ((by fun_prop : Continuous fun θ ↦ θ * f_e θ).intervalIntegrable 0 1),
        intervalIntegral_Ioo_ae_poly4 (u := fun θ ↦ θ * f_e θ) 0 a₀ a₁ 0 0
          (ae_of_all _ fun θ ↦ by dsimp [f_e]; ring)]
      dsimp only [a₀, a₁, c₀, c₁]; ring
  have huniq : ∀ γ' : Lp ℝ 2 π,
      γ' ∈ (unbiasedOp π P).range → γ - γ' ∈ (bayesOp π P).ker → γ' = γ_e := by
    intro γ' hγ'_range hγ'_ker
    have hdiff_ker : γ' - γ_e ∈ (bayesOp π P).ker := by
      rw [show γ' - γ_e = (γ - γ_e) - (γ - γ') by abel]
      exact (bayesOp π P).ker.sub_mem hγe_ker hγ'_ker
    exact sub_eq_zero.mp <| Submodule.disjoint_def.mp (unbiasedOp π P).range.orthogonal_disjoint _
      ((unbiasedOp π P).range.sub_mem hγ'_range hγe_range)
      (orthogonal_range_unbiasedOp π P ▸ hdiff_ker)
  have hγe_ae2 : (γ_e : ℝ → ℝ) =ᵐ[π]
      fun θ ↦ (2 * (δ_π : Bool → ℝ) false - (δ_π : Bool → ℝ) true) +
        3 * ((δ_π : Bool → ℝ) true - (δ_π : Bool → ℝ) false) * θ := by
    rcases coeFn_bayesOp_bernoulliUniform γ with ⟨hδ0, hδ1⟩
    rw [intervalIntegral_one_sub_mul_bernoulliUniform] at hδ0
    refine hγe_ae.mono fun θ hθ ↦ ?_
    dsimp only at hθ ⊢; dsimp only [δ_π]; rw [hθ, hδ0, hδ1]; dsimp only [f_e, a₀, a₁, c₀, c₁]; ring
  refine ⟨⟨γ_e, ⟨hγe_range, hγe_ker⟩, fun γ' ⟨hr, hk⟩ ↦ huniq γ' hr hk⟩, ?_⟩
  intro γ' hr hk; rw [huniq γ' hr hk]; exact ⟨hγe_ae, hγe_ae2⟩

/-- Concrete Bernoulli–Uniform positive witness: for `γ(θ) = 1 - θ^2`, the orthogonal
decomposition `γ = γ_e + α` with `γ_e(θ) = 7/6 - θ ∈ range(unbiasedOp)` and
`α(θ) = -1/6 + θ - θ^2 ∈ ker(bayesOp)` satisfies `δ_π(false) = 5/6`, `δ_π(true) = 1/2`,
`‖α‖^2 = 1/180`, and `bayesRiskL2 π P δ_π γ_e = 1/18 < 11/180 = bayesRiskL2 π P δ_π γ`. -/
private theorem exists_bernoulliUniform_density_witness :
    ∃ (_ : IsProbabilityMeasure (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)))
      (_ : IsMarkovKernel (densityKernel Measure.count bernoulliLikelihood))
      (γ γ_e α : Lp ℝ 2 (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))),
      let π := densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)
      let P := densityKernel Measure.count bernoulliLikelihood
      let δ_π := bayesOp π P γ
      γ =ᵐ[π] (fun θ ↦ 1 - θ ^ 2) ∧
      γ_e =ᵐ[π] (fun θ ↦ 7 / 6 - θ) ∧
      α =ᵐ[π] (fun θ ↦ -1 / 6 + θ - θ ^ 2) ∧
      γ = γ_e + α ∧
      γ_e ∈ (unbiasedOp π P).range ∧
      γ_e ∈ (bayesOp π P).kerᗮ ∧
      α ∈ (bayesOp π P).ker ∧
      α ≠ 0 ∧
      (δ_π : Bool → ℝ) false = 5 / 6 ∧
      (δ_π : Bool → ℝ) true = 1 / 2 ∧
      ‖α‖ ^ 2 = 1 / 180 ∧
      bayesRiskL2 π P δ_π γ_e = 1 / 18 ∧
      bayesRiskL2 π P δ_π γ = 11 / 180 ∧
      bayesRiskL2 π P δ_π γ_e < bayesRiskL2 π P δ_π γ := by
  have hπ_prob := isProbabilityMeasure_bernoulliUniformPrior
  have hP_mark := isMarkovKernel_bernoulliLikelihood
  let π := densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1)
  let P := densityKernel Measure.count bernoulliLikelihood
  let fγ : ℝ → ℝ := fun θ ↦ 1 - θ ^ 2
  let fγe : ℝ → ℝ := fun θ ↦ 7 / 6 - θ
  let fα : ℝ → ℝ := fun θ ↦ -1 / 6 + θ - θ ^ 2
  let fδe : Bool → ℝ := fun b ↦ if b then 1 / 6 else 7 / 6
  have hfγ_lp : MemLp fγ 2 π := memLp_bernoulliUniformPrior_of_continuous (by fun_prop)
  have hfγe_lp : MemLp fγe 2 π := memLp_bernoulliUniformPrior_of_continuous (by fun_prop)
  have hfα_lp : MemLp fα 2 π := memLp_bernoulliUniformPrior_of_continuous (by fun_prop)
  have hfδe_lp : MemLp fδe 2 (marginalModelMeasure π P) := memLp_bernoulliUniformMarginal fδe
  let γ : Lp ℝ 2 π := hfγ_lp.toLp fγ
  let γ_e : Lp ℝ 2 π := hfγe_lp.toLp fγe
  let α : Lp ℝ 2 π := hfα_lp.toLp fα
  let δ_e : Lp ℝ 2 (marginalModelMeasure π P) := hfδe_lp.toLp fδe
  let δ_π := bayesOp π P γ
  have hγ_ae : (γ : ℝ → ℝ) =ᵐ[π] fγ := hfγ_lp.coeFn_toLp
  have hγe_ae : (γ_e : ℝ → ℝ) =ᵐ[π] fγe := hfγe_lp.coeFn_toLp
  have hα_ae : (α : ℝ → ℝ) =ᵐ[π] fα := hfα_lp.coeFn_toLp
  have hdecomp : γ = γ_e + α := by
    rw [Lp.ext_iff]
    filter_upwards [hγ_ae, Lp.coeFn_add γ_e α, hγe_ae, hα_ae] with θ h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]; simp only [fγ, fγe, fα]; ring
  have hγe_range : γ_e ∈ (unbiasedOp π P).range := by
    refine ⟨δ_e, ?_⟩; change unbiasedOp π P δ_e = γ_e; rw [Lp.ext_iff]
    filter_upwards [coeFn_unbiasedOp_bernoulliUniform_ae_eq δ_e, hγe_ae] with θ h1 h2
    rw [h1, eq_of_ae_eq_marginal_bernoulliUniform hfδe_lp.coeFn_toLp false,
      eq_of_ae_eq_marginal_bernoulliUniform hfδe_lp.coeFn_toLp true, h2]
    simp only [fδe, fγe, Bool.false_eq_true, ↓reduceIte]; ring
  have hγe_orth : γ_e ∈ (bayesOp π P).kerᗮ := by
    rw [← topologicalClosure_range_unbiasedOp_eq_orthogonal_ker]
    exact Submodule.le_topologicalClosure _ hγe_range
  have hα_ker : α ∈ (bayesOp π P).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Lp.ext_iff]
    rcases coeFn_bayesOp_bernoulliUniform α with ⟨h0, h1⟩
    rw [intervalIntegral_Ioo_ae_poly4 (-1 / 6) (7 / 6) (-2) 1 0
      (hα_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ]; simp only [fα]; ring)] at h0
    rw [intervalIntegral_Ioo_ae_poly4 0 (-1 / 6) 1 (-1) 0
      (hα_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ]; simp only [fα]; ring)] at h1
    norm_num at h0 h1
    change (bayesOp π P α : Bool → ℝ) false = 0 at h0
    change (bayesOp π P α : Bool → ℝ) true = 0 at h1
    exact ae_of_all _ fun b ↦ by cases b <;> simp [h0, h1]
  have hα_norm : ‖α‖ ^ 2 = 1 / 180 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_Ioo_ae_poly4 (1 / 36) (-1 / 3)
      (4 / 3) (-2) 1 (hα_ae.mono fun θ hθ ↦ by
        dsimp only; rw [hθ, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
          RCLike.re_to_real]; simp only [fα]; ring)]
    norm_num
  have hα_ne : α ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hα_norm; norm_num at hα_norm
  have hδπ0 : (δ_π : Bool → ℝ) false = 5 / 6 := by
    rcases coeFn_bayesOp_bernoulliUniform γ with ⟨h0, -⟩
    change (bayesOp π P γ : Bool → ℝ) false = 5 / 6
    rw [h0, intervalIntegral_Ioo_ae_poly4 1 (-1) (-1) 1 0
      (hγ_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ]; simp only [fγ]; ring)]
    norm_num
  have hδπ1 : (δ_π : Bool → ℝ) true = 1 / 2 := by
    rcases coeFn_bayesOp_bernoulliUniform γ with ⟨-, h1⟩
    change (bayesOp π P γ : Bool → ℝ) true = 1 / 2
    rw [h1, intervalIntegral_Ioo_ae_poly4 0 1 0 (-1) 0
      (hγ_ae.mono fun θ hθ ↦ by dsimp only; rw [hθ]; simp only [fγ]; ring)]
    norm_num
  have hrisk_e : bayesRiskL2 π P δ_π γ_e = 1 / 18 := by
    have hδπ_eq : δ_π = bayesOp π P γ_e := bayesOp_eq_of_decomp hdecomp hα_ker
    rw [hδπ_eq, bayesRiskL2_bayesOp_eq_inner_bias, L2.inner_def]
    have hae : (fun θ ↦ inner ℝ ((γ_e - unbiasedOp π P (bayesOp π P γ_e) : Lp ℝ 2 π) θ)
        ((γ_e : ℝ → ℝ) θ)) =ᵐ[π]
        fun θ ↦ 7 / 18 + (-10 / 9) * θ + (2 / 3) * θ ^ 2 + 0 * θ ^ 3 + 0 * θ ^ 4 := by
      filter_upwards [Lp.coeFn_sub γ_e (unbiasedOp π P (bayesOp π P γ_e)), hγe_ae,
        coeFn_unbiasedOp_bernoulliUniform_ae_eq (bayesOp π P γ_e)] with θ hsub hge hu
      rw [hsub, Pi.sub_apply, hge, hu, show (bayesOp π P γ_e : Bool → ℝ) false = 5 / 6 from
          hδπ_eq ▸ hδπ0, show (bayesOp π P γ_e : Bool → ℝ) true = 1 / 2 from hδπ_eq ▸ hδπ1,
        real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
      simp only [fγe]; ring
    rw [integral_Ioo_ae_poly4 _ _ _ _ _ hae]; norm_num
  have hrisk_full : bayesRiskL2 π P δ_π γ = 11 / 180 := by
    change bayesRiskL2 π P (bayesOp π P γ) γ = 11 / 180
    rw [bayesRiskL2_bayesOp_add_norm_sq_of_decomp hdecomp hγe_orth hα_ker]
    change bayesRiskL2 π P δ_π γ_e + ‖α‖ ^ 2 = 11 / 180
    rw [hrisk_e, hα_norm]; norm_num
  exact ⟨hπ_prob, hP_mark, γ, γ_e, α, hγ_ae, hγe_ae, hα_ae, hdecomp, hγe_range, hγe_orth,
    hα_ker, hα_ne, hδπ0, hδπ1, hα_norm, hrisk_e, hrisk_full, by linarith⟩

/-- The range of `unbiasedOp` in the Bernoulli–Uniform model is a proper subspace of
`Lp ℝ 2 π`. -/
theorem range_unbiasedOp_bernoulliUniform_ne_top :
    (@unbiasedOp _ _ _ _ (densityPrior volume (Set.indicator (Ioo (0 : ℝ) 1) 1))
        isProbabilityMeasure_bernoulliUniformPrior
        (densityKernel Measure.count bernoulliLikelihood)
        isMarkovKernel_bernoulliLikelihood).range ≠ ⊤ := by
  rcases exists_bernoulliUniform_density_witness with
    ⟨hprob, hmark, _, _, α, _, _, _, _, _, _, hα_ker, hα_ne, -⟩
  intro htop
  have hbot : (@bayesOp _ _ _ _ _ hprob _ hmark).ker = ⊥ := by
    rw [← orthogonal_range_unbiasedOp, htop, Submodule.top_orthogonal_eq_bot]
  exact hα_ne (by rw [hbot] at hα_ker; exact hα_ker)

end BernoulliUniform

end PaperLib.ProbabilityTheory
