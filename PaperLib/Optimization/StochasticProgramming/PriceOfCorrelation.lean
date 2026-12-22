module

public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Stochastic Programming Expectations, Multilinear Extensions, and Price of Correlation

Discrete scalar and vector expectations over probability mass functions, Bochner-integral
compatibility with `PMF.toMeasure`, stochastic and deterministic-proxy optimality predicates,
independent marginal product distributions and product-Bernoulli laws, Boolean multilinear
extensions, and the Price of Correlation comparing independent-marginal surrogates against true
correlated stochastic optima (Agrawal, Ding, Saberi, and Ye, *Operations Research*
60(1):150–162, 2012).

## Main declarations

- `Optimization.pmfExpect`, `Optimization.pmfVecExpect`,
  `Optimization.integrable_toMeasure_of_finite_support`,
  `Optimization.integral_toMeasure_eq_pmfVecExpect`,
  `Optimization.integral_toMeasure_eq_pmfExpect`: discrete `PMF` expectations and Bochner bridges.
- `Optimization.stochasticLoss`, `Optimization.measureStochasticLoss`,
  `Optimization.IsStochasticOpt`, `Optimization.IsMeasureStochasticOpt`,
  `Optimization.IsProxyOpt`: expected losses and stochastic/proxy optimality.
- `Optimization.indepProductPMF`, `Optimization.bernoulliPMF`, `Optimization.bernoulliProdPMF`,
  `Optimization.boolMarginal`, `Optimization.prodMarginalPMF`: independent marginal products.
- `Optimization.priceOfCorrelation`, `Optimization.one_le_priceOfCorrelation`,
  `Optimization.boolMultilinearExtension`,
  `Optimization.boolMultilinearExtension_eq_pmfExpect_bernoulliProdPMF`,
  `Optimization.boolMultilinearExtension_eq_pmfExpect_indepProductPMF`,
  `Optimization.exists_boolean_priceOfCorrelation_gt_one`: Price of Correlation and Boolean gap.

## References

* Chris Cameron, Jason Hartford, Taylor Lundy, Kevin Leyton-Brown, *The Perils of Learning
  Before Optimizing*, arXiv:2106.10349 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Optimization

/-! ### 1. PMF Expectations and Bochner-Integral Bridge -/

section PMFExpectations
variable {X Y E : Type*}

/-- Expectation $\mathbb{E}_{y \sim \mu}[g(y)] = \sum_{y} \mu(y) g(y)$ under `μ : PMF Y`. -/
noncomputable def pmfExpect (μ : PMF Y) (g : Y → ℝ) : ℝ := ∑' y, (μ y).toReal * g y

lemma pmfExpect_def (μ : PMF Y) (g : Y → ℝ) : pmfExpect μ g = ∑' y, (μ y).toReal * g y := by rfl

@[simp, grind =]
lemma pmfExpect_apply (μ : PMF Y) (g : Y → ℝ) : pmfExpect μ g = ∑' y, (μ y).toReal * g y := by rfl

/-- On a finite type `Y`, `Optimization.pmfExpect μ g` equals `∑ y : Y, (μ y).toReal * g y`. -/
lemma pmfExpect_eq_sum [Fintype Y] (μ : PMF Y) (g : Y → ℝ) :
    pmfExpect μ g = ∑ y : Y, (μ y).toReal * g y := tsum_fintype _

private lemma support_zero_of_notMem {μ : PMF Y} (hμ : μ.support.Finite) {y : Y}
    (hy : y ∉ hμ.toFinset) : (μ y).toReal = 0 := by
  have hyS : y ∉ μ.support := fun h ↦ hy (hμ.mem_toFinset.2 h)
  rw [PMF.mem_support_iff, not_not] at hyS; simp [hyS]

/-- When `μ : PMF Y` has finite support, `y ↦ (μ y).toReal * g y` is summable for any `g`. -/
lemma summable_pmfExpect_of_finite_support {μ : PMF Y} (hμ : μ.support.Finite) (g : Y → ℝ) :
    Summable (fun y ↦ (μ y).toReal * g y) :=
  summable_of_ne_finset_zero (s := hμ.toFinset) fun _ hy ↦ by
    rw [support_zero_of_notMem hμ hy, zero_mul]

/-- Finite-support sum formula for `Optimization.pmfExpect μ g` over `hμ.toFinset`. -/
lemma pmfExpect_eq_sum_of_finite_support {μ : PMF Y} (hμ : μ.support.Finite) (g : Y → ℝ) :
    pmfExpect μ g = ∑ y ∈ hμ.toFinset, (μ y).toReal * g y :=
  tsum_eq_sum fun _ hy ↦ by rw [support_zero_of_notMem hμ hy, zero_mul]

/-- Additivity of `Optimization.pmfExpect` under summable integrands. -/
lemma pmfExpect_add (μ : PMF Y) {g₁ g₂ : Y → ℝ}
    (h₁ : Summable fun y ↦ (μ y).toReal * g₁ y) (h₂ : Summable fun y ↦ (μ y).toReal * g₂ y) :
    pmfExpect μ (fun y ↦ g₁ y + g₂ y) = pmfExpect μ g₁ + pmfExpect μ g₂ := by
  simp only [pmfExpect_apply, mul_add]; exact h₁.tsum_add h₂

/-- Subtraction linearity of `Optimization.pmfExpect` under summable integrands. -/
lemma pmfExpect_sub (μ : PMF Y) {g₁ g₂ : Y → ℝ}
    (h₁ : Summable fun y ↦ (μ y).toReal * g₁ y) (h₂ : Summable fun y ↦ (μ y).toReal * g₂ y) :
    pmfExpect μ (fun y ↦ g₁ y - g₂ y) = pmfExpect μ g₁ - pmfExpect μ g₂ := by
  simp only [pmfExpect_apply, mul_sub]; exact h₁.tsum_sub h₂

/-- Left scalar multiplication of `Optimization.pmfExpect`. -/
lemma pmfExpect_const_mul (μ : PMF Y) (c : ℝ) (g : Y → ℝ) :
    pmfExpect μ (fun y ↦ c * g y) = c * pmfExpect μ g := by
  simp only [pmfExpect_apply, mul_left_comm, tsum_mul_left]

/-- Right scalar multiplication of `Optimization.pmfExpect`. -/
lemma pmfExpect_mul_const (μ : PMF Y) (g : Y → ℝ) (c : ℝ) :
    pmfExpect μ (fun y ↦ g y * c) = pmfExpect μ g * c := by
  rw [pmfExpect_apply]; simp_rw [← mul_assoc]; exact tsum_mul_right

/-- Expectation of a constant function under `μ : PMF Y` equals that constant. -/
lemma pmfExpect_const (μ : PMF Y) (c : ℝ) : pmfExpect μ (fun _ ↦ c) = c := by
  rw [pmfExpect_apply, tsum_mul_right, ← ENNReal.tsum_toReal_eq μ.apply_ne_top, μ.tsum_coe,
    ENNReal.toReal_one, one_mul]

/-- Finite-sum linearity of `Optimization.pmfExpect` under summable integrands. -/
lemma pmfExpect_finset_sum {ι : Type*} (s : Finset ι) (μ : PMF Y) (g : ι → Y → ℝ)
    (hg : ∀ i ∈ s, Summable fun y ↦ (μ y).toReal * g i y) :
    pmfExpect μ (fun y ↦ ∑ i ∈ s, g i y) = ∑ i ∈ s, pmfExpect μ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact pmfExpect_const μ 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, show (fun y ↦ ∑ i ∈ insert a s, g i y) =
      fun y ↦ g a y + ∑ i ∈ s, g i y from funext fun y ↦ Finset.sum_insert ha,
      pmfExpect_add μ (hg a (Finset.mem_insert_self a s)) (by
        simp_rw [Finset.mul_sum]
        exact summable_sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Monotonicity of `Optimization.pmfExpect` under summable integrands. -/
lemma pmfExpect_mono (μ : PMF Y) {g₁ g₂ : Y → ℝ}
    (h₁ : Summable fun y ↦ (μ y).toReal * g₁ y) (h₂ : Summable fun y ↦ (μ y).toReal * g₂ y)
    (hle : ∀ y, g₁ y ≤ g₂ y) : pmfExpect μ g₁ ≤ pmfExpect μ g₂ :=
  h₁.tsum_le_tsum (fun y ↦ mul_le_mul_of_nonneg_left (hle y) ENNReal.toReal_nonneg) h₂

/-- Expectation under `PMF.pure y₀` evaluates `g y₀`. -/
lemma pmfExpect_pure (y₀ : Y) (g : Y → ℝ) : pmfExpect (PMF.pure y₀) g = g y₀ := by
  classical
  rw [pmfExpect_apply, show (fun y ↦ (PMF.pure y₀ y).toReal * g y) =
    fun y ↦ if y = y₀ then g y₀ else 0 from
      funext fun y ↦ by by_cases hy : y = y₀ <;> simp [hy], tsum_ite_eq]

/-- Pushforward expectation formula `pmfExpect (μ.map φ) g = pmfExpect μ (g ∘ φ)`. -/
lemma pmfExpect_map (μ : PMF X) (φ : X → Y) (g : Y → ℝ)
    (hg : Summable fun x ↦ (μ x).toReal * g (φ x)) :
    pmfExpect (μ.map φ) g = pmfExpect μ (fun x ↦ g (φ x)) := by
  classical
  rw [pmfExpect_apply, pmfExpect_apply]
  have hFiber : ∀ y : Y,
      ((μ.map φ) y).toReal * g y = ∑' x : φ ⁻¹' {y}, (μ x.val).toReal * g (φ x.val) := fun y ↦ by
    rw [PMF.map_apply, ENNReal.tsum_toReal_eq (fun x ↦ by
      split_ifs; exacts [μ.apply_ne_top x, by simp]), ← tsum_mul_right, congr_arg tsum
      (show (fun x ↦ (if y = φ x then μ x else 0).toReal * g y) =
        Set.indicator (φ ⁻¹' {y}) (fun a ↦ (μ a).toReal * g (φ a)) from funext fun x ↦ by
          by_cases hx : φ x = y <;> simp [hx, Ne.symm])]
    exact (tsum_subtype (φ ⁻¹' {y}) (fun a ↦ (μ a).toReal * g (φ a))).symm
  simp_rw [hFiber]; exact (hg.hasSum.tsum_fiberwise φ).tsum_eq

/-- Pushforward expectation formula for finitely supported `μ`. -/
lemma pmfExpect_map_of_finite_support {μ : PMF X} (hμ : μ.support.Finite) (φ : X → Y)
    (g : Y → ℝ) : pmfExpect (μ.map φ) g = pmfExpect μ (fun x ↦ g (φ x)) :=
  pmfExpect_map μ φ g (summable_pmfExpect_of_finite_support hμ (fun x ↦ g (φ x)))

/-- Vector expectation $\mathbb{E}_{y \sim \mu}[g(y)] = \sum_{y} \mu(y) \cdot g(y)$ under `μ`. -/
noncomputable def pmfVecExpect [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (μ : PMF Y) (g : Y → E) : E := ∑' y, (μ y).toReal • g y

lemma pmfVecExpect_def [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (μ : PMF Y) (g : Y → E) : pmfVecExpect μ g = ∑' y, (μ y).toReal • g y := by rfl

@[simp, grind =]
lemma pmfVecExpect_apply [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (μ : PMF Y) (g : Y → E) : pmfVecExpect μ g = ∑' y, (μ y).toReal • g y := by rfl

/-- For real-valued functions, `Optimization.pmfVecExpect` equals `Optimization.pmfExpect`. -/
lemma pmfVecExpect_eq_pmfExpect (μ : PMF Y) (g : Y → ℝ) : pmfVecExpect μ g = pmfExpect μ g := by
  simp only [pmfVecExpect_apply, pmfExpect_apply, smul_eq_mul]

/-- On a finite type `Y`, `Optimization.pmfVecExpect μ g` equals `∑ y : Y, (μ y).toReal • g y`. -/
lemma pmfVecExpect_eq_sum [Fintype Y] [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (μ : PMF Y) (g : Y → E) : pmfVecExpect μ g = ∑ y : Y, (μ y).toReal • g y := tsum_fintype _

/-- Finite-support sum formula for `Optimization.pmfVecExpect μ g` over `hμ.toFinset`. -/
lemma pmfVecExpect_eq_sum_of_finite_support [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    {μ : PMF Y} (hμ : μ.support.Finite) (g : Y → E) :
    pmfVecExpect μ g = ∑ y ∈ hμ.toFinset, (μ y).toReal • g y :=
  tsum_eq_sum fun _ hy ↦ by rw [support_zero_of_notMem hμ hy, zero_smul]

/-- Vector expectation under `PMF.pure y₀` evaluates `g y₀`. -/
lemma pmfVecExpect_pure [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (y₀ : Y) (g : Y → E) : pmfVecExpect (PMF.pure y₀) g = g y₀ := by
  classical
  rw [pmfVecExpect_apply, show (fun y ↦ (PMF.pure y₀ y).toReal • g y) =
    fun y ↦ if y = y₀ then g y₀ else 0 from
      funext fun y ↦ by by_cases hy : y = y₀ <;> simp [hy], tsum_ite_eq]

/-- Coordinate evaluation of `pmfVecExpect` into `ι → ℝ` for finitely supported `μ`. -/
lemma pmfVecExpect_pi_apply_of_finite_support {ι : Type*} {μ : PMF Y} (hμ : μ.support.Finite)
    (g : Y → ι → ℝ) (i : ι) : pmfVecExpect μ g i = pmfExpect μ (fun y ↦ g y i) := by
  rw [pmfVecExpect_eq_sum_of_finite_support hμ, pmfExpect_eq_sum_of_finite_support hμ,
    Finset.sum_apply]; simp [smul_eq_mul]

/-- Coordinate evaluation of `Optimization.pmfVecExpect` into `ι → ℝ` on a finite type `Y`. -/
lemma pmfVecExpect_pi_apply [Finite Y] {ι : Type*} (μ : PMF Y) (g : Y → ι → ℝ) (i : ι) :
    pmfVecExpect μ g i = pmfExpect μ (fun y ↦ g y i) :=
  pmfVecExpect_pi_apply_of_finite_support (Set.toFinite μ.support) g i

/-- Every map into a normed additive group is Bochner-integrable under `μ.toMeasure` when `μ` has
finite support and singletons are measurable. -/
lemma integrable_toMeasure_of_finite_support {α F : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [NormedAddCommGroup F]
    {μ : PMF α} (hμ : μ.support.Finite) (φ : α → F) : Integrable φ μ.toMeasure := by
  have hEq : μ.toMeasure = Measure.sum (fun x : hμ.toFinset ↦ μ x.val • Measure.dirac x.val) := by
    ext s hs; rw [μ.toMeasure_apply hs, Measure.sum_apply _ hs, tsum_eq_sum (s := hμ.toFinset)]
    · rw [tsum_fintype, ← Finset.sum_coe_sort hμ.toFinset]
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [smul_apply, Measure.dirac_apply' x.val hs, smul_eq_mul]
        by_cases hx : x.val ∈ s <;> simp [hx]
    · intro x hx; have hxS : x ∉ μ.support := fun h ↦ hx (hμ.mem_toFinset.2 h)
      rw [PMF.mem_support_iff, not_not] at hxS; simp [hxS]
  rw [hEq]; exact integrable_sum_dirac (fun x ↦ μ.apply_ne_top x.val)
    (summable_of_ne_finset_zero (s := Finset.univ) fun x hx ↦ absurd (Finset.mem_univ x) hx)

/-- For finitely supported `μ : PMF α` and `φ : α → F` into a real Banach space, the Bochner
integral under `μ.toMeasure` agrees with `Optimization.pmfVecExpect μ φ`. -/
lemma integral_toMeasure_eq_pmfVecExpect {α F : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {μ : PMF α} (hμ : μ.support.Finite) (φ : α → F) :
    ∫ a, φ a ∂μ.toMeasure = pmfVecExpect μ φ :=
  PMF.integral_eq_tsum μ φ (integrable_toMeasure_of_finite_support hμ φ)

/-- Bochner integral under `μ.toMeasure` agrees with `pmfExpect` for integrable `φ : α → ℝ`. -/
lemma integral_toMeasure_eq_pmfExpect_of_integrable {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : PMF α) (φ : α → ℝ)
    (hφ : Integrable φ μ.toMeasure) : ∫ a, φ a ∂μ.toMeasure = pmfExpect μ φ := by
  rw [PMF.integral_eq_tsum μ φ hφ, pmfExpect_apply]; simp_rw [smul_eq_mul]

/-- Bochner integral under `μ.toMeasure` agrees with `pmfExpect` when `μ` has finite support. -/
lemma integral_toMeasure_eq_pmfExpect {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : PMF α} (hμ : μ.support.Finite)
    (φ : α → ℝ) : ∫ a, φ a ∂μ.toMeasure = pmfExpect μ φ :=
  integral_toMeasure_eq_pmfExpect_of_integrable μ φ (integrable_toMeasure_of_finite_support hμ φ)

end PMFExpectations

/-! ### 2. Stochastic and Deterministic-Proxy Optimality Predicates -/

section OptimalityPredicates
variable {Y Z : Type*}

/-- Discrete stochastic expected loss $z \mapsto \mathbb{E}_{y \sim \mu}[f(y, z)]$. -/
noncomputable def stochasticLoss (μ : PMF Y) (f : Y → Z → ℝ) (z : Z) : ℝ :=
  pmfExpect μ (fun y ↦ f y z)

lemma stochasticLoss_def (μ : PMF Y) (f : Y → Z → ℝ) (z : Z) :
    stochasticLoss μ f z = pmfExpect μ (fun y ↦ f y z) := by rfl

@[simp, grind =] lemma stochasticLoss_apply (μ : PMF Y) (f : Y → Z → ℝ) (z : Z) :
    stochasticLoss μ f z = pmfExpect μ (fun y ↦ f y z) := by rfl

/-- On a finite outcome type `Y`, `Optimization.stochasticLoss μ f z` sums over `Y`. -/
lemma stochasticLoss_eq_sum [Fintype Y] (μ : PMF Y) (f : Y → Z → ℝ) (z : Z) :
    stochasticLoss μ f z = ∑ y : Y, (μ y).toReal * f y z := pmfExpect_eq_sum μ (fun y ↦ f y z)

/-- Measure-theoretic stochastic expected loss $z \mapsto \int_Y f(y, z) \, d\mu(y)$. -/
noncomputable def measureStochasticLoss [MeasurableSpace Y] (μ : Measure Y)
    (f : Y → Z → ℝ) (z : Z) : ℝ := ∫ y, f y z ∂μ

lemma measureStochasticLoss_def [MeasurableSpace Y] (μ : Measure Y)
    (f : Y → Z → ℝ) (z : Z) : measureStochasticLoss μ f z = ∫ y, f y z ∂μ := by rfl

@[simp, grind =] lemma measureStochasticLoss_apply [MeasurableSpace Y] (μ : Measure Y)
    (f : Y → Z → ℝ) (z : Z) : measureStochasticLoss μ f z = ∫ y, f y z ∂μ := by rfl

/-- Compatibility of `Optimization.measureStochasticLoss` with `PMF.toMeasure`. -/
lemma measureStochasticLoss_toMeasure [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : PMF Y) (f : Y → Z → ℝ) (z : Z) (hf : Integrable (fun y ↦ f y z) μ.toMeasure) :
    measureStochasticLoss μ.toMeasure f z = stochasticLoss μ f z := by
  rw [measureStochasticLoss_apply, integral_toMeasure_eq_pmfExpect_of_integrable μ _ hf,
    stochasticLoss_apply]

/-- A decision `z : Z` is stochastically optimal on `G : Set Z` under `μ : PMF Y` and `f`. -/
def IsStochasticOpt (μ : PMF Y) (f : Y → Z → ℝ) (G : Set Z) (z : Z) : Prop :=
  z ∈ G ∧ IsMinOn (stochasticLoss μ f) G z

lemma isStochasticOpt_def (μ : PMF Y) (f : Y → Z → ℝ) (G : Set Z) (z : Z) :
    IsStochasticOpt μ f G z = (z ∈ G ∧ IsMinOn (stochasticLoss μ f) G z) := by rfl

@[simp, grind =] lemma isStochasticOpt_iff {μ : PMF Y} {f : Y → Z → ℝ} {G : Set Z} {z : Z} :
    IsStochasticOpt μ f G z ↔
      z ∈ G ∧ ∀ w ∈ G, stochasticLoss μ f z ≤ stochasticLoss μ f w := Iff.rfl

/-- Measure-theoretic stochastic optimality on `G : Set Z`. -/
def IsMeasureStochasticOpt [MeasurableSpace Y] (μ : Measure Y) (f : Y → Z → ℝ)
    (G : Set Z) (z : Z) : Prop := z ∈ G ∧ IsMinOn (measureStochasticLoss μ f) G z

lemma isMeasureStochasticOpt_def [MeasurableSpace Y] (μ : Measure Y)
    (f : Y → Z → ℝ) (G : Set Z) (z : Z) :
    IsMeasureStochasticOpt μ f G z =
      (z ∈ G ∧ IsMinOn (measureStochasticLoss μ f) G z) := by rfl

@[simp, grind =] lemma isMeasureStochasticOpt_iff [MeasurableSpace Y] {μ : Measure Y}
    {f : Y → Z → ℝ} {G : Set Z} {z : Z} :
    IsMeasureStochasticOpt μ f G z ↔
      z ∈ G ∧ ∀ w ∈ G, measureStochasticLoss μ f z ≤ measureStochasticLoss μ f w := Iff.rfl

/-- Proxy optimality of `z : Z` on `G : Set Z` for deterministic parameter `yHat : Y`. -/
def IsProxyOpt (f : Y → Z → ℝ) (yHat : Y) (G : Set Z) (z : Z) : Prop :=
  z ∈ G ∧ IsMinOn (f yHat) G z

lemma isProxyOpt_def (f : Y → Z → ℝ) (yHat : Y) (G : Set Z) (z : Z) :
    IsProxyOpt f yHat G z = (z ∈ G ∧ IsMinOn (f yHat) G z) := by rfl

@[simp, grind =] lemma isProxyOpt_iff {f : Y → Z → ℝ} {yHat : Y} {G : Set Z} {z : Z} :
    IsProxyOpt f yHat G z ↔ z ∈ G ∧ ∀ w ∈ G, f yHat z ≤ f yHat w := Iff.rfl

private lemma isMinOn_iff_of_eqOn {φ ψ : Z → ℝ} {G : Set Z} {z : Z} (hz : z ∈ G)
    (hEq : ∀ w ∈ G, φ w = ψ w) : IsMinOn φ G z ↔ IsMinOn ψ G z :=
  ⟨fun h _ hw ↦ by change ψ z ≤ ψ _; rw [← hEq z hz, ← hEq _ hw]; exact h hw,
   fun h _ hw ↦ by change φ z ≤ φ _; rw [hEq z hz, hEq _ hw]; exact h hw⟩

/-- Proxy optimality equals stochastic optimality when `f₁ yHat` agrees with `stochasticLoss μ f₂`
on `G`. -/
lemma isProxyOpt_iff_isStochasticOpt_of_eqOn {Y₁ Y₂ : Type*} {μ : PMF Y₂} {f₁ : Y₁ → Z → ℝ}
    {f₂ : Y₂ → Z → ℝ} {yHat : Y₁} {G : Set Z} {z : Z}
    (hEq : ∀ w ∈ G, f₁ yHat w = stochasticLoss μ f₂ w) :
    IsProxyOpt f₁ yHat G z ↔ IsStochasticOpt μ f₂ G z :=
  ⟨fun ⟨hz, h⟩ ↦ ⟨hz, (isMinOn_iff_of_eqOn hz hEq).1 h⟩,
   fun ⟨hz, h⟩ ↦ ⟨hz, (isMinOn_iff_of_eqOn hz hEq).2 h⟩⟩

/-- Measure-theoretic counterpart of `Optimization.isProxyOpt_iff_isStochasticOpt_of_eqOn`. -/
lemma isProxyOpt_iff_isMeasureStochasticOpt_of_eqOn {Y₁ Y₂ : Type*} [MeasurableSpace Y₂]
    {μ : Measure Y₂} {f₁ : Y₁ → Z → ℝ} {f₂ : Y₂ → Z → ℝ} {yHat : Y₁} {G : Set Z} {z : Z}
    (hEq : ∀ w ∈ G, f₁ yHat w = measureStochasticLoss μ f₂ w) :
    IsProxyOpt f₁ yHat G z ↔ IsMeasureStochasticOpt μ f₂ G z :=
  ⟨fun ⟨hz, h⟩ ↦ ⟨hz, (isMinOn_iff_of_eqOn hz hEq).1 h⟩,
   fun ⟨hz, h⟩ ↦ ⟨hz, (isMinOn_iff_of_eqOn hz hEq).2 h⟩⟩

end OptimalityPredicates

/-! ### 3. Independent Marginal Product Distributions and Bernoulli Product Laws -/

section ProductBernoulli

/-- Independent product probability mass function formed from the coordinate marginals of `μ`. -/
noncomputable def indepProductPMF {I : Type*} {Θ : I → Type*} [Fintype I] [∀ i, Fintype (Θ i)]
    (μ : PMF (∀ i, Θ i)) : PMF (∀ i, Θ i) := ProbabilityTheory.prodPMF (fun i ↦ μ.map (· i))

lemma indepProductPMF_def {I : Type*} {Θ : I → Type*} [Fintype I] [∀ i, Fintype (Θ i)]
    (μ : PMF (∀ i, Θ i)) :
    indepProductPMF μ = ProbabilityTheory.prodPMF (fun i ↦ μ.map (· i)) := by rfl

@[simp] lemma indepProductPMF_apply {I : Type*} {Θ : I → Type*} [Fintype I] [∀ i, Fintype (Θ i)]
    (μ : PMF (∀ i, Θ i)) (θ : ∀ i, Θ i) :
    indepProductPMF μ θ = ∏ i : I, (μ.map (· i)) (θ i) := ProbabilityTheory.prodPMF_apply _ θ

/-- Projecting `Optimization.indepProductPMF μ` onto coordinate `i` recovers `μ.map (· i)`. -/
lemma map_eval_indepProductPMF {I : Type*} {Θ : I → Type*} [Fintype I] [∀ i, Fintype (Θ i)]
    (μ : PMF (∀ i, Θ i)) (i : I) :
    (indepProductPMF μ).map (fun θ ↦ θ i) = μ.map (· i) := ProbabilityTheory.map_eval_prodPMF _ i

/-- Bernoulli `PMF` on `Bool` assigning probability `q` to `true` and `1 - q` to `false`. -/
noncomputable def bernoulliPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then q else 1 - q)) (by
    rw [Fintype.sum_bool]; simp [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1)])

theorem bernoulliPMF_def (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    bernoulliPMF q hq0 hq1 =
      PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then q else 1 - q))
        (by rw [Fintype.sum_bool]; simp [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1)]) := by rfl

@[simp, grind =] theorem bernoulliPMF_apply (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : Bool) :
    (bernoulliPMF q hq0 hq1 b).toReal = if b then q else 1 - q := by
  rw [bernoulliPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs <;> [exact hq0; exact sub_nonneg.mpr hq1]

/-- Independent product-Bernoulli `PMF` on `Fin n → Bool` with marginals `p : Fin n → ℝ`. -/
noncomputable def bernoulliProdPMF {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    PMF (Fin n → Bool) := ProbabilityTheory.prodPMF (fun i ↦ bernoulliPMF (p i) (hp i).1 (hp i).2)

theorem bernoulliProdPMF_def {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    bernoulliProdPMF p hp =
      ProbabilityTheory.prodPMF (fun i ↦ bernoulliPMF (p i) (hp i).1 (hp i).2) := by rfl

@[simp, grind =] theorem bernoulliProdPMF_apply {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (y : Fin n → Bool) :
    (bernoulliProdPMF p hp y).toReal = ∏ i : Fin n, if y i then p i else 1 - p i := by
  rw [bernoulliProdPMF_def, ProbabilityTheory.toReal_prodPMF_apply]
  exact Finset.prod_congr rfl fun i _ ↦ bernoulliPMF_apply _ _ _ _

/-- Coordinate marginal probability $\mathbb{P}_{y \sim \mu}(y_i = \mathrm{true})$ of `μ`. -/
noncomputable def boolMarginal {n : ℕ} (μ : PMF (Fin n → Bool)) (i : Fin n) : ℝ :=
  ((μ.map (fun y ↦ y i)) true).toReal

theorem boolMarginal_def {n : ℕ} (μ : PMF (Fin n → Bool)) (i : Fin n) :
    boolMarginal μ i = ((μ.map (fun y ↦ y i)) true).toReal := by rfl

@[simp, grind =] theorem boolMarginal_apply {n : ℕ} (μ : PMF (Fin n → Bool)) (i : Fin n) :
    boolMarginal μ i = ∑ y : Fin n → Bool, if y i then (μ y).toReal else 0 := by
  rw [boolMarginal_def, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun y _ ↦ by
    split_ifs <;> simp [μ.apply_ne_top y]]
  exact Finset.sum_congr rfl fun y _ ↦ by cases y i <;> simp

private lemma pmf_sum_toReal {α : Type*} [Fintype α] (μ : PMF α) :
    (∑ x : α, (μ x).toReal) = 1 := by
  simp_rw [← PMF.toProbDist_apply]; exact μ.isProbDist_toProbDist.sum_eq_one

/-- Every coordinate marginal `Optimization.boolMarginal μ i` is nonnegative. -/
theorem boolMarginal_nonneg {n : ℕ} (μ : PMF (Fin n → Bool)) (i : Fin n) :
    0 ≤ boolMarginal μ i := ENNReal.toReal_nonneg

/-- Every coordinate marginal `Optimization.boolMarginal μ i` is at most `1`. -/
theorem boolMarginal_le_one {n : ℕ} (μ : PMF (Fin n → Bool)) (i : Fin n) :
    boolMarginal μ i ≤ 1 := by
  rw [boolMarginal_apply, ← pmf_sum_toReal μ]
  exact Finset.sum_le_sum fun y _ ↦ by split_ifs; exacts [le_rfl, ENNReal.toReal_nonneg]

/-- Every coordinate marginal `Optimization.boolMarginal μ i` lies in `[0, 1]`. -/
theorem boolMarginal_mem_Icc {n : ℕ} (μ : PMF (Fin n → Bool)) (i : Fin n) :
    boolMarginal μ i ∈ Set.Icc 0 1 := ⟨boolMarginal_nonneg μ i, boolMarginal_le_one μ i⟩

/-- Pushforward marginal `μ.map (fun y ↦ y i)` equals `bernoulliPMF (boolMarginal μ i)`. -/
theorem map_eval_eq_bernoulliPMF {n : ℕ} (μ : PMF (Fin n → Bool)) (i : Fin n) :
    μ.map (fun y ↦ y i) =
      bernoulliPMF (boolMarginal μ i) (boolMarginal_nonneg μ i) (boolMarginal_le_one μ i) := by
  apply (ProbabilityTheory.probDistEquivPMF Bool).symm.injective; ext b
  simp only [ProbabilityTheory.probDistEquivPMF_symm_apply, PMF.toProbDist_apply,
    bernoulliPMF_apply]
  cases b
  · have hsum := (μ.map (fun y ↦ y i)).isProbDist_toProbDist.sum_eq_one
    rw [Fintype.sum_bool, PMF.toProbDist_apply, PMF.toProbDist_apply, ← boolMarginal_def] at hsum
    simp only [Bool.false_eq_true, ite_false]; linarith
  · rfl

/-- Independent marginal product distribution on `Fin n → Bool` matching marginals of `μ`. -/
noncomputable def prodMarginalPMF {n : ℕ} (μ : PMF (Fin n → Bool)) : PMF (Fin n → Bool) :=
  indepProductPMF μ

theorem prodMarginalPMF_def {n : ℕ} (μ : PMF (Fin n → Bool)) :
    prodMarginalPMF μ = ProbabilityTheory.prodPMF (fun i ↦ μ.map (fun y ↦ y i)) := by rfl

/-- `Optimization.prodMarginalPMF` coincides with `Optimization.indepProductPMF`. -/
theorem prodMarginalPMF_eq_indepProductPMF {n : ℕ} (μ : PMF (Fin n → Bool)) :
    prodMarginalPMF μ = indepProductPMF μ := by rfl

/-- `Optimization.prodMarginalPMF μ` equals `bernoulliProdPMF (boolMarginal μ)`. -/
theorem prodMarginalPMF_eq_bernoulliProdPMF {n : ℕ} (μ : PMF (Fin n → Bool)) :
    prodMarginalPMF μ = bernoulliProdPMF (boolMarginal μ) (boolMarginal_mem_Icc μ) := by
  rw [prodMarginalPMF_def, bernoulliProdPMF_def]; congr 1; funext i
  exact map_eval_eq_bernoulliPMF μ i

@[simp, grind =] theorem prodMarginalPMF_apply {n : ℕ} (μ : PMF (Fin n → Bool))
    (y : Fin n → Bool) : (prodMarginalPMF μ y).toReal =
      ∏ i : Fin n, if y i then boolMarginal μ i else 1 - boolMarginal μ i := by
  rw [prodMarginalPMF_eq_bernoulliProdPMF μ, bernoulliProdPMF_apply]

end ProductBernoulli

/-! ### 4. Price of Correlation and Boolean Multilinear Extension -/

section PriceOfCorrelation

/-- Price of Correlation $\mathrm{PoC}(\mu, f, z_{\mathrm{ind}}, z^\star)$ ratio of losses. -/
noncomputable def priceOfCorrelation {Y Z : Type*} (μ : PMF Y) (f : Y → Z → ℝ)
    (zIndep zStar : Z) : ℝ := stochasticLoss μ f zIndep / stochasticLoss μ f zStar

lemma priceOfCorrelation_def {Y Z : Type*} (μ : PMF Y) (f : Y → Z → ℝ) (zIndep zStar : Z) :
    priceOfCorrelation μ f zIndep zStar =
      stochasticLoss μ f zIndep / stochasticLoss μ f zStar := by rfl

@[simp, grind =]
lemma priceOfCorrelation_apply {Y Z : Type*} (μ : PMF Y) (f : Y → Z → ℝ) (zIndep zStar : Z) :
    priceOfCorrelation μ f zIndep zStar =
      stochasticLoss μ f zIndep / stochasticLoss μ f zStar := by rfl

/-- For stochastically optimal `zStar` with positive loss and `zIndep ∈ G`, `1 ≤ PoC`. -/
lemma one_le_priceOfCorrelation {Y Z : Type*} {μ : PMF Y} {f : Y → Z → ℝ} {G : Set Z}
    {zIndep zStar : Z} (hzIndep : zIndep ∈ G) (hzStar : IsStochasticOpt μ f G zStar)
    (hPos : 0 < stochasticLoss μ f zStar) : 1 ≤ priceOfCorrelation μ f zIndep zStar :=
  (one_le_div hPos).2 ((isStochasticOpt_iff.1 hzStar).2 zIndep hzIndep)

/-- Real indicator embedding of a Boolean value (`true ↦ 1`, `false ↦ 0`). -/
def boolIndicator (b : Bool) : ℝ := if b then 1 else 0

lemma boolIndicator_def (b : Bool) : boolIndicator b = if b then 1 else 0 := by rfl

@[simp, grind =]
lemma boolIndicator_apply (b : Bool) : boolIndicator b = if b then 1 else 0 := by rfl

/-- `Optimization.boolIndicator b` lies in `[0, 1]`. -/
lemma boolIndicator_mem_Icc (b : Bool) : boolIndicator b ∈ Set.Icc (0 : ℝ) 1 := by
  cases b <;> simp

/-- Componentwise real embedding of `b : Fin d → Bool` into `Fin d → ℝ`. -/
def boolVecToReal {d : ℕ} (b : Fin d → Bool) : Fin d → ℝ := fun i ↦ boolIndicator (b i)

lemma boolVecToReal_def {d : ℕ} (b : Fin d → Bool) :
    boolVecToReal b = fun i ↦ boolIndicator (b i) := by rfl

@[simp, grind =] lemma boolVecToReal_apply {d : ℕ} (b : Fin d → Bool) (i : Fin d) :
    boolVecToReal b i = boolIndicator (b i) := by rfl

/-- Every coordinate of `Optimization.boolVecToReal b` lies in `[0, 1]`. -/
lemma boolVecToReal_mem_Icc {d : ℕ} (b : Fin d → Bool) (i : Fin d) :
    boolVecToReal b i ∈ Set.Icc (0 : ℝ) 1 := boolIndicator_mem_Icc (b i)

/-- Coordinate expectation of `boolVecToReal` recovers the marginal probability of `true`. -/
lemma pmfVecExpect_boolVecToReal_apply {d : ℕ} (μ : PMF (Fin d → Bool)) (i : Fin d) :
    pmfVecExpect μ boolVecToReal i = ((μ.map (· i)) true).toReal := by
  rw [pmfVecExpect_pi_apply, pmfExpect_eq_sum, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun b _ ↦ by split_ifs; exacts [μ.apply_ne_top b, by simp]]
  exact Finset.sum_congr rfl fun b _ ↦ by cases hbi : b i <;> simp [hbi]

/-- The vector expectation of `boolVecToReal` under `μ` equals `Optimization.boolMarginal μ`. -/
lemma pmfVecExpect_boolVecToReal_eq_boolMarginal {d : ℕ} (μ : PMF (Fin d → Bool)) :
    pmfVecExpect μ boolVecToReal = boolMarginal μ :=
  funext fun i ↦ (pmfVecExpect_boolVecToReal_apply μ i).trans (boolMarginal_def μ i).symm

/-- Every coordinate of `pmfVecExpect μ boolVecToReal` lies in `[0, 1]`. -/
lemma pmfVecExpect_boolVecToReal_mem_Icc {d : ℕ} (μ : PMF (Fin d → Bool)) (i : Fin d) :
    pmfVecExpect μ boolVecToReal i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [pmfVecExpect_boolVecToReal_eq_boolMarginal]; exact boolMarginal_mem_Icc μ i

/-- Multilinear extension $G(p) = \sum_{b} (\prod_i p_i^{[b_i]}(1 - p_i)^{1 - [b_i]}) g(b)$. -/
def boolMultilinearExtension {d : ℕ} (g : (Fin d → Bool) → ℝ) (p : Fin d → ℝ) : ℝ :=
  ∑ b : Fin d → Bool, (∏ i : Fin d, if b i then p i else 1 - p i) * g b

lemma boolMultilinearExtension_def {d : ℕ} (g : (Fin d → Bool) → ℝ) (p : Fin d → ℝ) :
    boolMultilinearExtension g p =
      ∑ b : Fin d → Bool, (∏ i : Fin d, if b i then p i else 1 - p i) * g b := by rfl

@[simp, grind =]
lemma boolMultilinearExtension_apply {d : ℕ} (g : (Fin d → Bool) → ℝ) (p : Fin d → ℝ) :
    boolMultilinearExtension g p =
      ∑ b : Fin d → Bool, (∏ i : Fin d, if b i then p i else 1 - p i) * g b := by rfl

/-- At any Boolean vertex `boolVecToReal b₀`, the multilinear extension recovers `g b₀`. -/
lemma boolMultilinearExtension_boolVecToReal {d : ℕ} (g : (Fin d → Bool) → ℝ)
    (b₀ : Fin d → Bool) : boolMultilinearExtension g (boolVecToReal b₀) = g b₀ := by
  rw [boolMultilinearExtension_apply, Finset.sum_eq_single b₀]
  · rw [Finset.prod_eq_one fun i _ ↦ by cases hbi : b₀ i <;> simp [hbi], one_mul]
  · intro b _ hb
    obtain ⟨i, _⟩ : ∃ i : Fin d, b i ≠ b₀ i := by by_contra! hAll; exact hb (funext hAll)
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by cases hbi : b i <;> cases hb₀i : b₀ i <;> simp_all), zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ b₀) h

/-- On `[0, 1]^d`, `boolMultilinearExtension g p` equals expectation under `bernoulliProdPMF`. -/
theorem boolMultilinearExtension_eq_pmfExpect_bernoulliProdPMF {d : ℕ} (p : Fin d → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (g : (Fin d → Bool) → ℝ) :
    boolMultilinearExtension g p = pmfExpect (bernoulliProdPMF p hp) g := by
  rw [boolMultilinearExtension_apply, pmfExpect_eq_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [bernoulliProdPMF_apply]

/-- At `pmfVecExpect μ boolVecToReal`, the multilinear extension equals expectation under
`Optimization.indepProductPMF μ`. -/
theorem boolMultilinearExtension_eq_pmfExpect_indepProductPMF {d : ℕ} (μ : PMF (Fin d → Bool))
    (g : (Fin d → Bool) → ℝ) :
    boolMultilinearExtension g (pmfVecExpect μ boolVecToReal) =
      pmfExpect (indepProductPMF μ) g := by
  rw [pmfVecExpect_boolVecToReal_eq_boolMarginal,
    boolMultilinearExtension_eq_pmfExpect_bernoulliProdPMF (boolMarginal μ)
      (boolMarginal_mem_Icc μ) g, ← prodMarginalPMF_eq_bernoulliProdPMF,
    prodMarginalPMF_eq_indepProductPMF]

private noncomputable def twoPointPMF {α : Type*} (y₁ y₀ : α) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : PMF α :=
  (bernoulliPMF t ht0 ht1).map (fun b : Bool ↦ if b then y₁ else y₀)

private lemma pmfExpect_twoPointPMF {α : Type*} (y₁ y₀ : α) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (g : α → ℝ) :
    pmfExpect (twoPointPMF y₁ y₀ t ht0 ht1) g = (1 - t) * g y₀ + t * g y₁ := by
  rw [twoPointPMF, pmfExpect_map_of_finite_support (Set.toFinite _), pmfExpect_eq_sum,
    Fintype.sum_bool, bernoulliPMF_apply, bernoulliPMF_apply]
  simp only [↓reduceIte, Bool.false_eq_true]; ring

/-- Explicit correlated Boolean stochastic program on `Fin 2 → Bool` where the optimal solution
`zIndep` of the independent-marginal surrogate (and multilinear proxy) incurs strictly larger true
expected loss than the stochastic optimum `zStar`, yielding `1 < priceOfCorrelation`. -/
theorem exists_boolean_priceOfCorrelation_gt_one :
    ∃ (μ : PMF (Fin 2 → Bool)) (f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ)
      (G : Set (Fin 2 → ℝ)) (zIndep zStar : Fin 2 → ℝ),
      G.Finite ∧
      (∀ p z, f p z = boolMultilinearExtension (fun b ↦ f (boolVecToReal b) z) p) ∧
      zIndep ∈ G ∧ zStar ∈ G ∧
      IsStochasticOpt μ (fun b z ↦ f (boolVecToReal b) z) G zStar ∧
      IsStochasticOpt (indepProductPMF μ) (fun b z ↦ f (boolVecToReal b) z) G zIndep ∧
      IsProxyOpt f (pmfVecExpect μ boolVecToReal) G zIndep ∧
      1 < priceOfCorrelation μ (fun b z ↦ f (boolVecToReal b) z) zIndep zStar := by
  let bPos : Fin 2 → Bool := fun i ↦ decide (i = 0)
  let bNeg : Fin 2 → Bool := fun i ↦ decide (i = 1)
  let μ := twoPointPMF bPos bNeg (1 / 2) (by norm_num) (by norm_num)
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun p z ↦ (1 - p 0 * p 1) * z 0 + (7 / 8) * z 1
  let zStar : Fin 2 → ℝ := Pi.single 1 1; let zIndep : Fin 2 → ℝ := Pi.single 0 1
  have hLStar : stochasticLoss μ (fun b z ↦ f (boolVecToReal b) z) zStar = 7 / 8 := by
    rw [stochasticLoss_apply, pmfExpect_twoPointPMF]; norm_num [f, zStar, bPos, bNeg]
  have hLIndep : stochasticLoss μ (fun b z ↦ f (boolVecToReal b) z) zIndep = 1 := by
    rw [stochasticLoss_apply, pmfExpect_twoPointPMF]; norm_num [f, zIndep, bPos, bNeg]
  have hOpt : IsStochasticOpt μ (fun b z ↦ f (boolVecToReal b) z) {zStar, zIndep} zStar := by
    rw [isStochasticOpt_iff]; refine ⟨by simp, ?_⟩; rintro w (rfl | rfl)
    exacts [le_rfl, by rw [hLStar, hLIndep]; norm_num]
  have hMultilin : ∀ p z : Fin 2 → ℝ,
      f p z = boolMultilinearExtension (fun b ↦ f (boolVecToReal b) z) p := fun p z ↦ by
    rw [boolMultilinearExtension_apply, ← (piFinTwoEquiv (fun _ ↦ Bool)).symm.sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_bool, piFinTwoEquiv_symm_apply, Fin.prod_univ_two, Fin.isValue,
      Fin.cons_zero, Fin.cons_one, boolVecToReal_apply, boolIndicator_apply, ↓reduceIte,
      Bool.false_eq_true, f]; ring
  have hM : ∀ i : Fin 2, pmfVecExpect μ boolVecToReal i = 1 / 2 := fun i ↦ by
    fin_cases i <;> (rw [pmfVecExpect_pi_apply, pmfExpect_twoPointPMF]; norm_num [bPos, bNeg])
  have hProxy : IsProxyOpt f (pmfVecExpect μ boolVecToReal) {zStar, zIndep} zIndep := by
    rw [isProxyOpt_iff]; refine ⟨by simp, ?_⟩; rintro w (rfl | rfl)
    · dsimp only [f, zIndep, zStar]; rw [hM 0, hM 1]
      simp only [Pi.single_eq_same, Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true,
        Pi.single_eq_of_ne, one_ne_zero]; norm_num
    · exact le_rfl
  have hIndepOpt :
      IsStochasticOpt (indepProductPMF μ) (fun b z ↦ f (boolVecToReal b) z) {zStar, zIndep}
        zIndep :=
    (isProxyOpt_iff_isStochasticOpt_of_eqOn fun w _ ↦ by
      rw [hMultilin, boolMultilinearExtension_eq_pmfExpect_indepProductPMF,
        stochasticLoss_apply]).1 hProxy
  refine ⟨μ, f, {zStar, zIndep}, zIndep, zStar, Set.toFinite _, hMultilin, by simp, by simp,
    hOpt, hIndepOpt, hProxy, ?_⟩
  rw [priceOfCorrelation_apply, hLIndep, hLStar]; norm_num

end PriceOfCorrelation

end Optimization
