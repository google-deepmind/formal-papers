module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Density
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Importance Sampling and the Cross-Entropy Method

Measure-theoretic importance sampling (IS) and Cross-Entropy Method (CEM) optimization theory:
importance weights, pointwise estimators, $N$-sample Monte Carlo estimators, Radon--Nikodym and
reference-density change-of-measure unbiasedness, $N$-sample unbiasedness and $1/N$ variance
scaling, the second-moment identity, Cauchy--Schwarz second-moment lower bound, exact
zero-variance optimal importance density, equivalence of Kullback--Leibler minimization with
weighted log-likelihood maximization (both density-tilted and event-conditional forms), and
closed-form weighted maximum likelihood updates for categorical, exponential-rate, and joint
categorical--exponential cross-entropy families, together with concrete witnesses.

## Main declarations

- `ProbabilityTheory.isWeight`, `ProbabilityTheory.isEstimator`, `ProbabilityTheory.isSampleMean`.
- `ProbabilityTheory.isEstimator_integrable_iff`, `ProbabilityTheory.integral_isEstimator_eq`,
  `ProbabilityTheory.integral_mul_toReal_rnDeriv_eq`.
- `ProbabilityTheory.integral_isSampleMean_eq`, `ProbabilityTheory.variance_isSampleMean_eq`,
  `ProbabilityTheory.integral_sq_isEstimator_eq`.
- `ProbabilityTheory.sq_integral_abs_le_integral_sq_isEstimator`,
  `ProbabilityTheory.variance_isEstimator_eq_zero_of_proportional`.
- `ProbabilityTheory.ceKlDiv_eq_sub_weightedLogLikelihood`,
  `ProbabilityTheory.ce_klDiv_le_iff_weightedLogLikelihood_ge`,
  `ProbabilityTheory.ce_klDiv_cond_le_iff_setIntegral_log_ge`.
- `ProbabilityTheory.ceEmpiricalLogLik`, `ProbabilityTheory.ceCategoricalOpt`,
  `ProbabilityTheory.ce_categorical_mle_le`, `ProbabilityTheory.ceExponentialRateOpt`,
  `ProbabilityTheory.ce_exponential_mle_le`, `ProbabilityTheory.ce_categoricalExponential_mle_le`.
- `ProbabilityTheory.bernoulli_is_variance_strictly_lt_crude`,
  `ProbabilityTheory.twoCategory_exponential_ce_mle_witness`.

## References

* Ayrton Almada, Laurent Pagnier, Igal Goldshtein, Saif R. Kazi, Michael (Misha) Chertkov,
  *Real-Time Stochastic Assessment of Dynamic N-1 Grid Contingencies*, arXiv:2510.18007 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset MeasureTheory Set
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Importance sampling weights, pointwise estimator, and sample mean -/

section PointwiseDefinitions

variable {Ω : Type*}

/-- The *importance sampling weight* (likelihood ratio) $w(x) = p(x) / q(x)$ between a target
density $p$ and a proposal density $q$. -/
noncomputable def isWeight (p q : Ω → ℝ) (x : Ω) : ℝ :=
  p x / q x

/-- Definitional expansion of `ProbabilityTheory.isWeight`. -/
theorem isWeight_def (p q : Ω → ℝ) : isWeight p q = fun x ↦ p x / q x := rfl

/-- Evaluation formula for `ProbabilityTheory.isWeight`. -/
@[simp, grind =]
theorem isWeight_apply (p q : Ω → ℝ) (x : Ω) : isWeight p q x = p x / q x := rfl

/-- When the proposal density coincides with the target density at a positive-density point, the
importance weight equals $1$. -/
theorem isWeight_self {q : Ω → ℝ} {x : Ω} (hq : q x ≠ 0) : isWeight q q x = 1 :=
  div_self hq

/-- Pointwise nonnegativity of the importance weight for nonnegative densities. -/
theorem isWeight_nonneg {p q : Ω → ℝ} {x : Ω} (hp : 0 ≤ p x) (hq : 0 ≤ q x) :
    0 ≤ isWeight p q x :=
  div_nonneg hp hq

/-- Strict positivity of the importance weight for strictly positive densities. -/
theorem isWeight_pos {p q : Ω → ℝ} {x : Ω} (hp : 0 < p x) (hq : 0 < q x) :
    0 < isWeight p q x :=
  div_pos hp hq

/-- The *pointwise importance sampling estimator* $\hat{\ell}(x) = f(x) \, \frac{p(x)}{q(x)}$. -/
noncomputable def isEstimator (f p q : Ω → ℝ) (x : Ω) : ℝ :=
  f x * isWeight p q x

/-- Definitional expansion of `ProbabilityTheory.isEstimator`. -/
theorem isEstimator_def (f p q : Ω → ℝ) : isEstimator f p q = fun x ↦ f x * isWeight p q x := rfl

/-- Evaluation formula for `ProbabilityTheory.isEstimator`. -/
@[simp, grind =]
theorem isEstimator_apply (f p q : Ω → ℝ) (x : Ω) : isEstimator f p q x = f x * isWeight p q x :=
  rfl

/-- At a point where $q(x) \neq 0$, importance sampling with $p = q$ recovers $f(x)$. -/
theorem isEstimator_self {f q : Ω → ℝ} {x : Ω} (hq : q x ≠ 0) : isEstimator f q q x = f x := by
  rw [isEstimator_apply, isWeight_self hq, mul_one]

/-- The importance sampling estimator of the zero integrand vanishes identically. -/
theorem isEstimator_zero (p q : Ω → ℝ) (x : Ω) : isEstimator 0 p q x = 0 := by
  simp [isEstimator]

/-- Additivity of the importance sampling estimator in the integrand. -/
theorem isEstimator_add (f₁ f₂ p q : Ω → ℝ) (x : Ω) :
    isEstimator (f₁ + f₂) p q x = isEstimator f₁ p q x + isEstimator f₂ p q x := by
  simp [isEstimator, add_mul]

/-- Subtractivity of the importance sampling estimator in the integrand. -/
theorem isEstimator_sub (f₁ f₂ p q : Ω → ℝ) (x : Ω) :
    isEstimator (f₁ - f₂) p q x = isEstimator f₁ p q x - isEstimator f₂ p q x := by
  simp [isEstimator, sub_mul]

/-- Negation of the importance sampling estimator in the integrand. -/
theorem isEstimator_neg (f p q : Ω → ℝ) (x : Ω) :
    isEstimator (-f) p q x = -isEstimator f p q x := by
  simp [isEstimator]

/-- Scalar homogeneity of the importance sampling estimator in the integrand. -/
theorem isEstimator_const_mul (c : ℝ) (f p q : Ω → ℝ) (x : Ω) :
    isEstimator (fun y ↦ c * f y) p q x = c * isEstimator f p q x := by
  simp [isEstimator, mul_assoc]

/-- Pointwise nonnegativity of the importance sampling estimator. -/
theorem isEstimator_nonneg {f p q : Ω → ℝ} {x : Ω} (hf : 0 ≤ f x) (hp : 0 ≤ p x)
    (hq : 0 ≤ q x) : 0 ≤ isEstimator f p q x :=
  mul_nonneg hf (isWeight_nonneg hp hq)

/-- Indicator-event commutation for the importance sampling estimator. -/
theorem isEstimator_indicator (A : Set Ω) (f p q : Ω → ℝ) (x : Ω) :
    isEstimator (A.indicator f) p q x = A.indicator (isEstimator f p q) x := by
  by_cases hx : x ∈ A <;> simp [isEstimator, hx]

/-- For an event indicator $\mathbf{1}_A$, the importance sampling estimator equals
$\mathbf{1}_A(x) \, w(x)$. -/
theorem isEstimator_indicator_one (A : Set Ω) (p q : Ω → ℝ) (x : Ω) :
    isEstimator (A.indicator 1) p q x = A.indicator (isWeight p q) x := by
  by_cases hx : x ∈ A <;> simp [isEstimator, hx]

/-- The *$N$-sample Monte Carlo importance sampling estimator*
$\widehat{\mu}_N(Z) = N^{-1} \sum_{k=1}^N f(Z_k) \, \frac{p(Z_k)}{q(Z_k)}$. -/
noncomputable def isSampleMean (f p q : Ω → ℝ) {N : ℕ} (Z : Fin N → Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, isEstimator f p q (Z k)

/-- Definitional expansion of `ProbabilityTheory.isSampleMean`. -/
theorem isSampleMean_def (f p q : Ω → ℝ) {N : ℕ} (Z : Fin N → Ω) :
    isSampleMean f p q Z = (N : ℝ)⁻¹ * ∑ k : Fin N, isEstimator f p q (Z k) := rfl

/-- Evaluation formula for `ProbabilityTheory.isSampleMean`. -/
@[simp, grind =]
theorem isSampleMean_apply (f p q : Ω → ℝ) {N : ℕ} (Z : Fin N → Ω) :
    isSampleMean f p q Z = (N : ℝ)⁻¹ * ∑ k : Fin N, isEstimator f p q (Z k) := rfl

/-- For zero samples ($N = 0$), the Monte Carlo importance sampling mean is $0$. -/
theorem isSampleMean_zero (f p q : Ω → ℝ) (Z : Fin 0 → Ω) : isSampleMean f p q Z = 0 := by
  simp [isSampleMean]

/-- The $N$-sample importance sampling estimator coincides with the uniform finite average
`Finset.expect` over `Finset.univ`. -/
theorem isSampleMean_eq_expect (f p q : Ω → ℝ) {N : ℕ} (Z : Fin N → Ω) :
    isSampleMean f p q Z = Finset.univ.expect (fun k : Fin N ↦ isEstimator f p q (Z k)) := by
  rw [isSampleMean_apply, Finset.expect_univ, Fintype.card_fin, NNRat.smul_def]
  simp

/-- Division form of the $N$-sample importance sampling estimator. -/
theorem isSampleMean_eq_div (f p q : Ω → ℝ) {N : ℕ} (Z : Fin N → Ω) :
    isSampleMean f p q Z = (∑ k : Fin N, isEstimator f p q (Z k)) / N := by
  rw [isSampleMean_apply, div_eq_inv_mul]

/-- Additivity of the $N$-sample importance sampling estimator in the integrand. -/
theorem isSampleMean_add (f₁ f₂ p q : Ω → ℝ) {N : ℕ} (Z : Fin N → Ω) :
    isSampleMean (f₁ + f₂) p q Z = isSampleMean f₁ p q Z + isSampleMean f₂ p q Z := by
  simp only [isSampleMean_apply, isEstimator_add, Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of the $N$-sample importance sampling estimator in the integrand. -/
theorem isSampleMean_const_mul (c : ℝ) (f p q : Ω → ℝ) {N : ℕ} (Z : Fin N → Ω) :
    isSampleMean (fun y ↦ c * f y) p q Z = c * isSampleMean f p q Z := by
  simp only [isSampleMean_apply, isEstimator_const_mul, ← Finset.mul_sum]
  ring

/-- Nonnegativity of the $N$-sample importance sampling estimator when the integrand and densities
are nonnegative at every sample point. -/
theorem isSampleMean_nonneg {f p q : Ω → ℝ} {N : ℕ} {Z : Fin N → Ω}
    (hf : ∀ k, 0 ≤ f (Z k)) (hp : ∀ k, 0 ≤ p (Z k)) (hq : ∀ k, 0 ≤ q (Z k)) :
    0 ≤ isSampleMean f p q Z :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun k _ ↦ isEstimator_nonneg (hf k) (hp k) (hq k))

end PointwiseDefinitions

/-! ### Measure-theoretic importance sampling unbiasedness and change of measure -/

section MeasureTheoreticUnbiasedness

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Pointwise a.e. cancellation `q(x) · (f(x) · (p(x) / q(x))) = p(x) · f(x)` under support
coverage `f(x) p(x) ≠ 0 → 0 < q(x)`. -/
theorem ae_mul_isEstimator_eq {μ : Measure Ω} {f p q : Ω → ℝ}
    (hsupp : ∀ᵐ x ∂μ, f x * p x ≠ 0 → 0 < q x) :
    (fun x ↦ q x • isEstimator f p q x) =ᵐ[μ] fun x ↦ p x • f x := by
  filter_upwards [hsupp] with x hx
  simp only [smul_eq_mul, isEstimator_apply, isWeight_apply]
  by_cases hfp : f x * p x = 0
  · rcases mul_eq_zero.mp hfp with hf0 | hp0
    · simp [hf0]
    · simp [hp0]
  · have hq0 : q x ≠ 0 := (hx hfp).ne'
    field_simp [hq0]

/-- **Reference-density importance sampling integrability equivalence**: under target measure
$P = p\,\mathrm{d}\mu$ and proposal measure $Q = q\,\mathrm{d}\mu$ satisfying support coverage
$f(x)p(x) \neq 0 \implies q(x) > 0$ ($\mu$-a.e.), the importance sampling estimator
$f \cdot (p/q)$ is $Q$-integrable if and only if $f$ is $P$-integrable. -/
theorem isEstimator_integrable_iff {μ : Measure Ω} {f p q : Ω → ℝ}
    (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hp_nn : 0 ≤ᵐ[μ] p) (hq_nn : 0 ≤ᵐ[μ] q)
    (hsupp : ∀ᵐ x ∂μ, f x * p x ≠ 0 → 0 < q x) :
    Integrable (isEstimator f p q) (μ.withDensity (ENNReal.ofReal ∘ q)) ↔
      Integrable f (μ.withDensity (ENNReal.ofReal ∘ p)) := by
  rw [show ENNReal.ofReal ∘ q = fun x ↦ ENNReal.ofReal (q x) from rfl,
    show ENNReal.ofReal ∘ p = fun x ↦ ENNReal.ofReal (p x) from rfl,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hq hq_nn,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hp hp_nn]
  exact integrable_congr (ae_mul_isEstimator_eq hsupp)

/-- **Reference-density importance sampling unbiasedness**: under target measure
$P = p\,\mathrm{d}\mu$ and proposal measure $Q = q\,\mathrm{d}\mu$ satisfying support coverage
$f(x)p(x) \neq 0 \implies q(x) > 0$ ($\mu$-a.e.),
$\int f(x)\,\frac{p(x)}{q(x)}\,\mathrm{d}Q(x) = \int f(x)\,\mathrm{d}P(x)$. -/
theorem integral_isEstimator_eq {μ : Measure Ω} {f p q : Ω → ℝ}
    (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hp_nn : 0 ≤ᵐ[μ] p) (hq_nn : 0 ≤ᵐ[μ] q)
    (hsupp : ∀ᵐ x ∂μ, f x * p x ≠ 0 → 0 < q x) :
    ∫ x, isEstimator f p q x ∂(μ.withDensity (ENNReal.ofReal ∘ q)) =
      ∫ x, f x ∂(μ.withDensity (ENNReal.ofReal ∘ p)) := by
  rw [show ENNReal.ofReal ∘ q = fun x ↦ ENNReal.ofReal (q x) from rfl,
    show ENNReal.ofReal ∘ p = fun x ↦ ENNReal.ofReal (p x) from rfl,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hq hq_nn,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hp hp_nn]
  exact integral_congr_ae (ae_mul_isEstimator_eq hsupp)

/-- **Reference-density importance sampling unbiasedness under global support dominance**:
specialization of `integral_isEstimator_eq` when $p(x) \neq 0 \implies q(x) > 0$ holds
$\mu$-almost everywhere. -/
theorem integral_isEstimator_eq_of_support_dominance {μ : Measure Ω} {f p q : Ω → ℝ}
    (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hp_nn : 0 ≤ᵐ[μ] p) (hq_nn : 0 ≤ᵐ[μ] q)
    (hdom : ∀ᵐ x ∂μ, p x ≠ 0 → 0 < q x) :
    ∫ x, isEstimator f p q x ∂(μ.withDensity (ENNReal.ofReal ∘ q)) =
      ∫ x, f x ∂(μ.withDensity (ENNReal.ofReal ∘ p)) :=
  integral_isEstimator_eq hp hq hp_nn hq_nn
    (hdom.mono fun _ hx hfp ↦ hx (right_ne_zero_of_mul hfp))

/-- **General Radon--Nikodym importance sampling change of measure**: for $\sigma$-finite measures
$P \ll Q$, the Radon--Nikodym estimator $x \mapsto f(x)\,\frac{\mathrm{d}P}{\mathrm{d}Q}(x)$
is $Q$-integrable if and only if $f$ is $P$-integrable. -/
theorem integrable_mul_toReal_rnDeriv_iff {P Q : Measure Ω} [SigmaFinite P] [SigmaFinite Q]
    (hPQ : P ≪ Q) (f : Ω → ℝ) :
    Integrable (fun x ↦ f x * (P.rnDeriv Q x).toReal) Q ↔ Integrable f P := by
  simpa [smul_eq_mul, mul_comm] using
    (MeasureTheory.integrable_rnDeriv_smul_iff (f := f) hPQ)

/-- **General Radon--Nikodym importance sampling unbiasedness**: for $\sigma$-finite measures
$P \ll Q$,
$\int f(x)\,\frac{\mathrm{d}P}{\mathrm{d}Q}(x)\,\mathrm{d}Q(x) = \int f(x)\,\mathrm{d}P(x)$. -/
theorem integral_mul_toReal_rnDeriv_eq {P Q : Measure Ω} [SigmaFinite P] [SigmaFinite Q]
    (hPQ : P ≪ Q) (f : Ω → ℝ) :
    ∫ x, f x * (P.rnDeriv Q x).toReal ∂Q = ∫ x, f x ∂P := by
  simpa [smul_eq_mul, mul_comm] using
    (MeasureTheory.integral_rnDeriv_smul (f := f) hPQ)

end MeasureTheoreticUnbiasedness

/-! ### Empirical $N$-sample unbiasedness, variance scaling, and second-moment optimality -/

section SampleMeanAndOptimality

variable {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]

/-- **Expectation of the $N$-sample importance sampling estimator** against any proposal law `Q`:
if $N > 0$, each sample $Z_k$ has law $Q$ under $P_0$, and the pointwise estimator is
$Q$-integrable, then $\mathbb{E}_{P_0}[\widehat{\mu}_N(Z)] = \mathbb{E}_Q[\hat{\ell}]$. -/
theorem integral_isSampleMean_eq_integral_isEstimator {Q : Measure Ω} {P₀ : Measure Ω₀}
    {f p q : Ω → ℝ} {N : ℕ} (hN : 0 < N) {Z : Fin N → Ω₀ → Ω}
    (hZ : ∀ k, HasLaw (Z k) Q P₀) (hint : Integrable (isEstimator f p q) Q) :
    ∫ ω, isSampleMean f p q (fun k ↦ Z k ω) ∂P₀ = ∫ x, isEstimator f p q x ∂Q := by
  simp only [isSampleMean_apply]
  rw [integral_const_mul, integral_finsetSum _ (fun k _ ↦ (hZ k).integrable_fun_comp hint)]
  have hterm : ∀ k : Fin N, ∫ ω, isEstimator f p q (Z k ω) ∂P₀ = ∫ x, isEstimator f p q x ∂Q :=
    fun k ↦ (hZ k).integral_comp hint.aestronglyMeasurable
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp [hN0]

/-- **Empirical $N$-sample importance sampling unbiasedness**: for $N > 0$ samples $Z_1, \dots, Z_N$
each distributed according to $Q = q\,\mathrm{d}\mu$ under $P_0$, with target $P = p\,\mathrm{d}\mu$
and support coverage $f(x)p(x) \neq 0 \implies q(x) > 0$ ($\mu$-a.e.),
$\mathbb{E}_{P_0}[\widehat{\mu}_N(Z)] = \int f\,\mathrm{d}P$. -/
theorem integral_isSampleMean_eq {μ : Measure Ω} {P₀ : Measure Ω₀}
    {f p q : Ω → ℝ} {N : ℕ} (hN : 0 < N) {Z : Fin N → Ω₀ → Ω}
    (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hp_nn : 0 ≤ᵐ[μ] p) (hq_nn : 0 ≤ᵐ[μ] q)
    (hsupp : ∀ᵐ x ∂μ, f x * p x ≠ 0 → 0 < q x)
    (hZ : ∀ k, HasLaw (Z k) (μ.withDensity (ENNReal.ofReal ∘ q)) P₀)
    (hint : Integrable (isEstimator f p q) (μ.withDensity (ENNReal.ofReal ∘ q))) :
    ∫ ω, isSampleMean f p q (fun k ↦ Z k ω) ∂P₀ =
      ∫ x, f x ∂(μ.withDensity (ENNReal.ofReal ∘ p)) := by
  rw [integral_isSampleMean_eq_integral_isEstimator hN hZ hint,
    integral_isEstimator_eq hp hq hp_nn hq_nn hsupp]

/-- **Variance scaling of the $N$-sample importance sampling estimator**: for $N > 0$ pairwise
independent samples $Z_1, \dots, Z_N \sim Q$ under $P_0$ with $\hat{\ell} \in L^2(Q)$,
$\mathrm{Var}_{P_0}(\widehat{\mu}_N(Z)) = N^{-1}\,\mathrm{Var}_Q(\hat{\ell})$. -/
theorem variance_isSampleMean_eq {Q : Measure Ω} {P₀ : Measure Ω₀}
    {f p q : Ω → ℝ} {N : ℕ} (hN : 0 < N) {Z : Fin N → Ω₀ → Ω}
    (hZ : ∀ k, HasLaw (Z k) Q P₀)
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P₀)
    (hmem : MemLp (isEstimator f p q) 2 Q) :
    variance (fun ω ↦ isSampleMean f p q (fun k ↦ Z k ω)) P₀ =
      (N : ℝ)⁻¹ * variance (isEstimator f p q) Q := by
  simp only [isSampleMean_apply]
  rw [variance_const_mul]
  have hsum : (fun ω ↦ ∑ k : Fin N, isEstimator f p q (Z k ω)) =
      ∑ k : Fin N, (isEstimator f p q ∘ Z k) := by
    ext ω; simp
  rw [hsum, IndepFun.variance_sum]
  · have hvar : ∀ k : Fin N,
        variance (isEstimator f p q ∘ Z k) P₀ = variance (isEstimator f p q) Q := by
      intro k
      rw [← (hZ k).map_eq, variance_map]
      · rw [(hZ k).map_eq]
        exact hmem.aestronglyMeasurable.aemeasurable
      · exact (hZ k).aemeasurable
    simp_rw [hvar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hN0]
  · intro k _
    exact (hZ k).memLp_comp hmem
  · intro i _ j _ hij
    exact (hindep hij).comp₀ (hZ i).aemeasurable (hZ j).aemeasurable
      ((hZ i).map_eq ▸ hmem.aestronglyMeasurable.aemeasurable)
      ((hZ j).map_eq ▸ hmem.aestronglyMeasurable.aemeasurable)

/-- **Second-moment identity for importance sampling**: under $P = p\,\mathrm{d}\mu$ and
$Q = q\,\mathrm{d}\mu$ with support coverage $f(x)p(x) \neq 0 \implies q(x) > 0$ ($\mu$-a.e.),
$\int (f(x)\,\frac{p(x)}{q(x)})^2\,\mathrm{d}Q(x)
= \int f(x)^2\,\frac{p(x)}{q(x)}\,\mathrm{d}P(x)$. -/
theorem integral_sq_isEstimator_eq {μ : Measure Ω} {f p q : Ω → ℝ}
    (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hp_nn : 0 ≤ᵐ[μ] p) (hq_nn : 0 ≤ᵐ[μ] q)
    (hsupp : ∀ᵐ x ∂μ, f x * p x ≠ 0 → 0 < q x) :
    ∫ x, (isEstimator f p q x) ^ 2 ∂(μ.withDensity (ENNReal.ofReal ∘ q)) =
      ∫ x, (f x) ^ 2 * (p x / q x) ∂(μ.withDensity (ENNReal.ofReal ∘ p)) := by
  rw [show ENNReal.ofReal ∘ q = fun x ↦ ENNReal.ofReal (q x) from rfl,
    show ENNReal.ofReal ∘ p = fun x ↦ ENNReal.ofReal (p x) from rfl,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hq hq_nn,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hp hp_nn]
  refine integral_congr_ae ?_
  filter_upwards [hsupp] with x hx
  simp only [smul_eq_mul, isEstimator_apply, isWeight_apply]
  by_cases hfp : f x * p x = 0
  · rcases mul_eq_zero.mp hfp with hf0 | hp0
    · simp [hf0]
    · simp [hp0]
  · have hq0 : q x ≠ 0 := (hx hfp).ne'
    field_simp [hq0]

/-- **Cauchy--Schwarz second-moment lower bound for importance sampling**: for any probability
proposal $Q = q\,\mathrm{d}\mu$ covering $\mathrm{supp}(fp)$ such that $\hat{\ell} \in L^2(Q)$,
$(\int |f|\,\mathrm{d}P)^2 \le \int \hat{\ell}^2\,\mathrm{d}Q$. -/
theorem sq_integral_abs_le_integral_sq_isEstimator {μ : Measure Ω} {f p q : Ω → ℝ}
    (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hp_nn : 0 ≤ᵐ[μ] p) (hq_nn : 0 ≤ᵐ[μ] q)
    (hsupp : ∀ᵐ x ∂μ, f x * p x ≠ 0 → 0 < q x)
    [IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ q))]
    (hmem : MemLp (isEstimator f p q) 2 (μ.withDensity (ENNReal.ofReal ∘ q))) :
    (∫ x, |f x| ∂(μ.withDensity (ENNReal.ofReal ∘ p))) ^ 2 ≤
      ∫ x, (isEstimator f p q x) ^ 2 ∂(μ.withDensity (ENNReal.ofReal ∘ q)) := by
  let Q := μ.withDensity (ENNReal.ofReal ∘ q)
  have hQ_ac : Q ≪ μ := withDensity_absolutelyContinuous _ _
  have habs_ae : (fun x ↦ |isEstimator f p q x|) =ᵐ[Q]
      isEstimator (fun x ↦ |f x|) p q := by
    filter_upwards [hQ_ac.ae_le hp_nn, hQ_ac.ae_le hq_nn] with x hpx hqx
    simp only [isEstimator_apply, isWeight_apply, abs_mul,
      abs_of_nonneg (div_nonneg hpx hqx)]
  have hsupp_abs : ∀ᵐ x ∂μ, |f x| * p x ≠ 0 → 0 < q x :=
    hsupp.mono fun x hx h ↦ hx (by simpa [abs_eq_zero] using h)
  have hint_abs : ∫ x, |isEstimator f p q x| ∂Q =
      ∫ x, |f x| ∂(μ.withDensity (ENNReal.ofReal ∘ p)) := by
    rw [integral_congr_ae habs_ae]
    exact integral_isEstimator_eq hp hq hp_nn hq_nn hsupp_abs
  have hvar := variance_nonneg (|isEstimator f p q|) Q
  rw [variance_eq_sub hmem.abs] at hvar
  have hsq : ∫ x, (|isEstimator f p q| ^ 2) x ∂Q =
      ∫ x, (isEstimator f p q x) ^ 2 ∂Q := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ sq_abs _)
  change 0 ≤ ∫ x, (|isEstimator f p q| ^ 2) x ∂Q -
      (∫ x, |isEstimator f p q x| ∂Q) ^ 2 at hvar
  rw [hsq, hint_abs] at hvar
  linarith

/-- **Zero-variance optimal importance density**: for a nonnegative integrand $f \ge 0$ ($\mu$-a.e.)
that is $P$-integrable with positive expectation $Z_f = \int f\,\mathrm{d}P > 0$, the proportional
proposal density $q^\star(x) = f(x) p(x) / Z_f$ defines a probability measure
$Q^\star = q^\star\,\mathrm{d}\mu$ under which the importance sampling estimator is $Q^\star$-a.e.
constant equal to $Z_f$ and has exact variance $0$. -/
theorem ae_isEstimator_eq_integral_of_proportional {μ : Measure Ω} {f p : Ω → ℝ}
    (hf : AEMeasurable f μ) (hp : AEMeasurable p μ)
    (hf_nn : 0 ≤ᵐ[μ] f) (hp_nn : 0 ≤ᵐ[μ] p)
    (hpos : 0 < ∫ y, f y ∂(μ.withDensity (ENNReal.ofReal ∘ p))) :
    let Zf := ∫ y, f y ∂(μ.withDensity (ENNReal.ofReal ∘ p))
    let q_star : Ω → ℝ := fun x ↦ f x * p x / Zf
    isEstimator f p q_star =ᵐ[μ.withDensity (ENNReal.ofReal ∘ q_star)] fun _ ↦ Zf := by
  intro Zf q_star
  have hq_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (q_star x)) μ :=
    ((hf.mul hp).div_const Zf).ennreal_ofReal
  change isEstimator f p q_star =ᵐ[μ.withDensity (fun x ↦ ENNReal.ofReal (q_star x))]
    fun _ ↦ Zf
  rw [Filter.EventuallyEq, ae_withDensity_iff' hq_meas]
  filter_upwards [hf_nn, hp_nn] with x _ _ hq_ne
  have hq_pos : 0 < q_star x := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hq_ne)
  have hfp_ne : f x * p x ≠ 0 := by
    intro h0
    simp [q_star, h0] at hq_pos
  have hf_ne : f x ≠ 0 := left_ne_zero_of_mul hfp_ne
  have hp_ne : p x ≠ 0 := right_ne_zero_of_mul hfp_ne
  have hZ_ne : Zf ≠ 0 := hpos.ne'
  simp only [isEstimator_apply, isWeight_apply, q_star]
  field_simp [hf_ne, hp_ne, hZ_ne]

/-- The optimal importance density $q^\star(x) = f(x) p(x) / \int f\,\mathrm{d}P$ defines a
probability measure. -/
theorem isProbabilityMeasure_optimalProposal {μ : Measure Ω} {f p : Ω → ℝ}
    (hp : AEMeasurable p μ) (hf_nn : 0 ≤ᵐ[μ] f) (hp_nn : 0 ≤ᵐ[μ] p)
    (_hf_int : Integrable f (μ.withDensity (ENNReal.ofReal ∘ p)))
    (hpos : 0 < ∫ y, f y ∂(μ.withDensity (ENNReal.ofReal ∘ p))) :
    let Zf := ∫ y, f y ∂(μ.withDensity (ENNReal.ofReal ∘ p))
    let q_star : Ω → ℝ := fun x ↦ f x * p x / Zf
    IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ q_star)) := by
  intro Zf q_star
  have hq_nn : 0 ≤ᵐ[μ] q_star := by
    filter_upwards [hf_nn, hp_nn] with x hfx hpx
    exact div_nonneg (mul_nonneg hfx hpx) hpos.le
  have hq_one : ∫ x, q_star x ∂μ = 1 := by
    have hZ_eq : Zf = ∫ x, f x * p x ∂μ := by
      change ∫ y, f y ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (p x))) = _
      rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hp hp_nn]
      simp [smul_eq_mul, mul_comm]
    simp only [q_star, integral_div, ← hZ_eq]
    exact div_self hpos.ne'
  exact TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal hq_nn hq_one

/-- **Exact zero variance at the optimal importance density**: when $q^\star(x) = f(x) p(x) / Z_f$
with $f \ge 0$ ($\mu$-a.e.), $f$ $P$-integrable, and $Z_f = \int f\,\mathrm{d}P > 0$, the
importance sampling estimator has variance $0$ under $Q^\star = q^\star\,\mathrm{d}\mu$. -/
theorem variance_isEstimator_eq_zero_of_proportional {μ : Measure Ω} {f p : Ω → ℝ}
    (hf : AEMeasurable f μ) (hp : AEMeasurable p μ)
    (hf_nn : 0 ≤ᵐ[μ] f) (hp_nn : 0 ≤ᵐ[μ] p)
    (hf_int : Integrable f (μ.withDensity (ENNReal.ofReal ∘ p)))
    (hpos : 0 < ∫ y, f y ∂(μ.withDensity (ENNReal.ofReal ∘ p))) :
    let Zf := ∫ y, f y ∂(μ.withDensity (ENNReal.ofReal ∘ p))
    let q_star : Ω → ℝ := fun x ↦ f x * p x / Zf
    variance (isEstimator f p q_star) (μ.withDensity (ENNReal.ofReal ∘ q_star)) = 0 := by
  intro Zf q_star
  have : IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ q_star)) :=
    isProbabilityMeasure_optimalProposal hp hf_nn hp_nn hf_int hpos
  rw [variance_congr (ae_isEstimator_eq_integral_of_proportional hf hp hf_nn hp_nn hpos),
    variance_eq_integral aemeasurable_const]
  simp

end SampleMeanAndOptimality

/-! ### Cross-Entropy Method: KL minimization and weighted log-likelihood equivalence -/

section CrossEntropyKL

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Absolute continuity between two reference-density measures under support coverage
$r(x) \neq 0 \implies q(x) > 0$ ($\mu$-a.e.). -/
theorem withDensity_ofReal_absolutelyContinuous {μ : Measure Ω} {r q : Ω → ℝ}
    (hr : AEMeasurable r μ) (hq : AEMeasurable q μ)
    (hsupp : ∀ᵐ x ∂μ, r x ≠ 0 → 0 < q x) :
    μ.withDensity (ENNReal.ofReal ∘ r) ≪ μ.withDensity (ENNReal.ofReal ∘ q) := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hQs ↦ ?_
  change (μ.withDensity fun x ↦ ENNReal.ofReal (q x)) s = 0 at hQs
  rw [withDensity_apply_eq_zero' hq.ennreal_ofReal] at hQs
  change (μ.withDensity fun x ↦ ENNReal.ofReal (r x)) s = 0
  rw [withDensity_apply_eq_zero' hr.ennreal_ofReal]
  refine measure_mono_null ?_ (measure_union_null hQs (ae_iff.mp hsupp))
  intro x ⟨hrx, hxs⟩
  by_cases hq0 : ENNReal.ofReal (q x) = 0
  · right
    intro hcov
    have hr0 : r x ≠ 0 := by
      intro h0
      simp [h0] at hrx
    exact (ENNReal.ofReal_pos.mpr (hcov hr0)).ne' hq0
  · left
    exact ⟨hq0, hxs⟩

/-- Exact Radon--Nikodym derivative between two density measures $R = r\,\mathrm{d}\mu$ and
$Q = q\,\mathrm{d}\mu$ when $R \ll Q$: on the support of $R$,
$\frac{\mathrm{d}R}{\mathrm{d}Q}(x) = \mathrm{ofReal}(r(x)/q(x))$ ($R$-a.e.). -/
theorem rnDeriv_withDensity_ofReal_ae {μ : Measure Ω} {r q : Ω → ℝ}
    [IsFiniteMeasure (μ.withDensity (ENNReal.ofReal ∘ q))]
    (hr : AEMeasurable r μ) (hq : AEMeasurable q μ)
    (hr_nn : 0 ≤ᵐ[μ] r) (hq_nn : 0 ≤ᵐ[μ] q)
    (hsupp : ∀ᵐ x ∂μ, r x ≠ 0 → 0 < q x) :
    (μ.withDensity (ENNReal.ofReal ∘ r)).rnDeriv (μ.withDensity (ENNReal.ofReal ∘ q)) =ᵐ[
      μ.withDensity (ENNReal.ofReal ∘ r)] fun x ↦ ENNReal.ofReal (r x / q x) := by
  let R := μ.withDensity (ENNReal.ofReal ∘ r)
  let Q := μ.withDensity (ENNReal.ofReal ∘ q)
  have hRQ : R ≪ Q := withDensity_ofReal_absolutelyContinuous hr hq hsupp
  have h_eq_Q : R.rnDeriv Q =ᵐ[Q] fun x ↦ ENNReal.ofReal (r x / q x) := by
    refine (Measure.eq_rnDeriv₀ ?_ Measure.MutuallySingular.zero_left ?_).symm
    · exact (hr.div hq).ennreal_ofReal.mono_ac (withDensity_absolutelyContinuous _ _)
    · rw [zero_add]
      ext1 s hs
      rw [withDensity_apply _ hs, withDensity_apply _ hs]
      change ∫⁻ x in s, ENNReal.ofReal (r x) ∂μ =
        ∫⁻ x in s, ENNReal.ofReal (r x / q x) ∂(μ.withDensity fun x ↦ ENNReal.ofReal (q x))
      rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ
        hq.ennreal_ofReal.restrict _ hs (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hr_nn, hq_nn, hsupp] with x hrx hqx hcov
      simp only [Pi.mul_apply]
      by_cases hr0 : r x = 0
      · simp [hr0]
      · have hqp : 0 < q x := hcov hr0
        rw [← ENNReal.ofReal_mul hqx, mul_div_cancel₀ _ hqp.ne']
  exact hRQ.ae_eq h_eq_Q

/-- Log-likelihood ratio between two density measures $R = r\,\mathrm{d}\mu$ and
$Q = q\,\mathrm{d}\mu$: $\mathrm{llr}(R, Q)(x) = \log r(x) - \log q(x)$ ($R$-a.e.). -/
theorem llr_withDensity_ofReal_ae {μ : Measure Ω} {r q : Ω → ℝ}
    [IsFiniteMeasure (μ.withDensity (ENNReal.ofReal ∘ q))]
    (hr : AEMeasurable r μ) (hq : AEMeasurable q μ)
    (hr_nn : 0 ≤ᵐ[μ] r) (hq_nn : 0 ≤ᵐ[μ] q)
    (hsupp : ∀ᵐ x ∂μ, r x ≠ 0 → 0 < q x) :
    llr (μ.withDensity (ENNReal.ofReal ∘ r)) (μ.withDensity (ENNReal.ofReal ∘ q)) =ᵐ[
      μ.withDensity (ENNReal.ofReal ∘ r)] fun x ↦ Real.log (r x) - Real.log (q x) := by
  let R := μ.withDensity (ENNReal.ofReal ∘ r)
  let Q := μ.withDensity (ENNReal.ofReal ∘ q)
  have hR_pos : ∀ᵐ x ∂R, 0 < r x := by
    change ∀ᵐ x ∂μ.withDensity (fun x ↦ ENNReal.ofReal (r x)), 0 < r x
    rw [ae_withDensity_iff' hr.ennreal_ofReal]
    exact ae_of_all _ fun x hx ↦ ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hx)
  have hR_ac : R ≪ μ := withDensity_absolutelyContinuous _ _
  filter_upwards [rnDeriv_withDensity_ofReal_ae hr hq hr_nn hq_nn hsupp,
    hR_pos, hR_ac.ae_le hsupp] with x hrn hrx hcov
  have hqx : 0 < q x := hcov hrx.ne'
  rw [llr, hrn, ENNReal.toReal_ofReal (div_nonneg hrx.le hqx.le),
    Real.log_div hrx.ne' hqx.ne']

/-- **Cross-Entropy KL-to-Weighted-Log-Likelihood Identity**:
Let $P = p\,\mathrm{d}\mu$ and $Q = q\,\mathrm{d}\mu$ with $Q$ a probability measure, let
$f \ge 0$ have positive expectation $Z_f = \int f\,\mathrm{d}P > 0$, and let
$P^\star = \frac{f}{Z_f}\,\mathrm{d}P = \frac{f p}{Z_f}\,\mathrm{d}\mu$ be the optimal
zero-variance target probability measure. Under support coverage
$f(x) p(x) \neq 0 \implies q(x) > 0$ ($\mu$-a.e.) and integrability of $\log(f p / Z_f)$
and $\log q$ under $P^\star$,
\[
  D_{\mathrm{KL}}(P^\star \| Q)
  = \int \log\!\left(\frac{f(x) p(x)}{Z_f}\right) \mathrm{d}P^\star(x)
    - \frac{1}{Z_f} \int f(x) \log q(x)\,\mathrm{d}P(x).
\]
In particular, the first term does not depend on the proposal density $q$. -/
theorem ceKlDiv_eq_sub_weightedLogLikelihood {μ : Measure Ω} {f p q : Ω → ℝ}
    (hf : AEMeasurable f μ) (hp : AEMeasurable p μ) (hq : AEMeasurable q μ)
    (hf_nn : 0 ≤ᵐ[μ] f) (hp_nn : 0 ≤ᵐ[μ] p) (hq_nn : 0 ≤ᵐ[μ] q)
    (hf_int : Integrable f (μ.withDensity (ENNReal.ofReal ∘ p)))
    (hpos : 0 < ∫ y, f y ∂(μ.withDensity (ENNReal.ofReal ∘ p)))
    [IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ q))]
    (hsupp : ∀ᵐ x ∂μ, f x * p x ≠ 0 → 0 < q x)
    (hlog_star : Integrable
      (fun x ↦ Real.log (f x * p x / ∫ y, f y ∂(μ.withDensity (ENNReal.ofReal ∘ p))))
      (μ.withDensity (ENNReal.ofReal ∘
        fun x ↦ f x * p x / ∫ y, f y ∂(μ.withDensity (ENNReal.ofReal ∘ p)))))
    (hlog_q : Integrable (fun x ↦ f x * Real.log (q x))
      (μ.withDensity (ENNReal.ofReal ∘ p))) :
    let P := μ.withDensity (ENNReal.ofReal ∘ p)
    let Zf := ∫ y, f y ∂P
    let r_star : Ω → ℝ := fun x ↦ f x * p x / Zf
    let P_star := μ.withDensity (ENNReal.ofReal ∘ r_star)
    let Q := μ.withDensity (ENNReal.ofReal ∘ q)
    (InformationTheory.klDiv P_star Q).toReal =
      (∫ x, Real.log (r_star x) ∂P_star) - Zf⁻¹ * ∫ x, f x * Real.log (q x) ∂P := by
  intro P Zf r_star P_star Q
  have hP_star_prob : IsProbabilityMeasure P_star :=
    isProbabilityMeasure_optimalProposal hp hf_nn hp_nn hf_int hpos
  have hr_meas : AEMeasurable r_star μ := (hf.mul hp).div_const Zf
  have hr_nn : 0 ≤ᵐ[μ] r_star := by
    filter_upwards [hf_nn, hp_nn] with x hfx hpx
    exact div_nonneg (mul_nonneg hfx hpx) hpos.le
  have hr_supp : ∀ᵐ x ∂μ, r_star x ≠ 0 → 0 < q x := by
    filter_upwards [hsupp] with x hx hr0
    refine hx ?_
    intro hfp
    exact hr0 (by simp [r_star, hfp])
  have hAC : P_star ≪ Q := withDensity_ofReal_absolutelyContinuous hr_meas hq hr_supp
  have hlog_q_star : Integrable (fun x ↦ Real.log (q x)) P_star := by
    change Integrable (fun x ↦ Real.log (q x))
      (μ.withDensity fun x ↦ ENNReal.ofReal (r_star x))
    rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hr_meas hr_nn]
    have hlog_q_μ : Integrable (fun x ↦ p x • (f x * Real.log (q x))) μ := by
      change Integrable (fun x ↦ f x * Real.log (q x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (p x)) at hlog_q
      rwa [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hp hp_nn] at hlog_q
    have hscaled : Integrable (fun x ↦ Zf⁻¹ * (p x • (f x * Real.log (q x)))) μ :=
      hlog_q_μ.const_mul Zf⁻¹
    refine hscaled.congr (ae_of_all _ fun x ↦ ?_)
    simp only [r_star, smul_eq_mul]
    ring
  have hllr_ae : llr P_star Q =ᵐ[P_star] fun x ↦ Real.log (r_star x) - Real.log (q x) :=
    llr_withDensity_ofReal_ae hr_meas hq hr_nn hq_nn hr_supp
  have hint_logq : ∫ x, Real.log (q x) ∂P_star = Zf⁻¹ * ∫ x, f x * Real.log (q x) ∂P := by
    change ∫ x, Real.log (q x) ∂(μ.withDensity fun x ↦ ENNReal.ofReal (r_star x)) =
      Zf⁻¹ * ∫ x, f x * Real.log (q x) ∂(μ.withDensity fun x ↦ ENNReal.ofReal (p x))
    rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hr_meas hr_nn,
      TauCeti.MeasureTheory.integral_withDensity_ofReal hp hp_nn, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [r_star, smul_eq_mul]
    ring
  rw [InformationTheory.toReal_klDiv_of_measure_eq hAC (by simp),
    integral_congr_ae hllr_ae, integral_sub hlog_star hlog_q_star, hint_logq]

/-- **Cross-Entropy Equivalence Theorem (KL minimization $\iff$ weighted log-likelihood
maximization)**: under the optimal zero-variance target $P^\star = (f p / Z_f)\,\mathrm{d}\mu$ and
any two probability proposal densities $q_1, q_2$ covering $\mathrm{supp}(fp)$,
\[
  D_{\mathrm{KL}}(P^\star \| Q_{q_1}) \le D_{\mathrm{KL}}(P^\star \| Q_{q_2})
  \iff \int f(x) \log q_2(x)\,\mathrm{d}P(x) \le \int f(x) \log q_1(x)\,\mathrm{d}P(x).
\] -/
theorem ce_klDiv_le_iff_weightedLogLikelihood_ge {μ : Measure Ω} {f p q₁ q₂ : Ω → ℝ}
    (hf : AEMeasurable f μ) (hp : AEMeasurable p μ)
    (hq₁ : AEMeasurable q₁ μ) (hq₂ : AEMeasurable q₂ μ)
    (hf_nn : 0 ≤ᵐ[μ] f) (hp_nn : 0 ≤ᵐ[μ] p)
    (hq₁_nn : 0 ≤ᵐ[μ] q₁) (hq₂_nn : 0 ≤ᵐ[μ] q₂)
    (hf_int : Integrable f (μ.withDensity (ENNReal.ofReal ∘ p)))
    (hpos : 0 < ∫ y, f y ∂(μ.withDensity (ENNReal.ofReal ∘ p)))
    [IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ q₁))]
    [IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ q₂))]
    (hsupp₁ : ∀ᵐ x ∂μ, f x * p x ≠ 0 → 0 < q₁ x)
    (hsupp₂ : ∀ᵐ x ∂μ, f x * p x ≠ 0 → 0 < q₂ x)
    (hlog_star : Integrable
      (fun x ↦ Real.log (f x * p x / ∫ y, f y ∂(μ.withDensity (ENNReal.ofReal ∘ p))))
      (μ.withDensity (ENNReal.ofReal ∘
        fun x ↦ f x * p x / ∫ y, f y ∂(μ.withDensity (ENNReal.ofReal ∘ p)))))
    (hlog₁ : Integrable (fun x ↦ f x * Real.log (q₁ x))
      (μ.withDensity (ENNReal.ofReal ∘ p)))
    (hlog₂ : Integrable (fun x ↦ f x * Real.log (q₂ x))
      (μ.withDensity (ENNReal.ofReal ∘ p))) :
    let P := μ.withDensity (ENNReal.ofReal ∘ p)
    let Zf := ∫ y, f y ∂P
    let P_star := μ.withDensity (ENNReal.ofReal ∘ fun x ↦ f x * p x / Zf)
    InformationTheory.klDiv P_star (μ.withDensity (ENNReal.ofReal ∘ q₁)) ≤
        InformationTheory.klDiv P_star (μ.withDensity (ENNReal.ofReal ∘ q₂)) ↔
      ∫ x, f x * Real.log (q₂ x) ∂P ≤ ∫ x, f x * Real.log (q₁ x) ∂P := by
  intro P Zf P_star
  let r_star : Ω → ℝ := fun x ↦ f x * p x / Zf
  have hP_star_prob : IsProbabilityMeasure P_star :=
    isProbabilityMeasure_optimalProposal hp hf_nn hp_nn hf_int hpos
  have hr_meas : AEMeasurable r_star μ := (hf.mul hp).div_const Zf
  have hr_nn : 0 ≤ᵐ[μ] r_star := by
    filter_upwards [hf_nn, hp_nn] with x hfx hpx
    exact div_nonneg (mul_nonneg hfx hpx) hpos.le
  have hne_top : ∀ {q : Ω → ℝ}, AEMeasurable q μ → 0 ≤ᵐ[μ] q →
      (∀ᵐ x ∂μ, f x * p x ≠ 0 → 0 < q x) →
      Integrable (fun x ↦ f x * Real.log (q x)) P →
      IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ q)) →
      InformationTheory.klDiv P_star (μ.withDensity (ENNReal.ofReal ∘ q)) ≠ ⊤ := by
    intro q hq hq_nn hsupp hlog_q _
    have hr_supp : ∀ᵐ x ∂μ, r_star x ≠ 0 → 0 < q x := by
      filter_upwards [hsupp] with x hx hr0
      exact hx fun hfp ↦ hr0 (by simp [r_star, hfp])
    have hAC : P_star ≪ μ.withDensity (ENNReal.ofReal ∘ q) :=
      withDensity_ofReal_absolutelyContinuous hr_meas hq hr_supp
    have hlog_q_star : Integrable (fun x ↦ Real.log (q x)) P_star := by
      change Integrable (fun x ↦ Real.log (q x))
        (μ.withDensity fun x ↦ ENNReal.ofReal (r_star x))
      rw [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hr_meas hr_nn]
      have hlog_q_μ : Integrable (fun x ↦ p x • (f x * Real.log (q x))) μ := by
        change Integrable (fun x ↦ f x * Real.log (q x))
          (μ.withDensity fun x ↦ ENNReal.ofReal (p x)) at hlog_q
        rwa [TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hp hp_nn] at hlog_q
      refine (hlog_q_μ.const_mul Zf⁻¹).congr (ae_of_all _ fun x ↦ ?_)
      simp only [r_star, smul_eq_mul]
      ring
    refine InformationTheory.klDiv_ne_top hAC ?_
    rw [integrable_congr (llr_withDensity_ofReal_ae hr_meas hq hr_nn hq_nn hr_supp)]
    exact hlog_star.sub hlog_q_star
  have h1_top : InformationTheory.klDiv P_star (μ.withDensity (ENNReal.ofReal ∘ q₁)) ≠ ⊤ :=
    hne_top hq₁ hq₁_nn hsupp₁ hlog₁ ‹_›
  have h2_top : InformationTheory.klDiv P_star (μ.withDensity (ENNReal.ofReal ∘ q₂)) ≠ ⊤ :=
    hne_top hq₂ hq₂_nn hsupp₂ hlog₂ ‹_›
  rw [← ENNReal.toReal_le_toReal h1_top h2_top,
    ceKlDiv_eq_sub_weightedLogLikelihood hf hp hq₁ hf_nn hp_nn hq₁_nn hf_int hpos
      hsupp₁ hlog_star hlog₁,
    ceKlDiv_eq_sub_weightedLogLikelihood hf hp hq₂ hf_nn hp_nn hq₂_nn hf_int hpos
      hsupp₂ hlog_star hlog₂]
  have hinv_pos : 0 < Zf⁻¹ := inv_pos.mpr hpos
  constructor
  · intro h
    have hmul : Zf⁻¹ * ∫ x, f x * Real.log (q₂ x) ∂P ≤
        Zf⁻¹ * ∫ x, f x * Real.log (q₁ x) ∂P := by linarith
    exact le_of_mul_le_mul_left hmul hinv_pos
  · intro h
    have hmul : Zf⁻¹ * ∫ x, f x * Real.log (q₂ x) ∂P ≤
        Zf⁻¹ * ∫ x, f x * Real.log (q₁ x) ∂P :=
      mul_le_mul_of_nonneg_left h hinv_pos.le
    linarith

/-- Identification of the conditional probability measure $P[\cdot \mid A]$ on a positive-measure
event $A$ with the optimal indicator-tilted density measure
$\frac{\mathbf{1}_A p}{P_{\mathbb{R}}(A)}\,\mathrm{d}\mu$. -/
theorem cond_withDensity_ofReal_eq_optimalProposal {μ : Measure Ω} {p : Ω → ℝ}
    [IsFiniteMeasure (μ.withDensity (ENNReal.ofReal ∘ p))]
    (hp_nn : 0 ≤ᵐ[μ] p)
    {A : Set Ω} (hA : MeasurableSet A)
    (hA_pos : 0 < (μ.withDensity (ENNReal.ofReal ∘ p)).real A) :
    let P := μ.withDensity (ENNReal.ofReal ∘ p)
    P[|A] = μ.withDensity (ENNReal.ofReal ∘
      fun x ↦ A.indicator 1 x * p x / ∫ y, A.indicator 1 y ∂P) := by
  intro P
  have hZ : ∫ y, A.indicator (1 : Ω → ℝ) y ∂P = P.real A := by
    rw [integral_indicator_one hA]
  ext1 s hs
  rw [ProbabilityTheory.cond, smul_apply, Measure.restrict_apply hs, smul_eq_mul,
    withDensity_apply _ hs]
  have hPA_ne_top : P A ≠ ⊤ := measure_ne_top P A
  have hPA_ne_zero : P A ≠ 0 := by
    intro h0
    have : P.real A = 0 := by rw [measureReal_def, h0, ENNReal.toReal_zero]
    linarith
  change (P A)⁻¹ * (μ.withDensity fun x ↦ ENNReal.ofReal (p x)) (s ∩ A) =
    ∫⁻ x in s, ENNReal.ofReal (A.indicator 1 x * p x / ∫ y, A.indicator 1 y ∂P) ∂μ
  rw [withDensity_apply _ (hs.inter hA), Set.inter_comm, ← Measure.restrict_restrict hA,
    ← lintegral_indicator hA,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hPA_ne_zero)]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hp_nn] with x hpx
  rw [hZ]
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx, Pi.one_apply, one_mul, div_eq_inv_mul]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hA_pos.le),
      ENNReal.ofReal_inv_of_pos hA_pos, measureReal_def,
      ENNReal.ofReal_toReal hPA_ne_top]
  · simp [Set.indicator_of_notMem hx]

/-- **Rare-Event Conditional Cross-Entropy Equivalence**: for a measurable rare event $A$ with
$P_{\mathbb{R}}(A) > 0$, minimizing $D_{\mathrm{KL}}(P[\cdot \mid A] \| Q_q)$ over probability
proposals $Q_q = q\,\mathrm{d}\mu$ covering $A \cap \{p > 0\}$ is equivalent to maximizing the
event-restricted expected log-likelihood $\int_A \log q(x)\,\mathrm{d}P(x)$. -/
theorem ce_klDiv_cond_le_iff_setIntegral_log_ge {μ : Measure Ω} {p q₁ q₂ : Ω → ℝ}
    [IsFiniteMeasure (μ.withDensity (ENNReal.ofReal ∘ p))]
    (hp : AEMeasurable p μ) (hq₁ : AEMeasurable q₁ μ) (hq₂ : AEMeasurable q₂ μ)
    (hp_nn : 0 ≤ᵐ[μ] p) (hq₁_nn : 0 ≤ᵐ[μ] q₁) (hq₂_nn : 0 ≤ᵐ[μ] q₂)
    {A : Set Ω} (hA : MeasurableSet A)
    (hA_pos : 0 < (μ.withDensity (ENNReal.ofReal ∘ p)).real A)
    [IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ q₁))]
    [IsProbabilityMeasure (μ.withDensity (ENNReal.ofReal ∘ q₂))]
    (hsupp₁ : ∀ᵐ x ∂μ, x ∈ A → p x ≠ 0 → 0 < q₁ x)
    (hsupp₂ : ∀ᵐ x ∂μ, x ∈ A → p x ≠ 0 → 0 < q₂ x)
    (hlog_star : Integrable
      (fun x ↦ Real.log (A.indicator 1 x * p x /
        (μ.withDensity (ENNReal.ofReal ∘ p)).real A))
      ((μ.withDensity (ENNReal.ofReal ∘ p))[|A]))
    (hlog₁ : IntegrableOn (fun x ↦ Real.log (q₁ x)) A (μ.withDensity (ENNReal.ofReal ∘ p)))
    (hlog₂ : IntegrableOn (fun x ↦ Real.log (q₂ x)) A (μ.withDensity (ENNReal.ofReal ∘ p))) :
    let P := μ.withDensity (ENNReal.ofReal ∘ p)
    InformationTheory.klDiv P[|A] (μ.withDensity (ENNReal.ofReal ∘ q₁)) ≤
        InformationTheory.klDiv P[|A] (μ.withDensity (ENNReal.ofReal ∘ q₂)) ↔
      ∫ x in A, Real.log (q₂ x) ∂P ≤ ∫ x in A, Real.log (q₁ x) ∂P := by
  intro P
  have hZ : ∫ y, A.indicator (1 : Ω → ℝ) y ∂P = P.real A := integral_indicator_one hA
  have hcond : P[|A] = μ.withDensity (ENNReal.ofReal ∘
      fun x ↦ A.indicator 1 x * p x / ∫ y, A.indicator 1 y ∂P) :=
    cond_withDensity_ofReal_eq_optimalProposal hp_nn hA hA_pos
  have hf_meas : AEMeasurable (A.indicator (1 : Ω → ℝ)) μ :=
    (measurable_const.indicator hA).aemeasurable
  have hf_nn : 0 ≤ᵐ[μ] A.indicator (1 : Ω → ℝ) :=
    ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hf_int : Integrable (A.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hA
  have hpos : 0 < ∫ y, A.indicator (1 : Ω → ℝ) y ∂P := by rwa [hZ]
  have hsupp₁' : ∀ᵐ x ∂μ, A.indicator (1 : Ω → ℝ) x * p x ≠ 0 → 0 < q₁ x := by
    filter_upwards [hsupp₁] with x hx hne
    by_cases hxA : x ∈ A
    · exact hx hxA (right_ne_zero_of_mul hne)
    · simp [Set.indicator_of_notMem hxA] at hne
  have hsupp₂' : ∀ᵐ x ∂μ, A.indicator (1 : Ω → ℝ) x * p x ≠ 0 → 0 < q₂ x := by
    filter_upwards [hsupp₂] with x hx hne
    by_cases hxA : x ∈ A
    · exact hx hxA (right_ne_zero_of_mul hne)
    · simp [Set.indicator_of_notMem hxA] at hne
  have hmul_ind : ∀ (q : Ω → ℝ),
      (fun x ↦ A.indicator (1 : Ω → ℝ) x * Real.log (q x)) =
        A.indicator (fun x ↦ Real.log (q x)) := by
    intro q; ext x; by_cases hx : x ∈ A <;> simp [hx]
  have hlog₁' : Integrable (fun x ↦ A.indicator (1 : Ω → ℝ) x * Real.log (q₁ x)) P := by
    rw [hmul_ind]; exact (integrable_indicator_iff hA).mpr hlog₁
  have hlog₂' : Integrable (fun x ↦ A.indicator (1 : Ω → ℝ) x * Real.log (q₂ x)) P := by
    rw [hmul_ind]; exact (integrable_indicator_iff hA).mpr hlog₂
  have hlog_star' : Integrable
      (fun x ↦ Real.log (A.indicator 1 x * p x / ∫ y, A.indicator 1 y ∂P))
      (μ.withDensity (ENNReal.ofReal ∘
        fun x ↦ A.indicator 1 x * p x / ∫ y, A.indicator 1 y ∂P)) := by
    rw [← hcond, hZ]; exact hlog_star
  have hiff := ce_klDiv_le_iff_weightedLogLikelihood_ge hf_meas hp hq₁ hq₂ hf_nn hp_nn
    hq₁_nn hq₂_nn hf_int hpos hsupp₁' hsupp₂' hlog_star' hlog₁' hlog₂'
  dsimp only at hiff
  rw [hcond, hiff]
  simp_rw [hmul_ind, integral_indicator hA]
  rfl

end CrossEntropyKL

/-! ### Empirical elite-set weighted MLE and closed-form Cross-Entropy updates -/

section CrossEntropyEmpiricalMLE

variable {ι α : Type*}

/-- The *empirical elite-set weighted log-likelihood*
$\widehat{\mathcal{L}}(E, w, \log q) = \sum_{k \in E} w_k \log q_k$. -/
def ceEmpiricalLogLik (E : Finset ι) (w : ι → ℝ) (logQ : ι → ℝ) : ℝ :=
  ∑ k ∈ E, w k * logQ k

/-- Definitional expansion of `ProbabilityTheory.ceEmpiricalLogLik`. -/
theorem ceEmpiricalLogLik_def (E : Finset ι) (w : ι → ℝ) (logQ : ι → ℝ) :
    ceEmpiricalLogLik E w logQ = ∑ k ∈ E, w k * logQ k := rfl

/-- Evaluation formula for `ProbabilityTheory.ceEmpiricalLogLik`. -/
@[simp, grind =]
theorem ceEmpiricalLogLik_apply (E : Finset ι) (w : ι → ℝ) (logQ : ι → ℝ) :
    ceEmpiricalLogLik E w logQ = ∑ k ∈ E, w k * logQ k := rfl

/-- Over an empty elite set, the empirical weighted log-likelihood is $0$. -/
@[simp, grind =]
theorem ceEmpiricalLogLik_empty (w : ι → ℝ) (logQ : ι → ℝ) :
    ceEmpiricalLogLik (∅ : Finset ι) w logQ = 0 := by
  simp [ceEmpiricalLogLik]

/-- Additivity of `ceEmpiricalLogLik` in the log-density term (useful for product families). -/
theorem ceEmpiricalLogLik_add (E : Finset ι) (w logQ₁ logQ₂ : ι → ℝ) :
    ceEmpiricalLogLik E w (fun k ↦ logQ₁ k + logQ₂ k) =
      ceEmpiricalLogLik E w logQ₁ + ceEmpiricalLogLik E w logQ₂ := by
  simp only [ceEmpiricalLogLik_apply, mul_add, Finset.sum_add_distrib]

/-- The *closed-form categorical Cross-Entropy MLE* probability vector
$\varphi^\star(a) = \frac{\sum_{k \in E,\, c(k) = a} w_k}{\sum_{k \in E} w_k}$. -/
noncomputable def ceCategoricalOpt [DecidableEq α] (E : Finset ι) (w : ι → ℝ) (c : ι → α)
    (a : α) : ℝ :=
  (∑ k ∈ E with c k = a, w k) / (∑ k ∈ E, w k)

/-- Definitional expansion of `ProbabilityTheory.ceCategoricalOpt`. -/
@[simp, grind =]
theorem ceCategoricalOpt_apply [DecidableEq α] (E : Finset ι) (w : ι → ℝ) (c : ι → α) (a : α) :
    ceCategoricalOpt E w c a = (∑ k ∈ E with c k = a, w k) / (∑ k ∈ E, w k) := rfl

/-- Nonnegativity of the optimal categorical Cross-Entropy probabilities. -/
theorem ceCategoricalOpt_nonneg [DecidableEq α] {E : Finset ι} {w : ι → ℝ} {c : ι → α}
    (hw : ∀ k ∈ E, 0 ≤ w k) (a : α) : 0 ≤ ceCategoricalOpt E w c a :=
  div_nonneg (Finset.sum_nonneg fun k hk ↦ hw k (Finset.mem_filter.mp hk).1)
    (Finset.sum_nonneg hw)

/-- Normalization $\sum_{a \in \alpha} \varphi^\star(a) = 1$ of the optimal categorical
Cross-Entropy distribution. -/
theorem sum_ceCategoricalOpt_eq_one [Fintype α] [DecidableEq α] {E : Finset ι} {w : ι → ℝ}
    {c : ι → α} (hW : 0 < ∑ k ∈ E, w k) :
    ∑ a : α, ceCategoricalOpt E w c a = 1 := by
  simp only [ceCategoricalOpt_apply, ← Finset.sum_div]
  have hpart : ∑ a : α, ∑ k ∈ E with c k = a, w k = ∑ k ∈ E, w k := by
    simpa [Finset.filter_eq'] using
      (Finset.sum_fiberwise_of_maps_to (s := E) (t := (Finset.univ : Finset α))
        (g := c) (fun _ _ ↦ Finset.mem_univ _) w)
  rw [hpart, div_self hW.ne']

/-- **Categorical Cross-Entropy Weighted MLE Optimality**:
Among all probability distributions $\varphi$ on a finite category space $\alpha$ that are positive
on every elite category carrying positive weight, the closed-form weighted empirical frequencies
$\varphi^\star(a) = (\sum_{k \in E,\, c(k) = a} w_k) / (\sum_{k \in E} w_k)$ uniquely maximize the
weighted log-likelihood $\sum_{k \in E} w_k \log \varphi(c(k))$. -/
theorem ce_categorical_mle_le [Fintype α] [DecidableEq α] {E : Finset ι} {w : ι → ℝ} {c : ι → α}
    (hw : ∀ k ∈ E, 0 ≤ w k) (hW : 0 < ∑ k ∈ E, w k)
    {φ : α → ℝ} (hφ_nn : ∀ a, 0 ≤ φ a) (hφ_sum : ∑ a : α, φ a = 1)
    (hφ_pos : ∀ k ∈ E, w k ≠ 0 → 0 < φ (c k)) :
    ceEmpiricalLogLik E w (fun k ↦ Real.log (φ (c k))) ≤
      ceEmpiricalLogLik E w (fun k ↦ Real.log (ceCategoricalOpt E w c (c k))) := by
  let W := ∑ k ∈ E, w k
  let Wa : α → ℝ := fun a ↦ ∑ k ∈ E with c k = a, w k
  have hWa_nn : ∀ a, 0 ≤ Wa a := fun a ↦
    Finset.sum_nonneg fun k hk ↦ hw k (Finset.mem_filter.mp hk).1
  have hWa_sum : ∑ a : α, Wa a = W := by
    simpa [Wa, W] using
      (Finset.sum_fiberwise_of_maps_to (s := E) (t := (Finset.univ : Finset α))
        (g := c) (fun _ _ ↦ Finset.mem_univ _) w)
  have hgroup : ∀ (g : α → ℝ),
      ∑ k ∈ E, w k * g (c k) = ∑ a : α, Wa a * g a := by
    intro g
    calc ∑ k ∈ E, w k * g (c k)
        = ∑ a : α, ∑ k ∈ E with c k = a, w k * g (c k) := by
          symm
          exact Finset.sum_fiberwise_of_maps_to (s := E) (t := (Finset.univ : Finset α))
            (g := c) (fun _ _ ↦ Finset.mem_univ _) (fun k ↦ w k * g (c k))
      _ = ∑ a : α, ∑ k ∈ E with c k = a, w k * g a := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          rw [(Finset.mem_filter.mp hk).2]
      _ = ∑ a : α, Wa a * g a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_mul]
  have hφ_pos_of_Wa : ∀ a, 0 < Wa a → 0 < φ a := by
    intro a hpos
    by_contra hnot
    have hzero : Wa a = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkE : k ∈ E := (Finset.mem_filter.mp hk).1
      have hck : c k = a := (Finset.mem_filter.mp hk).2
      by_contra hwk
      exact hnot (hck ▸ hφ_pos k hkE hwk)
    linarith
  simp only [ceEmpiricalLogLik_apply]
  rw [hgroup (fun a ↦ Real.log (φ a)),
    hgroup (fun a ↦ Real.log (ceCategoricalOpt E w c a)), ← sub_nonpos, ← Finset.sum_sub_distrib]
  have hterm : ∀ a : α, Wa a * Real.log (φ a) - Wa a * Real.log (ceCategoricalOpt E w c a) ≤
      W * φ a - Wa a := by
    intro a
    by_cases hWa0 : Wa a = 0
    · simp only [hWa0, zero_mul, sub_zero]
      exact mul_nonneg hW.le (hφ_nn a)
    · have hWa_pos : 0 < Wa a := lt_of_le_of_ne (hWa_nn a) (Ne.symm hWa0)
      have hφ_a_pos : 0 < φ a := hφ_pos_of_Wa a hWa_pos
      have hopt_pos : 0 < ceCategoricalOpt E w c a := div_pos hWa_pos hW
      have hratio_pos : 0 < φ a / ceCategoricalOpt E w c a := div_pos hφ_a_pos hopt_pos
      have hlog := Real.log_le_sub_one_of_pos hratio_pos
      rw [Real.log_div hφ_a_pos.ne' hopt_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hWa_pos.le
      have hcancel : Wa a * (φ a / ceCategoricalOpt E w c a - 1) = W * φ a - Wa a := by
        simp only [ceCategoricalOpt_apply]
        change Wa a * (φ a / (Wa a / W) - 1) = W * φ a - Wa a
        field_simp [hWa_pos.ne', hW.ne']
      linarith
  calc ∑ a : α, (Wa a * Real.log (φ a) - Wa a * Real.log (ceCategoricalOpt E w c a))
      ≤ ∑ a : α, (W * φ a - Wa a) := Finset.sum_le_sum fun a _ ↦ hterm a
    _ = W * (∑ a : α, φ a) - ∑ a : α, Wa a := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = 0 := by rw [hφ_sum, hWa_sum, mul_one, sub_self]

/-- The *closed-form exponential-rate Cross-Entropy MLE*
$\lambda^\star = \frac{\sum_{k \in E} w_k}{\sum_{k \in E} w_k \tau_k}$. -/
noncomputable def ceExponentialRateOpt (E : Finset ι) (w τ : ι → ℝ) : ℝ :=
  (∑ k ∈ E, w k) / (∑ k ∈ E, w k * τ k)

/-- Definitional expansion of `ProbabilityTheory.ceExponentialRateOpt`. -/
@[simp, grind =]
theorem ceExponentialRateOpt_apply (E : Finset ι) (w τ : ι → ℝ) :
    ceExponentialRateOpt E w τ = (∑ k ∈ E, w k) / (∑ k ∈ E, w k * τ k) := rfl

/-- Strict positivity of the optimal exponential rate $\lambda^\star > 0$ when weights are
nonnegative with positive sum and all elite durations are strictly positive. -/
theorem ceExponentialRateOpt_pos {E : Finset ι} {w τ : ι → ℝ}
    (hw : ∀ k ∈ E, 0 ≤ w k) (hW : 0 < ∑ k ∈ E, w k) (hτ : ∀ k ∈ E, 0 < τ k) :
    0 < ceExponentialRateOpt E w τ := by
  have hden : 0 < ∑ k ∈ E, w k * τ k := by
    have hex : ∃ k ∈ E, 0 < w k := by
      by_contra hall
      push Not at hall
      have hle : ∑ k ∈ E, w k ≤ 0 := Finset.sum_nonpos fun k hk ↦ hall k hk
      linarith
    obtain ⟨k₀, hk₀E, hwk₀⟩ := hex
    exact Finset.sum_pos' (fun k hk ↦ mul_nonneg (hw k hk) (hτ k hk).le)
      ⟨k₀, hk₀E, mul_pos hwk₀ (hτ k₀ hk₀E)⟩
  exact div_pos hW hden

/-- **Exponential-Rate Cross-Entropy Weighted MLE Optimality**:
Given nonnegative weights $w_k \ge 0$ ($k \in E$) with positive total weight
$W = \sum_{k \in E} w_k > 0$ and positive durations $\tau_k > 0$, the closed-form rate
$\lambda^\star = W / \sum_{k \in E} w_k \tau_k > 0$ maximizes the weighted exponential
log-likelihood $\sum_{k \in E} w_k \log(\lambda e^{-\lambda \tau_k})$ over all $\lambda > 0$. -/
theorem ce_exponential_mle_le {E : Finset ι} {w τ : ι → ℝ}
    (hw : ∀ k ∈ E, 0 ≤ w k) (hW : 0 < ∑ k ∈ E, w k) (hτ : ∀ k ∈ E, 0 < τ k)
    {lam : ℝ} (hlam : 0 < lam) :
    ceEmpiricalLogLik E w (fun k ↦ Real.log (lam * Real.exp (-lam * τ k))) ≤
      ceEmpiricalLogLik E w (fun k ↦
        Real.log (ceExponentialRateOpt E w τ * Real.exp (-ceExponentialRateOpt E w τ * τ k))) := by
  let W := ∑ k ∈ E, w k
  let T := ∑ k ∈ E, w k * τ k
  let lam_star := ceExponentialRateOpt E w τ
  have hlam_star : 0 < lam_star := ceExponentialRateOpt_pos hw hW hτ
  have hT_pos : 0 < T := by
    by_contra hle
    push Not at hle
    have hT_nn : 0 ≤ T := Finset.sum_nonneg fun k hk ↦ mul_nonneg (hw k hk) (hτ k hk).le
    have hT0 : T = 0 := le_antisymm hle hT_nn
    simp [lam_star, T, hT0] at hlam_star
  have heval : ∀ (r : ℝ), 0 < r →
      ceEmpiricalLogLik E w (fun k ↦ Real.log (r * Real.exp (-r * τ k))) =
        W * Real.log r - r * T := by
    intro r hr
    simp only [ceEmpiricalLogLik_apply]
    have hpoint : ∀ k ∈ E,
        w k * Real.log (r * Real.exp (-r * τ k)) = w k * Real.log r - r * (w k * τ k) := by
      intro k _
      rw [Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [heval lam hlam, heval lam_star hlam_star]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hlam hlam_star)
  rw [Real.log_div hlam.ne' hlam_star.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hW.le
  have hlam_star_mul_T : lam_star * T = W := by
    change W / T * T = W
    exact div_mul_cancel₀ W hT_pos.ne'
  have hratio_W : W * (lam / lam_star - 1) = lam * T - W := by
    have hW_div : W / lam_star = T := by
      change W / (W / T) = T
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ T hW.ne']
    calc W * (lam / lam_star - 1) = lam * (W / lam_star) - W := by ring
      _ = lam * T - W := by rw [hW_div]
  linarith

/-- **Joint Categorical $\times$ Exponential Cross-Entropy Weighted MLE Optimality**:
For the joint parametric family
$q_{\varphi, \lambda}(a, \tau) = \varphi_a \lambda_a e^{-\lambda_a \tau}$ on a finite category
set $\alpha$ with per-category exponential durations, the closed-form updates
$\varphi^\star(a) = (\sum_{k \in E,\, c(k) = a} w_k) / (\sum_{k \in E} w_k)$ and
$\lambda^\star(a) = (\sum_{k \in E,\, c(k) = a} w_k) / (\sum_{k \in E,\, c(k) = a} w_k \tau_k)$
jointly maximize the empirical elite-set weighted log-likelihood over every valid
$(\varphi, \lambda)$. -/
theorem ce_categoricalExponential_mle_le [Fintype α] [DecidableEq α]
    {E : Finset ι} {w τ : ι → ℝ} {c : ι → α}
    (hw : ∀ k ∈ E, 0 ≤ w k) (hW : 0 < ∑ k ∈ E, w k) (hτ : ∀ k ∈ E, 0 < τ k)
    {φ lam : α → ℝ} (hφ_nn : ∀ a, 0 ≤ φ a) (hφ_sum : ∑ a : α, φ a = 1)
    (hφ_pos : ∀ k ∈ E, w k ≠ 0 → 0 < φ (c k)) (hlam : ∀ a, 0 < lam a) :
    let φ_star := ceCategoricalOpt E w c
    let lam_star : α → ℝ := fun a ↦ ceExponentialRateOpt (E.filter fun k ↦ c k = a) w τ
    ceEmpiricalLogLik E w
        (fun k ↦ Real.log (φ (c k) * (lam (c k) * Real.exp (-lam (c k) * τ k)))) ≤
      ceEmpiricalLogLik E w
        (fun k ↦ Real.log (φ_star (c k) *
          (lam_star (c k) * Real.exp (-lam_star (c k) * τ k)))) := by
  intro φ_star lam_star
  have hcat := ce_categorical_mle_le hw hW hφ_nn hφ_sum hφ_pos
  have hexp_per_cat : ∀ a : α,
      ceEmpiricalLogLik (E.filter fun k ↦ c k = a) w
          (fun k ↦ Real.log (lam a * Real.exp (-lam a * τ k))) ≤
        ceEmpiricalLogLik (E.filter fun k ↦ c k = a) w
          (fun k ↦ Real.log (lam_star a * Real.exp (-lam_star a * τ k))) := by
    intro a
    let Ea := E.filter fun k ↦ c k = a
    by_cases hWa : 0 < ∑ k ∈ Ea, w k
    · exact ce_exponential_mle_le
        (fun k hk ↦ hw k (Finset.mem_filter.mp hk).1) hWa
        (fun k hk ↦ hτ k (Finset.mem_filter.mp hk).1) (hlam a)
    · have hWa_nn : 0 ≤ ∑ k ∈ Ea, w k :=
        Finset.sum_nonneg fun k hk ↦ hw k (Finset.mem_filter.mp hk).1
      have hWa0 : ∑ k ∈ Ea, w k = 0 := le_antisymm (not_lt.mp hWa) hWa_nn
      have hzero : ∀ k ∈ Ea, w k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦ hw k (Finset.mem_filter.mp hk).1).mp hWa0
      simp only [ceEmpiricalLogLik_apply]
      rw [Finset.sum_eq_zero (fun k hk ↦ by simp [hzero k hk]),
        Finset.sum_eq_zero (fun k hk ↦ by simp [hzero k hk])]
  have hsplit_lhs : ceEmpiricalLogLik E w
        (fun k ↦ Real.log (φ (c k) * (lam (c k) * Real.exp (-lam (c k) * τ k)))) =
      ceEmpiricalLogLik E w (fun k ↦ Real.log (φ (c k))) +
        ∑ a : α, ceEmpiricalLogLik (E.filter fun k ↦ c k = a) w
          (fun k ↦ Real.log (lam a * Real.exp (-lam a * τ k))) := by
    have hpoint : ∀ k ∈ E,
        w k * Real.log (φ (c k) * (lam (c k) * Real.exp (-lam (c k) * τ k))) =
          w k * Real.log (φ (c k)) +
            w k * Real.log (lam (c k) * Real.exp (-lam (c k) * τ k)) := by
      intro k hk
      by_cases hwk : w k = 0
      · simp [hwk]
      · rw [Real.log_mul (hφ_pos k hk hwk).ne'
          (mul_pos (hlam (c k)) (Real.exp_pos _)).ne', mul_add]
    simp only [ceEmpiricalLogLik_apply]
    rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
    congr 1
    symm
    calc ∑ a : α, ∑ k ∈ E with c k = a, w k * Real.log (lam a * Real.exp (-lam a * τ k))
        = ∑ a : α, ∑ k ∈ E with c k = a,
            w k * Real.log (lam (c k) * Real.exp (-lam (c k) * τ k)) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          rw [(Finset.mem_filter.mp hk).2]
      _ = ∑ k ∈ E, w k * Real.log (lam (c k) * Real.exp (-lam (c k) * τ k)) :=
          Finset.sum_fiberwise_of_maps_to (s := E) (t := (Finset.univ : Finset α))
            (g := c) (fun _ _ ↦ Finset.mem_univ _) _
  have hsplit_rhs : ceEmpiricalLogLik E w
        (fun k ↦ Real.log (φ_star (c k) *
          (lam_star (c k) * Real.exp (-lam_star (c k) * τ k)))) =
      ceEmpiricalLogLik E w (fun k ↦ Real.log (φ_star (c k))) +
        ∑ a : α, ceEmpiricalLogLik (E.filter fun k ↦ c k = a) w
          (fun k ↦ Real.log (lam_star a * Real.exp (-lam_star a * τ k))) := by
    have hpoint : ∀ k ∈ E,
        w k * Real.log (φ_star (c k) *
            (lam_star (c k) * Real.exp (-lam_star (c k) * τ k))) =
          w k * Real.log (φ_star (c k)) +
            w k * Real.log (lam_star (c k) * Real.exp (-lam_star (c k) * τ k)) := by
      intro k hk
      by_cases hwk : w k = 0
      · simp [hwk]
      · have hwk_pos : 0 < w k := lt_of_le_of_ne (hw k hk) (Ne.symm hwk)
        have hWa_pos : 0 < ∑ j ∈ E with c j = c k, w j :=
          Finset.sum_pos' (fun j hj ↦ hw j (Finset.mem_filter.mp hj).1)
            ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩, hwk_pos⟩
        have hφs_pos : 0 < φ_star (c k) := div_pos hWa_pos hW
        have hlams_pos : 0 < lam_star (c k) :=
          ceExponentialRateOpt_pos (fun j hj ↦ hw j (Finset.mem_filter.mp hj).1) hWa_pos
            (fun j hj ↦ hτ j (Finset.mem_filter.mp hj).1)
        rw [Real.log_mul hφs_pos.ne' (mul_pos hlams_pos (Real.exp_pos _)).ne', mul_add]
    simp only [ceEmpiricalLogLik_apply]
    rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
    congr 1
    symm
    calc ∑ a : α, ∑ k ∈ E with c k = a,
            w k * Real.log (lam_star a * Real.exp (-lam_star a * τ k))
        = ∑ a : α, ∑ k ∈ E with c k = a,
            w k * Real.log (lam_star (c k) * Real.exp (-lam_star (c k) * τ k)) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
          rw [(Finset.mem_filter.mp hk).2]
      _ = ∑ k ∈ E, w k * Real.log (lam_star (c k) * Real.exp (-lam_star (c k) * τ k)) :=
          Finset.sum_fiberwise_of_maps_to (s := E) (t := (Finset.univ : Finset α))
            (g := c) (fun _ _ ↦ Finset.mem_univ _) _
  rw [hsplit_lhs, hsplit_rhs]
  exact add_le_add hcat (Finset.sum_le_sum fun a _ ↦ hexp_per_cat a)

end CrossEntropyEmpiricalMLE

/-! ### Concrete domain-authentic witnesses -/

section ConcreteWitnesses

/-- **Witness 1 (Rare-event Bernoulli importance sampling variance reduction)**:
On the two-state space `Bool` with counting measure `μ = Measure.count`, target rare-event
probability $p(\mathrm{true}) = 1/10$, $p(\mathrm{false}) = 9/10$, indicator integrand
$f = \mathbf{1}_{\{\mathrm{true}\}}$, balanced proposal
$q(\mathrm{true}) = q(\mathrm{false}) = 1/2$, and zero-variance optimal proposal
$q^\star(\mathrm{true}) = 1$, $q^\star(\mathrm{false}) = 0$:
1. All three estimators are unbiased with expectation $1/10$.
2. Crude Monte Carlo variance is $9/100$, balanced importance sampling variance is
   $1/100 < 9/100$, and the optimal proposal attains exact variance $0$. -/
theorem bernoulli_is_variance_strictly_lt_crude :
    let μ : Measure Bool := Measure.count
    let p : Bool → ℝ := fun b ↦ if b then (1 / 10 : ℝ) else (9 / 10 : ℝ)
    let q : Bool → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let f : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else (0 : ℝ)
    let P := μ.withDensity (ENNReal.ofReal ∘ p)
    let Q := μ.withDensity (ENNReal.ofReal ∘ q)
    let q_star : Bool → ℝ := fun b ↦ f b * p b / ∫ y, f y ∂P
    let Q_star := μ.withDensity (ENNReal.ofReal ∘ q_star)
    ∫ x, f x ∂P = (1 / 10 : ℝ) ∧
    ∫ x, isEstimator f p q x ∂Q = (1 / 10 : ℝ) ∧
    variance f P = (9 / 100 : ℝ) ∧
    variance (isEstimator f p q) Q = (1 / 100 : ℝ) ∧
    variance (isEstimator f p q) Q < variance f P ∧
    variance (isEstimator f p q_star) Q_star = 0 := by
  intro μ p q f P Q q_star Q_star
  have hp_meas : AEMeasurable p μ := (measurable_of_countable p).aemeasurable
  have hq_meas : AEMeasurable q μ := (measurable_of_countable q).aemeasurable
  have hf_meas : AEMeasurable f μ := (measurable_of_countable f).aemeasurable
  have hp_nn : 0 ≤ᵐ[μ] p := ae_of_all _ fun b ↦ by cases b <;> norm_num [p]
  have hq_nn : 0 ≤ᵐ[μ] q := ae_of_all _ fun _ ↦ by norm_num [q]
  have hf_nn : 0 ≤ᵐ[μ] f := ae_of_all _ fun b ↦ by cases b <;> norm_num [f]
  have hcount : ∀ (g : Bool → ℝ), ∫ x, g x ∂μ = g false + g true := by
    intro g
    rw [integral_fintype (f := g) Integrable.of_finite, Fintype.sum_bool]
    simp [μ, add_comm]
  have hP_int : ∀ (g : Bool → ℝ), ∫ x, g x ∂P = (9 / 10 : ℝ) * g false + (1 / 10 : ℝ) * g true := by
    intro g
    change ∫ x, g x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (p x)) = _
    rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hp_meas hp_nn, hcount]
    simp [p]
  have hQ_int : ∀ (g : Bool → ℝ), ∫ x, g x ∂Q = (1 / 2 : ℝ) * g false + (1 / 2 : ℝ) * g true := by
    intro g
    change ∫ x, g x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (q x)) = _
    rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hq_meas hq_nn, hcount]
    simp [q]
  have hP_prob : IsProbabilityMeasure P := by
    refine TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal hp_nn ?_
    rw [hcount]; norm_num [p]
  have hQ_prob : IsProbabilityMeasure Q := by
    refine TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal hq_nn ?_
    rw [hcount]; norm_num [q]
  have hEf : ∫ x, f x ∂P = (1 / 10 : ℝ) := by rw [hP_int]; norm_num [f]
  have hEis : ∫ x, isEstimator f p q x ∂Q = (1 / 10 : ℝ) := by
    rw [integral_isEstimator_eq hp_meas hq_meas hp_nn hq_nn
      (ae_of_all _ fun _ _ ↦ by norm_num [q]), hEf]
  have hVar_crude : variance f P = (9 / 100 : ℝ) := by
    rw [variance_eq_integral (measurable_of_countable f).aemeasurable, hEf, hP_int]
    norm_num [f]
  have hVar_is : variance (isEstimator f p q) Q = (1 / 100 : ℝ) := by
    rw [variance_eq_integral (measurable_of_countable _).aemeasurable, hEis, hQ_int]
    norm_num [isEstimator, isWeight, f, p, q]
  have hVar_opt : variance (isEstimator f p q_star) Q_star = 0 :=
    variance_isEstimator_eq_zero_of_proportional hf_meas hp_meas hf_nn hp_nn
      Integrable.of_finite (by rw [hEf]; norm_num)
  exact ⟨hEf, hEis, hVar_crude, hVar_is, by linarith, hVar_opt⟩

/-- **Witness 2 (Two-category, two-sample joint Categorical $\times$ Exponential CE-MLE)**:
On two categories `Bool` with two elite samples `k ∈ {0, 1}` carrying weights $w(0) = 1$,
$w(1) = 3$, categories $c(0) = \mathrm{false}$, $c(1) = \mathrm{true}$, and durations $\tau(0) = 2$,
$\tau(1) = 1/2$:
1. The closed-form CE-MLE updates are $\varphi^\star(\mathrm{false}) = 1/4$,
   $\varphi^\star(\mathrm{true}) = 3/4$, $\lambda^\star(\mathrm{false}) = 1/2$, and
   $\lambda^\star(\mathrm{true}) = 2$.
2. The optimal pair $(\varphi^\star, \lambda^\star)$ attains a strictly larger empirical weighted
   log-likelihood than the uniform / unit-rate baseline $(\varphi_0, \lambda_0) = (1/2, 1)$. -/
theorem twoCategory_exponential_ce_mle_witness :
    let E : Finset (Fin 2) := Finset.univ
    let w : Fin 2 → ℝ := fun k ↦ if k = 0 then (1 : ℝ) else (3 : ℝ)
    let c : Fin 2 → Bool := fun k ↦ if k = 0 then false else true
    let τ : Fin 2 → ℝ := fun k ↦ if k = 0 then (2 : ℝ) else (1 / 2 : ℝ)
    let φ_star := ceCategoricalOpt E w c
    let lam_star : Bool → ℝ := fun a ↦ ceExponentialRateOpt (E.filter fun k ↦ c k = a) w τ
    let φ₀ : Bool → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let lam₀ : Bool → ℝ := fun _ ↦ (1 : ℝ)
    φ_star false = (1 / 4 : ℝ) ∧
    φ_star true = (3 / 4 : ℝ) ∧
    lam_star false = (1 / 2 : ℝ) ∧
    lam_star true = (2 : ℝ) ∧
    ceEmpiricalLogLik E w
        (fun k ↦ Real.log (φ₀ (c k) * (lam₀ (c k) * Real.exp (-lam₀ (c k) * τ k)))) <
      ceEmpiricalLogLik E w
        (fun k ↦ Real.log (φ_star (c k) *
          (lam_star (c k) * Real.exp (-lam_star (c k) * τ k)))) := by
  intro E w c τ φ_star lam_star φ₀ lam₀
  have hW : ∑ k ∈ E, w k = (4 : ℝ) := by
    simp [E, Fin.sum_univ_two, w]; norm_num
  have hEf : (E.filter fun k ↦ c k = false) = {0} := by
    ext k; fin_cases k <;> simp [E, c]
  have hEt : (E.filter fun k ↦ c k = true) = {1} := by
    ext k; fin_cases k <;> simp [E, c]
  have hφf : φ_star false = (1 / 4 : ℝ) := by
    simp only [φ_star, ceCategoricalOpt_apply, hEf, hW, Finset.sum_singleton, w, ↓reduceIte]
  have hφt : φ_star true = (3 / 4 : ℝ) := by
    simp only [φ_star, ceCategoricalOpt_apply, hEt, hW, Finset.sum_singleton, w]
    norm_num
  have hlamf : lam_star false = (1 / 2 : ℝ) := by
    simp only [lam_star, ceExponentialRateOpt_apply, hEf, Finset.sum_singleton, w, τ, ↓reduceIte]
    norm_num
  have hlamt : lam_star true = (2 : ℝ) := by
    simp only [lam_star, ceExponentialRateOpt_apply, hEt, Finset.sum_singleton, w, τ]
    norm_num
  have hstrict :
      ceEmpiricalLogLik E w
          (fun k ↦ Real.log (φ₀ (c k) * (lam₀ (c k) * Real.exp (-lam₀ (c k) * τ k)))) <
        ceEmpiricalLogLik E w
          (fun k ↦ Real.log (φ_star (c k) *
            (lam_star (c k) * Real.exp (-lam_star (c k) * τ k)))) := by
    simp only [ceEmpiricalLogLik_apply, E, Fin.sum_univ_two, w, c, τ, φ₀, lam₀, ↓reduceIte,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff, hφf, hφt, hlamf, hlamt]
    have hlog_lhs :
        1 * Real.log (1 / 2 * (1 * Real.exp (-1 * 2))) +
          3 * Real.log (1 / 2 * (1 * Real.exp (-1 * (1 / 2)))) =
        Real.log ((1 / 2 : ℝ) ^ 4) - (7 / 2 : ℝ) := by
      rw [one_mul, one_mul, one_mul,
        Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by norm_num) (by positivity),
        Real.log_exp, Real.log_exp, Real.log_pow]
      ring
    have hlog_rhs :
        1 * Real.log (1 / 4 * (1 / 2 * Real.exp (-(1 / 2) * 2))) +
          3 * Real.log (3 / 4 * (2 * Real.exp (-2 * (1 / 2)))) =
        Real.log ((1 / 8 : ℝ) * (3 / 2 : ℝ) ^ 3) - (4 : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by norm_num) (by positivity),
        Real.log_exp, Real.log_exp,
        Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num),
        Real.log_one]
      have h4 : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
      have h8 : Real.log (8 : ℝ) = 3 * Real.log (2 : ℝ) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; ring
      rw [h4, h8]
      ring
    rw [hlog_lhs, hlog_rhs]
    -- Compare log(1/16) - 7/2 < log(27/64) - 4, i.e., 1/2 < log(27/4), using
    -- Real.log (4/27) ≤ 4/27 - 1 = -23/27 < -1/2.
    have hlog_inv := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (4 / 27 : ℝ) by norm_num)
    have hlog_neg : Real.log (4 / 27 : ℝ) = -Real.log (27 / 4 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    have hlog_diff : (1 / 2 : ℝ) < Real.log (27 / 4 : ℝ) := by linarith
    have hratio : Real.log ((1 / 8 : ℝ) * (3 / 2 : ℝ) ^ 3) - Real.log ((1 / 2 : ℝ) ^ 4) =
        Real.log (27 / 4 : ℝ) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      norm_num
    linarith
  exact ⟨hφf, hφt, hlamf, hlamt, hstrict⟩

end ConcreteWitnesses

end ProbabilityTheory
