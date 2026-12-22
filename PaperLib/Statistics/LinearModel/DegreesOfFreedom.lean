module

public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Moments.Covariance.InfiniteMeasure

import PaperLib.Probability.SteinMethod.MultivariateNormal
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Linear
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-!
# Effective Degrees of Freedom, Stein Divergence, and Linear Model Information Criteria

Universe-polymorphic foundations of Efron's covariance-based effective degrees of freedom,
Stein's unbiased divergence formula under isotropic multivariate Gaussian noise
$\mathcal{N}(\mu, \sigma^2 I)$, ordinary least-squares (OLS) fitted degrees of freedom, and
Gaussian linear model Akaike and Bayesian information criteria ($\mathrm{AIC}$ and
$\mathrm{BIC}$) over arbitrary finite observation and predictor index types `[Fintype ι]` and
`[Fintype κ]`.

Following Stein (*Ann. Statist.* 9(6):1135–1151, 1981), Efron (*J. Amer. Statist. Assoc.*
99(467):619–632, 2004), and Zou, Hastie, and Tibshirani (*Ann. Statist.* 35(5):2173–2192, 2007),
the effective degrees of freedom of an estimator $g : \mathbb{R}^\iota \to \mathbb{R}^\iota$ under
$Y \sim \mathcal{N}(\mu, \sigma^2 I)$ equals the expected divergence
$\mathbb{E}[\sum_{i \in \iota} \partial_i g_i(Y)]$ for both globally differentiable maps and
locally Lipschitz maps via Rademacher's theorem and one-dimensional absolute-continuity
integration by parts along product-Gaussian coordinate slices, proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.steinDivergence`, `ProbabilityTheory.measurable_steinDivergence`,
  `ProbabilityTheory.steinDivergence_const`, `ProbabilityTheory.steinDivergence_add`,
  `ProbabilityTheory.steinDivergence_smul`, `ProbabilityTheory.steinDivergence_toEuclideanLin`,
  `ProbabilityTheory.steinDivergence_toEuclideanLin_add_const`: Euclidean divergence
  $\sum_{i \in \iota} Dg(y)(e_i)_i$, Borel measurability, linearity, and matrix-trace evaluation.
- `ProbabilityTheory.effectiveDegreesOfFreedom`,
  `ProbabilityTheory.effectiveDegreesOfFreedom_congr_ae`,
  `ProbabilityTheory.effectiveDegreesOfFreedom_const`,
  `ProbabilityTheory.effectiveDegreesOfFreedom_eq_sum_integral_sub_mul_of_memLp`,
  `ProbabilityTheory.effectiveDegreesOfFreedom_eq_sum_integral_sub_mul`,
  `ProbabilityTheory.effectiveDegreesOfFreedom_eq_integral_inner`: Efron's covariance formula and
  centered inner-product representations.
- `ProbabilityTheory.multivariateGaussian_sq_smul_one_eq_map_pi`,
  `ProbabilityTheory.ae_differentiableAt_of_locallyLipschitz`,
  `ProbabilityTheory.ae_differentiableAt_of_locallyLipschitz_multivariateGaussian`,
  `ProbabilityTheory.integral_sub_mul_eq_mul_integral_deriv_gaussianReal_of_locallyLipschitz`:
  product factorization, Rademacher regularity, and one-dimensional locally Lipschitz Gaussian
  integration by parts.
- `ProbabilityTheory.effectiveDegreesOfFreedom_eq_integral_steinDivergence_of_differentiable`,
  `ProbabilityTheory.effectiveDegreesOfFreedom_eq_integral_steinDivergence`,
  `ProbabilityTheory.effectiveDegreesOfFreedom_eq_integral_steinDivergence_of_lipschitzWith`,
  `ProbabilityTheory.effectiveDegreesOfFreedom_eq_integral_of_ae_locallyLipschitz`: Stein's
  unbiased divergence formula.
- `ProbabilityTheory.olsFittedEuclid`, `ProbabilityTheory.olsFittedEuclid_eq_toEuclideanLin`,
  `ProbabilityTheory.steinDivergence_olsFittedEuclid`,
  `ProbabilityTheory.effectiveDegreesOfFreedom_olsFittedEuclid`: Euclidean OLS fitted-response map
  and exact evaluation $\mathrm{df}(X \hat{\beta}) = |\kappa|$ under full column rank.
- `ProbabilityTheory.gaussianLinearAIC`, `ProbabilityTheory.gaussianLinearBIC`,
  `ProbabilityTheory.gaussianLinearBIC_sub_gaussianLinearAIC`,
  `ProbabilityTheory.gaussianLinearAIC_le_gaussianLinearBIC`,
  `ProbabilityTheory.gaussianLinearBIC_le_gaussianLinearAIC`: Gaussian linear model $\mathrm{AIC}$
  and $\mathrm{BIC}$ objectives and sample-size comparison inequalities around $e^2$.
- `ProbabilityTheory.degreesOfFreedom_fin_three_two_ols_witness`,
  `ProbabilityTheory.gaussianLinearAIC_le_BIC_fin_eight_witness`: concrete full-rank
  `Fin 3 × Fin 2` and `Fin 8` witnesses.

## References

* Mauro Bernardi, Antonio Canale, Marco Stefanucci, *Degrees of Freedom in Penalized Regression:
  Model Selection with Adaptive Penalties*, arXiv:2511.21595 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

private lemma integrable_finset_sum_aux {α β E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {ν : Measure α} (s : Finset β) {h : β → α → E}
    (hh : ∀ b ∈ s, Integrable (h b) ν) : Integrable (fun a ↦ ∑ b ∈ s, h b a) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
      simp_rw [Finset.sum_insert hbs]
      exact (hh b (Finset.mem_insert_self b s)).add
        (ih fun c hc ↦ hh c (Finset.mem_insert_of_mem hc))

private lemma integral_finset_sum_aux {α β E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ν : Measure α} (s : Finset β) {h : β → α → E}
    (hh : ∀ b ∈ s, Integrable (h b) ν) : ∫ a, ∑ b ∈ s, h b a ∂ν = ∑ b ∈ s, ∫ a, h b a ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
      simp_rw [Finset.sum_insert hbs]
      rw [integral_add (hh b (Finset.mem_insert_self b s))
        (integrable_finset_sum_aux s fun c hc ↦ hh c (Finset.mem_insert_of_mem hc)),
        ih fun c hc ↦ hh c (Finset.mem_insert_of_mem hc)]

/-! ### 1. Stein Divergence on Finite-Dimensional Euclidean Space -/

section SteinDivergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Euclidean Stein divergence $\mathrm{div}\,g(y) = \sum_{i \in \iota} Dg(y)(e_i)_i$ of a map
`g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` at `y`. -/
noncomputable def steinDivergence (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι, fderiv ℝ g y (EuclideanSpace.single i 1) i

/-- Unapplied definitional equation for `ProbabilityTheory.steinDivergence`. -/
lemma steinDivergence_def (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    steinDivergence g = fun y ↦ ∑ i : ι, fderiv ℝ g y (EuclideanSpace.single i 1) i := by
  unfold steinDivergence; rfl

/-- Pointwise evaluation of `ProbabilityTheory.steinDivergence`. -/
@[simp, grind =]
lemma steinDivergence_apply (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) :
    steinDivergence g y = ∑ i : ι, fderiv ℝ g y (EuclideanSpace.single i 1) i := by
  unfold steinDivergence; rfl

/-- `steinDivergence g` is Borel measurable without regularity hypotheses on `g`. -/
theorem measurable_steinDivergence (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    Measurable (steinDivergence g) := by
  rw [steinDivergence_def]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  let eval_i : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) → ℝ :=
    fun L ↦ (L (EuclideanSpace.single i 1)).ofLp i
  have heval : Continuous eval_i :=
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (EuclideanSpace.single i 1)).continuous
  exact heval.measurable.comp (measurable_fderiv ℝ g)

/-- The Stein divergence of a constant map vanishes identically. -/
lemma steinDivergence_const (c : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
    steinDivergence (fun _ ↦ c) y = 0 := by simp

/-- Additivity of `steinDivergence` at a point where both maps are Fréchet differentiable. -/
lemma steinDivergence_add {g₁ g₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {y : EuclideanSpace ℝ ι} (hg₁ : DifferentiableAt ℝ g₁ y) (hg₂ : DifferentiableAt ℝ g₂ y) :
    steinDivergence (g₁ + g₂) y = steinDivergence g₁ y + steinDivergence g₂ y := by
  rw [steinDivergence_apply, steinDivergence_apply, steinDivergence_apply, fderiv_add hg₁ hg₂]
  simp [Finset.sum_add_distrib]

/-- Scalar homogeneity of `steinDivergence` (valid unconditionally over `ℝ`). -/
lemma steinDivergence_smul (c : ℝ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) :
    steinDivergence (c • g) y = c * steinDivergence g y := by
  rw [steinDivergence_apply, steinDivergence_apply]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hg : DifferentiableAt ℝ g y
    · rw [fderiv_const_smul hg c, Finset.mul_sum]; rfl
    · have hcg : ¬ DifferentiableAt ℝ (c • g) y := fun h ↦
        hg (by simpa [smul_smul, inv_mul_cancel₀ hc] using h.const_smul c⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hcg]; simp

/-- The Stein divergence of `A.toEuclideanLin` equals `A.trace` everywhere. -/
theorem steinDivergence_toEuclideanLin (A : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    steinDivergence A.toEuclideanLin y = A.trace := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hfun : ⇑(Matrix.toEuclideanLin A) = ⇑T := by ext z i; simp [T]
  rw [steinDivergence_apply, hfun, T.fderiv, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.toEuclideanCLM_apply_apply]; simp

/-- The Stein divergence of an affine map `z ↦ A.toEuclideanLin z + b` equals `A.trace`. -/
theorem steinDivergence_toEuclideanLin_add_const (A : Matrix ι ι ℝ)
    (b y : EuclideanSpace ℝ ι) :
    steinDivergence (fun z ↦ A.toEuclideanLin z + b) y = A.trace := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hT : ⇑(Matrix.toEuclideanLin A) = ⇑T := by ext z i; simp [T]
  have hfun : (fun z ↦ A.toEuclideanLin z + b) = fun z ↦ T z + b := by ext z i; simp [T]
  have hlin := steinDivergence_toEuclideanLin A y
  rw [steinDivergence_apply, hT, T.fderiv] at hlin
  rw [steinDivergence_apply, hfun, (T.hasFDerivAt.add_const b).fderiv]
  exact hlin

end SteinDivergence

/-! ### 2. Efron's Effective Degrees of Freedom -/

section EffectiveDegreesOfFreedom

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Efron's effective degrees of freedom
$\mathrm{df}_{\mu, \sigma}(g) = \sigma^{-2} \sum_{i \in \iota} \mathrm{Cov}(Y_i, g_i(Y))$
under $Y \sim \mathcal{N}(\mu, \sigma^2 I)$. -/
noncomputable def effectiveDegreesOfFreedom (μ : EuclideanSpace ℝ ι) (σ : ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : ℝ :=
  (1 / σ ^ 2) * ∑ i : ι,
    cov[fun y : EuclideanSpace ℝ ι ↦ y i, fun y ↦ g y i;
      multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))]

/-- Unapplied definitional equation for `ProbabilityTheory.effectiveDegreesOfFreedom`. -/
lemma effectiveDegreesOfFreedom_def (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    effectiveDegreesOfFreedom μ σ = fun g ↦
      (1 / σ ^ 2) * ∑ i : ι,
        cov[fun y : EuclideanSpace ℝ ι ↦ y i, fun y ↦ g y i;
          multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))] := by
  unfold effectiveDegreesOfFreedom; rfl

/-- Pointwise evaluation of `ProbabilityTheory.effectiveDegreesOfFreedom`. -/
@[simp, grind =]
lemma effectiveDegreesOfFreedom_apply (μ : EuclideanSpace ℝ ι) (σ : ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    effectiveDegreesOfFreedom μ σ g =
      (1 / σ ^ 2) * ∑ i : ι,
        cov[fun y : EuclideanSpace ℝ ι ↦ y i, fun y ↦ g y i;
          multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))] := by
  unfold effectiveDegreesOfFreedom; rfl

/-- Almost-everywhere congruence of `effectiveDegreesOfFreedom` with respect to
`multivariateGaussian μ ((σ ^ 2) • 1)`. -/
theorem effectiveDegreesOfFreedom_congr_ae {μ : EuclideanSpace ℝ ι} {σ : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (h : g₁ =ᵐ[multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))] g₂) :
    effectiveDegreesOfFreedom μ σ g₁ = effectiveDegreesOfFreedom μ σ g₂ := by
  rw [effectiveDegreesOfFreedom_apply, effectiveDegreesOfFreedom_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact TauCeti.covariance_congr_ae EventuallyEq.rfl
    (h.mono fun y hy ↦ by dsimp only; rw [hy])

/-- A constant estimator has zero effective degrees of freedom. -/
theorem effectiveDegreesOfFreedom_const (μ : EuclideanSpace ℝ ι) (σ : ℝ)
    (c : EuclideanSpace ℝ ι) :
    effectiveDegreesOfFreedom μ σ (fun _ ↦ c) = 0 := by simp

private lemma integral_coord_multivariateGaussian_smul_one (μ : EuclideanSpace ℝ ι) (σ : ℝ)
    (i : ι) :
    ∫ y : EuclideanSpace ℝ ι, y i
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) = μ i := by
  have hid := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (IsGaussian.integrable_fun_id (μ := multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))))
  rw [integral_id_multivariateGaussian] at hid
  simp only [EuclideanSpace.coe_proj] at hid
  exact hid

private lemma cov_coord_eq_integral_sub_mul_of_integrable (μ : EuclideanSpace ℝ ι) (σ : ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (i : ι)
    (hint : Integrable (fun y ↦ (y i - μ i) * g y i)
      (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))) :
    cov[fun y : EuclideanSpace ℝ ι ↦ y i, fun y ↦ g y i;
        multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))] =
      ∫ y, (y i - μ i) * g y i
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  let ν := multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))
  let c : ℝ := ∫ z, g z i ∂ν
  have hcoord : Integrable (fun y : EuclideanSpace ℝ ι ↦ y i) ν :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp IsGaussian.integrable_fun_id
  have hmean : ∫ z : EuclideanSpace ℝ ι, z i ∂ν = μ i :=
    integral_coord_multivariateGaussian_smul_one μ σ i
  have hsub_int : Integrable (fun y : EuclideanSpace ℝ ι ↦ y i - μ i) ν :=
    hcoord.sub (integrable_const (μ i))
  have hsub_zero : ∫ y : EuclideanSpace ℝ ι, (y i - μ i) ∂ν = 0 := by
    rw [integral_sub hcoord (integrable_const (μ i)), hmean, integral_const, probReal_univ,
      one_smul, sub_self]
  rw [covariance, hmean]
  change ∫ y, (y i - μ i) * (g y i - c) ∂ν = ∫ y, (y i - μ i) * g y i ∂ν
  have hsub_c : Integrable (fun y : EuclideanSpace ℝ ι ↦ (y i - μ i) * c) ν :=
    hsub_int.mul_const c
  rw [show (fun y : EuclideanSpace ℝ ι ↦ (y i - μ i) * (g y i - c)) =
      fun y ↦ (y i - μ i) * g y i - (y i - μ i) * c from funext fun y ↦ mul_sub _ _ _,
    integral_sub hint hsub_c, integral_mul_const, hsub_zero, zero_mul, sub_zero]

/-- Centered-coordinate expectation identity for `effectiveDegreesOfFreedom` whenever `g` belongs
to `MemLp g 2` under `multivariateGaussian μ ((σ ^ 2) • 1)`. -/
theorem effectiveDegreesOfFreedom_eq_sum_integral_sub_mul_of_memLp
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg : MemLp g 2 (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))) :
    effectiveDegreesOfFreedom μ σ g =
      (1 / σ ^ 2) * ∑ i : ι,
        ∫ y, (y i - μ i) * g y i
          ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  let ν := multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))
  rw [effectiveDegreesOfFreedom_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hy : MemLp (fun y : EuclideanSpace ℝ ι ↦ y i - μ i) 2 ν :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (IsGaussian.memLp_two_id (μ := ν))).sub
      (memLp_const (μ i))
  exact cov_coord_eq_integral_sub_mul_of_integrable μ σ i
    (hy.integrable_mul ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hg))

private lemma integrable_sub_mul_coord_of_growth (μ : EuclideanSpace ℝ ι) (σ : ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {C : ℝ} {k : ℕ}
    (hg_meas : AEStronglyMeasurable g (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))))
    (hg_growth : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖ ^ k)) (i : ι) :
    Integrable (fun y ↦ (y i - μ i) * g y i)
      (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  have hsmul := integrable_sub_smul_multivariateGaussian_of_le_one_add_norm_pow μ
    ((σ ^ 2) • (1 : Matrix ι ι ℝ)) i hg_meas hg_growth
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hsmul).congr
    (Eventually.of_forall fun y ↦ by
      dsimp only [Function.comp_def, EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul])

/-- Centered-coordinate expectation identity for `effectiveDegreesOfFreedom` under polynomial
growth `‖g y‖ ≤ C * (1 + ‖y‖ ^ k)`. -/
theorem effectiveDegreesOfFreedom_eq_sum_integral_sub_mul
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {C : ℝ} {k : ℕ}
    (hg_meas : AEStronglyMeasurable g (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))))
    (hg_growth : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖ ^ k)) :
    effectiveDegreesOfFreedom μ σ g =
      (1 / σ ^ 2) * ∑ i : ι,
        ∫ y, (y i - μ i) * g y i
          ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  rw [effectiveDegreesOfFreedom_apply]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ cov_coord_eq_integral_sub_mul_of_integrable μ σ i
    (integrable_sub_mul_coord_of_growth μ σ hg_meas hg_growth i)

/-- Euclidean inner-product representation
$\mathrm{df}_{\mu, \sigma}(g) = \sigma^{-2} \mathbb{E}[\langle Y - \mu, g(Y) \rangle]$ under
polynomial growth. -/
theorem effectiveDegreesOfFreedom_eq_integral_inner
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {C : ℝ} {k : ℕ}
    (hg_meas : AEStronglyMeasurable g (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))))
    (hg_growth : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖ ^ k)) :
    effectiveDegreesOfFreedom μ σ g =
      (1 / σ ^ 2) * ∫ y, ⟪y - μ, g y⟫
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  rw [effectiveDegreesOfFreedom_eq_sum_integral_sub_mul μ σ hg_meas hg_growth]; congr 1
  rw [← integral_finset_sum_aux Finset.univ
    (fun i _ ↦ integrable_sub_mul_coord_of_growth μ σ hg_meas hg_growth i)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

end EffectiveDegreesOfFreedom

/-! ### 3. Product Factorization, Rademacher Theorem, and 1D Locally Lipschitz Gaussian IBP -/

section LocallyLipschitzGaussianIBP

/-- The isotropic Gaussian law `multivariateGaussian μ ((σ ^ 2) • 1)` on `EuclideanSpace ℝ ι` is
the pushforward along `WithLp.toLp 2` of the product of independent one-dimensional Gaussian laws
`gaussianReal (μ i) (NNReal.mk (σ ^ 2) (sq_nonneg σ))`. -/
theorem multivariateGaussian_sq_smul_one_eq_map_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) =
      (Measure.pi fun i : ι ↦ gaussianReal (μ i) (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map
        (WithLp.toLp 2) := by
  have hscale := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one μ σ
  rw [smul_zero, add_zero] at hscale
  have hpi0 := TauCeti.Probability.multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ ι)
  have hshift : (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
      (fun x i ↦ μ i + σ * x i) =
      Measure.pi fun i : ι ↦ gaussianReal (μ i) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
    have hmap := Measure.pi_map_pi (μ := fun _ : ι ↦ gaussianReal 0 1)
      (f := fun i (t : ℝ) ↦ μ i + σ * t) (fun _ ↦ by fun_prop)
    rw [hmap]
    congr 1; ext i
    simp [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
  rw [← hscale, hpi0, Measure.map_map (by fun_prop) (by fun_prop), ← hshift,
    Measure.map_map (by fun_prop) (by fun_prop)]
  apply congrArg (fun f ↦ (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map f)
  funext x; ext i; simp

/-- Rademacher's theorem for locally Lipschitz maps on `EuclideanSpace ℝ ι` with respect to
Lebesgue measure `volume`. -/
theorem ae_differentiableAt_of_locallyLipschitz {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : LocallyLipschitz g) :
    ∀ᵐ y : EuclideanSpace ℝ ι ∂volume, DifferentiableAt ℝ g y := by
  have hball : ∀ n : ℕ, ∀ᵐ y : EuclideanSpace ℝ ι ∂volume,
      y ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1) →
        DifferentiableWithinAt ℝ g
          (Metric.closedBall (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1)) y := fun n ↦ by
    obtain ⟨K, hK⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1))
    exact hK.ae_differentiableWithinAt_of_mem
  filter_upwards [ae_all_iff.mpr hball] with y hy
  obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
  have hmem_open : y ∈ Metric.ball (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1) := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  exact (hy n (Metric.ball_subset_closedBall hmem_open)).differentiableAt
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem_open) Metric.ball_subset_closedBall)

/-- Rademacher's theorem for locally Lipschitz maps on `EuclideanSpace ℝ ι` with respect to any
nondegenerate isotropic Gaussian measure `multivariateGaussian μ ((σ ^ 2) • 1)` (`0 < σ`). -/
theorem ae_differentiableAt_of_locallyLipschitz_multivariateGaussian
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : LocallyLipschitz g) :
    ∀ᵐ y ∂multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)), DifferentiableAt ℝ g y := by
  have hpos : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hpos μ]
  exact (withDensity_absolutelyContinuous volume _).ae_le
    (ae_differentiableAt_of_locallyLipschitz hg)

private lemma eq_zero_of_integrable_of_tendsto_atTop {h : ℝ → ℝ} {L : ℝ}
    (hh : Integrable h volume) (htend : Tendsto h atTop (𝓝 L)) : L = 0 := by
  by_contra hL
  have hpos : 0 < |L| / 2 := half_pos (abs_pos.mpr hL)
  have hev : ∀ᶠ t in atTop, |h t - L| < |L| / 2 :=
    (Metric.tendsto_nhds.mp htend (|L| / 2) hpos).mono fun t ht ↦ by
      simpa [Real.dist_eq] using ht
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
  have hbound : ∀ t ∈ Ioi R, ‖|L| / 2‖ ≤ ‖h t‖ := fun t ht ↦ by
    have ht' := hR t (le_of_lt ht)
    rw [Real.norm_of_nonneg hpos.le, Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub L (h t), abs_sub_comm (h t) L]
  have hint_const : IntegrableOn (fun _ : ℝ ↦ |L| / 2) (Ioi R) volume :=
    hh.norm.integrableOn.mono' measurable_const.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbound))
  rw [integrableOn_const_iff] at hint_const
  rcases hint_const with hzero | hfin
  · exact (ne_of_gt hpos) (by simpa using hzero)
  · simp at hfin

private lemma absolutelyContinuousOnInterval_gaussianPDFReal (μ : ℝ) (v : ℝ≥0) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (gaussianPDFReal μ v) a b := by
  have hcont_p : Continuous (gaussianPDFReal μ v) := by rw [gaussianPDFReal_def]; fun_prop
  have hc1 : ContDiff ℝ 1 (gaussianPDFReal μ v) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun x ↦ (TauCeti.Probability.hasDerivAt_gaussianPDFReal μ v x).differentiableAt, ?_⟩
    rw [funext fun x ↦ (TauCeti.Probability.hasDerivAt_gaussianPDFReal μ v x).deriv]
    exact (((continuous_id.sub continuous_const).neg).div_const (v : ℝ)).mul hcont_p
  exact hc1.contDiffOn.absolutelyContinuousOnInterval

/-- **One-dimensional Gaussian integration by parts for locally Lipschitz functions**: if
`f : ℝ → ℝ` is locally Lipschitz and both `x ↦ (x - μ) * f x` and `deriv f` are integrable under
`gaussianReal μ v`, then `∫ x, (x - μ) * f x ∂(gaussianReal μ v) = v * ∫ x, deriv f x ∂(...)`. -/
theorem integral_sub_mul_eq_mul_integral_deriv_gaussianReal_of_locallyLipschitz
    (μ : ℝ) (v : ℝ≥0) {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    (hxf : Integrable (fun x ↦ (x - μ) * f x) (gaussianReal μ v))
    (hdf : Integrable (deriv f) (gaussianReal μ v)) :
    ∫ x, (x - μ) * f x ∂(gaussianReal μ v) =
      (v : ℝ) * ∫ x, deriv f x ∂(gaussianReal μ v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · have hm : StronglyMeasurable (fun x : ℝ ↦ (x - μ) * f x) :=
      ((continuous_id.sub continuous_const).mul hf.continuous).stronglyMeasurable
    rw [gaussianReal_zero_var, integral_dirac' _ _ hm]; simp
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hfi : Integrable f (gaussianReal μ v) :=
    hf.continuous.integrable_of_integrable_sub_smul (hxf : Integrable (fun x ↦ (x - μ) • f x) _)
  let p : ℝ → ℝ := gaussianPDFReal μ v
  let p' : ℝ → ℝ := fun x ↦ -(x - μ) / (v : ℝ) * p x
  have hpf : Integrable (fun x ↦ p x * f x) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).1 hfi
  have hpdf : Integrable (fun x ↦ p x * deriv f x) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).1 hdf
  have hp'f : Integrable (fun x ↦ p' x * f x) volume := by
    refine (Integrable.smul (-(v : ℝ)⁻¹)
      ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).1
        hxf)).congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, p']; ring
  have hibp_ab : ∀ a b : ℝ,
      ∫ t in a..b, p t * deriv f t =
        p b * f b - p a * f a - ∫ t in a..b, p' t * f t := fun a b ↦ by
    obtain ⟨K, hK⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_uIcc
    have hf_ac : AbsolutelyContinuousOnInterval f a b := hK.absolutelyContinuousOnInterval
    exact AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
      (absolutelyContinuousOnInterval_gaussianPDFReal μ v a b) hf_ac
      (Eventually.of_forall fun t _ ↦ TauCeti.Probability.hasDerivAt_gaussianPDFReal μ v t)
      (by filter_upwards [hf_ac.ae_differentiableAt] with t ht hmem
          exact (ht (uIoc_subset_uIcc hmem)).hasDerivAt)
  have hsum_int : Integrable (fun t ↦ p t * deriv f t + p' t * f t) volume := hpdf.add hp'f
  have hbd_eq : ∀ a b : ℝ,
      p b * f b - p a * f a = ∫ t in a..b, (p t * deriv f t + p' t * f t) := fun a b ↦ by
    rw [intervalIntegral.integral_add hpdf.intervalIntegrable hp'f.intervalIntegrable,
      hibp_ab a b]
    ring
  have htop_lim : Tendsto (fun b ↦ p b * f b) atTop (𝓝 0) := by
    let L_top : ℝ := p 0 * f 0 + ∫ t in Ioi 0, (p t * deriv f t + p' t * f t)
    have ht : Tendsto (fun b ↦ p b * f b) atTop (𝓝 L_top) :=
      ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
        hsum_int.integrableOn tendsto_id).const_add (p 0 * f 0)).congr fun b ↦ by
        dsimp only [id_eq]; linarith [hbd_eq 0 b]
    rwa [eq_zero_of_integrable_of_tendsto_atTop hpf ht] at ht
  have hbot_lim : Tendsto (fun a ↦ p a * f a) atBot (𝓝 0) := by
    let L_bot : ℝ := p 0 * f 0 - ∫ t in Iic 0, (p t * deriv f t + p' t * f t)
    have ht : Tendsto (fun a ↦ p a * f a) atBot (𝓝 L_bot) :=
      ((MeasureTheory.intervalIntegral_tendsto_integral_Iic 0
        hsum_int.integrableOn tendsto_id).const_sub (p 0 * f 0)).congr fun a ↦ by
        dsimp only [id_eq]; linarith [hbd_eq a 0]
    have hzero := eq_zero_of_integrable_of_tendsto_atTop hpf.comp_neg
      (ht.comp tendsto_neg_atTop_atBot)
    rwa [hzero] at ht
  have hparts : ∫ x, p x * deriv f x = -∫ x, p' x * f x := by
    have hlhs := MeasureTheory.intervalIntegral_tendsto_integral hpdf
      tendsto_neg_atTop_atBot tendsto_id
    have hrhs := ((htop_lim.sub (hbot_lim.comp tendsto_neg_atTop_atBot)).sub
      (MeasureTheory.intervalIntegral_tendsto_integral hp'f
        tendsto_neg_atTop_atBot tendsto_id)).congr fun R ↦ (hibp_ab (-R) R).symm
    linarith [tendsto_nhds_unique hlhs hrhs]
  have hgauss (g : ℝ → ℝ) : ∫ x, g x ∂(gaussianReal μ v) = ∫ x, p x * g x :=
    integral_gaussianReal_eq_integral_smul hv
  calc ∫ x, (x - μ) * f x ∂(gaussianReal μ v)
      = ∫ x, p x * ((x - μ) * f x) := hgauss _
    _ = ∫ x, -(v : ℝ) * (p' x * f x) := integral_congr_ae
          (Eventually.of_forall fun x ↦ by dsimp only [p']; field_simp [hv'])
    _ = -(v : ℝ) * ∫ x, p' x * f x := integral_const_mul _ _
    _ = (v : ℝ) * ∫ x, p x * deriv f x := by rw [hparts]; ring
    _ = (v : ℝ) * ∫ x, deriv f x ∂(gaussianReal μ v) := by rw [hgauss (deriv f)]

end LocallyLipschitzGaussianIBP

/-! ### 4. Stein's Unbiased Divergence Formula (Differentiable & Locally Lipschitz) -/

section SteinDivergenceFormula

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma ae_pi_update_of_ae (ν : ι → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    {P : (ι → ℝ) → Prop} (hP : ∀ᵐ x ∂Measure.pi ν, P x) (i : ι) :
    ∀ᵐ x ∂Measure.pi ν, ∀ᵐ t ∂ν i, P (Function.update x i t) := by
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hP
  have hcompl_ae : ∀ᵐ x ∂Measure.pi ν, x ∉ N := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ not_not.mp hx) hN_zero
  have hprod_ae : ∀ᵐ q : (ι → ℝ) × ℝ ∂(Measure.pi ν).prod (ν i),
      Function.update q.1 i q.2 ∉ N :=
    (TauCeti.measurePreserving_update_prod_pi ν i).quasiMeasurePreserving.ae hcompl_ae
  have hprod_meas : MeasurableSet {q : (ι → ℝ) × ℝ | Function.update q.1 i q.2 ∉ N} :=
    hN_meas.compl.preimage measurable_update'
  filter_upwards [(Measure.ae_prod_iff_ae_ae hprod_meas).mp hprod_ae] with x hx
  filter_upwards [hx] with t ht
  exact not_not.mp fun hnot ↦ ht (hN_sub hnot)

private lemma integral_sub_mul_coord_eq_smul_fderiv_of_slice_ibp
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (i : ι)
    (hxf : Integrable (fun y ↦ (y i - μ i) * g y i)
      (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))))
    (hdf : Integrable (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1) i)
      (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))))
    (hslice : ∀ᵐ x ∂Measure.pi (fun j : ι ↦ gaussianReal (μ j) (NNReal.mk (σ ^ 2) (sq_nonneg σ))),
      Integrable (fun t : ℝ ↦ (t - μ i) * g (WithLp.toLp 2 (Function.update x i t)) i)
        (gaussianReal (μ i) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) →
      Integrable (fun t : ℝ ↦
        fderiv ℝ g (WithLp.toLp 2 (Function.update x i t)) (EuclideanSpace.single i 1) i)
        (gaussianReal (μ i) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) →
      ∫ t : ℝ, (t - μ i) * g (WithLp.toLp 2 (Function.update x i t)) i
          ∂gaussianReal (μ i) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) =
        σ ^ 2 * ∫ t : ℝ, fderiv ℝ g (WithLp.toLp 2 (Function.update x i t))
          (EuclideanSpace.single i 1) i
          ∂gaussianReal (μ i) (NNReal.mk (σ ^ 2) (sq_nonneg σ))) :
    ∫ y, (y i - μ i) * g y i
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) =
      σ ^ 2 * ∫ y, fderiv ℝ g y (EuclideanSpace.single i 1) i
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  let ν : ι → Measure ℝ := fun j ↦ gaussianReal (μ j) v
  have hpi : multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) =
      (Measure.pi ν).map (WithLp.toLp 2) := multivariateGaussian_sq_smul_one_eq_map_pi μ σ
  have hmLp : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have hxf_pi : Integrable (fun x : ι → ℝ ↦ (x i - μ i) * g (WithLp.toLp 2 x) i)
      (Measure.pi ν) := by
    rw [hpi] at hxf
    simpa [Function.comp_def] using
      (integrable_map_measure hxf.aestronglyMeasurable hmLp.aemeasurable).mp hxf
  have hdf_pi : Integrable
      (fun x : ι → ℝ ↦ fderiv ℝ g (WithLp.toLp 2 x) (EuclideanSpace.single i 1) i)
      (Measure.pi ν) := by
    rw [hpi] at hdf
    simpa [Function.comp_def] using
      (integrable_map_measure hdf.aestronglyMeasurable hmLp.aemeasurable).mp hdf
  have hslice_x : ∀ᵐ x ∂(Measure.pi ν),
      Integrable (fun t : ℝ ↦ (t - μ i) * g (WithLp.toLp 2 (Function.update x i t)) i) (ν i) := by
    filter_upwards [TauCeti.ae_memLp_pi_update ν i ((memLp_one_iff_integrable).mpr hxf_pi)] with
      x hx
    simpa [Function.update_self] using (memLp_one_iff_integrable).mp hx
  have hslice_d : ∀ᵐ x ∂(Measure.pi ν),
      Integrable (fun t : ℝ ↦
        fderiv ℝ g (WithLp.toLp 2 (Function.update x i t)) (EuclideanSpace.single i 1) i)
        (ν i) := by
    filter_upwards [TauCeti.ae_memLp_pi_update ν i ((memLp_one_iff_integrable).mpr hdf_pi)] with
      x hx
    exact (memLp_one_iff_integrable).mp hx
  rw [show ∫ y, (y i - μ i) * g y i ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) =
        ∫ x, ∫ t : ℝ, (t - μ i) * g (WithLp.toLp 2 (Function.update x i t)) i
          ∂(ν i) ∂(Measure.pi ν) by
        rw [hpi, integral_map hmLp.aemeasurable (by rw [← hpi]; exact hxf.aestronglyMeasurable)]
        simpa [Function.update_self] using (TauCeti.integral_integral_update_pi ν i hxf_pi).symm,
    show ∫ y, fderiv ℝ g y (EuclideanSpace.single i 1) i
          ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) =
        ∫ x, ∫ t : ℝ, fderiv ℝ g (WithLp.toLp 2 (Function.update x i t))
          (EuclideanSpace.single i 1) i ∂(ν i) ∂(Measure.pi ν) by
        rw [hpi, integral_map hmLp.aemeasurable (by rw [← hpi]; exact hdf.aestronglyMeasurable)]
        exact (TauCeti.integral_integral_update_pi ν i hdf_pi).symm,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hslice, hslice_x, hslice_d] with x h x_int d_int using h x_int d_int

/-- **Stein's unbiased divergence formula for globally differentiable estimators**: under
$Y \sim \mathcal{N}(\mu, \sigma^2 I)$ with $0 < \sigma$, if $g$ is differentiable on
`EuclideanSpace ℝ ι` with polynomial growth and integrable diagonal partials, then
$\mathrm{df}_{\mu, \sigma}(g) = \mathbb{E}[\mathrm{div}\,g(Y)]$. -/
theorem effectiveDegreesOfFreedom_eq_integral_steinDivergence_of_differentiable
    (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Differentiable ℝ g)
    {C : ℝ} {k : ℕ} (hg_growth : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖ ^ k))
    (hdiv_int : ∀ i : ι, Integrable (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1) i)
      (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))) :
    effectiveDegreesOfFreedom μ σ g =
      ∫ y, steinDivergence g y
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  rw [effectiveDegreesOfFreedom_eq_sum_integral_sub_mul μ σ hg.continuous.aestronglyMeasurable
    hg_growth]
  have hsum : (∑ i : ι, ∫ y, (y i - μ i) * g y i
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))) =
      σ ^ 2 * ∑ i : ι, ∫ y, fderiv ℝ g y (EuclideanSpace.single i 1) i
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine integral_sub_mul_coord_eq_smul_fderiv_of_slice_ibp μ σ i
      (integrable_sub_mul_coord_of_growth μ σ hg.continuous.aestronglyMeasurable hg_growth i)
      (hdiv_int i) (Eventually.of_forall fun x hx hdf_slice ↦ ?_)
    let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
    let f : EuclideanSpace ℝ ι → ℝ := fun y ↦ g y i
    let φ : ℝ → EuclideanSpace ℝ ι := fun s ↦ WithLp.toLp 2 (Function.update x i s)
    have hφ (t : ℝ) : HasDerivAt φ (EuclideanSpace.single i (1 : ℝ)) t := by
      have hline : φ = fun s : ℝ ↦
          WithLp.toLp 2 (Function.update x i 0) + s • EuclideanSpace.single i 1 := by
        funext s; ext j
        simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
          Function.update_apply]
        split_ifs <;> simp
      rw [hline]
      simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
        (WithLp.toLp 2 (Function.update x i 0))
    have hslice_deriv (t : ℝ) :
        HasDerivAt (f ∘ φ) (fderiv ℝ g (φ t) (EuclideanSpace.single i 1) i) t := by
      have hg_proj : HasFDerivAt f ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ g (φ t)))
          (φ t) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (φ t) (hg (φ t)).hasFDerivAt
      simpa using hg_proj.comp_hasDerivAt t (hφ t)
    have hder_eq : deriv (f ∘ φ) = fun t ↦ fderiv ℝ g (φ t) (EuclideanSpace.single i 1) i :=
      funext fun t ↦ (hslice_deriv t).deriv
    have hibp := TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal (μ i) v
      (f ∘ φ) (fun t ↦ (hslice_deriv t).differentiableAt) hx (hder_eq.symm ▸ hdf_slice)
    simpa [v, hder_eq, f, φ] using hibp
  rw [hsum, ← mul_assoc, one_div_mul_cancel hσ2, one_mul, steinDivergence_def,
    integral_finset_sum_aux Finset.univ fun i _ ↦ hdiv_int i]

/-- **Stein's unbiased divergence formula for locally Lipschitz estimators**: under
$Y \sim \mathcal{N}(\mu, \sigma^2 I)$ with $0 < \sigma$, if $g$ is locally Lipschitz on
`EuclideanSpace ℝ ι` with polynomial growth and integrable diagonal partials, then
$\mathrm{df}_{\mu, \sigma}(g) = \mathbb{E}[\mathrm{div}\,g(Y)]$. -/
theorem effectiveDegreesOfFreedom_eq_integral_steinDivergence
    (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg_lip : LocallyLipschitz g)
    {C : ℝ} {k : ℕ} (hg_growth : ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖ ^ k))
    (hdiv_int : ∀ i : ι, Integrable (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1) i)
      (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))) :
    effectiveDegreesOfFreedom μ σ g =
      ∫ y, steinDivergence g y
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  let ν : ι → Measure ℝ := fun j ↦ gaussianReal (μ j) v
  have hmLp : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have hae_diff_pi : ∀ᵐ x ∂Measure.pi ν, DifferentiableAt ℝ g (WithLp.toLp 2 x) := by
    have hae_euclid : ∀ᵐ y ∂(Measure.pi ν).map (WithLp.toLp 2), DifferentiableAt ℝ g y := by
      rw [← multivariateGaussian_sq_smul_one_eq_map_pi μ σ]
      exact ae_differentiableAt_of_locallyLipschitz_multivariateGaussian μ hσ hg_lip
    obtain ⟨M, hM_sub, hM_meas, hM_zero⟩ := exists_measurable_superset_of_null hae_euclid
    rw [Measure.map_apply hmLp hM_meas] at hM_zero
    rw [ae_iff]
    exact measure_mono_null (fun x hx ↦ hM_sub hx) hM_zero
  rw [effectiveDegreesOfFreedom_eq_sum_integral_sub_mul μ σ hg_lip.continuous.aestronglyMeasurable
    hg_growth]
  have hsum : (∑ i : ι, ∫ y, (y i - μ i) * g y i
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)))) =
      σ ^ 2 * ∑ i : ι, ∫ y, fderiv ℝ g y (EuclideanSpace.single i 1) i
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine integral_sub_mul_coord_eq_smul_fderiv_of_slice_ibp μ σ i
      (integrable_sub_mul_coord_of_growth μ σ hg_lip.continuous.aestronglyMeasurable hg_growth i)
      (hdiv_int i) ?_
    filter_upwards [ae_pi_update_of_ae ν hae_diff_pi i] with x hdiff hx hdf_slice
    let f : EuclideanSpace ℝ ι → ℝ := fun y ↦ g y i
    let φ : ℝ → EuclideanSpace ℝ ι := fun s ↦ WithLp.toLp 2 (Function.update x i s)
    have hline : φ = fun s : ℝ ↦
        WithLp.toLp 2 (Function.update x i 0) + s • EuclideanSpace.single i (1 : ℝ) := by
      funext s; ext j
      simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        Function.update_apply]
      split_ifs <;> simp
    have hφ_deriv (t : ℝ) : HasDerivAt φ (EuclideanSpace.single i (1 : ℝ)) t := by
      rw [hline]
      simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
        (WithLp.toLp 2 (Function.update x i 0))
    have hφ_lip : LipschitzWith 1 φ := by
      rw [hline]
      refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
      have hns : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
        simp [EuclideanSpace.single, PiLp.norm_single]
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hns, mul_one, NNReal.coe_one,
        one_mul, ← dist_eq_norm]
    have hslice_lip : LocallyLipschitz (f ∘ φ) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.locallyLipschitz).comp hg_lip).comp
        hφ_lip.locallyLipschitz
    have hderiv_ae : (fun t ↦ fderiv ℝ g (φ t) (EuclideanSpace.single i 1) i)
        =ᵐ[ν i] deriv (f ∘ φ) := by
      filter_upwards [hdiff] with t ht
      have hg_proj : HasFDerivAt f ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ g (φ t)))
          (φ t) := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (φ t) ht.hasFDerivAt
      exact (hg_proj.comp_hasDerivAt t (hφ_deriv t)).deriv.symm
    have hibp := integral_sub_mul_eq_mul_integral_deriv_gaussianReal_of_locallyLipschitz (μ i) v
      hslice_lip hx (hdf_slice.congr hderiv_ae)
    have hv_coe : (v : ℝ) = σ ^ 2 := rfl
    rw [hv_coe] at hibp
    exact hibp.trans (congrArg (σ ^ 2 * ·) (integral_congr_ae hderiv_ae.symm))
  rw [hsum, ← mul_assoc, one_div_mul_cancel hσ2, one_mul, steinDivergence_def,
    integral_finset_sum_aux Finset.univ fun i _ ↦ hdiv_int i]

/-- **Stein's unbiased divergence formula for globally Lipschitz estimators**: both linear growth
and uniform partial-derivative bounds hold automatically for any `LipschitzWith K g`. -/
theorem effectiveDegreesOfFreedom_eq_integral_steinDivergence_of_lipschitzWith
    (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {K : ℝ≥0} (hg : LipschitzWith K g) :
    effectiveDegreesOfFreedom μ σ g =
      ∫ y, steinDivergence g y
        ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  have hgrowth : ∀ y, ‖g y‖ ≤ (‖g 0‖ + (K : ℝ)) * (1 + ‖y‖ ^ 1) := fun y ↦ by
    have hdist : ‖g y - g 0‖ ≤ (K : ℝ) * ‖y‖ := by
      simpa [dist_eq_norm] using hg.dist_le_mul y 0
    have htri : ‖g y‖ ≤ ‖g 0‖ + ‖g y - g 0‖ :=
      (by abel_nf : ‖g y‖ = ‖g 0 + (g y - g 0)‖).le.trans (norm_add_le _ _)
    rw [pow_one]; nlinarith [norm_nonneg (g 0), norm_nonneg y, NNReal.coe_nonneg K]
  have hdiv_int : ∀ i : ι, Integrable (fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1) i)
      (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := fun i ↦ by
    let eval_i : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) → ℝ :=
      fun L ↦ (L (EuclideanSpace.single i 1)).ofLp i
    have heval : Continuous eval_i :=
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (EuclideanSpace.single i 1)).continuous
    have hmeas : Measurable fun y ↦ fderiv ℝ g y (EuclideanSpace.single i 1) i :=
      heval.measurable.comp (measurable_fderiv ℝ g)
    refine integrable_multivariateGaussian_of_le_one_add_norm_pow μ
      ((σ ^ 2) • (1 : Matrix ι ι ℝ)) hmeas.aestronglyMeasurable
      (C := (K : ℝ)) (k := 0) fun y ↦ ?_
    rw [pow_zero]
    have hns : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
      simp [EuclideanSpace.single, PiLp.norm_single]
    have hop : ‖fderiv ℝ g y (EuclideanSpace.single i 1) i‖ ≤ (K : ℝ) :=
      calc ‖fderiv ℝ g y (EuclideanSpace.single i 1) i‖
          ≤ ‖fderiv ℝ g y (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ i
        _ ≤ ‖fderiv ℝ g y‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (fderiv ℝ g y).le_opNorm _
        _ = ‖fderiv ℝ g y‖ := by rw [hns, mul_one]
        _ ≤ (K : ℝ) := norm_fderiv_le_of_lipschitz (𝕜 := ℝ) hg
    linarith [NNReal.coe_nonneg K]
  exact effectiveDegreesOfFreedom_eq_integral_steinDivergence μ hσ hg.locallyLipschitz
    hgrowth hdiv_int

/-- **Almost-everywhere locally Lipschitz Stein divergence formula**: if `g =ᵐ[ν] gLip` for a
locally Lipschitz representative `gLip` of polynomial growth with integrable diagonal partials and
`steinDivergence gLip =ᵐ[ν] d`, then `effectiveDegreesOfFreedom μ σ g = ∫ y, d y ∂ν`. -/
theorem effectiveDegreesOfFreedom_eq_integral_of_ae_locallyLipschitz
    (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ)
    {g gLip : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {d : EuclideanSpace ℝ ι → ℝ}
    (h_ae : g =ᵐ[multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))] gLip)
    (hg_lip : LocallyLipschitz gLip)
    {C : ℝ} {k : ℕ} (hg_growth : ∀ y, ‖gLip y‖ ≤ C * (1 + ‖y‖ ^ k))
    (hdiv_int : ∀ i : ι, Integrable (fun y ↦ fderiv ℝ gLip y (EuclideanSpace.single i 1) i)
      (multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))))
    (hd_ae : steinDivergence gLip =ᵐ[multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))] d) :
    effectiveDegreesOfFreedom μ σ g =
      ∫ y, d y ∂(multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ))) := by
  rw [effectiveDegreesOfFreedom_congr_ae h_ae,
    effectiveDegreesOfFreedom_eq_integral_steinDivergence μ hσ hg_lip hg_growth hdiv_int,
    integral_congr_ae hd_ae]

end SteinDivergenceFormula

/-! ### 5. Ordinary Least Squares Effective Degrees of Freedom -/

section OLSDegreesOfFreedom

/-- Euclidean OLS fitted-response operator
$\hat{y}(X, y) = X \hat{\beta}(X, y) = X (X^{\mathsf{T}} X)^{-1} X^{\mathsf{T}} y$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def olsFittedEuclid {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (X *ᵥ multipleOlsEstimate X (WithLp.ofLp y))

/-- Unapplied definitional equation for `ProbabilityTheory.olsFittedEuclid`. -/
lemma olsFittedEuclid_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) :
    olsFittedEuclid X = fun y ↦ WithLp.toLp 2 (X *ᵥ multipleOlsEstimate X (WithLp.ofLp y)) := by
  unfold olsFittedEuclid; rfl

/-- Pointwise evaluation of `ProbabilityTheory.olsFittedEuclid`. -/
@[simp, grind =]
lemma olsFittedEuclid_apply {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : EuclideanSpace ℝ ι) :
    olsFittedEuclid X y = WithLp.toLp 2 (X *ᵥ multipleOlsEstimate X (WithLp.ofLp y)) := by
  unfold olsFittedEuclid; rfl

/-- `olsFittedEuclid X` coincides with the Euclidean linear map of the hat matrix
`X * (gramMatrix X)⁻¹ * Xᵀ`. -/
theorem olsFittedEuclid_eq_toEuclideanLin {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℝ) :
    olsFittedEuclid X = ⇑(X * (gramMatrix X)⁻¹ * Xᵀ).toEuclideanLin := by
  ext y i
  rw [olsFittedEuclid_apply, multipleOlsEstimate_def, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ),
    Matrix.toEuclideanCLM_apply_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rfl

/-- Under invertible Gram determinant `IsUnit (gramMatrix X).det`, the Stein divergence of
`olsFittedEuclid X` equals the predictor count `(Fintype.card κ : ℝ)` at every `y`. -/
theorem steinDivergence_olsFittedEuclid {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det)
    (y : EuclideanSpace ℝ ι) :
    steinDivergence (olsFittedEuclid X) y = (Fintype.card κ : ℝ) := by
  rw [olsFittedEuclid_eq_toEuclideanLin, steinDivergence_toEuclideanLin,
    Matrix.trace_mul_comm (X * (gramMatrix X)⁻¹) Xᵀ, ← Matrix.mul_assoc, ← gramMatrix_def,
    Matrix.mul_nonsing_inv _ hX, Matrix.trace_one]

/-- Full-column-rank (`Function.Injective X.mulVec`) form of `steinDivergence_olsFittedEuclid`. -/
theorem steinDivergence_olsFittedEuclid_of_injective {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (y : EuclideanSpace ℝ ι) :
    steinDivergence (olsFittedEuclid X) y = (Fintype.card κ : ℝ) :=
  steinDivergence_olsFittedEuclid ((isUnit_det_gramMatrix_iff_injective X).mpr hX) y

/-- Under full column rank (`IsUnit (gramMatrix X).det`) and positive noise scale `0 < σ`, the
effective degrees of freedom of ordinary least squares equals `(Fintype.card κ : ℝ)`. -/
theorem effectiveDegreesOfFreedom_olsFittedEuclid {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ)
    {X : Matrix ι κ ℝ} (hX : IsUnit (gramMatrix X).det) :
    effectiveDegreesOfFreedom μ σ (olsFittedEuclid X) = (Fintype.card κ : ℝ) := by
  let H : Matrix ι ι ℝ := X * (gramMatrix X)⁻¹ * Xᵀ
  let TH : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) H
  have hfun : olsFittedEuclid X = ⇑TH := by
    rw [olsFittedEuclid_eq_toEuclideanLin]; ext y i; simp [TH, H]
  have hlip : LipschitzWith ‖TH‖₊ (olsFittedEuclid X) := by
    rw [hfun]; exact TH.lipschitzWith
  rw [effectiveDegreesOfFreedom_eq_integral_steinDivergence_of_lipschitzWith μ hσ hlip]
  simp_rw [steinDivergence_olsFittedEuclid hX]
  rw [integral_const, probReal_univ, one_smul]

/-- Full-column-rank (`Function.Injective X.mulVec`) form of
`effectiveDegreesOfFreedom_olsFittedEuclid`. -/
theorem effectiveDegreesOfFreedom_olsFittedEuclid_of_injective {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ)
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) :
    effectiveDegreesOfFreedom μ σ (olsFittedEuclid X) = (Fintype.card κ : ℝ) :=
  effectiveDegreesOfFreedom_olsFittedEuclid μ hσ
    ((isUnit_det_gramMatrix_iff_injective X).mpr hX)

end OLSDegreesOfFreedom

/-! ### 6. Gaussian Linear Model Information Criteria (`AIC` & `BIC`) and Witnesses -/

section InformationCriteria

variable {ι : Type*} [Fintype ι]

/-- Sample-normalized Akaike information criterion
$\mathrm{AIC}(\sigma, y, \hat{y}, \widehat{\mathrm{df}}) =
  \frac{1}{|\iota| \sigma^2} \sum_{i \in \iota} (y_i - \hat{y}_i)^2 +
  \frac{2}{|\iota|} \widehat{\mathrm{df}}$. -/
noncomputable def gaussianLinearAIC (σ : ℝ) (y yHat : ι → ℝ) (dfHat : ℝ) : ℝ :=
  (∑ i : ι, (y i - yHat i) ^ 2) / ((Fintype.card ι : ℝ) * σ ^ 2) +
    (2 / (Fintype.card ι : ℝ)) * dfHat

/-- Unapplied definitional equation for `ProbabilityTheory.gaussianLinearAIC`. -/
lemma gaussianLinearAIC_def (σ : ℝ) (y yHat : ι → ℝ) :
    gaussianLinearAIC σ y yHat = fun dfHat ↦
      (∑ i : ι, (y i - yHat i) ^ 2) / ((Fintype.card ι : ℝ) * σ ^ 2) +
        (2 / (Fintype.card ι : ℝ)) * dfHat := by
  unfold gaussianLinearAIC; rfl

/-- Pointwise evaluation of `ProbabilityTheory.gaussianLinearAIC`. -/
@[simp, grind =]
lemma gaussianLinearAIC_apply (σ : ℝ) (y yHat : ι → ℝ) (dfHat : ℝ) :
    gaussianLinearAIC σ y yHat dfHat =
      (∑ i : ι, (y i - yHat i) ^ 2) / ((Fintype.card ι : ℝ) * σ ^ 2) +
        (2 / (Fintype.card ι : ℝ)) * dfHat := by
  unfold gaussianLinearAIC; rfl

/-- Sample-normalized Bayesian (Schwarz) information criterion
$\mathrm{BIC}(\sigma, y, \hat{y}, \widehat{\mathrm{df}}) =
  \frac{1}{|\iota| \sigma^2} \sum_{i \in \iota} (y_i - \hat{y}_i)^2 +
  \frac{\log |\iota|}{|\iota|} \widehat{\mathrm{df}}$. -/
noncomputable def gaussianLinearBIC (σ : ℝ) (y yHat : ι → ℝ) (dfHat : ℝ) : ℝ :=
  (∑ i : ι, (y i - yHat i) ^ 2) / ((Fintype.card ι : ℝ) * σ ^ 2) +
    (Real.log (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ)) * dfHat

/-- Unapplied definitional equation for `ProbabilityTheory.gaussianLinearBIC`. -/
lemma gaussianLinearBIC_def (σ : ℝ) (y yHat : ι → ℝ) :
    gaussianLinearBIC σ y yHat = fun dfHat ↦
      (∑ i : ι, (y i - yHat i) ^ 2) / ((Fintype.card ι : ℝ) * σ ^ 2) +
        (Real.log (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ)) * dfHat := by
  unfold gaussianLinearBIC; rfl

/-- Pointwise evaluation of `ProbabilityTheory.gaussianLinearBIC`. -/
@[simp, grind =]
lemma gaussianLinearBIC_apply (σ : ℝ) (y yHat : ι → ℝ) (dfHat : ℝ) :
    gaussianLinearBIC σ y yHat dfHat =
      (∑ i : ι, (y i - yHat i) ^ 2) / ((Fintype.card ι : ℝ) * σ ^ 2) +
        (Real.log (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ)) * dfHat := by
  unfold gaussianLinearBIC; rfl

/-- Exact penalty difference between `gaussianLinearBIC` and `gaussianLinearAIC`. -/
theorem gaussianLinearBIC_sub_gaussianLinearAIC (σ : ℝ) (y yHat : ι → ℝ) (dfHat : ℝ) :
    gaussianLinearBIC σ y yHat dfHat - gaussianLinearAIC σ y yHat dfHat =
      ((Real.log (Fintype.card ι : ℝ) - 2) / (Fintype.card ι : ℝ)) * dfHat := by
  rw [gaussianLinearBIC_apply, gaussianLinearAIC_apply]; ring

/-- When `Real.exp 2 ≤ (Fintype.card ι : ℝ)` (i.e. $|\iota| \ge 8$) and `0 ≤ dfHat`,
`gaussianLinearAIC` does not exceed `gaussianLinearBIC`. -/
theorem gaussianLinearAIC_le_gaussianLinearBIC (σ : ℝ) (y yHat : ι → ℝ) {dfHat : ℝ}
    (hn : Real.exp 2 ≤ (Fintype.card ι : ℝ)) (hdf : 0 ≤ dfHat) :
    gaussianLinearAIC σ y yHat dfHat ≤ gaussianLinearBIC σ y yHat dfHat := by
  rw [← sub_nonneg, gaussianLinearBIC_sub_gaussianLinearAIC]
  have hlog : 2 ≤ Real.log (Fintype.card ι : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 2) hn
    rwa [Real.log_exp] at h
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hlog) (Nat.cast_nonneg _)) hdf

/-- Complementary small-sample comparison: when `1 ≤ Fintype.card ι`,
`(Fintype.card ι : ℝ) ≤ Real.exp 2`, and `0 ≤ dfHat`, `gaussianLinearBIC` does not exceed
`gaussianLinearAIC`. -/
theorem gaussianLinearBIC_le_gaussianLinearAIC (σ : ℝ) (y yHat : ι → ℝ) {dfHat : ℝ}
    (hpos : 1 ≤ Fintype.card ι) (hn : (Fintype.card ι : ℝ) ≤ Real.exp 2) (hdf : 0 ≤ dfHat) :
    gaussianLinearBIC σ y yHat dfHat ≤ gaussianLinearAIC σ y yHat dfHat := by
  have hdiff := gaussianLinearBIC_sub_gaussianLinearAIC σ y yHat dfHat
  have hlog : Real.log (Fintype.card ι : ℝ) ≤ 2 := by
    have h := Real.log_le_log (Nat.cast_pos.mpr hpos) hn
    rwa [Real.log_exp] at h
  have hnonpos : ((Real.log (Fintype.card ι : ℝ) - 2) / (Fintype.card ι : ℝ)) * dfHat ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlog) (Nat.cast_nonneg _)) hdf
  linarith

end InformationCriteria

section Witnesses

/-- Concrete full-rank `Fin 3 × Fin 2` witness: for design columns `f₁ = ![1, 1, 1]` and
`f₂ = ![0, 1, 2]`, noise scale `σ = 2 > 0`, mean `μ = 0`, and response `y = ![2, 0, -1]`, the OLS
fitted-response map has `effectiveDegreesOfFreedom μ σ (olsFittedEuclid X) = 2`, explicit
`gaussianLinearAIC = 97 / 72`, and `BIC ≤ AIC` since `3 ≤ exp 2`. -/
theorem degreesOfFreedom_fin_three_two_ols_witness :
    let f₁ : Fin 3 → ℝ := ![1, 1, 1]
    let f₂ : Fin 3 → ℝ := ![0, 1, 2]
    let X : Matrix (Fin 3) (Fin 2) ℝ := designMatrixTwo f₁ f₂
    let μ : EuclideanSpace ℝ (Fin 3) := 0
    let σ : ℝ := 2
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, -1]
    0 < σ ∧
      IsUnit (gramMatrix X).det ∧
      effectiveDegreesOfFreedom μ σ (olsFittedEuclid X) = 2 ∧
      gaussianLinearAIC σ y.ofLp (olsFittedEuclid X y).ofLp 2 = 97 / 72 ∧
      gaussianLinearBIC σ y.ofLp (olsFittedEuclid X y).ofLp 2 ≤
        gaussianLinearAIC σ y.ofLp (olsFittedEuclid X y).ofLp 2 := by
  intro f₁ f₂ X μ σ y
  have hσ : 0 < σ := by norm_num [σ]
  have hdet : gramDetTwo f₁ f₂ = 6 := by
    rw [gramDetTwo_def, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [f₁, f₂]
  have hdet_pos : 0 < gramDetTwo f₁ f₂ := by linarith
  have hunit : IsUnit (gramMatrix X).det := by
    rw [det_gramMatrix_designMatrixTwo, hdet, isUnit_iff_ne_zero]; norm_num
  have hdf : effectiveDegreesOfFreedom μ σ (olsFittedEuclid X) = 2 := by
    simpa using effectiveDegreesOfFreedom_olsFittedEuclid μ hσ hunit
  have hβ0 : multipleOlsEstimate X y.ofLp 0 = 11 / 6 := by
    rw [multipleOlsEstimate_designMatrixTwo_zero hdet_pos, olsTwoEstimate₁_def, hdet,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [f₁, f₂, y]
  have hβ1 : multipleOlsEstimate X y.ofLp 1 = -3 / 2 := by
    rw [multipleOlsEstimate_designMatrixTwo_one hdet_pos, olsTwoEstimate₂_def, hdet,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [f₁, f₂, y]
  have haic : gaussianLinearAIC σ y.ofLp (olsFittedEuclid X y).ofLp 2 = 97 / 72 := by
    rw [gaussianLinearAIC_apply]
    simp only [Fintype.card_fin, Nat.cast_ofNat, olsFittedEuclid_apply, WithLp.ofLp_toLp,
      Fin.sum_univ_three, X, designMatrixTwo_mulVec, hβ0, hβ1]
    norm_num [σ, f₁, f₂, y]
  have h3_le_exp2 : (3 : ℝ) ≤ Real.exp 2 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hbic_le : gaussianLinearBIC σ y.ofLp (olsFittedEuclid X y).ofLp 2 ≤
      gaussianLinearAIC σ y.ofLp (olsFittedEuclid X y).ofLp 2 :=
    gaussianLinearBIC_le_gaussianLinearAIC σ y.ofLp (olsFittedEuclid X y).ofLp
      (by decide) (by simpa using h3_le_exp2) (by norm_num)
  exact ⟨hσ, hunit, hdf, haic, hbic_le⟩

/-- Concrete `Fin 8` sample-size witness verifying `Real.exp 2 ≤ Fintype.card (Fin 8)` and
`gaussianLinearAIC ≤ gaussianLinearBIC`. -/
theorem gaussianLinearAIC_le_BIC_fin_eight_witness :
    Real.exp 2 ≤ (Fintype.card (Fin 8) : ℝ) ∧
      ∀ (σ : ℝ) (y yHat : Fin 8 → ℝ) {dfHat : ℝ}, 0 ≤ dfHat →
        gaussianLinearAIC σ y yHat dfHat ≤ gaussianLinearBIC σ y yHat dfHat := by
  have hexp2 : Real.exp 2 ≤ (Fintype.card (Fin 8) : ℝ) := by
    have he1 := Real.exp_one_lt_d9
    have he1_pos := Real.exp_pos 1
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    simp only [Fintype.card_fin, Nat.cast_ofNat]; nlinarith
  exact ⟨hexp2, fun σ y yHat {dfHat} hdf ↦
    gaussianLinearAIC_le_gaussianLinearBIC σ y yHat hexp2 hdf⟩

end Witnesses

end ProbabilityTheory
