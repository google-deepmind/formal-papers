module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Nonparametric Mixture Maximum Likelihood and Kiefer--Wolfowitz Geometry

This module formalizes nonparametric marginal mixture densities, plug-in posterior expectations,
mixture identifiability, finite-sample mixture likelihoods and log-likelihoods, and
Kiefer--Wolfowitz generalized maximum likelihood estimators (GMLEs) over
`MeasureTheory.ProbabilityMeasure`. We establish strict positivity and log-likelihood equivalence
under a positive-likelihood witness, Lindsay's uniqueness of fitted sample mixture densities and
convexity of the GMLE set under `MeasureTheory.ProbabilityMeasure.convexComb`, the
Kiefer--Wolfowitz and Greenshtein--Ritov posterior self-consistency identity for bounded measurable
test functionals, weak-convergence plug-in functional consistency, population Gibbs--Jensen
log-likelihood optimality, a degenerate zero-likelihood sharpness counterexample, and single-trial
Bernoulli mixture non-identifiability and GMLE mean characterization on `Bool` and `unitInterval`.

## Main declarations

* `ProbabilityTheory.mixingDensity`, `ProbabilityTheory.mixturePosteriorMean`,
  `ProbabilityTheory.IsMixtureIdentifiable`: marginal mixture density
  $\int_\Theta f(y, \theta)\,\mathrm{d}G(\theta)$, plug-in posterior expectation
  $(\int_\Theta \psi(\theta) f(y, \theta)\,\mathrm{d}G(\theta)) / f_G(y)$, and mixture
  identifiability over `MeasureTheory.ProbabilityMeasure`.
* `ProbabilityTheory.mixtureLikelihood`, `ProbabilityTheory.mixtureLogLikelihood`,
  `ProbabilityTheory.IsGMLE`: finite-sample mixture likelihood, mixture log-likelihood, and
  Kiefer--Wolfowitz generalized maximum likelihood optimality.
* `ProbabilityTheory.mixingDensity_eq_of_isGMLE`, `ProbabilityTheory.IsGMLE.convexComb`:
  Lindsay's fitted-density uniqueness across GMLEs and convexity of the GMLE set.
* `ProbabilityTheory.sum_mixturePosteriorMean_eq_card_mul_integral_of_isGMLE`,
  `ProbabilityTheory.avg_mixturePosteriorMean_eq_integral_of_isGMLE`: Kiefer--Wolfowitz and
  Greenshtein--Ritov posterior self-consistency identity for bounded measurable functionals.
* `ProbabilityTheory.tendsto_integral_of_tendsto_probabilityMeasure`,
  `ProbabilityTheory.integral_log_mixingDensity_le`: weak-convergence plug-in consistency and
  population Gibbs--Jensen log-likelihood optimality.
* `ProbabilityTheory.exists_isGMLE_mixingDensity_ne_of_zero_likelihood`,
  `ProbabilityTheory.bernoulliMixtureKernel`,
  `ProbabilityTheory.not_isMixtureIdentifiable_bernoulliMixtureKernel`,
  `ProbabilityTheory.isGMLE_bernoulliMixtureKernel_iff`: zero-likelihood sharpness witness and
  single-trial Bernoulli non-identifiability and GMLE mean characterization.

## References

* Eitan Greenshtein, *Consistent Empirical Bayes Estimation of the Mean of a Mixing Distribution
  with Applications to Treatment of Nonresponse*, arXiv:2511.15373 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Marginal mixture densities, posterior expectations, and identifiability -/

section MixingDensity

variable {Y Θ : Type*} [MeasurableSpace Θ]

/-- Marginal mixture density $f_G(y) := \int_\Theta f(y, \theta)\,\mathrm{d}G(\theta)$ of a
real-valued component kernel $f : Y \to \Theta \to \mathbb{R}$ integrated against a mixing
probability measure $G$ on $\Theta$. -/
noncomputable def mixingDensity (f : Y → Θ → ℝ) (G : ProbabilityMeasure Θ) (y : Y) : ℝ :=
  ∫ θ, f y θ ∂(G : Measure Θ)

/-- Function-level unfolding equation for `ProbabilityTheory.mixingDensity`. -/
lemma mixingDensity_def (f : Y → Θ → ℝ) (G : ProbabilityMeasure Θ) :
    mixingDensity f G = fun y ↦ ∫ θ, f y θ ∂(G : Measure Θ) := rfl

/-- Pointwise evaluation equation for `ProbabilityTheory.mixingDensity`. -/
lemma mixingDensity_apply (f : Y → Θ → ℝ) (G : ProbabilityMeasure Θ) (y : Y) :
    mixingDensity f G y = ∫ θ, f y θ ∂(G : Measure Θ) := rfl

/-- When singletons in $\Theta$ are measurable, the marginal mixture density under a Dirac
probability measure $\delta_{\theta_0}$ evaluates to the component density $f(y, \theta_0)$. -/
@[simp, grind =]
lemma mixingDensity_dirac [MeasurableSingletonClass Θ] (f : Y → Θ → ℝ) (θ₀ : Θ) (y : Y) :
    mixingDensity f (diracProba θ₀) y = f y θ₀ :=
  integral_dirac (f y) θ₀

/-- Without `MeasurableSingletonClass Θ`, measurability of $\theta \mapsto f(y, \theta)$ evaluates
the marginal mixture density under $\delta_{\theta_0}$ to $f(y, \theta_0)$. -/
lemma mixingDensity_dirac' {f : Y → Θ → ℝ} {y : Y} (hf : Measurable (f y)) (θ₀ : Θ) :
    mixingDensity f (diracProba θ₀) y = f y θ₀ :=
  integral_dirac' (f y) θ₀ hf.stronglyMeasurable

/-- Affinity of `ProbabilityTheory.mixingDensity` under
`MeasureTheory.ProbabilityMeasure.convexComb` whenever $\theta \mapsto f(y, \theta)$ is integrable
with respect to both mixing probability measures. -/
theorem mixingDensity_convexComb {f : Y → Θ → ℝ} {G₁ G₂ : ProbabilityMeasure Θ} {y : Y}
    {a b : ℝ≥0∞} (hab : a + b = 1) (hf₁ : Integrable (f y) (G₁ : Measure Θ))
    (hf₂ : Integrable (f y) (G₂ : Measure Θ)) :
    mixingDensity f (G₁.convexComb hab G₂) y =
      a.toReal * mixingDensity f G₁ y + b.toReal * mixingDensity f G₂ y := by
  have ha : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  rw [mixingDensity_apply, ProbabilityMeasure.toMeasure_convexComb,
    integral_add_measure (hf₁.smul_measure ha) (hf₂.smul_measure hb),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    mixingDensity_apply, mixingDensity_apply]

/-- Pointwise nonnegativity of $\theta \mapsto f(y, \theta)$ implies nonnegativity of the marginal
mixture density $f_G(y)$ without integrability hypotheses. -/
theorem mixingDensity_nonneg {f : Y → Θ → ℝ} {G : ProbabilityMeasure Θ} {y : Y}
    (hf : ∀ θ, 0 ≤ f y θ) : 0 ≤ mixingDensity f G y :=
  integral_nonneg hf

/-- Uniform pointwise lower bound on `ProbabilityTheory.mixingDensity` when
$\theta \mapsto f(y, \theta)$ is $G$-integrable and bounded below by $c$. -/
theorem le_mixingDensity_of_forall_le {f : Y → Θ → ℝ} {G : ProbabilityMeasure Θ} {y : Y} {c : ℝ}
    (hc : ∀ θ, c ≤ f y θ) (hf : Integrable (f y) (G : Measure Θ)) :
    c ≤ mixingDensity f G y := by
  have hconst : ∫ _ : Θ, c ∂(G : Measure Θ) = c := by simp
  exact hconst ▸ integral_mono (integrable_const c) hf hc

/-- Uniform pointwise upper bound on `ProbabilityTheory.mixingDensity` when
$\theta \mapsto f(y, \theta)$ is $G$-integrable and bounded above by $c$. -/
theorem mixingDensity_le_of_forall_le {f : Y → Θ → ℝ} {G : ProbabilityMeasure Θ} {y : Y} {c : ℝ}
    (hc : ∀ θ, f y θ ≤ c) (hf : Integrable (f y) (G : Measure Θ)) :
    mixingDensity f G y ≤ c := by
  have hconst : ∫ _ : Θ, c ∂(G : Measure Θ) = c := by simp
  exact hconst ▸ integral_mono hf (integrable_const c) hc

/-- Plug-in posterior expectation
$\mathbb{E}_G[\psi(\Theta) \mid Y = y] :=
(\int_\Theta \psi(\theta) f(y, \theta)\,\mathrm{d}G(\theta)) / f_G(y)$
of a real-valued functional $\psi : \Theta \to \mathbb{R}$ given observation $y$ under mixing law
$G$ (taking value $0$ when $f_G(y) = 0$). -/
noncomputable def mixturePosteriorMean (f : Y → Θ → ℝ) (G : ProbabilityMeasure Θ)
    (ψ : Θ → ℝ) (y : Y) : ℝ :=
  (∫ θ, ψ θ * f y θ ∂(G : Measure Θ)) / mixingDensity f G y

/-- Function-level unfolding equation for `ProbabilityTheory.mixturePosteriorMean`. -/
lemma mixturePosteriorMean_def (f : Y → Θ → ℝ) (G : ProbabilityMeasure Θ) (ψ : Θ → ℝ) :
    mixturePosteriorMean f G ψ =
      fun y ↦ (∫ θ, ψ θ * f y θ ∂(G : Measure Θ)) / mixingDensity f G y := rfl

/-- Pointwise evaluation equation for `ProbabilityTheory.mixturePosteriorMean`. -/
lemma mixturePosteriorMean_apply (f : Y → Θ → ℝ) (G : ProbabilityMeasure Θ) (ψ : Θ → ℝ) (y : Y) :
    mixturePosteriorMean f G ψ y =
      (∫ θ, ψ θ * f y θ ∂(G : Measure Θ)) / mixingDensity f G y := rfl

/-- Under a Dirac mixing probability measure $\delta_{\theta_0}$ on a measurable-singleton space,
the posterior expectation of $\psi$ equals $\psi(\theta_0)$ whenever $f(y, \theta_0) \ne 0$. -/
theorem mixturePosteriorMean_dirac [MeasurableSingletonClass Θ] {f : Y → Θ → ℝ} {θ₀ : Θ} {y : Y}
    (ψ : Θ → ℝ) (hfy : f y θ₀ ≠ 0) :
    mixturePosteriorMean f (diracProba θ₀) ψ y = ψ θ₀ := by
  rw [mixturePosteriorMean_apply, mixingDensity_dirac]
  change (∫ θ, ψ θ * f y θ ∂Measure.dirac θ₀) / f y θ₀ = ψ θ₀
  rw [integral_dirac (fun θ ↦ ψ θ * f y θ) θ₀, mul_div_cancel_right₀ _ hfy]

/-- Without `MeasurableSingletonClass Θ`, measurability of $f(y, \cdot)$ and $\psi$ evaluates the
posterior expectation under $\delta_{\theta_0}$ to $\psi(\theta_0)$ whenever
$f(y, \theta_0) \ne 0$. -/
theorem mixturePosteriorMean_dirac' {f : Y → Θ → ℝ} {ψ : Θ → ℝ} {θ₀ : Θ} {y : Y}
    (hf : Measurable (f y)) (hψ : Measurable ψ) (hfy : f y θ₀ ≠ 0) :
    mixturePosteriorMean f (diracProba θ₀) ψ y = ψ θ₀ := by
  have hprod : StronglyMeasurable fun θ ↦ ψ θ * f y θ := (hψ.mul hf).stronglyMeasurable
  rw [mixturePosteriorMean_apply, mixingDensity_dirac' hf]
  change (∫ θ, ψ θ * f y θ ∂Measure.dirac θ₀) / f y θ₀ = ψ θ₀
  rw [integral_dirac' (fun θ ↦ ψ θ * f y θ) θ₀ hprod, mul_div_cancel_right₀ _ hfy]

/-- Mixture identifiability of a component kernel $f : Y \to \Theta \to \mathbb{R}$: equality of
marginal mixture densities $f_{G_1} = f_{G_2}$ forces equality of mixing probability measures
$G_1 = G_2$. -/
def IsMixtureIdentifiable (f : Y → Θ → ℝ) : Prop :=
  ∀ G₁ G₂ : ProbabilityMeasure Θ, mixingDensity f G₁ = mixingDensity f G₂ → G₁ = G₂

/-- Unfolding equation for `ProbabilityTheory.IsMixtureIdentifiable`. -/
lemma isMixtureIdentifiable_def (f : Y → Θ → ℝ) :
    IsMixtureIdentifiable f =
      (∀ G₁ G₂ : ProbabilityMeasure Θ, mixingDensity f G₁ = mixingDensity f G₂ → G₁ = G₂) := rfl

/-- Characterization of `ProbabilityTheory.IsMixtureIdentifiable` by injectivity of
`ProbabilityTheory.mixingDensity`. -/
@[simp, grind =]
lemma isMixtureIdentifiable_iff {f : Y → Θ → ℝ} :
    IsMixtureIdentifiable f ↔
      ∀ G₁ G₂ : ProbabilityMeasure Θ, mixingDensity f G₁ = mixingDensity f G₂ → G₁ = G₂ :=
  Iff.rfl

end MixingDensity

/-! ### Finite-sample mixture likelihood, log-likelihood, and Kiefer--Wolfowitz GMLE -/

section SampleLikelihood

variable {ι Y Θ : Type*} [Fintype ι] [MeasurableSpace Θ]

/-- Finite-sample marginal mixture likelihood $L_\iota(G; y) := \prod_{i \in \iota} f_G(y_i)$ of a
mixing probability measure $G$ given observations $y : \iota \to Y$. -/
noncomputable def mixtureLikelihood (f : Y → Θ → ℝ) (y : ι → Y) (G : ProbabilityMeasure Θ) : ℝ :=
  ∏ i, mixingDensity f G (y i)

/-- Unfolding equation for `ProbabilityTheory.mixtureLikelihood`. -/
lemma mixtureLikelihood_def (f : Y → Θ → ℝ) (y : ι → Y) (G : ProbabilityMeasure Θ) :
    mixtureLikelihood f y G = ∏ i, mixingDensity f G (y i) := rfl

/-- On an empty sample index type, the mixture likelihood equals $1$. -/
@[simp, grind =]
lemma mixtureLikelihood_of_isEmpty [IsEmpty ι] (f : Y → Θ → ℝ) (y : ι → Y)
    (G : ProbabilityMeasure Θ) : mixtureLikelihood f y G = 1 := by
  simp [mixtureLikelihood_def]

/-- Nonnegativity of `ProbabilityTheory.mixtureLikelihood` when all component densities at the
observed sample points are nonnegative. -/
theorem mixtureLikelihood_nonneg {f : Y → Θ → ℝ} {y : ι → Y} (G : ProbabilityMeasure Θ)
    (hf : ∀ i θ, 0 ≤ f (y i) θ) : 0 ≤ mixtureLikelihood f y G :=
  Finset.prod_nonneg fun i _ ↦ mixingDensity_nonneg (hf i)

/-- Finite-sample marginal mixture log-likelihood
$\ell_\iota(G; y) := \sum_{i \in \iota} \log f_G(y_i)$ of a mixing probability measure $G$. -/
noncomputable def mixtureLogLikelihood (f : Y → Θ → ℝ) (y : ι → Y)
    (G : ProbabilityMeasure Θ) : ℝ :=
  ∑ i, Real.log (mixingDensity f G (y i))

/-- Unfolding equation for `ProbabilityTheory.mixtureLogLikelihood`. -/
lemma mixtureLogLikelihood_def (f : Y → Θ → ℝ) (y : ι → Y) (G : ProbabilityMeasure Θ) :
    mixtureLogLikelihood f y G = ∑ i, Real.log (mixingDensity f G (y i)) := rfl

/-- Exponentiating `ProbabilityTheory.mixtureLogLikelihood` recovers
`ProbabilityTheory.mixtureLikelihood` whenever every fitted sample mixture density is strictly
positive. -/
theorem exp_mixtureLogLikelihood {f : Y → Θ → ℝ} {y : ι → Y} {G : ProbabilityMeasure Θ}
    (hpos : ∀ i, 0 < mixingDensity f G (y i)) :
    Real.exp (mixtureLogLikelihood f y G) = mixtureLikelihood f y G := by
  rw [mixtureLogLikelihood_def, mixtureLikelihood_def, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ Real.exp_log (hpos i)

/-- Kiefer--Wolfowitz generalized maximum likelihood estimator (`IsGMLE`) property: $G$ maximizes
`ProbabilityTheory.mixtureLikelihood` over all mixing probability measures on $\Theta$. -/
def IsGMLE (f : Y → Θ → ℝ) (y : ι → Y) (G : ProbabilityMeasure Θ) : Prop :=
  ∀ H : ProbabilityMeasure Θ, mixtureLikelihood f y H ≤ mixtureLikelihood f y G

/-- Unfolding equation for `ProbabilityTheory.IsGMLE`. -/
lemma isGMLE_def (f : Y → Θ → ℝ) (y : ι → Y) (G : ProbabilityMeasure Θ) :
    IsGMLE f y G =
      (∀ H : ProbabilityMeasure Θ, mixtureLikelihood f y H ≤ mixtureLikelihood f y G) := rfl

/-- Characterization of `ProbabilityTheory.IsGMLE` by global optimality of
`ProbabilityTheory.mixtureLikelihood`. -/
@[grind =]
lemma isGMLE_iff {f : Y → Θ → ℝ} {y : ι → Y} {G : ProbabilityMeasure Θ} :
    IsGMLE f y G ↔
      ∀ H : ProbabilityMeasure Θ, mixtureLikelihood f y H ≤ mixtureLikelihood f y G :=
  Iff.rfl

/-- Every mixing probability measure is vacuously a GMLE on an empty sample index type. -/
@[simp]
lemma isGMLE_of_isEmpty [IsEmpty ι] (f : Y → Θ → ℝ) (y : ι → Y) (G : ProbabilityMeasure Θ) :
    IsGMLE f y G := fun H ↦ by simp [mixtureLikelihood_of_isEmpty]

/-- When component densities at the sample points are nonnegative and some mixing probability
measure achieves strictly positive fitted densities across the sample, every GMLE has strictly
positive mixture likelihood. -/
theorem IsGMLE.mixtureLikelihood_pos {f : Y → Θ → ℝ} {y : ι → Y} {G : ProbabilityMeasure Θ}
    (hG : IsGMLE f y G) (hpos : ∃ H : ProbabilityMeasure Θ, ∀ i, 0 < mixingDensity f H (y i)) :
    0 < mixtureLikelihood f y G := by
  rcases hpos with ⟨H, hH⟩
  have hH_pos : 0 < mixtureLikelihood f y H :=
    Finset.prod_pos fun i _ ↦ hH i
  exact hH_pos.trans_le (hG H)

/-- When component densities at the sample points are nonnegative and some mixing probability
measure achieves strictly positive fitted densities across the sample, every GMLE assigns strictly
positive fitted mixture density to every sample observation. -/
theorem IsGMLE.mixingDensity_pos {f : Y → Θ → ℝ} {y : ι → Y} {G : ProbabilityMeasure Θ}
    (hG : IsGMLE f y G) (hf_nn : ∀ i θ, 0 ≤ f (y i) θ)
    (hpos : ∃ H : ProbabilityMeasure Θ, ∀ i, 0 < mixingDensity f H (y i)) (i : ι) :
    0 < mixingDensity f G (y i) := by
  have hlik_pos : 0 < mixtureLikelihood f y G := hG.mixtureLikelihood_pos hpos
  have h_nn : 0 ≤ mixingDensity f G (y i) := mixingDensity_nonneg (hf_nn i)
  refine lt_of_le_of_ne h_nn fun hzero ↦ ?_
  have hprod_zero : mixtureLikelihood f y G = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hzero.symm
  exact hlik_pos.ne' hprod_zero

/-- Under nonnegative sample component densities and existence of a positive-density mixing law,
`ProbabilityTheory.IsGMLE` is equivalent to strict positivity of all fitted sample densities of $G$
together with log-likelihood optimality over all positive-density mixing laws. -/
theorem isGMLE_iff_forall_mixtureLogLikelihood_le {f : Y → Θ → ℝ} {y : ι → Y}
    {G : ProbabilityMeasure Θ} (hf_nn : ∀ i θ, 0 ≤ f (y i) θ)
    (hpos : ∃ H : ProbabilityMeasure Θ, ∀ i, 0 < mixingDensity f H (y i)) :
    IsGMLE f y G ↔
      (∀ i, 0 < mixingDensity f G (y i)) ∧
        ∀ H : ProbabilityMeasure Θ,
          (∀ i, 0 < mixingDensity f H (y i)) →
            mixtureLogLikelihood f y H ≤ mixtureLogLikelihood f y G := by
  constructor
  · intro hG
    have hG_pos : ∀ i, 0 < mixingDensity f G (y i) := hG.mixingDensity_pos hf_nn hpos
    refine ⟨hG_pos, fun H hH_pos ↦ ?_⟩
    rw [← Real.exp_le_exp, exp_mixtureLogLikelihood hH_pos, exp_mixtureLogLikelihood hG_pos]
    exact hG H
  · rintro ⟨hG_pos, hlog⟩ H
    by_cases hH_pos : ∀ i, 0 < mixingDensity f H (y i)
    · rw [← exp_mixtureLogLikelihood hH_pos, ← exp_mixtureLogLikelihood hG_pos, Real.exp_le_exp]
      exact hlog H hH_pos
    · push Not at hH_pos
      rcases hH_pos with ⟨i₀, hi₀⟩
      have hzero : mixingDensity f H (y i₀) = 0 :=
        le_antisymm hi₀ (mixingDensity_nonneg (hf_nn i₀))
      have hH_zero : mixtureLikelihood f y H = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
      rw [hH_zero]
      exact mixtureLikelihood_nonneg G hf_nn

/-! ### Lindsay's fitted-density uniqueness and convexity of the GMLE set -/

/-- **Convexity of the Kiefer--Wolfowitz GMLE set**: under nonnegative integrable sample component
densities and existence of a positive-density mixing law, any convex combination
`G₁.convexComb hab G₂` of two GMLEs is again a GMLE. -/
theorem IsGMLE.convexComb {f : Y → Θ → ℝ} {y : ι → Y} {G₁ G₂ : ProbabilityMeasure Θ}
    {a b : ℝ≥0∞} (hab : a + b = 1)
    (hf₁ : ∀ i, Integrable (f (y i)) (G₁ : Measure Θ))
    (hf₂ : ∀ i, Integrable (f (y i)) (G₂ : Measure Θ))
    (hf_nn : ∀ i θ, 0 ≤ f (y i) θ)
    (hpos : ∃ H : ProbabilityMeasure Θ, ∀ i, 0 < mixingDensity f H (y i))
    (hG₁ : IsGMLE f y G₁) (hG₂ : IsGMLE f y G₂) :
    IsGMLE f y (G₁.convexComb hab G₂) := by
  have ha_top : a ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).1
  have hb_top : b ≠ ∞ := (ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)).2
  have hab_real : a.toReal + b.toReal = 1 := by
    rw [← ENNReal.toReal_add ha_top hb_top, hab, ENNReal.toReal_one]
  obtain ⟨h₁_pos, h₁_log⟩ := (isGMLE_iff_forall_mixtureLogLikelihood_le hf_nn hpos).mp hG₁
  obtain ⟨h₂_pos, h₂_log⟩ := (isGMLE_iff_forall_mixtureLogLikelihood_le hf_nn hpos).mp hG₂
  have hM_pos : ∀ i, 0 < mixingDensity f (G₁.convexComb hab G₂) (y i) := fun i ↦ by
    rw [mixingDensity_convexComb hab (hf₁ i) (hf₂ i)]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := a)) with ha0 | ha_pos
    · have hb1 : b.toReal = 1 := by linarith
      rw [← ha0, hb1]
      linarith [h₂_pos i]
    · have hb_nn : 0 ≤ b.toReal * mixingDensity f G₂ (y i) :=
        mul_nonneg ENNReal.toReal_nonneg (h₂_pos i).le
      linarith [mul_pos ha_pos (h₁_pos i), hb_nn]
  have hconc : a.toReal * mixtureLogLikelihood f y G₁ + b.toReal * mixtureLogLikelihood f y G₂ ≤
      mixtureLogLikelihood f y (G₁.convexComb hab G₂) := by
    rw [mixtureLogLikelihood_def, mixtureLogLikelihood_def, mixtureLogLikelihood_def,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mixingDensity_convexComb hab (hf₁ i) (hf₂ i)]
    exact strictConcaveOn_log_Ioi.concaveOn.2 (h₁_pos i) (h₂_pos i)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg hab_real
  refine (isGMLE_iff_forall_mixtureLogLikelihood_le hf_nn hpos).mpr ⟨hM_pos, fun H hH_pos ↦ ?_⟩
  have hle₁ := h₁_log H hH_pos
  have hle₂ := h₂_log H hH_pos
  calc
    mixtureLogLikelihood f y H
      = a.toReal * mixtureLogLikelihood f y H + b.toReal * mixtureLogLikelihood f y H := by
        rw [← add_mul, hab_real, one_mul]
    _ ≤ a.toReal * mixtureLogLikelihood f y G₁ + b.toReal * mixtureLogLikelihood f y G₂ :=
        add_le_add (mul_le_mul_of_nonneg_left hle₁ ENNReal.toReal_nonneg)
          (mul_le_mul_of_nonneg_left hle₂ ENNReal.toReal_nonneg)
    _ ≤ mixtureLogLikelihood f y (G₁.convexComb hab G₂) := hconc

/-- **Lindsay's fitted-density uniqueness theorem**: under nonnegative integrable sample component
densities and existence of a positive-density mixing law, any two GMLEs $G_1$ and $G_2$ induce the
exact same marginal mixture density at every sample observation $y_i$. -/
theorem mixingDensity_eq_of_isGMLE {f : Y → Θ → ℝ} {y : ι → Y} {G₁ G₂ : ProbabilityMeasure Θ}
    (hf₁ : ∀ i, Integrable (f (y i)) (G₁ : Measure Θ))
    (hf₂ : ∀ i, Integrable (f (y i)) (G₂ : Measure Θ))
    (hf_nn : ∀ i θ, 0 ≤ f (y i) θ)
    (hpos : ∃ H : ProbabilityMeasure Θ, ∀ i, 0 < mixingDensity f H (y i))
    (hG₁ : IsGMLE f y G₁) (hG₂ : IsGMLE f y G₂) (i : ι) :
    mixingDensity f G₁ (y i) = mixingDensity f G₂ (y i) := by
  have hab : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  let M : ProbabilityMeasure Θ := G₁.convexComb hab G₂
  have hM : IsGMLE f y M := IsGMLE.convexComb hab hf₁ hf₂ hf_nn hpos hG₁ hG₂
  obtain ⟨h₁_pos, h₁_log⟩ := (isGMLE_iff_forall_mixtureLogLikelihood_le hf_nn hpos).mp hG₁
  obtain ⟨h₂_pos, h₂_log⟩ := (isGMLE_iff_forall_mixtureLogLikelihood_le hf_nn hpos).mp hG₂
  obtain ⟨hM_pos, _⟩ := (isGMLE_iff_forall_mixtureLogLikelihood_le hf_nn hpos).mp hM
  have htoReal : ((2 : ℝ≥0∞)⁻¹).toReal = (2 : ℝ)⁻¹ := by simp
  have hterm_le : ∀ j : ι,
      (2 : ℝ)⁻¹ * Real.log (mixingDensity f G₁ (y j)) +
          (2 : ℝ)⁻¹ * Real.log (mixingDensity f G₂ (y j)) ≤
        Real.log (mixingDensity f M (y j)) := fun j ↦ by
    rw [show mixingDensity f M (y j) =
        (2 : ℝ)⁻¹ * mixingDensity f G₁ (y j) + (2 : ℝ)⁻¹ * mixingDensity f G₂ (y j) by
      rw [mixingDensity_convexComb hab (hf₁ j) (hf₂ j), htoReal]]
    exact strictConcaveOn_log_Ioi.concaveOn.2 (h₁_pos j) (h₂_pos j)
      (by positivity) (by positivity) (by norm_num)
  have hsum_eq :
      ∑ j : ι, ((2 : ℝ)⁻¹ * Real.log (mixingDensity f G₁ (y j)) +
          (2 : ℝ)⁻¹ * Real.log (mixingDensity f G₂ (y j))) =
        ∑ j : ι, Real.log (mixingDensity f M (y j)) := by
    have hsum_le : ∑ j : ι, ((2 : ℝ)⁻¹ * Real.log (mixingDensity f G₁ (y j)) +
        (2 : ℝ)⁻¹ * Real.log (mixingDensity f G₂ (y j))) ≤
          mixtureLogLikelihood f y M := Finset.sum_le_sum fun j _ ↦ hterm_le j
    have hM_le₁ := h₁_log M hM_pos
    have hM_le₂ := h₂_log M hM_pos
    have hsum_ident : ∑ j : ι, ((2 : ℝ)⁻¹ * Real.log (mixingDensity f G₁ (y j)) +
        (2 : ℝ)⁻¹ * Real.log (mixingDensity f G₂ (y j))) =
          (2 : ℝ)⁻¹ * mixtureLogLikelihood f y G₁ +
            (2 : ℝ)⁻¹ * mixtureLogLikelihood f y G₂ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        mixtureLogLikelihood_def, mixtureLogLikelihood_def]
    rw [ ← mixtureLogLikelihood_def]
    linarith
  have hi_eq : (2 : ℝ)⁻¹ * Real.log (mixingDensity f G₁ (y i)) +
      (2 : ℝ)⁻¹ * Real.log (mixingDensity f G₂ (y i)) =
        Real.log (mixingDensity f M (y i)) :=
    (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hterm_le j).mp hsum_eq i (Finset.mem_univ i)
  by_contra hne
  have hstrict : (2 : ℝ)⁻¹ * Real.log (mixingDensity f G₁ (y i)) +
      (2 : ℝ)⁻¹ * Real.log (mixingDensity f G₂ (y i)) <
        Real.log ((2 : ℝ)⁻¹ * mixingDensity f G₁ (y i) +
          (2 : ℝ)⁻¹ * mixingDensity f G₂ (y i)) :=
    strictConcaveOn_log_Ioi.2 (h₁_pos i) (h₂_pos i) hne
      (by positivity) (by positivity) (by norm_num)
  have hM_eval : mixingDensity f M (y i) =
      (2 : ℝ)⁻¹ * mixingDensity f G₁ (y i) + (2 : ℝ)⁻¹ * mixingDensity f G₂ (y i) := by
    rw [mixingDensity_convexComb hab (hf₁ i) (hf₂ i), htoReal]
  rw [hM_eval] at hi_eq
  exact hstrict.ne hi_eq

/-! ### Kiefer--Wolfowitz and Greenshtein--Ritov posterior self-consistency -/

/-- **Kiefer--Wolfowitz and Greenshtein--Ritov posterior self-consistency (sum form)**: if $G$ is a
GMLE with nonnegative $G$-integrable component densities and strictly positive fitted sample
densities, then for every bounded measurable functional $\psi : \Theta \to \mathbb{R}$, the sum of
plug-in posterior means across the sample equals $|\iota| \int_\Theta \psi\,\mathrm{d}G$. -/
theorem sum_mixturePosteriorMean_eq_card_mul_integral_of_isGMLE {f : Y → Θ → ℝ} {y : ι → Y}
    {G : ProbabilityMeasure Θ} {ψ : Θ → ℝ}
    (hf_nn : ∀ i θ, 0 ≤ f (y i) θ)
    (hf_int : ∀ i, Integrable (f (y i)) (G : Measure Θ))
    (hf_pos : ∀ i, 0 < mixingDensity f G (y i))
    (hG : IsGMLE f y G) (hψ_meas : Measurable ψ) (hψ_bdd : ∃ B, ∀ θ, |ψ θ| ≤ B) :
    ∑ i, mixturePosteriorMean f G ψ (y i) =
      (Fintype.card ι : ℝ) * ∫ θ, ψ θ ∂(G : Measure Θ) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · simp
  obtain ⟨B₀, hB₀⟩ := hψ_bdd
  let B : ℝ := max B₀ 0
  have hB_nn : 0 ≤ B := le_max_right B₀ 0
  have hB : ∀ θ, |ψ θ| ≤ B := fun θ ↦ (hB₀ θ).trans (le_max_left B₀ 0)
  have hψ_int : Integrable ψ (G : Measure Θ) :=
    (integrable_const B).mono' hψ_meas.aestronglyMeasurable
      (ae_of_all _ fun θ ↦ (Real.norm_eq_abs _).trans_le (hB θ))
  let m : ℝ := ∫ θ, ψ θ ∂(G : Measure Θ)
  have hm_abs : |m| ≤ B := by
    calc
      |m| = ‖∫ θ, ψ θ ∂(G : Measure Θ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ θ, ‖ψ θ‖ ∂(G : Measure Θ) := norm_integral_le_integral_norm ψ
      _ ≤ ∫ _ : Θ, B ∂(G : Measure Θ) :=
          integral_mono hψ_int.norm (integrable_const B)
            fun θ ↦ (Real.norm_eq_abs _).trans_le (hB θ)
      _ = B := by simp
  let M : ℝ := 2 * B + 1
  have hM_pos : 0 < M := by positivity
  have hψm_lt : ∀ θ, |ψ θ - m| ≤ 2 * B := fun θ ↦ by
    calc
      |ψ θ - m| ≤ |ψ θ| + |m| := abs_sub _ _
      _ ≤ B + B := add_le_add (hB θ) hm_abs
      _ = 2 * B := by ring
  let a : ι → ℝ := fun i ↦ mixingDensity f G (y i)
  let b : ι → ℝ := fun i ↦ (∫ θ, ψ θ * f (y i) θ ∂(G : Measure Θ)) - m * a i
  have hψf_int : ∀ i, Integrable (fun θ ↦ ψ θ * f (y i) θ) (G : Measure Θ) := fun i ↦
    ((hf_int i).norm.const_mul B).mono'
      (hψ_meas.aestronglyMeasurable.mul (hf_int i).aestronglyMeasurable)
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hB θ) (abs_nonneg _))
  have hpert : ∀ ε : ℝ, |ε| < M⁻¹ →
      ∃ Gε : ProbabilityMeasure Θ, ∀ i, mixingDensity f Gε (y i) = a i + ε * b i := by
    intro ε hε
    let w : Θ → ℝ := fun θ ↦ 1 + ε * (ψ θ - m)
    have hw_meas : Measurable w :=
      measurable_const.add (measurable_const.mul (hψ_meas.sub measurable_const))
    have hw_nn : ∀ θ, 0 ≤ w θ := fun θ ↦ by
      have hmul : |ε * (ψ θ - m)| < 1 := by
        calc
          |ε * (ψ θ - m)| = |ε| * |ψ θ - m| := abs_mul _ _
          _ ≤ |ε| * (2 * B) := mul_le_mul_of_nonneg_left (hψm_lt θ) (abs_nonneg _)
          _ < M⁻¹ * M := by
              rcases eq_or_lt_of_le (abs_nonneg ε) with hε0 | hε_pos
              · rw [← hε0, zero_mul, inv_mul_cancel₀ hM_pos.ne']; exact zero_lt_one
              · calc
                  |ε| * (2 * B) < |ε| * M :=
                    mul_lt_mul_of_pos_left (by dsimp [M]; linarith) hε_pos
                  _ < M⁻¹ * M := mul_lt_mul_of_pos_right hε hM_pos
          _ = 1 := inv_mul_cancel₀ hM_pos.ne'
      linarith [(abs_lt.mp hmul).1]
    have hw_int : Integrable w (G : Measure Θ) :=
      (integrable_const 1).add ((hψ_int.sub (integrable_const m)).const_mul ε)
    have hw_mass : ∫ θ, w θ ∂(G : Measure Θ) = 1 := by
      have hsub : ∫ θ, (ψ θ - m) ∂(G : Measure Θ) = 0 := by
        rw [integral_sub hψ_int (integrable_const m)]
        simp [m]
      calc
        ∫ θ, w θ ∂(G : Measure Θ)
          = (∫ _ : Θ, (1 : ℝ) ∂(G : Measure Θ)) +
              ∫ θ, ε * (ψ θ - m) ∂(G : Measure Θ) :=
            integral_add (integrable_const 1)
              ((hψ_int.sub (integrable_const m)).const_mul ε)
        _ = 1 + ε * ∫ θ, (ψ θ - m) ∂(G : Measure Θ) := by simp [integral_const_mul]
        _ = 1 := by rw [hsub, mul_zero, add_zero]
    let μ_ε : Measure Θ := (G : Measure Θ).withDensity fun θ ↦ ENNReal.ofReal (w θ)
    have hprob_ε : IsProbabilityMeasure μ_ε := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all _ hw_nn), hw_mass,
        ENNReal.ofReal_one]
    let Gε : ProbabilityMeasure Θ := ⟨μ_ε, hprob_ε⟩
    refine ⟨Gε, fun i ↦ ?_⟩
    rw [mixingDensity_apply]
    change ∫ θ, f (y i) θ ∂μ_ε = a i + ε * b i
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun θ ↦ (ENNReal.ofReal (w θ)).toReal • f (y i) θ) =
        fun θ ↦ f (y i) θ + ε * (ψ θ * f (y i) θ - m * f (y i) θ) := by
      ext θ
      rw [ENNReal.toReal_ofReal (hw_nn θ), smul_eq_mul]
      ring
    have hdiff_int : Integrable (fun θ ↦ ψ θ * f (y i) θ - m * f (y i) θ) (G : Measure Θ) :=
      (hψf_int i).sub ((hf_int i).const_mul m)
    have hε_int : Integrable (fun θ ↦ ε * (ψ θ * f (y i) θ - m * f (y i) θ)) (G : Measure Θ) :=
      hdiff_int.const_mul ε
    rw [hcongr, integral_add (hf_int i) hε_int, integral_const_mul,
      integral_sub (hψf_int i) ((hf_int i).const_mul m), integral_const_mul]
    rfl
  obtain ⟨_, hG_log⟩ :=
    (isGMLE_iff_forall_mixtureLogLikelihood_le hf_nn ⟨G, hf_pos⟩).mp hG
  let g : ℝ → ℝ := fun ε ↦ ∑ i, Real.log (a i + ε * b i)
  have hg0 : g 0 = mixtureLogLikelihood f y G := by
    simp [g, a, mixtureLogLikelihood_def]
  have hnhds_M : ∀ᶠ ε : ℝ in 𝓝 0, |ε| < M⁻¹ := by
    have hcont : Continuous fun ε : ℝ ↦ |ε| := continuous_abs
    exact hcont.tendsto' 0 0 abs_zero (Iio_mem_nhds (inv_pos.mpr hM_pos))
  have hnhds_pos : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i : ι, 0 < a i + ε * b i := by
    rw [eventually_all]
    intro i
    have hcont : Continuous fun ε : ℝ ↦ a i + ε * b i :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact hcont.tendsto' 0 (a i) (by simp) (Ioi_mem_nhds (hf_pos i))
  have hloc : IsLocalMax g 0 := by
    filter_upwards [hnhds_M, hnhds_pos] with ε hεM hεpos
    obtain ⟨Gε, hGε⟩ := hpert ε hεM
    have hGε_pos : ∀ i, 0 < mixingDensity f Gε (y i) := fun i ↦ by
      rw [hGε i]; exact hεpos i
    have hgε : g ε = mixtureLogLikelihood f y Gε := by
      simp [g, mixtureLogLikelihood_def, hGε]
    rw [hgε, hg0]
    exact hG_log Gε hGε_pos
  have hderiv : HasDerivAt g (∑ i, b i / a i) 0 := by
    have hsum : HasDerivAt (∑ i : ι, fun ε : ℝ ↦ Real.log (a i + ε * b i))
        (∑ i : ι, b i / a i) 0 :=
      HasDerivAt.sum fun i _ ↦ by
        have hlin : HasDerivAt (fun ε : ℝ ↦ a i + ε * b i) (b i) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b i)).const_add (a i)
        simpa [a] using hlin.log (by simpa [a] using (hf_pos i).ne')
    have hfun : (∑ i : ι, fun ε : ℝ ↦ Real.log (a i + ε * b i)) = g := by
      ext ε
      simp [g]
    rwa [hfun] at hsum
  have hzero : ∑ i, b i / a i = 0 := hloc.hasDerivAt_eq_zero hderiv
  have hterm : ∀ i, b i / a i = mixturePosteriorMean f G ψ (y i) - m := fun i ↦ by
    have hai : a i ≠ 0 := (hf_pos i).ne'
    dsimp [b, a]
    rw [sub_div, mul_div_cancel_right₀ m hai, ← mixturePosteriorMean_apply]
  have hsum_sub : (∑ i, mixturePosteriorMean f G ψ (y i)) - (Fintype.card ι : ℝ) * m = 0 := by
    simpa [hterm, Finset.sum_sub_distrib] using hzero
  linarith

/-- **Kiefer--Wolfowitz and Greenshtein--Ritov posterior self-consistency (empirical-average
form)**: on a nonempty finite sample, the sample average of plug-in posterior expectations of a
bounded measurable functional $\psi$ under a GMLE $G$ equals the prior expectation
$\int_\Theta \psi\,\mathrm{d}G$. -/
theorem avg_mixturePosteriorMean_eq_integral_of_isGMLE [Nonempty ι] {f : Y → Θ → ℝ} {y : ι → Y}
    {G : ProbabilityMeasure Θ} {ψ : Θ → ℝ}
    (hf_nn : ∀ i θ, 0 ≤ f (y i) θ)
    (hf_int : ∀ i, Integrable (f (y i)) (G : Measure Θ))
    (hf_pos : ∀ i, 0 < mixingDensity f G (y i))
    (hG : IsGMLE f y G) (hψ_meas : Measurable ψ) (hψ_bdd : ∃ B, ∀ θ, |ψ θ| ≤ B) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, mixturePosteriorMean f G ψ (y i) =
      ∫ θ, ψ θ ∂(G : Measure Θ) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_mixturePosteriorMean_eq_card_mul_integral_of_isGMLE hf_nn hf_int hf_pos hG
    hψ_meas hψ_bdd, inv_mul_cancel_left₀ hcard]

end SampleLikelihood

/-! ### Weak-convergence plug-in consistency and population Gibbs--Jensen optimality -/

section WeakConvergenceAndGibbs

/-- **Weak-convergence plug-in consistency**: if $(G_\gamma)$ converges weakly to $G$ in
`MeasureTheory.ProbabilityMeasure` on a topological space $\Theta$ with an opens-measurable
$\sigma$-algebra, then $\int_\Theta \eta\,\mathrm{d}G_\gamma \to \int_\Theta \eta\,\mathrm{d}G$ for
every continuous real-valued functional $\eta$ with bounded range. -/
theorem tendsto_integral_of_tendsto_probabilityMeasure {γ Θ : Type*} [TopologicalSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] {F : Filter γ}
    {Gn : γ → ProbabilityMeasure Θ} {G : ProbabilityMeasure Θ} {η : Θ → ℝ}
    (hη_cont : Continuous η) (hη_bdd : Bornology.IsBounded (Set.range η))
    (hGn : Tendsto Gn F (𝓝 G)) :
    Tendsto (fun a ↦ ∫ θ, η θ ∂(Gn a : Measure Θ)) F (𝓝 (∫ θ, η θ ∂(G : Measure Θ))) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp hη_bdd
  let ηBcf : BoundedContinuousFunction Θ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup η hη_cont C fun θ ↦ by
      simpa [dist_zero_right] using hC (Set.mem_range_self θ)
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hGn) ηBcf

/-- **Population Gibbs--Jensen mixture log-likelihood inequality**: if $f_G \ge 0$ integrates to
$1$ under $\mu$, $f_H \ge 0$ belongs to $L^1(\mu)$ with $\int_Y f_H\,\mathrm{d}\mu \le 1$,
$f_H(y) > 0$ whenever $f_G(y) > 0$, and both log-weighted densities $(\log f_H) f_G$ and
$(\log f_G) f_G$ are $\mu$-integrable, then
$\int_Y (\log f_H(y)) f_G(y)\,\mathrm{d}\mu \le \int_Y (\log f_G(y)) f_G(y)\,\mathrm{d}\mu$. -/
theorem integral_log_mixingDensity_le {Y Θ : Type*} [MeasurableSpace Y] [MeasurableSpace Θ]
    {μ : Measure Y} {f : Y → Θ → ℝ} {G H : ProbabilityMeasure Θ}
    (hG_nn : ∀ y, 0 ≤ mixingDensity f G y)
    (hH_nn : ∀ y, 0 ≤ mixingDensity f H y)
    (hGH_pos : ∀ y, 0 < mixingDensity f G y → 0 < mixingDensity f H y)
    (hG_mass : ∫ y, mixingDensity f G y ∂μ = 1)
    (hH_int : Integrable (fun y ↦ mixingDensity f H y) μ)
    (hH_mass : ∫ y, mixingDensity f H y ∂μ ≤ 1)
    (hlogH_int : Integrable (fun y ↦ Real.log (mixingDensity f H y) * mixingDensity f G y) μ)
    (hlogG_int : Integrable (fun y ↦ Real.log (mixingDensity f G y) * mixingDensity f G y) μ) :
    ∫ y, Real.log (mixingDensity f H y) * mixingDensity f G y ∂μ ≤
      ∫ y, Real.log (mixingDensity f G y) * mixingDensity f G y ∂μ := by
  have hG_int : Integrable (fun y ↦ mixingDensity f G y) μ := by
    by_contra hni
    rw [integral_undef hni] at hG_mass
    exact zero_ne_one hG_mass
  have hpt : ∀ y,
      Real.log (mixingDensity f H y) * mixingDensity f G y -
          Real.log (mixingDensity f G y) * mixingDensity f G y ≤
        mixingDensity f H y - mixingDensity f G y := fun y ↦ by
    rcases eq_or_lt_of_le (hG_nn y) with hg0 | hg_pos
    · simp [← hg0, hH_nn y]
    · have hh_pos : 0 < mixingDensity f H y := hGH_pos y hg_pos
      have hlog := Real.log_le_sub_one_of_pos (div_pos hh_pos hg_pos)
      rw [Real.log_div hh_pos.ne' hg_pos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_right hlog hg_pos.le
      calc
        Real.log (mixingDensity f H y) * mixingDensity f G y -
            Real.log (mixingDensity f G y) * mixingDensity f G y
          = (Real.log (mixingDensity f H y) - Real.log (mixingDensity f G y)) *
              mixingDensity f G y := by ring
        _ ≤ (mixingDensity f H y / mixingDensity f G y - 1) * mixingDensity f G y := hmul
        _ = mixingDensity f H y - mixingDensity f G y := by
            rw [sub_mul, div_mul_cancel₀ _ hg_pos.ne', one_mul]
  have hint_le :
      ∫ y, (Real.log (mixingDensity f H y) * mixingDensity f G y -
          Real.log (mixingDensity f G y) * mixingDensity f G y) ∂μ ≤
        ∫ y, (mixingDensity f H y - mixingDensity f G y) ∂μ :=
    integral_mono (hlogH_int.sub hlogG_int) (hH_int.sub hG_int) hpt
  rw [integral_sub hlogH_int hlogG_int, integral_sub hH_int hG_int, hG_mass] at hint_le
  linarith

/-- Specialization of `ProbabilityTheory.integral_log_mixingDensity_le` to nonnegative component
kernels $f(y, \theta) \ge 0$. -/
theorem integral_log_mixingDensity_le_of_nonneg {Y Θ : Type*} [MeasurableSpace Y]
    [MeasurableSpace Θ] {μ : Measure Y} {f : Y → Θ → ℝ} {G H : ProbabilityMeasure Θ}
    (hf_nn : ∀ y θ, 0 ≤ f y θ)
    (hGH_pos : ∀ y, 0 < mixingDensity f G y → 0 < mixingDensity f H y)
    (hG_mass : ∫ y, mixingDensity f G y ∂μ = 1)
    (hH_int : Integrable (fun y ↦ mixingDensity f H y) μ)
    (hH_mass : ∫ y, mixingDensity f H y ∂μ ≤ 1)
    (hlogH_int : Integrable (fun y ↦ Real.log (mixingDensity f H y) * mixingDensity f G y) μ)
    (hlogG_int : Integrable (fun y ↦ Real.log (mixingDensity f G y) * mixingDensity f G y) μ) :
    ∫ y, Real.log (mixingDensity f H y) * mixingDensity f G y ∂μ ≤
      ∫ y, Real.log (mixingDensity f G y) * mixingDensity f G y ∂μ :=
  integral_log_mixingDensity_le (fun y ↦ mixingDensity_nonneg (hf_nn y))
    (fun y ↦ mixingDensity_nonneg (hf_nn y)) hGH_pos hG_mass hH_int hH_mass hlogH_int hlogG_int

end WeakConvergenceAndGibbs

/-! ### Degenerate zero-likelihood sharpness and single-trial Bernoulli mixtures -/

section Witnesses

/-- **Sharpness of the positive-likelihood hypothesis in Lindsay's theorem**: when
$\max_H L_\iota(H; y) = 0$, two GMLEs with nonnegative integrable component densities can induce
strictly distinct fitted mixture densities at an observed sample point. -/
theorem exists_isGMLE_mixingDensity_ne_of_zero_likelihood :
    ∃ (f : Bool → Bool → ℝ) (y : Bool → Bool) (G₁ G₂ : ProbabilityMeasure Bool),
      (∀ i θ, 0 ≤ f (y i) θ) ∧
      (∀ i, Integrable (f (y i)) (G₁ : Measure Bool)) ∧
      (∀ i, Integrable (f (y i)) (G₂ : Measure Bool)) ∧
      (∀ H : ProbabilityMeasure Bool, mixtureLikelihood f y H = 0) ∧
      IsGMLE f y G₁ ∧ IsGMLE f y G₂ ∧
      ∃ i, mixingDensity f G₁ (y i) ≠ mixingDensity f G₂ (y i) := by
  let f : Bool → Bool → ℝ := fun b θ ↦ if b then (if θ then 1 else 0) else 0
  have h0 : ∀ K : ProbabilityMeasure Bool, mixtureLikelihood f id K = 0 := fun K ↦
    Finset.prod_eq_zero (Finset.mem_univ false) (by simp [mixingDensity_apply, f])
  refine ⟨f, id, diracProba true, diracProba false, ?_, fun _ ↦ Integrable.of_finite,
    fun _ ↦ Integrable.of_finite, h0, fun H ↦ by simp [h0], fun H ↦ by simp [h0], ⟨true, ?_⟩⟩
  · intro i θ; cases i <;> cases θ <;> simp [f]
  · simp [f]

/-- Single-trial Bernoulli component density kernel $f_{\mathrm{Bern}}(b, \theta)$ on `Bool` and
`unitInterval`, equal to $\theta$ at `true` and $1 - \theta$ at `false`. -/
def bernoulliMixtureKernel (b : Bool) (θ : unitInterval) : ℝ :=
  if b then (θ : ℝ) else 1 - (θ : ℝ)

/-- Unfolding equation for `ProbabilityTheory.bernoulliMixtureKernel`. -/
lemma bernoulliMixtureKernel_def (b : Bool) (θ : unitInterval) :
    bernoulliMixtureKernel b θ = if b then (θ : ℝ) else 1 - (θ : ℝ) := rfl

/-- Evaluation of `ProbabilityTheory.bernoulliMixtureKernel` at `true`. -/
@[simp, grind =]
lemma bernoulliMixtureKernel_true (θ : unitInterval) :
    bernoulliMixtureKernel true θ = (θ : ℝ) := rfl

/-- Evaluation of `ProbabilityTheory.bernoulliMixtureKernel` at `false`. -/
@[simp, grind =]
lemma bernoulliMixtureKernel_false (θ : unitInterval) :
    bernoulliMixtureKernel false θ = 1 - (θ : ℝ) := rfl

/-- Pointwise nonnegativity of `ProbabilityTheory.bernoulliMixtureKernel` on `unitInterval`. -/
theorem bernoulliMixtureKernel_nonneg (b : Bool) (θ : unitInterval) :
    0 ≤ bernoulliMixtureKernel b θ := by
  cases b
  · exact sub_nonneg.mpr θ.property.2
  · exact θ.property.1

private lemma integrable_coe_unitInterval (G : ProbabilityMeasure unitInterval) :
    Integrable (fun θ : unitInterval ↦ (θ : ℝ)) (G : Measure unitInterval) :=
  (integrable_const (1 : ℝ)).mono' measurable_subtypeVal.aestronglyMeasurable
    (ae_of_all _ fun θ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg θ.property.1]; exact θ.property.2)

/-- Marginal mixture density of `ProbabilityTheory.bernoulliMixtureKernel` at `true` equals the
mixing mean $\int_{[0, 1]} \theta\,\mathrm{d}G(\theta)$. -/
@[simp, grind =]
lemma mixingDensity_bernoulliMixtureKernel_true (G : ProbabilityMeasure unitInterval) :
    mixingDensity bernoulliMixtureKernel G true =
      ∫ θ : unitInterval, (θ : ℝ) ∂(G : Measure unitInterval) := rfl

/-- Marginal mixture density of `ProbabilityTheory.bernoulliMixtureKernel` at `false` equals
$1 - \int_{[0, 1]} \theta\,\mathrm{d}G(\theta)$. -/
@[simp, grind =]
lemma mixingDensity_bernoulliMixtureKernel_false (G : ProbabilityMeasure unitInterval) :
    mixingDensity bernoulliMixtureKernel G false =
      1 - ∫ θ : unitInterval, (θ : ℝ) ∂(G : Measure unitInterval) := by
  rw [mixingDensity_apply]
  simp only [bernoulliMixtureKernel_false]
  rw [integral_sub (integrable_const (1 : ℝ)) (integrable_coe_unitInterval G)]
  simp

/-- **Non-identifiability of single-trial Bernoulli mixtures**: distinct mixing probability
measures on `unitInterval` ($\delta_{1/2}$ and $\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1$) induce
identical marginal Bernoulli probabilities, so `ProbabilityTheory.bernoulliMixtureKernel` is not
mixture-identifiable. -/
theorem not_isMixtureIdentifiable_bernoulliMixtureKernel :
    ¬ IsMixtureIdentifiable bernoulliMixtureKernel := by
  intro hIdent
  let halfPt : unitInterval := ⟨(2 : ℝ)⁻¹, by constructor <;> norm_num⟩
  let hab : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  let G₁ : ProbabilityMeasure unitInterval := diracProba halfPt
  let G₂ : ProbabilityMeasure unitInterval :=
    (diracProba (0 : unitInterval)).convexComb hab (diracProba (1 : unitInterval))
  have hmean₂ : ∫ θ : unitInterval, (θ : ℝ) ∂(G₂ : Measure unitInterval) = (2 : ℝ)⁻¹ := by
    have hconv := mixingDensity_convexComb (f := bernoulliMixtureKernel) (y := true)
      (G₁ := diracProba (0 : unitInterval)) (G₂ := diracProba (1 : unitInterval)) hab
      (integrable_coe_unitInterval (diracProba (0 : unitInterval)))
      (integrable_coe_unitInterval (diracProba (1 : unitInterval)))
    change mixingDensity bernoulliMixtureKernel G₂ true = _ at hconv
    rw [mixingDensity_bernoulliMixtureKernel_true] at hconv
    simpa using hconv
  have hdens : mixingDensity bernoulliMixtureKernel G₁ =
      mixingDensity bernoulliMixtureKernel G₂ := by
    ext b; cases b <;> simp [G₁, halfPt, hmean₂]
  have hmeas_eq := congrArg (fun μ : ProbabilityMeasure unitInterval ↦
    (μ : Measure unitInterval) {(0 : unitInterval)}) (hIdent G₁ G₂ hdens)
  have h0_ne : (0 : unitInterval) ≠ halfPt := fun h0 ↦ by
    have hval := congrArg Subtype.val h0; norm_num [halfPt] at hval
  have h₁_zero : (G₁ : Measure unitInterval) {(0 : unitInterval)} = 0 := by
    simp [G₁, diracProba, h0_ne]
  have h₂_pos : (G₂ : Measure unitInterval) {(0 : unitInterval)} = (2 : ℝ≥0∞)⁻¹ := by
    rw [ProbabilityMeasure.toMeasure_convexComb, add_apply, smul_apply, smul_apply]
    simp [diracProba]
  rw [h₁_zero, h₂_pos] at hmeas_eq
  exact (ENNReal.inv_ne_zero.mpr (by norm_num)) hmeas_eq.symm

private lemma bernoulli_likelihood_le_and_eq_iff {n s : ℕ} (hn : 0 < n) (hsn : s ≤ n)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let p : ℝ := (s : ℝ) / (n : ℝ)
    q ^ s * (1 - q) ^ (n - s) ≤ p ^ s * (1 - p) ^ (n - s) ∧
      (q ^ s * (1 - q) ^ (n - s) = p ^ s * (1 - p) ^ (n - s) ↔ q = p) := by
  intro p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
  · have hp0 : p = 0 := by simp [p]
    rw [hp0]; simp only [pow_zero, one_mul, tsub_zero, one_pow]
    refine ⟨pow_le_one₀ h1q (by linarith), ⟨fun hpow ↦ ?_, fun hq ↦ by simp [hq]⟩⟩
    by_contra hq_ne
    linarith [pow_lt_one₀ h1q (by linarith [lt_of_le_of_ne hq0 (Ne.symm hq_ne)]) hn.ne']
  · rcases eq_or_lt_of_le hsn with rfl | hsn_lt
    · have hp1 : p = 1 := div_self hn_pos.ne'
      rw [hp1]; simp only [tsub_self, pow_zero, mul_one, one_pow]
      refine ⟨pow_le_one₀ hq0 hq1, ⟨fun hpow ↦ ?_, fun hq ↦ by simp [hq]⟩⟩
      by_contra hq_ne
      linarith [pow_lt_one₀ hq0 (lt_of_le_of_ne hq1 hq_ne) hs_pos.ne']
    · have ht_pos : 0 < n - s := Nat.sub_pos_of_lt hsn_lt
      have hs_real : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
      have ht_real : (0 : ℝ) < ((n - s : ℕ) : ℝ) := Nat.cast_pos.mpr ht_pos
      have hp_pos : 0 < p := div_pos hs_real hn_pos
      have h1p : 1 - p = ((n - s : ℕ) : ℝ) / (n : ℝ) := by
        rw [Nat.cast_sub hsn]; dsimp [p]; field_simp [hn_pos.ne']
      have h1p_pos : 0 < 1 - p := h1p ▸ div_pos ht_real hn_pos
      have hp_prod_pos : 0 < p ^ s * (1 - p) ^ (n - s) :=
        mul_pos (pow_pos hp_pos s) (pow_pos h1p_pos (n - s))
      rcases eq_or_lt_of_le hq0 with rfl | hq_pos
      · rw [zero_pow hs_pos.ne', zero_mul]
        exact ⟨hp_prod_pos.le, ⟨fun h ↦ absurd h.symm hp_prod_pos.ne',
          fun h ↦ absurd h.symm hp_pos.ne'⟩⟩
      · rcases eq_or_lt_of_le h1q with h1q0 | h1q_pos
        · rw [← h1q0, zero_pow ht_pos.ne', mul_zero]
          exact ⟨hp_prod_pos.le, ⟨fun h ↦ absurd h.symm hp_prod_pos.ne',
            fun h ↦ by linarith⟩⟩
        · have hq_prod_pos : 0 < q ^ s * (1 - q) ^ (n - s) :=
            mul_pos (pow_pos hq_pos s) (pow_pos h1q_pos (n - s))
          have hlin_zero :
              (s : ℝ) * (q / p - 1) + ((n - s : ℕ) : ℝ) * ((1 - q) / (1 - p) - 1) = 0 := by
            have hsp : (s : ℝ) / p = (n : ℝ) := by dsimp [p]; field_simp [hs_real.ne', hn_pos.ne']
            have htp : ((n - s : ℕ) : ℝ) / (1 - p) = (n : ℝ) := by
              rw [h1p]; field_simp [ht_real.ne', hn_pos.ne']
            have hsum_st : (s : ℝ) + ((n - s : ℕ) : ℝ) = (n : ℝ) := by rw [Nat.cast_sub hsn]; ring
            calc
              (s : ℝ) * (q / p - 1) + ((n - s : ℕ) : ℝ) * ((1 - q) / (1 - p) - 1)
                = ((s : ℝ) / p) * q - (s : ℝ) +
                    (((n - s : ℕ) : ℝ) / (1 - p)) * (1 - q) - ((n - s : ℕ) : ℝ) := by ring
              _ = (n : ℝ) * q - (s : ℝ) + (n : ℝ) * (1 - q) - ((n - s : ℕ) : ℝ) := by rw [hsp, htp]
              _ = (n : ℝ) - ((s : ℝ) + ((n - s : ℕ) : ℝ)) := by ring
              _ = 0 := by rw [hsum_st, sub_self]
          have hlog_ident :
              Real.log ((q ^ s * (1 - q) ^ (n - s)) / (p ^ s * (1 - p) ^ (n - s))) =
                (s : ℝ) * Real.log (q / p) +
                  ((n - s : ℕ) : ℝ) * Real.log ((1 - q) / (1 - p)) := by
            rw [Real.log_div hq_prod_pos.ne' hp_prod_pos.ne',
              Real.log_mul (pow_pos hq_pos s).ne' (pow_pos h1q_pos (n - s)).ne',
              Real.log_mul (pow_pos hp_pos s).ne' (pow_pos h1p_pos (n - s)).ne',
              Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
              Real.log_div hq_pos.ne' hp_pos.ne', Real.log_div h1q_pos.ne' h1p_pos.ne']
            ring
          have hlog_le :
              Real.log ((q ^ s * (1 - q) ^ (n - s)) / (p ^ s * (1 - p) ^ (n - s))) ≤ 0 := by
            rw [hlog_ident]
            linarith [mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)) hs_real.le,
              mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (div_pos h1q_pos h1p_pos)) ht_real.le, hlin_zero]
          have hval_le : q ^ s * (1 - q) ^ (n - s) ≤ p ^ s * (1 - p) ^ (n - s) := by
            have hexp := Real.exp_le_exp.mpr hlog_le
            rw [Real.exp_log (div_pos hq_prod_pos hp_prod_pos), Real.exp_zero] at hexp
            exact (div_le_one hp_prod_pos).mp hexp
          refine ⟨hval_le, ⟨fun heq ↦ ?_, fun hqp ↦ by rw [hqp]⟩⟩
          by_contra hne
          have hdiv_ne : q / p ≠ 1 := fun hd ↦ hne ((div_eq_one_iff_eq hp_pos.ne').mp hd)
          have hlog_lt :
              Real.log ((q ^ s * (1 - q) ^ (n - s)) / (p ^ s * (1 - p) ^ (n - s))) < 0 := by
            rw [hlog_ident]
            linarith [mul_lt_mul_of_pos_left
              (Real.log_lt_sub_one_of_pos (div_pos hq_pos hp_pos) hdiv_ne) hs_real,
              mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (div_pos h1q_pos h1p_pos)) ht_real.le, hlin_zero]
          rw [heq, div_self hp_prod_pos.ne', Real.log_one] at hlog_lt
          exact lt_irrefl 0 hlog_lt

/-- **Characterization of Kiefer--Wolfowitz GMLEs on binary Bernoulli samples**: for any nonempty
finite binary sample $y : \iota \to \mathrm{Bool}$, a mixing probability measure $G$ on
`unitInterval` is a GMLE for `ProbabilityTheory.bernoulliMixtureKernel` if and only if its mixing
mean $\int_{[0, 1]} \theta\,\mathrm{d}G(\theta)$ equals the empirical sample proportion of `true`
observations. -/
theorem isGMLE_bernoulliMixtureKernel_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (y : ι → Bool) (G : ProbabilityMeasure unitInterval) :
    IsGMLE bernoulliMixtureKernel y G ↔
      ∫ θ : unitInterval, (θ : ℝ) ∂(G : Measure unitInterval) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, if y i then 1 else 0 := by
  classical
  let T : Finset ι := Finset.univ.filter fun i ↦ y i = true
  let F : Finset ι := Finset.univ.filter fun i ↦ y i = false
  let s : ℕ := T.card
  let n : ℕ := Fintype.card ι
  have hn_pos : 0 < n := Fintype.card_pos
  have hTF_disj : Disjoint T F :=
    Finset.disjoint_filter.mpr fun i _ ht hf ↦ by simp [ht] at hf
  have hTF_union : T ∪ F = Finset.univ := by
    ext i
    simp only [T, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases y i <;> simp
  have hcard_union : s + F.card = n := by
    have hc := Finset.card_union_of_disjoint hTF_disj
    rw [hTF_union, Finset.card_univ] at hc
    exact hc.symm
  have hF_card : F.card = n - s := by omega
  have hsn : s ≤ n := by omega
  have hsum_eq : (∑ i : ι, if y i then (1 : ℝ) else 0) = (s : ℝ) := by
    rw [← hTF_union, Finset.sum_union hTF_disj]
    have hT : ∑ i ∈ T, (if y i then (1 : ℝ) else 0) = (s : ℝ) := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ))
        (fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hF : ∑ i ∈ F, (if y i then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    rw [hT, hF, add_zero]
  have hlik_eq : ∀ H : ProbabilityMeasure unitInterval,
      let q : ℝ := ∫ θ : unitInterval, (θ : ℝ) ∂(H : Measure unitInterval)
      (0 ≤ q ∧ q ≤ 1) ∧
        mixtureLikelihood bernoulliMixtureKernel y H = q ^ s * (1 - q) ^ (n - s) := by
    intro H q
    have hq0 : 0 ≤ q := integral_nonneg fun θ ↦ θ.property.1
    have hq1 : q ≤ 1 := by
      have h1 : ∫ _ : unitInterval, (1 : ℝ) ∂(H : Measure unitInterval) = 1 := by simp
      exact h1 ▸ integral_mono (integrable_coe_unitInterval H)
        (integrable_const 1) fun θ ↦ θ.property.2
    refine ⟨⟨hq0, hq1⟩, ?_⟩
    rw [mixtureLikelihood_def, ← hTF_union, Finset.prod_union hTF_disj]
    have hprod_T : ∏ i ∈ T, mixingDensity bernoulliMixtureKernel H (y i) = q ^ s := by
      rw [Finset.prod_congr rfl fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2, mixingDensity_bernoulliMixtureKernel_true]]
      exact Finset.prod_const q
    have hprod_F : ∏ i ∈ F, mixingDensity bernoulliMixtureKernel H (y i) = (1 - q) ^ (n - s) := by
      rw [Finset.prod_congr rfl fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2, mixingDensity_bernoulliMixtureKernel_false]]
      rw [Finset.prod_const, hF_card]
    rw [hprod_T, hprod_F]
  let p : ℝ := (s : ℝ) / (n : ℝ)
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg n),
      (div_le_one (Nat.cast_pos.mpr hn_pos)).mpr (Nat.cast_le.mpr hsn)⟩
  have hp_rhs : (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, if y i then (1 : ℝ) else 0) = p := by
    rw [hsum_eq]; dsimp [p, n]; ring
  rw [hp_rhs]
  obtain ⟨⟨hqG0, hqG1⟩, hlikG⟩ := hlik_eq G
  constructor
  · intro hG
    let H_opt : ProbabilityMeasure unitInterval := diracProba ⟨p, hp_mem⟩
    have hmean_opt : ∫ θ : unitInterval, (θ : ℝ) ∂(H_opt : Measure unitInterval) = p := by
      simp [H_opt, diracProba]
    obtain ⟨_, hlik_opt⟩ := hlik_eq H_opt
    rw [hmean_opt] at hlik_opt
    have hle_opt : p ^ s * (1 - p) ^ (n - s) ≤
        (∫ θ : unitInterval, (θ : ℝ) ∂(G : Measure unitInterval)) ^ s *
          (1 - ∫ θ : unitInterval, (θ : ℝ) ∂(G : Measure unitInterval)) ^ (n - s) := by
      have h := hG H_opt; rwa [hlik_opt, hlikG] at h
    obtain ⟨hub, heq_iff⟩ := bernoulli_likelihood_le_and_eq_iff hn_pos hsn hqG0 hqG1
    exact heq_iff.mp (le_antisymm hub hle_opt)
  · intro hmean H
    obtain ⟨⟨hqH0, hqH1⟩, hlikH⟩ := hlik_eq H
    rw [hlikH, hlikG, hmean]
    exact (bernoulli_likelihood_le_and_eq_iff hn_pos hsn hqH0 hqH1).1

end Witnesses

end ProbabilityTheory
