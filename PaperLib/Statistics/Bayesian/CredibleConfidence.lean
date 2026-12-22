module

public import PaperLib.Probability.Distributions.ConjugateDisintegration
public import Mathlib.Probability.Kernel.Posterior

/-!
# Bayes Disintegration, Credible Sets, and Frequentist Coverage

Given a prior measure $\pi$ on a measurable parameter space $\Theta$ and a likelihood kernel
$\kappa \colon \Theta \leadsto \mathcal{X}$, this module develops the prior predictive measure
$P^\pi = \pi.\mathrm{bind}\,\kappa$, the local prior predictive measure
$P^{\pi \mid B} = \pi[\cdot \mid B].\mathrm{bind}\,\kappa$ conditioned on $B \subseteq \Theta$,
and the rectangle-integral Bayes disintegration predicate `ProbabilityTheory.IsBayesPosterior`
bridged to joint composition-product reversal, standard Borel regular posteriors
$\kappa^\dagger \pi$, and discrete-observation posteriors
`ProbabilityTheory.countableBayesPosteriorKernel`.

Building on this disintegration interface, we prove the general posterior testing inequality
bounding expected posterior mass of measurable alternative sets by Type-I plus prior-weighted
Type-II testing errors (along with its finite-parameter uniform-prior specialization), formalize
Bayesian credible sets, frequentist confidence sets, neighborhood-associated confidence sets and
minimal set enlargements, establish local-predictive and direct singleton frequentist coverage
bounds, and prove the metric-ball credible-diameter and frequentist-coverage theorem together with
an explicit two-point metric sharpness counterexample when $a_n = o(b_n)$ fails.

## Main declarations

* `ProbabilityTheory.priorPredictive`, `ProbabilityTheory.localPriorPredictive`,
  `ProbabilityTheory.IsBayesPosterior`: prior predictive and local prior predictive laws and the
  Bayes disintegration relation bridged to `Measure.compProd`, `ProbabilityTheory.posterior`, and
  `ProbabilityTheory.countableBayesPosteriorKernel`.
* `ProbabilityTheory.IsBayesPosterior.integral_posterior_le_test`,
  `ProbabilityTheory.integral_countableBayesPosteriorKernel_le_test`,
  `ProbabilityTheory.integral_countableBayesPosteriorKernel_uniform_le_sum_test`: posterior testing
  inequalities under general priors and finite uniform priors.
* `ProbabilityTheory.IsCredibleSet`, `ProbabilityTheory.IsConfidenceSet`,
  `ProbabilityTheory.IsAssociatedUnder`, `ProbabilityTheory.enlargeUnder`: Bayesian credible sets,
  frequentist confidence sets, $B$-associated sets, and minimal $B$-enlargements.
* `ProbabilityTheory.localPriorPredictive_noncoverage_le`,
  `ProbabilityTheory.singleton_noncoverage_le`,
  `ProbabilityTheory.singleton_coverage_ge_one_sub`: local prior predictive and direct singleton
  frequentist coverage bounds for credible sets.
* `ProbabilityTheory.metricBall_credible_and_coverage`,
  `ProbabilityTheory.tendsto_metricBall_credible_and_coverage`,
  `ProbabilityTheory.not_tendsto_credible_prob_without_isLittleO_witness`: metric-ball credible
  diameter and frequentist coverage bounds, sequential consistency under $a_n = o(b_n)$, and
  sharpness of $a_n = o(b_n)$.

## References

* B. J. K. Kleijn, J. van Waaij, *Asymptotic uncertainty quantification for communities in
  sparse planted bi-section models*, arXiv:1810.09533 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set Filter Asymptotics
open scoped ENNReal NNReal ProbabilityTheory

private lemma integrable_kernel_measureReal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsFiniteMeasure μ] (ζ : Kernel α β) [IsMarkovKernel ζ]
    {T : Set β} (hT : MeasurableSet T) : Integrable (fun a ↦ (ζ a).real T) μ :=
  Integrable.of_bound (ζ.measurable_coe hT).ennreal_toReal.aestronglyMeasurable 1
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

private lemma setIntegral_kernel_measureReal_eq_toReal {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} (ζ : Kernel α β) [IsMarkovKernel ζ]
    (S : Set α) {T : Set β} (hT : MeasurableSet T) :
    ∫ a in S, (ζ a).real T ∂μ = (∫⁻ a in S, ζ a T ∂μ).toReal := by
  rw [← integral_toReal (ζ.measurable_coe hT).aemeasurable
    (Eventually.of_forall fun a ↦ measure_lt_top (ζ a) T)]; rfl

private lemma measurable_kernel_section_measure {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (ζ : Kernel α β) [IsSFiniteKernel ζ] {E : Set (α × β)}
    (hE : MeasurableSet E) : Measurable fun a ↦ ζ a {b | (a, b) ∈ E} := by
  let f : α → β → ℝ≥0∞ := fun a b ↦ E.indicator 1 (a, b)
  have hf : Measurable (Function.uncurry f) := measurable_one.indicator hE
  have h_ind : ∀ a, ζ a {b | (a, b) ∈ E} = ∫⁻ b, f a b ∂(ζ a) := fun a ↦ by
    change ζ a (Prod.mk a ⁻¹' E) = ∫⁻ b, (Prod.mk a ⁻¹' E).indicator 1 b ∂(ζ a)
    exact (lintegral_indicator_one (measurable_prodMk_left hE)).symm
  simp_rw [h_ind]; exact hf.lintegral_kernel_prod_right

private lemma setLIntegral_singleton_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (f : α → ℝ≥0∞) (a₀ : α) :
    ∫⁻ a in {a₀}, f a ∂μ = μ {a₀} * f a₀ := by
  rw [setLIntegral_congr_fun (measurableSet_singleton a₀)
    (g := fun _ ↦ f a₀) (fun a ha ↦ by rw [Set.mem_singleton_iff.mp ha]),
    setLIntegral_const, mul_comm]

private lemma two_point_dirac_univ {α : Type*} [MeasurableSpace α] (x y : α) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    IsProbabilityMeasure (ENNReal.ofReal p • Measure.dirac x +
      ENNReal.ofReal q • Measure.dirac y) := ⟨by
  rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply_of_mem (mem_univ x),
    Measure.dirac_apply_of_mem (mem_univ y), smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hp hq, hpq, ENNReal.ofReal_one]⟩

private lemma two_point_dirac_left {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {x y : α} (hne : x ≠ y) (p q : ℝ) :
    (ENNReal.ofReal p • Measure.dirac x + ENNReal.ofReal q • Measure.dirac y) {x} =
      ENNReal.ofReal p := by
  have hnot : y ∉ ({x} : Set α) := fun h ↦ hne (Set.mem_singleton_iff.mp h).symm
  rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply' x (measurableSet_singleton x),
    Measure.dirac_apply' y (measurableSet_singleton x),
    Set.indicator_of_mem (Set.mem_singleton x), Set.indicator_of_notMem hnot]; simp

private lemma two_point_dirac_right {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {x y : α} (hne : x ≠ y) (p q : ℝ) :
    (ENNReal.ofReal p • Measure.dirac x + ENNReal.ofReal q • Measure.dirac y) {y} =
      ENNReal.ofReal q := by
  rw [add_comm]; exact two_point_dirac_left hne.symm q p

/-! ### Prior predictive, local prior predictive, and Bayes disintegration -/

section Disintegration
variable {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]

/-- Prior predictive distribution $P^\pi = \pi.\mathrm{bind}\,\kappa$ on $\mathcal{X}$ induced by
prior $\pi$ on $\Theta$ and likelihood kernel $\kappa \colon \Theta \leadsto \mathcal{X}$. -/
noncomputable def priorPredictive (π : Measure Θ) (κ : Kernel Θ 𝒳) : Measure 𝒳 := π.bind κ

/-- Unfolding equation for `ProbabilityTheory.priorPredictive`. -/
theorem priorPredictive_def (π : Measure Θ) (κ : Kernel Θ 𝒳) :
    priorPredictive π κ = π.bind κ := rfl

/-- `ProbabilityTheory.priorPredictive` equals kernel-measure composition $\kappa \circ_m \pi$. -/
theorem priorPredictive_eq_comp (π : Measure Θ) (κ : Kernel Θ 𝒳) :
    priorPredictive π κ = κ ∘ₘ π := rfl

/-- Evaluation of `ProbabilityTheory.priorPredictive` on measurable $A \subseteq \mathcal{X}$. -/
@[simp, grind =]
theorem priorPredictive_apply (π : Measure Θ) (κ : Kernel Θ 𝒳) {A : Set 𝒳}
    (hA : MeasurableSet A) : priorPredictive π κ A = ∫⁻ θ, κ θ A ∂π :=
  Measure.bind_apply hA κ.aemeasurable

/-- `priorPredictive π κ` is s-finite whenever $\pi$ is s-finite and $\kappa$ is s-finite. -/
instance instSFinitePriorPredictive (π : Measure Θ) [SFinite π] (κ : Kernel Θ 𝒳)
    [IsSFiniteKernel κ] : SFinite (priorPredictive π κ) := by
  rw [priorPredictive_eq_comp]; infer_instance

/-- `priorPredictive π κ` is finite whenever $\pi$ is finite and $\kappa$ is a finite kernel. -/
instance instIsFiniteMeasurePriorPredictive (π : Measure Θ) [IsFiniteMeasure π] (κ : Kernel Θ 𝒳)
    [IsFiniteKernel κ] : IsFiniteMeasure (priorPredictive π κ) := by
  rw [priorPredictive_eq_comp]; infer_instance

/-- `priorPredictive π κ` is a probability measure whenever $\pi$ is a probability measure and
$\kappa$ is a Markov kernel. -/
instance instIsProbabilityMeasurePriorPredictive (π : Measure Θ) [IsProbabilityMeasure π]
    (κ : Kernel Θ 𝒳) [IsMarkovKernel κ] : IsProbabilityMeasure (priorPredictive π κ) := by
  rw [priorPredictive_eq_comp]; infer_instance

/-- Real-valued evaluation of `ProbabilityTheory.priorPredictive` on measurable
$A \subseteq \mathcal{X}$ when $\kappa$ is a Markov kernel. -/
theorem priorPredictive_real_apply (π : Measure Θ) (κ : Kernel Θ 𝒳)
    [IsMarkovKernel κ] {A : Set 𝒳} (hA : MeasurableSet A) :
    (priorPredictive π κ).real A = ∫ θ, (κ θ).real A ∂π := by
  rw [Measure.real, priorPredictive_apply π κ hA, ← Measure.restrict_univ (μ := π),
    ← setIntegral_kernel_measureReal_eq_toReal κ Set.univ hA, Measure.restrict_univ]

/-- Local prior predictive distribution $P^{\pi \mid B} = (\pi[\cdot \mid B]).\mathrm{bind}\,\kappa$
obtained by conditioning the prior $\pi$ on $B \subseteq \Theta$ before pushing through $\kappa$. -/
noncomputable def localPriorPredictive (π : Measure Θ) (κ : Kernel Θ 𝒳) (B : Set Θ) :
    Measure 𝒳 := (π[|B]).bind κ

/-- Unfolding equation for `ProbabilityTheory.localPriorPredictive`. -/
theorem localPriorPredictive_def (π : Measure Θ) (κ : Kernel Θ 𝒳) (B : Set Θ) :
    localPriorPredictive π κ B = (π[|B]).bind κ := rfl

/-- `ProbabilityTheory.localPriorPredictive` equals `priorPredictive` under $\pi[\cdot \mid B]$. -/
theorem localPriorPredictive_eq_priorPredictive_cond (π : Measure Θ) (κ : Kernel Θ 𝒳)
    (B : Set Θ) : localPriorPredictive π κ B = priorPredictive (π[|B]) κ := rfl

/-- Evaluation of `ProbabilityTheory.localPriorPredictive` on a measurable event
$A \subseteq \mathcal{X}$. -/
@[simp, grind =]
theorem localPriorPredictive_apply (π : Measure Θ) (κ : Kernel Θ 𝒳) (B : Set Θ) {A : Set 𝒳}
    (hA : MeasurableSet A) : localPriorPredictive π κ B A = (π B)⁻¹ * ∫⁻ θ in B, κ θ A ∂π := by
  rw [localPriorPredictive_def, Measure.bind_apply hA κ.aemeasurable, cond,
    lintegral_smul_measure, smul_eq_mul]

/-- Real-valued evaluation of `ProbabilityTheory.localPriorPredictive` on measurable events when
$\pi(B) < \infty$ and $\kappa$ is Markov. -/
theorem localPriorPredictive_real_apply (π : Measure Θ) (κ : Kernel Θ 𝒳) [IsMarkovKernel κ]
    {B : Set Θ} (hB : MeasurableSet B) {A : Set 𝒳} (hA : MeasurableSet A) (hB_top : π B ≠ ⊤) :
    (localPriorPredictive π κ B).real A = (π.real B)⁻¹ * ∫ θ in B, (κ θ).real A ∂π := by
  have h_res_univ : (π.restrict B) Set.univ = π B := by
    rw [Measure.restrict_apply' hB, Set.univ_inter]
  have _ : IsFiniteMeasure (π.restrict B) := ⟨h_res_univ.trans_lt hB_top.lt_top⟩
  rw [Measure.real, localPriorPredictive_apply π κ B hA, ENNReal.toReal_mul, ENNReal.toReal_inv,
    Measure.real, ← integral_toReal (κ.measurable_coe hA).aemeasurable
      (Eventually.of_forall fun θ ↦ measure_lt_top (κ θ) A)]; rfl

/-- Whenever $0 < \pi(B) < \infty$ and $\kappa$ is a Markov kernel,
`localPriorPredictive π κ B` is a probability measure. -/
theorem isProbabilityMeasure_localPriorPredictive {π : Measure Θ} (κ : Kernel Θ 𝒳)
    [IsMarkovKernel κ] {B : Set Θ} (hB₀ : π B ≠ 0) (hB_top : π B ≠ ⊤) :
    IsProbabilityMeasure (localPriorPredictive π κ B) := by
  have _ : IsProbabilityMeasure (π[|B]) := cond_isProbabilityMeasure_of_finite hB₀ hB_top
  rw [localPriorPredictive_eq_priorPredictive_cond]; infer_instance

/-- Conditioning a prior on a singleton $\{\theta_0\}$ of positive finite prior mass recovers the
pointwise sampling law $\kappa(\theta_0)$. -/
theorem localPriorPredictive_singleton [MeasurableSingletonClass Θ] {π : Measure Θ}
    (κ : Kernel Θ 𝒳) {θ₀ : Θ} (h₀ : π {θ₀} ≠ 0) (htop : π {θ₀} ≠ ⊤) :
    localPriorPredictive π κ {θ₀} = κ θ₀ := by
  have hcond : π[|{θ₀}] = Measure.dirac θ₀ := by
    ext S hS; rw [cond_apply (measurableSet_singleton θ₀), Measure.dirac_apply' θ₀ hS]
    by_cases hmem : θ₀ ∈ S
    · rw [Set.singleton_inter_of_mem hmem, Set.indicator_of_mem hmem, Pi.one_apply,
        ENNReal.inv_mul_cancel h₀ htop]
    · rw [Set.singleton_inter_of_notMem hmem, measure_empty, mul_zero,
        Set.indicator_of_notMem hmem]
  rw [localPriorPredictive_def, hcond, Measure.dirac_bind κ.measurable]

/-- At any parameter $\theta_0$ of nonzero singleton prior mass $\pi(\{\theta_0\}) \ne 0$, the
sampling law $\kappa(\theta_0)$ is absolutely continuous with respect to `priorPredictive π κ`. -/
theorem ac_priorPredictive_of_singleton_ne_zero [MeasurableSingletonClass Θ] {π : Measure Θ}
    (κ : Kernel Θ 𝒳) {θ₀ : Θ} (h₀ : π {θ₀} ≠ 0) : κ θ₀ ≪ priorPredictive π κ := by
  refine Measure.AbsolutelyContinuous.mk fun A hA hPA ↦ ?_
  rw [priorPredictive_apply π κ hA] at hPA
  have hle : π {θ₀} * κ θ₀ A ≤ 0 :=
    (setLIntegral_singleton_eq π (fun θ ↦ κ θ A) θ₀).symm.trans_le
      ((setLIntegral_le_lintegral {θ₀} _).trans_eq hPA)
  exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle)).resolve_left h₀

/-- Rectangle-integral Bayes disintegration relation: $\eta \colon \mathcal{X} \leadsto \Theta$ is a
posterior kernel for prior $\pi$ and likelihood $\kappa$ if
$\int_A \eta(x, V)\,\mathrm{d}P^\pi(x) = \int_V \kappa(\theta, A)\,\mathrm{d}\pi(\theta)$ for all
measurable $A \subseteq \mathcal{X}$ and $V \subseteq \Theta$. -/
def IsBayesPosterior (π : Measure Θ) (κ : Kernel Θ 𝒳) (η : Kernel 𝒳 Θ) : Prop :=
  ∀ ⦃A : Set 𝒳⦄, MeasurableSet A → ∀ ⦃V : Set Θ⦄, MeasurableSet V →
    ∫⁻ x in A, η x V ∂(priorPredictive π κ) = ∫⁻ θ in V, κ θ A ∂π

/-- Unfolding equation for `ProbabilityTheory.IsBayesPosterior`. -/
theorem isBayesPosterior_def (π : Measure Θ) (κ : Kernel Θ 𝒳) (η : Kernel 𝒳 Θ) :
    IsBayesPosterior π κ η =
      (∀ ⦃A : Set 𝒳⦄, MeasurableSet A → ∀ ⦃V : Set Θ⦄, MeasurableSet V →
        ∫⁻ x in A, η x V ∂(priorPredictive π κ) = ∫⁻ θ in V, κ θ A ∂π) := rfl

/-- Characterization of `ProbabilityTheory.IsBayesPosterior`. -/
@[simp, grind =]
theorem isBayesPosterior_iff {π : Measure Θ} {κ : Kernel Θ 𝒳} {η : Kernel 𝒳 Θ} :
    IsBayesPosterior π κ η ↔
      ∀ ⦃A : Set 𝒳⦄, MeasurableSet A → ∀ ⦃V : Set Θ⦄, MeasurableSet V →
        ∫⁻ x in A, η x V ∂(priorPredictive π κ) = ∫⁻ θ in V, κ θ A ∂π := Iff.rfl

/-- Real-valued rectangle disintegration identity for Markov kernels. -/
theorem IsBayesPosterior.setIntegral_real {π : Measure Θ}
    {κ : Kernel Θ 𝒳} [IsMarkovKernel κ] {η : Kernel 𝒳 Θ} [IsMarkovKernel η]
    (hη : IsBayesPosterior π κ η) {A : Set 𝒳} (hA : MeasurableSet A)
    {V : Set Θ} (hV : MeasurableSet V) :
    ∫ x in A, (η x).real V ∂(priorPredictive π κ) = ∫ θ in V, (κ θ).real A ∂π := by
  rw [setIntegral_kernel_measureReal_eq_toReal η A hV,
    setIntegral_kernel_measureReal_eq_toReal κ V hA, hη hA hV]

/-- Joint composition-product reversal for a Bayes posterior under finite $\pi$ and $\kappa$. -/
theorem IsBayesPosterior.compProd_eq {π : Measure Θ} [IsFiniteMeasure π]
    {κ : Kernel Θ 𝒳} [IsFiniteKernel κ] {η : Kernel 𝒳 Θ} [IsSFiniteKernel η]
    (hη : IsBayesPosterior π κ η) : priorPredictive π κ ⊗ₘ η = (π ⊗ₘ κ).map Prod.swap := by
  symm; refine Measure.ext_prod fun {A} {V} hA hV ↦ ?_
  rw [Measure.map_apply measurable_swap (hA.prod hV), Set.preimage_swap_prod,
    Measure.compProd_apply_prod hV hA, Measure.compProd_apply_prod hA hV, hη hA hV]

/-- Any s-finite kernel $\eta$ satisfying joint composition-product reversal is a Bayes
posterior. -/
theorem isBayesPosterior_of_compProd_eq {π : Measure Θ} [SFinite π]
    {κ : Kernel Θ 𝒳} [IsSFiniteKernel κ] {η : Kernel 𝒳 Θ} [IsSFiniteKernel η]
    (hcomp : priorPredictive π κ ⊗ₘ η = (π ⊗ₘ κ).map Prod.swap) : IsBayesPosterior π κ η := by
  intro A hA V hV
  have hrect := congrArg (fun M : Measure (𝒳 × Θ) ↦ M (A ×ˢ V)) hcomp
  rwa [Measure.compProd_apply_prod hA hV,
    Measure.map_apply measurable_swap (hA.prod hV), Set.preimage_swap_prod,
    Measure.compProd_apply_prod hV hA] at hrect

/-- Equivalence between `IsBayesPosterior` and joint composition-product reversal for finite $\pi$
and $\kappa$. -/
theorem isBayesPosterior_iff_compProd_eq {π : Measure Θ} [IsFiniteMeasure π]
    {κ : Kernel Θ 𝒳} [IsFiniteKernel κ] {η : Kernel 𝒳 Θ} [IsSFiniteKernel η] :
    IsBayesPosterior π κ η ↔ priorPredictive π κ ⊗ₘ η = (π ⊗ₘ κ).map Prod.swap :=
  ⟨IsBayesPosterior.compProd_eq, isBayesPosterior_of_compProd_eq⟩

/-- Joint-event Fubini identity in $\mathbb{R}_{\ge 0}^\infty$ for a measurable subset
$E \subseteq \mathcal{X} \times \Theta$ under `IsBayesPosterior`. -/
theorem IsBayesPosterior.lintegral_joint {π : Measure Θ} [IsFiniteMeasure π]
    {κ : Kernel Θ 𝒳} [IsFiniteKernel κ] {η : Kernel 𝒳 Θ} [IsSFiniteKernel η]
    (hη : IsBayesPosterior π κ η) {E : Set (𝒳 × Θ)} (hE : MeasurableSet E) :
    ∫⁻ x, η x {θ | (x, θ) ∈ E} ∂(priorPredictive π κ) = ∫⁻ θ, κ θ {x | (x, θ) ∈ E} ∂π := by
  have hEq := congrArg (fun M : Measure (𝒳 × Θ) ↦ M E) hη.compProd_eq
  rwa [Measure.compProd_apply hE, Measure.map_apply measurable_swap hE,
    Measure.compProd_apply (measurable_swap hE)] at hEq

/-- Real-valued joint-event Fubini identity for a measurable subset
$E \subseteq \mathcal{X} \times \Theta$ under a finite prior and Markov kernels. -/
theorem IsBayesPosterior.integral_real_joint {π : Measure Θ} [IsFiniteMeasure π]
    {κ : Kernel Θ 𝒳} [IsMarkovKernel κ] {η : Kernel 𝒳 Θ} [IsMarkovKernel η]
    (hη : IsBayesPosterior π κ η) {E : Set (𝒳 × Θ)} (hE : MeasurableSet E) :
    ∫ x, (η x).real {θ | (x, θ) ∈ E} ∂(priorPredictive π κ) =
      ∫ θ, (κ θ).real {x | (x, θ) ∈ E} ∂π := by
  have hmeas_l : Measurable fun x ↦ η x {θ | (x, θ) ∈ E} := measurable_kernel_section_measure η hE
  have hmeas_r : Measurable fun θ ↦ κ θ {x | (x, θ) ∈ E} :=
    measurable_kernel_section_measure κ (measurable_swap hE)
  have hL : ∫ x, (η x).real {θ | (x, θ) ∈ E} ∂(priorPredictive π κ) =
      (∫⁻ x, η x {θ | (x, θ) ∈ E} ∂(priorPredictive π κ)).toReal := by
    rw [← integral_toReal hmeas_l.aemeasurable
      (Eventually.of_forall fun x ↦ measure_lt_top (η x) _)]; rfl
  have hR : ∫ θ, (κ θ).real {x | (x, θ) ∈ E} ∂π = (∫⁻ θ, κ θ {x | (x, θ) ∈ E} ∂π).toReal := by
    rw [← integral_toReal hmeas_r.aemeasurable
      (Eventually.of_forall fun θ ↦ measure_lt_top (κ θ) _)]; rfl
  rw [hL, hR, hη.lintegral_joint hE]

/-- On a nonempty standard Borel parameter space $\Theta$, Mathlib's regular posterior kernel
$\kappa^\dagger \pi$ satisfies `IsBayesPosterior π κ (κ†π)`. -/
theorem isBayesPosterior_posterior [StandardBorelSpace Θ] [Nonempty Θ]
    (π : Measure Θ) [IsFiniteMeasure π] (κ : Kernel Θ 𝒳) [IsFiniteKernel κ] :
    IsBayesPosterior π κ (κ†π) :=
  isBayesPosterior_of_compProd_eq compProd_posterior_eq_map_swap

/-- On a countable sample space $\mathcal{X}$ with measurable singletons,
`countableBayesPosteriorKernel π κ π₀` satisfies `IsBayesPosterior` for every finite prior $\pi$,
Markov kernel $\kappa$, and fallback probability measure $\pi_0$. -/
theorem isBayesPosterior_countableBayesPosteriorKernel [Countable 𝒳]
    [MeasurableSingletonClass 𝒳] (π : Measure Θ) [IsFiniteMeasure π] (κ : Kernel Θ 𝒳)
    [IsMarkovKernel κ] (π₀ : Measure Θ) [IsProbabilityMeasure π₀] :
    IsBayesPosterior π κ (countableBayesPosteriorKernel π κ π₀) :=
  isBayesPosterior_of_compProd_eq (map_swap_compProd_countableBayesPosteriorKernel π₀).symm

end Disintegration

/-! ### Posterior testing inequality -/

section PosteriorTesting
variable {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]

/-- General posterior testing inequality: for any Bayes posterior $\eta$, parameter $\theta_0$ with
$\pi_{\mathbb{R}}(\{\theta_0\}) > 0$, measurable alternative $V \subseteq \Theta$, and measurable
test $\varphi \colon \mathcal{X} \to [0, 1]$, the expected posterior mass of $V$ under
$\kappa(\theta_0)$ is bounded by the Type-I error plus $\pi_{\mathbb{R}}(\{\theta_0\})^{-1}$ times
the prior-integrated Type-II error over $V$. -/
theorem IsBayesPosterior.integral_posterior_le_test [MeasurableSingletonClass Θ]
    {π : Measure Θ} [IsFiniteMeasure π] {κ : Kernel Θ 𝒳} [IsMarkovKernel κ]
    {η : Kernel 𝒳 Θ} [IsMarkovKernel η] (hη : IsBayesPosterior π κ η)
    {θ₀ : Θ} (hθ₀ : 0 < π.real {θ₀}) {V : Set Θ} (hV : MeasurableSet V)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ : ∀ x, φ x ∈ Set.Icc 0 1) :
    ∫ x, (η x).real V ∂(κ θ₀) ≤
      ∫ x, φ x ∂(κ θ₀) + (π.real {θ₀})⁻¹ * ∫ θ in V, (∫ x, (1 - φ x) ∂(κ θ)) ∂π := by
  have h1φ_meas : Measurable fun x ↦ 1 - φ x := measurable_const.sub hφ_meas
  have h1φ_nn : ∀ x, 0 ≤ 1 - φ x := fun x ↦ sub_nonneg.mpr (hφ x).2
  have h1φ_le : ∀ x, 1 - φ x ≤ 1 := fun x ↦ sub_le_self 1 (hφ x).1
  let u : 𝒳 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 - φ x)
  have hu : Measurable u := h1φ_meas.ennreal_ofReal
  let h : 𝒳 → ℝ≥0∞ := fun x ↦ η x V * u x
  have hh : Measurable h := (η.measurable_coe hV).mul hu
  have h_le_pred : π {θ₀} * ∫⁻ x, h x ∂(κ θ₀) ≤ ∫⁻ x, h x ∂(priorPredictive π κ) := by
    rw [priorPredictive_def, Measure.lintegral_bind κ.aemeasurable hh.aemeasurable]
    exact (setLIntegral_singleton_eq π (fun θ ↦ ∫⁻ x, h x ∂(κ θ)) θ₀).symm.trans_le
      (setLIntegral_le_lintegral {θ₀} _)
  let F : 𝒳 × Θ → ℝ≥0∞ := fun p ↦ V.indicator 1 p.2 * u p.1
  have hF : Measurable F :=
    ((measurable_one.indicator hV).comp measurable_snd).mul (hu.comp measurable_fst)
  have h_disint : ∫⁻ x, h x ∂(priorPredictive π κ) = ∫⁻ θ in V, (∫⁻ x, u x ∂(κ θ)) ∂π := by
    have hEq : ∫⁻ p, F p ∂(priorPredictive π κ ⊗ₘ η) =
        ∫⁻ p, F p ∂((π ⊗ₘ κ).map Prod.swap) := by rw [hη.compProd_eq]
    rw [Measure.lintegral_compProd hF, lintegral_map hF measurable_swap,
      Measure.lintegral_compProd (f := fun a ↦ F a.swap) (hF.comp measurable_swap)] at hEq
    have hL : (∫⁻ x, ∫⁻ θ, F (x, θ) ∂(η x) ∂(priorPredictive π κ)) =
        ∫⁻ x, h x ∂(priorPredictive π κ) := lintegral_congr fun x ↦ by
      dsimp only [F, h]
      rw [lintegral_mul_const _ (measurable_one.indicator hV), lintegral_indicator_one hV]
    have hR : (∫⁻ θ, ∫⁻ x, F (Prod.swap (θ, x)) ∂(κ θ) ∂π) =
        ∫⁻ θ in V, (∫⁻ x, u x ∂(κ θ)) ∂π := by
      rw [← lintegral_indicator hV]; refine lintegral_congr fun θ ↦ ?_
      by_cases hmem : θ ∈ V <;> simp [F, hmem]
    rwa [hL, hR] at hEq
  have hR_lt_top : (∫⁻ θ in V, (∫⁻ x, u x ∂(κ θ)) ∂π) < ⊤ := by
    refine lt_of_le_of_lt (b := ∫⁻ _ in V, (1 : ℝ≥0∞) ∂π) (lintegral_mono fun _ ↦ ?_) ?_
    · exact (lintegral_mono fun x ↦ ENNReal.ofReal_le_one.mpr (h1φ_le x)).trans_eq (by simp)
    · simp [measure_lt_top]
  have hint_prod : Integrable (fun x ↦ (η x).real V * (1 - φ x)) (κ θ₀) :=
    Integrable.of_bound (((η.measurable_coe hV).ennreal_toReal.mul h1φ_meas).aestronglyMeasurable)
      1 (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg (h1φ_nn x))]
        nlinarith [measureReal_le_one (μ := η x) (s := V), h1φ_nn x, h1φ_le x])
  have h_real_prod : π.real {θ₀} * ∫ x, (η x).real V * (1 - φ x) ∂(κ θ₀) ≤
      ∫ θ in V, (∫ x, (1 - φ x) ∂(κ θ)) ∂π := by
    have htoReal := ENNReal.toReal_mono hR_lt_top.ne (h_le_pred.trans_eq h_disint)
    rw [ENNReal.toReal_mul, ← Measure.real] at htoReal
    have hL_eq : (∫⁻ x, h x ∂(κ θ₀)).toReal = ∫ x, (η x).real V * (1 - φ x) ∂(κ θ₀) := by
      have h_eq : ∀ x, h x = ENNReal.ofReal ((η x).real V * (1 - φ x)) := fun x ↦ by
        dsimp only [h, u]; rw [ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal]
      simp_rw [h_eq]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_prod
        (Eventually.of_forall fun x ↦ mul_nonneg measureReal_nonneg (h1φ_nn x)),
        ENNReal.toReal_ofReal (integral_nonneg fun x ↦ mul_nonneg measureReal_nonneg (h1φ_nn x))]
    have h_inner : ∀ θ, ∫⁻ x, u x ∂(κ θ) = ENNReal.ofReal (∫ x, (1 - φ x) ∂(κ θ)) := fun θ ↦ by
      have hint : Integrable (fun x ↦ 1 - φ x) (κ θ) :=
        Integrable.of_bound h1φ_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (h1φ_nn x)]; exact h1φ_le x)
      exact (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall h1φ_nn)).symm
    have h_outer_meas : Measurable fun θ ↦ ∫ x, (1 - φ x) ∂(κ θ) := by
      have hu_unc : Measurable (Function.uncurry fun _ : Θ ↦ u) := hu.comp measurable_snd
      have h_eq : (fun θ ↦ ∫ x, (1 - φ x) ∂(κ θ)) = fun θ ↦ (∫⁻ x, u x ∂(κ θ)).toReal := by
        ext θ; rw [h_inner θ, ENNReal.toReal_ofReal (integral_nonneg h1φ_nn)]
      rw [h_eq]; exact hu_unc.lintegral_kernel_prod_right.ennreal_toReal
    have hint_outer : Integrable (fun θ ↦ ∫ x, (1 - φ x) ∂(κ θ)) (π.restrict V) :=
      Integrable.of_bound h_outer_meas.aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg h1φ_nn)]
        exact (integral_mono_of_nonneg (Eventually.of_forall h1φ_nn) (integrable_const 1)
          (Eventually.of_forall h1φ_le)).trans_eq (by simp))
    have hR_eq : (∫⁻ θ in V, (∫⁻ x, u x ∂(κ θ)) ∂π).toReal =
        ∫ θ in V, (∫ x, (1 - φ x) ∂(κ θ)) ∂π := by
      simp_rw [h_inner]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_outer
        (Eventually.of_forall fun _ ↦ integral_nonneg h1φ_nn),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ integral_nonneg h1φ_nn)]
    rwa [hL_eq, hR_eq] at htoReal
  have h_div : ∫ x, (η x).real V * (1 - φ x) ∂(κ θ₀) ≤
      (π.real {θ₀})⁻¹ * ∫ θ in V, (∫ x, (1 - φ x) ∂(κ θ)) ∂π :=
    (le_inv_mul_iff₀ hθ₀).mpr h_real_prod
  have hint_φ : Integrable φ (κ θ₀) :=
    Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hφ x).1]; exact (hφ x).2)
  calc
    ∫ x, (η x).real V ∂(κ θ₀) ≤ ∫ x, (φ x + (η x).real V * (1 - φ x)) ∂(κ θ₀) :=
      integral_mono (integrable_kernel_measureReal η hV) (hint_φ.add hint_prod) fun x ↦ by
        nlinarith [measureReal_le_one (μ := η x) (s := V), (hφ x).1]
    _ = ∫ x, φ x ∂(κ θ₀) + ∫ x, (η x).real V * (1 - φ x) ∂(κ θ₀) := integral_add hint_φ hint_prod
    _ ≤ ∫ x, φ x ∂(κ θ₀) + (π.real {θ₀})⁻¹ * ∫ θ in V, (∫ x, (1 - φ x) ∂(κ θ)) ∂π := by gcongr

/-- Posterior testing inequality for `ProbabilityTheory.countableBayesPosteriorKernel` on a
countable sample space $\mathcal{X}$ with measurable singletons (Kleijn, Lemma 2.2). -/
theorem integral_countableBayesPosteriorKernel_le_test [Countable 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass Θ]
    {π : Measure Θ} [IsFiniteMeasure π] {κ : Kernel Θ 𝒳} [IsMarkovKernel κ]
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    {θ₀ : Θ} (hθ₀ : 0 < π.real {θ₀}) {V : Set Θ} (hV : MeasurableSet V)
    {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ) (hφ : ∀ x, φ x ∈ Set.Icc 0 1) :
    ∫ x, (countableBayesPosteriorKernel π κ π₀ x).real V ∂(κ θ₀) ≤
      ∫ x, φ x ∂(κ θ₀) + (π.real {θ₀})⁻¹ * ∫ θ in V, (∫ x, (1 - φ x) ∂(κ θ)) ∂π :=
  (isBayesPosterior_countableBayesPosteriorKernel π κ π₀).integral_posterior_le_test
    hθ₀ hV hφ_meas hφ

/-- Uniform-prior posterior testing inequality on a finite nonempty discrete parameter space
$\Theta$ for any Bayes posterior $\eta$ with respect to `uniformOn Set.univ`. -/
theorem IsBayesPosterior.integral_posterior_uniform_le_sum_test
    [Finite Θ] [Nonempty Θ] [DiscreteMeasurableSpace Θ]
    {κ : Kernel Θ 𝒳} [IsMarkovKernel κ] {η : Kernel 𝒳 Θ} [IsMarkovKernel η]
    (hη : IsBayesPosterior (uniformOn (Set.univ : Set Θ)) κ η)
    (θ₀ : Θ) (s : Finset Θ) {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ)
    (hφ : ∀ x, φ x ∈ Set.Icc 0 1) :
    ∫ x, (η x).real (↑s : Set Θ) ∂(κ θ₀) ≤
      ∫ x, φ x ∂(κ θ₀) + ∑ θ ∈ s, ∫ x, (1 - φ x) ∂(κ θ) := by
  cases nonempty_fintype Θ
  let π : Measure Θ := uniformOn (Set.univ : Set Θ)
  have hcard_pos : (0 : ℝ) < Fintype.card Θ := Nat.cast_pos.mpr Fintype.card_pos
  have hπ_pt : ∀ θ : Θ, π.real {θ} = (Fintype.card Θ : ℝ)⁻¹ := fun θ ↦ by
    rw [Measure.real, uniformOn_univ, Measure.count_singleton, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
  have hθ₀_pos : 0 < π.real {θ₀} := by rw [hπ_pt θ₀]; exact inv_pos.mpr hcard_pos
  have h_base := hη.integral_posterior_le_test hθ₀_pos
    (MeasurableSet.of_discrete (s := (↑s : Set Θ))) hφ_meas hφ
  have h_sum : (π.real {θ₀})⁻¹ * ∫ θ in (↑s : Set Θ), (∫ x, (1 - φ x) ∂(κ θ)) ∂π =
      ∑ θ ∈ s, ∫ x, (1 - φ x) ∂(κ θ) := by
    rw [setIntegral_finset s Integrable.of_finite.integrableOn, hπ_pt θ₀, inv_inv]
    simp_rw [hπ_pt, smul_eq_mul, ← Finset.mul_sum, ← mul_assoc,
      mul_inv_cancel₀ hcard_pos.ne', one_mul]
  rwa [h_sum] at h_base

/-- Uniform-prior posterior testing inequality for `ProbabilityTheory.countableBayesPosteriorKernel`
on a finite nonempty discrete parameter space $\Theta$. -/
theorem integral_countableBayesPosteriorKernel_uniform_le_sum_test
    [Countable 𝒳] [MeasurableSingletonClass 𝒳]
    [Finite Θ] [Nonempty Θ] [DiscreteMeasurableSpace Θ]
    {κ : Kernel Θ 𝒳} [IsMarkovKernel κ] (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (θ₀ : Θ) (s : Finset Θ) {φ : 𝒳 → ℝ} (hφ_meas : Measurable φ)
    (hφ : ∀ x, φ x ∈ Set.Icc 0 1) :
    ∫ x, (countableBayesPosteriorKernel (uniformOn Set.univ) κ π₀ x).real (↑s) ∂(κ θ₀) ≤
      ∫ x, φ x ∂(κ θ₀) + ∑ θ ∈ s, ∫ x, (1 - φ x) ∂(κ θ) :=
  (isBayesPosterior_countableBayesPosteriorKernel (uniformOn Set.univ) κ π₀
    ).integral_posterior_uniform_le_sum_test θ₀ s hφ_meas hφ

end PosteriorTesting

/-! ### Associated sets and neighborhood enlargements -/

section AssociatedSets
variable {Θ : Type*}

/-- A subset $C \subseteq \Theta$ is associated with $D \subseteq \Theta$ under a neighborhood
assignment $B \colon \Theta \to \mathcal{P}(\Theta)$ if $B(\theta)$ is disjoint from $D$ for every
$\theta \notin C$. -/
def IsAssociatedUnder (B : Θ → Set Θ) (D C : Set Θ) : Prop := ∀ θ ∉ C, Disjoint (B θ) D

/-- Unfolding equation for `ProbabilityTheory.IsAssociatedUnder`. -/
theorem isAssociatedUnder_def (B : Θ → Set Θ) (D C : Set Θ) :
    IsAssociatedUnder B D C = (∀ θ ∉ C, Disjoint (B θ) D) := rfl

/-- Characterization of `ProbabilityTheory.IsAssociatedUnder`. -/
@[simp, grind =]
theorem isAssociatedUnder_iff {B : Θ → Set Θ} {D C : Set Θ} :
    IsAssociatedUnder B D C ↔ ∀ θ ∉ C, Disjoint (B θ) D := Iff.rfl

/-- Minimal $B$-enlargement $\{\theta \in \Theta \mid B(\theta) \cap D \ne \emptyset\}$ of a subset
$D \subseteq \Theta$ under $B \colon \Theta \to \mathcal{P}(\Theta)$. -/
def enlargeUnder (B : Θ → Set Θ) (D : Set Θ) : Set Θ := {θ | ¬ Disjoint (B θ) D}

/-- Unfolding equation for `ProbabilityTheory.enlargeUnder`. -/
theorem enlargeUnder_def (B : Θ → Set Θ) (D : Set Θ) :
    enlargeUnder B D = {θ | ¬ Disjoint (B θ) D} := rfl

/-- Membership characterization for `ProbabilityTheory.enlargeUnder`. -/
@[simp, grind =]
theorem mem_enlargeUnder_iff {B : Θ → Set Θ} {D : Set Θ} {θ : Θ} :
    θ ∈ enlargeUnder B D ↔ ¬ Disjoint (B θ) D := Iff.rfl

/-- Explicit intersection witness characterization for `ProbabilityTheory.enlargeUnder`. -/
theorem mem_enlargeUnder_iff_exists {B : Θ → Set Θ} {D : Set Θ} {θ : Θ} :
    θ ∈ enlargeUnder B D ↔ ∃ η ∈ B θ, η ∈ D := Set.not_disjoint_iff

/-- `enlargeUnder B D` is associated with $D$ under $B$. -/
theorem isAssociatedUnder_enlargeUnder (B : Θ → Set Θ) (D : Set Θ) :
    IsAssociatedUnder B D (enlargeUnder B D) := by
  intro θ hθ; simpa [mem_enlargeUnder_iff] using hθ

/-- Minimality of `enlargeUnder B D`: every subset $C$ associated with $D$ under $B$ contains
`enlargeUnder B D`. -/
theorem enlargeUnder_subset_of_isAssociatedUnder {B : Θ → Set Θ} {D C : Set Θ}
    (h : IsAssociatedUnder B D C) : enlargeUnder B D ⊆ C := by
  intro θ hθ; by_contra hnot; exact hθ (h θ hnot)

/-- Equivalence between `IsAssociatedUnder B D C` and containment `enlargeUnder B D ⊆ C`. -/
theorem isAssociatedUnder_iff_enlargeUnder_subset {B : Θ → Set Θ} {D C : Set Θ} :
    IsAssociatedUnder B D C ↔ enlargeUnder B D ⊆ C :=
  ⟨enlargeUnder_subset_of_isAssociatedUnder,
    fun hsub θ hθ ↦ isAssociatedUnder_enlargeUnder B D θ fun hmem ↦ hθ (hsub hmem)⟩

/-- When $\theta \in B(\theta)$ for every $\theta \in \Theta$, `enlargeUnder B D` contains $D$. -/
theorem subset_enlargeUnder_of_mem_self {B : Θ → Set Θ} (hrefl : ∀ θ, θ ∈ B θ) (D : Set Θ) :
    D ⊆ enlargeUnder B D := fun θ hθ ↦ mem_enlargeUnder_iff_exists.mpr ⟨θ, hrefl θ, hθ⟩

/-- Under singleton neighborhoods $B(\theta) = \{\theta\}$, `enlargeUnder` leaves $D$ unchanged. -/
@[simp]
theorem enlargeUnder_singleton (D : Set Θ) : enlargeUnder (fun θ ↦ {θ}) D = D := by
  ext θ; simp [mem_enlargeUnder_iff]

/-- Every set $D \subseteq \Theta$ is associated with itself under singleton neighborhoods
$B(\theta) = \{\theta\}$. -/
theorem isAssociatedUnder_singleton_self (D : Set Θ) : IsAssociatedUnder (fun θ ↦ {θ}) D D := by
  rw [isAssociatedUnder_iff_enlargeUnder_subset, enlargeUnder_singleton]

end AssociatedSets

/-! ### Credible sets, confidence sets, and direct coverage -/

section CredibleAndConfidenceSets
variable {Θ 𝒳 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝒳]

/-- Set-valued map $D \colon \mathcal{X} \to \mathcal{P}(\Theta)$ is a $\mu$-almost-sure Bayesian
credible set of credibility level $\mathrm{level} \in \mathbb{R}$ under posterior kernel $\eta$ if
each $D(x)$ is measurable and $\eta_{\mathbb{R}}(x, D(x)) \ge \mathrm{level}$ for $\mu$-almost
every $x \in \mathcal{X}$. -/
def IsCredibleSet (μ : Measure 𝒳) (η : Kernel 𝒳 Θ) (level : ℝ) (D : 𝒳 → Set Θ) : Prop :=
  (∀ x, MeasurableSet (D x)) ∧ ∀ᵐ x ∂μ, level ≤ (η x).real (D x)

/-- Unfolding equation for `ProbabilityTheory.IsCredibleSet`. -/
theorem isCredibleSet_def (μ : Measure 𝒳) (η : Kernel 𝒳 Θ) (level : ℝ) (D : 𝒳 → Set Θ) :
    IsCredibleSet μ η level D =
      ((∀ x, MeasurableSet (D x)) ∧ ∀ᵐ x ∂μ, level ≤ (η x).real (D x)) := rfl

/-- Characterization of `ProbabilityTheory.IsCredibleSet`. -/
@[simp, grind =]
theorem isCredibleSet_iff {μ : Measure 𝒳} {η : Kernel 𝒳 Θ} {level : ℝ} {D : 𝒳 → Set Θ} :
    IsCredibleSet μ η level D ↔
      (∀ x, MeasurableSet (D x)) ∧ ∀ᵐ x ∂μ, level ≤ (η x).real (D x) := Iff.rfl

/-- Under a Markov posterior kernel $\eta$, credibility at level $\mathrm{level}$ is equivalent to
$\eta_{\mathbb{R}}(x, D(x)^c) \le 1 - \mathrm{level}$ holding $\mu$-almost everywhere. -/
theorem isCredibleSet_iff_compl_le {μ : Measure 𝒳} {η : Kernel 𝒳 Θ} [IsMarkovKernel η]
    {level : ℝ} {D : 𝒳 → Set Θ} :
    IsCredibleSet μ η level D ↔
      (∀ x, MeasurableSet (D x)) ∧ ∀ᵐ x ∂μ, (η x).real (D x)ᶜ ≤ 1 - level := by
  refine ⟨fun ⟨hm, hae⟩ ↦ ⟨hm, hae.mono fun x hx ↦ ?_⟩,
    fun ⟨hm, hae⟩ ↦ ⟨hm, hae.mono fun x hx ↦ ?_⟩⟩ <;>
    linarith [probReal_add_probReal_compl (μ := η x) (hm x)]

/-- Under a Markov posterior kernel $\eta$, credibility at level $1 - a$ is equivalent to
$\eta_{\mathbb{R}}(x, D(x)^c) \le a$ holding $\mu$-almost everywhere. -/
theorem isCredibleSet_one_sub_iff {μ : Measure 𝒳} {η : Kernel 𝒳 Θ} [IsMarkovKernel η]
    {a : ℝ} {D : 𝒳 → Set Θ} :
    IsCredibleSet μ η (1 - a) D ↔
      (∀ x, MeasurableSet (D x)) ∧ ∀ᵐ x ∂μ, (η x).real (D x)ᶜ ≤ a := by
  rw [isCredibleSet_iff_compl_le, sub_sub_cancel]

/-- Credibility transfers from $\mu$ to any measure $\nu \ll \mu$. -/
theorem IsCredibleSet.mono_ac {μ ν : Measure 𝒳} {η : Kernel 𝒳 Θ} {level : ℝ} {D : 𝒳 → Set Θ}
    (h : IsCredibleSet μ η level D) (hac : ν ≪ μ) : IsCredibleSet ν η level D :=
  ⟨h.1, hac.ae_le h.2⟩

/-- Monotonicity of `IsCredibleSet` under lowering the credibility level. -/
theorem IsCredibleSet.mono_level {μ : Measure 𝒳} {η : Kernel 𝒳 Θ} {level level' : ℝ}
    {D : 𝒳 → Set Θ} (h : IsCredibleSet μ η level D) (hle : level' ≤ level) :
    IsCredibleSet μ η level' D := ⟨h.1, h.2.mono fun _ hx ↦ hle.trans hx⟩

/-- Set-valued map $C \colon \mathcal{X} \to \mathcal{P}(\Theta)$ is a frequentist confidence set of
non-coverage level $a$ (confidence level $1 - a$) under sampling kernel $\kappa$ if
$\kappa_{\mathbb{R}}(\theta, \{x \mid \theta \notin C(x)\}) \le a$ for every $\theta \in \Theta$. -/
def IsConfidenceSet (κ : Kernel Θ 𝒳) (a : ℝ) (C : 𝒳 → Set Θ) : Prop :=
  ∀ θ : Θ, (κ θ).real {x | θ ∉ C x} ≤ a

/-- Unfolding equation for `ProbabilityTheory.IsConfidenceSet`. -/
theorem isConfidenceSet_def (κ : Kernel Θ 𝒳) (a : ℝ) (C : 𝒳 → Set Θ) :
    IsConfidenceSet κ a C = (∀ θ : Θ, (κ θ).real {x | θ ∉ C x} ≤ a) := rfl

/-- Characterization of `ProbabilityTheory.IsConfidenceSet`. -/
@[simp, grind =]
theorem isConfidenceSet_iff {κ : Kernel Θ 𝒳} {a : ℝ} {C : 𝒳 → Set Θ} :
    IsConfidenceSet κ a C ↔ ∀ θ : Θ, (κ θ).real {x | θ ∉ C x} ≤ a := Iff.rfl

/-- Under a Markov likelihood kernel $\kappa$, a confidence set $C$ with non-coverage bound $a$ and
measurable coverage event $\{x \mid \theta \in C(x)\}$ covers $\theta$ with probability at least
$1 - a$. -/
theorem IsConfidenceSet.coverage_ge_one_sub {κ : Kernel Θ 𝒳} [IsMarkovKernel κ] {a : ℝ}
    {C : 𝒳 → Set Θ} (hC : IsConfidenceSet κ a C) {θ : Θ} (hm : MeasurableSet {x | θ ∈ C x}) :
    1 - a ≤ (κ θ).real {x | θ ∈ C x} := by
  have hle : (κ θ).real {x | θ ∈ C x}ᶜ ≤ a := hC θ
  linarith [probReal_add_probReal_compl (μ := κ θ) hm]

/-- Local prior predictive non-coverage bound: if $\pi$ is a probability prior, $\eta$ is a Bayes
posterior for $(\pi, \kappa)$, $D$ has $P^\pi$-almost-sure posterior non-credibility at most
$a \ge 0$, and $C(x)$ is associated with $D(x)$ under $B$ for every $x$, then at any $\theta_0$ with
$\pi_{\mathbb{R}}(B(\theta_0)) > 0$,
$P^{\pi \mid B(\theta_0)}_{\mathbb{R}}(\{x \mid \theta_0 \notin C(x)\}) \le
a / \pi_{\mathbb{R}}(B(\theta_0))$. -/
theorem localPriorPredictive_noncoverage_le {π : Measure Θ} [IsProbabilityMeasure π]
    {κ : Kernel Θ 𝒳} [IsMarkovKernel κ] {η : Kernel 𝒳 Θ} [IsMarkovKernel η]
    (hη : IsBayesPosterior π κ η) {B : Θ → Set Θ} {D C : 𝒳 → Set Θ}
    (hD : ∀ x, MeasurableSet (D x)) (hDC : ∀ x, IsAssociatedUnder B (D x) (C x))
    {θ₀ : Θ} (hB : MeasurableSet (B θ₀)) (hC : MeasurableSet {x | θ₀ ∉ C x})
    (hb : 0 < π.real (B θ₀)) {a : ℝ} (ha : 0 ≤ a)
    (hcred : ∀ᵐ x ∂(priorPredictive π κ), (η x).real (D x)ᶜ ≤ a) :
    (localPriorPredictive π κ (B θ₀)).real {x | θ₀ ∉ C x} ≤ a / π.real (B θ₀) := by
  rw [localPriorPredictive_real_apply π κ hB hC (measure_ne_top π (B θ₀)),
    ← hη.setIntegral_real hC hB, div_eq_inv_mul]
  gcongr
  have hint : Integrable (fun x ↦ (η x).real (B θ₀))
      ((priorPredictive π κ).restrict {x | θ₀ ∉ C x}) :=
    (integrable_kernel_measureReal η hB).restrict
  have hae_sub : ∀ᵐ x ∂((priorPredictive π κ).restrict {x | θ₀ ∉ C x}),
      (η x).real (B θ₀) ≤ a := by
    filter_upwards [ae_restrict_mem hC, ae_restrict_of_ae hcred] with x hx hxa
    have _ := hD x
    exact (measureReal_mono (hDC x θ₀ hx).subset_compl_right (measure_ne_top (η x) _)).trans hxa
  calc
    ∫ x in {x | θ₀ ∉ C x}, (η x).real (B θ₀) ∂(priorPredictive π κ) ≤
        ∫ _ in {x | θ₀ ∉ C x}, a ∂(priorPredictive π κ) :=
      integral_mono_ae hint (integrable_const a) hae_sub
    _ = (priorPredictive π κ).real {x | θ₀ ∉ C x} * a := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ 1 * a := mul_le_mul_of_nonneg_right measureReal_le_one ha
    _ = a := one_mul a

/-- Direct singleton frequentist non-coverage bound: for a probability prior $\pi$ with
$\pi_{\mathbb{R}}(\{\theta_0\}) > 0$ and a $(1 - a)$-credible set $D$, the sampling probability
that $D(X)$ misses $\theta_0$ under $\kappa(\theta_0)$ is at most
$a / \pi_{\mathbb{R}}(\{\theta_0\})$. -/
theorem singleton_noncoverage_le [MeasurableSingletonClass Θ]
    {π : Measure Θ} [IsProbabilityMeasure π] {κ : Kernel Θ 𝒳} [IsMarkovKernel κ]
    {η : Kernel 𝒳 Θ} [IsMarkovKernel η] (hη : IsBayesPosterior π κ η)
    {θ₀ : Θ} (hb : 0 < π.real {θ₀}) {D : 𝒳 → Set Θ} (hD : ∀ x, MeasurableSet (D x))
    (hm : MeasurableSet {x | θ₀ ∉ D x}) {a : ℝ} (ha : 0 ≤ a)
    (hcred : ∀ᵐ x ∂(priorPredictive π κ), (η x).real (D x)ᶜ ≤ a) :
    (κ θ₀).real {x | θ₀ ∉ D x} ≤ a / π.real {θ₀} := by
  have h₀ : π {θ₀} ≠ 0 := by intro hz; simp [Measure.real, hz] at hb
  have h := localPriorPredictive_noncoverage_le hη hD
    (fun x ↦ isAssociatedUnder_singleton_self (D x)) (measurableSet_singleton θ₀) hm hb ha hcred
  rwa [localPriorPredictive_singleton κ h₀ (measure_ne_top π {θ₀})] at h

/-- Direct singleton frequentist coverage lower bound: under $\pi_{\mathbb{R}}(\{\theta_0\}) > 0$, a
$(1 - a)$-credible set $D$ covers $\theta_0$ under $\kappa(\theta_0)$ with probability at least
$1 - a / \pi_{\mathbb{R}}(\{\theta_0\})$. -/
theorem singleton_coverage_ge_one_sub [MeasurableSingletonClass Θ]
    {π : Measure Θ} [IsProbabilityMeasure π] {κ : Kernel Θ 𝒳} [IsMarkovKernel κ]
    {η : Kernel 𝒳 Θ} [IsMarkovKernel η] (hη : IsBayesPosterior π κ η)
    {θ₀ : Θ} (hb : 0 < π.real {θ₀}) {D : 𝒳 → Set Θ} (hD : ∀ x, MeasurableSet (D x))
    (hm : MeasurableSet {x | θ₀ ∉ D x}) {a : ℝ} (ha : 0 ≤ a)
    (hcred : ∀ᵐ x ∂(priorPredictive π κ), (η x).real (D x)ᶜ ≤ a) :
    1 - a / π.real {θ₀} ≤ (κ θ₀).real {x | θ₀ ∈ D x} := by
  have hnoncov : (κ θ₀).real {x | θ₀ ∈ D x}ᶜ ≤ a / π.real {θ₀} :=
    singleton_noncoverage_le hη hb hD hm ha hcred
  have hmem_meas : MeasurableSet {x | θ₀ ∈ D x} := by convert hm.compl using 1; ext x; simp
  linarith [probReal_add_probReal_compl (μ := κ θ₀) hmem_meas]

end CredibleAndConfidenceSets

/-! ### Metric-ball credible diameter, frequentist coverage, and rate sharpness -/

section MetricBallCredibleSets

/-- Metric-ball credible diameter and frequentist coverage bounds: if an estimator
$\hat{\theta} \colon \mathcal{X} \to \Theta$ into a pseudo-metric parameter space $(\Theta, d)$ has
$\kappa_{\mathbb{R}}(\theta, \{x \mid d(\hat{\theta}(x), \theta) \ge \delta\}) \le a^2 / 4$
for $\pi$-almost every $\theta$, then $C(x) := B(\hat{\theta}(x), \delta)$ has metric diameter at
most $2\delta$, posterior non-credibility $\ge a / 2$ with $P^\pi$-probability at most $a / 2$ and
$\kappa(\theta_0)$-probability at most $a / (2\,\pi_{\mathbb{R}}(\{\theta_0\}))$, and frequentist
coverage of $\theta_0$ at least $1 - a / \pi_{\mathbb{R}}(\{\theta_0\})$. -/
theorem metricBall_credible_and_coverage {Θ 𝒳 : Type*} [PseudoMetricSpace Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [MeasurableSpace 𝒳]
    {π : Measure Θ} [IsProbabilityMeasure π] {κ : Kernel Θ 𝒳} [IsMarkovKernel κ]
    {η : Kernel 𝒳 Θ} [IsMarkovKernel η] (hη : IsBayesPosterior π κ η)
    {θ₀ : Θ} (hθ₀ : 0 < π.real {θ₀}) {θHat : 𝒳 → Θ}
    (hdist : Measurable fun p : 𝒳 × Θ ↦ dist (θHat p.1) p.2)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    (hest : ∀ᵐ θ ∂π, (κ θ).real {x | δ ≤ dist (θHat x) θ} ≤ a ^ 2 / 4) :
    (∀ x, Metric.diam (Metric.ball (θHat x) δ) ≤ 2 * δ) ∧
      (priorPredictive π κ).real
          {x | a / 2 ≤ (η x).real (Metric.ball (θHat x) δ)ᶜ} ≤ a / 2 ∧
      (κ θ₀).real
          {x | a / 2 ≤ (η x).real (Metric.ball (θHat x) δ)ᶜ} ≤ a / (2 * π.real {θ₀}) ∧
      (κ θ₀).real {x | θ₀ ∉ Metric.ball (θHat x) δ} ≤ a / π.real {θ₀} ∧
      1 - a / π.real {θ₀} ≤ (κ θ₀).real {x | θ₀ ∈ Metric.ball (θHat x) δ} := by
  let C : 𝒳 → Set Θ := fun x ↦ Metric.ball (θHat x) δ
  let E : Set (𝒳 × Θ) := {p | δ ≤ dist (θHat p.1) p.2}
  have hE : MeasurableSet E := hdist measurableSet_Ici
  have hsec_left : ∀ x, {θ | (x, θ) ∈ E} = (C x)ᶜ := fun x ↦ by
    ext θ; simp [E, C, Metric.mem_ball, dist_comm]
  let g : 𝒳 → ℝ := fun x ↦ (η x).real (C x)ᶜ
  have hg_meas : Measurable g := by
    have h_eq : g = fun x ↦ (η x {θ | (x, θ) ∈ E}).toReal := by
      ext x; simp [g, Measure.real, hsec_left]
    rw [h_eq]; exact (measurable_kernel_section_measure η hE).ennreal_toReal
  have hg_int : Integrable g (priorPredictive π κ) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have h_mean : ∫ x, g x ∂(priorPredictive π κ) ≤ a ^ 2 / 4 := by
    have h_joint := hη.integral_real_joint hE
    simp_rw [hsec_left] at h_joint
    rw [show (∫ x, g x ∂priorPredictive π κ) = ∫ θ, (κ θ).real {x | (x, θ) ∈ E} ∂π from h_joint]
    have h_rhs_meas : Measurable fun θ ↦ (κ θ).real {x | (x, θ) ∈ E} :=
      (measurable_kernel_section_measure κ (measurable_swap hE)).ennreal_toReal
    have h_rhs_int : Integrable (fun θ ↦ (κ θ).real {x | (x, θ) ∈ E}) π :=
      Integrable.of_bound h_rhs_meas.aestronglyMeasurable 1 (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    exact (integral_mono_ae h_rhs_int (integrable_const _) hest).trans_eq (by simp)
  let Bbad : Set 𝒳 := {x | a / 2 ≤ g x}
  have hBbad_meas : MeasurableSet Bbad := hg_meas measurableSet_Ici
  have h_markov : (priorPredictive π κ).real Bbad ≤ a / 2 := by
    have hmul := mul_meas_ge_le_integral_of_nonneg (μ := priorPredictive π κ)
      (Eventually.of_forall fun x ↦ (measureReal_nonneg : 0 ≤ g x)) hg_int (a / 2)
    refine ((le_div_iff₀' (half_pos ha)).mpr (hmul.trans h_mean)).trans_eq ?_
    field_simp [ha.ne']; ring
  have h_bad_θ₀ : (κ θ₀).real Bbad ≤ a / (2 * π.real {θ₀}) := by
    have h_le_enn : π {θ₀} * κ θ₀ Bbad ≤ priorPredictive π κ Bbad := by
      rw [priorPredictive_apply π κ hBbad_meas]
      exact (setLIntegral_singleton_eq π (fun θ ↦ κ θ Bbad) θ₀).symm.trans_le
        (setLIntegral_le_lintegral {θ₀} _)
    have htr := ENNReal.toReal_mono (measure_ne_top (priorPredictive π κ) Bbad) h_le_enn
    rw [ENNReal.toReal_mul] at htr
    exact ((le_div_iff₀' hθ₀).mpr (htr.trans h_markov)).trans_eq (div_div a 2 (π.real {θ₀}))
  let A : Set 𝒳 := {x | θ₀ ∉ C x}
  have hA_meas : MeasurableSet A := by
    have hA_eq : A = {x | (x, θ₀) ∈ E} := by ext x; simp [A, E, C, Metric.mem_ball, dist_comm]
    rw [hA_eq]; exact measurable_prodMk_right hE
  have h_noncov : (κ θ₀).real A ≤ a / π.real {θ₀} := by
    have h_disint := hη.setIntegral_real hA_meas (measurableSet_singleton θ₀)
    have hR_singleton : ∫ θ in ({θ₀} : Set Θ), (κ θ).real A ∂π = π.real {θ₀} * (κ θ₀).real A := by
      rw [setIntegral_congr_fun (measurableSet_singleton θ₀)
        (g := fun _ ↦ (κ θ₀).real A) (fun θ hθ ↦ by rw [Set.mem_singleton_iff.mp hθ]),
        setIntegral_const, smul_eq_mul]
    rw [hR_singleton, ← integral_indicator hA_meas] at h_disint
    have hint_lhs : Integrable (A.indicator fun x ↦ (η x).real {θ₀}) (priorPredictive π κ) :=
      (integrable_kernel_measureReal η (measurableSet_singleton θ₀)).indicator hA_meas
    have hBbad_int : Integrable (Bbad.indicator (1 : 𝒳 → ℝ)) (priorPredictive π κ) :=
      (integrable_const (1 : ℝ)).indicator hBbad_meas
    have hpt : ∀ x, A.indicator (fun x ↦ (η x).real {θ₀}) x ≤
        Bbad.indicator (1 : 𝒳 → ℝ) x + a / 2 := fun x ↦ by
      by_cases hxbad : x ∈ Bbad
      · rw [Set.indicator_of_mem hxbad, Pi.one_apply]
        by_cases hxA : x ∈ A
        · rw [Set.indicator_of_mem hxA]; linarith [measureReal_le_one (μ := η x) (s := {θ₀})]
        · rw [Set.indicator_of_notMem hxA]; linarith
      · rw [Set.indicator_of_notMem hxbad, zero_add]
        have hxlt : (η x).real (C x)ᶜ < a / 2 := not_le.mp (show ¬ a / 2 ≤ g x from hxbad)
        by_cases hxA : x ∈ A
        · rw [Set.indicator_of_mem hxA]
          have hsub : ({θ₀} : Set Θ) ⊆ (C x)ᶜ :=
            Set.singleton_subset_iff.mpr (show θ₀ ∈ (C x)ᶜ from hxA)
          exact (measureReal_mono hsub (measure_ne_top (η x) _)).trans hxlt.le
        · rw [Set.indicator_of_notMem hxA]; linarith
    refine (le_div_iff₀' hθ₀).mpr ?_
    rw [← h_disint]
    calc
      ∫ x, A.indicator (fun x ↦ (η x).real {θ₀}) x ∂(priorPredictive π κ) ≤
          ∫ x, (Bbad.indicator (1 : 𝒳 → ℝ) x + a / 2) ∂(priorPredictive π κ) :=
        integral_mono hint_lhs (hBbad_int.add (integrable_const (a / 2))) hpt
      _ = (priorPredictive π κ).real Bbad + a / 2 := by
        rw [integral_add hBbad_int (integrable_const (a / 2)), integral_indicator_one hBbad_meas,
          integral_const, probReal_univ, one_smul]
      _ ≤ a / 2 + a / 2 := by gcongr
      _ = a := add_halves a
  have h_cov : 1 - a / π.real {θ₀} ≤ (κ θ₀).real {x | θ₀ ∈ C x} := by
    have hmem_meas : MeasurableSet {x | θ₀ ∈ C x} := by
      convert hA_meas.compl using 1; ext x; simp [A]
    have hnc : (κ θ₀).real {x | θ₀ ∈ C x}ᶜ ≤ a / π.real {θ₀} := h_noncov
    linarith [probReal_add_probReal_compl (μ := κ θ₀) hmem_meas]
  exact ⟨fun _ ↦ Metric.diam_ball hδ, h_markov, h_bad_θ₀, h_noncov, h_cov⟩

/-- Sequential metric-ball credible-diameter and asymptotic coverage corollary under
$a_n = o(\pi_{n, \mathbb{R}}(\{\theta_{0, n}\}))$. -/
theorem tendsto_metricBall_credible_and_coverage
    {Θ 𝒳 : ℕ → Type*} [∀ n, PseudoMetricSpace (Θ n)] [∀ n, MeasurableSpace (Θ n)]
    [∀ n, MeasurableSingletonClass (Θ n)] [∀ n, MeasurableSpace (𝒳 n)]
    {π : ∀ n, Measure (Θ n)} [∀ n, IsProbabilityMeasure (π n)]
    {κ : ∀ n, Kernel (Θ n) (𝒳 n)} [∀ n, IsMarkovKernel (κ n)]
    {η : ∀ n, Kernel (𝒳 n) (Θ n)} [∀ n, IsMarkovKernel (η n)]
    (hη : ∀ n, IsBayesPosterior (π n) (κ n) (η n))
    {θ₀ : ∀ n, Θ n} (hθ₀ : ∀ n, 0 < (π n).real {θ₀ n})
    {θHat : ∀ n, 𝒳 n → Θ n}
    (hdist : ∀ n, Measurable fun p : 𝒳 n × Θ n ↦ dist (θHat n p.1) p.2)
    {a δ : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hδ : ∀ n, 0 ≤ δ n)
    (hest : ∀ n, ∀ᵐ θ ∂(π n), (κ n θ).real {x | δ n ≤ dist (θHat n x) θ} ≤ a n ^ 2 / 4)
    (hab : a =o[atTop] fun n ↦ (π n).real {θ₀ n}) :
    (∀ n x, Metric.diam (Metric.ball (θHat n x) (δ n)) ≤ 2 * δ n) ∧
      Tendsto (fun n ↦ (κ n (θ₀ n)).real
        {x | 1 - a n / 2 ≤ (η n x).real (Metric.ball (θHat n x) (δ n))}) atTop (nhds 1) ∧
      Tendsto (fun n ↦ (κ n (θ₀ n)).real
        {x | θ₀ n ∈ Metric.ball (θHat n x) (δ n)}) atTop (nhds 1) := by
  have hstep := fun n ↦ metricBall_credible_and_coverage (hη n) (hθ₀ n) (hdist n)
    (ha n) (hδ n) (hest n)
  have hdiv : Tendsto (fun n ↦ a n / (π n).real {θ₀ n}) atTop (nhds 0) := hab.tendsto_div_nhds_zero
  have h_cred : Tendsto (fun n ↦ (κ n (θ₀ n)).real
      {x | 1 - a n / 2 ≤ (η n x).real (Metric.ball (θHat n x) (δ n))}) atTop (nhds 1) := by
    have hlow : Tendsto (fun n ↦ 1 - (1 / 2 : ℝ) * (a n / (π n).real {θ₀ n})) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hdiv.const_mul (1 / 2 : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n ↦ ?_)
      (fun _ ↦ measureReal_le_one)
    let C := fun x ↦ Metric.ball (θHat n x) (δ n)
    let E : Set (𝒳 n × Θ n) := {p | δ n ≤ dist (θHat n p.1) p.2}
    have hE : MeasurableSet E := (hdist n) measurableSet_Ici
    have hsec : ∀ x, {θ | (x, θ) ∈ E} = (C x)ᶜ := fun x ↦ by
      ext θ; simp [E, C, Metric.mem_ball, dist_comm]
    have hg_meas : Measurable fun x ↦ (η n x).real (C x)ᶜ := by
      have h_eq : (fun x ↦ (η n x).real (C x)ᶜ) = fun x ↦ (η n x {θ | (x, θ) ∈ E}).toReal := by
        ext x; simp [Measure.real, hsec]
      rw [h_eq]; exact (measurable_kernel_section_measure (η n) hE).ennreal_toReal
    have hBbad_meas : MeasurableSet {x | a n / 2 ≤ (η n x).real (C x)ᶜ} :=
      hg_meas measurableSet_Ici
    have hsub : {x | a n / 2 ≤ (η n x).real (C x)ᶜ}ᶜ ⊆
        {x | 1 - a n / 2 ≤ (η n x).real (C x)} := fun x hx ↦ by
      have hxlt : (η n x).real (C x)ᶜ < a n / 2 :=
        not_le.mp (show ¬ a n / 2 ≤ (η n x).real (C x)ᶜ from hx)
      have hC_meas : MeasurableSet (C x) :=
        MeasurableSet.of_compl (by rw [← hsec x]; exact measurable_prodMk_left hE)
      change 1 - a n / 2 ≤ (η n x).real (C x)
      linarith [hxlt, probReal_add_probReal_compl (μ := η n x) hC_meas]
    have hcompl_eq : 1 - (κ n (θ₀ n)).real {x | a n / 2 ≤ (η n x).real (C x)ᶜ} =
        (κ n (θ₀ n)).real {x | a n / 2 ≤ (η n x).real (C x)ᶜ}ᶜ := by
      linarith [probReal_add_probReal_compl (μ := κ n (θ₀ n)) hBbad_meas]
    calc
      1 - (1 / 2 : ℝ) * (a n / (π n).real {θ₀ n}) = 1 - a n / (2 * (π n).real {θ₀ n}) := by ring
      _ ≤ 1 - (κ n (θ₀ n)).real {x | a n / 2 ≤ (η n x).real (C x)ᶜ} :=
          sub_le_sub_left (hstep n).2.2.1 1
      _ = (κ n (θ₀ n)).real {x | a n / 2 ≤ (η n x).real (C x)ᶜ}ᶜ := hcompl_eq
      _ ≤ (κ n (θ₀ n)).real {x | 1 - a n / 2 ≤ (η n x).real (C x)} :=
          measureReal_mono hsub (measure_ne_top _ _)
  have h_cov : Tendsto (fun n ↦ (κ n (θ₀ n)).real
      {x | θ₀ n ∈ Metric.ball (θHat n x) (δ n)}) atTop (nhds 1) := by
    have hlow : Tendsto (fun n ↦ 1 - a n / (π n).real {θ₀ n}) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hdiv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun n ↦ (hstep n).2.2.2.2) (fun _ ↦ measureReal_le_one)
  exact ⟨fun n x ↦ (hstep n).1 x, h_cred, h_cov⟩

/-- Sharpness of $a_n = o(\pi_{n, \mathbb{R}}(\{\theta_{0, n}\}))$ for high-probability
bounded-diameter credibility: on $\Theta = \{0, 3\} \subset \mathbb{R}$ with $\delta = 1$ and
$\mathcal{X} = \mathrm{Bool}$, $b_n = 4^{-(n + 1)}$ and $a_n = 2^{-(n + 1)}$ satisfy $a_n \to 0$,
$b_n \to 0$, $a_n \ne o(b_n)$, and estimator tail $\le a_n^2 / 4$, while the $\kappa_n(0)$-mass of
observations admitting any subset $C \subseteq \Theta$ of diameter $\le 2$ and posterior mass
$\ge 9 / 10$ tends to $0$. -/
theorem not_tendsto_credible_prob_without_isLittleO_witness :
    let Θ := ({0, 3} : Set ℝ)
    let θ₀ : Θ := ⟨0, Set.mem_insert 0 {3}⟩
    let θ₁ : Θ := ⟨3, Set.mem_insert_of_mem 0 (Set.mem_singleton 3)⟩
    let b : ℕ → ℝ := fun n ↦ (4 : ℝ)⁻¹ ^ (n + 1)
    let a : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1)
    let π : ℕ → Measure Θ := fun n ↦
      ENNReal.ofReal (b n) • Measure.dirac θ₀ + ENNReal.ofReal (1 - b n) • Measure.dirac θ₁
    let κ : ℕ → Kernel Θ Bool := fun n ↦
      ⟨fun θ ↦ if θ = θ₀ then
          ENNReal.ofReal (1 - a n ^ 2 / 4) • Measure.dirac false +
            ENNReal.ofReal (a n ^ 2 / 4) • Measure.dirac true
        else
          ENNReal.ofReal (a n ^ 2 / 4) • Measure.dirac false +
            ENNReal.ofReal (1 - a n ^ 2 / 4) • Measure.dirac true, Measurable.of_discrete⟩
    let θHat : Bool → Θ := fun x ↦ if x then θ₁ else θ₀
    (∀ n, IsProbabilityMeasure (π n)) ∧ (∀ n, IsMarkovKernel (κ n)) ∧
      (∀ n, (π n).real {θ₀} = b n) ∧ Tendsto a atTop (nhds 0) ∧ Tendsto b atTop (nhds 0) ∧
      ¬ (a =o[atTop] b) ∧
      (∀ n (θ : Θ), (κ n θ).real {x : Bool | 1 ≤ dist (θHat x) θ} ≤ a n ^ 2 / 4) ∧
      Tendsto (fun n ↦ (κ n θ₀).real {x : Bool | ∃ C : Set Θ, Metric.diam C ≤ 2 ∧
        9 / 10 ≤ (countableBayesPosteriorKernel (π n) (κ n) (π n) x).real C}) atTop (nhds 0) := by
  intro Θ θ₀ θ₁ b a π κ θHat
  have hθ_ne : θ₀ ≠ θ₁ := fun h ↦ by have hv := congrArg Subtype.val h; norm_num [θ₀, θ₁] at hv
  have hθ_dichot : ∀ θ : Θ, θ = θ₀ ∨ θ = θ₁ := fun ⟨_, hv⟩ ↦
    (Set.mem_insert_iff.mp hv).imp Subtype.ext fun h ↦ Subtype.ext (Set.mem_singleton_iff.mp h)
  have hb_pos : ∀ n, 0 < b n := fun n ↦ pow_pos (by norm_num) (n + 1)
  have hb_le : ∀ n, b n ≤ 1 / 4 := fun n ↦
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos n)).trans_eq (by norm_num)
  have ha_sq : ∀ n, a n ^ 2 / 4 = b n / 4 := fun n ↦ by
    dsimp only [a, b]; rw [← pow_mul, mul_comm (n + 1) 2, pow_mul]; norm_num
  have hε_nn : ∀ n, 0 ≤ a n ^ 2 / 4 := fun n ↦ by rw [ha_sq n]; linarith [hb_pos n]
  have hε_le : ∀ n, a n ^ 2 / 4 ≤ 1 / 16 := fun n ↦ by rw [ha_sq n]; linarith [hb_le n]
  have hπ_prob : ∀ n, IsProbabilityMeasure (π n) := fun n ↦
    two_point_dirac_univ θ₀ θ₁ (hb_pos n).le (by linarith [hb_le n]) (add_sub_cancel _ _)
  have hκ_markov : ∀ n, IsMarkovKernel (κ n) := fun n ↦ ⟨fun θ ↦ by
    change IsProbabilityMeasure (if θ = θ₀ then _ else _)
    split_ifs
    · exact two_point_dirac_univ false true (by linarith [hε_le n]) (hε_nn n) (sub_add_cancel _ _)
    · exact two_point_dirac_univ false true (hε_nn n) (by linarith [hε_le n]) (add_sub_cancel _ _)⟩
  have hπ_θ₀ : ∀ n, π n {θ₀} = ENNReal.ofReal (b n) := fun n ↦
    two_point_dirac_left hθ_ne (b n) (1 - b n)
  have hπ_θ₁ : ∀ n, π n {θ₁} = ENNReal.ofReal (1 - b n) := fun n ↦
    two_point_dirac_right hθ_ne (b n) (1 - b n)
  have ha_tendsto : Tendsto a atTop (nhds 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hb_tendsto : Tendsto b atTop (nhds 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hnot_littleO : ¬ (a =o[atTop] b) := fun ho ↦ by
    have hge : ∀ n, (1 : ℝ) ≤ a n / b n := fun n ↦ (le_div_iff₀ (hb_pos n)).mpr
      ((one_mul _).trans_le (pow_le_pow_left₀ (by norm_num) (by norm_num) (n + 1)))
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' ho.tendsto_div_nhds_zero hge; norm_num at hle
  have hbf_ne : false ≠ true := Bool.false_ne_true
  have hκ_θ₀_true : ∀ n, κ n θ₀ {true} = ENNReal.ofReal (a n ^ 2 / 4) := fun n ↦ by
    change ((if θ₀ = θ₀ then _ else _) : Measure Bool) {true} = _
    rw [ite_eq_left rfl]; exact two_point_dirac_right hbf_ne _ _
  have hκ_θ₀_false : ∀ n, κ n θ₀ {false} = ENNReal.ofReal (1 - a n ^ 2 / 4) := fun n ↦ by
    change ((if θ₀ = θ₀ then _ else _) : Measure Bool) {false} = _
    rw [ite_eq_left rfl]; exact two_point_dirac_left hbf_ne _ _
  have hκ_θ₁_false : ∀ n, κ n θ₁ {false} = ENNReal.ofReal (a n ^ 2 / 4) := fun n ↦ by
    change ((if θ₁ = θ₀ then _ else _) : Measure Bool) {false} = _
    rw [ite_eq_right hθ_ne.symm]; exact two_point_dirac_left hbf_ne _ _
  have hdist01 : dist θ₀ θ₁ = 3 := by change |(0 : ℝ) - 3| = 3; norm_num
  have h_est : ∀ n (θ : Θ), (κ n θ).real {x : Bool | 1 ≤ dist (θHat x) θ} ≤ a n ^ 2 / 4 := by
    intro n θ; rcases hθ_dichot θ with rfl | rfl
    · have hset : {x : Bool | 1 ≤ dist (θHat x) θ₀} = {true} := by
        ext x; cases x <;> simp [θHat, dist_self, dist_comm, hdist01]
      rw [hset, Measure.real, hκ_θ₀_true n, ENNReal.toReal_ofReal (hε_nn n)]
    · have hset : {x : Bool | 1 ≤ dist (θHat x) θ₁} = {false} := by
        ext x; cases x <;> simp [θHat, dist_self, hdist01]
      rw [hset, Measure.real, hκ_θ₁_false n, ENNReal.toReal_ofReal (hε_nn n)]
  have h_cred_tendsto : Tendsto (fun n ↦ (κ n θ₀).real {x : Bool | ∃ C : Set Θ,
      Metric.diam C ≤ 2 ∧ 9 / 10 ≤ (countableBayesPosteriorKernel (π n) (κ n) (π n) x).real C})
      atTop (nhds 0) := by
    have h_upper : Tendsto (fun n ↦ a n ^ 2 / 4) atTop (nhds 0) := by
      simp_rw [ha_sq]; simpa using hb_tendsto.div_const 4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    let _ := hπ_prob n; let _ := hκ_markov n
    let η := countableBayesPosteriorKernel (π n) (κ n) (π n)
    have h_false_not_mem : false ∉ {x : Bool | ∃ C : Set Θ, Metric.diam C ≤ 2 ∧
        9 / 10 ≤ (η x).real C} := by
      rintro ⟨C, hdiam, hmass⟩
      have h_bind_false : ((π n).bind (κ n)) {false} =
          ENNReal.ofReal (b n * (5 - 2 * b n) / 4) := by
        rw [Measure.bind_apply (measurableSet_singleton false) (κ n).aemeasurable]; dsimp only [π]
        rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
          lintegral_dirac, lintegral_dirac, hκ_θ₀_false n, hκ_θ₁_false n, ha_sq n,
          smul_eq_mul, smul_eq_mul,
          ← ENNReal.ofReal_mul (hb_pos n).le, ← ENNReal.ofReal_mul (by linarith [hb_le n]),
          ← ENNReal.ofReal_add (mul_nonneg (hb_pos n).le (by linarith [hb_le n]))
            (mul_nonneg (by linarith [hb_le n]) (by linarith [hb_pos n]))]; congr 1; ring
      have hw_pos : 0 < b n * (5 - 2 * b n) / 4 := by
        have h1 : 0 < b n := hb_pos n; have h2 : 0 < 5 - 2 * b n := by linarith [hb_le n]
        positivity
      have hrect0 := (map_swap_compProd_eq_compProd_iff.mp
        (map_swap_compProd_countableBayesPosteriorKernel (π := π n) (κ := κ n) (π n)))
        false (measurableSet_singleton θ₀)
      have hrect1 := (map_swap_compProd_eq_compProd_iff.mp
        (map_swap_compProd_countableBayesPosteriorKernel (π := π n) (κ := κ n) (π n)))
        false (measurableSet_singleton θ₁)
      rw [setLIntegral_singleton_eq, hπ_θ₀ n, hκ_θ₀_false n, ha_sq n,
        ← ENNReal.ofReal_mul (hb_pos n).le, h_bind_false] at hrect0
      rw [setLIntegral_singleton_eq, hπ_θ₁ n, hκ_θ₁_false n, ha_sq n,
        ← ENNReal.ofReal_mul (by linarith [hb_le n]), h_bind_false] at hrect1
      have hpost0 : (η false).real {θ₀} < 9 / 10 := by
        have htr := congrArg ENNReal.toReal hrect0
        rw [ENNReal.toReal_ofReal (mul_nonneg (hb_pos n).le (by linarith [hb_le n])),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hw_pos.le, ← Measure.real] at htr
        refine lt_of_mul_lt_mul_left ?_ hw_pos.le; rw [← htr]; nlinarith [hb_pos n, hb_le n]
      have hpost1 : (η false).real {θ₁} < 9 / 10 := by
        have htr := congrArg ENNReal.toReal hrect1
        rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith [hb_le n]) (by linarith [hb_pos n])),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hw_pos.le, ← Measure.real] at htr
        refine lt_of_mul_lt_mul_left ?_ hw_pos.le; rw [← htr]; nlinarith [hb_pos n, hb_le n]
      have hC_finite : C.Finite := ((Set.finite_singleton θ₁).insert θ₀).subset fun θ _ ↦ by
        rcases hθ_dichot θ with rfl | rfl <;> simp
      have hnot_both : ¬ (θ₀ ∈ C ∧ θ₁ ∈ C) := fun ⟨h0, h1⟩ ↦ by
        linarith [Metric.dist_le_diam_of_mem hC_finite.isBounded h0 h1]
      by_cases h0 : θ₀ ∈ C
      · have hsub0 : C ⊆ {θ₀} := fun θ hθ ↦ (hθ_dichot θ).elim Set.mem_singleton_of_eq fun h1 ↦
          False.elim (hnot_both ⟨h0, h1 ▸ hθ⟩)
        linarith [measureReal_mono hsub0 (measure_ne_top (η false) _)]
      · have hsub1 : C ⊆ {θ₁} := fun θ hθ ↦ (hθ_dichot θ).elim (fun h ↦ False.elim (h0 (h ▸ hθ)))
          Set.mem_singleton_of_eq
        linarith [measureReal_mono hsub1 (measure_ne_top (η false) _)]
    have hsub_true : {x : Bool | ∃ C : Set Θ, Metric.diam C ≤ 2 ∧
        9 / 10 ≤ (η x).real C} ⊆ {true} := fun x hx ↦ by
      cases x; exacts [False.elim (h_false_not_mem hx), Set.mem_singleton true]
    exact (measureReal_mono hsub_true (measure_ne_top (κ n θ₀) _)).trans_eq
      (by rw [Measure.real, hκ_θ₀_true n, ENNReal.toReal_ofReal (hε_nn n)])
  exact ⟨hπ_prob, hκ_markov,
    fun n ↦ by rw [Measure.real, hπ_θ₀ n, ENNReal.toReal_ofReal (hb_pos n).le],
    ha_tendsto, hb_tendsto, hnot_littleO, h_est, h_cred_tendsto⟩

end MetricBallCredibleSets

end ProbabilityTheory
