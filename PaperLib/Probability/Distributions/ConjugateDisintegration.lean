module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.MeasureTheory.Measure.Weighted
public import TauCeti.Probability.Distributions.BetaBinomial.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import TauCeti.Probability.Distributions.Gamma.Poisson
import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Discrete-Observation Bayes Disintegrations and Conjugate Posterior Laws

For a prior $\pi$ on $\Theta$ and a Markov kernel $\kappa \colon \Theta \leadsto K$ into a countable
measurable space $K$ with measurable singletons, Bayes' theorem reverses $\pi \otimes \kappa$ into
$(\pi.\mathrm{bind}\,\kappa) \otimes \kappa^\ast_{\pi, \kappa, \pi_0}$, weighting $\pi$ by
$\theta \mapsto \kappa(\theta, \{k\})$ whenever $(\pi.\mathrm{bind}\,\kappa)(\{k\}) \ne 0$.
Singleton-rectangle extensionality on $K \times \Theta$ identifies regular conditional posteriors on
standard Borel spaces and yields closed-form beta--binomial and gamma--Poisson disintegrations,
Diaconis--Ylvisaker affine expectations, variances, total expectation, and batch additivity.

## Main declarations

- `ProbabilityTheory.countableBayesPosteriorKernel`, `ProbabilityTheory.clampedBinomialKernel`,
  `ProbabilityTheory.betaBinomialPosteriorKernel`, `ProbabilityTheory.clampedPoissonKernel`,
  `ProbabilityTheory.gammaPoissonPosteriorKernel`, `ProbabilityTheory.gammaPoissonSeqUpdate`.
- `ProbabilityTheory.measure_eq_iff_singleton_prod_eq`,
  `ProbabilityTheory.map_swap_compProd_countableBayesPosteriorKernel`,
  `ProbabilityTheory.condDistrib_apply_eq_weighted_of_ne_zero`.
- `ProbabilityTheory.map_swap_compProd_betaMeasure_clampedBinomialKernel`,
  `ProbabilityTheory.condDistrib_apply_eq_betaMeasure_of_le`,
  `ProbabilityTheory.map_swap_compProd_gammaMeasure_clampedPoissonKernel`,
  `ProbabilityTheory.condDistrib_apply_eq_gammaMeasure`.

## References

* Michael Evans, Miaoshiqi Liu, Michael Moon, Sabrina Sixta, Siyi Wei, et al., *On Some Problems
  of Confidence Region Construction*, arXiv:2109.05332 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory
private lemma eq_of_ae_eq_of_singleton_ne_zero {K α : Type*} [MeasurableSpace K]
    {μ : Measure K} {f g : K → α} (hae : f =ᵐ[μ] g) {k : K} (hk : μ {k} ≠ 0) : f k = g k := by
  by_contra hne; exact hk (measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hae))

private lemma lintegral_likelihood_singleton_eq_bind_apply {Θ K : Type*} [MeasurableSpace Θ]
    [MeasurableSpace K] [MeasurableSingletonClass K] (π : Measure Θ) (κ : Kernel Θ K)
    [IsMarkovKernel κ] (k : K) :
    (∫⁻ θ, (((κ θ).real {k}).toNNReal : ℝ≥0∞) ∂π) = (π.bind κ) {k} := by
  simp_rw [show ∀ θ : Θ, (((κ θ).real {k}).toNNReal : ℝ≥0∞) = κ θ {k} from fun _ ↦
    ofReal_measureReal]
  exact (Measure.bind_apply (measurableSet_singleton k) κ.aemeasurable).symm

private lemma compProd_apply_singleton_prod {Θ K : Type*} [MeasurableSpace Θ]
    [MeasurableSpace K] [MeasurableSingletonClass K] {m : Measure K} [SFinite m]
    {κ' : Kernel K Θ} [IsSFiniteKernel κ'] (k : K) {A : Set Θ} (hA : MeasurableSet A) :
    (m ⊗ₘ κ') ({k} ×ˢ A) = m {k} * κ' k A := by
  rw [Measure.compProd_apply_prod (measurableSet_singleton k) hA,
    setLIntegral_congr_fun (measurableSet_singleton k)
      (g := fun _ ↦ κ' k A) (fun j hj ↦ by rw [Set.mem_singleton_iff.mp hj]),
    setLIntegral_const, mul_comm]

private lemma setLIntegral_withDensity_restrict_eq_mul {S A : Set ℝ}
    (hS : MeasurableSet S) (hA : MeasurableSet A)
    {f₁ f₂ g : ℝ → ℝ≥0∞} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hg : Measurable g)
    {c : ℝ≥0∞} (hmul : ∀ x ∈ S, f₁ x * g x = c * f₂ x) :
    (∫⁻ x in A, g x ∂(volume.restrict S).withDensity f₁) =
      c * ((volume.restrict S).withDensity f₂) A := by
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hf₁ hg hA]
  change (∫⁻ x in A, f₁ x * g x ∂volume.restrict S) = _
  rw [Measure.restrict_comm hA, setLIntegral_congr_fun hS hmul, Measure.restrict_comm hS,
    lintegral_const_mul _ hf₂, withDensity_apply _ hA]
/-! ### Countable-observation Bayes posterior kernel -/

section CountableBayesDefs
variable {Θ K : Type*} [MeasurableSpace Θ] [MeasurableSpace K]
  [Countable K] [MeasurableSingletonClass K]

/-- Discrete-observation Bayes posterior kernel $\kappa^\ast_{\pi, \kappa, \pi_0} \colon K \leadsto
\Theta$: returns $\pi_0$ when $(\pi.\mathrm{bind}\,\kappa)(\{k\}) = 0$, and the likelihood-weighted
prior $\pi^{\mathrm{wt}}(\theta \mapsto \kappa_{\mathbb{R}}(\theta, \{k\}))$ otherwise. -/
noncomputable def countableBayesPosteriorKernel (π : Measure Θ) (κ : Kernel Θ K)
    (π₀ : Measure Θ) : Kernel K Θ where
  toFun k := if (π.bind κ) {k} = 0 then π₀ else π.weighted (fun θ ↦ ((κ θ).real {k}).toNNReal)
  measurable' := Measurable.of_discrete

/-- Definitional kernel equality for `ProbabilityTheory.countableBayesPosteriorKernel`. -/
theorem countableBayesPosteriorKernel_def (π : Measure Θ) (κ : Kernel Θ K) (π₀ : Measure Θ) :
    countableBayesPosteriorKernel π κ π₀ =
      ⟨fun k ↦ if (π.bind κ) {k} = 0 then π₀ else π.weighted (fun θ ↦ ((κ θ).real {k}).toNNReal),
        Measurable.of_discrete⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.countableBayesPosteriorKernel` at observation $k$. -/
@[simp, grind =]
theorem countableBayesPosteriorKernel_apply (π : Measure Θ) (κ : Kernel Θ K)
    (π₀ : Measure Θ) (k : K) :
    countableBayesPosteriorKernel π κ π₀ k =
      if (π.bind κ) {k} = 0 then π₀ else π.weighted (fun θ ↦ ((κ θ).real {k}).toNNReal) := rfl

/-- At a zero-probability observation $(\pi.\mathrm{bind}\,\kappa)(\{k\}) = 0$,
`ProbabilityTheory.countableBayesPosteriorKernel` returns the fallback measure $\pi_0$. -/
theorem countableBayesPosteriorKernel_apply_of_eq_zero {π : Measure Θ} {κ : Kernel Θ K}
    (π₀ : Measure Θ) {k : K} (hk : (π.bind κ) {k} = 0) :
    countableBayesPosteriorKernel π κ π₀ k = π₀ := by
  rw [countableBayesPosteriorKernel_apply, ite_eq_left hk]

/-- At a positive-probability observation $(\pi.\mathrm{bind}\,\kappa)(\{k\}) \ne 0$,
`ProbabilityTheory.countableBayesPosteriorKernel` returns the likelihood-weighted prior. -/
theorem countableBayesPosteriorKernel_apply_of_ne_zero {π : Measure Θ} {κ : Kernel Θ K}
    (π₀ : Measure Θ) {k : K} (hk : (π.bind κ) {k} ≠ 0) :
    countableBayesPosteriorKernel π κ π₀ k = π.weighted (fun θ ↦ ((κ θ).real {k}).toNNReal) := by
  rw [countableBayesPosteriorKernel_apply, ite_eq_right hk]

/-- When $\pi$ is finite, $\kappa$ is Markov, and $\pi_0$ is a probability measure,
`countableBayesPosteriorKernel π κ π₀` is a Markov kernel. -/
instance instIsMarkovKernelCountableBayesPosteriorKernel (π : Measure Θ) [IsFiniteMeasure π]
    (κ : Kernel Θ K) [IsMarkovKernel κ] (π₀ : Measure Θ) [IsProbabilityMeasure π₀] :
    IsMarkovKernel (countableBayesPosteriorKernel π κ π₀) where
  isProbabilityMeasure k := by
    by_cases hk : (π.bind κ) {k} = 0
    · rw [countableBayesPosteriorKernel_apply_of_eq_zero π₀ hk]; infer_instance
    · rw [countableBayesPosteriorKernel_apply_of_ne_zero π₀ hk]
      have htot := lintegral_likelihood_singleton_eq_bind_apply π κ k
      exact Measure.isProbabilityMeasure_weighted_iff.mpr
        ⟨htot ▸ pos_iff_ne_zero.mpr hk, htot ▸ measure_ne_top (π.bind κ) {k}⟩
end CountableBayesDefs
/-! ### Canonical conjugate likelihood and posterior kernels -/

section ConjugateKernelDefs

/-- Clamped binomial likelihood kernel $\kappa_{\mathrm{Bin}, n} \colon \mathbb{R} \leadsto
\mathbb{N}$ mapping $p \in \mathbb{R}$ to $\mathrm{Bin}(n, \mathrm{proj}_{[0, 1]}(p))$. -/
noncomputable def clampedBinomialKernel (n : ℕ) : Kernel ℝ ℕ where
  toFun p := binomial n (Set.projIcc 0 1 zero_le_one p)
  measurable' := by fun_prop

/-- Definitional kernel equality for `ProbabilityTheory.clampedBinomialKernel`. -/
theorem clampedBinomialKernel_def (n : ℕ) :
    clampedBinomialKernel n =
      ⟨fun p ↦ binomial n (Set.projIcc 0 1 zero_le_one p), by fun_prop⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.clampedBinomialKernel` at parameter $p$. -/
@[simp, grind =]
theorem clampedBinomialKernel_apply (n : ℕ) (p : ℝ) :
    clampedBinomialKernel n p = binomial n (Set.projIcc 0 1 zero_le_one p) := rfl

/-- `clampedBinomialKernel n` is a Markov kernel for every $n \in \mathbb{N}$. -/
instance instIsMarkovKernelClampedBinomialKernel (n : ℕ) :
    IsMarkovKernel (clampedBinomialKernel n) where
  isProbabilityMeasure p := by rw [clampedBinomialKernel_apply]; infer_instance

/-- Beta--binomial conjugate posterior kernel $\kappa^\ast_{\mathrm{BB}, n, a, b} \colon
\mathbb{N} \leadsto \mathbb{R}$ mapping $k \le n$ to $\mathrm{Beta}(a + k, b + (n - k))$ and
$k > n$ to $\mathrm{Beta}(a, b)$. -/
noncomputable def betaBinomialPosteriorKernel (n : ℕ) (a b : ℝ) : Kernel ℕ ℝ where
  toFun k := if k ≤ n then betaMeasure (a + k) (b + ((n - k : ℕ) : ℝ)) else betaMeasure a b
  measurable' := Measurable.of_discrete

/-- Definitional kernel equality for `ProbabilityTheory.betaBinomialPosteriorKernel`. -/
theorem betaBinomialPosteriorKernel_def (n : ℕ) (a b : ℝ) :
    betaBinomialPosteriorKernel n a b =
      ⟨fun k ↦ if k ≤ n then betaMeasure (a + k) (b + ((n - k : ℕ) : ℝ)) else betaMeasure a b,
        Measurable.of_discrete⟩ := rfl

/-- Evaluation of `ProbabilityTheory.betaBinomialPosteriorKernel` at $k \le n$ as
$\mathrm{Beta}(a + k, b + (n - k))$. -/
@[simp high]
theorem betaBinomialPosteriorKernel_apply_of_le {n k : ℕ} (a b : ℝ) (hk : k ≤ n) :
    betaBinomialPosteriorKernel n a b k = betaMeasure (a + k) (b + ((n - k : ℕ) : ℝ)) := by
  change (if k ≤ n then _ else _) = _; exact ite_eq_left hk

/-- Evaluation of `ProbabilityTheory.betaBinomialPosteriorKernel` at $k > n$ as the fallback
measure $\mathrm{Beta}(a, b)$. -/
@[simp high]
theorem betaBinomialPosteriorKernel_apply_of_lt {n k : ℕ} (a b : ℝ) (hk : n < k) :
    betaBinomialPosteriorKernel n a b k = betaMeasure a b := by
  change (if k ≤ n then _ else _) = _; exact ite_eq_right (not_le.mpr hk)

/-- Pointwise evaluation of `ProbabilityTheory.betaBinomialPosteriorKernel` at observation $k$. -/
@[simp, grind =]
theorem betaBinomialPosteriorKernel_apply (n : ℕ) (a b : ℝ) (k : ℕ) :
    betaBinomialPosteriorKernel n a b k =
      if k ≤ n then betaMeasure (a + k) (b + ((n - k : ℕ) : ℝ)) else betaMeasure a b := rfl

/-- For strictly positive shapes $a, b > 0$, `betaBinomialPosteriorKernel n a b` is Markov. -/
theorem isMarkovKernel_betaBinomialPosteriorKernel (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsMarkovKernel (betaBinomialPosteriorKernel n a b) where
  isProbabilityMeasure k := by
    rw [betaBinomialPosteriorKernel_apply]; split_ifs
    · exact isProbabilityMeasureBeta (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k))
        (add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg (n - k)))
    · exact isProbabilityMeasureBeta ha hb

/-- Clamped Poisson likelihood kernel $\kappa_{\mathrm{Pois}} \colon \mathbb{R} \leadsto
\mathbb{N}$ mapping $\lambda \in \mathbb{R}$ to $\mathrm{Pois}(\max(\lambda, 0))$. -/
noncomputable def clampedPoissonKernel : Kernel ℝ ℕ where
  toFun lam := poissonMeasure lam.toNNReal
  measurable' := by fun_prop

/-- Definitional kernel equality for `ProbabilityTheory.clampedPoissonKernel`. -/
theorem clampedPoissonKernel_def :
    clampedPoissonKernel = ⟨fun lam ↦ poissonMeasure lam.toNNReal, by fun_prop⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.clampedPoissonKernel` at rate $\lambda$. -/
@[simp, grind =]
theorem clampedPoissonKernel_apply (lam : ℝ) :
    clampedPoissonKernel lam = poissonMeasure lam.toNNReal := rfl

/-- `clampedPoissonKernel` is a Markov kernel. -/
instance instIsMarkovKernelClampedPoissonKernel : IsMarkovKernel clampedPoissonKernel where
  isProbabilityMeasure lam := by rw [clampedPoissonKernel_apply]; infer_instance

/-- Gamma--Poisson conjugate posterior kernel $\kappa^\ast_{\mathrm{GP}, a, r} \colon \mathbb{N}
\leadsto \mathbb{R}$ mapping $k \in \mathbb{N}$ to $\mathrm{Gamma}(a + k, r + 1)$. -/
noncomputable def gammaPoissonPosteriorKernel (a r : ℝ) : Kernel ℕ ℝ where
  toFun k := gammaMeasure (a + k) (r + 1)
  measurable' := Measurable.of_discrete

/-- Definitional kernel equality for `ProbabilityTheory.gammaPoissonPosteriorKernel`. -/
theorem gammaPoissonPosteriorKernel_def (a r : ℝ) :
    gammaPoissonPosteriorKernel a r =
      ⟨fun k ↦ gammaMeasure (a + k) (r + 1), Measurable.of_discrete⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gammaPoissonPosteriorKernel` at count $k$. -/
@[simp, grind =]
theorem gammaPoissonPosteriorKernel_apply (a r : ℝ) (k : ℕ) :
    gammaPoissonPosteriorKernel a r k = gammaMeasure (a + k) (r + 1) := rfl

/-- For shape $a > 0$ and rate $r > 0$, `gammaPoissonPosteriorKernel a r` is a Markov kernel. -/
theorem isMarkovKernel_gammaPoissonPosteriorKernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IsMarkovKernel (gammaPoissonPosteriorKernel a r) where
  isProbabilityMeasure k := by
    rw [gammaPoissonPosteriorKernel_apply]
    exact isProbabilityMeasure_gammaMeasure
      (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)) (by linarith)

/-- Single-observation gamma--Poisson parameter update $(a, r), k \mapsto (a + k, r + 1)$. -/
def gammaPoissonUpdate (p : ℝ × ℝ) (k : ℕ) : ℝ × ℝ := (p.1 + k, p.2 + 1)

/-- Definitional equality for `ProbabilityTheory.gammaPoissonUpdate`. -/
theorem gammaPoissonUpdate_def (p : ℝ × ℝ) (k : ℕ) : gammaPoissonUpdate p k = (p.1 + k, p.2 + 1) :=
  rfl

/-- First coordinate (updated shape $a + k$) of `ProbabilityTheory.gammaPoissonUpdate`. -/
@[simp, grind =]
theorem gammaPoissonUpdate_fst (p : ℝ × ℝ) (k : ℕ) : (gammaPoissonUpdate p k).1 = p.1 + k := rfl

/-- Second coordinate (updated rate $r + 1$) of `ProbabilityTheory.gammaPoissonUpdate`. -/
@[simp, grind =]
theorem gammaPoissonUpdate_snd (p : ℝ × ℝ) (k : ℕ) : (gammaPoissonUpdate p k).2 = p.2 + 1 := rfl

/-- Evaluation of `ProbabilityTheory.gammaPoissonUpdate` on an explicit pair $(a, r)$. -/
theorem gammaPoissonUpdate_mk (a r : ℝ) (k : ℕ) : gammaPoissonUpdate (a, r) k = (a + k, r + 1) :=
  rfl

/-- Sequential gamma--Poisson parameter update folding `gammaPoissonUpdate` along $L$. -/
def gammaPoissonSeqUpdate (p : ℝ × ℝ) (L : List ℕ) : ℝ × ℝ := L.foldl gammaPoissonUpdate p

/-- Definitional equality for `ProbabilityTheory.gammaPoissonSeqUpdate`. -/
theorem gammaPoissonSeqUpdate_def (p : ℝ × ℝ) (L : List ℕ) :
    gammaPoissonSeqUpdate p L = L.foldl gammaPoissonUpdate p := rfl

/-- Folding `ProbabilityTheory.gammaPoissonSeqUpdate` over an empty observation list leaves the
parameters unchanged. -/
@[simp, grind =]
theorem gammaPoissonSeqUpdate_nil (p : ℝ × ℝ) : gammaPoissonSeqUpdate p [] = p := rfl

/-- Cons step for `ProbabilityTheory.gammaPoissonSeqUpdate`. -/
@[simp, grind =]
theorem gammaPoissonSeqUpdate_cons (p : ℝ × ℝ) (k : ℕ) (L : List ℕ) :
    gammaPoissonSeqUpdate p (k :: L) = gammaPoissonSeqUpdate (gammaPoissonUpdate p k) L := rfl

/-- Batch composition law for `ProbabilityTheory.gammaPoissonSeqUpdate` over concatenated
observation lists. -/
@[simp]
theorem gammaPoissonSeqUpdate_append (p : ℝ × ℝ) (L₁ L₂ : List ℕ) :
    gammaPoissonSeqUpdate p (L₁ ++ L₂) =
      gammaPoissonSeqUpdate (gammaPoissonSeqUpdate p L₁) L₂ := by
  simp only [gammaPoissonSeqUpdate_def, List.foldl_append]
end ConjugateKernelDefs
/-! ### Fiberwise singleton-rectangle criterion and countable-observation Bayes reversal -/

section CountableBayesReversal
variable {Θ K : Type*} [MeasurableSpace Θ] [MeasurableSpace K]
  [Countable K] [MeasurableSingletonClass K]

/-- On $K \times \Theta$ with $K$ countable and measurable singletons, two measures coincide iff
they agree on all singleton rectangles $\{k\} \times A$ ($k \in K$, measurable $A$). -/
theorem measure_eq_iff_singleton_prod_eq (M₁ M₂ : Measure (K × Θ)) :
    M₁ = M₂ ↔ ∀ (k : K) {A : Set Θ}, MeasurableSet A → M₁ ({k} ×ˢ A) = M₂ ({k} ×ˢ A) := by
  refine ⟨fun h _ _ _ ↦ by rw [h], fun h ↦ ?_⟩
  ext S hS
  let F : K → Set (K × Θ) := fun k ↦ ({k} : Set K) ×ˢ (Prod.mk k ⁻¹' S)
  have hmeas : ∀ k, MeasurableSet (F k) := fun k ↦
    (measurableSet_singleton k).prod (measurable_prodMk_left hS)
  have hdisj : Pairwise (fun k₁ k₂ ↦ Disjoint (F k₁) (F k₂)) := by
    intro k₁ k₂ hne; rw [Set.disjoint_left]
    rintro ⟨x, θ⟩ ⟨hx₁, _⟩ ⟨hx₂, _⟩; exact hne (hx₁.symm.trans hx₂)
  have hunion : (⋃ k, F k) = S := by ext ⟨k, θ⟩; simp [F]
  rw [← hunion, measure_iUnion hdisj hmeas, measure_iUnion hdisj hmeas]
  exact tsum_congr fun k ↦ h k (measurable_prodMk_left hS)

/-- For $\sigma$-finite $\pi, m$ and $\sigma$-finite kernels $\kappa, \kappa'$ with $K$ countable
and measurable singletons, $(\pi \otimes \kappa).\mathrm{map}\,\mathrm{Prod.swap} = m \otimes
\kappa'$ iff $\int_A \kappa(\theta, \{k\})\,d\pi(\theta) = m(\{k\})\,\kappa'(k, A)$ for all $k$ and
measurable $A$. -/
theorem map_swap_compProd_eq_compProd_iff {π : Measure Θ} [SFinite π]
    {κ : Kernel Θ K} [IsSFiniteKernel κ] {m : Measure K} [SFinite m]
    {κ' : Kernel K Θ} [IsSFiniteKernel κ'] :
    (π ⊗ₘ κ).map Prod.swap = m ⊗ₘ κ' ↔
      ∀ (k : K) {A : Set Θ}, MeasurableSet A → (∫⁻ θ in A, κ θ {k} ∂π) = m {k} * κ' k A := by
  rw [measure_eq_iff_singleton_prod_eq]
  refine forall_congr' fun k ↦ ⟨fun h A hA ↦ ?_, fun h A hA ↦ ?_⟩
  · have hEq := h hA
    rwa [Measure.map_apply measurable_swap ((measurableSet_singleton k).prod hA),
      Set.preimage_swap_prod, Measure.compProd_apply_prod hA (measurableSet_singleton k),
      compProd_apply_singleton_prod k hA] at hEq
  · rw [Measure.map_apply measurable_swap ((measurableSet_singleton k).prod hA),
      Set.preimage_swap_prod, Measure.compProd_apply_prod hA (measurableSet_singleton k),
      compProd_apply_singleton_prod k hA]
    exact h hA

/-- Exact discrete-observation Bayes joint reversal: for finite prior $\pi$, Markov kernel $\kappa$,
and fallback probability measure $\pi_0$, $(\pi \otimes \kappa).\mathrm{map}\,\mathrm{Prod.swap} =
(\pi.\mathrm{bind}\,\kappa) \otimes \kappa^\ast_{\pi, \kappa, \pi_0}$. -/
theorem map_swap_compProd_countableBayesPosteriorKernel {π : Measure Θ} [IsFiniteMeasure π]
    {κ : Kernel Θ K} [IsMarkovKernel κ] (π₀ : Measure Θ) [IsProbabilityMeasure π₀] :
    (π ⊗ₘ κ).map Prod.swap = (π.bind κ) ⊗ₘ countableBayesPosteriorKernel π κ π₀ := by
  rw [map_swap_compProd_eq_compProd_iff]
  intro k A hA
  by_cases hk : (π.bind κ) {k} = 0
  · rw [countableBayesPosteriorKernel_apply_of_eq_zero π₀ hk, hk, zero_mul]
    refine nonpos_iff_eq_zero.mp ((setLIntegral_le_lintegral A _).trans_eq ?_)
    rw [← Measure.bind_apply (measurableSet_singleton k) κ.aemeasurable, hk]
  · rw [countableBayesPosteriorKernel_apply_of_ne_zero π₀ hk, Measure.weighted_apply _ _ hA,
      lintegral_likelihood_singleton_eq_bind_apply π κ k]
    simp_rw [show ∀ θ, (((κ θ).real {k}).toNNReal : ℝ≥0∞) = κ θ {k} from fun _ ↦
      ofReal_measureReal]
    rw [← mul_assoc, ENNReal.mul_inv_cancel hk (measure_ne_top (π.bind κ) {k}), one_mul]

/-- Second-marginal form of `map_swap_compProd_countableBayesPosteriorKernel`. -/
theorem map_swap_compProd_eq_snd_compProd_countableBayesPosteriorKernel
    {π : Measure Θ} [IsFiniteMeasure π] {κ : Kernel Θ K} [IsMarkovKernel κ]
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] :
    (π ⊗ₘ κ).map Prod.swap = (π ⊗ₘ κ).snd ⊗ₘ countableBayesPosteriorKernel π κ π₀ := by
  rw [Measure.snd_compProd]; exact map_swap_compProd_countableBayesPosteriorKernel π₀

/-- Fiberwise uniqueness of the posterior law at feasible observations: if
$(\pi \otimes \kappa).\mathrm{map}\,\mathrm{Prod.swap} = m \otimes \kappa'$ with $m =
\pi.\mathrm{bind}\,\kappa$, then at every $k \in K$ with $m(\{k\}) \ne 0$, the likelihood-weighted
prior equals $\kappa'(k)$. -/
theorem weighted_eq_of_map_swap_compProd_eq {π : Measure Θ} [IsFiniteMeasure π]
    {κ : Kernel Θ K} [IsMarkovKernel κ] {m : Measure K} [IsFiniteMeasure m]
    {κ' : Kernel K Θ} [IsSFiniteKernel κ']
    (hrev : (π ⊗ₘ κ).map Prod.swap = m ⊗ₘ κ') (hm : π.bind κ = m) {k : K} (hk : m {k} ≠ 0) :
    π.weighted (fun θ ↦ ((κ θ).real {k}).toNNReal) = κ' k := by
  ext A hA
  have hrect := (map_swap_compProd_eq_compProd_iff.mp hrev) k hA
  rw [Measure.weighted_apply _ _ hA, lintegral_likelihood_singleton_eq_bind_apply π κ k, hm]
  simp_rw [show ∀ θ, (((κ θ).real {k}).toNNReal : ℝ≥0∞) = κ θ {k} from fun _ ↦
    ofReal_measureReal]
  rw [hrect, ← mul_assoc, ENNReal.inv_mul_cancel hk (measure_ne_top m {k}), one_mul]
end CountableBayesReversal

section GeneralTowerAndCondDistrib

/-- Law of total expectation across a reversed composition product: whenever
$(\pi \otimes \kappa).\mathrm{map}\,\mathrm{Prod.swap} = m \otimes \kappa'$, integrating
$\int_\Theta f(\theta)\,d\kappa'(k)(\theta)$ against $m$ recovers $\int_\Theta f(\theta)\,d\pi$ for
every $\pi$-integrable observable $f$. -/
theorem integral_integral_of_map_swap_compProd_eq
    {Θ K E : Type*} [MeasurableSpace Θ] [MeasurableSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {π : Measure Θ} [SFinite π] {κ : Kernel Θ K} [IsMarkovKernel κ]
    {m : Measure K} [SFinite m] {κ' : Kernel K Θ} [IsSFiniteKernel κ']
    (hrev : (π ⊗ₘ κ).map Prod.swap = m ⊗ₘ κ') {f : Θ → E} (hf : Integrable f π) :
    ∫ k, (∫ θ, f θ ∂κ' k) ∂m = ∫ θ, f θ ∂π := by
  have hfst : (π ⊗ₘ κ).fst = π := Measure.fst_compProd π κ
  have hf_fst_meas : Integrable f (π ⊗ₘ κ).fst := hfst.symm ▸ hf
  have hf_fst : Integrable (fun z : Θ × K ↦ f z.1) (π ⊗ₘ κ) :=
    (integrable_map_measure hf_fst_meas.aestronglyMeasurable measurable_fst.aemeasurable).mp
      hf_fst_meas
  have hf_swap : Integrable (fun w : K × Θ ↦ f w.2) ((π ⊗ₘ κ).map Prod.swap) := by
    change Integrable (fun w : K × Θ ↦ f w.2) ((π ⊗ₘ κ).map MeasurableEquiv.prodComm)
    rwa [MeasurableEquiv.prodComm.measurableEmbedding.integrable_map_iff]
  have hf_rev : Integrable (fun w : K × Θ ↦ f w.2) (m ⊗ₘ κ') := hrev ▸ hf_swap
  rw [← Measure.integral_compProd hf_rev, ← hrev]
  change ∫ w, f w.2 ∂((π ⊗ₘ κ).map MeasurableEquiv.prodComm) = _
  rw [MeasurableEquiv.prodComm.measurableEmbedding.integral_map]
  exact (integral_map measurable_fst.aemeasurable hf_fst_meas.aestronglyMeasurable).symm.trans
    (congrArg (fun μ ↦ ∫ θ, f θ ∂μ) hfst)

/-- Law of total expectation for `countableBayesPosteriorKernel`. -/
theorem integral_bind_integral_countableBayesPosteriorKernel
    {Θ K E : Type*} [MeasurableSpace Θ] [MeasurableSpace K]
    [Countable K] [MeasurableSingletonClass K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {π : Measure Θ} [IsFiniteMeasure π] {κ : Kernel Θ K} [IsMarkovKernel κ]
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] {f : Θ → E} (hf : Integrable f π) :
    ∫ k, (∫ θ, f θ ∂countableBayesPosteriorKernel π κ π₀ k) ∂(π.bind κ) = ∫ θ, f θ ∂π :=
  integral_integral_of_map_swap_compProd_eq
    (map_swap_compProd_countableBayesPosteriorKernel π₀) hf

/-- Marginal law of $Y$ under joint law $\pi \otimes \kappa$. -/
theorem map_snd_eq_bind_of_map_prod_eq_compProd
    {Ω Θ K : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSpace K]
    {P : Measure Ω} {π : Measure Θ} [SFinite π] {κ : Kernel Θ K} [IsSFiniteKernel κ]
    {ϑ : Ω → Θ} {Y : Ω → K} (hϑ : AEMeasurable ϑ P) (hY : AEMeasurable Y P)
    (hjoint : P.map (fun ω ↦ (ϑ ω, Y ω)) = π ⊗ₘ κ) : P.map Y = π.bind κ := by
  rw [← Measure.snd_map_prodMk₀ hϑ hY, hjoint, Measure.snd_compProd]

section StandardBorelCondDistrib
variable {Ω Θ K : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ] [StandardBorelSpace Θ]
  [Nonempty Θ] [MeasurableSpace K] [Countable K] [MeasurableSingletonClass K]
  {P : Measure Ω} [IsFiniteMeasure P]
  {π : Measure Θ} [IsFiniteMeasure π] {κ : Kernel Θ K} [IsMarkovKernel κ] {ϑ : Ω → Θ} {Y : Ω → K}

/-- Regular conditional posterior disintegration on a nonempty standard Borel parameter space
$\Theta$: if $(\vartheta, Y)$ has joint law $\pi \otimes \kappa$, then `condDistrib ϑ Y P` agrees
$(\pi.\mathrm{bind}\,\kappa)$-almost everywhere with `countableBayesPosteriorKernel π κ π₀`. -/
theorem condDistrib_ae_eq_countableBayesPosteriorKernel (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (hϑ : AEMeasurable ϑ P) (hY : AEMeasurable Y P)
    (hjoint : P.map (fun ω ↦ (ϑ ω, Y ω)) = π ⊗ₘ κ) :
    condDistrib ϑ Y P =ᵐ[π.bind κ] countableBayesPosteriorKernel π κ π₀ := by
  have hPY : P.map Y = π.bind κ := map_snd_eq_bind_of_map_prod_eq_compProd hϑ hY hjoint
  have hswap : P.map (fun ω ↦ (Y ω, ϑ ω)) =
      P.map Y ⊗ₘ countableBayesPosteriorKernel π κ π₀ := by
    rw [show P.map (fun ω ↦ (Y ω, ϑ ω)) = (P.map (fun ω ↦ (ϑ ω, Y ω))).map Prod.swap by
        rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable (hϑ.prodMk hY)]; rfl,
      hjoint, map_swap_compProd_countableBayesPosteriorKernel π₀, hPY]
  have hae := condDistrib_ae_eq_of_measure_eq_compProd hY hϑ hswap
  rwa [hPY] at hae

/-- Pointwise regular conditional posterior at feasible discrete observations: whenever
$(\pi.\mathrm{bind}\,\kappa)(\{k\}) \ne 0$, `condDistrib ϑ Y P k` equals
$\pi^{\mathrm{wt}}(\theta \mapsto \kappa_{\mathbb{R}}(\theta, \{k\}))$. -/
theorem condDistrib_apply_eq_weighted_of_ne_zero (hϑ : AEMeasurable ϑ P) (hY : AEMeasurable Y P)
    (hjoint : P.map (fun ω ↦ (ϑ ω, Y ω)) = π ⊗ₘ κ) {k : K} (hk : (π.bind κ) {k} ≠ 0) :
    condDistrib ϑ Y P k = π.weighted (fun θ ↦ ((κ θ).real {k}).toNNReal) := by
  let π₀ : Measure Θ := Measure.dirac (Classical.arbitrary Θ)
  have hae := condDistrib_ae_eq_countableBayesPosteriorKernel π₀ hϑ hY hjoint
  have hpt := eq_of_ae_eq_of_singleton_ne_zero hae hk
  rwa [countableBayesPosteriorKernel_apply_of_ne_zero π₀ hk] at hpt
end StandardBorelCondDistrib
end GeneralTowerAndCondDistrib
/-! ### Non-vacuity witness on a nontrivial binary parameter space -/

section BinaryNonVacuityWitness

/-- Uniform binary prior assigning mass $1 / 2$ to both `false` and `true` on `Bool`. -/
noncomputable def binaryUniformPrior : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

/-- Definitional measure equality for `ProbabilityTheory.binaryUniformPrior`. -/
theorem binaryUniformPrior_def :
    binaryUniformPrior =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true := rfl

/-- Mass assigned to `{true}` by `ProbabilityTheory.binaryUniformPrior` is $1 / 2$. -/
@[simp]
theorem binaryUniformPrior_singleton_true : binaryUniformPrior {true} = (2 : ℝ≥0∞)⁻¹ := by
  simp [binaryUniformPrior_def]

/-- `binaryUniformPrior` is a probability measure on `Bool`. -/
scoped instance instIsProbabilityMeasureBinaryUniformPrior :
    IsProbabilityMeasure binaryUniformPrior where
  measure_univ := by
    rw [binaryUniformPrior_def]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two

/-- Asymmetric binary channel kernel `Bool → Bool` that flips a fair coin at `false` and
deterministically emits `true` at `true`. -/
noncomputable def binaryAsymmetricLikelihood : Kernel Bool Bool where
  toFun b := if b then Measure.dirac true else binaryUniformPrior
  measurable' := Measurable.of_discrete

/-- Definitional kernel equality for `ProbabilityTheory.binaryAsymmetricLikelihood`. -/
theorem binaryAsymmetricLikelihood_def :
    binaryAsymmetricLikelihood =
      ⟨fun b ↦ if b then Measure.dirac true else binaryUniformPrior, Measurable.of_discrete⟩ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.binaryAsymmetricLikelihood`. -/
@[simp, grind =]
theorem binaryAsymmetricLikelihood_apply (b : Bool) :
    binaryAsymmetricLikelihood b = if b then Measure.dirac true else binaryUniformPrior := rfl

/-- `binaryAsymmetricLikelihood` is a Markov kernel. -/
scoped instance instIsMarkovKernelBinaryAsymmetricLikelihood :
    IsMarkovKernel binaryAsymmetricLikelihood where
  isProbabilityMeasure b := by
    cases b <;> simp only [binaryAsymmetricLikelihood_apply] <;> infer_instance

/-- Non-vacuity witness on nontrivial `Θ = Bool`: observing `true` has predictive mass $3 / 4$ and
shifts the posterior mass of `true` from $1 / 2$ to $2 / 3$, strictly differing from the prior. -/
theorem countableBayesPosteriorKernel_binary_true_ne_prior :
    (binaryUniformPrior.bind binaryAsymmetricLikelihood) {true} = 3 / 4 ∧
      countableBayesPosteriorKernel binaryUniformPrior binaryAsymmetricLikelihood
          binaryUniformPrior true {true} = 2 / 3 ∧
      countableBayesPosteriorKernel binaryUniformPrior binaryAsymmetricLikelihood
          binaryUniformPrior true ≠ binaryUniformPrior := by
  have hbind : (binaryUniformPrior.bind binaryAsymmetricLikelihood) {true} = 3 / 4 := by
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.div_ne_top (by norm_num) (by norm_num))).mp ?_
    rw [Measure.bind_apply (measurableSet_singleton true)
        binaryAsymmetricLikelihood.aemeasurable,
      binaryUniformPrior_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac]
    simp only [binaryAsymmetricLikelihood_apply, Bool.false_eq_true, ↓reduceIte,
      binaryUniformPrior_singleton_true, Measure.dirac_apply' _ (measurableSet_singleton true),
      Set.indicator_of_mem (Set.mem_singleton true), Pi.one_apply, smul_eq_mul, mul_one]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
        (ENNReal.inv_ne_top.mpr two_ne_zero)) (ENNReal.inv_ne_top.mpr two_ne_zero),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div]; norm_num
  have hpost : countableBayesPosteriorKernel binaryUniformPrior binaryAsymmetricLikelihood
      binaryUniformPrior true {true} = 2 / 3 := by
    have hrect := (map_swap_compProd_eq_compProd_iff.mp
      (map_swap_compProd_countableBayesPosteriorKernel
        (π := binaryUniformPrior) (κ := binaryAsymmetricLikelihood) binaryUniformPrior))
      true (measurableSet_singleton true)
    have hlhs : (∫⁻ θ in ({true} : Set Bool), binaryAsymmetricLikelihood θ {true}
        ∂binaryUniformPrior) = (2 : ℝ≥0∞)⁻¹ := by
      rw [setLIntegral_congr_fun (measurableSet_singleton true)
          (g := fun _ ↦ (1 : ℝ≥0∞)) (fun b hb ↦ by rw [Set.mem_singleton_iff.mp hb]; simp),
        setLIntegral_const, one_mul, binaryUniformPrior_singleton_true]
    rw [hlhs, hbind, mul_comm] at hrect
    have h34_top : (3 / 4 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by norm_num) (by norm_num)
    refine (ENNReal.mul_left_inj (ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩)
      h34_top).mp (hrect.symm.trans ?_)
    refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.inv_ne_top.mpr two_ne_zero)
      (ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) h34_top)).mp ?_
    rw [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_div]; norm_num
  refine ⟨hbind, hpost, fun hEq ↦ ?_⟩
  have hval := congrArg (fun μ : Measure Bool ↦ (μ {true}).toReal) hEq
  simp only [hpost, binaryUniformPrior_singleton_true, ENNReal.toReal_div, ENNReal.toReal_inv]
    at hval
  norm_num at hval
end BinaryNonVacuityWitness
/-! ### Beta--binomial Bayes disintegration and Diaconis--Ylvisaker moments -/

section BetaBinomialBayes

/-- Mixing `clampedBinomialKernel n` against `betaMeasure a b` ($a, b > 0$). -/
theorem bind_betaMeasure_clampedBinomialKernel (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (betaMeasure a b).bind (clampedBinomialKernel n) =
      TauCeti.Probability.betaBinomialMeasure n a b := by
  rw [TauCeti.Probability.betaBinomialMeasure_eq_bind ha hb n]; rfl

/-- Second marginal of $\mathrm{Beta}(a, b) \otimes \kappa_{\mathrm{Bin}, n}$ ($a, b > 0$). -/
theorem snd_compProd_betaMeasure_clampedBinomialKernel (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (betaMeasure a b ⊗ₘ clampedBinomialKernel n).snd =
      TauCeti.Probability.betaBinomialMeasure n a b := by
  let _ := isProbabilityMeasureBeta ha hb
  rw [Measure.snd_compProd, bind_betaMeasure_clampedBinomialKernel n ha hb]

private lemma beta_binomial_density_mul_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {n k : ℕ} (hk : k ≤ n) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    betaPDF a b p * clampedBinomialKernel n p {k} =
      TauCeti.Probability.betaBinomialMeasure n a b {k} *
        betaPDF (a + k) (b + ((n - k : ℕ) : ℝ)) p := by
  have hak : 0 < a + (k : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)
  have hbnk : 0 < b + ((n - k : ℕ) : ℝ) := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg (n - k))
  have hbin : clampedBinomialKernel n p {k} =
      ENNReal.ofReal ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
    rw [clampedBinomialKernel_apply, ← ofReal_measureReal, binomial_real_singleton,
      Set.projIcc_of_mem zero_le_one ⟨hp.1.le, hp.2.le⟩]
  have hbb : TauCeti.Probability.betaBinomialMeasure n a b {k} =
      ENNReal.ofReal ((n.choose k : ℝ) * beta (a + k) (b + ((n - k : ℕ) : ℝ)) / beta a b) := by
    rw [TauCeti.Probability.betaBinomialMeasure_singleton ha hb n k, Nat.cast_sub hk]
  change ENNReal.ofReal (betaPDFReal a b p) * _ =
    _ * ENNReal.ofReal (betaPDFReal (a + k) (b + ((n - k : ℕ) : ℝ)) p)
  rw [hbin, hbb, ← ENNReal.ofReal_mul (TauCeti.Probability.betaPDFReal_nonneg ha hb p),
    ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (beta_pos hak hbnk).le)
      (beta_pos ha hb).le)]
  congr 1
  rw [betaPDFReal, ite_eq_left ⟨hp.1, hp.2⟩, betaPDFReal, ite_eq_left ⟨hp.1, hp.2⟩]
  have hpow1 : p ^ (a - 1) * p ^ k = p ^ (a + (k : ℝ) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hp.1]; congr 1; ring
  have hpow2 : (1 - p) ^ (b - 1) * (1 - p) ^ (n - k) =
      (1 - p) ^ (b + ((n - k : ℕ) : ℝ) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (sub_pos.mpr hp.2)]; congr 1; ring
  have hbetapos : beta (a + (k : ℝ)) (b + ((n - k : ℕ) : ℝ)) ≠ 0 := (beta_pos hak hbnk).ne'
  calc
    1 / beta a b * p ^ (a - 1) * (1 - p) ^ (b - 1) *
        ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) =
      (n.choose k : ℝ) / beta a b *
        ((p ^ (a - 1) * p ^ k) * ((1 - p) ^ (b - 1) * (1 - p) ^ (n - k))) := by ring
    _ = (n.choose k : ℝ) * beta (a + k) (b + ((n - k : ℕ) : ℝ)) / beta a b *
        (1 / beta (a + k) (b + ((n - k : ℕ) : ℝ)) *
          p ^ (a + (k : ℝ) - 1) * (1 - p) ^ (b + ((n - k : ℕ) : ℝ) - 1)) := by
      rw [hpow1, hpow2]; field_simp [hbetapos, (beta_pos ha hb).ne']

/-- Beta--binomial joint Bayes reversal: for $a, b > 0$ and $n \in \mathbb{N}$,
$(\mathrm{Beta}(a, b) \otimes \kappa_{\mathrm{Bin}, n}).\mathrm{map}\,\mathrm{Prod.swap} =
\mathrm{BB}(n, a, b) \otimes \kappa^\ast_{\mathrm{BB}, n, a, b}$. -/
theorem map_swap_compProd_betaMeasure_clampedBinomialKernel (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    (betaMeasure a b ⊗ₘ clampedBinomialKernel n).map Prod.swap =
      TauCeti.Probability.betaBinomialMeasure n a b ⊗ₘ betaBinomialPosteriorKernel n a b := by
  let _ := isProbabilityMeasureBeta ha hb
  let _ := TauCeti.Probability.isProbabilityMeasure_betaBinomialMeasure ha hb n
  let _ := isMarkovKernel_betaBinomialPosteriorKernel n ha hb
  rw [map_swap_compProd_eq_compProd_iff]
  intro k A hA
  by_cases hk : k ≤ n
  · rw [betaBinomialPosteriorKernel_apply_of_le a b hk,
      TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo a b,
      TauCeti.Probability.betaMeasure_eq_withDensity_restrict_Ioo
        (a + k) (b + ((n - k : ℕ) : ℝ))]
    exact setLIntegral_withDensity_restrict_eq_mul measurableSet_Ioo hA
      (measurable_betaPDFReal a b).ennreal_ofReal
      (measurable_betaPDFReal (a + k) (b + ((n - k : ℕ) : ℝ))).ennreal_ofReal
      ((clampedBinomialKernel n).measurable_coe (measurableSet_singleton k))
      fun p hp ↦ beta_binomial_density_mul_eq ha hb hk hp
  · have hzero : TauCeti.Probability.betaBinomialMeasure n a b {k} = 0 := by
      by_contra hne
      exact hk ((TauCeti.Probability.betaBinomialMeasure_singleton_ne_zero_iff ha hb n k).mp hne)
    rw [hzero, zero_mul]
    refine nonpos_iff_eq_zero.mp ((setLIntegral_le_lintegral A _).trans_eq ?_)
    rw [← Measure.bind_apply (measurableSet_singleton k) (clampedBinomialKernel n).aemeasurable,
      bind_betaMeasure_clampedBinomialKernel n ha hb, hzero]

/-- Likelihood weighting of $\mathrm{Beta}(a, b)$ by the binomial singleton mass at $k \le n$
yields $\mathrm{Beta}(a + k, b + (n - k))$. -/
theorem weighted_betaMeasure_clampedBinomialKernel_of_le {n k : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hk : k ≤ n) :
    (betaMeasure a b).weighted (fun p ↦ ((clampedBinomialKernel n p).real {k}).toNNReal) =
      betaMeasure (a + k) (b + ((n - k : ℕ) : ℝ)) := by
  let _ := isProbabilityMeasureBeta ha hb
  let _ := TauCeti.Probability.isProbabilityMeasure_betaBinomialMeasure ha hb n
  let _ := isMarkovKernel_betaBinomialPosteriorKernel n ha hb
  rw [← betaBinomialPosteriorKernel_apply_of_le a b hk]
  exact weighted_eq_of_map_swap_compProd_eq
    (map_swap_compProd_betaMeasure_clampedBinomialKernel n ha hb)
    (bind_betaMeasure_clampedBinomialKernel n ha hb)
    ((TauCeti.Probability.betaBinomialMeasure_singleton_ne_zero_iff ha hb n k).mpr hk)

/-- With fallback $\mathrm{Beta}(a, b)$, `countableBayesPosteriorKernel` for prior
$\mathrm{Beta}(a, b)$ and `clampedBinomialKernel n` equals `betaBinomialPosteriorKernel n a b`. -/
theorem countableBayesPosteriorKernel_betaMeasure_clampedBinomialKernel
    (n : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    countableBayesPosteriorKernel (betaMeasure a b) (clampedBinomialKernel n) (betaMeasure a b) =
      betaBinomialPosteriorKernel n a b := by
  ext k A
  by_cases hk : k ≤ n
  · have hne : ((betaMeasure a b).bind (clampedBinomialKernel n)) {k} ≠ 0 := by
      rw [bind_betaMeasure_clampedBinomialKernel n ha hb]
      exact (TauCeti.Probability.betaBinomialMeasure_singleton_ne_zero_iff ha hb n k).mpr hk
    rw [countableBayesPosteriorKernel_apply_of_ne_zero (betaMeasure a b) hne,
      weighted_betaMeasure_clampedBinomialKernel_of_le ha hb hk,
      betaBinomialPosteriorKernel_apply_of_le a b hk]
  · have hzero : ((betaMeasure a b).bind (clampedBinomialKernel n)) {k} = 0 := by
      rw [bind_betaMeasure_clampedBinomialKernel n ha hb]; by_contra hne
      exact hk ((TauCeti.Probability.betaBinomialMeasure_singleton_ne_zero_iff ha hb n k).mp hne)
    rw [countableBayesPosteriorKernel_apply_of_eq_zero (betaMeasure a b) hzero,
      betaBinomialPosteriorKernel_apply_of_lt a b (Nat.lt_of_not_ge hk)]

section CondDistrib
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ϑ : Ω → ℝ} {Y : Ω → ℕ}

/-- If $(\vartheta, Y)$ has joint law $\mathrm{Beta}(a, b) \otimes \kappa_{\mathrm{Bin}, n}$
($a, b > 0$), then $Y$ has marginal law $\mathrm{BB}(n, a, b)$. -/
theorem map_eq_betaBinomialMeasure_of_map_prod_eq_compProd (n : ℕ) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hϑ : AEMeasurable ϑ P) (hY : AEMeasurable Y P)
    (hjoint : P.map (fun ω ↦ (ϑ ω, Y ω)) = betaMeasure a b ⊗ₘ clampedBinomialKernel n) :
    P.map Y = TauCeti.Probability.betaBinomialMeasure n a b := by
  let _ := isProbabilityMeasureBeta ha hb
  rw [map_snd_eq_bind_of_map_prod_eq_compProd hϑ hY hjoint,
    bind_betaMeasure_clampedBinomialKernel n ha hb]

/-- Under $(\vartheta, Y) \sim \mathrm{Beta}(a, b) \otimes \kappa_{\mathrm{Bin}, n}$ ($a, b > 0$),
`condDistrib ϑ Y P` agrees $\mathrm{BB}(n, a, b)$-almost everywhere with
`betaBinomialPosteriorKernel n a b`. -/
theorem condDistrib_ae_eq_betaBinomialPosteriorKernel [IsFiniteMeasure P] (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hϑ : AEMeasurable ϑ P) (hY : AEMeasurable Y P)
    (hjoint : P.map (fun ω ↦ (ϑ ω, Y ω)) = betaMeasure a b ⊗ₘ clampedBinomialKernel n) :
    condDistrib ϑ Y P =ᵐ[TauCeti.Probability.betaBinomialMeasure n a b]
      betaBinomialPosteriorKernel n a b := by
  let _ := isProbabilityMeasureBeta ha hb
  have hae := condDistrib_ae_eq_countableBayesPosteriorKernel (betaMeasure a b) hϑ hY hjoint
  rwa [bind_betaMeasure_clampedBinomialKernel n ha hb,
    countableBayesPosteriorKernel_betaMeasure_clampedBinomialKernel n ha hb] at hae

/-- Pointwise beta--binomial conditional posterior: under $(\vartheta, Y) \sim
\mathrm{Beta}(a, b) \otimes \kappa_{\mathrm{Bin}, n}$ ($a, b > 0$), for $k \le n$ one has
`condDistrib ϑ Y P k = betaMeasure (a + k) (b + (n - k))`. -/
theorem condDistrib_apply_eq_betaMeasure_of_le [IsFiniteMeasure P] {n k : ℕ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hϑ : AEMeasurable ϑ P) (hY : AEMeasurable Y P)
    (hjoint : P.map (fun ω ↦ (ϑ ω, Y ω)) = betaMeasure a b ⊗ₘ clampedBinomialKernel n)
    (hk : k ≤ n) :
    condDistrib ϑ Y P k = betaMeasure (a + k) (b + ((n - k : ℕ) : ℝ)) := by
  have hae := condDistrib_ae_eq_betaBinomialPosteriorKernel n ha hb hϑ hY hjoint
  have hpt := eq_of_ae_eq_of_singleton_ne_zero hae
    ((TauCeti.Probability.betaBinomialMeasure_singleton_ne_zero_iff ha hb n k).mpr hk)
  rwa [betaBinomialPosteriorKernel_apply_of_le a b hk] at hpt
end CondDistrib

/-- Posterior mean under `betaBinomialPosteriorKernel n a b k` for $a, b > 0$ and $k \le n$. -/
theorem integral_id_betaBinomialPosteriorKernel_of_le {n k : ℕ} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hk : k ≤ n) :
    ∫ θ, θ ∂betaBinomialPosteriorKernel n a b k = (a + k) / (a + b + n) := by
  have hak : 0 < a + (k : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)
  have hbnk : 0 < b + ((n - k : ℕ) : ℝ) := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg (n - k))
  rw [betaBinomialPosteriorKernel_apply_of_le a b hk,
    TauCeti.Probability.integral_id_betaMeasure hak hbnk, Nat.cast_sub hk]
  congr 1; ring

/-- Diaconis--Ylvisaker affine convex-combination formula for the beta--binomial posterior mean. -/
theorem integral_id_betaBinomialPosteriorKernel_eq_affine_of_le {n k : ℕ} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hk : k ≤ n) :
    ∫ θ, θ ∂betaBinomialPosteriorKernel n a b k =
      ((a + b) / (a + b + n)) * (a / (a + b)) + (1 / (a + b + n)) * k := by
  have hab : (a + b : ℝ) ≠ 0 := (add_pos ha hb).ne'
  have habn : (a + b + n : ℝ) ≠ 0 :=
    (add_pos_of_pos_of_nonneg (add_pos ha hb) (Nat.cast_nonneg n)).ne'
  rw [integral_id_betaBinomialPosteriorKernel_of_le ha hb hk]; field_simp [hab, habn]

/-- Posterior variance under `betaBinomialPosteriorKernel n a b k` for $a, b > 0$ and $k \le n$. -/
theorem variance_id_betaBinomialPosteriorKernel_of_le {n k : ℕ} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hk : k ≤ n) :
    variance id (betaBinomialPosteriorKernel n a b k) =
      (a + k) * (b + ((n - k : ℕ) : ℝ)) / ((a + b + n) ^ 2 * (a + b + n + 1)) := by
  have hak : 0 < a + (k : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)
  have hbnk : 0 < b + ((n - k : ℕ) : ℝ) := add_pos_of_pos_of_nonneg hb (Nat.cast_nonneg (n - k))
  rw [betaBinomialPosteriorKernel_apply_of_le a b hk,
    TauCeti.Probability.variance_id_betaMeasure hak hbnk]
  have hsum : a + (k : ℝ) + (b + ((n - k : ℕ) : ℝ)) = a + b + n := by rw [Nat.cast_sub hk]; ring
  rw [hsum]

/-- Law of total expectation for the beta--binomial hierarchy: integrating the posterior mean
against `betaBinomialMeasure n a b` ($a, b > 0$) recovers $a / (a + b)$. -/
theorem integral_betaBinomialMeasure_integral_betaBinomialPosteriorKernel (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∫ k, (∫ θ, θ ∂betaBinomialPosteriorKernel n a b k)
        ∂TauCeti.Probability.betaBinomialMeasure n a b = a / (a + b) := by
  let _ := isProbabilityMeasureBeta ha hb
  let _ := TauCeti.Probability.isProbabilityMeasure_betaBinomialMeasure ha hb n
  let _ := isMarkovKernel_betaBinomialPosteriorKernel n ha hb
  have hint : Integrable (fun θ : ℝ ↦ θ) (betaMeasure a b) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_betaMeasure ha hb 1
  rw [integral_integral_of_map_swap_compProd_eq
      (map_swap_compProd_betaMeasure_clampedBinomialKernel n ha hb) hint,
    TauCeti.Probability.integral_id_betaMeasure ha hb]

/-- Non-vacuity witness on $\mathbb{R}$ for beta--binomial conjugate updating: observing $k = 2$ in
$n = 2$ trials under $\mathrm{Beta}(1, 1)$ shifts the mean from $1 / 2$ to $3 / 4$. -/
theorem betaBinomialPosteriorKernel_ne_prior_witness :
    ∫ θ, θ ∂betaBinomialPosteriorKernel 2 1 1 2 = 3 / 4 ∧
      betaBinomialPosteriorKernel 2 1 1 2 ≠ betaMeasure 1 1 := by
  have hmean : ∫ θ, θ ∂betaBinomialPosteriorKernel 2 1 1 2 = 3 / 4 := by
    rw [integral_id_betaBinomialPosteriorKernel_of_le one_pos one_pos (le_refl 2)]; norm_num
  refine ⟨hmean, fun hEq ↦ ?_⟩
  have hc := congrArg (fun μ : Measure ℝ ↦ ∫ θ, θ ∂μ) hEq
  simp only [hmean, TauCeti.Probability.integral_id_betaMeasure one_pos one_pos] at hc
  norm_num at hc
end BetaBinomialBayes
/-! ### Gamma--Poisson--negative-binomial Bayes disintegration and sequential additivity -/

section GammaPoissonBayes
private lemma isProbabilityMeasure_negativeBinomial_of_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure a (r / (r + 1))) :=
  have hr1 : 0 < r + 1 := by linarith
  TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure ha.le (div_pos hr hr1)
    ((div_lt_one hr1).mpr (by linarith)).le

private lemma negativeBinomialMeasure_singleton_ne_zero_of_pos {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    TauCeti.Probability.negativeBinomialMeasure a (r / (r + 1)) {k} ≠ 0 :=
  have hr1 : 0 < r + 1 := by linarith
  (TauCeti.Probability.negativeBinomialMeasure_singleton_ne_zero_iff ha.le
    (div_pos hr hr1) ((div_lt_one hr1).mpr (by linarith)).le k).mpr
    (Or.inr ⟨ha, (div_lt_one hr1).mpr (by linarith)⟩)

/-- Mixing `clampedPoissonKernel` against `gammaMeasure a r` ($a, r > 0$) yields
$\mathrm{NB}(a, r / (r + 1))$. -/
theorem bind_gammaMeasure_clampedPoissonKernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (gammaMeasure a r).bind clampedPoissonKernel =
      TauCeti.Probability.negativeBinomialMeasure a (r / (r + 1)) := by
  rw [Measure.bind_congr_right (g := fun x ↦ poissonMeasure ((1 : ℝ≥0) * x.toNNReal))
      (Eventually.of_forall fun x ↦ by simp),
    TauCeti.Probability.bind_gammaMeasure_poissonMeasure_mul_toNNReal ha hr 1]; simp

/-- Second marginal of $\mathrm{Gamma}(a, r) \otimes \kappa_{\mathrm{Pois}}$ ($a, r > 0$). -/
theorem snd_compProd_gammaMeasure_clampedPoissonKernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (gammaMeasure a r ⊗ₘ clampedPoissonKernel).snd =
      TauCeti.Probability.negativeBinomialMeasure a (r / (r + 1)) := by
  rw [Measure.snd_compProd, bind_gammaMeasure_clampedPoissonKernel ha hr]

private lemma gamma_poisson_density_mul_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (k : ℕ) {lam : ℝ} (hlam : lam ∈ Ioi (0 : ℝ)) :
    gammaPDF a r lam * clampedPoissonKernel lam {k} =
      TauCeti.Probability.negativeBinomialMeasure a (r / (r + 1)) {k} *
        gammaPDF (a + k) (r + 1) lam := by
  have hak : 0 < a + (k : ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)
  have hr1 : 0 < r + 1 := by linarith
  have hp : 0 < r / (r + 1) := div_pos hr hr1
  have hp1 : r / (r + 1) < 1 := (div_lt_one hr1).mpr (by linarith)
  let _ := isProbabilityMeasure_negativeBinomial_of_pos ha hr
  have hpois : clampedPoissonKernel lam {k} =
      ENNReal.ofReal (Real.exp (-lam) * lam ^ k / k.factorial) := by
    rw [clampedPoissonKernel_apply, ← ofReal_measureReal, poissonMeasure_real_singleton,
      Real.coe_toNNReal lam hlam.out.le]
  have hnb : TauCeti.Probability.negativeBinomialMeasure a (r / (r + 1)) {k} =
      ENNReal.ofReal ((TauCeti.Probability.negativeBinomialMeasure a (r / (r + 1))).real {k}) := by
    rw [← ofReal_measureReal]
  have hpdf1_nn : 0 ≤ r ^ a / Real.Gamma a * lam ^ (a - 1) * Real.exp (-(r * lam)) := by
    rw [← TauCeti.Probability.gammaPDFReal_of_nonneg hlam.out.le]
    exact gammaPDFReal_nonneg ha hr lam
  rw [gammaPDF_of_nonneg hlam.out.le, gammaPDF_of_nonneg hlam.out.le, hpois, hnb,
    ← ENNReal.ofReal_mul hpdf1_nn, ← ENNReal.ofReal_mul measureReal_nonneg]
  congr 1
  rw [Real.gammaKernel_mul_exp_mul_pow_div_factorial r a k lam,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton ha.le hp hp1.le k,
    TauCeti.Probability.negativeBinomialWeightReal_eq_gamma ha.ne' k]
  have h1mp : 1 - r / (r + 1) = 1 / (r + 1) := by field_simp [hr1.ne']; ring
  have hrpow1 : Real.rpow (r / (r + 1)) a = r ^ a / (r + 1) ^ a := by
    rw [Real.rpow_eq_pow]; exact Real.div_rpow hr.le hr1.le a
  have hrpow2 : (r + 1) ^ (a + (k : ℝ)) = (r + 1) ^ a * (r + 1) ^ k := by
    rw [Real.rpow_add hr1, Real.rpow_natCast]
  have hGamma_comm : Real.Gamma ((k : ℝ) + a) = Real.Gamma (a + (k : ℝ)) := by congr 1; ring
  rw [h1mp, one_div_pow, hrpow1, hrpow2, hGamma_comm]
  field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hak).ne',
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), (Real.rpow_pos_of_pos hr1 a).ne',
    (pow_pos hr1 k).ne']

/-- Gamma--Poisson joint Bayes reversal: for $a, r > 0$,
$(\mathrm{Gamma}(a, r) \otimes \kappa_{\mathrm{Pois}}).\mathrm{map}\,\mathrm{Prod.swap} =
\mathrm{NB}(a, r / (r + 1)) \otimes \kappa^\ast_{\mathrm{GP}, a, r}$. -/
theorem map_swap_compProd_gammaMeasure_clampedPoissonKernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (gammaMeasure a r ⊗ₘ clampedPoissonKernel).map Prod.swap =
      TauCeti.Probability.negativeBinomialMeasure a (r / (r + 1)) ⊗ₘ
        gammaPoissonPosteriorKernel a r := by
  let _ := isProbabilityMeasure_negativeBinomial_of_pos ha hr
  let _ := isMarkovKernel_gammaPoissonPosteriorKernel ha hr
  rw [map_swap_compProd_eq_compProd_iff]
  intro k A hA
  rw [gammaPoissonPosteriorKernel_apply,
    TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi a r,
    TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi (a + k) (r + 1)]
  exact setLIntegral_withDensity_restrict_eq_mul measurableSet_Ioi hA
    (measurable_gammaPDFReal a r).ennreal_ofReal
    (measurable_gammaPDFReal (a + k) (r + 1)).ennreal_ofReal
    (clampedPoissonKernel.measurable_coe (measurableSet_singleton k))
    fun lam hlam ↦ gamma_poisson_density_mul_eq ha hr k hlam

/-- Likelihood weighting of $\mathrm{Gamma}(a, r)$ by the Poisson singleton mass at $k \in
\mathbb{N}$ ($a, r > 0$) yields $\mathrm{Gamma}(a + k, r + 1)$. -/
theorem weighted_gammaMeasure_clampedPoissonKernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    (gammaMeasure a r).weighted (fun lam ↦ ((clampedPoissonKernel lam).real {k}).toNNReal) =
      gammaMeasure (a + k) (r + 1) := by
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  let _ := isProbabilityMeasure_negativeBinomial_of_pos ha hr
  let _ := isMarkovKernel_gammaPoissonPosteriorKernel ha hr
  rw [← gammaPoissonPosteriorKernel_apply]
  exact weighted_eq_of_map_swap_compProd_eq
    (map_swap_compProd_gammaMeasure_clampedPoissonKernel ha hr)
    (bind_gammaMeasure_clampedPoissonKernel ha hr)
    (negativeBinomialMeasure_singleton_ne_zero_of_pos ha hr k)

/-- For $a, r > 0$ and any fallback measure $\pi_0$,
`countableBayesPosteriorKernel (gammaMeasure a r) clampedPoissonKernel π₀` equals
`gammaPoissonPosteriorKernel a r` everywhere on $\mathbb{N}$. -/
theorem countableBayesPosteriorKernel_gammaMeasure_clampedPoissonKernel
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (π₀ : Measure ℝ) :
    countableBayesPosteriorKernel (gammaMeasure a r) clampedPoissonKernel π₀ =
      gammaPoissonPosteriorKernel a r := by
  ext k A
  have hne : ((gammaMeasure a r).bind clampedPoissonKernel) {k} ≠ 0 := by
    rw [bind_gammaMeasure_clampedPoissonKernel ha hr]
    exact negativeBinomialMeasure_singleton_ne_zero_of_pos ha hr k
  rw [countableBayesPosteriorKernel_apply_of_ne_zero π₀ hne,
    weighted_gammaMeasure_clampedPoissonKernel ha hr k, gammaPoissonPosteriorKernel_apply]

section CondDistrib
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Λ : Ω → ℝ} {Y : Ω → ℕ}

/-- If $(\Lambda, Y)$ has joint law $\mathrm{Gamma}(a, r) \otimes \kappa_{\mathrm{Pois}}$
($a, r > 0$), then $Y$ has marginal law $\mathrm{NB}(a, r / (r + 1))$. -/
theorem map_eq_negativeBinomialMeasure_of_map_prod_eq_compProd {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hΛ : AEMeasurable Λ P) (hY : AEMeasurable Y P)
    (hjoint : P.map (fun ω ↦ (Λ ω, Y ω)) = gammaMeasure a r ⊗ₘ clampedPoissonKernel) :
    P.map Y = TauCeti.Probability.negativeBinomialMeasure a (r / (r + 1)) := by
  rw [map_snd_eq_bind_of_map_prod_eq_compProd hΛ hY hjoint,
    bind_gammaMeasure_clampedPoissonKernel ha hr]

/-- Under $(\Lambda, Y) \sim \mathrm{Gamma}(a, r) \otimes \kappa_{\mathrm{Pois}}$ ($a, r > 0$),
`condDistrib Λ Y P` agrees $\mathrm{NB}(a, r / (r + 1))$-almost everywhere with
`gammaPoissonPosteriorKernel a r`. -/
theorem condDistrib_ae_eq_gammaPoissonPosteriorKernel [IsFiniteMeasure P] {a r : ℝ} (ha : 0 < a)
    (hr : 0 < r) (hΛ : AEMeasurable Λ P) (hY : AEMeasurable Y P)
    (hjoint : P.map (fun ω ↦ (Λ ω, Y ω)) = gammaMeasure a r ⊗ₘ clampedPoissonKernel) :
    condDistrib Λ Y P =ᵐ[TauCeti.Probability.negativeBinomialMeasure a (r / (r + 1))]
      gammaPoissonPosteriorKernel a r := by
  let _ := isProbabilityMeasure_gammaMeasure ha hr
  have hae := condDistrib_ae_eq_countableBayesPosteriorKernel (gammaMeasure a r) hΛ hY hjoint
  rwa [bind_gammaMeasure_clampedPoissonKernel ha hr,
    countableBayesPosteriorKernel_gammaMeasure_clampedPoissonKernel ha hr (gammaMeasure a r)]
    at hae

/-- Everywhere regular conditional posterior for the gamma--Poisson hierarchy: under
$(\Lambda, Y) \sim \mathrm{Gamma}(a, r) \otimes \kappa_{\mathrm{Pois}}$ ($a, r > 0$), for every
$k \in \mathbb{N}$ one has `condDistrib Λ Y P k = gammaMeasure (a + k) (r + 1)`. -/
theorem condDistrib_apply_eq_gammaMeasure [IsFiniteMeasure P] {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hΛ : AEMeasurable Λ P) (hY : AEMeasurable Y P)
    (hjoint : P.map (fun ω ↦ (Λ ω, Y ω)) = gammaMeasure a r ⊗ₘ clampedPoissonKernel) (k : ℕ) :
    condDistrib Λ Y P k = gammaMeasure (a + k) (r + 1) := by
  have hae := condDistrib_ae_eq_gammaPoissonPosteriorKernel ha hr hΛ hY hjoint
  have hpt := eq_of_ae_eq_of_singleton_ne_zero hae
    (negativeBinomialMeasure_singleton_ne_zero_of_pos ha hr k)
  rwa [gammaPoissonPosteriorKernel_apply] at hpt
end CondDistrib

/-- Posterior mean under `gammaPoissonPosteriorKernel a r k` for $a, r > 0$. -/
theorem integral_id_gammaPoissonPosteriorKernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    ∫ lam, lam ∂gammaPoissonPosteriorKernel a r k = (a + k) / (r + 1) := by
  rw [gammaPoissonPosteriorKernel_apply,
    TauCeti.Probability.integral_id_gammaMeasure
      (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)) (by linarith)]

/-- Diaconis--Ylvisaker affine convex-combination formula for the gamma--Poisson posterior mean. -/
theorem integral_id_gammaPoissonPosteriorKernel_eq_affine {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    ∫ lam, lam ∂gammaPoissonPosteriorKernel a r k =
      (r / (r + 1)) * (a / r) + (1 / (r + 1)) * k := by
  have hr1 : r + 1 ≠ 0 := by linarith
  rw [integral_id_gammaPoissonPosteriorKernel ha hr k]; field_simp [hr.ne', hr1]

/-- Posterior variance under `gammaPoissonPosteriorKernel a r k` for $a, r > 0$. -/
theorem variance_id_gammaPoissonPosteriorKernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    variance id (gammaPoissonPosteriorKernel a r k) = (a + k) / (r + 1) ^ 2 := by
  rw [gammaPoissonPosteriorKernel_apply,
    TauCeti.Probability.variance_id_gammaMeasure
      (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg k)) (by linarith)]

/-- Law of total expectation for the gamma--Poisson--negative-binomial hierarchy ($a, r > 0$). -/
theorem integral_negativeBinomialMeasure_integral_gammaPoissonPosteriorKernel
    {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ k, (∫ lam, lam ∂gammaPoissonPosteriorKernel a r k)
        ∂TauCeti.Probability.negativeBinomialMeasure a (r / (r + 1)) = a / r := by
  let _ := isProbabilityMeasure_negativeBinomial_of_pos ha hr
  let _ := isMarkovKernel_gammaPoissonPosteriorKernel ha hr
  have hint : Integrable (fun lam : ℝ ↦ lam) (gammaMeasure a r) := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure ha hr 1
  rw [integral_integral_of_map_swap_compProd_eq
      (map_swap_compProd_gammaMeasure_clampedPoissonKernel ha hr) hint,
    TauCeti.Probability.integral_id_gammaMeasure ha hr]

/-- Closed-form batch formula for `gammaPoissonSeqUpdate` along observation list $L$. -/
theorem gammaPoissonSeqUpdate_eq (p : ℝ × ℝ) (L : List ℕ) :
    gammaPoissonSeqUpdate p L = (p.1 + (L.sum : ℕ), p.2 + (L.length : ℕ)) := by
  induction L generalizing p with
  | nil => simp
  | cons k tl ih =>
    rw [gammaPoissonSeqUpdate_cons, ih]
    ext <;> simp only [gammaPoissonUpdate_fst, gammaPoissonUpdate_snd, List.sum_cons,
      List.length_cons, Nat.cast_add, Nat.cast_one] <;> ring

/-- Closed-form batch formula for `ProbabilityTheory.gammaPoissonSeqUpdate` on an explicit pair
$(a, r)$. -/
@[simp]
theorem gammaPoissonSeqUpdate_mk (a r : ℝ) (L : List ℕ) :
    gammaPoissonSeqUpdate (a, r) L = (a + (L.sum : ℕ), r + (L.length : ℕ)) :=
  gammaPoissonSeqUpdate_eq (a, r) L

/-- Permutation invariance of `gammaPoissonSeqUpdate` along observation lists. -/
theorem gammaPoissonSeqUpdate_eq_of_perm {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) (p : ℝ × ℝ) :
    gammaPoissonSeqUpdate p L₁ = gammaPoissonSeqUpdate p L₂ := by
  rw [gammaPoissonSeqUpdate_eq, gammaPoissonSeqUpdate_eq, h.sum_eq, h.length_eq]

/-- A single step `gammaPoissonUpdate (a, r) k` produces `gammaPoissonPosteriorKernel a r k`. -/
theorem gammaMeasure_gammaPoissonUpdate (a r : ℝ) (k : ℕ) :
    gammaMeasure (gammaPoissonUpdate (a, r) k).1 (gammaPoissonUpdate (a, r) k).2 =
      gammaPoissonPosteriorKernel a r k := rfl

/-- Iterating `gammaPoissonUpdate` along $L$ produces $\mathrm{Gamma}(a + \sum L, r + |L|)$. -/
theorem gammaMeasure_gammaPoissonSeqUpdate (a r : ℝ) (L : List ℕ) :
    gammaMeasure (gammaPoissonSeqUpdate (a, r) L).1 (gammaPoissonSeqUpdate (a, r) L).2 =
      gammaMeasure (a + (L.sum : ℕ)) (r + (L.length : ℕ)) := by rw [gammaPoissonSeqUpdate_mk]

/-- Permutation invariance of the sequential gamma--Poisson posterior law along $L$. -/
theorem gammaMeasure_gammaPoissonSeqUpdate_eq_of_perm {L₁ L₂ : List ℕ} (h : L₁.Perm L₂)
    (p : ℝ × ℝ) :
    gammaMeasure (gammaPoissonSeqUpdate p L₁).1 (gammaPoissonSeqUpdate p L₁).2 =
      gammaMeasure (gammaPoissonSeqUpdate p L₂).1 (gammaPoissonSeqUpdate p L₂).2 := by
  rw [gammaPoissonSeqUpdate_eq_of_perm h p]

/-- Non-vacuity witness on $\mathbb{R}$ for gamma--Poisson conjugate updating: under
$\mathrm{Gamma}(1, 1)$, observing $k = 3$ yields $\mathrm{Gamma}(4, 2)$ with mean $2 \ne 1$. -/
theorem gammaPoissonPosteriorKernel_ne_prior_witness :
    ∫ lam, lam ∂gammaPoissonPosteriorKernel 1 1 3 = 2 ∧
      gammaPoissonPosteriorKernel 1 1 3 ≠ gammaMeasure 1 1 := by
  have hmean : ∫ lam, lam ∂gammaPoissonPosteriorKernel 1 1 3 = 2 := by
    rw [integral_id_gammaPoissonPosteriorKernel one_pos one_pos 3]; norm_num
  refine ⟨hmean, fun hEq ↦ ?_⟩
  have hc := congrArg (fun μ : Measure ℝ ↦ ∫ lam, lam ∂μ) hEq
  simp only [hmean, TauCeti.Probability.integral_id_gammaMeasure one_pos one_pos] at hc
  norm_num at hc
end GammaPoissonBayes

end ProbabilityTheory
