module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.UniformOn

import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Measure.Prokhorov
import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.Probability.UniformSampling

/-!
# Finite Exchangeability, Sampling With/Without Replacement, and Conditional Slutsky

This module establishes foundational probabilistic tools for finite-population symmetries, uniform
sampling with and without replacement from jointly exchangeable arrays, continuous functional
dependence, metric and conditional Slutsky theorems, and discrete conditional kernel weak
convergence.

## Main definitions

* `PaperLib.ProbabilityTheory.IsTupleExchangeable`: permutation invariance of the joint law of a
  family of random variables.
* `PaperLib.ProbabilityTheory.IsJointlyExchangeable`: simultaneous permutation invariance of the
  joint law of a coupled node-edge array `(X, M)`.
* `PaperLib.ProbabilityTheory.IsExchangeableExcluding`: invariance of `(X, Y)` under permutations
  fixing a distinguished index `i₀`.
* `PaperLib.ProbabilityTheory.DependsContinuouslyOn`: a.e.-continuous functional dependence of one
  random variable on another.

## Main results

* `PaperLib.ProbabilityTheory.IsJointlyExchangeable.isTupleExchangeable`,
  `PaperLib.ProbabilityTheory.IsJointlyExchangeable.isExchangeableExcluding`,
  `PaperLib.ProbabilityTheory.IsTupleExchangeable.map_comp_eq_of_injective`,
  `PaperLib.ProbabilityTheory.IsTupleExchangeable.map_single_eq`,
  `PaperLib.ProbabilityTheory.IsTupleExchangeable.map_pair_eq`,
  `PaperLib.ProbabilityTheory.IsJointlyExchangeable.map_comp_eq_of_injective`,
  `PaperLib.ProbabilityTheory.IsExchangeableExcluding.map_comp_eq_of_injective`,
  `PaperLib.ProbabilityTheory.IsExchangeableExcluding.map_pair_eq`,
  `PaperLib.ProbabilityTheory.IsExchangeableExcluding.map_triple_eq`: projection and injective
  marginal invariance lemmas for exchangeable families.
* `PaperLib.ProbabilityTheory.map_sample_eq_prefix_of_injective`,
  `PaperLib.ProbabilityTheory.measureReal_not_injective_le`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_sample_of_injective`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_sample_withReplacement`: exact law equivalence
  for independent injective (without-replacement) sampling, birthday collision probability bound,
  and weak-convergence transfer for independent uniform with-replacement sampling.
* `PaperLib.ProbabilityTheory.dependsContinuouslyOn_const`,
  `PaperLib.ProbabilityTheory.dependsContinuouslyOn_of_continuous`,
  `PaperLib.ProbabilityTheory.DependsContinuouslyOn.trans`: closure and transitivity of
  a.e.-continuous functional dependence.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_of_dist_tendsto_zero`: varying-space metric
  Slutsky perturbation lemma.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_of_dependsContinuouslyOn`: conditional Slutsky
  theorem lifting marginal pair convergence `(X_n k, Y_n k) →ᵈ (X k, Y k)` and joint convergence
  `X_n →ᵈ X` to full joint convergence `(X_n, Y_n) →ᵈ (X, Y)` when each `Y k` depends continuously
  on `X k`.
* `PaperLib.ProbabilityTheory.tendstoInDistribution_prodMk_of_integral_indicator_eq`,
  `PaperLib.ProbabilityTheory.tendstoInDistribution_prodMk_of_iCondIndepFun`: weak convergence of
  pairs `(X_n, B_n)` with finite discrete second coordinate controlled by a.e.-continuous
  conditional probabilities.

## References

* Persi Diaconis and David Freedman, *Finite Exchangeable Sequences*, The Annals of Probability
  8 (1980), no. 4, 745–764. DOI: `10.1214/aop/1176994663`.
* Alain-Sol Sznitman, *Topics in Propagation of Chaos*, in École d'Été de Probabilités de
  Saint-Flour XIX — 1989, Lecture Notes in Mathematics 1464, Springer, 1991, pp. 165–251.
  DOI: `10.1007/bfb0085169`.
* Olav Kallenberg, *Probabilistic Symmetries and Invariance Principles*, Springer, 2005.
  DOI: `10.1007/0-387-28861-9`.
* Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021.
  DOI: `10.1007/978-3-030-61871-1`.
-/

public section

noncomputable section

open MeasureTheory Filter Topology BoundedContinuousFunction TopologicalSpace
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### 1. Finite-Tuple, Joint Array, and Index-Excluding Exchangeability -/

section Exchangeability

/-- A family `X : ι → Ω → α` is tuple-exchangeable under `μ` if its joint law on `ι → α` is
invariant under every permutation `σ : Equiv.Perm ι`. -/
def IsTupleExchangeable {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : ι → Ω → α) (μ : Measure Ω) : Prop :=
  ∀ σ : Equiv.Perm ι, μ.map (fun ω i ↦ X (σ i) ω) = μ.map (fun ω i ↦ X i ω)

theorem isTupleExchangeable_def {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : ι → Ω → α) (μ : Measure Ω) :
    IsTupleExchangeable X μ =
      (∀ σ : Equiv.Perm ι, μ.map (fun ω i ↦ X (σ i) ω) = μ.map (fun ω i ↦ X i ω)) :=
  propext Iff.rfl

theorem isTupleExchangeable_iff {Ω ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (X : ι → Ω → α) (μ : Measure Ω) :
    IsTupleExchangeable X μ ↔
      ∀ σ : Equiv.Perm ι, μ.map (fun ω i ↦ X (σ i) ω) = μ.map (fun ω i ↦ X i ω) :=
  Iff.rfl

/-- A node-edge pair `(X, M)` indexed by `ι` is jointly exchangeable under `μ` if its joint law on
`(ι → α) × (ι → ι → β)` is invariant under every simultaneous index permutation `σ : Equiv.Perm ι`.
-/
def IsJointlyExchangeable {Ω ι α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : ι → Ω → α) (M : ι → ι → Ω → β) (μ : Measure Ω) : Prop :=
  ∀ σ : Equiv.Perm ι,
    μ.map (fun ω ↦ (fun i ↦ X (σ i) ω, fun i j ↦ M (σ i) (σ j) ω)) =
      μ.map (fun ω ↦ (fun i ↦ X i ω, fun i j ↦ M i j ω))

theorem isJointlyExchangeable_def {Ω ι α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : ι → Ω → α) (M : ι → ι → Ω → β) (μ : Measure Ω) :
    IsJointlyExchangeable X M μ =
      (∀ σ : Equiv.Perm ι,
        μ.map (fun ω ↦ (fun i ↦ X (σ i) ω, fun i j ↦ M (σ i) (σ j) ω)) =
          μ.map (fun ω ↦ (fun i ↦ X i ω, fun i j ↦ M i j ω))) :=
  propext Iff.rfl

theorem isJointlyExchangeable_iff {Ω ι α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : ι → Ω → α) (M : ι → ι → Ω → β) (μ : Measure Ω) :
    IsJointlyExchangeable X M μ ↔
      ∀ σ : Equiv.Perm ι,
        μ.map (fun ω ↦ (fun i ↦ X (σ i) ω, fun i j ↦ M (σ i) (σ j) ω)) =
          μ.map (fun ω ↦ (fun i ↦ X i ω, fun i j ↦ M i j ω)) :=
  Iff.rfl

/-- A random variable `X : Ω → α` and family `Y : ι → Ω → β` are exchangeable excluding `i₀ : ι`
under `μ` if the joint law of `(X, Y)` is invariant under every permutation `σ : Equiv.Perm ι`
fixing `i₀`. -/
def IsExchangeableExcluding {Ω ι α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : ι → Ω → β) (i₀ : ι) (μ : Measure Ω) : Prop :=
  ∀ σ : Equiv.Perm ι, σ i₀ = i₀ →
    μ.map (fun ω ↦ (X ω, fun j ↦ Y (σ j) ω)) = μ.map (fun ω ↦ (X ω, fun j ↦ Y j ω))

theorem isExchangeableExcluding_def {Ω ι α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : ι → Ω → β) (i₀ : ι) (μ : Measure Ω) :
    IsExchangeableExcluding X Y i₀ μ =
      (∀ σ : Equiv.Perm ι, σ i₀ = i₀ →
        μ.map (fun ω ↦ (X ω, fun j ↦ Y (σ j) ω)) = μ.map (fun ω ↦ (X ω, fun j ↦ Y j ω))) :=
  propext Iff.rfl

theorem isExchangeableExcluding_iff {Ω ι α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : ι → Ω → β) (i₀ : ι) (μ : Measure Ω) :
    IsExchangeableExcluding X Y i₀ μ ↔
      ∀ σ : Equiv.Perm ι, σ i₀ = i₀ →
        μ.map (fun ω ↦ (X ω, fun j ↦ Y (σ j) ω)) = μ.map (fun ω ↦ (X ω, fun j ↦ Y j ω)) :=
  Iff.rfl

/-- Helper: a jointly measurable node-edge array is a.e.-measurable. -/
private lemma aemeasurable_nodeEdge {Ω ι α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
    {X : ι → Ω → α} {M : ι → ι → Ω → β} {μ : Measure Ω}
    (hX : ∀ i, AEMeasurable (X i) μ) (hM : ∀ i j, AEMeasurable (M i j) μ) :
    AEMeasurable (fun ω ↦ (fun i ↦ X i ω, fun i j ↦ M i j ω)) μ :=
  (AEMeasurable.of_eval hX).prodMk
    (AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ hM i j)

/-- Helper: reindexing a jointly measurable node-edge array preserves a.e.-measurability. -/
private lemma aemeasurable_nodeEdge_comp {Ω ι α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
    {X : ι → Ω → α} {M : ι → ι → Ω → β} {μ : Measure Ω}
    (hX : ∀ i, AEMeasurable (X i) μ) (hM : ∀ i j, AEMeasurable (M i j) μ) (f : ι → ι) :
    AEMeasurable (fun ω ↦ (fun i ↦ X (f i) ω, fun i j ↦ M (f i) (f j) ω)) μ :=
  aemeasurable_nodeEdge (fun i ↦ hX (f i)) (fun i j ↦ hM (f i) (f j))

/-- Joint exchangeability of `(X, M)` projects to tuple exchangeability of `X`. -/
theorem IsJointlyExchangeable.isTupleExchangeable {Ω ι α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
    {X : ι → Ω → α} {M : ι → ι → Ω → β} {μ : Measure Ω}
    (h : IsJointlyExchangeable X M μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hM : ∀ i j, AEMeasurable (M i j) μ) :
    IsTupleExchangeable X μ := by
  intro σ
  have key := congrArg (Measure.map Prod.fst) (h σ)
  rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (aemeasurable_nodeEdge_comp hX hM σ),
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (aemeasurable_nodeEdge hX hM)] at key

/-- Joint exchangeability of `(X, M)` implies that `(X i₀, fun j ↦ (X j, M i₀ j))` is exchangeable
excluding `i₀`. -/
theorem IsJointlyExchangeable.isExchangeableExcluding {Ω ι α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
    {X : ι → Ω → α} {M : ι → ι → Ω → β} {μ : Measure Ω}
    (h : IsJointlyExchangeable X M μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hM : ∀ i j, AEMeasurable (M i j) μ) (i₀ : ι) :
    IsExchangeableExcluding (X i₀) (fun j ω ↦ (X j ω, M i₀ j ω)) i₀ μ := by
  intro σ hσ
  let Φ : (ι → α) × (ι → ι → β) → α × (ι → α × β) :=
    fun p ↦ (p.1 i₀, fun j ↦ (p.1 j, p.2 i₀ j))
  have hΦ : Measurable Φ :=
    ((measurable_pi_apply i₀).comp measurable_fst).prodMk <|
      Measurable.of_eval fun j ↦
        ((measurable_pi_apply j).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp ((measurable_pi_apply i₀).comp measurable_snd))
  have key := congrArg (Measure.map Φ) (h σ)
  rw [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (aemeasurable_nodeEdge_comp hX hM σ),
    AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (aemeasurable_nodeEdge hX hM)] at key
  simpa only [Φ, Function.comp_def, hσ] using key

/-- Marginal invariance of a tuple-exchangeable family along any two finite injective index maps. -/
theorem IsTupleExchangeable.map_comp_eq_of_injective {Ω ι κ α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Countable ι] [Finite κ] {X : ι → Ω → α} {μ : Measure Ω}
    (h : IsTupleExchangeable X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    {k l : κ → ι} (hk : Function.Injective k) (hl : Function.Injective l) :
    μ.map (fun ω j ↦ X (k j) ω) = μ.map (fun ω j ↦ X (l j) ω) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair l k hl hk
  have hproj : Measurable (fun x : ι → α ↦ fun j : κ ↦ x (l j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (l j)
  have key := congrArg (Measure.map (fun x : ι → α ↦ fun j : κ ↦ x (l j))) (h σ)
  rw [AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable
      (AEMeasurable.of_eval fun i ↦ hX (σ i)),
    AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable (AEMeasurable.of_eval hX)] at key
  simpa only [Function.comp_def, hσ] using key

/-- Single-coordinate marginal invariance of a tuple-exchangeable family. -/
theorem IsTupleExchangeable.map_single_eq {Ω ι α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Countable ι] {X : ι → Ω → α} {μ : Measure Ω}
    (h : IsTupleExchangeable X μ) (hX : ∀ i, AEMeasurable (X i) μ) (i j : ι) :
    μ.map (X i) = μ.map (X j) := by
  have h1 := h.map_comp_eq_of_injective hX (k := fun _ : Unit ↦ i) (l := fun _ : Unit ↦ j)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have key := congrArg (Measure.map (Function.eval ())) h1
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply ()).aemeasurable
      (AEMeasurable.of_eval fun _ ↦ hX i),
    AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply ()).aemeasurable
      (AEMeasurable.of_eval fun _ ↦ hX j)] at key
  exact key

/-- Pair marginal invariance of a tuple-exchangeable family for any two distinct index pairs. -/
theorem IsTupleExchangeable.map_pair_eq {Ω ι α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Countable ι] {X : ι → Ω → α} {μ : Measure Ω}
    (h : IsTupleExchangeable X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    {i₁ i₂ j₁ j₂ : ι} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    μ.map (fun ω ↦ (X i₁ ω, X i₂ ω)) = μ.map (fun ω ↦ (X j₁ ω, X j₂ ω)) := by
  let k : Fin 2 → ι := fun a ↦ if a = 0 then i₁ else i₂
  let l : Fin 2 → ι := fun a ↦ if a = 0 then j₁ else j₂
  have hk : Function.Injective k := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (by simpa [k] using hab) hi
    · exact absurd (by simpa [k] using hab.symm) hi
    · rfl
  have hl : Function.Injective l := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (by simpa [l] using hab) hj
    · exact absurd (by simpa [l] using hab.symm) hj
    · rfl
  have h2 := h.map_comp_eq_of_injective hX hk hl
  let Φ : (Fin 2 → α) → α × α := fun p ↦ (p 0, p 1)
  have hΦ : Measurable Φ :=
    (measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))
  have key := congrArg (Measure.map Φ) h2
  rw [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (AEMeasurable.of_eval fun a ↦ hX (k a)),
    AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable
      (AEMeasurable.of_eval fun a ↦ hX (l a))] at key
  simpa only [Φ, k, l, Function.comp_def, ↓reduceIte, one_ne_zero] using key

/-- Marginal invariance of a jointly exchangeable node-edge array along any two finite injective
index maps. -/
theorem IsJointlyExchangeable.map_comp_eq_of_injective {Ω ι κ α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Countable ι] [Finite κ]
    {X : ι → Ω → α} {M : ι → ι → Ω → β}
    {μ : Measure Ω} (h : IsJointlyExchangeable X M μ)
    (hX : ∀ i, AEMeasurable (X i) μ) (hM : ∀ i j, AEMeasurable (M i j) μ)
    {k l : κ → ι} (hk : Function.Injective k) (hl : Function.Injective l) :
    μ.map (fun ω ↦ (fun j ↦ X (k j) ω, fun j₁ j₂ ↦ M (k j₁) (k j₂) ω)) =
      μ.map (fun ω ↦ (fun j ↦ X (l j) ω, fun j₁ j₂ ↦ M (l j₁) (l j₂) ω)) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair l k hl hk
  let Ψ : (ι → α) × (ι → ι → β) → (κ → α) × (κ → κ → β) :=
    fun p ↦ (fun j ↦ p.1 (l j), fun j₁ j₂ ↦ p.2 (l j₁) (l j₂))
  have hΨ : Measurable Ψ :=
    (Measurable.of_eval fun j ↦ (measurable_pi_apply (l j)).comp measurable_fst).prodMk <|
      Measurable.of_eval fun j₁ ↦ Measurable.of_eval fun j₂ ↦
        (measurable_pi_apply (l j₂)).comp ((measurable_pi_apply (l j₁)).comp measurable_snd)
  have key := congrArg (Measure.map Ψ) (h σ)
  rw [AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable (aemeasurable_nodeEdge_comp hX hM σ),
    AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable (aemeasurable_nodeEdge hX hM)] at key
  simpa only [Ψ, Function.comp_def, hσ] using key

/-- Helper extending a bijection between finite injective tuples avoiding `i₀` to a permutation of
`ι` fixing `i₀`. -/
private lemma exists_perm_fixing_extending {ι κ : Type*} [Finite κ] (i₀ : ι)
    {k l : κ → ι} (hk : Function.Injective k) (hl : Function.Injective l)
    (hki : ∀ j, k j ≠ i₀) (hli : ∀ j, l j ≠ i₀) :
    ∃ σ : Equiv.Perm ι, σ i₀ = i₀ ∧ ∀ j, σ (l j) = k j := by
  let f : Option κ → ι := fun o ↦ o.elim i₀ l
  let g : Option κ → ι := fun o ↦ o.elim i₀ k
  have hf : Function.Injective f := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · exact absurd hab.symm (hli _)
    · exact absurd hab (hli _)
    · exact congrArg some (hl hab)
  have hg : Function.Injective g := by
    intro a b hab
    cases a <;> cases b
    · rfl
    · exact absurd hab.symm (hki _)
    · exact absurd hab (hki _)
    · exact congrArg some (hk hab)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨σ, hσ none, fun j ↦ hσ (some j)⟩

/-- Marginal invariance of an index-excluding exchangeable family along any two finite injective
tuples avoiding `i₀`. -/
theorem IsExchangeableExcluding.map_comp_eq_of_injective {Ω ι κ α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Countable ι] [Finite κ]
    {X : Ω → α} {Y : ι → Ω → β} {i₀ : ι}
    {μ : Measure Ω} (h : IsExchangeableExcluding X Y i₀ μ)
    (hX : AEMeasurable X μ) (hY : ∀ j, AEMeasurable (Y j) μ)
    {k l : κ → ι} (hk : Function.Injective k) (hl : Function.Injective l)
    (hki : ∀ j, k j ≠ i₀) (hli : ∀ j, l j ≠ i₀) :
    μ.map (fun ω ↦ (X ω, fun j ↦ Y (k j) ω)) = μ.map (fun ω ↦ (X ω, fun j ↦ Y (l j) ω)) := by
  obtain ⟨σ, hσ0, hσ⟩ := exists_perm_fixing_extending i₀ hk hl hki hli
  let Ψ : α × (ι → β) → α × (κ → β) := fun p ↦ (p.1, fun j ↦ p.2 (l j))
  have hΨ : Measurable Ψ :=
    measurable_fst.prodMk
      (Measurable.of_eval fun j ↦ (measurable_pi_apply (l j)).comp measurable_snd)
  have h1 : AEMeasurable (fun ω ↦ (X ω, fun j ↦ Y (σ j) ω)) μ :=
    hX.prodMk (AEMeasurable.of_eval fun j ↦ hY (σ j))
  have h2 : AEMeasurable (fun ω ↦ (X ω, fun j ↦ Y j ω)) μ :=
    hX.prodMk (AEMeasurable.of_eval hY)
  have key := congrArg (Measure.map Ψ) (h σ hσ0)
  rw [AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable h1,
    AEMeasurable.map_map_of_aemeasurable hΨ.aemeasurable h2] at key
  simpa only [Ψ, Function.comp_def, hσ] using key

/-- Single-coordinate marginal invariance of an index-excluding exchangeable family for any two
indices distinct from `i₀`. -/
theorem IsExchangeableExcluding.map_pair_eq {Ω ι α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Countable ι] {X : Ω → α} {Y : ι → Ω → β} {i₀ : ι}
    {μ : Measure Ω} (h : IsExchangeableExcluding X Y i₀ μ)
    (hX : AEMeasurable X μ) (hY : ∀ j, AEMeasurable (Y j) μ)
    {j l : ι} (hj : j ≠ i₀) (hl : l ≠ i₀) :
    μ.map (fun ω ↦ (X ω, Y j ω)) = μ.map (fun ω ↦ (X ω, Y l ω)) := by
  have h1 := h.map_comp_eq_of_injective hX hY (k := fun _ : Unit ↦ j) (l := fun _ : Unit ↦ l)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ ↦ hj) (fun _ ↦ hl)
  let Φ : α × (Unit → β) → α × β := fun p ↦ (p.1, p.2 ())
  have hΦ : Measurable Φ := measurable_fst.prodMk ((measurable_pi_apply ()).comp measurable_snd)
  have key := congrArg (Measure.map Φ) h1
  rw [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable
      (hX.prodMk (AEMeasurable.of_eval fun _ ↦ hY j)),
    AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable
      (hX.prodMk (AEMeasurable.of_eval fun _ ↦ hY l))] at key
  exact key

/-- Pair marginal invariance of an index-excluding exchangeable family for any two pairs of distinct
indices avoiding `i₀`. -/
theorem IsExchangeableExcluding.map_triple_eq {Ω ι α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Countable ι] {X : Ω → α} {Y : ι → Ω → β} {i₀ : ι}
    {μ : Measure Ω} (h : IsExchangeableExcluding X Y i₀ μ)
    (hX : AEMeasurable X μ) (hY : ∀ j, AEMeasurable (Y j) μ)
    {j₁ j₂ l₁ l₂ : ι} (hj : j₁ ≠ j₂) (hl : l₁ ≠ l₂)
    (hj₁ : j₁ ≠ i₀) (hj₂ : j₂ ≠ i₀) (hl₁ : l₁ ≠ i₀) (hl₂ : l₂ ≠ i₀) :
    μ.map (fun ω ↦ (X ω, Y j₁ ω, Y j₂ ω)) = μ.map (fun ω ↦ (X ω, Y l₁ ω, Y l₂ ω)) := by
  let k : Fin 2 → ι := fun a ↦ if a = 0 then j₁ else j₂
  let l : Fin 2 → ι := fun a ↦ if a = 0 then l₁ else l₂
  have hk : Function.Injective k := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (by simpa [k] using hab) hj
    · exact absurd (by simpa [k] using hab.symm) hj
    · rfl
  have hlinj : Function.Injective l := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (by simpa [l] using hab) hl
    · exact absurd (by simpa [l] using hab.symm) hl
    · rfl
  have hki : ∀ a, k a ≠ i₀ := by intro a; fin_cases a <;> simp [k, hj₁, hj₂]
  have hli : ∀ a, l a ≠ i₀ := by intro a; fin_cases a <;> simp [l, hl₁, hl₂]
  have hpair := h.map_comp_eq_of_injective hX hY hk hlinj hki hli
  let Φ : α × (Fin 2 → β) → α × β × β := fun p ↦ (p.1, p.2 0, p.2 1)
  have hΦ : Measurable Φ :=
    measurable_fst.prodMk
      (((measurable_pi_apply (0 : Fin 2)).comp measurable_snd).prodMk
        ((measurable_pi_apply (1 : Fin 2)).comp measurable_snd))
  have key := congrArg (Measure.map Φ) hpair
  rw [AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable
      (hX.prodMk (AEMeasurable.of_eval fun a ↦ hY (k a))),
    AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable
      (hX.prodMk (AEMeasurable.of_eval fun a ↦ hY (l a)))] at key
  simpa only [Φ, k, l, Function.comp_def, ↓reduceIte, one_ne_zero] using key

end Exchangeability

/-! ### 2. Independent Sampling With and Without Replacement from Exchangeable Arrays -/

section SamplingReplacement

/-- Reading a finite node-edge array along a random index tuple is measurable. -/
private lemma measurable_readNodeEdge {ι κ α β : Type*} [Countable κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] [MeasurableSpace α] [MeasurableSpace β] :
    Measurable (fun p : ((κ → α) × (κ → κ → β)) × (ι → κ) ↦
      (fun j ↦ p.1.1 (p.2 j), fun j₁ j₂ ↦ p.1.2 (p.2 j₁) (p.2 j₂))) := by
  refine (Measurable.of_eval fun j ↦ ?_).prodMk
    (Measurable.of_eval fun j₁ ↦ Measurable.of_eval fun j₂ ↦ ?_)
  · exact (measurable_from_prod_countable_left (f := fun q : (κ → α) × κ ↦ q.1 q.2)
      measurable_pi_apply).comp
      ((measurable_fst.comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd))
  · have hrow : Measurable (fun q : (κ → κ → β) × κ ↦ q.1 q.2) :=
      measurable_from_prod_countable_left measurable_pi_apply
    have hev : Measurable (fun q : (κ → β) × κ ↦ q.1 q.2) :=
      measurable_from_prod_countable_left measurable_pi_apply
    exact hev.comp ((hrow.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_pi_apply j₁).comp measurable_snd))).prodMk
      ((measurable_pi_apply j₂).comp measurable_snd))

/-- If `(X, A)` is jointly exchangeable on `Fin n` and `M : Ω → Fin r → Fin n` (`r ≤ n`) is
independent of `(X, A)` and almost surely injective, then the sampled subarray
`(X ∘ M, A ∘ (M, M))` has the exact same law as the deterministic `r`-prefix. -/
theorem map_sample_eq_prefix_of_injective {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {r n : ℕ} (hrn : r ≤ n) {X : Fin n → Ω → α} {A : Fin n → Fin n → Ω → β}
    {M : Ω → Fin r → Fin n}
    (hexch : IsJointlyExchangeable X A μ)
    (hX : ∀ i, AEMeasurable (X i) μ) (hA : ∀ i j, AEMeasurable (A i j) μ)
    (hM : AEMeasurable M μ)
    (hindep : IndepFun (fun ω ↦ (fun i ↦ X i ω, fun i j ↦ A i j ω)) M μ)
    (hinj : ∀ᵐ ω ∂μ, Function.Injective (M ω)) :
    μ.map (fun ω ↦ (fun j ↦ X (M ω j) ω, fun j₁ j₂ ↦ A (M ω j₁) (M ω j₂) ω)) =
      μ.map (fun ω ↦ (fun j : Fin r ↦ X (Fin.castLE hrn j) ω,
        fun j₁ j₂ : Fin r ↦ A (Fin.castLE hrn j₁) (Fin.castLE hrn j₂) ω)) := by
  let XA : Ω → (Fin n → α) × (Fin n → Fin n → β) :=
    fun ω ↦ (fun i ↦ X i ω, fun i j ↦ A i j ω)
  have hXA : AEMeasurable XA μ :=
    (AEMeasurable.of_eval hX).prodMk
      (AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ hA i j)
  let Φ : ((Fin n → α) × (Fin n → Fin n → β)) × (Fin r → Fin n) →
      (Fin r → α) × (Fin r → Fin r → β) :=
    fun p ↦ (fun j ↦ p.1.1 (p.2 j), fun j₁ j₂ ↦ p.1.2 (p.2 j₁) (p.2 j₂))
  have hΦ : Measurable Φ := measurable_readNodeEdge
  have hprod : μ.map (fun ω ↦ (XA ω, M ω)) = (μ.map XA).prod (μ.map M) :=
    (indepFun_iff_map_prod_eq_prod_map_map hXA hM).mp hindep
  have hLHS : μ.map (fun ω ↦ (fun j ↦ X (M ω j) ω, fun j₁ j₂ ↦ A (M ω j₁) (M ω j₂) ω)) =
      ((μ.map XA).prod (μ.map M)).map Φ := by
    rw [← hprod, AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (hXA.prodMk hM)]
    rfl
  have hMinj : ∀ᵐ k ∂(μ.map M), Function.Injective k :=
    (ae_map_iff hM (Set.toFinite _).measurableSet).mpr hinj
  have hMprob : IsProbabilityMeasure (μ.map M) :=
    (Measure.isProbabilityMeasure_map_iff hM).mpr inferInstance
  have : IsProbabilityMeasure (μ.map XA) :=
    (Measure.isProbabilityMeasure_map_iff hXA).mpr inferInstance
  rw [hLHS]
  ext s hs
  rw [Measure.map_apply hΦ hs, Measure.prod_apply_symm (hΦ hs)]
  have hconst : ∀ᵐ k ∂(μ.map M),
      (μ.map XA) ((fun p ↦ (p, k)) ⁻¹' (Φ ⁻¹' s)) =
        (μ.map (fun ω ↦ (fun j : Fin r ↦ X (Fin.castLE hrn j) ω,
          fun j₁ j₂ : Fin r ↦ A (Fin.castLE hrn j₁) (Fin.castLE hrn j₂) ω))) s := by
    filter_upwards [hMinj] with k hk
    have hproj_k : Measurable (fun p : (Fin n → α) × (Fin n → Fin n → β) ↦ Φ (p, k)) :=
      hΦ.comp measurable_prodMk_right
    have heq_set : (fun p ↦ (p, k)) ⁻¹' (Φ ⁻¹' s) = (fun p ↦ Φ (p, k)) ⁻¹' s := rfl
    rw [heq_set, ← Measure.map_apply hproj_k hs,
      AEMeasurable.map_map_of_aemeasurable hproj_k.aemeasurable hXA]
    have hlaw := hexch.map_comp_eq_of_injective hX hA hk (Fin.castLE_injective hrn)
    exact congrArg (fun ν ↦ ν s) hlaw
  rw [lintegral_congr_ae hconst, lintegral_const, measure_univ, mul_one]

/-- Collision probability bound for a uniform with-replacement sample `M : Ω → Fin r → Fin n`:
`μ.real {ω | ¬ Function.Injective (M ω)} ≤ (r * r : ℝ) / n`. -/
theorem measureReal_not_injective_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r n : ℕ} [NeZero n] {M : Ω → Fin r → Fin n}
    (hM_meas : AEMeasurable M μ)
    (hM_law : μ.map M = Measure.pi fun _ : Fin r ↦ uniformOn (Set.univ : Set (Fin n))) :
    μ.real {ω | ¬ Function.Injective (M ω)} ≤ (r * r : ℝ) / (n : ℝ) := by
  have hunif : μ.map M = uniformOn (Set.univ : Set (Fin r → Fin n)) := by
    rw [hM_law, ← uniformOn_pi, Set.pi_univ]
  have hmeas_set : MeasurableSet {f : Fin r → Fin n | ¬ Function.Injective f} :=
    (Set.toFinite _).measurableSet
  have hbound : μ {ω | ¬ Function.Injective (M ω)} ≤ (r.choose 2 : ℝ≥0∞) / (n : ℝ≥0∞) := by
    have hpre : μ {ω | ¬ Function.Injective (M ω)} =
        (μ.map M) {f : Fin r → Fin n | ¬ Function.Injective f} :=
      (Measure.map_apply_of_aemeasurable hM_meas hmeas_set).symm
    rw [hpre, hunif]
    simpa [Fintype.card_fin] using
      (TauCeti.Probability.uniformOn_not_injective_le (ι := Fin r) (κ := Fin n))
  have hfin : ((r.choose 2 : ℝ≥0∞) / (n : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hreal : μ.real {ω | ¬ Function.Injective (M ω)} ≤ (r.choose 2 : ℝ) / (n : ℝ) := by
    rw [Measure.real]
    have h1 := ENNReal.toReal_mono hfin hbound
    simpa only [ENNReal.toReal_div, ENNReal.toReal_natCast] using h1
  refine hreal.trans ?_
  gcongr
  have hchoose : r.choose 2 ≤ r * r := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left r (Nat.sub_le r 1))
  exact_mod_cast hchoose

/-- Convergence in distribution of independent without-replacement samples from jointly exchangeable
arrays reduces directly to convergence of deterministic `r`-prefixes. -/
theorem tendstoInDistribution_sample_of_injective {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : (k : ℕ) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {α β : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [BorelSpace α] [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β]
    [BorelSpace β]
    {r : ℕ} {m : ℕ → ℕ} (hm : ∀ k, r ≤ m k)
    {X : (k : ℕ) → Fin (m k) → Ω k → α} {A : (k : ℕ) → Fin (m k) → Fin (m k) → Ω k → β}
    {M : (k : ℕ) → Ω k → Fin r → Fin (m k)}
    {Z : Ω' → Fin r → α} {ALim : Ω' → Fin r → Fin r → β}
    (hexch : ∀ k, IsJointlyExchangeable (X k) (A k) (μ k))
    (hX : ∀ k i, AEMeasurable (X k i) (μ k))
    (hA : ∀ k i j, AEMeasurable (A k i j) (μ k))
    (hM : ∀ k, AEMeasurable (M k) (μ k))
    (hindep : ∀ k, IndepFun (fun ω ↦ (fun i ↦ X k i ω, fun i j ↦ A k i j ω)) (M k) (μ k))
    (hinj : ∀ k, ∀ᵐ ω ∂(μ k), Function.Injective (M k ω))
    (hpref : TendstoInDistribution
      (fun k ω ↦ (fun j : Fin r ↦ X k (Fin.castLE (hm k) j) ω,
        fun j₁ j₂ : Fin r ↦ A k (Fin.castLE (hm k) j₁) (Fin.castLE (hm k) j₂) ω))
      atTop (fun ω' ↦ (Z ω', ALim ω')) μ μ') :
    TendstoInDistribution
      (fun k ω ↦ (fun j : Fin r ↦ X k (M k ω j) ω,
        fun j₁ j₂ : Fin r ↦ A k (M k ω j₁) (M k ω j₂) ω))
      atTop (fun ω' ↦ (Z ω', ALim ω')) μ μ' := by
  have hae : ∀ k, AEMeasurable
      (fun ω ↦ (fun j : Fin r ↦ X k (M k ω j) ω,
        fun j₁ j₂ : Fin r ↦ A k (M k ω j₁) (M k ω j₂) ω)) (μ k) := fun k ↦
    measurable_readNodeEdge.comp_aemeasurable
      (((AEMeasurable.of_eval (hX k)).prodMk
        (AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ hA k i j)).prodMk (hM k))
  refine ⟨hae, hpref.aemeasurable_limit, ?_⟩
  refine hpref.tendsto.congr fun k ↦ ProbabilityMeasure.toMeasure_injective ?_
  exact (map_sample_eq_prefix_of_injective (hm k) (hexch k) (hX k) (hA k) (hM k)
    (hindep k) (hinj k)).symm

/-- Convergence in distribution of independent uniform with-replacement samples from jointly
exchangeable arrays: as the population size `m k → ∞`, if the deterministic `r`-prefix converges in
distribution to `(Z, ALim)`, then the independent uniform with-replacement `r`-sample converges in
distribution to `(Z, ALim)`. -/
theorem tendstoInDistribution_sample_withReplacement {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {μ : (k : ℕ) → Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {α β : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [BorelSpace α] [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace β]
    [BorelSpace β]
    {r : ℕ} {m : ℕ → ℕ} [∀ k, NeZero (m k)] (hm_top : Tendsto m atTop atTop)
    (hm_ge : ∀ k, r ≤ m k)
    {X : (k : ℕ) → Fin (m k) → Ω k → α} {A : (k : ℕ) → Fin (m k) → Fin (m k) → Ω k → β}
    {M : (k : ℕ) → Ω k → Fin r → Fin (m k)}
    {Z : Ω' → Fin r → α} {ALim : Ω' → Fin r → Fin r → β}
    (hexch : ∀ k, IsJointlyExchangeable (X k) (A k) (μ k))
    (hX : ∀ k i, AEMeasurable (X k i) (μ k))
    (hA : ∀ k i j, AEMeasurable (A k i j) (μ k))
    (hM : ∀ k, AEMeasurable (M k) (μ k))
    (hM_law : ∀ k, (μ k).map (M k) =
      Measure.pi fun _ : Fin r ↦ uniformOn (Set.univ : Set (Fin (m k))))
    (hindep : ∀ k, IndepFun (fun ω ↦ (fun i ↦ X k i ω, fun i j ↦ A k i j ω)) (M k) (μ k))
    (hpref : TendstoInDistribution
      (fun k ω ↦ (fun j : Fin r ↦ X k (Fin.castLE (hm_ge k) j) ω,
        fun j₁ j₂ : Fin r ↦ A k (Fin.castLE (hm_ge k) j₁) (Fin.castLE (hm_ge k) j₂) ω))
      atTop (fun ω' ↦ (Z ω', ALim ω')) μ μ') :
    TendstoInDistribution
      (fun k ω ↦ (fun j : Fin r ↦ X k (M k ω j) ω,
        fun j₁ j₂ : Fin r ↦ A k (M k ω j₁) (M k ω j₂) ω))
      atTop (fun ω' ↦ (Z ω', ALim ω')) μ μ' := by
  have hae : ∀ k, AEMeasurable
      (fun ω ↦ (fun j : Fin r ↦ X k (M k ω j) ω,
        fun j₁ j₂ : Fin r ↦ A k (M k ω j₁) (M k ω j₂) ω)) (μ k) := fun k ↦
    measurable_readNodeEdge.comp_aemeasurable
      (((AEMeasurable.of_eval (hX k)).prodMk
        (AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ hA k i j)).prodMk (hM k))
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hae hpref.aemeasurable_limit]
  intro f
  have hf_pref :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hpref.forall_aemeasurable hpref.aemeasurable_limit).mp hpref f
  have hdiff : ∀ k,
      |∫ ω, f (fun j ↦ X k (M k ω j) ω, fun j₁ j₂ ↦ A k (M k ω j₁) (M k ω j₂) ω) ∂(μ k) -
        ∫ ω, f (fun j ↦ X k (Fin.castLE (hm_ge k) j) ω,
          fun j₁ j₂ ↦ A k (Fin.castLE (hm_ge k) j₁) (Fin.castLE (hm_ge k) j₂) ω) ∂(μ k)| ≤
      2 * ‖f‖ * ((r * r : ℝ) / (m k : ℝ)) := by
    intro k
    let XA : Ω k → (Fin (m k) → α) × (Fin (m k) → Fin (m k) → β) :=
      fun ω ↦ (fun i ↦ X k i ω, fun i j ↦ A k i j ω)
    have hXA : AEMeasurable XA (μ k) :=
      (AEMeasurable.of_eval (hX k)).prodMk
        (AEMeasurable.of_eval fun i ↦ AEMeasurable.of_eval fun j ↦ hA k i j)
    let Φ : ((Fin (m k) → α) × (Fin (m k) → Fin (m k) → β)) × (Fin r → Fin (m k)) →
        (Fin r → α) × (Fin r → Fin r → β) :=
      fun p ↦ (fun j ↦ p.1.1 (p.2 j), fun j₁ j₂ ↦ p.1.2 (p.2 j₁) (p.2 j₂))
    have hΦ : Measurable Φ := measurable_readNodeEdge
    have hprod : (μ k).map (fun ω ↦ (XA ω, M k ω)) = ((μ k).map XA).prod ((μ k).map (M k)) :=
      (indepFun_iff_map_prod_eq_prod_map_map hXA (hM k)).mp (hindep k)
    have hfΦ_meas : StronglyMeasurable (f ∘ Φ) :=
      f.continuous.stronglyMeasurable.comp_measurable hΦ
    have hXAprob : IsProbabilityMeasure ((μ k).map XA) :=
      (Measure.isProbabilityMeasure_map_iff hXA).mpr inferInstance
    have hMprob : IsProbabilityMeasure ((μ k).map (M k)) :=
      (Measure.isProbabilityMeasure_map_iff (hM k)).mpr inferInstance
    have hfΦ_int : Integrable (f ∘ Φ) (((μ k).map XA).prod ((μ k).map (M k))) :=
      Integrable.of_bound hfΦ_meas.aestronglyMeasurable ‖f‖
        (ae_of_all _ fun p ↦ f.norm_coe_le_norm (Φ p))
    have hI_sample :
        ∫ ω, f (fun j ↦ X k (M k ω j) ω, fun j₁ j₂ ↦ A k (M k ω j₁) (M k ω j₂) ω) ∂(μ k) =
          ∫ idx, (∫ p, f (Φ (p, idx)) ∂((μ k).map XA)) ∂((μ k).map (M k)) := by
      have h1 :
          ∫ ω, f (fun j ↦ X k (M k ω j) ω, fun j₁ j₂ ↦ A k (M k ω j₁) (M k ω j₂) ω) ∂(μ k) =
            ∫ q, (f ∘ Φ) q ∂((μ k).map (fun ω ↦ (XA ω, M k ω))) :=
        (integral_map (hXA.prodMk (hM k)) hfΦ_meas.aestronglyMeasurable).symm
      rw [h1, hprod, integral_prod_symm _ hfΦ_int]
      rfl
    let c : ℝ := ∫ ω, f (fun j ↦ X k (Fin.castLE (hm_ge k) j) ω,
      fun j₁ j₂ ↦ A k (Fin.castLE (hm_ge k) j₁) (Fin.castLE (hm_ge k) j₂) ω) ∂(μ k)
    have hc_eq : ∀ idx : Fin r → Fin (m k), Function.Injective idx →
        ∫ p, f (Φ (p, idx)) ∂((μ k).map XA) = c := by
      intro idx hidx
      have hproj_idx : Measurable (fun p : (Fin (m k) → α) × (Fin (m k) → Fin (m k) → β) ↦
          Φ (p, idx)) := hΦ.comp measurable_prodMk_right
      rw [← integral_map hproj_idx.aemeasurable f.continuous.aestronglyMeasurable,
        AEMeasurable.map_map_of_aemeasurable hproj_idx.aemeasurable hXA]
      have hlaw :=
        (hexch k).map_comp_eq_of_injective (hX k) (hA k) hidx (Fin.castLE_injective (hm_ge k))
      change ∫ x, f x ∂((μ k).map (fun ω ↦ (fun j ↦ X k (idx j) ω,
        fun j₁ j₂ ↦ A k (idx j₁) (idx j₂) ω))) = c
      rw [hlaw, integral_map (hpref.forall_aemeasurable k) f.continuous.aestronglyMeasurable]
    let g : (Fin r → Fin (m k)) → ℝ := fun idx ↦ ∫ p, f (Φ (p, idx)) ∂((μ k).map XA)
    have hg_bound : ∀ idx, |g idx| ≤ ‖f‖ := fun idx ↦ by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const ‖f‖) (ae_of_all _ fun p ↦ f.norm_coe_le_norm _)).trans ?_
      simp [probReal_univ]
    have hc_bound : |c| ≤ ‖f‖ := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const ‖f‖) (ae_of_all _ fun ω ↦ f.norm_coe_le_norm _)).trans ?_
      simp [probReal_univ]
    have hg_int : Integrable g ((μ k).map (M k)) :=
      Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable ‖f‖
        (ae_of_all _ fun idx ↦ by simpa only [Real.norm_eq_abs] using hg_bound idx)
    have hS_meas : MeasurableSet {idx : Fin r → Fin (m k) | ¬ Function.Injective idx} :=
      (Set.toFinite _).measurableSet
    rw [hI_sample]
    change |∫ idx, g idx ∂((μ k).map (M k)) - c| ≤ 2 * ‖f‖ * ((r * r : ℝ) / (m k : ℝ))
    have hc_int : ∫ _ : Fin r → Fin (m k), c ∂((μ k).map (M k)) = c := by
      simp [probReal_univ]
    rw [← hc_int, ← integral_sub hg_int (integrable_const c), ← Real.norm_eq_abs]
    calc
      ‖∫ idx, (g idx - c) ∂((μ k).map (M k))‖
          ≤ ∫ idx, |g idx - c| ∂((μ k).map (M k)) := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun idx ↦ g idx - c)
      _ = ∫ idx in {idx | ¬ Function.Injective idx}, |g idx - c| ∂((μ k).map (M k)) +
            ∫ idx in {idx | ¬ Function.Injective idx}ᶜ, |g idx - c| ∂((μ k).map (M k)) :=
        (integral_add_compl hS_meas (hg_int.sub (integrable_const c)).norm).symm
      _ = ∫ idx in {idx | ¬ Function.Injective idx}, |g idx - c| ∂((μ k).map (M k)) := by
        have hzero :
            ∫ idx in {idx | ¬ Function.Injective idx}ᶜ, |g idx - c| ∂((μ k).map (M k)) = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun idx hidx ↦ ?_
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hidx
          simp [g, hc_eq idx hidx]
        rw [hzero, add_zero]
      _ ≤ ∫ _ in {idx | ¬ Function.Injective idx}, (2 * ‖f‖) ∂((μ k).map (M k)) := by
        refine setIntegral_mono_on (hg_int.sub (integrable_const c)).norm.integrableOn
          integrableOn_const hS_meas fun idx _ ↦ ?_
        linarith [abs_sub (g idx) c, hg_bound idx, hc_bound]
      _ = 2 * ‖f‖ * ((μ k).map (M k)).real {idx | ¬ Function.Injective idx} := by
        simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
          smul_eq_mul, mul_comm]
      _ = 2 * ‖f‖ * (μ k).real {ω | ¬ Function.Injective (M k ω)} := by
        congr 1
        rw [Measure.real, Measure.real, Measure.map_apply_of_aemeasurable (hM k) hS_meas]
        rfl
      _ ≤ 2 * ‖f‖ * ((r * r : ℝ) / (m k : ℝ)) := by
        gcongr
        exact measureReal_not_injective_le (hM k) (hM_law k)
  have hzero : Tendsto (fun k ↦ 2 * ‖f‖ * ((r * r : ℝ) / (m k : ℝ))) atTop (𝓝 0) := by
    have hm_real : Tendsto (fun k ↦ (m k : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hm_top
    have hdiv : Tendsto (fun k ↦ (r * r : ℝ) / (m k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hm_real
    simpa using hdiv.const_mul (2 * ‖f‖)
  have hsub : Tendsto (fun k ↦
      ∫ ω, f (fun j ↦ X k (Fin.castLE (hm_ge k) j) ω,
        fun j₁ j₂ ↦ A k (Fin.castLE (hm_ge k) j₁) (Fin.castLE (hm_ge k) j₂) ω) ∂(μ k) -
      2 * ‖f‖ * ((r * r : ℝ) / (m k : ℝ))) atTop (𝓝 (∫ ω', f (Z ω', ALim ω') ∂μ')) := by
    simpa using hf_pref.sub hzero
  have hadd : Tendsto (fun k ↦
      ∫ ω, f (fun j ↦ X k (Fin.castLE (hm_ge k) j) ω,
        fun j₁ j₂ ↦ A k (Fin.castLE (hm_ge k) j₁) (Fin.castLE (hm_ge k) j₂) ω) ∂(μ k) +
      2 * ‖f‖ * ((r * r : ℝ) / (m k : ℝ))) atTop (𝓝 (∫ ω', f (Z ω', ALim ω') ∂μ')) := by
    simpa using hf_pref.add hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsub hadd
    (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
  · linarith [(abs_sub_le_iff.mp (hdiff k)).2]
  · linarith [(abs_sub_le_iff.mp (hdiff k)).1]

end SamplingReplacement

/-! ### 3. Continuous Functional Dependence, Slutsky Metric Perturbation, and Conditional Slutsky -/

section ContinuousDependence

/-- A random variable `Y : Ω → β` depends continuously on `X : Ω → α` under `μ` if there exists a
measurable map `φ : α → β` that is `(μ.map X)`-almost everywhere continuous and satisfies
`Y =ᵐ[μ] φ ∘ X`. -/
def DependsContinuouslyOn {Ω α β : Type*} [MeasurableSpace Ω] [TopologicalSpace α]
    [MeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    (Y : Ω → β) (X : Ω → α) (μ : Measure Ω) : Prop :=
  ∃ φ : α → β, Measurable φ ∧ (∀ᵐ x ∂(μ.map X), ContinuousAt φ x) ∧ Y =ᵐ[μ] φ ∘ X

theorem dependsContinuouslyOn_def {Ω α β : Type*} [MeasurableSpace Ω] [TopologicalSpace α]
    [MeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    (Y : Ω → β) (X : Ω → α) (μ : Measure Ω) :
    DependsContinuouslyOn Y X μ =
      (∃ φ : α → β, Measurable φ ∧ (∀ᵐ x ∂(μ.map X), ContinuousAt φ x) ∧ Y =ᵐ[μ] φ ∘ X) :=
  propext Iff.rfl

theorem dependsContinuouslyOn_iff {Ω α β : Type*} [MeasurableSpace Ω] [TopologicalSpace α]
    [MeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    (Y : Ω → β) (X : Ω → α) (μ : Measure Ω) :
    DependsContinuouslyOn Y X μ ↔
      ∃ φ : α → β, Measurable φ ∧ (∀ᵐ x ∂(μ.map X), ContinuousAt φ x) ∧ Y =ᵐ[μ] φ ∘ X :=
  Iff.rfl

/-- Any constant random variable depends continuously on any random variable `X`. -/
@[simp]
theorem dependsContinuouslyOn_const {Ω α β : Type*} [MeasurableSpace Ω] [TopologicalSpace α]
    [MeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    (c : β) (X : Ω → α) (μ : Measure Ω) :
    DependsContinuouslyOn (fun _ ↦ c) X μ :=
  ⟨fun _ ↦ c, measurable_const, ae_of_all _ fun _ ↦ continuousAt_const, EventuallyEq.rfl⟩

/-- If `g : α → β` is continuous and measurable, then `g ∘ X` depends continuously on `X`. -/
theorem dependsContinuouslyOn_of_continuous {Ω α β : Type*} [MeasurableSpace Ω]
    [TopologicalSpace α] [MeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    {g : α → β} (hg : Continuous g) (hgm : Measurable g) (X : Ω → α) (μ : Measure Ω) :
    DependsContinuouslyOn (g ∘ X) X μ :=
  ⟨g, hgm, ae_of_all _ fun _ ↦ hg.continuousAt, EventuallyEq.rfl⟩

/-- Continuous dependence is transitive: if `Z` depends continuously on `Y` and `Y` depends
continuously on `X`, then `Z` depends continuously on `X`. -/
theorem DependsContinuouslyOn.trans {Ω α β γ : Type*} [MeasurableSpace Ω]
    [TopologicalSpace α] [MeasurableSpace α] [TopologicalSpace β] [MeasurableSpace β]
    [TopologicalSpace γ] [MeasurableSpace γ] [PseudoMetrizableSpace γ] [OpensMeasurableSpace β]
    {Z : Ω → γ} {Y : Ω → β} {X : Ω → α} {μ : Measure Ω}
    (hX : AEMeasurable X μ)
    (hZY : DependsContinuouslyOn Z Y μ) (hYX : DependsContinuouslyOn Y X μ) :
    DependsContinuouslyOn Z X μ := by
  obtain ⟨ψ, hψm, hψc, hZ_eq⟩ := hZY
  obtain ⟨φ, hφm, hφc, hY_eq⟩ := hYX
  refine ⟨ψ ∘ φ, hψm.comp hφm, ?_, ?_⟩
  · have hmap : μ.map Y = (μ.map X).map φ := by
      rw [Measure.map_congr hY_eq, AEMeasurable.map_map_of_aemeasurable hφm.aemeasurable hX]
    rw [hmap] at hψc
    have hψc' : ∀ᵐ x ∂(μ.map X), ContinuousAt ψ (φ x) :=
      (ae_map_iff hφm.aemeasurable (IsGδ.setOfPred_continuousAt ψ).measurableSet).mp hψc
    filter_upwards [hφc, hψc'] with x hxφ hxψ
    exact hxψ.comp hxφ
  · filter_upwards [hZ_eq, hY_eq] with ω hZω hYω
    simp only [Function.comp_apply, hZω, hYω]

/-- **Slutsky Metric Perturbation Lemma**: on a second-countable pseudometric space `E` with
measurable open sets, if `U_n` converges in distribution to `U` along a countably generated filter
`l`, each `V_n` is `(μ n)`-almost everywhere measurable, and
`(μ n) {ω | ε ≤ dist (U_n n ω) (V_n n ω)} → 0` for every `ε > 0`, then `V_n →ᵈ U`. -/
theorem tendstoInDistribution_of_dist_tendsto_zero
    {ι E Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} [l.IsCountablyGenerated]
    {Un Vn : (i : ι) → Ω i → E} {U : Ω' → E}
    (hU : TendstoInDistribution Un l U μ μ')
    (hV : ∀ i, AEMeasurable (Vn i) (μ i))
    (hdist : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (μ i) {ω | ε ≤ dist (Un i ω) (Vn i ω)}) l (𝓝 0)) :
    TendstoInDistribution Vn l U μ μ' := by
  by_cases hE : IsEmpty E
  · exact tendstoInDistribution_of_isEmpty
  · have : Nonempty E := not_isEmpty_iff.mp hE
    obtain ⟨x₀⟩ := this
    have hUn : ∀ i, AEMeasurable (Un i) (μ i) := hU.forall_aemeasurable
    refine ⟨hV, hU.aemeasurable_limit, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
    rintro F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
    have hF_cont : Continuous F := hF_lip.continuous
    rcases eq_zero_or_pos L with rfl | hL
    · obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x, F x = c :=
        ⟨F x₀, fun x ↦ dist_le_zero.mp (by simpa using hF_lip.dist_le_mul x x₀)⟩
      simp_rw [Measure.coe_toProbabilityMeasure, funext hc, integral_const, probReal_univ, one_smul]
      exact tendsto_const_nhds
    · have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
      have hUZ_int : Tendsto (fun i ↦ ∫ x, F x ∂((μ i).map (Un i))) l
          (𝓝 (∫ x, F x ∂(μ'.map U))) := by
        simpa only [Measure.coe_toProbabilityMeasure] using
          (tendsto_iff_forall_lipschitz_integral_tendsto.mp hU.tendsto) F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
      rw [Metric.tendsto_nhds]
      intro ε hε
      let δ : ℝ := ε / (2 * (L : ℝ))
      have hδ_pos : 0 < δ := by positivity
      have hdist_real : Tendsto (fun i ↦ (μ i).real {ω | δ ≤ dist (Un i ω) (Vn i ω)}) l (𝓝 0) := by
        simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hdist δ hδ_pos)
      have h_le (i : ι) :
          |∫ x, F x ∂((μ i).map (Vn i)) - ∫ x, F x ∂(μ'.map U)| ≤
            ε / 2 + M * (μ i).real {ω | δ ≤ dist (Un i ω) (Vn i ω)} +
              |∫ x, F x ∂((μ i).map (Un i)) - ∫ x, F x ∂(μ'.map U)| := by
        refine (abs_sub_le (∫ x, F x ∂((μ i).map (Vn i))) (∫ x, F x ∂((μ i).map (Un i)))
          (∫ x, F x ∂(μ'.map U))).trans (add_le_add ?_ le_rfl)
        have h_int {W : Ω i → E} (hW : AEMeasurable W (μ i)) :
            Integrable (fun ω ↦ F (W ω)) (μ i) :=
          Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hW).aestronglyMeasurable
            (‖F x₀‖ + M) (ae_of_all _ fun ω ↦ by
              simp only [Real.norm_eq_abs]
              linarith [Real.dist_eq (F (W ω)) (F x₀) ▸ hF_bdd (W ω) x₀,
                abs_sub_abs_le_abs_sub (F (W ω)) (F x₀)])
        have h_int_diff : Integrable (fun ω ↦ |F (Vn i ω) - F (Un i ω)|) (μ i) :=
          ((h_int (hV i)).sub (h_int (hUn i))).norm
        have hS_meas : NullMeasurableSet {ω | dist (Un i ω) (Vn i ω) < δ} (μ i) :=
          nullMeasurableSet_lt
            (continuous_dist.measurable.comp_aemeasurable ((hUn i).prodMk (hV i)))
            aemeasurable_const
        rw [integral_map (hV i) hF_cont.aestronglyMeasurable,
          integral_map (hUn i) hF_cont.aestronglyMeasurable,
          ← integral_sub (h_int (hV i)) (h_int (hUn i)), ← Real.norm_eq_abs]
        calc
          ‖∫ ω, F (Vn i ω) - F (Un i ω) ∂(μ i)‖
              ≤ ∫ ω, |F (Vn i ω) - F (Un i ω)| ∂(μ i) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω ↦ F (Vn i ω) - F (Un i ω))
          _ = (∫ ω in {ω | dist (Un i ω) (Vn i ω) < δ}, |F (Vn i ω) - F (Un i ω)| ∂(μ i)) +
                ∫ ω in {ω | δ ≤ dist (Un i ω) (Vn i ω)}, |F (Vn i ω) - F (Un i ω)| ∂(μ i) := by
            rw [show {ω | δ ≤ dist (Un i ω) (Vn i ω)} = {ω | dist (Un i ω) (Vn i ω) < δ}ᶜ by
              ext ω; simp [not_lt]]
            exact (integral_add_compl₀ hS_meas h_int_diff).symm
          _ ≤ (∫ _ in {ω | dist (Un i ω) (Vn i ω) < δ}, (ε / 2) ∂(μ i)) +
                ∫ _ in {ω | δ ≤ dist (Un i ω) (Vn i ω)}, M ∂(μ i) :=
            add_le_add
              (setIntegral_mono_on₀ h_int_diff.integrableOn integrableOn_const hS_meas fun ω hω ↦
                (Real.dist_eq (F (Vn i ω)) (F (Un i ω)) ▸
                  (dist_comm (Un i ω) (Vn i ω) ▸ hF_lip.dist_le_mul (Vn i ω) (Un i ω))).trans
                  ((mul_le_mul_of_nonneg_left (le_of_lt hω) hL_pos.le).trans_eq
                    (by dsimp [δ]; field_simp [hL_pos.ne'])))
              (setIntegral_mono h_int_diff.integrableOn integrableOn_const fun ω ↦ by
                simpa only [Real.dist_eq] using hF_bdd (Vn i ω) (Un i ω))
          _ = (ε / 2) * (μ i).real {ω | dist (Un i ω) (Vn i ω) < δ} +
                M * (μ i).real {ω | δ ≤ dist (Un i ω) (Vn i ω)} := by
            simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
              Set.univ_inter, smul_eq_mul]
            ring
          _ ≤ ε / 2 + M * (μ i).real {ω | δ ≤ dist (Un i ω) (Vn i ω)} := by
            nlinarith [measureReal_le_one (μ := μ i) (s := {ω | dist (Un i ω) (Vn i ω) < δ})]
      have h_rem : Tendsto (fun i ↦ M * (μ i).real {ω | δ ≤ dist (Un i ω) (Vn i ω)} +
          |∫ x, F x ∂((μ i).map (Un i)) - ∫ x, F x ∂(μ'.map U)|) l (𝓝 0) := by
        simpa using (hdist_real.const_mul M).add (tendsto_iff_norm_sub_tendsto_zero.mp hUZ_int)
      filter_upwards [h_rem.eventually (gt_mem_nhds (half_pos hε))] with i hi
      simp only [Real.dist_eq, Measure.coe_toProbabilityMeasure]
      linarith [h_le i]

/-- Helper: countable-product tightness from coordinatewise tightness on Hausdorff spaces. -/
private lemma isTightMeasureSet_pi_countable {κ : Type*} [Countable κ] {E : κ → Type*}
    [∀ k, TopologicalSpace (E k)] [∀ k, T2Space (E k)]
    [∀ k, MeasurableSpace (E k)] [∀ k, OpensMeasurableSpace (E k)]
    {S : Set (Measure (∀ k, E k))}
    (hS : ∀ k, IsTightMeasureSet ((fun ν : Measure (∀ k, E k) ↦ ν.map (Function.eval k)) '' S)) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' κ
  choose K hK_comp hK_le using fun k : κ ↦
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (hS k)
      (δ k : ℝ≥0∞) (ENNReal.coe_pos.2 (hδpos k))
  refine ⟨Set.univ.pi K, isCompact_univ_pi hK_comp, fun ν hν ↦ ?_⟩
  have hsub : (Set.univ.pi K)ᶜ ⊆ ⋃ k : κ, (Function.eval k) ⁻¹' (K k)ᶜ := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hx
    obtain ⟨k, hk⟩ := hx
    exact Set.mem_iUnion.2 ⟨k, hk⟩
  calc
    ν (Set.univ.pi K)ᶜ ≤ ν (⋃ k : κ, (Function.eval k) ⁻¹' (K k)ᶜ) := measure_mono hsub
    _ ≤ ∑' k : κ, ν ((Function.eval k) ⁻¹' (K k)ᶜ) := measure_iUnion_le _
    _ = ∑' k : κ, (ν.map (Function.eval k)) (K k)ᶜ :=
      tsum_congr fun k ↦
        (Measure.map_apply (measurable_pi_apply k) (hK_comp k).isClosed.measurableSet.compl).symm
    _ ≤ ∑' k : κ, (δ k : ℝ≥0∞) := tsum_le_tsum fun k ↦ hK_le k _ ⟨ν, hν, rfl⟩
    _ ≤ ε := hδsum.le

/-- **Conditional Slutsky Lemma**: for a countable (in particular finite) index type `κ` and Polish
Borel spaces `α k`, `β k`, if each marginal pair `(X_n k, Y_n k)` converges in distribution to
`(X k, Y k)`, the joint tuple `X_n` converges in distribution to `X`, and each `Y k` depends
continuously on `X k`, then the full joint tuple `k ↦ (X_n k, Y_n k)` converges in distribution to
`k ↦ (X k, Y k)`. -/
theorem tendstoInDistribution_of_dependsContinuouslyOn
    {κ : Type*} [Countable κ] {α β : κ → Type*}
    [∀ k, TopologicalSpace (α k)] [∀ k, PolishSpace (α k)]
    [∀ k, MeasurableSpace (α k)] [∀ k, BorelSpace (α k)]
    [∀ k, TopologicalSpace (β k)] [∀ k, PolishSpace (β k)]
    [∀ k, MeasurableSpace (β k)] [∀ k, BorelSpace (β k)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Xn : (n : ℕ) → (k : κ) → Ω n → α k} {Yn : (n : ℕ) → (k : κ) → Ω n → β k}
    {X : (k : κ) → Ω' → α k} {Y : (k : κ) → Ω' → β k}
    (hpair : ∀ k, TendstoInDistribution (fun n ω ↦ (Xn n k ω, Yn n k ω)) atTop
      (fun ω' ↦ (X k ω', Y k ω')) μ μ')
    (hX : TendstoInDistribution (fun n ω k ↦ Xn n k ω) atTop (fun ω' k ↦ X k ω') μ μ')
    (hdep : ∀ k, DependsContinuouslyOn (Y k) (X k) μ') :
    TendstoInDistribution (fun n ω k ↦ (Xn n k ω, Yn n k ω)) atTop
      (fun ω' k ↦ (X k ω', Y k ω')) μ μ' := by
  have hae_n : ∀ n, AEMeasurable (fun ω k ↦ (Xn n k ω, Yn n k ω)) (μ n) := fun n ↦
    AEMeasurable.of_eval fun k ↦ (hpair k).forall_aemeasurable n
  have hae_lim : AEMeasurable (fun ω' k ↦ (X k ω', Y k ω')) μ' :=
    AEMeasurable.of_eval fun k ↦ (hpair k).aemeasurable_limit
  choose φ hφm _ hYeq using hdep
  have hTight : IsTightMeasureSet (Set.range fun n ↦
      (μ n).map (fun ω k ↦ (Xn n k ω, Yn n k ω))) := by
    refine isTightMeasureSet_pi_countable fun k ↦ ?_
    have hk_tight := TauCeti.isTightMeasureSet_range_of_tendsto (hpair k).tendsto
    refine hk_tight.subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n, ?_⟩
    change (μ n).map (fun ω ↦ (Xn n k ω, Yn n k ω)) =
      ((μ n).map (fun ω k ↦ (Xn n k ω, Yn n k ω))).map (Function.eval k)
    exact (AEMeasurable.map_map_of_aemeasurable
      (measurable_pi_apply k).aemeasurable (hae_n n)).symm
  refine tendstoInDistribution_of_isTightMeasureSet_of_subseq hae_n hae_lim hTight ?_
  intro ψ ν hψ hν
  let projX : (∀ k, α k × β k) → (∀ k, α k) := fun p k ↦ (p k).1
  have hprojX_cont : Continuous projX :=
    continuous_pi fun k ↦ continuous_fst.comp (continuous_apply k)
  have hν_X : (ν : Measure (∀ k, α k × β k)).map projX = μ'.map (fun ω' k ↦ X k ω') := by
    have h1 : Tendsto (fun j ↦ ((μ (ψ j)).map (fun ω k ↦ Xn (ψ j) k ω)).toProbabilityMeasure)
        atTop (𝓝 (ν.map projX)) := by
      have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hprojX_cont
      refine hmap.congr fun j ↦ ProbabilityMeasure.toMeasure_injective ?_
      simpa [projX, Function.comp_def] using
        AEMeasurable.map_map_of_aemeasurable hprojX_cont.measurable.aemeasurable (hae_n (ψ j))
    have h2 := hX.tendsto.comp hψ.tendsto_atTop
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h1 h2)
  have hν_k : ∀ k, (ν : Measure (∀ k, α k × β k)).map (Function.eval k) =
      μ'.map (fun ω' ↦ (X k ω', Y k ω')) := by
    intro k
    have h1 : Tendsto
        (fun j ↦ ((μ (ψ j)).map (fun ω ↦ (Xn (ψ j) k ω, Yn (ψ j) k ω))).toProbabilityMeasure)
        atTop (𝓝 (ν.map (Function.eval k))) := by
      have hmap :=
        ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν (continuous_apply k)
      refine hmap.congr fun j ↦ ProbabilityMeasure.toMeasure_injective ?_
      simpa [Function.comp_def] using
        AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply k).aemeasurable (hae_n (ψ j))
    have h2 := (hpair k).tendsto.comp hψ.tendsto_atTop
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique h1 h2)
  have hν_ae : ∀ᵐ p ∂(ν : Measure (∀ k, α k × β k)), ∀ k, (p k).2 = φ k (p k).1 := by
    rw [ae_all_iff]
    intro k
    have hgraph_meas : MeasurableSet {q : α k × β k | q.2 = φ k q.1} := by
      have hsub : {q : α k × β k | q.2 = φ k q.1} =
          (fun q : α k × β k ↦ (q.2, φ k q.1)) ⁻¹' Set.diagonal (β k) := rfl
      rw [hsub]
      exact (measurable_snd.prodMk ((hφm k).comp measurable_fst)) isClosed_diagonal.measurableSet
    have hμ'_ae : ∀ᵐ q ∂(μ'.map (fun ω' ↦ (X k ω', Y k ω'))), q.2 = φ k q.1 :=
      (ae_map_iff (hpair k).aemeasurable_limit hgraph_meas).mpr (hYeq k)
    rw [← hν_k k] at hμ'_ae
    exact (ae_map_iff (measurable_pi_apply k).aemeasurable hgraph_meas).mp hμ'_ae
  let lift : (∀ k, α k) → (∀ k, α k × β k) := fun x k ↦ (x k, φ k (x k))
  have hlift_meas : Measurable lift :=
    Measurable.of_eval fun k ↦
      (measurable_pi_apply k).prodMk ((hφm k).comp (measurable_pi_apply k))
  have hν_eq :
      (ν : Measure (∀ k, α k × β k)) = ((ν : Measure (∀ k, α k × β k)).map projX).map lift := by
    rw [Measure.map_map hlift_meas hprojX_cont.measurable]
    have hae_id : (lift ∘ projX) =ᵐ[(ν : Measure (∀ k, α k × β k))] id := by
      filter_upwards [hν_ae] with p hp
      funext k
      exact Prod.ext rfl (hp k).symm
    rw [Measure.map_congr hae_id, Measure.map_id]
  rw [hν_eq, hν_X,
    AEMeasurable.map_map_of_aemeasurable hlift_meas.aemeasurable hX.aemeasurable_limit]
  refine Measure.map_congr ?_
  have hall : ∀ᵐ ω' ∂μ', ∀ k, Y k ω' = φ k (X k ω') := ae_all_iff.mpr hYeq
  filter_upwards [hall] with ω' hω'
  funext k
  exact Prod.ext rfl (hω' k).symm

end ContinuousDependence

/-! ### 4. Discrete Conditional Kernel Weak Convergence -/

section DiscreteConditionalKernel

/-- **Discrete conditional kernel weak convergence (integral-identity form)**: if `X_n →ᵈ X` in a
Borel space `α` with outer approximation of closed sets, `B_n` and `B` take values
in a finite discrete space `γ`, and for each `c : γ` the conditional probability
`P(B_n = c | X_n) = p c (X_n)` holds in integral form for a bounded measurable `(μ'.map X)`-a.e.
continuous function `p c : α → ℝ` (and similarly for `(X, B)`), then `(X_n, B_n) →ᵈ (X, B)`. -/
theorem tendstoInDistribution_prodMk_of_integral_indicator_eq
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {α γ : Type*} [TopologicalSpace α] [HasOuterApproxClosed α]
    [MeasurableSpace α] [BorelSpace α] [Finite γ] [TopologicalSpace γ] [DiscreteTopology γ]
    [MeasurableSpace γ] [BorelSpace γ]
    {Xn : (n : ℕ) → Ω n → α} {Bn : (n : ℕ) → Ω n → γ}
    {X : Ω' → α} {B : Ω' → γ}
    {p : γ → α → ℝ}
    (hX : TendstoInDistribution Xn atTop X μ μ')
    (hBn : ∀ n, AEMeasurable (Bn n) (μ n)) (hB : AEMeasurable B μ')
    (hp_meas : ∀ c, Measurable (p c))
    (hp_bdd : ∀ c, ∃ C : ℝ, ∀ x, |p c x| ≤ C)
    (hp_cont : ∀ c, ∀ᵐ x ∂(μ'.map X), ContinuousAt (p c) x)
    (hint_n : ∀ n c (h : α →ᵇ ℝ),
      ∫ ω, h (Xn n ω) * ({ω | Bn n ω = c}.indicator (1 : Ω n → ℝ) ω) ∂(μ n) =
        ∫ ω, h (Xn n ω) * p c (Xn n ω) ∂(μ n))
    (hint : ∀ c (h : α →ᵇ ℝ),
      ∫ ω', h (X ω') * ({ω' | B ω' = c}.indicator (1 : Ω' → ℝ) ω') ∂μ' =
        ∫ ω', h (X ω') * p c (X ω') ∂μ') :
    TendstoInDistribution (fun n ω ↦ (Xn n ω, Bn n ω)) atTop (fun ω' ↦ (X ω', B ω')) μ μ' := by
  classical
  cases nonempty_fintype γ
  have hprod_n : ∀ n, AEMeasurable (fun ω ↦ (Xn n ω, Bn n ω)) (μ n) := fun n ↦
    (hX.forall_aemeasurable n).prodMk (hBn n)
  have hprod_lim : AEMeasurable (fun ω' ↦ (X ω', B ω')) μ' :=
    hX.aemeasurable_limit.prodMk hB
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hprod_n hprod_lim]
  intro f
  let fc (c : γ) : α →ᵇ ℝ :=
    f.compContinuous ⟨fun x ↦ (x, c), continuous_prodMk.mpr ⟨continuous_id, continuous_const⟩⟩
  have hdecomp_n (n : ℕ) :
      ∫ ω, f (Xn n ω, Bn n ω) ∂(μ n) =
        ∑ c : γ, ∫ ω, fc c (Xn n ω) * p c (Xn n ω) ∂(μ n) := by
    have hpt : (fun ω ↦ f (Xn n ω, Bn n ω)) =
        fun ω ↦ ∑ c : γ, fc c (Xn n ω) * ({ω | Bn n ω = c}.indicator (1 : Ω n → ℝ) ω) := by
      funext ω
      simp [fc, Set.indicator_apply]
    rw [hpt, integral_finsetSum]
    · refine Finset.sum_congr rfl fun c _ ↦ hint_n n c (fc c)
    · intro c _
      have hmeas_ind : AEMeasurable ({ω | Bn n ω = c}.indicator (1 : Ω n → ℝ)) (μ n) := by
        have hEq : ({ω | Bn n ω = c}.indicator (1 : Ω n → ℝ)) =
            (fun b : γ ↦ if b = c then (1 : ℝ) else 0) ∘ Bn n := by
          funext ω; simp [Set.indicator_apply]
        rw [hEq]
        exact (measurable_of_countable _).comp_aemeasurable (hBn n)
      refine Integrable.of_bound
        (((fc c).continuous.measurable.comp_aemeasurable (hX.forall_aemeasurable n)).mul
          hmeas_ind).aestronglyMeasurable ‖fc c‖ (ae_of_all _ fun ω ↦ ?_)
      by_cases hω : Bn n ω = c
      · have hval : ({ω | Bn n ω = c}.indicator (1 : Ω n → ℝ) ω) = 1 :=
          Set.indicator_of_mem hω _
        rw [hval, mul_one]
        exact (fc c).norm_coe_le_norm (Xn n ω)
      · have hval : ({ω | Bn n ω = c}.indicator (1 : Ω n → ℝ) ω) = 0 :=
          Set.indicator_of_notMem hω _
        rw [hval, mul_zero, norm_zero]
        exact norm_nonneg _
  have hdecomp_lim :
      ∫ ω', f (X ω', B ω') ∂μ' =
        ∑ c : γ, ∫ ω', fc c (X ω') * p c (X ω') ∂μ' := by
    have hpt : (fun ω' ↦ f (X ω', B ω')) =
        fun ω' ↦ ∑ c : γ, fc c (X ω') * ({ω' | B ω' = c}.indicator (1 : Ω' → ℝ) ω') := by
      funext ω'
      simp [fc, Set.indicator_apply]
    rw [hpt, integral_finsetSum]
    · refine Finset.sum_congr rfl fun c _ ↦ hint c (fc c)
    · intro c _
      have hmeas_ind : AEMeasurable ({ω' | B ω' = c}.indicator (1 : Ω' → ℝ)) μ' := by
        have hEq : ({ω' | B ω' = c}.indicator (1 : Ω' → ℝ)) =
            (fun b : γ ↦ if b = c then (1 : ℝ) else 0) ∘ B := by
          funext ω'; simp [Set.indicator_apply]
        rw [hEq]
        exact (measurable_of_countable _).comp_aemeasurable hB
      refine Integrable.of_bound
        (((fc c).continuous.measurable.comp_aemeasurable hX.aemeasurable_limit).mul
          hmeas_ind).aestronglyMeasurable ‖fc c‖ (ae_of_all _ fun ω' ↦ ?_)
      by_cases hω' : B ω' = c
      · have hval : ({ω' | B ω' = c}.indicator (1 : Ω' → ℝ) ω') = 1 :=
          Set.indicator_of_mem hω' _
        rw [hval, mul_one]
        exact (fc c).norm_coe_le_norm (X ω')
      · have hval : ({ω' | B ω' = c}.indicator (1 : Ω' → ℝ) ω') = 0 :=
          Set.indicator_of_notMem hω' _
        rw [hval, mul_zero, norm_zero]
        exact norm_nonneg _
  simp_rw [hdecomp_n, hdecomp_lim]
  refine tendsto_finsetSum Finset.univ fun c _ ↦ ?_
  obtain ⟨Cp, hCp⟩ := hp_bdd c
  let M : ℝ := ‖fc c‖ * max Cp 0
  have hM_nonneg : 0 ≤ M := by positivity
  let g : α → ℝ := fun x ↦ fc c x * p c x
  have hg_meas : Measurable g := (fc c).continuous.measurable.mul (hp_meas c)
  have hg_cont : ∀ᵐ x ∂(μ'.map X), ContinuousAt g x := by
    filter_upwards [hp_cont c] with x hx
    exact (fc c).continuous.continuousAt.mul hx
  have hg_bound : ∀ x, |g x| ≤ M := fun x ↦ by
    have h1 : |fc c x| ≤ ‖fc c‖ := by
      simpa [Real.norm_eq_abs] using (fc c).norm_coe_le_norm x
    have h2 : |p c x| ≤ max Cp 0 := (hCp x).trans (le_max_left _ _)
    calc
      |g x| = |fc c x| * |p c x| := abs_mul _ _
      _ ≤ ‖fc c‖ * max Cp 0 := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  have hg_dist : TendstoInDistribution (fun n ↦ g ∘ Xn n) atTop (g ∘ X) μ μ' :=
    hX.comp_of_ae_continuousAt (fun _ ↦ hg_meas.aemeasurable) hg_cont
  let clampMap : C(ℝ, ℝ) :=
    ⟨fun t ↦ max (-M) (min M t), continuous_const.max (continuous_const.min continuous_id)⟩
  let clamp : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound clampMap (2 * M) fun s t ↦ by
    change dist (max (-M) (min M s)) (max (-M) (min M t)) ≤ 2 * M
    rw [Real.dist_eq, abs_le]
    have hs : -M ≤ max (-M) (min M s) ∧ max (-M) (min M s) ≤ M :=
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have ht : -M ≤ max (-M) (min M t) ∧ max (-M) (min M t) ≤ M :=
      ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    constructor <;> linarith
  have hclamp_eq : ∀ x, clamp (g x) = g x := fun x ↦ by
    have hgx := abs_le.mp (hg_bound x)
    change max (-M) (min M (g x)) = g x
    rw [min_eq_right hgx.2, max_eq_right hgx.1]
  have hlim :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hg_dist.forall_aemeasurable hg_dist.aemeasurable_limit).mp hg_dist clamp
  simpa only [Function.comp_def, hclamp_eq, g] using hlim

/-- Helper factoring the conditional expectation of a joint discrete indicator against an
observable `h ∘ U` under conditional independence given `W`. -/
private lemma integral_mul_indicator_eq_prod_of_iCondIndepFun
    {ι : Type*} [Fintype ι] {Ξ ζ : Type*} [MeasurableSpace Ξ] [StandardBorelSpace Ξ]
    [MeasurableSpace ζ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {W : Ξ → ζ} (hW : Measurable W)
    {α γ : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ξ → α} {V : ι → Ξ → γ} {p : ι → γ → α → ℝ}
    (hU : MeasurableSpace.comap U inferInstance ≤ MeasurableSpace.comap W inferInstance)
    (hV : ∀ i, Measurable (V i))
    (hind : iCondIndepFun (MeasurableSpace.comap W inferInstance) hW.comap_le V ν)
    (hcondV : ∀ i c,
      ν[{ξ | V i ξ = c}.indicator (1 : Ξ → ℝ) |
        MeasurableSpace.comap W inferInstance] =ᵐ[ν] p i c ∘ U)
    (b : ι → γ) (h : α →ᵇ ℝ) :
    ∫ ξ, h (U ξ) * ({ξ | (fun i ↦ V i ξ) = b}.indicator (1 : Ξ → ℝ) ξ) ∂ν =
      ∫ ξ, h (U ξ) * (∏ i : ι, p i (b i) (U ξ)) ∂ν := by
  have hset_eq : {ξ | (fun i ↦ V i ξ) = b} = ⋂ i ∈ (Finset.univ : Finset ι), V i ⁻¹' {b i} := by
    ext ξ
    simp [funext_iff]
  have hind_eq := (iCondIndepFun_iff_condExp_inter_preimage_eq_mul (fun _ ↦ inferInstance)
    V hV).mp hind Finset.univ (sets := fun i ↦ ({b i} : Set γ))
    (fun i _ ↦ measurableSet_singleton (b i))
  have hprod_ae :
      ν[{ξ | (fun i ↦ V i ξ) = b}.indicator (1 : Ξ → ℝ) |
        MeasurableSpace.comap W inferInstance] =ᵐ[ν]
        fun ξ ↦ ∏ i : ι, p i (b i) (U ξ) := by
    rw [hset_eq]
    refine hind_eq.trans ?_
    have h1eq : ∀ i : ι, (V i ⁻¹' {b i}).indicator (fun _ : Ξ ↦ (1 : ℝ)) =
        ({ξ | V i ξ = b i}).indicator (1 : Ξ → ℝ) := fun _ ↦ rfl
    have hall : ∀ᵐ ξ ∂ν, ∀ i : ι,
        (ν[({ξ | V i ξ = b i}).indicator (1 : Ξ → ℝ) |
          MeasurableSpace.comap W inferInstance]) ξ = p i (b i) (U ξ) :=
      ae_all_iff.mpr fun i ↦ hcondV i (b i)
    filter_upwards [hall] with ξ hξ
    simp only [Finset.prod_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (ν[(V i ⁻¹' {b i}).indicator (fun _ ↦ (1 : ℝ)) |
      MeasurableSpace.comap W inferInstance]) ξ = p i (b i) (U ξ)
    rw [h1eq i]
    exact hξ i
  have hmeas_set : MeasurableSet {ξ | (fun i ↦ V i ξ) = b} := by
    rw [hset_eq]
    exact Finset.measurableSet_biInter _ fun i _ ↦ hV i (measurableSet_singleton (b i))
  have hind_int : Integrable ({ξ | (fun i ↦ V i ξ) = b}.indicator (1 : Ξ → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator hmeas_set
  have hU_W : Measurable[MeasurableSpace.comap W inferInstance] U :=
    measurable_iff_comap_le.mpr hU
  have hU_m : Measurable U := hU_W.mono hW.comap_le le_rfl
  have hhU_sm : StronglyMeasurable[MeasurableSpace.comap W inferInstance] (h ∘ U) :=
    h.continuous.stronglyMeasurable.comp_measurable hU_W
  have hhU_int : Integrable (fun ξ ↦ h (U ξ) * ({ξ | (fun i ↦ V i ξ) = b}.indicator 1 ξ)) ν := by
    refine Integrable.of_bound
      ((h.continuous.measurable.comp hU_m).mul
        (measurable_const.indicator hmeas_set)).aestronglyMeasurable ‖h‖ (ae_of_all _ fun ξ ↦ ?_)
    by_cases hξ : (fun i ↦ V i ξ) = b
    · have hval : ({ξ | (fun i ↦ V i ξ) = b}.indicator (1 : Ξ → ℝ) ξ) = 1 :=
        Set.indicator_of_mem hξ _
      rw [hval, mul_one]
      exact h.norm_coe_le_norm (U ξ)
    · have hval : ({ξ | (fun i ↦ V i ξ) = b}.indicator (1 : Ξ → ℝ) ξ) = 0 :=
        Set.indicator_of_notMem hξ _
      rw [hval, mul_zero, norm_zero]
      exact norm_nonneg _
  have hpull := condExp_mul_of_stronglyMeasurable_left hhU_sm hhU_int hind_int
  calc
    ∫ ξ, h (U ξ) * ({ξ | (fun i ↦ V i ξ) = b}.indicator (1 : Ξ → ℝ) ξ) ∂ν
        = ∫ ξ, (ν[fun ξ ↦ h (U ξ) * ({ξ | (fun i ↦ V i ξ) = b}.indicator 1 ξ) |
            MeasurableSpace.comap W inferInstance]) ξ ∂ν :=
      (integral_condExp hW.comap_le).symm
    _ = ∫ ξ, h (U ξ) * (ν[{ξ | (fun i ↦ V i ξ) = b}.indicator (1 : Ξ → ℝ) |
          MeasurableSpace.comap W inferInstance]) ξ ∂ν :=
      integral_congr_ae hpull
    _ = ∫ ξ, h (U ξ) * (∏ i : ι, p i (b i) (U ξ)) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [hprod_ae] with ξ hξ
      rw [hξ]

/-- **Conditional-independence product discrete kernel weak convergence**: if `{B_n i}_{i : ι}` are
conditionally independent given `W_n` (where `σ(X_n) ≤ σ(W_n)`) with conditional probabilities
`μ_n[1_{B_n i = c} | σ(W_n)] =ᵐ p i c ∘ X_n` (and similarly for `(X, B)` given `W`), where each
`p i c` is measurable, bounded, and `(μ'.map X)`-a.e. continuous, then `(X_n, B_n) →ᵈ (X, B)`. -/
theorem tendstoInDistribution_prodMk_of_iCondIndepFun
    {ι : Type*} [Finite ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, StandardBorelSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {Ω' : Type*} [MeasurableSpace Ω'] [StandardBorelSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {α γ : Type*} [TopologicalSpace α] [HasOuterApproxClosed α]
    [MeasurableSpace α] [BorelSpace α] [Finite γ] [TopologicalSpace γ] [DiscreteTopology γ]
    [MeasurableSpace γ] [BorelSpace γ]
    {ζ : ℕ → Type*} [∀ n, MeasurableSpace (ζ n)] {Wn : (n : ℕ) → Ω n → ζ n}
    (hWn : ∀ n, Measurable (Wn n))
    {ζ' : Type*} [MeasurableSpace ζ'] {W : Ω' → ζ'} (hW : Measurable W)
    {Xn : (n : ℕ) → Ω n → α} {Bn : (n : ℕ) → ι → Ω n → γ}
    {X : Ω' → α} {B : ι → Ω' → γ}
    {p : ι → γ → α → ℝ}
    (hX : TendstoInDistribution Xn atTop X μ μ')
    (hXn_W : ∀ n, MeasurableSpace.comap (Xn n) inferInstance ≤
      MeasurableSpace.comap (Wn n) inferInstance)
    (hX_W : MeasurableSpace.comap X inferInstance ≤ MeasurableSpace.comap W inferInstance)
    (hBn : ∀ n i, Measurable (Bn n i)) (hB : ∀ i, Measurable (B i))
    (hindep_n : ∀ n, iCondIndepFun (MeasurableSpace.comap (Wn n) inferInstance)
      (hWn n).comap_le (fun i ↦ Bn n i) (μ n))
    (hindep : iCondIndepFun (MeasurableSpace.comap W inferInstance) hW.comap_le B μ')
    (hp_meas : ∀ i c, Measurable (p i c))
    (hp_bdd : ∀ i c, ∃ C : ℝ, ∀ x, |p i c x| ≤ C)
    (hp_cont : ∀ i c, ∀ᵐ x ∂(μ'.map X), ContinuousAt (p i c) x)
    (hcond_n : ∀ n i c,
      (μ n)[{ω | Bn n i ω = c}.indicator (1 : Ω n → ℝ) |
        MeasurableSpace.comap (Wn n) inferInstance] =ᵐ[μ n] p i c ∘ Xn n)
    (hcond : ∀ i c,
      μ'[{ω' | B i ω' = c}.indicator (1 : Ω' → ℝ) |
        MeasurableSpace.comap W inferInstance] =ᵐ[μ'] p i c ∘ X) :
    TendstoInDistribution (fun n ω ↦ (Xn n ω, fun i ↦ Bn n i ω)) atTop
      (fun ω' ↦ (X ω', fun i ↦ B i ω')) μ μ' := by
  classical
  cases nonempty_fintype ι
  refine tendstoInDistribution_prodMk_of_integral_indicator_eq hX
    (fun n ↦ (Measurable.of_eval (hBn n)).aemeasurable)
    (Measurable.of_eval hB).aemeasurable
    (p := fun b x ↦ ∏ i : ι, p i (b i) x)
    (fun b ↦ Finset.measurable_prod _ fun i _ ↦ hp_meas i (b i))
    (fun b ↦ by
      choose C hC using fun i ↦ hp_bdd i (b i)
      refine ⟨∏ i : ι, max (C i) 0, fun x ↦ ?_⟩
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _)
        (fun i _ ↦ (hC i x).trans (le_max_left _ _)))
    (fun b ↦ by
      have hall : ∀ᵐ x ∂(μ'.map X), ∀ i : ι, ContinuousAt (p i (b i)) x :=
        ae_all_iff.mpr fun i ↦ hp_cont i (b i)
      filter_upwards [hall] with x hx
      exact tendsto_finsetProd Finset.univ fun i _ ↦ hx i)
    (fun n b h ↦ integral_mul_indicator_eq_prod_of_iCondIndepFun
      (hWn n) (hXn_W n) (hBn n) (hindep_n n) (hcond_n n) b h)
    (fun b h ↦ integral_mul_indicator_eq_prod_of_iCondIndepFun
      hW hX_W hB hindep hcond b h)

end DiscreteConditionalKernel

end PaperLib.ProbabilityTheory
