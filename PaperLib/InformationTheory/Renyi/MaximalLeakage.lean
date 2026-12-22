module

public import PaperLib.InformationTheory.Renyi.DataProcessing
public import PaperLib.InformationTheory.Renyi.MutualInformation
public import Mathlib.Probability.Kernel.Posterior

import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Maximal Leakage, Conditional Maximal Leakage, and Chain Rules

This module defines maximal leakage $\mathcal{L}(X \to Y) = I_\infty(\mu, \kappa)$ on general
measurable spaces as extended-order Sibson mutual information at $\alpha = \infty$, establishes its
order-comparison, independence, data-processing, pre-composition, and reference-density evaluation
theorems, develops conditional maximal leakage $\mathcal{L}(X \to Y \mid Z)$ and its operational
maximum-a-posteriori guessing characterization on finite alphabets, and proves the two-variable and
$n$-variable chain rules together with the Markov conditioning reduction.

## Main declarations

* `InformationTheory.maximalLeakage`, `InformationTheory.maximalLeakage_def`,
  `InformationTheory.maximalLeakage_const`,
  `InformationTheory.sibsonMutualInfo_le_maximalLeakage`,
  `InformationTheory.klDiv_le_maximalLeakage`, `InformationTheory.maximalLeakage_eq_zero_iff`:
  maximal leakage $\mathcal{L}(X \to Y) = I_\infty(\mu, \kappa)$ and its basic properties.
* `InformationTheory.maximalLeakage_map_le`, `InformationTheory.maximalLeakage_comp_le`,
  `InformationTheory.maximalLeakage_precomp_le`, `InformationTheory.maximalLeakage_comap_eq_map`:
  post-processing, pre-processing, and deterministic pullback invariance.
* `InformationTheory.maximalLeakage_le_of_hasDensity`,
  `InformationTheory.maximalLeakage_eq_of_hasDensity`: upper bound and exact evaluation for
  kernels admitting a reference density.
* `InformationTheory.condMaximalLeakageAt`, `InformationTheory.condMaximalLeakage`:
  pointwise and essential-supremum conditional maximal leakage.
* `InformationTheory.operationalMaximalLeakage`,
  `InformationTheory.maximalLeakage_eq_operationalMaximalLeakage`,
  `InformationTheory.operationalCondMaximalLeakage`,
  `InformationTheory.condMaximalLeakage_eq_operationalCondMaximalLeakage`: operational MAP-guessing
  ratio characterizations on finite discrete alphabets.
* `InformationTheory.maximalLeakage_compProd_le_of_kernel`,
  `InformationTheory.maximalLeakage_compProd_le`, `InformationTheory.trajKernel`,
  `InformationTheory.maximalLeakage_pi_le_of_kernel`,
  `InformationTheory.maximalLeakage_pi_le`, `InformationTheory.condMaximalLeakage_of_markov`:
  two-variable and $n$-variable chain rules and Markov conditioning reduction.

## References

* Ibrahim Issa, Amedeo Roberto Esposito, Michael Gastpar, *Generalization Error Bounds for
  Noisy, Iterative Algorithms via Maximal Leakage*, arXiv:2302.14518 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### Maximal leakage and basic properties -/

section MaximalLeakageBasic

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Maximal leakage** $\mathcal{L}(X \to Y) = I_\infty(\mu, \kappa)$ from an input distribution
$\mu$ on $X$ through a Markov kernel $\kappa$ to $Y$. -/
noncomputable def maximalLeakage (μ : Measure X) (κ : ProbabilityTheory.Kernel X Y) : ℝ≥0∞ :=
  sibsonMutualInfo ⊤ μ κ

/-- Definitional unfolding of `maximalLeakage` as Sibson mutual information of order $\infty$. -/
theorem maximalLeakage_def (μ : Measure X) (κ : ProbabilityTheory.Kernel X Y) :
    maximalLeakage μ κ = sibsonMutualInfo ⊤ μ κ :=
  (rfl)

/-- Maximal leakage vanishes for any constant probability kernel `Kernel.const X ν` and input
probability measure $\mu$. -/
@[simp, grind =]
theorem maximalLeakage_const (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    maximalLeakage μ (ProbabilityTheory.Kernel.const X ν) = 0 :=
  sibsonMutualInfo_const ⊤ μ ν

/-- Every candidate output probability measure $Q$ upper-bounds `maximalLeakage` via max-divergence
$D_\infty(\mu \otimes \kappa \Vert \mu \times Q)$. -/
theorem maximalLeakage_le_of_isProbabilityMeasure (μ : Measure X)
    (κ : ProbabilityTheory.Kernel X Y) (Q : Measure Y) [IsProbabilityMeasure Q] :
    maximalLeakage μ κ ≤ maxDiv (μ ⊗ₘ κ) (μ.prod Q) := by
  simpa [maximalLeakage_def, renyiDiv_top] using
    sibsonMutualInfo_le_of_isProbabilityMeasure ⊤ μ κ Q

/-- Maximal leakage is bounded above by the output-marginal max-divergence
$D_\infty(\mu \otimes \kappa \Vert \mu \times (\kappa \circ \mu))$. -/
theorem maximalLeakage_le_maxDiv_prod_comp (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ] :
    maximalLeakage μ κ ≤ maxDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) :=
  maximalLeakage_le_of_isProbabilityMeasure μ κ (κ ∘ₘ μ)

/-- Sibson mutual information of any extended order $\alpha \in [0, \infty]$ is bounded above by
maximal leakage. -/
theorem sibsonMutualInfo_le_maximalLeakage (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ] (α : ℝ≥0∞) :
    sibsonMutualInfo α μ κ ≤ maximalLeakage μ κ :=
  sibsonMutualInfo_le_sibsonMutualInfo μ κ le_top

/-- Shannon mutual information
$D_{\mathrm{KL}}(\mu \otimes \kappa \Vert \mu \times (\kappa \circ \mu))$ is bounded above by
maximal leakage. -/
theorem klDiv_le_maximalLeakage (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ] :
    klDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) ≤ maximalLeakage μ κ :=
  (sibsonMutualInfo_one_eq_klDiv μ κ).symm.trans_le (sibsonMutualInfo_le_maximalLeakage μ κ 1)

/-- Maximal leakage vanishes if and only if input and output are independent under
$\mu \otimes \kappa$. -/
theorem maximalLeakage_eq_zero_iff {μ : Measure X} [IsProbabilityMeasure μ]
    {κ : ProbabilityTheory.Kernel X Y} [ProbabilityTheory.IsMarkovKernel κ] :
    maximalLeakage μ κ = 0 ↔ μ ⊗ₘ κ = μ.prod (κ ∘ₘ μ) :=
  sibsonMutualInfo_eq_zero_iff ENNReal.top_ne_zero

end MaximalLeakageBasic

/-! ### Data processing inequalities and pullback invariance -/

section DataProcessing

private lemma isProbabilityMeasure_map_of_measurable {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (μ : Measure A) [IsProbabilityMeasure μ] {f : A → B}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by simp [Measure.map_apply hf .univ]⟩

private lemma le_maximalLeakage_of_forall {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {κ : ProbabilityTheory.Kernel X Y} {c : ℝ≥0∞}
    (h : ∀ Q : Measure Y, [IsProbabilityMeasure Q] → c ≤ maxDiv (μ ⊗ₘ κ) (μ.prod Q)) :
    c ≤ maximalLeakage μ κ := by
  rw [maximalLeakage_def, sibsonMutualInfo_def ⊤]
  refine le_sInf (s := _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have : IsProbabilityMeasure Q := hQ
  simpa [renyiDiv_top] using h Q

private lemma map_prodMap_id_compProd {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    {g : Y → Z} (hg : Measurable g) :
    (μ ⊗ₘ κ).map (Prod.map id g) = μ ⊗ₘ (κ.map g) := by
  let : IsProbabilityMeasure ((μ ⊗ₘ κ).map (Prod.map id g)) :=
    isProbabilityMeasure_map_of_measurable (μ ⊗ₘ κ) (measurable_id.prodMap hg)
  let : IsMarkovKernel (κ.map g) := ProbabilityTheory.Kernel.IsMarkovKernel.map κ hg
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  have hpre : Prod.map (id : X → X) g ⁻¹' (s ×ˢ t) = s ×ˢ (g ⁻¹' t) := by ext ⟨x, y⟩; simp
  rw [Measure.map_apply (measurable_id.prodMap hg) (hs.prod ht), hpre,
    Measure.compProd_apply_prod hs (hg ht), Measure.compProd_apply_prod hs ht]
  simp_rw [ProbabilityTheory.Kernel.map_apply' κ hg _ ht]

/-- **Post-processing data processing inequality (measurable maps)**: for any input probability
measure $\mu$, Markov kernel $\kappa$, and measurable map $g : Y \to Z$,
$\mathcal{L}(X \to g(Y)) \le \mathcal{L}(X \to Y)$. -/
theorem maximalLeakage_map_le {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    {g : Y → Z} (hg : Measurable g) :
    maximalLeakage μ (κ.map g) ≤ maximalLeakage μ κ := by
  refine le_maximalLeakage_of_forall fun Q _ ↦ ?_
  let : IsProbabilityMeasure (Q.map g) := isProbabilityMeasure_map_of_measurable Q hg
  calc maximalLeakage μ (κ.map g)
      ≤ maxDiv (μ ⊗ₘ (κ.map g)) (μ.prod (Q.map g)) :=
        maximalLeakage_le_of_isProbabilityMeasure μ (κ.map g) (Q.map g)
    _ = renyiDiv ⊤ ((μ ⊗ₘ κ).map (Prod.map id g)) ((μ.prod Q).map (Prod.map id g)) := by
        rw [renyiDiv_top, map_prodMap_id_compProd μ κ hg,
          ← Measure.map_prod_map μ Q measurable_id hg, Measure.map_id]
    _ ≤ maxDiv (μ ⊗ₘ κ) (μ.prod Q) := by
        simpa [renyiDiv_top] using renyiDiv_map_le ⊤ (measurable_id.prodMap hg)

private lemma parallelComp_id_left_comp_compProd {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (η : ProbabilityTheory.Kernel Y Z) [ProbabilityTheory.IsMarkovKernel η] :
    ((ProbabilityTheory.Kernel.id ∥ₖ η) ∘ₘ (μ ⊗ₘ κ)) = μ ⊗ₘ (η ∘ₖ κ) := by
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.bind_apply (hs.prod ht) (ProbabilityTheory.Kernel.aemeasurable _),
    Measure.lintegral_compProd (ProbabilityTheory.Kernel.measurable_coe _ (hs.prod ht)),
    Measure.compProd_apply_prod hs ht]
  let idX : ProbabilityTheory.Kernel X X := ProbabilityTheory.Kernel.id
  have hinner : ∀ x : X, ∫⁻ y, (ProbabilityTheory.Kernel.id ∥ₖ η) (x, y) (s ×ˢ t) ∂(κ x) =
      s.indicator (fun x ↦ (η ∘ₖ κ) x t) x := fun x ↦ by
    change ∫⁻ y, (idX ∥ₖ η) (x, y) (s ×ˢ t) ∂(κ x) = _
    simp only [ProbabilityTheory.Kernel.parallelComp_apply idX η,
      Measure.prod_prod, idX, ProbabilityTheory.Kernel.id_apply, Measure.dirac_apply' _ hs]
    by_cases hx : x ∈ s
    · simp only [hx, Pi.one_apply, one_mul, indicator_of_mem]
      exact (ProbabilityTheory.Kernel.comp_apply' η κ x ht).symm
    · simp [hx]
  simp_rw [hinner]; exact lintegral_indicator hs _

private lemma parallelComp_id_left_comp_prod {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure X) [IsProbabilityMeasure μ]
    (Q : Measure Y) [IsProbabilityMeasure Q]
    (η : ProbabilityTheory.Kernel Y Z) [ProbabilityTheory.IsMarkovKernel η] :
    ((ProbabilityTheory.Kernel.id ∥ₖ η) ∘ₘ (μ.prod Q)) = μ.prod (η ∘ₘ Q) := by
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.bind_apply (hs.prod ht) (ProbabilityTheory.Kernel.aemeasurable _),
    lintegral_prod _ (ProbabilityTheory.Kernel.measurable_coe _ (hs.prod ht)).aemeasurable,
    Measure.prod_prod, Measure.bind_apply ht (ProbabilityTheory.Kernel.aemeasurable _)]
  let idX : ProbabilityTheory.Kernel X X := ProbabilityTheory.Kernel.id
  have hinner : ∀ x : X, ∫⁻ y, (ProbabilityTheory.Kernel.id ∥ₖ η) (x, y) (s ×ˢ t) ∂Q =
      s.indicator (fun _ ↦ ∫⁻ y, η y t ∂Q) x := fun x ↦ by
    change ∫⁻ y, (idX ∥ₖ η) (x, y) (s ×ˢ t) ∂Q = _
    simp only [ProbabilityTheory.Kernel.parallelComp_apply idX η,
      Measure.prod_prod, idX, ProbabilityTheory.Kernel.id_apply, Measure.dirac_apply' _ hs]
    by_cases hx : x ∈ s <;> simp [hx]
  simp_rw [hinner]; rw [lintegral_indicator_const hs]; ring

/-- **Post-processing data processing inequality (Markov kernels)**: for any input probability
measure $\mu$ and Markov kernels $\kappa : X \to Y$, $\eta : Y \to Z$,
$\mathcal{L}(X \to Z) \le \mathcal{L}(X \to Y)$. -/
theorem maximalLeakage_comp_le {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (η : ProbabilityTheory.Kernel Y Z) [ProbabilityTheory.IsMarkovKernel η] :
    maximalLeakage μ (η ∘ₖ κ) ≤ maximalLeakage μ κ := by
  refine le_maximalLeakage_of_forall fun Q _ ↦ ?_
  calc maximalLeakage μ (η ∘ₖ κ)
      ≤ maxDiv (μ ⊗ₘ (η ∘ₖ κ)) (μ.prod (η ∘ₘ Q)) :=
        maximalLeakage_le_of_isProbabilityMeasure μ (η ∘ₖ κ) (η ∘ₘ Q)
    _ = renyiDiv ⊤ ((ProbabilityTheory.Kernel.id ∥ₖ η) ∘ₘ (μ ⊗ₘ κ))
          ((ProbabilityTheory.Kernel.id ∥ₖ η) ∘ₘ (μ.prod Q)) := by
        rw [renyiDiv_top, parallelComp_id_left_comp_compProd, parallelComp_id_left_comp_prod]
    _ ≤ maxDiv (μ ⊗ₘ κ) (μ.prod Q) := by
        simpa [renyiDiv_top] using renyiDiv_comp_right_le ⊤ (ProbabilityTheory.Kernel.id ∥ₖ η)

/-- **Pre-processing data processing inequality**: along a Markov chain $S - X - Y$ given by an
input probability measure $\mu$ on a nonempty standard Borel space $S$ and Markov kernels
$\kappa : S \to X$, $\eta : X \to Y$, $\mathcal{L}(S \to Y) \le \mathcal{L}(X \to Y)$. -/
theorem maximalLeakage_precomp_le {S X Y : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    [Nonempty S] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel S X) [ProbabilityTheory.IsMarkovKernel κ]
    (η : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel η] :
    maximalLeakage μ (η ∘ₖ κ) ≤ maximalLeakage (κ ∘ₘ μ) η := by
  let post : ProbabilityTheory.Kernel X S := κ†μ
  let Φ : ProbabilityTheory.Kernel (X × Y) (S × Y) := post ∥ₖ ProbabilityTheory.Kernel.id
  have hcomp_joint : Φ ∘ₘ ((κ ∘ₘ μ) ⊗ₘ η) = μ ⊗ₘ (η ∘ₖ κ) := by
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.bind_apply (hA.prod hB) (ProbabilityTheory.Kernel.aemeasurable _),
      Measure.lintegral_compProd (ProbabilityTheory.Kernel.measurable_coe _ (hA.prod hB)),
      Measure.compProd_apply_prod hA hB]
    have hinner : ∀ x : X, ∫⁻ y, Φ (x, y) (A ×ˢ B) ∂(η x) = post x A * η x B := fun x ↦ by
      simp only [Φ, ProbabilityTheory.Kernel.parallelComp_apply post ProbabilityTheory.Kernel.id,
        Measure.prod_prod, ProbabilityTheory.Kernel.id_apply, Measure.dirac_apply' _ hB]
      rw [lintegral_const_mul (post x A) (measurable_one.indicator hB), lintegral_indicator_one hB]
    simp_rw [hinner]
    have hm1 : Measurable fun p : X × S ↦ A.indicator (1 : S → ℝ≥0∞) p.2 * η p.1 B :=
      ((measurable_one.indicator hA).comp measurable_snd).mul
        ((ProbabilityTheory.Kernel.measurable_coe η hB).comp measurable_fst)
    have hm2 : Measurable fun p : S × X ↦ A.indicator (1 : S → ℝ≥0∞) p.1 * η p.2 B :=
      ((measurable_one.indicator hA).comp measurable_fst).mul
        ((ProbabilityTheory.Kernel.measurable_coe η hB).comp measurable_snd)
    have hswap : ∫⁻ x, post x A * η x B ∂(κ ∘ₘ μ) =
        ∫⁻ p, A.indicator 1 p.2 * η p.1 B ∂((κ ∘ₘ μ) ⊗ₘ post) := by
      rw [Measure.lintegral_compProd hm1]
      exact lintegral_congr fun x ↦ by
        rw [lintegral_mul_const (η x B) (measurable_one.indicator hA), lintegral_indicator_one hA]
    rw [hswap, ProbabilityTheory.compProd_posterior_eq_map_swap, lintegral_map hm1 measurable_swap]
    simp only [Prod.swap]; rw [Measure.lintegral_compProd hm2]
    have houter : ∀ s : S,
        ∫⁻ x, A.indicator 1 s * η x B ∂(κ s) = A.indicator (fun s ↦ (η ∘ₖ κ) s B) s := fun s ↦ by
      by_cases hs : s ∈ A <;> simp [hs, ProbabilityTheory.Kernel.comp_apply' η κ s hB]
    simp_rw [houter]; exact lintegral_indicator hA _
  have hcomp_prod : ∀ Q : Measure Y, [IsProbabilityMeasure Q] →
      Φ ∘ₘ ((κ ∘ₘ μ).prod Q) = μ.prod Q := by
    intro Q _; refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.bind_apply (hA.prod hB) (ProbabilityTheory.Kernel.aemeasurable _),
      lintegral_prod _ (ProbabilityTheory.Kernel.measurable_coe _ (hA.prod hB)).aemeasurable,
      Measure.prod_prod]
    have hinner : ∀ x : X, ∫⁻ y, Φ (x, y) (A ×ˢ B) ∂Q = post x A * Q B := fun x ↦ by
      simp only [Φ, ProbabilityTheory.Kernel.parallelComp_apply post ProbabilityTheory.Kernel.id,
        Measure.prod_prod, ProbabilityTheory.Kernel.id_apply, Measure.dirac_apply' _ hB]
      rw [lintegral_const_mul (post x A) (measurable_one.indicator hB), lintegral_indicator_one hB]
    simp_rw [hinner, lintegral_mul_const _ (ProbabilityTheory.Kernel.measurable_coe post hA)]
    have hself : ∫⁻ x, post x A ∂(κ ∘ₘ μ) = μ A := by
      rw [← Measure.bind_apply hA (ProbabilityTheory.Kernel.aemeasurable post)]
      exact congrArg (fun m : Measure S ↦ m A) ProbabilityTheory.posterior_comp_self
    rw [hself]
  refine le_maximalLeakage_of_forall fun Q _ ↦ ?_
  calc maximalLeakage μ (η ∘ₖ κ)
      ≤ maxDiv (μ ⊗ₘ (η ∘ₖ κ)) (μ.prod Q) := maximalLeakage_le_of_isProbabilityMeasure μ _ Q
    _ = renyiDiv ⊤ (Φ ∘ₘ ((κ ∘ₘ μ) ⊗ₘ η)) (Φ ∘ₘ ((κ ∘ₘ μ).prod Q)) := by
        rw [renyiDiv_top, hcomp_joint, hcomp_prod Q]
    _ ≤ maxDiv ((κ ∘ₘ μ) ⊗ₘ η) ((κ ∘ₘ μ).prod Q) := by
        simpa [renyiDiv_top] using renyiDiv_comp_right_le ⊤ Φ

/-- **Deterministic pullback invariance**: pre-composing a Markov kernel $\eta : Z' \to Y$ with a
measurable map $\rho : Z \to Z'$ preserves maximal leakage under pushforward of the input law,
$\mathcal{L}(\mu_Z, \eta \circ \rho) = \mathcal{L}(\rho_* \mu_Z, \eta)$. -/
theorem maximalLeakage_comap_eq_map {Z Z' Y : Type*} [MeasurableSpace Z] [MeasurableSpace Z']
    [MeasurableSpace Y] (μZ : Measure Z) [IsProbabilityMeasure μZ]
    (η : ProbabilityTheory.Kernel Z' Y) [ProbabilityTheory.IsMarkovKernel η]
    {ρ : Z → Z'} (hρ : Measurable ρ) :
    maximalLeakage μZ (η.comap ρ hρ) = maximalLeakage (μZ.map ρ) η := by
  let : IsProbabilityMeasure (μZ.map ρ) := isProbabilityMeasure_map_of_measurable μZ hρ
  let : IsMarkovKernel (η.comap ρ hρ) := ProbabilityTheory.Kernel.IsMarkovKernel.comap η hρ
  refine le_antisymm ?_ ?_
  · refine le_maximalLeakage_of_forall fun Q _ ↦ ?_
    rcases eq_or_ne (maxDiv ((μZ.map ρ) ⊗ₘ η) ((μZ.map ρ).prod Q)) ∞ with hinf | hfin
    · rw [hinf]; exact le_top
    set c : ℝ≥0∞ := maxDiv ((μZ.map ρ) ⊗ₘ η) ((μZ.map ρ).prod Q)
    set C : ℝ≥0∞ := EReal.exp (c : EReal)
    have hdom : (μZ.map ρ) ⊗ₘ η ≤ C • ((μZ.map ρ).prod Q) := (maxDiv_le_iff hfin).1 le_rfl
    let d : Z' × Y → ℝ≥0∞ := ((μZ.map ρ) ⊗ₘ η).rnDeriv ((μZ.map ρ).prod Q)
    have hd_meas : Measurable d := Measure.measurable_rnDeriv _ _
    have hac : (μZ.map ρ) ⊗ₘ η ≪ (μZ.map ρ).prod Q :=
      Measure.AbsolutelyContinuous.mk fun E _ hE0 ↦ by
        have hle := hdom E; simp only [_root_.smul_apply, smul_eq_mul, hE0, mul_zero] at hle
        exact nonpos_iff_eq_zero.1 hle
    have hd_ae_le : ∀ᵐ p ∂((μZ.map ρ).prod Q), d p ≤ C :=
      ae_le_of_forall_setLIntegral_le_of_sigmaFinite hd_meas fun E _ _ ↦
        (Measure.setLIntegral_rnDeriv_le E).trans ((hdom E).trans_eq (by
          simp [_root_.smul_apply, smul_eq_mul]))
    have hd'_ae_le : ∀ᵐ p ∂(μZ.prod Q), d (ρ p.1, p.2) ≤ C := by
      have hset : MeasurableSet {p : Z' × Y | ¬ d p ≤ C} :=
        (measurableSet_le hd_meas measurable_const).compl
      rw [ae_iff, show {p : Z × Y | ¬ d (ρ p.1, p.2) ≤ C} =
        Prod.map ρ (id : Y → Y) ⁻¹' {p : Z' × Y | ¬ d p ≤ C} from rfl,
        ← Measure.map_apply (hρ.prodMap measurable_id) hset,
        ← Measure.map_prod_map μZ Q hρ measurable_id, Measure.map_id]
      exact ae_iff.1 hd_ae_le
    have hcomp_eq_wd :
        μZ ⊗ₘ (η.comap ρ hρ) = (μZ.prod Q).withDensity fun p ↦ d (ρ p.1, p.2) := by
      refine Measure.ext_prod fun {A B} hA hB ↦ ?_
      have hm_ind : Measurable (fun z' : Z' ↦ ∫⁻ y in B, d (z', y) ∂Q) := by
        have heq : (fun z' : Z' ↦ ∫⁻ y in B, d (z', y) ∂Q) =
            fun z' : Z' ↦ ∫⁻ y, ((Set.univ : Set Z') ×ˢ B).indicator d (z', y) ∂Q := by
          ext z'; rw [← lintegral_indicator hB]
          exact lintegral_congr fun y ↦ by by_cases hy : y ∈ B <;> simp [hy]
        rw [heq]; exact Measurable.lintegral_prod_right' (ν := Q)
          (hd_meas.indicator (MeasurableSet.univ.prod hB))
      have hB_ae : ∀ᵐ z' ∂(μZ.map ρ), ∫⁻ y in B, d (z', y) ∂Q = η z' B :=
        ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm_ind
          (ProbabilityTheory.Kernel.measurable_coe η hB) fun U hU _ ↦ by
            rw [← setLIntegral_prod _ hd_meas.aemeasurable,
              Measure.setLIntegral_rnDeriv' hac (hU.prod hB), Measure.compProd_apply_prod hU hB]
      have hB_pull : ∀ᵐ z ∂μZ, ∫⁻ y in B, d (ρ z, y) ∂Q = η (ρ z) B := by
        have hset : MeasurableSet {z' : Z' | ¬ ∫⁻ y in B, d (z', y) ∂Q = η z' B} :=
          (measurableSet_eq_fun hm_ind (ProbabilityTheory.Kernel.measurable_coe η hB)).compl
        rw [ae_iff, show {z : Z | ¬ ∫⁻ y in B, d (ρ z, y) ∂Q = η (ρ z) B} =
          ρ ⁻¹' {z' : Z' | ¬ ∫⁻ y in B, d (z', y) ∂Q = η z' B} from rfl,
          ← Measure.map_apply hρ hset]
        exact ae_iff.1 hB_ae
      rw [Measure.compProd_apply_prod hA hB, withDensity_apply _ (hA.prod hB),
        setLIntegral_prod (fun p : Z × Y ↦ d (ρ p.1, p.2))
          (hd_meas.comp (hρ.prodMap measurable_id)).aemeasurable]
      simp_rw [ProbabilityTheory.Kernel.comap_apply]
      exact setLIntegral_congr_fun_ae hA (hB_pull.mono fun z hz _ ↦ hz.symm)
    have hdom_pull : μZ ⊗ₘ (η.comap ρ hρ) ≤ C • (μZ.prod Q) := by
      rw [hcomp_eq_wd, Measure.le_iff]; intro E hE
      rw [withDensity_apply _ hE, _root_.smul_apply, smul_eq_mul, ← setLIntegral_const]
      exact setLIntegral_mono_ae aemeasurable_const (hd'_ae_le.mono fun _ hx _ ↦ hx)
    exact (maximalLeakage_le_of_isProbabilityMeasure μZ (η.comap ρ hρ) Q).trans
      ((maxDiv_le_iff hfin).2 hdom_pull)
  · refine le_maximalLeakage_of_forall fun Q _ ↦ ?_
    have hmap_comp : (μZ ⊗ₘ (η.comap ρ hρ)).map (Prod.map ρ id) = (μZ.map ρ) ⊗ₘ η := by
      let : IsProbabilityMeasure ((μZ ⊗ₘ (η.comap ρ hρ)).map (Prod.map ρ id)) :=
        isProbabilityMeasure_map_of_measurable (μZ ⊗ₘ (η.comap ρ hρ)) (hρ.prodMap measurable_id)
      refine Measure.ext_prod fun {U V} hU hV ↦ ?_
      have hpre : Prod.map ρ (id : Y → Y) ⁻¹' (U ×ˢ V) = (ρ ⁻¹' U) ×ˢ V := by ext ⟨z, y⟩; simp
      rw [Measure.map_apply (hρ.prodMap measurable_id) (hU.prod hV), hpre,
        Measure.compProd_apply_prod (hρ hU) hV, Measure.compProd_apply_prod hU hV,
        setLIntegral_map hU (ProbabilityTheory.Kernel.measurable_coe η hV) hρ]
      simp_rw [ProbabilityTheory.Kernel.comap_apply]
    calc maximalLeakage (μZ.map ρ) η
        ≤ maxDiv ((μZ.map ρ) ⊗ₘ η) ((μZ.map ρ).prod Q) :=
          maximalLeakage_le_of_isProbabilityMeasure (μZ.map ρ) η Q
      _ = renyiDiv ⊤ ((μZ ⊗ₘ (η.comap ρ hρ)).map (Prod.map ρ id))
            ((μZ.prod Q).map (Prod.map ρ id)) := by
          rw [renyiDiv_top, hmap_comp, ← Measure.map_prod_map μZ Q hρ measurable_id, Measure.map_id]
      _ ≤ maxDiv (μZ ⊗ₘ (η.comap ρ hρ)) (μZ.prod Q) := by
          simpa [renyiDiv_top] using renyiDiv_map_le ⊤ (hρ.prodMap measurable_id)

end DataProcessing

/-! ### Reference-density evaluation -/

section ReferenceDensity

/-- **Reference-density upper bound on maximal leakage**: if a Markov kernel $\kappa$ admits a
jointly measurable density $f(x, y)$ with respect to a $\sigma$-finite reference measure $\nu$
dominated $\mu$-almost everywhere for every $y$ by a measurable function $g(y)$ with
$\int g\,d\nu \le C$ ($C > 0$), then $\mathcal{L}(X \to Y) \le \log C$. -/
theorem maximalLeakage_le_of_hasDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (ν : Measure Y) [SigmaFinite ν]
    {f : X → Y → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hκ : ∀ x, κ x = ν.withDensity (fun y ↦ ENNReal.ofReal (f x y)))
    {g : Y → ℝ} (hg_meas : Measurable g)
    (hfg : ∀ y, ∀ᵐ x ∂μ, ENNReal.ofReal (f x y) ≤ ENNReal.ofReal (g y))
    {C : ℝ} (hC_pos : 0 < C)
    (hC : ∫⁻ y, ENNReal.ofReal (g y) ∂ν ≤ ENNReal.ofReal C) :
    maximalLeakage μ κ ≤ ENNReal.ofReal (Real.log C) := by
  set Z : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (g y) ∂ν
  have hf_enn : Measurable (fun p : X × Y ↦ ENNReal.ofReal (f p.1 p.2)) := hf_meas.ennreal_ofReal
  have hg_enn : Measurable (fun y : Y ↦ ENNReal.ofReal (g y)) := hg_meas.ennreal_ofReal
  have hcomp_eq : ∀ {E : Set (X × Y)}, MeasurableSet E →
      (μ ⊗ₘ κ) E = ∫⁻ p in E, ENNReal.ofReal (f p.1 p.2) ∂(μ.prod ν) := by
    intro E hE; rw [Measure.compProd_apply hE, ← lintegral_indicator hE]
    have h1 : ∀ x : X, κ x (Prod.mk x ⁻¹' E) =
        ∫⁻ y, E.indicator (fun p : X × Y ↦ ENNReal.ofReal (f p.1 p.2)) (x, y) ∂ν := fun x ↦ by
      rw [hκ x, withDensity_apply _ (measurable_prodMk_left hE),
        ← lintegral_indicator (measurable_prodMk_left hE)]
      exact lintegral_congr fun y ↦ by by_cases hy : (x, y) ∈ E <;> simp [hy]
    simp_rw [h1]; exact (lintegral_prod _ (hf_enn.indicator hE).aemeasurable).symm
  have hle_prod : ∀ {E : Set (X × Y)}, MeasurableSet E →
      (μ ⊗ₘ κ) E ≤ (μ.prod (ν.withDensity (fun y ↦ ENNReal.ofReal (g y)))) E := by
    intro E hE
    rw [hcomp_eq hE, Measure.prod_apply hE, ← lintegral_indicator hE,
      lintegral_prod_symm _ (hf_enn.indicator hE).aemeasurable]
    have hprod_rhs : ∫⁻ x, (ν.withDensity (fun y ↦ ENNReal.ofReal (g y))) (Prod.mk x ⁻¹' E) ∂μ =
        ∫⁻ y, ∫⁻ x, E.indicator (fun p : X × Y ↦ ENNReal.ofReal (g p.2)) (x, y) ∂μ ∂ν := by
      have h1 : ∀ x : X, (ν.withDensity (fun y ↦ ENNReal.ofReal (g y))) (Prod.mk x ⁻¹' E) =
          ∫⁻ y, E.indicator (fun p : X × Y ↦ ENNReal.ofReal (g p.2)) (x, y) ∂ν := fun x ↦ by
        rw [withDensity_apply _ (measurable_prodMk_left hE),
          ← lintegral_indicator (measurable_prodMk_left hE)]
        exact lintegral_congr fun y ↦ by by_cases hy : (x, y) ∈ E <;> simp [hy]
      simp_rw [h1]
      exact lintegral_lintegral_swap ((hg_enn.comp measurable_snd).indicator hE).aemeasurable
    rw [hprod_rhs]
    refine lintegral_mono fun y ↦ lintegral_mono_ae ?_
    filter_upwards [hfg y] with x hx; by_cases hxy : (x, y) ∈ E <;> simp [hxy, hx]
  have hZ_ge1 : 1 ≤ Z := by
    have h1 := hle_prod MeasurableSet.univ
    rw [Measure.compProd_apply MeasurableSet.univ, ← Set.univ_prod_univ, Measure.prod_prod] at h1
    simpa [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] using h1
  have hZ_ne0 : Z ≠ 0 := (zero_lt_one.trans_le hZ_ge1).ne'
  have hZ_top : Z ≠ ∞ := (hC.trans_lt ENNReal.ofReal_lt_top).ne
  let Q : Measure Y := Z⁻¹ • ν.withDensity (fun y ↦ ENNReal.ofReal (g y))
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, _root_.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ]; exact ENNReal.inv_mul_cancel hZ_ne0 hZ_top⟩
  have hdom : μ ⊗ₘ κ ≤ ENNReal.ofReal (Real.exp (Real.log C)) • (μ.prod Q) := by
    rw [Real.exp_log hC_pos, Measure.le_iff]; intro E hE
    refine (hle_prod hE).trans ?_
    rw [_root_.smul_apply, smul_eq_mul, Measure.prod_smul_right, _root_.smul_apply, smul_eq_mul,
      ← mul_assoc]
    have h1_le : 1 ≤ ENNReal.ofReal C * Z⁻¹ :=
      (ENNReal.mul_inv_cancel hZ_ne0 hZ_top).symm.trans_le (mul_le_mul_left hC Z⁻¹)
    exact (one_mul _).symm.trans_le (mul_le_mul_left h1_le _)
  exact (maximalLeakage_le_of_isProbabilityMeasure μ κ Q).trans
    ((maxDiv_le_ofReal_iff (Real.log_nonneg (ENNReal.one_le_ofReal.1 (hZ_ge1.trans hC)))).2 hdom)

/-- **Exact reference-density evaluation of maximal leakage**: if $\kappa$ has jointly measurable
density $f(x, y)$ with respect to $\nu$ and $g(y) = \mathrm{ess\,sup}_{x \sim \mu} f(x, y)$ has
positive finite $\nu$-integral $Z = \int g\,d\nu \in (0, \infty)$, then
$\mathcal{L}(X \to Y) = \log Z$. -/
theorem maximalLeakage_eq_of_hasDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (ν : Measure Y) [SigmaFinite ν]
    {f : X → Y → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hκ : ∀ x, κ x = ν.withDensity (fun y ↦ ENNReal.ofReal (f x y)))
    {g : Y → ℝ} (hg_meas : Measurable g)
    (hg_eq : ∀ y, ENNReal.ofReal (g y) = essSup (fun x ↦ ENNReal.ofReal (f x y)) μ)
    {Z : ℝ} (hZ_pos : 0 < Z)
    (hZ : ∫⁻ y, ENNReal.ofReal (g y) ∂ν = ENNReal.ofReal Z) :
    maximalLeakage μ κ = ENNReal.ofReal (Real.log Z) := by
  refine le_antisymm ?_ ?_
  · exact maximalLeakage_le_of_hasDensity μ κ ν hf_meas hκ hg_meas
      (fun y ↦ by rw [hg_eq y]; exact ENNReal.ae_le_essSup _) hZ_pos hZ.le
  · refine le_maximalLeakage_of_forall fun Q _ ↦ ?_
    rcases eq_or_ne (maxDiv (μ ⊗ₘ κ) (μ.prod Q)) ∞ with hinf | hfin
    · rw [hinf]; exact le_top
    set M : ℝ≥0∞ := EReal.exp ((maxDiv (μ ⊗ₘ κ) (μ.prod Q) : ℝ≥0∞) : EReal)
    have hdom : μ ⊗ₘ κ ≤ M • (μ.prod Q) := (maxDiv_le_iff hfin).1 le_rfl
    let ρ : Measure Y := ν + Q
    have hνρ : ν ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q
    have hQρ : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right' ν
    let v : Y → ℝ≥0∞ := ν.rnDeriv ρ
    let q : Y → ℝ≥0∞ := Q.rnDeriv ρ
    have hv_meas : Measurable v := Measure.measurable_rnDeriv ν ρ
    have hq_meas : Measurable q := Measure.measurable_rnDeriv Q ρ
    have hf_enn : Measurable (fun p : X × Y ↦ ENNReal.ofReal (f p.1 p.2)) := hf_meas.ennreal_ofReal
    have hg_enn : Measurable (fun y : Y ↦ ENNReal.ofReal (g y)) := hg_meas.ennreal_ofReal
    have hpt_prod : ∀ᵐ p ∂(μ.prod ρ), ENNReal.ofReal (f p.1 p.2) * v p.2 ≤ M * q p.2 := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
        (hf_enn.mul (hv_meas.comp measurable_snd)) (fun E hE _ ↦ ?_)
      have h1 : ∫⁻ p in E, ENNReal.ofReal (f p.1 p.2) * v p.2 ∂(μ.prod ρ) = (μ ⊗ₘ κ) E := by
        rw [Measure.compProd_apply hE, ← lintegral_indicator hE,
          lintegral_prod (E.indicator fun p : X × Y ↦ ENNReal.ofReal (f p.1 p.2) * v p.2)
            ((hf_enn.mul (hv_meas.comp measurable_snd)).indicator hE).aemeasurable]
        refine lintegral_congr fun x ↦ ?_; symm
        rw [hκ x, withDensity_apply _ (measurable_prodMk_left hE),
          ← lintegral_indicator (measurable_prodMk_left hE),
          ← lintegral_rnDeriv_mul hνρ
            ((hf_meas.of_uncurry_left.ennreal_ofReal).indicator
              (measurable_prodMk_left hE)).aemeasurable]
        exact lintegral_congr fun y ↦ by by_cases hxy : (x, y) ∈ E <;> simp [hxy, v, mul_comm]
      have h2 : ∫⁻ p in E, M * q p.2 ∂(μ.prod ρ) = (M • (μ.prod Q)) E := by
        rw [_root_.smul_apply, smul_eq_mul, ← lintegral_indicator hE,
          lintegral_prod (E.indicator fun p : X × Y ↦ M * q p.2)
            ((measurable_const.mul (hq_meas.comp measurable_snd)).indicator hE).aemeasurable,
          Measure.prod_apply hE]
        have hinner : ∀ x : X,
            ∫⁻ y, E.indicator (fun p : X × Y ↦ M * q p.2) (x, y) ∂ρ = M * Q (Prod.mk x ⁻¹' E) := by
          intro x
          have h1' : ∫⁻ y, E.indicator (fun p : X × Y ↦ M * q p.2) (x, y) ∂ρ =
              M * ∫⁻ y, (Prod.mk x ⁻¹' E).indicator q y ∂ρ := by
            rw [← lintegral_const_mul M (hq_meas.indicator (measurable_prodMk_left hE))]
            exact lintegral_congr fun y ↦ by by_cases hxy : (x, y) ∈ E <;> simp [hxy]
          rw [h1', lintegral_indicator (measurable_prodMk_left hE),
            Measure.setLIntegral_rnDeriv' hQρ (measurable_prodMk_left hE)]
        have hmQ : Measurable fun x : X ↦ Q (Prod.mk x ⁻¹' E) := by
          convert Measurable.lintegral_prod_right' (ν := Q) (measurable_one.indicator hE) using 1
          ext x; exact (lintegral_indicator_one (measurable_prodMk_left hE)).symm
        simp_rw [hinner]; exact lintegral_const_mul M hmQ
      rw [h1, h2]; exact hdom E
    have hpt_swap : ∀ᵐ p ∂(ρ.prod μ), ENNReal.ofReal (f p.2 p.1) * v p.1 ≤ M * q p.1 := by
      have hset :
          MeasurableSet {p : Y × X | ¬ ENNReal.ofReal (f p.2 p.1) * v p.1 ≤ M * q p.1} :=
        (measurableSet_le (hf_enn.comp measurable_swap |>.mul (hv_meas.comp measurable_fst))
          (measurable_const.mul (hq_meas.comp measurable_fst))).compl
      rw [ae_iff, ← Measure.prod_swap, Measure.map_apply measurable_swap hset]
      exact ae_iff.1 hpt_prod
    have hae_y : ∀ᵐ y ∂ρ, ENNReal.ofReal (g y) * v y ≤ M * q y := by
      filter_upwards [Measure.ae_ae_of_ae_prod hpt_swap, Measure.rnDeriv_ne_top ν ρ]
        with y hy hv_top
      by_cases hv0 : v y = 0
      · simp [hv0]
      · have hsup_le : essSup (fun x ↦ ENNReal.ofReal (f x y)) μ ≤ (M * q y) / v y :=
          essSup_le_of_ae_le _ (hy.mono fun _ hx ↦
            (ENNReal.le_div_iff_mul_le (Or.inl hv0) (Or.inl hv_top)).2 hx)
        rw [hg_eq y]; exact (ENNReal.le_div_iff_mul_le (Or.inl hv0) (Or.inl hv_top)).1 hsup_le
    have hZ_le_M : ENNReal.ofReal Z ≤ M := by
      calc ENNReal.ofReal Z
          = ∫⁻ y, ENNReal.ofReal (g y) ∂ν := hZ.symm
        _ = ∫⁻ y, ENNReal.ofReal (g y) * v y ∂ρ := by
            rw [← lintegral_rnDeriv_mul hνρ hg_enn.aemeasurable]
            exact lintegral_congr fun y ↦ by simp [v, mul_comm]
        _ ≤ ∫⁻ y, M * q y ∂ρ := lintegral_mono_ae hae_y
        _ = M * ∫⁻ y, q y ∂ρ := lintegral_const_mul M hq_meas
        _ = M * Q Set.univ := by rw [Measure.lintegral_rnDeriv hQρ]
        _ = M := by simp
    have h1 : ENNReal.log (ENNReal.ofReal Z) ≤ ENNReal.log M := ENNReal.log_monotone hZ_le_M
    rw [ENNReal.log_ofReal_of_pos hZ_pos, EReal.log_exp] at h1
    simpa using EReal.toENNReal_le_toENNReal h1

end ReferenceDensity

/-! ### Conditional maximal leakage, chain rules, and Markov reduction -/

section ConditionalAndChainRule

/-- **Pointwise conditional maximal leakage** at conditioning value $z \in Z$, defined as the
maximal leakage from $\mu_z$ through the slice kernel $x \mapsto \kappa(z, x)$. -/
noncomputable def condMaximalLeakageAt {Z X Y : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μz : Z → Measure X) (κ : ProbabilityTheory.Kernel (Z × X) Y) (z : Z) : ℝ≥0∞ :=
  maximalLeakage (μz z) (κ.comap (fun x ↦ (z, x)) (measurable_const.prodMk measurable_id))

/-- Definitional unfolding of `condMaximalLeakageAt`. -/
theorem condMaximalLeakageAt_def {Z X Y : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μz : Z → Measure X) (κ : ProbabilityTheory.Kernel (Z × X) Y) (z : Z) :
    condMaximalLeakageAt μz κ z =
      maximalLeakage (μz z)
        (κ.comap (fun x ↦ (z, x)) (measurable_const.prodMk measurable_id)) :=
  (rfl)

/-- **Conditional maximal leakage** $\mathcal{L}(X \to Y \mid Z)$ under conditioning law $\nu_Z$,
defined as the $\nu_Z$-essential supremum of `condMaximalLeakageAt μz κ`. -/
noncomputable def condMaximalLeakage {Z X Y : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y]
    (νZ : Measure Z) (μz : Z → Measure X) (κ : ProbabilityTheory.Kernel (Z × X) Y) : ℝ≥0∞ :=
  essSup (condMaximalLeakageAt μz κ) νZ

/-- Definitional unfolding of `condMaximalLeakage`. -/
theorem condMaximalLeakage_def {Z X Y : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y]
    (νZ : Measure Z) (μz : Z → Measure X) (κ : ProbabilityTheory.Kernel (Z × X) Y) :
    condMaximalLeakage νZ μz κ = essSup (condMaximalLeakageAt μz κ) νZ :=
  (rfl)

/-- Upper bound on `condMaximalLeakage` from an almost-everywhere bound on slice maximal
leakages. -/
theorem condMaximalLeakage_le_of_ae_le {Z X Y : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y]
    {νZ : Measure Z} {μz : Z → Measure X} {κ : ProbabilityTheory.Kernel (Z × X) Y}
    {c : ℝ≥0∞} (h : ∀ᵐ z ∂νZ, condMaximalLeakageAt μz κ z ≤ c) :
    condMaximalLeakage νZ μz κ ≤ c :=
  essSup_le_of_ae_le c h

/-- When every singleton of $Z$ has nonzero $\nu_Z$-measure, conditional maximal leakage equals the
pointwise supremum over $z \in Z$. -/
theorem condMaximalLeakage_eq_iSup_of_forall_singleton_ne_zero {Z X Y : Type*} [MeasurableSpace Z]
    [MeasurableSpace X] [MeasurableSpace Y]
    {νZ : Measure Z} (hν : ∀ z : Z, νZ {z} ≠ 0)
    (μz : Z → Measure X) (κ : ProbabilityTheory.Kernel (Z × X) Y) :
    condMaximalLeakage νZ μz κ = ⨆ z : Z, condMaximalLeakageAt μz κ z :=
  le_antisymm (essSup_le_of_ae_le _ (Filter.Eventually.of_forall (le_iSup _)))
    (iSup_le fun z ↦ by
      by_contra! hlt
      have h0 : νZ {w | ¬ condMaximalLeakageAt μz κ w ≤ condMaximalLeakage νZ μz κ} = 0 :=
        ae_iff.1 (ENNReal.ae_le_essSup _)
      exact hν z (measure_mono_null (Set.singleton_subset_iff.2 (not_le.2 hlt)) h0))

/-- **General two-variable chain rule with explicit disintegration and dominating output kernel**:
on arbitrary measurable spaces $X, Y_1, Y_2$, if $\mathrm{post} : Y_1 \to X$ disintegrates
$\mu \otimes \kappa_1$ and $Q_2 : Y_1 \to Y_2$ dominates the conditional channels with log-constant
$c_2 < \infty$, then $\mathcal{L}(X \to (Y_1, Y_2)) \le \mathcal{L}(X \to Y_1) + c_2$. -/
theorem maximalLeakage_compProd_le_of_kernel {X Y₁ Y₂ : Type*} [MeasurableSpace X]
    [MeasurableSpace Y₁] [MeasurableSpace Y₂]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ₁ : ProbabilityTheory.Kernel X Y₁) [ProbabilityTheory.IsMarkovKernel κ₁]
    (κ₂ : ProbabilityTheory.Kernel (X × Y₁) Y₂) [ProbabilityTheory.IsMarkovKernel κ₂]
    (post : ProbabilityTheory.Kernel Y₁ X) [ProbabilityTheory.IsMarkovKernel post]
    (hpost : (κ₁ ∘ₘ μ) ⊗ₘ post = (μ ⊗ₘ κ₁).map Prod.swap)
    (Q₂ : ProbabilityTheory.Kernel Y₁ Y₂) [ProbabilityTheory.IsMarkovKernel Q₂]
    {c₂ : ℝ≥0∞} (hc₂ : c₂ ≠ ∞)
    (hQ₂ : ∀ᵐ y₁ ∂(κ₁ ∘ₘ μ),
      maxDiv ((post y₁) ⊗ₘ
        ((κ₂.comap Prod.swap measurable_swap).comap (fun x ↦ (y₁, x))
          (measurable_const.prodMk measurable_id)))
        ((post y₁).prod (Q₂ y₁)) ≤ c₂) :
    maximalLeakage μ (κ₁ ⊗ₖ κ₂) ≤ maximalLeakage μ κ₁ + c₂ := by
  rcases eq_or_ne (maximalLeakage μ κ₁) ∞ with hL₁ | hL₁
  · rw [hL₁, top_add]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  set c₁ : ℝ≥0∞ := maximalLeakage μ κ₁ + (δ : ℝ≥0∞)
  have hc₁ : c₁ ≠ ∞ := ENNReal.add_ne_top.2 ⟨hL₁, ENNReal.coe_ne_top⟩
  have hlt₁ : sibsonMutualInfo ⊤ μ κ₁ < c₁ := by
    rw [← maximalLeakage_def]; exact ENNReal.lt_add_right hL₁ (ENNReal.coe_pos.2 hδ).ne'
  rw [sibsonMutualInfo_def ⊤, sInf_lt_iff] at hlt₁
  obtain ⟨_, ⟨Q₁, hQ₁, rfl⟩, hQ₁_lt⟩ := hlt₁
  have : IsProbabilityMeasure Q₁ := hQ₁
  have hQ₁_le : maxDiv (μ ⊗ₘ κ₁) (μ.prod Q₁) ≤ c₁ := by simpa [renyiDiv_top] using hQ₁_lt.le
  set C₁ : ℝ≥0∞ := EReal.exp (c₁ : EReal)
  set C₂ : ℝ≥0∞ := EReal.exp (c₂ : EReal)
  let κ₂' : ProbabilityTheory.Kernel (Y₁ × X) Y₂ := κ₂.comap Prod.swap measurable_swap
  have hdom₁ : μ ⊗ₘ κ₁ ≤ C₁ • (μ.prod Q₁) := (maxDiv_le_iff hc₁).1 hQ₁_le
  have hdom₂ : ∀ᵐ y₁ ∂(κ₁ ∘ₘ μ),
      (post y₁) ⊗ₘ (κ₂'.comap (fun x ↦ (y₁, x)) (measurable_const.prodMk measurable_id)) ≤
        C₂ • ((post y₁).prod (Q₂ y₁)) :=
    hQ₂.mono fun _ hy₁ ↦ (maxDiv_le_iff hc₂).1 hy₁
  let Q₁₂ : Measure (Y₁ × Y₂) := Q₁ ⊗ₘ Q₂
  have hdom₁₂ : μ ⊗ₘ (κ₁ ⊗ₖ κ₂) ≤ (C₁ * C₂) • (μ.prod Q₁₂) := by
    rw [Measure.le_iff]; intro E hE
    have hfE' : Measurable (Function.uncurry fun (p : X × Y₁) (y₂ : Y₂) ↦
        E.indicator (1 : X × Y₁ × Y₂ → ℝ≥0∞) (p.1, (p.2, y₂))) :=
      (measurable_one.indicator hE).comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    have hfE_swap : Measurable (Function.uncurry fun (p : Y₁ × X) (y₂ : Y₂) ↦
        E.indicator (1 : X × Y₁ × Y₂ → ℝ≥0∞) (p.2, (p.1, y₂))) :=
      (measurable_one.indicator hE).comp
        (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd))
    have hlhs : (μ ⊗ₘ (κ₁ ⊗ₖ κ₂)) E =
        ∫⁻ y₁, (∫⁻ p, E.indicator 1 (p.1, (y₁, p.2)) ∂((post y₁) ⊗ₘ
          (κ₂'.comap (fun x ↦ (y₁, x)) (measurable_const.prodMk measurable_id)))) ∂(κ₁ ∘ₘ μ) := by
      rw [Measure.compProd_apply hE]
      have h1 : ∀ x : X, ((κ₁ ⊗ₖ κ₂) x) (Prod.mk x ⁻¹' E) =
          ∫⁻ y₁, ∫⁻ y₂, E.indicator 1 (x, (y₁, y₂)) ∂(κ₂ (x, y₁)) ∂(κ₁ x) := fun x ↦ by
        rw [← lintegral_indicator_one (measurable_prodMk_left hE),
          ProbabilityTheory.Kernel.lintegral_compProd κ₁ κ₂ x
            (measurable_one.indicator (measurable_prodMk_left hE))]
        exact lintegral_congr fun y₁ ↦ lintegral_congr fun y₂ ↦ by
          by_cases h : (x, (y₁, y₂)) ∈ E <;> simp [h]
      simp_rw [h1]
      have hswap_int :
          ∫⁻ p : X × Y₁, ∫⁻ y₂, E.indicator 1 (p.1, (p.2, y₂)) ∂(κ₂ p) ∂(μ ⊗ₘ κ₁) =
            ∫⁻ q : Y₁ × X, ∫⁻ y₂, E.indicator 1 (q.2, (q.1, y₂)) ∂(κ₂' q)
              ∂(Measure.map Prod.swap (μ ⊗ₘ κ₁)) := by
        rw [lintegral_map (Measurable.lintegral_kernel_prod_right (κ := κ₂') hfE_swap)
          measurable_swap]; rfl
      rw [← Measure.lintegral_compProd (Measurable.lintegral_kernel_prod_right hfE'),
        hswap_int, ← hpost,
        Measure.lintegral_compProd (Measurable.lintegral_kernel_prod_right (κ := κ₂') hfE_swap)]
      refine lintegral_congr fun y₁ ↦ ?_; symm
      rw [Measure.lintegral_compProd
        (f := fun p : X × Y₂ ↦ E.indicator (1 : X × Y₁ × Y₂ → ℝ≥0∞) (p.1, (y₁, p.2)))
        ((measurable_one.indicator hE).comp
          (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))]; rfl
    have hrhs : ((C₁ * C₂) • (μ.prod Q₁₂)) E =
        C₂ * (C₁ * ∫⁻ p, ∫⁻ y₂, E.indicator 1 (p.1, (p.2, y₂)) ∂(Q₂ p.2) ∂(μ.prod Q₁)) := by
      rw [_root_.smul_apply, smul_eq_mul, ← lintegral_indicator_one hE,
        lintegral_prod _ (measurable_one.indicator hE).aemeasurable, mul_comm C₁ C₂, mul_assoc]
      congr 2
      have h_inner : ∀ x : X, ∫⁻ y, E.indicator 1 (x, y) ∂(Q₁ ⊗ₘ Q₂) =
          ∫⁻ y₁, ∫⁻ y₂, E.indicator 1 (x, (y₁, y₂)) ∂(Q₂ y₁) ∂Q₁ := fun _ ↦
        Measure.lintegral_compProd
          ((measurable_one.indicator hE).comp (measurable_const.prodMk measurable_id))
      rw [show Q₁₂ = Q₁ ⊗ₘ Q₂ from rfl]; simp_rw [h_inner]
      exact (lintegral_prod _ (Measurable.lintegral_kernel_prod_right
        (κ := Q₂.comap Prod.snd measurable_snd) hfE').aemeasurable).symm
    rw [hlhs, hrhs]
    have hm_q2 : Measurable (Function.uncurry fun (y₁ : Y₁) (x : X) ↦
        ∫⁻ y₂, E.indicator (1 : X × Y₁ × Y₂ → ℝ≥0∞) (x, (y₁, y₂)) ∂(Q₂ y₁)) :=
      Measurable.lintegral_kernel_prod_right (κ := Q₂.comap Prod.fst measurable_fst) hfE_swap
    have hstep1 :
        ∫⁻ y₁, (∫⁻ p, E.indicator 1 (p.1, (y₁, p.2)) ∂((post y₁) ⊗ₘ
          (κ₂'.comap (fun x ↦ (y₁, x)) (measurable_const.prodMk measurable_id)))) ∂(κ₁ ∘ₘ μ) ≤
          C₂ * ∫⁻ y₁, ∫⁻ x, ∫⁻ y₂, E.indicator 1 (x, (y₁, y₂)) ∂(Q₂ y₁) ∂(post y₁) ∂(κ₁ ∘ₘ μ) := by
      rw [← lintegral_const_mul C₂ (Measurable.lintegral_kernel_prod_right (κ := post) hm_q2)]
      refine lintegral_mono_ae (hdom₂.mono fun y₁ hy₁ ↦ ?_)
      calc ∫⁻ p, E.indicator 1 (p.1, (y₁, p.2)) ∂((post y₁) ⊗ₘ
              (κ₂'.comap (fun x ↦ (y₁, x)) (measurable_const.prodMk measurable_id)))
          ≤ ∫⁻ p, E.indicator 1 (p.1, (y₁, p.2)) ∂(C₂ • ((post y₁).prod (Q₂ y₁))) :=
            lintegral_mono' hy₁ le_rfl
        _ = C₂ * ∫⁻ x, ∫⁻ y₂, E.indicator 1 (x, (y₁, y₂)) ∂(Q₂ y₁) ∂(post y₁) := by
            rw [lintegral_smul_measure,
              lintegral_prod
                (fun p : X × Y₂ ↦ E.indicator (1 : X × Y₁ × Y₂ → ℝ≥0∞) (p.1, (y₁, p.2)))
                ((measurable_one.indicator hE).comp
                  (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable]
            simp [smul_eq_mul]
    have hstep2 :
        ∫⁻ y₁, ∫⁻ x, ∫⁻ y₂, E.indicator 1 (x, (y₁, y₂)) ∂(Q₂ y₁) ∂(post y₁) ∂(κ₁ ∘ₘ μ) ≤
          C₁ * ∫⁻ p, ∫⁻ y₂, E.indicator 1 (p.1, (p.2, y₂)) ∂(Q₂ p.2) ∂(μ.prod Q₁) := by
      have hm_inner : Measurable fun p : Y₁ × X ↦
          ∫⁻ y₂, E.indicator 1 (p.2, (p.1, y₂)) ∂(Q₂ p.1) := hm_q2
      rw [← Measure.lintegral_compProd hm_inner, hpost, lintegral_map hm_inner measurable_swap]
      exact (lintegral_mono' hdom₁ le_rfl).trans_eq (lintegral_smul_measure _ _)
    exact hstep1.trans (mul_le_mul_of_nonneg_left hstep2 zero_le)
  have hC12 : C₁ * C₂ = EReal.exp ((c₁ + c₂ : ℝ≥0∞) : EReal) := by
    simp only [C₁, C₂, EReal.coe_ennreal_add, EReal.exp_add]
  rw [hC12] at hdom₁₂
  calc maximalLeakage μ (κ₁ ⊗ₖ κ₂)
      ≤ maxDiv (μ ⊗ₘ (κ₁ ⊗ₖ κ₂)) (μ.prod Q₁₂) :=
        maximalLeakage_le_of_isProbabilityMeasure μ (κ₁ ⊗ₖ κ₂) Q₁₂
    _ ≤ c₁ + c₂ := (maxDiv_le_iff (ENNReal.add_ne_top.2 ⟨hc₁, hc₂⟩)).2 hdom₁₂
    _ = (maximalLeakage μ κ₁ + c₂) + (δ : ℝ≥0∞) := by simp [c₁]; ac_rfl

private lemma nonempty_of_isProbabilityMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : Nonempty X := by
  by_contra h
  have hemp : IsEmpty X := not_nonempty_iff.1 h
  have h0 : μ Set.univ = 0 := by simp [Set.univ_eq_empty_iff.2 hemp]
  exact one_ne_zero ((measure_univ (μ := μ)).symm.trans h0)

/-- **Two-variable chain rule for maximal leakage**: for an input probability measure $\mu$ on a
nonempty standard Borel space $X$ and Markov kernels $\kappa_1 : X \to Y_1$ ($Y_1$ countable with
measurable singletons), $\kappa_2 : X \times Y_1 \to Y_2$,
$\mathcal{L}(X \to (Y_1, Y_2)) \le \mathcal{L}(X \to Y_1) + \mathcal{L}(X \to Y_2 \mid Y_1)$. -/
theorem maximalLeakage_compProd_le {X Y₁ Y₂ : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace Y₁] [Countable Y₁] [MeasurableSingletonClass Y₁]
    [MeasurableSpace Y₂] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ₁ : ProbabilityTheory.Kernel X Y₁) [ProbabilityTheory.IsMarkovKernel κ₁]
    (κ₂ : ProbabilityTheory.Kernel (X × Y₁) Y₂) [ProbabilityTheory.IsMarkovKernel κ₂] :
    maximalLeakage μ (κ₁ ⊗ₖ κ₂) ≤
      maximalLeakage μ κ₁ +
        condMaximalLeakage (κ₁ ∘ₘ μ) (κ₁†μ) (κ₂.comap Prod.swap measurable_swap) := by
  set L₂ : ℝ≥0∞ := condMaximalLeakage (κ₁ ∘ₘ μ) (κ₁†μ) (κ₂.comap Prod.swap measurable_swap)
  rcases eq_or_ne L₂ ∞ with hL₂ | hL₂
  · rw [hL₂, add_top]; exact le_top
  obtain ⟨y₁₀⟩ := nonempty_of_isProbabilityMeasure (κ₁ (Classical.arbitrary X))
  obtain ⟨y₂₀⟩ := nonempty_of_isProbabilityMeasure (κ₂ (Classical.arbitrary X, y₁₀))
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  set c₂ : ℝ≥0∞ := L₂ + (δ : ℝ≥0∞)
  have hc₂ : c₂ ≠ ∞ := ENNReal.add_ne_top.2 ⟨hL₂, ENNReal.coe_ne_top⟩
  have hae : ∀ᵐ y₁ ∂(κ₁ ∘ₘ μ),
      ∃ q : Measure Y₂, IsProbabilityMeasure q ∧
        maxDiv (((κ₁†μ) y₁) ⊗ₘ
          ((κ₂.comap Prod.swap measurable_swap).comap (fun x ↦ (y₁, x))
            (measurable_const.prodMk measurable_id)))
          (((κ₁†μ) y₁).prod q) ≤ c₂ := by
    filter_upwards [ENNReal.ae_le_essSup
      (condMaximalLeakageAt (κ₁†μ) (κ₂.comap Prod.swap measurable_swap)) (μ := κ₁ ∘ₘ μ)]
      with y₁ hy₁
    have hlt : sibsonMutualInfo ⊤ ((κ₁†μ) y₁)
        ((κ₂.comap Prod.swap measurable_swap).comap (fun x ↦ (y₁, x))
          (measurable_const.prodMk measurable_id)) < c₂ :=
      hy₁.trans_lt (ENNReal.lt_add_right hL₂ (ENNReal.coe_pos.2 hδ).ne')
    rw [sibsonMutualInfo_def ⊤, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨q, hq, rfl⟩, hq_lt⟩ := hlt
    exact ⟨q, hq, by simpa [renyiDiv_top] using hq_lt.le⟩
  classical
  let Q₂ : ProbabilityTheory.Kernel Y₁ Y₂ :=
    ⟨fun y₁ ↦ if h : ∃ q : Measure Y₂, IsProbabilityMeasure q ∧
        maxDiv (((κ₁†μ) y₁) ⊗ₘ
          ((κ₂.comap Prod.swap measurable_swap).comap (fun x ↦ (y₁, x))
            (measurable_const.prodMk measurable_id)))
          (((κ₁†μ) y₁).prod q) ≤ c₂
      then h.choose else Measure.dirac y₂₀, measurable_of_countable _⟩
  have hQ₂_markov : ProbabilityTheory.IsMarkovKernel Q₂ := ⟨fun y₁ ↦ by
    dsimp [Q₂]; split_ifs with h
    · exact h.choose_spec.1
    · infer_instance⟩
  have hQ₂_ae : ∀ᵐ y₁ ∂(κ₁ ∘ₘ μ),
      maxDiv (((κ₁†μ) y₁) ⊗ₘ
        ((κ₂.comap Prod.swap measurable_swap).comap (fun x ↦ (y₁, x))
          (measurable_const.prodMk measurable_id)))
        (((κ₁†μ) y₁).prod (Q₂ y₁)) ≤ c₂ := by
    filter_upwards [hae] with y₁ hy₁
    dsimp [Q₂]; rw [dite_eq_left hy₁]; exact hy₁.choose_spec.2
  exact (maximalLeakage_compProd_le_of_kernel μ κ₁ κ₂ (κ₁†μ)
    ProbabilityTheory.compProd_posterior_eq_map_swap Q₂ hc₂ hQ₂_ae).trans_eq
    (by simp [c₂, add_assoc])

private lemma measurable_finSnoc {Y : ℕ → Type*} [∀ i, MeasurableSpace (Y i)] (n : ℕ) :
    Measurable (fun p : ((j : Fin n) → Y j) × Y n ↦
      Fin.snoc (α := fun j : Fin (n + 1) ↦ Y j.val) p.1 p.2) := by
  refine Measurable.of_eval fun j ↦ ?_
  refine Fin.lastCases ?_ ?_ j
  · simpa using measurable_snd
  · intro i
    have hcomp :
        (fun p : ((j : Fin n) → Y j) × Y n ↦
          Fin.snoc (α := fun j : Fin (n + 1) ↦ Y j.val) p.1 p.2 i.castSucc) =
          fun p ↦ p.1 i := by
      ext p; simp [Fin.snoc_castSucc]
    rw [hcomp]
    exact (measurable_pi_apply i).comp measurable_fst

/-- **Inductive $n$-step trajectory Markov kernel**: given step kernels
$\kappa_i : X \times \prod_{j < i} Y_j \to Y_i$, `trajKernel κ n` is the Markov kernel from $X$ to
$\prod_{j < n} Y_j$ generating the prefix trajectory of length $n$. -/
noncomputable def trajKernel {X : Type*} [MeasurableSpace X]
    {Y : ℕ → Type*} [∀ i, MeasurableSpace (Y i)]
    (κ : (i : ℕ) → ProbabilityTheory.Kernel (X × ((j : Fin i) → Y j)) (Y i)) :
    (n : ℕ) → ProbabilityTheory.Kernel X ((j : Fin n) → Y j)
  | 0 => ProbabilityTheory.Kernel.deterministic (fun _ j ↦ Fin.elim0 j)
      (Measurable.of_eval fun j ↦ Fin.elim0 j)
  | n + 1 => (trajKernel κ n ⊗ₖ κ n).map
      (fun p ↦ Fin.snoc (α := fun j : Fin (n + 1) ↦ Y j.val) p.1 p.2)

/-- Base case `n = 0` of `trajKernel`. -/
theorem trajKernel_zero {X : Type*} [MeasurableSpace X]
    {Y : ℕ → Type*} [∀ i, MeasurableSpace (Y i)]
    (κ : (i : ℕ) → ProbabilityTheory.Kernel (X × ((j : Fin i) → Y j)) (Y i)) :
    trajKernel κ 0 =
      ProbabilityTheory.Kernel.deterministic (fun _ j ↦ Fin.elim0 j)
        (Measurable.of_eval fun j ↦ Fin.elim0 j) :=
  (rfl)

/-- Inductive step `n + 1` of `trajKernel`. -/
theorem trajKernel_succ {X : Type*} [MeasurableSpace X]
    {Y : ℕ → Type*} [∀ i, MeasurableSpace (Y i)]
    (κ : (i : ℕ) → ProbabilityTheory.Kernel (X × ((j : Fin i) → Y j)) (Y i)) (n : ℕ) :
    trajKernel κ (n + 1) =
      (trajKernel κ n ⊗ₖ κ n).map
        (fun p ↦ Fin.snoc (α := fun j : Fin (n + 1) ↦ Y j.val) p.1 p.2) :=
  (rfl)

/-- Each finite-horizon trajectory kernel `trajKernel κ n` is a Markov kernel. -/
instance isMarkovKernel_trajKernel {X : Type*} [MeasurableSpace X]
    {Y : ℕ → Type*} [∀ i, MeasurableSpace (Y i)]
    (κ : (i : ℕ) → ProbabilityTheory.Kernel (X × ((j : Fin i) → Y j)) (Y i))
    [∀ i, ProbabilityTheory.IsMarkovKernel (κ i)] (n : ℕ) :
    ProbabilityTheory.IsMarkovKernel (trajKernel κ n) := by
  induction n with
  | zero => rw [trajKernel_zero]; infer_instance
  | succ n ih =>
    rw [trajKernel_succ]
    exact ProbabilityTheory.Kernel.IsMarkovKernel.map _ (measurable_finSnoc n)

private lemma maximalLeakage_trajKernel_zero {X : Type*} [MeasurableSpace X]
    {Y : ℕ → Type*} [∀ i, MeasurableSpace (Y i)] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : (i : ℕ) → ProbabilityTheory.Kernel (X × ((j : Fin i) → Y j)) (Y i)) :
    maximalLeakage μ (trajKernel κ 0) = 0 := by
  rw [trajKernel_zero, maximalLeakage_eq_zero_iff]
  refine Measure.ext_prod fun {A B} hA _ ↦ ?_
  have hsub : Subsingleton ((j : Fin 0) → Y j) := ⟨fun a b ↦ funext fun j ↦ Fin.elim0 j⟩
  rcases Set.eq_empty_or_nonempty B with rfl | ⟨b₀, hb₀⟩
  · simp
  · have hB_univ : B = Set.univ := Set.eq_univ_of_forall fun b ↦ Subsingleton.elim b b₀ ▸ hb₀
    rw [hB_univ, Measure.compProd_apply_prod hA MeasurableSet.univ, Measure.prod_prod]; simp

/-- **$n$-variable inductive chain rule for maximal leakage (general measurable spaces)**:
for an input probability measure $\mu$ on a nonempty standard Borel space $X$, step Markov kernels
$\kappa_i : X \times \prod_{j < i} Y_j \to Y_i$, and conditional dominating Markov kernels
$Q_i : \prod_{j < i} Y_j \to Y_i$ with bounds $c_i < \infty$,
$\mathcal{L}(X \to Y^{n}) \le \sum_{i < n} c_i$. -/
theorem maximalLeakage_pi_le_of_kernel {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] {Y : ℕ → Type*} [∀ i, MeasurableSpace (Y i)]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : (i : ℕ) → ProbabilityTheory.Kernel (X × ((j : Fin i) → Y j)) (Y i))
    [∀ i, ProbabilityTheory.IsMarkovKernel (κ i)]
    (Q : (i : ℕ) → ProbabilityTheory.Kernel ((j : Fin i) → Y j) (Y i))
    [∀ i, ProbabilityTheory.IsMarkovKernel (Q i)]
    (c : ℕ → ℝ≥0∞) (hc : ∀ i, c i ≠ ∞)
    (hQ : ∀ i, ∀ᵐ y : (j : Fin i) → Y j ∂((trajKernel κ i) ∘ₘ μ),
      maxDiv ((((trajKernel κ i)†μ) y) ⊗ₘ
        (((κ i).comap Prod.swap measurable_swap).comap (fun x ↦ (y, x))
          (measurable_const.prodMk measurable_id)))
        ((((trajKernel κ i)†μ) y).prod (Q i y)) ≤ c i)
    (n : ℕ) :
    maximalLeakage μ (trajKernel κ n) ≤ ∑ i : Fin n, c i := by
  induction n with
  | zero => simp [maximalLeakage_trajKernel_zero]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, trajKernel_succ]
    calc maximalLeakage μ
          ((trajKernel κ n ⊗ₖ κ n).map
            (fun p ↦ Fin.snoc (α := fun j : Fin (n + 1) ↦ Y j.val) p.1 p.2))
        ≤ maximalLeakage μ (trajKernel κ n ⊗ₖ κ n) :=
          maximalLeakage_map_le μ (trajKernel κ n ⊗ₖ κ n) (measurable_finSnoc n)
      _ ≤ maximalLeakage μ (trajKernel κ n) + c n :=
          maximalLeakage_compProd_le_of_kernel μ (trajKernel κ n) (κ n) ((trajKernel κ n)†μ)
            ProbabilityTheory.compProd_posterior_eq_map_swap (Q n) (hc n) (hQ n)
      _ ≤ (∑ i : Fin n, c i.val) + c n := add_le_add ih le_rfl

/-- **$n$-variable inductive chain rule for maximal leakage (countable alphabets)**:
for an input probability measure $\mu$ on a nonempty standard Borel space $X$ and step kernels
$\kappa_i : X \times \prod_{j < i} Y_j \to Y_i$ with countable discrete alphabets $Y_i$,
$\mathcal{L}(X \to Y^{n}) \le \sum_{i < n} \mathcal{L}(X \to Y_i \mid Y^{i})$. -/
theorem maximalLeakage_pi_le {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {Y : ℕ → Type*} [∀ i, MeasurableSpace (Y i)] [∀ i, Countable (Y i)]
    [∀ i, MeasurableSingletonClass (Y i)]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : (i : ℕ) → ProbabilityTheory.Kernel (X × ((j : Fin i) → Y j)) (Y i))
    [∀ i, ProbabilityTheory.IsMarkovKernel (κ i)] (n : ℕ) :
    maximalLeakage μ (trajKernel κ n) ≤
      ∑ i : Fin n,
        condMaximalLeakage ((trajKernel κ i.val) ∘ₘ μ) ((trajKernel κ i.val)†μ)
          ((κ i.val).comap Prod.swap measurable_swap) := by
  induction n with
  | zero => simp [maximalLeakage_trajKernel_zero]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, trajKernel_succ]
    exact (maximalLeakage_map_le μ (trajKernel κ n ⊗ₖ κ n) (measurable_finSnoc n)).trans
      ((maximalLeakage_compProd_le μ (trajKernel κ n) (κ n)).trans (add_le_add ih le_rfl))

/-- **Markov conditioning reduction**: if a conditional kernel
$\kappa : H \times Z_{\mathrm{full}} \to Y$ depends on $(h, z)$ only through $(\pi(h), \rho(z))$,
$\rho_* \mu_h = \mu_w(\pi(h))$ for $\nu_H$-almost every $h$, and
$w \mapsto \mathcal{L}(Z_t \to Y \mid W = w)$ is measurable, then conditional maximal leakage
reduces to conditioning on $W = \pi(H)$ with input $Z_t = \rho(Z_{\mathrm{full}})$. -/
theorem condMaximalLeakage_of_markov {H W Z_full Z_t Y : Type*}
    [MeasurableSpace H] [MeasurableSpace W]
    [MeasurableSpace Z_full] [MeasurableSpace Z_t] [MeasurableSpace Y]
    (νH : Measure H) (μh : H → Measure Z_full) (μw : W → Measure Z_t)
    (κ : ProbabilityTheory.Kernel (H × Z_full) Y)
    (κ₀ : ProbabilityTheory.Kernel (W × Z_t) Y) [ProbabilityTheory.IsMarkovKernel κ₀]
    {π : H → W} (hπ : Measurable π) {ρ : Z_full → Z_t} (hρ : Measurable ρ)
    (hκ : ∀ h z, κ (h, z) = κ₀ (π h, ρ z))
    (hprob : ∀ᵐ h ∂νH, IsProbabilityMeasure (μh h))
    (hind : ∀ᵐ h ∂νH, (μh h).map ρ = μw (π h))
    (hm_w : Measurable (condMaximalLeakageAt μw κ₀)) :
    condMaximalLeakage νH μh κ = condMaximalLeakage (νH.map π) μw κ₀ := by
  have hae_slice : ∀ᵐ h ∂νH,
      condMaximalLeakageAt μh κ h = condMaximalLeakageAt μw κ₀ (π h) := by
    filter_upwards [hprob, hind] with h hh_prob hh_ind
    have : IsProbabilityMeasure (μh h) := hh_prob
    have hslice :
        κ.comap (fun z ↦ (h, z)) (measurable_const.prodMk measurable_id) =
          (κ₀.comap (fun zt ↦ (π h, zt)) (measurable_const.prodMk measurable_id)).comap ρ hρ := by
      ext z
      simp [ProbabilityTheory.Kernel.comap_apply, hκ h z]
    rw [condMaximalLeakageAt_def, hslice,
      maximalLeakage_comap_eq_map (μh h)
        (κ₀.comap (fun zt ↦ (π h, zt)) (measurable_const.prodMk measurable_id)) hρ,
      hh_ind, condMaximalLeakageAt_def]
  refine le_antisymm ?_ ?_
  · refine condMaximalLeakage_le_of_ae_le ?_
    have hset : MeasurableSet
        {w : W | ¬ condMaximalLeakageAt μw κ₀ w ≤ condMaximalLeakage (νH.map π) μw κ₀} :=
      (measurableSet_le hm_w measurable_const).compl
    have hae_pull : ∀ᵐ h ∂νH,
        condMaximalLeakageAt μw κ₀ (π h) ≤ condMaximalLeakage (νH.map π) μw κ₀ := by
      rw [ae_iff,
        show {h : H | ¬ condMaximalLeakageAt μw κ₀ (π h) ≤ condMaximalLeakage (νH.map π) μw κ₀} =
          π ⁻¹' {w : W | ¬ condMaximalLeakageAt μw κ₀ w ≤ condMaximalLeakage (νH.map π) μw κ₀}
          from rfl,
        ← Measure.map_apply hπ hset]
      exact ae_iff.1 (ENNReal.ae_le_essSup _)
    filter_upwards [hae_slice, hae_pull] with h hh_eq hh_le
    exact hh_eq.le.trans hh_le
  · refine condMaximalLeakage_le_of_ae_le ?_
    have hset : MeasurableSet
        {w : W | ¬ condMaximalLeakageAt μw κ₀ w ≤ condMaximalLeakage νH μh κ} :=
      (measurableSet_le hm_w measurable_const).compl
    rw [ae_iff, Measure.map_apply hπ hset]
    have hpre_eq :
        π ⁻¹' {w : W | ¬ condMaximalLeakageAt μw κ₀ w ≤ condMaximalLeakage νH μh κ} =
          {h : H | ¬ condMaximalLeakageAt μw κ₀ (π h) ≤ condMaximalLeakage νH μh κ} := rfl
    rw [hpre_eq, ← ae_iff]
    filter_upwards [hae_slice, ENNReal.ae_le_essSup (condMaximalLeakageAt μh κ) (μ := νH)]
      with h hh_eq hh_le
    exact hh_eq.symm.le.trans hh_le

end ConditionalAndChainRule

/-! ### Operational MAP-guessing characterization on finite alphabets -/

section OperationalCharacterization

/-- **MAP-guessing gain ratio** for a discrete channel $\kappa : X \to Y$ with input law $\mu$
and an auxiliary randomized target $U \in \mathrm{Fin}\,k$ generated by Markov kernel
$\eta : X \to \mathrm{Fin}\,k$:
$$
  \frac{\sum_{y \in Y} \sup_{u \in \mathrm{Fin}\,k} P_{Y,U}(\{(y, u)\})}
       {\sup_{u \in \mathrm{Fin}\,k} P_U(\{u\})}.
$$ -/
noncomputable def mapGuessingRatio {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] (μ : Measure X) (κ : ProbabilityTheory.Kernel X Y)
    (k : ℕ) (η : ProbabilityTheory.Kernel X (Fin k)) : ℝ≥0∞ :=
  (∑ y : Y, ⨆ u : Fin k, ∑ x : X, μ {x} * κ x {y} * η x {u}) / (⨆ u : Fin k, (η ∘ₘ μ) {u})

/-- Definition equation for `mapGuessingRatio`. -/
theorem mapGuessingRatio_def {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] (μ : Measure X) (κ : ProbabilityTheory.Kernel X Y)
    (k : ℕ) (η : ProbabilityTheory.Kernel X (Fin k)) :
    mapGuessingRatio μ κ k η =
      (∑ y : Y, ⨆ u : Fin k, ∑ x : X, μ {x} * κ x {y} * η x {u}) /
        (⨆ u : Fin k, (η ∘ₘ μ) {u}) := (rfl)

/-- **Operational maximal leakage** on finite discrete spaces: the logarithm of the supremum
multiplicative MAP-guessing gain over all finite auxiliary targets $U \in \mathrm{Fin}\,k$
($k \ge 1$) and Markov kernels $\eta : X \to \mathrm{Fin}\,k$. -/
noncomputable def operationalMaximalLeakage {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] (μ : Measure X) (κ : ProbabilityTheory.Kernel X Y) : ℝ≥0∞ :=
  (ENNReal.log (⨆ (k : ℕ) (_ : 1 ≤ k) (η : ProbabilityTheory.Kernel X (Fin k))
    (_ : ProbabilityTheory.IsMarkovKernel η), mapGuessingRatio μ κ k η)).toENNReal

/-- Definition equation for `operationalMaximalLeakage`. -/
theorem operationalMaximalLeakage_def {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] (μ : Measure X) (κ : ProbabilityTheory.Kernel X Y) :
    operationalMaximalLeakage μ κ =
      (ENNReal.log (⨆ (k : ℕ) (_ : 1 ≤ k) (η : ProbabilityTheory.Kernel X (Fin k))
        (_ : ProbabilityTheory.IsMarkovKernel η), mapGuessingRatio μ κ k η)).toENNReal := (rfl)

/-- **Pointwise conditional MAP-guessing ratio** at conditioning value $z \in Z$. -/
noncomputable def condMapGuessingRatio {Z X Y : Type*} [MeasurableSpace Z]
    [Fintype X] [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    (μz : Z → Measure X) (κ : ProbabilityTheory.Kernel (Z × X) Y) (z : Z)
    (k : ℕ) (η : ProbabilityTheory.Kernel X (Fin k)) : ℝ≥0∞ :=
  mapGuessingRatio (μz z) (κ.comap (fun x ↦ (z, x)) (measurable_const.prodMk measurable_id)) k η

/-- **Operational conditional maximal leakage** $\mathcal{L}^{\mathrm{op}}(X \to Y \mid Z)$:
the $\nu_Z$-essential supremum of the operational maximal leakage of the conditioned channels. -/
noncomputable def operationalCondMaximalLeakage {Z X Y : Type*} [MeasurableSpace Z]
    [Fintype X] [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    (νZ : Measure Z) (μz : Z → Measure X) (κ : ProbabilityTheory.Kernel (Z × X) Y) : ℝ≥0∞ :=
  essSup (fun z ↦ operationalMaximalLeakage (μz z)
    (κ.comap (fun x ↦ (z, x)) (measurable_const.prodMk measurable_id))) νZ

private lemma sum_univ_singleton {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) :
    ∑ x : X, μ {x} = μ Set.univ := by
  simp

private lemma comp_map_singleton {X U : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace U] [MeasurableSingletonClass U]
    (μ : Measure X) (η : ProbabilityTheory.Kernel X U) (u : U) :
    (η ∘ₘ μ) {u} = ∑ x : X, μ {x} * η x {u} := by
  rw [Measure.bind_apply (measurableSet_singleton u) (ProbabilityTheory.Kernel.aemeasurable η),
    lintegral_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

private lemma finite_essSup_eq_iSup {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) (φ : X → ℝ≥0∞) :
    essSup φ μ = ⨆ x : X, if μ {x} = 0 then 0 else φ x := by
  cases nonempty_fintype X
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup_le fun x ↦ ?_)
  · rw [Filter.EventuallyLE, ae_iff,
      ← Set.coe_toFinset {a | ¬ φ a ≤ ⨆ x', if μ {x'} = 0 then 0 else φ x'},
      ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, not_le] at hx
    by_contra hμx
    have h1 : φ x ≤ ⨆ x', if μ {x'} = 0 then 0 else φ x' := by
      simpa [hμx] using le_iSup (fun x' : X ↦ if μ {x'} = 0 then 0 else φ x') x
    exact not_lt.2 h1 hx
  · split_ifs with hx
    · exact bot_le
    · by_contra! hlt
      exact hx (measure_mono_null (Set.singleton_subset_iff.2 (not_le.2 hlt))
        (ae_iff.1 (ENNReal.ae_le_essSup φ)))

private lemma one_le_sum_iSup_kernel {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ] :
    1 ≤ ∑ y : Y, ⨆ x : X, if μ {x} = 0 then 0 else κ x {y} := by
  cases nonempty_fintype X
  set ψ : Y → ℝ≥0∞ := fun y ↦ ⨆ x : X, if μ {x} = 0 then 0 else κ x {y}
  calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
    _ = ∑ x : X, μ {x} * κ x Set.univ := by simp
    _ = ∑ y : Y, ∑ x : X, μ {x} * κ x {y} := by
          simp_rw [← sum_univ_singleton (κ _), Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ y : Y, ψ y := Finset.sum_le_sum fun y _ ↦ by
          calc ∑ x : X, μ {x} * κ x {y}
              ≤ ∑ x : X, μ {x} * ψ y := Finset.sum_le_sum fun x _ ↦ by
                  by_cases hx : μ {x} = 0
                  · simp [hx]
                  · refine mul_le_mul_right ?_ (μ {x})
                    simpa [hx] using le_iSup (fun x' : X ↦ if μ {x'} = 0 then 0 else κ x' {y}) x
            _ = (∑ x : X, μ {x}) * ψ y := (Finset.sum_mul _ _ _).symm
            _ = ψ y := by simp

private lemma maximalLeakage_eq_log_sum_iSup {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ] :
    maximalLeakage μ κ =
      (ENNReal.log (∑ y : Y, ⨆ x : X, if μ {x} = 0 then 0 else κ x {y})).toENNReal := by
  cases nonempty_fintype X
  set ψ : Y → ℝ≥0∞ := fun y ↦ ⨆ x : X, if μ {x} = 0 then 0 else κ x {y}
  set Z : ℝ≥0∞ := ∑ y : Y, ψ y
  have hψ_le1 : ∀ y : Y, ψ y ≤ 1 := fun y ↦ iSup_le fun x ↦ by
    split_ifs
    · exact bot_le
    · exact (measure_mono (Set.subset_univ _)).trans_eq (measure_univ (μ := κ x))
  have hZ_lt_top : Z < ∞ :=
    ENNReal.sum_lt_top.2 fun y _ ↦ (hψ_le1 y).trans_lt ENNReal.one_lt_top
  have hZ_ge1 : 1 ≤ Z := one_le_sum_iSup_kernel μ κ
  have hκ_dens : ∀ x : X,
      κ x = Measure.count.withDensity (fun y ↦ ENNReal.ofReal (κ x {y}).toReal) := by
    intro x; ext s _
    rw [withDensity_apply _ (MeasurableSet.of_discrete), lintegral_fintype]
    have h1 : ∀ y : Y, ENNReal.ofReal (κ x {y}).toReal * (Measure.count.restrict s) {y} =
        (κ x).restrict s {y} := fun y ↦ by
      rw [ENNReal.ofReal_toReal (measure_lt_top (κ x) {y}).ne,
        Measure.restrict_apply (measurableSet_singleton y),
        Measure.restrict_apply (measurableSet_singleton y)]
      by_cases hy : y ∈ s <;> simp [hy]
    simp_rw [h1, sum_univ_singleton, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  have hg_eq : ∀ y : Y,
      ENNReal.ofReal (ψ y).toReal = essSup (fun x ↦ ENNReal.ofReal (κ x {y}).toReal) μ := by
    intro y
    rw [ENNReal.ofReal_toReal ((hψ_le1 y).trans_lt ENNReal.one_lt_top).ne, finite_essSup_eq_iSup]
    refine iSup_congr fun x ↦ ?_
    split_ifs with hx
    · rfl
    · exact (ENNReal.ofReal_toReal (measure_lt_top (κ x) {y}).ne).symm
  have hZ_sum :
      ∫⁻ y : Y, ENNReal.ofReal (ψ y).toReal ∂Measure.count = ENNReal.ofReal Z.toReal := by
    rw [lintegral_fintype, ENNReal.ofReal_toReal hZ_lt_top.ne]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [ENNReal.ofReal_toReal ((hψ_le1 y).trans_lt ENNReal.one_lt_top).ne]
  have hZ_pos : 0 < Z.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hZ_ge1).ne' hZ_lt_top.ne
  rw [maximalLeakage_eq_of_hasDensity μ κ Measure.count (measurable_of_finite _) hκ_dens
    (measurable_of_finite _) hg_eq hZ_pos hZ_sum]
  conv_rhs => rw [← ENNReal.ofReal_toReal hZ_lt_top.ne]
  rw [ENNReal.log_ofReal_of_pos hZ_pos, EReal.real_coe_toENNReal]

/-- **Operational characterization of maximal leakage on finite alphabets** (Issa–Wagner–Kamath):
for every input probability distribution $\mu$ and Markov kernel $\kappa$ on finite discrete
alphabets $X, Y$, the Rényi-Sibson maximal leakage $\mathcal{L}(X \to Y) = I_\infty(\mu, \kappa)$
equals the supremum logarithmic MAP-guessing gain $\mathcal{L}^{\mathrm{op}}(X \to Y)$ over all
finite auxiliary variables $U$ correlated with $X$. -/
theorem maximalLeakage_eq_operationalMaximalLeakage {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ] :
    maximalLeakage μ κ = operationalMaximalLeakage μ κ := by
  classical
  rw [maximalLeakage_eq_log_sum_iSup, operationalMaximalLeakage_def]
  congr 2
  set ψ : Y → ℝ≥0∞ := fun y ↦ ⨆ x : X, if μ {x} = 0 then 0 else κ x {y}
  set Z : ℝ≥0∞ := ∑ y : Y, ψ y
  have hψ_le1 : ∀ y : Y, ψ y ≤ 1 := fun y ↦ iSup_le fun x ↦ by
    split_ifs
    · exact bot_le
    · exact (measure_mono (Set.subset_univ _)).trans_eq (measure_univ (μ := κ x))
  have hZ_lt_top : Z < ∞ :=
    ENNReal.sum_lt_top.2 fun y _ ↦ (hψ_le1 y).trans_lt ENNReal.one_lt_top
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
    let supp : Finset X := Finset.univ.filter fun x ↦ μ {x} ≠ 0
    have hsupp_ne : supp.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : μ Set.univ = 0 := by
        rw [← sum_univ_singleton]; refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_contra hx; have hmem : x ∈ supp := Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩
        simp [h] at hmem
      exact one_ne_zero ((measure_univ (μ := μ)).symm.trans h0)
    obtain ⟨x_min, hx_min_mem, hx_min_le⟩ :=
      Finset.exists_min_image supp (fun x ↦ (μ {x}).toReal) hsupp_ne
    have hpmin_pos : 0 < (μ {x_min}).toReal :=
      ENNReal.toReal_pos (Finset.mem_filter.1 hx_min_mem).2 (measure_lt_top μ _).ne
    set pmin : ℝ := (μ {x_min}).toReal
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 / pmin) * (Z.toReal / (δ : ℝ)))
    have hN_pos : 1 ≤ N := by
      by_contra h; have hN0 : N = 0 := Nat.eq_zero_of_not_pos h; subst hN0
      have hnn : 0 ≤ (2 / pmin) * (Z.toReal / (δ : ℝ)) := by positivity
      linarith
    let m : X → ℕ := fun x ↦ if μ {x} = 0 then 1 else max 1 (Nat.ceil ((N : ℝ) * (μ {x}).toReal))
    have hm_pos : ∀ x : X, 1 ≤ m x := fun x ↦ by dsimp [m]; split_ifs <;> simp
    let k : ℕ := Fintype.card (Σ x : X, Fin (m x))
    have hk_pos : 1 ≤ k := by
      have : Nonempty (Σ x : X, Fin (m x)) := ⟨⟨x₀, ⟨0, hm_pos x₀⟩⟩⟩; exact Fintype.card_pos
    let e : (Σ x : X, Fin (m x)) ≃ Fin k := Fintype.equivFin _
    let η : ProbabilityTheory.Kernel X (Fin k) :=
      ⟨fun x ↦ ((m x : ℝ≥0∞))⁻¹ •
          Measure.sum fun j : Fin (m x) ↦ Measure.dirac (e ⟨x, j⟩), measurable_of_finite _⟩
    have hη_eval : ∀ (x : X) (u : Fin k),
        η x {u} = if (e.symm u).1 = x then ((m x : ℝ≥0∞))⁻¹ else 0 := by
      intro x u
      change (((m x : ℝ≥0∞))⁻¹ •
        Measure.sum fun j : Fin (m x) ↦ Measure.dirac (e ⟨x, j⟩)) {u} = _
      rw [_root_.smul_apply, smul_eq_mul, Measure.sum_apply _ (measurableSet_singleton u),
        tsum_fintype]
      simp only [Measure.dirac_apply' _ (measurableSet_singleton u)]
      split_ifs with hx
      · subst hx; rw [Finset.sum_eq_single (e.symm u).2]
        · simp
        · intro j _ hjne
          have hne : e ⟨(e.symm u).1, j⟩ ≠ u := fun h ↦ hjne <|
            eq_of_heq (Sigma.mk.inj_iff.1 (e.injective (h.trans (e.apply_symm_apply u).symm))).2
          simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · rw [Finset.sum_eq_zero fun j _ ↦ ?_, mul_zero]
        have hne : e ⟨x, j⟩ ≠ u := fun h ↦ hx <|
          (congrArg Sigma.fst (e.injective (h.trans (e.apply_symm_apply u).symm))).symm
        simp [hne]
    have hη_markov : ProbabilityTheory.IsMarkovKernel η := ⟨fun x ↦ ⟨by
      change (((m x : ℝ≥0∞))⁻¹ •
        Measure.sum fun j : Fin (m x) ↦ Measure.dirac (e ⟨x, j⟩)) Set.univ = 1
      rw [_root_.smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
      simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (hm_pos x)))
        (ENNReal.natCast_ne_top (m x))⟩⟩
    have hcomp_eval : ∀ u : Fin k,
        (η ∘ₘ μ) {u} = μ {(e.symm u).1} * ((m (e.symm u).1 : ℝ≥0∞))⁻¹ := by
      intro u; rw [comp_map_singleton, Finset.sum_eq_single (e.symm u).1]
      · simp [hη_eval]
      · intro x _ hxne; simp [hη_eval, Ne.symm hxne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hN_ne0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hN_pos)
    have hdenom_le : (⨆ u : Fin k, (η ∘ₘ μ) {u}) ≤ ((N : ℝ≥0∞))⁻¹ := by
      refine iSup_le fun u ↦ ?_; rw [hcomp_eval]; set x := (e.symm u).1
      by_cases hx : μ {x} = 0
      · simp [hx]
      · have hle_ceil : ENNReal.ofReal ((N : ℝ) * (μ {x}).toReal) ≤ (m x : ℝ≥0∞) := by
          have hm_ge : ((N : ℝ) * (μ {x}).toReal) ≤ (m x : ℝ) := by
            dsimp [m]; simp only [hx, ↓reduceIte]
            exact (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right 1 _))
          exact (ENNReal.ofReal_le_ofReal hm_ge).trans_eq (ENNReal.ofReal_natCast (m x))
        have hm_ne0 : (m x : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (hm_pos x))
        rw [← ENNReal.ofReal_toReal (measure_lt_top μ _).ne, ← div_eq_mul_inv]
        refine (ENNReal.div_le_iff_le_mul (Or.inl hm_ne0) (Or.inl (ENNReal.natCast_ne_top _))).2 ?_
        calc ENNReal.ofReal (μ {x}).toReal
            = (N : ℝ≥0∞)⁻¹ * ((N : ℝ≥0∞) * ENNReal.ofReal (μ {x}).toReal) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hN_ne0 (ENNReal.natCast_ne_top N), one_mul]
          _ = (N : ℝ≥0∞)⁻¹ * ENNReal.ofReal ((N : ℝ) * (μ {x}).toReal) := by
                rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
          _ ≤ (N : ℝ≥0∞)⁻¹ * (m x : ℝ≥0∞) := mul_le_mul_right hle_ceil _
    have hnum_ge :
        ENNReal.ofReal ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * (Z * ((N : ℝ≥0∞))⁻¹) ≤
          ∑ y : Y, ⨆ u : Fin k, ∑ x : X, μ {x} * κ x {y} * η x {u} := by
      have hterm : ∀ y : Y,
          ENNReal.ofReal ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * (ψ y * ((N : ℝ≥0∞))⁻¹) ≤
            ⨆ u : Fin k, ∑ x : X, μ {x} * κ x {y} * η x {u} := by
        intro y
        obtain ⟨xy, _, hxy_max⟩ := Finset.exists_max_image Finset.univ
          (fun x : X ↦ (if μ {x} = 0 then (0 : ℝ≥0∞) else κ x {y}).toReal)
          (Finset.univ_nonempty_iff.2 ⟨x₀⟩)
        by_cases hxy0 : μ {xy} = 0
        · have hψ0 : ψ y = 0 := nonpos_iff_eq_zero.1 <| iSup_le fun x ↦ by
            by_cases hx : μ {x} = 0
            · simp [hx]
            · have hlt_x : (if μ {x} = 0 then (0 : ℝ≥0∞) else κ x {y}) < ∞ := by
                simp only [hx, ↓reduceIte]; exact measure_lt_top (κ x) _
              have hle := hxy_max x (Finset.mem_univ x)
              simp only [hxy0, ↓reduceIte, ENNReal.toReal_zero] at hle
              exact ((ENNReal.toReal_eq_zero_iff _).1
                (le_antisymm hle ENNReal.toReal_nonneg)).resolve_right hlt_x.ne |>.le
          simp [hψ0]
        · have hψ_eq : ψ y = κ xy {y} := by
            refine le_antisymm (iSup_le fun x ↦ ?_) ?_
            · split_ifs with hx
              · exact bot_le
              · have hle := hxy_max x (Finset.mem_univ x)
                simp only [hx, hxy0, ↓reduceIte] at hle
                exact (ENNReal.toReal_le_toReal
                  (measure_lt_top (κ x) _).ne (measure_lt_top (κ xy) _).ne).1 hle
            · simpa [hxy0] using le_iSup (fun x' : X ↦ if μ {x'} = 0 then 0 else κ x' {y}) xy
          let uy : Fin k := e ⟨xy, ⟨0, hm_pos xy⟩⟩
          have hη_uy : η xy {uy} = ((m xy : ℝ≥0∞))⁻¹ := by simp [hη_eval, uy]
          have hle_uy : μ {xy} * κ xy {y} * ((m xy : ℝ≥0∞))⁻¹ ≤
              ⨆ u : Fin k, ∑ x : X, μ {x} * κ x {y} * η x {u} := by
            refine le_trans ?_ (le_iSup (fun u : Fin k ↦ ∑ x : X, μ {x} * κ x {y} * η x {u}) uy)
            rw [← hη_uy]
            exact Finset.single_le_sum (f := fun x : X ↦ μ {x} * κ x {y} * η x {uy})
              (fun _ _ ↦ zero_le) (Finset.mem_univ xy)
          have hxy_pos : 0 < (μ {xy}).toReal := ENNReal.toReal_pos hxy0 (measure_lt_top μ _).ne
          have hpmin_le : pmin ≤ (μ {xy}).toReal :=
            hx_min_le xy (Finset.mem_filter.2 ⟨Finset.mem_univ xy, hxy0⟩)
          have hm_le_real : (m xy : ℝ) ≤ (N : ℝ) * (μ {xy}).toReal + 2 := by
            dsimp [m]; simp only [hxy0, ↓reduceIte]
            have hceil_lt : (Nat.ceil ((N : ℝ) * (μ {xy}).toReal) : ℝ) <
                (N : ℝ) * (μ {xy}).toReal + 1 :=
              Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg N) hxy_pos.le)
            rcases le_total 1 (Nat.ceil ((N : ℝ) * (μ {xy}).toReal)) with h1 | h1
            · rw [max_eq_right h1]; linarith
            · rw [max_eq_left h1, Nat.cast_one]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
          have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.2 hN_pos
          have hm_rpos : (0 : ℝ) < m xy := Nat.cast_pos.2 (hm_pos xy)
          have hden_pos : (0 : ℝ) < (N : ℝ) + 2 / pmin := by positivity
          have hratio_real :
              ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * (1 / (N : ℝ)) ≤ (μ {xy}).toReal / (m xy : ℝ) := by
            have hcancel :
                ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * (1 / (N : ℝ)) = 1 / ((N : ℝ) + 2 / pmin) := by
              field_simp [hN_rpos.ne']
            rw [hcancel, div_le_div_iff₀ hden_pos hm_rpos]
            have h2div : 2 / pmin * (μ {xy}).toReal ≥ 2 := by
              rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hpmin_pos]; linarith
            nlinarith
          have hratio_enn :
              ENNReal.ofReal ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * ((N : ℝ≥0∞))⁻¹ ≤
                μ {xy} * ((m xy : ℝ≥0∞))⁻¹ := by
            calc ENNReal.ofReal ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * ((N : ℝ≥0∞))⁻¹
                = ENNReal.ofReal (((N : ℝ) / ((N : ℝ) + 2 / pmin)) * (1 / (N : ℝ))) := by
                    rw [ENNReal.ofReal_mul (by positivity), one_div,
                      ENNReal.ofReal_inv_of_pos hN_rpos, ENNReal.ofReal_natCast]
              _ ≤ ENNReal.ofReal ((μ {xy}).toReal / (m xy : ℝ)) :=
                    ENNReal.ofReal_le_ofReal hratio_real
              _ = μ {xy} * ((m xy : ℝ≥0∞))⁻¹ := by
                    rw [div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
                      ENNReal.ofReal_toReal (measure_lt_top μ _).ne,
                      ENNReal.ofReal_inv_of_pos hm_rpos, ENNReal.ofReal_natCast]
          calc ENNReal.ofReal ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * (ψ y * ((N : ℝ≥0∞))⁻¹)
              = (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * ((N : ℝ≥0∞))⁻¹) * κ xy {y} := by
                  rw [hψ_eq]; ac_rfl
            _ ≤ (μ {xy} * ((m xy : ℝ≥0∞))⁻¹) * κ xy {y} := mul_le_mul_left hratio_enn _
            _ = μ {xy} * κ xy {y} * ((m xy : ℝ≥0∞))⁻¹ := by ac_rfl
            _ ≤ ⨆ u : Fin k, ∑ x : X, μ {x} * κ x {y} * η x {u} := hle_uy
      calc ENNReal.ofReal ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * (Z * ((N : ℝ≥0∞))⁻¹)
          = ∑ y : Y, ENNReal.ofReal ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * (ψ y * ((N : ℝ≥0∞))⁻¹) := by
              simp only [Z, Finset.sum_mul, Finset.mul_sum]
        _ ≤ ∑ y : Y, ⨆ u : Fin k, ∑ x : X, μ {x} * κ x {y} * η x {u} :=
              Finset.sum_le_sum fun y _ ↦ hterm y
    have hratio_ge :
        ENNReal.ofReal ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * Z ≤ mapGuessingRatio μ κ k η := by
      calc ENNReal.ofReal ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * Z
          = (ENNReal.ofReal ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * (Z * ((N : ℝ≥0∞))⁻¹)) /
              ((N : ℝ≥0∞))⁻¹ := by
              conv_rhs => rw [div_eq_mul_inv, inv_inv]
              rw [mul_assoc (ENNReal.ofReal _), mul_assoc Z,
                ENNReal.inv_mul_cancel hN_ne0 (ENNReal.natCast_ne_top N), mul_one]
        _ ≤ (∑ y : Y, ⨆ u : Fin k, ∑ x : X, μ {x} * κ x {y} * η x {u}) /
              (⨆ u : Fin k, (η ∘ₘ μ) {u}) := ENNReal.div_le_div hnum_ge hdenom_le
        _ = mapGuessingRatio μ κ k η := rfl
    have hsup_ge : ENNReal.ofReal ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * Z ≤
        ⨆ (k : ℕ) (_ : 1 ≤ k) (η : ProbabilityTheory.Kernel X (Fin k))
          (_ : ProbabilityTheory.IsMarkovKernel η), mapGuessingRatio μ κ k η :=
      hratio_ge.trans (le_iSup_of_le k (le_iSup_of_le hk_pos
        (le_iSup_of_le η (le_iSup_of_le hη_markov le_rfl))))
    have hZ_close : Z ≤ ENNReal.ofReal ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * Z + (δ : ℝ≥0∞) := by
      have hden_pos : (0 : ℝ) < (N : ℝ) + 2 / pmin := by positivity
      have hδ_pos : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ
      have hN_real : (2 / pmin) * (Z.toReal / (δ : ℝ)) < (N : ℝ) := by exact_mod_cast hN
      have hdiff_real : Z.toReal ≤ ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * Z.toReal + (δ : ℝ) := by
        have h1 : Z.toReal - ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * Z.toReal =
            ((2 / pmin) * Z.toReal) / ((N : ℝ) + 2 / pmin) := by field_simp; ring
        have h2 : ((2 / pmin) * Z.toReal) / ((N : ℝ) + 2 / pmin) ≤ (δ : ℝ) := by
          rw [div_le_iff₀ hden_pos]
          have hN_mul : (2 / pmin) * Z.toReal < (N : ℝ) * (δ : ℝ) := by
            rw [← mul_div_assoc] at hN_real; exact (div_lt_iff₀ hδ_pos).1 hN_real
          nlinarith [show 0 ≤ (2 / pmin) * (δ : ℝ) by positivity]
        linarith
      calc Z = ENNReal.ofReal Z.toReal := (ENNReal.ofReal_toReal hZ_lt_top.ne).symm
        _ ≤ ENNReal.ofReal (((N : ℝ) / ((N : ℝ) + 2 / pmin)) * Z.toReal + (δ : ℝ)) :=
              ENNReal.ofReal_le_ofReal hdiff_real
        _ = ENNReal.ofReal ((N : ℝ) / ((N : ℝ) + 2 / pmin)) * Z + (δ : ℝ≥0∞) := by
              rw [ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg δ),
                ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hZ_lt_top.ne,
                ENNReal.ofReal_coe_nnreal]
    exact hZ_close.trans (add_le_add hsup_ge le_rfl)
  · refine iSup₂_le fun k hk ↦ iSup₂_le fun η hη ↦ ?_
    set pmax : ℝ≥0∞ := ⨆ u : Fin k, (η ∘ₘ μ) {u}
    have hpmax_pos : 0 < pmax := by
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      have hsum1 : (∑ u : Fin k, (η ∘ₘ μ) {u}) = 1 := by rw [sum_univ_singleton, measure_univ]
      by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
      have hall0 : ∀ u : Fin k, (η ∘ₘ μ) {u} = 0 := fun u ↦
        nonpos_iff_eq_zero.1 ((le_iSup (fun u' : Fin k ↦ (η ∘ₘ μ) {u'}) u).trans_eq h0)
      simp [hall0] at hsum1
    have hpmax_top : pmax ≠ ∞ :=
      ((iSup_le fun u ↦ (measure_mono (Set.subset_univ _)).trans_eq
        (measure_univ (μ := η ∘ₘ μ))).trans_lt ENNReal.one_lt_top).ne
    have hnum_le :
        (∑ y : Y, ⨆ u : Fin k, ∑ x : X, μ {x} * κ x {y} * η x {u}) ≤ Z * pmax := by
      calc ∑ y : Y, ⨆ u : Fin k, ∑ x : X, μ {x} * κ x {y} * η x {u}
          ≤ ∑ y : Y, ψ y * pmax := Finset.sum_le_sum fun y _ ↦ iSup_le fun u ↦ by
            calc ∑ x : X, μ {x} * κ x {y} * η x {u}
                ≤ ∑ x : X, ψ y * (μ {x} * η x {u}) := Finset.sum_le_sum fun x _ ↦ by
                    by_cases hx : μ {x} = 0
                    · simp [hx]
                    · have hκ_le : κ x {y} ≤ ψ y := by
                        simpa [hx] using le_iSup (fun x' : X ↦ if μ {x'} = 0 then 0 else κ x' {y}) x
                      calc μ {x} * κ x {y} * η x {u}
                          = κ x {y} * (μ {x} * η x {u}) := by ac_rfl
                        _ ≤ ψ y * (μ {x} * η x {u}) := mul_le_mul_left hκ_le _
              _ = ψ y * ∑ x : X, μ {x} * η x {u} := (Finset.mul_sum _ _ _).symm
              _ = ψ y * (η ∘ₘ μ) {u} := by rw [comp_map_singleton]
              _ ≤ ψ y * pmax := mul_le_mul_right (le_iSup (fun u' : Fin k ↦ (η ∘ₘ μ) {u'}) u) _
        _ = Z * pmax := (Finset.sum_mul _ _ _).symm
    exact (ENNReal.div_le_iff_le_mul (Or.inl hpmax_pos.ne') (Or.inl hpmax_top)).2 hnum_le

/-- **Operational characterization of conditional maximal leakage on finite alphabets**:
if $X, Y$ are finite discrete spaces and $\mu_z$ is $\nu_Z$-almost surely a probability measure,
then $\mathcal{L}(X \to Y \mid Z) = \mathcal{L}^{\mathrm{op}}(X \to Y \mid Z)$. -/
theorem condMaximalLeakage_eq_operationalCondMaximalLeakage {Z X Y : Type*} [MeasurableSpace Z]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (νZ : Measure Z) (μz : Z → Measure X)
    (κ : ProbabilityTheory.Kernel (Z × X) Y) [ProbabilityTheory.IsMarkovKernel κ]
    (hprob : ∀ᵐ z ∂νZ, IsProbabilityMeasure (μz z)) :
    condMaximalLeakage νZ μz κ = operationalCondMaximalLeakage νZ μz κ := by
  refine essSup_congr_ae ?_; filter_upwards [hprob] with z hz
  have : IsProbabilityMeasure (μz z) := hz
  rw [condMaximalLeakageAt_def]
  exact maximalLeakage_eq_operationalMaximalLeakage (μz z)
    (κ.comap (fun x ↦ (z, x)) (measurable_const.prodMk measurable_id))

/-- **Non-vacuity witness on `Bool`**: there exist a probability measure $\mu$ on `Bool` and a
Markov kernel $\kappa : \mathrm{Bool} \to \mathrm{Bool}$ with strictly positive finite maximal
leakage $0 < \mathcal{L}(X \to Y) < \infty$. -/
theorem exists_bool_maximalLeakage_pos_lt_top :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (κ : ProbabilityTheory.Kernel Bool Bool) (_ : ProbabilityTheory.IsMarkovKernel κ),
      0 < maximalLeakage μ κ ∧ maximalLeakage μ κ < ∞ := by
  have h14 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have h34 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have h14_34 : (1 / 4 : ℝ≥0∞) + (3 / 4 : ℝ≥0∞) = 1 := by
    rw [h14, h34, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  let μ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  let κ : ProbabilityTheory.Kernel Bool Bool :=
    ⟨fun b ↦ if b then (1 / 4 : ℝ≥0∞) • Measure.dirac false + (3 / 4 : ℝ≥0∞) • Measure.dirac true
      else (3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true,
      measurable_of_finite _⟩
  have hκ : ProbabilityTheory.IsMarkovKernel κ := ⟨fun b ↦ ⟨by
    dsimp [κ]; split_ifs <;>
      simp only [add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
    · exact h14_34
    · rw [add_comm]; exact h14_34⟩⟩
  refine ⟨μ, hμ, κ, hκ, ?_, ?_⟩
  · rw [maximalLeakage_eq_log_sum_iSup, Fintype.sum_bool, iSup_bool_eq, iSup_bool_eq]
    have hμf : μ {false} ≠ 0 := by simp [μ]
    have hμt : μ {true} ≠ 0 := by simp [μ]
    have h1 : κ true {true} = 3 / 4 := by simp [κ, add_apply, _root_.smul_apply]
    have h2 : κ false {true} = 1 / 4 := by simp [κ, add_apply, _root_.smul_apply]
    have h3 : κ true {false} = 1 / 4 := by simp [κ, add_apply, _root_.smul_apply]
    have h4 : κ false {false} = 3 / 4 := by simp [κ, add_apply, _root_.smul_apply]
    simp only [hμt, hμf, ↓reduceIte, h1, h2, h3, h4]
    have hmax1 : ((3 / 4 : ℝ≥0∞) ⊔ (1 / 4 : ℝ≥0∞)) = 3 / 4 := by
      rw [h14, h34, sup_eq_left]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hmax2 : ((1 / 4 : ℝ≥0∞) ⊔ (3 / 4 : ℝ≥0∞)) = 3 / 4 := by
      rw [h14, h34, sup_eq_right]; exact ENNReal.ofReal_le_ofReal (by norm_num)
    have hsum : (3 / 4 : ℝ≥0∞) + (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 2) := by
      rw [h34, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [hmax1, hmax2, hsum, ENNReal.log_ofReal_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      EReal.real_coe_toENNReal]
    exact ENNReal.ofReal_pos.2 (Real.log_pos (by norm_num))
  · rw [maximalLeakage_eq_log_sum_iSup]
    have hsum_le : (∑ y : Bool, ⨆ x : Bool, if μ {x} = 0 then 0 else κ x {y}) ≤
        ENNReal.ofReal (2 : ℝ) := by
      calc (∑ y : Bool, ⨆ x : Bool, if μ {x} = 0 then 0 else κ x {y})
          ≤ ∑ _y : Bool, (1 : ℝ≥0∞) := Finset.sum_le_sum fun y _ ↦ iSup_le fun x ↦ by
              split_ifs
              · exact zero_le
              · exact (measure_mono (Set.subset_univ _)).trans_eq (measure_univ (μ := κ x))
        _ = (2 : ℝ≥0∞) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool]; norm_num
        _ = ENNReal.ofReal (2 : ℝ) := by norm_num
    exact (EReal.toENNReal_le_toENNReal (ENNReal.log_monotone hsum_le)).trans_lt
      (by rw [ENNReal.log_ofReal_of_pos (by norm_num : (0 : ℝ) < 2), EReal.real_coe_toENNReal]
          exact ENNReal.ofReal_lt_top)

end OperationalCharacterization
end InformationTheory
