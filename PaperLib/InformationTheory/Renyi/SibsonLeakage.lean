module

public import PaperLib.InformationTheory.Renyi.DataProcessing
public import PaperLib.InformationTheory.Renyi.MutualInformation

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.ParallelComp

/-!
# Data Processing and Dominated Variational Formulas for Sibson Mutual Information

This module extends `InformationTheory.sibsonMutualInfo` with three general structural results
on arbitrary measurable spaces:

1. **Data Processing Inequality**: Markov-kernel post-processing
   $I_\alpha(\mu, \eta \circ \kappa) \le I_\alpha(\mu, \kappa)$ and deterministic pushforward
   monotonicity $I_\alpha(\mu, g_* \kappa) \le I_\alpha(\mu, \kappa)$ across all extended orders
   $\alpha \in [0, \infty]$.
2. **Maximal Information Leakage ($I_\infty$) for Finite Input and Dominated Output**: when the
   input space $X$ is finite and the Markov kernel $\kappa(x)$ admits densities $p(x, \cdot)$
   relative to a $\sigma$-finite reference measure $\nu$, the order-$\infty$ Sibson mutual
   information equals $\log \int_Y \max_{x : \mu(\{x\}) > 0} p(x, y) \, d\nu(y)$, specializing on
   finite output alphabets $Y$ to the Issa–Wagner formula
   $\log \sum_{y \in Y} \max_{x : \mu(\{x\}) > 0} \kappa(x, \{y\})$.
3. **Sibson–Pythagorean Identity for Finite Input and Dominated Output**: for finite input $X$,
   $\sigma$-finite reference measure $\nu$ on $Y$, and finite order
   $\alpha \in (0, 1) \cup (1, \infty)$, the density Sibson partition integral
   $Z_\alpha(\mu, p, \nu) =
     \int_Y (\sum_{x \in X} \mu(\{x\}) p(x, y)^\alpha)^{1/\alpha} \, d\nu(y)$
   is finite and positive, induces a tilted output probability measure $Q_Y^*$, and satisfies
   $D_\alpha(\mu \otimes \kappa \Vert \mu \times Q) =
     D_\alpha(Q_Y^* \Vert Q) + \frac{\alpha}{\alpha - 1} \log Z_\alpha(\mu, p, \nu)$,
   yielding the closed form $I_\alpha(\mu, \kappa) = \frac{\alpha}{\alpha - 1} \log Z_\alpha$.

## Main declarations

* `InformationTheory.sibsonMutualInfo_comp_le`,
  `InformationTheory.sibsonMutualInfo_map_le`: data processing inequality for Sibson mutual
  information under Markov kernel composition and measurable post-processing.
* `InformationTheory.maximalLeakageIntegrand`,
  `InformationTheory.maximalLeakagePartition`,
  `InformationTheory.maximalLeakageTiltedMeasure`,
  `InformationTheory.isProbabilityMeasure_maximalLeakageTiltedMeasure`,
  `InformationTheory.sibsonMutualInfo_top_eq_of_withDensity`,
  `InformationTheory.sibsonMutualInfo_top_eq_log_sum_sup`: maximal information leakage partition
  functional, optimal output measure, and closed-form order-$\infty$ evaluation.
* `InformationTheory.sibsonDensityIntegrand`,
  `InformationTheory.sibsonDensityPartition`,
  `InformationTheory.sibsonDensityTiltedMeasure`,
  `InformationTheory.isProbabilityMeasure_sibsonDensityTiltedMeasure`,
  `InformationTheory.renyiDiv_compProd_prod_eq_add_sibson_of_withDensity`,
  `InformationTheory.sibsonMutualInfo_ofReal_eq_of_withDensity`: Sibson density partition
  integral, tilted output probability measure, and continuous-output Sibson–Pythagorean identity.
* `InformationTheory.exists_bool_sibsonMutualInfo_top_pos_lt_top`,
  `InformationTheory.exists_bool_sibsonMutualInfo_comp_lt`: non-vacuity and strict data-processing
  witnesses on `Bool`.

## References

* Tianrui Xiao, Ashish Khisti, *Maximal Information Leakage based Privacy Preserving Data
  Disclosure Mechanisms*, arXiv:1904.01147 (2019) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace InformationTheory

/-! ### Data Processing Inequality for Sibson Mutual Information -/

section DataProcessing

private lemma parallelComp_id_comp_compProd {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (η : ProbabilityTheory.Kernel Y Z) [ProbabilityTheory.IsMarkovKernel η] :
    (ProbabilityTheory.Kernel.id ∥ₖ η) ∘ₘ (μ ⊗ₘ κ) = μ ⊗ₘ (η ∘ₖ κ) := by
  refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
  rw [show ((ProbabilityTheory.Kernel.id ∥ₖ η) ∘ₘ (μ ⊗ₘ κ)) (A ×ˢ B) =
        (μ ⊗ₘ κ).bind (ProbabilityTheory.Kernel.id ∥ₖ η) (A ×ˢ B) from rfl,
    Measure.bind_apply (hA.prod hB) (ProbabilityTheory.Kernel.aemeasurable _),
    Measure.compProd_apply_prod hA hB]
  have hkern : ∀ ω : X × Y,
      (ProbabilityTheory.Kernel.id ∥ₖ η) ω (A ×ˢ B) =
        A.indicator (1 : X → ℝ≥0∞) ω.1 * η ω.2 B := fun ⟨x, y⟩ ↦ by
    rw [ProbabilityTheory.Kernel.parallelComp_apply_prod, ProbabilityTheory.Kernel.id_apply,
      Measure.dirac_apply' _ hA]
  simp_rw [hkern]
  have hmeas : Measurable fun a : X × Y ↦ A.indicator (1 : X → ℝ≥0∞) a.1 * η a.2 B :=
    ((measurable_indicator_const_iff 1).2 hA).comp measurable_fst |>.mul
      ((ProbabilityTheory.Kernel.measurable_coe η hB).comp measurable_snd)
  rw [Measure.lintegral_compProd hmeas, ← lintegral_indicator hA]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ A
  · simp only [hx, indicator_of_mem, Pi.one_apply, one_mul]
    rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ hB]
  · simp [hx]

private lemma parallelComp_id_comp_prod {X Y Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (μ : Measure X) [IsProbabilityMeasure μ]
    (Q : Measure Y) [IsProbabilityMeasure Q]
    (η : ProbabilityTheory.Kernel Y Z) [ProbabilityTheory.IsMarkovKernel η] :
    (ProbabilityTheory.Kernel.id ∥ₖ η) ∘ₘ (μ.prod Q) = μ.prod (η ∘ₘ Q) := by
  refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
  rw [show ((ProbabilityTheory.Kernel.id ∥ₖ η) ∘ₘ (μ.prod Q)) (A ×ˢ B) =
        (μ.prod Q).bind (ProbabilityTheory.Kernel.id ∥ₖ η) (A ×ˢ B) from rfl,
    Measure.bind_apply (hA.prod hB) (ProbabilityTheory.Kernel.aemeasurable _),
    Measure.prod_prod]
  have hkern : ∀ ω : X × Y,
      (ProbabilityTheory.Kernel.id ∥ₖ η) ω (A ×ˢ B) =
        A.indicator (1 : X → ℝ≥0∞) ω.1 * η ω.2 B := fun ⟨x, y⟩ ↦ by
    rw [ProbabilityTheory.Kernel.parallelComp_apply_prod, ProbabilityTheory.Kernel.id_apply,
      Measure.dirac_apply' _ hA]
  simp_rw [hkern]
  have hmeas : Measurable fun a : X × Y ↦ A.indicator (1 : X → ℝ≥0∞) a.1 * η a.2 B :=
    ((measurable_indicator_const_iff 1).2 hA).comp measurable_fst |>.mul
      ((ProbabilityTheory.Kernel.measurable_coe η hB).comp measurable_snd)
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ x : X,
      (∫⁻ y : Y, A.indicator (1 : X → ℝ≥0∞) x * η y B ∂Q) =
        A.indicator (1 : X → ℝ≥0∞) x * (η ∘ₘ Q) B := fun x ↦ by
    rw [lintegral_const_mul _ (ProbabilityTheory.Kernel.measurable_coe _ hB)]
    congr 1
    exact (Measure.bind_apply hB (ProbabilityTheory.Kernel.aemeasurable _)).symm
  simp_rw [hinner]
  change ∫⁻ x : X, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * (η ∘ₘ Q) B ∂μ = μ A * (η ∘ₘ Q) B
  rw [lintegral_mul_const _ (Measurable.indicator measurable_const hA),
    lintegral_indicator hA, setLIntegral_one]

/-- **Data processing inequality for Sibson mutual information**: post-processing a Markov kernel
`κ` by a Markov kernel `η` does not increase Sibson mutual information at any extended order
$\alpha \in [0, \infty]$. -/
theorem sibsonMutualInfo_comp_le {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (α : ℝ≥0∞) (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (η : ProbabilityTheory.Kernel Y Z) [ProbabilityTheory.IsMarkovKernel η] :
    sibsonMutualInfo α μ (η ∘ₖ κ) ≤ sibsonMutualInfo α μ κ := by
  rw [sibsonMutualInfo_def α μ κ]
  refine le_sInf ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have : IsProbabilityMeasure Q := hQ
  calc sibsonMutualInfo α μ (η ∘ₖ κ)
      ≤ renyiDiv α (μ ⊗ₘ (η ∘ₖ κ)) (μ.prod (η ∘ₘ Q)) :=
        sibsonMutualInfo_le_of_isProbabilityMeasure α μ (η ∘ₖ κ) (η ∘ₘ Q)
    _ = renyiDiv α ((ProbabilityTheory.Kernel.id ∥ₖ η) ∘ₘ (μ ⊗ₘ κ))
          ((ProbabilityTheory.Kernel.id ∥ₖ η) ∘ₘ (μ.prod Q)) := by
        rw [parallelComp_id_comp_compProd, parallelComp_id_comp_prod]
    _ ≤ renyiDiv α (μ ⊗ₘ κ) (μ.prod Q) :=
        renyiDiv_comp_right_le α (ProbabilityTheory.Kernel.id ∥ₖ η)

/-- **Deterministic post-processing inequality for Sibson mutual information**: pushing the output
of a Markov kernel `κ` forward along a measurable map `g : Y → Z` does not increase Sibson mutual
information at any extended order $\alpha \in [0, \infty]$. -/
theorem sibsonMutualInfo_map_le {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (α : ℝ≥0∞) (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    {g : Y → Z} (hg : Measurable g) :
    sibsonMutualInfo α μ (κ.map g) ≤ sibsonMutualInfo α μ κ := by
  rw [← ProbabilityTheory.Kernel.deterministic_comp_eq_map hg κ]
  exact sibsonMutualInfo_comp_le α μ κ (ProbabilityTheory.Kernel.deterministic g hg)

end DataProcessing

/-! ### Private Helpers for Finite-Input Dominated Kernels -/

section DominatedHelpers

private lemma exists_singleton_pos_of_prob {X : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ x : X, μ {x} ≠ 0 := by
  cases nonempty_fintype X
  by_contra! h0
  have huniv : μ Set.univ = 0 := by
    rw [← Finset.coe_univ, ← sum_measure_singleton]
    exact Finset.sum_eq_zero fun x _ ↦ h0 x
  exact absurd huniv (by simp)

private lemma measurable_uncurry_of_countable {X Y : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (p : X → Y → ℝ≥0∞)
    (hp : ∀ x, Measurable (p x)) :
    Measurable (fun ω : X × Y ↦ p ω.1 ω.2) := by
  intro s hs
  have hpre : (fun ω : X × Y ↦ p ω.1 ω.2) ⁻¹' s =
      ⋃ x : X, ({x} : Set X) ×ˢ (p x ⁻¹' s) := by
    ext ⟨x, y⟩
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun x ↦ (measurableSet_singleton x).prod (hp x hs)

private lemma lintegral_fintype_mul {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ = ∑ x : X, μ {x} * f x := by
  rw [lintegral_fintype]
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm (f x) (μ {x})

private lemma compProd_eq_withDensity_prod {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [SigmaFinite ν] (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] (p : X → Y → ℝ≥0∞) (hp : ∀ x, Measurable (p x))
    (hκ : ∀ x, κ x = ν.withDensity (p x)) :
    μ ⊗ₘ κ = (μ.prod ν).withDensity (fun ω ↦ p ω.1 ω.2) := by
  have hmeas : Measurable (fun ω : X × Y ↦ p ω.1 ω.2) :=
    measurable_uncurry_of_countable p hp
  refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
  rw [Measure.compProd_apply_prod hA hB, withDensity_apply _ (hA.prod hB),
    setLIntegral_prod (fun ω ↦ p ω.1 ω.2) hmeas.aemeasurable]
  refine setLIntegral_congr_fun hA fun x _ ↦ ?_
  rw [hκ x, withDensity_apply _ hB]

private lemma prod_withDensity_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [SigmaFinite ν]
    {f : Y → ℝ≥0∞} (hf : Measurable f) [IsFiniteMeasure (ν.withDensity f)] :
    μ.prod (ν.withDensity f) = (μ.prod ν).withDensity (fun ω : X × Y ↦ f ω.2) := by
  refine Measure.ext_prod fun {A} {B} hA hB ↦ ?_
  rw [Measure.prod_prod, withDensity_apply _ hB, withDensity_apply _ (hA.prod hB),
    setLIntegral_prod (fun ω ↦ f ω.2) (hf.comp measurable_snd).aemeasurable]
  change μ A * ∫⁻ y in B, f y ∂ν = ∫⁻ _ in A, ∫⁻ y in B, f y ∂ν ∂μ
  rw [setLIntegral_const, mul_comm]

end DominatedHelpers

/-! ### Maximal Information Leakage ($I_\infty$) for Finite Input and Dominated Output -/

section MaximalLeakage

/-- Pointwise support-restricted density envelope $\sup_{x : \mu(\{x\}) \ne 0} p(x, y)$
entering the maximal information leakage of a finite-input kernel. -/
noncomputable def maximalLeakageIntegrand {X Y : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : X → Y → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  ⨆ x : X, if μ {x} = 0 then 0 else p x y

/-- Definitional unfolding of `maximalLeakageIntegrand`. -/
theorem maximalLeakageIntegrand_def {X Y : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : X → Y → ℝ≥0∞) (y : Y) :
    maximalLeakageIntegrand μ p y = ⨆ x : X, if μ {x} = 0 then 0 else p x y := (rfl)

/-- On the zero input measure, `maximalLeakageIntegrand` vanishes pointwise. -/
@[simp]
theorem maximalLeakageIntegrand_zero_measure {X Y : Type*} [MeasurableSpace X]
    (p : X → Y → ℝ≥0∞) (y : Y) :
    maximalLeakageIntegrand (0 : Measure X) p y = 0 := by
  simp [maximalLeakageIntegrand_def]

/-- Measurability of `maximalLeakageIntegrand` on countable input alphabets. -/
theorem measurable_maximalLeakageIntegrand {X Y : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) {p : X → Y → ℝ≥0∞} (hp : ∀ x, Measurable (p x)) :
    Measurable (maximalLeakageIntegrand μ p) := by
  refine Measurable.iSup fun x ↦ ?_
  by_cases hx : μ {x} = 0
  · simp [hx]
  · simp [hx, hp x]

/-- Maximal information leakage partition integral
$Z_\infty(\mu, p, \nu) = \int_Y \sup_{x : \mu(\{x\}) \ne 0} p(x, y) \, d\nu(y)$. -/
noncomputable def maximalLeakagePartition {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (p : X → Y → ℝ≥0∞) (ν : Measure Y) : ℝ≥0∞ :=
  ∫⁻ y, maximalLeakageIntegrand μ p y ∂ν

/-- Definitional unfolding of `maximalLeakagePartition`. -/
theorem maximalLeakagePartition_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (p : X → Y → ℝ≥0∞) (ν : Measure Y) :
    maximalLeakagePartition μ p ν = ∫⁻ y, maximalLeakageIntegrand μ p y ∂ν := (rfl)

/-- On the zero reference measure, `maximalLeakagePartition` vanishes. -/
@[simp]
theorem maximalLeakagePartition_zero_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (p : X → Y → ℝ≥0∞) :
    maximalLeakagePartition μ p 0 = 0 := by
  simp [maximalLeakagePartition_def]

/-- On the zero input measure, `maximalLeakagePartition` vanishes. -/
@[simp]
theorem maximalLeakagePartition_zero_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (p : X → Y → ℝ≥0∞) (ν : Measure Y) :
    maximalLeakagePartition (0 : Measure X) p ν = 0 := by
  simp [maximalLeakagePartition_def]

/-- Tilted output probability measure $Q_\infty^*$ proportional to the pointwise density envelope
$\sup_{x : \mu(\{x\}) \ne 0} p(x, y) \, d\nu(y)$. -/
noncomputable def maximalLeakageTiltedMeasure {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) (p : X → Y → ℝ≥0∞) (ν : Measure Y) : Measure Y :=
  (maximalLeakagePartition μ p ν)⁻¹ • ν.withDensity (maximalLeakageIntegrand μ p)

/-- Definitional unfolding of `maximalLeakageTiltedMeasure`. -/
theorem maximalLeakageTiltedMeasure_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (p : X → Y → ℝ≥0∞) (ν : Measure Y) :
    maximalLeakageTiltedMeasure μ p ν =
      (maximalLeakagePartition μ p ν)⁻¹ • ν.withDensity (maximalLeakageIntegrand μ p) := (rfl)

/-- On the zero reference measure, `maximalLeakageTiltedMeasure` is the zero measure. -/
@[simp]
theorem maximalLeakageTiltedMeasure_zero_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (p : X → Y → ℝ≥0∞) :
    maximalLeakageTiltedMeasure μ p 0 = 0 := by
  simp [maximalLeakageTiltedMeasure_def]

/-- For a finite-input probability measure $\mu$ and $\nu$-dominated Markov kernel $\kappa$,
$1 \le Z_\infty(\mu, p, \nu)$, so in particular $0 < Z_\infty(\mu, p, \nu)$. -/
theorem one_le_maximalLeakagePartition {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (p : X → Y → ℝ≥0∞) (hκ : ∀ x, κ x = ν.withDensity (p x)) :
    1 ≤ maximalLeakagePartition μ p ν := by
  obtain ⟨x₀, hx₀⟩ := exists_singleton_pos_of_prob μ
  calc (1 : ℝ≥0∞) = κ x₀ Set.univ := (measure_univ).symm
    _ = ∫⁻ y, p x₀ y ∂ν := by rw [hκ x₀, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    _ ≤ ∫⁻ y, maximalLeakageIntegrand μ p y ∂ν :=
        lintegral_mono fun y ↦ le_iSup_of_le x₀ (by simp [hx₀])

/-- Strict positivity $0 < Z_\infty(\mu, p, \nu)$ of the maximal information leakage partition
integral. -/
theorem maximalLeakagePartition_pos {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (p : X → Y → ℝ≥0∞) (hκ : ∀ x, κ x = ν.withDensity (p x)) :
    0 < maximalLeakagePartition μ p ν :=
  zero_lt_one.trans_le (one_le_maximalLeakagePartition μ ν κ p hκ)

/-- Finiteness $Z_\infty(\mu, p, \nu) < \infty$ of the maximal information leakage partition
integral on finite input alphabets. -/
theorem maximalLeakagePartition_ne_top {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (p : X → Y → ℝ≥0∞) (hp : ∀ x, Measurable (p x)) (hκ : ∀ x, κ x = ν.withDensity (p x)) :
    maximalLeakagePartition μ p ν ≠ ∞ := by
  cases nonempty_fintype X
  have hle : ∀ y : Y, maximalLeakageIntegrand μ p y ≤ ∑ x : X, p x y := fun y ↦
    iSup_le fun x ↦ by
      by_cases hx : μ {x} = 0
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        exact Finset.single_le_sum (f := fun x ↦ p x y) (fun _ _ ↦ bot_le) (Finset.mem_univ x)
  have hZle : maximalLeakagePartition μ p ν ≤ (Fintype.card X : ℝ≥0∞) := by
    calc maximalLeakagePartition μ p ν
        ≤ ∫⁻ y, ∑ x : X, p x y ∂ν := lintegral_mono hle
      _ = ∑ x : X, ∫⁻ y, p x y ∂ν :=
          lintegral_finsetSum _ fun x _ ↦ hp x
      _ = ∑ x : X, κ x Set.univ := Finset.sum_congr rfl fun x _ ↦ by
          rw [hκ x, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      _ = (Fintype.card X : ℝ≥0∞) := by simp
  exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hZle

/-- The tilted output measure `maximalLeakageTiltedMeasure` is a probability measure. -/
theorem isProbabilityMeasure_maximalLeakageTiltedMeasure {X Y : Type*} [Finite X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (p : X → Y → ℝ≥0∞) (hp : ∀ x, Measurable (p x)) (hκ : ∀ x, κ x = ν.withDensity (p x)) :
    IsProbabilityMeasure (maximalLeakageTiltedMeasure μ p ν) := by
  refine ⟨?_⟩
  have hZ0 : maximalLeakagePartition μ p ν ≠ 0 :=
    (maximalLeakagePartition_pos μ ν κ p hκ).ne'
  have hZtop : maximalLeakagePartition μ p ν ≠ ∞ :=
    maximalLeakagePartition_ne_top μ ν κ p hp hκ
  rw [maximalLeakageTiltedMeasure_def, _root_.smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← maximalLeakagePartition_def]
  exact ENNReal.inv_mul_cancel hZ0 hZtop

private lemma maximalLeakage_le_of_dom {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsSFiniteKernel κ]
    (p : X → Y → ℝ≥0∞) (hp : ∀ x, Measurable (p x)) (hκ : ∀ x, κ x = ν.withDensity (p x))
    {Q : Measure Y} [SFinite Q] {M : ℝ≥0∞} (hdom : μ ⊗ₘ κ ≤ M • μ.prod Q) :
    maximalLeakagePartition μ p ν ≤ M * Q Set.univ := by
  cases nonempty_fintype X
  let n : ℕ := Fintype.card X
  let e : X ≃ Fin n := Fintype.equivFin X
  let m : Y → ℝ≥0∞ := maximalLeakageIntegrand μ p
  have hm_meas : Measurable m := measurable_maximalLeakageIntegrand μ hp
  let B : Fin n → Set Y := fun i ↦
    {y : Y | (μ {e.symm i} ≠ 0 ∧ p (e.symm i) y = m y) ∧
      ∀ j : Fin n, j < i → μ {e.symm j} = 0 ∨ p (e.symm j) y < m y}
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ by
    have h1 : MeasurableSet {y : Y | μ {e.symm i} ≠ 0 ∧ p (e.symm i) y = m y} := by
      by_cases hμi : μ {e.symm i} = 0
      · simp [hμi]
      · simpa [hμi] using measurableSet_eq_fun (hp (e.symm i)) hm_meas
    have h2 : MeasurableSet
        {y : Y | ∀ j : Fin n, j < i → μ {e.symm j} = 0 ∨ p (e.symm j) y < m y} := by
      have hset :
          {y : Y | ∀ j : Fin n, j < i → μ {e.symm j} = 0 ∨ p (e.symm j) y < m y} =
            ⋂ j : Fin n, ⋂ (_ : j < i),
              {y : Y | μ {e.symm j} = 0 ∨ p (e.symm j) y < m y} := by
        ext y; simp
      rw [hset]
      refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_
      by_cases hμj : μ {e.symm j} = 0
      · simp [hμj]
      · simpa [hμj] using measurableSet_lt (hp (e.symm j)) hm_meas
    exact h1.inter h2
  have hB_disj : Pairwise fun i₁ i₂ ↦ Disjoint (B i₁) (B i₂) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hy₂.2 i₁ hlt with h0 | hltm
      · exact hy₁.1.1 h0
      · exact hltm.ne hy₁.1.2
    · rcases hy₁.2 i₂ hgt with h0 | hltm
      · exact hy₂.1.1 h0
      · exact hltm.ne hy₂.1.2
  have hB_union : (⋃ i : Fin n, B i) = Set.univ := by
    ext y
    simp only [mem_iUnion, mem_univ, iff_true]
    have hne : (Finset.univ.filter fun i : Fin n ↦ μ {e.symm i} ≠ 0).Nonempty := by
      obtain ⟨x₀, hx₀⟩ := exists_singleton_pos_of_prob μ
      exact ⟨e x₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hx₀⟩⟩
    let S := Finset.univ.filter fun i : Fin n ↦ μ {e.symm i} ≠ 0
    have hm_eq : m y = S.sup' hne (fun i ↦ p (e.symm i) y) := by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun x ↦ ?_
        by_cases hx : μ {x} = 0
        · simp only [hx, ↓reduceIte]; exact bot_le
        · simp only [hx, ↓reduceIte]
          have hmem : e x ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hx⟩
          exact (Finset.le_sup' (fun i ↦ p (e.symm i) y) hmem).trans_eq' (by simp)
      · refine Finset.sup'_le hne _ fun i hi ↦ ?_
        have hμi : μ {e.symm i} ≠ 0 := (Finset.mem_filter.1 hi).2
        exact le_iSup_of_le (e.symm i) (by simp [hμi])
    obtain ⟨i₀, hi₀S, hi₀max⟩ := Finset.exists_mem_eq_sup' hne (fun i ↦ p (e.symm i) y)
    have hP : ∃ k : ℕ, ∃ hk : k < n, μ {e.symm ⟨k, hk⟩} ≠ 0 ∧
        p (e.symm ⟨k, hk⟩) y = m y :=
      ⟨i₀.val, i₀.isLt, (Finset.mem_filter.1 hi₀S).2, hm_eq ▸ hi₀max.symm⟩
    classical
    let i_min := Nat.find hP
    have hspec := Nat.find_spec hP
    obtain ⟨hk, hμk, hpk⟩ := hspec
    refine ⟨⟨i_min, hk⟩, ⟨hμk, hpk⟩, fun j hj ↦ ?_⟩
    by_cases hμj : μ {e.symm j} = 0
    · exact Or.inl hμj
    · refine Or.inr (lt_of_le_of_ne (le_iSup_of_le (e.symm j) (by simp [hμj])) ?_)
      intro heq
      have hj_le : i_min ≤ j.val := Nat.find_min' hP ⟨j.isLt, hμj, heq⟩
      exact absurd hj (not_lt.2 hj_le)
  have hpiece : ∀ i : Fin n, ∫⁻ y in B i, m y ∂ν ≤ M * Q (B i) := fun i ↦ by
    by_cases hμi : μ {e.symm i} = 0
    · have hBe : B i = ∅ := by
        ext y; simp [B, hμi]
      simp [hBe]
    · have hκle : κ (e.symm i) (B i) ≤ M * Q (B i) := by
        have h1 : μ {e.symm i} * κ (e.symm i) (B i) ≤
            μ {e.symm i} * (M * Q (B i)) := by
          have hcomp : (μ ⊗ₘ κ) ({e.symm i} ×ˢ B i) = μ {e.symm i} * κ (e.symm i) (B i) := by
            rw [Measure.compProd_apply_prod (measurableSet_singleton _) (hB_meas i),
              Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
          have hprod : (M • μ.prod Q) ({e.symm i} ×ˢ B i) = μ {e.symm i} * (M * Q (B i)) := by
            rw [_root_.smul_apply, smul_eq_mul, Measure.prod_prod]
            ring
          rw [← hcomp, ← hprod]
          exact hdom ({e.symm i} ×ˢ B i)
        have hμtop : μ {e.symm i} ≠ ∞ := measure_ne_top μ _
        exact (ENNReal.mul_le_mul_iff_right hμi hμtop).1 h1
      calc ∫⁻ y in B i, m y ∂ν
          = ∫⁻ y in B i, p (e.symm i) y ∂ν :=
            setLIntegral_congr_fun (hB_meas i) fun y hy ↦ hy.1.2.symm
        _ = κ (e.symm i) (B i) := by rw [hκ (e.symm i), withDensity_apply _ (hB_meas i)]
        _ ≤ M * Q (B i) := hκle
  calc maximalLeakagePartition μ p ν
      = ∫⁻ y in ⋃ i : Fin n, B i, m y ∂ν := by
        rw [hB_union, setLIntegral_univ, maximalLeakagePartition_def]
    _ = ∑ i : Fin n, ∫⁻ y in B i, m y ∂ν := by
        rw [lintegral_iUnion hB_meas hB_disj, tsum_fintype]
    _ ≤ ∑ i : Fin n, M * Q (B i) := Finset.sum_le_sum fun i _ ↦ hpiece i
    _ = M * ∑ i : Fin n, Q (B i) := (Finset.mul_sum _ _ _).symm
    _ = M * Q (⋃ i : Fin n, B i) := by
        rw [measure_iUnion hB_disj hB_meas, tsum_fintype]
    _ = M * Q Set.univ := by rw [hB_union]

/-- **Closed-form maximal information leakage ($I_\infty$) for finite-input dominated kernels**:
for a finite input probability space `(X, μ)` and a Markov kernel `κ : X → Measure Y` with
densities `p x` relative to a reference measure `ν`,
$$I_\infty(\mu, \kappa) = \log \int_Y \sup_{x : \mu(\{x\}) \ne 0} p(x, y) \, d\nu(y).$$ -/
theorem sibsonMutualInfo_top_eq_of_withDensity {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] (p : X → Y → ℝ≥0∞) (hp : ∀ x, Measurable (p x))
    (hκ : ∀ x, κ x = ν.withDensity (p x)) :
    sibsonMutualInfo ⊤ μ κ =
      ENNReal.ofReal (Real.log (maximalLeakagePartition μ p ν).toReal) := by
  let Z := maximalLeakagePartition μ p ν
  have hZ1 : 1 ≤ Z := one_le_maximalLeakagePartition μ ν κ p hκ
  have hZtop : Z ≠ ∞ := maximalLeakagePartition_ne_top μ ν κ p hp hκ
  have hZr1 : 1 ≤ Z.toReal := by simpa using ENNReal.toReal_mono hZtop hZ1
  have hZlog_nn : 0 ≤ Real.log Z.toReal := Real.log_nonneg hZr1
  have hZexp : ENNReal.ofReal (Real.exp (Real.log Z.toReal)) = Z := by
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one hZr1), ENNReal.ofReal_toReal hZtop]
  let Qstar := maximalLeakageTiltedMeasure μ p ν
  have hQstar : IsProbabilityMeasure Qstar :=
    isProbabilityMeasure_maximalLeakageTiltedMeasure μ ν κ p hp hκ
  refine le_antisymm ?_ ?_
  · refine (sibsonMutualInfo_le_of_isProbabilityMeasure ⊤ μ κ Qstar).trans ?_
    rw [renyiDiv_top, maxDiv_le_ofReal_iff hZlog_nn, hZexp, Measure.le_iff]
    have hZQstar : Z • Qstar = ν.withDensity (maximalLeakageIntegrand μ p) := by
      dsimp [Qstar]
      rw [maximalLeakageTiltedMeasure_def, smul_smul,
        ENNReal.mul_inv_cancel (zero_lt_one.trans_le hZ1).ne' hZtop, one_smul]
    intro E hE
    have hκle : ∀ x : X, μ {x} ≠ 0 → ∀ s : Set Y, κ x s ≤ (Z • Qstar) s := by
      intro x hx s
      rw [hZQstar, hκ x]
      exact withDensity_mono (Filter.Eventually.of_forall fun y ↦ le_iSup_of_le x (by simp [hx])) s
    rw [Measure.compProd_apply hE,
      show (Z • μ.prod Qstar) E = ∫⁻ x, (Z • Qstar) (Prod.mk x ⁻¹' E) ∂μ by
        rw [_root_.smul_apply, smul_eq_mul, Measure.prod_apply hE,
          ← lintegral_const_mul _ (measurable_measure_prodMk_left hE)]
        exact lintegral_congr fun x ↦ by simp]
    refine lintegral_mono_ae ?_
    rw [ae_iff]
    cases nonempty_fintype X
    let S_bad : Set X := {x : X | ¬ κ x (Prod.mk x ⁻¹' E) ≤ (Z • Qstar) (Prod.mk x ⁻¹' E)}
    change μ S_bad = 0
    rw [← (Set.toFinite S_bad).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_cases hμx : μ {x} = 0
    · exact hμx
    · exfalso
      exact ((Set.toFinite S_bad).mem_toFinset.1 hx) (hκle x hμx _)
  · rw [sibsonMutualInfo_def]
    refine le_sInf ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have : IsProbabilityMeasure Q := hQ
    dsimp only
    rw [renyiDiv_top]
    by_cases hc : maxDiv (μ ⊗ₘ κ) (μ.prod Q) = ∞
    · rw [hc]; exact le_top
    · have hdom := (maxDiv_le_iff hc).1 le_rfl
      have hZle := maximalLeakage_le_of_dom μ ν κ p hp hκ hdom
      rw [measure_univ, mul_one] at hZle
      set c := maxDiv (μ ⊗ₘ κ) (μ.prod Q)
      have hcr : (c : EReal) = (c.toReal : EReal) := (EReal.coe_ennreal_toReal hc).symm
      have hexp : EReal.exp (c : EReal) = ENNReal.ofReal (Real.exp c.toReal) := by
        rw [hcr, EReal.exp_coe]
      rw [hexp] at hZle
      have hZr_le : Z.toReal ≤ Real.exp c.toReal :=
        ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) hZle
      have hlog_le : Real.log Z.toReal ≤ c.toReal :=
        (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one hZr1)).2 hZr_le
      calc ENNReal.ofReal (Real.log Z.toReal)
          ≤ ENNReal.ofReal c.toReal := ENNReal.ofReal_le_ofReal hlog_le
        _ = c := ENNReal.ofReal_toReal hc

/-- **Issa–Wagner formula for finite alphabets**: on finite measurable singleton spaces $X$ and
$Y$, maximal information leakage equals
$\log \sum_{y \in Y} \max_{x : \mu(\{x\}) > 0} \kappa(x, \{y\})$. -/
theorem sibsonMutualInfo_top_eq_log_sum_sup {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] :
    sibsonMutualInfo ⊤ μ κ =
      ENNReal.ofReal (Real.log (∑ y : Y, ⨆ x : X,
        if μ {x} = 0 then 0 else (κ x {y}).toReal)) := by
  classical
  let p : X → Y → ℝ≥0∞ := fun x y ↦ κ x {y}
  have hp : ∀ x, Measurable (p x) := fun _ ↦ measurable_of_finite _
  have hκ : ∀ x, κ x = Measure.count.withDensity (p x) := fun x ↦ by
    ext s hs
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_fintype]
    simp only [Measure.count_singleton, mul_one, p]
    let fs := (Set.toFinite s).toFinset
    have hcoe : (fs : Set Y) = s := (Set.toFinite s).coe_toFinset
    calc κ x s = κ x (fs : Set Y) := by rw [hcoe]
      _ = ∑ y ∈ fs, κ x {y} := by rw [sum_measure_singleton]
      _ = ∑ y : Y, s.indicator (fun y ↦ κ x {y}) y := by
          have hind : ∀ y : Y, s.indicator (fun y ↦ κ x {y}) y =
              if y ∈ fs then κ x {y} else 0 := fun y ↦ by
            by_cases hy : y ∈ fs <;> simp [hy, ← hcoe]
          simp_rw [hind, Finset.sum_ite_mem, Finset.univ_inter]
  have hmain := sibsonMutualInfo_top_eq_of_withDensity μ Measure.count κ p hp hκ
  have hZ : (maximalLeakagePartition μ p Measure.count).toReal =
      ∑ y : Y, ⨆ x : X, if μ {x} = 0 then 0 else (κ x {y}).toReal := by
    rw [maximalLeakagePartition_def, lintegral_fintype]
    simp only [Measure.count_singleton, mul_one]
    rw [ENNReal.toReal_sum fun y _ ↦ ?_]
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hne : Nonempty X := ⟨(exists_singleton_pos_of_prob μ).choose⟩
      cases nonempty_fintype X
      have hle1 : ∀ x : X, (if μ {x} = 0 then (0 : ℝ≥0∞) else p x y) ≤ 1 := fun x ↦ by
        split_ifs
        · exact bot_le
        · exact prob_le_one
      have hterm : ∀ x : X,
          (if μ {x} = 0 then (0 : ℝ) else (κ x {y}).toReal) =
            (if μ {x} = 0 then (0 : ℝ≥0∞) else p x y).toReal := fun x ↦ by
        split_ifs <;> simp [p]
      simp_rw [hterm]
      rw [maximalLeakageIntegrand_def]
      let g : X → ℝ≥0∞ := fun x ↦ if μ {x} = 0 then 0 else p x y
      have htop : ∀ x : X, g x ≠ ∞ := fun x ↦ ne_top_of_le_ne_top ENNReal.one_ne_top (hle1 x)
      have hsup_top : (⨆ x : X, g x) ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le hle1)
      have hbdd : BddAbove (Set.range fun x : X ↦ (g x).toReal) :=
        Set.Finite.bddAbove (Set.finite_range _)
      refine le_antisymm ?_ ?_
      · have hle_ofReal : (⨆ x : X, g x) ≤ ENNReal.ofReal (⨆ x : X, (g x).toReal) := by
          refine iSup_le fun x ↦ ?_
          rw [← ENNReal.ofReal_toReal (htop x)]
          exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd x)
        exact ENNReal.toReal_le_of_le_ofReal (le_ciSup_of_le hbdd hne.some ENNReal.toReal_nonneg)
          hle_ofReal
      · refine ciSup_le fun x ↦ ENNReal.toReal_mono hsup_top (le_iSup g x)
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun x ↦ by
        split_ifs <;> [exact bot_le; exact prob_le_one])
  rw [hmain, hZ]

end MaximalLeakage

/-! ### Finite-Input Dominated Sibson–Pythagorean Identity -/

section DominatedSibson

/-- Pointwise Sibson density integrand
$(\sum_{x \in X} \mu(\{x\}) p(x, y)^\alpha)^{1 / \alpha}$ on the output space $Y$. -/
noncomputable def sibsonDensityIntegrand {X Y : Type*} [Fintype X] [MeasurableSpace X]
    (α : ℝ) (μ : Measure X) (p : X → Y → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  (∑ x : X, μ {x} * p x y ^ α) ^ α⁻¹

/-- Definitional unfolding of `sibsonDensityIntegrand`. -/
theorem sibsonDensityIntegrand_def {X Y : Type*} [Fintype X] [MeasurableSpace X]
    (α : ℝ) (μ : Measure X) (p : X → Y → ℝ≥0∞) (y : Y) :
    sibsonDensityIntegrand α μ p y = (∑ x : X, μ {x} * p x y ^ α) ^ α⁻¹ := (rfl)

/-- On the zero input measure and positive order $\alpha > 0$, `sibsonDensityIntegrand`
vanishes pointwise. -/
@[simp]
theorem sibsonDensityIntegrand_zero_measure {X Y : Type*} [Fintype X] [MeasurableSpace X]
    {α : ℝ} (hα : 0 < α) (p : X → Y → ℝ≥0∞) (y : Y) :
    sibsonDensityIntegrand α (0 : Measure X) p y = 0 := by
  simp [sibsonDensityIntegrand_def, ENNReal.zero_rpow_of_pos (inv_pos.2 hα)]

/-- Measurability of `sibsonDensityIntegrand` for measurable conditional densities. -/
theorem measurable_sibsonDensityIntegrand {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSpace Y] (α : ℝ) (μ : Measure X) {p : X → Y → ℝ≥0∞}
    (hp : ∀ x, Measurable (p x)) :
    Measurable (sibsonDensityIntegrand α μ p) := by
  refine Measurable.pow_const ?_ α⁻¹
  exact Finset.measurable_sum _ fun x _ ↦ ((hp x).pow_const α).const_mul _

/-- Sibson density partition integral
$Z_\alpha(\mu, p, \nu) =
  \int_Y (\sum_{x \in X} \mu(\{x\}) p(x, y)^\alpha)^{1/\alpha} \, d\nu(y)$. -/
noncomputable def sibsonDensityPartition {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSpace Y] (α : ℝ) (μ : Measure X) (p : X → Y → ℝ≥0∞) (ν : Measure Y) : ℝ≥0∞ :=
  ∫⁻ y, sibsonDensityIntegrand α μ p y ∂ν

/-- Definitional unfolding of `sibsonDensityPartition`. -/
theorem sibsonDensityPartition_def {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSpace Y] (α : ℝ) (μ : Measure X) (p : X → Y → ℝ≥0∞) (ν : Measure Y) :
    sibsonDensityPartition α μ p ν = ∫⁻ y, sibsonDensityIntegrand α μ p y ∂ν := (rfl)

/-- On the zero reference measure, `sibsonDensityPartition` vanishes. -/
@[simp]
theorem sibsonDensityPartition_zero_right {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSpace Y] (α : ℝ) (μ : Measure X) (p : X → Y → ℝ≥0∞) :
    sibsonDensityPartition α μ p 0 = 0 := by
  simp [sibsonDensityPartition_def]

/-- On the zero input measure and positive order $\alpha > 0$, `sibsonDensityPartition`
vanishes. -/
@[simp]
theorem sibsonDensityPartition_zero_left {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSpace Y] {α : ℝ} (hα : 0 < α) (p : X → Y → ℝ≥0∞) (ν : Measure Y) :
    sibsonDensityPartition α (0 : Measure X) p ν = 0 := by
  simp [sibsonDensityPartition_def, hα]

/-- Sibson tilted output measure $Q_\alpha^*$ proportional to `sibsonDensityIntegrand α μ p`. -/
noncomputable def sibsonDensityTiltedMeasure {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSpace Y] (α : ℝ) (μ : Measure X) (p : X → Y → ℝ≥0∞) (ν : Measure Y) :
    Measure Y :=
  (sibsonDensityPartition α μ p ν)⁻¹ • ν.withDensity (sibsonDensityIntegrand α μ p)

/-- Definitional unfolding of `sibsonDensityTiltedMeasure`. -/
theorem sibsonDensityTiltedMeasure_def {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSpace Y] (α : ℝ) (μ : Measure X) (p : X → Y → ℝ≥0∞) (ν : Measure Y) :
    sibsonDensityTiltedMeasure α μ p ν =
      (sibsonDensityPartition α μ p ν)⁻¹ • ν.withDensity (sibsonDensityIntegrand α μ p) := (rfl)

/-- On the zero reference measure, `sibsonDensityTiltedMeasure` is the zero measure. -/
@[simp]
theorem sibsonDensityTiltedMeasure_zero_right {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSpace Y] (α : ℝ) (μ : Measure X) (p : X → Y → ℝ≥0∞) :
    sibsonDensityTiltedMeasure α μ p 0 = 0 := by
  simp [sibsonDensityTiltedMeasure_def]

/-- Strict positivity $0 < Z_\alpha(\mu, p, \nu)$ of the Sibson density partition integral
for every positive real order $\alpha > 0$. -/
theorem sibsonDensityPartition_pos {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] {α : ℝ} (hα : 0 < α)
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (p : X → Y → ℝ≥0∞) (hκ : ∀ x, κ x = ν.withDensity (p x)) :
    0 < sibsonDensityPartition α μ p ν := by
  obtain ⟨x₀, hx₀⟩ := exists_singleton_pos_of_prob μ
  have hterm_le : ∀ y : Y,
      (μ {x₀}) ^ α⁻¹ * p x₀ y ≤ sibsonDensityIntegrand α μ p y := fun y ↦ by
    have hmul : μ {x₀} * p x₀ y ^ α ≤ ∑ x : X, μ {x} * p x y ^ α :=
      Finset.single_le_sum (f := fun x ↦ μ {x} * p x y ^ α) (fun _ _ ↦ bot_le)
        (Finset.mem_univ x₀)
    have hrpow := ENNReal.rpow_le_rpow hmul (inv_nonneg.2 hα.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hα.le), ENNReal.rpow_rpow_inv hα.ne'] at hrpow
    exact hrpow
  have hconst_top : (μ {x₀}) ^ α⁻¹ ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 hα.le) (measure_ne_top μ _)).ne
  have h1 : (μ {x₀}) ^ α⁻¹ ≤ sibsonDensityPartition α μ p ν := by
    calc (μ {x₀}) ^ α⁻¹
        = (μ {x₀}) ^ α⁻¹ * κ x₀ Set.univ := by rw [measure_univ, mul_one]
      _ = ∫⁻ y, (μ {x₀}) ^ α⁻¹ * p x₀ y ∂ν := by
          rw [hκ x₀, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
            ← lintegral_const_mul' _ _ hconst_top]
      _ ≤ sibsonDensityPartition α μ p ν := lintegral_mono hterm_le
  exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hx₀) (measure_ne_top μ _)).trans_le h1

/-- Finiteness $Z_\alpha(\mu, p, \nu) < \infty$ of the Sibson density partition integral for
every positive real order $\alpha > 0$. -/
theorem sibsonDensityPartition_ne_top {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] {α : ℝ} (hα : 0 < α)
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (p : X → Y → ℝ≥0∞) (hp : ∀ x, Measurable (p x)) (hκ : ∀ x, κ x = ν.withDensity (p x)) :
    sibsonDensityPartition α μ p ν ≠ ∞ := by
  obtain ⟨x₀, _⟩ := exists_singleton_pos_of_prob μ
  have hne : (Finset.univ : Finset X).Nonempty := ⟨x₀, Finset.mem_univ x₀⟩
  let C : ℝ≥0∞ := (Fintype.card X : ℝ≥0∞) ^ α⁻¹
  have hC_top : C ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.2 hα.le) (ENNReal.natCast_ne_top _)).ne
  have hle : ∀ y : Y, sibsonDensityIntegrand α μ p y ≤ C * ∑ x : X, p x y := fun y ↦ by
    set M : ℝ≥0∞ := Finset.univ.sup' hne fun x : X ↦ μ {x} * p x y ^ α
    obtain ⟨x₁, _, hx₁⟩ := Finset.exists_mem_eq_sup' hne fun x : X ↦ μ {x} * p x y ^ α
    have hsum_le : ∑ x : X, μ {x} * p x y ^ α ≤ (Fintype.card X : ℝ≥0∞) * M := by
      calc ∑ x : X, μ {x} * p x y ^ α
          ≤ ∑ _ : X, M :=
            Finset.sum_le_sum fun x _ ↦
              Finset.le_sup' (fun x : X ↦ μ {x} * p x y ^ α) (Finset.mem_univ x)
        _ = (Fintype.card X : ℝ≥0∞) * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hM_le : M ^ α⁻¹ ≤ ∑ x : X, p x y := by
      rw [show M = μ {x₁} * p x₁ y ^ α from hx₁,
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hα.le), ENNReal.rpow_rpow_inv hα.ne']
      have hμ1 : (μ {x₁}) ^ α⁻¹ ≤ 1 := ENNReal.rpow_le_one prob_le_one (inv_nonneg.2 hα.le)
      calc (μ {x₁}) ^ α⁻¹ * p x₁ y ≤ 1 * p x₁ y := mul_le_mul_of_nonneg_right hμ1 bot_le
        _ = p x₁ y := one_mul _
        _ ≤ ∑ x : X, p x y :=
          Finset.single_le_sum (f := fun x ↦ p x y) (fun _ _ ↦ bot_le) (Finset.mem_univ x₁)
    calc sibsonDensityIntegrand α μ p y
        ≤ ((Fintype.card X : ℝ≥0∞) * M) ^ α⁻¹ :=
          ENNReal.rpow_le_rpow hsum_le (inv_nonneg.2 hα.le)
      _ = C * M ^ α⁻¹ := ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hα.le)
      _ ≤ C * ∑ x : X, p x y := mul_le_mul_of_nonneg_left hM_le bot_le
  have hZ_le : sibsonDensityPartition α μ p ν ≤ C * (Fintype.card X : ℝ≥0∞) := by
    calc sibsonDensityPartition α μ p ν
        ≤ ∫⁻ y, C * ∑ x : X, p x y ∂ν := lintegral_mono hle
      _ = C * ∫⁻ y, ∑ x : X, p x y ∂ν :=
          lintegral_const_mul _ (Finset.measurable_sum _ fun x _ ↦ hp x)
      _ = C * ∑ x : X, ∫⁻ y, p x y ∂ν := by
          rw [lintegral_finsetSum _ fun x _ ↦ hp x]
      _ = C * ∑ x : X, κ x Set.univ := by
          congr 1
          exact Finset.sum_congr rfl fun x _ ↦ by
            rw [hκ x, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      _ = C * (Fintype.card X : ℝ≥0∞) := by simp
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hC_top (ENNReal.natCast_ne_top _)) hZ_le

/-- The tilted output measure `sibsonDensityTiltedMeasure α μ p ν` is a probability measure. -/
theorem isProbabilityMeasure_sibsonDensityTiltedMeasure {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] {α : ℝ} (hα : 0 < α)
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y)
    (κ : ProbabilityTheory.Kernel X Y) [ProbabilityTheory.IsMarkovKernel κ]
    (p : X → Y → ℝ≥0∞) (hp : ∀ x, Measurable (p x)) (hκ : ∀ x, κ x = ν.withDensity (p x)) :
    IsProbabilityMeasure (sibsonDensityTiltedMeasure α μ p ν) := by
  refine ⟨?_⟩
  have hZ0 : sibsonDensityPartition α μ p ν ≠ 0 :=
    (sibsonDensityPartition_pos hα μ ν κ p hκ).ne'
  have hZtop : sibsonDensityPartition α μ p ν ≠ ∞ :=
    sibsonDensityPartition_ne_top hα μ ν κ p hp hκ
  rw [sibsonDensityTiltedMeasure_def, _root_.smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← sibsonDensityPartition_def]
  exact ENNReal.inv_mul_cancel hZ0 hZtop

private lemma hellingerIntegral_eq_lintegral_rnDeriv_mul_of_ac {Ω : Type*} [MeasurableSpace Ω]
    {μ ν ρ : Measure Ω} [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    (hμν : μ ≪ ν) (hνρ : ν ≪ ρ) {α : ℝ} (hα₀ : 0 < α) :
    hellingerIntegral α μ ν = ∫⁻ x, μ.rnDeriv ρ x ^ α * ν.rnDeriv ρ x ^ (1 - α) ∂ρ := by
  rw [hellingerIntegral_of_pos_of_ac hα₀ hμν,
    ← lintegral_rnDeriv_mul hνρ ((Measure.measurable_rnDeriv μ ν).pow_const α).aemeasurable]
  have hchain : μ.rnDeriv ρ =ᵐ[ρ] fun x ↦ μ.rnDeriv ν x * ν.rnDeriv ρ x := by
    have hwd := Measure.rnDeriv_withDensity_left_of_absolutelyContinuous hνρ
      (Measure.measurable_rnDeriv μ ν).aemeasurable
    rwa [Measure.withDensity_rnDeriv_eq μ ν hμν] at hwd
  refine lintegral_congr_ae ?_
  filter_upwards [hchain, Measure.rnDeriv_ne_top ν ρ] with x hx hνtop
  rcases eq_or_ne (ν.rnDeriv ρ x) 0 with hν0 | hν0
  · simp [hx, hν0, ENNReal.zero_rpow_of_pos hα₀]
  · rw [hx, ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, mul_assoc,
      ← ENNReal.rpow_add _ _ hν0 hνtop, add_sub_cancel, ENNReal.rpow_one, mul_comm]

private lemma hellingerIntegral_compProd_prod_eq_of_withDensity {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] (μ : Measure X)
    [IsProbabilityMeasure μ] (ν : Measure Y) [SigmaFinite ν] (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] (p : X → Y → ℝ≥0∞) (hp : ∀ x, Measurable (p x))
    (hκ : ∀ x, κ x = ν.withDensity (p x)) (Q : Measure Y) [IsProbabilityMeasure Q]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    hellingerIntegral α (μ ⊗ₘ κ) (μ.prod Q) =
      sibsonDensityPartition α μ p ν ^ α *
        hellingerIntegral α (sibsonDensityTiltedMeasure α μ p ν) Q := by
  let g : Y → ℝ≥0∞ := sibsonDensityIntegrand α μ p
  let Z : ℝ≥0∞ := sibsonDensityPartition α μ p ν
  let Qstar : Measure Y := sibsonDensityTiltedMeasure α μ p ν
  have hQstar_prob : IsProbabilityMeasure Qstar :=
    isProbabilityMeasure_sibsonDensityTiltedMeasure hα₀ μ ν κ p hp hκ
  have hg_meas : Measurable g := measurable_sibsonDensityIntegrand α μ hp
  have hZ0 : Z ≠ 0 := (sibsonDensityPartition_pos hα₀ μ ν κ p hκ).ne'
  have hZtop : Z ≠ ∞ := sibsonDensityPartition_ne_top hα₀ μ ν κ p hp hκ
  have hZa0 : Z ^ α ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hZ0) hZtop).ne'
  have hg_pow : ∀ y : Y, g y ^ α = ∑ x : X, μ {x} * p x y ^ α := fun y ↦ by
    dsimp [g, sibsonDensityIntegrand]
    exact ENNReal.rpow_inv_rpow hα₀.ne' _
  let ρ : Measure Y := ν + Q
  have hνρ : ν ≪ ρ := Measure.le_add_right le_rfl |>.absolutelyContinuous
  have hQρ : Q ≪ ρ := Measure.le_add_left le_rfl |>.absolutelyContinuous
  let hν : Y → ℝ≥0∞ := ν.rnDeriv ρ
  let hQ : Y → ℝ≥0∞ := Q.rnDeriv ρ
  have hhν_meas : Measurable hν := Measure.measurable_rnDeriv ν ρ
  have hhQ_meas : Measurable hQ := Measure.measurable_rnDeriv Q ρ
  have hν_eq : ρ.withDensity hν = ν := Measure.withDensity_rnDeriv_eq ν ρ hνρ
  have hQ_eq : ρ.withDensity hQ = Q := Measure.withDensity_rnDeriv_eq Q ρ hQρ
  have hQstar_eq : Qstar = ρ.withDensity (fun y ↦ Z⁻¹ * g y * hν y) := by
    dsimp [Qstar]
    rw [sibsonDensityTiltedMeasure_def, ← withDensity_smul Z⁻¹ hg_meas, ← hν_eq,
      ← withDensity_mul ρ hhν_meas (hg_meas.const_smul Z⁻¹)]
    congr 1; ext y; simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hcomp_eq : μ ⊗ₘ κ = (μ.prod ρ).withDensity (fun ω ↦ p ω.1 ω.2 * hν ω.2) := by
    have hκρ : ∀ x, κ x = ρ.withDensity (fun y ↦ p x y * hν y) := fun x ↦ by
      rw [hκ x, ← hν_eq, ← withDensity_mul ρ hhν_meas (hp x)]
      congr 1; ext y; simp only [Pi.mul_apply]; ring
    exact compProd_eq_withDensity_prod μ ρ κ (fun x y ↦ p x y * hν y)
      (fun x ↦ (hp x).mul hhν_meas) hκρ
  have hprodQ_eq : μ.prod Q = (μ.prod ρ).withDensity (fun ω ↦ hQ ω.2) := by
    rw [← hQ_eq]
    have hfin : IsFiniteMeasure (ρ.withDensity hQ) := hQ_eq ▸ inferInstance
    exact prod_withDensity_snd μ ρ hhQ_meas
  have hprod_ac : μ.prod Q ≪ μ.prod ρ :=
    Measure.AbsolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl hQρ
  have hrn_comp : (μ ⊗ₘ κ).rnDeriv (μ.prod ρ) =ᵐ[μ.prod ρ] fun ω ↦ p ω.1 ω.2 * hν ω.2 := by
    rw [hcomp_eq]
    exact Measure.rnDeriv_withDensity (μ.prod ρ)
      ((measurable_uncurry_of_countable p hp).mul (hhν_meas.comp measurable_snd))
  have hrn_prodQ : (μ.prod Q).rnDeriv (μ.prod ρ) =ᵐ[μ.prod ρ] fun ω ↦ hQ ω.2 := by
    rw [hprodQ_eq]
    exact Measure.rnDeriv_withDensity (μ.prod ρ) (hhQ_meas.comp measurable_snd)
  have hrn_Qstar : Qstar.rnDeriv ρ =ᵐ[ρ] fun y ↦ Z⁻¹ * g y * hν y := by
    rw [hQstar_eq]
    exact Measure.rnDeriv_withDensity ρ ((hg_meas.const_mul Z⁻¹).mul hhν_meas)
  have hrn_Q : Q.rnDeriv ρ =ᵐ[ρ] hQ := by
    rw [← hQ_eq]
    exact Measure.rnDeriv_withDensity ρ hhQ_meas
  have hformula :
      (∫⁻ ω : X × Y,
          (μ ⊗ₘ κ).rnDeriv (μ.prod ρ) ω ^ α *
            (μ.prod Q).rnDeriv (μ.prod ρ) ω ^ (1 - α) ∂(μ.prod ρ)) =
        Z ^ α * ∫⁻ y : Y, Qstar.rnDeriv ρ y ^ α * Q.rnDeriv ρ y ^ (1 - α) ∂ρ := by
    have hL : (∫⁻ ω, (μ ⊗ₘ κ).rnDeriv (μ.prod ρ) ω ^ α *
          (μ.prod Q).rnDeriv (μ.prod ρ) ω ^ (1 - α) ∂(μ.prod ρ)) =
        ∫⁻ ω : X × Y, (p ω.1 ω.2 * hν ω.2) ^ α * hQ ω.2 ^ (1 - α) ∂(μ.prod ρ) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hrn_comp, hrn_prodQ] with ω hω1 hω2
      rw [hω1, hω2]
    have hR : (∫⁻ y, Qstar.rnDeriv ρ y ^ α * Q.rnDeriv ρ y ^ (1 - α) ∂ρ) =
        ∫⁻ y, (Z⁻¹ * g y * hν y) ^ α * hQ y ^ (1 - α) ∂ρ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hrn_Qstar, hrn_Q] with y hy1 hy2
      rw [hy1, hy2]
    rw [hL, hR, lintegral_prod_symm (fun ω : X × Y ↦ (p ω.1 ω.2 * hν ω.2) ^ α * hQ ω.2 ^ (1 - α))
      ((((measurable_uncurry_of_countable p hp).mul (hhν_meas.comp measurable_snd)).pow_const α).mul
        ((hhQ_meas.comp measurable_snd).pow_const (1 - α))).aemeasurable]
    have hinner : ∀ y : Y,
        (∫⁻ x : X, (p x y * hν y) ^ α * hQ y ^ (1 - α) ∂μ) =
          Z ^ α * ((Z⁻¹ * g y * hν y) ^ α * hQ y ^ (1 - α)) := fun y ↦ by
      rw [lintegral_fintype_mul]
      have hterm : ∀ x : X,
          μ {x} * ((p x y * hν y) ^ α * hQ y ^ (1 - α)) =
            (μ {x} * p x y ^ α) * (hν y ^ α * hQ y ^ (1 - α)) := fun x ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hα₀.le]
        ring
      simp_rw [hterm, ← Finset.sum_mul]
      calc (∑ x : X, μ {x} * p x y ^ α) * (hν y ^ α * hQ y ^ (1 - α))
          = g y ^ α * (hν y ^ α * hQ y ^ (1 - α)) := by rw [hg_pow y]
        _ = (Z * Z⁻¹) ^ α * g y ^ α * (hν y ^ α * hQ y ^ (1 - α)) := by
            rw [ENNReal.mul_inv_cancel hZ0 hZtop, ENNReal.one_rpow, one_mul]
        _ = Z ^ α * ((Z⁻¹ * g y * hν y) ^ α * hQ y ^ (1 - α)) := by
            rw [ENNReal.mul_rpow_of_nonneg Z Z⁻¹ hα₀.le,
              ENNReal.mul_rpow_of_nonneg (Z⁻¹ * g y) (hν y) hα₀.le,
              ENNReal.mul_rpow_of_nonneg Z⁻¹ (g y) hα₀.le]
            ring
    simp_rw [hinner]
    rw [lintegral_const_mul (f := fun y : Y ↦ (Z⁻¹ * g y * hν y) ^ α * hQ y ^ (1 - α)) _
      ((((hg_meas.const_mul Z⁻¹).mul hhν_meas).pow_const α).mul (hhQ_meas.pow_const (1 - α)))]
  rcases lt_or_gt_of_ne hα₁ with hlt | hgt
  · rw [hellingerIntegral_eq_lintegral_rnDeriv_mul hprod_ac hα₀ hlt,
      hellingerIntegral_eq_lintegral_rnDeriv_mul hQρ hα₀ hlt]
    exact hformula
  · have hac_iff : (μ ⊗ₘ κ) ≪ μ.prod Q ↔ Qstar ≪ Q := by
      refine ⟨fun h ↦ Measure.AbsolutelyContinuous.mk fun B hB hQB ↦ ?_,
          fun h ↦ Measure.AbsolutelyContinuous.mk fun E hE hprodE ↦ ?_⟩
      · have hnull : ∀ x : X, μ {x} ≠ 0 → ∫⁻ y in B, p x y ∂ν = 0 := fun x hx ↦ by
          have hcomp0 : (μ ⊗ₘ κ) ({x} ×ˢ B) = 0 :=
            h (by simp [Measure.prod_prod, hQB])
          rw [Measure.compProd_apply_prod (measurableSet_singleton x) hB,
            Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
            mul_eq_zero] at hcomp0
          rcases hcomp0 with hμ0 | hκ0
          · exact absurd hμ0 hx
          · rwa [hκ x, withDensity_apply _ hB] at hκ0
        have hae : ∀ᵐ y ∂(ν.restrict B), ∀ x : X, μ {x} ≠ 0 → p x y = 0 := by
          rw [ae_all_iff]
          intro x
          by_cases hx : μ {x} = 0
          · exact Filter.Eventually.of_forall fun y hne ↦ absurd hx hne
          · have hint0 : ∫⁻ y, p x y ∂(ν.restrict B) = 0 := hnull x hx
            have haex := (lintegral_eq_zero_iff (hp x)).1 hint0
            exact haex.mono fun y hy _ ↦ hy
        have hae_g : ∀ᵐ y ∂(ν.restrict B), g y = 0 := hae.mono fun y hy ↦ by
          dsimp [g, sibsonDensityIntegrand]
          have hsum0 : ∑ x : X, μ {x} * p x y ^ α = 0 :=
            Finset.sum_eq_zero fun x _ ↦ by
              by_cases hx : μ {x} = 0
              · simp [hx]
              · simp [hy x hx, ENNReal.zero_rpow_of_pos hα₀]
          rw [hsum0, ENNReal.zero_rpow_of_pos (inv_pos.2 hα₀)]
        dsimp [Qstar]
        rw [sibsonDensityTiltedMeasure_def, _root_.smul_apply, smul_eq_mul,
          withDensity_apply _ hB, lintegral_eq_zero_iff' hg_meas.aemeasurable |>.2 hae_g,
          mul_zero]
      · rw [Measure.prod_apply hE, lintegral_eq_zero_iff (measurable_measure_prodMk_left hE),
          Filter.EventuallyEq, ae_iff] at hprodE
        simp only [Pi.zero_apply] at hprodE
        rw [Measure.compProd_apply hE,
          lintegral_eq_zero_iff (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hE),
          Filter.EventuallyEq, ae_iff]
        let S : Set X := {x : X | ¬ κ x (Prod.mk x ⁻¹' E) = 0}
        change μ S = 0
        rw [← (Set.toFinite S).coe_toFinset, ← sum_measure_singleton]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        by_cases hμx : μ {x} = 0
        · exact hμx
        · exfalso
          let B : Set Y := Prod.mk x ⁻¹' E
          have hB : MeasurableSet B := measurable_prodMk_left hE
          have hQx : Q B = 0 := by
            by_contra hne
            exact hμx (measure_mono_null (Set.singleton_subset_iff.2 hne) hprodE)
          have hQstarx : Qstar B = 0 := h hQx
          rw [show Qstar B = Z⁻¹ * ∫⁻ y in B, g y ∂ν by
                dsimp [Qstar]
                rw [sibsonDensityTiltedMeasure_def, _root_.smul_apply, smul_eq_mul,
                  withDensity_apply _ hB],
            mul_eq_zero] at hQstarx
          have hint0 : ∫⁻ y in B, g y ∂ν = 0 :=
            hQstarx.resolve_left (ENNReal.inv_ne_zero.2 hZtop)
          have haeg : ∀ᵐ y ∂(ν.restrict B), g y = 0 :=
            (lintegral_eq_zero_iff hg_meas).1 hint0
          have haep : ∀ᵐ y ∂(ν.restrict B), p x y = 0 := haeg.mono fun y hy ↦ by
            have hsum0 : ∑ x' : X, μ {x'} * p x' y ^ α = 0 := by
              rw [← hg_pow y, hy, ENNReal.zero_rpow_of_pos hα₀]
            have hle0 : μ {x} * p x y ^ α ≤ 0 := by
              calc μ {x} * p x y ^ α
                  ≤ ∑ x' : X, μ {x'} * p x' y ^ α :=
                    Finset.single_le_sum (f := fun x' ↦ μ {x'} * p x' y ^ α)
                      (fun _ _ ↦ bot_le) (Finset.mem_univ x)
                _ = 0 := hsum0
            have hmul0 : μ {x} * p x y ^ α = 0 := nonpos_iff_eq_zero.1 hle0
            have hp0 : p x y ^ α = 0 := (mul_eq_zero.1 hmul0).resolve_left hμx
            by_contra hpne
            rcases eq_or_ne (p x y) ∞ with hptop | hptop'
            · rw [hptop, ENNReal.top_rpow_of_pos hα₀] at hp0
              exact ENNReal.top_ne_zero hp0
            · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hpne) hptop').ne' hp0
          have hκ0 : κ x B = 0 := by
            rw [hκ x, withDensity_apply _ hB]
            exact (lintegral_eq_zero_iff' (hp x).aemeasurable).2 haep
          exact ((Set.toFinite S).mem_toFinset.1 hx) hκ0
    by_cases hQstar_ac : Qstar ≪ Q
    · have hprod_ac' : (μ ⊗ₘ κ) ≪ μ.prod Q := hac_iff.2 hQstar_ac
      rw [hellingerIntegral_eq_lintegral_rnDeriv_mul_of_ac hprod_ac' hprod_ac hα₀,
        hellingerIntegral_eq_lintegral_rnDeriv_mul_of_ac hQstar_ac hQρ hα₀]
      exact hformula
    · have hnotac_prod : ¬ (μ ⊗ₘ κ) ≪ μ.prod Q := mt hac_iff.1 hQstar_ac
      rw [hellingerIntegral_of_one_lt_of_not_ac hgt hnotac_prod,
        hellingerIntegral_of_one_lt_of_not_ac hgt hQstar_ac,
        ENNReal.mul_top hZa0]

/-- **Continuous-output Sibson–Pythagorean identity**: for finite input space $X$, $\sigma$-finite
reference measure $\nu$ on $Y$, finite order $\alpha \in (0, 1) \cup (1, \infty)$, and any output
probability measure $Q$ on $Y$,
$$D_\alpha(\mu \otimes \kappa \Vert \mu \times Q) =
  D_\alpha(Q_Y^* \Vert Q) + \frac{\alpha}{\alpha - 1}\log Z_\alpha(\mu, p, \nu).$$ -/
theorem renyiDiv_compProd_prod_eq_add_sibson_of_withDensity {X Y : Type*} [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] (μ : Measure X)
    [IsProbabilityMeasure μ] (ν : Measure Y) [SigmaFinite ν] (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] (p : X → Y → ℝ≥0∞) (hp : ∀ x, Measurable (p x))
    (hκ : ∀ x, κ x = ν.withDensity (p x)) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (Q : Measure Y) [IsProbabilityMeasure Q] :
    renyiDiv (ENNReal.ofReal α) (μ ⊗ₘ κ) (μ.prod Q) =
      renyiDiv (ENNReal.ofReal α) (sibsonDensityTiltedMeasure α μ p ν) Q +
        ENNReal.ofReal (α / (α - 1) * Real.log (sibsonDensityPartition α μ p ν).toReal) := by
  let Qstar : Measure Y := sibsonDensityTiltedMeasure α μ p ν
  have hQstar_prob : IsProbabilityMeasure Qstar :=
    isProbabilityMeasure_sibsonDensityTiltedMeasure hα₀ μ ν κ p hp hκ
  have hZ0 : sibsonDensityPartition α μ p ν ≠ 0 :=
    (sibsonDensityPartition_pos hα₀ μ ν κ p hκ).ne'
  have hZtop : sibsonDensityPartition α μ p ν ≠ ∞ :=
    sibsonDensityPartition_ne_top hα₀ μ ν κ p hp hκ
  set Z : ℝ := (sibsonDensityPartition α μ p ν).toReal
  have hZ : 0 < Z := ENNReal.toReal_pos hZ0 hZtop
  have hZa : 0 < Z ^ α := Real.rpow_pos_of_pos hZ α
  have hZpow : sibsonDensityPartition α μ p ν ^ α = ENNReal.ofReal (Z ^ α) := by
    rw [show sibsonDensityPartition α μ p ν = ENNReal.ofReal Z from
          (ENNReal.ofReal_toReal hZtop).symm,
      ENNReal.ofReal_rpow_of_nonneg hZ.le hα₀.le]
  have hself : ENNReal.ofReal (Z ^ α) = hellingerIntegral α (μ ⊗ₘ κ) (μ.prod Qstar) := by
    have h := hellingerIntegral_compProd_prod_eq_of_withDensity μ ν κ p hp hκ Qstar hα₀ hα₁
    simpa [Qstar, hZpow, hellingerIntegral_self Qstar hα₀.le] using h.symm
  have hI_nn : 0 ≤ α / (α - 1) * Real.log Z := by
    rcases lt_or_gt_of_ne hα₁ with hlt | hgt
    · have hZa_le1 : Z ^ α ≤ 1 := ENNReal.ofReal_le_one.1
        (hself.le.trans (hellingerIntegral_le_one hlt.le))
      have hlogZ_np : Real.log Z ≤ 0 := by
        have h := Real.log_nonpos hZa.le hZa_le1
        rw [Real.log_rpow hZ] at h
        exact nonpos_of_mul_nonpos_right h hα₀
      exact mul_nonneg_of_nonpos_of_nonpos
        (div_nonpos_of_nonneg_of_nonpos hα₀.le (sub_nonpos.2 hlt.le)) hlogZ_np
    · have hZa_ge1 : 1 ≤ Z ^ α := ENNReal.one_le_ofReal.1
        ((one_le_hellingerIntegral hgt).trans_eq hself.symm)
      have hlogZ_nn : 0 ≤ Real.log Z := by
        have h := Real.log_nonneg hZa_ge1
        rw [Real.log_rpow hZ] at h
        exact nonneg_of_mul_nonneg_right h hα₀
      exact mul_nonneg (div_nonneg hα₀.le (sub_nonneg.2 hgt.le)) hlogZ_nn
  rw [renyiDiv_ofReal hα₀ hα₁, renyiDiv_ofReal hα₀ hα₁,
    hellingerIntegral_compProd_prod_eq_of_withDensity μ ν κ p hp hκ Q hα₀ hα₁,
    hZpow, ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos hZa, Real.log_rpow hZ]
  let c : ℝ := (α - 1)⁻¹
  let r : ℝ := α * Real.log Z
  have hc_distrib : ∀ L : EReal,
      (α < 1 ∧ L ≤ 0 ∨ 1 < α ∧ 0 ≤ L) →
        0 ≤ (c : EReal) * L ∧
          (c : EReal) * ((r : EReal) + L) = (c : EReal) * L + ((c * r : ℝ) : EReal) := by
    intro L
    induction L with
    | bot =>
      rintro (⟨hlt, _⟩ | ⟨_, hge⟩)
      · have hc_neg : c < 0 := inv_lt_zero.2 (sub_lt_zero.2 hlt)
        have hbot : (r : EReal) + ⊥ = ⊥ := rfl
        rw [hbot, EReal.coe_mul_bot_of_neg hc_neg]
        exact ⟨le_top, (EReal.top_add_coe (c * r)).symm⟩
      · exact absurd hge (by simp)
    | coe x =>
      intro hcase
      refine ⟨?_, ?_⟩
      · rw [← EReal.coe_mul, EReal.coe_nonneg]
        rcases hcase with ⟨hlt, hle⟩ | ⟨hgt, hge⟩
        · exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 (sub_nonpos.2 hlt.le))
            (EReal.coe_nonpos.1 hle)
        · exact mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hgt.le)) (EReal.coe_nonneg.1 hge)
      · rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
        congr 1; ring
    | top =>
      rintro (⟨_, hle⟩ | ⟨hgt, _⟩)
      · exact absurd hle (by simp)
      · have hc_pos : 0 < c := inv_pos.2 (sub_pos.2 hgt)
        rw [EReal.coe_add_top, EReal.coe_mul_top_of_pos hc_pos]
        exact ⟨le_top, (EReal.top_add_coe (c * r)).symm⟩
  have hL_cond : α < 1 ∧ ENNReal.log (hellingerIntegral α Qstar Q) ≤ 0 ∨
      1 < α ∧ 0 ≤ ENNReal.log (hellingerIntegral α Qstar Q) :=
    (lt_or_gt_of_ne hα₁).imp
      (fun hlt ↦ ⟨hlt, ENNReal.log_le_zero_iff.2 (hellingerIntegral_le_one hlt.le)⟩)
      (fun hgt ↦ ⟨hgt, ENNReal.zero_le_log_iff.2 (one_le_hellingerIntegral hgt)⟩)
  obtain ⟨hcL_nn, hdistrib⟩ := hc_distrib (ENNReal.log (hellingerIntegral α Qstar Q)) hL_cond
  have hcr_eq : c * r = α / (α - 1) * Real.log Z := by dsimp [c, r]; ring
  rw [hdistrib, hcr_eq, EReal.toENNReal_add hcL_nn (EReal.coe_nonneg.2 hI_nn),
    EReal.real_coe_toENNReal]

/-- **Closed-form Sibson mutual information for finite-input dominated kernels**: for finite input
space $X$, $\sigma$-finite reference measure $\nu$ on $Y$, and finite order
$\alpha \in (0, 1) \cup (1, \infty)$,
$$I_\alpha(\mu, \kappa) = \frac{\alpha}{\alpha - 1} \log \int_Y
  \Big(\sum_{x \in X} \mu(\{x\}) p(x, y)^\alpha\Big)^{1/\alpha} \, d\nu(y).$$ -/
theorem sibsonMutualInfo_ofReal_eq_of_withDensity {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [SigmaFinite ν] (κ : ProbabilityTheory.Kernel X Y)
    [ProbabilityTheory.IsMarkovKernel κ] (p : X → Y → ℝ≥0∞) (hp : ∀ x, Measurable (p x))
    (hκ : ∀ x, κ x = ν.withDensity (p x)) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    sibsonMutualInfo (ENNReal.ofReal α) μ κ =
      ENNReal.ofReal (α / (α - 1) * Real.log (sibsonDensityPartition α μ p ν).toReal) := by
  let Qstar : Measure Y := sibsonDensityTiltedMeasure α μ p ν
  have hQstar_prob : IsProbabilityMeasure Qstar :=
    isProbabilityMeasure_sibsonDensityTiltedMeasure hα₀ μ ν κ p hp hκ
  refine le_antisymm ?_ ?_
  · refine (sibsonMutualInfo_le_of_isProbabilityMeasure (ENNReal.ofReal α) μ κ Qstar).trans_eq ?_
    rw [renyiDiv_compProd_prod_eq_add_sibson_of_withDensity μ ν κ p hp hκ hα₀ hα₁ Qstar,
      renyiDiv_self, zero_add]
  · rw [sibsonMutualInfo_def]
    refine le_sInf ?_
    rintro _ ⟨Q, hQ, rfl⟩
    have : IsProbabilityMeasure Q := hQ
    dsimp only
    rw [renyiDiv_compProd_prod_eq_add_sibson_of_withDensity μ ν κ p hp hκ hα₀ hα₁ Q]
    exact le_add_self

end DominatedSibson

/-! ### Non-vacuity and sharpness witnesses on `Bool` -/

section BoolWitnesses

/-- Witness on `Bool`: uniform prior $\mu$ and identity kernel `Kernel.id` satisfy
$I_\infty(\mu, \mathrm{id}) = \log 2 \in (0, \infty)$. -/
theorem exists_bool_sibsonMutualInfo_top_pos_lt_top :
    ∃ (μ : Measure Bool) (κ : ProbabilityTheory.Kernel Bool Bool),
      IsProbabilityMeasure μ ∧ ProbabilityTheory.IsMarkovKernel κ ∧
        sibsonMutualInfo ⊤ μ κ = ENNReal.ofReal (Real.log 2) ∧
        0 < sibsonMutualInfo ⊤ μ κ ∧ sibsonMutualInfo ⊤ μ κ < ∞ := by
  let μ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hμ_sing : ∀ b : Bool, μ {b} = 2⁻¹ := fun b ↦ by cases b <;> simp [μ]
  have hμ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  have hItop : sibsonMutualInfo ⊤ μ ProbabilityTheory.Kernel.id = ENNReal.ofReal (Real.log 2) := by
    rw [sibsonMutualInfo_top_eq_log_sum_sup, Fintype.sum_bool]
    have hterm : ∀ b : Bool,
        (⨆ x : Bool, if μ {x} = 0 then (0 : ℝ) else
          (ProbabilityTheory.Kernel.id x {b}).toReal) = 1 := fun b ↦ by
      refine le_antisymm (ciSup_le fun x ↦ ?_) ?_
      · rw [ite_eq_right (by rw [hμ_sing]; exact ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      · refine le_ciSup_of_le (Set.Finite.bddAbove (Set.finite_range _)) b ?_
        rw [ite_eq_right (by rw [hμ_sing]; exact ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top),
          ProbabilityTheory.Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton b),
          indicator_of_mem rfl, Pi.one_apply, ENNReal.toReal_one]
    rw [hterm true, hterm false, one_add_one_eq_two]
  exact ⟨μ, ProbabilityTheory.Kernel.id, hμ, inferInstance, hItop,
    hItop ▸ ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two),
    hItop ▸ ENNReal.ofReal_lt_top⟩

/-- Strict data-processing witness on `Bool`: composing `Kernel.id` with a constant kernel strictly
reduces maximal information leakage from $\log 2$ to $0$. -/
theorem exists_bool_sibsonMutualInfo_comp_lt :
    ∃ (μ : Measure Bool) (κ η : ProbabilityTheory.Kernel Bool Bool),
      IsProbabilityMeasure μ ∧ ProbabilityTheory.IsMarkovKernel κ ∧
        ProbabilityTheory.IsMarkovKernel η ∧
        sibsonMutualInfo ⊤ μ (η ∘ₖ κ) < sibsonMutualInfo ⊤ μ κ := by
  obtain ⟨μ, κ, hμ, hκ, _, hpos, _⟩ := exists_bool_sibsonMutualInfo_top_pos_lt_top
  let η : ProbabilityTheory.Kernel Bool Bool :=
    ProbabilityTheory.Kernel.const Bool (Measure.dirac true)
  have hcomp : η ∘ₖ κ = η := by
    ext x s hs
    rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ hs]
    simp only [η, ProbabilityTheory.Kernel.const_apply]
    rw [lintegral_const, measure_univ, mul_one]
  exact ⟨μ, κ, η, hμ, hκ, inferInstance, by rw [hcomp, sibsonMutualInfo_const]; exact hpos⟩

end BoolWitnesses

end InformationTheory
