module

public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Sufficiency.HalmosSavage
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Statistics.Sufficiency.CochranSampleMean
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Measure-Theoretic Sufficiency and the Neyman–Fisher Factorization Theorem

Measure-theoretic sufficiency for sub-$\sigma$-algebras
(`ProbabilityTheory.IsSufficientSigmaAlgebra`, consolidated onto
`ProbabilityTheory.IsSufficientSigma`) and measurable statistics
(`ProbabilityTheory.IsCondExpSufficientStatistic`, consolidated onto
`ProbabilityTheory.IsCondExpSufficient`), equivalence with parameter-free conditional expectations
of bounded measurable functions, composition invariance, the unconditional Neyman–Fisher
factorization theorem and its dominated converse, maximum-likelihood factorization invariance, and
positive and negative witnesses on canonical Gaussian families.

## Main declarations

- `ProbabilityTheory.IsSufficientSigmaAlgebra`: sufficiency of a sub-$\sigma$-algebra $m \le m_0$
  for a family of measures $P : \Theta \to \mathrm{Measure}\,\Omega$ (backed by
  `ProbabilityTheory.IsSufficientSigma`), with `ProbabilityTheory.isSufficientSigmaAlgebra_def`,
  `ProbabilityTheory.isSufficientSigmaAlgebra_iff`, `ProbabilityTheory.IsSufficientSigmaAlgebra.le`,
  `ProbabilityTheory.IsSufficientSigmaAlgebra.condExp_indicator`,
  `ProbabilityTheory.isSufficientSigmaAlgebra_congr`,
  `ProbabilityTheory.IsSufficientSigmaAlgebra.condExp_bounded`, and
  `ProbabilityTheory.isSufficientSigmaAlgebra_iff_bounded`.
- `ProbabilityTheory.IsCondExpSufficientStatistic`: sufficiency of a measurable statistic
  $T : \Omega \to S$ via its generated sub-$\sigma$-algebra `MeasurableSpace.comap T mS` (backed by
  `ProbabilityTheory.IsCondExpSufficient`), with
  `ProbabilityTheory.isCondExpSufficientStatistic_def`,
  `ProbabilityTheory.isCondExpSufficientStatistic_iff`,
  `ProbabilityTheory.IsCondExpSufficientStatistic.measurable`,
  `ProbabilityTheory.IsCondExpSufficientStatistic.isSufficientSigmaAlgebra`,
  `ProbabilityTheory.IsCondExpSufficientStatistic.exists_measurable_condExp_indicator`,
  `ProbabilityTheory.IsCondExpSufficientStatistic.exists_measurable_condExp_bounded`,
  `ProbabilityTheory.IsCondExpSufficientStatistic.comp`,
  `ProbabilityTheory.IsCondExpSufficientStatistic.comp_of_leftInverse`,
  `ProbabilityTheory.IsCondExpSufficientStatistic.comp_measurableEmbedding`,
  `ProbabilityTheory.IsCondExpSufficientStatistic.comp_measurableEquiv`, and
  `ProbabilityTheory.isCondExpSufficientStatistic_id`.
- `ProbabilityTheory.IsCondExpSufficientStatistic.of_withDensity_comp`,
  `ProbabilityTheory.neyman_fisher_factorization_ennreal`,
  `ProbabilityTheory.neyman_fisher_factorization`,
  `ProbabilityTheory.exists_withDensity_factorization_of_isCondExpSufficientStatistic`, and
  `ProbabilityTheory.neyman_fisher_factorization_iff`: Neyman–Fisher factorization theorem and its
  dominated converse.
- `ProbabilityTheory.mle_factorization_invariance` and
  `ProbabilityTheory.mle_factorization_invariance_ennreal`: invariance of maximum-likelihood
  maximizers under Neyman–Fisher density factorization.
- `ProbabilityTheory.isCondExpSufficientStatistic_gaussianReal_id`,
  `ProbabilityTheory.isCondExpSufficientStatistic_sampleMean_pi_gaussianReal`,
  `ProbabilityTheory.not_isCondExpSufficientStatistic_const_gaussianReal`, and
  `ProbabilityTheory.gaussianReal_pi_mle_iff_eq_sampleMean`: positive and negative witnesses on
  canonical Gaussian location families.

## References

* Shaohan Wu, Brian Hughes, *Antenna Impedance Estimation in Correlated Rayleigh Fading
  Channels*, arXiv:2307.03600 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### Sufficiency of sub-σ-algebras and measurable statistics -/

section SufficiencyDefinitions

/-- A $\sigma$-algebra $m$ on $\Omega$ is **sufficient** for a family of measures
$P : \Theta \to \mathrm{Measure}\,\Omega$ (relative to the ambient measurable space $m_0$) if
$m \le m_0$ and for every $m_0$-measurable set $A \subseteq \Omega$, there exists a parameter-free
$m$-measurable function $\varphi : \Omega \to \mathbb{R}$ serving as a version of the conditional
probability $\mathbb{E}_{P(\theta)}[\mathbf{1}_A \mid m]$ for every $\theta \in \Theta$. -/
@[expose] def IsSufficientSigmaAlgebra {Θ Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Θ → Measure Ω) (m : MeasurableSpace Ω) : Prop :=
  IsSufficientSigma P m

/-- Equivalence between `ProbabilityTheory.IsSufficientSigmaAlgebra` and the canonical
`ProbabilityTheory.IsSufficientSigma` predicate. -/
theorem isSufficientSigmaAlgebra_iff_isSufficientSigma {Θ Ω : Type*} [m₀ : MeasurableSpace Ω]
    {P : Θ → Measure Ω} {m : MeasurableSpace Ω} :
    IsSufficientSigmaAlgebra (m₀ := m₀) P m ↔ IsSufficientSigma P m :=
  Iff.rfl

/-- Unfolding characterization of `ProbabilityTheory.IsSufficientSigmaAlgebra`. -/
theorem isSufficientSigmaAlgebra_def {Θ Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Θ → Measure Ω) (m : MeasurableSpace Ω) :
    @IsSufficientSigmaAlgebra Θ Ω m₀ P m ↔
      m ≤ m₀ ∧ ∀ A : Set Ω, MeasurableSet[m₀] A →
        ∃ φ : Ω → ℝ, Measurable[m] φ ∧
          ∀ θ : Θ, (P θ)[A.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[P θ] φ :=
  ⟨fun ⟨hm, h⟩ ↦ ⟨hm, fun A hA ↦
      let ⟨ψ, hsm, hae⟩ := h A hA; ⟨ψ, hsm.measurable, hae⟩⟩,
   fun ⟨hm, h⟩ ↦ ⟨hm, fun A hA ↦
      let ⟨φ, hmeas, hae⟩ := h A hA; ⟨φ, hmeas.stronglyMeasurable, hae⟩⟩⟩

/-- Unfolding characterization of `ProbabilityTheory.IsSufficientSigmaAlgebra` with implicit
arguments. -/
theorem isSufficientSigmaAlgebra_iff {Θ Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Θ → Measure Ω} :
    IsSufficientSigmaAlgebra P m ↔
      m ≤ m₀ ∧ ∀ A : Set Ω, MeasurableSet[m₀] A →
        ∃ φ : Ω → ℝ, Measurable[m] φ ∧
          ∀ θ : Θ, (P θ)[A.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[P θ] φ :=
  isSufficientSigmaAlgebra_def P m

/-- A sufficient $\sigma$-algebra is a sub-$\sigma$-algebra of the ambient measurable space. -/
theorem IsSufficientSigmaAlgebra.le {Θ Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Θ → Measure Ω} (hP : IsSufficientSigmaAlgebra P m) :
    m ≤ m₀ :=
  IsSufficientSigma.le hP

/-- Elimination rule for `ProbabilityTheory.IsSufficientSigmaAlgebra` on measurable indicator
functions. -/
theorem IsSufficientSigmaAlgebra.condExp_indicator {Θ Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Θ → Measure Ω} (hP : IsSufficientSigmaAlgebra P m)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∃ φ : Ω → ℝ, Measurable[m] φ ∧
      ∀ θ : Θ, (P θ)[A.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[P θ] φ :=
  let ⟨φ, hsm, hae⟩ := IsSufficientSigma.exists_condExp_indicator hP hA
  ⟨φ, hsm.measurable, hae⟩

/-- Sufficiency of a $\sigma$-algebra is invariant under equality of $\sigma$-algebras. -/
theorem isSufficientSigmaAlgebra_congr {Θ Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] {P : Θ → Measure Ω} (h : m₁ = m₂) :
    IsSufficientSigmaAlgebra P m₁ ↔ IsSufficientSigmaAlgebra P m₂ :=
  isSufficientSigma_congr h

/-- If $m$ is sufficient for a family of finite measures $P : \Theta \to \mathrm{Measure}\,\Omega$,
then every bounded $m_0$-measurable function $f : \Omega \to \mathbb{R}$ admits a parameter-free
$m$-measurable version of its conditional expectation $\mathbb{E}_{P(\theta)}[f \mid m]$. -/
theorem IsSufficientSigmaAlgebra.condExp_bounded
    {Θ Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)]
    (hP : IsSufficientSigmaAlgebra P m) {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    ∃ φ : Ω → ℝ, Measurable[m] φ ∧ ∀ θ : Θ, (P θ)[f | m] =ᵐ[P θ] φ :=
  let ⟨φ, hsm, hae⟩ := IsSufficientSigma.condExp_bounded hP hf hC
  ⟨φ, hsm.measurable, hae⟩

/-- For a family of finite measures, a $\sigma$-algebra $m$ is sufficient if and only if $m \le m_0$
and every bounded $m_0$-measurable real function has a parameter-free $m$-measurable version of its
conditional expectation. -/
theorem isSufficientSigmaAlgebra_iff_bounded
    {Θ Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)] :
    IsSufficientSigmaAlgebra P m ↔
      m ≤ m₀ ∧ ∀ f : Ω → ℝ, Measurable f → (∃ C : ℝ, ∀ ω, |f ω| ≤ C) →
        ∃ φ : Ω → ℝ, Measurable[m] φ ∧ ∀ θ : Θ, (P θ)[f | m] =ᵐ[P θ] φ := by
  rw [isSufficientSigmaAlgebra_iff_isSufficientSigma, isSufficientSigma_iff_bounded]
  exact and_congr_right fun _ ↦ forall₃_congr fun _ _ _ ↦
    ⟨fun ⟨φ, hsm, hae⟩ ↦ ⟨φ, hsm.measurable, hae⟩,
     fun ⟨φ, hmeas, hae⟩ ↦ ⟨φ, hmeas.stronglyMeasurable, hae⟩⟩

/-- A measurable statistic $T : \Omega \to S$ is **sufficient** for a family of measures
$P : \Theta \to \mathrm{Measure}\,\Omega$ if $T$ is measurable and the pullback $\sigma$-algebra
$\sigma(T) = \mathrm{comap}\,T\,m_S$ is sufficient for $P$. -/
@[expose] def IsCondExpSufficientStatistic {Θ Ω S : Type*} [MeasurableSpace Ω]
    [mS : MeasurableSpace S] (P : Θ → Measure Ω) (T : Ω → S) : Prop :=
  IsCondExpSufficient P T

/-- Equivalence between `ProbabilityTheory.IsCondExpSufficientStatistic` and the canonical
`ProbabilityTheory.IsCondExpSufficient` predicate. -/
theorem isCondExpSufficientStatistic_iff_isCondExpSufficient {Θ Ω S : Type*}
    [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} {T : Ω → S} :
    IsCondExpSufficientStatistic P T ↔ IsCondExpSufficient P T :=
  Iff.rfl

/-- Unfolding characterization of `ProbabilityTheory.IsCondExpSufficientStatistic`. -/
theorem isCondExpSufficientStatistic_def {Θ Ω S : Type*} [MeasurableSpace Ω]
    [mS : MeasurableSpace S] (P : Θ → Measure Ω) (T : Ω → S) :
    IsCondExpSufficientStatistic P T ↔
      Measurable T ∧ IsSufficientSigmaAlgebra P (MeasurableSpace.comap T mS) :=
  Iff.rfl

/-- Unfolding characterization of `ProbabilityTheory.IsCondExpSufficientStatistic` with implicit
arguments. -/
theorem isCondExpSufficientStatistic_iff {Θ Ω S : Type*} [MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} {T : Ω → S} :
    IsCondExpSufficientStatistic P T ↔
      Measurable T ∧ IsSufficientSigmaAlgebra P (MeasurableSpace.comap T mS) :=
  Iff.rfl

/-- A sufficient statistic is measurable with respect to the ambient measurable space. -/
theorem IsCondExpSufficientStatistic.measurable {Θ Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Θ → Measure Ω} {T : Ω → S}
    (hT : IsCondExpSufficientStatistic P T) :
    Measurable T :=
  IsCondExpSufficient.measurable hT

/-- The pullback $\sigma$-algebra $\sigma(T)$ generated by a sufficient statistic $T$ is a
sufficient $\sigma$-algebra. -/
theorem IsCondExpSufficientStatistic.isSufficientSigmaAlgebra {Θ Ω S : Type*} [MeasurableSpace Ω]
    [mS : MeasurableSpace S] {P : Θ → Measure Ω} {T : Ω → S}
    (hT : IsCondExpSufficientStatistic P T) :
    IsSufficientSigmaAlgebra P (MeasurableSpace.comap T mS) :=
  IsCondExpSufficient.isSufficientSigma hT

/-- Doob–Dynkin factorization of conditional probabilities for a sufficient statistic: for every
measurable set $A \subseteq \Omega$, there exists a parameter-free measurable function
$g : S \to \mathbb{R}$ such that $\mathbb{E}_{P(\theta)}[\mathbf{1}_A \mid \sigma(T)] = g \circ T$
$P(\theta)$-almost everywhere for every $\theta \in \Theta$. -/
theorem IsCondExpSufficientStatistic.exists_measurable_condExp_indicator
    {Θ Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} {T : Ω → S} (hT : IsCondExpSufficientStatistic P T)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∃ g : S → ℝ, Measurable g ∧
      ∀ θ : Θ, (P θ)[A.indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap T mS] =ᵐ[P θ]
        g ∘ T :=
  IsCondExpSufficient.exists_measurable_condExp_indicator hT hA

/-- Doob–Dynkin factorization of conditional expectations of bounded measurable functions for a
sufficient statistic on a family of finite measures. -/
theorem IsCondExpSufficientStatistic.exists_measurable_condExp_bounded
    {Θ Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)] {T : Ω → S}
    (hT : IsCondExpSufficientStatistic P T) {f : Ω → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    ∃ g : S → ℝ, Measurable g ∧
      ∀ θ : Θ, (P θ)[f | MeasurableSpace.comap T mS] =ᵐ[P θ] g ∘ T :=
  IsCondExpSufficient.exists_measurable_condExp_bounded hT hf hC

/-- Post-composition of a sufficient statistic $T : \Omega \to S$ with a measurable map
$f : S \to S'$ preserves sufficiency whenever $\sigma(T) \le \sigma(f \circ T)$. -/
theorem IsCondExpSufficientStatistic.comp
    {Θ Ω S S' : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S] [mS' : MeasurableSpace S']
    {P : Θ → Measure Ω} {T : Ω → S} (hT : IsCondExpSufficientStatistic P T)
    {f : S → S'} (hf : Measurable f)
    (hle : MeasurableSpace.comap T mS ≤ MeasurableSpace.comap (f ∘ T) mS') :
    IsCondExpSufficientStatistic P (f ∘ T) :=
  IsCondExpSufficient.comp hT hf hle

/-- Post-composition with a measurable map admitting a measurable left inverse preserves
sufficiency of a statistic. -/
theorem IsCondExpSufficientStatistic.comp_of_leftInverse
    {Θ Ω S S' : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S] [mS' : MeasurableSpace S']
    {P : Θ → Measure Ω} {T : Ω → S} (hT : IsCondExpSufficientStatistic P T)
    {f : S → S'} (hf : Measurable f) {g : S' → S} (hg : Measurable g)
    (hgf : ∀ s, g (f s) = s) :
    IsCondExpSufficientStatistic P (f ∘ T) :=
  IsCondExpSufficient.comp_of_leftInverse hT hf hg hgf

/-- Post-composition with a measurable embedding preserves sufficiency of a statistic. -/
theorem IsCondExpSufficientStatistic.comp_measurableEmbedding
    {Θ Ω S S' : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S] [mS' : MeasurableSpace S']
    {P : Θ → Measure Ω} {T : Ω → S} (hT : IsCondExpSufficientStatistic P T)
    {f : S → S'} (hf : MeasurableEmbedding f) :
    IsCondExpSufficientStatistic P (f ∘ T) :=
  IsCondExpSufficient.comp_measurableEmbedding hT hf

/-- Post-composition with a measurable equivalence preserves sufficiency of a statistic. -/
theorem IsCondExpSufficientStatistic.comp_measurableEquiv
    {Θ Ω S S' : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S] [mS' : MeasurableSpace S']
    {P : Θ → Measure Ω} {T : Ω → S} (hT : IsCondExpSufficientStatistic P T)
    (e : S ≃ᵐ S') :
    IsCondExpSufficientStatistic P (e ∘ T) :=
  IsCondExpSufficient.comp_measurableEquiv hT e

/-- The identity map `id : Ω → Ω` is a sufficient statistic for any family of finite
measures. -/
theorem isCondExpSufficientStatistic_id {Θ Ω : Type*} [m₀ : MeasurableSpace Ω]
    (P : Θ → Measure Ω) [∀ θ, IsFiniteMeasure (P θ)] :
    IsCondExpSufficientStatistic P id :=
  isCondExpSufficient_id P

end SufficiencyDefinitions

/-! ### Neyman–Fisher Factorization Theorem -/

section NeymanFisher

private lemma lintegral_condLExp_mul_eq {Ω : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (hm : m ≤ m₀) (ν : Measure Ω) [SigmaFinite (ν.trim hm)]
    {X : Ω → ℝ≥0∞} (hX : Measurable X) {w : Ω → ℝ≥0∞} (hw : Measurable[m] w) :
    ∫⁻ ω, ν⁻[X | m] ω * w ω ∂ν = ∫⁻ ω, X ω * w ω ∂ν := by
  refine @Measurable.ennreal_induction Ω m
    (fun u ↦ ∫⁻ ω, ν⁻[X | m] ω * u ω ∂ν = ∫⁻ ω, X ω * u ω ∂ν) ?_ ?_ ?_ w hw
  · intro c s hs
    have h1 : (fun ω ↦ ν⁻[X | m] ω * s.indicator (fun _ ↦ c) ω) =
        s.indicator (fun ω ↦ c * ν⁻[X | m] ω) := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [hω, mul_comm]
    have h2 : (fun ω ↦ X ω * s.indicator (fun _ ↦ c) ω) =
        s.indicator (fun ω ↦ c * X ω) := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [hω, mul_comm]
    rw [h1, h2, lintegral_indicator (hm s hs), lintegral_indicator (hm s hs),
      lintegral_const_mul c ((measurable_condLExp m ν X).mono hm le_rfl),
      lintegral_const_mul c hX, setLIntegral_condLExp hm ν X hs]
  · intro u v _ hu hv ihu ihv
    have hm1 : Measurable (fun ω ↦ ν⁻[X | m] ω * u ω) :=
      ((measurable_condLExp m ν X).mono hm le_rfl).mul (hu.mono hm le_rfl)
    have hm2 : Measurable (fun ω ↦ X ω * u ω) := hX.mul (hu.mono hm le_rfl)
    have h1 : (fun ω ↦ ν⁻[X | m] ω * (u + v) ω) =
        fun ω ↦ ν⁻[X | m] ω * u ω + ν⁻[X | m] ω * v ω := by
      ext ω; exact mul_add _ _ _
    have h2 : (fun ω ↦ X ω * (u + v) ω) =
        fun ω ↦ X ω * u ω + X ω * v ω := by
      ext ω; exact mul_add _ _ _
    rw [h1, h2, lintegral_add_left hm1, lintegral_add_left hm2, ihu, ihv]
  · intro u hu hmono ih
    have hmono1 : Monotone (fun n ω ↦ ν⁻[X | m] ω * u n ω) := fun i j hij ω ↦ by
      dsimp only
      gcongr
      exact hmono hij ω
    have hmono2 : Monotone (fun n ω ↦ X ω * u n ω) := fun i j hij ω ↦ by
      dsimp only
      gcongr
      exact hmono hij ω
    have hm1 : ∀ n, Measurable (fun ω ↦ ν⁻[X | m] ω * u n ω) := fun n ↦
      ((measurable_condLExp m ν X).mono hm le_rfl).mul ((hu n).mono hm le_rfl)
    have hm2 : ∀ n, Measurable (fun ω ↦ X ω * u n ω) := fun n ↦
      hX.mul ((hu n).mono hm le_rfl)
    have hsup1 : (fun ω ↦ ν⁻[X | m] ω * ⨆ n, u n ω) =
        fun ω ↦ ⨆ n, ν⁻[X | m] ω * u n ω := by
      ext ω; exact ENNReal.mul_iSup (ν⁻[X | m] ω) (fun n ↦ u n ω)
    have hsup2 : (fun ω ↦ X ω * ⨆ n, u n ω) = fun ω ↦ ⨆ n, X ω * u n ω := by
      ext ω; exact ENNReal.mul_iSup (X ω) (fun n ↦ u n ω)
    rw [hsup1, hsup2, lintegral_iSup hm1 hmono1, lintegral_iSup hm2 hmono2]
    exact iSup_congr ih

/-- Sufficiency from a factorized density against a measure $\nu$ whose restriction
$\nu|_{\sigma(T)}$ is $\sigma$-finite. -/
theorem IsCondExpSufficientStatistic.of_withDensity_comp
    {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T)
    {ν : Measure Ω} [SigmaFinite (ν.trim hT.comap_le)]
    {g : Θ → S → ℝ≥0∞} (hg : ∀ θ, Measurable (g θ))
    (hP : ∀ θ, P θ = ν.withDensity (fun ω ↦ g θ (T ω))) :
    IsCondExpSufficientStatistic P T := by
  refine ⟨hT, hT.comap_le, fun A hA ↦ ?_⟩
  have hm : MeasurableSpace.comap T mS ≤ m₀ := hT.comap_le
  let X : Ω → ℝ≥0∞ := A.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hX : Measurable X := measurable_const.indicator hA
  let ψ : Ω → ℝ≥0∞ := ν⁻[X | MeasurableSpace.comap T mS]
  have hψ_sm : StronglyMeasurable[MeasurableSpace.comap T mS] (fun ω ↦ (ψ ω).toReal) :=
    (measurable_condLExp (MeasurableSpace.comap T mS) ν X).ennreal_toReal.stronglyMeasurable
  refine ⟨fun ω ↦ (ψ ω).toReal, hψ_sm, fun θ ↦ ?_⟩
  let w : Ω → ℝ≥0∞ := fun ω ↦ g θ (T ω)
  have hw_m : Measurable[MeasurableSpace.comap T mS] w :=
    (hg θ).comp (measurable_iff_comap_le.mpr le_rfl)
  have hw_meas : Measurable w := hw_m.mono hm le_rfl
  have hψ_meas : Measurable[MeasurableSpace.comap T mS] ψ :=
    measurable_condLExp (MeasurableSpace.comap T mS) ν X
  have hsetL : ∀ s : Set Ω, MeasurableSet[MeasurableSpace.comap T mS] s →
      ∫⁻ ω in s, ψ ω ∂(P θ) = ∫⁻ ω in s, X ω ∂(P θ) := by
    intro s hs
    have hψ_s : Measurable (s.indicator ψ) := (hψ_meas.mono hm le_rfl).indicator (hm s hs)
    have hX_s : Measurable (s.indicator X) := hX.indicator (hm s hs)
    rw [hP θ, ← lintegral_indicator (hm s hs), ← lintegral_indicator (hm s hs),
      lintegral_withDensity_eq_lintegral_mul ν hw_meas hψ_s,
      lintegral_withDensity_eq_lintegral_mul ν hw_meas hX_s]
    have h1 : (w * s.indicator ψ) = fun ω ↦ ψ ω * s.indicator w ω := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω, mul_comm]
    have h2 : (w * s.indicator X) = fun ω ↦ X ω * s.indicator w ω := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω, mul_comm]
    rw [h1, h2]
    exact lintegral_condLExp_mul_eq hm ν hX (hw_m.indicator hs)
  have huniv_lt : ∫⁻ ω, ψ ω ∂(P θ) < ∞ := by
    rw [← setLIntegral_univ, hsetL Set.univ MeasurableSet.univ, setLIntegral_univ]
    calc ∫⁻ ω, X ω ∂(P θ) ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(P θ) :=
          lintegral_mono fun ω ↦ Set.indicator_le_self A (fun _ ↦ (1 : ℝ≥0∞)) ω
      _ = P θ Set.univ := lintegral_one
      _ < ∞ := measure_lt_top (P θ) Set.univ
  have hψ_lt_top : ∀ᵐ ω ∂(P θ), ψ ω < ∞ :=
    ae_lt_top (hψ_meas.mono hm le_rfl) huniv_lt.ne
  have hφ_int : Integrable (fun ω ↦ (ψ ω).toReal) (P θ) := by
    refine (integrable_toReal_iff (hψ_meas.mono hm le_rfl).aemeasurable ?_).mpr huniv_lt.ne
    filter_upwards [hψ_lt_top] with ω hω using hω.ne
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm
    ((integrable_const (1 : ℝ)).indicator hA)
    (fun t _ _ ↦ hφ_int.integrableOn) (fun s hs _ ↦ ?_)
    hψ_sm.aestronglyMeasurable).symm
  have h_ofReal_ψ : (fun ω ↦ ENNReal.ofReal (ψ ω).toReal) =ᵐ[P θ] ψ := by
    filter_upwards [hψ_lt_top] with ω hω
    exact ENNReal.ofReal_toReal hω.ne
  have h_ofReal_X : (fun ω ↦ ENNReal.ofReal (A.indicator (fun _ ↦ (1 : ℝ)) ω)) = X := by
    ext ω
    by_cases hω : ω ∈ A <;> simp [X, hω]
  have h_enn : ENNReal.ofReal (∫ ω in s, (ψ ω).toReal ∂(P θ)) =
      ENNReal.ofReal (∫ ω in s, A.indicator (fun _ ↦ (1 : ℝ)) ω ∂(P θ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hφ_int.integrableOn
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
      ofReal_integral_eq_lintegral_ofReal
        ((integrable_const (1 : ℝ)).indicator hA).integrableOn
        (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω),
      setLIntegral_congr_fun_ae (hm s hs) (h_ofReal_ψ.mono fun _ h _ ↦ h),
      h_ofReal_X, hsetL s hs]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
    (integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)).mp h_enn

/-- **Neyman–Fisher Factorization Theorem** ($\mathbb{R}_{\ge 0}^\infty$-valued density form):
if a family of probability measures $P : \Theta \to \mathrm{Measure}\,\Omega$ is dominated by a
$\sigma$-finite measure $\mu$ with densities $\frac{dP(\theta)}{d\mu}(\omega) = g_\theta(T(\omega))
\cdot h(\omega)$ for measurable $T : \Omega \to S$, $g_\theta : S \to [0, \infty]$, and
$h : \Omega \to [0, \infty]$, then $T$ is a sufficient statistic for $P$. -/
theorem neyman_fisher_factorization_ennreal
    {Θ Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure Ω} [SigmaFinite μ]
    {T : Ω → S} (hT : Measurable T)
    {g : Θ → S → ℝ≥0∞} (hg : ∀ θ, Measurable (g θ))
    {h : Ω → ℝ≥0∞} (hh : Measurable h)
    (hP : ∀ θ, P θ = μ.withDensity (fun ω ↦ g θ (T ω) * h ω)) :
    IsCondExpSufficientStatistic P T :=
  isCondExpSufficient_of_factorization_ennreal hP hT hh hg
    (fun _ ↦ Filter.EventuallyEq.rfl)

/-- **Neyman–Fisher Factorization Theorem** (real-valued density form): if a family of
probability measures $P : \Theta \to \mathrm{Measure}\,\Omega$ is dominated by a $\sigma$-finite
measure $\mu$ with densities $\frac{dP(\theta)}{d\mu}(\omega) = g_\theta(T(\omega))\,h(\omega)$ for
measurable $T : \Omega \to S$, nonnegative measurable $g_\theta : S \to \mathbb{R}$, and measurable
$h : \Omega \to \mathbb{R}$, then $T$ is a sufficient statistic for $P$. -/
theorem neyman_fisher_factorization
    {Θ Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure Ω} [SigmaFinite μ]
    {T : Ω → S} (hT : Measurable T)
    {g : Θ → S → ℝ} (hg : ∀ θ, Measurable (g θ)) (hg_nn : ∀ θ s, 0 ≤ g θ s)
    {h : Ω → ℝ} (hh : Measurable h)
    (hP : ∀ θ, P θ = μ.withDensity (fun ω ↦ ENNReal.ofReal (g θ (T ω) * h ω))) :
    IsCondExpSufficientStatistic P T :=
  isCondExpSufficient_of_factorization hP hT hh hg hg_nn
    (fun _ ↦ Filter.EventuallyEq.rfl)

/-- **Converse of the Neyman–Fisher Factorization Theorem** ($\mathbb{R}_{\ge 0}^\infty$-valued
density form): if $T : \Omega \to S$ is a sufficient statistic for a family of finite measures
$P : \Theta \to \mathrm{Measure}\,\Omega$ dominated by a $\sigma$-finite measure $\mu$, then there
exist measurable $g : \Theta \to S \to [0, \infty]$ and $h : \Omega \to [0, \infty]$ such that
$P(\theta) = \mu.\mathrm{withDensity}(\omega \mapsto g_\theta(T(\omega)) \cdot h(\omega))$ for
all $\theta \in \Theta$. -/
theorem exists_withDensity_factorization_of_isCondExpSufficientStatistic
    {Θ Ω S : Type*} [m₀ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)]
    {μ : Measure Ω} [SigmaFinite μ] (hμ : ∀ θ, P θ ≪ μ)
    {T : Ω → S} (hT : IsCondExpSufficientStatistic P T) :
    ∃ (g : Θ → S → ℝ≥0∞) (h : Ω → ℝ≥0∞),
      (∀ θ, Measurable (g θ)) ∧ Measurable h ∧
      ∀ θ, P θ = μ.withDensity (fun ω ↦ g θ (T ω) * h ω) :=
  exists_withDensity_factorization_ennreal_of_isCondExpSufficient hμ hT

/-- Full **Neyman–Fisher Factorization Equivalence** (real-valued density form) for any family of
probability measures dominated by a $\sigma$-finite measure $\mu$. -/
theorem neyman_fisher_factorization_iff
    {Θ Ω S : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {μ : Measure Ω} [SigmaFinite μ] (hμ : ∀ θ, P θ ≪ μ)
    {T : Ω → S} (hT : Measurable T) :
    IsCondExpSufficientStatistic P T ↔
      ∃ (g : Θ → S → ℝ) (h : Ω → ℝ),
        (∀ θ, Measurable (g θ)) ∧ (∀ θ s, 0 ≤ g θ s) ∧
        Measurable h ∧ (∀ ω, 0 ≤ h ω) ∧
        ∀ θ, P θ = μ.withDensity (fun ω ↦ ENNReal.ofReal (g θ (T ω) * h ω)) := by
  refine ⟨fun hSuff ↦ ?_, fun ⟨g, h, hg, hg_nn, hh, _, hP⟩ ↦
    neyman_fisher_factorization hT hg hg_nn hh hP⟩
  obtain ⟨g₀, h₀, hg₀, hh₀, hP'⟩ :=
    exists_withDensity_factorization_of_isCondExpSufficientStatistic hμ hSuff
  refine ⟨fun θ s ↦ (g₀ θ s).toReal, fun ω ↦ (h₀ ω).toReal,
    fun θ ↦ (hg₀ θ).ennreal_toReal, fun _ _ ↦ ENNReal.toReal_nonneg,
    hh₀.ennreal_toReal, fun _ ↦ ENNReal.toReal_nonneg, fun θ ↦ ?_⟩
  have hlt : ∀ᵐ ω ∂μ, g₀ θ (T ω) * h₀ ω < ∞ := ae_lt_top
    (((hg₀ θ).comp hT).mul hh₀)
    ((isFiniteMeasure_withDensity_iff (μ := μ) (f := fun ω ↦ g₀ θ (T ω) * h₀ ω)).mp
      (by rw [← hP' θ]; infer_instance))
  rw [hP' θ]
  refine withDensity_congr_ae (hlt.mono fun ω hω ↦ ?_)
  dsimp only
  by_cases ha : g₀ θ (T ω) = ⊤
  · have hb : h₀ ω = 0 := by
      by_contra hne
      rw [ha, ENNReal.top_mul hne] at hω
      exact lt_irrefl ∞ hω
    simp [ha, hb]
  · by_cases hb : h₀ ω = ⊤
    · have ha0 : g₀ θ (T ω) = 0 := by
        by_contra hne
        rw [hb, ENNReal.mul_top hne] at hω
        exact lt_irrefl ∞ hω
      simp [ha0, hb]
    · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
        ENNReal.ofReal_toReal hb]

end NeymanFisher

/-! ### Maximum-Likelihood Factorization Invariance -/

section MLEInvariance

/-- **Maximum-Likelihood Factorization Invariance**: if a likelihood or density family factors as
$p_\theta(\omega) = g_\theta(T(\omega))\,h(\omega)$ with $h(\omega) > 0$, then a parameter
$\theta_0$ maximizes $\theta \mapsto p_\theta(\omega)$ at $\omega$ if and only if it maximizes
$\theta \mapsto g_\theta(T(\omega))$. -/
theorem mle_factorization_invariance
    {Θ Ω S : Type*} {p : Θ → Ω → ℝ} {g : Θ → S → ℝ} {h : Ω → ℝ} {T : Ω → S}
    {ω : Ω} {θ₀ : Θ}
    (hp : ∀ θ, p θ ω = g θ (T ω) * h ω) (hh : 0 < h ω) :
    (∀ θ, p θ ω ≤ p θ₀ ω) ↔ (∀ θ, g θ (T ω) ≤ g θ₀ (T ω)) := by
  simp_rw [hp, mul_le_mul_iff_left₀ hh]

/-- Extended nonnegative real version of `ProbabilityTheory.mle_factorization_invariance` under
$0 < h(\omega) < \infty$. -/
theorem mle_factorization_invariance_ennreal
    {Θ Ω S : Type*} {p : Θ → Ω → ℝ≥0∞} {g : Θ → S → ℝ≥0∞}
    {h : Ω → ℝ≥0∞} {T : Ω → S} {ω : Ω} {θ₀ : Θ}
    (hp : ∀ θ, p θ ω = g θ (T ω) * h ω) (hh₀ : 0 < h ω) (hh_top : h ω ≠ ⊤) :
    (∀ θ, p θ ω ≤ p θ₀ ω) ↔ (∀ θ, g θ (T ω) ≤ g θ₀ (T ω)) := by
  simp_rw [hp]
  constructor
  · intro hmax θ
    have hle : g θ (T ω) * h ω * (h ω)⁻¹ ≤ g θ₀ (T ω) * h ω * (h ω)⁻¹ :=
      mul_le_mul_of_nonneg_right (hmax θ) bot_le
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hh₀.ne' hh_top, mul_one, mul_one] at hle
  · intro hmax θ
    exact mul_le_mul_of_nonneg_right (hmax θ) bot_le

end MLEInvariance

/-! ### Positive and negative witnesses on canonical families -/

section Witnesses

private lemma pi_withDensity_fin {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin n → Measure α) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i ↦ (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i)) := by
  induction n with
  | zero =>
    refine Measure.pi_eq fun s _ ↦ ?_
    simp
  | succ n ih =>
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    have hmp : MeasurePreserving e.symm
        ((μ 0).prod (Measure.pi fun j : Fin n ↦ μ j.succ)) (Measure.pi μ) :=
      (measurePreserving_piFinSuccAbove μ 0).symm
    have h_ind : (Set.univ.pi s).indicator (fun x ↦ ∏ i, f i (x i)) ∘ e.symm =
        fun p : α × (Fin n → α) ↦
          (s 0).indicator (f 0) p.1 *
            (Set.univ.pi (fun j : Fin n ↦ s j.succ)).indicator
              (fun y ↦ ∏ j, f j.succ (y j)) p.2 := by
      ext ⟨x₀, y⟩
      have h0 : e.symm (x₀, y) 0 = x₀ := rfl
      have hsuc : ∀ j : Fin n, e.symm (x₀, y) j.succ = y j := fun _ ↦ rfl
      by_cases hx₀ : x₀ ∈ s 0 <;> by_cases hy : ∀ j : Fin n, y j ∈ s j.succ
      · have hall : e.symm (x₀, y) ∈ Set.univ.pi s := by
          rw [Set.mem_univ_pi]
          exact Fin.cases hx₀ hy
        simp [hall, hx₀, hy, Fin.prod_univ_succ, h0, hsuc]
      · obtain ⟨j, hj⟩ := not_forall.mp hy
        have hnmem : e.symm (x₀, y) ∉ Set.univ.pi s := fun hmem ↦
          hj (by simpa [hsuc] using hmem j.succ)
        simp [hnmem, hx₀, hy]
      · have hnmem : e.symm (x₀, y) ∉ Set.univ.pi s := fun hmem ↦
          hx₀ (by simpa [h0] using hmem 0)
        simp [hnmem, hx₀]
      · have hnmem : e.symm (x₀, y) ∉ Set.univ.pi s := fun hmem ↦
          hx₀ (by simpa [h0] using hmem 0)
        simp [hnmem, hx₀]
    have hm0 : AEMeasurable ((s 0).indicator (f 0)) (μ 0) :=
      ((hf 0).indicator (hs 0)).aemeasurable
    have hm1 : AEMeasurable
        ((Set.univ.pi fun j : Fin n ↦ s j.succ).indicator fun y ↦ ∏ j : Fin n, f j.succ (y j))
        (Measure.pi fun j : Fin n ↦ μ j.succ) :=
      ((Finset.univ.measurable_prod fun (j : Fin n) _ ↦
        (hf j.succ).comp (measurable_pi_apply j)).indicator
        (MeasurableSet.univ_pi fun j : Fin n ↦ hs j.succ)).aemeasurable
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs),
      ← hmp.lintegral_comp_emb e.symm.measurableEmbedding]
    simp_rw [← Function.comp_apply (f := (Set.univ.pi s).indicator _), h_ind]
    rw [lintegral_prod_mul hm0 hm1,
      lintegral_indicator (hs 0), ← withDensity_apply _ (hs 0),
      lintegral_indicator (MeasurableSet.univ_pi fun j : Fin n ↦ hs j.succ),
      ← withDensity_apply _ (MeasurableSet.univ_pi fun j : Fin n ↦ hs j.succ),
      ← ih (fun j ↦ μ j.succ) (fun j ↦ f j.succ) (fun j ↦ hf j.succ),
      Measure.pi_pi, Fin.prod_univ_succ]

private lemma prod_gaussianPDFReal_eq {n : ℕ} {σ : ℝ} (θ : ℝ) (x : Fin n → ℝ) :
    (∏ i : Fin n, gaussianPDFReal θ ⟨σ ^ 2, sq_nonneg σ⟩ (x i)) =
      ((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ ^ n *
        Real.exp (-((n : ℝ) * (sampleMean x - θ) ^ 2 / (2 * σ ^ 2)))) *
        Real.exp (-(sampleSumSqDev x / (2 * σ ^ 2))) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  change (∏ i : Fin n, gaussianPDFReal θ v (x i)) = _
  simp_rw [gaussianPDFReal_def, hv_coe]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
  have hsum_div : ∑ i : Fin n, -(x i - θ) ^ 2 / (2 * σ ^ 2) =
      -(∑ i : Fin n, (x i - θ) ^ 2) / (2 * σ ^ 2) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hsum_div, sum_sq_sub_const_eq_sampleSumSqDev_add x θ, Fintype.card_fin]
  have hexp_eq : Real.exp (-(sampleSumSqDev x + (n : ℝ) * (sampleMean x - θ) ^ 2) /
      (2 * σ ^ 2)) =
      Real.exp (-((n : ℝ) * (sampleMean x - θ) ^ 2 / (2 * σ ^ 2))) *
        Real.exp (-(sampleSumSqDev x / (2 * σ ^ 2))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp_eq]
  ring

/-- Positive witness: the identity statistic `id : ℝ → ℝ` is sufficient for the univariate
Gaussian location family `{N(θ, 1) : θ ∈ ℝ}`. -/
theorem isCondExpSufficientStatistic_gaussianReal_id :
    IsCondExpSufficientStatistic (fun θ : ℝ ↦ gaussianReal θ (1 : ℝ≥0)) id :=
  isCondExpSufficientStatistic_id (fun θ : ℝ ↦ gaussianReal θ (1 : ℝ≥0))

/-- Positive witness via Neyman–Fisher factorization: for any sample size $n \in \mathbb{N}$
and scale $\sigma > 0$, the sample mean `sampleMean : (Fin n → ℝ) → ℝ` is a sufficient
statistic for the i.i.d. Gaussian location family
$\theta \mapsto \mathcal{N}(\theta, \sigma^2)^{\otimes n}$. -/
theorem isCondExpSufficientStatistic_sampleMean_pi_gaussianReal
    (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    IsCondExpSufficientStatistic
      (fun θ : ℝ ↦ Measure.pi fun _ : Fin n ↦ gaussianReal θ ⟨σ ^ 2, sq_nonneg σ⟩)
      (sampleMean : (Fin n → ℝ) → ℝ) := by
  have hmeas_mean : Measurable (sampleMean : (Fin n → ℝ) → ℝ) := by
    rw [sampleMean_def]
    fun_prop
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let _ : ∀ θ : ℝ, IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ gaussianReal θ v) :=
    fun _ ↦ inferInstance
  have hv : v ≠ 0 := by
    intro h0
    have hsq : σ ^ 2 = 0 := congrArg NNReal.toReal h0
    exact hσ.ne' (sq_eq_zero_iff.mp hsq)
  let c₀ : ℝ := (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹
  let g : ℝ → ℝ → ℝ := fun θ s ↦
    c₀ ^ n * Real.exp (-((n : ℝ) * (s - θ) ^ 2 / (2 * σ ^ 2)))
  let h : (Fin n → ℝ) → ℝ := fun x ↦
    Real.exp (-(sampleSumSqDev x / (2 * σ ^ 2)))
  have hg_meas : ∀ θ : ℝ, Measurable (g θ) := fun θ ↦ by
    dsimp only [g]
    fun_prop
  have hg_nn : ∀ θ s : ℝ, 0 ≤ g θ s := fun θ s ↦ by
    dsimp only [g, c₀]
    positivity
  have hh_meas : Measurable h := by
    dsimp only [h]
    fun_prop
  refine neyman_fisher_factorization (μ := (volume : Measure (Fin n → ℝ)))
    hmeas_mean hg_meas hg_nn hh_meas fun θ ↦ ?_
  have hpi_eq :
      (Measure.pi fun _ : Fin n ↦ gaussianReal θ v) =
        (volume : Measure (Fin n → ℝ)).withDensity
          (fun x ↦ ∏ i : Fin n, gaussianPDF θ v (x i)) := by
    have hpi_fun : (fun _ : Fin n ↦ gaussianReal θ v) =
        fun _ : Fin n ↦ volume.withDensity (gaussianPDF θ v) :=
      funext fun _ ↦ gaussianReal_of_var_ne_zero θ hv
    have hsf : ∀ i : Fin n, SigmaFinite (volume.withDensity (gaussianPDF θ v)) := by
      intro i
      rw [← gaussianReal_of_var_ne_zero θ hv]
      infer_instance
    rw [hpi_fun, volume_pi]
    exact @pi_withDensity_fin n ℝ _ (fun _ ↦ volume) inferInstance
      (fun _ ↦ gaussianPDF θ v) (fun _ ↦ measurable_gaussianPDF θ v) hsf
  rw [hpi_eq]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  have henn_prod : (∏ i : Fin n, gaussianPDF θ v (x i)) =
      ENNReal.ofReal (∏ i : Fin n, gaussianPDFReal θ v (x i)) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ gaussianPDFReal_nonneg θ v (x i)]
    rfl
  dsimp only
  rw [henn_prod]
  congr 1
  dsimp only [v]
  exact prod_gaussianPDFReal_eq θ x

/-- Negative witness: the trivial constant statistic `fun _ : ℝ ↦ ()` is not sufficient for the
univariate Gaussian location family `{N(θ, 1) : θ ∈ ℝ}`. -/
theorem not_isCondExpSufficientStatistic_const_gaussianReal :
    ¬ IsCondExpSufficientStatistic
        (fun θ : ℝ ↦ gaussianReal θ (1 : ℝ≥0)) (fun _ : ℝ ↦ ()) := by
  intro hSuff
  obtain ⟨g, _, hg_ae⟩ := hSuff.exists_measurable_condExp_indicator measurableSet_Iic
  have hprob : ∀ θ : ℝ,
      (gaussianReal θ (1 : ℝ≥0)).real (Set.Iic 0) = g () := by
    intro θ
    have hcomap :
        MeasurableSpace.comap (fun _ : ℝ ↦ ()) (inferInstance : MeasurableSpace Unit) =
          ⊥ := MeasurableSpace.comap_const ()
    have hbot :
        (gaussianReal θ (1 : ℝ≥0))[(Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap (fun _ : ℝ ↦ ()) (inferInstance : MeasurableSpace Unit)] =
          fun _ ↦ ∫ x,
            (Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x ∂(gaussianReal θ 1) := by
      rw [hcomap, condExp_bot]
    have hae := hg_ae θ
    rw [hbot] at hae
    change (fun _ : ℝ ↦
        ∫ x, (Set.Iic (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x ∂(gaussianReal θ 1)) =ᵐ[
        gaussianReal θ 1] (fun _ : ℝ ↦ g ()) at hae
    have hint_eq := integral_congr_ae hae
    rw [integral_const, probReal_univ, one_smul, integral_indicator measurableSet_Iic,
      setIntegral_const, smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul] at hint_eq
    exact hint_eq
  have h01 :
      (gaussianReal 1 (1 : ℝ≥0)) (Set.Iic 0) = (gaussianReal 0 (1 : ℝ≥0)) (Set.Iic 0) := by
    have hreal : (gaussianReal 1 (1 : ℝ≥0)).real (Set.Iic 0) =
        (gaussianReal 0 (1 : ℝ≥0)).real (Set.Iic 0) :=
      (hprob 1).trans (hprob 0).symm
    rwa [Measure.real, Measure.real,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  have hmap1 : (gaussianReal 1 (1 : ℝ≥0)) (Set.Iic 0) =
      (gaussianReal 0 (1 : ℝ≥0)) (Set.Iic (-1)) := by
    have hmap := gaussianReal_map_add_const (μ := 0) (v := (1 : ℝ≥0)) 1
    rw [zero_add] at hmap
    rw [← hmap]
    change (Measure.map (fun x : ℝ ↦ x + 1) (gaussianReal 0 (1 : ℝ≥0))) (Set.Iic 0) =
      (gaussianReal 0 (1 : ℝ≥0)) (Set.Iic (-1))
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro hx <;> linarith
  have hsplit : (gaussianReal 0 (1 : ℝ≥0)) (Set.Iic 0) =
      (gaussianReal 0 (1 : ℝ≥0)) (Set.Iic (-1)) +
        (gaussianReal 0 (1 : ℝ≥0)) (Set.Ioc (-1) 0) := by
    have hunion : Set.Iic (0 : ℝ) = Set.Iic (-1) ∪ Set.Ioc (-1) 0 := by
      ext x
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx
        rcases le_or_gt x (-1) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨h1, hx⟩
      · rintro (hx | ⟨_, hx⟩) <;> linarith
    rw [hunion, measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  have hpos : 0 < (gaussianReal 0 (1 : ℝ≥0)) (Set.Ioc (-1) 0) := by
    refine (gaussianReal_absolutelyContinuous' 0 one_ne_zero).pos_mono ?_
    rw [Real.volume_Ioc]
    norm_num
  have hlt : (gaussianReal 0 (1 : ℝ≥0)) (Set.Iic (-1)) <
      (gaussianReal 0 (1 : ℝ≥0)) (Set.Iic 0) := by
    rw [hsplit]
    exact ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne'
  rw [← hmap1, h01] at hlt
  exact lt_irrefl _ hlt

/-- Maximum-likelihood witness: for an i.i.d. Gaussian sample $x \in \mathbb{R}^n$ ($n \ge 1$) with
known variance $\sigma^2 > 0$, a parameter $\theta_0 \in \mathbb{R}$ maximizes the joint Gaussian
density $\theta \mapsto \prod_{i=1}^n \varphi_{\theta, \sigma^2}(x_i)$ if and only if
$\theta_0 = \bar{x}$. -/
theorem gaussianReal_pi_mle_iff_eq_sampleMean
    {n : ℕ} (hn : 0 < n) {σ : ℝ} (hσ : 0 < σ) (x : Fin n → ℝ) (θ₀ : ℝ) :
    (∀ θ : ℝ,
      (∏ i : Fin n, gaussianPDFReal θ ⟨σ ^ 2, sq_nonneg σ⟩ (x i)) ≤
        (∏ i : Fin n, gaussianPDFReal θ₀ ⟨σ ^ 2, sq_nonneg σ⟩ (x i))) ↔
      θ₀ = sampleMean x := by
  let c₀ : ℝ := (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹
  let p : ℝ → (Fin n → ℝ) → ℝ := fun θ y ↦
    ∏ i : Fin n, gaussianPDFReal θ ⟨σ ^ 2, sq_nonneg σ⟩ (y i)
  let g : ℝ → ℝ → ℝ := fun θ s ↦
    c₀ ^ n * Real.exp (-((n : ℝ) * (s - θ) ^ 2 / (2 * σ ^ 2)))
  let h : (Fin n → ℝ) → ℝ := fun y ↦ Real.exp (-(sampleSumSqDev y / (2 * σ ^ 2)))
  have hp : ∀ θ : ℝ, p θ x = g θ (sampleMean x) * h x := fun θ ↦
    prod_gaussianPDFReal_eq θ x
  have hh_pos : 0 < h x := Real.exp_pos _
  change (∀ θ : ℝ, p θ x ≤ p θ₀ x) ↔ θ₀ = sampleMean x
  rw [mle_factorization_invariance hp hh_pos]
  have hc₀_pos : 0 < c₀ ^ n := by dsimp only [c₀]; positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2σ_pos : 0 < 2 * σ ^ 2 := by positivity
  constructor
  · intro hmax
    have hle := hmax (sampleMean x)
    dsimp only [g] at hle
    rw [mul_le_mul_iff_right₀ hc₀_pos, Real.exp_le_exp] at hle
    have h0 : -((n : ℝ) * (sampleMean x - sampleMean x) ^ 2 / (2 * σ ^ 2)) = 0 := by ring
    rw [h0, neg_nonneg, div_nonpos_iff] at hle
    have hsq_nonpos : (n : ℝ) * (sampleMean x - θ₀) ^ 2 ≤ 0 := by
      rcases hle with ⟨_, hden⟩ | ⟨hnum, _⟩
      · exfalso; linarith
      · exact hnum
    have hsq0 : (sampleMean x - θ₀) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsq_nonpos hn_pos) (sq_nonneg _)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)).symm
  · rintro rfl θ
    dsimp only [g]
    rw [mul_le_mul_iff_right₀ hc₀_pos, Real.exp_le_exp]
    have h0 : -((n : ℝ) * (sampleMean x - sampleMean x) ^ 2 / (2 * σ ^ 2)) = 0 := by ring
    rw [h0, neg_nonpos]
    positivity

end Witnesses

end ProbabilityTheory
