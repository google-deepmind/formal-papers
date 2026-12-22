module

public import PaperLib.Probability.Decision.NeymanPearson
public import PaperLib.Statistics.Clustering.Standardization
public import PaperLib.Statistics.Sufficiency.Basu
public import PaperLib.Statistics.Sufficiency.GaussianCompleteness
public import PaperLib.Statistics.Sufficiency.HalmosSavage
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import PaperLib.Statistics.Sufficiency.CochranSampleMean
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Ancillarity, Two-Measure Sufficiency, Basu's Theorem, and Neyman–Pearson Optimality

Develops the measure-theoretic foundations of ancillary statistics, two-measure sufficiency in the
sense of Halmos–Savage and Bahadur, Basu's independence theorems (both in two-measure density
factorization form and in parametric complete-sufficient family form, together with the Gaussian
location-family residual specialization), and general-density Neyman–Pearson threshold optimality
on top of `PaperLib.Probability.Decision.NeymanPearson`,
`PaperLib.Statistics.Clustering.Standardization`,
`PaperLib.Statistics.Sufficiency.GaussianCompleteness`, and
`PaperLib.Statistics.Sufficiency.HalmosSavage`. Includes canonical bridges to
`ProbabilityTheory.IsAncillaryFamily`, `ProbabilityTheory.IsAncillarySigma`, and
`ProbabilityTheory.IsCondExpSufficient`. All results are proved under standard Lean axioms.

## Main declarations

- Ancillarity and two-measure sufficiency: `ProbabilityTheory.IsAncillaryStat` (with
  `isAncillaryStat_def`, `isAncillaryStat_iff`, `isAncillaryStat_iff_isAncillaryFamily`,
  `isAncillaryStat_iff_isAncillarySigma`, `IsAncillaryStat.refl`, `IsAncillaryStat.symm`,
  `IsAncillaryStat.trans`, `IsAncillaryStat.comp`, `isAncillaryStat_of_hasLaw`,
  `IsAncillaryStat.hasLaw_iff`, `IsAncillaryStat.indepFun_iff`),
  `ProbabilityTheory.IsTwoMeasureSufficient` (with `isTwoMeasureSufficient_def`,
  `isTwoMeasureSufficient_iff`, `IsTwoMeasureSufficient.map_absolutelyContinuous`,
  `IsTwoMeasureSufficient.absolutelyContinuous`, `IsTwoMeasureSufficient.isCondExpSufficient`,
  `isTwoMeasureSufficient_of_withDensity_comp`,
  `exists_withDensity_comp_of_isTwoMeasureSufficient`, `IsTwoMeasureSufficient.of_comp`).
- Basu's independence theorems:
  `ProbabilityTheory.map_prod_eq_prod_of_withDensity_comp_of_indepFun`,
  `ProbabilityTheory.isAncillaryStat_of_withDensity_comp_of_indepFun`,
  `ProbabilityTheory.indepFun_of_withDensity_comp_of_indepFun`,
  `ProbabilityTheory.isAncillaryStat_of_isTwoMeasureSufficient_of_indepFun`,
  `ProbabilityTheory.indepFun_of_isTwoMeasureSufficient_of_indepFun`,
  `ProbabilityTheory.basu_indepFun`, `ProbabilityTheory.basu_indepFun_of_bdd`.
- Gaussian location-family residual ancillarity and Basu independence:
  `ProbabilityTheory.indepFun_sub_sampleMean_sampleMean_pi_gaussianReal`,
  `ProbabilityTheory.hasLaw_sub_sampleMean_eq_zero_mean_pi_gaussianReal`,
  `ProbabilityTheory.isAncillaryStat_sub_sampleMean_pi_gaussianReal`,
  `ProbabilityTheory.indepFun_sub_sampleMean_sampleMean_of_iIndepFun`,
  `ProbabilityTheory.hasLaw_sub_sampleMean_eq_zero_mean_of_iIndepFun`.
- General-density Neyman–Pearson optimality:
  `ProbabilityTheory.sub_mul_indicator_gt_sub_nonneg`,
  `ProbabilityTheory.sub_mul_indicator_ge_sub_nonneg`,
  `ProbabilityTheory.isMostPowerfulTest_statThresholdTest_of_withDensity`,
  `ProbabilityTheory.isMostPowerfulTest_indicator_Ioi_of_withDensity`,
  `ProbabilityTheory.isMostPowerfulTest_indicator_Ici_of_withDensity`,
  `ProbabilityTheory.withDensity_eq_withDensity_div`,
  `ProbabilityTheory.isMostPowerfulTest_statThresholdTest_div_of_withDensity`.
- Concrete nontrivial witnesses:
  `ProbabilityTheory.exists_isTwoMeasureSufficient_not_ancillary_bool`,
  `ProbabilityTheory.exists_not_isTwoMeasureSufficient_prod_bool`,
  `ProbabilityTheory.exists_isTwoMeasureSufficient_not_ancillary_gaussian`.

## References

* Albert Vexler, Alan D. Hutson, *A Characterization of Most(More) Powerful Test Statistics with
  Simple Nonparametric Applications*, arXiv:2303.07986 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open MeasureTheory Set Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Ancillarity and Two-Measure Sufficiency -/

section SufficiencyDefinitions

/-- A statistic $A : \Omega \to E$ is ancillary for $(P_0, P_1)$ if $A_\ast P_1 = A_\ast P_0$. -/
@[expose] def IsAncillaryStat {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P₀ P₁ : Measure Ω) (A : Ω → E) : Prop :=
  P₁.map A = P₀.map A

/-- Definitional unfolding of `ProbabilityTheory.IsAncillaryStat`. -/
lemma isAncillaryStat_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P₀ P₁ : Measure Ω) (A : Ω → E) :
    IsAncillaryStat P₀ P₁ A = (P₁.map A = P₀.map A) := rfl

/-- Equivalence characterization of `ProbabilityTheory.IsAncillaryStat`. -/
lemma isAncillaryStat_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P₀ P₁ : Measure Ω} {A : Ω → E} :
    IsAncillaryStat P₀ P₁ A ↔ P₁.map A = P₀.map A := Iff.rfl

/-- Reflexivity of `ProbabilityTheory.IsAncillaryStat`. -/
lemma IsAncillaryStat.refl {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (A : Ω → E) : IsAncillaryStat P P A := by
  rw [isAncillaryStat_iff]

/-- Symmetry of `ProbabilityTheory.IsAncillaryStat` in $(P_0, P_1)$. -/
lemma IsAncillaryStat.symm {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P₀ P₁ : Measure Ω} {A : Ω → E} (h : IsAncillaryStat P₀ P₁ A) :
    IsAncillaryStat P₁ P₀ A := by
  rw [isAncillaryStat_iff] at h ⊢
  exact h.symm

/-- Transitivity of `ProbabilityTheory.IsAncillaryStat` across measures. -/
lemma IsAncillaryStat.trans {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P₀ P₁ P₂ : Measure Ω} {A : Ω → E}
    (h₀₁ : IsAncillaryStat P₀ P₁ A) (h₁₂ : IsAncillaryStat P₁ P₂ A) :
    IsAncillaryStat P₀ P₂ A := by
  rw [isAncillaryStat_iff] at h₀₁ h₁₂ ⊢
  exact h₁₂.trans h₀₁

/-- Measurable post-composition preserves ancillarity. -/
lemma IsAncillaryStat.comp {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] {P₀ P₁ : Measure Ω} {A : Ω → E} {f : E → F}
    (h : IsAncillaryStat P₀ P₁ A) (hf : Measurable f) (hA : Measurable A) :
    IsAncillaryStat P₀ P₁ (f ∘ A) := by
  rw [isAncillaryStat_iff, ← Measure.map_map hf hA, ← Measure.map_map hf hA, h]

/-- If $A$ has the same law $\mu$ under both $P_0$ and $P_1$, then $A$ is ancillary for
$(P_0, P_1)$. -/
lemma isAncillaryStat_of_hasLaw {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P₀ P₁ : Measure Ω} {A : Ω → E} {μ : Measure E}
    (h₀ : HasLaw A μ P₀) (h₁ : HasLaw A μ P₁) : IsAncillaryStat P₀ P₁ A :=
  h₁.map_eq.trans h₀.map_eq.symm

/-- An ancillary measurable statistic has identical laws under $P_1$ and $P_0$. -/
lemma IsAncillaryStat.hasLaw_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P₀ P₁ : Measure Ω} {A : Ω → E} (h : IsAncillaryStat P₀ P₁ A) (hA : Measurable A)
    (μ : Measure E) : HasLaw A μ P₁ ↔ HasLaw A μ P₀ := by
  refine ⟨fun h₁ ↦ ⟨hA.aemeasurable, ?_⟩, fun h₀ ↦ ⟨hA.aemeasurable, ?_⟩⟩
  · rw [← h, h₁.map_eq]
  · rw [h, h₀.map_eq]

/-- Joint ancillarity of a measurable pair $(A, B)$ preserves independence between $A$ and $B$. -/
lemma IsAncillaryStat.indepFun_iff {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] {P₀ P₁ : Measure Ω}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {A : Ω → E} {B : Ω → F} (h : IsAncillaryStat P₀ P₁ (fun ω ↦ (A ω, B ω)))
    (hA : Measurable A) (hB : Measurable B) :
    IndepFun A B P₁ ↔ IndepFun A B P₀ := by
  have hAB : Measurable (fun ω ↦ (A ω, B ω)) := hA.prodMk hB
  have hA_anc : IsAncillaryStat P₀ P₁ A := by
    simpa [Function.comp_def] using h.comp measurable_fst hAB
  have hB_anc : IsAncillaryStat P₀ P₁ B := by
    simpa [Function.comp_def] using h.comp measurable_snd hAB
  rw [indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable,
    indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable, h, hA_anc, hB_anc]

/-- `IsAncillaryStat P₀ P₁ A` is equivalent to `ProbabilityTheory.IsAncillaryFamily` for the
Boolean-indexed pair `fun b : Bool ↦ if b then P₁ else P₀`. -/
lemma isAncillaryStat_iff_isAncillaryFamily {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P₀ P₁ : Measure Ω} {A : Ω → E} :
    IsAncillaryStat P₀ P₁ A ↔
      IsAncillaryFamily (fun b : Bool ↦ if b then P₁ else P₀) A := by
  constructor
  · intro h b₁ b₂
    cases b₁ <;> cases b₂ <;> simp [isAncillaryStat_iff.mp h]
  · intro h
    simpa [isAncillaryStat_iff] using h true false

/-- For measurable `A : Ω → E`, `IsAncillaryStat P₀ P₁ A` is equivalent to
`ProbabilityTheory.IsAncillarySigma` for `MeasurableSpace.comap A inferInstance`. -/
lemma isAncillaryStat_iff_isAncillarySigma {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P₀ P₁ : Measure Ω} {A : Ω → E} (hA : Measurable A) :
    IsAncillaryStat P₀ P₁ A ↔
      IsAncillarySigma (fun b : Bool ↦ if b then P₁ else P₀)
        (MeasurableSpace.comap A inferInstance) :=
  isAncillaryStat_iff_isAncillaryFamily.trans (isAncillaryFamily_iff_isAncillarySigma hA)

/-- A statistic $T : \Omega \to S$ is two-measure sufficient for $(P_0, P_1)$ if
$T_\ast P_1 \ll T_\ast P_0$ and
$P_1 = ((\mathrm{d}(T_\ast P_1)/\mathrm{d}(T_\ast P_0)) \circ T) \cdot P_0$. -/
@[expose] def IsTwoMeasureSufficient {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P₀ P₁ : Measure Ω) (T : Ω → S) : Prop :=
  P₁.map T ≪ P₀.map T ∧
    P₁ = P₀.withDensity (fun ω ↦ (P₁.map T).rnDeriv (P₀.map T) (T ω))

/-- Definitional unfolding of `ProbabilityTheory.IsTwoMeasureSufficient`. -/
lemma isTwoMeasureSufficient_def {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P₀ P₁ : Measure Ω) (T : Ω → S) :
    IsTwoMeasureSufficient P₀ P₁ T =
      (P₁.map T ≪ P₀.map T ∧
        P₁ = P₀.withDensity (fun ω ↦ (P₁.map T).rnDeriv (P₀.map T) (T ω))) := rfl

/-- Equivalence characterization of `ProbabilityTheory.IsTwoMeasureSufficient`. -/
lemma isTwoMeasureSufficient_iff {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P₀ P₁ : Measure Ω} {T : Ω → S} :
    IsTwoMeasureSufficient P₀ P₁ T ↔
      P₁.map T ≪ P₀.map T ∧
        P₁ = P₀.withDensity (fun ω ↦ (P₁.map T).rnDeriv (P₀.map T) (T ω)) := Iff.rfl

/-- Two-measure sufficiency implies absolute continuity of the pushed-forward laws. -/
lemma IsTwoMeasureSufficient.map_absolutelyContinuous {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P₀ P₁ : Measure Ω} {T : Ω → S}
    (h : IsTwoMeasureSufficient P₀ P₁ T) : P₁.map T ≪ P₀.map T :=
  h.1

/-- Two-measure sufficiency implies absolute continuity $P_1 \ll P_0$ on the sample space. -/
lemma IsTwoMeasureSufficient.absolutelyContinuous {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P₀ P₁ : Measure Ω} {T : Ω → S}
    (h : IsTwoMeasureSufficient P₀ P₁ T) : P₁ ≪ P₀ :=
  h.2 ▸ withDensity_absolutelyContinuous _ _

/-- **Halmos–Savage Factorization (Sufficiency Direction)**: factorization
$P_1 = (g \circ T) \cdot P_0$ implies two-measure sufficiency of $T$ when $T_\ast P_0$ is
$\sigma$-finite. -/
theorem isTwoMeasureSufficient_of_withDensity_comp {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P₀ P₁ : Measure Ω} {T : Ω → S} {g : S → ℝ≥0∞}
    [SigmaFinite (P₀.map T)] (hT : Measurable T) (hg : Measurable g)
    (hP₁ : P₁ = P₀.withDensity (fun ω ↦ g (T ω))) :
    IsTwoMeasureSufficient P₀ P₁ T := by
  have hac : P₁ ≪ P₀ := hP₁ ▸ withDensity_absolutelyContinuous _ _
  refine ⟨hac.map hT, ?_⟩
  have hmap : P₁.map T = (P₀.map T).withDensity g :=
    hP₁ ▸ Measure.map_withDensity_comp hT.aemeasurable hg.aemeasurable
  have hrn : (P₁.map T).rnDeriv (P₀.map T) =ᵐ[P₀.map T] g :=
    hmap ▸ Measure.rnDeriv_withDensity (P₀.map T) hg
  have heq_set : MeasurableSet {s : S | (P₁.map T).rnDeriv (P₀.map T) s = g s} :=
    measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) hg
  rw [withDensity_congr_ae ((ae_map_iff hT.aemeasurable heq_set).mp hrn), ← hP₁]

/-- **Halmos–Savage Factorization (Necessity Direction)**: if $T$ is two-measure sufficient for
$(P_0, P_1)$, then $P_1 = (g \circ T) \cdot P_0$ for a measurable function
$g : S \to [0, \infty]$. -/
theorem exists_withDensity_comp_of_isTwoMeasureSufficient {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P₀ P₁ : Measure Ω} {T : Ω → S}
    (h : IsTwoMeasureSufficient P₀ P₁ T) :
    ∃ g : S → ℝ≥0∞, Measurable g ∧ P₁ = P₀.withDensity (fun ω ↦ g (T ω)) :=
  ⟨(P₁.map T).rnDeriv (P₀.map T), Measure.measurable_rnDeriv _ _, h.2⟩

/-- Any measurable statistic $U$ finer than a two-measure sufficient statistic $f \circ U$ is
itself two-measure sufficient whenever $U_\ast P_0$ is $\sigma$-finite. -/
theorem IsTwoMeasureSufficient.of_comp {Ω S₁ S₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S₁] [MeasurableSpace S₂] {P₀ P₁ : Measure Ω}
    {U : Ω → S₁} {f : S₁ → S₂} [SigmaFinite (P₀.map U)]
    (h : IsTwoMeasureSufficient P₀ P₁ (f ∘ U))
    (hf : Measurable f) (hU : Measurable U) : IsTwoMeasureSufficient P₀ P₁ U := by
  obtain ⟨g, hg, hP₁⟩ := exists_withDensity_comp_of_isTwoMeasureSufficient h
  exact isTwoMeasureSufficient_of_withDensity_comp hU (hg.comp hf) hP₁

/-- Under finite measures `(P₀, P₁)`, two-measure sufficiency of a measurable statistic `T`
implies canonical conditional-expectation sufficiency
`ProbabilityTheory.IsCondExpSufficient (fun b : Bool ↦ if b then P₁ else P₀) T`. -/
theorem IsTwoMeasureSufficient.isCondExpSufficient {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P₀ P₁ : Measure Ω} [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    {T : Ω → S} (hT : Measurable T) (h : IsTwoMeasureSufficient P₀ P₁ T) :
    IsCondExpSufficient (fun b : Bool ↦ if b then P₁ else P₀) T := by
  refine ⟨hT, hT.comap_le, fun A hA ↦ ?_⟩
  obtain ⟨r, hr, hP₁⟩ := exists_withDensity_comp_of_isTwoMeasureSufficient h
  let L : S → ℝ := fun s ↦ (r s).toReal
  have hL : Measurable L := hr.ennreal_toReal
  have hL_nn : ∀ s, 0 ≤ L s := fun _ ↦ ENNReal.toReal_nonneg
  have hmass : ∫⁻ ω, r (T ω) ∂P₀ ≠ ⊤ := by
    have huniv : P₁ Set.univ < ⊤ := measure_lt_top P₁ Set.univ
    rw [hP₁, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    exact huniv.ne
  have hae_lt : ∀ᵐ ω ∂P₀, r (T ω) < ⊤ := ae_lt_top (hr.comp hT) hmass
  have hP₁_real : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (L (T ω))) := by
    rw [hP₁]
    refine withDensity_congr_ae ?_
    filter_upwards [hae_lt] with ω hω
    exact (ENNReal.ofReal_toReal hω.ne).symm
  have hfin_real : IsFiniteMeasure (P₀.withDensity (fun ω ↦ ENNReal.ofReal (L (T ω)))) := by
    rw [← hP₁_real]
    infer_instance
  have hsm_ce : StronglyMeasurable[MeasurableSpace.comap T inferInstance]
      (P₀[A.indicator (1 : Ω → ℝ) | MeasurableSpace.comap T inferInstance]) :=
    stronglyMeasurable_condExp
  obtain ⟨g, hg_sm, hg_eq⟩ := hsm_ce.exists_eq_measurable_comp
  refine ⟨g ∘ T, (hg_sm.measurable.comp (comap_measurable T)).stronglyMeasurable,
    fun b ↦ ?_⟩
  cases b
  · exact EventuallyEq.of_eq hg_eq
  · have hP₀_ae :
        P₀[(id ⁻¹' A).indicator (1 : Ω → ℝ) |
          MeasurableSpace.comap T inferInstance] =ᵐ[P₀] g ∘ T :=
      EventuallyEq.of_eq hg_eq
    have hP₁_ae := condExp_indicator_withDensity_comp_ae_eq (mS := inferInstance)
      hT measurable_id hL hL_nn hA hg_sm.measurable hP₀_ae
    simpa [← hP₁_real] using hP₁_ae

end SufficiencyDefinitions

/-! ### 2. Basu's Independence Theorems -/

section BasuIndependence

/-- If $T$ and $A$ are independent under $P_0$ and $P_1 = (g \circ T) \cdot P_0$, then the joint
law $(T, A)_\ast P_1$ factorizes as $(T_\ast P_1) \otimes (A_\ast P_0)$. -/
theorem map_prod_eq_prod_of_withDensity_comp_of_indepFun {Ω S E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace E] {P₀ P₁ : Measure Ω}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {T : Ω → S} {A : Ω → E} {g : S → ℝ≥0∞}
    (hT : Measurable T) (hA : Measurable A) (hg : Measurable g)
    (hP₁ : P₁ = P₀.withDensity (fun ω ↦ g (T ω))) (hindep : IndepFun T A P₀) :
    P₁.map (fun ω ↦ (T ω, A ω)) = (P₁.map T).prod (P₀.map A) := by
  have hP₀T : IsProbabilityMeasure (P₀.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hP₀A : IsProbabilityMeasure (P₀.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  have hP₁T : IsProbabilityMeasure (P₁.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hmap_T : P₁.map T = (P₀.map T).withDensity g :=
    hP₁ ▸ Measure.map_withDensity_comp hT.aemeasurable hg.aemeasurable
  have hg_fst : Measurable fun p : S × E ↦ g p.1 := hg.comp measurable_fst
  have hmap_pair : P₁.map (fun ω ↦ (T ω, A ω)) =
      ((P₀.map T).prod (P₀.map A)).withDensity (fun p : S × E ↦ g p.1) := by
    have h1 : P₁.map (fun ω ↦ (T ω, A ω)) =
        (P₀.map (fun ω ↦ (T ω, A ω))).withDensity (fun p : S × E ↦ g p.1) := by
      have hcomp :
          (fun ω ↦ g (T ω)) = (fun p : S × E ↦ g p.1) ∘ fun ω ↦ (T ω, A ω) := rfl
      rw [hP₁, hcomp]
      exact Measure.map_withDensity_comp (hT.prodMk hA).aemeasurable hg_fst.aemeasurable
    rwa [hindep.map_prod_eq_prod_map_map hT.aemeasurable hA.aemeasurable] at h1
  rw [hmap_pair]
  symm
  refine Measure.prod_eq fun B C hB hC ↦ ?_
  rw [withDensity_apply _ (hB.prod hC), setLIntegral_prod _ hg_fst.aemeasurable.restrict,
    hmap_T, withDensity_apply _ hB]
  simp_rw [setLIntegral_const, lintegral_mul_const _ hg]

/-- **Two-Measure Basu Ancillarity**: if $T$ and $A$ are independent under $P_0$ and
$P_1 = (g \circ T) \cdot P_0$, then $A$ is ancillary for $(P_0, P_1)$. -/
theorem isAncillaryStat_of_withDensity_comp_of_indepFun {Ω S E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace E] {P₀ P₁ : Measure Ω}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {T : Ω → S} {A : Ω → E} {g : S → ℝ≥0∞}
    (hT : Measurable T) (hA : Measurable A) (hg : Measurable g)
    (hP₁ : P₁ = P₀.withDensity (fun ω ↦ g (T ω))) (hindep : IndepFun T A P₀) :
    IsAncillaryStat P₀ P₁ A := by
  have hP₁T : IsProbabilityMeasure (P₁.map T) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hprod := map_prod_eq_prod_of_withDensity_comp_of_indepFun hT hA hg hP₁ hindep
  have hsnd := congrArg (fun μ : Measure (S × E) ↦ μ.map Prod.snd) hprod
  rw [Measure.map_map measurable_snd (hT.prodMk hA), Measure.map_snd_prod,
    measure_univ, one_smul] at hsnd
  exact hsnd

/-- **Two-Measure Basu Independence Preservation**: if $T$ and $A$ are independent under $P_0$ and
$P_1 = (g \circ T) \cdot P_0$, then $T$ and $A$ remain independent under $P_1$. -/
theorem indepFun_of_withDensity_comp_of_indepFun {Ω S E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace E] {P₀ P₁ : Measure Ω}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {T : Ω → S} {A : Ω → E} {g : S → ℝ≥0∞}
    (hT : Measurable T) (hA : Measurable A) (hg : Measurable g)
    (hP₁ : P₁ = P₀.withDensity (fun ω ↦ g (T ω))) (hindep : IndepFun T A P₀) :
    IndepFun T A P₁ := by
  have hanc := isAncillaryStat_of_withDensity_comp_of_indepFun hT hA hg hP₁ hindep
  have hprod := map_prod_eq_prod_of_withDensity_comp_of_indepFun hT hA hg hP₁ hindep
  rw [← isAncillaryStat_iff.mp hanc] at hprod
  exact (indepFun_iff_map_prod_eq_prod_map_map hT.aemeasurable hA.aemeasurable).mpr hprod

/-- If $T$ is two-measure sufficient for $(P_0, P_1)$ and $T$ and $A$ are independent under
$P_0$, then $A$ is ancillary for $(P_0, P_1)$. -/
theorem isAncillaryStat_of_isTwoMeasureSufficient_of_indepFun {Ω S E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace E] {P₀ P₁ : Measure Ω}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {T : Ω → S} {A : Ω → E} (hT : Measurable T) (hA : Measurable A)
    (hsuff : IsTwoMeasureSufficient P₀ P₁ T) (hindep : IndepFun T A P₀) :
    IsAncillaryStat P₀ P₁ A := by
  obtain ⟨g, hg, hP₁⟩ := exists_withDensity_comp_of_isTwoMeasureSufficient hsuff
  exact isAncillaryStat_of_withDensity_comp_of_indepFun hT hA hg hP₁ hindep

/-- If $T$ is two-measure sufficient for $(P_0, P_1)$ and $T$ and $A$ are independent under
$P_0$, then $T$ and $A$ remain independent under $P_1$. -/
theorem indepFun_of_isTwoMeasureSufficient_of_indepFun {Ω S E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace E] {P₀ P₁ : Measure Ω}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {T : Ω → S} {A : Ω → E} (hT : Measurable T) (hA : Measurable A)
    (hsuff : IsTwoMeasureSufficient P₀ P₁ T) (hindep : IndepFun T A P₀) :
    IndepFun T A P₁ := by
  obtain ⟨g, hg, hP₁⟩ := exists_withDensity_comp_of_isTwoMeasureSufficient hsuff
  exact indepFun_of_withDensity_comp_of_indepFun hT hA hg hP₁ hindep

/-- **Basu's Theorem (Parametric Complete-Sufficient Family Form)**: if $T : \Omega \to S$ is a
measurable complete statistic for a family of probability measures $(P_\theta)_{\theta \in \Theta}$,
$A : \Omega \to E$ has parameter-free distribution across $\Theta$, and every event indicator
$\mathbf{1}_{\{A \in V\}}$ admits a parameter-free measurable version of
$\mathbb{E}_{P_\theta}[\mathbf{1}_{\{A \in V\}} \mid \sigma(T)]$, then $T$ and $A$ are
independent under $P_{\theta_0}$ for every $\theta_0 \in \Theta$. -/
theorem basu_indepFun {Θ Ω S E : Type*} [mΩ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    [MeasurableSpace E] {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T)
    (hcomp : IsCompleteFamily fun θ ↦ (P θ).map T)
    {A : Ω → E} (hA : Measurable A)
    (hanc : ∀ θ₁ θ₂, (P θ₁).map A = (P θ₂).map A)
    (hsuff : ∀ V : Set E, MeasurableSet V →
      ∃ h : S → ℝ, Measurable h ∧
        ∀ θ, (P θ)[V.indicator (1 : E → ℝ) ∘ A |
          MeasurableSpace.comap T mS] =ᵐ[P θ] h ∘ T)
    (θ₀ : Θ) :
    IndepFun T A (P θ₀) := by
  refine basu_indepFun_of_invariantCondExp hT hA hcomp hanc (fun V hV ↦ ?_) θ₀
  obtain ⟨h, hh, hcond⟩ := hsuff V hV
  have hind_eq : (A ⁻¹' V).indicator (1 : Ω → ℝ) = V.indicator (1 : E → ℝ) ∘ A := by
    ext ω
    by_cases hω : A ω ∈ V <;> simp [Function.comp_apply, Set.mem_preimage, hω]
  refine ⟨h, hh, fun θ ↦ ?_⟩
  rw [hind_eq]
  exact hcond θ

/-- **Basu's Theorem (Bounded-Observable Conditional-Expectation Form)**: variant of
`ProbabilityTheory.basu_indepFun` assuming conditional-expectation sufficiency for every bounded
measurable observable $\varphi : E \to \mathbb{R}$. -/
theorem basu_indepFun_of_bdd {Θ Ω S E : Type*} [MeasurableSpace Ω] [mS : MeasurableSpace S]
    [MeasurableSpace E] {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T)
    (hcomp : IsCompleteFamily fun θ ↦ (P θ).map T)
    {A : Ω → E} (hA : Measurable A)
    (hanc : ∀ θ₁ θ₂, (P θ₁).map A = (P θ₂).map A)
    (hsuff : ∀ φ : E → ℝ, Measurable φ → (∃ C : ℝ, ∀ e, |φ e| ≤ C) →
      ∃ h : S → ℝ, Measurable h ∧
        ∀ θ, (P θ)[φ ∘ A | MeasurableSpace.comap T mS] =ᵐ[P θ] h ∘ T)
    (θ₀ : Θ) :
    IndepFun T A (P θ₀) := by
  refine basu_indepFun hT hcomp hA hanc (fun V hV ↦ hsuff (V.indicator 1)
    (measurable_one.indicator hV) ⟨1, fun e ↦ ?_⟩) θ₀
  by_cases he : e ∈ V <;> simp [he]

end BasuIndependence

/-! ### 3. Gaussian Location-Family Residual Ancillarity and Basu Independence -/

section GaussianResidualBasu

private lemma indepFun_sub_sampleMean_sampleMean_pi_stdGaussianReal
    {ι : Type*} [Fintype ι] [Nonempty ι] :
    IndepFun (fun y : ι → ℝ ↦ fun i ↦ y i - sampleMean y)
      (sampleMean : (ι → ℝ) → ℝ)
      (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) := by
  have hi₀ : ι := Classical.arbitrary ι
  have : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) :=
    instIsProbabilityMeasureGaussianReal _ _
  let oneVec : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ 1)
  let K : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ {oneVec}
  have hnorm : ‖oneVec‖ ^ 2 = (Fintype.card ι : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [oneVec]
  have hinner (x : EuclideanSpace ℝ ι) : ⟪oneVec, x⟫ = ∑ i, x i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, oneVec]
  have hK (x : EuclideanSpace ℝ ι) :
      K.starProjection x = ((∑ i, x i) / (Fintype.card ι : ℝ)) • oneVec := by
    dsimp [K]
    rw [Submodule.starProjection_singleton, hinner x, hnorm, RCLike.ofReal_real_eq_id, id_eq]
  have hK_eval (x : EuclideanSpace ℝ ι) :
      (K.orthogonalProjectionOnto x : EuclideanSpace ℝ ι) hi₀ = sampleMean x.ofLp := by
    rw [← Submodule.starProjection_apply, hK]
    simp [oneVec, sampleMean_apply]
  have hK_orth (x : EuclideanSpace ℝ ι) :
      (Kᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ ι).ofLp =
        fun i ↦ x.ofLp i - sampleMean x.ofLp := by
    ext i
    rw [← Submodule.starProjection_apply, Submodule.starProjection_orthogonal,
      sub_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_sub,
      Pi.sub_apply, hK]
    simp [oneVec, sampleMean_apply]
  let fam : Fin 2 → Submodule ℝ (EuclideanSpace ℝ ι) := fun i ↦ if i = 0 then K else Kᗮ
  have hfam : Pairwise fun i j : Fin 2 ↦ fam i ⟂ fam j := by
    intro i j hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j <;> try exact (hij rfl).elim
    · exact Submodule.isOrtho_orthogonal_right K
    · exact Submodule.isOrtho_orthogonal_left K
  have hind := (iIndepFun_orthogonalProjectionOnto_stdGaussian fam hfam).indepFun
    (by decide : (1 : Fin 2) ≠ 0)
  have hm1 : Measurable (fun v : fam 1 ↦ (v : EuclideanSpace ℝ ι).ofLp) :=
    measurable_pi_iff.mpr fun i ↦
      (EuclideanSpace.proj i).continuous.measurable.comp continuous_subtypeVal.measurable
  have hm0 : Measurable (fun v : fam 0 ↦ (v : EuclideanSpace ℝ ι) hi₀) :=
    (EuclideanSpace.proj hi₀).continuous.measurable.comp continuous_subtypeVal.measurable
  have hind_std := hind.comp hm1 hm0
  change IndepFun
    (fun x : EuclideanSpace ℝ ι ↦
      (Kᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ ι).ofLp)
    (fun x : EuclideanSpace ℝ ι ↦ (K.orthogonalProjectionOnto x : EuclideanSpace ℝ ι) hi₀)
    (stdGaussian (EuclideanSpace ℝ ι)) at hind_std
  have hto : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have hm_res : Measurable (fun x : EuclideanSpace ℝ ι ↦
      (Kᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ ι).ofLp) :=
    (measurable_pi_iff.mpr fun i ↦
      (EuclideanSpace.proj i).continuous.measurable.comp continuous_subtypeVal.measurable).comp
        Kᗮ.orthogonalProjectionOnto.continuous.measurable
  have hm_mean : Measurable (fun x : EuclideanSpace ℝ ι ↦
      (K.orthogonalProjectionOnto x : EuclideanSpace ℝ ι) hi₀) :=
    ((EuclideanSpace.proj hi₀).continuous.measurable.comp continuous_subtypeVal.measurable).comp
      K.orthogonalProjectionOnto.continuous.measurable
  rw [indepFun_iff_map_prod_eq_prod_map_map hm_res.aemeasurable hm_mean.aemeasurable] at hind_std
  have hres_comp : (fun x : EuclideanSpace ℝ ι ↦
      (Kᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ ι).ofLp) ∘ WithLp.toLp 2 =
      fun y : ι → ℝ ↦ fun i ↦ y i - sampleMean y := by
    funext y
    exact hK_orth (WithLp.toLp 2 y)
  have hmean_comp : (fun x : EuclideanSpace ℝ ι ↦
      (K.orthogonalProjectionOnto x : EuclideanSpace ℝ ι) hi₀) ∘ WithLp.toLp 2 =
      sampleMean := by
    funext y
    exact hK_eval (WithLp.toLp 2 y)
  have hpair_comp : (fun x : EuclideanSpace ℝ ι ↦
      ((Kᗮ.orthogonalProjectionOnto x : EuclideanSpace ℝ ι).ofLp,
        (K.orthogonalProjectionOnto x : EuclideanSpace ℝ ι) hi₀)) ∘ WithLp.toLp 2 =
      fun y : ι → ℝ ↦ ((fun i ↦ y i - sampleMean y), sampleMean y) := by
    funext y
    exact Prod.ext (hK_orth (WithLp.toLp 2 y)) (hK_eval (WithLp.toLp 2 y))
  have hm_sampleMean : Measurable (sampleMean : (ι → ℝ) → ℝ) := by
    rw [sampleMean_def]; fun_prop
  have hm_resid : Measurable (fun y : ι → ℝ ↦ fun i ↦ y i - sampleMean y) := by
    rw [measurable_pi_iff]; intro i; fun_prop
  rw [indepFun_iff_map_prod_eq_prod_map_map hm_resid.aemeasurable hm_sampleMean.aemeasurable]
  rw [← map_pi_eq_stdGaussian, Measure.map_map (hm_res.prodMk hm_mean) hto,
    Measure.map_map hm_res hto, Measure.map_map hm_mean hto,
    hpair_comp, hres_comp, hmean_comp] at hind_std
  exact hind_std

private lemma pi_gaussianReal_eq_map_affine
    {ι : Type*} [Fintype ι] (μ σ : ℝ) :
    (Measure.pi fun _ : ι ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      (Measure.pi fun _ : ι ↦ gaussianReal (0 : ℝ) 1).map (fun z i ↦ μ + σ * z i) := by
  have : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) :=
    instIsProbabilityMeasureGaussianReal _ _
  have : IsProbabilityMeasure (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  have hfac : gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩ =
      (gaussianReal (0 : ℝ) 1).map (fun z ↦ μ + σ * z) := by
    rw [gaussianReal_map_const_add_const_mul 0 1 μ σ, mul_zero, add_zero, mul_one]
    congr 1
  have hsf : ∀ _ : ι, SigmaFinite ((gaussianReal (0 : ℝ) 1).map (fun z ↦ μ + σ * z)) :=
    fun _ ↦ by rw [← hfac]; infer_instance
  simp only [hfac]
  exact (Measure.pi_map_pi fun _ ↦
    (measurable_const_add μ |>.comp (measurable_const_mul σ)).aemeasurable).symm

/-- Under the i.i.d. normal product law $N(\mu, \sigma^2)^{\otimes \iota}$ ($\iota$ finite and
nonempty), the residual vector $x \mapsto (x_i - \bar{x})_{i \in \iota}$ and the sample mean
$\bar{x}$ are independent. -/
theorem indepFun_sub_sampleMean_sampleMean_pi_gaussianReal
    {ι : Type*} [Fintype ι] [Nonempty ι] (μ σ : ℝ) :
    IndepFun (fun x : ι → ℝ ↦ fun i ↦ x i - sampleMean x)
      (sampleMean : (ι → ℝ) → ℝ)
      (Measure.pi fun _ : ι ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  have : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) :=
    instIsProbabilityMeasureGaussianReal _ _
  have : IsProbabilityMeasure (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  have hm_sampleMean : Measurable (sampleMean : (ι → ℝ) → ℝ) := by
    rw [sampleMean_def]; fun_prop
  have hm_resid : Measurable (fun x : ι → ℝ ↦ fun i ↦ x i - sampleMean x) := by
    rw [measurable_pi_iff]; intro i; exact (measurable_pi_apply i).sub hm_sampleMean
  have hm_aff : Measurable (fun (z : ι → ℝ) i ↦ μ + σ * z i) := by
    rw [measurable_pi_iff]; intro i; fun_prop
  have hcomp_res : (fun x : ι → ℝ ↦ fun i ↦ x i - sampleMean x) ∘
      (fun (z : ι → ℝ) i ↦ μ + σ * z i) =
      (fun r : ι → ℝ ↦ fun i ↦ σ * r i) ∘
        (fun z : ι → ℝ ↦ fun i ↦ z i - sampleMean z) := by
    funext z i
    simp only [Function.comp_apply]
    have hadd : (fun j ↦ μ + σ * z j) = fun j ↦ σ * z j + μ := funext fun _ ↦ add_comm _ _
    rw [hadd, sampleMean_add_const, sampleMean_const_mul]
    ring
  have hcomp_mean :
      (sampleMean : (ι → ℝ) → ℝ) ∘ (fun (z : ι → ℝ) i ↦ μ + σ * z i) =
      (fun u : ℝ ↦ μ + σ * u) ∘ sampleMean := by
    funext z
    simp only [Function.comp_apply]
    have hadd : (fun j ↦ μ + σ * z j) = fun j ↦ σ * z j + μ := funext fun _ ↦ add_comm _ _
    rw [hadd, sampleMean_add_const, sampleMean_const_mul, add_comm]
  have hcomp_pair : (fun x : ι → ℝ ↦ ((fun i ↦ x i - sampleMean x), sampleMean x)) ∘
      (fun (z : ι → ℝ) i ↦ μ + σ * z i) =
      (Prod.map (fun r : ι → ℝ ↦ fun i ↦ σ * r i) (fun u : ℝ ↦ μ + σ * u)) ∘
        (fun z : ι → ℝ ↦ ((fun i ↦ z i - sampleMean z), sampleMean z)) := by
    funext z
    exact Prod.ext (congrFun hcomp_res z) (congrFun hcomp_mean z)
  have hm_scale_r : Measurable (fun r : ι → ℝ ↦ fun i ↦ σ * r i) := by
    rw [measurable_pi_iff]; intro i; fun_prop
  have hm_scale_u : Measurable (fun u : ℝ ↦ μ + σ * u) := by fun_prop
  have hind0 := indepFun_sub_sampleMean_sampleMean_pi_stdGaussianReal (ι := ι)
  rw [indepFun_iff_map_prod_eq_prod_map_map hm_resid.aemeasurable hm_sampleMean.aemeasurable]
    at hind0 ⊢
  rw [pi_gaussianReal_eq_map_affine μ σ,
    Measure.map_map (hm_resid.prodMk hm_sampleMean) hm_aff,
    Measure.map_map hm_resid hm_aff, Measure.map_map hm_sampleMean hm_aff,
    hcomp_pair, hcomp_res, hcomp_mean,
    ← Measure.map_map (hm_scale_r.prodMap hm_scale_u) (hm_resid.prodMk hm_sampleMean),
    ← Measure.map_map hm_scale_r hm_resid, ← Measure.map_map hm_scale_u hm_sampleMean,
    hind0, Measure.map_prod_map _ _ hm_scale_r hm_scale_u]

/-- Under $N(\mu, \sigma^2)^{\otimes \iota}$, the residual vector $(x_i - \bar{x})_{i \in \iota}$
has the exact same law as under the zero-mean model $N(0, \sigma^2)^{\otimes \iota}$. -/
theorem hasLaw_sub_sampleMean_eq_zero_mean_pi_gaussianReal
    {ι : Type*} [Fintype ι] [Nonempty ι] (μ σ : ℝ) :
    HasLaw (fun x : ι → ℝ ↦ fun i ↦ x i - sampleMean x)
      ((Measure.pi fun _ : ι ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map
        (fun x : ι → ℝ ↦ fun i ↦ x i - sampleMean x))
      (Measure.pi fun _ : ι ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  have hm_sampleMean : Measurable (sampleMean : (ι → ℝ) → ℝ) := by
    rw [sampleMean_def]; fun_prop
  have hm_resid : Measurable (fun x : ι → ℝ ↦ fun i ↦ x i - sampleMean x) := by
    rw [measurable_pi_iff]; intro i; exact (measurable_pi_apply i).sub hm_sampleMean
  have hm_aff : Measurable (fun (z : ι → ℝ) i ↦ μ + σ * z i) := by
    rw [measurable_pi_iff]; intro i; fun_prop
  have hm_aff0 : Measurable (fun (z : ι → ℝ) i ↦ (0 : ℝ) + σ * z i) := by
    rw [measurable_pi_iff]; intro i; fun_prop
  have hcomp_res : ∀ a : ℝ, (fun x : ι → ℝ ↦ fun i ↦ x i - sampleMean x) ∘
      (fun (z : ι → ℝ) i ↦ a + σ * z i) =
      (fun r : ι → ℝ ↦ fun i ↦ σ * r i) ∘
        (fun z : ι → ℝ ↦ fun i ↦ z i - sampleMean z) := by
    intro a
    funext z i
    simp only [Function.comp_apply]
    have hadd : (fun j ↦ a + σ * z j) = fun j ↦ σ * z j + a := funext fun _ ↦ add_comm _ _
    rw [hadd, sampleMean_add_const, sampleMean_const_mul]
    ring
  refine ⟨hm_resid.aemeasurable, ?_⟩
  rw [pi_gaussianReal_eq_map_affine μ σ, pi_gaussianReal_eq_map_affine 0 σ,
    Measure.map_map hm_resid hm_aff, Measure.map_map hm_resid hm_aff0,
    hcomp_res μ, hcomp_res 0]

/-- In the Gaussian location family $\{N(\mu, \sigma^2)^{\otimes \iota} : \mu \in \mathbb{R}\}$,
the residual vector $(x_i - \bar{x})_{i \in \iota}$ is ancillary for every pair of location
parameters $(\mu_0, \mu_1)$. -/
theorem isAncillaryStat_sub_sampleMean_pi_gaussianReal
    {ι : Type*} [Fintype ι] [Nonempty ι] (μ₀ μ₁ σ : ℝ) :
    IsAncillaryStat
      (Measure.pi fun _ : ι ↦ gaussianReal μ₀ ⟨σ ^ 2, sq_nonneg σ⟩)
      (Measure.pi fun _ : ι ↦ gaussianReal μ₁ ⟨σ ^ 2, sq_nonneg σ⟩)
      (fun x : ι → ℝ ↦ fun i ↦ x i - sampleMean x) := by
  rw [isAncillaryStat_iff,
    (hasLaw_sub_sampleMean_eq_zero_mean_pi_gaussianReal (ι := ι) μ₁ σ).map_eq,
    (hasLaw_sub_sampleMean_eq_zero_mean_pi_gaussianReal (ι := ι) μ₀ σ).map_eq]

/-- **Gaussian Location-Family Basu Corollary (Independence)**: for mutually independent random
variables $X_i \sim N(\mu, \sigma^2)$ over a nonempty finite index type $\iota$, the residual
vector $\omega \mapsto (X_i(\omega) - \bar{X}(\omega))_{i \in \iota}$ is independent of the sample
mean $\bar{X}$. -/
theorem indepFun_sub_sampleMean_sampleMean_of_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {X : ι → Ω → ℝ} {μ σ : ℝ}
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    IndepFun (fun ω i ↦ X i ω - sampleMean (fun j ↦ X j ω))
      (fun ω ↦ sampleMean (fun j ↦ X j ω)) P := by
  have : IsProbabilityMeasure (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) :=
    instIsProbabilityMeasureGaussianReal _ _
  have : IsProbabilityMeasure P := (hX (Classical.arbitrary ι)).isProbabilityMeasure
  have hm_sampleMean : Measurable (sampleMean : (ι → ℝ) → ℝ) := by
    rw [sampleMean_def]; fun_prop
  have hm_resid : Measurable (fun x : ι → ℝ ↦ fun i ↦ x i - sampleMean x) := by
    rw [measurable_pi_iff]; intro i; exact (measurable_pi_apply i).sub hm_sampleMean
  have hpi := hind.hasLaw_pi hX
  have hind0 := indepFun_sub_sampleMean_sampleMean_pi_gaussianReal (ι := ι) μ σ
  rw [indepFun_iff_map_prod_eq_prod_map_map hm_resid.aemeasurable hm_sampleMean.aemeasurable]
    at hind0
  change ((fun x : ι → ℝ ↦ fun i ↦ x i - sampleMean x) ∘ fun ω i ↦ X i ω) ⟂ᵢ[P]
    (sampleMean ∘ fun ω i ↦ X i ω)
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (hm_resid.comp_aemeasurable hpi.aemeasurable)
    (hm_sampleMean.comp_aemeasurable hpi.aemeasurable)]
  have hpair : P.map ((hm_resid.prodMk hm_sampleMean |> fun _ ↦
      fun x : ι → ℝ ↦
        ((fun i ↦ x i - sampleMean x), sampleMean x)) ∘ fun ω i ↦ X i ω) =
      (Measure.pi fun _ : ι ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩).map
        (fun x : ι → ℝ ↦ ((fun i ↦ x i - sampleMean x), sampleMean x)) := by
    rw [← AEMeasurable.map_map_of_aemeasurable (hm_resid.prodMk hm_sampleMean).aemeasurable
      hpi.aemeasurable, hpi.map_eq]
  have hres :
      P.map ((fun x : ι → ℝ ↦ fun i ↦ x i - sampleMean x) ∘ fun ω i ↦ X i ω) =
      (Measure.pi fun _ : ι ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩).map
        (fun x : ι → ℝ ↦ fun i ↦ x i - sampleMean x) := by
    rw [← AEMeasurable.map_map_of_aemeasurable hm_resid.aemeasurable hpi.aemeasurable, hpi.map_eq]
  have hmean : P.map (sampleMean ∘ fun ω i ↦ X i ω) =
      (Measure.pi fun _ : ι ↦ gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩).map sampleMean := by
    rw [← AEMeasurable.map_map_of_aemeasurable hm_sampleMean.aemeasurable hpi.aemeasurable,
      hpi.map_eq]
  exact hpair.trans (hind0.trans (congrArg₂ Measure.prod hres.symm hmean.symm))

/-- **Gaussian Location-Family Basu Corollary ($\mu$-Free Residual Law)**: for mutually
independent random variables $X_i \sim N(\mu, \sigma^2)$ over a nonempty finite index type
$\iota$, the residual vector $\omega \mapsto (X_i(\omega) - \bar{X}(\omega))_{i \in \iota}$ has
the same distribution as under $\mu = 0$. -/
theorem hasLaw_sub_sampleMean_eq_zero_mean_of_iIndepFun
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
    {X : ι → Ω → ℝ} {μ σ : ℝ}
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω i ↦ X i ω - sampleMean (fun j ↦ X j ω))
      ((Measure.pi fun _ : ι ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map
        (fun x : ι → ℝ ↦ fun i ↦ x i - sampleMean x)) P :=
  (hasLaw_sub_sampleMean_eq_zero_mean_pi_gaussianReal (ι := ι) μ σ).fun_comp (hind.hasLaw_pi hX)

end GaussianResidualBasu

/-! ### 4. General-Density Neyman–Pearson Threshold Optimality -/

section GeneralDensityNeymanPearson

/-- **Fundamental Neyman–Pearson Pointwise Inequality (Strict Tail)**:
$(t - c)(\mathbf{1}_{\{t > c\}} - \delta) \ge 0$ for all $t, c \in \mathbb{R}$ and
$\delta \in [0, 1]$. -/
theorem sub_mul_indicator_gt_sub_nonneg (t c : ℝ) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    0 ≤ (t - c) * ((Ioi c).indicator (1 : ℝ → ℝ) t - δ) := by
  by_cases ht : c < t
  · rw [indicator_of_mem ht, Pi.one_apply]
    exact mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr hδ.2)
  · rw [indicator_of_notMem ht, zero_sub]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (not_lt.mp ht)) (neg_nonpos.mpr hδ.1)

/-- **Fundamental Neyman–Pearson Pointwise Inequality (Non-Strict Tail)**:
$(t - c)(\mathbf{1}_{\{t \ge c\}} - \delta) \ge 0$ for all $t, c \in \mathbb{R}$ and
$\delta \in [0, 1]$. -/
theorem sub_mul_indicator_ge_sub_nonneg (t c : ℝ) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) :
    0 ≤ (t - c) * ((Ici c).indicator (1 : ℝ → ℝ) t - δ) := by
  by_cases ht : c ≤ t
  · rw [indicator_of_mem ht, Pi.one_apply]
    exact mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hδ.2)
  · rw [indicator_of_notMem ht, zero_sub]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (not_le.mp ht).le) (neg_nonpos.mpr hδ.1)

private lemma sub_mul_statThresholdTest_sub_nonneg {Ω : Type*} (T : Ω → ℝ) (c γ : ℝ)
    {δ : Ω → ℝ} (hδ : ∀ ω, δ ω ∈ Icc (0 : ℝ) 1) (ω : Ω) :
    0 ≤ (T ω - c) * (statThresholdTest T c γ ω - δ ω) := by
  rw [statThresholdTest_apply]
  by_cases hgt : c < T ω
  · rw [ite_eq_left hgt]
    exact mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr (hδ ω).2)
  · rw [ite_eq_right hgt]
    by_cases heq : T ω = c
    · rw [heq, sub_self, zero_mul]
    · rw [ite_eq_right heq, zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (lt_of_le_of_ne (not_lt.mp hgt) heq).le) (neg_nonpos.mpr (hδ ω).1)

private lemma integrable_of_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    {μ₀ μ₁ : Measure α} [IsFiniteMeasure μ₁] {f : α → ℝ}
    (hμ₁ : μ₁ = μ₀.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : Measurable f) (hf_nonneg : 0 ≤ᵐ[μ₀] f) : Integrable f μ₀ := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  have h_enorm : (fun x ↦ ‖f x‖ₑ) =ᵐ[μ₀] fun x ↦ ENNReal.ofReal (f x) :=
    hf_nonneg.mono fun _ hx ↦ Real.eNorm_of_nonneg hx
  have h_lint : ∫⁻ x, ‖f x‖ₑ ∂μ₀ = μ₁ univ := by
    rw [lintegral_congr_ae h_enorm, ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, ← hμ₁]
  rw [HasFiniteIntegral, h_lint]
  exact measure_lt_top μ₁ univ

private lemma integral_eq_integral_mul_of_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    {μ₀ μ₁ : Measure α} {f : α → ℝ}
    (hμ₁ : μ₁ = μ₀.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_meas : Measurable f) (hf_nonneg : 0 ≤ᵐ[μ₀] f) (g : α → ℝ) :
    ∫ x, g x ∂μ₁ = ∫ x, g x * f x ∂μ₀ := by
  have h_ae : (fun x ↦ (ENNReal.ofReal (f x)).toReal • g x) =ᵐ[μ₀] fun x ↦ g x * f x :=
    hf_nonneg.mono fun x hx ↦ by
      change 0 ≤ f x at hx
      dsimp only
      rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]
  calc ∫ x, g x ∂μ₁
      = ∫ x, g x ∂(μ₀.withDensity fun x ↦ ENNReal.ofReal (f x)) := by rw [hμ₁]
    _ = ∫ x, (ENNReal.ofReal (f x)).toReal • g x ∂μ₀ :=
        integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
          (ae_of_all μ₀ fun _ ↦ ENNReal.ofReal_lt_top) g
    _ = ∫ x, g x * f x ∂μ₀ := integral_congr_ae h_ae

private lemma integrable_mul_of_isRandomizedTest {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f P) (hg : IsRandomizedTest g) :
    Integrable (fun ω ↦ g ω * f ω) P :=
  hf.bdd_mul hg.measurable.aestronglyMeasurable
    (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (hg.nonneg ω)]; exact hg.le_one ω)

private lemma integral_sub_mul_sub_eq {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsFiniteMeasure P₀] {f φ₁ φ₂ : Ω → ℝ}
    (hf_int : Integrable f P₀)
    (hφ₁ : IsRandomizedTest φ₁) (hφ₂ : IsRandomizedTest φ₂)
    (hrep₁ : ∫ ω, φ₁ ω ∂P₁ = ∫ ω, φ₁ ω * f ω ∂P₀)
    (hrep₂ : ∫ ω, φ₂ ω ∂P₁ = ∫ ω, φ₂ ω * f ω ∂P₀) (c : ℝ) :
    ∫ ω, (f ω - c) * (φ₁ ω - φ₂ ω) ∂P₀ =
      (∫ ω, φ₁ ω ∂P₁ - ∫ ω, φ₂ ω ∂P₁) -
        c * (∫ ω, φ₁ ω ∂P₀ - ∫ ω, φ₂ ω ∂P₀) := by
  have hi1 := integrable_mul_of_isRandomizedTest hf_int hφ₁
  have hi2 := integrable_mul_of_isRandomizedTest hf_int hφ₂
  have hj1 := hφ₁.integrable P₀
  have hj2 := hφ₂.integrable P₀
  calc ∫ ω, (f ω - c) * (φ₁ ω - φ₂ ω) ∂P₀
      = ∫ ω, ((φ₁ ω * f ω - φ₂ ω * f ω) - c * (φ₁ ω - φ₂ ω)) ∂P₀ := by
          congr 1 with ω; ring
    _ = (∫ ω, (φ₁ ω * f ω - φ₂ ω * f ω) ∂P₀) -
          ∫ ω, c * (φ₁ ω - φ₂ ω) ∂P₀ :=
          integral_sub (hi1.sub hi2) ((hj1.sub hj2).const_mul c)
    _ = (∫ ω, φ₁ ω ∂P₁ - ∫ ω, φ₂ ω ∂P₁) -
          c * (∫ ω, φ₁ ω ∂P₀ - ∫ ω, φ₂ ω ∂P₀) := by
          rw [integral_sub hi1 hi2, integral_const_mul, integral_sub hj1 hj2, hrep₁, hrep₂]

/-- **Neyman–Pearson Lemma (Randomized Boundary Threshold Form)**: if $P_1 = \Lambda \cdot P_0$
with measurable $\Lambda \ge 0$ $P_0$-almost everywhere, then `statThresholdTest Λ C γ` is most
powerful at its own Type I size for every $C \in \mathbb{R}$ and $\gamma \in [0, 1]$. -/
theorem isMostPowerfulTest_statThresholdTest_of_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Λ : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ) (C : ℝ) {γ : ℝ}
    (hγ : γ ∈ Icc (0 : ℝ) 1) :
    IsMostPowerfulTest P₀ P₁ (testPower (statThresholdTest Λ C γ) P₀)
      (statThresholdTest Λ C γ) := by
  have hψ : IsRandomizedTest (statThresholdTest Λ C γ) :=
    isRandomizedTest_statThresholdTest hΛ_meas C hγ
  rw [isMostPowerfulTest_iff]
  refine ⟨hψ, le_rfl, fun φ hφ hle ↦ ?_⟩
  rcases le_or_gt 0 C with hC | hC
  · have hΛ_int : Integrable Λ P₀ := integrable_of_withDensity_ofReal hP₁ hΛ_meas hΛ_nonneg
    have hnonneg : 0 ≤ ∫ ω, (Λ ω - C) * (statThresholdTest Λ C γ ω - φ ω) ∂P₀ :=
      integral_nonneg (sub_mul_statThresholdTest_sub_nonneg Λ C γ hφ.mem_Icc)
    have heq := integral_sub_mul_sub_eq hΛ_int hψ hφ
      (integral_eq_integral_mul_of_withDensity_ofReal hP₁ hΛ_meas hΛ_nonneg _)
      (integral_eq_integral_mul_of_withDensity_ofReal hP₁ hΛ_meas hΛ_nonneg _) C
    rw [heq] at hnonneg
    rw [testPower_def, testPower_def] at hle ⊢
    linarith [mul_nonneg hC (sub_nonneg.mpr hle)]
  · have hac : P₁ ≪ P₀ := hP₁ ▸ withDensity_absolutelyContinuous _ _
    have hae₀ : statThresholdTest Λ C γ =ᵐ[P₀] 1 := by
      filter_upwards [hΛ_nonneg] with ω hω
      dsimp only [Pi.zero_apply] at hω
      rw [statThresholdTest_apply, ite_eq_left (lt_of_lt_of_le hC hω)]
      rfl
    have hpow₁ : testPower (statThresholdTest Λ C γ) P₁ = 1 := by
      rw [testPower_def, integral_congr_ae (hac hae₀), Pi.one_def, integral_const, smul_eq_mul,
        mul_one, probReal_univ]
    rw [hpow₁]
    exact hφ.testPower_le_one P₁

/-- **Neyman–Pearson Lemma (Strict Upper-Tail Indicator Form)**: if $P_1 = \Lambda \cdot P_0$ with
measurable $\Lambda \ge 0$ $P_0$-almost everywhere, then the strict upper-tail indicator test
$\mathbf{1}_{\{\Lambda > C\}}$ is most powerful at its own Type I size for every
$C \in \mathbb{R}$. -/
theorem isMostPowerfulTest_indicator_Ioi_of_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Λ : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ) (C : ℝ) :
    IsMostPowerfulTest P₀ P₁ (testPower ((Λ ⁻¹' Ioi C).indicator 1) P₀)
      ((Λ ⁻¹' Ioi C).indicator 1) := by
  have hind_eq : (Λ ⁻¹' Ioi C).indicator (1 : Ω → ℝ) = statThresholdTest Λ C 0 := by
    ext ω
    rw [statThresholdTest_apply]
    by_cases hω : C < Λ ω <;> simp [hω]
  rw [hind_eq]
  exact isMostPowerfulTest_statThresholdTest_of_withDensity hP₁ hΛ_meas hΛ_nonneg C
    (left_mem_Icc.mpr zero_le_one)

/-- **Neyman–Pearson Lemma (Non-Strict Upper-Tail Indicator Form)**: if $P_1 = \Lambda \cdot P_0$
with measurable $\Lambda \ge 0$ $P_0$-almost everywhere, then the non-strict upper-tail indicator
test $\mathbf{1}_{\{\Lambda \ge C\}}$ is most powerful at its own Type I size for every
$C \in \mathbb{R}$. -/
theorem isMostPowerfulTest_indicator_Ici_of_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {Λ : Ω → ℝ} (hP₁ : P₁ = P₀.withDensity (fun ω ↦ ENNReal.ofReal (Λ ω)))
    (hΛ_meas : Measurable Λ) (hΛ_nonneg : 0 ≤ᵐ[P₀] Λ) (C : ℝ) :
    IsMostPowerfulTest P₀ P₁ (testPower ((Λ ⁻¹' Ici C).indicator 1) P₀)
      ((Λ ⁻¹' Ici C).indicator 1) := by
  have hind_eq : (Λ ⁻¹' Ici C).indicator (1 : Ω → ℝ) = statThresholdTest Λ C 1 := by
    ext ω
    rw [statThresholdTest_apply]
    by_cases hω : C < Λ ω
    · simp [hω, hω.le]
    · by_cases heq : Λ ω = C
      · simp [heq]
      · simp [hω, heq, lt_of_le_of_ne (not_lt.mp hω) heq]
  rw [hind_eq]
  exact isMostPowerfulTest_statThresholdTest_of_withDensity hP₁ hΛ_meas hΛ_nonneg C
    (right_mem_Icc.mpr zero_le_one)

/-- Density quotient identity for two measures with densities $f_0, f_1$ against a common
dominating measure $\tau$. -/
theorem withDensity_eq_withDensity_div {Ω : Type*} [MeasurableSpace Ω]
    {τ P₀ P₁ : Measure Ω} {f₀ f₁ : Ω → ℝ}
    (hP₀ : P₀ = τ.withDensity (fun ω ↦ ENNReal.ofReal (f₀ ω)))
    (hP₁ : P₁ = τ.withDensity (fun ω ↦ ENNReal.ofReal (f₁ ω)))
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_pos : ∀ᵐ ω ∂τ, 0 < f₀ ω) :
    P₁ = P₀.withDensity
      (fun ω ↦ ENNReal.ofReal (if 0 < f₀ ω then f₁ ω / f₀ ω else 0)) := by
  have hm_div :
      Measurable fun ω ↦ ENNReal.ofReal (if 0 < f₀ ω then f₁ ω / f₀ ω else 0) :=
    (Measurable.ite (measurableSet_lt measurable_const hf₀_meas)
      (hf₁_meas.div hf₀_meas) measurable_const).ennreal_ofReal
  rw [hP₀, ← withDensity_mul τ hf₀_meas.ennreal_ofReal hm_div, hP₁]
  refine withDensity_congr_ae (hf₀_pos.mono fun ω hω ↦ ?_)
  simp only [Pi.mul_apply, hω, ↓reduceIte,
    ← ENNReal.ofReal_mul hω.le, mul_div_cancel₀ _ hω.ne']

/-- **Neyman–Pearson Lemma (Common Dominating Measure Specialization)**: for
$P_k = f_k \cdot \tau$ with $f_1 \ge 0$ and $f_0 > 0$ $\tau$-almost everywhere,
`statThresholdTest` applied to the extended density quotient $f_1 / f_0$ is most powerful at
its own Type I size. -/
theorem isMostPowerfulTest_statThresholdTest_div_of_withDensity {Ω : Type*} [MeasurableSpace Ω]
    {τ P₀ P₁ : Measure Ω} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]
    {f₀ f₁ : Ω → ℝ}
    (hP₀ : P₀ = τ.withDensity (fun ω ↦ ENNReal.ofReal (f₀ ω)))
    (hP₁ : P₁ = τ.withDensity (fun ω ↦ ENNReal.ofReal (f₁ ω)))
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₁_nonneg : 0 ≤ f₁) (hf₀_pos : ∀ᵐ ω ∂τ, 0 < f₀ ω) (C : ℝ) {γ : ℝ}
    (hγ : γ ∈ Icc (0 : ℝ) 1) :
    IsMostPowerfulTest P₀ P₁
      (testPower
        (statThresholdTest (fun ω ↦ if 0 < f₀ ω then f₁ ω / f₀ ω else 0) C γ) P₀)
      (statThresholdTest (fun ω ↦ if 0 < f₀ ω then f₁ ω / f₀ ω else 0) C γ) := by
  have hm : Measurable fun ω ↦ if 0 < f₀ ω then f₁ ω / f₀ ω else 0 :=
    Measurable.ite (measurableSet_lt measurable_const hf₀_meas)
      (hf₁_meas.div hf₀_meas) measurable_const
  have hnonneg : 0 ≤ᵐ[P₀] fun ω ↦ if 0 < f₀ ω then f₁ ω / f₀ ω else 0 :=
    ae_of_all P₀ fun ω ↦ by
      dsimp only [Pi.zero_apply]
      by_cases hω : 0 < f₀ ω
      · rw [ite_eq_left hω]
        exact div_nonneg (hf₁_nonneg ω) hω.le
      · rw [ite_eq_right hω]
  exact isMostPowerfulTest_statThresholdTest_of_withDensity
    (withDensity_eq_withDensity_div hP₀ hP₁ hf₀_meas hf₁_meas hf₀_pos) hm hnonneg C hγ

end GeneralDensityNeymanPearson

/-! ### 5. Concrete Nontrivial Witnesses -/

section Witnesses

private noncomputable def boolUniformMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma boolUniformMeasure_singleton (b : Bool) : boolUniformMeasure {b} = 1 / 2 := by
  cases b <;> simp [boolUniformMeasure, Measure.dirac_apply']

private lemma isProbabilityMeasure_boolUniformMeasure :
    IsProbabilityMeasure boolUniformMeasure := by
  refine ⟨?_⟩
  simp only [boolUniformMeasure, FunLike.coe_add, Pi.add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

private lemma isProbabilityMeasure_twoMeasureBoolWithDensity :
    IsProbabilityMeasure (boolUniformMeasure.withDensity
      (fun b ↦ ENNReal.ofReal (if b then 3 / 2 else 1 / 2))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_fintype,
    Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, boolUniformMeasure_singleton]
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [hhalf, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- **Positive Witness on `Bool`**: there exist distinct probability measures $P_0, P_1$ on `Bool`
and a statistic $T : \mathrm{Bool} \to \mathbb{R}$ that is two-measure sufficient for $(P_0, P_1)$
yet not ancillary. -/
theorem exists_isTwoMeasureSufficient_not_ancillary_bool :
    ∃ (P₀ P₁ : Measure Bool) (T : Bool → ℝ),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      IsTwoMeasureSufficient P₀ P₁ T ∧ ¬ IsAncillaryStat P₀ P₁ T := by
  let P₀ : Measure Bool := boolUniformMeasure
  let T : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
  let P₁ : Measure Bool := P₀.withDensity (fun b ↦ ENNReal.ofReal (T b))
  have hP₀ : IsProbabilityMeasure P₀ := isProbabilityMeasure_boolUniformMeasure
  have hP₁ : IsProbabilityMeasure P₁ := isProbabilityMeasure_twoMeasureBoolWithDensity
  have hT_meas : Measurable T := .of_discrete
  have hsuff : IsTwoMeasureSufficient P₀ P₁ T := by
    refine isTwoMeasureSufficient_of_withDensity_comp hT_meas
      (g := fun u ↦ ENNReal.ofReal u) measurable_id.ennreal_ofReal rfl
  have hnot_anc : ¬ IsAncillaryStat P₀ P₁ T := by
    intro hanc
    have h1 := congrArg (fun μ : Measure ℝ ↦ (μ {3 / 2}).toReal) (isAncillaryStat_iff.mp hanc)
    rw [Measure.map_apply hT_meas (measurableSet_singleton (3 / 2)),
      Measure.map_apply hT_meas (measurableSet_singleton (3 / 2))] at h1
    have hpre : T ⁻¹' {3 / 2} = {true} := by
      ext b
      cases b <;> norm_num [T]
    rw [hpre] at h1
    have hp₁ : (P₁ {true}).toReal = 3 / 4 := by
      rw [withDensity_apply _ (measurableSet_singleton true), Measure.restrict_singleton,
        lintegral_smul_measure, lintegral_dirac, smul_eq_mul, boolUniformMeasure_singleton,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num [T])]
      simp [T]
      norm_num
    have hp₀ : (P₀ {true}).toReal = 1 / 2 := by
      rw [boolUniformMeasure_singleton, ENNReal.toReal_div]
      norm_num
    linarith
  exact ⟨P₀, P₁, T, hP₀, hP₁, hsuff, hnot_anc⟩

/-- **Negative Witness on `Bool × Bool`**: on product Bernoulli spaces $P_k = Q_k \otimes Q_k$,
the first coordinate `Prod.fst` is not two-measure sufficient when $Q_0 \ne Q_1$. -/
theorem exists_not_isTwoMeasureSufficient_prod_bool :
    ∃ (P₀ P₁ : Measure (Bool × Bool)),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      ¬ IsTwoMeasureSufficient P₀ P₁ Prod.fst := by
  let Q₀ : Measure Bool := boolUniformMeasure
  let Λ₁ : Bool → ℝ := fun b ↦ if b then 3 / 2 else 1 / 2
  let Q₁ : Measure Bool := Q₀.withDensity (fun b ↦ ENNReal.ofReal (Λ₁ b))
  have hQ₀ : IsProbabilityMeasure Q₀ := isProbabilityMeasure_boolUniformMeasure
  have hQ₁ : IsProbabilityMeasure Q₁ := isProbabilityMeasure_twoMeasureBoolWithDensity
  let P₀ : Measure (Bool × Bool) := Q₀.prod Q₀
  let P₁ : Measure (Bool × Bool) := Q₁.prod Q₁
  refine ⟨P₀, P₁, inferInstance, inferInstance, fun hsuff ↦ ?_⟩
  obtain ⟨g, _, hP₁_eq⟩ := exists_withDensity_comp_of_isTwoMeasureSufficient hsuff
  have htf := congrArg (fun μ : Measure (Bool × Bool) ↦ μ {(true, false)}) hP₁_eq
  have htt := congrArg (fun μ : Measure (Bool × Bool) ↦ μ {(true, true)}) hP₁_eq
  rw [withDensity_apply _ (measurableSet_singleton (true, false)), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul] at htf
  rw [withDensity_apply _ (measurableSet_singleton (true, true)), Measure.restrict_singleton,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul] at htt
  have hP₀_eq : P₀ {(true, false)} = P₀ {(true, true)} := by
    dsimp only [P₀]
    rw [← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
      Measure.prod_prod, Measure.prod_prod,
      boolUniformMeasure_singleton, boolUniformMeasure_singleton]
  have hP₁_eq_pts : P₁ {(true, false)} = P₁ {(true, true)} := by
    rw [htf, htt, hP₀_eq]
  have hQ₁_true : (Q₁ {true}).toReal = 3 / 4 := by
    rw [withDensity_apply _ (measurableSet_singleton true), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul, boolUniformMeasure_singleton,
      ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal (by norm_num [Λ₁])]
    norm_num [Λ₁]
  have hQ₁_false : (Q₁ {false}).toReal = 1 / 4 := by
    rw [withDensity_apply _ (measurableSet_singleton false), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, smul_eq_mul, boolUniformMeasure_singleton,
      ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal (by norm_num [Λ₁])]
    norm_num [Λ₁]
  have htf_real : (P₁ {(true, false)}).toReal = 3 / 16 := by
    dsimp only [P₁]
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
      hQ₁_true, hQ₁_false]
    norm_num
  have htt_real : (P₁ {(true, true)}).toReal = 9 / 16 := by
    dsimp only [P₁]
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul, hQ₁_true]
    norm_num
  have heq_real : (3 / 16 : ℝ) = 9 / 16 := by
    rw [← htf_real, ← htt_real, hP₁_eq_pts]
  norm_num at heq_real

/-- **Gaussian Location-Family Witness**: on $\mathrm{Fin}\,2 \to \mathbb{R}$, for
$P_0 = N(0, 1)^{\otimes 2}$ versus $P_1 = N(1, 1)^{\otimes 2}$, the residual vector
$x \mapsto (x_i - \bar{x})_{i \in \mathrm{Fin}\,2}$ is ancillary while the sample mean $\bar{x}$
is not ancillary. -/
theorem exists_isTwoMeasureSufficient_not_ancillary_gaussian :
    ∃ (P₀ P₁ : Measure (Fin 2 → ℝ)),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧
      IsAncillaryStat P₀ P₁ (fun x : Fin 2 → ℝ ↦ fun i ↦ x i - sampleMean x) ∧
      ¬ IsAncillaryStat P₀ P₁ (sampleMean : (Fin 2 → ℝ) → ℝ) := by
  let P₀ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  let P₁ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 1 1
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) :=
    instIsProbabilityMeasureGaussianReal _ _
  let _ : IsProbabilityMeasure (gaussianReal (1 : ℝ) 1) :=
    instIsProbabilityMeasureGaussianReal _ _
  have h1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
  refine ⟨P₀, P₁, inferInstance, inferInstance, ?_, ?_⟩
  · have hanc := isAncillaryStat_sub_sampleMean_pi_gaussianReal (ι := Fin 2) 0 1 1
    rwa [h1] at hanc
  · intro hanc
    let v₂ : ℝ≥0 := ⟨1 ^ 2 / (Fintype.card (Fin 2) : ℝ), by positivity⟩
    have hmean₀ := hasLaw_sampleMean_pi_gaussianReal (ι := Fin 2) 0 zero_lt_one
    have hmean₁ := hasLaw_sampleMean_pi_gaussianReal (ι := Fin 2) 1 zero_lt_one
    rw [h1] at hmean₀ hmean₁
    have heq_law : gaussianReal 1 v₂ = gaussianReal 0 v₂ :=
      hmean₁.map_eq.symm.trans ((isAncillaryStat_iff.mp hanc).trans hmean₀.map_eq)
    have hint : ∫ x : ℝ, x ∂gaussianReal 1 v₂ = ∫ x : ℝ, x ∂gaussianReal 0 v₂ := by
      rw [heq_law]
    rw [integral_id_gaussianReal, integral_id_gaussianReal] at hint
    norm_num at hint

end Witnesses

end ProbabilityTheory
