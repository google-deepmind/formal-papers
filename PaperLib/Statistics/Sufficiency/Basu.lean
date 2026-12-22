/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.Sufficiency.GaussianCompleteness
public import PaperLib.Statistics.Sufficiency.HalmosSavage
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# Ancillarity, Conditional Sufficiency, and Basu's Theorem

General measure-theoretic formulation of ancillary statistics, parameter-invariant conditional
expectations given a sufficient statistic (together with Neyman–Fisher Radon–Nikodym density
factorization criteria), Basu's theorem proving stochastic independence of a complete sufficient
statistic and an ancillary statistic, dominated-subfamily completeness extensions, completeness of
the univariate Gaussian location family, and concrete positive and sharpness examples. Includes
canonical bridges to `ProbabilityTheory.IsAncillarySigma` and
`ProbabilityTheory.IsCondExpSufficient` from `PaperLib.Statistics.Sufficiency.HalmosSavage`.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `ProbabilityTheory.IsAncillaryFamily`: ancillary statistic predicate requiring
  `(P θ₁).map A = (P θ₂).map A` for all `θ₁, θ₂ : Θ`.
- `ProbabilityTheory.HasInvariantCondExp`: sufficiency of `T : Ω → S` with respect to an
  auxiliary statistic `A : Ω → V` via parameter-free measurable factorizations `g ∘ T` of the
  conditional probabilities `(P θ)[(A ⁻¹' B).indicator 1 | comap T]`.

## Main results

- `ProbabilityTheory.isAncillaryFamily_iff_isAncillarySigma`,
  `ProbabilityTheory.IsCondExpSufficient.hasInvariantCondExp`,
  `ProbabilityTheory.basu_indepFun_of_isCondExpSufficient`: canonical bridges to
  `HalmosSavage`.
- `ProbabilityTheory.condExp_indicator_withDensity_comp_ae_eq`,
  `ProbabilityTheory.hasInvariantCondExp_of_withDensity_comp`,
  `ProbabilityTheory.hasInvariantCondExp_of_factorization_pos`: invariance of conditional
  probabilities under `T`-measurable Radon–Nikodym densities and Neyman–Fisher factorizations.
- `ProbabilityTheory.basu_indepFun_of_invariantCondExp`,
  `ProbabilityTheory.basu_indepFun_of_dominated`,
  `ProbabilityTheory.basu_indepFun_of_absolutelyContinuous`: Basu's theorem and its
  extensions when completeness holds on a dominating subfamily `Θ₀ : Set Θ`.
- `ProbabilityTheory.isCompleteFamily_gaussianReal`,
  `ProbabilityTheory.indepFun_add_sub_prod_gaussianReal`: completeness of the Gaussian
  location family `{N(μ, v) : μ ∈ ℝ}` (`v ≠ 0`) and Gaussian sum/difference independence
  `(X₁ + X₂) ⟂ᵢ (X₁ - X₂)` for independent `N(μ, 1)` coordinates.
- `ProbabilityTheory.exists_ancillary_invariantCondExp_not_indepFun`: sharpness
  counterexample showing `IsAncillaryFamily` and `HasInvariantCondExp` do not imply `IndepFun`
  when completeness is dropped.

## References

- D. Basu, *On statistics independent of a complete sufficient statistic*, Sankhyā 15 (1955),
  377–380; reprinted in *Selected Works of Debabrata Basu*, Springer, New York (2010), 61–64,
  DOI `10.1007/978-1-4419-5825-9_14`.
- E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd ed., Springer Texts in
  Statistics, Springer, New York (1998), Section 1.6, DOI `10.1007/b98854`.
- E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer Texts in
  Statistics, Springer, New York (2005), ISBN `978-0-387-98864-1`,
  DOI `10.1007/0-387-27605-x`.
* Albert Vexler, Douglas Landsittel, *A Relativity-Based Framework for Statistical Testing
  Guided by the Independence of Ancillary Statistics: Methodology and Nonparametric
  Illustrations*, arXiv:2507.11816 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Ancillary statistics -/

section Ancillary

/-- A statistic `A : Ω → V` is **ancillary** for a parametric family of measures
`P : Θ → Measure Ω` if its pushforward distribution `(P θ).map A` does not depend on `θ`. -/
@[expose] def IsAncillaryFamily {Θ Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    (P : Θ → Measure Ω) (A : Ω → V) : Prop :=
  ∀ θ₁ θ₂, (P θ₁).map A = (P θ₂).map A

/-- Unapplied definitional equality for `IsAncillaryFamily`. -/
theorem isAncillaryFamily_def {Θ Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    (P : Θ → Measure Ω) (A : Ω → V) :
    IsAncillaryFamily P A = ∀ θ₁ θ₂, (P θ₁).map A = (P θ₂).map A := by
  rfl

/-- Characterization of `IsAncillaryFamily` by parameter-invariant pushforward laws. -/
@[simp, grind =]
theorem isAncillaryFamily_iff {Θ Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {P : Θ → Measure Ω} {A : Ω → V} :
    IsAncillaryFamily P A ↔ ∀ θ₁ θ₂, (P θ₁).map A = (P θ₂).map A := by
  rfl

/-- For a measurable statistic `A : Ω → V`, `IsAncillaryFamily P A` is equivalent to ancillarity
of its generated sub-$\sigma$-algebra `MeasurableSpace.comap A inferInstance` in the sense of
`ProbabilityTheory.IsAncillarySigma`. -/
theorem isAncillaryFamily_iff_isAncillarySigma {Θ Ω V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] {P : Θ → Measure Ω} {A : Ω → V} (hA : Measurable A) :
    IsAncillaryFamily P A ↔ IsAncillarySigma P (MeasurableSpace.comap A inferInstance) := by
  constructor
  · intro h
    refine ⟨hA.comap_le, ?_⟩
    rintro θ₁ θ₂ _ ⟨B, hB, rfl⟩
    rw [← Measure.map_apply hA hB, ← Measure.map_apply hA hB, h θ₁ θ₂]
  · intro ⟨_, hanc⟩ θ₁ θ₂
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply hA hB, Measure.map_apply hA hB]
    exact hanc θ₁ θ₂ (A ⁻¹' B) ⟨B, hB, rfl⟩

/-- Elimination rule extracting pushforward equality from `IsAncillaryFamily`. -/
theorem IsAncillaryFamily.map_eq {Θ Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {P : Θ → Measure Ω} {A : Ω → V} (h : IsAncillaryFamily P A) (θ₁ θ₂ : Θ) :
    (P θ₁).map A = (P θ₂).map A :=
  h θ₁ θ₂

/-- For a measurable ancillary statistic `A`, preimage probabilities `P θ (A ⁻¹' B)` of
measurable events `B` are constant in `θ`. -/
theorem IsAncillaryFamily.measure_preimage_eq {Θ Ω V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] {P : Θ → Measure Ω} {A : Ω → V} (h : IsAncillaryFamily P A)
    (hA : Measurable A) {B : Set V} (hB : MeasurableSet B) (θ₁ θ₂ : Θ) :
    P θ₁ (A ⁻¹' B) = P θ₂ (A ⁻¹' B) := by
  rw [← Measure.map_apply hA hB, ← Measure.map_apply hA hB, h θ₁ θ₂]

/-- Real-valued preimage probabilities `(P θ).real (A ⁻¹' B)` of measurable events `B` are
constant in `θ` when `A` is measurable and ancillary. -/
theorem IsAncillaryFamily.measureReal_preimage_eq {Θ Ω V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] {P : Θ → Measure Ω} {A : Ω → V} (h : IsAncillaryFamily P A)
    (hA : Measurable A) {B : Set V} (hB : MeasurableSet B) (θ₁ θ₂ : Θ) :
    (P θ₁).real (A ⁻¹' B) = (P θ₂).real (A ⁻¹' B) := by
  simp only [measureReal_def, h.measure_preimage_eq hA hB θ₁ θ₂]

/-- Bochner expectations `∫ ω, f (A ω) ∂(P θ)` of strongly measurable functions of a
measurable ancillary statistic `A` do not depend on `θ`. -/
theorem IsAncillaryFamily.integral_comp_eq {Θ Ω V E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Θ → Measure Ω} {A : Ω → V} (h : IsAncillaryFamily P A) (hA : Measurable A)
    {f : V → E} (hf : StronglyMeasurable f) (θ₁ θ₂ : Θ) :
    ∫ ω, f (A ω) ∂(P θ₁) = ∫ ω, f (A ω) ∂(P θ₂) := by
  rw [← integral_map hA.aemeasurable hf.aestronglyMeasurable,
    ← integral_map hA.aemeasurable hf.aestronglyMeasurable, h θ₁ θ₂]

/-- Post-composing a measurable ancillary statistic `A : Ω → V` with a measurable map
`f : V → W` preserves `IsAncillaryFamily`. -/
theorem IsAncillaryFamily.comp {Θ Ω V W : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    [MeasurableSpace W] {P : Θ → Measure Ω} {A : Ω → V} (h : IsAncillaryFamily P A)
    (hA : Measurable A) {f : V → W} (hf : Measurable f) :
    IsAncillaryFamily P (f ∘ A) := by
  intro θ₁ θ₂
  rw [← Measure.map_map hf hA, ← Measure.map_map hf hA, h θ₁ θ₂]

/-- Any constant map `fun _ ↦ v` is ancillary for any family of probability measures. -/
theorem isAncillaryFamily_const {Θ Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)] (v : V) :
    IsAncillaryFamily P (fun _ ↦ v) := by
  intro θ₁ θ₂
  simp [Measure.map_const]

/-- On a subsingleton parameter space `Θ`, every statistic is ancillary. -/
theorem isAncillaryFamily_of_subsingleton {Θ Ω V : Type*} [Subsingleton Θ] [MeasurableSpace Ω]
    [MeasurableSpace V] (P : Θ → Measure Ω) (A : Ω → V) :
    IsAncillaryFamily P A :=
  fun θ₁ θ₂ ↦ by rw [Subsingleton.elim θ₁ θ₂]

end Ancillary

/-! ### Parameter-invariant conditional expectation and Neyman–Fisher factorization -/

section InvariantCondExp

/-- **Parameter-invariant conditional expectation** (sufficiency of `T : Ω → S` with respect to
an auxiliary statistic `A : Ω → V`): for every measurable event `B : Set V`, there exists a
single parameter-free measurable function `g : S → ℝ` such that `g ∘ T` is a `P θ`-almost
everywhere version of `(P θ)[(A ⁻¹' B).indicator 1 | comap T]` for every `θ : Θ`. -/
@[expose] def HasInvariantCondExp {Θ Ω S V : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace V] (P : Θ → Measure Ω) (T : Ω → S) (A : Ω → V) : Prop :=
  ∀ B : Set V, MeasurableSet B →
    ∃ g : S → ℝ, Measurable g ∧
      ∀ θ, (P θ)[(A ⁻¹' B).indicator (1 : Ω → ℝ) |
        MeasurableSpace.comap T inferInstance] =ᵐ[P θ] g ∘ T

/-- Unapplied definitional equality for `HasInvariantCondExp`. -/
theorem hasInvariantCondExp_def {Θ Ω S V : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace V] (P : Θ → Measure Ω) (T : Ω → S) (A : Ω → V) :
    HasInvariantCondExp P T A =
      (∀ B : Set V, MeasurableSet B →
        ∃ g : S → ℝ, Measurable g ∧
          ∀ θ, (P θ)[(A ⁻¹' B).indicator (1 : Ω → ℝ) |
            MeasurableSpace.comap T inferInstance] =ᵐ[P θ] g ∘ T) := by
  rfl

/-- Characterization of `HasInvariantCondExp`. -/
@[simp, grind =]
theorem hasInvariantCondExp_iff {Θ Ω S V : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace V] {P : Θ → Measure Ω} {T : Ω → S} {A : Ω → V} :
    HasInvariantCondExp P T A ↔
      ∀ B : Set V, MeasurableSet B →
        ∃ g : S → ℝ, Measurable g ∧
          ∀ θ, (P θ)[(A ⁻¹' B).indicator (1 : Ω → ℝ) |
            MeasurableSpace.comap T inferInstance] =ᵐ[P θ] g ∘ T := by
  rfl

/-- A sufficient statistic `T` in the canonical sense `ProbabilityTheory.IsCondExpSufficient`
has parameter-invariant conditional expectations relative to every measurable statistic `A`. -/
theorem IsCondExpSufficient.hasInvariantCondExp {Θ Ω S V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace V] {P : Θ → Measure Ω} {T : Ω → S}
    (hT : IsCondExpSufficient P T) {A : Ω → V} (hA : Measurable A) :
    HasInvariantCondExp P T A := fun _ hB ↦
  hT.exists_measurable_condExp_indicator (hA hB)

/-- Post-composing `A : Ω → V` with a measurable map `f : V → W` preserves
`HasInvariantCondExp P T A`. -/
theorem HasInvariantCondExp.comp_right {Θ Ω S V W : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace V] [MeasurableSpace W]
    {P : Θ → Measure Ω} {T : Ω → S} {A : Ω → V}
    (h : HasInvariantCondExp P T A) {f : V → W} (hf : Measurable f) :
    HasInvariantCondExp P T (f ∘ A) := by
  intro C hC
  exact h (f ⁻¹' C) (hf hC)

/-- On a subsingleton parameter space `Θ`, every pair `(T, A)` satisfies
`HasInvariantCondExp P T A` by the Doob–Dynkin factorization of `comap T`-strongly measurable
conditional expectations. -/
theorem hasInvariantCondExp_of_subsingleton {Θ Ω S V : Type*} [Subsingleton Θ]
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace V]
    (P : Θ → Measure Ω) (T : Ω → S) (A : Ω → V) :
    HasInvariantCondExp P T A := by
  intro B _
  by_cases hΘ : Nonempty Θ
  · obtain ⟨θ₀⟩ := hΘ
    obtain ⟨g, hg_sm, heq⟩ :=
      (stronglyMeasurable_condExp (μ := P θ₀)
        (m := MeasurableSpace.comap T inferInstance)
        (f := (A ⁻¹' B).indicator (1 : Ω → ℝ))).exists_eq_measurable_comp
    refine ⟨g, hg_sm.measurable, fun θ ↦ ?_⟩
    rw [Subsingleton.elim θ θ₀]
    exact EventuallyEq.of_eq heq
  · refine ⟨0, measurable_const, fun θ ↦ (hΘ ⟨θ⟩).elim⟩

private lemma indicator_one_nonneg {Ω : Type*} (s : Set Ω) (ω : Ω) :
    0 ≤ s.indicator (1 : Ω → ℝ) ω :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω

private lemma indicator_one_le_one {Ω : Type*} (s : Set Ω) (ω : Ω) :
    s.indicator (1 : Ω → ℝ) ω ≤ 1 := by
  by_cases hω : ω ∈ s <;> simp [hω]

private lemma integrable_comp_of_isFiniteMeasure_withDensity {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P₀ : Measure Ω} {T : Ω → S} (hT : Measurable T)
    {L : S → ℝ} (hL : Measurable L) (hL_nn : ∀ s, 0 ≤ L s)
    [IsFiniteMeasure (P₀.withDensity (fun ω ↦ ENNReal.ofReal (L (T ω))))] :
    Integrable (fun ω ↦ L (T ω)) P₀ := by
  refine ⟨(hL.comp hT).aestronglyMeasurable, ?_⟩
  have huniv :
      (P₀.withDensity (fun ω ↦ ENNReal.ofReal (L (T ω)))) Set.univ < ∞ :=
    measure_lt_top _ Set.univ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  refine (lintegral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans_lt huniv
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hL_nn (T ω))]

/-- **Invariance of conditional probabilities under `T`-measurable Radon–Nikodym tilting**: if
`P₀` is a finite measure on `Ω`,
`Q = P₀.withDensity (fun ω ↦ ENNReal.ofReal (L (T ω)))` is a finite measure weighted by a
nonnegative measurable function of `T`, and `g ∘ T` is a `P₀`-almost everywhere version of
`P₀[(A ⁻¹' B).indicator 1 | comap T]`, then `g ∘ T` is also a `Q`-almost everywhere version
of `Q[(A ⁻¹' B).indicator 1 | comap T]`. -/
theorem condExp_indicator_withDensity_comp_ae_eq {Ω S V : Type*} [mΩ : MeasurableSpace Ω]
    [mS : MeasurableSpace S] [MeasurableSpace V] {P₀ : Measure Ω} [IsFiniteMeasure P₀]
    {T : Ω → S} {A : Ω → V} (hT : Measurable T) (hA : Measurable A)
    {L : S → ℝ} (hL : Measurable L) (hL_nn : ∀ s, 0 ≤ L s)
    [IsFiniteMeasure (P₀.withDensity (fun ω ↦ ENNReal.ofReal (L (T ω))))]
    {B : Set V} (hB : MeasurableSet B) {g : S → ℝ} (hg : Measurable g)
    (hP₀ :
      P₀[(A ⁻¹' B).indicator (1 : Ω → ℝ) | MeasurableSpace.comap T mS] =ᵐ[P₀]
        g ∘ T) :
    (P₀.withDensity
        (fun ω ↦ ENNReal.ofReal (L (T ω))))[(A ⁻¹' B).indicator (1 : Ω → ℝ) |
      MeasurableSpace.comap T mS] =ᵐ[P₀.withDensity (fun ω ↦ ENNReal.ofReal (L (T ω)))]
      g ∘ T := by
  -- Step 1: Establish integrability and L∞ bounds under P₀ and Q.
  set fB : Ω → ℝ := (A ⁻¹' B).indicator (1 : Ω → ℝ)
  set ρ : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (L (T ω))
  set Q : Measure Ω := P₀.withDensity ρ
  have hm : MeasurableSpace.comap T mS ≤ mΩ := hT.comap_le
  have hρ_meas : Measurable ρ := ENNReal.measurable_ofReal.comp (hL.comp hT)
  have hfB_meas : MeasurableSet (A ⁻¹' B) := hA hB
  have hfB_int_P₀ : Integrable fB P₀ := (integrable_const (1 : ℝ)).indicator hfB_meas
  have hfB_int_Q : Integrable fB Q := (integrable_const (1 : ℝ)).indicator hfB_meas
  have hLT_int : Integrable (fun ω ↦ L (T ω)) P₀ :=
    integrable_comp_of_isFiniteMeasure_withDensity hT hL hL_nn
  have hLT_sm : StronglyMeasurable[MeasurableSpace.comap T mS] (fun ω ↦ L (T ω)) :=
    (hL.comp (comap_measurable T)).stronglyMeasurable
  have hLTI_int : Integrable ((fun ω ↦ L (T ω)) * fB) P₀ := by
    refine hLT_int.mono'
      ((hL.comp hT).mul (measurable_const.indicator hfB_meas)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simp only [fB, Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hL_nn (T ω)),
      abs_of_nonneg (indicator_one_nonneg (A ⁻¹' B) ω)]
    exact mul_le_of_le_one_right (hL_nn (T ω)) (indicator_one_le_one (A ⁻¹' B) ω)
  have hg_nonneg_P₀ : 0 ≤ᵐ[P₀] g ∘ T :=
    (condExp_nonneg (ae_of_all _ (indicator_one_nonneg (A ⁻¹' B)))).trans_eq hP₀
  have hg_le_one_P₀ : g ∘ T ≤ᵐ[P₀] fun _ ↦ (1 : ℝ) := by
    have hle :=
      condExp_mono (m := MeasurableSpace.comap T mS) hfB_int_P₀ (integrable_const (1 : ℝ))
        (ae_of_all _ (indicator_one_le_one (A ⁻¹' B)))
    rw [condExp_const hm (1 : ℝ)] at hle
    exact hP₀.symm.trans_le hle
  have hg_bdd_P₀ : ∀ᵐ ω ∂P₀, ‖(g ∘ T) ω‖ ≤ 1 := by
    filter_upwards [hg_nonneg_P₀, hg_le_one_P₀] with ω h0 h1
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hg_bdd_Q : ∀ᵐ ω ∂Q, ‖(g ∘ T) ω‖ ≤ 1 :=
    (withDensity_absolutelyContinuous P₀ ρ) hg_bdd_P₀
  have hgT_int_Q : Integrable (g ∘ T) Q :=
    (integrable_const (1 : ℝ)).mono' (hg.comp hT).aestronglyMeasurable hg_bdd_Q
  -- Step 2: Pull L ∘ T inside the P₀-conditional expectation.
  have hpulled :
      P₀[(fun ω ↦ L (T ω)) * fB | MeasurableSpace.comap T mS] =ᵐ[P₀]
        fun ω ↦ L (T ω) * g (T ω) := by
    refine (condExp_mul_of_stronglyMeasurable_left hLT_sm hLTI_int hfB_int_P₀).trans ?_
    filter_upwards [hP₀] with ω hω
    simp only [Pi.mul_apply, Function.comp_apply] at hω ⊢
    rw [hω]
  -- Step 3: Verify the characterizing set-integral identity under Q.
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hfB_int_Q
    (fun _ _ _ ↦ hgT_int_Q.integrableOn) (fun E hE _ ↦ ?_)
    (hg.comp (comap_measurable T)).stronglyMeasurable.aestronglyMeasurable).symm
  have hE₀ : MeasurableSet E := hm E hE
  dsimp only [Q]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hρ_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (g ∘ T) hE₀,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hρ_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) fB hE₀]
  have hleft : ∫ ω in E, (ρ ω).toReal • (g ∘ T) ω ∂P₀ =
      ∫ ω in E, P₀[(fun ω' ↦ L (T ω')) * fB | MeasurableSpace.comap T mS] ω ∂P₀ := by
    refine setIntegral_congr_ae hE₀ ?_
    filter_upwards [hpulled] with ω hω _
    simp only [ρ, Function.comp_apply, ENNReal.toReal_ofReal (hL_nn (T ω)), smul_eq_mul]
    exact hω.symm
  have hright : ∫ ω in E, (ρ ω).toReal • fB ω ∂P₀ =
      ∫ ω in E, ((fun ω' ↦ L (T ω')) * fB) ω ∂P₀ := by
    refine setIntegral_congr_ae hE₀ (ae_of_all _ fun ω _ ↦ ?_)
    simp only [ρ, Pi.mul_apply, ENNReal.toReal_ofReal (hL_nn (T ω)), smul_eq_mul]
  rw [hleft, hright, setIntegral_condExp hm hLTI_int hE]

/-- **Factorization criterion for `HasInvariantCondExp`**: if every `P θ` is a finite measure
with Radon–Nikodym density `ENNReal.ofReal (L (T ω))` with respect to a common finite
reference measure `P_ref`, where `L : S → ℝ` is measurable and nonnegative, then
`HasInvariantCondExp P T A` holds for every measurable `A : Ω → V`. -/
theorem hasInvariantCondExp_of_withDensity_comp {Θ Ω S V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace V] {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)]
    {T : Ω → S} {A : Ω → V} (hT : Measurable T) (hA : Measurable A)
    (P_ref : Measure Ω) [IsFiniteMeasure P_ref]
    (hfact : ∀ θ, ∃ L : S → ℝ, Measurable L ∧ (∀ s, 0 ≤ L s) ∧
      P θ = P_ref.withDensity (fun ω ↦ ENNReal.ofReal (L (T ω)))) :
    HasInvariantCondExp P T A := by
  intro B hB
  obtain ⟨g, hg_sm, heq⟩ :=
    (stronglyMeasurable_condExp (μ := P_ref) (m := MeasurableSpace.comap T inferInstance)
      (f := (A ⁻¹' B).indicator (1 : Ω → ℝ))).exists_eq_measurable_comp
  refine ⟨g, hg_sm.measurable, fun θ ↦ ?_⟩
  obtain ⟨L, hL, hL_nn, hPθ⟩ := hfact θ
  have hfin : IsFiniteMeasure (P_ref.withDensity (fun ω ↦ ENNReal.ofReal (L (T ω)))) := by
    rw [← hPθ]; infer_instance
  simpa only [← hPθ] using
    condExp_indicator_withDensity_comp_ae_eq hT hA hL hL_nn hB hg_sm.measurable
      (EventuallyEq.of_eq heq)

/-- **Neyman–Fisher factorization criterion over an arbitrary dominating measure `μ`**: if each
`P θ` is a finite measure of the form
`μ.withDensity (fun ω ↦ ENNReal.ofReal (L θ (T ω) * h ω))` for measurable `L θ ≥ 0` and
`h ≥ 0`, and there exists a base parameter `θ₀ : Θ` whose factor `L θ₀` is strictly
positive everywhere on `S`, then `HasInvariantCondExp P T A` holds for every measurable
`A : Ω → V` (even when `μ` is infinite, such as Lebesgue measure on `ℝⁿ`). -/
theorem hasInvariantCondExp_of_factorization_pos {Θ Ω S V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace V] {P : Θ → Measure Ω} [∀ θ, IsFiniteMeasure (P θ)]
    {T : Ω → S} {A : Ω → V} (hT : Measurable T) (hA : Measurable A)
    (μ : Measure Ω) {h : Ω → ℝ} (hh : Measurable h) (hh_nn : ∀ ω, 0 ≤ h ω)
    {L : Θ → S → ℝ} (hL : ∀ θ, Measurable (L θ)) (hL_nn : ∀ θ s, 0 ≤ L θ s)
    (hP : ∀ θ, P θ = μ.withDensity (fun ω ↦ ENNReal.ofReal (L θ (T ω) * h ω)))
    (θ₀ : Θ) (hpos : ∀ s, 0 < L θ₀ s) :
    HasInvariantCondExp P T A := by
  refine hasInvariantCondExp_of_withDensity_comp hT hA (P θ₀) fun θ ↦ ?_
  refine ⟨fun s ↦ L θ s / L θ₀ s, (hL θ).div (hL θ₀),
    fun s ↦ div_nonneg (hL_nn θ s) (hpos s).le, ?_⟩
  have hmul := withDensity_mul μ
    (f := fun ω ↦ ENNReal.ofReal (L θ₀ (T ω) * h ω))
    (g := fun ω ↦ ENNReal.ofReal (L θ (T ω) / L θ₀ (T ω)))
    (by fun_prop) (by fun_prop)
  rw [hP θ, hP θ₀]
  refine Eq.trans ?_ hmul
  congr 1
  ext ω
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (mul_nonneg (hL_nn θ₀ (T ω)) (hh_nn ω))]
  congr 1
  have hne : L θ₀ (T ω) ≠ 0 := (hpos (T ω)).ne'
  field_simp [hne]

end InvariantCondExp

/-! ### Basu's theorem and dominated-subfamily extensions -/

section Basu

/-- **Basu's theorem under subfamily domination**: if `T : Ω → S` and `A : Ω → V` are
measurable statistics on a family of probability measures `P : Θ → Measure Ω`, `T` is complete
on a subfamily `Θ₀ : Set Θ` and sufficient with respect to `A` (`HasInvariantCondExp P T A`),
`A` is ancillary (`IsAncillaryFamily P A`), and every induced law `(P θ).map T` is absolutely
continuous with respect to `(P θ₀).map T` for some `θ₀ ∈ Θ₀`, then `T` and `A` are
independent under `P θ`. -/
theorem basu_indepFun_of_dominated {Θ Ω S V : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace V] {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} {A : Ω → V} {Θ₀ : Set Θ} (hT : Measurable T) (hA : Measurable A)
    (hcomp : IsCompleteFamily (fun θ : Θ₀ ↦ (P θ.val).map T))
    (hanc : IsAncillaryFamily P A) (hsuff : HasInvariantCondExp P T A)
    (hdom : ∀ θ, ∃ θ₀ ∈ Θ₀, (P θ).map T ≪ (P θ₀).map T) (θ : Θ) :
    IndepFun T A (P θ) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro C B hC hB
  -- Step 1: Center the parameter-free conditional probability g by the constant marginal pB.
  set pB : ℝ := (P θ).real (A ⁻¹' B)
  have hpB_eq : ∀ θ', (P θ').real (A ⁻¹' B) = pB := fun θ' ↦
    hanc.measureReal_preimage_eq hA hB θ' θ
  obtain ⟨g, hg, hg_cond⟩ := hsuff B hB
  let d : S → ℝ := fun s ↦ g s - pB
  have hmap_prob : ∀ θ', IsProbabilityMeasure ((P θ').map T) := fun _ ↦
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  have hg_int_map : ∀ θ', Integrable g ((P θ').map T) := fun θ' ↦
    (integrable_map_measure hg.aestronglyMeasurable hT.aemeasurable).mpr
      (integrable_condExp.congr (hg_cond θ'))
  have hd_int : ∀ θ₀ : Θ₀, Integrable d ((P θ₀.val).map T) := fun θ₀ ↦ by
    have := hmap_prob θ₀.val
    exact (hg_int_map θ₀.val).sub (integrable_const pB)
  have hd_zero : ∀ θ₀ : Θ₀, ∫ s, d s ∂((P θ₀.val).map T) = 0 := fun θ₀ ↦ by
    have := hmap_prob θ₀.val
    have hcg : ∫ ω, g (T ω) ∂(P θ₀.val) =
        ∫ ω, (P θ₀.val)[(A ⁻¹' B).indicator (1 : Ω → ℝ) |
          MeasurableSpace.comap T inferInstance] ω ∂(P θ₀.val) :=
      integral_congr_ae (hg_cond θ₀.val).symm
    have hcond_int :
        ∫ ω, (P θ₀.val)[(A ⁻¹' B).indicator (1 : Ω → ℝ) |
          MeasurableSpace.comap T inferInstance] ω ∂(P θ₀.val) =
        (P θ₀.val).real (A ⁻¹' B) := by
      rw [integral_condExp hT.comap_le, integral_indicator (hA hB)]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    rw [integral_sub (hg_int_map θ₀.val) (integrable_const pB),
      integral_map hT.aemeasurable hg.aestronglyMeasurable, hcg, hcond_int,
      hpB_eq θ₀.val, integral_const, probReal_univ, one_smul, sub_self]
  -- Step 2: Apply completeness on Θ₀ and domination to deduce g ∘ T = pB a.e. under P θ.
  obtain ⟨θ₀, hθ₀, hll⟩ := hdom θ
  have hd_ae_θ₀ : d =ᵐ[(P θ₀).map T] 0 :=
    hcomp.ae_eq_zero hd_int hd_zero ⟨θ₀, hθ₀⟩
  have hd_ae_θ : d =ᵐ[(P θ).map T] 0 := hll.ae_eq hd_ae_θ₀
  have hgT_ae : g ∘ T =ᵐ[P θ] fun _ ↦ pB := by
    have hpb := ae_of_ae_map hT.aemeasurable hd_ae_θ
    filter_upwards [hpb] with ω hω
    exact sub_eq_zero.mp hω
  have hcond_const :
      (P θ)[(A ⁻¹' B).indicator (1 : Ω → ℝ) |
          MeasurableSpace.comap T inferInstance] =ᵐ[P θ] fun _ ↦ pB :=
    (hg_cond θ).trans hgT_ae
  -- Step 3: Integrate over T ⁻¹' C to verify factorization of probabilities.
  have hfB_int : Integrable ((A ⁻¹' B).indicator (1 : Ω → ℝ)) (P θ) :=
    (integrable_const (1 : ℝ)).indicator (hA hB)
  have hTC_mT :
      MeasurableSet[MeasurableSpace.comap T inferInstance] (T ⁻¹' C) := ⟨C, hC, rfl⟩
  have hreal_eq : (P θ).real (T ⁻¹' C ∩ A ⁻¹' B) = (P θ).real (T ⁻¹' C) * pB := by
    have h1 : ∫ ω in T ⁻¹' C, (A ⁻¹' B).indicator (1 : Ω → ℝ) ω ∂(P θ) =
        (P θ).real (T ⁻¹' C ∩ A ⁻¹' B) := by
      rw [setIntegral_indicator (hA hB)]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    have h2 : ∫ ω in T ⁻¹' C,
        (P θ)[(A ⁻¹' B).indicator (1 : Ω → ℝ) |
          MeasurableSpace.comap T inferInstance] ω ∂(P θ) =
        (P θ).real (T ⁻¹' C) * pB := by
      rw [setIntegral_congr_ae (hT hC) (hcond_const.mono fun _ hω _ ↦ hω),
        setIntegral_const, smul_eq_mul]
    rw [← h1, ← setIntegral_condExp hT.comap_le hfB_int hTC_mT, h2]
  simp only [pB, measureReal_def] at hreal_eq
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P θ) (T ⁻¹' C ∩ A ⁻¹' B)),
    ← ENNReal.ofReal_toReal (measure_ne_top (P θ) (T ⁻¹' C)),
    ← ENNReal.ofReal_toReal (measure_ne_top (P θ) (A ⁻¹' B)),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, hreal_eq]

/-- **Basu's theorem under ambient absolute continuity**: if `T : Ω → S` is complete on a
subfamily `Θ₀ : Set Θ` such that every `P θ` is absolutely continuous with respect to `P θ₀`
for some `θ₀ ∈ Θ₀`, `A : Ω → V` is ancillary, and `HasInvariantCondExp P T A` holds,
then `T` and `A` are independent under `P θ`. -/
theorem basu_indepFun_of_absolutelyContinuous {Θ Ω S V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace V] {P : Θ → Measure Ω}
    [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} {A : Ω → V} {Θ₀ : Set Θ} (hT : Measurable T) (hA : Measurable A)
    (hcomp : IsCompleteFamily (fun θ : Θ₀ ↦ (P θ.val).map T))
    (hanc : IsAncillaryFamily P A) (hsuff : HasInvariantCondExp P T A)
    (hdom : ∀ θ, ∃ θ₀ ∈ Θ₀, P θ ≪ P θ₀) (θ : Θ) :
    IndepFun T A (P θ) :=
  basu_indepFun_of_dominated hT hA hcomp hanc hsuff
    (fun θ' ↦ by
      obtain ⟨θ₀, hθ₀, hll⟩ := hdom θ'
      exact ⟨θ₀, hθ₀, hll.map hT⟩) θ

/-- **Basu's theorem** (Basu, 1955): if `T : Ω → S` is a complete sufficient statistic
(`IsCompleteFamily (fun θ ↦ (P θ).map T)` and `HasInvariantCondExp P T A`) and `A : Ω → V`
is a measurable ancillary statistic (`IsAncillaryFamily P A`) for a family of probability
measures `P : Θ → Measure Ω`, then `T` and `A` are independent under `P θ` for every
`θ : Θ`. -/
theorem basu_indepFun_of_invariantCondExp {Θ Ω S V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace V] {P : Θ → Measure Ω}
    [∀ θ, IsProbabilityMeasure (P θ)] {T : Ω → S} {A : Ω → V}
    (hT : Measurable T) (hA : Measurable A)
    (hcomp : IsCompleteFamily (fun θ ↦ (P θ).map T))
    (hanc : IsAncillaryFamily P A) (hsuff : HasInvariantCondExp P T A) (θ : Θ) :
    IndepFun T A (P θ) :=
  basu_indepFun_of_dominated (Θ₀ := Set.univ) hT hA
    (fun g hint hzero θ₀ ↦
      hcomp g (fun θ' ↦ hint ⟨θ', trivial⟩) (fun θ' ↦ hzero ⟨θ', trivial⟩) θ₀.val)
    hanc hsuff (fun θ' ↦ ⟨θ', trivial, Measure.AbsolutelyContinuous.rfl⟩) θ

/-- **Basu's theorem for canonical sufficient statistics** (`IsCondExpSufficient`): if
`T : Ω → S` is complete and sufficient for `P`, and `A : Ω → V` is a measurable ancillary
statistic (`IsAncillaryFamily P A`), then `T` and `A` are independent under every `P θ`. -/
theorem basu_indepFun_of_isCondExpSufficient {Θ Ω S V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace V] {P : Θ → Measure Ω}
    [∀ θ, IsProbabilityMeasure (P θ)] {T : Ω → S} {A : Ω → V} (hA : Measurable A)
    (hcomp : IsCompleteFamily (fun θ ↦ (P θ).map T))
    (hanc : IsAncillaryFamily P A) (hsuff : IsCondExpSufficient P T) (θ : Θ) :
    IndepFun T A (P θ) :=
  basu_indepFun_of_invariantCondExp hsuff.measurable hA hcomp hanc
    (hsuff.hasInvariantCondExp hA) θ

end Basu

/-! ### Gaussian location completeness and positive/negative Basu witnesses -/

section Witnesses

private lemma gaussianPDFReal_eq_mul_exp (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal μ v x =
      gaussianPDFReal 0 v x * (Real.exp (-μ ^ 2 / (2 * v)) * Real.exp ((μ / v) * x)) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hv_ne : (v : ℝ) ≠ 0 := hv_pos.ne'
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only
  rw [← Real.exp_add, mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  congr 2
  field_simp [hv_ne]
  ring

private lemma gaussianReal_eq_withDensity_zero (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal μ v =
      (gaussianReal 0 v).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-μ ^ 2 / (2 * v)) * Real.exp ((μ / v) * x))) := by
  rw [gaussianReal_of_var_ne_zero μ hv, gaussianReal_of_var_ne_zero 0 hv,
    ← withDensity_mul volume (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  simp only [Pi.mul_apply, gaussianPDF_def,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 v x)]
  rw [gaussianPDFReal_eq_mul_exp μ hv x]

/-- **Completeness of the Gaussian location family**: for any nonzero variance `v : ℝ≥0`, the
family `fun μ : ℝ ↦ gaussianReal μ v` on `ℝ` is complete. -/
theorem isCompleteFamily_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) :
    IsCompleteFamily (fun μ : ℝ ↦ gaussianReal μ v) := by
  intro g hint hzero μ
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hv_ne : (v : ℝ) ≠ 0 := hv_pos.ne'
  by_cases hg_meas : AEStronglyMeasurable g (gaussianReal 0 v)
  · have h_exp : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
        Integrable (fun x ↦ g x * Real.exp (t * x)) (gaussianReal 0 v) ∧
          ∫ x, g x * Real.exp (t * x) ∂(gaussianReal 0 v) = 0 := by
      intro t _
      let m : ℝ := t * v
      have hm_div : m / v = t := mul_div_cancel_right₀ t hv_ne
      let c : ℝ := Real.exp (-m ^ 2 / (2 * v))
      have hc_pos : 0 < c := Real.exp_pos _
      let w : ℝ → ℝ := fun x ↦ c * Real.exp (t * x)
      have hw_nn : ∀ x, 0 ≤ w x := fun _ ↦ mul_nonneg hc_pos.le (Real.exp_pos _).le
      have hlaw :
          gaussianReal m v = (gaussianReal 0 v).withDensity (fun x ↦ ENNReal.ofReal (w x)) := by
        simpa only [w, c, hm_div] using gaussianReal_eq_withDensity_zero m hv
      have hint_w : Integrable (fun x ↦ w x * g x) (gaussianReal 0 v) := by
        have hi : Integrable g (gaussianReal m v) := hint m
        rw [hlaw, integrable_withDensity_iff (f := fun x ↦ ENNReal.ofReal (w x)) (by fun_prop)
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hi
        refine hi.congr (ae_of_all _ fun x ↦ ?_)
        simp [ENNReal.toReal_ofReal (hw_nn x), mul_comm]
      have hint_t : Integrable (fun x ↦ g x * Real.exp (t * x)) (gaussianReal 0 v) := by
        refine (hint_w.const_mul c⁻¹).congr (ae_of_all _ fun x ↦ ?_)
        dsimp only [w]
        have hring :
            c⁻¹ * (c * Real.exp (t * x) * g x) = (c⁻¹ * c) * (g x * Real.exp (t * x)) := by
          ring
        rw [hring, inv_mul_cancel₀ hc_pos.ne', one_mul]
      refine ⟨hint_t, ?_⟩
      have hz : ∫ s, g s ∂(gaussianReal m v) = 0 := hzero m
      rw [hlaw, integral_withDensity_eq_integral_toReal_smul
        (f := fun x ↦ ENNReal.ofReal (w x)) (by fun_prop)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hz
      have hz' : c * ∫ x, g x * Real.exp (t * x) ∂(gaussianReal 0 v) = 0 := by
        rw [← integral_const_mul]
        refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hz
        simp only [w, ENNReal.toReal_ofReal (hw_nn x), smul_eq_mul]
        ring
      exact (mul_eq_zero.mp hz').resolve_left hc_pos.ne'
    have hae0 : g =ᵐ[gaussianReal 0 v] 0 :=
      ae_eq_zero_of_integral_exp_mul_eq_zero hg_meas (by norm_num : (-1 : ℝ) < 1)
        (fun t ht ↦ (h_exp t ht).1) (fun t ht ↦ (h_exp t ht).2)
    have hac : gaussianReal μ v ≪ gaussianReal 0 v := by
      rw [gaussianReal_eq_withDensity_zero μ hv]
      exact withDensity_absolutelyContinuous _ _
    exact hac.ae_eq hae0
  · exfalso
    apply hg_meas
    have hmeas_μ : AEStronglyMeasurable g (gaussianReal μ v) := (hint μ).aestronglyMeasurable
    have hac0 : gaussianReal 0 v ≪ gaussianReal μ v := by
      rw [gaussianReal_eq_withDensity_zero μ hv]
      refine withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      exact (ENNReal.ofReal_pos.mpr
        (mul_pos (Real.exp_pos _) (Real.exp_pos _))).ne'
    exact hmeas_μ.mono_ac hac0

/-- **Positive Basu witness on the bivariate Gaussian location family**: for every `μ : ℝ`,
under the product law `(gaussianReal μ 1).prod (gaussianReal μ 1)` on `ℝ × ℝ`, the complete
sufficient sum `fun x ↦ x.1 + x.2` and the location-ancillary difference `fun x ↦ x.1 - x.2`
are independent, proved directly from `basu_indepFun_of_invariantCondExp`. -/
theorem indepFun_add_sub_prod_gaussianReal (μ : ℝ) :
    IndepFun (fun x : ℝ × ℝ ↦ x.1 + x.2) (fun x : ℝ × ℝ ↦ x.1 - x.2)
      ((gaussianReal μ 1).prod (gaussianReal μ 1)) := by
  let P : ℝ → Measure (ℝ × ℝ) := fun m ↦ (gaussianReal m 1).prod (gaussianReal m 1)
  let T : ℝ × ℝ → ℝ := fun x ↦ x.1 + x.2
  let A : ℝ × ℝ → ℝ := fun x ↦ x.1 - x.2
  have hT : Measurable T := measurable_fst.add measurable_snd
  have hA : Measurable A := measurable_fst.sub measurable_snd
  have hfst : ∀ m : ℝ, HasLaw Prod.fst (gaussianReal m 1) (P m) := fun m ↦
    ⟨measurable_fst.aemeasurable, by simp [P, Measure.map_fst_prod]⟩
  have hsnd : ∀ m : ℝ, HasLaw Prod.snd (gaussianReal m 1) (P m) := fun m ↦
    ⟨measurable_snd.aemeasurable, by simp [P, Measure.map_snd_prod]⟩
  have hmapT : ∀ m : ℝ, (P m).map T = gaussianReal (2 * m) 2 := by
    intro m
    have hind : IndepFun Prod.fst Prod.snd (P m) :=
      indepFun_prod (X := id) (Y := id) measurable_id measurable_id
    have hsum := gaussianReal_add_gaussianReal_of_indepFun hind (hfst m) (hsnd m)
    have h2m : m + m = 2 * m := by ring
    have h2v : (1 : ℝ≥0) + 1 = 2 := by norm_num
    simpa only [Pi.add_def, T, h2m, h2v] using hsum
  have hmapA : ∀ m : ℝ, (P m).map A = gaussianReal 0 2 := by
    intro m
    have hnsnd : HasLaw (-Prod.snd) (gaussianReal (-m) 1) (P m) := gaussianReal_neg (hsnd m)
    have hind : IndepFun Prod.fst (-Prod.snd) (P m) :=
      indepFun_prod (X := id) (Y := Neg.neg) measurable_id measurable_neg
    have hdiff := gaussianReal_add_gaussianReal_of_indepFun hind (hfst m) hnsnd
    have hfun : (Prod.fst + -Prod.snd : ℝ × ℝ → ℝ) = A := by
      ext x; simp [A, sub_eq_add_neg]
    have h2v : (1 : ℝ≥0) + 1 = 2 := by norm_num
    simpa only [hfun, add_neg_cancel, h2v] using hdiff
  have hcomp : IsCompleteFamily (fun m : ℝ ↦ (P m).map T) := by
    intro g hint hzero m
    have hcomp2 := isCompleteFamily_gaussianReal (v := 2) (by norm_num)
    have hint' : ∀ μ' : ℝ, Integrable g (gaussianReal μ' 2) := fun μ' ↦ by
      have h : Integrable g ((P (μ' / 2)).map T) := hint (μ' / 2)
      rw [hmapT (μ' / 2)] at h
      have hmul : 2 * (μ' / 2) = μ' := by ring
      rwa [hmul] at h
    have hzero' : ∀ μ' : ℝ, ∫ s, g s ∂(gaussianReal μ' 2) = 0 := fun μ' ↦ by
      have h : ∫ s, g s ∂((P (μ' / 2)).map T) = 0 := hzero (μ' / 2)
      rw [hmapT (μ' / 2)] at h
      have hmul : 2 * (μ' / 2) = μ' := by ring
      rwa [hmul] at h
    change g =ᵐ[(P m).map T] 0
    rw [hmapT m]
    exact hcomp2 g hint' hzero' (2 * m)
  have hanc : IsAncillaryFamily P A := fun m₁ m₂ ↦ by rw [hmapA m₁, hmapA m₂]
  have hsuff : HasInvariantCondExp P T A := by
    refine hasInvariantCondExp_of_withDensity_comp hT hA (P 0) fun m ↦ ?_
    refine ⟨fun s ↦ Real.exp (m * s - m ^ 2), by fun_prop, fun _ ↦ (Real.exp_pos _).le, ?_⟩
    have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
    dsimp only [P]
    rw [gaussianReal_eq_withDensity_zero m h1,
      prod_withDensity (by fun_prop) (by fun_prop)]
    congr 1
    ext x
    simp only [T, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      NNReal.coe_one, div_one, mul_one]
    congr 1
    rw [mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  exact basu_indepFun_of_invariantCondExp hT hA hcomp hanc hsuff μ

/-- **Sharpness of completeness in Basu's theorem**: on `Ω = Bool × Bool` with singleton
parameter space `Θ = Unit`, there exists a family of probability measures
`P : Unit → Measure (Bool × Bool)` for which `Prod.snd` is ancillary
(`IsAncillaryFamily P Prod.snd`) and `Prod.fst` has parameter-invariant conditional
expectations (`HasInvariantCondExp P Prod.fst Prod.snd`), yet `Prod.fst` is not complete and
`Prod.fst` and `Prod.snd` are not independent. -/
theorem exists_ancillary_invariantCondExp_not_indepFun :
    ∃ (P : Unit → Measure (Bool × Bool)),
      (∀ θ, IsProbabilityMeasure (P θ)) ∧
      IsAncillaryFamily P Prod.snd ∧
      HasInvariantCondExp P Prod.fst Prod.snd ∧
      ¬ IsCompleteFamily (fun θ : Unit ↦ (P θ).map Prod.fst) ∧
      ¬ IndepFun Prod.fst Prod.snd (P ()) := by
  let μ₀ : Measure (Bool × Bool) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (true, true) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (false, false)
  let P : Unit → Measure (Bool × Bool) := fun _ ↦ μ₀
  have hhalf_add : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
    rw [← mul_two, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have hprob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp [μ₀, hhalf_add]
  have hP_prob : ∀ θ : Unit, IsProbabilityMeasure (P θ) := fun _ ↦ hprob
  refine ⟨P, hP_prob, isAncillaryFamily_of_subsingleton P Prod.snd,
    hasInvariantCondExp_of_subsingleton P Prod.fst Prod.snd, ?_, ?_⟩
  · intro hcomp
    let g : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hg_meas : Measurable g := Measurable.of_discrete
    have : IsProbabilityMeasure (μ₀.map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hprob
    have hg_int : Integrable g (μ₀.map Prod.fst) := by
      refine (integrable_const (1 : ℝ)).mono' hg_meas.aestronglyMeasurable
        (ae_of_all _ fun b ↦ ?_)
      cases b <;> norm_num [g]
    have hg_zero : ∫ b, g b ∂(μ₀.map Prod.fst) = 0 := by
      rw [integral_map measurable_fst.aemeasurable hg_meas.aestronglyMeasurable]
      have hi1 : Integrable (fun ω : Bool × Bool ↦ g ω.1)
          ((2⁻¹ : ℝ≥0∞) • Measure.dirac (true, true)) :=
        (integrable_dirac (by norm_num [g])).smul_measure (by norm_num)
      have hi2 : Integrable (fun ω : Bool × Bool ↦ g ω.1)
          ((2⁻¹ : ℝ≥0∞) • Measure.dirac (false, false)) :=
        (integrable_dirac (by norm_num [g])).smul_measure (by norm_num)
      rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
        integral_dirac _ (true, true), integral_dirac _ (false, false)]
      simp [g, ENNReal.toReal_inv]
    have hae := hcomp g (fun _ ↦ hg_int) (fun _ ↦ hg_zero) ()
    have hpb := ae_of_ae_map measurable_fst.aemeasurable hae
    have hnull : μ₀ {ω : Bool × Bool | g ω.1 ≠ 0} = 0 := ae_iff.mp hpb
    have hpos : μ₀ {ω : Bool × Bool | g ω.1 ≠ 0} ≠ 0 := by
      simp [μ₀, g, Measure.dirac_apply' _ MeasurableSet.of_discrete, hhalf_add]
    exact hpos hnull
  · intro hind
    have heq := hind.measure_inter_preimage_eq_mul {true} {true}
      (measurableSet_singleton true) (measurableSet_singleton true)
    have hlhs : μ₀ (Prod.fst ⁻¹' {true} ∩ Prod.snd ⁻¹' {true}) = 2⁻¹ := by
      simp [μ₀, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    have hf1 : μ₀ (Prod.fst ⁻¹' {true}) = 2⁻¹ := by
      simp [μ₀, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    have hf2 : μ₀ (Prod.snd ⁻¹' {true}) = 2⁻¹ := by
      simp [μ₀, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    rw [hlhs, hf1, hf2] at heq
    have hreal := congr_arg ENNReal.toReal heq
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv] at hreal
    norm_num at hreal

end Witnesses

end ProbabilityTheory
