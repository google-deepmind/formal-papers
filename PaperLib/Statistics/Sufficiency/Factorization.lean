module

public import PaperLib.Probability.Decision.BlackwellComparison
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Probability.Distributions.Categorical.Basic

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Statistical Sufficiency, Discrete Fisher–Neyman Factorization, and Exponential Families

This module develops measure-theoretic statistical sufficiency via parameter-free Markov
reconstruction kernels, structural invariance properties, the discrete Fisher–Neyman factorization
theorem, and canonical discrete exponential-family sufficiency characterizations:

1. **Statistical sufficiency (`ProbabilityTheory.IsSufficientStatistic`)**: a measurable statistic
   $T : \Omega \to S$ is sufficient for a parametrized family of measures
   $P : \Theta \to \mathrm{Measure}\,\Omega$ if there exists a parameter-free Markov kernel
   $\kappa : \mathrm{Kernel}\,S\,\Omega$ reconstructing $P(\theta) = \kappa \circ_m (P(\theta)_* T)$
   for all $\theta \in \Theta$.
2. **Structural invariance and conditional-law characterization**: sufficiency of the identity map,
   invariance under measurable equivalences, left-invertible maps, and countable-domain injective
   reparametrizations (`ProbabilityTheory.IsSufficientStatistic.comp_of_injectiveOn`), equivalence
   with Blackwell sufficiency (`ProbabilityTheory.IsSufficientStatistic.isBlackwellSufficient`), and
   parameter-independence of conditional probabilities on fibers in the support of $T$
   (`ProbabilityTheory.IsSufficientStatistic.cond_eq_of_mem_support`).
3. **Discrete Fisher–Neyman factorization**: on any countable discrete sample space $\Omega$, if
   $P(\theta)\{\omega\} = h(\omega)\,g(\theta, T(\omega))$ with $h(\omega) < \infty$, then $T$ is
   sufficient for $P$ (`ProbabilityTheory.isSufficientStatistic_of_factorization`), constructed
   explicitly via normalized fiber sums of $h$.
4. **Canonical discrete exponential-family sufficiency**:
   - Sample sum sufficiency for i.i.d. Bernoulli trials
     (`ProbabilityTheory.isSufficientStatistic_sum_bernoulli`) and generalized Rademacher $\pm 1$
     trials (`ProbabilityTheory.isSufficientStatistic_sum_generalizedRademacher`).
   - Category-count vector sufficiency for i.i.d. categorical trials on the standard simplex
     (`ProbabilityTheory.isSufficientStatistic_counts_categorical`).
   - Necessary and sufficient injectivity criterion for scalar weighted sums of i.i.d. interior
     categorical trials (`ProbabilityTheory.isSufficientStatistic_weighted_categorical_iff`),
     together with a concrete non-sufficiency witness (`n = 2`, `I = Fin 3`, `w = ![-1, 0, 1]`)
     and a positive base-$(n + 1)$ scalar encoding witness
     (`ProbabilityTheory.isSufficientStatistic_base_encoding_categorical`).

## Main declarations

- `ProbabilityTheory.IsSufficientStatistic`: sufficiency predicate via Markov kernels, with
  `ProbabilityTheory.isSufficientStatistic_def` and `ProbabilityTheory.isSufficientStatistic_iff`.
- `ProbabilityTheory.isSufficientStatistic_id`,
  `ProbabilityTheory.IsSufficientStatistic.comp_param`,
  `ProbabilityTheory.IsSufficientStatistic.comp_leftInverse`,
  `ProbabilityTheory.IsSufficientStatistic.comp_equiv`,
  `ProbabilityTheory.IsSufficientStatistic.comp_of_injectiveOn`,
  `ProbabilityTheory.IsSufficientStatistic.comp_of_injective`,
  `ProbabilityTheory.IsSufficientStatistic.map_sampleSpace_of_injectiveOn`: structural invariance
  under reparametrization, postcomposition, and pushforward.
- `ProbabilityTheory.isBlackwellSufficient_map_iff_isSufficientStatistic`,
  `ProbabilityTheory.IsSufficientStatistic.isBlackwellSufficient`,
  `ProbabilityTheory.IsSufficientStatistic.isBlackwellSufficient_top`: bridge to Blackwell
  sufficiency (`ProbabilityTheory.IsBlackwellSufficient`).
- `ProbabilityTheory.IsSufficientStatistic.cond_eq_of_mem_support`: parameter-invariance of
  conditional probabilities `(P θ)[A | T ⁻¹' {t}]` on support atoms of `T`.
- `ProbabilityTheory.isSufficientStatistic_of_factorization`: discrete Fisher–Neyman factorization
  theorem on countable spaces.
- `ProbabilityTheory.isSufficientStatistic_sum_bernoulli`,
  `ProbabilityTheory.isSufficientStatistic_sum_generalizedRademacher`,
  `ProbabilityTheory.isSufficientStatistic_sum_generalizedRademacher_Ioo`,
  `ProbabilityTheory.isSufficientStatistic_counts_categorical`,
  `ProbabilityTheory.isSufficientStatistic_weighted_categorical_iff`,
  `ProbabilityTheory.not_isSufficientStatistic_weighted_fin3_fin2`,
  `ProbabilityTheory.isSufficientStatistic_base_encoding_categorical`: canonical discrete
  exponential-family sufficiency theorems and concrete witnesses.

## References

* Mark J. Meyer, *Sign and signed rank tests for paired functions*, arXiv:2509.24170 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Finset

namespace ProbabilityTheory

/-! ### Definition and characterization of statistical sufficiency -/

section Defs

variable {Θ Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- A statistic `T : Ω → S` is **sufficient** for a family of measures `P : Θ → Measure Ω` if
there exists a parameter-free Markov kernel `κ : Kernel S Ω` such that
`κ ∘ₘ ((P θ).map T) = P θ` for every `θ : Θ`. -/
@[expose] def IsSufficientStatistic (P : Θ → Measure Ω) (T : Ω → S) : Prop :=
  ∃ κ : Kernel S Ω, IsMarkovKernel κ ∧ ∀ θ : Θ, κ ∘ₘ ((P θ).map T) = P θ

/-- Definitional unfolding of `ProbabilityTheory.IsSufficientStatistic`. -/
lemma isSufficientStatistic_def (P : Θ → Measure Ω) (T : Ω → S) :
    IsSufficientStatistic P T =
      (∃ κ : Kernel S Ω, IsMarkovKernel κ ∧
        ∀ θ : Θ, κ ∘ₘ ((P θ).map T) = P θ) := rfl

/-- Characterization of `ProbabilityTheory.IsSufficientStatistic` via existence of a Markov
reconstruction kernel. -/
@[simp, grind =]
lemma isSufficientStatistic_iff {P : Θ → Measure Ω} {T : Ω → S} :
    IsSufficientStatistic P T ↔
      ∃ κ : Kernel S Ω, IsMarkovKernel κ ∧ ∀ θ : Θ, κ ∘ₘ ((P θ).map T) = P θ :=
  Iff.rfl

end Defs

/-! ### Private helpers for countable sets, left inverses, and fiber sums -/

section Helpers

private lemma measurable_of_eq_on_countable_compl {S Y : Type*}
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Y]
    {R : Set S} (hR : R.Countable) {f : S → Y} {c₀ : Y} (hf : ∀ t ∉ R, f t = c₀) :
    Measurable f := by
  intro B hB
  by_cases hc : c₀ ∈ B
  · have hpre : f ⁻¹' B = Rᶜ ∪ (R ∩ f ⁻¹' B) := by
      ext t
      simp only [mem_preimage, mem_union, mem_compl_iff, mem_inter_iff]
      by_cases ht : t ∈ R
      · simp [ht]
      · simp [ht, hf t ht, hc]
    rw [hpre]
    exact hR.measurableSet.compl.union (hR.mono inter_subset_left).measurableSet
  · have hsub : f ⁻¹' B ⊆ R := by
      intro t ht
      by_contra hnot
      exact hc (hf t hnot ▸ ht)
    exact (hR.mono hsub).measurableSet

private lemma exists_measurable_leftInvOn_of_countable {S S' : Type*}
    [MeasurableSpace S] [MeasurableSpace S'] [MeasurableSingletonClass S']
    {s : Set S} (hs : s.Countable) (hs_ne : s.Nonempty)
    {f : S → S'} (hf_inj : Set.InjOn f s) :
    ∃ g : S' → S, Measurable g ∧ ∀ a ∈ s, g (f a) = a := by
  classical
  obtain ⟨s₀, hs₀⟩ := hs_ne
  let g : S' → S := fun y ↦ if hy : ∃ a ∈ s, f a = y then hy.choose else s₀
  refine ⟨g, ?_, ?_⟩
  · refine measurable_of_eq_on_countable_compl (hs.image f) (c₀ := s₀) fun y hy ↦ ?_
    simp only [g, mem_image, not_exists, not_and] at hy ⊢
    exact dite_eq_right fun ⟨a, ha, hfa⟩ ↦ hy a ha hfa
  · intro a ha
    have hex : ∃ a' ∈ s, f a' = f a := ⟨a, ha, rfl⟩
    simp only [g, dite_eq_left hex]
    exact hf_inj hex.choose_spec.1 ha hex.choose_spec.2

private lemma comap_comp_map_eq {Ω S S' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace S']
    (κ : Kernel S Ω) {μ : Measure Ω} {T : Ω → S} (hT : Measurable T)
    {f : S → S'} (hf : Measurable f) {g : S' → S} (hg : Measurable g)
    (hgf : ∀ᵐ ω ∂μ, g (f (T ω)) = T ω) :
    (κ.comap g hg) ∘ₘ (μ.map (f ∘ T)) = κ ∘ₘ (μ.map T) := by
  rw [← Measure.map_map hf hT]
  ext A hA
  have hmeas_f : Measurable (fun a : S ↦ (κ.comap g hg) (f a) A) :=
    (Kernel.measurable_coe (κ.comap g hg) hA).comp hf
  rw [Measure.bind_apply hA (κ.comap g hg).aemeasurable,
    Measure.bind_apply hA κ.aemeasurable,
    lintegral_map (Kernel.measurable_coe (κ.comap g hg) hA) hf,
    lintegral_map hmeas_f hT,
    lintegral_map (Kernel.measurable_coe κ hA) hT]
  refine lintegral_congr_ae ?_
  filter_upwards [hgf] with ω hω
  simp [Kernel.comap_apply, hω]

private lemma measure_eq_tsum_range_fiber {Ω S : Type*}
    [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (μ : Measure Ω) {T : Ω → S} (hT : Measurable T)
    (f : S → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ s, f s ∂(μ.map T) = ∑' y : range T, (μ.map T) {y.val} * f y.val := by
  rw [lintegral_map hf hT]
  conv_lhs => rw [← Measure.restrict_univ (μ := μ)]
  have hunion : (univ : Set Ω) = ⋃ y ∈ range T, T ⁻¹' {y} := by
    ext ω
    simp [mem_range]
  rw [hunion, lintegral_biUnion (countable_range T)
    (fun y _ ↦ hT (measurableSet_singleton y))
    (fun y₁ _ y₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦
      hne (h₁.symm.trans h₂))]
  exact tsum_congr fun y ↦ by
    have hcongr : ∫⁻ ω in T ⁻¹' {y.val}, f (T ω) ∂μ =
        ∫⁻ _ in T ⁻¹' {y.val}, f y.val ∂μ :=
      setLIntegral_congr_fun (hT (measurableSet_singleton y.val))
        fun ω (hω : T ω = y.val) ↦ by rw [hω]
    rw [hcongr, setLIntegral_const, mul_comm, Measure.map_apply hT (measurableSet_singleton y.val)]

private lemma tsum_ennreal_eq_of_le_of_tsum_eq {α : Type*} {f g : α → ℝ≥0∞}
    (hle : ∀ a, g a ≤ f a) (hsum : ∑' a, g a = ∑' a, f a) (hg_top : ∑' a, g a ≠ ⊤) :
    ∀ a, g a = f a := by
  have hsub : ∑' a, (f a - g a) = 0 := by
    have hadd : ∑' a, (f a - g a) + ∑' a, g a = 0 + ∑' a, g a := by
      rw [← tsum_add]
      calc ∑' a, (f a - g a + g a)
          = ∑' a, f a := tsum_congr fun a ↦ tsub_add_cancel_of_le (hle a)
        _ = ∑' a, g a := hsum.symm
        _ = 0 + ∑' a, g a := (zero_add _).symm
    exact (ENNReal.add_left_inj hg_top).mp hadd
  rw [tsum_eq_zero_iff] at hsub
  intro a
  exact le_antisymm (hle a) (tsub_eq_zero_iff_le.mp (hsub a))

end Helpers

/-! ### Structural properties and Blackwell sufficiency bridge -/

section Structural

/-- The identity statistic `id : Ω → Ω` is sufficient for every family of measures. -/
theorem isSufficientStatistic_id {Θ Ω : Type*} [MeasurableSpace Ω] (P : Θ → Measure Ω) :
    IsSufficientStatistic P id :=
  ⟨Kernel.id, inferInstance, fun θ ↦ by simp⟩

/-- Reindexing the parameter space preserves statistical sufficiency. -/
theorem IsSufficientStatistic.comp_param {Θ Θ' Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Θ → Measure Ω} {T : Ω → S}
    (hT : IsSufficientStatistic P T) (φ : Θ' → Θ) :
    IsSufficientStatistic (P ∘ φ) T := by
  obtain ⟨κ, hκ, hP⟩ := hT
  exact ⟨κ, hκ, fun θ' ↦ hP (φ θ')⟩

/-- Postcomposing a sufficient statistic with a measurable map admitting a measurable left
inverse preserves sufficiency. -/
theorem IsSufficientStatistic.comp_leftInverse {Θ Ω S S' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace S'] {P : Θ → Measure Ω} {T : Ω → S}
    (hT : IsSufficientStatistic P T) (hT_meas : Measurable T)
    {f : S → S'} (hf : Measurable f) {g : S' → S} (hg : Measurable g)
    (hgf : Function.LeftInverse g f) :
    IsSufficientStatistic P (f ∘ T) := by
  obtain ⟨κ, hκ, hP⟩ := hT
  refine ⟨κ.comap g hg, inferInstance, fun θ ↦ ?_⟩
  rw [comap_comp_map_eq κ hT_meas hf hg (ae_of_all _ fun ω ↦ hgf (T ω)), hP θ]

/-- Postcomposing a sufficient statistic with a measurable equivalence `e : S ≃ᵐ S'` preserves
sufficiency. -/
theorem IsSufficientStatistic.comp_equiv {Θ Ω S S' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace S'] {P : Θ → Measure Ω} {T : Ω → S}
    (hT : IsSufficientStatistic P T) (hT_meas : Measurable T) (e : S ≃ᵐ S') :
    IsSufficientStatistic P (e ∘ T) :=
  hT.comp_leftInverse hT_meas e.measurable e.symm.measurable e.left_inv

/-- Postcomposing a sufficient statistic `T : Ω → S` with a measurable map `f : S → S'` that is
injective on a countable nonempty set `s` containing `Set.range T` preserves sufficiency. -/
theorem IsSufficientStatistic.comp_of_injectiveOn {Θ Ω S S' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace S'] [MeasurableSingletonClass S']
    {P : Θ → Measure Ω} {T : Ω → S} (hT : IsSufficientStatistic P T)
    (hT_meas : Measurable T) {s : Set S} (hs : s.Countable) (hs_ne : s.Nonempty)
    (hTs : ∀ ω, T ω ∈ s) {f : S → S'} (hf : Measurable f) (hf_inj : Set.InjOn f s) :
    IsSufficientStatistic P (f ∘ T) := by
  obtain ⟨κ, hκ, hP⟩ := hT
  obtain ⟨g, hg, hgf⟩ := exists_measurable_leftInvOn_of_countable hs hs_ne hf_inj
  refine ⟨κ.comap g hg, inferInstance, fun θ ↦ ?_⟩
  rw [comap_comp_map_eq κ hT_meas hf hg (ae_of_all _ fun ω ↦ hgf (T ω) (hTs ω)), hP θ]

/-- Postcomposing a sufficient statistic `T : Ω → S` on a countable nonempty space `S` with an
injective measurable map `f : S → S'` preserves sufficiency. -/
theorem IsSufficientStatistic.comp_of_injective {Θ Ω S S' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Countable S] [Nonempty S]
    [MeasurableSpace S'] [MeasurableSingletonClass S']
    {P : Θ → Measure Ω} {T : Ω → S} (hT : IsSufficientStatistic P T)
    (hT_meas : Measurable T) {f : S → S'} (hf : Measurable f) (hf_inj : Function.Injective f) :
    IsSufficientStatistic P (f ∘ T) :=
  hT.comp_of_injectiveOn hT_meas countable_univ univ_nonempty (fun _ ↦ mem_univ _) hf hf_inj.injOn

/-- Pushforward functoriality: if `T : Ω → S` is sufficient for `P`, `Φ : Ω → Ω'` is
measurable, and `T' : Ω' → S'` satisfies `T' ∘ Φ = Ψ ∘ T` for a measurable map `Ψ`
injective on a countable nonempty set `s` containing `Set.range T`, then `T'` is sufficient
for `fun θ ↦ (P θ).map Φ`. -/
theorem IsSufficientStatistic.map_sampleSpace_of_injectiveOn {Θ Ω Ω' S S' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S]
    [MeasurableSpace S'] [MeasurableSingletonClass S']
    {P : Θ → Measure Ω} {T : Ω → S} (hT : IsSufficientStatistic P T) (hT_meas : Measurable T)
    {Φ : Ω → Ω'} (hΦ : Measurable Φ) {T' : Ω' → S'} (hT' : Measurable T')
    {s : Set S} (hs : s.Countable) (hs_ne : s.Nonempty) (hTs : ∀ ω, T ω ∈ s)
    {Ψ : S → S'} (hΨ : Measurable Ψ) (hΨ_inj : Set.InjOn Ψ s)
    (hcomm : ∀ ω, T' (Φ ω) = Ψ (T ω)) :
    IsSufficientStatistic (fun θ ↦ (P θ).map Φ) T' := by
  obtain ⟨κ, hκ, hP⟩ := hT
  obtain ⟨g, hg, hgΨ⟩ := exists_measurable_leftInvOn_of_countable hs hs_ne hΨ_inj
  have : IsMarkovKernel (κ.comap g hg) := inferInstance
  refine ⟨(κ.comap g hg).map Φ, Kernel.IsMarkovKernel.map _ hΦ, fun θ ↦ ?_⟩
  have hmap_eq : ((P θ).map Φ).map T' = (P θ).map (Ψ ∘ T) := by
    rw [Measure.map_map hT' hΦ]
    congr 1
    exact funext hcomm
  rw [hmap_eq, ← Measure.map_comp _ _ hΦ,
    comap_comp_map_eq κ hT_meas hΨ hg (ae_of_all _ fun ω ↦ hgΨ (T ω) (hTs ω)), hP θ]

/-- A kernel `κ : Kernel Θ Ω` and its pushforward `κ.map T` along a measurable statistic `T`
satisfy `IsBlackwellSufficient (κ.map T) κ` iff `T` is sufficient for `fun θ ↦ κ θ`. -/
theorem isBlackwellSufficient_map_iff_isSufficientStatistic
    {Θ Ω S : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace S]
    (κ : Kernel Θ Ω) {T : Ω → S} (hT : Measurable T) :
    IsBlackwellSufficient (κ.map T) κ ↔ IsSufficientStatistic (fun θ ↦ κ θ) T := by
  rw [isBlackwellSufficient_iff, isSufficientStatistic_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨M, hM, hcomp⟩
    refine ⟨M, hM, fun θ ↦ ?_⟩
    have hθ := DFunLike.congr_fun hcomp θ
    rw [Kernel.comp_apply, Kernel.map_apply κ hT] at hθ
    exact hθ.symm
  · rintro ⟨M, hM, hcomp⟩
    refine ⟨M, hM, ?_⟩
    ext θ : 1
    rw [Kernel.comp_apply, Kernel.map_apply κ hT, hcomp θ]

/-- If `T` is sufficient for a measurable family `P : Θ → Measure Ω`, then the induced
experiment `θ ↦ (P θ).map T` is Blackwell sufficient for `θ ↦ P θ`. -/
theorem IsSufficientStatistic.isBlackwellSufficient
    {Θ Ω S : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Θ → Measure Ω} {T : Ω → S} (hSuff : IsSufficientStatistic P T)
    (hP : Measurable P) (hT : Measurable T) :
    IsBlackwellSufficient ((⟨P, hP⟩ : Kernel Θ Ω).map T) ⟨P, hP⟩ :=
  (isBlackwellSufficient_map_iff_isSufficientStatistic ⟨P, hP⟩ hT).mpr hSuff

/-- Without an ambient measurable space on `Θ`, equipping `Θ` with the discrete `⊤` σ-algebra
yields Blackwell sufficiency of the pushforward kernel `θ ↦ (P θ).map T` for `θ ↦ P θ`. -/
theorem IsSufficientStatistic.isBlackwellSufficient_top
    {Θ Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Θ → Measure Ω} {T : Ω → S} (hSuff : IsSufficientStatistic P T)
    (hT : Measurable T) :
    @IsBlackwellSufficient Θ S Ω ⊤ _ _
      ((@Kernel.mk Θ Ω ⊤ _ P fun _ _ ↦ trivial).map T)
      (@Kernel.mk Θ Ω ⊤ _ P fun _ _ ↦ trivial) :=
  @IsSufficientStatistic.isBlackwellSufficient Θ Ω S ⊤ _ _ P T hSuff (fun _ _ ↦ trivial) hT

/-- On a countable discrete sample space `Ω`, if `T : Ω → S` is sufficient for a family of
probability measures `P`, then for any `t : S` in the support of both `(P θ₁).map T` and
`(P θ₂).map T`, the conditional probabilities `(P θ₁)[A | T ⁻¹' {t}]` and
`(P θ₂)[A | T ⁻¹' {t}]` coincide for every measurable set `A`. -/
theorem IsSufficientStatistic.cond_eq_of_mem_support
    {Θ Ω S : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} (hSuff : IsSufficientStatistic P T) (hT : Measurable T)
    {θ₁ θ₂ : Θ} {t : S}
    (ht₁ : (P θ₁).map T {t} ≠ 0) (ht₂ : (P θ₂).map T {t} ≠ 0)
    {A : Set Ω} (hA : MeasurableSet A) :
    (P θ₁)[A | T ⁻¹' {t}] = (P θ₂)[A | T ⁻¹' {t}] := by
  obtain ⟨κ, hκ, hP⟩ := hSuff
  have hrange_count : Countable (range T) := (countable_range T).to_subtype
  have ht_mem : t ∈ range T := by
    by_contra hnot
    have hemp : T ⁻¹' {t} = ∅ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro hω
      exact hnot ⟨ω, hω⟩
    rw [Measure.map_apply hT (measurableSet_singleton t), hemp, measure_empty] at ht₁
    exact ht₁ rfl
  let t₀ : range T := ⟨t, ht_mem⟩
  let μ₁ : Measure S := (P θ₁).map T
  let μ₂ : Measure S := (P θ₂).map T
  let q₁ : range T → ℝ := fun y ↦ (μ₁ {y.val}).toReal
  let q₂ : range T → ℝ := fun y ↦ (μ₂ {y.val}).toReal
  let M : range T → range T → ℝ := fun y z ↦ (κ y.val (T ⁻¹' {z.val})).toReal
  have hq₁_nn : ∀ y : range T, 0 ≤ q₁ y := fun _ ↦ ENNReal.toReal_nonneg
  have hq₂_nn : ∀ y : range T, 0 ≤ q₂ y := fun _ ↦ ENNReal.toReal_nonneg
  have hM_nn : ∀ y z : range T, 0 ≤ M y z := fun _ _ ↦ ENNReal.toReal_nonneg
  have hM_le_one : ∀ y z : range T, M y z ≤ 1 := fun y z ↦ by
    have hle : κ y.val (T ⁻¹' {z.val}) ≤ 1 := prob_le_one
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
  have hfiber_sum : ∀ (θ : Θ) [IsProbabilityMeasure (P θ)] {B : Set Ω} (hB : MeasurableSet B),
      P θ B = ∑' y : range T, ((P θ).map T) {y.val} * κ y.val B := by
    intro θ _ B hB
    conv_lhs => rw [← hP θ]
    rw [Measure.bind_apply hB κ.aemeasurable]
    exact measure_eq_tsum_range_fiber (P θ) hT _ (Kernel.measurable_coe κ hB)
  have hrow_sum : ∀ y : range T, ∑' z : range T, κ y.val (T ⁻¹' {z.val}) = 1 := by
    intro y
    have hunion : (⋃ z : range T, T ⁻¹' {z.val}) = univ := by
      ext ω
      simp only [mem_iUnion, mem_preimage, mem_singleton_iff, mem_univ, iff_true]
      exact ⟨⟨T ω, mem_range_self ω⟩, rfl⟩
    rw [← measure_iUnion]
    · rw [hunion, measure_univ]
    · intro z₁ z₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h₁ h₂
      simp only [mem_preimage, mem_singleton_iff] at h₁ h₂
      exact hne (Subtype.ext (h₁.symm.trans h₂))
    · intro z
      exact hT (measurableSet_singleton z.val)
  have hq_sum_one : ∀ (θ : Θ) [IsProbabilityMeasure (P θ)],
      ∑' y : range T, ((P θ).map T) {y.val} = 1 := by
    intro θ _
    have h1 := hfiber_sum θ MeasurableSet.univ
    simp_rw [measure_univ, mul_one] at h1
    exact h1.symm
  have hq₁_summ : Summable q₁ := by
    have hne : ∑' y : range T, μ₁ {y.val} ≠ ⊤ := by
      rw [hq_sum_one θ₁]
      exact ENNReal.one_ne_top
    exact NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hne)
  have hq₂_summ : Summable q₂ := by
    have hne : ∑' y : range T, μ₂ {y.val} ≠ ⊤ := by
      rw [hq_sum_one θ₂]
      exact ENNReal.one_ne_top
    exact NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top hne)
  have hinv_enn : ∀ (θ : Θ) [IsProbabilityMeasure (P θ)] (z : range T),
      ((P θ).map T) {z.val} = ∑' y : range T, ((P θ).map T) {y.val} * κ y.val (T ⁻¹' {z.val}) := by
    intro θ _ z
    rw [Measure.map_apply hT (measurableSet_singleton z.val)]
    exact hfiber_sum θ (hT (measurableSet_singleton z.val))
  have hinv_real : ∀ (q : range T → ℝ) (μ : Measure S) (hq_summ : Summable q)
      (hq_def : ∀ y : range T, q y = (μ {y.val}).toReal)
      (hμ_fin : ∀ y : range T, μ {y.val} ≠ ⊤)
      (hinv : ∀ z : range T, μ {z.val} = ∑' y : range T, μ {y.val} * κ y.val (T ⁻¹' {z.val}))
      (z : range T),
      q z = ∑' y : range T, q y * M y z := by
    intro q μ hq_summ hq_def hμ_fin hinv z
    have hsumm_prod : Summable (fun y : range T ↦ q y * M y z) := by
      refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hq_def y ▸ ENNReal.toReal_nonneg)
        (hM_nn y z)) (fun y ↦ ?_) hq_summ
      calc q y * M y z ≤ q y * 1 :=
            mul_le_mul_of_nonneg_left (hM_le_one y z) (hq_def y ▸ ENNReal.toReal_nonneg)
        _ = q y := mul_one _
    have hcoe : (∑' y : range T, μ {y.val} * κ y.val (T ⁻¹' {z.val})) =
        ENNReal.ofReal (∑' y : range T, q y * M y z) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun y ↦ mul_nonneg (hq_def y ▸ ENNReal.toReal_nonneg) (hM_nn y z)) hsumm_prod]
      refine tsum_congr fun y ↦ ?_
      rw [ENNReal.ofReal_mul (hq_def y ▸ ENNReal.toReal_nonneg), hq_def y,
        ENNReal.ofReal_toReal (hμ_fin y), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hq_def z, hinv z, hcoe, ENNReal.toReal_ofReal
      (tsum_nonneg fun y ↦ mul_nonneg (hq_def y ▸ ENNReal.toReal_nonneg) (hM_nn y z))]
  have hinv₁ : ∀ z, q₁ z = ∑' y : range T, q₁ y * M y z :=
    hinv_real q₁ μ₁ hq₁_summ (fun _ ↦ rfl)
      (fun y ↦ measure_ne_top μ₁ _) (hinv_enn θ₁)
  have hinv₂ : ∀ z, q₂ z = ∑' y : range T, q₂ y * M y z :=
    hinv_real q₂ μ₂ hq₂_summ (fun _ ↦ rfl)
      (fun y ↦ measure_ne_top μ₂ _) (hinv_enn θ₂)
  have hq₂_pos : 0 < q₂ t₀ :=
    ENNReal.toReal_pos ht₂ (measure_ne_top μ₂ {t})
  let c : ℝ := q₁ t₀ / q₂ t₀
  have hc_nn : 0 ≤ c := div_nonneg (hq₁_nn t₀) hq₂_pos.le
  let u : range T → ℝ := fun y ↦ q₁ y - c * q₂ y
  have hu_summ : Summable u := hq₁_summ.sub (hq₂_summ.mul_left c)
  have hu_abs_summ : Summable (fun y ↦ |u y|) := hu_summ.abs
  have hu_inv : ∀ z : range T, u z = ∑' y : range T, u y * M y z := by
    intro z
    have hs₁ : Summable (fun y ↦ q₁ y * M y z) :=
      Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hq₁_nn y) (hM_nn y z))
        (fun y ↦ (mul_le_mul_of_nonneg_left (hM_le_one y z) (hq₁_nn y)).trans_eq (mul_one _))
        hq₁_summ
    have hs₂ : Summable (fun y ↦ (c * q₂ y) * M y z) :=
      Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (mul_nonneg hc_nn (hq₂_nn y)) (hM_nn y z))
        (fun y ↦ (mul_le_mul_of_nonneg_left (hM_le_one y z)
          (mul_nonneg hc_nn (hq₂_nn y))).trans_eq (mul_one _))
        (hq₂_summ.mul_left c)
    calc u z = q₁ z - c * q₂ z := rfl
      _ = (∑' y, q₁ y * M y z) - c * (∑' y, q₂ y * M y z) := by rw [hinv₁ z, hinv₂ z]
      _ = (∑' y, q₁ y * M y z) - (∑' y, (c * q₂ y) * M y z) := by
          rw [← tsum_mul_left]
          congr 1
          exact tsum_congr fun y ↦ (mul_assoc c (q₂ y) (M y z)).symm
      _ = ∑' y, (q₁ y * M y z - (c * q₂ y) * M y z) := (hs₁.tsum_sub hs₂).symm
      _ = ∑' y, u y * M y z := tsum_congr fun y ↦ by simp [u, sub_mul]
  let U : range T → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |u y|
  have hU_le : ∀ z : range T, U z ≤ ∑' y : range T, U y * κ y.val (T ⁻¹' {z.val}) := by
    intro z
    have hprod_summ : Summable (fun y : range T ↦ |u y| * M y z) :=
      Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (abs_nonneg _) (hM_nn y z))
        (fun y ↦ (mul_le_mul_of_nonneg_left (hM_le_one y z) (abs_nonneg _)).trans_eq (mul_one _))
        hu_abs_summ
    have hnorm_summ : Summable (fun y : range T ↦ ‖u y * M y z‖) :=
      hprod_summ.congr fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM_nn y z)]
    have habs_le : |u z| ≤ ∑' y : range T, |u y| * M y z := by
      rw [hu_inv z]
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM_nn _ z)] using
        norm_tsum_le_tsum_norm hnorm_summ
    calc U z = ENNReal.ofReal |u z| := rfl
      _ ≤ ENNReal.ofReal (∑' y, |u y| * M y z) := ENNReal.ofReal_le_ofReal habs_le
      _ = ∑' y, ENNReal.ofReal (|u y| * M y z) :=
          ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg (abs_nonneg _) (hM_nn y z)) hprod_summ
      _ = ∑' y, U y * κ y.val (T ⁻¹' {z.val}) := by
          refine tsum_congr fun y ↦ ?_
          rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hU_sum_eq :
      ∑' z : range T, U z =
        ∑' z : range T, ∑' y : range T, U y * κ y.val (T ⁻¹' {z.val}) := by
    refine le_antisymm (tsum_le_tsum hU_le) ?_
    rw [tsum_comm]
    refine tsum_le_tsum fun y ↦ ?_
    rw [ENNReal.tsum_mul_left, hrow_sum y, mul_one]
  have hU_fin : ∑' z : range T, U z ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hu_abs_summ]
    exact ENNReal.ofReal_ne_top
  have hU_eq := tsum_ennreal_eq_of_le_of_tsum_eq hU_le hU_sum_eq hU_fin t₀
  have hut₀ : U t₀ = 0 := by
    have : u t₀ = 0 := by simp [u, c, div_mul_cancel₀ _ hq₂_pos.ne']
    simp [U, this]
  rw [hut₀, eq_comm, tsum_eq_zero_iff] at hU_eq
  have hfiber_rel : ∀ y : range T,
      μ₁ {y.val} * κ y.val (T ⁻¹' {t} ∩ A) =
        ENNReal.ofReal c * (μ₂ {y.val} * κ y.val (T ⁻¹' {t} ∩ A)) := by
    intro y
    rcases mul_eq_zero.mp (hU_eq y) with hUy | hκy
    · have huy : u y = 0 :=
        abs_eq_zero.mp ((ENNReal.ofReal_eq_zero.mp hUy).antisymm (abs_nonneg _))
      have hqy : q₁ y = c * q₂ y := sub_eq_zero.mp huy
      have hμy : μ₁ {y.val} = ENNReal.ofReal c * μ₂ {y.val} := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ {y.val}),
          ← ENNReal.ofReal_toReal (measure_ne_top μ₂ {y.val}), ← ENNReal.ofReal_mul hc_nn]
        exact congrArg ENNReal.ofReal hqy
      rw [hμy, mul_assoc]
    · have hnull : κ y.val (T ⁻¹' {t} ∩ A) = 0 := measure_mono_null inter_subset_left hκy
      simp [hnull]
  have hinter_eq :
      P θ₁ (T ⁻¹' {t} ∩ A) = ENNReal.ofReal c * P θ₂ (T ⁻¹' {t} ∩ A) := by
    rw [hfiber_sum θ₁ ((hT (measurableSet_singleton t)).inter hA),
      hfiber_sum θ₂ ((hT (measurableSet_singleton t)).inter hA), ← ENNReal.tsum_mul_left]
    exact tsum_congr hfiber_rel
  have hc_enn : ENNReal.ofReal c = μ₁ {t} * (μ₂ {t})⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos hq₂_pos, ENNReal.ofReal_toReal (measure_ne_top μ₁ {t}),
      ENNReal.ofReal_toReal (measure_ne_top μ₂ {t}), div_eq_mul_inv]
  have hpre₁ : P θ₁ (T ⁻¹' {t}) = μ₁ {t} :=
    (Measure.map_apply hT (measurableSet_singleton t)).symm
  have hpre₂ : P θ₂ (T ⁻¹' {t}) = μ₂ {t} :=
    (Measure.map_apply hT (measurableSet_singleton t)).symm
  rw [cond_apply (hT (measurableSet_singleton t)), cond_apply (hT (measurableSet_singleton t)),
    hinter_eq, hc_enn, hpre₁, hpre₂, ← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel ht₁ (measure_ne_top μ₁ {t}), one_mul]

end Structural

/-! ### Discrete Fisher–Neyman factorization theorem -/

section Factorization

/-- **Discrete Fisher–Neyman Factorization Theorem**: on a countable discrete sample space `Ω`,
if the singleton masses of `P θ` factor as `P θ {ω} = h ω * g θ (T ω)` with `h ω < ⊤` for
all `ω : Ω`, then `T` is a sufficient statistic for `P`. -/
theorem isSufficientStatistic_of_factorization
    {Θ Ω S : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    [Nonempty Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (P θ)]
    {T : Ω → S} (hT : Measurable T)
    (hfac : ∃ (h : Ω → ℝ≥0∞) (g : Θ → S → ℝ≥0∞),
      (∀ ω, h ω ≠ ⊤) ∧ ∀ θ ω, P θ {ω} = h ω * g θ (T ω)) :
    IsSufficientStatistic P T := by
  classical
  obtain ⟨h, g, _, hfac⟩ := hfac
  let ω₀ : Ω := Classical.arbitrary Ω
  let Z : S → ℝ≥0∞ := fun t ↦ ∑' ω : {ω : Ω // T ω = t}, h ω.val
  let κ₀ : S → Measure Ω := fun t ↦
    if hZ : 0 < Z t ∧ Z t ≠ ⊤ then
      Measure.sum (fun ω : {ω : Ω // T ω = t} ↦ (h ω.val / Z t) • Measure.dirac ω.val)
    else
      Measure.dirac ω₀
  have hR_count : {t : S | 0 < Z t ∧ Z t ≠ ⊤}.Countable := by
    refine (countable_range T).mono fun t ht ↦ ?_
    by_contra hnot
    have hemp : IsEmpty {ω : Ω // T ω = t} := ⟨fun x ↦ hnot ⟨x.val, x.property⟩⟩
    have hZ0 : Z t = 0 := tsum_empty
    exact ht.1.ne' hZ0
  have hκ₀_meas : Measurable κ₀ := by
    refine Measure.measurable_of_measurable_coe κ₀ fun A _ ↦ ?_
    refine measurable_of_eq_on_countable_compl hR_count (c₀ := Measure.dirac ω₀ A)
      fun t ht ↦ ?_
    simp only [κ₀, mem_ofPred_eq] at ht ⊢
    rw [dite_eq_right fun hZ ↦ absurd hZ ht]
  let κ : Kernel S Ω := ⟨κ₀, hκ₀_meas⟩
  have hκ_markov : IsMarkovKernel κ := by
    refine ⟨fun t ↦ ⟨?_⟩⟩
    change κ₀ t univ = 1
    dsimp only [κ₀]
    split_ifs with hZ
    · rw [Measure.sum_apply _ MeasurableSet.univ]
      simp_rw [smul_apply, smul_eq_mul, measure_univ, mul_one, div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_inv_cancel hZ.1.ne' hZ.2
    · exact measure_univ
  refine ⟨κ, hκ_markov, fun θ ↦ Measure.ext_of_singleton fun ω ↦ ?_⟩
  have hfiber_mass : ∀ s : S, P θ (T ⁻¹' {s}) = Z s * g θ s := by
    intro s
    have hunion : T ⁻¹' {s} = ⋃ x : {x : Ω // T x = s}, ({x.val} : Set Ω) := by
      ext x
      simp [eq_comm]
    rw [hunion, measure_iUnion]
    · have hterm : ∀ x : {x : Ω // T x = s}, P θ {x.val} = h x.val * g θ s :=
        fun x ↦ by rw [hfac θ x.val, x.property]
      simp_rw [hterm, ENNReal.tsum_mul_right]
      rfl
    · intro x₁ x₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x h₁ h₂
      simp only [mem_singleton_iff] at h₁ h₂
      exact hne (Subtype.ext (h₁.symm.trans h₂))
    · intro x
      exact measurableSet_singleton x.val
  have hZ_good_of_ne_zero :
      ∀ {ω' : Ω}, P θ {ω'} ≠ 0 → 0 < Z (T ω') ∧ Z (T ω') ≠ ⊤ := by
    intro ω' hω'
    rw [hfac θ ω'] at hω'
    have hh_ne : h ω' ≠ 0 := left_ne_zero_of_mul hω'
    have hg_ne : g θ (T ω') ≠ 0 := right_ne_zero_of_mul hω'
    have hZ_pos : 0 < Z (T ω') :=
      lt_of_lt_of_le (pos_iff_ne_zero.mpr hh_ne)
        (le_tsum (f := fun x : {x : Ω // T x = T ω'} ↦ h x.val) ⟨ω', rfl⟩)
    have hZ_lt : Z (T ω') * g θ (T ω') < ⊤ := by
      rw [← hfiber_mass (T ω')]
      exact measure_lt_top (P θ) _
    have hZ_ne_top : Z (T ω') ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.top_mul hg_ne] at hZ_lt
      exact lt_irrefl ⊤ hZ_lt
    exact ⟨hZ_pos, hZ_ne_top⟩
  rw [Measure.bind_apply (measurableSet_singleton ω) κ.aemeasurable,
    lintegral_map (Kernel.measurable_coe κ (measurableSet_singleton ω)) hT, lintegral_countable']
  have htsum_fiber :
      (∑' ω' : Ω, κ (T ω') {ω} * P θ {ω'}) =
        ∑' ω' : {ω' : Ω // T ω' = T ω}, κ (T ω) {ω} * P θ {ω'.val} := by
    have hind : (∑' ω' : Ω, κ (T ω') {ω} * P θ {ω'}) =
        ∑' ω' : Ω,
          {ω' : Ω | T ω' = T ω}.indicator (fun ω' ↦ κ (T ω') {ω} * P θ {ω'}) ω' := by
      refine tsum_congr fun ω' ↦ ?_
      by_cases hmem : ω' ∈ {ω' : Ω | T ω' = T ω}
      · rw [indicator_of_mem hmem]
      · rw [indicator_of_notMem hmem]
        simp only [mem_ofPred_eq] at hmem
        by_cases hPω' : P θ {ω'} = 0
        · simp [hPω']
        · have hZ := hZ_good_of_ne_zero hPω'
          have hκ_zero : κ (T ω') {ω} = 0 := by
            change κ₀ (T ω') {ω} = 0
            dsimp only [κ₀]
            rw [dite_eq_left hZ, Measure.sum_apply _ (measurableSet_singleton ω), tsum_eq_zero_iff]
            intro x
            have hne : x.val ≠ ω := fun heq ↦ hmem (x.property.symm.trans (congrArg T heq))
            simp [hne]
          simp [hκ_zero]
    rw [hind, ← tsum_subtype {ω' : Ω | T ω' = T ω} (fun ω' ↦ κ (T ω') {ω} * P θ {ω'})]
    refine tsum_congr fun ω' ↦ ?_
    rw [ω'.property]
  rw [htsum_fiber]
  by_cases hpre : P θ (T ⁻¹' {T ω}) = 0
  · have hω_zero : P θ {ω} = 0 :=
      measure_mono_null (singleton_subset_iff.mpr rfl) hpre
    rw [hω_zero, tsum_eq_zero_iff]
    intro ω'
    have hω'_zero : P θ {ω'.val} = 0 :=
      measure_mono_null (singleton_subset_iff.mpr ω'.property) hpre
    simp [hω'_zero]
  · have hZ_good : 0 < Z (T ω) ∧ Z (T ω) ≠ ⊤ := by
      rw [hfiber_mass (T ω)] at hpre
      have hZ_ne : Z (T ω) ≠ 0 := left_ne_zero_of_mul hpre
      have hg_ne : g θ (T ω) ≠ 0 := right_ne_zero_of_mul hpre
      have hZ_lt : Z (T ω) * g θ (T ω) < ⊤ := by
        rw [← hfiber_mass (T ω)]
        exact measure_lt_top (P θ) _
      refine ⟨pos_iff_ne_zero.mpr hZ_ne, fun htop ↦ ?_⟩
      rw [htop, ENNReal.top_mul hg_ne] at hZ_lt
      exact lt_irrefl ⊤ hZ_lt
    have hκ_val : κ (T ω) {ω} = h ω / Z (T ω) := by
      change κ₀ (T ω) {ω} = h ω / Z (T ω)
      dsimp only [κ₀]
      rw [dite_eq_left hZ_good, Measure.sum_apply _ (measurableSet_singleton ω),
        tsum_eq_single ⟨ω, rfl⟩]
      · simp
      · intro x hx
        have hne : x.val ≠ ω := fun heq ↦ hx (Subtype.ext heq)
        simp [hne]
    have hsum_pre :
        (∑' ω' : {ω' : Ω // T ω' = T ω}, P θ {ω'.val}) = P θ (T ⁻¹' {T ω}) := by
      have hunion : T ⁻¹' {T ω} = ⋃ x : {x : Ω // T x = T ω}, ({x.val} : Set Ω) := by
        ext x
        simp [eq_comm]
      rw [hunion, measure_iUnion]
      · intro x₁ x₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro x h₁ h₂
        simp only [mem_singleton_iff] at h₁ h₂
        exact hne (Subtype.ext (h₁.symm.trans h₂))
      · intro x
        exact measurableSet_singleton x.val
    simp_rw [hκ_val]
    rw [ENNReal.tsum_mul_left, hsum_pre, hfiber_mass (T ω), div_eq_mul_inv]
    calc (h ω * (Z (T ω))⁻¹) * (Z (T ω) * g θ (T ω))
        = (Z (T ω) * (Z (T ω))⁻¹) * (h ω * g θ (T ω)) := by ring
      _ = 1 * P θ {ω} := by
          rw [ENNReal.mul_inv_cancel hZ_good.1.ne' hZ_good.2, ← hfac θ ω]
      _ = P θ {ω} := one_mul _

end Factorization

/-! ### Canonical discrete exponential-family sufficiency theorems -/

section ExponentialFamilies

private lemma counts_sum_eq {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I] (x : Fin n → I) :
    ∑ k : I, #{i | x i = k} = n := by
  classical
  have h1 : ∀ k : I, #{i : Fin n | x i = k} = ∑ i : Fin n, if x i = k then 1 else 0 := by
    intro k
    simp [Finset.sum_boole]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp

private lemma exists_sample_of_counts {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {c : I → ℕ} (hc : ∑ k : I, c k = n) :
    ∃ x : Fin n → I, ∀ k : I, #{i | x i = k} = c k := by
  classical
  have hcard : Fintype.card (Fin n) = Fintype.card (Σ k : I, Fin (c k)) := by
    rw [Fintype.card_fin, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    exact hc.symm
  let e : Fin n ≃ Σ k : I, Fin (c k) := Fintype.equivOfCardEq hcard
  refine ⟨fun i ↦ (e i).1, fun k ↦ ?_⟩
  have hbij : #{i : Fin n | (e i).1 = k} = Fintype.card (Fin (c k)) := by
    refine Finset.card_bij (fun i hi ↦ ⟨(e i).2, (Finset.mem_filter.mp hi).2 ▸ (e i).2.isLt⟩)
      ?_ ?_ ?_
    · intro i _
      exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : (e i₁).1 = k := (Finset.mem_filter.mp hi₁).2
      have h2 : (e i₂).1 = k := (Finset.mem_filter.mp hi₂).2
      simp only [Fin.mk.injEq] at heq
      apply e.injective
      generalize hp₁ : e i₁ = p₁, hp₂ : e i₂ = p₂
      rw [hp₁] at h1 heq
      rw [hp₂] at h2 heq
      rcases p₁ with ⟨k₁, j₁⟩
      rcases p₂ with ⟨k₂, j₂⟩
      dsimp only at h1 h2 heq
      have hk_eq : k₁ = k₂ := h1.trans h2.symm
      subst hk_eq
      exact congrArg (Sigma.mk k₁) (Fin.ext heq)
    · intro j _
      refine ⟨e.symm ⟨k, j⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [Equiv.apply_symm_apply]⟩, ?_⟩
      exact Fin.ext
        (congrArg (fun q : Σ k' : I, Fin (c k') ↦ (q.2 : ℕ)) (e.apply_symm_apply ⟨k, j⟩))
  rw [hbij, Fintype.card_fin]

private lemma pi_categoricalMeasure_singleton {n : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
    (p : Convexity.StdSimplex ℝ≥0 I) (x : Fin n → I) :
    Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure p) {x} =
      ∏ k : I, (p.weights k : ℝ≥0∞) ^ #{i | x i = k} := by
  classical
  rw [Measure.pi_singleton]
  simp_rw [TauCeti.Probability.categoricalMeasure_singleton]
  rw [← Finset.prod_fiberwise Finset.univ x (fun i ↦ (p.weights (x i) : ℝ≥0∞))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = k),
      (p.weights (x i) : ℝ≥0∞) = (p.weights k : ℝ≥0∞) := by
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const]

/-- The sample sum `x ↦ ∑ i, x i` is sufficient for `n` i.i.d. Bernoulli trials
`Ber((1 : ℕ), 0, p)` parametrized by `p : unitInterval`. -/
theorem isSufficientStatistic_sum_bernoulli (n : ℕ) :
    IsSufficientStatistic
      (fun p : unitInterval ↦ Measure.pi (fun _ : Fin n ↦ Ber((1 : ℕ), 0, p)))
      (fun x : Fin n → ℕ ↦ ∑ i, x i) := by
  classical
  let h : (Fin n → ℕ) → ℝ≥0∞ := fun x ↦ if ∀ i, x i = 0 ∨ x i = 1 then 1 else 0
  let g : unitInterval → ℕ → ℝ≥0∞ := fun p s ↦
    (unitInterval.toNNReal p : ℝ≥0∞) ^ s *
      (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ (n - s)
  refine isSufficientStatistic_of_factorization (measurable_of_countable _) ⟨h, g, ?_, ?_⟩
  · intro x
    dsimp only [h]
    split_ifs <;> simp
  · intro p x
    rw [Measure.pi_singleton]
    by_cases hx : ∀ i, x i = 0 ∨ x i = 1
    · have hhx : h x = 1 := ite_eq_left hx
      rw [hhx, one_mul]
      let S₁ : Finset (Fin n) := Finset.univ.filter (fun i ↦ x i = 1)
      let S₀ : Finset (Fin n) := Finset.univ.filter (fun i ↦ x i = 0)
      have hdisj : Disjoint S₁ S₀ := by
        rw [Finset.disjoint_left]
        intro i h1 h0
        have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h0).2
        omega
      have hunion : S₁ ∪ S₀ = Finset.univ := by
        ext i
        simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        exact (hx i).symm
      have hcard_sum : #S₁ + #S₀ = n := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hsum_eq : ∑ i : Fin n, x i = #S₁ := by
        rw [← hunion, Finset.sum_union hdisj]
        have hs1 : ∑ i ∈ S₁, x i = #S₁ := by
          have : ∀ i ∈ S₁, x i = 1 := fun i hi ↦ (Finset.mem_filter.mp hi).2
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
        have hs0 : ∑ i ∈ S₀, x i = 0 := by
          have : ∀ i ∈ S₀, x i = 0 := fun i hi ↦ (Finset.mem_filter.mp hi).2
          rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
        rw [hs1, hs0, add_zero]
      have hcard₀ : #S₀ = n - ∑ i : Fin n, x i := by omega
      dsimp only [g]
      rw [← hunion, Finset.prod_union hdisj]
      have hp1 : ∏ i ∈ S₁, Ber((1 : ℕ), 0, p) {x i} =
          (unitInterval.toNNReal p : ℝ≥0∞) ^ (∑ i : Fin n, x i) := by
        have hconst : ∀ i ∈ S₁,
            Ber((1 : ℕ), 0, p) {x i} = (unitInterval.toNNReal p : ℝ≥0∞) := by
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
          exact bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton 1) rfl
            (by norm_num)
        rw [Finset.prod_congr rfl hconst, Finset.prod_const, hsum_eq]
      have hp0 : ∏ i ∈ S₀, Ber((1 : ℕ), 0, p) {x i} =
          (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^
            (n - ∑ i : Fin n, x i) := by
        have hconst : ∀ i ∈ S₀, Ber((1 : ℕ), 0, p) {x i} =
            (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) := by
          intro i hi
          rw [(Finset.mem_filter.mp hi).2]
          exact bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton 0)
            (by norm_num) rfl
        rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard₀]
      rw [hp1, hp0, hunion]
    · push Not at hx
      obtain ⟨i₀, hi₀_0, hi₀_1⟩ := hx
      have hhx : h x = 0 := ite_eq_right fun hall ↦ (hall i₀).elim hi₀_0 hi₀_1
      rw [hhx, zero_mul]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      exact bernoulliMeasure_apply_of_notMem_of_notMem p (measurableSet_singleton (x i₀))
        (fun h1 ↦ hi₀_1 h1.symm) (fun h0 ↦ hi₀_0 h0.symm)

/-- The sample sum `x ↦ ∑ i, x i` is sufficient for `n` i.i.d. generalized Rademacher trials
`Ber((1 : ℝ), -1, p)` parametrized by `p : unitInterval`. -/
theorem isSufficientStatistic_sum_generalizedRademacher (n : ℕ) :
    IsSufficientStatistic
      (fun p : unitInterval ↦ Measure.pi (fun _ : Fin n ↦ Ber((1 : ℝ), -1, p)))
      (fun x : Fin n → ℝ ↦ ∑ i, x i) := by
  let φ : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) - 1
  have hφ : Measurable φ := by fun_prop
  let Φ : (Fin n → ℕ) → (Fin n → ℝ) := fun x i ↦ φ (x i)
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i ↦ hφ.comp (measurable_pi_apply i)
  let Ψ : ℕ → ℝ := fun s ↦ 2 * (s : ℝ) - (n : ℝ)
  have hΨ : Measurable Ψ := by fun_prop
  have hΨ_inj : Function.Injective Ψ := by
    intro s₁ s₂ heq
    dsimp only [Ψ] at heq
    have hcast : (s₁ : ℝ) = (s₂ : ℝ) := by linarith
    exact Nat.cast_injective hcast
  have hT_meas : Measurable (fun x : Fin n → ℕ ↦ ∑ i, x i) := measurable_of_countable _
  have hT'_meas : Measurable (fun x : Fin n → ℝ ↦ ∑ i, x i) := by fun_prop
  have hcomm : ∀ x : Fin n → ℕ, (∑ i, Φ x i) = Ψ (∑ i, x i) := by
    intro x
    simp only [Φ, φ, Ψ, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sum]
  have hsuff := (isSufficientStatistic_sum_bernoulli n).map_sampleSpace_of_injectiveOn
    hT_meas hΦ hT'_meas countable_univ univ_nonempty (fun _ ↦ mem_univ _) hΨ hΨ_inj.injOn hcomm
  have hmap_eq : (fun p : unitInterval ↦
      (Measure.pi (fun _ : Fin n ↦ Ber((1 : ℕ), 0, p))).map Φ) =
      (fun p : unitInterval ↦ Measure.pi (fun _ : Fin n ↦ Ber((1 : ℝ), -1, p))) := by
    ext p
    rw [Measure.pi_map_pi (fun _ ↦ hφ.aemeasurable)]
    congr 1 with i
    rw [map_bernoulliMeasure' 1 0 hφ p]
    norm_num [φ]
  rwa [hmap_eq] at hsuff

/-- The sample sum `x ↦ ∑ i, x i` is sufficient for `n` i.i.d. generalized Rademacher trials
`Ber((1 : ℝ), -1, p)` restricted to the open interval `{p : ℝ // 0 < p ∧ p < 1}`. -/
theorem isSufficientStatistic_sum_generalizedRademacher_Ioo (n : ℕ) :
    IsSufficientStatistic
      (fun p : {p : ℝ // 0 < p ∧ p < 1} ↦
        Measure.pi (fun _ : Fin n ↦ Ber((1 : ℝ), -1, ⟨p.val, p.property.1.le, p.property.2.le⟩)))
      (fun x : Fin n → ℝ ↦ ∑ i, x i) :=
  (isSufficientStatistic_sum_generalizedRademacher n).comp_param
    (fun p : {p : ℝ // 0 < p ∧ p < 1} ↦ (⟨p.val, p.property.1.le, p.property.2.le⟩ : unitInterval))

/-- The category-count vector `x ↦ (fun k ↦ #{i | x i = k})` is sufficient for `n` i.i.d.
categorical trials `TauCeti.Probability.categoricalMeasure p` over
`Convexity.StdSimplex ℝ≥0 I`. -/
theorem isSufficientStatistic_counts_categorical (n : ℕ) {I : Type*}
    [Fintype I] [DecidableEq I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Nonempty I] :
    IsSufficientStatistic
      (fun p : Convexity.StdSimplex ℝ≥0 I ↦
        Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure p))
      (fun x : Fin n → I ↦ fun k : I ↦ #{i | x i = k}) := by
  let h : (Fin n → I) → ℝ≥0∞ := fun _ ↦ 1
  let g : Convexity.StdSimplex ℝ≥0 I → (I → ℕ) → ℝ≥0∞ :=
    fun p c ↦ ∏ k : I, (p.weights k : ℝ≥0∞) ^ c k
  refine isSufficientStatistic_of_factorization (measurable_of_countable _) ⟨h, g, ?_, ?_⟩
  · intro _
    exact ENNReal.one_ne_top
  · intro p x
    rw [pi_categoricalMeasure_singleton, one_mul]

/-- A scalar weighted sum `x ↦ ∑ i, w (x i)` is sufficient for `n` i.i.d. interior
categorical trials over `{p : Convexity.StdSimplex ℝ≥0 I // ∀ k, 0 < p.weights k}` if and only
if the induced linear functional `c ↦ ∑ k, w k * (c k : ℝ)` is injective on the count simplex
`{c : I → ℕ | ∑ k, c k = n}`. -/
theorem isSufficientStatistic_weighted_categorical_iff (n : ℕ) {I : Type*}
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Nonempty I] (w : I → ℝ) :
    IsSufficientStatistic
      (fun p : {p : Convexity.StdSimplex ℝ≥0 I // ∀ k, 0 < p.weights k} ↦
        Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure p.val))
      (fun x : Fin n → I ↦ ∑ i, w (x i)) ↔
    Set.InjOn (fun c : I → ℕ ↦ ∑ k, w k * (c k : ℝ))
      {c : I → ℕ | ∑ k, c k = n} := by
  classical
  let Θ := {p : Convexity.StdSimplex ℝ≥0 I // ∀ k, 0 < p.weights k}
  let P : Θ → Measure (Fin n → I) :=
    fun p ↦ Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure p.val)
  let C : (Fin n → I) → (I → ℕ) := fun x k ↦ #{i | x i = k}
  let f : (I → ℕ) → ℝ := fun c ↦ ∑ k, w k * (c k : ℝ)
  let Δ : Set (I → ℕ) := {c : I → ℕ | ∑ k, c k = n}
  have hcomp_eq : (fun x : Fin n → I ↦ ∑ i, w (x i)) = f ∘ C := by
    ext x
    simp only [Function.comp_apply, f, C]
    rw [← Finset.sum_fiberwise Finset.univ x (fun i ↦ w (x i))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = k), w (x i) = w k :=
      fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcomp_eq]
  refine ⟨?_, ?_⟩
  · intro hSuff c₁ hc₁ c₂ hc₂ hfc
    obtain ⟨x₁, hx₁⟩ := exists_sample_of_counts (n := n) (I := I) hc₁
    obtain ⟨x₂, hx₂⟩ := exists_sample_of_counts (n := n) (I := I) hc₂
    have hCx₁ : C x₁ = c₁ := funext hx₁
    have hCx₂ : C x₂ = c₂ := funext hx₂
    have hf_val : (f ∘ C) x₁ = (f ∘ C) x₂ := by
      dsimp only [f] at hfc
      simp only [Function.comp_apply, hCx₁, hCx₂]
      exact hfc
    let t : ℝ := (f ∘ C) x₁
    have hfC_meas : Measurable (f ∘ C) := measurable_of_countable _
    have hpos_atom : ∀ (θ : Θ) (x : Fin n → I), P θ {x} ≠ 0 := by
      intro θ x
      rw [pi_categoricalMeasure_singleton]
      rw [Finset.prod_ne_zero_iff]
      intro k _
      exact pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (θ.property k).ne')
    have hsupp_t : ∀ θ : Θ, (P θ).map (f ∘ C) {t} ≠ 0 := by
      intro θ
      rw [Measure.map_apply hfC_meas (measurableSet_singleton t)]
      intro hzero
      exact hpos_atom θ x₁ (measure_mono_null (singleton_subset_iff.mpr rfl) hzero)
    let m : ℕ := Fintype.card I
    have hm_pos : 0 < m := Fintype.card_pos
    have hm_nn_ne : (m : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    let p₀ : Convexity.StdSimplex ℝ≥0 I :=
      { weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (1 : ℝ≥0) / (m : ℝ≥0)
        nonneg := fun _ ↦ bot_le
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          exact mul_one_div_cancel hm_nn_ne }
    let θ₀ : Θ := ⟨p₀, fun k ↦ by
      simp only [p₀, Finsupp.coe_equivFunOnFinite_symm]
      exact div_pos zero_lt_one (Nat.cast_pos.mpr hm_pos)⟩
    have hθ₀_eq : P θ₀ {x₁} = P θ₀ {x₂} := by
      rw [pi_categoricalMeasure_singleton, pi_categoricalMeasure_singleton]
      have hconst : ∀ (c : I → ℕ), ∑ k, c k = n →
          (∏ k : I, (p₀.weights k : ℝ≥0∞) ^ c k) =
            ((1 : ℝ≥0∞) / (m : ℝ≥0∞)) ^ n := by
        intro c hc
        have hterm : ∀ k : I,
            (p₀.weights k : ℝ≥0∞) ^ c k = ((1 : ℝ≥0∞) / (m : ℝ≥0∞)) ^ c k := by
          intro k
          congr 1
          dsimp only [p₀]
          rw [Finsupp.coe_equivFunOnFinite_symm, ENNReal.coe_div hm_nn_ne,
            ENNReal.coe_one, ENNReal.coe_natCast]
        rw [Finset.prod_congr rfl fun k _ ↦ hterm k, Finset.prod_pow_eq_pow_sum, hc]
      rw [hconst (C x₁) (counts_sum_eq x₁), hconst (C x₂) (counts_sum_eq x₂)]
    have hi₁ : (f ∘ C) ⁻¹' {t} ∩ {x₁} = {x₁} :=
      inter_eq_right.mpr (singleton_subset_iff.mpr rfl)
    have hi₂ : (f ∘ C) ⁻¹' {t} ∩ {x₂} = {x₂} :=
      inter_eq_right.mpr (singleton_subset_iff.mpr hf_val.symm)
    have hcond₀ :
        (P θ₀)[{x₁} | (f ∘ C) ⁻¹' {t}] = (P θ₀)[{x₂} | (f ∘ C) ⁻¹' {t}] := by
      rw [cond_apply (hfC_meas (measurableSet_singleton t)),
        cond_apply (hfC_meas (measurableSet_singleton t)), hi₁, hi₂, hθ₀_eq]
    have hP_eq : ∀ θ : Θ, P θ {x₁} = P θ {x₂} := by
      intro θ
      have hc₁_cond := hSuff.cond_eq_of_mem_support hfC_meas (hsupp_t θ) (hsupp_t θ₀)
        (measurableSet_singleton x₁)
      have hc₂_cond := hSuff.cond_eq_of_mem_support hfC_meas (hsupp_t θ₀) (hsupp_t θ)
        (measurableSet_singleton x₂)
      have hcond_eq :
          (P θ)[{x₁} | (f ∘ C) ⁻¹' {t}] = (P θ)[{x₂} | (f ∘ C) ⁻¹' {t}] :=
        hc₁_cond.trans (hcond₀.trans hc₂_cond)
      have hm₁ := cond_mul_eq_inter (hfC_meas (measurableSet_singleton t)) {x₁} (P θ)
      have hm₂ := cond_mul_eq_inter (hfC_meas (measurableSet_singleton t)) {x₂} (P θ)
      rw [hi₁] at hm₁
      rw [hi₂] at hm₂
      rw [← hm₁, ← hm₂, hcond_eq]
    have hprod_real : ∀ θ : Θ,
        (∏ k : I, (θ.val.weights k : ℝ) ^ c₁ k) =
          ∏ k : I, (θ.val.weights k : ℝ) ^ c₂ k := by
      intro θ
      have h := congrArg ENNReal.toReal (hP_eq θ)
      rw [pi_categoricalMeasure_singleton, pi_categoricalMeasure_singleton] at h
      change (∏ k : I, (θ.val.weights k : ℝ≥0∞) ^ C x₁ k).toReal =
        (∏ k : I, (θ.val.weights k : ℝ≥0∞) ^ C x₂ k).toReal at h
      rw [hCx₁, hCx₂] at h
      have htoReal : ∀ c : I → ℕ,
          (∏ k : I, (θ.val.weights k : ℝ≥0∞) ^ c k).toReal =
            ∏ k : I, (θ.val.weights k : ℝ) ^ c k := by
        intro c
        rw [ENNReal.toReal_prod]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [ENNReal.toReal_pow, ENNReal.coe_toReal]
      rwa [htoReal c₁, htoReal c₂] at h
    ext k₀
    by_cases hm1 : m ≤ 1
    · have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp hm1
      have hsub : ∀ c : I → ℕ, ∑ k : I, c k = c k₀ := fun c ↦
        Finset.sum_eq_single k₀ (fun k _ hne ↦ absurd (Subsingleton.elim k k₀) hne)
          (fun hnot ↦ absurd (Finset.mem_univ k₀) hnot)
      rw [← hsub c₁, ← hsub c₂, hc₁, hc₂]
    · push Not at hm1
      have hm2 : 2 ≤ m := hm1
      let a₀ : ℝ≥0 := 1 / ((m : ℝ≥0) + 2)
      let b₀ : ℝ≥0 := ((m : ℝ≥0) + 1) / (((m : ℝ≥0) + 2) * ((m : ℝ≥0) - 1))
      have hm_nn_ge1 : (1 : ℝ≥0) ≤ (m : ℝ≥0) := Nat.one_le_cast.mpr (by omega)
      have hm_sub_pos : (0 : ℝ≥0) < (m : ℝ≥0) - 1 := by
        rw [tsub_pos_iff_lt]
        exact Nat.one_lt_cast.mpr hm1
      have ha₀_pos : 0 < a₀ := div_pos zero_lt_one (by positivity)
      have hb₀_pos : 0 < b₀ := div_pos (by positivity) (mul_pos (by positivity) hm_sub_pos)
      have herase_card : #(Finset.univ.erase k₀) = m - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ]
      have hm_sub_coe : (((m : ℝ≥0) - 1 : ℝ≥0) : ℝ) = (m : ℝ) - 1 := by
        rw [NNReal.coe_sub hm_nn_ge1, NNReal.coe_one, NNReal.coe_natCast]
      let p_k : Convexity.StdSimplex ℝ≥0 I :=
        { weights := Finsupp.equivFunOnFinite.symm fun k ↦ if k = k₀ then a₀ else b₀
          nonneg := fun _ ↦ bot_le
          total := by
            rw [Finsupp.sum_fintype _ _ (by simp)]
            simp only [Finsupp.coe_equivFunOnFinite_symm]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), ite_eq_left rfl]
            have hconst : ∀ k ∈ Finset.univ.erase k₀,
                (if k = k₀ then a₀ else b₀) = b₀ := fun k hk ↦
              ite_eq_right (Finset.ne_of_mem_erase hk)
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, herase_card, nsmul_eq_mul]
            apply NNReal.eq
            push_cast [a₀, b₀]
            have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
            have hm_sub_ne : (m : ℝ) - 1 ≠ 0 := by linarith
            have hm_add_ne : (m : ℝ) + 2 ≠ 0 := by linarith
            rw [hm_sub_coe]
            field_simp
            ring }
      let θ_k : Θ := ⟨p_k, fun k ↦ by
        simp only [p_k, Finsupp.coe_equivFunOnFinite_symm]
        split_ifs
        · exact ha₀_pos
        · exact hb₀_pos⟩
      have heval : ∀ c : I → ℕ, ∑ k : I, c k = n →
          (∏ k : I, (θ_k.val.weights k : ℝ) ^ c k) =
            ((1 : ℝ) / ((m : ℝ) + 2)) ^ n *
              (((m : ℝ) + 1) / ((m : ℝ) - 1)) ^ (n - c k₀) := by
        intro c hc
        have hck_le : c k₀ ≤ n := hc ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ k₀)
        have herase_sum : ∑ k ∈ Finset.univ.erase k₀, c k = n - c k₀ := by
          have := Finset.add_sum_erase Finset.univ c (Finset.mem_univ k₀)
          omega
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
        have hw₀ : (θ_k.val.weights k₀ : ℝ) = 1 / ((m : ℝ) + 2) := by
          simp [θ_k, p_k, a₀]
        have hw_other : ∀ k ∈ Finset.univ.erase k₀,
            (θ_k.val.weights k : ℝ) =
              (1 / ((m : ℝ) + 2)) * (((m : ℝ) + 1) / ((m : ℝ) - 1)) := by
          intro k hk
          have hne : k ≠ k₀ := Finset.ne_of_mem_erase hk
          have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
          have hm_sub_ne : (m : ℝ) - 1 ≠ 0 := by linarith
          have hm_add_ne : (m : ℝ) + 2 ≠ 0 := by linarith
          simp only [θ_k, p_k, Finsupp.coe_equivFunOnFinite_symm,
            ite_eq_right hne, b₀,
            NNReal.coe_div, NNReal.coe_add, NNReal.coe_one, NNReal.coe_natCast,
            NNReal.coe_ofNat, NNReal.coe_mul, hm_sub_coe]
          field_simp
        rw [hw₀, Finset.prod_congr rfl fun k hk ↦ by rw [hw_other k hk, mul_pow],
          Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
          herase_sum, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hck_le]
      have hpow_eq := hprod_real θ_k
      rw [heval c₁ hc₁, heval c₂ hc₂] at hpow_eq
      have hfront_pos : 0 < ((1 : ℝ) / ((m : ℝ) + 2)) ^ n := by positivity
      have hbase_gt1 : 1 < ((m : ℝ) + 1) / ((m : ℝ) - 1) := by
        have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm2
        rw [one_lt_div (by linarith)]
        linarith
      have hpow_inj := mul_left_cancel₀ hfront_pos.ne' hpow_eq
      have hsub_eq : n - c₁ k₀ = n - c₂ k₀ :=
        (pow_right_strictMono₀ hbase_gt1).injective hpow_inj
      have hc₁_le : c₁ k₀ ≤ n := hc₁ ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ k₀)
      have hc₂_le : c₂ k₀ ≤ n := hc₂ ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ k₀)
      omega
  · intro hinj
    have hcounts : IsSufficientStatistic P C :=
      (isSufficientStatistic_counts_categorical n (I := I)).comp_param Subtype.val
    let i₀ : I := Classical.arbitrary I
    have hΔ_ne : Δ.Nonempty := ⟨C (fun _ ↦ i₀), counts_sum_eq (fun _ ↦ i₀)⟩
    exact hcounts.comp_of_injectiveOn (measurable_of_countable C) (Set.to_countable Δ)
      hΔ_ne (fun x ↦ counts_sum_eq x) (measurable_of_countable f) hinj

/-- Concrete non-sufficiency witness: for `n = 2` i.i.d. interior categorical trials on `Fin 3`,
the scalar sample sum with weights `w = ![-1, 0, 1]` is not sufficient because the distinct count
vectors `![1, 0, 1]` and `![0, 2, 0]` both yield weighted sum `0`. -/
theorem not_isSufficientStatistic_weighted_fin3_fin2 :
    ¬ IsSufficientStatistic
      (fun p : {p : Convexity.StdSimplex ℝ≥0 (Fin 3) // ∀ k, 0 < p.weights k} ↦
        Measure.pi (fun _ : Fin 2 ↦ TauCeti.Probability.categoricalMeasure p.val))
      (fun x : Fin 2 → Fin 3 ↦ ∑ i, (![-1, 0, 1] : Fin 3 → ℝ) (x i)) := by
  rw [isSufficientStatistic_weighted_categorical_iff]
  intro hinj
  let c₁ : Fin 3 → ℕ := ![1, 0, 1]
  let c₂ : Fin 3 → ℕ := ![0, 2, 0]
  have hc₁ : c₁ ∈ {c : Fin 3 → ℕ | ∑ k, c k = 2} := by
    simp [c₁, Fin.sum_univ_three]
  have hc₂ : c₂ ∈ {c : Fin 3 → ℕ | ∑ k, c k = 2} := by
    simp [c₂, Fin.sum_univ_three]
  have hval : (∑ k : Fin 3, (![-1, 0, 1] : Fin 3 → ℝ) k * (c₁ k : ℝ)) =
      ∑ k : Fin 3, (![-1, 0, 1] : Fin 3 → ℝ) k * (c₂ k : ℝ) := by
    dsimp only [c₁, c₂]
    norm_num [Fin.sum_univ_three]
  have heq := hinj hc₁ hc₂ hval
  have h1 := congrFun heq 1
  simp [c₁, c₂] at h1

private lemma base_digits_inj :
    ∀ {m B : ℕ}, 2 ≤ B → ∀ {c₁ c₂ : Fin m → ℕ},
      (∀ k, c₁ k < B) → (∀ k, c₂ k < B) →
      (∑ k : Fin m, c₁ k * B ^ (k : ℕ)) = (∑ k : Fin m, c₂ k * B ^ (k : ℕ)) →
      c₁ = c₂
  | 0, _, _, _, _, _, _, _ => Subsingleton.elim _ _
  | m + 1, B, hB, c₁, c₂, hc₁, hc₂, hsum => by
      have hB_pos : 0 < B := Nat.lt_of_lt_of_le Nat.zero_lt_two hB
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
      have hterm : ∀ (c : Fin (m + 1) → ℕ) (j : Fin m),
          c j.succ * B ^ ((j.succ : Fin (m + 1)) : ℕ) = B * (c j.succ * B ^ (j : ℕ)) := by
        intro c j
        rw [Fin.val_succ, pow_succ']
        ring
      simp_rw [hterm c₁, hterm c₂, ← Finset.mul_sum, Fin.val_zero, pow_zero, mul_one] at hsum
      have hmod := congrArg (· % B) hsum
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hc₁ 0), Nat.mod_eq_of_lt (hc₂ 0)] at hmod
      have hdiv := congrArg (· / B) hsum
      rw [Nat.add_mul_div_left _ _ hB_pos, Nat.add_mul_div_left _ _ hB_pos,
        Nat.div_eq_of_lt (hc₁ 0), Nat.div_eq_of_lt (hc₂ 0), zero_add, zero_add] at hdiv
      have htail := base_digits_inj hB (fun j ↦ hc₁ j.succ) (fun j ↦ hc₂ j.succ) hdiv
      ext k
      refine Fin.cases hmod (fun j ↦ congrFun htail j) k

/-- Positive base-encoding witness: for `n` i.i.d. categorical trials on `Fin m` (`m ≠ 0`),
the scalar base-`(n + 1)` statistic `x ↦ ∑ i, (n + 1 : ℝ) ^ (x i : ℕ)` is sufficient over
the entire standard simplex `Convexity.StdSimplex ℝ≥0 (Fin m)`. -/
theorem isSufficientStatistic_base_encoding_categorical (m n : ℕ) [NeZero m] :
    IsSufficientStatistic
      (fun p : Convexity.StdSimplex ℝ≥0 (Fin m) ↦
        Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.categoricalMeasure p))
      (fun x : Fin n → Fin m ↦ ∑ i, (((n + 1 : ℕ) : ℝ) ^ (x i : ℕ))) := by
  let C : (Fin n → Fin m) → (Fin m → ℕ) := fun x k ↦ #{i | x i = k}
  let f : (Fin m → ℕ) → ℝ :=
    fun c ↦ ∑ k : Fin m, (((n + 1 : ℕ) : ℝ) ^ (k : ℕ)) * (c k : ℝ)
  let Δ : Set (Fin m → ℕ) := {c : Fin m → ℕ | ∑ k, c k = n}
  have hcomp_eq :
      (fun x : Fin n → Fin m ↦ ∑ i, (((n + 1 : ℕ) : ℝ) ^ (x i : ℕ))) = f ∘ C := by
    ext x
    simp only [Function.comp_apply, f, C]
    rw [← Finset.sum_fiberwise Finset.univ x (fun i ↦ (((n + 1 : ℕ) : ℝ) ^ (x i : ℕ)))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = k),
        (((n + 1 : ℕ) : ℝ) ^ (x i : ℕ)) = (((n + 1 : ℕ) : ℝ) ^ (k : ℕ)) :=
      fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcomp_eq]
  have hinj : Set.InjOn f Δ := by
    intro c₁ hc₁ c₂ hc₂ hfc
    by_cases hn0 : n = 0
    · ext k
      have hz₁ : c₁ k = 0 :=
        Nat.eq_zero_of_le_zero (hn0 ▸ hc₁ ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ k))
      have hz₂ : c₂ k = 0 :=
        Nat.eq_zero_of_le_zero (hn0 ▸ hc₂ ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ k))
      exact hz₁.trans hz₂.symm
    · have hcast : ∀ c : Fin m → ℕ,
          f c = ((∑ k : Fin m, c k * (n + 1) ^ (k : ℕ) : ℕ) : ℝ) := by
        intro c
        simp only [f, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, mul_comm]
      rw [hcast c₁, hcast c₂] at hfc
      have hnat : (∑ k : Fin m, c₁ k * (n + 1) ^ (k : ℕ)) =
          ∑ k : Fin m, c₂ k * (n + 1) ^ (k : ℕ) := Nat.cast_injective hfc
      have hlt : ∀ {c : Fin m → ℕ}, c ∈ Δ → ∀ k : Fin m, c k < n + 1 := by
        intro c hc k
        have hle : c k ≤ ∑ j : Fin m, c j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
        have hsum : ∑ j : Fin m, c j = n := hc
        exact Nat.lt_succ_of_le (hsum ▸ hle)
      have hB2 : 2 ≤ n + 1 := Nat.add_le_add_right (Nat.one_le_iff_ne_zero.mpr hn0) 1
      exact base_digits_inj hB2 (hlt hc₁) (hlt hc₂) hnat
  have hΔ_ne : Δ.Nonempty := ⟨C (fun _ ↦ 0), counts_sum_eq (fun _ ↦ 0)⟩
  exact (isSufficientStatistic_counts_categorical n (I := Fin m)).comp_of_injectiveOn
    (measurable_of_countable C) (Set.to_countable Δ) hΔ_ne (fun x ↦ counts_sum_eq x)
    (measurable_of_countable f) hinj

end ExponentialFamilies

end ProbabilityTheory
