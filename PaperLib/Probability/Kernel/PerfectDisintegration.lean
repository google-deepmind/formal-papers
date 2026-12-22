/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.MeasureTheory.Measure.ThickSubset
public import PaperLib.Statistics.Causal.Intervention

/-!
# Disintegration of Perfect Probability Measures and General Bayesian Inversion

This module develops regular conditional probability (disintegration) theorems for perfect
probability measures on countably generated measurable spaces and extends the general Bayesian
inversion calculus for `ProbabilityTheory.IsBayesianInverse` (imported from
`PaperLib.Statistics.Causal.Intervention`). All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `MeasurableSpace.marczewskiReal`: the Marczewski real-valued pullback map
  `embeddingReal (ℕ → Bool) ∘ mapNatBool X : X → ℝ` on a countably generated measurable space `X`
  (without point separation).

## Main results

- **Permanence of perfection and standard Borel spaces**: `MeasureTheory.IsPerfectMeasure.map`,
  `MeasureTheory.IsPerfectMeasure.of_measurableEmbedding`,
  `MeasureTheory.isPerfectMeasure_map_iff_of_measurableEmbedding`,
  `MeasureTheory.isMarczewskiCompactMeasure_of_innerRegularCompactLTTop`, and
  `MeasureTheory.isPerfectMeasure_of_standardBorelSpace`.
- **Marczewski pullback generation and section measurability**:
  `MeasurableSpace.measurable_marczewskiReal`, `MeasurableSpace.comap_marczewskiReal_eq`,
  `MeasurableSpace.measurableSet_iff_exists_preimage_marczewskiReal`,
  `MeasurableSpace.preimage_section_of_marczewskiReal`,
  `MeasurableSpace.measurable_section_of_marczewskiReal`, and
  `MeasurableSpace.exists_measurable_section_of_subset_range_marczewskiReal`.
- **Disintegration for perfect probability measures**:
  `ProbabilityTheory.map_swap_compProd_eq_iff`,
  `ProbabilityTheory.exists_condKernel_of_isPerfectMeasure`,
  `ProbabilityTheory.exists_sectionKernel_of_isPerfectMeasure`, and
  `ProbabilityTheory.exists_symmetric_condKernels_of_isPerfectMeasure`.
- **General Bayesian inversion calculus and discrete Bayes formula**:
  `ProbabilityTheory.isBayesianInverse_iff_compProd_eq`,
  `ProbabilityTheory.IsBayesianInverse.setLIntegral_eq`,
  `ProbabilityTheory.isBayesianInverse_iff_setLIntegral_eq`,
  `ProbabilityTheory.IsBayesianInverse.symm`, `ProbabilityTheory.IsBayesianInverse.ae_unique`,
  `ProbabilityTheory.IsBayesianInverse.comp_eq_of_absolutelyContinuous`,
  `ProbabilityTheory.IsBayesianInverse.comp`,
  `ProbabilityTheory.IsBayesianInverse.of_leftInverse`,
  `ProbabilityTheory.exists_isBayesianInverse_of_isPerfectMeasure`, and
  `ProbabilityTheory.isBayesianInverse_iff_discrete`.
- **Concrete Gaussian, affine, and binary symmetric channel examples**:
  `ProbabilityTheory.isPerfectMeasure_gaussianReal`,
  `ProbabilityTheory.isBayesianInverse_gaussianReal_add_one`, and
  `ProbabilityTheory.exists_nonDeterministic_isBayesianInverse_and_not_id_bool`.

## References

- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`.
- V. I. Bogachev, *Measure Theory*, Vol. 2, Springer, 2007,
  `doi:10.1007/978-3-540-34514-5`.
- J. K. Pachl, *Disintegration and compact measures*, Math. Scand. 43 (1978), 157–168,
  `doi:10.7146/math.scand.a-11771`.
- T. Fritz, *A synthetic approach to Markov kernels, conditional independence and theorems on
  sufficient statistics*, Adv. Math. 370 (2020), 107239,
  `doi:10.1016/j.aim.2020.107239`.
* Jared Culbertson, Kirk Sturtz, *Bayesian machine learning via category theory*,
  arXiv:1312.1445 (2013) (source licensed under CC-PDDC).
-/

public section

open Set Filter Function
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. Perfect Measures: Pushforward Stability and Standard Borel Spaces -/

namespace MeasureTheory

section PerfectPermanence

/-- Pushforward stability of perfect measures: if `μ` is perfect and `f : X → Y` is measurable,
then `μ.map f` is perfect. -/
theorem IsPerfectMeasure.map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} (hμ : IsPerfectMeasure μ) {f : X → Y} (hf : Measurable f) :
    IsPerfectMeasure (μ.map f) := by
  rw [isPerfectMeasure_iff]
  intro g hg E hE
  obtain ⟨B, hB, hBE, hnull⟩ :=
    (isPerfectMeasure_iff.mp hμ) (g ∘ f) (hg.comp hf) E (hf hE)
  refine ⟨B, hB, hBE, ?_⟩
  rw [preimage_sdiff, Measure.map_apply hf (hE.diff (hg hB))]
  exact hnull

/-- Pullback of perfection along a measurable embedding `e : X → Y`: if `μ.map e` is perfect,
then `μ` is perfect. -/
theorem IsPerfectMeasure.of_measurableEmbedding {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {e : X → Y} (he : MeasurableEmbedding e)
    (hμ : IsPerfectMeasure (μ.map e)) : IsPerfectMeasure μ := by
  rw [isPerfectMeasure_iff]
  intro f hf E hE
  classical
  -- Step 1: Extend `f` to `Y` by zero outside `Set.range e`.
  let g : Y → ℝ := fun y ↦ if hy : y ∈ Set.range e then f (Classical.choose hy) else 0
  have hge : ∀ x : X, g (e x) = f x := fun x ↦ by
    have hx : e x ∈ Set.range e := ⟨x, rfl⟩
    dsimp only [g]
    rw [dite_eq_left hx]
    exact congrArg f (he.injective (Classical.choose_spec hx))
  have hg_preimage : ∀ S : Set ℝ,
      g ⁻¹' S = (e '' (f ⁻¹' S)) ∪ if (0 : ℝ) ∈ S then (Set.range e)ᶜ else ∅ := fun S ↦ by
    ext y
    by_cases hy : y ∈ Set.range e
    · obtain ⟨x, rfl⟩ := hy
      have hnot : e x ∉ if (0 : ℝ) ∈ S then (Set.range e)ᶜ else ∅ := by
        split_ifs <;> simp
      simp [hge x, he.injective.mem_set_image, hnot]
    · have hgy : g y = 0 := dite_eq_right hy
      have hnot : y ∉ e '' (f ⁻¹' S) := fun ⟨x, _, hx⟩ ↦ hy ⟨x, hx⟩
      simp only [mem_preimage, hgy, mem_union, hnot, false_or]
      split_ifs with h0 <;> simp [h0, hy]
  have hg_meas_of : ∀ S : Set ℝ, MeasurableSet (f ⁻¹' S) → MeasurableSet (g ⁻¹' S) := fun S hS ↦ by
    rw [hg_preimage S]
    refine (he.measurableSet_image.mpr hS).union ?_
    split_ifs
    · exact he.measurableSet_range.compl
    · exact MeasurableSet.empty
  have hg_meas : Measurable g := fun S hS ↦ hg_meas_of S (hf hS)
  -- Step 2: Apply perfection of `μ.map e` to `g` and pull the null set back along `e`.
  obtain ⟨B, hB, hBE, hnull⟩ := (isPerfectMeasure_iff.mp hμ) g hg_meas E (hg_meas_of E hE)
  refine ⟨B, hB, hBE, ?_⟩
  rw [preimage_sdiff, Measure.map_apply he.measurable ((hg_meas_of E hE).diff (hg_meas hB)),
    ← preimage_sdiff] at hnull
  have heq : e ⁻¹' (g ⁻¹' (E \ B)) = f ⁻¹' (E \ B) := by
    ext x
    simp only [mem_preimage, hge x]
  rwa [← heq]

/-- A measure `μ` is perfect if and only if its pushforward along a measurable embedding is
perfect. -/
theorem isPerfectMeasure_map_iff_of_measurableEmbedding {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {e : X → Y} (he : MeasurableEmbedding e) :
    IsPerfectMeasure (μ.map e) ↔ IsPerfectMeasure μ :=
  ⟨IsPerfectMeasure.of_measurableEmbedding he, fun h ↦ h.map he.measurable⟩

/-- Every finite compact-inner-regular measure on a Hausdorff topological space with measurable
open sets is Marczewski-compact. -/
theorem isMarczewskiCompactMeasure_of_innerRegularCompactLTTop {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop] :
    IsMarczewskiCompactMeasure μ := by
  rw [isMarczewskiCompactMeasure_iff_forall_eps]
  refine ⟨{K : Set Y | IsCompact K}, isMarczewskiCompactClass_isCompact Y, fun C hC ε hε ↦ ?_⟩
  obtain ⟨K, hKC, hKc, hdiff⟩ :=
    hC.exists_isCompact_sdiff_lt (measure_ne_top μ C) hε.ne'
  exact ⟨K, hKc, K, hKc.isClosed.measurableSet, Subset.rfl, hKC, hdiff⟩

/-- Every finite measure on a standard Borel space is perfect. -/
theorem isPerfectMeasure_of_standardBorelSpace {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] : IsPerfectMeasure μ := by
  have he := measurableEmbedding_embeddingReal X
  have hcomp : IsMarczewskiCompactMeasure (μ.map (embeddingReal X)) :=
    isMarczewskiCompactMeasure_of_innerRegularCompactLTTop (μ.map (embeddingReal X))
  exact IsPerfectMeasure.of_measurableEmbedding he hcomp.isPerfectMeasure

end PerfectPermanence

end MeasureTheory

/-! ### 2. Marczewski Pullback Map for Countably Generated Spaces -/

namespace MeasurableSpace

section MarczewskiReal

/-- The Marczewski real-valued pullback map `X → ℝ` on a countably generated measurable space
(without point separation), defined as `embeddingReal (ℕ → Bool) ∘ mapNatBool X`. -/
@[expose]
noncomputable def marczewskiReal (X : Type*) [MeasurableSpace X] [CountablyGenerated X] :
    X → ℝ :=
  MeasureTheory.embeddingReal (ℕ → Bool) ∘ mapNatBool X

/-- Definitional equation for `MeasurableSpace.marczewskiReal`. -/
theorem marczewskiReal_def (X : Type*) [MeasurableSpace X] [CountablyGenerated X] :
    marczewskiReal X = MeasureTheory.embeddingReal (ℕ → Bool) ∘ mapNatBool X := rfl

@[simp, grind =]
theorem marczewskiReal_apply (X : Type*) [MeasurableSpace X] [CountablyGenerated X] (x : X) :
    marczewskiReal X x = MeasureTheory.embeddingReal (ℕ → Bool) (mapNatBool X x) := rfl

/-- The Marczewski real-valued pullback map `marczewskiReal X` is measurable. -/
@[fun_prop]
theorem measurable_marczewskiReal (X : Type*) [MeasurableSpace X] [CountablyGenerated X] :
    Measurable (marczewskiReal X) :=
  (MeasureTheory.measurable_embeddingReal (ℕ → Bool)).comp (measurable_mapNatBool X)

/-- On any countably generated measurable space `X`, the ambient $\sigma$-algebra equals the
pullback of the Borel $\sigma$-algebra on `ℝ` along `marczewskiReal X`. -/
theorem comap_marczewskiReal_eq (X : Type*) [mX : MeasurableSpace X] [CountablyGenerated X] :
    MeasurableSpace.comap (marczewskiReal X) inferInstance = mX := by
  refine le_antisymm (measurable_marczewskiReal X).comap_le ?_
  conv_lhs => rw [← generateFrom_natGeneratingSequence X]
  refine generateFrom_le ?_
  rintro _ ⟨n, rfl⟩
  let e := MeasureTheory.embeddingReal (ℕ → Bool)
  have he := MeasureTheory.measurableEmbedding_embeddingReal (ℕ → Bool)
  let U : Set (ℕ → Bool) := (fun y : ℕ → Bool ↦ y n) ⁻¹' {true}
  have hU : MeasurableSet U := (measurable_pi_apply n) (measurableSet_singleton true)
  refine ⟨e '' U, he.measurableSet_image.mpr hU, ?_⟩
  change mapNatBool X ⁻¹' (e ⁻¹' (e '' U)) = natGeneratingSequence X n
  rw [he.injective.preimage_image U]
  ext x
  simp [U, mapNatBool]

/-- A subset of a countably generated measurable space `X` is measurable if and only if it is the
preimage of a Borel subset of `ℝ` under `marczewskiReal X`. -/
theorem measurableSet_iff_exists_preimage_marczewskiReal (X : Type*) [MeasurableSpace X]
    [CountablyGenerated X] {A : Set X} :
    MeasurableSet A ↔ ∃ B : Set ℝ, MeasurableSet B ∧ marczewskiReal X ⁻¹' B = A := by
  conv_lhs => rw [← comap_marczewskiReal_eq X]
  exact measurableSet_comap

/-- Any right-inverse section `s : E → X` of `marczewskiReal X` pulls back `marczewskiReal X ⁻¹' B`
to the subtype preimage `((↑) : E → ℝ) ⁻¹' B`. -/
theorem preimage_section_of_marczewskiReal {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    {E : Set ℝ} {s : E → X} (hs : ∀ r : E, marczewskiReal X (s r) = (r : ℝ))
    {A : Set X} {B : Set ℝ} (hAB : marczewskiReal X ⁻¹' B = A) :
    s ⁻¹' A = ((↑) : E → ℝ) ⁻¹' B := by
  ext r
  simp only [mem_preimage, ← hAB, hs r]

/-- Every right-inverse section `s : E → X` of `marczewskiReal X` over any subset `E ⊆ ℝ`
(equipped with the subtype Borel $\sigma$-algebra) is measurable. -/
theorem measurable_section_of_marczewskiReal {X : Type*} [MeasurableSpace X]
    [CountablyGenerated X] {E : Set ℝ} {s : E → X}
    (hs : ∀ r : E, marczewskiReal X (s r) = (r : ℝ)) :
    Measurable s := by
  intro A hA
  obtain ⟨B, hB, hAB⟩ := (measurableSet_iff_exists_preimage_marczewskiReal X).mp hA
  rw [preimage_section_of_marczewskiReal hs hAB]
  exact measurable_subtypeVal hB

/-- Every subset `E ⊆ Set.range (marczewskiReal X)` admits a measurable right-inverse section
`s : E → X` satisfying `marczewskiReal X (s r) = r`. -/
theorem exists_measurable_section_of_subset_range_marczewskiReal {X : Type*} [MeasurableSpace X]
    [CountablyGenerated X] {E : Set ℝ} (hE : E ⊆ Set.range (marczewskiReal X)) :
    ∃ s : E → X, Measurable s ∧ ∀ r : E, marczewskiReal X (s r) = (r : ℝ) := by
  let s : E → X := fun r ↦ Classical.choose (hE r.property)
  have hs : ∀ r : E, marczewskiReal X (s r) = (r : ℝ) :=
    fun r ↦ Classical.choose_spec (hE r.property)
  exact ⟨s, measurable_section_of_marczewskiReal hs, hs⟩

end MarczewskiReal

end MeasurableSpace

/-! ### 3. Disintegration Theorem for Perfect Probability Measures -/

namespace ProbabilityTheory

open MeasureTheory

section Disintegration

/-- Swapped composition-product equality `(μ ⊗ₘ K).map Prod.swap = J` is equivalent to the
rectangular disintegration identity `∫⁻ y in B, K y A ∂μ = J (A ×ˢ B)` for all measurable sets
`A` and `B`. -/
theorem map_swap_compProd_eq_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {K : Kernel Y X} [IsFiniteKernel K]
    {J : Measure (X × Y)} :
    (μ ⊗ₘ K).map Prod.swap = J ↔
      ∀ (A : Set X) (B : Set Y), MeasurableSet A → MeasurableSet B →
        ∫⁻ y in B, K y A ∂μ = J (A ×ˢ B) := by
  rw [Measure.ext_prod_iff]
  constructor
  · intro h A B hA hB
    have hAB := h hA hB
    rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod,
      Measure.compProd_apply_prod hB hA] at hAB
    exact hAB
  · intro h A B hA hB
    rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod,
      Measure.compProd_apply_prod hB hA]
    exact h A B hA hB

private lemma measure_inter_eq_of_compl_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {S T : Set α} (hT : MeasurableSet T) (hTc : μ Tᶜ = 0) :
    μ (S ∩ T) = μ S := by
  have hdiff : μ (S \ T) = 0 := measure_mono_null (fun x hx ↦ hx.2) hTc
  have hsplit := measure_inter_add_sdiff S hT (μ := μ)
  rw [hdiff, add_zero] at hsplit
  exact hsplit

private lemma map_swap_eq_iff_eq_map_swap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure (Y × X)} {ν : Measure (X × Y)} :
    μ.map Prod.swap = ν ↔ μ = ν.map Prod.swap := by
  constructor
  · intro h
    rw [← h, Measure.map_map measurable_swap measurable_swap]
    simp [Function.comp_def]
  · intro h
    rw [h, Measure.map_map measurable_swap measurable_swap]
    simp [Function.comp_def]

/-- **Disintegration theorem for perfect probability measures**: if `J` is a perfect probability
measure on `X × Y` with `X` countably generated, there exists a Markov kernel `K : Kernel Y X`
whose fibers `K y` are all perfect probability measures and which disintegrates `J` via
`(J.snd ⊗ₘ K).map Prod.swap = J`; moreover, `K` is `J.snd`-almost everywhere unique among Markov
kernels disintegrating `J`. -/
theorem exists_condKernel_of_isPerfectMeasure {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] [MeasurableSpace Y]
    (J : Measure (X × Y)) [IsProbabilityMeasure J] (hJ : IsPerfectMeasure J) :
    ∃ (K : Kernel Y X) (_ : IsMarkovKernel K),
      (∀ y, IsPerfectMeasure (K y)) ∧
      (J.snd ⊗ₘ K).map Prod.swap = J ∧
      (∀ (K' : Kernel Y X) [IsMarkovKernel K'],
        (J.snd ⊗ₘ K').map Prod.swap = J → K' =ᵐ[J.snd] K) := by
  -- Step 1: Concentrate `φ ∘ Prod.fst` on a nonempty Borel set `B ⊆ Set.range φ` of full measure.
  let φ : X → ℝ := MeasurableSpace.marczewskiReal X
  have hφ : Measurable φ := MeasurableSpace.measurable_marczewskiReal X
  have hφ_fst : Measurable (φ ∘ Prod.fst : X × Y → ℝ) := hφ.comp measurable_fst
  have hpre_univ : (φ ∘ Prod.fst : X × Y → ℝ) ⁻¹' Set.range φ = Set.univ := by
    ext ⟨x, y⟩
    simp [Function.comp_def]
  obtain ⟨B, hB, hB_sub, hB_sdiff_null⟩ :=
    (isPerfectMeasure_iff.mp hJ) (φ ∘ Prod.fst) hφ_fst (Set.range φ)
      (hpre_univ ▸ MeasurableSet.univ)
  have hpre_compl_eq :
      ((φ ∘ Prod.fst : X × Y → ℝ) ⁻¹' B)ᶜ = (φ ∘ Prod.fst) ⁻¹' (Set.range φ \ B) := by
    ext ⟨x, y⟩
    simp [Function.comp_def]
  have hBc_null : J ((φ ∘ Prod.fst : X × Y → ℝ) ⁻¹' B)ᶜ = 0 := by
    rw [hpre_compl_eq]
    exact hB_sdiff_null
  have hB_full : J ((φ ∘ Prod.fst : X × Y → ℝ) ⁻¹' B) = 1 :=
    (prob_compl_eq_zero_iff (hφ_fst hB)).mp hBc_null
  have hB_ne : B.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, preimage_empty, measure_empty] at hB_full
    exact zero_ne_one hB_full
  have : Nonempty B := hB_ne.to_subtype
  have : StandardBorelSpace B := hB.standardBorel
  -- Step 2: Transfer `J` to a probability measure `J_B` on `Y × B` with first marginal `J.snd`.
  let ψ : X × Y → Y × ℝ := fun p ↦ (p.2, φ p.1)
  have hψ : Measurable ψ := measurable_snd.prodMk hφ_fst
  let ι : Y × B → Y × ℝ := Prod.map id ((↑) : B → ℝ)
  have hι : MeasurableEmbedding ι :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtypeVal hB)
  let J_B : Measure (Y × B) := (J.map ψ).comap ι
  have hJB_rect : ∀ (D : Set Y) (C : Set ℝ), MeasurableSet D → MeasurableSet C →
      J_B (D ×ˢ (((↑) : B → ℝ) ⁻¹' C)) = J ((φ ⁻¹' C) ×ˢ D) := fun D C hD hC ↦ by
    have hrect_meas : MeasurableSet (D ×ˢ (((↑) : B → ℝ) ⁻¹' C)) :=
      hD.prod (measurable_subtypeVal hC)
    rw [Measure.comap_apply ι hι.injective (fun _ hs ↦ hι.measurableSet_image.mpr hs) (J.map ψ)
      hrect_meas]
    have himg : ι '' (D ×ˢ (((↑) : B → ℝ) ⁻¹' C)) = D ×ˢ (C ∩ B) := by
      ext ⟨y, r⟩
      simp only [ι, mem_image, mem_prod, mem_preimage, mem_inter_iff]
      constructor
      · rintro ⟨⟨y', ⟨r', hr'B⟩⟩, ⟨hy'D, hr'C⟩, hpair⟩
        cases hpair
        exact ⟨hy'D, hr'C, hr'B⟩
      · rintro ⟨hyD, hrC, hrB⟩
        exact ⟨(y, ⟨r, hrB⟩), ⟨hyD, hrC⟩, rfl⟩
    rw [himg, Measure.map_apply hψ (hD.prod (hC.inter hB))]
    have hpre_eq :
        ψ ⁻¹' (D ×ˢ (C ∩ B)) = ((φ ⁻¹' C) ×ˢ D) ∩ ((φ ∘ Prod.fst : X × Y → ℝ) ⁻¹' B) := by
      ext ⟨x, y⟩
      simp [ψ, Function.comp_def, and_comm, and_left_comm]
    rw [hpre_eq]
    exact measure_inter_eq_of_compl_null (hφ_fst hB) hBc_null
  have hJB_prob : IsProbabilityMeasure J_B := by
    refine ⟨?_⟩
    have h1 := hJB_rect Set.univ Set.univ MeasurableSet.univ MeasurableSet.univ
    simpa only [preimage_univ, univ_prod_univ, measure_univ] using h1
  have hJB_fst : J_B.fst = J.snd := by
    ext D hD
    rw [Measure.fst_apply hD, Measure.snd_apply hD]
    have h1 := hJB_rect D Set.univ hD MeasurableSet.univ
    simpa only [preimage_univ, prod_univ, univ_prod] using h1
  -- Step 3: Disintegrate `J_B` on the standard Borel space `B` and push forward along a section.
  obtain ⟨s, hs_meas, hs_inv⟩ :=
    MeasurableSpace.exists_measurable_section_of_subset_range_marczewskiReal hB_sub
  let K : Kernel Y X := J_B.condKernel.map s
  have hK_markov : IsMarkovKernel K := Kernel.IsMarkovKernel.map J_B.condKernel hs_meas
  have hK_perf : ∀ y, IsPerfectMeasure (K y) := fun y ↦ by
    rw [Kernel.map_apply _ hs_meas]
    exact (isPerfectMeasure_of_standardBorelSpace (J_B.condKernel y)).map hs_meas
  -- Step 4: Verify disintegration on measurable rectangles and `J.snd`-a.e. uniqueness.
  have hK_disint : (J.snd ⊗ₘ K).map Prod.swap = J := by
    rw [map_swap_compProd_eq_iff]
    intro A D hA hD
    obtain ⟨C, hC, hCA⟩ :=
      (MeasurableSpace.measurableSet_iff_exists_preimage_marczewskiReal X).mp hA
    have hs_pre : s ⁻¹' A = ((↑) : B → ℝ) ⁻¹' C :=
      MeasurableSpace.preimage_section_of_marczewskiReal hs_inv hCA
    calc
      ∫⁻ y in D, K y A ∂J.snd
          = ∫⁻ y in D, J_B.condKernel y (((↑) : B → ℝ) ⁻¹' C) ∂J_B.fst := by
        rw [hJB_fst]
        refine setLIntegral_congr_fun hD fun y _ ↦ ?_
        rw [Kernel.map_apply' _ hs_meas _ hA, hs_pre]
      _ = (J_B.fst ⊗ₘ J_B.condKernel) (D ×ˢ (((↑) : B → ℝ) ⁻¹' C)) :=
        (Measure.compProd_apply_prod hD (measurable_subtypeVal hC)).symm
      _ = J_B (D ×ˢ (((↑) : B → ℝ) ⁻¹' C)) := by rw [J_B.disintegrate J_B.condKernel]
      _ = J ((φ ⁻¹' C) ×ˢ D) := hJB_rect D C hD hC
      _ = J (A ×ˢ D) := by rw [hCA]
  refine ⟨K, hK_markov, hK_perf, hK_disint, fun K' _ hK' ↦ ?_⟩
  have hcomp : J.snd ⊗ₘ K' = J.snd ⊗ₘ K := by
    rw [map_swap_eq_iff_eq_map_swap.mp hK', map_swap_eq_iff_eq_map_swap.mp hK_disint]
  exact Kernel.ae_eq_of_compProd_eq hcomp

private lemma prod_dirac_eq_map_prodMk_right {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (y : Y) :
    μ.prod (Measure.dirac y) = μ.map (fun x ↦ (x, y)) := by
  have hm : Measurable (fun x : X ↦ (x, y)) := measurable_id.prodMk measurable_const
  ext s hs
  rw [Measure.prod_apply hs, Measure.map_apply hm hs]
  have hfun : ∀ x : X, Measure.dirac y (Prod.mk x ⁻¹' s) =
      ((fun x : X ↦ (x, y)) ⁻¹' s).indicator 1 x := fun x ↦ by
    rw [Measure.dirac_apply' y (measurable_prodMk_left hs)]
    rfl
  simp_rw [hfun]
  exact lintegral_indicator_one (hm hs)

private lemma setLIntegral_deterministic_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (J : Measure (X × Y)) {A : Set X} {B C : Set Y}
    (hC : MeasurableSet C) :
    ∫⁻ p in A ×ˢ B,
        (Kernel.deterministic Prod.snd measurable_snd : Kernel (X × Y) Y) p C ∂J =
      J (A ×ˢ (B ∩ C)) := by
  have hfun : ∀ p : X × Y,
      (Kernel.deterministic Prod.snd measurable_snd : Kernel (X × Y) Y) p C =
        (Set.univ ×ˢ C).indicator 1 p := fun p ↦ by
    rw [Kernel.deterministic_apply' _ _ hC]
    by_cases hp : p.2 ∈ C <;> simp [hp]
  simp_rw [hfun]
  rw [lintegral_indicator_one (MeasurableSet.univ.prod hC),
    Measure.restrict_apply (MeasurableSet.univ.prod hC), Set.prod_inter_prod, Set.univ_inter,
    Set.inter_comm C B]

/-- **Graph-section disintegration for perfect probability measures**: if `J` is a perfect
probability measure on `X × Y` with both `X` and `Y` countably generated, there exists a Markov
kernel `f : Kernel Y (X × Y)` with perfect fibers such that `f ∘ₘ J.snd = J`,
`Kernel.deterministic Prod.snd measurable_snd ∘ₖ f = Kernel.id`, and the Bayesian inversion
identity holds on all measurable rectangles; moreover, `f` is `J.snd`-almost everywhere unique
among Markov kernels satisfying that rectangular identity. -/
theorem exists_sectionKernel_of_isPerfectMeasure {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    (J : Measure (X × Y)) [IsProbabilityMeasure J] (hJ : IsPerfectMeasure J) :
    ∃ (f : Kernel Y (X × Y)) (_ : IsMarkovKernel f),
      (∀ y, IsPerfectMeasure (f y)) ∧
      f ∘ₘ J.snd = J ∧
      Kernel.deterministic Prod.snd measurable_snd ∘ₖ f = Kernel.id ∧
      (∀ (A : Set X) (B C : Set Y), MeasurableSet A → MeasurableSet B → MeasurableSet C →
        ∫⁻ p in A ×ˢ B,
            (Kernel.deterministic Prod.snd measurable_snd : Kernel (X × Y) Y) p C ∂J =
          ∫⁻ y in C, f y (A ×ˢ B) ∂J.snd) ∧
      (∀ (f' : Kernel Y (X × Y)) [IsMarkovKernel f'],
        (∀ (A : Set X) (B C : Set Y), MeasurableSet A → MeasurableSet B → MeasurableSet C →
          ∫⁻ p in A ×ˢ B,
              (Kernel.deterministic Prod.snd measurable_snd : Kernel (X × Y) Y) p C ∂J =
            ∫⁻ y in C, f' y (A ×ˢ B) ∂J.snd) →
        f' =ᵐ[J.snd] f) := by
  obtain ⟨K, hK_markov, hK_perf, hK_disint, _⟩ := exists_condKernel_of_isPerfectMeasure J hJ
  let f : Kernel Y (X × Y) := K ×ₖ Kernel.id
  have hf_markov : IsMarkovKernel f := by dsimp only [f]; infer_instance
  have hf_perf : ∀ y, IsPerfectMeasure (f y) := fun y ↦ by
    have hfy : f y = (K y).map (fun x ↦ (x, y)) := by
      rw [Kernel.prod_apply, Kernel.id_apply, prod_dirac_eq_map_prodMk_right]
    rw [hfy]
    exact (hK_perf y).map (measurable_id.prodMk measurable_const)
  have hf_push : f ∘ₘ J.snd = J := by
    calc
      f ∘ₘ J.snd = (Kernel.map (Kernel.id ×ₖ K) Prod.swap) ∘ₘ J.snd := by
        rw [Kernel.map_prod_swap]
      _ = ((Kernel.id ×ₖ K) ∘ₘ J.snd).map Prod.swap :=
        (Measure.map_comp J.snd (Kernel.id ×ₖ K) measurable_swap).symm
      _ = (J.snd ⊗ₘ K).map Prod.swap := by rw [← Measure.compProd_eq_comp_prod]
      _ = J := hK_disint
  have hf_sect :
      Kernel.deterministic Prod.snd measurable_snd ∘ₖ f = Kernel.id := by
    rw [Kernel.deterministic_comp_eq_map, ← Kernel.snd_eq]
    exact Kernel.snd_prod K Kernel.id
  have hf_rect : ∀ (A : Set X) (B C : Set Y),
      MeasurableSet A → MeasurableSet B → MeasurableSet C →
      ∫⁻ p in A ×ˢ B,
          (Kernel.deterministic Prod.snd measurable_snd : Kernel (X × Y) Y) p C ∂J =
        ∫⁻ y in C, f y (A ×ˢ B) ∂J.snd := fun A B C hA hB hC ↦ by
    rw [setLIntegral_deterministic_snd J hC]
    have hfun : ∀ y : Y, f y (A ×ˢ B) = B.indicator (fun y ↦ K y A) y := fun y ↦ by
      rw [Kernel.prod_apply_prod, Kernel.id_apply, Measure.dirac_apply' y hB]
      by_cases hy : y ∈ B <;> simp [hy]
    simp_rw [hfun]
    rw [lintegral_indicator hB, Measure.restrict_restrict hB]
    exact ((map_swap_compProd_eq_iff.mp hK_disint) A (B ∩ C) hA (hB.inter hC)).symm
  refine ⟨f, hf_markov, hf_perf, hf_push, hf_sect, hf_rect, fun f' _ hf' ↦ ?_⟩
  refine Kernel.ae_eq_of_compProd_eq ?_
  refine Measure.ext_prod₃ fun {C A B} hC hA hB ↦ ?_
  rw [Measure.compProd_apply_prod hC (hA.prod hB), Measure.compProd_apply_prod hC (hA.prod hB),
    ← hf' A B C hA hB hC, hf_rect A B C hA hB hC]

/-- **Symmetric disintegration corollary for perfect probability measures**: if `J` is a perfect
probability measure on `X × Y` with both `X` and `Y` countably generated, there simultaneously
exist graph-section Markov kernels `f : Kernel Y (X × Y)` and `g : Kernel X (X × Y)` with perfect
fibers whose marginal projections `h := Kernel.deterministic Prod.snd measurable_snd ∘ₖ g` and
`k := Kernel.deterministic Prod.fst measurable_fst ∘ₖ f` satisfy `h ∘ₘ J.fst = J.snd`,
`k ∘ₘ J.snd = J.fst`, and `∫⁻ x in U, h x V ∂J.fst = J (U ×ˢ V) = ∫⁻ y in V, k y U ∂J.snd` for
all measurable `U` and `V`. -/
theorem exists_symmetric_condKernels_of_isPerfectMeasure {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y]
    (J : Measure (X × Y)) [IsProbabilityMeasure J] (hJ : IsPerfectMeasure J) :
    ∃ (f : Kernel Y (X × Y)) (_ : IsMarkovKernel f)
      (g : Kernel X (X × Y)) (_ : IsMarkovKernel g),
      (∀ y, IsPerfectMeasure (f y)) ∧
      (∀ x, IsPerfectMeasure (g x)) ∧
      f ∘ₘ J.snd = J ∧
      g ∘ₘ J.fst = J ∧
      (Kernel.deterministic Prod.snd measurable_snd ∘ₖ g) ∘ₘ J.fst = J.snd ∧
      (Kernel.deterministic Prod.fst measurable_fst ∘ₖ f) ∘ₘ J.snd = J.fst ∧
      (∀ (U : Set X) (V : Set Y), MeasurableSet U → MeasurableSet V →
        ∫⁻ x in U, (Kernel.deterministic Prod.snd measurable_snd ∘ₖ g) x V ∂J.fst =
          J (U ×ˢ V) ∧
        J (U ×ˢ V) =
          ∫⁻ y in V, (Kernel.deterministic Prod.fst measurable_fst ∘ₖ f) y U ∂J.snd) := by
  obtain ⟨f, hf_markov, hf_perf, hf_push, _, hf_rect, _⟩ :=
    exists_sectionKernel_of_isPerfectMeasure J hJ
  have hJswap_prob : IsProbabilityMeasure (J.map Prod.swap) :=
    ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ, measure_univ]⟩
  obtain ⟨g₀, hg₀_markov, hg₀_perf, hg₀_push, _, hg₀_rect, _⟩ :=
    exists_sectionKernel_of_isPerfectMeasure (J.map Prod.swap) (hJ.map measurable_swap)
  let g : Kernel X (X × Y) := g₀.map Prod.swap
  have hg_markov : IsMarkovKernel g := Kernel.IsMarkovKernel.map g₀ measurable_swap
  have hg_perf : ∀ x, IsPerfectMeasure (g x) := fun x ↦ by
    rw [Kernel.map_apply _ measurable_swap]
    exact (hg₀_perf x).map measurable_swap
  have hg_push : g ∘ₘ J.fst = J := by
    calc
      g ∘ₘ J.fst = (g₀.map Prod.swap) ∘ₘ (J.map Prod.swap).snd := by
        rw [Measure.snd_map_swap]
      _ = (g₀ ∘ₘ (J.map Prod.swap).snd).map Prod.swap :=
        (Measure.map_comp _ g₀ measurable_swap).symm
      _ = (J.map Prod.swap).map Prod.swap := by rw [hg₀_push]
      _ = J := by
        rw [Measure.map_map measurable_swap measurable_swap]
        simp [Function.comp_def]
  have hh_push : (Kernel.deterministic Prod.snd measurable_snd ∘ₖ g) ∘ₘ J.fst = J.snd := by
    rw [← Measure.comp_assoc, hg_push, Measure.deterministic_comp_eq_map]; rfl
  have hk_push : (Kernel.deterministic Prod.fst measurable_fst ∘ₖ f) ∘ₘ J.snd = J.fst := by
    rw [← Measure.comp_assoc, hf_push, Measure.deterministic_comp_eq_map]; rfl
  refine ⟨f, hf_markov, g, hg_markov, hf_perf, hg_perf, hf_push, hg_push, hh_push, hk_push,
    fun U V hU hV ↦ ⟨?_, ?_⟩⟩
  · have hstep : ∀ x : X,
        (Kernel.deterministic Prod.snd measurable_snd ∘ₖ g) x V = g₀ x (V ×ˢ Set.univ) :=
      fun x ↦ by
        rw [Kernel.deterministic_comp_eq_map, Kernel.map_apply' _ measurable_snd _ hV,
          Kernel.map_apply' _ measurable_swap _ (measurable_snd hV)]
        congr 1
        ext ⟨v, u⟩
        simp
    simp_rw [hstep]
    have hrect := hg₀_rect V Set.univ U hV MeasurableSet.univ hU
    rw [Measure.snd_map_swap] at hrect
    rw [← hrect, setLIntegral_deterministic_snd (J.map Prod.swap) hU,
      Set.univ_inter, Measure.map_apply measurable_swap (hV.prod hU), Set.preimage_swap_prod]
  · have hstep : ∀ y : Y,
        (Kernel.deterministic Prod.fst measurable_fst ∘ₖ f) y U = f y (U ×ˢ Set.univ) :=
      fun y ↦ by
        rw [Kernel.deterministic_comp_eq_map, Kernel.map_apply' _ measurable_fst _ hU,
          Set.prod_univ]
    simp_rw [hstep]
    have hrect := hf_rect U Set.univ V hU MeasurableSet.univ hV
    rw [← hrect, setLIntegral_deterministic_snd J hV, Set.univ_inter]

end Disintegration

/-! ### 4. General Bayesian Inversion (`ProbabilityTheory.IsBayesianInverse`) -/

section BayesianInversion

/-- Swapped composition-product characterization of `ProbabilityTheory.IsBayesianInverse`:
`IsBayesianInverse P S I` holds if and only if `((S ∘ₘ P) ⊗ₘ I).map Prod.swap = P ⊗ₘ S`. -/
theorem isBayesianInverse_iff_compProd_eq {H D : Type*} [MeasurableSpace H] [MeasurableSpace D]
    (P : Measure H) (S : Kernel H D) (I : Kernel D H) :
    IsBayesianInverse P S I ↔ ((S ∘ₘ P) ⊗ₘ I).map Prod.swap = P ⊗ₘ S :=
  ⟨IsBayesianInverse.map_swap, fun h ↦ (isBayesianInverse_iff P S I).mpr <|
    map_swap_eq_iff_eq_map_swap.mp h⟩

/-- Every Bayesian inverse satisfies the rectangular integral balance identity
`∫⁻ h in A, S h B ∂P = ∫⁻ d in B, I d A ∂(S ∘ₘ P)` for all measurable `A` and `B`. -/
theorem IsBayesianInverse.setLIntegral_eq {H D : Type*} [MeasurableSpace H] [MeasurableSpace D]
    {P : Measure H} [SFinite P] {S : Kernel H D} [IsSFiniteKernel S]
    {I : Kernel D H} [IsSFiniteKernel I] (h : IsBayesianInverse P S I)
    {A : Set H} {B : Set D} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ h in A, S h B ∂P = ∫⁻ d in B, I d A ∂(S ∘ₘ P) := by
  have hAB := congrArg (fun μ : Measure (H × D) ↦ μ (A ×ˢ B)) h.map_swap
  rw [Measure.map_apply measurable_swap (hA.prod hB), Set.preimage_swap_prod,
    Measure.compProd_apply_prod hB hA, Measure.compProd_apply_prod hA hB] at hAB
  exact hAB.symm

/-- For finite prior and finite kernels, `IsBayesianInverse P S I` is equivalent to the rectangular
integral balance identity `∫⁻ h in A, S h B ∂P = ∫⁻ d in B, I d A ∂(S ∘ₘ P)` on all measurable
sets `A` and `B`. -/
theorem isBayesianInverse_iff_setLIntegral_eq {H D : Type*}
    [MeasurableSpace H] [MeasurableSpace D]
    (P : Measure H) [IsFiniteMeasure P] (S : Kernel H D) [IsFiniteKernel S]
    (I : Kernel D H) [IsFiniteKernel I] :
    IsBayesianInverse P S I ↔
      ∀ (A : Set H) (B : Set D), MeasurableSet A → MeasurableSet B →
        ∫⁻ h in A, S h B ∂P = ∫⁻ d in B, I d A ∂(S ∘ₘ P) := by
  rw [isBayesianInverse_iff_compProd_eq, map_swap_compProd_eq_iff]
  refine ⟨fun h A B hA hB ↦ ?_, fun h A B hA hB ↦ ?_⟩
  · rw [← Measure.compProd_apply_prod hA hB, ← h A B hA hB]
  · rw [Measure.compProd_apply_prod hA hB, h A B hA hB]

/-- Symmetry of Bayesian inversion: if `I` is a Bayesian inverse of a Markov kernel `S` under an
`SFinite` prior `P`, then `S` is a Bayesian inverse of `I` under `S ∘ₘ P`. -/
theorem IsBayesianInverse.symm {H D : Type*} [MeasurableSpace H] [MeasurableSpace D]
    {P : Measure H} [SFinite P] {S : Kernel H D} [IsMarkovKernel S]
    {I : Kernel D H} [IsSFiniteKernel I] (h : IsBayesianInverse P S I) :
    IsBayesianInverse (S ∘ₘ P) I S := by
  rw [isBayesianInverse_iff, h.comp_eq_self, h.map_swap]

/-- Almost-everywhere uniqueness of Bayesian inverses: when `D` is countable or `H` is countably
generated, any two finite Bayesian inverses `I` and `I'` of `(P, S)` agree `(S ∘ₘ P)`-almost
everywhere. -/
theorem IsBayesianInverse.ae_unique {H D : Type*} [MeasurableSpace H] [MeasurableSpace D]
    [MeasurableSpace.CountableOrCountablyGenerated D H]
    {P : Measure H} [IsFiniteMeasure P] {S : Kernel H D} [IsFiniteKernel S]
    {I I' : Kernel D H} [IsFiniteKernel I] [IsFiniteKernel I']
    (hI : IsBayesianInverse P S I) (hI' : IsBayesianInverse P S I') :
    I =ᵐ[S ∘ₘ P] I' :=
  Kernel.ae_eq_of_compProd_eq <|
    ((isBayesianInverse_iff P S I).mp hI).trans ((isBayesianInverse_iff P S I').mp hI').symm

/-- Canonical pushforward along absolutely continuous measures: if `I` and `I'` are finite Bayesian
inverses of `(P, S)` (with `D` countable or `H` countably generated) and `μ ≪ S ∘ₘ P`, then
`I ∘ₘ μ = I' ∘ₘ μ`. -/
theorem IsBayesianInverse.comp_eq_of_absolutelyContinuous {H D : Type*}
    [MeasurableSpace H] [MeasurableSpace D]
    [MeasurableSpace.CountableOrCountablyGenerated D H]
    {P : Measure H} [IsFiniteMeasure P] {S : Kernel H D} [IsFiniteKernel S]
    {I I' : Kernel D H} [IsFiniteKernel I] [IsFiniteKernel I']
    (hI : IsBayesianInverse P S I) (hI' : IsBayesianInverse P S I')
    {μ : Measure D} (hμ : μ ≪ S ∘ₘ P) :
    I ∘ₘ μ = I' ∘ₘ μ :=
  Measure.comp_congr (hμ.ae_eq (hI.ae_unique hI'))

private lemma parallelComp_comp_copy_of_isBayesianInverse {H D : Type*}
    [MeasurableSpace H] [MeasurableSpace D]
    {P : Measure H} [SFinite P] {S : Kernel H D} [IsSFiniteKernel S]
    {I : Kernel D H} (h : IsBayesianInverse P S I) :
    (Kernel.id ∥ₖ I) ∘ₘ Kernel.copy D ∘ₘ S ∘ₘ P =
      (S ∥ₖ Kernel.id) ∘ₘ Kernel.copy H ∘ₘ P := by
  calc
    (Kernel.id ∥ₖ I) ∘ₘ Kernel.copy D ∘ₘ S ∘ₘ P
        = (S ∘ₘ P) ⊗ₘ I := (Measure.compProd_eq_parallelComp_comp_copy_comp).symm
    _ = Kernel.swap H D ∘ₘ (P ⊗ₘ S) := by
        rw [(isBayesianInverse_iff P S I).mp h, Measure.swap_comp]
    _ = Kernel.swap H D ∘ₘ (Kernel.id ∥ₖ S) ∘ₘ Kernel.copy H ∘ₘ P := by
        rw [Measure.compProd_eq_parallelComp_comp_copy_comp]
    _ = (S ∥ₖ Kernel.id) ∘ₘ Kernel.copy H ∘ₘ P := by
        rw [Measure.comp_assoc, Kernel.swap_parallelComp, Measure.comp_assoc,
          Kernel.comp_assoc, Kernel.swap_copy, Measure.comp_assoc]

/-- **Contravariant composition of Bayesian inverses**: if `I₁` is a Bayesian inverse of `S₁` under
`P` and `I₂` is a Bayesian inverse of `S₂` under `S₁ ∘ₘ P`, then `I₁ ∘ₖ I₂` is a Bayesian inverse
of `S₂ ∘ₖ S₁` under `P`. -/
theorem IsBayesianInverse.comp {H₁ H₂ H₃ : Type*}
    [MeasurableSpace H₁] [MeasurableSpace H₂] [MeasurableSpace H₃]
    {P : Measure H₁} [SFinite P]
    {S₁ : Kernel H₁ H₂} [IsSFiniteKernel S₁]
    {S₂ : Kernel H₂ H₃} [IsSFiniteKernel S₂]
    {I₁ : Kernel H₂ H₁} [IsSFiniteKernel I₁]
    {I₂ : Kernel H₃ H₂} [IsSFiniteKernel I₂]
    (h₁ : IsBayesianInverse P S₁ I₁)
    (h₂ : IsBayesianInverse (S₁ ∘ₘ P) S₂ I₂) :
    IsBayesianInverse P (S₂ ∘ₖ S₁) (I₁ ∘ₖ I₂) := by
  rw [isBayesianInverse_iff, ← Measure.comp_assoc]
  calc
    (S₂ ∘ₘ S₁ ∘ₘ P) ⊗ₘ (I₁ ∘ₖ I₂)
        = (Kernel.id ∥ₖ I₁) ∘ₘ ((S₂ ∘ₘ S₁ ∘ₘ P) ⊗ₘ I₂) :=
      Measure.parallelComp_comp_compProd.symm
    _ = (Kernel.id ∥ₖ I₁) ∘ₘ (Kernel.id ∥ₖ I₂) ∘ₘ Kernel.copy H₃ ∘ₘ S₂ ∘ₘ S₁ ∘ₘ P := by
      rw [Measure.compProd_eq_parallelComp_comp_copy_comp]
    _ = (Kernel.id ∥ₖ I₁) ∘ₘ (S₂ ∥ₖ Kernel.id) ∘ₘ Kernel.copy H₂ ∘ₘ S₁ ∘ₘ P := by
      rw [parallelComp_comp_copy_of_isBayesianInverse h₂]
    _ = (S₂ ∥ₖ Kernel.id) ∘ₘ (Kernel.id ∥ₖ I₁) ∘ₘ Kernel.copy H₂ ∘ₘ S₁ ∘ₘ P := by
      rw [Measure.comp_assoc, Kernel.parallelComp_comm, ← Measure.comp_assoc]
    _ = (S₂ ∥ₖ Kernel.id) ∘ₘ (S₁ ∥ₖ Kernel.id) ∘ₘ Kernel.copy H₁ ∘ₘ P := by
      rw [parallelComp_comp_copy_of_isBayesianInverse h₁]
    _ = ((S₂ ∘ₖ S₁) ∥ₖ Kernel.id) ∘ₘ Kernel.copy H₁ ∘ₘ P := by
      rw [Measure.comp_assoc, Kernel.parallelComp_id_right_comp_parallelComp]
    _ = Kernel.swap H₁ H₃ ∘ₘ (Kernel.id ∥ₖ (S₂ ∘ₖ S₁)) ∘ₘ Kernel.copy H₁ ∘ₘ P := by
      symm
      rw [Measure.comp_assoc, Kernel.swap_parallelComp, Measure.comp_assoc,
        Kernel.comp_assoc, Kernel.swap_copy, Measure.comp_assoc]
    _ = Kernel.swap H₁ H₃ ∘ₘ (P ⊗ₘ (S₂ ∘ₖ S₁)) := by
      rw [← Measure.compProd_eq_parallelComp_comp_copy_comp]
    _ = (P ⊗ₘ (S₂ ∘ₖ S₁)).map Prod.swap := Measure.swap_comp

/-- **Deterministic left-inverse criterion**: if `i : H → D` and `ρ : D → H` are measurable with
`ρ (i h) = h` for all `h`, then `Kernel.deterministic ρ hρ` is a Bayesian inverse of
`Kernel.deterministic i hi` for every `SFinite` prior `P`. -/
theorem IsBayesianInverse.of_leftInverse {H D : Type*} [MeasurableSpace H] [MeasurableSpace D]
    (P : Measure H) [SFinite P] {i : H → D} {ρ : D → H}
    (hi : Measurable i) (hρ : Measurable ρ) (hρi : Function.LeftInverse ρ i) :
    IsBayesianInverse P (Kernel.deterministic i hi) (Kernel.deterministic ρ hρ) := by
  have h1 : Measurable (fun d : D ↦ (d, ρ d)) := measurable_id.prodMk hρ
  have h2 : Measurable (fun h : H ↦ (h, i h)) := measurable_id.prodMk hi
  rw [isBayesianInverse_iff, Measure.deterministic_comp_eq_map,
    Measure.compProd_deterministic, Measure.compProd_deterministic,
    Measure.map_map h1 hi, Measure.map_map measurable_swap h2]
  congr 1
  ext h <;> simp [hρi h]

/-- **Existence of Bayesian inverses from perfection**: if `H` is countably generated, `P` is a
probability measure on `H`, `S : Kernel H D` is a Markov kernel, and the joint measure `P ⊗ₘ S` is
perfect, then there exists a Markov Bayesian inverse `I : Kernel D H` with perfect fibers. -/
theorem exists_isBayesianInverse_of_isPerfectMeasure {H D : Type*}
    [MeasurableSpace H] [MeasurableSpace.CountablyGenerated H] [MeasurableSpace D]
    (P : Measure H) [IsProbabilityMeasure P] (S : Kernel H D) [IsMarkovKernel S]
    (hPS : IsPerfectMeasure (P ⊗ₘ S)) :
    ∃ (I : Kernel D H) (_ : IsMarkovKernel I),
      (∀ d, IsPerfectMeasure (I d)) ∧ IsBayesianInverse P S I := by
  obtain ⟨I, hI_markov, hI_perf, hI_disint, _⟩ :=
    exists_condKernel_of_isPerfectMeasure (P ⊗ₘ S) hPS
  rw [Measure.snd_compProd] at hI_disint
  exact ⟨I, hI_markov, hI_perf, (isBayesianInverse_iff_compProd_eq P S I).mpr hI_disint⟩

/-- **Discrete Bayes' formula**: on countable spaces with measurable singletons, `I` is a Bayesian
inverse of `S` under `P` if and only if `S h {d} * P {h} = I d {h} * (S ∘ₘ P) {d}` for all
`h` and `d`. -/
theorem isBayesianInverse_iff_discrete {H D : Type*}
    [MeasurableSpace H] [Countable H] [MeasurableSingletonClass H]
    [MeasurableSpace D] [Countable D] [MeasurableSingletonClass D]
    (P : Measure H) [SFinite P] (S : Kernel H D) [IsSFiniteKernel S]
    (I : Kernel D H) [IsSFiniteKernel I] :
    IsBayesianInverse P S I ↔ ∀ h d, S h {d} * P {h} = I d {h} * (S ∘ₘ P) {d} := by
  rw [isBayesianInverse_iff_compProd_eq, Measure.ext_iff_singleton]
  have heval : ∀ (h : H) (d : D),
      ((S ∘ₘ P) ⊗ₘ I).map Prod.swap {(h, d)} = (P ⊗ₘ S) {(h, d)} ↔
        S h {d} * P {h} = I d {h} * (S ∘ₘ P) {d} := fun h d ↦ by
    rw [← Set.singleton_prod_singleton,
      Measure.map_apply measurable_swap
        ((measurableSet_singleton h).prod (measurableSet_singleton d)),
      Set.preimage_swap_prod,
      Measure.compProd_apply_prod (measurableSet_singleton d) (measurableSet_singleton h),
      Measure.compProd_apply_prod (measurableSet_singleton h) (measurableSet_singleton d),
      Measure.restrict_singleton, Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
      smul_eq_mul, smul_eq_mul, mul_comm ((S ∘ₘ P) {d}), mul_comm (P {h}), eq_comm]
  constructor
  · intro h hd_h hd_d
    exact (heval hd_h hd_d).mp (h (hd_h, hd_d))
  · rintro h ⟨hd_h, hd_d⟩
    exact (heval hd_h hd_d).mpr (h hd_h hd_d)

end BayesianInversion

/-! ### 5. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Every real Gaussian distribution `gaussianReal μ v` (in particular, the standard normal
distribution `gaussianReal 0 1`) is a perfect probability measure. -/
theorem isPerfectMeasure_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    IsPerfectMeasure (gaussianReal μ v) :=
  isPerfectMeasure_of_standardBorelSpace (gaussianReal μ v)

/-- Positive witness on `ℝ`: the standard normal law `gaussianReal 0 1` is perfect, and unit
translation `x ↦ x + 1` has `y ↦ y - 1` as a deterministic Bayesian inverse. -/
theorem isBayesianInverse_gaussianReal_add_one :
    IsPerfectMeasure (gaussianReal 0 1) ∧
      IsBayesianInverse (gaussianReal 0 1)
        (Kernel.deterministic (fun x : ℝ ↦ x + 1) (measurable_id.add_const 1))
        (Kernel.deterministic (fun y : ℝ ↦ y - 1) (measurable_id.sub_const 1)) :=
  ⟨isPerfectMeasure_gaussianReal 0 1,
    IsBayesianInverse.of_leftInverse (gaussianReal 0 1)
      (measurable_id.add_const 1) (measurable_id.sub_const 1) fun x ↦ add_sub_cancel_right x 1⟩

/-- Nontrivial witness on `Bool` via the binary symmetric channel (flip probability `1 / 4` under
the uniform prior): the channel is a non-deterministic Markov kernel whose joint law is perfect,
which is its own Bayesian inverse, and for which `Kernel.id` fails to be a Bayesian inverse. -/
theorem exists_nonDeterministic_isBayesianInverse_and_not_id_bool :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (S : Kernel Bool Bool)
      (_ : IsMarkovKernel S),
      IsPerfectMeasure (P ⊗ₘ S) ∧
      (S false {true} ≠ 0 ∧ S false {false} ≠ 0) ∧
      IsBayesianInverse P S S ∧
      ¬ IsBayesianInverse P S Kernel.id := by
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
  let μ₀ : Measure Bool :=
    (3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true
  let μ₁ : Measure Bool :=
    (1 / 4 : ℝ≥0∞) • Measure.dirac false + (3 / 4 : ℝ≥0∞) • Measure.dirac true
  have h31 : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
    rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num,
      ENNReal.div_self (by norm_num) (by simp)]
  have h13 : (1 / 4 : ℝ≥0∞) + 3 / 4 = 1 := by rw [add_comm, h31]
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1⟩
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by
    simpa only [μ₀, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one] using h31⟩
  have hμ₁_prob : IsProbabilityMeasure μ₁ := ⟨by
    simpa only [μ₁, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one] using h13⟩
  let S : Kernel Bool Bool := Kernel.boolKernel μ₀ μ₁
  have hS_markov : IsMarkovKernel S := by dsimp only [S]; infer_instance
  have hP_false : P {false} = 1 / 2 := by simp [P]
  have hP_true : P {true} = 1 / 2 := by simp [P]
  have hSP_eq : S ∘ₘ P = P := by
    rw [Measure.ext_iff_singleton]
    intro b
    rw [boolKernel_comp_measure]
    cases b <;>
      simp only [hP_true, hP_false, μ₀, μ₁, add_apply, smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _), mem_singleton_iff, indicator_of_mem,
        indicator_of_notMem, Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true,
        Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    · rw [← mul_add, h13, mul_one]
    · rw [← mul_add, h31, mul_one]
  refine ⟨P, hP_prob, S, hS_markov, isPerfectMeasure_of_standardBorelSpace (P ⊗ₘ S), ⟨?_, ?_⟩,
    ?_, ?_⟩
  · simp [S, μ₀]
  · simp [S, μ₀]
  · rw [isBayesianInverse_iff_discrete, hSP_eq]
    intro h d
    cases h <;> cases d <;> simp [S, μ₀, μ₁, hP_false, hP_true]
  · rw [isBayesianInverse_iff_discrete, hSP_eq]
    intro h
    have hft := h false true
    simp [S, μ₀, hP_false, hP_true, Kernel.id_apply] at hft

end Witnesses

end ProbabilityTheory
