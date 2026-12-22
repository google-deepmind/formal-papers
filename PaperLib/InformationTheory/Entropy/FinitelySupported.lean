/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Conditional
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Conditional Shannon Entropy and Mutual Information for Finitely Supported Measures

Discrete Shannon entropy, conditional Shannon entropy, and mutual information for finitely
supported probability measures and random variables on arbitrary measurable singleton spaces
without global `Fintype` hypotheses on the ambient sample or alphabet types.

## Main declarations

- `InformationTheory.IsFinitelySupported`, `InformationTheory.isFinitelySupported_def`,
  `InformationTheory.isFinitelySupported_iff_ae`, `InformationTheory.isFinitelySupported_zero`,
  `InformationTheory.isFinitelySupported_dirac`, `InformationTheory.isFinitelySupported_of_finite`,
  `InformationTheory.IsFinitelySupported.aemeasurable`,
  `InformationTheory.IsFinitelySupported.map`, `InformationTheory.IsFinitelySupported.fst`,
  `InformationTheory.IsFinitelySupported.snd`,
  `InformationTheory.isFinitelySupported_empiricalMeasureOfFintype`,
  `InformationTheory.IsFinitelySupported.measureReal_eq_sum`,
  `InformationTheory.measureReal_singleton_eq_zero_of_compl_null`.
- `InformationTheory.condEntropySupport`, `InformationTheory.condEntropySupport_def`,
  `InformationTheory.condEntropySupport_zero`, `InformationTheory.condEntropySupport_dirac`,
  `InformationTheory.condEntropySupport_eq_condEntropyReal`,
  `InformationTheory.condEntropyRVSupport`, `InformationTheory.condEntropyRVSupport_def`.
- `InformationTheory.shannonEntropyRV_ne_top_of_isFinitelySupported`,
  `InformationTheory.mutualInfoRV_ne_top_of_isFinitelySupported`,
  `InformationTheory.toReal_shannonEntropyRV_eq_sum`,
  `InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVSupport`,
  `InformationTheory.toReal_mutualInfoRV_eq_add_sub_joint_of_isFinitelySupported`,
  `InformationTheory.condEntropyRVSupport_nonneg`,
  `InformationTheory.condEntropyRVSupport_eq_zero_iff`,
  `InformationTheory.condEntropyRVSupport_comp_self`,
  `InformationTheory.condEntropyRVSupport_le_comp_right`,
  `InformationTheory.mutualInfoRV_comp_le_of_isFinitelySupported`,
  `InformationTheory.shannonEntropyRV_comp_le_of_isFinitelySupported`,
  `InformationTheory.condEntropyRVSupport_bool_eq_sum_binEntropy`.

## References

* Nikolaos Nikolaou, Henry Reeve, Gavin Brown, *Margin Maximization as Lossless Maximal
  Compression*, arXiv:2001.10318 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section FinitelySupportedPredicate

variable {α β κ : Type*} [MeasurableSpace α]

/-- A measure `μ` on `α` is *finitely supported* if there exists a finite set `s : Finset α`
whose complement has measure zero. -/
def IsFinitelySupported (μ : Measure α) : Prop :=
  ∃ s : Finset α, μ (s : Set α)ᶜ = 0

/-- Definitional unfolding of `IsFinitelySupported`. -/
lemma isFinitelySupported_def (μ : Measure α) :
    IsFinitelySupported μ ↔ ∃ s : Finset α, μ (s : Set α)ᶜ = 0 :=
  Iff.rfl

/-- On any measurable space, `IsFinitelySupported μ` is equivalent to almost-everywhere
membership in some `Finset α`. -/
theorem isFinitelySupported_iff_ae (μ : Measure α) :
    IsFinitelySupported μ ↔ ∃ s : Finset α, ∀ᵐ x ∂μ, x ∈ s := by
  refine exists_congr fun s ↦ ?_
  rw [ae_iff]
  rfl

/-- The zero measure is finitely supported. -/
@[simp]
theorem isFinitelySupported_zero : IsFinitelySupported (0 : Measure α) :=
  ⟨∅, by simp⟩

/-- Every Dirac measure on a measurable singleton space is finitely supported. -/
@[simp]
theorem isFinitelySupported_dirac [MeasurableSingletonClass α] (a : α) :
    IsFinitelySupported (Measure.dirac a) :=
  ⟨{a}, by simp [Measure.dirac_apply' a (measurableSet_singleton a).compl]⟩

/-- Every measure on a `Finite` type is finitely supported. -/
theorem isFinitelySupported_of_finite [Finite α] (μ : Measure α) : IsFinitelySupported μ := by
  classical
  exact ⟨Set.Finite.toFinset Set.finite_univ, by simp⟩

/-- Every function out of a finitely supported measurable singleton space is
`AEMeasurable` with respect to `μ`. -/
theorem IsFinitelySupported.aemeasurable [MeasurableSingletonClass α] [MeasurableSpace β]
    {μ : Measure α} (hμ : IsFinitelySupported μ) (f : α → β) :
    AEMeasurable f μ := by
  classical
  obtain ⟨s, hs⟩ := hμ
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · have hμ0 : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      simpa using hs
    subst hμ0
    exact aemeasurable_zero_measure
  · let f₀ : α → β := fun x ↦ if x ∈ s then f x else f x₀
    have hf₀ : Measurable f₀ := by
      intro B _
      by_cases h0 : f x₀ ∈ B
      · have hpre : f₀ ⁻¹' B = ((s.filter (fun x ↦ f x ∉ B) : Finset α) : Set α)ᶜ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter, f₀]
          by_cases hx : x ∈ s <;> simp [hx, h0]
        rw [hpre]
        exact (s.filter (fun x ↦ f x ∉ B)).measurableSet.compl
      · have hpre : f₀ ⁻¹' B = ((s.filter (fun x ↦ f x ∈ B) : Finset α) : Set α) := by
          ext x
          simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_filter, f₀]
          by_cases hx : x ∈ s <;> simp [hx, h0]
        rw [hpre]
        exact (s.filter (fun x ↦ f x ∈ B)).measurableSet
    refine ⟨f₀, hf₀, ?_⟩
    have hae : ∀ᵐ x ∂μ, x ∈ (s : Set α) := ae_iff.2 hs
    filter_upwards [hae] with x hx
    simp only [Finset.mem_coe] at hx
    simp [f₀, hx]

/-- Pushforward of a finitely supported measure along any function is finitely supported. -/
theorem IsFinitelySupported.map [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {μ : Measure α} (hμ : IsFinitelySupported μ) (f : α → β) :
    IsFinitelySupported (μ.map f) := by
  classical
  obtain ⟨s, hs⟩ := hμ
  refine ⟨s.image f, ?_⟩
  rw [Measure.map_apply_of_aemeasurable (IsFinitelySupported.aemeasurable ⟨s, hs⟩ f)
    (s.image f).measurableSet.compl]
  refine measure_mono_null (fun x hx ↦ ?_) hs
  simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_image] at hx ⊢
  intro hxs
  exact hx ⟨x, hxs, rfl⟩

/-- First marginal of a finitely supported product measure is finitely supported. -/
theorem IsFinitelySupported.fst [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure (α × β)} (hP : IsFinitelySupported P) :
    IsFinitelySupported P.fst :=
  hP.map Prod.fst

/-- Second marginal of a finitely supported product measure is finitely supported. -/
theorem IsFinitelySupported.snd [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] {P : Measure (α × β)} (hP : IsFinitelySupported P) :
    IsFinitelySupported P.snd :=
  hP.map Prod.snd

/-- The empirical measure of a nonempty finite sample is finitely supported. -/
theorem isFinitelySupported_empiricalMeasureOfFintype [Fintype κ] [Nonempty κ]
    [MeasurableSingletonClass α] (x : κ → α) :
    IsFinitelySupported (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) :=
  (isFinitelySupported_iff_ae _).2
    (TauCeti.Probability.exists_finset_ae_mem_empiricalMeasureOfFintype x)

/-- For a finite measure supported on `s : Finset α`, the real measure of any set (measurable
or not) equals the finite sum of singleton measures over `s`. -/
theorem IsFinitelySupported.measureReal_eq_sum [MeasurableSingletonClass α] {μ : Measure α}
    [IsFiniteMeasure μ] {s : Finset α} (hs : μ (s : Set α)ᶜ = 0) (A : Set α) :
    μ.real A = ∑ x ∈ s, A.indicator (fun a ↦ μ.real {a}) x := by
  classical
  have hfin : (A ∩ (s : Set α)).Finite := s.finite_toSet.subset Set.inter_subset_right
  have hcompl : μ (A \ (s : Set α)) = 0 :=
    measure_mono_null (fun x hx ↦ hx.2) hs
  have hμA : μ A = μ (A ∩ (s : Set α)) := by
    refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
    calc
      μ A ≤ μ ((A ∩ (s : Set α)) ∪ (A \ (s : Set α))) :=
        measure_mono fun x hx ↦ by
          by_cases hxs : x ∈ (s : Set α)
          · exact Or.inl ⟨hx, hxs⟩
          · exact Or.inr ⟨hx, hxs⟩
      _ ≤ μ (A ∩ (s : Set α)) + μ (A \ (s : Set α)) := measure_union_le _ _
      _ = μ (A ∩ (s : Set α)) := by rw [hcompl, add_zero]
  have hset : A ∩ (s : Set α) = ((s.filter (· ∈ A) : Finset α) : Set α) := by
    ext x
    simp [and_comm]
  rw [Measure.real, hμA, hset, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by
    by_cases hx : x ∈ A <;> simp [hx, Measure.real]

/-- Singleton measure vanishes outside any finset whose complement has measure zero. -/
theorem measureReal_singleton_eq_zero_of_compl_null {μ : Measure α} {s : Finset α}
    (hs : μ (s : Set α)ᶜ = 0) {x : α} (hx : x ∉ s) :
    μ.real {x} = 0 := by
  have hsub : ({x} : Set α) ⊆ (s : Set α)ᶜ := fun y hy ↦ by
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact hx
  simp [Measure.real, measure_mono_null hsub hs]

end FinitelySupportedPredicate

section SupportSubtypeBridge

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

private lemma measurableEmbedding_subtypeVal {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) :
    MeasurableEmbedding (Subtype.val : ↥S → α) :=
  MeasurableEmbedding.subtypeVal S.measurableSet

private def prodSubtypeEmb (SX : Finset X) (SY : Finset Y) :
    ↥SX × ↥SY → X × Y :=
  Prod.map Subtype.val Subtype.val

private lemma measurableEmbedding_prodSubtypeEmb (SX : Finset X) (SY : Finset Y) :
    MeasurableEmbedding (prodSubtypeEmb SX SY) :=
  (measurableEmbedding_subtypeVal SX).prodMap (measurableEmbedding_subtypeVal SY)

omit [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
  [MeasurableSingletonClass Y] in
private lemma range_prodSubtypeEmb (SX : Finset X) (SY : Finset Y) :
    Set.range (prodSubtypeEmb SX SY) = ((SX ×ˢ SY : Finset (X × Y)) : Set (X × Y)) := by
  ext ⟨x, y⟩
  simp [prodSubtypeEmb]

private lemma map_comap_prodSubtypeEmb (ρ : Measure (X × Y)) (SX : Finset X) (SY : Finset Y)
    (hsupp : ρ ((SX ×ˢ SY : Finset (X × Y)) : Set (X × Y))ᶜ = 0) :
    (ρ.comap (prodSubtypeEmb SX SY)).map (prodSubtypeEmb SX SY) = ρ := by
  rw [(measurableEmbedding_prodSubtypeEmb SX SY).map_comap, range_prodSubtypeEmb]
  exact Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp)

private lemma isProbabilityMeasure_comap_prodSubtypeEmb (ρ : Measure (X × Y))
    [IsProbabilityMeasure ρ] (SX : Finset X) (SY : Finset Y)
    (hsupp : ρ ((SX ×ˢ SY : Finset (X × Y)) : Set (X × Y))ᶜ = 0) :
    IsProbabilityMeasure (ρ.comap (prodSubtypeEmb SX SY)) := by
  refine ⟨?_⟩
  have hemb := measurableEmbedding_prodSubtypeEmb SX SY
  have hpre : prodSubtypeEmb SX SY ⁻¹' (Set.univ : Set (X × Y)) = Set.univ := rfl
  rw [← hpre, ← Measure.map_apply hemb.measurable MeasurableSet.univ,
    map_comap_prodSubtypeEmb ρ SX SY hsupp]
  simp

private lemma isProbabilityMeasure_map_of_aemeasurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β}
    (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma comap_prodSubtypeEmb_real_singleton (ρ : Measure (X × Y)) (SX : Finset X)
    (SY : Finset Y) (x : ↥SX) (y : ↥SY) :
    (ρ.comap (prodSubtypeEmb SX SY)).real {(x, y)} = ρ.real {(x.val, y.val)} := by
  have hemb := measurableEmbedding_prodSubtypeEmb SX SY
  rw [Measure.real, Measure.real, hemb.comap_apply, Set.image_singleton, prodSubtypeEmb,
    Prod.map_apply]

private lemma comap_prodSubtypeEmb_fst_real_singleton (ρ : Measure (X × Y))
    (SX : Finset X) (SY : Finset Y)
    (hprod : ρ ((SX ×ˢ SY : Finset (X × Y)) : Set (X × Y))ᶜ = 0)
    (x : ↥SX) :
    (ρ.comap (prodSubtypeEmb SX SY)).fst.real {x} = ρ.fst.real {x.val} := by
  have hemb := measurableEmbedding_prodSubtypeEmb SX SY
  have hmap : (ρ.comap (prodSubtypeEmb SX SY)).fst.map Subtype.val = ρ.fst := by
    rw [Measure.fst, Measure.map_map measurable_subtypeVal measurable_fst,
      show (Subtype.val ∘ Prod.fst : ↥SX × ↥SY → X) = Prod.fst ∘ prodSubtypeEmb SX SY from rfl,
      ← Measure.map_map measurable_fst hemb.measurable,
      map_comap_prodSubtypeEmb ρ SX SY hprod, Measure.fst]
  have hpre : (Subtype.val ⁻¹' ({x.val} : Set X) : Set ↥SX) = {x} := by
    ext z
    exact Subtype.val_injective.eq_iff
  rw [← hmap, Measure.real, Measure.real,
    Measure.map_apply measurable_subtypeVal (measurableSet_singleton x.val), hpre]

private lemma comap_prodSubtypeEmb_snd_real_singleton (ρ : Measure (X × Y))
    (SX : Finset X) (SY : Finset Y)
    (hprod : ρ ((SX ×ˢ SY : Finset (X × Y)) : Set (X × Y))ᶜ = 0)
    (y : ↥SY) :
    (ρ.comap (prodSubtypeEmb SX SY)).snd.real {y} = ρ.snd.real {y.val} := by
  have hemb := measurableEmbedding_prodSubtypeEmb SX SY
  have hmap : (ρ.comap (prodSubtypeEmb SX SY)).snd.map Subtype.val = ρ.snd := by
    rw [Measure.snd, Measure.map_map measurable_subtypeVal measurable_snd,
      show (Subtype.val ∘ Prod.snd : ↥SX × ↥SY → Y) = Prod.snd ∘ prodSubtypeEmb SX SY from rfl,
      ← Measure.map_map measurable_snd hemb.measurable,
      map_comap_prodSubtypeEmb ρ SX SY hprod, Measure.snd]
  have hpre : (Subtype.val ⁻¹' ({y.val} : Set Y) : Set ↥SY) = {y} := by
    ext z
    exact Subtype.val_injective.eq_iff
  rw [← hmap, Measure.real, Measure.real,
    Measure.map_apply measurable_subtypeVal (measurableSet_singleton y.val), hpre]

private lemma measurable_leftInverse_of_finite {α β : Type*} [Finite α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass β]
    {f : α → β} (hf : Function.Injective f) :
    ∃ g : β → α, Measurable g ∧ Function.LeftInverse g f := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty α›
  let g : β → α := fun b ↦ if h : ∃ a : α, f a = b then Classical.choose h else a₀
  refine ⟨g, ?_, fun a ↦ ?_⟩
  · intro s _
    have hs_eq : g ⁻¹' s =
        ⋃ a ∈ s, if a = a₀ then ({f a₀} ∪ (Set.range f)ᶜ) else ({f a} : Set β) := by
      ext b
      simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
      constructor
      · intro hgb
        refine ⟨g b, hgb, ?_⟩
        by_cases hfa : ∃ a : α, f a = b
        · have hchoose : f (Classical.choose hfa) = b := Classical.choose_spec hfa
          have hgb_eq : g b = Classical.choose hfa := dite_eq_left hfa
          rw [hgb_eq]
          split_ifs with h0
          · exact Or.inl (by rw [← h0, hchoose, Set.mem_singleton_iff])
          · exact by rw [hchoose, Set.mem_singleton_iff]
        · have hgb_eq : g b = a₀ := dite_eq_right hfa
          rw [hgb_eq, ite_eq_left rfl]
          exact Or.inr hfa
      · rintro ⟨a, has, hb⟩
        by_cases ha0 : a = a₀
        · subst ha0
          rw [ite_eq_left rfl] at hb
          rcases hb with rfl | hnot
          · have hchoose : Classical.choose (⟨a, rfl⟩ : ∃ x : α, f x = f a) = a :=
              hf (Classical.choose_spec (⟨a, rfl⟩ : ∃ x : α, f x = f a))
            have hgb_eq : g (f a) = a := (dite_eq_left ⟨a, rfl⟩).trans hchoose
            rwa [hgb_eq]
          · have hgb_b : g b = a := dite_eq_right hnot
            rwa [hgb_b]
        · rw [ite_eq_right ha0, Set.mem_singleton_iff] at hb
          subst hb
          have hchoose : Classical.choose (⟨a, rfl⟩ : ∃ x : α, f x = f a) = a :=
            hf (Classical.choose_spec (⟨a, rfl⟩ : ∃ x : α, f x = f a))
          have hgb_eq : g (f a) = a := (dite_eq_left ⟨a, rfl⟩).trans hchoose
          rwa [hgb_eq]
    rw [hs_eq]
    refine MeasurableSet.biUnion (Set.toFinite s).countable fun a _ ↦ ?_
    split_ifs
    · exact (measurableSet_singleton _).union (Set.Finite.measurableSet (Set.finite_range f)).compl
    · exact measurableSet_singleton _
  · have hchoose : Classical.choose (⟨a, rfl⟩ : ∃ x : α, f x = f a) = a :=
      hf (Classical.choose_spec (⟨a, rfl⟩ : ∃ x : α, f x = f a))
    exact (dite_eq_left ⟨a, rfl⟩).trans hchoose

private lemma mutualInfo_map_emb_eq_of_finite {α₁ α₂ β₁ β₂ : Type*} [Finite α₁] [Finite α₂]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSingletonClass β₁]
    [MeasurableSpace β₂] [MeasurableSingletonClass β₂] (ρ : Measure (α₁ × α₂))
    [IsProbabilityMeasure ρ] {f : α₁ → β₁} {g : α₂ → β₂} (hf : MeasurableEmbedding f)
    (hg : MeasurableEmbedding g) :
    mutualInfo (ρ.map (Prod.map f g)) = mutualInfo ρ := by
  refine le_antisymm (mutualInfo_map_prodMap_le ρ hf.measurable hg.measurable) ?_
  obtain ⟨⟨a₁, a₂⟩⟩ := nonempty_of_isProbabilityMeasure ρ
  have : Nonempty α₁ := ⟨a₁⟩
  have : Nonempty α₂ := ⟨a₂⟩
  obtain ⟨fInv, hfInv_meas, hfInv_left⟩ := measurable_leftInverse_of_finite hf.injective
  obtain ⟨gInv, hgInv_meas, hgInv_left⟩ := measurable_leftInverse_of_finite hg.injective
  have : IsProbabilityMeasure (ρ.map (Prod.map f g)) :=
    isProbabilityMeasure_map_of_aemeasurable ρ (hf.measurable.prodMap hg.measurable).aemeasurable
  have hle := mutualInfo_map_prodMap_le (ρ.map (Prod.map f g)) hfInv_meas hgInv_meas
  have hcomp : (ρ.map (Prod.map f g)).map (Prod.map fInv gInv) = ρ := by
    rw [Measure.map_map (hfInv_meas.prodMap hgInv_meas) (hf.measurable.prodMap hg.measurable)]
    have hid : (Prod.map fInv gInv ∘ Prod.map f g) = id := by
      ext ⟨x₁, x₂⟩
      · exact hfInv_left x₁
      · exact hgInv_left x₂
    rw [hid, Measure.map_id]
  rwa [hcomp] at hle

end SupportSubtypeBridge

section CondEntropySupportDefs

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- Conditional Shannon entropy $H_{\mathrm{cond}}(\rho)$ for a joint measure $\rho$ on arbitrary
measurable singleton spaces $X \times Y$. -/
noncomputable def condEntropySupport (ρ : Measure (X × Y)) : ℝ :=
  ∑' y : Y, ∑' x : X, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)})

/-- Definitional unfolding of `condEntropySupport`. -/
lemma condEntropySupport_def (ρ : Measure (X × Y)) :
    condEntropySupport ρ =
      ∑' y : Y, ∑' x : X, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)}) :=
  rfl

/-- Conditional Shannon entropy of the zero measure vanishes. -/
@[simp, grind =]
theorem condEntropySupport_zero : condEntropySupport (0 : Measure (X × Y)) = 0 := by
  simp [condEntropySupport_def]

/-- Conditional Shannon entropy $H_{P,\mathbb{R}}(U \mid V)$ for random variables $U : \Omega \to X$
and $V : \Omega \to Y$ under $P$. -/
noncomputable def condEntropyRVSupport (U : Ω → X) (V : Ω → Y) (P : Measure Ω) : ℝ :=
  condEntropySupport (P.map fun ω ↦ (U ω, V ω))

/-- Definitional unfolding of `condEntropyRVSupport`. -/
lemma condEntropyRVSupport_def (U : Ω → X) (V : Ω → Y) (P : Measure Ω) :
    condEntropyRVSupport U V P = condEntropySupport (P.map fun ω ↦ (U ω, V ω)) :=
  rfl

/-- On finite spaces, `condEntropySupport` coincides with `condEntropyReal`. -/
@[simp]
theorem condEntropySupport_eq_condEntropyReal [Fintype X] [Fintype Y] (ρ : Measure (X × Y)) :
    condEntropySupport ρ = condEntropyReal ρ := by
  rw [condEntropySupport_def, condEntropyReal_def, tsum_fintype]
  exact Finset.sum_congr rfl fun y _ ↦ tsum_fintype _

private lemma exists_prod_finset_of_isFinitelySupported {ρ : Measure (X × Y)}
    (hρ : IsFinitelySupported ρ) :
    ∃ (SX : Finset X) (SY : Finset Y),
      ρ ((SX ×ˢ SY : Finset (X × Y)) : Set (X × Y))ᶜ = 0 := by
  classical
  obtain ⟨S, hS⟩ := hρ
  refine ⟨S.image Prod.fst, S.image Prod.snd, ?_⟩
  refine measure_mono_null (fun ⟨x, y⟩ hxy ↦ ?_) hS
  simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_product, Finset.mem_image,
    Prod.exists] at hxy ⊢
  intro hmem
  exact hxy ⟨⟨x, y, hmem, rfl⟩, ⟨x, y, hmem, rfl⟩⟩

end CondEntropySupportDefs

section CondEntropySupport

variable {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace Z] [MeasurableSingletonClass Z]

/-- Conditional Shannon entropy of a Dirac measure vanishes. -/
@[simp, grind =]
theorem condEntropySupport_dirac (z : X × Y) :
    condEntropySupport (Measure.dirac z) = 0 := by
  rw [condEntropySupport_def, show (Measure.dirac z).snd = Measure.dirac z.2 from
    Measure.map_dirac' measurable_snd z]
  refine (tsum_congr fun y ↦ (tsum_congr fun x ↦ ?_).trans tsum_zero).trans tsum_zero
  by_cases hxy : (x, y) = z
  · subst hxy
    simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton _)]
  · have hz : z ∉ ({(x, y)} : Set (X × Y)) := by simp [Ne.symm hxy]
    simp [Measure.real, Measure.dirac_apply' z (measurableSet_singleton (x, y)), hz]

private lemma condEntropySupport_eq_sub {ρ : Measure (X × Y)}
    (SX : Finset X) (SY : Finset Y)
    (hprod : ρ ((SX ×ˢ SY : Finset (X × Y)) : Set (X × Y))ᶜ = 0) :
    condEntropySupport ρ = condEntropyReal (ρ.comap (prodSubtypeEmb SX SY)) := by
  classical
  rw [condEntropySupport_def, condEntropyReal_def]
  have hy_out : ∀ y : Y, y ∉ SY →
      (∑' x : X, ρ.real {(x, y)} * Real.log (ρ.snd.real {y} / ρ.real {(x, y)})) = 0 :=
    fun y hy ↦ (tsum_congr fun x ↦ by
      have hxy : (x, y) ∉ SX ×ˢ SY := by simp [hy]
      rw [measureReal_singleton_eq_zero_of_compl_null hprod hxy, zero_mul]).trans tsum_zero
  rw [tsum_eq_sum hy_out, ← Finset.sum_coe_sort SY]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hx_out : ∀ x : X, x ∉ SX →
      ρ.real {(x, y.val)} * Real.log (ρ.snd.real {y.val} / ρ.real {(x, y.val)}) = 0 :=
    fun x hx ↦ by
      have hxy : (x, y.val) ∉ SX ×ˢ SY := by simp [hx]
      rw [measureReal_singleton_eq_zero_of_compl_null hprod hxy, zero_mul]
  rw [tsum_eq_sum hx_out, ← Finset.sum_coe_sort SX]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [comap_prodSubtypeEmb_real_singleton,
    comap_prodSubtypeEmb_snd_real_singleton ρ SX SY hprod y]

private lemma shannonEntropy_map_emb_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure α) {f : α → β} (hf : MeasurableEmbedding f) :
    shannonEntropy (μ.map f) = shannonEntropy μ := by
  classical
  rw [shannonEntropy_def, shannonEntropy_def]
  have hzero : ∀ b : β, b ∉ Set.range f →
      ENNReal.ofReal (Real.negMulLog ((μ.map f).real {b})) = 0 := by
    intro b hb
    have hpre : f ⁻¹' ({b} : Set β) = ∅ := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro ha
      exact hb ⟨a, ha⟩
    simp [Measure.real, Measure.map_apply hf.measurable (measurableSet_singleton b), hpre]
  have hsupp : Function.support
      (fun b : β ↦ ENNReal.ofReal (Real.negMulLog ((μ.map f).real {b}))) ⊆
      Set.range f := fun b hb ↦ by
    rw [Function.mem_support] at hb
    by_contra hrange
    exact hb (hzero b hrange)
  rw [← hf.injective.tsum_eq hsupp]
  refine tsum_congr fun a ↦ ?_
  have hpre : f ⁻¹' ({f a} : Set β) = {a} := by
    ext x
    exact hf.injective.eq_iff
  congr 2
  rw [Measure.real, Measure.real, Measure.map_apply hf.measurable (measurableSet_singleton (f a)),
    hpre]

/-- Shannon entropy of a finitely supported probability random variable is finite. -/
theorem shannonEntropyRV_ne_top_of_isFinitelySupported {U : Ω → X} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU_meas : AEMeasurable U P)
    (hU : IsFinitelySupported (P.map U)) :
    shannonEntropyRV U P ≠ ∞ := by
  obtain ⟨S, hS⟩ := hU
  have hemb : MeasurableEmbedding (Subtype.val : ↥S → X) := measurableEmbedding_subtypeVal S
  set μSub := (P.map U).comap (Subtype.val : ↥S → X)
  have hmap : μSub.map Subtype.val = P.map U := by
    rw [hemb.map_comap, Subtype.range_coe_subtype]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hS)
  have : IsProbabilityMeasure (P.map U) :=
    isProbabilityMeasure_map_of_aemeasurable P hU_meas
  have : IsProbabilityMeasure μSub := ⟨by
    have hpre : (Subtype.val : ↥S → X) ⁻¹' Set.univ = Set.univ := rfl
    rw [← hpre, ← Measure.map_apply hemb.measurable MeasurableSet.univ, hmap]
    simp⟩
  rw [shannonEntropyRV_def, ← hmap, shannonEntropy_map_emb_eq μSub hemb,
    shannonEntropy_eq_ofReal_shannonEntropyReal]
  exact ENNReal.ofReal_ne_top

/-- Exact finite-sum formula for `(shannonEntropyRV U P).toReal` on a support finset `S`. -/
theorem toReal_shannonEntropyRV_eq_sum {U : Ω → X} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU_meas : AEMeasurable U P)
    {S : Finset X} (hS : (P.map U) (S : Set X)ᶜ = 0) :
    (shannonEntropyRV U P).toReal = ∑ x ∈ S, Real.negMulLog ((P.map U).real {x}) := by
  have hemb : MeasurableEmbedding (Subtype.val : ↥S → X) := measurableEmbedding_subtypeVal S
  set μSub := (P.map U).comap (Subtype.val : ↥S → X)
  have hmap : μSub.map Subtype.val = P.map U := by
    rw [hemb.map_comap, Subtype.range_coe_subtype]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hS)
  have : IsProbabilityMeasure (P.map U) :=
    isProbabilityMeasure_map_of_aemeasurable P hU_meas
  have : IsProbabilityMeasure μSub := ⟨by
    have hpre : (Subtype.val : ↥S → X) ⁻¹' Set.univ = Set.univ := rfl
    rw [← hpre, ← Measure.map_apply hemb.measurable MeasurableSet.univ, hmap]
    simp⟩
  rw [shannonEntropyRV_def, ← hmap, shannonEntropy_map_emb_eq μSub hemb,
    shannonEntropy_eq_ofReal_shannonEntropyReal,
    ENNReal.toReal_ofReal (shannonEntropyReal_nonneg μSub),
    shannonEntropyReal_def, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpre : (Subtype.val ⁻¹' ({x.val} : Set X) : Set ↥S) = {x} := by
    ext z
    exact Subtype.val_injective.eq_iff
  rw [Measure.real, Measure.real, Measure.map_apply hemb.measurable (measurableSet_singleton x.val),
    hpre]

omit [MeasurableSingletonClass X] [MeasurableSingletonClass Y] Z [MeasurableSpace Z]
  [MeasurableSingletonClass Z] in
private lemma isProbabilityMeasure_map_pair (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → X} {V : Ω → Y} (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    IsProbabilityMeasure (P.map fun ω ↦ (U ω, V ω)) :=
  isProbabilityMeasure_map_of_aemeasurable P (hU.prodMk hV)

omit Ω [MeasurableSpace Ω] Z [MeasurableSpace Z] [MeasurableSingletonClass Z] in
private lemma mutualInfo_comap_prodSubtypeEmb_eq (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (SX : Finset X) (SY : Finset Y)
    (hprod : ρ ((SX ×ˢ SY : Finset (X × Y)) : Set (X × Y))ᶜ = 0) :
    mutualInfo (ρ.comap (prodSubtypeEmb SX SY)) = mutualInfo ρ := by
  have : IsProbabilityMeasure (ρ.comap (prodSubtypeEmb SX SY)) :=
    isProbabilityMeasure_comap_prodSubtypeEmb ρ SX SY hprod
  conv_rhs => rw [← map_comap_prodSubtypeEmb ρ SX SY hprod]
  exact (mutualInfo_map_emb_eq_of_finite _
    (measurableEmbedding_subtypeVal SX) (measurableEmbedding_subtypeVal SY)).symm

omit Z [MeasurableSpace Z] [MeasurableSingletonClass Y] [MeasurableSingletonClass Z] in
private lemma marginal_fst_compl_null_of_prod {P : Measure Ω} {U : Ω → X} {V : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {SX : Finset X} {SY : Finset Y}
    (hprod : (P.map fun ω ↦ (U ω, V ω))
      ((SX ×ˢ SY : Finset (X × Y)) : Set (X × Y))ᶜ = 0) :
    (P.map U) (SX : Set X)ᶜ = 0 := by
  rw [← Measure.fst_map_prodMk₀ hU hV, Measure.fst_apply SX.measurableSet.compl]
  refine measure_mono_null (fun z hxy ↦ ?_) hprod
  intro hmem
  exact hxy (Finset.mem_product.mp hmem).1

omit Z [MeasurableSpace Z] [MeasurableSingletonClass X] [MeasurableSingletonClass Z] in
private lemma marginal_snd_compl_null_of_prod {P : Measure Ω} {U : Ω → X} {V : Ω → Y}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) {SX : Finset X} {SY : Finset Y}
    (hprod : (P.map fun ω ↦ (U ω, V ω))
      ((SX ×ˢ SY : Finset (X × Y)) : Set (X × Y))ᶜ = 0) :
    (P.map V) (SY : Set Y)ᶜ = 0 := by
  rw [← Measure.snd_map_prodMk₀ hU hV, Measure.snd_apply SY.measurableSet.compl]
  refine measure_mono_null (fun z hxy ↦ ?_) hprod
  intro hmem
  exact hxy (Finset.mem_product.mp hmem).2

omit Z [MeasurableSpace Z] [MeasurableSingletonClass Z] in
private lemma toReal_shannonEntropyRV_fst_eq_comap {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU_meas : AEMeasurable U P) (hV_meas : AEMeasurable V P)
    {SX : Finset X} {SY : Finset Y}
    (hprod : (P.map fun ω ↦ (U ω, V ω))
      ((SX ×ˢ SY : Finset (X × Y)) : Set (X × Y))ᶜ = 0) :
    (shannonEntropyRV U P).toReal =
      shannonEntropyReal ((P.map fun ω ↦ (U ω, V ω)).comap (prodSubtypeEmb SX SY)).fst := by
  have hSX := marginal_fst_compl_null_of_prod hU_meas hV_meas hprod
  rw [toReal_shannonEntropyRV_eq_sum hU_meas hSX, shannonEntropyReal_def, ← Finset.sum_coe_sort SX]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [comap_prodSubtypeEmb_fst_real_singleton (P.map fun ω ↦ (U ω, V ω)) SX SY hprod x,
    Measure.fst_map_prodMk₀ hU_meas hV_meas]

omit Z [MeasurableSpace Z] [MeasurableSingletonClass Z] in
private lemma toReal_shannonEntropyRV_snd_eq_comap {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU_meas : AEMeasurable U P) (hV_meas : AEMeasurable V P)
    {SX : Finset X} {SY : Finset Y}
    (hprod : (P.map fun ω ↦ (U ω, V ω))
      ((SX ×ˢ SY : Finset (X × Y)) : Set (X × Y))ᶜ = 0) :
    (shannonEntropyRV V P).toReal =
      shannonEntropyReal ((P.map fun ω ↦ (U ω, V ω)).comap (prodSubtypeEmb SX SY)).snd := by
  have hSY := marginal_snd_compl_null_of_prod hU_meas hV_meas hprod
  rw [toReal_shannonEntropyRV_eq_sum hV_meas hSY, shannonEntropyReal_def, ← Finset.sum_coe_sort SY]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [comap_prodSubtypeEmb_snd_real_singleton (P.map fun ω ↦ (U ω, V ω)) SX SY hprod y,
    Measure.snd_map_prodMk₀ hU_meas hV_meas]

/-- Mutual information of finitely supported probability random variables is finite. -/
theorem mutualInfoRV_ne_top_of_isFinitelySupported {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU_meas : AEMeasurable U P) (hV_meas : AEMeasurable V P)
    (hUV : IsFinitelySupported (P.map fun ω ↦ (U ω, V ω))) :
    mutualInfoRV U V P ≠ ∞ := by
  obtain ⟨SX, SY, hprod⟩ := exists_prod_finset_of_isFinitelySupported hUV
  have := isProbabilityMeasure_map_pair P hU_meas hV_meas
  have := isProbabilityMeasure_comap_prodSubtypeEmb (P.map fun ω ↦ (U ω, V ω)) SX SY hprod
  rw [mutualInfoRV_def, ← mutualInfo_comap_prodSubtypeEmb_eq _ SX SY hprod]
  exact mutualInfo_ne_top_of_fintype _

/-- Entropy-reduction identity `(mutualInfoRV U V P).toReal = (shannonEntropyRV U P).toReal -
condEntropyRVSupport U V P` for finitely supported probability random variables. -/
theorem toReal_mutualInfoRV_eq_sub_condEntropyRVSupport {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU_meas : AEMeasurable U P) (hV_meas : AEMeasurable V P)
    (hUV : IsFinitelySupported (P.map fun ω ↦ (U ω, V ω))) :
    (mutualInfoRV U V P).toReal = (shannonEntropyRV U P).toReal - condEntropyRVSupport U V P := by
  obtain ⟨SX, SY, hprod⟩ := exists_prod_finset_of_isFinitelySupported hUV
  have := isProbabilityMeasure_map_pair P hU_meas hV_meas
  have := isProbabilityMeasure_comap_prodSubtypeEmb (P.map fun ω ↦ (U ω, V ω)) SX SY hprod
  rw [mutualInfoRV_def, ← mutualInfo_comap_prodSubtypeEmb_eq _ SX SY hprod,
    toReal_shannonEntropyRV_fst_eq_comap hU_meas hV_meas hprod, condEntropyRVSupport_def,
    condEntropySupport_eq_sub SX SY hprod, toReal_mutualInfo_eq,
    shannonEntropyReal_eq_snd_add_condEntropyReal]
  ring

/-- Joint-entropy identity `(mutualInfoRV U V P).toReal = (shannonEntropyRV U P).toReal +
(shannonEntropyRV V P).toReal - (shannonEntropyRV (fun ω ↦ (U ω, V ω)) P).toReal`. -/
theorem toReal_mutualInfoRV_eq_add_sub_joint_of_isFinitelySupported {U : Ω → X} {V : Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU_meas : AEMeasurable U P)
    (hV_meas : AEMeasurable V P) (hUV : IsFinitelySupported (P.map fun ω ↦ (U ω, V ω))) :
    (mutualInfoRV U V P).toReal =
      (shannonEntropyRV U P).toReal + (shannonEntropyRV V P).toReal -
        (shannonEntropyRV (fun ω ↦ (U ω, V ω)) P).toReal := by
  obtain ⟨SX, SY, hprod⟩ := exists_prod_finset_of_isFinitelySupported hUV
  have := isProbabilityMeasure_map_pair P hU_meas hV_meas
  have := isProbabilityMeasure_comap_prodSubtypeEmb (P.map fun ω ↦ (U ω, V ω)) SX SY hprod
  have hentUV : (shannonEntropyRV (fun ω ↦ (U ω, V ω)) P).toReal =
      shannonEntropyReal ((P.map fun ω ↦ (U ω, V ω)).comap (prodSubtypeEmb SX SY)) := by
    rw [toReal_shannonEntropyRV_eq_sum (hU_meas.prodMk hV_meas) hprod, shannonEntropyReal_def,
      Finset.sum_product, Fintype.sum_prod_type, ← Finset.sum_coe_sort SX]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_coe_sort SY]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [comap_prodSubtypeEmb_real_singleton]
  rw [mutualInfoRV_def, ← mutualInfo_comap_prodSubtypeEmb_eq _ SX SY hprod,
    toReal_shannonEntropyRV_fst_eq_comap hU_meas hV_meas hprod,
    toReal_shannonEntropyRV_snd_eq_comap hU_meas hV_meas hprod, hentUV, toReal_mutualInfo_eq]

/-- Conditional Shannon entropy of finitely supported probability random variables is
nonnegative. -/
theorem condEntropyRVSupport_nonneg {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU_meas : AEMeasurable U P) (hV_meas : AEMeasurable V P)
    (hUV : IsFinitelySupported (P.map fun ω ↦ (U ω, V ω))) :
    0 ≤ condEntropyRVSupport U V P := by
  obtain ⟨SX, SY, hprod⟩ := exists_prod_finset_of_isFinitelySupported hUV
  have := isProbabilityMeasure_map_pair P hU_meas hV_meas
  have := isProbabilityMeasure_comap_prodSubtypeEmb (P.map fun ω ↦ (U ω, V ω)) SX SY hprod
  rw [condEntropyRVSupport_def, condEntropySupport_eq_sub SX SY hprod]
  exact condEntropyReal_nonneg _

/-- Deterministic vanishing of `condEntropyRVSupport` for finitely supported random variables. -/
theorem condEntropyRVSupport_eq_zero_iff {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU_meas : AEMeasurable U P) (hV_meas : AEMeasurable V P)
    (hUV : IsFinitelySupported (P.map fun ω ↦ (U ω, V ω))) :
    condEntropyRVSupport U V P = 0 ↔
      ∀ y : Y, P.real (V ⁻¹' {y}) ≠ 0 →
        ∃ x : X, P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) = P.real (V ⁻¹' {y}) := by
  obtain ⟨SX, SY, hprod⟩ := exists_prod_finset_of_isFinitelySupported hUV
  set ρ := P.map fun ω ↦ (U ω, V ω)
  have := isProbabilityMeasure_map_pair P hU_meas hV_meas
  set ρSub := ρ.comap (prodSubtypeEmb SX SY)
  have := isProbabilityMeasure_comap_prodSubtypeEmb ρ SX SY hprod
  rw [condEntropyRVSupport_def, condEntropySupport_eq_sub SX SY hprod,
    condEntropyReal_eq_zero_iff ρSub]
  have hVy : ∀ y : Y, ρ.snd.real {y} = P.real (V ⁻¹' {y}) := fun y ↦ by
    rw [Measure.snd_map_prodMk₀ hU_meas hV_meas, Measure.real,
      Measure.map_apply_of_aemeasurable hV_meas (measurableSet_singleton y), Measure.real]
  have hxy : ∀ x y, ρ.real {(x, y)} = P.real (U ⁻¹' {x} ∩ V ⁻¹' {y}) := fun x y ↦ by
    rw [Measure.real, Measure.map_apply_of_aemeasurable (hU_meas.prodMk hV_meas)
      (measurableSet_singleton (x, y)), ← Set.singleton_prod_singleton, Set.mk_preimage_prod,
      Measure.real]
  constructor
  · intro h y hy
    have hySY : y ∈ SY := by
      by_contra hy_not
      have h0 : ρ.snd.real {y} = 0 := by
        rw [Measure.snd_map_prodMk₀ hU_meas hV_meas]
        exact measureReal_singleton_eq_zero_of_compl_null
          (marginal_snd_compl_null_of_prod hU_meas hV_meas hprod) hy_not
      exact hy (hVy y ▸ h0)
    have hsub_ne : ρSub.snd {⟨y, hySY⟩} ≠ 0 := by
      intro h0
      have h0r : ρSub.snd.real {⟨y, hySY⟩} = 0 := by simp [Measure.real, h0]
      rw [comap_prodSubtypeEmb_snd_real_singleton ρ SX SY hprod ⟨y, hySY⟩, hVy y] at h0r
      exact hy h0r
    obtain ⟨⟨x, hxSX⟩, hx⟩ := h ⟨y, hySY⟩ hsub_ne
    refine ⟨x, ?_⟩
    have hxr : ρSub.real {(⟨x, hxSX⟩, ⟨y, hySY⟩)} = ρSub.snd.real {⟨y, hySY⟩} := by
      simp [Measure.real, hx]
    rw [comap_prodSubtypeEmb_real_singleton,
      comap_prodSubtypeEmb_snd_real_singleton ρ SX SY hprod ⟨y, hySY⟩, hxy x y, hVy y] at hxr
    exact hxr
  · intro h ⟨y, hySY⟩ hy_ne
    have hy_real : P.real (V ⁻¹' {y}) ≠ 0 := by
      rw [← hVy y, ← comap_prodSubtypeEmb_snd_real_singleton ρ SX SY hprod ⟨y, hySY⟩, Measure.real]
      exact ENNReal.toReal_ne_zero.mpr ⟨hy_ne, measure_ne_top _ _⟩
    obtain ⟨x, hx⟩ := h y hy_real
    have hxSX : x ∈ SX := by
      by_contra hx_not
      have h0 : ρ.real {(x, y)} = 0 :=
        measureReal_singleton_eq_zero_of_compl_null hprod (by simp [hx_not])
      rw [hxy x y] at h0
      exact hy_real (hx.symm.trans h0)
    refine ⟨⟨x, hxSX⟩, ?_⟩
    have hxr : ρSub.real {(⟨x, hxSX⟩, ⟨y, hySY⟩)} = ρSub.snd.real {⟨y, hySY⟩} := by
      rw [comap_prodSubtypeEmb_real_singleton,
        comap_prodSubtypeEmb_snd_real_singleton ρ SX SY hprod ⟨y, hySY⟩, hxy x y, hVy y, hx]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hxr

/-- A deterministic function of the conditioning variable has zero conditional entropy. -/
@[simp]
theorem condEntropyRVSupport_comp_self (g : Y → X) {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hV_meas : AEMeasurable V P)
    (hV : IsFinitelySupported (P.map V)) :
    condEntropyRVSupport (g ∘ V) V P = 0 := by
  have hgV_meas : AEMeasurable (g ∘ V) P := (hV.aemeasurable g).comp_aemeasurable hV_meas
  have hpair : IsFinitelySupported (P.map fun ω ↦ ((g ∘ V) ω, V ω)) := by
    have heq : (P.map fun ω ↦ ((g ∘ V) ω, V ω)) = (P.map V).map (fun y ↦ (g y, y)) := by
      rw [AEMeasurable.map_map_of_aemeasurable (hV.aemeasurable fun y ↦ (g y, y)) hV_meas]
      rfl
    rw [heq]
    exact hV.map fun y ↦ (g y, y)
  rw [condEntropyRVSupport_eq_zero_iff hgV_meas hV_meas hpair]
  intro y _
  refine ⟨g y, ?_⟩
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff,
    and_iff_right_iff_imp]
  intro hy
  rw [hy]

/-- Conditional data-processing inequality: post-processing the conditioning variable cannot
decrease conditional Shannon entropy. -/
theorem condEntropyRVSupport_le_comp_right {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU_meas : AEMeasurable U P) (hV_meas : AEMeasurable V P)
    (hUV : IsFinitelySupported (P.map fun ω ↦ (U ω, V ω))) (h : Y → Z) :
    condEntropyRVSupport U V P ≤ condEntropyRVSupport U (h ∘ V) P := by
  obtain ⟨SX, SY, hprod⟩ := exists_prod_finset_of_isFinitelySupported hUV
  classical
  let SZ : Finset Z := SY.image h
  let hSub : ↥SY → ↥SZ := fun y ↦ ⟨h y.val, Finset.mem_image_of_mem h y.property⟩
  set ρ := P.map fun ω ↦ (U ω, V ω)
  have := isProbabilityMeasure_map_pair P hU_meas hV_meas
  set ρSub := ρ.comap (prodSubtypeEmb SX SY)
  have := isProbabilityMeasure_comap_prodSubtypeEmb ρ SX SY hprod
  have hmap : ρSub.map (prodSubtypeEmb SX SY) = ρ := map_comap_prodSubtypeEmb ρ SX SY hprod
  have hle := condEntropyRVReal_le_comp_right (U := Prod.fst) (V := Prod.snd) (P := ρSub)
    measurable_fst.aemeasurable measurable_snd.aemeasurable (h := hSub) Measurable.of_discrete
  have hleft : condEntropyRVReal (Prod.fst : ↥SX × ↥SY → _) Prod.snd ρSub =
      condEntropyRVSupport U V P := by
    rw [condEntropyRVReal_def, show (fun ω : ↥SX × ↥SY ↦ (ω.1, ω.2)) = id from rfl,
      Measure.map_id]
    exact (condEntropySupport_eq_sub SX SY hprod).symm
  let ρ' := P.map fun ω ↦ (U ω, (h ∘ V) ω)
  have hmap' : ρ' = ρ.map (Prod.map id h) := by
    rw [AEMeasurable.map_map_of_aemeasurable (hUV.aemeasurable (Prod.map id h))
      (hU_meas.prodMk hV_meas)]
    rfl
  have hprod' : ρ' ((SX ×ˢ SZ : Finset (X × Z)) : Set (X × Z))ᶜ = 0 := by
    rw [hmap', Measure.map_apply_of_aemeasurable (hUV.aemeasurable (Prod.map id h))
      (SX ×ˢ SZ).measurableSet.compl]
    refine measure_mono_null (fun z hxy ↦ ?_) hprod
    intro hmem
    simp only [Set.mem_preimage, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_product] at hxy hmem
    exact hxy ⟨hmem.1, Finset.mem_image_of_mem h hmem.2⟩
  have hright : condEntropyRVReal (Prod.fst : ↥SX × ↥SY → _) (hSub ∘ Prod.snd) ρSub =
      condEntropyRVSupport U (h ∘ V) P := by
    rw [condEntropyRVReal_def, condEntropyRVSupport_def, condEntropySupport_eq_sub SX SZ hprod']
    congr 1
    have hemb : MeasurableEmbedding (prodSubtypeEmb SX SZ) :=
      measurableEmbedding_prodSubtypeEmb SX SZ
    have hae_map : AEMeasurable (Prod.map id h) (ρSub.map (prodSubtypeEmb SX SY)) := by
      rw [hmap]
      exact hUV.aemeasurable (Prod.map id h)
    rw [← hemb.map_injective.eq_iff, map_comap_prodSubtypeEmb ρ' SX SZ hprod',
      Measure.map_map hemb.measurable (measurable_fst.prodMk
        (Measurable.of_discrete.comp measurable_snd))]
    have hcomp1 : (prodSubtypeEmb SX SZ ∘ fun a : ↥SX × ↥SY ↦ (a.1, (hSub ∘ Prod.snd) a)) =
        Prod.map id h ∘ prodSubtypeEmb SX SY := rfl
    rw [hcomp1, ← AEMeasurable.map_map_of_aemeasurable hae_map
      (measurableEmbedding_prodSubtypeEmb SX SY).measurable.aemeasurable, hmap, hmap']
  rwa [hleft, hright] at hle

/-- Data-processing inequality for mutual information on finitely supported random variables:
`mutualInfoRV (g ∘ U) V P ≤ mutualInfoRV U V P`. -/
theorem mutualInfoRV_comp_le_of_isFinitelySupported {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU_meas : AEMeasurable U P) (hV_meas : AEMeasurable V P)
    (hUV : IsFinitelySupported (P.map fun ω ↦ (U ω, V ω))) (g : X → Z) :
    mutualInfoRV (g ∘ U) V P ≤ mutualInfoRV U V P := by
  have hU_supp : IsFinitelySupported (P.map U) := by
    rw [← Measure.fst_map_prodMk₀ hU_meas hV_meas]
    exact hUV.fst
  have hgU_meas : AEMeasurable (g ∘ U) P := (hU_supp.aemeasurable g).comp_aemeasurable hU_meas
  have hgUV : IsFinitelySupported (P.map fun ω ↦ ((g ∘ U) ω, V ω)) := by
    have hmap : (P.map fun ω ↦ ((g ∘ U) ω, V ω)) =
        (P.map fun ω ↦ (U ω, V ω)).map (Prod.map g id) := by
      rw [AEMeasurable.map_map_of_aemeasurable (hUV.aemeasurable (Prod.map g id))
        (hU_meas.prodMk hV_meas)]
      rfl
    rw [hmap]
    exact hUV.map (Prod.map g id)
  have hswap1 : IsFinitelySupported (P.map fun ω ↦ (V ω, (g ∘ U) ω)) := by
    have hswap : (P.map fun ω ↦ (V ω, (g ∘ U) ω)) =
        (P.map fun ω ↦ ((g ∘ U) ω, V ω)).map Prod.swap := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
        (hgU_meas.prodMk hV_meas)]
      rfl
    rw [hswap]
    exact hgUV.map Prod.swap
  have hswap2 : IsFinitelySupported (P.map fun ω ↦ (V ω, U ω)) := by
    have hswap : (P.map fun ω ↦ (V ω, U ω)) =
        (P.map fun ω ↦ (U ω, V ω)).map Prod.swap := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
        (hU_meas.prodMk hV_meas)]
      rfl
    rw [hswap]
    exact hUV.map Prod.swap
  rw [← ENNReal.toReal_le_toReal
    (mutualInfoRV_ne_top_of_isFinitelySupported hgU_meas hV_meas hgUV)
    (mutualInfoRV_ne_top_of_isFinitelySupported hU_meas hV_meas hUV),
    mutualInfoRV_comm hgU_meas hV_meas, mutualInfoRV_comm hU_meas hV_meas,
    toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hV_meas hgU_meas hswap1,
    toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hV_meas hU_meas hswap2]
  linarith [condEntropyRVSupport_le_comp_right hV_meas hU_meas hswap2 g]

/-- Pushforward contraction for Shannon entropy on finitely supported random variables:
`shannonEntropyRV (g ∘ U) P ≤ shannonEntropyRV U P`. -/
theorem shannonEntropyRV_comp_le_of_isFinitelySupported {U : Ω → X} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU_meas : AEMeasurable U P)
    (hU : IsFinitelySupported (P.map U)) (g : X → Z) :
    shannonEntropyRV (g ∘ U) P ≤ shannonEntropyRV U P := by
  have hgU_meas : AEMeasurable (g ∘ U) P := (hU.aemeasurable g).comp_aemeasurable hU_meas
  have hgU : IsFinitelySupported (P.map (g ∘ U)) := by
    rw [← AEMeasurable.map_map_of_aemeasurable (hU.aemeasurable g) hU_meas]
    exact hU.map g
  have hpairU : IsFinitelySupported (P.map fun ω ↦ (U ω, U ω)) := by
    have hmap : (P.map fun ω ↦ (U ω, U ω)) = (P.map U).map (fun x ↦ (x, x)) := by
      rw [AEMeasurable.map_map_of_aemeasurable (hU.aemeasurable fun x ↦ (x, x)) hU_meas]
      rfl
    rw [hmap]
    exact hU.map fun x ↦ (x, x)
  have hpairgU : IsFinitelySupported (P.map fun ω ↦ ((g ∘ U) ω, (g ∘ U) ω)) := by
    have hmap : (P.map fun ω ↦ ((g ∘ U) ω, (g ∘ U) ω)) =
        (P.map (g ∘ U)).map (fun z ↦ (z, z)) := by
      rw [AEMeasurable.map_map_of_aemeasurable (hgU.aemeasurable fun z ↦ (z, z)) hgU_meas]
      rfl
    rw [hmap]
    exact hgU.map fun z ↦ (z, z)
  have hpair_mix : IsFinitelySupported (P.map fun ω ↦ (U ω, (g ∘ U) ω)) := by
    have hmap : (P.map fun ω ↦ (U ω, (g ∘ U) ω)) = (P.map U).map (fun x ↦ (x, g x)) := by
      rw [AEMeasurable.map_map_of_aemeasurable (hU.aemeasurable fun x ↦ (x, g x)) hU_meas]
      rfl
    rw [hmap]
    exact hU.map fun x ↦ (x, g x)
  have hpair_mix_swap : IsFinitelySupported (P.map fun ω ↦ ((g ∘ U) ω, U ω)) := by
    have hswap : (P.map fun ω ↦ ((g ∘ U) ω, U ω)) =
        (P.map fun ω ↦ (U ω, (g ∘ U) ω)).map Prod.swap := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
        (hU_meas.prodMk hgU_meas)]
      rfl
    rw [hswap]
    exact hpair_mix.map Prod.swap
  rw [← ENNReal.toReal_le_toReal
    (shannonEntropyRV_ne_top_of_isFinitelySupported hgU_meas hgU)
    (shannonEntropyRV_ne_top_of_isFinitelySupported hU_meas hU)]
  have hce1 : condEntropyRVSupport (g ∘ U) (g ∘ U) P = 0 :=
    condEntropyRVSupport_comp_self id hgU_meas hgU
  have hce2 : condEntropyRVSupport U U P = 0 :=
    condEntropyRVSupport_comp_self id hU_meas hU
  have h1 : (mutualInfoRV (g ∘ U) (g ∘ U) P).toReal = (shannonEntropyRV (g ∘ U) P).toReal := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hgU_meas hgU_meas hpairgU, hce1, sub_zero]
  have h2 : (mutualInfoRV U U P).toReal = (shannonEntropyRV U P).toReal := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hU_meas hU_meas hpairU, hce2, sub_zero]
  have h3 : (mutualInfoRV (g ∘ U) U P).toReal = (shannonEntropyRV (g ∘ U) P).toReal := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVSupport hgU_meas hU_meas hpair_mix_swap,
      condEntropyRVSupport_comp_self g hU_meas hU, sub_zero]
  have hle1 : mutualInfoRV (g ∘ U) U P ≤ mutualInfoRV U U P :=
    mutualInfoRV_comp_le_of_isFinitelySupported hU_meas hU_meas hpairU g
  rw [← ENNReal.toReal_le_toReal
    (mutualInfoRV_ne_top_of_isFinitelySupported hgU_meas hU_meas hpair_mix_swap)
    (mutualInfoRV_ne_top_of_isFinitelySupported hU_meas hU_meas hpairU)] at hle1
  linarith

/-- Binary conditional entropy expansion: for a finitely supported joint probability measure `P`
on `X × Bool` supported on `S ×ˢ Finset.univ`,
`condEntropyRVSupport Prod.snd Prod.fst P =
  ∑ x ∈ S, P.fst.real {x} * Real.binEntropy (P.real {(x, true)} / P.fst.real {x})`. -/
theorem condEntropyRVSupport_bool_eq_sum_binEntropy {P : Measure (X × Bool)}
    [IsProbabilityMeasure P] {S : Finset X}
    (hS : P ((S ×ˢ (Finset.univ : Finset Bool) : Finset (X × Bool)) : Set (X × Bool))ᶜ = 0) :
    condEntropyRVSupport (Prod.snd : X × Bool → Bool) Prod.fst P =
      ∑ x ∈ S, P.fst.real {x} * Real.binEntropy (P.real {(x, true)} / P.fst.real {x}) := by
  rw [condEntropyRVSupport_def, show (P.map fun p : X × Bool ↦ (p.2, p.1)) = P.map Prod.swap from
    rfl, condEntropySupport_def]
  have hx_out : ∀ x : X, x ∉ S →
      (∑' y : Bool, (P.map Prod.swap).real {(y, x)} *
        Real.log ((P.map Prod.swap).snd.real {x} / (P.map Prod.swap).real {(y, x)})) = 0 :=
    fun x hx ↦ (tsum_congr fun y ↦ by
      have h0 : (P.map Prod.swap).real {(y, x)} = 0 := by
        rw [Measure.real, Measure.map_apply measurable_swap (measurableSet_singleton _),
          show Prod.swap ⁻¹' ({(y, x)} : Set (Bool × X)) = {(x, y)} by ext ⟨a, b⟩; simp [and_comm],
          ← Measure.real]
        exact measureReal_singleton_eq_zero_of_compl_null hS (by simp [hx])
      simp [h0]).trans tsum_zero
  rw [tsum_eq_sum hx_out]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tsum_fintype]
  have hsnd : (P.map Prod.swap).snd = P.fst := Measure.snd_map_swap
  have hpt : ∀ y : Bool, (P.map Prod.swap).real {(y, x)} = P.real {(x, y)} := fun y ↦ by
    rw [Measure.real, Measure.map_apply measurable_swap (measurableSet_singleton _),
      show Prod.swap ⁻¹' ({(y, x)} : Set (Bool × X)) = {(x, y)} by ext ⟨a, b⟩; simp [and_comm],
      Measure.real]
  simp_rw [hsnd, hpt, Fintype.sum_bool]
  by_cases hx0 : P.fst.real {x} = 0
  · have htrue0 : P.real {(x, true)} = 0 := by
      have hle : P.real {(x, true)} ≤ P.fst.real {x} := by
        rw [Measure.real, Measure.real, Measure.fst_apply (measurableSet_singleton x)]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ⟨a, b⟩ h ↦ by
          simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
          simp [h.1])
      exact le_antisymm (hle.trans_eq hx0) measureReal_nonneg
    have hfalse0 : P.real {(x, false)} = 0 := by
      have hle : P.real {(x, false)} ≤ P.fst.real {x} := by
        rw [Measure.real, Measure.real, Measure.fst_apply (measurableSet_singleton x)]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ⟨a, b⟩ h ↦ by
          simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
          simp [h.1])
      exact le_antisymm (hle.trans_eq hx0) measureReal_nonneg
    simp [hx0, htrue0, hfalse0]
  · have hfst_sum : P.fst.real {x} = P.real {(x, true)} + P.real {(x, false)} := by
      have hpre : Prod.fst ⁻¹' ({x} : Set X) = ({(x, true)} : Set (X × Bool)) ∪ {(x, false)} := by
        ext ⟨a, b⟩
        cases b <;> simp
      rw [Measure.real, Measure.fst_apply (measurableSet_singleton x), hpre,
        measure_union (by simp) (measurableSet_singleton _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), Measure.real, Measure.real]
    have hfalse_eq : P.real {(x, false)} / P.fst.real {x} =
        1 - P.real {(x, true)} / P.fst.real {x} := by
      field_simp [hx0]
      linarith
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← hfalse_eq,
      Real.negMulLog, Real.negMulLog]
    have hterm : ∀ y : Bool,
        P.real {(x, y)} * Real.log (P.fst.real {x} / P.real {(x, y)}) =
          P.fst.real {x} * (-(P.real {(x, y)} / P.fst.real {x}) *
            Real.log (P.real {(x, y)} / P.fst.real {x})) := fun y ↦ by
      by_cases hy0 : P.real {(x, y)} = 0
      · simp [hy0]
      · rw [Real.log_div hx0 hy0, Real.log_div hy0 hx0]
        field_simp [hx0]
        ring
    rw [hterm true, hterm false]
    ring

end CondEntropySupport

end InformationTheory
