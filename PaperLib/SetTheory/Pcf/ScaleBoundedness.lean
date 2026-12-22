/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Pcf.ExactUpperBoundGenerator.PcfGenerators

import PaperLib.SetTheory.Cardinal.ClubFilter
import Mathlib.Data.Finset.Max

/-!
# Progressive PCF Theory: Scale Ideals, Boundedness, and Existence of `max pcf(a)`

Under standard Lean axioms, this module develops the boundedness and scale-ideal core of Shelah's
PCF theory for **progressive** families of regular cardinals (`IsProgressiveRegularFamily a`,
requiring only `#ι < a i` rather than `2 ^ #ι < a i`):

1. **Constant-coordinate scales**: On any subset `S ⊆ ι` where `a` takes a constant regular value
   `κ > #ι`, the constant functions form a pointwise `κ`-scale, so `pcfSetOn a S ⊆ {κ}` and
   `S ∈ pcfLeIdeal a κ`.
2. **Scale-defined ideals and boundedness (Shelah's Theorem)**: By transfinite recursion on `lam`,
   we define the scale ideals `scaleLtIdeal a lam` and `scaleLeIdeal a lam`, prove `< lam`- and
   `≤ lam`-boundedness whenever `max ℵ₀ (Order.succ #ι) < a i` for all `i`, deduce their exact
   coincidence with the ultrafilter-defined ideals `pcfLtIdeal a lam` and `pcfLeIdeal a lam`
   (`mem_pcfLeIdeal_iff_exists_isScaleOn`, `pcfLtIdeal_bounded`, `pcfLeIdeal_bounded`), and
   establish existence of `max pcf(a)` for every nonempty progressive regular family
   (`exists_isGreatest_pcfSet_of_isProgressiveRegularFamily`).

## References

* S. Shelah, *Cardinal Arithmetic* (1994), Oxford Logic Guides 29, Oxford University Press,
  Chapters I, II, and VIII.
* U. Abraham and M. Magidor, *Cardinal Arithmetic*, Handbook of Set Theory (2010), 1149–1227.
-/

public section

open Cardinal Function Order Ordinal Set
open SetTheory.WadgeMeasurablePcfGen

universe u

namespace PaperLib.SetTheory.Pcf

section Helpers

variable {ι : Type u}

private lemma nonempty_toType {κ : Cardinal.{u}} (hκ : 0 < κ) : Nonempty κ.ord.ToType :=
  Cardinal.mk_ne_zero_iff.mp ((mk_ord_toType κ).symm ▸ hκ.ne')

private lemma idealLt_ultrafilterDualIdeal_iff {α : ι → Type*} [∀ i, LT (α i)]
    {U : Ultrafilter ι} {f g : ∀ i, α i} :
    (ultrafilterDualIdeal U).IdealLt f g ↔ {i : ι | f i < g i} ∈ U := by
  rw [Order.Ideal.idealLt_iff, mem_ultrafilterDualIdeal_iff]
  rw [show {i : ι | ¬ f i < g i}ᶜ = {i : ι | f i < g i} by
    ext i; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]]

private lemma exists_gt_of_card_lt {α : Type u} {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (f : α → κ.ord.ToType) (hα : #α < κ) : ∃ u : κ.ord.ToType, ∀ x : α, f x < u := by
  have : Nonempty κ.ord.ToType := nonempty_toType hκ.pos
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  have hnc : ¬ IsCofinal (Set.range f) := fun hcof ↦ by
    have hle := Order.cof_le hcof
    rw [Ordinal.cof_toType, hκ.cof_ord] at hle
    exact hle.not_gt (Cardinal.mk_range_le.trans_lt hα)
  rw [IsCofinal, not_forall] at hnc
  obtain ⟨u, hu⟩ := hnc
  exact ⟨u, fun x ↦ lt_of_not_ge fun hle ↦ hu ⟨f x, Set.mem_range_self x, hle⟩⟩

private lemma exists_ge_of_card_lt {α : Type u} {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (f : α → κ.ord.ToType) (hα : #α < κ) : ∃ u : κ.ord.ToType, ∀ x : α, f x ≤ u := by
  obtain ⟨u, hu⟩ := exists_gt_of_card_lt hκ f hα
  exact ⟨u, fun x ↦ (hu x).le⟩

/-- Pointwise strict upper bound for a family of functions of size `< a i` at every coordinate. -/
private lemma exists_pointwise_gt_of_card_lt {α : Type u} {a : ι → Cardinal.{u}}
    (ha : ∀ i, (a i).IsRegular) (F : α → ∀ i, (a i).ord.ToType) (hα : ∀ i, #α < a i) :
    ∃ g : ∀ i, (a i).ord.ToType, ∀ x : α, ∀ i : ι, F x i < g i := by
  choose g hg using fun i ↦ exists_gt_of_card_lt (ha i) (fun x ↦ F x i) (hα i)
  exact ⟨g, fun x i ↦ hg i x⟩

/-- Pointwise least upper bound for a family of functions of size `< a i` at every coordinate. -/
private noncomputable def ptSup {α : Type u} {a : ι → Cardinal.{u}}
    (ha : ∀ i, (a i).IsRegular) (F : α → ∀ i, (a i).ord.ToType)
    (hα : ∀ i, #α < a i) : ∀ i, (a i).ord.ToType := fun i ↦ by
  classical
  have hbdd : BddAbove (Set.range fun x : α ↦ F x i) := by
    obtain ⟨u, hu⟩ := exists_ge_of_card_lt (ha i) (fun x ↦ F x i) (hα i)
    exact ⟨u, by rintro _ ⟨x, rfl⟩; exact hu x⟩
  exact Classical.choose (wellFounded_lt.has_min (upperBounds (Set.range fun x ↦ F x i)) hbdd)

private lemma le_ptSup {α : Type u} {a : ι → Cardinal.{u}}
    (ha : ∀ i, (a i).IsRegular) (F : α → ∀ i, (a i).ord.ToType)
    (hα : ∀ i, #α < a i) (x : α) (i : ι) : F x i ≤ ptSup ha F hα i := by
  classical
  have hbdd : BddAbove (Set.range fun x : α ↦ F x i) := by
    obtain ⟨u, hu⟩ := exists_ge_of_card_lt (ha i) (fun x ↦ F x i) (hα i)
    exact ⟨u, by rintro _ ⟨x, rfl⟩; exact hu x⟩
  exact (Classical.choose_spec
    (wellFounded_lt.has_min (upperBounds (Set.range fun x ↦ F x i)) hbdd)).1 ⟨x, rfl⟩

private lemma ptSup_le {α : Type u} {a : ι → Cardinal.{u}}
    (ha : ∀ i, (a i).IsRegular) (F : α → ∀ i, (a i).ord.ToType)
    (hα : ∀ i, #α < a i) {u : ∀ i, (a i).ord.ToType} (hu : ∀ x i, F x i ≤ u i) (i : ι) :
    ptSup ha F hα i ≤ u i := by
  classical
  have hbdd : BddAbove (Set.range fun x : α ↦ F x i) := by
    obtain ⟨v, hv⟩ := exists_ge_of_card_lt (ha i) (fun x ↦ F x i) (hα i)
    exact ⟨v, by rintro _ ⟨x, rfl⟩; exact hv x⟩
  have hmin := (Classical.choose_spec
    (wellFounded_lt.has_min (upperBounds (Set.range fun x ↦ F x i)) hbdd)).2
  exact le_of_not_gt (hmin (u i) (by rintro _ ⟨x, rfl⟩; exact hu x i))

/-- On any coordinate set where `a` equals a fixed regular cardinal `κ > #ι`, every ultrafilter
concentrated on that set has true cofinality `κ`. -/
lemma hasUltrafilterTrueCofinality_eq_const {a : ι → Cardinal.{u}}
    (ha_pos : ∀ i, 0 < a i) {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hι : #ι < κ)
    {U : Ultrafilter ι} (hU : {i : ι | a i = κ} ∈ U) :
    HasUltrafilterTrueCofinality a U κ := by
  classical
  have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha_pos i)
  have : Nonempty κ.ord.ToType := nonempty_toType hκ.pos
  let c : κ.ord.ToType → ∀ i, (a i).ord.ToType := fun x i ↦
    if h : a i = κ then cast (congrArg (fun ν : Cardinal.{u} ↦ ν.ord.ToType) h.symm) x
    else Classical.arbitrary (a i).ord.ToType
  rw [hasUltrafilterTrueCofinality_iff]
  refine ⟨isProper_ultrafilterDualIdeal U, hκ, c, ?_, ?_⟩
  · intro x y hxy
    rw [idealLt_ultrafilterDualIdeal_iff]
    refine U.sets_of_superset hU fun i hi ↦ ?_
    have hi' : a i = κ := hi
    change c x i < c y i
    simp only [c, hi', ↓reduceDIte]
    cases hi'
    exact hxy
  · intro g
    let g' : ι → κ.ord.ToType := fun i ↦
      if h : a i = κ then cast (congrArg (fun ν : Cardinal.{u} ↦ ν.ord.ToType) h) (g i)
      else Classical.arbitrary κ.ord.ToType
    obtain ⟨u, hu⟩ := exists_gt_of_card_lt hκ g' hι
    refine ⟨u, ?_⟩
    rw [idealLt_ultrafilterDualIdeal_iff]
    refine U.sets_of_superset hU fun i hi ↦ ?_
    have hi' : a i = κ := hi
    change g i < c u i
    have hui := hu i
    simp only [g', c, hi', ↓reduceDIte] at hui ⊢
    cases hi'
    exact hui

/-- On a fiber `{i | a i = κ}` for regular `κ > #ι`, `pcfSetOn a {i | a i = κ} ⊆ {κ}`. -/
lemma pcfSetOn_eq_const_subset {a : ι → Cardinal.{u}} (ha_pos : ∀ i, 0 < a i)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hι : #ι < κ) :
    pcfSetOn a {i : ι | a i = κ} ⊆ {κ} := by
  intro μ hμ
  obtain ⟨U, hU, hUμ⟩ := mem_pcfSetOn_iff.mp hμ
  exact Set.mem_singleton_iff.mpr
    (hUμ.unique (hasUltrafilterTrueCofinality_eq_const ha_pos hκ hι hU))

/-- Lower bound on `pcfSetOn` over a subset `S` where all coordinates exceed `θ`. -/
lemma lt_of_mem_pcfSetOn_of_forall_lt {a : ι → Cardinal.{u}} {S : Set ι} {θ : Cardinal.{u}}
    (ha_reg : ∀ i, (a i).IsRegular) (hS : ∀ i ∈ S, θ < a i)
    {μ : Cardinal.{u}} (hμ : μ ∈ pcfSetOn a S) : θ < μ := by
  classical
  obtain ⟨U, hUS, hU⟩ := mem_pcfSetOn_iff.mp hμ
  obtain ⟨_, _, f, _, hf_cof⟩ := hasUltrafilterTrueCofinality_iff.mp hU
  by_contra! hμ_le
  have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha_reg i).pos
  have hlt_a : ∀ i ∈ S, #μ.ord.ToType < a i := fun i hi ↦ by
    rw [mk_ord_toType]; exact hμ_le.trans_lt (hS i hi)
  let g : ∀ i, (a i).ord.ToType := fun i ↦
    if hi : i ∈ S then
      Classical.choose (exists_gt_of_card_lt (ha_reg i) (fun α ↦ f α i) (hlt_a i hi))
    else Classical.arbitrary (a i).ord.ToType
  obtain ⟨α, hα⟩ := hf_cof g
  rw [idealLt_ultrafilterDualIdeal_iff] at hα
  have hinter : ({i | g i < f α i} ∩ S) ∈ U := U.inter_sets hα hUS
  obtain ⟨i, hgi, hiS⟩ := U.nonempty_of_mem hinter
  have hspec := Classical.choose_spec
    (exists_gt_of_card_lt (ha_reg i) (fun β ↦ f β i) (hlt_a i hiS))
  have hgi' : g i = Classical.choose
      (exists_gt_of_card_lt (ha_reg i) (fun β ↦ f β i) (hlt_a i hiS)) := by
    simp only [g, hiS, ↓reduceDIte]
  exact hgi.not_ge (hgi' ▸ (hspec α).le)

end Helpers

/-! ### Section 1: Scale-defined ideals and Theorem 4 (boundedness of `J_{<λ}` and `J_{≤λ}`) -/

section ScaleIdealsAndBoundedness

variable {ι : Type u}

/-- A sequence `f : lam.ord.ToType → ∀ i, (a i).ord.ToType` is a **`lam`-scale on `A` modulo `J`**
if it is strictly increasing on `A` mod `J` and cofinal on `A` mod `J`. -/
def IsScaleOn (a : ι → Cardinal.{u}) (J : Order.Ideal (Set ι)) (A : Set ι)
    (lam : Cardinal.{u}) (f : lam.ord.ToType → ∀ i, (a i).ord.ToType) : Prop :=
  (∀ ⦃α β : lam.ord.ToType⦄, α < β → {i : ι | i ∈ A ∧ ¬ f α i < f β i} ∈ J) ∧
  ∀ g : ∀ i, (a i).ord.ToType, ∃ α : lam.ord.ToType, {i : ι | i ∈ A ∧ ¬ g i < f α i} ∈ J

/-- Definitional unfolding of `IsScaleOn`. -/
theorem isScaleOn_def (a : ι → Cardinal.{u}) (J : Order.Ideal (Set ι)) (A : Set ι)
    (lam : Cardinal.{u}) (f : lam.ord.ToType → ∀ i, (a i).ord.ToType) :
    IsScaleOn a J A lam f =
      ((∀ ⦃α β : lam.ord.ToType⦄, α < β → {i : ι | i ∈ A ∧ ¬ f α i < f β i} ∈ J) ∧
        ∀ g : ∀ i, (a i).ord.ToType, ∃ α : lam.ord.ToType, {i : ι | i ∈ A ∧ ¬ g i < f α i} ∈ J) :=
  by rw [IsScaleOn]

/-- Membership characterization of `IsScaleOn`. -/
theorem isScaleOn_iff {a : ι → Cardinal.{u}} {J : Order.Ideal (Set ι)} {A : Set ι}
    {lam : Cardinal.{u}} {f : lam.ord.ToType → ∀ i, (a i).ord.ToType} :
    IsScaleOn a J A lam f ↔
      (∀ ⦃α β : lam.ord.ToType⦄, α < β → {i : ι | i ∈ A ∧ ¬ f α i < f β i} ∈ J) ∧
      ∀ g : ∀ i, (a i).ord.ToType, ∃ α : lam.ord.ToType, {i : ι | i ∈ A ∧ ¬ g i < f α i} ∈ J :=
  by rw [IsScaleOn]

private lemma isScaleOn_subset {a : ι → Cardinal.{u}} {J : Order.Ideal (Set ι)} {A B : Set ι}
    {lam : Cardinal.{u}} {f : lam.ord.ToType → ∀ i, (a i).ord.ToType}
    (hBA : B ⊆ A) (hf : IsScaleOn a J A lam f) : IsScaleOn a J B lam f := by
  refine ⟨fun α β hαβ ↦ ?_, fun g ↦ ?_⟩
  · have hsub : {i : ι | i ∈ B ∧ ¬ f α i < f β i} ⊆ {i : ι | i ∈ A ∧ ¬ f α i < f β i} :=
      fun _ h ↦ ⟨hBA h.1, h.2⟩
    exact J.lower hsub (hf.1 hαβ)
  · obtain ⟨α, hα⟩ := hf.2 g
    have hsub : {i : ι | i ∈ B ∧ ¬ g i < f α i} ⊆ {i : ι | i ∈ A ∧ ¬ g i < f α i} :=
      fun _ h ↦ ⟨hBA h.1, h.2⟩
    exact ⟨α, J.lower hsub hα⟩

private lemma isScaleOn_mono_ideal {a : ι → Cardinal.{u}} {J K : Order.Ideal (Set ι)}
    {A : Set ι} {lam : Cardinal.{u}} {f : lam.ord.ToType → ∀ i, (a i).ord.ToType}
    (hJK : J ≤ K) (hf : IsScaleOn a J A lam f) : IsScaleOn a K A lam f :=
  ⟨fun _ _ hαβ ↦ hJK (hf.1 hαβ), fun g ↦ let ⟨α, hα⟩ := hf.2 g; ⟨α, hJK hα⟩⟩

private lemma isScaleOn_union {a : ι → Cardinal.{u}} {J : Order.Ideal (Set ι)} {A B : Set ι}
    {lam : Cardinal.{u}} (hlam : lam.IsRegular)
    {f₁ f₂ : lam.ord.ToType → ∀ i, (a i).ord.ToType}
    (hf₁ : IsScaleOn a J A lam f₁) (hf₂ : IsScaleOn a J B lam f₂) :
    ∃ f : lam.ord.ToType → ∀ i, (a i).ord.ToType, IsScaleOn a J (A ∪ B) lam f := by
  classical
  have : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hlam.aleph0_le
  let f : lam.ord.ToType → ∀ i, (a i).ord.ToType := fun α i ↦
    if i ∈ A then f₁ α i else f₂ α i
  refine ⟨f, ?_, ?_⟩
  · intro α β hαβ
    have hsub : {i : ι | i ∈ A ∪ B ∧ ¬ f α i < f β i} ⊆
        {i : ι | i ∈ A ∧ ¬ f₁ α i < f₁ β i} ∪ {i : ι | i ∈ B ∧ ¬ f₂ α i < f₂ β i} := by
      intro i ⟨hiAB, hnot⟩
      by_cases hiA : i ∈ A
      · simp only [f, hiA, ↓reduceIte] at hnot
        exact Or.inl ⟨hiA, hnot⟩
      · simp only [f, hiA, ↓reduceIte] at hnot
        exact Or.inr ⟨hiAB.resolve_left hiA, hnot⟩
    exact J.lower hsub (J.sup_mem (hf₁.1 hαβ) (hf₂.1 hαβ))
  · intro g
    obtain ⟨α₁, hα₁⟩ := hf₁.2 g
    obtain ⟨α₂, hα₂⟩ := hf₂.2 g
    obtain ⟨α, hα⟩ := exists_gt (max α₁ α₂)
    have h₁ : α₁ < α := (le_max_left _ _).trans_lt hα
    have h₂ : α₂ < α := (le_max_right _ _).trans_lt hα
    refine ⟨α, ?_⟩
    have hsub : {i : ι | i ∈ A ∪ B ∧ ¬ g i < f α i} ⊆
        ({i : ι | i ∈ A ∧ ¬ g i < f₁ α₁ i} ∪ {i : ι | i ∈ A ∧ ¬ f₁ α₁ i < f₁ α i}) ∪
        ({i : ι | i ∈ B ∧ ¬ g i < f₂ α₂ i} ∪ {i : ι | i ∈ B ∧ ¬ f₂ α₂ i < f₂ α i}) := by
      intro i ⟨hiAB, hnot⟩
      by_cases hiA : i ∈ A
      · simp only [f, hiA, ↓reduceIte] at hnot
        by_cases h1 : g i < f₁ α₁ i
        · exact Or.inl (Or.inr ⟨hiA, fun hlt ↦ hnot (h1.trans hlt)⟩)
        · exact Or.inl (Or.inl ⟨hiA, h1⟩)
      · simp only [f, hiA, ↓reduceIte] at hnot
        have hiB := hiAB.resolve_left hiA
        by_cases h2 : g i < f₂ α₂ i
        · exact Or.inr (Or.inr ⟨hiB, fun hlt ↦ hnot (h2.trans hlt)⟩)
        · exact Or.inr (Or.inl ⟨hiB, h2⟩)
    exact J.lower hsub (J.sup_mem (J.sup_mem hα₁ (hf₁.1 h₁)) (J.sup_mem hα₂ (hf₂.1 h₂)))

private lemma isScaleOn_union_mem_ideal {a : ι → Cardinal.{u}} {J : Order.Ideal (Set ι)}
    {A B : Set ι} {lam : Cardinal.{u}} {f : lam.ord.ToType → ∀ i, (a i).ord.ToType}
    (hA : A ∈ J) (hf : IsScaleOn a J B lam f) : IsScaleOn a J (A ∪ B) lam f := by
  refine ⟨fun α β hαβ ↦ ?_, fun g ↦ ?_⟩
  · have hsub : {i : ι | i ∈ A ∪ B ∧ ¬ f α i < f β i} ⊆
        A ∪ {i : ι | i ∈ B ∧ ¬ f α i < f β i} := fun i ⟨h, hn⟩ ↦
      h.elim Or.inl (fun hiB ↦ Or.inr ⟨hiB, hn⟩)
    exact J.lower hsub (J.sup_mem hA (hf.1 hαβ))
  · obtain ⟨α, hα⟩ := hf.2 g
    refine ⟨α, ?_⟩
    have hsub : {i : ι | i ∈ A ∪ B ∧ ¬ g i < f α i} ⊆
        A ∪ {i : ι | i ∈ B ∧ ¬ g i < f α i} := fun i ⟨h, hn⟩ ↦
      h.elim Or.inl (fun hiB ↦ Or.inr ⟨hiB, hn⟩)
    exact J.lower hsub (J.sup_mem hA hα)

/-- Build the ideal `J_{≤λ}` from `J_{<λ}` by adjoining sets carrying a `lam`-scale mod `J_{<λ}`.
-/
private noncomputable def scaleLeFromLt (a : ι → Cardinal.{u}) (lam : Cardinal.{u})
    (Jlt : Order.Ideal (Set ι)) : Order.Ideal (Set ι) := by
  classical
  exact if hlam : lam.IsRegular then
    { carrier := {A : Set ι | A ∈ Jlt ∨ ∃ f, IsScaleOn a Jlt A lam f}
      lower' := fun {A B} hAB hB ↦ hB.elim (fun h ↦ Or.inl (Jlt.lower hAB h))
        (fun ⟨f, hf⟩ ↦ Or.inr ⟨f, isScaleOn_subset hAB hf⟩)
      nonempty' := ⟨∅, Or.inl Jlt.bot_mem⟩
      directed' := fun A hA B hB ↦ by
        refine ⟨A ∪ B, ?_, Set.subset_union_left, Set.subset_union_right⟩
        rcases hA with hA | ⟨f₁, hf₁⟩ <;> rcases hB with hB | ⟨f₂, hf₂⟩
        · exact Or.inl (Jlt.sup_mem hA hB)
        · exact Or.inr ⟨f₂, isScaleOn_union_mem_ideal hA hf₂⟩
        · rw [Set.union_comm]; exact Or.inr ⟨f₁, isScaleOn_union_mem_ideal hB hf₁⟩
        · exact Or.inr (isScaleOn_union hlam hf₁ hf₂) }
  else Jlt

/-- Build `J_{<λ}` as the union of `J_{≤λ'}` for `λ' < λ`, given monotonicity of the family. -/
private noncomputable def unionLowerIdeals {lam : Cardinal.{u}}
    (ih : ∀ lam' < lam, Order.Ideal (Set ι)) : Order.Ideal (Set ι) where
  carrier := {A : Set ι | ∃ S : Finset {μ : Cardinal.{u} // μ < lam},
    ∃ F : {μ : Cardinal.{u} // μ < lam} → Set ι,
      (∀ μ ∈ S, F μ ∈ ih μ.val μ.property) ∧ A ⊆ ⋃ μ ∈ S, F μ}
  lower' := fun {_ _} hAB ⟨S, F, hF, hsub⟩ ↦ ⟨S, F, hF, hAB.trans hsub⟩
  nonempty' := ⟨∅, ∅, fun _ ↦ ∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, Set.empty_subset _⟩
  directed' := fun A ⟨S₁, F₁, hF₁, hsub₁⟩ B ⟨S₂, F₂, hF₂, hsub₂⟩ ↦ by
    classical
    refine ⟨A ∪ B,
      ⟨S₁ ∪ S₂, fun μ ↦ (if μ ∈ S₁ then F₁ μ else ∅) ∪ (if μ ∈ S₂ then F₂ μ else ∅),
        fun μ hμ ↦ ?_, ?_⟩,
      Set.subset_union_left, Set.subset_union_right⟩
    · have h1 : (if μ ∈ S₁ then F₁ μ else ∅) ∈ ih μ.val μ.property := by
        split_ifs with h; exacts [hF₁ μ h, (ih μ.val μ.property).bot_mem]
      have h2 : (if μ ∈ S₂ then F₂ μ else ∅) ∈ ih μ.val μ.property := by
        split_ifs with h; exacts [hF₂ μ h, (ih μ.val μ.property).bot_mem]
      exact (ih μ.val μ.property).sup_mem h1 h2
    · intro i hi
      rcases hi with hiA | hiB
      · obtain ⟨μ, hμ, hiF⟩ := Set.mem_iUnion₂.mp (hsub₁ hiA)
        exact Set.mem_iUnion₂.mpr ⟨μ, Finset.mem_union_left _ hμ,
          Or.inl (by simp only [hμ, ↓reduceIte]; exact hiF)⟩
      · obtain ⟨μ, hμ, hiF⟩ := Set.mem_iUnion₂.mp (hsub₂ hiB)
        exact Set.mem_iUnion₂.mpr ⟨μ, Finset.mem_union_right _ hμ,
          Or.inr (by simp only [hμ, ↓reduceIte]; exact hiF)⟩

/-- Scale-defined PCF ideal `J_{≤λ}^{sc}` by well-founded recursion on `lam : Cardinal.{u}`. -/
private noncomputable def scaleLeIdeal (a : ι → Cardinal.{u}) :
    Cardinal.{u} → Order.Ideal (Set ι) :=
  WellFounded.fix wellFounded_lt fun lam ih ↦ scaleLeFromLt a lam (unionLowerIdeals ih)

/-- Scale-defined PCF ideal `J_{<λ}^{sc}`: the ideal generated by `⋃_{λ' < λ} J_{≤λ'}^{sc}`. -/
private noncomputable def scaleLtIdeal (a : ι → Cardinal.{u}) (lam : Cardinal.{u}) :
    Order.Ideal (Set ι) :=
  unionLowerIdeals (lam := lam) (fun lam' _ ↦ scaleLeIdeal a lam')

private lemma scaleLeIdeal_eq (a : ι → Cardinal.{u}) (lam : Cardinal.{u}) :
    scaleLeIdeal a lam = scaleLeFromLt a lam (scaleLtIdeal a lam) :=
  WellFounded.fix_eq wellFounded_lt (fun lam ih ↦ scaleLeFromLt a lam (unionLowerIdeals ih)) lam

private lemma scaleLtIdeal_le_scaleLeIdeal (a : ι → Cardinal.{u}) (lam : Cardinal.{u}) :
    scaleLtIdeal a lam ≤ scaleLeIdeal a lam := by
  rw [scaleLeIdeal_eq]
  unfold scaleLeFromLt
  split_ifs
  · exact fun _ h ↦ Or.inl h
  · exact le_rfl

private lemma scaleLeIdeal_le_scaleLtIdeal_of_lt (a : ι → Cardinal.{u})
    {lam₁ lam₂ : Cardinal.{u}} (hlt : lam₁ < lam₂) :
    scaleLeIdeal a lam₁ ≤ scaleLtIdeal a lam₂ := fun A hA ↦
  ⟨{⟨lam₁, hlt⟩}, fun _ ↦ A, fun μ hμ ↦ by rw [Finset.mem_singleton.mp hμ]; exact hA, fun _ hi ↦
    Set.mem_iUnion₂.mpr ⟨⟨lam₁, hlt⟩, Finset.mem_singleton_self _, hi⟩⟩

private lemma scaleLeIdeal_mono (a : ι → Cardinal.{u}) {lam₁ lam₂ : Cardinal.{u}}
    (hle : lam₁ ≤ lam₂) : scaleLeIdeal a lam₁ ≤ scaleLeIdeal a lam₂ := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (scaleLeIdeal_le_scaleLtIdeal_of_lt a hlt).trans (scaleLtIdeal_le_scaleLeIdeal a lam₂)

private lemma mem_scaleLtIdeal_iff {a : ι → Cardinal.{u}} {lam : Cardinal.{u}} {A : Set ι} :
    A ∈ scaleLtIdeal a lam ↔ A = ∅ ∨ ∃ lam' < lam, A ∈ scaleLeIdeal a lam' := by
  constructor
  · rintro ⟨S, F, hF, hsub⟩
    by_cases hSe : S = ∅
    · subst hSe; exact Or.inl (Set.subset_empty_iff.mp (by simpa using hsub))
    · have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hSe
      let m := S.max' hSne
      refine Or.inr ⟨m.val, m.property, (scaleLeIdeal a m.val).lower hsub ?_⟩
      induction S using Finset.induction_on with
      | empty => exact (hSe rfl).elim
      | insert x s hxs ih =>
        have hmem_m : ∀ μ ∈ insert x s, F μ ∈ scaleLeIdeal a m.val := fun μ hμ ↦
          scaleLeIdeal_mono a (Finset.le_max' (insert x s) μ hμ) (hF μ hμ)
        have hbi : ∀ t : Finset {μ : Cardinal.{u} // μ < lam},
            (∀ μ ∈ t, F μ ∈ scaleLeIdeal a m.val) →
            (⋃ μ ∈ t, F μ) ∈ scaleLeIdeal a m.val := fun t ht ↦ by
          induction t using Finset.induction_on with
          | empty => simpa using (scaleLeIdeal a m.val).bot_mem
          | insert y t' _ iht' =>
            rw [Finset.set_biUnion_insert]
            exact (scaleLeIdeal a m.val).sup_mem (ht y (Finset.mem_insert_self _ _))
              (iht' fun μ hμ ↦ ht μ (Finset.mem_insert_of_mem hμ))
        exact hbi (insert x s) hmem_m
  · rintro (rfl | ⟨lam', hlt, hA⟩)
    · exact (scaleLtIdeal a lam).bot_mem
    · exact scaleLeIdeal_le_scaleLtIdeal_of_lt a hlt hA

private lemma mem_scaleLeIdeal_of_isRegular {a : ι → Cardinal.{u}} {lam : Cardinal.{u}}
    (hlam : lam.IsRegular) {A : Set ι} :
    A ∈ scaleLeIdeal a lam ↔
      A ∈ scaleLtIdeal a lam ∨ ∃ f, IsScaleOn a (scaleLtIdeal a lam) A lam f := by
  rw [scaleLeIdeal_eq]
  simp only [scaleLeFromLt, hlam, ↓reduceDIte]
  rfl

private lemma scaleLeIdeal_eq_scaleLtIdeal_of_not_isRegular {a : ι → Cardinal.{u}}
    {lam : Cardinal.{u}} (hlam : ¬ lam.IsRegular) :
    scaleLeIdeal a lam = scaleLtIdeal a lam := by
  rw [scaleLeIdeal_eq]
  simp only [scaleLeFromLt, hlam, ↓reduceDIte]

/-- **Lemma 3 (easy direction)**: every set in `scaleLeIdeal a lam` (resp. `scaleLtIdeal a lam`)
lies in `pcfLeIdeal a lam` (resp. `pcfLtIdeal a lam`). -/
private lemma scaleLeIdeal_le_pcfLeIdeal (a : ι → Cardinal.{u}) (lam : Cardinal.{u}) :
    scaleLeIdeal a lam ≤ pcfLeIdeal a lam := by
  induction lam using WellFoundedLT.induction with
  | ind lam ih =>
    have hlt_le : scaleLtIdeal a lam ≤ pcfLtIdeal a lam := by
      intro A hA
      rcases mem_scaleLtIdeal_iff.mp hA with rfl | ⟨lam', hlt, hA'⟩
      · exact (pcfLtIdeal a lam).bot_mem
      · exact pcfLeIdeal_le_pcfLtIdeal_of_lt hlt (ih lam' hlt hA')
    by_cases hreg : lam.IsRegular
    · intro A hA
      rcases (mem_scaleLeIdeal_of_isRegular hreg).mp hA with hAlt | ⟨f, hf⟩
      · exact pcfLtIdeal_le_pcfLeIdeal a lam (hlt_le hAlt)
      · rw [mem_pcfLeIdeal_iff]
        intro U hAU μ hUμ
        by_cases hresp : ∃ B ∈ scaleLtIdeal a lam, B ∈ U
        · obtain ⟨B, hBlt, hBU⟩ := hresp
          have hBpcf : B ∈ pcfLtIdeal a lam := hlt_le hBlt
          exact ((mem_pcfLtIdeal_iff.mp hBpcf) U hBU μ hUμ).le
        · push Not at hresp
          have hU_tcf : HasUltrafilterTrueCofinality a U lam := by
            rw [hasUltrafilterTrueCofinality_iff]
            refine ⟨isProper_ultrafilterDualIdeal U, hreg, f, ?_, ?_⟩
            · intro α β hαβ
              rw [idealLt_ultrafilterDualIdeal_iff]
              have hbad : {i : ι | i ∈ A ∧ ¬ f α i < f β i} ∉ U := hresp _ (hf.1 hαβ)
              have hgood : {i : ι | i ∈ A ∧ ¬ f α i < f β i}ᶜ ∈ U :=
                Ultrafilter.compl_mem_iff_notMem.mpr hbad
              exact U.sets_of_superset (U.inter_sets hAU hgood) fun i ⟨hiA, hnc⟩ ↦ by
                by_contra hnlt; exact hnc ⟨hiA, hnlt⟩
            · intro g
              obtain ⟨α, hα⟩ := hf.2 g
              refine ⟨α, ?_⟩
              rw [idealLt_ultrafilterDualIdeal_iff]
              have hbad : {i : ι | i ∈ A ∧ ¬ g i < f α i} ∉ U := hresp _ hα
              have hgood : {i : ι | i ∈ A ∧ ¬ g i < f α i}ᶜ ∈ U :=
                Ultrafilter.compl_mem_iff_notMem.mpr hbad
              exact U.sets_of_superset (U.inter_sets hAU hgood) fun i ⟨hiA, hnc⟩ ↦ by
                by_contra hnlt; exact hnc ⟨hiA, hnlt⟩
          exact (hUμ.unique hU_tcf).le
    · rw [scaleLeIdeal_eq_scaleLtIdeal_of_not_isRegular hreg]
      exact hlt_le.trans (pcfLtIdeal_le_pcfLeIdeal a lam)

/-- **Shelah's Boundedness Theorem (Theorem 4)**: if `∀ i, (a i).IsRegular` and
`∀ i, max ℵ₀ (Order.succ #ι) < a i`, then for every cardinal `lam`, `scaleLeIdeal a lam` is
`≤ lam`-bounded (and consequently `scaleLtIdeal a lam` is `< lam`-bounded). -/
private lemma scaleLeIdeal_bounded {a : ι → Cardinal.{u}} (ha_reg : ∀ i, (a i).IsRegular)
    (ha_min : ∀ i, max ℵ₀ (Order.succ #ι) < a i) (lam : Cardinal.{u}) :
    ∀ (α : Type u), #α ≤ lam → ∀ F : α → ∀ i, (a i).ord.ToType,
      ∃ g : ∀ i, (a i).ord.ToType, ∀ x : α, (scaleLeIdeal a lam).IdealLt (F x) g := by
  classical
  have hι1_lt : ∀ i, Order.succ #ι < a i := fun i ↦ (le_max_right _ _).trans_lt (ha_min i)
  have hι0_lt : ∀ i, #ι < a i := fun i ↦ (Order.lt_succ #ι).trans (hι1_lt i)
  have hι1_reg : (max ℵ₀ (Order.succ #ι)).IsRegular := by
    by_cases hfin : ℵ₀ ≤ #ι
    · rw [max_eq_right (hfin.trans (Order.le_succ #ι))]
      exact Cardinal.isRegular_succ hfin
    · have hle : Order.succ #ι ≤ ℵ₀ := Order.succ_le_of_lt (not_le.mp hfin)
      rw [max_eq_left hle]
      exact Cardinal.isRegular_aleph0
  induction lam using WellFoundedLT.induction with
  | ind lam ih =>
    -- First deduce `< lam`-boundedness of `scaleLtIdeal a lam` from `ih`
    have hlt_bdd : ∀ (α : Type u), #α < lam → ∀ F : α → ∀ i, (a i).ord.ToType,
        ∃ g : ∀ i, (a i).ord.ToType, ∀ x : α, (scaleLtIdeal a lam).IdealLt (F x) g := by
      intro α hα F
      obtain ⟨g, hg⟩ := ih #α hα α le_rfl F
      exact ⟨g, fun x ↦ (hg x).mono (scaleLeIdeal_le_scaleLtIdeal_of_lt a hα)⟩
    intro α hα F
    -- Small `lam ≤ max ℵ₀ (Order.succ #ι)`: pointwise bound suffices
    by_cases hsmall : lam ≤ max ℵ₀ (Order.succ #ι)
    · obtain ⟨g, hg⟩ := exists_pointwise_gt_of_card_lt ha_reg F
        (fun i ↦ (hα.trans hsmall).trans_lt (ha_min i))
      exact ⟨g, fun x ↦ Order.Ideal.idealLt_of_lt _ (hg x)⟩
    have hbig : max ℵ₀ (Order.succ #ι) < lam := not_le.mp hsmall
    have hlam_inf : ℵ₀ < lam := (le_max_left _ _).trans_lt hbig
    have hι1_lt_lam : Order.succ #ι < lam := (le_max_right _ _).trans_lt hbig
    -- Case 1: `lam` is singular
    by_cases hreg : lam.IsRegular
    · -- Case 2: `lam` is regular (and `max ℵ₀ (Order.succ #ι) < lam`)
      -- Re-index `F` by `lam.ord.ToType` (or empty if `IsEmpty α`)
      by_cases hαne : Nonempty α
      · have hle_ord : #α ≤ #lam.ord.ToType := by rw [mk_ord_toType]; exact hα
        obtain ⟨emb⟩ := (Cardinal.le_def α lam.ord.ToType).mp hle_ord
        let F₀ : lam.ord.ToType → ∀ i, (a i).ord.ToType := fun γ ↦ F (Function.invFun emb γ)
        have hF_cov : ∀ x : α, ∃ γ : lam.ord.ToType, F x = F₀ γ := fun x ↦
          ⟨emb x, by simp only [F₀, Function.leftInverse_invFun emb.injective x]⟩
        -- Build `<_{J_{<λ}}`-increasing sequence `f γ` above `F₀ γ`
        let fStep : ∀ γ : lam.ord.ToType, (∀ ξ < γ, ∀ i, (a i).ord.ToType) →
            ∀ i, (a i).ord.ToType := fun γ fih ↦
          let S : Option (Set.Iio γ) → ∀ i, (a i).ord.ToType
            | none => F₀ γ
            | some ξ => fih ξ.val ξ.property
          have hS_lt : #(Option (Set.Iio γ)) < lam := by
            rw [Cardinal.mk_option]
            have hIio : #(Set.Iio γ) < lam :=
              (Cardinal.mk_Iio_lt γ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
                (mk_ord_toType lam)
            exact Cardinal.add_lt_of_lt hlam_inf.le hIio
              (Cardinal.one_lt_aleph0.trans hlam_inf)
          Classical.choose (hlt_bdd (Option (Set.Iio γ)) hS_lt S)
        let f : lam.ord.ToType → ∀ i, (a i).ord.ToType := WellFounded.fix wellFounded_lt fStep
        have hf_eq : ∀ γ, f γ = fStep γ (fun ξ _ ↦ f ξ) := fun γ ↦
          WellFounded.fix_eq wellFounded_lt fStep γ
        have hf_spec : ∀ γ, (scaleLtIdeal a lam).IdealLt (F₀ γ) (f γ) ∧
            ∀ ξ < γ, (scaleLtIdeal a lam).IdealLt (f ξ) (f γ) := fun γ ↦ by
          have hsp := Classical.choose_spec (hlt_bdd (Option (Set.Iio γ))
            (by
              rw [Cardinal.mk_option]
              have hIio : #(Set.Iio γ) < lam :=
                (Cardinal.mk_Iio_lt γ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
                  (mk_ord_toType lam)
              exact Cardinal.add_lt_of_lt hlam_inf.le hIio
                (Cardinal.one_lt_aleph0.trans hlam_inf))
            (fun o : Option (Set.Iio γ) ↦ match o with | none => F₀ γ | some ξ => f ξ.val))
          rw [hf_eq γ]
          exact ⟨hsp none, fun ξ hξγ ↦ hsp (some ⟨ξ, hξγ⟩)⟩
        have hf_inc : ∀ ⦃ξ γ : lam.ord.ToType⦄, ξ < γ →
            (scaleLtIdeal a lam).IdealLt (f ξ) (f γ) := fun _ γ h ↦ (hf_spec γ).2 _ h
        -- It suffices to bound `f` mod `scaleLeIdeal a lam`
        suffices hbd_f : ∃ g : ∀ i, (a i).ord.ToType,
            ∀ γ : lam.ord.ToType, (scaleLeIdeal a lam).IdealLt (f γ) g by
          obtain ⟨g, hg⟩ := hbd_f
          refine ⟨g, fun x ↦ ?_⟩
          obtain ⟨γ, hγ⟩ := hF_cov x
          rw [hγ]
          exact ((hf_spec γ).1.mono (scaleLtIdeal_le_scaleLeIdeal a lam)).trans (hg γ)
        -- Proof by contradiction: construct `g_β` for `β < κ := max ℵ₀ (Order.succ #ι)`
        by_contra hnot_bd
        push Not at hnot_bd
        let θ : Cardinal.{u} := max ℵ₀ (Order.succ #ι)
        have hθ_reg : θ.IsRegular := hι1_reg
        have hθ_lt_lam : θ < lam := hbig
        have hθ_lt_a : ∀ i, θ < a i := ha_min
        have : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hreg.aleph0_le
        have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha_reg i).pos
        have : ∀ i, NoMaxOrder (a i).ord.ToType := fun i ↦ Cardinal.noMaxOrder (ha_reg i).aleph0_le
        -- For any `g`, since `g` fails to bound `f` mod `J_{≤λ}`, extract `α(g)` and `g'`
        have hstep_ex : ∀ g : ∀ i, (a i).ord.ToType,
            ∃ (α : lam.ord.ToType) (g' : ∀ i, (a i).ord.ToType),
              let S := {i : ι | g i < f α i}
              S ∉ scaleLeIdeal a lam ∧
              (∀ γ : lam.ord.ToType, {i : ι | i ∈ S ∧ ¬ g' i < f γ i} ∉ scaleLtIdeal a lam) := by
          intro g
          obtain ⟨α₀, hα₀⟩ := hnot_bd g
          obtain ⟨α, hα₀α⟩ := exists_gt α₀
          let S := {i : ι | g i < f α i}
          have hS_not : S ∉ scaleLeIdeal a lam := fun hS ↦ by
            apply hα₀
            have hsub : {i : ι | ¬ f α₀ i < g i} ⊆ S ∪ {i : ι | ¬ f α₀ i < f α i} := by
              intro i hi
              by_cases hlt : f α₀ i < f α i
              · exact Or.inl ((not_lt.mp hi).trans_lt hlt)
              · exact Or.inr hlt
            exact (scaleLeIdeal a lam).lower hsub
              ((scaleLeIdeal a lam).sup_mem hS
                ((scaleLtIdeal_le_scaleLeIdeal a lam) (hf_inc hα₀α)))
          have hnot_scale : ¬ IsScaleOn a (scaleLtIdeal a lam) S lam f := fun hsc ↦
            hS_not ((mem_scaleLeIdeal_of_isRegular hreg).mpr (Or.inr ⟨f, hsc⟩))
          have hinc_S : ∀ ⦃ξ γ : lam.ord.ToType⦄, ξ < γ →
              {i : ι | i ∈ S ∧ ¬ f ξ i < f γ i} ∈ scaleLtIdeal a lam := fun ξ γ h ↦
            (scaleLtIdeal a lam).lower (fun _ h' ↦ h'.2) (hf_inc h)
          have hnot_cof : ¬ ∀ g' : ∀ i, (a i).ord.ToType,
              ∃ γ : lam.ord.ToType, {i : ι | i ∈ S ∧ ¬ g' i < f γ i} ∈ scaleLtIdeal a lam :=
            fun hcof ↦ hnot_scale ⟨hinc_S, hcof⟩
          rw [not_forall] at hnot_cof
          obtain ⟨g', hg'⟩ := hnot_cof
          rw [not_exists] at hg'
          exact ⟨α, g', hS_not, hg'⟩
        -- Recursive construction of `gSeq : θ.ord.ToType → ∀ i, (a i).ord.ToType`
        let stepNext : (∀ i, (a i).ord.ToType) → ∀ i, (a i).ord.ToType := fun cur i ↦
          max (cur i) (Classical.choose (exists_gt
            (Classical.choose (Classical.choose_spec (hstep_ex cur)) i)))
        let gStep : ∀ β : θ.ord.ToType, (∀ β' < β, ∀ i, (a i).ord.ToType) →
            ∀ i, (a i).ord.ToType := fun β gih ↦
          if hne : (Set.Iio β).Nonempty then
            if hlim : Order.IsSuccLimit β then
              ptSup ha_reg (fun ξ : Set.Iio β ↦ gih ξ.val ξ.property) (fun i ↦
                ((Cardinal.mk_Iio_lt β (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
                  (mk_ord_toType θ)).trans (hθ_lt_a i))
            else
              -- `β` is a successor of `β₀`
              have hmax : ∃ β₀ < β, ∀ ξ < β, ξ ≤ β₀ := by
                by_contra hnot
                push Not at hnot
                exact hlim (Order.isLimitElement_iff_isSuccLimit.mp ⟨hne, fun x hx ↦ by
                  obtain ⟨y, hyβ, hxy⟩ := hnot x hx
                  exact ⟨y, hxy, hyβ⟩⟩)
              stepNext (gih (Classical.choose hmax) (Classical.choose_spec hmax).1)
          else fun i ↦ Classical.arbitrary (a i).ord.ToType
        let gSeq : θ.ord.ToType → ∀ i, (a i).ord.ToType := WellFounded.fix wellFounded_lt gStep
        have hgSeq_eq : ∀ β, gSeq β = gStep β (fun ξ _ ↦ gSeq ξ) := fun β ↦
          WellFounded.fix_eq wellFounded_lt gStep β
        have hgSeq_mono : Monotone gSeq := by
          intro β₁ β₂ hle
          induction β₂ using WellFoundedLT.induction with
          | ind β₂ ih₂ =>
            rcases hle.eq_or_lt with rfl | hlt
            · exact le_rfl
            · intro i
              rw [hgSeq_eq β₂]
              dsimp only [gStep]
              have hne : (Set.Iio β₂).Nonempty := ⟨β₁, hlt⟩
              simp only [hne, ↓reduceDIte]
              split_ifs with hlim
              · exact le_ptSup ha_reg (fun ξ : Set.Iio β₂ ↦ gSeq ξ.val) _ ⟨β₁, hlt⟩ i
              · have hmax : ∃ β₀ < β₂, ∀ ξ < β₂, ξ ≤ β₀ := by
                  by_contra hnot
                  push Not at hnot
                  exact hlim (Order.isLimitElement_iff_isSuccLimit.mp ⟨hne, fun x hx ↦ by
                    obtain ⟨y, hyβ, hxy⟩ := hnot x hx
                    exact ⟨y, hxy, hyβ⟩⟩)
                let β₀ := Classical.choose hmax
                have hβ₀_spec := Classical.choose_spec hmax
                exact (ih₂ β₀ hβ₀_spec.1 (hβ₀_spec.2 β₁ hlt) i).trans (le_max_left _ _)
        -- Extract `αSeq β` and `g'Seq β` at each `β < θ`
        let αSeq : θ.ord.ToType → lam.ord.ToType := fun β ↦ Classical.choose (hstep_ex (gSeq β))
        obtain ⟨α_top, hα_top⟩ := exists_gt_of_card_lt hreg αSeq
          (by rw [mk_ord_toType]; exact hθ_lt_lam)
        -- Define `A β := {i | f α_top i < gSeq β i}` and show `A β ⊂ A (succ β)`
        let A : θ.ord.ToType → Set ι := fun β ↦ {i : ι | f α_top i < gSeq β i}
        have hA_mono : Monotone A := fun β₁ β₂ hle i hi ↦ hi.trans_le (hgSeq_mono hle i)
        have : Nonempty θ.ord.ToType := nonempty_toType hθ_reg.pos
        have : NoMaxOrder θ.ord.ToType := Cardinal.noMaxOrder hθ_reg.aleph0_le
        have hA_strict : ∀ β : θ.ord.ToType, ∃ β' : θ.ord.ToType, β < β' ∧
            ∃ i : ι, i ∈ A β' ∧ i ∉ A β := fun β ↦ by
          obtain ⟨β', hββ', hβ'_min⟩ := wellFounded_lt.has_min (Set.Ioi β) (exists_gt β)
          have hne' : (Set.Iio β').Nonempty := ⟨β, hββ'⟩
          have hnotlim' : ¬ Order.IsSuccLimit β' := fun hlim' ↦ by
            obtain ⟨y, hβy, hyβ'⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hlim').2 β hββ'
            exact hβ'_min y hβy hyβ'
          have hmax_eq : ∀ (hmax : ∃ β₀ < β', ∀ ξ < β', ξ ≤ β₀), Classical.choose hmax = β := by
            intro hmax
            have hsp := Classical.choose_spec hmax
            refine le_antisymm ?_ (hsp.2 β hββ')
            by_contra hgt
            exact hβ'_min (Classical.choose hmax) (not_le.mp hgt) hsp.1
          have hg'_le : ∀ i, (Classical.choose (exists_gt
              (Classical.choose (Classical.choose_spec (hstep_ex (gSeq β))) i))) ≤ gSeq β' i := by
            intro i
            have hstep_eq : gSeq β' = stepNext (gSeq β) := by
              rw [hgSeq_eq β']
              dsimp only [gStep]
              simp only [hne', hnotlim', ↓reduceDIte]
              exact congrArg (fun x ↦ stepNext (gSeq x)) (hmax_eq _)
            rw [hstep_eq]
            exact le_max_right _ _
          let Sβ := {i : ι | gSeq β i < f (αSeq β) i}
          let g' := Classical.choose (Classical.choose_spec (hstep_ex (gSeq β)))
          have hg'_spec := Classical.choose_spec (Classical.choose_spec (hstep_ex (gSeq β)))
          have hpos : {i : ι | i ∈ Sβ ∧ ¬ g' i < f α_top i} ∉ scaleLtIdeal a lam :=
            hg'_spec.2 α_top
          have hinc_α : {i : ι | ¬ f (αSeq β) i < f α_top i} ∈ scaleLtIdeal a lam :=
            hf_inc (hα_top β)
          have hdiff_ne : ({i : ι | i ∈ Sβ ∧ ¬ g' i < f α_top i} \
              {i : ι | ¬ f (αSeq β) i < f α_top i}).Nonempty := by
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
            exact hpos ((scaleLtIdeal a lam).lower hemp hinc_α)
          obtain ⟨i, ⟨hiS, hng'⟩, hflt⟩ := hdiff_ne
          have hflt' : f (αSeq β) i < f α_top i := not_not.mp hflt
          have hg_lt_f : gSeq β i < f α_top i := hiS.trans hflt'
          have hf_lt_g' : f α_top i < gSeq β' i := by
            have h1 : f α_top i ≤ g' i := not_lt.mp hng'
            have h2 : g' i < Classical.choose (exists_gt (g' i)) :=
              Classical.choose_spec (exists_gt (g' i))
            exact (h1.trans_lt h2).trans_le (hg'_le i)
          exact ⟨β', hββ', i, hf_lt_g', fun hmem ↦ hg_lt_f.asymm hmem⟩
        -- Build an injection `θ.ord.ToType ↪ ι` from `A`, contradicting `#ι < θ`
        let jump : θ.ord.ToType → θ.ord.ToType := fun β ↦ Classical.choose (hA_strict β)
        let chain : θ.ord.ToType → θ.ord.ToType := WellFounded.fix wellFounded_lt fun γ ch ↦
          if hne : (Set.Iio γ).Nonempty then
            Classical.choose (exists_gt_of_card_lt hθ_reg
              (fun ξ : Set.Iio γ ↦ jump (ch ξ.val ξ.property))
              ((Cardinal.mk_Iio_lt γ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
                (mk_ord_toType θ)))
          else Classical.arbitrary θ.ord.ToType
        have hchain_eq : ∀ γ, chain γ = if hne : (Set.Iio γ).Nonempty then
            Classical.choose (exists_gt_of_card_lt hθ_reg
              (fun ξ : Set.Iio γ ↦ jump (chain ξ.val))
              ((Cardinal.mk_Iio_lt γ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
                (mk_ord_toType θ)))
          else Classical.arbitrary θ.ord.ToType := fun γ ↦
          WellFounded.fix_eq wellFounded_lt _ γ
        have hchain_lt : ∀ ⦃γ₁ γ₂ : θ.ord.ToType⦄, γ₁ < γ₂ → jump (chain γ₁) < chain γ₂ := by
          intro γ₁ γ₂ hlt
          have hne : (Set.Iio γ₂).Nonempty := ⟨γ₁, hlt⟩
          rw [hchain_eq γ₂]
          simp only [hne, ↓reduceDIte]
          exact Classical.choose_spec (exists_gt_of_card_lt hθ_reg
            (fun ξ : Set.Iio γ₂ ↦ jump (chain ξ.val))
            ((Cardinal.mk_Iio_lt γ₂ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
              (mk_ord_toType θ))) ⟨γ₁, hlt⟩
        let witness : θ.ord.ToType → ι := fun γ ↦
          Classical.choose (Classical.choose_spec (hA_strict (chain γ))).2
        have hwit_spec : ∀ γ, witness γ ∈ A (jump (chain γ)) ∧ witness γ ∉ A (chain γ) := fun γ ↦
          Classical.choose_spec (Classical.choose_spec (hA_strict (chain γ))).2
        have hwit_inj : Function.Injective witness := by
          intro γ₁ γ₂ heq
          rcases lt_trichotomy γ₁ γ₂ with hlt | rfl | hgt
          · have h1 : witness γ₁ ∈ A (chain γ₂) :=
              hA_mono (hchain_lt hlt).le (hwit_spec γ₁).1
            exact ((hwit_spec γ₂).2 (heq ▸ h1)).elim
          · rfl
          · have h1 : witness γ₂ ∈ A (chain γ₁) :=
              hA_mono (hchain_lt hgt).le (hwit_spec γ₂).1
            exact ((hwit_spec γ₁).2 (heq.symm ▸ h1)).elim
        have hcard_le : θ ≤ #ι := by
          simpa only [mk_ord_toType] using Cardinal.mk_le_of_injective hwit_inj
        exact hcard_le.not_gt ((Order.lt_succ #ι).trans_le (le_max_right _ _))
      · rw [not_nonempty_iff] at hαne
        have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha_reg i).pos
        exact ⟨fun i ↦ Classical.arbitrary (a i).ord.ToType, fun x ↦ (hαne.false x).elim⟩
    · -- Case 1: `lam` is singular (not regular, and `ℵ₀ < lam`)
      rw [scaleLeIdeal_eq_scaleLtIdeal_of_not_isRegular hreg]
      have hsing : lam.IsSingular := ⟨hlam_inf.le, fun h ↦ hreg ⟨hlam_inf.le, h.ge⟩⟩
      have hcof_lt : lam.ord.cof < lam := hsing.cof_ord_lt
      by_cases hαne : Nonempty α
      · have hle_ord : #α ≤ #lam.ord.ToType := by rw [mk_ord_toType]; exact hα
        obtain ⟨emb⟩ := (Cardinal.le_def α lam.ord.ToType).mp hle_ord
        let F₀ : lam.ord.ToType → ∀ i, (a i).ord.ToType := fun γ ↦ F (Function.invFun emb γ)
        obtain ⟨C, hCcof, hCcard⟩ := Order.exists_cof_eq lam.ord.ToType
        have hC_lt : #C < lam := by rw [hCcard, Ordinal.cof_toType]; exact hcof_lt
        have hIio_lt : ∀ c : C, #(Set.Iio c.val) < lam := fun c ↦
          (Cardinal.mk_Iio_lt c.val (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
            (mk_ord_toType lam)
        choose gC hgC using fun c : C ↦
          hlt_bdd (Set.Iio c.val) (hIio_lt c) (fun ξ ↦ F₀ ξ.val)
        obtain ⟨h, hh⟩ := hlt_bdd C hC_lt gC
        refine ⟨h, fun x ↦ ?_⟩
        obtain ⟨c, hcC, hxc⟩ := hCcof (emb x)
        have : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hlam_inf.le
        obtain ⟨c', hc'C, hcc'⟩ := hCcof (Classical.choose (exists_gt c))
        have hlt_c' : emb x < c' :=
          hxc.trans_lt ((Classical.choose_spec (exists_gt c)).trans_le hcc')
        have hFx : F x = F₀ (emb x) := by
          simp only [F₀, Function.leftInverse_invFun emb.injective x]
        rw [hFx]
        exact (hgC ⟨c', hc'C⟩ ⟨emb x, hlt_c'⟩).trans (hh ⟨c', hc'C⟩)
      · rw [not_nonempty_iff] at hαne
        have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha_reg i).pos
        exact ⟨fun i ↦ Classical.arbitrary (a i).ord.ToType, fun x ↦ (hαne.false x).elim⟩

/-- **Corollary 5**: under `∀ i, (a i).IsRegular` and `∀ i, max ℵ₀ (Order.succ #ι) < a i`, the
scale-defined ideal `scaleLeIdeal a lam` coincides with the ultrafilter-defined ideal
`pcfLeIdeal a lam` (and likewise `scaleLtIdeal a lam = pcfLtIdeal a lam`). -/
private lemma scaleLeIdeal_eq_pcfLeIdeal {a : ι → Cardinal.{u}} (ha_reg : ∀ i, (a i).IsRegular)
    (ha_min : ∀ i, max ℵ₀ (Order.succ #ι) < a i) (lam : Cardinal.{u}) :
    scaleLeIdeal a lam = pcfLeIdeal a lam := by
  refine le_antisymm (scaleLeIdeal_le_pcfLeIdeal a lam) ?_
  intro A hA
  by_contra hnot
  -- Extend `{B | B ∈ scaleLeIdeal a lam}` + `Aᶜ` to a maximal ideal (ultrafilter on `A`)
  let K : Order.Ideal (Set ι) := scaleLeIdeal a lam ⊔ Order.Ideal.principal Aᶜ
  have hK_proper : K.IsProper := by
    rw [Order.Ideal.isProper_iff_top_notMem]
    intro htop
    rcases Order.Ideal.mem_sup.mp htop with ⟨B, hB, C, hC, hsub⟩
    rw [Order.Ideal.mem_principal] at hC
    have hAB : A ⊆ B := fun i hiA ↦ by
      rcases hsub (Set.mem_univ i) with hiB | hiC
      · exact hiB
      · exact False.elim (hC hiC hiA)
    exact hnot ((scaleLeIdeal a lam).lower hAB hB)
  obtain ⟨M, hKM, hMmax⟩ := hK_proper.exists_le_maximal
  let U := ultrafilterOfMaximalIdeal M hMmax
  have hAU : A ∈ U := by
    rw [mem_ultrafilterOfMaximalIdeal_iff]
    exact hKM (le_iff_mem_imp_mem.mp le_sup_right Order.Ideal.mem_principal_self)
  obtain ⟨δ, hUδ⟩ := exists_hasUltrafilterTrueCofinality ha_reg U
  have hδ_le : δ ≤ lam := (mem_pcfLeIdeal_iff.mp hA) U hAU δ hUδ
  obtain ⟨_, _, f, _, hf_cof⟩ := hasUltrafilterTrueCofinality_iff.mp hUδ
  obtain ⟨g, hg⟩ := scaleLeIdeal_bounded ha_reg ha_min lam δ.ord.ToType
    (by rw [mk_ord_toType]; exact hδ_le) f
  obtain ⟨α, hα⟩ := hf_cof g
  have h1 : (ultrafilterDualIdeal U).IdealLt (f α) g := by
    rw [ultrafilterDualIdeal_ultrafilterOfMaximalIdeal]
    exact (hg α).mono (le_sup_left.trans hKM)
  exact (h1.trans hα).irrefl (isProper_ultrafilterDualIdeal U) (f α)

private lemma scaleLtIdeal_eq_pcfLtIdeal {a : ι → Cardinal.{u}} (ha_reg : ∀ i, (a i).IsRegular)
    (ha_min : ∀ i, max ℵ₀ (Order.succ #ι) < a i) (lam : Cardinal.{u}) :
    scaleLtIdeal a lam = pcfLtIdeal a lam := by
  refine le_antisymm ?_ ?_
  · intro A hA
    rcases mem_scaleLtIdeal_iff.mp hA with rfl | ⟨lam', hlt, hA'⟩
    · exact (pcfLtIdeal a lam).bot_mem
    · exact pcfLeIdeal_le_pcfLtIdeal_of_lt hlt (scaleLeIdeal_le_pcfLeIdeal a lam' hA')
  · intro A hA
    by_contra hnot
    let K : Order.Ideal (Set ι) := scaleLtIdeal a lam ⊔ Order.Ideal.principal Aᶜ
    have hK_proper : K.IsProper := by
      rw [Order.Ideal.isProper_iff_top_notMem]
      intro htop
      rcases Order.Ideal.mem_sup.mp htop with ⟨B, hB, C, hC, hsub⟩
      rw [Order.Ideal.mem_principal] at hC
      have hAB : A ⊆ B := fun i hiA ↦ by
        rcases hsub (Set.mem_univ i) with hiB | hiC
        · exact hiB
        · exact False.elim (hC hiC hiA)
      exact hnot ((scaleLtIdeal a lam).lower hAB hB)
    obtain ⟨M, hKM, hMmax⟩ := hK_proper.exists_le_maximal
    let U := ultrafilterOfMaximalIdeal M hMmax
    have hAU : A ∈ U := by
      rw [mem_ultrafilterOfMaximalIdeal_iff]
      exact hKM (le_iff_mem_imp_mem.mp le_sup_right Order.Ideal.mem_principal_self)
    obtain ⟨δ, hUδ⟩ := exists_hasUltrafilterTrueCofinality ha_reg U
    have hδ_lt : δ < lam := (mem_pcfLtIdeal_iff.mp hA) U hAU δ hUδ
    obtain ⟨_, _, f, _, hf_cof⟩ := hasUltrafilterTrueCofinality_iff.mp hUδ
    obtain ⟨g, hg⟩ := scaleLeIdeal_bounded ha_reg ha_min δ δ.ord.ToType
      (by rw [mk_ord_toType]) f
    obtain ⟨α, hα⟩ := hf_cof g
    have h1 : (ultrafilterDualIdeal U).IdealLt (f α) g := by
      rw [ultrafilterDualIdeal_ultrafilterOfMaximalIdeal]
      exact (hg α).mono
        (((scaleLeIdeal_le_scaleLtIdeal_of_lt a hδ_lt).trans le_sup_left).trans hKM)
    exact (h1.trans hα).irrefl (isProper_ultrafilterDualIdeal U) (f α)

/-- **Shelah's `J_{<λ}`-Boundedness Theorem**: under `∀ i, (a i).IsRegular` and
`∀ i, max ℵ₀ (Order.succ #ι) < a i`, any `< lam`-sized family in `∏ a` is bounded modulo
`pcfLtIdeal a lam`, and any `≤ lam`-sized family is bounded modulo `pcfLeIdeal a lam`. -/
theorem pcfLtIdeal_bounded {a : ι → Cardinal.{u}} (ha_reg : ∀ i, (a i).IsRegular)
    (ha_min : ∀ i, max ℵ₀ (Order.succ #ι) < a i) (lam : Cardinal.{u})
    {α : Type u} (hα : #α < lam) (F : α → ∀ i, (a i).ord.ToType) :
    ∃ g : ∀ i, (a i).ord.ToType, ∀ x : α, (pcfLtIdeal a lam).IdealLt (F x) g := by
  rw [← scaleLtIdeal_eq_pcfLtIdeal ha_reg ha_min lam]
  obtain ⟨g, hg⟩ := scaleLeIdeal_bounded ha_reg ha_min #α α le_rfl F
  exact ⟨g, fun x ↦ (hg x).mono (scaleLeIdeal_le_scaleLtIdeal_of_lt a hα)⟩

theorem pcfLeIdeal_bounded {a : ι → Cardinal.{u}} (ha_reg : ∀ i, (a i).IsRegular)
    (ha_min : ∀ i, max ℵ₀ (Order.succ #ι) < a i) (lam : Cardinal.{u})
    {α : Type u} (hα : #α ≤ lam) (F : α → ∀ i, (a i).ord.ToType) :
    ∃ g : ∀ i, (a i).ord.ToType, ∀ x : α, (pcfLeIdeal a lam).IdealLt (F x) g := by
  rw [← scaleLeIdeal_eq_pcfLeIdeal ha_reg ha_min lam]
  exact scaleLeIdeal_bounded ha_reg ha_min lam α hα F

/-- **Scale characterization of `pcfLeIdeal` (Corollary 5)**: under `∀ i, (a i).IsRegular` and
`∀ i, max ℵ₀ (Order.succ #ι) < a i`, for regular `lam`, a set `A` lies in `pcfLeIdeal a lam` iff
either `A ∈ pcfLtIdeal a lam` or `A` carries a `lam`-scale modulo `pcfLtIdeal a lam`. -/
theorem mem_pcfLeIdeal_iff_exists_isScaleOn {a : ι → Cardinal.{u}}
    (ha_reg : ∀ i, (a i).IsRegular) (ha_min : ∀ i, max ℵ₀ (Order.succ #ι) < a i)
    {lam : Cardinal.{u}} (hlam : lam.IsRegular) {A : Set ι} :
    A ∈ pcfLeIdeal a lam ↔
      A ∈ pcfLtIdeal a lam ∨ ∃ f, IsScaleOn a (pcfLtIdeal a lam) A lam f := by
  rw [← scaleLeIdeal_eq_pcfLeIdeal ha_reg ha_min lam,
    ← scaleLtIdeal_eq_pcfLtIdeal ha_reg ha_min lam,
    mem_scaleLeIdeal_of_isRegular hlam]

/-- **Corollary 9 (Existence of `max pcf(a)` for progressive families)**: every nonempty
progressive regular family `a : ι → Cardinal.{u}` has a greatest element in `pcfSet a`. -/
theorem exists_isGreatest_pcfSet_of_isProgressiveRegularFamily [Nonempty ι]
    {a : ι → Cardinal.{u}} (ha : IsProgressiveRegularFamily a) :
    ∃ m : Cardinal.{u}, IsGreatest (pcfSet a) m := by
  classical
  -- Split `ι` into `S_small := {i | a i ≤ max ℵ₀ (Order.succ #ι)}` and `S_big := S_smallᶜ`
  let θ : Cardinal.{u} := max ℵ₀ (Order.succ #ι)
  by_cases hfin : Finite ι
  · rw [pcfSet_eq_range_of_finite ha.isRegular]
    have : Fintype ι := Fintype.ofFinite ι
    let S : Finset Cardinal.{u} := Finset.univ.image a
    have hSne : S.Nonempty := Finset.univ_nonempty.image a
    refine ⟨S.max' hSne, ?_, ?_⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem S hSne)
      exact ⟨i, hi⟩
    · rintro _ ⟨i, rfl⟩
      exact Finset.le_max' S (a i) (Finset.mem_image_of_mem a (Finset.mem_univ i))
  · have hinf : ℵ₀ ≤ #ι := Cardinal.infinite_iff.mp (not_finite_iff_infinite.mp hfin)
    have hθ_eq : θ = Order.succ #ι := max_eq_right (hinf.trans (Order.le_succ #ι))
    let S₁ : Set ι := {i : ι | a i = Order.succ #ι}
    let S₂ : Set ι := {i : ι | Order.succ #ι < a i}
    have hsplit : (Set.univ : Set ι) = S₁ ∪ S₂ := by
      ext i
      simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, S₁, S₂, true_iff]
      exact (Order.succ_le_of_lt (ha.card_lt i)).eq_or_lt.elim (fun h ↦ Or.inl h.symm) Or.inr
    -- Every `S₂` has a max in `pcfSetOn a S₂` (if nonempty)
    have hS₂_max : S₂.Nonempty → ∃ m₂, IsGreatest (pcfSetOn a S₂) m₂ := fun hS₂ne ↦ by
      let a₂ : S₂ → Cardinal.{u} := fun i ↦ a i.val
      have ha₂_reg : ∀ i : S₂, (a₂ i).IsRegular := fun i ↦ ha.isRegular i.val
      have ha₂_min : ∀ i : S₂, max ℵ₀ (Order.succ #S₂) < a₂ i := fun i ↦ by
        have hle : max ℵ₀ (Order.succ #S₂) ≤ Order.succ #ι :=
          max_le (hinf.trans (Order.le_succ #ι)) (Order.succ_le_succ (Cardinal.mk_subtype_le _))
        exact hle.trans_lt i.property
      -- Show `⋃ lam, scaleLeIdeal a₂ lam = Set.univ`
      have hex_univ : ∃ lam : Cardinal.{u}, (Set.univ : Set S₂) ∈ scaleLeIdeal a₂ lam := by
        by_contra hnot
        push Not at hnot
        let J : Order.Ideal (Set S₂) :=
          { carrier := {B : Set S₂ | ∃ lam : Cardinal.{u}, B ∈ scaleLeIdeal a₂ lam}
            lower' := fun {_ _} hAB ⟨lam, hB⟩ ↦ ⟨lam, (scaleLeIdeal a₂ lam).lower hAB hB⟩
            nonempty' := ⟨∅, 0, (scaleLeIdeal a₂ 0).bot_mem⟩
            directed' := fun A ⟨l₁, hA⟩ B ⟨l₂, hB⟩ ↦
              ⟨A ∪ B, ⟨max l₁ l₂,
                (scaleLeIdeal a₂ (max l₁ l₂)).sup_mem
                  (scaleLeIdeal_mono a₂ (le_max_left _ _) hA)
                  (scaleLeIdeal_mono a₂ (le_max_right _ _) hB)⟩,
                Set.subset_union_left, Set.subset_union_right⟩ }
        have hJ_proper : J.IsProper :=
          Order.Ideal.isProper_iff_top_notMem.mpr fun ⟨lam, htop⟩ ↦ hnot lam htop
        obtain ⟨M, hJM, hMmax⟩ := hJ_proper.exists_le_maximal
        let U := ultrafilterOfMaximalIdeal M hMmax
        obtain ⟨μ, hUμ⟩ := exists_hasUltrafilterTrueCofinality ha₂_reg U
        have hU_mem : (Set.univ : Set S₂) ∈ U := U.univ_sets
        -- By `scaleLeIdeal_eq_pcfLeIdeal`, `scaleLeIdeal a₂ μ` is `≤ μ`-bounded, contradiction!
        obtain ⟨_, _, f, _, hf_cof⟩ := hasUltrafilterTrueCofinality_iff.mp hUμ
        obtain ⟨g, hg⟩ := scaleLeIdeal_bounded ha₂_reg ha₂_min μ μ.ord.ToType
          (by rw [mk_ord_toType]) f
        obtain ⟨α, hα⟩ := hf_cof g
        have h1 : (ultrafilterDualIdeal U).IdealLt (f α) g := by
          rw [ultrafilterDualIdeal_ultrafilterOfMaximalIdeal]
          exact (hg α).mono (fun _ hB ↦ hJM ⟨μ, hB⟩)
        exact (h1.trans hα).irrefl (isProper_ultrafilterDualIdeal U) (f α)
      obtain ⟨m₂, hm₂_mem, hm₂_min⟩ :=
        wellFounded_lt.has_min {lam : Cardinal.{u} | (Set.univ : Set S₂) ∈ scaleLeIdeal a₂ lam}
          hex_univ
      -- Map `pcfSet a₂` to `pcfSetOn a S₂`
      have hpcf_eq : pcfSet a₂ = pcfSetOn a S₂ := by
        ext μ
        constructor
        · intro hμ
          obtain ⟨U, hU⟩ := mem_pcfSet_iff.mp hμ
          rw [mem_pcfSetOn_iff]
          refine ⟨U.map Subtype.val, U.sets_of_superset U.univ_sets (fun i _ ↦ i.property), ?_⟩
          rw [hasUltrafilterTrueCofinality_iff]
          refine ⟨isProper_ultrafilterDualIdeal _, hU.isRegular, ?_⟩
          obtain ⟨_, _, f, hf_inc, hf_cof⟩ := hasUltrafilterTrueCofinality_iff.mp hU
          have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha.pos i)
          let f' : μ.ord.ToType → ∀ i, (a i).ord.ToType := fun α i ↦
            if hi : i ∈ S₂ then f α ⟨i, hi⟩ else Classical.arbitrary (a i).ord.ToType
          refine ⟨f', fun α β hαβ ↦ ?_, fun g ↦ ?_⟩
          · rw [idealLt_ultrafilterDualIdeal_iff]
            have h1 := idealLt_ultrafilterDualIdeal_iff.mp (hf_inc hαβ)
            exact U.sets_of_superset h1 fun i hi ↦ by
              change f' α i.val < f' β i.val
              simp only [f', i.property, ↓reduceDIte]
              exact hi
          · obtain ⟨α, hα⟩ := hf_cof (fun i : S₂ ↦ g i.val)
            refine ⟨α, ?_⟩
            rw [idealLt_ultrafilterDualIdeal_iff]
            have h1 := idealLt_ultrafilterDualIdeal_iff.mp hα
            exact U.sets_of_superset h1 fun i hi ↦ by
              change g i.val < f' α i.val
              simp only [f', i.property, ↓reduceDIte]
              exact hi
        · intro hμ
          obtain ⟨U, hUS₂, hU⟩ := mem_pcfSetOn_iff.mp hμ
          rw [mem_pcfSet_iff]
          let U₂ : Ultrafilter S₂ := Ultrafilter.ofComplNotMemIff
            { sets := {T : Set S₂ | Subtype.val '' T ∈ U}
              univ_sets := by
                change Subtype.val '' (Set.univ : Set S₂) ∈ U
                rwa [Subtype.coe_image_univ]
              sets_of_superset := fun {T₁ T₂} hT₁ hsub ↦
                U.sets_of_superset hT₁ (Set.image_mono hsub)
              inter_sets := fun {T₁ T₂} hT₁ hT₂ ↦ by
                change Subtype.val '' (T₁ ∩ T₂) ∈ U
                rw [Set.image_inter Subtype.val_injective]
                exact U.inter_sets hT₁ hT₂ }
            (fun T ↦ by
              change Subtype.val '' Tᶜ ∉ U ↔ Subtype.val '' T ∈ U
              have hcompl : Subtype.val '' Tᶜ = S₂ \ Subtype.val '' T := by
                ext x
                simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Subtype.exists]
                exact ⟨fun ⟨y, hy, hny, hxy⟩ ↦ hxy ▸ ⟨hy, fun ⟨z, hz, hzt, hzy⟩ ↦
                    hny (by subst hzy; exact hzt)⟩,
                  fun ⟨hx, hnx⟩ ↦ ⟨x, hx, fun h ↦ hnx ⟨x, hx, h, rfl⟩, rfl⟩⟩
              rw [hcompl, Set.sdiff_eq]
              refine ⟨fun h ↦ by_contra fun hnot ↦
                  h (U.inter_sets hUS₂ (Ultrafilter.compl_mem_iff_notMem.mpr hnot)),
                fun hT hI ↦ Ultrafilter.compl_mem_iff_notMem.mp
                  (U.sets_of_superset hI Set.inter_subset_right) hT⟩)
          refine ⟨U₂, ?_⟩
          rw [hasUltrafilterTrueCofinality_iff]
          refine ⟨isProper_ultrafilterDualIdeal _, hU.isRegular, ?_⟩
          obtain ⟨_, _, f, hf_inc, hf_cof⟩ := hasUltrafilterTrueCofinality_iff.mp hU
          have : ∀ i, Nonempty (a i).ord.ToType := fun i ↦ nonempty_toType (ha.pos i)
          refine ⟨fun α i ↦ f α i.val, fun α β hαβ ↦ ?_, fun g ↦ ?_⟩
          · rw [idealLt_ultrafilterDualIdeal_iff]
            have h1 := idealLt_ultrafilterDualIdeal_iff.mp (hf_inc hαβ)
            change Subtype.val '' {i : S₂ | f α i.val < f β i.val} ∈ U
            refine U.sets_of_superset (U.inter_sets h1 hUS₂) ?_
            intro i ⟨hi1, hiS⟩
            exact ⟨⟨i, hiS⟩, hi1, rfl⟩
          · let g' : ∀ i, (a i).ord.ToType := fun i ↦
              if hi : i ∈ S₂ then g ⟨i, hi⟩ else Classical.arbitrary (a i).ord.ToType
            obtain ⟨α, hα⟩ := hf_cof g'
            refine ⟨α, ?_⟩
            rw [idealLt_ultrafilterDualIdeal_iff]
            have h1 := idealLt_ultrafilterDualIdeal_iff.mp hα
            change Subtype.val '' {i : S₂ | g i < f α i.val} ∈ U
            refine U.sets_of_superset (U.inter_sets h1 hUS₂) ?_
            intro i ⟨hgi, hiS⟩
            refine ⟨⟨i, hiS⟩, ?_, rfl⟩
            change g' i < f α i at hgi
            simp only [g', hiS, ↓reduceDIte] at hgi
            exact hgi
      have hm₂_le : ∀ μ ∈ pcfSet a₂, μ ≤ m₂ := fun μ hμ ↦ by
        have hm₂_mem' : (Set.univ : Set S₂) ∈ scaleLeIdeal a₂ m₂ := hm₂_mem
        rw [scaleLeIdeal_eq_pcfLeIdeal ha₂_reg ha₂_min] at hm₂_mem'
        obtain ⟨U, hU⟩ := mem_pcfSet_iff.mp hμ
        exact (mem_pcfLeIdeal_iff.mp hm₂_mem') U U.univ_sets μ hU
      have hm₂_mem_pcf : m₂ ∈ pcfSet a₂ := by
        have hnot_lt : (Set.univ : Set S₂) ∉ scaleLtIdeal a₂ m₂ := fun hlt ↦ by
          rcases mem_scaleLtIdeal_iff.mp hlt with hemp | ⟨lam', hlt', hmem'⟩
          · obtain ⟨i₀, hi₀⟩ := hS₂ne
            have : (⟨i₀, hi₀⟩ : S₂) ∈ (∅ : Set S₂) := hemp ▸ Set.mem_univ _
            exact this
          · exact hm₂_min lam' hmem' hlt'
        rw [scaleLtIdeal_eq_pcfLtIdeal ha₂_reg ha₂_min] at hnot_lt
        rw [mem_pcfLtIdeal_iff_pcfSetOn, pcfSetOn_univ] at hnot_lt
        push Not at hnot_lt
        obtain ⟨μ, hμ, hm₂_le_μ⟩ := hnot_lt
        have heq : μ = m₂ := le_antisymm (hm₂_le μ hμ) hm₂_le_μ
        exact heq ▸ hμ
      rw [← hpcf_eq]
      exact ⟨m₂, hm₂_mem_pcf, hm₂_le⟩
    -- Combine `S₁` and `S₂`
    have hpcf_union : pcfSet a = pcfSetOn a S₁ ∪ pcfSetOn a S₂ := by
      rw [← pcfSetOn_univ, hsplit, pcfSetOn_union]
    rw [hpcf_union]
    by_cases hS₂ne : S₂.Nonempty
    · obtain ⟨m₂, hm₂_mem, hm₂_max⟩ := hS₂_max hS₂ne
      refine ⟨m₂, Or.inr hm₂_mem, fun μ hμ ↦ ?_⟩
      rcases hμ with hμ₁ | hμ₂
      · have hμ₁_eq : μ = Order.succ #ι :=
          Set.mem_singleton_iff.mp (pcfSetOn_eq_const_subset ha.pos
            (Cardinal.isRegular_succ hinf) (Order.lt_succ #ι) hμ₁)
        rw [hμ₁_eq]
        exact (lt_of_mem_pcfSetOn_of_forall_lt ha.isRegular (fun _ h ↦ h) hm₂_mem).le
      · exact hm₂_max hμ₂
    · rw [Set.not_nonempty_iff_eq_empty] at hS₂ne
      have hS₁_univ : S₁ = Set.univ := by
        rw [hS₂ne, Set.union_empty] at hsplit; exact hsplit.symm
      rw [hS₂ne, pcfSetOn_empty, Set.union_empty]
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hmem : Order.succ #ι ∈ pcfSetOn a S₁ := by
        rw [hS₁_univ, pcfSetOn_univ]
        have hi₀ : a i₀ = Order.succ #ι := by
          have : i₀ ∈ S₁ := hS₁_univ ▸ Set.mem_univ i₀; exact this
        exact hi₀ ▸ apply_mem_pcfSet ha.pos (ha.isRegular i₀)
      refine ⟨Order.succ #ι, hmem, fun μ hμ ↦ ?_⟩
      exact (Set.mem_singleton_iff.mp (pcfSetOn_eq_const_subset ha.pos
        (Cardinal.isRegular_succ hinf) (Order.lt_succ #ι) hμ)).le

end ScaleIdealsAndBoundedness

end PaperLib.SetTheory.Pcf
