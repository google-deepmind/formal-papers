module

public import PaperLib.Order.Filter.BoundedUltralimit
public import PaperLib.Order.Filter.PuritzSky
public import PaperLib.Order.Filter.Stationary

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Filter Bases, Coinitial Families, Filter Character, and Finite Pushforward Selection

This module develops set-family filter bases under actual inclusion (`PaperLib.Filter.IsBaseFor`),
coinitial families (`PaperLib.Filter.IsCoinitial`), free-filter kernel and disjoint-sum
characterizations (building on `Filter.IsFree` from `PaperLib.Order.Filter.Stationary`), filter
and ultrafilter characters $\chi(\mathcal{F})$ (`PaperLib.Filter.character`,
`PaperLib.Ultrafilter.character`), linked, $r$-linked, and centered set families
(`PaperLib.Set.IsLinked`, `PaperLib.Set.IsRLinked`, `PaperLib.Set.IsCentered`), the finite
intersection base-generation theorem for centered families, and the finite selection lemma for
filter pushforwards onto ultrafilters.

## Main definitions

- `PaperLib.Set.IsLinked`, `PaperLib.Set.IsRLinked`, `PaperLib.Set.IsCentered`: linked,
  $r$-linked, and centered set families.
- `PaperLib.Filter.IsBaseFor`, `PaperLib.Filter.IsCoinitial`: filter bases under actual inclusion
  and coinitial set families.
- `PaperLib.Filter.character`, `PaperLib.Ultrafilter.character`: least infinite cardinality of a
  filter base under inclusion.

## Main results

- `PaperLib.Filter.isFree_iff_ker_eq_empty`, `PaperLib.Filter.IsFree.infinite_of_mem`,
  `PaperLib.Ultrafilter.isFree_coe_iff`, `PaperLib.Filter.isFree_sum`,
  `PaperLib.Filter.isFree_iSup_map_sigmaMk`: kernel characterization of free filters
  ($\mathcal{F}$ proper with $\bigcap \mathcal{F} = \emptyset$) and disjoint sums of free filters.
- `PaperLib.Set.isRLinked_two_iff_isLinked`, `PaperLib.Set.isCentered_of_isChain_of_nonempty`,
  `PaperLib.Filter.exists_isBaseFor_generate_of_isCentered`,
  `PaperLib.Ultrafilter.isBaseFor_of_isCoinitial_of_isLinked`: chain centeredness, finite
  intersection base closure for centered families, and linked coinitial ultrafilter bases.
- `PaperLib.Filter.character_map_le`, `PaperLib.Filter.character_inf_principal_le`,
  `PaperLib.Filter.character_le_max_aleph0_two_pow_mk`, `PaperLib.Filter.character_le_two_pow_mk`,
  `PaperLib.Filter.character_congr_of_equiv`: monotonicity under pushforwards and positive
  restrictions, bijection invariance, and power-set upper bounds.
- `PaperLib.Filter.exists_isPositiveSet_map_inf_principal_eq_of_biUnion_mem`,
  `PaperLib.Filter.character_le_of_biUnion_mem`: finite selection lemma for filter pushforwards onto
  ultrafilters and the resulting character lower bound.
- `PaperLib.Filter.not_isFree_pure_nat`, `PaperLib.Filter.character_pure_nat`,
  `PaperLib.Set.isLinked_and_not_isRLinked_three_nat`, `PaperLib.Set.isCentered_even_nat`: positive
  and negative witnesses on $\mathbb{N}$.

## References

- W. W. Comfort and S. Negrepontis, *The Theory of Ultrafilters*, Springer, 1974,
  DOI `10.1007/978-3-642-65780-1`, ISBN `3-540-06604-7`.
- T. Jech, *Set Theory*, 3rd ed., Springer, 2003, DOI `10.1007/3-540-44761-x`,
  ISBN `978-3-540-44085-7`.
- A. Blass, *Combinatorial Cardinal Characteristics of the Continuum*, in *Handbook of Set Theory*,
  Springer, 2010, DOI `10.1007/978-1-4020-5764-9_7`.
- E. K. van Douwen, *The Integers and Topology*, in *Handbook of Set-Theoretic Topology*,
  North-Holland, 1984, DOI `10.1016/b978-0-444-86580-9.50006-9`.
* Jerzy Kcakol, *Ultrafilter characters and local $π$-bases*, arXiv:2610.12612 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Cardinal Set

universe u

namespace PaperLib

namespace Set

section FamilyIntersectionProperties

variable {α β : Type*}

/-- A family $\mathcal{B} \subseteq \mathcal{P}(\alpha)$ is *linked* if any two members have
nonempty intersection. -/
@[expose]
def IsLinked (ℬ : _root_.Set (_root_.Set α)) : Prop :=
  ∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∩ B).Nonempty

/-- Definitional unfolding of `PaperLib.Set.IsLinked`. -/
lemma isLinked_def (ℬ : _root_.Set (_root_.Set α)) :
    IsLinked ℬ = (∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∩ B).Nonempty) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Set.IsLinked`. -/
@[grind =]
lemma isLinked_iff {ℬ : _root_.Set (_root_.Set α)} :
    IsLinked ℬ ↔ ∀ A ∈ ℬ, ∀ B ∈ ℬ, (A ∩ B).Nonempty :=
  Iff.rfl

/-- A family $\mathcal{B} \subseteq \mathcal{P}(\alpha)$ is *$r$-linked* if every nonempty finite
subfamily of at most $r$ members has nonempty intersection. -/
@[expose]
def IsRLinked (r : ℕ) (ℬ : _root_.Set (_root_.Set α)) : Prop :=
  ∀ F : Finset (_root_.Set α),
    (F : _root_.Set (_root_.Set α)) ⊆ ℬ → F.Nonempty → F.card ≤ r → (⋂ B ∈ F, B).Nonempty

/-- Definitional unfolding of `PaperLib.Set.IsRLinked`. -/
lemma isRLinked_def (r : ℕ) (ℬ : _root_.Set (_root_.Set α)) :
    IsRLinked r ℬ =
      (∀ F : Finset (_root_.Set α),
        (F : _root_.Set (_root_.Set α)) ⊆ ℬ → F.Nonempty → F.card ≤ r → (⋂ B ∈ F, B).Nonempty) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Set.IsRLinked`. -/
@[grind =]
lemma isRLinked_iff {r : ℕ} {ℬ : _root_.Set (_root_.Set α)} :
    IsRLinked r ℬ ↔
      ∀ F : Finset (_root_.Set α),
        (F : _root_.Set (_root_.Set α)) ⊆ ℬ → F.Nonempty → F.card ≤ r → (⋂ B ∈ F, B).Nonempty :=
  Iff.rfl

/-- A family $\mathcal{B} \subseteq \mathcal{P}(\alpha)$ is *centered* (has the finite intersection
property) if every nonempty finite subfamily has nonempty intersection. -/
@[expose]
def IsCentered (ℬ : _root_.Set (_root_.Set α)) : Prop :=
  ∀ F : Finset (_root_.Set α),
    (F : _root_.Set (_root_.Set α)) ⊆ ℬ → F.Nonempty → (⋂ B ∈ F, B).Nonempty

/-- Definitional unfolding of `PaperLib.Set.IsCentered`. -/
lemma isCentered_def (ℬ : _root_.Set (_root_.Set α)) :
    IsCentered ℬ =
      (∀ F : Finset (_root_.Set α),
        (F : _root_.Set (_root_.Set α)) ⊆ ℬ → F.Nonempty → (⋂ B ∈ F, B).Nonempty) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Set.IsCentered`. -/
@[grind =]
lemma isCentered_iff {ℬ : _root_.Set (_root_.Set α)} :
    IsCentered ℬ ↔
      ∀ F : Finset (_root_.Set α),
        (F : _root_.Set (_root_.Set α)) ⊆ ℬ → F.Nonempty → (⋂ B ∈ F, B).Nonempty :=
  Iff.rfl

/-- Downward monotonicity of `PaperLib.Set.IsRLinked` in the parameter $r$. -/
lemma IsRLinked.mono_nat {r s : ℕ} {ℬ : _root_.Set (_root_.Set α)} (hrs : r ≤ s)
    (hℬ : IsRLinked s ℬ) : IsRLinked r ℬ :=
  fun F hF hne hcard ↦ hℬ F hF hne (hcard.trans hrs)

/-- Downward monotonicity of `PaperLib.Set.IsRLinked` under subfamily inclusion. -/
lemma IsRLinked.mono {r : ℕ} {ℬ₁ ℬ₂ : _root_.Set (_root_.Set α)} (hℬ₂ : IsRLinked r ℬ₂)
    (hsub : ℬ₁ ⊆ ℬ₂) : IsRLinked r ℬ₁ :=
  fun F hF hne hcard ↦ hℬ₂ F (hF.trans hsub) hne hcard

/-- Downward monotonicity of `PaperLib.Set.IsLinked` under subfamily inclusion. -/
lemma IsLinked.mono {ℬ₁ ℬ₂ : _root_.Set (_root_.Set α)} (hℬ₂ : IsLinked ℬ₂) (hsub : ℬ₁ ⊆ ℬ₂) :
    IsLinked ℬ₁ :=
  fun A hA B hB ↦ hℬ₂ A (hsub hA) B (hsub hB)

/-- Downward monotonicity of `PaperLib.Set.IsCentered` under subfamily inclusion. -/
lemma IsCentered.mono {ℬ₁ ℬ₂ : _root_.Set (_root_.Set α)} (hℬ₂ : IsCentered ℬ₂) (hsub : ℬ₁ ⊆ ℬ₂) :
    IsCentered ℬ₁ :=
  fun F hF hne ↦ hℬ₂ F (hF.trans hsub) hne

/-- A family $\mathcal{B} \subseteq \mathcal{P}(\alpha)$ is $2$-linked if and only if it is
linked. -/
theorem isRLinked_two_iff_isLinked {ℬ : _root_.Set (_root_.Set α)} :
    IsRLinked 2 ℬ ↔ IsLinked ℬ := by
  classical
  refine ⟨fun h A hA B hB ↦ ?_, fun h F hF hne hcard ↦ ?_⟩
  · have hsub : (({A, B} : Finset (_root_.Set α)) : _root_.Set (_root_.Set α)) ⊆ ℬ := by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    have hne : ({A, B} : Finset (_root_.Set α)).Nonempty := ⟨A, Finset.mem_insert_self A _⟩
    have hc : ({A, B} : Finset (_root_.Set α)).card ≤ 2 :=
      (Finset.card_insert_le A {B}).trans (by simp)
    simpa [inter_comm] using h {A, B} hsub hne hc
  · have h12 : F.card = 1 ∨ F.card = 2 := by
      have hpos : 0 < F.card := Finset.card_pos.mpr hne
      omega
    rcases h12 with h1 | h2
    · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp h1
      simpa using h A (hF (Finset.mem_singleton_self A)) A (hF (Finset.mem_singleton_self A))
    · obtain ⟨A, B, -, rfl⟩ := Finset.card_eq_two.mp h2
      have hA : A ∈ ℬ := hF (Finset.mem_insert_self A {B})
      have hB : B ∈ ℬ := hF (Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
      simpa using h A hA B hB

/-- Every centered family is $r$-linked for every $r \in \mathbb{N}$. -/
lemma IsCentered.isRLinked {ℬ : _root_.Set (_root_.Set α)} (hℬ : IsCentered ℬ) (r : ℕ) :
    IsRLinked r ℬ :=
  fun F hF hne _ ↦ hℬ F hF hne

/-- Every centered family is linked. -/
lemma IsCentered.isLinked {ℬ : _root_.Set (_root_.Set α)} (hℬ : IsCentered ℬ) : IsLinked ℬ :=
  isRLinked_two_iff_isLinked.mp (hℬ.isRLinked 2)

/-- Every $r$-linked family with $r \ge 2$ is linked. -/
lemma IsRLinked.isLinked {r : ℕ} (hr : 2 ≤ r) {ℬ : _root_.Set (_root_.Set α)}
    (hℬ : IsRLinked r ℬ) : IsLinked ℬ :=
  isRLinked_two_iff_isLinked.mp (hℬ.mono_nat hr)

/-- Every member of a linked family is nonempty. -/
lemma IsLinked.nonempty_of_mem {ℬ : _root_.Set (_root_.Set α)} (hℬ : IsLinked ℬ)
    {A : _root_.Set α} (hA : A ∈ ℬ) : A.Nonempty := by
  simpa using hℬ A hA A hA

private lemma exists_min_mem_of_isChain {ℬ : _root_.Set (_root_.Set α)}
    (hchain : IsChain (· ⊆ ·) ℬ) {F : Finset (_root_.Set α)}
    (hF : (F : _root_.Set (_root_.Set α)) ⊆ ℬ) (hFne : F.Nonempty) :
    ∃ M ∈ F, ∀ Y ∈ F, M ⊆ Y := by
  classical
  induction F using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hFne)
  | insert A G _ ih =>
    by_cases hG : G.Nonempty
    · obtain ⟨M, hMG, hMmin⟩ := ih (fun Y hY ↦ hF (Finset.mem_insert_of_mem hY)) hG
      have hAℬ : A ∈ ℬ := hF (Finset.mem_insert_self A G)
      have hMℬ : M ∈ ℬ := hF (Finset.mem_insert_of_mem hMG)
      by_cases hEq : A = M
      · refine ⟨A, Finset.mem_insert_self A G, fun Y hY ↦ ?_⟩
        rcases Finset.mem_insert.mp hY with rfl | hYG
        · exact Subset.rfl
        · exact hEq ▸ hMmin Y hYG
      · rcases hchain hAℬ hMℬ hEq with hAM | hMA
        · refine ⟨A, Finset.mem_insert_self A G, fun Y hY ↦ ?_⟩
          rcases Finset.mem_insert.mp hY with rfl | hYG
          · exact Subset.rfl
          · exact hAM.trans (hMmin Y hYG)
        · refine ⟨M, Finset.mem_insert_of_mem hMG, fun Y hY ↦ ?_⟩
          rcases Finset.mem_insert.mp hY with rfl | hYG
          · exact hMA
          · exact hMmin Y hYG
    · rw [Finset.not_nonempty_iff_eq_empty.mp hG]
      exact ⟨A, Finset.mem_insert_self A ∅, fun Y hY ↦ by rw [Finset.mem_singleton.mp hY]⟩

/-- Any inclusion chain of nonempty sets is centered. -/
theorem isCentered_of_isChain_of_nonempty {ℬ : _root_.Set (_root_.Set α)}
    (hchain : IsChain (· ⊆ ·) ℬ) (hne : ∀ B ∈ ℬ, B.Nonempty) : IsCentered ℬ := by
  intro F hF hFne
  obtain ⟨M, hMF, hMsub⟩ := exists_min_mem_of_isChain hchain hF hFne
  refine (hne M (hF hMF)).mono fun x hx ↦
    _root_.Set.mem_iInter₂.mpr fun Y hYF ↦ hMsub Y hYF hx

/-- Direct image under any map $f : \alpha \to \beta$ preserves `PaperLib.Set.IsLinked`. -/
lemma IsLinked.image {ℬ : _root_.Set (_root_.Set α)} (hℬ : IsLinked ℬ) (f : α → β) :
    IsLinked ((image f) '' ℬ) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  obtain ⟨x, hxA, hxB⟩ := hℬ A hA B hB
  exact ⟨f x, mem_image_of_mem f hxA, mem_image_of_mem f hxB⟩

/-- Direct image under any map $f : \alpha \to \beta$ preserves `PaperLib.Set.IsRLinked`. -/
lemma IsRLinked.image {r : ℕ} {ℬ : _root_.Set (_root_.Set α)} (hℬ : IsRLinked r ℬ) (f : α → β) :
    IsRLinked r ((image f) '' ℬ) := by
  classical
  intro F hF hFne hcard
  have hex : ∀ U : F, ∃ A ∈ ℬ, f '' A = U.val := fun U ↦ hF U.property
  choose g hgℬ hgf using hex
  let G : Finset (_root_.Set α) := F.attach.image g
  have hGsub : (G : _root_.Set (_root_.Set α)) ⊆ ℬ := by
    intro A hA
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨U, -, rfl⟩
    exact hgℬ U
  have hGne : G.Nonempty := by
    rcases hFne with ⟨U, hU⟩
    exact ⟨g ⟨U, hU⟩, Finset.mem_image_of_mem g (Finset.mem_attach F ⟨U, hU⟩)⟩
  obtain ⟨x, hx⟩ := hℬ G hGsub hGne (Finset.card_image_le.trans (by simpa using hcard))
  refine ⟨f x, mem_iInter₂.mpr fun U hU ↦ ?_⟩
  have hUeq : f '' g ⟨U, hU⟩ = U := hgf ⟨U, hU⟩
  rw [← hUeq]
  exact mem_image_of_mem f (mem_iInter₂.mp hx (g ⟨U, hU⟩)
    (Finset.mem_image_of_mem g (Finset.mem_attach F ⟨U, hU⟩)))

/-- Direct image under any map $f : \alpha \to \beta$ preserves `PaperLib.Set.IsCentered`. -/
lemma IsCentered.image {ℬ : _root_.Set (_root_.Set α)} (hℬ : IsCentered ℬ) (f : α → β) :
    IsCentered ((image f) '' ℬ) := by
  classical
  intro F hF hFne
  have hex : ∀ U : F, ∃ A ∈ ℬ, f '' A = U.val := fun U ↦ hF U.property
  choose g hgℬ hgf using hex
  let G : Finset (_root_.Set α) := F.attach.image g
  have hGsub : (G : _root_.Set (_root_.Set α)) ⊆ ℬ := by
    intro A hA
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hA) with ⟨U, -, rfl⟩
    exact hgℬ U
  have hGne : G.Nonempty := by
    rcases hFne with ⟨U, hU⟩
    exact ⟨g ⟨U, hU⟩, Finset.mem_image_of_mem g (Finset.mem_attach F ⟨U, hU⟩)⟩
  obtain ⟨x, hx⟩ := hℬ G hGsub hGne
  refine ⟨f x, mem_iInter₂.mpr fun U hU ↦ ?_⟩
  have hUeq : f '' g ⟨U, hU⟩ = U := hgf ⟨U, hU⟩
  rw [← hUeq]
  exact mem_image_of_mem f (mem_iInter₂.mp hx (g ⟨U, hU⟩)
    (Finset.mem_image_of_mem g (Finset.mem_attach F ⟨U, hU⟩)))

end FamilyIntersectionProperties

end Set

namespace Filter

section BasesCoinitialFree

variable {α β : Type*}

/-- A family $\mathcal{B} \subseteq \mathcal{P}(\alpha)$ is a *base under inclusion* for a filter
$F$ on $\alpha$ if $\mathcal{B} \subseteq F$ and every member of $F$ contains a member of
$\mathcal{B}$. -/
@[expose]
def IsBaseFor (F : _root_.Filter α) (ℬ : _root_.Set (_root_.Set α)) : Prop :=
  ℬ ⊆ F.sets ∧ ∀ A ∈ F, ∃ B ∈ ℬ, B ⊆ A

/-- Definitional unfolding of `PaperLib.Filter.IsBaseFor`. -/
lemma isBaseFor_def (F : _root_.Filter α) (ℬ : _root_.Set (_root_.Set α)) :
    IsBaseFor F ℬ = (ℬ ⊆ F.sets ∧ ∀ A ∈ F, ∃ B ∈ ℬ, B ⊆ A) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Filter.IsBaseFor`. -/
@[grind =]
lemma isBaseFor_iff {F : _root_.Filter α} {ℬ : _root_.Set (_root_.Set α)} :
    IsBaseFor F ℬ ↔ ℬ ⊆ F.sets ∧ ∀ A ∈ F, ∃ B ∈ ℬ, B ⊆ A :=
  Iff.rfl

/-- The underlying set family `F.sets` is a base for `F`. -/
lemma isBaseFor_sets (F : _root_.Filter α) : IsBaseFor F F.sets :=
  ⟨Subset.rfl, fun A hA ↦ ⟨A, hA, Subset.rfl⟩⟩

/-- Every base for a filter `F` is nonempty. -/
lemma IsBaseFor.nonempty {F : _root_.Filter α} {ℬ : _root_.Set (_root_.Set α)}
    (hℬ : IsBaseFor F ℬ) : ℬ.Nonempty :=
  let ⟨B, hB, _⟩ := hℬ.2 _root_.Set.univ _root_.Filter.univ_mem
  ⟨B, hB⟩

/-- Every member of a base for a proper filter `F` is nonempty. -/
lemma IsBaseFor.nonempty_of_neBot {F : _root_.Filter α} [F.NeBot]
    {ℬ : _root_.Set (_root_.Set α)} (hℬ : IsBaseFor F ℬ) {B : _root_.Set α} (hB : B ∈ ℬ) :
    B.Nonempty :=
  _root_.Filter.nonempty_of_mem (hℬ.1 hB)

/-- A base `ℬ` for `F` generates `F`. -/
lemma IsBaseFor.filter_generate_eq {F : _root_.Filter α} {ℬ : _root_.Set (_root_.Set α)}
    (hℬ : IsBaseFor F ℬ) : _root_.Filter.generate ℬ = F := by
  refine le_antisymm ?_ (_root_.Filter.le_generate_iff.mpr hℬ.1)
  intro A hAF
  obtain ⟨B, hBℬ, hBA⟩ := hℬ.2 A hAF
  exact _root_.Filter.mem_of_superset (_root_.Filter.mem_generate_of_mem hBℬ) hBA

/-- Direct image `{f '' B | B ∈ ℬ}` of a base `ℬ` for `F` is a base for `Filter.map f F`. -/
theorem IsBaseFor.image_of_map {F : _root_.Filter α} {ℬ : _root_.Set (_root_.Set α)}
    (hℬ : IsBaseFor F ℬ) (f : α → β) :
    IsBaseFor (_root_.Filter.map f F) ((_root_.Set.image f) '' ℬ) := by
  refine ⟨?_, fun A hA ↦ ?_⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact _root_.Filter.image_mem_map (hℬ.1 hB)
  · obtain ⟨B, hB, hBA⟩ := hℬ.2 (f ⁻¹' A) hA
    exact ⟨f '' B, ⟨B, hB, rfl⟩, _root_.Set.image_subset_iff.mpr hBA⟩

/-- Intersecting a base `ℬ` for `F` with a set `a` yields a base for `F ⊓ Filter.principal a`. -/
theorem IsBaseFor.inter_of_inf_principal {F : _root_.Filter α} {ℬ : _root_.Set (_root_.Set α)}
    (hℬ : IsBaseFor F ℬ) (a : _root_.Set α) :
    IsBaseFor (F ⊓ _root_.Filter.principal a) ((fun B ↦ B ∩ a) '' ℬ) := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact _root_.Filter.inter_mem (_root_.Filter.mem_inf_of_left (hℬ.1 hB))
      (_root_.Filter.mem_inf_of_right (_root_.Filter.mem_principal_self a))
  · obtain ⟨t₁, ht₁, t₂, ht₂, hsub⟩ := _root_.Filter.mem_inf_iff_superset.mp hs
    obtain ⟨B, hB, hBt₁⟩ := hℬ.2 t₁ ht₁
    refine ⟨B ∩ a, ⟨B, hB, rfl⟩, fun x ⟨hxB, hxa⟩ ↦ hsub ⟨hBt₁ hxB, ?_⟩⟩
    exact (_root_.Filter.mem_principal.mp ht₂) hxa

/-- A family $\mathcal{B} \subseteq \mathcal{P}(\alpha)$ is *coinitial* in a filter $F$ if every
member of $\mathcal{B}$ is nonempty and every member of $F$ contains a member of $\mathcal{B}$. -/
@[expose]
def IsCoinitial (F : _root_.Filter α) (ℬ : _root_.Set (_root_.Set α)) : Prop :=
  (∀ B ∈ ℬ, B.Nonempty) ∧ ∀ A ∈ F, ∃ B ∈ ℬ, B ⊆ A

/-- Definitional unfolding of `PaperLib.Filter.IsCoinitial`. -/
lemma isCoinitial_def (F : _root_.Filter α) (ℬ : _root_.Set (_root_.Set α)) :
    IsCoinitial F ℬ = ((∀ B ∈ ℬ, B.Nonempty) ∧ ∀ A ∈ F, ∃ B ∈ ℬ, B ⊆ A) :=
  rfl

/-- Logical equivalence unfolding `PaperLib.Filter.IsCoinitial`. -/
@[grind =]
lemma isCoinitial_iff {F : _root_.Filter α} {ℬ : _root_.Set (_root_.Set α)} :
    IsCoinitial F ℬ ↔ (∀ B ∈ ℬ, B.Nonempty) ∧ ∀ A ∈ F, ∃ B ∈ ℬ, B ⊆ A :=
  Iff.rfl

/-- Every base for a proper filter `F` is coinitial in `F`. -/
lemma IsBaseFor.isCoinitial {F : _root_.Filter α} [F.NeBot]
    {ℬ : _root_.Set (_root_.Set α)} (hℬ : IsBaseFor F ℬ) : IsCoinitial F ℬ :=
  ⟨fun _ hB ↦ hℬ.nonempty_of_neBot hB, hℬ.2⟩

/-- Every coinitial family in a filter `F` is nonempty. -/
lemma IsCoinitial.nonempty {F : _root_.Filter α} {ℬ : _root_.Set (_root_.Set α)}
    (hℬ : IsCoinitial F ℬ) : ℬ.Nonempty :=
  let ⟨B, hB, _⟩ := hℬ.2 _root_.Set.univ _root_.Filter.univ_mem
  ⟨B, hB⟩

/-- Every member of a linked coinitial family in `F` is `F`-positive. -/
lemma IsCoinitial.isPositiveSet_of_isLinked {F : _root_.Filter α} {ℬ : _root_.Set (_root_.Set α)}
    (hℬ : IsCoinitial F ℬ) (hlink : Set.IsLinked ℬ) {B : _root_.Set α} (hB : B ∈ ℬ) :
    F.IsPositiveSet B := by
  rw [_root_.Filter.isPositiveSet_iff]
  intro hBc
  obtain ⟨B', hB', hsub⟩ := hℬ.2 Bᶜ hBc
  obtain ⟨x, hxB, hxB'⟩ := hlink B hB B' hB'
  exact hsub hxB' hxB

end BasesCoinitialFree

end Filter

/-- A linked family coinitial in an ultrafilter `U` is a base for `U`. -/
theorem Ultrafilter.isBaseFor_of_isCoinitial_of_isLinked {α : Type*} {U : _root_.Ultrafilter α}
    {ℬ : _root_.Set (_root_.Set α)} (hℬ : Filter.IsCoinitial (U : _root_.Filter α) ℬ)
    (hlink : Set.IsLinked ℬ) : Filter.IsBaseFor (U : _root_.Filter α) ℬ :=
  ⟨fun B hB ↦ (_root_.Ultrafilter.isPositiveSet_coe_iff U B).mp
    (Filter.IsCoinitial.isPositiveSet_of_isLinked hℬ hlink hB), hℬ.2⟩

namespace Filter

section BasesCoinitialFree

variable {α β : Type*}

/-- Closing a nonempty centered family `ℬ` under nonempty finite intersections yields a base
for `Filter.generate ℬ` of cardinality at most `max ℵ₀ #ℬ`, and `Filter.generate ℬ` is proper. -/
theorem exists_isBaseFor_generate_of_isCentered {α : Type u} {ℬ : _root_.Set (_root_.Set α)}
    (hne : ℬ.Nonempty) (hcent : Set.IsCentered ℬ) :
    (_root_.Filter.generate ℬ).NeBot ∧
      ∃ 𝒞 : _root_.Set (_root_.Set α),
        IsBaseFor (_root_.Filter.generate ℬ) 𝒞 ∧ #𝒞 ≤ max Cardinal.aleph0 #ℬ := by
  classical
  let 𝒞 : _root_.Set (_root_.Set α) :=
    (fun F : Finset ↥ℬ ↦ ⋂ B ∈ F, B.val) '' {F : Finset ↥ℬ | F.Nonempty}
  have h𝒞_base : IsBaseFor (_root_.Filter.generate ℬ) 𝒞 := by
    refine ⟨?_, fun s hs ↦ ?_⟩
    · rintro _ ⟨F, -, rfl⟩
      exact (_root_.Filter.biInter_finset_mem F).mpr
        fun B _ ↦ _root_.Filter.mem_generate_of_mem B.property
    · rw [_root_.Filter.mem_generate_iff] at hs
      rcases hs with ⟨t, htℬ, htfin, hts⟩
      by_cases htne : t.Nonempty
      · let F : Finset ↥ℬ :=
          htfin.toFinset.attach.image fun x ↦ ⟨x.val, htℬ (htfin.mem_toFinset.mp x.property)⟩
        have hFne : F.Nonempty := by
          obtain ⟨B, hBt⟩ := htne
          exact ⟨⟨B, htℬ hBt⟩,
            Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨B, htfin.mem_toFinset.mpr hBt⟩)⟩
        refine ⟨⋂ B ∈ F, B.val, ⟨F, hFne, rfl⟩, fun x hx ↦ hts fun B hBt ↦ ?_⟩
        refine _root_.Set.mem_iInter₂.mp hx ⟨B, htℬ hBt⟩ ?_
        exact Finset.mem_image.mpr
          ⟨⟨B, htfin.mem_toFinset.mpr hBt⟩, Finset.mem_attach _ _, rfl⟩
      · obtain ⟨B₀, hB₀⟩ := hne
        let F : Finset ↥ℬ := {⟨B₀, hB₀⟩}
        refine ⟨⋂ B ∈ F, B.val, ⟨F, Finset.singleton_nonempty _, rfl⟩,
          fun x _ ↦ hts fun B hBt ↦ ?_⟩
        exact False.elim (htne ⟨B, hBt⟩)
  have hnebot : (_root_.Filter.generate ℬ).NeBot := by
    rw [_root_.Filter.neBot_iff]
    intro hbot
    obtain ⟨C, ⟨F, hFne, rfl⟩, hCempty⟩ :=
      h𝒞_base.2 ∅ (_root_.Filter.empty_mem_iff_bot.mpr hbot)
    let G : Finset (_root_.Set α) := F.image Subtype.val
    have hGsub : (G : _root_.Set (_root_.Set α)) ⊆ ℬ := by
      rintro B hB
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hB) with ⟨⟨B, hBℬ⟩, -, rfl⟩
      exact hBℬ
    have hGne : G.Nonempty := hFne.image _
    obtain ⟨x, hx⟩ := hcent G hGsub hGne
    have hxC : x ∈ ⋂ B ∈ F, B.val := _root_.Set.mem_iInter₂.mpr fun B hBF ↦
      _root_.Set.mem_iInter₂.mp hx B.val (Finset.mem_image_of_mem Subtype.val hBF)
    exact hCempty hxC
  have h𝒞_card : #𝒞 ≤ max Cardinal.aleph0 #ℬ := by
    refine mk_image_le.trans ((mk_subtype_le _).trans ?_)
    rcases finite_or_infinite ↥ℬ with hfin | hinf
    · have : Fintype ↥ℬ := @Fintype.ofFinite ↥ℬ hfin
      exact (mk_lt_aleph0 (Finset ↥ℬ)).le.trans (le_max_left _ _)
    · rw [Cardinal.mk_finset_of_infinite]
      exact le_max_right _ _
  exact ⟨hnebot, 𝒞, h𝒞_base, h𝒞_card⟩

/-- A filter $F$ is free if and only if it is proper and has empty kernel
$\bigcap F = \emptyset$. -/
theorem isFree_iff_ker_eq_empty {F : _root_.Filter α} : F.IsFree ↔ F.NeBot ∧ F.ker = ∅ := by
  refine and_congr_right fun _ ↦ ?_
  rw [_root_.Filter.le_cofinite_iff_compl_singleton_mem, _root_.Filter.ker_def,
    _root_.Set.eq_empty_iff_forall_notMem]
  simp only [_root_.Set.mem_iInter, not_forall]
  refine ⟨fun h x ↦ ⟨{x}ᶜ, h x, fun hx ↦ hx rfl⟩, fun h x ↦ ?_⟩
  obtain ⟨A, hAF, hxA⟩ := h x
  exact _root_.Filter.mem_of_superset hAF fun y hy heq ↦ hxA (heq ▸ hy)

/-- Every member of a free filter is infinite. -/
theorem IsFree.infinite_of_mem {F : _root_.Filter α} (hF : F.IsFree) {A : _root_.Set α}
    (hA : A ∈ F) : A.Infinite := by
  have : F.NeBot := hF.1
  intro hfin
  have hAc : Aᶜ ∈ F := hF.2 (_root_.Filter.mem_cofinite.mpr (by simpa using hfin))
  exact _root_.Filter.empty_notMem F
    (_root_.Set.inter_compl_self A ▸ _root_.Filter.inter_mem hA hAc)

end BasesCoinitialFree

end Filter

/-- Coercion compatibility between `Filter.IsFree` and `Ultrafilter.IsFree`. -/
theorem Ultrafilter.isFree_coe_iff {α : Type*} {U : _root_.Ultrafilter α} :
    (U : _root_.Filter α).IsFree ↔ U.IsFree := by
  simp [_root_.Filter.isFree_iff, _root_.Ultrafilter.isFree_iff, U.neBot]

namespace Filter

section BasesCoinitialFree

/-- The binary disjoint sum `Filter.map Sum.inl F₀ ⊔ Filter.map Sum.inr F₁` of two free filters
is free. -/
theorem isFree_sum {S₀ S₁ : Type*} {F₀ : _root_.Filter S₀} {F₁ : _root_.Filter S₁}
    (h₀ : F₀.IsFree) (h₁ : F₁.IsFree) :
    (_root_.Filter.map Sum.inl F₀ ⊔ _root_.Filter.map Sum.inr F₁).IsFree := by
  have : F₀.NeBot := h₀.1
  have : F₁.NeBot := h₁.1
  refine ⟨?_, ?_⟩
  · rw [_root_.Filter.sup_neBot]
    exact Or.inl _root_.Filter.map_neBot
  · intro s hs
    rw [_root_.Filter.mem_cofinite] at hs
    refine _root_.Filter.mem_sup.mpr ⟨?_, ?_⟩
    · exact h₀.2 (_root_.Filter.mem_cofinite.mpr (hs.preimage Sum.inl_injective.injOn))
    · exact h₁.2 (_root_.Filter.mem_cofinite.mpr (hs.preimage Sum.inr_injective.injOn))

/-- The disjoint sum `⨆ i : ι, Filter.map (Sigma.mk i) (F i)` of a nonempty family of free
filters is free. -/
theorem isFree_iSup_map_sigmaMk {ι : Type*} [Nonempty ι] {S : ι → Type*}
    {F : ∀ i, _root_.Filter (S i)} (hF : ∀ i, (F i).IsFree) :
    (⨆ i : ι, _root_.Filter.map (Sigma.mk i) (F i)).IsFree := by
  classical
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hi₀ : (F i₀).NeBot := (hF i₀).1
  refine ⟨?_, ?_⟩
  · refine _root_.Filter.neBot_iff.mpr fun hbot ↦ ?_
    have hle : _root_.Filter.map (Sigma.mk i₀) (F i₀) ≤
        ⨆ i, _root_.Filter.map (Sigma.mk i) (F i) :=
      le_iSup (fun i ↦ _root_.Filter.map (Sigma.mk i) (F i)) i₀
    rw [hbot] at hle
    exact (@_root_.Filter.map_neBot _ _ (F i₀) (Sigma.mk i₀) hi₀).ne (le_bot_iff.mp hle)
  · intro s hs
    rw [_root_.Filter.mem_cofinite] at hs
    rw [_root_.Filter.mem_iSup]
    intro i
    exact (hF i).2 (_root_.Filter.mem_cofinite.mpr (hs.preimage (sigma_mk_injective.injOn)))

end BasesCoinitialFree

section FilterCharacter

/-- The *character* $\chi(F)$ of a filter $F$ on $\alpha$: the least infinite cardinality of a
base for $F$ under actual inclusion. -/
@[expose]
noncomputable def character {α : Type u} (F : _root_.Filter α) : Cardinal.{u} :=
  sInf {max Cardinal.aleph0 #ℬ | (ℬ : _root_.Set (_root_.Set α)) (_ : IsBaseFor F ℬ)}

/-- Definitional unfolding of `PaperLib.Filter.character`. -/
lemma character_def {α : Type u} (F : _root_.Filter α) :
    character F =
      sInf {max Cardinal.aleph0 #ℬ | (ℬ : _root_.Set (_root_.Set α)) (_ : IsBaseFor F ℬ)} :=
  rfl

end FilterCharacter

end Filter

/-- The *character* $\chi(U)$ of an ultrafilter $U$ on $\alpha$. -/
@[expose]
noncomputable def Ultrafilter.character {α : Type u} (U : _root_.Ultrafilter α) :
    Cardinal.{u} :=
  Filter.character (U : _root_.Filter α)

/-- Definitional unfolding of `PaperLib.Ultrafilter.character`. -/
lemma Ultrafilter.character_def {α : Type u} (U : _root_.Ultrafilter α) :
    Ultrafilter.character U = Filter.character (U : _root_.Filter α) :=
  rfl

@[simp]
lemma Ultrafilter.character_coe {α : Type u} (U : _root_.Ultrafilter α) :
    Filter.character (U : _root_.Filter α) = Ultrafilter.character U :=
  rfl

namespace Filter

section FilterCharacter

/-- Every set of cardinals of filter bases is bounded below. -/
lemma bddBelow_character_set {α : Type u} (F : _root_.Filter α) :
    BddBelow {max Cardinal.aleph0 #ℬ | (ℬ : _root_.Set (_root_.Set α)) (_ : IsBaseFor F ℬ)} :=
  OrderBot.bddBelow _

/-- The set of cardinals of filter bases of $F$ is nonempty, witnessed by `F.sets`. -/
lemma nonempty_character_set {α : Type u} (F : _root_.Filter α) :
    {max Cardinal.aleph0 #ℬ | (ℬ : _root_.Set (_root_.Set α)) (_ : IsBaseFor F ℬ)}.Nonempty :=
  ⟨_, F.sets, isBaseFor_sets F, rfl⟩

/-- Every filter character is at least $\aleph_0$. -/
lemma aleph0_le_character {α : Type u} (F : _root_.Filter α) : Cardinal.aleph0 ≤ character F :=
  le_csInf (nonempty_character_set F) fun _ ⟨_, _, h⟩ ↦ h ▸ le_max_left _ _

/-- Any base $\mathcal{B}$ for $F$ bounds $\chi(F)$ above by $\max(\aleph_0, \#\mathcal{B})$. -/
lemma character_le_max_aleph0_of_isBaseFor {α : Type u} {F : _root_.Filter α}
    {ℬ : _root_.Set (_root_.Set α)} (hℬ : IsBaseFor F ℬ) :
    character F ≤ max Cardinal.aleph0 #ℬ :=
  csInf_le (bddBelow_character_set F) ⟨ℬ, hℬ, rfl⟩

/-- Any base $\mathcal{B}$ for $F$ of cardinality at most $\kappa \ge \aleph_0$ gives
$\chi(F) \le \kappa$. -/
lemma character_le_of_isBaseFor {α : Type u} {F : _root_.Filter α}
    {ℬ : _root_.Set (_root_.Set α)} (hℬ : IsBaseFor F ℬ) {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hcard : #ℬ ≤ κ) : character F ≤ κ :=
  (character_le_max_aleph0_of_isBaseFor hℬ).trans (max_le hκ hcard)

/-- Existence of a base $\mathcal{B}$ for $F$ achieving $\max(\aleph_0, \#\mathcal{B}) = \chi(F)$.
-/
lemma exists_isBaseFor_character {α : Type u} (F : _root_.Filter α) :
    ∃ ℬ : _root_.Set (_root_.Set α), IsBaseFor F ℬ ∧ max Cardinal.aleph0 #ℬ = character F := by
  obtain ⟨ℬ, hℬ, hcard⟩ := csInf_mem (nonempty_character_set F)
  exact ⟨ℬ, hℬ, hcard⟩

/-- Existence of a base $\mathcal{B}$ for $F$ of cardinality at most $\chi(F)$. -/
lemma exists_isBaseFor_card_le_character {α : Type u} (F : _root_.Filter α) :
    ∃ ℬ : _root_.Set (_root_.Set α), IsBaseFor F ℬ ∧ #ℬ ≤ character F :=
  let ⟨ℬ, hℬ, hcard⟩ := exists_isBaseFor_character F
  ⟨ℬ, hℬ, (le_max_right _ _).trans_eq hcard⟩

/-- Pushforward monotonicity: $\chi(f_*(F)) \le \chi(F)$. -/
theorem character_map_le {α β : Type u} (F : _root_.Filter α) (f : α → β) :
    character (_root_.Filter.map f F) ≤ character F := by
  obtain ⟨ℬ, hℬ, hcard⟩ := exists_isBaseFor_character F
  rw [← hcard]
  exact (character_le_max_aleph0_of_isBaseFor (hℬ.image_of_map f)).trans
    (max_le_max_left _ mk_image_le)

/-- Positive-set restriction monotonicity: $\chi(F_a) \le \chi(F)$. -/
theorem character_inf_principal_le {α : Type u} (F : _root_.Filter α) (a : _root_.Set α) :
    character (F ⊓ _root_.Filter.principal a) ≤ character F := by
  obtain ⟨ℬ, hℬ, hcard⟩ := exists_isBaseFor_character F
  rw [← hcard]
  exact (character_le_max_aleph0_of_isBaseFor (hℬ.inter_of_inf_principal a)).trans
    (max_le_max_left _ mk_image_le)

/-- General upper bound: $\chi(F) \le \max(\aleph_0, 2^{\#\alpha})$. -/
theorem character_le_max_aleph0_two_pow_mk {α : Type u} (F : _root_.Filter α) :
    character F ≤ max Cardinal.aleph0 (2 ^ #α) :=
  (character_le_max_aleph0_of_isBaseFor (isBaseFor_sets F)).trans
    (max_le_max_left _ ((Cardinal.mk_set_le F.sets).trans_eq Cardinal.mk_set))

/-- Power-set upper bound on infinite carriers: $\chi(F) \le 2^{\#\alpha}$. -/
theorem character_le_two_pow_mk {α : Type u} [Infinite α] (F : _root_.Filter α) :
    character F ≤ 2 ^ #α := by
  refine (character_le_max_aleph0_two_pow_mk F).trans (max_le ?_ le_rfl)
  exact (Cardinal.aleph0_lt_continuum).le.trans
    (Cardinal.two_power_aleph0 ▸ Cardinal.power_le_power_left two_ne_zero (Cardinal.aleph0_le_mk α))

/-- Bijection invariance of filter character: $\chi(e_*(F)) = \chi(F)$. -/
theorem character_congr_of_equiv {α β : Type u} (e : α ≃ β) (F : _root_.Filter α) :
    character (_root_.Filter.map e F) = character F := by
  refine le_antisymm (character_map_le F e) ?_
  have hcomp : _root_.Filter.map e.symm (_root_.Filter.map e F) = F := by
    rw [_root_.Filter.map_map]
    simp
  conv_lhs => rw [← hcomp]
  exact character_map_le (_root_.Filter.map e F) e.symm

end FilterCharacter

section FiniteSelectionLemma

/-- **Finite Selection Lemma for Filter Pushforwards**: let $F$ be a proper filter on $S$,
$U$ an ultrafilter on $T$, and $f_0, \dots, f_{r-1} : S \to T$ ($r < \omega$) such that
$\bigcup_{i < r} f_i^{-1}(A) \in F$ for every $A \in U$. Then there exist an $F$-positive set
$a \subseteq S$ and $i < r$ such that $(f_i)_*(F_a) = U$. (In particular, $1 \le r$ holds
automatically from `F.NeBot` and the covering hypothesis.) -/
theorem exists_isPositiveSet_map_inf_principal_eq_of_biUnion_mem {S T : Type*}
    (F : _root_.Filter S) [F.NeBot] (U : _root_.Ultrafilter T) {r : ℕ} (f : Fin r → S → T)
    (hcov : ∀ A ∈ U, (⋃ i : Fin r, f i ⁻¹' A) ∈ F) :
    ∃ (a : _root_.Set S) (i : Fin r), F.IsPositiveSet a ∧
      _root_.Filter.map (f i) (F ⊓ _root_.Filter.principal a) = U := by
  classical
  let Good : Finset (Fin r) → Prop := fun J ↦
    ∃ A : J → _root_.Set T, (∀ j, A j ∈ U) ∧ F.IsPositiveSet ((⋃ j : J, f j.val ⁻¹' A j)ᶜ)
  have hGoodEmpty : Good ∅ := by
    refine ⟨fun j ↦ (Finset.notMem_empty j.val j.property).elim,
      fun j ↦ (Finset.notMem_empty j.val j.property).elim, ?_⟩
    have hEq :
        (⋃ j : (∅ : Finset (Fin r)), f j.val ⁻¹' (Finset.notMem_empty j.val j.property).elim)ᶜ =
          _root_.Set.univ := by
      ext x
      simp
    rw [hEq]
    exact _root_.Filter.IsPositiveSet.of_mem _root_.Filter.univ_mem
  let 𝒥 : Finset (Finset (Fin r)) := Finset.univ.filter Good
  have h𝒥_ne : 𝒥.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGoodEmpty⟩⟩
  obtain ⟨J, hJ𝒥, hJmax⟩ := Finset.exists_max_image 𝒥 Finset.card h𝒥_ne
  obtain ⟨A, hAU, haPos⟩ := (Finset.mem_filter.mp hJ𝒥).2
  let a : _root_.Set S := (⋃ j : J, f j.val ⁻¹' A j)ᶜ
  have hJ_ne_univ : J ≠ Finset.univ := by
    intro hJuniv
    let B : _root_.Set T := ⋂ j : J, A j
    have hBU : B ∈ U := _root_.Filter.iInter_mem.mpr fun j ↦ hAU j
    have hcovB : (⋃ i : Fin r, f i ⁻¹' B) ∈ F := hcov B hBU
    have hdisj : Disjoint a (⋃ i : Fin r, f i ⁻¹' B) := by
      rw [_root_.Set.disjoint_left]
      intro x hxa hxU
      rcases _root_.Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
      have hiJ : i ∈ J := hJuniv.symm ▸ Finset.mem_univ i
      refine hxa (_root_.Set.mem_iUnion.mpr ⟨⟨i, hiJ⟩, ?_⟩)
      exact _root_.Set.mem_iInter.mp hxi ⟨i, hiJ⟩
    obtain ⟨x, hxF, hxa⟩ :=
      _root_.Filter.isPositiveSet_iff_forall_mem_inter_nonempty.mp haPos
        (⋃ i : Fin r, f i ⁻¹' B) hcovB
    exact _root_.Set.disjoint_left.mp hdisj hxa hxF
  obtain ⟨i, hiJ⟩ : ∃ i : Fin r, i ∉ J := by
    by_contra! hAll
    exact hJ_ne_univ (Finset.eq_univ_iff_forall.mpr hAll)
  refine ⟨a, i, haPos, ?_⟩
  have hneBot_Fa : (F ⊓ _root_.Filter.principal a).NeBot :=
    _root_.Filter.isPositiveSet_iff_inf_principal_neBot.mp haPos
  have hneBot_map : (_root_.Filter.map (f i) (F ⊓ _root_.Filter.principal a)).NeBot :=
    @_root_.Filter.map_neBot _ _ (F ⊓ _root_.Filter.principal a) (f i) hneBot_Fa
  refine _root_.Ultrafilter.unique U
    (g := _root_.Filter.map (f i) (F ⊓ _root_.Filter.principal a)) ?_
  intro B hBU
  rw [_root_.Filter.mem_map]
  by_contra hnot
  let J' : Finset (Fin r) := insert i J
  let A' : J' → _root_.Set T := fun j ↦ if hj : j.val = i then B else A ⟨j.val, by
    rcases Finset.mem_insert.mp j.property with hji | hjJ
    · exact absurd hji hj
    · exact hjJ⟩
  have hA'U : ∀ j : J', A' j ∈ U := fun j ↦ by
    dsimp only [A']
    split_ifs with hji
    · exact hBU
    · exact hAU _
  have hPos' : F.IsPositiveSet ((⋃ j : J', f j.val ⁻¹' A' j)ᶜ) := by
    rw [_root_.Filter.isPositiveSet_iff]
    intro hc
    have hsub : a ∩ (⋃ j : J', f j.val ⁻¹' A' j) ⊆ f i ⁻¹' B := by
      intro x ⟨hxa, hxin⟩
      rcases _root_.Set.mem_iUnion.mp hxin with ⟨⟨k, hkJ'⟩, hxk⟩
      dsimp only [A'] at hxk
      split_ifs at hxk with hki
      · subst hki; exact hxk
      · exfalso
        have hkJ : k ∈ J := (Finset.mem_insert.mp hkJ').resolve_left hki
        exact hxa (_root_.Set.mem_iUnion.mpr ⟨⟨k, hkJ⟩, hxk⟩)
    rw [compl_compl] at hc
    refine hnot ?_
    rw [_root_.Filter.mem_inf_principal]
    exact _root_.Filter.mem_of_superset hc fun x hx hx_a ↦ hsub ⟨hx_a, hx⟩
  have hJ'𝒥 : J' ∈ 𝒥 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, A', hA'U, hPos'⟩
  have hle : J'.card ≤ J.card := hJmax J' hJ'𝒥
  rw [Finset.card_insert_of_notMem hiJ] at hle
  omega

/-- Consequent character bound from the finite selection lemma: if
$\bigcup_{i < r} f_i^{-1}(A) \in F$ for every $A \in U$, then $\chi(U) \le \chi(F)$. -/
theorem character_le_of_biUnion_mem {S T : Type u} (F : _root_.Filter S) [F.NeBot]
    (U : _root_.Ultrafilter T) {r : ℕ} (f : Fin r → S → T)
    (hcov : ∀ A ∈ U, (⋃ i : Fin r, f i ⁻¹' A) ∈ F) :
    Ultrafilter.character U ≤ character F := by
  obtain ⟨a, i, -, hEq⟩ :=
    exists_isPositiveSet_map_inf_principal_eq_of_biUnion_mem F U f hcov
  rw [Ultrafilter.character_def, ← hEq]
  exact (character_map_le (F ⊓ _root_.Filter.principal a) (f i)).trans
    (character_inf_principal_le F a)

end FiniteSelectionLemma

end Filter

section Witnesses

/-- Negative witness: the principal filter `pure 0` on $\mathbb{N}$ is not free. -/
theorem Filter.not_isFree_pure_nat : ¬ (pure (0 : ℕ) : _root_.Filter ℕ).IsFree := by
  intro h
  exact (Filter.IsFree.infinite_of_mem h rfl).not_finite (_root_.Set.finite_singleton 0)

/-- The character of `pure (0 : ℕ)` equals $\aleph_0$. -/
theorem Filter.character_pure_nat :
    Filter.character (pure (0 : ℕ) : _root_.Filter ℕ) = Cardinal.aleph0 := by
  refine le_antisymm ?_ (Filter.aleph0_le_character _)
  refine Filter.character_le_of_isBaseFor (ℬ := {({0} : _root_.Set ℕ)}) ⟨?_, ?_⟩ le_rfl (by simp)
  · rintro s rfl; simp
  · intro A hA
    exact ⟨{0}, _root_.Set.mem_singleton _, _root_.Set.singleton_subset_iff.mpr hA⟩

/-- Separation witness on $\mathbb{N}$: the triple `{{0, 1}, {1, 2}, {0, 2}}` is linked
(equivalently $2$-linked) but not $3$-linked. -/
theorem Set.isLinked_and_not_isRLinked_three_nat :
    let ℬ : _root_.Set (_root_.Set ℕ) := {{0, 1}, {1, 2}, {0, 2}}
    Set.IsLinked ℬ ∧ ¬ Set.IsRLinked 3 ℬ := by
  classical
  let A : _root_.Set ℕ := {0, 1}
  let B : _root_.Set ℕ := {1, 2}
  let C : _root_.Set ℕ := {0, 2}
  let ℬ : _root_.Set (_root_.Set ℕ) := {A, B, C}
  refine ⟨?_, fun h3 ↦ ?_⟩
  · intro X hX Y hY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
    · exact ⟨0, _root_.Set.mem_insert 0 {1}, _root_.Set.mem_insert 0 {1}⟩
    · exact ⟨1, _root_.Set.mem_insert_of_mem 0 (_root_.Set.mem_singleton 1),
        _root_.Set.mem_insert 1 {2}⟩
    · exact ⟨0, _root_.Set.mem_insert 0 {1}, _root_.Set.mem_insert 0 {2}⟩
    · exact ⟨1, _root_.Set.mem_insert 1 {2},
        _root_.Set.mem_insert_of_mem 0 (_root_.Set.mem_singleton 1)⟩
    · exact ⟨1, _root_.Set.mem_insert 1 {2}, _root_.Set.mem_insert 1 {2}⟩
    · exact ⟨2, _root_.Set.mem_insert_of_mem 1 (_root_.Set.mem_singleton 2),
        _root_.Set.mem_insert_of_mem 0 (_root_.Set.mem_singleton 2)⟩
    · exact ⟨0, _root_.Set.mem_insert 0 {2}, _root_.Set.mem_insert 0 {1}⟩
    · exact ⟨2, _root_.Set.mem_insert_of_mem 0 (_root_.Set.mem_singleton 2),
        _root_.Set.mem_insert_of_mem 1 (_root_.Set.mem_singleton 2)⟩
    · exact ⟨0, _root_.Set.mem_insert 0 {2}, _root_.Set.mem_insert 0 {2}⟩
  · let F : Finset (_root_.Set ℕ) := {A, B, C}
    have hFsub : (F : _root_.Set (_root_.Set ℕ)) ⊆ ℬ := by
      intro X hX
      simpa [F, ℬ] using hX
    have hFne : F.Nonempty := ⟨A, by simp [F]⟩
    have hFcard : F.card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))
    obtain ⟨x, hx⟩ := h3 F hFsub hFne hFcard
    have hxA : x ∈ A := _root_.Set.mem_iInter₂.mp hx A (by simp [F])
    have hxB : x ∈ B := _root_.Set.mem_iInter₂.mp hx B (by simp [F])
    have hxC : x ∈ C := _root_.Set.mem_iInter₂.mp hx C (by simp [F])
    simp only [A, B, C, _root_.Set.mem_insert_iff, _root_.Set.mem_singleton_iff] at hxA hxB hxC
    omega

/-- Positive witness on $\mathbb{N}$: the singleton family `{n : ℕ | n % 2 = 0}` is centered. -/
theorem Set.isCentered_even_nat :
    Set.IsCentered ({{n : ℕ | n % 2 = 0}} : _root_.Set (_root_.Set ℕ)) := by
  intro F hF _
  refine ⟨0, _root_.Set.mem_iInter₂.mpr fun B hBF ↦ ?_⟩
  rw [_root_.Set.mem_singleton_iff.mp (hF hBF)]
  simp

end Witnesses

end PaperLib
