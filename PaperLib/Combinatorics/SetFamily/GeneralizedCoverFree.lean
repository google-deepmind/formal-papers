module

public import PaperLib.Combinatorics.SetFamily.CoverFree
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum

/-!
# Generalized $(w, r)$-Cover-Free Set Families

This module develops generalized $(w, r)$-cover-free finite set families and the minimal
ground-set cardinality function $t(n, w, r)$:

1. **Generalized $(w, r)$-cover-free families (`Finset.IsGenCoverFree`)**: complete
   `_def`/`_iff`/exact-`r` characterization, monotonicity in $w$ and $r$, subfamily inheritance,
   embedding/equivalence transport, and exact equivalence `IsGenCoverFree 1 r ↔ IsCoverFree r`
   recovering `Finset.IsCoverFree`.
2. **Dual slices (`Finset.memSlice`)**: vertex star slices $\mathcal{F}_x = \{F \in \mathcal{F} :
   x \in F\}$ and incidence double counting.
3. **Minimal cover-free length (`Finset.coverFreeLength`)**: unconditional existence of a
   $(w, r)$-cover-free family of cardinality $n$, canonical `sInf` definition $t(n, w, r)$,
   ground-set bounding, monotonicity in $n$, $r$, and $w$, powerset and complement-pairing lower
   bounds, exact evaluation $t(2, 2, 0) = 2$, and small non-vacuity and separation witnesses.

## Main declarations

- `Finset.IsGenCoverFree`, `Finset.isGenCoverFree_def`, `Finset.isGenCoverFree_iff`,
  `Finset.isGenCoverFree_iff_card_eq`, `Finset.isGenCoverFree_empty_iff`,
  `Finset.isGenCoverFree_empty_of_pos`, `Finset.IsGenCoverFree.subset`,
  `Finset.IsGenCoverFree.mono_right`, `Finset.IsGenCoverFree.mono_left_of_add_le_card`,
  `Finset.isGenCoverFree_one_iff`, `Finset.isGenCoverFree_map_embedding_iff`,
  `Finset.IsGenCoverFree.map_embedding`, `Finset.IsGenCoverFree.image_embedding`,
  `Finset.isGenCoverFree_image_equiv_iff`.
- `Finset.memSlice`, `Finset.memSlice_def`, `Finset.mem_memSlice`, `Finset.memSlice_subset`,
  `Finset.card_memSlice_le`, `Finset.sum_card_memSlice`.
- `Finset.exists_isGenCoverFree_card_eq`, `Finset.coverFreeLength`, `Finset.coverFreeLength_def`,
  `Finset.exists_isGenCoverFree_card_eq_coverFreeLength`, `Finset.coverFreeLength_le_of_exists`,
  `Finset.coverFreeLength_le_fintype_card`, `Finset.coverFreeLength_le_card_ground`,
  `Finset.coverFreeLength_mono_left`, `Finset.coverFreeLength_mono_right`,
  `Finset.coverFreeLength_mono_mid`, `Finset.coverFreeLength_zero_left`,
  `Finset.coverFreeLength_zero_zero`, `Finset.le_two_pow_coverFreeLength`,
  `Finset.one_le_coverFreeLength`, `Finset.two_mul_le_two_pow_coverFreeLength_two_zero`,
  `Finset.coverFreeLength_two_two_zero`, `Finset.exists_isGenCoverFree_fin_four`,
  `Finset.exists_isGenCoverFree_two_one_fin_three`, `Finset.exists_not_isGenCoverFree_fin_four`.

## References

* Lukas Michel, Alex Scott, *Lower bounds for graph reconstruction with maximal independent set
  queries*, arXiv:2404.03472 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

/-! ### 1. Generalized $(w, r)$-Cover-Free Families -/

section Core

/-- A finite set family `ℱ` is `(w, r)`-cover-free if for every `w`-element subcollection `𝒜`
of `ℱ` and every subcollection `ℬ` of at most `r` members of `ℱ` outside `𝒜`, there is a ground
element lying in every member of `𝒜` and in no member of `ℬ`. -/
def IsGenCoverFree {α : Type*} (w r : ℕ) (ℱ : Finset (Finset α)) : Prop :=
  ∀ 𝒜 : Finset (Finset α), (∀ A ∈ 𝒜, A ∈ ℱ) → 𝒜.card = w →
    ∀ ℬ : Finset (Finset α), (∀ B ∈ ℬ, B ∈ ℱ ∧ B ∉ 𝒜) → ℬ.card ≤ r →
      ∃ x : α, (∀ A ∈ 𝒜, x ∈ A) ∧ ∀ B ∈ ℬ, x ∉ B

/-- Definitional unfolding of `Finset.IsGenCoverFree`. -/
theorem isGenCoverFree_def {α : Type*} (w r : ℕ) (ℱ : Finset (Finset α)) :
    ℱ.IsGenCoverFree w r ↔
      ∀ 𝒜 : Finset (Finset α), (∀ A ∈ 𝒜, A ∈ ℱ) → 𝒜.card = w →
        ∀ ℬ : Finset (Finset α), (∀ B ∈ ℬ, B ∈ ℱ ∧ B ∉ 𝒜) → ℬ.card ≤ r →
          ∃ x : α, (∀ A ∈ 𝒜, x ∈ A) ∧ ∀ B ∈ ℬ, x ∉ B :=
  Iff.rfl

/-- Characterization of `Finset.IsGenCoverFree` in terms of `powersetCard` and set difference. -/
theorem isGenCoverFree_iff {α : Type*} [DecidableEq α] {w r : ℕ} {ℱ : Finset (Finset α)} :
    ℱ.IsGenCoverFree w r ↔
      ∀ 𝒜 ∈ ℱ.powersetCard w, ∀ ℬ ⊆ ℱ \ 𝒜, ℬ.card ≤ r →
        ∃ x : α, (∀ A ∈ 𝒜, x ∈ A) ∧ ∀ B ∈ ℬ, x ∉ B := by
  rw [isGenCoverFree_def]
  refine forall_congr' fun 𝒜 ↦ ?_
  have h𝒜 : ((∀ A ∈ 𝒜, A ∈ ℱ) ∧ 𝒜.card = w) ↔ 𝒜 ∈ ℱ.powersetCard w := by
    simp [Finset.mem_powersetCard, Finset.subset_iff]
  constructor
  · intro h hmem ℬ hsub hcard
    have h1 := h𝒜.mpr hmem
    exact h h1.1 h1.2 ℬ (fun B hB ↦ Finset.mem_sdiff.mp (hsub hB)) hcard
  · intro h hsub hcard ℬ hℬ hle
    exact h (h𝒜.mp ⟨hsub, hcard⟩) ℬ (fun B hB ↦ Finset.mem_sdiff.mpr (hℬ B hB)) hle

/-- When `w + r ≤ ℱ.card`, it suffices to check `(w, r)`-cover-freeness against `r`-element
subcollections `ℬ ⊆ ℱ \ 𝒜`. -/
theorem isGenCoverFree_iff_card_eq {α : Type*} [DecidableEq α] {w r : ℕ}
    {ℱ : Finset (Finset α)} (hcard : w + r ≤ ℱ.card) :
    ℱ.IsGenCoverFree w r ↔
      ∀ 𝒜 ∈ ℱ.powersetCard w, ∀ ℬ ∈ (ℱ \ 𝒜).powersetCard r,
        ∃ x : α, (∀ A ∈ 𝒜, x ∈ A) ∧ ∀ B ∈ ℬ, x ∉ B := by
  rw [isGenCoverFree_iff]
  constructor
  · intro h 𝒜 h𝒜 ℬ hℬ
    obtain ⟨hℬsub, hℬcard⟩ := Finset.mem_powersetCard.mp hℬ
    exact h 𝒜 h𝒜 ℬ hℬsub hℬcard.le
  · intro h 𝒜 h𝒜 ℬ hℬsub hℬle
    obtain ⟨h𝒜sub, h𝒜card⟩ := Finset.mem_powersetCard.mp h𝒜
    have hsdiff : r ≤ (ℱ \ 𝒜).card := by
      rw [Finset.card_sdiff_of_subset h𝒜sub, h𝒜card]
      omega
    obtain ⟨ℬ', hℬsub', hℬ'sub, hℬ'card⟩ :=
      Finset.exists_subsuperset_card_eq hℬsub hℬle hsdiff
    obtain ⟨x, hxA, hxB⟩ := h 𝒜 h𝒜 ℬ' (Finset.mem_powersetCard.mpr ⟨hℬ'sub, hℬ'card⟩)
    exact ⟨x, hxA, fun B hB ↦ hxB B (hℬsub' hB)⟩

/-- The empty family is `(w, r)`-cover-free iff `w ≠ 0` or the ground type is nonempty. -/
@[simp]
theorem isGenCoverFree_empty_iff {α : Type*} (w r : ℕ) :
    (∅ : Finset (Finset α)).IsGenCoverFree w r ↔ w ≠ 0 ∨ Nonempty α := by
  constructor
  · intro h
    by_cases hw : w = 0
    · refine Or.inr ?_
      obtain ⟨x, _, _⟩ := h ∅ (fun _ hA ↦ absurd hA (Finset.notMem_empty _))
        (by simp [hw]) ∅ (fun _ hB ↦ absurd hB (Finset.notMem_empty _)) (Nat.zero_le r)
      exact ⟨x⟩
    · exact Or.inl hw
  · rintro (hw | ⟨⟨x⟩⟩) 𝒜 h𝒜 hcard ℬ hℬ _
    · have h𝒜_empty : 𝒜 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun A hA ↦
        Finset.notMem_empty A (h𝒜 A hA)
      subst h𝒜_empty
      exact (hw hcard.symm).elim
    · have h𝒜_empty : 𝒜 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun A hA ↦
        Finset.notMem_empty A (h𝒜 A hA)
      have hℬ_empty : ℬ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun B hB ↦
        Finset.notMem_empty B (hℬ B hB).1
      subst h𝒜_empty hℬ_empty
      exact ⟨x, fun _ hA ↦ absurd hA (Finset.notMem_empty _),
        fun _ hB ↦ absurd hB (Finset.notMem_empty _)⟩

/-- The empty family is `(w, r)`-cover-free whenever `0 < w`. -/
theorem isGenCoverFree_empty_of_pos {α : Type*} {w : ℕ} (r : ℕ) (hw : 0 < w) :
    (∅ : Finset (Finset α)).IsGenCoverFree w r :=
  (isGenCoverFree_empty_iff w r).mpr (Or.inl hw.ne')

/-- Any subfamily of a `(w, r)`-cover-free family is `(w, r)`-cover-free. -/
theorem IsGenCoverFree.subset {α : Type*} {w r : ℕ} {ℱ 𝒢 : Finset (Finset α)}
    (hℱ : ℱ.IsGenCoverFree w r) (hsub : 𝒢 ⊆ ℱ) : 𝒢.IsGenCoverFree w r :=
  fun 𝒜 h𝒜 h𝒜card ℬ hℬ hℬcard ↦
    hℱ 𝒜 (fun A hA ↦ hsub (h𝒜 A hA)) h𝒜card
      ℬ (fun B hB ↦ ⟨hsub (hℬ B hB).1, (hℬ B hB).2⟩) hℬcard

/-- If `ℱ` is `(w, r₂)`-cover-free and `r₁ ≤ r₂`, then `ℱ` is `(w, r₁)`-cover-free. -/
theorem IsGenCoverFree.mono_right {α : Type*} {w r₁ r₂ : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsGenCoverFree w r₂) (hr : r₁ ≤ r₂) : ℱ.IsGenCoverFree w r₁ :=
  fun 𝒜 h𝒜 h𝒜card ℬ hℬ hℬcard ↦ hℱ 𝒜 h𝒜 h𝒜card ℬ hℬ (hℬcard.trans hr)

/-- If `w₁ ≤ w₂` and `w₂ + r ≤ ℱ.card`, then every `(w₂, r)`-cover-free family is
`(w₁, r)`-cover-free. -/
theorem IsGenCoverFree.mono_left_of_add_le_card {α : Type*} {w₁ w₂ r : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsGenCoverFree w₂ r) (hw : w₁ ≤ w₂)
    (hcard : w₂ + r ≤ ℱ.card) : ℱ.IsGenCoverFree w₁ r := by
  classical
  intro 𝒜 h𝒜 h𝒜card ℬ hℬ hℬcard
  have h𝒜sub : 𝒜 ⊆ ℱ := fun A hA ↦ h𝒜 A hA
  have hdisj : Disjoint 𝒜 ℬ := Finset.disjoint_left.mpr fun B hBA hBB ↦ (hℬ B hBB).2 hBA
  have hℬsub : ℬ ⊆ ℱ := fun B hB ↦ (hℬ B hB).1
  have hrem_card : w₂ - w₁ ≤ (ℱ \ (𝒜 ∪ ℬ)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset h𝒜sub hℬsub),
      Finset.card_union_of_disjoint hdisj, h𝒜card]
    omega
  obtain ⟨𝒞, h𝒞sub, h𝒞card⟩ := Finset.exists_subset_card_eq hrem_card
  have hdisjAC : Disjoint 𝒜 𝒞 := Finset.disjoint_left.mpr fun A hAA hAC ↦
    (Finset.mem_sdiff.mp (h𝒞sub hAC)).2 (Finset.mem_union_left ℬ hAA)
  have hdisjBC : Disjoint ℬ 𝒞 := Finset.disjoint_left.mpr fun B hBB hBC ↦
    (Finset.mem_sdiff.mp (h𝒞sub hBC)).2 (Finset.mem_union_right 𝒜 hBB)
  have h𝒜𝒞_mem : ∀ A ∈ 𝒜 ∪ 𝒞, A ∈ ℱ := fun A hA ↦ by
    rcases Finset.mem_union.mp hA with hA' | hA'
    · exact h𝒜 A hA'
    · exact (Finset.mem_sdiff.mp (h𝒞sub hA')).1
  have h𝒜𝒞_card : (𝒜 ∪ 𝒞).card = w₂ := by
    rw [Finset.card_union_of_disjoint hdisjAC, h𝒜card, h𝒞card]
    omega
  have hℬ_mem : ∀ B ∈ ℬ, B ∈ ℱ ∧ B ∉ 𝒜 ∪ 𝒞 := fun B hB ↦
    ⟨(hℬ B hB).1, fun hBA𝒞 ↦ by
      rcases Finset.mem_union.mp hBA𝒞 with hBA | hBC
      · exact (hℬ B hB).2 hBA
      · exact Finset.disjoint_left.mp hdisjBC hB hBC⟩
  obtain ⟨x, hxA, hxB⟩ := hℱ (𝒜 ∪ 𝒞) h𝒜𝒞_mem h𝒜𝒞_card ℬ hℬ_mem hℬcard
  exact ⟨x, fun A hA ↦ hxA A (Finset.mem_union_left 𝒞 hA), hxB⟩

/-- A finite set family is `(1, r)`-cover-free if and only if it is `r`-cover-free. -/
theorem isGenCoverFree_one_iff {α : Type*} {r : ℕ} {ℱ : Finset (Finset α)} :
    ℱ.IsGenCoverFree 1 r ↔ ℱ.IsCoverFree r := by
  classical
  rw [isGenCoverFree_def, isCoverFree_def]
  constructor
  · intro h
    refine ⟨fun A hA ↦ ?_, fun A hA ℬ hℬ hcard ↦ ?_⟩
    · obtain ⟨x, hxA, _⟩ := h {A} (fun C hC ↦ (Finset.mem_singleton.mp hC) ▸ hA)
        (Finset.card_singleton A) ∅ (fun _ hB ↦ absurd hB (Finset.notMem_empty _))
        (Nat.zero_le r)
      exact ⟨x, hxA A (Finset.mem_singleton_self A)⟩
    · obtain ⟨x, hxA, hxB⟩ := h {A} (fun C hC ↦ (Finset.mem_singleton.mp hC) ▸ hA)
        (Finset.card_singleton A) ℬ
        (fun B hB ↦ ⟨(hℬ B hB).1, fun hBA ↦ (hℬ B hB).2 (Finset.mem_singleton.mp hBA)⟩) hcard
      exact ⟨x, hxA A (Finset.mem_singleton_self A), hxB⟩
  · rintro ⟨_, hcf⟩ 𝒜 h𝒜 h𝒜card ℬ hℬ hℬcard
    obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp h𝒜card
    have hA : A ∈ ℱ := h𝒜 A (Finset.mem_singleton_self A)
    have hℬ' : ∀ B ∈ ℬ, B ∈ ℱ ∧ B ≠ A := fun B hB ↦
      ⟨(hℬ B hB).1, fun hBA ↦ (hℬ B hB).2 (Finset.mem_singleton.mpr hBA)⟩
    obtain ⟨x, hxA, hxB⟩ := hcf A hA ℬ hℬ' hℬcard
    exact ⟨x, fun C hC ↦ (Finset.mem_singleton.mp hC) ▸ hxA, hxB⟩

/-- Mapping a `(w, r)`-cover-free family along an embedding preserves `(w, r)`-cover-freeness. -/
theorem IsGenCoverFree.map_embedding {α β : Type*} {w r : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsGenCoverFree w r) (f : α ↪ β) :
    (ℱ.map (Finset.mapEmbedding f).toEmbedding).IsGenCoverFree w r := by
  classical
  let F : Finset α ↪ Finset β := (Finset.mapEmbedding f).toEmbedding
  have hF_apply : ∀ A : Finset α, F A = A.map f := fun _ ↦ rfl
  intro 𝒜 h𝒜 h𝒜card ℬ hℬ hℬcard
  let 𝒜₀ : Finset (Finset α) := ℱ.filter fun A ↦ F A ∈ 𝒜
  let ℬ₀ : Finset (Finset α) := ℱ.filter fun B ↦ F B ∈ ℬ
  have h𝒜₀_map : 𝒜₀.map F = 𝒜 := by
    ext C
    simp only [𝒜₀, Finset.mem_map, Finset.mem_filter]
    refine ⟨fun ⟨A, ⟨_, hFA⟩, h⟩ ↦ h ▸ hFA, fun hC ↦ ?_⟩
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp (h𝒜 C hC)
    exact ⟨A, ⟨hA, hC⟩, rfl⟩
  have hℬ₀_map : ℬ₀.map F = ℬ := by
    ext C
    simp only [ℬ₀, Finset.mem_map, Finset.mem_filter]
    refine ⟨fun ⟨B, ⟨_, hFB⟩, h⟩ ↦ h ▸ hFB, fun hC ↦ ?_⟩
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp (hℬ C hC).1
    exact ⟨B, ⟨hB, hC⟩, rfl⟩
  have h𝒜₀_card : 𝒜₀.card = w := by simpa [← h𝒜₀_map, Finset.card_map] using h𝒜card
  have hℬ₀_card : ℬ₀.card ≤ r := by simpa [← hℬ₀_map, Finset.card_map] using hℬcard
  have h𝒜₀_mem : ∀ A ∈ 𝒜₀, A ∈ ℱ := fun A hA ↦ (Finset.mem_filter.mp hA).1
  have hℬ₀_mem : ∀ B ∈ ℬ₀, B ∈ ℱ ∧ B ∉ 𝒜₀ := fun B hB ↦ by
    have hBf := Finset.mem_filter.mp hB
    refine ⟨hBf.1, fun hBA ↦ (hℬ (F B) hBf.2).2 ?_⟩
    rw [← h𝒜₀_map]
    exact Finset.mem_map_of_mem F hBA
  obtain ⟨x, hxA, hxB⟩ := hℱ 𝒜₀ h𝒜₀_mem h𝒜₀_card ℬ₀ hℬ₀_mem hℬ₀_card
  refine ⟨f x, fun C hC ↦ ?_, fun D hD hfxD ↦ ?_⟩
  · obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp (h𝒜 C hC)
    have hA₀ : A ∈ 𝒜₀ := Finset.mem_filter.mpr ⟨hA, hC⟩
    exact Finset.mem_map.mpr ⟨x, hxA A hA₀, rfl⟩
  · obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp (hℬ D hD).1
    have hB₀ : B ∈ ℬ₀ := Finset.mem_filter.mpr ⟨hB, hD⟩
    obtain ⟨y, hyB, hyx⟩ := Finset.mem_map.mp (by rwa [hF_apply] at hfxD)
    exact hxB B hB₀ (f.injective hyx ▸ hyB)

/-- Mapping along an embedding preserves and reflects `(w, r)`-cover-freeness when `0 < w`. -/
theorem isGenCoverFree_map_embedding_iff {α β : Type*} {w r : ℕ} (hw : 0 < w)
    {ℱ : Finset (Finset α)} (f : α ↪ β) :
    (ℱ.map (Finset.mapEmbedding f).toEmbedding).IsGenCoverFree w r ↔ ℱ.IsGenCoverFree w r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_embedding f⟩
  let F : Finset α ↪ Finset β := (Finset.mapEmbedding f).toEmbedding
  have hF_apply : ∀ A : Finset α, F A = A.map f := fun _ ↦ rfl
  intro 𝒜 h𝒜 h𝒜card ℬ hℬ hℬcard
  classical
  have h𝒜_map : ∀ C ∈ 𝒜.map F, C ∈ ℱ.map F := fun C hC ↦ by
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hC
    exact Finset.mem_map_of_mem F (h𝒜 A hA)
  have hℬ_map : ∀ D ∈ ℬ.map F, D ∈ ℱ.map F ∧ D ∉ 𝒜.map F := fun D hD ↦ by
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hD
    refine ⟨Finset.mem_map_of_mem F (hℬ B hB).1, fun hmem ↦ ?_⟩
    obtain ⟨A, hA, hEq⟩ := Finset.mem_map.mp hmem
    exact (hℬ B hB).2 (F.injective hEq ▸ hA)
  obtain ⟨y, hyA, hyB⟩ := h (𝒜.map F) h𝒜_map (by simpa [Finset.card_map] using h𝒜card)
    (ℬ.map F) hℬ_map (by simpa [Finset.card_map] using hℬcard)
  obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp (by omega : 0 < 𝒜.card)
  obtain ⟨x, hxA₀, rfl⟩ := Finset.mem_map.mp (by
    rw [← hF_apply]; exact hyA (F A₀) (Finset.mem_map_of_mem F hA₀))
  refine ⟨x, fun A hA ↦ ?_, fun B hB hxB ↦ ?_⟩
  · obtain ⟨x', hx'A, hxx'⟩ := Finset.mem_map.mp (by
      rw [← hF_apply]; exact hyA (F A) (Finset.mem_map_of_mem F hA))
    rwa [← f.injective hxx']
  · exact hyB (F B) (Finset.mem_map_of_mem F hB) (Finset.mem_map.mpr ⟨x, hxB, rfl⟩)

/-- Alias for `IsGenCoverFree.map_embedding`. -/
theorem IsGenCoverFree.image_embedding {α β : Type*} {w r : ℕ} {ℱ : Finset (Finset α)}
    (hℱ : ℱ.IsGenCoverFree w r) (f : α ↪ β) :
    (ℱ.map (Finset.mapEmbedding f).toEmbedding).IsGenCoverFree w r :=
  hℱ.map_embedding f

/-- Mapping along an equivalence preserves and reflects `(w, r)`-cover-freeness for all `w, r`. -/
theorem isGenCoverFree_image_equiv_iff {α β : Type*} {w r : ℕ} {ℱ : Finset (Finset α)}
    (e : α ≃ β) :
    (ℱ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).IsGenCoverFree w r ↔
      ℱ.IsGenCoverFree w r := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_embedding e.toEmbedding⟩
  have h1 := h.map_embedding e.symm.toEmbedding
  have hid : (ℱ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding).map
      (Finset.mapEmbedding e.symm.toEmbedding).toEmbedding = ℱ := by
    ext A
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      convert hB using 1
      ext x
      simp
    · intro hA
      refine ⟨A.map e.toEmbedding, ⟨A, hA, rfl⟩, ?_⟩
      ext x
      simp
  simpa [hid] using h1

end Core

/-! ### 2. Dual Slices and Incidence Counting -/

section Slices

variable {α : Type*} [DecidableEq α]

/-- The dual slice of `ℱ` at ground element `x`: all members of `ℱ` containing `x`. -/
def memSlice (ℱ : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  ℱ.filter fun F ↦ x ∈ F

/-- Definitional unfolding of `Finset.memSlice`. -/
theorem memSlice_def (ℱ : Finset (Finset α)) (x : α) :
    ℱ.memSlice x = ℱ.filter fun F ↦ x ∈ F :=
  rfl

/-- Membership characterization for `Finset.memSlice`. -/
@[simp, grind =]
theorem mem_memSlice {ℱ : Finset (Finset α)} {x : α} {F : Finset α} :
    F ∈ ℱ.memSlice x ↔ F ∈ ℱ ∧ x ∈ F := by
  simp [memSlice]

/-- Every dual slice of `ℱ` is a subfamily of `ℱ`. -/
theorem memSlice_subset (ℱ : Finset (Finset α)) (x : α) : ℱ.memSlice x ⊆ ℱ := by
  intro F hF
  exact (mem_memSlice.mp hF).1

/-- Cardinality of any dual slice is at most the cardinality of the family. -/
theorem card_memSlice_le (ℱ : Finset (Finset α)) (x : α) : (ℱ.memSlice x).card ≤ ℱ.card :=
  Finset.card_le_card (memSlice_subset ℱ x)

/-- Double-counting incidence identity for dual slices. -/
theorem sum_card_memSlice {ℱ : Finset (Finset α)} {U : Finset α}
    (hsub : ∀ F ∈ ℱ, F ⊆ U) : ∑ x ∈ U, (ℱ.memSlice x).card = ∑ F ∈ ℱ, F.card := by
  calc
    ∑ x ∈ U, (ℱ.memSlice x).card
        = ∑ x ∈ U, ∑ F ∈ ℱ, if x ∈ F then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext F
          simp
    _ = ∑ F ∈ ℱ, ∑ x ∈ U, if x ∈ F then 1 else 0 := Finset.sum_comm
    _ = ∑ F ∈ ℱ, F.card := by
          refine Finset.sum_congr rfl fun F hF ↦ ?_
          symm
          calc
            F.card = (U ∩ F).card := by rw [Finset.inter_eq_right.mpr (hsub F hF)]
            _ = (U.filter fun x ↦ x ∈ F).card := by rw [Finset.filter_mem_eq_inter]
            _ = ∑ x ∈ U, if x ∈ F then 1 else 0 := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter]

end Slices

/-! ### 3. Minimal Cover-Free Length $t(n, w, r)$ -/

section CoverFreeLength

/-- Every triple `(n, w, r)` admits a `(w, r)`-cover-free family of cardinality `n` on a finite
ground type `Fin t`. -/
theorem exists_isGenCoverFree_card_eq (n w r : ℕ) :
    ∃ t : ℕ, ∃ ℱ : Finset (Finset (Fin t)), ℱ.card = n ∧ ℱ.IsGenCoverFree w r := by
  classical
  let α := Fin n ⊕ {S : Finset (Fin n) // S.card = w}
  let member : Fin n → Finset α := fun i ↦
    insert (Sum.inl i) (Finset.image Sum.inr (Finset.univ.filter fun S ↦ i ∈ S.val))
  have hmember_inj : Function.Injective member := by
    intro i j hij
    have hmem : Sum.inl i ∈ member j := hij ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with h | h
    · exact Sum.inl.inj h
    · obtain ⟨S, _, hEq⟩ := Finset.mem_image.mp h
      exact (Sum.inl_ne_inr hEq.symm).elim
  let ℱ₀ : Finset (Finset α) := Finset.univ.image member
  have hcard₀ : ℱ₀.card = n := by
    rw [Finset.card_image_of_injective _ hmember_inj, Finset.card_univ, Fintype.card_fin]
  have hcf₀ : ℱ₀.IsGenCoverFree w r := by
    intro 𝒜 h𝒜 h𝒜card ℬ hℬ _
    let S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ member i ∈ 𝒜
    have hS₀_map : S₀.image member = 𝒜 := by
      ext A
      simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, hEq⟩ ↦ hEq ▸ hi, fun hA ↦ ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (h𝒜 A hA)
      exact ⟨i, hA, rfl⟩
    have hS₀_card : S₀.card = w := by
      simpa [← hS₀_map, Finset.card_image_of_injective _ hmember_inj] using h𝒜card
    let S : {S : Finset (Fin n) // S.card = w} := ⟨S₀, hS₀_card⟩
    refine ⟨Sum.inr S, fun A hA ↦ ?_, fun B hB hSB ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (h𝒜 A hA)
      have hiS : i ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hA⟩
      exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hiS⟩, rfl⟩)
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hℬ B hB).1
      rcases Finset.mem_insert.mp hSB with hEq | hImg
      · exact Sum.inl_ne_inr hEq.symm
      · obtain ⟨S', hS', hEq'⟩ := Finset.mem_image.mp hImg
        have hSS' : S' = S := Sum.inr.inj hEq'
        have hjS : j ∈ S.val := hSS' ▸ (Finset.mem_filter.mp hS').2
        exact (hℬ (member j) hB).2 (Finset.mem_filter.mp hjS).2
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  exact ⟨Fintype.card α, ℱ₀.map (Finset.mapEmbedding e.toEmbedding).toEmbedding,
    by simpa [Finset.card_map] using hcard₀,
    (isGenCoverFree_image_equiv_iff e).mpr hcf₀⟩

/-- The minimal cardinality `t(n, w, r)` of a ground set admitting a `(w, r)`-cover-free family of
`n` subsets. -/
noncomputable def coverFreeLength (n w r : ℕ) : ℕ :=
  sInf {t : ℕ | ∃ ℱ : Finset (Finset (Fin t)), ℱ.card = n ∧ ℱ.IsGenCoverFree w r}

/-- Definitional unfolding of `Finset.coverFreeLength`. -/
theorem coverFreeLength_def (n w r : ℕ) :
    coverFreeLength n w r =
      sInf {t : ℕ | ∃ ℱ : Finset (Finset (Fin t)), ℱ.card = n ∧ ℱ.IsGenCoverFree w r} :=
  rfl

/-- There exists a `(w, r)`-cover-free family of cardinality `n` over
`Fin (coverFreeLength n w r)`. -/
theorem exists_isGenCoverFree_card_eq_coverFreeLength (n w r : ℕ) :
    ∃ ℱ : Finset (Finset (Fin (coverFreeLength n w r))),
      ℱ.card = n ∧ ℱ.IsGenCoverFree w r :=
  Nat.sInf_mem (show {t : ℕ | ∃ ℱ : Finset (Finset (Fin t)),
    ℱ.card = n ∧ ℱ.IsGenCoverFree w r}.Nonempty from exists_isGenCoverFree_card_eq n w r)

/-- Any `(w, r)`-cover-free family of `n` subsets of `Fin t` yields `coverFreeLength n w r ≤ t`. -/
theorem coverFreeLength_le_of_exists {n w r t : ℕ}
    (h : ∃ ℱ : Finset (Finset (Fin t)), ℱ.card = n ∧ ℱ.IsGenCoverFree w r) :
    coverFreeLength n w r ≤ t :=
  Nat.sInf_le h

/-- Any `(w, r)`-cover-free family of cardinality `n` on a finite type `α` bounds
`coverFreeLength n w r ≤ Fintype.card α`. -/
theorem coverFreeLength_le_fintype_card {α : Type*} [Fintype α] {w r : ℕ}
    {ℱ : Finset (Finset α)} (hℱ : ℱ.IsGenCoverFree w r) :
    coverFreeLength ℱ.card w r ≤ Fintype.card α := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  exact coverFreeLength_le_of_exists
    ⟨ℱ.map (Finset.mapEmbedding e.toEmbedding).toEmbedding,
      by simp [Finset.card_map], (isGenCoverFree_image_equiv_iff e).mpr hℱ⟩

/-- If `0 < w` and `ℱ : Finset (Finset α)` is `(w, r)`-cover-free with all members contained in
`U : Finset α`, then `coverFreeLength ℱ.card w r ≤ U.card`. -/
theorem coverFreeLength_le_card_ground {α : Type*} {w r : ℕ} (hw : 0 < w)
    {ℱ : Finset (Finset α)} {U : Finset α} (hℱ : ℱ.IsGenCoverFree w r)
    (hsub : ∀ F ∈ ℱ, F ⊆ U) : coverFreeLength ℱ.card w r ≤ U.card := by
  classical
  let ι : {x : α // x ∈ U} ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  let Iι : Finset {x : α // x ∈ U} ↪ Finset α := (Finset.mapEmbedding ι).toEmbedding
  have hIι : ∀ B : Finset {x : α // x ∈ U}, Iι B = B.map ι := fun _ ↦ rfl
  let ℱ₀ : Finset (Finset {x : α // x ∈ U}) := ℱ.image fun F ↦ F.subtype (· ∈ U)
  have hℱ₀_map : ℱ₀.map Iι = ℱ := by
    ext F
    simp only [ℱ₀, Finset.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨G, hG, rfl⟩, rfl⟩
      convert hG using 1
      rw [hIι]
      ext x
      simp only [Finset.mem_map, Finset.mem_subtype, ι, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨y, hyG, hy⟩ ↦ hy ▸ hyG, fun hxG ↦ ⟨⟨x, hsub G hG hxG⟩, hxG, rfl⟩⟩
    · intro hF
      refine ⟨F.subtype (· ∈ U), ⟨F, hF, rfl⟩, ?_⟩
      rw [hIι]
      ext x
      simp only [Finset.mem_map, Finset.mem_subtype, ι, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨y, hyF, hy⟩ ↦ hy ▸ hyF, fun hxF ↦ ⟨⟨x, hsub F hF hxF⟩, hxF, rfl⟩⟩
  have hℱ₀_cf : ℱ₀.IsGenCoverFree w r := by
    rw [← isGenCoverFree_map_embedding_iff hw ι]
    change (ℱ₀.map Iι).IsGenCoverFree w r
    rw [hℱ₀_map]
    exact hℱ
  have hℱ₀_card : ℱ₀.card = ℱ.card := by
    simpa [Finset.card_map] using congrArg Finset.card hℱ₀_map
  simpa [hℱ₀_card, Fintype.card_coe] using coverFreeLength_le_fintype_card hℱ₀_cf

/-- `coverFreeLength n w r` is monotone in `n`. -/
theorem coverFreeLength_mono_left {n₁ n₂ w r : ℕ} (hn : n₁ ≤ n₂) :
    coverFreeLength n₁ w r ≤ coverFreeLength n₂ w r := by
  obtain ⟨ℱ, hcard, hcf⟩ := exists_isGenCoverFree_card_eq_coverFreeLength n₂ w r
  obtain ⟨𝒢, hsub, h𝒢card⟩ := Finset.exists_subset_card_eq (hcard.symm ▸ hn)
  exact coverFreeLength_le_of_exists ⟨𝒢, h𝒢card, hcf.subset hsub⟩

/-- `coverFreeLength n w r` is monotone in `r`. -/
theorem coverFreeLength_mono_right {n w r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    coverFreeLength n w r₁ ≤ coverFreeLength n w r₂ := by
  obtain ⟨ℱ, hcard, hcf⟩ := exists_isGenCoverFree_card_eq_coverFreeLength n w r₂
  exact coverFreeLength_le_of_exists ⟨ℱ, hcard, hcf.mono_right hr⟩

/-- If `w₁ ≤ w₂` and `w₂ + r ≤ n`, then `coverFreeLength n w₁ r ≤ coverFreeLength n w₂ r`. -/
theorem coverFreeLength_mono_mid {n w₁ w₂ r : ℕ} (hw : w₁ ≤ w₂) (hle : w₂ + r ≤ n) :
    coverFreeLength n w₁ r ≤ coverFreeLength n w₂ r := by
  obtain ⟨ℱ, hcard, hcf⟩ := exists_isGenCoverFree_card_eq_coverFreeLength n w₂ r
  exact coverFreeLength_le_of_exists ⟨ℱ, hcard, hcf.mono_left_of_add_le_card hw (hcard.symm ▸ hle)⟩

/-- `coverFreeLength 0 w r = 0` whenever `0 < w`. -/
@[simp]
theorem coverFreeLength_zero_left {w : ℕ} (r : ℕ) (hw : 0 < w) :
    coverFreeLength 0 w r = 0 :=
  Nat.le_zero.mp (coverFreeLength_le_of_exists
    ⟨∅, Finset.card_empty, isGenCoverFree_empty_of_pos r hw⟩)

/-- `coverFreeLength 0 0 r = 1` (since `Fin 0` has no element witnessing `(0, r)`-cover-freeness
of `∅`). -/
@[simp]
theorem coverFreeLength_zero_zero (r : ℕ) : coverFreeLength 0 0 r = 1 := by
  apply le_antisymm
  · have hne : Nonempty (Fin 1) := ⟨0⟩
    exact coverFreeLength_le_of_exists ⟨∅, Finset.card_empty, by simp [hne]⟩
  · by_contra! hlt
    have ht0 : coverFreeLength 0 0 r = 0 := by omega
    obtain ⟨ℱ, hcard, hcf⟩ := exists_isGenCoverFree_card_eq_coverFreeLength 0 0 r
    rw [Finset.card_eq_zero.mp hcard, isGenCoverFree_empty_iff] at hcf
    rcases hcf with hne | ⟨⟨x⟩⟩
    · exact hne rfl
    · exact absurd x.isLt (by omega)

/-- Any `n`-member family over `Fin t` yields `n ≤ 2 ^ t`; in particular
`n ≤ 2 ^ coverFreeLength n w r`. -/
theorem le_two_pow_coverFreeLength (n w r : ℕ) : n ≤ 2 ^ coverFreeLength n w r := by
  obtain ⟨ℱ, hcard, _⟩ := exists_isGenCoverFree_card_eq_coverFreeLength n w r
  calc
    n = ℱ.card := hcard.symm
    _ ≤ Fintype.card (Finset (Fin (coverFreeLength n w r))) := Finset.card_le_univ ℱ
    _ = 2 ^ coverFreeLength n w r := by simp

/-- For `2 ≤ n`, `1 ≤ coverFreeLength n w r`. -/
theorem one_le_coverFreeLength {n : ℕ} (hn : 2 ≤ n) (w r : ℕ) :
    1 ≤ coverFreeLength n w r := by
  by_contra! h0
  have hpow := le_two_pow_coverFreeLength n w r
  have hz : coverFreeLength n w r = 0 := by omega
  rw [hz, pow_zero] at hpow
  omega

/-- Complement-pairing lower bound: for `2 ≤ n`, no `(2, 0)`-cover-free family can contain both
a set and its complement, so `2 * n ≤ 2 ^ coverFreeLength n 2 0`. -/
theorem two_mul_le_two_pow_coverFreeLength_two_zero {n : ℕ} (hn : 2 ≤ n) :
    2 * n ≤ 2 ^ coverFreeLength n 2 0 := by
  classical
  set t := coverFreeLength n 2 0
  obtain ⟨ℱ, hcard, hcf⟩ := exists_isGenCoverFree_card_eq_coverFreeLength n 2 0
  change ℱ.card = n at hcard
  have h1 : 1 ≤ t := one_le_coverFreeLength hn 2 0
  have hdisj : Disjoint ℱ (ℱ.image compl) := by
    rw [Finset.disjoint_left]
    intro A hA hAc
    obtain ⟨B, hB, hBc⟩ := Finset.mem_image.mp hAc
    have hne : B ≠ A := by
      intro hBA
      subst hBA
      by_cases hxB : Fin.mk 0 h1 ∈ B
      · have hxBc : Fin.mk 0 h1 ∉ Bᶜ := Finset.mem_compl.not.mpr (not_not.mpr hxB)
        exact hxBc (hBc.symm ▸ hxB)
      · have hxBc : Fin.mk 0 h1 ∈ Bᶜ := Finset.mem_compl.mpr hxB
        exact hxB (hBc ▸ hxBc)
    obtain ⟨x, hxAB, _⟩ := hcf {B, A}
      (fun C hC ↦ by
        rcases Finset.mem_insert.mp hC with rfl | hC'
        · exact hB
        · rw [Finset.mem_singleton.mp hC']; exact hA)
      (Finset.card_pair hne) ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _)) (le_refl 0)
    have hx1 : x ∈ B := hxAB B (Finset.mem_insert_self B {A})
    have hx2 : x ∈ A := hxAB A (Finset.mem_insert_of_mem (Finset.mem_singleton_self A))
    rw [← hBc, Finset.mem_compl] at hx2
    exact hx2 hx1
  have hcard_c : (ℱ.image compl).card = ℱ.card :=
    Finset.card_image_of_injective ℱ compl_injective
  have hunion : (ℱ ∪ ℱ.image compl).card ≤ 2 ^ t := by
    calc
      (ℱ ∪ ℱ.image compl).card ≤ Fintype.card (Finset (Fin t)) := Finset.card_le_univ _
      _ = 2 ^ t := by simp
  rw [Finset.card_union_of_disjoint hdisj, hcard_c, hcard] at hunion
  omega

/-- Exact small value: `t(2, 2, 0) = 2`. -/
theorem coverFreeLength_two_two_zero : coverFreeLength 2 2 0 = 2 := by
  apply le_antisymm
  · let F0 : Finset (Fin 2) := {0}
    let F1 : Finset (Fin 2) := {0, 1}
    let ℱ : Finset (Finset (Fin 2)) := {F0, F1}
    have hne : F0 ≠ F1 := by decide
    have hcard : ℱ.card = 2 := Finset.card_pair hne
    have hcf : ℱ.IsGenCoverFree 2 0 := by
      intro 𝒜 h𝒜 h𝒜card ℬ _ _
      have h𝒜sub : 𝒜 ⊆ ℱ := fun A hA ↦ h𝒜 A hA
      have h𝒜eq : 𝒜 = ℱ := Finset.eq_of_subset_of_card_le h𝒜sub (by rw [h𝒜card, hcard])
      refine ⟨0, fun A hA ↦ ?_, fun B hB ↦ ?_⟩
      · rw [h𝒜eq] at hA
        rcases Finset.mem_insert.mp hA with rfl | hA'
        · simp [F0]
        · rw [Finset.mem_singleton.mp hA']; simp [F1]
      · exfalso
        have hℬ0 : ℬ.card = 0 := by omega
        rw [Finset.card_eq_zero.mp hℬ0] at hB
        exact Finset.notMem_empty B hB
    exact coverFreeLength_le_of_exists ⟨ℱ, hcard, hcf⟩
  · have hpow := two_mul_le_two_pow_coverFreeLength_two_zero (le_refl 2)
    by_contra! hlt
    have hlt1 : coverFreeLength 2 2 0 ≤ 1 := Nat.lt_succ_iff.mp hlt
    have hle2 : 2 ^ coverFreeLength 2 2 0 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hlt1
    omega

end CoverFreeLength

/-! ### 4. Nontrivial Finite Witnesses -/

section Witnesses

/-- On `Fin 4`, the four singletons form a `(1, 2)`-cover-free family of cardinality `4`. -/
theorem exists_isGenCoverFree_fin_four :
    ∃ ℱ : Finset (Finset (Fin 4)), ℱ.IsGenCoverFree 1 2 ∧ ℱ.card = 4 := by
  refine ⟨(Finset.univ : Finset (Fin 4)).image singleton, ?_, ?_⟩
  · rw [isGenCoverFree_one_iff]
    exact isCoverFree_singletons 2 (Finset.univ : Finset (Fin 4))
  · rw [Finset.card_image_of_injective _ Finset.singleton_injective]
    simp

/-- On `Fin 3`, the three `2`-element subsets form a `(2, 1)`-cover-free family of cardinality
`3`. -/
theorem exists_isGenCoverFree_two_one_fin_three :
    ∃ ℱ : Finset (Finset (Fin 3)), ℱ.IsGenCoverFree 2 1 ∧ ℱ.card = 3 := by
  let ℱ : Finset (Finset (Fin 3)) := (Finset.univ : Finset (Fin 3)).powersetCard 2
  refine ⟨ℱ, ?_, by decide⟩
  rw [isGenCoverFree_iff_card_eq (by decide)]
  intro 𝒜 h𝒜 ℬ hℬ
  obtain ⟨h𝒜sub, h𝒜card⟩ := Finset.mem_powersetCard.mp h𝒜
  obtain ⟨hℬsub, hℬcard⟩ := Finset.mem_powersetCard.mp hℬ
  obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.mp h𝒜card
  obtain ⟨C, rfl⟩ := Finset.card_eq_one.mp hℬcard
  have hA : A ∈ ℱ := h𝒜sub (Finset.mem_insert_self _ _)
  have hB : B ∈ ℱ := h𝒜sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hCsdiff : C ∈ ℱ \ {A, B} := hℬsub (Finset.mem_singleton_self C)
  obtain ⟨hC, hCnot⟩ := Finset.mem_sdiff.mp hCsdiff
  have hCA : C ≠ A := fun h ↦ hCnot (Finset.mem_insert.mpr (Or.inl h))
  have hCB : C ≠ B := fun h ↦ hCnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
  have hAcard : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
  have hBcard : B.card = 2 := (Finset.mem_powersetCard.mp hB).2
  have hCcard : C.card = 2 := (Finset.mem_powersetCard.mp hC).2
  have hunion : (A ∪ B).card ≤ 3 := by
    calc
      (A ∪ B).card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
      _ = 3 := Fintype.card_fin 3
  have hinter : 0 < (A ∩ B).card := by
    have hadd := Finset.card_union_add_card_inter A B
    omega
  obtain ⟨x, hxAB⟩ := Finset.card_pos.mp hinter
  obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hxAB
  have hxC : x ∉ C := by
    intro hxC
    have hAx_card : (A.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxA, hAcard]
    have hBx_card : (B.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxB, hBcard]
    have hCx_card : (C.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxC, hCcard]
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hAx_card
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hBx_card
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hCx_card
    have hA_eq : A = insert x {a} := by rw [← ha, Finset.insert_erase hxA]
    have hB_eq : B = insert x {b} := by rw [← hb, Finset.insert_erase hxB]
    have hC_eq : C = insert x {c} := by rw [← hc, Finset.insert_erase hxC]
    have hax : a ≠ x := by
      have := ha ▸ Finset.mem_singleton_self a
      exact (Finset.mem_erase.mp this).1
    have hbx : b ≠ x := by
      have := hb ▸ Finset.mem_singleton_self b
      exact (Finset.mem_erase.mp this).1
    have hcx : c ≠ x := by
      have := hc ▸ Finset.mem_singleton_self c
      exact (Finset.mem_erase.mp this).1
    have hab : a ≠ b := fun h ↦ hAB (by rw [hA_eq, hB_eq, h])
    have hac : a ≠ c := fun h ↦ hCA (by rw [hC_eq, hA_eq, h])
    have hbc : b ≠ c := fun h ↦ hCB (by rw [hC_eq, hB_eq, h])
    have h4 : ({x, a, b, c} : Finset (Fin 3)).card ≤ 3 := by
      calc
        ({x, a, b, c} : Finset (Fin 3)).card ≤ (Finset.univ : Finset (Fin 3)).card :=
          Finset.card_le_univ _
        _ = 3 := Fintype.card_fin 3
    have hcard4 : ({x, a, b, c} : Finset (Fin 3)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hbc] <;>
        simp [hax.symm, hbx.symm, hcx.symm, hab, hac]
    omega
  refine ⟨x, fun D hD ↦ ?_, fun D hD ↦ ?_⟩
  · rcases Finset.mem_insert.mp hD with rfl | hD'
    · exact hxA
    · rw [Finset.mem_singleton.mp hD']; exact hxB
  · rwa [Finset.mem_singleton.mp hD]

/-- Negative separation witness on `Fin 4`: the four `3`-element subsets fail
`(2, 2)`-cover-freeness since `{0, 1, 2} ∩ {0, 1, 3} ⊆ {0, 2, 3} ∪ {1, 2, 3}`. -/
theorem exists_not_isGenCoverFree_fin_four :
    ∃ ℱ : Finset (Finset (Fin 4)), ℱ.card = 4 ∧ ¬ ℱ.IsGenCoverFree 2 2 := by
  let ℱ : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 3
  refine ⟨ℱ, by decide, fun hcf ↦ ?_⟩
  let A₀ : Finset (Fin 4) := {0, 1, 2}
  let A₁ : Finset (Fin 4) := {0, 1, 3}
  let B₀ : Finset (Fin 4) := {0, 2, 3}
  let B₁ : Finset (Fin 4) := {1, 2, 3}
  obtain ⟨x, hxA, hxB⟩ := hcf {A₀, A₁}
    (fun A hA ↦ by
      rcases Finset.mem_insert.mp hA with rfl | hA'
      · simp [ℱ, A₀]
      · rw [Finset.mem_singleton.mp hA']; simp [ℱ, A₁])
    (by decide) {B₀, B₁}
    (fun B hB ↦ by
      rcases Finset.mem_insert.mp hB with rfl | hB'
      · refine ⟨by simp [ℱ, B₀], by decide⟩
      · rw [Finset.mem_singleton.mp hB']
        refine ⟨by simp [ℱ, B₁], by decide⟩)
    (by decide)
  have hx0 : x ∈ A₀ := hxA A₀ (Finset.mem_insert_self _ _)
  have hx1 : x ∈ A₁ := hxA A₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hx2 : x ∉ B₀ := hxB B₀ (Finset.mem_insert_self _ _)
  have hx3 : x ∉ B₁ := hxB B₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rcases x with ⟨k, hk⟩
  rcases k with _ | _ | _ | _ | k
  · exact hx2 (by simp [B₀])
  · exact hx3 (by simp [B₁])
  · exact absurd hx1 (by simp [A₁])
  · exact absurd hx0 (by simp [A₀])
  · omega

end Witnesses

end Finset
