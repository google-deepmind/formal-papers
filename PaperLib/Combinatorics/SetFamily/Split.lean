module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sym

import Mathlib.Data.Fintype.Card

/-!
# Finite Splits of a Set

This module defines unordered bipartitions (`Finset.Split X`, written `A | B` with `A ∪ B = X` and
`Disjoint A B`, including the empty split `∅ | X`) of a finite ambient set `X : Finset α`,
represented canonically as elements of `Sym2 (Finset α)` so that `A | B` and `B | A` are
definitionally equal. It develops constructors (`Split.ofSubset`, `Split.ofPair`,
`Split.emptySplit`), split size (`Split.size`), root-avoiding representatives (`Split.avoiding`,
`Split.avoidingEquiv`), restriction to subsets (`Split.restrict`), and transport along bijections
(`Split.transport`, `Split.mapEquiv`).

## Main declarations

* `Finset.Split`: unordered bipartitions `{A, X \ A}` of a finite set `X : Finset α`.
* `Finset.Split.ofSubset`, `Finset.Split.ofPair`, `Finset.Split.emptySplit`: constructors.
* `Finset.Split.size`: minimum cardinality `min #A #(X \ A)` of the two parts.
* `Finset.Split.avoiding`, `Finset.Split.avoidingEquiv`: the unique part not containing a root
  `r ∈ X`, giving the bijection `Split X ≃ (X.erase r).powerset`.
* `Finset.Split.restrict`, `Finset.Split.restrict_erase_eq_iff`,
  `Finset.Split.ofSubset_insert_ne_ofSubset`: restriction onto `Y ⊆ X` and single-element
  extension fibers.
* `Finset.Split.transport`, `Finset.Split.mapEquiv`: transport along `↥X ≃ ↥Y`.

## References

* Pei Wu, Stefan Grünewald, *On the maximum size of 2-weakly compatible split systems*,
  arXiv:2608.23275 (2026) (source licensed under CC BY 4.0).
-/

open Finset Function

namespace Finset

section SplitCarrier

variable {α : Type*} [DecidableEq α]

/-- An unordered bipartition (split) `{A, X \ A}` of a finite ambient set `X : Finset α`,
including the empty split `∅ | X`. Represented canonically via `Sym2 (Finset α)` so that `A | B`
and `B | A` are definitionally equal. -/
@[ext]
public structure Split (X : Finset α) where
  /-- The unordered pair `{A, X \ A}` of parts forming the bipartition of `X`. -/
  parts : Sym2 (Finset α)
  /-- Witness that `parts` arises from a subset `A ⊆ X` and its complement `X \ A`. -/
  isSplit : ∃ A ⊆ X, parts = s(A, X \ A)

end SplitCarrier

public section

namespace Split

section Basic

variable {α : Type*} [DecidableEq α] {X : Finset α}

/-- Decidable equality on `Split X` inherited from equality of unordered part pairs. -/
instance instDecidableEqSplit : DecidableEq (Split X) :=
  fun s₁ s₂ ↦ decidable_of_iff (s₁.parts = s₂.parts) Split.ext_iff.symm

/-- Construct the split `A | (X \ A)` on `X` from a subset `A ⊆ X`. -/
def ofSubset (X : Finset α) (A : Finset α) (hA : A ⊆ X) : Split X :=
  ⟨s(A, X \ A), ⟨A, hA, rfl⟩⟩

/-- Definitional unfolding of `Split.ofSubset`. -/
lemma ofSubset_def (X A : Finset α) (hA : A ⊆ X) :
    ofSubset X A hA = ⟨s(A, X \ A), ⟨A, hA, rfl⟩⟩ := by rfl

@[simp]
theorem parts_ofSubset (X A : Finset α) (hA : A ⊆ X) :
    (ofSubset X A hA).parts = s(A, X \ A) := by rfl

/-- Complementing the defining subset yields the same split: `(X \ A) | A = A | (X \ A)`. -/
@[simp]
theorem ofSubset_sdiff (X A : Finset α) (hA : A ⊆ X) :
    ofSubset X (X \ A) sdiff_subset = ofSubset X A hA := by
  ext
  simp [sdiff_sdiff_eq_self hA, Sym2.eq_swap]

/-- Construct the split `A | B` on `X` from two disjoint subsets `A, B` whose union is `X`. -/
def ofPair {X : Finset α} (A B : Finset α) (hAB : Disjoint A B) (hU : A ∪ B = X) : Split X :=
  ⟨s(A, B), ⟨A, hU ▸ subset_union_left, by
    have hB : B = X \ A := by rw [← hU]; exact (union_sdiff_cancel_left hAB).symm
    rw [hB]⟩⟩

/-- Definitional unfolding of `Split.ofPair`. -/
lemma ofPair_def {X : Finset α} (A B : Finset α) (hAB : Disjoint A B) (hU : A ∪ B = X) :
    ofPair A B hAB hU = ⟨s(A, B), ⟨A, hU ▸ subset_union_left, by
      have hB : B = X \ A := by rw [← hU]; exact (union_sdiff_cancel_left hAB).symm
      rw [hB]⟩⟩ := by rfl

@[simp]
theorem parts_ofPair {X : Finset α} (A B : Finset α) (hAB : Disjoint A B) (hU : A ∪ B = X) :
    (ofPair A B hAB hU).parts = s(A, B) := by rfl

/-- Swapping the two parts of `Split.ofPair` produces the same split. -/
theorem ofPair_comm {X : Finset α} (A B : Finset α) (hAB : Disjoint A B) (hU : A ∪ B = X) :
    ofPair A B hAB hU = ofPair B A hAB.symm (by rw [union_comm, hU]) := by
  ext; simp [Sym2.eq_swap]

/-- `Split.ofPair` equals `Split.ofSubset` on the first part. -/
theorem ofPair_eq_ofSubset {X : Finset α} (A B : Finset α) (hAB : Disjoint A B)
    (hU : A ∪ B = X) :
    ofPair A B hAB hU = ofSubset X A (hU ▸ subset_union_left) := by
  ext; simp [← hU, union_sdiff_cancel_left hAB]

/-- Two splits `A₁ | (X \ A₁)` and `A₂ | (X \ A₂)` are equal iff `A₁ = A₂` or `A₁ = X \ A₂`. -/
theorem ofSubset_eq_ofSubset_iff {A₁ A₂ : Finset α} (hA₁ : A₁ ⊆ X) (hA₂ : A₂ ⊆ X) :
    ofSubset X A₁ hA₁ = ofSubset X A₂ hA₂ ↔ A₁ = A₂ ∨ A₁ = X \ A₂ := by
  rw [Split.ext_iff, parts_ofSubset, parts_ofSubset, Sym2.eq_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact Or.inl h1
    · exact Or.inr h1
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, sdiff_sdiff_eq_self hA₂⟩

/-- Every part belonging to `s.parts` is a subset of `X`. -/
theorem subset_of_mem_parts {s : Split X} {A : Finset α} (hA : A ∈ s.parts) : A ⊆ X := by
  rcases s.isSplit with ⟨B, hB, hs⟩
  rw [hs, Sym2.mem_iff] at hA
  rcases hA with rfl | rfl
  · exact hB
  · exact sdiff_subset

/-- If `A ∈ s.parts`, then `s` equals `Split.ofSubset X A _`. -/
theorem eq_ofSubset_of_mem_parts {s : Split X} {A : Finset α} (hA : A ∈ s.parts) :
    s = ofSubset X A (subset_of_mem_parts hA) := by
  rcases s.isSplit with ⟨B, hB, hs⟩
  have hAB : A = B ∨ A = X \ B := by simpa [hs, Sym2.mem_iff] using hA
  rcases hAB with rfl | rfl
  · exact Split.ext hs
  · ext; rw [hs]; simp [sdiff_sdiff_eq_self hB, Sym2.eq_swap]

/-- The complement `X \ A` of any part `A ∈ s.parts` also lies in `s.parts`. -/
theorem sdiff_mem_parts {s : Split X} {A : Finset α} (hA : A ∈ s.parts) : X \ A ∈ s.parts := by
  rcases s.isSplit with ⟨B, hB, hs⟩
  rw [hs, Sym2.mem_iff] at hA ⊢
  rcases hA with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (sdiff_sdiff_eq_self hB)

/-- Every element `r` lies outside at least one part of `s`. -/
theorem exists_mem_parts_notMem (s : Split X) (r : α) :
    ∃ A ∈ s.parts, r ∉ A := by
  rcases s.isSplit with ⟨B, _, hs⟩
  by_cases hr : r ∈ B
  · exact ⟨X \ B, by simp [hs], fun h ↦ (mem_sdiff.mp h).2 hr⟩
  · exact ⟨B, by simp [hs], hr⟩

/-- The size of a split `A | B`, defined as `min #A #B`. -/
def size (s : Split X) : ℕ :=
  s.parts.lift ⟨fun A B ↦ min #A #B, fun _ _ ↦ min_comm _ _⟩

/-- Definitional unfolding of `Split.size`. -/
lemma size_def (s : Split X) :
    s.size = s.parts.lift ⟨fun A B ↦ min #A #B, fun _ _ ↦ min_comm _ _⟩ := by rfl

@[simp]
theorem size_ofSubset (X A : Finset α) (hA : A ⊆ X) :
    (ofSubset X A hA).size = min #A #(X \ A) := by
  simp [size_def, ofSubset_def]

@[simp]
theorem size_ofPair {X : Finset α} (A B : Finset α) (hAB : Disjoint A B) (hU : A ∪ B = X) :
    (ofPair A B hAB hU).size = min #A #B := by
  simp [size_def, ofPair_def]

/-- The empty split `∅ | X` on `X`. -/
def emptySplit (X : Finset α) : Split X :=
  ofSubset X ∅ (empty_subset X)

/-- Definitional unfolding of `Split.emptySplit`. -/
lemma emptySplit_def (X : Finset α) : emptySplit X = ofSubset X ∅ (empty_subset X) := by rfl

@[simp]
theorem parts_emptySplit (X : Finset α) : (emptySplit X).parts = s(∅, X) := by
  rw [emptySplit_def, parts_ofSubset, sdiff_empty]

@[simp]
theorem size_emptySplit (X : Finset α) : (emptySplit X).size = 0 := by
  simp [emptySplit_def]

/-- A split has size `0` if and only if it is the empty split `∅ | X`. -/
theorem size_eq_zero_iff {s : Split X} : s.size = 0 ↔ s = emptySplit X := by
  rcases s.isSplit with ⟨A, hA, hs⟩
  have hs' : s = ofSubset X A hA := Split.ext hs
  rw [hs', size_ofSubset, emptySplit_def, ofSubset_eq_ofSubset_iff]
  simp only [Nat.min_eq_zero_iff, Finset.card_eq_zero]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · refine Or.inr ?_
      rw [← sdiff_sdiff_eq_self hA, h, sdiff_empty]
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (by rw [h, sdiff_sdiff_eq_self (empty_subset X)])

/-- The size of any split of `X` is at most `#X / 2`. -/
theorem size_le_card_div_two (s : Split X) : s.size ≤ #X / 2 := by
  rcases s.isSplit with ⟨A, hA, hs⟩
  have hsum := Finset.card_sdiff_add_card_eq_card hA
  have hs' : s = ofSubset X A hA := Split.ext hs
  rw [hs', size_ofSubset]
  omega

/-- If `s` has size at most `k`, one of its parts has cardinality at most `k`. -/
theorem exists_mem_parts_card_le {s : Split X} {k : ℕ} (hk : s.size ≤ k) :
    ∃ A ∈ s.parts, #A ≤ k := by
  rcases s.isSplit with ⟨A, hA, hs⟩
  have hs' : s = ofSubset X A hA := Split.ext hs
  rw [hs', size_ofSubset, min_le_iff] at hk
  rcases hk with h1 | h2
  · exact ⟨A, by simp [hs], h1⟩
  · exact ⟨X \ A, by simp [hs], h2⟩

/-- The part of a split `s : Split X` that does not contain a root element `r` (returning `∅` if
`r` lies in both or neither part, which cannot occur when `r ∈ X`). -/
def avoiding (s : Split X) (r : α) : Finset α :=
  s.parts.lift
    ⟨fun A B ↦ if (r ∈ A ↔ r ∈ B) then ∅ else if r ∈ A then B else A,
      fun A B ↦ by
        by_cases hA : r ∈ A <;> by_cases hB : r ∈ B <;> simp [hA, hB]⟩

/-- Definitional unfolding of `Split.avoiding`. -/
lemma avoiding_def (s : Split X) (r : α) :
    s.avoiding r = s.parts.lift
      ⟨fun A B ↦ if (r ∈ A ↔ r ∈ B) then ∅ else if r ∈ A then B else A,
        fun A B ↦ by by_cases hA : r ∈ A <;> by_cases hB : r ∈ B <;> simp [hA, hB]⟩ := by rfl

@[simp]
theorem avoiding_ofSubset_of_notMem {A : Finset α} (hA : A ⊆ X) {r : α} (hrX : r ∈ X)
    (hrA : r ∉ A) :
    (ofSubset X A hA).avoiding r = A := by
  have hrS : r ∈ X \ A := mem_sdiff.mpr ⟨hrX, hrA⟩
  simp [avoiding_def, hrA, hrS]

@[simp]
theorem avoiding_ofSubset_of_mem {A : Finset α} (hA : A ⊆ X) {r : α} (hrA : r ∈ A) :
    (ofSubset X A hA).avoiding r = X \ A := by
  have hrS : r ∉ X \ A := fun h ↦ (mem_sdiff.mp h).2 hrA
  simp [avoiding_def, hrA, hrS]

@[simp]
theorem avoiding_emptySplit {r : α} (hr : r ∈ X) : (emptySplit X).avoiding r = ∅ := by
  rw [emptySplit_def, avoiding_ofSubset_of_notMem (empty_subset X) hr (notMem_empty r)]

/-- If `r ∈ X`, then `r ∉ s.avoiding r`. -/
theorem notMem_avoiding {s : Split X} {r : α} (hr : r ∈ X) : r ∉ s.avoiding r := by
  rcases s.isSplit with ⟨A, hA, hs⟩
  have hs' : s = ofSubset X A hA := Split.ext hs
  rw [hs']
  by_cases hrA : r ∈ A
  · rw [avoiding_ofSubset_of_mem hA hrA]
    exact fun h ↦ (mem_sdiff.mp h).2 hrA
  · rw [avoiding_ofSubset_of_notMem hA hr hrA]
    exact hrA

/-- If `r ∈ X`, then `s.avoiding r ⊆ X.erase r`. -/
theorem avoiding_subset_erase {s : Split X} {r : α} (hr : r ∈ X) :
    s.avoiding r ⊆ X.erase r := by
  rcases s.isSplit with ⟨A, hA, hs⟩
  have hs' : s = ofSubset X A hA := Split.ext hs
  rw [hs']
  by_cases hrA : r ∈ A
  · rw [avoiding_ofSubset_of_mem hA hrA]
    exact subset_erase.mpr ⟨sdiff_subset, fun h ↦ (mem_sdiff.mp h).2 hrA⟩
  · rw [avoiding_ofSubset_of_notMem hA hr hrA]
    exact subset_erase.mpr ⟨hA, hrA⟩

/-- If `r ∈ X`, then `s.avoiding r ⊆ X`. -/
theorem avoiding_subset {s : Split X} {r : α} (hr : r ∈ X) : s.avoiding r ⊆ X :=
  (avoiding_subset_erase hr).trans (erase_subset r X)

/-- If `r ∈ X`, then `s.avoiding r ∈ s.parts`. -/
theorem avoiding_mem_parts {s : Split X} {r : α} (hr : r ∈ X) : s.avoiding r ∈ s.parts := by
  rcases s.isSplit with ⟨A, hA, hs⟩
  have hs' : s = ofSubset X A hA := Split.ext hs
  rw [hs']
  by_cases hrA : r ∈ A
  · rw [avoiding_ofSubset_of_mem hA hrA, parts_ofSubset, Sym2.mem_iff]
    exact Or.inr rfl
  · rw [avoiding_ofSubset_of_notMem hA hr hrA, parts_ofSubset, Sym2.mem_iff]
    exact Or.inl rfl

/-- If `r ∈ X`, reconstructing a split from `s.avoiding r` recovers `s`. -/
@[simp]
theorem ofSubset_avoiding {s : Split X} {r : α} (hr : r ∈ X) :
    ofSubset X (s.avoiding r) (avoiding_subset hr) = s := by
  rcases s.isSplit with ⟨A, hA, hs⟩
  have hs' : s = ofSubset X A hA := Split.ext hs
  subst hs'
  by_cases hrA : r ∈ A
  · simp only [avoiding_ofSubset_of_mem hA hrA]
    exact ofSubset_sdiff X A hA
  · simp [avoiding_ofSubset_of_notMem hA hr hrA]

/-- If `r ∈ X`, the size of `s` equals `min #(s.avoiding r) (#X - #(s.avoiding r))`. -/
theorem size_eq_min_avoiding {s : Split X} {r : α} (hr : r ∈ X) :
    s.size = min #(s.avoiding r) (#X - #(s.avoiding r)) := by
  conv_lhs => rw [← ofSubset_avoiding (s := s) hr]
  rw [size_ofSubset, card_sdiff_of_subset (avoiding_subset hr)]

/-- For a fixed root `r ∈ X`, the map `s ↦ s.avoiding r` is injective on `Split X`. -/
theorem avoiding_injective {r : α} (hr : r ∈ X) :
    Injective (fun s : Split X ↦ s.avoiding r) := by
  intro s₁ s₂ h
  have h₁ : s₁ = ofSubset X (s₁.avoiding r) (avoiding_subset hr) := (ofSubset_avoiding hr).symm
  have h₂ : s₂ = ofSubset X (s₂.avoiding r) (avoiding_subset hr) := (ofSubset_avoiding hr).symm
  rw [h₁, h₂]
  ext
  simp [h]

/-- For a fixed root `r ∈ X`, `s₁.avoiding r = s₂.avoiding r` iff `s₁ = s₂`. -/
theorem avoiding_inj {r : α} (hr : r ∈ X) {s₁ s₂ : Split X} :
    s₁.avoiding r = s₂.avoiding r ↔ s₁ = s₂ :=
  (avoiding_injective hr).eq_iff

/-- For `r ∈ X` and `A ⊆ X.erase r`, `s.avoiding r = A` iff `s = ofSubset X A _`. -/
theorem avoiding_eq_iff {r : α} (hr : r ∈ X) {s : Split X} {A : Finset α}
    (hA : A ⊆ X.erase r) :
    s.avoiding r = A ↔ s = ofSubset X A (hA.trans (erase_subset r X)) := by
  have hrA : r ∉ A := fun h ↦ (mem_erase.mp (hA h)).1 rfl
  constructor
  · intro h
    apply avoiding_injective hr
    dsimp only
    rw [h, avoiding_ofSubset_of_notMem (hA.trans (erase_subset r X)) hr hrA]
  · intro h
    rw [h, avoiding_ofSubset_of_notMem (hA.trans (erase_subset r X)) hr hrA]

/-- For a root `r ∈ X`, splits of `X` correspond bijectively to subsets of `X.erase r`. -/
def avoidingEquiv {r : α} (hr : r ∈ X) : Split X ≃ (X.erase r).powerset where
  toFun s := ⟨s.avoiding r, mem_powerset.mpr (avoiding_subset_erase hr)⟩
  invFun A := ofSubset X A.val (mem_powerset.mp A.property |>.trans (erase_subset r X))
  left_inv s := ofSubset_avoiding hr
  right_inv A := by
    ext x
    have hAsub : A.val ⊆ X.erase r := mem_powerset.mp A.property
    have hAX : A.val ⊆ X := hAsub.trans (erase_subset r X)
    have hrA : r ∉ A.val := fun h ↦ (mem_erase.mp (hAsub h)).1 rfl
    simp [avoiding_ofSubset_of_notMem hAX hr hrA]

@[simp]
theorem avoidingEquiv_apply {r : α} (hr : r ∈ X) (s : Split X) :
    (avoidingEquiv hr s).val = s.avoiding r := by rfl

@[simp]
theorem avoidingEquiv_symm_apply {r : α} (hr : r ∈ X) (A : (X.erase r).powerset) :
    (avoidingEquiv hr).symm A =
      ofSubset X A.val ((mem_powerset.mp A.property).trans (erase_subset r X)) := by rfl

/-- The empty ambient set admits a unique split (`∅ | ∅`). -/
instance instSubsingletonSplitEmpty : Subsingleton (Split (∅ : Finset α)) where
  allEq s₁ s₂ := by
    rcases s₁.isSplit with ⟨A₁, hA₁, hs₁⟩
    rcases s₂.isSplit with ⟨A₂, hA₂, hs₂⟩
    rw [subset_empty] at hA₁ hA₂
    subst hA₁; subst hA₂
    ext; rw [hs₁, hs₂]

/-- Finite enumeration of splits on a finite ambient set `X`. -/
noncomputable instance instFintypeSplit : Fintype (Split X) := by
  by_cases hX : X.Nonempty
  · exact Fintype.ofEquiv (X.erase hX.choose).powerset (avoidingEquiv hX.choose_spec).symm
  · rw [not_nonempty_iff_eq_empty] at hX
    subst hX
    exact Fintype.ofSubsingleton (emptySplit ∅)

/-- The number of splits of a finite set `X` is `2 ^ (#X - 1)` when `X` is nonempty and `1`
when `X` is empty. -/
theorem card_split (X : Finset α) :
    Fintype.card (Split X) = if X.Nonempty then 2 ^ (#X - 1) else 1 := by
  split_ifs with hX
  · rcases hX with ⟨r, hr⟩
    rw [Fintype.card_congr (avoidingEquiv hr), Fintype.card_coe, card_powerset,
      card_erase_of_mem hr]
  · rw [not_nonempty_iff_eq_empty] at hX
    subst hX
    let _ : Unique (Split (∅ : Finset α)) := ⟨⟨emptySplit ∅⟩, fun s ↦ Subsingleton.elim s _⟩
    exact Fintype.card_unique

private lemma restrict_isSplit {Y : Finset α} (hY : Y ⊆ X) (s : Split X) :
    ∃ B ⊆ Y, s.parts.map (· ∩ Y) = s(B, Y \ B) := by
  rcases s.isSplit with ⟨A, _, hs⟩
  refine ⟨A ∩ Y, inter_subset_right, ?_⟩
  rw [hs, Sym2.map_mk]
  congr 1
  ext x
  simp only [mem_inter, mem_sdiff]
  exact ⟨fun ⟨⟨_, hnx⟩, hy⟩ ↦ ⟨hy, fun h ↦ hnx h.1⟩,
    fun ⟨hy, hnx⟩ ↦ ⟨⟨hY hy, fun h ↦ hnx ⟨h, hy⟩⟩, hy⟩⟩

/-- Restrict a split `s` of `X` to a subset `Y ⊆ X` by intersecting each part with `Y`. -/
def restrict {Y : Finset α} (hY : Y ⊆ X) (s : Split X) : Split Y where
  parts := s.parts.map (· ∩ Y)
  isSplit := restrict_isSplit hY s

@[simp]
theorem parts_restrict {Y : Finset α} (hY : Y ⊆ X) (s : Split X) :
    (s.restrict hY).parts = s.parts.map (· ∩ Y) := by rfl

/-- Definitional unfolding of `Split.restrict`. -/
lemma restrict_def {Y : Finset α} (hY : Y ⊆ X) (s : Split X) :
    s.restrict hY =
      ⟨s.parts.map (· ∩ Y), (parts_restrict hY s).symm ▸ (s.restrict hY).isSplit⟩ := by
  exact Split.ext rfl

@[simp]
theorem restrict_ofSubset {Y : Finset α} (hY : Y ⊆ X) {A : Finset α} (hA : A ⊆ X) :
    (ofSubset X A hA).restrict hY = ofSubset Y (A ∩ Y) inter_subset_right := by
  apply Split.ext
  simp only [parts_restrict, parts_ofSubset, Sym2.map_mk]
  rw [Sym2.eq_iff]
  refine Or.inl ⟨rfl, ?_⟩
  ext x
  simp only [mem_inter, mem_sdiff]
  exact ⟨fun ⟨⟨_, hnx⟩, hy⟩ ↦ ⟨hy, fun h ↦ hnx h.1⟩,
    fun ⟨hy, hnx⟩ ↦ ⟨⟨hY hy, fun h ↦ hnx ⟨h, hy⟩⟩, hy⟩⟩

@[simp]
theorem restrict_self (s : Split X) : s.restrict Subset.rfl = s := by
  rcases s.isSplit with ⟨A, hA, hs⟩
  have hs' : s = ofSubset X A hA := Split.ext hs
  subst hs'
  apply Split.ext
  simp [inter_eq_left.mpr hA]

/-- Restricting a split to `Y ⊆ X` and then to `Z ⊆ Y` equals restricting directly to `Z`. -/
theorem restrict_restrict {Y Z : Finset α} (hY : Y ⊆ X) (hZ : Z ⊆ Y) (s : Split X) :
    (s.restrict hY).restrict hZ = s.restrict (hZ.trans hY) := by
  rcases s.isSplit with ⟨A, hA, hs⟩
  have hs' : s = ofSubset X A hA := Split.ext hs
  subst hs'
  apply Split.ext
  simp [inter_assoc, inter_eq_right.mpr hZ]

/-- If `s'` is a split of `X.erase x` written as `A' | B'`, then the splits `s` of `X`
restricting to `s'` are precisely `(insert x A') | B'` and `A' | (insert x B')`. -/
theorem restrict_erase_eq_iff {x : α} (hx : x ∈ X) (s : Split X)
    {A' : Finset α} (hA' : A' ⊆ X.erase x) :
    s.restrict (erase_subset x X) = ofSubset (X.erase x) A' hA' ↔
      s = ofSubset X (insert x A') (insert_subset hx (hA'.trans (erase_subset x X))) ∨
      s = ofSubset X A' (hA'.trans (erase_subset x X)) := by
  rcases s.isSplit with ⟨A, hA, hs⟩
  have hs' : s = ofSubset X A hA := Split.ext hs
  rw [hs', restrict_ofSubset, ofSubset_eq_ofSubset_iff, ofSubset_eq_ofSubset_iff,
    ofSubset_eq_ofSubset_iff]
  have hxA' : x ∉ A' := fun h ↦ (mem_erase.mp (hA' h)).1 rfl
  constructor
  · rintro (h | h)
    · by_cases hxA : x ∈ A
      · refine Or.inl (Or.inl ?_)
        rw [← h]
        ext y
        simp only [mem_insert, mem_inter, mem_erase]
        exact ⟨fun hy ↦ if hxy : y = x then Or.inl hxy else Or.inr ⟨hy, hxy, hA hy⟩,
          fun hy ↦ hy.elim (fun hxy ↦ hxy ▸ hxA) (fun ⟨hyA, _⟩ ↦ hyA)⟩
      · refine Or.inr (Or.inl ?_)
        rw [← h]
        ext y
        simp only [mem_inter, mem_erase]
        exact ⟨fun hyA ↦ ⟨hyA, fun hyx ↦ hxA (hyx ▸ hyA), hA hyA⟩, fun ⟨hyA, _⟩ ↦ hyA⟩
    · by_cases hxA : x ∈ A
      · refine Or.inr (Or.inr ?_)
        ext y
        simp only [mem_sdiff]
        constructor
        · intro hyA
          by_cases hyx : y = x
          · subst hyx; exact ⟨hx, hxA'⟩
          · have hy1 : y ∈ A ∩ X.erase x := mem_inter.mpr ⟨hyA, mem_erase.mpr ⟨hyx, hA hyA⟩⟩
            rw [h] at hy1
            exact ⟨erase_subset x X (mem_sdiff.mp hy1).1, (mem_sdiff.mp hy1).2⟩
        · rintro ⟨hyX, hyA'⟩
          by_cases hyx : y = x
          · exact hyx ▸ hxA
          · have hy1 : y ∈ (X.erase x) \ A' :=
              mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyx, hyX⟩, hyA'⟩
            rw [← h] at hy1
            exact (mem_inter.mp hy1).1
      · refine Or.inl (Or.inr ?_)
        ext y
        simp only [mem_sdiff, mem_insert]
        constructor
        · intro hyA
          have hyne : y ≠ x := fun hyx ↦ hxA (hyx ▸ hyA)
          have hy1 : y ∈ A ∩ X.erase x := mem_inter.mpr ⟨hyA, mem_erase.mpr ⟨hyne, hA hyA⟩⟩
          rw [h] at hy1
          exact ⟨erase_subset x X (mem_sdiff.mp hy1).1, fun hc ↦ by
            rcases hc with rfl | hyA'
            · exact hyne rfl
            · exact (mem_sdiff.mp hy1).2 hyA'⟩
        · rintro ⟨hyX, hny⟩
          have hyne : y ≠ x := fun hyx ↦ hny (Or.inl hyx)
          have hyA' : y ∉ A' := fun hyA' ↦ hny (Or.inr hyA')
          have hy1 : y ∈ (X.erase x) \ A' := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hyne, hyX⟩, hyA'⟩
          rw [← h] at hy1
          exact (mem_inter.mp hy1).1
  · rintro ((rfl | rfl) | (rfl | rfl))
    · refine Or.inl ?_
      ext y
      simp only [mem_inter, mem_insert, mem_erase]
      exact ⟨fun ⟨hy, hyne, _⟩ ↦ hy.resolve_left hyne,
        fun hyA' ↦ ⟨Or.inr hyA', fun hyx ↦ hxA' (hyx ▸ hyA'), erase_subset x X (hA' hyA')⟩⟩
    · refine Or.inr ?_
      ext y
      simp only [mem_inter, mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨⟨hyX, hny⟩, hyne, _⟩
        exact ⟨⟨hyne, hyX⟩, fun hyA' ↦ hny (Or.inr hyA')⟩
      · rintro ⟨⟨hyne, hyX⟩, hyA'⟩
        refine ⟨⟨hyX, ?_⟩, hyne, hyX⟩
        rintro (rfl | hy)
        · exact hyne rfl
        · exact hyA' hy
    · refine Or.inl ?_
      ext y
      simp only [mem_inter, mem_erase]
      exact ⟨fun ⟨hyA', _⟩ ↦ hyA', fun hyA' ↦ ⟨hyA', fun h ↦ hxA' (h ▸ hyA'),
        erase_subset x X (hA' hyA')⟩⟩
    · refine Or.inr ?_
      ext y
      simp only [mem_inter, mem_sdiff, mem_erase]
      exact ⟨fun ⟨⟨hyX, hyA'⟩, hyne, _⟩ ↦ ⟨⟨hyne, hyX⟩, hyA'⟩,
        fun ⟨⟨hyne, hyX⟩, hyA'⟩ ↦ ⟨⟨hyX, hyA'⟩, hyne, hyX⟩⟩

/-- When `X.erase x` is nonempty (i.e. `#X ≥ 2`), the two lifts of a split `A' | B'` of
`X.erase x` to `X` are distinct. -/
theorem ofSubset_insert_ne_ofSubset {x : α} (hx : x ∈ X) (hne : (X.erase x).Nonempty)
    {A' : Finset α} (hA' : A' ⊆ X.erase x) :
    ofSubset X (insert x A') (insert_subset hx (hA'.trans (erase_subset x X))) ≠
      ofSubset X A' (hA'.trans (erase_subset x X)) := by
  intro heq
  rw [ofSubset_eq_ofSubset_iff] at heq
  have hxA' : x ∉ A' := fun h ↦ (mem_erase.mp (hA' h)).1 rfl
  rcases heq with h | h
  · exact hxA' (h ▸ mem_insert_self x A')
  · rcases hne with ⟨y, hy⟩
    by_cases hyA' : y ∈ A'
    · have : y ∈ X \ A' := h ▸ mem_insert_of_mem hyA'
      exact (mem_sdiff.mp this).2 hyA'
    · have : y ∈ X \ A' := mem_sdiff.mpr ⟨erase_subset x X hy, hyA'⟩
      rw [← h, mem_insert] at this
      rcases this with rfl | hyA''
      · exact (mem_erase.mp hy).1 rfl
      · exact hyA' hyA''

private lemma transport_isSplit {X : Finset α} {β : Type*} [DecidableEq β] {Y : Finset β}
    (e : ↥X ≃ ↥Y) (s : Split X) :
    ∃ B ⊆ Y,
      (s.parts.map fun A ↦ (X.attach.filter (fun x ↦ x.val ∈ A)).image (fun x ↦ (e x).val)) =
        s(B, Y \ B) := by
  rcases s.isSplit with ⟨A, _, hs⟩
  refine ⟨(X.attach.filter (fun x ↦ x.val ∈ A)).image (fun x ↦ (e x).val), ?_, ?_⟩
  · intro y hy
    rcases mem_image.mp hy with ⟨x, _, rfl⟩
    exact (e x).property
  · rw [hs, Sym2.map_mk]
    congr 1
    ext y
    simp only [mem_sdiff, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, haX, has, rfl⟩
      refine ⟨(e ⟨a, haX⟩).property, ?_⟩
      rintro ⟨b, hbX, hbA, hbe⟩
      have hba : (⟨b, hbX⟩ : ↥X) = ⟨a, haX⟩ := e.injective (Subtype.ext hbe)
      exact has.2 (by rw [← Subtype.mk.inj hba]; exact hbA)
    · rintro ⟨hyY, hny⟩
      let x : ↥X := e.symm ⟨y, hyY⟩
      refine ⟨x.val, x.property, ⟨x.property, fun hxA ↦ hny ⟨x.val, x.property, hxA, by simp [x]⟩⟩,
        by simp [x]⟩

/-- Transport a split along a bijection between subtypes `↥X ≃ ↥Y`. -/
def transport {X : Finset α} {β : Type*} [DecidableEq β] {Y : Finset β}
    (e : ↥X ≃ ↥Y) (s : Split X) : Split Y where
  parts := s.parts.map fun A ↦ (X.attach.filter (fun x ↦ x.val ∈ A)).image (fun x ↦ (e x).val)
  isSplit := transport_isSplit e s

@[simp]
theorem parts_transport {X : Finset α} {β : Type*} [DecidableEq β] {Y : Finset β}
    (e : ↥X ≃ ↥Y) (s : Split X) :
    (s.transport e).parts =
      s.parts.map fun A ↦ (X.attach.filter (fun x ↦ x.val ∈ A)).image (fun x ↦ (e x).val) := by
  rfl

/-- Definitional unfolding of `Split.transport`. -/
lemma transport_def {X : Finset α} {β : Type*} [DecidableEq β] {Y : Finset β}
    (e : ↥X ≃ ↥Y) (s : Split X) :
    s.transport e =
      ⟨s.parts.map fun A ↦ (X.attach.filter (fun x ↦ x.val ∈ A)).image (fun x ↦ (e x).val),
        (parts_transport e s).symm ▸ (s.transport e).isSplit⟩ := by
  exact Split.ext rfl

@[simp]
theorem transport_ofSubset {X : Finset α} {β : Type*} [DecidableEq β] {Y : Finset β}
    (e : ↥X ≃ ↥Y) {A : Finset α} (hA : A ⊆ X) :
    (ofSubset X A hA).transport e =
      ofSubset Y ((X.attach.filter (fun x ↦ x.val ∈ A)).image (fun x ↦ (e x).val))
        (fun y hy ↦ by rcases mem_image.mp hy with ⟨x, _, rfl⟩; exact (e x).property) := by
  apply Split.ext
  simp only [parts_transport, parts_ofSubset, Sym2.map_mk]
  rw [Sym2.eq_iff]
  refine Or.inl ⟨rfl, ?_⟩
  ext y
  simp only [mem_sdiff, mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨a, haX, has, rfl⟩
    refine ⟨(e ⟨a, haX⟩).property, ?_⟩
    rintro ⟨b, hbX, hbA, hbe⟩
    have hba : (⟨b, hbX⟩ : ↥X) = ⟨a, haX⟩ := e.injective (Subtype.ext hbe)
    exact has.2 (by rw [← Subtype.mk.inj hba]; exact hbA)
  · rintro ⟨hyY, hny⟩
    let x : ↥X := e.symm ⟨y, hyY⟩
    refine ⟨x.val, x.property, ⟨x.property, fun hxA ↦ hny ⟨x.val, x.property, hxA, by simp [x]⟩⟩,
      by simp [x]⟩

/-- Transport a split along `e.symm` after `e` recovers the original split. -/
@[simp]
theorem transport_symm_transport {X : Finset α} {β : Type*} [DecidableEq β] {Y : Finset β}
    (e : ↥X ≃ ↥Y) (s : Split X) :
    (s.transport e).transport e.symm = s := by
  rcases s.isSplit with ⟨A, hA, hs⟩
  have hs' : s = ofSubset X A hA := Split.ext hs
  rw [hs', transport_ofSubset, transport_ofSubset]
  congr 1
  ext x
  simp only [mem_image, mem_filter, mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨y, hyY, ⟨a, haX, haA, hya⟩, rfl⟩
    have hay : (e.symm ⟨y, hyY⟩).val = a := by
      have : (⟨y, hyY⟩ : ↥Y) = e ⟨a, haX⟩ := Subtype.ext hya.symm
      rw [this, Equiv.symm_apply_apply]
    rw [hay]; exact haA
  · intro hxA
    refine ⟨(e ⟨x, hA hxA⟩).val, (e ⟨x, hA hxA⟩).property, ⟨x, hA hxA, hxA, rfl⟩, ?_⟩
    simp

/-- Transporting a split along a bijection `↥X ≃ ↥Y` preserves its size. -/
@[simp]
theorem size_transport {X : Finset α} {β : Type*} [DecidableEq β] {Y : Finset β}
    (e : ↥X ≃ ↥Y) (s : Split X) :
    (s.transport e).size = s.size := by
  rcases s.isSplit with ⟨A, hA, hs⟩
  have hs' : s = ofSubset X A hA := Split.ext hs
  rw [hs', transport_ofSubset, size_ofSubset, size_ofSubset]
  have hinj : Injective (fun x : ↥X ↦ (e x).val) :=
    fun x₁ x₂ h ↦ e.injective (Subtype.ext h)
  have hsub : ((X.attach.filter (fun x ↦ x.val ∈ A)).image (fun x ↦ (e x).val)) ⊆ Y :=
    fun y hy ↦ by rcases mem_image.mp hy with ⟨x, _, rfl⟩; exact (e x).property
  have hcardA : #((X.attach.filter (fun x ↦ x.val ∈ A)).image (fun x ↦ (e x).val)) = #A := by
    rw [card_image_of_injective _ hinj]
    refine card_bij (fun x _ ↦ x.val) (fun x hx ↦ (mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun a ha ↦ ⟨⟨a, hA ha⟩, by simp [ha], rfl⟩)
  have hcardY : #Y = #X := by
    simpa [Fintype.card_coe] using (Fintype.card_congr e).symm
  have h1 := card_sdiff_add_card_eq_card hsub
  have h2 := card_sdiff_add_card_eq_card hA
  omega

/-- Bijection between `Split X` and `Split Y` induced by `e : ↥X ≃ ↥Y`. -/
def mapEquiv {X : Finset α} {β : Type*} [DecidableEq β] {Y : Finset β}
    (e : ↥X ≃ ↥Y) : Split X ≃ Split Y where
  toFun := transport e
  invFun := transport e.symm
  left_inv := transport_symm_transport e
  right_inv := transport_symm_transport e.symm

@[simp]
theorem mapEquiv_apply {X : Finset α} {β : Type*} [DecidableEq β] {Y : Finset β}
    (e : ↥X ≃ ↥Y) (s : Split X) :
    mapEquiv e s = s.transport e := by rfl

@[simp]
theorem mapEquiv_symm_apply {X : Finset α} {β : Type*} [DecidableEq β] {Y : Finset β}
    (e : ↥X ≃ ↥Y) (s : Split Y) :
    (mapEquiv e).symm s = s.transport e.symm := by rfl

end Basic

end Split

end

end Finset
