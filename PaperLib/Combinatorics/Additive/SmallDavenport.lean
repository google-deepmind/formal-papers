module

public import PaperLib.Combinatorics.Additive.GaoConstant
public import PaperLib.GroupTheory.FiniteAbelian.Davenport
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.Combinatorics.Additive.CyclicGaoInverse
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Units

/-!
# Small and Large Davenport Constants, Product-One-Free Sequences, and Extremal Characterization

This module develops the general multiplicative theory of subsequence product sets `Σ_k(S)` and
`Σ(S)`, product-one-free sequences, minimal product-one sequences (atoms), the small and large
Davenport constants `d(G)` and `D(G)` for finite groups, the Gao–Zhuang maximal product-one support
lemma for finite abelian groups, and the cyclic extremal inverse characterization of
product-one-free sequences of length `|G| - 1`.

Building on `PaperLib.Combinatorics.Additive.GaoConstant`, for a multiset `S` over a monoid `G`:
- `S.subseqProdSetOfCard k` is the set `Σ_k(S)` of products of orderings of `k`-element
  submultisets of `S`;
- `S.subseqProdSet` is the set `Σ(S)` of products of orderings of nonempty submultisets of `S`;
- `S.IsProdOneFree` asserts `1 ∉ S.subseqProdSet`;
- `S.IsMinimalProdOne` asserts that `S` is a nonempty product-one sequence admitting no proper
  factorization `S = U + V` into two nonempty product-one sequences.

For a finite group `G`, the small Davenport constant `Group.smallDavenport G` is the maximum
cardinality of a product-one-free multiset over `G`, while the large Davenport constant
`Group.largeDavenport G` is the maximum cardinality of a minimal product-one multiset over `G`.

## Main declarations

- `Multiset.subseqProdSetOfCard`, `Multiset.subseqProdSetOfCard_def`,
  `Multiset.mem_subseqProdSetOfCard`, `Multiset.subseqProdSetOfCard_zero`,
  `Multiset.subseqProdSetOfCard_self`, `Multiset.subseqProdSetOfCard_eq_empty_of_lt`,
  `Multiset.subseqProdSetOfCard_mono`, `Multiset.prodSet_subset_subseqProdSetOfCard`,
  `Multiset.subseqProdSetOfCard_map`, `Multiset.subseqProdSetOfCard_map_mulEquiv`,
  `Multiset.mul_mem_subseqProdSetOfCard_add`
- `Multiset.subseqProdSet`, `Multiset.subseqProdSet_def`, `Multiset.mem_subseqProdSet`,
  `Multiset.subseqProdSet_eq_biUnion_card`, `Multiset.subseqProdSet_zero`,
  `Multiset.subseqProdSet_singleton`, `Multiset.prodSet_subset_subseqProdSet`,
  `Multiset.subseqProdSetOfCard_subset_subseqProdSet`, `Multiset.subseqProdSet_mono`,
  `Multiset.subseqProdSet_map`, `Multiset.subseqProdSet_map_mulEquiv`,
  `Multiset.mul_mem_subseqProdSet_add`
- `Multiset.IsProdOneFree`, `Multiset.isProdOneFree_def`, `Multiset.isProdOneFree_iff`,
  `Multiset.isProdOneFree_iff_forall_subseq`, `Multiset.isProdOneFree_zero`,
  `Multiset.isProdOneFree_singleton`, `Multiset.IsProdOneFree.mono`,
  `Multiset.IsProdOneFree.not_isProdOne_of_ne_zero`, `Multiset.IsProdOneFree.ne_one_of_mem`,
  `Multiset.IsProdOneFree.of_map`, `Multiset.isProdOneFree_map_iff_of_injective`,
  `Multiset.isProdOneFree_map_mulEquiv_iff`, `Multiset.IsProdOneFree.card_lt_natCard`,
  `Multiset.isProdOneFree_ofList_iff_isOneProdFree`
- `Multiset.IsMinimalProdOne`, `Multiset.isMinimalProdOne_def`, `Multiset.isMinimalProdOne_iff`,
  `Multiset.IsMinimalProdOne.ne_zero`, `Multiset.IsMinimalProdOne.isProdOne`,
  `Multiset.IsMinimalProdOne.card_pos`, `Multiset.IsMinimalProdOne.not_isProdOne_of_lt`,
  `Multiset.isMinimalProdOne_map_iff_of_injective`,
  `Multiset.isMinimalProdOne_map_mulEquiv_iff`, `Multiset.IsMinimalProdOne.card_le_natCard`,
  `Multiset.IsProdOne.exists_minimalProdOne_list`, `Multiset.exists_max_card_isProdOne_subseq`
- `Group.smallDavenport`, `Group.smallDavenport_def`,
  `Group.card_le_smallDavenport_of_isProdOneFree`, `Group.exists_isProdOneFree_smallDavenport`,
  `Group.not_isProdOneFree_of_smallDavenport_lt`, `Group.smallDavenport_le_iff`,
  `Group.le_smallDavenport_iff`, `Group.smallDavenport_eq_iff`,
  `Group.smallDavenport_le_card_sub_one`, `Group.smallDavenport_congr`,
  `Group.smallDavenport_add_one_eq_davenportConstant`,
  `Group.smallDavenport_eq_card_sub_one_of_isCyclic`
- `Group.largeDavenport`, `Group.largeDavenport_def`,
  `Group.card_le_largeDavenport_of_isMinimalProdOne`,
  `Group.exists_isMinimalProdOne_largeDavenport`, `Group.largeDavenport_pos`,
  `Group.smallDavenport_add_one_le_largeDavenport`, `Group.largeDavenport_le_card`,
  `Group.smallDavenport_add_one_eq_largeDavenport_of_commGroup`,
  `Group.largeDavenport_eq_card_of_isCyclic`, `Group.largeDavenport_congr`
- `Multiset.mem_sub_of_max_card_isProdOne`, `Multiset.one_le_count_sub_of_max_card_isProdOne`,
  `Multiset.exists_replicate_pow_of_isProdOneFree_isCyclic`,
  `Multiset.isProdOneFree_card_sub_one_iff_of_isCyclic`
- `Group.smallDavenport_multiplicative_zmod4`, `Group.largeDavenport_multiplicative_zmod4`,
  `Multiset.exists_isProdOneFree_zmod4`, `Multiset.exists_not_isProdOneFree_zmod4`,
  `Multiset.exists_isMinimalProdOne_zmod4`, `Multiset.exists_not_isMinimalProdOne_zmod4`,
  `Multiset.isProdOneFree_dihedral_three_reflections`,
  `Multiset.isMinimalProdOne_dihedral_three_witness`,
  `Group.three_le_smallDavenport_dihedral_three`,
  `Group.smallDavenport_add_one_le_largeDavenport_dihedral_three`

## References

* Guoqing Wang, Yang Zhao, *On Bass' conjecture of the small Davenport constant*,
  arXiv:2502.13409 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace Multiset

section Helpers

private lemma exists_le_of_le_map {α β : Type*} (f : α → β) {S : Multiset α} {T' : Multiset β}
    (h : T' ≤ S.map f) : ∃ T ≤ S, T.map f = T' := by
  classical
  induction T' using Multiset.induction_on generalizing S with
  | empty => exact ⟨0, zero_le S, map_zero f⟩
  | cons b T' ih =>
    rcases mem_map.mp (mem_of_le h (mem_cons_self b T')) with ⟨a, ha, rfl⟩
    rcases exists_cons_of_mem ha with ⟨S₁, rfl⟩
    rw [map_cons, cons_le_cons_iff] at h
    rcases ih h with ⟨T₁, hT₁, hmap⟩
    exact ⟨a ::ₘ T₁, cons_le_cons a hT₁, by simp [hmap]⟩

private lemma exists_submultiset_card_eq {α : Type*} {S : Multiset α} {k : ℕ} (hk : k ≤ S.card) :
    ∃ T ≤ S, T.card = k := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep S
  have hkl : k ≤ l.length := hk
  exact ⟨(l.take k : List α), coe_le.mpr ((List.take_sublist k l).subperm),
    by simp [List.length_take, Nat.min_eq_left hkl]⟩

private lemma list_take_append_extract {α : Type*} (l : List α) {i j : ℕ}
    (hij : i < j) (hj : j ≤ l.length) :
    ∃ m : List α, m ≠ [] ∧ m.length = j - i ∧ l.take j = l.take i ++ m ∧
      (m : Multiset α) ≤ (l : Multiset α) := by
  let m := (l.drop i).take (j - i)
  have hlen : m.length = j - i := by
    simp [m, List.length_take, List.length_drop]
    omega
  have hmne : m ≠ [] := by
    intro h
    have : m.length = 0 := by simp [h]
    omega
  have hsplit : l.take j = l.take i ++ m := by
    have h1 : l.take i ++ l.drop i = l := List.take_append_drop i l
    have h2 : (l.take i ++ l.drop i).take j = l.take j := congrArg (List.take j) h1
    rw [List.take_append, List.take_take, Nat.min_eq_right hij.le,
      List.length_take, Nat.min_eq_left (hij.le.trans hj)] at h2
    exact h2.symm
  have hsub : List.Sublist m l :=
    (List.take_sublist (j - i) (l.drop i)).trans (List.drop_sublist i l)
  exact ⟨m, hmne, hlen, hsplit, coe_le.mpr hsub.subperm⟩

end Helpers

/-! ### 1. Subsequence product sets, product-one-free, and minimal product-one sequences -/

section SubseqProdSet

variable {G H F : Type*} [Monoid G] [Monoid H]

/-- The set `Σ_k(S)` of all products of orderings of `k`-element submultisets of `S` in a
monoid `G`. -/
def subseqProdSetOfCard (k : ℕ) (S : Multiset G) : Set G :=
  { g | ∃ T ≤ S, T.card = k ∧ g ∈ T.prodSet }

theorem subseqProdSetOfCard_def (k : ℕ) (S : Multiset G) :
    S.subseqProdSetOfCard k = { g | ∃ T ≤ S, T.card = k ∧ g ∈ T.prodSet } :=
  rfl

@[simp, grind =]
theorem mem_subseqProdSetOfCard {k : ℕ} {S : Multiset G} {g : G} :
    g ∈ S.subseqProdSetOfCard k ↔ ∃ T ≤ S, T.card = k ∧ g ∈ T.prodSet :=
  Iff.rfl

@[simp]
theorem subseqProdSetOfCard_zero (S : Multiset G) : S.subseqProdSetOfCard 0 = {1} := by
  ext g
  simp only [mem_subseqProdSetOfCard, card_eq_zero, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨_, _, rfl, hg⟩; simpa using hg,
    fun hg ↦ ⟨0, zero_le S, rfl, by simp [hg]⟩⟩

@[simp]
theorem subseqProdSetOfCard_self (S : Multiset G) : S.subseqProdSetOfCard S.card = S.prodSet := by
  ext g
  simp only [mem_subseqProdSetOfCard]
  refine ⟨?_, fun hg ↦ ⟨S, le_rfl, rfl, hg⟩⟩
  rintro ⟨T, hTS, hcard, hg⟩
  have hEq : T = S := eq_of_le_of_card_le hTS hcard.ge
  rwa [← hEq]

theorem subseqProdSetOfCard_eq_empty_of_lt {k : ℕ} {S : Multiset G} (hk : S.card < k) :
    S.subseqProdSetOfCard k = ∅ := by
  ext g
  simp only [mem_subseqProdSetOfCard, Set.mem_empty_iff_false, iff_false]
  rintro ⟨T, hTS, hcard, -⟩
  have hle := card_le_card hTS
  omega

theorem subseqProdSetOfCard_mono {k : ℕ} {S₁ S₂ : Multiset G} (h : S₁ ≤ S₂) :
    S₁.subseqProdSetOfCard k ⊆ S₂.subseqProdSetOfCard k := by
  rintro g ⟨T, hTS, hcard, hg⟩
  exact ⟨T, hTS.trans h, hcard, hg⟩

theorem prodSet_subset_subseqProdSetOfCard {T S : Multiset G} (hTS : T ≤ S) :
    T.prodSet ⊆ S.subseqProdSetOfCard T.card :=
  fun _ hg ↦ ⟨T, hTS, rfl, hg⟩

theorem mul_mem_subseqProdSetOfCard_add {k₁ k₂ : ℕ} {S₁ S₂ : Multiset G} {g₁ g₂ : G}
    (hg₁ : g₁ ∈ S₁.subseqProdSetOfCard k₁) (hg₂ : g₂ ∈ S₂.subseqProdSetOfCard k₂) :
    g₁ * g₂ ∈ (S₁ + S₂).subseqProdSetOfCard (k₁ + k₂) := by
  rcases hg₁ with ⟨T₁, hT₁, hc₁, hp₁⟩
  rcases hg₂ with ⟨T₂, hT₂, hc₂, hp₂⟩
  exact ⟨T₁ + T₂, add_le_add hT₁ hT₂, by rw [card_add, hc₁, hc₂], mul_mem_prodSet_add hp₁ hp₂⟩

/-- The set `Σ(S)` of all products of orderings of nonempty submultisets of `S` in a monoid `G`. -/
def subseqProdSet (S : Multiset G) : Set G :=
  { g | ∃ T ≤ S, T ≠ 0 ∧ g ∈ T.prodSet }

theorem subseqProdSet_def (S : Multiset G) :
    S.subseqProdSet = { g | ∃ T ≤ S, T ≠ 0 ∧ g ∈ T.prodSet } :=
  rfl

@[simp, grind =]
theorem mem_subseqProdSet {S : Multiset G} {g : G} :
    g ∈ S.subseqProdSet ↔ ∃ T ≤ S, T ≠ 0 ∧ g ∈ T.prodSet :=
  Iff.rfl

theorem subseqProdSet_eq_biUnion_card (S : Multiset G) :
    S.subseqProdSet = ⋃ k ∈ Set.Icc 1 S.card, S.subseqProdSetOfCard k := by
  ext g
  simp only [mem_subseqProdSet, Set.mem_iUnion, Set.mem_Icc, mem_subseqProdSetOfCard]
  constructor
  · rintro ⟨T, hTS, hTne, hg⟩
    exact ⟨T.card, ⟨Nat.succ_le_of_lt (card_pos.mpr hTne), card_le_card hTS⟩, T, hTS, rfl, hg⟩
  · rintro ⟨k, ⟨hk1, _⟩, T, hTS, hcard, hg⟩
    exact ⟨T, hTS, card_pos.mp (by omega), hg⟩

@[simp]
theorem subseqProdSet_zero : (0 : Multiset G).subseqProdSet = ∅ := by
  ext g
  simp only [mem_subseqProdSet, le_zero, Set.mem_empty_iff_false, iff_false]
  rintro ⟨T, rfl, hne, -⟩
  exact hne rfl

@[simp]
theorem subseqProdSet_singleton (a : G) : ({a} : Multiset G).subseqProdSet = {a} := by
  ext g
  simp only [mem_subseqProdSet, le_singleton, Set.mem_singleton_iff]
  constructor
  · rintro ⟨T, rfl | rfl, hne, hg⟩
    · exact absurd rfl hne
    · simpa using hg
  · intro hg
    subst hg
    exact ⟨{g}, Or.inr rfl, singleton_ne_zero g, by simp⟩

theorem prodSet_subset_subseqProdSet {S : Multiset G} (hS : S ≠ 0) :
    S.prodSet ⊆ S.subseqProdSet :=
  fun _ hg ↦ ⟨S, le_rfl, hS, hg⟩

theorem subseqProdSetOfCard_subset_subseqProdSet {k : ℕ} (hk : 1 ≤ k) (S : Multiset G) :
    S.subseqProdSetOfCard k ⊆ S.subseqProdSet := by
  rintro g ⟨T, hTS, hcard, hg⟩
  exact ⟨T, hTS, card_pos.mp (by omega), hg⟩

theorem subseqProdSet_mono {S₁ S₂ : Multiset G} (h : S₁ ≤ S₂) :
    S₁.subseqProdSet ⊆ S₂.subseqProdSet := by
  rintro g ⟨T, hTS, hne, hg⟩
  exact ⟨T, hTS.trans h, hne, hg⟩

theorem mul_mem_subseqProdSet_add {S₁ S₂ : Multiset G} {g₁ g₂ : G}
    (hg₁ : g₁ ∈ S₁.subseqProdSet) (hg₂ : g₂ ∈ S₂.subseqProdSet) :
    g₁ * g₂ ∈ (S₁ + S₂).subseqProdSet := by
  rcases hg₁ with ⟨T₁, hT₁, hne₁, hp₁⟩
  rcases hg₂ with ⟨T₂, hT₂, _, hp₂⟩
  exact ⟨T₁ + T₂, add_le_add hT₁ hT₂, by simp [hne₁], mul_mem_prodSet_add hp₁ hp₂⟩

section Hom

variable [FunLike F G H] [MonoidHomClass F G H]

theorem subseqProdSetOfCard_map (f : F) (k : ℕ) (S : Multiset G) :
    (S.map f).subseqProdSetOfCard k = f '' S.subseqProdSetOfCard k := by
  ext h
  simp only [mem_subseqProdSetOfCard, Set.mem_image]
  constructor
  · rintro ⟨T', hT'S, hcard, hh⟩
    rcases exists_le_of_le_map f hT'S with ⟨T, hTS, rfl⟩
    rw [prodSet_map] at hh
    rcases hh with ⟨g, hg, rfl⟩
    exact ⟨g, ⟨T, hTS, by simpa using hcard, hg⟩, rfl⟩
  · rintro ⟨g, ⟨T, hTS, hcard, hg⟩, rfl⟩
    exact ⟨T.map f, map_le_map hTS, by simp [hcard], map_mem_prodSet f hg⟩

theorem subseqProdSet_map (f : F) (S : Multiset G) :
    (S.map f).subseqProdSet = f '' S.subseqProdSet := by
  ext h
  simp only [mem_subseqProdSet, Set.mem_image]
  constructor
  · rintro ⟨T', hT'S, hne, hh⟩
    rcases exists_le_of_le_map f hT'S with ⟨T, hTS, rfl⟩
    rw [prodSet_map] at hh
    rcases hh with ⟨g, hg, rfl⟩
    exact ⟨g, ⟨T, hTS, fun h0 ↦ hne (by simp [h0]), hg⟩, rfl⟩
  · rintro ⟨g, ⟨T, hTS, hne, hg⟩, rfl⟩
    exact ⟨T.map f, map_le_map hTS, fun h0 ↦ hne (map_eq_zero.mp h0), map_mem_prodSet f hg⟩

end Hom

@[simp]
theorem subseqProdSetOfCard_map_mulEquiv (e : G ≃* H) (k : ℕ) (S : Multiset G) :
    (S.map e).subseqProdSetOfCard k = e '' S.subseqProdSetOfCard k :=
  subseqProdSetOfCard_map e k S

@[simp]
theorem subseqProdSet_map_mulEquiv (e : G ≃* H) (S : Multiset G) :
    (S.map e).subseqProdSet = e '' S.subseqProdSet :=
  subseqProdSet_map e S

end SubseqProdSet

section ProdOneFree

variable {G H F : Type*} [Monoid G] [Monoid H]

/-- A multiset `S` over a monoid `G` is **product-one-free** if `1 ∉ S.subseqProdSet`, i.e., no
nonempty submultiset of `S` is a product-one sequence. -/
def IsProdOneFree (S : Multiset G) : Prop :=
  (1 : G) ∉ S.subseqProdSet

theorem isProdOneFree_def (S : Multiset G) : S.IsProdOneFree = ((1 : G) ∉ S.subseqProdSet) :=
  rfl

@[grind =]
theorem isProdOneFree_iff {S : Multiset G} : S.IsProdOneFree ↔ (1 : G) ∉ S.subseqProdSet :=
  Iff.rfl

theorem isProdOneFree_iff_forall_subseq {S : Multiset G} :
    S.IsProdOneFree ↔ ∀ T ≤ S, T ≠ 0 → ¬ T.IsProdOne := by
  simp only [isProdOneFree_iff, mem_subseqProdSet, isProdOne_def]
  push Not
  rfl

@[simp]
theorem isProdOneFree_zero : (0 : Multiset G).IsProdOneFree := by
  simp [isProdOneFree_def]

@[simp]
theorem isProdOneFree_singleton {a : G} : ({a} : Multiset G).IsProdOneFree ↔ a ≠ 1 := by
  simp [isProdOneFree_def, eq_comm]

theorem IsProdOneFree.mono {S₁ S₂ : Multiset G} (h : S₁ ≤ S₂) (hS₂ : S₂.IsProdOneFree) :
    S₁.IsProdOneFree :=
  fun h1 ↦ hS₂ (subseqProdSet_mono h h1)

theorem IsProdOneFree.not_isProdOne_of_ne_zero {S : Multiset G} (hS : S.IsProdOneFree)
    (hne : S ≠ 0) : ¬ S.IsProdOne :=
  isProdOneFree_iff_forall_subseq.mp hS S le_rfl hne

theorem IsProdOneFree.ne_one_of_mem {S : Multiset G} (hS : S.IsProdOneFree) {a : G} (ha : a ∈ S) :
    a ≠ 1 :=
  isProdOneFree_singleton.mp (hS.mono (singleton_le.mpr ha))

section Hom

variable [FunLike F G H] [MonoidHomClass F G H]

theorem IsProdOneFree.of_map (f : F) {S : Multiset G} (h : (S.map f).IsProdOneFree) :
    S.IsProdOneFree := by
  intro h1
  apply h
  rw [subseqProdSet_map]
  exact ⟨1, h1, map_one f⟩

theorem isProdOneFree_map_iff_of_injective {f : F} (hf : Function.Injective f) {S : Multiset G} :
    (S.map f).IsProdOneFree ↔ S.IsProdOneFree := by
  refine ⟨IsProdOneFree.of_map f, fun hS h1 ↦ ?_⟩
  rw [subseqProdSet_map] at h1
  rcases h1 with ⟨g, hg, hfg⟩
  have hg1 : g = 1 := hf (hfg.trans (map_one f).symm)
  exact hS (hg1 ▸ hg)

end Hom

@[simp]
theorem isProdOneFree_map_mulEquiv_iff (e : G ≃* H) {S : Multiset G} :
    (S.map e).IsProdOneFree ↔ S.IsProdOneFree :=
  isProdOneFree_map_iff_of_injective e.injective

end ProdOneFree

section ProdOneFreeGroup

/-- Prefix-product pigeonhole bound: every product-one-free multiset over a finite group `G` has
cardinality strictly less than `Nat.card G`. -/
theorem IsProdOneFree.card_lt_natCard {G : Type*} [Group G] [Finite G] {S : Multiset G}
    (hS : S.IsProdOneFree) : S.card < Nat.card G := by
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨l, rfl⟩ := Quot.exists_rep S
  by_contra hge
  have hcard_lt : Fintype.card G < Fintype.card (Fin (l.length + 1)) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin]
    change ¬ l.length < Nat.card G at hge
    omega
  let pref : Fin (l.length + 1) → G := fun k ↦ (l.take k.val).prod
  obtain ⟨a, b, hab, hpref⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard_lt
  suffices ∀ x y : Fin (l.length + 1), x < y → pref x = pref y → False by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact this a b hlt hpref
    · exact hab rfl
    · exact this b a hgt hpref.symm
  intro x y hxy heq
  rcases list_take_append_extract l hxy (by omega) with ⟨m, hmne, _, hsplit, hmle⟩
  have hprod : (l.take x.val).prod * m.prod = (l.take x.val).prod := by
    rw [← List.prod_append, ← hsplit]
    exact heq.symm
  have hm1 : m.prod = 1 := mul_left_cancel (hprod.trans (mul_one _).symm)
  exact isProdOneFree_iff_forall_subseq.mp hS (m : Multiset G) hmle
    (fun h0 ↦ hmne ((coe_eq_zero m).mp h0)) ⟨m, rfl, hm1⟩

/-- Bridge between multiset product-one-freeness and tuple one-product-freeness
`CommMonoid.IsOneProdFree` in a commutative monoid. -/
theorem isProdOneFree_ofList_iff_isOneProdFree {G : Type*} [CommMonoid G] {n : ℕ}
    (g : Fin n → G) :
    (Multiset.ofList (List.ofFn g)).IsProdOneFree ↔ CommMonoid.IsOneProdFree g := by
  classical
  rw [isProdOneFree_iff_forall_subseq, CommMonoid.isOneProdFree_iff]
  have hmap : Multiset.ofList (List.ofFn g) = Finset.univ.val.map g := by
    rw [List.ofFn_eq_map, ← Multiset.map_coe]
    rfl
  constructor
  · intro h S hS hprod
    refine h (S.val.map g) ?_ ?_ ?_
    · rw [hmap]
      exact map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ S))
    · rw [ne_eq, map_eq_zero, Finset.val_eq_zero]
      exact hS.ne_empty
    · rw [isProdOne_iff_prod_eq_one]
      exact hprod
  · intro h T hT hTne hT1
    rw [hmap] at hT
    rcases exists_le_of_le_map g hT with ⟨U, hU, rfl⟩
    have hUnodup : U.Nodup := nodup_of_le hU Finset.univ.nodup
    let S : Finset (Fin n) := ⟨U, hUnodup⟩
    have hSne : S.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hS0
      apply hTne
      have hU0 : U = 0 := congrArg Finset.val hS0
      simp [hU0]
    exact h S hSne (isProdOne_iff_prod_eq_one.mp hT1)

end ProdOneFreeGroup

section MinimalProdOne

variable {G H F : Type*} [Monoid G] [Monoid H]

/-- A multiset `S` over a monoid `G` is a **minimal product-one sequence** (an atom) if it is a
nonempty product-one sequence that cannot be split as `S = U + V` with both `U` and `V` nonempty
product-one sequences. -/
def IsMinimalProdOne (S : Multiset G) : Prop :=
  S ≠ 0 ∧ S.IsProdOne ∧
    ∀ U V : Multiset G, S = U + V → U.IsProdOne → V.IsProdOne → U = 0 ∨ V = 0

theorem isMinimalProdOne_def (S : Multiset G) :
    S.IsMinimalProdOne =
      (S ≠ 0 ∧ S.IsProdOne ∧
        ∀ U V : Multiset G, S = U + V → U.IsProdOne → V.IsProdOne → U = 0 ∨ V = 0) :=
  rfl

@[grind =]
theorem isMinimalProdOne_iff {S : Multiset G} :
    S.IsMinimalProdOne ↔
      S ≠ 0 ∧ S.IsProdOne ∧
        ∀ U V : Multiset G, S = U + V → U.IsProdOne → V.IsProdOne → U = 0 ∨ V = 0 :=
  Iff.rfl

theorem IsMinimalProdOne.ne_zero {S : Multiset G} (h : S.IsMinimalProdOne) : S ≠ 0 :=
  h.1

theorem IsMinimalProdOne.isProdOne {S : Multiset G} (h : S.IsMinimalProdOne) : S.IsProdOne :=
  h.2.1

theorem IsMinimalProdOne.card_pos {S : Multiset G} (h : S.IsMinimalProdOne) : 0 < S.card :=
  Multiset.card_pos.mpr h.ne_zero

section Hom

variable [FunLike F G H] [MonoidHomClass F G H]

theorem isMinimalProdOne_map_iff_of_injective {f : F} (hf : Function.Injective f) {S : Multiset G} :
    (S.map f).IsMinimalProdOne ↔ S.IsMinimalProdOne := by
  simp only [isMinimalProdOne_iff, ne_eq, map_eq_zero, isProdOne_map_iff_of_injective hf]
  constructor
  · rintro ⟨hS0, hS1, hmin⟩
    refine ⟨hS0, hS1, fun U V hUV hU hV ↦ ?_⟩
    have hmap : S.map f = U.map f + V.map f := by rw [hUV, map_add]
    rcases hmin (U.map f) (V.map f) hmap (hU.map f) (hV.map f) with hU0 | hV0
    · exact Or.inl (map_eq_zero.mp hU0)
    · exact Or.inr (map_eq_zero.mp hV0)
  · rintro ⟨hS0, hS1, hmin⟩
    refine ⟨hS0, hS1, fun U' V' hUV' hU' hV' ↦ ?_⟩
    have hU'le : U' ≤ S.map f := by rw [hUV']; exact le_self_add
    rcases exists_le_of_le_map f hU'le with ⟨U, hUS, rfl⟩
    rcases le_iff_exists_add.mp hUS with ⟨V, rfl⟩
    rw [map_add] at hUV'
    have hV'eq : V' = V.map f := add_left_cancel hUV'.symm
    subst hV'eq
    have hU1 : U.IsProdOne := (isProdOne_map_iff_of_injective hf).mp hU'
    have hV1 : V.IsProdOne := (isProdOne_map_iff_of_injective hf).mp hV'
    rcases hmin U V rfl hU1 hV1 with rfl | rfl
    · exact Or.inl (map_zero f)
    · exact Or.inr (map_zero f)

end Hom

@[simp]
theorem isMinimalProdOne_map_mulEquiv_iff (e : G ≃* H) {S : Multiset G} :
    (S.map e).IsMinimalProdOne ↔ S.IsMinimalProdOne :=
  isMinimalProdOne_map_iff_of_injective e.injective

/-- Every product-one sequence over a monoid factors as a finite sum of minimal product-one
sequences. -/
theorem IsProdOne.exists_minimalProdOne_list {S : Multiset G} (hS : S.IsProdOne) :
    ∃ L : List (Multiset G), L.sum = S ∧ ∀ U ∈ L, U.IsMinimalProdOne := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rcases eq_or_ne S 0 with rfl | hSne
    · exact ⟨[], rfl, by simp⟩
    · by_cases hmin : S.IsMinimalProdOne
      · exact ⟨[S], by simp, fun U hU ↦ by rwa [List.mem_singleton.mp hU]⟩
      · rw [isMinimalProdOne_iff] at hmin
        push Not at hmin
        rcases hmin hSne hS with ⟨U, V, hUV, hU1, hV1, hUne, hVne⟩
        have hUcard : U.card < n := by
          have := Multiset.card_pos.mpr hVne
          rw [hUV, card_add] at hn
          omega
        have hVcard : V.card < n := by
          have := Multiset.card_pos.mpr hUne
          rw [hUV, card_add] at hn
          omega
        rcases ih U.card hUcard hU1 rfl with ⟨L₁, hL₁sum, hL₁⟩
        rcases ih V.card hVcard hV1 rfl with ⟨L₂, hL₂sum, hL₂⟩
        refine ⟨L₁ ++ L₂, by rw [List.sum_append, hL₁sum, hL₂sum, ← hUV], fun W hW ↦ ?_⟩
        rcases List.mem_append.mp hW with hW₁ | hW₂
        · exact hL₁ W hW₁
        · exact hL₂ W hW₂

/-- Every multiset `S` over a monoid admits a product-one submultiset `T ≤ S` of maximum
cardinality, and its complement `S - T` is product-one-free. -/
theorem exists_max_card_isProdOne_subseq [DecidableEq G] (S : Multiset G) :
    ∃ T ≤ S, T.IsProdOne ∧ (∀ U ≤ S, U.IsProdOne → U.card ≤ T.card) ∧ (S - T).IsProdOneFree := by
  let A : Set ℕ := { k : ℕ | ∃ U ≤ S, U.card = k ∧ U.IsProdOne }
  have hAne : A.Nonempty := ⟨0, 0, zero_le S, card_zero, isProdOne_zero⟩
  have hAbdd : BddAbove A := ⟨S.card, fun k ⟨U, hUS, hUc, _⟩ ↦ hUc ▸ card_le_card hUS⟩
  obtain ⟨T, hTS, hTc, hT1⟩ := Nat.sSup_mem hAne hAbdd
  refine ⟨T, hTS, hT1, fun U hUS hU1 ↦ ?_, ?_⟩
  · rw [hTc]
    exact le_csSup hAbdd ⟨U, hUS, rfl, hU1⟩
  · rw [isProdOneFree_iff_forall_subseq]
    intro W hW hWne hW1
    have hTW : T + W ≤ S := by
      have := add_le_add_right hW T
      rwa [add_tsub_cancel_of_le hTS] at this
    have hle : (T + W).card ≤ sSup A := le_csSup hAbdd ⟨T + W, hTW, rfl, hT1.add hW1⟩
    rw [card_add, hTc] at hle
    have hWpos : 0 < W.card := Multiset.card_pos.mpr hWne
    omega

end MinimalProdOne

section MinimalProdOneGroup

/-- In a commutative group, a minimal product-one sequence has no proper nonempty product-one
subsequence. -/
theorem IsMinimalProdOne.not_isProdOne_of_lt {G : Type*} [CommGroup G] {S T : Multiset G}
    (hS : S.IsMinimalProdOne) (hT0 : 0 < T) (hTS : T < S) : ¬ T.IsProdOne := by
  intro hT1
  rcases le_iff_exists_add.mp hTS.le with ⟨V, rfl⟩
  have hVne : V ≠ 0 := by
    intro hV0
    rw [hV0, add_zero] at hTS
    exact hTS.false
  have hV1 : V.IsProdOne := by
    rw [isProdOne_iff_prod_eq_one] at hT1 ⊢
    have hS1 := isProdOne_iff_prod_eq_one.mp hS.isProdOne
    rw [prod_add, hT1, one_mul] at hS1
    exact hS1
  rcases hS.2.2 T V rfl hT1 hV1 with hT0' | hV0
  · exact hT0.ne' hT0'
  · exact hVne hV0

/-- Prefix-product pigeonhole bound: every minimal product-one sequence over a finite group `G`
has cardinality at most `Nat.card G`. -/
theorem IsMinimalProdOne.card_le_natCard {G : Type*} [Group G] [Finite G] {S : Multiset G}
    (hS : S.IsMinimalProdOne) : S.card ≤ Nat.card G := by
  let _ : Fintype G := Fintype.ofFinite G
  rcases hS.isProdOne with ⟨l, rfl, hprod⟩
  by_contra hgt
  have hl_gt : Nat.card G < l.length := by simpa using hgt
  have hcard_lt : Fintype.card G < Fintype.card (Fin l.length) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hl_gt
  let pref : Fin l.length → G := fun k ↦ (l.take k.val).prod
  obtain ⟨a, b, hab, hpref⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard_lt
  suffices ∀ x y : Fin l.length, x < y → pref x = pref y → False by
    rcases lt_trichotomy a b with hlt | rfl | hgt'
    · exact this a b hlt hpref
    · exact hab rfl
    · exact this b a hgt' hpref.symm
  intro x y hxy heq
  rcases list_take_append_extract l hxy y.isLt.le with ⟨m, hmne, hmlen, hsplit, _⟩
  let u := l.take x.val
  let w := l.drop y.val
  have hl_eq : l = u ++ m ++ w := by
    rw [← hsplit, List.take_append_drop]
  have hm1 : m.prod = 1 := by
    have h1 : u.prod * m.prod = u.prod := by
      rw [← List.prod_append, ← hsplit]
      exact heq.symm
    exact mul_left_cancel (h1.trans (mul_one _).symm)
  have huw1 : (u ++ w).prod = 1 := by
    rw [List.prod_append]
    have h2 : u.prod * m.prod * w.prod = 1 := by
      simpa [hl_eq, List.prod_append, mul_assoc] using hprod
    rwa [hm1, mul_one] at h2
  have hdecomp : (l : Multiset G) = (m : Multiset G) + ((u ++ w : List G) : Multiset G) := by
    rw [hl_eq, ← coe_add, ← coe_add, ← coe_add]
    ac_rfl
  have huwne : (u ++ w : List G) ≠ [] := by
    intro hnil
    have hlen_uw : (u ++ w).length = 0 := by simp [hnil]
    have hlen_l : l.length = u.length + m.length + w.length := by
      rw [hl_eq, List.length_append, List.length_append]
    simp only [List.length_append] at hlen_uw
    have hylt : y.val < l.length := y.isLt
    omega
  rcases hS.2.2 (m : Multiset G) ((u ++ w : List G) : Multiset G) hdecomp
      ⟨m, rfl, hm1⟩ ⟨u ++ w, rfl, huw1⟩ with hm0 | huw0
  · exact hmne ((coe_eq_zero m).mp hm0)
  · exact huwne ((coe_eq_zero (u ++ w)).mp huw0)

end MinimalProdOneGroup

end Multiset

/-! ### 2. Small and large Davenport constants -/

namespace Group

section SmallDavenport

variable (G : Type*) [Group G] [Finite G]

/-- The **small Davenport constant** `d(G)` of a finite group `G`: the maximum cardinality of a
product-one-free multiset over `G`. -/
noncomputable def smallDavenport : ℕ :=
  sSup { ℓ : ℕ | ∃ S : Multiset G, S.card = ℓ ∧ S.IsProdOneFree }

omit [Finite G] in
theorem smallDavenport_def :
    smallDavenport G = sSup { ℓ : ℕ | ∃ S : Multiset G, S.card = ℓ ∧ S.IsProdOneFree } :=
  rfl

omit [Finite G] in
private lemma smallDavenportSet_nonempty :
    { ℓ : ℕ | ∃ S : Multiset G, S.card = ℓ ∧ S.IsProdOneFree }.Nonempty :=
  ⟨0, 0, Multiset.card_zero, Multiset.isProdOneFree_zero⟩

private lemma smallDavenportSet_bddAbove :
    BddAbove { ℓ : ℕ | ∃ S : Multiset G, S.card = ℓ ∧ S.IsProdOneFree } :=
  ⟨Nat.card G - 1, fun _ ⟨_, hcard, hfree⟩ ↦ by
    have := hfree.card_lt_natCard
    omega⟩

variable {G} in
theorem card_le_smallDavenport_of_isProdOneFree {S : Multiset G} (hS : S.IsProdOneFree) :
    S.card ≤ smallDavenport G :=
  le_csSup (smallDavenportSet_bddAbove G) ⟨S, rfl, hS⟩

/-- Extremal witness for `smallDavenport`: there exists a product-one-free multiset over `G` of
cardinality `smallDavenport G`. -/
theorem exists_isProdOneFree_smallDavenport :
    ∃ S : Multiset G, S.card = smallDavenport G ∧ S.IsProdOneFree :=
  Nat.sSup_mem (smallDavenportSet_nonempty G) (smallDavenportSet_bddAbove G)

variable {G} in
theorem not_isProdOneFree_of_smallDavenport_lt {S : Multiset G} (h : smallDavenport G < S.card) :
    ¬ S.IsProdOneFree :=
  fun hfree ↦ h.not_ge (card_le_smallDavenport_of_isProdOneFree hfree)

variable {G} in
theorem smallDavenport_le_iff {k : ℕ} :
    smallDavenport G ≤ k ↔ ∀ S : Multiset G, S.IsProdOneFree → S.card ≤ k := by
  refine ⟨fun h S hS ↦ (card_le_smallDavenport_of_isProdOneFree hS).trans h, fun h ↦ ?_⟩
  rcases exists_isProdOneFree_smallDavenport G with ⟨S, hcard, hfree⟩
  exact hcard ▸ h S hfree

variable {G} in
theorem le_smallDavenport_iff {k : ℕ} :
    k ≤ smallDavenport G ↔ ∃ S : Multiset G, S.card = k ∧ S.IsProdOneFree := by
  refine ⟨fun h ↦ ?_, fun ⟨S, hcard, hfree⟩ ↦ hcard ▸ card_le_smallDavenport_of_isProdOneFree hfree⟩
  rcases exists_isProdOneFree_smallDavenport G with ⟨S₀, hcard₀, hfree₀⟩
  rcases Multiset.exists_submultiset_card_eq (h.trans_eq hcard₀.symm) with ⟨S, hSS₀, hcard⟩
  exact ⟨S, hcard, hfree₀.mono hSS₀⟩

variable {G} in
theorem smallDavenport_eq_iff {k : ℕ} :
    smallDavenport G = k ↔
      (∃ S : Multiset G, S.card = k ∧ S.IsProdOneFree) ∧
      (∀ S : Multiset G, S.IsProdOneFree → S.card ≤ k) := by
  rw [le_antisymm_iff, smallDavenport_le_iff, le_smallDavenport_iff, and_comm]

/-- Universal upper bound `d(G) ≤ |G| - 1` for every finite group `G`. -/
theorem smallDavenport_le_card_sub_one : smallDavenport G ≤ Nat.card G - 1 :=
  smallDavenport_le_iff.mpr fun _ hS ↦ Nat.le_sub_one_of_lt hS.card_lt_natCard

end SmallDavenport

/-- Isomorphic finite groups have equal small Davenport constants. -/
theorem smallDavenport_congr {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (e : G ≃* H) : smallDavenport G = smallDavenport H := by
  apply le_antisymm
  · rw [smallDavenport_le_iff]
    intro S hS
    have hmap : (S.map e).IsProdOneFree := (Multiset.isProdOneFree_map_mulEquiv_iff e).mpr hS
    simpa using card_le_smallDavenport_of_isProdOneFree hmap
  · rw [smallDavenport_le_iff]
    intro S hS
    have hmap : (S.map e.symm).IsProdOneFree :=
      (Multiset.isProdOneFree_map_mulEquiv_iff e.symm).mpr hS
    simpa using card_le_smallDavenport_of_isProdOneFree hmap

/-- Bridge to abelian Davenport's constant: for every finite abelian group `G`,
`Group.smallDavenport G + 1 = CommGroup.davenportConstant G`. -/
theorem smallDavenport_add_one_eq_davenportConstant (G : Type*) [CommGroup G] [Finite G] :
    smallDavenport G + 1 = CommGroup.davenportConstant G := by
  have hle : smallDavenport G < CommGroup.davenportConstant G := by
    rw [CommGroup.lt_davenportConstant_iff]
    rcases exists_isProdOneFree_smallDavenport G with ⟨S, hcard, hfree⟩
    obtain ⟨l, rfl⟩ := Quot.exists_rep S
    have hlen : l.length = smallDavenport G := by simpa using hcard
    let g : Fin (smallDavenport G) → G := fun i ↦ l.get (i.cast hlen.symm)
    have hofFn : List.ofFn g = l := by
      apply List.ext_get (by simp [hlen])
      intro i h1 h2
      simp [g]
    refine ⟨g, (Multiset.isProdOneFree_ofList_iff_isOneProdFree g).mp ?_⟩
    simpa [hofFn] using hfree
  have hge : CommGroup.davenportConstant G - 1 ≤ smallDavenport G := by
    rw [le_smallDavenport_iff]
    rcases CommGroup.exists_isOneProdFree_davenportConstant_sub_one G with ⟨g, hg⟩
    refine ⟨Multiset.ofList (List.ofFn g), by simp,
      (Multiset.isProdOneFree_ofList_iff_isOneProdFree g).mpr hg⟩
  have hpos := CommGroup.davenportConstant_pos G
  omega

/-- For every finite cyclic group `G`, `Group.smallDavenport G = Nat.card G - 1`. -/
theorem smallDavenport_eq_card_sub_one_of_isCyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    smallDavenport G = Nat.card G - 1 := by
  let e : Multiplicative (ZMod (Nat.card G)) ≃* G := zmodCyclicMulEquiv ‹IsCyclic G›
  rw [← smallDavenport_congr e]
  have hbridge := smallDavenport_add_one_eq_davenportConstant (Multiplicative (ZMod (Nat.card G)))
  have hcyc := IsCyclic.davenportConstant_eq_card (Multiplicative (ZMod (Nat.card G)))
  have hcard : Nat.card (Multiplicative (ZMod (Nat.card G))) = Nat.card G :=
    Nat.card_congr e.toEquiv
  omega

section LargeDavenport

variable (G : Type*) [Group G] [Finite G]

/-- The **large Davenport constant** `D(G)` of a finite group `G`: the maximum cardinality of a
minimal product-one multiset over `G`. -/
noncomputable def largeDavenport : ℕ :=
  sSup { ℓ : ℕ | ∃ S : Multiset G, S.card = ℓ ∧ S.IsMinimalProdOne }

omit [Finite G] in
theorem largeDavenport_def :
    largeDavenport G = sSup { ℓ : ℕ | ∃ S : Multiset G, S.card = ℓ ∧ S.IsMinimalProdOne } :=
  rfl

omit [Finite G] in
private lemma isMinimalProdOne_singleton_one : ({(1 : G)} : Multiset G).IsMinimalProdOne := by
  refine ⟨Multiset.singleton_ne_zero 1, Multiset.isProdOne_singleton.mpr rfl, fun U V hUV _ _ ↦ ?_⟩
  have hc := congrArg Multiset.card hUV
  rw [Multiset.card_singleton, Multiset.card_add] at hc
  rcases (by omega : U.card = 0 ∨ V.card = 0) with hU | hV
  · exact Or.inl (Multiset.card_eq_zero.mp hU)
  · exact Or.inr (Multiset.card_eq_zero.mp hV)

omit [Finite G] in
private lemma largeDavenportSet_nonempty :
    { ℓ : ℕ | ∃ S : Multiset G, S.card = ℓ ∧ S.IsMinimalProdOne }.Nonempty :=
  ⟨1, {1}, Multiset.card_singleton 1, isMinimalProdOne_singleton_one G⟩

private lemma largeDavenportSet_bddAbove :
    BddAbove { ℓ : ℕ | ∃ S : Multiset G, S.card = ℓ ∧ S.IsMinimalProdOne } :=
  ⟨Nat.card G, fun _ ⟨_, hcard, hmin⟩ ↦ hcard ▸ hmin.card_le_natCard⟩

variable {G} in
theorem card_le_largeDavenport_of_isMinimalProdOne {S : Multiset G} (hS : S.IsMinimalProdOne) :
    S.card ≤ largeDavenport G :=
  le_csSup (largeDavenportSet_bddAbove G) ⟨S, rfl, hS⟩

/-- Extremal witness for `largeDavenport`: there exists a minimal product-one multiset over `G` of
cardinality `largeDavenport G`. -/
theorem exists_isMinimalProdOne_largeDavenport :
    ∃ S : Multiset G, S.card = largeDavenport G ∧ S.IsMinimalProdOne :=
  Nat.sSup_mem (largeDavenportSet_nonempty G) (largeDavenportSet_bddAbove G)

theorem largeDavenport_pos : 0 < largeDavenport G := by
  have h1 : 1 ≤ largeDavenport G :=
    le_csSup (largeDavenportSet_bddAbove G) ⟨{1}, Multiset.card_singleton 1,
      isMinimalProdOne_singleton_one G⟩
  omega

/-- Fundamental inequality `d(G) + 1 ≤ D(G)` for every finite group `G`. -/
theorem smallDavenport_add_one_le_largeDavenport : smallDavenport G + 1 ≤ largeDavenport G := by
  rcases exists_isProdOneFree_smallDavenport G with ⟨S, hScard, hSfree⟩
  obtain ⟨g, hg⟩ := S.prodSet_nonempty
  have hmin : (g⁻¹ ::ₘ S).IsMinimalProdOne := by
    refine ⟨Multiset.cons_ne_zero, (Multiset.isProdOne_cons_iff g⁻¹ S).mpr (by simpa using hg),
      fun U V hUV hU1 hV1 ↦ ?_⟩
    have hmem : g⁻¹ ∈ U + V := hUV ▸ Multiset.mem_cons_self g⁻¹ S
    rcases Multiset.mem_add.mp hmem with hUmem | hVmem
    · rcases Multiset.exists_cons_of_mem hUmem with ⟨U', rfl⟩
      rw [Multiset.cons_add, Multiset.cons_inj_right] at hUV
      have hVS : V ≤ S := by rw [hUV]; exact Multiset.le_add_left V U'
      by_contra hnot
      push Not at hnot
      exact Multiset.isProdOneFree_iff_forall_subseq.mp hSfree V hVS hnot.2 hV1
    · rcases Multiset.exists_cons_of_mem hVmem with ⟨V', rfl⟩
      rw [Multiset.add_cons, Multiset.cons_inj_right] at hUV
      have hUS : U ≤ S := by rw [hUV]; exact Multiset.le_add_right U V'
      by_contra hnot
      push Not at hnot
      exact Multiset.isProdOneFree_iff_forall_subseq.mp hSfree U hUS hnot.1 hU1
  have hle := card_le_largeDavenport_of_isMinimalProdOne hmin
  rw [Multiset.card_cons, hScard] at hle
  exact hle

/-- Universal upper bound `D(G) ≤ |G|` for every finite group `G`. -/
theorem largeDavenport_le_card : largeDavenport G ≤ Nat.card G := by
  rcases exists_isMinimalProdOne_largeDavenport G with ⟨S, hScard, hSmin⟩
  exact hScard ▸ hSmin.card_le_natCard

end LargeDavenport

/-- Isomorphic finite groups have equal large Davenport constants. -/
theorem largeDavenport_congr {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (e : G ≃* H) : largeDavenport G = largeDavenport H := by
  apply le_antisymm
  · rcases exists_isMinimalProdOne_largeDavenport G with ⟨S, hScard, hSmin⟩
    have hmap : (S.map e).IsMinimalProdOne :=
      (Multiset.isMinimalProdOne_map_mulEquiv_iff e).mpr hSmin
    simpa [hScard] using card_le_largeDavenport_of_isMinimalProdOne hmap
  · rcases exists_isMinimalProdOne_largeDavenport H with ⟨S, hScard, hSmin⟩
    have hmap : (S.map e.symm).IsMinimalProdOne :=
      (Multiset.isMinimalProdOne_map_mulEquiv_iff e.symm).mpr hSmin
    simpa [hScard] using card_le_largeDavenport_of_isMinimalProdOne hmap

/-- In every finite abelian group `G`, the small and large Davenport constants agree up to `1`:
`Group.smallDavenport G + 1 = Group.largeDavenport G`. -/
theorem smallDavenport_add_one_eq_largeDavenport_of_commGroup (G : Type*) [CommGroup G]
    [Finite G] : smallDavenport G + 1 = largeDavenport G := by
  apply le_antisymm (smallDavenport_add_one_le_largeDavenport G)
  rcases exists_isMinimalProdOne_largeDavenport G with ⟨S, hScard, hSmin⟩
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hSmin.ne_zero
  rcases Multiset.exists_cons_of_mem ha with ⟨S', rfl⟩
  have hS'free : S'.IsProdOneFree := by
    rw [Multiset.isProdOneFree_iff_forall_subseq]
    intro T hTS' hTne
    have hT0 : (0 : Multiset G) < T := lt_of_le_of_ne (Multiset.zero_le T) hTne.symm
    have hTlt : T < a ::ₘ S' := lt_of_le_of_lt hTS' (Multiset.lt_cons_self S' a)
    exact hSmin.not_isProdOne_of_lt hT0 hTlt
  have hle := card_le_smallDavenport_of_isProdOneFree hS'free
  rw [Multiset.card_cons] at hScard
  omega

/-- For every finite cyclic group `G`, `Group.largeDavenport G = Nat.card G`. -/
theorem largeDavenport_eq_card_of_isCyclic (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    largeDavenport G = Nat.card G := by
  let e : Multiplicative (ZMod (Nat.card G)) ≃* G := zmodCyclicMulEquiv ‹IsCyclic G›
  rw [← largeDavenport_congr e]
  have h1 :=
    smallDavenport_add_one_eq_largeDavenport_of_commGroup (Multiplicative (ZMod (Nat.card G)))
  have h2 := smallDavenport_eq_card_sub_one_of_isCyclic (Multiplicative (ZMod (Nat.card G)))
  have hcard : Nat.card (Multiplicative (ZMod (Nat.card G))) = Nat.card G :=
    Nat.card_congr e.toEquiv
  have hpos : 0 < Nat.card G := Nat.card_pos
  omega

end Group

/-! ### 3. Gao–Zhuang maximal product-one support lemma and cyclic extremal inverse theorem -/

namespace Multiset

/-- **Gao–Zhuang maximal product-one support lemma**: in a finite abelian group `G`, if `T ≤ S` is
a product-one submultiset of maximum cardinality satisfying `T.card + d(G) = S.card`, then every
non-identity element `g ∈ S` still appears in the remainder `S - T`. -/
theorem mem_sub_of_max_card_isProdOne {G : Type*} [CommGroup G] [Finite G] [DecidableEq G]
    {S T : Multiset G} (hT_le : T ≤ S) (hT1 : T.IsProdOne)
    (hmax : ∀ U ≤ S, U.IsProdOne → U.card ≤ T.card)
    (hcard : T.card + Group.smallDavenport G = S.card) {g : G} (hg1 : g ≠ 1) (hgS : g ∈ S) :
    g ∈ S - T := by
  set R : Multiset G := S - T
  have hSR : T + R = S := add_tsub_cancel_of_le hT_le
  have hRcard : R.card = Group.smallDavenport G := by
    have := congrArg Multiset.card hSR
    rw [card_add] at this
    omega
  have hRfree : R.IsProdOneFree := by
    rw [isProdOneFree_iff_forall_subseq]
    intro W hWR hWne hW1
    have hTW : T + W ≤ S := hSR ▸ add_le_add_right hWR T
    have hle := hmax (T + W) hTW (hT1.add hW1)
    rw [card_add] at hle
    have hWpos : 0 < W.card := Multiset.card_pos.mpr hWne
    omega
  by_contra hgR
  have hgT : g ∈ T := by
    rw [← hSR, mem_add] at hgS
    exact hgS.resolve_right hgR
  rcases exists_cons_of_mem hgT with ⟨T', hTeq⟩
  have hT'prod : T'.prod = g⁻¹ := by
    have h1 := isProdOne_iff_prod_eq_one.mp hT1
    rw [hTeq, prod_cons] at h1
    exact mul_eq_one_iff_inv_eq.mp h1 |>.symm
  have hnotfree : ¬ (g⁻¹ ::ₘ R).IsProdOneFree :=
    Group.not_isProdOneFree_of_smallDavenport_lt (by rw [card_cons, hRcard]; omega)
  rw [isProdOneFree_iff_forall_subseq] at hnotfree
  push Not at hnotfree
  rcases hnotfree with ⟨V, hVle, hVne, hV1⟩
  have hginvV : g⁻¹ ∈ V := by
    by_contra hnot
    have hVR : V ≤ R := by
      rw [le_iff_count] at hVle ⊢
      intro x
      have hx := hVle x
      by_cases hxg : x = g⁻¹
      · subst hxg; simp [count_eq_zero.mpr hnot]
      · simpa [count_cons_of_ne hxg] using hx
    exact isProdOneFree_iff_forall_subseq.mp hRfree V hVR hVne hV1
  rcases exists_cons_of_mem hginvV with ⟨W, rfl⟩
  have hWR : W ≤ R := (cons_le_cons_iff g⁻¹).mp hVle
  have hWprod : W.prod = g := by
    have h1 := isProdOne_iff_prod_eq_one.mp hV1
    rw [prod_cons] at h1
    simpa using (mul_eq_one_iff_inv_eq.mp h1).symm
  have hWne : W ≠ 0 := by
    rintro rfl
    exact hg1 hWprod.symm
  have hWpos : 1 ≤ W.card := Nat.succ_le_of_lt (Multiset.card_pos.mpr hWne)
  rcases eq_or_lt_of_le hWpos with hW1 | hW2
  · rcases card_eq_one.mp hW1.symm with ⟨a, rfl⟩
    rw [prod_singleton] at hWprod
    exact hgR (mem_of_le hWR (hWprod ▸ mem_singleton_self a))
  · have hT'W_le : T' + W ≤ S := by
      rw [← hSR, hTeq]
      exact add_le_add (le_cons_self T' g) hWR
    have hT'W1 : (T' + W).IsProdOne := by
      rw [isProdOne_iff_prod_eq_one, prod_add, hT'prod, hWprod, inv_mul_cancel]
    have hle := hmax (T' + W) hT'W_le hT'W1
    rw [card_add, hTeq, card_cons] at hle
    omega

/-- Multiplicity form of the Gao–Zhuang maximal product-one support lemma. -/
theorem one_le_count_sub_of_max_card_isProdOne {G : Type*} [CommGroup G] [Finite G] [DecidableEq G]
    {S T : Multiset G} (hT_le : T ≤ S) (hT1 : T.IsProdOne)
    (hmax : ∀ U ≤ S, U.IsProdOne → U.card ≤ T.card)
    (hcard : T.card + Group.smallDavenport G = S.card) {g : G} (hg1 : g ≠ 1) (hgS : g ∈ S) :
    1 ≤ (S - T).count g :=
  Nat.succ_le_of_lt (count_pos.mpr (mem_sub_of_max_card_isProdOne hT_le hT1 hmax hcard hg1 hgS))

/-- **Cyclic extremal product-one-free inverse theorem**: in a finite cyclic group `G` of order
`n ≥ 2` with generator `g`, every product-one-free multiset `S` of maximum cardinality `n - 1` is
constant of the form `replicate (n - 1) (g ^ k)` for some `1 ≤ k ≤ n - 1` coprime to `n`. -/
theorem exists_replicate_pow_of_isProdOneFree_isCyclic {G : Type*} [Group G] [Finite G]
    [IsCyclic G] (hG : 2 ≤ Nat.card G) {g : G} (hg : Subgroup.zpowers g = ⊤) {S : Multiset G}
    (hS : S.IsProdOneFree) (hcard : S.card = Nat.card G - 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.card G - 1 ∧ Nat.Coprime k (Nat.card G) ∧
      S = replicate (Nat.card G - 1) (g ^ k) := by
  classical
  set n := Nat.card G
  let U : Multiset G := replicate (n - 1) (1 : G) + S
  have hUcard : U.card = 2 * n - 2 := by
    simp only [U, card_add, card_replicate, hcard]
    omega
  have hUno : ¬ U.HasProdOneSubseq n := by
    rintro ⟨T, hTU, hTc, hT1⟩
    have hT_nonone : (T.filter (· ≠ (1 : G))) ≤ S := by
      rw [le_iff_count]
      intro x
      by_cases hx1 : x = 1
      · subst hx1
        simp
      · have hcnt := (le_iff_count.mp hTU) x
        have hfilt : count x (T.filter (· ≠ (1 : G))) = count x T :=
          count_filter_of_pos (p := (· ≠ (1 : G))) hx1
        have hrep0 : (replicate (n - 1) (1 : G)).count x = 0 :=
          count_eq_zero.mpr fun hm ↦ hx1 (eq_of_mem_replicate hm)
        rw [hfilt]
        simpa [U, count_add, hrep0] using hcnt
    have hT_one_le : (T.filter (· = (1 : G))).card ≤ n - 1 := by
      have hle : T.filter (· = (1 : G)) ≤ replicate (n - 1) (1 : G) := by
        rw [le_iff_count]
        intro x
        by_cases hx1 : x = 1
        · subst hx1
          have hcnt := (le_iff_count.mp hTU) 1
          have hS1 : S.count 1 = 0 := count_eq_zero.mpr fun hm ↦ hS.ne_one_of_mem hm rfl
          have hfilt : count (1 : G) (T.filter (· = (1 : G))) = count 1 T :=
            count_filter_of_pos (p := (· = (1 : G))) rfl
          rw [hfilt]
          simpa [U, count_add, hS1] using hcnt
        · simp [hx1]
      exact (card_le_card hle).trans_eq (card_replicate _ _)
    have hsplit : T = T.filter (· = (1 : G)) + T.filter (· ≠ (1 : G)) :=
      (filter_add_not (· = (1 : G)) T).symm
    have hne : T.filter (· ≠ (1 : G)) ≠ 0 := by
      intro h0
      have hc := congrArg Multiset.card hsplit
      rw [card_add, h0, card_zero, add_zero, hTc] at hc
      omega
    have hprod1 : (T.filter (· ≠ (1 : G))).IsProdOne := by
      rcases hT1 with ⟨l, hl, hlprod⟩
      refine ⟨l.filter (· ≠ (1 : G)), by rw [← filter_coe, hl], ?_⟩
      have haux : ∀ m : List G, (m.filter (fun y ↦ decide (y ≠ (1 : G)))).prod = m.prod := by
        intro m
        induction m with
        | nil => simp
        | cons y ys ihy =>
          by_cases hy : y = 1
          · subst hy
            rw [List.filter_cons_of_neg (by simp), List.prod_cons, one_mul, ihy]
          · rw [List.filter_cons_of_pos (by simp [hy]), List.prod_cons, List.prod_cons, ihy]
      exact (haux l).trans hlprod
    exact isProdOneFree_iff_forall_subseq.mp hS _ hT_nonone hne hprod1
  rcases (not_hasProdOneSubseq_card_iff_of_isCyclic hG hUcard).mp hUno with
    ⟨h, hh_top, t₁, t₂, hgcd, hUeq⟩
  have h1S : (1 : G) ∉ S := fun hm ↦ hS.ne_one_of_mem hm rfl
  have hUcnt1 : U.count 1 = n - 1 := by
    simp [U, count_add, count_replicate_self, count_eq_zero.mpr h1S]
  have hmem1 : (1 : G) ∈ U := count_pos.mp (by omega)
  rw [hUeq, mem_add] at hmem1
  have hz_exists : ∃ z : G, S = replicate (n - 1) z ∧ orderOf z = n := by
    have hord_h : orderOf h = n := by
      rw [← Nat.card_zpowers, hh_top, Subgroup.card_top]
    rcases hmem1 with h1 | h2
    · have ht1 : h ^ t₁ = 1 := (eq_of_mem_replicate h1).symm
      have hSeq : S = replicate (n - 1) (h ^ t₂) := by
        have h' : replicate (n - 1) (1 : G) + S =
            replicate (n - 1) (1 : G) + replicate (n - 1) (h ^ t₂) := by
          simpa only [U, n, ht1] using hUeq
        exact add_left_cancel h'
      have hdvd1 : (n : ℤ) ∣ t₁ := by
        rw [← hord_h]
        exact orderOf_dvd_iff_zpow_eq_one.mpr ht1
      have hgcd2 : Int.gcd t₂ n = 1 := by
        have hcop : IsCoprime (t₁ - t₂) (n : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
        rcases hdvd1 with ⟨q, rfl⟩
        have hcop2 : IsCoprime t₂ (n : ℤ) := by
          rcases hcop with ⟨u, v, huv⟩
          refine ⟨-u, u * q + v, ?_⟩
          have hrew : -u * t₂ + (u * q + v) * (n : ℤ) = u * ((n : ℤ) * q - t₂) + v * (n : ℤ) := by
            ring
          rw [hrew, huv]
        exact Int.isCoprime_iff_gcd_eq_one.mp hcop2
      refine ⟨h ^ t₂, hSeq, ?_⟩
      rw [orderOf_zpow, hord_h]
      have hgcd2' : (n : ℕ).gcd t₂.natAbs = 1 := by
        rw [Nat.gcd_comm]
        simpa [Int.gcd] using hgcd2
      rw [hgcd2', Nat.div_one]
    · have ht2 : h ^ t₂ = 1 := (eq_of_mem_replicate h2).symm
      have hSeq : S = replicate (n - 1) (h ^ t₁) := by
        have h' : replicate (n - 1) (1 : G) + S =
            replicate (n - 1) (1 : G) + replicate (n - 1) (h ^ t₁) := by
          simpa only [U, n, ht2, add_comm] using hUeq
        exact add_left_cancel h'
      have hdvd2 : (n : ℤ) ∣ t₂ := by
        rw [← hord_h]
        exact orderOf_dvd_iff_zpow_eq_one.mpr ht2
      have hgcd1 : Int.gcd t₁ n = 1 := by
        have hcop : IsCoprime (t₁ - t₂) (n : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
        rcases hdvd2 with ⟨q, rfl⟩
        have hcop1 : IsCoprime t₁ (n : ℤ) := by
          rcases hcop with ⟨u, v, huv⟩
          refine ⟨u, v - u * q, ?_⟩
          have hrew : u * t₁ + (v - u * q) * (n : ℤ) = u * (t₁ - (n : ℤ) * q) + v * (n : ℤ) := by
            ring
          rw [hrew, huv]
        exact Int.isCoprime_iff_gcd_eq_one.mp hcop1
      refine ⟨h ^ t₁, hSeq, ?_⟩
      rw [orderOf_zpow, hord_h]
      have hgcd1' : (n : ℕ).gcd t₁.natAbs = 1 := by
        rw [Nat.gcd_comm]
        simpa [Int.gcd] using hgcd1
      rw [hgcd1', Nat.div_one]
  rcases hz_exists with ⟨z, hSeq, hord_z⟩
  have hord_g : orderOf g = n := by
    rw [← Nat.card_zpowers, hg, Subgroup.card_top]
  have hz_mem : z ∈ Subgroup.zpowers g := by rw [hg]; trivial
  rcases Subgroup.mem_zpowers_iff.mp hz_mem with ⟨m, rfl⟩
  let k : ℕ := (m % (n : ℤ)).toNat
  have hmod_nonneg : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
  have hmod_lt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by omega)
  have hk_cast : (k : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hpow_eq : g ^ m = g ^ k := by
    rw [← zpow_natCast, hk_cast]
    have hdiv : m = (n : ℤ) * (m / (n : ℤ)) + m % (n : ℤ) := (Int.mul_ediv_add_emod m n).symm
    have hgn : g ^ (n : ℤ) = 1 := by
      rw [zpow_natCast, ← hord_g, pow_orderOf_eq_one]
    conv_lhs => rw [hdiv, zpow_add, zpow_mul, hgn, one_zpow, one_mul]
  rw [hpow_eq] at hSeq hord_z
  have hcop : Nat.Coprime k n := by
    rw [orderOf_pow, hord_g] at hord_z
    have hdvd : Nat.gcd n k ∣ n := Nat.gcd_dvd_left n k
    have hmul := Nat.div_mul_cancel hdvd
    rw [hord_z] at hmul
    have hgcd1 : Nat.gcd n k = 1 :=
      Nat.mul_left_cancel (by omega : 0 < n) (hmul.trans (mul_one n).symm)
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    exact hgcd1
  have hk_ne0 : k ≠ 0 := by
    intro hk0
    rw [hk0, Nat.coprime_zero_left] at hcop
    omega
  refine ⟨k, by omega, by omega, hcop, hSeq⟩

/-- Characterization of extremal product-one-free sequences in a finite cyclic group `G` of order
`n ≥ 2` with generator `g`. -/
theorem isProdOneFree_card_sub_one_iff_of_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (hG : 2 ≤ Nat.card G) {g : G} (hg : Subgroup.zpowers g = ⊤) {S : Multiset G}
    (hcard : S.card = Nat.card G - 1) :
    S.IsProdOneFree ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ Nat.card G - 1 ∧ Nat.Coprime k (Nat.card G) ∧
        S = replicate (Nat.card G - 1) (g ^ k) := by
  refine ⟨fun hS ↦ exists_replicate_pow_of_isProdOneFree_isCyclic hG hg hS hcard, ?_⟩
  rintro ⟨k, hk1, hkle, hcop, rfl⟩
  have hord_g : orderOf g = Nat.card G := by
    rw [← Nat.card_zpowers, hg, Subgroup.card_top]
  have hord_gk : orderOf (g ^ k) = Nat.card G := by
    rw [orderOf_pow, hord_g, hcop.symm.gcd_eq_one, Nat.div_one]
  rw [isProdOneFree_iff_forall_subseq]
  intro T hT hTne hT1
  have hTrep : T = replicate T.card (g ^ k) :=
    eq_replicate.mpr ⟨rfl, fun x hx ↦ eq_of_mem_replicate (mem_of_le hT hx)⟩
  rw [hTrep, isProdOne_replicate] at hT1
  have hdvd : Nat.card G ∣ T.card := by
    rw [← hord_gk]
    exact orderOf_dvd_of_pow_eq_one hT1
  have hTpos : 0 < T.card := Multiset.card_pos.mpr hTne
  have hTle : T.card ≤ Nat.card G - 1 := (card_le_card hT).trans_eq (card_replicate _ _)
  have hge := Nat.le_of_dvd hTpos hdvd
  omega

end Multiset

/-! ### 4. Concrete witnesses -/

namespace Group

/-- Concrete evaluation `d(C₄) = 3` on `Multiplicative (ZMod 4)`. -/
theorem smallDavenport_multiplicative_zmod4 :
    Group.smallDavenport (Multiplicative (ZMod 4)) = 3 := by
  rw [Group.smallDavenport_eq_card_sub_one_of_isCyclic]
  have hcard : Nat.card (Multiplicative (ZMod 4)) = 4 := by simp
  omega

/-- Concrete evaluation `D(C₄) = 4` on `Multiplicative (ZMod 4)`. -/
theorem largeDavenport_multiplicative_zmod4 :
    Group.largeDavenport (Multiplicative (ZMod 4)) = 4 := by
  rw [Group.largeDavenport_eq_card_of_isCyclic]
  simp

end Group

namespace Multiset

/-- Non-vacuity positive witness for `IsProdOneFree` on `Multiplicative (ZMod 4)` of length `3`. -/
theorem exists_isProdOneFree_zmod4 :
    ∃ S : Multiset (Multiplicative (ZMod 4)), S.card = 3 ∧ S.IsProdOneFree := by
  have h := Group.exists_isProdOneFree_smallDavenport (Multiplicative (ZMod 4))
  rwa [Group.smallDavenport_multiplicative_zmod4] at h

/-- Non-vacuity negative witness for `IsProdOneFree` on `Multiplicative (ZMod 4)` of length `4`. -/
theorem exists_not_isProdOneFree_zmod4 :
    ∃ S : Multiset (Multiplicative (ZMod 4)), S.card = 4 ∧ ¬ S.IsProdOneFree :=
  ⟨replicate 4 (Multiplicative.ofAdd 1), by simp,
    Group.not_isProdOneFree_of_smallDavenport_lt
      (by rw [Group.smallDavenport_multiplicative_zmod4]; simp)⟩

/-- Non-vacuity positive witness for `IsMinimalProdOne` on `Multiplicative (ZMod 4)` of
length `4`. -/
theorem exists_isMinimalProdOne_zmod4 :
    ∃ S : Multiset (Multiplicative (ZMod 4)), S.card = 4 ∧ S.IsMinimalProdOne := by
  have h := Group.exists_isMinimalProdOne_largeDavenport (Multiplicative (ZMod 4))
  rwa [Group.largeDavenport_multiplicative_zmod4] at h

/-- Non-vacuity negative witness for `IsMinimalProdOne` on `Multiplicative (ZMod 4)`:
`{1, 1}` is product-one but not minimal. -/
theorem exists_not_isMinimalProdOne_zmod4 :
    ∃ S : Multiset (Multiplicative (ZMod 4)), S.IsProdOne ∧ ¬ S.IsMinimalProdOne := by
  refine ⟨replicate 2 (1 : Multiplicative (ZMod 4)), isProdOne_replicate.mpr (one_pow 2),
    fun hmin ↦ ?_⟩
  have hsplit : replicate 2 (1 : Multiplicative (ZMod 4)) = {1} + {1} := by
    rw [replicate_succ, replicate_one, ← singleton_add]
  rcases hmin.2.2 {1} {1} hsplit (isProdOne_singleton.mpr rfl) (isProdOne_singleton.mpr rfl)
      with h | h <;> exact singleton_ne_zero _ h

/-- Non-abelian positive witness for `IsProdOneFree`: the three distinct reflections
`{sr 0, sr 1, sr 2}` in `DihedralGroup 3` form a product-one-free sequence of length `3`. -/
theorem isProdOneFree_dihedral_three_reflections :
    (DihedralGroup.sr (0 : ZMod 3) ::ₘ DihedralGroup.sr (1 : ZMod 3) ::ₘ
      DihedralGroup.sr (2 : ZMod 3) ::ₘ 0).IsProdOneFree := by
  open DihedralGroup in
  rw [isProdOneFree_iff_forall_subseq]
  intro T hT hTne hT1
  rcases hT1 with ⟨l, rfl, hprod⟩
  have hnodup_S :
      (sr (0 : ZMod 3) ::ₘ sr (1 : ZMod 3) ::ₘ sr (2 : ZMod 3) ::ₘ 0).Nodup := by
    simp only [nodup_cons, mem_cons, notMem_zero, not_or, nodup_zero, and_true]
    refine ⟨⟨by decide, by decide⟩, by decide⟩
  have hnodup_l : l.Nodup := coe_nodup.mp (nodup_of_le hT hnodup_S)
  have hlen_le : l.length ≤ 3 := by simpa using card_le_card hT
  have hmem_sr : ∀ x ∈ l, x = sr 0 ∨ x = sr 1 ∨ x = sr 2 := by
    intro x hx
    have := mem_of_le hT (mem_coe.mpr hx)
    simpa using this
  match l with
  | [] => exact hTne rfl
  | [a] =>
    simp only [List.prod_singleton] at hprod
    rcases hmem_sr a List.mem_cons_self with rfl | rfl | rfl <;> exact absurd hprod (by decide)
  | [a, b] =>
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    have hab : a ≠ b := (List.nodup_cons.mp hnodup_l).1 ∘ fun h ↦ by simp [h]
    rcases hmem_sr a List.mem_cons_self with rfl | rfl | rfl <;>
      rcases hmem_sr b (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl | rfl
    all_goals first | exact hab rfl | exact absurd hprod (by decide)
  | [a, b, c] =>
    simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
    rcases hmem_sr a List.mem_cons_self with rfl | rfl | rfl <;>
      rcases hmem_sr b (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl | rfl <;>
      rcases hmem_sr c
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) with
        rfl | rfl | rfl <;>
      exact absurd hprod (by decide)
  | _ :: _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at hlen_le
    omega

/-- Non-abelian positive witness for `IsMinimalProdOne`: `{sr 1, sr 0, sr 1, sr 2}` is a minimal
product-one sequence of length `4` in `DihedralGroup 3` (obtained by prepending the inverse `sr 1`
of `sr 0 * sr 1 * sr 2` to the product-one-free sequence `{sr 0, sr 1, sr 2}`). -/
theorem isMinimalProdOne_dihedral_three_witness :
    (DihedralGroup.sr (1 : ZMod 3) ::ₘ DihedralGroup.sr (0 : ZMod 3) ::ₘ
      DihedralGroup.sr (1 : ZMod 3) ::ₘ DihedralGroup.sr (2 : ZMod 3) ::ₘ 0).IsMinimalProdOne := by
  open DihedralGroup in
  set S : Multiset (DihedralGroup 3) := sr 0 ::ₘ sr 1 ::ₘ sr 2 ::ₘ 0
  have hSfree : S.IsProdOneFree := isProdOneFree_dihedral_three_reflections
  have hprod : ([sr 1, sr 0, sr 1, sr 2] : List (DihedralGroup 3)).prod = 1 := by decide
  refine ⟨cons_ne_zero, ⟨[sr 1, sr 0, sr 1, sr 2], rfl, hprod⟩, fun U V hUV hU1 hV1 ↦ ?_⟩
  have hmem : sr (1 : ZMod 3) ∈ U + V := hUV ▸ mem_cons_self _ S
  rcases mem_add.mp hmem with hUmem | hVmem
  · rcases exists_cons_of_mem hUmem with ⟨U', rfl⟩
    rw [cons_add, cons_inj_right] at hUV
    have hVS : V ≤ S := by rw [hUV]; exact le_add_left V U'
    by_contra hnot
    push Not at hnot
    exact isProdOneFree_iff_forall_subseq.mp hSfree V hVS hnot.2 hV1
  · rcases exists_cons_of_mem hVmem with ⟨V', rfl⟩
    rw [add_cons, cons_inj_right] at hUV
    have hUS : U ≤ S := by rw [hUV]; exact le_add_right U V'
    by_contra hnot
    push Not at hnot
    exact isProdOneFree_iff_forall_subseq.mp hSfree U hUS hnot.1 hU1

end Multiset

namespace Group

/-- Concrete non-abelian lower bound `3 ≤ d(D₆)` on `DihedralGroup 3`. -/
theorem three_le_smallDavenport_dihedral_three :
    3 ≤ Group.smallDavenport (DihedralGroup 3) := by
  have h := Group.card_le_smallDavenport_of_isProdOneFree
    Multiset.isProdOneFree_dihedral_three_reflections
  simpa using h

/-- Concrete non-abelian instance `d(D₆) + 1 ≤ D(D₆)` on `DihedralGroup 3`. -/
theorem smallDavenport_add_one_le_largeDavenport_dihedral_three :
    Group.smallDavenport (DihedralGroup 3) + 1 ≤ Group.largeDavenport (DihedralGroup 3) :=
  Group.smallDavenport_add_one_le_largeDavenport (DihedralGroup 3)

end Group
