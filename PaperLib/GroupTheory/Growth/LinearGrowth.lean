/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import PaperLib.GroupTheory.Growth.Basic

import PaperLib.Combinatorics.Words.InfiniteWord
import Mathlib.Data.List.Lex

/-!
# ShortLex Geodesics and Justin's Linear-Growth Torsion-Free Element Theorem

This module develops ShortLex-minimal group words over finite ordered generating alphabets,
compactness extraction of bi-infinite ShortLex geodesic words and bi-infinite isometric
geodesics in arbitrary infinite finitely generated groups, and Justin's theorem that every
infinite finitely generated group of linear word growth contains an element of infinite order
(under standard Lean axioms).

## Main definitions

* `Group.wordEval`: evaluation of finite words over an alphabet `α` in a monoid `G`.
* `Group.IsShortLexMinimal`: ShortLex minimality of a word `w : List α` with respect to
  an alphabet map `f : α → G`.

## Main results

* `Group.IsShortLexMinimal.of_append`,
  `Group.IsShortLexMinimal.eq_of_wordEval_eq`,
  `Group.IsShortLexMinimal.length_eq_wordLength`,
  `Group.exists_isShortLexMinimal`: contiguous subword closure, uniqueness, word-length
  realization, and existence of ShortLex-minimal representatives for elements of
  `Subgroup.closure (S : Set G)`.
* `Group.exists_shortLex_biInfinite_word`,
  `Group.exists_biInfinite_geodesic_of_infinite`: compactness extraction of a bi-infinite
  ShortLex geodesic word and existence of a bi-infinite geodesic `γ : ℤ → G` anchored at
  `γ 0 = 1` in any infinite finitely generated group.
* `Group.exists_not_isOfFinOrder_of_linear_wordGrowth`,
  `Group.exists_not_isOfFinOrder_of_growthLe_id`: Justin's theorem establishing the
  existence of an element of infinite order in any infinite finitely generated group of linear word
  growth, together with a `Group.GrowthLe` specialization and an explicit witness on
  `Multiplicative ℤ`.

## References

* J. Justin, *Groupes et semi-groupes à croissance linéaire*, C. R. Acad. Sci. Paris Sér. A-B
  **273** (1971), A212–A214.
* M. Morse and G. A. Hedlund, *Symbolic Dynamics*, Amer. J. Math. **60** (1938), no. 4, 815–866,
  doi:10.2307/2371264.
* A. Mann, *How Groups Grow*, London Math. Soc. Lecture Note Ser., vol. 395, Cambridge Univ.
  Press, 2012, ISBN 978-1-107-65750-2.
* Sebastián Barbieri, Nicanor Carrasco-Vargas, Paola Rivera-Burgos, *The automorphism group of a
  strongly irreducible subshift on a group*, arXiv:2501.14463 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open Filter
open scoped Topology

namespace Group

/-! ### 1. Word Evaluation and ShortLex Minimality -/

section WordEval

variable {α G : Type*} [Monoid G]

/-- Evaluates a finite word `w : List α` in a monoid `G` along an alphabet map `f : α → G`. -/
def wordEval (f : α → G) (w : List α) : G :=
  (w.map f).prod

/-- Definitional unfolding of `Group.wordEval`. -/
theorem wordEval_def (f : α → G) (w : List α) :
    wordEval f w = (w.map f).prod := by rfl

@[simp, grind =] theorem wordEval_nil (f : α → G) :
    wordEval f [] = 1 := by rfl

@[simp, grind =] theorem wordEval_cons (f : α → G) (a : α) (w : List α) :
    wordEval f (a :: w) = f a * wordEval f w := by
  simp [wordEval_def]

/-- Evaluating a singleton word `[a]` along `f : α → G` returns `f a`. -/
theorem wordEval_singleton (f : α → G) (a : α) :
    wordEval f [a] = f a := by
  simp

/-- Word evaluation along `f : α → G` is multiplicative under list concatenation. -/
@[simp, grind =] theorem wordEval_append (f : α → G) (u v : List α) :
    wordEval f (u ++ v) = wordEval f u * wordEval f v := by
  simp [wordEval_def]

end WordEval

section ShortLex

/-- A word `w : List α` over a linearly ordered alphabet `α` is **ShortLex-minimal** with respect
to `f : α → G` if every word `v : List α` with `wordEval f v = wordEval f w` either is strictly
longer than `w` or has the same length and is not lexicographically strictly smaller than `w`. -/
def IsShortLexMinimal {α G : Type*} [Monoid G] [LinearOrder α] (f : α → G)
    (w : List α) : Prop :=
  ∀ v : List α, wordEval f v = wordEval f w →
    w.length < v.length ∨ (w.length = v.length ∧ ¬ List.Lex (· < ·) v w)

/-- Definitional unfolding of `Group.IsShortLexMinimal`. -/
theorem isShortLexMinimal_def {α G : Type*} [Monoid G] [LinearOrder α] (f : α → G)
    (w : List α) :
    IsShortLexMinimal f w = ∀ v : List α, wordEval f v = wordEval f w →
      w.length < v.length ∨ (w.length = v.length ∧ ¬ List.Lex (· < ·) v w) := by rfl

/-- Logical characterization of `Group.IsShortLexMinimal`. -/
@[simp, grind =] theorem isShortLexMinimal_iff {α G : Type*} [Monoid G] [LinearOrder α]
    {f : α → G} {w : List α} :
    IsShortLexMinimal f w ↔ ∀ v : List α, wordEval f v = wordEval f w →
      w.length < v.length ∨ (w.length = v.length ∧ ¬ List.Lex (· < ·) v w) := by rfl

/-- The empty word `[]` is always ShortLex-minimal. -/
theorem isShortLexMinimal_nil {α G : Type*} [Monoid G] [LinearOrder α] (f : α → G) :
    IsShortLexMinimal f [] := by
  intro v _
  cases v with
  | nil => exact Or.inr ⟨rfl, fun h ↦ by cases h⟩
  | cons _ _ => exact Or.inl (Nat.zero_lt_succ _)

private lemma isShortLexMinimal_length_le_of_wordEval_eq {α G : Type*} [Monoid G] [LinearOrder α]
    {f : α → G} {v w : List α} (hw : IsShortLexMinimal f w)
    (hv : wordEval f v = wordEval f w) : w.length ≤ v.length := by
  rcases hw v hv with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

private lemma isShortLexMinimal_not_lex_of_wordEval_eq_of_length_eq {α G : Type*} [Monoid G]
    [LinearOrder α] {f : α → G} {v w : List α} (hw : IsShortLexMinimal f w)
    (hv : wordEval f v = wordEval f w) (hlen : w.length = v.length) :
    ¬ List.Lex (· < ·) v w := by
  rcases hw v hv with hlt | ⟨_, hnot⟩
  · omega
  · exact hnot

private lemma list_lex_append_right_of_length_eq {α : Type*} (r : α → α → Prop)
    {u v : List α} (hlen : u.length = v.length) (h : List.Lex r u v) (t : List α) :
    List.Lex r (u ++ t) (v ++ t) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => cases h
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      cases h with
      | rel hab => exact List.Lex.rel hab
      | cons h' =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        exact List.Lex.cons (ih hlen h')

/-- **Contiguous subword closure of ShortLex minimality**: if `u₁ ++ v ++ u₂` is ShortLex-minimal
along `f : α → G`, then the contiguous factor `v` is also ShortLex-minimal along `f`. -/
theorem IsShortLexMinimal.of_append {α G : Type*} [Monoid G] [LinearOrder α] {f : α → G}
    {u₁ v u₂ : List α} (h : IsShortLexMinimal f (u₁ ++ v ++ u₂)) : IsShortLexMinimal f v := by
  intro v' hv'
  have heval : wordEval f (u₁ ++ v' ++ u₂) = wordEval f (u₁ ++ v ++ u₂) := by
    simp [wordEval_append, hv']
  rcases h (u₁ ++ v' ++ u₂) heval with hlt | ⟨hlen, hnot⟩
  · simp only [List.length_append] at hlt
    exact Or.inl (by omega)
  · simp only [List.length_append] at hlen
    have hv_len : v.length = v'.length := by omega
    refine Or.inr ⟨hv_len, fun hlex ↦ hnot ?_⟩
    rw [List.append_assoc, List.append_assoc]
    exact List.Lex.append_left (· < ·)
      (list_lex_append_right_of_length_eq (· < ·) hv_len.symm hlex u₂) u₁

/-- Two ShortLex-minimal words evaluating to the same element in `G` are identical. -/
theorem IsShortLexMinimal.eq_of_wordEval_eq {α G : Type*} [Monoid G] [LinearOrder α]
    {f : α → G} {u v : List α} (hu : IsShortLexMinimal f u) (hv : IsShortLexMinimal f v)
    (heval : wordEval f u = wordEval f v) : u = v := by
  have huv : u.length ≤ v.length := isShortLexMinimal_length_le_of_wordEval_eq hu heval.symm
  have hvu : v.length ≤ u.length := isShortLexMinimal_length_le_of_wordEval_eq hv heval
  have hlen : u.length = v.length := le_antisymm huv hvu
  have hnot_vu := isShortLexMinimal_not_lex_of_wordEval_eq_of_length_eq hu heval.symm hlen
  have hnot_uv := isShortLexMinimal_not_lex_of_wordEval_eq_of_length_eq hv heval hlen.symm
  exact Std.Trichotomous.trichotomous u v hnot_uv hnot_vu

private lemma isWordOver_map_wordEval {α G : Type*} [Group G] {S : Set G} {f : α → G}
    (hf : Set.range f = symmUnit S) (w : List α) :
    Monoid.IsWordOver (symmUnit S) (w.map f) (wordEval f w) := by
  refine ⟨fun x hx ↦ ?_, rfl⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  exact hf ▸ ⟨a, rfl⟩

private lemma exists_list_map_eq_of_subset_range {α G : Type*} {s : Set G} {f : α → G}
    (hs : s ⊆ Set.range f) : ∀ {u : List G}, (∀ x ∈ u, x ∈ s) →
      ∃ w : List α, w.map f = u
  | [], _ => ⟨[], rfl⟩
  | x :: u, hu => by
    obtain ⟨a, ha⟩ := hs (hu x List.mem_cons_self)
    obtain ⟨w, hw⟩ := exists_list_map_eq_of_subset_range hs
      (fun y hy ↦ hu y (List.mem_cons_of_mem x hy))
    exact ⟨a :: w, by rw [List.map_cons, ha, hw]⟩

/-- Every ShortLex-minimal word over an alphabet `f : α → G` whose range equals
`Group.symmUnit S` has length equal to `Group.wordLength S (wordEval f w)`. -/
theorem IsShortLexMinimal.length_eq_wordLength {α G : Type*} [Group G] [LinearOrder α]
    {S : Set G} {f : α → G} (hf : Set.range f = symmUnit S) {w : List α}
    (hw : IsShortLexMinimal f w) : wordLength S (wordEval f w) = w.length := by
  have hword := isWordOver_map_wordEval hf w
  refine le_antisymm ?_ ?_
  · rw [wordLength_def]
    exact (Monoid.setWordLength_le_length hword).trans_eq (List.length_map f)
  · obtain ⟨u, hu, hulen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hword.mem_closure
    obtain ⟨v, hv⟩ := exists_list_map_eq_of_subset_range hf.symm.subset hu.1
    have hveval : wordEval f v = wordEval f w := by rw [wordEval_def, hv, hu.2]
    have hvlen : v.length = wordLength S (wordEval f w) := by
      rw [← List.length_map f, hv, hulen, wordLength_def]
    exact (isShortLexMinimal_length_le_of_wordEval_eq hw hveval).trans_eq hvlen

/-- **Existence of ShortLex-minimal representatives**: for a finite linearly ordered alphabet
`α` mapping onto `Group.symmUnit S`, every element `g ∈ Subgroup.closure S` is represented by a
ShortLex-minimal word `w : List α` with `w.length = Group.wordLength S g`. -/
theorem exists_isShortLexMinimal {α G : Type*} [Group G] [Finite α] [LinearOrder α]
    {S : Set G} (f : α → G) (hf : Set.range f = symmUnit S) {g : G}
    (hg : g ∈ Subgroup.closure S) :
    ∃ w : List α, IsShortLexMinimal f w ∧ wordEval f w = g := by
  classical
  let instFin : Fintype α := Fintype.ofFinite α
  -- Step 1: Lift a minimal-length word over `symmUnit S` into `List α` to inhabit `W`.
  have hmon : g ∈ Submonoid.closure (symmUnit S) := by
    rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]
  obtain ⟨u, hu, hulen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hmon
  obtain ⟨w₀, hw₀⟩ := exists_list_map_eq_of_subset_range (s := symmUnit S) hf.symm.subset hu.1
  let n : ℕ := wordLength S g
  let W : Finset (List α) :=
    (Monoid.finsetWordsOfLength (Finset.univ : Finset α) n).filter (fun w ↦ wordEval f w = g)
  have hw₀_len : w₀.length = n := by
    dsimp only [n]
    rw [← List.length_map f, hw₀, hulen, wordLength_def]
  have hw₀_eval : wordEval f w₀ = g := by rw [wordEval_def, hw₀, hu.2]
  have hw₀_mem : w₀ ∈ W := Finset.mem_filter.mpr
    ⟨Monoid.mem_finsetWordsOfLength.mpr ⟨fun a _ ↦ Finset.mem_univ a, hw₀_len⟩, hw₀_eval⟩
  have hW : W.Nonempty := ⟨w₀, hw₀_mem⟩
  -- Step 2: Select the lexicographically smallest length-`n` word representing `g`.
  let w : List α := W.min' hW
  have hw_mem : w ∈ W := Finset.min'_mem W hW
  have hw_len : w.length = n :=
    (Monoid.mem_finsetWordsOfLength.mp (Finset.mem_filter.mp hw_mem).1).2
  have hw_eval : wordEval f w = g := (Finset.mem_filter.mp hw_mem).2
  refine ⟨w, fun v hv ↦ ?_, hw_eval⟩
  have hv_word : Monoid.IsWordOver (symmUnit S) (v.map f) g :=
    ⟨(isWordOver_map_wordEval hf v).1, by rw [← wordEval_def, hv, hw_eval]⟩
  have hle : n ≤ v.length := by
    dsimp only [n]
    rw [wordLength_def, ← List.length_map f]
    exact Monoid.setWordLength_le_length hv_word
  rcases hle.lt_or_eq with hlt | heq
  · exact Or.inl (hw_len.symm ▸ hlt)
  · have hv_mem : v ∈ W := Finset.mem_filter.mpr
      ⟨Monoid.mem_finsetWordsOfLength.mpr ⟨fun a _ ↦ Finset.mem_univ a, heq.symm⟩,
        hv.trans hw_eval⟩
    have hmin_le : w ≤ v := Finset.min'_le W v hv_mem
    refine Or.inr ⟨hw_len.trans heq, fun hlex ↦ ?_⟩
    have hlt : v < w := hlex
    exact absurd hlt (not_lt_of_ge hmin_le)

end ShortLex

/-! ### 2. Bi-Infinite ShortLex Words and Isometric Geodesics -/

section BiInfiniteGeodesic

private lemma biSlice_eq_drop_take {α : Type*} {w : List α} {u : ℤ → α} {N : ℕ}
    (hmatch : ∀ i : ℤ, -(N : ℤ) ≤ i → i < (N : ℤ) →
      ∃ hlt : (i + (N : ℤ)).toNat < w.length, u i = w[(i + (N : ℤ)).toNat]'hlt)
    {a : ℤ} {n : ℕ} (ha : -(N : ℤ) ≤ a) (han : a + (n : ℤ) ≤ (N : ℤ))
    (hlen : w.length = 2 * N) :
    InfiniteWord.biSlice u a n = (w.drop (a + (N : ℤ)).toNat).take n := by
  let m : ℕ := (a + (N : ℤ)).toNat
  have hm_int : (m : ℤ) = a + (N : ℤ) := Int.toNat_of_nonneg (by omega)
  have hmn : m + n ≤ w.length := by omega
  have hdrop_len : ((w.drop m).take n).length = n := by
    rw [List.length_take, List.length_drop, min_eq_left (Nat.le_sub_of_add_le' hmn)]
  refine List.ext_getElem (by rw [InfiniteWord.length_biSlice, hdrop_len]) fun k hk₁ hk₂ ↦ ?_
  rw [InfiniteWord.length_biSlice] at hk₁
  have hi_lo : -(N : ℤ) ≤ a + (k : ℤ) := by omega
  have hi_hi : a + (k : ℤ) < (N : ℤ) := by omega
  obtain ⟨hlt, hu_eq⟩ := hmatch (a + (k : ℤ)) hi_lo hi_hi
  have hidx : ((a + (k : ℤ)) + (N : ℤ)).toNat = m + k := by omega
  rw [InfiniteWord.getElem_biSlice, hu_eq, List.getElem_take, List.getElem_drop]
  simp only [hidx, m]

/-- **Bi-infinite ShortLex geodesic word**: given an infinite group `G` generated by a finite
subset `S` and a finite linearly ordered alphabet `α` mapping onto `Group.symmUnit (S : Set G)`,
there exists a bi-infinite word `ω : ℤ → α` every finite slice
`List.ofFn (fun k : Fin n ↦ ω (a + (k : ℤ)))` of which is ShortLex-minimal. -/
theorem exists_shortLex_biInfinite_word {G α : Type*} [Group G] [Infinite G] [Finite α]
    [LinearOrder α] {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) (f : α → G)
    (hf : Set.range f = symmUnit (S : Set G)) :
    ∃ ω : ℤ → α, ∀ (a : ℤ) (n : ℕ),
      IsShortLexMinimal f (List.ofFn fun k : Fin n ↦ ω (a + (k : ℤ))) := by
  classical
  -- Step 1: Build centered ShortLex-minimal words `w N` of length `2 * N` and extend to `ℤ → α`.
  have h1 : (1 : G) ∈ Set.range f := hf.symm ▸ one_mem_symmUnit (S : Set G)
  obtain ⟨a₀, -⟩ := h1
  have hinf_cl : (Subgroup.closure (S : Set G) : Set G).Infinite := by
    rw [hS, Subgroup.coe_top]
    exact Set.infinite_univ
  have hN_word : ∀ N : ℕ, ∃ w : List α,
      IsShortLexMinimal f w ∧ w.length = 2 * N := fun N ↦ by
    have hpos : 0 < (wordSphereFinset S (2 * N)).card := by
      rw [card_wordSphereFinset]
      exact one_le_sphericalGrowth_of_infinite hinf_cl (2 * N)
    obtain ⟨g, hg⟩ := Finset.card_pos.mp hpos
    obtain ⟨hcl, hlen⟩ := mem_wordSphereFinset_iff.mp hg
    obtain ⟨w, hw_min, hw_eval⟩ := exists_isShortLexMinimal f hf hcl
    refine ⟨w, hw_min, ?_⟩
    rw [← hw_min.length_eq_wordLength hf, hw_eval, hlen]
  choose w hw_min hw_len using hN_word
  let u : ℕ → ℤ → α := fun N i ↦
    if h : -(N : ℤ) ≤ i ∧ i < (N : ℤ) then
      have hlt : (i + (N : ℤ)).toNat < (w N).length := by rw [hw_len N]; omega
      (w N)[(i + (N : ℤ)).toNat]'hlt
    else a₀
  -- Step 2: Extract a Tychonoff cluster point `ω` in `ℤ → α` with discrete topology on `α`.
  let instTop : TopologicalSpace α := ⊥
  have instDisc : DiscreteTopology α := ⟨rfl⟩
  have : Nonempty α := ⟨a₀⟩
  obtain ⟨ω, -, hω⟩ := isCompact_univ.exists_clusterPt (f := Filter.map u Filter.atTop)
    (Filter.le_principal_iff.mpr Filter.univ_mem)
  refine ⟨ω, fun a n ↦ ?_⟩
  change IsShortLexMinimal f (InfiniteWord.biSlice ω a n)
  -- Step 3: Match every finite slice `biSlice ω a n` to a contiguous factor of `w N`.
  rcases Nat.eq_zero_or_pos n with rfl | _hn_pos
  · rw [InfiniteWord.biSlice_zero]
    exact isShortLexMinimal_nil f
  · let U : Set (ℤ → α) :=
      ⋂ k : Fin n, (fun x : ℤ → α ↦ x (a + (k : ℤ))) ⁻¹' {ω (a + (k : ℤ))}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun k ↦
      (isOpen_discrete {ω (a + (k : ℤ))}).preimage (continuous_apply (a + (k : ℤ)))
    have hωU : ω ∈ U := Set.mem_iInter.mpr fun k ↦ rfl
    have hfreq : ∃ᶠ N in Filter.atTop, u N ∈ U :=
      (clusterPt_iff_frequently.mp hω) U (hU_open.mem_nhds hωU)
    let N₀ : ℕ := max a.natAbs (a + (n : ℤ)).natAbs
    obtain ⟨N, hN_ge, huN⟩ := Filter.frequently_atTop.mp hfreq N₀
    have ha_ge : -(N : ℤ) ≤ a := by
      have ha_abs : a.natAbs ≤ N := (le_max_left _ _).trans hN_ge
      omega
    have han_le : a + (n : ℤ) ≤ (N : ℤ) := by
      have han_abs : (a + (n : ℤ)).natAbs ≤ N := (le_max_right _ _).trans hN_ge
      omega
    have hmatch : ∀ i : ℤ, -(N : ℤ) ≤ i → i < (N : ℤ) →
        ∃ hlt : (i + (N : ℤ)).toNat < (w N).length, u N i = (w N)[(i + (N : ℤ)).toNat]'hlt := by
      intro i hi1 hi2
      have hlt : (i + (N : ℤ)).toNat < (w N).length := by rw [hw_len N]; omega
      refine ⟨hlt, ?_⟩
      dsimp only [u]
      split_ifs with h
      · rfl
      · exact False.elim (h ⟨hi1, hi2⟩)
    have hslice_eq : InfiniteWord.biSlice ω a n = InfiniteWord.biSlice (u N) a n := by
      refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
      rw [InfiniteWord.length_biSlice] at hk₁
      rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice]
      have hmem := Set.mem_iInter.mp huN ⟨k, hk₁⟩
      exact (Set.mem_singleton_iff.mp hmem).symm
    rw [hslice_eq, biSlice_eq_drop_take hmatch ha_ge han_le (hw_len N)]
    let m : ℕ := (a + (N : ℤ)).toNat
    have hdecomp :
        w N = (w N).take m ++ ((w N).drop m).take n ++ (w N).drop (m + n) := by
      rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
    exact (hdecomp ▸ hw_min N).of_append

private lemma exists_shortLex_biInfinite_word_symmUnit {G : Type*} [Group G] [Infinite G]
    {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (k : ℕ) (f : Fin k → G) (ω : ℤ → Fin k),
      Set.range f = symmUnit (S : Set G) ∧
      ∀ (a : ℤ) (n : ℕ), IsShortLexMinimal f (InfiniteWord.biSlice ω a n) := by
  classical
  let A : Finset G := symmUnitFinset S
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥A
  let f : Fin k → G := fun i ↦ (e.symm i).val
  have hf : Set.range f = symmUnit (S : Set G) := by
    ext g
    simp only [Set.mem_range, f]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (coe_symmUnitFinset S ▸ Finset.mem_coe.mpr (e.symm i).property),
      fun hg ↦ ?_⟩
    exact ⟨e ⟨g, Finset.mem_coe.mp (coe_symmUnitFinset S ▸ hg)⟩, by simp⟩
  obtain ⟨ω, hω⟩ := exists_shortLex_biInfinite_word hS f hf
  refine ⟨k, f, ω, hf, fun a n ↦ ?_⟩
  simpa only [InfiniteWord.biSlice_def] using hω a n

private lemma geodesic_eval_of_le {G α : Type*} [Group G] (f : α → G) (ω : ℤ → α)
    {i j : ℤ} (hij : i ≤ j) :
    let γ : ℤ → G := fun t ↦
      if 0 ≤ t then wordEval f (InfiniteWord.biSlice ω 0 t.toNat)
      else (wordEval f (InfiniteWord.biSlice ω t (-t).toNat))⁻¹
    (γ i)⁻¹ * γ j = wordEval f (InfiniteWord.biSlice ω i (j - i).toNat) := by
  intro γ
  by_cases hi : 0 ≤ i <;> by_cases hj : 0 ≤ j
  · have hsum : j.toNat = i.toNat + (j - i).toNat := by omega
    have hzero : (0 : ℤ) + (i.toNat : ℤ) = i := by omega
    have hslice := InfiniteWord.biSlice_add ω 0 i.toNat (j - i).toNat
    rw [← hsum, hzero] at hslice
    have hj_eq : γ j = γ i * wordEval f (InfiniteWord.biSlice ω i (j - i).toNat) := by
      dsimp only [γ]
      rw [ite_eq_left_iff.mpr (absurd hi), ite_eq_left_iff.mpr (absurd hj), hslice,
        wordEval_append]
    rw [hj_eq, inv_mul_cancel_left]
  · omega
  · have hsum : (j - i).toNat = (-i).toNat + j.toNat := by omega
    have hzero : i + ((-i).toNat : ℤ) = 0 := by omega
    have hslice := InfiniteWord.biSlice_add ω i (-i).toNat j.toNat
    rw [← hsum, hzero] at hslice
    dsimp only [γ]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ite_eq_left_iff.mpr (absurd hj),
      inv_inv, hslice, wordEval_append]
  · have hsum : (-i).toNat = (j - i).toNat + (-j).toNat := by omega
    have hj_eq : i + ((j - i).toNat : ℤ) = j := by omega
    have hslice := InfiniteWord.biSlice_add ω i (j - i).toNat (-j).toNat
    rw [← hsum, hj_eq] at hslice
    dsimp only [γ]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
      inv_inv, hslice, wordEval_append, mul_assoc, mul_inv_cancel, mul_one]

/-- **Bi-infinite geodesic in an infinite finitely generated group**: every infinite group `G`
generated by a finite subset `S : Finset G` admits a bi-infinite geodesic `γ : ℤ → G` anchored at
`γ 0 = 1` with `Group.wordLength (S : Set G) ((γ i)⁻¹ * γ j) = Int.natAbs (i - j)` for all
`i, j : ℤ`. -/
theorem exists_biInfinite_geodesic_of_infinite {G : Type*} [Group G] [Infinite G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) :
    ∃ γ : ℤ → G, γ 0 = 1 ∧ ∀ i j : ℤ,
      wordLength (S : Set G) ((γ i)⁻¹ * γ j) = Int.natAbs (i - j) := by
  obtain ⟨_k, f, ω, hf, hω⟩ := exists_shortLex_biInfinite_word_symmUnit hS
  let γ : ℤ → G := fun t ↦
    if 0 ≤ t then wordEval f (InfiniteWord.biSlice ω 0 t.toNat)
    else (wordEval f (InfiniteWord.biSlice ω t (-t).toNat))⁻¹
  have hγ0 : γ 0 = 1 := by simp [γ]
  have hle : ∀ {i j : ℤ}, i ≤ j →
      wordLength (S : Set G) ((γ i)⁻¹ * γ j) = Int.natAbs (i - j) := fun {i j} hij ↦ by
    have hmin := hω i (j - i).toNat
    rw [geodesic_eval_of_le f ω hij, hmin.length_eq_wordLength hf, InfiniteWord.length_biSlice]
    omega
  refine ⟨γ, hγ0, fun i j ↦ ?_⟩
  rcases le_total i j with hij | hji
  · exact hle hij
  · rw [← wordLength_inv (S : Set G), mul_inv_rev, inv_inv, hle hji, ← Int.natAbs_neg (j - i),
      neg_sub]

end BiInfiniteGeodesic

/-! ### 3. Justin's Linear-Growth Torsion-Free Element Theorem -/

section JustinLinearGrowth

private lemma wordEval_biSlice_mul_period {G α : Type*} [Monoid G] (f : α → G)
    {ω : ℤ → α} {p : ℕ} (hp : ∀ i : ℤ, ω (i + p) = ω i) :
    ∀ k : ℕ, wordEval f (InfiniteWord.biSlice ω 0 (k * p)) =
      (wordEval f (InfiniteWord.biSlice ω 0 p)) ^ k
  | 0 => by simp
  | k + 1 => by
    have hshift : ∀ t : ℤ, ω (t + ((k * p : ℕ) : ℤ)) = ω t := by
      intro t
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, hp, ih]
    have hslice_eq : InfiniteWord.biSlice ω ((k * p : ℕ) : ℤ) p =
        InfiniteWord.biSlice ω 0 p := by
      refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
      rw [InfiniteWord.getElem_biSlice, InfiniteWord.getElem_biSlice, zero_add]
      rw [add_comm ((k * p : ℕ) : ℤ) (j : ℤ)]
      exact hshift (j : ℤ)
    rw [Nat.succ_mul, InfiniteWord.biSlice_add, zero_add, hslice_eq, wordEval_append,
      wordEval_biSlice_mul_period f hp k, pow_succ]

/-- **Justin's Linear-Growth Theorem**: every infinite group `G` generated by a finite subset
`S : Finset G` whose word growth satisfies `wordGrowth S n ≤ C * n` for all `n ≥ 1` contains an
element `g : G` of infinite order (`¬ IsOfFinOrder g`). -/
theorem exists_not_isOfFinOrder_of_linear_wordGrowth {G : Type*} [Group G] [Infinite G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) (C : ℕ)
    (hlin : ∀ n : ℕ, 1 ≤ n → wordGrowth S n ≤ C * n) :
    ∃ g : G, ¬ IsOfFinOrder g := by
  classical
  -- Step 1: Build a bi-infinite ShortLex word `ω` and bound its complexity by `sphericalGrowth`.
  obtain ⟨_k, f, ω, hf, hω_slice⟩ := exists_shortLex_biInfinite_word_symmUnit hS
  have hcomp_le : ∀ n : ℕ, InfiniteWord.biComplexity ω n ≤ sphericalGrowth S n := fun n ↦ by
    have hinj : (InfiniteWord.biLanguageOfLength ω n).InjOn (wordEval f) := by
      rintro u₁ ⟨i₁, rfl⟩ u₂ ⟨i₂, rfl⟩ heval
      exact (hω_slice i₁ n).eq_of_wordEval_eq (hω_slice i₂ n) heval
    have himg : wordEval f '' InfiniteWord.biLanguageOfLength ω n ⊆
        (wordSphereFinset S n : Set G) := by
      rintro _ ⟨u, ⟨i, rfl⟩, rfl⟩
      rw [Finset.mem_coe, mem_wordSphereFinset_iff]
      refine ⟨hS ▸ Subgroup.mem_top _, ?_⟩
      rw [(hω_slice i n).length_eq_wordLength hf, InfiniteWord.length_biSlice]
    rw [InfiniteWord.biComplexity_def, ← hinj.ncard_image, ← card_wordSphereFinset,
      ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard himg (Finset.finite_toSet _)
  -- Step 2: Average complexity over `[m, 2 * m)` to trigger the bi-infinite Morse–Hedlund theorem.
  let m : ℕ := 2 * C + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hsum_le : m * InfiniteWord.biComplexity ω m ≤ m * (2 * C) := by
    calc m * InfiniteWord.biComplexity ω m
        = ∑ _r ∈ Finset.Ico m (2 * m), InfiniteWord.biComplexity ω m := by
          rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul,
            show 2 * m - m = m by omega]
      _ ≤ ∑ r ∈ Finset.Ico m (2 * m), InfiniteWord.biComplexity ω r := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          exact InfiniteWord.biComplexity_mono ω (Finset.mem_Ico.mp hr).1
      _ ≤ ∑ r ∈ Finset.Ico m (2 * m), sphericalGrowth S r :=
          Finset.sum_le_sum fun r _ ↦ hcomp_le r
      _ ≤ ∑ r ∈ Finset.range (2 * m + 1), sphericalGrowth S r := by
          refine Finset.sum_le_sum_of_subset fun r hr ↦ ?_
          rw [Finset.mem_Ico] at hr
          rw [Finset.mem_range]
          omega
      _ = wordGrowth S (2 * m) := (wordGrowth_eq_sum_sphericalGrowth S (2 * m)).symm
      _ ≤ C * (2 * m) := hlin (2 * m) (by omega)
      _ = m * (2 * C) := by ring
  have hbi_le : InfiniteWord.biComplexity ω m ≤ m :=
    (Nat.le_of_mul_le_mul_left hsum_le hm_pos).trans (Nat.le_succ _)
  obtain ⟨⟨p, hp_pos, hp⟩, -⟩ := InfiniteWord.morse_hedlund_biInfinite ω ⟨m, hbi_le⟩
  -- Step 3: Show that the fundamental period word `ω[0, p)` evaluates to an infinite-order element.
  let g : G := wordEval f (InfiniteWord.biSlice ω 0 p)
  refine ⟨g, fun hfin ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hlen_eq : wordLength (S : Set G) (g ^ r) = r * p := by
    rw [← wordEval_biSlice_mul_period f hp r, (hω_slice 0 (r * p)).length_eq_wordLength hf,
      InfiniteWord.length_biSlice]
  rw [hr_pow, wordLength_one] at hlen_eq
  have hpos_rp : 0 < r * p := Nat.mul_pos hr_pos hp_pos
  omega

/-- If an infinite group `G` generated by a finite subset `S : Finset G` satisfies
`Group.GrowthLe (wordGrowth S) (fun n ↦ n)`, then `G` contains an element of infinite order. -/
theorem exists_not_isOfFinOrder_of_growthLe_id {G : Type*} [Group G] [Infinite G]
    (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (hle : GrowthLe (wordGrowth S) (fun n ↦ n)) :
    ∃ g : G, ¬ IsOfFinOrder g := by
  obtain ⟨C, -, hC⟩ := growthLe_iff.mp hle
  exact exists_not_isOfFinOrder_of_linear_wordGrowth S hS (C * C) fun n hn ↦ by
    simpa only [mul_assoc] using hC n hn

end JustinLinearGrowth

/-! ### 4. Witness on `Multiplicative ℤ` -/

section Witness

private lemma wordGrowth_int_singleton_le_three_mul (n : ℕ) (hn : 1 ≤ n) :
    wordGrowth ({Multiplicative.ofAdd (1 : ℤ)} : Finset (Multiplicative ℤ)) n ≤ 3 * n := by
  classical
  let S : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
  let box : Finset (Multiplicative ℤ) :=
    (Finset.Icc (-(n : ℤ)) (n : ℤ)).map Multiplicative.ofAdd.toEmbedding
  have hbd : ∀ m : ℕ, ∀ u ∈ wordBall S m, Multiplicative.toAdd u ∈ Set.Icc (-(m : ℤ)) m := by
    intro m
    induction m with
    | zero => intro u hu; rw [wordBall_zero, Finset.mem_singleton] at hu; subst hu; simp
    | succ m ih =>
      intro w hu
      rw [wordBall_add, wordBall_one] at hu
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_mul.mp hu
      obtain ⟨hx1, hx2⟩ := ih x hx
      have hy_bd : Multiplicative.toAdd y ∈ Set.Icc (-1 : ℤ) 1 := by
        rcases mem_symmUnitFinset_iff.mp hy with hmem | hinv | rfl
        · rw [Finset.mem_singleton] at hmem; subst hmem; simp
        · rw [Finset.mem_singleton, inv_eq_iff_eq_inv] at hinv; subst hinv; simp
        · simp
      obtain ⟨hy1, hy2⟩ := hy_bd
      rw [toAdd_mul, Set.mem_Icc, Nat.cast_add, Nat.cast_one]
      omega
  have hsub : wordBall S n ⊆ box := fun u hu ↦
    Finset.mem_map.mpr ⟨Multiplicative.toAdd u, Finset.mem_Icc.mpr (hbd n u hu), ofAdd_toAdd u⟩
  rw [← card_wordBall]
  calc (wordBall S n).card ≤ box.card := Finset.card_le_card hsub
    _ = 2 * n + 1 := by simp only [box, Finset.card_map, Int.card_Icc]; omega
    _ ≤ 3 * n := by omega

/-- On `Multiplicative ℤ` generated by `{Multiplicative.ofAdd 1}`, there exist both a
bi-infinite geodesic and an element of infinite order. -/
theorem exists_biInfinite_geodesic_and_infiniteOrder_multiplicative_int :
    (∃ γ : ℤ → Multiplicative ℤ, γ 0 = 1 ∧ ∀ i j : ℤ,
      wordLength ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ))
        ((γ i)⁻¹ * γ j) = Int.natAbs (i - j)) ∧
      ∃ g : Multiplicative ℤ, ¬ IsOfFinOrder g := by
  let S : Finset (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
  have hS : Subgroup.closure (S : Set (Multiplicative ℤ)) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure (S : Set (Multiplicative ℤ)) :=
      Subgroup.subset_closure (by simp [S])
    simpa only [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd] using
      Subgroup.zpow_mem _ h1 (Multiplicative.toAdd x)
  refine ⟨?_, exists_not_isOfFinOrder_of_linear_wordGrowth S hS 3
    wordGrowth_int_singleton_le_three_mul⟩
  simpa only [S, Finset.coe_singleton] using exists_biInfinite_geodesic_of_infinite S hS

end Witness

end Group
