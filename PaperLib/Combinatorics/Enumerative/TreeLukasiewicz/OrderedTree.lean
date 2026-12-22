module

public import PaperLib.Probability.BranchingProcess.LukasiewiczWalk
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Tactic.FinCases

/-!
# Computable Rooted Ordered Trees, Forests, Outdegree Weights, and Pre-Order Traversal

This module develops the finite combinatorial infrastructure for Ulam–Harris rooted ordered trees
(`ProbabilityTheory.IsRootedOrderedTree`) used in Łukasiewicz coding and Lagrange inversion:

1. **Root-branching decomposition and size bounds**:
   `ProbabilityTheory.eq_treeBranch_root`, `ProbabilityTheory.card_treeBranch`,
   `ProbabilityTheory.treeOffspringCount_lt_card`, and `ProbabilityTheory.treeBranch_eq_iff`.
2. **Computable tree and forest enumeration**:
   recursive finite families `ProbabilityTheory.finsetRootedOrderedTreesUpTo`,
   `ProbabilityTheory.finsetRootedOrderedTrees`, and
   `ProbabilityTheory.finsetRootedOrderedForests` with exact membership characterizations and
   explicit small-size sets at `n = 0, 1, 2, 3`.
3. **Multiplicative outdegree weights**:
   `ProbabilityTheory.orderedTreeWeight`, outdegree-count product factorizations
   `orderedTreeWeight_eq_prod_range` and `orderedTreeWeight_eq_finprod`, and root-branching
   multiplicativity `orderedTreeWeight_treeBranch`.
4. **Lexicographic pre-order traversal**:
   `ProbabilityTheory.preOrderLe`, `ProbabilityTheory.treePreOrder`, and its recursive
   `treeBranch` decomposition `treePreOrder_treeBranch`.

## Main declarations

- `ProbabilityTheory.finsetRootedOrderedTreesUpTo`, `ProbabilityTheory.finsetRootedOrderedTrees`,
  `ProbabilityTheory.mem_finsetRootedOrderedTrees_iff`,
  `ProbabilityTheory.finsetRootedOrderedForests`,
  `ProbabilityTheory.mem_finsetRootedOrderedForests_iff`.
- `ProbabilityTheory.orderedTreeWeight`, `ProbabilityTheory.orderedTreeWeight_eq_prod_range`,
  `ProbabilityTheory.orderedTreeWeight_eq_finprod`,
  `ProbabilityTheory.orderedTreeWeight_treeBranch`.
- `ProbabilityTheory.preOrderLe`, `ProbabilityTheory.treePreOrder`,
  `ProbabilityTheory.treePreOrder_treeBranch`.

## References

* Víctor J. Maciá, *Galton-Watson processes, simple varieties of trees and Khinchin families*,
  arXiv:2506.18370 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace ProbabilityTheory

section TreeBranchHelpers

/-- The root-only set `{[]}` is a rooted ordered tree. -/
theorem isRootedOrderedTree_singleton_nil : IsRootedOrderedTree {[]} := by
  refine ⟨mem_singleton_self _, fun u v huv hv ↦ ?_, fun u i j hj _ ↦ ?_⟩
  · rw [mem_singleton] at hv ⊢; subst hv; simpa using huv
  · rw [mem_singleton] at hj; simp at hj

/-- The root `[]` of `{[]}` has offspring count `0`. -/
theorem treeOffspringCount_singleton_nil : treeOffspringCount {[]} [] = 0 := by
  have h : treeChildIndices {[]} [] = ∅ := by ext j; simp
  rw [treeOffspringCount_apply, h, card_empty]

/-- Any rooted ordered tree contains `[]`, hence has cardinality at least `1`. -/
theorem one_le_card_of_isRootedOrderedTree {V : Finset (List ℕ)} (hV : IsRootedOrderedTree V) :
    1 ≤ V.card := Finset.card_pos.mpr ⟨[], hV.1⟩

/-- The root offspring count of `treeBranch k F` equals `k` whenever each `F i` contains `[]`. -/
theorem treeOffspringCount_treeBranch_nil {k : ℕ} {F : Fin k → Finset (List ℕ)}
    (hF : ∀ i, IsRootedOrderedTree (F i)) : treeOffspringCount (treeBranch k F) [] = k := by
  have h : treeChildIndices (treeBranch k F) [] = range k := by
    ext j; rw [mem_treeChildIndices_iff, List.nil_append, cons_mem_treeBranch_iff, mem_range]
    exact ⟨fun ⟨hj, _⟩ ↦ hj, fun hj ↦ ⟨hj, (hF ⟨j, hj⟩).1⟩⟩
  rw [treeOffspringCount_apply, h, card_range]

/-- Inside `treeBranch k F`, the offspring count of `(i : ℕ) :: w` equals that of `w` in `F i`. -/
theorem treeOffspringCount_treeBranch_cons {k : ℕ} (F : Fin k → Finset (List ℕ)) (i : Fin k)
    (w : List ℕ) :
    treeOffspringCount (treeBranch k F) ((i : ℕ) :: w) = treeOffspringCount (F i) w := by
  simp only [treeOffspringCount_apply]; congr 1; ext j; simp only [mem_treeChildIndices_iff]
  change ((i : ℕ) :: (w ++ [j])) ∈ treeBranch k F ↔ w ++ [j] ∈ F i
  rw [cons_mem_treeBranch_iff]; exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨i.isLt, hw⟩⟩

/-- Recovering the `i`-th branch of `treeBranch k F` via `treeSubtree`. -/
theorem treeSubtree_singleton_treeBranch {k : ℕ} {F : Fin k → Finset (List ℕ)}
    (hF : ∀ i, IsRootedOrderedTree (F i)) (i : Fin k) :
    treeSubtree (treeBranch k F) [(i : ℕ)] = F i := by
  have hmem : ([(i : ℕ)] : List ℕ) ∈ treeBranch k F :=
    cons_mem_treeBranch_iff.mpr ⟨i.isLt, (hF i).1⟩
  ext w; rw [mem_treeSubtree_iff hmem, List.singleton_append, cons_mem_treeBranch_iff]
  exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨i.isLt, hw⟩⟩

/-- Every rooted ordered tree decomposes at the root via `treeBranch` and `treeSubtree`. -/
theorem eq_treeBranch_root {V : Finset (List ℕ)} (hV : IsRootedOrderedTree V) :
    V = treeBranch (treeOffspringCount V []) (fun i ↦ treeSubtree V [(i : ℕ)]) := by
  ext w; cases w with
  | nil => rw [treeBranch_def]; simp [hV.1]
  | cons j w' =>
    rw [cons_mem_treeBranch_iff]; constructor
    · intro hjw; have hjmem : ([j] : List ℕ) ∈ V := hV.2.1 ⟨w', rfl⟩ hjw
      exact ⟨hV.snoc_mem_iff_lt_treeOffspringCount.mp (by simpa using hjmem),
        (mem_treeSubtree_iff hjmem w').mpr (by simpa using hjw)⟩
    · rintro ⟨hj, hw⟩
      exact (mem_treeSubtree_iff (hV.snoc_mem_iff_lt_treeOffspringCount.mpr hj) w').mp hw

/-- Root-branching decomposition specialized to an explicit root offspring count `d`. -/
theorem eq_treeBranch_of_deg {V : Finset (List ℕ)} {d : ℕ} (hV : IsRootedOrderedTree V)
    (hd : treeOffspringCount V [] = d) :
    V = treeBranch d (fun i : Fin d ↦ treeSubtree V [(i : ℕ)]) := by
  conv_lhs => rw [eq_treeBranch_root hV]
  generalize treeOffspringCount V [] = k at hd ⊢; subst hd; rfl

/-- Cardinality of `treeBranch k F` equals `1 + ∑ i : Fin k, (F i).card`. -/
theorem card_treeBranch (k : ℕ) (F : Fin k → Finset (List ℕ)) :
    (treeBranch k F).card = 1 + ∑ i : Fin k, (F i).card := by
  rw [treeBranch_def, card_insert_of_notMem (by simp), Nat.add_comm, card_biUnion]
  · congr 1; exact sum_congr rfl fun i _ ↦ card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
  · intro i₁ _ i₂ _ hne; refine disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
    rcases mem_image.mp hu₁ with ⟨w₁, _, rfl⟩; rcases mem_image.mp hu₂ with ⟨w₂, _, h⟩
    exact Fin.ext (List.cons.inj h).1.symm

/-- Root subtree regularity, total vertex-count identity, and root-degree bound. -/
theorem root_subtrees_props {V : Finset (List ℕ)} (hV : IsRootedOrderedTree V) :
    (∀ i : Fin (treeOffspringCount V []), IsRootedOrderedTree (treeSubtree V [(i : ℕ)])) ∧
      V.card = 1 + ∑ i : Fin (treeOffspringCount V []), (treeSubtree V [(i : ℕ)]).card ∧
      treeOffspringCount V [] ≤
        ∑ i : Fin (treeOffspringCount V []), (treeSubtree V [(i : ℕ)]).card := by
  have hF : ∀ i : Fin (treeOffspringCount V []), IsRootedOrderedTree (treeSubtree V [(i : ℕ)]) :=
    fun i ↦ hV.treeSubtree (hV.snoc_mem_iff_lt_treeOffspringCount.mpr i.isLt)
  have hcard : V.card = 1 + ∑ i : Fin (treeOffspringCount V []),
      (treeSubtree V [(i : ℕ)]).card := by conv_lhs => rw [eq_treeBranch_root hV, card_treeBranch]
  refine ⟨hF, hcard, ?_⟩
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] using
    sum_le_sum fun i (_ : i ∈ univ) ↦ one_le_card_of_isRootedOrderedTree (hF i)

/-- For any finite word set `V` and any `u ∈ V`, `treeOffspringCount V u < V.card`. -/
theorem treeOffspringCount_lt_card {V : Finset (List ℕ)} {u : List ℕ} (hu : u ∈ V) :
    treeOffspringCount V u < V.card := by
  have hsub : (treeChildIndices V u).image (fun j ↦ u ++ [j]) ⊆ V.erase u := by
    intro w hw; rcases mem_image.mp hw with ⟨j, hj, rfl⟩
    exact mem_erase.mpr ⟨fun h ↦ by have := congrArg List.length h; simp at this,
      mem_treeChildIndices_iff.mp hj⟩
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ (fun _ _ h ↦ List.singleton_inj.mp (List.append_cancel_left h)),
    ← treeOffspringCount_apply, card_erase_of_mem hu] at hcard
  have hpos : 0 < V.card := card_pos.mpr ⟨u, hu⟩; omega

/-- Injectivity of `treeBranch` on tuples of rooted ordered trees. -/
theorem treeBranch_eq_iff {k₁ k₂ : ℕ} {F₁ : Fin k₁ → Finset (List ℕ)}
    {F₂ : Fin k₂ → Finset (List ℕ)} (hF₁ : ∀ i, IsRootedOrderedTree (F₁ i))
    (hF₂ : ∀ i, IsRootedOrderedTree (F₂ i)) :
    treeBranch k₁ F₁ = treeBranch k₂ F₂ ↔
      ∃ h : k₁ = k₂, ∀ i : Fin k₁, F₁ i = F₂ (i.cast h) := by
  constructor
  · intro heq; have hk : k₁ = k₂ := by
      rw [← treeOffspringCount_treeBranch_nil hF₁, heq, treeOffspringCount_treeBranch_nil hF₂]
    subst hk; refine ⟨rfl, fun i ↦ ?_⟩
    simpa using (treeSubtree_singleton_treeBranch hF₁ i).symm.trans
      (heq ▸ treeSubtree_singleton_treeBranch hF₂ i)
  · rintro ⟨rfl, hF⟩; exact congrArg (treeBranch k₁) (funext hF)

end TreeBranchHelpers

section FiniteTreesAndForests

/-- Computable finite set of all rooted ordered trees with at most `n` vertices, constructed
recursively via `treeBranch`. -/
@[expose] def finsetRootedOrderedTreesUpTo : ℕ → Finset (Finset (List ℕ))
  | 0 => ∅
  | n + 1 => ((Finset.range (n + 1)).biUnion fun k ↦ (Fintype.piFinset fun _ : Fin k ↦
      finsetRootedOrderedTreesUpTo n).image (treeBranch k)).filter (fun V ↦ V.card ≤ n + 1)

@[simp, grind =]
theorem finsetRootedOrderedTreesUpTo_zero : finsetRootedOrderedTreesUpTo 0 = ∅ := rfl

@[simp, grind =]
theorem finsetRootedOrderedTreesUpTo_succ (n : ℕ) :
    finsetRootedOrderedTreesUpTo (n + 1) =
      ((Finset.range (n + 1)).biUnion fun k ↦ (Fintype.piFinset fun _ : Fin k ↦
        finsetRootedOrderedTreesUpTo n).image (treeBranch k)).filter (fun V ↦ V.card ≤ n + 1) :=
  rfl

/-- Membership characterization for `ProbabilityTheory.finsetRootedOrderedTreesUpTo`. -/
@[simp, grind =]
theorem mem_finsetRootedOrderedTreesUpTo_iff {n : ℕ} {V : Finset (List ℕ)} :
    V ∈ finsetRootedOrderedTreesUpTo n ↔ IsRootedOrderedTree V ∧ V.card ≤ n := by
  induction n generalizing V with
  | zero =>
    rw [finsetRootedOrderedTreesUpTo_zero]; simp only [notMem_empty, false_iff, not_and, not_le]
    exact one_le_card_of_isRootedOrderedTree
  | succ n ih =>
    rw [finsetRootedOrderedTreesUpTo_succ, mem_filter, mem_biUnion]; constructor
    · rintro ⟨⟨k, _, hk⟩, hcard⟩; rcases mem_image.mp hk with ⟨F, hF, rfl⟩
      exact ⟨IsRootedOrderedTree.treeBranch fun i ↦ (ih.mp (Fintype.mem_piFinset.mp hF i)).1,
        hcard⟩
    · rintro ⟨hV, hcard⟩
      refine ⟨⟨treeOffspringCount V [], mem_range.mpr (by
        have := treeOffspringCount_lt_card hV.1; omega), ?_⟩, hcard⟩
      refine mem_image.mpr ⟨fun i ↦ treeSubtree V [(i : ℕ)], ?_, (eq_treeBranch_root hV).symm⟩
      rw [Fintype.mem_piFinset]; intro i; obtain ⟨hF, hsum, _⟩ := root_subtrees_props hV
      have hle : (treeSubtree V [(i : ℕ)]).card ≤
          ∑ j : Fin (treeOffspringCount V []), (treeSubtree V [(j : ℕ)]).card :=
        Finset.single_le_sum (f := fun j : Fin _ ↦ (treeSubtree V [(j : ℕ)]).card)
          (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
      exact ih.mpr ⟨hF i, by omega⟩

/-- Computable finite set of all rooted ordered trees with exactly `n` vertices. -/
@[expose] def finsetRootedOrderedTrees (n : ℕ) : Finset (Finset (List ℕ)) :=
  (finsetRootedOrderedTreesUpTo n).filter (fun V ↦ V.card = n)

/-- Unfolding formula for `ProbabilityTheory.finsetRootedOrderedTrees`. -/
theorem finsetRootedOrderedTrees_def (n : ℕ) :
    finsetRootedOrderedTrees n = (finsetRootedOrderedTreesUpTo n).filter (fun V ↦ V.card = n) :=
  rfl

/-- Membership characterization for `ProbabilityTheory.finsetRootedOrderedTrees`. -/
@[simp, grind =]
theorem mem_finsetRootedOrderedTrees_iff {n : ℕ} {V : Finset (List ℕ)} :
    V ∈ finsetRootedOrderedTrees n ↔ IsRootedOrderedTree V ∧ V.card = n := by
  rw [finsetRootedOrderedTrees_def, mem_filter, mem_finsetRootedOrderedTreesUpTo_iff]
  exact ⟨fun ⟨⟨hV, _⟩, hc⟩ ↦ ⟨hV, hc⟩, fun ⟨hV, hc⟩ ↦ ⟨⟨hV, hc.le⟩, hc⟩⟩

@[simp]
theorem finsetRootedOrderedTrees_zero : finsetRootedOrderedTrees 0 = ∅ := by
  ext V; simp only [mem_finsetRootedOrderedTrees_iff, notMem_empty, iff_false, not_and]
  intro hV; have := one_le_card_of_isRootedOrderedTree hV; omega

/-- Root-branching representation of the 2-vertex tree `{[], [0]}`. -/
theorem treeBranch_one_nil :
    treeBranch 1 (fun _ : Fin 1 ↦ ({[]} : Finset (List ℕ))) = {[], [0]} := by
  ext w; rw [treeBranch_def]; simp

/-- Root-branching representation of the 3-vertex path `{[], [0], [0, 0]}`. -/
theorem treeBranch_one_chain :
    treeBranch 1 (fun _ : Fin 1 ↦ ({[], [0]} : Finset (List ℕ))) = {[], [0], [0, 0]} := by
  ext w; rw [treeBranch_def]; simp

/-- Root-branching representation of the 3-vertex cherry `{[], [0], [1]}`. -/
theorem treeBranch_two_cherry :
    treeBranch 2 (fun _ : Fin 2 ↦ ({[]} : Finset (List ℕ))) = {[], [0], [1]} := by
  ext w; cases w with | nil => simp [treeBranch_def] | cons a w' =>
  rw [cons_mem_treeBranch_iff]; simp only [mem_singleton, mem_insert, reduceCtorEq, List.cons.injEq,
    false_or]
  exact ⟨fun ⟨_, hw'⟩ ↦ by subst hw'; rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp,
    fun h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by omega, rfl⟩⟩

theorem finsetRootedOrderedTrees_one : finsetRootedOrderedTrees 1 = {{[]}} := by
  ext V; simp only [mem_finsetRootedOrderedTrees_iff, mem_singleton]; constructor
  · rintro ⟨hV, hc⟩; obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    have hnil := hV.1; rw [hx, mem_singleton] at hnil; exact hnil ▸ hx
  · rintro rfl; exact ⟨isRootedOrderedTree_singleton_nil, card_singleton _⟩

theorem finsetRootedOrderedTrees_two : finsetRootedOrderedTrees 2 = {{[], [0]}} := by
  ext V; simp only [mem_finsetRootedOrderedTrees_iff, mem_singleton]; constructor
  · rintro ⟨hV, hc⟩; obtain ⟨hF, hcard, hk_le⟩ := root_subtrees_props hV
    have hV_eq := eq_treeBranch_root hV
    generalize hk_eq : treeOffspringCount V [] = k at hV_eq hF hcard hk_le
    rcases eq_or_ne k 0 with rfl | hne
    · simp at hcard; omega
    · obtain rfl : k = 1 := by omega
      rw [hc, Fin.sum_univ_one, Fin.val_zero] at hcard
      have h0 : treeSubtree V [0] ∈ finsetRootedOrderedTrees 1 :=
        mem_finsetRootedOrderedTrees_iff.mpr ⟨hF 0, by omega⟩
      rw [finsetRootedOrderedTrees_one, mem_singleton] at h0
      exact hV_eq.trans (by
        rw [show (fun i : Fin 1 ↦ treeSubtree V [(i : ℕ)]) = fun _ ↦ {[]} from
          funext fun i ↦ by fin_cases i; exact h0, treeBranch_one_nil])
  · rintro rfl; rw [← treeBranch_one_nil]
    exact ⟨IsRootedOrderedTree.treeBranch fun _ ↦ isRootedOrderedTree_singleton_nil,
      by rw [card_treeBranch]; simp⟩

theorem finsetRootedOrderedTrees_three :
    finsetRootedOrderedTrees 3 = {{[], [0], [0, 0]}, {[], [0], [1]}} := by
  ext V; simp only [mem_finsetRootedOrderedTrees_iff, mem_insert, mem_singleton]; constructor
  · rintro ⟨hV, hc⟩; obtain ⟨hF, hcard, hk_le⟩ := root_subtrees_props hV
    have hV_eq := eq_treeBranch_root hV
    generalize hk_eq : treeOffspringCount V [] = k at hV_eq hF hcard hk_le
    rcases eq_or_ne k 0 with rfl | hne
    · simp at hcard; omega
    · rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · left; rw [hc, Fin.sum_univ_one, Fin.val_zero] at hcard
        have h0 : treeSubtree V [0] ∈ finsetRootedOrderedTrees 2 :=
          mem_finsetRootedOrderedTrees_iff.mpr ⟨hF 0, by omega⟩
        rw [finsetRootedOrderedTrees_two, mem_singleton] at h0
        exact hV_eq.trans (by
          rw [show (fun i : Fin 1 ↦ treeSubtree V [(i : ℕ)]) = fun _ ↦ {[], [0]} from
            funext fun i ↦ by fin_cases i; exact h0, treeBranch_one_chain])
      · right; rw [hc, Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at hcard
        have hg0 := one_le_card_of_isRootedOrderedTree (hF 0)
        have hg1 := one_le_card_of_isRootedOrderedTree (hF 1)
        simp only [Fin.val_zero, Fin.val_one] at hg0 hg1
        have h0 : treeSubtree V [0] ∈ finsetRootedOrderedTrees 1 :=
          mem_finsetRootedOrderedTrees_iff.mpr ⟨hF 0, by omega⟩
        have h1 : treeSubtree V [1] ∈ finsetRootedOrderedTrees 1 :=
          mem_finsetRootedOrderedTrees_iff.mpr ⟨hF 1, by omega⟩
        rw [finsetRootedOrderedTrees_one, mem_singleton] at h0 h1
        exact hV_eq.trans (by
          rw [show (fun i : Fin 2 ↦ treeSubtree V [(i : ℕ)]) = fun _ ↦ {[]} from
            funext fun i ↦ by fin_cases i <;> assumption, treeBranch_two_cherry])
  · rintro (rfl | rfl)
    · have ht1 : ({[], [0]} : Finset (List ℕ)) ∈ finsetRootedOrderedTrees 2 := by
        rw [finsetRootedOrderedTrees_two]; exact mem_singleton_self _
      rw [← treeBranch_one_chain]
      exact ⟨IsRootedOrderedTree.treeBranch fun _ ↦ (mem_finsetRootedOrderedTrees_iff.mp ht1).1,
        by rw [card_treeBranch]; simp⟩
    · rw [← treeBranch_two_cherry]
      exact ⟨IsRootedOrderedTree.treeBranch fun _ ↦ isRootedOrderedTree_singleton_nil,
        by rw [card_treeBranch]; simp⟩

/-- Computable finite set of `m`-tuples of rooted ordered trees whose vertex counts sum to `n`. -/
@[expose] def finsetRootedOrderedForests (m n : ℕ) : Finset (Fin m → Finset (List ℕ)) :=
  (Fintype.piFinset fun _ : Fin m ↦ finsetRootedOrderedTreesUpTo n).filter
    (fun F ↦ ∑ i : Fin m, (F i).card = n)

/-- Unfolding formula for `ProbabilityTheory.finsetRootedOrderedForests`. -/
theorem finsetRootedOrderedForests_def (m n : ℕ) :
    finsetRootedOrderedForests m n = (Fintype.piFinset fun _ : Fin m ↦
      finsetRootedOrderedTreesUpTo n).filter (fun F ↦ ∑ i : Fin m, (F i).card = n) := rfl

/-- Membership characterization for `ProbabilityTheory.finsetRootedOrderedForests`. -/
@[simp, grind =]
theorem mem_finsetRootedOrderedForests_iff {m n : ℕ} {F : Fin m → Finset (List ℕ)} :
    F ∈ finsetRootedOrderedForests m n ↔
      (∀ i : Fin m, IsRootedOrderedTree (F i)) ∧ ∑ i : Fin m, (F i).card = n := by
  rw [finsetRootedOrderedForests_def, mem_filter, Fintype.mem_piFinset]
  simp_rw [mem_finsetRootedOrderedTreesUpTo_iff]
  refine ⟨fun ⟨hF, hsum⟩ ↦ ⟨fun i ↦ (hF i).1, hsum⟩, fun ⟨hF, hsum⟩ ↦ ⟨fun i ↦ ⟨hF i, ?_⟩, hsum⟩⟩
  rw [← hsum]; exact Finset.single_le_sum (f := fun j : Fin m ↦ (F j).card)
    (fun _ _ ↦ Nat.zero_le _) (mem_univ i)

end FiniteTreesAndForests

section TreeWeights

/-- Multiplicative outdegree weight $W_b(V) = \prod_{u \in V} b(k_u(V))$ of a finite word set `V`
with respect to a weight sequence `b : ℕ → R`. -/
@[expose] def orderedTreeWeight {R : Type*} [CommMonoid R] (b : ℕ → R)
    (V : Finset (List ℕ)) : R := ∏ u ∈ V, b (treeOffspringCount V u)

/-- Unfolding formula for `ProbabilityTheory.orderedTreeWeight`. -/
theorem orderedTreeWeight_def {R : Type*} [CommMonoid R] (b : ℕ → R)
    (V : Finset (List ℕ)) : orderedTreeWeight b V = ∏ u ∈ V, b (treeOffspringCount V u) := rfl

@[simp, grind =]
theorem orderedTreeWeight_singleton_nil {R : Type*} [CommMonoid R] (b : ℕ → R) :
    orderedTreeWeight b {[]} = b 0 := by
  rw [orderedTreeWeight_def, prod_singleton, treeOffspringCount_singleton_nil]

/-- Outdegree-count product formula for `ProbabilityTheory.orderedTreeWeight`:
$W_b(V) = \prod_{j=0}^{|V|-1} b(j)^{|\{u \in V : k_u(V) = j\}|}$. -/
theorem orderedTreeWeight_eq_prod_range {R : Type*} [CommMonoid R] (b : ℕ → R)
    (V : Finset (List ℕ)) :
    orderedTreeWeight b V =
      ∏ j ∈ Finset.range V.card, b j ^ (V.filter fun u ↦ treeOffspringCount V u = j).card := by
  rw [orderedTreeWeight_def, ← Finset.prod_fiberwise_of_maps_to (s := V) (t := Finset.range V.card)
    (g := fun u ↦ treeOffspringCount V u)
    (fun u hu ↦ Finset.mem_range.mpr (treeOffspringCount_lt_card hu))
    (fun u ↦ b (treeOffspringCount V u))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [← Finset.prod_const]
  exact Finset.prod_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]

/-- Finitely supported product formula for `ProbabilityTheory.orderedTreeWeight`:
$W_b(V) = \prod^{\mathrm{fin}}_{j \in \mathbb{N}} b(j)^{|\{u \in V : k_u(V) = j\}|}$. -/
theorem orderedTreeWeight_eq_finprod {R : Type*} [CommMonoid R] (b : ℕ → R)
    (V : Finset (List ℕ)) :
    orderedTreeWeight b V =
      ∏ᶠ j : ℕ, b j ^ (V.filter fun u ↦ treeOffspringCount V u = j).card := by
  rw [orderedTreeWeight_eq_prod_range, eq_comm]
  refine finprod_eq_prod_of_mulSupport_subset
    (fun j ↦ b j ^ (V.filter fun u ↦ treeOffspringCount V u = j).card)
    (s := Finset.range V.card) fun j hj ↦ ?_
  rw [Function.mem_mulSupport] at hj; rw [Finset.mem_coe, Finset.mem_range]; by_contra hge
  refine hj ?_; have hempty : (V.filter fun u ↦ treeOffspringCount V u = j) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro u hu heq; have := treeOffspringCount_lt_card hu; omega
  rw [hempty, Finset.card_empty, pow_zero]

/-- Root-branching factorization of `ProbabilityTheory.orderedTreeWeight`:
$W_b(\mathrm{treeBranch}\;k\;F) = b(k) \prod_{i=0}^{k-1} W_b(F_i)$. -/
theorem orderedTreeWeight_treeBranch {R : Type*} [CommMonoid R] (b : ℕ → R)
    {k : ℕ} {F : Fin k → Finset (List ℕ)} (hF : ∀ i, IsRootedOrderedTree (F i)) :
    orderedTreeWeight b (treeBranch k F) = b k * ∏ i : Fin k, orderedTreeWeight b (F i) := by
  rw [orderedTreeWeight_def]; nth_rw 1 [treeBranch_def]
  rw [prod_insert (by simp), treeOffspringCount_treeBranch_nil hF]; congr 1; rw [prod_biUnion]
  · refine prod_congr rfl fun i _ ↦ ?_
    rw [prod_image fun w₁ _ w₂ _ h ↦ (List.cons.inj h).2, orderedTreeWeight_def]
    exact prod_congr rfl fun w _ ↦ by rw [treeOffspringCount_treeBranch_cons]
  · intro i₁ _ i₂ _ hne; refine disjoint_left.mpr fun u hu₁ hu₂ ↦ hne ?_
    rcases mem_image.mp hu₁ with ⟨w₁, _, rfl⟩; rcases mem_image.mp hu₂ with ⟨w₂, _, h⟩
    exact Fin.ext (List.cons.inj h).1.symm

/-- Monoid homomorphisms commute with `ProbabilityTheory.orderedTreeWeight`. -/
theorem map_orderedTreeWeight {R S : Type*} [CommMonoid R] [CommMonoid S] (φ : R →* S)
    (b : ℕ → R) (V : Finset (List ℕ)) :
    φ (orderedTreeWeight b V) = orderedTreeWeight (φ ∘ b) V := by simp [orderedTreeWeight_def]

end TreeWeights

section PreOrder

/-- Lexicographic order on Ulam–Harris words `List ℕ`, corresponding to pre-order traversal on
rooted ordered trees. -/
@[expose] def preOrderLe : List ℕ → List ℕ → Prop
  | [], _ => True
  | _ :: _, [] => False
  | a :: u, b :: v => a < b ∨ (a = b ∧ preOrderLe u v)

instance instDecidableRelPreOrderLe : DecidableRel preOrderLe
  | [], _ => isTrue trivial
  | _ :: _, [] => isFalse not_false
  | a :: u, b :: v => let _ := instDecidableRelPreOrderLe u v
    inferInstanceAs (Decidable (a < b ∨ (a = b ∧ preOrderLe u v)))

instance instIsTransPreOrderLe : IsTrans (List ℕ) preOrderLe where
  trans a b c hab hbc := by
    induction a generalizing b c with
    | nil => cases c <;> trivial
    | cons x u ih =>
      cases b with | nil => exact False.elim hab | cons y v =>
      cases c with | nil => exact False.elim hbc | cons z w =>
      rcases hab with hxy | ⟨rfl, huv⟩ <;> rcases hbc with hyz | ⟨rfl, hvw⟩
      · exact Or.inl (lt_trans hxy hyz)
      · exact Or.inl hxy
      · exact Or.inl hyz
      · exact Or.inr ⟨rfl, ih v w huv hvw⟩

instance instAntisymmPreOrderLe : Std.Antisymm preOrderLe where
  antisymm a b hab hba := by
    induction a generalizing b with
    | nil => cases b with | nil => rfl | cons _ _ => exact False.elim hba
    | cons x u ih => cases b with | nil => exact False.elim hab | cons y v =>
      rcases hab with hxy | ⟨rfl, huv⟩ <;> rcases hba with hyx | ⟨_, hvu⟩ <;>
        first | omega | exact congrArg (x :: ·) (ih v huv hvu)

instance instTotalPreOrderLe : Std.Total preOrderLe where
  total a b := by
    induction a generalizing b with
    | nil => exact Or.inl trivial
    | cons x u ih => cases b with | nil => exact Or.inr trivial | cons y v =>
      rcases lt_trichotomy x y with hxy | rfl | hyx
      · exact Or.inl (Or.inl hxy)
      · exact (ih v).imp (fun h ↦ Or.inr ⟨rfl, h⟩) (fun h ↦ Or.inr ⟨rfl, h⟩)
      · exact Or.inr (Or.inl hyx)

/-- Pre-order traversal list of a finite word set `V : Finset (List ℕ)` obtained by sorting `V`
with respect to lexicographic order `ProbabilityTheory.preOrderLe`. -/
@[expose] def treePreOrder (V : Finset (List ℕ)) : List (List ℕ) := V.sort preOrderLe

/-- Unfolding formula for `ProbabilityTheory.treePreOrder`. -/
theorem treePreOrder_def (V : Finset (List ℕ)) : treePreOrder V = V.sort preOrderLe := rfl

@[simp, grind =]
theorem length_treePreOrder (V : Finset (List ℕ)) : (treePreOrder V).length = V.card :=
  Finset.length_sort preOrderLe

@[simp, grind =]
theorem mem_treePreOrder_iff {V : Finset (List ℕ)} {u : List ℕ} :
    u ∈ treePreOrder V ↔ u ∈ V := Finset.mem_sort preOrderLe

theorem nodup_treePreOrder (V : Finset (List ℕ)) : (treePreOrder V).Nodup :=
  Finset.sort_nodup (s := V) (r := preOrderLe)

@[simp]
theorem treePreOrder_singleton_nil : treePreOrder {[]} = [[]] :=
  Finset.sort_singleton (r := preOrderLe) []

/-- Pre-order traversal of `treeBranch k F` visits `[]` followed by the shifted pre-order
traversals of `F 0, ..., F (k - 1)` in order. -/
theorem treePreOrder_treeBranch (k : ℕ) (F : Fin k → Finset (List ℕ)) :
    treePreOrder (treeBranch k F) =
      [] :: ((List.finRange k).map fun i ↦
        (treePreOrder (F i)).map (fun w ↦ (i : ℕ) :: w)).flatten := by
  let blocks : List (List (List ℕ)) :=
    (List.finRange k).map fun i ↦ (treePreOrder (F i)).map (fun w ↦ (i : ℕ) :: w)
  let L : List (List ℕ) := [] :: blocks.flatten
  have hL_nodup : L.Nodup := by
    rw [List.nodup_cons]; refine ⟨by simp [blocks], ?_⟩; rw [List.nodup_flatten]; refine ⟨?_, ?_⟩
    · intro b hb; rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
      exact (nodup_treePreOrder (F i)).map List.cons_injective
    · rw [List.pairwise_map]
      refine (List.nodup_finRange k).pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦ ?_
      rw [List.disjoint_left]; intro x hx₁ hx₂
      rcases List.mem_map.mp hx₁ with ⟨u₁, _, rfl⟩; rcases List.mem_map.mp hx₂ with ⟨u₂, _, heq⟩
      exact hne (Fin.ext (List.cons.inj heq).1.symm)
  have hL_toFinset : L.toFinset = treeBranch k F := by
    ext w; rw [List.mem_toFinset]; cases w with
    | nil => rw [treeBranch_def]; simp [L]
    | cons j w' =>
      rw [cons_mem_treeBranch_iff]; constructor
      · intro hw; rcases List.mem_cons.mp hw with hnil | hw'
        · cases hnil
        · rcases List.mem_flatten.mp hw' with ⟨b, hb, hmem⟩
          rcases List.mem_map.mp hb with ⟨i, _, rfl⟩; rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
          rcases List.cons.inj heq with ⟨rfl, rfl⟩; exact ⟨i.isLt, mem_treePreOrder_iff.mp hu⟩
      · rintro ⟨hj, hw'⟩; exact List.mem_cons_of_mem _ <| List.mem_flatten.mpr
          ⟨_, List.mem_map.mpr ⟨⟨j, hj⟩, List.mem_finRange _, rfl⟩,
            List.mem_map.mpr ⟨w', mem_treePreOrder_iff.mpr hw', rfl⟩⟩
  have hL_pairwise : L.Pairwise preOrderLe := by
    rw [List.pairwise_cons]; refine ⟨fun x _ ↦ by cases x <;> trivial, ?_⟩
    rw [List.pairwise_flatten]; refine ⟨?_, ?_⟩
    · intro b hb; rcases List.mem_map.mp hb with ⟨i, _, rfl⟩; rw [List.pairwise_map]
      exact (Finset.pairwise_sort (F i) preOrderLe).imp fun h ↦ Or.inr ⟨rfl, h⟩
    · rw [List.pairwise_map]
      have hfin : (List.finRange k).Pairwise (· < ·) := by simp [List.finRange]
      refine hfin.imp fun {i₁ i₂} hi u₁ hu₁ u₂ hu₂ ↦ ?_
      rcases List.mem_map.mp hu₁ with ⟨w₁, _, rfl⟩
      rcases List.mem_map.mp hu₂ with ⟨w₂, _, rfl⟩; exact Or.inl hi
  rw [treePreOrder_def, ← hL_toFinset]
  exact (List.toFinset_sort preOrderLe hL_nodup).mpr hL_pairwise

end PreOrder

end ProbabilityTheory

end
