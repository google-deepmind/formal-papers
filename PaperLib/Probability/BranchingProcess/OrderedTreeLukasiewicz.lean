module

public import PaperLib.Combinatorics.Enumerative.Lukasiewicz
public import PaperLib.Probability.BranchingProcess.LukasiewiczWalk

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex

/-!
# Rooted Ordered Trees, Łukasiewicz Walk Bijection, Cycle Lemma, and Tree Reduction

This module develops the combinatorial coding of finite rooted ordered Ulam–Harris trees
(`ProbabilityTheory.IsRootedOrderedTree`) by Łukasiewicz walks and lattice paths
(`LukasiewiczPath`):

1. **Degree and leaf statistics**: degree counts `ProbabilityTheory.treeDegreeCount`, leaf count
   `ProbabilityTheory.treeLeafCount`, maximum outdegree `ProbabilityTheory.treeMaxOutdegree`, the
   handshaking identity $\sum_{u \in V} k_u(V) = |V| - 1$, and the degree-count partition
   $\sum_{i=0}^{|V|} N_i(V) = |V|$.
2. **Lexicographic depth-first traversal and Łukasiewicz walk bijection**: depth-first ordering
   `ProbabilityTheory.orderedTreeLexList`, the Łukasiewicz walk
   `ProbabilityTheory.orderedTreeLukasiewiczWalk`, the path predicate
   `ProbabilityTheory.IsLukasiewiczWalkPath`, the explicit bijection
   `ProbabilityTheory.orderedTreeLukasiewiczEquiv` between rooted ordered trees of size $n$ and
   Łukasiewicz walk paths of length $n$, degree-count correspondence, and equivalence with
   `LukasiewiczPath (n - 1)` for $n \ge 1$.
3. **Kemperman's Cycle Lemma**: cyclic shifts `ProbabilityTheory.cyclicShiftTuple` and
   `ProbabilityTheory.cyclicShiftWalk`, and uniqueness of the cyclic rotation yielding a
   Łukasiewicz walk path (`ProbabilityTheory.existsUnique_cyclicShift_isLukasiewiczWalkPath`).
4. **Reduced ordered trees**: contraction of outdegree-$1$ vertices
   `ProbabilityTheory.reducedOrderedTree`, preservation of non-unit degree counts, erasure of
   outdegree-$1$ vertices, size formula $|V_{\mathrm{red}}| = |V| - N_1(V)$, and filtering of
   zero steps from the Łukasiewicz walk
   (`ProbabilityTheory.IsRootedOrderedTree.lukasiewiczSteps_reducedOrderedTree`).

## Main declarations

- `ProbabilityTheory.treeDegreeCount`, `ProbabilityTheory.treeLeafCount`,
  `ProbabilityTheory.treeMaxOutdegree`, `ProbabilityTheory.IsRootedOrderedTree.card_pos`,
  `ProbabilityTheory.IsRootedOrderedTree.sum_treeOffspringCount_eq_card_sub_one`,
  `ProbabilityTheory.IsRootedOrderedTree.sum_treeDegreeCount_eq_card`,
  `ProbabilityTheory.IsRootedOrderedTree.treeMaxOutdegree_le_iff`: degree and leaf statistics.
- `ProbabilityTheory.orderedTreeLexList`, `ProbabilityTheory.orderedTreeLukasiewiczWalk`,
  `ProbabilityTheory.orderedTreeLukasiewiczSteps`, `ProbabilityTheory.IsLukasiewiczWalkPath`,
  `ProbabilityTheory.orderedTreeLukasiewiczEquiv`,
  `ProbabilityTheory.lukasiewiczWalkPathEquivLukasiewiczPath`: lexicographic traversal and
  Łukasiewicz walk bijection.
- `ProbabilityTheory.cyclicShiftTuple`, `ProbabilityTheory.cyclicShiftWalk`,
  `ProbabilityTheory.existsUnique_cyclicShift_isLukasiewiczWalkPath`: Kemperman's Cycle Lemma.
- `ProbabilityTheory.reducedOrderedTree`,
  `ProbabilityTheory.IsRootedOrderedTree.reducedOrderedTree`,
  `ProbabilityTheory.IsRootedOrderedTree.treeDegreeCount_reducedOrderedTree_of_ne_one`,
  `ProbabilityTheory.IsRootedOrderedTree.treeDegreeCount_reducedOrderedTree_one`,
  `ProbabilityTheory.IsRootedOrderedTree.card_reducedOrderedTree`,
  `ProbabilityTheory.IsRootedOrderedTree.lukasiewiczSteps_reducedOrderedTree`,
  `ProbabilityTheory.exists_concrete_orderedTree_stats`: reduced ordered trees and non-vacuity
  witnesses.

## References

* Vanessa Dan, *On the degree distribution of large tentacular Bienaymé-Galton-Watson trees*,
  arXiv:2607.14792 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open Finset

/-! ### 1. Degree and leaf statistics on `Finset (List ℕ)` -/

section DegreeStatistics

/-- Number $N_i(V) = |\{u \in V : k_u(V) = i\}|$ of vertices in $V$ with offspring count $i$. -/
@[expose] def treeDegreeCount (i : ℕ) (V : Finset (List ℕ)) : ℕ :=
  #{u ∈ V | treeOffspringCount V u = i}

/-- Pointwise evaluation of `ProbabilityTheory.treeDegreeCount`. -/
@[simp, grind =]
theorem treeDegreeCount_apply (i : ℕ) (V : Finset (List ℕ)) :
    treeDegreeCount i V = #{u ∈ V | treeOffspringCount V u = i} := rfl

/-- Number $N_0(V)$ of leaves (vertices with offspring count $0$) in $V$. -/
@[expose] def treeLeafCount (V : Finset (List ℕ)) : ℕ :=
  treeDegreeCount 0 V

/-- Definitional unfolding of `ProbabilityTheory.treeLeafCount`. -/
@[simp, grind =]
theorem treeLeafCount_def (V : Finset (List ℕ)) :
    treeLeafCount V = treeDegreeCount 0 V := rfl

/-- Maximum offspring count $\max_{u \in V} k_u(V)$ over vertices of $V$
($0$ when $V = \emptyset$). -/
@[expose] def treeMaxOutdegree (V : Finset (List ℕ)) : ℕ :=
  V.sup (treeOffspringCount V)

/-- Pointwise evaluation of `ProbabilityTheory.treeMaxOutdegree`. -/
@[simp, grind =]
theorem treeMaxOutdegree_apply (V : Finset (List ℕ)) :
    treeMaxOutdegree V = V.sup (treeOffspringCount V) := rfl

/-- Every rooted ordered tree $V$ contains the root $[]$ and has positive cardinality. -/
theorem IsRootedOrderedTree.card_pos {V : Finset (List ℕ)} (hV : IsRootedOrderedTree V) :
    0 < V.card :=
  Finset.card_pos.mpr ⟨[], hV.1⟩

/-- Handshaking identity $\sum_{u \in V} k_u(V) = |V| - 1$ for any finite rooted ordered tree. -/
theorem IsRootedOrderedTree.sum_treeOffspringCount_eq_card_sub_one {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) :
    ∑ u ∈ V, treeOffspringCount V u = V.card - 1 := by
  have hbij : (∑ u ∈ V, treeOffspringCount V u) = (V.erase []).card := by
    simp_rw [treeOffspringCount_apply]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ ↦ p.1 ++ [p.2]) ?_ ?_ ?_
    · rintro ⟨u, j⟩ hp
      simp only [mem_sigma, mem_treeChildIndices_iff] at hp
      exact mem_erase.mpr ⟨by simp, hp.2⟩
    · rintro ⟨u₁, j₁⟩ _ ⟨u₂, j₂⟩ _ heq
      have hlen : u₁.length = u₂.length := by simpa using congrArg List.length heq
      obtain ⟨rfl, htail⟩ := List.append_inj heq hlen
      simp only [List.singleton_inj] at htail; subst htail; rfl
    · intro w hw
      obtain ⟨hne, hwV⟩ := mem_erase.mp hw
      have hlast : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
      have hpar : w.dropLast ∈ V := hV.2.1 ⟨[w.getLast hne], hlast⟩ hwV
      exact ⟨⟨w.dropLast, w.getLast hne⟩,
        mem_sigma.mpr ⟨hpar, mem_treeChildIndices_iff.mpr (hlast.symm ▸ hwV)⟩, hlast⟩
  rw [hbij, card_erase_of_mem hV.1]

/-- Degree-count partition $\sum_{i=0}^{|V|} N_i(V) = |V|$ for any rooted ordered tree $V$. -/
theorem IsRootedOrderedTree.sum_treeDegreeCount_eq_card {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) :
    ∑ i ∈ range (V.card + 1), treeDegreeCount i V = V.card := by
  symm
  refine card_eq_sum_card_fiberwise fun u hu ↦ mem_range.mpr ?_
  have hle : treeOffspringCount V u ≤ ∑ v ∈ V, treeOffspringCount V v :=
    single_le_sum (fun _ _ ↦ Nat.zero_le _) hu
  rw [hV.sum_treeOffspringCount_eq_card_sub_one] at hle
  have hpos := hV.card_pos; omega

/-- Maximum outdegree bound: $\max_{u \in V} k_u(V) \le d$ holds if and only if
$k_u(V) \le d$ for every $u \in V$. -/
theorem IsRootedOrderedTree.treeMaxOutdegree_le_iff {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) (d : ℕ) :
    treeMaxOutdegree V ≤ d ↔ ∀ u ∈ V, treeOffspringCount V u ≤ d := by
  have hne : V.Nonempty := ⟨[], hV.1⟩
  rw [treeMaxOutdegree_apply, ← Finset.sup'_eq_sup hne, Finset.sup'_le_iff]

end DegreeStatistics

/-! ### 2. Root-branching decomposition, lexicographic traversal, and Łukasiewicz walk -/

section RootBranchingHelpers

private lemma child_mem_of_lt {V : Finset (List ℕ)} (hV : IsRootedOrderedTree V) {j : ℕ}
    (hj : j < treeOffspringCount V []) : [j] ∈ V := by
  simpa using (hV.snoc_mem_iff_lt_treeOffspringCount (u := []) (j := j)).mpr hj

private lemma eq_treeBranch_of_isRootedOrderedTree {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) :
    V = ProbabilityTheory.treeBranch (treeOffspringCount V [])
      (fun i : Fin (treeOffspringCount V []) ↦ ProbabilityTheory.treeSubtree V [(i : ℕ)]) := by
  ext w
  cases w with
  | nil => simp [hV.1, treeBranch_def]
  | cons j u =>
    rw [cons_mem_treeBranch_iff]
    refine ⟨fun hw ↦ ?_, fun ⟨hj, hu⟩ ↦ ?_⟩
    · have hjmem : [j] ∈ V := hV.2.1 ⟨u, rfl⟩ hw
      have hj : j < treeOffspringCount V [] :=
        hV.snoc_mem_iff_lt_treeOffspringCount.mp (by simpa using hjmem)
      exact ⟨hj, (mem_treeSubtree_iff hjmem u).mpr (by simpa using hw)⟩
    · have hjmem := child_mem_of_lt hV hj
      simpa using (mem_treeSubtree_iff hjmem u).mp hu

private lemma eq_treeBranch_of_offspringCount {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) {k : ℕ} (hk : treeOffspringCount V [] = k) :
    V = ProbabilityTheory.treeBranch k
      (fun i : Fin k ↦ ProbabilityTheory.treeSubtree V [(i : ℕ)]) := by
  subst hk; exact eq_treeBranch_of_isRootedOrderedTree hV

private lemma card_treeBranch (k : ℕ) (F : Fin k → Finset (List ℕ)) :
    (ProbabilityTheory.treeBranch k F).card = 1 + ∑ i : Fin k, (F i).card := by
  rw [treeBranch_def, card_insert_of_notMem (by simp), card_biUnion]
  · rw [add_comm]; congr 1
    refine sum_congr rfl fun i _ ↦ card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
  · intro i _ j _ hij
    refine disjoint_left.mpr fun w hwi hwj ↦ hij ?_
    rcases mem_image.mp hwi with ⟨u, _, rfl⟩
    rcases mem_image.mp hwj with ⟨v, _, h⟩
    exact Fin.ext (List.cons.inj h).1.symm

private lemma card_treeSubtree_singleton_lt {V : Finset (List ℕ)} {j : ℕ}
    (h0 : [] ∈ V) (hj : [j] ∈ V) :
    (ProbabilityTheory.treeSubtree V [j]).card < V.card := by
  have hle : (ProbabilityTheory.treeSubtree V [j]).card ≤ (V.erase []).card := by
    refine Finset.card_le_card_of_injOn (fun w ↦ j :: w) ?_ ?_
    · intro w hw
      refine mem_erase.mpr ⟨by simp, ?_⟩
      simpa using (mem_treeSubtree_iff hj w).mp hw
    · intro _ _ _ _ h; exact (List.cons.inj h).2
  rw [card_erase_of_mem h0] at hle
  have hpos : 0 < V.card := Finset.card_pos.mpr ⟨[], h0⟩; omega

private lemma treeOffspringCount_treeBranch_nil' {k : ℕ} {F : Fin k → Finset (List ℕ)}
    (hF : ∀ i, IsRootedOrderedTree (F i)) :
    treeOffspringCount (ProbabilityTheory.treeBranch k F) [] = k := by
  have h : treeChildIndices (ProbabilityTheory.treeBranch k F) [] = range k := by
    ext j
    rw [mem_treeChildIndices_iff, List.nil_append, cons_mem_treeBranch_iff, mem_range]
    exact ⟨fun ⟨hj, _⟩ ↦ hj, fun hj ↦ ⟨hj, (hF ⟨j, hj⟩).1⟩⟩
  rw [treeOffspringCount_apply, h, card_range]

private lemma treeOffspringCount_treeBranch_cons {k : ℕ} {F : Fin k → Finset (List ℕ)}
    (i : Fin k) (w : List ℕ) :
    treeOffspringCount (ProbabilityTheory.treeBranch k F) ((i : ℕ) :: w) =
      treeOffspringCount (F i) w := by
  simp only [treeOffspringCount_apply]; congr 1; ext j; simp [mem_treeChildIndices_iff]

private lemma treeSubtree_singleton_treeBranch' {k : ℕ} {F : Fin k → Finset (List ℕ)}
    (hF : ∀ i, IsRootedOrderedTree (F i)) (i : Fin k) :
    ProbabilityTheory.treeSubtree (ProbabilityTheory.treeBranch k F) [(i : ℕ)] = F i := by
  have hmem : ([(i : ℕ)] : List ℕ) ∈ ProbabilityTheory.treeBranch k F :=
    cons_mem_treeBranch_iff.mpr ⟨i.isLt, (hF i).1⟩
  ext w
  rw [mem_treeSubtree_iff hmem, List.singleton_append, cons_mem_treeBranch_iff]
  exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨i.isLt, hw⟩⟩

private lemma treeDegreeCount_treeBranch {k : ℕ} {F : Fin k → Finset (List ℕ)}
    (hF : ∀ i, IsRootedOrderedTree (F i)) (d : ℕ) :
    treeDegreeCount d (ProbabilityTheory.treeBranch k F) =
      (if k = d then 1 else 0) + ∑ i : Fin k, treeDegreeCount d (F i) := by
  simp only [treeDegreeCount_apply]
  rw [treeBranch_def, filter_insert, ← treeBranch_def, treeOffspringCount_treeBranch_nil' hF]
  have hcard :
      #{u ∈ (univ : Finset (Fin k)).biUnion fun i ↦ (F i).image (fun w ↦ (i : ℕ) :: w) |
        treeOffspringCount (ProbabilityTheory.treeBranch k F) u = d} =
      ∑ i : Fin k, #{w ∈ F i | treeOffspringCount (F i) w = d} := by
    rw [filter_biUnion, card_biUnion]
    · refine sum_congr rfl fun i _ ↦ ?_
      rw [filter_image, card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2]
      congr 1; ext w; simp only [mem_filter, treeOffspringCount_treeBranch_cons]
    · intro i _ j _ hij
      refine disjoint_left.mpr fun u hui huj ↦ hij ?_
      simp only [mem_filter, mem_image] at hui huj
      rcases hui with ⟨⟨w₁, _, rfl⟩, _⟩; rcases huj with ⟨⟨w₂, _, h⟩, _⟩
      exact Fin.ext (List.cons.inj h).1.symm
  have hnotmem : [] ∉
      {u ∈ (univ : Finset (Fin k)).biUnion fun i ↦ (F i).image (fun w ↦ (i : ℕ) :: w) |
        treeOffspringCount (ProbabilityTheory.treeBranch k F) u = d} := by
    intro h
    simp only [mem_filter, mem_biUnion, mem_univ, mem_image, reduceCtorEq,
      and_false, exists_false, false_and] at h
  split_ifs with hkd
  · rw [card_insert_of_notMem hnotmem, hcard]; ring
  · rw [hcard, zero_add]

end RootBranchingHelpers

section LexAndLukasiewiczWalk

/-- The list of words in $V$ sorted in increasing lexicographic order. -/
@[expose] def orderedTreeLexList (V : Finset (List ℕ)) : List (List ℕ) :=
  V.sort (· ≤ ·)

/-- Definitional unfolding of `ProbabilityTheory.orderedTreeLexList`. -/
theorem orderedTreeLexList_def (V : Finset (List ℕ)) :
    orderedTreeLexList V = V.sort (· ≤ ·) := rfl

/-- Length of `ProbabilityTheory.orderedTreeLexList` equals `V.card`. -/
@[simp, grind =]
theorem length_orderedTreeLexList (V : Finset (List ℕ)) :
    (orderedTreeLexList V).length = V.card :=
  V.length_sort _

/-- Membership in `ProbabilityTheory.orderedTreeLexList` coincides with membership in $V$. -/
@[simp, grind =]
theorem mem_orderedTreeLexList {V : Finset (List ℕ)} {u : List ℕ} :
    u ∈ orderedTreeLexList V ↔ u ∈ V :=
  V.mem_sort _

/-- `ProbabilityTheory.orderedTreeLexList` has no duplicate elements. -/
theorem nodup_orderedTreeLexList (V : Finset (List ℕ)) :
    (orderedTreeLexList V).Nodup :=
  V.sort_nodup _

private lemma orderedTreeLexList_treeBranch (k : ℕ) (F : Fin k → Finset (List ℕ)) :
    orderedTreeLexList (ProbabilityTheory.treeBranch k F) =
      [] :: (List.finRange k).flatMap fun i : Fin k ↦
        (orderedTreeLexList (F i)).map ((i : ℕ) :: ·) := by
  let L : List (List ℕ) :=
    [] :: (List.finRange k).flatMap fun i : Fin k ↦
      (orderedTreeLexList (F i)).map ((i : ℕ) :: ·)
  have hmem : ∀ w : List ℕ, w ∈ L ↔ w ∈ ProbabilityTheory.treeBranch k F := by
    intro w
    cases w with
    | nil => simp [L, treeBranch_def]
    | cons j u =>
      simp only [L, List.mem_cons, reduceCtorEq, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map, List.cons.injEq, mem_orderedTreeLexList, false_or, cons_mem_treeBranch_iff]
      refine ⟨?_, fun ⟨hj, hu⟩ ↦ ⟨⟨j, hj⟩, u, hu, rfl, rfl⟩⟩
      rintro ⟨i, v, hv, rfl, rfl⟩; exact ⟨i.isLt, hv⟩
  have hpair : L.Pairwise (· ≤ ·) := by
    refine List.pairwise_cons.mpr ⟨fun w _ ↦ ?_, ?_⟩
    · cases w with
      | nil => exact le_rfl
      | cons _ _ => exact le_of_lt List.Lex.nil
    · rw [List.pairwise_flatMap]
      refine ⟨fun i _ ↦ ?_, List.pairwise_iff_getElem.mpr fun a b ha hb hab x hx y hy ↦ ?_⟩
      · exact ((F i).pairwise_sort (· ≤ ·)).map ((i : ℕ) :: ·) fun u v huv ↦ by
          rcases le_iff_lt_or_eq.mp huv with hlt | rfl
          · exact le_of_lt (List.Lex.cons hlt)
          · exact le_rfl
      · simp only [List.getElem_finRange, List.mem_map] at hx hy
        rcases hx with ⟨u', _, rfl⟩; rcases hy with ⟨v', _, rfl⟩
        exact le_of_lt (List.Lex.rel (Fin.mk_lt_mk.mpr hab))
  have hnodup : L.Nodup := by
    refine List.nodup_cons.mpr ⟨by simp, List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩⟩
    · exact (nodup_orderedTreeLexList (F i)).map List.cons_injective
    · refine (List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij ↦ ?_
      refine List.disjoint_left.mpr fun w hwi hwj ↦ hij ?_
      simp only [List.mem_map] at hwi hwj
      rcases hwi with ⟨u', _, rfl⟩; rcases hwj with ⟨v', _, h⟩
      exact Fin.ext (List.cons.inj h).1.symm
  have hperm : (orderedTreeLexList (ProbabilityTheory.treeBranch k F)).Perm L :=
    (List.perm_ext_iff_of_nodup (nodup_orderedTreeLexList _) hnodup).mpr fun w ↦ by
      rw [mem_orderedTreeLexList, hmem]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    ((ProbabilityTheory.treeBranch k F).pairwise_sort (· ≤ ·)) hpair

/-- The Łukasiewicz walk $W_V : \mathrm{Fin}(|V| + 1) \to \mathbb{Z}$ of a finite word set $V$,
starting at $W_V(0) = 0$ with step $W_V(i + 1) - W_V(i) = k_{u_i}(V) - 1$ along the lexicographic
traversal $u_0 <_{\mathrm{lex}} \dots <_{\mathrm{lex}} u_{|V|-1}$. -/
@[expose] def orderedTreeLukasiewiczWalk (V : Finset (List ℕ)) (k : Fin (V.card + 1)) : ℤ :=
  ∑ j : Fin k.val, ((treeOffspringCount V ((orderedTreeLexList V)[j.val]'(by
    rw [length_orderedTreeLexList]; omega)) : ℤ) - 1)

/-- At step $0$, `ProbabilityTheory.orderedTreeLukasiewiczWalk` equals $0$. -/
@[simp, grind =]
theorem orderedTreeLukasiewiczWalk_zero (V : Finset (List ℕ)) :
    orderedTreeLukasiewiczWalk V 0 = 0 := by
  rw [orderedTreeLukasiewiczWalk]; exact sum_eq_zero fun j _ ↦ Fin.elim0 j

/-- Step recurrence for `ProbabilityTheory.orderedTreeLukasiewiczWalk`. -/
theorem orderedTreeLukasiewiczWalk_succ (V : Finset (List ℕ)) (i : Fin V.card) :
    orderedTreeLukasiewiczWalk V i.succ =
      orderedTreeLukasiewiczWalk V i.castSucc +
        (treeOffspringCount V ((orderedTreeLexList V)[i.val]'(by
          rw [length_orderedTreeLexList]; exact i.isLt)) : ℤ) - 1 := by
  simp only [orderedTreeLukasiewiczWalk, Fin.val_succ, Fin.val_castSucc]
  rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; ring

/-- Step increment of `ProbabilityTheory.orderedTreeLukasiewiczWalk` at index $i < |V|$. -/
theorem orderedTreeLukasiewiczWalk_sub (V : Finset (List ℕ)) (i : Fin V.card) :
    orderedTreeLukasiewiczWalk V i.succ - orderedTreeLukasiewiczWalk V i.castSucc =
      (treeOffspringCount V ((orderedTreeLexList V)[i.val]'(by
        rw [length_orderedTreeLexList]; exact i.isLt)) : ℤ) - 1 := by
  rw [orderedTreeLukasiewiczWalk_succ]; ring

/-- The list of step increments $(W_V(i + 1) - W_V(i))_{0 \le i < |V|}$ of the Łukasiewicz walk
of $V$. -/
@[expose] def orderedTreeLukasiewiczSteps (V : Finset (List ℕ)) : List ℤ :=
  List.ofFn fun i : Fin V.card ↦
    orderedTreeLukasiewiczWalk V i.succ - orderedTreeLukasiewiczWalk V i.castSucc

private lemma orderedTreeLukasiewiczSteps_eq_map (V : Finset (List ℕ)) :
    orderedTreeLukasiewiczSteps V =
      (orderedTreeLexList V).map fun u ↦ (treeOffspringCount V u : ℤ) - 1 := by
  refine List.ext_getElem (by simp [orderedTreeLukasiewiczSteps]) fun i hi1 hi2 ↦ ?_
  simp only [orderedTreeLukasiewiczSteps, List.getElem_ofFn, List.getElem_map]
  exact orderedTreeLukasiewiczWalk_sub V ⟨i, by simpa [orderedTreeLukasiewiczSteps] using hi1⟩

private lemma orderedTreeLukasiewiczSteps_treeBranch {k : ℕ} {F : Fin k → Finset (List ℕ)}
    (hF : ∀ i, IsRootedOrderedTree (F i)) :
    orderedTreeLukasiewiczSteps (ProbabilityTheory.treeBranch k F) =
      ((k : ℤ) - 1) :: (List.finRange k).flatMap fun i : Fin k ↦
        orderedTreeLukasiewiczSteps (F i) := by
  rw [orderedTreeLukasiewiczSteps_eq_map, orderedTreeLexList_treeBranch, List.map_cons,
    treeOffspringCount_treeBranch_nil' hF, List.map_flatMap]
  congr 2; funext i; rw [orderedTreeLukasiewiczSteps_eq_map, List.map_map]
  refine List.map_congr_left fun w _ ↦ ?_
  dsimp only [Function.comp]; rw [treeOffspringCount_treeBranch_cons]

private lemma orderedTreeLukasiewiczSteps_eq_branch {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) {k : ℕ} (hk : treeOffspringCount V [] = k) :
    orderedTreeLukasiewiczSteps V =
      ((k : ℤ) - 1) :: (List.finRange k).flatMap fun i : Fin k ↦
        orderedTreeLukasiewiczSteps (ProbabilityTheory.treeSubtree V [(i : ℕ)]) := by
  have hd := eq_treeBranch_of_offspringCount hV hk; nth_rw 1 [hd]
  exact orderedTreeLukasiewiczSteps_treeBranch fun i ↦
    hV.treeSubtree (child_mem_of_lt hV (hk.symm ▸ i.isLt))

/-- Predicate asserting that $f : \mathrm{Fin}(n + 1) \to \mathbb{Z}$ is a Łukasiewicz walk path
of length $n$: $f(0) = 0$, $f(n) = -1$, $f(i) \ge 0$ for $0 \le i < n$, and
$f(i + 1) - f(i) \ge -1$ for $0 \le i < n$. -/
@[expose] def IsLukasiewiczWalkPath {n : ℕ} (f : Fin (n + 1) → ℤ) : Prop :=
  f 0 = 0 ∧ f (Fin.last n) = -1 ∧
    (∀ i : Fin n, 0 ≤ f i.castSucc) ∧ (∀ i : Fin n, -1 ≤ f i.succ - f i.castSucc)

/-- Characterization of `ProbabilityTheory.IsLukasiewiczWalkPath`. -/
@[simp, grind =]
theorem isLukasiewiczWalkPath_iff {n : ℕ} (f : Fin (n + 1) → ℤ) :
    IsLukasiewiczWalkPath f ↔
      f 0 = 0 ∧ f (Fin.last n) = -1 ∧
        (∀ i : Fin n, 0 ≤ f i.castSucc) ∧ (∀ i : Fin n, -1 ≤ f i.succ - f i.castSucc) :=
  Iff.rfl

private def stepsToWalk (s : List ℤ) (k : Fin (s.length + 1)) : ℤ := (s.take k.val).sum

private lemma stepsToWalk_zero (s : List ℤ) : stepsToWalk s 0 = 0 := by simp [stepsToWalk]

private lemma stepsToWalk_last (s : List ℤ) : stepsToWalk s (Fin.last s.length) = s.sum := by
  simp [stepsToWalk]

private lemma stepsToWalk_sub (s : List ℤ) (i : Fin s.length) :
    stepsToWalk s i.succ - stepsToWalk s i.castSucc = s[i.val] := by
  simp only [stepsToWalk, Fin.val_succ, Fin.val_castSucc, List.take_add_one,
    List.getElem?_eq_getElem i.isLt, Option.toList_some, List.sum_append, List.sum_singleton]; ring

private def walkToSteps {n : ℕ} (f : Fin (n + 1) → ℤ) : List ℤ :=
  List.ofFn fun i : Fin n ↦ f i.succ - f i.castSucc

private lemma walkToSteps_length {n : ℕ} (f : Fin (n + 1) → ℤ) :
    (walkToSteps f).length = n := by simp [walkToSteps]

private lemma stepsToWalk_walkToSteps {n : ℕ} (f : Fin (n + 1) → ℤ) (hf0 : f 0 = 0)
    (k : Fin (n + 1)) :
    stepsToWalk (walkToSteps f) (k.cast (congrArg (· + 1) (walkToSteps_length f)).symm) = f k := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero => simp [stepsToWalk, hf0]
  | succ r ih =>
    have hr : r < n := by omega
    have hstep := stepsToWalk_sub (walkToSteps f)
      ⟨r, by simp only [walkToSteps, List.length_ofFn]; exact hr⟩
    have hget : (walkToSteps f)[r]'(by simp only [walkToSteps, List.length_ofFn]; exact hr) =
        f ⟨r + 1, hm⟩ - f ⟨r, by omega⟩ := by
      simp only [walkToSteps, List.getElem_ofFn, Fin.succ_mk, Fin.castSucc_mk]
    rw [hget] at hstep
    have hprev := ih (by omega)
    simp only [stepsToWalk, Fin.cast_mk, Fin.val_succ, Fin.val_castSucc] at hstep hprev ⊢
    linarith

private lemma walkToSteps_stepsToWalk (s : List ℤ) : walkToSteps (stepsToWalk s) = s := by
  refine List.ext_getElem (by simp [walkToSteps]) fun i hi1 hi2 ↦ ?_
  simp only [walkToSteps, List.getElem_ofFn]; exact stepsToWalk_sub s ⟨i, hi2⟩

private lemma orderedTreeLukasiewiczWalk_eq_stepsToWalk (V : Finset (List ℕ))
    (k : Fin (V.card + 1)) :
    orderedTreeLukasiewiczWalk V k =
      stepsToWalk (orderedTreeLukasiewiczSteps V)
        (k.cast (by simp [orderedTreeLukasiewiczSteps])) := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero => simp [stepsToWalk]
  | succ r ih =>
    have hr : r < V.card := by omega
    have h1 := orderedTreeLukasiewiczWalk_succ V ⟨r, hr⟩
    have h2 := stepsToWalk_sub (orderedTreeLukasiewiczSteps V)
      ⟨r, by simp only [orderedTreeLukasiewiczSteps, List.length_ofFn]; exact hr⟩
    have hget :
        (orderedTreeLukasiewiczSteps V)[r]'(by
          simp only [orderedTreeLukasiewiczSteps, List.length_ofFn]; exact hr) =
        (treeOffspringCount V ((orderedTreeLexList V)[r]'(by
          rw [length_orderedTreeLexList]; exact hr)) : ℤ) - 1 := by
      simp only [orderedTreeLukasiewiczSteps, List.getElem_ofFn]
      exact orderedTreeLukasiewiczWalk_sub V ⟨r, hr⟩
    rw [hget] at h2
    have hprev := ih (by omega)
    simp only [Fin.succ_mk, Fin.castSucc_mk] at h1
    simp only [stepsToWalk, Fin.cast_mk, Fin.val_succ, Fin.val_castSucc] at h2 hprev ⊢
    linarith

private lemma isLukasiewiczWalkPath_stepsToWalk_cons_flatMap {k : ℕ} {s : Fin k → List ℤ}
    (hs : ∀ i : Fin k, IsLukasiewiczWalkPath (stepsToWalk (s i))) :
    IsLukasiewiczWalkPath
      (stepsToWalk (((k : ℤ) - 1) :: (List.finRange k).flatMap s)) := by
  have hsum_i : ∀ i : Fin k, (s i).sum = -1 := fun i ↦ by
    have := (hs i).2.1; rwa [stepsToWalk_last] at this
  have hstep_i : ∀ (i : Fin k) (m : ℕ) (hm : m < (s i).length), -1 ≤ (s i)[m] := fun i m hm ↦ by
    have := (hs i).2.2.2 ⟨m, hm⟩; rwa [stepsToWalk_sub] at this
  have hpref_i : ∀ (i : Fin k) (m : ℕ), m < (s i).length → 0 ≤ ((s i).take m).sum :=
    fun i m hm ↦ (hs i).2.2.1 ⟨m, hm⟩
  set L : List ℤ := ((k : ℤ) - 1) :: (List.finRange k).flatMap s
  have hflat_sum : ∀ (l : List (Fin k)), (l.flatMap s).sum = -(l.length : ℤ) := by
    intro l; induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, List.sum_append, hsum_i a, ih]
  refine ⟨stepsToWalk_zero L, ?_, ?_, ?_⟩
  · rw [stepsToWalk_last]; simp [L, List.sum_cons, hflat_sum]; omega
  · intro idx; dsimp [stepsToWalk, L]; rcases idx with ⟨m, hm⟩
    cases m with
    | zero => simp
    | succ r =>
      simp only [List.take_succ_cons, List.sum_cons]
      have hdecomp : ∀ (l : List (Fin k)) (t : ℕ), t < (l.flatMap s).length →
          0 ≤ (l.length : ℤ) - 1 + ((l.flatMap s).take t).sum := by
        intro l; induction l with
        | nil => simp
        | cons a l ih =>
          intro t ht; simp only [List.flatMap_cons, List.length_append] at ht
          rw [List.flatMap_cons, List.take_append]
          by_cases hta : t < (s a).length
          · rw [Nat.sub_eq_zero_of_le hta.le, List.take_zero, List.sum_append,
              List.sum_nil, add_zero]
            have := hpref_i a t hta
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega
          · rw [List.take_of_length_le (by omega), List.sum_append, hsum_i a]
            have := ih (t - (s a).length) (by omega)
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega
      simpa using hdecomp (List.finRange k) r (by simpa [L] using hm)
  · intro idx; rw [stepsToWalk_sub]; rcases idx with ⟨m, hm⟩
    cases m with
    | zero => simp [L]; omega
    | succ r =>
      simp only [L, List.getElem_cons_succ]
      have hmem : ((List.finRange k).flatMap s)[r]'(by simpa [L] using hm) ∈
          (List.finRange k).flatMap s := List.getElem_mem _
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨i, _, hi⟩
      obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hi
      rw [← hjeq]; exact hstep_i i j hj

private lemma isLukasiewiczWalkPath_orderedTreeLukasiewiczWalk_aux :
    ∀ (n : ℕ) {V : Finset (List ℕ)}, IsRootedOrderedTree V → V.card = n →
      IsLukasiewiczWalkPath (stepsToWalk (orderedTreeLukasiewiczSteps V)) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V hV hcard
    set k := treeOffspringCount V []
    let F : Fin k → Finset (List ℕ) := fun i ↦ ProbabilityTheory.treeSubtree V [(i : ℕ)]
    have hF : ∀ i, IsRootedOrderedTree (F i) := fun i ↦
      hV.treeSubtree (child_mem_of_lt hV i.isLt)
    have hFlt : ∀ i : Fin k, (F i).card < n := fun i ↦ by
      rw [← hcard]; exact card_treeSubtree_singleton_lt hV.1 (child_mem_of_lt hV i.isLt)
    rw [orderedTreeLukasiewiczSteps_eq_branch hV (rfl : treeOffspringCount V [] = k)]
    exact isLukasiewiczWalkPath_stepsToWalk_cons_flatMap fun i ↦ ih (F i).card (hFlt i) (hF i) rfl

private lemma isLukasiewiczWalkPath_orderedTreeLukasiewiczWalk {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) :
    IsLukasiewiczWalkPath (orderedTreeLukasiewiczWalk V) := by
  have h := isLukasiewiczWalkPath_orderedTreeLukasiewiczWalk_aux V.card hV rfl
  refine ⟨orderedTreeLukasiewiczWalk_zero V, ?_, ?_, ?_⟩
  · have hlast : (Fin.last V.card).cast (by simp [orderedTreeLukasiewiczSteps]) =
        Fin.last (orderedTreeLukasiewiczSteps V).length := Fin.ext (by simp)
    rw [orderedTreeLukasiewiczWalk_eq_stepsToWalk, hlast]; exact h.2.1
  · intro i; rw [orderedTreeLukasiewiczWalk_eq_stepsToWalk]
    exact h.2.2.1 (i.cast (by simp [orderedTreeLukasiewiczSteps]))
  · intro i
    rw [orderedTreeLukasiewiczWalk_eq_stepsToWalk, orderedTreeLukasiewiczWalk_eq_stepsToWalk]
    exact h.2.2.2 (i.cast (by simp [orderedTreeLukasiewiczSteps]))

/-! #### Inverse construction from `IsLukasiewiczWalkPath` to `IsRootedOrderedTree` -/

private lemma one_le_of_isLukasiewiczWalkPath {n : ℕ} {f : Fin (n + 1) → ℤ}
    (hf : IsLukasiewiczWalkPath f) : 1 ≤ n := by
  by_contra h0; obtain rfl : n = 0 := by omega
  have h1 := hf.1; have h2 := hf.2.1; rw [Fin.last_zero] at h2; omega

private def walkRootDegree {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f) : ℕ :=
  (f ⟨1, Nat.succ_lt_succ (one_le_of_isLukasiewiczWalkPath hf)⟩ + 1).toNat

private lemma intCast_walkRootDegree {n : ℕ} (f : Fin (n + 1) → ℤ)
    (hf : IsLukasiewiczWalkPath f) :
    (walkRootDegree f hf : ℤ) =
      f ⟨1, Nat.succ_lt_succ (one_le_of_isLukasiewiczWalkPath hf)⟩ + 1 := by
  have hn := one_le_of_isLukasiewiczWalkPath hf
  have hstep := hf.2.2.2 ⟨0, hn⟩
  have h0 := hf.1
  have hs0 : (⟨0, hn⟩ : Fin n).succ = ⟨1, Nat.succ_lt_succ hn⟩ := rfl
  have hc0 : (⟨0, hn⟩ : Fin n).castSucc = 0 := rfl
  rw [hs0, hc0, h0] at hstep; dsimp [walkRootDegree]; omega

private def walkHitFinset {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f)
    (r : Fin (walkRootDegree f hf + 1)) : Finset (Fin (n + 1)) :=
  univ.filter fun m : Fin (n + 1) ↦
    1 ≤ m.val ∧ f m ≤ ((walkRootDegree f hf - r.val : ℕ) : ℤ) - 1

private lemma walkHitFinset_nonempty {n : ℕ} (f : Fin (n + 1) → ℤ)
    (hf : IsLukasiewiczWalkPath f) (r : Fin (walkRootDegree f hf + 1)) :
    (walkHitFinset f hf r).Nonempty := by
  refine ⟨Fin.last n, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
  · simpa using one_le_of_isLukasiewiczWalkPath hf
  · rw [hf.2.1]; omega

private def walkHitTime {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f)
    (r : Fin (walkRootDegree f hf + 1)) : Fin (n + 1) :=
  (walkHitFinset f hf r).min' (walkHitFinset_nonempty f hf r)

private lemma one_le_walkHitTime {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f)
    (r : Fin (walkRootDegree f hf + 1)) : 1 ≤ (walkHitTime f hf r).val :=
  (mem_filter.mp (min'_mem _ (walkHitFinset_nonempty f hf r))).2.1

private lemma f_walkHitTime_le {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f)
    (r : Fin (walkRootDegree f hf + 1)) :
    f (walkHitTime f hf r) ≤ ((walkRootDegree f hf - r.val : ℕ) : ℤ) - 1 :=
  (mem_filter.mp (min'_mem _ (walkHitFinset_nonempty f hf r))).2.2

private lemma walkHitTime_le_of_mem {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f)
    (r : Fin (walkRootDegree f hf + 1)) {m : Fin (n + 1)} (hm1 : 1 ≤ m.val)
    (hm2 : f m ≤ ((walkRootDegree f hf - r.val : ℕ) : ℤ) - 1) :
    walkHitTime f hf r ≤ m :=
  min'_le _ m (mem_filter.mpr ⟨mem_univ _, hm1, hm2⟩)

private lemma f_walkHitTime_eq {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f)
    (r : Fin (walkRootDegree f hf + 1)) :
    f (walkHitTime f hf r) = ((walkRootDegree f hf - r.val : ℕ) : ℤ) - 1 := by
  apply le_antisymm (f_walkHitTime_le f hf r)
  have h1 := one_le_walkHitTime f hf r; have hr := r.isLt
  rcases eq_or_lt_of_le h1 with h_eq1 | h_gt1
  · have hidx : walkHitTime f hf r = ⟨1, Nat.succ_lt_succ (one_le_of_isLukasiewiczWalkPath hf)⟩ :=
      Fin.ext h_eq1.symm
    rw [hidx]; have hk := intCast_walkRootDegree f hf; omega
  · set t := walkHitTime f hf r
    have ht1 : 1 < t.val := h_gt1; have ht_lt : t.val < n + 1 := t.isLt
    let prev : Fin (n + 1) := ⟨t.val - 1, by omega⟩
    have hm_lt : prev.val < t.val := by dsimp [prev]; omega
    have hnot : ¬ f prev ≤ ((walkRootDegree f hf - r.val : ℕ) : ℤ) - 1 := fun hle ↦
      Nat.not_le.mpr hm_lt (walkHitTime_le_of_mem f hf r (m := prev) (by dsimp [prev]; omega) hle)
    have hlt_f := Int.not_le.mp hnot
    have hstep := hf.2.2.2 ⟨t.val - 1, by omega⟩
    have hsucc : (⟨t.val - 1, by omega⟩ : Fin n).succ = t := Fin.ext (by dsimp; omega)
    have hcast : (⟨t.val - 1, by omega⟩ : Fin n).castSucc = prev := Fin.ext rfl
    rw [hsucc, hcast] at hstep; linarith

private lemma walkHitTime_zero {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f) :
    (walkHitTime f hf 0).val = 1 := by
  apply le_antisymm _ (one_le_walkHitTime f hf 0)
  let x1 : Fin (n + 1) := ⟨1, Nat.succ_lt_succ (one_le_of_isLukasiewiczWalkPath hf)⟩
  refine min'_le _ x1 (mem_filter.mpr ⟨mem_univ x1, le_rfl, ?_⟩)
  have hk := intCast_walkRootDegree f hf
  simp only [Fin.val_zero, Nat.sub_zero]; dsimp [x1]; linarith

private lemma walkHitTime_last {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f) :
    (walkHitTime f hf (Fin.last (walkRootDegree f hf))).val = n := by
  apply le_antisymm (Nat.lt_succ_iff.mp (walkHitTime f hf _).isLt)
  by_contra hlt
  have hlt' : (walkHitTime f hf (Fin.last (walkRootDegree f hf))).val < n := not_le.mp hlt
  have hnonneg := hf.2.2.1 ⟨(walkHitTime f hf _).val, hlt'⟩
  have heq := f_walkHitTime_eq f hf (Fin.last (walkRootDegree f hf))
  simp only [Fin.val_last, Nat.sub_self, Nat.cast_zero, zero_sub] at heq
  dsimp [Fin.castSucc] at hnonneg; omega

private lemma walkHitTime_lt_succ {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f)
    (i : Fin (walkRootDegree f hf)) :
    (walkHitTime f hf i.castSucc).val < (walkHitTime f hf i.succ).val := by
  have hle : walkHitTime f hf i.castSucc ≤ walkHitTime f hf i.succ := by
    refine walkHitTime_le_of_mem f hf i.castSucc (one_le_walkHitTime f hf i.succ) ?_
    rw [f_walkHitTime_eq f hf i.succ]; simp only [Fin.val_succ, Fin.val_castSucc]
    have hi := i.isLt; omega
  have hne : walkHitTime f hf i.castSucc ≠ walkHitTime f hf i.succ := by
    intro heq; have h1 := f_walkHitTime_eq f hf i.castSucc; have h2 := f_walkHitTime_eq f hf i.succ
    rw [heq, h2] at h1; simp only [Fin.val_succ, Fin.val_castSucc] at h1
    have hi := i.isLt; omega
  exact lt_of_le_of_ne hle (Fin.val_ne_of_ne hne)

private def subWalkLen {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f)
    (i : Fin (walkRootDegree f hf)) : ℕ :=
  (walkHitTime f hf i.succ).val - (walkHitTime f hf i.castSucc).val

private lemma subWalkLen_lt {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f)
    (i : Fin (walkRootDegree f hf)) : subWalkLen f hf i < n := by
  have h0 : 1 ≤ (walkHitTime f hf i.castSucc).val := one_le_walkHitTime f hf i.castSucc
  have h1 : (walkHitTime f hf i.succ).val ≤ n :=
    Nat.lt_succ_iff.mp (walkHitTime f hf i.succ).isLt
  dsimp [subWalkLen]; omega

private def subWalk {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f)
    (i : Fin (walkRootDegree f hf)) (m : Fin (subWalkLen f hf i + 1)) : ℤ :=
  f ⟨(walkHitTime f hf i.castSucc).val + m.val, by
    have := (walkHitTime f hf i.succ).isLt; have := walkHitTime_lt_succ f hf i
    have := m.isLt; dsimp [subWalkLen] at *; omega⟩ - f (walkHitTime f hf i.castSucc)

private lemma isLukasiewiczWalkPath_subWalk {n : ℕ} (f : Fin (n + 1) → ℤ)
    (hf : IsLukasiewiczWalkPath f) (i : Fin (walkRootDegree f hf)) :
    IsLukasiewiczWalkPath (subWalk f hf i) := by
  have h0 := one_le_walkHitTime f hf i.castSucc; have hlt := walkHitTime_lt_succ f hf i
  have hsucc_lt := (walkHitTime f hf i.succ).isLt; have hi := i.isLt
  have hi_succ : i.succ.val = i.val + 1 := rfl; have hi_cast : i.castSucc.val = i.val := rfl
  refine ⟨by simp [subWalk], ?_, ?_, ?_⟩
  · dsimp [subWalk, subWalkLen]
    have hidx : (⟨(walkHitTime f hf i.castSucc).val +
        ((walkHitTime f hf i.succ).val - (walkHitTime f hf i.castSucc).val), by omega⟩ :
        Fin (n + 1)) = walkHitTime f hf i.succ := Fin.ext (by dsimp; omega)
    have h1 := f_walkHitTime_eq f hf i.castSucc; have h2 := f_walkHitTime_eq f hf i.succ
    rw [hidx, h1, h2]; omega
  · intro m; have hm := m.isLt; dsimp [subWalkLen] at hm
    let idx : Fin (n + 1) := ⟨(walkHitTime f hf i.castSucc).val + m.val, by omega⟩
    change 0 ≤ f idx - f (walkHitTime f hf i.castSucc)
    have hnot : ¬ f idx ≤ ((walkRootDegree f hf - i.succ.val : ℕ) : ℤ) - 1 := fun hle ↦
      Nat.not_le.mpr (show idx.val < (walkHitTime f hf i.succ).val by dsimp [idx]; omega)
        (walkHitTime_le_of_mem f hf i.succ (m := idx) (by dsimp [idx]; omega) hle)
    have hlt_f := Int.not_le.mp hnot
    have h1 := f_walkHitTime_eq f hf i.castSucc; rw [h1]
    have hsub_le : ((walkRootDegree f hf - i.succ.val : ℕ) : ℤ) + 1 ≤
        ((walkRootDegree f hf - i.castSucc.val : ℕ) : ℤ) := by
      have : (walkRootDegree f hf - i.succ.val) + 1 ≤ walkRootDegree f hf - i.castSucc.val := by
          omega
      exact_mod_cast this
    omega
  · intro m; have hm := m.isLt; have hm_succ : m.succ.val = m.val + 1 := rfl
    have hm_cast : m.castSucc.val = m.val := rfl; dsimp [subWalk, subWalkLen] at hm ⊢
    have hstep := hf.2.2.2 ⟨(walkHitTime f hf i.castSucc).val + m.val, by omega⟩
    have h1 : (⟨(walkHitTime f hf i.castSucc).val + m.val, by omega⟩ : Fin n).succ =
        ⟨(walkHitTime f hf i.castSucc).val + m.succ.val, by omega⟩ := Fin.ext (by dsimp; omega)
    have h2 : (⟨(walkHitTime f hf i.castSucc).val + m.val, by omega⟩ : Fin n).castSucc =
        ⟨(walkHitTime f hf i.castSucc).val + m.castSucc.val, by omega⟩ := Fin.ext rfl
    rw [h1, h2] at hstep; rw [sub_sub_sub_cancel_right]; exact hstep

private def walkToTree : ∀ (n : ℕ) (f : Fin (n + 1) → ℤ),
    IsLukasiewiczWalkPath f → Finset (List ℕ)
  | 0, f, hf => False.elim (by have := one_le_of_isLukasiewiczWalkPath hf; omega)
  | n + 1, f, hf =>
      let k := walkRootDegree f hf
      ProbabilityTheory.treeBranch k fun i : Fin k ↦
        have _hlt : subWalkLen f hf i < n + 1 := subWalkLen_lt f hf i
        walkToTree (subWalkLen f hf i) (subWalk f hf i) (isLukasiewiczWalkPath_subWalk f hf i)
termination_by n => n

private lemma walkToTree_succ_eq {n : ℕ} (f : Fin (n + 2) → ℤ) (hf : IsLukasiewiczWalkPath f) :
    walkToTree (n + 1) f hf =
      ProbabilityTheory.treeBranch (walkRootDegree f hf) fun i : Fin (walkRootDegree f hf) ↦
        walkToTree (subWalkLen f hf i) (subWalk f hf i) (isLukasiewiczWalkPath_subWalk f hf i) := by
  rw [walkToTree]

private lemma isRootedOrderedTree_walkToTree :
    ∀ (n : ℕ) (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f),
      IsRootedOrderedTree (walkToTree n f hf) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf; cases n with
    | zero => exact False.elim (by have := one_le_of_isLukasiewiczWalkPath hf; omega)
    | succ m =>
      rw [walkToTree_succ_eq]
      exact IsRootedOrderedTree.treeBranch fun i ↦
        ih (subWalkLen f hf i) (subWalkLen_lt f hf i) _ _

private lemma sum_subWalkLen_prefix {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f)
    (r : ℕ) (hr : r ≤ walkRootDegree f hf) :
    (∑ i : Fin r, subWalkLen f hf ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩) =
      (walkHitTime f hf ⟨r, Nat.lt_succ_of_le hr⟩).val - 1 := by
  induction r with
  | zero => simp [walkHitTime_zero]
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hr)]
    have h1 := one_le_walkHitTime f hf ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩
    have h2 := walkHitTime_lt_succ f hf ⟨r, hr⟩
    dsimp [subWalkLen, Fin.castSucc, Fin.succ] at h2 ⊢; omega

private lemma sum_subWalkLen {n : ℕ} (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f) :
    1 + ∑ i : Fin (walkRootDegree f hf), subWalkLen f hf i = n := by
  have hk := sum_subWalkLen_prefix f hf (walkRootDegree f hf) le_rfl
  have hlast := walkHitTime_last f hf
  simp only [Fin.last] at hlast; rw [hk, hlast]
  have hn := one_le_of_isLukasiewiczWalkPath hf; omega

private lemma card_walkToTree :
    ∀ (n : ℕ) (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f),
      (walkToTree n f hf).card = n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf; cases n with
    | zero => exact False.elim (by have := one_le_of_isLukasiewiczWalkPath hf; omega)
    | succ m =>
      rw [walkToTree_succ_eq, card_treeBranch]
      simp_rw [ih _ (subWalkLen_lt f hf _)]; exact sum_subWalkLen f hf

private lemma walkToSteps_cons_flatMap_subWalk {n : ℕ} (f : Fin (n + 1) → ℤ)
    (hf : IsLukasiewiczWalkPath f) :
    walkToSteps f =
      ((walkRootDegree f hf : ℤ) - 1) ::
        (List.finRange (walkRootDegree f hf)).flatMap fun i : Fin (walkRootDegree f hf) ↦
          walkToSteps (subWalk f hf i) := by
  set k := walkRootDegree f hf
  let prefixFlat : ∀ (r : ℕ), r ≤ k → List ℤ := fun r hr ↦
    (List.finRange r).flatMap fun j : Fin r ↦
      walkToSteps (subWalk f hf ⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩)
  have hpref_len : ∀ (r : ℕ) (hr : r ≤ k),
      (prefixFlat r hr).length = (walkHitTime f hf ⟨r, Nat.lt_succ_of_le hr⟩).val - 1 := by
    intro r hr; dsimp [prefixFlat]; rw [List.length_flatMap]; simp only [walkToSteps_length]
    exact sum_subWalkLen_prefix f hf r hr
  have hpref_walk : ∀ (r : ℕ) (hr : r ≤ k) (t : ℕ) (ht : t ≤ (prefixFlat r hr).length),
      ((prefixFlat r hr).take t).sum =
        f ⟨1 + t, by
          have h0 := one_le_walkHitTime f hf ⟨r, Nat.lt_succ_of_le hr⟩
          have h1 := hpref_len r hr
          have h2 := (walkHitTime f hf ⟨r, Nat.lt_succ_of_le hr⟩).isLt; omega⟩ -
        f ⟨1, Nat.succ_lt_succ (one_le_of_isLukasiewiczWalkPath hf)⟩ := by
    intro r; induction r with
    | zero =>
      intro hr t ht; have h0 : (prefixFlat 0 hr).length = 0 := by simp [prefixFlat]
      obtain rfl : t = 0 := by omega
      simp
    | succ r ihr =>
      intro hr t ht; have hlen1 := hpref_len (r + 1) hr
      have hsplit : prefixFlat (r + 1) hr =
          prefixFlat r (Nat.le_of_succ_le hr) ++ walkToSteps (subWalk f hf ⟨r, hr⟩) := by
        dsimp [prefixFlat]
        rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
          List.flatMap_singleton]; rfl
      rw [hsplit] at ht; conv_lhs => rw [hsplit, List.take_append]
      by_cases htr : t ≤ (prefixFlat r (Nat.le_of_succ_le hr)).length
      · rw [Nat.sub_eq_zero_of_le htr, List.take_zero, List.sum_append, List.sum_nil, add_zero]
        exact ihr (Nat.le_of_succ_le hr) t htr
      · have hlen_r := hpref_len r (Nat.le_of_succ_le hr)
        have h1_r := one_le_walkHitTime f hf ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩
        have hih_full : (prefixFlat r (Nat.le_of_succ_le hr)).sum =
            f ⟨1 + (prefixFlat r (Nat.le_of_succ_le hr)).length, by
              have := (walkHitTime f hf ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩).isLt
              omega⟩ -
            f ⟨1, Nat.succ_lt_succ (one_le_of_isLukasiewiczWalkPath hf)⟩ := by
          have h := ihr (Nat.le_of_succ_le hr) _ le_rfl
          rwa [List.take_of_length_le le_rfl] at h
        rw [List.take_of_length_le (by omega), List.sum_append, hih_full]
        have hm_lt : t - (prefixFlat r (Nat.le_of_succ_le hr)).length <
            subWalkLen f hf ⟨r, hr⟩ + 1 := by
          rw [List.length_append, walkToSteps_length] at ht; omega
        have hw := stepsToWalk_walkToSteps (subWalk f hf ⟨r, hr⟩) (by simp [subWalk])
          ⟨t - (prefixFlat r (Nat.le_of_succ_le hr)).length, hm_lt⟩
        dsimp [stepsToWalk, subWalk, Fin.castSucc] at hw
        have hidx1 : (⟨1 + (prefixFlat r (Nat.le_of_succ_le hr)).length, by
            have := (walkHitTime f hf ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩).isLt
            omega⟩ : Fin (n + 1)) =
            walkHitTime f hf ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ :=
          Fin.ext (by dsimp; omega)
        have hidx2 : (⟨(walkHitTime f hf ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩).val +
            (t - (prefixFlat r (Nat.le_of_succ_le hr)).length), by
            have := (walkHitTime f hf ⟨r + 1, Nat.lt_succ_of_le hr⟩).isLt
            have := walkHitTime_lt_succ f hf ⟨r, hr⟩; dsimp [subWalkLen] at hm_lt; omega⟩ :
            Fin (n + 1)) = ⟨1 + t, by
              have h2 := (walkHitTime f hf ⟨r + 1, Nat.lt_succ_of_le hr⟩).isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        clear ht; rw [hidx1]; rw [hidx2] at hw; linarith
  have hfull_eq : prefixFlat k le_rfl =
      (List.finRange k).flatMap fun i : Fin k ↦ walkToSteps (subWalk f hf i) := rfl
  have hfull_len : (((k : ℤ) - 1) :: prefixFlat k le_rfl).length = n := by
    rw [List.length_cons, hpref_len k le_rfl]
    have hlast := walkHitTime_last f hf; simp only [Fin.last] at hlast; rw [hlast]
    have hn := one_le_of_isLukasiewiczWalkPath hf; omega
  rw [← hfull_eq, ← walkToSteps_stepsToWalk (((k : ℤ) - 1) :: prefixFlat k le_rfl)]
  refine List.ext_getElem (by rw [walkToSteps_length, walkToSteps_length, hfull_len])
    fun i hi1 hi2 ↦ ?_
  rw [walkToSteps_length] at hi1 hi2; simp only [walkToSteps, List.getElem_ofFn]
  suffices hval : ∀ m : ℕ, (hm : m < n + 1) →
      stepsToWalk (((k : ℤ) - 1) :: prefixFlat k le_rfl) ⟨m, by omega⟩ = f ⟨m, hm⟩ by
    simp only [Fin.succ_mk, Fin.castSucc_mk]; rw [hval (i + 1) (by omega), hval i (by omega)]
  intro m hm; cases m with
  | zero => simp [stepsToWalk, hf.1]
  | succ r =>
    simp only [stepsToWalk, List.take_succ_cons, List.sum_cons]
    have hflen : (prefixFlat k le_rfl).length + 1 = n := by
      simpa [List.length_cons] using hfull_len
    have hr_le : r ≤ (prefixFlat k le_rfl).length := by omega
    rw [hpref_walk k le_rfl r hr_le]
    have h1r : (⟨1 + r, by omega⟩ : Fin (n + 1)) = ⟨r + 1, hm⟩ := Fin.ext (by dsimp; omega)
    rw [h1r]; have hk := intCast_walkRootDegree f hf; dsimp [k]; linarith

private lemma orderedTreeLukasiewiczSteps_walkToTree :
    ∀ (n : ℕ) (f : Fin (n + 1) → ℤ) (hf : IsLukasiewiczWalkPath f),
      orderedTreeLukasiewiczSteps (walkToTree n f hf) = walkToSteps f := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf; cases n with
    | zero => exact False.elim (by have := one_le_of_isLukasiewiczWalkPath hf; omega)
    | succ m =>
      rw [walkToTree_succ_eq, orderedTreeLukasiewiczSteps_treeBranch fun i ↦
        isRootedOrderedTree_walkToTree _ _ _]
      simp_rw [ih _ (subWalkLen_lt f hf _)]; exact (walkToSteps_cons_flatMap_subWalk f hf).symm

private lemma lukasiewiczSteps_append_inj {s₁ s₂ t₁ t₂ : List ℤ}
    (hs₁ : IsLukasiewiczWalkPath (stepsToWalk s₁))
    (hs₂ : IsLukasiewiczWalkPath (stepsToWalk s₂))
    (happ : s₁ ++ t₁ = s₂ ++ t₂) :
    s₁ = s₂ ∧ t₁ = t₂ := by
  have hsum₁ : s₁.sum = -1 := by have := hs₁.2.1; rwa [stepsToWalk_last] at this
  have hsum₂ : s₂.sum = -1 := by have := hs₂.2.1; rwa [stepsToWalk_last] at this
  have hlen : s₁.length = s₂.length := by
    refine le_antisymm ?_ ?_
    · by_contra hgt; have hlt : s₂.length < s₁.length := not_le.mp hgt
      have htake : s₁.take s₂.length = s₂ := by
        simpa [List.take_append_of_le_length hlt.le] using congrArg (List.take s₂.length) happ
      have hnonneg : 0 ≤ (s₁.take s₂.length).sum := hs₁.2.2.1 ⟨s₂.length, hlt⟩
      rw [htake, hsum₂] at hnonneg; omega
    · by_contra hgt; have hlt : s₁.length < s₂.length := not_le.mp hgt
      have htake : s₂.take s₁.length = s₁ := by
        simpa [List.take_append_of_le_length hlt.le] using
          (congrArg (List.take s₁.length) happ).symm
      have hnonneg : 0 ≤ (s₂.take s₁.length).sum := hs₂.2.2.1 ⟨s₁.length, hlt⟩
      rw [htake, hsum₁] at hnonneg; omega
  exact List.append_inj happ hlen

private lemma orderedTreeLukasiewiczSteps_injective :
    ∀ (n : ℕ) {V₁ V₂ : Finset (List ℕ)}, IsRootedOrderedTree V₁ → IsRootedOrderedTree V₂ →
      V₁.card = n → orderedTreeLukasiewiczSteps V₁ = orderedTreeLukasiewiczSteps V₂ → V₁ = V₂ := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V₁ V₂ hV₁ hV₂ hcard hsteps
    obtain ⟨k₁, hk₁⟩ : ∃ k₁, treeOffspringCount V₁ [] = k₁ := ⟨_, rfl⟩
    obtain ⟨k₂, hk₂⟩ : ∃ k₂, treeOffspringCount V₂ [] = k₂ := ⟨_, rfl⟩
    let F₁ : Fin k₁ → Finset (List ℕ) := fun i ↦ ProbabilityTheory.treeSubtree V₁ [(i : ℕ)]
    let F₂ : Fin k₂ → Finset (List ℕ) := fun i ↦ ProbabilityTheory.treeSubtree V₂ [(i : ℕ)]
    have hF₁ : ∀ i, IsRootedOrderedTree (F₁ i) := fun i ↦
      hV₁.treeSubtree (child_mem_of_lt hV₁ (hk₁.symm ▸ i.isLt))
    have hF₂ : ∀ i, IsRootedOrderedTree (F₂ i) := fun i ↦
      hV₂.treeSubtree (child_mem_of_lt hV₂ (hk₂.symm ▸ i.isLt))
    rw [orderedTreeLukasiewiczSteps_eq_branch hV₁ hk₁,
      orderedTreeLukasiewiczSteps_eq_branch hV₂ hk₂, List.cons.injEq] at hsteps
    obtain ⟨rfl⟩ : k₁ = k₂ := by omega
    have hflat : ∀ (l : List (Fin k₁)),
        (l.flatMap fun i : Fin k₁ ↦ orderedTreeLukasiewiczSteps (F₁ i)) =
          (l.flatMap fun i : Fin k₁ ↦ orderedTreeLukasiewiczSteps (F₂ i)) →
        ∀ i ∈ l, orderedTreeLukasiewiczSteps (F₁ i) = orderedTreeLukasiewiczSteps (F₂ i) := by
      intro l; induction l with
      | nil => simp
      | cons a l ihl =>
        intro heq i hi; simp only [List.flatMap_cons] at heq
        obtain ⟨ha_eq, hl_eq⟩ := lukasiewiczSteps_append_inj
          (isLukasiewiczWalkPath_orderedTreeLukasiewiczWalk_aux _ (hF₁ a) rfl)
          (isLukasiewiczWalkPath_orderedTreeLukasiewiczWalk_aux _ (hF₂ a) rfl) heq
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact ha_eq
        · exact ihl hl_eq i hi'
    have hFlt : ∀ i : Fin k₁, (F₁ i).card < n := fun i ↦ by
      rw [← hcard]
      exact card_treeSubtree_singleton_lt hV₁.1 (child_mem_of_lt hV₁ (hk₁.symm ▸ i.isLt))
    rw [eq_treeBranch_of_offspringCount hV₁ hk₁, eq_treeBranch_of_offspringCount hV₂ hk₂]
    congr 1; funext i
    exact ih (F₁ i).card (hFlt i) (hF₁ i) (hF₂ i) rfl
      (hflat (List.finRange k₁) hsteps.2 i (List.mem_finRange i))

private lemma walkToTree_orderedTreeLukasiewiczWalk {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) :
    walkToTree V.card (orderedTreeLukasiewiczWalk V)
      (isLukasiewiczWalkPath_orderedTreeLukasiewiczWalk hV) = V := by
  set f := orderedTreeLukasiewiczWalk V
  set hf := isLukasiewiczWalkPath_orderedTreeLukasiewiczWalk hV
  refine orderedTreeLukasiewiczSteps_injective (walkToTree V.card f hf).card
    (isRootedOrderedTree_walkToTree V.card f hf) hV rfl ?_
  rw [orderedTreeLukasiewiczSteps_walkToTree]; rfl

/-- Explicit bijection between finite rooted ordered trees of size $n$ and Łukasiewicz walk paths
of length $n$ (both sets being empty when $n = 0$). -/
def orderedTreeLukasiewiczEquiv (n : ℕ) :
    {V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n} ≃
      {f : Fin (n + 1) → ℤ // IsLukasiewiczWalkPath f} where
  toFun V :=
    ⟨(orderedTreeLukasiewiczWalk V.val).comp (Fin.cast (by rw [V.property.2])), by
      have h := isLukasiewiczWalkPath_orderedTreeLukasiewiczWalk V.property.1
      rcases V with ⟨V, hV, rfl⟩; exact h⟩
  invFun f :=
    ⟨walkToTree n f.val f.property, isRootedOrderedTree_walkToTree n f.val f.property,
        card_walkToTree n f.val f.property⟩
  left_inv V := by
    apply Subtype.ext; rcases V with ⟨V, hV, rfl⟩; exact walkToTree_orderedTreeLukasiewiczWalk hV
  right_inv f := by
    apply Subtype.ext; ext k
    have hsteps := orderedTreeLukasiewiczSteps_walkToTree n f.val f.property
    have hcard := card_walkToTree n f.val f.property
    dsimp [Function.comp]; rw [orderedTreeLukasiewiczWalk_eq_stepsToWalk]
    have h1 : ∀ (h1 : (walkToTree n f.val f.property).card + 1 = n + 1)
        (h2 : (walkToTree n f.val f.property).card + 1 =
          (orderedTreeLukasiewiczSteps (walkToTree n f.val f.property)).length + 1)
        (h3 : n + 1 = (walkToSteps f.val).length + 1),
        stepsToWalk (orderedTreeLukasiewiczSteps (walkToTree n f.val f.property))
          ((k.cast h1.symm).cast h2) =
          stepsToWalk (walkToSteps f.val) (k.cast h3) := by
      intro h1 h2 h3; revert h2; rw [hsteps]; intro h2; rfl
    rw [h1 (congrArg (· + 1) hcard) _ (congrArg (· + 1) (walkToSteps_length f.val).symm),
      stepsToWalk_walkToSteps f.val f.property.1]

private lemma treeDegreeCount_eq_card_step_sub_one (n m : ℕ)
    (V : {V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n}) :
    treeDegreeCount m V.val =
      #{i : Fin n | (orderedTreeLukasiewiczEquiv n V).val i.succ -
        (orderedTreeLukasiewiczEquiv n V).val i.castSucc = (m : ℤ) - 1} := by
  rcases V with ⟨V, hV, rfl⟩; dsimp only; rw [treeDegreeCount_apply]; symm
  refine Finset.card_bij
    (fun (i : Fin V.card) _ ↦ (orderedTreeLexList V)[i.val]'(by
      rw [length_orderedTreeLexList]; exact i.isLt))
    (fun i hi ↦ ?_)
    (fun i₁ _ i₂ _ heq ↦ by
      have hfin : (⟨i₁.val, by rw [length_orderedTreeLexList]; exact i₁.isLt⟩ :
          Fin (orderedTreeLexList V).length) =
          ⟨i₂.val, by rw [length_orderedTreeLexList]; exact i₂.isLt⟩ :=
        List.nodup_iff_injective_getElem.mp (nodup_orderedTreeLexList V) heq
      exact Fin.ext (congrArg (Fin.val : Fin (orderedTreeLexList V).length → ℕ) hfin))
    (fun u hu ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hi
    have hsub := orderedTreeLukasiewiczWalk_sub V i
    refine mem_filter.mpr ⟨mem_orderedTreeLexList.mp (List.getElem_mem _), ?_⟩
    change orderedTreeLukasiewiczWalk V i.succ - orderedTreeLukasiewiczWalk V i.castSucc =
      (m : ℤ) - 1 at hi
    omega
  · obtain ⟨huV, hum⟩ := mem_filter.mp hu
    obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp (mem_orderedTreeLexList.mpr huV)
    have hlen : i < V.card := by rwa [length_orderedTreeLexList] at hi
    refine ⟨⟨i, hlen⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, hiu⟩
    have hdeg : treeOffspringCount V ((orderedTreeLexList V)[i]'hi) = m := by rw [hiu]; exact hum
    have hsub := orderedTreeLukasiewiczWalk_sub V ⟨i, hlen⟩
    change orderedTreeLukasiewiczWalk V (⟨i, hlen⟩ : Fin V.card).succ -
      orderedTreeLukasiewiczWalk V (⟨i, hlen⟩ : Fin V.card).castSucc = (m : ℤ) - 1
    dsimp only at hsub; omega

/-- Under `ProbabilityTheory.orderedTreeLukasiewiczEquiv`, the leaf count $N_0(V)$ equals the
number of $-1$ increments of the Łukasiewicz walk. -/
theorem treeDegreeCount_zero_eq_card_neg_one (n : ℕ)
    (V : {V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n}) :
    treeDegreeCount 0 V.val =
      #{i : Fin n | (orderedTreeLukasiewiczEquiv n V).val i.succ -
        (orderedTreeLukasiewiczEquiv n V).val i.castSucc = -1} := by
  simpa using treeDegreeCount_eq_card_step_sub_one n 0 V

/-- Under `ProbabilityTheory.orderedTreeLukasiewiczEquiv`, the degree-$(d + 1)$ count $N_{d+1}(V)$
equals the number of $+d$ increments of the Łukasiewicz walk. -/
theorem treeDegreeCount_succ_eq_card_step (n d : ℕ)
    (V : {V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n}) :
    treeDegreeCount (d + 1) V.val =
      #{i : Fin n | (orderedTreeLukasiewiczEquiv n V).val i.succ -
        (orderedTreeLukasiewiczEquiv n V).val i.castSucc = (d : ℤ)} := by
  simpa using treeDegreeCount_eq_card_step_sub_one n (d + 1) V

/-- Under `ProbabilityTheory.orderedTreeLukasiewiczEquiv`, $\Delta^+(V) \le d$ holds if and only
if every step increment of the Łukasiewicz walk is at most $d - 1$. -/
theorem treeMaxOutdegree_le_iff_steps (n d : ℕ)
    (V : {V : Finset (List ℕ) // IsRootedOrderedTree V ∧ V.card = n}) :
    treeMaxOutdegree V.val ≤ d ↔
      ∀ i : Fin n, (orderedTreeLukasiewiczEquiv n V).val i.succ -
        (orderedTreeLukasiewiczEquiv n V).val i.castSucc ≤ (d : ℤ) - 1 := by
  rcases V with ⟨V, hV, rfl⟩; dsimp only; rw [hV.treeMaxOutdegree_le_iff d]
  refine ⟨fun h i ↦ ?_, fun h u hu ↦ ?_⟩
  · have hsub := orderedTreeLukasiewiczWalk_sub V i
    have hmem : (orderedTreeLexList V)[i.val]'(by
        rw [length_orderedTreeLexList]; exact i.isLt) ∈ orderedTreeLexList V :=
      List.getElem_mem _
    have hdeg := h _ (mem_orderedTreeLexList.mp hmem)
    change orderedTreeLukasiewiczWalk V i.succ -
      orderedTreeLukasiewiczWalk V i.castSucc ≤ (d : ℤ) - 1; omega
  · obtain ⟨i, hi, hiu⟩ := List.mem_iff_getElem.mp (mem_orderedTreeLexList.mpr hu)
    rw [← hiu]; have hlen : i < V.card := by rwa [length_orderedTreeLexList] at hi
    have hsub := orderedTreeLukasiewiczWalk_sub V ⟨i, hlen⟩
    have hstep : orderedTreeLukasiewiczWalk V (⟨i, hlen⟩ : Fin V.card).succ -
        orderedTreeLukasiewiczWalk V (⟨i, hlen⟩ : Fin V.card).castSucc ≤ (d : ℤ) - 1 :=
      h ⟨i, hlen⟩
    dsimp only at hsub; rw [hsub] at hstep; omega

private lemma lukasiewiczWalkPath_penultimate_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {f : Fin (n + 1) → ℤ} (hf : IsLukasiewiczWalkPath f) :
    f ⟨n - 1, by omega⟩ = 0 := by
  have hnonneg := hf.2.2.1 ⟨n - 1, by omega⟩; have hlast := hf.2.2.2 ⟨n - 1, by omega⟩
  have hsucc : (⟨n - 1, by omega⟩ : Fin n).succ = Fin.last n := Fin.ext (by dsimp; omega)
  rw [hsucc, hf.2.1] at hlast; dsimp [Fin.castSucc] at hnonneg hlast; omega

/-- For $n \ge 1$, restricting a Łukasiewicz walk path $f : \mathrm{Fin}(n + 1) \to \mathbb{Z}$ to
its first $n - 1$ increments gives a bijection onto `LukasiewiczPath (n - 1)`. -/
def lukasiewiczWalkPathEquivLukasiewiczPath {n : ℕ} (hn : 1 ≤ n) :
    {f : Fin (n + 1) → ℤ // IsLukasiewiczWalkPath f} ≃ LukasiewiczPath (n - 1) where
  toFun f :=
    { steps i := f.val ⟨i.val + 1, by omega⟩ - f.val ⟨i.val, by omega⟩
      step_ge i := f.property.2.2.2 ⟨i.val, by omega⟩
      prefix_nonneg k hk := by
        have hsum : (∑ i : Fin (n - 1),
            if (i : ℕ) < k then (f.val ⟨i.val + 1, by omega⟩ - f.val ⟨i.val, by omega⟩) else 0) =
            f.val ⟨k, by omega⟩ := by
          induction k with
          | zero => simp [f.property.1]
          | succ r ih =>
            have hr : r ≤ n - 1 := by omega
            have h1 : (∑ i : Fin (n - 1),
                if (i : ℕ) < r + 1 then (f.val ⟨i.val +
                    1, by omega⟩ - f.val ⟨i.val, by omega⟩) else 0) -
                (∑ i : Fin (n - 1),
                  if (i : ℕ) < r then (f.val ⟨i.val +
                      1, by omega⟩ - f.val ⟨i.val, by omega⟩) else 0) =
                f.val ⟨r + 1, by omega⟩ - f.val ⟨r, by omega⟩ := by
              rw [← sum_sub_distrib, show (∑ i : Fin (n - 1),
                  ((if (i : ℕ) < r + 1 then
                      f.val ⟨i.val + 1, by omega⟩ - f.val ⟨i.val, by omega⟩ else 0) -
                    (if (i : ℕ) < r then
                      f.val ⟨i.val + 1, by omega⟩ - f.val ⟨i.val, by omega⟩ else 0))) =
                  ∑ i : Fin (n - 1), if i = ⟨r, by omega⟩ then
                    (f.val ⟨i.val + 1, by omega⟩ - f.val ⟨i.val, by omega⟩) else 0 from
                sum_congr rfl fun i _ ↦ by
                  by_cases hi : i = ⟨r, by omega⟩
                  · rw [hi]; simp
                  · have hne : i.val ≠ r := fun h ↦ hi (Fin.ext h)
                    by_cases hlt1 : i.val < r
                    · simp [hi, hlt1, show i.val < r + 1 by omega]
                    · simp [hi, hlt1, show ¬ i.val < r + 1 by omega]]
              simp
            have := ih hr; linarith
        rw [hsum]; exact f.property.2.2.1 ⟨k, by omega⟩
      final_zero := by
        suffices hsum : ∀ (t : ℕ) (ht : t ≤ n - 1),
            (∑ i : Fin t, (f.val ⟨i.val + 1, by omega⟩ - f.val ⟨i.val, by omega⟩)) =
                f.val ⟨t, by omega⟩ by
          rw [hsum (n - 1) le_rfl]; exact lukasiewiczWalkPath_penultimate_eq_zero hn f.property
        intro t; induction t with
        | zero => intro _; simp [f.property.1]
        | succ r ih =>
          intro hr; rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
          rw [ih (Nat.le_of_succ_le hr)]; ring }
  invFun p :=
    ⟨fun k : Fin (n + 1) ↦
      ∑ j : Fin k.val, if hj : j.val < n - 1 then p.steps ⟨j.val, hj⟩ else -1,
     by
      refine ⟨sum_eq_zero fun j _ ↦ Fin.elim0 j, ?_, ?_, ?_⟩
      · simp only [Fin.val_last]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        simp only [Nat.add_sub_cancel]; rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.val_castSucc]
        have hsum : (∑ x : Fin m, if h : x.val < m then p.steps ⟨x.val, h⟩ else -1) =
            ∑ i : Fin m, p.steps i := sum_congr rfl fun x _ ↦ dite_eq_left x.isLt
        have hfin : ∑ i : Fin m, p.steps i = 0 := by simpa using p.final_zero
        rw [hsum, hfin]; ring
      · intro i; dsimp [Fin.castSucc]; have hi : i.val ≤ n - 1 := by omega
        have hrhs : (∑ r : Fin (n - 1), if (r : ℕ) < i.val then p.steps r else 0) =
            ∑ r ∈ range (n - 1),
              if r < i.val then (if hr : r < n - 1 then p.steps ⟨r, hr⟩ else 0) else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact sum_congr rfl fun r _ ↦ by rw [dite_eq_left r.isLt]
        have hsum : (∑ j : Fin i.val, if hj : j.val < n - 1 then p.steps ⟨j.val, hj⟩ else -1) =
            ∑ r : Fin (n - 1), if (r : ℕ) < i.val then p.steps r else 0 := by
          rw [Fin.sum_univ_eq_sum_range
              (fun j ↦ if hj : j < n - 1 then p.steps ⟨j, hj⟩ else -1) i.val,
            hrhs, ← sum_filter]
          have hfilt : (range (n - 1)).filter (· < i.val) = range i.val := by
            ext x; simp only [mem_filter, mem_range]; omega
          rw [hfilt]; refine sum_congr rfl fun j hj ↦ ?_
          rw [mem_range] at hj; simp [show j < n - 1 by omega]
        rw [hsum]; exact p.prefixSum_nonneg i.val
      · intro i; simp only [Fin.val_succ, Fin.val_castSucc]; rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_last, Fin.val_castSucc]
        split_ifs with hi
        · have := p.step_ge ⟨i.val, hi⟩; linarith
        · linarith⟩
  left_inv f := by
    apply Subtype.ext; ext k; rcases k with ⟨m, hm⟩; dsimp only
    induction m with
    | zero =>
      have h0 : (f.val ⟨0, hm⟩ : ℤ) = f.val 0 := rfl
      rw [h0, f.property.1]; exact sum_eq_zero fun j _ ↦ Fin.elim0 j
    | succ r ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      split_ifs with hr
      · ring
      · obtain rfl : r = n - 1 := by omega
        have hpen := lukasiewiczWalkPath_penultimate_eq_zero hn f.property
        have hidx : (⟨n - 1 + 1, hm⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by dsimp; omega)
        rw [hidx, f.property.2.1, hpen]; ring
  right_inv p := by
    ext i; simp only; rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, i.isLt, ↓reduceDIte, Fin.val_castSucc]; ring

end LexAndLukasiewiczWalk

/-! ### 3. Kemperman's Cycle Lemma -/

section KempermanCycleLemma

/-- Cyclic rotation of a tuple $x : \mathrm{Fin}\;n \to \mathbb{Z}$ by offset $r : \mathrm{Fin}\;n$:
$(\sigma_r x)_i = x_{(r + i) \bmod n}$. -/
@[expose] def cyclicShiftTuple {n : ℕ} (r : Fin n) (x : Fin n → ℤ) (i : Fin n) : ℤ :=
  x ⟨(r.val + i.val) % n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩

/-- Pointwise evaluation of `ProbabilityTheory.cyclicShiftTuple`. -/
@[simp, grind =]
theorem cyclicShiftTuple_apply {n : ℕ} (r : Fin n) (x : Fin n → ℤ) (i : Fin n) :
    cyclicShiftTuple r x i =
      x ⟨(r.val + i.val) % n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) r.isLt)⟩ := rfl

/-- Partial-sum walk $S^{(r)}(k) = \sum_{j=0}^{k-1} (\sigma_r x)_j$ of the cyclic rotation
$\sigma_r x$. -/
@[expose] def cyclicShiftWalk {n : ℕ} (r : Fin n) (x : Fin n → ℤ) (k : Fin (n + 1)) : ℤ :=
  ∑ j : Fin k.val, cyclicShiftTuple r x ⟨j.val, lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp k.isLt)⟩

/-- At step $0$, `ProbabilityTheory.cyclicShiftWalk` equals $0$. -/
@[simp, grind =]
theorem cyclicShiftWalk_zero {n : ℕ} (r : Fin n) (x : Fin n → ℤ) : cyclicShiftWalk r x 0 = 0 := by
  rw [cyclicShiftWalk]; exact sum_eq_zero fun j _ ↦ Fin.elim0 j

/-- Step increment of `ProbabilityTheory.cyclicShiftWalk` at index $i : \mathrm{Fin}\;n$. -/
theorem cyclicShiftWalk_sub {n : ℕ} (r : Fin n) (x : Fin n → ℤ) (i : Fin n) :
    cyclicShiftWalk r x i.succ - cyclicShiftWalk r x i.castSucc = cyclicShiftTuple r x i := by
  simp only [cyclicShiftWalk, Fin.val_succ, Fin.val_castSucc]
  rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; ring

private def periodicPrefixSum {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℤ) (m : ℕ) : ℤ :=
  ∑ j : Fin m, x ⟨j.val % n, Nat.mod_lt _ hn⟩

private lemma periodicPrefixSum_add {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℤ) (a b : ℕ) :
    periodicPrefixSum hn x (a + b) =
      periodicPrefixSum hn x a + ∑ j : Fin b, x ⟨(a + j.val) % n, Nat.mod_lt _ hn⟩ := by
  simp only [periodicPrefixSum, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd]

private lemma periodicPrefixSum_add_self {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℤ)
    (hsum : ∑ i : Fin n, x i = -1) (a : ℕ) :
    periodicPrefixSum hn x (a + n) = periodicPrefixSum hn x a - 1 := by
  rw [periodicPrefixSum_add]
  have hbij : (∑ j : Fin n, x ⟨(a + j.val) % n, Nat.mod_lt _ hn⟩) = ∑ i : Fin n, x i := by
    refine Finset.sum_bij (fun j _ ↦ ⟨(a + j.val) % n, Nat.mod_lt _ hn⟩)
      (fun _ _ ↦ mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro j₁ _ j₂ _ heq
      have hmod : (a + j₁.val) % n = (a + j₂.val) % n := congrArg Fin.val heq
      have hdvd : (n : ℤ) ∣ (j₁.val : ℤ) - (j₂.val : ℤ) := by
        have h1 : (n : ℤ) ∣ ((a : ℤ) + j₁.val) - ((a : ℤ) + j₂.val) :=
          Int.modEq_iff_dvd.mp (by exact_mod_cast hmod.symm)
        convert h1 using 1; ring
      obtain ⟨q, hq⟩ := hdvd; have hj1 := j₁.isLt; have hj2 := j₂.isLt
      have hq0 : q = 0 := by nlinarith
      subst hq0; exact Fin.ext (by omega)
    · intro i _
      let j : Fin n := ⟨(n - a % n + i.val) % n, Nat.mod_lt _ hn⟩
      refine ⟨j, mem_univ _, Fin.ext ?_⟩; dsimp [j]
      have ha_mod : a % n < n := Nat.mod_lt a hn; have hdiv := Nat.mod_add_div a n
      have heq_nat : a + (n - a % n + i.val) = n * (a / n + 1) + i.val := by
        rw [Nat.mul_add_one]; omega
      rw [Nat.add_mod_mod, heq_nat, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  rw [hbij, hsum]; ring

private lemma cyclicShiftWalk_eq_periodicPrefixSum_sub {n : ℕ} (hn : 1 ≤ n) (r : Fin n)
    (x : Fin n → ℤ) (k : Fin (n + 1)) :
    cyclicShiftWalk r x k =
        periodicPrefixSum hn x (r.val + k.val) - periodicPrefixSum hn x r.val := by
  rw [periodicPrefixSum_add hn x r.val k.val, add_sub_cancel_left]; rfl

/-- **Kemperman's Cycle Lemma**: every integer tuple $(x_0, \dots, x_{n-1})$ of length $n \ge 1$
with $x_i \ge -1$ and $\sum_{i=0}^{n-1} x_i = -1$ admits a unique cyclic rotation whose partial
sums form a Łukasiewicz walk path. -/
theorem existsUnique_cyclicShift_isLukasiewiczWalkPath {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℤ)
    (hx : ∀ i : Fin n, -1 ≤ x i) (hsum : ∑ i : Fin n, x i = -1) :
    ∃! r : Fin n, IsLukasiewiczWalkPath (cyclicShiftWalk r x) := by
  have hne_univ : (univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  let S : Fin n → ℤ := fun a ↦ periodicPrefixSum hn x a.val
  let M : ℤ := univ.inf' hne_univ S
  have hM_le : ∀ a : Fin n, M ≤ S a := fun a ↦ inf'_le S (mem_univ a)
  let minSet : Finset (Fin n) := univ.filter fun a : Fin n ↦ S a = M
  have hmin_ne : minSet.Nonempty :=
    let ⟨a₀, _, ha₀⟩ := exists_mem_eq_inf' hne_univ S
    ⟨a₀, mem_filter.mpr ⟨mem_univ a₀, ha₀.symm⟩⟩
  let r₀ : Fin n := minSet.min' hmin_ne
  have hr₀_val : S r₀ = M := (mem_filter.mp (min'_mem minSet hmin_ne)).2
  have hr₀_min : ∀ a : Fin n, S a = M → r₀ ≤ a := fun a ha ↦
    min'_le minSet a (mem_filter.mpr ⟨mem_univ a, ha⟩)
  have hpath_iff : ∀ r : Fin n, IsLukasiewiczWalkPath (cyclicShiftWalk r x) ↔
      ∀ m : Fin n, periodicPrefixSum hn x r.val ≤ periodicPrefixSum hn x (r.val + m.val) := by
    intro r; refine ⟨fun h m ↦ ?_, fun h ↦ ?_⟩
    · have h0 := h.2.2.1 m; rw [cyclicShiftWalk_eq_periodicPrefixSum_sub hn r x m.castSucc] at h0
      dsimp [Fin.castSucc] at h0; linarith
    · refine ⟨cyclicShiftWalk_zero r x, ?_, ?_, ?_⟩
      · rw [cyclicShiftWalk_eq_periodicPrefixSum_sub hn r x (Fin.last n)]
        simp only [Fin.val_last, periodicPrefixSum_add_self hn x hsum r.val]; ring
      · intro m; rw [cyclicShiftWalk_eq_periodicPrefixSum_sub hn r x m.castSucc]
        have hm := h m; dsimp [Fin.castSucc]; linarith
      · intro i; rw [cyclicShiftWalk_sub]; exact hx _
  refine ⟨r₀, (hpath_iff r₀).mpr fun m ↦ ?_, fun r hr ↦ ?_⟩
  · have hr₀_lt := r₀.isLt; have hm_lt := m.isLt
    by_cases hlt : r₀.val + m.val < n
    · have hle := hM_le ⟨r₀.val + m.val, hlt⟩; dsimp [S] at hr₀_val hle; linarith
    · let q : Fin n := ⟨r₀.val + m.val - n, by omega⟩
      have hq_lt : q < r₀ := Fin.mk_lt_mk.mpr (by change r₀.val + m.val - n < r₀.val; omega)
      have hq_gt : M < S q := (eq_or_lt_of_le (hM_le q)).resolve_left
        fun heq ↦ not_lt_of_ge (hr₀_min q heq.symm) hq_lt
      have hper := periodicPrefixSum_add_self hn x hsum q.val
      have hidx : q.val + n = r₀.val + m.val := by
          change r₀.val + m.val - n + n = r₀.val + m.val; omega
      rw [hidx] at hper; dsimp [S] at hr₀_val hq_gt; omega
  · have hr_cond := (hpath_iff r).mp hr
    have hr_lt := r.isLt; have hr₀_lt := r₀.isLt; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · let m : Fin n := ⟨r₀.val - r.val, by omega⟩; have hm := hr_cond m
      have hidx : r.val + m.val = r₀.val := by change r.val + (r₀.val - r.val) = r₀.val; omega
      rw [hidx] at hm; have hle := hM_le r; dsimp [S] at hr₀_val hle
      exact not_lt_of_ge (hr₀_min r (by dsimp [S]; omega)) (show r.val < r₀.val from hlt)
    · let m : Fin n := ⟨n - (r.val - r₀.val), by omega⟩; have hm := hr_cond m
      have hidx : r.val + m.val = r₀.val + n := by
          change r.val + (n - (r.val - r₀.val)) = r₀.val + n; omega
      rw [hidx, periodicPrefixSum_add_self hn x hsum r₀.val] at hm
      have hle := hM_le r; dsimp [S] at hr₀_val hle; omega

end KempermanCycleLemma

/-! ### 4. Reduced ordered tree (contracting outdegree-1 vertices) -/

section ReducedOrderedTree

/-- The reduced ordered tree $V_{\mathrm{red}}$ obtained by contracting all outdegree-$1$
vertices in $V$. -/
def reducedOrderedTree (V : Finset (List ℕ)) : Finset (List ℕ) :=
  if h0 : [] ∈ V then
    if h1 : treeOffspringCount V [] = 1 ∧ [0] ∈ V then
      have _hlt0 : (ProbabilityTheory.treeSubtree V [0]).card < V.card :=
        card_treeSubtree_singleton_lt h0 h1.2
      reducedOrderedTree (ProbabilityTheory.treeSubtree V [0])
    else
      ProbabilityTheory.treeBranch (treeOffspringCount V [])
        fun i : Fin (treeOffspringCount V []) ↦
          if hi : [(i : ℕ)] ∈ V then
            have _hlti : (ProbabilityTheory.treeSubtree V [(i : ℕ)]).card < V.card :=
              card_treeSubtree_singleton_lt h0 hi
            reducedOrderedTree (ProbabilityTheory.treeSubtree V [(i : ℕ)])
          else {[]}
  else V
termination_by V.card

/-- Recursive unfolding of `ProbabilityTheory.reducedOrderedTree` on any rooted ordered tree $V$. -/
theorem IsRootedOrderedTree.reducedOrderedTree_eq {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) :
    ProbabilityTheory.reducedOrderedTree V =
      if treeOffspringCount V [] = 1 then
        ProbabilityTheory.reducedOrderedTree (ProbabilityTheory.treeSubtree V [0])
      else
        ProbabilityTheory.treeBranch (treeOffspringCount V [])
          fun i : Fin (treeOffspringCount V []) ↦
            ProbabilityTheory.reducedOrderedTree (ProbabilityTheory.treeSubtree V [(i : ℕ)]) := by
  conv_lhs => rw [ProbabilityTheory.reducedOrderedTree]
  rw [dite_eq_left hV.1]
  by_cases hk : treeOffspringCount V [] = 1
  · rw [dite_eq_left ⟨hk, child_mem_of_lt hV (by omega)⟩, ite_eq_left hk]
  · rw [dite_eq_right (fun h ↦ hk h.1), ite_eq_right hk]
    congr 1; funext i; rw [dite_eq_left (child_mem_of_lt hV i.isLt)]

private lemma tree_strong_rec (P : Finset (List ℕ) → Prop)
    (hstep : ∀ (W : Finset (List ℕ)) (_hW : IsRootedOrderedTree W) (k : ℕ)
      (_hk : treeOffspringCount W [] = k),
      (∀ j : Fin k, P (ProbabilityTheory.treeSubtree W [(j : ℕ)])) → P W)
    {V : Finset (List ℕ)} (hV : IsRootedOrderedTree V) : P V := by
  suffices ∀ (n : ℕ) {W : Finset (List ℕ)}, IsRootedOrderedTree W → W.card = n → P W from
    this V.card hV rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hW hcard; obtain ⟨k, hk⟩ : ∃ k, treeOffspringCount W [] = k := ⟨_, rfl⟩
    refine hstep W hW k hk fun j ↦
      ih _ ?_ (hW.treeSubtree (child_mem_of_lt hW (hk.symm ▸ j.isLt))) rfl
    rw [← hcard]; exact card_treeSubtree_singleton_lt hW.1 (child_mem_of_lt hW (hk.symm ▸ j.isLt))

private lemma reducedOrderedTree_treeBranch_of_ne_one {W : Finset (List ℕ)}
    (hW : IsRootedOrderedTree W) {k : ℕ} (hk : treeOffspringCount W [] = k) (hk1 : k ≠ 1) :
    ProbabilityTheory.reducedOrderedTree W =
      ProbabilityTheory.treeBranch k fun j : Fin k ↦
        ProbabilityTheory.reducedOrderedTree (ProbabilityTheory.treeSubtree W [(j : ℕ)]) := by
  rw [hW.reducedOrderedTree_eq, ite_eq_right (by omega)]; subst hk; rfl

/-- Contracting outdegree-$1$ vertices preserves the rooted ordered tree property. -/
theorem IsRootedOrderedTree.reducedOrderedTree {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) :
    IsRootedOrderedTree (ProbabilityTheory.reducedOrderedTree V) := by
  refine tree_strong_rec (fun W ↦ IsRootedOrderedTree (ProbabilityTheory.reducedOrderedTree W))
    (fun _ hW k hk ih ↦ ?_) hV
  by_cases hk1 : k = 1
  · subst hk1; rw [hW.reducedOrderedTree_eq, ite_eq_left hk]; exact ih 0
  · rw [reducedOrderedTree_treeBranch_of_ne_one hW hk hk1]; exact IsRootedOrderedTree.treeBranch ih

/-- Contracting outdegree-$1$ vertices preserves all degree counts $N_i(V)$ for $i \neq 1$. -/
theorem IsRootedOrderedTree.treeDegreeCount_reducedOrderedTree_of_ne_one
    {V : Finset (List ℕ)} (hV : IsRootedOrderedTree V) {i : ℕ} (hi : i ≠ 1) :
    treeDegreeCount i (ProbabilityTheory.reducedOrderedTree V) = treeDegreeCount i V := by
  refine tree_strong_rec
    (fun W ↦ treeDegreeCount i (ProbabilityTheory.reducedOrderedTree W) = treeDegreeCount i W)
    (fun W hW k hk ih ↦ ?_) hV
  let F : Fin k → Finset (List ℕ) := fun j ↦ ProbabilityTheory.treeSubtree W [(j : ℕ)]
  have hF : ∀ j, IsRootedOrderedTree (F j) := fun j ↦
    hW.treeSubtree (child_mem_of_lt hW (hk.symm ▸ j.isLt))
  have hdeg_W : treeDegreeCount i W =
      (if k = i then 1 else 0) + ∑ j : Fin k, treeDegreeCount i (F j) := by
    nth_rw 1 [eq_treeBranch_of_offspringCount hW hk]; exact treeDegreeCount_treeBranch hF i
  dsimp only [F] at *
  by_cases hk1 : k = 1
  · subst hk1; have ih0 := ih 0; simp only [Fin.val_zero] at ih0
    rw [hW.reducedOrderedTree_eq, ite_eq_left hk, ih0, hdeg_W,
      ite_eq_right (fun h ↦ hi h.symm), zero_add, Fin.sum_univ_one]; simp only [Fin.val_zero]
  · rw [reducedOrderedTree_treeBranch_of_ne_one hW hk hk1,
      treeDegreeCount_treeBranch fun j ↦ (hF j).reducedOrderedTree, hdeg_W]
    congr 1; exact sum_congr rfl fun j _ ↦ ih j

/-- The reduced ordered tree has no vertices of outdegree $1$: $N_1(V_{\mathrm{red}}) = 0$. -/
theorem IsRootedOrderedTree.treeDegreeCount_reducedOrderedTree_one
    {V : Finset (List ℕ)} (hV : IsRootedOrderedTree V) :
    treeDegreeCount 1 (ProbabilityTheory.reducedOrderedTree V) = 0 := by
  refine tree_strong_rec
    (fun W ↦ treeDegreeCount 1 (ProbabilityTheory.reducedOrderedTree W) = 0)
    (fun W hW k hk ih ↦ ?_) hV
  let F : Fin k → Finset (List ℕ) := fun j ↦ ProbabilityTheory.treeSubtree W [(j : ℕ)]
  have hF : ∀ j, IsRootedOrderedTree (F j) := fun j ↦
    hW.treeSubtree (child_mem_of_lt hW (hk.symm ▸ j.isLt))
  by_cases hk1 : k = 1
  · subst hk1; rw [hW.reducedOrderedTree_eq, ite_eq_left hk]; exact ih 0
  · rw [reducedOrderedTree_treeBranch_of_ne_one hW hk hk1,
      treeDegreeCount_treeBranch fun j ↦ (hF j).reducedOrderedTree, ite_eq_right hk1, zero_add]
    exact sum_eq_zero fun j _ ↦ ih j

/-- Cardinality of the reduced ordered tree: $|V_{\mathrm{red}}| = |V| - N_1(V)$. -/
theorem IsRootedOrderedTree.card_reducedOrderedTree {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) :
    (ProbabilityTheory.reducedOrderedTree V).card = V.card - treeDegreeCount 1 V := by
  refine tree_strong_rec
    (fun W ↦ (ProbabilityTheory.reducedOrderedTree W).card = W.card - treeDegreeCount 1 W)
    (fun W hW k hk ih ↦ ?_) hV
  let F : Fin k → Finset (List ℕ) := fun j ↦ ProbabilityTheory.treeSubtree W [(j : ℕ)]
  have hF : ∀ j, IsRootedOrderedTree (F j) := fun j ↦
    hW.treeSubtree (child_mem_of_lt hW (hk.symm ▸ j.isLt))
  have hd := eq_treeBranch_of_offspringCount hW hk
  have hcard_W : W.card = 1 + ∑ j : Fin k, (F j).card := by
    nth_rw 1 [hd]; exact card_treeBranch k F
  have hdeg1_W : treeDegreeCount 1 W =
      (if k = 1 then 1 else 0) + ∑ j : Fin k, treeDegreeCount 1 (F j) := by
    nth_rw 1 [hd]; exact treeDegreeCount_treeBranch hF 1
  dsimp only [F] at *
  by_cases hk1 : k = 1
  · subst hk1; have ih0 := ih 0; simp only [Fin.val_zero] at ih0
    rw [hW.reducedOrderedTree_eq, ite_eq_left hk, ih0, hcard_W, hdeg1_W, ite_eq_left rfl]
    simp only [Fin.sum_univ_one, Fin.val_zero]; omega
  · rw [reducedOrderedTree_treeBranch_of_ne_one hW hk hk1, card_treeBranch,
      hcard_W, hdeg1_W, ite_eq_right hk1, zero_add]
    have hsub_sum : (∑ j : Fin k, (ProbabilityTheory.reducedOrderedTree (F j)).card) =
        (∑ j : Fin k, (F j).card) - ∑ j : Fin k, treeDegreeCount 1 (F j) := by
      rw [sum_congr rfl fun j _ ↦ ih j, Finset.sum_tsub_distrib _ fun j _ ↦ by
        rw [treeDegreeCount_apply]; exact card_filter_le _ _]
    have hle : ∑ j : Fin k, treeDegreeCount 1 (F j) ≤ ∑ j : Fin k, (F j).card :=
      sum_le_sum fun j _ ↦ by rw [treeDegreeCount_apply]; exact card_filter_le _ _
    dsimp only [F] at hsub_sum hle; omega

/-- Deleting all zero increments from the Łukasiewicz walk of $V$ yields the Łukasiewicz walk
step sequence of the reduced ordered tree $V_{\mathrm{red}}$. -/
theorem IsRootedOrderedTree.lukasiewiczSteps_reducedOrderedTree {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) :
    orderedTreeLukasiewiczSteps (ProbabilityTheory.reducedOrderedTree V) =
      (orderedTreeLukasiewiczSteps V).filter (· ≠ 0) := by
  refine tree_strong_rec
    (fun W ↦ orderedTreeLukasiewiczSteps (ProbabilityTheory.reducedOrderedTree W) =
      (orderedTreeLukasiewiczSteps W).filter (· ≠ 0))
    (fun W hW k hk ih ↦ ?_) hV
  let F : Fin k → Finset (List ℕ) := fun j ↦ ProbabilityTheory.treeSubtree W [(j : ℕ)]
  have hF : ∀ j, IsRootedOrderedTree (F j) := fun j ↦
    hW.treeSubtree (child_mem_of_lt hW (hk.symm ▸ j.isLt))
  have hsteps_W := orderedTreeLukasiewiczSteps_eq_branch hW hk
  dsimp only [F] at *
  by_cases hk1 : k = 1
  · subst hk1; have ih0 := ih 0; simp only [Fin.val_zero] at ih0
    rw [hW.reducedOrderedTree_eq, ite_eq_left hk, ih0, hsteps_W]; simp [List.finRange_succ]
  · rw [reducedOrderedTree_treeBranch_of_ne_one hW hk hk1,
      orderedTreeLukasiewiczSteps_treeBranch fun j ↦ (hF j).reducedOrderedTree, hsteps_W,
      List.filter_cons, decide_eq_true (by omega : ((k : ℤ) - 1) ≠ 0), List.filter_flatMap]
    congr 2; funext j; exact ih j

/-- Non-vacuity witness: the $4$-vertex rooted ordered tree $\{[], [0], [0, 0], [0, 1]\}$ has
cardinality $4$, $2$ leaves, $1$ vertex of outdegree $1$, $1$ vertex of outdegree $2$, and
reduced tree $\{[], [0], [1]\}$ of cardinality $3$. -/
theorem exists_concrete_orderedTree_stats :
    ∃ V : Finset (List ℕ),
      IsRootedOrderedTree V ∧ V.card = 4 ∧ treeLeafCount V = 2 ∧
        treeDegreeCount 1 V = 1 ∧ treeDegreeCount 2 V = 1 ∧
        (reducedOrderedTree V).card = 3 := by
  let V : Finset (List ℕ) := {[], [0], [0, 0], [0, 1]}
  have hnil : IsRootedOrderedTree ({[]} : Finset (List ℕ)) := by
    refine ⟨mem_singleton_self _, fun u v huv hv ↦ ?_, fun u i j hj _ ↦ ?_⟩
    · rw [mem_singleton] at hv ⊢; subst hv; simpa using huv
    · rw [mem_singleton] at hj; simp at hj
  have hV_eq : V = ProbabilityTheory.treeBranch 1 fun _ ↦
      ProbabilityTheory.treeBranch 2 fun _ ↦ {[]} := by decide
  have hV : IsRootedOrderedTree V :=
    hV_eq ▸ IsRootedOrderedTree.treeBranch fun _ ↦ IsRootedOrderedTree.treeBranch fun _ ↦ hnil
  have hcard : V.card = 4 := by decide
  have hleaf : treeLeafCount V = 2 := by decide
  have hd1 : treeDegreeCount 1 V = 1 := by decide
  have hd2 : treeDegreeCount 2 V = 1 := by decide
  exact ⟨V, hV, hcard, hleaf, hd1, hd2, by rw [hV.card_reducedOrderedTree, hcard, hd1]⟩

end ReducedOrderedTree

end ProbabilityTheory
