/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.SmallAttachment.Connectivity.AvoidingTrack
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.LineGraph.StripSystem.ConnectedSet.Traversal.DisjointTraversals
import Mathlib.Tactic.TypeStar

/-!
# A choice of rungs has at most one traversal

Let `F` be the vertex set of a path from `f₁` to `fn` with `f₁ ≠ fn`. This file shows that a choice
of rungs has at most one traversal. Let `ij` and `i'j'` be traversals. If they are the same edge in
the other direction, the ends of the rungs at `i` would be adjacent to both `f₁` and `fn`, which the
uniqueness of the edges in a traversal rules out. If they share one end, the shared end would have
too few neighbours for a 3-connected graph. If they have no common end, the file on disjoint
traversals gives a contradiction.

## Main results

* `traversal_unique`: the traversal is unique

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

/-- Let `(S, N)` be a `J`-strip system in a Berge graph `G`, where `J` is 3-connected. Let `F` be a
set such that suppose that for every choice of rungs forming a line graph `L(H)`, the neighbours of
no vertex of `F` saturate `L(H)`, and `L(H)` is nondegenerate if `J` is isomorphic to `K₄`. Let `F`
be the vertex set of a path whose ends `f₁` and `fn` are distinct. If `ij` and `i'j'` are traversals
of the same choice of rungs, then `i' = i` and `j' = j`. -/
theorem traversal_unique {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph U) (hJ : IsKConnected J 3)
    (S : U → U → Set V) (N : U → Set V) (hSN : IsJStripSystem G J S N)
    (F : Set V) (f₁ fn : V)
    (hallNotSat : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) (R : U → U → List V) (K : Set V)
        (phi : H.lineGraph ≃g G.induce K),
        K = ⋃ (u : U) (v : U) (_ : J.Adj u v), {x : V | x ∈ R u v} →
        FormsLineGraph G J S N R H →
        (∀ y ∈ F, ¬ SaturatesLineGraph H
            {e : Sym2 (Fin n) | ∃ he : e ∈ H.edgeSet,
              (↑(phi ⟨e, he⟩) : V) ∈ G.neighborSet y}) ∧
        (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4))) → NondegenerateAppearance J H))
    (hfne : f₁ ≠ fn)
    (R : U → U → List V) (hR : RungChoice G J S N R)
    (i j i' j' : U)
    (htrav : IsTraversal G J N F f₁ fn R i j)
    (htrav' : IsTraversal G J N F f₁ fn R i' j') :
    i' = i ∧ j' = j := by
  classical
  have hij : J.Adj i j := htrav.1
  have hij' : J.Adj i' j' := htrav'.1
  by_cases h1 : i' = i
  · by_cases h2 : j' = j
    · exact ⟨h1, h2⟩
    · -- `i' = i` and `j' ≠ j`: an edge at `j` avoiding `i` and `j'` is attached to `F`,
      -- yet it is disjoint from `i'j'`.
      exfalso
      rw [h1] at htrav' hij'
      obtain ⟨w, hjw, hwi, hwj'⟩ := exists_adj_ne_two hJ j i j'
      obtain ⟨r, -, -, hu⟩ := htrav.2.2.1 w hwi hjw
      have hjwne : j ≠ w := hjw.ne
      have h3 : j ≠ i := hij.ne'
      have h4 : j ≠ j' := fun h => h2 h.symm
      have h5 : i ≠ j' := hij'.ne
      have hnd : [j, w, i, j'].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
          and_true, not_or]
        tauto
      exact htrav'.2.2.2 j w hjw hnd hu.1 hu.2.1 hu.2.2.1
  · by_cases h2 : i' = j
    · rw [h2] at htrav' hij'
      by_cases h3 : j' = i
      · -- the reversed pair: the two uniqueness clauses at one edge force `f₁ = f_n`
        exfalso
        rw [h3] at htrav' hij'
        obtain ⟨w, hiw, hwj, -⟩ := exists_adj_ne_two hJ i j j
        obtain ⟨r, -, -, hu⟩ := htrav.2.1 w hwj hiw
        obtain ⟨r', -, -, hu'⟩ := htrav'.2.2.1 w hwj hiw
        exact hfne (hu.2.2.2 r' hu'.1 fn hu'.2.1 hu'.2.2.1).2.symm
      · -- `i' = j` and `j' ≠ i`: an edge at `i` avoiding `j` and `j'` is attached to `F`
        exfalso
        obtain ⟨w, hiw, hwj, hwj'⟩ := exists_adj_ne_two hJ i j j'
        obtain ⟨r, -, -, hu⟩ := htrav.2.1 w hwj hiw
        have hiwne : i ≠ w := hiw.ne
        have h4 : i ≠ j := hij.ne
        have h5 : i ≠ j' := fun h => h3 h.symm
        have h6 : j ≠ j' := hij'.ne
        have hnd : [i, w, j, j'].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            and_true, not_or]
          tauto
        exact htrav'.2.2.2 i w hiw hnd hu.1 hu.2.1 hu.2.2.1
    · by_cases h3 : j' = j
      · -- `j' = j`, `i' ∉ {i,j}`: an edge at `i` avoiding `j` and `i'` is attached to `F`
        exfalso
        rw [h3] at htrav' hij'
        obtain ⟨w, hiw, hwj, hwi'⟩ := exists_adj_ne_two hJ i j i'
        obtain ⟨r, -, -, hu⟩ := htrav.2.1 w hwj hiw
        have hiwne : i ≠ w := hiw.ne
        have h4 : i ≠ i' := fun h => h1 h.symm
        have h5 : i ≠ j := hij.ne
        have h6 : i' ≠ j := hij'.ne
        have hnd : [i, w, i', j].Nodup := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
            and_true, not_or]
          tauto
        exact htrav'.2.2.2 i w hiw hnd hu.1 hu.2.1 hu.2.2.1
      · by_cases h4 : j' = i
        · -- `j' = i`, `i' ∉ {i,j}`: an edge at `j` avoiding `i` and `i'` is attached to `F`
          exfalso
          rw [h4] at htrav' hij'
          obtain ⟨w, hjw, hwi, hwi'⟩ := exists_adj_ne_two hJ j i i'
          obtain ⟨r, -, -, hu⟩ := htrav.2.2.1 w hwi hjw
          have hjwne : j ≠ w := hjw.ne
          have h5 : j ≠ i' := fun h => h2 h.symm
          have h6 : j ≠ i := hij.ne'
          have h7 : i' ≠ i := hij'.ne
          have hnd : [j, w, i', i].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
              and_true, not_or]
            tauto
          exact htrav'.2.2.2 j w hjw hnd hu.1 hu.2.1 hu.2.2.1
        · exfalso
          have h5 : i ≠ j := hij.ne
          have h6 : i ≠ i' := fun h => h1 h.symm
          have h7 : i ≠ j' := fun h => h4 h.symm
          have h8 : j ≠ i' := fun h => h2 h.symm
          have h9 : j ≠ j' := fun h => h3 h.symm
          have h10 : i' ≠ j' := hij'.ne
          have hnd : [i, j, i', j'].Nodup := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
              and_true, not_or]
            tauto
          exact false_of_disjoint_traversals G hG J hJ S N hSN F f₁ fn
            hallNotSat R hR i j i' j' hnd htrav.2.1 htrav.2.2.1 htrav'

end PaperLib.PerfectGraph
