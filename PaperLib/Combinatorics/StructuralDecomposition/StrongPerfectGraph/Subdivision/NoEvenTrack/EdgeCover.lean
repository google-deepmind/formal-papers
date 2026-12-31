/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Subdivision.Defs
import TauCeti.Combinatorics.Graph.Matching.VertexCover
import Mathlib.Tactic.TypeStar

/-!
# Covering the edges of a bipartite graph

König's theorem says that in a finite bipartite graph the largest number of pairwise disjoint edges
equals the smallest number of vertices that meet every edge. This file states it for a set `X` of
edges of a bipartite graph. The theorem itself is taken from TauCeti
(`Graph.IsBipartition.exists_isMatching_isVertexCover_card_eq`).

## Main results

* `exists_cover_of_forall_card_le`: a cover with at most `n` vertices

## References

* D. König, *Über Graphen und ihre Anwendung auf Determinantentheorie und Mengenlehre*, Math. Ann.
  77 (1916) 453–465, doi:10.1007/BF01456961
-/

public section

namespace PaperLib.PerfectGraph

open scoped Graph

/-- Let `X` be a set of edges of a finite bipartite graph, and suppose that `X` has no more than `n`
pairwise disjoint edges. Then some `n` or fewer vertices meet every edge of `X`. -/
theorem exists_cover_of_forall_card_le {W : Type*} [Finite W] {H : SimpleGraph W}
    (hbip : H.IsBipartite) {X : Set (Sym2 W)} (hXE : X ⊆ H.edgeSet) {n : ℕ}
    (hn : ∀ M : Finset (Sym2 W), (M : Set (Sym2 W)) ⊆ X →
      (M : Set (Sym2 W)).Pairwise DisjointEdges → M.card ≤ n) :
    ∃ C : Finset W, C.card ≤ n ∧ ∀ e ∈ X, ∃ v ∈ C, v ∈ e := by
  classical
  have hK : (SimpleGraph.fromEdgeSet X).edgeSet = X := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    exact fun e he hd => H.not_isDiag_of_mem_edgeSet (hXE he) hd
  have hKH : SimpleGraph.fromEdgeSet X ≤ H := by
    rw [← SimpleGraph.edgeSet_subset_edgeSet, hK]
    exact hXE
  have hKb : (SimpleGraph.fromEdgeSet X).IsBipartite := hbip.mono_left hKH
  obtain ⟨L, R, hLR⟩ := hKb.exists_isBipartition_ofSimpleGraph
  obtain ⟨M, C, hM, hC, hMC⟩ := hLR.exists_isMatching_isVertexCover_card_eq
  have hmem : ∀ e : E(Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet X)), e.val ∈ X := fun e =>
    hK.subset (Graph.edgeSet_ofSimpleGraph _ ▸ e.property)
  have hinc : ∀ e ∈ X, ∀ v ∈ e, (Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet X)).Inc e v := by
    intro e he v hv
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
    exact ⟨w, (Graph.ofSimpleGraph_isLink ..).mpr ⟨rfl, hK.superset he⟩⟩
  refine ⟨C.image Subtype.val, ?_, fun e he => ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [← hMC, ← Finset.card_image_of_injective M Subtype.val_injective]
    refine hn _ (fun _ h => ?_) ?_
    · obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp h
      exact hmem e
    rintro _ he _ hf hne v ⟨hve, hvf⟩
    obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f, hf', rfl⟩ := Finset.mem_image.mp hf
    exact hne (congrArg _ (hM.eq_of_inc he' hf' (hinc _ (hmem e) v hve) (hinc _ (hmem f) v hvf)))
  · induction e with
    | mk x y =>
      rcases Graph.isVertexCover_def.mp hC (x := ⟨x, by simp⟩) (y := ⟨y, by simp⟩)
        ((Graph.ofSimpleGraph_isLink ..).mpr ⟨rfl, hK.superset he⟩) with h | h
      · exact ⟨x, Finset.mem_image_of_mem _ h, Sym2.mem_mk_left x y⟩
      · exact ⟨y, Finset.mem_image_of_mem _ h, Sym2.mem_mk_right x y⟩

end PaperLib.PerfectGraph
