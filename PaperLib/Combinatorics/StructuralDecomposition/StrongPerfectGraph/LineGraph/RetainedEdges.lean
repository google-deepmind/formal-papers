/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Perfect.BasicClasses.Defs
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Tactic.TypeStar

/-!
# Induced subgraphs of line graphs

An induced subgraph of the line graph of `H` is the line graph of a subgraph of `H`. This subgraph
has the same vertices as `H` and keeps the edges that are vertices of the induced subgraph. So the
induced subgraphs of line graphs of bipartite graphs are again line graphs of bipartite graphs.

## Main results

* `exists_iso_lineGraph_of_embedding`: the subgraph of `H`
* `isLineGraphOfBipartite_of_embedding`: the case of a bipartite graph `H`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- An induced subgraph of the line graph of `H` is the line graph of a subgraph of `H`. -/
theorem exists_iso_lineGraph_of_embedding (φ : G ↪g H.lineGraph) :
    ∃ H' ≤ H, Nonempty (G ≃g H'.lineGraph) := by
  have hE : (SimpleGraph.fromEdgeSet (Set.range fun x => (φ x : Sym2 W))).edgeSet =
      Set.range fun x => (φ x : Sym2 W) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
    rintro _ ⟨x, rfl⟩
    exact H.not_isDiag_of_mem_edgeSet (φ x).property
  refine ⟨.fromEdgeSet (Set.range fun x => (φ x : Sym2 W)), ?_, ⟨Equiv.ofBijective
    (fun x => ⟨φ x, hE.symm ▸ Set.mem_range_self x⟩) ⟨fun x y h => ?_, ?_⟩, fun {x y} => ?_⟩⟩
  · rw [← SimpleGraph.edgeSet_subset_edgeSet, hE]
    rintro _ ⟨x, rfl⟩
    exact (φ x).property
  · exact φ.injective (Subtype.ext (Subtype.mk.inj h))
  · rintro ⟨e, he⟩
    obtain ⟨x, rfl⟩ := hE ▸ he
    exact ⟨x, rfl⟩
  · rw [← φ.map_adj_iff, SimpleGraph.lineGraph_adj_iff_exists, SimpleGraph.lineGraph_adj_iff_exists]
    exact and_congr (by simp) Iff.rfl

/-- An induced subgraph of the line graph of a finite bipartite graph is the line graph of a
bipartite graph. -/
theorem isLineGraphOfBipartite_of_embedding [Finite W] (hH : H.IsBipartite)
    (φ : G ↪g H.lineGraph) : IsLineGraphOfBipartite G := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨H', hle, ⟨ψ⟩⟩ := exists_iso_lineGraph_of_embedding φ
  have e := H'.overFinIso rfl
  exact ⟨_, _, (hH.mono_left hle).of_hom e.symm.toHom, ⟨ψ.trans e.lineGraph⟩⟩

end PaperLib.PerfectGraph
