/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Adjacency
import Mathlib.Tactic.TypeStar

/-!
# A spanning `K₃,₃` subgraph

If a bipartite graph has a `K₃,₃` subgraph that contains every vertex, then the graph is `K₃,₃`. A
further edge would join two vertices on one side of `K₃,₃`. These have a common neighbour on the
other side, and this gives a triangle.

## Main results

* `iso_k33_of_spanning`: the graph is `K₃,₃`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51 (statement 5.3)
-/

public section

namespace PaperLib.PerfectGraph

/-- Let `a 0, a 1, a 2` and `b 0, b 1, b 2` be the sides of a `K₃,₃` subgraph of the bipartite graph
`H`, and suppose that these are all the vertices of `H`. Then `H` is isomorphic to `K₃,₃`. The map
from `K₃,₃` to `H` is `a` on one side and `b` on the other. -/
theorem iso_k33_of_spanning {W : Type*} {H : SimpleGraph W} (hbip : H.IsBipartite)
    {a b : Fin 3 → W} (ha : Function.Injective a) (hb : Function.Injective b)
    (hadj : ∀ i j, H.Adj (a i) (b j)) (hcover : ∀ v, v ∈ Set.range a ∪ Set.range b) :
    Nonempty (H ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  have hbij : Function.Bijective (Sum.elim a b) :=
    ⟨ha.sumElim hb fun i j => (hadj i j).ne, fun v => by
      rcases hcover v with ⟨i, rfl⟩ | ⟨j, rfl⟩
      exacts [⟨.inl i, rfl⟩, ⟨.inr j, rfl⟩]⟩
  refine ⟨(⟨Equiv.ofBijective _ hbij, ?_⟩ : completeBipartiteGraph (Fin 3) (Fin 3) ≃g H).symm⟩
  rintro (i | i) (j | j) <;> simp only [Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr]
  · exact iff_of_false (fun h => no_triangle_of_bipartite hbip h (hadj j 0) (hadj i 0)) (by simp)
  · exact iff_of_true (hadj i j) (by simp)
  · exact iff_of_true (hadj j i).symm (by simp)
  · exact iff_of_false (fun h =>
      no_triangle_of_bipartite hbip h (hadj 0 j).symm (hadj 0 i).symm) (by simp)

end PaperLib.PerfectGraph
