/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Defs

/-!
# Small facts about adjacency

This file collects facts about single edges and nonedges: adjacency in the complement, triangles in
bipartite graphs, and deleting an edge.

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A non-edge of `Gᶜ` between distinct vertices is an edge of `G`. -/
theorem adj_of_not_compl_adj {V : Type*} {G : SimpleGraph V} {u w : V} (hne : u ≠ w) (h : ¬ Gᶜ.Adj
    u w) : G.Adj u w := by
  by_contra hcon
  exact h ⟨hne, hcon⟩

/-- A bipartite graph has no triangle. -/
theorem no_triangle_of_bipartite {W : Type*} {H : SimpleGraph W} (hbip : H.IsBipartite) {a b c : W}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hac : H.Adj a c) : False := by
  obtain ⟨col⟩ := hbip
  have h1 : col a ≠ col b := col.valid hab
  have h2 : col b ≠ col c := col.valid hbc
  have h3 : col a ≠ col c := col.valid hac
  have e1 : (col a : ℕ) ≠ (col b : ℕ) := fun h => h1 (Fin.ext h)
  have e2 : (col b : ℕ) ≠ (col c : ℕ) := fun h => h2 (Fin.ext h)
  have e3 : (col a : ℕ) ≠ (col c : ℕ) := fun h => h3 (Fin.ext h)
  have l1 := (col a).isLt
  have l2 := (col b).isLt
  have l3 := (col c).isLt
  omega

/-- A vertex complete to `X \ {x}` but not to `X` is not adjacent to `x`. -/
theorem not_adj_of_vertexComplete_diff {V : Type*} (G : SimpleGraph V) (X : Set V) (u x : V)
    (hc : VertexComplete G u (X \ {x})) (hn : ¬ VertexComplete G u X) :
    ¬ G.Adj u x := by
  classical
  intro hux
  apply hn
  intro w hw
  by_cases he : w = x
  · simpa [he] using hux
  · exact hc w ⟨hw, he⟩

/-- Deleting an edge `{u, v}` does not change adjacency from any vertex `c` distinct from `u` and
`v`. -/
theorem deleteEdges_adj_iff_of_ne {V : Type*} {G : SimpleGraph V} {u v c w : V}
    (hcu : c ≠ u) (hcv : c ≠ v) :
    (G.deleteEdges {s(u, v)}).Adj c w ↔ G.Adj c w := by
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨fun hq => hq.1, fun hq => ⟨hq, ?_⟩⟩
  simp only [Set.mem_singleton_iff, Sym2.eq_iff]
  rintro (⟨h1, -⟩ | ⟨h1, -⟩)
  · exact hcu h1
  · exact hcv h1

end PaperLib.PerfectGraph
