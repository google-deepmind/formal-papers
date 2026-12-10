/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Adding a matching back to a line graph colouring

Deleting a matching `M` from a graph and colouring the line graph of the rest with `d` colours, one
more colour can be given to all edges of `M`, since they are pairwise disjoint. This file proves
this step of the proof of König's edge colouring theorem.

## Main results

* `colorable_lineGraph_add_one_of_matching`: the extended colouring

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* D. König, *Über Graphen und ihre Anwendung auf Determinantentheorie und Mengenlehre*, Math. Ann.
  77 (1916) 453–465, doi:10.1007/BF01456961
-/

public section

namespace PaperLib.PerfectGraph

/-- From a matching edge and an incident vertex, recover the unique matching
partner and present the edge in the form `s(v, w)`. -/
private lemma matching_edge_at {W : Type*} {G : SimpleGraph W} {M : G.Subgraph}
    {e : Sym2 W} (he : e ∈ M.edgeSet) {v : W} (hv : v ∈ e) :
    ∃ w, M.Adj v w ∧ e = s(v, w) := by
  induction e with
  | _ a b =>
    rw [SimpleGraph.Subgraph.mem_edgeSet] at he
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨b, he, rfl⟩
    · exact ⟨a, he.symm, Sym2.eq_swap⟩

/-- If `M` is a matching of `G` and the line graph of `G` with the edges of `M` deleted is
`d`-colourable, then the line graph of `G` is `(d + 1)`-colourable. -/
theorem colorable_lineGraph_add_one_of_matching
    {W : Type*} [Finite W]
    (G : SimpleGraph W)
    (M : G.Subgraph) (d : Nat)
    (hM : M.IsMatching)
    (hcolor : (G.deleteEdges M.edgeSet).lineGraph.Colorable d) :
    G.lineGraph.Colorable (d + 1) := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨c⟩ := hcolor
  -- surviving edges of `G` are vertices of the deleted graph's line graph
  have hsurv : ∀ e : G.edgeSet, (e : Sym2 W) ∉ M.edgeSet →
      (e : Sym2 W) ∈ (G.deleteEdges M.edgeSet).edgeSet := by
    intro e he
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨e.2, he⟩
  refine ⟨SimpleGraph.Coloring.mk
    (fun e => if h : (e : Sym2 W) ∈ M.edgeSet then Fin.last d
      else (c ⟨(e : Sym2 W), hsurv e h⟩).castSucc) ?_⟩
  intro e₁ e₂ hadj
  obtain ⟨hne, v, hv₁, hv₂⟩ := SimpleGraph.lineGraph_adj_iff_exists.1 hadj
  by_cases h₁ : (e₁ : Sym2 W) ∈ M.edgeSet <;> by_cases h₂ : (e₂ : Sym2 W) ∈ M.edgeSet
  · -- both edges lie in the matching: impossible, they meet at `v`
    exfalso
    obtain ⟨w₁, hw₁, he₁⟩ := matching_edge_at h₁ hv₁
    obtain ⟨w₂, hw₂, he₂⟩ := matching_edge_at h₂ hv₂
    exact hne (Subtype.ext (by rw [he₁, he₂, hM.eq_of_adj_left hw₁ hw₂]))
  · rw [dite_eq_left h₁, dite_eq_right h₂]
    exact (Fin.castSucc_lt_last _).ne'
  · rw [dite_eq_right h₁, dite_eq_left h₂]
    exact (Fin.castSucc_lt_last _).ne
  · rw [dite_eq_right h₁, dite_eq_right h₂]
    have hadj' : (G.deleteEdges M.edgeSet).lineGraph.Adj
        ⟨(e₁ : Sym2 W), hsurv e₁ h₁⟩ ⟨(e₂ : Sym2 W), hsurv e₂ h₂⟩ := by
      refine SimpleGraph.lineGraph_adj_iff_exists.2 ⟨?_, v, hv₁, hv₂⟩
      intro h
      exact hne (Subtype.ext (Subtype.mk.inj h))
    exact fun h => c.valid hadj' (Fin.castSucc_injective d h)

end PaperLib.PerfectGraph
