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
bipartite graphs, complete vertices when one vertex is deleted from the set, and deleting an edge.

## Main results

* `adj_of_not_compl_adj`: different vertices that are not adjacent in `Gᶜ` are adjacent in `G`
* `exists_common_of_three`: three edges of a bipartite graph that meet pairwise share a vertex
* `mem_and_adj_iff_of_unique`: the only neighbour of a vertex in a set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A non-edge of `Gᶜ` between distinct vertices is an edge of `G`. -/
theorem adj_of_not_compl_adj {u w : V} (hne : u ≠ w) (h : ¬ Gᶜ.Adj u w) : G.Adj u w := by
  by_contra hcon
  exact h ⟨hne, hcon⟩

/-- Being `Ḡ`-complete to `S` means being distinct from and nonadjacent to every vertex
of `S`. -/
theorem vertexComplete_compl_iff {v : V} {S : Set V} :
    VertexComplete Gᶜ v S ↔ ∀ s ∈ S, v ≠ s ∧ ¬ G.Adj v s :=
  forall₂_congr fun s _ => G.compl_adj v s

/-- A bipartite graph has no triangle. -/
theorem no_triangle_of_bipartite {W : Type*} {H : SimpleGraph W} (hbip : H.IsBipartite) {a b c : W}
    (hab : H.Adj a b) (hbc : H.Adj b c) (hac : H.Adj a c) : False := by
  classical
  exact hbip.cliqueFree (Nat.lt_succ_self 2) {a, b, c}
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

/-- In a bipartite graph, let an edge `e₁` be different from the edges `e₂` and `e₃`. If any two of
the three edges share a vertex, then some vertex lies on all three. -/
theorem exists_common_of_three {W : Type*} {H : SimpleGraph W} (hbip : H.IsBipartite)
    {e₁ e₂ e₃ : Sym2 W}
    (h1 : e₁ ∈ H.edgeSet) (h2 : e₂ ∈ H.edgeSet) (h3 : e₃ ∈ H.edgeSet)
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃)
    (m12 : ∃ w, w ∈ e₁ ∧ w ∈ e₂) (m13 : ∃ w, w ∈ e₁ ∧ w ∈ e₃)
    (m23 : ∃ w, w ∈ e₂ ∧ w ∈ e₃) :
    ∃ w : W, w ∈ e₁ ∧ w ∈ e₂ ∧ w ∈ e₃ := by
  obtain ⟨a, ha1, ha2⟩ := m12
  obtain ⟨b, hb1, hb3⟩ := m13
  obtain ⟨c, hc2, hc3⟩ := m23
  by_cases hab : a = b
  · exact ⟨a, ha1, ha2, hab ▸ hb3⟩
  · exfalso
    have he1 : e₁ = s(a, b) := (Sym2.mem_and_mem_iff hab).mp ⟨ha1, hb1⟩
    have hca : c ≠ a := by
      rintro rfl
      exact h13 (he1.trans ((Sym2.mem_and_mem_iff hab).mp ⟨hc3, hb3⟩).symm)
    have hcb : c ≠ b := by
      rintro rfl
      exact h12 (he1.trans ((Sym2.mem_and_mem_iff hab).mp ⟨ha2, hc2⟩).symm)
    have he2 : e₂ = s(a, c) := (Sym2.mem_and_mem_iff (Ne.symm hca)).mp ⟨ha2, hc2⟩
    have he3 : e₃ = s(b, c) := (Sym2.mem_and_mem_iff (Ne.symm hcb)).mp ⟨hb3, hc3⟩
    refine no_triangle_of_bipartite hbip (a := a) (b := b) (c := c) ?_ ?_ ?_
    · exact (SimpleGraph.mem_edgeSet _).mp (he1 ▸ h1)
    · exact (SimpleGraph.mem_edgeSet _).mp (he3 ▸ h3)
    · exact (SimpleGraph.mem_edgeSet _).mp (he2 ▸ h2)

/-- If `u` has a neighbour in `A`, and every neighbour of `u` in `A` equals `f`, then `f` is in `A`,
and it is the only vertex of `A` adjacent to `u`. -/
theorem mem_and_adj_iff_of_unique {A : Set V} {u f : V} (hu : ∃ a ∈ A, G.Adj u a)
    (hf : ∀ a ∈ A, G.Adj u a → a = f) : f ∈ A ∧ ∀ a ∈ A, (G.Adj u a ↔ a = f) := by
  obtain ⟨a, ha, h⟩ := hu
  obtain rfl := hf a ha h
  exact ⟨ha, fun b hb => ⟨hf b hb, fun hba => hba ▸ h⟩⟩

/-- A vertex that is complete to `X \ {x}` and adjacent to `x` is `X`-complete. -/
theorem VertexComplete.of_diff_singleton {X : Set V} {u x : V} (hc : VertexComplete G u (X \ {x}))
    (hux : G.Adj u x) : VertexComplete G u X := fun w hw =>
  (eq_or_ne w x).elim (fun he => he ▸ hux) fun hne => hc w ⟨hw, hne⟩

/-- Deleting an edge `{u, v}` does not change adjacency from any vertex `c` distinct from `u` and
`v`. -/
theorem deleteEdges_adj_iff_of_ne {u v c w : V} (hcu : c ≠ u) (hcv : c ≠ v) :
    (G.deleteEdges {s(u, v)}).Adj c w ↔ G.Adj c w := by
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨fun hq => hq.1, fun hq => ⟨hq, ?_⟩⟩
  simp only [Set.mem_singleton_iff, Sym2.eq_iff]
  rintro (⟨h1, -⟩ | ⟨h1, -⟩)
  · exact hcu h1
  · exact hcv h1

end PaperLib.PerfectGraph
