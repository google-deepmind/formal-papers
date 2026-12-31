/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import PaperLib.Combinatorics.SimpleGraph.EssentialCycle
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Sets
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Preservation

/-!
# 3-connected finite graphs

This file states a few facts about 3-connected finite graphs, given by
`SimpleGraph.IsVertexConnected`. In a finite graph, sets are counted with `Set.ncard`.

## Main results

* `SimpleGraph.IsVertexConnected.connected_deleteEdges_induce_compl`,
  `SimpleGraph.IsVertexConnected.connected_induce_compl_pair`: deleting fewer than three vertices
  and edges leaves a connected graph
* `SimpleGraph.IsVertexConnected.mem_or_eq_or_eq_of_closed`: a set that can only be left through two
  vertices contains all other vertices
* `SimpleGraph.IsVertexConnected.cover_of_adj`: the case where this set has two vertices
* `SimpleGraph.IsVertexConnected.three_le_ncard_neighborSet`: every vertex has at least three
  neighbours
* `SimpleGraph.IsVertexConnected.exists_adj_ne_ne`, `SimpleGraph.IsVertexConnected.exists_adj`:
  every vertex has a neighbour, also when two given vertices are left out
* `SimpleGraph.IsVertexConnected.nonempty_iso_top_of_natCard_eq_four`,
  `SimpleGraph.IsVertexConnected.nonempty_iso_top_of_injective`: a 3-connected graph with at most
  four vertices is `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- Deleting vertices and edges from a 3-connected finite graph, fewer than three in total, leaves a
connected graph. -/
theorem IsVertexConnected.connected_deleteEdges_induce_compl (h : G.IsVertexConnected 3) {S : Set V}
    {E : Set (Sym2 V)} (hSE : S.encard + E.encard < 3) :
    ((G.deleteEdges E).induce Sᶜ).Connected := by
  have hS := h.induce_compl_of_encard_le S.toFinite (le_self_add.trans hSE.le)
  have hE : (Sym2.map ((↑) : ↥Sᶜ → V) ⁻¹' E).encard ≤ E.encard := by
    rw [← (Sym2.map.injective Subtype.val_injective).encard_image]
    exact Set.encard_le_encard (Set.image_preimage_subset _ _)
  have hadj : (G.deleteEdges E).induce Sᶜ =
      (G.induce Sᶜ).deleteEdges (Sym2.map ((↑) : ↥Sᶜ → V) ⁻¹' E) := by
    ext a b
    simp
  have := hS.nonempty
  rw [hadj]
  exact ⟨isEdgeConnected_iff.mp hS.isEdgeConnected (hE.trans_lt (lt_tsub_iff_left.mpr hSE))⟩

/-- Deleting fewer than three vertices from a 3-connected finite graph leaves a connected graph. -/
private theorem IsVertexConnected.connected_induce_compl (h : G.IsVertexConnected 3) {S : Set V}
    (hS : S.encard < 3) : (G.induce Sᶜ).Connected := by
  simpa using h.connected_deleteEdges_induce_compl (S := S) (E := ∅) (by simpa using hS)

/-- Deleting two vertices from a 3-connected finite graph leaves a connected graph. -/
theorem IsVertexConnected.connected_induce_compl_pair (h : G.IsVertexConnected 3) (a b : V) :
    (G.induce {a, b}ᶜ).Connected :=
  h.connected_induce_compl ((PaperLib.PerfectGraph.encard_pair_le_two a b).trans_lt (by norm_num))

/-- Suppose every edge of a 3-connected finite graph that leaves `C` ends at `p` or `q`, and `C` has
a vertex other than `p` and `q`. Then every vertex other than `p` and `q` lies in `C`. -/
theorem IsVertexConnected.mem_or_eq_or_eq_of_closed (h : G.IsVertexConnected 3) {C : Set V}
    {c p q : V} (hC : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C ∨ y = p ∨ y = q) (hc : c ∈ C) (hcp : c ≠ p)
    (hcq : c ≠ q) (z : V) : z ∈ C ∨ z = p ∨ z = q := by
  by_contra hz
  rw [not_or] at hz
  obtain ⟨w⟩ := (h.connected_induce_compl_pair p q).preconnected ⟨c, not_or.mpr ⟨hcp, hcq⟩⟩
    ⟨z, hz.2⟩
  obtain ⟨d, -, hd, hd'⟩ := w.exists_boundary_dart {x | (x : V) ∈ C} hc hz.1
  exact (hC _ hd _ d.adj).elim hd' d.snd.property

/-- Suppose every neighbour of `x` other than `y` is `p` or `q`, and every neighbour of `y` other
than `x` is `p` or `q`. Then a 3-connected finite graph has no other vertices. -/
theorem IsVertexConnected.cover_of_adj (h : G.IsVertexConnected 3) {x y p q : V} (hxp : x ≠ p)
    (hxq : x ≠ q) (hx : ∀ w, G.Adj x w → w = y ∨ w = p ∨ w = q)
    (hy : ∀ w, G.Adj y w → w = x ∨ w = p ∨ w = q) (z : V) : z = x ∨ z = y ∨ z = p ∨ z = q := by
  refine or_assoc.mp (h.mem_or_eq_or_eq_of_closed (C := {x, y}) ?_ (Or.inl rfl) hxp hxq z)
  rintro v (rfl | rfl) w hvw
  exacts [(hx w hvw).imp_left Or.inr, (hy w hvw).imp_left Or.inl]

/-- Every vertex of a 3-connected finite graph has at least three neighbours. -/
theorem IsVertexConnected.three_le_ncard_neighborSet (h : G.IsVertexConnected 3) (v : V) :
    3 ≤ (G.neighborSet v).ncard := by
  have h3 := h.le_encard_neighborSet v
  rw [← (Set.toFinite _).cast_ncard_eq] at h3
  exact_mod_cast h3

/-- Every vertex of a 3-connected finite graph has a neighbour other than two given vertices. -/
theorem IsVertexConnected.exists_adj_ne_ne (h : G.IsVertexConnected 3) (v x y : V) :
    ∃ w, G.Adj v w ∧ w ≠ x ∧ w ≠ y :=
  PaperLib.PerfectGraph.exists_mem_ne_pair (h.three_le_ncard_neighborSet v) x y

/-- Every vertex of a 3-connected finite graph has a neighbour. -/
theorem IsVertexConnected.exists_adj (h : G.IsVertexConnected 3) (v : V) : ∃ w, G.Adj v w :=
  have ⟨w, hw, _⟩ := h.exists_adj_ne_ne v v v
  ⟨w, hw⟩

omit [Finite V] in
/-- A 3-connected graph with four vertices is `K₄`. -/
theorem IsVertexConnected.nonempty_iso_top_of_natCard_eq_four (h : G.IsVertexConnected 3)
    (hcard : Nat.card V = 4) : Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) := by
  have := Nat.finite_of_card_ne_zero (hcard.trans_ne (by decide))
  have hcomplete : ∀ x z : V, x ≠ z → G.Adj x z := by
    intro x z hxz
    have hadd := Set.ncard_add_ncard_compl ({x} : Set V)
    rw [Set.ncard_singleton, hcard] at hadd
    have hdeg := h.three_le_ncard_neighborSet x
    have heq : G.neighborSet x = {x}ᶜ :=
      Set.eq_of_subset_of_ncard_le (fun q hq => hq.ne') (by omega) (Set.toFinite _)
    rw [← mem_neighborSet, heq]
    exact hxz.symm
  exact ⟨⟨Finite.equivFinOfCardEq hcard, by
    intro x z
    simp only [top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    exact ⟨hcomplete x z, Adj.ne⟩⟩⟩

/-- Suppose the vertices of a 3-connected graph are mapped injectively into a set of the form
`{a, b, c, d}`. Then the graph is `K₄`. -/
theorem IsVertexConnected.nonempty_iso_top_of_injective {W : Type*} (h : G.IsVertexConnected 3)
    {f : V → W} (hf : Function.Injective f) {a b c d : W}
    (hmem : ∀ v, f v = a ∨ f v = b ∨ f v = c ∨ f v = d) :
    Nonempty (G ≃g (⊤ : SimpleGraph (Fin 4))) := by
  refine h.nonempty_iso_top_of_natCard_eq_four (le_antisymm ?_ h.add_one_le_natCard)
  rw [← Set.ncard_univ, ← Set.ncard_image_of_injective _ hf]
  refine (Set.ncard_le_ncard (t := {a, b, c, d}) ?_ (Set.toFinite _)).trans ?_
  · rintro _ ⟨v, -, rfl⟩
    exact hmem v
  · have h₁ := Set.ncard_insert_le a ({b, c, d} : Set W)
    have h₂ := Set.ncard_insert_le b ({c, d} : Set W)
    have h₃ := Set.ncard_insert_le c ({d} : Set W)
    rw [Set.ncard_singleton] at h₃
    omega

end SimpleGraph
