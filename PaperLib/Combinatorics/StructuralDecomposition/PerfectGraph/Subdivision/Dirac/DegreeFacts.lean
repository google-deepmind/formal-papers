/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Dirac.Suppression
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar
import Aesop.Frontend.Tactic
import Aesop.Main
import Cslib.Tactic.Membership

/-!
# Degree facts for Dirac's theorem

Dirac's theorem says that a graph in which all vertices but one have degree at least three contains
a subdivision of `K₄`. Its proof deletes vertices, deletes edges and adds edges. This file records
how degrees change under these operations, and how the existence of a subdivision of `K₄` passes
back to the original graph.

## Main definitions

* `deleteEdge`: `G` with one edge removed

## Main results

* `hasK4Datum_of_induce_compl_singleton`: a subdivision in a vertex-deleted graph lifts
* `hasK4Datum_of_four_clique`: a clique on four vertices is a subdivision of `K₄`

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
* G. A. Dirac, *A property of 4-chromatic graphs and some remarks on critical graphs*, J. London
  Math. Soc. 27 (1952) 85–92, doi:10.1112/jlms/s1-27.1.85
-/

public section

namespace PaperLib.PerfectGraph

variable {U : Type*} [Fintype U] [DecidableEq U]

omit [Fintype U] [DecidableEq U] in
/-- A vertex is not its own neighbour, so it has fewer neighbours than there are vertices. -/
theorem ncard_neighborSet_lt_card [Finite U] (G : SimpleGraph U) (x : U) :
    (G.neighborSet x).ncard < Nat.card U := by
  have hs : G.neighborSet x ⊂ (Set.univ : Set U) := Set.ssubset_iff_exists.mpr
    ⟨Set.subset_univ _, x, Set.mem_univ x, by simp⟩
  have h := Set.ncard_lt_ncard hs (Set.toFinite _)
  rwa [Set.ncard_univ] at h

omit [Fintype U] [DecidableEq U] in
/-- Deleting one vertex lowers the number of vertices by one. -/
theorem card_without [Finite U] (u : U) :
    Nat.card (Without u) = Nat.card U - 1 := by
  have := Fintype.ofFinite U
  classical
  simp only [Nat.card_eq_fintype_card]
  simp [Without, Fintype.card_subtype_compl]

omit [Fintype U] [DecidableEq U] in
/-- A graph with at least three vertices keeps at least two after one vertex is deleted. -/
private theorem two_le_card_without [Finite U] (u : U) (h : 3 ≤ Nat.card U) :
    2 ≤ Nat.card (Without u) := by
  rw [card_without]
  omega

omit [Fintype U] [DecidableEq U] in
/-- The neighbours of `x` after deleting `u` are the neighbours of `x` in `G` other than `u`. -/
private theorem image_val_neighborSet_induce_compl_singleton (G : SimpleGraph U) (u : U)
    (x : Without u) :
    Subtype.val '' (G.induce ({u} : Set U)ᶜ).neighborSet x =
      G.neighborSet (x : U) \ {u} := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, y.property⟩
  · rintro ⟨hz, hzu⟩
    have hzu' : z ≠ u := by simpa using hzu
    exact ⟨⟨z, hzu'⟩, hz, rfl⟩

omit [Fintype U] [DecidableEq U] in
/-- Deleting a neighbour `u` of `x` lowers the degree of `x` by one. -/
theorem ncard_neighborSet_induce_compl_singleton_of_adj (G : SimpleGraph U) (u : U)
    (x : Without u) (hxu : G.Adj x u) :
    ((G.induce ({u} : Set U)ᶜ).neighborSet x).ncard =
      (G.neighborSet (x : U)).ncard - 1 := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
    image_val_neighborSet_induce_compl_singleton]
  exact Set.ncard_sdiff_singleton_of_mem hxu

omit [Fintype U] [DecidableEq U] in
/-- Deleting a vertex `u` not adjacent to `x` keeps the degree of `x`. -/
theorem ncard_neighborSet_induce_compl_singleton_of_not_adj (G : SimpleGraph U) (u : U)
    (x : Without u) (hxu : ¬ G.Adj x u) :
    ((G.induce ({u} : Set U)ᶜ).neighborSet x).ncard =
      (G.neighborSet (x : U)).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
    image_val_neighborSet_induce_compl_singleton]
  have heq : G.neighborSet (x : U) \ {u} = G.neighborSet (x : U) := by
    ext z
    simp [hxu]
  rw [heq]

omit [Fintype U] [DecidableEq U] in
/-- Adding a new edge `ab` raises the degree of `a` by one. -/
theorem ncard_neighborSet_sup_edge_left [Finite U] (G : SimpleGraph U) {a b : U}
    (hab : ¬ G.Adj a b) (hne : a ≠ b) :
    ((G ⊔ SimpleGraph.edge a b).neighborSet a).ncard =
      (G.neighborSet a).ncard + 1 := by
  have := Fintype.ofFinite U
  have hs : (G ⊔ SimpleGraph.edge a b).neighborSet a = insert b (G.neighborSet a) := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj,
      Set.mem_insert_iff]
    aesop
  rw [hs, Set.ncard_insert_of_notMem]
  exact fun h ↦ hab ((G.mem_neighborSet a b).1 h)

omit [DecidableEq U] [Fintype U] in
/-- Adding a new edge `ab` raises the degree of `b` by one. -/
theorem ncard_neighborSet_sup_edge_right [Finite U] (G : SimpleGraph U) {a b : U}
    (hab : ¬ G.Adj a b) (hne : a ≠ b) :
    ((G ⊔ SimpleGraph.edge a b).neighborSet b).ncard =
      (G.neighborSet b).ncard + 1 := by
  classical
  have := Fintype.ofFinite U
  rw [SimpleGraph.edge_comm]
  exact ncard_neighborSet_sup_edge_left G (fun h ↦ hab h.symm) hne.symm

omit [Fintype U] [DecidableEq U] in
/-- Adding the edge `ab` keeps the degree of every vertex other than `a` and `b`. -/
theorem ncard_neighborSet_sup_edge_other (G : SimpleGraph U) {a b x : U}
    (hxa : x ≠ a) (hxb : x ≠ b) :
    ((G ⊔ SimpleGraph.edge a b).neighborSet x).ncard = (G.neighborSet x).ncard := by
  have hs : (G ⊔ SimpleGraph.edge a b).neighborSet x = G.neighborSet x := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    aesop
  rw [hs]

omit [DecidableEq U] [Fintype U] in
/-- If `x` has degree at least three and is not adjacent to `u`, it still has degree at least three
after deleting `u`. -/
theorem three_le_neighborSet_induce_compl_singleton_of_not_adj
    (G : SimpleGraph U) (u : U) (x : Without u) (hxu : ¬ G.Adj x u)
    (hdeg : 3 ≤ (G.neighborSet (x : U)).ncard) :
    3 ≤ ((G.induce ({u} : Set U)ᶜ).neighborSet x).ncard := by
  rw [ncard_neighborSet_induce_compl_singleton_of_not_adj G u x hxu]
  exact hdeg

omit [DecidableEq U] [Fintype U] in
/-- If `x` has degree at least three and is adjacent to `u`, it has degree at least two after
deleting `u`. -/
theorem two_le_neighborSet_induce_compl_singleton_of_adj
    (G : SimpleGraph U) (u : U) (x : Without u) (hxu : G.Adj x u)
    (hdeg : 3 ≤ (G.neighborSet (x : U)).ncard) :
    2 ≤ ((G.induce ({u} : Set U)ᶜ).neighborSet x).ncard := by
  rw [ncard_neighborSet_induce_compl_singleton_of_adj G u x hxu]
  omega

omit [DecidableEq U] [Fintype U] in
/-- If `a` is adjacent to `u` and has degree at least three, then after deleting `u` and adding a
new edge `ab`, the vertex `a` has degree at least three. -/
theorem three_le_neighborSet_sup_edge_left_after_induce [Finite U]
    (G : SimpleGraph U) (u : U) {a b : Without u}
    (hab : ¬ (G.induce ({u} : Set U)ᶜ).Adj a b) (hne : a ≠ b)
    (hau : G.Adj a u) (hdeg : 3 ≤ (G.neighborSet (a : U)).ncard) :
    3 ≤ ((G.induce ({u} : Set U)ᶜ ⊔ SimpleGraph.edge a b).neighborSet a).ncard := by
  classical
  have := Fintype.ofFinite U
  rw [ncard_neighborSet_sup_edge_left _ hab hne,
    ncard_neighborSet_induce_compl_singleton_of_adj G u a hau]
  omega

omit [DecidableEq U] [Fintype U] in
/-- If `b` is adjacent to `u` and has degree at least three, then after deleting `u` and adding a
new edge `ab`, the vertex `b` has degree at least three. -/
theorem three_le_neighborSet_sup_edge_right_after_induce [Finite U]
    (G : SimpleGraph U) (u : U) {a b : Without u}
    (hab : ¬ (G.induce ({u} : Set U)ᶜ).Adj a b) (hne : a ≠ b)
    (hbu : G.Adj b u) (hdeg : 3 ≤ (G.neighborSet (b : U)).ncard) :
    3 ≤ ((G.induce ({u} : Set U)ᶜ ⊔ SimpleGraph.edge a b).neighborSet b).ncard := by
  classical
  have := Fintype.ofFinite U
  rw [ncard_neighborSet_sup_edge_right _ hab hne,
    ncard_neighborSet_induce_compl_singleton_of_adj G u b hbu]
  omega

omit [DecidableEq U] [Fintype U] in
/-- If `x` is not adjacent to `u` and has degree at least three, then after deleting `u` and adding
an edge `ab` not at `x`, the vertex `x` has degree at least three. -/
theorem three_le_neighborSet_sup_edge_other_after_induce [Finite U]
    (G : SimpleGraph U) (u : U) {a b x : Without u}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxu : ¬ G.Adj x u)
    (hdeg : 3 ≤ (G.neighborSet (x : U)).ncard) :
    3 ≤ ((G.induce ({u} : Set U)ᶜ ⊔ SimpleGraph.edge a b).neighborSet x).ncard := by
  classical
  have := Fintype.ofFinite U
  rw [ncard_neighborSet_sup_edge_other (G.induce ({u} : Set U)ᶜ)
      (a := a) (b := b) (x := x) hxa hxb,
    ncard_neighborSet_induce_compl_singleton_of_not_adj G u x hxu]
  exact hdeg

/-- The graph obtained from `G` by deleting the single edge `s(a, b)`. -/
@[expose] def deleteEdge (G : SimpleGraph U) (a b : U) : SimpleGraph U :=
  G.deleteEdges {s(a, b)}

omit [Fintype U] [DecidableEq U] in
/-- Deleting an edge `ab` lowers the degree of `a` by one. -/
theorem ncard_neighborSet_deleteEdge_left (G : SimpleGraph U) {a b : U}
    (hab : G.Adj a b) :
    ((deleteEdge G a b).neighborSet a).ncard = (G.neighborSet a).ncard - 1 := by
  have hs : (deleteEdge G a b).neighborSet a = G.neighborSet a \ {b} := by
    ext z
    simp [deleteEdge, hab.ne]
  rw [hs, Set.ncard_sdiff_singleton_of_mem]
  exact hab

omit [DecidableEq U] [Fintype U] in
/-- Deleting an edge `ab` lowers the degree of `b` by one. -/
private theorem ncard_neighborSet_deleteEdge_right (G : SimpleGraph U) {a b : U}
    (hab : G.Adj a b) :
    ((deleteEdge G a b).neighborSet b).ncard = (G.neighborSet b).ncard - 1 := by
  have hswap : deleteEdge G a b = deleteEdge G b a := by simp [deleteEdge, Sym2.eq_swap]
  rw [hswap]
  exact ncard_neighborSet_deleteEdge_left G hab.symm

omit [Fintype U] [DecidableEq U] in
/-- Deleting the edge `ab` keeps the degree of every vertex other than `a` and `b`. -/
theorem ncard_neighborSet_deleteEdge_other (G : SimpleGraph U) {a b x : U}
    (hxa : x ≠ a) (hxb : x ≠ b) :
    ((deleteEdge G a b).neighborSet x).ncard = (G.neighborSet x).ncard := by
  have hs : (deleteEdge G a b).neighborSet x = G.neighborSet x := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, deleteEdge, SimpleGraph.deleteEdges_adj,
      Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · exact And.left
    · intro hxz
      refine ⟨hxz, ?_⟩
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hxa h1
      · exact hxb h1
  rw [hs]

omit [Fintype U] [DecidableEq U] in
/-- A subdivision of `K₄` in a subgraph is a subdivision of `K₄` in the larger graph. -/
theorem hasK4Datum_mono {G H : SimpleGraph U} (hGH : G ≤ H) (h : HasK4Datum G) :
    HasK4Datum H :=
  hasK4Datum_of_injHom id Function.injective_id (fun _ _ hxy ↦ hGH hxy) h

omit [Fintype U] [DecidableEq U] in
/-- A subdivision of `K₄` in `G` with one vertex deleted is a subdivision of `K₄` in `G`. -/
theorem hasK4Datum_of_induce_compl_singleton {G : SimpleGraph U} {u : U}
    (h : HasK4Datum (G.induce ({u} : Set U)ᶜ)) : HasK4Datum G :=
  hasK4Datum_of_injHom Subtype.val Subtype.val_injective (fun _ _ hxy ↦ hxy) h

omit [Fintype U] [DecidableEq U] in
/-- Let `u` have neighbours `a` and `b`, which are adjacent. A subdivision of `K₄` in the graph
obtained by suppressing `u` gives one in `G`. -/
theorem hasK4Datum_of_suppress_vertex_of_adj {G : SimpleGraph U} {u a b : U}
    (hau : G.Adj a u) (hub : G.Adj u b) (hab : G.Adj a b)
    (h : HasK4Datum (suppressVertexGraph G u a b hau.ne hub.ne.symm)) : HasK4Datum G := by
  apply hasK4Datum_of_injHom Subtype.val Subtype.val_injective _ h
  intro x y hxy
  rcases hxy with hxy | hxy
  · exact hxy
  · rw [SimpleGraph.edge_adj] at hxy
    rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm

/-- The two-vertex track between two vertices of `K₄`. -/
private def topTrack (a b : Fin 4) : List (Fin 4) := [a, b]

/-- The complete graph on `Fin 4` has a `K₄` datum. -/
private theorem hasK4Datum_top : HasK4Datum (⊤ : SimpleGraph (Fin 4)) := by
  refine ⟨id, topTrack, Function.injective_id, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    refine ⟨⟨by simp [topTrack], by simp [topTrack, hab], ?_⟩, by simp [topTrack],
        by simp [topTrack]⟩
    intro i hi
    have hi0 : i = 0 := by simp only [topTrack, List.length_cons, List.length_nil] at hi; omega
    subst i
    simpa [topTrack, SimpleGraph.top_adj] using hab
  · intro a b hab
    simp [topTrack, trackLength]
  · intro a b hab
    simp [topTrack]
  · intro a b a' b' hab hab' hs w hw
    simp [topTrack, trackInterior] at hw
  · intro a b hab w hw
    simp [topTrack, trackInterior] at hw

omit [Fintype U] [DecidableEq U] in
/-- Four pairwise adjacent vertices give a subdivision of `K₄`. -/
theorem hasK4Datum_of_four_clique {G : SimpleGraph U} (kappa : Fin 4 → U)
    (hinj : Function.Injective kappa)
    (hadj : ∀ a b : Fin 4, a ≠ b → G.Adj (kappa a) (kappa b)) : HasK4Datum G :=
  hasK4Datum_of_injHom kappa hinj
    (fun a b h ↦ hadj a b (by simpa [SimpleGraph.top_adj] using h)) hasK4Datum_top

end PaperLib.PerfectGraph
