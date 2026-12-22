module

public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Defs
public import Mathlib.Combinatorics.SimpleGraph.Operations

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Vertex Identification and Deletion-Contraction for Graphical Bell Numbers

This module defines vertex identification (merging two vertices `u` and `v` while removing `v`)
on a `SimpleGraph` and establishes the deletion-contraction bijection and counting laws for the
graphical Stirling numbers $S(G, k)$, graphical Bell number $\mathcal{B}(G)$, and graphical
$2$-Bell number $\mathcal{T}(G)$.

## Main declarations

* `SimpleGraph.mergeVertices`: the graph $G_{|uv}$ on `{x : V // x ≠ v}` obtained by
  identifying `u` and `v`, together with `SimpleGraph.Iso.mergeVerticesSelf`,
  `SimpleGraph.Iso.mergeVerticesComm`, and `SimpleGraph.Iso.mergeVertices`.
* `SimpleGraph.Partition.partitionSplitEquiv`: equivalence
  `G.Partition ≃ (G ⊔ edge u v).Partition ⊕ (G.mergeVertices u v).Partition` when `u ≠ v` and
  `¬ G.Adj u v`.
* `SimpleGraph.colorPartitionCount_eq_sup_edge_add_mergeVertices`,
  `SimpleGraph.graphicalBell_eq_sup_edge_add_mergeVertices`,
  `SimpleGraph.graphicalTwoBell_eq_sup_edge_add_mergeVertices`: additive non-edge laws.
* `SimpleGraph.colorPartitionCount_add_mergeVertices_eq_deleteEdges`,
  `SimpleGraph.colorPartitionCount_eq_deleteEdges_sub_mergeVertices`,
  `SimpleGraph.graphicalBell_eq_deleteEdges_sub_mergeVertices`,
  `SimpleGraph.graphicalTwoBell_eq_deleteEdges_sub_mergeVertices`: edge deletion-contraction laws.
* `SimpleGraph.graphicalBell_sup_edge_lt`, `SimpleGraph.graphicalBell_lt_deleteEdges`: strict
  Bell monotonicity under edge addition and deletion.

## Source correspondence

* `def:sg_gb_merge_vertices`: `SimpleGraph.mergeVertices`, `SimpleGraph.mergeVertices_adj`,
  `SimpleGraph.Iso.mergeVerticesComm`.
* `thm:sg_gb_deletion_contraction`: `SimpleGraph.Partition.partitionSplitEquiv`,
  `SimpleGraph.colorPartitionCount_eq_sup_edge_add_mergeVertices`,
  `SimpleGraph.graphicalBell_eq_sup_edge_add_mergeVertices`,
  `SimpleGraph.graphicalTwoBell_eq_sup_edge_add_mergeVertices`,
  `SimpleGraph.colorPartitionCount_eq_deleteEdges_sub_mergeVertices`,
  `SimpleGraph.graphicalBell_eq_deleteEdges_sub_mergeVertices`,
  `SimpleGraph.graphicalTwoBell_eq_deleteEdges_sub_mergeVertices`,
  `SimpleGraph.graphicalBell_sup_edge_lt`, `SimpleGraph.graphicalBell_lt_deleteEdges`.

## References

* Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, *Lower Bounds and properties
  for the average number of colors in the non-equivalent colorings of a graph*, arXiv:2104.14172
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section MergeVertices

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} {u v : V}

/-- The graph $G_{|uv}$ on `{x : V // x ≠ v}` obtained by identifying `u` and `v` (removing
`v` and merging any edges incident to `v` onto `u`, without loops). -/
@[expose] def mergeVertices (G : SimpleGraph V) (u v : V) : SimpleGraph {x : V // x ≠ v} where
  Adj x y :=
    x ≠ y ∧
      ((x.val = u ∧ (G.Adj u y.val ∨ G.Adj v y.val)) ∨
       (y.val = u ∧ (G.Adj x.val u ∨ G.Adj x.val v)) ∨
       (x.val ≠ u ∧ y.val ≠ u ∧ G.Adj x.val y.val))
  symm.symm x y := by
    rintro ⟨hne, (⟨hx, h⟩ | ⟨hy, h⟩ | ⟨hx, hy, h⟩)⟩
    · exact ⟨hne.symm, Or.inr <| Or.inl ⟨hx, h.imp (fun a ↦ a.symm) (fun a ↦ a.symm)⟩⟩
    · exact ⟨hne.symm, Or.inl ⟨hy, h.imp (fun a ↦ a.symm) (fun a ↦ a.symm)⟩⟩
    · exact ⟨hne.symm, Or.inr <| Or.inr ⟨hy, hx, h.symm⟩⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional adjacency characterization of `SimpleGraph.mergeVertices`. -/
theorem mergeVertices_adj (G : SimpleGraph V) (u v : V) (x y : {x : V // x ≠ v}) :
    (G.mergeVertices u v).Adj x y ↔
      x ≠ y ∧
        ((x.val = u ∧ (G.Adj u y.val ∨ G.Adj v y.val)) ∨
         (y.val = u ∧ (G.Adj x.val u ∨ G.Adj x.val v)) ∨
         (x.val ≠ u ∧ y.val ≠ u ∧ G.Adj x.val y.val)) := Iff.rfl

@[simp, grind =]
theorem mergeVertices_adj_left (huv : u ≠ v) {y : {x : V // x ≠ v}} (hy : y.val ≠ u) :
    (G.mergeVertices u v).Adj ⟨u, huv⟩ y ↔ G.Adj u y.val ∨ G.Adj v y.val := by
  rw [mergeVertices_adj]
  have hne : (⟨u, huv⟩ : {x : V // x ≠ v}) ≠ y := fun h ↦ hy (congrArg Subtype.val h).symm
  exact ⟨fun ⟨_, h⟩ ↦ h.elim And.right
    (fun h' ↦ h'.elim (fun ⟨hyu, _⟩ ↦ False.elim (hy hyu)) fun ⟨huu, _⟩ ↦ False.elim (huu rfl)),
    fun h ↦ ⟨hne, Or.inl ⟨rfl, h⟩⟩⟩

@[simp, grind =]
theorem mergeVertices_adj_right (huv : u ≠ v) {x : {x : V // x ≠ v}} (hx : x.val ≠ u) :
    (G.mergeVertices u v).Adj x ⟨u, huv⟩ ↔ G.Adj x.val u ∨ G.Adj x.val v := by
  rw [adj_comm, mergeVertices_adj_left huv hx, adj_comm G u x.val, adj_comm G v x.val]

@[simp, grind =]
theorem mergeVertices_adj_of_ne {x y : {x : V // x ≠ v}} (hx : x.val ≠ u) (hy : y.val ≠ u) :
    (G.mergeVertices u v).Adj x y ↔ G.Adj x.val y.val := by
  rw [mergeVertices_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨hxu, _⟩ ↦ False.elim (hx hxu))
    (fun h' ↦ h'.elim (fun ⟨hyu, _⟩ ↦ False.elim (hy hyu)) fun ⟨_, _, h⟩ ↦ h),
    fun h ↦ ⟨fun heq ↦ G.loopless.irrefl _ (heq ▸ h), Or.inr <| Or.inr ⟨hx, hy, h⟩⟩⟩

private lemma mergeVertices_adj_of_eq_left {G : SimpleGraph V} {u v : V}
    {x y : {a : V // a ≠ v}} (hxu : x.val = u) (hyu : y.val ≠ u) :
    (G.mergeVertices u v).Adj x y ↔ G.Adj u y.val ∨ G.Adj v y.val := by
  have huv : u ≠ v := hxu ▸ x.property
  rw [show x = ⟨u, huv⟩ from Subtype.ext hxu, mergeVertices_adj_left huv hyu]

private lemma mergeVertices_adj_of_eq_right {G : SimpleGraph V} {u v : V}
    {x y : {a : V // a ≠ v}} (hxu : x.val ≠ u) (hyu : y.val = u) :
    (G.mergeVertices u v).Adj x y ↔ G.Adj x.val u ∨ G.Adj x.val v := by
  have huv : u ≠ v := hyu ▸ y.property
  rw [show y = ⟨u, huv⟩ from Subtype.ext hyu, mergeVertices_adj_right huv hxu]

/-- Identifying `u` with itself equals the pullback along `Subtype.val : {x // x ≠ u} → V`. -/
@[simp]
theorem mergeVertices_self (G : SimpleGraph V) (u : V) :
    G.mergeVertices u u = G.comap Subtype.val := by
  ext x y
  simp [mergeVertices_adj_of_ne x.property y.property]

/-- Canonical graph isomorphism `G_{|uu} ≃g G[{u}ᶜ]`. -/
@[expose] def Iso.mergeVerticesSelf (G : SimpleGraph V) (u : V) :
    G.mergeVertices u u ≃g G.induce ({u}ᶜ : Set V) where
  toFun x := ⟨x.val, x.property⟩
  invFun y := ⟨y.val, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    simp [mergeVertices_self]

/-- Deleting the edge `{u, v}` leaves `G.mergeVertices u v` unchanged. -/
@[simp]
theorem mergeVertices_deleteEdges_singleton (G : SimpleGraph V) (u v : V) :
    (G.deleteEdges {s(u, v)}).mergeVertices u v = G.mergeVertices u v := by
  by_cases huv : u = v
  · rcases huv with rfl
    suffices G.deleteEdges {s(u, u)} = G by rw [this]
    ext a b
    simp only [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff, and_iff_left_iff_imp]
    rintro h (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact h.ne rfl
  · ext x y
    by_cases hxu : x.val = u <;> by_cases hyu : y.val = u
    · have hxy : x = y := Subtype.ext (hxu.trans hyu.symm)
      subst hxy
      simp
    · rw [mergeVertices_adj_of_eq_left hxu hyu, mergeVertices_adj_of_eq_left hxu hyu]
      have hsu : s(u, y.val) ≠ s(u, v) := by
        intro hs
        rcases Sym2.eq_iff.1 hs with ⟨_, hy⟩ | ⟨rfl, hy⟩
        · exact y.property hy
        · exact hyu hy
      have hsv : s(v, y.val) ≠ s(u, v) := by
        intro hs
        rcases Sym2.eq_iff.1 hs with ⟨hvu, _⟩ | ⟨_, hy⟩
        · exact huv hvu.symm
        · exact hyu hy
      simp [deleteEdges_adj, hsu, hsv]
    · rw [mergeVertices_adj_of_eq_right hxu hyu, mergeVertices_adj_of_eq_right hxu hyu]
      have hsu : s(x.val, u) ≠ s(u, v) := by
        intro hs
        rcases Sym2.eq_iff.1 hs with ⟨_, huv'⟩ | ⟨hxv, _⟩
        · exact huv huv'
        · exact x.property hxv
      have hsv : s(x.val, v) ≠ s(u, v) := by
        intro hs
        rcases Sym2.eq_iff.1 hs with ⟨hxu', _⟩ | ⟨hxv, hvu⟩
        · exact hxu hxu'
        · exact huv hvu.symm
      simp [deleteEdges_adj, hsu, hsv]
    · rw [mergeVertices_adj_of_ne hxu hyu, mergeVertices_adj_of_ne hxu hyu, deleteEdges_adj]
      have hs : s(x.val, y.val) ≠ s(u, v) := by
        intro h
        rcases Sym2.eq_iff.1 h with ⟨hx, _⟩ | ⟨_, hy⟩
        · exact hxu hx
        · exact hyu hy
      simp [hs]

/-- Adding the single edge `edge u v` leaves `G.mergeVertices u v` unchanged. -/
@[simp]
theorem mergeVertices_sup_edge (G : SimpleGraph V) (u v : V) :
    (G ⊔ edge u v).mergeVertices u v = G.mergeVertices u v := by
  by_cases huv : u = v
  · rcases huv with rfl
    suffices G ⊔ edge u u = G by rw [this]
    ext a b
    simp only [sup_adj, edge_adj, or_iff_left_iff_imp]
    rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩ <;> exact False.elim (hne rfl)
  · ext x y
    by_cases hxu : x.val = u <;> by_cases hyu : y.val = u
    · have hxy : x = y := Subtype.ext (hxu.trans hyu.symm)
      subst hxy
      simp
    · rw [mergeVertices_adj_of_eq_left hxu hyu, mergeVertices_adj_of_eq_left hxu hyu]
      have hne1 : ¬ (edge u v).Adj u y.val := by
        simp only [edge_adj, not_and]
        rintro (⟨_, hy⟩ | ⟨huv', hy⟩) _
        · exact y.property hy
        · exact hyu hy
      have hne2 : ¬ (edge u v).Adj v y.val := by
        simp only [edge_adj, not_and]
        rintro (⟨hvu, _⟩ | ⟨_, hy⟩) _
        · exact huv hvu.symm
        · exact hyu hy
      simp [sup_adj, hne1, hne2]
    · rw [mergeVertices_adj_of_eq_right hxu hyu, mergeVertices_adj_of_eq_right hxu hyu]
      have hne1 : ¬ (edge u v).Adj x.val u := by
        simp only [edge_adj, not_and]
        rintro (⟨_, huv'⟩ | ⟨hxv, _⟩) _
        · exact huv huv'
        · exact x.property hxv
      have hne2 : ¬ (edge u v).Adj x.val v := by
        simp only [edge_adj, not_and]
        rintro (⟨hxu', _⟩ | ⟨hxv, hvu⟩) _
        · exact hxu hxu'
        · exact huv hvu.symm
      simp [sup_adj, hne1, hne2]
    · rw [mergeVertices_adj_of_ne hxu hyu, mergeVertices_adj_of_ne hxu hyu]
      have hne : ¬ (edge u v).Adj x.val y.val := by
        simp only [edge_adj, not_and]
        rintro (⟨hx, _⟩ | ⟨hx, _⟩) _
        · exact hxu hx
        · exact x.property hx
      simp [sup_adj, hne]

/-- Restoring an edge `{u, v}` after deleting it recovers `G`. -/
theorem deleteEdges_sup_edge_of_adj {G : SimpleGraph V} (hadj : G.Adj u v) :
    G.deleteEdges {s(u, v)} ⊔ edge u v = G := by
  ext x y
  simp only [sup_adj, deleteEdges_adj, Set.mem_singleton_iff, edge_adj]
  constructor
  · rintro (⟨h, _⟩ | ⟨hpair, _⟩)
    · exact h
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
  · intro h
    by_cases hs : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hadj.ne⟩
      · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hadj.ne.symm⟩
    · exact Or.inl ⟨h, hs⟩

/-- Symmetry of vertex identification up to graph isomorphism (`G_{|uv} ≃g G_{|vu}`). -/
@[expose] noncomputable def Iso.mergeVerticesComm (G : SimpleGraph V) (huv : u ≠ v) :
    G.mergeVertices u v ≃g G.mergeVertices v u where
  toFun x := @dite _ (x.val = u) (Classical.propDecidable _)
    (fun _ ↦ ⟨v, huv.symm⟩) (fun hx ↦ ⟨x.val, hx⟩)
  invFun y := @dite _ (y.val = v) (Classical.propDecidable _)
    (fun _ ↦ ⟨u, huv⟩) (fun hy ↦ ⟨y.val, hy⟩)
  left_inv x := by
    dsimp only
    by_cases hx : x.val = u
    · rw [dite_eq_left hx, dite_eq_left rfl]
      exact Subtype.ext hx.symm
    · rw [dite_eq_right hx, dite_eq_right x.property]
  right_inv y := by
    dsimp only
    by_cases hy : y.val = v
    · rw [dite_eq_left hy, dite_eq_left rfl]
      exact Subtype.ext hy.symm
    · rw [dite_eq_right hy, dite_eq_right y.property]
  map_rel_iff' {x y} := by
    by_cases hx : x.val = u <;> by_cases hy : y.val = u
    · have hxy : x = y := Subtype.ext (hx.trans hy.symm)
      subst hxy
      simp
    · simp only [Equiv.coe_fn_mk, dite_eq_left hx, dite_eq_right hy]
      rw [mergeVertices_adj_left huv.symm (y.property), mergeVertices_adj_of_eq_left hx hy, or_comm]
    · simp only [Equiv.coe_fn_mk, dite_eq_right hx, dite_eq_left hy]
      rw [mergeVertices_adj_right huv.symm x.property, mergeVertices_adj_of_eq_right hx hy, or_comm]
    · simp only [Equiv.coe_fn_mk, dite_eq_right hx, dite_eq_right hy]
      rw [mergeVertices_adj_of_ne (u := v) (v := u) x.property y.property,
        mergeVertices_adj_of_ne hx hy]

/-- Transport of vertex identification along a graph isomorphism `e : G ≃g G'`. -/
@[expose] def Iso.mergeVertices (e : G ≃g G') (u v : V) :
    G.mergeVertices u v ≃g G'.mergeVertices (e u) (e v) where
  toFun x := ⟨e x.val, fun h ↦
    x.property ((e.symm_apply_apply x.val).symm.trans
      ((congrArg e.symm h).trans (e.symm_apply_apply v)))⟩
  invFun y := ⟨e.symm y.val, fun h ↦
    y.property ((e.apply_symm_apply y.val).symm.trans (congrArg e h))⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' {x y} := by
    by_cases hxu : x.val = u <;> by_cases hyu : y.val = u
    · have hxy : x = y := Subtype.ext (hxu.trans hyu.symm)
      subst hxy
      simp
    · have hx' : e x.val = e u := congrArg e hxu
      have hy' : e y.val ≠ e u := fun h ↦ hyu (e.injective h)
      rw [mergeVertices_adj_of_eq_left hx' hy', mergeVertices_adj_of_eq_left hxu hyu]
      simp [e.map_adj_iff]
    · have hy' : e y.val = e u := congrArg e hyu
      have hx' : e x.val ≠ e u := fun h ↦ hxu (e.injective h)
      rw [mergeVertices_adj_of_eq_right hx' hy', mergeVertices_adj_of_eq_right hxu hyu]
      simp [e.map_adj_iff]
    · have hx' : e x.val ≠ e u := fun h ↦ hxu (e.injective h)
      have hy' : e y.val ≠ e u := fun h ↦ hyu (e.injective h)
      rw [mergeVertices_adj_of_ne hx' hy', mergeVertices_adj_of_ne hxu hyu]
      simp [e.map_adj_iff]

end MergeVertices

namespace Partition

section SplitEquiv

variable {V : Type*} (G : SimpleGraph V) {u v : V}

private def mergeOfSameBlock {u v : V} (G : SimpleGraph V) (huv : u ≠ v)
    (P : G.Partition) (hsame : P.partOfVertex u = P.partOfVertex v) :
    (G.mergeVertices u v).Partition where
  parts := (fun s : Set V ↦ {x : {x : V // x ≠ v} | x.val ∈ s}) '' P.parts
  isPartition := by
    refine ⟨fun h0 ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨s, hs, hemp⟩ := h0
      dsimp only at hemp
      by_cases hsc : s = P.partOfVertex v
      · have hu : u ∈ s := hsc ▸ hsame ▸ P.mem_partOfVertex u
        have hmem : (⟨u, huv⟩ : {x : V // x ≠ v}) ∈ {x : {x : V // x ≠ v} | x.val ∈ s} := hu
        rw [hemp] at hmem
        exact hmem
      · have hne : s.Nonempty := Set.ne_empty_iff_nonempty.1 fun h ↦ P.isPartition.1 (h ▸ hs)
        obtain ⟨y, hy⟩ := hne
        have hyv : y ≠ v := fun h ↦ hsc (P.partOfVertex_eq_of_mem hs (h ▸ hy)).symm
        have hmem : (⟨y, hyv⟩ : {x : V // x ≠ v}) ∈ {x : {x : V // x ≠ v} | x.val ∈ s} := hy
        rw [hemp] at hmem
        exact hmem
    · refine ⟨{y : {x : V // x ≠ v} | y.val ∈ P.partOfVertex x.val},
        ⟨⟨P.partOfVertex x.val, P.partOfVertex_mem x.val, rfl⟩, P.mem_partOfVertex x.val⟩, ?_⟩
      rintro _ ⟨⟨s, hs, rfl⟩, hx⟩
      rw [P.partOfVertex_eq_of_mem hs hx]
  independent := by
    rintro _ ⟨s, hs, rfl⟩ x hx y hy hne hadj
    change x.val ∈ s at hx
    change y.val ∈ s at hy
    by_cases hxu : x.val = u <;> by_cases hyu : y.val = u
    · exact hne (Subtype.ext (hxu.trans hyu.symm))
    · have hxs : x = ⟨u, huv⟩ := Subtype.ext hxu
      rw [hxs, mergeVertices_adj_left huv hyu] at hadj
      have hsc : s = P.partOfVertex v := by
        rw [← hsame, P.partOfVertex_eq_of_mem hs (hxu ▸ hx)]
      have hvs : v ∈ s := hsc ▸ P.mem_partOfVertex v
      rcases hadj with hu_adj | hv_adj
      · exact P.independent s hs (hxu ▸ hx) hy (fun h ↦ hyu h.symm) hu_adj
      · exact P.independent s hs hvs hy y.property.symm hv_adj
    · have hys : y = ⟨u, huv⟩ := Subtype.ext hyu
      rw [hys, mergeVertices_adj_right huv hxu] at hadj
      have hsc : s = P.partOfVertex v := by
        rw [← hsame, P.partOfVertex_eq_of_mem hs (hyu ▸ hy)]
      have hvs : v ∈ s := hsc ▸ P.mem_partOfVertex v
      rcases hadj with hu_adj | hv_adj
      · exact P.independent s hs hx (hyu ▸ hy) hxu hu_adj
      · exact P.independent s hs hx hvs x.property hv_adj
    · rw [mergeVertices_adj_of_ne hxu hyu] at hadj
      exact P.independent s hs hx hy (fun h ↦ hne (Subtype.ext h)) hadj

private theorem card_parts_mergeOfSameBlock {u v : V} (G : SimpleGraph V) (huv : u ≠ v)
    (P : G.Partition) (hsame : P.partOfVertex u = P.partOfVertex v) :
    Nat.card (mergeOfSameBlock G huv P hsame).parts = Nat.card P.parts := by
  refine Nat.card_congr
    ⟨fun t ↦ ⟨t.property.choose, t.property.choose_spec.1⟩,
     fun s ↦ ⟨{x : {x : V // x ≠ v} | x.val ∈ s.val}, ⟨s.val, s.property, rfl⟩⟩,
     fun t ↦ Subtype.ext t.property.choose_spec.2,
     fun s ↦ Subtype.ext ?_⟩
  dsimp only
  set t₀ := ({x : {x : V // x ≠ v} | x.val ∈ s.val} : Set {x : V // x ≠ v})
  have ht_spec : ∃ u ∈ P.parts, {x : {x : V // x ≠ v} | x.val ∈ u} = t₀ := ⟨s.val, s.property, rfl⟩
  have hc_mem : ht_spec.choose ∈ P.parts := ht_spec.choose_spec.1
  have hc_eq : {x : {x : V // x ≠ v} | x.val ∈ ht_spec.choose} = t₀ := ht_spec.choose_spec.2
  by_cases hsc : ht_spec.choose = P.partOfVertex v
  · have hu : u ∈ ht_spec.choose := hsc ▸ hsame ▸ P.mem_partOfVertex u
    have hu_t₀ : (⟨u, huv⟩ : {x : V // x ≠ v}) ∈ t₀ := hc_eq ▸ hu
    change u ∈ s.val at hu_t₀
    by_contra hne
    exact Set.disjoint_left.1 (P.isPartition.pairwiseDisjoint hc_mem s.property hne) hu hu_t₀
  · have hne_set : ht_spec.choose.Nonempty :=
      Set.ne_empty_iff_nonempty.1 fun h ↦ P.isPartition.1 (h ▸ hc_mem)
    obtain ⟨y, hy⟩ := hne_set
    have hyv : y ≠ v := fun h ↦ hsc (P.partOfVertex_eq_of_mem hc_mem (h ▸ hy)).symm
    have hy_t₀ : (⟨y, hyv⟩ : {x : V // x ≠ v}) ∈ t₀ := hc_eq ▸ hy
    change y ∈ s.val at hy_t₀
    by_contra hne
    exact Set.disjoint_left.1 (P.isPartition.pairwiseDisjoint hc_mem s.property hne) hy hy_t₀

private def liftPart {V : Type*} (u v : V) (huv : u ≠ v) (t : Set {x : V // x ≠ v}) : Set V :=
  {x : V | (∃ y ∈ t, y.val = x) ∨ (x = v ∧ (⟨u, huv⟩ : {a : V // a ≠ v}) ∈ t)}

private lemma mem_liftPart_val {V : Type*} {u v : V} (huv : u ≠ v) (t : Set {x : V // x ≠ v})
    (x : {a : V // a ≠ v}) : x.val ∈ liftPart u v huv t ↔ x ∈ t := by
  refine ⟨?_, fun hx ↦ Or.inl ⟨x, hx, rfl⟩⟩
  rintro (⟨y, hy, hyx⟩ | ⟨hxv, _⟩)
  · exact (Subtype.ext hyx) ▸ hy
  · exact False.elim (x.property hxv)

private lemma v_mem_liftPart {V : Type*} {u v : V} (huv : u ≠ v) (t : Set {x : V // x ≠ v}) :
    v ∈ liftPart u v huv t ↔ (⟨u, huv⟩ : {a : V // a ≠ v}) ∈ t :=
  ⟨fun h ↦ h.elim (fun ⟨y, _, hy⟩ ↦ False.elim (y.property hy)) And.right,
   fun hu ↦ Or.inr ⟨rfl, hu⟩⟩

private lemma preimage_liftPart {V : Type*} {u v : V} (huv : u ≠ v) (t : Set {x : V // x ≠ v}) :
    {x : {a : V // a ≠ v} | x.val ∈ liftPart u v huv t} = t :=
  Set.ext fun x ↦ mem_liftPart_val huv t x

private def liftFromMerge {u v : V} (G : SimpleGraph V) (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (Q : (G.mergeVertices u v).Partition) : G.Partition where
  parts := liftPart u v huv '' Q.parts
  isPartition := by
    refine ⟨fun h0 ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨t, ht, hemp⟩ := h0
      have hne : t.Nonempty := Set.ne_empty_iff_nonempty.1 fun h ↦ Q.isPartition.1 (h ▸ ht)
      obtain ⟨y, hy⟩ := hne
      have hy_mem : y.val ∈ liftPart u v huv t := Or.inl ⟨y, hy, rfl⟩
      rw [hemp] at hy_mem
      exact hy_mem
    · by_cases hxv : x = v
      · let t₀ := Q.partOfVertex ⟨u, huv⟩
        refine ⟨liftPart u v huv t₀,
          ⟨⟨t₀, Q.partOfVertex_mem ⟨u, huv⟩, rfl⟩, ?_⟩, ?_⟩
        · rw [hxv]
          exact (v_mem_liftPart huv t₀).2 (Q.mem_partOfVertex ⟨u, huv⟩)
        · rintro _ ⟨⟨t, ht, rfl⟩, hx_mem⟩
          rw [hxv, v_mem_liftPart] at hx_mem
          exact congrArg (liftPart u v huv) (Q.partOfVertex_eq_of_mem ht hx_mem).symm
      · let t₀ := Q.partOfVertex ⟨x, hxv⟩
        refine ⟨liftPart u v huv t₀,
          ⟨⟨t₀, Q.partOfVertex_mem ⟨x, hxv⟩, rfl⟩,
            (mem_liftPart_val huv t₀ ⟨x, hxv⟩).2 (Q.mem_partOfVertex ⟨x, hxv⟩)⟩, ?_⟩
        rintro _ ⟨⟨t, ht, rfl⟩, hx_mem⟩
        rw [show x = (⟨x, hxv⟩ : {a : V // a ≠ v}).val from rfl, mem_liftPart_val] at hx_mem
        exact congrArg (liftPart u v huv) (Q.partOfVertex_eq_of_mem ht hx_mem).symm
  independent := by
    rintro _ ⟨t, ht, rfl⟩ x hx y hy hne hadj
    by_cases hxv : x = v <;> by_cases hyv : y = v
    · exact hne (hxv.trans hyv.symm)
    · rw [hxv, v_mem_liftPart] at hx
      rw [show y = (⟨y, hyv⟩ : {a : V // a ≠ v}).val from rfl, mem_liftPart_val] at hy
      by_cases hyu : y = u
      · exact hnadj (by rw [← hyu, ← hxv]; exact hadj.symm)
      · exact Q.independent t ht hx hy
          (fun h ↦ hyu (congrArg Subtype.val h).symm)
          ((mergeVertices_adj_left huv hyu).2 (Or.inr (hxv ▸ hadj)))
    · rw [show x = (⟨x, hxv⟩ : {a : V // a ≠ v}).val from rfl, mem_liftPart_val] at hx
      rw [hyv, v_mem_liftPart] at hy
      by_cases hxu : x = u
      · exact hnadj (by rw [← hxu, ← hyv]; exact hadj)
      · exact Q.independent t ht hx hy
          (fun h ↦ hxu (congrArg Subtype.val h))
          ((mergeVertices_adj_right huv hxu).2 (Or.inr (hyv ▸ hadj)))
    · let x' : {a : V // a ≠ v} := ⟨x, hxv⟩
      let y' : {a : V // a ≠ v} := ⟨y, hyv⟩
      rw [show x = x'.val from rfl, mem_liftPart_val] at hx
      rw [show y = y'.val from rfl, mem_liftPart_val] at hy
      have hne' : x' ≠ y' := fun h ↦ hne (congrArg Subtype.val h)
      by_cases hxu : x = u <;> by_cases hyu : y = u
      · exact hne (hxu.trans hyu.symm)
      · exact Q.independent t ht hx hy hne'
          ((mergeVertices_adj_of_eq_left hxu hyu).2 (Or.inl (hxu ▸ hadj)))
      · exact Q.independent t ht hx hy hne'
          ((mergeVertices_adj_of_eq_right hxu hyu).2 (Or.inl (hyu ▸ hadj)))
      · exact Q.independent t ht hx hy hne' ((mergeVertices_adj_of_ne hxu hyu).2 hadj)

private theorem liftFromMerge_partOfVertex_eq {u v : V} (G : SimpleGraph V) (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v) (Q : (G.mergeVertices u v).Partition) :
    (liftFromMerge G huv hnadj Q).partOfVertex u =
      (liftFromMerge G huv hnadj Q).partOfVertex v := by
  let t₀ := Q.partOfVertex ⟨u, huv⟩
  have hb_mem : liftPart u v huv t₀ ∈ (liftFromMerge G huv hnadj Q).parts :=
    ⟨t₀, Q.partOfVertex_mem ⟨u, huv⟩, rfl⟩
  have hbu : u ∈ liftPart u v huv t₀ :=
    (mem_liftPart_val huv t₀ ⟨u, huv⟩).2 (Q.mem_partOfVertex ⟨u, huv⟩)
  have hbv : v ∈ liftPart u v huv t₀ :=
    (v_mem_liftPart huv t₀).2 (Q.mem_partOfVertex ⟨u, huv⟩)
  rw [partOfVertex_eq_of_mem hb_mem hbu, partOfVertex_eq_of_mem hb_mem hbv]

private theorem card_parts_liftFromMerge {u v : V} (G : SimpleGraph V) (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v) (Q : (G.mergeVertices u v).Partition) :
    Nat.card (liftFromMerge G huv hnadj Q).parts = Nat.card Q.parts := by
  refine Nat.card_congr
    ⟨fun b ↦ ⟨b.property.choose, b.property.choose_spec.1⟩,
     fun t ↦ ⟨liftPart u v huv t.val, ⟨t.val, t.property, rfl⟩⟩,
     fun b ↦ Subtype.ext b.property.choose_spec.2,
     fun t ↦ Subtype.ext ?_⟩
  dsimp only
  have ht_spec : ∃ t' ∈ Q.parts, liftPart u v huv t' = liftPart u v huv t.val :=
    ⟨t.val, t.property, rfl⟩
  have hsub : {x : {a : V // a ≠ v} | x.val ∈ liftPart u v huv ht_spec.choose} =
      {x : {a : V // a ≠ v} | x.val ∈ liftPart u v huv t.val} :=
    congrArg (fun s : Set V ↦ {x : {a : V // a ≠ v} | x.val ∈ s}) ht_spec.choose_spec.2
  rwa [preimage_liftPart, preimage_liftPart] at hsub

/-- Deletion-contraction bijection on graph partitions: when `u ≠ v` and `¬ G.Adj u v`,
partitions of `G` decompose into partitions of `G ⊔ edge u v` (separating `u` and `v`) and
partitions of `G.mergeVertices u v` (identifying `u` and `v`). -/
noncomputable def partitionSplitEquiv {u v : V} (G : SimpleGraph V) (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v) :
    G.Partition ≃ (G ⊔ edge u v).Partition ⊕ (G.mergeVertices u v).Partition where
  toFun P :=
    @dite _ (P.partOfVertex u = P.partOfVertex v) (Classical.propDecidable _)
      (fun h ↦ Sum.inr (mergeOfSameBlock G huv P h))
      (fun h ↦ Sum.inl
        { parts := P.parts
          isPartition := P.isPartition
          independent := by
            intro s hs x hx y hy hxy hadj
            rcases (sup_adj ..).1 hadj with hG | hedge
            · exact P.independent s hs hx hy hxy hG
            · rw [edge_adj] at hedge
              rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact h ((partOfVertex_eq_of_mem hs hx).trans
                  (partOfVertex_eq_of_mem hs hy).symm)
              · exact h ((partOfVertex_eq_of_mem hs hy).trans
                  (partOfVertex_eq_of_mem hs hx).symm) })
  invFun := Sum.elim
    (fun P ↦ ofLe le_sup_left P)
    (fun Q ↦ liftFromMerge G huv hnadj Q)
  left_inv P := by
    classical
    dsimp only
    split_ifs with h
    · apply ext
      dsimp only [liftFromMerge, mergeOfSameBlock]
      have hblock : ∀ s ∈ P.parts,
          liftPart u v huv {x : {a : V // a ≠ v} | x.val ∈ s} = s := fun s hs ↦ by
        ext x
        simp only [liftPart, Set.mem_ofPred_eq, Subtype.exists]
        constructor
        · rintro (⟨y, _, hys, rfl⟩ | ⟨hxv, hu⟩)
          · exact hys
          · rw [hxv, ← (h.symm.trans (partOfVertex_eq_of_mem hs hu))]
            exact P.mem_partOfVertex v
        · intro hx
          by_cases hxv : x = v
          · refine Or.inr ⟨hxv, ?_⟩
            rw [← (h.trans (partOfVertex_eq_of_mem hs (hxv ▸ hx)))]
            exact P.mem_partOfVertex u
          · exact Or.inl ⟨x, hxv, hx, rfl⟩
      ext b
      constructor
      · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        rwa [hblock s hs]
      · intro hb
        exact ⟨{x : {a : V // a ≠ v} | x.val ∈ b}, ⟨b, hb, rfl⟩, hblock b hb⟩
    · exact ext rfl
  right_inv x := by
    classical
    rcases x with P | Q
    · have hne : (ofLe le_sup_left P).partOfVertex u ≠ (ofLe le_sup_left P).partOfVertex v := by
        intro h
        have hadj : (G ⊔ edge u v).Adj u v :=
          (sup_adj ..).2 (Or.inr ((edge_adj ..).2 ⟨Or.inl ⟨rfl, rfl⟩, huv⟩))
        have hu_mem : u ∈ P.partOfVertex v := by
          have : u ∈ (ofLe le_sup_left P).partOfVertex v :=
            h ▸ (ofLe le_sup_left P).mem_partOfVertex u
          have heq : (ofLe le_sup_left P).partOfVertex v = P.partOfVertex v :=
            partOfVertex_eq_of_mem (P.partOfVertex_mem v)
              ((ofLe le_sup_left P).mem_partOfVertex v)
          exact heq ▸ this
        exact P.independent _ (P.partOfVertex_mem v) hu_mem (P.mem_partOfVertex v) huv hadj
      dsimp only
      split_ifs with h'
      · exact False.elim (hne h')
      · exact congrArg Sum.inl (ext rfl)
    · have hsame := liftFromMerge_partOfVertex_eq G huv hnadj Q
      dsimp only
      split_ifs with h'
      · refine congrArg Sum.inr (ext ?_)
        dsimp only [mergeOfSameBlock, liftFromMerge]
        ext t
        simp only [Set.mem_image]
        constructor
        · rintro ⟨_, ⟨t', ht', rfl⟩, rfl⟩
          rwa [preimage_liftPart]
        · intro ht
          exact ⟨liftPart u v huv t, ⟨t, ht, rfl⟩, preimage_liftPart huv t⟩
      · exact False.elim (h' hsame)

/-- `partitionSplitEquiv` preserves the number of parts of every partition. -/
theorem card_parts_partitionSplitEquiv {u v : V} (G : SimpleGraph V) (huv : u ≠ v)
    (hnadj : ¬ G.Adj u v) (P : G.Partition) :
    Sum.elim (fun P' ↦ Nat.card P'.parts) (fun Q ↦ Nat.card Q.parts)
      (partitionSplitEquiv G huv hnadj P) = Nat.card P.parts := by
  classical
  dsimp only [partitionSplitEquiv, Equiv.coe_fn_mk]
  split_ifs with h
  · exact card_parts_mergeOfSameBlock G huv P h
  · rfl

end SplitEquiv

end Partition

section DeletionContraction

variable {V : Type*} (G : SimpleGraph V) {u v : V}

/-- Non-edge deletion-contraction recurrence for $S(G, k)$:
for `u ≠ v` and `¬ G.Adj u v`, $S(G, k) = S(G + uv, k) + S(G_{|uv}, k)$. -/
theorem colorPartitionCount_eq_sup_edge_add_mergeVertices [Finite V]
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) (k : ℕ) :
    G.colorPartitionCount k =
      (G ⊔ edge u v).colorPartitionCount k + (G.mergeVertices u v).colorPartitionCount k := by
  classical
  let e := Partition.partitionSplitEquiv G huv hnadj
  have hcard := fun P ↦ Partition.card_parts_partitionSplitEquiv G huv hnadj P
  let invMap :
      {P' : (G ⊔ edge u v).Partition // Nat.card P'.parts = k} ⊕
        {Q : (G.mergeVertices u v).Partition // Nat.card Q.parts = k} →
      {P : G.Partition // Nat.card P.parts = k} :=
    Sum.elim
      (fun P' ↦ ⟨e.symm (Sum.inl P'.val), by
        have hc := hcard (e.symm (Sum.inl P'.val))
        rw [e.apply_symm_apply] at hc
        exact hc.symm.trans P'.property⟩)
      (fun Q ↦ ⟨e.symm (Sum.inr Q.val), by
        have hc := hcard (e.symm (Sum.inr Q.val))
        rw [e.apply_symm_apply] at hc
        exact hc.symm.trans Q.property⟩)
  have hbij : Function.Bijective invMap := by
    constructor
    · rintro (⟨P₁, _⟩ | ⟨Q₁, _⟩) (⟨P₂, _⟩ | ⟨Q₂, _⟩) h
      · have h' : (Sum.inl P₁ : (G ⊔ edge u v).Partition ⊕ (G.mergeVertices u v).Partition) =
            Sum.inl P₂ := e.symm.injective (Subtype.mk.inj h)
        exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h'))
      · exfalso
        have h' := e.symm.injective (Subtype.mk.inj h)
        cases h'
      · exfalso
        have h' := e.symm.injective (Subtype.mk.inj h)
        cases h'
      · have h' : (Sum.inr Q₁ : (G ⊔ edge u v).Partition ⊕ (G.mergeVertices u v).Partition) =
            Sum.inr Q₂ := e.symm.injective (Subtype.mk.inj h)
        exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h'))
    · rintro ⟨P, hP⟩
      have hc := hcard P
      rcases hx : e P with P' | Q
      · rw [hx] at hc
        refine ⟨Sum.inl ⟨P', hc.trans hP⟩, Subtype.ext ?_⟩
        exact e.symm_apply_eq.2 hx.symm
      · rw [hx] at hc
        refine ⟨Sum.inr ⟨Q, hc.trans hP⟩, Subtype.ext ?_⟩
        exact e.symm_apply_eq.2 hx.symm
  have hsumeq := (Equiv.ofBijective invMap hbij).symm
  have : Fintype {P : G.Partition // Nat.card P.parts = k} := Fintype.ofFinite _
  have : Fintype {P : (G ⊔ edge u v).Partition // Nat.card P.parts = k} := Fintype.ofFinite _
  have : Fintype {Q : (G.mergeVertices u v).Partition // Nat.card Q.parts = k} :=
    Fintype.ofFinite _
  rw [colorPartitionCount_def, colorPartitionCount_def, colorPartitionCount_def,
    Nat.card_congr hsumeq, Nat.card_eq_fintype_card, Fintype.card_sum,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

/-- Non-edge deletion-contraction recurrence for $\mathcal{B}(G)$:
for `u ≠ v` and `¬ G.Adj u v`, $\mathcal{B}(G) = \mathcal{B}(G + uv) + \mathcal{B}(G_{|uv})$. -/
theorem graphicalBell_eq_sup_edge_add_mergeVertices [Finite V]
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.graphicalBell = (G ⊔ edge u v).graphicalBell + (G.mergeVertices u v).graphicalBell := by
  classical
  have : Fintype G.Partition := Fintype.ofFinite _
  have : Fintype (G ⊔ edge u v).Partition := Fintype.ofFinite _
  have : Fintype (G.mergeVertices u v).Partition := Fintype.ofFinite _
  rw [graphicalBell_def, graphicalBell_def, graphicalBell_def,
    Nat.card_congr (Partition.partitionSplitEquiv G huv hnadj),
    Nat.card_eq_fintype_card, Fintype.card_sum, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]

/-- Non-edge deletion-contraction recurrence for $\mathcal{T}(G)$:
for `u ≠ v` and `¬ G.Adj u v`, $\mathcal{T}(G) = \mathcal{T}(G + uv) + \mathcal{T}(G_{|uv})$. -/
theorem graphicalTwoBell_eq_sup_edge_add_mergeVertices [Finite V]
    (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.graphicalTwoBell =
      (G ⊔ edge u v).graphicalTwoBell + (G.mergeVertices u v).graphicalTwoBell := by
  classical
  have : Fintype G.Partition := Fintype.ofFinite _
  have : Fintype (G ⊔ edge u v).Partition := Fintype.ofFinite _
  have : Fintype (G.mergeVertices u v).Partition := Fintype.ofFinite _
  let e := Partition.partitionSplitEquiv G huv hnadj
  rw [graphicalTwoBell_def, graphicalTwoBell_def, graphicalTwoBell_def,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  calc
    ∑ P : G.Partition, Nat.card P.parts
        = ∑ P : G.Partition,
            Sum.elim (fun P' : (G ⊔ edge u v).Partition ↦ Nat.card P'.parts)
              (fun Q : (G.mergeVertices u v).Partition ↦ Nat.card Q.parts) (e P) := by
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          exact (Partition.card_parts_partitionSplitEquiv G huv hnadj P).symm
    _ = ∑ x : (G ⊔ edge u v).Partition ⊕ (G.mergeVertices u v).Partition,
          Sum.elim (fun P' ↦ Nat.card P'.parts) (fun Q ↦ Nat.card Q.parts) x :=
        Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    _ = (∑ P' : (G ⊔ edge u v).Partition, Nat.card P'.parts) +
          ∑ Q : (G.mergeVertices u v).Partition, Nat.card Q.parts :=
        Fintype.sum_sum_type _

/-- Additive edge deletion-contraction recurrence for $S(G, k)$:
for `G.Adj u v`, $S(G, k) + S(G_{|uv}, k) = S(G - uv, k)$. -/
theorem colorPartitionCount_add_mergeVertices_eq_deleteEdges [Finite V]
    (hadj : G.Adj u v) (k : ℕ) :
    G.colorPartitionCount k + (G.mergeVertices u v).colorPartitionCount k =
      (G.deleteEdges {s(u, v)}).colorPartitionCount k := by
  have hnadj : ¬ (G.deleteEdges {s(u, v)}).Adj u v := by simp
  have h := colorPartitionCount_eq_sup_edge_add_mergeVertices
    (G.deleteEdges {s(u, v)}) (G.ne_of_adj hadj) hnadj k
  rw [deleteEdges_sup_edge_of_adj hadj, mergeVertices_deleteEdges_singleton] at h
  exact h.symm

/-- Edge deletion-contraction recurrence for $S(G, k)$:
for `G.Adj u v`, $S(G, k) = S(G - uv, k) - S(G_{|uv}, k)$. -/
theorem colorPartitionCount_eq_deleteEdges_sub_mergeVertices [Finite V]
    (hadj : G.Adj u v) (k : ℕ) :
    G.colorPartitionCount k =
      (G.deleteEdges {s(u, v)}).colorPartitionCount k -
        (G.mergeVertices u v).colorPartitionCount k :=
  eq_tsub_of_add_eq (colorPartitionCount_add_mergeVertices_eq_deleteEdges G hadj k)

/-- Additive edge deletion-contraction recurrence for $\mathcal{B}(G)$:
for `G.Adj u v`, $\mathcal{B}(G) + \mathcal{B}(G_{|uv}) = \mathcal{B}(G - uv)$. -/
theorem graphicalBell_add_mergeVertices_eq_deleteEdges [Finite V] (hadj : G.Adj u v) :
    G.graphicalBell + (G.mergeVertices u v).graphicalBell =
      (G.deleteEdges {s(u, v)}).graphicalBell := by
  have hnadj : ¬ (G.deleteEdges {s(u, v)}).Adj u v := by simp
  have h := graphicalBell_eq_sup_edge_add_mergeVertices
    (G.deleteEdges {s(u, v)}) (G.ne_of_adj hadj) hnadj
  rw [deleteEdges_sup_edge_of_adj hadj, mergeVertices_deleteEdges_singleton] at h
  exact h.symm

/-- Edge deletion-contraction recurrence for $\mathcal{B}(G)$:
for `G.Adj u v`, $\mathcal{B}(G) = \mathcal{B}(G - uv) - \mathcal{B}(G_{|uv})$. -/
theorem graphicalBell_eq_deleteEdges_sub_mergeVertices [Finite V] (hadj : G.Adj u v) :
    G.graphicalBell =
      (G.deleteEdges {s(u, v)}).graphicalBell - (G.mergeVertices u v).graphicalBell :=
  eq_tsub_of_add_eq (graphicalBell_add_mergeVertices_eq_deleteEdges G hadj)

/-- Additive edge deletion-contraction recurrence for $\mathcal{T}(G)$:
for `G.Adj u v`, $\mathcal{T}(G) + \mathcal{T}(G_{|uv}) = \mathcal{T}(G - uv)$. -/
theorem graphicalTwoBell_add_mergeVertices_eq_deleteEdges [Finite V] (hadj : G.Adj u v) :
    G.graphicalTwoBell + (G.mergeVertices u v).graphicalTwoBell =
      (G.deleteEdges {s(u, v)}).graphicalTwoBell := by
  have hnadj : ¬ (G.deleteEdges {s(u, v)}).Adj u v := by simp
  have h := graphicalTwoBell_eq_sup_edge_add_mergeVertices
    (G.deleteEdges {s(u, v)}) (G.ne_of_adj hadj) hnadj
  rw [deleteEdges_sup_edge_of_adj hadj, mergeVertices_deleteEdges_singleton] at h
  exact h.symm

/-- Edge deletion-contraction recurrence for $\mathcal{T}(G)$:
for `G.Adj u v`, $\mathcal{T}(G) = \mathcal{T}(G - uv) - \mathcal{T}(G_{|uv})$. -/
theorem graphicalTwoBell_eq_deleteEdges_sub_mergeVertices [Finite V] (hadj : G.Adj u v) :
    G.graphicalTwoBell =
      (G.deleteEdges {s(u, v)}).graphicalTwoBell - (G.mergeVertices u v).graphicalTwoBell :=
  eq_tsub_of_add_eq (graphicalTwoBell_add_mergeVertices_eq_deleteEdges G hadj)

/-- Adding an absent edge `u-v` strictly decreases $\mathcal{B}(G)$. -/
theorem graphicalBell_sup_edge_lt [Finite V] (huv : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (G ⊔ edge u v).graphicalBell < G.graphicalBell := by
  rw [graphicalBell_eq_sup_edge_add_mergeVertices G huv hnadj]
  exact Nat.lt_add_of_pos_right graphicalBell_pos

/-- Deleting an existing edge `u-v` strictly increases $\mathcal{B}(G)$. -/
theorem graphicalBell_lt_deleteEdges [Finite V] (hadj : G.Adj u v) :
    G.graphicalBell < (G.deleteEdges {s(u, v)}).graphicalBell := by
  rw [← graphicalBell_add_mergeVertices_eq_deleteEdges G hadj]
  exact Nat.lt_add_of_pos_right graphicalBell_pos

private lemma bot_fin2_partition_card :
    Nat.card (⊥ : SimpleGraph (Fin 2)).Partition = 2 := by
  let P₀ : (⊥ : SimpleGraph (Fin 2)).Partition :=
    { parts := {Set.univ}
      isPartition := by
        refine ⟨fun h ↦ Set.univ_nonempty.ne_empty h.symm, fun x ↦ ?_⟩
        refine ⟨Set.univ, ⟨rfl, trivial⟩, fun s ⟨hs, _⟩ ↦ hs⟩
      independent := by
        rintro _ rfl x _ y _ _ h
        exact h }
  let P₁ := (⊥ : SimpleGraph (Fin 2)).selfColoring.toPartition
  have hne : P₀ ≠ P₁ := fun h ↦ by
    have hmem : Set.univ ∈ P₁.parts := h ▸ rfl
    rw [Partition.parts_selfColoring] at hmem
    obtain ⟨v, hv⟩ := hmem
    dsimp only at hv
    have h0 : (0 : Fin 2) ∈ ({v} : Set (Fin 2)) := by rw [hv]; trivial
    have h1 : (1 : Fin 2) ∈ ({v} : Set (Fin 2)) := by rw [hv]; trivial
    simp only [Set.mem_singleton_iff] at h0 h1
    omega
  have hall : ∀ P : (⊥ : SimpleGraph (Fin 2)).Partition, P = P₀ ∨ P = P₁ := fun P ↦ by
    by_cases hsame : P.partOfVertex 0 = P.partOfVertex 1
    · refine Or.inl (Partition.ext ?_)
      have huniv : P.partOfVertex 0 = Set.univ := by
        refine Set.eq_univ_iff_forall.2 fun x ↦ ?_
        fin_cases x
        · exact P.mem_partOfVertex 0
        · exact hsame ▸ P.mem_partOfVertex 1
      ext s
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · have hne_s : s.Nonempty := Set.ne_empty_iff_nonempty.1 fun h ↦ P.isPartition.1 (h ▸ hs)
        obtain ⟨x, hx⟩ := hne_s
        have hpart : P.partOfVertex x = s := Partition.partOfVertex_eq_of_mem hs hx
        fin_cases x
        · exact hpart.symm.trans huniv
        · exact (hpart.symm.trans hsame.symm).trans huniv
      · rw [Set.mem_singleton_iff.1 hs, ← huniv]
        exact P.partOfVertex_mem 0
    · refine Or.inr (Partition.ext ?_)
      rw [Partition.parts_selfColoring]
      have hp0 : P.partOfVertex 0 = ({0} : Set (Fin 2)) := by
        ext x
        fin_cases x
        · simp [P.mem_partOfVertex 0]
        · suffices ¬ (1 : Fin 2) ∈ P.partOfVertex 0 by simpa
          intro h1
          exact hsame (Partition.partOfVertex_eq_of_mem (P.partOfVertex_mem 0) h1).symm
      have hp1 : P.partOfVertex 1 = ({1} : Set (Fin 2)) := by
        ext x
        fin_cases x
        · suffices ¬ (0 : Fin 2) ∈ P.partOfVertex 1 by simpa
          intro h0
          exact hsame (Partition.partOfVertex_eq_of_mem (P.partOfVertex_mem 1) h0)
        · simp [P.mem_partOfVertex 1]
      ext s
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · have hne_s : s.Nonempty := Set.ne_empty_iff_nonempty.1 fun h ↦ P.isPartition.1 (h ▸ hs)
        obtain ⟨x, hx⟩ := hne_s
        fin_cases x
        · exact ⟨0, hp0.symm.trans (Partition.partOfVertex_eq_of_mem hs hx)⟩
        · exact ⟨1, hp1.symm.trans (Partition.partOfVertex_eq_of_mem hs hx)⟩
      · obtain ⟨x, rfl⟩ := hs
        fin_cases x
        · change ({0} : Set (Fin 2)) ∈ P.parts
          rw [← hp0]; exact P.partOfVertex_mem 0
        · change ({1} : Set (Fin 2)) ∈ P.parts
          rw [← hp1]; exact P.partOfVertex_mem 1
  let f : Bool → (⊥ : SimpleGraph (Fin 2)).Partition := fun b ↦ if b then P₀ else P₁
  have hbij : Function.Bijective f := by
    refine ⟨?_, fun P ↦ ?_⟩
    · intro a b h
      cases a <;> cases b
      · rfl
      · exact False.elim (hne h.symm)
      · exact False.elim (hne h)
      · rfl
    · rcases hall P with rfl | rfl
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm.trans (by simp)

/-- Sanity check on `Fin 2`: $\mathcal{B}(\overline{K_2}) = 2$, $\mathcal{B}(K_2) = 1$,
$\mathcal{B}((\overline{K_2})_{|01}) = 1$, and
$\mathcal{A}(\overline{K_2}) = 3/2 < 2 = \mathcal{A}(K_2)$. -/
theorem fin2_deletionContraction_example :
    (⊥ : SimpleGraph (Fin 2)).graphicalBell = 2 ∧
      (⊤ : SimpleGraph (Fin 2)).graphicalBell = 1 ∧
      ((⊥ : SimpleGraph (Fin 2)).mergeVertices 0 1).graphicalBell = 1 ∧
      (⊥ : SimpleGraph (Fin 2)).avgColorCount = 3 / 2 ∧
      (⊤ : SimpleGraph (Fin 2)).avgColorCount = 2 := by
  have htop_bell : (⊤ : SimpleGraph (Fin 2)).graphicalBell = 1 := by
    rw [graphicalBell_eq_sum_colorPartitionCount]
    have h0 : (⊤ : SimpleGraph (Fin 2)).colorPartitionCount 0 = 0 := by simp
    have h1 : (⊤ : SimpleGraph (Fin 2)).colorPartitionCount 1 = 0 := by
      refine colorPartitionCount_eq_zero_of_not_colorable fun hc ↦ ?_
      have hcard : Fintype.card (Fin 2) ≤ Fintype.card (Fin 1) :=
        Fintype.card_le_of_injective hc.some (Hom.injective_of_top_hom hc.some)
      simp at hcard
    have h2 : (⊤ : SimpleGraph (Fin 2)).colorPartitionCount 2 = 1 := by
      simpa using (⊤ : SimpleGraph (Fin 2)).colorPartitionCount_card_self
    simp [Nat.card_eq_fintype_card, Finset.sum_range_succ, h0, h1, h2]
  have htop_avg : (⊤ : SimpleGraph (Fin 2)).avgColorCount = 2 := by
    simpa [Nat.card_eq_fintype_card] using
      ((⊤ : SimpleGraph (Fin 2)).avgColorCount_eq_card_iff).2 rfl
  have hbot_bell : (⊥ : SimpleGraph (Fin 2)).graphicalBell = 2 := bot_fin2_partition_card
  have hsup : (⊥ : SimpleGraph (Fin 2)) ⊔ edge (0 : Fin 2) 1 = ⊤ := by
    ext x y
    fin_cases x <;> fin_cases y <;> simp [edge_adj]
  have hmerge_bell : ((⊥ : SimpleGraph (Fin 2)).mergeVertices 0 1).graphicalBell = 1 := by
    have hrec := graphicalBell_eq_sup_edge_add_mergeVertices
      (⊥ : SimpleGraph (Fin 2)) (u := (0 : Fin 2)) (v := 1) (by decide) (by simp)
    rw [hsup, hbot_bell, htop_bell] at hrec
    omega
  have htop_two : (⊤ : SimpleGraph (Fin 2)).graphicalTwoBell = 2 := by
    have havg := htop_avg
    rw [avgColorCount_def, htop_bell] at havg
    simp only [Nat.cast_one, div_one] at havg
    exact_mod_cast havg
  have hmerge_two : ((⊥ : SimpleGraph (Fin 2)).mergeVertices 0 1).graphicalTwoBell = 1 := by
    have : Subsingleton {x : Fin 2 // x ≠ 1} := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim (hb rfl)
      · exact False.elim (ha rfl)
      · exact False.elim (ha rfl)⟩
    have : Nonempty {x : Fin 2 // x ≠ 1} := ⟨⟨0, by decide⟩⟩
    have hcard : Nat.card {x : Fin 2 // x ≠ 1} = 1 := Nat.card_unique
    have htop : (⊥ : SimpleGraph (Fin 2)).mergeVertices 0 1 = ⊤ := by
      ext ⟨x, hx⟩ ⟨y, hy⟩
      fin_cases x <;> fin_cases y
      · simp
      · exact False.elim (hy rfl)
      · exact False.elim (hx rfl)
      · exact False.elim (hx rfl)
    have havg : ((⊥ : SimpleGraph (Fin 2)).mergeVertices 0 1).avgColorCount = 1 := by
      simpa [hcard] using
        ((⊥ : SimpleGraph (Fin 2)).mergeVertices 0 1).avgColorCount_eq_card_iff.2 htop
    rw [avgColorCount_def, hmerge_bell] at havg
    simp only [Nat.cast_one, div_one] at havg
    exact_mod_cast havg
  have hbot_two : (⊥ : SimpleGraph (Fin 2)).graphicalTwoBell = 3 := by
    have hrec := graphicalTwoBell_eq_sup_edge_add_mergeVertices
      (⊥ : SimpleGraph (Fin 2)) (u := (0 : Fin 2)) (v := 1) (by decide) (by simp)
    rw [hsup, htop_two, hmerge_two] at hrec
    exact hrec
  have hbot_avg : (⊥ : SimpleGraph (Fin 2)).avgColorCount = 3 / 2 := by
    rw [avgColorCount_def, hbot_two, hbot_bell]
    simp only [Nat.cast_ofNat]
  exact ⟨hbot_bell, htop_bell, hmerge_bell, hbot_avg, htop_avg⟩

end DeletionContraction

end SimpleGraph
