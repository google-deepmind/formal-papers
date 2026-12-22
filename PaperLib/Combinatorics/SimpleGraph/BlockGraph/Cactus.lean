/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.TwoEdgeComponent.Branch

import TauCeti.Combinatorics.SimpleGraph.Connectivity.CommonCycle
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Fan
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cactus Graphs, Cycle-Block Extraction, and Block-Graph Reduction

Bridges the block-classification theory of cactus graphs (`PaperLib.Combinatorics.CactusGraph`)
with block graphs (`PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic`) and branch components
(`PaperLib.Combinatorics.SimpleGraph.TwoEdgeComponent.Branch`):

- **Cycle-block extraction**: in a finite cactus graph `G`, the vertex support
  `{x | x ∈ c.support}` of any simple cycle `c` is a cycle block of `G`, canonically isomorphic
  to `cycleGraph c.length` via `i ↦ c.getVert i`
  (`PaperLib.SimpleGraph.IsCactus.cycleGraphIsoSupport`), preserving ambient graph distances
  isometrically (`PaperLib.SimpleGraph.IsCactus.dist_getVert_of_isCycle`).
- **Two-cycle intersection equivalence**: a finite simple graph is a cactus graph if and only if
  it is connected and any two distinct simple cycles share at most one vertex
  (`PaperLib.SimpleGraph.isCactus_iff_forall_cycle_inter_subsingleton`).
- **Triangle-cactus reduction to block graphs**: any cactus graph in which every simple cycle has
  length at most `3` is a block graph
  (`PaperLib.SimpleGraph.IsCactus.isBlockGraph_of_forall_cycle_length_le_three`).
- **Branch-component nesting between distinct blocks**: if `H ≠ H'` are distinct blocks of a
  connected graph with `H' ⊆ branchComponent G H u` and `H ⊆ branchComponent G H' u'`, then for
  every `v ∈ H` with `v ≠ u`, `branchComponent G H v ⊂ branchComponent G H' u'`.

## Main declarations

- **Cycle blocks & canonical cycle coordinates**:
  `PaperLib.SimpleGraph.Walk.IsCycle.exists_isBlock_superset_support`,
  `PaperLib.SimpleGraph.Walk.IsCycle.ncard_support_eq_length`,
  `PaperLib.SimpleGraph.IsCactus.isCycleBlock_support_of_isCycle`,
  `PaperLib.SimpleGraph.IsCactus.isBlock_support_of_isCycle`,
  `PaperLib.SimpleGraph.IsCactus.cycleGraph_adj_iff_getVert_adj`,
  `PaperLib.SimpleGraph.IsCactus.cycleGraphIsoSupport`,
  `PaperLib.SimpleGraph.IsCactus.cycleGraphIsoSupport_apply`,
  `PaperLib.SimpleGraph.IsCactus.adj_getVert_iff_of_isCycle`,
  `PaperLib.SimpleGraph.IsCactus.dist_getVert_of_isCycle`.
- **Cactus & block-graph characterizations**:
  `PaperLib.SimpleGraph.isCactus_iff_forall_cycle_inter_subsingleton`,
  `PaperLib.SimpleGraph.IsCactus.isBlockGraph_of_forall_cycle_length_le_three`.
- **Distinct-block branch nesting**:
  `PaperLib.SimpleGraph.IsBlock.branchComponent_ssubset_of_ne`,
  `PaperLib.SimpleGraph.IsBlock.ncard_branchComponent_lt_of_ne`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.isBlockGraph_twoTriangleCactus_of_cactus`,
  `PaperLib.SimpleGraph.not_isBlockGraph_twoSquareCactus`.

## References

* Aida Abiad, Carme Alvarez, Arnau Messegué, *The Diameter of Sum Basic Equilibria Games*,
  arXiv:2304.12795 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Set

section CycleBlockExtraction

variable {V : Type*} {G : SimpleGraph V}

private lemma connected_and_not_isCutVertex_of_isCycle_support {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) :
    (G.induce {x | x ∈ c.support}).Connected ∧
      ∀ v : ↑({x | x ∈ c.support} : Set V), ¬(G.induce {x | x ∈ c.support}).IsCutVertex v := by
  have hv := hc.isVertexConnected_two_toSubgraph
  have hbi := isVertexConnected_two_iff.mp hv
  let S : Set V := {x | x ∈ c.support}
  let f : c.toSubgraph.coe →g G.induce S :=
    { toFun x := ⟨x.val, c.mem_verts_toSubgraph.mp x.property⟩
      map_rel' h := c.toSubgraph.adj_sub h }
  have hfsurj : Function.Surjective f :=
    fun ⟨y, hy⟩ ↦ ⟨⟨y, c.mem_verts_toSubgraph.mpr hy⟩, rfl⟩
  refine ⟨hbi.2.1.map f hfsurj, fun v hvcut ↦ ?_⟩
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hvcut
  obtain ⟨a, b, hav, hbv, -, hall⟩ := hvcut
  let a' : c.toSubgraph.verts := ⟨a.val, c.mem_verts_toSubgraph.mpr a.property⟩
  let b' : c.toSubgraph.verts := ⟨b.val, c.mem_verts_toSubgraph.mpr b.property⟩
  let v' : c.toSubgraph.verts := ⟨v.val, c.mem_verts_toSubgraph.mpr v.property⟩
  have hav' : a' ≠ v' := fun h ↦
    hav (Subtype.ext (congrArg (Subtype.val : c.toSubgraph.verts → V) h))
  have hbv' : b' ≠ v' := fun h ↦
    hbv (Subtype.ext (congrArg (Subtype.val : c.toSubgraph.verts → V) h))
  obtain ⟨q, hq⟩ := (hbi.2.1 a' b').exists_walk_notMem_support_of_not_isCutVertex
    (hbi.2.2 v') hav' hbv'
  have hvmem := hall ((q.map f).copy rfl rfl)
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hvmem
  obtain ⟨y, hy, hy_eq⟩ := hvmem
  have hy_eq' : y = v' :=
    Subtype.ext (congrArg (Subtype.val : S → V) hy_eq)
  exact hq (hy_eq' ▸ hy)

/-- In any simple graph, the vertex support of every simple cycle is contained in some block. -/
theorem Walk.IsCycle.exists_isBlock_superset_support {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) :
    ∃ B : Set V, G.IsBlock B ∧ {x | x ∈ c.support} ⊆ B :=
  exists_isBlock_superset (connected_and_not_isCutVertex_of_isCycle_support hc).1
    (connected_and_not_isCutVertex_of_isCycle_support hc).2

private lemma isCycle_induce {u : V} {c : G.Walk u u} (hc : c.IsCycle) (B : Set V)
    (hSB : {x | x ∈ c.support} ⊆ B) : (c.induce B hSB).IsCycle := by
  have hmap : ((c.induce B hSB).map (Embedding.induce B).toHom) = c := Walk.map_induce c hSB
  exact Walk.IsCycle.of_map (f := (Embedding.induce B).toHom) (hmap.symm ▸ hc)

/-- The vertex support of a simple cycle has cardinality equal to the cycle's length. -/
theorem Walk.IsCycle.ncard_support_eq_length {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    ({x : V | x ∈ c.support}).ncard = c.length := by
  classical
  have hmem (z : V) : z ∈ c.support ↔ z ∈ c.support.tail := by
    rw [← Walk.cons_tail_support c, List.mem_cons]
    exact ⟨fun h ↦ h.elim (fun hzu ↦ hzu ▸ c.end_mem_tail_support hc.not_nil) id, Or.inr⟩
  have hset : ({x : V | x ∈ c.support} : Set V) = {x : V | x ∈ c.support.tail} := by
    ext z; exact hmem z
  have hlen_tail : c.support.tail.length = c.length := by
    have := c.length_support
    rw [← Walk.cons_tail_support c, List.length_cons] at this
    omega
  have hfin : ({x : V | x ∈ c.support.tail} : Set V) = (c.support.tail.toFinset : Set V) := by
    ext z; simp
  rw [hset, hfin, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.support_nodup, hlen_tail]

private lemma all_mem_support_of_cycleGraph_iso {i : ℕ} (hi : 3 ≤ i) {r : Fin i}
    {c : (cycleGraph i).Walk r r} (hc : c.IsCycle) (x : Fin i) : x ∈ c.support := by
  have hclosed : ∀ ⦃a b : Fin i⦄, a ∈ c.support → (cycleGraph i).Adj a b → b ∈ c.support := by
    intro a b ha hadj
    let c' := c.rotate a ha
    have hc' : c'.IsCycle := hc.rotate ha
    have hadj₁ : (cycleGraph i).Adj a c'.snd := c'.adj_snd hc'.not_nil
    have hadj₂ : (cycleGraph i).Adj a c'.penultimate := (c'.adj_penultimate hc'.not_nil).symm
    have hne : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
    have hcases := TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj hadj hadj₁ hadj₂
    rcases hcases with rfl | h12 | rfl
    · exact (c.mem_support_rotate_iff a ha).mp (c'.getVert_mem_support 1)
    · exact (hne h12).elim
    · exact (c.mem_support_rotate_iff a ha).mp
        ((c'.toSubgraph_adj_penultimate hc'.not_nil).fst_mem |> c'.mem_verts_toSubgraph.mp)
  have hconn : (cycleGraph i).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    exact connected_cycleGraph_add_one
  obtain ⟨p⟩ := hconn.preconnected r x
  have key : ∀ {a b : Fin i}, (cycleGraph i).Walk a b → a ∈ c.support → b ∈ c.support := by
    intro a b q hstart
    induction q with
    | nil => exact hstart
    | cons hadj _ ih => exact ih (hclosed hstart hadj)
  exact key p c.start_mem_support

private lemma all_edges_of_cycleGraph_iso {i : ℕ} (hi : 3 ≤ i) {r : Fin i}
    {c : (cycleGraph i).Walk r r} (hc : c.IsCycle) {a b : Fin i} (hab : (cycleGraph i).Adj a b) :
    s(a, b) ∈ c.edges := by
  have ha : a ∈ c.support := all_mem_support_of_cycleGraph_iso hi hc a
  let c' := c.rotate a ha
  have hc' : c'.IsCycle := hc.rotate ha
  have hadj₁ : (cycleGraph i).Adj a c'.snd := c'.adj_snd hc'.not_nil
  have hadj₂ : (cycleGraph i).Adj a c'.penultimate := (c'.adj_penultimate hc'.not_nil).symm
  have hne : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
  have hedge : s(a, b) ∈ c'.edges := by
    rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj hab hadj₁ hadj₂ with rfl | h12 | rfl
    · exact Walk.mk_start_snd_mem_edges hc'.not_nil
    · exact (hne h12).elim
    · have hadj_pen : s(c'.penultimate, a) ∈ c'.toSubgraph.edgeSet :=
        c'.toSubgraph_adj_penultimate hc'.not_nil
      rw [Sym2.eq_swap]
      exact (c'.mem_edges_toSubgraph).mp hadj_pen
  exact (c.rotate_edges a ha).mem_iff.mp hedge

/-- In a finite cactus graph, the vertex support `{x | x ∈ c.support}` of any simple cycle `c` is
a cycle block of `G`. -/
theorem IsCactus.isCycleBlock_support_of_isCycle [Finite V] (hG : G.IsCactus) {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    G.IsCycleBlock {x | x ∈ c.support} := by
  obtain ⟨B, hB, hSB⟩ := Walk.IsCycle.exists_isBlock_superset_support hc
  have h3 : 3 ≤ ({x : V | x ∈ c.support}).ncard := by
    rw [Walk.IsCycle.ncard_support_eq_length hc]
    exact hc.three_le_length
  have hB3 : 3 ≤ B.ncard := h3.trans (Set.ncard_le_ncard hSB (Set.toFinite B))
  rcases hG.2 B hB with hsub | hedge | ⟨-, i, hi, ⟨e⟩⟩
  · have := (Set.ncard_le_one (Set.toFinite B)).mpr hsub; omega
  · have := hedge.2; omega
  · have hc_ind : ((c.induce B hSB).map e.toHom).IsCycle :=
      (isCycle_induce hc B hSB).map e.injective
    have hBS : B ⊆ {x | x ∈ c.support} := by
      intro x hxB
      have hmem := all_mem_support_of_cycleGraph_iso hi hc_ind (e ⟨x, hxB⟩)
      rw [Walk.support_map, List.mem_map] at hmem
      obtain ⟨y, hy, hy_eq⟩ := hmem
      have hy_val : y.val = x := congrArg Subtype.val (e.injective hy_eq)
      rw [← hy_val]
      have hy' : y.val ∈ ((c.induce B hSB).map (Embedding.induce (G := G) B).toHom).support :=
        (c.induce B hSB).support_map (Embedding.induce (G := G) B).toHom ▸
          List.mem_map.mpr ⟨y, hy, rfl⟩
      rwa [Walk.map_induce c hSB] at hy'
    have hEq : {x | x ∈ c.support} = B := Set.Subset.antisymm hSB hBS
    rw [hEq]
    exact ⟨hB, i, hi, ⟨e⟩⟩

/-- In a finite cactus graph, the vertex support `{x | x ∈ c.support}` of any simple cycle `c` is
a block of `G`. -/
theorem IsCactus.isBlock_support_of_isCycle [Finite V] (hG : G.IsCactus) {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    G.IsBlock {x | x ∈ c.support} :=
  (IsCactus.isCycleBlock_support_of_isCycle hG hc).1

/-- Equivalence of adjacency along `i ↦ c.getVert i` and in `cycleGraph c.length` for a simple
cycle `c` in a finite cactus graph. -/
theorem IsCactus.cycleGraph_adj_iff_getVert_adj [Finite V] (hG : G.IsCactus) {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (a b : Fin c.length) :
    (G.induce {x | x ∈ c.support}).Adj ⟨c.getVert a.val, c.getVert_mem_support a.val⟩
      ⟨c.getVert b.val, c.getVert_mem_support b.val⟩ ↔ (cycleGraph c.length).Adj a b := by
  have hcb := IsCactus.isCycleBlock_support_of_isCycle hG hc
  obtain ⟨-, i, hi, ⟨e⟩⟩ := hcb
  have hcard : ({x : V | x ∈ c.support}).ncard = c.length :=
    Walk.IsCycle.ncard_support_eq_length hc
  have hic : i = c.length := by
    have := IsCycleBlock.ncard_eq ⟨e⟩
    omega
  subst hic
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  have h1val : (1 : Fin c.length).val = 1 := by
    rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega : 1 < c.length)]
  let f : Fin c.length → ↑({x : V | x ∈ c.support} : Set V) :=
    fun k ↦ ⟨c.getVert k.val, c.getVert_mem_support k.val⟩
  have hfinj : Function.Injective f := fun i j hij ↦
    Fin.ext (hc.getVert_injOn' (Set.mem_Iio.mpr i.isLt)
      (Set.mem_Iio.mpr j.isLt) (congrArg Subtype.val hij))
  have hadj_succ (k : Fin c.length) :
      (G.induce {x | x ∈ c.support}).Adj (f k) (f (k + 1)) := by
    rw [induce_adj]
    by_cases hk : k.val + 1 < c.length
    · have hval : (k + 1).val = k.val + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hk]
      simpa [f, hval] using c.adj_getVert_succ k.isLt
    · have hlast : k.val + 1 = c.length := by omega
      have hval : (k + 1).val = 0 := by
        rw [Fin.val_add, h1val, hlast, Nat.mod_self]
      have hk_last : k.val = c.length - 1 := by omega
      simpa [f, hval, hk_last] using c.adj_penultimate hc.not_nil
  constructor
  · intro hab
    have hpred := hadj_succ (a - 1)
    have hsucc := hadj_succ a
    have heq_sub : (a - 1) + 1 = a := sub_add_cancel a 1
    rw [heq_sub] at hpred
    have hne1 : a - 1 ≠ a + 1 := by
      intro h
      have hadd := congrArg (· + (1 : Fin c.length)) h
      rw [sub_add_cancel, add_assoc] at hadd
      have h2 : (1 : Fin c.length) + 1 = 0 :=
        (add_left_cancel (by simpa using hadd : a + 0 = a + (1 + 1))).symm
      have hval2 := congrArg Fin.val h2
      rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega : 2 < c.length)] at hval2
      omega
    have he1 : (cycleGraph c.length).Adj (e (f a)) (e (f (a - 1))) :=
      e.map_adj_iff.mpr hpred.symm
    have he2 : (cycleGraph c.length).Adj (e (f a)) (e (f (a + 1))) :=
      e.map_adj_iff.mpr hsucc
    have he3 : (cycleGraph c.length).Adj (e (f a)) (e (f b)) :=
      e.map_adj_iff.mpr hab
    rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj he3 he1 he2 with h | h | h
    · have hb_eq : b = a - 1 := hfinj (e.injective h)
      subst hb_eq
      have h' := (TauCeti.cycleGraph_adj_add_one hlen3 (a - 1)).symm
      rwa [sub_add_cancel] at h'
    · exact (hne1 (hfinj (e.injective h))).elim
    · have hb_eq : b = a + 1 := hfinj (e.injective h.symm)
      subst hb_eq
      exact TauCeti.cycleGraph_adj_add_one hlen3 a
  · intro hab
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hab with rfl | ha
    · exact hadj_succ a
    · exact (ha ▸ hadj_succ b).symm

/-- Canonical isomorphism `cycleGraph c.length ≃g G.induce {x | x ∈ c.support}` sending
`i ↦ c.getVert i` for any simple cycle `c` in a finite cactus graph `G`. -/
@[expose]
noncomputable def IsCactus.cycleGraphIsoSupport [Finite V] (hG : G.IsCactus) {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    cycleGraph c.length ≃g G.induce {x | x ∈ c.support} :=
  let _ : Fintype ↑({x : V | x ∈ c.support} : Set V) := Fintype.ofFinite _
  let f : Fin c.length → ↑({x : V | x ∈ c.support} : Set V) :=
    fun k ↦ ⟨c.getVert k.val, c.getVert_mem_support k.val⟩
  { toEquiv := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun i j hab ↦ Fin.ext (hc.getVert_injOn'
          (Set.mem_Iio.mpr i.isLt)
          (Set.mem_Iio.mpr j.isLt)
          (congrArg Subtype.val hab)), by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
          Walk.IsCycle.ncard_support_eq_length hc]⟩)
    map_rel_iff' := fun {a b} ↦ IsCactus.cycleGraph_adj_iff_getVert_adj hG hc a b }

/-- Value of `PaperLib.SimpleGraph.IsCactus.cycleGraphIsoSupport` at `k : Fin c.length`. -/
theorem IsCactus.cycleGraphIsoSupport_apply [Finite V] (hG : G.IsCactus) {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (k : Fin c.length) :
    (IsCactus.cycleGraphIsoSupport hG hc k : V) = c.getVert k.val :=
  rfl

/-- In a finite cactus graph, two vertices `c.getVert i` and `c.getVert j` (`i, j : Fin c.length`)
on a cycle `c` are adjacent in `G` iff `i` and `j` are adjacent in `cycleGraph c.length`. -/
theorem IsCactus.adj_getVert_iff_of_isCycle [Finite V] (hG : G.IsCactus) {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (i j : Fin c.length) :
    G.Adj (c.getVert i.val) (c.getVert j.val) ↔ (cycleGraph c.length).Adj i j := by
  have hiso := (IsCactus.cycleGraphIsoSupport hG hc).map_adj_iff (v := i) (w := j)
  have hi : (IsCactus.cycleGraphIsoSupport hG hc i : V) = c.getVert i.val := rfl
  have hj : (IsCactus.cycleGraphIsoSupport hG hc j : V) = c.getVert j.val := rfl
  rw [induce_adj, hi, hj] at hiso
  exact hiso

/-- In a finite cactus graph, ambient graph distances between vertices on a cycle `c` equal their
distances in `cycleGraph c.length`. -/
theorem IsCactus.dist_getVert_of_isCycle [Finite V] (hG : G.IsCactus) {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (i j : Fin c.length) :
    G.dist (c.getVert i.val) (c.getVert j.val) = (cycleGraph c.length).dist i j := by
  have hb := IsCactus.isBlock_support_of_isCycle hG hc
  have hd := (IsBlock.hasNoExternalBypass hb).dist_induce_eq hb.connected
    ⟨c.getVert i.val, c.getVert_mem_support _⟩ ⟨c.getVert j.val, c.getVert_mem_support _⟩
  have h1 : (IsCactus.cycleGraphIsoSupport hG hc i) =
      ⟨c.getVert i.val, c.getVert_mem_support _⟩ :=
    Subtype.ext (IsCactus.cycleGraphIsoSupport_apply hG hc i)
  have h2 : (IsCactus.cycleGraphIsoSupport hG hc j) =
      ⟨c.getVert j.val, c.getVert_mem_support _⟩ :=
    Subtype.ext (IsCactus.cycleGraphIsoSupport_apply hG hc j)
  rw [← hd, ← h1, ← h2]
  exact (IsCactus.cycleGraphIsoSupport hG hc).dist_eq i j

end CycleBlockExtraction

section CactusCharacterizations

variable {V : Type*} {G : SimpleGraph V}

private lemma toSubgraph_adj_iff_of_isCactus [Finite V] (hG : G.IsCactus) {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {x y : V} :
    c.toSubgraph.Adj x y ↔ x ∈ {z | z ∈ c.support} ∧ y ∈ {z | z ∈ c.support} ∧ G.Adj x y := by
  constructor
  · intro h
    exact ⟨c.mem_verts_toSubgraph.mp h.fst_mem, c.mem_verts_toSubgraph.mp h.snd_mem,
      c.toSubgraph.adj_sub h⟩
  · rintro ⟨hx, hy, hadj⟩
    obtain ⟨-, i, hi, ⟨e⟩⟩ := IsCactus.isCycleBlock_support_of_isCycle hG hc
    let c' := c.induce {z | z ∈ c.support} fun _ h ↦ h
    have hc_ind : (c'.map e.toHom).IsCycle :=
      (isCycle_induce hc _ (fun _ h ↦ h)).map e.injective
    have hedge : s(e ⟨x, hx⟩, e ⟨y, hy⟩) ∈ (c'.map e.toHom).edges :=
      all_edges_of_cycleGraph_iso hi hc_ind (e.map_adj_iff.mpr hadj)
    rw [Walk.edges_map, List.mem_map] at hedge
    obtain ⟨g, hg, hg_eq⟩ := hedge
    induction g using Sym2.ind with | _ a b =>
    have hab : s(a, b) = s(⟨x, hx⟩, ⟨y, hy⟩) := Sym2.map.injective e.injective hg_eq
    have hg' : s(a.val, b.val) ∈ c.edges := by
      have hinc : s(a.val, b.val) ∈ (c'.map
          (Embedding.induce {z | z ∈ c.support}).toHom).edges := by
        rw [Walk.edges_map]; exact List.mem_map.mpr ⟨s(a, b), hg, rfl⟩
      rwa [Walk.map_induce c (fun _ h ↦ h)] at hinc
    have hxy : s(x, y) ∈ c.edges := by
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hg'
      · rwa [Sym2.eq_swap]
    exact (c.mem_edges_toSubgraph (e := s(x, y))).mpr hxy

/-- A finite simple graph is a cactus graph if and only if it is connected and any two distinct
simple cycles share at most one vertex. -/
theorem isCactus_iff_forall_cycle_inter_subsingleton [Finite V] :
    G.IsCactus ↔
      G.Connected ∧
        ∀ ⦃u v : V⦄ ⦃c₁ : G.Walk u u⦄ ⦃c₂ : G.Walk v v⦄,
          c₁.IsCycle → c₂.IsCycle → c₁.toSubgraph ≠ c₂.toSubgraph →
            ({x | x ∈ c₁.support} ∩ {x | x ∈ c₂.support}).Subsingleton := by
  classical
  constructor
  · intro hG
    refine ⟨hG.1, fun u v c₁ c₂ hc₁ hc₂ hne ↦ ?_⟩
    have hB₁ := IsCactus.isBlock_support_of_isCycle hG hc₁
    have hB₂ := IsCactus.isBlock_support_of_isCycle hG hc₂
    have hBne : ({x | x ∈ c₁.support} : Set V) ≠ {x | x ∈ c₂.support} := by
      intro heq
      apply hne
      ext x y
      · simp [Set.ext_iff.mp heq]
      · simp only [toSubgraph_adj_iff_of_isCactus hG hc₁,
          toSubgraph_adj_iff_of_isCactus hG hc₂]
        rw [heq]
    exact hB₁.inter_subsingleton hB₂ hBne
  · rintro ⟨hGconn, hcyc⟩
    refine ⟨hGconn, fun B hB ↦ ?_⟩
    by_cases hsub : B.Subsingleton
    · exact Or.inl hsub
    · have hnt : B.Nontrivial := Set.not_subsingleton_iff.mp hsub
      by_cases h2 : B.ncard = 2
      · exact Or.inr (Or.inl ⟨hB, h2⟩)
      · have hB_one_lt : 1 < B.ncard := Set.one_lt_ncard_iff_nontrivial.mpr hnt
        have hB3 : 3 ≤ B.ncard := by omega
        have hvc : (G.induce B).IsVertexConnected 2 := by
          apply hB.isVertexConnected_two
          calc (3 : ℕ∞) ≤ (B.ncard : ℕ∞) := Nat.cast_le.mpr hB3
            _ = B.encard := (Set.Finite.cast_ncard_eq (Set.toFinite B))
        have : Nontrivial B := Set.nontrivial_coe_sort.mpr hnt
        obtain ⟨a, b, hab⟩ := exists_pair_ne B
        obtain ⟨c₀, hc₀, -⟩ := hvc.exists_isCycle_mem_support hab
        let c : G.Walk a.val a.val := c₀.map (Embedding.induce (G := G) B).toHom
        have hc : c.IsCycle := hc₀.map (Embedding.induce (G := G) B).injective
        have hS_sub_B : {x | x ∈ c.support} ⊆ B := by
          intro x hx
          change x ∈ (c₀.map (Embedding.induce (G := G) B).toHom).support at hx
          rw [Walk.support_map, List.mem_map] at hx
          obtain ⟨y, _, rfl⟩ := hx
          exact y.property
        have hB_sub_S : B ⊆ {x | x ∈ c.support} := by
          intro x hxB
          by_contra hxS
          have hx₀ : (⟨x, hxB⟩ : B) ∉ c₀.support := fun hmem ↦
            hxS (Walk.support_map _ c₀ ▸ List.mem_map.mpr ⟨⟨x, hxB⟩, hmem, rfl⟩)
          let U : Finset B := c₀.support.toFinset
          have hxU : (⟨x, hxB⟩ : B) ∉ U := by simpa [U] using hx₀
          have hU2 : 2 ≤ U.card := by
            have h3' : 3 ≤ c₀.length := hc₀.three_le_length
            have hnd := hc₀.support_nodup
            have hsub' : c₀.support.tail.toFinset ⊆ U := fun z hz ↦ by
              simp only [U, List.mem_toFinset] at hz ⊢
              exact List.mem_of_mem_tail hz
            have hlen_tail : c₀.support.tail.length = c₀.length := by
              have := c₀.length_support
              rw [← Walk.cons_tail_support c₀, List.length_cons] at this
              omega
            have hcard_tail : c₀.support.tail.toFinset.card = c₀.length := by
              rw [List.toFinset_card_of_nodup hnd, hlen_tail]
            have := Finset.card_le_card hsub'
            omega
          obtain ⟨u₀, u₁, R, hu₀, hu₁, hu₀₁, hR, hxR, hRint⟩ :=
            hvc.exists_open_ear_through hxU hU2
          have hu₀' : u₀ ∈ c₀.support := List.mem_toFinset.mp hu₀
          have hu₁' : u₁ ∈ (c₀.rotate u₀ hu₀').support :=
            (c₀.mem_support_rotate_iff u₀ hu₀').mpr (List.mem_toFinset.mp hu₁)
          let c₁ := c₀.rotate u₀ hu₀'
          have hc₁ : c₁.IsCycle := hc₀.rotate hu₀'
          let A := c₁.takeUntil u₁ hu₁'
          have hA : A.IsPath := hc₁.isPath_takeUntil hu₁'
          have hRA : R.InternallyDisjoint A := by
            rw [Walk.internallyDisjoint_def]
            intro z hzR hzA
            by_cases hz0 : z = u₀
            · exact Or.inl hz0
            · by_cases hz1 : z = u₁
              · exact Or.inr hz1
              · exfalso
                apply hRint z hzR hz0 hz1
                simp only [U, List.mem_toFinset]
                exact (c₀.mem_support_rotate_iff u₀ hu₀').mp
                  (Walk.support_takeUntil_subset_support _ hu₁' hzA)
          have hne_RA : R ≠ A := by
            intro heq
            apply hxU
            rw [heq] at hxR
            simp only [U, List.mem_toFinset]
            exact (c₀.mem_support_rotate_iff u₀ hu₀').mp
              (Walk.support_takeUntil_subset_support _ hu₁' hxR)
          let c₂₀ := R.append A.reverse
          have hc₂₀ : c₂₀.IsCycle := hRA.isCycle_append_reverse hR hA hne_RA
          let c₂ := c₂₀.map (Embedding.induce (G := G) B).toHom
          have hc₂ : c₂.IsCycle := hc₂₀.map (Embedding.induce (G := G) B).injective
          have hsub_c₂ : c.toSubgraph ≠ c₂.toSubgraph := by
            intro heq
            have hmem₂ : x ∈ c₂.toSubgraph.verts := by
              rw [Walk.mem_verts_toSubgraph, Walk.support_map, List.mem_map]
              exact ⟨⟨x, hxB⟩, (Walk.mem_support_append_iff _ _).mpr (Or.inl hxR), rfl⟩
            have hmem₁ : x ∈ c.support := c.mem_verts_toSubgraph.mp (heq ▸ hmem₂)
            exact hxS hmem₁
          have hinter := hcyc hc hc₂ hsub_c₂
          have hu₀_inter : u₀.val ∈ {z | z ∈ c.support} ∩ {z | z ∈ c₂.support} :=
            ⟨c₀.support_map (Embedding.induce (G := G) B).toHom ▸
                List.mem_map.mpr ⟨u₀, List.mem_toFinset.mp hu₀, rfl⟩,
              c₂₀.support_map (Embedding.induce (G := G) B).toHom ▸
                List.mem_map.mpr ⟨u₀, c₂₀.start_mem_support, rfl⟩⟩
          have hu₁_inter : u₁.val ∈ {z | z ∈ c.support} ∩ {z | z ∈ c₂.support} :=
            ⟨c₀.support_map (Embedding.induce (G := G) B).toHom ▸
                List.mem_map.mpr ⟨u₁, List.mem_toFinset.mp hu₁, rfl⟩,
              c₂₀.support_map (Embedding.induce (G := G) B).toHom ▸
                List.mem_map.mpr ⟨u₁,
                  (Walk.mem_support_append_iff _ _).mpr (Or.inl R.end_mem_support), rfl⟩⟩
          exact hu₀₁ (Subtype.ext (hinter hu₀_inter hu₁_inter))
        have hBS : B = {x | x ∈ c.support} := Set.Subset.antisymm hB_sub_S hS_sub_B
        have hc_no_chord : ∀ p q : B, (G.induce B).Adj p q → s(p, q) ∈ c₀.edges := by
          intro p q hpq
          by_contra hnot
          have hp : p ∈ c₀.support := by
            have hmem := hB_sub_S p.property
            change p.val ∈ (c₀.map (Embedding.induce (G := G) B).toHom).support at hmem
            rw [Walk.support_map, List.mem_map] at hmem
            obtain ⟨y, hy, hy_eq⟩ := hmem
            exact (Subtype.ext hy_eq : y = p) ▸ hy
          have hq : q ∈ (c₀.rotate p hp).support := by
            rw [c₀.mem_support_rotate_iff p hp]
            have hmem := hB_sub_S q.property
            change q.val ∈ (c₀.map (Embedding.induce (G := G) B).toHom).support at hmem
            rw [Walk.support_map, List.mem_map] at hmem
            obtain ⟨y, hy, hy_eq⟩ := hmem
            exact (Subtype.ext hy_eq : y = q) ▸ hy
          let c₁ := c₀.rotate p hp
          have hc₁ : c₁.IsCycle := hc₀.rotate hp
          obtain ⟨A, hA, hA_len⟩ :
              ∃ A : (G.induce B).Walk p q, A.IsPath ∧ 2 ≤ A.length := by
            refine ⟨c₁.takeUntil q hq, hc₁.isPath_takeUntil hq, ?_⟩
            by_contra hlt
            cases hA_eq : c₁.takeUntil q hq with
            | nil => exact hpq.ne rfl
            | cons hadj_A q' =>
              cases q' with
              | nil =>
                have hedge : s(p, q) ∈ c₁.edges := by
                  apply c₁.edges_takeUntil_subset_edges hq
                  rw [hA_eq]; simp
                exact hnot ((c₀.rotate_edges p hp).mem_iff.mp hedge)
              | cons _ _ =>
                have hlen : (Walk.cons hadj_A (Walk.cons _ _)).length =
                    (c₁.takeUntil q hq).length := congrArg Walk.length hA_eq.symm
                simp only [Walk.length_cons] at hlen; omega
          let E : (G.induce B).Walk p q := Walk.cons hpq Walk.nil
          have hE : E.IsPath := hpq.isPath_toWalk
          have hEA : E.InternallyDisjoint A := by
            rw [Walk.internallyDisjoint_def]
            intro z hzE _
            simp only [E, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hzE
            exact hzE
          have hne_EA : E ≠ A := fun heq ↦ by
            have := congrArg Walk.length heq
            simp only [E, Walk.length_cons, Walk.length_nil] at this
            omega
          let c₃₀ := E.append A.reverse
          have hc₃₀ : c₃₀.IsCycle := hEA.isCycle_append_reverse hE hA hne_EA
          let c₃ := c₃₀.map (Embedding.induce (G := G) B).toHom
          have hc₃ : c₃.IsCycle := hc₃₀.map (Embedding.induce (G := G) B).injective
          have hsub_c₃ : c.toSubgraph ≠ c₃.toSubgraph := by
            intro heq
            have hadj₃ : s(p.val, q.val) ∈ c₃.toSubgraph.edgeSet := by
              rw [Walk.mem_edges_toSubgraph, Walk.edges_map, List.mem_map]
              refine ⟨s(p, q), ?_, rfl⟩
              rw [Walk.edges_append, List.mem_append]
              exact Or.inl (by simp [E])
            have hadj₁ : s(p.val, q.val) ∈ (c₀.map (Embedding.induce (G := G) B).toHom).edges :=
              (c.mem_edges_toSubgraph).mp (heq ▸ hadj₃)
            have hadj₁' := c₀.edges_map (Embedding.induce (G := G) B).toHom ▸ hadj₁
            rw [List.mem_map] at hadj₁'
            obtain ⟨g, hg, hg_eq⟩ := hadj₁'
            change Sym2.map (Embedding.induce (G := G) B) g =
              Sym2.map (Embedding.induce (G := G) B) s(p, q) at hg_eq
            have := Sym2.map.injective (Embedding.induce (G := G) B).injective hg_eq
            exact hnot (this ▸ hg)
          have hinter := hcyc hc hc₃ hsub_c₃
          have hp_inter : p.val ∈ {z | z ∈ c.support} ∩ {z | z ∈ c₃.support} :=
            ⟨hB_sub_S p.property, c₃₀.support_map (Embedding.induce (G := G) B).toHom ▸
              List.mem_map.mpr ⟨p, c₃₀.start_mem_support, rfl⟩⟩
          have hq_inter : q.val ∈ {z | z ∈ c.support} ∩ {z | z ∈ c₃.support} :=
            ⟨hB_sub_S q.property, c₃₀.support_map (Embedding.induce (G := G) B).toHom ▸
              List.mem_map.mpr ⟨q,
                (Walk.mem_support_append_iff _ _).mpr (Or.inl E.end_mem_support), rfl⟩⟩
          exact hpq.ne (Subtype.ext (hinter hp_inter hq_inter))
        have hlen3 : 3 ≤ c₀.length := hc₀.three_le_length
        have : NeZero c₀.length := ⟨by omega⟩
        have h1val₀ : (1 : Fin c₀.length).val = 1 := by
          rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega : 1 < c₀.length)]
        have hS_card : ({x | x ∈ c.support} : Set V).ncard = c.length :=
          Walk.IsCycle.ncard_support_eq_length hc
        have hc_len : c.length = c₀.length := Walk.length_map _ _
        have hB_card : B.ncard = c₀.length :=
          (congrArg Set.ncard hBS).trans (hS_card.trans hc_len)
        let _ : Fintype B := Fintype.ofFinite B
        let g : Fin c₀.length → B := fun k ↦ c₀.getVert k.val
        have hginj : Function.Injective g := fun i j hij ↦
          Fin.ext (hc₀.getVert_injOn' (Set.mem_Iio.mpr i.isLt)
            (Set.mem_Iio.mpr j.isLt) hij)
        let eqv : Fin c₀.length ≃ B :=
          Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
            ⟨hginj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card,
              Nat.card_coe_set_eq, hB_card]⟩)
        have hiso : (G.induce B) ≃g cycleGraph c₀.length := by
          refine ⟨eqv.symm, ?_⟩
          have hadj_g (i j : Fin c₀.length) :
              (cycleGraph c₀.length).Adj i j ↔ (G.induce B).Adj (g i) (g j) := by
            constructor
            · intro hij
              have key (k : Fin c₀.length) : (G.induce B).Adj (g k) (g (k + 1)) := by
                by_cases hk : k.val + 1 < c₀.length
                · have hval : (k + 1).val = k.val + 1 := by
                    rw [Fin.val_add, h1val₀, Nat.mod_eq_of_lt hk]
                  simpa [g, hval] using c₀.adj_getVert_succ k.isLt
                · have hlast : k.val + 1 = c₀.length := by omega
                  have hval : (k + 1).val = 0 := by
                    rw [Fin.val_add, h1val₀, hlast, Nat.mod_self]
                  have hk_last : k.val = c₀.length - 1 := by omega
                  simpa [g, hval, hk_last] using c₀.adj_penultimate hc₀.not_nil
              rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hij with rfl | hi
              · exact key i
              · exact (hi ▸ key j).symm
            · intro hadj
              have hedge := hc_no_chord (g i) (g j) hadj
              obtain ⟨k, hk_lt, hk_eq⟩ := (c₀.mk_mem_edges_iff_exists).mp hedge
              have hi_or : (g i = c₀.getVert k ∧ g j = c₀.getVert (k + 1)) ∨
                  (g i = c₀.getVert (k + 1) ∧ g j = c₀.getVert k) := by
                simpa [Sym2.eq_iff] using hk_eq.symm
              let k₀ : Fin c₀.length := ⟨k, hk_lt⟩
              have hk1 : (k₀ + 1 : Fin c₀.length).val =
                  if k + 1 < c₀.length then k + 1 else 0 := by
                split_ifs with hlt
                · rw [Fin.val_add, h1val₀, Nat.mod_eq_of_lt hlt]
                · have : k + 1 = c₀.length := by omega
                  rw [Fin.val_add, h1val₀, this, Nat.mod_self]
              have hk_succ : c₀.getVert (k + 1) = g (k₀ + 1) := by
                simp only [g, hk1]
                split_ifs with hlt
                · rfl
                · have : k + 1 = c₀.length := by omega
                  rw [this, Walk.getVert_length]
                  exact c₀.getVert_zero.symm
              rcases hi_or with ⟨hi_eq, hj_eq⟩ | ⟨hi_eq, hj_eq⟩
              · have hi' : i = k₀ := hginj hi_eq
                have hj' : j = k₀ + 1 := hginj (hj_eq.trans hk_succ)
                subst hi' hj'
                exact TauCeti.cycleGraph_adj_add_one hlen3 k₀
              · have hi' : i = k₀ + 1 := hginj (hi_eq.trans hk_succ)
                have hj' : j = k₀ := hginj hj_eq
                subst hi' hj'
                exact (TauCeti.cycleGraph_adj_add_one hlen3 k₀).symm
          intro x y
          have hxy := hadj_g (eqv.symm x) (eqv.symm y)
          have hx : g (eqv.symm x) = x := eqv.apply_symm_apply x
          have hy : g (eqv.symm y) = y := eqv.apply_symm_apply y
          rw [hx, hy] at hxy
          exact hxy
        exact Or.inr (Or.inr ⟨hB, c₀.length, hlen3, ⟨hiso⟩⟩)

/-- A cactus graph in which every simple cycle has length at most `3` is a block graph. -/
theorem IsCactus.isBlockGraph_of_forall_cycle_length_le_three (hG : G.IsCactus)
    (hcyc : ∀ ⦃u : V⦄ ⦃c : G.Walk u u⦄, c.IsCycle → c.length ≤ 3) : IsBlockGraph G := by
  refine ⟨hG.1, fun B hB ↦ ?_⟩
  rcases hG.2 B hB with hsub | hedge | ⟨-, i, hi, ⟨e⟩⟩
  · exact hsub.pairwise _
  · obtain ⟨_, ⟨f⟩⟩ := isEdgeBlock_iff_nonempty_iso_completeGraph_two.mp hedge
    intro x hx y hy hxy
    have : (completeGraph (Fin 2)).Adj (f ⟨x, hx⟩) (f ⟨y, hy⟩) :=
      f.injective.ne (fun h ↦ hxy (congrArg Subtype.val h))
    exact induce_adj.mp (f.map_adj_iff.mp this)
  · have hi3 : i = 3 := by
      by_contra hne
      have hi4 : 4 ≤ i := by omega
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 3 := ⟨i - 3, by omega⟩
      let cyc : G.Walk ((e.symm 0).val) ((e.symm 0).val) :=
        ((cycleGraph.cycle m).map e.symm.toHom).map (Embedding.induce (G := G) B).toHom
      have hcyc_is : cyc.IsCycle :=
        (cycleGraph.isCycle_cycle.map e.symm.injective).map
          (Embedding.induce (G := G) B).injective
      have hlen : cyc.length = m + 3 := by
        change (Walk.map (Embedding.induce (G := G) B).toHom
          ((cycleGraph.cycle m).map e.symm.toHom)).length = m + 3
        rw [Walk.length_map, Walk.length_map, cycleGraph.length_cycle]
      have hle := hcyc hcyc_is
      omega
    subst hi3
    intro x hx y hy hxy
    have htop : ∀ a b : Fin 3, (cycleGraph 3).Adj a b ↔ a ≠ b := fun a b ↦ by
      rw [cycleGraph_three_eq_top, top_adj]
    have hadj : (cycleGraph 3).Adj (e ⟨x, hx⟩) (e ⟨y, hy⟩) :=
      (htop _ _).mpr (e.injective.ne (fun h ↦ hxy (congrArg Subtype.val h)))
    exact induce_adj.mp (e.map_adj_iff.mp hadj)

end CactusCharacterizations

section BranchNesting

variable {V : Type*} {G : SimpleGraph V} {H H' : Set V} {u u' v : V}

/-- **Distinct-block branch nesting.** If `H` is a block of `G`, `u ∈ H` satisfies
`H' ⊆ branchComponent G H u`, and `u' ∈ H'` satisfies `H ⊆ branchComponent G H' u'`, then for
every `v ∈ H` with `v ≠ u`, `branchComponent G H v ⊂ branchComponent G H' u'`. -/
theorem IsBlock.branchComponent_ssubset_of_ne (hH : G.IsBlock H)
    (hu : u ∈ H) (hsubH' : H' ⊆ branchComponent G H u)
    (hu' : u' ∈ H') (hsubH : H ⊆ branchComponent G H' u') (hv : v ∈ H) (hvu : v ≠ u) :
    branchComponent G H v ⊂ branchComponent G H' u' := by
  classical
  refine ⟨fun x hx ↦ ?_, fun hsup ↦ ?_⟩
  · obtain ⟨p, hp⟩ := mem_branchComponent_iff.mp hx
    obtain ⟨q, hq⟩ := mem_branchComponent_iff.mp (hsubH hv)
    refine mem_branchComponent_iff.mpr ⟨q.append p, fun z hz ↦ ?_⟩
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with hzq | hzp
    · exact hq z hzq
    · refine Set.mem_insert_of_mem _ fun hzH' ↦ ?_
      have hzp_mem : z ∈ branchComponent G H v := mem_branchComponent_iff.mpr ⟨p.takeUntil z hzp,
        fun y hy ↦ hp y (Walk.support_takeUntil_subset_support _ hzp hy)⟩
      exact Set.disjoint_left.mp
        ((IsBlock.hasNoExternalBypass hH).disjoint_branchComponent hv hu hvu)
        hzp_mem (hsubH' hzH')
  · have hu'_not : u' ∉ branchComponent G H v := fun hu'v ↦
      Set.disjoint_left.mp ((IsBlock.hasNoExternalBypass hH).disjoint_branchComponent hv hu hvu)
        hu'v (hsubH' hu')
    exact hu'_not (hsup (self_mem_branchComponent G H' u'))

/-- Cardinality form of `PaperLib.SimpleGraph.IsBlock.branchComponent_ssubset_of_ne` on finite
vertex types. -/
theorem IsBlock.ncard_branchComponent_lt_of_ne [Finite V] (hH : G.IsBlock H)
    (hu : u ∈ H) (hsubH' : H' ⊆ branchComponent G H u)
    (hu' : u' ∈ H') (hsubH : H ⊆ branchComponent G H' u') (hv : v ∈ H) (hvu : v ≠ u) :
    (branchComponent G H v).ncard < (branchComponent G H' u').ncard :=
  Set.ncard_lt_ncard (IsBlock.branchComponent_ssubset_of_ne hH hu hsubH' hu' hsubH hv hvu)
    (Set.toFinite _)

end BranchNesting

section ConcreteWitnesses

/-- `twoTriangleCactus` is a block graph because it is a cactus graph all of whose cycles have
length `3`. -/
theorem isBlockGraph_twoTriangleCactus_of_cactus : IsBlockGraph twoTriangleCactus := by
  refine IsCactus.isBlockGraph_of_forall_cycle_length_le_three isCactus_twoTriangleCactus
    fun u c hc ↦ ?_
  have hcb := IsCactus.isCycleBlock_support_of_isCycle isCactus_twoTriangleCactus hc
  have hlen : c.length = ({x | x ∈ c.support}).ncard :=
    (Walk.IsCycle.ncard_support_eq_length hc).symm
  have hc3 : ({x | x ∈ c.support}).ncard = 3 := by
    have huni := isUniformCactus_twoTriangleCactus.2.2 _ hcb.1
    exact IsCycleBlock.ncard_eq huni
  omega

/-- `twoSquareCactus` is not a block graph (its `C_4` blocks are not cliques). -/
theorem not_isBlockGraph_twoSquareCactus : ¬IsBlockGraph twoSquareCactus := by
  intro h
  have hB : twoSquareCactus.IsBlock (attachRightSet (0 : Fin 4) (Fin 3)) := by
    rw [twoSquareCactus_def,
      isBlock_attachGraph_iff connected_cycleGraph_four
        (connected_induce_attachSquare (cycleGraph 4) 0)
        (not_isCutVertex_induce_attachSquare (cycleGraph 4) 0)]
    exact Or.inl rfl
  have hadj : twoSquareCactus.Adj (Sum.inl (0 : Fin 4)) (Sum.inr (1 : Fin 3)) :=
    h.isClique_of_isBlock hB (by simp) (by simp) (by simp)
  rw [twoSquareCactus_def, attachGraph_adj_inl_inr] at hadj
  simp at hadj

/-- Branch-nesting witness on `twoSquareCactus`: the left `C_4` block `H = Sum.inl '' Set.univ`
and the right `C_4` block `H' = attachRightSet 0 (Fin 3)` meet at `Sum.inl 0`, and for
`v = Sum.inl 1 ∈ H`, `branchComponent twoSquareCactus H (Sum.inl 1)` is a proper subset of
`branchComponent twoSquareCactus H' (Sum.inl 0)`. -/
private theorem twoSquareCactus_branch_nesting_witness :
    let H : Set (Fin 4 ⊕ Fin 3) := Sum.inl '' Set.univ
    let H' : Set (Fin 4 ⊕ Fin 3) := attachRightSet (0 : Fin 4) (Fin 3)
    branchComponent twoSquareCactus H (Sum.inl 1) ⊂
      branchComponent twoSquareCactus H' (Sum.inl 0) := by
  intro H H'
  have hB_H : twoSquareCactus.IsBlock H := by
    rw [twoSquareCactus_def,
      isBlock_attachGraph_iff connected_cycleGraph_four
        (connected_induce_attachSquare (cycleGraph 4) 0)
        (not_isCutVertex_induce_attachSquare (cycleGraph 4) 0)]
    exact Or.inr ⟨Set.univ, isBlock_cycleGraph_four_iff.mpr rfl, rfl⟩
  have hB_H' : twoSquareCactus.IsBlock H' := by
    rw [twoSquareCactus_def,
      isBlock_attachGraph_iff connected_cycleGraph_four
        (connected_induce_attachSquare (cycleGraph 4) 0)
        (not_isCutVertex_induce_attachSquare (cycleGraph 4) 0)]
    exact Or.inl rfl
  have hne : H ≠ H' := by
    intro h
    have h1 : Sum.inl (1 : Fin 4) ∈ H' := h ▸ ⟨1, Set.mem_univ _, rfl⟩
    simp [H'] at h1
  have hu : Sum.inl (0 : Fin 4) ∈ H := ⟨0, Set.mem_univ _, rfl⟩
  have hu' : Sum.inl (0 : Fin 4) ∈ H' := by simp [H']
  have hsubH' : H' ⊆ branchComponent twoSquareCactus H (Sum.inl 0) :=
    IsBlock.subset_branchComponent_of_mem_of_ne hB_H hB_H' hne.symm hu hu'
  have hsubH : H ⊆ branchComponent twoSquareCactus H' (Sum.inl 0) :=
    IsBlock.subset_branchComponent_of_mem_of_ne hB_H' hB_H hne hu' hu
  exact IsBlock.branchComponent_ssubset_of_ne hB_H hu hsubH' hu' hsubH
    ⟨1, Set.mem_univ _, rfl⟩ (by simp)

end ConcreteWitnesses

end PaperLib.SimpleGraph
