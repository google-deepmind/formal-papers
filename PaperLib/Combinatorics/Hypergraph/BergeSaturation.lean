module

public import PaperLib.Combinatorics.Hypergraph.Berge
public import PaperLib.Probability.Combinatorics.FreeProcess.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import PaperLib.Combinatorics.Hypergraph.BergeTreeDegeneracy
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases

/-!
# Linear Berge Saturation Bounds for Graphs, Tree-Component Graphs, and High Vertex Cover

This module establishes the `k = 2` bridge between `2`-uniform Berge saturation and classical
simple-graph saturation (`SimpleGraph.saturationNumber`), together with three fundamental linear
saturation theorems `sat_k(n, Berge-F) = O(n)`:

1. **Star-like acyclicity criterion** (`SimpleGraph.isAcyclic_of_forall_adj_eq_left`): any simple
   graph in which every edge has a common endpoint `x₀` is acyclic.
2. **Graph saturation bridge and Kászonyi–Tuza (1986) theorem**: `2`-uniform Berge copies and
   Berge saturation coincide with `SimpleGraph.Free` and `SimpleGraph.IsSaturated`
   (`SimpleGraph.isSaturated_toUniformHypergraph_iff`,
   `TauCeti.UniformHypergraph.bergeSaturationNumber_two_eq_simpleGraph_saturationNumber`),
   yielding `sat(n, F) = O(n)` (`SimpleGraph.saturationNumber_isBigO`) and
   `sat_2(n, Berge-F) = O(n)` (`TauCeti.UniformHypergraph.bergeSaturationNumber_two_isBigO`) for
   every finite graph `F ≠ ⊥`.
3. **Tree-component linear bound**: for `2 ≤ k`, if a finite graph `F` has a nontrivial acyclic
   connected component, then `sat_k(n, Berge-F) = O(n)`
   (`TauCeti.UniformHypergraph.bergeSaturationNumber_isBigO_of_exists_tree_component`, with
   wrapper `bergeSaturationNumber_isBigO_of_exists_acyclic_support_component` for all `k`).
4. **Vertex-cover linear bound**: for `3 ≤ k`, if `k + 1 ≤ F.vertexCoverNum`, then
   `sat_k(n, Berge-F) = O(n)`
   (`TauCeti.UniformHypergraph.bergeSaturationNumber_isBigO_of_vertexCoverNum_ge`).
5. **Non-vacuity witnesses**
   (`TauCeti.UniformHypergraph.exists_nontrivial_bergeSaturation_witnesses`).

## Main declarations

- `SimpleGraph.isAcyclic_of_forall_adj_eq_left`
- `TauCeti.UniformHypergraph.containsBerge_two_iff_not_free`
- `SimpleGraph.containsBerge_toUniformHypergraph_iff`,
  `SimpleGraph.isBergeFree_toUniformHypergraph_iff`,
  `SimpleGraph.isSaturated_toUniformHypergraph_iff`,
  `SimpleGraph.saturationNumber_eq_bergeSaturationNumber_two`,
  `SimpleGraph.saturationNumber_isBigO`
- `TauCeti.UniformHypergraph.bergeSaturationNumber_two_eq_simpleGraph_saturationNumber`,
  `TauCeti.UniformHypergraph.bergeSaturationNumber_two_isBigO`,
  `TauCeti.UniformHypergraph.bergeSaturationNumber_isBigO_of_exists_tree_component`,
  `TauCeti.UniformHypergraph.bergeSaturationNumber_isBigO_of_exists_acyclic_support_component`,
  `TauCeti.UniformHypergraph.bergeSaturationNumber_isBigO_of_vertexCoverNum_ge`,
  `TauCeti.UniformHypergraph.exists_nontrivial_bergeSaturation_witnesses`

## References

* Tianying Xie, *A linear upper bound for Berge saturation numbers*, arXiv:2610.11409 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

section StarAcyclic

/-- Any simple graph in which every edge is incident to a fixed vertex `x₀` is acyclic. -/
theorem isAcyclic_of_forall_adj_eq_left {V : Type*} {G : SimpleGraph V} {x₀ : V}
    (h : ∀ ⦃u v : V⦄, G.Adj u v → u = x₀ ∨ v = x₀) : G.IsAcyclic := by
  rw [isAcyclic_iff_forall_not_isCycle]
  intro v p hp
  have hlen : 3 ≤ p.length := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2
  have h01 := h (p.adj_getVert_succ (by omega : 0 < p.length))
  have h12 := h (p.adj_getVert_succ (by omega : 1 < p.length))
  have h23 := h (p.adj_getVert_succ (by omega : 2 < p.length))
  have hinj1 := hp.getVert_injOn
  have hinj0 := hp.getVert_injOn'
  by_cases hx1 : p.getVert 1 = x₀
  · rcases h23 with hx2 | hx3
    · have h12eq : (1 : ℕ) = 2 :=
        hinj1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (hx1.trans hx2.symm)
      omega
    · have h13eq : (1 : ℕ) = 3 :=
        hinj1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (hx1.trans hx3.symm)
      omega
  · have hx0 : p.getVert 0 = x₀ := h01.resolve_right hx1
    have hx2 : p.getVert 2 = x₀ := h12.resolve_left hx1
    have h02eq : (0 : ℕ) = 2 :=
      hinj0 (show (0 : ℕ) < p.length by omega)
        (show (2 : ℕ) < p.length by omega) (hx0.trans hx2.symm)
    omega

end StarAcyclic

end SimpleGraph

namespace TauCeti.UniformHypergraph

section TwoUniformContainsBridge

/-- A `2`-uniform hypergraph `H` contains a Berge copy of `F` iff a simple graph `G` with the
same edge pairs contains a copy of `F`. -/
theorem containsBerge_two_iff_not_free {V W : Type*} [DecidableEq V]
    {H : UniformHypergraph 2 V} {G : SimpleGraph V}
    (h : ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ {u, v} ∈ H.edges) {F : SimpleGraph W} :
    H.ContainsBerge F ↔ ¬ F.Free G := by
  classical
  rw [containsBerge_iff, SimpleGraph.not_free]
  constructor
  · rintro ⟨b⟩
    refine ⟨⟨⟨b.toVert, fun {u v} huv ↦ ?_⟩, b.toVert.injective⟩⟩
    refine (h (b.toVert u) (b.toVert v)).mpr ⟨?_, ?_⟩
    · exact fun hEq ↦ F.ne_of_adj huv (b.toVert.injective hEq)
    · let e : F.edgeSet := ⟨s(u, v), F.mem_edgeSet.mpr huv⟩
      have hecard : #(b.toEdge e).val = 2 := H.edge_card _ (b.toEdge e).property
      have hmemu : b.toVert u ∈ (b.toEdge e).val := b.mem_toEdge e (by simp [e])
      have hmemv : b.toVert v ∈ (b.toEdge e).val := b.mem_toEdge e (by simp [e])
      have hne : b.toVert u ≠ b.toVert v := fun hEq ↦ F.ne_of_adj huv (b.toVert.injective hEq)
      have hsub : {b.toVert u, b.toVert v} ⊆ (b.toEdge e).val := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact hmemu
        · rw [mem_singleton.mp hx']; exact hmemv
      have hEq : {b.toVert u, b.toVert v} = (b.toEdge e).val :=
        eq_of_subset_of_card_le hsub (by rw [card_pair hne, hecard])
      rw [hEq]
      exact (b.toEdge e).property
  · rintro ⟨c⟩
    refine ⟨{ toVert := c.toEmbedding
              toEdge := ⟨fun e ↦ ⟨e.val.toFinset.map c.toEmbedding, ?_⟩, ?_⟩
              mem_toEdge := fun e w hw ↦ mem_map.mpr ⟨w, Sym2.mem_toFinset.mpr hw, rfl⟩ }⟩
    · rcases e with ⟨e, he⟩
      refine Sym2.ind (fun u v huv ↦ ?_) e he
      have hadj : G.Adj (c u) (c v) := c.toHom.map_rel (F.mem_edgeSet.mp huv)
      have hpair := ((h (c u) (c v)).mp hadj).2
      rw [Sym2.toFinset_mk_eq, map_insert, map_singleton]
      exact hpair
    · intro e₁ e₂ hEq
      have h1 : e₁.val.toFinset = e₂.val.toFinset :=
        Finset.map_injective c.toEmbedding (Subtype.mk.inj hEq)
      rcases e₁ with ⟨e₁, he₁⟩
      rcases e₂ with ⟨e₂, he₂⟩
      refine Subtype.ext ?_
      refine Sym2.ind (fun a b _ ↦ Sym2.ind (fun c' d hcd h1' ↦ ?_) e₂ he₂) e₁ he₁ h1
      simp only [Sym2.toFinset_mk_eq] at h1'
      rw [Sym2.eq_iff]
      have hne : c' ≠ d := F.ne_of_adj (F.mem_edgeSet.mp hcd)
      have hc' : c' ∈ ({a, b} : Finset W) := by rw [h1']; simp
      have hd : d ∈ ({a, b} : Finset W) := by rw [h1']; simp
      simp only [mem_insert, mem_singleton] at hc' hd
      rcases hc' with rfl | rfl <;> rcases hd with rfl | rfl
      · exact (hne rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hne rfl).elim

end TwoUniformContainsBridge

end TauCeti.UniformHypergraph

namespace SimpleGraph

section TwoUniformBridge

private def twoUniformToSimpleGraph {V : Type*} [DecidableEq V]
    (H : TauCeti.UniformHypergraph 2 V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ {u, v} ∈ H.edges
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma twoUniformToSimpleGraph_toUniformHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (H : TauCeti.UniformHypergraph 2 V) [DecidableRel (twoUniformToSimpleGraph H).Adj] :
    (twoUniformToSimpleGraph H).toUniformHypergraph = H := by
  apply TauCeti.UniformHypergraph.ext
  ext e
  rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff]
  constructor
  · rintro ⟨hclique, hcard⟩
    rcases card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
    exact (hclique (by simp) (by simp) huv).2
  · intro he
    have hcard := H.edge_card e he
    rcases card_eq_two.mp hcard with ⟨u, v, huv, rfl⟩
    refine ⟨fun a ha b hb hab ↦ ?_, hcard⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact ⟨hab, he⟩
    · exact ⟨hab, by rw [pair_comm]; exact he⟩
    · exact (hab rfl).elim

private lemma card_edges_toUniformHypergraph_eq_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #G.toUniformHypergraph.edges = G.edgeSet.ncard := by
  have hcard : #G.toUniformHypergraph.edges = #G.edgeFinset := by
    symm
    refine Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      refine Sym2.ind (fun u v huv ↦ ?_) e he
      simpa [Sym2.toFinset_mk_eq] using SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr huv
    · intro e₁ he₁ e₂ he₂ hEq
      rw [SimpleGraph.mem_edgeFinset] at he₁ he₂
      refine Sym2.ind (fun a b _ ↦ Sym2.ind (fun c d hcd hEq' ↦ ?_) e₂ he₂) e₁ he₁ hEq
      simp only [Sym2.toFinset_mk_eq] at hEq'
      rw [Sym2.eq_iff]
      have hc : c ∈ ({a, b} : Finset V) := by rw [hEq']; simp
      have hd : d ∈ ({a, b} : Finset V) := by rw [hEq']; simp
      have hne : c ≠ d := G.ne_of_adj hcd
      simp only [mem_insert, mem_singleton] at hc hd
      rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
      · exact (hne rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact (hne rfl).elim
    · intro e he
      rcases card_eq_two.mp (G.toUniformHypergraph.edge_card e he) with ⟨u, v, _, rfl⟩
      refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr
        (SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he), by simp [Sym2.toFinset_mk_eq]⟩
  rw [hcard, ← Set.coe_toFinset G.edgeSet, Set.ncard_coe_finset, SimpleGraph.edgeFinset]

private lemma insertEdge_toUniformHypergraph_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : u ≠ v)
    [DecidableRel (G ⊔ fromEdgeSet {s(u, v)}).Adj] :
    G.toUniformHypergraph.insertEdge {u, v} (card_pair huv) =
      (G ⊔ fromEdgeSet {s(u, v)}).toUniformHypergraph := by
  apply TauCeti.UniformHypergraph.ext
  ext e
  simp only [TauCeti.UniformHypergraph.mem_insertEdge_edges_iff,
    SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff]
  constructor
  · rintro (rfl | ⟨hclique, hcard⟩)
    · refine ⟨fun a ha b hb hab ↦ ?_, card_pair huv⟩
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact Or.inr ⟨Set.mem_singleton _, hab⟩
      · exact Or.inr ⟨by rw [Sym2.eq_swap]; exact Set.mem_singleton _, hab⟩
      · exact (hab rfl).elim
    · exact ⟨fun a ha b hb hab ↦ Or.inl (hclique ha hb hab), hcard⟩
  · rintro ⟨hclique, hcard⟩
    rcases card_eq_two.mp hcard with ⟨a, b, hab, rfl⟩
    rcases hclique (by simp) (by simp) hab with hG | hsing
    · exact Or.inr ⟨fun x hx y hy hxy ↦ by
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hG
        · exact hG.symm
        · exact (hxy rfl).elim, card_pair hab⟩
    · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hsing
      left
      rcases hsing.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact pair_comm _ _

/-- A `2`-uniformization `G.toUniformHypergraph` contains a Berge copy of `F` iff `G` contains a
copy of `F`. -/
theorem containsBerge_toUniformHypergraph_iff {V W : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {F : SimpleGraph W} :
    G.toUniformHypergraph.ContainsBerge F ↔ ¬ F.Free G :=
  TauCeti.UniformHypergraph.containsBerge_two_iff_not_free fun u v ↦ by
    rw [SimpleGraph.insert_mem_toUniformHypergraph_edges]
    exact ⟨fun h ↦ ⟨G.ne_of_adj h, h⟩, And.right⟩

/-- A `2`-uniformization `G.toUniformHypergraph` is Berge-`F`-free iff `G` is `F`-free. -/
theorem isBergeFree_toUniformHypergraph_iff {V W : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {F : SimpleGraph W} :
    G.toUniformHypergraph.IsBergeFree F ↔ F.Free G := by
  rw [TauCeti.UniformHypergraph.isBergeFree_iff, containsBerge_toUniformHypergraph_iff, not_not]

/-- A `2`-uniformization `G.toUniformHypergraph` is Berge-`F`-saturated iff `G` is
`F`-saturated. -/
theorem isSaturated_toUniformHypergraph_iff {V W : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {F : SimpleGraph W} :
    G.toUniformHypergraph.IsBergeSaturated F ↔ F.IsSaturated G := by
  classical
  rw [TauCeti.UniformHypergraph.isBergeSaturated_iff, isBergeFree_toUniformHypergraph_iff,
    SimpleGraph.isSaturated_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hsat
    rw [Set.eq_empty_iff_forall_notMem]
    intro e he
    rw [SimpleGraph.mem_openEdgeSet] at he
    rcases he with ⟨heTop, heG, hFree⟩
    refine Sym2.ind (fun u v hne hnot hF ↦ ?_) e heTop heG hFree
    have huv : u ≠ v := (⊤ : SimpleGraph V).mem_edgeSet.mp hne
    have hnotE : {u, v} ∉ G.toUniformHypergraph.edges := by
      rw [SimpleGraph.insert_mem_toUniformHypergraph_edges]
      exact fun hadj ↦ hnot (G.mem_edgeSet.mpr hadj)
    have hC := hsat {u, v} (card_pair huv) hnotE
    rw [insertEdge_toUniformHypergraph_eq G huv, containsBerge_toUniformHypergraph_iff] at hC
    exact hC hF
  · intro hemp e he hnotE
    rcases card_eq_two.mp he with ⟨u, v, huv, rfl⟩
    have hnotG : s(u, v) ∉ G.edgeSet := fun hadj ↦
      hnotE (SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr (G.mem_edgeSet.mp hadj))
    have hnotOpen : s(u, v) ∉ (⊤ : SimpleGraph V).openEdgeSet F G := by
      rw [hemp]; exact Set.notMem_empty _
    rw [SimpleGraph.mem_openEdgeSet] at hnotOpen
    push Not at hnotOpen
    have hnotFree : ¬ F.Free (G ⊔ fromEdgeSet {s(u, v)}) := by
      rw [SimpleGraph.not_free]
      exact hnotOpen ((⊤ : SimpleGraph V).mem_edgeSet.mpr huv) hnotG
    rw [insertEdge_toUniformHypergraph_eq G huv, containsBerge_toUniformHypergraph_iff]
    exact hnotFree

/-- The `2`-uniform Berge saturation number `bergeSaturationNumber 2 n F` equals the classical
simple-graph saturation number `SimpleGraph.saturationNumber n F` unconditionally. -/
theorem saturationNumber_eq_bergeSaturationNumber_two (n : ℕ) {W : Type*} (F : SimpleGraph W) :
    SimpleGraph.saturationNumber n F = TauCeti.UniformHypergraph.bergeSaturationNumber 2 n F := by
  classical
  rw [SimpleGraph.saturationNumber_def, SimpleGraph.hostSaturationNumber_def,
    TauCeti.UniformHypergraph.bergeSaturationNumber_def]
  congr 1
  ext m
  simp only [Set.mem_image, Set.mem_ofPred_eq, SimpleGraph.isHostSaturated_top_iff]
  constructor
  · rintro ⟨G, hsat, rfl⟩
    refine ⟨G.toUniformHypergraph, (isSaturated_toUniformHypergraph_iff G).mpr hsat, ?_⟩
    exact card_edges_toUniformHypergraph_eq_ncard G
  · rintro ⟨H, hsat, rfl⟩
    let G := twoUniformToSimpleGraph H
    have hHG : G.toUniformHypergraph = H := twoUniformToSimpleGraph_toUniformHypergraph H
    refine ⟨G, (isSaturated_toUniformHypergraph_iff G).mp (hHG ▸ hsat), ?_⟩
    rw [← card_edges_toUniformHypergraph_eq_ncard G, hHG]

end TwoUniformBridge

section KaszonyiTuza

/-- **Kászonyi–Tuza (1986)**: for every finite simple graph `F ≠ ⊥`, `sat(n, F) = O(n)`. -/
theorem saturationNumber_isBigO {W : Type*} [Finite W] {F : SimpleGraph W} (hF : F ≠ ⊥) :
    (fun n ↦ (SimpleGraph.saturationNumber n F : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let ℐ : Finset (Finset W) := univ.filter (fun s : Finset W ↦ F.IsIndepSet (s : Set W))
  have h0_mem : (∅ : Finset W) ∈ ℐ :=
    mem_filter.mpr ⟨mem_univ _, by simp [SimpleGraph.IsIndepSet]⟩
  obtain ⟨I, hI_mem, hI_max⟩ := exists_max_image ℐ card ⟨∅, h0_mem⟩
  have hI_indep : F.IsIndepSet (I : Set W) := (mem_filter.mp hI_mem).2
  have hI_max' : ∀ J : Finset W, F.IsIndepSet (J : Set W) → #J ≤ #I :=
    fun J hJ ↦ hI_max J (mem_filter.mpr ⟨mem_univ J, hJ⟩)
  have hI_ne_univ : I ≠ univ := by
    intro hEq
    apply hF
    ext a b
    simp only [SimpleGraph.bot_adj, iff_false]
    intro hab
    have hI_univ : F.IsIndepSet (Set.univ : Set W) := by simpa [hEq] using hI_indep
    exact F.isIndepSet_iff.mp hI_univ (Set.mem_univ a) (Set.mem_univ b) (F.ne_of_adj hab) hab
  have hcompl_ne : (univ \ I).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    apply hI_ne_univ
    refine eq_univ_iff_forall.mpr fun w ↦ by_contra fun hw ↦ ?_
    have hmem : w ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ w, hw⟩
    rw [hemp] at hmem
    exact notMem_empty w hmem
  obtain ⟨x₀, hx₀_mem⟩ := hcompl_ne
  have hx₀_notI : x₀ ∉ I := (mem_sdiff.mp hx₀_mem).2
  let U₀ : Finset W := (univ \ I).erase x₀
  let u : ℕ := #U₀
  let N₀ : Finset W := F.neighborFinset x₀ ∩ I
  let d₀ : ℕ := #N₀
  have hd₀_pos : 1 ≤ d₀ := by
    by_contra! hd₀
    have hemp : N₀ = ∅ := card_eq_zero.mp (by omega)
    have hins_indep : F.IsIndepSet ((insert x₀ I : Finset W) : Set W) := by
      rw [F.isIndepSet_iff]
      intro a ha b hb hab
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact (hab (ha.trans hb.symm)).elim
      · intro hadj
        have hmem : b ∈ N₀ :=
          mem_inter.mpr ⟨(F.mem_neighborFinset x₀ b).mpr (ha ▸ hadj), hb⟩
        rw [hemp] at hmem; exact notMem_empty b hmem
      · intro hadj
        have hmem : a ∈ N₀ :=
          mem_inter.mpr ⟨(F.mem_neighborFinset x₀ a).mpr (hb ▸ hadj.symm), ha⟩
        rw [hemp] at hmem; exact notMem_empty a hmem
      · exact hI_indep ha hb hab
    have hle := hI_max' (insert x₀ I) hins_indep
    rw [card_insert_of_notMem hx₀_notI] at hle
    omega
  have hu_eq : u + #I + 1 = Fintype.card W := by
    have hcard_sdiff : #(univ \ I) = Fintype.card W - #I := by
      rw [card_sdiff_of_subset (subset_univ I), card_univ]
    have hcard_U₀ : #U₀ = #(univ \ I) - 1 := card_erase_of_mem hx₀_mem
    have hleI : #I < Fintype.card W := by
      rw [← card_univ]; exact card_lt_card (ssubset_univ_iff.mpr hI_ne_univ)
    dsimp [u]; omega
  have hd₀_le : d₀ ≤ #I := card_le_card inter_subset_right
  have hud₀_le : u + d₀ ≤ Fintype.card W := by omega
  refine Asymptotics.IsBigO.of_bound (Fintype.card W : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop (Fintype.card W)] with n hn
  let U : Finset (Fin n) := univ.filter (fun v : Fin n ↦ v.val < u)
  let R : Finset (Fin n) := univ \ U
  have hU_card : #U = u := by
    refine card_eq_of_bijective (fun i hi ↦ ⟨i, by omega⟩) ?_ ?_ ?_
    · intro a ha; exact ⟨a.val, (mem_filter.mp ha).2, Fin.ext rfl⟩
    · intro i hi; exact mem_filter.mpr ⟨mem_univ _, hi⟩
    · intro i j _ _ hEq; exact congrArg Fin.val hEq
  have hR_card : #R = n - u := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, hU_card]
  have hR_ge : #I + 1 ≤ #R := by omega
  let G₀ : SimpleGraph (Fin n) :=
    { Adj := fun x y ↦ x ≠ y ∧ (x ∈ U ∨ y ∈ U)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hG₀_free : F.Free G₀ := by
    intro ⟨φ⟩
    let J : Finset W := univ.filter (fun w ↦ φ w ∈ R)
    have hJ_indep : F.IsIndepSet (J : Set W) := by
      rw [F.isIndepSet_iff]
      intro a ha b hb _ hadj
      simp only [mem_coe, mem_filter, mem_univ, true_and, J] at ha hb
      rcases (φ.toHom.map_rel hadj).2 with h1 | h2
      · exact (mem_sdiff.mp ha).2 h1
      · exact (mem_sdiff.mp hb).2 h2
    have hJ_le : #J ≤ #I := hI_max' J hJ_indep
    have hcompl_card : u + 1 ≤ #(univ \ J) := by
      rw [card_sdiff_of_subset (subset_univ J), card_univ]; omega
    have himg_sub : (univ \ J).image φ ⊆ U := by
      intro v hv
      rcases mem_image.mp hv with ⟨w, hw, rfl⟩
      have hnotR : φ w ∉ R := fun hR ↦ (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _, hR⟩)
      by_contra hnotU
      exact hnotR (mem_sdiff.mpr ⟨mem_univ _, hnotU⟩)
    have hle_U := (card_le_card himg_sub).trans_eq hU_card
    have hcard_img : #((univ \ J).image φ) = #(univ \ J) :=
      card_image_of_injective _ fun _ _ h ↦ φ.injective h
    rw [hcard_img] at hle_U
    omega
  obtain ⟨G, hG₀_le, hG_sat⟩ :=
    SimpleGraph.exists_isHostSaturated_ge (H := (⊤ : SimpleGraph (Fin n)))
      (le_top : G₀ ≤ ⊤) hG₀_free
  have hG_free : F.Free G := hG_sat.2.1
  have hdegR : ∀ r ∈ R, #(G.neighborFinset r ∩ R) < d₀ := by
    intro r hr
    by_contra! hd
    obtain ⟨A, hA_sub, hA_card⟩ := exists_subset_card_eq hd
    have hr_notA : r ∉ A :=
      fun hrA ↦ (G.notMem_neighborFinset_self r) (mem_inter.mp (hA_sub hrA)).1
    have hA_subR : A ⊆ R := hA_sub.trans inter_subset_right
    let B : Finset (Fin n) := R \ insert r A
    have hB_card : #I - d₀ ≤ #B := by
      have hins_sub : insert r A ⊆ R := insert_subset_iff.mpr ⟨hr, hA_subR⟩
      have hins_card : #(insert r A) = d₀ + 1 := by
        rw [card_insert_of_notMem hr_notA, hA_card]
      rw [card_sdiff_of_subset hins_sub, hins_card]
      omega
    have hU₀_card : Fintype.card U₀ = Fintype.card U := by simp [u, hU_card]
    obtain ⟨fU⟩ := Function.Embedding.nonempty_of_card_le (le_of_eq hU₀_card)
    have hN₀_card : Fintype.card N₀ ≤ Fintype.card A := by simp [d₀, hA_card]
    obtain ⟨fN⟩ := Function.Embedding.nonempty_of_card_le hN₀_card
    let I₀ : Finset W := I \ F.neighborFinset x₀
    have hI₀_card : Fintype.card I₀ ≤ Fintype.card B := by
      have hI₀_eq : #I₀ = #I - d₀ := by
        have hsum := card_sdiff_add_card_inter I (F.neighborFinset x₀)
        rw [inter_comm] at hsum
        dsimp [I₀, d₀, N₀]
        omega
      simpa [hI₀_eq] using hB_card
    obtain ⟨fI⟩ := Function.Embedding.nonempty_of_card_le hI₀_card
    let φFun : W → Fin n := fun w ↦
      if hwU : w ∈ U₀ then (fU ⟨w, hwU⟩).val
      else if w = x₀ then r
      else if hwN : w ∈ N₀ then (fN ⟨w, hwN⟩).val
      else if hwI : w ∈ I₀ then (fI ⟨w, hwI⟩).val
      else r
    have hφ_U : ∀ {w} (hw : w ∈ U₀), φFun w = (fU ⟨w, hw⟩).val := fun hw ↦ by
      dsimp [φFun]; split_ifs; rfl
    have hφ_x0 : φFun x₀ = r := by
      have hx₀U : x₀ ∉ U₀ := fun h ↦ (mem_erase.mp h).1 rfl
      dsimp [φFun]; split_ifs with hx <;> first | rfl | exact absurd rfl hx
    have hφ_N : ∀ {w} (hwU : w ∉ U₀) (hwx : w ≠ x₀) (hwN : w ∈ N₀),
        φFun w = (fN ⟨w, hwN⟩).val := fun hwU hwx hwN ↦ by
      dsimp [φFun]; split_ifs; rfl
    have hφ_I : ∀ {w} (hwU : w ∉ U₀) (hwx : w ≠ x₀) (hwN : w ∉ N₀) (hwI : w ∈ I₀),
        φFun w = (fI ⟨w, hwI⟩).val := fun hwU hwx hwN hwI ↦ by
      dsimp [φFun]; split_ifs; rfl
    have hmem_of_not : ∀ {w : W}, w ∉ U₀ → w ≠ x₀ → w ∉ N₀ → w ∈ I₀ := by
      intro w hwU hwx hwN
      have hwI : w ∈ I := by
        by_contra hnotI
        exact hwU (mem_erase.mpr ⟨hwx, mem_sdiff.mpr ⟨mem_univ _, hnotI⟩⟩)
      exact mem_sdiff.mpr ⟨hwI, fun hnb ↦ hwN (mem_inter.mpr ⟨hnb, hwI⟩)⟩
    have hpiece_U : ∀ {w} (hw : w ∈ U₀), φFun w ∈ U := fun hw ↦ by
      rw [hφ_U hw]; exact (fU _).property
    have hpiece_R : ∀ {w}, w ∉ U₀ → φFun w ∈ R := by
      intro w hwU
      by_cases hwx : w = x₀
      · subst hwx; rw [hφ_x0]; exact hr
      · by_cases hwN : w ∈ N₀
        · rw [hφ_N hwU hwx hwN]; exact hA_subR (fN _).property
        · have hwI := hmem_of_not hwU hwx hwN
          rw [hφ_I hwU hwx hwN hwI]
          exact (mem_sdiff.mp (fI _).property).1
    have hφ_inj : Function.Injective φFun := by
      intro w₁ w₂ hEq
      by_cases h1U : w₁ ∈ U₀ <;> by_cases h2U : w₂ ∈ U₀
      · rw [hφ_U h1U, hφ_U h2U] at hEq
        exact congrArg Subtype.val (fU.injective (Subtype.ext hEq))
      · exfalso
        have hU1 := hpiece_U h1U
        rw [hEq] at hU1
        exact (mem_sdiff.mp (hpiece_R h2U)).2 hU1
      · exfalso
        have hU2 := hpiece_U h2U
        rw [← hEq] at hU2
        exact (mem_sdiff.mp (hpiece_R h1U)).2 hU2
      · by_cases h1x : w₁ = x₀ <;> by_cases h2x : w₂ = x₀
        · exact h1x.trans h2x.symm
        · exfalso
          rw [h1x, hφ_x0] at hEq
          by_cases h2N : w₂ ∈ N₀
          · rw [hφ_N h2U h2x h2N] at hEq
            exact hr_notA (hEq ▸ (fN _).property)
          · have h2I := hmem_of_not h2U h2x h2N
            rw [hφ_I h2U h2x h2N h2I] at hEq
            exact (mem_sdiff.mp (fI ⟨w₂, h2I⟩).property).2 (hEq ▸ mem_insert_self r A)
        · exfalso
          rw [h2x, hφ_x0] at hEq
          by_cases h1N : w₁ ∈ N₀
          · rw [hφ_N h1U h1x h1N] at hEq
            exact hr_notA (hEq.symm ▸ (fN _).property)
          · have h1I := hmem_of_not h1U h1x h1N
            rw [hφ_I h1U h1x h1N h1I] at hEq
            exact (mem_sdiff.mp (fI ⟨w₁, h1I⟩).property).2 (hEq.symm ▸ mem_insert_self r A)
        · by_cases h1N : w₁ ∈ N₀ <;> by_cases h2N : w₂ ∈ N₀
          · rw [hφ_N h1U h1x h1N, hφ_N h2U h2x h2N] at hEq
            exact congrArg Subtype.val (fN.injective (Subtype.ext hEq))
          · exfalso
            have h2I := hmem_of_not h2U h2x h2N
            rw [hφ_N h1U h1x h1N, hφ_I h2U h2x h2N h2I] at hEq
            exact (mem_sdiff.mp (fI ⟨w₂, h2I⟩).property).2
              (mem_insert_of_mem (hEq ▸ (fN ⟨w₁, h1N⟩).property))
          · exfalso
            have h1I := hmem_of_not h1U h1x h1N
            rw [hφ_I h1U h1x h1N h1I, hφ_N h2U h2x h2N] at hEq
            exact (mem_sdiff.mp (fI ⟨w₁, h1I⟩).property).2
              (mem_insert_of_mem (hEq.symm ▸ (fN ⟨w₂, h2N⟩).property))
          · have h1I := hmem_of_not h1U h1x h1N
            have h2I := hmem_of_not h2U h2x h2N
            rw [hφ_I h1U h1x h1N h1I, hφ_I h2U h2x h2N h2I] at hEq
            exact congrArg Subtype.val (fI.injective (Subtype.ext hEq))
    have hφ_hom : ∀ ⦃w₁ w₂ : W⦄, F.Adj w₁ w₂ → G.Adj (φFun w₁) (φFun w₂) := by
      intro w₁ w₂ hadj
      have hne_φ : φFun w₁ ≠ φFun w₂ := fun hEq ↦ F.ne_of_adj hadj (hφ_inj hEq)
      by_cases h1U : w₁ ∈ U₀
      · exact hG₀_le ⟨hne_φ, Or.inl (hpiece_U h1U)⟩
      · by_cases h2U : w₂ ∈ U₀
        · exact hG₀_le ⟨hne_φ, Or.inr (hpiece_U h2U)⟩
        · have h1_mem : w₁ = x₀ ∨ w₁ ∈ I := by
            by_cases hx : w₁ = x₀
            · exact Or.inl hx
            · refine Or.inr (by_contra fun hnotI ↦ ?_)
              exact h1U (mem_erase.mpr ⟨hx, mem_sdiff.mpr ⟨mem_univ _, hnotI⟩⟩)
          have h2_mem : w₂ = x₀ ∨ w₂ ∈ I := by
            by_cases hx : w₂ = x₀
            · exact Or.inl hx
            · refine Or.inr (by_contra fun hnotI ↦ ?_)
              exact h2U (mem_erase.mpr ⟨hx, mem_sdiff.mpr ⟨mem_univ _, hnotI⟩⟩)
          rcases h1_mem with rfl | h1I <;> rcases h2_mem with rfl | h2I
          · exact (F.ne_of_adj hadj rfl).elim
          · have h2N : w₂ ∈ N₀ := mem_inter.mpr ⟨(F.mem_neighborFinset w₁ w₂).mpr hadj, h2I⟩
            rw [hφ_x0, hφ_N h2U (F.ne_of_adj hadj.symm) h2N]
            exact (G.mem_neighborFinset r _).mp (mem_inter.mp (hA_sub (fN ⟨w₂, h2N⟩).property)).1
          · have h1N : w₁ ∈ N₀ := mem_inter.mpr ⟨(F.mem_neighborFinset w₂ w₁).mpr hadj.symm, h1I⟩
            rw [hφ_N h1U (F.ne_of_adj hadj) h1N, hφ_x0]
            exact ((G.mem_neighborFinset r _).mp (mem_inter.mp (hA_sub
                (fN ⟨w₁, h1N⟩).property)).1).symm
          · exact (hI_indep h1I h2I (F.ne_of_adj hadj) hadj).elim
    exact hG_free ⟨⟨⟨φFun, fun {_ _} h ↦ hφ_hom h⟩, hφ_inj⟩⟩
  have hG_edges : G.edgeSet.ncard ≤ Fintype.card W * n := by
    let E₁ : Finset (Sym2 (Fin n)) := G.edgeFinset.filter (fun e ↦ ∃ v ∈ U, v ∈ e)
    let E₂ : Finset (Sym2 (Fin n)) := G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ R)
    have hE_union : G.edgeFinset ⊆ E₁ ∪ E₂ := by
      intro e he
      refine Sym2.ind (fun x y hxy ↦ ?_) e he
      by_cases hxU : x ∈ U
      · exact mem_union_left _ (mem_filter.mpr ⟨hxy, x, hxU, by simp⟩)
      · by_cases hyU : y ∈ U
        · exact mem_union_left _ (mem_filter.mpr ⟨hxy, y, hyU, by simp⟩)
        · refine mem_union_right _ (mem_filter.mpr ⟨hxy, fun v hv ↦ ?_⟩)
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact mem_sdiff.mpr ⟨mem_univ _, hxU⟩
          · exact mem_sdiff.mpr ⟨mem_univ _, hyU⟩
    have hE₁_sub : E₁ ⊆ U.biUnion (fun x ↦ (G.neighborFinset x).image (fun y ↦ s(x, y))) := by
      intro e he
      rcases mem_filter.mp he with ⟨heG, x, hxU, hxe⟩
      rw [SimpleGraph.mem_edgeFinset] at heG
      refine Sym2.ind (fun a b hab hxe' ↦ ?_) e heG hxe
      rcases Sym2.mem_iff.mp hxe' with rfl | rfl
      · exact mem_biUnion.mpr ⟨x, hxU, mem_image.mpr ⟨b, (G.mem_neighborFinset x b).mpr hab, rfl⟩⟩
      · exact mem_biUnion.mpr
          ⟨x, hxU, mem_image.mpr ⟨a, (G.mem_neighborFinset x a).mpr hab.symm, Sym2.eq_swap⟩⟩
    have hE₂_sub :
        E₂ ⊆ R.biUnion (fun x ↦ (G.neighborFinset x ∩ R).image (fun y ↦ s(x, y))) := by
      intro e he
      rcases mem_filter.mp he with ⟨heG, heR⟩
      rw [SimpleGraph.mem_edgeFinset] at heG
      refine Sym2.ind (fun a b hab heR' ↦ ?_) e heG heR
      exact mem_biUnion.mpr ⟨a, heR' a (by simp),
        mem_image.mpr ⟨b, mem_inter.mpr
          ⟨(G.mem_neighborFinset a b).mpr hab, heR' b (by simp)⟩, rfl⟩⟩
    have hE₁_card : #E₁ ≤ u * n := by
      calc #E₁
          ≤ #(U.biUnion (fun x ↦ (G.neighborFinset x).image (fun y ↦ s(x, y)))) :=
            card_le_card hE₁_sub
        _ ≤ ∑ x ∈ U, #((G.neighborFinset x).image (fun y ↦ s(x, y))) := card_biUnion_le
        _ ≤ ∑ x ∈ U, #(G.neighborFinset x) := sum_le_sum fun _ _ ↦ card_image_le
        _ ≤ ∑ _x ∈ U, n := sum_le_sum fun _ _ ↦
            (card_le_univ _).trans_eq (Fintype.card_fin n)
        _ = u * n := by rw [sum_const, smul_eq_mul, hU_card]
    have hE₂_card : #E₂ ≤ d₀ * n := by
      calc #E₂
          ≤ #(R.biUnion (fun x ↦ (G.neighborFinset x ∩ R).image (fun y ↦ s(x, y)))) :=
            card_le_card hE₂_sub
        _ ≤ ∑ x ∈ R, #((G.neighborFinset x ∩ R).image (fun y ↦ s(x, y))) := card_biUnion_le
        _ ≤ ∑ x ∈ R, #(G.neighborFinset x ∩ R) := sum_le_sum fun _ _ ↦ card_image_le
        _ ≤ ∑ _x ∈ R, d₀ := sum_le_sum fun x hx ↦ (hdegR x hx).le
        _ = #R * d₀ := by rw [sum_const, smul_eq_mul]
        _ ≤ n * d₀ := Nat.mul_le_mul_right d₀ ((card_le_univ R).trans_eq (Fintype.card_fin n))
        _ = d₀ * n := Nat.mul_comm n d₀
    have hG_fin : #G.edgeFinset ≤ Fintype.card W * n := by
      calc #G.edgeFinset
          ≤ #(E₁ ∪ E₂) := card_le_card hE_union
        _ ≤ #E₁ + #E₂ := card_union_le E₁ E₂
        _ ≤ u * n + d₀ * n := Nat.add_le_add hE₁_card hE₂_card
        _ = (u + d₀) * n := (Nat.add_mul u d₀ n).symm
        _ ≤ Fintype.card W * n := Nat.mul_le_mul_right n hud₀_le
    rwa [← Set.coe_toFinset G.edgeSet, Set.ncard_coe_finset]
  have hsat_le : SimpleGraph.saturationNumber n F ≤ Fintype.card W * n := by
    rw [SimpleGraph.saturationNumber_def]
    exact (SimpleGraph.hostSaturationNumber_le_ncard_edgeSet hG_sat).trans hG_edges
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hsat_le

end KaszonyiTuza

end SimpleGraph

namespace TauCeti.UniformHypergraph

section BridgeAndKaszonyiTuza

/-- The `2`-uniform Berge saturation number `bergeSaturationNumber 2 n F` equals the classical
simple-graph saturation number `SimpleGraph.saturationNumber n F` unconditionally. -/
theorem bergeSaturationNumber_two_eq_simpleGraph_saturationNumber (n : ℕ) {W : Type*}
    (F : SimpleGraph W) :
    bergeSaturationNumber 2 n F = SimpleGraph.saturationNumber n F :=
  (SimpleGraph.saturationNumber_eq_bergeSaturationNumber_two n F).symm

/-- **Kászonyi–Tuza (1986)** in `2`-uniform hypergraph form: for every finite simple graph
`F ≠ ⊥`, `sat_2(n, Berge-F) = O(n)`. -/
theorem bergeSaturationNumber_two_isBigO {W : Type*} [Finite W] {F : SimpleGraph W}
    (hF : F ≠ ⊥) :
    (fun n ↦ (bergeSaturationNumber 2 n F : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  simp_rw [bergeSaturationNumber_two_eq_simpleGraph_saturationNumber]
  exact SimpleGraph.saturationNumber_isBigO hF

end BridgeAndKaszonyiTuza

section TreeComponentLinear

/-- **Tree-component linear bound**: for `2 ≤ k`, if a finite simple graph `F` has a nontrivial
acyclic connected component, then `sat_k(n, Berge-F) = O(n)`. -/
theorem bergeSaturationNumber_isBigO_of_exists_tree_component {k : ℕ} {W : Type*} [Finite W]
    (hk : 2 ≤ k) (F : SimpleGraph W) (C : F.ConnectedComponent)
    (hC_acyc : C.toSimpleGraph.IsAcyclic) (hC_ne : C.toSimpleGraph ≠ ⊥) :
    (fun n ↦ (bergeSaturationNumber k n F : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let S₀ : Set W := {w : W | w ∉ C}
  let F₀ : SimpleGraph S₀ := F.induce S₀
  have hC_edge : ∃ u v : C, C.toSimpleGraph.Adj u v := by
    by_contra! hno
    apply hC_ne
    ext a b
    simp [hno a b]
  obtain ⟨u₀, v₀, huv₀⟩ := hC_edge
  have hF_adj₀ : F.Adj u₀.val v₀.val := (C.toSimpleGraph_adj u₀.property v₀.property).mp huv₀
  have hlt_edges : Fintype.card F₀.edgeSet < Fintype.card F.edgeSet := by
    let fE : F₀.edgeSet ↪ F.edgeSet := (SimpleGraph.Copy.induce F S₀).mapEdgeSet
    let e₀ : F.edgeSet := ⟨s(u₀.val, v₀.val), F.mem_edgeSet.mpr hF_adj₀⟩
    have hnot : e₀ ∉ Set.range fE := by
      rintro ⟨⟨e', he'⟩, hEq⟩
      have hmem : u₀.val ∈ (fE ⟨e', he'⟩ : Sym2 W) :=
        (congrArg Subtype.val hEq) ▸ Sym2.mem_mk_left u₀.val v₀.val
      change u₀.val ∈ e'.map (Subtype.val : S₀ → W) at hmem
      rcases Sym2.mem_map.mp hmem with ⟨x, _, hx⟩
      exact x.property (hx ▸ u₀.property)
    exact Fintype.card_lt_of_injective_of_notMem fE fE.injective hnot
  let N₀ : ℕ := Fintype.card (↥S₀ ⊕ F₀.edgeSet × Fin (k - 2))
  let C₁ : ℕ := Fintype.card F₀.edgeSet
  let γ : ℕ := (N₀ + 1 * Fintype.card C).choose (k - 1) + Fintype.card C
  refine bergeSaturationNumber_isBigO_of_extension_degeneracy (by omega : 1 ≤ k) F N₀ 0 C₁ γ
    fun n hn ↦ ?_
  have hcard_le : Fintype.card (↥S₀ ⊕ F₀.edgeSet × Fin (k - 2)) ≤ Fintype.card (Fin n) := by
    simpa [N₀] using hn
  obtain ⟨ι₀⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  let E₀ := expansionHypergraph F₀ k hk
  let H₀ : UniformHypergraph k (Fin n) := E₀.map ι₀
  let Z : Finset (Fin n) := univ.map ι₀
  have hZ_card : #Z = N₀ := by rw [card_map, card_univ]
  have hH₀_card : #H₀.edges = C₁ := by
    rw [card_edges_map, card_edges_expansionHypergraph]
  have hH₀_free : H₀.IsBergeFree F := by
    rw [isBergeFree_iff, containsBerge_iff]
    rintro ⟨b⟩
    have hle := Fintype.card_le_of_injective b.toEdge b.toEdge.injective
    rw [Fintype.card_coe, hH₀_card] at hle
    omega
  refine ⟨H₀, hH₀_free, by simp [hH₀_card], fun H hsub hHfree ↦ ?_⟩
  have hno_outside : ¬ ∃ b : BergeCopy C.toSimpleGraph (H.sdiff H₀),
      (∀ r : C, b.toVert r ∉ Z) ∧ Function.Injective (id ∘ b.toVert) := by
    rintro ⟨b, hbZ, _⟩
    obtain ⟨b₀, _⟩ := isExactBerge_iff.mp (isExactBerge_expansionHypergraph F₀ k hk)
    let b₀' : BergeCopy F₀ H₀ :=
      { toVert := b₀.toVert.trans ι₀
        toEdge := ⟨fun e ↦ ⟨(b₀.toEdge e).val.map ι₀,
            map_mem_map_edges.mpr (b₀.toEdge e).property⟩,
          fun _ _ hEq ↦ b₀.toEdge.injective
            (Subtype.ext (Finset.map_injective ι₀ (Subtype.mk.inj hEq)))⟩
        mem_toEdge := fun e _ hw ↦ mem_map.mpr ⟨b₀.toVert _, b₀.mem_toEdge e hw, rfl⟩ }
    have hb₀'_Z : ∀ w₀ : S₀, b₀'.toVert w₀ ∈ Z := fun w₀ ↦
      mem_map.mpr ⟨b₀.toVert w₀, mem_univ _, rfl⟩
    let toVertFun : W → Fin n := fun w ↦
      if hw : w ∈ C then b.toVert ⟨w, hw⟩ else b₀'.toVert ⟨w, hw⟩
    have htoVert_pos : ∀ {w} (hw : w ∈ C), toVertFun w = b.toVert ⟨w, hw⟩ := fun hw ↦ by
      dsimp [toVertFun]; split_ifs; rfl
    have htoVert_neg : ∀ {w} (hw : w ∉ C), toVertFun w = b₀'.toVert ⟨w, hw⟩ := fun hw ↦ by
      dsimp [toVertFun]; split_ifs; rfl
    have htoVert_inj : Function.Injective toVertFun := by
      intro w₁ w₂ hEq
      by_cases h1 : w₁ ∈ C <;> by_cases h2 : w₂ ∈ C
      · rw [htoVert_pos h1, htoVert_pos h2] at hEq
        exact congrArg Subtype.val (b.toVert.injective hEq)
      · rw [htoVert_pos h1, htoVert_neg h2] at hEq
        exact (hbZ ⟨w₁, h1⟩ (hEq ▸ hb₀'_Z ⟨w₂, h2⟩)).elim
      · rw [htoVert_neg h1, htoVert_pos h2] at hEq
        exact (hbZ ⟨w₂, h2⟩ (hEq.symm ▸ hb₀'_Z ⟨w₁, h1⟩)).elim
      · rw [htoVert_neg h1, htoVert_neg h2] at hEq
        exact congrArg Subtype.val (b₀'.toVert.injective hEq)
    let projC : W → C := fun w ↦ if hw : w ∈ C then ⟨w, hw⟩ else u₀
    have hmem_of_not_all : ∀ {e : Sym2 W}, e ∈ F.edgeSet → ¬ (∀ w ∈ e, w ∈ C) →
        ∀ w ∈ e, w ∉ C := by
      intro e he hnot w hw hwC
      refine Sym2.ind (fun a b hab hnot' hw' ↦ ?_) e he hnot hw
      have hiff := C.mem_supp_congr_adj (F.mem_edgeSet.mp hab)
      rcases Sym2.mem_iff.mp hw' with rfl | rfl
      · exact hnot' fun z hz ↦ (Sym2.mem_iff.mp hz).elim (· ▸ hwC) (· ▸ hiff.mp hwC)
      · exact hnot' fun z hz ↦ (Sym2.mem_iff.mp hz).elim (· ▸ hiff.mpr hwC) (· ▸ hwC)
    let toEdgeC (e : F.edgeSet) (hc : ∀ w ∈ e.val, w ∈ C) : C.toSimpleGraph.edgeSet :=
      ⟨e.val.map projC, by
        rcases e with ⟨e', he'⟩
        refine Sym2.ind (fun a b hab hc' ↦ ?_) e' he' hc
        have haC : a ∈ C := hc' a (by simp)
        have hbC : b ∈ C := hc' b (by simp)
        change C.toSimpleGraph.Adj (projC a) (projC b)
        dsimp [projC]; split_ifs
        exact (C.toSimpleGraph_adj haC hbC).mpr (F.mem_edgeSet.mp hab)⟩
    let toEdgeS₀ (e : F.edgeSet) (hnot : ¬ ∀ w ∈ e.val, w ∈ C) : F₀.edgeSet :=
      let hw₀ : ∃ w, w ∈ e.val ∧ w ∉ C := by push Not at hnot; exact hnot
      let w₀ : S₀ := ⟨hw₀.choose, hw₀.choose_spec.2⟩
      ⟨e.val.map (fun w ↦ if hw : w ∉ C then ⟨w, hw⟩ else w₀), by
        rcases e with ⟨e', he'⟩
        refine Sym2.ind (fun a b hab hnot' ↦ ?_) e' he' hnot
        have haS : a ∉ C := hmem_of_not_all hab hnot' a (by simp)
        have hbS : b ∉ C := hmem_of_not_all hab hnot' b (by simp)
        change F₀.Adj (if hw : a ∉ C then ⟨a, hw⟩ else w₀)
          (if hw : b ∉ C then ⟨b, hw⟩ else w₀)
        split_ifs
        exact F.mem_edgeSet.mp hab⟩
    let toEdgeFun : F.edgeSet → H.edges := fun e ↦
      if hc : ∀ w ∈ e.val, w ∈ C then
        ⟨(b.toEdge (toEdgeC e hc)).val, (mem_sdiff_edges_iff.mp (b.toEdge
            (toEdgeC e hc)).property).1⟩
      else
        ⟨(b₀'.toEdge (toEdgeS₀ e hc)).val, hsub (b₀'.toEdge (toEdgeS₀ e hc)).property⟩
    have htoEdge_pos : ∀ {e} (hc : ∀ w ∈ e.val, w ∈ C),
        (toEdgeFun e).val = (b.toEdge (toEdgeC e hc)).val := fun hc ↦ by
      dsimp [toEdgeFun]; split_ifs; rfl
    have htoEdge_neg : ∀ {e} (hc : ¬ ∀ w ∈ e.val, w ∈ C),
        (toEdgeFun e).val = (b₀'.toEdge (toEdgeS₀ e hc)).val := fun hc ↦ by
      dsimp [toEdgeFun]; split_ifs; rfl
    have hmapC_val : ∀ (e : F.edgeSet) (hc : ∀ w ∈ e.val, w ∈ C),
        (toEdgeC e hc).val.map Subtype.val = e.val := by
      intro ⟨e', he'⟩ hc
      refine Sym2.ind (fun a b _ hc' ↦ ?_) e' he' hc
      simp [toEdgeC, projC, hc' a (by simp), hc' b (by simp)]
    have hmapS₀_val : ∀ (e : F.edgeSet) (hc : ¬ ∀ w ∈ e.val, w ∈ C),
        (toEdgeS₀ e hc).val.map Subtype.val = e.val := by
      intro ⟨e', he'⟩ hc
      refine Sym2.ind (fun a b hab hc' ↦ ?_) e' he' hc
      have haS := hmem_of_not_all hab hc' a (by simp)
      have hbS := hmem_of_not_all hab hc' b (by simp)
      simp [toEdgeS₀, haS, hbS]
    have htoEdge_inj : Function.Injective toEdgeFun := by
      intro e₁ e₂ hEq
      have hEq' : (toEdgeFun e₁).val = (toEdgeFun e₂).val := Subtype.mk.inj hEq
      by_cases hc1 : ∀ w ∈ e₁.val, w ∈ C <;> by_cases hc2 : ∀ w ∈ e₂.val, w ∈ C
      · rw [htoEdge_pos hc1, htoEdge_pos hc2] at hEq'
        have hEqb := b.toEdge.injective (Subtype.ext hEq')
        have hmap := congrArg (Sym2.map Subtype.val) (Subtype.mk.inj hEqb)
        rw [hmapC_val e₁ hc1, hmapC_val e₂ hc2] at hmap
        exact Subtype.ext hmap
      · exfalso
        rw [htoEdge_pos hc1, htoEdge_neg hc2] at hEq'
        exact (mem_sdiff_edges_iff.mp (b.toEdge (toEdgeC e₁ hc1)).property).2
          (hEq' ▸ (b₀'.toEdge (toEdgeS₀ e₂ hc2)).property)
      · exfalso
        rw [htoEdge_neg hc1, htoEdge_pos hc2] at hEq'
        exact (mem_sdiff_edges_iff.mp (b.toEdge (toEdgeC e₂ hc2)).property).2
          (hEq'.symm ▸ (b₀'.toEdge (toEdgeS₀ e₁ hc1)).property)
      · rw [htoEdge_neg hc1, htoEdge_neg hc2] at hEq'
        have hEqb := b₀'.toEdge.injective (Subtype.ext hEq')
        have hmap := congrArg (Sym2.map Subtype.val) (Subtype.mk.inj hEqb)
        rw [hmapS₀_val e₁ hc1, hmapS₀_val e₂ hc2] at hmap
        exact Subtype.ext hmap
    have hmem_toEdge : ∀ (e : F.edgeSet) {w : W}, w ∈ e.val → toVertFun w ∈ (toEdgeFun e).val := by
      intro e w hw
      by_cases hc : ∀ z ∈ e.val, z ∈ C
      · have hwC : w ∈ C := hc w hw
        rw [htoVert_pos hwC, htoEdge_pos hc]
        refine b.mem_toEdge _ (Sym2.mem_map.mpr ⟨w, hw, ?_⟩)
        dsimp [projC]; split_ifs; rfl
      · have hwS : w ∉ C := hmem_of_not_all e.property hc w hw
        rw [htoVert_neg hwS, htoEdge_neg hc]
        refine b₀'.mem_toEdge _ (Sym2.mem_map.mpr ⟨w, hw, ?_⟩)
        simp [hwS]
    exact (isBergeFree_iff.mp hHfree) (containsBerge_iff.mpr
      ⟨{ toVert := ⟨toVertFun, htoVert_inj⟩
         toEdge := ⟨toEdgeFun, htoEdge_inj⟩
         mem_toEdge := fun e w hw ↦ hmem_toEdge e hw }⟩)
  have hsdiff := (H.sdiff H₀).card_edges_le_of_not_exists_bergeCopy_outside
    Z id 1 (fun i ↦ by
      have hsub_sing : univ.filter (fun v : Fin n ↦ v ∉ Z ∧ id v = i) ⊆ {i} := by
        intro x hx; rw [mem_singleton]; exact (mem_filter.mp hx).2.2
      exact (card_le_card hsub_sing).trans_eq (card_singleton i))
    C.toSimpleGraph hC_acyc (by omega : 1 ≤ k) hno_outside
  simpa [Z, hZ_card, Fintype.card_fin, Nat.card_eq_fintype_card, γ] using hsdiff

/-- Wrapper for `bergeSaturationNumber_isBigO_of_exists_tree_component` working for all `k : ℕ`
whenever `F.induce F.support` has an acyclic connected component. -/
theorem bergeSaturationNumber_isBigO_of_exists_acyclic_support_component {k : ℕ} {W : Type*}
    [Finite W] (F : SimpleGraph W) (C : (F.induce F.support).ConnectedComponent)
    (hC_acyc : C.toSimpleGraph.IsAcyclic) :
    (fun n ↦ (bergeSaturationNumber k n F : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  by_cases hk : k ≤ 1
  · exact bergeSaturationNumber_isBigO_of_le_one hk F
  · rw [bergeSaturationNumber_isBigO_induce_support_iff k F]
    have hC_ne : C.toSimpleGraph ≠ ⊥ := by
      obtain ⟨v, hv⟩ := C.nonempty_supp
      obtain ⟨w, hw⟩ := F.mem_support.mp v.property
      let w' : F.support := ⟨w, hw.mem_support_right⟩
      have hwC : w' ∈ C := C.mem_supp_of_adj_mem_supp hv hw
      intro hbot
      have hbad : C.toSimpleGraph.Adj ⟨v, hv⟩ ⟨w', hwC⟩ :=
        (C.toSimpleGraph_adj hv hwC).mpr hw
      rw [hbot] at hbad
      exact hbad
    exact bergeSaturationNumber_isBigO_of_exists_tree_component (by omega)
      (F.induce F.support) C hC_acyc hC_ne

end TreeComponentLinear

section VertexCoverLinear

private def cycInterval (m L : ℕ) (hm : 0 < m) (j : Fin m) : Finset (Fin m) :=
  (range L).image (fun t : ℕ ↦ (⟨(j.val + t) % m, Nat.mod_lt _ hm⟩ : Fin m))

private lemma mem_cycInterval_self {m L : ℕ} (hm : 0 < m) (hL : 1 ≤ L) (j : Fin m) :
    j ∈ cycInterval m L hm j := by
  refine mem_image.mpr ⟨0, mem_range.mpr hL, ?_⟩
  ext
  simp [Nat.mod_eq_of_lt j.isLt]

private lemma card_cycInterval {m L : ℕ} (hm : 0 < m) (hLm : L ≤ m) (j : Fin m) :
    #(cycInterval m L hm j) = L := by
  rw [cycInterval, card_image_of_injOn, card_range]
  intro t₁ ht₁ t₂ ht₂ hEq
  have h1 : t₁ < m := lt_of_lt_of_le (mem_range.mp ht₁) hLm
  have h2 : t₂ < m := lt_of_lt_of_le (mem_range.mp ht₂) hLm
  have hmod : (j.val + t₁) % m = (j.val + t₂) % m := Fin.mk.inj hEq
  have hadd := congrArg (fun x ↦ (x + (m - j.val)) % m) hmod
  rw [Nat.mod_add_mod, Nat.mod_add_mod] at hadd
  have hL1 : j.val + t₁ + (m - j.val) = t₁ + m := by have := j.isLt; omega
  have hL2 : j.val + t₂ + (m - j.val) = t₂ + m := by have := j.isLt; omega
  rw [hL1, hL2, Nat.add_mod_right, Nat.add_mod_right,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hadd
  exact hadd

private lemma cycInterval_injective {m L : ℕ} (hm : 0 < m) (hL1 : 1 ≤ L) (hLm : L < m) :
    Function.Injective (cycInterval m L hm) := by
  intro j₁ j₂ hEq
  let pred : Fin m := ⟨(j₁.val + (m - 1)) % m, Nat.mod_lt _ hm⟩
  have hnot : pred ∉ cycInterval m L hm j₁ := by
    intro hmem
    rcases mem_image.mp hmem with ⟨t, ht, hpt⟩
    have htm : t < L := mem_range.mp ht
    have hmod : (j₁.val + t) % m = (j₁.val + (m - 1)) % m := Fin.mk.inj hpt
    have hadd := congrArg (fun x ↦ (x + (m - j₁.val)) % m) hmod
    rw [Nat.mod_add_mod, Nat.mod_add_mod] at hadd
    have hL1' : j₁.val + t + (m - j₁.val) = t + m := by have := j₁.isLt; omega
    have hL2' : j₁.val + (m - 1) + (m - j₁.val) = (m - 1) + m := by have := j₁.isLt; omega
    rw [hL1', hL2', Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt (lt_trans htm hLm), Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hadd
    omega
  have hj1_mem : j₁ ∈ cycInterval m L hm j₂ := hEq ▸ mem_cycInterval_self hm hL1 j₁
  rcases mem_image.mp hj1_mem with ⟨t, ht, hjt⟩
  have htm : t < L := mem_range.mp ht
  have hj1_val : j₁.val = (j₂.val + t) % m := congrArg Fin.val hjt.symm
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · exact Fin.ext (hj1_val.trans (by simpa using Nat.mod_eq_of_lt j₂.isLt))
  · exfalso
    have hpred_mem : pred ∈ cycInterval m L hm j₂ := by
      refine mem_image.mpr ⟨t - 1, mem_range.mpr (by omega), Fin.ext ?_⟩
      dsimp [pred]
      rw [hj1_val, Nat.mod_add_mod]
      have heq_num : j₂.val + t + (m - 1) = j₂.val + (t - 1) + m := by omega
      rw [heq_num, Nat.add_mod_right]
    exact hnot (hEq ▸ hpred_mem)

/-- **Vertex-cover linear bound**: for `3 ≤ k`, if `((k + 1 : ℕ) : ℕ∞) ≤ F.vertexCoverNum` on a
finite simple graph `F`, then `sat_k(n, Berge-F) = O(n)`. -/
theorem bergeSaturationNumber_isBigO_of_vertexCoverNum_ge {k : ℕ} {W : Type*} [Finite W]
    (hk : 3 ≤ k) (F : SimpleGraph W) (hβ : ((k + 1 : ℕ) : ℕ∞) ≤ F.vertexCoverNum) :
    (fun n ↦ (bergeSaturationNumber k n F : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  classical
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨K_set, hK_card, hK_cov⟩ := F.vertexCoverNum_exists
  let K : Finset W := K_set.toFinset
  have hK_coe : (K : Set W) = K_set := Set.coe_toFinset K_set
  have hK_cov' : F.IsVertexCover (K : Set W) := hK_coe.symm ▸ hK_cov
  let β : ℕ := #K
  have hβ_eq : (β : ℕ∞) = F.vertexCoverNum := by
    rw [← hK_card, ← hK_coe, Set.encard_coe_eq_coe_finsetCard]
  have hkβ : k + 1 ≤ β := by
    have h1 : ((k + 1 : ℕ) : ℕ∞) ≤ (β : ℕ∞) := hβ_eq.symm ▸ hβ
    exact_mod_cast h1
  have hvc_le : ∀ C : Finset W, F.IsVertexCover (C : Set W) → β ≤ #C := by
    intro C hC
    have hle := hC.vertexCoverNum_le
    rw [← hβ_eq, Set.encard_coe_eq_coe_finsetCard] at hle
    exact_mod_cast hle
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < #K)
  let K' : Finset W := K.erase x₀
  have hK'_card : #K' = β - 1 := card_erase_of_mem hx₀
  let T_verts : Finset W := insert x₀ (univ \ K)
  let F_K : SimpleGraph K' := F.induce (K' : Set W)
  let Tstar : SimpleGraph T_verts := F.induce (T_verts : Set W)
  have hTstar_acyc : Tstar.IsAcyclic := by
    refine SimpleGraph.isAcyclic_of_forall_adj_eq_left
      (x₀ := ⟨x₀, mem_insert_self x₀ (univ \ K)⟩) fun u v huv ↦ ?_
    rcases hK_cov' huv with huK | hvK
    · left; apply Subtype.ext
      rcases mem_insert.mp u.property with hu0 | hu_compl
      · exact hu0
      · exact absurd huK (mem_sdiff.mp hu_compl).2
    · right; apply Subtype.ext
      rcases mem_insert.mp v.property with hv0 | hv_compl
      · exact hv0
      · exact absurd hvK (mem_sdiff.mp hv_compl).2
  have hm_pos : 0 < β - 1 := by omega
  have hK'_ne : Nonempty K' := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe, hK'_card]; omega)
  let k₀ : K' := Classical.arbitrary K'
  let x₀' : T_verts := ⟨x₀, mem_insert_self x₀ _⟩
  let φ_K : K' ≃ Fin (β - 1) :=
    Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hK'_card)
  let N₀ : ℕ := (β - 1) + Fintype.card F_K.edgeSet
  let C₀ : ℕ := (β - 1).choose (k - 1)
  let γ : ℕ := (N₀ + 1 * Fintype.card T_verts).choose (k - 1) + Fintype.card T_verts
  refine bergeSaturationNumber_isBigO_of_extension_degeneracy (by omega : 1 ≤ k) F N₀ C₀ 0 γ
    fun n hn ↦ ?_
  let S : Finset (Fin n) := univ.filter (fun v : Fin n ↦ v.val < β - 1)
  let R : Finset (Fin n) := univ \ S
  have hS_card : #S = β - 1 := by
    refine card_eq_of_bijective (fun i hi ↦ ⟨i, by omega⟩) ?_ ?_ ?_
    · intro a ha; exact ⟨a.val, (mem_filter.mp ha).2, Fin.ext rfl⟩
    · intro i hi; exact mem_filter.mpr ⟨mem_univ _, hi⟩
    · intro i j _ _ hEq; exact congrArg Fin.val hEq
  have hR_card : #R = n - (β - 1) := by
    rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hS_card]
  have hR_ge : Fintype.card F_K.edgeSet ≤ Fintype.card R := by
    simpa [Fintype.card_coe, hR_card] using (by omega : Fintype.card F_K.edgeSet ≤ n - (β - 1))
  obtain ⟨rOf⟩ := Function.Embedding.nonempty_of_card_le hR_ge
  let R₂ : Finset (Fin n) := univ.image (fun e : F_K.edgeSet ↦ (rOf e).val)
  have hR₂_sub : R₂ ⊆ R := by
    intro v hv; rcases mem_image.mp hv with ⟨e, _, rfl⟩; exact (rOf e).property
  have hR₂_card : #R₂ = Fintype.card F_K.edgeSet := by
    rw [card_image_of_injective _ fun _ _ hEq ↦ rOf.injective (Subtype.ext hEq), card_univ]
  let Z : Finset (Fin n) := S ∪ R₂
  have hSR₂_disj : Disjoint S R₂ := disjoint_sdiff_self_right.mono_right hR₂_sub
  have hZ_card : #Z = N₀ := by
    rw [card_union_of_disjoint hSR₂_disj, hS_card, hR₂_card]
  let s : Fin (β - 1) ≃ S :=
    { toFun := fun j ↦ ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩⟩
      invFun := fun v ↦ ⟨v.val.val, (mem_filter.mp v.property).2⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  let s_K : K' → Fin n := fun u ↦ (s (φ_K u)).val
  have hsK_inj : Function.Injective s_K :=
    fun _ _ hEq ↦ φ_K.injective (s.injective (Subtype.ext hEq))
  have hsK_mem : ∀ u : K', s_K u ∈ S := fun u ↦ (s (φ_K u)).property
  let H₀ : UniformHypergraph k (Fin n) :=
    { edges := R.biUnion (fun r ↦ (S.powersetCard (k - 1)).image (fun P ↦ insert r P))
      edge_card := fun e he ↦ by
        rcases mem_biUnion.mp he with ⟨r, hr, he'⟩
        rcases mem_image.mp he' with ⟨P, hP, rfl⟩
        rcases mem_powersetCard.mp hP with ⟨hPS, hPcard⟩
        have hrnotP : r ∉ P := fun hrP ↦ (mem_sdiff.mp hr).2 (hPS hrP)
        rw [card_insert_of_notMem hrnotP, hPcard]; omega }
  have hH₀_mem : ∀ {r : Fin n} {P : Finset (Fin n)},
      r ∈ R → P ∈ S.powersetCard (k - 1) → insert r P ∈ H₀.edges := fun {r P} hr hP ↦
    mem_biUnion.mpr ⟨r, hr, mem_image.mpr ⟨P, hP, rfl⟩⟩
  have hH₀_card : #H₀.edges ≤ C₀ * n + 0 := by
    calc #H₀.edges
        ≤ ∑ r ∈ R, #((S.powersetCard (k - 1)).image (fun P ↦ insert r P)) := card_biUnion_le
      _ ≤ ∑ _r ∈ R, #(S.powersetCard (k - 1)) := sum_le_sum fun _ _ ↦ card_image_le
      _ = #R * C₀ := by rw [sum_const, smul_eq_mul, card_powersetCard, hS_card]
      _ ≤ n * C₀ := Nat.mul_le_mul_right C₀ ((card_le_univ R).trans_eq (Fintype.card_fin n))
      _ = C₀ * n + 0 := by rw [Nat.mul_comm, Nat.add_zero]
  have hH₀_free : H₀.IsBergeFree F := by
    rw [isBergeFree_iff, containsBerge_iff]
    rintro ⟨b⟩
    let C : Finset W := univ.filter (fun w ↦ b.toVert w ∈ S)
    have hC_cov : F.IsVertexCover (C : Set W) := by
      intro u v huv
      let e : F.edgeSet := ⟨s(u, v), F.mem_edgeSet.mpr huv⟩
      rcases mem_biUnion.mp (b.toEdge e).property with ⟨r, _, he'⟩
      rcases mem_image.mp he' with ⟨P, hP, hEq⟩
      have hPS : P ⊆ S := (mem_powersetCard.mp hP).1
      have hu_mem : b.toVert u ∈ insert r P := hEq ▸ b.mem_toEdge e (by simp [e])
      have hv_mem : b.toVert v ∈ insert r P := hEq ▸ b.mem_toEdge e (by simp [e])
      by_cases huS : b.toVert u ∈ S
      · exact Or.inl (mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, huS⟩))
      · by_cases hvS : b.toVert v ∈ S
        · exact Or.inr (mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hvS⟩))
        · exfalso
          have hur : b.toVert u = r := (mem_insert.mp hu_mem).resolve_right fun h ↦ huS (hPS h)
          have hvr : b.toVert v = r := (mem_insert.mp hv_mem).resolve_right fun h ↦ hvS (hPS h)
          exact F.ne_of_adj huv (b.toVert.injective (hur.trans hvr.symm))
    have hC_ge := hvc_le C hC_cov
    have hC_le : #C ≤ #S := by
      calc #C
          = #(C.image b.toVert) := (card_image_of_injective C b.toVert.injective).symm
        _ ≤ #S := card_le_card fun v hv ↦ by
            rcases mem_image.mp hv with ⟨w, hw, rfl⟩; exact (mem_filter.mp hw).2
    omega
  refine ⟨H₀, hH₀_free, hH₀_card, fun H hsub hHfree ↦ ?_⟩
  have hno_outside : ¬ ∃ b : BergeCopy Tstar (H.sdiff H₀),
      (∀ t : T_verts, b.toVert t ∉ Z) ∧ Function.Injective (id ∘ b.toVert) := by
    rintro ⟨b, hbZ, _⟩
    have hpart_disj : ∀ w : W, w ∈ T_verts ↔ w ∉ K' := fun w ↦ by
      dsimp only [T_verts, K']
      rw [mem_insert, mem_sdiff, mem_erase, not_and]
      simp only [mem_univ, true_and]
      constructor
      · rintro (rfl | hwK) hne
        · exact (hne rfl).elim
        · exact hwK
      · intro h
        by_cases hwx : w = x₀
        · exact Or.inl hwx
        · exact Or.inr (h hwx)
    have hmem_K'_of_not : ∀ {w : W}, w ∉ T_verts → w ∈ K' := fun {w} hw ↦
      not_not.mp ((hpart_disj w).mpr.mt hw)
    let toVertFun : W → Fin n := fun w ↦
      if hw : w ∈ T_verts then b.toVert ⟨w, hw⟩ else s_K ⟨w, hmem_K'_of_not hw⟩
    have htoVert_T : ∀ {w} (hw : w ∈ T_verts), toVertFun w = b.toVert ⟨w, hw⟩ := fun hw ↦ by
      dsimp [toVertFun]; split_ifs; rfl
    have htoVert_K : ∀ {w} (hw : w ∉ T_verts),
        toVertFun w = s_K ⟨w, hmem_K'_of_not hw⟩ := fun hw ↦ by
      dsimp [toVertFun]; split_ifs; rfl
    have htoVert_inj : Function.Injective toVertFun := by
      intro w₁ w₂ hEq
      by_cases h1 : w₁ ∈ T_verts <;> by_cases h2 : w₂ ∈ T_verts
      · rw [htoVert_T h1, htoVert_T h2] at hEq
        exact congrArg Subtype.val (b.toVert.injective hEq)
      · rw [htoVert_T h1, htoVert_K h2] at hEq
        exact (hbZ ⟨w₁, h1⟩ (hEq ▸ mem_union_left R₂ (hsK_mem _))).elim
      · rw [htoVert_K h1, htoVert_T h2] at hEq
        exact (hbZ ⟨w₂, h2⟩ (hEq.symm ▸ mem_union_left R₂ (hsK_mem _))).elim
      · rw [htoVert_K h1, htoVert_K h2] at hEq
        exact congrArg Subtype.val (hsK_inj hEq)
    let projT : W → T_verts := fun w ↦ if hw : w ∈ T_verts then ⟨w, hw⟩ else x₀'
    let projK : W → K' := fun w ↦ if hw : w ∈ K' then ⟨w, hw⟩ else k₀
    have hcross_uniq : ∀ (e : F.edgeSet), ¬ (∀ w ∈ e.val, w ∈ T_verts) → ¬ (∀ w ∈ e.val, w ∈ K') →
        (∃! u : K', u.val ∈ e.val) ∧ (∃! v : T_verts, v.val ∈ e.val) := by
      intro ⟨e, he⟩ hnotT hnotK
      refine Sym2.ind (fun a' b' _ hnotT' hnotK' ↦ ?_) e he hnotT hnotK
      have ha_cases : (a' ∈ T_verts ∧ b' ∈ K') ∨ (a' ∈ K' ∧ b' ∈ T_verts) := by
        by_cases haT : a' ∈ T_verts <;> by_cases hbT : b' ∈ T_verts
        · exfalso; apply hnotT'; intro w hw
          rcases Sym2.mem_iff.mp hw with hwa | hwb
          · exact hwa ▸ haT
          · exact hwb ▸ hbT
        · exact Or.inl ⟨haT, hmem_K'_of_not hbT⟩
        · exact Or.inr ⟨hmem_K'_of_not haT, hbT⟩
        · exfalso; apply hnotK'; intro w hw
          rcases Sym2.mem_iff.mp hw with hwa | hwb
          · exact hwa ▸ hmem_K'_of_not haT
          · exact hwb ▸ hmem_K'_of_not hbT
      rcases ha_cases with ⟨haT, hbK⟩ | ⟨haK, hbT⟩
      · refine ⟨⟨⟨b', hbK⟩, by simp, fun u hu ↦ Subtype.ext ?_⟩,
          ⟨⟨a', haT⟩, by simp, fun v hv ↦ Subtype.ext ?_⟩⟩
        · rcases Sym2.mem_iff.mp hu with hua | hub
          · exact ((hpart_disj _).mp (hua ▸ haT) u.property).elim
          · exact hub
        · rcases Sym2.mem_iff.mp hv with hva | hvb
          · exact hva
          · exact ((hpart_disj _).mp (hvb ▸ v.property) hbK).elim
      · refine ⟨⟨⟨a', haK⟩, by simp, fun u hu ↦ Subtype.ext ?_⟩,
          ⟨⟨b', hbT⟩, by simp, fun v hv ↦ Subtype.ext ?_⟩⟩
        · rcases Sym2.mem_iff.mp hu with hua | hub
          · exact hua
          · exact ((hpart_disj _).mp (hub ▸ hbT) u.property).elim
        · rcases Sym2.mem_iff.mp hv with hva | hvb
          · exact ((hpart_disj _).mp (hva ▸ v.property) haK).elim
          · exact hvb
    let edgeT (e : F.edgeSet) (hT : ∀ w ∈ e.val, w ∈ T_verts) : Tstar.edgeSet :=
      ⟨e.val.map projT, by
        rcases e with ⟨e, he⟩
        refine Sym2.ind (fun a b hab hT' ↦ ?_) e he hT
        have ha := hT' a (by simp)
        have hb := hT' b (by simp)
        change Tstar.Adj (projT a) (projT b)
        dsimp [projT]; split_ifs
        exact F.mem_edgeSet.mp hab⟩
    let edgeK (e : F.edgeSet) (hK : ∀ w ∈ e.val, w ∈ K') : F_K.edgeSet :=
      ⟨e.val.map projK, by
        rcases e with ⟨e, he⟩
        refine Sym2.ind (fun a b hab hK' ↦ ?_) e he hK
        have ha := hK' a (by simp)
        have hb := hK' b (by simp)
        change F_K.Adj (projK a) (projK b)
        dsimp [projK]; split_ifs
        exact F.mem_edgeSet.mp hab⟩
    let endpts (eK : F_K.edgeSet) : Finset (Fin n) := eK.val.toFinset.image s_K
    have hendpts_sub : ∀ eK, endpts eK ⊆ S := fun eK _ hx ↦ by
      rcases mem_image.mp hx with ⟨u, _, rfl⟩; exact hsK_mem u
    have hendpts_card : ∀ eK, #(endpts eK) = 2 := fun eK ↦ by
      rw [card_image_of_injective _ hsK_inj]
      rcases eK with ⟨eK', heK'⟩
      refine Sym2.ind (fun a b hab ↦ ?_) eK' heK'
      rw [Sym2.toFinset_mk_eq, card_pair (F_K.ne_of_adj (F_K.mem_edgeSet.mp hab))]
    have hrem_card : ∀ eK, (k - 1) - 2 ≤ #(S \ endpts eK) := fun eK ↦ by
      rw [card_sdiff_of_subset (hendpts_sub eK), hS_card, hendpts_card eK]; omega
    let P_K (eK : F_K.edgeSet) : Finset (Fin n) :=
      endpts eK ∪ (exists_subset_card_eq (hrem_card eK)).choose
    have hP_K_sub : ∀ eK, P_K eK ⊆ S := fun eK ↦
      union_subset (hendpts_sub eK)
        ((exists_subset_card_eq (hrem_card eK)).choose_spec.1.trans sdiff_subset)
    have hP_K_card : ∀ eK, #(P_K eK) = k - 1 := fun eK ↦ by
      have hspec := (exists_subset_card_eq (hrem_card eK)).choose_spec
      have hdisj : Disjoint (endpts eK) (exists_subset_card_eq (hrem_card eK)).choose :=
        disjoint_sdiff_self_right.mono_right hspec.1
      rw [card_union_of_disjoint hdisj, hendpts_card eK, hspec.2]; omega
    let P_cross (u : K') : Finset (Fin n) :=
      (cycInterval (β - 1) (k - 1) hm_pos (φ_K u)).image (fun i ↦ (s i).val)
    have hP_cross_sub : ∀ u, P_cross u ⊆ S := fun u _ hx ↦ by
      rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact (s i).property
    have hP_cross_card : ∀ u, #(P_cross u) = k - 1 := fun u ↦ by
      rw [card_image_of_injective _ (fun _ _ hEq ↦ s.injective (Subtype.ext hEq)),
        card_cycInterval hm_pos (by omega : k - 1 ≤ β - 1)]
    have hbR : ∀ v : T_verts, b.toVert v ∈ R := fun v ↦
      mem_sdiff.mpr ⟨mem_univ _, fun hvS ↦ hbZ v (mem_union_left R₂ hvS)⟩
    let edgePack : F.edgeSet → H.edges := fun e ↦
      if hT : ∀ w ∈ e.val, w ∈ T_verts then
        ⟨(b.toEdge (edgeT e hT)).val, (mem_sdiff_edges_iff.mp (b.toEdge (edgeT e hT)).property).1⟩
      else if hK : ∀ w ∈ e.val, w ∈ K' then
        let eK := edgeK e hK
        ⟨insert (rOf eK).val (P_K eK),
          hsub (hH₀_mem (rOf eK).property (mem_powersetCard.mpr ⟨hP_K_sub eK, hP_K_card eK⟩))⟩
      else
        let u := (hcross_uniq e hT hK).1.choose
        let v := (hcross_uniq e hT hK).2.choose
        ⟨insert (b.toVert v) (P_cross u),
          hsub (hH₀_mem (hbR v) (mem_powersetCard.mpr ⟨hP_cross_sub u, hP_cross_card u⟩))⟩
    have hedgePack_T : ∀ {e} (hT : ∀ w ∈ e.val, w ∈ T_verts),
        (edgePack e).val = (b.toEdge (edgeT e hT)).val := fun hT ↦ by
      dsimp [edgePack]; split_ifs; rfl
    have hedgePack_K : ∀ {e} (hT : ¬ ∀ w ∈ e.val, w ∈ T_verts) (hK : ∀ w ∈ e.val, w ∈ K'),
        (edgePack e).val = insert (rOf (edgeK e hK)).val (P_K (edgeK e hK)) := fun hT hK ↦ by
      dsimp [edgePack]; split_ifs; rfl
    have hedgePack_cross : ∀ {e} (hT : ¬ ∀ w ∈ e.val, w ∈ T_verts) (hK : ¬ ∀ w ∈ e.val, w ∈ K'),
        (edgePack e).val = insert (b.toVert (hcross_uniq e hT hK).2.choose)
          (P_cross (hcross_uniq e hT hK).1.choose) := fun hT hK ↦ by
      dsimp [edgePack]; split_ifs; rfl
    have hedgePack_mem_H0 : ∀ {e}, (¬ ∀ w ∈ e.val, w ∈ T_verts) → (edgePack e).val ∈ H₀.edges := by
      intro e hT
      by_cases hK : ∀ w ∈ e.val, w ∈ K'
      · rw [hedgePack_K hT hK]
        exact hH₀_mem (rOf _).property (mem_powersetCard.mpr ⟨hP_K_sub _, hP_K_card _⟩)
      · rw [hedgePack_cross hT hK]
        exact hH₀_mem (hbR _) (mem_powersetCard.mpr ⟨hP_cross_sub _, hP_cross_card _⟩)
    have hmapT_val : ∀ (e : F.edgeSet) (hT : ∀ w ∈ e.val, w ∈ T_verts),
        (edgeT e hT).val.map Subtype.val = e.val := by
      intro ⟨e, he⟩ hT
      refine Sym2.ind (fun a b _ hT' ↦ ?_) e he hT
      simp [edgeT, projT, hT' a (by simp), hT' b (by simp)]
    have hmapK_val : ∀ (e : F.edgeSet) (hK : ∀ w ∈ e.val, w ∈ K'),
        (edgeK e hK).val.map Subtype.val = e.val := by
      intro ⟨e, he⟩ hK
      refine Sym2.ind (fun a b _ hK' ↦ ?_) e he hK
      simp [edgeK, projK, hK' a (by simp), hK' b (by simp)]
    have hinter_R_insert : ∀ {r : Fin n} {P : Finset (Fin n)},
        r ∈ R → P ⊆ S → (insert r P) ∩ R = {r} := by
      intro r P hr hPS
      ext x; simp only [mem_inter, mem_insert, mem_singleton]
      exact ⟨by rintro ⟨rfl | hxP, hxR⟩; exacts [rfl, absurd (hPS hxP) (mem_sdiff.mp hxR).2],
        by rintro rfl; exact ⟨Or.inl rfl, hr⟩⟩
    have hinter_S_insert : ∀ {r : Fin n} {P : Finset (Fin n)},
        r ∈ R → P ⊆ S → (insert r P) ∩ S = P := by
      intro r P hr hPS
      ext x; simp only [mem_inter, mem_insert]
      exact ⟨by rintro ⟨rfl | hxP, hxS⟩; exacts [absurd hxS (mem_sdiff.mp hr).2, hxP],
        fun hxP ↦ ⟨Or.inr hxP, hPS hxP⟩⟩
    have he_pair : ∀ (e : F.edgeSet) (hT : ¬ ∀ w ∈ e.val, w ∈ T_verts) (hK : ¬ ∀ w ∈ e.val, w ∈ K'),
        e.val = s((hcross_uniq e hT hK).1.choose.val, (hcross_uniq e hT hK).2.choose.val) := by
      intro e hT hK
      let u := (hcross_uniq e hT hK).1.choose
      let v := (hcross_uniq e hT hK).2.choose
      have hu := (hcross_uniq e hT hK).1.choose_spec.1
      have hv := (hcross_uniq e hT hK).2.choose_spec.1
      have hne_uv : u.val ≠ v.val := fun hEq' ↦ (hpart_disj _).mp v.property (hEq' ▸ u.property)
      have hsym : ∀ (x : Sym2 W) (u₀ v₀ : W), u₀ ∈ x → v₀ ∈ x → u₀ ≠ v₀ → x = s(u₀, v₀) := by
        intro x u₀ v₀ hu₀ hv₀ hne
        refine Sym2.ind (fun a' b' ha hb ↦ ?_) x hu₀ hv₀
        rw [Sym2.eq_iff]
        rcases Sym2.mem_iff.mp ha with ha1 | ha1 <;> rcases Sym2.mem_iff.mp hb with hb1 | hb1
        · exact (hne (ha1.trans hb1.symm)).elim
        · exact Or.inl ⟨ha1.symm, hb1.symm⟩
        · exact Or.inr ⟨hb1.symm, ha1.symm⟩
        · exact (hne (ha1.trans hb1.symm)).elim
      exact hsym e.val u.val v.val hu hv hne_uv
    have hedgePack_inj : Function.Injective edgePack := by
      intro e₁ e₂ hEq
      have hEq' : (edgePack e₁).val = (edgePack e₂).val := Subtype.mk.inj hEq
      by_cases hT1 : ∀ w ∈ e₁.val, w ∈ T_verts <;> by_cases hT2 : ∀ w ∈ e₂.val, w ∈ T_verts
      · rw [hedgePack_T hT1, hedgePack_T hT2] at hEq'
        have hEqb := b.toEdge.injective (Subtype.ext hEq')
        have hmap := congrArg (Sym2.map Subtype.val) (Subtype.mk.inj hEqb)
        rw [hmapT_val e₁ hT1, hmapT_val e₂ hT2] at hmap
        exact Subtype.ext hmap
      · exfalso; rw [hedgePack_T hT1] at hEq'
        exact (mem_sdiff_edges_iff.mp (b.toEdge _).property).2 (hEq' ▸ hedgePack_mem_H0 hT2)
      · exfalso; rw [hedgePack_T hT2] at hEq'
        exact (mem_sdiff_edges_iff.mp (b.toEdge _).property).2 (hEq'.symm ▸ hedgePack_mem_H0 hT1)
      · by_cases hK1 : ∀ w ∈ e₁.val, w ∈ K' <;> by_cases hK2 : ∀ w ∈ e₂.val, w ∈ K'
        · rw [hedgePack_K hT1 hK1, hedgePack_K hT2 hK2] at hEq'
          have hR := congrArg (· ∩ R) hEq'
          rw [hinter_R_insert (rOf _).property (hP_K_sub _),
            hinter_R_insert (rOf _).property (hP_K_sub _)] at hR
          have heK := rOf.injective (Subtype.ext (singleton_injective hR))
          have hmap := congrArg (Sym2.map Subtype.val) (Subtype.mk.inj heK)
          rw [hmapK_val e₁ hK1, hmapK_val e₂ hK2] at hmap
          exact Subtype.ext hmap
        · exfalso
          rw [hedgePack_K hT1 hK1, hedgePack_cross hT2 hK2] at hEq'
          have hR := congrArg (· ∩ R) hEq'
          rw [hinter_R_insert (rOf _).property (hP_K_sub _),
            hinter_R_insert (hbR _) (hP_cross_sub _)] at hR
          have hmemR2 : (rOf (edgeK e₁ hK1)).val ∈ R₂ :=
            mem_image.mpr ⟨edgeK e₁ hK1, mem_univ _, rfl⟩
          exact hbZ _ (mem_union_right S ((singleton_injective hR) ▸ hmemR2))
        · exfalso
          rw [hedgePack_cross hT1 hK1, hedgePack_K hT2 hK2] at hEq'
          have hR := congrArg (· ∩ R) hEq'
          rw [hinter_R_insert (hbR _) (hP_cross_sub _),
            hinter_R_insert (rOf _).property (hP_K_sub _)] at hR
          have hmemR2 : (rOf (edgeK e₂ hK2)).val ∈ R₂ :=
            mem_image.mpr ⟨edgeK e₂ hK2, mem_univ _, rfl⟩
          exact hbZ _ (mem_union_right S ((singleton_injective hR).symm ▸ hmemR2))
        · rw [hedgePack_cross hT1 hK1, hedgePack_cross hT2 hK2] at hEq'
          have hR := congrArg (· ∩ R) hEq'
          have hS := congrArg (· ∩ S) hEq'
          rw [hinter_R_insert (hbR _) (hP_cross_sub _),
            hinter_R_insert (hbR _) (hP_cross_sub _)] at hR
          rw [hinter_S_insert (hbR _) (hP_cross_sub _),
            hinter_S_insert (hbR _) (hP_cross_sub _)] at hS
          have hvEq : (hcross_uniq e₁ hT1 hK1).2.choose = (hcross_uniq e₂ hT2 hK2).2.choose :=
            b.toVert.injective (singleton_injective hR)
          have hCycEq := Finset.image_injective
            (fun _ _ hEq ↦ s.injective (Subtype.ext hEq)) hS
          have huEq : (hcross_uniq e₁ hT1 hK1).1.choose = (hcross_uniq e₂ hT2 hK2).1.choose :=
            φ_K.injective (cycInterval_injective hm_pos (by omega : 1 ≤ k - 1)
              (by omega : k - 1 < β - 1) hCycEq)
          exact Subtype.ext ((he_pair e₁ hT1 hK1).trans
            (by rw [huEq, hvEq]; exact (he_pair e₂ hT2 hK2).symm))
    have hmem_edgePack : ∀ (e : F.edgeSet) {w : W}, w ∈ e.val → toVertFun w ∈ (edgePack e).val := by
      intro e w hw
      by_cases hT : ∀ z ∈ e.val, z ∈ T_verts
      · have hwT : w ∈ T_verts := hT w hw
        rw [htoVert_T hwT, hedgePack_T hT]
        refine b.mem_toEdge _ (Sym2.mem_map.mpr ⟨w, hw, ?_⟩)
        dsimp [projT]; split_ifs; rfl
      · by_cases hK : ∀ z ∈ e.val, z ∈ K'
        · have hwK : w ∈ K' := hK w hw
          have hwT : w ∉ T_verts := fun h ↦ (hpart_disj w).mp h hwK
          rw [htoVert_K hwT, hedgePack_K hT hK]
          refine mem_insert_of_mem (subset_union_left ?_)
          refine mem_image.mpr
            ⟨⟨w, hwK⟩, Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨w, hw, ?_⟩), rfl⟩
          dsimp [projK]; split_ifs; rfl
        · rw [hedgePack_cross hT hK]
          by_cases hwT : w ∈ T_verts
          · have hv_eq : ⟨w, hwT⟩ = (hcross_uniq e hT hK).2.choose :=
              (hcross_uniq e hT hK).2.choose_spec.2 ⟨w, hwT⟩ hw
            rw [htoVert_T hwT, hv_eq]
            exact mem_insert_self _ _
          · have hwK : w ∈ K' := not_not.mp ((hpart_disj w).not.mp hwT)
            have hu_eq : ⟨w, hwK⟩ = (hcross_uniq e hT hK).1.choose :=
              (hcross_uniq e hT hK).1.choose_spec.2 ⟨w, hwK⟩ hw
            rw [htoVert_K hwT]
            refine mem_insert_of_mem (mem_image.mpr ⟨φ_K (hcross_uniq e hT hK).1.choose,
              mem_cycInterval_self hm_pos (by omega : 1 ≤ k - 1) _, ?_⟩)
            rw [← hu_eq]
    exact (isBergeFree_iff.mp hHfree) (containsBerge_iff.mpr
      ⟨{ toVert := ⟨toVertFun, htoVert_inj⟩
         toEdge := ⟨edgePack, hedgePack_inj⟩
         mem_toEdge := fun e w hw ↦ hmem_edgePack e hw }⟩)
  have hsdiff := (H.sdiff H₀).card_edges_le_of_not_exists_bergeCopy_outside
    Z id 1 (fun i ↦ by
      have hsub_sing : univ.filter (fun v : Fin n ↦ v ∉ Z ∧ id v = i) ⊆ {i} := by
        intro x hx; rw [mem_singleton]; exact (mem_filter.mp hx).2.2
      exact (card_le_card hsub_sing).trans_eq (card_singleton i))
    Tstar hTstar_acyc (by omega : 1 ≤ k) hno_outside
  simpa [Z, hZ_card, Fintype.card_fin, Nat.card_eq_fintype_card, γ] using hsdiff

end VertexCoverLinear

section Witnesses

/-- Concrete non-vacuity witnesses for vertex-cover linear Berge saturation, star-like
acyclicity, tree-component linear Berge saturation, and the `k = 2` graph-saturation bridge. -/
theorem exists_nontrivial_bergeSaturation_witnesses :
    (⊤ : SimpleGraph (Fin 4)).vertexCoverNum = 3 ∧
      (⊤ : SimpleGraph (Fin 5)).vertexCoverNum = 4 ∧
      (SimpleGraph.pathGraph 3).IsAcyclic ∧
      SimpleGraph.pathGraph 3 ≠ ⊥ ∧
      (∃ C : (SimpleGraph.pathGraph 3).ConnectedComponent,
        C.toSimpleGraph.IsAcyclic ∧ C.toSimpleGraph ≠ ⊥) ∧
      bergeSaturationNumber 2 4 (⊤ : SimpleGraph (Fin 3)) =
        SimpleGraph.saturationNumber 4 (⊤ : SimpleGraph (Fin 3)) ∧
      ((fun n ↦ (SimpleGraph.saturationNumber n (⊤ : SimpleGraph (Fin 3)) : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ))) ∧
      ((fun n ↦ (bergeSaturationNumber 3 n (SimpleGraph.pathGraph 3) : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ))) ∧
      ((fun n ↦ (bergeSaturationNumber 3 n (⊤ : SimpleGraph (Fin 5)) : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ))) := by
  have hvc4 : (⊤ : SimpleGraph (Fin 4)).vertexCoverNum = 3 := by
    rw [SimpleGraph.vertexCoverNum_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    decide
  have hvc5 : (⊤ : SimpleGraph (Fin 5)).vertexCoverNum = 4 := by
    rw [SimpleGraph.vertexCoverNum_top, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    decide
  have hpath_acyc : (SimpleGraph.pathGraph 3).IsAcyclic := by
    refine SimpleGraph.isAcyclic_of_forall_adj_eq_left (x₀ := (1 : Fin 3)) fun u v huv ↦ ?_
    rw [SimpleGraph.pathGraph_adj] at huv
    fin_cases u <;> fin_cases v <;> omega
  have hpath_ne : SimpleGraph.pathGraph 3 ≠ ⊥ := by
    intro hbot
    have hadj : (SimpleGraph.pathGraph 3).Adj 0 1 := by
      rw [SimpleGraph.pathGraph_adj]; decide
    rw [hbot] at hadj
    exact hadj
  let C : (SimpleGraph.pathGraph 3).ConnectedComponent :=
    (SimpleGraph.pathGraph 3).connectedComponentMk 1
  have hC_acyc : C.toSimpleGraph.IsAcyclic :=
    SimpleGraph.isAcyclic_of_forall_adj_eq_left
      (x₀ := ⟨1, SimpleGraph.ConnectedComponent.mem_supp_iff C 1 |>.mpr rfl⟩)
      fun u v huv ↦ by
        have hF := (C.toSimpleGraph_adj u.property v.property).mp huv
        rw [SimpleGraph.pathGraph_adj] at hF
        rcases u with ⟨u, hu⟩
        rcases v with ⟨v, hv⟩
        fin_cases u <;> fin_cases v <;> simp_all [Subtype.ext_iff]
  have hC_ne : C.toSimpleGraph ≠ ⊥ := by
    intro hbot
    have h01 : (SimpleGraph.pathGraph 3).Adj 0 1 := by
      rw [SimpleGraph.pathGraph_adj]; decide
    have h0C : (0 : Fin 3) ∈ C :=
      (SimpleGraph.ConnectedComponent.mem_supp_congr_adj C h01).mpr
        ((SimpleGraph.ConnectedComponent.mem_supp_iff C 1).mpr rfl)
    have h1C : (1 : Fin 3) ∈ C := (SimpleGraph.ConnectedComponent.mem_supp_iff C 1).mpr rfl
    have hC01 : C.toSimpleGraph.Adj ⟨0, h0C⟩ ⟨1, h1C⟩ := (C.toSimpleGraph_adj h0C h1C).mpr h01
    rw [hbot] at hC01
    exact hC01
  have hK3_ne : (⊤ : SimpleGraph (Fin 3)) ≠ ⊥ := by
    intro hbot
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
    rw [hbot] at hadj
    exact hadj
  refine ⟨hvc4, hvc5, hpath_acyc, hpath_ne, ⟨C, hC_acyc, hC_ne⟩,
    bergeSaturationNumber_two_eq_simpleGraph_saturationNumber 4 (⊤ : SimpleGraph (Fin 3)),
    SimpleGraph.saturationNumber_isBigO hK3_ne,
    bergeSaturationNumber_isBigO_of_exists_tree_component (by omega : 2 ≤ 3)
      (SimpleGraph.pathGraph 3) C hC_acyc hC_ne,
    bergeSaturationNumber_isBigO_of_vertexCoverNum_ge (by omega : 3 ≤ 3)
      (⊤ : SimpleGraph (Fin 5)) (by rw [hvc5]; norm_cast)⟩

end Witnesses

end TauCeti.UniformHypergraph
