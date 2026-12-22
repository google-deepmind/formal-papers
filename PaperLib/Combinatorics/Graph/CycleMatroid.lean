/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Tree
public import PaperLib.Combinatorics.Matroid.Rank

import TauCeti.Combinatorics.Graph.Connectivity.Bond

/-!
# Edge Contraction and Graphic and Cographic Matroids

This module constructs the finitary graphic cycle matroid (`Graph.cycleMatroid`) and dual cographic
bond matroid (`Graph.bondMatroid`) on arbitrary multigraphs `G: Graph α β` without finiteness
assumptions, characterizes their bases, circuits, cocircuits, loops, coloops, and ranks, defines
vertex-identifying multigraph edge contraction (`Graph.contractEdges`), and proves on-the-nose
minor commutation between graph deletion and contraction and matroid deletion and contraction.
Cycle--cut orthogonality is imported from
`PaperLib.Combinatorics.Graph.Degree`.

## Main declarations

* `Graph.cycleMatroid`, `Graph.bondMatroid`: the finitary graphic cycle matroid `M(G)` and dual
  cographic bond matroid `M*(G)` on ground set `E(G)`.
* `Graph.cycleMatroid_isBase_iff`, `Graph.Connected.cycleMatroid_isBase_iff`,
  `Graph.cycleMatroid_isCircuit_iff`, `Graph.cycleMatroid_isLoop_iff`,
  `Graph.cycleMatroid_isColoop_iff`, `Graph.cycleMatroid_rank_eq`: spanning-forest/tree bases,
  cycle circuits, loops, bridge coloops, and finite rank `|V(G)| - c(G)` of `M(G)`.
* `Graph.bondMatroid_indep_iff`, `Graph.bondMatroid_dep_iff`, `Graph.bondMatroid_isCircuit_iff`,
  `Graph.cycleMatroid_isCocircuit_iff`, `Graph.bondMatroid_rank_eq`: reachability-preserving
  coindependence, edge-cut codependence, cocircuit--bond duality, and cographic rank `β₁(G)`.
* `Graph.contractSetoid`, `Graph.contractProj`, `Graph.contractEdges`,
  `Graph.deleteEdgesContractEdgesIso`: multigraph edge contraction and commutation with deletion.
* `Graph.cycleMatroid_restrict`, `Graph.cycleMatroid_deleteEdges`, `Graph.bondMatroid_deleteEdges`,
  `Graph.bondMatroid_contractEdges`, `Graph.cycleMatroid_contractEdges`: exact minor commutation
  `M(G ↾ R) = M(G) ↾ R`, `M(G \ D) = M(G) ＼ D`, `M*(G \ D) = M*(G) ／ D`,
  `M*(G / C) = M*(G) ＼ C`, and `M(G / C) = M(G) ／ C`.
-/

public section

open Set Matroid
open scoped Graph Matroid Set.Notation

universe u v

namespace Graph

/-! ### Graphic Cycle Matroid and Cographic Bond Matroid -/

section CycleMatroidConstruction

variable {α : Type u} {β : Type v} {G : Graph α β}

private theorem restrict_indep_empty (G : Graph α β) :
    (∅ : Set β) ⊆ E(G) ∧ (G.restrict ∅).IsForest := by
  refine ⟨empty_subset E(G), ?_⟩
  have heq : G.restrict (∅ : Set β) = Graph.noEdge V(G) β := by ext <;> simp
  exact heq ▸ isForest_noEdge V(G)

private theorem restrict_indep_subset {I J : Set β}
    (hJ : J ⊆ E(G) ∧ (G.restrict J).IsForest) (hIJ : I ⊆ J) :
    I ⊆ E(G) ∧ (G.restrict I).IsForest :=
  ⟨hIJ.trans hJ.1, hJ.2.anti (G.restrict_mono_right hIJ)⟩

private theorem restrict_indep_compact (I : Set β)
    (hfin : ∀ J, J ⊆ I → J.Finite → J ⊆ E(G) ∧ (G.restrict J).IsForest) :
    I ⊆ E(G) ∧ (G.restrict I).IsForest := by
  refine ⟨fun e he ↦ (hfin {e} (singleton_subset_iff.mpr he) (finite_singleton e)).1 rfl,
    isForest_def.mpr fun u p hp ↦ ?_⟩
  classical
  let J : Set β := (p.edges.toFinset : Set β)
  have hJI : J ⊆ I := fun e he ↦ (p.edges_subset_edgeSet (List.mem_toFinset.mp he)).2
  have hJF : (G.restrict J).IsForest := (hfin J hJI p.edges.toFinset.finite_toSet).2
  have hle : G.restrict J ≤ G.restrict I := G.restrict_mono_right hJI
  have hpJ : ∀ e, e ∈ p.edges → e ∈ E(G.restrict J) := fun e he ↦
    ⟨(p.edges_subset_edgeSet he).1, List.mem_toFinset.mpr he⟩
  exact isForest_def.mp hJF (p.transfer hle hpJ) ((Walk.isCycle_transfer hle p hpJ).mpr hp)

private theorem restrict_indep_aug {I J : Set β}
    (hI : I ⊆ E(G) ∧ (G.restrict I).IsForest) (hIfin : I.Finite)
    (hJ : J ⊆ E(G) ∧ (G.restrict J).IsForest) (hJfin : J.Finite) (hlt : I.ncard < J.ncard) :
    ∃ e ∈ J, e ∉ I ∧ (insert e I ⊆ E(G) ∧ (G.restrict (insert e I)).IsForest) := by
  classical
  let U : Set β := I ∪ J
  have hUE : U ⊆ E(G) := union_subset hI.1 hJ.1
  have hUfin : U.Finite := hIfin.union hJfin
  let W : Set α := {x ∈ V(G) | ∃ e ∈ U, G.Inc e x}
  have hWV : W ⊆ V(G) := fun _ hx ↦ hx.1
  have hWfin : W.Finite := by
    have : Finite ↑U := hUfin.to_subtype
    have hex : ∀ e : ↑U, ∃ u v, G.IsLink e.val u v :=
      fun e ↦ G.exists_isLink_of_mem_edgeSet (hUE e.property)
    choose u v huv using hex
    refine (finite_iUnion fun e : ↑U ↦ (finite_singleton (v e)).insert (u e)).subset ?_
    rintro x ⟨-, e, heU, hex'⟩
    refine mem_iUnion.mpr ⟨⟨e, heU⟩, ?_⟩
    simpa using hex'.eq_or_eq_of_isLink (huv ⟨e, heU⟩)
  let H : Graph α β := G.induce W
  have hHVfin : Finite V(H) := hWfin.to_subtype
  have hEU : ∀ {K : Set β}, K ⊆ U → E(H.restrict K) = K := fun {K} hKU ↦ by
    ext e; simp only [edgeSet_restrict, H, edgeSet_induce, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun h ↦ h.2, fun heK ↦ ⟨?_, heK⟩⟩
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (hUE (hKU heK))
    exact ⟨x, y, hxy, ⟨hxy.left_mem, e, hKU heK, hxy.inc_left⟩,
      ⟨hxy.right_mem, e, hKU heK, hxy.inc_right⟩⟩
  have hforU : ∀ {K : Set β}, K ⊆ U → ((G.restrict K).IsForest ↔ (H.restrict K).IsForest) := by
    intro K hKU
    have hle : H.restrict K ≤ G.restrict K := restrict_mono_left (G.induce_le hWV) K
    refine ⟨fun hF ↦ hF.anti hle, fun hF ↦ isForest_def.mpr fun z c hc ↦ ?_⟩
    have hcE : ∀ f, f ∈ c.edges → f ∈ E(H.restrict K) := fun f hf ↦ by
      rw [hEU hKU]; exact (c.edges_subset_edgeSet hf).2
    exact isForest_def.mp hF (c.transfer hle hcE) ((Walk.isCycle_transfer hle c hcE).mpr hc)
  have hHIF : (H.restrict I).IsForest := (hforU subset_union_left).mp hI.2
  have hHJF : (H.restrict J).IsForest := (hforU subset_union_right).mp hJ.2
  have hcI := @IsForest.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount _ _ (H.restrict I)
    (by simpa [H] using hHVfin) hHIF
  have hcJ := @IsForest.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount _ _ (H.restrict J)
    (by simpa [H] using hHVfin) hHJF
  rw [vertexSet_restrict, hEU subset_union_left] at hcI
  rw [vertexSet_restrict, hEU subset_union_right] at hcJ
  have hclt : (H.restrict J).componentCount < (H.restrict I).componentCount := by omega
  by_contra! hcon
  have hlink : ∀ {e a b}, (H.restrict J).IsLink e a b → (H.restrict I).Reachable a b := by
    intro e a b he
    have heJ : e ∈ J := he.1
    by_cases heI : e ∈ I
    · exact IsLink.reachable (e := e) ⟨heI, he.2⟩
    · have hinsU : insert e I ⊆ U := insert_subset (Or.inr heJ) subset_union_left
      have hinsE : insert e I ⊆ E(G) := hinsU.trans hUE
      have hnotF : ¬ (H.restrict (insert e I)).IsForest :=
        (hforU hinsU).not.mp (hcon e heJ heI hinsE)
      exact hHIF.reachable_restrict_of_not_isForest_insert he.2 heI hnotF
  have hreachJI : ∀ {a b : α}, (H.restrict J).Reachable a b → (H.restrict I).Reachable a b := by
    intro a b hr
    obtain ⟨ha, ⟨p⟩⟩ := reachable_def.mp hr; clear hr
    induction p with
    | nil => exact Reachable.refl (by simpa using ha)
    | cons e he p ih => exact (hlink he).trans (ih he.right_mem)
  let φ : (H.restrict J).toSimpleGraph.ConnectedComponent →
      (H.restrict I).toSimpleGraph.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift
      (fun z ↦ (H.restrict I).toSimpleGraph.connectedComponentMk ⟨z.val, z.property⟩)
      (fun z w p _ ↦ toSimpleGraph_connectedComponentMk_eq_iff.mpr
        (hreachJI (toSimpleGraph_reachable_iff.mp p.reachable)))
  have hsurj : Function.Surjective φ := fun C ↦ C.ind fun z ↦
    ⟨(H.restrict J).toSimpleGraph.connectedComponentMk ⟨z.val, z.property⟩, rfl⟩
  have : Finite (H.restrict J).toSimpleGraph.ConnectedComponent := by
    have : Finite V(H.restrict J) := hHVfin
    exact Finite.of_equiv _ (H.restrict J).connectedComponentEquiv
  have hcle : (H.restrict I).componentCount ≤ (H.restrict J).componentCount := by
    rw [componentCount_eq_natCard_toSimpleGraph, componentCount_eq_natCard_toSimpleGraph]
    exact Nat.card_le_card_of_surjective φ hsurj
  omega

private noncomputable def cycleIndepMatroid (G : Graph α β) : IndepMatroid β :=
  IndepMatroid.ofFinitaryCardAugment E(G) (fun I ↦ I ⊆ E(G) ∧ (G.restrict I).IsForest)
    (restrict_indep_empty G) (fun _ _ ↦ restrict_indep_subset)
    (fun _ _ ↦ restrict_indep_aug) restrict_indep_compact (fun _ h ↦ h.1)

/-- The graphic matroid (cycle matroid) `M(G)` of an arbitrary multigraph `G : Graph α β` on ground
set `E(G)`, whose independent sets are the forest edge subsets `I ⊆ E(G)`. -/
noncomputable def cycleMatroid (G : Graph α β) : Matroid β := G.cycleIndepMatroid.matroid

/-- The ground set of `G.cycleMatroid` is `E(G)`. -/
@[simp, grind =]
theorem cycleMatroid_ground (G : Graph α β) : G.cycleMatroid.E = E(G) := by rw [cycleMatroid]; rfl

/-- A set `I` is independent in `G.cycleMatroid` if and only if `I ⊆ E(G)` and `G.restrict I` is a
forest. -/
@[simp, grind =]
theorem cycleMatroid_indep_iff {I : Set β} :
    G.cycleMatroid.Indep I ↔ I ⊆ E(G) ∧ (G.restrict I).IsForest := Iff.rfl

/-- For every multigraph `G` (including infinite multigraphs), `G.cycleMatroid` is finitary. -/
instance instFinitaryCycleMatroid (G : Graph α β) : G.cycleMatroid.Finitary :=
  IndepMatroid.ofFinitaryCardAugment_finitary _ _ _ _ _ _ _

/-- The cographic matroid (bond matroid) `M*(G)` of a multigraph `G`, defined as the dual matroid
`G.cycleMatroid✶` on ground set `E(G)`. -/
noncomputable def bondMatroid (G : Graph α β) : Matroid β := G.cycleMatroid✶

/-- Unfolding characterization of `Graph.bondMatroid`. -/
theorem bondMatroid_def (G : Graph α β) : G.bondMatroid = G.cycleMatroid✶ := by rw [bondMatroid]

/-- The ground set of `G.bondMatroid` is `E(G)`. -/
@[simp, grind =]
theorem bondMatroid_ground (G : Graph α β) : G.bondMatroid.E = E(G) := by
  rw [bondMatroid_def, dual_ground, cycleMatroid_ground]

/-- The dual of `G.bondMatroid` is `G.cycleMatroid`. -/
@[simp]
theorem bondMatroid_dual (G : Graph α β) : G.bondMatroid✶ = G.cycleMatroid := dual_dual _

end CycleMatroidConstruction

/-! ### Bases, Circuits, Loops, Coloops, and Rank of the Cycle Matroid -/

section CycleMatroidStructure

variable {α : Type u} {β : Type v} {G : Graph α β} {B C : Set β} {e : β}

/-- A set `B` is a base of `G.cycleMatroid` if and only if `B ⊆ E(G)` and `G.restrict B` is a
spanning forest of `G`. -/
theorem cycleMatroid_isBase_iff :
    G.cycleMatroid.IsBase B ↔ B ⊆ E(G) ∧ (G.restrict B).IsSpanningForest G := by
  rw [isBase_iff_maximal_indep]
  exact G.maximal_isForest_restrict_iff_isSpanningForest

/-- On a connected multigraph `G`, a set `B` is a base of `G.cycleMatroid` if and only if
`B ⊆ E(G)` and `G.restrict B` is a spanning tree of `G`. -/
theorem Connected.cycleMatroid_isBase_iff (hG : G.Connected) :
    G.cycleMatroid.IsBase B ↔ B ⊆ E(G) ∧ (G.restrict B).IsSpanningTree G := by
  rw [G.cycleMatroid_isBase_iff, isSpanningTree_iff_isSpanningForest_and_connected]
  exact ⟨fun ⟨hBE, hSF⟩ ↦ ⟨hBE, hSF, hG⟩, fun ⟨hBE, hSF, _⟩ ↦ ⟨hBE, hSF⟩⟩

private theorem isForest_restrict_edges_of_isPath {x y : α} {s : G.Walk x y} (hs : s.IsPath)
    (hx : x ∈ V(G)) : (G.restrict {f | f ∈ s.edges}).IsForest := by
  classical
  let K : Graph α β := G.walkGraph s
  have hKV : V(K) = (s.support.toFinset : Set α) := by ext a; simp [K]
  have hKE : E(K) = (s.edges.toFinset : Set β) := by ext f; simp [K]
  have hVfin : Finite V(K) := by rw [hKV]; infer_instance
  have hEfin : Finite E(K) := by rw [hKE]; infer_instance
  have hVcard : V(K).ncard = s.length + 1 := by
    rw [hKV, ncard_coe_finset, List.toFinset_card_of_nodup hs.support_nodup, Walk.length_support]
  have hEcard : E(K).ncard = s.length := by
    rw [hKE, ncard_coe_finset, List.toFinset_card_of_nodup ((Walk.isTrail_def s).mp hs.isTrail),
      Walk.length_edges]
  have hKT : K.IsTree := (@isTree_iff_connected_and_ncard_vertexSet_eq _ _ K hVfin hEfin).mpr
    ⟨s.connected_walkGraph, by omega⟩
  have hle : K ≤ G.restrict {f | f ∈ s.edges} :=
    ⟨fun a ha ↦ s.support_subset_vertexSet hx a (by simpa [K] using ha),
      fun f a b hab ↦
        ⟨((s.walkGraph_isLink f a b).mp hab).2, ((s.walkGraph_isLink f a b).mp hab).1⟩⟩
  refine isForest_def.mpr fun z c hc ↦ ?_
  have hcK : ∀ f, f ∈ c.edges → f ∈ E(K) := fun f hf ↦
    (s.mem_edgeSet_walkGraph f).mpr (c.edges_subset_edgeSet hf).2
  exact isForest_def.mp hKT.isForest (c.transfer hle hcK)
    ((Walk.isCycle_transfer hle c hcK).mpr hc)

private theorem Walk.IsCycle.cycleMatroid_isCircuit {u : α} {p : G.Walk u u} (hp : p.IsCycle) :
    G.cycleMatroid.IsCircuit {e | e ∈ p.edges} := by
  let Cp : Set β := {e | e ∈ p.edges}
  have hCpE : Cp ⊆ E(G) := fun _ he ↦ p.edges_subset_edgeSet he
  rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨⟨fun hI ↦ ?_, hCpE⟩, fun f hf ↦ ?_⟩
  · have hpC : ∀ e, e ∈ p.edges → e ∈ E(G.restrict Cp) :=
      fun e he ↦ ⟨p.edges_subset_edgeSet he, he⟩
    exact isForest_def.mp hI.2 (p.transfer restrict_le hpC)
      ((Walk.isCycle_transfer restrict_le p hpC).mpr hp)
  · refine cycleMatroid_indep_iff.mpr ⟨sdiff_subset.trans hCpE, ?_⟩
    obtain ⟨x, y, h, q, r, rfl⟩ := Walk.mem_edges_iff_exists_append.mp hf
    let s : G.Walk y x := r.append q
    have hnodup_edges : (q.edges ++ f :: r.edges).Nodup := by
      simpa only [Walk.isTrail_def, Walk.edges_append, Walk.edges_cons] using hp.isTrail
    have hf_not_q : f ∉ q.edges :=
      fun hfq ↦ List.disjoint_of_nodup_append hnodup_edges hfq List.mem_cons_self
    have hf_not_r : f ∉ r.edges := (List.nodup_cons.mp (List.nodup_append.mp hnodup_edges).2.1).1
    have hs_edges : Cp \ {f} = {e | e ∈ s.edges} := by
      ext d
      simp only [Cp, s, Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons,
        mem_sdiff, mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨hdq | rfl | hdr, hdf⟩
        · exact Or.inr hdq
        · exact (hdf rfl).elim
        · exact Or.inl hdr
      · rintro (hdr | hdq)
        · exact ⟨Or.inr (Or.inr hdr), fun hdf ↦ hf_not_r (hdf ▸ hdr)⟩
        · exact ⟨Or.inl hdq, fun hdf ↦ hf_not_q (hdf ▸ hdq)⟩
    have hp_drop : (q.append (.cons f h r)).support.dropLast.Nodup :=
      (((q.append (.cons f h r)).tail_support_perm_dropLast_support).nodup_iff).mp
        hp.support_tail_nodup
    have hdrop_eq : (q.append (.cons f h r)).support.dropLast =
        q.support ++ r.support.dropLast := by
      rw [Walk.support_append, Walk.support_cons, List.tail_cons,
        List.dropLast_append_of_ne_nil r.support_ne_nil]
    rw [hdrop_eq] at hp_drop
    have hs_path : s.IsPath := by
      rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append]
      exact (List.perm_append_comm.nodup_iff).mp hp_drop
    rw [hs_edges]
    exact isForest_restrict_edges_of_isPath hs_path h.right_mem

/-- A subset `C` is a circuit of `G.cycleMatroid` if and only if `C` is the set of edges traversed
by a cycle in `G` based at some actual vertex `u ∈ V(G)`. -/
theorem cycleMatroid_isCircuit_iff :
    G.cycleMatroid.IsCircuit C ↔
      ∃ u ∈ V(G), ∃ p : G.Walk u u, p.IsCycle ∧ {e | e ∈ p.edges} = C := by
  refine ⟨fun hC ↦ ?_, fun ⟨_, _, p, hp, hEq⟩ ↦ hEq ▸ hp.cycleMatroid_isCircuit⟩
  have hnotF : ¬ (G.restrict C).IsForest := fun hF ↦ hC.not_indep ⟨hC.subset_ground, hF⟩
  rw [isForest_def] at hnotF
  push Not at hnotF
  obtain ⟨u, p, hp⟩ := hnotF
  let q : G.Walk u u := p.mapLe restrict_le
  have hq : q.IsCycle := hp.mapLe restrict_le
  have hpos : 0 < q.length := Nat.pos_of_ne_zero fun hz ↦ hq.not_nil (Walk.length_eq_zero_iff.mp hz)
  have hu : u ∈ V(G) := q.support_subset_vertexSet_of_pos hpos u q.start_mem_support
  have hsub : {e | e ∈ q.edges} ⊆ C := by
    intro e he
    rw [Walk.edges_mapLe_eq_edges] at he
    exact (p.edges_subset_edgeSet he).2
  exact ⟨u, hu, q, hq, hC.eq_of_dep_subset hq.cycleMatroid_isCircuit.dep hsub⟩

/-- An edge `e` is a matroid loop of `G.cycleMatroid` if and only if `e` is a graph loop of `G` at
some actual vertex `x ∈ V(G)`. -/
theorem cycleMatroid_isLoop_iff :
    G.cycleMatroid.IsLoop e ↔ ∃ x ∈ V(G), G.IsLoopAt e x := by
  rw [← singleton_isCircuit, cycleMatroid_isCircuit_iff]
  constructor
  · rintro ⟨u, hu, p, hp, hp_eq⟩
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | @cons _ v _ f hf r =>
      have hfu : f = e := mem_singleton_iff.mp
        (hp_eq ▸ (by simp : f ∈ {d | d ∈ (Walk.cons f hf r).edges}))
      subst hfu
      obtain ⟨_, her⟩ := (Walk.cons_isCycle_iff f hf r).mp hp
      cases r with
      | nil => exact ⟨u, hu, hf⟩
      | cons g hg r' =>
        have hg_mem : g ∈ ({f} : Set β) := hp_eq ▸ by simp
        rw [mem_singleton_iff] at hg_mem; subst hg_mem
        exact (her (by simp)).elim
  · rintro ⟨x, hx, hl⟩
    let hl' : G.IsLink e x x := isLink_self_iff.mpr hl
    exact ⟨x, hx, hl'.toWalk, hl'.isCycle_toWalk, by ext f; simp [eq_comm]⟩

/-- Unquantified vertex-membership form of `Graph.cycleMatroid_isLoop_iff`. -/
theorem cycleMatroid_isLoop_iff_exists_isLoopAt :
    G.cycleMatroid.IsLoop e ↔ ∃ x, G.IsLoopAt e x := by
  rw [cycleMatroid_isLoop_iff]
  exact ⟨fun ⟨x, _, hl⟩ ↦ ⟨x, hl⟩, fun ⟨x, hl⟩ ↦ ⟨x, hl.vertex_mem, hl⟩⟩

/-- An edge `e` is a matroid coloop of `G.cycleMatroid` if and only if `e` is a bridge of `G`. -/
theorem cycleMatroid_isColoop_iff :
    G.cycleMatroid.IsColoop e ↔ G.IsBridge e := by
  have htfae : G.cycleMatroid.IsColoop e ↔
      (∀ ⦃C⦄, G.cycleMatroid.IsCircuit C → e ∉ C) ∧ e ∈ G.cycleMatroid.E :=
    (G.cycleMatroid.isColoop_tfae e).out 1 5
  rw [htfae, cycleMatroid_ground]
  refine ⟨fun ⟨hnoC, heE⟩ ↦ (isBridge_iff_forall_cycle_notMem heE).mpr fun u p hp hep ↦ ?_,
    fun hb ↦ ⟨fun C hC heC ↦ ?_, hb.mem_edgeSet⟩⟩
  · have hpos : 0 < p.length :=
      Nat.pos_of_ne_zero fun hz ↦ hp.not_nil (Walk.length_eq_zero_iff.mp hz)
    have hu : u ∈ V(G) := p.support_subset_vertexSet_of_pos hpos u p.start_mem_support
    exact hnoC (cycleMatroid_isCircuit_iff.mpr ⟨u, hu, p, hp, rfl⟩) hep
  · obtain ⟨_, _, p, hp, rfl⟩ := cycleMatroid_isCircuit_iff.mp hC
    exact hb.notMem_edges_of_isCycle hp heC

/-- When `V(G)` is finite, `G.cycleMatroid` has finite rank. -/
instance instRankFiniteCycleMatroid (G : Graph α β) [Finite V(G)] : G.cycleMatroid.RankFinite := by
  obtain ⟨B, hB⟩ := G.cycleMatroid.exists_isBase
  obtain ⟨hBE, hSF⟩ := cycleMatroid_isBase_iff.mp hB
  have hEq : E(G.restrict B) = B := by rw [edgeSet_restrict, inter_eq_right.mpr hBE]
  exact ⟨B, hB, hEq ▸ hSF.finite_edgeSet⟩

/-- When `V(G)` is finite, `G.cycleMatroid.rank + G.componentCount = V(G).ncard`. -/
theorem cycleMatroid_rank_add_componentCount [Finite V(G)] :
    G.cycleMatroid.rank + G.componentCount = V(G).ncard := by
  obtain ⟨B, hB⟩ := G.cycleMatroid.exists_isBase
  obtain ⟨hBE, hSF⟩ := cycleMatroid_isBase_iff.mp hB
  have hEq : E(G.restrict B) = B := by rw [edgeSet_restrict, inter_eq_right.mpr hBE]
  have hcard := hSF.ncard_edgeSet_add_componentCount
  rwa [hEq, hB.ncard_eq_rank] at hcard

/-- When `V(G)` is finite, `G.cycleMatroid.rank = V(G).ncard - G.componentCount`. -/
theorem cycleMatroid_rank_eq [Finite V(G)] :
    G.cycleMatroid.rank = V(G).ncard - G.componentCount := by
  have h := G.cycleMatroid_rank_add_componentCount; omega

/-- When `V(G)` is finite, `G.cycleMatroid.eRank = (V(G).ncard - G.componentCount : ℕ)`. -/
theorem cycleMatroid_eRank_eq [Finite V(G)] :
    G.cycleMatroid.eRank = (V(G).ncard - G.componentCount : ℕ) := by
  rw [← G.cycleMatroid.cast_rank_eq, G.cycleMatroid_rank_eq]

end CycleMatroidStructure

/-! ### Cographic Coindependence, Codependence, and Cocircuit--Bond Duality -/

section BondMatroidDuality

variable {α : Type u} {β : Type v} {G : Graph α β} {K B : Set β}

/-- A subset `K` is independent in the bond matroid `G.bondMatroid` if and only if `K ⊆ E(G)` and
deleting `K` preserves all vertex reachability pairs in `G`. -/
theorem bondMatroid_indep_iff :
    G.bondMatroid.Indep K ↔
      K ⊆ E(G) ∧ ∀ ⦃x y : α⦄, (G.deleteEdges K).Reachable x y ↔ G.Reachable x y := by
  rw [bondMatroid_def, dual_indep_iff_exists', cycleMatroid_ground]
  refine ⟨fun ⟨hKE, T, hT, hKT⟩ ↦ ⟨hKE, fun x y ↦ ⟨Reachable.mono deleteEdges_le, fun hr ↦ ?_⟩⟩,
    fun ⟨hKE, hreach⟩ ↦ ⟨hKE, ?_⟩⟩
  · obtain ⟨hTE, hSF⟩ := cycleMatroid_isBase_iff.mp hT
    have hle : G.restrict T ≤ G.deleteEdges K := by
      rw [← restrict_edgeSet_sdiff_eq_deleteEdges]
      exact G.restrict_mono_right (subset_sdiff.mpr ⟨hTE, hKT.symm⟩)
    exact (hSF.reachable_iff.mpr hr).mono hle
  · have h0 : ((G.deleteEdges K).restrict (∅ : Set β)).IsForest := by
      have heq : (G.deleteEdges K).restrict (∅ : Set β) = Graph.noEdge V(G.deleteEdges K) β := by
        ext <;> simp
      exact heq ▸ isForest_noEdge _
    obtain ⟨T, -, hmax⟩ := (G.deleteEdges K).exists_maximal_isForest_restrict (empty_subset _) h0
    obtain ⟨hTE, hSF⟩ := (G.deleteEdges K).maximal_isForest_restrict_iff_isSpanningForest.mp hmax
    rw [edgeSet_deleteEdges, subset_sdiff] at hTE
    have hres : (G.deleteEdges K).restrict T = G.restrict T := by
      rw [← restrict_edgeSet_sdiff_eq_deleteEdges, restrict_restrict,
        inter_eq_right.mpr (subset_sdiff.mpr hTE)]
    rw [hres] at hSF
    have hSFG : (G.restrict T).IsSpanningForest G :=
      ((G.restrict T).isSpanningForest_def G).mpr
        ⟨G.restrict_isSpanningSubgraph T, hSF.isForest,
          fun x y ↦ hSF.reachable_iff.trans (@hreach x y)⟩
    exact ⟨T, cycleMatroid_isBase_iff.mpr ⟨hTE.1, hSFG⟩, hTE.2.symm⟩

/-- Coindependence characterization for `G.cycleMatroid`: `K` is coindependent if and only if
`K ⊆ E(G)` and deleting `K` preserves reachability. -/
theorem cycleMatroid_coindep_iff :
    G.cycleMatroid.Coindep K ↔
      K ⊆ E(G) ∧ ∀ ⦃x y : α⦄, (G.deleteEdges K).Reachable x y ↔ G.Reachable x y :=
  G.bondMatroid_indep_iff

/-- A subset `K` is dependent in `G.bondMatroid` if and only if `K ⊆ E(G)` and `K` contains a
nonempty edge cut of `G`. -/
theorem bondMatroid_dep_iff :
    G.bondMatroid.Dep K ↔ K ⊆ E(G) ∧ ∃ F, G.IsEdgeCut F ∧ F.Nonempty ∧ F ⊆ K := by
  rw [dep_iff, bondMatroid_ground, bondMatroid_indep_iff]
  refine ⟨fun ⟨hnot, hKE⟩ ↦ ⟨hKE, ?_⟩, fun ⟨hKE, F, hF, hFne, hFK⟩ ↦ ⟨fun ⟨_, hr⟩ ↦ ?_, hKE⟩⟩
  · have hsep : ∃ x y, G.Reachable x y ∧ ¬ (G.deleteEdges K).Reachable x y := by
      by_contra hall
      refine hnot ⟨hKE, fun x y ↦ ⟨Reachable.mono deleteEdges_le, fun hxy ↦ ?_⟩⟩
      by_contra hnr; exact hall ⟨x, y, hxy, hnr⟩
    obtain ⟨x, y, hxy, hnr⟩ := hsep
    let S : Set α := {z | (G.deleteEdges K).Reachable x z}
    have hxS : x ∈ S := Reachable.refl (by simpa using hxy.left_mem)
    exact ⟨G.edgeCut S, G.isEdgeCut_edgeCut S, hxy.edgeCut_nonempty hxS hnr,
      G.edgeCut_setOf_reachable_deleteEdges_subset K x⟩
  · obtain ⟨S, rfl⟩ := isEdgeCut_iff.mp hF
    obtain ⟨e, he⟩ := hFne
    obtain ⟨x, y, hxy, hxS, hyS⟩ := mem_edgeCut_iff.mp he
    have hrK : (G.deleteEdges K).Reachable x y := (hr).mpr hxy.reachable
    exact G.not_reachable_deleteEdges_edgeCut hxS hyS (hrK.mono (G.deleteEdges_anti_right hFK))

/-- **Cocircuit--Bond Theorem (Bond Matroid Circuits)**: a subset `B` is a circuit of
`G.bondMatroid` if and only if `B` is a bond of `G`. -/
theorem bondMatroid_isCircuit_iff :
    G.bondMatroid.IsCircuit B ↔ G.IsBond B := by
  rw [isCircuit_def, IsBond]
  refine ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩
  · obtain ⟨_, F, hFcut, hFne, hFB⟩ := bondMatroid_dep_iff.mp hB.prop
    have hFdep : G.bondMatroid.Dep F :=
      bondMatroid_dep_iff.mpr ⟨hFcut.subset_edgeSet, F, hFcut, hFne, Subset.rfl⟩
    have hFB_eq : F = B := subset_antisymm hFB (hB.2 hFdep hFB)
    subst hFB_eq
    exact ⟨⟨hFcut, hFne⟩, fun F' ⟨hF'cut, hF'ne⟩ hF'F ↦
      hB.2 (bondMatroid_dep_iff.mpr ⟨hF'cut.subset_edgeSet, F', hF'cut, hF'ne, Subset.rfl⟩) hF'F⟩
  · refine ⟨bondMatroid_dep_iff.mpr ⟨hB.1.1.subset_edgeSet, B, hB.1.1, hB.1.2, Subset.rfl⟩,
      fun K hK hKB ↦ ?_⟩
    obtain ⟨_, F, hFcut, hFne, hFK⟩ := bondMatroid_dep_iff.mp hK
    exact (hB.2 ⟨hFcut, hFne⟩ (hFK.trans hKB)).trans hFK

/-- **Cocircuit--Bond Theorem (Cycle Matroid Cocircuits)**: a subset `B` is a cocircuit of
`G.cycleMatroid` if and only if `B` is a bond of `G`. -/
theorem cycleMatroid_isCocircuit_iff : G.cycleMatroid.IsCocircuit B ↔ G.IsBond B :=
  G.bondMatroid_isCircuit_iff

/-- When `E(G)` is finite, `G.cycleMatroid` is a finite matroid. -/
instance instFiniteCycleMatroid (G : Graph α β) [Finite E(G)] : G.cycleMatroid.Finite :=
  ⟨Set.toFinite E(G)⟩

/-- When `E(G)` is finite, `G.bondMatroid` is a finite matroid. -/
instance instFiniteBondMatroid (G : Graph α β) [Finite E(G)] : G.bondMatroid.Finite :=
  ⟨Set.toFinite E(G)⟩

/-- When both `V(G)` and `E(G)` are finite, `G.bondMatroid.rank = G.cyclomaticNumber`. -/
theorem bondMatroid_rank_eq [Finite V(G)] [Finite E(G)] :
    G.bondMatroid.rank = G.cyclomaticNumber := by
  obtain ⟨T, hT⟩ := G.cycleMatroid.exists_isBase
  have hT' : G.bondMatroid.IsBase (E(G) \ T) := hT.compl_isBase_dual
  obtain ⟨hTE, hSF⟩ := cycleMatroid_isBase_iff.mp hT
  have hEq : E(G.restrict T) = T := by rw [edgeSet_restrict, inter_eq_right.mpr hTE]
  rw [← hT'.ncard_eq_rank, ← hEq]
  exact hSF.ncard_sdiff_edgeSet_eq_cyclomaticNumber

/-- When both `V(G)` and `E(G)` are finite, `G.bondMatroid.eRank = G.cyclomaticNumber`. -/
theorem bondMatroid_eRank_eq [Finite V(G)] [Finite E(G)] :
    G.bondMatroid.eRank = G.cyclomaticNumber := by
  rw [← G.bondMatroid.cast_rank_eq, G.bondMatroid_rank_eq]

end BondMatroidDuality

/-! ### Multigraph Edge Contraction and Minor Commutation -/

section ContractionAndMinors

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- The equivalence relation on the ambient vertex type `α` generated by identifying endpoints of
all links of `G` whose edge belongs to `C`. -/
def contractSetoid (G : Graph α β) (C : Set β) : Setoid α :=
  Relation.EqvGen.setoid fun x y ↦ ∃ e ∈ C, G.IsLink e x y

/-- Definitional unfolding of `Graph.contractSetoid`. -/
theorem contractSetoid_def (G : Graph α β) (C : Set β) :
    G.contractSetoid C = Relation.EqvGen.setoid fun x y ↦ ∃ e ∈ C, G.IsLink e x y := by
  rw [contractSetoid]

/-- The canonical vertex quotient projection `α → Quotient (G.contractSetoid C)` associated to
contracting `C` in `G`. -/
def contractProj (G : Graph α β) (C : Set β) : α → Quotient (G.contractSetoid C) :=
  Quotient.mk (G.contractSetoid C)

/-- The contraction `G / C` of a multigraph `G` along an edge subset `C`, obtained by deleting `C`
and mapping vertices along `G.contractProj C`. -/
def contractEdges (G : Graph α β) (C : Set β) : Graph (Quotient (G.contractSetoid C)) β :=
  (G.deleteEdges C).map (G.contractProj C)

/-- Unfolding characterization of `Graph.contractEdges`. -/
theorem contractEdges_def (G : Graph α β) (C : Set β) :
    G.contractEdges C = (G.deleteEdges C).map (G.contractProj C) := by rw [contractEdges]

/-- The vertex set of `G.contractEdges C` is the image of `V(G)` under `G.contractProj C`. -/
@[simp, grind =]
theorem vertexSet_contractEdges (G : Graph α β) (C : Set β) :
    V(G.contractEdges C) = G.contractProj C '' V(G) := by simp [contractEdges]

/-- The edge set of `G.contractEdges C` is `E(G) \ C`. -/
@[simp, grind =]
theorem edgeSet_contractEdges (G : Graph α β) (C : Set β) :
    E(G.contractEdges C) = E(G) \ C := by simp [contractEdges]

/-- Link relation of `G.contractEdges C`: an edge `e` links `u` and `v` in `G.contractEdges C` if
and only if `e ∉ C` and `e` links lifts `x` of `u` and `y` of `v` in `G`. -/
@[simp, grind =]
theorem contractEdges_isLink (G : Graph α β) (C : Set β) (e : β)
    (u v : Quotient (G.contractSetoid C)) :
    (G.contractEdges C).IsLink e u v ↔
      ∃ x y, G.IsLink e x y ∧ e ∉ C ∧ G.contractProj C x = u ∧ G.contractProj C y = v := by
  simp only [contractEdges, map_isLink, Relation.map_apply, deleteEdges_isLink, and_assoc]

private theorem contractProj_eq_iff_eq_or_reachable_restrict {C : Set β} {x y : α} :
    G.contractProj C x = G.contractProj C y ↔ x = y ∨ (G.restrict C).Reachable x y := by
  rw [contractProj, Quotient.eq]
  change Relation.EqvGen (fun a b ↦ ∃ e ∈ C, G.IsLink e a b) x y ↔ _
  constructor
  · intro h
    induction h with
    | rel a b hab =>
      obtain ⟨e, heC, hab⟩ := hab
      exact Or.inr (IsLink.reachable (e := e) ⟨heC, hab⟩)
    | refl a => exact Or.inl rfl
    | symm a b _ ih => exact ih.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm)
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | h1
      · exact ih2
      · rcases ih2 with rfl | h2
        · exact Or.inr h1
        · exact Or.inr (h1.trans h2)
  · rintro (rfl | hr)
    · exact Relation.EqvGen.refl x
    · obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr; clear hr
      induction p with
      | nil => exact Relation.EqvGen.refl _
      | cons e he _ ih =>
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ ⟨e, he.1, he.2⟩) ih

/-- For an actual vertex `x ∈ V(G)` and any `y : α`, `G.contractProj C x = G.contractProj C y`
holds if and only if `x` and `y` are mutually reachable in `G.restrict C`. -/
theorem contractProj_eq_iff_reachable_restrict {C : Set β} {x y : α} (hx : x ∈ V(G)) :
    G.contractProj C x = G.contractProj C y ↔ (G.restrict C).Reachable x y := by
  rw [contractProj_eq_iff_eq_or_reachable_restrict]
  exact ⟨fun h ↦ h.elim (fun hxy ↦ hxy ▸ Reachable.refl hx) id, Or.inr⟩

private theorem map_deleteEdges {α' : Type*} (K : Graph α β) (f : α → α') (D : Set β) :
    (K.map f).deleteEdges D = (K.deleteEdges D).map f := by
  refine Graph.ext (by simp) fun e u v ↦ ?_
  simp only [deleteEdges_isLink, map_isLink, Relation.map_apply]
  exact ⟨fun ⟨⟨x, y, hxy, hfx, hfy⟩, heD⟩ ↦ ⟨x, y, ⟨hxy, heD⟩, hfx, hfy⟩,
    fun ⟨x, y, ⟨hxy, heD⟩, hfx, hfy⟩ ↦ ⟨⟨x, y, hxy, hfx, hfy⟩, heD⟩⟩

/-- When `C` and `D` are disjoint, deleting `D` does not change `contractSetoid C`. -/
theorem contractSetoid_deleteEdges_of_disjoint {C D : Set β} (hCD : Disjoint C D) :
    (G.deleteEdges D).contractSetoid C = G.contractSetoid C := by
  rw [contractSetoid_def, contractSetoid_def]
  congr 1
  ext x y
  simp only [deleteEdges_isLink]
  exact ⟨fun ⟨e, heC, he, _⟩ ↦ ⟨e, heC, he⟩,
    fun ⟨e, heC, he⟩ ↦ ⟨e, heC, he, disjoint_left.mp hCD heC⟩⟩

/-- Heterogeneous equality form of `(G \ D) / C = (G / C) \ D` for disjoint edge sets `C` and
`D`. -/
theorem heq_deleteEdges_contractEdges_of_disjoint {C D : Set β} (hCD : Disjoint C D) :
    HEq ((G.deleteEdges D).contractEdges C) ((G.contractEdges C).deleteEdges D) := by
  have hs := G.contractSetoid_deleteEdges_of_disjoint hCD
  have h1 : (G.deleteEdges D).contractEdges C =
      (G.deleteEdges (D ∪ C)).map (Quotient.mk ((G.deleteEdges D).contractSetoid C)) := by
    rw [contractEdges, deleteEdges_deleteEdges, contractProj]
  have h2 : (G.contractEdges C).deleteEdges D =
      (G.deleteEdges (D ∪ C)).map (Quotient.mk (G.contractSetoid C)) := by
    rw [contractEdges, map_deleteEdges, deleteEdges_deleteEdges, union_comm, contractProj]
  rw [h1, h2]
  exact hs ▸ HEq.rfl

/-- Cast equality form of `(G \ D) / C = (G / C) \ D` along `contractSetoid_deleteEdges_of_disjoint`
for disjoint edge sets `C` and `D`. -/
theorem cast_deleteEdges_contractEdges_of_disjoint {C D : Set β} (hCD : Disjoint C D) :
    cast (by rw [G.contractSetoid_deleteEdges_of_disjoint hCD])
      ((G.deleteEdges D).contractEdges C) = (G.contractEdges C).deleteEdges D :=
  eq_of_heq ((cast_heq _ _).trans (G.heq_deleteEdges_contractEdges_of_disjoint hCD))

/-- Canonical multigraph isomorphism `(G \ D) / C ≅ (G / C) \ D` (acting as the identity on edges
and on vertex equivalence classes) when `Disjoint C D`. -/
def deleteEdgesContractEdgesIso (G : Graph α β) {C D : Set β} (hCD : Disjoint C D) :
    Iso ((G.deleteEdges D).contractEdges C) ((G.contractEdges C).deleteEdges D) := by
  let hs := G.contractSetoid_deleteEdges_of_disjoint hCD
  let qEquiv : Quotient ((G.deleteEdges D).contractSetoid C) ≃ Quotient (G.contractSetoid C) :=
    { toFun := Quotient.lift (G.contractProj C) fun _ _ hab ↦ Quotient.sound (hs ▸ hab)
      invFun := Quotient.lift ((G.deleteEdges D).contractProj C)
        fun _ _ hab ↦ Quotient.sound (hs.symm ▸ hab)
      left_inv := Quotient.ind fun _ ↦ rfl
      right_inv := Quotient.ind fun _ ↦ rfl }
  refine
    { vertexEquiv :=
        { toFun := fun u ↦ ⟨qEquiv u.val, by
            obtain ⟨x, hx, hxu⟩ := (by simpa using u.property :
              ∃ x ∈ V(G), (G.deleteEdges D).contractProj C x = u.val)
            exact (by simpa using ⟨x, hx, by rw [← hxu]; rfl⟩)⟩
          invFun := fun v ↦ ⟨qEquiv.symm v.val, by
            obtain ⟨x, hx, hxv⟩ := (by simpa using v.property :
              ∃ x ∈ V(G), G.contractProj C x = v.val)
            exact (by simpa using ⟨x, hx, by rw [← hxv]; rfl⟩)⟩
          left_inv := fun u ↦ Subtype.ext (qEquiv.left_inv u.val)
          right_inv := fun v ↦ Subtype.ext (qEquiv.right_inv v.val) }
      edgeEquiv :=
        { toFun := fun e ↦ ⟨e.val, by
            obtain ⟨⟨heG, heD⟩, heC⟩ := e.property
            exact ⟨⟨heG, heC⟩, heD⟩⟩
          invFun := fun e ↦ ⟨e.val, by
            obtain ⟨⟨heG, heC⟩, heD⟩ := e.property
            exact ⟨⟨heG, heD⟩, heC⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_isLink_iff := fun e u v ↦ by
        simp only [deleteEdges_isLink, contractEdges_isLink]
        constructor
        · rintro ⟨⟨x, y, hxy, heC, hxu, hyv⟩, heD⟩
          refine ⟨x, y, ⟨hxy, heD⟩, heC, ?_, ?_⟩
          exacts [qEquiv.injective hxu, qEquiv.injective hyv]
        · rintro ⟨x, y, ⟨hxy, heD⟩, heC, hxu, hyv⟩
          exact ⟨⟨x, y, hxy, heC, congrArg qEquiv hxu, congrArg qEquiv hyv⟩, heD⟩ }

/-- The vertex equivalence of `Graph.deleteEdgesContractEdgesIso` maps the class of `x ∈ V(G)`
under `(G \ D).contractProj C` to `G.contractProj C x`. -/
@[simp]
theorem coe_deleteEdgesContractEdgesIso_vertexEquiv_apply {C D : Set β} (hCD : Disjoint C D)
    {x : α} (hx : x ∈ V(G)) :
    ((G.deleteEdgesContractEdgesIso hCD).vertexEquiv
      ⟨(G.deleteEdges D).contractProj C x, by simp [mem_image_of_mem _ hx]⟩ :
        Quotient (G.contractSetoid C)) = G.contractProj C x := by
  rw [deleteEdgesContractEdgesIso]; rfl

/-- The edge equivalence of `Graph.deleteEdgesContractEdgesIso` acts as the identity on underlying
edge labels. -/
@[simp]
theorem coe_deleteEdgesContractEdgesIso_edgeEquiv_apply {C D : Set β} (hCD : Disjoint C D)
    (e : E((G.deleteEdges D).contractEdges C)) :
    ((G.deleteEdgesContractEdgesIso hCD).edgeEquiv e : β) = e.val := by
  rw [deleteEdgesContractEdgesIso]; rfl

/-- Restricting `G` to an arbitrary set `R : Set β` restricts `G.cycleMatroid` to `E(G) ∩ R`. -/
theorem cycleMatroid_restrict_eq_restrict_inter (G : Graph α β) (R : Set β) :
    (G.restrict R).cycleMatroid = G.cycleMatroid ↾ (E(G) ∩ R) := by
  refine ext_indep (by simp) fun I hI ↦ ?_
  have hIR : I ⊆ R := hI.trans inter_subset_right
  have hIE : I ⊆ E(G) := hI.trans inter_subset_left
  simp [restrict_indep_iff, restrict_restrict, inter_eq_right.mpr hIR, hIE, and_comm]

/-- For `R ⊆ E(G)`, the cycle matroid of `G.restrict R` equals `G.cycleMatroid ↾ R`. -/
theorem cycleMatroid_restrict {R : Set β} (hR : R ⊆ E(G)) :
    (G.restrict R).cycleMatroid = G.cycleMatroid ↾ R := by
  rw [G.cycleMatroid_restrict_eq_restrict_inter R, inter_eq_right.mpr hR]

/-- Deleting any edge set `D` from `G` deletes `D` from `G.cycleMatroid`. -/
@[simp]
theorem cycleMatroid_deleteEdges (G : Graph α β) (D : Set β) :
    (G.deleteEdges D).cycleMatroid = G.cycleMatroid ＼ D := by
  rw [← restrict_edgeSet_sdiff_eq_deleteEdges, cycleMatroid_restrict sdiff_subset,
    ← restrict_compl, cycleMatroid_ground]

/-- Deleting any edge set `D` from `G` contracts `D` in the bond matroid `G.bondMatroid`. -/
@[simp]
theorem bondMatroid_deleteEdges (G : Graph α β) (D : Set β) :
    (G.deleteEdges D).bondMatroid = G.bondMatroid ／ D := by
  rw [bondMatroid_def, cycleMatroid_deleteEdges, dual_delete, bondMatroid_def]

private theorem contractEdges_deleteEdges_reachable_iff {C K : Set β} (hKC : Disjoint K C)
    {x y : α} (hx : x ∈ V(G)) :
    ((G.contractEdges C).deleteEdges K).Reachable (G.contractProj C x) (G.contractProj C y) ↔
      (G.deleteEdges K).Reachable x y := by
  have hleCK : G.restrict C ≤ G.deleteEdges K :=
    ⟨subset_rfl, fun e a b ⟨heC, hab⟩ ↦ ⟨hab, disjoint_right.mp hKC heC⟩⟩
  constructor
  · intro hr
    obtain ⟨-, ⟨q⟩⟩ := reachable_def.mp hr; clear hr
    have hlift : ∀ {u v} (w : ((G.contractEdges C).deleteEdges K).Walk u v) {a b : α},
        a ∈ V(G) → G.contractProj C a = u → G.contractProj C b = v →
          (G.deleteEdges K).Reachable a b := by
      intro u v w
      induction w with
      | nil =>
        intro a b ha hau hbv
        exact ((G.contractProj_eq_iff_reachable_restrict ha).mp (hau.trans hbv.symm)).mono hleCK
      | @cons u m v e he w' ih =>
        intro a b ha hau hbv
        rw [deleteEdges_isLink, contractEdges_isLink] at he
        obtain ⟨⟨x₁, y₁, hx₁y₁, _, hx₁u, hy₁m⟩, heK⟩ := he
        have hax₁ : (G.deleteEdges K).Reachable a x₁ :=
          ((G.contractProj_eq_iff_reachable_restrict ha).mp (hau.trans hx₁u.symm)).mono hleCK
        have hx₁y₁' : (G.deleteEdges K).Reachable x₁ y₁ :=
          IsLink.reachable (e := e) (by rw [deleteEdges_isLink]; exact ⟨hx₁y₁, heK⟩)
        exact hax₁.trans (hx₁y₁'.trans (ih hx₁y₁.right_mem hy₁m hbv))
    exact hlift q hx rfl rfl
  · intro hr
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp hr; clear hr
    induction p with
    | nil =>
      exact Reachable.refl (by simp [mem_image_of_mem _ hx])
    | @cons a b _ e he p' ih =>
      rw [deleteEdges_isLink] at he
      obtain ⟨hab, heK⟩ := he
      by_cases heC : e ∈ C
      · have heq : G.contractProj C a = G.contractProj C b :=
          Quotient.sound (Relation.EqvGen.rel _ _ ⟨e, heC, hab⟩)
        rw [heq]
        exact ih hab.right_mem
      · have hstep : ((G.contractEdges C).deleteEdges K).Reachable
            (G.contractProj C a) (G.contractProj C b) :=
          IsLink.reachable (e := e) (by
            rw [deleteEdges_isLink, contractEdges_isLink]
            exact ⟨⟨a, b, hab, heC, rfl, rfl⟩, heK⟩)
        exact hstep.trans (ih hab.right_mem)

/-- Contracting any edge set `C` in `G` deletes `C` from the bond matroid `G.bondMatroid`. -/
@[simp]
theorem bondMatroid_contractEdges (G : Graph α β) (C : Set β) :
    (G.contractEdges C).bondMatroid = G.bondMatroid ＼ C := by
  refine ext_indep (by simp) fun K hK ↦ ?_
  rw [bondMatroid_ground, edgeSet_contractEdges, subset_sdiff] at hK
  rw [bondMatroid_indep_iff, delete_indep_iff, bondMatroid_indep_iff]
  have hKE : K ⊆ E(G.contractEdges C) := by simpa [subset_sdiff] using hK
  simp only [hKE, hK.1, hK.2, true_and, and_true]
  constructor
  · intro h x y
    refine ⟨Reachable.mono deleteEdges_le, fun hr ↦ ?_⟩
    have hx : x ∈ V(G) := hr.left_mem
    have hr0 : (G.contractEdges C).Reachable (G.contractProj C x) (G.contractProj C y) := by
      simpa using (G.contractEdges_deleteEdges_reachable_iff (empty_disjoint C) hx).mpr
        (by simpa using hr)
    exact (G.contractEdges_deleteEdges_reachable_iff hK.2 hx).mp (h.mpr hr0)
  · intro h u v
    refine ⟨Reachable.mono deleteEdges_le, fun hr ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ V(G), G.contractProj C x = u := by simpa using hr.left_mem
    obtain ⟨y, -, rfl⟩ : ∃ y ∈ V(G), G.contractProj C y = v := by simpa using hr.right_mem
    have hrG : G.Reachable x y := by
      simpa using (G.contractEdges_deleteEdges_reachable_iff (empty_disjoint C) hx).mp
        (by simpa using hr)
    exact (G.contractEdges_deleteEdges_reachable_iff hK.2 hx).mpr (h.mpr hrG)

/-- Contracting any edge set `C` in `G` contracts `C` in the cycle matroid `G.cycleMatroid`. -/
@[simp]
theorem cycleMatroid_contractEdges (G : Graph α β) (C : Set β) :
    (G.contractEdges C).cycleMatroid = G.cycleMatroid ／ C := by
  rw [← bondMatroid_dual, bondMatroid_contractEdges, bondMatroid_def, dual_delete_dual]

end ContractionAndMinors

/-! ### Non-Vacuity Witnesses on Nontrivial Multigraphs -/

section Witnesses

/-- Non-vacuity witness on `Bool`: the 2-vertex, 2-edge loopless digon
`G = Graph.banana false true Set.univ` has `Set.univ` as both a 2-element circuit of
`G.cycleMatroid` and a 2-element circuit (bond) of `G.bondMatroid`, while contracting the single
edge `{false}` turns the surviving parallel nonloop edge `true` into a loop of `G / {false}` and of
`(G / {false}).cycleMatroid = G.cycleMatroid ／ {false}`. -/
theorem exists_loopless_nontrivial_circuit_bond_and_contractEdges_isLoop_bool :
    ∃ G : Graph Bool Bool,
      V(G).Nontrivial ∧ G.Loopless ∧
        G.cycleMatroid.IsCircuit Set.univ ∧ G.bondMatroid.IsCircuit Set.univ ∧
        ¬ G.cycleMatroid.IsLoop true ∧
        (G.contractEdges {false}).IsLoopAt true (G.contractProj {false} false) ∧
        (G.contractEdges {false}).cycleMatroid.IsLoop true := by
  let G : Graph Bool Bool := Graph.banana false true Set.univ
  have hV : V(G).Nontrivial := ⟨false, by simp [G], true, by simp [G], Bool.false_ne_true⟩
  have hloop : G.Loopless := ⟨fun e x hx ↦ by simp [G] at hx⟩
  have hf : G.IsLink false false true := by simp [G]
  have ht : G.IsLink true true false := by simp [G]
  let c : G.Walk false false := Walk.cons false hf ht.toWalk
  have hc : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨ht.isPath_toWalk_iff.mpr Bool.false_ne_true.symm, by simp⟩
  have hcedges : {e | e ∈ c.edges} = (Set.univ : Set Bool) := by
    ext b; cases b <;> simp [c]
  have hC : G.cycleMatroid.IsCircuit Set.univ :=
    cycleMatroid_isCircuit_iff.mpr ⟨false, by simp [G], c, hc, hcedges⟩
  have hB : G.bondMatroid.IsCircuit Set.univ :=
    bondMatroid_isCircuit_iff.mpr (isBond_banana Bool.false_ne_true univ_nonempty)
  have hnotL : ¬ G.cycleMatroid.IsLoop true := by
    rw [cycleMatroid_isLoop_iff_exists_isLoopAt]
    rintro ⟨x, hx⟩; exact hloop.not_isLoopAt true x hx
  have hproj : G.contractProj {false} false = G.contractProj {false} true :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨false, mem_singleton false, hf⟩)
  have hcloop : (G.contractEdges {false}).IsLoopAt true (G.contractProj {false} false) := by
    rw [← isLink_self_iff, contractEdges_isLink]
    exact ⟨false, true, by simp [G], Bool.false_ne_true.symm, rfl, hproj.symm⟩
  have hmloop : (G.contractEdges {false}).cycleMatroid.IsLoop true :=
    cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨_, hcloop⟩
  exact ⟨G, hV, hloop, hC, hB, hnotL, hcloop, hmloop⟩

end Witnesses

end Graph
