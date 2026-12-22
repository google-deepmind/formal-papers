module

public import PaperLib.Combinatorics.SimpleGraph.FlowLattice
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith

/-!
# Bacher–de la Harpe–Nagnibeda Separability of Integral Flow Lattices

This module establishes the Bacher–de la Harpe–Nagnibeda orthogonal decomposition / separability
theorem (`[bhpn97, Proposition 4]`): if the integral flow lattice $\mathcal{F}(G)$ of a finite
connected bridgeless simple graph $G$ decomposes as a nontrivial orthogonal direct sum
$L_0 \oplus_\perp L_1$, then $G$ is separable (has a cut-vertex $v$ and admits a wedge decomposition
$G = G_0 \cup G_1$ meeting only at $v$ with nontrivial flow spaces
$\mathcal{F}(G) = \mathcal{F}(G_0) \oplus_\perp \mathcal{F}(G_1)$).

## Main declarations

* `SimpleGraph.IsSeparableWedgeAt`, `SimpleGraph.isSeparableWedgeAt_iff`,
  `SimpleGraph.IsOrthogonalFlowSplit.exists_isCutVertex_of_connected`,
  `SimpleGraph.exists_isSeparableWedgeAt_of_isCutVertex_of_bridgeless`,
  `SimpleGraph.IsOrthogonalFlowSplit.exists_isSeparableWedgeAt_of_connected_of_bridgeless`,
  `SimpleGraph.exists_nontrivial_isOrthogonalFlowSplit_iff_exists_isCutVertex`:
  Bacher–de la Harpe–Nagnibeda separability theorem (`[bhpn97, Proposition 4]`).
* `[Nontrivial]` positive and negative witnesses:
  `SimpleGraph.not_exists_nontrivial_isOrthogonalFlowSplit_completeGraph_fin_three`,
  `SimpleGraph.not_exists_nontrivial_isOrthogonalFlowSplit_completeGraph_fin_four`,
  `SimpleGraph.bowtieGraph`, `SimpleGraph.exists_nontrivial_isOrthogonalFlowSplit_bowtieGraph`.

## References

* Joe Boninger, Joshua Evan Greene, *Special Alternating Knots are Band Prime*, arXiv:2310.19648
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open scoped BigOperators

section BHPNSeparability

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def inducedSpanningSubgraph (G : SimpleGraph V) (B : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ B ∧ v ∈ B
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ ↦ ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun v ⟨h, _, _⟩ ↦ G.loopless.irrefl v h⟩

omit [Fintype V] [LinearOrder V] in
private lemma inducedSpanningSubgraph_le (G : SimpleGraph V) (B : Set V) :
    inducedSpanningSubgraph G B ≤ G :=
  fun _ _ h ↦ h.1

omit [Fintype V] [LinearOrder V] [DecidableRel G.Adj] in
private lemma isCycle_append_ear_path {H : SimpleGraph V} (hHG : H ≤ G) {U : Set V}
    {u v : V} (huv : u ≠ v)
    (R : G.Walk u v) (hR_path : R.IsPath)
    (hR_int : ∀ x ∈ R.support, x ∈ U → x = u ∨ x = v)
    (hR_edges : ∀ e ∈ R.edges, e ∉ H.edgeSet)
    (P : H.Walk v u) (hP_path : P.IsPath)
    (hP_verts : ∀ x ∈ P.support, x ∈ U) :
    (R.append (P.map (Hom.ofLE hHG))).IsCycle := by
  let PG : G.Walk v u := P.map (Hom.ofLE hHG)
  have hPG_path : PG.IsPath := hP_path.map (f := Hom.ofLE hHG) Function.injective_id
  have hPG_verts : ∀ x ∈ PG.support, x ∈ U := by
    intro x hx
    simp only [PG, Walk.support_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hP_verts y hy
  have hPG_edges : ∀ e ∈ PG.edges, e ∈ H.edgeSet := by
    intro e he
    simp only [PG, Walk.edges_map, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    simpa [Hom.coe_ofLE] using P.edges_subset_edgeSet he'
  rw [Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isTrail_def, Walk.edges_append, List.nodup_append]
    refine ⟨hR_path.isTrail.edges_nodup, hPG_path.isTrail.edges_nodup, fun e heR e' heP heq ↦ ?_⟩
    subst heq
    exact hR_edges e heR (hPG_edges e heP)
  · intro hnil
    have hlen : R.length + PG.length = 0 := by
      have := congrArg Walk.length hnil
      change (R.append PG).length = 0 at this
      simpa using this
    have hRpos : 0 < R.length := by
      by_contra h0
      have : R.length = 0 := by omega
      exact huv (Walk.eq_of_length_eq_zero this)
    omega
  · have hsup : (R.append PG).support.tail = R.support.tail ++ PG.support.tail := by
      rw [Walk.support_append]
      cases hRsup : R.support with
      | nil => exact (Walk.support_ne_nil R hRsup).elim
      | cons a l => rfl
    have hR_tail : R.support.tail.Nodup := by
      cases hR : R with
      | nil => exact huv rfl |>.elim
      | cons _ _ =>
        have hnd := hR_path.support_nodup
        rw [hR, Walk.support_cons] at hnd
        exact hnd.of_cons
    have hPG_tail : PG.support.tail.Nodup := by
      cases hP : PG with
      | nil => exact huv rfl |>.elim
      | cons _ _ =>
        have hnd := hPG_path.support_nodup
        rw [hP, Walk.support_cons] at hnd
        exact hnd.of_cons
    rw [hsup, List.nodup_append]
    refine ⟨hR_tail, hPG_tail, fun x hxR y hyP hxy ↦ ?_⟩
    subst hxy
    have hxU : x ∈ U := hPG_verts x (List.mem_of_mem_tail hyP)
    rcases hR_int x (List.mem_of_mem_tail hxR) hxU with rfl | rfl
    · have hnd := hR_path.support_nodup
      cases hR : R with
      | nil => exact huv rfl
      | cons _ _ =>
        rw [hR, Walk.support_cons] at hnd hxR
        exact (List.nodup_cons.mp hnd).1 hxR
    · have hnd := hPG_path.support_nodup
      cases hP : PG with
      | nil => exact huv rfl
      | cons _ _ =>
        rw [hP, Walk.support_cons] at hnd hyP
        exact (List.nodup_cons.mp hnd).1 hyP

private lemma walkSignedChain_eq_pm_toFlow {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    (fun e : G.edgeFinset ↦ walkSignedChain c e.val) = (SimpleCycle.ofWalk c hc).toFlow ∨
      (fun e : G.edgeFinset ↦ walkSignedChain c e.val) = -(SimpleCycle.ofWalk c hc).toFlow := by
  let γ : SimpleCycle G := SimpleCycle.ofWalk c hc
  let f : G.edgeFinset → ℤ := fun e ↦ walkSignedChain c e.val
  change f = γ.toFlow ∨ f = -γ.toFlow
  have h3 := γ.three_le_length
  have hpos : 0 < γ.edges.card := by
    rw [← SimpleCycle.length_def]
    exact lt_of_lt_of_le (by decide : 0 < 3) h3
  obtain ⟨e_a_raw, he_a⟩ := Finset.card_pos.mp hpos
  let e_a : G.edgeFinset := ⟨e_a_raw, G.mem_edgeFinset.mpr (γ.edges_subset_edgeSet he_a)⟩
  have hmul := fun e : G.edgeFinset ↦
    cycleSignedBoundary_mul_eq_walkSignedChain_mul hc rfl e_a.val e.val
  have h1 : γ.toFlow e_a * γ.toFlow e_a = 1 := by
    rw [γ.toFlow_mul_self e_a, ite_eq_left_iff.mpr fun h ↦ (h he_a).elim]
  have h2 : f e_a * f e_a = 1 :=
    walkSignedChain_mul_self_of_isTrail_of_mem hc.isTrail
      ((SimpleCycle.mem_edges_ofWalk_iff c hc e_a.val).mp he_a)
  have hsq : γ.toFlow e_a * f e_a = 1 ∨ γ.toFlow e_a * f e_a = -1 :=
    mul_self_eq_one_iff.mp (by
      calc (γ.toFlow e_a * f e_a) * (γ.toFlow e_a * f e_a)
          = (γ.toFlow e_a * γ.toFlow e_a) * (f e_a * f e_a) := by ring
        _ = 1 := by rw [h1, h2, mul_one])
  have hne : f e_a ≠ 0 :=
    (walkSignedChain_ne_zero_iff_of_isTrail hc.isTrail e_a.val).mpr
      ((SimpleCycle.mem_edges_ofWalk_iff c hc e_a.val).mp he_a)
  rcases hsq with hpos1 | hneg1
  · left
    ext e
    have hmul_e : γ.toFlow e_a * γ.toFlow e = f e_a * f e := hmul e
    have h_eq_ea : γ.toFlow e_a = f e_a := by
      calc γ.toFlow e_a = γ.toFlow e_a * (γ.toFlow e_a * f e_a) := by rw [hpos1, mul_one]
        _ = (γ.toFlow e_a * γ.toFlow e_a) * f e_a := by ring
        _ = f e_a := by rw [h1, one_mul]
    rw [h_eq_ea] at hmul_e
    exact (mul_left_cancel₀ hne hmul_e).symm
  · right
    ext e
    have hmul_e : γ.toFlow e_a * γ.toFlow e = f e_a * f e := hmul e
    have h_eq_ea : γ.toFlow e_a = -f e_a := by
      calc γ.toFlow e_a = -(γ.toFlow e_a * (γ.toFlow e_a * f e_a)) := by rw [hneg1]; ring
        _ = -((γ.toFlow e_a * γ.toFlow e_a) * f e_a) := by ring
        _ = -f e_a := by rw [h1, one_mul]
    rw [h_eq_ea, neg_mul] at hmul_e
    have hneg_e : -γ.toFlow e = f e := mul_left_cancel₀ hne (by linarith)
    simpa [Pi.neg_apply] using hneg_e.symm

/-- **Ear-Extension Color Propagation**: for any orthogonal splitting $\mathcal{F}(G) = L_0
\oplus_\perp L_1$, if a subgraph $H \le G$ on a vertex set $U \subseteq V$ induces a
`2`-vertex-connected graph `(H.induce U).IsVertexConnected 2` with all its flows in $L_0$, and
$R : G.\mathrm{Walk}\; u\; v$ ($u \ne v$, $u, v \in U$) is an ear, then the enlarged subgraph
$H \cup R$ still has all its flows in $L_0$. -/
private lemma ear_extension_flows_le {L₀ L₁ : Submodule ℤ (G.edgeFinset → ℤ)}
    (hsplit : G.IsOrthogonalFlowSplit L₀ L₁)
    {H : SimpleGraph V} [DecidableRel H.Adj] (hHG : H ≤ G)
    (hH_le : G.subgraphFlowSubmodule H hHG ≤ L₀)
    {U : Set V}
    (hU_verts : ∀ x y, H.Adj x y → x ∈ U ∧ y ∈ U)
    (hU_2conn : (H.induce U).IsVertexConnected 2)
    {u v : V} (huU : u ∈ U) (hvU : v ∈ U) (huv : u ≠ v)
    (R : G.Walk u v) (hR_path : R.IsPath)
    (hR_int : ∀ x ∈ R.support, x ∈ U → x = u ∨ x = v)
    (hR_edges : ∀ e ∈ R.edges, e ∉ H.edgeSet) :
    let H' : SimpleGraph V := H ⊔ R.toSubgraph.spanningCoe
    ∀ [DecidableRel H'.Adj],
      G.subgraphFlowSubmodule H' (sup_le hHG (fun _ _ h ↦ h.adj_sub)) ≤ L₀ := by
  classical
  intro H' _
  have hH'G : H' ≤ G := sup_le hHG (fun _ _ h ↦ h.adj_sub)
  have hH_conn : (H.induce U).Connected := (isVertexConnected_two_iff.mp hU_2conn).2.1
  obtain ⟨P_raw⟩ := hH_conn.preconnected ⟨v, hvU⟩ ⟨u, huU⟩
  let P_ind := P_raw.bypass
  have hP_ind_path : P_ind.IsPath := P_raw.bypass_isPath
  let P : H.Walk v u := P_ind.map (Embedding.induce (G := H) U).toHom
  have hP_path : P.IsPath := hP_ind_path.map (Embedding.induce (G := H) U).injective
  have hP_verts : ∀ x ∈ P.support, x ∈ U := by
    intro x hx
    change x ∈ (P_ind.map (Embedding.induce (G := H) U).toHom).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.property
  obtain ⟨w_ind, hw_adj, heP_ind_mem⟩ : ∃ (w : U) (_ : (H.induce U).Adj ⟨v, hvU⟩ w),
      s(⟨v, hvU⟩, w) ∈ P_ind.edges := by
    cases hP_eq : P_ind with
    | nil => exact (huv rfl).elim
    | @cons _ w _ hvw rest => exact ⟨w, hvw, by simp⟩
  let eP_ind : Sym2 U := s(⟨v, hvU⟩, w_ind)
  let eP : Sym2 V := s(v, w_ind.val)
  have heP_P : eP ∈ P.edges := by
    change eP ∈ (P_ind.map (Embedding.induce (G := H) U).toHom).edges
    rw [Walk.edges_map]
    exact List.mem_map.mpr ⟨eP_ind, heP_ind_mem, rfl⟩
  have hU_2edge : (H.induce U).IsEdgeConnected 2 := hU_2conn.isEdgeConnected
  have hreach_del : ((H.induce U).deleteEdges {eP_ind}).Reachable ⟨v, hvU⟩ ⟨u, huU⟩ :=
    (isEdgeConnected_two_iff_forall_preconnected.mp hU_2edge eP_ind) ⟨v, hvU⟩ ⟨u, huU⟩
  obtain ⟨Q_raw⟩ := hreach_del
  let Q_del := Q_raw.bypass
  have hQ_del_path : Q_del.IsPath := Q_raw.bypass_isPath
  let Q_ind : (H.induce U).Walk ⟨v, hvU⟩ ⟨u, huU⟩ := Q_del.map (Hom.ofLE (deleteEdges_le _))
  have hQ_ind_path : Q_ind.IsPath :=
    hQ_del_path.map (f := Hom.ofLE (deleteEdges_le _)) Function.injective_id
  let Q : H.Walk v u := Q_ind.map (Embedding.induce (G := H) U).toHom
  have hQ_path : Q.IsPath := hQ_ind_path.map (Embedding.induce (G := H) U).injective
  have hQ_verts : ∀ x ∈ Q.support, x ∈ U := by
    intro x hx
    change x ∈ (Q_ind.map (Embedding.induce (G := H) U).toHom).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact y.property
  have heP_not_Q : eP ∉ Q.edges := by
    intro hmem
    change eP ∈ (Q_ind.map (Embedding.induce (G := H) U).toHom).edges at hmem
    rw [Walk.edges_map] at hmem
    obtain ⟨e₁, he₁, heq⟩ := List.mem_map.mp hmem
    change e₁ ∈ (Q_del.map (Hom.ofLE (deleteEdges_le _))).edges at he₁
    rw [Walk.edges_map] at he₁
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.mp he₁
    have he₂_edge : e₂ ∈ ((H.induce U).deleteEdges {eP_ind}).edgeSet :=
      Q_del.edges_subset_edgeSet he₂
    rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at he₂_edge
    apply he₂_edge.2
    have hinj : Function.Injective (Sym2.map ((Embedding.induce (G := H) U) : U → V)) :=
      Sym2.map.injective Subtype.val_injective
    apply hinj
    simpa [Hom.coe_ofLE, eP, eP_ind] using heq
  let c₁ : G.Walk u u := R.append (P.map (Hom.ofLE hHG))
  let c₂ : G.Walk u u := R.append (Q.map (Hom.ofLE hHG))
  have hc₁ : c₁.IsCycle :=
    isCycle_append_ear_path hHG huv R hR_path hR_int hR_edges P hP_path hP_verts
  have hc₂ : c₂.IsCycle :=
    isCycle_append_ear_path hHG huv R hR_path hR_int hR_edges Q hQ_path hQ_verts
  let γ₁ : SimpleCycle G := SimpleCycle.ofWalk c₁ hc₁
  let γ₂ : SimpleCycle G := SimpleCycle.ofWalk c₂ hc₂
  let f₁ : G.edgeFinset → ℤ := fun e ↦ walkSignedChain c₁ e.val
  let f₂ : G.edgeFinset → ℤ := fun e ↦ walkSignedChain c₂ e.val
  have hf₁_eq_pm : f₁ = γ₁.toFlow ∨ f₁ = -γ₁.toFlow := walkSignedChain_eq_pm_toFlow c₁ hc₁
  have hf₂_eq_pm : f₂ = γ₂.toFlow ∨ f₂ = -γ₂.toFlow := walkSignedChain_eq_pm_toFlow c₂ hc₂
  have hf₁_flow : f₁ ∈ G.flowSpace := by
    rcases hf₁_eq_pm with h | h <;> rw [h]
    · exact γ₁.toFlow_mem_flowSpace
    · exact G.flowSpace.neg_mem γ₁.toFlow_mem_flowSpace
  have hf₂_flow : f₂ ∈ G.flowSpace := by
    rcases hf₂_eq_pm with h | h <;> rw [h]
    · exact γ₂.toFlow_mem_flowSpace
    · exact G.flowSpace.neg_mem γ₂.toFlow_mem_flowSpace
  have hf₁_mem : f₁ ∈ L₀ ∨ f₁ ∈ L₁ := by
    rcases hsplit.toFlow_mem_or_mem γ₁ with h | h <;> rcases hf₁_eq_pm with h1 | h1 <;> rw [h1]
    · exact Or.inl h
    · exact Or.inl (L₀.neg_mem h)
    · exact Or.inr h
    · exact Or.inr (L₁.neg_mem h)
  have hf₂_mem : f₂ ∈ L₀ ∨ f₂ ∈ L₁ := by
    rcases hsplit.toFlow_mem_or_mem γ₂ with h | h <;> rcases hf₂_eq_pm with h2 | h2 <;> rw [h2]
    · exact Or.inl h
    · exact Or.inl (L₀.neg_mem h)
    · exact Or.inr h
    · exact Or.inr (L₁.neg_mem h)
  have hdiff_in_L₀ : f₁ - f₂ ∈ L₀ := by
    apply hH_le
    rw [mem_subgraphFlowSubmodule_iff]
    refine ⟨G.flowSpace.sub_mem hf₁_flow hf₂_flow, fun e hne ↦ ?_⟩
    have hval : (f₁ - f₂) e =
        walkSignedChain (P.map (Hom.ofLE hHG)) e.val -
          walkSignedChain (Q.map (Hom.ofLE hHG)) e.val := by
      simp only [Pi.sub_apply, f₁, f₂, c₁, c₂, walkSignedChain_append]
      ring
    rw [hval] at hne
    by_contra he_not_H
    have he_not_P : e.val ∉ (P.map (Hom.ofLE hHG)).edges := by
      intro hmem
      rw [Walk.edges_map] at hmem
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
      have he_eq : e' = e.val := by simpa [Hom.coe_ofLE] using heq
      exact he_not_H (H.mem_edgeFinset.mpr (he_eq ▸ P.edges_subset_edgeSet he'))
    have he_not_Q : e.val ∉ (Q.map (Hom.ofLE hHG)).edges := by
      intro hmem
      rw [Walk.edges_map] at hmem
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
      have he_eq : e' = e.val := by simpa [Hom.coe_ofLE] using heq
      exact he_not_H (H.mem_edgeFinset.mpr (he_eq ▸ Q.edges_subset_edgeSet he'))
    rw [walkSignedChain_eq_zero_of_notMem_edges he_not_P,
      walkSignedChain_eq_zero_of_notMem_edges he_not_Q, sub_self] at hne
    exact hne rfl
  have hdiff_ne_zero : f₁ - f₂ ≠ 0 := by
    intro h0
    have heP_H : eP ∈ H.edgeSet := P.edges_subset_edgeSet heP_P
    have heP_G : eP ∈ G.edgeFinset := G.mem_edgeFinset.mpr (edgeSet_mono hHG heP_H)
    have h0_eP : (f₁ - f₂) ⟨eP, heP_G⟩ = 0 := congrFun h0 ⟨eP, heP_G⟩
    have hval : (f₁ - f₂) ⟨eP, heP_G⟩ =
        walkSignedChain (P.map (Hom.ofLE hHG)) eP - walkSignedChain (Q.map (Hom.ofLE hHG)) eP := by
      simp only [Pi.sub_apply, f₁, f₂, c₁, c₂, walkSignedChain_append]
      ring
    have heP_in_PG : eP ∈ (P.map (Hom.ofLE hHG)).edges := by
      rw [Walk.edges_map]
      exact List.mem_map.mpr ⟨eP, heP_P, by simp [Hom.coe_ofLE]⟩
    have heP_not_QG : eP ∉ (Q.map (Hom.ofLE hHG)).edges := by
      intro hmem
      rw [Walk.edges_map, List.mem_map] at hmem
      obtain ⟨e', he', heq⟩ := hmem
      have : e' = eP := by simpa [Hom.coe_ofLE] using heq
      exact heP_not_Q (this ▸ he')
    have hP_ne : walkSignedChain (P.map (Hom.ofLE hHG)) eP ≠ 0 :=
      (walkSignedChain_ne_zero_iff_of_isTrail
        (hP_path.map (f := Hom.ofLE hHG) Function.injective_id).isTrail eP).mpr heP_in_PG
    have hQ_eq : walkSignedChain (Q.map (Hom.ofLE hHG)) eP = 0 :=
      walkSignedChain_eq_zero_of_notMem_edges heP_not_QG
    rw [hval, hQ_eq, sub_zero] at h0_eP
    exact hP_ne h0_eP
  have hf₁_in_L₀ : f₁ ∈ L₀ := by
    rcases hf₁_mem with h1 | h1
    · exact h1
    · exfalso
      rcases hf₂_mem with h2 | h2
      · have hf₁_L₀ : f₁ ∈ L₀ := by
          have := L₀.add_mem hdiff_in_L₀ h2
          simpa using this
        have hf₁_zero : f₁ = 0 := Submodule.disjoint_def.mp hsplit.disjoint f₁ hf₁_L₀ h1
        have hγ₁_zero : γ₁.toFlow = 0 := by
          rcases hf₁_eq_pm with h | h
          · exact h.symm.trans hf₁_zero
          · exact neg_eq_zero.mp (h.symm.trans hf₁_zero)
        exact γ₁.toFlow_ne_zero hγ₁_zero
      · have hdiff_L₁ : f₁ - f₂ ∈ L₁ := L₁.sub_mem h1 h2
        exact hdiff_ne_zero
          (Submodule.disjoint_def.mp hsplit.disjoint (f₁ - f₂) hdiff_in_L₀ hdiff_L₁)
  intro g hg
  rw [mem_subgraphFlowSubmodule_iff] at hg
  rcases hg with ⟨hg_flow, hg_supp⟩
  obtain ⟨r₁, hr₁, he₀_R⟩ : ∃ (r₁ : V) (h : G.Adj u r₁), s(u, r₁) ∈ R.edges := by
    cases hR : R with
    | nil => exact (huv rfl).elim
    | @cons _ r₁ _ hr₁ _ => exact ⟨r₁, hr₁, by simp⟩
  let e₀ : G.edgeFinset := ⟨s(u, r₁), G.mem_edgeFinset.mpr hr₁⟩
  have hf₁_e₀_sq : f₁ e₀ * f₁ e₀ = 1 :=
    walkSignedChain_mul_self_of_isTrail_of_mem hc₁.isTrail
      (Walk.edges_append R (P.map (Hom.ofLE hHG)) ▸ List.mem_append_left _ he₀_R)
  have hf₁_e₀ : f₁ e₀ = 1 ∨ f₁ e₀ = -1 := mul_self_eq_one_iff.mp hf₁_e₀_sq
  let coeff : ℤ := g e₀ * f₁ e₀
  let g' : G.edgeFinset → ℤ := g - coeff • f₁
  have hg'_flow : g' ∈ G.flowSpace :=
    G.flowSpace.sub_mem hg_flow (G.flowSpace.smul_mem coeff hf₁_flow)
  have hg'_e₀ : g' e₀ = 0 := by
    simp only [g', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeff]
    rcases hf₁_e₀ with h1 | h1 <;> rw [h1] <;> ring
  have hg'_supp_H' : ∀ e : G.edgeFinset, g' e ≠ 0 → e.val ∈ H'.edgeSet := by
    intro e hne
    by_contra he_not
    apply hne
    have hge : g e = 0 := by_contra fun h ↦
      he_not (by
        have hm := hg_supp e h
        rwa [@mem_edgeFinset V H' e.val H'.fintypeEdgeSet] at hm)
    have hf₁e : f₁ e = 0 := by
      apply walkSignedChain_eq_zero_of_notMem_edges
      intro hmem
      apply he_not
      rw [Walk.edges_append, List.mem_append] at hmem
      rcases hmem with heR | heP
      · have hR_edge : e.val ∈ R.toSubgraph.spanningCoe.edgeSet := by
          induction he_val : e.val using Sym2.ind with
          | _ a b =>
            exact R.adj_toSubgraph_iff_mem_edges.mpr (he_val ▸ heR)
        exact edgeSet_mono le_sup_right hR_edge
      · rw [Walk.edges_map, List.mem_map] at heP
        obtain ⟨e', he', heq⟩ := heP
        have hHedge : e.val ∈ H.edgeSet := by
          have : e' = e.val := by simpa [Hom.coe_ofLE] using heq
          exact this ▸ P.edges_subset_edgeSet he'
        exact edgeSet_mono le_sup_left hHedge
    simp [g', hge, hf₁e]
  have hg'_zero_on_R : ∀ e : G.edgeFinset, e.val ∈ R.edges → g' e = 0 := by
    suffices ∀ (k : ℕ) {a : V} (p : G.Walk a v), p.length = k → p.IsPath →
        (∀ x ∈ p.support, x ∈ R.support) →
        (∀ x ∈ p.support, x ≠ a → x ≠ v → x ∉ U) →
        (∀ e ∈ p.edges, ∀ x, x ∈ e → x ≠ a → x ≠ v →
          ∀ y, H'.Adj x y → s(x, y) ∈ p.edges) →
        (∀ (m : V) (ham : G.Adj a m) (rest : G.Walk m v), p = Walk.cons ham rest →
          g' ⟨s(a, m), G.mem_edgeFinset.mpr ham⟩ = 0) →
        ∀ e : G.edgeFinset, e.val ∈ p.edges → g' e = 0 by
      refine this R.length R rfl hR_path (fun _ h ↦ h)
        (fun x hx hxu hxv hxU ↦ (hR_int x hx hxU).elim hxu hxv)
        (fun e he x hxe hxu hxv y hxy ↦ ?_) ?_
      · rcases hxy with hHxy | hRxy
        · have hxR : x ∈ R.support := Walk.mem_support_of_mem_edges he hxe
          exact ((hR_int x hxR (hU_verts x y hHxy).1).elim hxu hxv).elim
        · exact R.adj_toSubgraph_iff_mem_edges.mp hRxy
      · intro m ham rest hR
        have hr₁_eq : m = r₁ := by
          have := hR_path.eq_snd_of_mem_edges he₀_R
          simpa [hR] using this.symm
        subst hr₁_eq
        exact hg'_e₀
    intro k
    induction k with
    | zero =>
      intro a p hk _ _ _ _ _ e he
      cases p with
      | nil => exact (List.not_mem_nil he).elim
      | cons _ _ => simp at hk
    | succ k ih =>
      intro a p hk hp hsub_sup hint hdeg hfirst e he
      cases p with
      | nil => simp at hk
      | @cons _ m _ ham rest =>
        simp only [Walk.length_cons, Nat.succ_inj] at hk
        rcases List.mem_cons.mp he with he_eq | he_rest
        · have he_sub : e = ⟨s(a, m), G.mem_edgeFinset.mpr ham⟩ := Subtype.ext he_eq
          rw [he_sub]
          exact hfirst m ham rest rfl
        · rcases (Walk.cons_isPath_iff ham rest).mp hp with ⟨hrest_path, ha_not_rest⟩
          refine ih rest hk hrest_path
            (fun x hx ↦ hsub_sup x (List.mem_cons_of_mem _ hx))
            (fun x hx hxm hxv ↦ hint x (List.mem_cons_of_mem _ hx)
              (fun hxa ↦ ha_not_rest (hxa ▸ hx)) hxv)
            (fun e' he' x hxe hxm hxv y hxy ↦ ?_) ?_ e he_rest
          · have hxa : x ≠ a := fun h ↦ ha_not_rest (h ▸ Walk.mem_support_of_mem_edges he' hxe)
            have hmem_deg := hdeg e' (List.mem_cons_of_mem _ he') x hxe hxa hxv y hxy
            rw [Walk.edges_cons, List.mem_cons] at hmem_deg
            rcases hmem_deg with h1 | h2
            · exfalso
              have hxam : x ∈ s(a, m) := h1 ▸ Sym2.mem_mk_left x y
              rcases Sym2.mem_iff.mp hxam with rfl | rfl
              · exact hxa rfl
              · exact hxm rfl
            · exact h2
          · intro n hmn rest' hrest
            have hma : m ≠ a := ham.ne.symm
            have hmv : m ≠ v := by
              intro hmv; subst hmv
              have hm_not : m ∉ rest'.support :=
                (Walk.cons_isPath_iff hmn rest' |>.mp (hrest ▸ hrest_path)).2
              exact hm_not rest'.end_mem_support
            have hm_sum := (G.mem_flowSpace_iff_forall_sum_eq_zero g').mp hg'_flow m
            let emn : G.edgeFinset := ⟨s(m, n), G.mem_edgeFinset.mpr hmn⟩
            have hsingle : (∑ e' : G.edgeFinset, vertexIncidenceSign m e'.val * g' e') =
                vertexIncidenceSign m emn.val * g' emn := by
              refine Finset.sum_eq_single emn (fun e' _ hne ↦ ?_)
                (fun habs ↦ (habs (Finset.mem_univ _)).elim)
              by_cases hme' : m ∈ e'.val
              · by_cases hge'0 : g' e' = 0
                · rw [hge'0, mul_zero]
                · exfalso
                  have he'_H' : e'.val ∈ H'.edgeSet := hg'_supp_H' e' hge'0
                  obtain ⟨y, hy_eq⟩ := Sym2.mem_iff_exists.mp hme'
                  have hmy : H'.Adj m y := H'.mem_edgeSet.mp (hy_eq ▸ he'_H')
                  have hmy_in := hdeg s(a, m) (by simp) m (Sym2.mem_mk_right a m) hma hmv y hmy
                  rw [Walk.edges_cons, hrest, Walk.edges_cons, List.mem_cons,
                    List.mem_cons] at hmy_in
                  rcases hmy_in with h1 | h2 | h3
                  · have he'_eq : e' = ⟨s(a, m), G.mem_edgeFinset.mpr ham⟩ :=
                      Subtype.ext (hy_eq.trans h1)
                    exact hge'0 (he'_eq ▸ hfirst m ham rest rfl)
                  · exact hne (Subtype.ext (hy_eq.trans h2))
                  · have hm_in : m ∈ rest'.support :=
                      rest'.fst_mem_support_of_mem_edges h3
                    exact (Walk.cons_isPath_iff hmn rest' |>.mp (hrest ▸ hrest_path)).2 hm_in
              · rw [vertexIncidenceSign_of_notMem hme', zero_mul]
            rw [hsingle] at hm_sum
            have hnd : ¬ (s(m, n) : Sym2 V).IsDiag := G.not_isDiag_of_mem_edgeSet hmn
            have hsign : vertexIncidenceSign m s(m, n) ≠ 0 :=
              (vertexIncidenceSign_ne_zero_iff_of_not_isDiag hnd).mpr (Sym2.mem_mk_left m n)
            exact (mul_eq_zero.mp hm_sum).resolve_left hsign
  have hg'_in_L₀ : g' ∈ L₀ := by
    apply hH_le
    rw [mem_subgraphFlowSubmodule_iff]
    refine ⟨hg'_flow, fun e hne ↦ ?_⟩
    have heH' : e.val ∈ H'.edgeSet := hg'_supp_H' e hne
    induction he_val : e.val using Sym2.ind with
    | _ a b =>
      have hab_H' : H'.Adj a b := H'.mem_edgeSet.mp (he_val ▸ heH')
      rcases hab_H' with hH_ab | hR_ab
      · exact H.mem_edgeFinset.mpr (he_val ▸ H.mem_edgeSet.mpr hH_ab)
      · exfalso
        have heR : s(a, b) ∈ R.edges := R.adj_toSubgraph_iff_mem_edges.mp hR_ab
        have he_sub : e =
            ⟨s(a, b), G.mem_edgeFinset.mpr (he_val ▸ G.mem_edgeFinset.mp e.property)⟩ :=
          Subtype.ext he_val
        exact hne (he_sub ▸ hg'_zero_on_R
          ⟨s(a, b), G.mem_edgeFinset.mpr (he_val ▸ G.mem_edgeFinset.mp e.property)⟩ heR)
  have hg_eq : g = g' + coeff • f₁ := by simp [g']
  rw [hg_eq]
  exact L₀.add_mem hg'_in_L₀ (L₀.smul_mem coeff hf₁_in_L₀)

/-- **Block Monochromaticity under Orthogonal Flow Splitting**: for any orthogonal splitting
$\mathcal{F}(G) = L_0 \oplus_\perp L_1$ and any block $B$ of $G$, all integer flows supported
within $G[B]$ lie wholly in $L_0$ or wholly in $L_1$. -/
private lemma block_flows_le_or_le {L₀ L₁ : Submodule ℤ (G.edgeFinset → ℤ)}
    (hsplit : G.IsOrthogonalFlowSplit L₀ L₁) {B : Set V} (hB : G.IsBlock B) :
    let GB := inducedSpanningSubgraph G B
    ∀ [DecidableRel GB.Adj],
      G.subgraphFlowSubmodule GB (inducedSpanningSubgraph_le G B) ≤ L₀ ∨
        G.subgraphFlowSubmodule GB (inducedSpanningSubgraph_le G B) ≤ L₁ := by
  classical
  intro GB _
  have hGB_le : GB ≤ G := inducedSpanningSubgraph_le G B
  by_cases hacyc : GB.IsAcyclic
  · left
    intro f hf
    obtain ⟨g, hg, rfl⟩ := hf
    have hg0 : g = 0 := by
      rw [flowSpace_eq_bot_of_isAcyclic hacyc] at hg
      exact hg
    rw [hg0, map_zero]
    exact L₀.zero_mem
  · rw [not_isAcyclic_iff_exists_isCycle] at hacyc
    obtain ⟨u₀, c₀, hc₀⟩ := hacyc
    let c₀G : G.Walk u₀ u₀ := c₀.map (Hom.ofLE hGB_le)
    have hc₀G : c₀G.IsCycle := hc₀.map (f := Hom.ofLE hGB_le) Function.injective_id
    let γ₀ : SimpleCycle G := SimpleCycle.ofWalk c₀G hc₀G
    suffices ∀ {M₀ M₁ : Submodule ℤ (G.edgeFinset → ℤ)},
        G.IsOrthogonalFlowSplit M₀ M₁ → γ₀.toFlow ∈ M₀ →
        G.subgraphFlowSubmodule GB hGB_le ≤ M₀ by
      rcases hsplit.toFlow_mem_or_mem γ₀ with h0 | h1
      · exact Or.inl (this hsplit h0)
      · exact Or.inr (this hsplit.symm h1)
    intro M₀ M₁ hsp hγ₀
    let Good (H : SimpleGraph V) (U : Set V) : Prop :=
      U ⊆ B ∧ H ≤ GB ∧ (∀ x y, H.Adj x y → x ∈ U ∧ y ∈ U) ∧
        (H.induce U).IsVertexConnected 2 ∧
        ∀ f ∈ G.flowSpace, (∀ e : G.edgeFinset, f e ≠ 0 → e.val ∈ H.edgeSet) → f ∈ M₀
    let H₀ : SimpleGraph V := c₀.toSubgraph.spanningCoe
    let U₀ : Set V := {x | x ∈ c₀.support}
    have hH₀_le_GB : H₀ ≤ GB :=
      fun _ _ h ↦ c₀.edges_subset_edgeSet (Walk.adj_toSubgraph_iff_mem_edges.mp h)
    have hU₀_sub_B : U₀ ⊆ B := by
      intro x hx
      obtain ⟨e, he, hxe⟩ : ∃ e ∈ c₀.edges, x ∈ e := by
        have hnn : ¬c₀.Nil := hc₀.not_nil
        have hmem' : x ∈ c₀.support := hx
        have hgo : ∀ {a b : V} (p : GB.Walk a b), ¬p.Nil → x ∈ p.support →
            ∃ e ∈ p.edges, x ∈ e := by
          intro a b p hne hmem
          induction p with
          | nil => exact (hne .nil).elim
          | @cons a b d hab r ih =>
            rcases List.mem_cons.mp hmem with hxa | hr
            · subst hxa
              exact ⟨s(x, b), by simp, Sym2.mem_mk_left x b⟩
            · cases r with
              | nil =>
                have hxb : x = b := List.mem_singleton.mp hr
                subst hxb
                exact ⟨s(a, x), by simp, Sym2.mem_mk_right a x⟩
              | cons hbc r' =>
                obtain ⟨e, he, hxe⟩ := ih Walk.not_nil_cons hr
                exact ⟨e, List.mem_cons_of_mem _ he, hxe⟩
        exact hgo c₀ hnn hmem'
      have heGB : e ∈ GB.edgeSet := c₀.edges_subset_edgeSet he
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hxe
      exact (GB.mem_edgeSet.mp heGB).2.1
    have hH₀_good : Good H₀ U₀ := by
      refine ⟨hU₀_sub_B, hH₀_le_GB, ?_, ?_, ?_⟩
      · intro x y hxy
        exact ⟨c₀.mem_verts_toSubgraph.mp hxy.fst_mem, c₀.mem_verts_toSubgraph.mp hxy.snd_mem⟩
      · have h2 := hc₀.isVertexConnected_two_toSubgraph
        let eIso : c₀.toSubgraph.coe ≃g H₀.induce U₀ :=
          { toFun := fun x ↦ ⟨x.val, c₀.mem_verts_toSubgraph.mp x.property⟩
            invFun := fun x ↦ ⟨x.val, c₀.mem_verts_toSubgraph.mpr x.property⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := by
              intro a b
              simp only [induce_adj, Subgraph.coe_adj, H₀, Subgraph.spanningCoe_adj]
              exact ⟨fun h ↦ h, fun h ↦ h⟩ }
        exact (Iso.isVertexConnected_iff eIso).mpr h2
      · intro f hf hsupp
        have hsupp_γ₀ : ∀ e : G.edgeFinset, f e ≠ 0 → e.val ∈ γ₀.edges := by
          intro e hne
          have heH₀ := hsupp e hne
          rw [SimpleCycle.mem_edges_ofWalk_iff]
          induction he_val : e.val using Sym2.ind with
          | _ a b =>
            have hab_H₀ : H₀.Adj a b := H₀.mem_edgeSet.mp (he_val ▸ heH₀)
            have hab : s(a, b) ∈ c₀.edges := Walk.adj_toSubgraph_iff_mem_edges.mp hab_H₀
            change s(a, b) ∈ (c₀.map (Hom.ofLE hGB_le)).edges
            rw [Walk.edges_map]
            exact List.mem_map.mpr ⟨s(a, b), hab, by simp [Hom.coe_ofLE]⟩
        have h3 := γ₀.three_le_length
        have hpos : 0 < γ₀.edges.card := by
          rw [← SimpleCycle.length_def]
          exact lt_of_lt_of_le (by decide : 0 < 3) h3
        obtain ⟨e_a_raw, he_a⟩ := Finset.card_pos.mp hpos
        let e_a : G.edgeFinset := ⟨e_a_raw, G.mem_edgeFinset.mpr (γ₀.edges_subset_edgeSet he_a)⟩
        have hγe_sq : γ₀.toFlow e_a * γ₀.toFlow e_a = 1 := by
          rw [γ₀.toFlow_mul_self e_a, ite_eq_left_iff.mpr fun h ↦ (h he_a).elim]
        have hγe : γ₀.toFlow e_a = 1 ∨ γ₀.toFlow e_a = -1 := mul_self_eq_one_iff.mp hγe_sq
        let c : ℤ := f e_a * γ₀.toFlow e_a
        let f' : G.edgeFinset → ℤ := f - c • γ₀.toFlow
        have hf'_flow : f' ∈ G.flowSpace :=
          G.flowSpace.sub_mem hf (G.flowSpace.smul_mem c γ₀.toFlow_mem_flowSpace)
        have hf'_ea : f' e_a = 0 := by
          simp only [f', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
          rcases hγe with h1 | h1 <;> rw [h1] <;> ring
        have hf'_supp : ∀ e : G.edgeFinset, f' e ≠ 0 → e.val ∈ γ₀.edges := by
          intro e hne
          by_contra he_not
          apply hne
          have hfe : f e = 0 := by_contra fun h ↦ he_not (hsupp_γ₀ e h)
          have hγe0 : γ₀.toFlow e = 0 := (γ₀.toFlow_eq_zero_iff e).mpr he_not
          simp only [f', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hfe, hγe0, mul_zero, sub_zero]
        have hf'_zero : f' = 0 :=
          eq_zero_of_mem_flowSpace_of_ssubset_cycle_edges hf'_flow hf'_supp he_a hf'_ea
        have hf_eq : f = c • γ₀.toFlow := sub_eq_zero.mp hf'_zero
        rw [hf_eq]
        exact M₀.smul_mem c hγ₀
    let edgeCard (H : SimpleGraph V) : ℕ :=
      (Finset.univ.filter fun e : Sym2 V ↦ e ∈ H.edgeSet).card
    let Q (k : ℕ) : Prop :=
      ∃ (H : SimpleGraph V) (U : Set V), Good H U ∧ edgeCard H = k
    have hQ_bdd : ∀ k, Q k → k ≤ Fintype.card (Sym2 V) := by
      rintro k ⟨H, _, _, rfl⟩
      exact Finset.card_le_univ _
    have hQ_ex : ∃ k, Q k := ⟨edgeCard H₀, H₀, U₀, hH₀_good, rfl⟩
    obtain ⟨k₀, hk₀⟩ := hQ_ex
    let kmax := Nat.findGreatest Q (Fintype.card (Sym2 V))
    have hkmax_Q : Q kmax := Nat.findGreatest_spec (hQ_bdd k₀ hk₀) hk₀
    obtain ⟨H, U, ⟨hUB, hHGB, hUverts, hU2conn, hHflows⟩, hHcard⟩ := hkmax_Q
    have hH_eq_GB : H = GB := by
      by_contra hne
      have hex_edge : ∃ x y : V, GB.Adj x y ∧ ¬H.Adj x y := by
        by_contra hall
        push Not at hall
        exact hne (le_antisymm hHGB fun x y hxy ↦ hall x y hxy)
      by_cases hchord : ∃ x y : V, GB.Adj x y ∧ ¬H.Adj x y ∧ x ∈ U ∧ y ∈ U
      · obtain ⟨x, y, hxyGB, hxyNotH, hxU, hyU⟩ := hchord
        have hxyG : G.Adj x y := hGB_le hxyGB
        let R : G.Walk x y := hxyG.toWalk
        have hR_path : R.IsPath := Walk.IsPath.of_adj hxyG
        have hR_int : ∀ z ∈ R.support, z ∈ U → z = x ∨ z = y := by
          intro z hz _
          simpa [R] using hz
        have hR_edges : ∀ e ∈ R.edges, e ∉ H.edgeSet := by
          intro e he
          have : e = s(x, y) := by simpa [R] using he
          rw [this]
          exact hxyNotH
        let H' : SimpleGraph V := H ⊔ R.toSubgraph.spanningCoe
        have hH'_good : Good H' U := by
          refine ⟨hUB, sup_le hHGB ?_, ?_, ?_, ?_⟩
          · intro a b hab
            have heq : s(a, b) = s(x, y) := by
              have hmem : s(a, b) ∈ R.edges := Walk.adj_toSubgraph_iff_mem_edges.mp hab
              simpa [R] using hmem
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxyGB
            · exact hxyGB.symm
          · intro a b hab
            rcases hab with h1 | h2
            · exact hUverts a b h1
            · have heq : s(a, b) = s(x, y) := by
                have hmem : s(a, b) ∈ R.edges := Walk.adj_toSubgraph_iff_mem_edges.mp h2
                simpa [R] using hmem
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨hxU, hyU⟩
              · exact ⟨hyU, hxU⟩
          · have hle_ind : H.induce U ≤ H'.induce U := fun a b hab ↦ Or.inl hab
            rw [isVertexConnected_def] at hU2conn ⊢
            exact ⟨hU2conn.1, fun a b ↦ (hU2conn.2 a b).mono hle_ind⟩
          · intro f hf hsupp
            have hH_sub : G.subgraphFlowSubmodule H (hHGB.trans hGB_le) ≤ M₀ := by
              intro g hg
              rw [mem_subgraphFlowSubmodule_iff] at hg
              exact hHflows g hg.1 fun e he ↦ H.mem_edgeFinset.mp (hg.2 e he)
            have hH'_le_M₀ := ear_extension_flows_le hsp (hHGB.trans hGB_le) hH_sub hUverts
              hU2conn hxU hyU hxyG.ne R hR_path hR_int hR_edges
            refine hH'_le_M₀ ((mem_subgraphFlowSubmodule_iff (sup_le (hHGB.trans hGB_le)
              (fun _ _ (h : R.toSubgraph.Adj _ _) ↦ h.adj_sub))).mpr ⟨hf, fun e he ↦ ?_⟩)
            have hh := hsupp e he
            rwa [← @mem_edgeFinset V (H ⊔ R.toSubgraph.spanningCoe) e.val
              (H ⊔ R.toSubgraph.spanningCoe).fintypeEdgeSet] at hh
        have hcard_lt : edgeCard H < edgeCard H' := by
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun e he ↦ ?_).mpr
            ⟨s(x, y), ?_, ?_⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact edgeSet_mono le_sup_left he
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inr (R.adj_toSubgraph_iff_mem_edges.mpr (by simp [R]))
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hxyNotH
        have hQ' : Q (edgeCard H') := ⟨H', U, hH'_good, rfl⟩
        have hle_max := Nat.le_findGreatest (hQ_bdd _ hQ') hQ'
        omega
      · have hU_conn : (H.induce U).Connected := (isVertexConnected_two_iff.mp hU2conn).2.1
        obtain ⟨⟨u₀_U, hu₀U⟩⟩ := hU_conn.nonempty
        have hU_nontriv : U.Nontrivial := by
          have hcard3 : 3 ≤ U.encard := by
            have := (isVertexConnected_two_iff.mp hU2conn).1
            rwa [ENat.card_coe_set_eq] at this
          obtain ⟨a, b, ha, hb, hab⟩ := Set.one_lt_encard_iff.mp
            (lt_of_lt_of_le (by decide : (1 : ENat) < 3) hcard3)
          exact ⟨a, ha, b, hb, hab⟩
        have hB_diff_U : (B \ U).Nonempty := by
          obtain ⟨x, y, hxyGB, hxyNotH⟩ := hex_edge
          by_cases hxU : x ∈ U
          · by_cases hyU : y ∈ U
            · exact (hchord ⟨x, y, hxyGB, hxyNotH, hxU, hyU⟩).elim
            · exact ⟨y, hxyGB.2.2, hyU⟩
          · exact ⟨x, hxyGB.2.1, hxU⟩
        obtain ⟨z_out, hzB, hzNotU⟩ := hB_diff_U
        obtain ⟨p_uz⟩ := hB.connected.preconnected ⟨u₀_U, hUB hu₀U⟩ ⟨z_out, hzB⟩
        obtain ⟨d, _, hd_in, hd_out⟩ := p_uz.exists_boundary_dart
          {x : B | x.val ∈ U} hu₀U hzNotU
        let u : V := d.fst.val
        let w : V := d.snd.val
        have huU : u ∈ U := hd_in
        have hwB : w ∈ B := d.snd.property
        have hwNotU : w ∉ U := hd_out
        have huwG : G.Adj u w := induce_adj.mp d.adj
        obtain ⟨u₁, hu₁U, hu₁u⟩ := hU_nontriv.exists_ne u
        obtain ⟨q_raw, hq_raw⟩ := exists_walk_forall_mem_support_mem_and_ne hB.connected
          hB.not_isCutVertex hwB (hUB hu₁U) (fun h ↦ hwNotU (h ▸ huU)) hu₁u
        let q_path := q_raw.bypass
        have hq_isPath : q_path.IsPath := q_raw.bypass_isPath
        have hq_prop : ∀ x ∈ q_path.support, x ∈ B ∧ x ≠ u := fun x hx ↦
          hq_raw x (q_raw.support_bypass_subset_support hx)
        have hex_first_hit : ∀ {a b : V} (q : G.Walk a b), q.IsPath → a ∉ U → b ∈ U →
            ∃ (v : V) (q₁ : G.Walk a v), q₁.IsPath ∧ v ∈ U ∧
              (∀ x ∈ q₁.support, x ∈ q.support) ∧
              (∀ x ∈ q₁.support, x ∈ U → x = v) := by
          intro a b q
          induction q with
          | nil => intro _ ha hb; exact (ha hb).elim
          | @cons a m b ham rest ih =>
            intro hqp ha hb
            by_cases hmU : m ∈ U
            · refine ⟨m, ham.toWalk, Walk.IsPath.of_adj ham, hmU, ?_, ?_⟩
              · intro x hx
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact Walk.start_mem_support _
                · exact List.mem_cons_of_mem _ rest.start_mem_support
              · intro x hx hxU
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl
                · exact (ha hxU).elim
                · rfl
            · obtain ⟨v, q₁, hq₁p, hvU, hq₁sup, hq₁int⟩ := ih hqp.of_cons hmU hb
              have ha_not_q₁ : a ∉ q₁.support := fun h ↦
                (Walk.cons_isPath_iff ham rest |>.mp hqp).2 (hq₁sup a h)
              refine ⟨v, Walk.cons ham q₁, (Walk.cons_isPath_iff ham q₁).mpr ⟨hq₁p, ha_not_q₁⟩,
                hvU, ?_, ?_⟩
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hq₁sup x hx')
              · intro x hx hxU
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact (ha hxU).elim
                · exact hq₁int x hx' hxU
        obtain ⟨v, q₁, hq₁_path, hvU, hq₁_sub, hq₁_int⟩ :=
          hex_first_hit q_path hq_isPath hwNotU hu₁U
        have huv : u ≠ v := fun h ↦ (hq_prop v (hq₁_sub v q₁.end_mem_support)).2 h.symm
        have hu_not_q₁ : u ∉ q₁.support := fun h ↦ (hq_prop u (hq₁_sub u h)).2 rfl
        let R : G.Walk u v := Walk.cons huwG q₁
        have hR_path : R.IsPath := (Walk.cons_isPath_iff huwG q₁).mpr ⟨hq₁_path, hu_not_q₁⟩
        have hR_int : ∀ x ∈ R.support, x ∈ U → x = u ∨ x = v := by
          intro x hx hxU
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr (hq₁_int x hx' hxU)
        have hR_in_B : ∀ x ∈ R.support, x ∈ B := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hUB huU
          · exact (hq_prop x (hq₁_sub x hx')).1
        have hR_edges : ∀ e ∈ R.edges, e ∉ H.edgeSet := by
          intro e he heH
          induction e using Sym2.ind with
          | _ a b =>
            have hab_U := hUverts a b (H.mem_edgeSet.mp heH)
            have ha_R : a ∈ R.support := R.fst_mem_support_of_mem_edges he
            have hb_R : b ∈ R.support := R.snd_mem_support_of_mem_edges he
            rcases hR_int a ha_R hab_U.1 with rfl | rfl <;>
            rcases hR_int b hb_R hab_U.2 with rfl | rfl
            · exact (H.loopless.irrefl _ heH).elim
            · rw [Walk.edges_cons, List.mem_cons] at he
              rcases he with h1 | h2
              · rcases Sym2.eq_iff.mp h1 with ⟨_, hbw_eq⟩ | ⟨_, hbu_eq⟩
                · exact hwNotU (hbw_eq ▸ hab_U.2)
                · exact huv hbu_eq.symm
              · exact hu_not_q₁ (q₁.fst_mem_support_of_mem_edges h2)
            · rw [Walk.edges_cons, List.mem_cons] at he
              rcases he with h1 | h2
              · rcases Sym2.eq_iff.mp h1 with ⟨hau_eq, _⟩ | ⟨haw_eq, _⟩
                · exact huv hau_eq.symm
                · exact hwNotU (haw_eq ▸ hab_U.1)
              · exact hu_not_q₁ (q₁.snd_mem_support_of_mem_edges h2)
            · exact (H.loopless.irrefl _ heH).elim
        let H' : SimpleGraph V := H ⊔ R.toSubgraph.spanningCoe
        let U' : Set V := U ∪ {x | x ∈ R.support}
        have hR_le_GB : R.toSubgraph.spanningCoe ≤ GB := by
          intro a b (hab : R.toSubgraph.Adj a b)
          have hmemR := R.adj_toSubgraph_iff_mem_edges.mp hab
          exact ⟨hab.adj_sub,
            hR_in_B a (Walk.mem_support_of_mem_edges hmemR (Sym2.mem_mk_left a b)),
            hR_in_B b (Walk.mem_support_of_mem_edges hmemR (Sym2.mem_mk_right a b))⟩
        have hH'_good : Good H' U' := by
          refine ⟨Set.union_subset hUB hR_in_B, sup_le hHGB hR_le_GB, ?_, ?_, ?_⟩
          · intro a b hab
            rcases hab with h1 | h2
            · exact ⟨Or.inl (hUverts a b h1).1, Or.inl (hUverts a b h1).2⟩
            · have hmemR := R.adj_toSubgraph_iff_mem_edges.mp h2
              exact ⟨Or.inr (Walk.mem_support_of_mem_edges hmemR (Sym2.mem_mk_left a b)),
                Or.inr (Walk.mem_support_of_mem_edges hmemR (Sym2.mem_mk_right a b))⟩
          · have hR_le_H' : ∀ a b, R.toSubgraph.Adj a b → H'.Adj a b := fun _ _ hab ↦ Or.inr hab
            let RH'2 : H'.Walk u v := R.mapToSubgraph.map
              ⟨fun x ↦ x.val, fun {a b} hab ↦ hR_le_H' a.val b.val hab⟩
            have hRH'_sup_eq : RH'2.support = R.support := by
              have h1 : (R.mapToSubgraph.map R.toSubgraph.hom).support = R.support :=
                congrArg Walk.support R.map_mapToSubgraph_hom
              rw [Walk.support_map] at h1
              simpa [RH'2, Walk.support_map] using h1
            have hRH'_path : RH'2.IsPath := by
              rw [Walk.isPath_def, hRH'_sup_eq]
              exact hR_path.support_nodup
            have hRH'_sup : {x | x ∈ RH'2.support} = {x | x ∈ R.support} := by
              rw [hRH'_sup_eq]
            have hH'_U_eq : H'.induce U = H.induce U := by
              ext a b
              simp only [induce_adj, H', sup_adj, Subgraph.spanningCoe_adj,
                Walk.adj_toSubgraph_iff_mem_edges]
              constructor
              · rintro (h1 | h2)
                · exact h1
                · exfalso
                  rw [Walk.edges_cons, List.mem_cons] at h2
                  rcases h2 with h_eq | h_q1
                  · rcases Sym2.eq_iff.mp h_eq with ⟨_, hb⟩ | ⟨ha, _⟩
                    · exact hwNotU (hb ▸ b.property)
                    · exact hwNotU (ha ▸ a.property)
                  · have ha := hq₁_int a.val (q₁.fst_mem_support_of_mem_edges h_q1) a.property
                    have hb := hq₁_int b.val (q₁.snd_mem_support_of_mem_edges h_q1) b.property
                    have hab_G : G.Adj a.val b.val :=
                      G.mem_edgeSet.mp (q₁.edges_subset_edgeSet h_q1)
                    rw [ha, hb] at hab_G
                    exact G.loopless.irrefl v hab_G
              · exact Or.inl
            have hconn_U : (H'.induce U).Connected :=
              hH'_U_eq ▸ (isVertexConnected_two_iff.mp hU2conn).2.1
            have hcut_U : ∀ x, ¬(H'.induce U).IsCutVertex x :=
              hH'_U_eq ▸ (isVertexConnected_two_iff.mp hU2conn).2.2
            have hconn_U' : (H'.induce U').Connected := by
              rw [show U' = U ∪ {x | x ∈ RH'2.support} by simp [U', hRH'_sup]]
              exact induce_union_connected hconn_U.preconnected
                RH'2.connected_induce_support.preconnected ⟨u, huU, RH'2.start_mem_support⟩
            have hcut_U' : ∀ x, ¬(H'.induce U').IsCutVertex x := by
              rw [show U' = U ∪ {x | x ∈ RH'2.support} by simp [U', hRH'_sup]]
              exact hRH'_path.not_isCutVertex_induce_union_support hconn_U hcut_U huU hvU
            rw [isVertexConnected_two_iff, ENat.card_coe_set_eq]
            have hcard3 : 3 ≤ U.encard := by
              have := (isVertexConnected_two_iff.mp hU2conn).1
              rwa [ENat.card_coe_set_eq] at this
            exact ⟨hcard3.trans (Set.encard_le_encard Set.subset_union_left), hconn_U', hcut_U'⟩
          · intro f hf hsupp
            have hH_sub : G.subgraphFlowSubmodule H (hHGB.trans hGB_le) ≤ M₀ := by
              intro g hg
              rw [mem_subgraphFlowSubmodule_iff] at hg
              exact hHflows g hg.1 fun e he ↦ H.mem_edgeFinset.mp (hg.2 e he)
            have hH'_le_M₀ := ear_extension_flows_le hsp (hHGB.trans hGB_le) hH_sub hUverts
              hU2conn huU hvU huv R hR_path hR_int hR_edges
            refine hH'_le_M₀ ((mem_subgraphFlowSubmodule_iff
              (sup_le hHGB hR_le_GB |>.trans hGB_le)).mpr ⟨hf, fun e he ↦ ?_⟩)
            have hh := hsupp e he
            rwa [← @mem_edgeFinset V (H ⊔ R.toSubgraph.spanningCoe) e.val
              (H ⊔ R.toSubgraph.spanningCoe).fintypeEdgeSet] at hh
        have hcard_lt : edgeCard H < edgeCard H' := by
          refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun e he ↦ ?_).mpr
            ⟨s(u, w), ?_, ?_⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            exact edgeSet_mono le_sup_left he
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Or.inr (R.adj_toSubgraph_iff_mem_edges.mpr (by rw [Walk.edges_cons]; simp))
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hR_edges s(u, w) (by rw [Walk.edges_cons]; simp)
        have hQ' : Q (edgeCard H') := ⟨H', U', hH'_good, rfl⟩
        have hle_max := Nat.le_findGreatest (hQ_bdd _ hQ') hQ'
        omega
    intro f hf
    rw [mem_subgraphFlowSubmodule_iff] at hf
    exact hHflows f hf.1 fun e he ↦ hH_eq_GB.symm ▸ GB.mem_edgeFinset.mp (hf.2 e he)

omit [Fintype V] [LinearOrder V] [DecidableRel G.Adj] in
/-- Every simple cycle of `G` has all its vertices contained in a single block of `G`. -/
private lemma exists_isBlock_support_subset_of_isCycle [Finite V] {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) :
    ∃ B : Set V, G.IsBlock B ∧ ∀ x ∈ c.support, x ∈ B := by
  classical
  let S : Set V := {x | x ∈ c.support}
  have h2 := hc.isVertexConnected_two_toSubgraph
  have hconn_sub : c.toSubgraph.coe.Connected := (isVertexConnected_two_iff.mp h2).2.1
  have hcut_sub : ∀ x, ¬c.toSubgraph.coe.IsCutVertex x := (isVertexConnected_two_iff.mp h2).2.2
  have : Nonempty S := ⟨⟨u, c.start_mem_support⟩⟩
  let φ : c.toSubgraph.coe →g G.induce S :=
    ⟨fun y ↦ ⟨y.val, c.mem_verts_toSubgraph.mp y.property⟩, fun {y z} hyz ↦ hyz.adj_sub⟩
  have hconn : (G.induce S).Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have hreach := hconn_sub.preconnected
      ⟨a.val, c.mem_verts_toSubgraph.mpr a.property⟩
      ⟨b.val, c.mem_verts_toSubgraph.mpr b.property⟩
    exact hreach.map φ
  have hcut : ∀ x, ¬(G.induce S).IsCutVertex x := by
    intro x hx
    apply hcut_sub ⟨x.val, c.mem_verts_toSubgraph.mpr x.property⟩
    rw [isCutVertex_iff_exists_forall_walk_mem_support] at hx ⊢
    obtain ⟨a, b, hax, hbx, _, hall⟩ := hx
    refine ⟨⟨a.val, c.mem_verts_toSubgraph.mpr a.property⟩, ⟨b.val, c.mem_verts_toSubgraph.mpr
        b.property⟩,
      fun h ↦ hax (Subtype.ext (congrArg (fun z : c.toSubgraph.verts ↦ z.val) h)),
      fun h ↦ hbx (Subtype.ext (congrArg (fun z : c.toSubgraph.verts ↦ z.val) h)),
      hconn_sub.preconnected _ _, fun p ↦ ?_⟩
    have hp := hall (p.map φ)
    rw [Walk.support_map, List.mem_map] at hp
    obtain ⟨y, hy, hyx⟩ := hp
    have : y = ⟨x.val, c.mem_verts_toSubgraph.mpr x.property⟩ :=
      Subtype.ext (show y.val = x.val from congrArg Subtype.val hyx)
    exact this ▸ hy
  obtain ⟨B, hB, hSB⟩ := exists_isBlock_superset hconn hcut
  exact ⟨B, hB, fun x hx ↦ hSB hx⟩

variable (G) in
/-- A *separable wedge decomposition* of a finite simple graph $G$ at a vertex $v \in V$ consists
of two subgraphs $G_0, G_1 \le G$ whose edge sets partition $E(G)$, whose active vertex sets
meet exclusively at $\{v\}$, and whose integral flow spaces are both nontrivial and split
$\mathcal{F}(G)$ orthogonally: $\mathcal{F}(G) = \mathcal{F}(G_0) \oplus_\perp \mathcal{F}(G_1)$.
-/
structure IsSeparableWedgeAt (v : V)
    (G₀ G₁ : SimpleGraph V) [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] : Prop where
  le_left : G₀ ≤ G
  le_right : G₁ ≤ G
  sup_eq : G₀ ⊔ G₁ = G
  edge_disjoint : Disjoint G₀.edgeSet G₁.edgeSet
  meet_at : ∀ x y z : V, G₀.Adj x y → G₁.Adj x z → x = v
  flow_split : G.IsOrthogonalFlowSplit
    (G.subgraphFlowSubmodule G₀ le_left) (G.subgraphFlowSubmodule G₁ le_right)
  nontrivial_left : G.subgraphFlowSubmodule G₀ le_left ≠ ⊥
  nontrivial_right : G.subgraphFlowSubmodule G₁ le_right ≠ ⊥

lemma isSeparableWedgeAt_iff (v : V) (G₀ G₁ : SimpleGraph V)
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] :
    G.IsSeparableWedgeAt v G₀ G₁ ↔
      ∃ (h₀ : G₀ ≤ G) (h₁ : G₁ ≤ G),
        G₀ ⊔ G₁ = G ∧ Disjoint G₀.edgeSet G₁.edgeSet ∧
        (∀ x y z, G₀.Adj x y → G₁.Adj x z → x = v) ∧
        G.IsOrthogonalFlowSplit (G.subgraphFlowSubmodule G₀ h₀)
          (G.subgraphFlowSubmodule G₁ h₁) ∧
        G.subgraphFlowSubmodule G₀ h₀ ≠ ⊥ ∧ G.subgraphFlowSubmodule G₁ h₁ ≠ ⊥ :=
  ⟨fun h ↦ ⟨h.le_left, h.le_right, h.sup_eq, h.edge_disjoint, h.meet_at, h.flow_split,
      h.nontrivial_left, h.nontrivial_right⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- **Bacher–de la Harpe–Nagnibeda Cut-Vertex Theorem** (`[bhpn97, Proposition 4]`, core): if the
integral flow lattice $\mathcal{F}(G)$ of a finite connected simple graph $G$ admits a nontrivial
orthogonal direct-sum splitting $L_0 \oplus_\perp L_1$ ($L_0 \ne 0$, $L_1 \ne 0$), then $G$ has a
cut-vertex (in particular, $G$ is not $2$-vertex-connected). -/
theorem IsOrthogonalFlowSplit.exists_isCutVertex_of_connected
    {L₀ L₁ : Submodule ℤ (G.edgeFinset → ℤ)}
    (hconn : G.Connected)
    (hsplit : G.IsOrthogonalFlowSplit L₀ L₁)
    (hL₀ : L₀ ≠ ⊥) (hL₁ : L₁ ≠ ⊥) :
    ∃ v : V, G.IsCutVertex v := by
  classical
  have hex_cycle : ∀ {M₀ M₁ : Submodule ℤ (G.edgeFinset → ℤ)},
      G.IsOrthogonalFlowSplit M₀ M₁ → M₀ ≠ ⊥ → ∃ γ : SimpleCycle G, γ.toFlow ∈ M₀ := by
    intro M₀ M₁ hsp hne
    by_contra hall
    push Not at hall
    have hspan : G.flowSpace ≤ M₁ := by
      rw [← G.span_toFlow_eq_flowSpace, Submodule.span_le]
      rintro _ ⟨γ, rfl⟩
      exact (hsp.toFlow_mem_or_mem γ).resolve_left (hall γ)
    apply hne
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact Submodule.disjoint_def.mp hsp.disjoint x hx (hspan (hsp.le_left hx))
  obtain ⟨γ₀, hγ₀⟩ := hex_cycle hsplit hL₀
  obtain ⟨γ₁, hγ₁⟩ := hex_cycle hsplit.symm hL₁
  obtain ⟨u₀, c₀, hc₀, rfl⟩ := γ₀.exists_ofWalk_eq
  obtain ⟨u₁, c₁, hc₁, rfl⟩ := γ₁.exists_ofWalk_eq
  obtain ⟨B₀, hB₀, hc₀B₀⟩ := exists_isBlock_support_subset_of_isCycle c₀ hc₀
  obtain ⟨B₁, hB₁, hc₁B₁⟩ := exists_isBlock_support_subset_of_isCycle c₁ hc₁
  have hB₀_ne_B₁ : B₀ ≠ B₁ := by
    intro hEq
    subst hEq
    have h0_mem : (SimpleCycle.ofWalk c₀ hc₀).toFlow ∈
        G.subgraphFlowSubmodule (inducedSpanningSubgraph G B₀)
          (inducedSpanningSubgraph_le G B₀) := by
      rw [mem_subgraphFlowSubmodule_iff]
      refine ⟨(SimpleCycle.ofWalk c₀ hc₀).toFlow_mem_flowSpace, fun e he ↦ ?_⟩
      have hec₀ : e.val ∈ c₀.edges :=
        (SimpleCycle.mem_edges_ofWalk_iff c₀ hc₀ e.val).mp
          ((SimpleCycle.toFlow_ne_zero_iff _ e).mp he)
      rw [SimpleGraph.mem_edgeFinset]
      have hsub := c₀.edges_subset_edgeSet hec₀
      induction he_val : e.val using Sym2.ind with
      | _ a b =>
        have hec₀' : s(a, b) ∈ c₀.edges := he_val ▸ hec₀
        exact ⟨G.mem_edgeSet.mp (he_val ▸ hsub),
          hc₀B₀ a (Walk.mem_support_of_mem_edges hec₀' (Sym2.mem_mk_left a b)),
          hc₀B₀ b (Walk.mem_support_of_mem_edges hec₀' (Sym2.mem_mk_right a b))⟩
    have h1_mem : (SimpleCycle.ofWalk c₁ hc₁).toFlow ∈
        G.subgraphFlowSubmodule (inducedSpanningSubgraph G B₀)
          (inducedSpanningSubgraph_le G B₀) := by
      rw [mem_subgraphFlowSubmodule_iff]
      refine ⟨(SimpleCycle.ofWalk c₁ hc₁).toFlow_mem_flowSpace, fun e he ↦ ?_⟩
      have hec₁ : e.val ∈ c₁.edges :=
        (SimpleCycle.mem_edges_ofWalk_iff c₁ hc₁ e.val).mp
          ((SimpleCycle.toFlow_ne_zero_iff _ e).mp he)
      rw [SimpleGraph.mem_edgeFinset]
      have hsub := c₁.edges_subset_edgeSet hec₁
      induction he_val : e.val using Sym2.ind with
      | _ a b =>
        have hec₁' : s(a, b) ∈ c₁.edges := he_val ▸ hec₁
        exact ⟨G.mem_edgeSet.mp (he_val ▸ hsub),
          hc₁B₁ a (Walk.mem_support_of_mem_edges hec₁' (Sym2.mem_mk_left a b)),
          hc₁B₁ b (Walk.mem_support_of_mem_edges hec₁' (Sym2.mem_mk_right a b))⟩
    rcases block_flows_le_or_le hsplit hB₀ with hle₀ | hle₁
    · exact (SimpleCycle.ofWalk c₁ hc₁).toFlow_ne_zero
        (Submodule.disjoint_def.mp hsplit.disjoint _ (hle₀ h1_mem) hγ₁)
    · exact (SimpleCycle.ofWalk c₀ hc₀).toFlow_ne_zero
        (Submodule.disjoint_def.mp hsplit.disjoint _ hγ₀ (hle₁ h0_mem))
  by_contra hno
  push Not at hno
  have hconn_univ : (G.induce Set.univ).Connected :=
    (Iso.connected_iff (G.induceUnivIso)).mpr hconn
  have hcut_univ : ∀ x, ¬(G.induce Set.univ).IsCutVertex x := by
    intro x hx
    apply hno x.val
    rw [isCutVertex_iff_exists_forall_walk_mem_support] at hx ⊢
    obtain ⟨a, b, hax, hbx, hreach, hall⟩ := hx
    refine ⟨a.val, b.val, fun h ↦ hax (Subtype.ext h), fun h ↦ hbx (Subtype.ext h),
      hreach.map (Embedding.induce Set.univ).toHom, fun p ↦ ?_⟩
    have hp := hall (p.induce Set.univ fun _ _ ↦ Set.mem_univ _)
    rw [Walk.support_induce, List.mem_attachWith] at hp
    exact hp
  have hB₀_univ : B₀ = Set.univ := hB₀.eq_of_subset hconn_univ hcut_univ (Set.subset_univ B₀)
  have hB₁_univ : B₁ = Set.univ := hB₁.eq_of_subset hconn_univ hcut_univ (Set.subset_univ B₁)
  exact hB₀_ne_B₁ (hB₀_univ.trans hB₁_univ.symm)

/-- In a finite connected bridgeless simple graph, every cut-vertex induces a separable wedge
decomposition $G = G_0 \cup G_1$ at $v$ with nontrivial orthogonal flow spaces
$\mathcal{F}(G) = \mathcal{F}(G_0) \oplus_\perp \mathcal{F}(G_1)$. -/
theorem exists_isSeparableWedgeAt_of_isCutVertex_of_bridgeless
    (hconn : G.Connected) (hbridge : G.IsEdgeConnected 2)
    {v : V} (hv : G.IsCutVertex v) :
    ∃ (G₀ G₁ : SimpleGraph V) (_ : DecidableRel G₀.Adj) (_ : DecidableRel G₁.Adj),
      G.IsSeparableWedgeAt v G₀ G₁ := by
  classical
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
  obtain ⟨u, w, huv, hwv, _, hall⟩ := hv
  let C₀ : Set V := {x | x ≠ v ∧ ∃ p : G.Walk u x, v ∉ p.support}
  have huC₀ : u ∈ C₀ := ⟨huv, Walk.nil, by simpa using huv.symm⟩
  have hwNotC₀ : w ∉ C₀ := fun ⟨_, p, hp⟩ ↦ hp (hall p)
  have hno_cross : ∀ x y, G.Adj x y → x ∈ C₀ → y ≠ v → y ∈ C₀ := by
    intro x y hxy ⟨_, p, hp⟩ hyv
    refine ⟨hyv, p.concat hxy, ?_⟩
    simp [Walk.support_concat, hp, hyv.symm]
  let G₀ : SimpleGraph V :=
    { Adj := fun x y ↦ G.Adj x y ∧ (x ∈ C₀ ∨ y ∈ C₀)
      symm := ⟨fun _ _ ⟨h, hc⟩ ↦ ⟨h.symm, hc.symm⟩⟩
      loopless := ⟨fun x ⟨h, _⟩ ↦ G.loopless.irrefl x h⟩ }
  let G₁ : SimpleGraph V :=
    { Adj := fun x y ↦ G.Adj x y ∧ x ∉ C₀ ∧ y ∉ C₀
      symm := ⟨fun _ _ ⟨h, hx, hy⟩ ↦ ⟨h.symm, hy, hx⟩⟩
      loopless := ⟨fun x ⟨h, _⟩ ↦ G.loopless.irrefl x h⟩ }
  have h₀ : G₀ ≤ G := fun _ _ h ↦ h.1
  have h₁ : G₁ ≤ G := fun _ _ h ↦ h.1
  have hsup : G₀ ⊔ G₁ = G := by
    ext x y
    simp only [sup_adj, G₀, G₁]
    tauto
  have hdisj : Disjoint G₀.edgeSet G₁.edgeSet := by
    rw [Set.disjoint_left]
    intro e he₀ he₁
    induction e using Sym2.ind with
    | _ a b =>
      rcases he₀ with ⟨_, ha | hb⟩ <;> rcases he₁ with ⟨_, hna, hnb⟩
      · exact hna ha
      · exact hnb hb
  have hmeet : ∀ x y z : V, G₀.Adj x y → G₁.Adj x z → x = v := by
    intro x y z ⟨hxy, hxC⟩ ⟨_, hxNotC, _⟩
    rcases hxC with hxC | hyC
    · exact (hxNotC hxC).elim
    · by_contra hxv
      exact hxNotC (hno_cross y x hxy.symm hyC hxv)
  have hcycle_in : ∀ γ : SimpleCycle G,
      γ.toFlow ∈ G.subgraphFlowSubmodule G₀ h₀ ∨ γ.toFlow ∈ G.subgraphFlowSubmodule G₁ h₁ := by
    intro γ
    obtain ⟨a, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    by_cases hexC₀ : ∃ x ∈ c.support, x ∈ C₀
    · left
      rw [mem_subgraphFlowSubmodule_iff]
      refine ⟨(SimpleCycle.ofWalk c hc).toFlow_mem_flowSpace, fun e he ↦ ?_⟩
      have hec : e.val ∈ c.edges :=
        (SimpleCycle.mem_edges_ofWalk_iff c hc e.val).mp
            ((SimpleCycle.toFlow_ne_zero_iff _ e).mp he)
      obtain ⟨x₀, hx₀c, hx₀C₀⟩ := hexC₀
      have hall_C₀ : ∀ y ∈ c.support, y ≠ v → y ∈ C₀ := by
        intro y hyc hyv
        have h2 := hc.isVertexConnected_two_toSubgraph
        have hnotcut : ∀ z, ¬c.toSubgraph.coe.IsCutVertex z := (isVertexConnected_two_iff.mp h2).2.2
        have hconn_c : c.toSubgraph.coe.Connected := (isVertexConnected_two_iff.mp h2).2.1
        obtain ⟨q, hq⟩ : ∃ q : G.Walk x₀ y, v ∉ q.support := by
          by_cases hv_c : v ∈ c.support
          · have hx₀_ne_v : (⟨x₀, c.mem_verts_toSubgraph.mpr hx₀c⟩ : c.toSubgraph.verts) ≠
                ⟨v, c.mem_verts_toSubgraph.mpr hv_c⟩ :=
              fun h ↦ hx₀C₀.1 (congrArg Subtype.val h)
            have hy_ne_v : (⟨y, c.mem_verts_toSubgraph.mpr hyc⟩ : c.toSubgraph.verts) ≠
                ⟨v, c.mem_verts_toSubgraph.mpr hv_c⟩ :=
              fun h ↦ hyv (congrArg Subtype.val h)
            obtain ⟨qc, hqc⟩ :=
              (hconn_c.preconnected _ _).exists_walk_notMem_support_of_not_isCutVertex
                (hnotcut ⟨v, c.mem_verts_toSubgraph.mpr hv_c⟩) hx₀_ne_v hy_ne_v
            refine ⟨qc.map c.toSubgraph.hom, ?_⟩
            intro hvq
            have hsup := Walk.support_map c.toSubgraph.hom qc
            have hvq' : v ∈ (qc.support.map c.toSubgraph.hom) := hsup ▸ hvq
            obtain ⟨z, hz, hzv⟩ := List.mem_map.mp hvq'
            have hzv' : z = ⟨v, c.mem_verts_toSubgraph.mpr hv_c⟩ :=
              Subtype.ext (show z.val = v from hzv)
            exact hqc (hzv' ▸ hz)
          · obtain ⟨qc⟩ := hconn_c.preconnected
              ⟨x₀, c.mem_verts_toSubgraph.mpr hx₀c⟩ ⟨y, c.mem_verts_toSubgraph.mpr hyc⟩
            refine ⟨qc.map c.toSubgraph.hom, ?_⟩
            intro hvq
            have hsup := Walk.support_map c.toSubgraph.hom qc
            have hvq' : v ∈ (qc.support.map c.toSubgraph.hom) := hsup ▸ hvq
            obtain ⟨z, _, hzv⟩ := List.mem_map.mp hvq'
            exact hv_c (hzv ▸ c.mem_verts_toSubgraph.mp z.property)
        refine ⟨hyv, hx₀C₀.2.choose.append q, ?_⟩
        rw [Walk.mem_support_append_iff]
        rintro (h1 | h2)
        · exact hx₀C₀.2.choose_spec h1
        · exact hq h2
      rw [SimpleGraph.mem_edgeFinset]
      have hsub := c.edges_subset_edgeSet hec
      induction he_val : e.val using Sym2.ind with
      | _ x y =>
        have hec' : s(x, y) ∈ c.edges := he_val ▸ hec
        have hxy : G.Adj x y := G.mem_edgeSet.mp (he_val ▸ hsub)
        refine ⟨hxy, ?_⟩
        by_cases hxv : x = v
        · right
          exact hall_C₀ y (Walk.mem_support_of_mem_edges hec' (Sym2.mem_mk_right x y))
            (fun hyv ↦ hxy.ne (hxv.trans hyv.symm))
        · left
          exact hall_C₀ x (Walk.mem_support_of_mem_edges hec' (Sym2.mem_mk_left x y)) hxv
    · right
      push Not at hexC₀
      rw [mem_subgraphFlowSubmodule_iff]
      refine ⟨(SimpleCycle.ofWalk c hc).toFlow_mem_flowSpace, fun e he ↦ ?_⟩
      have hec : e.val ∈ c.edges :=
        (SimpleCycle.mem_edges_ofWalk_iff c hc e.val).mp
            ((SimpleCycle.toFlow_ne_zero_iff _ e).mp he)
      rw [SimpleGraph.mem_edgeFinset]
      have hsub := c.edges_subset_edgeSet hec
      induction he_val : e.val using Sym2.ind with
      | _ x y =>
        have hec' : s(x, y) ∈ c.edges := he_val ▸ hec
        exact ⟨G.mem_edgeSet.mp (he_val ▸ hsub),
          hexC₀ x (Walk.mem_support_of_mem_edges hec' (Sym2.mem_mk_left x y)),
          hexC₀ y (Walk.mem_support_of_mem_edges hec' (Sym2.mem_mk_right x y))⟩
  have hflow_split : G.IsOrthogonalFlowSplit
      (G.subgraphFlowSubmodule G₀ h₀) (G.subgraphFlowSubmodule G₁ h₁) := by
    refine ⟨G.subgraphFlowSubmodule_le_flowSpace h₀,
      G.subgraphFlowSubmodule_le_flowSpace h₁, ?_, ?_⟩
    · refine le_antisymm (sup_le (G.subgraphFlowSubmodule_le_flowSpace h₀)
        (G.subgraphFlowSubmodule_le_flowSpace h₁)) ?_
      rw [← G.span_toFlow_eq_flowSpace, Submodule.span_le]
      rintro _ ⟨γ, rfl⟩
      rcases hcycle_in γ with h | h
      · exact Submodule.mem_sup_left h
      · exact Submodule.mem_sup_right h
    · intro x₀ hx₀ x₁ hx₁
      rw [mem_subgraphFlowSubmodule_iff] at hx₀ hx₁
      rw [edgeBilin_apply]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases h0 : x₀ e = 0
      · rw [h0, zero_mul]
      · by_cases h1 : x₁ e = 0
        · rw [h1, mul_zero]
        · exfalso
          exact Set.disjoint_left.mp hdisj
            (G₀.mem_edgeFinset.mp (hx₀.2 e h0)) (G₁.mem_edgeFinset.mp (hx₁.2 e h1))
  have hbridge_all : ∀ e, ¬G.IsBridge e :=
    isEdgeConnected_two_iff_forall_not_isBridge.mp hbridge
  have hnt₀ : G.subgraphFlowSubmodule G₀ h₀ ≠ ⊥ := by
    obtain ⟨p_uv⟩ := hconn.preconnected u v
    cases hp : p_uv with
    | nil => exact (huv rfl).elim
    | @cons _ u' _ huu' _ =>
      have hnb := hbridge_all s(u, u')
      rw [isBridge_iff_forall_cycle_notMem huu'] at hnb
      push Not at hnb
      obtain ⟨z, c, hc, hmem_e⟩ := hnb
      let γ := SimpleCycle.ofWalk c hc
      have hγ_in_G₀ : γ.toFlow ∈ G.subgraphFlowSubmodule G₀ h₀ := by
        rcases hcycle_in γ with h | h
        · exact h
        · exfalso
          rw [mem_subgraphFlowSubmodule_iff] at h
          have he_ne : γ.toFlow ⟨s(u, u'), G.mem_edgeFinset.mpr huu'⟩ ≠ 0 :=
            (γ.toFlow_ne_zero_iff _).mpr ((SimpleCycle.mem_edges_ofWalk_iff c hc _).mpr hmem_e)
          have he_G₁ : s(u, u') ∈ G₁.edgeSet := G₁.mem_edgeFinset.mp (h.2 _ he_ne)
          exact he_G₁.2.1 huC₀
      intro hbot
      rw [hbot] at hγ_in_G₀
      exact γ.toFlow_ne_zero hγ_in_G₀
  have hnt₁ : G.subgraphFlowSubmodule G₁ h₁ ≠ ⊥ := by
    obtain ⟨p_wv⟩ := hconn.preconnected w v
    cases hp : p_wv with
    | nil => exact (hwv rfl).elim
    | @cons _ w' _ hww' _ =>
      have hw'_not_C₀ : w' ∉ C₀ := fun hw'C₀ ↦ hwNotC₀ (hno_cross w' w hww'.symm hw'C₀ hwv)
      have hnb := hbridge_all s(w, w')
      rw [isBridge_iff_forall_cycle_notMem hww'] at hnb
      push Not at hnb
      obtain ⟨z, c, hc, hmem_e⟩ := hnb
      let γ := SimpleCycle.ofWalk c hc
      have hγ_in_G₁ : γ.toFlow ∈ G.subgraphFlowSubmodule G₁ h₁ := by
        rcases hcycle_in γ with h | h
        · exfalso
          rw [mem_subgraphFlowSubmodule_iff] at h
          have he_ne : γ.toFlow ⟨s(w, w'), G.mem_edgeFinset.mpr hww'⟩ ≠ 0 :=
            (γ.toFlow_ne_zero_iff _).mpr ((SimpleCycle.mem_edges_ofWalk_iff c hc _).mpr hmem_e)
          have he_G₀ : s(w, w') ∈ G₀.edgeSet := G₀.mem_edgeFinset.mp (h.2 _ he_ne)
          rcases he_G₀.2 with h1 | h2
          · exact hwNotC₀ h1
          · exact hw'_not_C₀ h2
        · exact h
      intro hbot
      rw [hbot] at hγ_in_G₁
      exact γ.toFlow_ne_zero hγ_in_G₁
  exact ⟨G₀, G₁, inferInstance, inferInstance,
    ⟨h₀, h₁, hsup, hdisj, hmeet, hflow_split, hnt₀, hnt₁⟩⟩

/-- **Bacher–de la Harpe–Nagnibeda Separability Theorem** (`[bhpn97, Proposition 4]`): for a finite
connected bridgeless simple graph $G$, the integral flow lattice $\mathcal{F}(G)$ admits a
nontrivial orthogonal direct-sum decomposition $L_0 \oplus_\perp L_1$ ($L_0 \ne 0$, $L_1 \ne 0$)
if and only if $G$ has a cut-vertex. -/
theorem exists_nontrivial_isOrthogonalFlowSplit_iff_exists_isCutVertex
    (hconn : G.Connected) (hbridge : G.IsEdgeConnected 2) :
    (∃ L₀ L₁ : Submodule ℤ (G.edgeFinset → ℤ),
      G.IsOrthogonalFlowSplit L₀ L₁ ∧ L₀ ≠ ⊥ ∧ L₁ ≠ ⊥) ↔
    ∃ v : V, G.IsCutVertex v := by
  constructor
  · rintro ⟨L₀, L₁, hsplit, hL₀, hL₁⟩
    exact hsplit.exists_isCutVertex_of_connected hconn hL₀ hL₁
  · rintro ⟨v, hv⟩
    obtain ⟨G₀, G₁, _, _, hwedge⟩ :=
      exists_isSeparableWedgeAt_of_isCutVertex_of_bridgeless hconn hbridge hv
    exact ⟨_, _, hwedge.flow_split, hwedge.nontrivial_left, hwedge.nontrivial_right⟩

/-- Wedge-decomposition form of the Bacher–de la Harpe–Nagnibeda Separability Theorem
(`[bhpn97, Proposition 4]`). -/
theorem IsOrthogonalFlowSplit.exists_isSeparableWedgeAt_of_connected_of_bridgeless
    {L₀ L₁ : Submodule ℤ (G.edgeFinset → ℤ)}
    (hconn : G.Connected) (hbridge : G.IsEdgeConnected 2)
    (hsplit : G.IsOrthogonalFlowSplit L₀ L₁)
    (hL₀ : L₀ ≠ ⊥) (hL₁ : L₁ ≠ ⊥) :
    ∃ (v : V) (G₀ G₁ : SimpleGraph V) (_ : DecidableRel G₀.Adj) (_ : DecidableRel G₁.Adj),
      G.IsSeparableWedgeAt v G₀ G₁ := by
  obtain ⟨v, hv⟩ := hsplit.exists_isCutVertex_of_connected hconn hL₀ hL₁
  obtain ⟨G₀, G₁, inst₀, inst₁, hw⟩ :=
    exists_isSeparableWedgeAt_of_isCutVertex_of_bridgeless hconn hbridge hv
  exact ⟨v, G₀, G₁, inst₀, inst₁, hw⟩

end BHPNSeparability

/-! ### 5. Concrete `[Nontrivial]` Witnesses ($K_3$, $K_4$, and the Bowtie Graph) -/

section Witnesses

/-- $K_3$ (`⊤ : SimpleGraph (Fin 3)`) is `2`-vertex-connected and therefore its flow lattice admits
no nontrivial orthogonal direct-sum splitting. -/
theorem not_exists_nontrivial_isOrthogonalFlowSplit_completeGraph_fin_three :
    ¬ ∃ L₀ L₁ : Submodule ℤ ((⊤ : SimpleGraph (Fin 3)).edgeFinset → ℤ),
      (⊤ : SimpleGraph (Fin 3)).IsOrthogonalFlowSplit L₀ L₁ ∧ L₀ ≠ ⊥ ∧ L₁ ≠ ⊥ := by
  rintro ⟨L₀, L₁, hsplit, hL₀, hL₁⟩
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  obtain ⟨v, hv⟩ := hsplit.exists_isCutVertex_of_connected hconn hL₀ hL₁
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
  obtain ⟨u, w, huv, hwv, _, hall⟩ := hv
  have huw : u ≠ w := fun huw_eq ↦ by
    subst huw_eq
    exact huv (List.mem_singleton.mp (hall Walk.nil)).symm
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj u w := huw
  have hmem := hall hadj.toWalk
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
  exact hmem.elim huv.symm hwv.symm

/-- $K_4$ (`⊤ : SimpleGraph (Fin 4)`) has cyclomatic rank $3$ yet is `2`-vertex-connected, so its
rank-$3$ flow lattice admits no nontrivial orthogonal direct-sum splitting. -/
theorem not_exists_nontrivial_isOrthogonalFlowSplit_completeGraph_fin_four :
    ¬ ∃ L₀ L₁ : Submodule ℤ ((⊤ : SimpleGraph (Fin 4)).edgeFinset → ℤ),
      (⊤ : SimpleGraph (Fin 4)).IsOrthogonalFlowSplit L₀ L₁ ∧ L₀ ≠ ⊥ ∧ L₁ ≠ ⊥ := by
  rintro ⟨L₀, L₁, hsplit, hL₀, hL₁⟩
  have hconn : (⊤ : SimpleGraph (Fin 4)).Connected := connected_top
  obtain ⟨v, hv⟩ := hsplit.exists_isCutVertex_of_connected hconn hL₀ hL₁
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
  obtain ⟨u, w, huv, hwv, _, hall⟩ := hv
  have huw : u ≠ w := fun huw_eq ↦ by
    subst huw_eq
    exact huv (List.mem_singleton.mp (hall Walk.nil)).symm
  have hadj : (⊤ : SimpleGraph (Fin 4)).Adj u w := huw
  have hmem := hall hadj.toWalk
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hmem
  exact hmem.elim huv.symm hwv.symm

/-- The *bowtie graph* on `Fin 5`: two triangles `{0, 1, 2}` and `{2, 3, 4}` wedged at
vertex `2`. -/
def bowtieGraph : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u.val ≤ 2 ∧ v.val ≤ 2) ∨ (2 ≤ u.val ∧ 2 ≤ v.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

instance instDecidableRelBowtieGraphAdj : DecidableRel bowtieGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u.val ≤ 2 ∧ v.val ≤ 2) ∨ (2 ≤ u.val ∧
      2 ≤ v.val))))

/-- Vertex `2` is a cut-vertex of the bowtie graph separating `{0, 1}` from `{3, 4}`. -/
theorem isCutVertex_bowtieGraph_two : bowtieGraph.IsCutVertex (2 : Fin 5) := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨0, 4, by decide, by decide, ?_, ?_⟩
  · have h02 : bowtieGraph.Adj 0 2 := by decide
    have h24 : bowtieGraph.Adj 2 4 := by decide
    exact h02.reachable.trans h24.reachable
  · intro p
    suffices ∀ {a b : Fin 5} (q : bowtieGraph.Walk a b), a.val < 2 → 2 < b.val →
        (2 : Fin 5) ∈ q.support
      from this p (by decide) (by decide)
    intro a b q
    induction q with
    | nil => intro ha hb; omega
    | @cons a m b ham rest ih =>
      intro ha hb
      by_cases hm2 : m = 2
      · subst hm2
        exact List.mem_cons_of_mem _ rest.start_mem_support
      · have hm_lt : m.val < 2 := by
          rcases ham.2 with ⟨_, hm⟩ | ⟨ha2, _⟩
          · have : m.val ≠ 2 := fun h ↦ hm2 (Fin.ext h)
            omega
          · omega
        exact List.mem_cons_of_mem _ (ih hm_lt hb)

/-- The bowtie graph is connected and `2`-edge-connected (bridgeless), and its flow lattice splits
orthogonally into two nontrivial summands (the two triangle flow lattices). -/
theorem exists_nontrivial_isOrthogonalFlowSplit_bowtieGraph :
    ∃ L₀ L₁ : Submodule ℤ (bowtieGraph.edgeFinset → ℤ),
      bowtieGraph.IsOrthogonalFlowSplit L₀ L₁ ∧ L₀ ≠ ⊥ ∧ L₁ ≠ ⊥ := by
  have hconn : bowtieGraph.Connected := by
    refine ⟨fun a b ↦ ?_⟩
    have hto2 : ∀ x : Fin 5, bowtieGraph.Reachable x 2 := fun x ↦ by
      by_cases hx : x = 2
      · subst hx; exact Reachable.refl _
      · have hadj : bowtieGraph.Adj x 2 := ⟨hx, by omega⟩
        exact hadj.reachable
    exact (hto2 a).trans (hto2 b).symm
  have hbridge : bowtieGraph.IsEdgeConnected 2 := by
    rw [isEdgeConnected_two_iff_forall_not_isBridge]
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      by_cases huv : bowtieGraph.Adj u v
      · rw [isBridge_iff_forall_cycle_notMem huv]
        push Not
        have htriL : (Walk.cons (by decide : bowtieGraph.Adj 0 1)
            (Walk.cons (by decide : bowtieGraph.Adj 1 2)
              (Walk.cons (by decide : bowtieGraph.Adj 2 0) Walk.nil))).IsCycle := by
          rw [Walk.isCycle_def]
          refine ⟨?_, by simp, ?_⟩
          · rw [Walk.isTrail_def]; decide
          · decide
        have htriR : (Walk.cons (by decide : bowtieGraph.Adj 2 3)
            (Walk.cons (by decide : bowtieGraph.Adj 3 4)
              (Walk.cons (by decide : bowtieGraph.Adj 4 2) Walk.nil))).IsCycle := by
          rw [Walk.isCycle_def]
          refine ⟨?_, by simp, ?_⟩
          · rw [Walk.isTrail_def]; decide
          · decide
        rcases huv.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · refine ⟨0, _, htriL, ?_⟩
          have hu' : u = 0 ∨ u = 1 ∨ u = 2 := by fin_cases u <;> simp_all
          have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp_all
          rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
            first | exact (huv.1 rfl).elim | decide
        · refine ⟨2, _, htriR, ?_⟩
          have hu' : u = 2 ∨ u = 3 ∨ u = 4 := by fin_cases u <;> simp_all
          have hv' : v = 2 ∨ v = 3 ∨ v = 4 := by fin_cases v <;> simp_all
          rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
            first | exact (huv.1 rfl).elim | decide
      · intro hbr
        rw [isBridge_iff] at hbr
        obtain ⟨p⟩ := hconn u v
        refine hbr ⟨p.transfer (bowtieGraph.deleteEdges {s(u, v)}) fun e he ↦ ?_⟩
        rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨p.edges_subset_edgeSet he, fun heq ↦
          huv (bowtieGraph.mem_edgeSet.mp (heq ▸ p.edges_subset_edgeSet he))⟩
  exact (bowtieGraph.exists_nontrivial_isOrthogonalFlowSplit_iff_exists_isCutVertex
    hconn hbridge).mpr ⟨2, isCutVertex_bowtieGraph_two⟩

end Witnesses

end SimpleGraph
