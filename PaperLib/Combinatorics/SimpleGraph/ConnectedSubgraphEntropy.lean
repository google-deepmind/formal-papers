module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Connected Subgraph Counting and Bounded-Degree Entropy Bounds

This module proves the bounded-degree connected-subgraph counting bound (Friedli–Velenik (2018),
*Statistical Mechanics of Lattice Systems*, Lemma 3.38) for arbitrary locally finite simple graphs
`G : SimpleGraph V` (without assuming `V` is finite):

- **Fixed edge count**: `SimpleGraph.finite_connectedSubgraph_edgeCard_eq`,
  `SimpleGraph.finite_connectedSubgraph_edgeCard_eq_of_pos`,
  `SimpleGraph.ncard_connectedSubgraph_le_pow_sub_one`,
  `SimpleGraph.ncard_connectedSubgraph_le_pow_sub_one_of_pos`, and
  `SimpleGraph.ncard_connectedSubgraph_le` bound the number of finite-edge connected subgraphs
  containing `v₀` with `k` edges by `D ^ (2 * k - 1)` when `1 ≤ k` and `D ^ (2 * k)` overall.
- **Bounded edge count**: `SimpleGraph.finite_connectedSubgraph_edgeCard_le` and
  `SimpleGraph.ncard_connectedSubgraph_edgeCard_le_le` bound finite-edge connected subgraphs
  containing `v₀` with at most `M` edges by `D ^ (2 * M)` whenever `2 ≤ D`.
- **Connected vertex sets and acyclic subgraphs**:
  `SimpleGraph.finite_connectedSubgraphFinset_le`, `SimpleGraph.card_connectedSubgraphFinset_le`,
  `SimpleGraph.finite_connectedSubtree_verts_le`, and
  `SimpleGraph.ncard_connectedSubtree_verts_le` deduce the `D ^ (2 * M)` bound for finite
  connected vertex sets `W : Finset V` (via spanning trees) and acyclic subgraphs with at most
  `1 + M` vertices.

## References

* Florian Henning, Christof Külske, Niklas Schubert, *Gibbs Properties of the Bernoulli field on
  inhomogeneous trees under the removal of isolated sites*, arXiv:2304.03102 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

universe u

section SpanningWalk

variable {V : Type u} {G : SimpleGraph V}

private lemma subgraph_eq_singleton_of_edgeSet_empty {H : G.Subgraph} {v₀ : V}
    (hv₀ : v₀ ∈ H.verts) (hH : H.Connected) (he : H.edgeSet = ∅) :
    H = G.singletonSubgraph v₀ := by
  rw [eq_singletonSubgraph_iff_verts_eq]
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hv₀⟩
  by_contra hne
  obtain ⟨p⟩ := hH ⟨v₀, hv₀⟩ ⟨x, hx⟩
  cases p with
  | nil => exact hne rfl
  | @cons _ y _ hadj _ =>
      have hmem : s(v₀, y.val) ∈ H.edgeSet := Subgraph.mem_edgeSet.mpr hadj
      rw [he] at hmem
      exact hmem

private lemma subgraph_verts_eq_endpoints_of_edgeSet_nonempty {H : G.Subgraph}
    (hH : H.Connected) (hne : H.edgeSet.Nonempty) :
    H.verts = {x | ∃ e ∈ H.edgeSet, x ∈ e} := by
  ext x
  refine ⟨fun hx ↦ ?_, fun ⟨_, he, hxe⟩ ↦ Subgraph.mem_verts_of_mem_edge he hxe⟩
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ a b =>
  rw [Subgraph.mem_edgeSet] at he
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ H.verts, x ≠ y := by
    by_cases hxa : x = a
    · exact ⟨b, he.snd_mem, hxa ▸ he.ne⟩
    · exact ⟨a, he.fst_mem, hxa⟩
  obtain ⟨p⟩ := hH ⟨x, hx⟩ ⟨y, hy⟩
  cases p with
  | nil => exact (hxy rfl).elim
  | @cons _ z _ hadj _ =>
      exact ⟨s(x, z.val), Subgraph.mem_edgeSet.mpr hadj, Sym2.mem_mk_left x z.val⟩

private lemma subgraph_eq_of_connected_of_edgeSet_eq {H₁ H₂ : G.Subgraph} {v₀ : V}
    (hv₁ : v₀ ∈ H₁.verts) (h₁ : H₁.Connected) (hv₂ : v₀ ∈ H₂.verts) (h₂ : H₂.Connected)
    (hedges : H₁.edgeSet = H₂.edgeSet) : H₁ = H₂ := by
  ext x y
  · by_cases hne : H₁.edgeSet.Nonempty
    · have hne₂ : H₂.edgeSet.Nonempty := hedges ▸ hne
      rw [subgraph_verts_eq_endpoints_of_edgeSet_nonempty h₁ hne,
        subgraph_verts_eq_endpoints_of_edgeSet_nonempty h₂ hne₂, hedges]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hne₂ : H₂.edgeSet = ∅ := hedges ▸ hne
      rw [subgraph_eq_singleton_of_edgeSet_empty hv₁ h₁ hne,
        subgraph_eq_singleton_of_edgeSet_empty hv₂ h₂ hne₂]
  · simp only [← Subgraph.mem_edgeSet, hedges]

private lemma exists_adj_of_connected_of_edgeSet_nonempty {H : G.Subgraph} {v₀ : V}
    (hv₀ : v₀ ∈ H.verts) (hH : H.Connected) (hne : H.edgeSet.Nonempty) :
    ∃ u, H.Adj v₀ u := by
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with | _ a b =>
  rw [Subgraph.mem_edgeSet] at he
  obtain ⟨y, hy, hvy⟩ : ∃ y ∈ H.verts, v₀ ≠ y := by
    by_cases hva : v₀ = a
    · exact ⟨b, he.snd_mem, hva ▸ he.ne⟩
    · exact ⟨a, he.fst_mem, hva⟩
  obtain ⟨p⟩ := hH ⟨v₀, hv₀⟩ ⟨y, hy⟩
  cases p with
  | nil => exact (hvy rfl).elim
  | @cons _ z _ hadj _ => exact ⟨z.val, hadj⟩

private lemma walk_isPath_mem_edges_start_split {W : Type*} {H : SimpleGraph W} {a b z : W}
    (p : H.Walk a z) (hp : p.IsPath) (he : s(a, b) ∈ p.edges) :
    ∃ (hadj : H.Adj a b) (p' : H.Walk b z), p = Walk.cons hadj p' ∧ s(a, b) ∉ p'.edges := by
  cases p with
  | nil => simp at he
  | @cons _ w _ hadj q =>
      have hnodup : (a :: q.support).Nodup := by
        simpa [Walk.support_cons] using hp.support_nodup
      have hnotMem_q : s(a, b) ∉ q.edges := fun hq ↦
        (List.nodup_cons.mp hnodup).1 (Walk.fst_mem_support_of_mem_edges q hq)
      simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with hsw | hq
      · have hwb : w = b := by
          rcases Sym2.eq_iff.mp hsw with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2.symm
          · exact (hadj.ne h1).elim
        subst hwb
        exact ⟨hadj, q, rfl, hnotMem_q⟩
      · exact (hnotMem_q hq).elim

private lemma subgraph_edgeSet_deleteEdges (H : G.Subgraph) (s : Set (Sym2 V)) :
    (H.deleteEdges s).edgeSet = H.edgeSet \ s := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp [Subgraph.mem_edgeSet, Subgraph.deleteEdges_adj]

private lemma mem_coeSubgraph_component_edgeSet {H : G.Subgraph} {r x y : V}
    (hr : r ∈ H.verts) (hx : x ∈ H.verts) (hy : y ∈ H.verts) (hxy : H.Adj x y)
    (hrx : H.coe.Reachable ⟨r, hr⟩ ⟨x, hx⟩) :
    s(x, y) ∈ (H.coeSubgraph (H.coe.connectedComponentMk ⟨r, hr⟩).toSubgraph).edgeSet := by
  have hry : H.coe.Reachable ⟨r, hr⟩ ⟨y, hy⟩ :=
    hrx.trans (Adj.reachable (show H.coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy))
  rw [Subgraph.mem_edgeSet, Subgraph.coeSubgraph_adj]
  refine ⟨hx, hy, ?_⟩
  simp only [ConnectedComponent.toSubgraph, Subgraph.induce_adj, Subgraph.top_adj]
  let c := H.coe.connectedComponentMk ⟨r, hr⟩
  exact ⟨(ConnectedComponent.mem_supp_iff c ⟨x, hx⟩).mpr (ConnectedComponent.sound hrx.symm),
    (ConnectedComponent.mem_supp_iff c ⟨y, hy⟩).mpr (ConnectedComponent.sound hry.symm), hxy⟩

private lemma exists_closedWalk_spanning_subgraph :
    ∀ k : ℕ, ∀ (H : G.Subgraph) (v₀ : V),
      v₀ ∈ H.verts → H.Connected → H.edgeSet.Finite → H.edgeSet.ncard = k →
      ∃ w : G.Walk v₀ v₀, w.length = 2 * k ∧ ∀ e, e ∈ H.edgeSet ↔ e ∈ w.edges := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro H v₀ hv₀ hH hfin hcard
      rcases k with _ | k'
      · have he : H.edgeSet = ∅ := (Set.ncard_eq_zero hfin).mp hcard
        exact ⟨Walk.nil, rfl, fun e ↦ by simp [he]⟩
      · have hne : H.edgeSet.Nonempty := (Set.ncard_pos hfin).mp (hcard ▸ Nat.succ_pos k')
        obtain ⟨u, hadj⟩ := exists_adj_of_connected_of_edgeSet_nonempty hv₀ hH hne
        have hv₀u : G.Adj v₀ u := H.adj_sub hadj
        have hu : u ∈ H.verts := hadj.snd_mem
        let e₀ : Sym2 V := s(v₀, u)
        have he₀ : e₀ ∈ H.edgeSet := Subgraph.mem_edgeSet.mpr hadj
        let H' : G.Subgraph := H.deleteEdges {e₀}
        have hv₀' : v₀ ∈ H'.verts := hv₀
        have hu' : u ∈ H'.verts := hu
        have hfin' : H'.edgeSet.Finite := by
          rw [subgraph_edgeSet_deleteEdges]; exact hfin.sdiff
        have hcard' : H'.edgeSet.ncard = k' := by
          have hadd := Set.ncard_sdiff_singleton_add_one he₀ hfin
          dsimp only [H']; rw [subgraph_edgeSet_deleteEdges]; rw [hcard] at hadd; omega
        have hcoe_del :
            H'.coe = H.coe.deleteEdges {s((⟨v₀, hv₀⟩ : H.verts), (⟨u, hu⟩ : H.verts))} := by
          dsimp only [H']
          rw [Subgraph.deleteEdges_coe_eq, Set.image_singleton, Sym2.map_mk]
        by_cases hreach : H'.coe.Reachable ⟨v₀, hv₀'⟩ ⟨u, hu'⟩
        · have hnot_bridge : ¬ H.coe.IsBridge s((⟨v₀, hv₀⟩ : H.verts), ⟨u, hu⟩) := by
            rw [SimpleGraph.isBridge_iff]; intro hr; rw [← hcoe_del] at hr; exact hr hreach
          have hconn' : H'.Connected := by
            refine ⟨?_⟩; rw [hcoe_del]
            exact hH.coe.preconnected.connected_deleteEdges_of_not_isBridge hnot_bridge
          obtain ⟨w', hw'len, hw'edges⟩ :=
            ih k' (Nat.lt_succ_self k') H' v₀ hv₀' hconn' hfin' hcard'
          refine ⟨Walk.cons hv₀u (Walk.cons hv₀u.symm w'), ?_, fun e ↦ ?_⟩
          · simp [Walk.length_cons, hw'len]; omega
          · simp only [Walk.edges_cons, List.mem_cons, ← hw'edges, Sym2.eq_swap]
            dsimp only [H']
            rw [subgraph_edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
            by_cases heq : e = e₀
            · subst heq; simp [he₀, e₀]
            · simp [heq, e₀]
        · let c₀ := H'.coe.connectedComponentMk ⟨v₀, hv₀'⟩
          let c₁ := H'.coe.connectedComponentMk ⟨u, hu'⟩
          let C₀ : G.Subgraph := H'.coeSubgraph c₀.toSubgraph
          let C₁ : G.Subgraph := H'.coeSubgraph c₁.toSubgraph
          have hv₀C₀ : v₀ ∈ C₀.verts := by
            rw [Subgraph.verts_coeSubgraph]
            exact ⟨⟨v₀, hv₀'⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
          have huC₁ : u ∈ C₁.verts := by
            rw [Subgraph.verts_coeSubgraph]
            exact ⟨⟨u, hu'⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
          have hC₀conn : C₀.Connected :=
            Subgraph.Connected.coeSubgraph _ (ConnectedComponent.connected_toSubgraph c₀)
          have hC₁conn : C₁.Connected :=
            Subgraph.Connected.coeSubgraph _ (ConnectedComponent.connected_toSubgraph c₁)
          have hC₀sub : C₀.edgeSet ⊆ H'.edgeSet :=
            Subgraph.edgeSet_mono (Subgraph.coeSubgraph_le _)
          have hC₁sub : C₁.edgeSet ⊆ H'.edgeSet :=
            Subgraph.edgeSet_mono (Subgraph.coeSubgraph_le _)
          have hdisj : Disjoint C₀.edgeSet C₁.edgeSet := by
            rw [Set.disjoint_left]
            intro e heC₀ heC₁
            induction e using Sym2.ind with | _ a b =>
            rw [Subgraph.mem_edgeSet, Subgraph.coeSubgraph_adj] at heC₀ heC₁
            obtain ⟨ha₀, _, ha_supp₀, _, _⟩ := heC₀
            obtain ⟨ha₁, _, ha_supp₁, _, _⟩ := heC₁
            have hr₀ : H'.coe.Reachable ⟨v₀, hv₀'⟩ ⟨a, ha₀⟩ :=
              (ConnectedComponent.exact
                ((ConnectedComponent.mem_supp_iff c₀ ⟨a, ha₀⟩).mp ha_supp₀)).symm
            have hr₁ : H'.coe.Reachable ⟨u, hu'⟩ ⟨a, ha₁⟩ :=
              (ConnectedComponent.exact
                ((ConnectedComponent.mem_supp_iff c₁ ⟨a, ha₁⟩).mp ha_supp₁)).symm
            exact hreach (hr₀.trans hr₁.symm)
          have hunion : H'.edgeSet = C₀.edgeSet ∪ C₁.edgeSet := by
            apply Set.Subset.antisymm _ (Set.union_subset hC₀sub hC₁sub)
            intro e heH'
            induction e using Sym2.ind with | _ x y =>
            rw [Subgraph.mem_edgeSet] at heH'
            have hx : x ∈ H.verts := heH'.fst_mem
            have hx' : x ∈ H'.verts := heH'.fst_mem
            have hy' : y ∈ H'.verts := heH'.snd_mem
            obtain ⟨p, hp⟩ := hH.coe.exists_isPath ⟨v₀, hv₀⟩ ⟨x, hx⟩
            by_cases hmem : s((⟨v₀, hv₀⟩ : H.verts), ⟨u, hu⟩) ∈ p.edges
            · obtain ⟨_, p', _, hp'⟩ := walk_isPath_mem_edges_start_split p hp hmem
              have hux' : H'.coe.Reachable ⟨u, hu'⟩ ⟨x, hx'⟩ := by
                have hdel :
                    (H.coe.deleteEdges {s((⟨v₀, hv₀⟩ : H.verts), ⟨u, hu⟩)}).Reachable
                      ⟨u, hu⟩ ⟨x, hx⟩ :=
                  SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨p', hp'⟩
                rw [← hcoe_del] at hdel; exact hdel
              exact Or.inr (mem_coeSubgraph_component_edgeSet hu' hx' hy' heH' hux')
            · have hvx' : H'.coe.Reachable ⟨v₀, hv₀'⟩ ⟨x, hx'⟩ := by
                have hdel :
                    (H.coe.deleteEdges {s((⟨v₀, hv₀⟩ : H.verts), ⟨u, hu⟩)}).Reachable
                      ⟨v₀, hv₀⟩ ⟨x, hx⟩ :=
                  SimpleGraph.reachable_deleteEdges_iff_exists_walk.mpr ⟨p, hmem⟩
                rw [← hcoe_del] at hdel; exact hdel
              exact Or.inl (mem_coeSubgraph_component_edgeSet hv₀' hx' hy' heH' hvx')
          have hC₀fin : C₀.edgeSet.Finite := hfin'.subset hC₀sub
          have hC₁fin : C₁.edgeSet.Finite := hfin'.subset hC₁sub
          have hsum : C₀.edgeSet.ncard + C₁.edgeSet.ncard = k' := by
            rw [← Set.ncard_union_eq hdisj hC₀fin hC₁fin, ← hunion, hcard']
          obtain ⟨w₀, hw₀len, hw₀edges⟩ :=
            ih C₀.edgeSet.ncard (by omega) C₀ v₀ hv₀C₀ hC₀conn hC₀fin rfl
          obtain ⟨w₁, hw₁len, hw₁edges⟩ :=
            ih C₁.edgeSet.ncard (by omega) C₁ u huC₁ hC₁conn hC₁fin rfl
          refine ⟨w₀.append (Walk.cons hv₀u (w₁.append (Walk.cons hv₀u.symm Walk.nil))), ?_, ?_⟩
          · simp only [Walk.length_append, Walk.length_cons, Walk.length_nil]
            rw [hw₀len, hw₁len]; omega
          · intro e
            simp only [Walk.edges_append, Walk.edges_cons, Walk.edges_nil, List.mem_append,
              List.mem_cons, List.not_mem_nil, or_false, ← hw₀edges, ← hw₁edges, Sym2.eq_swap]
            have hiff : e ∈ H.edgeSet ↔ e = e₀ ∨ e ∈ H'.edgeSet := by
              dsimp only [H']
              rw [subgraph_edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
              exact ⟨fun he ↦ by by_cases h : e = e₀ <;> [exact Or.inl h; exact Or.inr ⟨he, h⟩],
                fun h ↦ h.elim (fun heq ↦ heq ▸ he₀) And.left⟩
            rw [hiff, hunion, Set.mem_union]
            change e = e₀ ∨ e ∈ C₀.edgeSet ∨ e ∈ C₁.edgeSet ↔
              e ∈ C₀.edgeSet ∨ e = e₀ ∨ e ∈ C₁.edgeSet ∨ e = e₀
            tauto

end SpanningWalk

section WalkCounting

variable {V : Type u} {G : SimpleGraph V}

private lemma finite_and_ncard_walkFrom_le [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) :
    ∀ n : ℕ, ∀ u : V,
      ({p : Σ x : V, G.Walk u x | p.2.length = n}).Finite ∧
      ({p : Σ x : V, G.Walk u x | p.2.length = n}).ncard ≤ D ^ n := by
  intro n
  induction n with
  | zero =>
      intro u
      have heq : {p : Σ x : V, G.Walk u x | p.2.length = 0} = {⟨u, Walk.nil⟩} := by
        ext ⟨x, p⟩
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨fun hp ↦ ?_, fun hp ↦ by cases hp; rfl⟩
        cases p with
        | nil => rfl
        | cons _ q => simp at hp
      rw [heq]; exact ⟨Set.finite_singleton _, by simp⟩
  | succ n ih =>
      intro u
      let S (v : V) (m : ℕ) : Set (Σ x : V, G.Walk v x) := {p | p.2.length = m}
      let F (y : V) : Set (Σ x : V, G.Walk u x) :=
        {p | ∃ (h : G.Adj u y) (q : G.Walk y p.1), p.2 = Walk.cons h q ∧ q.length = n}
      have hsub : S u (n + 1) ⊆ ⋃ y ∈ G.neighborFinset u, F y := by
        rintro ⟨x, p⟩ hp
        simp only [S, Set.mem_ofPred_eq] at hp
        cases p with
        | nil => simp at hp
        | @cons _ y _ hadj q =>
            simp only [Set.mem_iUnion, mem_neighborFinset, exists_prop]
            exact ⟨y, hadj, hadj, q, rfl, by simpa using hp⟩
      have hF : ∀ y ∈ G.neighborFinset u, (F y).Finite ∧ (F y).ncard ≤ D ^ n := by
        intro y hy
        have hadj : G.Adj u y := (G.mem_neighborFinset u y).mp hy
        let g : (Σ x : V, G.Walk y x) → (Σ x : V, G.Walk u x) :=
          fun p ↦ ⟨p.1, Walk.cons hadj p.2⟩
        have hginj : Function.Injective g := by
          rintro ⟨x₁, q₁⟩ ⟨x₂, q₂⟩ heq
          simp only [g, Sigma.mk.inj_iff] at heq
          obtain ⟨rfl, hq⟩ := heq
          have hq' := eq_of_heq hq; cases hq'; rfl
        have himg : F y = g '' S y n := by
          ext ⟨x, p⟩
          simp only [F, S, g, Set.mem_ofPred_eq, Set.mem_image, Sigma.exists, Sigma.mk.inj_iff]
          constructor
          · rintro ⟨_, q, hp, hq⟩
            exact ⟨x, q, hq, rfl, heq_of_eq hp.symm⟩
          · rintro ⟨x', q, hq, rfl, hpq⟩
            obtain rfl := eq_of_heq hpq
            exact ⟨hadj, q, rfl, hq⟩
        rw [himg, Set.InjOn.ncard_image hginj.injOn]
        exact ⟨(ih y).1.image g, (ih y).2⟩
      have hUfin : (⋃ y ∈ G.neighborFinset u, F y).Finite :=
        (G.neighborFinset u).finite_toSet.biUnion fun y hy ↦ (hF y hy).1
      refine ⟨hUfin.subset hsub, ?_⟩
      calc
        (S u (n + 1)).ncard ≤ (⋃ y ∈ G.neighborFinset u, F y).ncard :=
            Set.ncard_le_ncard hsub hUfin
        _ ≤ ∑ y ∈ G.neighborFinset u, (F y).ncard :=
            Finset.set_ncard_biUnion_le (G.neighborFinset u) F
        _ ≤ ∑ _y ∈ G.neighborFinset u, D ^ n := Finset.sum_le_sum fun y hy ↦ (hF y hy).2
        _ = (G.neighborFinset u).card * D ^ n := by simp
        _ = G.degree u * D ^ n := by rw [G.card_neighborFinset_eq_degree]
        _ ≤ D * D ^ n := Nat.mul_le_mul_right _ (hdeg u)
        _ = D ^ (n + 1) := (pow_succ' D n).symm

private lemma finite_and_ncard_closedWalk_zero (v₀ : V) :
    ({w : G.Walk v₀ v₀ | w.length = 0}).Finite ∧
    ({w : G.Walk v₀ v₀ | w.length = 0}).ncard ≤ 1 := by
  have heq : {w : G.Walk v₀ v₀ | w.length = 0} = {Walk.nil} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, by rintro rfl; rfl⟩
    cases w with
    | nil => rfl
    | cons _ q => simp at hw
  rw [heq]; exact ⟨Set.finite_singleton _, by simp⟩

private lemma walk_concat_eq_of_heq {u v x₁ x₂ : V} {p₁ : G.Walk u x₁} {p₂ : G.Walk u x₂}
    (hx : x₁ = x₂) (hp : HEq p₁ p₂) (h₁ : G.Adj x₁ v) (h₂ : G.Adj x₂ v) :
    p₁.concat h₁ = p₂.concat h₂ := by
  subst hx; obtain rfl := eq_of_heq hp; rfl

private lemma finite_and_ncard_closedWalk_succ [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (v₀ : V) (m : ℕ) :
    ({w : G.Walk v₀ v₀ | w.length = m + 1}).Finite ∧
    ({w : G.Walk v₀ v₀ | w.length = m + 1}).ncard ≤ D ^ m := by
  let S₀ : Set (Σ x : V, G.Walk v₀ x) := {p | p.2.length = m}
  obtain ⟨hSfin, hScard⟩ := finite_and_ncard_walkFrom_le hdeg m v₀
  let f : G.Walk v₀ v₀ → Σ x : V, G.Walk v₀ x := fun w ↦ ⟨w.penultimate, w.dropLast⟩
  let A : Set (G.Walk v₀ v₀) := {w | w.length = m + 1}
  have hf_mem : ∀ w ∈ A, f w ∈ S₀ := fun w hw ↦ by
    change w.dropLast.length = m; rw [Walk.length_dropLast, hw]; omega
  have hf_inj : Set.InjOn f A := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hadj₁ : G.Adj w₁.penultimate v₀ :=
      w₁.adj_penultimate (by rw [Walk.not_nil_iff_lt_length, hw₁]; omega)
    have hadj₂ : G.Adj w₂.penultimate v₀ :=
      w₂.adj_penultimate (by rw [Walk.not_nil_iff_lt_length, hw₂]; omega)
    obtain ⟨hpen, hdrop⟩ := Sigma.mk.inj heq
    rw [← w₁.concat_dropLast hadj₁, ← w₂.concat_dropLast hadj₂]
    exact walk_concat_eq_of_heq hpen hdrop hadj₁ hadj₂
  have himg_fin : (f '' A).Finite := hSfin.subset (Set.image_subset_iff.mpr hf_mem)
  exact ⟨himg_fin.of_finite_image hf_inj,
    (Set.ncard_le_ncard_of_injOn f hf_mem hf_inj hSfin).trans hScard⟩

private lemma one_add_sum_pow_le {D : ℕ} (hD : 2 ≤ D) :
    ∀ M : ℕ, 1 + ∑ k ∈ Finset.Icc 1 M, D ^ (2 * k - 1) ≤ D ^ (2 * M) := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
      have hnotMem : M + 1 ∉ Finset.Icc 1 M := by simp
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1D : 1 + D ≤ D * D := calc
        1 + D ≤ D + D := Nat.add_le_add_right (by omega) D
        _ = 2 * D := (two_mul D).symm
        _ ≤ D * D := Nat.mul_le_mul_right D hD
      calc
        1 + ∑ k ∈ Finset.Icc 1 (M + 1), D ^ (2 * k - 1)
            = (1 + ∑ k ∈ Finset.Icc 1 M, D ^ (2 * k - 1)) + D ^ (2 * M + 1) := by
                rw [hIcc, Finset.sum_insert hnotMem, show 2 * (M + 1) - 1 = 2 * M + 1 by omega,
                  Nat.add_comm (D ^ (2 * M + 1)), Nat.add_assoc]
        _ ≤ D ^ (2 * M) + D ^ (2 * M + 1) := Nat.add_le_add_right ih _
        _ = D ^ (2 * M) * (1 + D) := by rw [pow_succ, Nat.mul_add, Nat.mul_one]
        _ ≤ D ^ (2 * M) * (D * D) := Nat.mul_le_mul_left _ h1D
        _ = D ^ (2 * (M + 1)) := by
            rw [show 2 * (M + 1) = 2 * M + 2 by omega, pow_add, pow_two]

end WalkCounting

section PublicTheorems

variable {V : Type u} {G : SimpleGraph V}

private lemma finite_and_ncard_connectedSubgraph_aux [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (v₀ : V) (k : ℕ) :
    ({H : G.Subgraph |
        v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.Finite ∧ H.edgeSet.ncard = k}).Finite ∧
    ({H : G.Subgraph |
        v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.Finite ∧ H.edgeSet.ncard = k}).ncard ≤
      {w : G.Walk v₀ v₀ | w.length = 2 * k}.ncard := by
  let S : Set G.Subgraph :=
    {H | v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.Finite ∧ H.edgeSet.ncard = k}
  have hWfin : ({w : G.Walk v₀ v₀ | w.length = 2 * k}).Finite := by
    rcases k with _ | k'
    · exact (finite_and_ncard_closedWalk_zero v₀).1
    · rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega]
      exact (finite_and_ncard_closedWalk_succ hdeg v₀ (2 * k' + 1)).1
  have hchoice :
      ∀ H ∈ S, ∃ w : G.Walk v₀ v₀, w.length = 2 * k ∧ ∀ e, e ∈ H.edgeSet ↔ e ∈ w.edges :=
    fun H ⟨hv₀, hconn, hfin, hcard⟩ ↦
      exists_closedWalk_spanning_subgraph k H v₀ hv₀ hconn hfin hcard
  classical
  let φ : G.Subgraph → G.Walk v₀ v₀ := fun H ↦
    if h : H ∈ S then (hchoice H h).choose else Walk.nil
  have hφ_mem : ∀ H ∈ S, φ H ∈ {w : G.Walk v₀ v₀ | w.length = 2 * k} := fun H hH ↦ by
    simp only [φ, hH, ↓reduceDIte, Set.mem_ofPred_eq]; exact (hchoice H hH).choose_spec.1
  have hφ_inj : Set.InjOn φ S := by
    intro H₁ hH₁ H₂ hH₂ heq
    have h1 := (hchoice H₁ hH₁).choose_spec.2
    have h2 := (hchoice H₂ hH₂).choose_spec.2
    simp only [φ, hH₁, hH₂, ↓reduceDIte] at heq
    exact subgraph_eq_of_connected_of_edgeSet_eq hH₁.1 hH₁.2.1 hH₂.1 hH₂.2.1
      (by ext e; rw [h1, heq, ← h2])
  have himg_fin : (φ '' S).Finite := hWfin.subset (Set.image_subset_iff.mpr hφ_mem)
  exact ⟨himg_fin.of_finite_image hφ_inj, Set.ncard_le_ncard_of_injOn φ hφ_mem hφ_inj hWfin⟩

private lemma setOf_connectedSubgraph_eq_of_pos (v₀ : V) {k : ℕ} (hk : 1 ≤ k) :
    {H : G.Subgraph | v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.ncard = k} =
      {H : G.Subgraph | v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.Finite ∧ H.edgeSet.ncard = k} := by
  ext H
  exact ⟨fun ⟨hv, hc, hcard⟩ ↦ ⟨hv, hc, Set.finite_of_ncard_ne_zero (by omega), hcard⟩,
    fun ⟨hv, hc, _, hcard⟩ ↦ ⟨hv, hc, hcard⟩⟩

/-- The set of connected subgraphs of a locally finite graph `G` containing `v₀` with finitely
many edges of cardinality `k` is finite. -/
theorem finite_connectedSubgraph_edgeCard_eq [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (v₀ : V) (k : ℕ) :
    ({H : G.Subgraph |
      v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.Finite ∧ H.edgeSet.ncard = k}).Finite :=
  (finite_and_ncard_connectedSubgraph_aux hdeg v₀ k).1

/-- For `1 ≤ k`, a finite-edge condition is automatic from `H.edgeSet.ncard = k`, so the set of
connected subgraphs containing `v₀` with `H.edgeSet.ncard = k` is finite. -/
theorem finite_connectedSubgraph_edgeCard_eq_of_pos [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (v₀ : V) {k : ℕ} (hk : 1 ≤ k) :
    ({H : G.Subgraph | v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.ncard = k}).Finite := by
  rw [setOf_connectedSubgraph_eq_of_pos v₀ hk]
  exact finite_connectedSubgraph_edgeCard_eq hdeg v₀ k

/-- For `1 ≤ k`, the number of connected subgraphs containing `v₀` with finitely many edges of
cardinality `k` is at most `D ^ (2 * k - 1)`. -/
theorem ncard_connectedSubgraph_le_pow_sub_one [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (v₀ : V) {k : ℕ} (hk : 1 ≤ k) :
    ({H : G.Subgraph |
        v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.Finite ∧ H.edgeSet.ncard = k}).ncard ≤
      D ^ (2 * k - 1) := by
  have h1 := (finite_and_ncard_connectedSubgraph_aux hdeg v₀ k).2
  have h2 := (finite_and_ncard_closedWalk_succ hdeg v₀ (2 * k - 1)).2
  rw [show 2 * k - 1 + 1 = 2 * k by omega] at h2
  exact h1.trans h2

/-- For `1 ≤ k`, the number of connected subgraphs containing `v₀` with `H.edgeSet.ncard = k`
is at most `D ^ (2 * k - 1)`. -/
theorem ncard_connectedSubgraph_le_pow_sub_one_of_pos [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (v₀ : V) {k : ℕ} (hk : 1 ≤ k) :
    ({H : G.Subgraph | v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.ncard = k}).ncard ≤
      D ^ (2 * k - 1) := by
  rw [setOf_connectedSubgraph_eq_of_pos v₀ hk]
  exact ncard_connectedSubgraph_le_pow_sub_one hdeg v₀ hk

/-- For every `k : ℕ`, the number of connected subgraphs containing `v₀` with finitely many edges
of cardinality `k` is at most `D ^ (2 * k)`. -/
theorem ncard_connectedSubgraph_le [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (v₀ : V) (k : ℕ) :
    ({H : G.Subgraph |
        v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.Finite ∧ H.edgeSet.ncard = k}).ncard ≤
      D ^ (2 * k) := by
  rcases k with _ | k'
  · simpa using (finite_and_ncard_connectedSubgraph_aux hdeg v₀ 0).2.trans
      (finite_and_ncard_closedWalk_zero (G := G) v₀).2
  · have hpow := ncard_connectedSubgraph_le_pow_sub_one hdeg v₀ (Nat.succ_pos k')
    rcases Nat.eq_zero_or_pos D with rfl | hDpos
    · simpa [Nat.zero_pow (by omega : 0 < 2 * (k' + 1) - 1)] using hpow
    · exact hpow.trans (Nat.pow_le_pow_right hDpos (by omega))

/-- For any `M : ℕ`, the set of connected subgraphs containing `v₀` with finitely many edges of
cardinality at most `M` is finite. -/
theorem finite_connectedSubgraph_edgeCard_le [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (v₀ : V) (M : ℕ) :
    ({H : G.Subgraph |
      v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.Finite ∧ H.edgeSet.ncard ≤ M}).Finite := by
  have hunion :
      {H : G.Subgraph | v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.Finite ∧ H.edgeSet.ncard ≤ M} =
        ⋃ k ∈ Finset.range (M + 1),
          {H : G.Subgraph |
            v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.Finite ∧ H.edgeSet.ncard = k} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨hv, hc, hfin, hle⟩ ↦ ⟨H.edgeSet.ncard, Nat.lt_succ_of_le hle, hv, hc, hfin, rfl⟩,
      fun ⟨_, hk, hv, hc, hfin, hcard⟩ ↦ ⟨hv, hc, hfin, hcard ▸ Nat.le_of_lt_succ hk⟩⟩
  rw [hunion]
  exact (Finset.range (M + 1)).finite_toSet.biUnion fun k _ ↦
    finite_connectedSubgraph_edgeCard_eq hdeg v₀ k

/-- Friedli–Velenik Lemma 3.38 (edge-cardinality bound): if `2 ≤ D`, the number of connected
subgraphs of `G` containing `v₀` with finitely many edges of cardinality at most `M` is at most
`D ^ (2 * M)`. -/
theorem ncard_connectedSubgraph_edgeCard_le_le [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (hD : 2 ≤ D) (v₀ : V) (M : ℕ) :
    ({H : G.Subgraph |
        v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.Finite ∧ H.edgeSet.ncard ≤ M}).ncard ≤
      D ^ (2 * M) := by
  let S (k : ℕ) : Set G.Subgraph :=
    {H | v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.Finite ∧ H.edgeSet.ncard = k}
  have hunion :
      {H : G.Subgraph | v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.Finite ∧ H.edgeSet.ncard ≤ M} =
        S 0 ∪ ⋃ k ∈ Finset.Icc 1 M, S k := by
    ext H
    simp only [S, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    constructor
    · rintro ⟨hv, hc, hfin, hle⟩
      rcases Nat.eq_zero_or_pos H.edgeSet.ncard with h0 | hpos
      · exact Or.inl ⟨hv, hc, hfin, h0⟩
      · exact Or.inr ⟨H.edgeSet.ncard, ⟨hpos, hle⟩, hv, hc, hfin, rfl⟩
    · rintro (⟨hv, hc, hfin, h0⟩ | ⟨k, ⟨_, hk⟩, hv, hc, hfin, rfl⟩)
      · exact ⟨hv, hc, hfin, h0 ▸ Nat.zero_le M⟩
      · exact ⟨hv, hc, hfin, hk⟩
  rw [hunion]
  have hS0 : (S 0).ncard ≤ 1 := ncard_connectedSubgraph_le hdeg v₀ 0
  have hSk : ∀ k ∈ Finset.Icc 1 M, (S k).ncard ≤ D ^ (2 * k - 1) :=
    fun k hk ↦ ncard_connectedSubgraph_le_pow_sub_one hdeg v₀ (Finset.mem_Icc.mp hk).1
  calc
    (S 0 ∪ ⋃ k ∈ Finset.Icc 1 M, S k).ncard
        ≤ (S 0).ncard + (⋃ k ∈ Finset.Icc 1 M, S k).ncard := Set.ncard_union_le _ _
    _ ≤ 1 + ∑ k ∈ Finset.Icc 1 M, (S k).ncard :=
        Nat.add_le_add hS0 (Finset.set_ncard_biUnion_le (Finset.Icc 1 M) S)
    _ ≤ 1 + ∑ k ∈ Finset.Icc 1 M, D ^ (2 * k - 1) :=
        Nat.add_le_add_left (Finset.sum_le_sum hSk) 1
    _ ≤ D ^ (2 * M) := one_add_sum_pow_le hD M

private lemma exists_spanningTree_subgraph_of_induce_connected {W : Finset V}
    (hconn : (G.induce (W : Set V)).Connected) :
    ∃ H : G.Subgraph,
      H.verts = (W : Set V) ∧ H.Connected ∧ H.edgeSet.Finite ∧ H.edgeSet.ncard + 1 = W.card := by
  obtain ⟨T, hle, hT⟩ := hconn.exists_isTree_le
  let H : G.Subgraph := {
    verts := (W : Set V)
    Adj := fun x y ↦ ∃ (hx : x ∈ W) (hy : y ∈ W), T.Adj ⟨x, hx⟩ ⟨y, hy⟩
    adj_sub := fun ⟨_, _, h⟩ ↦ hle h
    edge_vert := fun ⟨hx, _, _⟩ ↦ hx
    symm := ⟨fun _ _ ⟨hx, hy, h⟩ ↦ ⟨hy, hx, h.symm⟩⟩ }
  have hcoe : H.coe = T := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨hx, hy, h⟩⟩
  have : Finite W := W.finite_toSet
  have hcoefin : H.coe.edgeSet.Finite := Set.toFinite _
  have hfin : H.edgeSet.Finite := by rw [← Subgraph.image_coe_edgeSet_coe]; exact hcoefin.image _
  have hncard : H.edgeSet.ncard = T.edgeSet.ncard := by
    rw [← Subgraph.image_coe_edgeSet_coe, hcoe]
    exact (Sym2.map.injective Subtype.coe_injective).injOn.ncard_image
  have htree := hT.ncard_edgeSet_add_one
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at htree
  exact ⟨H, rfl, ⟨hcoe ▸ hT.connected⟩, hfin, hncard ▸ htree⟩

private lemma finite_and_ncard_connectedSubgraphFinset_aux [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (v₀ : V) (M : ℕ) :
    ({W : Finset V | v₀ ∈ W ∧ (G.induce (W : Set V)).Connected ∧ W.card ≤ 1 + M}).Finite ∧
    ({W : Finset V | v₀ ∈ W ∧ (G.induce (W : Set V)).Connected ∧ W.card ≤ 1 + M}).ncard ≤
      ({H : G.Subgraph |
        v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.Finite ∧ H.edgeSet.ncard ≤ M}).ncard := by
  let A : Set (Finset V) := {W | v₀ ∈ W ∧ (G.induce (W : Set V)).Connected ∧ W.card ≤ 1 + M}
  let B : Set G.Subgraph :=
    {H | v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.Finite ∧ H.edgeSet.ncard ≤ M}
  have hBfin : B.Finite := finite_connectedSubgraph_edgeCard_le hdeg v₀ M
  classical
  let ψ : Finset V → G.Subgraph := fun W ↦
    if h : (G.induce (W : Set V)).Connected then
      (exists_spanningTree_subgraph_of_induce_connected h).choose
    else ⊥
  have hψ_mem : ∀ W ∈ A, ψ W ∈ B := by
    intro W ⟨hv₀, hconn, hcard⟩
    simp only [ψ, hconn, ↓reduceDIte]
    obtain ⟨hverts, hHconn, hfin, hsum⟩ :=
      (exists_spanningTree_subgraph_of_induce_connected hconn).choose_spec
    exact ⟨by rw [hverts]; exact hv₀, hHconn, hfin, by omega⟩
  have hψ_inj : Set.InjOn ψ A := by
    intro W₁ hW₁ W₂ hW₂ heq
    simp only [ψ, hW₁.2.1, hW₂.2.1, ↓reduceDIte] at heq
    have hv₁ := (exists_spanningTree_subgraph_of_induce_connected hW₁.2.1).choose_spec.1
    have hv₂ := (exists_spanningTree_subgraph_of_induce_connected hW₂.2.1).choose_spec.1
    exact Finset.coe_injective (by rw [← hv₁, ← hv₂, heq])
  exact ⟨(hBfin.subset (Set.image_subset_iff.mpr hψ_mem)).of_finite_image hψ_inj,
    Set.ncard_le_ncard_of_injOn ψ hψ_mem hψ_inj hBfin⟩

/-- The set of finite connected vertex subsets `W : Finset V` containing `v₀` of cardinality at
most `1 + M` is finite. -/
theorem finite_connectedSubgraphFinset_le [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (v₀ : V) (M : ℕ) :
    ({W : Finset V | v₀ ∈ W ∧ (G.induce (W : Set V)).Connected ∧ W.card ≤ 1 + M}).Finite :=
  (finite_and_ncard_connectedSubgraphFinset_aux hdeg v₀ M).1

/-- If `2 ≤ D`, the number of finite connected vertex subsets `W : Finset V` containing `v₀` of
cardinality at most `1 + M` is at most `D ^ (2 * M)`. -/
theorem card_connectedSubgraphFinset_le [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (hD : 2 ≤ D) (v₀ : V) (M : ℕ) :
    ({W : Finset V | v₀ ∈ W ∧ (G.induce (W : Set V)).Connected ∧ W.card ≤ 1 + M}).ncard ≤
      D ^ (2 * M) :=
  (finite_and_ncard_connectedSubgraphFinset_aux hdeg v₀ M).2.trans
    (ncard_connectedSubgraph_edgeCard_le_le hdeg hD v₀ M)

private lemma subgraph_verts_le_subset_edgeCard_le (hG : G.IsAcyclic) (v₀ : V) (M : ℕ) :
    {H : G.Subgraph | v₀ ∈ H.verts ∧ H.Connected ∧ H.verts.Finite ∧ H.verts.ncard ≤ 1 + M} ⊆
      {H : G.Subgraph | v₀ ∈ H.verts ∧ H.Connected ∧ H.edgeSet.Finite ∧ H.edgeSet.ncard ≤ M} := by
  intro H ⟨hv₀, hconn, hfin, hle⟩
  have htree : H.coe.IsTree := ⟨hconn.coe, hG.subgraph H⟩
  have : Finite H.verts := hfin
  have hcoefin : H.coe.edgeSet.Finite := Set.toFinite _
  have hedges_fin : H.edgeSet.Finite := by
    rw [← Subgraph.image_coe_edgeSet_coe]; exact hcoefin.image _
  have hncard : H.edgeSet.ncard = H.coe.edgeSet.ncard := by
    rw [← Subgraph.image_coe_edgeSet_coe]
    exact (Sym2.map.injective Subtype.coe_injective).injOn.ncard_image
  have hadd := htree.ncard_edgeSet_add_one
  rw [Nat.card_coe_set_eq, ← hncard] at hadd
  exact ⟨hv₀, hconn, hedges_fin, by omega⟩

/-- In an acyclic locally finite graph `G` (in particular a tree), the set of connected subgraphs
containing `v₀` with finitely many vertices of cardinality at most `1 + M` is finite. -/
theorem finite_connectedSubtree_verts_le [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (hG : G.IsAcyclic) (v₀ : V) (M : ℕ) :
    ({H : G.Subgraph |
      v₀ ∈ H.verts ∧ H.Connected ∧ H.verts.Finite ∧ H.verts.ncard ≤ 1 + M}).Finite :=
  (finite_connectedSubgraph_edgeCard_le hdeg v₀ M).subset
    (subgraph_verts_le_subset_edgeCard_le hG v₀ M)

/-- In an acyclic locally finite graph `G` (in particular a tree) with `2 ≤ D`, the number of
connected subgraphs containing `v₀` with finitely many vertices of cardinality at most `1 + M` is
at most `D ^ (2 * M)`. -/
theorem ncard_connectedSubtree_verts_le [G.LocallyFinite] {D : ℕ}
    (hdeg : ∀ v, G.degree v ≤ D) (hD : 2 ≤ D) (hG : G.IsAcyclic) (v₀ : V) (M : ℕ) :
    ({H : G.Subgraph |
        v₀ ∈ H.verts ∧ H.Connected ∧ H.verts.Finite ∧ H.verts.ncard ≤ 1 + M}).ncard ≤
      D ^ (2 * M) :=
  (Set.ncard_le_ncard (subgraph_verts_le_subset_edgeCard_le hG v₀ M)
    (finite_connectedSubgraph_edgeCard_le hdeg v₀ M)).trans
    (ncard_connectedSubgraph_edgeCard_le_le hdeg hD v₀ M)

end PublicTheorems

end SimpleGraph

end
