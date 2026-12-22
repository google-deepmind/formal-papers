module

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedConnectivity
public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull

import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Tactic.FinCases

/-!
# Generalized $k$-Connectivity of Simple Graphs

This module develops subtree assembly helpers and the `ℕ∞`-valued generalized $k$-connectivity API
for simple graphs `G : SimpleGraph V`, factored onto the canonical
`SimpleGraph.IsInternallyDisjointSteinerFamily`, `SimpleGraph.localGeneralizedConnectivity`, and
`SimpleGraph.generalizedConnectivity` definitions from
`PaperLib.Combinatorics.SimpleGraph.GeneralizedConnectivity`:

1. **Subtree composition helpers**: converting connected subgraphs into spanning subtrees
   (`SimpleGraph.Subgraph.Connected.exists_isSubtree_le`), gluing two subtrees meeting at a unique
   vertex (`SimpleGraph.Subgraph.IsSubtree.sup_of_inter_subsingleton`,
   `SimpleGraph.Subgraph.IsSubtree.sup_subgraphOfAdj`,
   `SimpleGraph.Subgraph.IsSubtree.sup_isPath`), and path subtrees
   (`SimpleGraph.Walk.IsPath.isSubtree_toSubgraph`).
2. **Internally edge-disjoint $S$-trees (`SimpleGraph.InternallyEdgeDisjointTrees`)**: factored
   directly onto `SimpleGraph.IsInternallyDisjointSteinerFamily`, together with injective
   graph-homomorphism transport (`SimpleGraph.InternallyEdgeDisjointTrees.map`).
3. **Extended-natural (`ℕ∞`) local and global generalized $k$-connectivity**:
   - `SimpleGraph.localGenConnectivity G S` ($\kappa_G(S)$) and
     `SimpleGraph.genConnectivity G k` ($\kappa_k(G)$), bridging to
     `SimpleGraph.localGeneralizedConnectivity` and `SimpleGraph.generalizedConnectivity` on finite
     graphs (`SimpleGraph.localGenConnectivity_eq_coe_localGeneralizedConnectivity`,
     `SimpleGraph.genConnectivity_eq_coe_generalizedConnectivity`).
   - Incidence/degree bounds (`SimpleGraph.localGenConnectivity_le_degree`,
     `SimpleGraph.genConnectivity_le_minDegree`) and the adjacent minimum-degree upper bound
     `SimpleGraph.genConnectivity_three_le_minDegree_sub_one` ($\kappa_3(G) \le \delta(G) - 1$ when
     two adjacent vertices attain minimum degree and `3 ≤ Fintype.card V`).
4. **Concrete witnesses**: $\kappa_3(K_4) = 2$ (`SimpleGraph.genConnectivity_top_fin_four_three`),
   sharpness on $K_{2,3}$ where no two minimum-degree vertices are adjacent
   (`SimpleGraph.genConnectivity_completeBipartite_two_three_three`), and the `|V| ≥ 3` boundary
   on $K_2$ (`SimpleGraph.genConnectivity_top_fin_two_three`).

## Main declarations

- `SimpleGraph.Subgraph.Connected.exists_isSubtree_le`,
  `SimpleGraph.Subgraph.IsSubtree.sup_of_inter_subsingleton`,
  `SimpleGraph.Subgraph.IsSubtree.sup_subgraphOfAdj`,
  `SimpleGraph.Walk.IsPath.isSubtree_toSubgraph`,
  `SimpleGraph.Subgraph.IsSubtree.sup_isPath`
- `SimpleGraph.InternallyEdgeDisjointTrees`,
  `SimpleGraph.internallyEdgeDisjointTrees_eq_isInternallyDisjointSteinerFamily`,
  `SimpleGraph.internallyEdgeDisjointTrees_def`,
  `SimpleGraph.internallyEdgeDisjointTrees_iff`,
  `SimpleGraph.Iso.internallyEdgeDisjointTrees_iff`
- `SimpleGraph.localGenConnectivity`, `SimpleGraph.localGenConnectivity_def`,
  `SimpleGraph.localGenConnectivity_eq_coe_localGeneralizedConnectivity`,
  `SimpleGraph.le_localGenConnectivity_iff`,
  `SimpleGraph.natCast_le_localGenConnectivity_iff`,
  `SimpleGraph.localGenConnectivity_le_degree`
- `SimpleGraph.genConnectivity`, `SimpleGraph.genConnectivity_def`,
  `SimpleGraph.genConnectivity_eq_coe_generalizedConnectivity`,
  `SimpleGraph.le_genConnectivity_iff`, `SimpleGraph.natCast_le_genConnectivity_iff`,
  `SimpleGraph.genConnectivity_le_minDegree`,
  `SimpleGraph.genConnectivity_three_le_minDegree_sub_one`
- `SimpleGraph.genConnectivity_top_fin_four_three`,
  `SimpleGraph.genConnectivity_completeBipartite_two_three_three`,
  `SimpleGraph.genConnectivity_top_fin_two_three`

## References

* Jing Wang, Zuozheng Zhang, Yuanqiu Huang, *The generalized 3-connectivity of burnt pancake
  graphs and godan graphs*, arXiv:2211.05619 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Subtree Assembly Helpers -/

section SubtreeAssembly

variable {V : Type*} {G : SimpleGraph V}

/-- Every connected subgraph `K : G.Subgraph` contains a spanning subtree `T ≤ K` with the same
vertex set. -/
theorem Subgraph.Connected.exists_isSubtree_le {K : G.Subgraph} (hK : K.Connected) :
    ∃ T ≤ K, T.IsSubtree ∧ T.verts = K.verts := by
  have hKcoe : K.coe.Connected := K.connected_iff'.mp hK
  obtain ⟨T₀, hT₀le, hT₀⟩ := hKcoe.exists_isTree_le
  let T : G.Subgraph :=
    { verts := K.verts
      Adj u v := ∃ (hu : u ∈ K.verts) (hv : v ∈ K.verts), T₀.Adj ⟨u, hu⟩ ⟨v, hv⟩
      adj_sub := by
        rintro u v ⟨hu, hv, h⟩
        exact K.adj_sub (hT₀le h)
      edge_vert := by
        rintro u v ⟨hu, _, _⟩
        exact hu
      symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩ }
  have hTK : T ≤ K :=
    ⟨Set.Subset.rfl, fun {u v} ⟨hu, hv, h⟩ ↦ by simpa [Subgraph.coe_adj] using hT₀le h⟩
  let e : T.coe ≃g T₀ :=
    { toFun := fun v ↦ ⟨v.val, v.property⟩
      invFun := fun v ↦ ⟨v.val, v.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro ⟨u, hu⟩ ⟨v, hv⟩
        exact ⟨fun h ↦ ⟨hu, hv, h⟩, fun ⟨_, _, h⟩ ↦ h⟩ }
  exact ⟨T, hTK, (e.isTree_iff).mpr hT₀, rfl⟩

private def liftSubgraphWalk {H K : G.Subgraph} :
    ∀ {a b : K.verts} (p : K.coe.Walk a b),
      (ha : a.val ∈ H.verts) → (hb : b.val ∈ H.verts) →
      (∀ e ∈ p.edges, e.map Subtype.val ∈ H.edgeSet) →
      H.coe.Walk ⟨a.val, ha⟩ ⟨b.val, hb⟩
  | _, _, .nil, ha, hb, _ => .nil
  | a, _, .cons (v := v) _ q, ha, hb, hedges =>
    have h1 : H.Adj a.val v.val := by
      have hm := hedges s(a, v) (by simp)
      simpa [Subgraph.mem_edgeSet] using hm
    have hv : v.val ∈ H.verts := H.edge_vert h1.symm
    .cons (show H.coe.Adj ⟨a.val, ha⟩ ⟨v.val, hv⟩ from h1)
      (liftSubgraphWalk q hv hb fun e he ↦ hedges e (by simp [he]))

private lemma liftSubgraphWalk_edges_map {H K : G.Subgraph} {a b : K.verts} (p : K.coe.Walk a b)
    (ha : a.val ∈ H.verts) (hb : b.val ∈ H.verts)
    (hedges : ∀ e ∈ p.edges, e.map Subtype.val ∈ H.edgeSet) :
    (liftSubgraphWalk p ha hb hedges).edges.map (Sym2.map Subtype.val) =
      p.edges.map (Sym2.map Subtype.val) := by
  induction p with
  | nil => rfl
  | cons _ q ih => simp [liftSubgraphWalk, ih]

private lemma liftSubgraphWalk_support_map {H K : G.Subgraph} {a b : K.verts}
    (p : K.coe.Walk a b) (ha : a.val ∈ H.verts) (hb : b.val ∈ H.verts)
    (hedges : ∀ e ∈ p.edges, e.map Subtype.val ∈ H.edgeSet) :
    (liftSubgraphWalk p ha hb hedges).support.map Subtype.val = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons _ q ih => simp [liftSubgraphWalk, ih]

private lemma exists_isCycle_of_subset {H K : G.Subgraph} {a : K.verts} {q : K.coe.Walk a a}
    (hq : q.IsCycle) (ha : a.val ∈ H.verts)
    (hedges : ∀ e ∈ q.edges, e.map Subtype.val ∈ H.edgeSet) :
    ∃ (b : H.verts) (q' : H.coe.Walk b b), q'.IsCycle := by
  let q' := liftSubgraphWalk q ha ha hedges
  refine ⟨⟨a.val, ha⟩, q', (Walk.isCycle_def q').mpr ⟨⟨?_⟩, ?_, ?_⟩⟩
  · have hnd : (q.edges.map (Sym2.map Subtype.val)).Nodup :=
      hq.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
    rw [← liftSubgraphWalk_edges_map q ha ha hedges] at hnd
    exact List.Nodup.of_map (Sym2.map Subtype.val) hnd
  · cases q with
    | nil => exact absurd rfl hq.ne_nil
    | cons _ _ => simp [liftSubgraphWalk, q']
  · have hnd : (q'.support.tail.map Subtype.val).Nodup := by
      rw [List.map_tail, liftSubgraphWalk_support_map q ha ha hedges, ← List.map_tail]
      exact hq.support_nodup.map Subtype.val_injective
    exact List.Nodup.of_map Subtype.val hnd

private lemma walk_mem_left_of_not_mem_inter {H₁ H₂ : G.Subgraph} {c : V}
    (hinter : ∀ x ∈ H₁.verts, x ∈ H₂.verts → x = c)
    {a b : (H₁ ⊔ H₂).verts} (p : (H₁ ⊔ H₂).coe.Walk a b)
    (hc : ∀ z ∈ p.support, z.val ≠ c) (ha : a.val ∈ H₁.verts) :
    (∀ z ∈ p.support, z.val ∈ H₁.verts) ∧
      (∀ e ∈ p.edges, e.map Subtype.val ∈ H₁.edgeSet) := by
  induction p with
  | nil =>
    refine ⟨fun z hz ↦ ?_, fun _ he ↦ by simp at he⟩
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ ha
  | @cons u v w hadj q ih =>
    have hu_ne : u.val ≠ c := hc u (Walk.start_mem_support _)
    have hq_c : ∀ z ∈ q.support, z.val ≠ c :=
      fun z hz ↦ hc z (List.mem_cons_of_mem u hz)
    have hu_not_h2 : u.val ∉ H₂.verts := fun hu2 ↦ hu_ne (hinter u.val ha hu2)
    have huv_h1 : H₁.Adj u.val v.val := by
      rcases hadj with h1 | h2
      · exact h1
      · exact absurd (H₂.edge_vert h2) hu_not_h2
    have hv_h1 : v.val ∈ H₁.verts := H₁.edge_vert huv_h1.symm
    obtain ⟨ihv, ihe⟩ := ih hq_c hv_h1
    refine ⟨fun z hz ↦ ?_, fun e he ↦ ?_⟩
    · simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ha
      · exact ihv z hz
    · simp only [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · simpa using huv_h1
      · exact ihe e he

private lemma not_isCycle_sup_left {H_a H_b : G.Subgraph} {c : V}
    (ha_acyc : H_a.coe.IsAcyclic) (hca : c ∈ H_a.verts)
    (hinter : ∀ x ∈ H_a.verts, x ∈ H_b.verts → x = c)
    {a : (H_a ⊔ H_b).verts} (cy : (H_a ⊔ H_b).coe.Walk a a) (hcy : cy.IsCycle)
    (hex : ∃ u ∈ cy.support, u.val ≠ c ∧ u.val ∈ H_a.verts) : False := by
  classical
  obtain ⟨u, hu_mem, hu_ne, hu_ha⟩ := hex
  by_cases hc_mem : ⟨c, Or.inl hca⟩ ∈ cy.support
  · let cy' := cy.rotate ⟨c, Or.inl hca⟩ hc_mem
    have hcy' : cy'.IsCycle := hcy.rotate hc_mem
    cases hcons : cy' with
    | nil => exact absurd (hcons ▸ hcy').not_nil (by simp)
    | @cons _ v₁ _ hcv₁ q =>
      cases hrev : q.reverse with
      | nil =>
        have hlen := hcy'.three_le_length
        have hqlen : q.length = 0 := by
          have := congrArg Walk.length hrev
          simpa using this
        rw [hcons, Walk.length_cons, hqlen] at hlen
        omega
      | @cons _ z _ hcz r =>
        have hq_nd : q.support.Nodup := by
          have hnd := (hcons ▸ hcy').support_nodup
          simpa [Walk.support_cons] using hnd
        have hqr_nd : (Walk.cons hcz r).support.Nodup := by
          rw [← hrev, Walk.support_reverse]
          exact List.nodup_reverse.mpr hq_nd
        have hc_notMem_r : ⟨c, Or.inl hca⟩ ∉ r.support := by
          rw [Walk.support_cons, List.nodup_cons] at hqr_nd
          exact hqr_nd.1
        have hr_ne_c : ∀ x ∈ r.support, x.val ≠ c := fun x hx hxc ↦
          hc_notMem_r ((Subtype.ext hxc : x = ⟨c, Or.inl hca⟩) ▸ hx)
        have hcy'_supp : cy'.support = ⟨c, Or.inl hca⟩ :: q.support := by
          rw [hcons, Walk.support_cons]
        have hu_cy' : u ∈ cy'.support :=
          (cy.mem_support_rotate_iff ⟨c, Or.inl hca⟩ hc_mem).mpr hu_mem
        have hu_r : u ∈ r.support := by
          rw [hcy'_supp, List.mem_cons] at hu_cy'
          have hu_q : u ∈ q.support :=
            hu_cy'.resolve_left (fun h ↦ hu_ne (congrArg Subtype.val h))
          have hu_qr : u ∈ (Walk.cons hcz r).support := by
            rw [← hrev, Walk.support_reverse, List.mem_reverse]
            exact hu_q
          rw [Walk.support_cons, List.mem_cons] at hu_qr
          exact hu_qr.resolve_left (fun h ↦ hu_ne (congrArg Subtype.val h))
        let r_pre := r.takeUntil u hu_r
        let r_suf := r.dropUntil u hu_r
        have hr_spec : r_pre.append r_suf = r := r.take_spec hu_r
        have hr_suf_c : ∀ x ∈ r_suf.support, x.val ≠ c := fun x hx ↦
          hr_ne_c x (hr_spec ▸ (Walk.mem_support_append_iff _ _).mpr (.inr hx))
        have hr_pre_rev_c : ∀ x ∈ r_pre.reverse.support, x.val ≠ c := by
          intro x hx
          rw [Walk.support_reverse, List.mem_reverse] at hx
          exact hr_ne_c x (hr_spec ▸ (Walk.mem_support_append_iff _ _).mpr (.inl hx))
        obtain ⟨hsuf_v, hsuf_e⟩ := walk_mem_left_of_not_mem_inter hinter r_suf hr_suf_c hu_ha
        obtain ⟨hpre_v, hpre_e⟩ :=
          walk_mem_left_of_not_mem_inter hinter r_pre.reverse hr_pre_rev_c hu_ha
        have hv₁_ha : v₁.val ∈ H_a.verts := hsuf_v v₁ (Walk.end_mem_support _)
        have hz_ha : z.val ∈ H_a.verts := hpre_v z (by simp [r_pre])
        have hv₁_ne : v₁.val ≠ c := hr_ne_c v₁ (Walk.end_mem_support _)
        have hz_ne : z.val ≠ c := hr_ne_c z (Walk.start_mem_support _)
        have hcv₁_ha : H_a.Adj c v₁.val := by
          rcases hcv₁ with h | h
          · exact h
          · exact absurd (hinter v₁.val hv₁_ha (H_b.edge_vert h.symm)) hv₁_ne
        have hcz_ha : H_a.Adj c z.val := by
          rcases hcz with h | h
          · exact h
          · exact absurd (hinter z.val hz_ha (H_b.edge_vert h.symm)) hz_ne
        have hcy'_e : ∀ e ∈ cy'.edges, e.map Subtype.val ∈ H_a.edgeSet := by
          intro e he
          rw [hcons, Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he_q
          · simpa using hcv₁_ha
          · have he_qr : e ∈ (Walk.cons hcz r).edges := by
              rw [← hrev, Walk.edges_reverse, List.mem_reverse]
              exact he_q
            rw [Walk.edges_cons, List.mem_cons] at he_qr
            rcases he_qr with rfl | he_r
            · simpa using hcz_ha
            · rw [← hr_spec, Walk.edges_append, List.mem_append] at he_r
              rcases he_r with he1 | he2
              · exact hpre_e e (by simpa)
              · exact hsuf_e e he2
        obtain ⟨b, q', hq'⟩ := exists_isCycle_of_subset hcy' hca hcy'_e
        exact ha_acyc q' hq'
  · have hcy_c : ∀ x ∈ cy.support, x.val ≠ c := fun x hx hxc ↦
      hc_mem ((Subtype.ext hxc : x = ⟨c, Or.inl hca⟩) ▸ hx)
    let cy' := cy.rotate u hu_mem
    have hcy' : cy'.IsCycle := hcy.rotate hu_mem
    have hcy'_c : ∀ x ∈ cy'.support, x.val ≠ c := fun x hx ↦
      hcy_c x ((cy.mem_support_rotate_iff u hu_mem).mp hx)
    obtain ⟨_, hcy'_e⟩ := walk_mem_left_of_not_mem_inter hinter cy' hcy'_c hu_ha
    obtain ⟨b, q', hq'⟩ := exists_isCycle_of_subset hcy' hu_ha hcy'_e
    exact ha_acyc q' hq'

/-- The supremum `H₁ ⊔ H₂` of two subtrees meeting at a unique common vertex is a subtree. -/
theorem Subgraph.IsSubtree.sup_of_inter_subsingleton {H₁ H₂ : G.Subgraph} (h₁ : H₁.IsSubtree)
    (h₂ : H₂.IsSubtree) (hne : (H₁ ⊓ H₂).verts.Nonempty)
    (hsub : (H₁ ⊓ H₂).verts.Subsingleton) : (H₁ ⊔ H₂).IsSubtree := by
  rw [Subgraph.isSubtree_iff]
  refine ⟨Subgraph.connected_sup h₁.connected.preconnected h₂.connected.preconnected hne, ?_⟩
  obtain ⟨c, hc₁, hc₂⟩ := hne
  have hinter : ∀ x ∈ H₁.verts, x ∈ H₂.verts → x = c :=
    fun x hx₁ hx₂ ↦ hsub ⟨hx₁, hx₂⟩ ⟨hc₁, hc₂⟩
  have hinter' : ∀ x ∈ H₂.verts, x ∈ H₁.verts → x = c := fun x hx₂ hx₁ ↦ hinter x hx₁ hx₂
  let e : (H₁ ⊔ H₂).coe ≃g (H₂ ⊔ H₁).coe :=
    { toFun := fun v ↦ ⟨v.val, Or.symm v.property⟩
      invFun := fun v ↦ ⟨v.val, Or.symm v.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := or_comm }
  intro w cy hcy
  have hpick : ∃ u ∈ cy.support, u.val ≠ c := by
    by_cases hw : w.val = c
    · refine ⟨cy.snd, cy.getVert_mem_support 1, fun h ↦ ?_⟩
      have hlen := hcy.three_le_length
      have h0 : cy.getVert 0 = cy.getVert 1 := by
        simpa using (Subtype.ext (h.trans hw.symm)).symm
      have := hcy.getVert_injOn' (x₁ := 0) (x₂ := 1) (by simp; omega) (by simp; omega) h0
      omega
    · exact ⟨w, Walk.start_mem_support _, hw⟩
  obtain ⟨u, hu_mem, hu_ne⟩ := hpick
  rcases u.property with hu₁ | hu₂
  · exact not_isCycle_sup_left h₁.isAcyclic hc₁ hinter cy hcy ⟨u, hu_mem, hu_ne, hu₁⟩
  · refine not_isCycle_sup_left h₂.isAcyclic hc₂ hinter' (cy.map e.toHom) (hcy.map e.injective)
      ⟨e u, ?_, hu_ne, hu₂⟩
    rw [Walk.support_map]
    exact List.mem_map_of_mem hu_mem

/-- Attaching a new vertex `v ∉ T.verts` to an existing vertex `u ∈ T.verts` along edge `h`
yields a subtree `T ⊔ G.subgraphOfAdj h`. -/
theorem Subgraph.IsSubtree.sup_subgraphOfAdj {T : G.Subgraph} (hT : T.IsSubtree) {u v : V}
    (h : G.Adj u v) (hu : u ∈ T.verts) (hv : v ∉ T.verts) :
    (T ⊔ G.subgraphOfAdj h).IsSubtree := by
  have hadj : (G.subgraphOfAdj h).IsSubtree := by
    rw [Subgraph.isSubtree_def]
    exact IsTree.coe_subgraphOfAdj h
  refine hT.sup_of_inter_subsingleton hadj ⟨u, hu, by simp⟩ ?_
  rintro x ⟨hxT, hxE⟩ y ⟨hyT, hyE⟩
  simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hxE hyE
  rcases hxE with rfl | rfl
  · rcases hyE with rfl | rfl
    · rfl
    · exact absurd hyT hv
  · exact absurd hxT hv

/-- The subgraph traced by any simple path is a subtree. -/
theorem Walk.IsPath.isSubtree_toSubgraph {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.toSubgraph.IsSubtree :=
  hp.isTree_toSubgraph

/-- Gluing a simple path `p : G.Walk u v` to a subtree `T` whose vertex set meets `p` only at
`u ∈ T.verts` yields a subtree `T ⊔ p.toSubgraph`. -/
theorem Subgraph.IsSubtree.sup_isPath {T : G.Subgraph} (hT : T.IsSubtree) {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hu : u ∈ T.verts)
    (hinter : ∀ w ∈ p.support, w ∈ T.verts → w = u) :
    (T ⊔ p.toSubgraph).IsSubtree := by
  refine hT.sup_of_inter_subsingleton hp.isSubtree_toSubgraph
    ⟨u, hu, p.start_mem_verts_toSubgraph⟩ ?_
  rintro x ⟨hxT, hxp⟩ y ⟨hyT, hyp⟩
  rw [Walk.mem_verts_toSubgraph] at hxp hyp
  exact (hinter x hxp hxT).trans (hinter y hyp hyT).symm

end SubtreeAssembly

/-! ### 2. Internally Edge-Disjoint $S$-Trees -/

section InternallyEdgeDisjoint

variable {V W : Type*} {G H : SimpleGraph V} {G' : SimpleGraph W}

/-- A family `T : ι → G.Subgraph` consists of *internally edge-disjoint $S$-trees* if each `T i`
is a subtree of `G` containing `S`, and any two distinct members `T i` and `T j` satisfy
`(T i).verts ∩ (T j).verts = S` and `Disjoint (T i).edgeSet (T j).edgeSet`.
This is definitionally `G.IsInternallyDisjointSteinerFamily S T`. -/
@[expose]
def InternallyEdgeDisjointTrees {ι : Type*} (G : SimpleGraph V) (S : Set V)
    (T : ι → G.Subgraph) : Prop :=
  G.IsInternallyDisjointSteinerFamily S T

/-- Definitional identification between `SimpleGraph.InternallyEdgeDisjointTrees` and
`SimpleGraph.IsInternallyDisjointSteinerFamily`. -/
theorem internallyEdgeDisjointTrees_eq_isInternallyDisjointSteinerFamily {ι : Type*}
    (G : SimpleGraph V) (S : Set V) (T : ι → G.Subgraph) :
    G.InternallyEdgeDisjointTrees S T = G.IsInternallyDisjointSteinerFamily S T :=
  rfl

theorem internallyEdgeDisjointTrees_def {ι : Type*} (G : SimpleGraph V) (S : Set V)
    (T : ι → G.Subgraph) :
    G.InternallyEdgeDisjointTrees S T ↔
      (∀ i, (T i).IsSubtree) ∧ (∀ i, S ⊆ (T i).verts) ∧
        Pairwise (fun i j ↦ (T i).verts ∩ (T j).verts = S) ∧
        Pairwise (fun i j ↦ Disjoint (T i).edgeSet (T j).edgeSet) :=
  ⟨fun h ↦ ⟨fun i ↦ (h.isSteinerTree i).isTree, fun i ↦ (h.isSteinerTree i).subset_verts,
    fun _ _ hij ↦ h.inter_verts_eq hij, fun _ _ hij ↦ h.disjoint_edgeSet hij⟩,
   fun h ↦ ⟨fun i ↦ ⟨h.1 i, h.2.1 i⟩, fun _ _ hij ↦ ⟨h.2.2.1 hij, h.2.2.2 hij⟩⟩⟩

@[simp, grind =]
theorem internallyEdgeDisjointTrees_iff {ι : Type*} {G : SimpleGraph V} {S : Set V}
    {T : ι → G.Subgraph} :
    G.InternallyEdgeDisjointTrees S T ↔
      (∀ i, (T i).IsSubtree) ∧ (∀ i, S ⊆ (T i).verts) ∧
        (∀ ⦃i j⦄, i ≠ j → (T i).verts ∩ (T j).verts = S) ∧
        (∀ ⦃i j⦄, i ≠ j → Disjoint (T i).edgeSet (T j).edgeSet) :=
  ⟨fun h ↦ ⟨fun i ↦ (h.isSteinerTree i).isTree, fun i ↦ (h.isSteinerTree i).subset_verts,
    fun _ _ hij ↦ h.inter_verts_eq hij, fun _ _ hij ↦ h.disjoint_edgeSet hij⟩,
   fun h ↦ ⟨fun i ↦ ⟨h.1 i, h.2.1 i⟩, fun _ _ hij ↦ ⟨h.2.2.1 hij, h.2.2.2 hij⟩⟩⟩

theorem InternallyEdgeDisjointTrees.isSubtree {ι : Type*} {S : Set V} {T : ι → G.Subgraph}
    (h : G.InternallyEdgeDisjointTrees S T) (i : ι) : (T i).IsSubtree :=
  (h.isSteinerTree i).isTree

theorem InternallyEdgeDisjointTrees.subset_verts {ι : Type*} {S : Set V} {T : ι → G.Subgraph}
    (h : G.InternallyEdgeDisjointTrees S T) (i : ι) : S ⊆ (T i).verts :=
  (h.isSteinerTree i).subset_verts

theorem InternallyEdgeDisjointTrees.inter_verts_eq {ι : Type*} {S : Set V} {T : ι → G.Subgraph}
    (h : G.InternallyEdgeDisjointTrees S T) {i j : ι} (hij : i ≠ j) :
    (T i).verts ∩ (T j).verts = S :=
  IsInternallyDisjointSteinerFamily.inter_verts_eq h hij

theorem InternallyEdgeDisjointTrees.disjoint_edgeSet {ι : Type*} {S : Set V} {T : ι → G.Subgraph}
    (h : G.InternallyEdgeDisjointTrees S T) {i j : ι} (hij : i ≠ j) :
    Disjoint (T i).edgeSet (T j).edgeSet :=
  IsInternallyDisjointSteinerFamily.disjoint_edgeSet h hij

/-- Reindexing an internally edge-disjoint family along an injective map preserves the property. -/
theorem InternallyEdgeDisjointTrees.comp_injective {ι κ : Type*} {S : Set V}
    {T : ι → G.Subgraph} (h : G.InternallyEdgeDisjointTrees S T) {f : κ → ι}
    (hf : Function.Injective f) : G.InternallyEdgeDisjointTrees S (T ∘ f) :=
  IsInternallyDisjointSteinerFamily.comp h hf

/-- Monotonicity of internally edge-disjoint $S$-trees under spanning subgraph inclusion
`G ≤ H`. -/
theorem InternallyEdgeDisjointTrees.mono {ι : Type*} {S : Set V} {T : ι → G.Subgraph}
    (hGH : G ≤ H) (h : G.InternallyEdgeDisjointTrees S T) :
    H.InternallyEdgeDisjointTrees S (fun i ↦ (T i).map (Hom.ofLE hGH)) :=
  IsInternallyDisjointSteinerFamily.mono hGH h

/-- Transport of internally edge-disjoint $S$-trees along an injective graph homomorphism
`f : G →g G'`. -/
theorem InternallyEdgeDisjointTrees.map {ι : Type*} {S : Set V} {T : ι → G.Subgraph}
    (h : G.InternallyEdgeDisjointTrees S T) (f : G →g G') (hf : Function.Injective f) :
    G'.InternallyEdgeDisjointTrees (f '' S) (fun i ↦ (T i).map f) := by
  classical
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ⟨?_, ?_⟩⟩
  · have hmem : ∀ v : ((T i).map f).verts, ∃ u ∈ (T i).verts, f u = v.val := by
      rintro ⟨v, hv⟩
      rwa [Subgraph.map_verts] at hv
    let e : (T i).coe ≃g ((T i).map f).coe :=
      { toFun := fun v ↦ ⟨f v.val, by
          rw [Subgraph.map_verts]
          exact Set.mem_image_of_mem f v.property⟩
        invFun := fun v ↦ ⟨(hmem v).choose, (hmem v).choose_spec.1⟩
        left_inv := fun v ↦ Subtype.ext (hf (hmem _).choose_spec.2)
        right_inv := fun v ↦ Subtype.ext (hmem v).choose_spec.2
        map_rel_iff' := by
          rintro ⟨u, hu⟩ ⟨v, hv⟩
          simp only [Subgraph.coe_adj, Subgraph.map_adj]
          refine ⟨fun ⟨x, y, hxy, hxu, hyv⟩ ↦ ?_, fun huv ↦ ⟨u, v, huv, rfl, rfl⟩⟩
          obtain rfl : x = u := hf hxu
          obtain rfl : y = v := hf hyv
          exact hxy }
    exact e.isTree_iff.mp (h.isSubtree i)
  · rw [Subgraph.map_verts]
    exact Set.image_mono (h.subset_verts i)
  · dsimp only
    rw [Subgraph.map_verts, Subgraph.map_verts, ← Set.image_inter hf, h.inter_verts_eq hij]
  · dsimp only
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map, Set.disjoint_iff]
    rintro _ ⟨⟨e, he₁, rfl⟩, ⟨e', he₂, heq⟩⟩
    obtain rfl : e = e' := Sym2.map.injective hf heq.symm
    exact (h.disjoint_edgeSet hij).notMem_of_mem_left he₁ he₂

/-- Graph isomorphisms preserve and reflect internally edge-disjoint $S$-trees. -/
theorem Iso.internallyEdgeDisjointTrees_iff {ι : Type*} (e : G ≃g G') (S : Set V)
    (T : ι → G.Subgraph) :
    G'.InternallyEdgeDisjointTrees (e '' S) (fun i ↦ (T i).map e.toHom) ↔
      G.InternallyEdgeDisjointTrees S T :=
  e.isInternallyDisjointSteinerFamily_iff S T

end InternallyEdgeDisjoint

/-! ### 3. Local and Global Generalized $k$-Connectivity -/

section GenConnectivity

variable {V W : Type*} {G H : SimpleGraph V} {G' : SimpleGraph W}

/-- The local generalized connectivity $\kappa_G(S)$ of `S : Set V` in `G`: the supremum in
`ℕ∞` of `r : ℕ` for which `G` admits `r` internally edge-disjoint $S$-trees. -/
@[expose]
noncomputable def localGenConnectivity (G : SimpleGraph V) (S : Set V) : ℕ∞ :=
  ⨆ (r : ℕ) (_ : ∃ T : Fin r → G.Subgraph, G.IsInternallyDisjointSteinerFamily S T), (r : ℕ∞)

theorem localGenConnectivity_def (G : SimpleGraph V) (S : Set V) :
    G.localGenConnectivity S =
      ⨆ (r : ℕ) (_ : ∃ T : Fin r → G.Subgraph, G.InternallyEdgeDisjointTrees S T), (r : ℕ∞) :=
  rfl

private theorem antitone_exists_internallyEdgeDisjointTrees (G : SimpleGraph V) (S : Set V) :
    Antitone fun r : ℕ ↦ ∃ T : Fin r → G.Subgraph, G.InternallyEdgeDisjointTrees S T := by
  rintro r₁ r₂ hr ⟨T, hT⟩
  exact ⟨T ∘ Fin.castLE hr, hT.comp_injective (Fin.castLE_injective hr)⟩

/-- A natural number `r` is at most `G.localGenConnectivity S` iff `G` admits `r` internally
edge-disjoint $S$-trees. -/
@[simp]
theorem natCast_le_localGenConnectivity_iff (G : SimpleGraph V) (S : Set V) (r : ℕ) :
    (r : ℕ∞) ≤ G.localGenConnectivity S ↔
      ∃ T : Fin r → G.Subgraph, G.InternallyEdgeDisjointTrees S T := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hno
    have hlt : ∀ n : ℕ, (∃ T : Fin n → G.Subgraph, G.InternallyEdgeDisjointTrees S T) → n < r := by
      intro n hn
      by_contra hge
      exact hno (antitone_exists_internallyEdgeDisjointTrees G S (by omega) hn)
    have hle : G.localGenConnectivity S < r := by
      rcases eq_or_ne r 0 with rfl | hr0
      · exact False.elim (hno ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩)
      · have hsup_le : G.localGenConnectivity S ≤ ((r - 1 : ℕ) : ℕ∞) := by
          rw [localGenConnectivity_def]
          refine iSup₂_le fun n hn ↦ ?_
          exact_mod_cast Nat.le_sub_one_of_lt (hlt n hn)
        exact hsup_le.trans_lt (by exact_mod_cast Nat.sub_lt (Nat.pos_of_ne_zero hr0) Nat.one_pos)
    exact absurd h hle.not_ge
  · rw [localGenConnectivity_def]
    exact le_iSup_of_le r (le_iSup_of_le h le_rfl)

/-- `c ≤ G.localGenConnectivity S` iff every natural `r ≤ c` is realized by `r` internally
edge-disjoint $S$-trees. -/
theorem le_localGenConnectivity_iff {G : SimpleGraph V} {S : Set V} {c : ℕ∞} :
    c ≤ G.localGenConnectivity S ↔
      ∀ r : ℕ, (r : ℕ∞) ≤ c → ∃ T : Fin r → G.Subgraph, G.InternallyEdgeDisjointTrees S T := by
  refine ⟨fun h r hr ↦ (natCast_le_localGenConnectivity_iff G S r).mp (hr.trans h), fun h ↦ ?_⟩
  cases c with
  | top =>
    have htop : G.localGenConnectivity S = ⊤ :=
      ENat.eq_top_iff_forall_ge.mpr fun n ↦
        (natCast_le_localGenConnectivity_iff G S n).mpr (h n le_top)
    rw [htop]
  | coe n => exact (natCast_le_localGenConnectivity_iff G S n).mpr (h n le_rfl)

/-- On a finite graph with `2 ≤ S.ncard`, `G.localGenConnectivity S` coincides with the coerced
canonical `G.localGeneralizedConnectivity S`. -/
theorem localGenConnectivity_eq_coe_localGeneralizedConnectivity [Finite V] {S : Set V}
    (hS : 2 ≤ S.ncard) :
    G.localGenConnectivity S = (G.localGeneralizedConnectivity S : ℕ∞) := by
  refine ENat.eq_of_forall_natCast_le_iff fun r ↦ ?_
  rw [natCast_le_localGenConnectivity_iff, Nat.cast_le]
  exact (le_localGeneralizedConnectivity_iff hS).symm

/-- Local generalized connectivity is monotone in the graph. -/
@[gcongr]
theorem localGenConnectivity_mono (hGH : G ≤ H) (S : Set V) :
    G.localGenConnectivity S ≤ H.localGenConnectivity S :=
  iSup_mono fun _ ↦ iSup_mono' fun ⟨_, hT⟩ ↦ ⟨⟨_, hT.mono hGH⟩, le_rfl⟩

/-- Local generalized connectivity is invariant under graph isomorphism. -/
theorem Iso.localGenConnectivity_eq (e : G ≃g G') (S : Set V) :
    G'.localGenConnectivity (e '' S) = G.localGenConnectivity S := by
  refine ENat.eq_of_forall_natCast_le_iff fun r ↦ ?_
  rw [natCast_le_localGenConnectivity_iff, natCast_le_localGenConnectivity_iff]
  refine ⟨fun ⟨T, hT⟩ ↦ ?_, fun ⟨T, hT⟩ ↦ ⟨_, (e.internallyEdgeDisjointTrees_iff S T).mpr hT⟩⟩
  let T₀ : Fin r → G.Subgraph := fun i ↦ (T i).map e.symm.toHom
  have hT₀ := hT.map e.symm.toHom e.symm.injective
  have hS : e.symm '' (e '' S) = S := by
    rw [← Set.image_comp]
    simp [Set.image_id']
  exact ⟨T₀, hS ▸ hT₀⟩

/-- For any vertex `v ∈ S` in a subset `S` with at least two vertices, `G.localGenConnectivity S`
is at most the degree `G.degree v`. -/
theorem localGenConnectivity_le_degree {v : V} [Fintype (G.neighborSet v)] {S : Set V}
    (hv : v ∈ S) (hS : S.Nontrivial) :
    G.localGenConnectivity S ≤ G.degree v := by
  rw [← not_lt]
  intro hlt
  have hle : ((G.degree v + 1 : ℕ) : ℕ∞) ≤ G.localGenConnectivity S := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt hlt
  obtain ⟨T, hT⟩ := (natCast_le_localGenConnectivity_iff G S (G.degree v + 1)).mp hle
  have hcard := hT.card_le_degree hS hv
  rw [Fintype.card_fin] at hcard
  omega

/-- The generalized $k$-connectivity $\kappa_k(G)$ of a simple graph `G`: the infimum of
`G.localGenConnectivity ↑S` over all $k$-element subsets `S : Finset V`. -/
@[expose]
noncomputable def genConnectivity (G : SimpleGraph V) (k : ℕ) : ℕ∞ :=
  sInf ((fun S : Finset V ↦ G.localGenConnectivity (S : Set V)) '' {S : Finset V | S.card = k})

theorem genConnectivity_def (G : SimpleGraph V) (k : ℕ) :
    G.genConnectivity k =
      sInf ((fun S : Finset V ↦ G.localGenConnectivity (S : Set V)) ''
        {S : Finset V | S.card = k}) :=
  rfl

/-- Lower bound characterization of `G.genConnectivity k`: `c ≤ G.genConnectivity k` iff every
$k$-element vertex set has local generalized connectivity at least `c`. -/
theorem le_genConnectivity_iff {G : SimpleGraph V} {k : ℕ} {c : ℕ∞} :
    c ≤ G.genConnectivity k ↔
      ∀ S : Finset V, S.card = k → c ≤ G.localGenConnectivity (S : Set V) := by
  rw [genConnectivity_def, le_sInf_iff]
  simp only [Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  exact ⟨fun h S hS ↦ h _ S hS rfl, fun h _ S hS heq ↦ heq ▸ h S hS⟩

/-- A natural number `r` is at most `G.genConnectivity k` iff every $k$-element vertex subset `S`
admits `r` internally edge-disjoint $S$-trees. -/
@[simp]
theorem natCast_le_genConnectivity_iff (G : SimpleGraph V) (k r : ℕ) :
    (r : ℕ∞) ≤ G.genConnectivity k ↔
      ∀ S : Finset V, S.card = k →
        ∃ T : Fin r → G.Subgraph, G.InternallyEdgeDisjointTrees (S : Set V) T := by
  simp only [le_genConnectivity_iff, natCast_le_localGenConnectivity_iff]

/-- Generalized $k$-connectivity is bounded above by every $k$-element local generalized
connectivity. -/
theorem genConnectivity_le_localGenConnectivity (G : SimpleGraph V) {S : Finset V} {k : ℕ}
    (hS : S.card = k) : G.genConnectivity k ≤ G.localGenConnectivity (S : Set V) :=
  sInf_le ⟨S, hS, rfl⟩

/-- On a finite graph with `2 ≤ k ≤ Nat.card V`, `G.genConnectivity k` coincides with the coerced
canonical `G.generalizedConnectivity k`. -/
theorem genConnectivity_eq_coe_generalizedConnectivity [Finite V] {k : ℕ}
    (hk2 : 2 ≤ k) (hkV : k ≤ Nat.card V) :
    G.genConnectivity k = (G.generalizedConnectivity k : ℕ∞) := by
  classical
  refine ENat.eq_of_forall_natCast_le_iff fun r ↦ ?_
  rw [natCast_le_genConnectivity_iff, Nat.cast_le, le_generalizedConnectivity_iff hkV]
  refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
  · have hSfin : S.Finite := Set.toFinite S
    have hcard : hSfin.toFinset.card = k := by
      rw [← Set.ncard_coe_finset, hSfin.coe_toFinset]
      exact hS
    obtain ⟨T, hT⟩ := h hSfin.toFinset hcard
    rw [Set.Finite.coe_toFinset] at hT
    exact le_localGeneralizedConnectivity (hS.symm ▸ hk2) hT
  · have hSncard : (S : Set V).ncard = k := by simpa using hS
    exact (le_localGeneralizedConnectivity_iff (hSncard.symm ▸ hk2)).mp
      (h (S : Set V) hSncard)

/-- Generalized $k$-connectivity is monotone in the graph. -/
@[gcongr]
theorem genConnectivity_mono (hGH : G ≤ H) (k : ℕ) :
    G.genConnectivity k ≤ H.genConnectivity k :=
  le_genConnectivity_iff.mpr fun S hS ↦
    (le_genConnectivity_iff.mp le_rfl S hS).trans (localGenConnectivity_mono hGH S)

/-- Generalized $k$-connectivity is invariant under graph isomorphism. -/
theorem Iso.genConnectivity_eq (e : G ≃g G') (k : ℕ) :
    G'.genConnectivity k = G.genConnectivity k := by
  classical
  refine le_antisymm ?_ ?_
  · rw [le_genConnectivity_iff]
    intro S hS
    have hmem : (S.image e.toEquiv).card = k := by
      simp [Finset.card_image_of_injective _ e.injective, hS]
    have hle := G'.genConnectivity_le_localGenConnectivity hmem
    simpa [Finset.coe_image, e.localGenConnectivity_eq] using hle
  · rw [le_genConnectivity_iff]
    intro S' hS'
    have hmem : (S'.image e.symm.toEquiv).card = k := by
      simp [Finset.card_image_of_injective _ e.symm.injective, hS']
    have hle := G.genConnectivity_le_localGenConnectivity hmem
    simpa [Finset.coe_image, e.symm.localGenConnectivity_eq] using hle

/-- On a finite graph with `2 ≤ k ≤ Fintype.card V`, `G.genConnectivity k ≤ G.minDegree`. -/
theorem genConnectivity_le_minDegree [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    (hk2 : 2 ≤ k) (hkcard : k ≤ Fintype.card V) :
    G.genConnectivity k ≤ G.minDegree := by
  rw [genConnectivity_eq_coe_generalizedConnectivity hk2
    (by simpa [Nat.card_eq_fintype_card] using hkcard)]
  exact Nat.cast_le.mpr (generalizedConnectivity_le_minDegree hk2 hkcard)

/-- **Adjacent minimum-degree upper bound** (Chartrand–Li–Li–Zhou): if a finite graph `G` on at
least three vertices has two adjacent vertices both attaining `G.minDegree`, then
`G.genConnectivity 3 ≤ G.minDegree - 1`. -/
theorem genConnectivity_three_le_minDegree_sub_one [Fintype V] [DecidableRel G.Adj]
    (hcard : 3 ≤ Fintype.card V)
    (hadj : ∃ u v : V, G.Adj u v ∧ G.degree u = G.minDegree ∧ G.degree v = G.minDegree) :
    G.genConnectivity 3 ≤ G.minDegree - 1 := by
  obtain ⟨u, v, huv, hu, hv⟩ := hadj
  rw [genConnectivity_eq_coe_generalizedConnectivity (by decide)
    (by simpa [Nat.card_eq_fintype_card] using hcard)]
  have hle := generalizedConnectivity_le_minDegree_sub_one huv hu hv le_rfl hcard
  have hcoe : ((G.minDegree - 1 : ℕ) : ℕ∞) = (G.minDegree : ℕ∞) - 1 := (ENat.natCast_sub _ _).symm
  exact hcoe ▸ Nat.cast_le.mpr hle

end GenConnectivity

/-! ### 4. Concrete Witnesses -/

section Witnesses

private lemma internallyEdgeDisjointTrees_pair {V : Type*} {G : SimpleGraph V} {S : Set V}
    {T₀ T₁ : G.Subgraph} (h0 : T₀.IsSubtree) (h1 : T₁.IsSubtree)
    (hs0 : S ⊆ T₀.verts) (hs1 : S ⊆ T₁.verts)
    (hinter : T₀.verts ∩ T₁.verts ⊆ S) (hedges : Disjoint T₀.edgeSet T₁.edgeSet) :
    G.InternallyEdgeDisjointTrees S (fun i : Fin 2 ↦ if i = 0 then T₀ else T₁) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ⟨?_, ?_⟩⟩
  · fin_cases i
    · exact ⟨h0, hs0⟩
    · exact ⟨h1, hs1⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact subset_antisymm hinter (Set.subset_inter hs0 hs1)
    · rw [Set.inter_comm]; exact subset_antisymm hinter (Set.subset_inter hs0 hs1)
    · exact absurd rfl hij
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hedges
    · exact hedges.symm
    · exact absurd rfl hij

private lemma isTree_pathTwo {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c) :
    (Walk.cons hab (Walk.cons hbc Walk.nil)).toSubgraph.IsSubtree := by
  refine Walk.IsPath.isSubtree_toSubgraph ?_
  rw [Walk.isPath_def]
  simp [hab.ne, hac, hbc.ne]

private lemma isTree_pathThree {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    (Walk.cons hab (Walk.cons hbc (Walk.cons hcd Walk.nil))).toSubgraph.IsSubtree := by
  refine Walk.IsPath.isSubtree_toSubgraph ?_
  rw [Walk.isPath_def]
  simp [hab.ne, hac, had, hbc.ne, hbd, hcd.ne]

/-- Positive witness: $\kappa_3(K_4) = 2$. -/
theorem genConnectivity_top_fin_four_three :
    (⊤ : SimpleGraph (Fin 4)).genConnectivity 3 = 2 := by
  rw [genConnectivity_eq_coe_generalizedConnectivity (by decide) (by simp)]
  exact_mod_cast generalizedConnectivity_top_fin_four_three

private lemma completeBipartite_two_three_single_left (l₀ l₁ : Fin 2) (hl : l₀ ≠ l₁)
    (b c : Fin 3) (hbc : b ≠ c) :
    ∃ T : Fin 2 → (completeBipartiteGraph (Fin 2) (Fin 3)).Subgraph,
      (completeBipartiteGraph (Fin 2) (Fin 3)).InternallyEdgeDisjointTrees
        ({Sum.inl l₀, Sum.inr b, Sum.inr c} : Set (Fin 2 ⊕ Fin 3)) T := by
  have hadj_lr : ∀ (l : Fin 2) (r : Fin 3),
      (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl l) (Sum.inr r) := by
    intro l r; simp [completeBipartiteGraph_adj]
  have hadj_rl : ∀ (r : Fin 3) (l : Fin 2),
      (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inr r) (Sum.inl l) := by
    intro r l; simp [completeBipartiteGraph_adj]
  obtain ⟨d, -, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({b, c} : Finset (Fin 3))) (t := Finset.univ)
    (by rw [Finset.card_pair hbc, Finset.card_univ]; decide)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  obtain ⟨hdb, hdc⟩ := hd
  let p₀ : (completeBipartiteGraph (Fin 2) (Fin 3)).Walk (Sum.inr b) (Sum.inr c) :=
    Walk.cons (hadj_rl b l₀) (Walk.cons (hadj_lr l₀ c) Walk.nil)
  let p₁ : (completeBipartiteGraph (Fin 2) (Fin 3)).Walk (Sum.inl l₀) (Sum.inr b) :=
    Walk.cons (hadj_lr l₀ d) (Walk.cons (hadj_rl d l₁) (Walk.cons (hadj_lr l₁ b) Walk.nil))
  refine ⟨_, internallyEdgeDisjointTrees_pair
    (isTree_pathTwo (hadj_rl b l₀) (hadj_lr l₀ c) (by simp [hbc]))
    ((isTree_pathThree (hadj_lr l₀ d) (hadj_rl d l₁) (hadj_lr l₁ b)
      (by simp [hl]) (by simp) (by simp [hdb])).sup_subgraphOfAdj
        (hadj_lr l₁ c) (by simp) (by simp [Ne.symm hdc, Ne.symm hbc]))
    ?_ ?_ ?_ ?_⟩
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> simp
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> simp
  · rintro x ⟨hx0, _⟩
    simp only [Walk.verts_toSubgraph, Walk.support_cons, Walk.support_nil,
      Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx0
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · rw [Set.disjoint_left]
    intro e he0 he1
    simp only [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at he0
    simp only [Subgraph.edgeSet_sup, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet, Walk.edges_cons,
      Walk.edges_nil, edgeSet_subgraphOfAdj, Set.mem_union, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_singleton_iff] at he1
    rcases he0 with rfl | rfl <;> rcases he1 with (h | h | h) | h <;>
      simp [hl, hbc, hbc.symm, Ne.symm hdb, Ne.symm hdc] at h

private lemma completeBipartite_two_three_two_left (r : Fin 3) :
    ∃ T : Fin 2 → (completeBipartiteGraph (Fin 2) (Fin 3)).Subgraph,
      (completeBipartiteGraph (Fin 2) (Fin 3)).InternallyEdgeDisjointTrees
        ({Sum.inl 0, Sum.inl 1, Sum.inr r} : Set (Fin 2 ⊕ Fin 3)) T := by
  have hadj_lr : ∀ (l : Fin 2) (s : Fin 3),
      (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl l) (Sum.inr s) := by
    intro l s; simp [completeBipartiteGraph_adj]
  have hadj_rl : ∀ (s : Fin 3) (l : Fin 2),
      (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inr s) (Sum.inl l) := by
    intro s l; simp [completeBipartiteGraph_adj]
  let b : Fin 3 := r + 1
  let c : Fin 3 := r + 2
  have hrb : r ≠ b := by fin_cases r <;> decide
  have hrc : r ≠ c := by fin_cases r <;> decide
  have hbc : b ≠ c := by fin_cases r <;> decide
  let p₀ : (completeBipartiteGraph (Fin 2) (Fin 3)).Walk (Sum.inr r) (Sum.inl 1) :=
    Walk.cons (hadj_rl r 0) (Walk.cons (hadj_lr 0 b) (Walk.cons (hadj_rl b 1) Walk.nil))
  let p₁ : (completeBipartiteGraph (Fin 2) (Fin 3)).Walk (Sum.inr r) (Sum.inl 0) :=
    Walk.cons (hadj_rl r 1) (Walk.cons (hadj_lr 1 c) (Walk.cons (hadj_rl c 0) Walk.nil))
  refine ⟨_, internallyEdgeDisjointTrees_pair
    (isTree_pathThree (hadj_rl r 0) (hadj_lr 0 b) (hadj_rl b 1)
      (by simp [hrb]) (by simp) (by simp))
    (isTree_pathThree (hadj_rl r 1) (hadj_lr 1 c) (hadj_rl c 0)
      (by simp [hrc]) (by simp) (by simp))
    ?_ ?_ ?_ ?_⟩
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> simp
  · intro x hx
    rcases hx with rfl | rfl | rfl <;> simp
  · rintro x ⟨hx0, hx1⟩
    simp only [Walk.verts_toSubgraph, Walk.support_cons, Walk.support_nil,
      Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hx0 hx1
    rcases hx0 with rfl | rfl | rfl | rfl <;> rcases hx1 with h | h | h | h <;>
      simp [hrc, hbc, hrb.symm] at h ⊢
  · rw [Set.disjoint_left]
    intro e he0 he1
    simp only [Walk.edgeSet_toSubgraph, Walk.mem_edgeSet, Walk.edges_cons, Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at he0 he1
    rcases he0 with rfl | rfl | rfl <;> rcases he1 with h | h | h <;>
      simp [hrc, hbc, hrb.symm] at h

private lemma set_pair_inl_eq {α : Type*} {a b : Fin 2} (hab : a ≠ b) (c : Fin 2 ⊕ α) :
    ({Sum.inl a, Sum.inl b, c} : Set (Fin 2 ⊕ α)) = {Sum.inl 0, Sum.inl 1, c} := by
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · rfl
  · rw [Set.insert_comm]; rfl
  · exact absurd rfl hab

private lemma fin2_ne_one_sub (a : Fin 2) : a ≠ 1 - a := by
  fin_cases a <;> decide

/-- Sharpness witness for `SimpleGraph.genConnectivity_three_le_minDegree_sub_one`: on $K_{2,3}$
the minimum degree is `2`, no two degree-`2` vertices are adjacent, and $\kappa_3(K_{2,3}) = 2$. -/
theorem genConnectivity_completeBipartite_two_three_three :
    (completeBipartiteGraph (Fin 2) (Fin 3)).genConnectivity 3 = 2 := by
  classical
  let G := completeBipartiteGraph (Fin 2) (Fin 3)
  have hdeg_r : ∀ r : Fin 3, G.degree (Sum.inr r) = 2 := by
    intro r
    rw [← G.card_neighborFinset_eq_degree]
    have heq : G.neighborFinset (Sum.inr r) = {Sum.inl 0, Sum.inl 1} := by
      ext (a | b) <;> simp only [mem_neighborFinset, mem_insert, mem_singleton,
        completeBipartiteGraph_adj, G]
      · fin_cases a <;> simp
      · simp
    rw [heq, Finset.card_pair (by decide)]
  have hdeg_l : ∀ l : Fin 2, G.degree (Sum.inl l) = 3 := by
    intro l
    rw [← G.card_neighborFinset_eq_degree]
    have heq : G.neighborFinset (Sum.inl l) = {Sum.inr 0, Sum.inr 1, Sum.inr 2} := by
      ext (a | b) <;> simp only [mem_neighborFinset, mem_insert, mem_singleton,
        completeBipartiteGraph_adj, G]
      · simp
      · fin_cases b <;> simp
    rw [heq]
    decide
  have hmin : G.minDegree = 2 := by
    refine le_antisymm ?_ ?_
    · simpa [hdeg_r 0] using G.minDegree_le_degree (Sum.inr 0)
    · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      rw [hv]
      rcases v with l | r
      · rw [hdeg_l l]; omega
      · rw [hdeg_r r]
  refine le_antisymm ?_ ?_
  · exact (genConnectivity_le_minDegree (G := G) (by decide) (by simp)).trans (by simp [hmin])
  · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, natCast_le_genConnectivity_iff]
    intro S hS
    have hadj_lr : ∀ (l : Fin 2) (r : Fin 3),
        (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inl l) (Sum.inr r) := by
      intro l r; simp [completeBipartiteGraph_adj]
    have hadj_rl : ∀ (r : Fin 3) (l : Fin 2),
        (completeBipartiteGraph (Fin 2) (Fin 3)).Adj (Sum.inr r) (Sum.inl l) := by
      intro r l; simp [completeBipartiteGraph_adj]
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hS
    rcases u with l1 | r1 <;> rcases v with l2 | r2 <;> rcases w with l3 | r3
    · exfalso; fin_cases l1 <;> fin_cases l2 <;> fin_cases l3 <;> simp at huv huw hvw
    · have hl : l1 ≠ l2 := fun h ↦ huv (congrArg Sum.inl h)
      rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
        set_pair_inl_eq hl (Sum.inr r3)]
      exact completeBipartite_two_three_two_left r3
    · have hl : l1 ≠ l3 := fun h ↦ huw (congrArg Sum.inl h)
      rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
        Set.pair_comm (Sum.inr r2) (Sum.inl l3), set_pair_inl_eq hl (Sum.inr r2)]
      exact completeBipartite_two_three_two_left r2
    · have hr : r2 ≠ r3 := fun h ↦ hvw (congrArg Sum.inr h)
      simpa only [Finset.coe_insert, Finset.coe_singleton] using
        completeBipartite_two_three_single_left l1 (1 - l1) (fin2_ne_one_sub l1) r2 r3 hr
    · have hl : l2 ≠ l3 := fun h ↦ hvw (congrArg Sum.inl h)
      rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
        Set.insert_comm (Sum.inr r1) (Sum.inl l2),
        Set.pair_comm (Sum.inr r1) (Sum.inl l3),
        set_pair_inl_eq hl (Sum.inr r1)]
      exact completeBipartite_two_three_two_left r1
    · have hr : r1 ≠ r3 := fun h ↦ huw (congrArg Sum.inr h)
      rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton, Set.insert_comm]
      exact completeBipartite_two_three_single_left l2 (1 - l2) (fin2_ne_one_sub l2) r1 r3 hr
    · have hr : r1 ≠ r2 := fun h ↦ huv (congrArg Sum.inr h)
      rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
        Set.pair_comm (Sum.inr r2) (Sum.inl l3), Set.insert_comm (Sum.inr r1) (Sum.inl l3)]
      exact completeBipartite_two_three_single_left l3 (1 - l3) (fin2_ne_one_sub l3) r1 r2 hr
    · have hset : ({Sum.inr r1, Sum.inr r2, Sum.inr r3} : Set (Fin 2 ⊕ Fin 3)) =
          {Sum.inr 0, Sum.inr 1, Sum.inr 2} := by
        have h12 : r1 ≠ r2 := fun h ↦ huv (congrArg Sum.inr h)
        have h13 : r1 ≠ r3 := fun h ↦ huw (congrArg Sum.inr h)
        have h23 : r2 ≠ r3 := fun h ↦ hvw (congrArg Sum.inr h)
        fin_cases r1 <;> fin_cases r2 <;> fin_cases r3 <;>
          first
          | exact absurd rfl h12
          | exact absurd rfl h13
          | exact absurd rfl h23
          | (ext (l | r)
             · simp
             · fin_cases r <;> simp)
      rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton, hset]
      let p₀ : (completeBipartiteGraph (Fin 2) (Fin 3)).Walk (Sum.inr 0) (Sum.inr 1) :=
        Walk.cons (hadj_rl 0 0) (Walk.cons (hadj_lr 0 1) Walk.nil)
      let p₁ : (completeBipartiteGraph (Fin 2) (Fin 3)).Walk (Sum.inr 0) (Sum.inr 1) :=
        Walk.cons (hadj_rl 0 1) (Walk.cons (hadj_lr 1 1) Walk.nil)
      refine ⟨_, internallyEdgeDisjointTrees_pair
        ((isTree_pathTwo (hadj_rl 0 0) (hadj_lr 0 1) (by decide)).sup_subgraphOfAdj
          (hadj_lr 0 2) (by simp) (by simp))
        ((isTree_pathTwo (hadj_rl 0 1) (hadj_lr 1 1) (by decide)).sup_subgraphOfAdj
          (hadj_lr 1 2) (by simp) (by simp))
        ?_ ?_ ?_ ?_⟩
      · intro x hx
        rcases hx with rfl | rfl | rfl <;> simp
      · intro x hx
        rcases hx with rfl | rfl | rfl <;> simp
      · rintro x ⟨hx0, hx1⟩
        rcases x with l | r
        · fin_cases l <;> simp at hx0 hx1
        · fin_cases r <;> simp
      · rw [Set.disjoint_left]
        intro e he0 he1
        simp only [Subgraph.edgeSet_sup, Walk.edgeSet_toSubgraph, Walk.mem_edgeSet, Walk.edges_cons,
          Walk.edges_nil, edgeSet_subgraphOfAdj, Set.mem_union, List.mem_cons,
          List.not_mem_nil, or_false, Set.mem_singleton_iff] at he0 he1
        rcases he0 with (rfl | rfl) | rfl <;> rcases he1 with (h | h) | h <;>
          simp at h

/-- Boundary witness for `SimpleGraph.genConnectivity_three_le_minDegree_sub_one`: on $K_2$ the
vertex-count hypothesis `3 ≤ Fintype.card V` fails and $\kappa_3(K_2) = \top$. -/
theorem genConnectivity_top_fin_two_three :
    (⊤ : SimpleGraph (Fin 2)).genConnectivity 3 = ⊤ := by
  rw [genConnectivity_def]
  have hempty : {S : Finset (Fin 2) | S.card = 3} = ∅ := by
    ext S
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have := S.card_le_univ
    rw [Fintype.card_fin] at this
    omega
  simp [hempty]

end Witnesses

end SimpleGraph
