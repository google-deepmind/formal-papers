/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.CactusGraph.Characterization
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge

/-!
# Fundamental-Cycle Characterization and Extremal Edge Bound for Cactus Graphs

Develops the spanning-tree fundamental-cycle characterization of finite cactus graphs and the sharp
extremal edge bound `|E(G)| ≤ ⌊3(|V| - 1)/2⌋`.

## Main declarations

- `SimpleGraph.HasDisjointFundamentalPaths`, `SimpleGraph.hasDisjointFundamentalPaths_def`,
  `SimpleGraph.hasDisjointFundamentalPaths_iff`: pairwise edge-disjointness of unique `T`-paths
  between endpoints of distinct co-tree chords relative to a spanning tree `T ≤ G`.
- `SimpleGraph.isCactus_iff_hasDisjointFundamentalPaths`: a finite graph `G` with spanning tree
  `T ≤ G` is a cactus iff `G.HasDisjointFundamentalPaths T hT`.
- `SimpleGraph.isCactus_iff_disjoint_fundamentalCycles`: equivalence in terms of pairwise
  edge-disjointness of the fundamental cycles `fundamentalCycle hTG hT hc`.
- `SimpleGraph.IsCactus.two_mul_card_edgeFinset_le`, `SimpleGraph.IsCactus.card_edgeFinset_le`:
  sharp edge bounds `2 * |E(G)| ≤ 3 * (|V| - 1)` and `|E(G)| ≤ ⌊3(|V| - 1)/2⌋`.

## Formalization notes

None.

## References

* René Brandenberg, Paul Stursberg, *Extremal solutions for Network Flow with Differential
  Constraints -- A Generalization of Spanning Trees*, arXiv:2308.07396 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section FundamentalCycles

variable {V : Type*}

/-- A graph `G` has **disjoint fundamental paths** with respect to a tree `T` when the unique
`T`-paths between the endpoints of any two distinct co-tree chords share no tree edges. -/
def HasDisjointFundamentalPaths (G T : SimpleGraph V) (hT : T.IsTree) : Prop :=
  ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, (G.coTree T).Adj u₁ v₁ → (G.coTree T).Adj u₂ v₂ →
    ∀ ⦃e : Sym2 V⦄, e ∈ (hT.uniquePath u₁ v₁).edges → e ∈ (hT.uniquePath u₂ v₂).edges →
      s(u₁, v₁) = s(u₂, v₂)

theorem hasDisjointFundamentalPaths_def (G T : SimpleGraph V) (hT : T.IsTree) :
    G.HasDisjointFundamentalPaths T hT =
      (∀ ⦃u₁ v₁ u₂ v₂ : V⦄, (G.coTree T).Adj u₁ v₁ → (G.coTree T).Adj u₂ v₂ →
        ∀ ⦃e : Sym2 V⦄, e ∈ (hT.uniquePath u₁ v₁).edges → e ∈ (hT.uniquePath u₂ v₂).edges →
          s(u₁, v₁) = s(u₂, v₂)) := rfl

@[simp, grind =]
theorem hasDisjointFundamentalPaths_iff (G T : SimpleGraph V) (hT : T.IsTree) :
    G.HasDisjointFundamentalPaths T hT ↔
      ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, (G.coTree T).Adj u₁ v₁ → (G.coTree T).Adj u₂ v₂ →
        ∀ ⦃e : Sym2 V⦄, e ∈ (hT.uniquePath u₁ v₁).edges → e ∈ (hT.uniquePath u₂ v₂).edges →
          s(u₁, v₁) = s(u₂, v₂) := Iff.rfl

private lemma walk_eq_of_isPath_of_edges_subset {G : SimpleGraph V} {u v : V}
    {q : G.Walk u v} (hq : q.IsPath) :
    ∀ {p : G.Walk u v}, p.IsPath → (∀ e ∈ p.edges, e ∈ q.edges) → p = q := by
  induction q with
  | nil =>
    intro p hp _; cases p with
    | nil => rfl
    | cons _ p' => exact ((List.nodup_cons.mp hp.support_nodup).1 p'.end_mem_support).elim
  | @cons a b c hadj q' ih =>
    intro p hp hsub
    have ha_not : a ∉ q'.support := (List.nodup_cons.mp hq.support_nodup).1
    cases p with
    | nil => exact (ha_not q'.end_mem_support).elim
    | @cons _ x _ hadjP p' =>
      have hmem : s(a, x) ∈ s(a, b) :: q'.edges := by
        have h := hsub s(a, x) (Walk.edges_cons hadjP p' ▸ List.mem_cons_self)
        rwa [Walk.edges_cons hadj q'] at h
      have hx : x = b := (List.mem_cons.mp hmem).elim
        (fun heq ↦ (Sym2.eq_iff.mp heq).elim (·.2) (fun h ↦ absurd h.1 hadj.ne))
        (fun hm ↦ (ha_not (Walk.fst_mem_support_of_mem_edges _ hm)).elim)
      subst hx; have hp'_not : a ∉ p'.support := (List.nodup_cons.mp hp.support_nodup).1
      rw [ih hq.of_cons hp.of_cons fun e he ↦
        (List.mem_cons.mp (Walk.edges_cons hadj q' ▸
          hsub e (Walk.edges_cons hadjP p' ▸ List.mem_cons_of_mem _ he))).elim
          (fun heq ↦ (hp'_not (Walk.fst_mem_support_of_mem_edges _ (heq ▸ he))).elim) id]

private noncomputable def replaceCoTreeWithUniquePath {G T : SimpleGraph V} (hT : T.IsTree) :
    ∀ {u v : V}, G.Walk u v → T.Walk u v
  | _, _, .nil => .nil
  | u, _, .cons (v := b) _ q' => by
    classical
    exact if h : T.Adj u b then .cons h (replaceCoTreeWithUniquePath hT q')
      else (hT.uniquePath u b).append (replaceCoTreeWithUniquePath hT q')

private lemma mem_edges_replaceCoTreeWithUniquePath {G T : SimpleGraph V} (hT : T.IsTree) :
    ∀ {u v : V} (q : G.Walk u v) {e : Sym2 V},
      e ∈ (replaceCoTreeWithUniquePath hT q).edges → e ∈ q.edges ∨
        ∃ a b : V, (G.coTree T).Adj a b ∧ s(a, b) ∈ q.edges ∧ e ∈ (hT.uniquePath a b).edges
  | _, _, .nil, _, he => by simp [replaceCoTreeWithUniquePath] at he
  | u, _, .cons (v := b) hadj q', e, he => by
    classical
    dsimp only [replaceCoTreeWithUniquePath] at he; split_ifs at he with hTadj
    · rcases List.mem_cons.mp (Walk.edges_cons _ _ ▸ he) with rfl | he'
      · exact Or.inl (by simp)
      · exact (mem_edges_replaceCoTreeWithUniquePath hT q' he').imp (fun hq ↦ by simp [hq])
          fun ⟨a, b', hc, hm, heP⟩ ↦ ⟨a, b', hc, by simp [hm], heP⟩
    · rcases List.mem_append.mp (Walk.edges_append _ _ ▸ he) with heP | he'
      · exact Or.inr ⟨u, b, ⟨hadj, hTadj⟩, by simp, heP⟩
      · exact (mem_edges_replaceCoTreeWithUniquePath hT q' he').imp (fun hq ↦ by simp [hq])
          fun ⟨a, b', hc, hm, heP⟩ ↦ ⟨a, b', hc, by simp [hm], heP⟩

private lemma exists_cons_of_mem_edges_isCycle {G : SimpleGraph V} {w : V} {c : G.Walk w w}
    (hc : c.IsCycle) {u v : V} (he : s(u, v) ∈ c.edges) :
    ∃ (huv : G.Adj u v) (q : G.Walk v u), q.IsPath ∧ s(u, v) ∉ q.edges ∧
      (Walk.cons huv q).IsCycle ∧ (Walk.cons huv q).toSubgraph = c.toSubgraph := by
  classical
  have hu : u ∈ c.support := Walk.fst_mem_support_of_mem_edges c he
  let c₁ := c.rotate u hu; have hc₁ : c₁.IsCycle := hc.rotate hu
  have hsub₁ : c₁.toSubgraph = c.toSubgraph := c.toSubgraph_rotate hu
  have he₁ : s(u, v) ∈ c₁.edges := (c.rotate_edges u hu).mem_iff.mpr he
  cases hc₁_eq : c₁ with
  | nil => exact (hc₁.ne_nil hc₁_eq).elim
  | @cons _ a _ h₁ q₁ =>
    have hq₁_path : q₁.IsPath := (Walk.isPath_def _).mpr <| by
      have h := hc₁.support_nodup; rw [hc₁_eq, Walk.support_cons, List.tail_cons] at h; exact h
    have hs_not : s(u, a) ∉ q₁.edges := (List.nodup_cons.mp <| by
      have h := hc₁.isTrail.edges_nodup; rw [hc₁_eq, Walk.edges_cons] at h; exact h).1
    rw [hc₁_eq, Walk.edges_cons, List.mem_cons] at he₁
    rcases he₁ with heq | heq₁
    · have hv : v = a := (Sym2.eq_iff.mp heq).elim (·.2) (fun h ↦ (h₁.ne h.1).elim)
      subst hv; exact ⟨h₁, q₁, hq₁_path, hs_not, hc₁_eq ▸ hc₁, hc₁_eq ▸ hsub₁⟩
    · have hq₁_rev_path : q₁.reverse.IsPath := hq₁_path.reverse
      cases hq₁_rev_eq : q₁.reverse with
      | nil =>
        have hnil : q₁ = .nil := by simpa using congrArg Walk.reverse hq₁_rev_eq
        rw [hnil] at heq₁; simp at heq₁
      | @cons _ b _ h₂ q₂ =>
        have hu_not : u ∉ q₂.support := (List.nodup_cons.mp <| by
          have h := (hq₁_rev_eq ▸ hq₁_rev_path).support_nodup; rw [Walk.support_cons] at h
          exact h).1
        have heq₁_rev : s(u, v) ∈ (Walk.cons h₂ q₂).edges := by
          rw [← hq₁_rev_eq, Walk.edges_reverse, List.mem_reverse]; exact heq₁
        rcases List.mem_cons.mp (Walk.edges_cons _ _ ▸ heq₁_rev) with heq | heq₂
        · have hv : v = b := (Sym2.eq_iff.mp heq).elim (·.2) (fun h ↦ (h₂.ne h.1).elim)
          subst hv; let c₂ := c₁.reverse; have hc₂ : c₂.IsCycle := hc₁.reverse
          have hsub₂ : c₂.toSubgraph = c.toSubgraph := by rw [← hsub₁]; simp [c₂]
          have hc₂_eq : c₂ = Walk.cons h₂ (q₂.concat h₁.symm) := by
            dsimp only [c₂]
            rw [hc₁_eq, Walk.reverse_cons, ← Walk.concat_eq_append, hq₁_rev_eq, Walk.concat_cons]
          have htail : (q₂.concat h₁.symm).IsPath := (Walk.isPath_def _).mpr <| by
            have h := hc₂.support_nodup; rw [hc₂_eq, Walk.support_cons, List.tail_cons] at h
            exact h
          have hnot_q : s(u, v) ∉ (q₂.concat h₁.symm).edges := (List.nodup_cons.mp <| by
            have h := hc₂.isTrail.edges_nodup; rw [hc₂_eq, Walk.edges_cons] at h; exact h).1
          exact ⟨h₂, q₂.concat h₁.symm, htail, hnot_q, hc₂_eq ▸ hc₂, hc₂_eq ▸ hsub₂⟩
        · exact (hu_not (Walk.fst_mem_support_of_mem_edges q₂ heq₂)).elim

private lemma exists_coTree_adj_of_isCycle {G T : SimpleGraph V} (hT : T.IsTree) {w : V}
    {c : G.Walk w w} (hc : c.IsCycle) :
    ∃ a b : V, (G.coTree T).Adj a b ∧ s(a, b) ∈ c.edges := by
  by_contra! hno
  have hle : ∀ e ∈ c.edges, e ∈ T.edgeSet := fun e he ↦ by
    induction e using Sym2.ind with
    | _ x y => by_contra hnt; exact hno x y ⟨c.adj_of_mem_edges he, hnt⟩ he
  exact hT.isAcyclic (c.transfer T hle) (hc.transfer hle)

private lemma fundamentalCycle_toSubgraph_symm {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {u v : V} (huv : (G.coTree T).Adj u v) :
    (fundamentalCycle hTG hT huv.symm).toSubgraph = (fundamentalCycle hTG hT huv).toSubgraph := by
  classical
  apply Subgraph.ext
  · ext x
    simp only [Walk.mem_verts_toSubgraph, fundamentalCycle_def, Walk.support_cons,
      List.mem_cons, Walk.mapLe, Walk.support_map, List.mem_map, Hom.ofLE_apply, exists_eq_right]
    have hsupp : (hT.uniquePath v u).support = (hT.uniquePath u v).support.reverse := by
      rw [← hT.uniquePath_reverse u v, Walk.support_reverse]
    exact ⟨fun h ↦ h.elim (fun hxv ↦ Or.inr (hxv ▸ (hT.uniquePath u v).start_mem_support))
        (fun hx ↦ Or.inr (by rw [hsupp, List.mem_reverse] at hx; exact hx)),
      fun h ↦ h.elim (fun hxu ↦ Or.inr (hxu ▸ (hT.uniquePath v u).start_mem_support))
        (fun hx ↦ Or.inr (by rw [hsupp, List.mem_reverse]; exact hx))⟩
  · ext a b
    rw [Walk.adj_toSubgraph_iff_mem_edges, Walk.adj_toSubgraph_iff_mem_edges,
      mem_fundamentalCycle_edges_iff, mem_fundamentalCycle_edges_iff,
      ← hT.uniquePath_reverse u v, Walk.edges_reverse, List.mem_reverse,
      Sym2.eq_swap (a := v) (b := u)]

private lemma cycle_toSubgraph_eq_fundamentalCycle_of_hasDisjointFundamentalPaths
    {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (hdisj : G.HasDisjointFundamentalPaths T hT) {w : V} {c : G.Walk w w} (hc : c.IsCycle) :
    ∃ (u v : V) (huv : (G.coTree T).Adj u v),
      s(u, v) ∈ c.edges ∧ c.toSubgraph = (fundamentalCycle hTG hT huv).toSubgraph := by
  obtain ⟨u, v, huv, hemem⟩ := exists_coTree_adj_of_isCycle hT hc
  obtain ⟨huvG, q, hq, hq_not, _, hc'_sub⟩ := exists_cons_of_mem_edges_isCycle hc hemem
  let P : T.Walk v u := hT.uniquePath v u
  have hP_edges : ∀ e ∈ P.edges, e ∈ q.edges := fun e heP ↦ by
    by_contra heq; let W : T.Walk v u := replaceCoTreeWithUniquePath hT q
    have hnotreach : ¬ (T.deleteEdges {e}).Reachable v u :=
      ((hT.uniquePath_isPath v u).mem_edges_iff_not_reachable_deleteEdges hT.isAcyclic).mp heP
    rcases mem_edges_replaceCoTreeWithUniquePath hT q
        (W.mem_edges_of_not_reachable_deleteEdges hnotreach) with hq' | ⟨a, b, hab, hm, heab⟩
    · exact heq hq'
    · exact hq_not (Sym2.eq_swap.trans (hdisj huv.symm hab heP heab) ▸ hm)
  have hPq : P.mapLe hTG = q := walk_eq_of_isPath_of_edges_subset hq
    ((hT.uniquePath_isPath v u).mapLe hTG) fun e he ↦
      hP_edges e (Walk.edges_mapLe_eq_edges hTG P ▸ he)
  refine ⟨u, v, huv, hemem, ?_⟩
  rw [← hc'_sub, show Walk.cons huvG q = fundamentalCycle hTG hT huv.symm by
    rw [fundamentalCycle_def, ← hPq]]
  exact fundamentalCycle_toSubgraph_symm hTG hT huv

/-- **Fundamental-Cycle Cactus Characterization**: for any finite graph `G` and any spanning tree
`T ≤ G` (`hT : T.IsTree`), `G` is a cactus iff the fundamental paths of distinct co-tree chords in
`T` are pairwise edge-disjoint. -/
theorem isCactus_iff_hasDisjointFundamentalPaths [Finite V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) :
    G.IsCactus ↔ G.HasDisjointFundamentalPaths T hT := by
  rw [isCactus_iff_hasUniqueEdgeCycles (hT.connected.mono hTG)]; constructor
  · intro huniq u₁ v₁ u₂ v₂ hc₁ hc₂ e he₁ he₂
    have hsub := huniq.toSubgraph_eq_of_mem_edges (fundamentalCycle_isCycle hTG hT hc₁)
      (fundamentalCycle_isCycle hTG hT hc₂)
      ((mem_fundamentalCycle_edges_iff hTG hT hc₁).mpr (Or.inr he₁))
      ((mem_fundamentalCycle_edges_iff hTG hT hc₂).mpr (Or.inr he₂))
    have hmem₂ : s(u₁, v₁) ∈ (fundamentalCycle hTG hT hc₂).edges :=
      Walk.adj_toSubgraph_iff_mem_edges.mp
        (hsub ▸ Walk.adj_toSubgraph_iff_mem_edges.mpr
          ((mem_fundamentalCycle_edges_iff hTG hT hc₁).mpr (Or.inl rfl)))
    exact ((mem_fundamentalCycle_edges_iff hTG hT hc₂).mp hmem₂).elim id
      (fun hTmem ↦
        (hc₁.2 (T.mem_edgeSet.mp ((hT.uniquePath u₂ v₂).edges_subset_edgeSet hTmem))).elim)
  · intro hdisj C₁ C₂ hC₁ hC₂ x y hxy₁ hxy₂
    obtain ⟨_, c₁, hc₁, rfl⟩ := hC₁.exists_isCycle; obtain ⟨_, c₂, hc₂, rfl⟩ := hC₂.exists_isCycle
    obtain ⟨u₁, v₁, hc₁', _, hsub₁⟩ :=
      cycle_toSubgraph_eq_fundamentalCycle_of_hasDisjointFundamentalPaths hTG hT hdisj hc₁
    obtain ⟨u₂, v₂, hc₂', _, hsub₂⟩ :=
      cycle_toSubgraph_eq_fundamentalCycle_of_hasDisjointFundamentalPaths hTG hT hdisj hc₂
    rw [hsub₁, hsub₂]
    have hxy₁' := Walk.adj_toSubgraph_iff_mem_edges.mp (hsub₁ ▸ hxy₁)
    have hxy₂' := Walk.adj_toSubgraph_iff_mem_edges.mp (hsub₂ ▸ hxy₂)
    have heq_chord : s(u₁, v₁) = s(u₂, v₂) := by
      rcases (mem_fundamentalCycle_edges_iff hTG hT hc₁').mp hxy₁' with h1 | h1 <;>
        rcases (mem_fundamentalCycle_edges_iff hTG hT hc₂').mp hxy₂' with h2 | h2
      · exact h1.symm.trans h2
      · exact (hc₁'.2 (T.mem_edgeSet.mp
          ((hT.uniquePath u₂ v₂).edges_subset_edgeSet (h1 ▸ h2)))).elim
      · exact (hc₂'.2 (T.mem_edgeSet.mp
          ((hT.uniquePath u₁ v₁).edges_subset_edgeSet (h2 ▸ h1)))).elim
      · exact hdisj hc₁' hc₂' h1 h2
    rcases Sym2.eq_iff.mp heq_chord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [rfl; exact fundamentalCycle_toSubgraph_symm hTG hT hc₂']

/-- **Fundamental-Cycle Disjointness Characterization**: relative to any spanning tree `T ≤ G`
of a finite simple graph `G`, `G` is a cactus iff the fundamental cycles of distinct co-tree chords
are pairwise edge-disjoint. -/
theorem isCactus_iff_disjoint_fundamentalCycles [Finite V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) :
    G.IsCactus ↔
      ∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (hc₁ : (G.coTree T).Adj u₁ v₁) (hc₂ : (G.coTree T).Adj u₂ v₂)
        ⦃e : Sym2 V⦄, e ∈ (fundamentalCycle hTG hT hc₁).edges →
          e ∈ (fundamentalCycle hTG hT hc₂).edges → s(u₁, v₁) = s(u₂, v₂) := by
  rw [isCactus_iff_hasDisjointFundamentalPaths hTG hT]; constructor
  · intro hdisj u₁ v₁ u₂ v₂ hc₁ hc₂ e he₁ he₂
    rcases (mem_fundamentalCycle_edges_iff hTG hT hc₁).mp he₁ with h1 | h1 <;>
      rcases (mem_fundamentalCycle_edges_iff hTG hT hc₂).mp he₂ with h2 | h2
    · exact h1.symm.trans h2
    · exact (hc₁.2 (T.mem_edgeSet.mp ((hT.uniquePath u₂ v₂).edges_subset_edgeSet (h1 ▸ h2)))).elim
    · exact (hc₂.2 (T.mem_edgeSet.mp ((hT.uniquePath u₁ v₁).edges_subset_edgeSet (h2 ▸ h1)))).elim
    · exact hdisj hc₁ hc₂ h1 h2
  · intro hdisj u₁ v₁ u₂ v₂ hc₁ hc₂ e he₁ he₂
    exact hdisj hc₁ hc₂ ((mem_fundamentalCycle_edges_iff hTG hT hc₁).mpr (Or.inr he₁))
      ((mem_fundamentalCycle_edges_iff hTG hT hc₂).mpr (Or.inr he₂))

/-- Every finite cactus graph satisfies `2 * |E(G)| ≤ 3 * (|V| - 1)`. -/
theorem IsCactus.two_mul_card_edgeFinset_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.IsCactus) :
    2 * G.edgeFinset.card ≤ 3 * (Fintype.card V - 1) := by
  classical
  obtain ⟨T, hTG, hT⟩ := hG.1.exists_spanning_tree
  have hdisj := (isCactus_iff_hasDisjointFundamentalPaths hTG hT).mp hG
  let _ : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  let _ : Fintype (G.coTree T).edgeSet := Fintype.ofFinite (G.coTree T).edgeSet
  let F : Sym2 V → Finset (Sym2 V) := fun e ↦ (hT.uniquePath e.out.1 e.out.2).edges.toFinset
  have hadj_of_mem : ∀ {e : Sym2 V}, e ∈ (G.coTree T).edgeFinset →
      (G.coTree T).Adj e.out.1 e.out.2 := fun he ↦ by
    rw [← mem_edgeSet, Sym2.mk_fst_out_snd_out]; exact mem_edgeFinset.mp he
  have hF_sub : ∀ e ∈ (G.coTree T).edgeFinset, F e ⊆ T.edgeFinset := fun e _ x hx ↦
    mem_edgeFinset.mpr
      ((hT.uniquePath e.out.1 e.out.2).edges_subset_edgeSet (List.mem_toFinset.mp hx))
  have hF_two : ∀ e ∈ (G.coTree T).edgeFinset, 2 ≤ (F e).card := fun e he ↦ by
    have hadj := hadj_of_mem he
    have hcard : (F e).card = (hT.uniquePath e.out.1 e.out.2).length := by
      dsimp only [F]
      rw [List.toFinset_card_of_nodup (hT.uniquePath_isPath _ _).isTrail.edges_nodup,
        Walk.length_edges]
    rw [hcard]
    have := (hT.uniquePath e.out.1 e.out.2).not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hadj.ne)
    by_contra! hlt
    exact hadj.2 ((hT.uniquePath e.out.1 e.out.2).adj_of_length_eq_one (by omega))
  have hF_disj : ((G.coTree T).edgeFinset : Set (Sym2 V)).PairwiseDisjoint F := by
    intro e₁ he₁ e₂ he₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rw [List.mem_toFinset] at hx₁ hx₂
    have heq := hdisj (hadj_of_mem he₁) (hadj_of_mem he₂) hx₁ hx₂
    rw [Sym2.mk_fst_out_snd_out, Sym2.mk_fst_out_snd_out] at heq; exact hne heq
  have hsum : 2 * (G.coTree T).edgeFinset.card ≤ T.edgeFinset.card :=
    calc 2 * (G.coTree T).edgeFinset.card
      _ = ∑ _e ∈ (G.coTree T).edgeFinset, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ (G.coTree T).edgeFinset, (F e).card := Finset.sum_le_sum hF_two
      _ = ((G.coTree T).edgeFinset.biUnion F).card := (Finset.card_biUnion hF_disj).symm
      _ ≤ T.edgeFinset.card := Finset.card_le_card (Finset.biUnion_subset.mpr hF_sub)
  have hsplit := card_edgeFinset_add_card_edgeFinset_coTree hTG; have htree := hT.card_edgeFinset
  omega

/-- Every finite cactus graph satisfies `|E(G)| ≤ ⌊3(|V| - 1)/2⌋`. -/
theorem IsCactus.card_edgeFinset_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.IsCactus) :
    G.edgeFinset.card ≤ 3 * (Fintype.card V - 1) / 2 := by
  have h := hG.two_mul_card_edgeFinset_le; omega

end FundamentalCycles

end SimpleGraph
