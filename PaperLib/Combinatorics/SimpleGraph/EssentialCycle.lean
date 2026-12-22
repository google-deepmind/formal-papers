/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Fragment

import Mathlib.Tactic.FinCases

/-!
# Essential Edges and Mader's Essential Cycle Lemma

An edge `e` of a `k`-vertex-connected simple graph `G` is **`k`-essential** if removing `e`
destroys `k`-vertex-connectivity (`¬ (G.deleteEdges {e}).IsVertexConnected k`). This module
establishes the basic API for `SimpleGraph.IsEssentialEdge`, proves that every vertex of a
`k`-vertex-connected graph has at least `k` neighbors, shows that no edge on a cycle is
`1`-essential in a `1`-vertex-connected graph, and proves **Mader's Essential Cycle Lemma**
(Mader 1972): every cycle consisting entirely of `k`-essential edges in a finite
`k`-vertex-connected simple graph (`k ≥ 1`) contains at least one vertex of degree `k`.

## Main declarations

* `SimpleGraph.IsEssentialEdge`, `SimpleGraph.isEssentialEdge_def`,
  `SimpleGraph.IsEssentialEdge.mem_edgeSet`,
  `SimpleGraph.IsEssentialEdge.not_isVertexConnected`,
  `SimpleGraph.Iso.isEssentialEdge_iff`.
* `SimpleGraph.IsVertexConnected.le_encard_neighborSet`,
  `SimpleGraph.IsVertexConnected.not_isEssentialEdge_one_of_mem_edges`.
* `SimpleGraph.exists_encard_neighborSet_eq_of_isCycle_of_isEssentialEdge`,
  `SimpleGraph.exists_degree_eq_of_isCycle_of_isEssentialEdge` (Mader's Essential Cycle Lemma).
* Witnesses: `SimpleGraph.isEssentialEdge_top_fin_four`,
  `SimpleGraph.not_isEssentialEdge_top_fin_four`,
  `SimpleGraph.isEssentialEdge_cycleGraph_four`,
  `SimpleGraph.not_isEssentialEdge_cycleGraph_four_one`.
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {k : ℕ∞}

/-! ### 1. Essential Edges and Basic Properties -/

/-- An edge `e` of `G` is **`k`-essential** if `e ∈ G.edgeSet` and deleting `e` from `G` yields a
graph that is not `k`-vertex-connected. -/
def IsEssentialEdge {V : Type*} (G : SimpleGraph V) (k : ℕ∞) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ¬ (G.deleteEdges {e}).IsVertexConnected k

/-- Definitional characterization of `SimpleGraph.IsEssentialEdge`. -/
theorem isEssentialEdge_def (G : SimpleGraph V) (k : ℕ∞) (e : Sym2 V) :
    G.IsEssentialEdge k e ↔ e ∈ G.edgeSet ∧ ¬ (G.deleteEdges {e}).IsVertexConnected k :=
  Iff.rfl

/-- A `k`-essential edge of `G` belongs to `G.edgeSet`. -/
theorem IsEssentialEdge.mem_edgeSet {e : Sym2 V} (h : G.IsEssentialEdge k e) : e ∈ G.edgeSet :=
  h.1

/-- Deleting a `k`-essential edge from `G` destroys `k`-vertex-connectivity. -/
theorem IsEssentialEdge.not_isVertexConnected {e : Sym2 V} (h : G.IsEssentialEdge k e) :
    ¬ (G.deleteEdges {e}).IsVertexConnected k :=
  h.2

private def deleteEdgesSingletonIso {H : SimpleGraph W} (φ : G ≃g H) (e : Sym2 V) :
    G.deleteEdges {e} ≃g H.deleteEdges {e.map φ} where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [RelIso.coe_fn_toEquiv, deleteEdges_adj, Set.mem_singleton_iff, φ.map_adj_iff]
    rw [← Sym2.map_mk, (Sym2.map.injective φ.injective).eq_iff]

namespace Iso

/-- Essential edges are invariant under graph isomorphisms. -/
theorem isEssentialEdge_iff {H : SimpleGraph W} (φ : G ≃g H) (k : ℕ∞) (e : Sym2 V) :
    H.IsEssentialEdge k (e.map φ) ↔ G.IsEssentialEdge k e := by
  rw [isEssentialEdge_def, isEssentialEdge_def, φ.map_mem_edgeSet_iff,
    (deleteEdgesSingletonIso φ e).isVertexConnected_iff]

end Iso

/-- Every vertex of a `k`-vertex-connected simple graph has at least `k` neighbors. -/
theorem IsVertexConnected.le_encard_neighborSet (h : G.IsVertexConnected k) (v : V) :
    k ≤ (G.neighborSet v).encard := by
  refine h.le_encard_of_isVertexCut ?_
  rw [isVertexCut_iff_not_preconnected_or_subsingleton]
  by_cases hsub : Subsingleton ↑((G.neighborSet v)ᶜ : Set V)
  · exact Or.inr hsub
  · refine Or.inl fun hpre ↦ hsub ?_
    refine ⟨fun a b ↦ ?_⟩
    have hnot : ∀ x : ↑((G.neighborSet v)ᶜ : Set V),
        (G.induce (G.neighborSet v)ᶜ).Reachable ⟨v, G.loopless.irrefl v⟩ x →
        x.val = v := by
      intro x ⟨p⟩
      suffices ∀ {a b : ↑((G.neighborSet v)ᶜ : Set V)},
          (G.induce (G.neighborSet v)ᶜ).Walk a b → a.val = v → b.val = v from
        this p rfl
      intro a b q
      cases q with
      | nil => exact id
      | @cons _ y _ hay _ =>
        intro ha
        have hadj : G.Adj a.val y.val := hay
        rw [ha] at hadj
        exact absurd hadj y.property
    have hav : a.val = v := hnot a (hpre ⟨v, G.loopless.irrefl v⟩ a)
    have hbv : b.val = v := hnot b (hpre ⟨v, G.loopless.irrefl v⟩ b)
    exact Subtype.ext (hav.trans hbv.symm)

/-- In a `1`-vertex-connected graph, no edge belonging to a cycle is `1`-essential. -/
theorem IsVertexConnected.not_isEssentialEdge_one_of_mem_edges (hG : G.IsVertexConnected 1)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) {e : Sym2 V} (he : e ∈ c.edges) :
    ¬ G.IsEssentialEdge 1 e := by
  intro hess
  obtain ⟨hGc, _⟩ := isVertexConnected_one.1 hG
  have hnot : ¬ G.IsBridge e := fun hb ↦ hb.notMem_edges_of_isCycle hc he
  have hconn := hGc.preconnected.connected_deleteEdges_of_not_isBridge hnot
  exact hess.not_isVertexConnected (isVertexConnected_one.2 ⟨hconn, ‹_›⟩)

/-! ### 2. Semifragment Analysis and Mader's Essential Cycle Lemma -/

private lemma mem_and_compl_of_isSemifragment_deleteEdges
    (hG : G.IsVertexConnected k) {x y : V} {T F : Set V}
    (hTF : (G.deleteEdges {s(x, y)}).IsSemifragment T F) (hT : T.encard < k) :
    (x ∈ F ∧ y ∈ (T ∪ F)ᶜ) ∨ (y ∈ F ∧ x ∈ (T ∪ F)ᶜ) := by
  by_contra hnot
  have hext : G.externalNeighborSet F ⊆ T := by
    rintro v ⟨hvF, u, huF, hadj⟩
    by_cases he : s(u, v) = s(x, y)
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hvB : v ∉ (T ∪ F)ᶜ := fun hvB ↦ hnot (Or.inl ⟨huF, hvB⟩)
        rw [Set.notMem_compl_iff] at hvB
        exact hvB.resolve_right hvF
      · have hvB : v ∉ (T ∪ F)ᶜ := fun hvB ↦ hnot (Or.inr ⟨huF, hvB⟩)
        rw [Set.notMem_compl_iff] at hvB
        exact hvB.resolve_right hvF
    · exact hTF.2.2.2 ⟨hvF, u, huF, deleteEdges_adj.2 ⟨hadj, he⟩⟩
  have hsemi : G.IsSemifragment T F := ⟨hTF.1, hTF.2.1, hTF.2.2.1, hext⟩
  exact hT.not_ge (hsemi.le_encard_of_isVertexConnected hG)

private lemma exists_isSemifragment_deleteEdges_of_isEssentialEdge
    (hG : G.IsVertexConnected k) {x y : V} (he : G.IsEssentialEdge k s(x, y)) :
    ∃ T F : Set V, (G.deleteEdges {s(x, y)}).IsSemifragment T F ∧
      T.encard < k ∧ x ∈ F ∧ y ∈ (T ∪ F)ᶜ := by
  have hnot := he.not_isVertexConnected
  rw [isVertexConnected_iff] at hnot
  push Not at hnot
  obtain ⟨T, hT, hnp⟩ := hnot hG.add_one_le_card
  obtain ⟨F₀, hF₀⟩ := exists_isSemifragment_of_not_preconnected hnp
  rcases mem_and_compl_of_isSemifragment_deleteEdges hG hF₀ hT with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact ⟨T, F₀, hF₀, hT, hx, hy⟩
  · refine ⟨T, (T ∪ F₀)ᶜ, hF₀.compl, hT, hx, ?_⟩
    intro hmem
    rcases hmem with hyT | hyB
    · exact Set.disjoint_left.1 hF₀.1 hy hyT
    · exact hyB (Or.inr hy)

private lemma ncard_eq_sub_one_of_isSemifragment_deleteEdges {k : ℕ} (hk : 1 ≤ k)
    (hG : G.IsVertexConnected k) {x y : V} {T F : Set V}
    (hTF : (G.deleteEdges {s(x, y)}).IsSemifragment T F) (hT : T.encard < k)
    (hxF : x ∈ F) (hyB : y ∈ (T ∪ F)ᶜ) :
    T.ncard = k - 1 := by
  have hTfin : T.Finite := Set.encard_lt_top_iff.1 (hT.trans (ENat.natCast_lt_top k))
  have hTlt : T.ncard < k := by
    rw [← hTfin.cast_ncard_eq] at hT
    exact_mod_cast hT
  by_contra hne
  have hTlt1 : T.ncard + 1 < k := by omega
  by_cases hFx : (F \ {x}).Nonempty
  · have hdisj : Disjoint (F \ {x}) (insert x T) := by
      refine Set.disjoint_left.2 fun v hv hvT ↦ ?_
      rcases hvT with rfl | hvT
      · exact hv.2 rfl
      · exact Set.disjoint_left.1 hTF.1 hv.1 hvT
    have hcomp : (insert x T ∪ (F \ {x}))ᶜ.Nonempty := by
      refine ⟨y, fun hy ↦ hyB ?_⟩
      rcases hy with (rfl | hyT) | hyF
      · exact absurd hxF (fun hx ↦ hyB (Or.inr hx))
      · exact Or.inl hyT
      · exact Or.inr hyF.1
    have hext : G.externalNeighborSet (F \ {x}) ⊆ insert x T := by
      rintro v ⟨hvFx, u, huFx, hadj⟩
      by_cases hvx : v = x
      · exact hvx ▸ Set.mem_insert x T
      · have hvF : v ∉ F := fun hvF ↦ hvFx ⟨hvF, hvx⟩
        have hne_edge : s(u, v) ≠ s(x, y) := by
          intro heq
          have hmem : x ∈ s(u, v) := heq ▸ Sym2.mem_mk_left x y
          rw [Sym2.mem_iff] at hmem
          exact hmem.elim (fun h ↦ huFx.2 h.symm) (fun h ↦ hvx h.symm)
        exact Or.inr (hTF.2.2.2 ⟨hvF, u, huFx.1, deleteEdges_adj.2 ⟨hadj, hne_edge⟩⟩)
    have hsemi : G.IsSemifragment (insert x T) (F \ {x}) := ⟨hdisj, hFx, hcomp, hext⟩
    have hle := hsemi.le_encard_of_isVertexConnected hG
    have hcard : (insert x T).encard ≤ ((T.ncard + 1 : ℕ) : ℕ∞) := by
      calc (insert x T).encard ≤ T.encard + 1 := Set.encard_insert_le _ _
        _ = (T.ncard + 1 : ℕ) := by rw [← hTfin.cast_ncard_eq]; push_cast; rfl
    exact ((Nat.cast_lt.2 hTlt1).trans_le' hcard).not_ge hle
  · rw [Set.not_nonempty_iff_eq_empty] at hFx
    have hsub : G.neighborSet x ⊆ insert y T := by
      intro v hv
      by_cases hvy : v = y
      · exact hvy ▸ Set.mem_insert y T
      · have hvF : v ∉ F := by
          intro hvF
          have hvx : v ≠ x := hv.ne'
          have hmem : v ∈ F \ {x} := ⟨hvF, hvx⟩
          rw [hFx] at hmem
          exact hmem
        have hne_edge : s(x, v) ≠ s(x, y) := by
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨_, hvx⟩
          · exact hvy rfl
          · exact hv.ne' hvx
        exact Or.inr (hTF.2.2.2 ⟨hvF, x, hxF, deleteEdges_adj.2 ⟨hv, hne_edge⟩⟩)
    have hdeg := hG.le_encard_neighborSet x
    have hcard : (insert y T).encard ≤ ((T.ncard + 1 : ℕ) : ℕ∞) := by
      calc (insert y T).encard ≤ T.encard + 1 := Set.encard_insert_le _ _
        _ = (T.ncard + 1 : ℕ) := by rw [← hTfin.cast_ncard_eq]; push_cast; rfl
    have hle : (k : ℕ∞) ≤ (T.ncard + 1 : ℕ) :=
      hdeg.trans ((Set.encard_le_encard hsub).trans hcard)
    exact (Nat.cast_lt.2 hTlt1).not_ge hle

private lemma exists_other_mem_edges_of_isCycle {u x y : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hxy : s(x, y) ∈ c.edges) :
    ∃ z : V, z ≠ y ∧ s(x, z) ∈ c.edges := by
  classical
  have hx : x ∈ c.support := c.fst_mem_support_of_mem_edges hxy
  let c' := c.rotate x hx
  have hc' : c'.IsCycle := hc.rotate hx
  have hmem_edges : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges :=
    fun e ↦ (c.rotate_edges x hx).mem_iff
  have hadj_mem : ∀ w, c'.toSubgraph.Adj x w → s(x, w) ∈ c'.edges :=
    fun w hw ↦ (Walk.mem_edges_toSubgraph c').1 hw
  have hy_mem : y ∈ c'.toSubgraph.neighborSet x :=
    (Walk.mem_edges_toSubgraph c').2 ((hmem_edges _).2 hxy)
  rw [hc'.neighborSet_toSubgraph_endpoint] at hy_mem
  rcases hy_mem with rfl | rfl
  · refine ⟨c'.penultimate, hc'.snd_ne_penultimate.symm, (hmem_edges _).1 (hadj_mem _ ?_)⟩
    have : c'.penultimate ∈ c'.toSubgraph.neighborSet x := by
      rw [hc'.neighborSet_toSubgraph_endpoint]
      simp
    exact this
  · refine ⟨c'.snd, hc'.snd_ne_penultimate, (hmem_edges _).1 (hadj_mem _ ?_)⟩
    exact c'.toSubgraph_adj_snd hc'.not_nil

private lemma ncard_three_union_partition [Finite V] {A T B A' T' B' : Set V}
    (hAT : Disjoint A T) (hB : B = (T ∪ A)ᶜ)
    (hAT' : Disjoint A' T') (hB' : B' = (T' ∪ A')ᶜ) :
    ((T ∩ A') ∪ (T ∩ T') ∪ (A ∩ T')).ncard +
      ((T ∩ B') ∪ (T ∩ T') ∪ (B ∩ T')).ncard = T.ncard + T'.ncard := by
  have h1 : Disjoint (T ∩ A') (T ∩ T') :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ Set.disjoint_left.1 hAT' h1.2 h2.2
  have h2 : Disjoint ((T ∩ A') ∪ (T ∩ T')) (A ∩ T') :=
    Set.disjoint_left.2 fun _ h1 h2 ↦
      h1.elim (fun h ↦ Set.disjoint_left.1 hAT h2.1 h.1)
        (fun h ↦ Set.disjoint_left.1 hAT h2.1 h.1)
  have h3 : Disjoint (T ∩ B') (T ∩ T') :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ (hB' ▸ h1.2) (Or.inl h2.2)
  have h4 : Disjoint ((T ∩ B') ∪ (T ∩ T')) (B ∩ T') :=
    Set.disjoint_left.2 fun _ h1 h2 ↦
      h1.elim (fun h ↦ (hB ▸ h2.1) (Or.inl h.1))
        (fun h ↦ (hB ▸ h2.1) (Or.inl h.1))
  have hT_part : T.ncard = (T ∩ A').ncard + (T ∩ T').ncard + (T ∩ B').ncard := by
    have hTA : Disjoint (T ∩ A') (T ∩ T') := h1
    have hTB : Disjoint ((T ∩ A') ∪ (T ∩ T')) (T ∩ B') :=
      Set.disjoint_left.2 fun _ h1 h2 ↦
        (hB' ▸ h2.2) (h1.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2))
    have hunion : (T ∩ A') ∪ (T ∩ T') ∪ (T ∩ B') = T := by
      ext v
      by_cases hvT : v ∈ T <;> by_cases hvA' : v ∈ A' <;> by_cases hvT' : v ∈ T'
      · exact absurd hvT' (Set.disjoint_left.1 hAT' hvA')
      · simp [hvT, hvA', hvT', hB']
      · simp [hvT, hvA', hvT', hB']
      · simp [hvT, hvA', hvT', hB']
      all_goals simp [hvT]
    have hcard : T.ncard = ((T ∩ A') ∪ (T ∩ T') ∪ (T ∩ B')).ncard :=
      congrArg Set.ncard hunion.symm
    rw [hcard, Set.ncard_union_eq hTB, Set.ncard_union_eq hTA]
  have hT'_part : T'.ncard = (A ∩ T').ncard + (T ∩ T').ncard + (B ∩ T').ncard := by
    have hAT'_d : Disjoint (A ∩ T') (T ∩ T') :=
      Set.disjoint_left.2 fun _ h1 h2 ↦ Set.disjoint_left.1 hAT h1.1 h2.1
    have hBT'_d : Disjoint ((A ∩ T') ∪ (T ∩ T')) (B ∩ T') :=
      Set.disjoint_left.2 fun _ h1 h2 ↦
        (hB ▸ h2.1) (h1.elim (fun h ↦ Or.inr h.1) (fun h ↦ Or.inl h.1))
    have hunion : (A ∩ T') ∪ (T ∩ T') ∪ (B ∩ T') = T' := by
      ext v
      by_cases hvT' : v ∈ T' <;> by_cases hvA : v ∈ A <;> by_cases hvT : v ∈ T
      · exact absurd hvT (Set.disjoint_left.1 hAT hvA)
      · simp [hvT', hvA, hvT, hB]
      · simp [hvT', hvA, hvT, hB]
      · simp [hvT', hvA, hvT, hB]
      all_goals simp [hvT']
    have hcard : T'.ncard = ((A ∩ T') ∪ (T ∩ T') ∪ (B ∩ T')).ncard :=
      congrArg Set.ncard hunion.symm
    rw [hcard, Set.ncard_union_eq hBT'_d, Set.ncard_union_eq hAT'_d]
  rw [Set.ncard_union_eq h2, Set.ncard_union_eq h1, Set.ncard_union_eq h4,
    Set.ncard_union_eq h3, hT_part, hT'_part]
  omega

private lemma exists_encard_neighborSet_eq_two_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hG : G.IsVertexConnected k) {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hce : ∀ e ∈ c.edges, G.IsEssentialEdge k e) :
    ∃ v ∈ c.support, (G.neighborSet v).encard = k := by
  by_contra! hne
  have hdeg_gt : ∀ v ∈ c.support, (k : ℕ∞) < (G.neighborSet v).encard := fun v hv ↦
    lt_of_le_of_ne (hG.le_encard_neighborSet v) (hne v hv).symm
  let IsCand (x y : V) (T F : Set V) : Prop :=
    s(x, y) ∈ c.edges ∧ (G.deleteEdges {s(x, y)}).IsSemifragment T F ∧
      T.ncard = k - 1 ∧ x ∈ F ∧ y ∈ (T ∪ F)ᶜ
  have hex : ∃ x y T F, IsCand x y T F := by
    have hcons : c.edges ≠ [] := by
      cases c with
      | nil => exact absurd hc Walk.not_isCycle_nil
      | cons _ _ => simp
    obtain ⟨e, he_mem⟩ := List.exists_mem_of_ne_nil c.edges hcons
    induction e using Sym2.ind with | _ a b =>
    obtain ⟨T, F, hTF, hT, ha, hb⟩ :=
      exists_isSemifragment_deleteEdges_of_isEssentialEdge hG (hce s(a, b) he_mem)
    exact ⟨a, b, T, F, he_mem, hTF,
      ncard_eq_sub_one_of_isSemifragment_deleteEdges (by omega) hG hTF hT ha hb, ha, hb⟩
  -- Minimize `F.ncard` among all candidate quadruples `(x, y, T, F)`.
  have hmin_ex : ∃ n : ℕ, (∃ x y T F, IsCand x y T F ∧ F.ncard = n) ∧
      ∀ m < n, ¬ ∃ x y T F, IsCand x y T F ∧ F.ncard = m := by
    obtain ⟨x₀, y₀, T₀, F₀, hcand₀⟩ := hex
    let P : ℕ → Prop := fun n ↦ ∃ x y T F, IsCand x y T F ∧ F.ncard = n
    classical
    have hP : ∃ n, P n := ⟨F₀.ncard, x₀, y₀, T₀, F₀, hcand₀, rfl⟩
    exact ⟨Nat.find hP, Nat.find_spec hP, fun m hm ↦ Nat.find_min hP hm⟩
  obtain ⟨n_min, ⟨x, y, T, F, ⟨hxy_mem, hTF, hT_card, hxF, hyB⟩, rfl⟩, hmin⟩ := hmin_ex
  have hmin' : ∀ x₁ y₁ T₁ F₁, IsCand x₁ y₁ T₁ F₁ → F.ncard ≤ F₁.ncard := by
    intro x₁ y₁ T₁ F₁ hc₁
    by_contra! hlt
    exact hmin F₁.ncard hlt ⟨x₁, y₁, T₁, F₁, hc₁, rfl⟩
  let B : Set V := (T ∪ F)ᶜ
  have hx_supp : x ∈ c.support := c.fst_mem_support_of_mem_edges hxy_mem
  have hadj_xy : G.Adj x y := G.mem_edgeSet.1 (c.edges_subset_edgeSet hxy_mem)
  -- Rule out `F = {x}` using `d_G(x) ≥ k + 1`.
  have hF_two : 2 ≤ F.ncard := by
    by_contra! hFlt
    have hF_pos : 1 ≤ F.ncard := (Set.ncard_pos (Set.toFinite F)).2 ⟨x, hxF⟩
    have hF_one : F.ncard = 1 := by omega
    have hF_eq : F = {x} := by
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hF_one
      have hxa : x = a := by simpa [ha] using hxF
      rw [ha, hxa]
    have hsub : G.neighborSet x ⊆ insert y T := by
      intro v hv
      by_cases hvy : v = y
      · exact hvy ▸ Set.mem_insert y T
      · have hvF : v ∉ F := by rw [hF_eq, Set.mem_singleton_iff]; exact hv.ne'
        have hne_e : s(x, v) ≠ s(x, y) := by
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨_, hvx⟩
          · exact hvy rfl
          · exact hv.ne' hvx
        exact Or.inr (hTF.2.2.2 ⟨hvF, x, hxF, deleteEdges_adj.2 ⟨hv, hne_e⟩⟩)
    have hcard : (G.neighborSet x).encard ≤ (k : ℕ∞) := by
      have h1 : (insert y T).encard ≤ ((T.ncard + 1 : ℕ) : ℕ∞) := by
        grw [Set.encard_insert_le, ← Set.coe_ncard_eq_encard]
        norm_cast
      have h2 : T.ncard + 1 = k := by omega
      rw [h2] at h1
      exact (Set.encard_le_encard hsub).trans h1
    exact (hdeg_gt x hx_supp).not_ge hcard
  -- Choose the second cycle edge `s(x, z)` incident to `x`.
  obtain ⟨z, hzy, hxz_mem⟩ := exists_other_mem_edges_of_isCycle hc hxy_mem
  have hadj_xz : G.Adj x z := G.mem_edgeSet.1 (c.edges_subset_edgeSet hxz_mem)
  obtain ⟨T', F', hT'F', hT'_lt, hxF', hzB'⟩ :=
    exists_isSemifragment_deleteEdges_of_isEssentialEdge hG (hce s(x, z) hxz_mem)
  have hT'_card : T'.ncard = k - 1 :=
    ncard_eq_sub_one_of_isSemifragment_deleteEdges (by omega) hG hT'F' hT'_lt hxF' hzB'
  let B' : Set V := (T' ∪ F')ᶜ
  have hy_not_B' : y ∉ B' := by
    have hne_e' : s(x, y) ≠ s(x, z) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hyz⟩ | ⟨_, hyx⟩
      · exact hzy hyz.symm
      · exact hadj_xy.ne hyx.symm
    have hadj' : (G.deleteEdges {s(x, z)}).Adj x y := deleteEdges_adj.2 ⟨hadj_xy, hne_e'⟩
    have hy_mem := hT'F'.mem_or_mem_of_adj hxF' hadj'
    intro hyB'
    exact hyB' (hy_mem.elim Or.inr Or.inl)
  have hz_not_B : z ∉ B := by
    have hne_e : s(x, z) ≠ s(x, y) := by
      intro heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hzy'⟩ | ⟨_, hzx⟩
      · exact hzy hzy'
      · exact hadj_xz.ne hzx.symm
    have hadj : (G.deleteEdges {s(x, y)}).Adj x z := deleteEdges_adj.2 ⟨hadj_xz, hne_e⟩
    have hz_mem := hTF.mem_or_mem_of_adj hxF hadj
    intro hzB
    exact hzB (hz_mem.elim Or.inr Or.inl)
  let S₁ : Set V := (T ∩ F') ∪ (T ∩ T') ∪ (F ∩ T')
  let S₄ : Set V := (T ∩ B') ∪ (T ∩ T') ∪ (B ∩ T')
  have hS_sum : S₁.ncard + S₄.ncard = (k - 1) + (k - 1) := by
    have hp : S₁.ncard + S₄.ncard = T.ncard + T'.ncard :=
      ncard_three_union_partition hTF.1 rfl hT'F'.1 rfl
    omega
  have hS₁_le : S₁.ncard ≤ k - 2 := by
    by_cases hBB' : (B ∩ B').Nonempty
    · have hdisj : Disjoint (B ∩ B') S₄ := by
        refine Set.disjoint_left.2 fun v ⟨hvB, hvB'⟩ hvS ↦ ?_
        rcases hvS with (⟨hvT, _⟩ | ⟨hvT, _⟩) | ⟨_, hvT'⟩
        · exact hvB (Or.inl hvT)
        · exact hvB (Or.inl hvT)
        · exact hvB' (Or.inl hvT')
      have hcomp : (S₄ ∪ (B ∩ B'))ᶜ.Nonempty := by
        refine ⟨x, fun hx ↦ ?_⟩
        rcases hx with ((⟨hxT, _⟩ | ⟨hxT, _⟩) | ⟨hxB, _⟩) | ⟨hxB, _⟩
        · exact Set.disjoint_left.1 hTF.1 hxF hxT
        · exact Set.disjoint_left.1 hTF.1 hxF hxT
        · exact hxB (Or.inr hxF)
        · exact hxB (Or.inr hxF)
      have hext : G.externalNeighborSet (B ∩ B') ⊆ S₄ := by
        rintro v ⟨hvBB', u, ⟨huB, huB'⟩, hadj⟩
        have hne_e : s(u, v) ≠ s(x, y) := by
          intro heq
          have hmem : u ∈ s(x, y) := heq ▸ Sym2.mem_mk_left u v
          rw [Sym2.mem_iff] at hmem
          rcases hmem with rfl | rfl
          · exact huB (Or.inr hxF)
          · exact hy_not_B' huB'
        have hne_e' : s(u, v) ≠ s(x, z) := by
          intro heq
          have hmem : u ∈ s(x, z) := heq ▸ Sym2.mem_mk_left u v
          rw [Sym2.mem_iff] at hmem
          rcases hmem with rfl | rfl
          · exact huB' (Or.inr hxF')
          · exact hz_not_B huB
        have hv1 : v ∈ B ∪ T :=
          hTF.compl.mem_or_mem_of_adj huB (deleteEdges_adj.2 ⟨hadj, hne_e⟩)
        have hv2 : v ∈ B' ∪ T' :=
          hT'F'.compl.mem_or_mem_of_adj huB' (deleteEdges_adj.2 ⟨hadj, hne_e'⟩)
        rcases hv1 with hvB | hvT <;> rcases hv2 with hvB' | hvT'
        · exact absurd ⟨hvB, hvB'⟩ hvBB'
        · exact Or.inr ⟨hvB, hvT'⟩
        · exact Or.inl (Or.inl ⟨hvT, hvB'⟩)
        · exact Or.inl (Or.inr ⟨hvT, hvT'⟩)
      have hsemi : G.IsSemifragment S₄ (B ∩ B') := ⟨hdisj, hBB', hcomp, hext⟩
      have hle := hsemi.le_encard_of_isVertexConnected hG
      rw [← Set.coe_ncard_eq_encard, Nat.cast_le] at hle
      omega
    · rw [Set.not_nonempty_iff_eq_empty] at hBB'
      have hx_in_F'' : x ∈ (T' ∪ B')ᶜ := by
        intro hx
        rcases hx with hxT' | hxB'
        · exact Set.disjoint_left.1 hT'F'.1 hxF' hxT'
        · exact hxB' (Or.inr hxF')
      have hmin_B' : F.ncard ≤ B'.ncard :=
        hmin' z x T' B'
          ⟨Sym2.eq_swap ▸ hxz_mem, Sym2.eq_swap ▸ hT'F'.compl, hT'_card, hzB', hx_in_F''⟩
      have h1 : Disjoint (F ∩ F') (F ∩ T') :=
        Set.disjoint_left.2 fun _ h1 h2 ↦ Set.disjoint_left.1 hT'F'.1 h1.2 h2.2
      have h2 : Disjoint ((F ∩ F') ∪ (F ∩ T')) (F ∩ B') :=
        Set.disjoint_left.2 fun _ h1 h2 ↦
          h2.2 (h1.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2))
      have hF_part : F.ncard = (F ∩ F').ncard + (F ∩ T').ncard + (F ∩ B').ncard := by
        have hunion : (F ∩ F') ∪ (F ∩ T') ∪ (F ∩ B') = F := by
          ext v
          by_cases hvF : v ∈ F <;> by_cases hvF' : v ∈ F' <;> by_cases hvT' : v ∈ T'
          · exact absurd hvT' (Set.disjoint_left.1 hT'F'.1 hvF')
          · simp [hvF, hvF', hvT', B']
          · simp [hvF, hvF', hvT', B']
          · simp [hvF, hvF', hvT', B']
          all_goals simp [hvF]
        have hcard : F.ncard = ((F ∩ F') ∪ (F ∩ T') ∪ (F ∩ B')).ncard :=
          congrArg Set.ncard hunion.symm
        rw [hcard, Set.ncard_union_eq h2, Set.ncard_union_eq h1]
      have hB'_part : B'.ncard = (F ∩ B').ncard + (T ∩ B').ncard := by
        have hdisj : Disjoint (F ∩ B') (T ∩ B') :=
          Set.disjoint_left.2 fun _ h1 h2 ↦ Set.disjoint_left.1 hTF.1 h1.1 h2.1
        have hunion : (F ∩ B') ∪ (T ∩ B') = B' := by
          ext v
          constructor
          · rintro (⟨_, hv⟩ | ⟨_, hv⟩) <;> exact hv
          · intro hvB'
            by_cases hvF : v ∈ F
            · exact Or.inl ⟨hvF, hvB'⟩
            · by_cases hvT : v ∈ T
              · exact Or.inr ⟨hvT, hvB'⟩
              · have hvB : v ∈ B := fun hmem ↦ hmem.elim hvT hvF
                have hmem : v ∈ B ∩ B' := ⟨hvB, hvB'⟩
                rw [hBB'] at hmem
                exact False.elim hmem
        have hcard : B'.ncard = ((F ∩ B') ∪ (T ∩ B')).ncard := congrArg Set.ncard hunion.symm
        rw [hcard, Set.ncard_union_eq hdisj]
      have hS₄_B' : S₄.ncard = (T ∩ B').ncard + (T ∩ T').ncard + (B ∩ T').ncard := by
        have h3 : Disjoint (T ∩ B') (T ∩ T') :=
          Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2 (Or.inl h2.2)
        have h4 : Disjoint ((T ∩ B') ∪ (T ∩ T')) (B ∩ T') :=
          Set.disjoint_left.2 fun _ h1 h2 ↦
            h1.elim (fun h ↦ h2.1 (Or.inl h.1)) (fun h ↦ h2.1 (Or.inl h.1))
        rw [Set.ncard_union_eq h4, Set.ncard_union_eq h3]
      have hT_part : T.ncard = (T ∩ F').ncard + (T ∩ T').ncard + (T ∩ B').ncard := by
        have ha : Disjoint (T ∩ F') (T ∩ T') :=
          Set.disjoint_left.2 fun _ h1 h2 ↦ Set.disjoint_left.1 hT'F'.1 h1.2 h2.2
        have hb : Disjoint ((T ∩ F') ∪ (T ∩ T')) (T ∩ B') :=
          Set.disjoint_left.2 fun _ h1 h2 ↦
            h2.2 (h1.elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2))
        have hunion : (T ∩ F') ∪ (T ∩ T') ∪ (T ∩ B') = T := by
          ext v
          by_cases hvT : v ∈ T <;> by_cases hvF' : v ∈ F' <;> by_cases hvT' : v ∈ T'
          · exact absurd hvT' (Set.disjoint_left.1 hT'F'.1 hvF')
          · simp [hvT, hvF', hvT', B']
          · simp [hvT, hvF', hvT', B']
          · simp [hvT, hvF', hvT', B']
          all_goals simp [hvT]
        have hcard : T.ncard = ((T ∩ F') ∪ (T ∩ T') ∪ (T ∩ B')).ncard :=
          congrArg Set.ncard hunion.symm
        rw [hcard, Set.ncard_union_eq hb, Set.ncard_union_eq ha]
      have hS₁_part : S₁.ncard = (T ∩ F').ncard + (T ∩ T').ncard + (F ∩ T').ncard := by
        have ha : Disjoint (T ∩ F') (T ∩ T') :=
          Set.disjoint_left.2 fun _ h1 h2 ↦ Set.disjoint_left.1 hT'F'.1 h1.2 h2.2
        have hb : Disjoint ((T ∩ F') ∪ (T ∩ T')) (F ∩ T') :=
          Set.disjoint_left.2 fun _ h1 h2 ↦
            h1.elim (fun h ↦ Set.disjoint_left.1 hTF.1 h2.1 h.1)
              (fun h ↦ Set.disjoint_left.1 hTF.1 h2.1 h.1)
        rw [Set.ncard_union_eq hb, Set.ncard_union_eq ha]
      have hFF'_pos : 1 ≤ (F ∩ F').ncard :=
        (Set.ncard_pos (Set.toFinite _)).2 ⟨x, hxF, hxF'⟩
      omega
  -- Split on whether `F ⊆ F'`.
  by_cases hsub : F ⊆ F'
  · have hS₁_sub_T : S₁ ⊆ T := by
      rintro v ((⟨hvT, _⟩ | ⟨hvT, _⟩) | ⟨hvF, hvT'⟩)
      · exact hvT
      · exact hvT
      · exact absurd hvT' (Set.disjoint_left.1 hT'F'.1 (hsub hvF))
    have hdisj : Disjoint (F \ {x}) (insert x S₁) := by
      refine Set.disjoint_left.2 fun v hv hvS ↦ ?_
      rcases hvS with rfl | hvS
      · exact hv.2 rfl
      · exact Set.disjoint_left.1 hTF.1 hv.1 (hS₁_sub_T hvS)
    have hFx_ne : (F \ {x}).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _), Set.ncard_sdiff_singleton_of_mem hxF]
      omega
    have hcomp : (insert x S₁ ∪ (F \ {x}))ᶜ.Nonempty := by
      refine ⟨y, fun hy ↦ hyB ?_⟩
      rcases hy with (rfl | hyS) | hyF
      · exact absurd hxF (fun hx ↦ hyB (Or.inr hx))
      · exact Or.inl (hS₁_sub_T hyS)
      · exact Or.inr hyF.1
    have hext : G.externalNeighborSet (F \ {x}) ⊆ insert x S₁ := by
      rintro v ⟨hvFx, u, huFx, hadj⟩
      by_cases hvx : v = x
      · exact hvx ▸ Set.mem_insert x S₁
      · have hvF : v ∉ F := fun hvF ↦ hvFx ⟨hvF, hvx⟩
        have hne_e : s(u, v) ≠ s(x, y) := by
          intro heq
          have hmem : x ∈ s(u, v) := heq ▸ Sym2.mem_mk_left x y
          rw [Sym2.mem_iff] at hmem
          exact hmem.elim (fun h ↦ huFx.2 h.symm) (fun h ↦ hvx h.symm)
        have hne_e' : s(u, v) ≠ s(x, z) := by
          intro heq
          have hmem : x ∈ s(u, v) := heq ▸ Sym2.mem_mk_left x z
          rw [Sym2.mem_iff] at hmem
          exact hmem.elim (fun h ↦ huFx.2 h.symm) (fun h ↦ hvx h.symm)
        have hvT : v ∈ T :=
          (hTF.mem_or_mem_of_adj huFx.1 (deleteEdges_adj.2 ⟨hadj, hne_e⟩)).resolve_left hvF
        have hv2 : v ∈ F' ∪ T' :=
          hT'F'.mem_or_mem_of_adj (hsub huFx.1) (deleteEdges_adj.2 ⟨hadj, hne_e'⟩)
        rcases hv2 with hvF' | hvT'
        · exact Or.inr (Or.inl (Or.inl ⟨hvT, hvF'⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨hvT, hvT'⟩))
    have hsemi : G.IsSemifragment (insert x S₁) (F \ {x}) := ⟨hdisj, hFx_ne, hcomp, hext⟩
    have hle := hsemi.le_encard_of_isVertexConnected hG
    have hcard : (insert x S₁).ncard ≤ S₁.ncard + 1 := Set.ncard_insert_le x S₁
    rw [← Set.coe_ncard_eq_encard, Nat.cast_le] at hle
    omega
  · have hdisj : Disjoint (F ∩ F') (insert y S₁) := by
      refine Set.disjoint_left.2 fun v ⟨hvF, hvF'⟩ hvS ↦ ?_
      rcases hvS with rfl | ((⟨hvT, _⟩ | ⟨hvT, _⟩) | ⟨_, hvT'⟩)
      · exact hyB (Or.inr hvF)
      · exact Set.disjoint_left.1 hTF.1 hvF hvT
      · exact Set.disjoint_left.1 hTF.1 hvF hvT
      · exact Set.disjoint_left.1 hT'F'.1 hvF' hvT'
    have hcomp : (insert y S₁ ∪ (F ∩ F'))ᶜ.Nonempty := by
      refine ⟨z, fun hz ↦ ?_⟩
      rcases hz with (hzy' | ((⟨_, hzF'⟩ | ⟨_, hzT'⟩) | ⟨_, hzT'⟩)) | ⟨_, hzF'⟩
      · exact hzy hzy'
      · exact hzB' (Or.inr hzF')
      · exact hzB' (Or.inl hzT')
      · exact hzB' (Or.inl hzT')
      · exact hzB' (Or.inr hzF')
    have hext : (G.deleteEdges {s(x, z)}).externalNeighborSet (F ∩ F') ⊆ insert y S₁ := by
      rintro v ⟨hvFF', u, ⟨huF, huF'⟩, hadj'⟩
      have hadj : G.Adj u v := (deleteEdges_adj.1 hadj').1
      have hv2 : v ∈ F' ∪ T' := hT'F'.mem_or_mem_of_adj huF' hadj'
      by_cases he : s(u, v) = s(x, y)
      · rw [Sym2.eq_iff] at he
        rcases he with ⟨_, hvy⟩ | ⟨_, hvx⟩
        · exact hvy ▸ Set.mem_insert y S₁
        · exact absurd (hvx ▸ ⟨hxF, hxF'⟩) hvFF'
      · have hv1 : v ∈ F ∪ T := hTF.mem_or_mem_of_adj huF (deleteEdges_adj.2 ⟨hadj, he⟩)
        rcases hv1 with hvF | hvT <;> rcases hv2 with hvF' | hvT'
        · exact absurd ⟨hvF, hvF'⟩ hvFF'
        · exact Or.inr (Or.inr ⟨hvF, hvT'⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨hvT, hvF'⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨hvT, hvT'⟩))
    have hsemi : (G.deleteEdges {s(x, z)}).IsSemifragment (insert y S₁) (F ∩ F') :=
      ⟨hdisj, ⟨x, hxF, hxF'⟩, hcomp, hext⟩
    have hle_ncard : (insert y S₁).ncard ≤ S₁.ncard + 1 := Set.ncard_insert_le y S₁
    have hlt_encard : (insert y S₁).encard < k := by
      rw [← Set.coe_ncard_eq_encard, Nat.cast_lt]
      omega
    have hcard_eq : (insert y S₁).ncard = k - 1 :=
      ncard_eq_sub_one_of_isSemifragment_deleteEdges (by omega) hG hsemi hlt_encard ⟨hxF, hxF'⟩
        (fun hz ↦ by
          rcases hz with (hzy' | ((⟨_, hzF'⟩ | ⟨_, hzT'⟩) | ⟨_, hzT'⟩)) | ⟨_, hzF'⟩
          · exact hzy hzy'
          · exact hzB' (Or.inr hzF')
          · exact hzB' (Or.inl hzT')
          · exact hzB' (Or.inl hzT')
          · exact hzB' (Or.inr hzF'))
    have hF_le : F.ncard ≤ (F ∩ F').ncard :=
      hmin' x z (insert y S₁) (F ∩ F') ⟨hxz_mem, hsemi, hcard_eq, ⟨hxF, hxF'⟩,
        fun hz ↦ by
          rcases hz with (hzy' | ((⟨_, hzF'⟩ | ⟨_, hzT'⟩) | ⟨_, hzT'⟩)) | ⟨_, hzF'⟩
          · exact hzy hzy'
          · exact hzB' (Or.inr hzF')
          · exact hzB' (Or.inl hzT')
          · exact hzB' (Or.inl hzT')
          · exact hzB' (Or.inr hzF')⟩
    have hlt_F : (F ∩ F').ncard < F.ncard :=
      Set.ncard_lt_ncard
        ⟨Set.inter_subset_left, fun h ↦ hsub (h.trans Set.inter_subset_right)⟩
        (Set.toFinite F)
    omega

/-- **Mader's Essential Cycle Lemma** (encard neighbor-set form): if `k ≥ 1`, `G` is a finite
`k`-vertex-connected simple graph, and `c` is a cycle in `G` whose edges are all `k`-essential,
then `c` contains a vertex whose neighbor set has cardinality `k`. -/
theorem exists_encard_neighborSet_eq_of_isCycle_of_isEssentialEdge
    [Finite V] {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) (hG : G.IsVertexConnected k)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hce : ∀ e ∈ c.edges, G.IsEssentialEdge k e) :
    ∃ v ∈ c.support, (G.neighborSet v).encard = k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hcons : c.edges ≠ [] := by
      cases c with
      | nil => exact absurd hc Walk.not_isCycle_nil
      | cons _ _ => simp
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil c.edges hcons
    exact absurd (hce e he) (hG.not_isEssentialEdge_one_of_mem_edges hc he)
  · exact exists_encard_neighborSet_eq_two_le hk2 hG hc hce

/-- **Mader's Essential Cycle Lemma** (degree form): if `k ≥ 1`, `G` is a finite
`k`-vertex-connected simple graph, and `c` is a cycle in `G` whose edges are all `k`-essential,
then `c` contains a vertex of degree `k`. -/
theorem exists_degree_eq_of_isCycle_of_isEssentialEdge
    [Fintype V] [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k) (hG : G.IsVertexConnected k)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hce : ∀ e ∈ c.edges, G.IsEssentialEdge k e) :
    ∃ v ∈ c.support, G.degree v = k := by
  obtain ⟨v, hv, hcard⟩ :=
    exists_encard_neighborSet_eq_of_isCycle_of_isEssentialEdge hk hG hc hce
  refine ⟨v, hv, ?_⟩
  rw [← G.coe_neighborFinset v, Set.encard_coe_eq_coe_finsetCard, G.card_neighborFinset_eq_degree,
    Nat.cast_inj] at hcard
  exact hcard

/-! ### 3. Non-Vacuity Witnesses -/

/-- Concrete positive witness on `Fin 4`: in the complete graph `K₄`, the edge `s(0, 1)` is
`3`-essential. -/
theorem isEssentialEdge_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).IsEssentialEdge 3 s((0 : Fin 4), 1) := by
  refine ⟨by decide, fun hconn ↦ ?_⟩
  have hpre := (isVertexConnected_iff.1 hconn).2 (s := ({2, 3} : Set (Fin 4)))
    (by rw [Set.encard_pair (by decide)]; norm_num)
  obtain ⟨p⟩ := hpre ⟨0, by decide⟩ ⟨1, by decide⟩
  have hstay : ∀ {a b : ↑(({2, 3} : Set (Fin 4))ᶜ)},
      (((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}).induce
        ({2, 3} : Set (Fin 4))ᶜ).Walk a b →
      a.val = 0 → b.val = 0 := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      have hy01 : y.val = 0 ∨ y.val = 1 := by
        have := y.property
        fin_cases y <;> simp_all
      rcases hy01 with hy0 | hy1
      · exact ih hy0
      · exfalso
        have h' : (⊤ : SimpleGraph (Fin 4)).Adj x.val y.val ∧ s(x.val, y.val) ≠ s(0, 1) := by
          simpa using hxy
        exact h'.2 (by rw [hx, hy1])
  exact (by decide : (1 : Fin 4) ≠ 0) (hstay p rfl)

/-- Concrete negative witness on `Fin 4`: in the complete graph `K₄`, no edge is `2`-essential. -/
theorem not_isEssentialEdge_top_fin_four :
    ∀ e : Sym2 (Fin 4), ¬ (⊤ : SimpleGraph (Fin 4)).IsEssentialEdge 2 e := by
  classical
  intro e he
  induction e using Sym2.ind with | _ a b =>
  have hab : a ≠ b := ((⊤ : SimpleGraph (Fin 4)).mem_edgeSet.1 he.mem_edgeSet).ne
  refine he.not_isVertexConnected
    (isVertexConnected_iff.2 ⟨by norm_num [ENat.card_eq_coe_fintype_card], fun {s} hs ↦ ?_⟩)
  have hs1 : s.encard ≤ 1 := ENat.lt_two_iff.1 hs
  have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.1 hs1
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  by_cases huv : s(u, v) ≠ s(a, b)
  · obtain rfl | hne := eq_or_ne u v
    · exact .rfl
    · exact Adj.reachable (deleteEdges_adj.2 ⟨hne, huv⟩)
  · push Not at huv
    let S : Finset (Fin 4) := s.toFinset
    have hS : S.card ≤ 1 := Finset.card_le_one.2 fun x hx y hy ↦
      hsub (Set.mem_toFinset.1 hx) (Set.mem_toFinset.1 hy)
    have hlt : (insert u (insert v S)).card < (Finset.univ : Finset (Fin 4)).card := by
      calc (insert u (insert v S)).card ≤ (insert v S).card + 1 := Finset.card_insert_le _ _
        _ ≤ S.card + 1 + 1 := add_le_add (Finset.card_insert_le _ _) le_rfl
        _ < 4 := by omega
        _ = (Finset.univ : Finset (Fin 4)).card := by decide
    obtain ⟨w, -, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Set.mem_toFinset, not_or, S] at hw_not
    obtain ⟨hwu, hwv, hw⟩ := hw_not
    have hw_ne_u : s(u, w) ≠ s(a, b) := by
      intro h
      rw [← huv, Sym2.eq_iff] at h
      rcases h with ⟨_, hwv'⟩ | ⟨huv', hwu'⟩
      · exact hwv hwv'
      · exact hwu hwu'
    have hw_ne_v : s(w, v) ≠ s(a, b) := by
      intro h
      rw [← huv, Sym2.eq_iff] at h
      rcases h with ⟨hwu', _⟩ | ⟨hwv', _⟩
      · exact hwu hwu'
      · exact hwv hwv'
    have r1 : (((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(a, b)}).induce sᶜ).Reachable
        ⟨u, hu⟩ ⟨w, hw⟩ := Adj.reachable (deleteEdges_adj.2 ⟨Ne.symm hwu, hw_ne_u⟩)
    have r2 : (((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(a, b)}).induce sᶜ).Reachable
        ⟨w, hw⟩ ⟨v, hv⟩ := Adj.reachable (deleteEdges_adj.2 ⟨hwv, hw_ne_v⟩)
    exact r1.trans r2

/-- Concrete positive witness on `cycleGraph 4`: the edge `s(0, 1)` is `2`-essential. -/
theorem isEssentialEdge_cycleGraph_four :
    (cycleGraph 4).IsEssentialEdge 2 s((0 : Fin 4), 1) := by
  refine ⟨by decide, fun hconn ↦ ?_⟩
  have hpre := (isVertexConnected_iff.1 hconn).2 (s := ({2} : Set (Fin 4))) (by simp)
  obtain ⟨p⟩ := hpre ⟨1, by decide⟩ ⟨0, by decide⟩
  have hstay : ∀ {a b : ↑(({2} : Set (Fin 4))ᶜ)},
      (((cycleGraph 4).deleteEdges {s(0, 1)}).induce ({2} : Set (Fin 4))ᶜ).Walk a b →
      a.val = 1 → b.val = 1 := by
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hx
      obtain ⟨x, hx2⟩ := x
      obtain ⟨y, hy2⟩ := y
      have h' : (cycleGraph 4).Adj x y ∧ s(x, y) ≠ s(0, 1) := by simpa using hxy
      exfalso
      have hx1 : x = 1 := hx
      subst hx1
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy2
      fin_cases y <;> simp_all [cycleGraph_adj]
  exact (by decide : (0 : Fin 4) ≠ 1) (hstay p rfl)

/-- Concrete negative witness on `cycleGraph 4`: no edge is `1`-essential. -/
theorem not_isEssentialEdge_cycleGraph_four_one :
    ∀ e : Sym2 (Fin 4), ¬ (cycleGraph 4).IsEssentialEdge 1 e := by
  have hvc : (cycleGraph 4).IsVertexConnected 2 :=
    (isVertexConnected_iff_le_vertexConnectivity 2).2 isEnd_cycleGraph_four.1.ge
  have h1 : (cycleGraph 4).IsVertexConnected 1 := hvc.anti (by decide)
  let c : (cycleGraph 4).Walk 0 0 :=
    Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
      (Walk.cons (by decide : (cycleGraph 4).Adj 1 2)
        (Walk.cons (by decide : (cycleGraph 4).Adj 2 3)
          (Walk.cons (by decide : (cycleGraph 4).Adj 3 0) .nil)))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨?_, by simp [c], ?_⟩
    · rw [Walk.isTrail_def]
      decide
    · have hsupp : c.support.tail = [1, 2, 3, 0] := rfl
      rw [hsupp]
      decide
  intro e he
  induction e using Sym2.ind with | _ a b =>
  have he_adj : (cycleGraph 4).Adj a b := (cycleGraph 4).mem_edgeSet.1 he.mem_edgeSet
  have hmem : s(a, b) ∈ c.edges := by
    have hedges : c.edges = [s(0, 1), s(1, 2), s(2, 3), s(3, 0)] := rfl
    rw [hedges]
    fin_cases a <;> fin_cases b
    all_goals first | exact absurd he_adj (by decide) | simp [Sym2.eq_swap]
  exact h1.not_isEssentialEdge_one_of_mem_edges hc hmem he

end SimpleGraph
