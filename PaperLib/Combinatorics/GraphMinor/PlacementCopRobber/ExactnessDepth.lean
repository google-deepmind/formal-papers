/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.ExactnessWidth
public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.PreTreeEquivalence

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card

/-!
# Depth Monotonicity, Leaf Branching Bound, and Exactness for Strategy Trees

Following Adler and Fluck (2024), this module proves pointwise and global pre-tree depth
monotonicity along the breadth-first exactification sequence $(T, r, \beta_m, \gamma_m)_{0 \le m
\le n_T}$ starting from a $(k, q)$-strategy tree $(T, r, \beta, \gamma)$ of
$\mathrm{CR}^k_q(G^\circ)$, establishes the leaf branching-count upper bound on exactified depth,
and deduces the Exactness Theorem converting any winning strategy in $\mathrm{CR}^k_q(G^\circ)$ on a
finite simple graph $G$ into an exact pre-tree decomposition and a $(k, q)$-bounded-depth tree
decomposition of $G$ (bag sizes at most $k$, width at most $k - 1$, depth at most $q$),
formalized over universe-polymorphic vertex types under standard Lean axioms.

## Main declarations

* Frontier and path vertex-propagation bounds:
  `SimpleGraph.PlacementCopRobber.exactSeqBags_child_sdiff_subset_initial`,
  `SimpleGraph.PlacementCopRobber.ncard_sdiff_child_le_branching`,
  `SimpleGraph.PlacementCopRobber.mem_exactSeqBags_succ_of_mem_uniquePath`,
  `SimpleGraph.PlacementCopRobber.notMem_exactSeqBags_succ_of_mem_uniquePath`.
* Branching counts along root-to-node paths:
  `SimpleGraph.PlacementCopRobber.branchingCount`,
  `SimpleGraph.PlacementCopRobber.branchingCount_eq_card`,
  `SimpleGraph.PlacementCopRobber.branchingCount_root`,
  `SimpleGraph.PlacementCopRobber.branchingCount_of_isChild`,
  `SimpleGraph.PlacementCopRobber.branchingCount_le_q`.
* Depth monotonicity and leaf branching bound:
  `SimpleGraph.PlacementCopRobber.preTdNodeDepth_exactSeqBags_le`,
  `SimpleGraph.PlacementCopRobber.preTdDepth_exactSeqBags_final_le`,
  `SimpleGraph.PlacementCopRobber.hasPreTdDepthLe_exactSeqBags_final`,
  `SimpleGraph.PlacementCopRobber.preTdNodeDepth_exactSeqBags_final_le_branching`,
  `SimpleGraph.PlacementCopRobber.preTdDepth_exactSeqBags_final_le_max_leaf_branching`.
* Exactness theorem:
  `SimpleGraph.PlacementCopRobber.exists_isExactPreTreeDecomp_of_isEdgeCopWin_loopClosure`,
  `SimpleGraph.PlacementCopRobber.hasBoundedDepthTreewidth_of_isEdgeCopWin_loopClosure`.
-/

public section

namespace SimpleGraph.PlacementCopRobber

open Set SimpleGraph
open scoped Graph Sym2

/-! ### 1. Incident-Edge Boundary Helpers -/

private theorem inc_disjoint_of_notMem_edgeBoundary {V β : Type*} {H : Graph V β} {X : Set β}
    {v : V} (hvn : v ∉ edgeBoundary H X) {e₀ : β} (he₀ : e₀ ∉ X) (hinc₀ : H.Inc e₀ v) :
    ∀ ⦃e : β⦄, H.Inc e v → e ∉ X :=
  fun e hinc heX ↦ hvn (mem_edgeBoundary_iff.mpr ⟨e, heX, e₀, he₀, hinc, hinc₀⟩)

private theorem inc_subset_of_notMem_edgeBoundary {V β : Type*} {H : Graph V β} {X : Set β}
    {v : V} (hvn : v ∉ edgeBoundary H X) {e₀ : β} (he₀ : e₀ ∈ X) (hinc₀ : H.Inc e₀ v) :
    ∀ ⦃e : β⦄, H.Inc e v → e ∈ X := by
  intro e hinc
  by_contra heX
  exact hvn (mem_edgeBoundary_iff.mpr ⟨e₀, he₀, e, heX, hinc₀, hinc⟩)

private theorem exists_adj_of_mem_edgeBoundary_loopClosure {V : Type*} {G : SimpleGraph V}
    {X : Set (Sym2 V)} {v : V} (hv : v ∈ edgeBoundary (loopClosure G) X) :
    ∃ u : V, G.Adj v u := by
  obtain ⟨e, heX, e', he'X, hinc, hinc'⟩ := mem_edgeBoundary_iff.mp hv
  have hne : e ≠ e' := fun h ↦ he'X (h ▸ heX)
  have nonLoop : ∀ {f : Sym2 V}, (loopClosure G).Inc f v → f ≠ s(v, v) → ∃ u, G.Adj v u := by
    intro f hf hfne
    induction f using Sym2.ind with
    | _ a b =>
      obtain ⟨hdiag | hedge, hmem⟩ := loopClosure_inc_iff.mp hf
      · rw [Sym2.mk_isDiag_iff] at hdiag; subst hdiag
        have hva : v = a := by simpa using hmem
        subst hva; exact (hfne rfl).elim
      · rw [SimpleGraph.mem_edgeSet] at hedge
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact ⟨b, hedge⟩
        · exact ⟨a, hedge.symm⟩
  by_cases he_loop : e = s(v, v)
  · exact nonLoop hinc' fun h' ↦ hne (he_loop.trans h'.symm)
  · exact nonLoop hinc he_loop

private theorem notMem_nodePartBoundary_of_inc_subset_cone {V β I : Type*} {H : Graph V β}
    {T : SimpleGraph I} {hT : T.IsTree} {r : I} {β_bag : I → Set V} {γ : I → I → Set β}
    (hP : IsPreTreeDecomp H hT r β_bag γ) {t u₀ : I} (hadj₀ : T.Adj t u₀) {v : V}
    (hinc_sub : ∀ ⦃e : β⦄, H.Inc e v → e ∈ γ t u₀) :
    v ∉ nodePartBoundary H hT r γ t := by
  rw [mem_nodePartBoundary_iff]
  rintro ⟨w, hadjw, hvw⟩
  obtain ⟨e, hew, e', he'nw, hinc, hinc'⟩ := mem_edgeBoundary_iff.mp hvw
  by_cases hwu : w = u₀
  · subst hwu; exact he'nw (hinc_sub hinc')
  · have hleaf_not : ¬ IsNonRootLeaf hT r t := fun hl ↦ by
      have hm1 : w ∈ T.neighborSet t := hadjw
      have hm2 : u₀ ∈ T.neighborSet t := hadj₀
      rw [hl.neighborSet_eq_singleton, mem_singleton_iff] at hm1 hm2
      exact hwu (hm1.trans hm2.symm)
    have hdisj := (hP.node_partition t).disjoint_of_adj_ne hadjw hadj₀ hwu
    exact Set.disjoint_left.mp hdisj hew (hinc_sub hinc)

private theorem exists_inc_inter_of_edgeBoundary_ne {V β : Type*} {H : Graph V β} {A B : Set β}
    {v : V} (hne : (v ∈ edgeBoundary H A) ≠ (v ∈ edgeBoundary H B)) :
    ∃ e : β, H.Inc e v ∧ ((e ∈ A ∧ e ∉ B) ∨ (e ∈ B ∧ e ∉ A)) := by
  by_contra hno
  push Not at hno
  have heq : ∀ {e : β}, H.Inc e v → (e ∈ A ↔ e ∈ B) := fun {e} hinc ↦
    ⟨(hno e hinc).1, (hno e hinc).2⟩
  have hiff : v ∈ edgeBoundary H A ↔ v ∈ edgeBoundary H B := by
    simp only [mem_edgeBoundary_iff]
    exact ⟨fun ⟨e, ha, e', hna, hi, hi'⟩ ↦
        ⟨e, (heq hi).mp ha, e', fun hb ↦ hna ((heq hi').mpr hb), hi, hi'⟩,
      fun ⟨e, hb, e', hnb, hi, hi'⟩ ↦
        ⟨e, (heq hi).mpr hb, e', fun ha ↦ hnb ((heq hi').mp ha), hi, hi'⟩⟩
  exact hne (propext hiff)

/-! ### 2. Frontier Child Bag-Difference and Branching Indicator Bounds -/

private theorem frontier_new_vertex_branching {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n) {c : S.I}
    (hsc : S.hT.IsChild S.r (bfs.equiv i) c) {v : V}
    (hv : v ∈ exactSeqBags S bfs (i.val + 1) c \ exactSeqBags S bfs (i.val + 1) (bfs.equiv i)) :
    S.isBranching c = true ∧ S.placedVertex c = some v ∧
      v ∈ S.bag c \ S.bag (bfs.equiv i) := by
  have hch_ne : S.hT.children S.r (bfs.equiv i) ≠ ∅ :=
    Set.ne_empty_iff_nonempty.mpr ⟨c, S.hT.mem_children_iff.mpr hsc⟩
  have hs_curr : bfs.equiv i ∈ bfsSubtreeVerts bfs (i.val + 1) :=
    bfsSubtreeVerts_mono bfs (Nat.le_succ _) (s_mem_bfsSubtreeVerts bfs i)
  have hc_curr : c ∈ bfsSubtreeVerts bfs (i.val + 1) :=
    (bfsSubtreeVerts_succ bfs i).symm ▸ Or.inr (S.hT.mem_children_iff.mpr hsc)
  have hPre₁ := isPreTreeDecomp_exactSeq S bfs (Nat.succ_le_of_lt i.isLt)
  have hex_sc := isExactEdge_exactSeq S bfs (Nat.succ_le_of_lt i.isLt) hs_curr hc_curr hsc.adj
  have hvc_bd : v ∈ nodePartBoundary (loopClosure G) S.hT S.r
      (exactSeqCones S bfs (i.val + 1)) c := by
    rw [← exactSeqBags_eq_nodePartBoundary S bfs (by omega) hc_curr]; exact hv.1
  have hvns_bd : v ∉ nodePartBoundary (loopClosure G) S.hT S.r
      (exactSeqCones S bfs (i.val + 1)) (bfs.equiv i) := by
    rw [← exactSeqBags_eq_nodePartBoundary S bfs (by omega) hs_curr]; exact hv.2
  have hvns_cs : v ∉ edgeBoundary (loopClosure G)
      (exactSeqCones S bfs (i.val + 1) c (bfs.equiv i)) := by
    rw [← hPre₁.edgeBoundary_eq_of_isExactEdge hsc.adj hex_sc]
    exact fun h ↦ hvns_bd (edgeBoundary_subset_nodePartBoundary _ S.hT S.r _ hsc.adj h)
  have hpar_c : S.hT.treeParent S.r c = bfs.equiv i := S.hT.isAncestor_treeParent_of_isChild hsc
  have hnc_leaf : ¬ IsNonRootLeaf S.hT S.r c := fun hleaf ↦ by
    rw [nodePartBoundary_of_isNonRootLeaf hleaf, hpar_c] at hvc_bd
    exact hvns_cs hvc_bd
  obtain ⟨w₁, hadj₁, hvw₁⟩ := mem_nodePartBoundary_iff.mp hvc_bd
  have hadj_v : ∃ u : V, G.Adj v u := exists_adj_of_mem_edgeBoundary_loopClosure hvw₁
  have hw₁s : w₁ ≠ bfs.equiv i := fun h ↦ hvns_cs (h ▸ hvw₁)
  obtain ⟨e₁, he₁_w₁, e₂, he₂_nw₁, hinc₁, hinc₂⟩ := mem_edgeBoundary_iff.mp hvw₁
  have he₁_ncs : e₁ ∉ exactSeqCones S bfs (i.val + 1) c (bfs.equiv i) :=
    Set.disjoint_left.mp
      ((hPre₁.node_partition c).disjoint_of_adj_ne hadj₁ hsc.adj.symm hw₁s) he₁_w₁
  have hinc_ncs : ∀ ⦃e : Sym2 V⦄, (loopClosure G).Inc e v →
      e ∉ exactSeqCones S bfs (i.val + 1) c (bfs.equiv i) :=
    inc_disjoint_of_notMem_edgeBoundary hvns_cs he₁_ncs hinc₁
  have hc_not_prev : c ∉ bfsSubtreeVerts bfs i.val := child_notMem_bfsSubtreeVerts bfs le_rfl hsc
  have hc_init : ∀ u : S.I, exactSeqCones S bfs i.val c u = S.γ c u :=
    fun u ↦ (exactSeqCones_outside_eq_initial S bfs hc_not_prev u).1
  have hsub_cs : S.γ c (bfs.equiv i) ⊆ exactSeqCones S bfs (i.val + 1) c (bfs.equiv i) := by
    rw [exactSeqCones_succ S bfs i, exactStepCones_child_par G bfs i hch_ne _ hsc,
      hc_init (bfs.equiv i)]
    exact subset_union_left
  have hsub_other : ∀ w : S.I, S.T.Adj c w → w ≠ bfs.equiv i →
      exactSeqCones S bfs (i.val + 1) c w ⊆ S.γ c w := by
    intro w hadj hws
    rw [exactSeqCones_succ S bfs i, exactStepCones_child_other G bfs i hch_ne _ hsc hadj hws,
      hc_init w]
    exact sdiff_subset
  have hunion₁ := (hPre₁.node_partition c).biUnion_eq_of_not_isNonRootLeaf hnc_leaf
  have he₂_mem : e₂ ∈ ⋃ u ∈ S.T.neighborSet c, exactSeqCones S bfs (i.val + 1) c u :=
    hunion₁ ▸ hinc₂.edge_mem
  obtain ⟨w₂, hadj₂, he₂_w₂⟩ := mem_iUnion₂.mp he₂_mem
  have hw₂s : w₂ ≠ bfs.equiv i := fun h ↦ hinc_ncs hinc₂ (h ▸ he₂_w₂)
  have hw₁₂ : w₁ ≠ w₂ := fun h ↦ he₂_nw₁ (h.symm ▸ he₂_w₂)
  have he₁_init : e₁ ∈ S.γ c w₁ := hsub_other w₁ hadj₁ hw₁s he₁_w₁
  have he₂_init : e₂ ∈ S.γ c w₂ := hsub_other w₂ hadj₂ hw₂s he₂_w₂
  have he₂_ninit : e₂ ∉ S.γ c w₁ :=
    Set.disjoint_right.mp
      ((S.preTD.node_partition c).disjoint_of_adj_ne hadj₁ hadj₂ hw₁₂) he₂_init
  have hv_init_bag : v ∈ S.bag c :=
    S.preTD.boundary_subset c (mem_nodePartBoundary_iff.mpr
      ⟨w₁, hadj₁, mem_edgeBoundary_iff.mpr ⟨e₁, he₁_init, e₂, he₂_ninit, hinc₁, hinc₂⟩⟩)
  have hloop_inc : (loopClosure G).Inc s(v, v) v :=
    loopClosure_inc_iff.mpr ⟨Or.inl (Sym2.mk_isDiag_iff.mpr rfl), Sym2.mem_mk_left v v⟩
  have hloop_ncs : s(v, v) ∉ S.γ c (bfs.equiv i) :=
    fun h ↦ hinc_ncs hloop_inc (hsub_cs h)
  rcases S.selfLoops_gamma hnc_leaf hv_init_bag with ⟨_, hpar_loop⟩ | hex_ch
  · rw [hpar_c] at hpar_loop; exact (hloop_ncs hpar_loop).elim
  · obtain ⟨hbr, hpl_v⟩ := (S.selfLoops_iff hadj_v c).mp hex_ch
    have hpl : S.isPlace c = true := S.branching_implies_place hbr
    obtain ⟨v', hpl_v', hv'_ns, hbag_eq⟩ := S.place_spec (bfs.equiv i) c hsc hpl
    have hvv' : v' = v := Option.some.inj (hpl_v'.symm.trans hpl_v)
    rw [hvv'] at hbag_eq hv'_ns
    exact ⟨hbr, hpl_v, hbag_eq ▸ mem_insert v _, hv'_ns⟩

/-- At BFS step $i$, for every child $c$ of $s_i$, every vertex in
$\beta_{i+1}(c) \setminus \beta_{i+1}(s_i)$ belongs to $\beta(c) \setminus \beta(s_i)$. -/
theorem exactSeqBags_child_sdiff_subset_initial {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n) {c : S.I}
    (hsc : S.hT.IsChild S.r (bfs.equiv i) c) :
    exactSeqBags S bfs (i.val + 1) c \ exactSeqBags S bfs (i.val + 1) (bfs.equiv i) ⊆
      S.bag c \ S.bag (bfs.equiv i) :=
  fun _ hv ↦ (frontier_new_vertex_branching S bfs i hsc hv).2.2

/-- Branching-indicator bound on frontier child bag differences: at BFS step $i$, for every child
$c$ of $s_i$, $|\beta_{i+1}(c) \setminus \beta_{i+1}(s_i)| \le \mathbf{1}_{\mathrm{br}}(c)$,
where $\mathbf{1}_{\mathrm{br}}(c)$ is `1` if `S.isBranching c = true` and `0` otherwise. -/
theorem ncard_sdiff_child_le_branching {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n) {c : S.I}
    (hsc : S.hT.IsChild S.r (bfs.equiv i) c) :
    (exactSeqBags S bfs (i.val + 1) c \ exactSeqBags S bfs (i.val + 1) (bfs.equiv i)).ncard ≤
      if S.isBranching c = true then 1 else 0 := by
  cases hbr : S.isBranching c with
  | false =>
    have hemp : exactSeqBags S bfs (i.val + 1) c \ exactSeqBags S bfs (i.val +
        1) (bfs.equiv i) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
        have h := (frontier_new_vertex_branching S bfs i hsc hv).1
        rw [hbr] at h; exact Bool.false_ne_true h
    simp [hemp]
  | true =>
    simp only [↓reduceIte]
    cases hopt : S.placedVertex c with
    | none =>
      have hemp :
          exactSeqBags S bfs (i.val + 1) c \ exactSeqBags S bfs (i.val + 1) (bfs.equiv i) = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
          have h := (frontier_new_vertex_branching S bfs i hsc hv).2.1
          rw [hopt] at h; cases h
      simp [hemp]
    | some v₀ =>
      have hsub :
          exactSeqBags S bfs (i.val + 1) c \ exactSeqBags S bfs (i.val +
              1) (bfs.equiv i) ⊆ {v₀} := by
        intro v hv
        have h := (frontier_new_vertex_branching S bfs i hsc hv).2.1
        rw [hopt] at h
        exact mem_singleton_iff.mpr (Option.some.inj h).symm
      exact (ncard_le_ncard hsub (finite_singleton v₀)).trans (by simp)

/-! ### 3. Path Propagation of Newly Added and Removed Bag Vertices -/

/-- If $t \in V(T_i)$ and $v \in \beta_{i+1}(t) \setminus \beta_i(t)$, then $v \in \beta_{i+1}(t^*)$
for every node $t^*$ on the unique tree path between $t$ and $s_i$. -/
theorem mem_exactSeqBags_succ_of_mem_uniquePath {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n) {t t_star : S.I}
    (ht_prev : t ∈ bfsSubtreeVerts bfs i.val)
    (hsupp : t_star ∈ (S.hT.uniquePath t (bfs.equiv i)).support) {v : V}
    (hv : v ∈ exactSeqBags S bfs (i.val + 1) t \ exactSeqBags S bfs i.val t) :
    v ∈ exactSeqBags S bfs (i.val + 1) t_star := by
  by_cases hts_eq : t_star = t
  · subst hts_eq; exact hv.1
  · have hch_ne : S.hT.children S.r (bfs.equiv i) ≠ ∅ := fun hch ↦ by
      have heq : exactSeqBags S bfs (i.val + 1) t = exactSeqBags S bfs i.val t := by
        rw [exactSeqBags_succ S bfs i, exactStepBags_of_children_empty G bfs i hch]
      exact hv.2 (heq ▸ hv.1)
    have hts : t ≠ bfs.equiv i := fun h ↦ hts_eq <| by
      subst h; simpa using hsupp
    have ht_curr : t ∈ bfsSubtreeVerts bfs (i.val + 1) :=
      bfsSubtreeVerts_mono bfs (Nat.le_succ _) ht_prev
    have hPre₁ := isPreTreeDecomp_exactSeq S bfs (Nat.succ_le_of_lt i.isLt)
    let t' := S.hT.treeParent (bfs.equiv i) t
    have hst't : S.hT.IsChild (bfs.equiv i) t' t := S.hT.isChild_treeParent hts
    have ht'_prev : t' ∈ bfsSubtreeVerts bfs i.val :=
      mem_uniquePath_bfsSubtreeVerts bfs (s_mem_bfsSubtreeVerts bfs i) ht_prev hst't.isAncestor
    have ht'_curr : t' ∈ bfsSubtreeVerts bfs (i.val + 1) :=
      bfsSubtreeVerts_mono bfs (Nat.le_succ _) ht'_prev
    let F := stepUnion S.hT S.r (bfs.equiv i)
      (optStepChoice G S.hT S.r (exactSeqCones S bfs i.val) (bfs.equiv i))
    have hγ₁_par : exactSeqCones S bfs (i.val + 1) t t' = exactSeqCones S bfs i.val t t' ∪ F := by
      rw [exactSeqCones_succ S bfs i]; exact exactStepCones_prev_par G bfs i hch_ne _ ht_prev hts
    have hγ₁_other : ∀ w, S.T.Adj t w → w ≠ t' →
        exactSeqCones S bfs (i.val + 1) t w = exactSeqCones S bfs i.val t w \ F := by
      intro w hadj hw; rw [exactSeqCones_succ S bfs i]
      exact exactStepCones_prev_other G bfs i hch_ne _ ht_prev hts hadj hw
    have hv₁_bd : v ∈ nodePartBoundary (loopClosure G) S.hT S.r
        (exactSeqCones S bfs (i.val + 1)) t := by
      rw [← exactSeqBags_eq_nodePartBoundary S bfs (by omega) ht_curr]; exact hv.1
    have hvn₀_bd : v ∉ nodePartBoundary (loopClosure G) S.hT S.r
        (exactSeqCones S bfs i.val) t := by
      rw [← exactSeqBags_eq_nodePartBoundary S bfs (le_of_lt i.isLt) ht_prev]; exact hv.2
    have hv_F : v ∈ edgeBoundary (loopClosure G) F := by
      obtain ⟨w, hadjw, hvw⟩ := mem_nodePartBoundary_iff.mp hv₁_bd
      have hvn₀_w : v ∉ edgeBoundary (loopClosure G) (exactSeqCones S bfs i.val t w) :=
        fun h ↦ hvn₀_bd (mem_nodePartBoundary_iff.mpr ⟨w, hadjw, h⟩)
      by_cases hwt' : w = t'
      · subst hwt'
        rw [hγ₁_par] at hvw
        exact (edgeBoundary_union_subset _ _ _ hvw).resolve_left hvn₀_w
      · rw [hγ₁_other w hadjw hwt'] at hvw
        exact (edgeBoundary_sdiff_subset _ _ _ hvw).resolve_left hvn₀_w
    obtain ⟨eF, heF, _, _, hincF, _⟩ := mem_edgeBoundary_iff.mp hv_F
    have hv_tt' : v ∈ edgeBoundary (loopClosure G) (exactSeqCones S bfs (i.val + 1) t t') := by
      by_contra hvn_tt'
      have hinc_sub := inc_subset_of_notMem_edgeBoundary hvn_tt'
        (hγ₁_par ▸ Or.inr heF) hincF
      exact notMem_nodePartBoundary_of_inc_subset_cone hPre₁ hst't.adj.symm hinc_sub hv₁_bd
    have hex_t't := isExactEdge_exactSeq S bfs (Nat.succ_le_of_lt i.isLt) ht'_curr ht_curr hst't.adj
    have hv_t't : v ∈ edgeBoundary (loopClosure G) (exactSeqCones S bfs (i.val + 1) t' t) := by
      rwa [hPre₁.edgeBoundary_eq_of_isExactEdge hst't.adj hex_t't]
    obtain ⟨e_in, he_in, _, _, hinc_in, _⟩ := mem_edgeBoundary_iff.mp hv_t't
    have ht_star_prev : t_star ∈ bfsSubtreeVerts bfs i.val :=
      mem_uniquePath_bfsSubtreeVerts bfs ht_prev (s_mem_bfsSubtreeVerts bfs i) hsupp
    have ht_star_curr : t_star ∈ bfsSubtreeVerts bfs (i.val + 1) :=
      bfsSubtreeVerts_mono bfs (Nat.le_succ _) ht_star_prev
    let q := S.hT.uniquePath t_star t
    let p := q.snd
    have hadj_tp : S.T.Adj t_star p := q.adj_snd (Walk.not_nil_of_ne hts_eq)
    have hp_prev : p ∈ bfsSubtreeVerts bfs i.val :=
      mem_uniquePath_bfsSubtreeVerts bfs ht_star_prev ht_prev (q.getVert_mem_support 1)
    have happ : (S.hT.uniquePath t t_star).append (S.hT.uniquePath t_star (bfs.equiv i)) =
        S.hT.uniquePath t (bfs.equiv i) :=
      S.hT.uniquePath_append_of_mem_support hsupp
    have hts_snd : (S.hT.uniquePath t (bfs.equiv i)).snd = t' := by
      have hadj_snd : S.T.Adj (S.hT.uniquePath t (bfs.equiv i)).snd t :=
        ((S.hT.uniquePath t (bfs.equiv i)).adj_snd (Walk.not_nil_of_ne hts)).symm
      have hmem_snd : (S.hT.uniquePath t (bfs.equiv i)).snd ∈
          (S.hT.uniquePath (bfs.equiv i) t).support := by
        rw [← S.hT.uniquePath_reverse t (bfs.equiv i), Walk.support_reverse, List.mem_reverse]
        exact (S.hT.uniquePath t (bfs.equiv i)).getVert_mem_support 1
      exact (S.hT.isAncestor_treeParent_of_isChild ⟨hadj_snd, hmem_snd⟩).symm
    have hq_pen : q.penultimate = t' := by
      have hlen_pos : 0 < (S.hT.uniquePath t t_star).length := by
        cases S.hT.uniquePath t t_star with
        | nil => exact (hts_eq rfl).elim
        | cons _ _ => simp
      have hsnd_eq : (S.hT.uniquePath t t_star).snd = (S.hT.uniquePath t (bfs.equiv i)).snd := by
        rw [← happ, Walk.snd, Walk.snd, Walk.getVert_append]
        split_ifs with hlt1
        · rfl
        · have hlen1 : (S.hT.uniquePath t t_star).length = 1 := by omega
          rw [hlen1, Nat.sub_self, Walk.getVert_zero, ← hlen1, Walk.getVert_length]
      have hrev_pen : q.penultimate = (S.hT.uniquePath t t_star).snd := by
        change (S.hT.uniquePath t_star t).getVert ((S.hT.uniquePath t_star t).length - 1) =
          (S.hT.uniquePath t t_star).getVert 1
        rw [← S.hT.uniquePath_reverse t t_star, Walk.length_reverse, Walk.getVert_reverse]
        congr 1; omega
      exact hrev_pen.trans (hsnd_eq.trans hts_snd)
    have hex_q : ∀ ⦃a b : S.I⦄, s(a, b) ∈ q.edges →
        IsExactEdge (loopClosure G) (exactSeqCones S bfs (i.val + 1)) a b := fun a b hab ↦
      isExactEdge_exactSeq S bfs (Nat.succ_le_of_lt i.isLt)
        (bfsSubtreeVerts_mono bfs (Nat.le_succ _)
          (mem_uniquePath_bfsSubtreeVerts bfs ht_star_prev ht_prev
            (Walk.fst_mem_support_of_mem_edges _ hab)))
        (bfsSubtreeVerts_mono bfs (Nat.le_succ _)
          (mem_uniquePath_bfsSubtreeVerts bfs ht_star_prev ht_prev
            (Walk.snd_mem_support_of_mem_edges _ hab)))
        (Walk.adj_of_mem_edges _ hab)
    have hcone_sub : exactSeqCones S bfs (i.val + 1) t' t ⊆
        exactSeqCones S bfs (i.val + 1) t_star p := by
      have h := cone_penultimate_subset_cone_snd_of_isPath hPre₁ (S.hT.uniquePath_isPath t_star t)
        hts_eq hex_q
      rwa [hq_pen] at h
    have heF_not_tp : eF ∉ exactSeqCones S bfs (i.val + 1) t_star p := by
      by_cases hstar_s : t_star = bfs.equiv i
      · rw [hstar_s] at hadj_tp ⊢
        have hnp_ch : ¬ S.hT.IsChild S.r (bfs.equiv i) p :=
          fun hrc ↦ child_notMem_bfsSubtreeVerts bfs le_rfl hrc hp_prev
        rw [exactSeqCones_succ S bfs i, exactStepCones_s G bfs i hch_ne _ hadj_tp,
          candConesAt_of_not_isChild hnp_ch]
        exact fun h ↦ h.2 heF
      · have hp_ne_par : p ≠ S.hT.treeParent (bfs.equiv i) t_star := by
          intro hp_eq
          have hnd := (S.hT.uniquePath_isPath t (bfs.equiv i)).support_nodup
          rw [← happ, Walk.support_append, List.nodup_append] at hnd
          have hp_left : p ∈ (S.hT.uniquePath t t_star).support := by
            rw [← S.hT.uniquePath_reverse t_star t, Walk.support_reverse, List.mem_reverse]
            exact q.getVert_mem_support 1
          have hp_right : p ∈ (S.hT.uniquePath t_star (bfs.equiv i)).support.tail := by
            have hpar_mem : S.hT.treeParent (bfs.equiv i) t_star ∈
                (S.hT.uniquePath (bfs.equiv i) t_star).support :=
              S.hT.treeParent_isAncestor hstar_s
            rw [← S.hT.uniquePath_reverse t_star (bfs.equiv i), Walk.support_reverse,
              List.mem_reverse, ← hp_eq] at hpar_mem
            cases hw : S.hT.uniquePath t_star (bfs.equiv i) with
            | nil => exact (hstar_s rfl).elim
            | cons _ _ =>
              rw [hw, Walk.support_cons] at hpar_mem
              rw [Walk.support_cons, List.tail_cons]
              exact (List.mem_cons.mp hpar_mem).resolve_left fun hpt ↦ hadj_tp.ne hpt.symm
          exact hnd.2.2 p hp_left p hp_right rfl
        rw [exactSeqCones_succ S bfs i,
          exactStepCones_prev_other G bfs i hch_ne _ ht_star_prev hstar_s hadj_tp hp_ne_par]
        exact fun h ↦ h.2 heF
    rw [exactSeqBags_eq_nodePartBoundary S bfs (Nat.succ_le_of_lt i.isLt) ht_star_curr]
    exact mem_nodePartBoundary_iff.mpr
      ⟨p, hadj_tp, mem_edgeBoundary_iff.mpr ⟨e_in, hcone_sub he_in, eF, heF_not_tp, hinc_in,
        hincF⟩⟩

/-- If $t, t^* \in V(T_i)$ and $v \in \beta_i(t) \setminus \beta_{i+1}(t)$, then
$v \notin \beta_{i+1}(t^*)$ whenever $t$ lies on the unique tree path between $t^*$ and $s_i$. -/
theorem notMem_exactSeqBags_succ_of_mem_uniquePath {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n) {t t_star : S.I}
    (ht_prev : t ∈ bfsSubtreeVerts bfs i.val) (ht_star_prev : t_star ∈ bfsSubtreeVerts bfs i.val)
    (hsupp : t ∈ (S.hT.uniquePath t_star (bfs.equiv i)).support) {v : V}
    (hv : v ∈ exactSeqBags S bfs i.val t \ exactSeqBags S bfs (i.val + 1) t) :
    v ∉ exactSeqBags S bfs (i.val + 1) t_star := by
  by_cases hstar_t : t_star = t
  · subst hstar_t; exact hv.2
  · have hch_ne : S.hT.children S.r (bfs.equiv i) ≠ ∅ := fun hch ↦ by
      have heq : exactSeqBags S bfs (i.val + 1) t = exactSeqBags S bfs i.val t := by
        rw [exactSeqBags_succ S bfs i, exactStepBags_of_children_empty G bfs i hch]
      exact hv.2 (heq.symm ▸ hv.1)
    have ht_curr : t ∈ bfsSubtreeVerts bfs (i.val + 1) :=
      bfsSubtreeVerts_mono bfs (Nat.le_succ _) ht_prev
    have ht_star_curr : t_star ∈ bfsSubtreeVerts bfs (i.val + 1) :=
      bfsSubtreeVerts_mono bfs (Nat.le_succ _) ht_star_prev
    have hPre₁ := isPreTreeDecomp_exactSeq S bfs (Nat.succ_le_of_lt i.isLt)
    have hv₀_bd : v ∈ nodePartBoundary (loopClosure G) S.hT S.r (exactSeqCones S bfs i.val) t := by
      rw [← exactSeqBags_eq_nodePartBoundary S bfs (le_of_lt i.isLt) ht_prev]; exact hv.1
    have hvn₁_bd : v ∉ nodePartBoundary (loopClosure G) S.hT S.r
        (exactSeqCones S bfs (i.val + 1)) t := by
      rw [← exactSeqBags_eq_nodePartBoundary S bfs (by omega) ht_curr]; exact hv.2
    let F := stepUnion S.hT S.r (bfs.equiv i)
      (optStepChoice G S.hT S.r (exactSeqCones S bfs i.val) (bfs.equiv i))
    obtain ⟨w₀, hadjw₀, hvw₀⟩ := mem_nodePartBoundary_iff.mp hv₀_bd
    have hvn₁_w₀ : v ∉ edgeBoundary (loopClosure G) (exactSeqCones S bfs (i.val + 1) t w₀) :=
      fun h ↦ hvn₁_bd (mem_nodePartBoundary_iff.mpr ⟨w₀, hadjw₀, h⟩)
    obtain ⟨eF, hincF, heF_diff⟩ := exists_inc_inter_of_edgeBoundary_ne
      (show (v ∈ edgeBoundary (loopClosure G) (exactSeqCones S bfs i.val t w₀)) ≠
          (v ∈ edgeBoundary (loopClosure G) (exactSeqCones S bfs (i.val + 1) t w₀)) from
        fun heq ↦ hvn₁_w₀ (heq ▸ hvw₀))
    rw [exactSeqBags_eq_nodePartBoundary S bfs (Nat.succ_le_of_lt i.isLt) ht_star_curr]
    by_cases hts : t = bfs.equiv i
    · subst hts
      have heF_mem : eF ∈ F := by
        rw [exactSeqCones_succ S bfs i, exactStepCones_s G bfs i hch_ne _ hadjw₀] at heF_diff
        by_cases hcw₀ : S.hT.IsChild S.r (bfs.equiv i) w₀
        · rw [candConesAt_of_isChild hcw₀] at heF_diff
          rcases heF_diff with ⟨he0, hn1⟩ | ⟨he1, hn0⟩
          · exact Classical.byContradiction fun hnf ↦ hn1 (Or.inl ⟨he0, hnf⟩)
          · exact subset_stepUnion_of_isChild hcw₀ _ (he1.resolve_left fun h ↦ hn0 h.1)
        · rw [candConesAt_of_not_isChild hcw₀] at heF_diff
          rcases heF_diff with ⟨he0, hn1⟩ | ⟨he1, hn0⟩
          · exact Classical.byContradiction fun hnf ↦ hn1 ⟨he0, hnf⟩
          · exact (hn0 he1.1).elim
      let q_last := (S.hT.uniquePath t_star (bfs.equiv i)).penultimate
      have hadj_last : S.T.Adj (bfs.equiv i) q_last :=
        ((S.hT.uniquePath t_star (bfs.equiv i)).adj_penultimate
          (Walk.not_nil_of_ne hstar_t)).symm
      have hlast_prev : q_last ∈ bfsSubtreeVerts bfs i.val :=
        mem_uniquePath_bfsSubtreeVerts bfs ht_star_prev (s_mem_bfsSubtreeVerts bfs i)
          ((S.hT.uniquePath t_star (bfs.equiv i)).getVert_mem_support _)
      have hlast_curr : q_last ∈ bfsSubtreeVerts bfs (i.val + 1) :=
        bfsSubtreeVerts_mono bfs (Nat.le_succ _) hlast_prev
      have hnch_last : ¬ S.hT.IsChild S.r (bfs.equiv i) q_last :=
        fun hrc ↦ child_notMem_bfsSubtreeVerts bfs le_rfl hrc hlast_prev
      have heF_not_last : eF ∉ exactSeqCones S bfs (i.val + 1) (bfs.equiv i) q_last := by
        rw [exactSeqCones_succ S bfs i, exactStepCones_s G bfs i hch_ne _ hadj_last,
          candConesAt_of_not_isChild hnch_last]
        exact fun h ↦ h.2 heF_mem
      have hvn_last : v ∉ edgeBoundary (loopClosure G)
          (exactSeqCones S bfs (i.val + 1) (bfs.equiv i) q_last) :=
        fun h ↦ hvn₁_bd (mem_nodePartBoundary_iff.mpr ⟨q_last, hadj_last, h⟩)
      have hinc_disj := inc_disjoint_of_notMem_edgeBoundary hvn_last heF_not_last hincF
      have hex_last := isExactEdge_exactSeq S bfs (Nat.succ_le_of_lt i.isLt)
        (bfsSubtreeVerts_mono bfs (Nat.le_succ _) (s_mem_bfsSubtreeVerts bfs i))
        hlast_curr hadj_last
      have hinc_in_rev : ∀ ⦃e : Sym2 V⦄, (loopClosure G).Inc e v →
          e ∈ exactSeqCones S bfs (i.val + 1) q_last (bfs.equiv i) := by
        rw [hPre₁.cone_eq_sdiff_of_isExactEdge hadj_last hex_last]
        exact fun e hinc ↦ ⟨hinc.edge_mem, hinc_disj hinc⟩
      have hex_path : ∀ ⦃a b : S.I⦄,
          s(a, b) ∈ (S.hT.uniquePath t_star (bfs.equiv i)).edges →
          IsExactEdge (loopClosure G) (exactSeqCones S bfs (i.val + 1)) a b := fun a b hab ↦
        isExactEdge_exactSeq S bfs (Nat.succ_le_of_lt i.isLt)
          (bfsSubtreeVerts_mono bfs (Nat.le_succ _)
            (mem_uniquePath_bfsSubtreeVerts bfs ht_star_prev (s_mem_bfsSubtreeVerts bfs i)
              (Walk.fst_mem_support_of_mem_edges _ hab)))
          (bfsSubtreeVerts_mono bfs (Nat.le_succ _)
            (mem_uniquePath_bfsSubtreeVerts bfs ht_star_prev (s_mem_bfsSubtreeVerts bfs i)
              (Walk.snd_mem_support_of_mem_edges _ hab)))
          (Walk.adj_of_mem_edges _ hab)
      have hcone_sub := cone_penultimate_subset_cone_snd_of_isPath hPre₁
        (S.hT.uniquePath_isPath t_star (bfs.equiv i)) hstar_t hex_path
      exact notMem_nodePartBoundary_of_inc_subset_cone hPre₁
        ((S.hT.uniquePath t_star (bfs.equiv i)).adj_snd (Walk.not_nil_of_ne hstar_t))
        (fun e hinc ↦ hcone_sub (hinc_in_rev hinc))
    · let t' := S.hT.treeParent (bfs.equiv i) t
      have hst't : S.hT.IsChild (bfs.equiv i) t' t := S.hT.isChild_treeParent hts
      have heF_mem : eF ∈ F := by
        rw [exactSeqCones_succ S bfs i] at heF_diff
        by_cases hwt' : w₀ = t'
        · subst hwt'
          rw [exactStepCones_prev_par G bfs i hch_ne _ ht_prev hts] at heF_diff
          rcases heF_diff with ⟨he0, hn1⟩ | ⟨he1, hn0⟩
          · exact (hn1 (Or.inl he0)).elim
          · exact he1.resolve_left hn0
        · rw [exactStepCones_prev_other G bfs i hch_ne _ ht_prev hts hadjw₀ hwt'] at heF_diff
          rcases heF_diff with ⟨he0, hn1⟩ | ⟨he1, hn0⟩
          · exact Classical.byContradiction fun hnf ↦ hn1 ⟨he0, hnf⟩
          · exact (hn0 he1.1).elim
      have hγ₁_par : exactSeqCones S bfs (i.val + 1) t t' = exactSeqCones S bfs i.val t t' ∪ F := by
        rw [exactSeqCones_succ S bfs i]; exact exactStepCones_prev_par G bfs i hch_ne _ ht_prev hts
      have hvn_tt' : v ∉ edgeBoundary (loopClosure G) (exactSeqCones S bfs (i.val + 1) t t') :=
        fun h ↦ hvn₁_bd (mem_nodePartBoundary_iff.mpr ⟨t', hst't.adj.symm, h⟩)
      have hinc_sub_tt' : ∀ ⦃e : Sym2 V⦄, (loopClosure G).Inc e v →
          e ∈ exactSeqCones S bfs (i.val + 1) t t' :=
        inc_subset_of_notMem_edgeBoundary hvn_tt' (hγ₁_par ▸ Or.inr heF_mem) hincF
      have happ : (S.hT.uniquePath t_star t).append (S.hT.uniquePath t (bfs.equiv i)) =
          S.hT.uniquePath t_star (bfs.equiv i) :=
        S.hT.uniquePath_append_of_mem_support hsupp
      have ht'_ne_pen : t' ≠ (S.hT.uniquePath t_star t).penultimate := by
        intro heq
        have hnd := (S.hT.uniquePath_isPath t_star (bfs.equiv i)).support_nodup
        rw [← happ, Walk.support_append, List.nodup_append] at hnd
        have hm1 : t' ∈ (S.hT.uniquePath t_star t).support :=
          heq ▸ (S.hT.uniquePath t_star t).getVert_mem_support _
        have hm2 : t' ∈ (S.hT.uniquePath t (bfs.equiv i)).support.tail := by
          have hm : t' ∈ (S.hT.uniquePath (bfs.equiv i) t).support := hst't.isAncestor
          rw [← S.hT.uniquePath_reverse t (bfs.equiv i), Walk.support_reverse,
            List.mem_reverse] at hm
          cases hw : S.hT.uniquePath t (bfs.equiv i) with
          | nil => exact (hts rfl).elim
          | cons _ _ =>
            rw [hw, Walk.support_cons] at hm
            rw [Walk.support_cons, List.tail_cons]
            exact (List.mem_cons.mp hm).resolve_left fun hpt ↦ hst't.ne hpt
        exact hnd.2.2 t' hm1 t' hm2 rfl
      have hex_path : ∀ ⦃a b : S.I⦄,
          s(a, b) ∈ (S.hT.uniquePath t_star t).edges →
          IsExactEdge (loopClosure G) (exactSeqCones S bfs (i.val + 1)) a b := fun a b hab ↦
        isExactEdge_exactSeq S bfs (Nat.succ_le_of_lt i.isLt)
          (bfsSubtreeVerts_mono bfs (Nat.le_succ _)
            (mem_uniquePath_bfsSubtreeVerts bfs ht_star_prev ht_prev
              (Walk.fst_mem_support_of_mem_edges _ hab)))
          (bfsSubtreeVerts_mono bfs (Nat.le_succ _)
            (mem_uniquePath_bfsSubtreeVerts bfs ht_star_prev ht_prev
              (Walk.snd_mem_support_of_mem_edges _ hab)))
          (Walk.adj_of_mem_edges _ hab)
      have hcone_sub := cone_adj_subset_cone_snd_of_isPath hPre₁
        (S.hT.uniquePath_isPath t_star t) hstar_t hex_path hst't.adj.symm ht'_ne_pen
      exact notMem_nodePartBoundary_of_inc_subset_cone hPre₁
        ((S.hT.uniquePath t_star t).adj_snd (Walk.not_nil_of_ne hstar_t))
        (fun e hinc ↦ hcone_sub (hinc_sub_tt' hinc))

/-! ### 4. Vertex Exchange, Depth Monotonicity, and Leaf Branching Bound -/

private def pathBagUnion {I V : Type*} {T : SimpleGraph I} (hT : T.IsTree) (r : I)
    (β_bag : I → Set V) (t : I) : Set V :=
  ⋃ x ∈ {x : I | hT.IsAncestor r x t}, β_bag x

private theorem getVert_append_of_le {I : Type*} {G : SimpleGraph I} {u v w : I}
    (p : G.Walk u v) (q : G.Walk v w) {n : ℕ} (hn : n ≤ p.length) :
    (p.append q).getVert n = p.getVert n := by
  rw [Walk.getVert_append]
  split_ifs with hlt
  · rfl
  · have heq : n = p.length := by omega
    rw [heq, Nat.sub_self, Walk.getVert_zero, Walk.getVert_length]

private theorem isAncestor_total_of_common {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {r t x y : I} (hx : hT.IsAncestor r x t) (hy : hT.IsAncestor r y t) :
    hT.IsAncestor r x y ∨ hT.IsAncestor r y x := by
  have happ_x := hT.uniquePath_append_of_mem_support hx
  have happ_y := hT.uniquePath_append_of_mem_support hy
  by_cases hle : T.vertexLength r x ≤ T.vertexLength r y
  · refine Or.inl ?_
    rw [hT.isAncestor_def]
    have hget : (hT.uniquePath r y).getVert (T.vertexLength r x) = x := by
      have hlen_x : (hT.uniquePath r x).length = T.vertexLength r x :=
        (hT.uniquePath_length_eq_dist r x).trans rfl
      have hlen_y : (hT.uniquePath r y).length = T.vertexLength r y :=
        (hT.uniquePath_length_eq_dist r y).trans rfl
      have h1 : (hT.uniquePath r t).getVert (T.vertexLength r x) = x := by
        rw [← happ_x, getVert_append_of_le _ _ (by omega), ← hlen_x, Walk.getVert_length]
      have h2 : (hT.uniquePath r t).getVert (T.vertexLength r x) =
          (hT.uniquePath r y).getVert (T.vertexLength r x) := by
        rw [← happ_y, getVert_append_of_le _ _ (by omega)]
      exact h2.symm.trans h1
    rw [← hget]; exact (hT.uniquePath r y).getVert_mem_support _
  · refine Or.inr ?_
    have hle' : T.vertexLength r y ≤ T.vertexLength r x := by omega
    rw [hT.isAncestor_def]
    have hget : (hT.uniquePath r x).getVert (T.vertexLength r y) = y := by
      have hlen_x : (hT.uniquePath r x).length = T.vertexLength r x :=
        (hT.uniquePath_length_eq_dist r x).trans rfl
      have hlen_y : (hT.uniquePath r y).length = T.vertexLength r y :=
        (hT.uniquePath_length_eq_dist r y).trans rfl
      have h1 : (hT.uniquePath r t).getVert (T.vertexLength r y) = y := by
        rw [← happ_y, getVert_append_of_le _ _ (by omega), ← hlen_y, Walk.getVert_length]
      have h2 : (hT.uniquePath r t).getVert (T.vertexLength r y) =
          (hT.uniquePath r x).getVert (T.vertexLength r y) := by
        rw [← happ_x, getVert_append_of_le _ _ (by omega)]
      exact h2.symm.trans h1
    rw [← hget]; exact (hT.uniquePath r x).getVert_mem_support _

private theorem exists_gca_on_all_paths {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (r t s : I) :
    ∃ t_star : I, hT.IsAncestor r t_star t ∧ hT.IsAncestor r t_star s ∧
      ∀ x : I, hT.IsAncestor r x t → t_star ∈ (hT.uniquePath x s).support := by
  classical
  let Common : Finset I := hT.ancestorFinset r t ∩ hT.ancestorFinset r s
  have hne : Common.Nonempty := ⟨r, Finset.mem_inter.mpr
    ⟨hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_root r t),
      hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_root r s)⟩⟩
  obtain ⟨t_star, hmem, hmax⟩ := Common.exists_max_image (T.vertexLength r) hne
  obtain ⟨hanc_t, hanc_s⟩ := Finset.mem_inter.mp hmem
  rw [hT.mem_ancestorFinset_iff] at hanc_t hanc_s
  refine ⟨t_star, hanc_t, hanc_s, fun x hxt ↦ ?_⟩
  rcases isAncestor_total_of_common hT hxt hanc_t with hxt_star | hstar_x
  · have happ1 := hT.uniquePath_append_of_mem_support hxt_star
    have happ2 := hT.uniquePath_append_of_mem_support hanc_s
    have happ3 : (hT.uniquePath r x).append
        ((hT.uniquePath x t_star).append (hT.uniquePath t_star s)) = hT.uniquePath r s := by
      rw [Walk.append_assoc, happ1, happ2]
    have hxs_path : ((hT.uniquePath x t_star).append (hT.uniquePath t_star s)).IsPath := by
      have hnd := (hT.uniquePath_isPath r s).support_nodup
      rw [← happ3, Walk.support_append_eq_support_dropLast_append, List.nodup_append] at hnd
      exact Walk.IsPath.mk' hnd.2.1
    rw [← hT.uniquePath_eq_of_isPath hxs_path, Walk.support_append]
    exact List.mem_append_left _ (Walk.end_mem_support _)
  · let w : T.Walk x s := (hT.uniquePath t_star x).reverse.append (hT.uniquePath t_star s)
    have hw_path : w.IsPath := by
      rw [Walk.isPath_def, Walk.support_append, Walk.support_reverse, List.nodup_append]
      refine ⟨List.nodup_reverse.mpr (hT.uniquePath_isPath t_star x).support_nodup,
        (hT.uniquePath_isPath t_star s).support_nodup.tail, ?_⟩
      intro a ha b hb hab; subst hab
      have ha_tx : a ∈ (hT.uniquePath t_star x).support := List.mem_reverse.mp ha
      have ha_anc_x : hT.IsAncestor r a x := by
        rw [hT.isAncestor_def, ← hT.uniquePath_append_of_mem_support hstar_x]
        exact (Walk.mem_support_append_iff _ _).mpr (Or.inr ha_tx)
      have ha_anc_t : hT.IsAncestor r a t := hT.isAncestor_trans ha_anc_x hxt
      have ha_anc_s : hT.IsAncestor r a s := by
        rw [hT.isAncestor_def, ← hT.uniquePath_append_of_mem_support hanc_s]
        exact (Walk.mem_support_append_iff _ _).mpr (Or.inr (List.mem_of_mem_tail hb))
      have hstar_anc_a : hT.IsAncestor r t_star a := by
        have happ_rx := hT.uniquePath_append_of_mem_support hstar_x
        have happ_tx := hT.uniquePath_append_of_mem_support ha_tx
        have happ3 : ((hT.uniquePath r t_star).append (hT.uniquePath t_star a)).append
            (hT.uniquePath a x) = hT.uniquePath r x := by
          rw [← Walk.append_assoc, happ_tx, happ_rx]
        have hra_path : ((hT.uniquePath r t_star).append (hT.uniquePath t_star a)).IsPath := by
          have hnd := (hT.uniquePath_isPath r x).support_nodup
          rw [← happ3, Walk.support_append, List.nodup_append] at hnd
          exact Walk.IsPath.mk' hnd.1
        rw [hT.isAncestor_def, ← hT.uniquePath_eq_of_isPath hra_path, Walk.support_append]
        exact List.mem_append_left _ (Walk.end_mem_support _)
      have hlen_le := hmax a (Finset.mem_inter.mpr
        ⟨hT.mem_ancestorFinset_iff.mpr ha_anc_t, hT.mem_ancestorFinset_iff.mpr ha_anc_s⟩)
      have hat_eq : a = t_star := by
        by_contra hne_at
        have hlt := hT.vertexLength_lt_of_isAncestor_ne hstar_anc_a (Ne.symm hne_at)
        omega
      subst a
      have hnd_s := (hT.uniquePath_isPath t_star s).support_nodup
      cases hw : hT.uniquePath t_star s with
      | nil => rw [hw] at hb; simp at hb
      | cons _ _ =>
        rw [hw, Walk.support_cons] at hnd_s
        rw [hw, Walk.support_cons, List.tail_cons] at hb
        exact (List.nodup_cons.mp hnd_s).1 hb
    rw [← hT.uniquePath_eq_of_isPath hw_path]
    exact (Walk.mem_support_append_iff _ _).mpr
      (Or.inl (by rw [Walk.support_reverse, List.mem_reverse]; exact Walk.start_mem_support _))

private theorem ncard_pathBagUnion_step_le_of_mem {V : Type*} [Finite V] {G : SimpleGraph V}
    {k q : ℕ} (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n) {t : S.I}
    (ht_prev : t ∈ bfsSubtreeVerts bfs i.val) :
    (pathBagUnion S.hT S.r (exactSeqBags S bfs (i.val + 1)) t).ncard ≤
      (pathBagUnion S.hT S.r (exactSeqBags S bfs i.val) t).ncard := by
  obtain ⟨t_star, hanc_t, _, hpath_all⟩ := exists_gca_on_all_paths S.hT S.r t (bfs.equiv i)
  let A := pathBagUnion S.hT S.r (exactSeqBags S bfs i.val) t
  let B := pathBagUnion S.hT S.r (exactSeqBags S bfs (i.val + 1)) t
  let X₀ := exactSeqBags S bfs i.val t_star
  let X₁ := exactSeqBags S bfs (i.val + 1) t_star
  have ht_star_prev : t_star ∈ bfsSubtreeVerts bfs i.val :=
    bfsSubtreeVerts_downward_closed bfs ht_prev hanc_t
  have hU_sub : B \ A ⊆ X₁ \ X₀ := by
    rintro u ⟨huB, hunA⟩
    obtain ⟨x, hxt, hux₁⟩ := mem_iUnion₂.mp huB
    have hux₀ : u ∉ exactSeqBags S bfs i.val x := fun hx₀ ↦ hunA (mem_biUnion hxt hx₀)
    have hux_star₀ : u ∉ X₀ := fun hs₀ ↦ hunA (mem_biUnion hanc_t hs₀)
    exact ⟨mem_exactSeqBags_succ_of_mem_uniquePath S bfs i
      (bfsSubtreeVerts_downward_closed bfs ht_prev hxt) (hpath_all x hxt) ⟨hux₁, hux₀⟩, hux_star₀⟩
  have hW_sub : X₀ \ X₁ ⊆ A \ B := by
    rintro w ⟨hw₀, hwn₁⟩
    refine ⟨mem_biUnion hanc_t hw₀, fun hwB ↦ ?_⟩
    obtain ⟨x, hxt, hwx₁⟩ := mem_iUnion₂.mp hwB
    exact notMem_exactSeqBags_succ_of_mem_uniquePath S bfs i ht_star_prev
      (bfsSubtreeVerts_downward_closed bfs ht_prev hxt) (hpath_all x hxt) ⟨hw₀, hwn₁⟩ hwx₁
  have hwidth_star : X₁.ncard ≤ X₀.ncard := ncard_exactSeqBags_step_le S bfs i t_star
  have hX₀_split : X₀.ncard = (X₀ ∩ X₁).ncard + (X₀ \ X₁).ncard := by
    rw [← ncard_union_eq (disjoint_sdiff_self_right.mono_left inter_subset_right),
      inter_union_sdiff]
  have hX₁_split : X₁.ncard = (X₀ ∩ X₁).ncard + (X₁ \ X₀).ncard := by
    rw [inter_comm, ← ncard_union_eq (disjoint_sdiff_self_right.mono_left inter_subset_right),
      inter_union_sdiff]
  have hBA_le : (B \ A).ncard ≤ (A \ B).ncard := by
    have h1 : (B \ A).ncard ≤ (X₁ \ X₀).ncard := ncard_le_ncard hU_sub (Set.toFinite _)
    have h2 : (X₀ \ X₁).ncard ≤ (A \ B).ncard := ncard_le_ncard hW_sub (Set.toFinite _)
    omega
  have hA_split : A.ncard = (A ∩ B).ncard + (A \ B).ncard := by
    rw [← ncard_union_eq (disjoint_sdiff_self_right.mono_left inter_subset_right),
      inter_union_sdiff]
  have hB_split : B.ncard = (A ∩ B).ncard + (B \ A).ncard := by
    rw [inter_comm, ← ncard_union_eq (disjoint_sdiff_self_right.mono_left inter_subset_right),
      inter_union_sdiff]
  change B.ncard ≤ A.ncard
  omega

/-- Number of branching nodes on the root-to-$t$ path (excluding the root) in a strategy tree. -/
noncomputable def branchingCount {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (t : S.I) : ℕ := by
  classical
  exact ((S.hT.ancestorFinset S.r t).erase S.r |>.filter
    (fun s ↦ S.isBranching s = true)).card

/-- Explicit `Finset.card` formula for `branchingCount` under an arbitrary `[DecidableEq S.I]`. -/
theorem branchingCount_eq_card {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) [DecidableEq S.I] (t : S.I) :
    branchingCount S t =
      ((S.hT.ancestorFinset S.r t).erase S.r |>.filter
        (fun s ↦ S.isBranching s = true)).card := by
  unfold branchingCount
  congr 1
  ext s
  simp [IsTree.mem_ancestorFinset_iff]

/-- At the root node `S.r`, `branchingCount` equals `0`. -/
@[simp, grind =]
theorem branchingCount_root {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) : branchingCount S S.r = 0 := by
  classical
  rw [branchingCount_eq_card, S.hT.ancestorFinset_root, Finset.erase_singleton,
    Finset.filter_empty, Finset.card_empty]

/-- Step relation for `branchingCount` from a parent `p` to a child `c`. -/
theorem branchingCount_of_isChild {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) {p c : S.I} (hc : S.hT.IsChild S.r p c) :
    branchingCount S c = branchingCount S p + (if S.isBranching c = true then 1 else 0) := by
  classical
  rw [branchingCount_eq_card, branchingCount_eq_card]
  have hpar : S.hT.treeParent S.r c = p := S.hT.isAncestor_treeParent_of_isChild hc
  have hmem : (S.hT.ancestorFinset S.r c).erase S.r =
      insert c ((S.hT.ancestorFinset S.r p).erase S.r) := by
    ext x; simp only [Finset.mem_erase, IsTree.mem_ancestorFinset_iff, Finset.mem_insert]
    rw [S.hT.isAncestor_iff_eq_or_isAncestor_treeParent hc.ne_root, hpar]
    exact ⟨fun ⟨hxr, h⟩ ↦ h.elim Or.inl fun hxp ↦ Or.inr ⟨hxr, hxp⟩,
      fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ hc.ne_root, Or.inl heq⟩)
        fun ⟨hxr, hxp⟩ ↦ ⟨hxr, Or.inr hxp⟩⟩
  have hnotMem : c ∉ (S.hT.ancestorFinset S.r p).erase S.r := by
    simp only [Finset.mem_erase, IsTree.mem_ancestorFinset_iff, not_and]
    intro _ hcp
    have h1 := S.hT.vertexLength_le_of_isAncestor hcp
    have h2 := hc.vertexLength_eq
    omega
  rw [hmem, Finset.filter_insert]
  split_ifs with hbr
  · rw [Finset.card_insert_of_notMem (fun hm ↦ hnotMem (Finset.mem_of_mem_filter _ hm))]
  · rfl

/-- On any strategy tree `S : StrategyTree G k q`, `branchingCount S t ≤ q` for every node `t`. -/
theorem branchingCount_le_q {V : Type*} {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (t : S.I) : branchingCount S t ≤ q := by
  classical
  rw [branchingCount_eq_card]
  exact S.branching_count_le t

private theorem preTdNodeDepth_eq_ncard_pathBagUnion_of_mem {V : Type*} [Finite V]
    {G : SimpleGraph V} {k q : ℕ} (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r)
    {m : ℕ} (hm : m ≤ bfs.n) {t : S.I} (ht : t ∈ bfsSubtreeVerts bfs m) :
    preTdNodeDepth S.hT S.r (exactSeqBags S bfs m) t =
      (pathBagUnion S.hT S.r (exactSeqBags S bfs m) t).ncard := by
  classical
  have hPre := isPreTreeDecomp_exactSeq S bfs hm
  have hdown : ∀ ⦃x y : S.I⦄, y ∈ bfsSubtreeVerts bfs m → S.hT.IsAncestor S.r x y →
      x ∈ bfsSubtreeVerts bfs m :=
    fun _ _ hy hanc ↦ bfsSubtreeVerts_downward_closed bfs hy hanc
  have hex : ∀ ⦃u v : S.I⦄, u ∈ bfsSubtreeVerts bfs m → v ∈ bfsSubtreeVerts bfs m →
      S.T.Adj u v → IsExactEdge (loopClosure G) (exactSeqCones S bfs m) u v :=
    fun _ _ hu hv hadj ↦ isExactEdge_exactSeq S bfs hm hu hv hadj
  have hsum_eq := sum_nodePartBoundary_sdiff_eq_ncard_iUnion hPre hdown hex ht
  rw [preTdNodeDepth_eq_sum]
  have hlhs : (∑ s ∈ (S.hT.ancestorFinset S.r t).erase S.r,
      (exactSeqBags S bfs m s \ exactSeqBags S bfs m (S.hT.treeParent S.r s)).ncard) =
      ∑ s ∈ (S.hT.ancestorFinset S.r t).erase S.r,
        (nodePartBoundary (loopClosure G) S.hT S.r (exactSeqCones S bfs m) s \
          nodePartBoundary (loopClosure G) S.hT S.r (exactSeqCones S bfs m)
            (S.hT.treeParent S.r s)).ncard := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨hsr, hst⟩ := Finset.mem_erase.mp hs
    rw [IsTree.mem_ancestorFinset_iff] at hst
    have hs_mem : s ∈ bfsSubtreeVerts bfs m := hdown ht hst
    have hp_mem : S.hT.treeParent S.r s ∈ bfsSubtreeVerts bfs m :=
      hdown hs_mem (S.hT.treeParent_isAncestor hsr)
    rw [exactSeqBags_eq_nodePartBoundary S bfs hm hs_mem,
      exactSeqBags_eq_nodePartBoundary S bfs hm hp_mem]
  have hrhs : (⋃ s ∈ {s : S.I | S.hT.IsAncestor S.r s t},
      nodePartBoundary (loopClosure G) S.hT S.r (exactSeqCones S bfs m) s) =
      pathBagUnion S.hT S.r (exactSeqBags S bfs m) t := by
    unfold pathBagUnion
    exact Set.iUnion₂_congr fun s hst ↦
      (exactSeqBags_eq_nodePartBoundary S bfs hm (hdown ht hst)).symm
  rw [hlhs, hsum_eq, hrhs]

private theorem pathBagUnion_bounds {V : Type*} [Finite V] {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) :
    ∀ m ≤ bfs.n, ∀ t ∈ bfsSubtreeVerts bfs m,
      (pathBagUnion S.hT S.r (exactSeqBags S bfs m) t).ncard ≤
        preTdNodeDepth S.hT S.r S.bag t ∧
      (pathBagUnion S.hT S.r (exactSeqBags S bfs m) t).ncard ≤ branchingCount S t := by
  intro m; induction m with
  | zero =>
    intro _ t ht
    rw [bfsSubtreeVerts_zero, mem_singleton_iff] at ht
    subst ht
    have hemp : pathBagUnion S.hT S.r (exactSeqBags S bfs 0) S.r = ∅ := by
      ext v; simp [pathBagUnion, S.hT.isAncestor_root_iff, S.preTD.bag_root]
    rw [hemp, ncard_empty]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ m ih =>
    intro hm_le t ht_curr
    have hm_lt : m < bfs.n := Nat.lt_of_succ_le hm_le
    let i : Fin bfs.n := ⟨m, hm_lt⟩
    change t ∈ bfsSubtreeVerts bfs (i.val + 1) at ht_curr
    rw [bfsSubtreeVerts_succ] at ht_curr
    rcases ht_curr with ht_prev | ht_ch
    · obtain ⟨hd_prev, hb_prev⟩ := ih (le_of_lt hm_lt) t ht_prev
      have hstep := ncard_pathBagUnion_step_le_of_mem S bfs i ht_prev
      exact ⟨hstep.trans hd_prev, hstep.trans hb_prev⟩
    · have hsc : S.hT.IsChild S.r (bfs.equiv i) t := S.hT.mem_children_iff.mp ht_ch
      have hs_prev : bfs.equiv i ∈ bfsSubtreeVerts bfs i.val := s_mem_bfsSubtreeVerts bfs i
      obtain ⟨hd_s, hb_s⟩ := ih (le_of_lt hm_lt) (bfs.equiv i) hs_prev
      have hstep_s := ncard_pathBagUnion_step_le_of_mem S bfs i hs_prev
      have hsplit : pathBagUnion S.hT S.r (exactSeqBags S bfs (i.val + 1)) t =
          pathBagUnion S.hT S.r (exactSeqBags S bfs (i.val + 1)) (bfs.equiv i) ∪
            (exactSeqBags S bfs (i.val + 1) t \ exactSeqBags S bfs (i.val + 1) (bfs.equiv i)) := by
        ext v; simp only [pathBagUnion, mem_iUnion, mem_ofPred_eq, mem_union, mem_sdiff]
        have hpar : S.hT.treeParent S.r t = bfs.equiv i := S.hT.isAncestor_treeParent_of_isChild hsc
        constructor
        · rintro ⟨x, hxt, hvx⟩
          rcases (S.hT.isAncestor_iff_eq_or_isAncestor_treeParent hsc.ne_root).mp hxt with
            rfl | hxs
          · by_cases hvs : v ∈ exactSeqBags S bfs (i.val + 1) (bfs.equiv i)
            · exact Or.inl ⟨bfs.equiv i, S.hT.isAncestor_refl S.r _, hvs⟩
            · exact Or.inr ⟨hvx, hvs⟩
          · rw [hpar] at hxs; exact Or.inl ⟨x, hxs, hvx⟩
        · rintro (⟨x, hxs, hvx⟩ | ⟨hvt, _⟩)
          · exact ⟨x, S.hT.isAncestor_trans hxs hsc.isAncestor, hvx⟩
          · exact ⟨t, S.hT.isAncestor_refl S.r t, hvt⟩
      have hunion_le : (pathBagUnion S.hT S.r (exactSeqBags S bfs (i.val + 1)) t).ncard ≤
          (pathBagUnion S.hT S.r (exactSeqBags S bfs (i.val + 1)) (bfs.equiv i)).ncard +
            (exactSeqBags S bfs (i.val + 1) t \ exactSeqBags S bfs (i.val +
                1) (bfs.equiv i)).ncard :=
        by rw [hsplit]; exact ncard_union_le _ _
      have hsdiff_d :
          (exactSeqBags S bfs (i.val + 1) t \ exactSeqBags S bfs (i.val + 1) (bfs.equiv i)).ncard ≤
            (S.bag t \ S.bag (bfs.equiv i)).ncard :=
        ncard_le_ncard (exactSeqBags_child_sdiff_subset_initial S bfs i hsc) (Set.toFinite _)
      have hsdiff_b := ncard_sdiff_child_le_branching S bfs i hsc
      rw [preTdNodeDepth_of_isChild S.hT S.r S.bag hsc, branchingCount_of_isChild S hsc]
      change (pathBagUnion S.hT S.r (exactSeqBags S bfs i.val) (bfs.equiv i)).ncard ≤ _ at hd_s hb_s
      change (pathBagUnion S.hT S.r (exactSeqBags S bfs (i.val + 1)) t).ncard ≤ _ ∧
        (pathBagUnion S.hT S.r (exactSeqBags S bfs (i.val + 1)) t).ncard ≤ _
      exact ⟨by omega, by omega⟩

/-- Pointwise depth monotonicity along the BFS exactification sequence: at every step $m \le n_T$
and every node $t \in V(T_m)$, $\mathrm{dp}(t; \beta_m) \le \mathrm{dp}(t; \beta)$. -/
theorem preTdNodeDepth_exactSeqBags_le {V : Type*} [Finite V] {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} (hm : m ≤ bfs.n)
    {t : S.I} (ht : t ∈ bfsSubtreeVerts bfs m) :
    preTdNodeDepth S.hT S.r (exactSeqBags S bfs m) t ≤ preTdNodeDepth S.hT S.r S.bag t := by
  rw [preTdNodeDepth_eq_ncard_pathBagUnion_of_mem S bfs hm ht]
  exact (pathBagUnion_bounds S bfs m hm t ht).1

/-- Global depth monotonicity at the end of the BFS exactification sequence:
$\mathrm{dp}(T, r, \beta_{n_T}) \le \mathrm{dp}(T, r, \beta)$. -/
theorem preTdDepth_exactSeqBags_final_le {V : Type*} [Finite V] {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) :
    preTdDepth S.hT S.r (exactSeqBags S bfs bfs.n) ≤ preTdDepth S.hT S.r S.bag := by
  let _ : Finite S.I := S.finiteI
  have hfull := bfsSubtreeVerts_full bfs
  rw [preTdDepth_le_iff, hasPreTdDepthLe_iff]
  intro t
  rw [preTdDepth_def]
  exact (preTdNodeDepth_exactSeqBags_le S bfs le_rfl (hfull ▸ mem_univ t)).trans
    (le_ciSup (f := fun s : S.I ↦ preTdNodeDepth S.hT S.r S.bag s)
      (Set.toFinite _).bddAbove t)

/-- At step $n_T$, the exactified bag assignment `exactSeqBags S bfs bfs.n` satisfies
`HasPreTdDepthLe S.hT S.r (exactSeqBags S bfs bfs.n) q`. -/
theorem hasPreTdDepthLe_exactSeqBags_final {V : Type*} [Finite V] {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) :
    HasPreTdDepthLe S.hT S.r (exactSeqBags S bfs bfs.n) q := by
  have hfull := bfsSubtreeVerts_full bfs
  exact hasPreTdDepthLe_iff.mpr fun t ↦
    (preTdNodeDepth_exactSeqBags_le S bfs le_rfl (hfull ▸ mem_univ t)).trans
      (hasPreTdDepthLe_iff.mp S.depth_le t)

/-- Pointwise branching bound: at step $n_T$, every node's pre-tree depth is bounded by the number
of branching nodes on its root-to-node path. -/
theorem preTdNodeDepth_exactSeqBags_final_le_branching {V : Type*} [Finite V] {G : SimpleGraph V}
    {k q : ℕ} (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) (t : S.I) :
    preTdNodeDepth S.hT S.r (exactSeqBags S bfs bfs.n) t ≤ branchingCount S t := by
  have ht : t ∈ bfsSubtreeVerts bfs bfs.n := bfsSubtreeVerts_full bfs ▸ mem_univ t
  rw [preTdNodeDepth_eq_ncard_pathBagUnion_of_mem S bfs le_rfl ht]
  exact (pathBagUnion_bounds S bfs bfs.n le_rfl t ht).2

/-- Leaf branching bound on exactified depth: at step $n_T$, the pre-tree depth of
$(T, r, \beta_{n_T})$ is at most the maximum number of branching nodes on any root-to-leaf path.
-/
theorem preTdDepth_exactSeqBags_final_le_max_leaf_branching {V : Type*} [Finite V]
    {G : SimpleGraph V} {k q : ℕ} (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) :
    preTdDepth S.hT S.r (exactSeqBags S bfs bfs.n) ≤
      ⨆ ℓ : {ℓ : S.I // IsNonRootLeaf S.hT S.r ℓ}, branchingCount S ℓ.val := by
  classical
  let _ : Finite S.I := S.finiteI
  rw [preTdDepth_le_iff, hasPreTdDepthLe_iff]
  intro t
  have hpt := preTdNodeDepth_exactSeqBags_final_le_branching S bfs t
  let Desc : Finset S.I := (Set.toFinite (S.hT.sector S.r t)).toFinset
  have hne : Desc.Nonempty :=
    ⟨t, (Set.Finite.mem_toFinset _).mpr (S.hT.self_mem_sector S.r t)⟩
  obtain ⟨ℓ, hℓ_mem, hℓ_max⟩ := Desc.exists_max_image (S.T.vertexLength S.r) hne
  have hanc_tℓ : S.hT.IsAncestor S.r t ℓ :=
    S.hT.mem_sector_iff.mp ((Set.Finite.mem_toFinset _).mp hℓ_mem)
  by_cases hℓr : ℓ = S.r
  · subst hℓr
    obtain rfl : t = S.r := S.hT.isAncestor_root_iff.mp hanc_tℓ
    rw [preTdNodeDepth_root]
    exact Nat.zero_le _
  · have hleaf : IsNonRootLeaf S.hT S.r ℓ := by
      refine isNonRootLeaf_iff_forall_not_isChild.mpr ⟨hℓr, fun c hℓc ↦ ?_⟩
      have hc_mem : c ∈ Desc := (Set.Finite.mem_toFinset _).mpr
        (S.hT.mem_sector_iff.mpr (S.hT.isAncestor_trans hanc_tℓ hℓc.isAncestor))
      have hle := hℓ_max c hc_mem
      have hlen := hℓc.vertexLength_eq
      omega
    have hmono : branchingCount S t ≤ branchingCount S ℓ := by
      rw [branchingCount_eq_card, branchingCount_eq_card]
      refine Finset.card_le_card fun x hx ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_erase, IsTree.mem_ancestorFinset_iff] at hx ⊢
      exact ⟨⟨hx.1.1, S.hT.isAncestor_trans hx.1.2 hanc_tℓ⟩, hx.2⟩
    exact hpt.trans (hmono.trans
      (le_ciSup (f := fun x : {ℓ : S.I // IsNonRootLeaf S.hT S.r ℓ} ↦ branchingCount S x.val)
        (Set.toFinite _).bddAbove ⟨ℓ, hleaf⟩))

/-! ### 5. Exactness Theorem for Bounded-Depth Cops-and-Robber Games -/

/-- Exact pre-tree decomposition extraction: if the cop player wins $\mathrm{CR}^k_q(G^\circ)$ on
a finite simple graph $G$, then $G^\circ$ admits an exact pre-tree decomposition on `Fin n` with
bag sizes at most $k$ (width at most $k - 1$) and depth at most $q$. -/
theorem exists_isExactPreTreeDecomp_of_isEdgeCopWin_loopClosure {V : Type*} [Finite V]
    {G : SimpleGraph V} {k q : ℕ} (hwin : IsEdgeCopWin (loopClosure G) k q) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (r : Fin n)
      (β_bag : Fin n → Set V) (γ : Fin n → Fin n → Set (Sym2 V)),
      IsExactPreTreeDecomp (loopClosure G) hT r β_bag γ ∧
        HasPreTdWidthLe β_bag k ∧
        HasPreTdDepthLe hT r β_bag q := by
  obtain ⟨S⟩ := StrategyTree.of_isEdgeCopWin hwin
  let _ : Finite S.I := S.finiteI
  let bfs := BfsOrder.ofFinite S.hT S.r
  let iso : S.T.comap bfs.equiv ≃g S.T :=
    { toEquiv := bfs.equiv, map_rel_iff' := Iff.rfl }
  exact ⟨bfs.n, S.T.comap bfs.equiv, iso.isTree_iff.mpr S.hT, bfs.equiv.symm S.r,
    exactSeqBags S bfs bfs.n ∘ iso,
    fun s₁ s₂ ↦ exactSeqCones S bfs bfs.n (iso s₁) (iso s₂),
    (isExactPreTreeDecomp_exactSeq_final S bfs).comap_treeIso iso,
    (hasPreTdWidthLe_exactSeqBags S bfs le_rfl).comap iso,
    (hasPreTdDepthLe_exactSeqBags_final S bfs).comap_treeIso iso⟩

/-- Exactness theorem for bounded-depth treewidth: if the cop player wins
$\mathrm{CR}^k_q(G^\circ)$ on a finite simple graph $G$, then $G$ admits a tree decomposition of
width at most $k - 1$ (bag sizes at most $k$) and depth at most $q$
(`G.HasBoundedDepthTreewidth k q`). -/
theorem hasBoundedDepthTreewidth_of_isEdgeCopWin_loopClosure {V : Type*} [Finite V]
    {G : SimpleGraph V} {k q : ℕ} (hwin : IsEdgeCopWin (loopClosure G) k q) :
    G.HasBoundedDepthTreewidth k q := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hv := (isEdgeCopWin_loopClosure_iff_isVertexPlacementCopWin G 0 q).mp hwin
    exact G.hasBoundedDepthTreewidth_zero_left_iff.mpr
      ((G.isVertexPlacementCopWin_zero_left_iff).mp hv)
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · have hv := (isEdgeCopWin_loopClosure_iff_isVertexPlacementCopWin G k 0).mp hwin
      exact G.hasBoundedDepthTreewidth_zero_right_iff.mpr
        ((G.isVertexPlacementCopWin_zero_right_iff).mp hv)
    · exact (hasBoundedDepthTreewidth_iff_exists_isExactPreTreeDecomp hk hq).mpr
        (exists_isExactPreTreeDecomp_of_isEdgeCopWin_loopClosure hwin)

end SimpleGraph.PlacementCopRobber
