/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlacementCopRobber.ExactnessSteps

/-!
# Pointwise and Global Width Monotonicity for Exactification

Following Adler and Fluck (2024), this module proves that at every breadth-first step of the
exactification sequence $(T, r, \beta_m, \gamma_m)_{0 \le m \le n_T}$ for a strategy tree
$(T, r, \beta, \gamma)$ of $\mathrm{CR}^k_q(G^\circ)$, the bag size $|\beta_m(t)|$ is
non-increasing at every tree node $t \in V(T)$. Consequently, every intermediate and final pre-tree
decomposition has width at most that of the initial strategy tree, and retains the uniform bag-size
bound `HasPreTdWidthLe ... k`, formalized over universe-polymorphic carrier types under standard
Lean axioms.

## Main declarations

* `SimpleGraph.PlacementCopRobber.ncard_exactSeqBags_step_le`: pointwise step monotonicity
  $|\beta_{i+1}(t)| \le |\beta_i(t)|$ for every step $i < n_T$ and every node $t \in V(T)$.
* `SimpleGraph.PlacementCopRobber.ncard_exactSeqBags_le_initial`: pointwise bound
  $|\beta_m(t)| \le |\beta(t)|$ for all $m \le n_T$ and $t \in V(T)$.
* `SimpleGraph.PlacementCopRobber.preTdWidth_exactSeqBags_le`: global width bound
  $\mathrm{wd}(T, r, \beta_m, \gamma_m) \le \mathrm{wd}(T, r, \beta, \gamma)$ for all
  $m \le n_T$.
* `SimpleGraph.PlacementCopRobber.hasPreTdWidthLe_exactSeqBags`: preservation of
  `HasPreTdWidthLe` across all BFS steps $m \le n_T$.
-/

public section

namespace SimpleGraph.PlacementCopRobber

open Set SimpleGraph
open scoped Graph Sym2

private theorem extend_eq_of_parts_eq {α : Type*} {A : Set α} (P : SetPartition A)
    (i : Fin P.size) (F₁ F₂ : Set α)
    (hself : (P.parts i ∪ F₁) ∩ A = (P.parts i ∪ F₂) ∩ A)
    (hne : ∀ j : Fin P.size, j ≠ i → P.parts j \ F₁ = P.parts j \ F₂) :
    P.extend i F₁ = P.extend i F₂ := by
  classical
  refine SetPartition.ext_of_size_eq rfl fun j ↦ ?_
  let j' : Fin P.size := j
  change (if j' = i then (P.parts i ∪ F₁) ∩ A else P.parts j' \ F₁) =
    if j' = i then (P.parts i ∪ F₂) ∩ A else P.parts j' \ F₂
  by_cases hj : j' = i
  · simp [hj, hself]
  · simp [hj, hne j' hj]

private theorem extend_extend_eq_self {α : Type*} {A : Set α} (P : SetPartition A)
    (i₁ i₂ : Fin P.size) (F₁ F₂ : Set α)
    (hself : ((P.extend i₁ F₁).parts i₂ ∪ F₂) ∩ A = P.parts i₂)
    (hne : ∀ j : Fin P.size, j ≠ i₂ → (P.extend i₁ F₁).parts j \ F₂ = P.parts j) :
    (P.extend i₁ F₁).extend i₂ F₂ = P := by
  classical
  refine SetPartition.ext_of_size_eq rfl fun j ↦ ?_
  let j' : Fin P.size := j
  change (if j' = i₂ then ((P.extend i₁ F₁).parts i₂ ∪ F₂) ∩ A
      else (P.extend i₁ F₁).parts j' \ F₂) = P.parts j'
  by_cases hj : j' = i₂
  · simp [hj, hself]
  · simp [hj, hne j' hj]

/-- Pointwise step monotonicity of bag sizes along the BFS exactification sequence: for every
step $i < n_T$ and every node $t \in V(T)$, $|\beta_{i+1}(t)| \le |\beta_i(t)|$. -/
theorem ncard_exactSeqBags_step_le {V : Type*} [Finite V] {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) (i : Fin bfs.n) (t : S.I) :
    (exactSeqBags S bfs (i.val + 1) t).ncard ≤ (exactSeqBags S bfs i.val t).ncard := by
  classical
  let _ : Finite S.I := S.finiteI
  let γ₀ := exactSeqCones S bfs i.val
  let γ₁ := exactSeqCones S bfs (i.val + 1)
  have hPre₀ : IsPreTreeDecomp (loopClosure G) S.hT S.r (exactSeqBags S bfs i.val) γ₀ :=
    isPreTreeDecomp_exactSeq S bfs (le_of_lt i.isLt)
  have hPre₁ : IsPreTreeDecomp (loopClosure G) S.hT S.r (exactSeqBags S bfs (i.val + 1)) γ₁ :=
    isPreTreeDecomp_exactSeq S bfs (Nat.succ_le_of_lt i.isLt)
  let s := bfs.equiv i
  by_cases hch_emp : S.hT.children S.r s = ∅
  · rw [exactSeqBags_succ S bfs i, exactStepBags_of_children_empty G bfs i hch_emp]
  · by_cases ht_curr : t ∈ bfsSubtreeVerts bfs (i.val + 1)
    · rw [exactSeqBags_eq_nodePartBoundary S bfs (Nat.succ_le_of_lt i.isLt) ht_curr]
      change (nodePartBoundary (loopClosure G) S.hT S.r γ₁ t).ncard ≤
        (exactSeqBags S bfs i.val t).ncard
      let F_fam := optStepChoice G S.hT S.r γ₀ s
      have hvalid : IsStepChoice G S.hT S.r γ₀ s F_fam :=
        optStepChoice_valid G S.hT S.r γ₀ s
      have hval := isStepChoice_iff.mp hvalid
      let F := stepUnion S.hT S.r s F_fam
      have hFE : F ⊆ E(loopClosure G) := hvalid.stepUnion_subset_edgeSet
      have hγ₁_eq : γ₁ = exactStepCones G bfs i γ₀ := exactSeqCones_succ S bfs i
      have hγ₁_s : ∀ u, S.T.Adj s u → γ₁ s u = candConesAt S.hT S.r s γ₀ F_fam u := by
        intro u hadj; rw [hγ₁_eq]; exact exactStepCones_s G bfs i hch_emp γ₀ hadj
      have hcand_s : (nodePartBoundary (loopClosure G) S.hT S.r γ₁ s).ncard =
          candBoundaryCard G S.hT S.r γ₀ s F_fam := by
        rw [nodePartBoundary_eq_biUnion, candBoundaryCard_def]
        exact congrArg Set.ncard (Set.iUnion₂_congr fun u hu ↦ by rw [hγ₁_s u hu])
      by_cases hts : t = s
      · subst hts
        rw [hcand_s]
        have hle_emp := optStepChoice_boundary_le G S.hT S.r γ₀ s
          (isStepChoice_empty G S.hT S.r γ₀ s)
        have hemp_eq : candBoundaryCard G S.hT S.r γ₀ s (fun _ ↦ ∅) =
            (nodePartBoundary (loopClosure G) S.hT S.r γ₀ s).ncard := by
          rw [candBoundaryCard_def, nodePartBoundary_eq_biUnion]
          exact congrArg Set.ncard (Set.iUnion₂_congr fun u _ ↦ by rw [candConesAt_empty])
        rw [hemp_eq] at hle_emp
        exact hle_emp.trans (ncard_le_ncard (hPre₀.boundary_subset s) (Set.toFinite _))
      · rw [bfsSubtreeVerts_succ] at ht_curr
        rcases ht_curr with ht_prev | ht_ch
        · -- Case $t \in V(T_i) \setminus \{s_i\}$: push submodularity along geodesic to $s_i$
          rw [exactSeqBags_eq_nodePartBoundary S bfs (le_of_lt i.isLt) ht_prev]
          change (nodePartBoundary (loopClosure G) S.hT S.r γ₁ t).ncard ≤
            (nodePartBoundary (loopClosure G) S.hT S.r γ₀ t).ncard
          by_contra hgt
          push Not at hgt
          let x₁ := S.hT.treeParent s t
          have htx₁ : S.T.Adj t x₁ := (S.hT.adj_treeParent hts).symm
          have hx₁_prev : x₁ ∈ bfsSubtreeVerts bfs i.val :=
            mem_uniquePath_bfsSubtreeVerts bfs (s_mem_bfsSubtreeVerts bfs i) ht_prev
              (S.hT.treeParent_isAncestor hts)
          have hγ₁_prev_par : ∀ u ∈ bfsSubtreeVerts bfs i.val, u ≠ s →
              γ₁ u (S.hT.treeParent s u) = γ₀ u (S.hT.treeParent s u) ∪ F := by
            intro u hu hus; rw [hγ₁_eq]
            exact exactStepCones_prev_par G bfs i hch_emp γ₀ hu hus
          have hγ₁_prev_other : ∀ u ∈ bfsSubtreeVerts bfs i.val, u ≠ s →
              ∀ w, S.T.Adj u w → w ≠ S.hT.treeParent s u → γ₁ u w = γ₀ u w \ F := by
            intro u hu hus w hadj hw; rw [hγ₁_eq]
            exact exactStepCones_prev_other G bfs i hch_emp γ₀ hu hus hadj hw
          have hγ₁_away : ∀ p c : S.I, p ∈ bfsSubtreeVerts bfs i.val →
              c ∈ bfsSubtreeVerts bfs i.val → S.hT.IsChild s p c → γ₁ p c = γ₀ p c \ F := by
            intro p c hp hc hspc
            by_cases hps : p = s
            · subst hps
              have hs := hγ₁_s c hspc.adj
              have hnc : ¬ S.hT.IsChild S.r s c :=
                fun hrc ↦ child_notMem_bfsSubtreeVerts bfs le_rfl hrc hc
              rwa [candConesAt_of_not_isChild hnc] at hs
            · exact hγ₁_prev_other p hp hps c hspc.adj
                (fun hceq ↦ treeParent_notMem_children S.hT hps
                  (hceq ▸ S.hT.mem_children_iff.mpr hspc))
          let Y := γ₀ t x₁
          let F' := F \ Y
          have hF'_sub_F : F' ⊆ F := sdiff_subset
          have hx₁t_child : S.hT.IsChild s x₁ t := S.hT.isChild_treeParent hts
          have hX₀_eq : γ₁ x₁ t = (E(loopClosure G) \ Y) \ F := by
            rw [hγ₁_away x₁ t hx₁_prev ht_prev hx₁t_child,
              hPre₀.cone_eq_sdiff_of_isExactEdge htx₁
                (isExactEdge_exactSeq S bfs (le_of_lt i.isLt) ht_prev hx₁_prev htx₁)]
          let Pt₀ := nodeEdgePartition (loopClosure G) S.hT S.r γ₀ t (hPre₀.node_partition t)
          let idx_tx₁ :=
            nodeEdgePartitionIdx (loopClosure G) S.hT S.r γ₀ t (hPre₀.node_partition t) htx₁
          let Px₁ := nodeEdgePartition (loopClosure G) S.hT S.r γ₁ x₁ (hPre₁.node_partition x₁)
          let idx_x₁t := nodeEdgePartitionIdx (loopClosure G) S.hT S.r γ₁ x₁
            (hPre₁.node_partition x₁) htx₁.symm
          have hPt_ext :
              partWidth (loopClosure G)
                (Pt₀.extend idx_tx₁ (E(loopClosure G) \ Px₁.parts idx_x₁t)) =
                (nodePartBoundary (loopClosure G) S.hT S.r γ₁ t).ncard := by
            rw [nodeEdgePartition_parts_idx]
            refine partWidth_extend_nodeEdgePartition (loopClosure G) S.hT S.r
              (hPre₀.node_partition t) htx₁ (E(loopClosure G) \ γ₁ x₁ t) ?_ ?_
            · rw [hγ₁_prev_par t ht_prev hts, hX₀_eq]
              have hYE : Y ⊆ E(loopClosure G) := hPre₀.cone_subset_edgeSet htx₁
              ext e; simp only [mem_union, mem_inter_iff, mem_sdiff, Y]
              exact ⟨fun h ↦ h.elim (fun hy ↦ ⟨Or.inl hy, hYE hy⟩)
                  fun hf ↦ ⟨Or.inr ⟨hFE hf, fun hnf ↦ hnf.2 hf⟩, hFE hf⟩,
                fun ⟨h, heE⟩ ↦ h.elim Or.inl fun ⟨_, hnn⟩ ↦
                  Classical.byCases Or.inl fun hny ↦
                    Or.inr (Classical.byContradiction fun hnf ↦ hnn ⟨⟨heE, hny⟩, hnf⟩)⟩
            · intro w hadj hwx₁
              rw [hγ₁_prev_other t ht_prev hts w hadj hwx₁, hX₀_eq]
              have hdisjY : Disjoint (γ₀ t w) Y :=
                (hPre₀.node_partition t).disjoint_of_adj_ne hadj htx₁ hwx₁
              have hwE : γ₀ t w ⊆ E(loopClosure G) := hPre₀.cone_subset_edgeSet hadj
              ext e; simp only [mem_sdiff]
              exact ⟨fun ⟨hew, hnf⟩ ↦ ⟨hew, fun ⟨_, hnn⟩ ↦ hnn ⟨⟨hwE hew,
                  Set.disjoint_left.mp hdisjY hew⟩, hnf⟩⟩,
                fun ⟨hew, hnn⟩ ↦ ⟨hew, fun hf ↦ hnn ⟨hwE hew, fun h ↦ h.2 hf⟩⟩⟩
          have hPx₁_ext_eq :
              Px₁.extend idx_x₁t (E(loopClosure G) \ Pt₀.parts idx_tx₁) =
                Px₁.extend idx_x₁t F' := by
            rw [nodeEdgePartition_parts_idx]
            refine extend_eq_of_parts_eq Px₁ idx_x₁t (E(loopClosure G) \ Y) F' ?_ ?_
            · rw [nodeEdgePartition_parts_idx, hX₀_eq]
              ext e; simp only [mem_inter_iff, mem_union, mem_sdiff, F']
              exact ⟨fun ⟨h, heE⟩ ↦ ⟨h.elim (fun hx ↦ Or.inl hx)
                  fun ⟨_, hny⟩ ↦ Classical.byCases
                    (fun hf : e ∈ F ↦ Or.inr ⟨hf, hny⟩)
                    (fun hnf ↦ Or.inl ⟨⟨heE, hny⟩, hnf⟩), heE⟩,
                fun ⟨h, heE⟩ ↦ ⟨h.elim (fun hx ↦ Or.inr hx.1)
                  fun ⟨_, hny⟩ ↦ Or.inr ⟨heE, hny⟩, heE⟩⟩
            · intro j hj
              have hdisjX₀ : Disjoint (Px₁.parts j) (γ₁ x₁ t) := by
                have h := Px₁.disjoint_parts hj
                rwa [nodeEdgePartition_parts_idx] at h
              have hjE : Px₁.parts j ⊆ E(loopClosure G) := Px₁.parts_subset j
              ext e; simp only [mem_sdiff, F']
              refine ⟨fun ⟨hej, hn⟩ ↦ ⟨hej, fun ⟨_, hny⟩ ↦ hn ⟨hjE hej, hny⟩⟩,
                fun ⟨hej, hn⟩ ↦ ⟨hej, fun ⟨_, hny⟩ ↦ hn ⟨?_, hny⟩⟩⟩
              by_contra hnf
              exact Set.disjoint_left.mp hdisjX₀ hej (hX₀_eq ▸ ⟨⟨hjE hej, hny⟩, hnf⟩)
          have hx₁_strict : partWidth (loopClosure G) (Px₁.extend idx_x₁t F') <
              partWidth (loopClosure G) Px₁ := by
            have hsub := partWidth_add_partWidth_extend_le (loopClosure G) Pt₀ Px₁ idx_tx₁ idx_x₁t
            rw [hPt_ext, hPx₁_ext_eq] at hsub
            have hwPt₀ : partWidth (loopClosure G) Pt₀ =
                (nodePartBoundary (loopClosure G) S.hT S.r γ₀ t).ncard :=
              partWidth_nodeEdgePartition (loopClosure G) S.hT S.r γ₀ t _
            rw [hwPt₀] at hsub
            omega
          -- Propagate strict inequality along `(T, s)` from `x₁` down to `s`
          have hpush : ∀ d : ℕ, ∀ x u : S.I,
              S.T.vertexLength s x = d →
              x ∈ bfsSubtreeVerts bfs i.val → u ∈ bfsSubtreeVerts bfs i.val →
              S.hT.IsChild s x u →
              (∀ hex_adj : S.T.Adj x u,
                partWidth (loopClosure G)
                  ((nodeEdgePartition (loopClosure G) S.hT S.r γ₁ x
                    (hPre₁.node_partition x)).extend
                    (nodeEdgePartitionIdx (loopClosure G) S.hT S.r γ₁ x
                      (hPre₁.node_partition x) hex_adj) F') <
                partWidth (loopClosure G)
                  (nodeEdgePartition (loopClosure G) S.hT S.r γ₁ x
                    (hPre₁.node_partition x))) →
              ∃ (v : S.I) (hsv : S.hT.IsChild s s v), v ∈ bfsSubtreeVerts bfs i.val ∧
                partWidth (loopClosure G)
                  ((nodeEdgePartition (loopClosure G) S.hT S.r γ₁ s
                    (hPre₁.node_partition s)).extend
                    (nodeEdgePartitionIdx (loopClosure G) S.hT S.r γ₁ s
                      (hPre₁.node_partition s) hsv.adj) F') <
                partWidth (loopClosure G)
                  (nodeEdgePartition (loopClosure G) S.hT S.r γ₁ s
                    (hPre₁.node_partition s)) := by
            intro d; induction d with
            | zero =>
              intro x u hx _ hu hsxu hlt
              have hxs : x = s := S.hT.vertexLength_eq_zero_iff.mp hx
              subst hxs
              exact ⟨u, hsxu, hu, hlt hsxu.adj⟩
            | succ d ih =>
              intro x u hx hx_in hu_in hsxu hlt
              have hxs : x ≠ s := fun h ↦ by simp [h] at hx
              let p := S.hT.treeParent s x
              have hspx : S.hT.IsChild s p x := S.hT.isChild_treeParent hxs
              have hp_in : p ∈ bfsSubtreeVerts bfs i.val :=
                mem_uniquePath_bfsSubtreeVerts bfs (s_mem_bfsSubtreeVerts bfs i) hx_in
                  hspx.isAncestor
              have hpu : p ≠ u := fun hpu ↦ by
                have h1' := hspx.vertexLength_eq; have h2' := hsxu.vertexLength_eq
                rw [hpu] at h1'; omega
              let Px := nodeEdgePartition (loopClosure G) S.hT S.r γ₁ x (hPre₁.node_partition x)
              let idx_xu := nodeEdgePartitionIdx (loopClosure G) S.hT S.r γ₁ x
                (hPre₁.node_partition x) hsxu.adj
              let Pstar := Px.extend idx_xu F'
              let idx_xp := nodeEdgePartitionIdx (loopClosure G) S.hT S.r γ₁ x
                (hPre₁.node_partition x) hspx.adj.symm
              let Pp := nodeEdgePartition (loopClosure G) S.hT S.r γ₁ p (hPre₁.node_partition p)
              let idx_px := nodeEdgePartitionIdx (loopClosure G) S.hT S.r γ₁ p
                (hPre₁.node_partition p) hspx.adj
              have hidx_ne : idx_xp ≠ idx_xu :=
                nodeEdgePartitionIdx_ne_of_ne (loopClosure G) S.hT S.r γ₁ x
                  (hPre₁.node_partition x) hspx.adj.symm hsxu.adj hpu
              have hZ_eq : γ₁ x p = γ₀ x p ∪ F := hγ₁_prev_par x hx_in hxs
              have hF'_sub_Z : F' ⊆ γ₁ x p := hZ_eq ▸ hF'_sub_F.trans subset_union_right
              have hx_prev_curr : x ∈ bfsSubtreeVerts bfs (i.val + 1) :=
                bfsSubtreeVerts_mono bfs (Nat.le_succ _) hx_in
              have hp_prev_curr : p ∈ bfsSubtreeVerts bfs (i.val + 1) :=
                bfsSubtreeVerts_mono bfs (Nat.le_succ _) hp_in
              have hex_px₁ : IsExactEdge (loopClosure G) γ₁ p x :=
                isExactEdge_exactSeq S bfs (Nat.succ_le_of_lt i.isLt) hp_prev_curr hx_prev_curr
                  hspx.adj
              have hZ_sdiff : γ₁ x p = E(loopClosure G) \ γ₁ p x :=
                hPre₁.cone_eq_sdiff_of_isExactEdge hspx.adj hex_px₁
              have hPstar_xp : Pstar.parts idx_xp = γ₁ x p \ F' := by
                change (Px.extend idx_xu F').parts idx_xp = _
                rw [SetPartition.extend_parts_ne _ _ _ _ hidx_ne, nodeEdgePartition_parts_idx]
              have hPstar_back :
                  Pstar.extend idx_xp (E(loopClosure G) \ Pp.parts idx_px) = Px := by
                rw [nodeEdgePartition_parts_idx, ← hZ_sdiff]
                refine extend_extend_eq_self Px idx_xu idx_xp F' (γ₁ x p) ?_ ?_
                · change (Pstar.parts idx_xp ∪ γ₁ x p) ∩ E(loopClosure G) = Px.parts idx_xp
                  rw [hPstar_xp, union_eq_right.mpr sdiff_subset,
                    inter_eq_left.mpr (hPre₁.cone_subset_edgeSet hspx.adj.symm)]
                  exact (nodeEdgePartition_parts_idx (loopClosure G) S.hT S.r γ₁ x
                    (hPre₁.node_partition x) hspx.adj.symm).symm
                · intro j hj_xp
                  have hdisjZ : Disjoint (Px.parts j) (γ₁ x p) := by
                    have h := Px.disjoint_parts hj_xp
                    rwa [nodeEdgePartition_parts_idx] at h
                  by_cases hj_xu : j = idx_xu
                  · subst hj_xu
                    rw [SetPartition.extend_parts_self]
                    ext e; simp only [mem_sdiff, mem_inter_iff, mem_union]
                    exact ⟨fun ⟨⟨h, _⟩, hnz⟩ ↦ h.resolve_right fun hf' ↦ hnz (hF'_sub_Z hf'),
                      fun hexu ↦ ⟨⟨Or.inl hexu, Px.parts_subset idx_xu hexu⟩,
                        Set.disjoint_left.mp hdisjZ hexu⟩⟩
                  · rw [SetPartition.extend_parts_ne Px idx_xu j F' hj_xu, sdiff_sdiff_left,
                      union_eq_right.mpr hF'_sub_Z, sdiff_eq_left.mpr hdisjZ]
              have hPp_fwd : Pp.extend idx_px (E(loopClosure G) \ Pstar.parts idx_xp) =
                  Pp.extend idx_px F' := by
                rw [hPstar_xp, hZ_sdiff]
                have hX_sub : γ₁ p x ⊆ E(loopClosure G) := hPre₁.cone_subset_edgeSet hspx.adj
                have hF'_E : F' ⊆ E(loopClosure G) := hF'_sub_F.trans hFE
                have hcomp_eq :
                    E(loopClosure G) \ ((E(loopClosure G) \ γ₁ p x) \ F') = γ₁ p x ∪ F' := by
                  ext e; simp only [mem_sdiff, mem_union]
                  exact ⟨fun ⟨heE, h⟩ ↦ Classical.byCases Or.inl fun hnx ↦
                      Or.inr (Classical.byContradiction fun hnf ↦ h ⟨⟨heE, hnx⟩, hnf⟩),
                    fun h ↦ h.elim (fun hx ↦ ⟨hX_sub hx, fun h' ↦ h'.1.2 hx⟩)
                      fun hf ↦ ⟨hF'_E hf, fun h' ↦ h'.2 hf⟩⟩
                rw [hcomp_eq]
                refine extend_eq_of_parts_eq Pp idx_px (γ₁ p x ∪ F') F' ?_ ?_
                · rw [nodeEdgePartition_parts_idx]
                  ext e; simp
                · intro j hj
                  have hdisjX : Disjoint (Pp.parts j) (γ₁ p x) := by
                    have h := Pp.disjoint_parts hj
                    rwa [nodeEdgePartition_parts_idx] at h
                  rw [← sdiff_sdiff_left, sdiff_eq_left.mpr hdisjX]
              have hp_lt : partWidth (loopClosure G) (Pp.extend idx_px F') <
                  partWidth (loopClosure G) Pp := by
                have hsub :=
                  partWidth_add_partWidth_extend_le (loopClosure G) Pstar Pp idx_xp idx_px
                rw [hPstar_back, hPp_fwd] at hsub
                have hx_lt : partWidth (loopClosure G) Pstar < partWidth (loopClosure G) Px :=
                  hlt hsxu.adj
                omega
              have hlen_p : S.T.vertexLength s p + 1 = S.T.vertexLength s x :=
                S.hT.vertexLength_treeParent_add_one hxs
              exact ih p x (by omega) hp_in hx_in hspx fun _ ↦ hp_lt
          obtain ⟨v, hsv, hv_prev, hs_strict⟩ :=
            hpush (S.T.vertexLength s x₁) x₁ t rfl hx₁_prev ht_prev hx₁t_child
              fun _ ↦ hx₁_strict
          have hnv_ch : ¬ S.hT.IsChild S.r s v :=
            fun hrc ↦ child_notMem_bfsSubtreeVerts bfs le_rfl hrc hv_prev
          have hpath_ts_snd : (S.hT.uniquePath t s).snd = x₁ := by
            have hts_nn : ¬ (S.hT.uniquePath t s).Nil := Walk.not_nil_of_ne hts
            have hadj_snd : S.T.Adj (S.hT.uniquePath t s).snd t :=
              ((S.hT.uniquePath t s).adj_snd hts_nn).symm
            have hmem_snd : (S.hT.uniquePath t s).snd ∈ (S.hT.uniquePath s t).support := by
              rw [← S.hT.uniquePath_reverse t s, Walk.support_reverse, List.mem_reverse]
              exact (S.hT.uniquePath t s).getVert_mem_support 1
            exact (S.hT.isAncestor_treeParent_of_isChild ⟨hadj_snd, hmem_snd⟩).symm
          have hv_eq_par : v = S.hT.treeParent S.r s := by
            rcases (S.hT.adj_iff_isChild_or_isChild (o := S.r)).mp hsv.adj with hsc | hvs
            · exact (hnv_ch hsc).elim
            · exact (S.hT.isAncestor_treeParent_of_isChild hvs).symm
          have hv_pen : (S.hT.uniquePath t s).penultimate = v := by
            let pen := (S.hT.uniquePath t s).penultimate
            have hadj_pen : S.T.Adj s pen :=
              ((S.hT.uniquePath t s).adj_penultimate (Walk.not_nil_of_ne hts)).symm
            have hpen_prev : pen ∈ bfsSubtreeVerts bfs i.val :=
              mem_uniquePath_bfsSubtreeVerts bfs ht_prev (s_mem_bfsSubtreeVerts bfs i)
                ((S.hT.uniquePath t s).getVert_mem_support _)
            have hnpen_ch : ¬ S.hT.IsChild S.r s pen :=
              fun hrc ↦ child_notMem_bfsSubtreeVerts bfs le_rfl hrc hpen_prev
            rcases (S.hT.adj_iff_isChild_or_isChild (o := S.r)).mp hadj_pen with hsc | hpens
            · exact (hnpen_ch hsc).elim
            · exact (S.hT.isAncestor_treeParent_of_isChild hpens).symm.trans hv_eq_par.symm
          have hex_ts : ∀ ⦃a b : S.I⦄, s(a, b) ∈ (S.hT.uniquePath t s).edges →
              IsExactEdge (loopClosure G) γ₀ a b := fun a b hab ↦
            isExactEdge_exactSeq S bfs (le_of_lt i.isLt)
              (mem_uniquePath_bfsSubtreeVerts bfs ht_prev (s_mem_bfsSubtreeVerts bfs i)
                (Walk.fst_mem_support_of_mem_edges _ hab))
              (mem_uniquePath_bfsSubtreeVerts bfs ht_prev (s_mem_bfsSubtreeVerts bfs i)
                (Walk.snd_mem_support_of_mem_edges _ hab))
              (Walk.adj_of_mem_edges _ hab)
          have hvs_sub_Y : γ₀ v s ⊆ Y := by
            have h := cone_penultimate_subset_cone_snd_of_isPath hPre₀
              (S.hT.uniquePath_isPath t s) hts hex_ts
            rwa [hv_pen, hpath_ts_snd] at h
          have hF'_sub_sv : F' ⊆ γ₀ s v := by
            have hex_sv := isExactEdge_iff.mp
              (isExactEdge_exactSeq S bfs (le_of_lt i.isLt) (s_mem_bfsSubtreeVerts bfs i) hv_prev
                hsv.adj)
            intro e ⟨heF, hnY⟩
            have heU : e ∈ γ₀ s v ∪ γ₀ v s := hex_sv ▸ hFE heF
            exact heU.resolve_right fun hvs ↦ hnY (hvs_sub_Y hvs)
          let F_hat : S.I → Set (Sym2 V) := fun c ↦ F_fam c \ F'
          have hvalid_hat : IsStepChoice G S.hT S.r γ₀ s F_hat :=
            isStepChoice_iff.mpr
              ⟨fun c hc ↦ by simp [F_hat, hval.1 c hc],
                fun c hc ↦ sdiff_subset.trans (hval.2.1 c hc),
                fun _ hc₁ _ hc₂ hne ↦
                  (hval.2.2 hc₁ hc₂ hne).mono sdiff_subset sdiff_subset⟩
          have hF_hat_union : stepUnion S.hT S.r s F_hat = F \ F' := by
            change stepUnion S.hT S.r s F_hat = stepUnion S.hT S.r s F_fam \ F'
            rw [stepUnion_def, stepUnion_def]
            ext e; simp only [mem_iUnion, mem_sdiff, F_hat, exists_prop]
            exact ⟨fun ⟨c, hc, hec, hnf'⟩ ↦ ⟨⟨c, hc, hec⟩, hnf'⟩,
              fun ⟨⟨c, hc, hec⟩, hnf'⟩ ↦ ⟨c, hc, hec, hnf'⟩⟩
          let γ_hat : S.I → S.I → Set (Sym2 V) := fun a b ↦
            if a = s then candConesAt S.hT S.r s γ₀ F_hat b else γ₁ a b
          have hext_s : partWidth (loopClosure G)
              ((nodeEdgePartition (loopClosure G) S.hT S.r γ₁ s
                (hPre₁.node_partition s)).extend
                (nodeEdgePartitionIdx (loopClosure G) S.hT S.r γ₁ s
                  (hPre₁.node_partition s) hsv.adj) F') =
              candBoundaryCard G S.hT S.r γ₀ s F_hat := by
            rw [partWidth_extend_nodeEdgePartition (loopClosure G) S.hT S.r (γ' := γ_hat)
              (hPre₁.node_partition s) hsv.adj F' ?_ ?_,
              nodePartBoundary_eq_biUnion, candBoundaryCard_def]
            · exact congrArg Set.ncard (Set.iUnion₂_congr fun u _ ↦ by simp [γ_hat])
            · simp only [γ_hat, ↓reduceIte, candConesAt_of_not_isChild hnv_ch, hF_hat_union,
                hγ₁_s v hsv.adj]
              ext e; simp only [mem_sdiff, mem_inter_iff, mem_union]
              exact ⟨fun ⟨he0, hn⟩ ↦ ⟨Classical.byCases
                  (fun hf' : e ∈ F' ↦ Or.inr hf')
                  (fun hnf' ↦ Or.inl ⟨he0, fun hf ↦ hn ⟨hf, hnf'⟩⟩),
                  hPre₀.cone_subset_edgeSet hsv.adj he0⟩,
                fun ⟨h, _⟩ ↦ h.elim (fun ⟨he0, hnf⟩ ↦ ⟨he0, fun h' ↦ hnf h'.1⟩)
                  fun hf' ↦ ⟨hF'_sub_sv hf', fun h' ↦ h'.2 hf'⟩⟩
            · intro w hadj hwu
              simp only [γ_hat, ↓reduceIte, hγ₁_s w hadj]
              have hw_ch : S.hT.IsChild S.r s w := by
                rcases (S.hT.adj_iff_isChild_or_isChild (o := S.r)).mp hadj with hsc | hws
                · exact hsc
                · exact (hwu ((S.hT.isAncestor_treeParent_of_isChild hws).symm.trans
                    hv_eq_par.symm)).elim
              rw [candConesAt_of_isChild hw_ch, candConesAt_of_isChild hw_ch, hF_hat_union]
              have hdisj_wv : Disjoint (γ₀ s w) F' :=
                ((hPre₀.node_partition s).disjoint_of_adj_ne hadj hsv.adj hwu).mono_right
                  hF'_sub_sv
              ext e; simp only [mem_union, mem_sdiff, F_hat]
              exact ⟨fun h ↦ h.elim (fun ⟨hew, hn⟩ ↦
                  have hnf' : e ∉ F' := Set.disjoint_left.mp hdisj_wv hew
                  ⟨Or.inl ⟨hew, fun hf ↦ hn ⟨hf, hnf'⟩⟩, hnf'⟩)
                  fun ⟨hef, hnf'⟩ ↦ ⟨Or.inr hef, hnf'⟩,
                fun ⟨h, hnf'⟩ ↦ h.elim (fun ⟨hew, hnf⟩ ↦ Or.inl ⟨hew, fun h' ↦ hnf h'.1⟩)
                  fun hef ↦ Or.inr ⟨hef, hnf'⟩⟩
          rw [hext_s, partWidth_nodeEdgePartition, hcand_s] at hs_strict
          have hopt_hat := optStepChoice_boundary_le G S.hT S.r γ₀ s hvalid_hat
          change candBoundaryCard G S.hT S.r γ₀ s F_fam ≤ _ at hopt_hat
          exact not_le_of_gt hs_strict hopt_hat
        · -- Case $t \in \mathrm{children}(s_i)$: direct submodularity with $s_i$
          have hsc : S.hT.IsChild S.r s t := S.hT.mem_children_iff.mp ht_ch
          let X := γ₁ s t
          let Y := γ₀ t s
          have hγ₁_child_par : γ₁ t s = Y ∪ stepComplement G S.hT S.r γ₀ s F_fam t := by
            rw [hγ₁_eq]; exact exactStepCones_child_par G bfs i hch_emp γ₀ hsc
          have hγ₁_child_other : ∀ w, S.T.Adj t w → w ≠ s →
              γ₁ t w = γ₀ t w \ stepComplement G S.hT S.r γ₀ s F_fam t := by
            intro w hadj hws; rw [hγ₁_eq]
            exact exactStepCones_child_other G bfs i hch_emp γ₀ hsc hadj hws
          have hex_st₁ : IsExactEdge (loopClosure G) γ₁ s t :=
            isExactEdge_exactSeq S bfs (Nat.succ_le_of_lt i.isLt)
              (bfsSubtreeVerts_mono bfs (Nat.le_succ _) (s_mem_bfsSubtreeVerts bfs i))
              ((bfsSubtreeVerts_succ bfs i).symm ▸ Or.inr ht_ch) hsc.adj
          have hts₁_eq : γ₁ t s = E(loopClosure G) \ X :=
            hPre₁.cone_eq_sdiff_of_isExactEdge hsc.adj hex_st₁
          have hY_sub : Y ⊆ E(loopClosure G) \ X := by
            rw [← hts₁_eq, hγ₁_child_par]; exact subset_union_left
          let Ps := nodeEdgePartition (loopClosure G) S.hT S.r γ₁ s (hPre₁.node_partition s)
          let idx_st :=
            nodeEdgePartitionIdx (loopClosure G) S.hT S.r γ₁ s (hPre₁.node_partition s) hsc.adj
          let Pt := nodeEdgePartition (loopClosure G) S.hT S.r γ₀ t (hPre₀.node_partition t)
          let idx_ts := nodeEdgePartitionIdx (loopClosure G) S.hT S.r γ₀ t
            (hPre₀.node_partition t) hsc.adj.symm
          have hPt_ext :
              partWidth (loopClosure G) (Pt.extend idx_ts (E(loopClosure G) \ Ps.parts idx_st)) =
                (nodePartBoundary (loopClosure G) S.hT S.r γ₁ t).ncard := by
            rw [nodeEdgePartition_parts_idx]
            refine partWidth_extend_nodeEdgePartition (loopClosure G) S.hT S.r
              (hPre₀.node_partition t) hsc.adj.symm (E(loopClosure G) \ X) ?_ ?_
            · rw [hts₁_eq, union_eq_right.mpr hY_sub, inter_eq_left.mpr sdiff_subset]
            · intro w hadj hws
              rw [hγ₁_child_other w hadj hws, ← hts₁_eq, hγ₁_child_par, ← sdiff_sdiff_left,
                sdiff_eq_left.mpr ((hPre₀.node_partition t).disjoint_of_adj_ne hadj hsc.adj.symm
                  hws)]
          let G_t := E(loopClosure G) \ (Y ∪ γ₀ s t)
          let F_tilde : S.I → Set (Sym2 V) := fun c ↦
            if c = t then G_t else F_fam c ∩ Y
          have hvalid_tilde : IsStepChoice G S.hT S.r γ₀ s F_tilde := by
            rw [isStepChoice_iff]
            refine ⟨fun c hnc ↦ ?_, fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
            · have hct : c ≠ t := fun h ↦ hnc (h ▸ hsc)
              simp [F_tilde, hct, hval.1 c hnc]
            · by_cases hct : c = t
              · subst hct; simp [F_tilde, G_t, Y]
              · simp only [F_tilde, hct, ↓reduceIte]
                exact inter_subset_left.trans (hval.2.1 c hc)
            · change Disjoint (F_tilde c₁) (F_tilde c₂)
              by_cases h1 : c₁ = t <;> by_cases h2 : c₂ = t
              · exact (hne (h1.trans h2.symm)).elim
              · subst h1; simp only [F_tilde, h2, ↓reduceIte, Set.disjoint_left]
                rintro e ⟨_, hny⟩ ⟨_, hy⟩; exact hny (Or.inl hy)
              · subst h2; simp only [F_tilde, h1, ↓reduceIte, Set.disjoint_left]
                rintro e ⟨_, hy⟩ ⟨_, hny⟩; exact hny (Or.inl hy)
              · simp only [F_tilde, h1, h2, ↓reduceIte]
                exact (hval.2.2 hc₁ hc₂ hne).mono inter_subset_left inter_subset_left
          have hF_tilde_union : stepUnion S.hT S.r s F_tilde = G_t ∪ (F ∩ Y) := by
            change stepUnion S.hT S.r s F_tilde = G_t ∪ (stepUnion S.hT S.r s F_fam ∩ Y)
            rw [stepUnion_def, stepUnion_def]
            ext e; simp only [mem_iUnion, F_tilde, mem_union, mem_inter_iff, exists_prop]
            constructor
            · rintro ⟨c, hc, hec⟩
              by_cases hct : c = t
              · subst hct; simp only [↓reduceIte] at hec; exact Or.inl hec
              · simp only [hct, ↓reduceIte, mem_inter_iff] at hec
                exact Or.inr ⟨⟨c, hc, hec.1⟩, hec.2⟩
            · rintro (hgt | ⟨⟨c, hc, hec⟩, hey⟩)
              · exact ⟨t, S.hT.mem_children_iff.mpr hsc, by simp [hgt]⟩
              · have hct : c ≠ t := fun h ↦ by
                  subst h
                  exact (hval.2.1 c hsc hec).2 (Or.inl hey)
                exact ⟨c, hc, by simp [hct, hec, hey]⟩
          let γ_tilde : S.I → S.I → Set (Sym2 V) := fun a b ↦
            if a = s then candConesAt S.hT S.r s γ₀ F_tilde b else γ₁ a b
          have hPs_ext :
              partWidth (loopClosure G) (Ps.extend idx_st (E(loopClosure G) \ Pt.parts idx_ts)) =
                candBoundaryCard G S.hT S.r γ₀ s F_tilde := by
            rw [nodeEdgePartition_parts_idx]
            rw [partWidth_extend_nodeEdgePartition (loopClosure G) S.hT S.r (γ' := γ_tilde)
              (hPre₁.node_partition s) hsc.adj (E(loopClosure G) \ Y) ?_ ?_,
              nodePartBoundary_eq_biUnion, candBoundaryCard_def]
            · exact congrArg Set.ncard (Set.iUnion₂_congr fun u _ ↦ by simp [γ_tilde])
            · simp only [γ_tilde, ↓reduceIte, candConesAt_of_isChild hsc, hF_tilde_union, F_tilde]
              have hdisj_st : Disjoint (γ₀ s t) Y := hPre₀.edge_disjoint s t hsc.adj
              have hstE : γ₀ s t ⊆ E(loopClosure G) := hPre₀.cone_subset_edgeSet hsc.adj
              have hX_sub : X ⊆ E(loopClosure G) \ Y := by
                change γ₁ s t ⊆ E(loopClosure G) \ Y
                rw [hγ₁_s t hsc.adj, candConesAt_of_isChild hsc]
                refine union_subset (sdiff_subset.trans fun e he ↦
                  ⟨hstE he, Set.disjoint_left.mp hdisj_st he⟩) ?_
                intro e he
                have hgap := hval.2.1 t hsc he
                exact ⟨hgap.1, fun hy ↦ hgap.2 (Or.inl hy)⟩
              rw [union_eq_right.mpr hX_sub, inter_eq_left.mpr sdiff_subset]
              ext e; simp only [mem_sdiff, mem_union, mem_inter_iff, G_t]
              exact ⟨fun h ↦ h.elim (fun ⟨hst, _⟩ ↦ ⟨hstE hst, Set.disjoint_left.mp hdisj_st hst⟩)
                  fun ⟨heE, hny⟩ ↦ ⟨heE, fun hy ↦ hny (Or.inl hy)⟩,
                fun ⟨heE, hny⟩ ↦ Classical.byCases
                  (fun hst : e ∈ γ₀ s t ↦ Or.inl ⟨hst, fun h ↦
                    h.elim (fun hg ↦ hg.2 (Or.inr hst)) fun hi ↦ hny hi.2⟩)
                  (fun hnst ↦ Or.inr ⟨heE, fun h ↦ h.elim hny hnst⟩)⟩
            · intro w hadj hwt
              simp only [γ_tilde, ↓reduceIte, hγ₁_s w hadj]
              have hdisj_wt : Disjoint (γ₀ s w) (γ₀ s t) :=
                (hPre₀.node_partition s).disjoint_of_adj_ne hadj hsc.adj hwt
              have hswE : γ₀ s w ⊆ E(loopClosure G) := hPre₀.cone_subset_edgeSet hadj
              by_cases hwc : S.hT.IsChild S.r s w
              · rw [candConesAt_of_isChild hwc, candConesAt_of_isChild hwc, hF_tilde_union]
                simp only [F_tilde, hwt, ↓reduceIte]
                have hFwE : F_fam w ⊆ E(loopClosure G) :=
                  (hval.2.1 w hwc).trans sdiff_subset
                ext e; simp only [mem_sdiff, mem_union, mem_inter_iff, G_t]
                constructor
                · rintro (⟨hew, hn⟩ | ⟨hefw, hey⟩)
                  · have hey : e ∈ Y := by
                      by_contra hny'
                      exact hn (Or.inl ⟨hswE hew, fun h ↦ h.elim hny'
                        (Set.disjoint_left.mp hdisj_wt hew)⟩)
                    exact ⟨Or.inl ⟨hew, fun hf ↦ hn (Or.inr ⟨hf, hey⟩)⟩, fun h ↦ h.2 hey⟩
                  · exact ⟨Or.inr hefw, fun h ↦ h.2 hey⟩
                · rintro ⟨⟨hew, hnf⟩ | hefw, hny⟩
                  · have hey : e ∈ Y := by
                      by_contra hny'; exact hny ⟨hswE hew, hny'⟩
                    exact Or.inl ⟨hew, fun h ↦ h.elim (fun hg ↦ hg.2 (Or.inl hey))
                      fun hi ↦ hnf hi.1⟩
                  · have hey : e ∈ Y := by
                      by_contra hny'; exact hny ⟨hFwE hefw, hny'⟩
                    exact Or.inr ⟨hefw, hey⟩
              · rw [candConesAt_of_not_isChild hwc, candConesAt_of_not_isChild hwc, hF_tilde_union]
                ext e; simp only [mem_sdiff, mem_union, mem_inter_iff, G_t]
                constructor
                · rintro ⟨hew, hn⟩
                  have hey : e ∈ Y := by
                    by_contra hny'
                    exact hn (Or.inl ⟨hswE hew, fun h ↦ h.elim hny'
                      (Set.disjoint_left.mp hdisj_wt hew)⟩)
                  exact ⟨⟨hew, fun hf ↦ hn (Or.inr ⟨hf, hey⟩)⟩, fun h ↦ h.2 hey⟩
                · rintro ⟨⟨hew, hnf⟩, hny⟩
                  have hey : e ∈ Y := by
                    by_contra hny'; exact hny ⟨hswE hew, hny'⟩
                  exact ⟨hew, fun h ↦ h.elim (fun hg ↦ hg.2 (Or.inl hey)) fun hi ↦ hnf hi.1⟩
          have hsub := partWidth_add_partWidth_extend_le (loopClosure G) Ps Pt idx_st idx_ts
          have hwPs : partWidth (loopClosure G) Ps = candBoundaryCard G S.hT S.r γ₀ s F_fam :=
            (partWidth_nodeEdgePartition (loopClosure G) S.hT S.r γ₁ s _).trans hcand_s
          have hwPt : partWidth (loopClosure G) Pt =
              (nodePartBoundary (loopClosure G) S.hT S.r γ₀ t).ncard :=
            partWidth_nodeEdgePartition (loopClosure G) S.hT S.r γ₀ t _
          rw [hPs_ext, hPt_ext, hwPs, hwPt] at hsub
          have hopt := optStepChoice_boundary_le G S.hT S.r γ₀ s hvalid_tilde
          change candBoundaryCard G S.hT S.r γ₀ s F_fam ≤ _ at hopt
          have hbd_sub : (nodePartBoundary (loopClosure G) S.hT S.r γ₀ t).ncard ≤
              (exactSeqBags S bfs i.val t).ncard :=
            ncard_le_ncard (hPre₀.boundary_subset t) (Set.toFinite _)
          omega
    · rw [exactSeqBags_succ S bfs i, exactStepBags_of_notMem_succ G bfs i _ _ ht_curr]

/-- Pointwise bag-size bound against the initial strategy tree bags: for every $m \le n_T$ and
every node $t \in V(T)$, $|\beta_m(t)| \le |\beta(t)|$. -/
theorem ncard_exactSeqBags_le_initial {V : Type*} [Finite V] {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} (hm : m ≤ bfs.n) (t : S.I) :
    (exactSeqBags S bfs m t).ncard ≤ (S.bag t).ncard := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < bfs.n := Nat.lt_of_succ_le hm
    exact (ncard_exactSeqBags_step_le S bfs ⟨m, hm_lt⟩ t).trans (ih (le_of_lt hm_lt))

/-- Global pre-tree width monotonicity: $\mathrm{wd}(T, r, \beta_m, \gamma_m) \le
\mathrm{wd}(T, r, \beta, \gamma)$ for all $m \le n_T$. -/
theorem preTdWidth_exactSeqBags_le {V : Type*} [Finite V] {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} (hm : m ≤ bfs.n) :
    preTdWidth (exactSeqBags S bfs m) ≤ preTdWidth S.bag := by
  let _ : Finite S.I := S.finiteI
  rw [preTdWidth_def, preTdWidth_def]
  refine Nat.sub_le_sub_right (preTdMaxBagSize_le_iff.mpr fun t ↦ ?_) 1
  rw [preTdMaxBagSize_def]
  exact (ncard_exactSeqBags_le_initial S bfs hm t).trans
    (le_ciSup (f := fun s : S.I ↦ (S.bag s).ncard) (Set.toFinite _).bddAbove t)

/-- At every step $m \le n_T$, `exactSeqBags S bfs m` satisfies `HasPreTdWidthLe ... k`. -/
theorem hasPreTdWidthLe_exactSeqBags {V : Type*} [Finite V] {G : SimpleGraph V} {k q : ℕ}
    (S : StrategyTree G k q) (bfs : BfsOrder S.hT S.r) {m : ℕ} (hm : m ≤ bfs.n) :
    HasPreTdWidthLe (exactSeqBags S bfs m) k :=
  hasPreTdWidthLe_iff.mpr fun t ↦ ⟨Set.toFinite _,
    (ncard_exactSeqBags_le_initial S bfs hm t).trans (hasPreTdWidthLe_iff.mp S.width_le t).2⟩

end SimpleGraph.PlacementCopRobber
