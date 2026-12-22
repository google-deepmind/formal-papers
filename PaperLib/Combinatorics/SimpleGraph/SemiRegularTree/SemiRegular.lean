/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.SemiRegularTree.BranchBalance

/-!
# Semi-Regular Full Steiner Topologies and the Humphries–Wu Characterization

This module defines the semi-regularity property for pairs of internal vertices and for unrooted
`{1, 3}`-trees (`PaperLib.SimpleGraph.IsFullSteinerTopology`) and proves the Humphries–Wu (2013)
characterization: for every `k ≥ 0` and `2^k < d ≤ 2^{k+1}`, a finite simple graph with `d` leaves
is a semi-regular full Steiner topology if and only if it is isomorphic to the unrooted realization
of the unique good binary tree of height `k + 1` on `d` leaves, proved under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.offPathNeighbors`: off-path neighbors of `u` upon removing the `u ~> v`
  path.
* `PaperLib.SimpleGraph.IsSemiRegularPair`, `PaperLib.SimpleGraph.IsSemiRegularTree`:
  semi-regularity for internal vertex pairs and full Steiner topologies.

## Main results

* `PaperLib.SimpleGraph.IsSemiRegularPair.symm`,
  `PaperLib.SimpleGraph.isSemiRegularPair_iff_min_ge_max`,
  `PaperLib.SimpleGraph.Iso.leafBranchCount_eq`,
  `PaperLib.SimpleGraph.Iso.offPathNeighbors_iff`,
  `PaperLib.SimpleGraph.Iso.isSemiRegularPair_iff`,
  `PaperLib.SimpleGraph.isSemiRegularTree_of_iso`.
* `PaperLib.SimpleGraph.isSemiRegularTree_toUnrootedGraph_of_isGoodBinary`,
  `PaperLib.SimpleGraph.iso_goodUnrooted_of_isSemiRegularTree`,
  `PaperLib.SimpleGraph.isSemiRegularTree_iff_iso_goodUnrooted`.

## References

* [L. A. Székely, H. Wang, and T. Wu, *The sum of the distances between the leaves of a tree and
  the 'semi-regular' property*][SzekelyWangWu2011] (2011), Discrete Mathematics 311(13), 1197–1203,
  doi:10.1016/j.disc.2010.06.005.
* [P. J. Humphries and T. Wu, *On the neighborhoods of trees*][HumphriesWu2013] (2013),
  IEEE/ACM Transactions on Computational Biology and Bioinformatics 10(3), 721–728,
  doi:10.1109/TCBB.2013.35.
* Henry Fleischmann, Guillermo A. Gamboa Q., Karthik C. S., Josef Matějka, Jakub Petr, *On
  Steiner Trees of the Regular Simplex*, arXiv:2312.01252 (2023) (source licensed under CC BY
  4.0).

## Tags

semi-regular tree, phylogenetic tree, full Steiner topology, good binary tree
-/

public section

namespace PaperLib

namespace SimpleGraph

/-! ### 1. Off-Path Neighbors and Semi-Regularity -/

/-- The set of neighbors `w` of `u` in `G` whose bridge reachability component
`G.bridgeReachSet w u` does not contain `v` (i.e., the off-path branches at `u` relative to `v`). -/
def offPathNeighbors {V : Type*} (G : _root_.SimpleGraph V) (u v : V) : Set V :=
  {w ∈ G.neighborSet u | v ∉ G.bridgeReachSet w u}

/-- Membership characterization of `offPathNeighbors`. -/
@[simp]
theorem mem_offPathNeighbors {V : Type*}
    {G : _root_.SimpleGraph V} {u v w : V} :
    w ∈ offPathNeighbors G u v ↔ G.Adj u w ∧ v ∉ G.bridgeReachSet w u := by
  rfl

/-- A pair `(u, v)` of vertices in `G` is *semi-regular* if every off-path branch at `u` has leaf
count at most every off-path branch at `v`, or vice versa. -/
@[expose]
def IsSemiRegularPair {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) (u v : V) : Prop :=
  (∀ w₁ ∈ offPathNeighbors G u v, ∀ w₂ ∈ offPathNeighbors G v u,
      leafBranchCount G w₁ u ≤ leafBranchCount G w₂ v) ∨
    (∀ w₁ ∈ offPathNeighbors G u v, ∀ w₂ ∈ offPathNeighbors G v u,
      leafBranchCount G w₂ v ≤ leafBranchCount G w₁ u)

/-- Symmetry of `IsSemiRegularPair`. -/
theorem IsSemiRegularPair.symm {V : Type*} [Fintype V] {G : _root_.SimpleGraph V} {u v : V}
    (h : IsSemiRegularPair G u v) : IsSemiRegularPair G v u := by
  rcases h with h1 | h2
  · exact Or.inr fun w₂ hw₂ w₁ hw₁ ↦ h1 w₁ hw₁ w₂ hw₂
  · exact Or.inl fun w₂ hw₂ w₁ hw₁ ↦ h2 w₁ hw₁ w₂ hw₂

/-- Equivalence between `IsSemiRegularPair G u v` and the `min / max` inequality on off-path
branch leaf counts. -/
theorem isSemiRegularPair_iff_min_ge_max {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} {u v u₁ u₂ v₁ v₂ : V}
    (hu : offPathNeighbors G u v = {u₁, u₂})
    (hv : offPathNeighbors G v u = {v₁, v₂}) :
    IsSemiRegularPair G u v ↔
      max (leafBranchCount G u₁ u) (leafBranchCount G u₂ u) ≤
          min (leafBranchCount G v₁ v) (leafBranchCount G v₂ v) ∨
        max (leafBranchCount G v₁ v) (leafBranchCount G v₂ v) ≤
          min (leafBranchCount G u₁ u) (leafBranchCount G u₂ u) := by
  simp only [IsSemiRegularPair, hu, hv, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, max_le_iff, le_min_iff]
  tauto

/-- A finite simple graph `G` is a *semi-regular full Steiner topology* if `G` is a full Steiner
topology (`{1, 3}`-tree) and every pair of distinct degree-`3` vertices is semi-regular. -/
@[expose]
def IsSemiRegularTree {V : Type*} [Fintype V] (G : _root_.SimpleGraph V) : Prop :=
  IsFullSteinerTopology G ∧
    ∀ u v : V, u ≠ v →
      (by classical exact G.degree u) = 3 →
      (by classical exact G.degree v) = 3 →
      IsSemiRegularPair G u v

private lemma iso_mem_bridgeReachSet_iff {V W : Type*}
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) (u v z : V) :
    e z ∈ H.bridgeReachSet (e u) (e v) ↔ z ∈ G.bridgeReachSet u v := by
  constructor
  · rintro ⟨wk⟩
    have hwalk : ∀ a b : W, (H.deleteEdges {s(e u, e v)}).Walk a b →
        (G.deleteEdges {s(u, v)}).Reachable (e.symm a) (e.symm b) := by
      intro a b w
      induction w with
      | nil => exact _root_.SimpleGraph.Reachable.refl _
      | @cons x y _ hxy _ ih =>
        obtain ⟨hH_xy, hne_uv⟩ := _root_.SimpleGraph.deleteEdges_adj.mp hxy
        rw [Set.mem_singleton_iff] at hne_uv
        have hdel : (G.deleteEdges {s(u, v)}).Adj (e.symm x) (e.symm y) := by
          rw [_root_.SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          refine ⟨e.symm.map_rel_iff.mpr hH_xy, fun heq ↦ hne_uv ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hx : x = e u := by simpa using congrArg e h1
            have hy : y = e v := by simpa using congrArg e h2
            rw [hx, hy]
          · have hx : x = e v := by simpa using congrArg e h1
            have hy : y = e u := by simpa using congrArg e h2
            rw [hx, hy, Sym2.eq_swap]
        exact hdel.reachable.trans ih
    simpa using hwalk (e u) (e z) wk
  · rintro ⟨wk⟩
    have hwalk : ∀ a b : V, (G.deleteEdges {s(u, v)}).Walk a b →
        (H.deleteEdges {s(e u, e v)}).Reachable (e a) (e b) := by
      intro a b w
      induction w with
      | nil => exact _root_.SimpleGraph.Reachable.refl _
      | @cons x y _ hxy _ ih =>
        obtain ⟨hG_xy, hne_uv⟩ := _root_.SimpleGraph.deleteEdges_adj.mp hxy
        rw [Set.mem_singleton_iff] at hne_uv
        have hdel : (H.deleteEdges {s(e u, e v)}).Adj (e x) (e y) := by
          rw [_root_.SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          refine ⟨e.map_rel_iff.mpr hG_xy, fun heq ↦ hne_uv ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [e.injective h1, e.injective h2]
          · rw [e.injective h1, e.injective h2, Sym2.eq_swap]
        exact hdel.reachable.trans ih
    exact hwalk u z wk

/-- Graph isomorphisms preserve `leafBranchCount`. -/
theorem Iso.leafBranchCount_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) (u v : V) :
    leafBranchCount H (e u) (e v) = leafBranchCount G u v := by
  have himg : e '' (leafSet G ∩ G.bridgeReachSet u v) =
      leafSet H ∩ H.bridgeReachSet (e u) (e v) := by
    ext w
    constructor
    · rintro ⟨z, ⟨hzL, hzB⟩, rfl⟩
      exact ⟨(Iso.mem_leafSet_iff e z).mpr hzL, (iso_mem_bridgeReachSet_iff e u v z).mpr hzB⟩
    · rintro ⟨hwL, hwB⟩
      refine ⟨e.symm w, ⟨?_, ?_⟩, e.apply_symm_apply w⟩
      · exact (Iso.mem_leafSet_iff e.symm w).mpr hwL
      · exact (iso_mem_bridgeReachSet_iff e u v (e.symm w)).mp (by simpa using hwB)
  rw [leafBranchCount_eq_ncard, leafBranchCount_eq_ncard, ← himg,
    Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve `offPathNeighbors`. -/
theorem Iso.offPathNeighbors_iff {V W : Type*}
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) (a b w : V) :
    e w ∈ offPathNeighbors H (e a) (e b) ↔ w ∈ offPathNeighbors G a b := by
  simp only [mem_offPathNeighbors, e.map_adj_iff, iso_mem_bridgeReachSet_iff e w a b]

/-- Graph isomorphisms preserve `IsSemiRegularPair`. -/
theorem Iso.isSemiRegularPair_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) (u v : V) :
    IsSemiRegularPair H (e u) (e v) ↔ IsSemiRegularPair G u v := by
  constructor
  · rintro (h1 | h2)
    · refine Or.inl fun w₁ hw₁ w₂ hw₂ ↦ ?_
      have hle := h1 (e w₁) ((Iso.offPathNeighbors_iff e u v w₁).mpr hw₁)
        (e w₂) ((Iso.offPathNeighbors_iff e v u w₂).mpr hw₂)
      simpa [Iso.leafBranchCount_eq e] using hle
    · refine Or.inr fun w₁ hw₁ w₂ hw₂ ↦ ?_
      have hle := h2 (e w₁) ((Iso.offPathNeighbors_iff e u v w₁).mpr hw₁)
        (e w₂) ((Iso.offPathNeighbors_iff e v u w₂).mpr hw₂)
      simpa [Iso.leafBranchCount_eq e] using hle
  · rintro (h1 | h2)
    · refine Or.inl fun w₁' hw₁' w₂' hw₂' ↦ ?_
      have hw₁ : e.symm w₁' ∈ offPathNeighbors G u v :=
        (Iso.offPathNeighbors_iff e u v (e.symm w₁')).mp (by simpa using hw₁')
      have hw₂ : e.symm w₂' ∈ offPathNeighbors G v u :=
        (Iso.offPathNeighbors_iff e v u (e.symm w₂')).mp (by simpa using hw₂')
      have hle := h1 (e.symm w₁') hw₁ (e.symm w₂') hw₂
      rw [← Iso.leafBranchCount_eq e (e.symm w₁') u,
        ← Iso.leafBranchCount_eq e (e.symm w₂') v,
        e.apply_symm_apply, e.apply_symm_apply] at hle
      exact hle
    · refine Or.inr fun w₁' hw₁' w₂' hw₂' ↦ ?_
      have hw₁ : e.symm w₁' ∈ offPathNeighbors G u v :=
        (Iso.offPathNeighbors_iff e u v (e.symm w₁')).mp (by simpa using hw₁')
      have hw₂ : e.symm w₂' ∈ offPathNeighbors G v u :=
        (Iso.offPathNeighbors_iff e v u (e.symm w₂')).mp (by simpa using hw₂')
      have hle := h2 (e.symm w₁') hw₁ (e.symm w₂') hw₂
      rw [← Iso.leafBranchCount_eq e (e.symm w₁') u,
        ← Iso.leafBranchCount_eq e (e.symm w₂') v,
        e.apply_symm_apply, e.apply_symm_apply] at hle
      exact hle

/-- Graph isomorphisms preserve `IsSemiRegularTree`. -/
theorem isSemiRegularTree_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H)
    (hG : IsSemiRegularTree G) : IsSemiRegularTree H := by
  classical
  refine ⟨isFullSteinerTopology_of_iso e hG.1, fun u' v' hne' hdu' hdv' ↦ ?_⟩
  have hne : e.symm u' ≠ e.symm v' := fun h ↦ hne' (e.symm.injective h)
  have hdu : G.degree (e.symm u') = 3 := (e.symm.degree_eq u').trans hdu'
  have hdv : G.degree (e.symm v') = 3 := (e.symm.degree_eq v').trans hdv'
  have hsr := hG.2 (e.symm u') (e.symm v') hne hdu hdv
  simpa using (Iso.isSemiRegularPair_iff e (e.symm u') (e.symm v')).mpr hsr

/-! ### 2. Off-Path Counts in `BinaryTree.unrootJoin` -/

private lemma offPath_counts_unrootJoin_inl_all (L R : BinaryTree) (u : L.Vertices)
    {A B : BinaryTree} (hu : BinaryTree.subTreeAt u = .node A B) :
    ∃ (cL cR : L.Vertices) (p : L.Vertices ⊕ R.Vertices),
      BinaryTree.subTreeAt cL = A ∧ BinaryTree.subTreeAt cR = B ∧
      BinaryTree.subtreeVertices u =
        insert u (BinaryTree.subtreeVertices cL ∪ BinaryTree.subtreeVertices cR) ∧
      Disjoint (BinaryTree.subtreeVertices cL) (BinaryTree.subtreeVertices cR) ∧
      u ∉ BinaryTree.subtreeVertices cL ∧ u ∉ BinaryTree.subtreeVertices cR ∧
      ∀ v : L.Vertices ⊕ R.Vertices,
        (v ∈ Sum.inl '' BinaryTree.subtreeVertices cL →
          offPathNeighbors (BinaryTree.unrootJoin L R) (.inl u) v = {.inl cR, p} ∧
          leafBranchCount (BinaryTree.unrootJoin L R) (.inl cR) (.inl u) = B.leafCount ∧
          leafBranchCount (BinaryTree.unrootJoin L R) p (.inl u) =
            L.leafCount + R.leafCount - (A.leafCount + B.leafCount)) ∧
        (v ∈ Sum.inl '' BinaryTree.subtreeVertices cR →
          offPathNeighbors (BinaryTree.unrootJoin L R) (.inl u) v = {.inl cL, p} ∧
          leafBranchCount (BinaryTree.unrootJoin L R) (.inl cL) (.inl u) = A.leafCount ∧
          leafBranchCount (BinaryTree.unrootJoin L R) p (.inl u) =
            L.leafCount + R.leafCount - (A.leafCount + B.leafCount)) ∧
        (v ∉ Sum.inl '' BinaryTree.subtreeVertices u →
          offPathNeighbors (BinaryTree.unrootJoin L R) (.inl u) v = {.inl cL, .inl cR} ∧
          leafBranchCount (BinaryTree.unrootJoin L R) (.inl cL) (.inl u) = A.leafCount ∧
          leafBranchCount (BinaryTree.unrootJoin L R) (.inl cR) (.inl u) = B.leafCount) := by
  obtain ⟨cL, cR, p, hcLA, hcRB, hsub_eq, hdisjLR, hu_notL, hu_notR, hN_eq,
    hbr_cL, hbr_cR, hbr_p, hcnt_cL, hcnt_cR, hcnt_p⟩ :=
    BinaryTree.internal_neighbors_unrootJoin_inl L R u hu
  refine ⟨cL, cR, p, hcLA, hcRB, hsub_eq, hdisjLR, hu_notL, hu_notR, fun v ↦ ⟨?_, ?_, ?_⟩⟩
  · intro hvL
    refine ⟨?_, hcnt_cR, hcnt_p⟩
    have hv_not_R : v ∉ Sum.inl '' BinaryTree.subtreeVertices cR := by
      rintro ⟨w₂, hw₂, hw_eq⟩
      obtain ⟨w₁, hw₁, rfl⟩ := hvL
      exact Set.disjoint_left.mp hdisjLR hw₁ (Sum.inl.inj hw_eq ▸ hw₂)
    have hv_not_p : v ∉ (Sum.inl '' BinaryTree.subtreeVertices u)ᶜ := by
      rw [Set.notMem_compl_iff]
      obtain ⟨w₁, hw₁, rfl⟩ := hvL
      exact ⟨w₁, hsub_eq ▸ Or.inr (Or.inl hw₁), rfl⟩
    ext z
    rw [mem_offPathNeighbors, ← _root_.SimpleGraph.mem_neighborSet, hN_eq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, hnot⟩
      · exact (hnot (hbr_cL ▸ hvL)).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hbr_cR ▸ hv_not_R⟩
      · exact ⟨Or.inr (Or.inr rfl), hbr_p ▸ hv_not_p⟩
  · intro hvR
    refine ⟨?_, hcnt_cL, hcnt_p⟩
    have hv_not_L : v ∉ Sum.inl '' BinaryTree.subtreeVertices cL := by
      rintro ⟨w₁, hw₁, hw_eq⟩
      obtain ⟨w₂, hw₂, rfl⟩ := hvR
      exact Set.disjoint_right.mp hdisjLR hw₂ (Sum.inl.inj hw_eq ▸ hw₁)
    have hv_not_p : v ∉ (Sum.inl '' BinaryTree.subtreeVertices u)ᶜ := by
      rw [Set.notMem_compl_iff]
      obtain ⟨w₂, hw₂, rfl⟩ := hvR
      exact ⟨w₂, hsub_eq ▸ Or.inr (Or.inr hw₂), rfl⟩
    ext z
    rw [mem_offPathNeighbors, ← _root_.SimpleGraph.mem_neighborSet, hN_eq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, hnot⟩
      · exact Or.inl rfl
      · exact (hnot (hbr_cR ▸ hvR)).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hbr_cL ▸ hv_not_L⟩
      · exact ⟨Or.inr (Or.inr rfl), hbr_p ▸ hv_not_p⟩
  · intro hv_out
    refine ⟨?_, hcnt_cL, hcnt_cR⟩
    have hv_not_L : v ∉ Sum.inl '' BinaryTree.subtreeVertices cL := fun ⟨w, hw, heq⟩ ↦
      hv_out ⟨w, hsub_eq ▸ Or.inr (Or.inl hw), heq⟩
    have hv_not_R : v ∉ Sum.inl '' BinaryTree.subtreeVertices cR := fun ⟨w, hw, heq⟩ ↦
      hv_out ⟨w, hsub_eq ▸ Or.inr (Or.inr hw), heq⟩
    ext z
    rw [mem_offPathNeighbors, ← _root_.SimpleGraph.mem_neighborSet, hN_eq]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, hnot⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hnot (hbr_p ▸ hv_out)).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hbr_cL ▸ hv_not_L⟩
      · exact ⟨Or.inr (Or.inl rfl), hbr_cR ▸ hv_not_R⟩

private lemma offPath_counts_unrootJoin_inl (L R : BinaryTree) (u : L.Vertices)
    {A B : BinaryTree} (hu : BinaryTree.subTreeAt u = .node A B)
    (v : L.Vertices ⊕ R.Vertices) :
    ∃ (cL cR : L.Vertices) (p : L.Vertices ⊕ R.Vertices),
      BinaryTree.subTreeAt cL = A ∧ BinaryTree.subTreeAt cR = B ∧
      BinaryTree.subtreeVertices u =
        insert u (BinaryTree.subtreeVertices cL ∪ BinaryTree.subtreeVertices cR) ∧
      Disjoint (BinaryTree.subtreeVertices cL) (BinaryTree.subtreeVertices cR) ∧
      u ∉ BinaryTree.subtreeVertices cL ∧ u ∉ BinaryTree.subtreeVertices cR ∧
      (v ∈ Sum.inl '' BinaryTree.subtreeVertices cL →
        offPathNeighbors (BinaryTree.unrootJoin L R) (.inl u) v = {.inl cR, p} ∧
        leafBranchCount (BinaryTree.unrootJoin L R) (.inl cR) (.inl u) = B.leafCount ∧
        leafBranchCount (BinaryTree.unrootJoin L R) p (.inl u) =
          L.leafCount + R.leafCount - (A.leafCount + B.leafCount)) ∧
      (v ∈ Sum.inl '' BinaryTree.subtreeVertices cR →
        offPathNeighbors (BinaryTree.unrootJoin L R) (.inl u) v = {.inl cL, p} ∧
        leafBranchCount (BinaryTree.unrootJoin L R) (.inl cL) (.inl u) = A.leafCount ∧
        leafBranchCount (BinaryTree.unrootJoin L R) p (.inl u) =
          L.leafCount + R.leafCount - (A.leafCount + B.leafCount)) ∧
      (v ∉ Sum.inl '' BinaryTree.subtreeVertices u →
        offPathNeighbors (BinaryTree.unrootJoin L R) (.inl u) v = {.inl cL, .inl cR} ∧
        leafBranchCount (BinaryTree.unrootJoin L R) (.inl cL) (.inl u) = A.leafCount ∧
        leafBranchCount (BinaryTree.unrootJoin L R) (.inl cR) (.inl u) = B.leafCount) := by
  obtain ⟨cL, cR, p, h1, h2, h3, h4, h5, h6, hall⟩ := offPath_counts_unrootJoin_inl_all L R u hu
  exact ⟨cL, cR, p, h1, h2, h3, h4, h5, h6, hall v⟩

/-! ### 3. Forward Direction of Humphries–Wu -/

private lemma internalNode_isGood_and_le :
    ∀ (m : ℕ) (T A B : BinaryTree), T.IsGoodBinary m → BinaryTree.InternalNodeOf T A B →
      ∃ q : ℕ, q + 1 ≤ m ∧ (BinaryTree.node A B).IsGoodBinary (q + 1) ∧
        A.leafCount + B.leafCount ≤ T.leafCount := by
  have hfull : ∀ (f : ℕ) (A B : BinaryTree),
      BinaryTree.InternalNodeOf (BinaryTree.fullBinary f) A B →
      ∃ r : ℕ, r + 1 ≤ f ∧ A = BinaryTree.fullBinary r ∧ B = BinaryTree.fullBinary r := by
    intro f; induction f with
    | zero => intro _ _ h; exact False.elim h
    | succ f ihf =>
      intro A B h
      rcases h with ⟨rfl, rfl⟩ | h1 | h2
      · exact ⟨f, le_rfl, rfl, rfl⟩
      · obtain ⟨r, hr, h1, h2⟩ := ihf A B h1; exact ⟨r, by omega, h1, h2⟩
      · obtain ⟨r, hr, h1, h2⟩ := ihf A B h2; exact ⟨r, by omega, h1, h2⟩
  intro m; induction m with
  | zero =>
    intro T _ _ hT hIn
    cases T with
    | leaf => exact False.elim hIn
    | node _ _ => exact False.elim hT
  | succ m ih =>
    intro T A B hT hIn
    cases T with
    | leaf => exact False.elim hT
    | node tL tR =>
      rcases hIn with ⟨rfl, rfl⟩ | hL | hR
      · exact ⟨m, le_rfl, hT, le_rfl⟩
      · have htL_case : tL.IsGoodBinary m ∨ ∃ f, f ≤ m ∧ tL = BinaryTree.fullBinary f := by
          cases m with
          | zero =>
            exact Or.inr ⟨0, le_rfl, BinaryTree.isFullBinary_iff_eq_fullBinary.mp hT.1⟩
          | succ m' =>
            rcases hT with ⟨hl, _⟩ | ⟨_, hl | hl⟩
            · exact Or.inl hl
            · exact Or.inr ⟨m' + 1, le_rfl, BinaryTree.isFullBinary_iff_eq_fullBinary.mp hl⟩
            · exact Or.inr ⟨m', by omega, BinaryTree.isFullBinary_iff_eq_fullBinary.mp hl⟩
        rcases htL_case with htL | ⟨f, hf_le, rfl⟩
        · obtain ⟨q, hq, hg, hle⟩ := ih tL A B htL hL
          exact ⟨q, by omega, hg, by simp only [BinaryTree.leafCount_node]; omega⟩
        · obtain ⟨r, hr, rfl, rfl⟩ := hfull f A B hL
          refine ⟨r, by omega, (BinaryTree.isFullBinary_fullBinary (r + 1)).isGoodBinary, ?_⟩
          simp only [BinaryTree.leafCount_node, BinaryTree.leafCount_fullBinary]
          have h1 : 2 ^ (r + 1) ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) hr
          have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ, Nat.mul_two]
          omega
      · have htR_case : tR.IsGoodBinary m ∨ ∃ f, f ≤ m ∧ tR = BinaryTree.fullBinary f := by
          cases m with
          | zero =>
            exact Or.inr ⟨0, le_rfl, BinaryTree.isFullBinary_iff_eq_fullBinary.mp hT.2⟩
          | succ m' =>
            rcases hT with ⟨_, hr | hr⟩ | ⟨hr, _⟩
            · exact Or.inr ⟨m' + 1, le_rfl, BinaryTree.isFullBinary_iff_eq_fullBinary.mp hr⟩
            · exact Or.inr ⟨m', by omega, BinaryTree.isFullBinary_iff_eq_fullBinary.mp hr⟩
            · exact Or.inl hr
        rcases htR_case with htR | ⟨f, hf_le, rfl⟩
        · obtain ⟨q, hq, hg, hle⟩ := ih tR A B htR hR
          exact ⟨q, by omega, hg, by simp only [BinaryTree.leafCount_node]; omega⟩
        · obtain ⟨r, hr, rfl, rfl⟩ := hfull f A B hR
          refine ⟨r, by omega, (BinaryTree.isFullBinary_fullBinary (r + 1)).isGoodBinary, ?_⟩
          simp only [BinaryTree.leafCount_node, BinaryTree.leafCount_fullBinary]
          have h1 : 2 ^ (r + 1) ≤ 2 ^ f := Nat.pow_le_pow_right (by decide) hr
          have h2 : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ, Nat.mul_two]
          omega

private lemma max_internalNode_le_sibling :
    ∀ (q : ℕ) (L₀ R₀ A B : BinaryTree),
      (BinaryTree.node L₀ R₀).IsGoodBinary (q + 1) →
      BinaryTree.InternalNodeOf L₀ A B →
      max A.leafCount B.leafCount ≤ R₀.leafCount := by
  have hmax_full : ∀ (f : ℕ) (P₁ P₂ : BinaryTree),
      BinaryTree.InternalNodeOf (BinaryTree.fullBinary f) P₁ P₂ →
      max P₁.leafCount P₂.leafCount ≤ 2 ^ (f - 1) := by
    intro f; induction f with
    | zero => intro _ _ h; exact False.elim h
    | succ f ihf =>
      intro P₁ P₂ h
      rcases h with ⟨rfl, rfl⟩ | h1 | h2
      · simp [BinaryTree.leafCount_fullBinary]
      · exact (ihf P₁ P₂ h1).trans (Nat.pow_le_pow_right (by decide) (by omega))
      · exact (ihf P₁ P₂ h2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hmax_G : ∀ (q : ℕ) (X P₁ P₂ : BinaryTree), X.IsGoodBinary (q + 1) →
      BinaryTree.InternalNodeOf X P₁ P₂ → max P₁.leafCount P₂.leafCount ≤ 2 ^ q := by
    intro q; induction q with
    | zero =>
      intro X P₁ P₂ hX hIn
      cases X with
      | leaf => exact False.elim hX
      | node a b =>
        rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp hX.1,
          BinaryTree.isFullBinary_iff_eq_fullBinary.mp hX.2] at hIn
        rcases hIn with ⟨rfl, rfl⟩ | h1 | h2
        · decide
        · exact False.elim h1
        · exact False.elim h2
    | succ q ihq =>
      intro X P₁ P₂ hX hIn
      cases X with
      | leaf => exact False.elim hX
      | node a b =>
        rcases hIn with ⟨rfl, rfl⟩ | h1 | h2
        · rcases hX with ⟨ha, hb | hb⟩ | ⟨hb, ha | ha⟩
          · obtain ⟨_, h2⟩ := ha.leafCount_bounds (Nat.succ_le_succ (Nat.zero_le q))
            rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp hb,
              BinaryTree.leafCount_fullBinary]; omega
          · obtain ⟨_, h2⟩ := ha.leafCount_bounds (Nat.succ_le_succ (Nat.zero_le q))
            rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp hb,
              BinaryTree.leafCount_fullBinary]
            have : 2 ^ q ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          · obtain ⟨_, h2⟩ := hb.leafCount_bounds (Nat.succ_le_succ (Nat.zero_le q))
            rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp ha,
              BinaryTree.leafCount_fullBinary]; omega
          · obtain ⟨_, h2⟩ := hb.leafCount_bounds (Nat.succ_le_succ (Nat.zero_le q))
            rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp ha,
              BinaryTree.leafCount_fullBinary]
            have : 2 ^ q ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
        · rcases hX with ⟨ha, _⟩ | ⟨_, ha | ha⟩
          · exact (ihq a P₁ P₂ ha h1).trans (Nat.pow_le_pow_right (by decide) (by omega))
          · rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp ha] at h1
            exact (hmax_full (q + 1) P₁ P₂ h1).trans
              (Nat.pow_le_pow_right (by decide) (by omega))
          · rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp ha] at h1
            exact (hmax_full q P₁ P₂ h1).trans
              (Nat.pow_le_pow_right (by decide) (by omega))
        · rcases hX with ⟨_, hb | hb⟩ | ⟨hb, _⟩
          · rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp hb] at h2
            exact (hmax_full (q + 1) P₁ P₂ h2).trans
              (Nat.pow_le_pow_right (by decide) (by omega))
          · rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp hb] at h2
            exact (hmax_full q P₁ P₂ h2).trans
              (Nat.pow_le_pow_right (by decide) (by omega))
          · exact (ihq b P₁ P₂ hb h2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  intro q L₀ R₀ A B ht hAB
  cases q with
  | zero =>
    rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp ht.1] at hAB
    exact False.elim hAB
  | succ q' =>
    rcases ht with ⟨hl, hr | hr⟩ | ⟨hr, hl | hl⟩
    · rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp hr, BinaryTree.leafCount_fullBinary]
      exact (hmax_G q' L₀ A B hl hAB).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp hr, BinaryTree.leafCount_fullBinary]
      exact hmax_G q' L₀ A B hl hAB
    · obtain ⟨hgt_r, _⟩ := hr.leafCount_bounds (Nat.succ_le_succ (Nat.zero_le q'))
      have hsub1 : q' + 1 - 1 = q' := rfl; rw [hsub1] at hgt_r
      exact (hmax_G q' L₀ A B hl.isGoodBinary hAB).trans hgt_r.le
    · obtain ⟨hgt_r, _⟩ := hr.leafCount_bounds (Nat.succ_le_succ (Nat.zero_le q'))
      have hsub1 : q' + 1 - 1 = q' := rfl; rw [hsub1] at hgt_r
      cases q' with
      | zero =>
        rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp hl] at hAB
        exact False.elim hAB
      | succ r' =>
        exact (hmax_G r' L₀ A B hl.isGoodBinary hAB).trans
          ((Nat.pow_le_pow_right (by decide) (by omega)).trans hgt_r.le)

private lemma incomparable_good_semiRegular :
    ∀ (m : ℕ) (T : BinaryTree), T.IsGoodBinary m →
      (∀ A B : BinaryTree, BinaryTree.InternalNodeOf T A B →
        ∃ j : ℕ, 2 ^ j ≤ min A.leafCount B.leafCount ∧
          max A.leafCount B.leafCount ≤ 2 ^ (j + 1)) ∧
      (∀ u₁ u₂ : T.Vertices, u₁ ≠ u₂ →
        u₁ ∉ BinaryTree.subtreeVertices u₂ → u₂ ∉ BinaryTree.subtreeVertices u₁ →
        ∀ A B C D : BinaryTree,
          BinaryTree.subTreeAt u₁ = .node A B → BinaryTree.subTreeAt u₂ = .node C D →
          max A.leafCount B.leafCount ≤ min C.leafCount D.leafCount ∨
          max C.leafCount D.leafCount ≤ min A.leafCount B.leafCount) := by
  have hfull_props : ∀ (f : ℕ) (A B : BinaryTree),
      BinaryTree.InternalNodeOf (BinaryTree.fullBinary f) A B →
      ∃ r : ℕ, A.leafCount = 2 ^ r ∧ B.leafCount = 2 ^ r := by
    intro f; induction f with
    | zero => intro _ _ h; exact False.elim h
    | succ f ihf =>
      intro A B h
      rcases h with ⟨rfl, rfl⟩ | h1 | h2
      · exact ⟨f, BinaryTree.leafCount_fullBinary f, BinaryTree.leafCount_fullBinary f⟩
      · exact ihf A B h1
      · exact ihf A B h2
  have hdyadic_cmp : ∀ (r j a₁ a₂ b₁ b₂ : ℕ),
      a₁ = 2 ^ r → a₂ = 2 ^ r →
      2 ^ j ≤ min b₁ b₂ → max b₁ b₂ ≤ 2 ^ (j + 1) →
      max a₁ a₂ ≤ min b₁ b₂ ∨ max b₁ b₂ ≤ min a₁ a₂ := by
    intro r j a₁ a₂ b₁ b₂ ha₁ ha₂ hb_min hb_max
    subst ha₁ ha₂
    simp only [max_self, min_self]
    by_cases hrj : r ≤ j
    · exact Or.inl ((Nat.pow_le_pow_right (by decide) hrj).trans hb_min)
    · exact Or.inr (hb_max.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  intro m; induction m with
  | zero =>
    intro T hT
    cases T with
    | leaf => exact ⟨fun _ _ h ↦ False.elim h, fun ⟨⟩ ⟨⟩ h ↦ (h rfl).elim⟩
    | node _ _ => exact False.elim hT
  | succ m ih =>
    intro T hT
    cases T with
    | leaf => exact False.elim hT
    | node tL tR =>
      have hpair :
          (tL.IsGoodBinary m ∧ ∃ f : ℕ, tR = BinaryTree.fullBinary f) ∨
          (tR.IsGoodBinary m ∧ ∃ f : ℕ, tL = BinaryTree.fullBinary f) := by
        cases m with
        | zero =>
          exact Or.inl ⟨hT.1.isGoodBinary, 0,
            BinaryTree.isFullBinary_iff_eq_fullBinary.mp hT.2⟩
        | succ m' =>
          rcases hT with ⟨hl, hr | hr⟩ | ⟨hr, hl | hl⟩
          · exact Or.inl ⟨hl, m' + 1, BinaryTree.isFullBinary_iff_eq_fullBinary.mp hr⟩
          · exact Or.inl ⟨hl, m', BinaryTree.isFullBinary_iff_eq_fullBinary.mp hr⟩
          · exact Or.inr ⟨hr, m' + 1, BinaryTree.isFullBinary_iff_eq_fullBinary.mp hl⟩
          · exact Or.inr ⟨hr, m', BinaryTree.isFullBinary_iff_eq_fullBinary.mp hl⟩
      have hp1 : ∀ A B : BinaryTree, BinaryTree.InternalNodeOf (.node tL tR) A B →
          ∃ j : ℕ, 2 ^ j ≤ min A.leafCount B.leafCount ∧
            max A.leafCount B.leafCount ≤ 2 ^ (j + 1) := by
        intro A B hAB
        rcases hAB with ⟨rfl, rfl⟩ | hL | hR
        · cases m with
          | zero =>
            rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp hT.1,
              BinaryTree.isFullBinary_iff_eq_fullBinary.mp hT.2]
            exact ⟨0, by decide, by decide⟩
          | succ m' =>
            refine ⟨m', ?_, ?_⟩
            all_goals
              rcases hT with ⟨hl, hr | hr⟩ | ⟨hr, hl | hl⟩
              · obtain ⟨h1, h2⟩ := hl.leafCount_bounds (Nat.succ_le_succ (Nat.zero_le m'))
                have hsub1 : m' + 1 - 1 = m' := rfl; rw [hsub1] at h1
                rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp hr,
                  BinaryTree.leafCount_fullBinary]
                have : 2 ^ (m' + 1) = 2 ^ m' + 2 ^ m' := by rw [Nat.pow_succ, Nat.mul_two]
                omega
              · obtain ⟨h1, h2⟩ := hl.leafCount_bounds (Nat.succ_le_succ (Nat.zero_le m'))
                have hsub1 : m' + 1 - 1 = m' := rfl; rw [hsub1] at h1
                rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp hr,
                  BinaryTree.leafCount_fullBinary]; omega
              · obtain ⟨h1, h2⟩ := hr.leafCount_bounds (Nat.succ_le_succ (Nat.zero_le m'))
                have hsub1 : m' + 1 - 1 = m' := rfl; rw [hsub1] at h1
                rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp hl,
                  BinaryTree.leafCount_fullBinary]
                have : 2 ^ (m' + 1) = 2 ^ m' + 2 ^ m' := by rw [Nat.pow_succ, Nat.mul_two]
                omega
              · obtain ⟨h1, h2⟩ := hr.leafCount_bounds (Nat.succ_le_succ (Nat.zero_le m'))
                have hsub1 : m' + 1 - 1 = m' := rfl; rw [hsub1] at h1
                rw [BinaryTree.isFullBinary_iff_eq_fullBinary.mp hl,
                  BinaryTree.leafCount_fullBinary]; omega
        · rcases hpair with ⟨htL, _⟩ | ⟨_, f, rfl⟩
          · exact (ih tL htL).1 A B hL
          · obtain ⟨r, h1, h2⟩ := hfull_props f A B hL
            have : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            exact ⟨r, by omega, by omega⟩
        · rcases hpair with ⟨_, f, rfl⟩ | ⟨htR, _⟩
          · obtain ⟨r, h1, h2⟩ := hfull_props f A B hR
            have : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            exact ⟨r, by omega, by omega⟩
          · exact (ih tR htR).1 A B hR
      refine ⟨hp1, ?_⟩
      intro u₁ u₂ hne hn₁ hn₂ A B C D hu₁ hu₂
      have hInL : ∀ x : tL.Vertices, ∀ P₁ P₂, BinaryTree.subTreeAt x = .node P₁ P₂ →
          BinaryTree.InternalNodeOf tL P₁ P₂ := fun x P₁ P₂ hx ↦ by
        simpa [BinaryTree.subTreeAt_rootVertex] using
          BinaryTree.internalNodeOf_subTreeAt_of_mem (z₁ := tL.rootVertex) (z₂ := x)
            (by rw [BinaryTree.subtreeVertices_rootVertex]; trivial) hx
      have hInR : ∀ y : tR.Vertices, ∀ P₁ P₂, BinaryTree.subTreeAt y = .node P₁ P₂ →
          BinaryTree.InternalNodeOf tR P₁ P₂ := fun y P₁ P₂ hy ↦ by
        simpa [BinaryTree.subTreeAt_rootVertex] using
          BinaryTree.internalNodeOf_subTreeAt_of_mem (z₁ := tR.rootVertex) (z₂ := y)
            (by rw [BinaryTree.subtreeVertices_rootVertex]; trivial) hy
      rcases u₁ with ⟨⟩ | (x₁ | y₁)
      · exact (hn₂ trivial).elim
      · rcases u₂ with ⟨⟩ | (x₂ | y₂)
        · exact (hn₁ trivial).elim
        · rcases hpair with ⟨htL, _⟩ | ⟨_, f, rfl⟩
          · exact (ih tL htL).2 x₁ x₂ (fun h ↦ hne (h ▸ rfl))
              (fun h ↦ hn₁ ⟨x₁, h, rfl⟩) (fun h ↦ hn₂ ⟨x₂, h, rfl⟩) A B C D hu₁ hu₂
          · obtain ⟨r, ha1, ha2⟩ := hfull_props _ A B (hInL x₁ A B hu₁)
            obtain ⟨j, hb1, hb2⟩ := hp1 C D (Or.inr (Or.inl (hInL x₂ C D hu₂)))
            exact hdyadic_cmp r j _ _ _ _ ha1 ha2 hb1 hb2
        · rcases hpair with ⟨_, f, rfl⟩ | ⟨_, f, rfl⟩
          · obtain ⟨r, hc1, hc2⟩ := hfull_props _ C D (hInR y₂ C D hu₂)
            obtain ⟨j, ha1, ha2⟩ := hp1 A B (Or.inr (Or.inl (hInL x₁ A B hu₁)))
            exact (hdyadic_cmp r j _ _ _ _ hc1 hc2 ha1 ha2).symm
          · obtain ⟨r, ha1, ha2⟩ := hfull_props _ A B (hInL x₁ A B hu₁)
            obtain ⟨j, hc1, hc2⟩ := hp1 C D (Or.inr (Or.inr (hInR y₂ C D hu₂)))
            exact hdyadic_cmp r j _ _ _ _ ha1 ha2 hc1 hc2
      · rcases u₂ with ⟨⟩ | (x₂ | y₂)
        · exact (hn₁ trivial).elim
        · rcases hpair with ⟨_, f, rfl⟩ | ⟨_, f, rfl⟩
          · obtain ⟨r, ha1, ha2⟩ := hfull_props _ A B (hInR y₁ A B hu₁)
            obtain ⟨j, hc1, hc2⟩ := hp1 C D (Or.inr (Or.inl (hInL x₂ C D hu₂)))
            exact hdyadic_cmp r j _ _ _ _ ha1 ha2 hc1 hc2
          · obtain ⟨r, hc1, hc2⟩ := hfull_props _ C D (hInL x₂ C D hu₂)
            obtain ⟨j, ha1, ha2⟩ := hp1 A B (Or.inr (Or.inr (hInR y₁ A B hu₁)))
            exact (hdyadic_cmp r j _ _ _ _ hc1 hc2 ha1 ha2).symm
        · rcases hpair with ⟨_, f, rfl⟩ | ⟨htR, _⟩
          · obtain ⟨r, ha1, ha2⟩ := hfull_props _ A B (hInR y₁ A B hu₁)
            obtain ⟨j, hb1, hb2⟩ := hp1 C D (Or.inr (Or.inr (hInR y₂ C D hu₂)))
            exact hdyadic_cmp r j _ _ _ _ ha1 ha2 hb1 hb2
          · exact (ih tR htR).2 y₁ y₂ (fun h ↦ hne (h ▸ rfl))
              (fun h ↦ hn₁ ⟨y₁, h, rfl⟩) (fun h ↦ hn₂ ⟨y₂, h, rfl⟩) A B C D hu₁ hu₂

/-- **Forward Direction of Humphries–Wu**: for every good binary tree `t` of height `k + 1`
(`k ≥ 0`), `t.toUnrootedGraph` is a semi-regular full Steiner topology. -/
theorem isSemiRegularTree_toUnrootedGraph_of_isGoodBinary {k : ℕ} {t : BinaryTree}
    (ht : t.IsGoodBinary (k + 1)) : IsSemiRegularTree t.toUnrootedGraph := by
  cases t with
  | leaf => exact False.elim ht
  | node L R =>
    change IsSemiRegularTree (BinaryTree.unrootJoin L R)
    refine ⟨isFullSteinerTopology_unrootJoin L R, ?_⟩
    have hinl_pair : ∀ (L₀ R₀ : BinaryTree),
        (BinaryTree.node L₀ R₀).IsGoodBinary (k + 1) →
        ∀ (x : L₀.Vertices) (v : L₀.Vertices ⊕ R₀.Vertices),
          (.inl x : L₀.Vertices ⊕ R₀.Vertices) ≠ v →
          (by classical exact (BinaryTree.unrootJoin L₀ R₀).degree (.inl x)) = 3 →
          (by classical exact (BinaryTree.unrootJoin L₀ R₀).degree v) = 3 →
          IsSemiRegularPair (BinaryTree.unrootJoin L₀ R₀) (.inl x) v := by
      intro L₀ R₀ ht₀ x v hne_xv hdu hdv
      have hInL : ∀ z : L₀.Vertices, ∀ P₁ P₂, BinaryTree.subTreeAt z = .node P₁ P₂ →
          BinaryTree.InternalNodeOf L₀ P₁ P₂ := fun z P₁ P₂ hz ↦ by
        simpa [BinaryTree.subTreeAt_rootVertex] using
          BinaryTree.internalNodeOf_subTreeAt_of_mem (z₁ := L₀.rootVertex) (z₂ := z)
            (by rw [BinaryTree.subtreeVertices_rootVertex]; trivial) hz
      have hx_false : BinaryTree.isLeafVertex x = false := by
        rw [degree_unrootJoin] at hdu
        cases h : BinaryTree.isLeafVertex x <;> simp [h] at hdu ⊢
      obtain ⟨A, B, hx⟩ := (BinaryTree.isLeafVertex_false_iff_exists_node x).mp hx_false
      cases v with
      | inr y =>
        have hy_false : BinaryTree.isLeafVertex y = false := by
          rw [degree_unrootJoin] at hdv
          cases h : BinaryTree.isLeafVertex y <;> simp [h] at hdv ⊢
        obtain ⟨C, D, hy⟩ := (BinaryTree.isLeafVertex_false_iff_exists_node y).mp hy_false
        obtain ⟨cL, cR, _, _, _, _, _, _, _, _, _, hx_out⟩ :=
          offPath_counts_unrootJoin_inl L₀ R₀ x hx (.inr y)
        obtain ⟨hx_off, hcL_cnt, hcR_cnt⟩ := hx_out (fun ⟨_, _, h⟩ ↦ nomatch h)
        obtain ⟨dL, dR, _, _, _, _, _, _, _, _, _, hy_out⟩ :=
          offPath_counts_unrootJoin_inl R₀ L₀ y hy (.inr x)
        obtain ⟨hy_off_swap, hdL_cnt_swap, hdR_cnt_swap⟩ := hy_out (fun ⟨_, _, h⟩ ↦ nomatch h)
        let e_comm := BinaryTree.unrootJoinComm R₀ L₀
        have hy_off : offPathNeighbors (BinaryTree.unrootJoin L₀ R₀) (.inr y) (.inl x) =
            {.inr dL, .inr dR} := by
          ext w
          cases w with
          | inl wL =>
            have h := Iso.offPathNeighbors_iff e_comm (.inl y) (.inr x) (.inr wL)
            simpa [e_comm, hy_off_swap] using h
          | inr wR =>
            have h := Iso.offPathNeighbors_iff e_comm (.inl y) (.inr x) (.inl wR)
            simpa [e_comm, hy_off_swap] using h
        have hdL_cnt : leafBranchCount (BinaryTree.unrootJoin L₀ R₀) (.inr dL) (.inr y) =
            C.leafCount := by
          simpa [e_comm] using
            (Iso.leafBranchCount_eq e_comm (.inl dL) (.inl y)).trans hdL_cnt_swap
        have hdR_cnt : leafBranchCount (BinaryTree.unrootJoin L₀ R₀) (.inr dR) (.inr y) =
            D.leafCount := by
          simpa [e_comm] using
            (Iso.leafBranchCount_eq e_comm (.inl dR) (.inl y)).trans hdR_cnt_swap
        have hcmp := (incomparable_good_semiRegular (k + 1) (.node L₀ R₀) ht₀).2
          (.inr (.inl x)) (.inr (.inr y)) (fun h ↦ nomatch (Sum.inr.inj h))
          (fun ⟨_, _, h⟩ ↦ nomatch (Sum.inr.inj h)) (fun ⟨_, _, h⟩ ↦ nomatch (Sum.inr.inj h))
          A B C D hx hy
        rw [isSemiRegularPair_iff_min_ge_max hx_off hy_off, hcL_cnt, hcR_cnt, hdL_cnt, hdR_cnt]
        exact hcmp
      | inl x' =>
        have hxx' : x ≠ x' := fun h ↦ hne_xv (congrArg Sum.inl h)
        have hx'_false : BinaryTree.isLeafVertex x' = false := by
          rw [degree_unrootJoin] at hdv
          cases h : BinaryTree.isLeafVertex x' <;> simp [h] at hdv ⊢
        obtain ⟨C, D, hx'⟩ := (BinaryTree.isLeafVertex_false_iff_exists_node x').mp hx'_false
        have hdesc : ∀ (u₁ u₂ : L₀.Vertices) (P₁ P₂ Q₁ Q₂ : BinaryTree),
            u₁ ≠ u₂ → u₂ ∈ BinaryTree.subtreeVertices u₁ →
            BinaryTree.subTreeAt u₁ = .node P₁ P₂ →
            BinaryTree.subTreeAt u₂ = .node Q₁ Q₂ →
            IsSemiRegularPair (BinaryTree.unrootJoin L₀ R₀) (.inl u₁) (.inl u₂) := by
          intro u₁ u₂ P₁ P₂ Q₁ Q₂ hne₁₂ hmem₂ hu₁ hu₂
          obtain ⟨cL, cR, p, hcLP₁, hcRP₂, hsub_u₁, hdisj, _, _, h_inL, h_inR, _⟩ :=
            offPath_counts_unrootJoin_inl L₀ R₀ u₁ hu₁ (.inl u₂)
          have hu₁_not_u₂ : u₁ ∉ BinaryTree.subtreeVertices u₂ := by
            intro hu₁_in
            have hle1 := BinaryTree.subTreeAt_leafCount_le hu₁_in
            rcases hsub_u₁ ▸ hmem₂ with rfl | hL | hR
            · exact hne₁₂ rfl
            · have hle2 := BinaryTree.subTreeAt_leafCount_le hL
              have := P₂.leafCount_pos
              simp only [hu₁, hu₂, hcLP₁, BinaryTree.leafCount_node] at hle1 hle2
              omega
            · have hle2 := BinaryTree.subTreeAt_leafCount_le hR
              have := P₁.leafCount_pos
              simp only [hu₁, hu₂, hcRP₂, BinaryTree.leafCount_node] at hle1 hle2
              omega
          obtain ⟨dL, dR, _, _, _, _, _, _, _, _, _, hu₂_out⟩ :=
            offPath_counts_unrootJoin_inl L₀ R₀ u₂ hu₂ (.inl u₁)
          obtain ⟨hu₂_off, hdL_cnt, hdR_cnt⟩ :=
            hu₂_out (fun ⟨w, hw, h⟩ ↦ hu₁_not_u₂ (Sum.inl.inj h ▸ hw))
          obtain ⟨q, _, hP_good, hP_le_L⟩ :=
            internalNode_isGood_and_le (k + 1) (.node L₀ R₀) P₁ P₂ ht₀
              (Or.inr (Or.inl (hInL u₁ P₁ P₂ hu₁)))
          have hP_le_L₀ : P₁.leafCount + P₂.leafCount ≤ L₀.leafCount := by
            have := BinaryTree.subTreeAt_leafCount_le (z₁ := L₀.rootVertex) (z₂ := u₁)
              (by rw [BinaryTree.subtreeVertices_rootVertex]; trivial)
            simpa [BinaryTree.subTreeAt_rootVertex, hu₁] using this
          have hQ_le_R₀ : max Q₁.leafCount Q₂.leafCount ≤ R₀.leafCount :=
            max_internalNode_le_sibling k L₀ R₀ Q₁ Q₂ ht₀ (hInL u₂ Q₁ Q₂ hu₂)
          rcases hsub_u₁ ▸ hmem₂ with rfl | hL | hR
          · exact (hne₁₂ rfl).elim
          · obtain ⟨hu₁_off, hcnt1, hcnt2⟩ := h_inL ⟨u₂, hL, rfl⟩
            have hInP₁ : BinaryTree.InternalNodeOf P₁ Q₁ Q₂ :=
              hcLP₁ ▸ BinaryTree.internalNodeOf_subTreeAt_of_mem hL hu₂
            have hQ_le_P₂ : max Q₁.leafCount Q₂.leafCount ≤ P₂.leafCount :=
              max_internalNode_le_sibling q P₁ P₂ Q₁ Q₂ hP_good hInP₁
            rw [isSemiRegularPair_iff_min_ge_max hu₁_off hu₂_off, hcnt1, hcnt2, hdL_cnt, hdR_cnt]
            exact Or.inr (le_min hQ_le_P₂ (by omega))
          · obtain ⟨hu₁_off, hcnt1, hcnt2⟩ := h_inR ⟨u₂, hR, rfl⟩
            have hInP₂ : BinaryTree.InternalNodeOf P₂ Q₁ Q₂ :=
              hcRP₂ ▸ BinaryTree.internalNodeOf_subTreeAt_of_mem hR hu₂
            have hP_swap : (BinaryTree.node P₂ P₁).IsGoodBinary (q + 1) := by
              cases q with
              | zero => exact ⟨hP_good.2, hP_good.1⟩
              | succ _ => exact hP_good.symm
            have hQ_le_P₁ : max Q₁.leafCount Q₂.leafCount ≤ P₁.leafCount :=
              max_internalNode_le_sibling q P₂ P₁ Q₁ Q₂ hP_swap hInP₂
            rw [isSemiRegularPair_iff_min_ge_max hu₁_off hu₂_off, hcnt1, hcnt2, hdL_cnt, hdR_cnt]
            exact Or.inr (le_min hQ_le_P₁ (by omega))
        by_cases hx'_in_x : x' ∈ BinaryTree.subtreeVertices x
        · exact hdesc x x' A B C D hxx' hx'_in_x hx hx'
        · by_cases hx_in_x' : x ∈ BinaryTree.subtreeVertices x'
          · exact (hdesc x' x C D A B hxx'.symm hx_in_x' hx' hx).symm
          · obtain ⟨cL, cR, _, _, _, _, _, _, _, _, _, hx_out⟩ :=
              offPath_counts_unrootJoin_inl L₀ R₀ x hx (.inl x')
            obtain ⟨hx_off, hcL_cnt, hcR_cnt⟩ :=
              hx_out (fun ⟨w, hw, h⟩ ↦ hx'_in_x (Sum.inl.inj h ▸ hw))
            obtain ⟨dL, dR, _, _, _, _, _, _, _, _, _, hx'_out⟩ :=
              offPath_counts_unrootJoin_inl L₀ R₀ x' hx' (.inl x)
            obtain ⟨hx'_off, hdL_cnt, hdR_cnt⟩ :=
              hx'_out (fun ⟨w, hw, h⟩ ↦ hx_in_x' (Sum.inl.inj h ▸ hw))
            have hcmp := (incomparable_good_semiRegular (k + 1) (.node L₀ R₀) ht₀).2
              (.inr (.inl x)) (.inr (.inl x')) (fun h ↦ hxx' (Sum.inl.inj (Sum.inr.inj h)))
              (fun ⟨w, hw, h⟩ ↦ hx_in_x' (Sum.inl.inj (Sum.inr.inj h) ▸ hw))
              (fun ⟨w, hw, h⟩ ↦ hx'_in_x (Sum.inl.inj (Sum.inr.inj h) ▸ hw))
              A B C D hx hx'
            rw [isSemiRegularPair_iff_min_ge_max hx_off hx'_off, hcL_cnt, hcR_cnt, hdL_cnt,
              hdR_cnt]
            exact hcmp
    intro u v hne hdu hdv
    cases u with
    | inl x => exact hinl_pair L R ht x v hne hdu hdv
    | inr y =>
      have ht_swap : (BinaryTree.node R L).IsGoodBinary (k + 1) := by
        cases k with
        | zero => exact ⟨ht.2, ht.1⟩
        | succ _ => exact ht.symm
      let e_comm := BinaryTree.unrootJoinComm R L
      have hne_swap : (.inl y : R.Vertices ⊕ L.Vertices) ≠ e_comm.symm v :=
        fun h ↦ hne (by simpa [e_comm] using congrArg e_comm h)
      have hdu_swap : (by classical exact (BinaryTree.unrootJoin R L).degree (.inl y)) = 3 := by
        classical
        have hdeg := e_comm.degree_eq (.inl y)
        rw [show e_comm (.inl y) = .inr y from BinaryTree.unrootJoinComm_apply_inl R L y] at hdeg
        exact hdeg.symm.trans hdu
      have hdv_swap :
          (by classical exact (BinaryTree.unrootJoin R L).degree (e_comm.symm v)) = 3 := by
        classical exact (e_comm.symm.degree_eq v).trans hdv
      have hsr := hinl_pair R L ht_swap y (e_comm.symm v) hne_swap hdu_swap hdv_swap
      simpa [e_comm] using
        (Iso.isSemiRegularPair_iff e_comm (.inl y) (e_comm.symm v)).mpr hsr

/-! ### 4. Converse Direction and Full Humphries–Wu Characterization -/

private lemma isCentroidBalanced_subTreeAt_of_parent_bound :
    ∀ (n : ℕ) (L₀ R₀ : BinaryTree),
      IsSemiRegularTree (BinaryTree.unrootJoin L₀ R₀) →
      ∀ (x : L₀.Vertices), (BinaryTree.subTreeAt x).leafCount ≤ n →
        (∀ u ∈ BinaryTree.subtreeVertices x, ∀ P₁ P₂ : BinaryTree,
          BinaryTree.subTreeAt u = .node P₁ P₂ →
          max P₁.leafCount P₂.leafCount ≤
            L₀.leafCount + R₀.leafCount - (P₁.leafCount + P₂.leafCount)) →
        BinaryTree.IsCentroidBalanced (BinaryTree.subTreeAt x) := by
  intro n; induction n with
  | zero =>
    intro _ _ _ x h0
    have := (BinaryTree.subTreeAt x).leafCount_pos; omega
  | succ n ih =>
    intro L₀ R₀ hsr x hle hbd
    cases hx : BinaryTree.subTreeAt x with
    | leaf => trivial
    | node P₁ P₂ =>
      obtain ⟨cL, cR, p, hcLP₁, hcRP₂, hsub_x, hdisj, hx_notL, hx_notR, hall_x⟩ :=
        offPath_counts_unrootJoin_inl_all L₀ R₀ x hx
      rw [hx] at hle
      have hP₁_pos := P₁.leafCount_pos
      have hP₂_pos := P₂.leafCount_pos
      simp only [BinaryTree.leafCount_node] at hle
      have hbal_P₁ : BinaryTree.IsCentroidBalanced P₁ := by
        rw [← hcLP₁]
        exact ih L₀ R₀ hsr cL (by rw [hcLP₁]; omega) fun u hu Q₁ Q₂ hQ ↦
          hbd u (hsub_x ▸ Or.inr (Or.inl hu)) Q₁ Q₂ hQ
      have hbal_P₂ : BinaryTree.IsCentroidBalanced P₂ := by
        rw [← hcRP₂]
        exact ih L₀ R₀ hsr cR (by rw [hcRP₂]; omega) fun u hu Q₁ Q₂ hQ ↦
          hbd u (hsub_x ▸ Or.inr (Or.inr hu)) Q₁ Q₂ hQ
      have hdeg3 : ∀ z : L₀.Vertices, ∀ Q₁ Q₂, BinaryTree.subTreeAt z = .node Q₁ Q₂ →
          (by classical exact (BinaryTree.unrootJoin L₀ R₀).degree (.inl z)) = 3 := by
        intro z Q₁ Q₂ hz
        rw [degree_unrootJoin]
        have hf : BinaryTree.isLeafVertex z = false :=
          (BinaryTree.isLeafVertex_false_iff_exists_node z).mpr ⟨Q₁, Q₂, hz⟩
        simp [hf]
      have hx_par_bd := hbd x (BinaryTree.self_mem_subtreeVertices x) P₁ P₂ hx
      refine ⟨hbal_P₁, hbal_P₂, ?_, ?_, ?_⟩
      · intro C D hCD
        obtain ⟨v, hv_R, hv⟩ :=
          BinaryTree.exists_mem_subtreeVertices_of_internalNodeOf cR (hcRP₂.symm ▸ hCD)
        have hxv : x ≠ v := fun h ↦ hx_notR (h ▸ hv_R)
        have hx_not_v : x ∉ BinaryTree.subtreeVertices v := by
          intro h_in
          have h1 := BinaryTree.subTreeAt_leafCount_le h_in
          have h2 := BinaryTree.subTreeAt_leafCount_le hv_R
          simp only [hx, hv, hcRP₂, BinaryTree.leafCount_node] at h1 h2
          omega
        obtain ⟨hx_off, hcL_cnt, hp_cnt⟩ := (hall_x (.inl v)).2.1 ⟨v, hv_R, rfl⟩
        obtain ⟨dL, dR, _, _, _, _, _, _, _, _, _, hv_out⟩ :=
          offPath_counts_unrootJoin_inl L₀ R₀ v hv (.inl x)
        obtain ⟨hv_off, hdL_cnt, hdR_cnt⟩ :=
          hv_out (fun ⟨w, hw, h⟩ ↦ hx_not_v (Sum.inl.inj h ▸ hw))
        have hpair := hsr.2 (.inl x) (.inl v) (fun h ↦ hxv (Sum.inl.inj h))
          (hdeg3 x P₁ P₂ hx) (hdeg3 v C D hv)
        rw [isSemiRegularPair_iff_min_ge_max hx_off hv_off, hcL_cnt, hp_cnt, hdL_cnt, hdR_cnt]
          at hpair
        have hCD_le_P₂ : C.leafCount + D.leafCount ≤ P₂.leafCount := by
          have := BinaryTree.subTreeAt_leafCount_le hv_R
          simpa [hv, hcRP₂] using this
        have hC_pos := C.leafCount_pos
        have hD_pos := D.leafCount_pos
        rcases hpair with hbad | hok
        · omega
        · exact (le_min_iff.mp hok).1
      · intro A B hAB
        obtain ⟨v, hv_L, hv⟩ :=
          BinaryTree.exists_mem_subtreeVertices_of_internalNodeOf cL (hcLP₁.symm ▸ hAB)
        have hxv : x ≠ v := fun h ↦ hx_notL (h ▸ hv_L)
        have hx_not_v : x ∉ BinaryTree.subtreeVertices v := by
          intro h_in
          have h1 := BinaryTree.subTreeAt_leafCount_le h_in
          have h2 := BinaryTree.subTreeAt_leafCount_le hv_L
          simp only [hx, hv, hcLP₁, BinaryTree.leafCount_node] at h1 h2
          omega
        obtain ⟨hx_off, hcR_cnt, hp_cnt⟩ := (hall_x (.inl v)).1 ⟨v, hv_L, rfl⟩
        obtain ⟨dL, dR, _, _, _, _, _, _, _, _, _, hv_out⟩ :=
          offPath_counts_unrootJoin_inl L₀ R₀ v hv (.inl x)
        obtain ⟨hv_off, hdL_cnt, hdR_cnt⟩ :=
          hv_out (fun ⟨w, hw, h⟩ ↦ hx_not_v (Sum.inl.inj h ▸ hw))
        have hpair := hsr.2 (.inl x) (.inl v) (fun h ↦ hxv (Sum.inl.inj h))
          (hdeg3 x P₁ P₂ hx) (hdeg3 v A B hv)
        rw [isSemiRegularPair_iff_min_ge_max hx_off hv_off, hcR_cnt, hp_cnt, hdL_cnt, hdR_cnt]
          at hpair
        have hAB_le_P₁ : A.leafCount + B.leafCount ≤ P₁.leafCount := by
          have := BinaryTree.subTreeAt_leafCount_le hv_L
          simpa [hv, hcLP₁] using this
        have hA_pos := A.leafCount_pos
        have hB_pos := B.leafCount_pos
        rcases hpair with hbad | hok
        · omega
        · exact (le_min_iff.mp hok).1
      · intro A B C D hAB hCD
        obtain ⟨v₁, hv₁_L, hv₁⟩ :=
          BinaryTree.exists_mem_subtreeVertices_of_internalNodeOf cL (hcLP₁.symm ▸ hAB)
        obtain ⟨v₂, hv₂_R, hv₂⟩ :=
          BinaryTree.exists_mem_subtreeVertices_of_internalNodeOf cR (hcRP₂.symm ▸ hCD)
        have hv₁₂ : v₁ ≠ v₂ := fun h ↦ Set.disjoint_left.mp hdisj hv₁_L (h ▸ hv₂_R)
        have hv₂_not_v₁ : v₂ ∉ BinaryTree.subtreeVertices v₁ := fun h ↦ by
          have htrans : ∀ {T₀ : BinaryTree} {a b c : T₀.Vertices},
              a ∈ BinaryTree.subtreeVertices b → b ∈ BinaryTree.subtreeVertices c →
              a ∈ BinaryTree.subtreeVertices c := by
            intro T₀; induction T₀ with
            | leaf => intro _ _ _ _ _; trivial
            | node _ _ ihl ihr =>
              rintro a b (⟨⟩ | (c₁ | c₂)) hab hbc
              · trivial
              · obtain ⟨b', hb', rfl⟩ := hbc
                obtain ⟨a', ha', rfl⟩ := hab
                exact ⟨a', ihl ha' hb', rfl⟩
              · obtain ⟨b', hb', rfl⟩ := hbc
                obtain ⟨a', ha', rfl⟩ := hab
                exact ⟨a', ihr ha' hb', rfl⟩
          exact Set.disjoint_left.mp hdisj (htrans h hv₁_L) hv₂_R
        have hv₁_not_v₂ : v₁ ∉ BinaryTree.subtreeVertices v₂ := fun h ↦ by
          have htrans : ∀ {T₀ : BinaryTree} {a b c : T₀.Vertices},
              a ∈ BinaryTree.subtreeVertices b → b ∈ BinaryTree.subtreeVertices c →
              a ∈ BinaryTree.subtreeVertices c := by
            intro T₀; induction T₀ with
            | leaf => intro _ _ _ _ _; trivial
            | node _ _ ihl ihr =>
              rintro a b (⟨⟩ | (c₁ | c₂)) hab hbc
              · trivial
              · obtain ⟨b', hb', rfl⟩ := hbc
                obtain ⟨a', ha', rfl⟩ := hab
                exact ⟨a', ihl ha' hb', rfl⟩
              · obtain ⟨b', hb', rfl⟩ := hbc
                obtain ⟨a', ha', rfl⟩ := hab
                exact ⟨a', ihr ha' hb', rfl⟩
          exact Set.disjoint_right.mp hdisj (htrans h hv₂_R) hv₁_L
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hv₁_out⟩ :=
          offPath_counts_unrootJoin_inl L₀ R₀ v₁ hv₁ (.inl v₂)
        obtain ⟨hv₁_off, ha_cnt, hb_cnt⟩ :=
          hv₁_out (fun ⟨w, hw, h⟩ ↦ hv₂_not_v₁ (Sum.inl.inj h ▸ hw))
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hv₂_out⟩ :=
          offPath_counts_unrootJoin_inl L₀ R₀ v₂ hv₂ (.inl v₁)
        obtain ⟨hv₂_off, hc_cnt, hd_cnt⟩ :=
          hv₂_out (fun ⟨w, hw, h⟩ ↦ hv₁_not_v₂ (Sum.inl.inj h ▸ hw))
        have hpair := hsr.2 (.inl v₁) (.inl v₂) (fun h ↦ hv₁₂ (Sum.inl.inj h))
          (hdeg3 v₁ A B hv₁) (hdeg3 v₂ C D hv₂)
        rwa [isSemiRegularPair_iff_min_ge_max hv₁_off hv₂_off, ha_cnt, hb_cnt, hc_cnt, hd_cnt]
          at hpair

/-- **Converse Direction of Humphries–Wu**: every semi-regular full Steiner topology `G` with `d`
leaves satisfying `2^k < d ≤ 2^{k+1}` is isomorphic to
`(BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph`. -/
theorem iso_goodUnrooted_of_isSemiRegularTree {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} (hG : IsSemiRegularTree G) {k : ℕ}
    (hk_gt : 2 ^ k < (by classical exact (leafFinset G).card))
    (hk_le : (by classical exact (leafFinset G).card) ≤ 2 ^ (k + 1)) :
    Nonempty (G ≃g (BinaryTree.goodBinaryOfLeaves k
      (by classical exact (leafFinset G).card)).toUnrootedGraph) := by
  classical
  let d := (leafFinset G).card
  change 2 ^ k < d at hk_gt
  change d ≤ 2 ^ (k + 1) at hk_le
  -- Helper converting TreeIso (.node L R) (goodBinaryOfLeaves k d) to graph isomorphism
  have hfinish_iso : ∀ (T_L T_R : BinaryTree),
      (BinaryTree.node T_L T_R).IsGoodBinary (k + 1) →
      T_L.leafCount + T_R.leafCount = d →
      (G ≃g BinaryTree.unrootJoin T_L T_R) →
      Nonempty (G ≃g (BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph) := by
    intro T_L T_R hgood_LR hsum_LR eG
    have hgood_target := BinaryTree.isGoodBinary_goodBinaryOfLeaves hk_gt hk_le
    have hleaf_target := BinaryTree.leafCount_goodBinaryOfLeaves hk_gt hk_le
    have ht_iso := BinaryTree.treeIso_of_isGoodBinary_eq_leafCount hgood_LR hgood_target
      (by simpa [BinaryTree.leafCount_node, hleaf_target] using hsum_LR)
    cases hgb : BinaryTree.goodBinaryOfLeaves k d with
    | leaf =>
      rw [hgb] at hgood_target
      exact False.elim hgood_target
    | node gL gR =>
      rw [hgb] at ht_iso
      exact ⟨eG.trans (TreeIso.unrootJoinIso ht_iso)⟩
  -- Helper relating leafBranchCount across any edge x ~ y via exists_iso_unrootJoin_of_adj
  have hedge_branch_info : ∀ {x y : V}, G.Adj x y →
      ∃ (T_L T_R : BinaryTree) (e : G ≃g BinaryTree.unrootJoin T_L T_R),
        e x = .inl T_L.rootVertex ∧ e y = .inr T_R.rootVertex ∧
        leafBranchCount G x y = T_L.leafCount ∧
        leafBranchCount G y x = T_R.leafCount ∧
        T_L.leafCount + T_R.leafCount = d := by
    intro x y hxy
    obtain ⟨T_L, T_R, e, hex, hey, _, _⟩ := exists_iso_unrootJoin_of_adj hG.1 hxy
    have hd_eq : (leafFinset (BinaryTree.unrootJoin T_L T_R)).card = d := by
      rw [Iso.leafFinset_eq e, Finset.card_map]
    have hsum : T_L.leafCount + T_R.leafCount = d :=
      (card_leafFinset_unrootJoin T_L T_R).symm.trans hd_eq
    have hcnt_L : leafBranchCount (BinaryTree.unrootJoin T_L T_R)
        (.inl T_L.rootVertex) (.inr T_R.rootVertex) = T_L.leafCount := by
      cases hTL : T_L with
      | leaf =>
        have hbr : (BinaryTree.unrootJoin .leaf T_R).bridgeReachSet (.inl ())
          (.inr T_R.rootVertex) =
            {.inl ()} := by
          have hN : (BinaryTree.unrootJoin .leaf T_R).neighborSet (.inl ()) =
            {.inr T_R.rootVertex} := by
            ext z
            rcases z with z₁ | z₂
            · cases z₁
              exact ⟨fun h ↦ ((BinaryTree.unrootJoin .leaf T_R).ne_of_adj h rfl).elim,
                fun h ↦ nomatch h⟩
            · rw [_root_.SimpleGraph.mem_neighborSet, Set.mem_singleton_iff,
                BinaryTree.unrootJoin_adj_inl_inr .leaf T_R () z₂, Sum.inr.injEq]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨BinaryTree.rootVertex_leaf.symm, h⟩⟩
          have hd :=
            (isTree_unrootJoin .leaf T_R).bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff
              ((BinaryTree.unrootJoin_adj_inl_inr .leaf T_R () T_R.rootVertex).mpr
                ⟨BinaryTree.rootVertex_leaf.symm, rfl⟩)
          simpa [hN] using hd
        have hl : (.inl () : BinaryTree.leaf.Vertices ⊕ T_R.Vertices) ∈
            leafSet (BinaryTree.unrootJoin .leaf T_R) := by
          rw [← mem_leafFinset, mem_leafFinset_iff_degree_eq_one,
            degree_unrootJoin]
          rfl
        have hinter : leafSet (BinaryTree.unrootJoin .leaf T_R) ∩ {.inl ()} = {.inl ()} :=
          Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hl)
        simp [leafBranchCount_eq_ncard, hbr, hinter]
      | node A B =>
        let rAB : (BinaryTree.node A B).Vertices := (BinaryTree.node A B).rootVertex
        obtain ⟨_, _, p, _, _, _, _, _, _, hN_eq, _, _, hbr_p, hcnt_A, hcnt_B, hcnt_p⟩ :=
          BinaryTree.internal_neighbors_unrootJoin_inl (.node A B) T_R rAB
            (A := A) (B := B) rfl
        have hp_eq : p = .inr T_R.rootVertex := by
          have hadj : (.inr T_R.rootVertex : (BinaryTree.node A B).Vertices ⊕ T_R.Vertices) ∈
              (BinaryTree.unrootJoin (.node A B) T_R).neighborSet (.inl rAB) :=
            (BinaryTree.unrootJoin_adj_inl_inr (.node A B) T_R rAB T_R.rootVertex).mpr
              ⟨rfl, rfl⟩
          rw [hN_eq] at hadj
          rcases hadj with h | h | h
          · exact nomatch h
          · exact nomatch h
          · exact h.symm
        subst hp_eq
        dsimp only [rAB] at hbr_p hcnt_p
        rw [BinaryTree.subtreeVertices_rootVertex] at hbr_p
        have hbr_compl : (BinaryTree.unrootJoin (.node A B) T_R).bridgeReachSet
            (.inl (BinaryTree.node A B).rootVertex) (.inr T_R.rootVertex) =
              Sum.inl '' Set.univ := by
          ext z
          have hbr_edge := (isTree_unrootJoin (.node A B) T_R).isBridge_of_adj
            ((BinaryTree.unrootJoin_adj_inr_inl (.node A B) T_R T_R.rootVertex
              (BinaryTree.node A B).rootVertex).mpr ⟨rfl, rfl⟩)
          have htree_join := isTree_unrootJoin (.node A B) T_R
          rw [htree_join.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_edge,
            hbr_p, Set.notMem_compl_iff]
        have htot :
            (leafSet (BinaryTree.unrootJoin (.node A B) T_R)).ncard =
              (BinaryTree.node A B).leafCount + T_R.leafCount := by
          rw [← coe_leafFinset, Set.ncard_coe_finset, card_leafFinset_unrootJoin]
        have hp_val :
            (leafSet (BinaryTree.unrootJoin (.node A B) T_R) ∩
              (Sum.inl '' Set.univ)ᶜ).ncard = T_R.leafCount := by
          rw [← hbr_p]
          simpa [leafBranchCount_eq_ncard, BinaryTree.leafCount_node] using hcnt_p
        have hpart : leafSet (BinaryTree.unrootJoin (.node A B) T_R) =
            (leafSet (BinaryTree.unrootJoin (.node A B) T_R) ∩ (Sum.inl '' Set.univ)) ∪
            (leafSet (BinaryTree.unrootJoin (.node A B) T_R) ∩ (Sum.inl '' Set.univ)ᶜ) :=
          (Set.inter_union_compl _ _).symm
        have hdisj :
            Disjoint (leafSet (BinaryTree.unrootJoin (.node A B) T_R) ∩ (Sum.inl '' Set.univ))
              (leafSet (BinaryTree.unrootJoin (.node A B) T_R) ∩ (Sum.inl '' Set.univ)ᶜ) :=
          Disjoint.inter_left' _ (Disjoint.inter_right' _ disjoint_compl_right)
        have hnc : (leafSet (BinaryTree.unrootJoin (.node A B) T_R)).ncard =
            (leafSet (BinaryTree.unrootJoin (.node A B) T_R) ∩ (Sum.inl '' Set.univ)).ncard +
            (leafSet (BinaryTree.unrootJoin (.node A B) T_R) ∩ (Sum.inl '' Set.univ)ᶜ).ncard := by
          conv_lhs => rw [hpart]
          exact Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
        rw [leafBranchCount_eq_ncard, hbr_compl]
        omega
    have hcnt_x : leafBranchCount G x y = T_L.leafCount := by
      rw [← Iso.leafBranchCount_eq e x y, hex, hey, hcnt_L]
    have hcnt_y : leafBranchCount G y x = T_R.leafCount := by
      have hbr := hG.1.1.isBridge_of_adj hxy
      have hpart : leafSet G =
          (leafSet G ∩ G.bridgeReachSet x y) ∪ (leafSet G ∩ G.bridgeReachSet y x) := by
        ext z
        simp only [Set.mem_union, Set.mem_inter_iff]
        refine ⟨fun hz ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        by_cases h1 : z ∈ G.bridgeReachSet x y
        · exact Or.inl ⟨hz, h1⟩
        · exact Or.inr ⟨hz,
            (hG.1.1.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr z).mpr h1⟩
      have hdisj : Disjoint (leafSet G ∩ G.bridgeReachSet x y)
          (leafSet G ∩ G.bridgeReachSet y x) :=
        Disjoint.inter_left' _ (Disjoint.inter_right' _ hbr.disjoint_bridgeReachSet)
      have htot : (leafSet G).ncard = d := by
        rw [← coe_leafFinset G, Set.ncard_coe_finset]
      have hnc : (leafSet G).ncard = leafBranchCount G x y + leafBranchCount G y x := by
        rw [leafBranchCount_eq_ncard, leafBranchCount_eq_ncard]
        conv_lhs => rw [hpart]
        exact Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
      omega
    exact ⟨T_L, T_R, e, hex, hey, hcnt_x, hcnt_y, hsum⟩
  cases k with
  | zero =>
    change 1 < d at hk_gt
    change d ≤ 2 at hk_le
    have hd2 : d = 2 := by omega
    have hne_L : (leafFinset G).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne_L
    have hdeg_pos : 0 < G.degree x := by rcases hG.1.2 x with h | h <;> omega
    rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree] at hdeg_pos
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hdeg_pos
    obtain ⟨T_L, T_R, e, _, _, _, _, hsum⟩ := hedge_branch_info ((G.mem_neighborFinset _ _).mp hy)
    have h1 := T_L.leafCount_pos
    have h2 := T_R.leafCount_pos
    have hTL1 : T_L = .leaf := BinaryTree.leafCount_eq_one_iff.mp (by omega)
    have hTR1 : T_R = .leaf := BinaryTree.leafCount_eq_one_iff.mp (by omega)
    exact hfinish_iso T_L T_R (by rw [hTL1, hTR1]; exact ⟨trivial, trivial⟩) hsum e
  | succ k' =>
    have hd3 : 3 ≤ d := by
      have : 2 ≤ 2 ^ (k' + 1) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_le_succ (Nat.zero_le k'))
      omega
    let maxBranch (z : V) : ℕ := (G.neighborFinset z).sup fun w ↦ leafBranchCount G w z
    have huniv_ne : (Finset.univ : Finset V).Nonempty :=
      let ⟨v₀⟩ := hG.1.1.connected.nonempty; ⟨v₀, Finset.mem_univ v₀⟩
    obtain ⟨z_star, _, hz_min⟩ := (Finset.univ : Finset V).exists_min_image maxBranch huniv_ne
    have hN_ne : ∀ z : V, (G.neighborFinset z).Nonempty := fun z ↦ by
      rw [← Finset.card_pos, _root_.SimpleGraph.card_neighborFinset_eq_degree]
      rcases hG.1.2 z with h | h <;> omega
    -- Prove 2 * maxBranch z_star ≤ d
    have hcentroid : 2 * maxBranch z_star ≤ d := by
      by_contra! hgt
      obtain ⟨w, hw_mem, hw_max⟩ :=
        Finset.exists_mem_eq_sup (G.neighborFinset z_star) (hN_ne z_star)
          (fun w ↦ leafBranchCount G w z_star)
      change maxBranch z_star = leafBranchCount G w z_star at hw_max
      have hzw : G.Adj z_star w := (G.mem_neighborFinset _ _).mp hw_mem
      obtain ⟨T_W, T_Z, e_wz, hew, hez, hcnt_w, hcnt_z, hsum_wz⟩ := hedge_branch_info hzw.symm
      cases hTW : T_W with
      | leaf =>
        rw [hTW, BinaryTree.leafCount_leaf] at hcnt_w
        omega
      | node A B =>
        obtain ⟨cL, cR, p, _, _, _, _, _, _, hN_eq, _, _, _, hcnt_A, hcnt_B, hcnt_p⟩ :=
          BinaryTree.internal_neighbors_unrootJoin_inl (.node A B) T_Z (.inl ())
            (A := A) (B := B) rfl
        have hA_pos := A.leafCount_pos
        have hB_pos := B.leafCount_pos
        rw [hTW, BinaryTree.leafCount_node] at hcnt_w hsum_wz
        -- Every neighbor u' of w in G corresponds to a neighbor of .inl () in unrootJoin (.node A
        -- B) T_Z
        have hw_lt : maxBranch w < maxBranch z_star := by
          dsimp only [maxBranch]
          rw [Finset.sup_lt_iff (by omega : 0 < maxBranch z_star)]
          intro u' hu'
          have hwu' : G.Adj w u' := (G.mem_neighborFinset _ _).mp hu'
          have heu'_mem : e_wz u' ∈
              (BinaryTree.unrootJoin T_W T_Z).neighborSet (e_wz w) := e_wz.map_rel_iff.mpr hwu'
          have hcnt_u' : leafBranchCount G u' w =
              leafBranchCount (BinaryTree.unrootJoin T_W T_Z) (e_wz u') (e_wz w) :=
            (Iso.leafBranchCount_eq e_wz u' w).symm
          rw [hcnt_u']
          subst hTW
          rw [hew, BinaryTree.rootVertex_node] at heu'_mem ⊢
          rw [hN_eq] at heu'_mem
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at heu'_mem
          rcases heu'_mem with heq | heq | heq
          · rw [heq, hcnt_A]; omega
          · rw [heq, hcnt_B]; omega
          · rw [heq, hcnt_p, BinaryTree.leafCount_node]; omega
        exact Nat.not_lt.mpr (hz_min w (Finset.mem_univ w)) hw_lt
    -- Pick y ∈ neighborFinset z_star maximizing leafBranchCount G y z_star
    obtain ⟨y, hy_mem, hy_max⟩ :=
      Finset.exists_mem_eq_sup (G.neighborFinset z_star) (hN_ne z_star)
        (fun w ↦ leafBranchCount G w z_star)
    change maxBranch z_star = leafBranchCount G y z_star at hy_max
    have hyz : G.Adj y z_star := ((G.mem_neighborFinset _ _).mp hy_mem).symm
    obtain ⟨T_L, T_R, e, hey, hez, hcnt_y, hcnt_z, hsum_LR⟩ := hedge_branch_info hyz
    have hTL_le_TR : T_L.leafCount ≤ T_R.leafCount := by omega
    have hH_sr : IsSemiRegularTree (BinaryTree.unrootJoin T_L T_R) :=
      isSemiRegularTree_of_iso e hG
    cases hTR : T_R with
    | leaf =>
      rw [hTR, BinaryTree.leafCount_leaf] at hTL_le_TR hsum_LR
      omega
    | node R₁ R₂ =>
      subst hTR
      -- Show max R₁.leafCount R₂.leafCount ≤ T_L.leafCount using maximality of y at z_star
      let e_comm := BinaryTree.unrootJoinComm T_L (.node R₁ R₂)
      obtain ⟨dL, dR, _, _, _, _, _, _, _, hN_R, _, _, _, hdL_cnt, hdR_cnt, _⟩ :=
        BinaryTree.internal_neighbors_unrootJoin_inl (.node R₁ R₂) T_L (.inl ())
          (A := R₁) (B := R₂) rfl
      have hR₁_le_TL : R₁.leafCount ≤ T_L.leafCount := by
        let w₁ : V := e.symm (.inr dL)
        have hw₁_adj : G.Adj z_star w₁ := by
          apply e.map_rel_iff.mp
          rw [hez, e.apply_symm_apply, BinaryTree.rootVertex_node]
          have hdL_in : (.inl dL : (BinaryTree.node R₁ R₂).Vertices ⊕ T_L.Vertices) ∈
              (BinaryTree.unrootJoin (.node R₁ R₂) T_L).neighborSet (.inl (.inl ())) := by
            rw [hN_R]; simp
          have hadj' := (BinaryTree.unrootJoinComm (.node R₁ R₂) T_L).map_rel_iff.mpr hdL_in
          rwa [BinaryTree.unrootJoinComm_apply_inl (.node R₁ R₂) T_L (.inl ()),
            BinaryTree.unrootJoinComm_apply_inl (.node R₁ R₂) T_L dL] at hadj'
        have hle_sup : leafBranchCount G w₁ z_star ≤ maxBranch z_star :=
          Finset.le_sup (f :=
            fun w ↦ leafBranchCount G w z_star) ((G.mem_neighborFinset _ _).mpr hw₁_adj)
        have hw₁_cnt : leafBranchCount G w₁ z_star = R₁.leafCount := by
          rw [← Iso.leafBranchCount_eq e w₁ z_star, e.apply_symm_apply, hez,
            BinaryTree.rootVertex_node,
            ← Iso.leafBranchCount_eq (BinaryTree.unrootJoinComm T_L (.node R₁ R₂))
              (.inr dL) (.inr (.inl ())),
            BinaryTree.unrootJoinComm_apply_inr T_L (.node R₁ R₂) dL,
            BinaryTree.unrootJoinComm_apply_inr T_L (.node R₁ R₂) (.inl ()), hdL_cnt]
        omega
      have hR₂_le_TL : R₂.leafCount ≤ T_L.leafCount := by
        let w₂ : V := e.symm (.inr dR)
        have hw₂_adj : G.Adj z_star w₂ := by
          apply e.map_rel_iff.mp
          rw [hez, e.apply_symm_apply, BinaryTree.rootVertex_node]
          have hdR_in : (.inl dR : (BinaryTree.node R₁ R₂).Vertices ⊕ T_L.Vertices) ∈
              (BinaryTree.unrootJoin (.node R₁ R₂) T_L).neighborSet (.inl (.inl ())) := by
            rw [hN_R]; simp
          have hadj' := (BinaryTree.unrootJoinComm (.node R₁ R₂) T_L).map_rel_iff.mpr hdR_in
          rwa [BinaryTree.unrootJoinComm_apply_inl (.node R₁ R₂) T_L (.inl ()),
            BinaryTree.unrootJoinComm_apply_inl (.node R₁ R₂) T_L dR] at hadj'
        have hle_sup : leafBranchCount G w₂ z_star ≤ maxBranch z_star :=
          Finset.le_sup (f :=
            fun w ↦ leafBranchCount G w z_star) ((G.mem_neighborFinset _ _).mpr hw₂_adj)
        have hw₂_cnt : leafBranchCount G w₂ z_star = R₂.leafCount := by
          rw [← Iso.leafBranchCount_eq e w₂ z_star, e.apply_symm_apply, hez,
            BinaryTree.rootVertex_node,
            ← Iso.leafBranchCount_eq (BinaryTree.unrootJoinComm T_L (.node R₁ R₂))
              (.inr dR) (.inr (.inl ())),
            BinaryTree.unrootJoinComm_apply_inr T_L (.node R₁ R₂) dR,
            BinaryTree.unrootJoinComm_apply_inr T_L (.node R₁ R₂) (.inl ()), hdR_cnt]
        omega
      -- Prove IsCentroidBalanced T_L and IsCentroidBalanced (.node R₁ R₂)
      have hbal_TL : BinaryTree.IsCentroidBalanced T_L := by
        rw [← BinaryTree.subTreeAt_rootVertex T_L]
        exact isCentroidBalanced_subTreeAt_of_parent_bound T_L.leafCount T_L (.node R₁ R₂) hH_sr
          T_L.rootVertex (by rw [BinaryTree.subTreeAt_rootVertex])
          (fun u _ P₁ P₂ hu ↦ by
            have hle := BinaryTree.subTreeAt_leafCount_le (z₁ := T_L.rootVertex) (z₂ := u)
              (by rw [BinaryTree.subtreeVertices_rootVertex]; trivial)
            rw [BinaryTree.subTreeAt_rootVertex, hu, BinaryTree.leafCount_node] at hle
            simp only [BinaryTree.leafCount_node] at hTL_le_TR ⊢
            omega)
      have hH_swap_sr : IsSemiRegularTree (BinaryTree.unrootJoin (.node R₁ R₂) T_L) :=
        isSemiRegularTree_of_iso e_comm hH_sr
      have hbal_TR : BinaryTree.IsCentroidBalanced (.node R₁ R₂) := by
        rw [← BinaryTree.subTreeAt_rootVertex (BinaryTree.node R₁ R₂)]
        exact isCentroidBalanced_subTreeAt_of_parent_bound
          (BinaryTree.node R₁ R₂).leafCount (.node R₁ R₂) T_L
          hH_swap_sr (BinaryTree.node R₁ R₂).rootVertex
          (by rw [BinaryTree.subTreeAt_rootVertex])
          (fun u _ P₁ P₂ hu ↦ by
            rcases u with ⟨⟩ | (u₁ | u₂)
            · obtain ⟨rfl, rfl⟩ := BinaryTree.node.inj hu
              simp only [BinaryTree.leafCount_node] at hTL_le_TR ⊢
              omega
            · have hle := BinaryTree.subTreeAt_leafCount_le (z₁ := R₁.rootVertex) (z₂ := u₁)
                (by rw [BinaryTree.subtreeVertices_rootVertex]; trivial)
              change BinaryTree.subTreeAt u₁ = .node P₁ P₂ at hu
              rw [BinaryTree.subTreeAt_rootVertex, hu, BinaryTree.leafCount_node] at hle
              simp only [BinaryTree.leafCount_node] at hTL_le_TR ⊢
              omega
            · have hle := BinaryTree.subTreeAt_leafCount_le (z₁ := R₂.rootVertex) (z₂ := u₂)
                (by rw [BinaryTree.subtreeVertices_rootVertex]; trivial)
              change BinaryTree.subTreeAt u₂ = .node P₁ P₂ at hu
              rw [BinaryTree.subTreeAt_rootVertex, hu, BinaryTree.leafCount_node] at hle
              simp only [BinaryTree.leafCount_node] at hTL_le_TR ⊢
              omega)
      -- Assemble IsCentroidBalanced (.node T_L (.node R₁ R₂))
      have hIn_le : ∀ (S P₁ P₂ : BinaryTree), BinaryTree.InternalNodeOf S P₁ P₂ →
          P₁.leafCount + P₂.leafCount ≤ S.leafCount := by
        intro S; induction S with
        | leaf => intro _ _ h; exact False.elim h
        | node a b iha ihb =>
          intro P₁ P₂ h
          rcases h with ⟨rfl, rfl⟩ | h1 | h2
          · exact le_rfl
          · have := iha P₁ P₂ h1; simp only [BinaryTree.leafCount_node]; omega
          · have := ihb P₁ P₂ h2; simp only [BinaryTree.leafCount_node]; omega
      have hbal_top : BinaryTree.IsCentroidBalanced (.node T_L (.node R₁ R₂)) := by
        refine ⟨hbal_TL, hbal_TR, ?_, ?_, ?_⟩
        · intro C D hCD
          rcases hCD with ⟨rfl, rfl⟩ | h1 | h2
          · exact max_le hR₁_le_TL hR₂_le_TL
          · have := hIn_le R₁ C D h1; omega
          · have := hIn_le R₂ C D h2; omega
        · intro A B hAB
          have := hIn_le T_L A B hAB; omega
        · intro A B C D hAB hCD
          obtain ⟨u, _, hu⟩ := BinaryTree.exists_mem_subtreeVertices_of_internalNodeOf
            T_L.rootVertex ((BinaryTree.subTreeAt_rootVertex T_L).symm ▸ hAB)
          obtain ⟨v, _, hv⟩ := BinaryTree.exists_mem_subtreeVertices_of_internalNodeOf
            (BinaryTree.node R₁ R₂).rootVertex
            ((BinaryTree.subTreeAt_rootVertex (BinaryTree.node R₁ R₂)).symm ▸ hCD)
          have hdu : (BinaryTree.unrootJoin T_L (.node R₁ R₂)).degree (.inl u) = 3 := by
            rw [degree_unrootJoin]
            have hf : BinaryTree.isLeafVertex u = false :=
              (BinaryTree.isLeafVertex_false_iff_exists_node u).mpr ⟨A, B, hu⟩
            simp [hf]
          have hdv : (BinaryTree.unrootJoin T_L (.node R₁ R₂)).degree (.inr v) = 3 := by
            rw [degree_unrootJoin]
            have hf : BinaryTree.isLeafVertex v = false :=
              (BinaryTree.isLeafVertex_false_iff_exists_node v).mpr ⟨C, D, hv⟩
            simp [hf]
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hu_out⟩ :=
            offPath_counts_unrootJoin_inl T_L (.node R₁ R₂) u hu (.inr v)
          obtain ⟨hu_off, ha_cnt, hb_cnt⟩ := hu_out (fun ⟨_, _, h⟩ ↦ nomatch h)
          obtain ⟨dL', dR', _, _, _, _, _, _, _, _, _, hv_out⟩ :=
            offPath_counts_unrootJoin_inl (.node R₁ R₂) T_L v hv (.inr u)
          obtain ⟨hv_off_swap, hc_swap, hd_swap⟩ := hv_out (fun ⟨_, _, h⟩ ↦ nomatch h)
          have hv_off : offPathNeighbors (BinaryTree.unrootJoin T_L (.node R₁ R₂))
              (.inr v) (.inl u) = {.inr dL', .inr dR'} := by
            ext w
            cases w with
            | inl wL =>
              have h := Iso.offPathNeighbors_iff
                (BinaryTree.unrootJoinComm (.node R₁ R₂) T_L) (.inl v) (.inr u) (.inr wL)
              rw [BinaryTree.unrootJoinComm_apply_inl (.node R₁ R₂) T_L v,
                BinaryTree.unrootJoinComm_apply_inr (.node R₁ R₂) T_L u,
                BinaryTree.unrootJoinComm_apply_inr (.node R₁ R₂) T_L wL,
                hv_off_swap] at h
              simpa using h
            | inr wR =>
              have h := Iso.offPathNeighbors_iff
                (BinaryTree.unrootJoinComm (.node R₁ R₂) T_L) (.inl v) (.inr u) (.inl wR)
              rw [BinaryTree.unrootJoinComm_apply_inl (.node R₁ R₂) T_L v,
                BinaryTree.unrootJoinComm_apply_inr (.node R₁ R₂) T_L u,
                BinaryTree.unrootJoinComm_apply_inl (.node R₁ R₂) T_L wR,
                hv_off_swap] at h
              simpa using h
          have hc_cnt : leafBranchCount (BinaryTree.unrootJoin T_L (.node R₁ R₂))
              (.inr dL') (.inr v) = C.leafCount := by
            have h := Iso.leafBranchCount_eq
              (BinaryTree.unrootJoinComm (.node R₁ R₂) T_L) (.inl dL') (.inl v)
            rw [BinaryTree.unrootJoinComm_apply_inl (.node R₁ R₂) T_L dL',
              BinaryTree.unrootJoinComm_apply_inl (.node R₁ R₂) T_L v] at h
            exact h.trans hc_swap
          have hd_cnt : leafBranchCount (BinaryTree.unrootJoin T_L (.node R₁ R₂))
              (.inr dR') (.inr v) = D.leafCount := by
            have h := Iso.leafBranchCount_eq
              (BinaryTree.unrootJoinComm (.node R₁ R₂) T_L) (.inl dR') (.inl v)
            rw [BinaryTree.unrootJoinComm_apply_inl (.node R₁ R₂) T_L dR',
              BinaryTree.unrootJoinComm_apply_inl (.node R₁ R₂) T_L v] at h
            exact h.trans hd_swap
          have hpair := hH_sr.2 (.inl u) (.inr v) (fun h ↦ nomatch h) hdu hdv
          rwa [isSemiRegularPair_iff_min_ge_max hu_off hv_off, ha_cnt, hb_cnt, hc_cnt, hd_cnt]
            at hpair
      have hgood_top : (BinaryTree.node T_L (.node R₁ R₂)).IsGoodBinary (k' + 2) :=
        BinaryTree.isGoodBinary_of_isCentroidBalanced hbal_top
          (by simp only [BinaryTree.leafCount_node] at hsum_LR ⊢; omega)
          (by simp only [BinaryTree.leafCount_node] at hsum_LR ⊢; omega)
      exact hfinish_iso T_L (.node R₁ R₂) hgood_top hsum_LR e

/-- **Humphries–Wu Characterization of Semi-Regular Full Steiner Topologies**: for `k ≥ 0` and
`2^k < d ≤ 2^{k+1}`, a finite simple graph `G` with `d` leaves is a semi-regular full Steiner
topology if and only if `G` is isomorphic to `(BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph`.
-/
theorem isSemiRegularTree_iff_iso_goodUnrooted {V : Type*} [Fintype V]
    {G : _root_.SimpleGraph V} {k d : ℕ}
    (hd : (by classical exact (leafFinset G).card) = d)
    (hk_gt : 2 ^ k < d) (hk_le : d ≤ 2 ^ (k + 1)) :
    IsSemiRegularTree G ↔
      Nonempty (G ≃g (BinaryTree.goodBinaryOfLeaves k d).toUnrootedGraph) := by
  constructor
  · intro hG
    exact hd ▸ iso_goodUnrooted_of_isSemiRegularTree hG (hd.symm ▸ hk_gt) (hd.symm ▸ hk_le)
  · rintro ⟨e⟩
    exact isSemiRegularTree_of_iso e.symm
      (isSemiRegularTree_toUnrootedGraph_of_isGoodBinary
        (BinaryTree.isGoodBinary_goodBinaryOfLeaves hk_gt hk_le))

private theorem nonvacuity_semiRegular_five :
    IsSemiRegularTree (BinaryTree.goodBinaryOfLeaves 2 5).toUnrootedGraph :=
  isSemiRegularTree_toUnrootedGraph_of_isGoodBinary
    (BinaryTree.isGoodBinary_goodBinaryOfLeaves (by decide) (by decide))

end SimpleGraph

end PaperLib
