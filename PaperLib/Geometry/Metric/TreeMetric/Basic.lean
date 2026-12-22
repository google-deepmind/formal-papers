/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import PaperLib.Geometry.Metric.TreeGraded.GluedRealTree
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Weighted Tree Metrics and Real-Tree Realizations

This module develops intrinsic path distances on arbitrary weighted combinatorial trees
`T : SimpleGraph V` (`hT : T.IsTree`), their isometric realization as metric trees
(`Metric.IsRealTree`) via rooted tree gluing (`Metric.TreeGluedSpace`), metric-tree tripod
median helpers, and concrete positive and negative weighted-tree witnesses.

## Main declarations

- `SimpleGraph.IsTree.weightedDist_eq_uniquePath_weight`,
  `SimpleGraph.IsTree.weightedDist_add_eq_of_mem_uniquePath`,
  `SimpleGraph.IsTree.weightedDist_pos_of_ne`, `SimpleGraph.IsTree.weightedDist_eq_zero_iff`,
  `SimpleGraph.IsTree.weightedDist_adj`: exact unique-path distance identities on weighted trees
  without local finiteness.
- `SimpleGraph.IsTree.rootedTreeIndex`, `SimpleGraph.IsTree.weightedTreeGluing`,
  `SimpleGraph.IsTree.weightedTreeGluing_dist_piecePt`,
  `SimpleGraph.IsTree.isometry_weightedMetric_treeGluedSpace`,
  `SimpleGraph.IsTree.exists_isometry_isRealTree_weightedMetric`,
  `SimpleGraph.IsTree.isGromovHyperbolicWith_zero_weightedMetric`,
  `SimpleGraph.IsTree.weightedDist_four_point_of_isPosEdgeWeight`: rooted tree-gluing realization
  of arbitrary weighted trees into `Metric.TreeGluedSpace` (`IsRealTree`) and Gromov
  $0$-hyperbolicity.
- `Metric.IsRealTree.exists_tripod_center`: geodesic tripod medians in metric trees.
- `SimpleGraph.pathGraphThreeWeight`, `SimpleGraph.isPosEdgeWeight_pathGraphThreeWeight`,
  `SimpleGraph.weightedDist_pathGraphThreeWeight_zero_two`,
  `SimpleGraph.isGromovHyperbolicWith_zero_weightedMetric_pathGraph_three`,
  `SimpleGraph.exists_isometry_isRealTree_pathGraph_three`, `SimpleGraph.not_isTree_top_fin_three`,
  `SimpleGraph.not_isTree_cycleGraph_four`,
  `SimpleGraph.not_isGromovHyperbolicWith_zero_weightedMetric_cycleGraph_four`: positive and
  negative witnesses.

## References

* Francisco Arrepol, Mauricio Soto-Gomez, Christopher Thraves Caro, *Robinson spaces and their
  representation in low-dimensional metric spaces*, arXiv:2602.21023 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Weighted Tree Path Distances -/

section WeightedTreeDist

variable {V : Type*} {T : SimpleGraph V}

/-- In a tree `T` with nonnegative edge weights `w`, the weighted distance between any two
vertices equals the weight of the unique simple path connecting them. -/
theorem IsTree.weightedDist_eq_uniquePath_weight (hT : T.IsTree) {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, T.Adj x y → 0 ≤ w x y) (u v : V) :
    T.weightedDist w u v = (hT.uniquePath u v).weight w := by
  classical
  refine le_antisymm (weightedDist_le_weight hw (hT.uniquePath u v)) ?_
  have hne : {r : ℝ | ∃ p : T.Walk u v, p.weight w = r}.Nonempty :=
    let ⟨p⟩ := hT.connected u v
    ⟨p.weight w, p, rfl⟩
  rw [weightedDist_def]
  refine le_csInf hne ?_
  rintro _ ⟨p, rfl⟩
  have hbyp : p.bypass = hT.uniquePath u v := hT.uniquePath_eq_of_isPath p.bypass_isPath
  simpa only [hbyp] using p.weight_bypass_le hw

/-- If `v` lies on the unique simple path between `u` and `z` in a tree `T` with nonnegative edge
weights, then weighted distances add along `v`. -/
theorem IsTree.weightedDist_add_eq_of_mem_uniquePath (hT : T.IsTree) {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, T.Adj x y → 0 ≤ w x y) {u v z : V}
    (hv : v ∈ (hT.uniquePath u z).support) :
    T.weightedDist w u v + T.weightedDist w v z = T.weightedDist w u z := by
  rw [hT.weightedDist_eq_uniquePath_weight hw u v,
    hT.weightedDist_eq_uniquePath_weight hw v z,
    hT.weightedDist_eq_uniquePath_weight hw u z,
    ← Walk.weight_append, hT.uniquePath_append_of_mem_support hv]

/-- In a tree with positive symmetric edge weights (without local finiteness), distinct vertices
have strictly positive weighted distance. -/
theorem IsTree.weightedDist_pos_of_ne (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {u v : V} (h : u ≠ v) : 0 < T.weightedDist w u v := by
  rw [hT.weightedDist_eq_uniquePath_weight (fun _ _ hadj ↦ hw.nonneg hadj) u v]
  exact (hT.uniquePath u v).weight_pos_of_ne (fun _ _ hadj ↦ hw.pos hadj) h

/-- In a tree with positive symmetric edge weights (without local finiteness), `weightedDist`
vanishes if and only if the endpoints coincide. -/
theorem IsTree.weightedDist_eq_zero_iff (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {u v : V} : T.weightedDist w u v = 0 ↔ u = v := by
  constructor
  · intro h0
    by_contra hne
    exact (hT.weightedDist_pos_of_ne hw hne).ne' h0
  · rintro rfl
    exact weightedDist_self (fun _ _ hadj ↦ hw.nonneg hadj) u

/-- Along an edge `T.Adj u v` in a tree with positive symmetric edge weights, the weighted distance
equals the edge weight `w u v`. -/
theorem IsTree.weightedDist_adj (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {u v : V} (hadj : T.Adj u v) :
    T.weightedDist w u v = w u v := by
  rw [hT.weightedDist_eq_uniquePath_weight (fun _ _ h ↦ hw.nonneg h) u v]
  have hp : hadj.toWalk = hT.uniquePath u v :=
    hT.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hadj)
  rw [← hp, Adj.toWalk, Walk.weight_cons, Walk.weight_nil, add_zero]

end WeightedTreeDist

/-! ### Tree Gluing and Real-Tree Realization of Weighted Trees -/

section TreeGluingRealization

universe u

variable {V : Type u} {T : SimpleGraph V}

/-- Rooted tree index `Metric.RootedTreeIndex V` induced by a combinatorial tree `hT : T.IsTree`
and a chosen root `v₀ : V`. -/
noncomputable def IsTree.rootedTreeIndex (hT : T.IsTree) (v₀ : V) :
    Metric.RootedTreeIndex V where
  root := v₀
  parent := hT.treeParent v₀
  depth := T.vertexLength v₀
  parent_root := hT.treeParent_root v₀
  depth_root := vertexLength_self T v₀
  depth_parent _ hi := hT.vertexLength_treeParent_add_one hi
  eq_root_of_depth_zero _ hi := hT.vertexLength_eq_zero_iff.mp hi

@[simp, grind =]
lemma IsTree.rootedTreeIndex_root (hT : T.IsTree) (v₀ : V) :
    (hT.rootedTreeIndex v₀).root = v₀ := rfl

@[simp, grind =]
lemma IsTree.rootedTreeIndex_parent (hT : T.IsTree) (v₀ : V) :
    (hT.rootedTreeIndex v₀).parent = hT.treeParent v₀ := rfl

@[simp, grind =]
lemma IsTree.rootedTreeIndex_depth (hT : T.IsTree) (v₀ : V) :
    (hT.rootedTreeIndex v₀).depth = T.vertexLength v₀ := rfl

/-- Tree gluing specification `Metric.TreeGluing V` attaching singleton `PUnit.{u + 1}` pieces over
`hT.rootedTreeIndex v₀` with edge lengths `w (hT.treeParent v₀ i) i`. -/
noncomputable def IsTree.weightedTreeGluing (hT : T.IsTree) (v₀ : V) (w : V → V → ℝ)
    (hw : T.IsPosEdgeWeight w) : Metric.TreeGluing V where
  tree := hT.rootedTreeIndex v₀
  X _ := PUnit.{u + 1}
  instMetric _ := inferInstance
  attachChild _ := PUnit.unit
  attachParent _ := PUnit.unit
  edgeLen i := w (hT.treeParent v₀ i) i
  edgeLen_pos _ hi := hw.pos (hT.adj_treeParent hi)

lemma IsTree.weightedTreeGluing_def (hT : T.IsTree) (v₀ : V) (w : V → V → ℝ)
    (hw : T.IsPosEdgeWeight w) :
    hT.weightedTreeGluing v₀ w hw =
      { tree := hT.rootedTreeIndex v₀
        X := fun _ ↦ PUnit.{u + 1}
        instMetric := fun _ ↦ inferInstance
        attachChild := fun _ ↦ PUnit.unit
        attachParent := fun _ ↦ PUnit.unit
        edgeLen := fun i ↦ w (hT.treeParent v₀ i) i
        edgeLen_pos := fun _ hi ↦ hw.pos (hT.adj_treeParent hi) } := rfl

@[simp, grind =]
lemma IsTree.weightedTreeGluing_tree (hT : T.IsTree) (v₀ : V) (w : V → V → ℝ)
    (hw : T.IsPosEdgeWeight w) :
    (hT.weightedTreeGluing v₀ w hw).tree = hT.rootedTreeIndex v₀ := rfl

@[simp, grind =]
lemma IsTree.weightedTreeGluing_edgeLen (hT : T.IsTree) (v₀ : V) (w : V → V → ℝ)
    (hw : T.IsPosEdgeWeight w) (i : V) :
    (hT.weightedTreeGluing v₀ w hw).edgeLen i = w (hT.treeParent v₀ i) i := rfl

private lemma isAncestor_iff_isAnc_rootedTreeIndex (hT : T.IsTree) (v₀ x y : V) :
    hT.IsAncestor v₀ x y ↔ (hT.rootedTreeIndex v₀).IsAnc x y := by
  constructor
  · intro hxy
    have hrec : ∀ n : ℕ, ∀ z : V, T.vertexLength v₀ z = n → hT.IsAncestor v₀ x z →
        (hT.rootedTreeIndex v₀).IsAnc x z := by
      intro n
      induction n with
      | zero =>
        intro z hz hxz
        have hzv : z = v₀ := hT.vertexLength_eq_zero_iff.mp hz
        rw [hzv] at hxz ⊢
        have hxv : x = v₀ := hT.isAncestor_root_iff.mp hxz
        rw [hxv]
        exact (hT.rootedTreeIndex v₀).isAnc_refl v₀
      | succ n ih =>
        intro z hz hxz
        by_cases hxz_eq : x = z
        · rw [hxz_eq]; exact (hT.rootedTreeIndex v₀).isAnc_refl z
        · have hne : z ≠ v₀ := fun hzv ↦ by
            rw [hzv, vertexLength_self] at hz
            omega
          rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hne).mp hxz with hzx | hpar
          · exact False.elim (hxz_eq hzx)
          · have hlen := hT.vertexLength_treeParent_add_one hne
            obtain ⟨k, hk⟩ := ih (hT.treeParent v₀ z) (by omega) hpar
            refine (hT.rootedTreeIndex v₀).isAnc_iff.mpr ⟨k + 1, ?_⟩
            rw [(hT.rootedTreeIndex v₀).anc_succ_right]
            exact hk
    exact hrec (T.vertexLength v₀ y) y rfl hxy
  · intro hxy
    rw [(hT.rootedTreeIndex v₀).isAnc_iff] at hxy
    rcases hxy with ⟨k, rfl⟩
    induction k with
    | zero =>
      rw [(hT.rootedTreeIndex v₀).anc_zero]
      exact hT.isAncestor_refl v₀ y
    | succ k ih =>
      rw [(hT.rootedTreeIndex v₀).anc_succ]
      set z := (hT.rootedTreeIndex v₀).anc k y
      by_cases hzv : z = v₀
      · rw [hzv, IsTree.rootedTreeIndex_parent, hT.treeParent_root]
        exact hT.isAncestor_root v₀ y
      · rw [IsTree.rootedTreeIndex_parent]
        exact hT.isAncestor_trans (hT.treeParent_isAncestor hzv) ih

private lemma isAncestor_both_of_mem_uniquePath (hT : T.IsTree) {v₀ a u z : V}
    (ha : hT.IsAncestor v₀ a u) (hz : z ∈ (hT.uniquePath a u).support) :
    hT.IsAncestor v₀ a z ∧ hT.IsAncestor v₀ z u := by
  have hzu : hT.IsAncestor v₀ z u := by
    rw [hT.isAncestor_def, ← hT.uniquePath_append_of_mem_support ha]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inr hz)
  have hcat : ((hT.uniquePath v₀ a).append (hT.uniquePath a z)).IsPath := by
    have hsplit := hT.uniquePath_append_of_mem_support hz
    have hfull : ((hT.uniquePath v₀ a).append
        ((hT.uniquePath a z).append (hT.uniquePath z u))).IsPath := by
      rw [hsplit, hT.uniquePath_append_of_mem_support ha]
      exact hT.uniquePath_isPath v₀ u
    rw [Walk.append_assoc] at hfull
    exact hfull.of_append_left
  have haz : hT.IsAncestor v₀ a z := by
    rw [hT.isAncestor_def, ← hT.uniquePath_eq_of_isPath hcat]
    exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (hT.uniquePath v₀ a).end_mem_support)
  exact ⟨haz, hzu⟩

private lemma walk_support_eq_cons_tail {V : Type*} {T : SimpleGraph V} :
    ∀ {u v : V} (p : T.Walk u v), p.support = u :: p.support.tail
  | _, _, .nil => rfl
  | _, _, .cons _ _ => rfl

private lemma mem_uniquePath_lca (hT : T.IsTree) (v₀ u v : V) :
    (hT.rootedTreeIndex v₀).lca u v ∈ (hT.uniquePath u v).support := by
  set idx := hT.rootedTreeIndex v₀
  set a := idx.lca u v
  set d := idx.lcaDepth u v
  have hau_anc : idx.IsAnc a u :=
    idx.isAnc_iff.mpr ⟨idx.depth u - d, by rw [← idx.ancAt_def, ← idx.lca_def]⟩
  have hav_anc : idx.IsAnc a v :=
    idx.isAnc_iff.mpr ⟨idx.depth v - d, by
      rw [← idx.ancAt_def, ← idx.ancAt_lcaDepth u v, ← idx.lca_def]⟩
  have hau := (isAncestor_iff_isAnc_rootedTreeIndex hT v₀ a u).mpr hau_anc
  have hav := (isAncestor_iff_isAnc_rootedTreeIndex hT v₀ a v).mpr hav_anc
  have hcat : ((hT.uniquePath u a).append (hT.uniquePath a v)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨(hT.uniquePath_isPath u a).support_nodup,
      (hT.uniquePath_isPath a v).support_nodup.tail, fun z hz₁ z' hz₂ hzz' ↦ ?_⟩
    have hzw : z ∈ (hT.uniquePath a v).support.tail := hzz' ▸ hz₂
    have hzne : z ≠ a := by
      intro hza
      have hnd := (hT.uniquePath_isPath a v).support_nodup
      rw [walk_support_eq_cons_tail (hT.uniquePath a v)] at hnd
      exact (List.nodup_cons.mp hnd).1 (hza ▸ hzw)
    have hz_au : z ∈ (hT.uniquePath a u).support := by
      rw [← hT.uniquePath_reverse u a, Walk.support_reverse, List.mem_reverse]
      exact hz₁
    have hz_av : z ∈ (hT.uniquePath a v).support := List.mem_of_mem_tail hzw
    have h1 := isAncestor_both_of_mem_uniquePath hT hau hz_au
    have h2 := isAncestor_both_of_mem_uniquePath hT hav hz_av
    have hz_u_anc := (isAncestor_iff_isAnc_rootedTreeIndex hT v₀ z u).mp h1.2
    have hz_v_anc := (isAncestor_iff_isAnc_rootedTreeIndex hT v₀ z v).mp h2.2
    have hle_d : idx.depth z ≤ d := by
      refine idx.le_lcaDepth_iff.mpr ⟨hz_u_anc.depth_le, hz_v_anc.depth_le, ?_⟩
      rw [(idx.isAnc_iff_ancAt.mp hz_u_anc).2, (idx.isAnc_iff_ancAt.mp hz_v_anc).2]
    have hda : idx.depth a = d := idx.depth_lca u v
    have hlt := hT.vertexLength_lt_of_isAncestor_ne h1.1 hzne.symm
    change idx.depth a < idx.depth z at hlt
    omega
  rw [← hT.uniquePath_eq_of_isPath hcat]
  exact (Walk.mem_support_append_iff _ _).mpr (Or.inl (hT.uniquePath u a).end_mem_support)

private lemma upWalk_cost_eq_weightedDist (hT : T.IsTree) (v₀ : V) (w : V → V → ℝ)
    (hw : T.IsPosEdgeWeight w) :
    ∀ (k : ℕ) (x : V) (px : (hT.weightedTreeGluing v₀ w hw).X x), k ≤ T.vertexLength v₀ x →
      (Metric.TreeGluedSpace.upWalk (hT.weightedTreeGluing v₀ w hw) x px k).1 =
        T.weightedDist w x ((hT.rootedTreeIndex v₀).anc k x) := by
  intro k
  induction k with
  | zero =>
    intro x px _
    rw [Metric.TreeGluedSpace.upWalk_zero, (hT.rootedTreeIndex v₀).anc_zero,
      weightedDist_self (fun _ _ h ↦ hw.nonneg h)]
  | succ k ih =>
    intro x px hk
    have hne : x ≠ v₀ := fun hxv ↦ by
      rw [hxv, vertexLength_self] at hk
      omega
    have hlen : k ≤ T.vertexLength v₀ (hT.treeParent v₀ x) := by
      have := hT.vertexLength_treeParent_add_one hne
      omega
    rw [Metric.TreeGluedSpace.upWalk_succ_left, (hT.rootedTreeIndex v₀).anc_succ_right]
    have hdx : _root_.Dist.dist px ((hT.weightedTreeGluing v₀ w hw).attachChild x) = 0 := by
      cases (px : PUnit); exact _root_.dist_self _
    simp only [hdx, IsTree.weightedTreeGluing_tree, IsTree.rootedTreeIndex_parent,
      IsTree.weightedTreeGluing_edgeLen, zero_add]
    rw [ih (hT.treeParent v₀ x) ((hT.weightedTreeGluing v₀ w hw).attachParent x) hlen,
      hw.symm (hT.treeParent v₀ x) x]
    set y := (hT.rootedTreeIndex v₀).anc k (hT.treeParent v₀ x)
    have hadj : T.Adj x (hT.treeParent v₀ x) := (hT.adj_treeParent hne).symm
    have hx_not_mem : x ∉ (hT.uniquePath (hT.treeParent v₀ x) y).support := by
      intro hmem
      have hpar_anc : hT.IsAncestor v₀ y (hT.treeParent v₀ x) :=
        (isAncestor_iff_isAnc_rootedTreeIndex hT v₀ y (hT.treeParent v₀ x)).mpr
          ((hT.rootedTreeIndex v₀).isAnc_iff.mpr ⟨k, rfl⟩)
      have hmem' : x ∈ (hT.uniquePath y (hT.treeParent v₀ x)).support := by
        rw [← hT.uniquePath_reverse (hT.treeParent v₀ x) y, Walk.support_reverse, List.mem_reverse]
        exact hmem
      have hxy : hT.IsAncestor v₀ x (hT.treeParent v₀ x) :=
        (isAncestor_both_of_mem_uniquePath hT hpar_anc hmem').2
      have hlen_le := hT.vertexLength_le_of_isAncestor hxy
      have hlen_par := hT.vertexLength_treeParent_add_one hne
      omega
    have hp : (Walk.cons hadj (hT.uniquePath (hT.treeParent v₀ x) y)).IsPath :=
      (hT.uniquePath_isPath (hT.treeParent v₀ x) y).cons hx_not_mem
    have hpath_eq := hT.uniquePath_eq_of_isPath hp
    rw [hT.weightedDist_eq_uniquePath_weight (fun _ _ h ↦ hw.nonneg h) x y,
      hT.weightedDist_eq_uniquePath_weight (fun _ _ h ↦ hw.nonneg h) (hT.treeParent v₀ x) y,
      ← hpath_eq, Walk.weight_cons]

private lemma weightedTreeGluing_dist_piecePt_aux (hT : T.IsTree) (v₀ : V) (w : V → V → ℝ)
    (hw : T.IsPosEdgeWeight w) (u v : V)
    (pu : (hT.weightedTreeGluing v₀ w hw).X u) (pv : (hT.weightedTreeGluing v₀ w hw).X v) :
    _root_.Dist.dist
        (Metric.TreeGluedSpace.piecePt (D := hT.weightedTreeGluing v₀ w hw) u pu)
        (Metric.TreeGluedSpace.piecePt (D := hT.weightedTreeGluing v₀ w hw) v pv) =
      T.weightedDist w u v := by
  rw [Metric.TreeGluedSpace.dist_piecePt_piecePt, Metric.TreeGluedSpace.vertDist_def]
  dsimp only
  set d := (hT.weightedTreeGluing v₀ w hw).tree.lcaDepth u v
  set a := (hT.weightedTreeGluing v₀ w hw).tree.lca u v
  have ha_mem : a ∈ (hT.uniquePath u v).support := mem_uniquePath_lca hT v₀ u v
  have hdu : (hT.weightedTreeGluing v₀ w hw).tree.depth u - d ≤ T.vertexLength v₀ u :=
    Nat.sub_le _ _
  have hdv : (hT.weightedTreeGluing v₀ w hw).tree.depth v - d ≤ T.vertexLength v₀ v :=
    Nat.sub_le _ _
  have ha1 : (hT.weightedTreeGluing v₀ w hw).tree.anc
      ((hT.weightedTreeGluing v₀ w hw).tree.depth u - d) u = a := rfl
  have ha2 : (hT.weightedTreeGluing v₀ w hw).tree.anc
      ((hT.weightedTreeGluing v₀ w hw).tree.depth v - d) v = a := by
    rw [← (hT.weightedTreeGluing v₀ w hw).tree.ancAt_def,
      ← (hT.weightedTreeGluing v₀ w hw).tree.ancAt_lcaDepth u v]
    rfl
  have hs1 : (Metric.TreeGluedSpace.upWalk (hT.weightedTreeGluing v₀ w hw) u pu
      ((hT.weightedTreeGluing v₀ w hw).tree.depth u - d)).1 = T.weightedDist w u a := by
    rw [← ha1]
    exact upWalk_cost_eq_weightedDist hT v₀ w hw
      ((hT.weightedTreeGluing v₀ w hw).tree.depth u - d) u pu hdu
  have hs2 : (Metric.TreeGluedSpace.upWalk (hT.weightedTreeGluing v₀ w hw) v pv
      ((hT.weightedTreeGluing v₀ w hw).tree.depth v - d)).1 = T.weightedDist w v a := by
    rw [← ha2]
    exact upWalk_cost_eq_weightedDist hT v₀ w hw
      ((hT.weightedTreeGluing v₀ w hw).tree.depth v - d) v pv hdv
  have hsigma : Metric.TreeGluedSpace.sigmaPieceDist (hT.weightedTreeGluing v₀ w hw)
      (Metric.TreeGluedSpace.upWalk (hT.weightedTreeGluing v₀ w hw) u pu
        ((hT.weightedTreeGluing v₀ w hw).tree.depth u - d)).2
      (Metric.TreeGluedSpace.upWalk (hT.weightedTreeGluing v₀ w hw) v pv
        ((hT.weightedTreeGluing v₀ w hw).tree.depth v - d)).2 = 0 := by
    have hfst : (Metric.TreeGluedSpace.upWalk (hT.weightedTreeGluing v₀ w hw) u pu
          ((hT.weightedTreeGluing v₀ w hw).tree.depth u - d)).2.1 =
        (Metric.TreeGluedSpace.upWalk (hT.weightedTreeGluing v₀ w hw) v pv
          ((hT.weightedTreeGluing v₀ w hw).tree.depth v - d)).2.1 := by
      rw [Metric.TreeGluedSpace.upWalk_vert_fst, Metric.TreeGluedSpace.upWalk_vert_fst]
      exact (hT.weightedTreeGluing v₀ w hw).tree.ancAt_lcaDepth u v
    rcases hu_eq : (Metric.TreeGluedSpace.upWalk (hT.weightedTreeGluing v₀ w hw) u pu
        ((hT.weightedTreeGluing v₀ w hw).tree.depth u - d)).2 with ⟨iu, px⟩
    rcases hv_eq : (Metric.TreeGluedSpace.upWalk (hT.weightedTreeGluing v₀ w hw) v pv
        ((hT.weightedTreeGluing v₀ w hw).tree.depth v - d)).2 with ⟨iv, py⟩
    rw [hu_eq, hv_eq] at hfst
    dsimp only at hfst
    subst hfst
    have hsub : Subsingleton ((hT.weightedTreeGluing v₀ w hw).X iu) :=
      inferInstanceAs (Subsingleton PUnit.{u + 1})
    have hpxy : px = py := hsub.allEq px py
    subst hpxy
    exact Metric.TreeGluedSpace.sigmaPieceDist_self (hT.weightedTreeGluing v₀ w hw) ⟨iu, px⟩
  rw [hs1, hs2, hsigma, add_zero, weightedDist_symm hw.symm v a]
  exact hT.weightedDist_add_eq_of_mem_uniquePath (fun _ _ h ↦ hw.nonneg h) ha_mem

/-- In the tree-glued space `Metric.TreeGluedSpace (hT.weightedTreeGluing v₀ w hw)`, the distance
between piece points equals the intrinsic weighted tree distance `T.weightedDist w u v`. -/
theorem IsTree.weightedTreeGluing_dist_piecePt (hT : T.IsTree) (v₀ : V) (w : V → V → ℝ)
    (hw : T.IsPosEdgeWeight w) (u v : V) :
    _root_.Dist.dist
        (Metric.TreeGluedSpace.piecePt (D := hT.weightedTreeGluing v₀ w hw) u PUnit.unit)
        (Metric.TreeGluedSpace.piecePt (D := hT.weightedTreeGluing v₀ w hw) v PUnit.unit) =
      T.weightedDist w u v :=
  weightedTreeGluing_dist_piecePt_aux hT v₀ w hw u v PUnit.unit PUnit.unit

/-- Canonical isometric embedding of `T.WeightedMetric w hT.connected hw` into the tree-glued
space `Metric.TreeGluedSpace (hT.weightedTreeGluing v₀ w hw)`. -/
theorem IsTree.isometry_weightedMetric_treeGluedSpace [T.LocallyFinite] (hT : T.IsTree)
    (v₀ : V) {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    Isometry (fun x : T.WeightedMetric w hT.connected hw ↦
      Metric.TreeGluedSpace.piecePt (D := hT.weightedTreeGluing v₀ w hw) x.val PUnit.unit) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [hT.weightedTreeGluing_dist_piecePt v₀ w hw x.val y.val, WeightedMetric.dist_eq]

private lemma punit_isRealTree : Metric.IsRealTree PUnit.{u + 1} where
  exists_isGeodesicSegment x y := by
    cases x; cases y
    exact ⟨fun _ ↦ PUnit.unit, TauCeti.isGeodesicSegment_const PUnit.unit⟩
  isGromovHyperbolicWith_zero := Metric.isGromovHyperbolicWith_iff.mpr
    ⟨le_rfl, fun w x y z ↦ by cases w; cases x; cases y; cases z; simp⟩

/-- Every locally finite weighted tree embeds isometrically into a metric tree (`Metric.IsRealTree`)
in the same universe. -/
theorem IsTree.exists_isometry_isRealTree_weightedMetric [T.LocallyFinite] (hT : T.IsTree)
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    ∃ (R : Type u) (_ : MetricSpace R) (_ : Metric.IsRealTree R)
      (f : T.WeightedMetric w hT.connected hw → R), Isometry f := by
  obtain ⟨v₀⟩ := hT.connected.nonempty
  let D := hT.weightedTreeGluing v₀ w hw
  let _ : ∀ i : V, Metric.IsRealTree (D.X i) := fun _ ↦ punit_isRealTree
  exact ⟨Metric.TreeGluedSpace D, inferInstance, Metric.instIsRealTreeTreeGluedSpace D,
    fun x ↦ Metric.TreeGluedSpace.piecePt (D := D) x.val PUnit.unit,
    hT.isometry_weightedMetric_treeGluedSpace v₀ hw⟩

/-- Every locally finite weighted tree is Gromov $0$-hyperbolic. -/
theorem IsTree.isGromovHyperbolicWith_zero_weightedMetric [T.LocallyFinite] (hT : T.IsTree)
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) :
    Metric.IsGromovHyperbolicWith 0 (T.WeightedMetric w hT.connected hw) := by
  obtain ⟨R, _, _, f, hf⟩ := hT.exists_isometry_isRealTree_weightedMetric hw
  exact hf.isGromovHyperbolicWith Metric.IsRealTree.isGromovHyperbolicWith_zero

/-- Four-point inequality for `T.weightedDist w` on any tree with positive symmetric edge
weights (without assuming local finiteness). -/
theorem IsTree.weightedDist_four_point_of_isPosEdgeWeight (hT : T.IsTree) {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (x y z q : V) :
    T.weightedDist w x y + T.weightedDist w z q ≤
      max (T.weightedDist w x z + T.weightedDist w y q)
        (T.weightedDist w x q + T.weightedDist w y z) := by
  let D := hT.weightedTreeGluing x w hw
  let _ : ∀ i : V, Metric.IsRealTree (D.X i) := fun _ ↦ punit_isRealTree
  have hhyp : Metric.IsGromovHyperbolicWith 0 (Metric.TreeGluedSpace D) :=
    Metric.IsRealTree.isGromovHyperbolicWith_zero
  have hfp := hhyp.dist_add_dist_le
    (Metric.TreeGluedSpace.piecePt (D := D) x PUnit.unit)
    (Metric.TreeGluedSpace.piecePt (D := D) y PUnit.unit)
    (Metric.TreeGluedSpace.piecePt (D := D) z PUnit.unit)
    (Metric.TreeGluedSpace.piecePt (D := D) q PUnit.unit)
  have hxy := hT.weightedTreeGluing_dist_piecePt x w hw x y
  have hzq := hT.weightedTreeGluing_dist_piecePt x w hw z q
  have hxz := hT.weightedTreeGluing_dist_piecePt x w hw x z
  have hyq := hT.weightedTreeGluing_dist_piecePt x w hw y q
  have hxq := hT.weightedTreeGluing_dist_piecePt x w hw x q
  have hyz := hT.weightedTreeGluing_dist_piecePt x w hw y z
  dsimp only [D] at hfp
  rw [hxy, hzq, hxz, hyq, hxq, hyz, mul_zero, add_zero] at hfp
  exact hfp

end TreeGluingRealization

end SimpleGraph

namespace Metric

/-! ### Metric Tree Tripod Median Helpers -/

section RealTreeTripod

private lemma exists_isGeodesicSegment_mem_of_dist_eq_add {X : Type*} [MetricSpace X]
    {a b c : X} (hsum : dist a b + dist b c = dist a c)
    (hab : ∃ γ₁, TauCeti.IsGeodesicSegment γ₁ a b)
    (hbc : ∃ γ₂, TauCeti.IsGeodesicSegment γ₂ b c) :
    ∃ γ, TauCeti.IsGeodesicSegment γ a c ∧ b ∈ γ '' Set.Icc (0 : ℝ) 1 := by
  by_cases h1 : dist a b = 0
  · obtain rfl := dist_eq_zero.mp h1
    obtain ⟨γ₂, hγ₂⟩ := hbc
    exact ⟨γ₂, hγ₂, 0, ⟨le_rfl, zero_le_one⟩, hγ₂.source⟩
  by_cases h2 : dist b c = 0
  · obtain rfl := dist_eq_zero.mp h2
    obtain ⟨γ₁, hγ₁⟩ := hab
    exact ⟨γ₁, hγ₁, 1, ⟨zero_le_one, le_rfl⟩, hγ₁.target⟩
  have hd1 : 0 < dist a b := lt_of_le_of_ne dist_nonneg (Ne.symm h1)
  have hd2 : 0 < dist b c := lt_of_le_of_ne dist_nonneg (Ne.symm h2)
  have hd : 0 < dist a c := by linarith
  obtain ⟨γ₁, hγ₁⟩ := hab
  obtain ⟨γ₂, hγ₂⟩ := hbc
  let α : ℝ := dist a b / dist a c
  have hα0 : 0 < α := div_pos hd1 hd
  have hα1 : α < 1 := (div_lt_one hd).mpr (by linarith)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hα_eq : α * dist a c = dist a b := div_mul_cancel₀ _ hd.ne'
  have h1α_eq : (1 - α) * dist a c = dist b c := by
    dsimp only [α]
    field_simp [hd.ne']
    linarith
  refine ⟨fun t ↦ if t ≤ α then γ₁ (t / α) else γ₂ ((t - α) / (1 - α)),
    TauCeti.isGeodesicSegment_of_dist_le
      (by simp [hα0.le, hγ₁.source])
      (by simp [not_le.mpr hα1, div_self h1α.ne', hγ₂.target])
      (fun s hs t ht hst ↦ ?_),
    α, ⟨hα0.le, hα1.le⟩, ?_⟩
  · by_cases hsα : s ≤ α <;> by_cases htα : t ≤ α
    · simp only [hsα, htα, ↓reduceIte]
      have hs' : s / α ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hα0.le, (div_le_one hα0).mpr hsα⟩
      have ht' : t / α ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hα0.le, (div_le_one hα0).mpr htα⟩
      rw [hγ₁.dist_eq _ hs' _ ht', ← sub_div, abs_div, abs_of_pos hα0,
        abs_of_nonpos (sub_nonpos.mpr hst), neg_sub, ← hα_eq]
      have heq : (t - s) / α * (α * dist a c) = (t - s) * dist a c := by field_simp [hα0.ne']
      linarith
    · simp only [hsα, htα, ↓reduceIte]
      have hs' : s / α ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hα0.le, (div_le_one hα0).mpr hsα⟩
      have ht' : (t - α) / (1 - α) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) h1α.le, (div_le_one h1α).mpr (by linarith [ht.2])⟩
      have hle1 : dist (γ₁ (s / α)) b = (α - s) * dist a c := by
        rw [hγ₁.dist_apply_target hs', ← hα_eq]
        field_simp [hα0.ne']
      have hle2 : dist b (γ₂ ((t - α) / (1 - α))) = (t - α) * dist a c := by
        rw [hγ₂.dist_source_apply ht', ← h1α_eq]
        field_simp [h1α.ne']
      linarith [dist_triangle (γ₁ (s / α)) b (γ₂ ((t - α) / (1 - α)))]
    · exact False.elim (hsα (hst.trans htα))
    · simp only [hsα, htα, ↓reduceIte]
      have hs' : (s - α) / (1 - α) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) h1α.le, (div_le_one h1α).mpr (by linarith [hs.2])⟩
      have ht' : (t - α) / (1 - α) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) h1α.le, (div_le_one h1α).mpr (by linarith [ht.2])⟩
      rw [hγ₂.dist_eq _ hs' _ ht', ← sub_div, show (s - α) - (t - α) = s - t by ring, abs_div,
        abs_of_pos h1α, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub, ← h1α_eq]
      have heq : (t - s) / (1 - α) * ((1 - α) * dist a c) = (t - s) * dist a c := by
        field_simp [h1α.ne']
      linarith
  · simp [div_self hα0.ne', hγ₁.target]

/-- **Tripod Median Property**: for any three points `x, y, z` in a metric tree `T`, there exist
geodesic segments `γ₁` from `x` to `y`, `γ₂` from `y` to `z`, and `γ₃` from `z` to `x`, and a
median point `c : T` lying in the `[0, 1]`-image of all three at distances `(y, z)_x`, `(x, z)_y`,
and `(x, y)_z` from `x`, `y`, and `z` respectively. -/
theorem IsRealTree.exists_tripod_center {T : Type*} [MetricSpace T] [IsRealTree T]
    (x y z : T) :
    ∃ (γ₁ γ₂ γ₃ : ℝ → T) (c : T),
      TauCeti.IsGeodesicSegment γ₁ x y ∧
      TauCeti.IsGeodesicSegment γ₂ y z ∧
      TauCeti.IsGeodesicSegment γ₃ z x ∧
      c ∈ γ₁ '' Set.Icc (0 : ℝ) 1 ∧
      c ∈ γ₂ '' Set.Icc (0 : ℝ) 1 ∧
      c ∈ γ₃ '' Set.Icc (0 : ℝ) 1 ∧
      dist x c = gromovProduct x y z ∧
      dist y c = gromovProduct y x z ∧
      dist z c = gromovProduct z x y := by
  classical
  obtain ⟨γ₁, hγ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  set gx := gromovProduct x y z
  set gy := gromovProduct y x z
  set gz := gromovProduct z x y
  have hgx0 : 0 ≤ gx := gromovProduct_nonneg x y z
  have hgy0 : 0 ≤ gy := gromovProduct_nonneg y x z
  have hgz0 : 0 ≤ gz := gromovProduct_nonneg z x y
  have hxy : gx + gy = dist x y := gromovProduct_add_gromovProduct₁₂ x y z
  have hyz : gy + gz = dist y z := by
    dsimp only [gy, gz]
    rw [gromovProduct_comm y x z, gromovProduct_comm z x y]
    exact gromovProduct_add_gromovProduct₁₂ y z x
  have hzx : gz + gx = dist z x := by
    dsimp only [gz, gx]
    rw [gromovProduct_comm x y z]
    exact gromovProduct_add_gromovProduct₁₂ z x y
  let t₁ : ℝ := if x = y then 0 else gx / dist x y
  have ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [t₁]
    split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < dist x y := dist_pos.mpr h
      exact ⟨div_nonneg hgx0 hpos.le, (div_le_one hpos).mpr (by linarith)⟩
  let c : T := γ₁ t₁
  have hxc : dist x c = gx := by
    dsimp only [c]
    by_cases h : x = y
    · have ht0 : t₁ = 0 := by simp [t₁, h]
      rw [ht0, hγ₁.source, dist_self]
      rw [h, dist_self] at hxy
      linarith
    · have hpos : 0 < dist x y := dist_pos.mpr h
      have hteq : t₁ = gx / dist x y := by simp [t₁, h]
      have hmem : gx / dist x y ∈ Set.Icc (0 : ℝ) 1 := hteq ▸ ht₁
      rw [hteq, hγ₁.dist_source_apply hmem, div_mul_cancel₀ _ hpos.ne']
  have hyc : dist y c = gy := by
    rw [dist_comm]
    dsimp only [c]
    by_cases h : x = y
    · have ht0 : t₁ = 0 := by simp [t₁, h]
      rw [ht0, hγ₁.source, ← h, dist_self]
      rw [h, dist_self] at hxy
      linarith
    · have hpos : 0 < dist x y := dist_pos.mpr h
      have hteq : t₁ = gx / dist x y := by simp [t₁, h]
      have hmem : gx / dist x y ∈ Set.Icc (0 : ℝ) 1 := hteq ▸ ht₁
      rw [hteq, hγ₁.dist_apply_target hmem]
      have hmul : (1 - gx / dist x y) * dist x y = dist x y - gx := by
        field_simp [hpos.ne']
      linarith
  have hzc : dist z c = gz := by
    have hx_min := IsRealTree.min_le_gromovProduct x c y z
    have hy_min := IsRealTree.min_le_gromovProduct y c x z
    have hxcy : gromovProduct x c y = gx := by
      rw [gromovProduct_eq, hxc, dist_comm c y, hyc]; linarith
    have hycx : gromovProduct y c x = gy := by
      rw [gromovProduct_eq, hyc, dist_comm c x, hxc, dist_comm y x]; linarith
    rw [hxcy, min_self, gromovProduct_eq, hxc, dist_comm x z, ← hzx, dist_comm c z] at hx_min
    rw [hycx, min_self, gromovProduct_eq, hyc, ← hyz, dist_comm c z] at hy_min
    have htri := dist_triangle x c z
    rw [dist_comm x z, ← hzx, hxc, dist_comm c z] at htri
    linarith
  have hsum2 : dist y c + dist c z = dist y z := by rw [hyc, dist_comm c z, hzc, hyz]
  have hsum3 : dist z c + dist c x = dist z x := by rw [hzc, dist_comm c x, hxc, hzx]
  obtain ⟨γ₂, hγ₂, hc₂⟩ := exists_isGeodesicSegment_mem_of_dist_eq_add hsum2
    (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y c)
    (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment c z)
  obtain ⟨γ₃, hγ₃, hc₃⟩ := exists_isGeodesicSegment_mem_of_dist_eq_add hsum3
    (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment z c)
    (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment c x)
  exact ⟨γ₁, γ₂, γ₃, c, hγ₁, hγ₂, hγ₃, ⟨t₁, ht₁, rfl⟩, hc₂, hc₃, hxc, hyc, hzc⟩

end RealTreeTripod

end Metric

namespace SimpleGraph

/-! ### Concrete Positive and Negative Weighted-Tree Witnesses -/

section Witnesses

/-- Symmetric edge weight on `pathGraph 3` assigning weight `2` to `{0, 1}` and `3` to `{1, 2}`
(and `3` elsewhere). -/
def pathGraphThreeWeight (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2 else 3

theorem pathGraphThreeWeight_def (i j : Fin 3) :
    pathGraphThreeWeight i j = if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 2 else 3 := rfl

/-- `SimpleGraph.pathGraphThreeWeight` is a positive symmetric edge weight on `pathGraph 3`. -/
theorem isPosEdgeWeight_pathGraphThreeWeight :
    (pathGraph 3).IsPosEdgeWeight pathGraphThreeWeight := by
  refine ⟨fun i j _ ↦ ?_, fun i j ↦ ?_⟩
  · dsimp only [pathGraphThreeWeight_def]
    split_ifs <;> norm_num
  · dsimp only [pathGraphThreeWeight_def]
    fin_cases i <;> fin_cases j <;> norm_num

/-- Exact weighted distance between endpoints `0` and `2` in `(pathGraph 3, pathGraphThreeWeight)`
equals `2 + 3 = 5`. -/
theorem weightedDist_pathGraphThreeWeight_zero_two :
    (pathGraph 3).weightedDist pathGraphThreeWeight 0 2 = 5 := by
  have hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have hp : (Walk.cons h01 (Walk.cons h12 Walk.nil)).IsPath := by
    refine (Walk.IsPath.of_adj h12).cons ?_
    simp [Walk.support_cons]
  have huniq : Walk.cons h01 (Walk.cons h12 Walk.nil) = hT.uniquePath 0 2 :=
    hT.uniquePath_eq_of_isPath hp
  rw [hT.weightedDist_eq_uniquePath_weight
      (fun _ _ h ↦ isPosEdgeWeight_pathGraphThreeWeight.nonneg h) 0 2, ← huniq]
  simp only [Walk.weight_cons, Walk.weight_nil, add_zero, pathGraphThreeWeight_def]
  norm_num

/-- Positive witness: `(pathGraph 3).WeightedMetric pathGraphThreeWeight` is Gromov
$0$-hyperbolic. -/
theorem isGromovHyperbolicWith_zero_weightedMetric_pathGraph_three :
    Metric.IsGromovHyperbolicWith 0
      ((pathGraph 3).WeightedMetric pathGraphThreeWeight
        (isTree_pathGraph_add_one 2).connected isPosEdgeWeight_pathGraphThreeWeight) :=
  (isTree_pathGraph_add_one 2).isGromovHyperbolicWith_zero_weightedMetric
    isPosEdgeWeight_pathGraphThreeWeight

/-- Positive witness: `(pathGraph 3).WeightedMetric pathGraphThreeWeight` embeds isometrically into
a metric tree (`Metric.IsRealTree`). -/
theorem exists_isometry_isRealTree_pathGraph_three :
    ∃ (R : Type) (_ : MetricSpace R) (_ : Metric.IsRealTree R)
      (f : (pathGraph 3).WeightedMetric pathGraphThreeWeight
        (isTree_pathGraph_add_one 2).connected isPosEdgeWeight_pathGraphThreeWeight → R),
      Isometry f :=
  (isTree_pathGraph_add_one 2).exists_isometry_isRealTree_weightedMetric
    isPosEdgeWeight_pathGraphThreeWeight

/-- Negative witness: the complete triangle `⊤ : SimpleGraph (Fin 3)` is not a tree. -/
theorem not_isTree_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsTree := by
  intro hT
  have hcard := hT.card_edgeFinset
  have hed : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  rw [hed, Fintype.card_fin] at hcard
  omega

/-- Negative witness: the $4$-cycle `cycleGraph 4` is not a tree. -/
theorem not_isTree_cycleGraph_four : ¬ (cycleGraph 4).IsTree := by
  intro hT
  have hcard := hT.card_edgeFinset
  have hed : (cycleGraph 4).edgeFinset.card = 4 := by decide
  rw [hed, Fintype.card_fin] at hcard
  omega

private lemma walk_weight_const_one {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), p.weight (fun _ _ ↦ (1 : ℝ)) = p.length
  | _, _, .nil => by simp
  | _, _, .cons _ q => by
    rw [Walk.weight_cons, walk_weight_const_one q, Walk.length_cons, Nat.cast_add, Nat.cast_one,
      add_comm]

private lemma weightedDist_cycleGraph_four_zero_two :
    (cycleGraph 4).weightedDist (fun _ _ ↦ (1 : ℝ)) 0 2 = 2 := by
  have h01 : (cycleGraph 4).Adj 0 1 := by decide
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  refine le_antisymm ?_ ?_
  · have hle := weightedDist_le_weight (G := cycleGraph 4) (fun _ _ _ ↦ zero_le_one)
      (Walk.cons h01 (Walk.cons h12 Walk.nil))
    rw [walk_weight_const_one] at hle
    simpa using hle
  · have hne : {r : ℝ | ∃ p : (cycleGraph 4).Walk 0 2, p.weight (fun _ _ ↦ 1) = r}.Nonempty :=
      ⟨2, Walk.cons h01 (Walk.cons h12 Walk.nil), by rw [walk_weight_const_one]; norm_num⟩
    rw [weightedDist_def]
    refine le_csInf hne ?_
    rintro _ ⟨p, rfl⟩
    rw [walk_weight_const_one]
    cases p with
    | @cons _ b _ h0b q =>
      cases q with
      | nil => exact absurd h0b (by decide : ¬ (cycleGraph 4).Adj 0 2)
      | cons _ r =>
        simp only [Walk.length_cons]
        exact_mod_cast (by omega : 2 ≤ r.length + 1 + 1)

private lemma weightedDist_cycleGraph_four_one_three :
    (cycleGraph 4).weightedDist (fun _ _ ↦ (1 : ℝ)) 1 3 = 2 := by
  have h12 : (cycleGraph 4).Adj 1 2 := by decide
  have h23 : (cycleGraph 4).Adj 2 3 := by decide
  refine le_antisymm ?_ ?_
  · have hle := weightedDist_le_weight (G := cycleGraph 4) (fun _ _ _ ↦ zero_le_one)
      (Walk.cons h12 (Walk.cons h23 Walk.nil))
    rw [walk_weight_const_one] at hle
    simpa using hle
  · have hne : {r : ℝ | ∃ p : (cycleGraph 4).Walk 1 3, p.weight (fun _ _ ↦ 1) = r}.Nonempty :=
      ⟨2, Walk.cons h12 (Walk.cons h23 Walk.nil), by rw [walk_weight_const_one]; norm_num⟩
    rw [weightedDist_def]
    refine le_csInf hne ?_
    rintro _ ⟨p, rfl⟩
    rw [walk_weight_const_one]
    cases p with
    | @cons _ b _ h1b q =>
      cases q with
      | nil => exact absurd h1b (by decide : ¬ (cycleGraph 4).Adj 1 3)
      | cons _ r =>
        simp only [Walk.length_cons]
        exact_mod_cast (by omega : 2 ≤ r.length + 1 + 1)

/-- Negative witness: the unit-weighted $4$-cycle `(cycleGraph 4).WeightedMetric` is not Gromov
$0$-hyperbolic. -/
theorem not_isGromovHyperbolicWith_zero_weightedMetric_cycleGraph_four :
    ¬ Metric.IsGromovHyperbolicWith 0
      ((cycleGraph 4).WeightedMetric (fun _ _ ↦ (1 : ℝ))
        connected_cycleGraph_add_one (isPosEdgeWeight_const (cycleGraph 4) one_pos)) := by
  intro hhyp
  let C₄ := (cycleGraph 4).WeightedMetric (fun _ _ ↦ (1 : ℝ))
    connected_cycleGraph_add_one (isPosEdgeWeight_const (cycleGraph 4) one_pos)
  have hfp := hhyp.dist_add_dist_le (⟨0⟩ : C₄) ⟨2⟩ ⟨1⟩ ⟨3⟩
  have h01 : _root_.Dist.dist (⟨0⟩ : C₄) ⟨1⟩ ≤ 1 :=
    weightedDist_adj_le (fun _ _ _ ↦ zero_le_one) (by decide : (cycleGraph 4).Adj 0 1)
  have h23 : _root_.Dist.dist (⟨2⟩ : C₄) ⟨3⟩ ≤ 1 :=
    weightedDist_adj_le (fun _ _ _ ↦ zero_le_one) (by decide : (cycleGraph 4).Adj 2 3)
  have h03 : _root_.Dist.dist (⟨0⟩ : C₄) ⟨3⟩ ≤ 1 :=
    weightedDist_adj_le (fun _ _ _ ↦ zero_le_one) (by decide : (cycleGraph 4).Adj 0 3)
  have h21 : _root_.Dist.dist (⟨2⟩ : C₄) ⟨1⟩ ≤ 1 :=
    weightedDist_adj_le (fun _ _ _ ↦ zero_le_one) (by decide : (cycleGraph 4).Adj 2 1)
  have h02 : _root_.Dist.dist (⟨0⟩ : C₄) ⟨2⟩ = 2 := weightedDist_cycleGraph_four_zero_two
  have h13 : _root_.Dist.dist (⟨1⟩ : C₄) ⟨3⟩ = 2 := weightedDist_cycleGraph_four_one_three
  rw [h02, h13, mul_zero, add_zero] at hfp
  rcases le_max_iff.mp hfp with hle | hle <;> linarith

end Witnesses

end SimpleGraph
