module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.SimpleGraph.BranchComponents
public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric

/-!
# Tree Splitting, Jordan Centroids, Star-or-Path Dichotomy, and Subtree Growth

This module develops general structural and splitting theorems for trees on `SimpleGraph V`,
building on Mathlib's `SimpleGraph.IsTree` and `SimpleGraph.starGraph`, TauCeti's
`TauCeti.IsTree.neighborSetEquivConnectedComponentCompl`, and `PaperLib`'s rooted-tree,
subtree-hull, and bridge-metric libraries:

1. **Bridge-branch decomposition**: every edge of a tree is a bridge, each bridge reachability
   set `T.bridgeReachSet y x` induces a tree and coincides with the rooted sector `hT.sector x y`
   and with the corresponding connected component of `T.induce {x}ᶜ`. Distinct branches around `x`
   are pairwise disjoint, partition `{x}ᶜ`, satisfy the exact inter-branch distance formula
   `T.dist u v = T.dist u y₁ + 2 + T.dist y₂ v`, and glue with `x` into induced subtrees for any
   subset `S ⊆ T.neighborSet x`.
2. **Jordan centroid and balanced edge-splitting**: every finite tree admits a centroid vertex `x`
   whose branches all have size at most `Fintype.card V / 2` (in both `bridgeReachSet` and
   `ConnectedComponent` formulations). As a consequence, every finite tree with maximum degree at
   most `d` and `2 ≤ d < Fintype.card V` has an edge whose deletion leaves two subtrees each of
   size at least `Fintype.card V / d`.
3. **Degree-diameter bound and star-or-path dichotomy**: any finite tree of maximum degree at
   most `D` and diameter at most `L` has at most `∑ k ∈ Finset.range (L + 1), D ^ k` vertices
   (and at most `D ^ L` when `2 ≤ D` and every degree is `< D`). Combining this with induced
   embeddings of `starGraph` from high-degree vertices and `pathGraph` from long geodesics yields
   the star-or-path embedding dichotomy.
4. **Monotone subtree growth and minimal connecting subtrees**: every induced subtree of a finite
   tree extends vertex-by-vertex to `Set.univ` through induced subtrees, and any two disjoint
   induced subtrees are joined by a shortest-distance induced subtree of exact cardinality
   `S₁.ncard + S₂.ncard + T.dist u₁ u₂ - 1`.
5. **Concrete witnesses**: a centroid witness at the middle vertex of `pathGraph 3`, and a
   sharpness counterexample showing that `2 ≤ d` cannot be weakened to `d = 1` on `pathGraph 2`.

## Main declarations

- `SimpleGraph.IsTree.isBridge_of_adj`, `SimpleGraph.IsTree.isTree_induce_bridgeReachSet`,
  `SimpleGraph.IsTree.bridgeReachSet_eq_sector`,
  `SimpleGraph.IsTree.pairwise_disjoint_bridgeReachSet_neighborSet`,
  `SimpleGraph.IsTree.biUnion_bridgeReachSet_neighborSet`,
  `SimpleGraph.IsTree.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff`,
  `SimpleGraph.IsTree.image_val_supp_neighborSetEquivConnectedComponentCompl`,
  `SimpleGraph.IsTree.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor`,
  `SimpleGraph.IsTree.dist_eq_two_of_mem_bridgeReachSet_neighbor`,
  `SimpleGraph.IsTree.isTree_induce_union_bridgeReachSet`,
  `SimpleGraph.IsTree.ncard_bridgeReachSet_add_swap`,
  `SimpleGraph.IsTree.sum_ncard_bridgeReachSet_neighborFinset`
- `SimpleGraph.IsTree.exists_centroid`, `SimpleGraph.IsTree.exists_centroid_branch_le_half`,
  `SimpleGraph.IsTree.exists_edge_split_ge_div`
- `SimpleGraph.IsTree.card_le_sum_pow_of_degree_le_of_dist_le`,
  `SimpleGraph.IsTree.card_le_pow_of_degree_lt_of_dist_le`,
  `SimpleGraph.IsAcyclic.exists_embedding_starGraph_of_le_ncard_neighborSet`,
  `SimpleGraph.IsTree.exists_embedding_pathGraph_of_le_dist`,
  `SimpleGraph.IsTree.exists_embedding_starGraph_or_pathGraph_of_pow_lt`,
  `SimpleGraph.IsTree.exists_embedding_starGraph_or_pathGraph`,
  `SimpleGraph.IsTree.exists_maxDegree_and_diam_embeddings`
- `SimpleGraph.IsTree.exists_insert_isTree_of_ne_univ`,
  `SimpleGraph.IsTree.exists_monotone_subtree_chain`,
  `SimpleGraph.IsTree.exists_min_dist_connecting_subtree`
- `SimpleGraph.pathGraph_three_centroid_one`, `SimpleGraph.not_exists_edge_split_pathGraph_two_one`

## References

* Zhiwei Guo, Haixing Zhao, Hong-Jian Lai, Yaping Mao, *On the regular k-independence number of
  graphs*, arXiv:1505.04867 (2015) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Bridge-Branch Decomposition of Trees -/

section BridgeBranches

variable {V : Type*} {T : SimpleGraph V}

private lemma IsTree.isAcyclic_induce (hT : T.IsTree) (S : Set V) : (T.induce S).IsAcyclic :=
  hT.isAcyclic.comap (Embedding.induce (G := T) S).toHom (Embedding.induce (G := T) S).injective

/-- Every edge of a tree is a bridge. -/
theorem IsTree.isBridge_of_adj (hT : T.IsTree) {u v : V} (huv : T.Adj u v) :
    T.IsBridge s(u, v) :=
  isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv

/-- Every bridge reachability set of a tree induces a tree. -/
theorem IsTree.isTree_induce_bridgeReachSet (hT : T.IsTree) (u v : V) :
    (T.induce (T.bridgeReachSet u v)).IsTree :=
  ⟨T.connected_induce_bridgeReachSet u v, hT.isAcyclic_induce _⟩

/-- In a tree `T`, for an edge `x ~ y`, the bridge reachability set on the side of `y` coincides
with the rooted sector of `y` relative to root `x`. -/
theorem IsTree.bridgeReachSet_eq_sector (hT : T.IsTree) {x y : V} (hxy : T.Adj x y) :
    T.bridgeReachSet y x = hT.sector x y := by
  have hbr : T.IsBridge s(x, y) := hT.isBridge_of_adj hxy
  ext v
  rw [IsTree.mem_sector_iff, hT.isAncestor_iff_dist_add_dist_eq, dist_eq_one_iff_adj.mpr hxy]
  constructor
  · intro hv
    have hdist := hbr.dist_eq_add_one_add_of_adj hxy (T.self_mem_bridgeReachSet x y) hv
    rw [dist_self, zero_add] at hdist
    exact hdist.symm
  · intro hdist
    by_contra hv
    have hvx : v ∈ T.bridgeReachSet x y :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr v).not.mp hv |> not_not.mp
    have hbr' : T.IsBridge s(y, x) := by rwa [Sym2.eq_swap]
    have hdist' := hbr'.dist_eq_add_one_add_of_adj hxy.symm (T.self_mem_bridgeReachSet y x) hvx
    rw [dist_self, zero_add] at hdist'
    omega

/-- The bridge reachability branches attached to distinct neighbors of a vertex `x` in a tree are
pairwise disjoint. -/
theorem IsTree.pairwise_disjoint_bridgeReachSet_neighborSet (hT : T.IsTree) (x : V) :
    Pairwise (fun y₁ y₂ : T.neighborSet x ↦
      Disjoint (T.bridgeReachSet y₁.val x) (T.bridgeReachSet y₂.val x)) := by
  intro y₁ y₂ hne
  rw [hT.bridgeReachSet_eq_sector y₁.property, hT.bridgeReachSet_eq_sector y₂.property]
  exact hT.disjoint_sector_of_isChild_ne
    ⟨y₁.property, hT.isAncestor_root x y₁.val⟩ ⟨y₂.property, hT.isAncestor_root x y₂.val⟩
        (Subtype.coe_ne_coe.mpr hne)

/-- In a tree `T`, the union of the bridge reachability sets over all neighbors of `x` equals
`{x}ᶜ`. -/
theorem IsTree.biUnion_bridgeReachSet_neighborSet (hT : T.IsTree) (x : V) :
    (⋃ y ∈ T.neighborSet x, T.bridgeReachSet y x) = {x}ᶜ := by
  have hchildren : hT.children x x = T.neighborSet x := by
    ext y
    simp [IsTree.mem_children_iff, IsTree.isChild_def]
  have hsec := hT.sector_eq_insert_biUnion_children x x
  rw [hT.sector_root x, hchildren] at hsec
  ext v
  simp only [Set.mem_iUnion, mem_neighborSet, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, hxy, hv⟩ rfl
    exact (hT.isBridge_of_adj hxy).notMem_bridgeReachSet_swap hv
  · intro hvx
    have hv : v ∈ insert x (⋃ y ∈ T.neighborSet x, hT.sector x y) := by
      rw [← hsec]
      exact Set.mem_univ v
    rcases Set.mem_insert_iff.mp hv with rfl | hmem
    · exact (hvx rfl).elim
    · simp only [Set.mem_iUnion, mem_neighborSet] at hmem
      obtain ⟨y, hxy, hvy⟩ := hmem
      exact ⟨y, hxy, (hT.bridgeReachSet_eq_sector hxy).symm ▸ hvy⟩

/-- In a tree `T`, for an edge `x ~ y`, the side `T.bridgeReachSet x y` decomposes as `x` together
with the branches of all other neighbors of `x`. -/
theorem IsTree.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff (hT : T.IsTree) {x y : V}
    (hxy : T.Adj x y) :
    T.bridgeReachSet x y = insert x (⋃ z ∈ T.neighborSet x \ {y}, T.bridgeReachSet z x) := by
  have hbr : T.IsBridge s(x, y) := hT.isBridge_of_adj hxy
  ext v
  constructor
  · intro hv
    by_cases hvx : v = x
    · rw [hvx]
      exact Set.mem_insert x _
    · have hvc : v ∈ ({x}ᶜ : Set V) := hvx
      rw [← hT.biUnion_bridgeReachSet_neighborSet x] at hvc
      simp only [Set.mem_iUnion, mem_neighborSet] at hvc
      obtain ⟨z, hxz, hvz⟩ := hvc
      have hzy : z ≠ y := by
        rintro rfl
        exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet hv hvz
      exact Set.mem_insert_of_mem x (Set.mem_biUnion ⟨hxz, hzy⟩ hvz)
  · intro hv
    rcases Set.mem_insert_iff.mp hv with hvx | hmem
    · rw [hvx]
      exact T.self_mem_bridgeReachSet x y
    · simp only [Set.mem_iUnion, Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff] at hmem
      obtain ⟨z, ⟨hxz, hzy⟩, hvz⟩ := hmem
      have hnot : v ∉ T.bridgeReachSet y x := by
        have hdisj := hT.pairwise_disjoint_bridgeReachSet_neighborSet x
          (i := ⟨z, hxz⟩) (j := ⟨y, hxy⟩) (fun h ↦ hzy (congrArg Subtype.val h))
        exact Set.disjoint_left.mp hdisj hvz
      have hswap := (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr v).not.mp hnot
      exact not_not.mp hswap

/-- The image of the connected-component support corresponding to a neighbor `y` of `x` in
`T.induce {x}ᶜ` is precisely `T.bridgeReachSet y.1 x`. -/
theorem IsTree.image_val_supp_neighborSetEquivConnectedComponentCompl (hT : T.IsTree) (x : V)
    (y : T.neighborSet x) :
    Subtype.val '' (TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT x y).supp =
      T.bridgeReachSet y.val x := by
  let H := T.induce ({x}ᶜ : Set V)
  ext v
  constructor
  · rintro ⟨⟨w, hwx⟩, hw, rfl⟩
    rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply,
      ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hw
    obtain ⟨p⟩ := hw.symm
    let q : T.Walk y.val w := p.map (Embedding.induce (G := T) ({x}ᶜ : Set V)).toHom
    have hnot : s(y.val, x) ∉ q.edges := by
      intro hmem
      have hx_supp : x ∈ q.support := Walk.fst_mem_support_of_mem_edges q (by rwa [Sym2.eq_swap])
      have hmap : q.support = p.support.map Subtype.val :=
        Walk.support_map (Embedding.induce (G := T) ({x}ᶜ : Set V)).toHom p
      rw [hmap, List.mem_map] at hx_supp
      obtain ⟨z, -, hz⟩ := hx_supp
      exact z.property hz
    exact mem_bridgeReachSet.mpr (reachable_deleteEdges_iff_exists_walk.mpr ⟨q, hnot⟩)
  · intro hv
    have hvx : v ≠ x := fun h ↦ (hT.isBridge_of_adj y.property).notMem_bridgeReachSet_swap (h ▸ hv)
    refine ⟨⟨v, hvx⟩, ?_, rfl⟩
    rw [TauCeti.IsTree.neighborSetEquivConnectedComponentCompl_apply,
      ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    obtain ⟨p⟩ := (T.connected_induce_bridgeReachSet y.val x)
      ⟨v, hv⟩ ⟨y.val, T.self_mem_bridgeReachSet y.val x⟩
    have hsub : T.bridgeReachSet y.val x ⊆ ({x}ᶜ : Set V) := fun z hz hzx ↦
      (hT.isBridge_of_adj y.property).notMem_bridgeReachSet_swap (hzx ▸ hz)
    let f : T.induce (T.bridgeReachSet y.val x) →g H :=
      ⟨fun z ↦ ⟨z.val, hsub z.property⟩, fun h ↦ h⟩
    exact ⟨p.map f⟩

/-- Exact inter-branch distance formula: for distinct neighbors `y₁ ≠ y₂` of `x` in a tree `T`,
every `u ∈ T.bridgeReachSet y₁ x` and `v ∈ T.bridgeReachSet y₂ x` satisfy
`T.dist u v = T.dist u y₁ + 2 + T.dist y₂ v`. -/
theorem IsTree.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor (hT : T.IsTree) {x y₁ y₂ : V}
    (h₁ : T.Adj x y₁) (h₂ : T.Adj x y₂) (hne : y₁ ≠ y₂)
    {u v : V} (hu : u ∈ T.bridgeReachSet y₁ x) (hv : v ∈ T.bridgeReachSet y₂ x) :
    T.dist u v = T.dist u y₁ + 2 + T.dist y₂ v := by
  have hbr₁ : T.IsBridge s(y₁, x) := hT.isBridge_of_adj h₁.symm
  have hbr₂ : T.IsBridge s(x, y₂) := hT.isBridge_of_adj h₂
  have hdisj : Disjoint (T.bridgeReachSet y₁ x) (T.bridgeReachSet y₂ x) :=
    hT.pairwise_disjoint_bridgeReachSet_neighborSet x (i := ⟨y₁, h₁⟩) (j := ⟨y₂, h₂⟩)
      (fun h ↦ hne (congrArg Subtype.val h))
  have hv₁ : v ∈ T.bridgeReachSet x y₁ :=
    (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr₁ v).mpr
      (Set.disjoint_right.mp hdisj hv)
  have hd₁ := hbr₁.dist_eq_add_one_add_of_adj h₁.symm hu hv₁
  have hd₂ := hbr₂.dist_eq_add_one_add_of_adj h₂ (T.self_mem_bridgeReachSet x y₂) hv
  rw [dist_self, zero_add] at hd₂
  omega

/-- Distinct neighbors `y₁ ≠ y₂` of `x` in a tree `T` lie at distance `2`, and any two vertices
from their respective branches lie at distance at least `2`. -/
theorem IsTree.dist_eq_two_of_mem_bridgeReachSet_neighbor (hT : T.IsTree) {x y₁ y₂ : V}
    (h₁ : T.Adj x y₁) (h₂ : T.Adj x y₂) (hne : y₁ ≠ y₂) :
    T.dist y₁ y₂ = 2 ∧
      ∀ u ∈ T.bridgeReachSet y₁ x, ∀ v ∈ T.bridgeReachSet y₂ x, 2 ≤ T.dist u v := by
  refine ⟨?_, fun u hu v hv ↦ ?_⟩
  · have h := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor h₁ h₂ hne
      (T.self_mem_bridgeReachSet y₁ x) (T.self_mem_bridgeReachSet y₂ x)
    simpa using h
  · have h := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor h₁ h₂ hne hu hv
    omega

/-- In a tree `T`, attaching any family `S ⊆ T.neighborSet x` of bridge branches to `x` yields an
induced subtree. -/
theorem IsTree.isTree_induce_union_bridgeReachSet (hT : T.IsTree) (x : V) (S : Set V)
    (hS : S ⊆ T.neighborSet x) :
    (T.induce (insert x (⋃ y ∈ S, T.bridgeReachSet y x))).IsTree := by
  let U : Set V := insert x (⋃ y ∈ S, T.bridgeReachSet y x)
  refine ⟨?_, hT.isAcyclic_induce U⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨x, Set.mem_insert x _⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hw with rfl | hmem
  · exact .rfl
  · simp only [Set.mem_iUnion] at hmem
    obtain ⟨y, hyS, hwy⟩ := hmem
    have hxy : T.Adj x y := hS hyS
    have hyU : y ∈ U :=
      Set.mem_insert_of_mem x (Set.mem_biUnion hyS (T.self_mem_bridgeReachSet y x))
    have hstep : (T.induce U).Reachable ⟨x, Set.mem_insert x _⟩ ⟨y, hyU⟩ :=
      Adj.reachable hxy
    have hsub : T.bridgeReachSet y x ⊆ U := fun z hz ↦
      Set.mem_insert_of_mem x (Set.mem_biUnion hyS hz)
    let f : T.induce (T.bridgeReachSet y x) →g T.induce U :=
      ⟨fun z ↦ ⟨z.val, hsub z.property⟩, fun h ↦ h⟩
    have hreach : (T.induce (T.bridgeReachSet y x)).Reachable
        ⟨y, T.self_mem_bridgeReachSet y x⟩ ⟨w, hwy⟩ :=
      (T.connected_induce_bridgeReachSet y x) _ _
    exact hstep.trans (hreach.map f)

/-- In a finite tree `T`, the cardinalities of the two bridge sides of any edge `x ~ y` sum to
`Fintype.card V`. -/
theorem IsTree.ncard_bridgeReachSet_add_swap [Fintype V] (hT : T.IsTree) {x y : V}
    (hxy : T.Adj x y) :
    (T.bridgeReachSet x y).ncard + (T.bridgeReachSet y x).ncard = Fintype.card V := by
  have hcard := hT.connected.card_edgeSide_add_swap (hT.isBridge_of_adj hxy)
  simpa [← coe_edgeSide_eq_bridgeReachSet, Set.ncard_coe_finset] using hcard

/-- In a finite tree `T`, `1` plus the sum of the cardinalities of the branches attached to a
vertex `x` equals `Fintype.card V`. -/
theorem IsTree.sum_ncard_bridgeReachSet_neighborFinset [Fintype V] [DecidableRel T.Adj]
    (hT : T.IsTree) (x : V) :
    1 + ∑ y ∈ T.neighborFinset x, (T.bridgeReachSet y x).ncard = Fintype.card V := by
  classical
  let f : V → Finset V := fun y ↦ (T.bridgeReachSet y x).toFinset
  have hdisj : Set.PairwiseDisjoint (T.neighborFinset x : Set V) f := by
    intro y₁ hy₁ y₂ hy₂ hne
    rw [Function.onFun, ← Finset.disjoint_coe]
    have h1 : T.Adj x y₁ := (mem_neighborFinset T x y₁).mp hy₁
    have h2 : T.Adj x y₂ := (mem_neighborFinset T x y₂).mp hy₂
    have hd := hT.pairwise_disjoint_bridgeReachSet_neighborSet x
      (i := ⟨y₁, h1⟩) (j := ⟨y₂, h2⟩) (fun h ↦ hne (congrArg Subtype.val h))
    simpa [f] using hd
  have hbiUnion : (T.neighborFinset x).biUnion f = Finset.univ.erase x := by
    ext v
    simp only [Finset.mem_biUnion, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
      and_true, Set.mem_toFinset, f]
    have h := Set.ext_iff.mp (hT.biUnion_bridgeReachSet_neighborSet x) v
    simpa [Set.mem_iUnion, mem_neighborSet] using h
  have hsum : ∑ y ∈ T.neighborFinset x, (T.bridgeReachSet y x).ncard =
      (Finset.univ.erase x).card := by
    rw [← hbiUnion, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [f, Set.ncard_eq_toFinset_card']
  rw [hsum, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  omega

end BridgeBranches

/-! ### Jordan Centroid and Balanced Edge-Splitting -/

section CentroidAndSplitting

variable {V : Type*} {T : SimpleGraph V}

/-- **Jordan Centroid Theorem (bridge-branch form)**: every finite tree has a vertex `x` all of
whose attached bridge branches have size at most `Fintype.card V / 2`. -/
theorem IsTree.exists_centroid [Fintype V] (hT : T.IsTree) :
    ∃ x : V, ∀ y : V, T.Adj x y → (T.bridgeReachSet y x).ncard ≤ Fintype.card V / 2 := by
  classical
  let weight : V → ℕ := fun x ↦ (T.neighborFinset x).sup fun y ↦ (T.bridgeReachSet y x).ncard
  have huniv : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr hT.connected.nonempty
  obtain ⟨x, -, hx_min⟩ := Finset.exists_min_image Finset.univ weight huniv
  refine ⟨x, fun y hxy ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hle_wx : (T.bridgeReachSet y x).ncard ≤ weight x :=
    Finset.le_sup (f := fun z ↦ (T.bridgeReachSet z x).ncard) ((mem_neighborFinset T x y).mpr hxy)
  have hwy_lt : weight y < (T.bridgeReachSet y x).ncard := by
    rw [Finset.sup_lt_iff (Nat.zero_lt_of_lt hgt)]
    intro z hz
    have hyz : T.Adj y z := (mem_neighborFinset T y z).mp hz
    by_cases hzx : z = x
    · subst hzx
      have hsum := hT.ncard_bridgeReachSet_add_swap hxy
      omega
    · have hsub : T.bridgeReachSet z y ⊆ T.bridgeReachSet y x := by
        rw [hT.bridgeReachSet_eq_insert_biUnion_neighborSet_sdiff hxy.symm]
        intro w hw
        exact Set.mem_insert_of_mem y (Set.mem_biUnion ⟨hyz, hzx⟩ hw)
      have hssub : T.bridgeReachSet z y ⊂ T.bridgeReachSet y x :=
        LE.le.ssubset_of_ne hsub fun heq ↦
          (hT.isBridge_of_adj hyz).notMem_bridgeReachSet_swap
            (heq ▸ T.self_mem_bridgeReachSet y x)
      exact Set.ncard_lt_ncard hssub (Set.toFinite _)
  have hmin : weight x ≤ weight y := hx_min y (Finset.mem_univ y)
  omega

/-- **Jordan Centroid Theorem (component form)**: every finite tree has a vertex `x` such that
every connected component of `T.induce {x}ᶜ` has cardinality at most `Fintype.card V / 2`. -/
theorem IsTree.exists_centroid_branch_le_half [Fintype V] (hT : T.IsTree) :
    ∃ x : V, ∀ C : (T.induce ({x}ᶜ : Set V)).ConnectedComponent,
      C.supp.ncard ≤ Fintype.card V / 2 := by
  obtain ⟨x, hx⟩ := hT.exists_centroid
  refine ⟨x, fun C ↦ ?_⟩
  let e := TauCeti.IsTree.neighborSetEquivConnectedComponentCompl hT x
  let y := e.symm C
  have hC : e y = C := e.apply_symm_apply C
  have himg := hT.image_val_supp_neighborSetEquivConnectedComponentCompl x y
  rw [hC] at himg
  have hcard : C.supp.ncard = (T.bridgeReachSet y.val x).ncard := by
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  rw [hcard]
  exact hx y.val y.property

/-- **Bounded-Degree Balanced Edge-Splitting Theorem**: in a finite tree with maximum degree at
most `d` and `2 ≤ d < Fintype.card V`, there is an edge `u ~ v` whose deletion separates the tree
into two subtrees each of size at least `Fintype.card V / d`. -/
theorem IsTree.exists_edge_split_ge_div [Fintype V] (hT : T.IsTree) {d : ℕ} (hd : 2 ≤ d)
    (hdn : d < Fintype.card V) (hdeg : ∀ v : V, (T.neighborSet v).ncard ≤ d) :
    ∃ u v : V, T.Adj u v ∧
      Fintype.card V / d ≤ (T.bridgeReachSet u v).ncard ∧
      Fintype.card V / d ≤ (T.bridgeReachSet v u).ncard := by
  classical
  obtain ⟨x, hx⟩ := hT.exists_centroid
  have hdiv_pos : 1 ≤ Fintype.card V / d := Nat.div_pos hdn.le (by omega)
  have hdiv_le_half : Fintype.card V / d ≤ Fintype.card V / 2 := Nat.div_le_div_left hd (by omega)
  have hex : ∃ y : V, T.Adj x y ∧ Fintype.card V / d ≤ (T.bridgeReachSet y x).ncard := by
    by_contra hno
    push Not at hno
    have hsum_le : ∑ y ∈ T.neighborFinset x, (T.bridgeReachSet y x).ncard ≤
        (T.neighborFinset x).card * (Fintype.card V / d - 1) := by
      calc
        ∑ y ∈ T.neighborFinset x, (T.bridgeReachSet y x).ncard
          ≤ ∑ _y ∈ T.neighborFinset x, (Fintype.card V / d - 1) := by
            refine Finset.sum_le_sum fun y hy ↦ ?_
            have hlt := hno y ((mem_neighborFinset T x y).mp hy)
            omega
        _ = (T.neighborFinset x).card * (Fintype.card V / d - 1) := by simp
    have hcard_nb : (T.neighborFinset x).card ≤ d := by
      have hcoe : ((T.neighborFinset x : Finset V) : Set V) = T.neighborSet x := by
        ext y
        simp
      rw [← Set.ncard_coe_finset, hcoe]
      exact hdeg x
    have htot := hT.sum_ncard_bridgeReachSet_neighborFinset x
    have hmul : d * (Fintype.card V / d - 1) + d = d * (Fintype.card V / d) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have hge : d ≤ d * (Fintype.card V / d) := by
        simpa using Nat.mul_le_mul_left d hdiv_pos
      omega
    have hmul_le : d * (Fintype.card V / d) ≤ Fintype.card V := Nat.mul_div_le _ _
    have hprod_le : (T.neighborFinset x).card * (Fintype.card V / d - 1) ≤
        d * (Fintype.card V / d - 1) := Nat.mul_le_mul_right _ hcard_nb
    omega
  obtain ⟨y, hxy, hy_ge⟩ := hex
  have hy_le : (T.bridgeReachSet y x).ncard ≤ Fintype.card V / 2 := hx y hxy
  have hsum := hT.ncard_bridgeReachSet_add_swap hxy
  exact ⟨x, y, hxy, by omega, hy_ge⟩

end CentroidAndSplitting

/-! ### Degree-Diameter Cardinality Bound and Star-or-Path Dichotomy -/

section StarOrPath

variable {V : Type*} {G T : SimpleGraph V}

/-- Every finite tree with maximum degree at most `D` and pairwise distances at most `L` has at
most `∑ k ∈ Finset.range (L + 1), D ^ k` vertices. -/
theorem IsTree.card_le_sum_pow_of_degree_le_of_dist_le [Fintype V] (hT : T.IsTree) {D L : ℕ}
    (hdeg : ∀ v : V, (T.neighborSet v).ncard ≤ D) (hdist : ∀ u v : V, T.dist u v ≤ L) :
    Fintype.card V ≤ ∑ k ∈ Finset.range (L + 1), D ^ k := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  let level : ℕ → Finset V := fun k ↦ Finset.univ.filter fun v ↦ T.dist r v = k
  have hlevel_le : ∀ k, (level k).card ≤ D ^ k := by
    intro k
    induction k with
    | zero =>
      have h0 : level 0 = {r} := by
        ext v
        simp only [level, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [hT.connected.dist_eq_zero_iff, eq_comm]
      simp [h0]
    | succ k ih =>
      have hsub : level (k + 1) ⊆ (level k).biUnion fun u ↦ T.neighborFinset u := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, level] at hv
        have hvr : v ≠ r := by
          rintro rfl
          simp at hv
        refine Finset.mem_biUnion.mpr ⟨hT.treeParent r v, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, level]
          have hlen := hT.vertexLength_treeParent_add_one hvr
          rw [vertexLength_def, vertexLength_def] at hlen
          omega
        · exact (mem_neighborFinset T _ _).mpr (hT.adj_treeParent hvr)
      calc
        (level (k + 1)).card
          ≤ ((level k).biUnion fun u ↦ T.neighborFinset u).card := Finset.card_le_card hsub
        _ ≤ ∑ u ∈ level k, (T.neighborFinset u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ level k, D := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            have hcoe : ((T.neighborFinset u : Finset V) : Set V) = T.neighborSet u := by
              ext w; simp
            rw [← Set.ncard_coe_finset, hcoe]
            exact hdeg u
        _ = (level k).card * D := by simp
        _ ≤ D ^ k * D := Nat.mul_le_mul_right D ih
        _ = D ^ (k + 1) := by rw [pow_succ]
  have huniv : (Finset.univ : Finset V) ⊆ (Finset.range (L + 1)).biUnion level := by
    intro v _
    refine Finset.mem_biUnion.mpr ⟨T.dist r v, Finset.mem_range.mpr (Nat.lt_succ_of_le (hdist r v)),
      ?_⟩
    simp [level]
  calc
    Fintype.card V = (Finset.univ : Finset V).card := rfl
    _ ≤ ((Finset.range (L + 1)).biUnion level).card := Finset.card_le_card huniv
    _ ≤ ∑ k ∈ Finset.range (L + 1), (level k).card := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.range (L + 1), D ^ k := Finset.sum_le_sum fun k _ ↦ hlevel_le k

private lemma sum_range_pred_pow_le_pow {D : ℕ} (hD : 2 ≤ D) (L : ℕ) :
    ∑ k ∈ Finset.range (L + 1), (D - 1) ^ k ≤ D ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have hmul : ∑ k ∈ Finset.range (L + 1), (D - 1) ^ (k + 1) =
        (D - 1) * ∑ k ∈ Finset.range (L + 1), (D - 1) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']
    rw [hmul]
    have hstep : (D - 1) * ∑ k ∈ Finset.range (L + 1), (D - 1) ^ k ≤ (D - 1) * D ^ L :=
      Nat.mul_le_mul_left (D - 1) ih
    have hpow_pos : 1 ≤ D ^ L := Nat.one_le_pow L D (by omega)
    have hsub : (D - 1) * D ^ L + D ^ L = D ^ (L + 1) := by
      rw [Nat.sub_mul, one_mul, pow_succ']
      have hle : D ^ L ≤ D * D ^ L := Nat.le_mul_of_pos_left _ (by omega)
      omega
    omega

/-- In a finite tree where every vertex has degree strictly less than `D` (`2 ≤ D`) and every
pairwise distance is at most `L`, the number of vertices is at most `D ^ L`. -/
theorem IsTree.card_le_pow_of_degree_lt_of_dist_le [Fintype V] (hT : T.IsTree) {D L : ℕ}
    (hD : 2 ≤ D) (hdeg : ∀ v : V, (T.neighborSet v).ncard < D)
    (hdist : ∀ u v : V, T.dist u v ≤ L) :
    Fintype.card V ≤ D ^ L := by
  have hdeg' : ∀ v : V, (T.neighborSet v).ncard ≤ D - 1 := fun v ↦ Nat.le_sub_one_of_lt (hdeg v)
  exact (hT.card_le_sum_pow_of_degree_le_of_dist_le hdeg' hdist).trans
    (sum_range_pred_pow_le_pow hD L)

/-- In an acyclic graph `G`, any vertex `x` with at least `k` neighbors yields an induced embedding
of the star graph on `Option (Fin k)` centered at `none`. -/
theorem IsAcyclic.exists_embedding_starGraph_of_le_ncard_neighborSet (hG : G.IsAcyclic) {x : V}
    {k : ℕ} (hk : k ≤ (G.neighborSet x).ncard) :
    Nonempty (starGraph (none : Option (Fin k)) ↪g G) := by
  classical
  cases k with
  | zero =>
    refine ⟨⟨⟨fun _ ↦ x, fun a b _ ↦ ?_⟩, ?_⟩⟩
    · cases a with
      | none =>
        cases b with
        | none => rfl
        | some j => exact j.elim0
      | some i => exact i.elim0
    · intro a b
      cases a with
      | none =>
        cases b with
        | none => simp
        | some j => exact j.elim0
      | some i => exact i.elim0
  | succ k =>
    have hfin : (G.neighborSet x).Finite := Set.finite_of_ncard_pos (by omega)
    have hcard : k + 1 ≤ hfin.toFinset.card := by
      rwa [Set.ncard_eq_toFinset_card _ hfin] at hk
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
    let e : Fin (k + 1) ≃ s := (Fintype.equivFinOfCardEq (by simpa using hs_card)).symm
    let f : Option (Fin (k + 1)) → V := fun o ↦ match o with
      | none => x
      | some i => (e i).val
    have hmem : ∀ i : Fin (k + 1), G.Adj x (e i).val := fun i ↦
      hfin.mem_toFinset.mp (hs_sub (e i).property)
    have hinj : Function.Injective f := by
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some j => exact ((hmem j).ne hab).elim
      | some i =>
        cases b with
        | none => exact ((hmem i).ne hab.symm).elim
        | some j => exact congrArg some (e.injective (Subtype.ext hab))
    refine ⟨⟨⟨f, hinj⟩, ?_⟩⟩
    intro a b
    cases a with
    | none =>
      cases b with
      | none => simp [f]
      | some j => simp [f, hmem j]
    | some i =>
      cases b with
      | none => simp [f, (hmem i).symm]
      | some j =>
        simp only [f, starGraph_adj, ne_eq, reduceCtorEq, or_self, and_false, iff_false]
        intro hij
        exact hG.cliqueFree_three {x, (e i).val, (e j).val}
          (is3Clique_triple_iff.mpr ⟨hmem i, hmem j, hij⟩)

private lemma dist_getVert_le_sub (hG : G.Connected) {u v : V} (p : G.Walk u v) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ p.length) :
    G.dist (p.getVert a) (p.getVert b) ≤ b - a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    simp
  | succ b ih =>
    by_cases hba : a = b + 1
    · subst hba
      simp
    · have hab' : a ≤ b := by omega
      have hadj : G.Adj (p.getVert b) (p.getVert (b + 1)) :=
        p.adj_getVert_succ (by omega)
      have h1 := ih hab' (by omega)
      have h2 : G.dist (p.getVert b) (p.getVert (b + 1)) = 1 :=
        dist_eq_one_iff_adj.mpr hadj
      have htri : G.dist (p.getVert a) (p.getVert (b + 1)) ≤
          G.dist (p.getVert a) (p.getVert b) + G.dist (p.getVert b) (p.getVert (b + 1)) :=
        hG.dist_triangle
      omega

private lemma dist_getVert_eq_sub_of_length_eq_dist (hG : G.Connected) {u v : V} (p : G.Walk u v)
    (hlen : p.length = G.dist u v) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    G.dist (p.getVert a) (p.getVert b) = b - a := by
  have h1 : G.dist u (p.getVert a) ≤ a := by
    simpa using dist_getVert_le_sub hG p (Nat.zero_le a) (hab.trans hb)
  have h2 : G.dist (p.getVert a) (p.getVert b) ≤ b - a := dist_getVert_le_sub hG p hab hb
  have h3 : G.dist (p.getVert b) v ≤ p.length - b := by
    simpa [Walk.getVert_length] using dist_getVert_le_sub hG p hb le_rfl
  have htri₁ : G.dist u v ≤ G.dist u (p.getVert b) + G.dist (p.getVert b) v := hG.dist_triangle
  have htri₂ : G.dist u (p.getVert b) ≤ G.dist u (p.getVert a) +
      G.dist (p.getVert a) (p.getVert b) := hG.dist_triangle
  omega

/-- In a tree `T`, any pair of vertices `u, v` at distance at least `k` yields an induced embedding
of `pathGraph (k + 1)` into `T`. -/
theorem IsTree.exists_embedding_pathGraph_of_le_dist (hT : T.IsTree) {u v : V} {k : ℕ}
    (hk : k ≤ T.dist u v) :
    Nonempty (pathGraph (k + 1) ↪g T) := by
  let p : T.Walk u v := hT.uniquePath u v
  have hlen : p.length = T.dist u v := hT.uniquePath_length_eq_dist u v
  let f : Fin (k + 1) → V := fun i ↦ p.getVert i.val
  have hdist_f : ∀ i j : Fin (k + 1), i.val ≤ j.val → T.dist (f i) (f j) = j.val - i.val := by
    intro i j hij
    exact dist_getVert_eq_sub_of_length_eq_dist hT.connected p hlen hij (by omega)
  have hinj : Function.Injective f := by
    intro i j hij
    rcases le_total i.val j.val with hle | hle
    · have hd := hdist_f i j hle
      rw [hij, dist_self] at hd
      exact Fin.ext (by omega)
    · have hd := hdist_f j i hle
      rw [hij, dist_self] at hd
      exact Fin.ext (by omega)
  refine ⟨⟨⟨f, hinj⟩, ?_⟩⟩
  intro i j
  dsimp only [Function.Embedding.coeFn_mk]
  rw [← dist_eq_one_iff_adj, pathGraph_adj]
  rcases le_total i.val j.val with hle | hle
  · rw [hdist_f i j hle]
    omega
  · rw [dist_comm, hdist_f j i hle]
    omega

/-- **Star-or-Path Dichotomy (two-parameter form)**: any finite tree with strictly more than
`D ^ L` vertices (`2 ≤ D`) contains either an induced star `starGraph (none : Option (Fin D))` or
an induced path `pathGraph (L + 1)`. -/
theorem IsTree.exists_embedding_starGraph_or_pathGraph_of_pow_lt [Fintype V] (hT : T.IsTree)
    {D L : ℕ} (hD : 2 ≤ D) (hcard : D ^ L < Fintype.card V) :
    Nonempty (starGraph (none : Option (Fin D)) ↪g T) ∨
      Nonempty (pathGraph (L + 1) ↪g T) := by
  by_cases hdeg : ∃ v : V, D ≤ (T.neighborSet v).ncard
  · obtain ⟨v, hv⟩ := hdeg
    exact Or.inl (hT.isAcyclic.exists_embedding_starGraph_of_le_ncard_neighborSet hv)
  · push Not at hdeg
    have hdist : ∃ u v : V, L < T.dist u v := by
      by_contra hno
      push Not at hno
      have hle := hT.card_le_pow_of_degree_lt_of_dist_le hD hdeg hno
      omega
    obtain ⟨u, v, huv⟩ := hdist
    exact Or.inr (hT.exists_embedding_pathGraph_of_le_dist (Nat.le_of_lt huv))

/-- **Star-or-Path Dichotomy**: any finite tree with strictly more than `m ^ m` vertices (`2 ≤ m`)
contains either an induced star of `m + 1` vertices or an induced path of `m + 1` vertices. -/
theorem IsTree.exists_embedding_starGraph_or_pathGraph [Fintype V] (hT : T.IsTree) {m : ℕ}
    (hm : 2 ≤ m) (hcard : m ^ m < Fintype.card V) :
    Nonempty (starGraph (none : Option (Fin m)) ↪g T) ∨
      Nonempty (pathGraph (m + 1) ↪g T) :=
  hT.exists_embedding_starGraph_or_pathGraph_of_pow_lt hm hcard

/-- Every finite tree achieves a maximum degree `Δ` and diameter `diam` such that every star up to
`Δ` leaves and every path up to length `diam` embeds as an induced subgraph, and
`Fintype.card V ≤ ∑ k ∈ Finset.range (diam + 1), Δ ^ k`. -/
theorem IsTree.exists_maxDegree_and_diam_embeddings [Fintype V] (hT : T.IsTree) :
    ∃ Δ diam : ℕ,
      (∀ v : V, (T.neighborSet v).ncard ≤ Δ) ∧
      (∀ u v : V, T.dist u v ≤ diam) ∧
      (∀ k ≤ Δ, Nonempty (starGraph (none : Option (Fin k)) ↪g T)) ∧
      (∀ l ≤ diam, Nonempty (pathGraph (l + 1) ↪g T)) ∧
      Fintype.card V ≤ ∑ k ∈ Finset.range (diam + 1), Δ ^ k := by
  classical
  have huniv : (Finset.univ : Finset V).Nonempty :=
    Finset.univ_nonempty_iff.mpr hT.connected.nonempty
  obtain ⟨x, -, hx_max⟩ := Finset.exists_max_image Finset.univ (fun v ↦ (T.neighborSet v).ncard)
    huniv
  have hprod : (Finset.univ ×ˢ Finset.univ : Finset (V × V)).Nonempty := huniv.product huniv
  obtain ⟨⟨u, v⟩, -, huv_max⟩ := Finset.exists_max_image (Finset.univ ×ˢ Finset.univ)
    (fun p : V × V ↦ T.dist p.1 p.2) hprod
  refine ⟨(T.neighborSet x).ncard, T.dist u v, fun w ↦ hx_max w (Finset.mem_univ w),
    fun a b ↦ huv_max (a, b) (Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩),
    fun k hk ↦ hT.isAcyclic.exists_embedding_starGraph_of_le_ncard_neighborSet hk,
    fun l hl ↦ hT.exists_embedding_pathGraph_of_le_dist hl, ?_⟩
  exact hT.card_le_sum_pow_of_degree_le_of_dist_le (fun w ↦ hx_max w (Finset.mem_univ w))
    (fun a b ↦ huv_max (a, b) (Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩))

end StarOrPath

/-! ### Monotone Subtree Growth and Minimal Connecting Subtrees -/

section SubtreeGrowthAndConnecting

variable {V : Type*} {T : SimpleGraph V}

private lemma Walk.exists_boundary_adj_of_mem_of_notMem {S : Set V} {a b : V} (p : T.Walk a b)
    (ha : a ∈ S) (hb : b ∉ S) :
    ∃ x ∈ S, ∃ w ∉ S, T.Adj x w := by
  induction p with
  | nil => exact (hb ha).elim
  | cons hadj q ih =>
    rename_i u w _
    by_cases hw : w ∈ S
    · exact ih hw hb
    · exact ⟨u, ha, w, hw, hadj⟩

/-- Any proper induced subtree `S ≠ Set.univ` of a tree `T` can be enlarged by a single vertex
outside `S` while remaining an induced subtree. -/
theorem IsTree.exists_insert_isTree_of_ne_univ (hT : T.IsTree) {S : Set V}
    (hS : (T.induce S).IsTree) (hne : S ≠ Set.univ) :
    ∃ w ∉ S, (T.induce (insert w S)).IsTree := by
  obtain ⟨⟨u, hu⟩⟩ := hS.connected.nonempty
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ S := by
    by_contra h
    push Not at h
    exact hne (Set.eq_univ_iff_forall.mpr h)
  obtain ⟨x, hx, w, hw, hxw⟩ :=
    (hT.uniquePath u v).exists_boundary_adj_of_mem_of_notMem hu hv
  refine ⟨w, hw, ?_, hT.isAcyclic_induce _⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨x, Set.mem_insert_of_mem w hx⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hz with rfl | hzS
  · exact Adj.reachable hxw
  · let f : T.induce S →g T.induce (insert w S) :=
      ⟨fun y ↦ ⟨y.val, Set.mem_insert_of_mem w y.property⟩, fun h ↦ h⟩
    exact (hS.connected ⟨x, hx⟩ ⟨z, hzS⟩).map f

/-- **Monotone Subtree Growth Chain**: every induced subtree `S₀` of a finite tree `T` extends
to `Set.univ` by adding one vertex at a time while maintaining an induced subtree at every step. -/
theorem IsTree.exists_monotone_subtree_chain [Fintype V] (hT : T.IsTree) {S₀ : Set V}
    (hS₀ : (T.induce S₀).IsTree) :
    ∃ S : ℕ → Set V,
      S 0 = S₀ ∧
      S (Fintype.card V - S₀.ncard) = Set.univ ∧
      (∀ k ≤ Fintype.card V - S₀.ncard, (T.induce (S k)).IsTree) ∧
      (∀ k < Fintype.card V - S₀.ncard, S k ⊆ S (k + 1) ∧ (S (k + 1)).ncard = (S k).ncard + 1) := by
  suffices h : ∀ m : ℕ, ∀ S₀ : Set V, (T.induce S₀).IsTree → Fintype.card V - S₀.ncard = m →
      ∃ S : ℕ → Set V,
        S 0 = S₀ ∧
        S m = Set.univ ∧
        (∀ k ≤ m, (T.induce (S k)).IsTree) ∧
        (∀ k < m, S k ⊆ S (k + 1) ∧ (S (k + 1)).ncard = (S k).ncard + 1) from
    h (Fintype.card V - S₀.ncard) S₀ hS₀ rfl
  intro m
  induction m with
  | zero =>
    intro S₀ hS₀ hm
    have hle : S₀.ncard ≤ Fintype.card V := by
      simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ S₀) (Set.toFinite _)
    have heq : S₀ = Set.univ := by
      refine Set.eq_of_subset_of_ncard_le (Set.subset_univ S₀) ?_ (Set.toFinite _)
      rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      omega
    refine ⟨fun _ ↦ Set.univ, heq.symm, rfl, fun _ _ ↦ heq ▸ hS₀,
      fun _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩
  | succ m ih =>
    intro S₀ hS₀ hm
    have hne : S₀ ≠ Set.univ := by
      rintro rfl
      rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hm
      omega
    obtain ⟨w, hw, hS₁⟩ := hT.exists_insert_isTree_of_ne_univ hS₀ hne
    have hcard₁ : (insert w S₀).ncard = S₀.ncard + 1 :=
      Set.ncard_insert_of_notMem hw (Set.toFinite _)
    obtain ⟨S', hS'0, hS'm, hS'tree, hS'step⟩ := ih (insert w S₀) hS₁ (by omega)
    let S : ℕ → Set V := fun k ↦ match k with
      | 0 => S₀
      | k + 1 => S' k
    refine ⟨S, rfl, hS'm, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · cases k with
      | zero => exact hS₀
      | succ k => exact hS'tree k (Nat.le_of_succ_le_succ hk)
    · cases k with
      | zero =>
        simp only [S, hS'0]
        exact ⟨Set.subset_insert w S₀, hcard₁⟩
      | succ k => exact hS'step k (Nat.lt_of_succ_lt_succ hk)

/-- **Minimal Connecting Subtree of Two Disjoint Subtrees**: for any two disjoint induced subtrees
`S₁` and `S₂` of a finite tree `T`, there exist closest vertices `u₁ ∈ S₁`, `u₂ ∈ S₂` and an
induced subtree `U` containing `S₁ ∪ S₂` of exact size `S₁.ncard + S₂.ncard + T.dist u₁ u₂ - 1`. -/
theorem IsTree.exists_min_dist_connecting_subtree [Finite V] (hT : T.IsTree) {S₁ S₂ : Set V}
    (h₁ : (T.induce S₁).IsTree) (h₂ : (T.induce S₂).IsTree) (hdisj : Disjoint S₁ S₂) :
    ∃ (u₁ u₂ : V) (U : Set V),
      u₁ ∈ S₁ ∧ u₂ ∈ S₂ ∧
      (∀ a ∈ S₁, ∀ b ∈ S₂, T.dist u₁ u₂ ≤ T.dist a b) ∧
      S₁ ⊆ U ∧ S₂ ⊆ U ∧
      (T.induce U).IsTree ∧
      U.ncard = S₁.ncard + S₂.ncard + T.dist u₁ u₂ - 1 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨⟨a₀, ha₀⟩⟩ := h₁.connected.nonempty
  obtain ⟨⟨b₀, hb₀⟩⟩ := h₂.connected.nonempty
  let P : Finset (V × V) := S₁.toFinset ×ˢ S₂.toFinset
  have hP : P.Nonempty := ⟨(a₀, b₀), Finset.mem_product.mpr ⟨Set.mem_toFinset.mpr ha₀,
    Set.mem_toFinset.mpr hb₀⟩⟩
  obtain ⟨⟨u₁, u₂⟩, hu_mem, hu_min⟩ := Finset.exists_min_image P (fun p ↦ T.dist p.1 p.2) hP
  have hu₁ : u₁ ∈ S₁ := Set.mem_toFinset.mp (Finset.mem_product.mp hu_mem).1
  have hu₂ : u₂ ∈ S₂ := Set.mem_toFinset.mp (Finset.mem_product.mp hu_mem).2
  have hmin : ∀ a ∈ S₁, ∀ b ∈ S₂, T.dist u₁ u₂ ≤ T.dist a b := fun a ha b hb ↦
    hu_min (a, b) (Finset.mem_product.mpr ⟨Set.mem_toFinset.mpr ha, Set.mem_toFinset.mpr hb⟩)
  have hne : u₁ ≠ u₂ := fun h ↦ Set.disjoint_left.mp hdisj hu₁ (h ▸ hu₂)
  have hdist_pos : 1 ≤ T.dist u₁ u₂ := hT.connected.pos_dist_of_ne hne
  let W : Set V := (hT.pathSubgraph u₁ u₂).verts
  let U : Set V := S₁ ∪ S₂ ∪ W
  have hU_tree : (T.induce U).IsTree := by
    refine ⟨?_, hT.isAcyclic_induce U⟩
    rw [connected_iff_exists_forall_reachable]
    have hu₁U : u₁ ∈ U := Or.inl (Or.inl hu₁)
    have hreachW : ∀ w (hw : w ∈ W), (T.induce U).Reachable ⟨u₁, hu₁U⟩ ⟨w, Or.inr hw⟩ := by
      intro w hw
      let fW : (hT.pathSubgraph u₁ u₂).coe →g T.induce U :=
        ⟨fun z ↦ ⟨z.val, Or.inr z.property⟩, fun h ↦ (hT.pathSubgraph u₁ u₂).hom.map_rel h⟩
      exact ((hT.isSubtree_pathSubgraph u₁ u₂).connected
        ⟨u₁, hT.left_mem_verts_pathSubgraph u₁ u₂⟩ ⟨w, hw⟩).map fW
    refine ⟨⟨u₁, hu₁U⟩, fun ⟨z, hz⟩ ↦ ?_⟩
    rcases hz with (hz₁ | hz₂) | hzW
    · let f₁ : T.induce S₁ →g T.induce U :=
        ⟨fun y ↦ ⟨y.val, Or.inl (Or.inl y.property)⟩, fun h ↦ h⟩
      exact (h₁.connected ⟨u₁, hu₁⟩ ⟨z, hz₁⟩).map f₁
    · let f₂ : T.induce S₂ →g T.induce U :=
        ⟨fun y ↦ ⟨y.val, Or.inl (Or.inr y.property)⟩, fun h ↦ h⟩
      exact (hreachW u₂ (hT.right_mem_verts_pathSubgraph u₁ u₂)).trans
        ((h₂.connected ⟨u₂, hu₂⟩ ⟨z, hz₂⟩).map f₂)
    · exact hreachW z hzW
  have hW_S₁ : ∀ w ∈ W, w ∈ S₁ → w = u₁ := by
    intro w hw hwS₁
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support
      ((hT.mem_verts_pathSubgraph_iff).mp hw)
    have hle := hmin w hwS₁ u₂ hu₂
    have h0 : T.dist u₁ w = 0 := by omega
    exact (hT.connected.dist_eq_zero_iff.mp h0).symm
  have hW_S₂ : ∀ w ∈ W, w ∈ S₂ → w = u₂ := by
    intro w hw hwS₂
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support
      ((hT.mem_verts_pathSubgraph_iff).mp hw)
    have hle := hmin u₁ hu₁ w hwS₂
    have h0 : T.dist w u₂ = 0 := by omega
    exact hT.connected.dist_eq_zero_iff.mp h0
  let I : Set V := W \ {u₁, u₂}
  have hU_eq : U = (S₁ ∪ S₂) ∪ I := by
    ext z
    simp only [U, I, Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · by_cases h1 : z = u₁
        · exact Or.inl (Or.inl (h1 ▸ hu₁))
        · by_cases h2 : z = u₂
          · exact Or.inl (Or.inr (h2 ▸ hu₂))
          · exact Or.inr ⟨h, not_or.mpr ⟨h1, h2⟩⟩
    · rintro ((h | h) | ⟨h, -⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  have hdisj_I : Disjoint (S₁ ∪ S₂) I := by
    rw [Set.disjoint_left]
    rintro z (hz₁ | hz₂) ⟨hzW, hznot⟩
    · exact hznot (Or.inl (hW_S₁ z hzW hz₁))
    · exact hznot (Or.inr (hW_S₂ z hzW hz₂))
  have hW_card : W.ncard = T.dist u₁ u₂ + 1 := by
    have hW_eq : W = ((hT.uniquePath u₁ u₂).support.toFinset : Set V) := by
      ext z
      simp [W]
    rw [hW_eq, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup (hT.uniquePath_isPath u₁ u₂).support_nodup,
      Walk.length_support, hT.uniquePath_length_eq_dist]
  have hpair_sub : ({u₁, u₂} : Set V) ⊆ W := by
    intro z hz
    rcases hz with hz | hz
    · rw [hz]
      exact hT.left_mem_verts_pathSubgraph u₁ u₂
    · rw [hz]
      exact hT.right_mem_verts_pathSubgraph u₁ u₂
  have hI_card : I.ncard = T.dist u₁ u₂ - 1 := by
    have hpair_card : ({u₁, u₂} : Set V).ncard = 2 := Set.ncard_pair hne
    have hdiff := Set.ncard_sdiff_add_ncard_of_subset hpair_sub (Set.toFinite W)
    change I.ncard + ({u₁, u₂} : Set V).ncard = W.ncard at hdiff
    omega
  have hU_card : U.ncard = S₁.ncard + S₂.ncard + T.dist u₁ u₂ - 1 := by
    rw [hU_eq, Set.ncard_union_eq hdisj_I (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hI_card]
    omega
  exact ⟨u₁, u₂, U, hu₁, hu₂, hmin, fun _ h ↦ Or.inl (Or.inl h), fun _ h ↦ Or.inl (Or.inr h),
    hU_tree, hU_card⟩

end SubtreeGrowthAndConnecting

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete centroid witness: in `pathGraph 3`, vertex `1` is a centroid with every attached
bridge branch of cardinality `1 ≤ Fintype.card (Fin 3) / 2`. -/
theorem pathGraph_three_centroid_one :
    ∀ y : Fin 3, (pathGraph 3).Adj 1 y →
      ((pathGraph 3).bridgeReachSet y 1).ncard ≤ Fintype.card (Fin 3) / 2 := by
  have hcut21 : (pathGraph 3).IsBridgeCut ({2} : Set (Fin 3)) 2 1 := by
    refine ⟨by decide, rfl, by decide, fun u v huv hu hv ↦ ?_⟩
    simp only [Set.mem_singleton_iff] at hu hv
    subst hu
    fin_cases v
    · exfalso; revert huv; decide
    · exact ⟨rfl, rfl⟩
    · exact (hv rfl).elim
  have hreach21 : (pathGraph 3).bridgeReachSet 2 1 = ({2} : Set (Fin 3)) :=
    hcut21.bridgeReachSet_eq (connected_pathGraph_add_one 2)
  intro y hy
  fin_cases y
  · change ((pathGraph 3).bridgeReachSet 0 1).ncard ≤ Fintype.card (Fin 3) / 2
    rw [pathGraph_three_bridgeReachSet_zero_one]
    simp
  · exfalso; revert hy; decide
  · change ((pathGraph 3).bridgeReachSet 2 1).ncard ≤ Fintype.card (Fin 3) / 2
    rw [hreach21]
    simp

/-- Sharpness counterexample for `2 ≤ d` in `IsTree.exists_edge_split_ge_div`: on `pathGraph 2`,
the bound `d = 1` satisfies `d < Fintype.card (Fin 2)` and
`∀ v, ((pathGraph 2).neighborSet v).ncard ≤ 1`, yet no edge splits `pathGraph 2` into two sides
each of size at least `Fintype.card (Fin 2) / 1 = 2`. -/
theorem not_exists_edge_split_pathGraph_two_one :
    (1 : ℕ) < Fintype.card (Fin 2) ∧
      (∀ v : Fin 2, ((pathGraph 2).neighborSet v).ncard ≤ 1) ∧
      ¬ ∃ u v : Fin 2, (pathGraph 2).Adj u v ∧
        Fintype.card (Fin 2) / 1 ≤ ((pathGraph 2).bridgeReachSet u v).ncard ∧
        Fintype.card (Fin 2) / 1 ≤ ((pathGraph 2).bridgeReachSet v u).ncard := by
  refine ⟨by decide, fun v ↦ ?_, ?_⟩
  · fin_cases v
    · change ((pathGraph 2).neighborSet 0).ncard ≤ 1
      have hset : (pathGraph 2).neighborSet 0 = ({1} : Set (Fin 2)) := by
        ext x; fin_cases x <;> decide
      rw [hset]
      simp
    · change ((pathGraph 2).neighborSet 1).ncard ≤ 1
      have hset : (pathGraph 2).neighborSet 1 = ({0} : Set (Fin 2)) := by
        ext x; fin_cases x <;> decide
      rw [hset]
      simp
  · rintro ⟨u, v, huv, h1, h2⟩
    have htree : (pathGraph 2).IsTree := isTree_pathGraph.mpr (by decide)
    have hsum := htree.ncard_bridgeReachSet_add_swap huv
    simp only [Fintype.card_fin, Nat.div_one] at h1 h2 hsum
    omega

end Witnesses

end SimpleGraph
