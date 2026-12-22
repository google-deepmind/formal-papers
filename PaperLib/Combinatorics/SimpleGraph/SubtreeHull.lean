module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Subtrees, Path Subgraphs, and Subtree Hulls in Trees

This module develops the theory of subtrees, unique path subgraphs, and subtree hulls in an
arbitrary simple graph `G : SimpleGraph V` (especially when `G` is acyclic or a tree):

1. **Subtrees (`SimpleGraph.Subgraph.IsSubtree`)**: a subgraph `H : G.Subgraph` is a subtree if its
   coerced graph `H.coe` is a tree. In an acyclic graph, subtrees are precisely connected subgraphs,
   and they are closed under unions sharing a common vertex (`Subgraph.isSubtree_biSup_of_mem`) and
   intersections containing a common nonempty subset (`Subgraph.isSubtree_sInf_of_forall_subset`).
2. **Path subgraphs in trees (`SimpleGraph.IsTree.pathSubgraph`)**: the subgraph
   `(hT.uniquePath u v).toSubgraph` induced by the unique simple path between `u` and `v` in a tree
   `T`, together with symmetry, subtree containment, sub-path monotonicity, triangle vertex
   inclusion, edge and length-2 path vertex sets, and compatibility with passing to a subtree.
3. **Subtree hulls (`SimpleGraph.IsSubtreeHullOf`, `SimpleGraph.subtreeHull`)**: the smallest
   subtree containing a subset `A ⊆ V`, realized as the infimum of all subtrees containing `A`,
   its constructive description as the union of paths `⨆ v ∈ A \ {u}, hT.pathSubgraph u v` for
   any nontrivial `A` and `u ∈ A`, and the finiteness equivalence
   `(T.subtreeHull A).verts.Finite ↔ A.Finite`.
4. **Concrete nontrivial witnesses**: on the bi-infinite integer line `SimpleGraph.hasse ℤ`, the
   subtree hull of `{0, 2}` has vertex set `{0, 1, 2}` (in particular containing `1`); negatively,
   the edgeless graph `⊥ : SimpleGraph (Fin 2)` has no subtree containing `Set.univ`.

## Main declarations

- `SimpleGraph.Subgraph.IsSubtree`, `SimpleGraph.Subgraph.isSubtree_def`,
  `SimpleGraph.Subgraph.isSubtree_iff`, `SimpleGraph.Subgraph.IsSubtree.isTree`,
  `SimpleGraph.Subgraph.IsSubtree.connected`, `SimpleGraph.Subgraph.IsSubtree.isAcyclic`,
  `SimpleGraph.Subgraph.IsSubtree.nonempty_verts`,
  `SimpleGraph.Subgraph.isSubtree_iff_connected_of_isAcyclic`,
  `SimpleGraph.Subgraph.isSubtree_singletonSubgraph`, `SimpleGraph.Subgraph.isSubtree_top_iff`,
  `SimpleGraph.Subgraph.isSubtree_biSup_of_mem`,
  `SimpleGraph.Subgraph.isSubtree_sInf_of_forall_subset`
- `SimpleGraph.IsTree.pathSubgraph`, `SimpleGraph.IsTree.pathSubgraph_def`,
  `SimpleGraph.IsTree.toSubgraph_eq_pathSubgraph`, `SimpleGraph.IsTree.pathSubgraph_self`,
  `SimpleGraph.IsTree.pathSubgraph_symm`, `SimpleGraph.IsTree.isSubtree_pathSubgraph`,
  `SimpleGraph.IsTree.mem_verts_pathSubgraph_iff`,
  `SimpleGraph.IsTree.left_mem_verts_pathSubgraph`,
  `SimpleGraph.IsTree.right_mem_verts_pathSubgraph`,
  `SimpleGraph.IsTree.finite_verts_pathSubgraph`,
  `SimpleGraph.IsTree.nonempty_verts_pathSubgraph`,
  `SimpleGraph.IsTree.pathSubgraph_le_of_isSubtree`,
  `SimpleGraph.IsTree.pathSubgraph_le_left_of_mem_verts`,
  `SimpleGraph.IsTree.pathSubgraph_le_right_of_mem_verts`,
  `SimpleGraph.IsTree.verts_pathSubgraph_subset_union`,
  `SimpleGraph.IsTree.verts_pathSubgraph_of_adj`,
  `SimpleGraph.IsTree.verts_pathSubgraph_of_adj_common_neighbor`,
  `SimpleGraph.IsTree.image_val_verts_pathSubgraph_coe`
- `SimpleGraph.IsSubtreeHullOf`, `SimpleGraph.isSubtreeHullOf_def`,
  `SimpleGraph.isSubtreeHullOf_iff`, `SimpleGraph.IsSubtreeHullOf.eq`,
  `SimpleGraph.subtreeHull`, `SimpleGraph.subtreeHull_def`,
  `SimpleGraph.subset_verts_subtreeHull`, `SimpleGraph.subtreeHull_le_of_isSubtree`,
  `SimpleGraph.subtreeHull_mono`, `SimpleGraph.IsTree.isSubtree_subtreeHull`,
  `SimpleGraph.IsTree.isSubtreeHullOf_subtreeHull`,
  `SimpleGraph.IsTree.isSubtreeHullOf_iff_eq_subtreeHull`,
  `SimpleGraph.subtreeHull_singleton`, `SimpleGraph.verts_subtreeHull_singleton`,
  `SimpleGraph.IsTree.subtreeHull_eq_biSup_diff_pathSubgraph`,
  `SimpleGraph.IsTree.verts_subtreeHull_eq_biUnion_diff`,
  `SimpleGraph.IsTree.finite_verts_subtreeHull_iff`
- `SimpleGraph.verts_subtreeHull_hasse_int_pair`,
  `SimpleGraph.isSubtreeHullOf_subtreeHull_hasse_int_pair`,
  `SimpleGraph.not_isSubtree_top_bot_fin_two`,
  `SimpleGraph.not_exists_isSubtree_univ_bot_fin_two`

## References

* Oleksiy Dovgoshey, Olga Rovenska, *Labeled Trees Generating Separable and Locally Finite
  Ultrametrics*, arXiv:2506.03853 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Subtrees -/

section Subtrees

variable {V : Type*} {G : SimpleGraph V}

/-- A subgraph `H` of `G` is a *subtree* if its induced simple graph `H.coe` is a tree. -/
def Subgraph.IsSubtree (H : G.Subgraph) : Prop :=
  H.coe.IsTree

/-- Definitional characterization of `Subgraph.IsSubtree`. -/
theorem Subgraph.isSubtree_def (H : G.Subgraph) : H.IsSubtree ↔ H.coe.IsTree := Iff.rfl

/-- A subgraph is a subtree iff it is connected and its coerced graph is acyclic. -/
@[simp, grind =]
theorem Subgraph.isSubtree_iff {H : G.Subgraph} :
    H.IsSubtree ↔ H.Connected ∧ H.coe.IsAcyclic := by
  rw [Subgraph.isSubtree_def, isTree_iff, Subgraph.connected_iff']

/-- Every subtree has a tree as its coerced graph. -/
theorem Subgraph.IsSubtree.isTree {H : G.Subgraph} (hH : H.IsSubtree) : H.coe.IsTree :=
  hH

/-- Every subtree is a connected subgraph. -/
theorem Subgraph.IsSubtree.connected {H : G.Subgraph} (hH : H.IsSubtree) : H.Connected :=
  (Subgraph.isSubtree_iff.mp hH).1

/-- Every subtree has an acyclic coerced graph. -/
theorem Subgraph.IsSubtree.isAcyclic {H : G.Subgraph} (hH : H.IsSubtree) : H.coe.IsAcyclic :=
  (Subgraph.isSubtree_iff.mp hH).2

/-- Every subtree has a nonempty vertex set. -/
theorem Subgraph.IsSubtree.nonempty_verts {H : G.Subgraph} (hH : H.IsSubtree) :
    H.verts.Nonempty :=
  hH.connected.nonempty

/-- In an acyclic graph, a subgraph is a subtree iff it is connected. -/
theorem Subgraph.isSubtree_iff_connected_of_isAcyclic (hG : G.IsAcyclic) (H : G.Subgraph) :
    H.IsSubtree ↔ H.Connected := by
  simp [hG.subgraph H]

/-- Every singleton subgraph of any simple graph is a subtree. -/
theorem Subgraph.isSubtree_singletonSubgraph (G : SimpleGraph V) (v : V) :
    (G.singletonSubgraph v).IsSubtree :=
  IsTree.coe_singletonSubgraph G v

/-- The top subgraph of `G` is a subtree iff `G` itself is a tree. -/
theorem Subgraph.isSubtree_top_iff : (⊤ : G.Subgraph).IsSubtree ↔ G.IsTree :=
  Subgraph.topIso.isTree_iff

/-- The union of a nonempty family of subtrees of an acyclic graph sharing a common vertex is a
subtree. -/
theorem Subgraph.isSubtree_biSup_of_mem {ι : Type*} (hG : G.IsAcyclic) {s : Set ι}
    (hs : s.Nonempty) {f : ι → G.Subgraph} (hf : ∀ i ∈ s, (f i).IsSubtree)
    {u : V} (hu : ∀ i ∈ s, u ∈ (f i).verts) :
    (⨆ i ∈ s, f i).IsSubtree := by
  rw [Subgraph.isSubtree_iff_connected_of_isAcyclic hG, Subgraph.connected_iff',
    connected_iff_exists_forall_reachable]
  obtain ⟨i₀, hi₀⟩ := hs
  have hu_mem : u ∈ (⨆ i ∈ s, f i).verts := by
    simp only [Subgraph.verts_iSup, Set.mem_iUnion]
    exact ⟨i₀, hi₀, hu i₀ hi₀⟩
  refine ⟨⟨u, hu_mem⟩, ?_⟩
  rintro ⟨w, hw⟩
  simp only [Subgraph.verts_iSup, Set.mem_iUnion] at hw
  obtain ⟨i, hi, hwi⟩ := hw
  have hreach : (f i).coe.Reachable ⟨u, hu i hi⟩ ⟨w, hwi⟩ :=
    (hf i hi).connected ⟨u, hu i hi⟩ ⟨w, hwi⟩
  exact hreach.map (Subgraph.inclusion (le_biSup f hi))

/-- The intersection of a nonempty family of subtrees of an acyclic graph all containing a common
nonempty vertex set `A` is a subtree. -/
theorem Subgraph.isSubtree_sInf_of_forall_subset (hG : G.IsAcyclic) {S : Set G.Subgraph}
    (hS : S.Nonempty) (hT : ∀ H ∈ S, H.IsSubtree) {A : Set V} (hA : A.Nonempty)
    (hsub : ∀ H ∈ S, A ⊆ H.verts) :
    (sInf S).IsSubtree := by
  rw [Subgraph.isSubtree_iff_connected_of_isAcyclic hG,
    Subgraph.connected_iff_forall_exists_walk_subgraph]
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha⟩ := hA
    refine ⟨a, ?_⟩
    rw [Subgraph.verts_sInf]
    exact Set.mem_iInter₂.mpr fun H hH ↦ hsub H hH ha
  · intro u v hu hv
    rw [Subgraph.verts_sInf] at hu hv
    obtain ⟨H₀, hH₀⟩ := hS
    have hu₀ : u ∈ H₀.verts := Set.mem_iInter₂.mp hu H₀ hH₀
    have hv₀ : v ∈ H₀.verts := Set.mem_iInter₂.mp hv H₀ hH₀
    let p : G.Walk u v :=
      ((hT H₀ hH₀).isTree.uniquePath ⟨u, hu₀⟩ ⟨v, hv₀⟩).map H₀.hom
    have hp : p.IsPath :=
      ((hT H₀ hH₀).isTree.uniquePath_isPath ⟨u, hu₀⟩ ⟨v, hv₀⟩).map
        H₀.hom_injective
    refine ⟨p, le_sInf fun H hH ↦ ?_⟩
    have huH : u ∈ H.verts := Set.mem_iInter₂.mp hu H hH
    have hvH : v ∈ H.verts := Set.mem_iInter₂.mp hv H hH
    let qH : H.coe.Walk ⟨u, huH⟩ ⟨v, hvH⟩ :=
      (hT H hH).isTree.uniquePath ⟨u, huH⟩ ⟨v, hvH⟩
    let q : G.Walk u v := qH.map H.hom
    have hq : q.IsPath :=
      ((hT H hH).isTree.uniquePath_isPath ⟨u, huH⟩ ⟨v, hvH⟩).map H.hom_injective
    have hpq : p = q := Subtype.mk.inj ((hG.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩)
    rw [hpq]
    change (qH.map H.hom).toSubgraph ≤ H
    rw [Walk.toSubgraph_map]
    exact Subgraph.coeSubgraph_le qH.toSubgraph

end Subtrees

/-! ### Path Subgraphs in Trees -/

section PathSubgraph

variable {V : Type*} {T : SimpleGraph V}

/-- The subgraph of a tree `T` formed by the unique simple path connecting `u` and `v`. -/
noncomputable def IsTree.pathSubgraph (hT : T.IsTree) (u v : V) : T.Subgraph :=
  (hT.uniquePath u v).toSubgraph

/-- Definitional unfolding of `IsTree.pathSubgraph`. -/
theorem IsTree.pathSubgraph_def (hT : T.IsTree) (u v : V) :
    hT.pathSubgraph u v = (hT.uniquePath u v).toSubgraph := rfl

/-- The subgraph of any simple path between `u` and `v` in a tree coincides with
`hT.pathSubgraph u v`. -/
theorem IsTree.toSubgraph_eq_pathSubgraph (hT : T.IsTree) {u v : V} {p : T.Walk u v}
    (hp : p.IsPath) : p.toSubgraph = hT.pathSubgraph u v := by
  rw [IsTree.pathSubgraph_def, hT.uniquePath_eq_of_isPath hp]

/-- The path subgraph from a vertex `u` to itself is the singleton subgraph at `u`. -/
@[simp]
theorem IsTree.pathSubgraph_self (hT : T.IsTree) (u : V) :
    hT.pathSubgraph u u = T.singletonSubgraph u := by
  simp [IsTree.pathSubgraph_def]

/-- Path subgraphs in a tree are symmetric in their endpoints. -/
theorem IsTree.pathSubgraph_symm (hT : T.IsTree) (u v : V) :
    hT.pathSubgraph u v = hT.pathSubgraph v u := by
  rw [IsTree.pathSubgraph_def, IsTree.pathSubgraph_def, ← hT.uniquePath_reverse u v,
    Walk.toSubgraph_reverse]

/-- Every path subgraph in a tree is a subtree. -/
theorem IsTree.isSubtree_pathSubgraph (hT : T.IsTree) (u v : V) :
    (hT.pathSubgraph u v).IsSubtree :=
  (Subgraph.isSubtree_iff_connected_of_isAcyclic hT.isAcyclic _).mpr
    (hT.uniquePath u v).toSubgraph_connected

/-- A vertex lies in `hT.pathSubgraph u v` iff it lies on the support of `hT.uniquePath u v`. -/
@[simp, grind =]
theorem IsTree.mem_verts_pathSubgraph_iff (hT : T.IsTree) {u v w : V} :
    w ∈ (hT.pathSubgraph u v).verts ↔ w ∈ (hT.uniquePath u v).support :=
  (hT.uniquePath u v).mem_verts_toSubgraph

/-- The left endpoint `u` belongs to `hT.pathSubgraph u v`. -/
theorem IsTree.left_mem_verts_pathSubgraph (hT : T.IsTree) (u v : V) :
    u ∈ (hT.pathSubgraph u v).verts :=
  (hT.uniquePath u v).start_mem_verts_toSubgraph

/-- The right endpoint `v` belongs to `hT.pathSubgraph u v`. -/
theorem IsTree.right_mem_verts_pathSubgraph (hT : T.IsTree) (u v : V) :
    v ∈ (hT.pathSubgraph u v).verts :=
  (hT.uniquePath u v).end_mem_verts_toSubgraph

/-- Every path subgraph in a tree has finitely many vertices. -/
theorem IsTree.finite_verts_pathSubgraph (hT : T.IsTree) (u v : V) :
    (hT.pathSubgraph u v).verts.Finite := by
  rw [IsTree.pathSubgraph_def, Walk.verts_toSubgraph]
  exact List.finite_toSet _

/-- Every path subgraph in a tree has a nonempty vertex set. -/
theorem IsTree.nonempty_verts_pathSubgraph (hT : T.IsTree) (u v : V) :
    (hT.pathSubgraph u v).verts.Nonempty :=
  ⟨u, hT.left_mem_verts_pathSubgraph u v⟩

/-- Any subtree containing both `u` and `v` contains the entire path subgraph
`hT.pathSubgraph u v`. -/
theorem IsTree.pathSubgraph_le_of_isSubtree (hT : T.IsTree) {H : T.Subgraph} (hH : H.IsSubtree)
    {u v : V} (hu : u ∈ H.verts) (hv : v ∈ H.verts) :
    hT.pathSubgraph u v ≤ H := by
  let q : H.coe.Walk ⟨u, hu⟩ ⟨v, hv⟩ := hH.isTree.uniquePath ⟨u, hu⟩ ⟨v, hv⟩
  let p : T.Walk u v := q.map H.hom
  have hp : p.IsPath :=
    (hH.isTree.uniquePath_isPath ⟨u, hu⟩ ⟨v, hv⟩).map H.hom_injective
  rw [← hT.toSubgraph_eq_pathSubgraph hp]
  change (q.map H.hom).toSubgraph ≤ H
  rw [Walk.toSubgraph_map]
  exact Subgraph.coeSubgraph_le q.toSubgraph

/-- If `w` lies on `hT.pathSubgraph u v`, then `hT.pathSubgraph u w` is a subgraph of
`hT.pathSubgraph u v`. -/
theorem IsTree.pathSubgraph_le_left_of_mem_verts (hT : T.IsTree) {u v w : V}
    (hw : w ∈ (hT.pathSubgraph u v).verts) :
    hT.pathSubgraph u w ≤ hT.pathSubgraph u v :=
  hT.pathSubgraph_le_of_isSubtree (hT.isSubtree_pathSubgraph u v)
    (hT.left_mem_verts_pathSubgraph u v) hw

/-- If `w` lies on `hT.pathSubgraph u v`, then `hT.pathSubgraph w v` is a subgraph of
`hT.pathSubgraph u v`. -/
theorem IsTree.pathSubgraph_le_right_of_mem_verts (hT : T.IsTree) {u v w : V}
    (hw : w ∈ (hT.pathSubgraph u v).verts) :
    hT.pathSubgraph w v ≤ hT.pathSubgraph u v :=
  hT.pathSubgraph_le_of_isSubtree (hT.isSubtree_pathSubgraph u v) hw
    (hT.right_mem_verts_pathSubgraph u v)

/-- The vertices of `hT.pathSubgraph u w` are contained in the union of the vertices of
`hT.pathSubgraph u v` and `hT.pathSubgraph v w`. -/
theorem IsTree.verts_pathSubgraph_subset_union (hT : T.IsTree) (u v w : V) :
    (hT.pathSubgraph u w).verts ⊆
      (hT.pathSubgraph u v).verts ∪ (hT.pathSubgraph v w).verts := by
  have hsup : (hT.pathSubgraph u v ⊔ hT.pathSubgraph v w).IsSubtree := by
    rw [Subgraph.isSubtree_iff_connected_of_isAcyclic hT.isAcyclic]
    exact Subgraph.connected_sup (hT.isSubtree_pathSubgraph u v).connected.preconnected
      (hT.isSubtree_pathSubgraph v w).connected.preconnected
      ⟨v, hT.right_mem_verts_pathSubgraph u v, hT.left_mem_verts_pathSubgraph v w⟩
  have hle : hT.pathSubgraph u w ≤ hT.pathSubgraph u v ⊔ hT.pathSubgraph v w :=
    hT.pathSubgraph_le_of_isSubtree hsup
      (Or.inl (hT.left_mem_verts_pathSubgraph u v))
      (Or.inr (hT.right_mem_verts_pathSubgraph v w))
  exact hle.1

/-- For adjacent vertices `u` and `v` in a tree, the vertex set of `hT.pathSubgraph u v` is
`{u, v}`. -/
theorem IsTree.verts_pathSubgraph_of_adj (hT : T.IsTree) {u v : V} (huv : T.Adj u v) :
    (hT.pathSubgraph u v).verts = {u, v} := by
  have hp : huv.toWalk.IsPath := Walk.IsPath.of_adj huv
  rw [← hT.toSubgraph_eq_pathSubgraph hp, Adj.toSubgraph_toWalk, subgraphOfAdj_verts]

/-- For distinct vertices `u` and `v` sharing a common neighbor `v₀` in a tree, the vertex set of
`hT.pathSubgraph u v` is `{u, v₀, v}`. -/
theorem IsTree.verts_pathSubgraph_of_adj_common_neighbor (hT : T.IsTree) {v₀ u v : V}
    (hu : T.Adj v₀ u) (hv : T.Adj v₀ v) (hne : u ≠ v) :
    (hT.pathSubgraph u v).verts = {u, v₀, v} := by
  let p : T.Walk u v := Walk.cons hu.symm (Walk.cons hv Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hu.ne.symm, hv.ne, hne]
  rw [← hT.toSubgraph_eq_pathSubgraph hp, Walk.verts_toSubgraph]
  ext x
  simp [p]

/-- The vertex set of the path subgraph between `u` and `v` computed inside a subtree `H` maps via
`Subtype.val` onto the vertex set of `hT.pathSubgraph u.1 v.1` in `T`. -/
theorem IsTree.image_val_verts_pathSubgraph_coe (hT : T.IsTree) {H : T.Subgraph}
    (hH : H.IsSubtree) (u v : H.verts) :
    Subtype.val '' (hH.isTree.pathSubgraph u v).verts = (hT.pathSubgraph u.val v.val).verts := by
  let q : H.coe.Walk u v := hH.isTree.uniquePath u v
  let p : T.Walk u.val v.val := q.map H.hom
  have hp : p.IsPath := (hH.isTree.uniquePath_isPath u v).map H.hom_injective
  have heq : (hH.isTree.pathSubgraph u v).map H.hom = hT.pathSubgraph u.val v.val := by
    rw [IsTree.pathSubgraph_def hH.isTree, ← Walk.toSubgraph_map]
    exact hT.toSubgraph_eq_pathSubgraph hp
  rw [← heq, Subgraph.map_verts]
  rfl

end PathSubgraph

/-! ### Subtree Hulls -/

section SubtreeHull

variable {V : Type*} {T : SimpleGraph V}

/-- A subgraph `H` of `T` is a *subtree hull* of `A ⊆ V` if `H` is a subtree containing `A` and is
contained in every subtree of `T` containing `A`. -/
def IsSubtreeHullOf (T : SimpleGraph V) (A : Set V) (H : T.Subgraph) : Prop :=
  H.IsSubtree ∧ A ⊆ H.verts ∧
    ∀ H' : T.Subgraph, H'.IsSubtree → A ⊆ H'.verts → H ≤ H'

/-- Definitional characterization of `IsSubtreeHullOf`. -/
theorem isSubtreeHullOf_def (T : SimpleGraph V) (A : Set V) (H : T.Subgraph) :
    T.IsSubtreeHullOf A H ↔
      H.IsSubtree ∧ A ⊆ H.verts ∧
        ∀ H' : T.Subgraph, H'.IsSubtree → A ⊆ H'.verts → H ≤ H' :=
  Iff.rfl

/-- `H` is a subtree hull of `A` iff `H` is the least element of the set of all subtrees of `T`
containing `A`. -/
theorem isSubtreeHullOf_iff {A : Set V} {H : T.Subgraph} :
    T.IsSubtreeHullOf A H ↔ IsLeast {H' : T.Subgraph | H'.IsSubtree ∧ A ⊆ H'.verts} H := by
  constructor
  · rintro ⟨hH, hA, hmin⟩
    exact ⟨⟨hH, hA⟩, fun H' hH' ↦ hmin H' hH'.1 hH'.2⟩
  · rintro ⟨⟨hH, hA⟩, hmin⟩
    exact ⟨hH, hA, fun H' hH' hA' ↦ hmin ⟨hH', hA'⟩⟩

/-- Any two subtree hulls of the same vertex subset `A` are equal. -/
theorem IsSubtreeHullOf.eq {A : Set V} {H₁ H₂ : T.Subgraph}
    (h₁ : T.IsSubtreeHullOf A H₁) (h₂ : T.IsSubtreeHullOf A H₂) : H₁ = H₂ :=
  (isSubtreeHullOf_iff.mp h₁).unique (isSubtreeHullOf_iff.mp h₂)

/-- The canonical subtree hull of `A ⊆ V` in `T`, defined as the infimum of all subtrees of `T`
whose vertex set contains `A`. -/
noncomputable def subtreeHull (T : SimpleGraph V) (A : Set V) : T.Subgraph :=
  sInf {H : T.Subgraph | H.IsSubtree ∧ A ⊆ H.verts}

/-- Definitional unfolding of `SimpleGraph.subtreeHull`. -/
theorem subtreeHull_def (T : SimpleGraph V) (A : Set V) :
    T.subtreeHull A = sInf {H : T.Subgraph | H.IsSubtree ∧ A ⊆ H.verts} := rfl

/-- The vertex set of `T.subtreeHull A` always contains `A`. -/
theorem subset_verts_subtreeHull (T : SimpleGraph V) (A : Set V) :
    A ⊆ (T.subtreeHull A).verts := by
  rw [subtreeHull_def, Subgraph.verts_sInf]
  exact Set.subset_iInter₂ fun _ hH ↦ hH.2

/-- Any subtree of `T` containing `A` contains `T.subtreeHull A`. -/
theorem subtreeHull_le_of_isSubtree {A : Set V} {H : T.Subgraph} (hH : H.IsSubtree)
    (hA : A ⊆ H.verts) : T.subtreeHull A ≤ H :=
  sInf_le ⟨hH, hA⟩

/-- The subtree hull operation is monotone with respect to subset inclusion. -/
theorem subtreeHull_mono {A B : Set V} (hAB : A ⊆ B) :
    T.subtreeHull A ≤ T.subtreeHull B :=
  sInf_le_sInf fun _ ⟨hH, hB⟩ ↦ ⟨hH, hAB.trans hB⟩

/-- In a tree `T`, the subtree hull of any nonempty subset `A` is a subtree. -/
theorem IsTree.isSubtree_subtreeHull (hT : T.IsTree) {A : Set V} (hA : A.Nonempty) :
    (T.subtreeHull A).IsSubtree := by
  rw [subtreeHull_def]
  exact Subgraph.isSubtree_sInf_of_forall_subset hT.isAcyclic
    ⟨⊤, Subgraph.isSubtree_top_iff.mpr hT, Set.subset_univ A⟩
    (fun _ hH ↦ hH.1) hA (fun _ hH ↦ hH.2)

/-- In a tree `T`, `T.subtreeHull A` is the subtree hull of any nonempty subset `A`. -/
theorem IsTree.isSubtreeHullOf_subtreeHull (hT : T.IsTree) {A : Set V} (hA : A.Nonempty) :
    T.IsSubtreeHullOf A (T.subtreeHull A) :=
  ⟨hT.isSubtree_subtreeHull hA, T.subset_verts_subtreeHull A,
    fun _ hH hAH ↦ subtreeHull_le_of_isSubtree hH hAH⟩

/-- In a tree `T`, a subgraph `H` is the subtree hull of a nonempty subset `A` iff
`H = T.subtreeHull A`. -/
theorem IsTree.isSubtreeHullOf_iff_eq_subtreeHull (hT : T.IsTree) {A : Set V} (hA : A.Nonempty)
    {H : T.Subgraph} : T.IsSubtreeHullOf A H ↔ H = T.subtreeHull A :=
  ⟨fun h ↦ h.eq (hT.isSubtreeHullOf_subtreeHull hA),
    fun h ↦ h ▸ hT.isSubtreeHullOf_subtreeHull hA⟩

/-- The subtree hull of a singleton `{u}` in any simple graph `T` is the singleton subgraph at
`u`. -/
@[simp]
theorem subtreeHull_singleton (T : SimpleGraph V) (u : V) :
    T.subtreeHull {u} = T.singletonSubgraph u := by
  refine le_antisymm ?_ ?_
  · exact subtreeHull_le_of_isSubtree (Subgraph.isSubtree_singletonSubgraph T u) (by simp)
  · exact (T.singletonSubgraph_le_iff u _).mpr
      (T.subset_verts_subtreeHull {u} (Set.mem_singleton u))

/-- The vertex set of the subtree hull of `{u}` is `{u}`. -/
theorem verts_subtreeHull_singleton (T : SimpleGraph V) (u : V) :
    (T.subtreeHull {u}).verts = {u} := by
  simp

/-- Constructive description of the subtree hull: for a nontrivial subset `A` of a tree `T` and any
basepoint `u ∈ A`, `T.subtreeHull A` is the union of the unique paths from `u` to all vertices
`v ∈ A \ {u}`. -/
theorem IsTree.subtreeHull_eq_biSup_diff_pathSubgraph (hT : T.IsTree) {A : Set V}
    (hA : A.Nontrivial) {u : V} (hu : u ∈ A) :
    T.subtreeHull A = ⨆ v ∈ A \ {u}, hT.pathSubgraph u v := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v₀, hv₀A, hv₀ne⟩ := hA.exists_ne u
    have hdiff_ne : (A \ {u}).Nonempty := ⟨v₀, hv₀A, hv₀ne⟩
    have hsub : (⨆ v ∈ A \ {u}, hT.pathSubgraph u v).IsSubtree :=
      Subgraph.isSubtree_biSup_of_mem hT.isAcyclic hdiff_ne
        (fun v _ ↦ hT.isSubtree_pathSubgraph u v)
        (fun v _ ↦ hT.left_mem_verts_pathSubgraph u v)
    refine subtreeHull_le_of_isSubtree hsub fun w hw ↦ ?_
    simp only [Subgraph.verts_iSup, Set.mem_iUnion]
    by_cases hwu : w = u
    · subst hwu
      exact ⟨v₀, ⟨hv₀A, hv₀ne⟩, hT.left_mem_verts_pathSubgraph w v₀⟩
    · exact ⟨w, ⟨hw, hwu⟩, hT.right_mem_verts_pathSubgraph u w⟩
  · refine iSup₂_le fun v hv ↦ ?_
    exact hT.pathSubgraph_le_of_isSubtree (hT.isSubtree_subtreeHull hA.nonempty)
      (T.subset_verts_subtreeHull A hu) (T.subset_verts_subtreeHull A hv.1)

/-- The vertex set of the subtree hull of a nontrivial subset `A` of a tree `T` equals the union of
the vertex sets of `hT.pathSubgraph u v` over `v ∈ A \ {u}` for any `u ∈ A`. -/
theorem IsTree.verts_subtreeHull_eq_biUnion_diff (hT : T.IsTree) {A : Set V}
    (hA : A.Nontrivial) {u : V} (hu : u ∈ A) :
    (T.subtreeHull A).verts = ⋃ v ∈ A \ {u}, (hT.pathSubgraph u v).verts := by
  rw [hT.subtreeHull_eq_biSup_diff_pathSubgraph hA hu]
  simp only [Subgraph.verts_iSup]

/-- In a tree `T`, the vertex set of `T.subtreeHull A` is finite iff `A` is finite. -/
theorem IsTree.finite_verts_subtreeHull_iff (hT : T.IsTree) (A : Set V) :
    (T.subtreeHull A).verts.Finite ↔ A.Finite := by
  constructor
  · intro hfin
    exact hfin.subset (T.subset_verts_subtreeHull A)
  · intro hfin
    rcases A.eq_empty_or_nonempty with rfl | hA
    · obtain ⟨v⟩ := hT.connected.nonempty
      have hle : T.subtreeHull ∅ ≤ T.singletonSubgraph v :=
        subtreeHull_le_of_isSubtree (Subgraph.isSubtree_singletonSubgraph T v) (Set.empty_subset _)
      exact (Set.finite_singleton v).subset (by simpa using hle.1)
    · rcases A.subsingleton_or_nontrivial with hsub | hnt
      · obtain ⟨u, hu⟩ := hA
        have hAu : A = {u} := hsub.eq_singleton_of_mem hu
        rw [hAu, verts_subtreeHull_singleton]
        exact Set.finite_singleton u
      · obtain ⟨u, hu⟩ := hA
        rw [hT.verts_subtreeHull_eq_biUnion_diff hnt hu]
        exact hfin.sdiff.biUnion fun v _ ↦ hT.finite_verts_pathSubgraph u v

end SubtreeHull

/-! ### Concrete Nontrivial Witnesses -/

section Witnesses

/-- Positive witness: on the bi-infinite integer line `SimpleGraph.hasse ℤ`, the subtree hull of
`{0, 2}` has vertex set `{0, 1, 2}` (in particular, `1` lies in the hull). -/
theorem verts_subtreeHull_hasse_int_pair :
    ((hasse ℤ).subtreeHull ({0, 2} : Set ℤ)).verts = {0, 1, 2} := by
  have hnt : ({0, 2} : Set ℤ).Nontrivial := ⟨0, by simp, 2, by simp, by decide⟩
  have h0 : (0 : ℤ) ∈ ({0, 2} : Set ℤ) := by simp
  rw [isTree_hasse_int.verts_subtreeHull_eq_biUnion_diff hnt h0]
  have hdiff : ({0, 2} : Set ℤ) \ {0} = {2} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [hdiff, Set.biUnion_singleton]
  exact isTree_hasse_int.verts_pathSubgraph_of_adj_common_neighbor
    (v₀ := 1) (hasse_int_adj_iff.mpr (Or.inr rfl))
    (hasse_int_adj_iff.mpr (Or.inl rfl)) (by decide)

/-- Positive witness for `IsSubtreeHullOf` on the nontrivial tree `SimpleGraph.hasse ℤ`. -/
theorem isSubtreeHullOf_subtreeHull_hasse_int_pair :
    (hasse ℤ).IsSubtreeHullOf ({0, 2} : Set ℤ) ((hasse ℤ).subtreeHull {0, 2}) :=
  isTree_hasse_int.isSubtreeHullOf_subtreeHull ⟨0, by simp⟩

/-- Negative witness: the top subgraph of the edgeless graph `⊥ : SimpleGraph (Fin 2)` is not a
subtree. -/
theorem not_isSubtree_top_bot_fin_two :
    ¬(⊤ : (⊥ : SimpleGraph (Fin 2)).Subgraph).IsSubtree := by
  rw [Subgraph.isSubtree_top_iff]
  intro htree
  obtain ⟨p⟩ := htree.connected 0 1
  cases p with
  | cons hadj _ => exact hadj

/-- Negative witness: the edgeless graph `⊥ : SimpleGraph (Fin 2)` has no subtree containing
`Set.univ`. -/
theorem not_exists_isSubtree_univ_bot_fin_two :
    ¬∃ H : (⊥ : SimpleGraph (Fin 2)).Subgraph, H.IsSubtree ∧ Set.univ ⊆ H.verts := by
  rintro ⟨H, hH, huniv⟩
  have h0 : (0 : Fin 2) ∈ H.verts := huniv (Set.mem_univ 0)
  have h1 : (1 : Fin 2) ∈ H.verts := huniv (Set.mem_univ 1)
  obtain ⟨p⟩ := (hH.connected ⟨0, h0⟩ ⟨1, h1⟩).map H.hom
  cases p with
  | cons hadj _ => exact hadj

end Witnesses

end SimpleGraph
