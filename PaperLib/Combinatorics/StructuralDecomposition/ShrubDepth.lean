module

public import PaperLib.Combinatorics.StructuralDecomposition.NeighborhoodDiversity
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Tactic.FinCases

/-!
# Shrub-Depth and Tree-Models of Simple Graphs

This module develops *tree-models* and *shrub-depth* for simple graphs `SimpleGraph V` over
universe-polymorphic vertex types `V : Type u` using standard Lean axioms (following Ganian,
Hliněný, Nešetřil, Obdržálek, and Rossmanith 2017): tree-models and `SimpleGraph.HasShrubDepth`,
complement/isomorphism/induced-subgraph closure, the depth-`1` equivalence with
`SimpleGraph.HasNeighborhoodDiversity`, child-subtree decomposition
(`SimpleGraph.ShrubTree.childOf`, sector depth reduction), the root-fan gluing constructor
(`SimpleGraph.shrubFanGraph`, `SimpleGraph.ShrubTree.fan`), depth monotonicity, and
concrete `⊤`, `⊥`, and `pathGraph 4` witnesses.

## Main declarations

* `SimpleGraph.ShrubTree`, `SimpleGraph.HasTreeModel`, `SimpleGraph.HasShrubDepth`,
  `SimpleGraph.ShrubTree.mono`, `SimpleGraph.ShrubTree.exists_level_of_ne`
* `SimpleGraph.hasTreeModel_compl`, `SimpleGraph.Iso.hasTreeModel_iff`,
  `SimpleGraph.ShrubTree.induce`, `SimpleGraph.Embedding.hasTreeModel`
* `SimpleGraph.hasTreeModel_one_iff`,
  `SimpleGraph.HasTreeModel.neighborhoodDiversity_le_of_depth_one`
* `SimpleGraph.ShrubTree.childOf`, `SimpleGraph.ShrubTree.induceSubDepthOfMemSector`,
  `SimpleGraph.ShrubTree.subDepthOfUniqueChild`
* `SimpleGraph.shrubFanGraph`, `SimpleGraph.ShrubTree.fan`, `SimpleGraph.hasTreeModel_succ`,
  `SimpleGraph.HasShrubDepth.mono`, `SimpleGraph.hasTreeModel_two_pathGraph_four`

## References

* Michal Dvořák, Dušan Knop, Michal Opler, Jan Pokorný, Ondřej Suchý, et al., *Density of
  Traceable Graphs*, arXiv:2506.22269 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

universe u v

/-! ### Tree-models, shrub-depth, and basic properties -/

section ShrubTrees

/-- A `(d, m)`-*tree-model* of a simple graph `G : SimpleGraph V`: a rooted tree `(Node, tree)`
in which every vertex `v : V` embeds as a leaf at root distance `d`, every tree node is an
ancestor of some leaf, and adjacency of `u ≠ v` depends solely on their `Fin m` colors and their
even leaf-to-leaf tree distance `2 * ℓ` (`1 ≤ ℓ ≤ d`) via a symmetric signature `sig`. -/
structure ShrubTree {V : Type u} (G : SimpleGraph V) (d m : ℕ) : Type (u + 1) where
  /-- The underlying node type of the model tree. -/
  Node : Type u
  /-- The simple graph structure on `Node`. -/
  tree : SimpleGraph Node
  /-- Proof that `tree` is a tree. -/
  isTree : tree.IsTree
  /-- The root vertex of `tree`. -/
  root : Node
  /-- Injective embedding of graph vertices as leaves of `tree`. -/
  leaf : V ↪ Node
  /-- Every embedded vertex lies at exact tree distance `d` from `root`. -/
  leaf_dist : ∀ v : V, tree.dist root (leaf v) = d
  /-- Every node of `tree` lies on the root-to-leaf path of at least one graph vertex. -/
  ancestor_of_leaf : ∀ w : Node, ∃ v : V, isTree.IsAncestor root w (leaf v)
  /-- Leaf coloring into `Fin m`. -/
  color : V → Fin m
  /-- Symmetric adjacency signature encoding color-pair/level triples `(i, j, ℓ)`. -/
  sig : Set (Fin m × Fin m × ℕ)
  /-- Every triple in `sig` has valid level bounds `1 ≤ ℓ ≤ d`. -/
  sig_mem_bounds : ∀ {i j : Fin m} {ℓ : ℕ}, (i, j, ℓ) ∈ sig → 1 ≤ ℓ ∧ ℓ ≤ d
  /-- Symmetry of the adjacency signature in its two color coordinates. -/
  sig_symm : ∀ {i j : Fin m} {ℓ : ℕ}, (i, j, ℓ) ∈ sig ↔ (j, i, ℓ) ∈ sig
  /-- Graph adjacency matches membership of `(color u, color v, ℓ)` in `sig` at distance
  `2 * ℓ`. -/
  adj_iff : ∀ {u v : V} {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ d → tree.dist (leaf u) (leaf v) = 2 * ℓ →
    (G.Adj u v ↔ (color u, color v, ℓ) ∈ sig)

variable {V : Type u} {G : SimpleGraph V} {d m : ℕ}

/-- `G.HasTreeModel d m` asserts that `G` admits a `(d, m)`-tree-model. -/
def HasTreeModel (G : SimpleGraph V) (d m : ℕ) : Prop := Nonempty (G.ShrubTree d m)

/-- Definitional expansion of `SimpleGraph.HasTreeModel`. -/
theorem hasTreeModel_def (G : SimpleGraph V) (d m : ℕ) :
    G.HasTreeModel d m = Nonempty (G.ShrubTree d m) := by unfold HasTreeModel; rfl

/-- Equivalence unfolding `SimpleGraph.HasTreeModel`. -/
@[grind =]
theorem hasTreeModel_iff : G.HasTreeModel d m ↔ Nonempty (G.ShrubTree d m) := by
  rw [hasTreeModel_def]

/-- A graph class `ℋ` has *shrub-depth at most `d`* if there exists a uniform color bound `m`
such that every nonempty graph `G` in `ℋ` admits a `(d, m)`-tree-model. -/
def HasShrubDepth (ℋ : ∀ {V : Type u}, SimpleGraph V → Prop) (d : ℕ) : Prop :=
  ∃ m : ℕ, ∀ {V : Type u} [Nonempty V] (G : SimpleGraph V), ℋ G → G.HasTreeModel d m

/-- Definitional expansion of `SimpleGraph.HasShrubDepth`. -/
theorem hasShrubDepth_def (ℋ : ∀ {V : Type u}, SimpleGraph V → Prop) (d : ℕ) :
    HasShrubDepth ℋ d =
      ∃ m : ℕ, ∀ {V : Type u} [Nonempty V] (G : SimpleGraph V), ℋ G → G.HasTreeModel d m := by
  unfold HasShrubDepth; rfl

/-- Equivalence unfolding `SimpleGraph.HasShrubDepth`. -/
theorem hasShrubDepth_iff {ℋ : ∀ {V : Type u}, SimpleGraph V → Prop} {d : ℕ} :
    HasShrubDepth ℋ d ↔
      ∃ m : ℕ, ∀ {V : Type u} [Nonempty V] (G : SimpleGraph V), ℋ G → G.HasTreeModel d m := by
  rw [hasShrubDepth_def]

/-- Bounded shrub-depth is antitone under inclusion of graph classes. -/
theorem HasShrubDepth.anti {ℋ₁ ℋ₂ : ∀ {V : Type u}, SimpleGraph V → Prop} {d : ℕ}
    (h : HasShrubDepth ℋ₂ d) (hsub : ∀ {V : Type u} (G : SimpleGraph V), ℋ₁ G → ℋ₂ G) :
    HasShrubDepth ℋ₁ d :=
  let ⟨m, hm⟩ := h; ⟨m, fun G hG ↦ hm G (hsub G hG)⟩

/-- Any graph admitting a tree-model has a nonempty vertex type. -/
theorem ShrubTree.nonempty (M : G.ShrubTree d m) : Nonempty V :=
  let ⟨v, _⟩ := M.ancestor_of_leaf M.root; ⟨v⟩

/-- Any graph with `G.HasTreeModel d m` has a nonempty vertex type. -/
theorem HasTreeModel.nonempty (h : G.HasTreeModel d m) : Nonempty V := let ⟨M⟩ := h; M.nonempty

/-- Every tree-model uses a positive number of colors `0 < m`. -/
theorem ShrubTree.color_pos (M : G.ShrubTree d m) : 0 < m :=
  let ⟨v⟩ := M.nonempty; (M.color v).pos

/-- Enlarging the color palette `m₁ ≤ m₂` preserves tree-models. -/
def ShrubTree.mono {m₁ m₂ : ℕ} (M : G.ShrubTree d m₁) (hle : m₁ ≤ m₂) : G.ShrubTree d m₂ :=
  { Node := M.Node, tree := M.tree, isTree := M.isTree, root := M.root, leaf := M.leaf,
    leaf_dist := M.leaf_dist, ancestor_of_leaf := M.ancestor_of_leaf,
    color := fun v ↦ Fin.castLE hle (M.color v),
    sig := {p | ∃ (hi : p.1.val < m₁) (hj : p.2.1.val < m₁),
      (⟨p.1.val, hi⟩, ⟨p.2.1.val, hj⟩, p.2.2) ∈ M.sig},
    sig_mem_bounds := by rintro _ _ _ ⟨_, _, h⟩; exact M.sig_mem_bounds h,
    sig_symm := fun {_ _ _} ↦ ⟨fun ⟨hi, hj, h⟩ ↦ ⟨hj, hi, M.sig_symm.mp h⟩,
      fun ⟨hj, hi, h⟩ ↦ ⟨hi, hj, M.sig_symm.mpr h⟩⟩,
    adj_iff := fun {u v ℓ} h1 h2 hdist ↦ by
      rw [M.adj_iff h1 h2 hdist]
      exact ⟨fun h ↦ ⟨(M.color u).isLt, (M.color v).isLt, by simpa using h⟩,
        fun ⟨_, _, h⟩ ↦ by simpa using h⟩ }

/-- Enlarging the color palette `m₁ ≤ m₂` preserves `HasTreeModel`. -/
theorem HasTreeModel.mono {m₁ m₂ : ℕ} (h : G.HasTreeModel d m₁) (hle : m₁ ≤ m₂) :
    G.HasTreeModel d m₂ := let ⟨M⟩ := h; ⟨M.mono hle⟩

private lemma exists_common_ancestor_dist {N : Type*} {T : SimpleGraph N} (hT : T.IsTree)
    (o x y : N) : ∃ a : N, hT.IsAncestor o a x ∧ hT.IsAncestor o a y ∧
      T.dist x y = T.dist a x + T.dist a y := by
  classical
  let A := (hT.ancestorFinset o x).filter (hT.IsAncestor o · y)
  have ho : o ∈ A := Finset.mem_filter.mpr
    ⟨hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_root o x), hT.isAncestor_root o y⟩
  obtain ⟨a, ha, hmax⟩ := A.exists_max_image (T.dist o) ⟨o, ho⟩
  have ⟨hax, hay⟩ : hT.IsAncestor o a x ∧ hT.IsAncestor o a y := by simpa [A] using ha
  have hpath : ((hT.uniquePath a x).reverse.append (hT.uniquePath a y)).IsPath := by
    rw [Walk.isPath_append]
    refine ⟨(hT.uniquePath_isPath a x).reverse, (hT.uniquePath_isPath a y).tail, ?_⟩
    rw [List.disjoint_left]; intro z hz₁ hz₂
    have hz₁' : z ∈ (hT.uniquePath a x).support := by simpa [Walk.support_reverse] using hz₁
    have hz₂' : z ∈ (hT.uniquePath a y).support ∧ z ≠ a := by
      cases hp : hT.uniquePath a y with
      | nil => simp at hz₂
      | cons h t =>
        rw [hp, Walk.support_cons, List.tail_cons] at hz₂
        exact ⟨List.mem_cons_of_mem _ hz₂,
          fun hza ↦ ((Walk.cons_isPath_iff h t).mp (hp ▸ hT.uniquePath_isPath a y)).2 (hza ▸ hz₂)⟩
    have hdx := hT.isAncestor_iff_dist_add_dist_eq.mp hax
    have hdy := hT.isAncestor_iff_dist_add_dist_eq.mp hay
    have hd1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz₁'
    have hd2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz₂'.1
    have ht1 := hT.connected.dist_triangle (u := o) (v := z) (w := x)
    have ht2 := hT.connected.dist_triangle (u := o) (v := z) (w := y)
    have ht3 := hT.connected.dist_triangle (u := o) (v := a) (w := z)
    have hle : T.dist o z ≤ T.dist o a := hmax z <| Finset.mem_filter.mpr
      ⟨hT.mem_ancestorFinset_iff.mpr (hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)),
       hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)⟩
    exact hz₂'.2 (hT.connected.dist_eq_zero_iff.mp (by omega)).symm
  have hlen := congrArg Walk.length (hT.uniquePath_eq_of_isPath hpath).symm
  rw [hT.uniquePath_length_eq_dist, Walk.length_append, Walk.length_reverse,
    hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist] at hlen
  exact ⟨a, hax, hay, hlen⟩

/-- In a depth-`d` tree-model, any two distinct vertices `u ≠ v` have leaves at even tree distance
`2 * ℓ` for some level `1 ≤ ℓ ≤ d`. -/
theorem ShrubTree.exists_level_of_ne (M : G.ShrubTree d m) {u v : V} (huv : u ≠ v) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ℓ ≤ d ∧ M.tree.dist (M.leaf u) (M.leaf v) = 2 * ℓ := by
  obtain ⟨a, hau, hav, hdist⟩ :=
    exists_common_ancestor_dist M.isTree M.root (M.leaf u) (M.leaf v)
  have hdu := M.isTree.isAncestor_iff_dist_add_dist_eq.mp hau
  have hdv := M.isTree.isAncestor_iff_dist_add_dist_eq.mp hav
  rw [M.leaf_dist u] at hdu; rw [M.leaf_dist v] at hdv
  have hpos := M.isTree.connected.pos_dist_of_ne (M.leaf.injective.ne huv)
  refine ⟨d - M.tree.dist M.root a, ?_, Nat.sub_le d _, ?_⟩ <;> omega

/-- Every tree-model of a graph on a nontrivial vertex type has positive depth `1 ≤ d`. -/
theorem ShrubTree.one_le_depth_of_nontrivial (M : G.ShrubTree d m) [Nontrivial V] : 1 ≤ d := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V; obtain ⟨_, h1, h2, _⟩ := M.exists_level_of_ne huv; omega

/-- Embedded graph vertices have no children in the model tree. -/
theorem ShrubTree.children_leaf_eq_empty (M : G.ShrubTree d m) (v : V) :
    M.isTree.children M.root (M.leaf v) = ∅ := by
  ext c; simp only [IsTree.mem_children_iff, Set.mem_empty_iff_false, iff_false]; intro hc
  obtain ⟨u, hu⟩ := M.ancestor_of_leaf c
  have hle := M.isTree.vertexLength_le_of_isAncestor hu
  have hlen := hc.vertexLength_eq
  simp only [vertexLength_def, M.leaf_dist] at hle hlen; omega

/-- A node of a tree-model has no children if and only if it lies in the range of `M.leaf`. -/
theorem ShrubTree.children_eq_empty_iff (M : G.ShrubTree d m) {w : M.Node} :
    M.isTree.children M.root w = ∅ ↔ w ∈ Set.range M.leaf := by
  refine ⟨fun hw ↦ ?_, fun ⟨v, hv⟩ ↦ hv ▸ M.children_leaf_eq_empty v⟩
  obtain ⟨v, hv⟩ := M.ancestor_of_leaf w
  by_cases hvw : M.leaf v = w
  · exact ⟨v, hvw⟩
  · obtain ⟨c, ⟨hc, _⟩, -⟩ :=
      (M.isTree.mem_sector_ne_iff_existsUnique_child (o := M.root)).mp ⟨hv, hvw⟩
    exact False.elim (by have : c ∈ M.isTree.children M.root w := hc; rw [hw] at this; exact this)

end ShrubTrees

/-! ### Closure and transfer API -/

section ClosureAndTransfer

variable {V : Type u} {G : SimpleGraph V} {d m : ℕ}

/-- Dualizing a tree-model's signature realizes the complement graph `Gᶜ`. -/
def ShrubTree.compl (M : G.ShrubTree d m) : Gᶜ.ShrubTree d m :=
  { Node := M.Node, tree := M.tree, isTree := M.isTree, root := M.root, leaf := M.leaf,
    leaf_dist := M.leaf_dist, ancestor_of_leaf := M.ancestor_of_leaf, color := M.color,
    sig := {p : Fin m × Fin m × ℕ | 1 ≤ p.2.2 ∧ p.2.2 ≤ d ∧ p ∉ M.sig},
    sig_mem_bounds := by rintro _ _ _ ⟨h1, h2, _⟩; exact ⟨h1, h2⟩,
    sig_symm := fun {_ _ _} ↦ and_congr Iff.rfl (and_congr Iff.rfl (not_congr M.sig_symm)),
    adj_iff := fun {u v ℓ} h1 h2 hdist ↦ by
      have hne : u ≠ v := fun huv ↦ by rw [huv, dist_self] at hdist; omega
      rw [compl_adj, and_iff_right hne, M.adj_iff h1 h2 hdist]; simp [h1, h2] }

/-- Bounded tree-model realizability is invariant under graph complementation. -/
@[simp]
theorem hasTreeModel_compl : Gᶜ.HasTreeModel d m ↔ G.HasTreeModel d m :=
  ⟨fun ⟨M⟩ ↦ ⟨compl_compl G ▸ M.compl⟩, fun ⟨M⟩ ↦ ⟨M.compl⟩⟩

private def ShrubTree.transport {V₁ : Type u} {V₂ : Type v} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {d m : ℕ} (M : G₁.ShrubTree d m) (e : G₁ ≃g G₂) {N' : Type v}
    (φ : N' ≃ M.Node) : G₂.ShrubTree d m :=
  let T' : SimpleGraph N' := M.tree.comap φ
  let ψ : T' ≃g M.tree := Iso.comap φ M.tree
  have hT' : T'.IsTree := ψ.isTree_iff.mpr M.isTree
  have hψ : ∀ x y : N', T'.dist x y = M.tree.dist (φ x) (φ y) :=
    fun x y ↦ (ψ.dist_eq x y).symm
  { Node := N', tree := T', isTree := hT', root := φ.symm M.root,
    leaf := (e.symm.toEquiv.toEmbedding.trans M.leaf).trans φ.symm.toEmbedding,
    leaf_dist := fun w ↦ by
      change T'.dist (φ.symm M.root) (φ.symm (M.leaf (e.symm w))) = d
      rw [hψ, φ.apply_symm_apply, φ.apply_symm_apply, M.leaf_dist],
    ancestor_of_leaf := fun x ↦ by
      obtain ⟨v, hv⟩ := M.ancestor_of_leaf (φ x)
      refine ⟨e v, hT'.isAncestor_iff_dist_add_dist_eq.mpr ?_⟩
      change T'.dist (φ.symm M.root) x + T'.dist x (φ.symm (M.leaf (e.symm (e v)))) =
        T'.dist (φ.symm M.root) (φ.symm (M.leaf (e.symm (e v))))
      rw [hψ, hψ, hψ, φ.apply_symm_apply, φ.apply_symm_apply, e.symm_apply_apply]
      exact M.isTree.isAncestor_iff_dist_add_dist_eq.mp hv,
    color := fun w ↦ M.color (e.symm w), sig := M.sig,
    sig_mem_bounds := M.sig_mem_bounds, sig_symm := M.sig_symm,
    adj_iff := fun {w₁ w₂ ℓ} h1 h2 hdist ↦ by
      change T'.dist (φ.symm (M.leaf (e.symm w₁)))
        (φ.symm (M.leaf (e.symm w₂))) = 2 * ℓ at hdist
      rw [hψ, φ.apply_symm_apply, φ.apply_symm_apply] at hdist
      rw [← e.symm.map_adj_iff, M.adj_iff h1 h2 hdist] }

private lemma hasTreeModel_of_iso {V₁ : Type u} {V₂ : Type v} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) {d m : ℕ} (h : G₁.HasTreeModel d m) :
    G₂.HasTreeModel d m := by
  obtain ⟨M⟩ := h
  let f : V₂ × Fin (d + 1) → M.Node := fun ⟨w, k⟩ ↦
    (M.isTree.uniquePath M.root (M.leaf (e.symm w))).getVert k.val
  have hf : Function.Surjective f := by
    intro x; obtain ⟨v, hv⟩ := M.ancestor_of_leaf x
    obtain ⟨k, hkx, hklen⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have hklt : k < d + 1 := by
      rw [M.isTree.uniquePath_length_eq_dist, M.leaf_dist] at hklen; omega
    exact ⟨(e v, ⟨k, hklt⟩), by dsimp [f]; rw [RelIso.symm_apply_apply]; exact hkx⟩
  exact ⟨M.transport e (Setoid.quotientKerEquivOfSurjective f hf)⟩

/-- Cross-universe graph isomorphism invariance of `SimpleGraph.HasTreeModel`. -/
theorem Iso.hasTreeModel_iff {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {d m : ℕ} : G.HasTreeModel d m ↔ H.HasTreeModel d m :=
  ⟨hasTreeModel_of_iso e, hasTreeModel_of_iso e.symm⟩

private lemma uniquePath_support_subset_of_ancestor_closed {N : Type*} {T : SimpleGraph N}
    (hT : T.IsTree) {o : N} {S : Set N} (hclosed : ∀ u v, v ∈ S → hT.IsAncestor o u v → u ∈ S)
    {x y : S} : ∀ z ∈ (hT.uniquePath x.val y.val).support, z ∈ S := by
  classical
  let w : T.Walk x.val y.val := (hT.uniquePath o x.val).reverse.append (hT.uniquePath o y.val)
  have hw : ∀ z ∈ w.support, z ∈ S := fun z hz ↦ by
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with hz | hz
    · exact hclosed z x.val x.property hz
    · exact hclosed z y.val y.property hz
  exact fun z hz ↦ hw z (w.support_bypass_subset_support
    ((hT.uniquePath_eq_of_isPath w.bypass_isPath) ▸ hz))

private lemma isTree_induce_of_ancestor_closed {N : Type*} {T : SimpleGraph N} (hT : T.IsTree)
    {o : N} {S : Set N} (ho : o ∈ S) (hclosed : ∀ u v, v ∈ S → hT.IsAncestor o u v → u ∈ S) :
    (T.induce S).IsTree :=
  have : Nonempty S := ⟨⟨o, ho⟩⟩
  ⟨Connected.mk (fun x y ↦ ⟨((hT.uniquePath x.val y.val).induce S
    (uniquePath_support_subset_of_ancestor_closed hT hclosed)).copy rfl rfl⟩),
   hT.isAcyclic.induce S⟩

private lemma dist_induce_of_ancestor_closed {N : Type*} {T : SimpleGraph N} (hT : T.IsTree)
    {o : N} {S : Set N} (ho : o ∈ S) (hclosed : ∀ u v, v ∈ S → hT.IsAncestor o u v → u ∈ S)
    (x y : S) : (T.induce S).dist x y = T.dist x.val y.val := by
  have hTind := isTree_induce_of_ancestor_closed hT ho hclosed
  have hsupp := uniquePath_support_subset_of_ancestor_closed hT hclosed (x := x) (y := y)
  let hwalk := ((hT.uniquePath x.val y.val).induce S hsupp).copy rfl rfl
  have hlen : hwalk.length = T.dist x.val y.val := calc
    hwalk.length = ((hT.uniquePath x.val y.val).induce S hsupp).length := Walk.length_copy _ _ _
    _ = (((hT.uniquePath x.val y.val).induce S hsupp).map (Embedding.induce S).toHom).length :=
      (Walk.length_map _ _).symm
    _ = (hT.uniquePath x.val y.val).length := congrArg Walk.length (Walk.map_induce _ _)
    _ = T.dist x.val y.val := hT.uniquePath_length_eq_dist _ _
  exact le_antisymm (hlen ▸ dist_le hwalk)
    ((Embedding.induce S).toHom.dist_le (hTind.connected x y))

private def ShrubTree.restrictAncestor (M : G.ShrubTree d m) (o : M.Node) (d' : ℕ)
    {A : Set V} (hA : A.Nonempty) (hdist_o : ∀ v ∈ A, M.tree.dist o (M.leaf v) = d')
    (hd' : d' ≤ d) : (G.induce A).ShrubTree d' m :=
  let S : Set M.Node := {w | ∃ v ∈ A, M.isTree.IsAncestor o w (M.leaf v)}
  have ho : o ∈ S := let ⟨v₀, hv₀⟩ := hA; ⟨v₀, hv₀, M.isTree.isAncestor_root o (M.leaf v₀)⟩
  have hcl : ∀ u w, w ∈ S → M.isTree.IsAncestor o u w → u ∈ S :=
    fun _ _ ⟨v, hv, hvw⟩ huv ↦ ⟨v, hv, M.isTree.isAncestor_trans huv hvw⟩
  have hT : (M.tree.induce S).IsTree := isTree_induce_of_ancestor_closed M.isTree ho hcl
  have hdist : ∀ x y : S, (M.tree.induce S).dist x y = M.tree.dist x.val y.val :=
    dist_induce_of_ancestor_closed M.isTree ho hcl
  { Node := S, tree := M.tree.induce S, isTree := hT, root := ⟨o, ho⟩,
    leaf := ⟨fun v ↦ ⟨M.leaf v.val, v.val, v.property, M.isTree.isAncestor_refl o _⟩,
      fun _ _ huv ↦ Subtype.ext (M.leaf.injective (congrArg Subtype.val huv))⟩,
    leaf_dist := fun v ↦ by
      change (M.tree.induce S).dist ⟨o, ho⟩ ⟨M.leaf v.val, _⟩ = d'
      rw [hdist]; exact hdist_o v.val v.property,
    ancestor_of_leaf := fun w ↦ by
      obtain ⟨v, hv, hanc⟩ :=
          w.property; refine ⟨⟨v, hv⟩, hT.isAncestor_iff_dist_add_dist_eq.mpr ?_⟩
      change (M.tree.induce S).dist ⟨o, ho⟩ w + (M.tree.induce S).dist w ⟨M.leaf v, _⟩ =
        (M.tree.induce S).dist ⟨o, ho⟩ ⟨M.leaf v, _⟩
      rw [hdist, hdist, hdist]; exact M.isTree.isAncestor_iff_dist_add_dist_eq.mp hanc,
    color := fun v ↦ M.color v.val, sig := {p ∈ M.sig | 1 ≤ p.2.2 ∧ p.2.2 ≤ d'},
    sig_mem_bounds := by rintro _ _ _ ⟨_, h⟩; exact h,
    sig_symm := fun {_ _ _} ↦ and_congr M.sig_symm Iff.rfl,
    adj_iff := fun {u v ℓ} h1 h2 hdl ↦ by
      change (M.tree.induce S).dist ⟨M.leaf u.val, _⟩ ⟨M.leaf v.val, _⟩ = 2 * ℓ at hdl
      rw [hdist] at hdl; simpa [h1, h2] using M.adj_iff h1 (le_trans h2 hd') hdl }

/-- Restricting a tree-model to the ancestor closure of a nonempty subset `A` yields a
tree-model of the induced subgraph `G.induce A` of the same depth and color count. -/
def ShrubTree.induce (M : G.ShrubTree d m) {A : Set V} (hA : A.Nonempty) :
    (G.induce A).ShrubTree d m :=
  M.restrictAncestor M.root d hA (fun v _ ↦ M.leaf_dist v) le_rfl

/-- Bounded tree-model realizability is hereditary on nonempty induced subgraphs. -/
theorem HasTreeModel.induce (h : G.HasTreeModel d m) {A : Set V} (hA : A.Nonempty) :
    (G.induce A).HasTreeModel d m := let ⟨M⟩ := h; ⟨M.induce hA⟩

/-- Bounded tree-model realizability pulls back along induced graph embeddings from nonempty
vertex types (cross-universe). -/
theorem Embedding.hasTreeModel {V : Type u} [Nonempty V] {W : Type v} {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) {d m : ℕ} (hH : H.HasTreeModel d m) :
    G.HasTreeModel d m :=
  f.isoInduceRange.hasTreeModel_iff.mpr (hH.induce (Set.range_nonempty f))

end ClosureAndTransfer

/-! ### Depth-1 equivalence with neighborhood diversity -/

section DepthOne

variable {V : Type u} {G : SimpleGraph V} {m : ℕ}

/-- Any depth-`1` `m`-color tree-model of `G` yields a twin partition of `G` into `m` parts. -/
theorem ShrubTree.hasNeighborhoodDiversity_of_depth_one (M : G.ShrubTree 1 m) :
    G.HasNeighborhoodDiversity m := by
  rw [hasNeighborhoodDiversity_iff]
  refine ⟨fun i ↦ {v : V | M.color v = i}, isTwinPartition_iff.mpr ⟨?_, ?_, fun i ↦ ?_⟩⟩
  · intro i j hij; rw [Set.disjoint_left]; intro v hvi hvj; exact hij (hvi.symm.trans hvj)
  · ext v; simp
  · rw [isTwinClass_iff]; intro u v hu hv huv
    refine ⟨huv, fun w hwu hwv ↦ ?_⟩
    obtain ⟨ℓ₁, h11, h12, hd1⟩ := M.exists_level_of_ne hwu.symm
    obtain ⟨ℓ₂, h21, h22, hd2⟩ := M.exists_level_of_ne hwv.symm
    obtain rfl : ℓ₁ = 1 := by omega
    obtain rfl : ℓ₂ = 1 := by omega
    rw [M.adj_iff le_rfl le_rfl hd1, M.adj_iff le_rfl le_rfl hd2, hu.trans hv.symm]

/-- If `G` admits a depth-`1` `m`-color tree-model, then `G.neighborhoodDiversity ≤ m`. -/
theorem HasTreeModel.neighborhoodDiversity_le_of_depth_one (h : G.HasTreeModel 1 m) :
    G.neighborhoodDiversity ≤ m :=
  let ⟨M⟩ := h; M.hasNeighborhoodDiversity_of_depth_one.neighborhoodDiversity_le

private def starTree (V : Type u) : SimpleGraph (Option V) where
  Adj x y := (x = none ∧ y.isSome) ∨ (x.isSome ∧ y = none)
  symm := ⟨by rintro (a | a) (b | b) h <;> simp_all⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp_all⟩

private lemma isTree_starTree (V : Type u) : (starTree V).IsTree := by
  have hconn : (starTree V).Connected := by
    have : Nonempty (Option V) := ⟨none⟩
    have hnone : ∀ x : Option V, (starTree V).Reachable none x
      | none => Reachable.refl _
      | some _ => Adj.reachable (Or.inl ⟨rfl, rfl⟩)
    exact Connected.mk (fun x y ↦ (hnone x).symm.trans (hnone y))
  refine ⟨hconn, fun x c hc ↦ ?_⟩
  cases hx : x with
  | some v =>
    subst hx
    have h1 : c.snd = none := by
      have hadj := c.adj_snd hc.not_nil; cases h : c.snd <;> simp_all [starTree]
    have h2 : c.penultimate = none := by
      have hadj := c.adj_penultimate hc.not_nil; cases h : c.penultimate <;> simp_all [starTree]
    exact hc.snd_ne_penultimate (h1.trans h2.symm)
  | none =>
    subst hx; have hlen : 3 ≤ c.length := hc.three_le_length
    have h1s : (c.getVert 1).isSome := by
      have hadj : (starTree V).Adj none (c.getVert 1) := c.adj_snd hc.not_nil
      cases h : c.getVert 1 <;> simp_all [starTree]
    rcases c.adj_getVert_succ (show 1 < c.length by omega) with ⟨hbad, _⟩ | ⟨_, h2⟩
    · simp [hbad] at h1s
    · have := (hc.getVert_endpoint_iff (by omega)).mp h2; omega

private lemma dist_starTree_root (V : Type u) (v : V) : (starTree V).dist none (some v) = 1 :=
  dist_eq_one_iff_adj.mpr (Or.inl ⟨rfl, rfl⟩)

/-- Any nonempty simple graph with `G.HasNeighborhoodDiversity m` admits a depth-`1` `m`-color
tree-model. -/
theorem HasNeighborhoodDiversity.hasTreeModel_one [Nonempty V]
    (h : G.HasNeighborhoodDiversity m) : G.HasTreeModel 1 m := by
  classical
  obtain ⟨P, hP⟩ := hasNeighborhoodDiversity_iff.mp h
  let col : V → Fin m := fun v ↦ (hP.exists_unique_mem v).exists.choose
  have hcol : ∀ v : V, v ∈ P (col v) := fun v ↦ (hP.exists_unique_mem v).exists.choose_spec
  let T := starTree V; have hT := isTree_starTree V
  refine ⟨⟨Option V, T, hT, none, Function.Embedding.some, dist_starTree_root V, ?_, col,
    {p : Fin m × Fin m × ℕ | p.2.2 = 1 ∧ ∃ u ∈ P p.1, ∃ v ∈ P p.2.1, G.Adj u v},
    ?_, ?_, ?_⟩⟩
  · rintro (_ | v)
    · exact ⟨Classical.arbitrary V, hT.isAncestor_root _ _⟩
    · exact ⟨v, hT.isAncestor_refl _ _⟩
  · rintro _ _ _ ⟨rfl, _⟩; exact ⟨le_rfl, le_rfl⟩
  · intro _ _ _; simp only [Set.mem_ofPred_eq, and_congr_right_iff]
    exact fun _ ↦ ⟨fun ⟨u, hu, v, hv, hadj⟩ ↦ ⟨v, hv, u, hu, hadj.symm⟩,
      fun ⟨v, hv, u, hu, hadj⟩ ↦ ⟨u, hu, v, hv, hadj.symm⟩⟩
  · intro u v ℓ h1 h2 hdist; obtain rfl : ℓ = 1 := by omega
    have huv : u ≠ v := fun heq ↦ by rw [heq, dist_self] at hdist; omega
    simp only [Set.mem_ofPred_eq, true_and]
    refine ⟨fun hadj ↦ ⟨u, hcol u, v, hcol v, hadj⟩, fun ⟨u', hu', v', hv', hadj'⟩ ↦ ?_⟩
    by_cases hc : col u = col v
    · have hvcol : v ∈ P (col u) := by rw [hc]; exact hcol v
      have hv'col : v' ∈ P (col u) := by rw [hc]; exact hv'
      rcases (hP.isTwinClass (col u)).adj_all_or_none with hall | hnone
      · exact hall (hcol u) hvcol huv
      · exact absurd hadj' (hnone hu' hv'col)
    · rcases (hP.isTwinClass (col u)).adj_between_disjoint (hP.isTwinClass (col v))
          (hP.disjoint hc) with hall | hnone
      · exact hall (hcol u) (hcol v)
      · exact absurd hadj' (hnone hu' hv')

/-- On nonempty vertex types, `G.HasTreeModel 1 m` is equivalent to
`G.HasNeighborhoodDiversity m`. -/
theorem hasTreeModel_one_iff [Nonempty V] : G.HasTreeModel 1 m ↔ G.HasNeighborhoodDiversity m :=
  ⟨fun ⟨M⟩ ↦ M.hasNeighborhoodDiversity_of_depth_one, HasNeighborhoodDiversity.hasTreeModel_one⟩

end DepthOne

/-! ### Child-subtree decomposition -/

section Decomposition

variable {V : Type u} {G : SimpleGraph V} {d m : ℕ}

/-- Leaves lying in the sectors of two distinct children of `M.root` have exact tree distance
`2 * d`. -/
theorem ShrubTree.dist_leaf_eq_two_mul_depth_of_child_ne (M : G.ShrubTree d m) {c₁ c₂ : M.Node}
    (hc₁ : M.isTree.IsChild M.root M.root c₁) (hc₂ : M.isTree.IsChild M.root M.root c₂)
    (hne : c₁ ≠ c₂) {u v : V} (hu : M.leaf u ∈ M.isTree.sector M.root c₁)
    (hv : M.leaf v ∈ M.isTree.sector M.root c₂) :
    M.tree.dist (M.leaf u) (M.leaf v) = 2 * d := by
  obtain ⟨a, hau, hav, hdist⟩ :=
    exists_common_ancestor_dist M.isTree M.root (M.leaf u) (M.leaf v)
  have ha : a = M.root := by
    by_contra hne_a
    obtain ⟨c', ⟨hc', hac'⟩, -⟩ := (M.isTree.mem_sector_ne_iff_existsUnique_child
      (o := M.root)).mp ⟨M.isTree.isAncestor_root _ _, hne_a⟩
    have h1 : c' = c₁ := by_contra fun hne1 ↦ Set.disjoint_left.mp
      (M.isTree.disjoint_sector_of_isChild_ne hc' hc₁ hne1)
      (M.isTree.isAncestor_trans hac' hau) hu
    have h2 : c' = c₂ := by_contra fun hne2 ↦ Set.disjoint_left.mp
      (M.isTree.disjoint_sector_of_isChild_ne hc' hc₂ hne2)
      (M.isTree.isAncestor_trans hac' hav) hv
    exact hne (h1.symm.trans h2)
  rw [ha, M.leaf_dist u, M.leaf_dist v] at hdist; omega

private lemma ShrubTree.existsUnique_child_of_one_le (M : G.ShrubTree d m) (hd : 1 ≤ d)
    (v : V) :
    ∃! c : M.Node, M.isTree.IsChild M.root M.root c ∧ M.leaf v ∈ M.isTree.sector M.root c :=
  (M.isTree.mem_sector_ne_iff_existsUnique_child (o := M.root)).mp ⟨M.isTree.isAncestor_root _ _,
    fun h ↦ by have := M.leaf_dist v; rw [h, dist_self] at this; omega⟩

/-- When `1 ≤ d`, the unique child of `M.root` whose sector contains `M.leaf v`. -/
noncomputable def ShrubTree.childOf (M : G.ShrubTree d m) (hd : 1 ≤ d) (v : V) : M.Node :=
  Classical.choose (M.existsUnique_child_of_one_le hd v).exists

/-- `M.childOf hd v` is a child of `M.root` in `M.tree`. -/
theorem ShrubTree.isChild_childOf (M : G.ShrubTree d m) (hd : 1 ≤ d) (v : V) :
    M.isTree.IsChild M.root M.root (M.childOf hd v) :=
  (Classical.choose_spec (M.existsUnique_child_of_one_le hd v).exists).1

/-- `M.leaf v` lies in the rooted sector of `M.childOf hd v`. -/
theorem ShrubTree.mem_sector_childOf (M : G.ShrubTree d m) (hd : 1 ≤ d) (v : V) :
    M.leaf v ∈ M.isTree.sector M.root (M.childOf hd v) :=
  (Classical.choose_spec (M.existsUnique_child_of_one_le hd v).exists).2

/-- Characterization of `M.childOf hd v = c`. -/
theorem ShrubTree.childOf_eq_iff (M : G.ShrubTree d m) (hd : 1 ≤ d) {v : V} {c : M.Node} :
    M.childOf hd v = c ↔
      M.isTree.IsChild M.root M.root c ∧ M.leaf v ∈ M.isTree.sector M.root c :=
  ⟨fun h ↦ h ▸ ⟨M.isChild_childOf hd v, M.mem_sector_childOf hd v⟩,
    fun hc ↦ (M.existsUnique_child_of_one_le hd v).unique
      ⟨M.isChild_childOf hd v, M.mem_sector_childOf hd v⟩ hc⟩

/-- Two vertices routed to distinct root children have adjacency determined by `M.sig` at top
level `d`. -/
theorem ShrubTree.adj_iff_sig_of_childOf_ne (M : G.ShrubTree d m) (hd : 1 ≤ d) {u v : V}
    (huv : M.childOf hd u ≠ M.childOf hd v) :
    G.Adj u v ↔ (M.color u, M.color v, d) ∈ M.sig :=
  M.adj_iff hd le_rfl (M.dist_leaf_eq_two_mul_depth_of_child_ne
    (M.isChild_childOf hd u) (M.isChild_childOf hd v) huv
    (M.mem_sector_childOf hd u) (M.mem_sector_childOf hd v))

/-- Restricting a depth-`d` tree-model (`1 ≤ d`) to a nonempty subset `A` whose leaves all lie in
the sector of a root child `c` yields a depth-`(d - 1)` tree-model for `G.induce A`. -/
def ShrubTree.induceSubDepthOfMemSector (M : G.ShrubTree d m) (hd : 1 ≤ d) {c : M.Node}
    (hc : M.isTree.IsChild M.root M.root c) {A : Set V} (hA : A.Nonempty)
    (hsub : ∀ v ∈ A, M.leaf v ∈ M.isTree.sector M.root c) :
    (G.induce A).ShrubTree (d - 1) m :=
  M.restrictAncestor c (d - 1) hA (fun v hv ↦ by
    have h1 : M.tree.dist M.root c = 1 := dist_eq_one_iff_adj.mpr hc.adj
    have h2 := M.isTree.isAncestor_iff_dist_add_dist_eq.mp (hsub v hv)
    have h3 := M.leaf_dist v; omega) (Nat.sub_le d 1)

/-- If `1 ≤ d` and every vertex of `G` maps to the same root child under `M.childOf hd`, then
`G` admits a tree-model of depth `d - 1` with the same color bound `m`. -/
noncomputable def ShrubTree.subDepthOfUniqueChild (M : G.ShrubTree d m) (hd : 1 ≤ d)
    (huniq : ∀ u v : V, M.childOf hd u = M.childOf hd v) : G.ShrubTree (d - 1) m :=
  let v₀ := M.nonempty.some; have : Nonempty V := M.nonempty
  (M.induceSubDepthOfMemSector hd (M.isChild_childOf hd v₀) Set.univ_nonempty
    fun v _ ↦ by rw [← huniq v v₀]; exact M.mem_sector_childOf hd v).transport
      G.induceUnivIso (Equiv.refl _)

end Decomposition

/-! ### Root-fan gluing constructor and depth monotonicity -/

section RootFan

/-- The *fan graph* `shrubFanGraph G' c topRel` on `Fin s × V'` places `s` disjoint copies of
`G'` on each fiber `{i} × V'` and connects vertices `(i, u)` and `(j, v)` in distinct fibers
(`i ≠ j`) iff both `topRel (c (i, u)) (c (j, v))` and `topRel (c (j, v)) (c (i, u))` hold. -/
def shrubFanGraph {V' : Type*} {s m' : ℕ} (G' : SimpleGraph V') (c : Fin s × V' → Fin m')
    (topRel : Fin m' → Fin m' → Prop) : SimpleGraph (Fin s × V') where
  Adj p q := if p.1 = q.1 then G'.Adj p.2 q.2 else topRel (c p) (c q) ∧ topRel (c q) (c p)
  symm := ⟨fun p q h ↦ by
    by_cases hpq : p.1 = q.1
    · simp only [hpq, ↓reduceIte] at h
      simp only [hpq.symm, ↓reduceIte]
      exact h.symm
    · have hqp : q.1 ≠ p.1 := fun heq ↦ hpq heq.symm
      simp only [hpq, hqp, ↓reduceIte] at h ⊢
      exact ⟨h.2, h.1⟩⟩
  loopless := ⟨fun p h ↦ by simp only [↓reduceIte] at h; exact G'.loopless.irrefl p.2 h⟩

/-- Adjacency characterization for `SimpleGraph.shrubFanGraph`. -/
@[simp, grind =]
theorem shrubFanGraph_adj {V' : Type*} {s m' : ℕ} (G' : SimpleGraph V') (c : Fin s × V' → Fin m')
    (topRel : Fin m' → Fin m' → Prop) (p q : Fin s × V') :
    (shrubFanGraph G' c topRel).Adj p q ↔
      if p.1 = q.1 then G'.Adj p.2 q.2 else topRel (c p) (c q) ∧ topRel (c q) (c p) :=
  Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.shrubFanGraph` when `G'.Adj` and `topRel` are
decidable. -/
instance instDecidableRelShrubFanGraphAdj {V' : Type*} {s m' : ℕ} (G' : SimpleGraph V')
    [DecidableRel G'.Adj] (c : Fin s × V' → Fin m') (topRel : Fin m' → Fin m' → Prop)
    [DecidableRel topRel] : DecidableRel (shrubFanGraph G' c topRel).Adj :=
  fun p q ↦ decidable_of_iff
    (if p.1 = q.1 then G'.Adj p.2 q.2 else topRel (c p) (c q) ∧ topRel (c q) (c p))
    (shrubFanGraph_adj G' c topRel p q).symm

section FanTreeHelpers

variable {V' : Type u} {G' : SimpleGraph V'} {d m : ℕ} (M : G'.ShrubTree d m)

private def fanTree (s : ℕ) : SimpleGraph (Option (Fin s × M.Node)) where
  Adj x y := match x, y with
    | none, some (_, a) | some (_, a), none => a = M.root
    | some (i, a), some (j, b) => i = j ∧ M.tree.Adj a b
    | none, none => False
  symm := ⟨by rintro (_ | ⟨i, a⟩) (_ | ⟨j, b⟩) h; exacts [h, h, h, ⟨h.1.symm, h.2.symm⟩]⟩
  loopless := ⟨fun x h ↦ by rcases x with _ | ⟨_, a⟩; exacts [h, M.tree.loopless.irrefl a h.2]⟩

private def fanHom (s : ℕ) (i : Fin s) : M.tree →g fanTree M s where
  toFun a := some (i, a)
  map_rel' h := ⟨rfl, h⟩

private lemma fanHom_injective (s : ℕ) (i : Fin s) : Function.Injective (fanHom M s i) :=
  fun _ _ h ↦ (Prod.mk.inj (Option.some.inj h)).2

private def mapFanWalk {s : ℕ} (i : Fin s) {a b : M.Node} (q : M.tree.Walk a b) :
    (fanTree M s).Walk (some (i, a)) (some (i, b)) :=
  q.map (fanHom M s i)

private lemma mapFanWalk_cons {s : ℕ} (i : Fin s) {a b c : M.Node}
    (h : M.tree.Adj a b) (q : M.tree.Walk b c) :
    mapFanWalk M i (Walk.cons h q) =
      Walk.cons (show (fanTree M s).Adj (some (i, a)) (some (i, b)) from ⟨rfl, h⟩)
        (mapFanWalk M i q) := rfl

private lemma mapFanWalk_support {s : ℕ} (i : Fin s) {a b : M.Node} (q : M.tree.Walk a b) :
    (mapFanWalk M i q).support = q.support.map (fun x ↦ some (i, x)) := by
  induction q with
  | nil => rfl
  | cons h q ih => rw [mapFanWalk_cons, Walk.support_cons, ih]; rfl

private lemma mapFanWalk_length {s : ℕ} (i : Fin s) {a b : M.Node} (q : M.tree.Walk a b) :
    (mapFanWalk M i q).length = q.length :=
  Walk.length_map _ _

private lemma mapFanWalk_isPath {s : ℕ} (i : Fin s) {a b : M.Node} {q : M.tree.Walk a b}
    (hq : q.IsPath) : (mapFanWalk M i q).IsPath :=
  hq.map (fanHom_injective M s i)

private lemma isPath_of_mapFanWalk {s : ℕ} (i : Fin s) {a b : M.Node} {q : M.tree.Walk a b}
    (hq : (mapFanWalk M i q).IsPath) : q.IsPath :=
  Walk.IsPath.of_map hq

private lemma liftWalkSome {s : ℕ} {i : Fin s} {a : M.Node}
    {x y : Option (Fin s × M.Node)} (hx : x = some (i, a))
    (p : (fanTree M s).Walk x y) (hnone : none ∉ p.support) :
    ∃ (b : M.Node) (hy : y = some (i, b)) (q : M.tree.Walk a b),
      mapFanWalk M i q = p.copy hx hy := by
  induction p generalizing a with
  | nil =>
    subst hx
    exact ⟨a, rfl, .nil, rfl⟩
  | @cons _ w _ hadj tail ih =>
    subst hx
    rcases w with _ | ⟨j, a'⟩
    · exact (hnone (List.mem_cons_of_mem _ tail.start_mem_support)).elim
    · have hij : i = j := hadj.1
      subst hij
      obtain ⟨b, hy, q', hq'⟩ := ih rfl (fun h ↦ hnone (List.mem_cons_of_mem _ h))
      subst hy
      rw [Walk.copy_rfl_rfl] at hq'
      refine ⟨b, rfl, Walk.cons hadj.2 q', ?_⟩
      rw [mapFanWalk_cons, hq', Walk.copy_rfl_rfl]

private noncomputable def fanRootWalk (s : ℕ) (i : Fin s) (a : M.Node) :
    (fanTree M s).Walk none (some (i, a)) :=
  Walk.cons (show (fanTree M s).Adj none (some (i, M.root)) from rfl)
    (mapFanWalk M i (M.isTree.uniquePath M.root a))

private lemma support_fanRootWalk (s : ℕ) (i : Fin s) (a : M.Node) :
    (fanRootWalk M s i a).support =
      none :: ((M.isTree.uniquePath M.root a).support.map (fun b ↦ some (i, b))) := by
  rw [fanRootWalk, Walk.support_cons, mapFanWalk_support]

private lemma length_fanRootWalk (s : ℕ) (i : Fin s) (a : M.Node) :
    (fanRootWalk M s i a).length = 1 + M.tree.dist M.root a := by
  rw [fanRootWalk, Walk.length_cons, mapFanWalk_length,
    M.isTree.uniquePath_length_eq_dist, Nat.add_comm]

private lemma isPath_fanRootWalk (s : ℕ) (i : Fin s) (a : M.Node) :
    (fanRootWalk M s i a).IsPath :=
  (Walk.cons_isPath_iff _ _).mpr
    ⟨mapFanWalk_isPath M i (M.isTree.uniquePath_isPath M.root a),
     by rw [mapFanWalk_support, List.mem_map]; rintro ⟨_, _, h⟩; cases h⟩

private lemma eq_fanRootWalk_of_isPath {s : ℕ} {i : Fin s} {a : M.Node}
    {p : (fanTree M s).Walk none (some (i, a))} (hp : p.IsPath) :
    p = fanRootWalk M s i a := by
  cases p with
  | cons hadj tail =>
    rename_i y
    rcases y with _ | ⟨j, r⟩
    · exact hadj.elim
    · change r = M.root at hadj
      subst hadj
      have htp := (Walk.cons_isPath_iff _ tail).mp hp
      obtain ⟨b, hy, q, hq⟩ := liftWalkSome M rfl tail htp.2
      have hqp : (mapFanWalk M j q).IsPath :=
        hq ▸ (Walk.isPath_copy _ rfl hy).mpr htp.1
      rw [M.isTree.uniquePath_eq_of_isPath (isPath_of_mapFanWalk M j hqp)] at hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hy)
      rw [Walk.copy_rfl_rfl] at hq
      rw [fanRootWalk, ← hq]

private lemma isPath_fanBranch_ne (s : ℕ) {i j : Fin s} (hij : i ≠ j) (a b : M.Node) :
    ((fanRootWalk M s i a).reverse.append (fanRootWalk M s j b)).IsPath := by
  rw [Walk.isPath_append]
  refine ⟨(isPath_fanRootWalk M s i a).reverse, (isPath_fanRootWalk M s j b).tail, ?_⟩
  rw [List.disjoint_left]; intro w hw1 hw2
  rw [support_fanRootWalk, List.tail_cons, List.mem_map] at hw2
  obtain ⟨c₂, _, rfl⟩ := hw2
  rw [Walk.support_reverse, List.mem_reverse, support_fanRootWalk, List.mem_cons,
    List.mem_map] at hw1
  rcases hw1 with hbad | ⟨c₁, _, hceq⟩
  · cases hbad
  · exact hij (Prod.mk.inj (Option.some.inj hceq)).1

private lemma isTree_fanTree (s : ℕ) : (fanTree M s).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_existsUnique_path]
  refine ⟨⟨none⟩, ?_⟩
  rintro (_ | ⟨i, a⟩) (_ | ⟨j, b⟩)
  · exact ⟨.nil, .nil, fun p hp ↦ (Walk.isPath_iff_nil.mp hp).eq_nil⟩
  · exact ⟨fanRootWalk M s j b, isPath_fanRootWalk M s j b,
      fun _ hp ↦ eq_fanRootWalk_of_isPath M hp⟩
  · refine ⟨(fanRootWalk M s i a).reverse, (isPath_fanRootWalk M s i a).reverse, fun p hp ↦ ?_⟩
    simpa [Walk.reverse_reverse] using
      congrArg Walk.reverse (eq_fanRootWalk_of_isPath M hp.reverse)
  · by_cases hij : i = j
    · subst hij
      refine ⟨mapFanWalk M i (M.isTree.uniquePath a b),
        mapFanWalk_isPath M i (M.isTree.uniquePath_isPath a b), fun p hp ↦ ?_⟩
      by_cases hnone : none ∈ p.support
      · have h1 := eq_fanRootWalk_of_isPath M (hp.takeUntil hnone).reverse
        have h2 := eq_fanRootWalk_of_isPath M (hp.dropUntil hnone)
        have hdisj := ((Walk.isPath_append _ _).mp ((p.take_spec hnone).symm ▸ hp)).2.2
        have hm1 : some (i, M.root) ∈ (p.takeUntil none hnone).support := by
          rw [← (p.takeUntil none hnone).reverse_reverse, Walk.support_reverse, List.mem_reverse,
            h1, support_fanRootWalk, List.mem_cons, List.mem_map]
          exact Or.inr ⟨M.root, (M.isTree.uniquePath M.root a).start_mem_support, rfl⟩
        have hm2 : some (i, M.root) ∈ (p.dropUntil none hnone).support.tail := by
          rw [h2, support_fanRootWalk, List.tail_cons, List.mem_map]
          exact ⟨M.root, (M.isTree.uniquePath M.root b).start_mem_support, rfl⟩
        exact (List.disjoint_left.mp hdisj hm1 hm2).elim
      · obtain ⟨b', hy, q, hq⟩ := liftWalkSome M rfl p hnone
        have hqp : (mapFanWalk M i q).IsPath :=
          hq ▸ (Walk.isPath_copy _ rfl hy).mpr hp
        rw [M.isTree.uniquePath_eq_of_isPath (isPath_of_mapFanWalk M i hqp)] at hq
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hy)
        rw [Walk.copy_rfl_rfl] at hq
        exact hq.symm
    · refine ⟨(fanRootWalk M s i a).reverse.append (fanRootWalk M s j b),
        isPath_fanBranch_ne M s hij a b, fun p hp ↦ ?_⟩
      have hnone : none ∈ p.support := by
        by_contra hno
        obtain ⟨_, hy, _⟩ := liftWalkSome M rfl p hno
        exact hij (Prod.mk.inj (Option.some.inj hy)).1.symm
      have h1 := congrArg Walk.reverse (eq_fanRootWalk_of_isPath M (hp.takeUntil hnone).reverse)
      rw [Walk.reverse_reverse] at h1
      rw [← p.take_spec hnone, h1, eq_fanRootWalk_of_isPath M (hp.dropUntil hnone)]

private lemma dist_fanTree_root (s : ℕ) (i : Fin s) (a : M.Node) :
    (fanTree M s).dist none (some (i, a)) = 1 + M.tree.dist M.root a := by
  have hT := isTree_fanTree M s
  rw [← hT.uniquePath_length_eq_dist,
    ← hT.uniquePath_eq_of_isPath (isPath_fanRootWalk M s i a), length_fanRootWalk]

private lemma dist_fanTree_same (s : ℕ) (i : Fin s) (a b : M.Node) :
    (fanTree M s).dist (some (i, a)) (some (i, b)) = M.tree.dist a b := by
  have hT := isTree_fanTree M s
  have hp := hT.uniquePath_eq_of_isPath
    (mapFanWalk_isPath M i (M.isTree.uniquePath_isPath a b))
  rw [← hT.uniquePath_length_eq_dist, ← hp, mapFanWalk_length,
    M.isTree.uniquePath_length_eq_dist]

private lemma dist_fanTree_ne (s : ℕ) {i j : Fin s} (hij : i ≠ j) (a b : M.Node) :
    (fanTree M s).dist (some (i, a)) (some (j, b)) =
      M.tree.dist M.root a + 1 + (1 + M.tree.dist M.root b) := by
  have hT := isTree_fanTree M s
  have hp := hT.uniquePath_eq_of_isPath (isPath_fanBranch_ne M s hij a b)
  rw [← hT.uniquePath_length_eq_dist, ← hp, Walk.length_append, Walk.length_reverse,
    length_fanRootWalk, length_fanRootWalk]
  omega

end FanTreeHelpers

/-- Gluing `s ≥ 1` copies of a depth-`d` tree-model `M` of `G'` under a fresh root produces a
depth-`(d + 1)` tree-model of `shrubFanGraph G' c topRel` with `m'` colors, whenever the `Fin m'`
coloring `c` refines `M.color` along `proj` and `topRel` is symmetric. -/
def ShrubTree.fan {V' : Type u} {G' : SimpleGraph V'} {d m : ℕ} (M : G'.ShrubTree d m)
    {s : ℕ} (hs : 1 ≤ s) {m' : ℕ} (proj : Fin m' → Fin m) (c : Fin s × V' → Fin m')
    (hc : ∀ p, proj (c p) = M.color p.2) (topRel : Fin m' → Fin m' → Prop)
    (htop : ∀ a b, topRel a b ↔ topRel b a) :
    (shrubFanGraph G' c topRel).ShrubTree (d + 1) m' :=
  let T := fanTree M s
  have hT := isTree_fanTree M s
  { Node := Option (Fin s × M.Node), tree := T, isTree := hT, root := none,
    leaf := ⟨fun p ↦ some (p.1, M.leaf p.2), fun _ _ hpq ↦
      have h := Prod.mk.inj (Option.some.inj hpq); Prod.ext h.1 (M.leaf.injective h.2)⟩,
    leaf_dist := fun p ↦ by
      change (fanTree M s).dist none (some (p.1, M.leaf p.2)) = d + 1
      rw [dist_fanTree_root, M.leaf_dist p.2, Nat.add_comm],
    ancestor_of_leaf := fun
      | none => let ⟨v₀⟩ := M.nonempty; ⟨(⟨0, hs⟩, v₀), hT.isAncestor_root _ _⟩
      | some (i, a) => by
        obtain ⟨v, hv⟩ := M.ancestor_of_leaf a
        refine ⟨(i, v), hT.isAncestor_iff_dist_add_dist_eq.mpr ?_⟩
        change T.dist none (some (i, a)) + T.dist (some (i, a)) (some (i, M.leaf v)) =
          T.dist none (some (i, M.leaf v))
        rw [dist_fanTree_root, dist_fanTree_same, dist_fanTree_root]
        have := M.isTree.isAncestor_iff_dist_add_dist_eq.mp hv; omega,
    color := c,
    sig := {q : Fin m' × Fin m' × ℕ |
      (1 ≤ q.2.2 ∧ q.2.2 ≤ d ∧ (proj q.1, proj q.2.1, q.2.2) ∈ M.sig) ∨
        (q.2.2 = d + 1 ∧ topRel q.1 q.2.1)},
    sig_mem_bounds := by
      rintro a b ℓ (⟨h1, h2, _⟩ | ⟨rfl, _⟩)
      · exact ⟨h1, Nat.le_succ_of_le h2⟩
      · exact ⟨Nat.le_add_left 1 d, le_rfl⟩,
    sig_symm := fun {a b _} ↦ by simp only [Set.mem_ofPred_eq, M.sig_symm, htop a b],
    adj_iff := fun {p q ℓ} h1 h2 hdist ↦ by
      rcases p with ⟨i, u⟩; rcases q with ⟨j, v⟩
      rw [shrubFanGraph_adj]
      change T.dist (some (i, M.leaf u)) (some (j, M.leaf v)) = 2 * ℓ at hdist
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, Set.mem_ofPred_eq]; rw [dist_fanTree_same] at hdist
        have htri : M.tree.dist (M.leaf u) (M.leaf v) ≤ 2 * d := by
          have ht :=
            M.isTree.connected.dist_triangle (u := M.leaf u) (v := M.root) (w := M.leaf v)
          rw [SimpleGraph.dist_comm (u := M.leaf u) (v := M.root),
            M.leaf_dist u, M.leaf_dist v] at ht; omega
        have hℓd : ℓ ≤ d := by omega
        have hne : ℓ ≠ d + 1 := by omega
        rw [M.adj_iff h1 hℓd hdist, hc (i, u), hc (i, v)]
        simp [h1, hℓd, hne]
      · simp only [hij, ↓reduceIte, Set.mem_ofPred_eq]
        have hdist' : T.dist (some (i, M.leaf u)) (some (j, M.leaf v)) = 2 * (d + 1) := by
          rw [dist_fanTree_ne M s hij, M.leaf_dist u, M.leaf_dist v]; omega
        obtain rfl : ℓ = d + 1 := by omega
        simp [htop (c (i, u)) (c (j, v)), Nat.not_le.mpr (Nat.lt_succ_self d)] }

/-- Increasing depth by `1` preserves `HasTreeModel`. -/
theorem hasTreeModel_succ {V : Type u} {G : SimpleGraph V} {d m : ℕ}
    (h : G.HasTreeModel d m) : G.HasTreeModel (d + 1) m := by
  obtain ⟨M⟩ := h
  let c : Fin 1 × V → Fin m := fun p ↦ M.color p.2
  let H := shrubFanGraph G c (fun _ _ ↦ False)
  have he : G ≃g H := ⟨⟨fun v ↦ (0, v), fun p ↦ p.2, fun _ ↦ rfl,
    fun ⟨i, _⟩ ↦ Prod.ext (Subsingleton.elim 0 i) rfl⟩, fun {_ _} ↦ by simp [H, shrubFanGraph_adj]⟩
  exact he.hasTreeModel_iff.mpr
    ⟨M.fan le_rfl id c (fun _ ↦ rfl) (fun _ _ ↦ False) (fun _ _ ↦ Iff.rfl)⟩

/-- Bounded shrub-depth is monotone in the depth bound `d₁ ≤ d₂`. -/
theorem HasShrubDepth.mono {ℋ : ∀ {V : Type u}, SimpleGraph V → Prop} {d₁ d₂ : ℕ}
    (h : HasShrubDepth ℋ d₁) (hle : d₁ ≤ d₂) : HasShrubDepth ℋ d₂ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction k with
  | zero => simpa using h
  | succ k ih => obtain ⟨m, hm⟩ := ih; exact ⟨m, fun G hG ↦ hasTreeModel_succ (hm G hG)⟩

end RootFan

/-! ### Concrete positive and negative witnesses -/

section Witnesses

/-- Every nonempty complete graph `⊤` admits a depth-`1` `1`-color tree-model. -/
theorem hasTreeModel_one_top {V : Type u} [Nonempty V] : (⊤ : SimpleGraph V).HasTreeModel 1 1 :=
  hasNeighborhoodDiversity_one_top.hasTreeModel_one

/-- Every nonempty edgeless graph `⊥` admits a depth-`1` `1`-color tree-model. -/
theorem hasTreeModel_one_bot {V : Type u} [Nonempty V] : (⊥ : SimpleGraph V).HasTreeModel 1 1 :=
  hasNeighborhoodDiversity_one_bot.hasTreeModel_one

/-- The `4`-vertex path `pathGraph 4` admits no depth-`1` tree-model with `m ≤ 3` colors. -/
theorem not_hasTreeModel_one_pathGraph_four_of_le_three {m : ℕ} (hm : m ≤ 3) :
    ¬ (pathGraph 4).HasTreeModel 1 m := by
  intro h; have hle := h.neighborhoodDiversity_le_of_depth_one
  rw [neighborhoodDiversity_pathGraph_four] at hle; omega

/-- The `4`-vertex path `pathGraph 4` admits a depth-`2` `2`-color tree-model, constructed by
root-fan gluing of two `K₂` copies. -/
theorem hasTreeModel_two_pathGraph_four : (pathGraph 4).HasTreeModel 2 2 := by
  obtain ⟨M⟩ := hasTreeModel_one_top (V := Fin 2)
  let c : Fin 2 × Fin 2 → Fin 2 := fun p ↦ if p.1 = p.2 then 0 else 1
  let topRel : Fin 2 → Fin 2 → Prop := fun a b ↦ a = 1 ∧ b = 1
  let H := shrubFanGraph (⊤ : SimpleGraph (Fin 2)) c topRel
  have hfan : H.HasTreeModel 2 2 :=
    ⟨M.fan (s := 2) (by omega) (fun _ ↦ 0) c (fun p ↦ Subsingleton.elim _ _) topRel
      (fun _ _ ↦ and_comm)⟩
  let f : Fin 4 → Fin 2 × Fin 2 | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (1, 1)
  let g : Fin 2 × Fin 2 → Fin 4 | (0, 0) => 0 | (0, 1) => 1 | (1, 0) => 2 | (1, 1) => 3
  have he : pathGraph 4 ≃g H :=
    ⟨⟨f, g, fun a ↦ by fin_cases a <;> rfl, fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl⟩,
     fun {a b} ↦ by
      fin_cases a <;> fin_cases b <;> simp [H, f, c, topRel, shrubFanGraph_adj, pathGraph_adj]⟩
  exact he.hasTreeModel_iff.mpr hfan

end Witnesses

end SimpleGraph
