module

public import PaperLib.Combinatorics.RecursiveTree.LeafHeight
public import PaperLib.Combinatorics.RecursiveTree.OrderedForest
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree

/-!
# Unlabeled Plane Tree Rotation, Marked Internal Vertices, and Full Binary Spine Segments

This module develops three families of tree bijections and combinatorial statistics connecting
unlabeled rooted plane trees `OrderedTree Unit`, polymorphic rooted ordered trees `OrderedTree α`,
and planar binary trees `BinaryTree α`:

1. **First-child / next-sibling rotation isomorphism and Catalan enumeration**: the classical
   rotation equivalence `OrderedTree.equivBinaryTree : OrderedTree Unit ≃ BinaryTree Unit`,
   preserving directed edge counts (`(equivBinaryTree t).numNodes = t.directedEdges.length`), and
   enumerating the finite set `OrderedTree.treesOfNumEdgesEq n` of `n`-edge rooted plane trees by
   `catalan n`.
2. **Leaf-child predicate, Callan's marked internal vertices, and full binary ordered trees**:
   the predicate `OrderedTree.HasLeafChild`, Callan's count `OrderedTree.markedCount` of non-root
   internal vertices having at least one leaf child with its subtree-filter characterization and
   edge bound, and the full binary ordered tree predicate `OrderedTree.IsFullBinary` with canonical
   equivalence `OrderedTree.fullBinaryEquiv : {t : OrderedTree Unit // t.IsFullBinary} ≃
   BinaryTree Unit` doubling edge counts (`2 * b.numNodes`).
3. **Leftmost path, left-spine decomposition, and left-edge segment half-sum statistic**:
   leftmost path length `BinaryTree.leftPathLength`, right subtrees along the left spine
   `BinaryTree.rightSubtreesAlongLeftSpine` (`BinaryTree.leftSpineEquiv`), maximal left-edge path
   segments `BinaryTree.leftEdgeSegments` summing to `numNodes`, and the segment half-sum statistic
  `BinaryTree.leftSegmentHalfSum` ($X(T) = \sum_i \lfloor \ell_i / 2 \rfloor$) with its left-spine
  decomposition and node-parity recurrences.

## Main declarations

- `OrderedTree.toBinaryTree`, `OrderedTree.ofBinaryTree`, `OrderedTree.equivBinaryTree`,
  `OrderedTree.numNodes_toBinaryTree`, `OrderedTree.nodeCount_ofBinaryTree`,
  `OrderedTree.numNodes_equivBinaryTree_eq_directedEdges_length`,
  `OrderedTree.directedEdges_length_ofBinaryTree`, `OrderedTree.treesOfNumEdgesEq`,
  `OrderedTree.mem_treesOfNumEdgesEq`, `OrderedTree.mem_treesOfNumEdgesEq_iff_nodeCount`,
  `OrderedTree.treesOfNumEdgesEq_zero`, `OrderedTree.card_treesOfNumEdgesEq`,
  `OrderedTree.treesOfNumEdgesEquivBinaryTree`: rotation isomorphism and Catalan enumeration.
- `OrderedTree.HasLeafChild`, `OrderedTree.instDecidableHasLeafChild`, `OrderedTree.markedCount`,
  `OrderedTree.markedCount_eq_length_filter_proper_subtrees`,
  `OrderedTree.markedCount_eq_length_filter_proper_subtrees_hasLeafChild`,
  `OrderedTree.markedCount_le_directedEdges_length`, `OrderedTree.exists_markedCount_pos`,
  `OrderedTree.IsFullBinary`, `OrderedTree.instDecidableIsFullBinary`,
  `BinaryTree.toOrderedFullTree`, `OrderedTree.ofFullBinary`, `OrderedTree.fullBinaryEquiv`:
  marked vertices and full binary trees.
- `BinaryTree.leftPathLength`, `BinaryTree.rightSubtreesAlongLeftSpine`, `BinaryTree.ofLeftSpine`,
  `BinaryTree.leftSpineEquiv`, `BinaryTree.leftEdgeSegmentsFrom`, `BinaryTree.leftEdgeSegments`,
  `BinaryTree.sum_leftEdgeSegments`, `BinaryTree.leftSegmentHalfSum`,
  `BinaryTree.leftSegmentHalfSum_eq_div_two_add_sum`, `BinaryTree.leftSegmentHalfSum_ofLeftSpine`,
  `BinaryTree.leftSegmentHalfSum_node`, `BinaryTree.leftSegmentHalfSum_node_even`,
  `BinaryTree.exists_leftSegmentHalfSum_pos`: left-spine segments and parity recurrences for
  $X(T)$.

## References

* Sergey Kitaev, Philip B. Zhang, *Non-overlapping descents and ascents in stack-sortable
  permutations*, arXiv:2310.17236 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BinaryTree
open Finset

/-! ### 1. First-Child / Next-Sibling Rotation Isomorphism and Catalan Enumeration -/

namespace OrderedTree

section Rotation

mutual
  /-- First-child / next-sibling rotation map from unlabeled rooted plane trees `OrderedTree Unit`
  to planar binary trees `BinaryTree Unit`: `.node () []` maps to `.nil`, and `.node () (c :: cs)`
  maps to `(toBinaryTree c) △ (toBinaryTree (.node () cs))`. -/
  def toBinaryTree : OrderedTree Unit → BinaryTree Unit
    | .node _ cs => toBinaryTreeChildren cs

  /-- Auxiliary rotation map on a list of sibling subtrees of an unlabeled rooted plane tree. -/
  def toBinaryTreeChildren : List (OrderedTree Unit) → BinaryTree Unit
    | [] => .nil
    | c :: cs => (toBinaryTree c) △ (toBinaryTreeChildren cs)
end

/-- Definitional characterization of `OrderedTree.toBinaryTree`. -/
theorem toBinaryTree_def (t : OrderedTree Unit) :
    t.toBinaryTree = toBinaryTreeChildren t.children := by cases t; rfl

@[simp, grind =] theorem toBinaryTree_leaf : (node () []).toBinaryTree = .nil := rfl

@[simp, grind =] theorem toBinaryTree_cons (c : OrderedTree Unit) (cs : List (OrderedTree Unit)) :
    (node () (c :: cs)).toBinaryTree = c.toBinaryTree △ (node () cs).toBinaryTree := rfl

/-- Inverse rotation map reconstructing an unlabeled rooted plane tree `OrderedTree Unit` from a
planar binary tree `BinaryTree Unit`. -/
def ofBinaryTree : BinaryTree Unit → OrderedTree Unit
  | .nil => .node () []
  | .node _ l r => .node () (ofBinaryTree l :: (ofBinaryTree r).children)

/-- Definitional characterization of `OrderedTree.ofBinaryTree`. -/
theorem ofBinaryTree_def (b : BinaryTree Unit) :
    ofBinaryTree b = match b with
      | .nil => .node () []
      | .node _ l r => .node () (ofBinaryTree l :: (ofBinaryTree r).children) := by cases b <;> rfl

@[simp, grind =] theorem ofBinaryTree_nil : ofBinaryTree .nil = node () [] := rfl

@[simp, grind =] theorem ofBinaryTree_node (u : Unit) (l r : BinaryTree Unit) :
    ofBinaryTree (.node u l r) = node () (ofBinaryTree l :: (ofBinaryTree r).children) := rfl

private theorem ofBinaryTree_toBinaryTreeChildren (cs : List (OrderedTree Unit))
    (ih : ∀ c ∈ cs, ofBinaryTree c.toBinaryTree = c) :
    ofBinaryTree (toBinaryTreeChildren cs) = node () cs := by
  induction cs with
  | nil => rfl
  | cons c cs ihcs =>
    have hrest := ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)
    change
      node () (ofBinaryTree c.toBinaryTree :: (ofBinaryTree (toBinaryTreeChildren cs)).children) =
        node () (c :: cs)
    rw [ih c List.mem_cons_self, hrest, children_node]

/-- Left-inverse law for first-child / next-sibling rotation. -/
@[simp, grind =] theorem ofBinaryTree_toBinaryTree (t : OrderedTree Unit) :
    ofBinaryTree t.toBinaryTree = t := by
  induction t with | node u cs ih => cases u; exact ofBinaryTree_toBinaryTreeChildren cs ih

/-- Right-inverse law for first-child / next-sibling rotation. -/
@[simp, grind =] theorem toBinaryTree_ofBinaryTree (b : BinaryTree Unit) :
    (ofBinaryTree b).toBinaryTree = b := by
  induction b using BinaryTree.unitRecOn with
  | base => rfl
  | ind l r ihl ihr =>
    have hnode : node () (ofBinaryTree r).children = ofBinaryTree r := by
      simpa using node_label_children (ofBinaryTree r)
    rw [ofBinaryTree_node, toBinaryTree_cons, ihl, hnode, ihr]

/-- Canonical first-child / next-sibling rotation equivalence between unlabeled rooted plane trees
`OrderedTree Unit` and planar binary trees `BinaryTree Unit`. -/
def equivBinaryTree : OrderedTree Unit ≃ BinaryTree Unit where
  toFun := toBinaryTree; invFun := ofBinaryTree
  left_inv := ofBinaryTree_toBinaryTree; right_inv := toBinaryTree_ofBinaryTree

@[simp, grind =] theorem equivBinaryTree_apply (t : OrderedTree Unit) :
    equivBinaryTree t = t.toBinaryTree := rfl

@[simp, grind =] theorem equivBinaryTree_symm_apply (b : BinaryTree Unit) :
    equivBinaryTree.symm b = ofBinaryTree b := rfl

/-- Under rotation, the number of internal nodes of `t.toBinaryTree` equals `t.nodeCount - 1`. -/
@[simp, grind =] theorem numNodes_toBinaryTree (t : OrderedTree Unit) :
    t.toBinaryTree.numNodes = t.nodeCount - 1 := by
  induction t with | node u cs ih =>
    cases u; induction cs with
    | nil => rfl
    | cons c cs ihcs =>
      rw [toBinaryTree_cons, BinaryTree.numNodes, ih c List.mem_cons_self,
        ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))]
      have hc := c.one_le_nodeCount; simp only [nodeCount_node, List.map_cons, List.sum_cons]; omega

/-- The rotation equivalence maps the directed edge count of an unlabeled plane tree `t` to the
internal node count of `equivBinaryTree t`. -/
theorem numNodes_equivBinaryTree_eq_directedEdges_length (t : OrderedTree Unit) :
    (equivBinaryTree t).numNodes = t.directedEdges.length := by
  rw [equivBinaryTree_apply, numNodes_toBinaryTree, directedEdges_length]

/-- Reconstructing an unlabeled plane tree from `b : BinaryTree Unit` yields `b.numNodes + 1`
vertices. -/
@[simp, grind =] theorem nodeCount_ofBinaryTree (b : BinaryTree Unit) :
    (ofBinaryTree b).nodeCount = b.numNodes + 1 := by
  induction b using BinaryTree.unitRecOn with
  | base => rfl
  | ind l r ihl ihr =>
    have hr : ((ofBinaryTree r).children.map nodeCount).sum = r.numNodes := by
      have h := nodeCount_node () (ofBinaryTree r).children
      have hnode : node () (ofBinaryTree r).children = ofBinaryTree r := by
        simpa using node_label_children (ofBinaryTree r)
      rw [hnode, ihr] at h; omega
    rw [ofBinaryTree_node, nodeCount_node, List.map_cons, List.sum_cons, ihl, hr,
      BinaryTree.numNodes]; omega

/-- Reconstructing an unlabeled plane tree from `b : BinaryTree Unit` yields `b.numNodes` edges. -/
@[grind =] theorem directedEdges_length_ofBinaryTree (b : BinaryTree Unit) :
    (ofBinaryTree b).directedEdges.length = b.numNodes := by
  rw [directedEdges_length, nodeCount_ofBinaryTree, Nat.add_sub_cancel]

/-- Finite set of all unlabeled rooted plane trees with exactly `n` edges. -/
def treesOfNumEdgesEq (n : ℕ) : Finset (OrderedTree Unit) :=
  (BinaryTree.treesOfNumNodesEq n).map equivBinaryTree.symm.toEmbedding

/-- Definitional characterization of `OrderedTree.treesOfNumEdgesEq`. -/
theorem treesOfNumEdgesEq_def (n : ℕ) :
    treesOfNumEdgesEq n = (BinaryTree.treesOfNumNodesEq n).map equivBinaryTree.symm.toEmbedding :=
  rfl

/-- An unlabeled plane tree belongs to `treesOfNumEdgesEq n` iff it has `n` directed edges. -/
@[simp, grind =]
theorem mem_treesOfNumEdgesEq {t : OrderedTree Unit} {n : ℕ} :
    t ∈ treesOfNumEdgesEq n ↔ t.directedEdges.length = n := by
  rw [treesOfNumEdgesEq_def, Finset.mem_map_equiv, Equiv.symm_symm,
    BinaryTree.mem_treesOfNumNodesEq, numNodes_equivBinaryTree_eq_directedEdges_length]

/-- An unlabeled plane tree belongs to `treesOfNumEdgesEq n` iff it has `n + 1` vertices. -/
theorem mem_treesOfNumEdgesEq_iff_nodeCount {t : OrderedTree Unit} {n : ℕ} :
    t ∈ treesOfNumEdgesEq n ↔ t.nodeCount = n + 1 := by
  have ht := t.one_le_nodeCount; rw [mem_treesOfNumEdgesEq, directedEdges_length]; omega

/-- The unique unlabeled rooted plane tree with `0` edges is the single-vertex tree `node () []`. -/
@[simp] theorem treesOfNumEdgesEq_zero : treesOfNumEdgesEq 0 = {node () []} := by
  rw [treesOfNumEdgesEq_def, BinaryTree.treesOfNumNodesEq_zero, Finset.map_singleton]; rfl

/-- Catalan enumeration of unlabeled rooted plane trees: there are `catalan n` rooted plane trees
with `n` edges (equivalently, `n + 1` vertices). -/
theorem card_treesOfNumEdgesEq (n : ℕ) : #(treesOfNumEdgesEq n) = catalan n := by
  rw [treesOfNumEdgesEq_def, Finset.card_map, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

/-- Subtype equivalence between `n`-edge unlabeled rooted plane trees and `n`-node planar binary
trees induced by first-child / next-sibling rotation. -/
def treesOfNumEdgesEquivBinaryTree (n : ℕ) :
    {t : OrderedTree Unit // t.directedEdges.length = n} ≃
      {b : BinaryTree Unit // b.numNodes = n} where
  toFun t := ⟨equivBinaryTree t.val, by
    rw [numNodes_equivBinaryTree_eq_directedEdges_length, t.property]⟩
  invFun b := ⟨equivBinaryTree.symm b.val, by
    rw [equivBinaryTree_symm_apply, directedEdges_length_ofBinaryTree, b.property]⟩
  left_inv t := Subtype.ext (equivBinaryTree.symm_apply_apply t.val)
  right_inv b := Subtype.ext (equivBinaryTree.apply_symm_apply b.val)

@[simp, grind =] theorem treesOfNumEdgesEquivBinaryTree_apply (n : ℕ)
    (t : {t : OrderedTree Unit // t.directedEdges.length = n}) :
    (treesOfNumEdgesEquivBinaryTree n t).val = t.val.toBinaryTree := rfl

@[simp, grind =] theorem treesOfNumEdgesEquivBinaryTree_symm_apply (n : ℕ)
    (b : {b : BinaryTree Unit // b.numNodes = n}) :
    ((treesOfNumEdgesEquivBinaryTree n).symm b).val = ofBinaryTree b.val := rfl

end Rotation

/-! ### 2. Leaf-Child Predicate, Marked Internal Vertices, and Full Binary Ordered Trees -/

section MarkedAndFullBinary

variable {α : Type*}

/-- Predicate asserting that the root of `t` has at least one direct child that is a leaf. -/
def HasLeafChild (t : OrderedTree α) : Prop := ∃ c ∈ t.children, c.IsLeaf

/-- Definitional characterization of `OrderedTree.HasLeafChild`. -/
theorem hasLeafChild_def (t : OrderedTree α) :
    t.HasLeafChild ↔ ∃ c ∈ t.children, c.IsLeaf := Iff.rfl

@[simp, grind =] theorem hasLeafChild_node_iff (l : α) (cs : List (OrderedTree α)) :
    (node l cs).HasLeafChild ↔ ∃ c ∈ cs, c.IsLeaf := Iff.rfl

/-- A leaf has no children, so it cannot have a leaf child. -/
theorem not_hasLeafChild_leaf (l : α) : ¬ (node l []).HasLeafChild := by simp

/-- Computable decidability of `OrderedTree.HasLeafChild`. -/
instance instDecidableHasLeafChild (t : OrderedTree α) : Decidable t.HasLeafChild :=
  decidable_of_iff (∃ c ∈ t.children, c.IsLeaf) (hasLeafChild_def t).symm

/-- Any tree having a leaf child is not itself a leaf. -/
theorem HasLeafChild.not_isLeaf {t : OrderedTree α} (h : t.HasLeafChild) : ¬ t.IsLeaf := by
  rcases h with ⟨c, hc, _⟩; rw [isLeaf_def]; exact List.ne_nil_of_mem hc

/-- Any tree having a leaf child has at least `2` vertices. -/
theorem HasLeafChild.two_le_nodeCount {t : OrderedTree α} (h : t.HasLeafChild) :
    2 ≤ t.nodeCount := by
  have h1 := t.one_le_nodeCount
  have hne : t.nodeCount ≠ 1 := mt (isLeaf_iff_nodeCount_eq_one t).mpr h.not_isLeaf; omega

mutual
  /-- Callan's count of *marked internal vertices* of a rooted ordered tree `t`: a vertex is
  internal if it is neither the root of `t` nor a leaf, and it is marked if it has at least one
  leaf among its direct children. -/
  def markedCount : OrderedTree α → ℕ
    | .node _ cs => markedCountList cs

  /-- Auxiliary marked-vertex count summed across a list of non-root subtrees `cs`. -/
  def markedCountList : List (OrderedTree α) → ℕ
    | [] => 0
    | c :: cs => (if c.HasLeafChild then 1 else 0) + markedCount c + markedCountList cs
end

/-- Definitional characterization of `OrderedTree.markedCount`. -/
theorem markedCount_def (t : OrderedTree α) : t.markedCount = markedCountList t.children := by
  cases t; rfl

@[simp, grind =] theorem markedCount_leaf (l : α) : (node l []).markedCount = 0 := rfl

@[simp] theorem markedCount_singleton_leaf (l₁ l₂ : α) : (node l₁ [node l₂ []]).markedCount = 0 :=
  by simp [markedCount, markedCountList]

/-- Recursive formula for `markedCount` on a single-child node `node l [c]`. -/
theorem markedCount_singleton (l : α) (c : OrderedTree α) :
    (node l [c]).markedCount = (if c.HasLeafChild then 1 else 0) + c.markedCount := by
  simp [markedCount, markedCountList]

/-- Sibling decomposition of `markedCount` on `node l (c :: cs)`. -/
theorem markedCount_cons (l : α) (c : OrderedTree α) (cs : List (OrderedTree α)) :
    (node l (c :: cs)).markedCount =
      (if c.HasLeafChild then 1 else 0) + c.markedCount + (node l cs).markedCount := rfl

private theorem markedCount_eq_length_filter_proper_subtrees_hasLeafChild_aux (t : OrderedTree α) :
    (if t.HasLeafChild then 1 else 0) + t.markedCount =
      (t.subtrees.filter (fun u ↦ decide u.HasLeafChild)).length := by
  induction t with | node l cs ih =>
    have hcs : markedCountList cs =
        ((cs.flatMap OrderedTree.subtrees).filter (fun u ↦ decide u.HasLeafChild)).length := by
      induction cs with
      | nil => rfl
      | cons c cs ihcs =>
        rw [markedCountList, List.flatMap_cons, List.filter_append, List.length_append,
          ← ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)]
        congr 1; exact ih c List.mem_cons_self
    rw [markedCount, subtrees_node, ← List.flatMap_def, List.filter_cons]
    by_cases h : (node l cs).HasLeafChild <;> simp [h, hcs, Nat.add_comm]

/-- Characterization of `markedCount` via `OrderedTree.subtrees`: for `node l cs`, the marked
vertex count equals the number of proper subtrees `u ∈ cs.flatMap subtrees` satisfying
`u.HasLeafChild`. -/
theorem markedCount_eq_length_filter_proper_subtrees_hasLeafChild
    (l : α) (cs : List (OrderedTree α)) :
    (node l cs).markedCount =
      ((cs.flatMap OrderedTree.subtrees).filter (fun u ↦ decide u.HasLeafChild)).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [markedCount_cons, List.flatMap_cons, List.filter_append, List.length_append, ← ih]
    congr 1; exact markedCount_eq_length_filter_proper_subtrees_hasLeafChild_aux c

/-- Characterization of `markedCount` as the exact count of non-root non-leaf subtrees that have a
leaf child. -/
theorem markedCount_eq_length_filter_proper_subtrees (l : α) (cs : List (OrderedTree α)) :
    (node l cs).markedCount =
      ((cs.flatMap OrderedTree.subtrees).filter
        (fun u ↦ decide (u.HasLeafChild ∧ ¬ u.IsLeaf))).length := by
  rw [markedCount_eq_length_filter_proper_subtrees_hasLeafChild]; congr 1
  refine List.filter_congr fun u _ ↦ ?_
  simp only [decide_eq_decide]; exact ⟨fun h ↦ ⟨h, h.not_isLeaf⟩, fun h ↦ h.1⟩

/-- The number of marked internal vertices of an ordered tree never exceeds its number of edges. -/
theorem markedCount_le_directedEdges_length (t : OrderedTree α) :
    t.markedCount ≤ t.directedEdges.length := by
  cases t with | node l cs =>
    rw [markedCount_eq_length_filter_proper_subtrees_hasLeafChild, directedEdges_length,
      nodeCount_node, Nat.add_sub_cancel_left]
    refine Nat.le_trans (List.length_filter_le _ _) ?_
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.flatMap_cons, List.length_append, length_subtrees, List.map_cons,
        List.sum_cons]; omega

/-- Predicate asserting that an ordered tree is *full binary*: every subtree has `0` or `2`
direct children. -/
def IsFullBinary (t : OrderedTree α) : Prop :=
  ∀ u ∈ t.subtrees, u.children.length = 0 ∨ u.children.length = 2

/-- Definitional characterization of `OrderedTree.IsFullBinary`. -/
theorem isFullBinary_def (t : OrderedTree α) :
    t.IsFullBinary ↔ ∀ u ∈ t.subtrees, u.children.length = 0 ∨ u.children.length = 2 := Iff.rfl

/-- Computable decidability of `OrderedTree.IsFullBinary`. -/
instance instDecidableIsFullBinary (t : OrderedTree α) : Decidable t.IsFullBinary :=
  decidable_of_iff (∀ u ∈ t.subtrees, u.children.length = 0 ∨ u.children.length = 2)
    (isFullBinary_def t).symm

/-- Recursive characterization of `OrderedTree.IsFullBinary` at a node. -/
theorem isFullBinary_node_iff (l : α) (cs : List (OrderedTree α)) :
    (node l cs).IsFullBinary ↔ (cs.length = 0 ∨ cs.length = 2) ∧ ∀ c ∈ cs, c.IsFullBinary := by
  simp only [IsFullBinary, mem_subtrees_node]
  exact ⟨fun h ↦ ⟨h (node l cs) (Or.inl rfl), fun c hc u hu ↦ h u (Or.inr ⟨c, hc, hu⟩)⟩,
    by rintro ⟨hroot, hcs⟩ u (rfl | ⟨c, hc, hu⟩); exacts [hroot, hcs c hc u hu]⟩

@[simp] theorem isFullBinary_leaf (l : α) : (node l []).IsFullBinary := by
  simp [isFullBinary_node_iff]

@[simp] theorem isFullBinary_pair_iff (l : α) (c₁ c₂ : OrderedTree α) :
    (node l [c₁, c₂]).IsFullBinary ↔ c₁.IsFullBinary ∧ c₂.IsFullBinary := by
  simp [isFullBinary_node_iff]

@[simp] theorem not_isFullBinary_singleton (l : α) (c : OrderedTree α) :
    ¬ (node l [c]).IsFullBinary := by simp [isFullBinary_node_iff]

end MarkedAndFullBinary

end OrderedTree

namespace BinaryTree

/-- Canonical embedding of an unlabeled planar binary tree `BinaryTree Unit` (with `n` internal
nodes) as a full binary rooted ordered tree `OrderedTree Unit` (with `2n + 1` vertices and `2n`
edges), replacing `.nil` by leaves `.node () []` and binary nodes by `.node () [l', r']`. -/
def toOrderedFullTree : BinaryTree Unit → OrderedTree Unit
  | .nil => .node () []
  | .node _ l r => .node () [toOrderedFullTree l, toOrderedFullTree r]

/-- Definitional characterization of `BinaryTree.toOrderedFullTree`. -/
theorem toOrderedFullTree_def (b : BinaryTree Unit) :
    b.toOrderedFullTree = match b with
      | .nil => .node () []
      | .node _ l r => .node () [l.toOrderedFullTree, r.toOrderedFullTree] := by cases b <;> rfl

@[simp, grind =] theorem toOrderedFullTree_nil :
    (.nil : BinaryTree Unit).toOrderedFullTree = .node () [] := rfl

@[simp, grind =] theorem toOrderedFullTree_node (u : Unit) (l r : BinaryTree Unit) :
    (BinaryTree.node u l r).toOrderedFullTree =
      .node () [l.toOrderedFullTree, r.toOrderedFullTree] := rfl

/-- Every tree in the image of `BinaryTree.toOrderedFullTree` is full binary. -/
theorem isFullBinary_toOrderedFullTree (b : BinaryTree Unit) :
    b.toOrderedFullTree.IsFullBinary := by
  induction b using BinaryTree.unitRecOn with
  | base => simp
  | ind l r ihl ihr => simp [ihl, ihr]

/-- A planar binary tree `b` with `n` internal nodes realizes a full binary ordered tree with
`2 * n + 1` vertices. -/
@[simp, grind =]
theorem nodeCount_toOrderedFullTree (b : BinaryTree Unit) :
    b.toOrderedFullTree.nodeCount = 2 * b.numNodes + 1 := by
  induction b using BinaryTree.unitRecOn with
  | base => rfl
  | ind l r ihl ihr =>
    simp only [toOrderedFullTree_node, OrderedTree.nodeCount_node, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, ihl, ihr, numNodes]; omega

/-- A planar binary tree `b` with `n` internal nodes realizes a full binary ordered tree with
`2 * n` directed edges. -/
@[grind =]
theorem directedEdges_length_toOrderedFullTree (b : BinaryTree Unit) :
    b.toOrderedFullTree.directedEdges.length = 2 * b.numNodes := by
  rw [OrderedTree.directedEdges_length, nodeCount_toOrderedFullTree, Nat.add_sub_cancel]

end BinaryTree

namespace OrderedTree

/-- Projection extracting the underlying `BinaryTree Unit` of internal nodes from a full binary
ordered tree. -/
def ofFullBinary : OrderedTree Unit → BinaryTree Unit
  | .node _ [] => .nil
  | .node _ [l, r] => (ofFullBinary l) △ (ofFullBinary r)
  | .node _ _ => .nil

@[simp, grind =] theorem ofFullBinary_leaf : ofFullBinary (node () []) = .nil := rfl

@[simp, grind =] theorem ofFullBinary_pair (l r : OrderedTree Unit) :
    ofFullBinary (node () [l, r]) = (ofFullBinary l) △ (ofFullBinary r) := rfl

@[simp, grind =] theorem ofFullBinary_toOrderedFullTree (b : BinaryTree Unit) :
    ofFullBinary b.toOrderedFullTree = b := by
  induction b using BinaryTree.unitRecOn with
  | base => rfl
  | ind l r ihl ihr => simp [ihl, ihr]

/-- Reconstructing a full binary ordered tree from `ofFullBinary t` recovers `t`. -/
theorem toOrderedFullTree_ofFullBinary {t : OrderedTree Unit} (ht : t.IsFullBinary) :
    (ofFullBinary t).toOrderedFullTree = t := by
  induction t with | node u cs ih =>
    cases u
    obtain ⟨hlen, hcs⟩ := (isFullBinary_node_iff () cs).mp ht
    rcases hlen with h0 | h2
    · obtain rfl := List.eq_nil_of_length_eq_zero h0; rfl
    · rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | _⟩⟩ <;> simp at h2
      rw [ofFullBinary_pair, BinaryTree.toOrderedFullTree_node,
        ih c₁ List.mem_cons_self (hcs c₁ List.mem_cons_self),
        ih c₂ (List.mem_cons_of_mem c₁ List.mem_cons_self)
          (hcs c₂ (List.mem_cons_of_mem c₁ List.mem_cons_self))]

/-- Canonical equivalence between full binary unlabeled ordered trees and `BinaryTree Unit`. -/
def fullBinaryEquiv : {t : OrderedTree Unit // t.IsFullBinary} ≃ BinaryTree Unit where
  toFun t := ofFullBinary t.val
  invFun b := ⟨b.toOrderedFullTree, b.isFullBinary_toOrderedFullTree⟩
  left_inv t := Subtype.ext (toOrderedFullTree_ofFullBinary t.property)
  right_inv := ofFullBinary_toOrderedFullTree

@[simp, grind =] theorem fullBinaryEquiv_apply (t : {t : OrderedTree Unit // t.IsFullBinary}) :
    fullBinaryEquiv t = ofFullBinary t.val := rfl

@[simp, grind =] theorem fullBinaryEquiv_symm_apply (b : BinaryTree Unit) :
    (fullBinaryEquiv.symm b).val = b.toOrderedFullTree := rfl

end OrderedTree

/-! ### 3. Leftmost Path, Left-Edge Segment Decomposition, and Statistic `X(T)` -/

namespace BinaryTree

section LeftSpineAndSegments

variable {α : Type*}

/-- Edge length of the leftmost path from the root of a planar binary tree to its leftmost leaf. -/
def leftPathLength : BinaryTree α → ℕ
  | .nil => 0
  | .node _ l _ => 1 + l.leftPathLength

/-- Definitional characterization of `BinaryTree.leftPathLength`. -/
theorem leftPathLength_def (t : BinaryTree α) :
    t.leftPathLength = match t with | .nil => 0 | .node _ l _ => 1 + l.leftPathLength := by
  cases t <;> rfl

@[simp, grind =] theorem leftPathLength_nil : (.nil : BinaryTree α).leftPathLength = 0 := rfl

@[simp, grind =] theorem leftPathLength_node (a : α) (l r : BinaryTree α) :
    (node a l r).leftPathLength = 1 + l.leftPathLength := rfl

@[simp, grind =] theorem leftPathLength_eq_zero_iff {t : BinaryTree α} :
    t.leftPathLength = 0 ↔ t = .nil := by cases t <;> simp

@[simp, grind =] theorem leftPathLength_pos_iff {t : BinaryTree α} :
    0 < t.leftPathLength ↔ t ≠ .nil := by
  rw [Nat.pos_iff_ne_zero, ne_eq, leftPathLength_eq_zero_iff]

/-- The leftmost path length of a binary tree never exceeds its total internal node count. -/
theorem leftPathLength_le_numNodes (t : BinaryTree α) : t.leftPathLength ≤ t.numNodes := by
  induction t with
  | nil => rfl
  | node a l r ihl _ => simp only [leftPathLength_node, numNodes]; omega

/-- Top-to-bottom list of right child subtrees hanging off the leftmost spine of a binary tree. -/
def rightSubtreesAlongLeftSpine : BinaryTree α → List (BinaryTree α)
  | .nil => []
  | .node _ l r => r :: l.rightSubtreesAlongLeftSpine

/-- Definitional characterization of `BinaryTree.rightSubtreesAlongLeftSpine`. -/
theorem rightSubtreesAlongLeftSpine_def (t : BinaryTree α) :
    t.rightSubtreesAlongLeftSpine = match t with
      | .nil => []
      | .node _ l r => r :: l.rightSubtreesAlongLeftSpine := by cases t <;> rfl

@[simp, grind =] theorem rightSubtreesAlongLeftSpine_nil :
    (.nil : BinaryTree α).rightSubtreesAlongLeftSpine = [] := rfl

@[simp, grind =] theorem rightSubtreesAlongLeftSpine_node (a : α) (l r : BinaryTree α) :
    (node a l r).rightSubtreesAlongLeftSpine = r :: l.rightSubtreesAlongLeftSpine := rfl

/-- The number of right subtrees along the leftmost spine equals `t.leftPathLength`. -/
@[simp, grind =]
theorem length_rightSubtreesAlongLeftSpine (t : BinaryTree α) :
    t.rightSubtreesAlongLeftSpine.length = t.leftPathLength := by
  induction t with
  | nil => rfl
  | node a l r ihl _ => simp [ihl, Nat.add_comm]

/-- Partition of internal nodes into the leftmost spine and the right subtrees hanging off it. -/
theorem sum_numNodes_rightSubtreesAlongLeftSpine (t : BinaryTree α) :
    (t.rightSubtreesAlongLeftSpine.map numNodes).sum + t.leftPathLength = t.numNodes := by
  induction t with
  | nil => rfl
  | node a l r ihl _ =>
    simp only [rightSubtreesAlongLeftSpine_node, List.map_cons, List.sum_cons, leftPathLength_node,
      numNodes]; omega

/-- Reconstruction of an unlabeled planar binary tree from the top-to-bottom list of right subtrees
along its leftmost spine: `[]` gives `.nil` and `r :: rs` gives `(ofLeftSpine rs) △ r`. -/
def ofLeftSpine : List (BinaryTree Unit) → BinaryTree Unit
  | [] => .nil
  | r :: rs => (ofLeftSpine rs) △ r

/-- Definitional characterization of `BinaryTree.ofLeftSpine`. -/
theorem ofLeftSpine_def (rs : List (BinaryTree Unit)) :
    ofLeftSpine rs = match rs with | [] => .nil | r :: rs => (ofLeftSpine rs) △ r := by
  cases rs <;> rfl

@[simp, grind =] theorem ofLeftSpine_nil : ofLeftSpine [] = .nil := rfl

@[simp, grind =] theorem ofLeftSpine_cons (r : BinaryTree Unit) (rs : List (BinaryTree Unit)) :
    ofLeftSpine (r :: rs) = (ofLeftSpine rs) △ r := rfl

@[simp, grind =] theorem ofLeftSpine_rightSubtreesAlongLeftSpine (t : BinaryTree Unit) :
    ofLeftSpine t.rightSubtreesAlongLeftSpine = t := by
  induction t using BinaryTree.unitRecOn with
  | base => rfl
  | ind l r ihl _ => simp [ihl]

@[simp, grind =] theorem rightSubtreesAlongLeftSpine_ofLeftSpine (rs : List (BinaryTree Unit)) :
    (ofLeftSpine rs).rightSubtreesAlongLeftSpine = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [ih]

/-- Canonical equivalence decomposing an unlabeled planar binary tree into the list of right
subtrees hanging off its leftmost spine. -/
def leftSpineEquiv : BinaryTree Unit ≃ List (BinaryTree Unit) where
  toFun := rightSubtreesAlongLeftSpine
  invFun := ofLeftSpine
  left_inv := ofLeftSpine_rightSubtreesAlongLeftSpine
  right_inv := rightSubtreesAlongLeftSpine_ofLeftSpine

@[simp, grind =] theorem leftSpineEquiv_apply (t : BinaryTree Unit) :
    leftSpineEquiv t = t.rightSubtreesAlongLeftSpine := rfl

@[simp, grind =] theorem leftSpineEquiv_symm_apply (rs : List (BinaryTree Unit)) :
    leftSpineEquiv.symm rs = ofLeftSpine rs := rfl

/-- The leftmost path length of `ofLeftSpine rs` equals `rs.length`. -/
@[simp, grind =]
theorem leftPathLength_ofLeftSpine (rs : List (BinaryTree Unit)) :
    (ofLeftSpine rs).leftPathLength = rs.length := by
  rw [← length_rightSubtreesAlongLeftSpine, rightSubtreesAlongLeftSpine_ofLeftSpine]

/-- The internal node count of `ofLeftSpine rs` equals `rs.length + (rs.map numNodes).sum`. -/
@[simp, grind =]
theorem numNodes_ofLeftSpine (rs : List (BinaryTree Unit)) :
    (ofLeftSpine rs).numNodes = rs.length + (rs.map numNodes).sum := by
  rw [← sum_numNodes_rightSubtreesAlongLeftSpine (ofLeftSpine rs),
    rightSubtreesAlongLeftSpine_ofLeftSpine, leftPathLength_ofLeftSpine, Nat.add_comm]

/-- Auxiliary traversal accumulating the current maximal left-edge segment length `acc` while
deleting all right edges of a planar binary tree. -/
def leftEdgeSegmentsFrom : ℕ → BinaryTree α → List ℕ
  | acc, .nil => if acc = 0 then [] else [acc]
  | acc, .node _ l r => leftEdgeSegmentsFrom (acc + 1) l ++ leftEdgeSegmentsFrom 0 r

/-- List of positive edge lengths $\ell_1, \dots, \ell_t$ of the maximal left-edge paths obtained
by deleting all right edges of a planar binary tree `t`. -/
def leftEdgeSegments (t : BinaryTree α) : List ℕ := leftEdgeSegmentsFrom 0 t

/-- Definitional characterization of `BinaryTree.leftEdgeSegments`. -/
theorem leftEdgeSegments_def (t : BinaryTree α) : t.leftEdgeSegments = leftEdgeSegmentsFrom 0 t :=
  rfl

@[simp, grind =] theorem leftEdgeSegmentsFrom_zero_nil :
    leftEdgeSegmentsFrom 0 (.nil : BinaryTree α) = [] := rfl

@[simp, grind =] theorem leftEdgeSegmentsFrom_succ_nil (acc : ℕ) :
    leftEdgeSegmentsFrom (acc + 1) (.nil : BinaryTree α) = [acc + 1] := rfl

@[simp, grind =] theorem leftEdgeSegmentsFrom_node (acc : ℕ) (a : α) (l r : BinaryTree α) :
    leftEdgeSegmentsFrom acc (node a l r) =
      leftEdgeSegmentsFrom (acc + 1) l ++ leftEdgeSegmentsFrom 0 r := rfl

@[simp, grind =] theorem leftEdgeSegments_nil : (.nil : BinaryTree α).leftEdgeSegments = [] := rfl

/-- Explicit left-spine unfolding of `leftEdgeSegmentsFrom (acc + 1) t`: the initial maximal
left-edge segment has length `acc + 1 + t.leftPathLength`, followed by the left-edge segments of
all right subtrees along the leftmost spine (in bottom-to-top left-spine order). -/
theorem leftEdgeSegmentsFrom_succ (acc : ℕ) (t : BinaryTree α) :
    leftEdgeSegmentsFrom (acc + 1) t =
      (acc + 1 + t.leftPathLength) ::
        (t.rightSubtreesAlongLeftSpine.reverse.flatMap leftEdgeSegments) := by
  induction t generalizing acc with
  | nil => simp
  | node a l r ihl _ =>
    rw [leftEdgeSegmentsFrom_node, ihl (acc + 1), rightSubtreesAlongLeftSpine_node,
      List.reverse_cons, List.flatMap_append, List.flatMap_singleton, ← leftEdgeSegments_def,
      leftPathLength_node, List.cons_append]
    congr 1; omega

/-- Unfolding of `leftEdgeSegments` at a binary node `(node a l r)`. -/
theorem leftEdgeSegments_node (a : α) (l r : BinaryTree α) :
    (node a l r).leftEdgeSegments =
      (1 + l.leftPathLength) ::
        (l.rightSubtreesAlongLeftSpine.reverse.flatMap leftEdgeSegments ++ r.leftEdgeSegments) := by
  rw [leftEdgeSegments_def, leftEdgeSegmentsFrom_node, leftEdgeSegmentsFrom_succ 0 l,
    ← leftEdgeSegments_def r, Nat.zero_add, List.cons_append]

/-- Every maximal left-edge segment in `t.leftEdgeSegments` has strictly positive length. -/
theorem pos_of_mem_leftEdgeSegments {t : BinaryTree α} :
    ∀ {ℓ : ℕ}, ℓ ∈ t.leftEdgeSegments → 0 < ℓ := by
  suffices h : ∀ (acc : ℕ) (u : BinaryTree α) {ℓ : ℕ},
      ℓ ∈ leftEdgeSegmentsFrom acc u → 0 < ℓ from fun {ℓ} hℓ ↦ h 0 t hℓ
  intro acc u
  induction u generalizing acc with
  | nil =>
    intro ℓ hℓ
    by_cases hacc : acc = 0
    · subst hacc; simp at hℓ
    · simp only [leftEdgeSegmentsFrom, hacc, ↓reduceIte, List.mem_singleton] at hℓ; omega
  | node a l r ihl ihr =>
    intro ℓ hℓ
    rw [leftEdgeSegmentsFrom_node, List.mem_append] at hℓ
    exact hℓ.elim (ihl (acc + 1)) (ihr 0)

private theorem sum_leftEdgeSegmentsFrom (acc : ℕ) (t : BinaryTree α) :
    (leftEdgeSegmentsFrom acc t).sum = acc + t.numNodes := by
  induction t generalizing acc with
  | nil => by_cases hacc : acc = 0 <;> simp [leftEdgeSegmentsFrom, hacc]
  | node a l r ihl ihr =>
    rw [leftEdgeSegmentsFrom_node, List.sum_append, ihl (acc + 1), ihr 0, numNodes]; omega

/-- The lengths of the maximal left-edge segments of `t` sum to `t.numNodes` (equivalently, to the
`n` left edges of the corresponding `2n`-edge full binary tree). -/
@[simp, grind =]
theorem sum_leftEdgeSegments (t : BinaryTree α) : t.leftEdgeSegments.sum = t.numNodes := by
  simpa [leftEdgeSegments_def] using sum_leftEdgeSegmentsFrom 0 t

/-- The left-edge segment half-sum statistic $X(T) = \sum_{i=1}^t \lfloor \ell_i / 2 \rfloor$ on a
planar binary tree `t`, summing floor-halves of all maximal left-edge path lengths. -/
def leftSegmentHalfSum (t : BinaryTree α) : ℕ := (t.leftEdgeSegments.map (· / 2)).sum

/-- Definitional characterization of `BinaryTree.leftSegmentHalfSum`. -/
theorem leftSegmentHalfSum_def (t : BinaryTree α) :
    t.leftSegmentHalfSum = (t.leftEdgeSegments.map (· / 2)).sum := rfl

@[simp, grind =] theorem leftSegmentHalfSum_nil :
    (.nil : BinaryTree α).leftSegmentHalfSum = 0 := rfl

private theorem sum_map_div_two_flatMap_leftEdgeSegments :
    ∀ rs : List (BinaryTree α),
      ((rs.flatMap leftEdgeSegments).map (· / 2)).sum = (rs.map leftSegmentHalfSum).sum
  | [] => rfl
  | r :: rs => by
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      leftSegmentHalfSum_def, sum_map_div_two_flatMap_leftEdgeSegments rs]

/-- Left-spine decomposition of $X(T)$: `t.leftSegmentHalfSum` equals `t.leftPathLength / 2` plus
the sum of `leftSegmentHalfSum` over all right subtrees hanging off the leftmost spine. -/
theorem leftSegmentHalfSum_eq_div_two_add_sum (t : BinaryTree α) :
    t.leftSegmentHalfSum =
      t.leftPathLength / 2 + (t.rightSubtreesAlongLeftSpine.map leftSegmentHalfSum).sum := by
  cases t with
  | nil => simp
  | node a l r =>
    rw [leftSegmentHalfSum_def, leftEdgeSegments_node, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, sum_map_div_two_flatMap_leftEdgeSegments,
      List.map_reverse, List.sum_reverse, ← leftSegmentHalfSum_def r,
      rightSubtreesAlongLeftSpine_node, List.map_cons, List.sum_cons, leftPathLength_node]; omega

/-- Left-spine reconstruction formula for $X(T)$ on `BinaryTree Unit`. -/
theorem leftSegmentHalfSum_ofLeftSpine (rs : List (BinaryTree Unit)) :
    (ofLeftSpine rs).leftSegmentHalfSum =
      rs.length / 2 + (rs.map leftSegmentHalfSum).sum := by
  rw [leftSegmentHalfSum_eq_div_two_add_sum, leftPathLength_ofLeftSpine,
    rightSubtreesAlongLeftSpine_ofLeftSpine]

/-- Node-parity recursion for $X(T)$ in terms of `Odd l.leftPathLength`: extending the leftmost
path of `l` by one edge increments $\lfloor \ell_1 / 2 \rfloor$ by `1` iff `l.leftPathLength` is
odd. -/
theorem leftSegmentHalfSum_node (a : α) (l r : BinaryTree α) :
    (node a l r).leftSegmentHalfSum =
      l.leftSegmentHalfSum + (if Odd l.leftPathLength then 1 else 0) + r.leftSegmentHalfSum := by
  have hdiv : (1 + l.leftPathLength) / 2 =
      l.leftPathLength / 2 + if Odd l.leftPathLength then 1 else 0 := by
    split_ifs with hodd
    · rcases hodd with ⟨k, hk⟩; omega
    · rcases Nat.not_odd_iff_even.mp hodd with ⟨k, hk⟩; omega
  rw [leftSegmentHalfSum_eq_div_two_add_sum (node a l r),
    leftSegmentHalfSum_eq_div_two_add_sum l, leftPathLength_node, rightSubtreesAlongLeftSpine_node,
    List.map_cons, List.sum_cons, hdiv]; omega

/-- Equivalent node-parity recursion for $X(T)$ in terms of `Even (node a l r).leftPathLength`:
$X(T_L \, n \, T_R) = X(T_L) + X(T_R)$ when `(node a l r).leftPathLength` is odd, and
$X(T_L) + 1 + X(T_R)$ when `(node a l r).leftPathLength` is even. -/
theorem leftSegmentHalfSum_node_even (a : α) (l r : BinaryTree α) :
    (node a l r).leftSegmentHalfSum =
      l.leftSegmentHalfSum +
        (if Even (node a l r).leftPathLength then 1 else 0) + r.leftSegmentHalfSum := by
  have hpar : Even (node a l r).leftPathLength ↔ Odd l.leftPathLength := by
    rw [leftPathLength_node, Nat.add_comm, Nat.even_add_one, Nat.not_even_iff_odd]
  simp only [leftSegmentHalfSum_node, hpar]

end LeftSpineAndSegments

end BinaryTree

/-! ### 4. Self-Contained Non-Vacuity Witnesses -/

namespace OrderedTree

/-- Non-vacuity witness: there exists a `2`-edge unlabeled rooted plane tree with `1` marked
internal vertex (`node () [node () [node () []]]`). -/
theorem exists_markedCount_pos :
    ∃ t : OrderedTree Unit, t.directedEdges.length = 2 ∧ t.markedCount = 1 :=
  ⟨node () [node () [node () []]], by decide⟩

end OrderedTree

namespace BinaryTree

/-- Non-vacuity witness: there exists a `2`-node planar binary tree with left-edge segment `[2]`
and `leftSegmentHalfSum = 1` (`(.nil △ .nil) △ .nil`). -/
theorem exists_leftSegmentHalfSum_pos :
    ∃ b : BinaryTree Unit,
      b.numNodes = 2 ∧ b.leftEdgeSegments = [2] ∧ b.leftSegmentHalfSum = 1 :=
  ⟨(.nil △ .nil) △ .nil, by decide⟩

end BinaryTree

end
