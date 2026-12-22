module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sum

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Full Binary Trees and Multiplicative Path Weights

Paper-independent combinatorial infrastructure for finite full binary trees
(`MeasureTheory.DyadicTree`), indexing node, non-leaf, and leaf sets, subtree relations, and
multiplicative path weights:

* **Finite full binary trees (`MeasureTheory.DyadicTree`)**: inductive binary trees with canonical
  depth-$n$ complete trees `MeasureTheory.DyadicTree.complete`, total node indices
  `MeasureTheory.DyadicTree.Node`, internal split indices `MeasureTheory.DyadicTree.NonLeaf`,
  leaf indices `MeasureTheory.DyadicTree.Leaf`, `Fintype` instances, and cardinality formulas
  $2^n - 1$ and $2^n$.
* **Subtree order and leaf partitions**: child and embedding maps (`NonLeaf.toNode`,
  `NonLeaf.leftChild`, `NonLeaf.rightChild`, `NonLeaf.child`, `Leaf.toNode`), node and leaf
  depths (`Node.depth`, `Leaf.depth`), decidable subtree relation `Node.IsDescendant`, and subtree
  leaf finsets `Node.subtreeLeaves`.
* **Multiplicative path weights**: branch sign `DyadicTree.branchSign`, cumulative path weights
  `DyadicTree.nodeWeight` with $w_a(u) = 2^{-d(u)} \prod_j (1 + \sigma_j a_{S_j})$, leaf density
  factors `DyadicTree.leafDensityFactor`, leaf summation identity
  `DyadicTree.sum_leafDensityFactor_subtreeLeaves`, and exact zero-weight ancestor characterization
  `DyadicTree.nodeWeight_eq_zero_iff`.

## Main declarations

* `MeasureTheory.DyadicTree`, `MeasureTheory.DyadicTree.complete`,
  `MeasureTheory.DyadicTree.Node`, `MeasureTheory.DyadicTree.NonLeaf`,
  `MeasureTheory.DyadicTree.Leaf`.
* `MeasureTheory.DyadicTree.card_nonLeaf_complete`, `MeasureTheory.DyadicTree.card_leaf_complete`.
* `MeasureTheory.DyadicTree.NonLeaf.toNode`, `MeasureTheory.DyadicTree.NonLeaf.leftChild`,
  `MeasureTheory.DyadicTree.NonLeaf.rightChild`, `MeasureTheory.DyadicTree.NonLeaf.child`,
  `MeasureTheory.DyadicTree.Leaf.toNode`.
* `MeasureTheory.DyadicTree.Node.depth`, `MeasureTheory.DyadicTree.Leaf.depth`,
  `MeasureTheory.DyadicTree.Node.IsDescendant`, `MeasureTheory.DyadicTree.Node.subtreeLeaves`.
* `MeasureTheory.DyadicTree.branchSign`, `MeasureTheory.DyadicTree.nodeWeight`,
  `MeasureTheory.DyadicTree.leafDensityFactor`,
  `MeasureTheory.DyadicTree.sum_leafDensityFactor_subtreeLeaves`,
  `MeasureTheory.DyadicTree.nodeWeight_eq_zero_iff`.

## References

* Patricia Medina, *Integrating Product Coefficients for Improved 3D LiDAR Data Classification*,
  arXiv:2503.11943 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace MeasureTheory

/-- A finite full binary tree, with leaves representing minimal cells and internal nodes
representing binary splits. -/
inductive DyadicTree : Type
  | leaf : DyadicTree
  | node : DyadicTree → DyadicTree → DyadicTree
  deriving DecidableEq, Repr

namespace DyadicTree

/-- The complete binary tree of uniform depth $n$. -/
@[expose] def complete : ℕ → DyadicTree
  | 0 => .leaf
  | n + 1 => .node (complete n) (complete n)

@[simp] theorem complete_zero : complete 0 = .leaf := rfl

@[simp] theorem complete_succ (n : ℕ) : complete (n + 1) = .node (complete n) (complete n) := rfl

/-- All nodes in a finite full binary tree `t`. -/
inductive Node : DyadicTree → Type
  | root {t : DyadicTree} : Node t
  | left {l r : DyadicTree} : Node l → Node (.node l r)
  | right {l r : DyadicTree} : Node r → Node (.node l r)
  deriving DecidableEq

/-- All internal (non-leaf) nodes in a finite full binary tree `t`. -/
inductive NonLeaf : DyadicTree → Type
  | root {l r : DyadicTree} : NonLeaf (.node l r)
  | left {l r : DyadicTree} : NonLeaf l → NonLeaf (.node l r)
  | right {l r : DyadicTree} : NonLeaf r → NonLeaf (.node l r)
  deriving DecidableEq

/-- All leaf nodes in a finite full binary tree `t`. -/
inductive Leaf : DyadicTree → Type
  | leaf : Leaf .leaf
  | left {l r : DyadicTree} : Leaf l → Leaf (.node l r)
  | right {l r : DyadicTree} : Leaf r → Leaf (.node l r)
  deriving DecidableEq

private def nonLeafBranchEquiv (l r : DyadicTree) :
    NonLeaf (.node l r) ≃ Unit ⊕ NonLeaf l ⊕ NonLeaf r where
  toFun
    | .root => Sum.inl ()
    | .left s => Sum.inr (Sum.inl s)
    | .right s => Sum.inr (Sum.inr s)
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl s) => .left s
    | Sum.inr (Sum.inr s) => .right s
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with ⟨⟩ | s | s <;> rfl

private def leafBranchEquiv (l r : DyadicTree) : Leaf (.node l r) ≃ Leaf l ⊕ Leaf r where
  toFun
    | .left v => Sum.inl v
    | .right v => Sum.inr v
  invFun
    | Sum.inl v => .left v
    | Sum.inr v => .right v
  left_inv v := by cases v <;> rfl
  right_inv v := by rcases v with v | v <;> rfl

/-- `NonLeaf .leaf` is empty. -/
instance instIsEmptyNonLeafLeaf : IsEmpty (NonLeaf .leaf) :=
  ⟨fun s ↦ by cases s⟩

/-- Finite type instance for `DyadicTree.Node t`. -/
instance instFintypeNode : ∀ t : DyadicTree, Fintype (Node t)
  | .leaf => Fintype.ofEquiv Unit
      { toFun := fun _ ↦ .root
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ by cases u; rfl }
  | .node l r =>
      let _ := instFintypeNode l
      let _ := instFintypeNode r
      Fintype.ofEquiv (Unit ⊕ Node l ⊕ Node r)
        { toFun := fun
            | Sum.inl () => .root
            | Sum.inr (Sum.inl u) => .left u
            | Sum.inr (Sum.inr u) => .right u
          invFun := fun
            | .root => Sum.inl ()
            | .left u => Sum.inr (Sum.inl u)
            | .right u => Sum.inr (Sum.inr u)
          left_inv := fun s ↦ by rcases s with ⟨⟩ | u | u <;> rfl
          right_inv := fun u ↦ by cases u <;> rfl }

/-- Finite type instance for `DyadicTree.NonLeaf t`. -/
instance instFintypeNonLeaf : ∀ t : DyadicTree, Fintype (NonLeaf t)
  | .leaf => Fintype.ofEquiv Empty
      { toFun := Empty.elim
        invFun := fun s ↦ by cases s
        left_inv := fun e ↦ by cases e
        right_inv := fun s ↦ by cases s }
  | .node l r =>
      let _ := instFintypeNonLeaf l
      let _ := instFintypeNonLeaf r
      Fintype.ofEquiv (Unit ⊕ NonLeaf l ⊕ NonLeaf r)
        { toFun := fun
            | Sum.inl () => .root
            | Sum.inr (Sum.inl s) => .left s
            | Sum.inr (Sum.inr s) => .right s
          invFun := fun
            | .root => Sum.inl ()
            | .left s => Sum.inr (Sum.inl s)
            | .right s => Sum.inr (Sum.inr s)
          left_inv := fun s ↦ by rcases s with ⟨⟩ | s | s <;> rfl
          right_inv := fun s ↦ by cases s <;> rfl }

/-- Finite type instance for `DyadicTree.Leaf t`. -/
instance instFintypeLeaf : ∀ t : DyadicTree, Fintype (Leaf t)
  | .leaf => Fintype.ofEquiv Unit
      { toFun := fun _ ↦ .leaf
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun v ↦ by cases v; rfl }
  | .node l r =>
      let _ := instFintypeLeaf l
      let _ := instFintypeLeaf r
      Fintype.ofEquiv (Leaf l ⊕ Leaf r)
        { toFun := fun
            | Sum.inl v => .left v
            | Sum.inr v => .right v
          invFun := fun
            | .left v => Sum.inl v
            | .right v => Sum.inr v
          left_inv := fun v ↦ by rcases v with v | v <;> rfl
          right_inv := fun v ↦ by cases v <;> rfl }

/-- Split a product over `NonLeaf (.node l r)` into the root factor and left/right subtrees. -/
theorem prod_nonLeaf {β : Type*} [CommMonoid β] {l r : DyadicTree}
    (f : NonLeaf (.node l r) → β) :
    (∏ s : NonLeaf (.node l r), f s) =
      f .root * (∏ sl : NonLeaf l, f (.left sl)) * (∏ sr : NonLeaf r, f (.right sr)) := by
  rw [Fintype.prod_equiv (nonLeafBranchEquiv l r) f
    (fun s ↦ match s with
      | Sum.inl () => f .root
      | Sum.inr (Sum.inl sl) => f (.left sl)
      | Sum.inr (Sum.inr sr) => f (.right sr))
    (fun s ↦ by cases s <;> rfl)]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique, mul_assoc]

/-- Split a sum over `Leaf (.node l r)` into left and right subtree sums. -/
theorem sum_leaf {β : Type*} [AddCommMonoid β] {l r : DyadicTree}
    (f : Leaf (.node l r) → β) :
    (∑ v : Leaf (.node l r), f v) =
      (∑ vl : Leaf l, f (.left vl)) + (∑ vr : Leaf r, f (.right vr)) := by
  rw [Fintype.sum_equiv (leafBranchEquiv l r) f
    (fun s ↦ match s with
      | Sum.inl vl => f (.left vl)
      | Sum.inr vr => f (.right vr))
    (fun v ↦ by cases v <;> rfl)]
  exact Fintype.sum_sum_type _

/-- Number of non-leaf nodes in a complete binary tree of depth $n$ is $2^n - 1$. -/
@[simp] theorem card_nonLeaf_complete (n : ℕ) :
    Fintype.card (NonLeaf (complete n)) = 2 ^ n - 1 := by
  induction n with
  | zero =>
    rw [complete_zero]
    exact Fintype.card_eq_zero_iff.mpr ⟨fun s ↦ by cases s⟩
  | succ n ih =>
    rw [complete_succ, Fintype.card_congr (nonLeafBranchEquiv (complete n) (complete n)),
      Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, ih, pow_succ']
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-- Number of leaf nodes in a complete binary tree of depth $n$ is $2^n$. -/
@[simp] theorem card_leaf_complete (n : ℕ) :
    Fintype.card (Leaf (complete n)) = 2 ^ n := by
  induction n with
  | zero =>
    rw [complete_zero, pow_zero, Fintype.card_eq_one_iff]
    exact ⟨.leaf, fun v ↦ by cases v; rfl⟩
  | succ n ih =>
    rw [complete_succ, Fintype.card_congr (leafBranchEquiv (complete n) (complete n)),
      Fintype.card_sum, ih, pow_succ']
    omega

/-- Embed an internal node into `Node t`. -/
@[expose] def NonLeaf.toNode : {t : DyadicTree} → NonLeaf t → Node t
  | .node _ _, .root => .root
  | .node _ _, .left s => .left s.toNode
  | .node _ _, .right s => .right s.toNode

@[simp] theorem NonLeaf.toNode_root {l r : DyadicTree} :
    (NonLeaf.root (l := l) (r := r)).toNode = .root := rfl

@[simp] theorem NonLeaf.toNode_left {l r : DyadicTree} (s : NonLeaf l) :
    (NonLeaf.left (r := r) s).toNode = .left s.toNode := rfl

@[simp] theorem NonLeaf.toNode_right {l r : DyadicTree} (s : NonLeaf r) :
    (NonLeaf.right (l := l) s).toNode = .right s.toNode := rfl

/-- Left child of an internal node. -/
@[expose] def NonLeaf.leftChild : {t : DyadicTree} → NonLeaf t → Node t
  | .node _ _, .root => .left .root
  | .node _ _, .left s => .left s.leftChild
  | .node _ _, .right s => .right s.leftChild

@[simp] theorem NonLeaf.leftChild_root {l r : DyadicTree} :
    (NonLeaf.root (l := l) (r := r)).leftChild = .left .root := rfl

@[simp] theorem NonLeaf.leftChild_left {l r : DyadicTree} (s : NonLeaf l) :
    (NonLeaf.left (r := r) s).leftChild = .left s.leftChild := rfl

@[simp] theorem NonLeaf.leftChild_right {l r : DyadicTree} (s : NonLeaf r) :
    (NonLeaf.right (l := l) s).leftChild = .right s.leftChild := rfl

/-- Right child of an internal node. -/
@[expose] def NonLeaf.rightChild : {t : DyadicTree} → NonLeaf t → Node t
  | .node _ _, .root => .right .root
  | .node _ _, .left s => .left s.rightChild
  | .node _ _, .right s => .right s.rightChild

@[simp] theorem NonLeaf.rightChild_root {l r : DyadicTree} :
    (NonLeaf.root (l := l) (r := r)).rightChild = .right .root := rfl

@[simp] theorem NonLeaf.rightChild_left {l r : DyadicTree} (s : NonLeaf l) :
    (NonLeaf.left (r := r) s).rightChild = .left s.rightChild := rfl

@[simp] theorem NonLeaf.rightChild_right {l r : DyadicTree} (s : NonLeaf r) :
    (NonLeaf.right (l := l) s).rightChild = .right s.rightChild := rfl

/-- Child node in direction $b \in \mathrm{Bool}$ (`false` for left, `true` for right). -/
@[expose] def NonLeaf.child {t : DyadicTree} (s : NonLeaf t) (b : Bool) : Node t :=
  if b then s.rightChild else s.leftChild

@[simp] theorem NonLeaf.child_false {t : DyadicTree} (s : NonLeaf t) :
    s.child false = s.leftChild := rfl

@[simp] theorem NonLeaf.child_true {t : DyadicTree} (s : NonLeaf t) :
    s.child true = s.rightChild := rfl

/-- Embed a leaf node into `Node t`. -/
@[expose] def Leaf.toNode : {t : DyadicTree} → Leaf t → Node t
  | .leaf, .leaf => .root
  | .node _ _, .left v => .left v.toNode
  | .node _ _, .right v => .right v.toNode

@[simp] theorem Leaf.toNode_leaf : Leaf.leaf.toNode = Node.root := rfl

@[simp] theorem Leaf.toNode_left {l r : DyadicTree} (v : Leaf l) :
    (Leaf.left (r := r) v).toNode = .left v.toNode := rfl

@[simp] theorem Leaf.toNode_right {l r : DyadicTree} (v : Leaf r) :
    (Leaf.right (l := l) v).toNode = .right v.toNode := rfl

/-- Depth of a node below the root. -/
@[expose] def Node.depth : {t : DyadicTree} → Node t → ℕ
  | _, .root => 0
  | .node _ _, .left u => u.depth + 1
  | .node _ _, .right u => u.depth + 1

@[simp] theorem Node.depth_root {t : DyadicTree} : (Node.root (t := t)).depth = 0 := rfl

@[simp] theorem Node.depth_left {l r : DyadicTree} (u : Node l) :
    (Node.left (r := r) u).depth = u.depth + 1 := rfl

@[simp] theorem Node.depth_right {l r : DyadicTree} (u : Node r) :
    (Node.right (l := l) u).depth = u.depth + 1 := rfl

/-- Depth of a leaf below the root. -/
@[expose] def Leaf.depth : {t : DyadicTree} → Leaf t → ℕ
  | .leaf, .leaf => 0
  | .node _ _, .left v => v.depth + 1
  | .node _ _, .right v => v.depth + 1

@[simp] theorem Leaf.depth_leaf : Leaf.leaf.depth = 0 := rfl

@[simp] theorem Leaf.depth_left {l r : DyadicTree} (v : Leaf l) :
    (Leaf.left (r := r) v).depth = v.depth + 1 := rfl

@[simp] theorem Leaf.depth_right {l r : DyadicTree} (v : Leaf r) :
    (Leaf.right (l := l) v).depth = v.depth + 1 := rfl

@[simp] theorem Leaf.toNode_depth : {t : DyadicTree} → (v : Leaf t) → v.toNode.depth = v.depth
  | .leaf, .leaf => rfl
  | .node _ _, .left v => congrArg Nat.succ v.toNode_depth
  | .node _ _, .right v => congrArg Nat.succ v.toNode_depth

/-- Predicate `u.IsDescendant w` stating that node `w` lies in the subtree rooted at node `u`. -/
@[expose] def Node.IsDescendant : {t : DyadicTree} → Node t → Node t → Prop
  | _, .root, _ => True
  | .node _ _, .left u, .left w => u.IsDescendant w
  | .node _ _, .right u, .right w => u.IsDescendant w
  | _, _, _ => False

/-- Decidability instance for `DyadicTree.Node.IsDescendant`. -/
instance instDecidableIsDescendant :
    ∀ {t : DyadicTree} (u w : Node t), Decidable (u.IsDescendant w)
  | _, .root, _ => isTrue trivial
  | .node _ _, .left u, .left w => instDecidableIsDescendant u w
  | .node _ _, .right u, .right w => instDecidableIsDescendant u w
  | .node _ _, .left _, .root => isFalse id
  | .node _ _, .left _, .right _ => isFalse id
  | .node _ _, .right _, .root => isFalse id
  | .node _ _, .right _, .left _ => isFalse id

@[simp] theorem Node.isDescendant_root {t : DyadicTree} (w : Node t) :
    (Node.root (t := t)).IsDescendant w := by
  cases t <;> trivial

@[simp] theorem Node.isDescendant_left_left {l r : DyadicTree} (u w : Node l) :
    (Node.left (r := r) u).IsDescendant (.left w) ↔ u.IsDescendant w := Iff.rfl

@[simp] theorem Node.isDescendant_right_right {l r : DyadicTree} (u w : Node r) :
    (Node.right (l := l) u).IsDescendant (.right w) ↔ u.IsDescendant w := Iff.rfl

@[simp] theorem Node.not_isDescendant_left_right {l r : DyadicTree} (u : Node l) (w : Node r) :
    ¬ (Node.left (r := r) u).IsDescendant (.right w) := id

@[simp] theorem Node.not_isDescendant_right_left {l r : DyadicTree} (u : Node r) (w : Node l) :
    ¬ (Node.right (l := l) u).IsDescendant (.left w) := id

@[simp] theorem Node.not_isDescendant_left_root {l r : DyadicTree} (u : Node l) :
    ¬ (Node.left (r := r) u).IsDescendant .root := id

@[simp] theorem Node.not_isDescendant_right_root {l r : DyadicTree} (u : Node r) :
    ¬ (Node.right (l := l) u).IsDescendant .root := id

/-- Reflexivity of `DyadicTree.Node.IsDescendant`. -/
theorem Node.isDescendant_refl : ∀ {t : DyadicTree} (u : Node t), u.IsDescendant u
  | _, .root => isDescendant_root .root
  | .node _ _, .left u => isDescendant_refl u
  | .node _ _, .right u => isDescendant_refl u

/-- Transitivity of `DyadicTree.Node.IsDescendant`. -/
theorem Node.isDescendant_trans {t : DyadicTree} {u v w : Node t}
    (huv : u.IsDescendant v) (hvw : v.IsDescendant w) : u.IsDescendant w := by
  induction u with
  | root => exact isDescendant_root w
  | @left l r u ih =>
    cases v with
    | root => exact False.elim huv
    | right _ => exact False.elim huv
    | left v =>
      cases w with
      | root => exact False.elim hvw
      | right _ => exact False.elim hvw
      | left w => exact ih huv hvw
  | @right l r u ih =>
    cases v with
    | root => exact False.elim huv
    | left _ => exact False.elim huv
    | right v =>
      cases w with
      | root => exact False.elim hvw
      | left _ => exact False.elim hvw
      | right w => exact ih huv hvw

/-- The finite set of leaf nodes lying in the subtree rooted at node `u`. -/
def Node.subtreeLeaves {t : DyadicTree} (u : Node t) : Finset (Leaf t) :=
  Finset.univ.filter fun v : Leaf t ↦ u.IsDescendant v.toNode

@[simp, grind =] theorem Node.mem_subtreeLeaves {t : DyadicTree} {u : Node t} {v : Leaf t} :
    v ∈ u.subtreeLeaves ↔ u.IsDescendant v.toNode := by
  simp [Node.subtreeLeaves]

@[simp] theorem Node.subtreeLeaves_root (t : DyadicTree) :
    (Node.root (t := t)).subtreeLeaves = Finset.univ := by
  ext v
  simp

/-- Injectivity of `DyadicTree.Leaf.left`. -/
theorem Leaf.left_injective {l r : DyadicTree} :
    Function.Injective (Leaf.left (l := l) (r := r)) := by
  intro a b h; cases h; rfl

/-- Injectivity of `DyadicTree.Leaf.right`. -/
theorem Leaf.right_injective {l r : DyadicTree} :
    Function.Injective (Leaf.right (l := l) (r := r)) := by
  intro a b h; cases h; rfl

/-- Subtree leaves of a left child node `.left u` are the image of `u.subtreeLeaves` under
`Leaf.left`. -/
theorem Node.subtreeLeaves_left {l r : DyadicTree} (u : Node l) :
    (Node.left (r := r) u).subtreeLeaves =
      u.subtreeLeaves.map ⟨Leaf.left, Leaf.left_injective⟩ := by
  ext v
  cases v <;> simp

/-- Subtree leaves of a right child node `.right u` are the image of `u.subtreeLeaves` under
`Leaf.right`. -/
theorem Node.subtreeLeaves_right {l r : DyadicTree} (u : Node r) :
    (Node.right (l := l) u).subtreeLeaves =
      u.subtreeLeaves.map ⟨Leaf.right, Leaf.right_injective⟩ := by
  ext v
  cases v <;> simp

/-- The subtree of a leaf node contains only that leaf. -/
theorem Leaf.subtreeLeaves_toNode : ∀ {t : DyadicTree} (v : Leaf t), v.toNode.subtreeLeaves = {v}
  | .leaf, .leaf => by
    ext w
    cases w
    simp
  | .node _ _, .left v => by
    rw [Leaf.toNode_left, Node.subtreeLeaves_left, Leaf.subtreeLeaves_toNode v,
      Finset.map_singleton]
    rfl
  | .node _ _, .right v => by
    rw [Leaf.toNode_right, Node.subtreeLeaves_right, Leaf.subtreeLeaves_toNode v,
      Finset.map_singleton]
    rfl

/-- Subtree leaf containment from the descendant relation `u.IsDescendant w`. -/
theorem Node.subtreeLeaves_subset_of_isDescendant {t : DyadicTree} {u w : Node t}
    (h : u.IsDescendant w) : w.subtreeLeaves ⊆ u.subtreeLeaves := by
  intro v hv
  rw [Node.mem_subtreeLeaves] at hv ⊢
  exact Node.isDescendant_trans h hv

private lemma disjoint_map_left {l : DyadicTree} (r : DyadicTree) {A B : Finset (Leaf l)}
    (h : Disjoint A B) :
    Disjoint
      (A.map ⟨Leaf.left (r := r), Leaf.left_injective⟩)
      (B.map ⟨Leaf.left (r := r), Leaf.left_injective⟩) := by
  rw [Finset.disjoint_left]
  intro v hvA hvB
  rw [Finset.mem_map] at hvA hvB
  rcases hvA with ⟨a, ha, rfl⟩
  rcases hvB with ⟨b, hb, hEq⟩
  have heq : b = a := by cases hEq; rfl
  exact Finset.disjoint_left.mp h ha (heq ▸ hb)

private lemma disjoint_map_right (l : DyadicTree) {r : DyadicTree} {A B : Finset (Leaf r)}
    (h : Disjoint A B) :
    Disjoint
      (A.map ⟨Leaf.right (l := l), Leaf.right_injective⟩)
      (B.map ⟨Leaf.right (l := l), Leaf.right_injective⟩) := by
  rw [Finset.disjoint_left]
  intro v hvA hvB
  rw [Finset.mem_map] at hvA hvB
  rcases hvA with ⟨a, ha, rfl⟩
  rcases hvB with ⟨b, hb, hEq⟩
  have heq : b = a := by cases hEq; rfl
  exact Finset.disjoint_left.mp h ha (heq ▸ hb)

/-- Left and right child subtrees of an internal node have disjoint leaf sets. -/
theorem NonLeaf.disjoint_subtreeLeaves_leftChild_rightChild :
    ∀ {t : DyadicTree} (s : NonLeaf t),
      Disjoint s.leftChild.subtreeLeaves s.rightChild.subtreeLeaves
  | .node _ _, .root => by
    rw [Finset.disjoint_left]
    intro v hL hR
    cases v <;> simp_all
  | .node _ r, .left s => by
    rw [NonLeaf.leftChild, NonLeaf.rightChild, Node.subtreeLeaves_left, Node.subtreeLeaves_left]
    exact disjoint_map_left r (NonLeaf.disjoint_subtreeLeaves_leftChild_rightChild s)
  | .node l _, .right s => by
    rw [NonLeaf.leftChild, NonLeaf.rightChild, Node.subtreeLeaves_right, Node.subtreeLeaves_right]
    exact disjoint_map_right l (NonLeaf.disjoint_subtreeLeaves_leftChild_rightChild s)

/-- The subtree leaves of an internal node split as the union of its left and right child subtree
leaves. -/
theorem NonLeaf.subtreeLeaves_toNode_eq_union :
    ∀ {t : DyadicTree} (s : NonLeaf t),
      s.toNode.subtreeLeaves = s.leftChild.subtreeLeaves ∪ s.rightChild.subtreeLeaves
  | .node _ _, .root => by
    ext v
    cases v <;> simp
  | .node _ _, .left s => by
    rw [NonLeaf.toNode, NonLeaf.leftChild, NonLeaf.rightChild,
      Node.subtreeLeaves_left, Node.subtreeLeaves_left, Node.subtreeLeaves_left,
      NonLeaf.subtreeLeaves_toNode_eq_union s, Finset.map_union]
  | .node _ _, .right s => by
    rw [NonLeaf.toNode, NonLeaf.leftChild, NonLeaf.rightChild,
      Node.subtreeLeaves_right, Node.subtreeLeaves_right, Node.subtreeLeaves_right,
      NonLeaf.subtreeLeaves_toNode_eq_union s, Finset.map_union]

/-- Sign factor $+1$ for a left branch (`false`) and $-1$ for a right branch (`true`). -/
def branchSign (b : Bool) : ℝ := if b then -1 else 1

/-- Definitional unfolding of `DyadicTree.branchSign`. -/
theorem branchSign_def (b : Bool) : branchSign b = if b then -1 else 1 := by
  rw [branchSign]

@[simp] theorem branchSign_false : branchSign false = 1 := by
  rw [branchSign]; rfl

@[simp] theorem branchSign_true : branchSign true = -1 := by
  rw [branchSign]; rfl

/-- The multiplicative node weight $2^{-d(u)} \prod_j (1 + \sigma_j a_{S_j})$ along the path
from the root to node $u$. -/
noncomputable def nodeWeight : {t : DyadicTree} → (NonLeaf t → ℝ) → Node t → ℝ
  | _, _, .root => 1
  | .node _ _, a, .left u =>
      (1 / 2 : ℝ) * (1 + a .root) * nodeWeight (fun s ↦ a (.left s)) u
  | .node _ _, a, .right u =>
      (1 / 2 : ℝ) * (1 - a .root) * nodeWeight (fun s ↦ a (.right s)) u

@[simp] theorem nodeWeight_root {t : DyadicTree} (a : NonLeaf t → ℝ) :
    nodeWeight a .root = 1 := by
  cases t <;> rw [nodeWeight]

/-- Expansion of `nodeWeight` at a left subtree node `.left u`. -/
theorem nodeWeight_left {l r : DyadicTree} (a : NonLeaf (.node l r) → ℝ) (u : Node l) :
    nodeWeight a (.left u) =
      (1 / 2 : ℝ) * (1 + a .root) * nodeWeight (fun s ↦ a (.left s)) u := by
  rw [nodeWeight]

/-- Expansion of `nodeWeight` at a right subtree node `.right u`. -/
theorem nodeWeight_right {l r : DyadicTree} (a : NonLeaf (.node l r) → ℝ) (u : Node r) :
    nodeWeight a (.right u) =
      (1 / 2 : ℝ) * (1 - a .root) * nodeWeight (fun s ↦ a (.right s)) u := by
  rw [nodeWeight]

/-- Update formula for `nodeWeight` along a left child transition `s.leftChild`. -/
theorem nodeWeight_leftChild :
    ∀ {t : DyadicTree} (a : NonLeaf t → ℝ) (s : NonLeaf t),
      nodeWeight a s.leftChild = (1 / 2 : ℝ) * (1 + a s) * nodeWeight a s.toNode
  | .node _ _, a, .root => by
    rw [NonLeaf.leftChild, NonLeaf.toNode, nodeWeight_left, nodeWeight_root, nodeWeight_root]
  | .node _ _, a, .left s => by
    rw [NonLeaf.leftChild, NonLeaf.toNode, nodeWeight_left, nodeWeight_left,
      nodeWeight_leftChild (fun x ↦ a (.left x)) s]
    ring
  | .node _ _, a, .right s => by
    rw [NonLeaf.leftChild, NonLeaf.toNode, nodeWeight_right, nodeWeight_right,
      nodeWeight_leftChild (fun x ↦ a (.right x)) s]
    ring

/-- Update formula for `nodeWeight` along a right child transition `s.rightChild`. -/
theorem nodeWeight_rightChild :
    ∀ {t : DyadicTree} (a : NonLeaf t → ℝ) (s : NonLeaf t),
      nodeWeight a s.rightChild = (1 / 2 : ℝ) * (1 - a s) * nodeWeight a s.toNode
  | .node _ _, a, .root => by
    rw [NonLeaf.rightChild, NonLeaf.toNode, nodeWeight_right, nodeWeight_root, nodeWeight_root]
  | .node _ _, a, .left s => by
    rw [NonLeaf.rightChild, NonLeaf.toNode, nodeWeight_left, nodeWeight_left,
      nodeWeight_rightChild (fun x ↦ a (.left x)) s]
    ring
  | .node _ _, a, .right s => by
    rw [NonLeaf.rightChild, NonLeaf.toNode, nodeWeight_right, nodeWeight_right,
      nodeWeight_rightChild (fun x ↦ a (.right x)) s]
    ring

/-- Unified update formula for `nodeWeight` along child transition `s.child b`. -/
theorem nodeWeight_child {t : DyadicTree} (a : NonLeaf t → ℝ) (s : NonLeaf t) (b : Bool) :
    nodeWeight a (s.child b) = (1 / 2 : ℝ) * (1 + branchSign b * a s) * nodeWeight a s.toNode := by
  cases b
  · simp [nodeWeight_leftChild]
  · simp [nodeWeight_rightChild, sub_eq_add_neg]

/-- The product factor $\prod_j (1 + \sigma_j a_{S_j})$ along the path from the root to leaf `v`. -/
noncomputable def leafDensityFactor : {t : DyadicTree} → (NonLeaf t → ℝ) → Leaf t → ℝ
  | .leaf, _, .leaf => 1
  | .node _ _, a, .left v => (1 + a .root) * leafDensityFactor (fun s ↦ a (.left s)) v
  | .node _ _, a, .right v => (1 - a .root) * leafDensityFactor (fun s ↦ a (.right s)) v

@[simp] theorem leafDensityFactor_leaf (a : NonLeaf .leaf → ℝ) :
    leafDensityFactor a .leaf = 1 := by
  rw [leafDensityFactor]

/-- Expansion of `leafDensityFactor` at a left subtree leaf `.left v`. -/
theorem leafDensityFactor_left {l r : DyadicTree} (a : NonLeaf (.node l r) → ℝ) (v : Leaf l) :
    leafDensityFactor a (.left v) =
      (1 + a .root) * leafDensityFactor (fun s ↦ a (.left s)) v := by
  rw [leafDensityFactor]

/-- Expansion of `leafDensityFactor` at a right subtree leaf `.right v`. -/
theorem leafDensityFactor_right {l r : DyadicTree} (a : NonLeaf (.node l r) → ℝ) (v : Leaf r) :
    leafDensityFactor a (.right v) =
      (1 - a .root) * leafDensityFactor (fun s ↦ a (.right s)) v := by
  rw [leafDensityFactor]

/-- Expression of `nodeWeight` at a leaf node in terms of `leafDensityFactor`. -/
theorem nodeWeight_ofLeaf :
    ∀ {t : DyadicTree} (a : NonLeaf t → ℝ) (v : Leaf t),
      nodeWeight a v.toNode = (1 / 2 : ℝ) ^ v.depth * leafDensityFactor a v
  | .leaf, a, .leaf => by
    rw [Leaf.toNode_leaf, Leaf.depth_leaf, nodeWeight_root, leafDensityFactor_leaf, pow_zero,
      mul_one]
  | .node _ _, a, .left v => by
    rw [Leaf.toNode_left, Leaf.depth_left, nodeWeight_left, leafDensityFactor_left,
      nodeWeight_ofLeaf (fun s ↦ a (.left s)) v, pow_succ']
    ring
  | .node _ _, a, .right v => by
    rw [Leaf.toNode_right, Leaf.depth_right, nodeWeight_right, leafDensityFactor_right,
      nodeWeight_ofLeaf (fun s ↦ a (.right s)) v, pow_succ']
    ring

/-- Summing $2^{-d(v)} \cdot \mathrm{leafDensityFactor}(a, v)$ over the leaves in the subtree of
node `u` recovers `nodeWeight a u`. -/
theorem sum_leafDensityFactor_subtreeLeaves :
    ∀ {t : DyadicTree} (a : NonLeaf t → ℝ) (u : Node t),
      (∑ v ∈ u.subtreeLeaves, (1 / 2 : ℝ) ^ v.depth * leafDensityFactor a v) = nodeWeight a u
  | .leaf, a, .root => by
    have huniv : (Finset.univ : Finset (Leaf .leaf)) = {.leaf} := by
      ext v; cases v; simp
    simp [Node.subtreeLeaves_root, huniv]
  | .node l r, a, .root => by
    rw [Node.subtreeLeaves_root,
      sum_leaf fun v ↦ (1 / 2 : ℝ) ^ v.depth * leafDensityFactor a v]
    have hL :
        (∑ vl : Leaf l, (1 / 2 : ℝ) ^ (Leaf.left (r := r) vl).depth *
          leafDensityFactor a (.left vl)) = (1 / 2 : ℝ) * (1 + a .root) := by
      have hterm : ∀ vl : Leaf l,
          (1 / 2 : ℝ) ^ (Leaf.left (r := r) vl).depth * leafDensityFactor a (.left vl) =
            ((1 / 2 : ℝ) * (1 + a .root)) *
              ((1 / 2 : ℝ) ^ vl.depth * leafDensityFactor (fun s ↦ a (.left s)) vl) := by
        intro vl
        rw [Leaf.depth_left, leafDensityFactor_left, pow_succ']
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have ih := sum_leafDensityFactor_subtreeLeaves (fun s ↦ a (.left s)) (.root (t := l))
      rw [Node.subtreeLeaves_root, nodeWeight_root] at ih
      rw [ih, mul_one]
    have hR :
        (∑ vr : Leaf r, (1 / 2 : ℝ) ^ (Leaf.right (l := l) vr).depth *
          leafDensityFactor a (.right vr)) = (1 / 2 : ℝ) * (1 - a .root) := by
      have hterm : ∀ vr : Leaf r,
          (1 / 2 : ℝ) ^ (Leaf.right (l := l) vr).depth * leafDensityFactor a (.right vr) =
            ((1 / 2 : ℝ) * (1 - a .root)) *
              ((1 / 2 : ℝ) ^ vr.depth * leafDensityFactor (fun s ↦ a (.right s)) vr) := by
        intro vr
        rw [Leaf.depth_right, leafDensityFactor_right, pow_succ']
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have ih := sum_leafDensityFactor_subtreeLeaves (fun s ↦ a (.right s)) (.root (t := r))
      rw [Node.subtreeLeaves_root, nodeWeight_root] at ih
      rw [ih, mul_one]
    rw [hL, hR, nodeWeight_root]
    ring
  | .node _ r, a, .left u => by
    rw [Node.subtreeLeaves_left, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk]
    have hterm : ∀ vl : Leaf _,
        (1 / 2 : ℝ) ^ (Leaf.left (r := r) vl).depth * leafDensityFactor a (.left vl) =
          ((1 / 2 : ℝ) * (1 + a .root)) *
            ((1 / 2 : ℝ) ^ vl.depth * leafDensityFactor (fun s ↦ a (.left s)) vl) := by
      intro vl
      rw [Leaf.depth_left, leafDensityFactor_left, pow_succ']
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_leafDensityFactor_subtreeLeaves (fun s ↦ a (.left s)) u, nodeWeight_left]
  | .node l _, a, .right u => by
    rw [Node.subtreeLeaves_right, Finset.sum_map]
    dsimp only [Function.Embedding.coeFn_mk]
    have hterm : ∀ vr : Leaf _,
        (1 / 2 : ℝ) ^ (Leaf.right (l := l) vr).depth * leafDensityFactor a (.right vr) =
          ((1 / 2 : ℝ) * (1 - a .root)) *
            ((1 / 2 : ℝ) ^ vr.depth * leafDensityFactor (fun s ↦ a (.right s)) vr) := by
      intro vr
      rw [Leaf.depth_right, leafDensityFactor_right, pow_succ']
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_leafDensityFactor_subtreeLeaves (fun s ↦ a (.right s)) u, nodeWeight_right]

/-- When every parameter $a_s \in (-1, 1)$, every node weight is strictly positive. -/
theorem nodeWeight_pos_of_mem_Ioo :
    ∀ {t : DyadicTree} {a : NonLeaf t → ℝ},
      (∀ s, -1 < a s ∧ a s < 1) → ∀ u : Node t, 0 < nodeWeight a u
  | _, _, _, .root => by rw [nodeWeight_root]; exact zero_lt_one
  | .node _ _, a, ha, .left u => by
    rw [nodeWeight_left]
    have hroot : 0 < 1 + a .root := by linarith [(ha .root).1]
    exact mul_pos (mul_pos (by norm_num) hroot)
      (nodeWeight_pos_of_mem_Ioo (fun s ↦ ha (.left s)) u)
  | .node _ _, a, ha, .right u => by
    rw [nodeWeight_right]
    have hroot : 0 < 1 - a .root := by linarith [(ha .root).2]
    exact mul_pos (mul_pos (by norm_num) hroot)
      (nodeWeight_pos_of_mem_Ioo (fun s ↦ ha (.right s)) u)

/-- When every parameter $a_s \in [-1, 1]$, every node weight is non-negative. -/
theorem nodeWeight_nonneg_of_mem_Icc :
    ∀ {t : DyadicTree} {a : NonLeaf t → ℝ},
      (∀ s, -1 ≤ a s ∧ a s ≤ 1) → ∀ u : Node t, 0 ≤ nodeWeight a u
  | _, _, _, .root => by rw [nodeWeight_root]; exact zero_le_one
  | .node _ _, a, ha, .left u => by
    rw [nodeWeight_left]
    have hroot : 0 ≤ 1 + a .root := by linarith [(ha .root).1]
    exact mul_nonneg (mul_nonneg (by norm_num) hroot)
      (nodeWeight_nonneg_of_mem_Icc (fun s ↦ ha (.left s)) u)
  | .node _ _, a, ha, .right u => by
    rw [nodeWeight_right]
    have hroot : 0 ≤ 1 - a .root := by linarith [(ha .root).2]
    exact mul_nonneg (mul_nonneg (by norm_num) hroot)
      (nodeWeight_nonneg_of_mem_Icc (fun s ↦ ha (.right s)) u)

/-- Exact characterization of when `nodeWeight a u = 0`: `u` lies in the right subtree of an
ancestor `s` with `a s = 1` or in the left subtree of an ancestor `s` with `a s = -1`. -/
theorem nodeWeight_eq_zero_iff :
    ∀ {t : DyadicTree} (a : NonLeaf t → ℝ) (u : Node t),
      nodeWeight a u = 0 ↔
        ∃ s : NonLeaf t,
          (a s = 1 ∧ s.rightChild.IsDescendant u) ∨
          (a s = -1 ∧ s.leftChild.IsDescendant u)
  | _, a, .root => by
    simp only [nodeWeight_root, one_ne_zero, false_iff, not_exists]
    intro s hs
    cases s with
    | root => rcases hs with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
    | left _ => rcases hs with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
    | right _ => rcases hs with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
  | .node l r, a, .left u => by
    rw [nodeWeight_left, mul_assoc, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    rw [mul_eq_zero, nodeWeight_eq_zero_iff (fun s ↦ a (.left s)) u]
    constructor
    · rintro (h | ⟨s, ⟨hs, hdesc⟩ | ⟨hs, hdesc⟩⟩)
      · exact ⟨.root, Or.inr ⟨by linarith, Node.isDescendant_root u⟩⟩
      · exact ⟨.left s, Or.inl ⟨hs, hdesc⟩⟩
      · exact ⟨.left s, Or.inr ⟨hs, hdesc⟩⟩
    · rintro ⟨s, ⟨hs, hdesc⟩ | ⟨hs, hdesc⟩⟩
      · cases s with
        | root => exact False.elim hdesc
        | left sl => exact Or.inr ⟨sl, Or.inl ⟨hs, hdesc⟩⟩
        | right sr => exact False.elim hdesc
      · cases s with
        | root => exact Or.inl (by linarith)
        | left sl => exact Or.inr ⟨sl, Or.inr ⟨hs, hdesc⟩⟩
        | right sr => exact False.elim hdesc
  | .node l r, a, .right u => by
    rw [nodeWeight_right, mul_assoc, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    rw [mul_eq_zero, nodeWeight_eq_zero_iff (fun s ↦ a (.right s)) u]
    constructor
    · rintro (h | ⟨s, ⟨hs, hdesc⟩ | ⟨hs, hdesc⟩⟩)
      · exact ⟨.root, Or.inl ⟨by linarith, Node.isDescendant_root u⟩⟩
      · exact ⟨.right s, Or.inl ⟨hs, hdesc⟩⟩
      · exact ⟨.right s, Or.inr ⟨hs, hdesc⟩⟩
    · rintro ⟨s, ⟨hs, hdesc⟩ | ⟨hs, hdesc⟩⟩
      · cases s with
        | root => exact Or.inl (by linarith)
        | left sl => exact False.elim hdesc
        | right sr => exact Or.inr ⟨sr, Or.inl ⟨hs, hdesc⟩⟩
      · cases s with
        | root => exact False.elim hdesc
        | left sl => exact False.elim hdesc
        | right sr => exact Or.inr ⟨sr, Or.inr ⟨hs, hdesc⟩⟩

end DyadicTree

end MeasureTheory
