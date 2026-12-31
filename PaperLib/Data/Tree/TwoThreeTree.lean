module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Nat.Log

/-!
# Balanced 2-3 Trees with Cached Summaries, Spine Access, and Height-Matched Join

This module develops balanced 2-3 trees (`Data.TwoThreeTree`) over arbitrary leaf types
`α : Type u` augmented with cached subtree sizes, heights, and monoid measures `μ : Type v`
(`Data.TwoThreeTree.IsBalancedAt`, `Data.TwoThreeTree.IsBalanced`,
`Data.TwoThreeTree.IsValidCache`), together with logarithmic structural operations:

- **Uniform height balance & space bounds**: `2 ^ h ≤ t.size`, `t.height ≤ Nat.log2 t.size`,
  and `t.nodeCount ≤ 2 * t.size` (`nodeCount_le_two_mul`).
- **$O(\log n)$ spine access & update**: `headLeafWithVisits`, `lastLeafWithVisits`, and
  `replaceLastWithVisits` descend one root-to-leaf spine in at most `t.height + 1` node visits
  while preserving uniform balance and cached monoid products.
- **Height-matched join & append (`joinWithVisits`, `snocWithVisits`)**: joins balanced trees
  in `≤ (max t₁.rank t₂.rank - min t₁.rank t₂.rank) + 2` node visits, bounds `snocWithVisits`
  at `≤ t.height + 2` worst-case visits, proves an amortized `O(1)` split-potential bound
  `splits + t'.node3Count ≤ t.node3Count + 2` (`snocWithSplits_amortized_potential`), and
  constructs balanced trees from lists (`ofList`).

## Main declarations

- `Data.TwoThreeTree`, `Data.TwoThreeTree.PushResult`: augmented 2-3 tree carrier and insertion
  split result.
- `Data.TwoThreeTree.IsBalancedAt`, `Data.TwoThreeTree.IsBalanced`,
  `Data.TwoThreeTree.IsValidCache`: uniform depth-balance and cached-measure invariants.
- `Data.TwoThreeTree.IsBalanced.height_le_log2`, `Data.TwoThreeTree.IsBalanced.height_le_clog`,
  `Data.TwoThreeTree.IsBalanced.nodeCount_le_two_mul`: logarithmic height and linear space bounds.
- `Data.TwoThreeTree.headLeafWithVisits`, `Data.TwoThreeTree.lastLeafWithVisits`,
  `Data.TwoThreeTree.replaceLastWithVisits`: spine endpoints and rightmost-leaf update.
- `Data.TwoThreeTree.joinWithVisits`, `Data.TwoThreeTree.snocWithVisits`,
  `Data.TwoThreeTree.snocWithSplits`, `Data.TwoThreeTree.ofList`: height-matched join, append,
  and amortized split-potential bound.

## References

* Piotr Frydrych, *The Extremum Stack as Optimal Memory for Rate-Independent Sequence Models:
  Information-Theoretic Foundations and Online Complexity*, arXiv:2606.05245 (2026) (source
  licensed under CC BY 4.0).
-/

public section

universe u v

namespace Data

/-- Monoid-augmented 2-3 tree with cached subtree size, height, and monoid summary `μ`
stored at each node. -/
inductive TwoThreeTree (α : Type u) (μ : Type v) : Type (max u v)
  /-- Empty tree (valid only at top level). -/
  | empty
  /-- Leaf storing value `val` and cached monoid measure `cache`. -/
  | leaf (val : α) (cache : μ)
  /-- Binary internal node caching size, height, and monoid product. -/
  | node2 (cachedSize cachedHeight : ℕ) (cache : μ) (left right : TwoThreeTree α μ)
  /-- Ternary internal node caching size, height, and monoid product. -/
  | node3 (cachedSize cachedHeight : ℕ) (cache : μ) (left mid right : TwoThreeTree α μ)
  deriving DecidableEq, Repr

namespace TwoThreeTree

/-- Result of inserting a balanced subtree along a spine: either a single tree of the same
height or two balanced trees of the same height to be absorbed by the parent. -/
inductive PushResult (α : Type u) (μ : Type v) : Type (max u v)
  /-- Absorbed without changing height. -/
  | single (t : TwoThreeTree α μ)
  /-- Split into two trees of equal height. -/
  | split (left right : TwoThreeTree α μ)
  deriving DecidableEq, Repr

section BasicMeasures

variable {α : Type u} {μ : Type v}

/-- $O(1)$ cached subtree leaf count stored at the root of `t`. -/
@[expose] def cachedSize : TwoThreeTree α μ → ℕ
  | .empty => 0
  | .leaf _ _ => 1
  | .node2 cs _ _ _ _ => cs
  | .node3 cs _ _ _ _ _ => cs

/-- Definitional characterization of `cachedSize`. -/
lemma cachedSize_def (t : TwoThreeTree α μ) :
    t.cachedSize = match t with
      | .empty => 0
      | .leaf _ _ => 1
      | .node2 cs _ _ _ _ => cs
      | .node3 cs _ _ _ _ _ => cs := rfl

@[simp, grind =] lemma cachedSize_empty : (.empty : TwoThreeTree α μ).cachedSize = 0 := rfl

@[simp, grind =] lemma cachedSize_leaf (x : α) (c : μ) : (leaf x c).cachedSize = 1 := rfl

@[simp, grind =] lemma cachedSize_node2 (cs ch : ℕ) (c : μ) (l r : TwoThreeTree α μ) :
    (node2 cs ch c l r).cachedSize = cs := rfl

@[simp, grind =] lemma cachedSize_node3 (cs ch : ℕ) (c : μ) (l m r : TwoThreeTree α μ) :
    (node3 cs ch c l m r).cachedSize = cs := rfl

/-- $O(1)$ cached height stored at the root of `t`. -/
@[expose] def cachedHeight : TwoThreeTree α μ → ℕ
  | .empty => 0
  | .leaf _ _ => 0
  | .node2 _ ch _ _ _ => ch
  | .node3 _ ch _ _ _ _ => ch

/-- Definitional characterization of `cachedHeight`. -/
lemma cachedHeight_def (t : TwoThreeTree α μ) :
    t.cachedHeight = match t with
      | .empty => 0
      | .leaf _ _ => 0
      | .node2 _ ch _ _ _ => ch
      | .node3 _ ch _ _ _ _ => ch := rfl

@[simp, grind =] lemma cachedHeight_empty : (.empty : TwoThreeTree α μ).cachedHeight = 0 := rfl

@[simp, grind =] lemma cachedHeight_leaf (x : α) (c : μ) : (leaf x c).cachedHeight = 0 := rfl

@[simp, grind =] lemma cachedHeight_node2 (cs ch : ℕ) (c : μ) (l r : TwoThreeTree α μ) :
    (node2 cs ch c l r).cachedHeight = ch := rfl

@[simp, grind =] lemma cachedHeight_node3 (cs ch : ℕ) (c : μ) (l m r : TwoThreeTree α μ) :
    (node3 cs ch c l m r).cachedHeight = ch := rfl

/-- $O(1)$ cached monoid summary stored at the root of `t`. -/
@[expose] def cachedMeasure [One μ] : TwoThreeTree α μ → μ
  | .empty => 1
  | .leaf _ c => c
  | .node2 _ _ c _ _ => c
  | .node3 _ _ c _ _ _ => c

/-- Definitional characterization of `cachedMeasure`. -/
lemma cachedMeasure_def [One μ] (t : TwoThreeTree α μ) :
    t.cachedMeasure = match t with
      | .empty => 1
      | .leaf _ c => c
      | .node2 _ _ c _ _ => c
      | .node3 _ _ c _ _ _ => c := rfl

@[simp, grind =] lemma cachedMeasure_empty [One μ] :
    (.empty : TwoThreeTree α μ).cachedMeasure = 1 := rfl

@[simp, grind =] lemma cachedMeasure_leaf [One μ] (x : α) (c : μ) :
    (leaf x c).cachedMeasure = c := rfl

@[simp, grind =] lemma cachedMeasure_node2 [One μ] (cs ch : ℕ) (c : μ)
    (l r : TwoThreeTree α μ) : (node2 cs ch c l r).cachedMeasure = c := rfl

@[simp, grind =] lemma cachedMeasure_node3 [One μ] (cs ch : ℕ) (c : μ)
    (l m r : TwoThreeTree α μ) : (node3 cs ch c l m r).cachedMeasure = c := rfl

/-- Structural tree height (`0` for `empty` and `leaf`). -/
@[expose] def height : TwoThreeTree α μ → ℕ
  | .empty => 0
  | .leaf _ _ => 0
  | .node2 _ _ _ l r => max l.height r.height + 1
  | .node3 _ _ _ l m r => max l.height (max m.height r.height) + 1

/-- Definitional characterization of `height`. -/
lemma height_def (t : TwoThreeTree α μ) :
    t.height = match t with
      | .empty => 0
      | .leaf _ _ => 0
      | .node2 _ _ _ l r => max l.height r.height + 1
      | .node3 _ _ _ l m r => max l.height (max m.height r.height) + 1 := by
  cases t <;> rfl

@[simp, grind =] lemma height_empty : (.empty : TwoThreeTree α μ).height = 0 := rfl

@[simp, grind =] lemma height_leaf (x : α) (c : μ) : (leaf x c).height = 0 := rfl

@[simp, grind =] lemma height_node2 (cs ch : ℕ) (c : μ) (l r : TwoThreeTree α μ) :
    (node2 cs ch c l r).height = max l.height r.height + 1 := rfl

@[simp, grind =] lemma height_node3 (cs ch : ℕ) (c : μ) (l m r : TwoThreeTree α μ) :
    (node3 cs ch c l m r).height = max l.height (max m.height r.height) + 1 := rfl

/-- Structural rank: `0` for `.empty` and `t.height + 1` for nonempty trees. -/
@[expose] def rank : TwoThreeTree α μ → ℕ
  | .empty => 0
  | t => t.height + 1

/-- Definitional characterization of `rank`. -/
lemma rank_def (t : TwoThreeTree α μ) :
    t.rank = match t with
      | .empty => 0
      | t => t.height + 1 := by cases t <;> rfl

@[simp, grind =] lemma rank_empty : (.empty : TwoThreeTree α μ).rank = 0 := rfl

@[simp, grind =] lemma rank_leaf (x : α) (c : μ) : (leaf x c).rank = 1 := rfl

@[simp, grind =] lemma rank_node2 (cs ch : ℕ) (c : μ) (l r : TwoThreeTree α μ) :
    (node2 cs ch c l r).rank = (node2 cs ch c l r).height + 1 := rfl

@[simp, grind =] lemma rank_node3 (cs ch : ℕ) (c : μ) (l m r : TwoThreeTree α μ) :
    (node3 cs ch c l m r).rank = (node3 cs ch c l m r).height + 1 := rfl

/-- Exact number of leaves in `t`. -/
@[expose] def size : TwoThreeTree α μ → ℕ
  | .empty => 0
  | .leaf _ _ => 1
  | .node2 _ _ _ l r => l.size + r.size
  | .node3 _ _ _ l m r => l.size + m.size + r.size

/-- Definitional characterization of `size`. -/
lemma size_def (t : TwoThreeTree α μ) :
    t.size = match t with
      | .empty => 0
      | .leaf _ _ => 1
      | .node2 _ _ _ l r => l.size + r.size
      | .node3 _ _ _ l m r => l.size + m.size + r.size := by
  cases t <;> rfl

@[simp, grind =] lemma size_empty : (.empty : TwoThreeTree α μ).size = 0 := rfl

@[simp, grind =] lemma size_leaf (x : α) (c : μ) : (leaf x c).size = 1 := rfl

@[simp, grind =] lemma size_node2 (cs ch : ℕ) (c : μ) (l r : TwoThreeTree α μ) :
    (node2 cs ch c l r).size = l.size + r.size := rfl

@[simp, grind =] lemma size_node3 (cs ch : ℕ) (c : μ) (l m r : TwoThreeTree α μ) :
    (node3 cs ch c l m r).size = l.size + m.size + r.size := rfl

/-- Total number of nodes (leaves plus internal nodes) in `t`. -/
@[expose] def nodeCount : TwoThreeTree α μ → ℕ
  | .empty => 0
  | .leaf _ _ => 1
  | .node2 _ _ _ l r => 1 + l.nodeCount + r.nodeCount
  | .node3 _ _ _ l m r => 1 + l.nodeCount + m.nodeCount + r.nodeCount

/-- Definitional characterization of `nodeCount`. -/
lemma nodeCount_def (t : TwoThreeTree α μ) :
    t.nodeCount = match t with
      | .empty => 0
      | .leaf _ _ => 1
      | .node2 _ _ _ l r => 1 + l.nodeCount + r.nodeCount
      | .node3 _ _ _ l m r => 1 + l.nodeCount + m.nodeCount + r.nodeCount := by
  cases t <;> rfl

@[simp, grind =] lemma nodeCount_empty : (.empty : TwoThreeTree α μ).nodeCount = 0 := rfl

@[simp, grind =] lemma nodeCount_leaf (x : α) (c : μ) : (leaf x c).nodeCount = 1 := rfl

@[simp, grind =] lemma nodeCount_node2 (cs ch : ℕ) (c : μ) (l r : TwoThreeTree α μ) :
    (node2 cs ch c l r).nodeCount = 1 + l.nodeCount + r.nodeCount := rfl

@[simp, grind =] lemma nodeCount_node3 (cs ch : ℕ) (c : μ) (l m r : TwoThreeTree α μ) :
    (node3 cs ch c l m r).nodeCount = 1 + l.nodeCount + m.nodeCount + r.nodeCount := rfl

/-- Number of 3-nodes in `t`, used as the amortized insertion split potential. -/
@[expose] def node3Count : TwoThreeTree α μ → ℕ
  | .empty => 0
  | .leaf _ _ => 0
  | .node2 _ _ _ l r => l.node3Count + r.node3Count
  | .node3 _ _ _ l m r => 1 + l.node3Count + m.node3Count + r.node3Count

/-- Definitional characterization of `node3Count`. -/
lemma node3Count_def (t : TwoThreeTree α μ) :
    t.node3Count = match t with
      | .empty => 0
      | .leaf _ _ => 0
      | .node2 _ _ _ l r => l.node3Count + r.node3Count
      | .node3 _ _ _ l m r => 1 + l.node3Count + m.node3Count + r.node3Count := by
  cases t <;> rfl

@[simp, grind =] lemma node3Count_empty : (.empty : TwoThreeTree α μ).node3Count = 0 := rfl

@[simp, grind =] lemma node3Count_leaf (x : α) (c : μ) : (leaf x c).node3Count = 0 := rfl

@[simp, grind =] lemma node3Count_node2 (cs ch : ℕ) (c : μ) (l r : TwoThreeTree α μ) :
    (node2 cs ch c l r).node3Count = l.node3Count + r.node3Count := rfl

@[simp, grind =] lemma node3Count_node3 (cs ch : ℕ) (c : μ) (l m r : TwoThreeTree α μ) :
    (node3 cs ch c l m r).node3Count = 1 + l.node3Count + m.node3Count + r.node3Count := rfl

/-- In-order sequence of leaf values stored in `t`. -/
@[expose] def toList : TwoThreeTree α μ → List α
  | .empty => []
  | .leaf x _ => [x]
  | .node2 _ _ _ l r => l.toList ++ r.toList
  | .node3 _ _ _ l m r => l.toList ++ m.toList ++ r.toList

/-- Definitional characterization of `toList`. -/
lemma toList_def (t : TwoThreeTree α μ) :
    t.toList = match t with
      | .empty => []
      | .leaf x _ => [x]
      | .node2 _ _ _ l r => l.toList ++ r.toList
      | .node3 _ _ _ l m r => l.toList ++ m.toList ++ r.toList := by
  cases t <;> rfl

@[simp, grind =] lemma toList_empty : (.empty : TwoThreeTree α μ).toList = [] := rfl

@[simp, grind =] lemma toList_leaf (x : α) (c : μ) : (leaf x c).toList = [x] := rfl

@[simp, grind =] lemma toList_node2 (cs ch : ℕ) (c : μ) (l r : TwoThreeTree α μ) :
    (node2 cs ch c l r).toList = l.toList ++ r.toList := rfl

@[simp, grind =] lemma toList_node3 (cs ch : ℕ) (c : μ) (l m r : TwoThreeTree α μ) :
    (node3 cs ch c l m r).toList = l.toList ++ m.toList ++ r.toList := rfl

/-- Length of `t.toList` equals `t.size`. -/
@[simp, grind =] lemma length_toList (t : TwoThreeTree α μ) : t.toList.length = t.size := by
  induction t with
  | empty => rfl
  | leaf _ _ => rfl
  | node2 _ _ _ l r ihl ihr => simp [ihl, ihr]
  | node3 _ _ _ l m r ihl ihm ihr => simp [ihl, ihm, ihr, Nat.add_assoc]

/-- Smart leaf constructor caching `meas x`. -/
@[expose] def mkLeaf (meas : α → μ) (x : α) : TwoThreeTree α μ :=
  .leaf x (meas x)

/-- Definitional characterization of `mkLeaf`. -/
lemma mkLeaf_def (meas : α → μ) (x : α) : mkLeaf meas x = .leaf x (meas x) := rfl

@[simp, grind =] lemma toList_mkLeaf (meas : α → μ) (x : α) :
    (mkLeaf meas x).toList = [x] := rfl

/-- Smart 2-node constructor reading only root caches in $O(1)$. -/
@[expose] def mkNode2 [MulOneClass μ] (l r : TwoThreeTree α μ) : TwoThreeTree α μ :=
  .node2 (l.cachedSize + r.cachedSize) (max l.cachedHeight r.cachedHeight + 1)
    (l.cachedMeasure * r.cachedMeasure) l r

/-- Definitional characterization of `mkNode2`. -/
lemma mkNode2_def [MulOneClass μ] (l r : TwoThreeTree α μ) :
    mkNode2 l r =
      .node2 (l.cachedSize + r.cachedSize) (max l.cachedHeight r.cachedHeight + 1)
        (l.cachedMeasure * r.cachedMeasure) l r := rfl

@[simp, grind =] lemma toList_mkNode2 [MulOneClass μ] (l r : TwoThreeTree α μ) :
    (mkNode2 l r).toList = l.toList ++ r.toList := rfl

@[simp, grind =] lemma size_mkNode2 [MulOneClass μ] (l r : TwoThreeTree α μ) :
    (mkNode2 l r).size = l.size + r.size := rfl

@[simp, grind =] lemma node3Count_mkNode2 [MulOneClass μ] (l r : TwoThreeTree α μ) :
    (mkNode2 l r).node3Count = l.node3Count + r.node3Count := rfl

/-- Smart 3-node constructor reading only root caches in $O(1)$. -/
@[expose] def mkNode3 [MulOneClass μ] (l m r : TwoThreeTree α μ) : TwoThreeTree α μ :=
  .node3 (l.cachedSize + m.cachedSize + r.cachedSize)
    (max l.cachedHeight (max m.cachedHeight r.cachedHeight) + 1)
    (l.cachedMeasure * (m.cachedMeasure * r.cachedMeasure)) l m r

/-- Definitional characterization of `mkNode3`. -/
lemma mkNode3_def [MulOneClass μ] (l m r : TwoThreeTree α μ) :
    mkNode3 l m r =
      .node3 (l.cachedSize + m.cachedSize + r.cachedSize)
        (max l.cachedHeight (max m.cachedHeight r.cachedHeight) + 1)
        (l.cachedMeasure * (m.cachedMeasure * r.cachedMeasure)) l m r := rfl

@[simp, grind =] lemma toList_mkNode3 [MulOneClass μ] (l m r : TwoThreeTree α μ) :
    (mkNode3 l m r).toList = l.toList ++ m.toList ++ r.toList := rfl

@[simp, grind =] lemma size_mkNode3 [MulOneClass μ] (l m r : TwoThreeTree α μ) :
    (mkNode3 l m r).size = l.size + m.size + r.size := rfl

@[simp, grind =] lemma node3Count_mkNode3 [MulOneClass μ] (l m r : TwoThreeTree α μ) :
    (mkNode3 l m r).node3Count = 1 + l.node3Count + m.node3Count + r.node3Count := rfl

end BasicMeasures

section Invariants

variable {α : Type u} {μ : Type v}

/-- Exact uniform-depth 2-3 balance predicate at height `h`, excluding internal `.empty` nodes. -/
inductive IsBalancedAt : TwoThreeTree α μ → ℕ → Prop
  | leaf (val : α) (cache : μ) : IsBalancedAt (.leaf val cache) 0
  | node2 {n cs ch : ℕ} {c : μ} {l r : TwoThreeTree α μ} :
      IsBalancedAt l n → IsBalancedAt r n → IsBalancedAt (.node2 cs ch c l r) (n + 1)
  | node3 {n cs ch : ℕ} {c : μ} {l m r : TwoThreeTree α μ} :
      IsBalancedAt l n → IsBalancedAt m n → IsBalancedAt r n →
        IsBalancedAt (.node3 cs ch c l m r) (n + 1)

/-- Top-level 2-3 balance: either empty or uniformly balanced at some height `h`. -/
@[expose] def IsBalanced (t : TwoThreeTree α μ) : Prop :=
  t = .empty ∨ ∃ h : ℕ, IsBalancedAt t h

/-- Definitional characterization of `IsBalanced`. -/
lemma isBalanced_def (t : TwoThreeTree α μ) :
    t.IsBalanced = (t = .empty ∨ ∃ h : ℕ, IsBalancedAt t h) := rfl

/-- The empty tree is balanced. -/
@[simp] lemma IsBalanced.empty : (.empty : TwoThreeTree α μ).IsBalanced := Or.inl rfl

/-- Any leaf is uniformly balanced at height `0`. -/
@[simp] lemma IsBalanced.leaf (x : α) (c : μ) : (leaf x c).IsBalanced :=
  Or.inr ⟨0, .leaf x c⟩

/-- Any uniformly balanced tree is top-level balanced. -/
lemma IsBalancedAt.isBalanced {t : TwoThreeTree α μ} {h : ℕ} (ht : IsBalancedAt t h) :
    t.IsBalanced :=
  Or.inr ⟨h, ht⟩

/-- Any tree satisfying `IsBalancedAt t h` is nonempty. -/
lemma IsBalancedAt.ne_empty {t : TwoThreeTree α μ} {h : ℕ} (ht : IsBalancedAt t h) :
    t ≠ .empty := by
  cases ht <;> simp

/-- Structural height of a uniformly balanced tree equals its balance height. -/
lemma IsBalancedAt.height_eq {t : TwoThreeTree α μ} {h : ℕ} (ht : IsBalancedAt t h) :
    t.height = h := by
  induction ht with
  | leaf => rfl
  | node2 _ _ ihl ihr => simp [ihl, ihr]
  | node3 _ _ _ ihl ihm ihr => simp [ihl, ihm, ihr]

/-- Rank of a uniformly balanced tree at height `h` equals `h + 1`. -/
lemma IsBalancedAt.rank_eq {t : TwoThreeTree α μ} {h : ℕ} (ht : IsBalancedAt t h) :
    t.rank = h + 1 := by
  cases ht with
  | leaf => simp [rank]
  | node2 hl hr => simp [rank, hl.height_eq, hr.height_eq]
  | node3 hl hm hr => simp [rank, hl.height_eq, hm.height_eq, hr.height_eq]

/-- Uniformly balanced trees have nonempty leaf lists. -/
lemma IsBalancedAt.toList_ne_nil {t : TwoThreeTree α μ} {h : ℕ} (ht : IsBalancedAt t h) :
    t.toList ≠ [] := by
  induction ht with
  | leaf => simp
  | node2 _ _ ihl _ => simp [ihl]
  | node3 _ _ _ ihl _ _ => simp [ihl]

/-- Uniformly balanced trees have positive leaf count. -/
lemma IsBalancedAt.size_pos {t : TwoThreeTree α μ} {h : ℕ} (ht : IsBalancedAt t h) :
    0 < t.size := by
  rw [← length_toList]
  exact List.length_pos_of_ne_nil ht.toList_ne_nil

/-- Exponential leaf-count lower bound `2 ^ h ≤ t.size` for balanced 2-3 trees of height `h`. -/
theorem IsBalancedAt.pow_two_le_size {t : TwoThreeTree α μ} {h : ℕ} (ht : IsBalancedAt t h) :
    2 ^ h ≤ t.size := by
  induction ht with
  | leaf => simp
  | node2 _ _ ihl ihr =>
      simp only [size_node2, Nat.pow_succ']
      omega
  | node3 _ _ _ ihl ihm ihr =>
      simp only [size_node3, Nat.pow_succ']
      omega

/-- Logarithmic height bound `t.height ≤ Nat.log2 t.size` for balanced trees of height `h`. -/
theorem IsBalancedAt.height_le_log2 {t : TwoThreeTree α μ} {h : ℕ} (ht : IsBalancedAt t h) :
    t.height ≤ Nat.log2 t.size := by
  rw [ht.height_eq]
  exact (Nat.le_log2 ht.size_pos.ne').mpr ht.pow_two_le_size

/-- Logarithmic height bound `t.height ≤ Nat.log2 t.size` for any balanced tree. -/
theorem IsBalanced.height_le_log2 {t : TwoThreeTree α μ} (ht : t.IsBalanced) :
    t.height ≤ Nat.log2 t.size := by
  rcases ht with rfl | ⟨h, ht⟩
  · simp
  · exact ht.height_le_log2

private lemma le_clog_of_pow_le : ∀ (h s : ℕ), 2 ^ h ≤ s → h ≤ Nat.clog 2 (s + 1)
  | 0, _, _ => Nat.zero_le _
  | h + 1, s, hpow => by
      have hgt : 1 < s + 1 := by
        have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
        have h2 : 2 ^ (h + 1) = 2 * 2 ^ h := Nat.pow_succ'
        omega
      rw [Nat.clog_of_one_lt Nat.one_lt_two hgt]
      have ih := le_clog_of_pow_le h ((s + 1 + 2 - 1) / 2 - 1) (by
        have h2 : 2 ^ (h + 1) = 2 * 2 ^ h := Nat.pow_succ'
        omega)
      have hsub : (s + 1 + 2 - 1) / 2 - 1 + 1 = (s + 1 + 2 - 1) / 2 := by omega
      rw [hsub] at ih
      omega

/-- Binary ceiling-logarithm height bound `t.height ≤ Nat.clog 2 (t.size + 1)`. -/
theorem IsBalanced.height_le_clog {t : TwoThreeTree α μ} (ht : t.IsBalanced) :
    t.height ≤ Nat.clog 2 (t.size + 1) := by
  rcases ht with rfl | ⟨h, ht⟩
  · simp
  · rw [ht.height_eq]
    exact le_clog_of_pow_le h t.size ht.pow_two_le_size

/-- Strict linear node-space bound `t.nodeCount ≤ 2 * t.size - 1` for nonempty balanced trees. -/
theorem IsBalancedAt.nodeCount_le_two_mul_sub_one {t : TwoThreeTree α μ} {h : ℕ}
    (ht : IsBalancedAt t h) :
    t.nodeCount ≤ 2 * t.size - 1 := by
  induction ht with
  | leaf => simp
  | node2 hl hr ihl ihr =>
      have sl := hl.size_pos
      have sr := hr.size_pos
      simp only [nodeCount_node2, size_node2]
      omega
  | node3 hl hm hr ihl ihm ihr =>
      have sl := hl.size_pos
      have sm := hm.size_pos
      have sr := hr.size_pos
      simp only [nodeCount_node3, size_node3]
      omega

/-- Linear node-space bound `t.nodeCount ≤ 2 * t.size` for any balanced 2-3 tree. -/
theorem IsBalanced.nodeCount_le_two_mul {t : TwoThreeTree α μ} (ht : t.IsBalanced) :
    t.nodeCount ≤ 2 * t.size := by
  rcases ht with rfl | ⟨h, ht⟩
  · simp
  · exact ht.nodeCount_le_two_mul_sub_one.trans (Nat.sub_le _ 1)

/-- Smart 2-node construction preserves uniform height balance. -/
lemma IsBalancedAt.mkNode2 [MulOneClass μ] {l r : TwoThreeTree α μ} {h : ℕ}
    (hl : IsBalancedAt l h) (hr : IsBalancedAt r h) :
    IsBalancedAt (mkNode2 l r) (h + 1) :=
  .node2 hl hr

/-- Smart 3-node construction preserves uniform height balance. -/
lemma IsBalancedAt.mkNode3 [MulOneClass μ] {l m r : TwoThreeTree α μ} {h : ℕ}
    (hl : IsBalancedAt l h) (hm : IsBalancedAt m h) (hr : IsBalancedAt r h) :
    IsBalancedAt (mkNode3 l m r) (h + 1) :=
  .node3 hl hm hr

/-- Recursive cached-field validity: every node stores exact subtree leaf count, height, and
monoid product of its leaves with respect to `meas : α → μ`. -/
inductive IsValidCache [Monoid μ] (meas : α → μ) : TwoThreeTree α μ → Prop
  | empty : IsValidCache meas .empty
  | leaf (x : α) : IsValidCache meas (.leaf x (meas x))
  | node2 {l r : TwoThreeTree α μ} :
      IsValidCache meas l → IsValidCache meas r →
      IsValidCache meas (.node2 (l.size + r.size) (max l.height r.height + 1)
        (l.cachedMeasure * r.cachedMeasure) l r)
  | node3 {l m r : TwoThreeTree α μ} :
      IsValidCache meas l → IsValidCache meas m → IsValidCache meas r →
      IsValidCache meas (.node3 (l.size + m.size + r.size)
        (max l.height (max m.height r.height) + 1)
        (l.cachedMeasure * (m.cachedMeasure * r.cachedMeasure)) l m r)

@[simp] lemma IsValidCache.mkLeaf [Monoid μ] (meas : α → μ) (x : α) :
    IsValidCache meas (mkLeaf meas x) :=
  .leaf x

/-- Under `IsValidCache`, `cachedSize` equals structural `size`. -/
lemma IsValidCache.cachedSize_eq [Monoid μ] {meas : α → μ} {t : TwoThreeTree α μ}
    (ht : IsValidCache meas t) : t.cachedSize = t.size := by
  cases ht <;> rfl

/-- Under `IsValidCache`, `cachedHeight` equals structural `height`. -/
lemma IsValidCache.cachedHeight_eq [Monoid μ] {meas : α → μ} {t : TwoThreeTree α μ}
    (ht : IsValidCache meas t) : t.cachedHeight = t.height := by
  cases ht <;> rfl

/-- Under `IsValidCache`, `cachedMeasure` equals the monoid product of mapped leaf values. -/
lemma IsValidCache.cachedMeasure_eq_prod [Monoid μ] {meas : α → μ} {t : TwoThreeTree α μ}
    (ht : IsValidCache meas t) : t.cachedMeasure = (t.toList.map meas).prod := by
  induction ht with
  | empty => simp
  | leaf x => simp
  | @node2 l r _ _ ihl ihr =>
      simp [ihl, ihr, List.map_append, List.prod_append]
  | @node3 l m r _ _ _ ihl ihm ihr =>
      simp [ihl, ihm, ihr, List.map_append, List.prod_append]

/-- Left child of a cache-valid 2-node has valid caches. -/
lemma IsValidCache.left_of_node2 [Monoid μ] {meas : α → μ} {cs ch : ℕ} {c : μ}
    {l r : TwoThreeTree α μ} (ht : IsValidCache meas (.node2 cs ch c l r)) :
    IsValidCache meas l := by
  cases ht; assumption

/-- Right child of a cache-valid 2-node has valid caches. -/
lemma IsValidCache.right_of_node2 [Monoid μ] {meas : α → μ} {cs ch : ℕ} {c : μ}
    {l r : TwoThreeTree α μ} (ht : IsValidCache meas (.node2 cs ch c l r)) :
    IsValidCache meas r := by
  cases ht; assumption

/-- Left child of a cache-valid 3-node has valid caches. -/
lemma IsValidCache.left_of_node3 [Monoid μ] {meas : α → μ} {cs ch : ℕ} {c : μ}
    {l m r : TwoThreeTree α μ} (ht : IsValidCache meas (.node3 cs ch c l m r)) :
    IsValidCache meas l := by
  cases ht; assumption

/-- Middle child of a cache-valid 3-node has valid caches. -/
lemma IsValidCache.mid_of_node3 [Monoid μ] {meas : α → μ} {cs ch : ℕ} {c : μ}
    {l m r : TwoThreeTree α μ} (ht : IsValidCache meas (.node3 cs ch c l m r)) :
    IsValidCache meas m := by
  cases ht; assumption

/-- Right child of a cache-valid 3-node has valid caches. -/
lemma IsValidCache.right_of_node3 [Monoid μ] {meas : α → μ} {cs ch : ℕ} {c : μ}
    {l m r : TwoThreeTree α μ} (ht : IsValidCache meas (.node3 cs ch c l m r)) :
    IsValidCache meas r := by
  cases ht; assumption

/-- Smart 2-node construction preserves `IsValidCache`. -/
lemma IsValidCache.mkNode2 [Monoid μ] {meas : α → μ} {l r : TwoThreeTree α μ}
    (hl : IsValidCache meas l) (hr : IsValidCache meas r) :
    IsValidCache meas (mkNode2 l r) := by
  rw [mkNode2_def, hl.cachedSize_eq, hr.cachedSize_eq, hl.cachedHeight_eq, hr.cachedHeight_eq]
  exact .node2 hl hr

/-- Smart 3-node construction preserves `IsValidCache`. -/
lemma IsValidCache.mkNode3 [Monoid μ] {meas : α → μ} {l m r : TwoThreeTree α μ}
    (hl : IsValidCache meas l) (hm : IsValidCache meas m) (hr : IsValidCache meas r) :
    IsValidCache meas (mkNode3 l m r) := by
  rw [mkNode3_def, hl.cachedSize_eq, hm.cachedSize_eq, hr.cachedSize_eq,
    hl.cachedHeight_eq, hm.cachedHeight_eq, hr.cachedHeight_eq]
  exact .node3 hl hm hr

end Invariants

section SpineOps

variable {α : Type u} {μ : Type v}

/-- Leftmost leaf lookup along the left spine, returning `(head?, visits)`. -/
def headLeafWithVisits : TwoThreeTree α μ → Option α × ℕ
  | .empty => (none, 1)
  | .leaf x _ => (some x, 1)
  | .node2 _ _ _ l _ => let (res, v) := headLeafWithVisits l; (res, v + 1)
  | .node3 _ _ _ l _ _ => let (res, v) := headLeafWithVisits l; (res, v + 1)

/-- Leftmost leaf value (if nonempty). -/
def headLeaf (t : TwoThreeTree α μ) : Option α :=
  (headLeafWithVisits t).1

/-- `headLeafWithVisits` visits at most `t.height + 1` nodes. -/
theorem headLeafWithVisits_visits_le (t : TwoThreeTree α μ) :
    (headLeafWithVisits t).2 ≤ t.height + 1 := by
  induction t with
  | empty => simp [headLeafWithVisits]
  | leaf => simp [headLeafWithVisits]
  | node2 _ _ _ l r ihl _ =>
      simp only [headLeafWithVisits, height_node2]
      omega
  | node3 _ _ _ l m r ihl _ _ =>
      simp only [headLeafWithVisits, height_node3]
      omega

private lemma head?_append_of_ne_nil {β : Type u} {l r : List β} (hl : l ≠ []) :
    (l ++ r).head? = l.head? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => rfl

/-- For balanced trees, `headLeafWithVisits` returns `t.toList.head?`. -/
theorem headLeafWithVisits_fst_eq_head? {t : TwoThreeTree α μ} (ht : t.IsBalanced) :
    (headLeafWithVisits t).1 = t.toList.head? := by
  rcases ht with rfl | ⟨h, ht⟩
  · rfl
  · induction ht with
    | leaf => rfl
    | node2 hl _ ihl _ =>
        simp only [headLeafWithVisits, toList_node2]
        rw [ihl, head?_append_of_ne_nil hl.toList_ne_nil]
    | node3 hl _ _ ihl _ _ =>
        simp only [headLeafWithVisits, toList_node3, List.append_assoc]
        rw [ihl, head?_append_of_ne_nil hl.toList_ne_nil]

/-- Rightmost leaf lookup along the right spine, returning `(getLast?, visits)`. -/
def lastLeafWithVisits : TwoThreeTree α μ → Option α × ℕ
  | .empty => (none, 1)
  | .leaf x _ => (some x, 1)
  | .node2 _ _ _ _ r => let (res, v) := lastLeafWithVisits r; (res, v + 1)
  | .node3 _ _ _ _ _ r => let (res, v) := lastLeafWithVisits r; (res, v + 1)

/-- Rightmost leaf value (if nonempty). -/
def lastLeaf (t : TwoThreeTree α μ) : Option α :=
  (lastLeafWithVisits t).1

/-- `lastLeafWithVisits` visits at most `t.height + 1` nodes. -/
theorem lastLeafWithVisits_visits_le (t : TwoThreeTree α μ) :
    (lastLeafWithVisits t).2 ≤ t.height + 1 := by
  induction t with
  | empty => simp [lastLeafWithVisits]
  | leaf => simp [lastLeafWithVisits]
  | node2 _ _ _ l r _ ihr =>
      simp only [lastLeafWithVisits, height_node2]
      omega
  | node3 _ _ _ l m r _ _ ihr =>
      simp only [lastLeafWithVisits, height_node3]
      omega

private lemma getLast?_append_of_ne_nil {β : Type u} {l r : List β} (hr : r ≠ []) :
    (l ++ r).getLast? = r.getLast? := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have hne : as ++ r ≠ [] := List.append_ne_nil_of_right_ne_nil as hr
      cases h : as ++ r with
      | nil => exact absurd h hne
      | cons b bs =>
          rw [List.cons_append, h, List.getLast?_cons_cons, ← h, ih]

/-- For balanced trees, `lastLeafWithVisits` returns `t.toList.getLast?`. -/
theorem lastLeafWithVisits_fst_eq_getLast? {t : TwoThreeTree α μ} (ht : t.IsBalanced) :
    (lastLeafWithVisits t).1 = t.toList.getLast? := by
  rcases ht with rfl | ⟨h, ht⟩
  · rfl
  · induction ht with
    | leaf => rfl
    | node2 _ hr _ ihr =>
        simp only [lastLeafWithVisits, toList_node2]
        rw [ihr, getLast?_append_of_ne_nil hr.toList_ne_nil]
    | node3 _ _ hr _ _ ihr =>
        simp only [lastLeafWithVisits, toList_node3]
        rw [ihr, getLast?_append_of_ne_nil hr.toList_ne_nil]

/-- Update the rightmost leaf value by `f : α → α` along the right spine while recomputing
caches bottom-up in one root-to-leaf pass, returning `(newTree, visits)`. -/
def replaceLastWithVisits [Monoid μ] (meas : α → μ) (f : α → α) :
    TwoThreeTree α μ → TwoThreeTree α μ × ℕ
  | .empty => (.empty, 1)
  | .leaf x _ => (mkLeaf meas (f x), 1)
  | .node2 _ _ _ l r =>
      let (r', v) := replaceLastWithVisits meas f r
      (mkNode2 l r', v + 1)
  | .node3 _ _ _ l m r =>
      let (r', v) := replaceLastWithVisits meas f r
      (mkNode3 l m r', v + 1)

/-- Rightmost-leaf update discarding visit counts. -/
def replaceLast [Monoid μ] (meas : α → μ) (f : α → α) (t : TwoThreeTree α μ) :
    TwoThreeTree α μ :=
  (replaceLastWithVisits meas f t).1

/-- `replaceLastWithVisits` visits at most `t.height + 1` nodes. -/
theorem replaceLastWithVisits_visits_le [Monoid μ] (meas : α → μ) (f : α → α)
    (t : TwoThreeTree α μ) :
    (replaceLastWithVisits meas f t).2 ≤ t.height + 1 := by
  induction t with
  | empty => simp [replaceLastWithVisits]
  | leaf => simp [replaceLastWithVisits]
  | node2 _ _ _ l r _ ihr =>
      simp only [replaceLastWithVisits, height_node2]
      omega
  | node3 _ _ _ l m r _ _ ihr =>
      simp only [replaceLastWithVisits, height_node3]
      omega

/-- `replaceLastWithVisits` preserves exact uniform depth balance. -/
theorem replaceLastWithVisits_isBalancedAt [Monoid μ] (meas : α → μ) (f : α → α)
    {t : TwoThreeTree α μ} {h : ℕ} (ht : IsBalancedAt t h) :
    IsBalancedAt (replaceLastWithVisits meas f t).1 h := by
  induction ht with
  | leaf => exact .leaf _ _
  | node2 hl _ _ ihr => exact hl.mkNode2 ihr
  | node3 hl hm _ _ _ ihr => exact hl.mkNode3 hm ihr

/-- `replaceLastWithVisits` preserves top-level balance. -/
theorem replaceLastWithVisits_isBalanced [Monoid μ] (meas : α → μ) (f : α → α)
    {t : TwoThreeTree α μ} (ht : t.IsBalanced) :
    (replaceLastWithVisits meas f t).1.IsBalanced := by
  rcases ht with rfl | ⟨h, ht⟩
  · exact .empty
  · exact (replaceLastWithVisits_isBalancedAt meas f ht).isBalanced

/-- `replaceLastWithVisits` preserves `IsValidCache`. -/
theorem replaceLastWithVisits_isValidCache [Monoid μ] (meas : α → μ) (f : α → α)
    {t : TwoThreeTree α μ} (ht : IsValidCache meas t) :
    IsValidCache meas (replaceLastWithVisits meas f t).1 := by
  induction t with
  | empty => exact .empty
  | leaf => simp [replaceLastWithVisits, IsValidCache.mkLeaf]
  | node2 cs ch c l r _ ihr =>
      exact ht.left_of_node2.mkNode2 (ihr ht.right_of_node2)
  | node3 cs ch c l m r _ _ ihr =>
      exact ht.left_of_node3.mkNode3 ht.mid_of_node3 (ihr ht.right_of_node3)

private lemma getLast_append_right_eq {β : Type u} {l r : List β} (hr : r ≠ [])
    (hlr : l ++ r ≠ []) : (l ++ r).getLast hlr = r.getLast hr := by
  induction l with
  | nil => simp
  | cons a as ih =>
      have hne : as ++ r ≠ [] := List.append_ne_nil_of_right_ne_nil as hr
      cases h : as ++ r with
      | nil => exact absurd h hne
      | cons b bs =>
          simpa [List.cons_append, h] using ih hne

/-- For any balanced tree `t` at height `h`, `replaceLastWithVisits` replaces the final element
of `t.toList` with `f` applied to that element. -/
theorem replaceLastWithVisits_toList [Monoid μ] (meas : α → μ) (f : α → α)
    {t : TwoThreeTree α μ} {h : ℕ} (ht : IsBalancedAt t h) :
    (replaceLastWithVisits meas f t).1.toList =
      t.toList.dropLast ++ [f (t.toList.getLast ht.toList_ne_nil)] := by
  induction ht with
  | leaf x _ => simp [replaceLastWithVisits]
  | @node2 n cs ch c l r hl hr _ ihr =>
      simp only [replaceLastWithVisits, toList_mkNode2, toList_node2, ihr,
        List.dropLast_append_of_ne_nil hr.toList_ne_nil]
      rw [getLast_append_right_eq hr.toList_ne_nil]
      simp only [List.append_assoc]
  | @node3 n cs ch c l m r hl hm hr _ _ ihr =>
      simp only [replaceLastWithVisits, toList_mkNode3, toList_node3, ihr,
        List.dropLast_append_of_ne_nil hr.toList_ne_nil]
      rw [getLast_append_right_eq hr.toList_ne_nil]
      simp only [List.append_assoc]

end SpineOps

section JoinAndSnoc

variable {α : Type u} {μ : Type v}

/-- Leaf list represented by a `PushResult`. -/
@[expose] def PushResult.toList : PushResult α μ → List α
  | .single t => t.toList
  | .split a b => a.toList ++ b.toList

/-- Total number of 3-nodes in a `PushResult`. -/
@[expose] def PushResult.node3Count : PushResult α μ → ℕ
  | .single t => t.node3Count
  | .split a b => a.node3Count + b.node3Count

/-- Structural right-spine insertion of `ins` at matching height inside `t`, returning
`(pushResult, visitedNodes, structuralSplits)`. -/
def insertRightWithSplits [MulOneClass μ] :
    TwoThreeTree α μ → TwoThreeTree α μ → PushResult α μ × ℕ × ℕ
  | t, ins =>
      if t.cachedHeight ≤ ins.cachedHeight then
        (.split t ins, 1, 0)
      else
        match t with
        | .empty => (.split .empty ins, 1, 0)
        | .leaf x c => (.split (.leaf x c) ins, 1, 0)
        | .node2 _ _ _ l r =>
            let (res, v, s) := insertRightWithSplits r ins
            match res with
            | .single r' => (.single (mkNode2 l r'), v + 1, s)
            | .split r₁ r₂ => (.single (mkNode3 l r₁ r₂), v + 1, s + 1)
        | .node3 _ _ _ l m r =>
            let (res, v, s) := insertRightWithSplits r ins
            match res with
            | .single r' => (.single (mkNode3 l m r'), v + 1, s)
            | .split r₁ r₂ => (.split (mkNode2 l m) (mkNode2 r₁ r₂), v + 1, s + 1)

/-- Structural left-spine insertion of `ins` at matching height inside `t`, returning
`(pushResult, visitedNodes, structuralSplits)`. -/
def insertLeftWithSplits [MulOneClass μ] :
    TwoThreeTree α μ → TwoThreeTree α μ → PushResult α μ × ℕ × ℕ
  | ins, t =>
      if t.cachedHeight ≤ ins.cachedHeight then
        (.split ins t, 1, 0)
      else
        match t with
        | .empty => (.split ins .empty, 1, 0)
        | .leaf x c => (.split ins (.leaf x c), 1, 0)
        | .node2 _ _ _ l r =>
            let (res, v, s) := insertLeftWithSplits ins l
            match res with
            | .single l' => (.single (mkNode2 l' r), v + 1, s)
            | .split l₁ l₂ => (.single (mkNode3 l₁ l₂ r), v + 1, s + 1)
        | .node3 _ _ _ l m r =>
            let (res, v, s) := insertLeftWithSplits ins l
            match res with
            | .single l' => (.single (mkNode3 l' m r), v + 1, s)
            | .split l₁ l₂ => (.split (mkNode2 l₁ l₂) (mkNode2 m r), v + 1, s + 1)

private lemma insertRightWithSplits_spec [Monoid μ] (meas : α → μ)
    {t ins : TwoThreeTree α μ} {ht hins : ℕ}
    (hbt : IsBalancedAt t ht) (hbi : IsBalancedAt ins hins)
    (hvt : IsValidCache meas t) (hvi : IsValidCache meas ins) (hle : hins ≤ ht) :
    let p := insertRightWithSplits t ins
    let res := p.1
    let v := p.2.1
    let s := p.2.2
    res.toList = t.toList ++ ins.toList ∧
      v ≤ ht - hins + 1 ∧
      (match res with
       | .single t' =>
           IsBalancedAt t' ht ∧ IsValidCache meas t' ∧
             s + t'.node3Count ≤ t.node3Count + ins.node3Count + 2
       | .split a b =>
           IsBalancedAt a ht ∧ IsBalancedAt b ht ∧
             IsValidCache meas a ∧ IsValidCache meas b ∧
             s + a.node3Count + b.node3Count ≤ t.node3Count + ins.node3Count) := by
  have hci : ins.cachedHeight = hins := hvi.cachedHeight_eq.trans hbi.height_eq
  induction hbt with
  | leaf x c =>
      have hh0 : hins = 0 := by omega
      subst hh0
      simp [insertRightWithSplits, PushResult.toList, IsBalancedAt.leaf, hvt, hvi, hbi]
  | @node2 n cs ch c l r hl hr _ ihr =>
      have hct : (node2 cs ch c l r).cachedHeight = n + 1 :=
        hvt.cachedHeight_eq.trans (IsBalancedAt.node2 hl hr).height_eq
      have hvl := hvt.left_of_node2
      have hvr := hvt.right_of_node2
      rw [insertRightWithSplits]
      by_cases hdone : (node2 cs ch c l r).cachedHeight ≤ ins.cachedHeight
      · have heq : n + 1 = hins := by omega
        subst heq
        simp only [hdone, ↓reduceIte, PushResult.toList, node3Count_node2]
        exact ⟨trivial, by omega, hl.node2 hr, hbi, hvt, hvi, by omega⟩
      · simp only [hdone, ↓reduceIte]
        have hle' : hins ≤ n := by omega
        rcases ihr hvr hle' with ⟨ihList, ihV, ihMatch⟩
        rcases hres : insertRightWithSplits r ins with ⟨res, v', s'⟩
        simp only [hres] at ihList ihV ihMatch ⊢
        cases res with
        | single r' =>
            rcases ihMatch with ⟨hbr', hvr', ihS⟩
            simp only [PushResult.toList, toList_mkNode2, toList_node2,
              node3Count_mkNode2, node3Count_node2] at ihList ⊢
            refine ⟨by simp [ihList, List.append_assoc], by omega,
              hl.mkNode2 hbr', hvl.mkNode2 hvr', by omega⟩
        | split r₁ r₂ =>
            rcases ihMatch with ⟨hbr₁, hbr₂, hvr₁, hvr₂, ihS⟩
            simp only [PushResult.toList, toList_mkNode3, toList_node2,
              node3Count_mkNode3, node3Count_node2] at ihList ⊢
            refine ⟨by simp [ihList, List.append_assoc], by omega,
              hl.mkNode3 hbr₁ hbr₂, hvl.mkNode3 hvr₁ hvr₂, by omega⟩
  | @node3 n cs ch c l m r hl hm hr _ _ ihr =>
      have hct : (node3 cs ch c l m r).cachedHeight = n + 1 :=
        hvt.cachedHeight_eq.trans (IsBalancedAt.node3 hl hm hr).height_eq
      have hvl := hvt.left_of_node3
      have hvm := hvt.mid_of_node3
      have hvr := hvt.right_of_node3
      rw [insertRightWithSplits]
      by_cases hdone : (node3 cs ch c l m r).cachedHeight ≤ ins.cachedHeight
      · have heq : n + 1 = hins := by omega
        subst heq
        simp only [hdone, ↓reduceIte, PushResult.toList, node3Count_node3]
        exact ⟨trivial, by omega, hl.node3 hm hr, hbi, hvt, hvi, by omega⟩
      · simp only [hdone, ↓reduceIte]
        have hle' : hins ≤ n := by omega
        rcases ihr hvr hle' with ⟨ihList, ihV, ihMatch⟩
        rcases hres : insertRightWithSplits r ins with ⟨res, v', s'⟩
        simp only [hres] at ihList ihV ihMatch ⊢
        cases res with
        | single r' =>
            rcases ihMatch with ⟨hbr', hvr', ihS⟩
            simp only [PushResult.toList, toList_mkNode3, toList_node3,
              node3Count_mkNode3, node3Count_node3] at ihList ⊢
            refine ⟨by simp [ihList, List.append_assoc], by omega,
              hl.mkNode3 hm hbr', hvl.mkNode3 hvm hvr', by omega⟩
        | split r₁ r₂ =>
            rcases ihMatch with ⟨hbr₁, hbr₂, hvr₁, hvr₂, ihS⟩
            simp only [PushResult.toList, toList_mkNode2, toList_node3,
              node3Count_mkNode2, node3Count_node3] at ihList ⊢
            refine ⟨by simp [ihList, List.append_assoc], by omega,
              hl.mkNode2 hm, hbr₁.mkNode2 hbr₂, hvl.mkNode2 hvm, hvr₁.mkNode2 hvr₂, by omega⟩

private lemma insertLeftWithSplits_spec [Monoid μ] (meas : α → μ)
    {ins t : TwoThreeTree α μ} {hins ht : ℕ}
    (hbi : IsBalancedAt ins hins) (hbt : IsBalancedAt t ht)
    (hvi : IsValidCache meas ins) (hvt : IsValidCache meas t) (hle : hins ≤ ht) :
    let p := insertLeftWithSplits ins t
    let res := p.1
    let v := p.2.1
    let s := p.2.2
    res.toList = ins.toList ++ t.toList ∧
      v ≤ ht - hins + 1 ∧
      (match res with
       | .single t' =>
           IsBalancedAt t' ht ∧ IsValidCache meas t' ∧
             s + t'.node3Count ≤ ins.node3Count + t.node3Count + 2
       | .split a b =>
           IsBalancedAt a ht ∧ IsBalancedAt b ht ∧
             IsValidCache meas a ∧ IsValidCache meas b ∧
             s + a.node3Count + b.node3Count ≤ ins.node3Count + t.node3Count) := by
  have hci : ins.cachedHeight = hins := hvi.cachedHeight_eq.trans hbi.height_eq
  induction hbt with
  | leaf x c =>
      have hh0 : hins = 0 := by omega
      subst hh0
      simp [insertLeftWithSplits, PushResult.toList, IsBalancedAt.leaf, hvi, hvt, hbi]
  | @node2 n cs ch c l r hl hr ihl _ =>
      have hct : (node2 cs ch c l r).cachedHeight = n + 1 :=
        hvt.cachedHeight_eq.trans (IsBalancedAt.node2 hl hr).height_eq
      have hvl := hvt.left_of_node2
      have hvr := hvt.right_of_node2
      rw [insertLeftWithSplits]
      by_cases hdone : (node2 cs ch c l r).cachedHeight ≤ ins.cachedHeight
      · have heq : n + 1 = hins := by omega
        subst heq
        simp only [hdone, ↓reduceIte, PushResult.toList, node3Count_node2]
        exact ⟨trivial, by omega, hbi, hl.node2 hr, hvi, hvt, by omega⟩
      · simp only [hdone, ↓reduceIte]
        have hle' : hins ≤ n := by omega
        rcases ihl hvl hle' with ⟨ihList, ihV, ihMatch⟩
        rcases hres : insertLeftWithSplits ins l with ⟨res, v', s'⟩
        simp only [hres] at ihList ihV ihMatch ⊢
        cases res with
        | single l' =>
            rcases ihMatch with ⟨hbl', hvl', ihS⟩
            simp only [PushResult.toList, toList_mkNode2, toList_node2,
              node3Count_mkNode2, node3Count_node2] at ihList ⊢
            refine ⟨by simp [ihList, List.append_assoc], by omega,
              hbl'.mkNode2 hr, hvl'.mkNode2 hvr, by omega⟩
        | split l₁ l₂ =>
            rcases ihMatch with ⟨hbl₁, hbl₂, hvl₁, hvl₂, ihS⟩
            simp only [PushResult.toList, toList_mkNode3, toList_node2,
              node3Count_mkNode3, node3Count_node2] at ihList ⊢
            refine ⟨by simp [ihList, List.append_assoc], by omega,
              hbl₁.mkNode3 hbl₂ hr, hvl₁.mkNode3 hvl₂ hvr, by omega⟩
  | @node3 n cs ch c l m r hl hm hr ihl _ _ =>
      have hct : (node3 cs ch c l m r).cachedHeight = n + 1 :=
        hvt.cachedHeight_eq.trans (IsBalancedAt.node3 hl hm hr).height_eq
      have hvl := hvt.left_of_node3
      have hvm := hvt.mid_of_node3
      have hvr := hvt.right_of_node3
      rw [insertLeftWithSplits]
      by_cases hdone : (node3 cs ch c l m r).cachedHeight ≤ ins.cachedHeight
      · have heq : n + 1 = hins := by omega
        subst heq
        simp only [hdone, ↓reduceIte, PushResult.toList, node3Count_node3]
        exact ⟨trivial, by omega, hbi, hl.node3 hm hr, hvi, hvt, by omega⟩
      · simp only [hdone, ↓reduceIte]
        have hle' : hins ≤ n := by omega
        rcases ihl hvl hle' with ⟨ihList, ihV, ihMatch⟩
        rcases hres : insertLeftWithSplits ins l with ⟨res, v', s'⟩
        simp only [hres] at ihList ihV ihMatch ⊢
        cases res with
        | single l' =>
            rcases ihMatch with ⟨hbl', hvl', ihS⟩
            simp only [PushResult.toList, toList_mkNode3, toList_node3,
              node3Count_mkNode3, node3Count_node3] at ihList ⊢
            refine ⟨by simp [ihList, List.append_assoc], by omega,
              hbl'.mkNode3 hm hr, hvl'.mkNode3 hvm hvr, by omega⟩
        | split l₁ l₂ =>
            rcases ihMatch with ⟨hbl₁, hbl₂, hvl₁, hvl₂, ihS⟩
            simp only [PushResult.toList, toList_mkNode2, toList_node3,
              node3Count_mkNode2, node3Count_node3] at ihList ⊢
            refine ⟨by simp [ihList, List.append_assoc], by omega,
              hbl₁.mkNode2 hbl₂, hm.mkNode2 hr, hvl₁.mkNode2 hvl₂, hvm.mkNode2 hvr, by omega⟩

/-- Height-matched structural join of two balanced trees, returning `(joinedTree, visitedNodes)`.
Only the shorter spine of the taller tree is descended. -/
def joinWithVisits [MulOneClass μ] :
    TwoThreeTree α μ → TwoThreeTree α μ → TwoThreeTree α μ × ℕ
  | .empty, t₂ => (t₂, 1)
  | t₁, .empty => (t₁, 1)
  | t₁, t₂ =>
      if t₂.cachedHeight ≤ t₁.cachedHeight then
        let (res, v, _) := insertRightWithSplits t₁ t₂
        match res with
        | .single t => (t, v + 1)
        | .split a b => (mkNode2 a b, v + 1)
      else
        let (res, v, _) := insertLeftWithSplits t₁ t₂
        match res with
        | .single t => (t, v + 1)
        | .split a b => (mkNode2 a b, v + 1)

private lemma joinWithVisits_empty_left [MulOneClass μ] (t : TwoThreeTree α μ) :
    joinWithVisits .empty t = (t, 1) := by
  cases t <;> rfl

private lemma joinWithVisits_empty_right [MulOneClass μ] (t : TwoThreeTree α μ) :
    joinWithVisits t .empty = (t, 1) := by
  cases t <;> rfl

private lemma joinWithVisits_of_ne_empty [MulOneClass μ] {t₁ t₂ : TwoThreeTree α μ}
    (h₁ : t₁ ≠ .empty) (h₂ : t₂ ≠ .empty) :
    joinWithVisits t₁ t₂ =
      if t₂.cachedHeight ≤ t₁.cachedHeight then
        let (res, v, _) := insertRightWithSplits t₁ t₂
        match res with
        | .single t => (t, v + 1)
        | .split a b => (mkNode2 a b, v + 1)
      else
        let (res, v, _) := insertLeftWithSplits t₁ t₂
        match res with
        | .single t => (t, v + 1)
        | .split a b => (mkNode2 a b, v + 1) := by
  cases t₁ with
  | empty => exact absurd rfl h₁
  | leaf | node2 | node3 =>
      cases t₂ with
      | empty => exact absurd rfl h₂
      | leaf | node2 | node3 => rfl

private lemma insertRightWithSplits_node2_single [Monoid μ] (meas : α → μ)
    {cs ch n : ℕ} {c : μ} {l r ins : TwoThreeTree α μ} {hins : ℕ}
    (hbt : IsBalancedAt (.node2 cs ch c l r) (n + 1)) (hbi : IsBalancedAt ins hins)
    (hvt : IsValidCache meas (.node2 cs ch c l r)) (hvi : IsValidCache meas ins)
    (hlt : hins < n + 1) :
    ∃ t', (insertRightWithSplits (.node2 cs ch c l r) ins).1 = .single t' := by
  have hct : (node2 cs ch c l r).cachedHeight = n + 1 := hvt.cachedHeight_eq.trans hbt.height_eq
  have hci : ins.cachedHeight = hins := hvi.cachedHeight_eq.trans hbi.height_eq
  have hnot : ¬ (node2 cs ch c l r).cachedHeight ≤ ins.cachedHeight := by omega
  simp only [insertRightWithSplits, hnot, ↓reduceIte]
  rcases insertRightWithSplits r ins with ⟨res, v, s⟩
  cases res <;> exact ⟨_, rfl⟩

private lemma insertLeftWithSplits_node2_single [Monoid μ] (meas : α → μ)
    {cs ch n : ℕ} {c : μ} {ins l r : TwoThreeTree α μ} {hins : ℕ}
    (hbi : IsBalancedAt ins hins) (hbt : IsBalancedAt (.node2 cs ch c l r) (n + 1))
    (hvi : IsValidCache meas ins) (hvt : IsValidCache meas (.node2 cs ch c l r))
    (hlt : hins < n + 1) :
    ∃ t', (insertLeftWithSplits ins (.node2 cs ch c l r)).1 = .single t' := by
  have hct : (node2 cs ch c l r).cachedHeight = n + 1 := hvt.cachedHeight_eq.trans hbt.height_eq
  have hci : ins.cachedHeight = hins := hvi.cachedHeight_eq.trans hbi.height_eq
  have hnot : ¬ (node2 cs ch c l r).cachedHeight ≤ ins.cachedHeight := by omega
  simp only [insertLeftWithSplits, hnot, ↓reduceIte]
  rcases insertLeftWithSplits ins l with ⟨res, v, s⟩
  cases res <;> exact ⟨_, rfl⟩

/-- Complete correctness, balance, cache validity, rank, and visit-count specification for
`joinWithVisits`. -/
theorem joinWithVisits_spec [Monoid μ] (meas : α → μ)
    {t₁ t₂ : TwoThreeTree α μ} (hb₁ : t₁.IsBalanced) (hb₂ : t₂.IsBalanced)
    (hv₁ : IsValidCache meas t₁) (hv₂ : IsValidCache meas t₂) :
    let (res, v) := joinWithVisits t₁ t₂
    res.toList = t₁.toList ++ t₂.toList ∧
      res.IsBalanced ∧
      IsValidCache meas res ∧
      max t₁.rank t₂.rank ≤ res.rank ∧
      res.rank ≤ max t₁.rank t₂.rank + 1 ∧
      v ≤ (max t₁.rank t₂.rank - min t₁.rank t₂.rank) + 2 := by
  rcases hb₁ with rfl | ⟨h₁, hb₁⟩
  · rw [joinWithVisits_empty_left]
    refine ⟨rfl, hb₂, hv₂, ?_, ?_, ?_⟩ <;> simp
  · rcases hb₂ with rfl | ⟨h₂, hb₂⟩
    · rw [joinWithVisits_empty_right]
      refine ⟨by simp, hb₁.isBalanced, hv₁, ?_, ?_, ?_⟩ <;> simp
    · have hc₁ : t₁.cachedHeight = h₁ := hv₁.cachedHeight_eq.trans hb₁.height_eq
      have hc₂ : t₂.cachedHeight = h₂ := hv₂.cachedHeight_eq.trans hb₂.height_eq
      have hr₁ : t₁.rank = h₁ + 1 := hb₁.rank_eq
      have hr₂ : t₂.rank = h₂ + 1 := hb₂.rank_eq
      rw [joinWithVisits_of_ne_empty hb₁.ne_empty hb₂.ne_empty]
      by_cases hle : t₂.cachedHeight ≤ t₁.cachedHeight
      · have h21 : h₂ ≤ h₁ := by omega
        rcases insertRightWithSplits_spec meas hb₁ hb₂ hv₁ hv₂ h21 with ⟨hl, hv, hm⟩
        rcases hres : insertRightWithSplits t₁ t₂ with ⟨res, v', s'⟩
        simp only [hle, ↓reduceIte, hres] at hl hv hm ⊢
        cases res with
        | single t =>
            dsimp only at hl hv hm ⊢
            rcases hm with ⟨hbt, hvt, _⟩
            simp only [PushResult.toList] at hl
            refine ⟨hl, hbt.isBalanced, hvt, ?_, ?_, ?_⟩
            · rw [hbt.rank_eq, hr₁, hr₂]; omega
            · rw [hbt.rank_eq, hr₁, hr₂]; omega
            · rw [hr₁, hr₂]; omega
        | split a b =>
            dsimp only at hl hv hm ⊢
            rcases hm with ⟨hba, hbb, hva, hvb, _⟩
            simp only [PushResult.toList] at hl
            refine ⟨by simpa using hl, (hba.mkNode2 hbb).isBalanced, hva.mkNode2 hvb, ?_, ?_, ?_⟩
            · rw [(hba.mkNode2 hbb).rank_eq, hr₁, hr₂]; omega
            · rw [(hba.mkNode2 hbb).rank_eq, hr₁, hr₂]; omega
            · rw [hr₁, hr₂]; omega
      · have h12 : h₁ ≤ h₂ := by omega
        rcases insertLeftWithSplits_spec meas hb₁ hb₂ hv₁ hv₂ h12 with ⟨hl, hv, hm⟩
        rcases hres : insertLeftWithSplits t₁ t₂ with ⟨res, v', s'⟩
        simp only [hle, ↓reduceIte, hres] at hl hv hm ⊢
        cases res with
        | single t =>
            dsimp only at hl hv hm ⊢
            rcases hm with ⟨hbt, hvt, _⟩
            simp only [PushResult.toList] at hl
            refine ⟨hl, hbt.isBalanced, hvt, ?_, ?_, ?_⟩
            · rw [hbt.rank_eq, hr₁, hr₂]; omega
            · rw [hbt.rank_eq, hr₁, hr₂]; omega
            · rw [hr₁, hr₂]; omega
        | split a b =>
            dsimp only at hl hv hm ⊢
            rcases hm with ⟨hba, hbb, hva, hvb, _⟩
            simp only [PushResult.toList] at hl
            refine ⟨by simpa using hl, (hba.mkNode2 hbb).isBalanced, hva.mkNode2 hvb, ?_, ?_, ?_⟩
            · rw [(hba.mkNode2 hbb).rank_eq, hr₁, hr₂]; omega
            · rw [(hba.mkNode2 hbb).rank_eq, hr₁, hr₂]; omega
            · rw [hr₁, hr₂]; omega

/-- Rank preservation for `joinWithVisits` when appending onto a 2-node root whose height
strictly exceeds the inserted subtree's rank. -/
theorem joinWithVisits_left_mkNode2_rank_eq [Monoid μ] (meas : α → μ)
    {t₁ m r : TwoThreeTree α μ} {h' : ℕ}
    (hb₁ : t₁.IsBalanced) (hbm : IsBalancedAt m h') (hbr : IsBalancedAt r h')
    (hv₁ : IsValidCache meas t₁) (hvm : IsValidCache meas m) (hvr : IsValidCache meas r)
    (hrank : t₁.rank ≤ h' + 1) :
    (joinWithVisits t₁ (mkNode2 m r)).1.rank = h' + 2 := by
  have hb2 : IsBalancedAt (mkNode2 m r) (h' + 1) := hbm.mkNode2 hbr
  have hv2 : IsValidCache meas (mkNode2 m r) := hvm.mkNode2 hvr
  rcases hb₁ with rfl | ⟨h₁, hb₁⟩
  · rw [joinWithVisits_empty_left, hb2.rank_eq]
  · have hlt : h₁ < h' + 1 := by
      have := hb₁.rank_eq
      omega
    have hc₁ : t₁.cachedHeight = h₁ := hv₁.cachedHeight_eq.trans hb₁.height_eq
    have hc₂ : (mkNode2 m r).cachedHeight = h' + 1 := hv2.cachedHeight_eq.trans hb2.height_eq
    have hnot : ¬ (mkNode2 m r).cachedHeight ≤ t₁.cachedHeight := by omega
    rw [joinWithVisits_of_ne_empty hb₁.ne_empty hb2.ne_empty]
    simp only [hnot, ↓reduceIte]
    obtain ⟨t', ht'⟩ := insertLeftWithSplits_node2_single meas hb₁ hb2 hv₁ hv2 hlt
    have hspec := (insertLeftWithSplits_spec meas hb₁ hb2 hv₁ hv2 hlt.le).2.2
    rcases hres : insertLeftWithSplits t₁ (mkNode2 m r) with ⟨res, v', s'⟩
    have hres1 : (insertLeftWithSplits t₁ (mkNode2 m r)).1 = res := by simp [hres]
    cases res with
    | single t =>
        simp only [hres] at hspec ⊢
        exact hspec.1.rank_eq
    | split a b =>
        simp only [mkNode2_def] at hres1
        rw [hres1] at ht'
        cases ht'

/-- Rank preservation for `joinWithVisits` when appending onto a 2-node root on the left whose
height strictly exceeds the right subtree's rank. -/
theorem joinWithVisits_right_mkNode2_rank_eq [Monoid μ] (meas : α → μ)
    {l m t₂ : TwoThreeTree α μ} {h' : ℕ}
    (hbl : IsBalancedAt l h') (hbm : IsBalancedAt m h') (hb₂ : t₂.IsBalanced)
    (hvl : IsValidCache meas l) (hvm : IsValidCache meas m) (hv₂ : IsValidCache meas t₂)
    (hrank : t₂.rank ≤ h' + 1) :
    (joinWithVisits (mkNode2 l m) t₂).1.rank = h' + 2 := by
  have hb1 : IsBalancedAt (mkNode2 l m) (h' + 1) := hbl.mkNode2 hbm
  have hv1 : IsValidCache meas (mkNode2 l m) := hvl.mkNode2 hvm
  rcases hb₂ with rfl | ⟨h₂, hb₂⟩
  · rw [joinWithVisits_empty_right, hb1.rank_eq]
  · have hlt : h₂ < h' + 1 := by
      have := hb₂.rank_eq
      omega
    have hc₁ : (mkNode2 l m).cachedHeight = h' + 1 := hv1.cachedHeight_eq.trans hb1.height_eq
    have hc₂ : t₂.cachedHeight = h₂ := hv₂.cachedHeight_eq.trans hb₂.height_eq
    have hle : t₂.cachedHeight ≤ (mkNode2 l m).cachedHeight := by omega
    rw [joinWithVisits_of_ne_empty hb1.ne_empty hb₂.ne_empty]
    simp only [hle, ↓reduceIte]
    obtain ⟨t', ht'⟩ := insertRightWithSplits_node2_single meas hb1 hb₂ hv1 hv₂ hlt
    have hspec := (insertRightWithSplits_spec meas hb1 hb₂ hv1 hv₂ hlt.le).2.2
    rcases hres : insertRightWithSplits (mkNode2 l m) t₂ with ⟨res, v', s'⟩
    have hres1 : (insertRightWithSplits (mkNode2 l m) t₂).1 = res := by simp [hres]
    cases res with
    | single t =>
        simp only [hres] at hspec ⊢
        exact hspec.1.rank_eq
    | split a b =>
        simp only [mkNode2_def] at hres1
        rw [hres1] at ht'
        cases ht'

/-- Append one element `x` at the right end, returning `(newTree, visitedNodes, structuralSplits)`.
-/
def snocWithSplits [Monoid μ] (meas : α → μ) :
    TwoThreeTree α μ → α → TwoThreeTree α μ × ℕ × ℕ
  | .empty, x => (mkLeaf meas x, 1, 0)
  | t, x =>
      let (res, v, s) := insertRightWithSplits t (mkLeaf meas x)
      match res with
      | .single t' => (t', v + 1, s)
      | .split a b => (mkNode2 a b, v + 1, s)

/-- Append one element `x` at the right end, returning `(newTree, visitedNodes)`. -/
def snocWithVisits [Monoid μ] (meas : α → μ) (t : TwoThreeTree α μ) (x : α) :
    TwoThreeTree α μ × ℕ :=
  let (t', v, _) := snocWithSplits meas t x
  (t', v)

/-- Complete correctness, balance, cache validity, `O(log n)` visit count, and amortized `O(1)`
split-potential bound for `snocWithSplits`. -/
theorem snocWithSplits_spec [Monoid μ] (meas : α → μ) {t : TwoThreeTree α μ}
    (hb : t.IsBalanced) (hv : IsValidCache meas t) (x : α) :
    let (t', v, s) := snocWithSplits meas t x
    t'.toList = t.toList ++ [x] ∧
      t'.IsBalanced ∧
      IsValidCache meas t' ∧
      v ≤ t.height + 2 ∧
      s + t'.node3Count ≤ t.node3Count + 2 := by
  rcases hb with rfl | ⟨h, hb⟩
  · simp [snocWithSplits, mkLeaf, IsBalanced.leaf, IsValidCache.leaf]
  · have hsnoc : snocWithSplits meas t x =
        let (res, v, s) := insertRightWithSplits t (mkLeaf meas x)
        match res with
        | .single t' => (t', v + 1, s)
        | .split a b => (mkNode2 a b, v + 1, s) := by
      have hne := hb.ne_empty
      cases t with
      | empty => exact absurd rfl hne
      | leaf => rfl
      | node2 => rfl
      | node3 => rfl
    rw [hsnoc]
    have hbleaf : IsBalancedAt (mkLeaf meas x) 0 := IsBalancedAt.leaf x (meas x)
    rcases insertRightWithSplits_spec meas hb hbleaf hv (IsValidCache.mkLeaf meas x)
      (Nat.zero_le h) with ⟨hl, hvis, hm⟩
    have hht : t.height = h := hb.height_eq
    rcases hres : insertRightWithSplits t (mkLeaf meas x) with ⟨res, v', s'⟩
    simp only [hres] at hl hvis hm ⊢
    cases res with
    | single t' =>
        dsimp only at hl hvis hm ⊢
        rcases hm with ⟨hbt', hvt', hs⟩
        simp only [PushResult.toList, toList_mkLeaf] at hl
        simp only [mkLeaf, node3Count_leaf] at hs
        refine ⟨hl, hbt'.isBalanced, hvt', by omega, by omega⟩
    | split a b =>
        dsimp only at hl hvis hm ⊢
        rcases hm with ⟨hba, hbb, hva, hvb, hs⟩
        simp only [PushResult.toList, toList_mkLeaf] at hl
        refine ⟨by simpa using hl, (hba.mkNode2 hbb).isBalanced, hva.mkNode2 hvb, by omega, ?_⟩
        simp only [node3Count_mkNode2, node3Count_leaf, mkLeaf] at hs ⊢
        omega

/-- Amortized structural-split bound for `snocWithSplits` via `node3Count` potential:
`splits + newTree.node3Count ≤ oldTree.node3Count + 2`. -/
theorem snocWithSplits_amortized_potential [Monoid μ] (meas : α → μ)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t) (x : α) :
    (snocWithSplits meas t x).2.2 + (snocWithSplits meas t x).1.node3Count ≤ t.node3Count + 2 :=
  (snocWithSplits_spec meas hb hv x).2.2.2.2

/-- `snocWithVisits` appends `[x]` to `t.toList`. -/
theorem snocWithVisits_toList [Monoid μ] (meas : α → μ) {t : TwoThreeTree α μ}
    (hb : t.IsBalanced) (hv : IsValidCache meas t) (x : α) :
    (snocWithVisits meas t x).1.toList = t.toList ++ [x] :=
  (snocWithSplits_spec meas hb hv x).1

/-- `snocWithVisits` preserves `IsBalanced`. -/
theorem snocWithVisits_isBalanced [Monoid μ] (meas : α → μ) {t : TwoThreeTree α μ}
    (hb : t.IsBalanced) (hv : IsValidCache meas t) (x : α) :
    (snocWithVisits meas t x).1.IsBalanced :=
  (snocWithSplits_spec meas hb hv x).2.1

/-- `snocWithVisits` preserves `IsValidCache`. -/
theorem snocWithVisits_isValidCache [Monoid μ] (meas : α → μ) {t : TwoThreeTree α μ}
    (hb : t.IsBalanced) (hv : IsValidCache meas t) (x : α) :
    IsValidCache meas (snocWithVisits meas t x).1 :=
  (snocWithSplits_spec meas hb hv x).2.2.1

/-- `snocWithVisits` visits at most `t.height + 2` nodes. -/
theorem snocWithVisits_visits_le [Monoid μ] (meas : α → μ) {t : TwoThreeTree α μ}
    (hb : t.IsBalanced) (hv : IsValidCache meas t) (x : α) :
    (snocWithVisits meas t x).2 ≤ t.height + 2 :=
  (snocWithSplits_spec meas hb hv x).2.2.2.1

/-- Balanced 2-3 tree construction from a list by sequential `snocWithVisits`. -/
def ofList [Monoid μ] (meas : α → μ) (xs : List α) : TwoThreeTree α μ :=
  xs.foldl (fun t x => (snocWithVisits meas t x).1) .empty

private lemma foldl_snoc_spec [Monoid μ] (meas : α → μ) (xs : List α)
    {t : TwoThreeTree α μ} (hb : t.IsBalanced) (hv : IsValidCache meas t) :
    let res := xs.foldl (fun acc x => (snocWithVisits meas acc x).1) t
    res.toList = t.toList ++ xs ∧ res.IsBalanced ∧ IsValidCache meas res := by
  induction xs generalizing t with
  | nil => simp [hb, hv]
  | cons x xs ih =>
      simp only [List.foldl_cons]
      have hb' := snocWithVisits_isBalanced meas hb hv x
      have hv' := snocWithVisits_isValidCache meas hb hv x
      rcases ih hb' hv' with ⟨hl, hbr, hvr⟩
      refine ⟨?_, hbr, hvr⟩
      rw [hl, snocWithVisits_toList meas hb hv x, List.append_assoc, List.singleton_append]

/-- `ofList` stores the exact input sequence `xs`. -/
theorem ofList_toList [Monoid μ] (meas : α → μ) (xs : List α) :
    (ofList meas xs).toList = xs := by
  have := (foldl_snoc_spec meas xs IsBalanced.empty .empty).1
  simpa [ofList] using this

/-- `ofList` always produces a uniformly balanced 2-3 tree. -/
theorem ofList_isBalanced [Monoid μ] (meas : α → μ) (xs : List α) :
    (ofList meas xs).IsBalanced :=
  (foldl_snoc_spec meas xs IsBalanced.empty .empty).2.1

/-- `ofList` always produces valid caches. -/
theorem ofList_isValidCache [Monoid μ] (meas : α → μ) (xs : List α) :
    IsValidCache meas (ofList meas xs) :=
  (foldl_snoc_spec meas xs IsBalanced.empty .empty).2.2

end JoinAndSnoc

end TwoThreeTree

end Data

section ConvenienceAPI

open Data
open Data.TwoThreeTree

namespace PaperLib.Data.TwoThreeTree

variable {α μ : Type*}

/-- On a balanced tree, the leftmost leaf is the head of its leaf sequence. -/
theorem headLeaf_eq_head? {t : TwoThreeTree α μ} (ht : t.IsBalanced) :
    headLeaf t = t.toList.head? :=
  headLeafWithVisits_fst_eq_head? ht

/-- On a balanced tree, the rightmost leaf is the last element of its leaf sequence. -/
theorem lastLeaf_eq_getLast? {t : TwoThreeTree α μ} (ht : t.IsBalanced) :
    lastLeaf t = t.toList.getLast? :=
  lastLeafWithVisits_fst_eq_getLast? ht

/-- Updating the rightmost leaf of a nonempty balanced tree changes precisely the final
element of its leaf sequence. -/
theorem replaceLast_toList [Monoid μ] (meas : α → μ) (f : α → α)
    {t : TwoThreeTree α μ} {h : ℕ} (ht : IsBalancedAt t h) :
    (replaceLast meas f t).toList = t.toList.dropLast ++ [f (t.toList.getLast ht.toList_ne_nil)] :=
  replaceLastWithVisits_toList meas f ht

/-- Right-spine insertion preserves leaf order regardless of balance, cached heights or
cache validity: the inserted sequence goes after the original sequence. -/
theorem insertRightWithSplits_toList [MulOneClass μ] (t ins : TwoThreeTree α μ) :
    (insertRightWithSplits t ins).1.toList = t.toList ++ ins.toList := by
  induction t with
  | empty => simp [insertRightWithSplits, PushResult.toList]
  | leaf => simp [insertRightWithSplits, PushResult.toList]
  | node2 cs ch c l r _ ih =>
    rw [insertRightWithSplits]
    split
    · rfl
    · rcases he : insertRightWithSplits r ins with ⟨res, v, s⟩
      simp only [he] at ih ⊢
      cases res <;> simpa [PushResult.toList] using congrArg (fun xs ↦ l.toList ++ xs) ih
  | node3 cs ch c l m r _ _ ih =>
    rw [insertRightWithSplits]
    split
    · rfl
    · rcases he : insertRightWithSplits r ins with ⟨res, v, s⟩
      simp only [he] at ih ⊢
      cases res <;>
        simpa [PushResult.toList] using congrArg (fun xs ↦ l.toList ++ m.toList ++ xs) ih

/-- Left-spine insertion preserves leaf order regardless of balance, cached heights or
cache validity: the inserted sequence goes before the original sequence. -/
theorem insertLeftWithSplits_toList [MulOneClass μ] (ins t : TwoThreeTree α μ) :
    (insertLeftWithSplits ins t).1.toList = ins.toList ++ t.toList := by
  induction t with
  | empty => simp [insertLeftWithSplits, PushResult.toList]
  | leaf => simp [insertLeftWithSplits, PushResult.toList]
  | node2 cs ch c l r ih _ =>
    rw [insertLeftWithSplits]
    split
    · rfl
    · rcases he : insertLeftWithSplits ins l with ⟨res, v, s⟩
      simp only [he] at ih ⊢
      cases res <;> simpa [PushResult.toList] using congrArg (fun xs ↦ xs ++ r.toList) ih
  | node3 cs ch c l m r ih _ _ =>
    rw [insertLeftWithSplits]
    split
    · rfl
    · rcases he : insertLeftWithSplits ins l with ⟨res, v, s⟩
      simp only [he] at ih ⊢
      cases res <;>
        simpa [PushResult.toList] using congrArg (fun xs ↦ xs ++ m.toList ++ r.toList) ih

end PaperLib.Data.TwoThreeTree

end ConvenienceAPI

end
