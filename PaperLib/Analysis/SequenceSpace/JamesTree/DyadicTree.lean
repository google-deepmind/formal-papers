module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.List

/-!
# Dyadic Tree, Segments, Branches, Complete Subtrees, and Partitions

This module develops the order-theoretic, combinatorial, and topological foundations of the infinite
binary dyadic tree `DyadicTree` ($2^{<\omega}$) and its compact Hausdorff space of segment
partitions `TreePartition` used in James tree space theory:

1. **Dyadic tree carrier and prefix partial order (`DyadicTree`, `DyadicTree.root`,
   `DyadicTree.depth`, `DyadicTree.leftChild`, `DyadicTree.rightChild`, `DyadicTree.children`,
   `DyadicTree.parent`, `DyadicTree.wedge`, `DyadicTree.levelBall`)**: the countable binary tree
   ordered by word prefix (`u ≤ v ↔ u.toList <+: v.toList`), with tree-order characterization
   lemmas (`DyadicTree.le_or_le_of_le_of_le`, `DyadicTree.lt_iff_leftChild_or_rightChild`,
   `DyadicTree.le_parent_of_lt`), interval finiteness (`DyadicTree.finite_Icc`,
   `DyadicTree.finite_Iio`), and minimal-element existence
   (`DyadicTree.exists_minimal_of_nonempty`).
2. **Segments, branches, complete subtrees, and hulls (`DyadicTree.IsSegment`,
   `DyadicTree.IsBranch`, `DyadicTree.branchOfSeq`, `DyadicTree.IsCompleteSubtree`,
   `DyadicTree.completeSubtreeHull`)**: linearly ordered order-convex segments, maximal segments
   (branches) and their bijection with binary sequences `ℕ → Bool`, order-convex complete subtrees
   (including wedges, wedge complements, incomparable sets, and order intervals), order-convex
   hulls, extrema of segments, and segment concatenation
   (`DyadicTree.isSegment_union_of_max_eq_min`).
3. **Tree partitions and compact Hausdorff topology (`TreePartition`, `TreePartition.singletons`,
   `TreePartition.ofSegment`, `TreePartition.restrict`, `TreePartition.Separates`,
   `TreePartition.toRel`)**: countable collections of pairwise disjoint nonempty segments, their
   injective Boolean relation representation `TreePartition.toRel` with closed range in
   `DyadicTree × DyadicTree → Bool`, the induced compact Hausdorff topology (`T2Space`,
   `CompactSpace`), closedness of separation sets (`TreePartition.isClosed_separates`), and
   continuity of finite-support functionals (`TreePartition.continuous_of_depends_on_finset`).

## Main declarations

* `DyadicTree`, `DyadicTree.root`, `DyadicTree.depth`, `DyadicTree.leftChild`,
  `DyadicTree.rightChild`, `DyadicTree.children`, `DyadicTree.parent`, `DyadicTree.wedge`,
  `DyadicTree.levelBall`.
* `DyadicTree.le_or_le_of_le_of_le`, `DyadicTree.lt_iff_leftChild_or_rightChild`,
  `DyadicTree.eq_leftChild_or_rightChild`, `DyadicTree.le_parent_of_lt`,
  `DyadicTree.finite_Icc`, `DyadicTree.finite_Iio`, `DyadicTree.exists_minimal_of_nonempty`.
* `DyadicTree.IsSegment`, `DyadicTree.IsBranch`, `DyadicTree.branchOfSeq`,
  `DyadicTree.isBranch_iff_exists_seq`, `DyadicTree.exists_branch_mem`,
  `DyadicTree.bot_mem_of_isBranch`.
* `DyadicTree.IsCompleteSubtree`, `DyadicTree.completeSubtreeHull`,
  `DyadicTree.isCompleteSubtree_completeSubtreeHull`, `DyadicTree.isCompleteSubtree_wedge`,
  `DyadicTree.isCompleteSubtree_sdiff_wedge`, `DyadicTree.isCompleteSubtree_incomparable`,
  `DyadicTree.isSegment_inter_of_isCompleteSubtree`, `DyadicTree.exists_min_of_isSegment`,
  `DyadicTree.exists_max_of_isSegment_finite`, `DyadicTree.isSegment_union_of_max_eq_min`.
* `TreePartition`, `TreePartition.singletons`, `TreePartition.ofSegment`,
  `TreePartition.restrict`, `TreePartition.Separates`, `TreePartition.toRel`,
  `TreePartition.toRel_injective`, `TreePartition.range_toRel`,
  `TreePartition.isClosed_range_toRel`, `TreePartition.isClosed_separates`,
  `TreePartition.continuous_of_depends_on_finset`.

## Source correspondence

* Self-contained reusable infrastructure for James tree space (`2^{<\omega}` and its compact space
  of segment partitions).

## References

* Spiros A. Argyros, *A Study of the Extreme Points in the Unit Ball of $JT$*, arXiv:2602.23207
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace PaperLib

/-! ### 1. Dyadic Tree Carrier, Prefix Order, and Basic Operations -/

/-- A node in the infinite binary dyadic tree `2^{<ω}`, represented by its finite binary address
`toList : List Bool`. -/
@[ext]
structure DyadicTree where
  /-- The finite sequence of binary choices (`false` for left, `true` for right) from the root
  to this node. -/
  toList : List Bool
  deriving DecidableEq, Inhabited, Repr

namespace DyadicTree

@[simp]
theorem eta (u : DyadicTree) : ⟨u.toList⟩ = u := rfl

/-- `DyadicTree` is countable, via its injective encoding `toList : DyadicTree → List Bool`. -/
instance instCountable : Countable DyadicTree :=
  Function.Injective.countable fun _ _ h ↦ DyadicTree.ext h

/-- Ancestor partial order on `DyadicTree`: `u ≤ v` holds if and only if `u.toList` is a prefix
of `v.toList`. -/
instance instPartialOrder : PartialOrder DyadicTree where
  le u v := u.toList <+: v.toList
  lt u v := u.toList <+: v.toList ∧ u.toList.length < v.toList.length
  le_refl u := List.prefix_refl u.toList
  le_trans _ _ _ huv hvw := huv.trans hvw
  le_antisymm _ _ huv hvu :=
    DyadicTree.ext (List.IsPrefix.eq_of_length huv
      (Nat.le_antisymm (List.IsPrefix.length_le huv) (List.IsPrefix.length_le hvu)))
  lt_iff_le_not_ge u v := by
    constructor
    · rintro ⟨huv, hlen⟩
      exact ⟨huv, fun hvu ↦ Nat.not_lt_of_ge (List.IsPrefix.length_le hvu) hlen⟩
    · rintro ⟨huv, hnvu⟩
      refine ⟨huv, Nat.lt_of_le_of_ne (List.IsPrefix.length_le huv) fun hlen ↦ ?_⟩
      exact hnvu (List.IsPrefix.eq_of_length huv hlen ▸ List.prefix_refl u.toList)

theorem le_def {u v : DyadicTree} : u ≤ v ↔ u.toList <+: v.toList := Iff.rfl

/-- The empty binary word `⟨[]⟩` is the bottom element (root) of `DyadicTree`. -/
instance instOrderBot : OrderBot DyadicTree where
  bot := ⟨[]⟩
  bot_le _ := List.nil_prefix

@[simp]
theorem bot_toList : (⊥ : DyadicTree).toList = [] := rfl

/-- The root node `⊥ = ⟨[]⟩` of `DyadicTree`. -/
def root : DyadicTree := ⊥

theorem root_eq_bot : DyadicTree.root = ⊥ := by rfl

@[simp]
theorem root_toList : DyadicTree.root.toList = [] := by rfl

/-- The depth (word length) of a node in `DyadicTree`. -/
def depth (u : DyadicTree) : ℕ := u.toList.length

theorem depth_def (u : DyadicTree) : u.depth = u.toList.length := by rfl

@[simp]
theorem depth_bot : (⊥ : DyadicTree).depth = 0 := by rfl

@[simp]
theorem depth_eq_zero_iff {u : DyadicTree} : u.depth = 0 ↔ u = ⊥ := by
  simp [depth, DyadicTree.ext_iff]

/-- The left child `u.toList ++ [false]` of a node `u` in `DyadicTree`. -/
def leftChild (u : DyadicTree) : DyadicTree := ⟨u.toList ++ [false]⟩

theorem leftChild_def (u : DyadicTree) : u.leftChild = ⟨u.toList ++ [false]⟩ := by rfl

@[simp]
theorem leftChild_toList (u : DyadicTree) : u.leftChild.toList = u.toList ++ [false] := by rfl

@[simp]
theorem depth_leftChild (u : DyadicTree) : u.leftChild.depth = u.depth + 1 := by
  simp [depth, leftChild]

/-- The right child `u.toList ++ [true]` of a node `u` in `DyadicTree`. -/
def rightChild (u : DyadicTree) : DyadicTree := ⟨u.toList ++ [true]⟩

theorem rightChild_def (u : DyadicTree) : u.rightChild = ⟨u.toList ++ [true]⟩ := by rfl

@[simp]
theorem rightChild_toList (u : DyadicTree) : u.rightChild.toList = u.toList ++ [true] := by rfl

@[simp]
theorem depth_rightChild (u : DyadicTree) : u.rightChild.depth = u.depth + 1 := by
  simp [depth, rightChild]

/-- The two-element finset `{u.leftChild, u.rightChild}` of children of `u`. -/
def children (u : DyadicTree) : Finset DyadicTree := {u.leftChild, u.rightChild}

theorem children_def (u : DyadicTree) : u.children = {u.leftChild, u.rightChild} := by rfl

@[simp]
theorem mem_children {u v : DyadicTree} : v ∈ u.children ↔ v = u.leftChild ∨ v = u.rightChild := by
  simp [children]

/-- The parent `⟨u.toList.dropLast⟩` of a node `u` (sending `⊥` to `⊥`). -/
def parent (u : DyadicTree) : DyadicTree := ⟨u.toList.dropLast⟩

theorem parent_def (u : DyadicTree) : u.parent = ⟨u.toList.dropLast⟩ := by rfl

@[simp]
theorem parent_toList (u : DyadicTree) : u.parent.toList = u.toList.dropLast := by rfl

@[simp]
theorem parent_bot : (⊥ : DyadicTree).parent = ⊥ := by rfl

@[simp]
theorem parent_leftChild (u : DyadicTree) : u.leftChild.parent = u := by
  ext
  simp [leftChild, parent]

@[simp]
theorem parent_rightChild (u : DyadicTree) : u.rightChild.parent = u := by
  ext
  simp [rightChild, parent]

@[simp]
theorem depth_parent (u : DyadicTree) : u.parent.depth = u.depth - 1 := by
  simp [depth, parent]

/-- The upward wedge (principal upper set) `{v | u ≤ v}` rooted at `u`. -/
@[expose]
def wedge (u : DyadicTree) : Set DyadicTree := {v | u ≤ v}

theorem wedge_def (u : DyadicTree) : u.wedge = {v | u ≤ v} := by rfl

@[simp]
theorem mem_wedge {u v : DyadicTree} : v ∈ u.wedge ↔ u ≤ v := Iff.rfl

/-- Every node belongs to its own upward wedge. -/
theorem self_mem_wedge (u : DyadicTree) : u ∈ u.wedge := by
  change u ≤ u
  exact le_rfl

@[simp]
theorem wedge_bot : (⊥ : DyadicTree).wedge = Set.univ := by
  ext v
  simp

/-! ### 2. Order Structure, Tree Geometry, and Finiteness -/

/-- `u ≤ v` holds if and only if `v.toList` extends `u.toList` by some suffix list. -/
theorem le_iff_exists_append {u v : DyadicTree} :
    u ≤ v ↔ ∃ l : List Bool, v.toList = u.toList ++ l :=
  ⟨fun h ↦ ⟨v.toList.drop u.toList.length, (List.prefix_iff_eq_append.mp h).symm⟩,
   fun ⟨l, hl⟩ ↦ ⟨l, hl.symm⟩⟩

/-- Ancestor order implies depth inequality. -/
theorem depth_le_of_le {u v : DyadicTree} (h : u ≤ v) : u.depth ≤ v.depth :=
  List.IsPrefix.length_le h

/-- Two comparable nodes of equal depth are equal. -/
theorem eq_of_le_of_depth_le {u v : DyadicTree} (h : u ≤ v) (hd : v.depth ≤ u.depth) : u = v :=
  DyadicTree.ext (List.IsPrefix.eq_of_length h (Nat.le_antisymm (List.IsPrefix.length_le h) hd))

/-- Strict ancestor order `u < v` is equivalent to `u ≤ v` together with `u.depth < v.depth`. -/
theorem lt_iff_depth_lt {u v : DyadicTree} : u < v ↔ u ≤ v ∧ u.depth < v.depth :=
  Iff.rfl

/-- Strict ancestor order implies strict depth inequality. -/
theorem depth_lt_of_lt {u v : DyadicTree} (h : u < v) : u.depth < v.depth :=
  h.2

/-- Every node precedes its left child. -/
theorem leftChild_le (u : DyadicTree) : u ≤ u.leftChild :=
  ⟨[false], rfl⟩

/-- Every node precedes its right child. -/
theorem rightChild_le (u : DyadicTree) : u ≤ u.rightChild :=
  ⟨[true], rfl⟩

/-- Every node strictly precedes its left child. -/
theorem leftChild_lt (u : DyadicTree) : u < u.leftChild :=
  ⟨u.leftChild_le, by simp⟩

/-- Every node strictly precedes its right child. -/
theorem rightChild_lt (u : DyadicTree) : u < u.rightChild :=
  ⟨u.rightChild_le, by simp⟩

/-- `leftChild` is injective. -/
theorem leftChild_injective : Function.Injective leftChild := by
  intro u v h
  have hlist := congrArg DyadicTree.toList h
  simp only [leftChild_toList, List.append_cancel_right_eq] at hlist
  exact DyadicTree.ext hlist

/-- `rightChild` is injective. -/
theorem rightChild_injective : Function.Injective rightChild := by
  intro u v h
  have hlist := congrArg DyadicTree.toList h
  simp only [rightChild_toList, List.append_cancel_right_eq] at hlist
  exact DyadicTree.ext hlist

/-- The left and right children of a node are distinct. -/
theorem leftChild_ne_rightChild (u : DyadicTree) : u.leftChild ≠ u.rightChild := by
  intro h
  have hlist := congrArg DyadicTree.toList h
  simp [leftChild, rightChild] at hlist

/-- The left and right children of a node are incomparable in the tree order. -/
theorem incomparable_leftChild_rightChild (u : DyadicTree) :
    ¬ (u.leftChild ≤ u.rightChild) ∧ ¬ (u.rightChild ≤ u.leftChild) := by
  refine ⟨fun h ↦ u.leftChild_ne_rightChild ?_, fun h ↦ u.leftChild_ne_rightChild ?_⟩
  · exact eq_of_le_of_depth_le h (by simp)
  · exact (eq_of_le_of_depth_le h (by simp)).symm

/-- Two ancestors of a common descendant are comparable. -/
theorem le_or_le_of_le_of_le {u v w : DyadicTree} (hu : u ≤ w) (hv : v ≤ w) :
    u ≤ v ∨ v ≤ u := by
  rw [le_def, List.prefix_iff_eq_take] at hu hv
  change u.toList = w.toList.take u.depth at hu
  change v.toList = w.toList.take v.depth at hv
  rcases le_total u.depth v.depth with h | h
  · left
    rw [le_def, List.prefix_iff_eq_take]
    calc
      u.toList = w.toList.take u.depth := hu
      _ = (w.toList.take v.depth).take u.depth := by rw [List.take_take, Nat.min_eq_left h]
      _ = v.toList.take u.depth := by rw [← hv]
  · right
    rw [le_def, List.prefix_iff_eq_take]
    calc
      v.toList = w.toList.take v.depth := hv
      _ = (w.toList.take u.depth).take v.depth := by rw [List.take_take, Nat.min_eq_left h]
      _ = u.toList.take v.depth := by rw [← hu]

/-- A node `v` strictly extends `u` if and only if `v` extends `u.leftChild` or
`u.rightChild`. -/
theorem lt_iff_leftChild_or_rightChild {u v : DyadicTree} :
    u < v ↔ u.leftChild ≤ v ∨ u.rightChild ≤ v := by
  constructor
  · rintro ⟨huv, hlen⟩
    change u ≤ v at huv
    rw [le_iff_exists_append] at huv
    rcases huv with ⟨l, hl⟩
    cases l with
    | nil =>
      simp [hl] at hlen
    | cons b l' =>
      cases b
      · left
        exact ⟨l', by simpa [leftChild_toList, List.append_assoc] using hl.symm⟩
      · right
        exact ⟨l', by simpa [rightChild_toList, List.append_assoc] using hl.symm⟩
  · rintro (h | h)
    · exact lt_of_lt_of_le u.leftChild_lt h
    · exact lt_of_lt_of_le u.rightChild_lt h

/-- Every node extends its parent. -/
theorem parent_le (u : DyadicTree) : u.parent ≤ u :=
  ⟨u.toList.drop (u.toList.length - 1), by
    rw [parent_toList, List.dropLast_eq_take, List.take_append_drop]⟩

/-- Every non-root node strictly extends its parent. -/
theorem parent_lt {u : DyadicTree} (hu : u ≠ ⊥) : u.parent < u := by
  refine ⟨u.parent_le, ?_⟩
  change u.parent.depth < u.depth
  rw [depth_parent]
  have hpos : 0 < u.depth := Nat.pos_of_ne_zero (mt depth_eq_zero_iff.mp hu)
  omega

/-- Every non-root node is either the left child or the right child of its parent. -/
theorem eq_leftChild_or_rightChild {u : DyadicTree} (hu : u ≠ ⊥) :
    u = u.parent.leftChild ∨ u = u.parent.rightChild := by
  have hne : u.toList ≠ [] := mt DyadicTree.ext hu
  have hdrop : u.toList.dropLast ++ [u.toList.getLast hne] = u.toList :=
    List.dropLast_append_getLast hne
  cases hb : u.toList.getLast hne
  · left
    apply DyadicTree.ext
    simpa [leftChild_toList, parent_toList, hb] using hdrop.symm
  · right
    apply DyadicTree.ext
    simpa [rightChild_toList, parent_toList, hb] using hdrop.symm

/-- If `u < v`, then `u ≤ v.parent`. -/
theorem le_parent_of_lt {u v : DyadicTree} (h : u < v) : u ≤ v.parent := by
  have hv : v ≠ ⊥ := by
    rintro rfl
    have := depth_lt_of_lt h
    simp at this
  rcases le_or_le_of_le_of_le h.le (parent_lt hv).le with huv | hvu
  · exact huv
  · have hd2 : u.depth < v.depth := depth_lt_of_lt h
    have hdeq : u.depth ≤ v.parent.depth := by rw [depth_parent]; omega
    exact (eq_of_le_of_depth_le hvu hdeq).symm.le

/-- Two incomparable nodes have disjoint upward wedges. -/
theorem disjoint_wedge_of_incomparable {u v : DyadicTree}
    (huv : ¬ (u ≤ v)) (hvu : ¬ (v ≤ u)) : Disjoint u.wedge v.wedge := by
  rw [Set.disjoint_left]
  intro w huw hvw
  rcases le_or_le_of_le_of_le huw hvw with h | h
  · exact huv h
  · exact hvu h

/-- The upward wedges of `u.leftChild` and `u.rightChild` are disjoint. -/
theorem disjoint_wedge_leftChild_rightChild (u : DyadicTree) :
    Disjoint u.leftChild.wedge u.rightChild.wedge :=
  disjoint_wedge_of_incomparable
    (incomparable_leftChild_rightChild u).1 (incomparable_leftChild_rightChild u).2

/-- The finite ball of all nodes of depth at most `n` in `DyadicTree`. -/
def levelBall : ℕ → Finset DyadicTree
  | 0 => {⊥}
  | n + 1 => levelBall n ∪ ((levelBall n).image leftChild ∪ (levelBall n).image rightChild)

@[simp]
theorem mem_levelBall {u : DyadicTree} {n : ℕ} : u ∈ levelBall n ↔ u.depth ≤ n := by
  induction n generalizing u with
  | zero =>
    simp [levelBall]
  | succ n ih =>
    simp only [levelBall, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (h | ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · omega
      · rw [depth_leftChild]; omega
      · rw [depth_rightChild]; omega
    · intro h
      rcases eq_or_lt_of_le h with hle | hlt
      · have hu : u ≠ ⊥ := by
          intro hbot
          rw [hbot, depth_bot] at hle
          omega
        have hp : u.parent.depth ≤ n := by rw [depth_parent]; omega
        rcases eq_leftChild_or_rightChild hu with hchild | hchild
        · right; left; exact ⟨u.parent, hp, hchild.symm⟩
        · right; right; exact ⟨u.parent, hp, hchild.symm⟩
      · left; omega

/-- Every closed interval `Set.Icc u v` in `DyadicTree` is finite. -/
theorem finite_Icc (u v : DyadicTree) : (Set.Icc u v).Finite := by
  refine (levelBall v.depth).finite_toSet.subset fun w hw ↦ ?_
  rw [Finset.mem_coe, mem_levelBall]
  exact depth_le_of_le hw.2

/-- Every principal lower set `Set.Iic u` in `DyadicTree` is finite. -/
theorem finite_Iic (u : DyadicTree) : (Set.Iic u).Finite := by
  refine (levelBall u.depth).finite_toSet.subset fun w hw ↦ ?_
  rw [Finset.mem_coe, mem_levelBall]
  exact depth_le_of_le hw

/-- Every strict principal lower set `Set.Iio u` in `DyadicTree` is finite. -/
theorem finite_Iio (u : DyadicTree) : (Set.Iio u).Finite :=
  (finite_Iic u).subset fun (_ : DyadicTree) (hw : _ < u) ↦ le_of_lt hw

/-- Every nonempty subset of `DyadicTree` contains a minimal element. -/
theorem exists_minimal_of_nonempty {A : Set DyadicTree} (hA : A.Nonempty) :
    ∃ u ∈ A, ∀ v ∈ A, v ≤ u → v = u := by
  classical
  rcases hA with ⟨w, hw⟩
  let F : Finset DyadicTree := (levelBall w.depth).filter (fun x ↦ x ∈ A)
  have hwF : w ∈ F := Finset.mem_filter.mpr ⟨mem_levelBall.mpr le_rfl, hw⟩
  rcases Finset.exists_min_image F depth ⟨w, hwF⟩ with ⟨u, huF, hmin⟩
  rw [Finset.mem_filter, mem_levelBall] at huF
  refine ⟨u, huF.2, fun v hv hvu ↦ ?_⟩
  have hvF : v ∈ F :=
    Finset.mem_filter.mpr ⟨mem_levelBall.mpr ((depth_le_of_le hvu).trans huF.1), hv⟩
  exact eq_of_le_of_depth_le hvu (hmin v hvF)

/-! ### 3. Segments, Branches, Complete Subtrees, and Hulls -/

/-- A segment of `DyadicTree` is a pairwise comparable, order-convex subset. -/
@[expose]
def IsSegment (S : Set DyadicTree) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, u ≤ v ∨ v ≤ u) ∧
  (∀ u ∈ S, ∀ v ∈ S, ∀ w, u ≤ w → w ≤ v → w ∈ S)

theorem isSegment_def (S : Set DyadicTree) :
    IsSegment S ↔
      (∀ u ∈ S, ∀ v ∈ S, u ≤ v ∨ v ≤ u) ∧
      (∀ u ∈ S, ∀ v ∈ S, ∀ w, u ≤ w → w ≤ v → w ∈ S) :=
  Iff.rfl

/-- Any two elements of a segment are comparable. -/
theorem IsSegment.le_or_le {S : Set DyadicTree} (hS : IsSegment S)
    {u v : DyadicTree} (hu : u ∈ S) (hv : v ∈ S) : u ≤ v ∨ v ≤ u :=
  hS.1 u hu v hv

/-- A segment is closed under order-convex interpolation. -/
theorem IsSegment.mem_of_le {S : Set DyadicTree} (hS : IsSegment S)
    {u v w : DyadicTree} (hu : u ∈ S) (hv : v ∈ S) (huw : u ≤ w) (hwv : w ≤ v) : w ∈ S :=
  hS.2 u hu v hv w huw hwv

/-- Depth is injective on any segment of `DyadicTree`. -/
theorem IsSegment.depth_injOn {S : Set DyadicTree} (hS : IsSegment S) : Set.InjOn depth S := by
  intro u hu v hv hd
  rcases hS.le_or_le hu hv with h | h
  · exact eq_of_le_of_depth_le h (le_of_eq hd.symm)
  · exact (eq_of_le_of_depth_le h (le_of_eq hd)).symm

/-- A branch of `DyadicTree` is a maximal segment with respect to set inclusion. -/
@[expose]
def IsBranch (B : Set DyadicTree) : Prop :=
  IsSegment B ∧ ∀ S, IsSegment S → B ⊆ S → S = B

theorem isBranch_def (B : Set DyadicTree) :
    IsBranch B ↔ IsSegment B ∧ ∀ S, IsSegment S → B ⊆ S → S = B :=
  Iff.rfl

/-- Every branch is a segment. -/
theorem IsBranch.isSegment {B : Set DyadicTree} (hB : IsBranch B) : IsSegment B :=
  hB.1

/-- The branch determined by an infinite binary sequence `f : ℕ → Bool`. -/
@[expose]
def branchOfSeq (f : ℕ → Bool) : Set DyadicTree :=
  {u | ∃ n : ℕ, u = ⟨List.ofFn (fun i : Fin n ↦ f i)⟩}

theorem branchOfSeq_def (f : ℕ → Bool) :
    branchOfSeq f = {u | ∃ n : ℕ, u = ⟨List.ofFn (fun i : Fin n ↦ f i)⟩} := by
  rfl

@[simp]
theorem mem_branchOfSeq {f : ℕ → Bool} {u : DyadicTree} :
    u ∈ branchOfSeq f ↔ ∃ n : ℕ, u = ⟨List.ofFn (fun i : Fin n ↦ f i)⟩ :=
  Iff.rfl

private def branchNode (f : ℕ → Bool) (n : ℕ) : DyadicTree :=
  ⟨List.ofFn (fun i : Fin n ↦ f i)⟩

@[simp]
private theorem depth_branchNode (f : ℕ → Bool) (n : ℕ) : (branchNode f n).depth = n := by
  simp [depth, branchNode]

private theorem branchNode_le_branchNode {f : ℕ → Bool} {m n : ℕ} (hmn : m ≤ n) :
    branchNode f m ≤ branchNode f n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ⟨[f (m + k)], ?_⟩
    rw [branchNode, branchNode, List.ofFn_succ', List.concat_eq_append]
    rfl

/-- For every infinite binary sequence `f : ℕ → Bool`, `branchOfSeq f` is a branch. -/
theorem isBranch_branchOfSeq (f : ℕ → Bool) : IsBranch (branchOfSeq f) := by
  have hseg : IsSegment (branchOfSeq f) := by
    refine ⟨?_, ?_⟩
    · rintro u ⟨m, rfl⟩ v ⟨n, rfl⟩
      rcases le_total m n with h | h
      · exact Or.inl (branchNode_le_branchNode h)
      · exact Or.inr (branchNode_le_branchNode h)
    · rintro u ⟨m, rfl⟩ v ⟨n, rfl⟩ w _ hwv
      have hkn : w.depth ≤ n := (depth_le_of_le hwv).trans_eq (depth_branchNode f n)
      refine ⟨w.depth, ?_⟩
      have htake1 : w.toList = (branchNode f n).toList.take w.depth :=
        List.prefix_iff_eq_take.mp hwv
      have htake2 : (branchNode f w.depth).toList = (branchNode f n).toList.take w.depth := by
        have hle : branchNode f w.depth ≤ branchNode f n := branchNode_le_branchNode hkn
        rw [le_def, List.prefix_iff_eq_take] at hle
        rw [branchNode, List.length_ofFn] at hle
        exact hle
      exact DyadicTree.ext (htake1.trans htake2.symm)
  refine ⟨hseg, fun S hS hBS ↦ Set.Subset.antisymm ?_ hBS⟩
  intro w hwS
  have hmem : branchNode f w.depth ∈ S := hBS ⟨w.depth, rfl⟩
  rcases hS.le_or_le hwS hmem with h | h
  · have heq : w = branchNode f w.depth := eq_of_le_of_depth_le h (by simp)
    exact heq ▸ ⟨w.depth, rfl⟩
  · have heq : branchNode f w.depth = w := eq_of_le_of_depth_le h (by simp)
    exact heq ▸ ⟨w.depth, rfl⟩

/-- Every branch contains the root `⊥`. -/
theorem bot_mem_of_isBranch {B : Set DyadicTree} (hB : IsBranch B) : ⊥ ∈ B := by
  let S : Set DyadicTree := {w | ∃ v ∈ B, w ≤ v}
  have hBS : B ⊆ S := fun v hv ↦ ⟨v, hv, le_rfl⟩
  have hS : IsSegment S := by
    refine ⟨?_, ?_⟩
    · rintro w₁ ⟨v₁, hv₁, hw₁⟩ w₂ ⟨v₂, hv₂, hw₂⟩
      rcases hB.isSegment.le_or_le hv₁ hv₂ with h | h
      · exact le_or_le_of_le_of_le (hw₁.trans h) hw₂
      · exact le_or_le_of_le_of_le hw₁ (hw₂.trans h)
    · rintro w₁ _ w₂ ⟨v₂, hv₂, hw₂⟩ w _ hww₂
      exact ⟨v₂, hv₂, hww₂.trans hw₂⟩
  have hSB : S = B := hB.2 S hS hBS
  have hne : B.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hbot_seg : IsSegment ({⊥} : Set DyadicTree) := by
      refine ⟨fun u hu v hv ↦ ?_, fun u hu v hv w huw hwv ↦ ?_⟩
      · rw [hu, hv]; exact Or.inl le_rfl
      · rw [Set.mem_singleton_iff] at hu hv
        subst hu hv
        exact le_antisymm hwv huw
    have heq := hB.2 {⊥} hbot_seg (hempty ▸ Set.empty_subset _)
    have : (⊥ : DyadicTree) ∈ (∅ : Set DyadicTree) := hempty ▸ heq ▸ rfl
    exact this
  rcases hne with ⟨v, hv⟩
  rw [← hSB]
  exact ⟨v, hv, bot_le⟩

/-- Every branch is nonempty. -/
theorem IsBranch.nonempty {B : Set DyadicTree} (hB : IsBranch B) : B.Nonempty :=
  ⟨⊥, bot_mem_of_isBranch hB⟩

/-- Every branch is downward closed: any ancestor of a node in `B` also lies in `B`. -/
theorem IsBranch.mem_of_le {B : Set DyadicTree} (hB : IsBranch B)
    {u v : DyadicTree} (hv : v ∈ B) (huv : u ≤ v) : u ∈ B :=
  hB.isSegment.mem_of_le (bot_mem_of_isBranch hB) hv bot_le huv

/-- A subset `B` of `DyadicTree` is a branch if and only if `B = branchOfSeq f` for some
sequence `f : ℕ → Bool`. -/
theorem isBranch_iff_exists_seq {B : Set DyadicTree} :
    IsBranch B ↔ ∃ f : ℕ → Bool, B = branchOfSeq f := by
  constructor
  · intro hB
    have hex : ∀ n : ℕ, ∃ u ∈ B, u.depth = n := by
      intro n
      induction n with
      | zero => exact ⟨⊥, bot_mem_of_isBranch hB, depth_bot⟩
      | succ n ih =>
        rcases ih with ⟨u, huB, hudepth⟩
        by_contra hnone
        push Not at hnone
        have hle_u : ∀ v ∈ B, v ≤ u := by
          intro v hvB
          rcases hB.isSegment.le_or_le hvB huB with h | h
          · exact h
          · rcases lt_or_eq_of_le h with hlt | rfl
            · exfalso
              have hdep : n + 1 ≤ v.depth := by
                have := depth_lt_of_lt hlt
                omega
              rcases eq_or_lt_of_le hdep with heq | hgt
              · exact hnone v hvB heq.symm
              · rw [le_iff_exists_append] at h
                rcases h with ⟨l, hl⟩
                have hl_len : 1 < l.length := by
                  have := congrArg List.length hl
                  simp only [List.length_append] at this
                  change v.depth = u.depth + l.length at this
                  omega
                have htake_le_v : (⟨u.toList ++ l.take 1⟩ : DyadicTree) ≤ v :=
                  ⟨l.drop 1, by rw [List.append_assoc, List.take_append_drop, hl]⟩
                have hmem : (⟨u.toList ++ l.take 1⟩ : DyadicTree) ∈ B :=
                  hB.mem_of_le hvB htake_le_v
                have hdep1 : (⟨u.toList ++ l.take 1⟩ : DyadicTree).depth = n + 1 := by
                  rw [depth, List.length_append, List.length_take,
                    Nat.min_eq_left (by omega : 1 ≤ l.length)]
                  exact congrArg (· + 1) hudepth
                exact hnone _ hmem hdep1
            · exact le_rfl
        let S : Set DyadicTree := insert u.leftChild B
        have hS : IsSegment S := by
          refine ⟨?_, ?_⟩
          · rintro x (rfl | hx) y (rfl | hy)
            · exact Or.inl le_rfl
            · exact Or.inr ((hle_u y hy).trans u.leftChild_le)
            · exact Or.inl ((hle_u x hx).trans u.leftChild_le)
            · exact hB.isSegment.le_or_le hx hy
          · rintro x (rfl | hx) y (rfl | hy) w hxw hwy
            · exact Or.inl (le_antisymm hwy hxw)
            · exfalso
              have := depth_le_of_le (hxw.trans (hwy.trans (hle_u y hy)))
              rw [depth_leftChild] at this
              omega
            · rcases eq_or_lt_of_le hwy with rfl | hlt
              · exact Or.inl rfl
              · right
                have hwp : w ≤ u.leftChild.parent := le_parent_of_lt hlt
                rw [parent_leftChild] at hwp
                exact hB.mem_of_le huB hwp
            · exact Or.inr (hB.isSegment.mem_of_le hx hy hxw hwy)
        have hSB : S = B := hB.2 S hS (Set.subset_insert u.leftChild B)
        have hmem : u.leftChild ∈ B := hSB ▸ Set.mem_insert u.leftChild B
        exact hnone u.leftChild hmem (by simp [hudepth])
    choose! node hnodeB hnodedepth using hex
    let f : ℕ → Bool := fun n ↦ decide (node (n + 1) = (node n).rightChild)
    have hnode_eq : ∀ n : ℕ, node n = branchNode f n := by
      intro n
      induction n with
      | zero =>
        exact depth_eq_zero_iff.mp (hnodedepth 0)
      | succ n ih =>
        have hlt : node n < node (n + 1) := by
          rcases hB.isSegment.le_or_le (hnodeB n) (hnodeB (n + 1)) with h | h
          · exact lt_iff_depth_lt.mpr ⟨h, by rw [hnodedepth n, hnodedepth (n + 1)]; omega⟩
          · have := depth_le_of_le h
            rw [hnodedepth n, hnodedepth (n + 1)] at this
            omega
        rcases lt_iff_leftChild_or_rightChild.mp hlt with hl | hr
        · have heq : node (n + 1) = (node n).leftChild :=
            (eq_of_le_of_depth_le hl (by simp [hnodedepth])).symm
          have hf_false : f n = false := by
            simp only [f, decide_eq_false_iff_not]
            rw [heq]
            exact (node n).leftChild_ne_rightChild
          apply DyadicTree.ext
          rw [heq, leftChild_toList, ih, branchNode, branchNode, List.ofFn_succ',
            List.concat_eq_append]
          simp [hf_false]
        · have heq : node (n + 1) = (node n).rightChild :=
            (eq_of_le_of_depth_le hr (by simp [hnodedepth])).symm
          have hf_true : f n = true := by
            simp [f, heq]
          apply DyadicTree.ext
          rw [heq, rightChild_toList, ih, branchNode, branchNode, List.ofFn_succ',
            List.concat_eq_append]
          simp [hf_true]
    have hsub : branchOfSeq f ⊆ B := by
      rintro u ⟨n, rfl⟩
      change branchNode f n ∈ B
      rw [← hnode_eq n]
      exact hnodeB n
    exact ⟨f, (isBranch_branchOfSeq f).2 B hB.isSegment hsub⟩
  · rintro ⟨f, rfl⟩
    exact isBranch_branchOfSeq f

/-- `branchOfSeq` is injective on `ℕ → Bool`. -/
theorem branchOfSeq_injective : Function.Injective branchOfSeq := by
  intro f g hfg
  ext n
  have hmem : branchNode f (n + 1) ∈ branchOfSeq g := by
    rw [← hfg]
    exact ⟨n + 1, rfl⟩
  rcases hmem with ⟨m, hm⟩
  have hdep : n + 1 = m := by
    simpa [depth, branchNode] using congrArg depth hm
  subst hdep
  have hlist : List.ofFn (fun i : Fin (n + 1) ↦ f i) = List.ofFn (fun i : Fin (n + 1) ↦ g i) :=
    congrArg DyadicTree.toList hm
  rw [List.ofFn_inj] at hlist
  exact congrFun hlist ⟨n, Nat.lt_succ_self n⟩

/-- Every node `u : DyadicTree` lies on at least one branch. -/
theorem exists_branch_mem (u : DyadicTree) : ∃ B : Set DyadicTree, IsBranch B ∧ u ∈ B := by
  let f : ℕ → Bool := fun n ↦ if h : n < u.depth then u.toList[n]'h else false
  refine ⟨branchOfSeq f, isBranch_branchOfSeq f, u.depth, ?_⟩
  apply DyadicTree.ext
  refine Eq.trans List.ofFn_getElem.symm ?_
  congr 1
  ext ⟨i, hi⟩
  have hi' : i < u.depth := hi
  dsimp only [f]
  split_ifs
  rfl

/-- A complete subtree of `DyadicTree` is an order-convex subset `K`: whenever `u, v ∈ K` and
`u ≤ w ≤ v`, we have `w ∈ K`. -/
@[expose]
def IsCompleteSubtree (K : Set DyadicTree) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, ∀ w, u ≤ w → w ≤ v → w ∈ K

theorem isCompleteSubtree_def (K : Set DyadicTree) :
    IsCompleteSubtree K ↔ ∀ u ∈ K, ∀ v ∈ K, ∀ w, u ≤ w → w ≤ v → w ∈ K :=
  Iff.rfl

/-- Every segment is a complete subtree. -/
theorem IsSegment.isCompleteSubtree {S : Set DyadicTree} (hS : IsSegment S) :
    IsCompleteSubtree S :=
  hS.2

/-- The order-convex hull (complete subtree hull) of a subset `A ⊆ DyadicTree`. -/
def completeSubtreeHull (A : Set DyadicTree) : Set DyadicTree :=
  {w | ∃ u ∈ A, ∃ v ∈ A, u ≤ w ∧ w ≤ v}

theorem completeSubtreeHull_def (A : Set DyadicTree) :
    completeSubtreeHull A = {w | ∃ u ∈ A, ∃ v ∈ A, u ≤ w ∧ w ≤ v} := by
  rfl

@[simp]
theorem mem_completeSubtreeHull {A : Set DyadicTree} {w : DyadicTree} :
    w ∈ completeSubtreeHull A ↔ ∃ u ∈ A, ∃ v ∈ A, u ≤ w ∧ w ≤ v :=
  Iff.rfl

/-- Every subset `A` is contained in its complete subtree hull. -/
theorem subset_completeSubtreeHull (A : Set DyadicTree) : A ⊆ completeSubtreeHull A :=
  fun w hw ↦ ⟨w, hw, w, hw, le_rfl, le_rfl⟩

/-- The complete subtree hull of any subset `A` is a complete subtree. -/
theorem isCompleteSubtree_completeSubtreeHull (A : Set DyadicTree) :
    IsCompleteSubtree (completeSubtreeHull A) := by
  rintro w₁ ⟨u₁, hu₁, _, _, hu₁w₁, _⟩ w₂ ⟨_, _, v₂, hv₂, _, hw₂v₂⟩ w hw₁w hww₂
  exact ⟨u₁, hu₁, v₂, hv₂, hu₁w₁.trans hw₁w, hww₂.trans hw₂v₂⟩

/-- `completeSubtreeHull A` is the smallest complete subtree containing `A`. -/
theorem completeSubtreeHull_subset {A K : Set DyadicTree}
    (hAK : A ⊆ K) (hK : IsCompleteSubtree K) : completeSubtreeHull A ⊆ K := by
  rintro w ⟨u, hu, v, hv, huw, hwv⟩
  exact hK u (hAK hu) v (hAK hv) w huw hwv

/-- The complete subtree hull of a complete subtree is itself. -/
theorem completeSubtreeHull_eq_self {K : Set DyadicTree} (hK : IsCompleteSubtree K) :
    completeSubtreeHull K = K :=
  Set.Subset.antisymm (completeSubtreeHull_subset Subset.rfl hK) (subset_completeSubtreeHull K)

/-- `Set.univ` is a complete subtree. -/
theorem isCompleteSubtree_univ : IsCompleteSubtree (Set.univ : Set DyadicTree) :=
  fun _ _ _ _ _ _ _ ↦ trivial

/-- `∅` is a complete subtree. -/
theorem isCompleteSubtree_empty : IsCompleteSubtree (∅ : Set DyadicTree) :=
  fun _ hu ↦ False.elim hu

/-- Every upward wedge `u.wedge` is a complete subtree. -/
theorem isCompleteSubtree_wedge (u : DyadicTree) : IsCompleteSubtree u.wedge :=
  fun _ hx _ _ _ hxw _ ↦ hx.trans hxw

/-- The intersection of two complete subtrees is a complete subtree. -/
theorem isCompleteSubtree_inter {K₁ K₂ : Set DyadicTree}
    (h₁ : IsCompleteSubtree K₁) (h₂ : IsCompleteSubtree K₂) : IsCompleteSubtree (K₁ ∩ K₂) :=
  fun u hu v hv w huw hwv ↦ ⟨h₁ u hu.1 v hv.1 w huw hwv, h₂ u hu.2 v hv.2 w huw hwv⟩

/-- The complement `(u.wedge)ᶜ` of an upward wedge is a complete subtree. -/
theorem isCompleteSubtree_sdiff_wedge (u : DyadicTree) : IsCompleteSubtree (u.wedge)ᶜ := by
  intro x _ y hy w _ hwy huw
  exact hy (huw.trans hwy)

/-- The set `{v | ¬ (u ≤ v) ∧ ¬ (v ≤ u)}` of nodes incomparable to `u` is a complete subtree. -/
theorem isCompleteSubtree_incomparable (u : DyadicTree) :
    IsCompleteSubtree {v | ¬ (u ≤ v) ∧ ¬ (v ≤ u)} := by
  rintro x ⟨_, hxu⟩ y ⟨huy, _⟩ w hxw hwy
  exact ⟨fun huw ↦ huy (huw.trans hwy), fun hwu ↦ hxu (hxw.trans hwu)⟩

/-- Every strict principal lower set `Set.Iio u` is a complete subtree. -/
theorem isCompleteSubtree_Iio (u : DyadicTree) : IsCompleteSubtree (Set.Iio u) :=
  fun _ _ _ hy _ _ hwy ↦ lt_of_le_of_lt hwy hy

/-- Every strict principal upper set `Set.Ioi u` is a complete subtree. -/
theorem isCompleteSubtree_Ioi (u : DyadicTree) : IsCompleteSubtree (Set.Ioi u) :=
  fun _ hx _ _ _ hxw _ ↦ lt_of_lt_of_le hx hxw

/-- Every principal lower set `Set.Iic u` is a complete subtree. -/
theorem isCompleteSubtree_Iic (u : DyadicTree) : IsCompleteSubtree (Set.Iic u) :=
  fun _ _ _ hy _ _ hwy ↦ hwy.trans hy

/-- Every principal upper set `Set.Ici u` is a complete subtree. -/
theorem isCompleteSubtree_Ici (u : DyadicTree) : IsCompleteSubtree (Set.Ici u) :=
  isCompleteSubtree_wedge u

/-- Every closed interval `Set.Icc u v` is a complete subtree. -/
theorem isCompleteSubtree_Icc (u v : DyadicTree) : IsCompleteSubtree (Set.Icc u v) :=
  fun _ hx _ hy _ hxw hwy ↦ ⟨hx.1.trans hxw, hwy.trans hy.2⟩

/-- The intersection of a segment with a complete subtree is a segment. -/
theorem isSegment_inter_of_isCompleteSubtree {S K : Set DyadicTree}
    (hS : IsSegment S) (hK : IsCompleteSubtree K) : IsSegment (S ∩ K) :=
  ⟨fun _ hu _ hv ↦ hS.le_or_le hu.1 hv.1,
   fun u hu v hv w huw hwv ↦ ⟨hS.mem_of_le hu.1 hv.1 huw hwv, hK u hu.2 v hv.2 w huw hwv⟩⟩

/-- The empty set is a segment. -/
theorem isSegment_empty : IsSegment (∅ : Set DyadicTree) :=
  ⟨fun _ hu ↦ False.elim hu, fun _ hu ↦ False.elim hu⟩

/-- Every singleton `{u}` is a segment. -/
theorem isSegment_singleton (u : DyadicTree) : IsSegment ({u} : Set DyadicTree) := by
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy w hxw hwy ↦ ?_⟩
  · rw [hx, hy]; exact Or.inl le_rfl
  · rw [Set.mem_singleton_iff] at hx hy
    subst hx hy
    exact le_antisymm hwy hxw

/-- Every closed interval `Set.Icc u v` is a segment. -/
theorem isSegment_Icc (u v : DyadicTree) : IsSegment (Set.Icc u v) :=
  ⟨fun _ hx _ hy ↦ le_or_le_of_le_of_le hx.2 hy.2,
   fun _ hx _ hy _ hxw hwy ↦ ⟨hx.1.trans hxw, hwy.trans hy.2⟩⟩

/-- Filtering a segment by `< u` yields a segment. -/
theorem isSegment_filter_lt {S : Set DyadicTree} (hS : IsSegment S) (u : DyadicTree) :
    IsSegment {v ∈ S | v < u} :=
  isSegment_inter_of_isCompleteSubtree hS (isCompleteSubtree_Iio u)

/-- Filtering a segment by `u <` yields a segment. -/
theorem isSegment_filter_gt {S : Set DyadicTree} (hS : IsSegment S) (u : DyadicTree) :
    IsSegment {v ∈ S | u < v} :=
  isSegment_inter_of_isCompleteSubtree hS (isCompleteSubtree_Ioi u)

/-- Filtering a segment by `≤ u` yields a segment. -/
theorem isSegment_filter_le {S : Set DyadicTree} (hS : IsSegment S) (u : DyadicTree) :
    IsSegment {v ∈ S | v ≤ u} :=
  isSegment_inter_of_isCompleteSubtree hS (isCompleteSubtree_Iic u)

/-- Filtering a segment by `u ≤` yields a segment. -/
theorem isSegment_filter_ge {S : Set DyadicTree} (hS : IsSegment S) (u : DyadicTree) :
    IsSegment {v ∈ S | u ≤ v} :=
  isSegment_inter_of_isCompleteSubtree hS (isCompleteSubtree_Ici u)

/-- Every nonempty segment has a minimum element. -/
theorem exists_min_of_isSegment {S : Set DyadicTree} (hS : IsSegment S) (hne : S.Nonempty) :
    ∃ u ∈ S, ∀ v ∈ S, u ≤ v := by
  rcases exists_minimal_of_nonempty hne with ⟨u, hu, hmin⟩
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  rcases hS.le_or_le hu hv with h | h
  · exact h
  · exact (hmin v hv h).symm.le

/-- Every nonempty finite segment has a maximum element. -/
theorem exists_max_of_isSegment_finite {S : Set DyadicTree}
    (hS : IsSegment S) (hne : S.Nonempty) (hfin : S.Finite) :
    ∃ u ∈ S, ∀ v ∈ S, v ≤ u := by
  rcases Finset.exists_max_image hfin.toFinset depth (hfin.toFinset_nonempty.mpr hne) with
    ⟨u, huF, hmax⟩
  have hu : u ∈ S := hfin.mem_toFinset.mp huF
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  have hdep : v.depth ≤ u.depth := hmax v (hfin.mem_toFinset.mpr hv)
  rcases hS.le_or_le hu hv with h | h
  · exact (eq_of_le_of_depth_le h hdep).symm.le
  · exact h

/-- If `u` is the maximum of a segment `S₁` and the minimum of a segment `S₂`, then `S₁ ∪ S₂`
is a segment. -/
theorem isSegment_union_of_max_eq_min {S₁ S₂ : Set DyadicTree} {u : DyadicTree}
    (hS₁ : IsSegment S₁) (hS₂ : IsSegment S₂)
    (hu₁ : u ∈ S₁) (hmax : ∀ x ∈ S₁, x ≤ u)
    (hu₂ : u ∈ S₂) (hmin : ∀ y ∈ S₂, u ≤ y) :
    IsSegment (S₁ ∪ S₂) := by
  refine ⟨?_, ?_⟩
  · rintro a (ha | ha) b (hb | hb)
    · exact hS₁.le_or_le ha hb
    · exact Or.inl ((hmax a ha).trans (hmin b hb))
    · exact Or.inr ((hmax b hb).trans (hmin a ha))
    · exact hS₂.le_or_le ha hb
  · rintro a (ha | ha) b (hb | hb) w haw hwb
    · exact Or.inl (hS₁.mem_of_le ha hb haw hwb)
    · rcases le_or_le_of_le_of_le hwb (hmin b hb) with hwu | huw
      · exact Or.inl (hS₁.mem_of_le ha hu₁ haw hwu)
      · exact Or.inr (hS₂.mem_of_le hu₂ hb huw hwb)
    · have hwu : w = u := le_antisymm (hwb.trans (hmax b hb)) ((hmin a ha).trans haw)
      exact Or.inl (hwu ▸ hu₁)
    · exact Or.inr (hS₂.mem_of_le ha hb haw hwb)

end DyadicTree

/-! ### 4. Tree Partitions and Compact Hausdorff Topology -/

open DyadicTree

/-- A partition of a subset of `DyadicTree` into pairwise disjoint nonempty segments (an admissible
segment family in James tree theory). -/
@[ext]
structure TreePartition where
  /-- The collection of pairwise disjoint nonempty segments forming the partition. -/
  segments : Set (Set DyadicTree)
  /-- Every member of `segments` is a segment of `DyadicTree`. -/
  isSegment_mem : ∀ S ∈ segments, IsSegment S
  /-- Every member of `segments` is nonempty. -/
  nonempty_mem : ∀ S ∈ segments, S.Nonempty
  /-- Distinct members of `segments` are pairwise disjoint. -/
  pairwiseDisjoint : segments.Pairwise Disjoint

namespace TreePartition

/-- Every `TreePartition` has countably many segments, since choosing one vertex per segment
injects `P.segments` into the countable type `DyadicTree`. -/
instance instCountableSegments (P : TreePartition) : Countable P.segments := by
  choose f hf using fun S : P.segments ↦ P.nonempty_mem S.val S.property
  refine Function.Injective.countable (f := f) fun S₁ S₂ h ↦ Subtype.ext ?_
  by_contra hne
  have hdisj : Disjoint S₁.val S₂.val := P.pairwiseDisjoint S₁.property S₂.property hne
  exact Set.disjoint_left.mp hdisj (hf S₁) (h ▸ hf S₂)

/-- The finest partition of `DyadicTree` consisting of all vertex singletons `{u}`. -/
@[expose]
def singletons : TreePartition where
  segments := {S | ∃ u : DyadicTree, S = {u}}
  isSegment_mem := by
    rintro S ⟨u, rfl⟩
    exact isSegment_singleton u
  nonempty_mem := by
    rintro S ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  pairwiseDisjoint := by
    rintro S₁ ⟨u, rfl⟩ S₂ ⟨v, rfl⟩ hne
    rw [Set.disjoint_singleton]
    intro huv
    exact hne (congrArg singleton huv)

@[simp]
theorem mem_singletons {S : Set DyadicTree} :
    S ∈ singletons.segments ↔ ∃ u : DyadicTree, S = {u} :=
  Iff.rfl

instance instInhabited : Inhabited TreePartition := ⟨singletons⟩

/-- The empty tree partition with no segments. -/
def empty : TreePartition where
  segments := ∅
  isSegment_mem := fun _ h ↦ False.elim h
  nonempty_mem := fun _ h ↦ False.elim h
  pairwiseDisjoint := Set.pairwise_empty _

@[simp]
theorem segments_empty : empty.segments = ∅ := by rfl

instance instNontrivial : Nontrivial TreePartition :=
  ⟨⟨empty, singletons, fun h ↦ by
    have : ({⊥} : Set DyadicTree) ∈ empty.segments := h ▸ ⟨⊥, rfl⟩
    exact this⟩⟩

/-- The tree partition consisting of a single nonempty segment `S`. -/
@[expose]
def ofSegment (S : Set DyadicTree) (hS : IsSegment S) (hne : S.Nonempty) : TreePartition where
  segments := {S}
  isSegment_mem := by
    rintro T rfl
    exact hS
  nonempty_mem := by
    rintro T rfl
    exact hne
  pairwiseDisjoint := Set.pairwise_singleton _ _

theorem segments_ofSegment (S : Set DyadicTree) (hS : IsSegment S) (hne : S.Nonempty) :
    (ofSegment S hS hne).segments = {S} := by
  rfl

@[simp]
theorem mem_ofSegment (S T : Set DyadicTree) (hS : IsSegment S) (hne : S.Nonempty) :
    T ∈ (ofSegment S hS hne).segments ↔ T = S :=
  Iff.rfl

/-- Restricts a tree partition `P` to a complete subtree `K` by intersecting each segment with
`K` and discarding empty intersections. -/
@[expose]
def restrict (P : TreePartition) (K : Set DyadicTree) (hK : IsCompleteSubtree K) :
    TreePartition where
  segments := {T | ∃ S ∈ P.segments, T = S ∩ K ∧ T.Nonempty}
  isSegment_mem := by
    rintro T ⟨S, hS, rfl, _⟩
    exact isSegment_inter_of_isCompleteSubtree (P.isSegment_mem S hS) hK
  nonempty_mem := by
    rintro T ⟨_, _, _, hne⟩
    exact hne
  pairwiseDisjoint := by
    rintro T₁ ⟨S₁, hS₁, rfl, _⟩ T₂ ⟨S₂, hS₂, rfl, _⟩ hne
    have hSne : S₁ ≠ S₂ := fun h ↦ hne (by subst h; rfl)
    exact (P.pairwiseDisjoint hS₁ hS₂ hSne).mono Set.inter_subset_left Set.inter_subset_left

@[simp]
theorem mem_restrict {P : TreePartition} {K : Set DyadicTree} {hK : IsCompleteSubtree K}
    {T : Set DyadicTree} :
    T ∈ (P.restrict K hK).segments ↔ ∃ S ∈ P.segments, T = S ∩ K ∧ T.Nonempty :=
  Iff.rfl

/-- A partition `P` separates two nodes `u` and `v` if no segment of `P` contains both `u` and
`v`. -/
@[expose]
def Separates (P : TreePartition) (u v : DyadicTree) : Prop :=
  ∀ S ∈ P.segments, ¬ (u ∈ S ∧ v ∈ S)

theorem separates_def (P : TreePartition) (u v : DyadicTree) :
    P.Separates u v ↔ ∀ S ∈ P.segments, ¬ (u ∈ S ∧ v ∈ S) :=
  Iff.rfl

/-- Separation is symmetric in `u` and `v`. -/
theorem separates_comm {P : TreePartition} {u v : DyadicTree} :
    P.Separates u v ↔ P.Separates v u := by
  simp only [Separates, and_comm]

@[simp]
theorem separates_singletons_iff {u v : DyadicTree} : singletons.Separates u v ↔ u ≠ v := by
  constructor
  · rintro h rfl
    exact h {u} ⟨u, rfl⟩ ⟨rfl, rfl⟩
  · rintro huv S ⟨w, rfl⟩ ⟨huw, hvw⟩
    exact huv (huw.trans hvw.symm)

/-- The Boolean equivalence-class indicator `P.toRel : DyadicTree × DyadicTree → Bool`, which
evaluates to `true` at `(u, v)` if and only if `u` and `v` belong to a common segment of `P`. -/
noncomputable def toRel (P : TreePartition) : DyadicTree × DyadicTree → Bool :=
  fun p ↦ @decide (∃ S ∈ P.segments, p.1 ∈ S ∧ p.2 ∈ S) (Classical.propDecidable _)

theorem toRel_def (P : TreePartition) (p : DyadicTree × DyadicTree) :
    P.toRel p = @decide (∃ S ∈ P.segments, p.1 ∈ S ∧ p.2 ∈ S) (Classical.propDecidable _) := by
  rfl

@[simp, grind =]
theorem toRel_eq_true (P : TreePartition) (p : DyadicTree × DyadicTree) :
    P.toRel p = true ↔ ∃ S ∈ P.segments, p.1 ∈ S ∧ p.2 ∈ S := by
  classical
  exact iff_of_eq decide_eq_true_eq

@[simp, grind =]
theorem toRel_eq_false (P : TreePartition) (p : DyadicTree × DyadicTree) :
    P.toRel p = false ↔ ¬ ∃ S ∈ P.segments, p.1 ∈ S ∧ p.2 ∈ S := by
  rw [Bool.eq_false_iff, ne_eq, toRel_eq_true]

/-- `P` separates `u` and `v` if and only if `P.toRel (u, v) = false`. -/
theorem separates_iff_toRel_eq_false (P : TreePartition) (u v : DyadicTree) :
    P.Separates u v ↔ P.toRel (u, v) = false := by
  simp [Separates]

theorem toRel_restrict (P : TreePartition) {K : Set DyadicTree} (hK : IsCompleteSubtree K)
    (u v : DyadicTree) :
    (P.restrict K hK).toRel (u, v) = true ↔ u ∈ K ∧ v ∈ K ∧ P.toRel (u, v) = true := by
  simp only [toRel_eq_true, mem_restrict]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl, _⟩, ⟨huS, huK⟩, ⟨hvS, hvK⟩⟩
    exact ⟨huK, hvK, S, hS, huS, hvS⟩
  · rintro ⟨huK, hvK, S, hS, huS, hvS⟩
    exact ⟨S ∩ K, ⟨S, hS, rfl, ⟨u, huS, huK⟩⟩, ⟨huS, huK⟩, ⟨hvS, hvK⟩⟩

@[simp]
theorem restrict_univ (P : TreePartition) : P.restrict Set.univ isCompleteSubtree_univ = P := by
  ext S
  simp only [mem_restrict, Set.inter_univ]
  exact ⟨fun ⟨S', hS', hEq, _⟩ ↦ hEq ▸ hS', fun hS ↦ ⟨S, hS, rfl, P.nonempty_mem S hS⟩⟩

/-- Iterated restriction of a tree partition to two complete subtrees equals restriction to
their intersection. -/
theorem restrict_restrict (P : TreePartition) {K₁ K₂ : Set DyadicTree}
    (hK₁ : IsCompleteSubtree K₁) (hK₂ : IsCompleteSubtree K₂) :
    (P.restrict K₁ hK₁).restrict K₂ hK₂ =
      P.restrict (K₁ ∩ K₂) (isCompleteSubtree_inter hK₁ hK₂) := by
  ext T
  simp only [mem_restrict]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl, _⟩, rfl, hne⟩
    exact ⟨S, hS, Set.inter_assoc S K₁ K₂, hne⟩
  · rintro ⟨S, hS, rfl, hne⟩
    refine ⟨S ∩ K₁, ⟨S, hS, rfl, ?_⟩, (Set.inter_assoc S K₁ K₂).symm, hne⟩
    exact hne.mono (Set.inter_subset_inter_right S Set.inter_subset_left)

/-- Restricting a partition `P` to disjoint complete subtrees yields disjoint segments. -/
theorem disjoint_restrict_segments {P : TreePartition} {K₁ K₂ : Set DyadicTree}
    (hK₁ : IsCompleteSubtree K₁) (hK₂ : IsCompleteSubtree K₂) (hdisj : Disjoint K₁ K₂)
    {T₁ T₂ : Set DyadicTree}
    (hT₁ : T₁ ∈ (P.restrict K₁ hK₁).segments) (hT₂ : T₂ ∈ (P.restrict K₂ hK₂).segments) :
    Disjoint T₁ T₂ := by
  rcases hT₁ with ⟨S₁, _, rfl, _⟩
  rcases hT₂ with ⟨S₂, _, rfl, _⟩
  exact hdisj.mono Set.inter_subset_right Set.inter_subset_right

private theorem mem_segments_of_toRel_eq_true {P₁ P₂ : TreePartition}
    (h : P₁.toRel = P₂.toRel) {S : Set DyadicTree} (hS : S ∈ P₁.segments) :
    S ∈ P₂.segments := by
  rcases P₁.nonempty_mem S hS with ⟨u, huS⟩
  have h1 : P₁.toRel (u, u) = true := (toRel_eq_true P₁ (u, u)).mpr ⟨S, hS, huS, huS⟩
  rw [h, toRel_eq_true] at h1
  rcases h1 with ⟨T, hT, huT, _⟩
  suffices hST : S = T from hST ▸ hT
  ext v
  constructor
  · intro hvS
    have huv : P₁.toRel (u, v) = true := (toRel_eq_true P₁ (u, v)).mpr ⟨S, hS, huS, hvS⟩
    rw [h, toRel_eq_true] at huv
    rcases huv with ⟨T', hT', huT', hvT'⟩
    have hTT' : T = T' := P₂.pairwiseDisjoint.eq hT hT'
      (Set.not_disjoint_iff.mpr ⟨u, huT, huT'⟩)
    exact hTT' ▸ hvT'
  · intro hvT
    have huv : P₂.toRel (u, v) = true := (toRel_eq_true P₂ (u, v)).mpr ⟨T, hT, huT, hvT⟩
    rw [← h, toRel_eq_true] at huv
    rcases huv with ⟨S', hS', huS', hvS'⟩
    have hSS' : S = S' := P₁.pairwiseDisjoint.eq hS hS'
      (Set.not_disjoint_iff.mpr ⟨u, huS, huS'⟩)
    exact hSS' ▸ hvS'

/-- `TreePartition.toRel` is injective. -/
theorem toRel_injective : Function.Injective TreePartition.toRel := by
  intro P₁ P₂ h
  ext S
  exact ⟨mem_segments_of_toRel_eq_true h, mem_segments_of_toRel_eq_true h.symm⟩

/-- Characterization of Boolean relations `R : DyadicTree × DyadicTree → Bool` arising from a
`TreePartition`: symmetry, transitivity, comparability of related nodes, and order-convexity on
comparable related pairs. -/
def IsSegmentRel (R : DyadicTree × DyadicTree → Bool) : Prop :=
  (∀ u v, R (u, v) = true → R (v, u) = true) ∧
  (∀ u v w, R (u, v) = true → R (v, w) = true → R (u, w) = true) ∧
  (∀ u v, R (u, v) = true → u ≤ v ∨ v ≤ u) ∧
  (∀ u v w, R (u, v) = true → u ≤ w → w ≤ v → R (u, w) = true)

theorem isSegmentRel_def (R : DyadicTree × DyadicTree → Bool) :
    IsSegmentRel R ↔
      (∀ u v, R (u, v) = true → R (v, u) = true) ∧
      (∀ u v w, R (u, v) = true → R (v, w) = true → R (u, w) = true) ∧
      (∀ u v, R (u, v) = true → u ≤ v ∨ v ≤ u) ∧
      (∀ u v w, R (u, v) = true → u ≤ w → w ≤ v → R (u, w) = true) :=
  Iff.rfl

private theorem isSegmentRel_toRel (P : TreePartition) : IsSegmentRel P.toRel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v huv
    rw [toRel_eq_true] at huv ⊢
    rcases huv with ⟨S, hS, hu, hv⟩
    exact ⟨S, hS, hv, hu⟩
  · intro u v w huv hvw
    rw [toRel_eq_true] at huv hvw ⊢
    rcases huv with ⟨S₁, hS₁, hu, hv₁⟩
    rcases hvw with ⟨S₂, hS₂, hv₂, hw⟩
    have hS : S₁ = S₂ := P.pairwiseDisjoint.eq hS₁ hS₂
      (Set.not_disjoint_iff.mpr ⟨v, hv₁, hv₂⟩)
    exact ⟨S₁, hS₁, hu, hS ▸ hw⟩
  · intro u v huv
    rw [toRel_eq_true] at huv
    rcases huv with ⟨S, hS, hu, hv⟩
    exact (P.isSegment_mem S hS).le_or_le hu hv
  · intro u v w huv huw hwv
    rw [toRel_eq_true] at huv ⊢
    rcases huv with ⟨S, hS, hu, hv⟩
    exact ⟨S, hS, hu, (P.isSegment_mem S hS).mem_of_le hu hv huw hwv⟩

/-- The range of `TreePartition.toRel` is precisely `{R | IsSegmentRel R}`. -/
theorem range_toRel : Set.range TreePartition.toRel = {R | IsSegmentRel R} := by
  ext R
  constructor
  · rintro ⟨P, rfl⟩
    exact isSegmentRel_toRel P
  · rintro ⟨hsym, htrans, hcomp, hconv⟩
    let seg : DyadicTree → Set DyadicTree := fun u ↦ {v | R (u, v) = true}
    let P : TreePartition :=
      { segments := {S | ∃ u : DyadicTree, R (u, u) = true ∧ S = seg u}
        isSegment_mem := by
          rintro S ⟨u, _, rfl⟩
          refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy w hxw hwy ↦ ?_⟩
          · exact hcomp x y (htrans x u y (hsym u x hx) hy)
          · exact htrans u x w hx (hconv x y w (htrans x u y (hsym u x hx) hy) hxw hwy)
        nonempty_mem := by
          rintro S ⟨u, huu, rfl⟩
          exact ⟨u, huu⟩
        pairwiseDisjoint := by
          rintro S₁ ⟨u₁, _, rfl⟩ S₂ ⟨u₂, _, rfl⟩ hne
          rw [Set.disjoint_left]
          intro w hw₁ hw₂
          apply hne
          ext v
          exact ⟨fun hv ↦ htrans u₂ u₁ v (htrans u₂ w u₁ hw₂ (hsym u₁ w hw₁)) hv,
                 fun hv ↦ htrans u₁ u₂ v (htrans u₁ w u₂ hw₁ (hsym u₂ w hw₂)) hv⟩ }
    refine ⟨P, ?_⟩
    ext ⟨x, y⟩
    rw [Bool.eq_iff_iff, toRel_eq_true]
    constructor
    · rintro ⟨S, ⟨u, _, rfl⟩, hx, hy⟩
      exact htrans x u y (hsym u x hx) hy
    · intro hxy
      have hxx : R (x, x) = true := htrans x y x hxy (hsym x y hxy)
      exact ⟨seg x, ⟨x, hxx, rfl⟩, hxx, hxy⟩

/-- Explicit characterization of `Set.range TreePartition.toRel` by symmetry, transitivity,
comparability, and order-convexity. -/
theorem range_toRel_eq :
    Set.range TreePartition.toRel =
      {R | (∀ u v, R (u, v) = true → R (v, u) = true) ∧
           (∀ u v w, R (u, v) = true → R (v, w) = true → R (u, w) = true) ∧
           (∀ u v, R (u, v) = true → u ≤ v ∨ v ≤ u) ∧
           (∀ u v w, R (u, v) = true → u ≤ w → w ≤ v → R (u, w) = true)} :=
  range_toRel

private theorem isClosed_eval_eq (p : DyadicTree × DyadicTree) (b : Bool) :
    IsClosed {R : DyadicTree × DyadicTree → Bool | R p = b} :=
  isClosed_singleton.preimage (continuous_apply p)

/-- The set `{R | IsSegmentRel R}` is closed in `DyadicTree × DyadicTree → Bool`. -/
theorem isClosed_isSegmentRel : IsClosed {R : DyadicTree × DyadicTree → Bool | IsSegmentRel R} := by
  have heq : {R : DyadicTree × DyadicTree → Bool | IsSegmentRel R} =
      (⋂ u, ⋂ v, {R | R (u, v) = false} ∪ {R | R (v, u) = true}) ∩
      (⋂ u, ⋂ v, ⋂ w, {R | R (u, v) = false} ∪ {R | R (v, w) = false} ∪ {R | R (u, w) = true}) ∩
      (⋂ u, ⋂ v, {R | R (u, v) = false} ∪ {R | u ≤ v ∨ v ≤ u}) ∩
      (⋂ u, ⋂ v, ⋂ w, {R | R (u, v) = false} ∪ {R | ¬ (u ≤ w ∧ w ≤ v)} ∪
        {R | R (u, w) = true}) := by
    ext R
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_ofPred_eq,
      Bool.eq_false_iff, IsSegmentRel, imp_iff_not_or, not_and, or_assoc]
    tauto
  rw [heq]
  refine (((isClosed_iInter fun u ↦ isClosed_iInter fun v ↦
      (isClosed_eval_eq (u, v) false).union (isClosed_eval_eq (v, u) true)).inter
    (isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun w ↦
      ((isClosed_eval_eq (u, v) false).union (isClosed_eval_eq (v, w) false)).union
        (isClosed_eval_eq (u, w) true))).inter
    (isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ ?_)).inter
    (isClosed_iInter fun u ↦ isClosed_iInter fun v ↦ isClosed_iInter fun w ↦ ?_)
  · by_cases h : u ≤ v ∨ v ≤ u
    · have huniv : {R : DyadicTree × DyadicTree → Bool | u ≤ v ∨ v ≤ u} = Set.univ := by
        ext R; simp [h]
      rw [huniv, Set.union_univ]
      exact isClosed_univ
    · have hempty : {R : DyadicTree × DyadicTree → Bool | u ≤ v ∨ v ≤ u} = ∅ := by
        ext R; simp [h]
      rw [hempty, Set.union_empty]
      exact isClosed_eval_eq (u, v) false
  · by_cases h : u ≤ w ∧ w ≤ v
    · have hempty : {R : DyadicTree × DyadicTree → Bool | ¬ (u ≤ w ∧ w ≤ v)} = ∅ := by
        ext R; simp [h]
      rw [hempty, Set.union_empty]
      exact (isClosed_eval_eq (u, v) false).union (isClosed_eval_eq (u, w) true)
    · have huniv : {R : DyadicTree × DyadicTree → Bool | ¬ (u ≤ w ∧ w ≤ v)} = Set.univ := by
        ext R; simp [h]
      rw [huniv, Set.union_univ, Set.univ_union]
      exact isClosed_univ

/-- `Set.range TreePartition.toRel` is a closed subset of `DyadicTree × DyadicTree → Bool`. -/
theorem isClosed_range_toRel : IsClosed (Set.range TreePartition.toRel) := by
  rw [range_toRel]
  exact isClosed_isSegmentRel

/-- Product topology on `TreePartition` induced by `TreePartition.toRel`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace TreePartition :=
  TopologicalSpace.induced TreePartition.toRel inferInstance

/-- `TreePartition.toRel` is a topological inducing map. -/
theorem isInducing_toRel : Topology.IsInducing TreePartition.toRel := ⟨rfl⟩

/-- `TreePartition.toRel` is a topological embedding. -/
theorem isEmbedding_toRel : Topology.IsEmbedding TreePartition.toRel :=
  ⟨isInducing_toRel, toRel_injective⟩

/-- `TreePartition.toRel` is a closed topological embedding into
`DyadicTree × DyadicTree → Bool`. -/
theorem isClosedEmbedding_toRel : Topology.IsClosedEmbedding TreePartition.toRel :=
  ⟨isEmbedding_toRel, isClosed_range_toRel⟩

/-- `TreePartition.toRel` is continuous. -/
theorem continuous_toRel : Continuous TreePartition.toRel :=
  continuous_induced_dom

/-- `TreePartition` is a Hausdorff (`T2Space`) topological space. -/
instance instT2Space : T2Space TreePartition :=
  isEmbedding_toRel.t2Space

/-- `TreePartition` is a compact (`CompactSpace`) topological space. -/
instance instCompactSpace : CompactSpace TreePartition :=
  isClosedEmbedding_toRel.compactSpace

/-- For any two nodes `u, v : DyadicTree`, the set of partitions separating `u` and `v` is
closed in `TreePartition`. -/
theorem isClosed_separates (u v : DyadicTree) :
    IsClosed {P : TreePartition | P.Separates u v} := by
  have heq : {P : TreePartition | P.Separates u v} =
      (fun P : TreePartition ↦ P.toRel (u, v)) ⁻¹' {false} := by
    ext P
    simp [separates_iff_toRel_eq_false]
  rw [heq]
  exact isClosed_singleton.preimage ((continuous_apply (u, v)).comp continuous_toRel)

/-- Restricting `P.toRel` to `F × F` for a finite set `F : Finset DyadicTree` is continuous. -/
theorem continuous_restrictToRel (F : Finset DyadicTree) :
    Continuous (fun P : TreePartition ↦ fun p : F × F ↦ P.toRel (p.1.val, p.2.val)) :=
  continuous_pi fun p ↦ (continuous_apply (p.1.val, p.2.val)).comp continuous_toRel

/-- Any map out of `TreePartition` whose value depends only on the restriction of `P.toRel` to
`F × F` for some `F : Finset DyadicTree` is continuous. -/
theorem continuous_of_depends_on_finset {α : Type*} [TopologicalSpace α]
    {f : TreePartition → α} (F : Finset DyadicTree)
    (hf : ∀ P₁ P₂ : TreePartition,
      (∀ u ∈ F, ∀ v ∈ F, P₁.toRel (u, v) = P₂.toRel (u, v)) → f P₁ = f P₂) :
    Continuous f := by
  classical
  let res : TreePartition → (F × F → Bool) := fun P p ↦ P.toRel (p.1.val, p.2.val)
  let g : (F × F → Bool) → α := fun r ↦
    if h : ∃ P : TreePartition, res P = r then f (Classical.choose h) else f singletons
  have hfg : ∀ P : TreePartition, f P = g (res P) := by
    intro P
    have hex : ∃ P' : TreePartition, res P' = res P := ⟨P, rfl⟩
    have hbeta : g (res P) =
        if h : ∃ P' : TreePartition, res P' = res P then f (Classical.choose h)
        else f singletons := rfl
    rw [hbeta]
    split_ifs
    have h_ex := ‹∃ P' : TreePartition, res P' = res P›
    exact hf P (Classical.choose h_ex) fun u hu v hv ↦
      (congrFun h_ex.choose_spec (⟨u, hu⟩, ⟨v, hv⟩)).symm
  have heq : f = g ∘ res := funext hfg
  rw [heq]
  exact continuous_of_discreteTopology.comp (continuous_restrictToRel F)

/-- Any composition `P ↦ g (fun p : F × F ↦ P.toRel (p.1.1, p.2.1))` for a finite set
`F : Finset DyadicTree` is continuous. -/
theorem continuous_comp_finset {α : Type*} [TopologicalSpace α]
    (F : Finset DyadicTree) (g : (F × F → Bool) → α) :
    Continuous (fun P : TreePartition ↦ g (fun p : F × F ↦ P.toRel (p.1.val, p.2.val))) :=
  continuous_of_discreteTopology.comp (continuous_restrictToRel F)

/-- Any map out of `TreePartition` factoring through the nonempty trace of `P.segments` on a
finite set `F : Finset DyadicTree` is continuous. -/
theorem continuous_of_depends_on_finset_trace {α : Type*} [TopologicalSpace α]
    {f : TreePartition → α} (F : Finset DyadicTree)
    (hf : ∀ P₁ P₂ : TreePartition,
      {T | ∃ S ∈ P₁.segments, T = S ∩ (F : Set DyadicTree) ∧ T.Nonempty} =
        {T | ∃ S ∈ P₂.segments, T = S ∩ (F : Set DyadicTree) ∧ T.Nonempty} →
      f P₁ = f P₂) :
    Continuous f := by
  refine continuous_of_depends_on_finset F fun P₁ P₂ hrel ↦ hf P₁ P₂ ?_
  ext T
  suffices hsub : ∀ Q₁ Q₂ : TreePartition,
      (∀ u ∈ F, ∀ v ∈ F, Q₁.toRel (u, v) = Q₂.toRel (u, v)) →
      T ∈ {T' | ∃ S ∈ Q₁.segments, T' = S ∩ (F : Set DyadicTree) ∧ T'.Nonempty} →
      T ∈ {T' | ∃ S ∈ Q₂.segments, T' = S ∩ (F : Set DyadicTree) ∧ T'.Nonempty} from
    ⟨hsub P₁ P₂ hrel, hsub P₂ P₁ fun u hu v hv ↦ (hrel u hu v hv).symm⟩
  rintro Q₁ Q₂ hq ⟨S₁, hS₁, rfl, ⟨u, huS₁, huF⟩⟩
  have huu : Q₁.toRel (u, u) = true := (toRel_eq_true Q₁ (u, u)).mpr ⟨S₁, hS₁, huS₁, huS₁⟩
  rw [hq u huF u huF, toRel_eq_true] at huu
  rcases huu with ⟨S₂, hS₂, huS₂, _⟩
  dsimp only at huS₂
  refine ⟨S₂, hS₂, ?_, ⟨u, huS₁, huF⟩⟩
  ext w
  simp only [Set.mem_inter_iff, Finset.mem_coe]
  constructor
  · rintro ⟨hwS₁, hwF⟩
    have huw : Q₁.toRel (u, w) = true := (toRel_eq_true Q₁ (u, w)).mpr ⟨S₁, hS₁, huS₁, hwS₁⟩
    rw [hq u huF w hwF, toRel_eq_true] at huw
    rcases huw with ⟨S₂', hS₂', huS₂', hwS₂'⟩
    dsimp only at huS₂' hwS₂'
    have hS : S₂ = S₂' := Q₂.pairwiseDisjoint.eq hS₂ hS₂'
      (Set.not_disjoint_iff.mpr ⟨u, huS₂, huS₂'⟩)
    exact ⟨hS ▸ hwS₂', hwF⟩
  · rintro ⟨hwS₂, hwF⟩
    have huw : Q₂.toRel (u, w) = true := (toRel_eq_true Q₂ (u, w)).mpr ⟨S₂, hS₂, huS₂, hwS₂⟩
    rw [← hq u huF w hwF, toRel_eq_true] at huw
    rcases huw with ⟨S₁', hS₁', huS₁', hwS₁'⟩
    dsimp only at huS₁' hwS₁'
    have hS : S₁ = S₁' := Q₁.pairwiseDisjoint.eq hS₁ hS₁'
      (Set.not_disjoint_iff.mpr ⟨u, huS₁, huS₁'⟩)
    exact ⟨hS ▸ hwS₁', hwF⟩

/-- Restriction to a complete subtree `K` is a continuous map `TreePartition → TreePartition`. -/
theorem continuous_restrict {K : Set DyadicTree} (hK : IsCompleteSubtree K) :
    Continuous (fun P : TreePartition ↦ P.restrict K hK) := by
  rw [isInducing_toRel.continuous_iff]
  refine continuous_pi fun ⟨u, v⟩ ↦ continuous_of_depends_on_finset {u, v} fun P₁ P₂ hrel ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Bool.eq_iff_iff, toRel_restrict, toRel_restrict]
  have huv : P₁.toRel (u, v) = P₂.toRel (u, v) :=
    hrel u (Finset.mem_insert_self u {v}) v (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  rw [huv]

end TreePartition

end PaperLib
