/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max

/-!
# Set-Test Trees and Two-Way Comparison Search Trees

Foundational definitions and structural properties for decision trees with general
set-membership queries (`PaperLib.SetTestTree`) and search trees with 2-way (`=` and `<`)
comparisons (`PaperLib.TwoWaySearchTree`), supporting arbitrary finite key subsets `s : Finset α`
over any `LinearOrder α` and arbitrary real weights `w : α → ℝ`.

## Main declarations

- `PaperLib.SetTestTree`: binary decision tree branching on set membership `q ∈ A`.
- `PaperLib.SetTestTree.search`, `PaperLib.SetTestTree.depthOf`, `PaperLib.SetTestTree.leafKeys`,
  `PaperLib.SetTestTree.IsSearchTreeOn`, `PaperLib.SetTestTree.cost`: search evaluation, query
  depth, valid search-tree predicate, and weighted query cost.
- `PaperLib.SetTestTree.rotateLeft`, `PaperLib.SetTestTree.rotateRight`,
  `PaperLib.SetTestTree.complNode`,
  `PaperLib.SetTestTree.rotateLeft_isSearchTreeOn_iff_rotateRight`,
  `PaperLib.SetTestTree.rotate_isSearchTreeOn_iff_subset`: general query tree rotation and the
  Containment Property.
- `PaperLib.TestKind`: tag distinguishing equal-to (`PaperLib.TestKind.eq`) and less-than
  (`PaperLib.TestKind.lt`) comparisons.
- `PaperLib.TwoWaySearchTree`: binary search tree with leaves, equal-to tests, and less-than
  tests.
- `PaperLib.TwoWaySearchTree.mkNode`, `PaperLib.TwoWaySearchTree.eqGeKeys`,
  `PaperLib.TwoWaySearchTree.neLtKeys`: uniform unspecified-comparison node constructor
  (`= / ≥` vs `≠ / <` branch split) and key partitions.
- `PaperLib.TwoWaySearchTree.toSetTestTree`, `PaperLib.TwoWaySearchTree.search`,
  `PaperLib.TwoWaySearchTree.depthOf`, `PaperLib.TwoWaySearchTree.numNodes`,
  `PaperLib.TwoWaySearchTree.height`, `PaperLib.TwoWaySearchTree.leafKeys`,
  `PaperLib.TwoWaySearchTree.IsSearchTreeOn`, `PaperLib.TwoWaySearchTree.weight`,
  `PaperLib.TwoWaySearchTree.cost`: set-test embedding, search semantics, depth, size, weight,
  and cost recursion lemmas.
- `PaperLib.TwoWaySearchTree.mapOrderIso`, `PaperLib.TwoWaySearchTree.dualTree`: transport along
  order isomorphisms and order-dual reflection.

## References

- T. C. Hu and A. C. Tucker, *Optimal Computer Search Trees and Variable-Length Alphabetical
  Codes*, SIAM J. Appl. Math. (1971), `doi:10.1137/0121057`.
- T. C. Hu and K. C. Tan, *Path Length of Binary Search Trees*, SIAM J. Appl. Math. (1972),
  `doi:10.1137/0122024`.
- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer (1993), `doi:10.1007/978-3-642-78240-4`.
- C. Martínez and S. Roura, *Randomized binary search trees*, J. ACM (1998),
  `doi:10.1145/274787.274812`.
* Sunny Atalig, Marek Chrobak, *A Tight Threshold Bound for Search Trees with 2-way
  Comparisons*, arXiv:2312.03896 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-- A binary decision tree whose internal nodes test membership `q ∈ A` (`A : Set α`) and
whose leaves return a key in `α`. -/
inductive SetTestTree (α : Type*) : Type _
  | leaf : α → SetTestTree α
  | node : Set α → SetTestTree α → SetTestTree α → SetTestTree α

namespace SetTestTree

section Core
variable {α : Type*}

/-- Evaluate a `SetTestTree` on query `q : α`. -/
noncomputable def search : SetTestTree α → α → α
  | .leaf k, _ => k
  | .node A l r, q => @ite _ (q ∈ A) (Classical.propDecidable _) (l.search q) (r.search q)

lemma search_def (T : SetTestTree α) (q : α) :
    T.search q = match T with
      | .leaf k => k
      | .node A l r => @ite _ (q ∈ A) (Classical.propDecidable _) (l.search q) (r.search q) := by
  cases T <;> rfl

@[simp, grind =]
theorem search_leaf (k q : α) : (SetTestTree.leaf k).search q = k := by
  dsimp only [search]

@[simp, grind =]
theorem search_node_of_mem {A : Set α} {l r : SetTestTree α} {q : α} (hq : q ∈ A) :
    (SetTestTree.node A l r).search q = l.search q := by
  classical
  dsimp only [search]
  exact ite_eq_left_iff.mpr (fun h ↦ absurd hq h)

@[simp, grind =]
theorem search_node_of_not_mem {A : Set α} {l r : SetTestTree α} {q : α} (hq : q ∉ A) :
    (SetTestTree.node A l r).search q = r.search q := by
  classical
  dsimp only [search]
  exact ite_eq_right_iff.mpr (fun h ↦ absurd h hq)

/-- Number of set-membership comparisons performed when querying `q` in `T`. -/
noncomputable def depthOf : SetTestTree α → α → ℕ
  | .leaf _, _ => 0
  | .node A l r, q => 1 + @ite _ (q ∈ A) (Classical.propDecidable _) (l.depthOf q) (r.depthOf q)

lemma depthOf_def (T : SetTestTree α) (q : α) :
    T.depthOf q = match T with
      | .leaf _ => 0
      | .node A l r =>
          1 + @ite _ (q ∈ A) (Classical.propDecidable _) (l.depthOf q) (r.depthOf q) := by
  cases T <;> rfl

@[simp, grind =]
theorem depthOf_leaf (k q : α) : (SetTestTree.leaf k).depthOf q = 0 := by
  dsimp only [depthOf]

@[simp, grind =]
theorem depthOf_node_of_mem {A : Set α} {l r : SetTestTree α} {q : α} (hq : q ∈ A) :
    (SetTestTree.node A l r).depthOf q = 1 + l.depthOf q := by
  classical
  dsimp only [depthOf]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hq h)]

@[simp, grind =]
theorem depthOf_node_of_not_mem {A : Set α} {l r : SetTestTree α} {q : α} (hq : q ∉ A) :
    (SetTestTree.node A l r).depthOf q = 1 + r.depthOf q := by
  classical
  dsimp only [depthOf]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hq)]

/-- Finset of keys labeling leaves of a `SetTestTree`. -/
@[expose]
def leafKeys [DecidableEq α] : SetTestTree α → Finset α
  | .leaf k => {k}
  | .node _ l r => l.leafKeys ∪ r.leafKeys

@[simp, grind =]
theorem leafKeys_leaf [DecidableEq α] (k : α) :
    (SetTestTree.leaf k).leafKeys = {k} := rfl

@[simp, grind =]
theorem leafKeys_node [DecidableEq α] (A : Set α) (l r : SetTestTree α) :
    (SetTestTree.node A l r).leafKeys = l.leafKeys ∪ r.leafKeys := rfl

/-- Every query output of `T` belongs to `T.leafKeys`. -/
theorem search_mem_leafKeys [DecidableEq α] (T : SetTestTree α) (q : α) :
    T.search q ∈ T.leafKeys := by
  induction T with
  | leaf k => simp
  | node A l r ihl ihr =>
      by_cases hq : q ∈ A
      · simp [hq, ihl]
      · simp [hq, ihr]

/-- `T.IsSearchTreeOn s` holds when `T` correctly identifies every key `q ∈ s`. -/
def IsSearchTreeOn (T : SetTestTree α) (s : Finset α) : Prop :=
  ∀ q ∈ s, T.search q = q

lemma isSearchTreeOn_def (T : SetTestTree α) (s : Finset α) :
    T.IsSearchTreeOn s = (∀ q ∈ s, T.search q = q) := by
  dsimp only [IsSearchTreeOn]

@[grind =]
theorem isSearchTreeOn_iff {T : SetTestTree α} {s : Finset α} :
    T.IsSearchTreeOn s ↔ ∀ q ∈ s, T.search q = q := Iff.rfl

/-- Weighted query cost `∑ q ∈ s, w q * depthOf T q`. -/
noncomputable def cost (T : SetTestTree α) (w : α → ℝ) (s : Finset α) : ℝ :=
  ∑ q ∈ s, w q * (T.depthOf q : ℝ)

lemma cost_def (T : SetTestTree α) (w : α → ℝ) (s : Finset α) :
    T.cost w s = ∑ q ∈ s, w q * (T.depthOf q : ℝ) := by
  dsimp only [cost]

@[simp, grind =]
theorem cost_leaf (k : α) (w : α → ℝ) (s : Finset α) :
    (SetTestTree.leaf k).cost w s = 0 := by
  simp [cost_def]

/-- Replace a node test `A` by its complement `Aᶜ` and swap branches. -/
@[expose]
def complNode (A : Set α) (l r : SetTestTree α) : SetTestTree α :=
  .node Aᶜ r l

@[simp, grind =]
theorem search_complNode (A : Set α) (l r : SetTestTree α) (q : α) :
    (complNode A l r).search q = (SetTestTree.node A l r).search q := by
  by_cases hq : q ∈ A
  · simp [complNode, hq]
  · simp [complNode, hq]

@[simp, grind =]
theorem depthOf_complNode (A : Set α) (l r : SetTestTree α) (q : α) :
    (complNode A l r).depthOf q = (SetTestTree.node A l r).depthOf q := by
  by_cases hq : q ∈ A
  · simp [complNode, hq]
  · simp [complNode, hq]

theorem isSearchTreeOn_complNode_iff (A : Set α) (l r : SetTestTree α) (s : Finset α) :
    (complNode A l r).IsSearchTreeOn s ↔ (SetTestTree.node A l r).IsSearchTreeOn s := by
  simp [isSearchTreeOn_iff]

/-- Left configuration `node A (node B X Y) Z` for a general query rotation. -/
@[expose]
def rotateLeft (A B : Set α) (X Y Z : SetTestTree α) : SetTestTree α :=
  .node A (.node B X Y) Z

/-- Right configuration `node B X (node A Y Z)` for a general query rotation. -/
@[expose]
def rotateRight (A B : Set α) (X Y Z : SetTestTree α) : SetTestTree α :=
  .node B X (.node A Y Z)

/-- A query `q` with `q ∈ B → q ∈ A` receives the exact same result under both rotation forms. -/
theorem rotateLeft_search_eq_rotateRight (A B : Set α) (X Y Z : SetTestTree α) {q : α}
    (hBA : q ∈ B → q ∈ A) :
    (rotateLeft A B X Y Z).search q = (rotateRight A B X Y Z).search q := by
  by_cases hB : q ∈ B
  · simp [rotateLeft, rotateRight, hB, hBA hB]
  · by_cases hA : q ∈ A
    · simp [rotateLeft, rotateRight, hB, hA]
    · simp [rotateLeft, rotateRight, hB, hA]

/-- Sufficient half of the Containment Property: if `B ∩ s ⊆ A`, `rotateLeft` and `rotateRight`
are simultaneously valid or invalid on `s`. -/
theorem rotateLeft_isSearchTreeOn_iff_rotateRight (A B : Set α) (X Y Z : SetTestTree α)
    (s : Finset α) (hBA : ∀ q ∈ s, q ∈ B → q ∈ A) :
    (rotateLeft A B X Y Z).IsSearchTreeOn s ↔ (rotateRight A B X Y Z).IsSearchTreeOn s := by
  refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · rw [← rotateLeft_search_eq_rotateRight A B X Y Z (hBA q hq)]
    exact h q hq
  · rw [rotateLeft_search_eq_rotateRight A B X Y Z (hBA q hq)]
    exact h q hq

/-- Necessary half of the Containment Property when `Z` cannot match any `q ∈ s ∩ B`. -/
theorem subset_of_rotate_isSearchTreeOn_of_ne (A B : Set α) (X Y Z : SetTestTree α)
    (s : Finset α) (hL : (rotateLeft A B X Y Z).IsSearchTreeOn s)
    (hZ : ∀ q ∈ s, q ∈ B → Z.search q ≠ q) :
    ∀ q ∈ s, q ∈ B → q ∈ A := by
  intro q hqs hqB
  by_contra hqA
  have hqL : (rotateLeft A B X Y Z).search q = q := hL q hqs
  simp only [rotateLeft, search_node_of_not_mem hqA] at hqL
  exact hZ q hqs hqB hqL

/-- Full Containment Property on `SetTestTree`: assuming `rotateLeft` is valid on `s` and `X` and
`Z` have disjoint leaf sets, `rotateRight` is valid on `s` if and only if `B ∩ s ⊆ A`. -/
theorem rotate_isSearchTreeOn_iff_subset [DecidableEq α] (A B : Set α) (X Y Z : SetTestTree α)
    (s : Finset α) (hL : (rotateLeft A B X Y Z).IsSearchTreeOn s)
    (hdisj : Disjoint X.leafKeys Z.leafKeys) :
    (rotateRight A B X Y Z).IsSearchTreeOn s ↔ ∀ q ∈ s, q ∈ B → q ∈ A := by
  refine ⟨fun hR q hqs hqB ↦ ?_, fun hBA ↦
    (rotateLeft_isSearchTreeOn_iff_rotateRight A B X Y Z s hBA).mp hL⟩
  refine subset_of_rotate_isSearchTreeOn_of_ne A B X Y Z s hL (fun q' hq's hq'B hZ ↦ ?_) q hqs hqB
  have hX : X.search q' = q' := by
    have hq'R := hR q' hq's
    simpa [rotateRight, hq'B] using hq'R
  have hmX : q' ∈ X.leafKeys := hX ▸ X.search_mem_leafKeys q'
  have hmZ : q' ∈ Z.leafKeys := hZ ▸ Z.search_mem_leafKeys q'
  exact Finset.disjoint_left.mp hdisj hmX hmZ

end Core

end SetTestTree

/-- Kind of comparison performed at an internal node of a 2-way comparison search tree. -/
inductive TestKind : Type
  | eq
  | lt
  deriving DecidableEq, Repr

/-- Binary search tree using 2-way comparisons (`= k` and `< k`). At `eqNode k y n`, the first
child `y` takes the `=` ("yes") branch and `n` takes the `≠` ("no") branch. At `ltNode k l r`,
the first child `l` takes the `<` ("yes") branch and `r` takes the `≥` ("no") branch. -/
inductive TwoWaySearchTree (α : Type*) : Type _
  | leaf : α → TwoWaySearchTree α
  | eqNode : α → TwoWaySearchTree α → TwoWaySearchTree α → TwoWaySearchTree α
  | ltNode : α → TwoWaySearchTree α → TwoWaySearchTree α → TwoWaySearchTree α
  deriving DecidableEq, Repr

namespace TwoWaySearchTree

section Structural
variable {α : Type*}

/-- Construct an internal node with unified unspecified-test branch orientation (`eqGe` for the
`=` / `≥` outcome and `neLt` for the `≠` / `<` outcome). -/
@[expose]
def mkNode (kind : TestKind) (k : α) (eqGe neLt : TwoWaySearchTree α) : TwoWaySearchTree α :=
  match kind with
  | .eq => .eqNode k eqGe neLt
  | .lt => .ltNode k neLt eqGe

@[simp, grind =]
theorem mkNode_eq (k : α) (eqGe neLt : TwoWaySearchTree α) :
    mkNode .eq k eqGe neLt = .eqNode k eqGe neLt := rfl

@[simp, grind =]
theorem mkNode_lt (k : α) (eqGe neLt : TwoWaySearchTree α) :
    mkNode .lt k eqGe neLt = .ltNode k neLt eqGe := rfl

/-- Total number of nodes (internal nodes plus leaves) in `T`. -/
@[expose]
def numNodes : TwoWaySearchTree α → ℕ
  | .leaf _ => 1
  | .eqNode _ l r => 1 + l.numNodes + r.numNodes
  | .ltNode _ l r => 1 + l.numNodes + r.numNodes

@[simp, grind =]
theorem numNodes_leaf (k : α) : (TwoWaySearchTree.leaf k).numNodes = 1 := rfl

@[simp, grind =]
theorem numNodes_eqNode (k : α) (l r : TwoWaySearchTree α) :
    (TwoWaySearchTree.eqNode k l r).numNodes = 1 + l.numNodes + r.numNodes := rfl

@[simp, grind =]
theorem numNodes_ltNode (k : α) (l r : TwoWaySearchTree α) :
    (TwoWaySearchTree.ltNode k l r).numNodes = 1 + l.numNodes + r.numNodes := rfl

/-- Every 2-way comparison search tree has at least one node. -/
theorem numNodes_pos (T : TwoWaySearchTree α) : 0 < T.numNodes := by
  cases T <;> simp only [numNodes_leaf, numNodes_eqNode, numNodes_ltNode] <;> omega

/-- Height (maximum leaf depth) of `T`. -/
@[expose]
def height : TwoWaySearchTree α → ℕ
  | .leaf _ => 0
  | .eqNode _ l r => 1 + max l.height r.height
  | .ltNode _ l r => 1 + max l.height r.height

@[simp, grind =]
theorem height_leaf (k : α) : (TwoWaySearchTree.leaf k).height = 0 := rfl

@[simp, grind =]
theorem height_eqNode (k : α) (l r : TwoWaySearchTree α) :
    (TwoWaySearchTree.eqNode k l r).height = 1 + max l.height r.height := rfl

@[simp, grind =]
theorem height_ltNode (k : α) (l r : TwoWaySearchTree α) :
    (TwoWaySearchTree.ltNode k l r).height = 1 + max l.height r.height := rfl

/-- Finset of keys labeling leaves of a `TwoWaySearchTree`. -/
@[expose]
def leafKeys [DecidableEq α] : TwoWaySearchTree α → Finset α
  | .leaf k => {k}
  | .eqNode _ l r => l.leafKeys ∪ r.leafKeys
  | .ltNode _ l r => l.leafKeys ∪ r.leafKeys

@[simp, grind =]
theorem leafKeys_leaf [DecidableEq α] (k : α) :
    (TwoWaySearchTree.leaf k).leafKeys = {k} := rfl

@[simp, grind =]
theorem leafKeys_eqNode [DecidableEq α] (k : α) (l r : TwoWaySearchTree α) :
    (TwoWaySearchTree.eqNode k l r).leafKeys = l.leafKeys ∪ r.leafKeys := rfl

@[simp, grind =]
theorem leafKeys_ltNode [DecidableEq α] (k : α) (l r : TwoWaySearchTree α) :
    (TwoWaySearchTree.ltNode k l r).leafKeys = l.leafKeys ∪ r.leafKeys := rfl

/-- View a `TwoWaySearchTree` as a `SetTestTree` with singleton and lower-ray tests. -/
@[expose]
def toSetTestTree [Preorder α] : TwoWaySearchTree α → SetTestTree α
  | .leaf k => .leaf k
  | .eqNode k l r => .node {k} l.toSetTestTree r.toSetTestTree
  | .ltNode k l r => .node (Set.Iio k) l.toSetTestTree r.toSetTestTree

@[simp, grind =]
theorem toSetTestTree_leaf [Preorder α] (k : α) :
    (TwoWaySearchTree.leaf k).toSetTestTree = SetTestTree.leaf k := rfl

@[simp, grind =]
theorem toSetTestTree_eqNode [Preorder α] (k : α) (l r : TwoWaySearchTree α) :
    (TwoWaySearchTree.eqNode k l r).toSetTestTree =
      SetTestTree.node {k} l.toSetTestTree r.toSetTestTree := rfl

@[simp, grind =]
theorem toSetTestTree_ltNode [Preorder α] (k : α) (l r : TwoWaySearchTree α) :
    (TwoWaySearchTree.ltNode k l r).toSetTestTree =
      SetTestTree.node (Set.Iio k) l.toSetTestTree r.toSetTestTree := rfl

end Structural

section KeyPartition
variable {α : Type*} [LinearOrder α]

/-- Subset of keys in `s` directed to the `= / ≥` branch of a comparison `kind` against `k`. -/
@[expose]
def eqGeKeys (kind : TestKind) (k : α) (s : Finset α) : Finset α :=
  match kind with
  | .eq => if k ∈ s then {k} else ∅
  | .lt => s.filter (k ≤ ·)

/-- Subset of keys in `s` directed to the `≠ / <` branch of a comparison `kind` against `k`. -/
@[expose]
def neLtKeys (kind : TestKind) (k : α) (s : Finset α) : Finset α :=
  match kind with
  | .eq => s.erase k
  | .lt => s.filter (· < k)

@[simp, grind =]
theorem eqGeKeys_eq (k : α) (s : Finset α) :
    eqGeKeys .eq k s = if k ∈ s then {k} else ∅ := rfl

@[simp, grind =]
theorem eqGeKeys_lt (k : α) (s : Finset α) :
    eqGeKeys .lt k s = s.filter (k ≤ ·) := rfl

@[simp, grind =]
theorem neLtKeys_eq (k : α) (s : Finset α) :
    neLtKeys .eq k s = s.erase k := rfl

@[simp, grind =]
theorem neLtKeys_lt (k : α) (s : Finset α) :
    neLtKeys .lt k s = s.filter (· < k) := rfl

/-- Membership characterization for `eqGeKeys kind k s`. -/
theorem mem_eqGeKeys {kind : TestKind} {k : α} {s : Finset α} {q : α} :
    q ∈ eqGeKeys kind k s ↔
      q ∈ s ∧ match kind with | .eq => q = k | .lt => k ≤ q := by
  cases kind
  · by_cases hk : k ∈ s
    · simp only [eqGeKeys_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Finset.mem_singleton]
      exact ⟨fun h ↦ ⟨h ▸ hk, h⟩, fun ⟨_, h⟩ ↦ h⟩
    · simp only [eqGeKeys_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Finset.notMem_empty,
        false_iff, not_and]
      intro hqs hqk
      exact hk (hqk ▸ hqs)
  · simp

/-- Membership characterization for `neLtKeys kind k s`. -/
theorem mem_neLtKeys {kind : TestKind} {k : α} {s : Finset α} {q : α} :
    q ∈ neLtKeys kind k s ↔
      q ∈ s ∧ match kind with | .eq => q ≠ k | .lt => q < k := by
  cases kind <;> simp [and_comm]

/-- `eqGeKeys kind k s` is a subset of `s`. -/
theorem eqGeKeys_subset (kind : TestKind) (k : α) (s : Finset α) :
    eqGeKeys kind k s ⊆ s := by
  intro q hq
  exact (mem_eqGeKeys.mp hq).1

/-- `neLtKeys kind k s` is a subset of `s`. -/
theorem neLtKeys_subset (kind : TestKind) (k : α) (s : Finset α) :
    neLtKeys kind k s ⊆ s := by
  intro q hq
  exact (mem_neLtKeys.mp hq).1

/-- The `= / ≥` and `≠ / <` branch subsets of `s` induced by `(kind, k)` are disjoint. -/
theorem disjoint_eqGeKeys_neLtKeys (kind : TestKind) (k : α) (s : Finset α) :
    Disjoint (eqGeKeys kind k s) (neLtKeys kind k s) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  rw [mem_eqGeKeys] at h1
  rw [mem_neLtKeys] at h2
  cases kind <;> simp only at h1 h2
  · exact h2.2 h1.2
  · exact not_le_of_gt h2.2 h1.2

/-- The `= / ≥` and `≠ / <` branch subsets cover `s`. -/
theorem eqGeKeys_union_neLtKeys (kind : TestKind) (k : α) (s : Finset α) :
    eqGeKeys kind k s ∪ neLtKeys kind k s = s := by
  ext q
  simp only [Finset.mem_union, mem_eqGeKeys, mem_neLtKeys]
  cases kind
  · constructor
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    · intro hq
      by_cases hqk : q = k
      · exact Or.inl ⟨hq, hqk⟩
      · exact Or.inr ⟨hq, hqk⟩
  · constructor
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    · intro hq
      rcases le_or_gt k q with hle | hlt
      · exact Or.inl ⟨hq, hle⟩
      · exact Or.inr ⟨hq, hlt⟩

/-- Cardinality of `eqGeKeys kind k s` plus `neLtKeys kind k s` equals `s.card`. -/
theorem card_eqGeKeys_add_card_neLtKeys (kind : TestKind) (k : α) (s : Finset α) :
    (eqGeKeys kind k s).card + (neLtKeys kind k s).card = s.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_eqGeKeys_neLtKeys kind k s),
    eqGeKeys_union_neLtKeys]

end KeyPartition

section SearchAndCost
variable {α : Type*} [LinearOrder α]

/-- Evaluate a `TwoWaySearchTree` on query `q : α`. -/
@[expose]
def search : TwoWaySearchTree α → α → α
  | .leaf k, _ => k
  | .eqNode k l r, q => if q = k then l.search q else r.search q
  | .ltNode k l r, q => if q < k then l.search q else r.search q

lemma search_def (T : TwoWaySearchTree α) (q : α) :
    T.search q = match T with
      | .leaf k => k
      | .eqNode k l r => if q = k then l.search q else r.search q
      | .ltNode k l r => if q < k then l.search q else r.search q := by
  cases T <;> rfl

@[simp, grind =]
theorem search_leaf (k q : α) : (TwoWaySearchTree.leaf k).search q = k := rfl

@[simp, grind =]
theorem search_eqNode (k : α) (l r : TwoWaySearchTree α) (q : α) :
    (TwoWaySearchTree.eqNode k l r).search q = if q = k then l.search q else r.search q := rfl

@[simp, grind =]
theorem search_ltNode (k : α) (l r : TwoWaySearchTree α) (q : α) :
    (TwoWaySearchTree.ltNode k l r).search q = if q < k then l.search q else r.search q := rfl

/-- Evaluation of `search` at an unspecified comparison constructor `mkNode kind k eqGe neLt`. -/
theorem search_mkNode (kind : TestKind) (k : α) (eqGe neLt : TwoWaySearchTree α) (q : α) :
    (mkNode kind k eqGe neLt).search q =
      match kind with
      | .eq => if q = k then eqGe.search q else neLt.search q
      | .lt => if q < k then neLt.search q else eqGe.search q := by
  cases kind <;> rfl

@[simp, grind =]
theorem toSetTestTree_search (T : TwoWaySearchTree α) (q : α) :
    T.toSetTestTree.search q = T.search q := by
  induction T with
  | leaf k => rfl
  | eqNode k l r ihl ihr =>
      by_cases hq : q = k
      · subst hq; simp [ihl]
      · simp [hq, ihr]
  | ltNode k l r ihl ihr =>
      by_cases hq : q < k
      · simp [hq, ihl]
      · simp [hq, ihr]

/-- Number of comparisons performed when querying `q` in `T`. -/
@[expose]
def depthOf : TwoWaySearchTree α → α → ℕ
  | .leaf _, _ => 0
  | .eqNode k l r, q => 1 + if q = k then l.depthOf q else r.depthOf q
  | .ltNode k l r, q => 1 + if q < k then l.depthOf q else r.depthOf q

lemma depthOf_def (T : TwoWaySearchTree α) (q : α) :
    T.depthOf q = match T with
      | .leaf _ => 0
      | .eqNode k l r => 1 + if q = k then l.depthOf q else r.depthOf q
      | .ltNode k l r => 1 + if q < k then l.depthOf q else r.depthOf q := by
  cases T <;> rfl

@[simp, grind =]
theorem depthOf_leaf (k q : α) : (TwoWaySearchTree.leaf k).depthOf q = 0 := rfl

@[simp, grind =]
theorem depthOf_eqNode (k : α) (l r : TwoWaySearchTree α) (q : α) :
    (TwoWaySearchTree.eqNode k l r).depthOf q = 1 + if q = k then l.depthOf q else r.depthOf q :=
  rfl

@[simp, grind =]
theorem depthOf_ltNode (k : α) (l r : TwoWaySearchTree α) (q : α) :
    (TwoWaySearchTree.ltNode k l r).depthOf q = 1 + if q < k then l.depthOf q else r.depthOf q :=
  rfl

/-- Evaluation of `depthOf` at an unspecified comparison constructor `mkNode kind k eqGe neLt`. -/
theorem depthOf_mkNode (kind : TestKind) (k : α) (eqGe neLt : TwoWaySearchTree α) (q : α) :
    (mkNode kind k eqGe neLt).depthOf q =
      1 + match kind with
        | .eq => if q = k then eqGe.depthOf q else neLt.depthOf q
        | .lt => if q < k then neLt.depthOf q else eqGe.depthOf q := by
  cases kind <;> rfl

@[simp, grind =]
theorem toSetTestTree_depthOf (T : TwoWaySearchTree α) (q : α) :
    T.toSetTestTree.depthOf q = T.depthOf q := by
  induction T with
  | leaf k => rfl
  | eqNode k l r ihl ihr =>
      by_cases hq : q = k
      · subst hq; simp [ihl]
      · simp [hq, ihr]
  | ltNode k l r ihl ihr =>
      by_cases hq : q < k
      · simp [hq, ihl]
      · simp [hq, ihr]

/-- `T.IsSearchTreeOn s` holds when querying every key `q ∈ s` returns `q`. -/
def IsSearchTreeOn (T : TwoWaySearchTree α) (s : Finset α) : Prop :=
  ∀ q ∈ s, T.search q = q

lemma isSearchTreeOn_def (T : TwoWaySearchTree α) (s : Finset α) :
    T.IsSearchTreeOn s = (∀ q ∈ s, T.search q = q) := by
  dsimp only [IsSearchTreeOn]

@[grind =]
theorem isSearchTreeOn_iff {T : TwoWaySearchTree α} {s : Finset α} :
    T.IsSearchTreeOn s ↔ ∀ q ∈ s, T.search q = q := Iff.rfl

theorem toSetTestTree_isSearchTreeOn_iff (T : TwoWaySearchTree α) (s : Finset α) :
    T.toSetTestTree.IsSearchTreeOn s ↔ T.IsSearchTreeOn s := by
  simp [SetTestTree.isSearchTreeOn_iff, isSearchTreeOn_iff]

/-- A leaf `leaf k` is a valid search tree on `s` if and only if every `q ∈ s` equals `k`. -/
theorem isSearchTreeOn_leaf (k : α) (s : Finset α) :
    (TwoWaySearchTree.leaf k).IsSearchTreeOn s ↔ ∀ q ∈ s, k = q := by
  simp [isSearchTreeOn_iff]

/-- The leaf `leaf k` is a valid search tree on the singleton `{k}`. -/
theorem isSearchTreeOn_singleton_leaf (k : α) :
    (TwoWaySearchTree.leaf k).IsSearchTreeOn {k} := by
  simp [isSearchTreeOn_iff]

theorem isSearchTreeOn_eqNode_iff {k : α} {l r : TwoWaySearchTree α} {s : Finset α} :
    (TwoWaySearchTree.eqNode k l r).IsSearchTreeOn s ↔
      l.IsSearchTreeOn (if k ∈ s then {k} else ∅) ∧ r.IsSearchTreeOn (s.erase k) := by
  rw [isSearchTreeOn_def]
  constructor
  · intro h
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · split_ifs at hq with hk
      · rcases Finset.mem_singleton.mp hq with rfl
        simpa using h q hk
      · simp at hq
    · obtain ⟨hne, hqs⟩ := Finset.mem_erase.mp hq
      simpa [hne] using h q hqs
  · rintro ⟨hl, hr⟩ q hqs
    by_cases hqk : q = k
    · subst hqk
      have hmem : q ∈ (if q ∈ s then ({q} : Finset α) else ∅) := by simp [hqs]
      simpa using hl q hmem
    · simpa [hqk] using hr q (Finset.mem_erase.mpr ⟨hqk, hqs⟩)

theorem isSearchTreeOn_ltNode_iff {k : α} {l r : TwoWaySearchTree α} {s : Finset α} :
    (TwoWaySearchTree.ltNode k l r).IsSearchTreeOn s ↔
      l.IsSearchTreeOn (s.filter (· < k)) ∧ r.IsSearchTreeOn (s.filter (k ≤ ·)) := by
  rw [isSearchTreeOn_def]
  constructor
  · intro h
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · obtain ⟨hqs, hlt⟩ := Finset.mem_filter.mp hq
      simpa [hlt] using h q hqs
    · obtain ⟨hqs, hle⟩ := Finset.mem_filter.mp hq
      simpa [not_lt_of_ge hle] using h q hqs
  · rintro ⟨hl, hr⟩ q hqs
    rcases lt_or_ge q k with hlt | hle
    · simpa [hlt] using hl q (Finset.mem_filter.mpr ⟨hqs, hlt⟩)
    · simpa [not_lt_of_ge hle] using hr q (Finset.mem_filter.mpr ⟨hqs, hle⟩)

theorem isSearchTreeOn_mkNode_iff {kind : TestKind} {k : α} {eqGe neLt : TwoWaySearchTree α}
    {s : Finset α} :
    (mkNode kind k eqGe neLt).IsSearchTreeOn s ↔
      eqGe.IsSearchTreeOn (eqGeKeys kind k s) ∧ neLt.IsSearchTreeOn (neLtKeys kind k s) := by
  cases kind
  · rw [mkNode_eq, isSearchTreeOn_eqNode_iff (α := α), eqGeKeys_eq, neLtKeys_eq]
  · rw [mkNode_lt, isSearchTreeOn_ltNode_iff (α := α), eqGeKeys_lt, neLtKeys_lt, and_comm]

/-- Search-tree validity is antitone with respect to the key set `s`. -/
theorem isSearchTreeOn_mono {T : TwoWaySearchTree α} {s₁ s₂ : Finset α} (hs : s₁ ⊆ s₂)
    (hT : T.IsSearchTreeOn s₂) : T.IsSearchTreeOn s₁ :=
  fun q hq ↦ hT q (hs hq)

/-- Every query output of `T` belongs to `T.leafKeys`. -/
theorem search_mem_leafKeys (T : TwoWaySearchTree α) (q : α) : T.search q ∈ T.leafKeys := by
  induction T with
  | leaf k => simp
  | eqNode k l r ihl ihr =>
      by_cases hq : q = k
      · subst hq; simp [ihl]
      · simp [hq, ihr]
  | ltNode k l r ihl ihr =>
      by_cases hq : q < k
      · simp [hq, ihl]
      · simp [hq, ihr]

end SearchAndCost

section Weight
variable {α : Type*}

/-- Total key weight `∑ q ∈ s, w q` of a finite key subset `s`. -/
def weight (w : α → ℝ) (s : Finset α) : ℝ := ∑ q ∈ s, w q

lemma weight_def (w : α → ℝ) (s : Finset α) : weight w s = ∑ q ∈ s, w q := by
  dsimp only [weight]

@[simp, grind =]
theorem weight_empty (w : α → ℝ) : weight w ∅ = 0 := Finset.sum_empty

@[simp, grind =]
theorem weight_singleton (w : α → ℝ) (k : α) : weight w {k} = w k := Finset.sum_singleton w k

/-- Weight of `insert k s` when `k ∉ s`. -/
theorem weight_insert (w : α → ℝ) [DecidableEq α] {k : α} {s : Finset α} (hk : k ∉ s) :
    weight w (insert k s) = w k + weight w s := Finset.sum_insert hk

/-- Nonnegativity of `weight w s` when `w` is nonnegative on `s`. -/
theorem weight_nonneg {w : α → ℝ} {s : Finset α} (hw : ∀ q ∈ s, 0 ≤ w q) : 0 ≤ weight w s :=
  Finset.sum_nonneg hw

/-- Monotonicity of `weight w` under subset inclusion on nonnegative weights. -/
theorem weight_le_weight_of_subset {w : α → ℝ} {s₁ s₂ : Finset α} (hs : s₁ ⊆ s₂)
    (hw : ∀ q ∈ s₂, 0 ≤ w q) : weight w s₁ ≤ weight w s₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hs (fun q hq _ ↦ hw q hq)

/-- A single key weight `w k` (`k ∈ s`) is at most `weight w s` when `w` is nonnegative on `s`. -/
theorem single_le_weight {w : α → ℝ} {s : Finset α} {k : α} (hk : k ∈ s)
    (hw : ∀ q ∈ s, 0 ≤ w q) : w k ≤ weight w s :=
  Finset.single_le_sum hw hk

/-- Decomposition `weight w (s.erase k) + w k = weight w s` for `k ∈ s`. -/
theorem weight_erase_add [DecidableEq α] {w : α → ℝ} {s : Finset α} {k : α} (hk : k ∈ s) :
    weight w (s.erase k) + w k = weight w s :=
  Finset.sum_erase_add s w hk

end Weight

section Cost
variable {α : Type*} [LinearOrder α]

/-- Weight partition across the `< k` and `k ≤ ·` subsets of `s`. -/
theorem weight_filter_lt_add_ge (w : α → ℝ) (k : α) (s : Finset α) :
    weight w (s.filter (· < k)) + weight w (s.filter (k ≤ ·)) = weight w s := by
  simpa [weight_def, not_lt] using Finset.sum_filter_add_sum_filter_not s (· < k) w

/-- Weight partition across `eqGeKeys kind k s` and `neLtKeys kind k s`. -/
theorem weight_eqGeKeys_add_neLtKeys (w : α → ℝ) (kind : TestKind) (k : α) (s : Finset α) :
    weight w (eqGeKeys kind k s) + weight w (neLtKeys kind k s) = weight w s := by
  cases kind
  · by_cases hk : k ∈ s
    · rw [eqGeKeys_eq, neLtKeys_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
        weight_singleton, add_comm]
      exact weight_erase_add hk
    · rw [eqGeKeys_eq, neLtKeys_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
        Finset.erase_eq_of_notMem hk, weight_empty, zero_add]
  · rw [eqGeKeys_lt, neLtKeys_lt, add_comm]
    exact weight_filter_lt_add_ge w k s

/-- Weighted search cost `∑ q ∈ s, w q * depthOf T q`. -/
def cost (T : TwoWaySearchTree α) (w : α → ℝ) (s : Finset α) : ℝ :=
  ∑ q ∈ s, w q * (T.depthOf q : ℝ)

lemma cost_def (T : TwoWaySearchTree α) (w : α → ℝ) (s : Finset α) :
    T.cost w s = ∑ q ∈ s, w q * (T.depthOf q : ℝ) := by
  dsimp only [cost]

@[simp]
theorem toSetTestTree_cost (T : TwoWaySearchTree α) (w : α → ℝ) (s : Finset α) :
    T.toSetTestTree.cost w s = T.cost w s := by
  simp [SetTestTree.cost_def, cost_def]

@[simp, grind =]
theorem cost_leaf (k : α) (w : α → ℝ) (s : Finset α) :
    (TwoWaySearchTree.leaf k).cost w s = 0 := by
  simp [cost_def]

/-- Nonnegativity of `T.cost w s` when `w` is nonnegative on `s`. -/
theorem cost_nonneg (T : TwoWaySearchTree α) {w : α → ℝ} {s : Finset α}
    (hw : ∀ q ∈ s, 0 ≤ w q) : 0 ≤ T.cost w s :=
  Finset.sum_nonneg (fun q hq ↦ mul_nonneg (hw q hq) (Nat.cast_nonneg _))

/-- Congruence of `cost` under pointwise equality of `depthOf` on `s`. -/
theorem cost_congr_depthOf {T₁ T₂ : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (h : ∀ q ∈ s, T₁.depthOf q = T₂.depthOf q) : T₁.cost w s = T₂.cost w s :=
  Finset.sum_congr rfl (fun q hq ↦ by rw [h q hq])

/-- Monotonicity of `cost` under pointwise `depthOf` bounds on nonnegative weights. -/
theorem cost_le_cost_of_depthOf_le {T₁ T₂ : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (hw : ∀ q ∈ s, 0 ≤ w q) (h : ∀ q ∈ s, T₁.depthOf q ≤ T₂.depthOf q) :
    T₁.cost w s ≤ T₂.cost w s := by
  refine Finset.sum_le_sum (fun q hq ↦ ?_)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h q hq)) (hw q hq)

/-- Additive cost recursion for an equal-to root `eqNode k l r` on `s`. -/
theorem cost_eqNode (k : α) (l r : TwoWaySearchTree α) (w : α → ℝ) (s : Finset α) :
    (TwoWaySearchTree.eqNode k l r).cost w s =
      weight w s + l.cost w (if k ∈ s then {k} else ∅) + r.cost w (s.erase k) := by
  by_cases hk : k ∈ s
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), cost_def, cost_def, cost_def, weight_def,
      ← Finset.add_sum_erase s _ hk, Finset.sum_singleton]
    have hsplit : ∑ q ∈ s.erase k, w q * (((TwoWaySearchTree.eqNode k l r).depthOf q : ℕ) : ℝ) =
        ∑ q ∈ s.erase k, (w q + w q * (r.depthOf q : ℝ)) := by
      refine Finset.sum_congr rfl (fun q hq ↦ ?_)
      have hne : q ≠ k := (Finset.mem_erase.mp hq).1
      simp [hne, Nat.cast_add, mul_add]
    rw [hsplit, Finset.sum_add_distrib, ← Finset.add_sum_erase s w hk]
    simp only [depthOf_eqNode, ↓reduceIte, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    rw [add_add_add_comm, ← add_assoc]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Finset.erase_eq_of_notMem hk,
      cost_def, cost_def, cost_def, weight_def]
    simp only [Finset.sum_empty, add_zero]
    have hsplit : ∑ q ∈ s, w q * (((TwoWaySearchTree.eqNode k l r).depthOf q : ℕ) : ℝ) =
        ∑ q ∈ s, (w q + w q * (r.depthOf q : ℝ)) := by
      refine Finset.sum_congr rfl (fun q hq ↦ ?_)
      have hne : q ≠ k := fun heq ↦ hk (heq ▸ hq)
      simp [hne, Nat.cast_add, mul_add]
    rw [hsplit, Finset.sum_add_distrib]

/-- Cost recursion for an equal-to root `eqNode k l r` when `k ∈ s`. -/
theorem cost_eqNode_mem {k : α} {l r : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (hk : k ∈ s) :
    (TwoWaySearchTree.eqNode k l r).cost w s =
      weight w s + l.cost w {k} + r.cost w (s.erase k) := by
  rw [cost_eqNode, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]

/-- Additive cost recursion for a less-than root `ltNode k l r` on `s`. -/
theorem cost_ltNode (k : α) (l r : TwoWaySearchTree α) (w : α → ℝ) (s : Finset α) :
    (TwoWaySearchTree.ltNode k l r).cost w s =
      weight w s + l.cost w (s.filter (· < k)) + r.cost w (s.filter (k ≤ ·)) := by
  rw [cost_def, cost_def, cost_def, weight_def]
  have hpart := (Finset.sum_filter_add_sum_filter_not s (· < k)
    (fun q ↦ w q * (((TwoWaySearchTree.ltNode k l r).depthOf q : ℕ) : ℝ))).symm
  rw [hpart]
  have h1 : ∑ q ∈ s.filter (· < k), w q * (((TwoWaySearchTree.ltNode k l r).depthOf q : ℕ) : ℝ) =
      ∑ q ∈ s.filter (· < k), (w q + w q * (l.depthOf q : ℝ)) := by
    refine Finset.sum_congr rfl (fun q hq ↦ ?_)
    have hlt : q < k := (Finset.mem_filter.mp hq).2
    simp [hlt, Nat.cast_add, mul_add]
  have h2 : ∑ q ∈ s.filter (fun q ↦ ¬ q < k),
        w q * (((TwoWaySearchTree.ltNode k l r).depthOf q : ℕ) : ℝ) =
      ∑ q ∈ s.filter (k ≤ ·), (w q + w q * (r.depthOf q : ℝ)) := by
    have hfilt : s.filter (fun q ↦ ¬ q < k) = s.filter (k ≤ ·) := by
      ext q; simp [not_lt]
    rw [hfilt]
    refine Finset.sum_congr rfl (fun q hq ↦ ?_)
    have hle : k ≤ q := (Finset.mem_filter.mp hq).2
    simp [not_lt_of_ge hle, Nat.cast_add, mul_add]
  rw [h1, h2, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hw := weight_filter_lt_add_ge w k s
  rw [weight_def, weight_def, weight_def] at hw
  rw [add_add_add_comm, hw, ← add_assoc]

/-- Additive cost recursion for an unspecified comparison node `mkNode kind k eqGe neLt` on `s`. -/
theorem cost_mkNode (kind : TestKind) (k : α) (eqGe neLt : TwoWaySearchTree α)
    (w : α → ℝ) (s : Finset α) :
    (mkNode kind k eqGe neLt).cost w s =
      weight w s + eqGe.cost w (eqGeKeys kind k s) + neLt.cost w (neLtKeys kind k s) := by
  cases kind
  · exact cost_eqNode k eqGe neLt w s
  · rw [mkNode_lt, cost_ltNode, eqGeKeys_lt, neLtKeys_lt, add_right_comm]

/-- Any valid search tree on `s` with at least two keys has every query at depth `≥ 1`. -/
theorem one_le_depthOf_of_isSearchTreeOn {T : TwoWaySearchTree α} {s : Finset α}
    (hT : T.IsSearchTreeOn s) (hs : 2 ≤ s.card) (q : α) :
    1 ≤ T.depthOf q := by
  cases T with
  | leaf k =>
      exfalso
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) hs)
      have hx' : k = x := by simpa using hT x hx
      have hy' : k = y := by simpa using hT y hy
      exact hxy (hx'.symm.trans hy')
  | eqNode k l r =>
      rw [depthOf_eqNode]
      omega
  | ltNode k l r =>
      rw [depthOf_ltNode]
      omega

/-- Every valid search tree on a key set `s` with `2 ≤ s.card` and nonnegative weights has cost
at least `weight w s`. -/
theorem cost_ge_weight_of_two_le_card {T : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (hT : T.IsSearchTreeOn s) (hw : ∀ q ∈ s, 0 ≤ w q) (hs : 2 ≤ s.card) :
    weight w s ≤ T.cost w s := by
  rw [weight_def, cost_def]
  refine Finset.sum_le_sum (fun q hq ↦ ?_)
  have hd : (1 : ℝ) ≤ (T.depthOf q : ℝ) := by
    exact_mod_cast one_le_depthOf_of_isSearchTreeOn hT hs q
  calc
    w q = w q * 1 := (mul_one _).symm
    _ ≤ w q * (T.depthOf q : ℝ) := mul_le_mul_of_nonneg_left hd (hw q hq)

end Cost

section Symmetry

/-- Transport a `TwoWaySearchTree` along an order isomorphism `e : α ≃o β`. -/
@[expose]
def mapOrderIso {α β : Type*} [LE α] [LE β] (e : α ≃o β) :
    TwoWaySearchTree α → TwoWaySearchTree β
  | .leaf k => .leaf (e k)
  | .eqNode k l r => .eqNode (e k) (l.mapOrderIso e) (r.mapOrderIso e)
  | .ltNode k l r => .ltNode (e k) (l.mapOrderIso e) (r.mapOrderIso e)

@[simp, grind =]
theorem mapOrderIso_leaf {α β : Type*} [LE α] [LE β] (e : α ≃o β) (k : α) :
    (TwoWaySearchTree.leaf k).mapOrderIso e = .leaf (e k) := rfl

@[simp, grind =]
theorem mapOrderIso_eqNode {α β : Type*} [LE α] [LE β] (e : α ≃o β) (k : α)
    (l r : TwoWaySearchTree α) :
    (TwoWaySearchTree.eqNode k l r).mapOrderIso e =
      .eqNode (e k) (l.mapOrderIso e) (r.mapOrderIso e) := rfl

@[simp, grind =]
theorem mapOrderIso_ltNode {α β : Type*} [LE α] [LE β] (e : α ≃o β) (k : α)
    (l r : TwoWaySearchTree α) :
    (TwoWaySearchTree.ltNode k l r).mapOrderIso e =
      .ltNode (e k) (l.mapOrderIso e) (r.mapOrderIso e) := rfl

@[simp]
theorem mapOrderIso_numNodes {α β : Type*} [LE α] [LE β] (e : α ≃o β) (T : TwoWaySearchTree α) :
    (T.mapOrderIso e).numNodes = T.numNodes := by
  induction T with
  | leaf _ => rfl
  | eqNode _ _ _ ihl ihr => simp [ihl, ihr]
  | ltNode _ _ _ ihl ihr => simp [ihl, ihr]

@[simp, grind =]
theorem mapOrderIso_search {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ≃o β)
    (T : TwoWaySearchTree α) (q : α) :
    (T.mapOrderIso e).search (e q) = e (T.search q) := by
  induction T with
  | leaf k => rfl
  | eqNode k l r ihl ihr =>
      by_cases hq : q = k
      · subst hq; simp [ihl]
      · simp [hq, e.injective.ne hq, ihr]
  | ltNode k l r ihl ihr =>
      by_cases hq : q < k
      · simp [hq, ihl]
      · simp [hq, e.lt_iff_lt, ihr]

@[simp, grind =]
theorem mapOrderIso_depthOf {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ≃o β)
    (T : TwoWaySearchTree α) (q : α) :
    (T.mapOrderIso e).depthOf (e q) = T.depthOf q := by
  induction T with
  | leaf _ => rfl
  | eqNode k l r ihl ihr =>
      by_cases hq : q = k
      · subst hq; simp [ihl]
      · simp [hq, e.injective.ne hq, ihr]
  | ltNode k l r ihl ihr =>
      by_cases hq : q < k
      · simp [hq, ihl]
      · simp [hq, e.lt_iff_lt, ihr]

/-- Transport along an order isomorphism `e : α ≃o β` preserves search-tree validity. -/
theorem mapOrderIso_isSearchTreeOn_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (T : TwoWaySearchTree α) (s : Finset α) :
    (T.mapOrderIso e).IsSearchTreeOn (s.map e.toEmbedding) ↔ T.IsSearchTreeOn s := by
  simp only [isSearchTreeOn_def, Finset.mem_map]
  constructor
  · intro h q hqs
    exact e.injective (by simpa [mapOrderIso_search] using h (e q) ⟨q, hqs, rfl⟩)
  · rintro h _ ⟨q, hqs, rfl⟩
    change (T.mapOrderIso e).search (e q) = e q
    rw [mapOrderIso_search, h q hqs]

@[simp]
theorem mapOrderIso_cost {α β : Type*} [LinearOrder α] [LinearOrder β] (e : α ≃o β)
    (T : TwoWaySearchTree α) (w : β → ℝ) (s : Finset α) :
    (T.mapOrderIso e).cost w (s.map e.toEmbedding) = T.cost (fun q ↦ w (e q)) s := by
  simp [cost_def, Finset.sum_map]

/-- Reflect a `TwoWaySearchTree α` to `TwoWaySearchTree αᵒᵈ` with respect to key set `s`. Each
`< k` split with nonempty `<`-branch becomes `< (toDual m)` where `m = max {x ∈ s | x < k}`,
and empty `<`-branches are collapsed onto the `≥`-branch. -/
@[expose]
def dualTree {α : Type*} [LinearOrder α] (s : Finset α) :
    TwoWaySearchTree α → TwoWaySearchTree αᵒᵈ
  | .leaf k => .leaf (OrderDual.toDual k)
  | .eqNode k l r =>
      .eqNode (OrderDual.toDual k) (l.dualTree {k}) (r.dualTree (s.erase k))
  | .ltNode k l r =>
      if h : (s.filter (· < k)).Nonempty then
        let m := (s.filter (· < k)).max' h
        .ltNode (OrderDual.toDual m)
          (r.dualTree (s.filter (k ≤ ·))) (l.dualTree (s.filter (· < k)))
      else
        r.dualTree (s.filter (k ≤ ·))

@[simp]
theorem dualTree_leaf {α : Type*} [LinearOrder α] (s : Finset α) (k : α) :
    (TwoWaySearchTree.leaf k).dualTree s = .leaf (OrderDual.toDual k) := rfl

@[simp]
theorem dualTree_eqNode {α : Type*} [LinearOrder α] (s : Finset α) (k : α)
    (l r : TwoWaySearchTree α) :
    (TwoWaySearchTree.eqNode k l r).dualTree s =
      .eqNode (OrderDual.toDual k) (l.dualTree {k}) (r.dualTree (s.erase k)) := rfl

/-- Evaluation of `dualTree` at `ltNode k l r` when `{q ∈ s | q < k}` is nonempty. -/
theorem dualTree_ltNode_of_nonempty {α : Type*} [LinearOrder α] {s : Finset α} {k : α}
    (l r : TwoWaySearchTree α) (h : (s.filter (· < k)).Nonempty) :
    (TwoWaySearchTree.ltNode k l r).dualTree s =
      .ltNode (OrderDual.toDual ((s.filter (· < k)).max' h))
        (r.dualTree (s.filter (k ≤ ·))) (l.dualTree (s.filter (· < k))) := by
  dsimp only [dualTree]
  split_ifs
  rfl

private theorem max'_lt_iff_le {α : Type*} [LinearOrder α] {s : Finset α} {k : α}
    (h : (s.filter (· < k)).Nonempty) {q : α} (hq : q ∈ s) :
    (s.filter (· < k)).max' h < q ↔ k ≤ q := by
  have hm_lt : (s.filter (· < k)).max' h < k :=
    (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
  constructor
  · intro hlt
    by_contra hnk
    have hq_lt : q < k := lt_of_not_ge hnk
    have hle : q ≤ (s.filter (· < k)).max' h :=
      Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hq, hq_lt⟩)
    exact not_lt_of_ge hle hlt
  · intro hkq
    exact lt_of_lt_of_le hm_lt hkq

/-- Order-dual reflection preserves query search outcomes on every key `q ∈ s`. -/
theorem dualTree_search {α : Type*} [LinearOrder α] {T : TwoWaySearchTree α} {s : Finset α}
    (hT : T.IsSearchTreeOn s) {q : α} (hq : q ∈ s) :
    (T.dualTree s).search (OrderDual.toDual q) = OrderDual.toDual q := by
  induction T generalizing s with
  | leaf k =>
      have hk : k = q := by simpa using hT q hq
      simp [hk]
  | eqNode k l r ihl ihr =>
      rw [dualTree_eqNode]
      rw [isSearchTreeOn_eqNode_iff] at hT
      by_cases hqk : q = k
      · subst hqk
        have hl : l.IsSearchTreeOn {q} := by simpa [hq] using hT.1
        simpa using ihl hl (Finset.mem_singleton_self q)
      · have hne : OrderDual.toDual q ≠ OrderDual.toDual k :=
          fun h ↦ hqk (OrderDual.toDual.injective h)
        rw [search_eqNode, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        exact ihr hT.2 (Finset.mem_erase.mpr ⟨hqk, hq⟩)
  | ltNode k l r ihl ihr =>
      rw [isSearchTreeOn_ltNode_iff] at hT
      by_cases hne : (s.filter (· < k)).Nonempty
      · rw [dualTree_ltNode_of_nonempty l r hne]
        have hlt_iff : OrderDual.toDual q < OrderDual.toDual ((s.filter (· < k)).max' hne) ↔
            k ≤ q := by
          simpa [OrderDual.toDual_lt_toDual] using max'_lt_iff_le hne hq
        simp only [search_ltNode, hlt_iff]
        split_ifs with hkq
        · exact ihr hT.2 (Finset.mem_filter.mpr ⟨hq, hkq⟩)
        · exact ihl hT.1 (Finset.mem_filter.mpr ⟨hq, lt_of_not_ge hkq⟩)
      · dsimp only [dualTree]
        split_ifs
        have hnot_lt : ¬ q < k := fun hlt ↦ hne ⟨q, Finset.mem_filter.mpr ⟨hq, hlt⟩⟩
        exact ihr hT.2 (Finset.mem_filter.mpr ⟨hq, le_of_not_gt hnot_lt⟩)

/-- Order-dual reflection maps any valid search tree on `s` to a valid search tree on the dual
key set `s.map OrderDual.toDual`. -/
theorem dualTree_isSearchTreeOn {α : Type*} [LinearOrder α] {T : TwoWaySearchTree α}
    {s : Finset α} (hT : T.IsSearchTreeOn s) :
    (T.dualTree s).IsSearchTreeOn (s.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩) := by
  intro _ hmem
  rw [Finset.mem_map] at hmem
  rcases hmem with ⟨q, hq, rfl⟩
  exact dualTree_search hT hq

/-- Order-dual reflection does not increase query depth for any key `q ∈ s`. -/
theorem dualTree_depthOf_le {α : Type*} [LinearOrder α] (T : TwoWaySearchTree α)
    (s : Finset α) {q : α} (hq : q ∈ s) :
    (T.dualTree s).depthOf (OrderDual.toDual q) ≤ T.depthOf q := by
  induction T generalizing s with
  | leaf _ => simp
  | eqNode k l r ihl ihr =>
      rw [dualTree_eqNode, depthOf_eqNode, depthOf_eqNode]
      by_cases hqk : q = k
      · subst hqk
        simp only [↓reduceIte, add_le_add_iff_left]
        exact ihl {q} (Finset.mem_singleton_self q)
      · have hne : OrderDual.toDual q ≠ OrderDual.toDual k :=
          fun h ↦ hqk (OrderDual.toDual.injective h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqk),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_le_add_iff_left]
        exact ihr (s.erase k) (Finset.mem_erase.mpr ⟨hqk, hq⟩)
  | ltNode k l r ihl ihr =>
      by_cases hne : (s.filter (· < k)).Nonempty
      · rw [dualTree_ltNode_of_nonempty l r hne]
        have hlt_iff : OrderDual.toDual q < OrderDual.toDual ((s.filter (· < k)).max' hne) ↔
            k ≤ q := by
          simpa [OrderDual.toDual_lt_toDual] using max'_lt_iff_le hne hq
        simp only [depthOf_ltNode, hlt_iff]
        rcases lt_or_ge q k with hqk | hkq
        · have hnk : ¬ k ≤ q := not_le_of_gt hqk
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnk),
            ite_eq_left_iff.mpr (fun h ↦ absurd hqk h), add_le_add_iff_left]
          exact ihl (s.filter (· < k)) (Finset.mem_filter.mpr ⟨hq, hqk⟩)
        · have hnl : ¬ q < k := not_lt_of_ge hkq
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkq h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnl), add_le_add_iff_left]
          exact ihr (s.filter (k ≤ ·)) (Finset.mem_filter.mpr ⟨hq, hkq⟩)
      · dsimp only [dualTree]
        split_ifs
        rw [depthOf_ltNode]
        have hnl : ¬ q < k := fun hlt ↦ hne ⟨q, Finset.mem_filter.mpr ⟨hq, hlt⟩⟩
        have hkq : k ≤ q := le_of_not_gt hnl
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnl)]
        exact le_trans (ihr (s.filter (k ≤ ·)) (Finset.mem_filter.mpr ⟨hq, hkq⟩))
          (Nat.le_add_left _ 1)

/-- Order-dual reflection does not increase weighted search cost on nonnegative weights. -/
theorem dualTree_cost_le {α : Type*} [LinearOrder α] (T : TwoWaySearchTree α)
    {w : α → ℝ} {s : Finset α} (hw : ∀ q ∈ s, 0 ≤ w q) :
    (T.dualTree s).cost (fun x ↦ w (OrderDual.ofDual x))
        (s.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩) ≤
      T.cost w s := by
  simp only [cost_def, Finset.sum_map, Function.Embedding.coeFn_mk]
  refine Finset.sum_le_sum (fun q hq ↦ ?_)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (T.dualTree_depthOf_le s hq)) (hw q hq)

end Symmetry

end TwoWaySearchTree

end PaperLib
