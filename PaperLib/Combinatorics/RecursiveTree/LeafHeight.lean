module

public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import Mathlib.Data.List.Perm.Basic

/-!
# Leaf Counts, Height, Root-to-Leaf Paths, and LIFO Traversal of Ordered Trees

This module extends `OrderedTree α` with leaf and internal-vertex counts (`OrderedTree.numLeaves`,
`OrderedTree.numNonleaves`), edge-length height (`OrderedTree.height`), leaf and internal-vertex
label lists (`OrderedTree.leafLabels`, `OrderedTree.nonleafLabels`), root-to-leaf label paths
(`OrderedTree.leafPaths`), sharp upper bounds on internal vertices in terms of leaves and height
with extremal spider trees (`OrderedTree.chainTree`, `OrderedTree.spiderTree`), and a depth-first
LIFO stack traversal (`OrderedTree.lifoTraverse`) whose step count equals the total vertex count.

## Main declarations

- `OrderedTree.IsLeaf`, `OrderedTree.isLeaf_def`, `OrderedTree.isLeaf_node`,
  `OrderedTree.instDecidablePredIsLeaf`, `OrderedTree.isLeaf_iff_nodeCount_eq_one`: leaf predicate.
- `OrderedTree.numLeaves`, `OrderedTree.numNonleaves`, `OrderedTree.one_le_numLeaves`,
  `OrderedTree.numLeaves_pos`, `OrderedTree.numLeaves_le_nodeCount`,
  `OrderedTree.nodeCount_eq_numLeaves_add_numNonleaves`,
  `OrderedTree.numNonleaves_eq_zero_iff_isLeaf`, `OrderedTree.height`, `OrderedTree.heightList`,
  `OrderedTree.height_eq_zero_iff_isLeaf`, `OrderedTree.height_child_lt_of_mem`,
  `OrderedTree.height_le_numNonleaves`: counts and edge-length height.
- `OrderedTree.leafLabels`, `OrderedTree.length_leafLabels`, `OrderedTree.leafLabels_ne_nil`,
  `OrderedTree.mem_leafLabels_imp_mem_preOrderLabels`, `OrderedTree.nonleafLabels`,
  `OrderedTree.length_nonleafLabels`,
  `OrderedTree.preOrderLabels_perm_leafLabels_append_nonleafLabels`, `OrderedTree.leafPaths`,
  `OrderedTree.length_leafPaths`, `OrderedTree.mem_leafPaths_length_sub_one_le_height`,
  `OrderedTree.exists_mem_leafPaths_length_eq_height_add_one`: label partitions and paths.
- `OrderedTree.numNonleaves_le_numLeaves_mul_height`,
  `OrderedTree.numNonleaves_le_numLeaves_mul_height_sub_one_add_one`, `OrderedTree.chainTree`,
  `OrderedTree.spiderTree`, `OrderedTree.numLeaves_spiderTree`, `OrderedTree.height_spiderTree`,
  `OrderedTree.numNonleaves_spiderTree`: sharp internal-vertex bounds and extremal spider trees.
- `OrderedTree.lifoTraverse`, `OrderedTree.lifoTraverse_fst`, `OrderedTree.lifoTraverse_snd`,
  `OrderedTree.lifoTraverse_singleton`, `OrderedTree.lifoTraverse_singleton_snd_eq`,
  `OrderedTree.lifoTraverse_singleton_snd_le_add_one`, `OrderedTree.lifoTraverse_singleton_snd_le`:
  depth-first LIFO stack traversal and leaf-height step bounds.
- `OrderedTree.exists_isLeaf`, `OrderedTree.exists_not_isLeaf`,
  `OrderedTree.spiderTree_four_four_spec`, `OrderedTree.exists_numNonleaves_eq_bound`,
  `OrderedTree.exists_numNonleaves_lt_bound`: non-vacuity and sharpness/separation witnesses.

## References

* Mario DeFranco, *On the Jacobian Conjecture and ideal membership for degree $d$-linear maps*,
  arXiv:2111.03771 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace OrderedTree

/-! ### 1. Leaves, Internal Vertices, and Edge-Length Height -/

section LeafHeight

variable {α : Type*}

/-- Predicate asserting that a rooted ordered tree is a leaf (has no children). -/
def IsLeaf (t : OrderedTree α) : Prop := t.children = []

/-- Definitional characterization of `OrderedTree.IsLeaf`. -/
theorem isLeaf_def (t : OrderedTree α) : t.IsLeaf ↔ t.children = [] := Iff.rfl

/-- A node `node l cs` is a leaf iff its child list `cs` is empty. -/
@[simp, grind =]
theorem isLeaf_node (l : α) (cs : List (OrderedTree α)) : (node l cs).IsLeaf ↔ cs = [] := Iff.rfl

/-- Decidability of `OrderedTree.IsLeaf` for any label type `α`. -/
instance instDecidablePredIsLeaf : DecidablePred (IsLeaf (α := α))
  | .node _ [] => isTrue rfl
  | .node _ (c :: cs) => isFalse (List.cons_ne_nil c cs)

/-- An ordered tree is a leaf iff its total vertex count equals `1`. -/
theorem isLeaf_iff_nodeCount_eq_one (t : OrderedTree α) : t.IsLeaf ↔ t.nodeCount = 1 :=
  (nodeCount_eq_one_iff t).symm

mutual
  /-- Number of leaves (vertices with no children) in a rooted ordered tree. -/
  def numLeaves : OrderedTree α → ℕ
    | .node _ [] => 1
    | .node _ (c :: cs) => numLeaves c + numLeavesList cs

  /-- Sum of leaf counts across a list of child subtrees. -/
  def numLeavesList : List (OrderedTree α) → ℕ
    | [] => 0
    | c :: cs => numLeaves c + numLeavesList cs
end

private theorem numLeavesList_eq_sum :
    ∀ cs : List (OrderedTree α), numLeavesList cs = (cs.map numLeaves).sum
  | [] => rfl
  | c :: cs => by simp only [numLeavesList, List.map_cons, List.sum_cons, numLeavesList_eq_sum cs]

/-- A single-vertex leaf tree `node l []` has leaf count `1`. -/
@[simp, grind =]
theorem numLeaves_leaf (l : α) : (node l []).numLeaves = 1 := rfl

/-- For a node with a nonempty child list `cs`, `numLeaves` is the sum of child leaf counts. -/
theorem numLeaves_node_of_ne_nil (l : α) :
    ∀ {cs : List (OrderedTree α)}, cs ≠ [] → (node l cs).numLeaves = (cs.map numLeaves).sum
  | [], hcs => absurd rfl hcs
  | _ :: _, _ => by simp only [numLeaves, numLeavesList_eq_sum, List.map_cons, List.sum_cons]

/-- Every ordered tree has at least one leaf. -/
theorem one_le_numLeaves (t : OrderedTree α) : 1 ≤ t.numLeaves := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      have hc := ih c List.mem_cons_self
      rw [numLeaves_node_of_ne_nil l (List.cons_ne_nil _ _), List.map_cons, List.sum_cons]
      omega

/-- Every ordered tree has strictly positive leaf count. -/
theorem numLeaves_pos (t : OrderedTree α) : 0 < t.numLeaves := t.one_le_numLeaves

mutual
  /-- Number of internal (non-leaf) vertices in a rooted ordered tree. -/
  def numNonleaves : OrderedTree α → ℕ
    | .node _ [] => 0
    | .node _ (c :: cs) => 1 + (numNonleaves c + numNonleavesList cs)

  /-- Sum of internal-vertex counts across a list of child subtrees. -/
  def numNonleavesList : List (OrderedTree α) → ℕ
    | [] => 0
    | c :: cs => numNonleaves c + numNonleavesList cs
end

private theorem numNonleavesList_eq_sum :
    ∀ cs : List (OrderedTree α), numNonleavesList cs = (cs.map numNonleaves).sum
  | [] => rfl
  | c :: cs => by
    simp only [numNonleavesList, List.map_cons, List.sum_cons, numNonleavesList_eq_sum cs]

/-- A single-vertex leaf tree `node l []` has `0` internal vertices. -/
@[simp, grind =]
theorem numNonleaves_leaf (l : α) : (node l []).numNonleaves = 0 := rfl

/-- For a node with a nonempty child list `cs`, `numNonleaves` equals `1` plus the sum of child
internal-vertex counts. -/
theorem numNonleaves_node_of_ne_nil (l : α) :
    ∀ {cs : List (OrderedTree α)}, cs ≠ [] →
      (node l cs).numNonleaves = 1 + (cs.map numNonleaves).sum
  | [], hcs => absurd rfl hcs
  | _ :: _, _ => by simp only [numNonleaves, numNonleavesList_eq_sum, List.map_cons, List.sum_cons]

private theorem sum_map_add {β : Type*} (f g : β → ℕ) :
    ∀ l : List β, (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.sum_cons, sum_map_add f g xs]; omega

/-- Vertex partition identity: `t.nodeCount = t.numLeaves + t.numNonleaves`. -/
theorem nodeCount_eq_numLeaves_add_numNonleaves (t : OrderedTree α) :
    t.nodeCount = t.numLeaves + t.numNonleaves := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      have hmap : ((c :: cs).map nodeCount) =
          (c :: cs).map fun d ↦ d.numLeaves + d.numNonleaves :=
        List.map_congr_left fun d hd ↦ ih d hd
      rw [nodeCount_node, numLeaves_node_of_ne_nil l (List.cons_ne_nil _ _),
        numNonleaves_node_of_ne_nil l (List.cons_ne_nil _ _), hmap, sum_map_add]
      omega

/-- The number of leaves of an ordered tree never exceeds its total vertex count. -/
theorem numLeaves_le_nodeCount (t : OrderedTree α) : t.numLeaves ≤ t.nodeCount := by
  rw [nodeCount_eq_numLeaves_add_numNonleaves]; exact Nat.le_add_right _ _

/-- An ordered tree has `0` internal vertices iff it is a leaf. -/
theorem numNonleaves_eq_zero_iff_isLeaf : ∀ t : OrderedTree α, t.numNonleaves = 0 ↔ t.IsLeaf
  | .node _ [] => by simp
  | .node l (c :: cs) => by rw [numNonleaves_node_of_ne_nil l (List.cons_ne_nil _ _)]; simp

mutual
  /-- Edge-length height of a rooted ordered tree: `0` for a leaf and `1 + max_{c ∈ cs} c.height`
  for a node with nonempty child list `cs`. -/
  def height : OrderedTree α → ℕ
    | .node _ [] => 0
    | .node _ (c :: cs) => 1 + max (height c) (heightList cs)

  /-- Maximum edge-length height over a list of trees, defaulting to `0` on the empty list. -/
  def heightList : List (OrderedTree α) → ℕ
    | [] => 0
    | c :: cs => max (height c) (heightList cs)
end

/-- A single-vertex leaf tree `node l []` has height `0`. -/
@[simp, grind =]
theorem height_leaf (l : α) : (node l []).height = 0 := rfl

/-- The maximum height of the empty list of trees is `0`. -/
@[simp, grind =]
theorem heightList_nil : heightList ([] : List (OrderedTree α)) = 0 := rfl

/-- The maximum height of `c :: cs` is `max c.height (heightList cs)`. -/
@[simp, grind =]
theorem heightList_cons (c : OrderedTree α) (cs : List (OrderedTree α)) :
    heightList (c :: cs) = max c.height (heightList cs) := rfl

/-- For a node with a nonempty child list `cs`, `height` equals `1 + heightList cs`. -/
theorem height_node_of_ne_nil (l : α) :
    ∀ {cs : List (OrderedTree α)}, cs ≠ [] → (node l cs).height = 1 + heightList cs
  | [], hcs => absurd rfl hcs
  | _ :: _, _ => rfl

/-- An ordered tree has height `0` iff it is a leaf. -/
theorem height_eq_zero_iff_isLeaf : ∀ t : OrderedTree α, t.height = 0 ↔ t.IsLeaf
  | .node _ [] => by simp
  | .node l (c :: cs) => by rw [height_node_of_ne_nil l (List.cons_ne_nil _ _)]; simp

/-- Every tree in a list `cs` has height at most `heightList cs`. -/
theorem height_le_heightList_of_mem {c : OrderedTree α} :
    ∀ {cs : List (OrderedTree α)}, c ∈ cs → c.height ≤ heightList cs
  | [], hc => nomatch hc
  | _ :: _, hc => by
    rw [heightList_cons]
    rcases List.mem_cons.mp hc with rfl | hds
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (height_le_heightList_of_mem hds) (Nat.le_max_right _ _)

/-- Every direct child subtree of `node l cs` has strictly smaller height than `node l cs`. -/
theorem height_child_lt_of_mem {l : α} {cs : List (OrderedTree α)} {c : OrderedTree α}
    (hc : c ∈ cs) : c.height < (node l cs).height := by
  have hle := height_le_heightList_of_mem hc
  rw [height_node_of_ne_nil l (List.ne_nil_of_mem hc)]; omega

private theorem exists_mem_height_eq_heightList :
    ∀ {cs : List (OrderedTree α)}, cs ≠ [] → ∃ c ∈ cs, c.height = heightList cs
  | [], hcs => absurd rfl hcs
  | [d], _ => ⟨d, List.mem_cons_self, by simp⟩
  | d :: e :: es, _ => by
    obtain ⟨m, hm, hmeq⟩ := exists_mem_height_eq_heightList (List.cons_ne_nil e es)
    rw [heightList_cons]
    by_cases h : heightList (e :: es) ≤ d.height
    · exact ⟨d, List.mem_cons_self, (Nat.max_eq_left h).symm⟩
    · exact ⟨m, List.mem_cons_of_mem d hm, by rw [hmeq, Nat.max_eq_right (by omega)]⟩

private theorem le_sum_of_mem {n : ℕ} : ∀ {l : List ℕ}, n ∈ l → n ≤ l.sum
  | [], h => nomatch h
  | _ :: _, h => by
    rcases List.mem_cons.mp h with rfl | hxs
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (le_sum_of_mem hxs) (Nat.le_add_left _ _)

/-- The edge-length height of an ordered tree never exceeds its number of internal vertices. -/
theorem height_le_numNonleaves (t : OrderedTree α) : t.height ≤ t.numNonleaves := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      obtain ⟨m, hm, hmeq⟩ := exists_mem_height_eq_heightList (List.cons_ne_nil c cs)
      have hm_le := ih m hm
      have hm_sum : m.numNonleaves ≤ ((c :: cs).map numNonleaves).sum :=
        le_sum_of_mem (List.mem_map.mpr ⟨m, hm, rfl⟩)
      rw [height_node_of_ne_nil l (List.cons_ne_nil _ _),
        numNonleaves_node_of_ne_nil l (List.cons_ne_nil _ _), ← hmeq]
      omega

end LeafHeight

/-! ### 2. Leaf Labels, Internal-Vertex Labels, and Root-to-Leaf Paths -/

section LabelsAndPaths

variable {α : Type*}

mutual
  /-- Left-to-right list of labels of all leaves in a rooted ordered tree. -/
  def leafLabels : OrderedTree α → List α
    | .node l [] => [l]
    | .node _ (c :: cs) => leafLabels c ++ leafLabelsList cs

  /-- Concatenated left-to-right leaf label lists across a list of child subtrees. -/
  def leafLabelsList : List (OrderedTree α) → List α
    | [] => []
    | c :: cs => leafLabels c ++ leafLabelsList cs
end

private theorem leafLabelsList_eq_flatten :
    ∀ cs : List (OrderedTree α), leafLabelsList cs = (cs.map leafLabels).flatten
  | [] => rfl
  | c :: cs => by
    simp only [leafLabelsList, List.map_cons, List.flatten_cons, leafLabelsList_eq_flatten cs]

/-- The leaf label list of a single-vertex leaf tree `node l []` is `[l]`. -/
@[simp, grind =]
theorem leafLabels_leaf (l : α) : (node l []).leafLabels = [l] := rfl

/-- For a node with a nonempty child list `cs`, `leafLabels` is the left-to-right concatenation of
the children's leaf label lists. -/
theorem leafLabels_node_of_ne_nil (l : α) :
    ∀ {cs : List (OrderedTree α)}, cs ≠ [] → (node l cs).leafLabels = (cs.map leafLabels).flatten
  | [], hcs => absurd rfl hcs
  | _ :: _, _ => by simp only [leafLabels, leafLabelsList_eq_flatten, List.map_cons,
      List.flatten_cons]

private theorem length_flatten_map {β γ : Type*} (f : β → List γ) :
    ∀ l : List β, (l.map f).flatten.length = (l.map fun x ↦ (f x).length).sum
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons,
      length_flatten_map f xs]

/-- The length of `t.leafLabels` equals the leaf count `t.numLeaves`. -/
@[simp, grind =]
theorem length_leafLabels (t : OrderedTree α) : t.leafLabels.length = t.numLeaves := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      rw [leafLabels_node_of_ne_nil l (List.cons_ne_nil _ _),
        numLeaves_node_of_ne_nil l (List.cons_ne_nil _ _), length_flatten_map]
      exact congrArg List.sum (List.map_congr_left fun d hd ↦ ih d hd)

/-- Every ordered tree has a nonempty list of leaf labels. -/
theorem leafLabels_ne_nil (t : OrderedTree α) : t.leafLabels ≠ [] := by
  intro h; have hlen := t.length_leafLabels; have hpos := t.numLeaves_pos
  rw [h, List.length_nil] at hlen; omega

mutual
  /-- Depth-first pre-order list of labels of all internal (non-leaf) vertices in a rooted ordered
  tree. -/
  def nonleafLabels : OrderedTree α → List α
    | .node _ [] => []
    | .node l (c :: cs) => l :: (nonleafLabels c ++ nonleafLabelsList cs)

  /-- Concatenated pre-order internal-vertex label lists across a list of child subtrees. -/
  def nonleafLabelsList : List (OrderedTree α) → List α
    | [] => []
    | c :: cs => nonleafLabels c ++ nonleafLabelsList cs
end

private theorem nonleafLabelsList_eq_flatten :
    ∀ cs : List (OrderedTree α), nonleafLabelsList cs = (cs.map nonleafLabels).flatten
  | [] => rfl
  | c :: cs => by
    simp only [nonleafLabelsList, List.map_cons, List.flatten_cons, nonleafLabelsList_eq_flatten cs]

/-- A single-vertex leaf tree `node l []` has empty internal-vertex label list. -/
@[simp, grind =]
theorem nonleafLabels_leaf (l : α) : (node l []).nonleafLabels = [] := rfl

/-- For a node with a nonempty child list `cs`, `nonleafLabels` prepends `l` to the concatenated
internal-vertex label lists of the children. -/
theorem nonleafLabels_node_of_ne_nil (l : α) :
    ∀ {cs : List (OrderedTree α)}, cs ≠ [] →
      (node l cs).nonleafLabels = l :: (cs.map nonleafLabels).flatten
  | [], hcs => absurd rfl hcs
  | _ :: _, _ => by
    simp only [nonleafLabels, nonleafLabelsList_eq_flatten, List.map_cons, List.flatten_cons]

/-- The length of `t.nonleafLabels` equals the internal-vertex count `t.numNonleaves`. -/
@[simp, grind =]
theorem length_nonleafLabels (t : OrderedTree α) : t.nonleafLabels.length = t.numNonleaves := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      rw [nonleafLabels_node_of_ne_nil l (List.cons_ne_nil _ _),
        numNonleaves_node_of_ne_nil l (List.cons_ne_nil _ _), List.length_cons, length_flatten_map,
        Nat.add_comm]
      exact congrArg (1 + List.sum ·) (List.map_congr_left fun d hd ↦ ih d hd)

private theorem flatten_preOrderLabels_perm_leaf_append_nonleaf (cs : List (OrderedTree α))
    (ih : ∀ c ∈ cs, c.preOrderLabels.Perm (c.leafLabels ++ c.nonleafLabels)) :
    (cs.map preOrderLabels).flatten.Perm
      ((cs.map leafLabels).flatten ++ (cs.map nonleafLabels).flatten) := by
  induction cs with
  | nil => simp
  | cons c cs ihcs =>
    simp only [List.map_cons, List.flatten_cons]
    refine ((ih c List.mem_cons_self).append
      (ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd))).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left c.leafLabels ?_
    simpa [List.append_assoc] using
      (List.perm_append_comm (l₁ := c.nonleafLabels)
        (l₂ := (cs.map leafLabels).flatten)).append_right (cs.map nonleafLabels).flatten

/-- The pre-order label list of an ordered tree is a permutation of
`t.leafLabels ++ t.nonleafLabels`. -/
theorem preOrderLabels_perm_leafLabels_append_nonleafLabels (t : OrderedTree α) :
    t.preOrderLabels.Perm (t.leafLabels ++ t.nonleafLabels) := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => rw [preOrderLabels_leaf, leafLabels_leaf, nonleafLabels_leaf, List.append_nil]
    | cons c cs =>
      rw [preOrderLabels_node, leafLabels_node_of_ne_nil l (List.cons_ne_nil _ _),
        nonleafLabels_node_of_ne_nil l (List.cons_ne_nil _ _)]
      exact ((flatten_preOrderLabels_perm_leaf_append_nonleaf (c :: cs) ih).cons l).trans
        List.perm_middle.symm

/-- Every leaf label of an ordered tree occurs in its pre-order traversal `t.preOrderLabels`. -/
theorem mem_leafLabels_imp_mem_preOrderLabels {t : OrderedTree α} {x : α}
    (hx : x ∈ t.leafLabels) : x ∈ t.preOrderLabels :=
  t.preOrderLabels_perm_leafLabels_append_nonleafLabels.mem_iff.mpr (List.mem_append_left _ hx)

mutual
  /-- Left-to-right list of root-to-leaf label paths in a rooted ordered tree. -/
  def leafPaths : OrderedTree α → List (List α)
    | .node l [] => [[l]]
    | .node l (c :: cs) => (leafPaths c ++ leafPathsList cs).map (l :: ·)

  /-- Concatenated root-to-leaf label path lists across a list of child subtrees. -/
  def leafPathsList : List (OrderedTree α) → List (List α)
    | [] => []
    | c :: cs => leafPaths c ++ leafPathsList cs
end

private theorem leafPathsList_eq_flatten :
    ∀ cs : List (OrderedTree α), leafPathsList cs = (cs.map leafPaths).flatten
  | [] => rfl
  | c :: cs => by
    simp only [leafPathsList, List.map_cons, List.flatten_cons, leafPathsList_eq_flatten cs]

/-- The sole root-to-leaf path of a single-vertex leaf tree `node l []` is `[l]`. -/
@[simp, grind =]
theorem leafPaths_leaf (l : α) : (node l []).leafPaths = [[l]] := rfl

/-- For a node with a nonempty child list `cs`, `leafPaths` prepends `l` to every root-to-leaf
path in the children. -/
theorem leafPaths_node_of_ne_nil (l : α) :
    ∀ {cs : List (OrderedTree α)}, cs ≠ [] →
      (node l cs).leafPaths = (cs.map leafPaths).flatten.map (l :: ·)
  | [], hcs => absurd rfl hcs
  | _ :: _, _ => by
    simp only [leafPaths, leafPathsList_eq_flatten, List.map_cons, List.flatten_cons]

/-- The number of root-to-leaf paths equals the leaf count `t.numLeaves`. -/
@[simp, grind =]
theorem length_leafPaths (t : OrderedTree α) : t.leafPaths.length = t.numLeaves := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      rw [leafPaths_node_of_ne_nil l (List.cons_ne_nil _ _),
        numLeaves_node_of_ne_nil l (List.cons_ne_nil _ _), List.length_map, length_flatten_map]
      exact congrArg List.sum (List.map_congr_left fun d hd ↦ ih d hd)

/-- Every root-to-leaf path in `t.leafPaths` has edge length `p.length - 1` at most `t.height`. -/
theorem mem_leafPaths_length_sub_one_le_height (t : OrderedTree α) :
    ∀ p ∈ t.leafPaths, p.length - 1 ≤ t.height := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil =>
      intro p hp; simp only [leafPaths_leaf, List.mem_singleton] at hp; subst hp; simp
    | cons c cs =>
      intro p hp
      rw [leafPaths_node_of_ne_nil l (List.cons_ne_nil _ _), List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩
      rcases List.mem_flatten.mp hq with ⟨ps, hps, hqps⟩
      rcases List.mem_map.mp hps with ⟨d, hd, rfl⟩
      have hq_le := ih d hd q hqps
      have hd_le := height_le_heightList_of_mem hd
      rw [height_node_of_ne_nil l (List.cons_ne_nil _ _), List.length_cons]
      omega

/-- Every ordered tree contains a root-to-leaf path of vertex length `t.height + 1`. -/
theorem exists_mem_leafPaths_length_eq_height_add_one (t : OrderedTree α) :
    ∃ p ∈ t.leafPaths, p.length = t.height + 1 := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => exact ⟨[l], by simp, by simp⟩
    | cons c cs =>
      obtain ⟨m, hm, hmeq⟩ := exists_mem_height_eq_heightList (List.cons_ne_nil c cs)
      obtain ⟨q, hqm, hqlen⟩ := ih m hm
      refine ⟨l :: q, ?_, ?_⟩
      · rw [leafPaths_node_of_ne_nil l (List.cons_ne_nil _ _), List.mem_map]
        exact ⟨q, List.mem_flatten.mpr ⟨m.leafPaths, List.mem_map.mpr ⟨m, hm, rfl⟩, hqm⟩, rfl⟩
      · rw [height_node_of_ne_nil l (List.cons_ne_nil _ _), ← hmeq, List.length_cons, hqlen]
        omega

end LabelsAndPaths

/-! ### 3. Sharp Internal-Vertex Bounds and Extremal Spider Trees -/

section NonleafBounds

variable {α : Type*}

private theorem sum_map_mul_right {β : Type*} (f : β → ℕ) (k : ℕ) :
    ∀ l : List β, (l.map fun x ↦ f x * k).sum = (l.map f).sum * k
  | [] => by simp
  | x :: xs => by simp only [List.map_cons, List.sum_cons, sum_map_mul_right f k xs, Nat.add_mul]

private theorem sum_map_le_sum_map {β : Type*} {f g : β → ℕ} :
    ∀ l : List β, (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (sum_map_le_sum_map xs fun y hy ↦ h y (List.mem_cons_of_mem x hy))

private theorem sum_numNonleaves_le_mul_heightList (cs : List (OrderedTree α))
    (ih : ∀ d ∈ cs, d.numNonleaves ≤ d.numLeaves * d.height) :
    (cs.map numNonleaves).sum ≤ (cs.map numLeaves).sum * heightList cs := by
  rw [← sum_map_mul_right]
  exact sum_map_le_sum_map cs fun d hd ↦
    Nat.le_trans (ih d hd) (Nat.mul_le_mul_left d.numLeaves (height_le_heightList_of_mem hd))

/-- Coarse leaf-height upper bound: `t.numNonleaves ≤ t.numLeaves * t.height`. -/
theorem numNonleaves_le_numLeaves_mul_height (t : OrderedTree α) :
    t.numNonleaves ≤ t.numLeaves * t.height := by
  induction t with
  | node l cs ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      rw [numNonleaves_node_of_ne_nil l (List.cons_ne_nil _ _),
        numLeaves_node_of_ne_nil l (List.cons_ne_nil _ _),
        height_node_of_ne_nil l (List.cons_ne_nil _ _), Nat.mul_add, Nat.mul_one]
      have hsum := sum_numNonleaves_le_mul_heightList (c :: cs) ih
      have h1 : 1 ≤ ((c :: cs).map numLeaves).sum := by
        have hc := c.one_le_numLeaves; simp only [List.map_cons, List.sum_cons]; omega
      omega

/-- Sharp unconditional internal-vertex bound: for every rooted ordered tree `t`,
`t.numNonleaves ≤ t.numLeaves * (t.height - 1) + 1`. -/
theorem numNonleaves_le_numLeaves_mul_height_sub_one_add_one :
    ∀ t : OrderedTree α, t.numNonleaves ≤ t.numLeaves * (t.height - 1) + 1
  | .node _ [] => by simp
  | .node l (c :: cs) => by
    rw [numNonleaves_node_of_ne_nil l (List.cons_ne_nil _ _),
      numLeaves_node_of_ne_nil l (List.cons_ne_nil _ _),
      height_node_of_ne_nil l (List.cons_ne_nil _ _), Nat.add_sub_cancel_left]
    have hsum := sum_numNonleaves_le_mul_heightList (c :: cs)
      fun d _ ↦ d.numNonleaves_le_numLeaves_mul_height
    omega

/-- Unary chain tree of edge-length height `n` with all vertices labelled `a`. -/
def chainTree (a : α) : ℕ → OrderedTree α
  | 0 => node a []
  | n + 1 => node a [chainTree a n]

/-- A chain tree of height `0` is a single leaf `node a []`. -/
@[simp, grind =]
theorem chainTree_zero (a : α) : chainTree a 0 = node a [] := rfl

/-- A chain tree of height `n + 1` has a single child `chainTree a n`. -/
@[simp, grind =]
theorem chainTree_succ (a : α) (n : ℕ) : chainTree a (n + 1) = node a [chainTree a n] := rfl

/-- Every unary chain tree has exactly `1` leaf. -/
@[simp, grind =]
theorem numLeaves_chainTree (a : α) : ∀ n : ℕ, (chainTree a n).numLeaves = 1
  | 0 => rfl
  | n + 1 => by
    rw [chainTree_succ, numLeaves_node_of_ne_nil a (List.cons_ne_nil _ _)]
    simp [numLeaves_chainTree a n]

/-- A unary chain tree of height `n` has exactly `n` internal vertices. -/
@[simp, grind =]
theorem numNonleaves_chainTree (a : α) : ∀ n : ℕ, (chainTree a n).numNonleaves = n
  | 0 => rfl
  | n + 1 => by
    rw [chainTree_succ, numNonleaves_node_of_ne_nil a (List.cons_ne_nil _ _)]
    simp [numNonleaves_chainTree a n, Nat.add_comm]

/-- A unary chain tree `chainTree a n` has edge-length height `n`. -/
@[simp, grind =]
theorem height_chainTree (a : α) : ∀ n : ℕ, (chainTree a n).height = n
  | 0 => rfl
  | n + 1 => by
    rw [chainTree_succ, height_node_of_ne_nil a (List.cons_ne_nil _ _)]
    simp [height_chainTree a n, Nat.add_comm]

/-- Extremal spider tree with `r` legs of height `h - 1` attached to a common root (or a single leaf
when `h = 0`). -/
def spiderTree (a : α) (r h : ℕ) : OrderedTree α :=
  if h = 0 then node a [] else node a (List.replicate r (chainTree a (h - 1)))

/-- Definitional characterization of `OrderedTree.spiderTree`. -/
theorem spiderTree_def (a : α) (r h : ℕ) :
    spiderTree a r h =
      if h = 0 then node a [] else node a (List.replicate r (chainTree a (h - 1))) := rfl

/-- A height-`0` spider tree is a single leaf `node a []`. -/
@[simp, grind =]
theorem spiderTree_zero (a : α) (r : ℕ) : spiderTree a r 0 = node a [] := rfl

/-- For `1 ≤ h`, `spiderTree a r h` has `r` copies of `chainTree a (h - 1)` as direct children. -/
theorem spiderTree_of_pos (a : α) (r : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    spiderTree a r h = node a (List.replicate r (chainTree a (h - 1))) := by
  rw [spiderTree_def]; split_ifs <;> first | rfl | omega

private theorem replicate_ne_nil {β : Type*} {r : ℕ} (hr : 1 ≤ r) (x : β) :
    List.replicate r x ≠ [] := by cases r with | zero => omega | succ _ => simp

private theorem sum_replicate_nat : ∀ r k : ℕ, (List.replicate r k).sum = r * k
  | 0, _ => by simp
  | r + 1, k => by
    simp only [List.replicate_succ, List.sum_cons, sum_replicate_nat r k, Nat.succ_mul]; omega

private theorem heightList_replicate (t : OrderedTree α) :
    ∀ {r : ℕ}, 1 ≤ r → heightList (List.replicate r t) = t.height
  | 0, hr => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    rw [List.replicate_succ, heightList_cons, heightList_replicate t (by omega), Nat.max_self]

/-- For `1 ≤ r` and `1 ≤ h`, `spiderTree a r h` has exactly `r` leaves. -/
theorem numLeaves_spiderTree (a : α) {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) :
    (spiderTree a r h).numLeaves = r := by
  rw [spiderTree_of_pos a r hh, numLeaves_node_of_ne_nil a (replicate_ne_nil hr _),
    List.map_replicate, numLeaves_chainTree, sum_replicate_nat, Nat.mul_one]

/-- For `1 ≤ r` and `1 ≤ h`, `spiderTree a r h` has edge-length height `h`. -/
theorem height_spiderTree (a : α) {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) :
    (spiderTree a r h).height = h := by
  rw [spiderTree_of_pos a r hh, height_node_of_ne_nil a (replicate_ne_nil hr _),
    heightList_replicate _ hr, height_chainTree]; omega

/-- For `1 ≤ r` and `1 ≤ h`, `spiderTree a r h` has `r * (h - 1) + 1` internal vertices. -/
theorem numNonleaves_spiderTree (a : α) {r h : ℕ} (hr : 1 ≤ r) (hh : 1 ≤ h) :
    (spiderTree a r h).numNonleaves = r * (h - 1) + 1 := by
  rw [spiderTree_of_pos a r hh, numNonleaves_node_of_ne_nil a (replicate_ne_nil hr _),
    List.map_replicate, numNonleaves_chainTree, sum_replicate_nat, Nat.add_comm]

end NonleafBounds

/-! ### 4. Depth-First LIFO Stack Traversal -/

section LifoTraversal

variable {α : Type*}

/-- Depth-first LIFO stack traversal of a forest stack of ordered trees: popping a leaf `node l []`
emits `l` and increments the step counter; popping an internal node `node l (c :: cs)` pushes
`c :: cs` onto the top of the stack and increments the step counter. Returns `(leaves, steps)`. -/
def lifoTraverse : List (OrderedTree α) → List α × ℕ
  | [] => ([], 0)
  | .node l [] :: rest =>
    let res := lifoTraverse rest
    (l :: res.1, res.2 + 1)
  | .node _ (c :: cs) :: rest =>
    let res := lifoTraverse ((c :: cs) ++ rest)
    (res.1, res.2 + 1)
termination_by stack => (stack.map nodeCount).sum
decreasing_by
  · simp
  · simp only [List.map_cons, List.sum_cons, nodeCount_node, List.map_append, List.sum_append]
    omega

/-- Traversing an empty LIFO stack yields no leaves and `0` steps. -/
@[simp, grind =]
theorem lifoTraverse_nil : lifoTraverse ([] : List (OrderedTree α)) = ([], 0) := by
  rw [lifoTraverse]

/-- Popping a leaf `node l []` from the LIFO stack emits `l` and adds `1` step. -/
@[simp, grind =]
theorem lifoTraverse_cons_leaf (l : α) (rest : List (OrderedTree α)) :
    lifoTraverse (node l [] :: rest) =
      (l :: (lifoTraverse rest).1, (lifoTraverse rest).2 + 1) := by rw [lifoTraverse]

/-- Popping an internal node `node l (c :: cs)` pushes `c :: cs` onto the LIFO stack and adds `1`
step. -/
@[simp, grind =]
theorem lifoTraverse_cons_branch (l : α) (c : OrderedTree α) (cs rest : List (OrderedTree α)) :
    lifoTraverse (node l (c :: cs) :: rest) =
      ((lifoTraverse ((c :: cs) ++ rest)).1, (lifoTraverse ((c :: cs) ++ rest)).2 + 1) := by
  rw [lifoTraverse]

/-- The leaves emitted by `lifoTraverse stack` equal `(stack.map leafLabels).flatten`. -/
theorem lifoTraverse_fst (stack : List (OrderedTree α)) :
    (lifoTraverse stack).1 = (stack.map leafLabels).flatten := by
  induction stack using lifoTraverse.induct with
  | case1 => simp
  | case2 l rest ih =>
    rw [lifoTraverse_cons_leaf, List.map_cons, List.flatten_cons, leafLabels_leaf,
      List.singleton_append, ih]
  | case3 l c cs rest ih =>
    simp only [lifoTraverse_cons_branch, ih, List.map_append, List.flatten_append, List.map_cons,
      List.flatten_cons, leafLabels_node_of_ne_nil l (List.cons_ne_nil _ _)]

/-- The step count of `lifoTraverse stack` equals `(stack.map nodeCount).sum`. -/
theorem lifoTraverse_snd (stack : List (OrderedTree α)) :
    (lifoTraverse stack).2 = (stack.map nodeCount).sum := by
  induction stack using lifoTraverse.induct with
  | case1 => simp
  | case2 l rest ih =>
    rw [lifoTraverse_cons_leaf, ih, List.map_cons, List.sum_cons, nodeCount_leaf, Nat.add_comm]
  | case3 l c cs rest ih =>
    simp only [lifoTraverse_cons_branch, ih, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, nodeCount_node]; omega

/-- Running `lifoTraverse` on a singleton stack `[t]` produces `(t.leafLabels, t.nodeCount)`. -/
theorem lifoTraverse_singleton (t : OrderedTree α) :
    lifoTraverse [t] = (t.leafLabels, t.nodeCount) :=
  Prod.ext (by simpa using lifoTraverse_fst [t]) (by simpa using lifoTraverse_snd [t])

/-- The step count of `lifoTraverse [t]` equals `t.numLeaves + t.numNonleaves`. -/
theorem lifoTraverse_singleton_snd_eq (t : OrderedTree α) :
    (lifoTraverse [t]).2 = t.numLeaves + t.numNonleaves := by
  rw [lifoTraverse_singleton, nodeCount_eq_numLeaves_add_numNonleaves]

/-- Sharp step bound for LIFO traversal: `(lifoTraverse [t]).2 ≤ t.numLeaves * t.height + 1`. -/
theorem lifoTraverse_singleton_snd_le_add_one (t : OrderedTree α) :
    (lifoTraverse [t]).2 ≤ t.numLeaves * t.height + 1 := by
  rw [lifoTraverse_singleton_snd_eq]
  cases hh : t.height with
  | zero =>
    have hleaf := (height_eq_zero_iff_isLeaf t).mp hh
    have hnl := (numNonleaves_eq_zero_iff_isLeaf t).mpr hleaf
    have hnc := (isLeaf_iff_nodeCount_eq_one t).mp hleaf
    have hpart := t.nodeCount_eq_numLeaves_add_numNonleaves; omega
  | succ k =>
    have hbound := t.numNonleaves_le_numLeaves_mul_height_sub_one_add_one
    rw [hh, Nat.add_sub_cancel] at hbound
    have hmul : t.numLeaves * (k + 1) = t.numLeaves * k + t.numLeaves := Nat.mul_succ _ _; omega

/-- Leaf-height step bound for LIFO traversal:
`(lifoTraverse [t]).2 ≤ t.numLeaves * (t.height + 1)`. -/
theorem lifoTraverse_singleton_snd_le (t : OrderedTree α) :
    (lifoTraverse [t]).2 ≤ t.numLeaves * (t.height + 1) := by
  have h1 := t.lifoTraverse_singleton_snd_le_add_one
  have h2 := t.one_le_numLeaves
  rw [Nat.mul_succ]; omega

end LifoTraversal

/-! ### 5. Non-Vacuity, Sharpness, and Separation Witnesses -/

section Witnesses

/-- Positive witness on `[Nontrivial]` `OrderedTree ℕ`: `node 0 []` is a leaf. -/
theorem exists_isLeaf : ∃ t : OrderedTree ℕ, t.IsLeaf := ⟨node 0 [], rfl⟩

/-- Negative witness on `[Nontrivial]` `OrderedTree ℕ`: `node 0 [node 1 []]` is not a leaf. -/
theorem exists_not_isLeaf : ∃ t : OrderedTree ℕ, ¬ t.IsLeaf := ⟨node 0 [node 1 []], by simp⟩

/-- Concrete extremal spider tree on `OrderedTree ℕ`: `spiderTree 0 4 4` has `4` leaves, height
`4`, `13` internal vertices, and `17` total vertices. -/
theorem spiderTree_four_four_spec :
    (spiderTree (0 : ℕ) 4 4).numLeaves = 4 ∧ (spiderTree (0 : ℕ) 4 4).height = 4 ∧
      (spiderTree (0 : ℕ) 4 4).numNonleaves = 13 ∧ (spiderTree (0 : ℕ) 4 4).nodeCount = 17 := by
  have hl : (spiderTree (0 : ℕ) 4 4).numLeaves = 4 := numLeaves_spiderTree 0 (by omega) (by omega)
  have hh : (spiderTree (0 : ℕ) 4 4).height = 4 := height_spiderTree 0 (by omega) (by omega)
  have hnl : (spiderTree (0 : ℕ) 4 4).numNonleaves = 13 := by
    simpa using numNonleaves_spiderTree (0 : ℕ) (r := 4) (h := 4) (by omega) (by omega)
  exact ⟨hl, hh, hnl, by rw [nodeCount_eq_numLeaves_add_numNonleaves, hl, hnl]⟩

/-- Sharpness witness on `OrderedTree ℕ`: there exists a tree with more than one leaf and height
greater than `1` attaining exact equality `t.numNonleaves = t.numLeaves * (t.height - 1) + 1`. -/
theorem exists_numNonleaves_eq_bound :
    ∃ t : OrderedTree ℕ, 1 < t.numLeaves ∧ 1 < t.height ∧
      t.numNonleaves = t.numLeaves * (t.height - 1) + 1 := by
  obtain ⟨hl, hh, hnl, _⟩ := spiderTree_four_four_spec
  exact ⟨spiderTree 0 4 4, by omega, by omega, by rw [hl, hh, hnl]⟩

/-- Separation witness on `OrderedTree ℕ`: the non-extremal tree
`node 0 [node 1 [], node 2 [node 3 []]]` has `2` leaves, height `2`, and `2 < 3` internal vertices,
showing the inequality in `numNonleaves_le_numLeaves_mul_height_sub_one_add_one` can be strict. -/
theorem exists_numNonleaves_lt_bound :
    ∃ t : OrderedTree ℕ, t.numNonleaves < t.numLeaves * (t.height - 1) + 1 :=
  ⟨node 0 [node 1 [], node 2 [node 3 []]], by decide⟩

end Witnesses

end OrderedTree

end
