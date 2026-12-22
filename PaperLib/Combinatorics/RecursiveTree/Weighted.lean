module

public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Prod

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Weighted Ordered Trees, Multiplicative Vertex Products, and List-Indexed Finset Products

This module extends polymorphic rooted ordered trees `OrderedTree α` with:

1. **Subtree traversal (`OrderedTree.subtrees`)**: depth-first pre-order enumeration of all
   subtrees of an ordered tree, linking subtree membership, root-label projection to
   `OrderedTree.preOrderLabels`, and length `OrderedTree.nodeCount`.
2. **Additive vertex weights (`OrderedTree.weight`)**: the sum of a natural-number weight function
   `w : α → ℕ` over all vertices of a tree, with recursive node decomposition and subtree bounds.
3. **Arity-compatible strictly-weighted ordered trees (`OrderedTree.IsArityWeightedNode`,
   `OrderedTree.IsArityWeighted`)**: local and global predicates constraining each vertex's
   out-degree to `deg t.label`, positivity of subtree weight, and strict decrease of weight from
   every vertex to each direct child, together with computable decidability, recursive root
   characterization, the singleton-exclusion weight equivalence, and concrete positive and negative
   witnesses on `OrderedTree ℕ`.
4. **Multiplicative vertex-product index (`OrderedTree.prod`)**: the product of a commutative
   monoid weighting `g : α → M` over all vertices of an ordered tree, satisfying recursive node
   factorization and scalar-homogeneity `t.prod (fun a ↦ c * g a) = c ^ t.nodeCount * t.prod g`.
5. **List-indexed Cartesian products of finite sets (`Finset.piList`)**: finite sets of lists
   whose `i`-th entry belongs to `F (K[i])`, with exact membership characterizations (including
   fiberwise predicate-plus-projection form), product cardinality, and distributive expansion of
   sums of list products over a `CommSemiring`.

## Main declarations

- `OrderedTree.subtrees`, `OrderedTree.subtrees_node`, `OrderedTree.subtrees_leaf`,
  `OrderedTree.self_mem_subtrees`, `OrderedTree.mem_subtrees_node`,
  `OrderedTree.map_label_subtrees`, `OrderedTree.length_subtrees`: depth-first pre-order list of
  all subtrees of an ordered tree.
- `OrderedTree.weight`, `OrderedTree.weight_node`, `OrderedTree.weight_eq_sum_preOrderLabels`,
  `OrderedTree.weight_eq_sum_subtrees`, `OrderedTree.sum_map_weight_le_weight_node`: additive
  vertex-weight sum on `OrderedTree α`.
- `OrderedTree.IsArityWeightedNode`, `OrderedTree.isArityWeightedNode_iff`,
  `OrderedTree.instDecidableIsArityWeightedNode`, `OrderedTree.IsArityWeighted`,
  `OrderedTree.isArityWeighted_iff`, `OrderedTree.instDecidableIsArityWeighted`,
  `OrderedTree.isArityWeighted_node_iff`, `OrderedTree.IsArityWeighted.weight_pos`,
  `OrderedTree.IsArityWeighted.length_children_eq`,
  `OrderedTree.eq_singleton_of_mem_of_sum_le`,
  `OrderedTree.forall_lt_iff_ne_singleton_of_sum_le`,
  `OrderedTree.forall_weight_lt_node_iff_map_ne_singleton`,
  `OrderedTree.pos_and_forall_weight_lt_node_iff`, `OrderedTree.exists_isArityWeightedNode`,
  `OrderedTree.exists_not_isArityWeightedNode`, `OrderedTree.exists_isArityWeighted`,
  `OrderedTree.exists_not_isArityWeighted`: arity-compatible strictly-weighted rooted ordered trees,
  singleton-exclusion characterizations, and nontrivial separation witnesses on `OrderedTree ℕ`.
- `OrderedTree.prod`, `OrderedTree.prod_node`, `OrderedTree.prod_eq_prod_preOrderLabels`,
  `OrderedTree.prod_eq_prod_subtrees`, `OrderedTree.prod_mul_const`: multiplicative vertex
  product over a commutative monoid `M`.
- `Finset.piList`, `Finset.piList_nil`, `Finset.piList_cons`, `Finset.mem_piList_iff`,
  `Finset.mem_piList_iff_forall_and_map_eq`, `Finset.card_piList`,
  `Finset.sum_piList_prod_map`: list-indexed Cartesian product of finite sets, membership and
  fiber characterizations, cardinality formula, and sum-product factorization.
-/

@[expose] public section

/-! ### 1. Subtree Traversal on Ordered Trees -/

namespace OrderedTree

section Subtrees

variable {α : Type*}

mutual
  /-- Depth-first pre-order list of all subtrees of an ordered tree, beginning with the tree
  itself followed by the concatenated subtree lists of its direct children from left to right. -/
  def subtrees : OrderedTree α → List (OrderedTree α)
    | .node l cs => .node l cs :: subtreesList cs

  /-- Concatenated depth-first pre-order subtree lists across a list of child subtrees. -/
  def subtreesList : List (OrderedTree α) → List (OrderedTree α)
    | [] => []
    | c :: cs => subtrees c ++ subtreesList cs
end

private theorem subtreesList_eq_flatten (cs : List (OrderedTree α)) :
    subtreesList cs = (cs.map subtrees).flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [subtreesList, List.map_cons, List.flatten_cons, ih]

/-- Recursive unfolding of `OrderedTree.subtrees` at a node. -/
@[simp, grind =]
theorem subtrees_node (l : α) (cs : List (OrderedTree α)) :
    (node l cs).subtrees = node l cs :: (cs.map subtrees).flatten := by
  rw [subtrees, subtreesList_eq_flatten]

/-- The subtree list of a single-vertex leaf `OrderedTree.node l []` is
`[OrderedTree.node l []]`. -/
theorem subtrees_leaf (l : α) : (node l []).subtrees = [node l []] :=
  rfl

/-- Every ordered tree is a member of its own list of subtrees. -/
@[simp]
theorem self_mem_subtrees (t : OrderedTree α) : t ∈ t.subtrees := by
  cases t
  simp

/-- Membership characterization for `OrderedTree.subtrees` at a node: a tree `s` is a subtree of
`node l cs` iff `s = node l cs` or `s` is a subtree of some direct child `c ∈ cs`. -/
theorem mem_subtrees_node {s : OrderedTree α} {l : α} {cs : List (OrderedTree α)} :
    s ∈ (node l cs).subtrees ↔ s = node l cs ∨ ∃ c ∈ cs, s ∈ c.subtrees := by
  simp [subtrees_node, List.mem_flatten]

/-- Every direct child of a tree `t` belongs to `t.subtrees`. -/
theorem mem_subtrees_of_mem_children {t c : OrderedTree α} (hc : c ∈ t.children) :
    c ∈ t.subtrees := by
  cases t with
  | node l cs =>
    rw [children_node] at hc
    exact mem_subtrees_node.mpr (Or.inr ⟨c, hc, c.self_mem_subtrees⟩)

/-- Subtree membership is transitive: every subtree of a subtree of `t` is a subtree of `t`. -/
theorem mem_subtrees_trans {t s u : OrderedTree α} (hs : s ∈ t.subtrees) (hu : u ∈ s.subtrees) :
    u ∈ t.subtrees := by
  induction t with
  | node l cs ih =>
    rcases mem_subtrees_node.mp hs with rfl | ⟨c, hc, hsc⟩
    · exact hu
    · exact mem_subtrees_node.mpr (Or.inr ⟨c, hc, ih c hc hsc⟩)

/-- Taking the root label of every subtree in `t.subtrees` recovers `t.preOrderLabels`. -/
@[simp, grind =]
theorem map_label_subtrees (t : OrderedTree α) :
    t.subtrees.map OrderedTree.label = t.preOrderLabels := by
  induction t with
  | node l cs ih =>
    rw [subtrees_node, preOrderLabels_node, List.map_cons, label_node]
    congr 1
    induction cs with
    | nil => rfl
    | cons c cs ihcs =>
      simp only [List.map_cons, List.flatten_cons, List.map_append]
      rw [ih c List.mem_cons_self, ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))]

/-- The total number of subtrees in `t.subtrees` equals the vertex count `t.nodeCount`. -/
@[simp, grind =]
theorem length_subtrees (t : OrderedTree α) : t.subtrees.length = t.nodeCount := by
  rw [← List.length_map OrderedTree.label, map_label_subtrees, length_preOrderLabels]

/-- The subtree list of any ordered tree is nonempty. -/
theorem subtrees_ne_nil (t : OrderedTree α) : t.subtrees ≠ [] := by
  cases t
  simp

end Subtrees

/-! ### 2. Additive Vertex-Weight Function -/

section Weight

variable {α : Type*}

/-- Additive vertex-weight function of an ordered tree `t` with respect to `w : α → ℕ`, defined as
the sum of `w` over all vertices in `t.preOrderLabels`. -/
def weight (w : α → ℕ) (t : OrderedTree α) : ℕ :=
  (t.preOrderLabels.map w).sum

/-- Definitional characterization of `OrderedTree.weight` via `preOrderLabels`. -/
theorem weight_def (w : α → ℕ) (t : OrderedTree α) :
    t.weight w = (t.preOrderLabels.map w).sum :=
  rfl

/-- `t.weight w` equals the sum of `w` over the pre-order vertex label list `t.preOrderLabels`. -/
theorem weight_eq_sum_preOrderLabels (w : α → ℕ) (t : OrderedTree α) :
    t.weight w = (t.preOrderLabels.map w).sum :=
  rfl

/-- `t.weight w` equals the sum of `w s.label` over all subtrees `s ∈ t.subtrees`. -/
theorem weight_eq_sum_subtrees (w : α → ℕ) (t : OrderedTree α) :
    t.weight w = (t.subtrees.map (fun s ↦ w s.label)).sum := by
  rw [weight_def, ← map_label_subtrees, List.map_map]
  rfl

/-- Recursive decomposition of `OrderedTree.weight` at a node: the weight of `node l cs` is `w l`
plus the sum of the weights of its direct child subtrees. -/
@[simp, grind =]
theorem weight_node (w : α → ℕ) (l : α) (cs : List (OrderedTree α)) :
    (node l cs).weight w = w l + (cs.map (weight w)).sum := by
  rw [weight_def, preOrderLabels_node, List.map_cons, List.sum_cons]
  congr 1
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, List.sum_cons,
      weight_def, ih]

/-- The weight of a single-vertex leaf `OrderedTree.node l []` is `w l`. -/
theorem weight_leaf (w : α → ℕ) (l : α) : (node l []).weight w = w l := by
  simp

/-- The sum of direct-child weights does not exceed the weight of the parent node. -/
theorem sum_map_weight_le_weight_node (w : α → ℕ) (l : α) (cs : List (OrderedTree α)) :
    (cs.map (weight w)).sum ≤ (node l cs).weight w := by
  rw [weight_node]
  exact Nat.le_add_left _ _

private theorem le_sum_of_mem {n : ℕ} : ∀ {l : List ℕ}, n ∈ l → n ≤ l.sum
  | [], h => nomatch h
  | x :: xs, h => by
    rcases List.mem_cons.mp h with rfl | hxs
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (le_sum_of_mem hxs) (Nat.le_add_left _ _)

/-- The weight of every direct child is at most the weight of its parent node. -/
theorem weight_le_weight_node_of_mem {w : α → ℕ} {l : α} {cs : List (OrderedTree α)}
    {c : OrderedTree α} (hc : c ∈ cs) : c.weight w ≤ (node l cs).weight w :=
  Nat.le_trans (le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩))
    (sum_map_weight_le_weight_node w l cs)

/-- Every subtree `s ∈ t.subtrees` has weight at most `t.weight w`. -/
theorem weight_le_of_mem_subtrees {w : α → ℕ} {t s : OrderedTree α} (hs : s ∈ t.subtrees) :
    s.weight w ≤ t.weight w := by
  induction t with
  | node l cs ih =>
    rcases mem_subtrees_node.mp hs with rfl | ⟨c, hc, hsc⟩
    · exact le_rfl
    · exact Nat.le_trans (ih c hc hsc) (weight_le_weight_node_of_mem hc)

/-- With constant unit vertex weight `fun _ ↦ 1`, `t.weight` coincides with `t.nodeCount`. -/
@[simp]
theorem weight_const_one (t : OrderedTree α) : t.weight (fun _ ↦ 1) = t.nodeCount := by
  rw [weight_def, List.map_const', List.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_one,
    length_preOrderLabels]

end Weight

/-! ### 3. List Arithmetic Helpers for Singleton-Exclusion Weight Conditions -/

section ListWeightHelpers

/-- If a list `xs` of strictly positive natural numbers has `xs.sum ≤ M` and contains `M`, then
`xs` must be the singleton `[M]`. -/
theorem eq_singleton_of_mem_of_sum_le {xs : List ℕ} {M : ℕ}
    (hpos : ∀ x ∈ xs, 0 < x) (hsum : xs.sum ≤ M) (hmem : M ∈ xs) : xs = [M] := by
  cases xs with
  | nil => exact nomatch hmem
  | cons a rest =>
    cases rest with
    | nil =>
      rw [List.mem_singleton] at hmem
      subst hmem
      rfl
    | cons b bs =>
      have ha : 0 < a := hpos a List.mem_cons_self
      have hb : 0 < b := hpos b (List.mem_cons_of_mem a List.mem_cons_self)
      simp only [List.sum_cons] at hsum
      rcases List.mem_cons.mp hmem with rfl | hrest
      · omega
      · have hle : M ≤ b + bs.sum := by
          have h := le_sum_of_mem hrest
          simpa only [List.sum_cons] using h
        omega

/-- For a list `xs` of strictly positive natural numbers with `xs.sum ≤ M`, every entry of `xs` is
strictly less than `M` iff `xs ≠ [M]`. -/
theorem forall_lt_iff_ne_singleton_of_sum_le {xs : List ℕ} {M : ℕ}
    (hpos : ∀ x ∈ xs, 0 < x) (hsum : xs.sum ≤ M) :
    (∀ x ∈ xs, x < M) ↔ xs ≠ [M] := by
  constructor
  · intro hlt hEq
    subst hEq
    exact Nat.lt_irrefl M (hlt M List.mem_cons_self)
  · intro hne x hx
    have hle : x ≤ M := Nat.le_trans (le_sum_of_mem hx) hsum
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact hlt
    · exact absurd (eq_singleton_of_mem_of_sum_le hpos hsum hx) hne

end ListWeightHelpers

/-! ### 4. Arity-Compatible Strictly-Weighted Rooted Ordered Trees -/

section ArityWeighted

variable {α : Type*}

/-- Local arity-compatibility and strict-weight condition at the root of an ordered tree `t` for a
prescribed arity function `deg : α → ℕ` and vertex-weight function `w : α → ℕ`: the root has
exactly `deg t.label` direct children, the total tree weight `t.weight w` is strictly positive,
and every direct child subtree has weight strictly less than `t.weight w`. -/
def IsArityWeightedNode (deg w : α → ℕ) (t : OrderedTree α) : Prop :=
  t.children.length = deg t.label ∧
    0 < t.weight w ∧
    ∀ c ∈ t.children, c.weight w < t.weight w

/-- Characterization of `OrderedTree.IsArityWeightedNode` as the conjunction of arity match,
positive weight, and strict child-weight decrease. -/
@[simp, grind =]
theorem isArityWeightedNode_iff (deg w : α → ℕ) (t : OrderedTree α) :
    t.IsArityWeightedNode deg w ↔
      t.children.length = deg t.label ∧
      0 < t.weight w ∧
      ∀ c ∈ t.children, c.weight w < t.weight w :=
  Iff.rfl

/-- Decidability of `OrderedTree.IsArityWeightedNode`. -/
instance instDecidableIsArityWeightedNode (deg w : α → ℕ) (t : OrderedTree α) :
    Decidable (t.IsArityWeightedNode deg w) :=
  decidable_of_iff
    (t.children.length = deg t.label ∧ 0 < t.weight w ∧
      ∀ c ∈ t.children, c.weight w < t.weight w)
    (isArityWeightedNode_iff deg w t).symm

/-- Global arity-compatibility and strict-weight condition on an ordered tree `t`: every subtree
`s ∈ t.subtrees` satisfies `OrderedTree.IsArityWeightedNode deg w`. -/
def IsArityWeighted (deg w : α → ℕ) (t : OrderedTree α) : Prop :=
  ∀ s ∈ t.subtrees, s.IsArityWeightedNode deg w

/-- Characterization of `OrderedTree.IsArityWeighted` via universal quantification over
`t.subtrees`. -/
@[simp, grind =]
theorem isArityWeighted_iff (deg w : α → ℕ) (t : OrderedTree α) :
    t.IsArityWeighted deg w ↔ ∀ s ∈ t.subtrees, s.IsArityWeightedNode deg w :=
  Iff.rfl

/-- Decidability of `OrderedTree.IsArityWeighted`. -/
instance instDecidableIsArityWeighted (deg w : α → ℕ) (t : OrderedTree α) :
    Decidable (t.IsArityWeighted deg w) :=
  decidable_of_iff (∀ s ∈ t.subtrees, s.IsArityWeightedNode deg w)
    (isArityWeighted_iff deg w t).symm

/-- Recursive root characterization of `OrderedTree.IsArityWeighted` at a node `node l cs`. -/
theorem isArityWeighted_node_iff (deg w : α → ℕ) (l : α) (cs : List (OrderedTree α)) :
    (node l cs).IsArityWeighted deg w ↔
      cs.length = deg l ∧
      0 < (node l cs).weight w ∧
      (∀ c ∈ cs, c.weight w < (node l cs).weight w) ∧
      ∀ c ∈ cs, c.IsArityWeighted deg w := by
  rw [isArityWeighted_iff]
  constructor
  · intro h
    have hroot := (isArityWeightedNode_iff deg w (node l cs)).mp
      (h (node l cs) (self_mem_subtrees _))
    simp only [children_node, label_node] at hroot
    refine ⟨hroot.1, hroot.2.1, hroot.2.2, fun c hc ↦ ?_⟩
    rw [isArityWeighted_iff]
    intro s hs
    exact h s (mem_subtrees_node.mpr (Or.inr ⟨c, hc, hs⟩))
  · rintro ⟨hlen, hpos, hlt, hcs⟩ s hs
    rcases mem_subtrees_node.mp hs with rfl | ⟨c, hc, hsc⟩
    · rw [isArityWeightedNode_iff]
      exact ⟨hlen, hpos, hlt⟩
    · exact (isArityWeighted_iff deg w c).mp (hcs c hc) s hsc

/-- A single-vertex leaf `node l []` is arity-weighted iff `deg l = 0` and `0 < w l`. -/
theorem isArityWeighted_leaf_iff (deg w : α → ℕ) (l : α) :
    (node l []).IsArityWeighted deg w ↔ deg l = 0 ∧ 0 < w l := by
  rw [isArityWeighted_node_iff]
  simp [eq_comm]

/-- Any globally arity-weighted tree satisfies the local condition at its root. -/
theorem IsArityWeighted.root {deg w : α → ℕ} {t : OrderedTree α} (h : t.IsArityWeighted deg w) :
    t.IsArityWeightedNode deg w :=
  (isArityWeighted_iff deg w t).mp h t t.self_mem_subtrees

/-- Every arity-weighted tree has strictly positive total weight. -/
theorem IsArityWeighted.weight_pos {deg w : α → ℕ} {t : OrderedTree α}
    (h : t.IsArityWeighted deg w) : 0 < t.weight w :=
  ((isArityWeightedNode_iff deg w t).mp h.root).2.1

/-- The number of direct children of an arity-weighted tree equals `deg t.label`. -/
theorem IsArityWeighted.length_children_eq {deg w : α → ℕ} {t : OrderedTree α}
    (h : t.IsArityWeighted deg w) : t.children.length = deg t.label :=
  ((isArityWeightedNode_iff deg w t).mp h.root).1

/-- Every direct child of an arity-weighted tree has weight strictly less than the parent weight. -/
theorem IsArityWeighted.weight_child_lt {deg w : α → ℕ} {t c : OrderedTree α}
    (h : t.IsArityWeighted deg w) (hc : c ∈ t.children) : c.weight w < t.weight w :=
  ((isArityWeightedNode_iff deg w t).mp h.root).2.2 c hc

/-- Every subtree of an arity-weighted tree is itself arity-weighted. -/
theorem IsArityWeighted.of_mem_subtrees {deg w : α → ℕ} {t s : OrderedTree α}
    (h : t.IsArityWeighted deg w) (hs : s ∈ t.subtrees) : s.IsArityWeighted deg w := by
  rw [isArityWeighted_iff] at h ⊢
  intro u hu
  exact h u (mem_subtrees_trans hs hu)

/-- Every direct child of an arity-weighted tree is itself arity-weighted. -/
theorem IsArityWeighted.of_mem_children {deg w : α → ℕ} {t c : OrderedTree α}
    (h : t.IsArityWeighted deg w) (hc : c ∈ t.children) : c.IsArityWeighted deg w :=
  h.of_mem_subtrees (mem_subtrees_of_mem_children hc)

/-- Singleton-exclusion equivalence for strict child-weight decrease: when every direct child in
`cs` has strictly positive weight, every direct child has weight strictly less than
`(node l cs).weight w` iff the list of child weights `cs.map (weight w)` is not the singleton
`[(node l cs).weight w]`. -/
theorem forall_weight_lt_node_iff_map_ne_singleton {w : α → ℕ} {l : α}
    {cs : List (OrderedTree α)} (hpos : ∀ c ∈ cs, 0 < c.weight w) :
    (∀ c ∈ cs, c.weight w < (node l cs).weight w) ↔
      cs.map (weight w) ≠ [(node l cs).weight w] := by
  have hpos' : ∀ x ∈ cs.map (weight w), 0 < x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    exact hpos c hc
  have hsum : (cs.map (weight w)).sum ≤ (node l cs).weight w :=
    sum_map_weight_le_weight_node w l cs
  rw [← forall_lt_iff_ne_singleton_of_sum_le hpos' hsum]
  constructor
  · intro h x hx
    rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
    exact h c hc
  · intro h c hc
    exact h (c.weight w) (List.mem_map.mpr ⟨c, hc, rfl⟩)

/-- Combined positivity and strict child-weight decrease characterization at a node `node l cs`
whose direct children all have positive weights: both `0 < (node l cs).weight w` and strict
decrease `∀ c ∈ cs, c.weight w < (node l cs).weight w` hold iff `0 < (node l cs).weight w` and
`cs.map (weight w) ≠ [(node l cs).weight w]` (equivalently, `w l > 0` or `2 ≤ cs.length`). -/
theorem pos_and_forall_weight_lt_node_iff {w : α → ℕ} {l : α}
    {cs : List (OrderedTree α)} (hpos : ∀ c ∈ cs, 0 < c.weight w) :
    (0 < (node l cs).weight w ∧ ∀ c ∈ cs, c.weight w < (node l cs).weight w) ↔
      0 < (node l cs).weight w ∧ cs.map (weight w) ≠ [(node l cs).weight w] :=
  and_congr Iff.rfl (forall_weight_lt_node_iff_map_ne_singleton hpos)

/-- Equivalent arithmetic form of the local weight condition at a node `node l cs` with positive
child weights: `0 < (node l cs).weight w` and `∀ c ∈ cs, c.weight w < (node l cs).weight w` hold
iff either `0 < w l` or `2 ≤ cs.length`. -/
theorem pos_and_forall_weight_lt_node_iff_pos_or_two_le_length {w : α → ℕ} {l : α}
    {cs : List (OrderedTree α)} (hpos : ∀ c ∈ cs, 0 < c.weight w) :
    (0 < (node l cs).weight w ∧ ∀ c ∈ cs, c.weight w < (node l cs).weight w) ↔
      0 < w l ∨ 2 ≤ cs.length := by
  rw [pos_and_forall_weight_lt_node_iff hpos, weight_node]
  cases cs with
  | nil => simp
  | cons c rest =>
    cases rest with
    | nil =>
      have hc : 0 < c.weight w := hpos c List.mem_cons_self
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ne_eq,
        List.cons.injEq, and_true, List.length_cons, List.length_nil]
      omega
    | cons c₂ rest' =>
      have hc₁ : 0 < c.weight w := hpos c List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, ne_eq, reduceCtorEq, not_false_eq_true,
        List.cons.injEq, and_false, and_true, List.length_cons, Nat.reduceLeDiff, or_true,
        iff_true]
      omega

/-! #### Non-Vacuity and Separation Witnesses on `OrderedTree ℕ` -/

/-- Positive witness for `IsArityWeightedNode` on `[Nontrivial]` `OrderedTree ℕ`: the 2-vertex
tree `.node 1 [.node 0 []]` with `deg = id` and `w _ = 1` has 1 child, weight 2, and child weight
`1 < 2`. -/
theorem exists_isArityWeightedNode :
    ∃ (deg w : ℕ → ℕ) (t : OrderedTree ℕ), t.IsArityWeightedNode deg w :=
  ⟨id, fun _ ↦ 1, .node 1 [.node 0 []], by decide⟩

/-- Negative witness for `IsArityWeightedNode` on `[Nontrivial]` `OrderedTree ℕ`: the 2-vertex
tree `.node 1 [.node 0 []]` with `deg = id` and `w 0 = 1, w 1 = 0` fails strict child-weight
decrease since both child and parent have weight `1`. -/
theorem exists_not_isArityWeightedNode :
    ∃ (deg w : ℕ → ℕ) (t : OrderedTree ℕ), ¬ t.IsArityWeightedNode deg w :=
  ⟨id, fun n ↦ if n = 0 then 1 else 0, .node 1 [.node 0 []], by decide⟩

/-- Positive witness for `IsArityWeighted` on `[Nontrivial]` `OrderedTree ℕ`: the 2-vertex tree
`.node 1 [.node 0 []]` is globally arity-weighted for `deg = id` and `w _ = 1`. -/
theorem exists_isArityWeighted :
    ∃ (deg w : ℕ → ℕ) (t : OrderedTree ℕ), t.IsArityWeighted deg w :=
  ⟨id, fun _ ↦ 1, .node 1 [.node 0 []], by decide⟩

/-- Negative witness for `IsArityWeighted` on `[Nontrivial]` `OrderedTree ℕ`: the 1-vertex leaf
`.node 1 []` fails the global arity condition for `deg = id` and `w _ = 1` since its arity is
`0 ≠ 1`. -/
theorem exists_not_isArityWeighted :
    ∃ (deg w : ℕ → ℕ) (t : OrderedTree ℕ), ¬ t.IsArityWeighted deg w :=
  ⟨id, fun _ ↦ 1, .node 1 [], by decide⟩

end ArityWeighted

/-! ### 5. Multiplicative Vertex-Product Index -/

section Prod

variable {α M : Type*} [CommMonoid M]

/-- Multiplicative vertex-product index of an ordered tree `t` with respect to `g : α → M`, defined
as the product of `g` over all vertices in `t.preOrderLabels`. -/
def prod (g : α → M) (t : OrderedTree α) : M :=
  (t.preOrderLabels.map g).prod

/-- Definitional characterization of `OrderedTree.prod` via `preOrderLabels`. -/
theorem prod_def (g : α → M) (t : OrderedTree α) :
    t.prod g = (t.preOrderLabels.map g).prod :=
  rfl

/-- `t.prod g` equals the product of `g` over the pre-order vertex label list
`t.preOrderLabels`. -/
theorem prod_eq_prod_preOrderLabels (g : α → M) (t : OrderedTree α) :
    t.prod g = (t.preOrderLabels.map g).prod :=
  rfl

/-- `t.prod g` equals the product of `g s.label` over all subtrees `s ∈ t.subtrees`. -/
theorem prod_eq_prod_subtrees (g : α → M) (t : OrderedTree α) :
    t.prod g = (t.subtrees.map (fun s ↦ g s.label)).prod := by
  rw [prod_def, ← map_label_subtrees, List.map_map]
  rfl

/-- Recursive factorization of `OrderedTree.prod` at a node: the vertex product of `node l cs` is
`g l` times the product of the vertex products of its direct child subtrees. -/
@[simp, grind =]
theorem prod_node (g : α → M) (l : α) (cs : List (OrderedTree α)) :
    (node l cs).prod g = g l * (cs.map (prod g)).prod := by
  rw [prod_def, preOrderLabels_node, List.map_cons, List.prod_cons]
  congr 1
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.prod_append, List.prod_cons,
      prod_def, ih]

/-- The vertex product of a single-vertex leaf `OrderedTree.node l []` is `g l`. -/
theorem prod_leaf (g : α → M) (l : α) : (node l []).prod g = g l := by
  simp

/-- The vertex product of the constant-one weight function is `1`. -/
@[simp]
theorem prod_one (t : OrderedTree α) : t.prod (fun _ ↦ (1 : M)) = 1 := by
  rw [prod_def, List.map_const', List.prod_replicate, one_pow]

/-- The vertex product of a constant function `fun _ ↦ c` is `c ^ t.nodeCount`. -/
@[simp]
theorem prod_const (c : M) (t : OrderedTree α) : t.prod (fun _ ↦ c) = c ^ t.nodeCount := by
  rw [prod_def, List.map_const', List.prod_replicate, length_preOrderLabels]

/-- Pointwise multiplication of vertex weight functions multiplies the corresponding tree vertex
products. -/
theorem prod_mul (g h : α → M) (t : OrderedTree α) :
    t.prod (fun a ↦ g a * h a) = t.prod g * t.prod h := by
  rw [prod_def, prod_def, prod_def]
  induction t.preOrderLabels with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    ac_rfl

/-- Scaling a vertex weight function `g : α → M` by a constant factor `c : M` multiplies `t.prod g`
by `c ^ t.nodeCount`. -/
theorem prod_mul_const (g : α → M) (c : M) (t : OrderedTree α) :
    t.prod (fun a ↦ c * g a) = c ^ t.nodeCount * t.prod g := by
  rw [prod_mul (fun _ ↦ c) g t, prod_const]

end Prod

end OrderedTree

/-! ### 6. List-Indexed Cartesian Product of `Finset`s -/

namespace Finset

section PiList

variable {ι α : Type*} [DecidableEq α]

/-- List-indexed Cartesian product of a family `F : ι → Finset α` along a list of indices
`K : List ι`: the finite set of all lists `cs : List α` of length `K.length` whose `j`-th entry
belongs to `F (K[j])`. -/
def piList (F : ι → Finset α) : List ι → Finset (List α)
  | [] => {[]}
  | k :: ks => (F k ×ˢ piList F ks).image (fun p ↦ p.1 :: p.2)

/-- The list-indexed Cartesian product over the empty index list is the singleton `{[]}`. -/
@[simp, grind =]
theorem piList_nil (F : ι → Finset α) : Finset.piList F [] = {[]} :=
  rfl

/-- Recursive characterization of `Finset.piList` on a nonempty index list `k :: ks`. -/
theorem piList_cons (F : ι → Finset α) (k : ι) (ks : List ι) :
    Finset.piList F (k :: ks) = (F k ×ˢ Finset.piList F ks).image (fun p ↦ p.1 :: p.2) :=
  rfl

/-- Exact membership characterization of `Finset.piList`: a list `cs` belongs to `Finset.piList F K`
iff `cs` and `K` are related entrywise by `c ∈ F k`. -/
@[simp]
theorem mem_piList_iff {F : ι → Finset α} {K : List ι} {cs : List α} :
    cs ∈ Finset.piList F K ↔ List.Forall₂ (fun c k ↦ c ∈ F k) cs K := by
  induction K generalizing cs with
  | nil =>
    cases cs <;> simp [piList_nil]
  | cons k ks ih =>
    rw [piList_cons, mem_image]
    cases cs with
    | nil =>
      simp
    | cons c rest =>
      simp only [mem_product, Prod.exists, List.cons.injEq, List.forall₂_cons, ih]
      constructor
      · rintro ⟨a, b, ⟨ha, hb⟩, rfl, rfl⟩
        exact ⟨ha, hb⟩
      · rintro ⟨hc, hrest⟩
        exact ⟨c, rest, ⟨hc, hrest⟩, rfl, rfl⟩

/-- Every list `cs ∈ Finset.piList F K` has the same length as the index list `K`. -/
theorem length_eq_of_mem_piList {F : ι → Finset α} {K : List ι} {cs : List α}
    (h : cs ∈ Finset.piList F K) : cs.length = K.length :=
  (mem_piList_iff.mp h).length_eq

/-- Fiberwise membership characterization of `Finset.piList`: when each `F k` consists precisely of
those `x : α` satisfying a predicate `P x` and projecting via `w x = k`, a list `cs` belongs to
`Finset.piList F K` iff every `c ∈ cs` satisfies `P c` and `cs.map w = K`. -/
theorem mem_piList_iff_forall_and_map_eq {F : ι → Finset α} {P : α → Prop} {w : α → ι}
    (hF : ∀ k x, x ∈ F k ↔ P x ∧ w x = k) {K : List ι} {cs : List α} :
    cs ∈ Finset.piList F K ↔ (∀ c ∈ cs, P c) ∧ cs.map w = K := by
  rw [mem_piList_iff]
  induction K generalizing cs with
  | nil =>
    cases cs <;> simp
  | cons k ks ih =>
    cases cs with
    | nil => simp
    | cons c rest =>
      rw [List.forall₂_cons, ih, hF]
      simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.cons.injEq]
      tauto

/-- Product cardinality formula for `Finset.piList`: the cardinality of `Finset.piList F K` equals
the product of `(F k).card` over `k ∈ K`. -/
theorem card_piList (F : ι → Finset α) (K : List ι) :
    (Finset.piList F K).card = (K.map (fun k ↦ (F k).card)).prod := by
  induction K with
  | nil => simp [piList_nil]
  | cons k ks ih =>
    rw [piList_cons, card_image_of_injective, card_product, ih, List.map_cons, List.prod_cons]
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [List.cons.injEq] at h
    exact Prod.ext h.1 h.2

/-- A singleton index list `[k]` yields the finite set of singleton lists `[a]` with `a ∈ F k`. -/
theorem piList_singleton (F : ι → Finset α) (k : ι) :
    Finset.piList F [k] = (F k).image (fun a ↦ [a]) := by
  ext cs
  simp only [mem_piList_iff, mem_image]
  cases cs with
  | nil => simp
  | cons c rest =>
    cases rest with
    | nil => simp
    | cons _ _ => simp

/-- List-indexed Cartesian product is empty iff some fiber `F k` along `k ∈ K` is empty. -/
theorem piList_eq_empty_iff (F : ι → Finset α) (K : List ι) :
    Finset.piList F K = ∅ ↔ ∃ k ∈ K, F k = ∅ := by
  induction K with
  | nil => simp [piList_nil]
  | cons k ks ih =>
    simp only [piList_cons, image_eq_empty, product_eq_empty, ih, List.mem_cons, exists_eq_or_imp]

/-- List-indexed Cartesian product is nonempty iff every fiber `F k` for `k ∈ K` is nonempty. -/
theorem piList_nonempty_iff (F : ι → Finset α) (K : List ι) :
    (Finset.piList F K).Nonempty ↔ ∀ k ∈ K, (F k).Nonempty := by
  simp only [← ne_empty_iff_nonempty, ne_eq, piList_eq_empty_iff, not_exists, not_and]

/-- Distributive sum-product factorization over `Finset.piList`: in any commutative semiring `R`,
the sum of `(cs.map g).prod` over all `cs ∈ Finset.piList F K` equals the product of the fiber sums
`∑ x ∈ F k, g x` over `k ∈ K`. -/
theorem sum_piList_prod_map {R : Type*} [CommSemiring R] (F : ι → Finset α) (K : List ι)
    (g : α → R) :
    ∑ cs ∈ Finset.piList F K, (cs.map g).prod = (K.map (fun k ↦ ∑ x ∈ F k, g x)).prod := by
  induction K with
  | nil => simp [piList_nil]
  | cons k ks ih =>
    rw [piList_cons, sum_image]
    · simp only [List.map_cons, List.prod_cons, sum_product, ← mul_sum, ← sum_mul, ih]
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2

end PiList

end Finset

end
