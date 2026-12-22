module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Hierarchical Partition Trees and Haar Orthogonal Demands

Combinatorial and discrete harmonic-analysis infrastructure for hierarchical partitions of finite
sets: rooted and binary partition trees, weight-balanced binarization, subset-average telescoping,
and Haar orthogonal tree demands with geometric ancestor-sum bounds.

## Main declarations

- **Partition trees**: `Finset.RootedPartitionTree`, `Finset.BinaryPartitionTree`,
  `Finset.BinaryPartitionTree.IsPartition`, `Finset.BinaryPartitionTree.subtrees`,
  `Finset.BinaryPartitionTree.internals`, `Finset.BinaryPartitionTree.clusters`,
  `Finset.BinaryPartitionTree.IsPartition.card_internals_add_one`,
  `Finset.BinaryPartitionTree.IsPartition.mem_subtrees_iff_support_subset`,
  `Finset.BinaryPartitionTree.ancestorChain`, `Finset.BinaryPartitionTree.lca`,
  `Finset.BinaryPartitionTree.IsPartition.card_separating_internals_le_one`,
  `Finset.BinaryPartitionTree.IsPartition.card_incident_internals_le`.
- **Weight-balanced binarization**: `Finset.BinaryPartitionTree.IsRootBalanced`,
  `Finset.BinaryPartitionTree.IsTwoStepBalanced`,
  `Finset.BinaryPartitionTree.IsTwoStepBalanced.card_support_le_pow`,
  `Finset.BinaryPartitionTree.IsTwoStepBalanced.depth_le_clog`,
  `Finset.BinaryPartitionTree.ofFinset`, `Finset.RootedPartitionTree.binarize`,
  `Finset.RootedPartitionTree.isTwoStepBalanced_binarize`,
  `Finset.RootedPartitionTree.clusters_subset_binarize`.
- **Subset averages & telescoping**: `Finset.subsetAvg`, `Finset.abs_subsetAvg_sub_union_left_le`,
  `Finset.BinaryPartitionTree.maxSiblingDiff`,
  `Finset.BinaryPartitionTree.IsPartition.abs_sub_subsetAvg_le_depth_mul`,
  `Finset.BinaryPartitionTree.IsPartition.abs_sub_le_two_mul_depth_mul`.
- **Haar orthogonal demands**: `Finset.BinaryPartitionTree.haarPairDemand`,
  `Finset.BinaryPartitionTree.haarDemand`,
  `Finset.BinaryPartitionTree.sum_haarPairDemand_net_eq_haarDemand`,
  `Finset.BinaryPartitionTree.IsPartition.haarDemand_orthogonal`,
  `Finset.BinaryPartitionTree.IsPartition.haarDemand_self`,
  `Finset.BinaryPartitionTree.IsTwoStepBalanced.sum_abs_sum_haarDemand_le`,
  `Finset.BinaryPartitionTree.IsTwoStepBalanced.sum_cut_haarPairDemand_le`.
- **Witnesses**: `Finset.exists_nontrivial_rootedPartitionTree`,
  `Finset.exists_nontrivial_not_rootedPartitionTree_isPartition`,
  `Finset.exists_nontrivial_not_rootedPartitionTree_isWellBalanced`,
  `Finset.exists_nontrivial_binaryPartitionTree`,
  `Finset.exists_nontrivial_not_binaryPartitionTree_isPartition`,
  `Finset.exists_nontrivial_not_isRootBalanced`, `Finset.exists_nontrivial_not_isTwoStepBalanced`.

## References

* Nikhil Bansal, Ohad Feldheim, *The Power of Two Choices in Graphical Allocation*,
  arXiv:2106.06051 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section
namespace Finset
universe u
variable {V : Type u}

/-! ### Rooted Partition Trees -/

/-- A general finite rooted tree whose leaves carry elements of `V`. -/
inductive RootedPartitionTree (V : Type u) : Type u
  | leaf (v : V) : RootedPartitionTree V
  | branch (children : List (RootedPartitionTree V)) : RootedPartitionTree V

namespace RootedPartitionTree
/-- Support of a rooted partition tree (the finite set of leaf labels appearing in it). -/
def support [DecidableEq V] : RootedPartitionTree V → Finset V
  | .leaf v => {v} | .branch cs => cs.attach.foldr (fun c acc ↦ c.val.support ∪ acc) ∅
termination_by R => sizeOf R
decreasing_by have := List.sizeOf_lt_of_mem c.property; simp_wf; omega
@[simp] theorem support_leaf [DecidableEq V] (v : V) : (leaf v).support = {v} := by simp [support]
/-- Explicit fold formula for the support of a branch node. -/
theorem support_branch [DecidableEq V] (cs : List (RootedPartitionTree V)) :
    (branch cs).support = cs.foldr (fun c acc ↦ c.support ∪ acc) ∅ := by
  rw [support]; exact List.foldr_attach (f := fun c acc ↦ c.support ∪ acc) (b := ∅) (l := cs)
theorem mem_support_branch_iff [DecidableEq V] {cs : List (RootedPartitionTree V)} {v : V} :
    v ∈ (branch cs).support ↔ ∃ c ∈ cs, v ∈ c.support := by
  rw [support_branch]; induction cs with | nil => simp | cons _ _ ih => simp [ih]
/-- Height of a rooted partition tree (`0` on leaves, `1 + max` child height on branches). -/
def height : RootedPartitionTree V → ℕ
  | .leaf _ => 0 | .branch cs => cs.attach.foldr (fun c acc ↦ max (c.val.height + 1) acc) 0
termination_by R => sizeOf R
decreasing_by have := List.sizeOf_lt_of_mem c.property; simp_wf; omega
@[simp] theorem height_leaf (v : V) : (leaf v).height = 0 := by simp [height]
/-- Explicit fold formula for the height of a branch node. -/
theorem height_branch (cs : List (RootedPartitionTree V)) :
    (branch cs).height = cs.foldr (fun c acc ↦ max (c.height + 1) acc) 0 := by
  rw [height]; exact List.foldr_attach (f := fun c acc ↦ max (c.height + 1) acc) (b := 0) (l := cs)
/-- Finite collection of vertex subsets (`support`) appearing at all nodes of the tree. -/
def clusters [DecidableEq V] : RootedPartitionTree V → Finset (Finset V)
  | .leaf v => {{v}}
  | .branch cs => insert (branch cs).support (cs.attach.foldr (fun c acc ↦ c.val.clusters ∪ acc) ∅)
termination_by R => sizeOf R
decreasing_by have := List.sizeOf_lt_of_mem c.property; simp_wf; omega
@[simp] theorem clusters_leaf [DecidableEq V] (v : V) : (leaf v).clusters = {{v}} := by
  simp [clusters]
/-- Explicit fold formula for the cluster family of a branch node. -/
theorem clusters_branch [DecidableEq V] (cs : List (RootedPartitionTree V)) :
    (branch cs).clusters =
      insert (branch cs).support (cs.foldr (fun c acc ↦ c.clusters ∪ acc) ∅) := by
  rw [clusters]; congr 1
  exact List.foldr_attach (f := fun c acc ↦ c.clusters ∪ acc) (b := ∅) (l := cs)
theorem mem_clusters_branch_iff [DecidableEq V] {cs : List (RootedPartitionTree V)} {S : Finset V} :
    S ∈ (branch cs).clusters ↔ S = (branch cs).support ∨ ∃ c ∈ cs, S ∈ c.clusters := by
  rw [clusters_branch, mem_insert]; refine or_congr_right ?_
  induction cs with | nil => simp | cons _ _ ih => simp [ih]
/-- Hierarchical partition predicate: nonempty children with pairwise disjoint supports. -/
def IsPartition [DecidableEq V] : RootedPartitionTree V → Prop
  | .leaf _ => True
  | .branch cs => cs ≠ [] ∧ cs.Pairwise (fun a b ↦ Disjoint a.support b.support) ∧
      ∀ c : {x // x ∈ cs}, c.val.IsPartition
termination_by R => sizeOf R
decreasing_by have := List.sizeOf_lt_of_mem c.property; simp_wf; omega
@[simp] theorem isPartition_leaf [DecidableEq V] (v : V) : (leaf v).IsPartition := by
  simp [IsPartition]
theorem isPartition_branch_iff [DecidableEq V] {cs : List (RootedPartitionTree V)} :
    (branch cs).IsPartition ↔ cs ≠ [] ∧ cs.Pairwise (fun a b ↦ Disjoint a.support b.support) ∧
      ∀ c ∈ cs, c.IsPartition := by
  rw [IsPartition]; exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun c hc ↦ h3 ⟨c, hc⟩⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun c ↦ h3 c.val c.property⟩⟩
/-- Every hierarchical rooted partition tree has nonempty support. -/
theorem IsPartition.support_nonempty [DecidableEq V] {R : RootedPartitionTree V}
    (hR : R.IsPartition) : R.support.Nonempty := by
  match R with
  | .leaf _ => simp
  | .branch cs =>
    rw [isPartition_branch_iff] at hR; rcases List.exists_mem_of_ne_nil cs hR.1 with ⟨c, hc⟩
    have := List.sizeOf_lt_of_mem hc
    exact (IsPartition.support_nonempty (hR.2.2 c hc)).imp fun _ hv ↦
      mem_support_branch_iff.mpr ⟨c, hc, hv⟩
termination_by sizeOf R
/-- Parent-child `3/4`-balance predicate (`4 * #c.support ≤ 3 * #p.support`) on a rooted tree. -/
def IsWellBalanced [DecidableEq V] : RootedPartitionTree V → Prop
  | .leaf _ => True
  | .branch cs => (∀ c ∈ cs, 4 * #c.support ≤ 3 * #(branch cs).support) ∧
      ∀ c : {x // x ∈ cs}, c.val.IsWellBalanced
termination_by R => sizeOf R
decreasing_by have := List.sizeOf_lt_of_mem c.property; simp_wf; omega
@[simp] theorem isWellBalanced_leaf [DecidableEq V] (v : V) : (leaf v).IsWellBalanced := by
  simp [IsWellBalanced]
theorem isWellBalanced_branch_iff [DecidableEq V] {cs : List (RootedPartitionTree V)} :
    (branch cs).IsWellBalanced ↔ (∀ c ∈ cs, 4 * #c.support ≤ 3 * #(branch cs).support) ∧
      ∀ c ∈ cs, c.IsWellBalanced := by
  rw [IsWellBalanced]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun c hc ↦ h2 ⟨c, hc⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun c ↦ h2 c.val c.property⟩⟩
end RootedPartitionTree

/-! ### Binary Partition Trees -/

/-- A full binary tree whose leaves carry elements of `V`. -/
inductive BinaryPartitionTree (V : Type u) : Type u
  | leaf (v : V) : BinaryPartitionTree V
  | node (left right : BinaryPartitionTree V) : BinaryPartitionTree V
  deriving DecidableEq

namespace BinaryPartitionTree
section
variable [DecidableEq V]
/-- Support of a binary partition tree (the finite set of leaf labels appearing in it). -/
def support : BinaryPartitionTree V → Finset V
  | .leaf v => {v} | .node l r => l.support ∪ r.support
@[simp] theorem support_leaf (v : V) : (leaf v).support = {v} := rfl
@[simp] theorem support_node (l r : BinaryPartitionTree V) :
    (node l r).support = l.support ∪ r.support := rfl
/-- Every binary partition tree has nonempty support. -/
theorem support_nonempty (T : BinaryPartitionTree V) : T.support.Nonempty := by
  induction T with
  | leaf v => exact ⟨v, mem_singleton_self v⟩ | node _ _ ih => exact ih.imp fun _ ↦ mem_union_left _
/-- Support cardinality of any binary partition tree is strictly positive. -/
theorem card_support_pos (T : BinaryPartitionTree V) : 0 < #T.support :=
  Finset.card_pos.mpr T.support_nonempty
end
/-- Depth (maximum root-to-leaf path length) of a binary partition tree. -/
def depth : BinaryPartitionTree V → ℕ | .leaf _ => 0 | .node l r => max l.depth r.depth + 1
@[simp] theorem depth_leaf (v : V) : (leaf v).depth = 0 := rfl
@[simp] theorem depth_node (l r : BinaryPartitionTree V) :
    (node l r).depth = max l.depth r.depth + 1 := rfl
/-- Predicate stating that a binary partition tree node is internal (not a leaf). -/
def isInternal : BinaryPartitionTree V → Prop | .leaf _ => False | .node _ _ => True
/-- Decidability of `BinaryPartitionTree.isInternal`. -/
instance (T : BinaryPartitionTree V) : Decidable T.isInternal := by
  cases T <;> dsimp [isInternal] <;> infer_instance
@[simp] theorem isInternal_leaf (v : V) : ¬ (leaf v).isInternal := not_false
@[simp] theorem isInternal_node (l r : BinaryPartitionTree V) : (node l r).isInternal := trivial

section
variable [DecidableEq V]
/-- Support of the left child of an internal node (`∅` on leaves). -/
def leftSupport : BinaryPartitionTree V → Finset V | .leaf _ => ∅ | .node l _ => l.support
/-- Support of the right child of an internal node (`∅` on leaves). -/
def rightSupport : BinaryPartitionTree V → Finset V | .leaf _ => ∅ | .node _ r => r.support
@[simp] theorem leftSupport_leaf (v : V) : (leaf v).leftSupport = ∅ := rfl
@[simp] theorem leftSupport_node (l r : BinaryPartitionTree V) :
    (node l r).leftSupport = l.support := rfl
@[simp] theorem rightSupport_leaf (v : V) : (leaf v).rightSupport = ∅ := rfl
@[simp] theorem rightSupport_node (l r : BinaryPartitionTree V) :
    (node l r).rightSupport = r.support := rfl
/-- Hierarchical partition predicate: sibling supports are disjoint at every internal node. -/
def IsPartition : BinaryPartitionTree V → Prop
  | .leaf _ => True | .node l r => Disjoint l.support r.support ∧ l.IsPartition ∧ r.IsPartition
@[simp] theorem isPartition_leaf (v : V) : (leaf v).IsPartition := trivial
@[simp] theorem isPartition_node (l r : BinaryPartitionTree V) :
    (node l r).IsPartition ↔ Disjoint l.support r.support ∧ l.IsPartition ∧ r.IsPartition := Iff.rfl
/-- Support cardinality of an internal partition node equals the sum of its child cardinalities. -/
theorem IsPartition.card_support_node {l r : BinaryPartitionTree V} (h : (node l r).IsPartition) :
    #(node l r).support = #l.support + #r.support := Finset.card_union_of_disjoint h.1
/-- Finite set of all subtrees (including `T` itself and all leaves) of `T`. -/
def subtrees : BinaryPartitionTree V → Finset (BinaryPartitionTree V)
  | .leaf v => {leaf v} | .node l r => insert (node l r) (l.subtrees ∪ r.subtrees)
@[simp] theorem subtrees_leaf (v : V) : (leaf v).subtrees = {leaf v} := rfl
@[simp] theorem subtrees_node (l r : BinaryPartitionTree V) :
    (node l r).subtrees = insert (node l r) (l.subtrees ∪ r.subtrees) := rfl
/-- Every binary partition tree belongs to its own `subtrees`. -/
theorem self_mem_subtrees (T : BinaryPartitionTree V) : T ∈ T.subtrees := by cases T <;> simp
/-- Finite set of all internal (non-leaf) subtrees of `T`. -/
def internals : BinaryPartitionTree V → Finset (BinaryPartitionTree V)
  | .leaf _ => ∅ | .node l r => insert (node l r) (l.internals ∪ r.internals)
@[simp] theorem internals_leaf (v : V) : (leaf v).internals = ∅ := rfl
@[simp] theorem internals_node (l r : BinaryPartitionTree V) :
    (node l r).internals = insert (node l r) (l.internals ∪ r.internals) := rfl
/-- Finite set of all vertex clusters (`support`) realized by subtrees of `T`. -/
def clusters (T : BinaryPartitionTree V) : Finset (Finset V) :=
  T.subtrees.image BinaryPartitionTree.support
theorem clusters_def (T : BinaryPartitionTree V) :
    T.clusters = T.subtrees.image BinaryPartitionTree.support := rfl
/-- The root support `T.support` belongs to `T.clusters`. -/
theorem support_mem_clusters (T : BinaryPartitionTree V) : T.support ∈ T.clusters :=
  Finset.mem_image_of_mem _ T.self_mem_subtrees
/-- Every internal node of `T` is a subtree of `T`. -/
theorem internals_subset_subtrees (T : BinaryPartitionTree V) : T.internals ⊆ T.subtrees := by
  induction T with
  | leaf _ => simp
  | node _ _ ihl ihr =>
    intro _ h; simp only [internals_node, subtrees_node, mem_insert, mem_union] at h ⊢
    exact h.elim Or.inl fun h ↦ Or.inr (h.imp (ihl ·) (ihr ·))
/-- Every member of `T.internals` satisfies `isInternal`. -/
theorem mem_internals_isInternal {T i : BinaryPartitionTree V} (hi : i ∈ T.internals) :
    i.isInternal := by
  induction T with
  | leaf _ => simp at hi
  | node _ _ ihl ihr => simp only [internals_node, mem_insert, mem_union] at hi
                        exact hi.elim (· ▸ trivial) fun h ↦ h.elim ihl ihr
/-- Any subtree of `T` has support contained in `T.support`. -/
theorem mem_subtrees_support_subset {T s : BinaryPartitionTree V} (hs : s ∈ T.subtrees) :
    s.support ⊆ T.support := by
  induction T with
  | leaf _ => simp only [subtrees_leaf, mem_singleton] at hs; exact hs ▸ Subset.rfl
  | node _ _ ihl ihr =>
    simp only [subtrees_node, mem_insert, mem_union] at hs; exact hs.elim (· ▸ Subset.rfl) fun h ↦
      h.elim (fun h ↦ (ihl h).trans subset_union_left) (fun h ↦ (ihr h).trans subset_union_right)
/-- Transitivity of the `subtrees` relation. -/
theorem mem_subtrees_trans {T a b : BinaryPartitionTree V} (ha : a ∈ T.subtrees)
    (hb : b ∈ a.subtrees) : b ∈ T.subtrees := by
  induction T with
  | leaf _ => simp only [subtrees_leaf, mem_singleton] at ha; exact ha ▸ hb
  | node _ _ ihl ihr =>
    rw [subtrees_node, mem_insert, mem_union] at ha ⊢; rcases ha with rfl | ha | ha
    · simpa only [subtrees_node, mem_insert, mem_union] using hb
    · exact Or.inr (Or.inl (ihl ha))
    · exact Or.inr (Or.inr (ihr ha))
/-- Every subtree of a hierarchical binary partition tree is itself a partition. -/
theorem IsPartition.mem_subtrees_isPartition {T s : BinaryPartitionTree V}
    (hT : T.IsPartition) (hs : s ∈ T.subtrees) : s.IsPartition := by
  induction T with
  | leaf _ => simp only [subtrees_leaf, mem_singleton] at hs; exact hs ▸ hT
  | node _ _ ihl ihr => simp only [subtrees_node, mem_insert, mem_union] at hs
                        exact hs.elim (· ▸ hT) fun h ↦ h.elim (ihl hT.2.1) (ihr hT.2.2)

private theorem disjoint_subtrees_of_node {l r : BinaryPartitionTree V}
    (h : (node l r).IsPartition) : Disjoint l.subtrees r.subtrees :=
  Finset.disjoint_left.mpr fun s hsl hsr ↦ let ⟨_, hv⟩ := s.support_nonempty
    Finset.disjoint_left.mp h.1 (mem_subtrees_support_subset hsl hv)
      (mem_subtrees_support_subset hsr hv)
private theorem not_mem_subtrees_children {l r : BinaryPartitionTree V}
    (h : (node l r).IsPartition) : node l r ∉ l.subtrees ∧ node l r ∉ r.subtrees := by
  have := l.card_support_pos; have := r.card_support_pos
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩ <;>
    (have := Finset.card_le_card (mem_subtrees_support_subset hm); rw [h.card_support_node] at this
     omega)

/-- Every hierarchical binary partition tree on `n` vertices has `n - 1` internal nodes. -/
theorem IsPartition.card_internals_add_one {T : BinaryPartitionTree V} (hT : T.IsPartition) :
    #T.internals + 1 = #T.support := by
  induction T with
  | leaf _ => simp
  | node l r ihl ihr =>
    have hnc := not_mem_subtrees_children hT
    have hnot : node l r ∉ l.internals ∪ r.internals := Finset.notMem_union.mpr
      ⟨hnc.1 ∘ (l.internals_subset_subtrees ·), hnc.2 ∘ (r.internals_subset_subtrees ·)⟩
    rw [internals_node, Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint
      ((disjoint_subtrees_of_node hT).mono l.internals_subset_subtrees r.internals_subset_subtrees),
      hT.card_support_node]; have := ihl hT.2.1; have := ihr hT.2.2; omega

/-- Laminar dichotomy: subtrees of a binary partition tree are nested or have disjoint supports. -/
theorem IsPartition.subtrees_dichotomy {T s₁ s₂ : BinaryPartitionTree V} (hT : T.IsPartition)
    (h₁ : s₁ ∈ T.subtrees) (h₂ : s₂ ∈ T.subtrees) :
    s₁ ∈ s₂.subtrees ∨ s₂ ∈ s₁.subtrees ∨ Disjoint s₁.support s₂.support := by
  induction T with
  | leaf _ => simp only [subtrees_leaf, mem_singleton] at h₁ h₂
              exact h₁ ▸ h₂ ▸ Or.inl (self_mem_subtrees _)
  | node _ _ ihl ihr =>
    simp only [subtrees_node, mem_insert, mem_union] at h₁ h₂
    rcases h₁ with rfl | h₁ | h₁ <;> rcases h₂ with rfl | h₂ | h₂
    · exact Or.inl (self_mem_subtrees _)
    · exact Or.inr (Or.inl (by simp [h₂]))
    · exact Or.inr (Or.inl (by simp [h₂]))
    · exact Or.inl (by simp [h₁])
    · exact ihl hT.2.1 h₁ h₂
    · exact Or.inr (Or.inr (hT.1.mono (mem_subtrees_support_subset h₁)
        (mem_subtrees_support_subset h₂)))
    · exact Or.inl (by simp [h₁])
    · exact Or.inr (Or.inr (hT.1.symm.mono (mem_subtrees_support_subset h₁)
        (mem_subtrees_support_subset h₂)))
    · exact ihr hT.2.2 h₁ h₂

private theorem eq_of_mem_subtrees_of_card_le {s₁ s₂ : BinaryPartitionTree V}
    (h₁ : s₁.IsPartition) (h21 : s₂ ∈ s₁.subtrees) (hcard : #s₁.support ≤ #s₂.support) :
    s₁ = s₂ := by
  cases s₁ with
  | leaf _ => simp only [subtrees_leaf, mem_singleton] at h21; exact h21.symm
  | node l r =>
    simp only [subtrees_node, mem_insert, mem_union] at h21; rcases h21 with rfl | h | h
    · rfl
    · have := Finset.card_le_card (mem_subtrees_support_subset h)
      rw [h₁.card_support_node] at hcard; have := r.card_support_pos; omega
    · have := Finset.card_le_card (mem_subtrees_support_subset h)
      rw [h₁.card_support_node] at hcard; have := l.card_support_pos; omega

/-- Subtree containment in a hierarchical binary partition tree coincides with support inclusion. -/
theorem IsPartition.mem_subtrees_iff_support_subset {T s₁ s₂ : BinaryPartitionTree V}
    (hT : T.IsPartition) (h₁ : s₁ ∈ T.subtrees) (h₂ : s₂ ∈ T.subtrees) :
    s₁ ∈ s₂.subtrees ↔ s₁.support ⊆ s₂.support := by
  refine ⟨mem_subtrees_support_subset, fun hsub ↦ ?_⟩
  rcases hT.subtrees_dichotomy h₁ h₂ with h | h | hdisj
  · exact h
  · exact eq_of_mem_subtrees_of_card_le (hT.mem_subtrees_isPartition h₁) h
      (Finset.card_le_card hsub) ▸ self_mem_subtrees _
  · rcases s₁.support_nonempty with ⟨v, hv⟩; exact (Finset.disjoint_left.mp hdisj hv (hsub hv)).elim

/-- Distinct subtrees of a hierarchical binary partition tree have distinct supports. -/
theorem IsPartition.eq_of_support_eq {T s₁ s₂ : BinaryPartitionTree V} (hT : T.IsPartition)
    (h₁ : s₁ ∈ T.subtrees) (h₂ : s₂ ∈ T.subtrees) (heq : s₁.support = s₂.support) : s₁ = s₂ :=
  eq_of_mem_subtrees_of_card_le (hT.mem_subtrees_isPartition h₁)
    ((hT.mem_subtrees_iff_support_subset h₂ h₁).mpr heq.symm.subset) (by rw [heq])

private theorem filter_internals_node {l r : BinaryPartitionTree V}
    {P : BinaryPartitionTree V → Prop} [DecidablePred P] (hroot : P (node l r)) :
    ((∀ i ∈ r.internals, ¬ P i) →
      (node l r).internals.filter P = insert (node l r) (l.internals.filter P)) ∧
    ((∀ i ∈ l.internals, ¬ P i) →
      (node l r).internals.filter P = insert (node l r) (r.internals.filter P)) := by
  refine ⟨fun hr ↦ ?_, fun hl ↦ ?_⟩ <;> ext i <;>
    simp only [internals_node, mem_filter, mem_insert, mem_union]
  · exact ⟨fun ⟨hi, hp⟩ ↦ hi.elim Or.inl fun h ↦ h.elim (fun h ↦ Or.inr ⟨h, hp⟩)
        (fun h ↦ (hr i h hp).elim),
      fun h ↦ h.elim (fun e ↦ ⟨Or.inl e, e ▸ hroot⟩) fun ⟨h, hp⟩ ↦ ⟨Or.inr (Or.inl h), hp⟩⟩
  · exact ⟨fun ⟨hi, hp⟩ ↦ hi.elim Or.inl fun h ↦ h.elim (fun h ↦ (hl i h hp).elim)
        (fun h ↦ Or.inr ⟨h, hp⟩),
      fun h ↦ h.elim (fun e ↦ ⟨Or.inl e, e ▸ hroot⟩) fun ⟨h, hp⟩ ↦ ⟨Or.inr (Or.inr h), hp⟩⟩

/-- Root-to-leaf list of internal ancestor nodes containing `v`. -/
def ancestorChain : BinaryPartitionTree V → V → List (BinaryPartitionTree V)
  | .leaf _, _ => []
  | .node l r, v => if v ∈ l.support then .node l r :: l.ancestorChain v
      else if v ∈ r.support then .node l r :: r.ancestorChain v else []
@[simp] theorem ancestorChain_leaf (w v : V) : (leaf w).ancestorChain v = [] := rfl
/-- Length of `T.ancestorChain v` never exceeds `T.depth`. -/
theorem length_ancestorChain_le_depth (T : BinaryPartitionTree V) (v : V) :
    (T.ancestorChain v).length ≤ T.depth := by
  induction T with
  | leaf _ => simp
  | node _ _ ihl ihr =>
    simp only [ancestorChain, depth_node]; split_ifs
    · exact Nat.add_le_add_right (ihl.trans (le_max_left _ _)) 1
    · exact Nat.add_le_add_right (ihr.trans (le_max_right _ _)) 1
    · exact Nat.zero_le _

theorem mem_ancestorChain_iff {T i : BinaryPartitionTree V} {v : V} (hT : T.IsPartition) :
    i ∈ T.ancestorChain v ↔ i ∈ T.internals ∧ v ∈ i.support := by
  induction T with
  | leaf _ => simp
  | node l r ihl ihr =>
    simp only [ancestorChain]; by_cases hvl : v ∈ l.support
    · have hf := (filter_internals_node (P := fun j : BinaryPartitionTree V ↦ v ∈ j.support)
        (mem_union_left _ hvl)).1 fun j hj hvj ↦ Finset.disjoint_left.mp hT.1 hvl
          (mem_subtrees_support_subset (r.internals_subset_subtrees hj) hvj)
      simp only [hvl, ↓reduceIte, List.mem_cons, ihl hT.2.1,
        ← mem_filter (p := fun j : BinaryPartitionTree V ↦ v ∈ j.support), hf, mem_insert]
    · by_cases hvr : v ∈ r.support
      · have hf := (filter_internals_node (P := fun j : BinaryPartitionTree V ↦ v ∈ j.support)
          (mem_union_right _ hvr)).2 fun j hj hvj ↦
            hvl (mem_subtrees_support_subset (l.internals_subset_subtrees hj) hvj)
        simp only [hvl, hvr, ↓reduceIte, List.mem_cons, ihr hT.2.2,
          ← mem_filter (p := fun j : BinaryPartitionTree V ↦ v ∈ j.support), hf, mem_insert]
      · simp only [hvl, hvr, ↓reduceIte, List.not_mem_nil, false_iff, not_and, internals_node,
          mem_insert, mem_union]; rintro (rfl | hi | hi) hvi
        · simp [hvl, hvr] at hvi
        · exact hvl (mem_subtrees_support_subset (l.internals_subset_subtrees hi) hvi)
        · exact hvr (mem_subtrees_support_subset (r.internals_subset_subtrees hi) hvi)

/-- The root-to-leaf ancestor chain of `v` in a hierarchical binary partition tree is `Nodup`. -/
theorem nodup_ancestorChain {T : BinaryPartitionTree V} (hT : T.IsPartition) (v : V) :
    (T.ancestorChain v).Nodup := by
  induction T with
  | leaf _ => simp
  | node l r ihl ihr =>
    simp only [ancestorChain]; split_ifs
    · exact List.nodup_cons.mpr ⟨fun hm ↦ (not_mem_subtrees_children hT).1
        (l.internals_subset_subtrees ((mem_ancestorChain_iff hT.2.1).mp hm).1), ihl hT.2.1⟩
    · exact List.nodup_cons.mpr ⟨fun hm ↦ (not_mem_subtrees_children hT).2
        (r.internals_subset_subtrees ((mem_ancestorChain_iff hT.2.2).mp hm).1), ihr hT.2.2⟩
    · exact List.nodup_nil

private theorem card_internals_mem_support_le_depth {T : BinaryPartitionTree V} (hT : T.IsPartition)
    (v : V) : #(T.internals.filter fun i ↦ v ∈ i.support) ≤ T.depth := by
  rw [show (T.internals.filter fun i ↦ v ∈ i.support) = (T.ancestorChain v).toFinset by
    ext; simp [mem_ancestorChain_iff hT], List.toFinset_card_of_nodup (nodup_ancestorChain hT v)]
  exact length_ancestorChain_le_depth T v

/-- Lowest common ancestor separating two distinct vertices `u` and `v` in `T`. -/
def lca : BinaryPartitionTree V → V → V → Option (BinaryPartitionTree V)
  | .leaf _, _, _ => none
  | .node l r, u, v =>
      if u ∈ l.support ∧ v ∈ l.support then l.lca u v
      else if u ∈ r.support ∧ v ∈ r.support then r.lca u v
      else if (u ∈ l.support ∧ v ∈ r.support) ∨ (u ∈ r.support ∧ v ∈ l.support) then
        some (.node l r) else none

/-- Existence and specification of the lowest common ancestor for distinct `u, v ∈ T.support`. -/
theorem IsPartition.lca_spec {T : BinaryPartitionTree V} {u v : V} (hT : T.IsPartition)
    (hu : u ∈ T.support) (hv : v ∈ T.support) (huv : u ≠ v) :
    ∃ i ∈ T.internals, T.lca u v = some i ∧
      ((u ∈ i.leftSupport ∧ v ∈ i.rightSupport) ∨ (u ∈ i.rightSupport ∧ v ∈ i.leftSupport)) := by
  induction T with
  | leaf _ => simp only [support_leaf, mem_singleton] at hu hv; exact (huv (hu.trans hv.symm)).elim
  | node l r ihl ihr =>
    simp only [support_node, mem_union] at hu hv
    rcases hu with hul | hur <;> rcases hv with hvl | hvr
    · rcases ihl hT.2.1 hul hvl with ⟨i, hi, hlca, hsep⟩
      exact ⟨i, by simp [hi], by simp [lca, hul, hvl, hlca], hsep⟩
    · exact ⟨node l r, by simp, by simp [lca, Finset.disjoint_left.mp hT.1 hul,
        Finset.disjoint_right.mp hT.1 hvr, hul, hvr], Or.inl ⟨hul, hvr⟩⟩
    · exact ⟨node l r, by simp, by simp [lca, Finset.disjoint_left.mp hT.1 hvl,
        Finset.disjoint_right.mp hT.1 hur, hur, hvl], Or.inr ⟨hur, hvl⟩⟩
    · rcases ihr hT.2.2 hur hvr with ⟨i, hi, hlca, hsep⟩
      exact ⟨i, by simp [hi], by simp [lca, Finset.disjoint_right.mp hT.1 hur, hur, hvr, hlca],
        hsep⟩

/-- At most one internal node of a hierarchical binary partition tree separates `(u, v)`. -/
theorem IsPartition.card_separating_internals_le_one {T : BinaryPartitionTree V}
    (hT : T.IsPartition) (u v : V) :
    #(T.internals.filter fun i ↦
      (u ∈ i.leftSupport ∧ v ∈ i.rightSupport) ∨ (u ∈ i.rightSupport ∧ v ∈ i.leftSupport)) ≤ 1 := by
  have heq : ∀ {a b : BinaryPartitionTree V}, b.IsPartition → a ∈ b.subtrees →
      u ∈ a.support → v ∈ a.support →
      ((u ∈ b.leftSupport ∧ v ∈ b.rightSupport) ∨ (u ∈ b.rightSupport ∧ v ∈ b.leftSupport)) →
      a = b := fun {a b} hb hab hau hav hbs ↦ by
    cases b with
    | leaf _ => simp at hbs
    | node _ _ =>
      simp only [subtrees_node, mem_insert, mem_union] at hab; rcases hab with rfl | h | h
      · rfl
      · exfalso; have hs := mem_subtrees_support_subset h
        exact hbs.elim (fun ⟨_, hvr⟩ ↦ Finset.disjoint_left.mp hb.1 (hs hav) hvr)
          fun ⟨hur, _⟩ ↦ Finset.disjoint_left.mp hb.1 (hs hau) hur
      · exfalso; have hs := mem_subtrees_support_subset h
        exact hbs.elim (fun ⟨hul, _⟩ ↦ Finset.disjoint_left.mp hb.1 hul (hs hau))
          fun ⟨_, hvl⟩ ↦ Finset.disjoint_left.mp hb.1 hvl (hs hav)
  rw [Finset.card_le_one]; intro i hi j hj
  rcases Finset.mem_filter.mp hi with ⟨hi_mem, hi_sep⟩
  rcases Finset.mem_filter.mp hj with ⟨hj_mem, hj_sep⟩
  have hmem : ∀ k : BinaryPartitionTree V, (u ∈ k.leftSupport ∧ v ∈ k.rightSupport) ∨
      (u ∈ k.rightSupport ∧ v ∈ k.leftSupport) → u ∈ k.support ∧ v ∈ k.support
    | .leaf _, hk => by simp at hk
    | .node _ _, hk => hk.elim (fun ⟨hu, hv⟩ ↦ ⟨mem_union_left _ hu, mem_union_right _ hv⟩)
        fun ⟨hu, hv⟩ ↦ ⟨mem_union_right _ hu, mem_union_left _ hv⟩
  rcases hmem i hi_sep with ⟨hu_i, hv_i⟩; rcases hmem j hj_sep with ⟨hu_j, hv_j⟩
  have hi_s := T.internals_subset_subtrees hi_mem; have hj_s := T.internals_subset_subtrees hj_mem
  rcases hT.subtrees_dichotomy hi_s hj_s with h | h | hdisj
  · exact heq (hT.mem_subtrees_isPartition hj_s) h hu_i hv_i hj_sep
  · exact (heq (hT.mem_subtrees_isPartition hi_s) h hu_j hv_j hi_sep).symm
  · exact (Finset.disjoint_left.mp hdisj hu_i hu_j).elim

/-- At most `2 * T.depth` internal nodes of `T` contain either `u` or `v`. -/
theorem IsPartition.card_incident_internals_le {T : BinaryPartitionTree V}
    (hT : T.IsPartition) (u v : V) :
    #(T.internals.filter fun i ↦ u ∈ i.support ∨ v ∈ i.support) ≤ 2 * T.depth := by
  have hsub : (T.internals.filter fun i ↦ u ∈ i.support ∨ v ∈ i.support) ⊆
      (T.internals.filter fun i ↦ u ∈ i.support) ∪ (T.internals.filter fun i ↦ v ∈ i.support) :=
    fun i hi ↦ by simp only [mem_filter, mem_union] at hi ⊢; exact hi.2.imp (⟨hi.1, ·⟩) (⟨hi.1, ·⟩)
  have := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add
    (card_internals_mem_support_le_depth hT u) (card_internals_mem_support_le_depth hT v)))
  omega

/-- Edge distance from an ancestor `a` down to a subtree `b ∈ a.subtrees` (`0` otherwise). -/
def subtreeDist : BinaryPartitionTree V → BinaryPartitionTree V → ℕ
  | .leaf _, _ => 0
  | .node l r, b => if b = .node l r then 0 else if b ∈ l.subtrees then l.subtreeDist b + 1
      else if b ∈ r.subtrees then r.subtreeDist b + 1 else 0
@[simp] theorem subtreeDist_self (T : BinaryPartitionTree V) : T.subtreeDist T = 0 := by
  cases T <;> simp [subtreeDist]
private theorem subtreeDist_node_left {l r b : BinaryPartitionTree V}
    (h : (node l r).IsPartition) (hb : b ∈ l.subtrees) :
    (node l r).subtreeDist b = l.subtreeDist b + 1 := by
  simp [subtreeDist, show b ≠ node l r from fun e ↦ (not_mem_subtrees_children h).1 (e ▸ hb), hb]
private theorem subtreeDist_node_right {l r b : BinaryPartitionTree V}
    (h : (node l r).IsPartition) (hb : b ∈ r.subtrees) :
    (node l r).subtreeDist b = r.subtreeDist b + 1 := by
  simp [subtreeDist, show b ≠ node l r from fun e ↦ (not_mem_subtrees_children h).2 (e ▸ hb),
    Finset.disjoint_right.mp (disjoint_subtrees_of_node h) hb, hb]

private theorem sum_strictAncestors_subtreeDist {T s : BinaryPartitionTree V}
    (hT : T.IsPartition) (hs : s ∈ T.subtrees) (f : ℕ → ℝ) :
    ∑ i ∈ T.internals.filter (fun i ↦ s ∈ i.subtrees ∧ s ≠ i), f (i.subtreeDist s) =
      ∑ m ∈ Finset.range (T.subtreeDist s), f (m + 1) := by
  induction T with
  | leaf _ => simp only [subtrees_leaf, mem_singleton] at hs; subst hs; simp
  | node l r ihl ihr =>
    have hnc := not_mem_subtrees_children hT
    simp only [subtrees_node, mem_insert, mem_union] at hs; rcases hs with rfl | hs | hs
    · have hself :
          ((node l r).internals.filter fun i ↦ node l r ∈ i.subtrees ∧ node l r ≠ i) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦
          let ⟨hi', hm, hne⟩ := Finset.mem_filter.mp hi
          have his := (node l r).internals_subset_subtrees hi'
          hne (hT.eq_of_support_eq (node l r).self_mem_subtrees his
            (Subset.antisymm (mem_subtrees_support_subset hm) (mem_subtrees_support_subset his)))
      rw [hself]; simp
    · have hanc := (filter_internals_node (P := fun i : BinaryPartitionTree V ↦
          s ∈ i.subtrees ∧ s ≠ i) ⟨by simp [hs], fun e ↦ hnc.1 (e ▸ hs)⟩).1
        fun i hi ⟨hsi, _⟩ ↦ Finset.disjoint_left.mp (disjoint_subtrees_of_node hT) hs
          (mem_subtrees_trans (r.internals_subset_subtrees hi) hsi)
      rw [hanc, Finset.sum_insert (fun hm ↦ hnc.1 (l.internals_subset_subtrees
          (Finset.mem_filter.mp hm).1)), subtreeDist_node_left hT hs, Finset.sum_range_succ,
        ihl hT.2.1 hs, add_comm]
    · have hanc := (filter_internals_node (P := fun i : BinaryPartitionTree V ↦
          s ∈ i.subtrees ∧ s ≠ i) ⟨by simp [hs], fun e ↦ hnc.2 (e ▸ hs)⟩).2
        fun i hi ⟨hsi, _⟩ ↦ Finset.disjoint_left.mp (disjoint_subtrees_of_node hT)
          (mem_subtrees_trans (l.internals_subset_subtrees hi) hsi) hs
      rw [hanc, Finset.sum_insert (fun hm ↦ hnc.2 (r.internals_subset_subtrees
          (Finset.mem_filter.mp hm).1)), subtreeDist_node_right hT hs, Finset.sum_range_succ,
        ihr hT.2.2 hs, add_comm]

/-! ### Weight-Balanced Binarization -/

/-- Root-balance predicate: both immediate children have at most `3/4` of the root support size. -/
def IsRootBalanced : BinaryPartitionTree V → Prop
  | .leaf _ => True
  | .node l r =>
      4 * #l.support ≤ 3 * #(node l r).support ∧ 4 * #r.support ≤ 3 * #(node l r).support
@[simp] theorem isRootBalanced_leaf (v : V) : (leaf v).IsRootBalanced := trivial
@[simp] theorem isRootBalanced_node (l r : BinaryPartitionTree V) :
    (node l r).IsRootBalanced ↔
      4 * #l.support ≤ 3 * #(node l r).support ∧ 4 * #r.support ≤ 3 * #(node l r).support := Iff.rfl
/-- Two-step balance predicate (`4 * #g.support ≤ 3 * #i.support` on grandchildren `g` of `i`). -/
def IsTwoStepBalanced : BinaryPartitionTree V → Prop
  | .leaf _ => True
  | .node l r => l.IsTwoStepBalanced ∧ r.IsTwoStepBalanced ∧
      (∀ ll lr, l = .node ll lr →
        4 * #ll.support ≤ 3 * #(node l r).support ∧ 4 * #lr.support ≤ 3 * #(node l r).support) ∧
      (∀ rl rr, r = .node rl rr →
        4 * #rl.support ≤ 3 * #(node l r).support ∧ 4 * #rr.support ≤ 3 * #(node l r).support)
@[simp] theorem isTwoStepBalanced_leaf (v : V) : (leaf v).IsTwoStepBalanced := trivial
/-- Any subtree of a two-step balanced binary partition tree is two-step balanced. -/
theorem IsTwoStepBalanced.mem_subtrees {T s : BinaryPartitionTree V}
    (hbal : T.IsTwoStepBalanced) (hs : s ∈ T.subtrees) : s.IsTwoStepBalanced := by
  induction T with
  | leaf _ => simp only [subtrees_leaf, mem_singleton] at hs; exact hs ▸ hbal
  | node _ _ ihl ihr => simp only [subtrees_node, mem_insert, mem_union] at hs
                        exact hs.elim (· ▸ hbal) fun h ↦ h.elim (ihl hbal.1) (ihr hbal.2.1)

private theorem card_two_step_aux {a b c d : ℕ}
    (hrec : (a : ℝ) ≤ (3 / 4 : ℝ) ^ (d / 2) * (b : ℝ)) (hstep : 4 * b ≤ 3 * c) :
    (a : ℝ) ≤ (3 / 4 : ℝ) ^ ((d + 1 + 1) / 2) * (c : ℝ) := by
  have hstepR : (b : ℝ) ≤ (3 / 4 : ℝ) * (c : ℝ) := by
    have : (4 : ℝ) * (b : ℝ) ≤ 3 * (c : ℝ) := by exact_mod_cast hstep
    linarith
  rw [show (d + 1 + 1) / 2 = d / 2 + 1 by omega, pow_succ, mul_assoc]
  exact hrec.trans (mul_le_mul_of_nonneg_left hstepR (by positivity))

/-- Geometric support decay `#b.support ≤ (3 / 4) ^ (T.subtreeDist b / 2) * #T.support`. -/
theorem IsTwoStepBalanced.card_support_le_pow {T b : BinaryPartitionTree V}
    (hT : T.IsPartition) (hbal : T.IsTwoStepBalanced) (hb : b ∈ T.subtrees) :
    (#b.support : ℝ) ≤ (3 / 4 : ℝ) ^ (T.subtreeDist b / 2) * (#T.support : ℝ) := by
  match T with
  | .leaf _ => simp only [subtrees_leaf, mem_singleton] at hb; subst hb; simp
  | .node l r =>
    have hch : ∀ (c : BinaryPartitionTree V) (hc : c.IsPartition) (hcb : c.IsTwoStepBalanced),
        c.support ⊆ (node l r).support →
        (∀ x y, c = node x y →
          4 * #x.support ≤ 3 * #(node l r).support ∧ 4 * #y.support ≤ 3 * #(node l r).support) →
        (∀ x y, c = node x y → sizeOf x < sizeOf (node l r) ∧ sizeOf y < sizeOf (node l r)) →
        b ∈ c.subtrees →
        (#b.support : ℝ) ≤ (3 / 4 : ℝ) ^ ((c.subtreeDist b + 1) / 2) * (#(node l r).support : ℝ) :=
      fun c hc hcb hsub hgc hsz hbc ↦ by
        cases hce : c with
        | leaf _ => subst hce; simp only [subtrees_leaf, mem_singleton] at hbc; subst hbc
                    simpa using Nat.one_le_iff_ne_zero.mpr (node l r).card_support_pos.ne'
        | node x y =>
          subst hce; have := (hsz x y rfl).1; have := (hsz x y rfl).2
          simp only [subtrees_node, mem_insert, mem_union] at hbc; rcases hbc with rfl | hbc | hbc
          · simpa using Finset.card_le_card hsub
          · rw [subtreeDist_node_left hc hbc]; exact card_two_step_aux
              (IsTwoStepBalanced.card_support_le_pow hc.2.1 hcb.1 hbc) (hgc x y rfl).1
          · rw [subtreeDist_node_right hc hbc]; exact card_two_step_aux
              (IsTwoStepBalanced.card_support_le_pow hc.2.2 hcb.2.1 hbc) (hgc x y rfl).2
    simp only [subtrees_node, mem_insert, mem_union] at hb; rcases hb with rfl | hb | hb
    · simp
    · rw [subtreeDist_node_left hT hb]; exact hch l hT.2.1 hbal.1 subset_union_left hbal.2.2.1
        (fun x y h ↦ by subst h; simp_wf; omega) hb
    · rw [subtreeDist_node_right hT hb]; exact hch r hT.2.2 hbal.2.1 subset_union_right hbal.2.2.2
        (fun x y h ↦ by subst h; simp_wf; omega) hb
termination_by sizeOf T

private theorem exists_leaf_at_depth {T : BinaryPartitionTree V} (hT : T.IsPartition) :
    ∃ v : V, leaf v ∈ T.subtrees ∧ T.subtreeDist (leaf v) = T.depth := by
  induction T with
  | leaf v => exact ⟨v, self_mem_subtrees _, rfl⟩
  | node l r ihl ihr =>
    by_cases hlr : l.depth ≥ r.depth
    · rcases ihl hT.2.1 with ⟨v, hv, hd⟩
      exact ⟨v, by simp [hv], by rw [subtreeDist_node_left hT hv, hd, depth_node, max_eq_left hlr]⟩
    · rcases ihr hT.2.2 with ⟨v, hv, hd⟩
      exact ⟨v, by simp [hv],
        by rw [subtreeDist_node_right hT hv, hd, depth_node, max_eq_right (le_of_not_ge hlr)]⟩

/-- Logarithmic depth bound `T.depth ≤ 6 * Nat.clog 2 (#T.support)` for two-step balanced trees. -/
theorem IsTwoStepBalanced.depth_le_clog {T : BinaryPartitionTree V}
    (hT : T.IsPartition) (hbal : T.IsTwoStepBalanced) :
    T.depth ≤ 6 * Nat.clog 2 #T.support := by
  by_cases h1 : #T.support ≤ 1
  · cases T with
    | leaf _ => simp
    | node l r =>
      rw [hT.card_support_node] at h1; have := l.card_support_pos; have := r.card_support_pos; omega
  · push Not at h1; set m := Nat.clog 2 #T.support
    have hm_pos : 0 < m := Nat.clog_pos (by norm_num) h1
    have hcard_le : (#T.support : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) #T.support
    rcases exists_leaf_at_depth hT with ⟨v, hv, hdist⟩
    have hpow := hbal.card_support_le_pow hT hv
    rw [support_leaf, card_singleton, Nat.cast_one, hdist] at hpow
    have h43 : (4 / 3 : ℝ) ^ (T.depth / 2) ≤ (#T.support : ℝ) := by
      rw [show (4 / 3 : ℝ) ^ (T.depth / 2) = ((3 / 4 : ℝ) ^ (T.depth / 2))⁻¹ by
        rw [← inv_pow]; norm_num, inv_le_iff_one_le_mul₀ (by positivity)]
      simpa [mul_comm] using hpow
    have hlt : (2 : ℝ) ^ m < (4 / 3 : ℝ) ^ (3 * m) := by
      rw [pow_mul]; exact pow_lt_pow_left₀ (by norm_num) (by positivity) hm_pos.ne'
    have : T.depth / 2 < 3 * m := by
      by_contra hge; push Not at hge
      have := pow_le_pow_right₀ (a := (4 / 3 : ℝ)) (by norm_num) hge; linarith
    omega
end
end BinaryPartitionTree
end Finset
end

public section
namespace Finset
universe u
variable {V : Type u} [DecidableEq V]
namespace BinaryPartitionTree
private def forestWeight (ts : List (BinaryPartitionTree V)) : ℕ :=
  (ts.map fun t ↦ #t.support).sum
private def forestSupport (ts : List (BinaryPartitionTree V)) : Finset V :=
  ts.foldr (fun t acc ↦ t.support ∪ acc) ∅
private theorem mem_forestSupport {ts : List (BinaryPartitionTree V)} {v : V} :
    v ∈ forestSupport ts ↔ ∃ t ∈ ts, v ∈ t.support := by
  induction ts with
  | nil => simp [forestSupport]
  | cons t rest ih =>
    change v ∈ t.support ∪ forestSupport rest ↔ ∃ s ∈ t :: rest, v ∈ s.support; simp [ih]
private theorem card_forestSupport_of_pairwise {ts : List (BinaryPartitionTree V)}
    (hpw : ts.Pairwise fun a b ↦ Disjoint a.support b.support) :
    #(forestSupport ts) = forestWeight ts := by
  induction ts with
  | nil => simp [forestSupport, forestWeight]
  | cons t rest ih =>
    rw [List.pairwise_cons] at hpw
    have hd : Disjoint t.support (forestSupport rest) := Finset.disjoint_right.mpr fun _ hv ↦
      let ⟨s, hs, hvs⟩ := mem_forestSupport.mp hv; Finset.disjoint_right.mp (hpw.1 s hs) hvs
    change #(t.support ∪ forestSupport rest) = #t.support + forestWeight rest
    rw [Finset.card_union_of_disjoint hd, ih hpw.2]

private def splitBalancedAux (W acc : ℕ) :
    List (BinaryPartitionTree V) → List (BinaryPartitionTree V) × List (BinaryPartitionTree V)
  | [] => ([], [])
  | t :: rest => if W ≤ 4 * (acc + #t.support) then ([t], rest)
      else let p := splitBalancedAux W (acc + #t.support) rest; (t :: p.1, p.2)

private theorem splitBalanced_full_spec {ts : List (BinaryPartitionTree V)} (hne : ts ≠ [])
    (hlight : ∀ t ∈ ts, 4 * #t.support ≤ forestWeight ts) :
    let p := splitBalancedAux (forestWeight ts) 0 ts
    p.1 ++ p.2 = ts ∧ p.1 ≠ [] ∧ p.2 ≠ [] ∧ p.1.length < ts.length ∧ p.2.length < ts.length ∧
    4 * forestWeight p.1 ≤ 3 * forestWeight ts ∧ 4 * forestWeight p.2 ≤ 3 * forestWeight ts := by
  have haux : ∀ (W acc : ℕ) (xs : List (BinaryPartitionTree V)), 4 * acc < W →
      W ≤ 4 * (acc + forestWeight xs) → (∀ t ∈ xs, 4 * #t.support ≤ W) →
      let p := splitBalancedAux W acc xs
      p.1 ++ p.2 = xs ∧ p.1 ≠ [] ∧
      W ≤ 4 * (acc + forestWeight p.1) ∧ 4 * (acc + forestWeight p.1) < 2 * W := by
    intro W acc xs hacc htot hl; induction xs generalizing acc with
    | nil => simp only [forestWeight, List.map_nil, List.sum_nil, add_zero] at htot; omega
    | cons t rest ih =>
      simp only [splitBalancedAux]; split_ifs with hc
      · have := hl t (List.mem_cons_self ..)
        refine ⟨rfl, List.cons_ne_nil _ _, by simpa [forestWeight] using hc, ?_⟩
        change 4 * (acc + (#t.support + 0)) < 2 * W; omega
      · have htot' : W ≤ 4 * (acc + #t.support + forestWeight rest) := by
          change W ≤ 4 * (acc + (#t.support + forestWeight rest)) at htot; omega
        rcases ih (acc + #t.support) (by omega) htot'
          (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)) with ⟨happ, _, hlo, hhi⟩
        refine ⟨by simpa using congrArg (t :: ·) happ, List.cons_ne_nil _ _, ?_, ?_⟩
        · change W ≤ 4 * (acc + (#t.support + forestWeight _)); omega
        · change 4 * (acc + (#t.support + forestWeight _)) < 2 * W; omega
  have hWpos : 0 < forestWeight ts := by
    cases ts with
    | nil => exact (hne rfl).elim | cons t _ => exact Nat.add_pos_left t.card_support_pos _
  have hsp := haux (forestWeight ts) 0 ts (by omega) (by omega) hlight
  set p := splitBalancedAux (forestWeight ts) 0 ts
  have hlo : forestWeight ts ≤ 4 * forestWeight p.1 := by simpa using hsp.2.2.1
  have hhi : 4 * forestWeight p.1 < 2 * forestWeight ts := by simpa using hsp.2.2.2
  have hWsum : forestWeight p.1 + forestWeight p.2 = forestWeight ts := by
    simpa [forestWeight, List.map_append, List.sum_append] using congrArg forestWeight hsp.1
  have hp2_ne : p.2 ≠ [] := fun hnil ↦ by
    have : forestWeight p.2 = 0 := by simp [hnil, forestWeight]
    omega
  have happ := congrArg List.length hsp.1; rw [List.length_append] at happ
  have := List.length_pos_of_ne_nil hsp.2.1; have := List.length_pos_of_ne_nil hp2_ne
  exact ⟨hsp.1, hsp.2.1, hp2_ne, by omega, by omega, by omega, by omega⟩

private def splitForest (ts : List (BinaryPartitionTree V)) :
    List (BinaryPartitionTree V) × List (BinaryPartitionTree V) :=
  match ts.find? fun t ↦ decide (forestWeight ts < 4 * #t.support) with
  | some h => ([h], ts.erase h)
  | none => splitBalancedAux (forestWeight ts) 0 ts

private theorem splitForest_spec {t₁ t₂ : BinaryPartitionTree V}
    {rest : List (BinaryPartitionTree V)} :
    let ts := t₁ :: t₂ :: rest; let sp := splitForest ts
    (sp.1 ++ sp.2).Perm ts ∧ sp.1 ≠ [] ∧ sp.2 ≠ [] ∧
    sp.1.length < ts.length ∧ sp.2.length < ts.length ∧
    ((∃ h ∈ ts, sp.1 = [h]) ∨ 4 * forestWeight sp.1 ≤ 3 * forestWeight ts) ∧
    4 * forestWeight sp.2 ≤ 3 * forestWeight ts := by
  set ts := t₁ :: t₂ :: rest; dsimp only; rw [splitForest]
  cases hf : ts.find? (fun t ↦ decide (forestWeight ts < 4 * #t.support)) with
  | some h =>
    dsimp only
    have hm : h ∈ ts := List.mem_of_find?_eq_some hf
    have hgt : forestWeight ts < 4 * #h.support := of_decide_eq_true
      (List.find?_some (p := fun t : BinaryPartitionTree V ↦
        decide (forestWeight ts < 4 * #t.support)) hf)
    have hperm : ([h] ++ ts.erase h).Perm ts := (List.perm_cons_erase hm).symm
    have hlen : (ts.erase h).length + 1 = ts.length := by simpa using hperm.length_eq
    have hne2 : ts.erase h ≠ [] := fun hn ↦ by simp [ts, hn] at hlen
    have hW : #h.support + forestWeight (ts.erase h) = forestWeight ts := by
      simpa [forestWeight] using (hperm.map fun t ↦ #t.support).sum_eq
    exact ⟨hperm, List.cons_ne_nil _ _, hne2, by simp [ts], by omega, Or.inl ⟨h, hm, rfl⟩, by omega⟩
  | none =>
    dsimp only
    have hlight : ∀ t ∈ ts, 4 * #t.support ≤ forestWeight ts := fun t ht ↦ by
      simpa using List.find?_eq_none.mp hf t ht
    have hs := splitBalanced_full_spec (ts := ts) (by simp [ts]) hlight
    exact ⟨hs.1.symm ▸ List.Perm.refl _, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
      Or.inr hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩

private def mergeBalanced (ts : List (BinaryPartitionTree V)) (hne : ts ≠ []) :
    BinaryPartitionTree V :=
  match ts with
  | [] => (hne rfl).elim | [t] => t
  | t₁ :: t₂ :: rest =>
      have hs := splitForest_spec (t₁ := t₁) (t₂ := t₂) (rest := rest)
      have := hs.2.2.2.1; have := hs.2.2.2.2.1
      .node (mergeBalanced (splitForest (t₁ :: t₂ :: rest)).1 hs.2.1)
            (mergeBalanced (splitForest (t₁ :: t₂ :: rest)).2 hs.2.2.1)
termination_by ts.length

private theorem mergeBalanced_spec (ts : List (BinaryPartitionTree V)) (hne : ts ≠ []) :
    (mergeBalanced ts hne).support = forestSupport ts ∧
    (∀ t ∈ ts, t ∈ (mergeBalanced ts hne).subtrees) ∧
    (ts.Pairwise (fun a b ↦ Disjoint a.support b.support) →
      ((∀ t ∈ ts, t.IsPartition) → (mergeBalanced ts hne).IsPartition) ∧
      ((∀ t ∈ ts, t.IsTwoStepBalanced) → (∀ t ∈ ts, t.IsRootBalanced) →
        (mergeBalanced ts hne).IsTwoStepBalanced) ∧
      ((∀ t ∈ ts, 4 * #t.support ≤ 3 * forestWeight ts) →
        (mergeBalanced ts hne).IsRootBalanced)) := by
  have hgc_wt : ∀ {c a b : BinaryPartitionTree V} {W : ℕ}, 4 * #c.support ≤ 3 * W →
      c = node a b → 4 * #a.support ≤ 3 * W ∧ 4 * #b.support ≤ 3 * W := fun {c a b W} hc he ↦ by
    have : #a.support ≤ #c.support := he ▸ Finset.card_le_card subset_union_left
    have : #b.support ≤ #c.support := he ▸ Finset.card_le_card subset_union_right
    exact ⟨by omega, by omega⟩
  have hmb1 : ∀ (l : List (BinaryPartitionTree V)) (hl : l ≠ []) (h : BinaryPartitionTree V),
      l = [h] → mergeBalanced l hl = h := fun l hl h e ↦ by subst e; rw [mergeBalanced]
  match ts with
  | [] => exact (hne rfl).elim
  | [t] =>
    rw [hmb1 [t] hne t rfl]
    refine ⟨by simp [forestSupport], fun x hx ↦ (List.mem_singleton.mp hx) ▸ self_mem_subtrees _,
      fun _ ↦ ⟨fun hp ↦ hp t (by simp), fun hb _ ↦ hb t (by simp), fun hwb ↦ ?_⟩⟩
    have hw := hwb t (by simp); have hp := t.card_support_pos
    change 4 * #t.support ≤ 3 * (#t.support + 0) at hw; omega
  | t₁ :: t₂ :: rest =>
    set xs := t₁ :: t₂ :: rest; set sp := splitForest xs
    have hs := splitForest_spec (t₁ := t₁) (t₂ := t₂) (rest := rest)
    have hperm : (sp.1 ++ sp.2).Perm xs := hs.1
    have hp1 := hs.2.1; have hp2 := hs.2.2.1; have := hs.2.2.2.1; have := hs.2.2.2.2.1
    have ih1 := mergeBalanced_spec sp.1 hp1; have ih2 := mergeBalanced_spec sp.2 hp2
    rw [show mergeBalanced xs hne = node (mergeBalanced sp.1 hp1) (mergeBalanced sp.2 hp2) by
      rw [mergeBalanced]]
    have hsup : (node (mergeBalanced sp.1 hp1) (mergeBalanced sp.2 hp2)).support =
        forestSupport xs := by
      rw [support_node, ih1.1, ih2.1]; ext v
      simp only [mem_union, mem_forestSupport, ← hperm.mem_iff, List.mem_append]
      exact ⟨fun hv ↦ hv.elim (fun ⟨t, ht, hv⟩ ↦ ⟨t, Or.inl ht, hv⟩)
          fun ⟨t, ht, hv⟩ ↦ ⟨t, Or.inr ht, hv⟩,
        fun ⟨t, ht, hv⟩ ↦ ht.elim (fun h1 ↦ Or.inl ⟨t, h1, hv⟩) fun h2 ↦ Or.inr ⟨t, h2, hv⟩⟩
    refine ⟨hsup, fun x hx ↦ ?_, fun hpw ↦ ?_⟩
    · simp only [subtrees_node, mem_insert, mem_union]
      exact (List.mem_append.mp (hperm.mem_iff.mpr hx)).elim
        (Or.inr ∘ Or.inl ∘ ih1.2.1 x) (Or.inr ∘ Or.inr ∘ ih2.2.1 x)
    · have hpa := List.pairwise_append.mp
        (hperm.symm.pairwise_iff (fun {_ _} h ↦ h.symm) |>.mp hpw)
      have ih1p := ih1.2.2 hpa.1; have ih2p := ih2.2.2 hpa.2.1
      have hct : #(node (mergeBalanced sp.1 hp1) (mergeBalanced sp.2 hp2)).support =
          forestWeight xs := hsup ▸ card_forestSupport_of_pairwise hpw
      have hb2 : 4 * #(mergeBalanced sp.2 hp2).support ≤
          3 * #(node (mergeBalanced sp.1 hp1) (mergeBalanced sp.2 hp2)).support := by
        rw [hct, ih2.1, card_forestSupport_of_pairwise hpa.2.1]; exact hs.2.2.2.2.2.2
      have hm1 : ∀ {t}, t ∈ sp.1 → t ∈ xs := fun ht ↦ hperm.mem_iff.mp (List.mem_append_left _ ht)
      have hm2 : ∀ {t}, t ∈ sp.2 → t ∈ xs := fun ht ↦ hperm.mem_iff.mp (List.mem_append_right _ ht)
      refine ⟨fun hp ↦ ⟨by rw [ih1.1, ih2.1, Finset.disjoint_left]; intro v hv1 hv2
                           rcases mem_forestSupport.mp hv1 with ⟨a, ha, hva⟩
                           rcases mem_forestSupport.mp hv2 with ⟨b, hb, hvb⟩
                           exact Finset.disjoint_left.mp (hpa.2.2 a ha b hb) hva hvb,
          ih1p.1 fun t ht ↦ hp t (hm1 ht), ih2p.1 fun t ht ↦ hp t (hm2 ht)⟩,
        fun hb hr ↦ ⟨ih1p.2.1 (fun t ht ↦ hb t (hm1 ht)) (fun t ht ↦ hr t (hm1 ht)),
          ih2p.2.1 (fun t ht ↦ hb t (hm2 ht)) (fun t ht ↦ hr t (hm2 ht)),
          fun a b hl ↦ ?_, fun _ _ ↦ hgc_wt hb2⟩, fun hwb ↦ ⟨?_, hb2⟩⟩
      · rcases hs.2.2.2.2.2.1 with ⟨h, hm, heq⟩ | hw1
        · have heqh := hmb1 sp.1 hp1 h heq
          have hrb := hr h hm; rw [heqh] at hl; rw [hl, isRootBalanced_node] at hrb
          have hle : #(node a b).support ≤
              #(node (mergeBalanced sp.1 hp1) (mergeBalanced sp.2 hp2)).support :=
            (heqh.trans hl) ▸ Finset.card_le_card subset_union_left
          exact ⟨by omega, by omega⟩
        · refine hgc_wt (by rw [hct, ih1.1, card_forestSupport_of_pairwise hpa.1]; exact hw1) hl
      · rcases hs.2.2.2.2.2.1 with ⟨h, hm, heq⟩ | hw1
        · rw [hct, hmb1 sp.1 hp1 h heq]; exact hwb h hm
        · rw [hct, ih1.1, card_forestSupport_of_pairwise hpa.1]; exact hw1
termination_by ts.length

/-- Construct a hierarchical, two-step balanced binary partition tree on any nonempty `Finset V`. -/
noncomputable def ofFinset (S : Finset V) (hS : S.Nonempty) : BinaryPartitionTree V :=
  mergeBalanced (S.toList.map BinaryPartitionTree.leaf) (fun hnil ↦ by
    rcases hS with ⟨v, hv⟩; have := Finset.mem_toList.mpr hv
    simp only [List.map_eq_nil_iff] at hnil; simp [hnil] at this)
/-- `ofFinset S hS` has support equal to `S`. -/
theorem support_ofFinset (S : Finset V) (hS : S.Nonempty) : (ofFinset S hS).support = S := by
  rw [ofFinset, (mergeBalanced_spec _ _).1]; ext v; simp [mem_forestSupport, Finset.mem_toList]
/-- `ofFinset S hS` is a hierarchical partition. -/
theorem isPartition_ofFinset (S : Finset V) (hS : S.Nonempty) : (ofFinset S hS).IsPartition :=
  ((mergeBalanced_spec _ _).2.2
    (List.pairwise_map.mpr (S.nodup_toList.imp fun h ↦ Finset.disjoint_singleton.mpr h))).1
    (by simp)
/-- `ofFinset S hS` is unconditionally two-step balanced. -/
theorem isTwoStepBalanced_ofFinset (S : Finset V) (hS : S.Nonempty) :
    (ofFinset S hS).IsTwoStepBalanced :=
  ((mergeBalanced_spec _ _).2.2
    (List.pairwise_map.mpr (S.nodup_toList.imp fun h ↦ Finset.disjoint_singleton.mpr h))).2.1
    (by simp) (by simp)
end BinaryPartitionTree

namespace RootedPartitionTree
/-- Weight-balanced binarization of a hierarchical rooted partition tree. -/
def binarize (R : RootedPartitionTree V) (hR : R.IsPartition) : BinaryPartitionTree V :=
  match R with
  | .leaf v => .leaf v
  | .branch cs => BinaryPartitionTree.mergeBalanced
      (cs.attach.map fun c ↦ c.val.binarize ((isPartition_branch_iff.mp hR).2.2 c.val c.property))
      (fun hnil ↦ (isPartition_branch_iff.mp hR).1
        (List.attach_eq_nil_iff.mp (List.map_eq_nil_iff.mp hnil)))
termination_by sizeOf R
decreasing_by have := List.sizeOf_lt_of_mem c.property; simp_wf; omega

private theorem binarize_spec (R : RootedPartitionTree V) (hR : R.IsPartition) :
    (R.binarize hR).support = R.support ∧ (R.binarize hR).IsPartition ∧
    R.clusters ⊆ (R.binarize hR).clusters ∧
    (R.IsWellBalanced → (R.binarize hR).IsTwoStepBalanced ∧ (R.binarize hR).IsRootBalanced) := by
  match R with
  | .leaf _ => exact ⟨by simp [binarize], by simp [binarize],
      by simp [binarize, BinaryPartitionTree.clusters], fun _ ↦ by simp [binarize]⟩
  | .branch cs =>
    have hbr := isPartition_branch_iff.mp hR
    have hrec : ∀ c : {x // x ∈ cs},
        let T := c.val.binarize (hbr.2.2 c.val c.property)
        T.support = c.val.support ∧ T.IsPartition ∧ c.val.clusters ⊆ T.clusters ∧
        (c.val.IsWellBalanced → T.IsTwoStepBalanced ∧ T.IsRootBalanced) := fun c ↦ by
      have := List.sizeOf_lt_of_mem c.property; exact binarize_spec c.val (hbr.2.2 c.val c.property)
    let ts := cs.attach.map fun c ↦ c.val.binarize (hbr.2.2 c.val c.property)
    have hts : ts ≠ [] := fun h ↦ hbr.1 (List.attach_eq_nil_iff.mp (List.map_eq_nil_iff.mp h))
    have hms := BinaryPartitionTree.mergeBalanced_spec ts hts
    have hsup : (BinaryPartitionTree.mergeBalanced ts hts).support = (branch cs).support := by
      rw [hms.1]; ext v; rw [BinaryPartitionTree.mem_forestSupport, mem_support_branch_iff]
      exact ⟨fun ⟨_, ht, hv⟩ ↦ by
          rcases List.mem_map.mp ht with ⟨c, _, rfl⟩; exact ⟨c.val, c.property, (hrec c).1 ▸ hv⟩,
        fun ⟨c, hc, hv⟩ ↦ ⟨_, List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩,
          (hrec ⟨c, hc⟩).1.symm ▸ hv⟩⟩
    have hpw : ts.Pairwise fun a b ↦ Disjoint a.support b.support := by
      rw [List.pairwise_map]
      have hpa : (cs.attach.map Subtype.val).Pairwise fun a b ↦ Disjoint a.support b.support := by
        simpa using hbr.2.1
      exact (List.pairwise_map.mp hpa).imp fun {a b} hab ↦ (hrec a).1 ▸ (hrec b).1 ▸ hab
    rw [show (branch cs).binarize hR = BinaryPartitionTree.mergeBalanced ts hts by rw [binarize]]
    refine ⟨hsup, (hms.2.2 hpw).1 fun _ ht ↦ by
        rcases List.mem_map.mp ht with ⟨c, _, rfl⟩; exact (hrec c).2.1,
      fun S hS ↦ ?_, fun hwb ↦ ?_⟩
    · rcases mem_clusters_branch_iff.mp hS with rfl | ⟨c, hc, hSc⟩
      · exact hsup ▸ (BinaryPartitionTree.mergeBalanced ts hts).support_mem_clusters
      · rcases Finset.mem_image.mp ((hrec ⟨c, hc⟩).2.2.1 hSc) with ⟨t, ht, rfl⟩
        exact Finset.mem_image_of_mem _ (BinaryPartitionTree.mem_subtrees_trans
          (hms.2.1 _ (List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩)) ht)
    · rw [isWellBalanced_branch_iff] at hwb
      have hcard : #(branch cs).support = BinaryPartitionTree.forestWeight ts := by
        rw [← hsup, hms.1]; exact BinaryPartitionTree.card_forestSupport_of_pairwise hpw
      exact ⟨(hms.2.2 hpw).2.1
          (fun _ ht ↦ by rcases List.mem_map.mp ht with ⟨c, _, rfl⟩
                         exact ((hrec c).2.2.2 (hwb.2 c.val c.property)).1)
          (fun _ ht ↦ by rcases List.mem_map.mp ht with ⟨c, _, rfl⟩
                         exact ((hrec c).2.2.2 (hwb.2 c.val c.property)).2),
        (hms.2.2 hpw).2.2 fun _ ht ↦ by
          rcases List.mem_map.mp ht with ⟨c, _, rfl⟩
          rw [(hrec c).1, ← hcard]; exact hwb.1 c.val c.property⟩
termination_by sizeOf R

/-- Binarization preserves the root support of `R`. -/
theorem support_binarize (R : RootedPartitionTree V) (hR : R.IsPartition) :
    (R.binarize hR).support = R.support := (binarize_spec R hR).1
/-- Binarization produces a hierarchical binary partition tree. -/
theorem isPartition_binarize (R : RootedPartitionTree V) (hR : R.IsPartition) :
    (R.binarize hR).IsPartition := (binarize_spec R hR).2.1
/-- Every cluster of `R` is preserved as a cluster of `R.binarize hR`. -/
theorem clusters_subset_binarize (R : RootedPartitionTree V) (hR : R.IsPartition) :
    R.clusters ⊆ (R.binarize hR).clusters := (binarize_spec R hR).2.2.1
/-- Binarizing a `3/4`-well-balanced rooted tree yields a two-step balanced binary tree. -/
theorem isTwoStepBalanced_binarize (R : RootedPartitionTree V) (hR : R.IsPartition)
    (hwb : R.IsWellBalanced) : (R.binarize hR).IsTwoStepBalanced :=
  ((binarize_spec R hR).2.2.2 hwb).1
end RootedPartitionTree
end Finset
end

@[expose] public section
namespace Finset
universe u
variable {V : Type u}

/-! ### Subset Averages and Leaf-to-Root Telescoping -/

/-- Arithmetic average of a real-valued function `f` over a finite subset `S`. -/
noncomputable def subsetAvg (f : V → ℝ) (S : Finset V) : ℝ := (∑ v ∈ S, f v) / (#S : ℝ)
theorem subsetAvg_def (f : V → ℝ) (S : Finset V) :
    subsetAvg f S = (∑ v ∈ S, f v) / (#S : ℝ) := rfl
@[simp] theorem subsetAvg_singleton (f : V → ℝ) (v : V) : subsetAvg f {v} = f v := by
  simp [subsetAvg]

section
variable [DecidableEq V]
/-- Identity relating `subsetAvg f A - subsetAvg f (A ∪ B)` to `subsetAvg f A - subsetAvg f B`. -/
theorem subsetAvg_sub_subsetAvg_union_left (f : V → ℝ) {A B : Finset V}
    (hAB : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty) :
    subsetAvg f A - subsetAvg f (A ∪ B) =
      (#B : ℝ) / (#(A ∪ B) : ℝ) * (subsetAvg f A - subsetAvg f B) := by
  have ha : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hb : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  have hab : (#(A ∪ B) : ℝ) = (#A : ℝ) + (#B : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hAB
  simp only [subsetAvg_def, Finset.sum_union hAB, hab]; field_simp; ring

/-- Left child-to-parent average deviation is bounded by the sibling-average discrepancy. -/
theorem abs_subsetAvg_sub_union_left_le (f : V → ℝ) {A B : Finset V}
    (hAB : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty) :
    |subsetAvg f A - subsetAvg f (A ∪ B)| ≤ |subsetAvg f A - subsetAvg f B| := by
  rw [subsetAvg_sub_subsetAvg_union_left f hAB hA hB, abs_mul]
  have hab : (#(A ∪ B) : ℝ) = (#A : ℝ) + (#B : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hAB
  have ha : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hb : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hB)
  have hfrac : |(#B : ℝ) / (#(A ∪ B) : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by linarith)]; linarith
  simpa using mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)

/-- Right child-to-parent average deviation is bounded by the sibling-average discrepancy. -/
theorem abs_subsetAvg_sub_union_right_le (f : V → ℝ) {A B : Finset V}
    (hAB : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty) :
    |subsetAvg f B - subsetAvg f (A ∪ B)| ≤ |subsetAvg f A - subsetAvg f B| := by
  rw [Finset.union_comm, abs_sub_comm (subsetAvg f A)]
  exact abs_subsetAvg_sub_union_left_le f hAB.symm hB hA

namespace BinaryPartitionTree
/-- Maximum absolute sibling-average discrepancy over all internal nodes of `T` (`0` on a leaf). -/
noncomputable def maxSiblingDiff (T : BinaryPartitionTree V) (f : V → ℝ) : ℝ :=
  T.internals.fold max 0 fun i ↦ |subsetAvg f i.leftSupport - subsetAvg f i.rightSupport|
theorem maxSiblingDiff_def (T : BinaryPartitionTree V) (f : V → ℝ) :
    T.maxSiblingDiff f = T.internals.fold max 0 fun i ↦
      |subsetAvg f i.leftSupport - subsetAvg f i.rightSupport| := rfl
/-- `maxSiblingDiff` is always nonnegative. -/
theorem maxSiblingDiff_nonneg (T : BinaryPartitionTree V) (f : V → ℝ) : 0 ≤ T.maxSiblingDiff f := by
  rw [maxSiblingDiff_def, Finset.le_fold_max]; exact Or.inl le_rfl
/-- Every internal node's sibling-average discrepancy is bounded by `T.maxSiblingDiff f`. -/
theorem abs_sibling_sub_le_maxSiblingDiff {T i : BinaryPartitionTree V} (f : V → ℝ)
    (hi : i ∈ T.internals) :
    |subsetAvg f i.leftSupport - subsetAvg f i.rightSupport| ≤ T.maxSiblingDiff f := by
  rw [maxSiblingDiff_def, Finset.le_fold_max]; exact Or.inr ⟨i, hi, le_rfl⟩

/-- Telescoping bound along the root-to-leaf ancestor chain of `v ∈ T.support`. -/
theorem IsPartition.abs_sub_subsetAvg_le_sum {T : BinaryPartitionTree V} (hT : T.IsPartition)
    (f : V → ℝ) {v : V} (hv : v ∈ T.support) :
    |f v - subsetAvg f T.support| ≤
      ∑ i ∈ T.internals.filter (fun i ↦ v ∈ i.support),
        |subsetAvg f i.leftSupport - subsetAvg f i.rightSupport| := by
  induction T with
  | leaf _ => simp only [support_leaf, mem_singleton] at hv; subst hv; simp
  | node l r ihl ihr =>
    have hnc := not_mem_subtrees_children hT
    have htri : ∀ c : Finset V, |f v - subsetAvg f (l.support ∪ r.support)| ≤
        |f v - subsetAvg f c| + |subsetAvg f c - subsetAvg f (l.support ∪ r.support)| := fun c ↦ by
      simpa [sub_add_sub_cancel] using abs_add_le (f v - subsetAvg f c)
        (subsetAvg f c - subsetAvg f (l.support ∪ r.support))
    simp only [support_node, mem_union] at hv; rcases hv with hvl | hvr
    · have hf := (filter_internals_node (P := fun i : BinaryPartitionTree V ↦ v ∈ i.support)
        (mem_union_left _ hvl)).1 fun i hi hvi ↦ Finset.disjoint_left.mp hT.1 hvl
          (mem_subtrees_support_subset (r.internals_subset_subtrees hi) hvi)
      rw [hf, Finset.sum_insert (fun hm ↦ hnc.1 (l.internals_subset_subtrees
          (Finset.mem_filter.mp hm).1)), add_comm]
      exact (htri l.support).trans (add_le_add (ihl hT.2.1 hvl)
        (abs_subsetAvg_sub_union_left_le f hT.1 l.support_nonempty r.support_nonempty))
    · have hf := (filter_internals_node (P := fun i : BinaryPartitionTree V ↦ v ∈ i.support)
        (mem_union_right _ hvr)).2 fun i hi hvi ↦ Finset.disjoint_right.mp hT.1 hvr
          (mem_subtrees_support_subset (l.internals_subset_subtrees hi) hvi)
      rw [hf, Finset.sum_insert (fun hm ↦ hnc.2 (r.internals_subset_subtrees
          (Finset.mem_filter.mp hm).1)), add_comm]
      exact (htri r.support).trans (add_le_add (ihr hT.2.2 hvr)
        (abs_subsetAvg_sub_union_right_le f hT.1 l.support_nonempty r.support_nonempty))

/-- Leaf-to-root deviation bound in terms of tree depth and `maxSiblingDiff`. -/
theorem IsPartition.abs_sub_subsetAvg_le_depth_mul {T : BinaryPartitionTree V} (hT : T.IsPartition)
    (f : V → ℝ) {v : V} (hv : v ∈ T.support) :
    |f v - subsetAvg f T.support| ≤ (T.depth : ℝ) * T.maxSiblingDiff f := by
  have hle := Finset.sum_le_sum (s := T.internals.filter fun i ↦ v ∈ i.support)
    fun i hi ↦ abs_sibling_sub_le_maxSiblingDiff f (Finset.mem_filter.mp hi).1
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  have hcard : (#(T.internals.filter fun i ↦ v ∈ i.support) : ℝ) ≤ (T.depth : ℝ) := by
    exact_mod_cast card_internals_mem_support_le_depth hT v
  exact (hT.abs_sub_subsetAvg_le_sum f hv).trans
    (hle.trans (mul_le_mul_of_nonneg_right hcard (T.maxSiblingDiff_nonneg f)))

/-- Pairwise vertex deviation bound via triangle inequality through the root average. -/
theorem IsPartition.abs_sub_le_two_mul_depth_mul {T : BinaryPartitionTree V} (hT : T.IsPartition)
    (f : V → ℝ) {u v : V} (hu : u ∈ T.support) (hv : v ∈ T.support) :
    |f u - f v| ≤ 2 * (T.depth : ℝ) * T.maxSiblingDiff f := by
  have htri : |f u - f v| ≤ |f u - subsetAvg f T.support| + |f v - subsetAvg f T.support| := by
    rw [abs_sub_comm (f v)]
    simpa [sub_add_sub_cancel] using abs_add_le (f u - subsetAvg f T.support)
      (subsetAvg f T.support - f v)
  have := hT.abs_sub_subsetAvg_le_depth_mul f hu
  have := hT.abs_sub_subsetAvg_le_depth_mul f hv; linarith

/-! ### Haar Orthogonal Tree Demands -/

/-- Pairwise Haar demand routing `α / (#i.leftSupport * #i.rightSupport)` from left to right. -/
noncomputable def haarPairDemand (i : BinaryPartitionTree V) (α : ℝ) (u v : V) : ℝ :=
  if u ∈ i.leftSupport ∧ v ∈ i.rightSupport then
    α / ((#i.leftSupport : ℝ) * (#i.rightSupport : ℝ)) else 0
theorem haarPairDemand_def (i : BinaryPartitionTree V) (α : ℝ) (u v : V) :
    i.haarPairDemand α u v = if u ∈ i.leftSupport ∧ v ∈ i.rightSupport then
      α / ((#i.leftSupport : ℝ) * (#i.rightSupport : ℝ)) else 0 := rfl
/-- `haarPairDemand` is nonnegative whenever `0 ≤ α`. -/
theorem haarPairDemand_nonneg (i : BinaryPartitionTree V) {α : ℝ} (hα : 0 ≤ α) (u v : V) :
    0 ≤ i.haarPairDemand α u v := by rw [haarPairDemand]; split_ifs <;> positivity
/-- Signed Haar vertex demand (`-α / #L` on `L`, `+α / #R` on `R`, `0` outside `i.support`). -/
noncomputable def haarDemand (i : BinaryPartitionTree V) (α : ℝ) (z : V) : ℝ :=
  if z ∈ i.leftSupport then -α / (#i.leftSupport : ℝ)
  else if z ∈ i.rightSupport then α / (#i.rightSupport : ℝ) else 0
theorem haarDemand_def (i : BinaryPartitionTree V) (α : ℝ) (z : V) :
    i.haarDemand α z = if z ∈ i.leftSupport then -α / (#i.leftSupport : ℝ)
      else if z ∈ i.rightSupport then α / (#i.rightSupport : ℝ) else 0 := rfl

private theorem haarDemand_of_mem_left {i : BinaryPartitionTree V} {α : ℝ} {z : V}
    (hz : z ∈ i.leftSupport) : i.haarDemand α z = -α / (#i.leftSupport : ℝ) := by
  simp [haarDemand, hz]
private theorem haarDemand_of_mem_right {i : BinaryPartitionTree V} (hi : i.IsPartition) {α : ℝ}
    {z : V} (hz : z ∈ i.rightSupport) : i.haarDemand α z = α / (#i.rightSupport : ℝ) := by
  cases i with
  | leaf _ => simp at hz
  | node _ _ =>
    simp only [rightSupport_node] at hz; simp [haarDemand, Finset.disjoint_right.mp hi.1 hz, hz]
private theorem haarDemand_of_not_mem_support {i : BinaryPartitionTree V} {α : ℝ} {z : V}
    (hz : z ∉ i.support) : i.haarDemand α z = 0 := by
  cases i with
  | leaf _ => simp [haarDemand]
  | node _ _ => simp only [support_node, mem_union, not_or] at hz; simp [haarDemand, hz.1, hz.2]

/-- Net flow entering `z` from `haarPairDemand` equals `haarDemand`. -/
theorem sum_haarPairDemand_net_eq_haarDemand {i : BinaryPartitionTree V} (hi : i.IsPartition)
    (hint : i.isInternal) {S : Finset V} (hS : i.support ⊆ S) (α : ℝ) (z : V) :
    (∑ u ∈ S, i.haarPairDemand α u z) - (∑ v ∈ S, i.haarPairDemand α z v) = i.haarDemand α z := by
  cases i with
  | leaf _ => exact hint.elim
  | node l r =>
    have : (#l.support : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.card_support_pos.ne'
    have : (#r.support : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.card_support_pos.ne'
    by_cases hzl : z ∈ l.support
    · have hzr := Finset.disjoint_left.mp hi.1 hzl
      rw [Finset.sum_eq_zero fun _ _ ↦ by simp [haarPairDemand, hzr],
        ← Finset.sum_subset (subset_union_right.trans hS)
          (fun _ _ hv ↦ by simp [haarPairDemand, hv]),
        Finset.sum_congr rfl fun v hv ↦ show (node l r).haarPairDemand α z v =
          α / ((#l.support : ℝ) * (#r.support : ℝ)) by simp [haarPairDemand, hzl, hv],
        Finset.sum_const, nsmul_eq_mul, haarDemand_of_mem_left hzl, leftSupport_node]
      field_simp; ring
    · by_cases hzr : z ∈ r.support
      · rw [← Finset.sum_subset (subset_union_left.trans hS)
          (fun _ _ hu ↦ by simp [haarPairDemand, hu]),
          Finset.sum_congr rfl fun u hu ↦ show (node l r).haarPairDemand α u z =
            α / ((#l.support : ℝ) * (#r.support : ℝ)) by simp [haarPairDemand, hu, hzr],
          Finset.sum_const, nsmul_eq_mul,
          Finset.sum_eq_zero fun _ _ ↦ by simp [haarPairDemand, hzl],
          haarDemand_of_mem_right hi hzr, rightSupport_node]
        field_simp; ring
      · rw [Finset.sum_eq_zero fun _ _ ↦ by simp [haarPairDemand, hzr],
          Finset.sum_eq_zero fun _ _ ↦ by simp [haarPairDemand, hzl],
          sub_zero, haarDemand_of_not_mem_support (by simp [hzl, hzr])]

private theorem sum_haarDemand_of_subset_left {i : BinaryPartitionTree V} {S : Finset V}
    (hS : S ⊆ i.leftSupport) (α : ℝ) :
    ∑ z ∈ S, i.haarDemand α z = -α * (#S : ℝ) / (#i.leftSupport : ℝ) := by
  rw [Finset.sum_congr rfl fun z hz ↦ haarDemand_of_mem_left (hS hz)]
  simp only [Finset.sum_const, nsmul_eq_mul]; ring
private theorem sum_haarDemand_of_subset_right {i : BinaryPartitionTree V} (hi : i.IsPartition)
    {S : Finset V} (hS : S ⊆ i.rightSupport) (α : ℝ) :
    ∑ z ∈ S, i.haarDemand α z = α * (#S : ℝ) / (#i.rightSupport : ℝ) := by
  rw [Finset.sum_congr rfl fun z hz ↦ haarDemand_of_mem_right hi (hS hz)]
  simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- Total Haar demand on `i.leftSupport` equals `-α`. -/
theorem sum_haarDemand_left {i : BinaryPartitionTree V} (hint : i.isInternal) (α : ℝ) :
    ∑ z ∈ i.leftSupport, i.haarDemand α z = -α := by
  cases i with
  | leaf _ => exact hint.elim
  | node l _ =>
    have : (#l.support : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.card_support_pos.ne'
    rw [sum_haarDemand_of_subset_left Subset.rfl α, leftSupport_node]; field_simp
/-- Total Haar demand on `i.rightSupport` equals `α`. -/
theorem sum_haarDemand_right {i : BinaryPartitionTree V} (hi : i.IsPartition) (hint : i.isInternal)
    (α : ℝ) : ∑ z ∈ i.rightSupport, i.haarDemand α z = α := by
  cases i with
  | leaf _ => exact hint.elim
  | node _ r =>
    have : (#r.support : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.card_support_pos.ne'
    rw [sum_haarDemand_of_subset_right hi Subset.rfl α, rightSupport_node]; field_simp
/-- Every Haar demand has zero total sum on its own support `i.support`. -/
theorem sum_haarDemand_support {i : BinaryPartitionTree V} (hi : i.IsPartition) (α : ℝ) :
    ∑ z ∈ i.support, i.haarDemand α z = 0 := by
  cases i with
  | leaf _ => simp [haarDemand]
  | node l r =>
    rw [support_node, Finset.sum_union hi.1]
    have h1 := sum_haarDemand_left (i := node l r) trivial α
    have h2 := sum_haarDemand_right (i := node l r) hi trivial α
    simp only [leftSupport_node, rightSupport_node] at h1 h2; linarith
/-- Every Haar demand sums to `0` on any superset `S ⊇ i.support`. -/
theorem sum_haarDemand_eq_zero {i : BinaryPartitionTree V} (hi : i.IsPartition) {S : Finset V}
    (hS : i.support ⊆ S) (α : ℝ) : ∑ z ∈ S, i.haarDemand α z = 0 := by
  rw [← Finset.sum_subset hS fun _ _ hz ↦ haarDemand_of_not_mem_support hz]
  exact sum_haarDemand_support hi α

/-- Haar orthogonality: distinct internal nodes `i ≠ j` have zero sibling-average cross-pairing. -/
theorem IsPartition.haarDemand_orthogonal {T i j : BinaryPartitionTree V} (hT : T.IsPartition)
    (hi : i ∈ T.internals) (hj : j ∈ T.internals) (hne : i ≠ j) (α : ℝ) :
    subsetAvg (i.haarDemand α) j.leftSupport - subsetAvg (i.haarDemand α) j.rightSupport = 0 := by
  have hi_sub := T.internals_subset_subtrees hi; have hj_sub := T.internals_subset_subtrees hj
  have hi_part := hT.mem_subtrees_isPartition hi_sub
  have hj_part := hT.mem_subtrees_isPartition hj_sub
  cases j with
  | leaf _ => exact (mem_internals_isInternal hj).elim
  | node lj rj =>
    have hz_disj : ∀ A : Finset V, Disjoint i.support A → ∑ z ∈ A, i.haarDemand α z = 0 :=
      fun A hd ↦ Finset.sum_eq_zero fun _ hz ↦
        haarDemand_of_not_mem_support (Finset.disjoint_right.mp hd hz)
    simp only [leftSupport_node, rightSupport_node]
    rcases hT.subtrees_dichotomy hi_sub hj_sub with h | h | hdisj
    · simp only [subtrees_node, mem_insert, mem_union] at h; rcases h with rfl | h | h
      · exact (hne rfl).elim
      · simp [subsetAvg_def, sum_haarDemand_eq_zero hi_part (mem_subtrees_support_subset h) α,
          hz_disj _ (hj_part.1.mono_left (mem_subtrees_support_subset h))]
      · simp [subsetAvg_def, sum_haarDemand_eq_zero hi_part (mem_subtrees_support_subset h) α,
          hz_disj _ (hj_part.1.symm.mono_left (mem_subtrees_support_subset h))]
    · cases i with
      | leaf _ => exact (mem_internals_isInternal hi).elim
      | node li ri =>
        have : (#lj.support : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr lj.card_support_pos.ne'
        have : (#rj.support : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr rj.card_support_pos.ne'
        simp only [subtrees_node, mem_insert, mem_union] at h; rcases h with hji | h | h
        · exact (hne hji.symm).elim
        · have hs := mem_subtrees_support_subset h
          simp only [subsetAvg_def, sum_haarDemand_of_subset_left (i := node li ri)
            (subset_union_left.trans hs) α, sum_haarDemand_of_subset_left (i := node li ri)
            (subset_union_right.trans hs) α, leftSupport_node]; field_simp; ring
        · have hs := mem_subtrees_support_subset h
          simp only [subsetAvg_def, sum_haarDemand_of_subset_right (i := node li ri) hi_part
            (subset_union_left.trans hs) α, sum_haarDemand_of_subset_right (i := node li ri) hi_part
            (subset_union_right.trans hs) α, rightSupport_node]; field_simp; ring
    · simp [subsetAvg_def, hz_disj _ (hdisj.mono_right subset_union_left),
        hz_disj _ (hdisj.mono_right subset_union_right)]

/-- Self-diagonal sibling-average difference `-α * (1 / #i.leftSupport + 1 / #i.rightSupport)`. -/
theorem IsPartition.haarDemand_self {i : BinaryPartitionTree V} (hi : i.IsPartition)
    (hint : i.isInternal) (α : ℝ) :
    subsetAvg (i.haarDemand α) i.leftSupport - subsetAvg (i.haarDemand α) i.rightSupport =
      -α * (1 / (#i.leftSupport : ℝ) + 1 / (#i.rightSupport : ℝ)) := by
  simp only [subsetAvg_def, sum_haarDemand_left hint α, sum_haarDemand_right hi hint α]; ring

private theorem sum_geom_three_fourths_half_le (N : ℕ) :
    ∑ m ∈ Finset.range N, (3 / 4 : ℝ) ^ (m / 2) ≤ 8 := by
  have heven : ∀ K : ℕ, ∑ m ∈ Finset.range (2 * K), (3 / 4 : ℝ) ^ (m / 2) =
      8 * (1 - (3 / 4 : ℝ) ^ K) := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        show (2 * K) / 2 = K by omega, show (2 * K + 1) / 2 = K by omega, pow_succ]; ring
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.range N)
    (t := Finset.range (2 * N)) (f := fun m ↦ (3 / 4 : ℝ) ^ (m / 2)) (Finset.range_mono (by omega))
    fun _ _ _ ↦ by positivity
  have : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ N := by positivity
  linarith [heven N]

/-- Total absolute Haar demand across all internal nodes of `T` on any subtree `s` is `≤ 8 * α`. -/
theorem IsTwoStepBalanced.sum_abs_sum_haarDemand_le {T s : BinaryPartitionTree V}
    (hT : T.IsPartition) (hbal : T.IsTwoStepBalanced) (hs : s ∈ T.subtrees) {α : ℝ} (hα : 0 ≤ α) :
    ∑ i ∈ T.internals, |∑ z ∈ s.support, i.haarDemand α z| ≤ 8 * α := by
  have hzero : ∀ i ∈ T.internals, i ∉ T.internals.filter (fun i ↦ s ∈ i.subtrees ∧ s ≠ i) →
      |∑ z ∈ s.support, i.haarDemand α z| = 0 := fun i hi hnot ↦ by
    have hi_sub := T.internals_subset_subtrees hi
    have hi_part := hT.mem_subtrees_isPartition hi_sub
    suffices ∑ z ∈ s.support, i.haarDemand α z = 0 by rw [this, abs_zero]
    rcases hT.subtrees_dichotomy hi_sub hs with h | h | hdisj
    · exact sum_haarDemand_eq_zero hi_part (mem_subtrees_support_subset h) α
    · exact (by by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hi, h, hne⟩) : s = i) ▸
        sum_haarDemand_support hi_part α
    · exact Finset.sum_eq_zero fun _ hz ↦
        haarDemand_of_not_mem_support (Finset.disjoint_right.mp hdisj hz)
  have hpoint : ∀ i ∈ T.internals.filter (fun i ↦ s ∈ i.subtrees ∧ s ≠ i),
      |∑ z ∈ s.support, i.haarDemand α z| ≤ α * (3 / 4 : ℝ) ^ ((i.subtreeDist s - 1) / 2) := by
    intro i hi; rcases Finset.mem_filter.mp hi with ⟨hi_int, hs_i, hs_ne⟩
    have hi_sub := T.internals_subset_subtrees hi_int
    have hi_part := hT.mem_subtrees_isPartition hi_sub; have hi_bal := hbal.mem_subtrees hi_sub
    cases i with
    | leaf _ => exact (mem_internals_isInternal hi_int).elim
    | node li ri =>
      simp only [subtrees_node, mem_insert, mem_union] at hs_i; rcases hs_i with rfl | hsl | hsr
      · exact (hs_ne rfl).elim
      · rw [sum_haarDemand_of_subset_left (i := node li ri) (mem_subtrees_support_subset hsl) α,
          leftSupport_node, subtreeDist_node_left hi_part hsl, Nat.add_sub_cancel,
          neg_mul, neg_div, abs_neg, abs_of_nonneg (by positivity), mul_div_assoc]
        gcongr; exact (div_le_iff₀ (Nat.cast_pos.mpr li.card_support_pos)).mpr
          (hi_bal.1.card_support_le_pow hi_part.2.1 hsl)
      · rw [sum_haarDemand_of_subset_right (i := node li ri) hi_part
          (mem_subtrees_support_subset hsr) α, rightSupport_node,
          subtreeDist_node_right hi_part hsr, Nat.add_sub_cancel,
          abs_of_nonneg (by positivity), mul_div_assoc]
        gcongr; exact (div_le_iff₀ (Nat.cast_pos.mpr ri.card_support_pos)).mpr
          (hi_bal.2.1.card_support_le_pow hi_part.2.2 hsr)
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
  have hle := Finset.sum_le_sum hpoint
  rw [sum_strictAncestors_subtreeDist hT hs fun d ↦ α * (3 / 4 : ℝ) ^ ((d - 1) / 2)] at hle
  simp only [Nat.add_sub_cancel, ← Finset.mul_sum] at hle
  have := sum_geom_three_fourths_half_le (T.subtreeDist s); nlinarith

/-- Cut-crossing identity equating pairwise Haar demand across `(s.support, U \ s.support)` to
`|∑ z ∈ s.support, i.haarDemand α z|`. -/
theorem IsPartition.sum_cut_haarPairDemand_eq_abs {T i s : BinaryPartitionTree V}
    (hT : T.IsPartition) (hi : i ∈ T.internals) (hs : s ∈ T.subtrees) {U : Finset V}
    (hU : T.support ⊆ U) {α : ℝ} (hα : 0 ≤ α) :
    (∑ u ∈ s.support, ∑ v ∈ U \ s.support, i.haarPairDemand α u v) +
    (∑ u ∈ U \ s.support, ∑ v ∈ s.support, i.haarPairDemand α u v) =
      |∑ z ∈ s.support, i.haarDemand α z| := by
  have hi_sub := T.internals_subset_subtrees hi; have hi_part := hT.mem_subtrees_isPartition hi_sub
  have hs_U := (mem_subtrees_support_subset hs).trans hU
  have hsplit : ∀ f : V → ℝ, ∑ x ∈ U, f x = ∑ x ∈ s.support, f x + ∑ x ∈ U \ s.support, f x :=
    fun f ↦ by rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hs_U]
  have hsum : (∑ u ∈ s.support, ∑ v ∈ U \ s.support, i.haarPairDemand α u v) -
      (∑ u ∈ U \ s.support, ∑ v ∈ s.support, i.haarPairDemand α u v) =
      -∑ z ∈ s.support, i.haarDemand α z := by
    have hnet := Finset.sum_congr (s₁ := s.support) rfl fun z _ ↦
      (sum_haarPairDemand_net_eq_haarDemand hi_part (mem_internals_isInternal hi)
        ((mem_subtrees_support_subset hi_sub).trans hU) α z).symm
    rw [hnet, Finset.sum_sub_distrib]
    have hA : ∑ z ∈ s.support, ∑ u ∈ U, i.haarPairDemand α u z =
        (∑ u ∈ s.support, ∑ z ∈ s.support, i.haarPairDemand α u z) +
        ∑ u ∈ U \ s.support, ∑ z ∈ s.support, i.haarPairDemand α u z := by
      rw [Finset.sum_comm, hsplit]
    have hB : ∑ z ∈ s.support, ∑ v ∈ U, i.haarPairDemand α z v =
        (∑ z ∈ s.support, ∑ v ∈ s.support, i.haarPairDemand α z v) +
        ∑ z ∈ s.support, ∑ v ∈ U \ s.support, i.haarPairDemand α z v := by
      simp_rw [hsplit]; rw [Finset.sum_add_distrib]
    linarith
  have hdisj : (∑ u ∈ s.support, ∑ v ∈ U \ s.support, i.haarPairDemand α u v) = 0 ∨
      (∑ u ∈ U \ s.support, ∑ v ∈ s.support, i.haarPairDemand α u v) = 0 := by
    cases i with
    | leaf _ => exact (mem_internals_isInternal hi).elim
    | node li ri =>
      have hli : li ∈ (node li ri).subtrees := by simp [self_mem_subtrees]
      rcases hT.subtrees_dichotomy (mem_subtrees_trans hi_sub hli) hs with hl | hl | hdl
      · exact Or.inr (Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun _ _ ↦ by
          have hn : u ∉ li.support := fun h ↦
            (Finset.mem_sdiff.mp hu).2 (mem_subtrees_support_subset hl h)
          simp [haarPairDemand, hn])
      · exact Or.inr (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun v hv ↦ by
          have hn := Finset.disjoint_left.mp hi_part.1 (mem_subtrees_support_subset hl hv)
          simp [haarPairDemand, hn])
      · exact Or.inl (Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [haarPairDemand, Finset.disjoint_right.mp hdl hu])
  have hn1 : 0 ≤ ∑ u ∈ s.support, ∑ v ∈ U \ s.support, i.haarPairDemand α u v :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ haarPairDemand_nonneg i hα _ _
  have hn2 : 0 ≤ ∑ u ∈ U \ s.support, ∑ v ∈ s.support, i.haarPairDemand α u v :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ haarPairDemand_nonneg i hα _ _
  rcases hdisj with hz | hz
  · rw [hz, zero_add]; rw [hz, zero_sub, neg_inj] at hsum; rw [← hsum, abs_of_nonneg hn2]
  · rw [hz, add_zero]; rw [hz, sub_zero] at hsum
    rw [show ∑ z ∈ s.support, i.haarDemand α z =
      -(∑ u ∈ s.support, ∑ v ∈ U \ s.support, i.haarPairDemand α u v) by linarith,
      abs_neg, abs_of_nonneg hn1]

/-- Total multicommodity pairwise Haar demand crossing any subtree cut is at most `8 * α`. -/
theorem IsTwoStepBalanced.sum_cut_haarPairDemand_le {T s : BinaryPartitionTree V}
    (hT : T.IsPartition) (hbal : T.IsTwoStepBalanced) (hs : s ∈ T.subtrees) {U : Finset V}
    (hU : T.support ⊆ U) {α : ℝ} (hα : 0 ≤ α) :
    ∑ i ∈ T.internals,
      ((∑ u ∈ s.support, ∑ v ∈ U \ s.support, i.haarPairDemand α u v) +
       (∑ u ∈ U \ s.support, ∑ v ∈ s.support, i.haarPairDemand α u v)) ≤ 8 * α := by
  rw [Finset.sum_congr rfl fun i hi ↦ hT.sum_cut_haarPairDemand_eq_abs hi hs hU hα]
  exact hbal.sum_abs_sum_haarDemand_le hT hs hα
end BinaryPartitionTree
end

/-! ### Concrete Nontrivial Witnesses -/

/-- Positive nontrivial witness on `Fin 4`: `4`-ary star rooted partition tree spanning `univ`. -/
theorem exists_nontrivial_rootedPartitionTree :
    ∃ R : RootedPartitionTree (Fin 4),
      R.IsPartition ∧ R.IsWellBalanced ∧ R.support = Finset.univ ∧ R.height = 1 := by
  have hsup : (RootedPartitionTree.branch
      [.leaf (0 : Fin 4), .leaf 1, .leaf 2, .leaf 3]).support = Finset.univ := by
    ext x; fin_cases x <;> simp [RootedPartitionTree.support_branch]
  refine ⟨.branch [.leaf 0, .leaf 1, .leaf 2, .leaf 3],
    RootedPartitionTree.isPartition_branch_iff.mpr ⟨by simp, by simp [List.pairwise_cons], by simp⟩,
    ?_, hsup, by simp [RootedPartitionTree.height_branch]⟩
  rw [RootedPartitionTree.isWellBalanced_branch_iff, hsup]; refine ⟨fun c hc ↦ ?_, by simp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> simp

/-- Negative witness on `Fin 4`: repeated leaves violate `RootedPartitionTree.IsPartition`. -/
theorem exists_nontrivial_not_rootedPartitionTree_isPartition :
    ∃ R : RootedPartitionTree (Fin 4), ¬ R.IsPartition :=
  ⟨.branch [.leaf 0, .leaf 0], fun h ↦ by
    have := (List.pairwise_cons.mp (RootedPartitionTree.isPartition_branch_iff.mp h).2.1).1
      (.leaf 0) (List.mem_cons_self ..)
    simp at this⟩

/-- Negative witness on `Fin 4`: a unary branch violates `RootedPartitionTree.IsWellBalanced`. -/
theorem exists_nontrivial_not_rootedPartitionTree_isWellBalanced :
    ∃ R : RootedPartitionTree (Fin 4), R.IsPartition ∧ ¬ R.IsWellBalanced :=
  ⟨.branch [.leaf 0], RootedPartitionTree.isPartition_branch_iff.mpr ⟨by simp, by simp, by simp⟩,
    fun h ↦ by
      have := (RootedPartitionTree.isWellBalanced_branch_iff.mp h).1 (.leaf 0)
        (List.mem_cons_self ..)
      rw [RootedPartitionTree.support_branch] at this; simp at this⟩

/-- Positive nontrivial witness on `Fin 4`: balanced depth-2 binary partition tree on `univ`. -/
theorem exists_nontrivial_binaryPartitionTree :
    ∃ T : BinaryPartitionTree (Fin 4),
      T.IsPartition ∧ T.IsRootBalanced ∧ T.IsTwoStepBalanced ∧
      T.support = Finset.univ ∧ T.depth = 2 ∧ #T.internals = 3 ∧
      subsetAvg (T.haarDemand 1) T.leftSupport -
        subsetAvg (T.haarDemand 1) T.rightSupport = -1 := by
  let T : BinaryPartitionTree (Fin 4) :=
    .node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 2) (.leaf 3))
  have hpart : T.IsPartition := by
    simp only [T, BinaryPartitionTree.isPartition_node, BinaryPartitionTree.isPartition_leaf,
      BinaryPartitionTree.support_node, BinaryPartitionTree.support_leaf]; decide
  have hsup : T.support = Finset.univ := by
    simp only [T, BinaryPartitionTree.support_node, BinaryPartitionTree.support_leaf]; decide
  refine ⟨T, hpart, ?_, ⟨⟨trivial, trivial, by simp, by simp⟩, ⟨trivial, trivial, by simp, by simp⟩,
    fun _ _ h ↦ by cases h; simp only [BinaryPartitionTree.support_node,
      BinaryPartitionTree.support_leaf]; decide,
    fun _ _ h ↦ by cases h; simp only [BinaryPartitionTree.support_node,
      BinaryPartitionTree.support_leaf]; decide⟩, hsup, rfl, ?_, ?_⟩
  · simp only [T, BinaryPartitionTree.isRootBalanced_node, BinaryPartitionTree.support_node,
      BinaryPartitionTree.support_leaf]; decide
  · have hc := hpart.card_internals_add_one; rw [hsup] at hc
    have : #(Finset.univ : Finset (Fin 4)) = 4 := by decide
    omega
  · rw [hpart.haarDemand_self (i := T) trivial 1,
      show #T.leftSupport = 2 by simp only [T, BinaryPartitionTree.leftSupport_node,
        BinaryPartitionTree.support_node, BinaryPartitionTree.support_leaf]; decide,
      show #T.rightSupport = 2 by simp only [T, BinaryPartitionTree.rightSupport_node,
        BinaryPartitionTree.support_node, BinaryPartitionTree.support_leaf]; decide]; norm_num

/-- Negative witness on `Fin 4`: overlapping leaves violate `BinaryPartitionTree.IsPartition`. -/
theorem exists_nontrivial_not_binaryPartitionTree_isPartition :
    ∃ T : BinaryPartitionTree (Fin 4), ¬ T.IsPartition := ⟨.node (.leaf 0) (.leaf 0), by simp⟩

/-- Negative witness on `Fin 5`: a `1`-vs-`4` split violates `IsRootBalanced`. -/
theorem exists_nontrivial_not_isRootBalanced :
    ∃ T : BinaryPartitionTree (Fin 5), T.IsPartition ∧ ¬ T.IsRootBalanced := by
  let r : BinaryPartitionTree (Fin 5) :=
    .node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 3) (.leaf 4))
  exact ⟨.node (.leaf 0) r,
    by simp only [r, BinaryPartitionTree.isPartition_node, BinaryPartitionTree.isPartition_leaf,
         BinaryPartitionTree.support_node, BinaryPartitionTree.support_leaf]; decide,
    by simp only [r, BinaryPartitionTree.isRootBalanced_node, BinaryPartitionTree.support_node,
         BinaryPartitionTree.support_leaf]; decide⟩

/-- Negative witness on `Fin 9`: peeling two singletons violates `IsTwoStepBalanced`. -/
theorem exists_nontrivial_not_isTwoStepBalanced :
    ∃ T : BinaryPartitionTree (Fin 9), T.IsPartition ∧ ¬ T.IsTwoStepBalanced := by
  let g : BinaryPartitionTree (Fin 9) :=
    .node (.node (.node (.leaf 2) (.leaf 3)) (.node (.leaf 4) (.leaf 5)))
      (.node (.node (.leaf 6) (.leaf 7)) (.leaf 8))
  let T : BinaryPartitionTree (Fin 9) := .node (.leaf 0) (.node (.leaf 1) g)
  refine ⟨T, by simp only [T, g, BinaryPartitionTree.isPartition_node,
      BinaryPartitionTree.isPartition_leaf, BinaryPartitionTree.support_node,
      BinaryPartitionTree.support_leaf]; decide, fun hbal ↦ ?_⟩
  have h7 := (hbal.2.2.2 (.leaf 1) g rfl).2
  have : #g.support = 7 := by
    simp only [g, BinaryPartitionTree.support_node, BinaryPartitionTree.support_leaf]; decide
  have : #T.support = 9 := by
    simp only [T, g, BinaryPartitionTree.support_node, BinaryPartitionTree.support_leaf]; decide
  change 4 * #g.support ≤ 3 * #T.support at h7; omega
end Finset
end
