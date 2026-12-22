module

public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import PaperLib.Combinatorics.RecursiveTree.Weighted
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Sort
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation

/-!
# Ordered Rooted Forests, Child-Sorted Contractions, and Augmented Nearly Increasing Trees

Extends `OrderedTree α` with vertex/edge finsets, distinct-label, nearly heap-ordered, and
child-sorted predicates, root-child inversions and adjacent-descent reductions, rightmost leaf
deletion, sorted edge contraction, and finiteness, and defines `OrderedForest α` with its component
`Finpartition`, Euler identity, root lookup, and contraction-separation theorem.

## Main declarations

- `OrderedTree.vertexFinset`, `OrderedTree.IsDistinctLabels`, `OrderedTree.directedEdges`,
  `OrderedTree.edgeFinset`, `OrderedTree.IsNearlyHeapOrdered`, `OrderedTree.IsChildSorted`,
  `OrderedTree.IsAugmentedIncreasing`, `OrderedTree.IsAugmentedNearlyIncreasing`,
  `OrderedTree.rootInvCount`, `OrderedTree.exists_adjacent_descent_of_rootInvCount_pos`,
  `OrderedTree.ext_of_isChildSorted_edgeFinset`, `OrderedTree.IsRightmostLeafEdge`,
  `OrderedTree.exists_rightmost_leaf_edge`, `OrderedTree.deleteLeaf`, `OrderedTree.contractSorted`,
  `OrderedTree.finite_setOf_isDistinctLabels_vertexFinset_eq`.
- `OrderedForest`, `OrderedForest.vertexFinset`, `OrderedForest.roots`, `OrderedForest.edgeFinset`,
  `OrderedForest.edgeCount`, `OrderedForest.partition`, `OrderedForest.rootOf`,
  `OrderedForest.ofTree`, `OrderedForest.discrete`, `OrderedForest.deleteLeaf`,
  `OrderedForest.contractSorted`, `OrderedForest.exists_rightmost_leaf_edge_and_contract_ne`.

## References

* Guoce Xin, Chen Zhang, Yue Zhou, Yueming Zhong, *The constant term algebra of type $A$: the
  Structure*, arXiv:2209.15495 (2022) (source licensed under CC BY 4.0).
-/
@[expose] public section
namespace OrderedTree
/-! ### 1. Vertex Finsets, Distinct Labels, and Directed Edges -/

section VerticesAndEdges
variable {α : Type*}

/-- Predicate asserting that all vertices of `t` carry pairwise distinct labels. -/
def IsDistinctLabels (t : OrderedTree α) : Prop := t.preOrderLabels.Nodup
/-- Definitional characterization of `OrderedTree.IsDistinctLabels`. -/
theorem isDistinctLabels_def (t : OrderedTree α) : t.IsDistinctLabels ↔ t.preOrderLabels.Nodup :=
  Iff.rfl
/-- Decidability of `OrderedTree.IsDistinctLabels` when `[DecidableEq α]`. -/
instance instDecidableIsDistinctLabels [DecidableEq α] (t : OrderedTree α) :
    Decidable t.IsDistinctLabels := inferInstanceAs (Decidable t.preOrderLabels.Nodup)

/-- Recursive characterization of `IsDistinctLabels` at `node r cs`. -/
@[simp, grind =] theorem isDistinctLabels_node_iff {r : α} {cs : List (OrderedTree α)} :
    (node r cs).IsDistinctLabels ↔
      (∀ c ∈ cs, r ∉ c.preOrderLabels) ∧ (∀ c ∈ cs, c.IsDistinctLabels) ∧
      cs.Pairwise fun c₁ c₂ ↦ List.Disjoint c₁.preOrderLabels c₂.preOrderLabels := by
  simp only [IsDistinctLabels, preOrderLabels_node, List.nodup_cons, List.mem_flatten,
    List.mem_map, not_exists, not_and, List.nodup_flatten, List.pairwise_map]
  exact ⟨fun ⟨hr, hall, hpw⟩ ↦ ⟨fun c hc hrc ↦ hr c.preOrderLabels ⟨c, hc, rfl⟩ hrc,
      fun c hc ↦ hall c.preOrderLabels ⟨c, hc, rfl⟩, hpw⟩,
    fun ⟨hr, hall, hpw⟩ ↦ ⟨by rintro _ ⟨c, hc, rfl⟩ hrc; exact hr c hc hrc,
      by rintro _ ⟨c, hc, rfl⟩; exact hall c hc, hpw⟩⟩

/-- Every direct child of a distinct-label tree has distinct labels. -/
theorem IsDistinctLabels.of_mem_children {t c : OrderedTree α}
    (ht : t.IsDistinctLabels) (hc : c ∈ t.children) : c.IsDistinctLabels := by
  cases t with | node r cs => exact (isDistinctLabels_node_iff.mp ht).2.1 c hc

private theorem IsDistinctLabels.disjoint_preOrderLabels_of_ne {t c₁ c₂ : OrderedTree α}
    (ht : t.IsDistinctLabels) (hc₁ : c₁ ∈ t.children) (hc₂ : c₂ ∈ t.children) (hne : c₁ ≠ c₂) :
    List.Disjoint c₁.preOrderLabels c₂.preOrderLabels := by
  cases t with | node r cs => exact (isDistinctLabels_node_iff.mp ht).2.2.forall hc₁ hc₂ hne
private theorem IsDistinctLabels.eq_of_mem_children_of_mem_preOrderLabels {t c₁ c₂ : OrderedTree α}
    (ht : t.IsDistinctLabels) (hc₁ : c₁ ∈ t.children) (hc₂ : c₂ ∈ t.children) {x : α}
    (hx₁ : x ∈ c₁.preOrderLabels) (hx₂ : x ∈ c₂.preOrderLabels) : c₁ = c₂ := by
  by_contra hne; exact ht.disjoint_preOrderLabels_of_ne hc₁ hc₂ hne hx₁ hx₂
private theorem IsDistinctLabels.nodup_children {t : OrderedTree α} (ht : t.IsDistinctLabels) :
    t.children.Nodup := by
  cases t with | node r cs =>
    exact List.Pairwise.imp (S := (· ≠ ·)) (fun {a _} h hEq ↦
      h a.label_mem_preOrderLabels (hEq ▸ a.label_mem_preOrderLabels))
      (isDistinctLabels_node_iff.mp ht).2.2
private theorem IsDistinctLabels.nodup_map_label_children {t : OrderedTree α}
    (ht : t.IsDistinctLabels) : (t.children.map label).Nodup := by
  rw [List.nodup_map_iff_inj_on ht.nodup_children]
  exact fun a ha b hb hEq ↦ ht.eq_of_mem_children_of_mem_preOrderLabels ha hb
    a.label_mem_preOrderLabels (hEq ▸ b.label_mem_preOrderLabels)

/-- Finite set of vertex labels occurring in a rooted ordered tree. -/
def vertexFinset [DecidableEq α] (t : OrderedTree α) : Finset α := t.preOrderLabels.toFinset
@[simp, grind =] theorem mem_vertexFinset_iff [DecidableEq α] {x : α} {t : OrderedTree α} :
    x ∈ t.vertexFinset ↔ x ∈ t.preOrderLabels := List.mem_toFinset
@[simp, grind =] theorem vertexFinset_node [DecidableEq α] (r : α) (cs : List (OrderedTree α)) :
    (node r cs).vertexFinset = insert r (cs.toFinset.biUnion vertexFinset) := by
  ext x; simp [vertexFinset, preOrderLabels_node, List.mem_flatten]
/-- The root label of any ordered tree belongs to its `vertexFinset`. -/
theorem label_mem_vertexFinset [DecidableEq α] (t : OrderedTree α) : t.label ∈ t.vertexFinset :=
  mem_vertexFinset_iff.mpr t.label_mem_preOrderLabels
/-- Every ordered tree has a nonempty `vertexFinset`. -/
theorem vertexFinset_nonempty [DecidableEq α] (t : OrderedTree α) : t.vertexFinset.Nonempty :=
  ⟨t.label, t.label_mem_vertexFinset⟩
/-- When `t` has distinct labels, `#t.vertexFinset` equals `t.nodeCount`. -/
@[simp] theorem card_vertexFinset_of_isDistinctLabels [DecidableEq α] {t : OrderedTree α}
    (ht : t.IsDistinctLabels) : t.vertexFinset.card = t.nodeCount := by
  rw [vertexFinset, List.toFinset_card_of_nodup ht, length_preOrderLabels]

private theorem card_toFinset_eq_length_iff [DecidableEq α] :
    ∀ l : List α, l.toFinset.card = l.length ↔ l.Nodup
  | [] => by simp
  | a :: l => by
    rw [List.toFinset_cons, List.length_cons, List.nodup_cons]; by_cases ha : a ∈ l
    · rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)]
      have hle := List.toFinset_card_le l; exact ⟨fun _ ↦ by omega, fun h ↦ absurd ha h.1⟩
    · rw [Finset.card_insert_of_notMem (mt List.mem_toFinset.mp ha), Nat.add_right_cancel_iff,
        card_toFinset_eq_length_iff l]; exact ⟨fun h ↦ ⟨ha, h⟩, fun h ↦ h.2⟩
/-- `#t.vertexFinset = t.nodeCount` holds iff `t` has pairwise distinct labels. -/
theorem card_vertexFinset_eq_nodeCount [DecidableEq α] (t : OrderedTree α) :
    t.vertexFinset.card = t.nodeCount ↔ t.IsDistinctLabels := by
  rw [vertexFinset, ← length_preOrderLabels, isDistinctLabels_def, card_toFinset_eq_length_iff]

mutual
  /-- Depth-first list of directed edges `(u, v)` from each child `u` to its parent `v` in `t`. -/
  def directedEdges : OrderedTree α → List (α × α)
    | .node r cs => directedEdgesFrom r cs
  /-- Auxiliary depth-first list of directed edges from direct children of `r` and subtrees. -/
  def directedEdgesFrom (r : α) : List (OrderedTree α) → List (α × α)
    | [] => []
    | c :: cs => ((c.label, r) :: directedEdges c) ++ directedEdgesFrom r cs
end
private theorem directedEdgesFrom_eq_flatMap (r : α) :
    ∀ cs : List (OrderedTree α),
      directedEdgesFrom r cs = cs.flatMap fun c ↦ (c.label, r) :: c.directedEdges
  | [] => rfl
  | c :: cs => by simp [directedEdgesFrom, directedEdgesFrom_eq_flatMap r cs]
@[simp, grind =] theorem directedEdges_node (r : α) (cs : List (OrderedTree α)) :
    (node r cs).directedEdges = cs.flatMap fun c ↦ (c.label, r) :: c.directedEdges :=
  directedEdgesFrom_eq_flatMap r cs

private theorem cons_label_map_fst_directedEdges (t : OrderedTree α) :
    t.label :: t.directedEdges.map Prod.fst = t.preOrderLabels := by
  induction t with | node r cs ih =>
    rw [label_node, directedEdges_node, preOrderLabels_node]; congr 1
    induction cs with
    | nil => rfl
    | cons c cs ihcs =>
      simp only [List.flatMap_cons, List.map_append, List.map_cons, List.flatten_cons]
      rw [ih c List.mem_cons_self, ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)]
/-- Every ordered tree has `t.nodeCount - 1` directed edges. -/
@[simp, grind =] theorem directedEdges_length (t : OrderedTree α) :
    t.directedEdges.length = t.nodeCount - 1 := by
  have h := congrArg List.length (cons_label_map_fst_directedEdges t)
  simp only [List.length_cons, List.length_map, length_preOrderLabels] at h; omega
/-- Membership characterization for `OrderedTree.directedEdges`. -/
theorem mem_directedEdges_iff {e : α × α} {t : OrderedTree α} :
    e ∈ t.directedEdges ↔ ∃ c ∈ t.children, e = (c.label, t.label) ∨ e ∈ c.directedEdges := by
  cases t with | node r cs => simp [directedEdges_node]

private theorem fst_mem_preOrderLabels_of_mem_directedEdges {e : α × α} {t : OrderedTree α}
    (he : e ∈ t.directedEdges) : e.1 ∈ t.preOrderLabels := by
  rw [← cons_label_map_fst_directedEdges]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem he)
private theorem snd_mem_preOrderLabels_of_mem_directedEdges {e : α × α} {t : OrderedTree α}
    (he : e ∈ t.directedEdges) : e.2 ∈ t.preOrderLabels := by
  induction t with | node r cs ih =>
    rcases mem_directedEdges_iff.mp he with ⟨c, hc, rfl | hec⟩
    · simp
    · exact mem_preOrderLabels_of_mem_children hc (ih c hc hec)
private theorem nodup_cons_label_map_fst {t : OrderedTree α} (ht : t.IsDistinctLabels) :
    (t.label :: t.directedEdges.map Prod.fst).Nodup := by rwa [cons_label_map_fst_directedEdges]
private theorem not_mem_directedEdges_label_fst {t : OrderedTree α} (ht : t.IsDistinctLabels)
    (v : α) : (t.label, v) ∉ t.directedEdges := fun h ↦
  (List.nodup_cons.mp (nodup_cons_label_map_fst ht)).1 (List.mem_map.mpr ⟨(t.label, v), h, rfl⟩)
private theorem ne_of_mem_directedEdges {t : OrderedTree α} (ht : t.IsDistinctLabels) {u v : α}
    (he : (u, v) ∈ t.directedEdges) : u ≠ v := by
  rintro rfl; induction t with | node r cs ih =>
    rcases mem_directedEdges_iff.mp he with ⟨c, hc, hEq | hec⟩
    · simp only [label_node, Prod.mk.injEq] at hEq
      exact (isDistinctLabels_node_iff.mp ht).1 c hc
        (hEq.2 ▸ hEq.1.symm ▸ c.label_mem_preOrderLabels)
    · exact ih c hc (ht.of_mem_children hc) hec
/-- If `t` has distinct vertex labels, then `t.directedEdges` has no duplicate edges. -/
theorem directedEdges_nodup_of_isDistinctLabels {t : OrderedTree α}
    (ht : t.IsDistinctLabels) : t.directedEdges.Nodup :=
  (List.nodup_cons.mp (nodup_cons_label_map_fst ht)).2.of_map Prod.fst

/-- Finite set of child-to-parent directed edges `(u, v)` of an ordered tree `t`. -/
def edgeFinset [DecidableEq α] (t : OrderedTree α) : Finset (α × α) := t.directedEdges.toFinset
@[simp, grind =] theorem mem_edgeFinset_iff [DecidableEq α] {e : α × α} {t : OrderedTree α} :
    e ∈ t.edgeFinset ↔ e ∈ t.directedEdges := List.mem_toFinset
@[simp, grind =] theorem edgeFinset_node [DecidableEq α] (r : α) (cs : List (OrderedTree α)) :
    (node r cs).edgeFinset = cs.toFinset.biUnion fun c ↦ insert (c.label, r) c.edgeFinset := by
  ext e; simp [edgeFinset, directedEdges_node]
private theorem fst_mem_vertexFinset_of_mem_edgeFinset [DecidableEq α] {e : α × α}
    {t : OrderedTree α} (he : e ∈ t.edgeFinset) : e.1 ∈ t.vertexFinset :=
  mem_vertexFinset_iff.mpr (fst_mem_preOrderLabels_of_mem_directedEdges (mem_edgeFinset_iff.mp he))
private theorem snd_mem_vertexFinset_of_mem_edgeFinset [DecidableEq α] {e : α × α}
    {t : OrderedTree α} (he : e ∈ t.edgeFinset) : e.2 ∈ t.vertexFinset :=
  mem_vertexFinset_iff.mpr (snd_mem_preOrderLabels_of_mem_directedEdges (mem_edgeFinset_iff.mp he))
/-- When `t` has distinct labels, `#t.edgeFinset = t.nodeCount - 1`. -/
@[simp] theorem card_edgeFinset_of_isDistinctLabels [DecidableEq α] {t : OrderedTree α}
    (ht : t.IsDistinctLabels) : t.edgeFinset.card = t.nodeCount - 1 := by
  rw [edgeFinset, List.toFinset_card_of_nodup (directedEdges_nodup_of_isDistinctLabels ht),
    directedEdges_length]

private theorem vertexFinset_eq_insert_image_fst_edgeFinset [DecidableEq α] (t : OrderedTree α) :
    t.vertexFinset = insert t.label (t.edgeFinset.image Prod.fst) := by
  ext x; simp only [mem_vertexFinset_iff, ← cons_label_map_fst_directedEdges, List.mem_cons,
    Finset.mem_insert, Finset.mem_image, mem_edgeFinset_iff, List.mem_map]
private theorem vertexFinset_eq_erase_of_image_fst [DecidableEq α] {t t' : OrderedTree α}
    {u v : α} (hd : t.IsDistinctLabels) (he : (u, v) ∈ t.edgeFinset) (hl : t'.label = t.label)
    (himg : t'.edgeFinset.image Prod.fst = (t.edgeFinset.erase (u, v)).image Prod.fst) :
    t'.vertexFinset = t.vertexFinset.erase u := by
  have hur : u ≠ t.label := fun hEq ↦
    not_mem_directedEdges_label_fst hd v (mem_edgeFinset_iff.mp (hEq ▸ he))
  have hinj : Set.InjOn Prod.fst (t.edgeFinset : Set (α × α)) := fun e₁ he₁ e₂ he₂ ↦
    (List.nodup_map_iff_inj_on (directedEdges_nodup_of_isDistinctLabels hd)).mp
      (List.nodup_cons.mp (nodup_cons_label_map_fst hd)).2 e₁ (mem_edgeFinset_iff.mp he₁)
      e₂ (mem_edgeFinset_iff.mp he₂)
  rw [vertexFinset_eq_insert_image_fst_edgeFinset t', hl, himg,
    vertexFinset_eq_insert_image_fst_edgeFinset t]
  ext x; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, ne_eq]
  exact ⟨by rintro (rfl | ⟨e, ⟨hne, het⟩, rfl⟩); exacts [⟨hur.symm, Or.inl rfl⟩,
      ⟨fun hEq ↦ hne (hinj het he hEq), Or.inr ⟨e, het, rfl⟩⟩],
    by rintro ⟨hxu, rfl | ⟨e, het, rfl⟩⟩; exacts [Or.inl rfl,
      Or.inr ⟨e, ⟨fun hEq ↦ hxu (congrArg Prod.fst hEq), het⟩, rfl⟩]⟩

end VerticesAndEdges

/-! ### 2. Nearly Heap-Ordered, Child-Sorted, Root Inversions, and Extensionality -/

section OrderPredicates
variable {α : Type*}

/-- Nearly heap-ordered tree: every direct child subtree of the root is heap-ordered. -/
def IsNearlyHeapOrdered [LT α] (t : OrderedTree α) : Prop := ∀ c ∈ t.children, c.IsHeapOrdered
/-- Definitional characterization of `OrderedTree.IsNearlyHeapOrdered`. -/
theorem isNearlyHeapOrdered_def [LT α] (t : OrderedTree α) :
    t.IsNearlyHeapOrdered ↔ ∀ c ∈ t.children, c.IsHeapOrdered := Iff.rfl
@[simp, grind =] theorem isNearlyHeapOrdered_node_iff [LT α] (r : α) (cs : List (OrderedTree α)) :
    (node r cs).IsNearlyHeapOrdered ↔ ∀ c ∈ cs, c.IsHeapOrdered := Iff.rfl
/-- Decidability of `OrderedTree.IsNearlyHeapOrdered` when `<` is decidable. -/
instance instDecidableIsNearlyHeapOrdered [LT α] [DecidableRel (· < · : α → α → Prop)]
    (t : OrderedTree α) : Decidable t.IsNearlyHeapOrdered :=
  inferInstanceAs (Decidable (∀ c ∈ t.children, c.IsHeapOrdered))
/-- Every heap-ordered tree is nearly heap-ordered. -/
theorem isNearlyHeapOrdered_of_isHeapOrdered [LT α] {t : OrderedTree α}
    (ht : t.IsHeapOrdered) : t.IsNearlyHeapOrdered := fun _ hc ↦ ht.of_mem_children hc

/-- A distinct-label nearly heap-ordered tree whose root is strictly minimal is heap-ordered. -/
theorem isHeapOrdered_of_isNearlyHeapOrdered_of_label_lt [LT α] {t : OrderedTree α}
    (hd : t.IsDistinctLabels) (ht : t.IsNearlyHeapOrdered)
    (hl : ∀ x ∈ t.preOrderLabels, x ≠ t.label → t.label < x) : t.IsHeapOrdered := by
  cases t with | node r cs =>
    rw [label_node] at hl; obtain ⟨hr_notMem, _, _⟩ := isDistinctLabels_node_iff.mp hd
    refine (isHeapOrdered_node_iff r cs).mpr fun c hc ↦ ⟨hl c.label
      (label_mem_preOrderLabels_of_mem_children hc)
      (fun hEq ↦ hr_notMem c hc (hEq ▸ c.label_mem_preOrderLabels)), ht c hc⟩

private theorem lt_of_isHeapOrdered_of_mem_directedEdges [LT α] {t : OrderedTree α}
    (ht : t.IsHeapOrdered) {u v : α} (he : (u, v) ∈ t.directedEdges) : v < u := by
  induction t with | node r cs ih =>
    rcases mem_directedEdges_iff.mp he with ⟨c, hc, hEq | hec⟩
    · cases hEq; exact (isHeapOrdered_node_iff r cs |>.mp ht c hc).1
    · exact ih c hc (isHeapOrdered_node_iff r cs |>.mp ht c hc).2 hec
private theorem lt_of_isNearlyHeapOrdered_of_mem_directedEdges [LT α] {t : OrderedTree α}
    (ht : t.IsNearlyHeapOrdered) {u v : α} (he : (u, v) ∈ t.directedEdges)
    (hv : v ≠ t.label) : v < u := by
  rcases mem_directedEdges_iff.mp he with ⟨c, hc, hEq | hec⟩
  · exact absurd (Prod.mk.inj hEq).2 hv
  · exact lt_of_isHeapOrdered_of_mem_directedEdges (ht c hc) hec

/-- Predicate asserting that every node's direct children have strictly increasing root labels. -/
def IsChildSorted [LT α] (t : OrderedTree α) : Prop :=
  ∀ s ∈ t.subtrees, (s.children.map label).Pairwise (· < ·)
@[simp, grind =] theorem isChildSorted_node_iff [LT α] (r : α) (cs : List (OrderedTree α)) :
    (node r cs).IsChildSorted ↔ (cs.map label).Pairwise (· < ·) ∧ ∀ c ∈ cs, c.IsChildSorted := by
  simp only [IsChildSorted, mem_subtrees_node]
  exact ⟨fun h ↦ ⟨h (node r cs) (Or.inl rfl), fun c hc s hs ↦ h s (Or.inr ⟨c, hc, hs⟩)⟩,
    by rintro ⟨h₀, hcs⟩ s (rfl | ⟨c, hc, hs⟩); exacts [h₀, hcs c hc s hs]⟩
/-- Every single-vertex leaf is child-sorted. -/
theorem isChildSorted_leaf [LT α] (r : α) : (node r []).IsChildSorted := by simp
private theorem IsChildSorted.pairwise_children [LT α] {t : OrderedTree α} (ht : t.IsChildSorted) :
    (t.children.map label).Pairwise (· < ·) := by
  cases t; exact (isChildSorted_node_iff _ _).mp ht |>.1
private theorem IsChildSorted.of_mem_children [LT α] {t c : OrderedTree α} (ht : t.IsChildSorted)
    (hc : c ∈ t.children) : c.IsChildSorted := by
  cases t; exact (isChildSorted_node_iff _ _).mp ht |>.2 c hc
/-- Decidability of `OrderedTree.IsChildSorted` whenever `<` on `α` is decidable. -/
instance instDecidableIsChildSorted [LT α] [DecidableRel (· < · : α → α → Prop)]
    (t : OrderedTree α) : Decidable t.IsChildSorted :=
  inferInstanceAs (Decidable (∀ s ∈ t.subtrees, (s.children.map label).Pairwise (· < ·)))

/-- Augmented increasing tree: both heap-ordered and child-sorted. -/
def IsAugmentedIncreasing [LT α] (t : OrderedTree α) : Prop := t.IsHeapOrdered ∧ t.IsChildSorted
@[simp, grind =] theorem isAugmentedIncreasing_iff [LT α] (t : OrderedTree α) :
    t.IsAugmentedIncreasing ↔ t.IsHeapOrdered ∧ t.IsChildSorted := Iff.rfl
/-- Decidability of `OrderedTree.IsAugmentedIncreasing` when `<` is decidable. -/
instance instDecidableIsAugmentedIncreasing [LT α] [DecidableRel (· < · : α → α → Prop)]
    (t : OrderedTree α) : Decidable t.IsAugmentedIncreasing :=
  inferInstanceAs (Decidable (t.IsHeapOrdered ∧ t.IsChildSorted))

/-- Augmented nearly increasing tree: both nearly heap-ordered and child-sorted. -/
def IsAugmentedNearlyIncreasing [LT α] (t : OrderedTree α) : Prop :=
  t.IsNearlyHeapOrdered ∧ t.IsChildSorted
@[simp, grind =] theorem isAugmentedNearlyIncreasing_iff [LT α] (t : OrderedTree α) :
    t.IsAugmentedNearlyIncreasing ↔ t.IsNearlyHeapOrdered ∧ t.IsChildSorted := Iff.rfl
/-- Decidability of `OrderedTree.IsAugmentedNearlyIncreasing` when `<` is decidable. -/
instance instDecidableIsAugmentedNearlyIncreasing [LT α] [DecidableRel (· < · : α → α → Prop)]
    (t : OrderedTree α) : Decidable t.IsAugmentedNearlyIncreasing :=
  inferInstanceAs (Decidable (t.IsNearlyHeapOrdered ∧ t.IsChildSorted))

end OrderPredicates

private theorem countP_eq_sum_fin {α : Type*} (p : OrderedTree α → Bool) :
    ∀ cs : List (OrderedTree α), cs.countP p = ∑ j : Fin cs.length, if p cs[j.val] then 1 else 0
  | [] => by simp
  | c :: cs => by
    dsimp only [List.length_cons]; rw [List.countP_cons, countP_eq_sum_fin p cs, Fin.sum_univ_succ]
    cases hp : p c <;> simp [hp, Nat.add_comm]

section RootInvCountAndExt
variable {α : Type*} [LinearOrder α]

/-- Number of strict root-label inversions `(i, j)` (`i < j`, `(cs[j]).label < (cs[i]).label`). -/
def invCount : List (OrderedTree α) → ℕ
  | [] => 0
  | c :: cs => cs.countP (fun d ↦ decide (d.label < c.label)) + invCount cs
@[simp, grind =] theorem invCount_nil : invCount ([] : List (OrderedTree α)) = 0 := rfl
@[simp, grind =] theorem invCount_cons (c : OrderedTree α) (cs : List (OrderedTree α)) :
    invCount (c :: cs) = cs.countP (fun d ↦ decide (d.label < c.label)) + invCount cs := rfl
private theorem invCount_append (l₁ l₂ : List (OrderedTree α)) :
    invCount (l₁ ++ l₂) = invCount l₁ + invCount l₂ +
      (l₁.map fun c ↦ l₂.countP fun d ↦ decide (d.label < c.label)).sum := by
  induction l₁ with
  | nil => simp
  | cons c cs ih =>
    simp only [List.cons_append, invCount_cons, List.countP_append, List.map_cons, List.sum_cons,
      ih]; omega
private theorem invCount_eq_zero_iff_pairwise_le (cs : List (OrderedTree α)) :
    invCount cs = 0 ↔ (cs.map label).Pairwise (· ≤ ·) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [invCount_cons, Nat.add_eq_zero_iff, List.countP_eq_zero, decide_eq_true_eq,
      not_lt, ih, List.map_cons, List.pairwise_cons, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]

/-- Number of strict inversions among the direct children of the root of `t`. -/
def rootInvCount (t : OrderedTree α) : ℕ := invCount t.children
/-- Definitional characterization of `OrderedTree.rootInvCount`. -/
theorem rootInvCount_def (t : OrderedTree α) : t.rootInvCount = invCount t.children := rfl
private theorem invCount_eq_card_fin (cs : List (OrderedTree α)) :
    invCount cs = (Finset.univ.filter fun p : Fin cs.length × Fin cs.length ↦
      p.1 < p.2 ∧ (cs[p.2.val]).label < (cs[p.1.val]).label).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]; induction cs with
  | nil => simp
  | cons c cs ih =>
    dsimp only [List.length_cons]; rw [invCount_cons, ih, Fin.sum_univ_succ]; congr 1
    · rw [Fin.sum_univ_succ, countP_eq_sum_fin]; simp [Fin.pos_iff_ne_zero]
    · exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fin.sum_univ_succ]; simp [Fin.succ_lt_succ_iff]
/-- Explicit index-pair cardinality characterization of `OrderedTree.rootInvCount`. -/
theorem rootInvCount_eq_card_fin (t : OrderedTree α) :
    t.rootInvCount = (Finset.univ.filter fun p : Fin t.children.length × Fin t.children.length ↦
      p.1 < p.2 ∧ (t.children[p.2.val]).label < (t.children[p.1.val]).label).card :=
  invCount_eq_card_fin t.children
/-- For distinct labels, `t.rootInvCount = 0` iff the root's children are strictly label-sorted. -/
theorem rootInvCount_eq_zero_iff {t : OrderedTree α} (hd : t.IsDistinctLabels) :
    t.rootInvCount = 0 ↔ (t.children.map label).Pairwise (· < ·) := by
  rw [rootInvCount_def, invCount_eq_zero_iff_pairwise_le]
  exact ⟨fun hle ↦ (hle.and hd.nodup_map_label_children).imp fun h ↦ lt_of_le_of_ne h.1 h.2,
    fun hlt ↦ hlt.imp le_of_lt⟩

private theorem exists_adjacent_descent_of_not_pairwise_le :
    ∀ cs : List (OrderedTree α), ¬ (cs.map label).Pairwise (· ≤ ·) →
      ∃ (l₁ l₂ : List (OrderedTree α)) (c_b c_a : OrderedTree α),
        cs = l₁ ++ [c_b, c_a] ++ l₂ ∧ c_a.label < c_b.label
  | [], h => absurd List.Pairwise.nil h
  | [c], h => absurd (List.pairwise_singleton _ c.label) h
  | c₁ :: c₂ :: rest, h => by
    by_cases hlt : c₂.label < c₁.label
    · exact ⟨[], rest, c₁, c₂, rfl, hlt⟩
    · have hle := not_lt.mp hlt
      have hnot : ¬ ((c₂ :: rest).map label).Pairwise (· ≤ ·) := fun hpw ↦ h <|
        List.pairwise_cons.mpr ⟨fun y hy ↦ (List.mem_cons.mp hy).elim (· ▸ hle)
          fun hy' ↦ le_trans hle ((List.pairwise_cons.mp hpw).1 y hy'), hpw⟩
      obtain ⟨l₁, l₂, c_b, c_a, hEq, hab⟩ :=
        exists_adjacent_descent_of_not_pairwise_le (c₂ :: rest) hnot
      exact ⟨c₁ :: l₁, l₂, c_b, c_a, by simp [hEq], hab⟩
private theorem sum_map_countP_le_add (l₁ : List (OrderedTree α)) (c_b c_a c_a' : OrderedTree α)
    (ha : c_a'.label = c_a.label) :
    (l₁.map fun c ↦ [c_a'].countP fun d ↦ decide (d.label < c.label)).sum ≤
      (l₁.map fun c ↦ [c_b, c_a].countP fun d ↦ decide (d.label < c.label)).sum := by
  induction l₁ with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have : [c_a'].countP (fun d ↦ decide (d.label < c.label)) ≤
        [c_b, c_a].countP (fun d ↦ decide (d.label < c.label)) := by
      simp only [List.countP_cons, List.countP_nil, ha]; omega
    omega
/-- Whenever `0 < t.rootInvCount`, `t.children` admits an adjacent descent `l₁ ++ [c_b, c_a] ++ l₂`
with `c_a.label < c_b.label` such that both swapping `[c_b, c_a]` and replacing `[c_b, c_a]` by
any `c_a'` with `c_a'.label = c_a.label` strictly decrease `invCount`. -/
theorem exists_adjacent_descent_of_rootInvCount_pos {t : OrderedTree α}
    (hpos : 0 < t.rootInvCount) :
    ∃ (l₁ l₂ : List (OrderedTree α)) (c_b c_a : OrderedTree α),
      t.children = l₁ ++ [c_b, c_a] ++ l₂ ∧ c_a.label < c_b.label ∧
      invCount (l₁ ++ [c_a, c_b] ++ l₂) < t.rootInvCount ∧
      ∀ c_a' : OrderedTree α, c_a'.label = c_a.label →
        invCount (l₁ ++ [c_a'] ++ l₂) < t.rootInvCount := by
  have hnot : ¬ (t.children.map label).Pairwise (· ≤ ·) := fun hpw ↦ by
    rw [rootInvCount_def, (invCount_eq_zero_iff_pairwise_le t.children).mpr hpw] at hpos; omega
  obtain ⟨l₁, l₂, c_b, c_a, hEq, hab⟩ :=
    exists_adjacent_descent_of_not_pairwise_le t.children hnot
  have hba : invCount [c_b, c_a] = 1 := by simp [decide_eq_true hab]
  have hab0 : invCount [c_a, c_b] = 0 := by simp [decide_eq_false (lt_asymm hab)]
  refine ⟨l₁, l₂, c_b, c_a, hEq, hab, ?_, fun c_a' ha' ↦ ?_⟩
  · have hsw : (l₁.map fun c ↦ [c_a, c_b].countP fun d ↦ decide (d.label < c.label)).sum =
        (l₁.map fun c ↦ [c_b, c_a].countP fun d ↦ decide (d.label < c.label)).sum :=
      congrArg List.sum (List.map_congr_left fun _ _ ↦ by simp [List.countP_cons, Nat.add_comm])
    simp only [rootInvCount_def, hEq, invCount_append, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsw, hba, hab0]; omega
  · have hle := sum_map_countP_le_add l₁ c_b c_a c_a' ha'
    have ha0 : invCount [c_a'] = 0 := by simp
    simp only [rootInvCount_def, hEq, invCount_append, List.map_append, List.sum_append,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hba, ha0, ha']; omega
end RootInvCountAndExt

private theorem reflTransGen_directedEdges_of_mem_preOrderLabels {α : Type*} (s : OrderedTree α) :
    ∀ {y : α}, y ∈ s.preOrderLabels →
      Relation.ReflTransGen (fun a b ↦ (b, a) ∈ s.directedEdges) s.label y := by
  induction s with | node l ds ih =>
    intro y hy; rcases mem_preOrderLabels_node_iff.mp hy with rfl | ⟨d, hd, hyd⟩
    · exact .refl
    · exact .head (mem_directedEdges_iff.mpr ⟨d, hd, Or.inl rfl⟩)
        (Relation.ReflTransGen.mono (fun _ _ h ↦
          mem_directedEdges_iff.mpr ⟨d, by simpa using hd, Or.inr h⟩) d.label y (ih d hd hyd))
private theorem mem_edgeFinset_root_iff {α : Type*} [DecidableEq α] {r x : α}
    {cs : List (OrderedTree α)} (hd : (node r cs).IsDistinctLabels) :
    (x, r) ∈ (node r cs).edgeFinset ↔ x ∈ cs.map label := by
  rw [mem_edgeFinset_iff, mem_directedEdges_iff, children_node, label_node, List.mem_map]
  obtain ⟨hr_notMem, _, _⟩ := isDistinctLabels_node_iff.mp hd
  exact ⟨by rintro ⟨c, hc, hEq | hec⟩; exacts [⟨c, hc, (Prod.mk.inj hEq).1.symm⟩,
      absurd (snd_mem_preOrderLabels_of_mem_directedEdges hec) (hr_notMem c hc)],
    by rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, Or.inl rfl⟩⟩
private theorem mem_edgeFinset_child_iff {α : Type*} [DecidableEq α] {r u v : α}
    {cs : List (OrderedTree α)} {c : OrderedTree α}
    (hd : (node r cs).IsDistinctLabels) (hc : c ∈ cs) :
    (u, v) ∈ c.edgeFinset ↔ (u, v) ∈ (node r cs).edgeFinset ∧
      Relation.ReflTransGen (fun a b ↦ (b, a) ∈ (node r cs).edgeFinset ∧ a ≠ r) c.label v := by
  obtain ⟨hr_notMem, _, _⟩ := isDistinctLabels_node_iff.mp hd; refine ⟨fun huv ↦ ?_, ?_⟩
  · have hd0 := mem_edgeFinset_iff.mp huv
    exact ⟨mem_edgeFinset_iff.mpr (mem_directedEdges_iff.mpr ⟨c, hc, Or.inr hd0⟩),
      Relation.ReflTransGen.mono (fun _ _ hab ↦
        ⟨mem_edgeFinset_iff.mpr (mem_directedEdges_iff.mpr ⟨c, hc, Or.inr hab⟩),
          fun ha ↦ hr_notMem c hc (ha ▸ snd_mem_preOrderLabels_of_mem_directedEdges hab)⟩)
        c.label v (reflTransGen_directedEdges_of_mem_preOrderLabels c
          (snd_mem_preOrderLabels_of_mem_directedEdges hd0))⟩
  · rintro ⟨huv_t, hreach⟩
    have hv_c : v ∈ c.preOrderLabels := by
      clear huv_t; induction hreach with
      | refl => exact c.label_mem_preOrderLabels
      | @tail a b _ hab ih_a =>
        rcases mem_directedEdges_iff.mp (mem_edgeFinset_iff.mp hab.1) with ⟨d, hd_m, hEq | hbd⟩
        · exact absurd (Prod.mk.inj hEq).2 hab.2
        · cases hd.eq_of_mem_children_of_mem_preOrderLabels hd_m hc
            (snd_mem_preOrderLabels_of_mem_directedEdges hbd) ih_a
          exact fst_mem_preOrderLabels_of_mem_directedEdges hbd
    rcases mem_directedEdges_iff.mp (mem_edgeFinset_iff.mp huv_t) with ⟨d, hd_m, hEq | huv_d⟩
    · exact absurd (Prod.mk.inj hEq).2 fun hEq' ↦ by
        rw [label_node] at hEq'
        exact hr_notMem c hc (hEq' ▸ hv_c)
    · cases hd.eq_of_mem_children_of_mem_preOrderLabels hd_m hc
        (snd_mem_preOrderLabels_of_mem_directedEdges huv_d) hv_c
      exact mem_edgeFinset_iff.mpr huv_d

/-- Distinct-label child-sorted trees with equal root label and `edgeFinset` are equal. -/
theorem ext_of_isChildSorted_edgeFinset {α : Type*} [LinearOrder α] {t₁ t₂ : OrderedTree α}
    (hd₁ : t₁.IsDistinctLabels) (hd₂ : t₂.IsDistinctLabels)
    (hs₁ : t₁.IsChildSorted) (hs₂ : t₂.IsChildSorted)
    (hl : t₁.label = t₂.label) (he : t₁.edgeFinset = t₂.edgeFinset) : t₁ = t₂ := by
  induction t₁ generalizing t₂ with | node r cs₁ ih =>
    cases t₂ with | node r₂ cs₂ =>
      simp only [label_node] at hl; subst hl
      have hmap : cs₁.map label = cs₂.map label :=
        List.Pairwise.eq_of_mem_iff hs₁.pairwise_children hs₂.pairwise_children fun x ↦ by
          rw [← mem_edgeFinset_root_iff hd₁, he, mem_edgeFinset_root_iff hd₂]
      congr 1; refine List.ext_getElem (by simpa using congrArg List.length hmap) fun i hi₁ hi₂ ↦ ?_
      have hc₁ := List.getElem_mem hi₁; have hc₂ := List.getElem_mem hi₂
      have hli : (cs₁[i]).label = (cs₂[i]).label := by
        simpa [List.getElem?_map, hi₁, hi₂] using congrArg (fun l ↦ l[i]?) hmap
      have hei : (cs₁[i]).edgeFinset = (cs₂[i]).edgeFinset := by
        ext ⟨u, v⟩; rw [mem_edgeFinset_child_iff hd₁ hc₁, mem_edgeFinset_child_iff hd₂ hc₂, he, hli]
      exact ih cs₁[i] hc₁ (hd₁.of_mem_children hc₁) (hd₂.of_mem_children hc₂)
        (hs₁.of_mem_children hc₁) (hs₂.of_mem_children hc₂) hli hei

/-! ### 3. Rightmost Leaf Edges, Leaf Deletion, Sorted Contraction, and Finiteness -/
/-- `(u, v)` is a leaf edge in `t` if some subtree `.node v cs` of `t` has `.node u [] ∈ cs`. -/
def IsLeafEdge {α : Type*} (t : OrderedTree α) (u v : α) : Prop :=
  ∃ cs : List (OrderedTree α), node v cs ∈ t.subtrees ∧ node u [] ∈ cs
@[simp, grind =] theorem isLeafEdge_node_iff {α : Type*} (r : α) (cs : List (OrderedTree α))
    (u v : α) : (node r cs).IsLeafEdge u v ↔
      (node u [] ∈ cs ∧ r = v) ∨ ∃ c ∈ cs, c.IsLeafEdge u v := by
  simp only [IsLeafEdge, mem_subtrees_node, node.injEq]; grind
/-- `(u, v)` is a rightmost leaf edge in `t` if `.node u []` is the last child of `v` in `t`. -/
def IsRightmostLeafEdge {α : Type*} (t : OrderedTree α) (u v : α) : Prop :=
  ∃ l : List (OrderedTree α), node v (l ++ [node u []]) ∈ t.subtrees
@[simp, grind =] theorem isRightmostLeafEdge_node_iff {α : Type*} (r : α)
    (cs : List (OrderedTree α)) (u v : α) : (node r cs).IsRightmostLeafEdge u v ↔
      (∃ l : List (OrderedTree α), cs = l ++ [node u []] ∧ r = v) ∨
        ∃ c ∈ cs, c.IsRightmostLeafEdge u v := by
  simp only [IsRightmostLeafEdge, mem_subtrees_node, node.injEq]; grind
/-- Every rightmost leaf edge is a leaf edge. -/
theorem IsRightmostLeafEdge.isLeafEdge {α : Type*} {t : OrderedTree α} {u v : α}
    (h : t.IsRightmostLeafEdge u v) : t.IsLeafEdge u v :=
  let ⟨l, hl⟩ := h; ⟨l ++ [node u []], hl, by simp⟩
/-- Every leaf edge `(u, v)` belongs to `t.directedEdges`. -/
theorem IsLeafEdge.mem_directedEdges {α : Type*} {t : OrderedTree α} {u v : α}
    (h : t.IsLeafEdge u v) : (u, v) ∈ t.directedEdges := by
  induction t with | node r cs ih =>
    rcases (isLeafEdge_node_iff r cs u v).mp h with ⟨hu, rfl⟩ | ⟨c, hc, hl⟩
    · exact mem_directedEdges_iff.mpr ⟨node u [], hu, Or.inl rfl⟩
    · exact mem_directedEdges_iff.mpr ⟨c, hc, Or.inr (ih c hc hl)⟩
/-- Every rightmost leaf edge `(u, v)` belongs to `t.directedEdges`. -/
theorem IsRightmostLeafEdge.mem_directedEdges {α : Type*} {t : OrderedTree α} {u v : α}
    (h : t.IsRightmostLeafEdge u v) : (u, v) ∈ t.directedEdges := h.isLeafEdge.mem_directedEdges

/-- Every ordered tree with at least one child contains a rightmost leaf edge `(u, v)`. -/
theorem exists_rightmost_leaf_edge {α : Type*} {t : OrderedTree α} (hcs : t.children ≠ []) :
    ∃ u v : α, t.IsRightmostLeafEdge u v := by
  induction t with | node r cs ih =>
    rw [children_node] at hcs
    have hsplit := (List.dropLast_append_getLast hcs).symm; have hmem := List.getLast_mem hcs
    rcases hlast : cs.getLast hcs with ⟨u, nil | ⟨d, ds'⟩⟩
    · exact ⟨u, r, (isRightmostLeafEdge_node_iff ..).mpr (.inl ⟨cs.dropLast, hlast ▸ hsplit, rfl⟩)⟩
    · obtain ⟨u', v', hrm⟩ := ih (node u (d :: ds')) (hlast ▸ hmem) (List.cons_ne_nil d ds')
      exact ⟨u', v', (isRightmostLeafEdge_node_iff ..).mpr (.inr ⟨_, hlast ▸ hmem, hrm⟩)⟩

private theorem lt_of_isRightmostLeafEdge_of_mem_edgeFinset {α : Type*} [LinearOrder α]
    {t : OrderedTree α} (hd : t.IsDistinctLabels) (hs : t.IsChildSorted) {u v w : α}
    (hrm : t.IsRightmostLeafEdge u v) (hwv : (w, v) ∈ t.edgeFinset) (hwu : w ≠ u) : w < u := by
  induction t with | node r cs ih =>
    rcases (isRightmostLeafEdge_node_iff r cs u v).mp hrm with ⟨l, rfl, rfl⟩ | ⟨c, hc, hrmc⟩
    · have hw_mem : w ∈ (l ++ [node u []]).map label := (mem_edgeFinset_root_iff hd).mp hwv
      rw [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at hw_mem
      have hpw : (l.map label ++ [u]).Pairwise (· < ·) := by simpa using hs.pairwise_children
      exact (List.pairwise_append.mp hpw).2.2 w (hw_mem.resolve_right hwu) u
        (List.mem_singleton.mpr rfl)
    · obtain ⟨hr_notMem, _, _⟩ := isDistinctLabels_node_iff.mp hd
      have hv_c := snd_mem_preOrderLabels_of_mem_directedEdges hrmc.mem_directedEdges
      have hvr : v ≠ r := fun hEq ↦ hr_notMem c hc (hEq ▸ hv_c)
      rcases mem_directedEdges_iff.mp (mem_edgeFinset_iff.mp hwv) with ⟨d, hd_mem, hEq | hwvd⟩
      · exact absurd (Prod.mk.inj hEq).2 hvr
      · cases hd.eq_of_mem_children_of_mem_preOrderLabels hd_mem hc
          (snd_mem_preOrderLabels_of_mem_directedEdges hwvd) hv_c
        exact ih c hc (hd.of_mem_children hc) (hs.of_mem_children hc) hrmc
          (mem_edgeFinset_iff.mpr hwvd)
private theorem erase_biUnion {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → Finset β)
    (x : β) : (s.biUnion g).erase x = s.biUnion fun a ↦ (g a).erase x := by
  ext y; simp [Finset.mem_erase, Finset.mem_biUnion]; tauto
private theorem image_eq_self_of_forall {β : Type*} [DecidableEq β] {s : Finset β} {f : β → β}
    (hf : ∀ x ∈ s, f x = x) : s.image f = s := by
  ext y; simp only [Finset.mem_image]
  exact ⟨by rintro ⟨x, hx, rfl⟩; rwa [hf x hx], fun hy ↦ ⟨y, hy, hf y hy⟩⟩
private theorem map_eq_self_of_forall {α : Type*} {l : List α} {f : α → α}
    (hf : ∀ x ∈ l, f x = x) : l.map f = l := by simpa using List.map_congr_left (g := id) hf
private theorem toFinset_map {α β : Type*} [DecidableEq α] [DecidableEq β] (l : List α)
    (f : α → β) : (l.map f).toFinset = l.toFinset.image f := by ext y; simp
private theorem fst_mem_of_mem_insert_edgeFinset {α : Type*} [DecidableEq α] {c : OrderedTree α}
    {r : α} {e : α × α} (he : e ∈ insert (c.label, r) c.edgeFinset) : e.1 ∈ c.preOrderLabels :=
  (Finset.mem_insert.mp he).elim (· ▸ c.label_mem_preOrderLabels) fun hec ↦
    fst_mem_preOrderLabels_of_mem_directedEdges (mem_edgeFinset_iff.mp hec)
private theorem image_redirect_insert_eq_self {α : Type*} [DecidableEq α] {c : OrderedTree α}
    {r u v : α} (hru : r ≠ u) (hnu : u ∉ c.preOrderLabels) :
    (insert (c.label, r) c.edgeFinset).image (fun e ↦ (e.1, if e.2 = u then v else e.2)) =
      insert (c.label, r) c.edgeFinset :=
  image_eq_self_of_forall fun ⟨a, b⟩ he ↦ by
    rcases Finset.mem_insert.mp he with hEq | hec
    · cases hEq; simp [hru]
    · simp only [Prod.mk.injEq, ite_eq_right_iff, true_and]
      exact fun hEq ↦ absurd
        (hEq ▸ snd_mem_preOrderLabels_of_mem_directedEdges (mem_edgeFinset_iff.mp hec)) hnu

section DeleteLeaf
variable {α : Type*} [DecidableEq α]
mutual
  /-- Recursively removes every non-root leaf `.node u []` from an ordered tree `t`. -/
  def deleteLeaf : OrderedTree α → α → OrderedTree α
    | .node r cs, u => .node r (deleteLeafList cs u)
  /-- Auxiliary list map removing `.node u []` entries and recursing into remaining children. -/
  def deleteLeafList : List (OrderedTree α) → α → List (OrderedTree α)
    | [], _ => []
    | c :: cs, u =>
      if c = .node u [] then deleteLeafList cs u else deleteLeaf c u :: deleteLeafList cs u
end
private theorem deleteLeafList_eq_filter_map (u : α) :
    ∀ cs : List (OrderedTree α),
      deleteLeafList cs u = (cs.filter (· ≠ node u [])).map fun c ↦ c.deleteLeaf u
  | [] => rfl
  | c :: cs => by
    by_cases hc : c = node u [] <;> simp [deleteLeafList, hc, deleteLeafList_eq_filter_map u cs]
@[simp, grind =] theorem deleteLeaf_node (r : α) (cs : List (OrderedTree α)) (u : α) :
    (node r cs).deleteLeaf u = node r ((cs.filter (· ≠ node u [])).map fun c ↦ c.deleteLeaf u) :=
  congrArg (node r) (deleteLeafList_eq_filter_map u cs)
@[simp, grind =] theorem label_deleteLeaf (t : OrderedTree α) (u : α) :
    (t.deleteLeaf u).label = t.label := by cases t; rfl
private theorem deleteLeaf_eq_self_of_notMem {t : OrderedTree α} {u : α}
    (hu : u ∉ t.preOrderLabels) : t.deleteLeaf u = t := by
  induction t with | node r cs ih =>
    have hnot : ∀ c ∈ cs, u ∉ c.preOrderLabels := fun c hc huc ↦
      hu (mem_preOrderLabels_node_iff.mpr (Or.inr ⟨c, hc, huc⟩))
    have hfilt : cs.filter (· ≠ node u []) = cs := List.filter_eq_self.mpr fun c hc ↦
      decide_eq_true fun hEq ↦ hnot c hc (hEq ▸ List.mem_singleton.mpr rfl)
    rw [deleteLeaf_node, hfilt]
    exact congrArg (node r) (map_eq_self_of_forall fun c hc ↦ ih c hc (hnot c hc))
private theorem flatten_sublist_of_forall {cs : List (OrderedTree α)} {u : α}
    (ih : ∀ c ∈ cs, List.Sublist (c.deleteLeaf u).preOrderLabels c.preOrderLabels) :
    List.Sublist (((cs.filter (· ≠ node u [])).map fun c ↦ c.deleteLeaf u).map
      preOrderLabels).flatten (cs.map preOrderLabels).flatten := by
  induction cs with
  | nil => simp
  | cons c cs ihcs =>
    rw [List.filter_cons]; have hrest := ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)
    split_ifs
    · exact (ih c List.mem_cons_self).append hrest
    · exact hrest.trans (List.sublist_append_right _ _)
private theorem preOrderLabels_deleteLeaf_sublist (t : OrderedTree α) (u : α) :
    List.Sublist (t.deleteLeaf u).preOrderLabels t.preOrderLabels := by
  induction t with | node r cs ih =>
    rw [deleteLeaf_node, preOrderLabels_node, preOrderLabels_node]
    exact (flatten_sublist_of_forall ih).cons_cons r
private theorem vertexFinset_deleteLeaf_subset (t : OrderedTree α) (u : α) :
    (t.deleteLeaf u).vertexFinset ⊆ t.vertexFinset := fun _ hx ↦
  mem_vertexFinset_iff.mpr ((preOrderLabels_deleteLeaf_sublist t u).subset
    (mem_vertexFinset_iff.mp hx))
/-- Deleting leaves preserves `IsDistinctLabels`. -/
theorem isDistinctLabels_deleteLeaf {t : OrderedTree α} (ht : t.IsDistinctLabels) (u : α) :
    (t.deleteLeaf u).IsDistinctLabels := ht.sublist (preOrderLabels_deleteLeaf_sublist t u)
/-- Deleting leaves preserves `IsHeapOrdered`. -/
theorem isHeapOrdered_deleteLeaf [LT α] {t : OrderedTree α} (ht : t.IsHeapOrdered) (u : α) :
    (t.deleteLeaf u).IsHeapOrdered := by
  induction t with | node r cs ih =>
    rw [deleteLeaf_node, isHeapOrdered_node_iff, List.forall_mem_map]
    rw [isHeapOrdered_node_iff] at ht; intro c hc; have hcmem := (List.mem_filter.mp hc).1
    rw [label_deleteLeaf]; exact ⟨(ht c hcmem).1, ih c hcmem (ht c hcmem).2⟩
/-- Deleting leaves preserves `IsNearlyHeapOrdered`. -/
theorem isNearlyHeapOrdered_deleteLeaf [LT α] {t : OrderedTree α} (ht : t.IsNearlyHeapOrdered)
    (u : α) : (t.deleteLeaf u).IsNearlyHeapOrdered := by
  cases t with | node r cs =>
    rw [deleteLeaf_node, isNearlyHeapOrdered_node_iff, List.forall_mem_map]
    exact fun c hc ↦ isHeapOrdered_deleteLeaf (ht c (List.mem_filter.mp hc).1) u
/-- Deleting leaves preserves `IsChildSorted`. -/
theorem isChildSorted_deleteLeaf [LT α] {t : OrderedTree α} (ht : t.IsChildSorted) (u : α) :
    (t.deleteLeaf u).IsChildSorted := by
  induction t with | node r cs ih =>
    rw [deleteLeaf_node, isChildSorted_node_iff, List.forall_mem_map]
    obtain ⟨hpw, hcs⟩ := isChildSorted_node_iff r cs |>.mp ht
    have hmap : (((cs.filter (· ≠ node u [])).map fun c ↦ c.deleteLeaf u).map label) =
        (cs.filter (· ≠ node u [])).map label := by
      rw [List.map_map]; exact List.map_congr_left fun c _ ↦ label_deleteLeaf c u
    rw [hmap]; exact ⟨hpw.sublist (List.filter_sublist.map label),
      fun c hc ↦ ih c (List.mem_filter.mp hc).1 (hcs c (List.mem_filter.mp hc).1)⟩

/-- Deleting leaf `u` along a leaf edge `(u, v)` of a distinct-label tree erases `(u, v)`. -/
theorem edgeFinset_deleteLeaf {t : OrderedTree α} {u v : α} (hd : t.IsDistinctLabels)
    (hl : t.IsLeafEdge u v) : (t.deleteLeaf u).edgeFinset = t.edgeFinset.erase (u, v) := by
  induction t with | node r cs ih =>
    rw [deleteLeaf_node, edgeFinset_node, edgeFinset_node, erase_biUnion, toFinset_map,
      Finset.image_biUnion]
    rcases (isLeafEdge_node_iff r cs u v).mp hl with ⟨hu_cs, rfl⟩ | ⟨c₀, hc₀, hlc₀⟩
    · have hfilt : (cs.filter (· ≠ node u [])).toFinset = cs.toFinset.erase (node u []) := by
        ext c; simp [and_comm]
      have hleaf : (insert ((node u []).label, r) (node u []).edgeFinset).erase (u, r) = ∅ := by
        simp [edgeFinset]
      rw [hfilt]; nth_rw 2 [← Finset.insert_erase (List.mem_toFinset.mpr hu_cs)]
      rw [Finset.biUnion_insert, hleaf, Finset.empty_union]; refine Finset.biUnion_congr rfl ?_
      intro c hc; obtain ⟨hc_ne, hc_mem⟩ := Finset.mem_erase.mp hc
      have hnot : u ∉ c.preOrderLabels := fun huc ↦
        hd.disjoint_preOrderLabels_of_ne (List.mem_toFinset.mp hc_mem) hu_cs hc_ne huc (by simp)
      rw [deleteLeaf_eq_self_of_notMem hnot,
        Finset.erase_eq_of_notMem fun h ↦ hnot (fst_mem_of_mem_insert_edgeFinset h)]
    · have hu_c₀ := fst_mem_preOrderLabels_of_mem_directedEdges hlc₀.mem_directedEdges
      have huc₀_ne : c₀.label ≠ u := fun hEq ↦
        not_mem_directedEdges_label_fst (hd.of_mem_children hc₀) v
          (hEq.symm ▸ hlc₀.mem_directedEdges)
      have hfilt : cs.filter (· ≠ node u []) = cs :=
        List.filter_eq_self.mpr fun c hc ↦ decide_eq_true fun hEq ↦ by
          by_cases hcc₀ : c = c₀
          · subst hcc₀; subst hEq; simp at hlc₀
          · exact hd.disjoint_preOrderLabels_of_ne hc hc₀ hcc₀ (by simp [hEq]) hu_c₀
      rw [hfilt]; refine Finset.biUnion_congr rfl fun c hc ↦ ?_
      have hc_cs := List.mem_toFinset.mp hc; by_cases hcc₀ : c = c₀
      · subst hcc₀; rw [label_deleteLeaf, ih c hc_cs (hd.of_mem_children hc_cs) hlc₀,
          Finset.erase_insert_of_ne fun h : (c.label, r) = (u, v) ↦ huc₀_ne (Prod.mk.inj h).1]
      · have hnot : u ∉ c.preOrderLabels := fun huc ↦
          hd.disjoint_preOrderLabels_of_ne hc_cs hc₀ hcc₀ huc hu_c₀
        rw [deleteLeaf_eq_self_of_notMem hnot,
          Finset.erase_eq_of_notMem fun h ↦ hnot (fst_mem_of_mem_insert_edgeFinset h)]

/-- Deleting leaf `u` along a leaf edge `(u, v)` of a distinct-label tree erases `u`. -/
theorem vertexFinset_deleteLeaf {t : OrderedTree α} {u v : α} (hd : t.IsDistinctLabels)
    (hl : t.IsLeafEdge u v) : (t.deleteLeaf u).vertexFinset = t.vertexFinset.erase u :=
  vertexFinset_eq_erase_of_image_fst hd (mem_edgeFinset_iff.mpr hl.mem_directedEdges)
    (label_deleteLeaf t u) (congrArg (Finset.image Prod.fst) (edgeFinset_deleteLeaf hd hl))

end DeleteLeaf

/-- Sorts a sibling list of ordered trees in nondecreasing order of root label. -/
def sortByLabel {α : Type*} [LinearOrder α] (cs : List (OrderedTree α)) : List (OrderedTree α) :=
  cs.insertionSort fun t₁ t₂ ↦ t₁.label ≤ t₂.label
/-- Replaces any direct child `c ∈ cs` whose label equals `u` by `c.children`. -/
def spliceChild {α : Type*} [DecidableEq α] (cs : List (OrderedTree α)) (u : α) :
    List (OrderedTree α) :=
  cs.flatMap fun c ↦ if c.label = u then c.children else [c]

mutual
  /-- Contracts directed edge `(u, v)` in `t` and sorts `v`'s children in increasing label order. -/
  def contractSorted {α : Type*} [LinearOrder α] : OrderedTree α → α → α → OrderedTree α
    | .node r cs, u, v =>
      if r = v then .node r (sortByLabel (spliceChild cs u))
      else .node r (contractSortedList cs u v)
  /-- Auxiliary list map applying `contractSorted · u v` across a sibling list. -/
  def contractSortedList {α : Type*} [LinearOrder α] :
      List (OrderedTree α) → α → α → List (OrderedTree α)
    | [], _, _ => []
    | c :: cs, u, v => contractSorted c u v :: contractSortedList cs u v
end

section ContractAPI
variable {α : Type*} [LinearOrder α]

private theorem contractSortedList_eq_map (u v : α) :
    ∀ cs : List (OrderedTree α),
      contractSortedList cs u v = cs.map fun c ↦ c.contractSorted u v
  | [] => rfl
  | c :: cs => congrArg (c.contractSorted u v :: ·) (contractSortedList_eq_map u v cs)
private theorem contractSorted_node (r : α) (cs : List (OrderedTree α)) (u v : α) :
    (node r cs).contractSorted u v =
      if r = v then node r (sortByLabel (spliceChild cs u))
      else node r (cs.map fun c ↦ c.contractSorted u v) := by
  dsimp [contractSorted]
  split_ifs <;> [rfl; exact congrArg (node r) (contractSortedList_eq_map u v cs)]
@[simp, grind =] theorem label_contractSorted (t : OrderedTree α) (u v : α) :
    (t.contractSorted u v).label = t.label := by
  cases t; rw [contractSorted_node]; split_ifs <;> rfl

private theorem contractSorted_eq_self_of_snd_notMem {t : OrderedTree α} {u v : α}
    (hv : v ∉ t.preOrderLabels) : t.contractSorted u v = t := by
  induction t with | node r cs ih =>
    have hrv : r ≠ v := fun hEq ↦ hv (hEq ▸ by simp)
    simp only [contractSorted_node, hrv, ↓reduceIte, node.injEq, true_and]
    exact map_eq_self_of_forall fun c hc ↦
      ih c hc fun hvc ↦ hv (mem_preOrderLabels_node_iff.mpr (Or.inr ⟨c, hc, hvc⟩))
private theorem perm_sortByLabel (cs : List (OrderedTree α)) : (sortByLabel cs).Perm cs :=
  List.perm_insertionSort _ cs
private theorem pairwise_le_map_label_sortByLabel (cs : List (OrderedTree α)) :
    ((sortByLabel cs).map label).Pairwise (· ≤ ·) := by
  rw [sortByLabel, List.map_insertionSort (fun t₁ t₂ : OrderedTree α ↦ t₁.label ≤ t₂.label)
    (· ≤ ·) label cs fun _ _ _ _ ↦ Iff.rfl]
  exact List.pairwise_insertionSort _ _
private theorem mem_sortByLabel_spliceChild {cs : List (OrderedTree α)} {u : α}
    {d : OrderedTree α} (hd : d ∈ sortByLabel (spliceChild cs u)) :
    d ∈ cs ∨ ∃ c ∈ cs, d ∈ c.children := by
  obtain ⟨c, hc, hd_c⟩ := List.mem_flatMap.mp ((perm_sortByLabel _).mem_iff.mp hd)
  split_ifs at hd_c; exacts [Or.inr ⟨c, hc, hd_c⟩, Or.inl (List.mem_singleton.mp hd_c ▸ hc)]
private theorem spliceChild_flatten_sublist (cs : List (OrderedTree α)) (u : α) :
    List.Sublist ((spliceChild cs u).map preOrderLabels).flatten
      (cs.map preOrderLabels).flatten := by
  induction cs with
  | nil => simp [spliceChild]
  | cons c cs ih =>
    rw [spliceChild, List.flatMap_cons, ← spliceChild, List.map_append, List.flatten_append,
      List.map_cons, List.flatten_cons]; split_ifs
    · cases c with | node l ds =>
      simp only [children_node, preOrderLabels_node]; exact (List.sublist_cons_self l _).append ih
    · simpa using (List.Sublist.refl c.preOrderLabels).append ih
private theorem exists_perm_sublist_flatten {cs : List (OrderedTree α)} {u v : α}
    (ih : ∀ c ∈ cs, ∃ l, (c.contractSorted u v).preOrderLabels.Perm l ∧
      List.Sublist l c.preOrderLabels) :
    ∃ l, ((cs.map fun c ↦ c.contractSorted u v).map preOrderLabels).flatten.Perm l ∧
      List.Sublist l (cs.map preOrderLabels).flatten := by
  induction cs with
  | nil => exact ⟨[], List.Perm.nil, List.Sublist.slnil⟩
  | cons c cs ihcs =>
    obtain ⟨l₁, hp₁, hs₁⟩ := ih c List.mem_cons_self
    obtain ⟨l₂, hp₂, hs₂⟩ := ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)
    simp only [List.map_cons, List.flatten_cons]; exact ⟨l₁ ++ l₂, hp₁.append hp₂, hs₁.append hs₂⟩
private theorem exists_perm_sublist_contractSorted (t : OrderedTree α) (u v : α) :
    ∃ l, (t.contractSorted u v).preOrderLabels.Perm l ∧ List.Sublist l t.preOrderLabels := by
  induction t with | node r cs ih =>
    rw [contractSorted_node]; split_ifs
    · rw [preOrderLabels_node, preOrderLabels_node]
      exact ⟨r :: ((spliceChild cs u).map preOrderLabels).flatten,
        (((perm_sortByLabel _).map preOrderLabels).flatten).cons r,
        (spliceChild_flatten_sublist cs u).cons_cons r⟩
    · obtain ⟨l, hp, hs⟩ := exists_perm_sublist_flatten ih
      rw [preOrderLabels_node, preOrderLabels_node]; exact ⟨r :: l, hp.cons r, hs.cons_cons r⟩

/-- Sorted edge contraction preserves `IsDistinctLabels`. -/
theorem isDistinctLabels_contractSorted {t : OrderedTree α} (hd : t.IsDistinctLabels) (u v : α) :
    (t.contractSorted u v).IsDistinctLabels := by
  obtain ⟨l, hp, hs⟩ := exists_perm_sublist_contractSorted t u v
  exact hp.nodup_iff.mpr (hd.sublist hs)
private theorem vertexFinset_contractSorted_subset (t : OrderedTree α) (u v : α) :
    (t.contractSorted u v).vertexFinset ⊆ t.vertexFinset := by
  obtain ⟨l, hp, hs⟩ := exists_perm_sublist_contractSorted t u v
  exact fun _ hx ↦ mem_vertexFinset_iff.mpr (hs.subset (hp.subset (mem_vertexFinset_iff.mp hx)))
/-- Sorted edge contraction preserves `IsHeapOrdered`. -/
theorem isHeapOrdered_contractSorted {t : OrderedTree α} (ht : t.IsHeapOrdered) (u v : α) :
    (t.contractSorted u v).IsHeapOrdered := by
  induction t with | node r cs ih =>
    rw [contractSorted_node]; rw [isHeapOrdered_node_iff] at ht; split_ifs
    · rw [isHeapOrdered_node_iff]; intro d hd_mem
      rcases mem_sortByLabel_spliceChild hd_mem with hd_cs | ⟨c, hc, hd_c⟩
      · exact ht d hd_cs
      · exact ⟨lt_trans (ht c hc).1 ((ht c hc).2.lt_label_of_mem_children hd_c),
          (ht c hc).2.of_mem_children hd_c⟩
    · rw [isHeapOrdered_node_iff, List.forall_mem_map]; intro c hc
      rw [label_contractSorted]; exact ⟨(ht c hc).1, ih c hc (ht c hc).2⟩
/-- Sorted edge contraction preserves `IsNearlyHeapOrdered`. -/
theorem isNearlyHeapOrdered_contractSorted {t : OrderedTree α} (ht : t.IsNearlyHeapOrdered)
    (u v : α) : (t.contractSorted u v).IsNearlyHeapOrdered := by
  cases t with | node r cs =>
    rw [contractSorted_node]; rw [isNearlyHeapOrdered_node_iff] at ht; split_ifs
    · rw [isNearlyHeapOrdered_node_iff]; intro d hd_mem
      rcases mem_sortByLabel_spliceChild hd_mem with hd_cs | ⟨c, hc, hd_c⟩
      · exact ht d hd_cs
      · exact (ht c hc).of_mem_children hd_c
    · rw [isNearlyHeapOrdered_node_iff, List.forall_mem_map]
      exact fun c hc ↦ isHeapOrdered_contractSorted (ht c hc) u v
/-- Sorted edge contraction preserves `IsChildSorted` on distinct-label trees. -/
theorem isChildSorted_contractSorted {t : OrderedTree α} (hd : t.IsDistinctLabels)
    (hs : t.IsChildSorted) (u v : α) : (t.contractSorted u v).IsChildSorted := by
  induction t with | node r cs ih =>
    have hd' := isDistinctLabels_contractSorted hd u v
    rw [contractSorted_node] at hd' ⊢; split_ifs with hrv
    · simp only [hrv, ↓reduceIte] at hd'; rw [isChildSorted_node_iff]
      refine ⟨((pairwise_le_map_label_sortByLabel _).and hd'.nodup_map_label_children).imp
        fun h ↦ lt_of_le_of_ne h.1 h.2, fun d hd_mem ↦ ?_⟩
      rcases mem_sortByLabel_spliceChild hd_mem with hd_cs | ⟨c, hc, hd_c⟩
      · exact hs.of_mem_children hd_cs
      · exact (hs.of_mem_children hc).of_mem_children hd_c
    · rw [isChildSorted_node_iff, List.forall_mem_map]
      have hmap : ((cs.map fun c ↦ c.contractSorted u v).map label) = cs.map label := by
        rw [List.map_map]; exact List.map_congr_left fun c _ ↦ label_contractSorted c u v
      rw [hmap]; exact ⟨hs.pairwise_children,
        fun c hc ↦ ih c hc (hd.of_mem_children hc) (hs.of_mem_children hc)⟩

/-- Exact `edgeFinset` of `t.contractSorted u v` when `(u, v) ∈ t.edgeFinset`: `(u, v)` is erased
and every incoming edge `(a, u)` is redirected to `(a, v)`. -/
theorem edgeFinset_contractSorted {t : OrderedTree α} {u v : α}
    (hd : t.IsDistinctLabels) (he : (u, v) ∈ t.edgeFinset) :
    (t.contractSorted u v).edgeFinset =
      (t.edgeFinset.erase (u, v)).image fun e ↦ (e.1, if e.2 = u then v else e.2) := by
  let f : α × α → α × α := fun e ↦ (e.1, if e.2 = u then v else e.2)
  change (t.contractSorted u v).edgeFinset = (t.edgeFinset.erase (u, v)).image f
  induction t with | node r cs ih =>
    obtain ⟨hr_notMem, _, _⟩ := isDistinctLabels_node_iff.mp hd
    rw [contractSorted_node, edgeFinset_node, erase_biUnion, Finset.biUnion_image]
    split_ifs with hrv
    · subst hrv; obtain ⟨c₀, hc₀, hc₀u⟩ : ∃ c ∈ cs, c.label = u := by
        simpa [List.mem_map] using (mem_edgeFinset_root_iff hd).mp he
      have hur : r ≠ u := fun hEq ↦
        hr_notMem c₀ hc₀ (hEq.symm ▸ hc₀u ▸ c₀.label_mem_preOrderLabels)
      have hsort_fin : (sortByLabel (spliceChild cs u)).toFinset = (spliceChild cs u).toFinset :=
        Finset.ext fun _ ↦ by simp only [List.mem_toFinset, (perm_sortByLabel _).mem_iff]
      have hother : ∀ c ∈ cs, c ≠ c₀ → c.label ≠ u ∧
          ((insert (c.label, r) c.edgeFinset).erase (u, r)).image f =
            insert (c.label, r) c.edgeFinset := fun c hc hne ↦ by
        have hnu : u ∉ c.preOrderLabels := fun huc ↦
          hd.disjoint_preOrderLabels_of_ne hc hc₀ hne huc (hc₀u ▸ c₀.label_mem_preOrderLabels)
        refine ⟨fun hEq ↦ hnu (hEq ▸ c.label_mem_preOrderLabels), ?_⟩
        rw [Finset.erase_eq_of_notMem fun h ↦ hnu (fst_mem_of_mem_insert_edgeFinset h)]
        exact image_redirect_insert_eq_self hur hnu
      have hsp_fin : (spliceChild cs u).toFinset = c₀.children.toFinset ∪ cs.toFinset.erase c₀ := by
        ext x; simp only [List.mem_toFinset, spliceChild, List.mem_flatMap, Finset.mem_union,
          Finset.mem_erase, ne_eq]
        refine ⟨fun ⟨c, hc, hx⟩ ↦ ?_, fun h ↦ h.elim (fun hx ↦ ⟨c₀, hc₀, by simp [hc₀u, hx]⟩)
          fun ⟨hne, hc⟩ ↦ ⟨x, hc, by simp [(hother x hc hne).1]⟩⟩
        by_cases hcc₀ : c = c₀
        · subst hcc₀; simp only [hc₀u, ↓reduceIte] at hx; exact Or.inl hx
        · simp only [(hother c hc hcc₀).1, ↓reduceIte, List.mem_singleton] at hx
          exact Or.inr ⟨hx ▸ hcc₀, hx ▸ hc⟩
      have hc₀_img : ((insert (c₀.label, r) c₀.edgeFinset).erase (u, r)).image f =
          c₀.children.toFinset.biUnion fun d ↦ insert (d.label, r) d.edgeFinset := by
        rcases c₀ with ⟨l₀, ds⟩; rw [label_node] at hc₀u; subst l₀
        have hu_ds := (isDistinctLabels_node_iff.mp (hd.of_mem_children hc₀)).1
        have hnot_ur : (u, r) ∉ (node u ds).edgeFinset := fun heur ↦ hr_notMem (node u ds) hc₀
          (snd_mem_preOrderLabels_of_mem_directedEdges (mem_edgeFinset_iff.mp heur))
        rw [label_node, Finset.erase_insert hnot_ur, edgeFinset_node, Finset.biUnion_image,
          children_node]; refine Finset.biUnion_congr rfl fun d hd_mem ↦ ?_
        have hftail : d.edgeFinset.image f = d.edgeFinset :=
          image_eq_self_of_forall fun ⟨a, b⟩ hab ↦ by
            simp only [f, Prod.mk.injEq, ite_eq_right_iff, true_and]
            exact fun hEq ↦ absurd (hEq ▸ snd_mem_preOrderLabels_of_mem_directedEdges
              (mem_edgeFinset_iff.mp hab)) (hu_ds d (List.mem_toFinset.mp hd_mem))
        rw [Finset.image_insert, hftail]; simp [f]
      rw [edgeFinset_node, hsort_fin, hsp_fin, Finset.union_biUnion]
      nth_rw 2 [← Finset.insert_erase (List.mem_toFinset.mpr hc₀)]
      rw [Finset.biUnion_insert, hc₀_img]; congr 1
      exact Finset.biUnion_congr rfl fun c hc ↦ ((hother c
        (List.mem_toFinset.mp (Finset.mem_erase.mp hc).2) (Finset.mem_erase.mp hc).1).2).symm
    · rcases mem_directedEdges_iff.mp (mem_edgeFinset_iff.mp he) with ⟨c₀, hc₀, hEq | hec₀⟩
      · exact absurd (Prod.mk.inj hEq).2.symm hrv
      · have hu_c₀ := fst_mem_preOrderLabels_of_mem_directedEdges hec₀
        have hv_c₀ := snd_mem_preOrderLabels_of_mem_directedEdges hec₀
        have hru : r ≠ u := fun hEq ↦ hr_notMem c₀ hc₀ (hEq ▸ hu_c₀)
        rw [edgeFinset_node, toFinset_map, Finset.image_biUnion]
        refine Finset.biUnion_congr rfl fun c hc_fin ↦ ?_; have hc := List.mem_toFinset.mp hc_fin
        by_cases hcc₀ : c = c₀
        · subst hcc₀; rw [label_contractSorted, ih c hc (hd.of_mem_children hc)
            (mem_edgeFinset_iff.mpr hec₀), Finset.erase_insert_of_ne
            fun h : (c.label, r) = (u, v) ↦ hrv (Prod.mk.inj h).2, Finset.image_insert]
          simp [f, hru]
        · have hnu : u ∉ c.preOrderLabels := fun h ↦
            hd.disjoint_preOrderLabels_of_ne hc hc₀ hcc₀ h hu_c₀
          have hnv : v ∉ c.preOrderLabels := fun h ↦
            hd.disjoint_preOrderLabels_of_ne hc hc₀ hcc₀ h hv_c₀
          rw [contractSorted_eq_self_of_snd_notMem hnv,
            Finset.erase_eq_of_notMem fun h ↦ hnu (fst_mem_of_mem_insert_edgeFinset h)]
          exact (image_redirect_insert_eq_self hru hnu).symm

/-- Contracting `(u, v) ∈ t.edgeFinset` in a distinct-label tree erases `u` from `vertexFinset`. -/
theorem vertexFinset_contractSorted {t : OrderedTree α} {u v : α}
    (hd : t.IsDistinctLabels) (he : (u, v) ∈ t.edgeFinset) :
    (t.contractSorted u v).vertexFinset = t.vertexFinset.erase u := by
  refine vertexFinset_eq_erase_of_image_fst hd he (label_contractSorted t u v) ?_
  rw [edgeFinset_contractSorted hd he, Finset.image_image]; rfl

end ContractAPI

/-! ### 4. Finiteness of Distinct-Label Trees and Concrete Witnesses -/

private def boundedTrees {α : Type*} [DecidableEq α] (S : Finset α) : ℕ → Finset (OrderedTree α)
  | 0 => ∅
  | k + 1 =>
    (Finset.range (S.card + 1)).biUnion fun d ↦ S.biUnion fun r ↦
      (Finset.piList (fun _ : Unit ↦ boundedTrees S k) (List.replicate d ())).image (node r)
private theorem length_le_sum_map_nodeCount {α : Type*} :
    ∀ cs : List (OrderedTree α), cs.length ≤ (cs.map nodeCount).sum
  | [] => Nat.zero_le 0
  | c :: cs => by
    have hc := nodeCount_pos c; have ih := length_le_sum_map_nodeCount cs
    simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
private theorem mem_boundedTrees_of_le {α : Type*} [DecidableEq α] (S : Finset α) :
    ∀ (k : ℕ) {t : OrderedTree α},
      t.IsDistinctLabels → t.vertexFinset ⊆ S → t.nodeCount ≤ k → t ∈ boundedTrees S k
  | 0, t, _, _, hk => absurd (nodeCount_pos t) (by omega)
  | k + 1, node r cs, hd, hS, hk => by
    have hr : r ∈ S := hS (label_mem_vertexFinset (node r cs))
    have hcard : (node r cs).nodeCount ≤ S.card :=
      card_vertexFinset_of_isDistinctLabels hd ▸ Finset.card_le_card hS
    have hlen : cs.length < S.card + 1 := by
      have h1 := length_le_sum_map_nodeCount cs; rw [nodeCount_node] at hcard; omega
    have hpi : cs ∈ Finset.piList (fun _ : Unit ↦ boundedTrees S k)
        (List.replicate cs.length ()) := by
      rw [Finset.mem_piList_iff_forall_and_map_eq (P := (· ∈ boundedTrees S k))
        (w := fun _ ↦ ()) (fun _ x ↦ by simp)]
      refine ⟨fun c hc ↦ mem_boundedTrees_of_le S k (hd.of_mem_children hc)
        (fun x hx ↦ hS (mem_vertexFinset_iff.mpr
          (mem_preOrderLabels_of_mem_children hc (mem_vertexFinset_iff.mp hx)))) ?_, by simp⟩
      have hlt := nodeCount_child_lt (l := r) hc; omega
    simp only [boundedTrees, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨cs.length, hlen, r, hr, cs, hpi, rfl⟩
private theorem finite_setOf_isDistinctLabels_vertexFinset_subset {α : Type*} [DecidableEq α]
    (S : Finset α) : {t : OrderedTree α | t.IsDistinctLabels ∧ t.vertexFinset ⊆ S}.Finite :=
  (boundedTrees S S.card).finite_toSet.subset fun _ ⟨hd, hS⟩ ↦
    mem_boundedTrees_of_le S S.card hd hS
      (card_vertexFinset_of_isDistinctLabels hd ▸ Finset.card_le_card hS)

/-- The set of distinct-label ordered trees on a fixed finite vertex set `S` is finite. -/
theorem finite_setOf_isDistinctLabels_vertexFinset_eq {α : Type*} [DecidableEq α]
    (S : Finset α) : {t : OrderedTree α | t.IsDistinctLabels ∧ t.vertexFinset = S}.Finite :=
  (finite_setOf_isDistinctLabels_vertexFinset_subset S).subset fun _ ⟨hd, hEq⟩ ↦ ⟨hd, hEq.subset⟩

/-- Concrete witness on `OrderedTree ℕ` that is nearly heap-ordered and not heap-ordered. -/
theorem exists_isNearlyHeapOrdered :
    ∃ t : OrderedTree ℕ, t.IsNearlyHeapOrdered ∧ ¬ t.IsHeapOrdered :=
  ⟨node 2 [node 0 [node 1 []]], by decide⟩
/-- Concrete witness on `OrderedTree ℕ` that is not nearly heap-ordered. -/
theorem exists_not_isNearlyHeapOrdered : ∃ t : OrderedTree ℕ, ¬ t.IsNearlyHeapOrdered :=
  ⟨node 0 [node 2 [node 1 []]], by decide⟩
/-- Concrete witness on `OrderedTree ℕ` that is augmented nearly increasing. -/
theorem exists_isAugmentedNearlyIncreasing :
    ∃ t : OrderedTree ℕ, t.IsAugmentedNearlyIncreasing ∧ t.IsDistinctLabels ∧ t.children ≠ [] :=
  ⟨node 2 [node 0 [node 1 []], node 3 []], by decide⟩
/-- Concrete witness on `OrderedTree ℕ` that is neither child-sorted nor augmented nearly
increasing. -/
theorem exists_not_isChildSorted :
    ∃ t : OrderedTree ℕ, ¬ t.IsChildSorted ∧ ¬ t.IsAugmentedNearlyIncreasing :=
  ⟨node 0 [node 2 [], node 1 []], by decide⟩

end OrderedTree

/-! ### 5. Ordered Rooted Forests, Component Partitions, Contractions, and Separation -/

/-- A finite forest of pairwise vertex-disjoint, distinct-label rooted ordered trees over `α`. -/
@[ext]
structure OrderedForest (α : Type*) [DecidableEq α] where
  /-- Finite set of component rooted ordered trees of the forest. -/
  trees : Finset (OrderedTree α)
  /-- Every component tree in `trees` has pairwise distinct vertex labels. -/
  distinct_labels : ∀ t ∈ trees, t.IsDistinctLabels
  /-- Distinct component trees in `trees` have disjoint vertex finsets. -/
  pairwise_disjoint :
    Set.Pairwise (trees : Set (OrderedTree α)) fun t₁ t₂ ↦ Disjoint t₁.vertexFinset t₂.vertexFinset

namespace OrderedForest

section Basic
variable {α : Type*} [DecidableEq α]

/-- Decidable equality on `OrderedForest α` via component-tree finset equality. -/
instance instDecidableEq : DecidableEq (OrderedForest α) :=
  fun D₁ D₂ ↦ decidable_of_iff (D₁.trees = D₂.trees) OrderedForest.ext_iff.symm
/-- Canonical empty forest on `α`. -/
instance instInhabited : Inhabited (OrderedForest α) := ⟨⟨∅, by simp, by simp⟩⟩
/-- Any nonempty label type `α` yields at least two distinct ordered forests. -/
instance instNontrivial [Nonempty α] : Nontrivial (OrderedForest α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨⟨⟨∅, by simp, by simp⟩, ⟨{.node a []}, by simp, by simp⟩, fun h ↦ ?_⟩⟩
  exact (Finset.singleton_nonempty (OrderedTree.node a [])).ne_empty
    (congrArg OrderedForest.trees h).symm

/-- Finite set of all vertex labels occurring across the component trees of `D`. -/
def vertexFinset (D : OrderedForest α) : Finset α := D.trees.biUnion OrderedTree.vertexFinset
@[simp, grind =] theorem mem_vertexFinset_iff {x : α} {D : OrderedForest α} :
    x ∈ D.vertexFinset ↔ ∃ t ∈ D.trees, x ∈ t.vertexFinset := Finset.mem_biUnion
/-- Finite set of root labels of the component trees of `D`. -/
def roots (D : OrderedForest α) : Finset α := D.trees.image OrderedTree.label
@[simp, grind =] theorem mem_roots_iff {r : α} {D : OrderedForest α} :
    r ∈ D.roots ↔ ∃ t ∈ D.trees, t.label = r := Finset.mem_image
/-- Finite set of directed child-to-parent edges `(u, v)` across all component trees of `D`. -/
def edgeFinset (D : OrderedForest α) : Finset (α × α) := D.trees.biUnion OrderedTree.edgeFinset
@[simp, grind =] theorem mem_edgeFinset_iff {e : α × α} {D : OrderedForest α} :
    e ∈ D.edgeFinset ↔ ∃ t ∈ D.trees, e ∈ t.edgeFinset := Finset.mem_biUnion
/-- Total number of directed edges in the ordered forest `D`. -/
def edgeCount (D : OrderedForest α) : ℕ := D.edgeFinset.card

private theorem eq_of_mem_trees_of_mem_vertexFinset (D : OrderedForest α) {t₁ t₂ : OrderedTree α}
    (h₁ : t₁ ∈ D.trees) (h₂ : t₂ ∈ D.trees) {x : α}
    (hx₁ : x ∈ t₁.vertexFinset) (hx₂ : x ∈ t₂.vertexFinset) : t₁ = t₂ := by
  by_contra hne; exact Finset.disjoint_left.mp (D.pairwise_disjoint h₁ h₂ hne) hx₁ hx₂
private theorem label_injOn_trees (D : OrderedForest α) :
    Set.InjOn OrderedTree.label (D.trees : Set (OrderedTree α)) :=
  fun t₁ h₁ t₂ h₂ hEq ↦ D.eq_of_mem_trees_of_mem_vertexFinset h₁ h₂
    t₁.label_mem_vertexFinset (hEq ▸ t₂.label_mem_vertexFinset)
private theorem fst_notMem_roots_of_mem_edgeFinset (D : OrderedForest α) {t₀ : OrderedTree α}
    {u v : α} (ht₀ : t₀ ∈ D.trees) (he : (u, v) ∈ t₀.edgeFinset) : u ∉ D.roots := fun hur ↦ by
  obtain ⟨t, ht, htl⟩ := mem_roots_iff.mp hur
  cases D.eq_of_mem_trees_of_mem_vertexFinset ht ht₀ (htl ▸ t.label_mem_vertexFinset)
    (OrderedTree.fst_mem_vertexFinset_of_mem_edgeFinset he)
  exact OrderedTree.not_mem_directedEdges_label_fst (D.distinct_labels t₀ ht₀) v
    (htl ▸ OrderedTree.mem_edgeFinset_iff.mp he)
@[simp] theorem card_roots (D : OrderedForest α) : D.roots.card = D.trees.card :=
  Finset.card_image_of_injOn D.label_injOn_trees
private theorem pairwiseDisjoint_edgeFinset (D : OrderedForest α) :
    (D.trees : Set (OrderedTree α)).PairwiseDisjoint OrderedTree.edgeFinset :=
  fun _ h₁ _ h₂ hne ↦ Finset.disjoint_left.mpr fun _ he₁ he₂ ↦
    Finset.disjoint_left.mp (D.pairwise_disjoint h₁ h₂ hne)
      (OrderedTree.fst_mem_vertexFinset_of_mem_edgeFinset he₁)
      (OrderedTree.fst_mem_vertexFinset_of_mem_edgeFinset he₂)

/-- Forest Euler identity: `D.edgeCount + #D.trees = #D.vertexFinset`. -/
theorem edgeCount_add_card_trees (D : OrderedForest α) :
    D.edgeCount + D.trees.card = D.vertexFinset.card := by
  rw [edgeCount, edgeFinset, vertexFinset, Finset.card_biUnion D.pairwiseDisjoint_edgeFinset,
    Finset.card_biUnion D.pairwise_disjoint, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hd := D.distinct_labels t ht; have hpos := t.nodeCount_pos
  rw [OrderedTree.card_edgeFinset_of_isDistinctLabels hd,
    OrderedTree.card_vertexFinset_of_isDistinctLabels hd]; omega
/-- Forest edge count expressed as `#D.vertexFinset - #D.trees`. -/
theorem edgeCount_eq_sub (D : OrderedForest α) :
    D.edgeCount = D.vertexFinset.card - D.trees.card := by
  have h := D.edgeCount_add_card_trees; omega

/-- `Finpartition` of `D.vertexFinset` into the vertex finsets of its component trees. -/
def partition (D : OrderedForest α) : Finpartition D.vertexFinset where
  parts := D.trees.image OrderedTree.vertexFinset
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ h₁ _ h₂ hne ↦ by
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp h₂
    exact D.pairwise_disjoint ht₁ ht₂ fun hEq ↦ hne (congrArg OrderedTree.vertexFinset hEq)
  sup_parts := by rw [Finset.sup_image, Function.id_comp, Finset.sup_eq_biUnion]; rfl
  bot_notMem := fun h ↦ by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h; exact t.vertexFinset_nonempty.ne_empty ht
@[simp] theorem parts_partition (D : OrderedForest α) :
    D.partition.parts = D.trees.image OrderedTree.vertexFinset := rfl
/-- The number of parts in `D.partition` equals the number of component trees of `D`. -/
theorem card_partition_parts (D : OrderedForest α) :
    D.partition.parts.card = D.trees.card :=
  Finset.card_image_of_injOn fun t₁ h₁ _ h₂ hEq ↦ D.eq_of_mem_trees_of_mem_vertexFinset h₁ h₂
    t₁.label_mem_vertexFinset (hEq ▸ t₁.label_mem_vertexFinset)

/-- Every vertex `x ∈ D.vertexFinset` belongs to a unique component tree `t ∈ D.trees`. -/
theorem existsUnique_tree_of_mem (D : OrderedForest α) {x : α} (hx : x ∈ D.vertexFinset) :
    ∃! t, t ∈ D.trees ∧ x ∈ t.vertexFinset := by
  obtain ⟨t, ht, hxt⟩ := mem_vertexFinset_iff.mp hx
  exact ⟨t, ⟨ht, hxt⟩, fun t' ⟨ht', hxt'⟩ ↦ D.eq_of_mem_trees_of_mem_vertexFinset ht' ht hxt' hxt⟩
/-- Root label of the unique component tree containing `x`, defaulting to `x` outside `D`. -/
def rootOf (D : OrderedForest α) (x : α) : α :=
  if hx : x ∈ D.vertexFinset then
    (D.trees.choose (x ∈ ·.vertexFinset) (D.existsUnique_tree_of_mem hx)).label
  else x
/-- If `x` belongs to component tree `t ∈ D.trees`, then `D.rootOf x = t.label`. -/
theorem rootOf_eq_label_of_mem (D : OrderedForest α) {t : OrderedTree α} (ht : t ∈ D.trees)
    {x : α} (hx : x ∈ t.vertexFinset) : D.rootOf x = t.label := by
  have hxD : x ∈ D.vertexFinset := mem_vertexFinset_iff.mpr ⟨t, ht, hx⟩
  simp only [rootOf, hxD, ↓reduceDIte]
  have hs := D.trees.choose_spec (x ∈ ·.vertexFinset) (D.existsUnique_tree_of_mem hxD)
  exact congrArg OrderedTree.label (D.eq_of_mem_trees_of_mem_vertexFinset hs.1 ht hs.2 hx)
/-- For every `x ∈ D.vertexFinset`, `D.rootOf x` belongs to `D.roots`. -/
theorem rootOf_mem_roots (D : OrderedForest α) {x : α} (hx : x ∈ D.vertexFinset) :
    D.rootOf x ∈ D.roots := by
  obtain ⟨t, ht, hxt⟩ := mem_vertexFinset_iff.mp hx
  exact D.rootOf_eq_label_of_mem ht hxt ▸ Finset.mem_image_of_mem _ ht
/-- Every root `r ∈ D.roots` is fixed by `D.rootOf`. -/
@[simp] theorem rootOf_of_mem_roots (D : OrderedForest α) {r : α} (hr : r ∈ D.roots) :
    D.rootOf r = r := by
  obtain ⟨t, ht, rfl⟩ := mem_roots_iff.mp hr
  exact D.rootOf_eq_label_of_mem ht t.label_mem_vertexFinset

/-- Increasing forest: every component tree is heap-ordered. -/
def IsIncreasing [LT α] (D : OrderedForest α) : Prop := ∀ t ∈ D.trees, t.IsHeapOrdered
@[simp, grind =] theorem isIncreasing_iff [LT α] (D : OrderedForest α) :
    D.IsIncreasing ↔ ∀ t ∈ D.trees, t.IsHeapOrdered := Iff.rfl
/-- Decidability of `OrderedForest.IsIncreasing` when `<` is decidable. -/
instance instDecidableIsIncreasing [LT α] [DecidableRel (· < · : α → α → Prop)]
    (D : OrderedForest α) : Decidable D.IsIncreasing :=
  inferInstanceAs (Decidable (∀ t ∈ D.trees, t.IsHeapOrdered))
/-- Nearly increasing forest: every component tree is nearly heap-ordered. -/
def IsNearlyIncreasing [LT α] (D : OrderedForest α) : Prop := ∀ t ∈ D.trees, t.IsNearlyHeapOrdered
@[simp, grind =] theorem isNearlyIncreasing_iff [LT α] (D : OrderedForest α) :
    D.IsNearlyIncreasing ↔ ∀ t ∈ D.trees, t.IsNearlyHeapOrdered := Iff.rfl
/-- Decidability of `OrderedForest.IsNearlyIncreasing` when `<` is decidable. -/
instance instDecidableIsNearlyIncreasing [LT α] [DecidableRel (· < · : α → α → Prop)]
    (D : OrderedForest α) : Decidable D.IsNearlyIncreasing :=
  inferInstanceAs (Decidable (∀ t ∈ D.trees, t.IsNearlyHeapOrdered))
/-- Augmented increasing forest: every component tree is heap-ordered and child-sorted. -/
def IsAugmentedIncreasing [LT α] (D : OrderedForest α) : Prop :=
  ∀ t ∈ D.trees, t.IsAugmentedIncreasing
@[simp, grind =] theorem isAugmentedIncreasing_iff [LT α] (D : OrderedForest α) :
    D.IsAugmentedIncreasing ↔ ∀ t ∈ D.trees, t.IsAugmentedIncreasing := Iff.rfl
/-- Decidability of `OrderedForest.IsAugmentedIncreasing` when `<` is decidable. -/
instance instDecidableIsAugmentedIncreasing [LT α] [DecidableRel (· < · : α → α → Prop)]
    (D : OrderedForest α) : Decidable D.IsAugmentedIncreasing :=
  inferInstanceAs (Decidable (∀ t ∈ D.trees, t.IsAugmentedIncreasing))
/-- Augmented nearly increasing forest: every component tree is augmented nearly increasing. -/
def IsAugmentedNearlyIncreasing [LT α] (D : OrderedForest α) : Prop :=
  ∀ t ∈ D.trees, t.IsAugmentedNearlyIncreasing
@[simp, grind =] theorem isAugmentedNearlyIncreasing_iff [LT α] (D : OrderedForest α) :
    D.IsAugmentedNearlyIncreasing ↔ ∀ t ∈ D.trees, t.IsAugmentedNearlyIncreasing := Iff.rfl
/-- Decidability of `OrderedForest.IsAugmentedNearlyIncreasing` when `<` is decidable. -/
instance instDecidableIsAugmentedNearlyIncreasing [LT α] [DecidableRel (· < · : α → α → Prop)]
    (D : OrderedForest α) : Decidable D.IsAugmentedNearlyIncreasing :=
  inferInstanceAs (Decidable (∀ t ∈ D.trees, t.IsAugmentedNearlyIncreasing))

/-- Single-tree ordered forest formed from a distinct-label tree `t`. -/
def ofTree (t : OrderedTree α) (ht : t.IsDistinctLabels) : OrderedForest α :=
  ⟨{t}, by simpa using ht, by simp⟩
@[simp] theorem trees_ofTree (t : OrderedTree α) (ht : t.IsDistinctLabels) :
    (ofTree t ht).trees = {t} := rfl
@[simp] theorem vertexFinset_ofTree (t : OrderedTree α) (ht : t.IsDistinctLabels) :
    (ofTree t ht).vertexFinset = t.vertexFinset := by simp [vertexFinset]
@[simp] theorem roots_ofTree (t : OrderedTree α) (ht : t.IsDistinctLabels) :
    (ofTree t ht).roots = {t.label} := by simp [roots]
@[simp] theorem edgeFinset_ofTree (t : OrderedTree α) (ht : t.IsDistinctLabels) :
    (ofTree t ht).edgeFinset = t.edgeFinset := by simp [edgeFinset]

/-- Discrete ordered forest of isolated single-vertex trees `.node x []` for `x ∈ S`. -/
def discrete (S : Finset α) : OrderedForest α where
  trees := S.image fun x ↦ .node x []
  distinct_labels := Finset.forall_mem_image.mpr fun _ _ ↦ by simp
  pairwise_disjoint := fun _ h₁ _ h₂ hne ↦ by
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp h₂
    refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
    simp only [OrderedTree.vertexFinset_node, List.toFinset_nil, Finset.biUnion_empty,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hz₁ hz₂
    rw [← hz₁, hz₂]
@[simp] theorem vertexFinset_discrete (S : Finset α) : (discrete S).vertexFinset = S := by
  ext x; simp [vertexFinset, discrete]
@[simp] theorem roots_discrete (S : Finset α) : (discrete S).roots = S := by
  ext x; simp [roots, discrete]
@[simp] theorem edgeFinset_discrete (S : Finset α) : (discrete S).edgeFinset = ∅ := by
  ext e; simp [edgeFinset, discrete]
@[simp] theorem edgeCount_discrete (S : Finset α) : (discrete S).edgeCount = 0 := by
  simp [edgeCount]
/-- Every discrete forest is augmented increasing. -/
theorem isAugmentedIncreasing_discrete [LT α] (S : Finset α) : (discrete S).IsAugmentedIncreasing :=
  Finset.forall_mem_image.mpr fun x _ ↦
    ⟨OrderedTree.isHeapOrdered_leaf x, OrderedTree.isChildSorted_leaf x⟩
/-- The set of ordered forests on a fixed finite vertex set `S` is finite. -/
theorem finite_setOf_vertexFinset_eq (S : Finset α) :
    {D : OrderedForest α | D.vertexFinset = S}.Finite := by
  have htree := OrderedTree.finite_setOf_isDistinctLabels_vertexFinset_subset S
  refine Set.Finite.of_finite_image (f := OrderedForest.trees)
    (htree.toFinset.powerset.finite_toSet.subset ?_) fun _ _ _ _ h ↦ OrderedForest.ext h
  rintro _ ⟨D, rfl, rfl⟩; simp only [Finset.mem_coe, Finset.mem_powerset]
  exact fun t ht ↦ (Set.Finite.mem_toFinset htree).mpr ⟨D.distinct_labels t ht,
    fun x hx ↦ mem_vertexFinset_iff.mpr ⟨t, ht, hx⟩⟩

/-- Componentwise deletion of non-root leaf `u` across an ordered forest `D`. -/
def deleteLeaf (D : OrderedForest α) (u : α) : OrderedForest α where
  trees := D.trees.image (·.deleteLeaf u)
  distinct_labels := Finset.forall_mem_image.mpr fun t ht ↦
    OrderedTree.isDistinctLabels_deleteLeaf (D.distinct_labels t ht) u
  pairwise_disjoint := fun _ h₁ _ h₂ hne ↦ by
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp h₂
    exact (D.pairwise_disjoint ht₁ ht₂ fun h ↦ hne (congrArg (·.deleteLeaf u) h)).mono
      (OrderedTree.vertexFinset_deleteLeaf_subset t₁ u)
      (OrderedTree.vertexFinset_deleteLeaf_subset t₂ u)
@[simp] theorem trees_deleteLeaf (D : OrderedForest α) (u : α) :
    (D.deleteLeaf u).trees = D.trees.image (·.deleteLeaf u) := rfl
@[simp] theorem roots_deleteLeaf (D : OrderedForest α) (u : α) :
    (D.deleteLeaf u).roots = D.roots := by ext r; simp [roots]
/-- Leaf deletion preserves the number of component trees in an ordered forest. -/
theorem card_trees_deleteLeaf (D : OrderedForest α) (u : α) :
    (D.deleteLeaf u).trees.card = D.trees.card := by rw [← card_roots, roots_deleteLeaf, card_roots]
/-- Deleting a non-root leaf across an ordered forest preserves `IsAugmentedNearlyIncreasing`. -/
theorem isAugmentedNearlyIncreasing_deleteLeaf [LT α] {D : OrderedForest α}
    (hD : D.IsAugmentedNearlyIncreasing) (u : α) :
    (D.deleteLeaf u).IsAugmentedNearlyIncreasing :=
  Finset.forall_mem_image.mpr fun t ht ↦
    ⟨OrderedTree.isNearlyHeapOrdered_deleteLeaf (hD t ht).1 u,
     OrderedTree.isChildSorted_deleteLeaf (hD t ht).2 u⟩
/-- Deleting leaf `u` along a leaf edge `(u, v)` of `t₀ ∈ D.trees` erases `u` from `D`. -/
theorem vertexFinset_deleteLeaf {D : OrderedForest α} {t₀ : OrderedTree α} {u v : α}
    (ht₀ : t₀ ∈ D.trees) (hl : t₀.IsLeafEdge u v) :
    (D.deleteLeaf u).vertexFinset = D.vertexFinset.erase u := by
  have hu_t₀ := OrderedTree.fst_mem_vertexFinset_of_mem_edgeFinset
    (OrderedTree.mem_edgeFinset_iff.mpr hl.mem_directedEdges)
  rw [vertexFinset, trees_deleteLeaf, Finset.image_biUnion, vertexFinset, OrderedTree.erase_biUnion]
  refine Finset.biUnion_congr rfl fun t ht ↦ ?_
  by_cases htt₀ : t = t₀
  · subst htt₀; exact OrderedTree.vertexFinset_deleteLeaf (D.distinct_labels t ht) hl
  · have hnu : u ∉ t.vertexFinset := fun h ↦
      htt₀ (D.eq_of_mem_trees_of_mem_vertexFinset ht ht₀ h hu_t₀)
    rw [OrderedTree.deleteLeaf_eq_self_of_notMem (mt OrderedTree.mem_vertexFinset_iff.mpr hnu),
      Finset.erase_eq_of_notMem hnu]
/-- Deleting leaf `u` along a leaf edge `(u, v)` of `t₀ ∈ D.trees` decreases `D.edgeCount` by 1. -/
theorem edgeCount_deleteLeaf {D : OrderedForest α} {t₀ : OrderedTree α} {u v : α}
    (ht₀ : t₀ ∈ D.trees) (hl : t₀.IsLeafEdge u v) :
    (D.deleteLeaf u).edgeCount = D.edgeCount - 1 := by
  have huD : u ∈ D.vertexFinset := mem_vertexFinset_iff.mpr ⟨t₀, ht₀,
    OrderedTree.fst_mem_vertexFinset_of_mem_edgeFinset
      (OrderedTree.mem_edgeFinset_iff.mpr hl.mem_directedEdges)⟩
  rw [edgeCount_eq_sub, vertexFinset_deleteLeaf ht₀ hl, card_trees_deleteLeaf,
    Finset.card_erase_of_mem huD, ← D.edgeCount_add_card_trees]; omega

end Basic

section ContractionSeparation
variable {α : Type*} [LinearOrder α]

/-- Componentwise sorted contraction of directed edge `(u, v)` across an ordered forest `D`. -/
def contractSorted (D : OrderedForest α) (u v : α) : OrderedForest α where
  trees := D.trees.image (·.contractSorted u v)
  distinct_labels := Finset.forall_mem_image.mpr fun t ht ↦
    OrderedTree.isDistinctLabels_contractSorted (D.distinct_labels t ht) u v
  pairwise_disjoint := fun _ h₁ _ h₂ hne ↦ by
    obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp h₂
    exact (D.pairwise_disjoint ht₁ ht₂ fun h ↦ hne (congrArg (·.contractSorted u v) h)).mono
      (OrderedTree.vertexFinset_contractSorted_subset t₁ u v)
      (OrderedTree.vertexFinset_contractSorted_subset t₂ u v)
@[simp] theorem trees_contractSorted (D : OrderedForest α) (u v : α) :
    (D.contractSorted u v).trees = D.trees.image (·.contractSorted u v) := rfl
@[simp] theorem roots_contractSorted (D : OrderedForest α) (u v : α) :
    (D.contractSorted u v).roots = D.roots := by ext r; simp [roots]
/-- Sorted contraction preserves the number of component trees in an ordered forest. -/
theorem card_trees_contractSorted (D : OrderedForest α) (u v : α) :
    (D.contractSorted u v).trees.card = D.trees.card := by
  rw [← card_roots, roots_contractSorted, card_roots]
/-- Sorted edge contraction across an ordered forest preserves `IsAugmentedNearlyIncreasing`. -/
theorem isAugmentedNearlyIncreasing_contractSorted {D : OrderedForest α}
    (hD : D.IsAugmentedNearlyIncreasing) (u v : α) :
    (D.contractSorted u v).IsAugmentedNearlyIncreasing :=
  Finset.forall_mem_image.mpr fun t ht ↦
    ⟨OrderedTree.isNearlyHeapOrdered_contractSorted (hD t ht).1 u v,
     OrderedTree.isChildSorted_contractSorted (D.distinct_labels t ht) (hD t ht).2 u v⟩
/-- Contracting `(u, v) ∈ D.edgeFinset` erases `u` from `D.vertexFinset`. -/
theorem vertexFinset_contractSorted {D : OrderedForest α} {u v : α} (he : (u, v) ∈ D.edgeFinset) :
    (D.contractSorted u v).vertexFinset = D.vertexFinset.erase u := by
  obtain ⟨t₀, ht₀, het₀⟩ := mem_edgeFinset_iff.mp he
  have hu_t₀ := OrderedTree.fst_mem_vertexFinset_of_mem_edgeFinset het₀
  have hv_t₀ := OrderedTree.snd_mem_vertexFinset_of_mem_edgeFinset het₀
  rw [vertexFinset, trees_contractSorted, Finset.image_biUnion, vertexFinset,
    OrderedTree.erase_biUnion]
  refine Finset.biUnion_congr rfl fun t ht ↦ ?_
  by_cases htt₀ : t = t₀
  · subst htt₀; exact OrderedTree.vertexFinset_contractSorted (D.distinct_labels t ht) het₀
  · have hnu : u ∉ t.vertexFinset := fun h ↦
      htt₀ (D.eq_of_mem_trees_of_mem_vertexFinset ht ht₀ h hu_t₀)
    have hnv : v ∉ t.vertexFinset := fun h ↦
      htt₀ (D.eq_of_mem_trees_of_mem_vertexFinset ht ht₀ h hv_t₀)
    rw [OrderedTree.contractSorted_eq_self_of_snd_notMem
      (mt OrderedTree.mem_vertexFinset_iff.mpr hnv), Finset.erase_eq_of_notMem hnu]
/-- Contracting `(u, v) ∈ D.edgeFinset` decreases `D.edgeCount` by 1. -/
theorem edgeCount_contractSorted {D : OrderedForest α} {u v : α} (he : (u, v) ∈ D.edgeFinset) :
    (D.contractSorted u v).edgeCount = D.edgeCount - 1 := by
  obtain ⟨t₀, ht₀, het₀⟩ := mem_edgeFinset_iff.mp he
  have huD : u ∈ D.vertexFinset := mem_vertexFinset_iff.mpr
    ⟨t₀, ht₀, OrderedTree.fst_mem_vertexFinset_of_mem_edgeFinset het₀⟩
  rw [edgeCount_eq_sub, vertexFinset_contractSorted he, card_trees_contractSorted,
    Finset.card_erase_of_mem huD, ← D.edgeCount_add_card_trees]; omega

/-- Combinatorial contraction-separation theorem for augmented nearly increasing ordered forests:
given distinct `IsAugmentedNearlyIncreasing` forests `D₁ ≠ D₂` on the same vertices and roots with
`0 < D₁.edgeCount`, some rightmost leaf edge `(u, v)` of `D₁` satisfies `u ∉ D₁.roots`,
`v ∉ D₁.roots → v < u`, `(u, v) ∉ D₂.edgeFinset → (v, u) ∉ D₂.edgeFinset`, and whenever
`(u, v) ∈ D₂.edgeFinset`, `D₁.deleteLeaf u` and `D₂.contractSorted u v` remain distinct
`IsAugmentedNearlyIncreasing` forests on `D₁.vertexFinset.erase u` with roots `D₁.roots` and edge
count `D₁.edgeCount - 1`. -/
theorem exists_rightmost_leaf_edge_and_contract_ne {D₁ D₂ : OrderedForest α}
    (hD₁ : D₁.IsAugmentedNearlyIncreasing) (hD₂ : D₂.IsAugmentedNearlyIncreasing)
    (hne : D₁ ≠ D₂) (hV : D₁.vertexFinset = D₂.vertexFinset) (hR : D₁.roots = D₂.roots)
    (hpos : 0 < D₁.edgeCount) :
    ∃ u v : α,
      ((u, v) ∈ D₁.edgeFinset ∧ (∃ t ∈ D₁.trees, t.IsRightmostLeafEdge u v) ∧
        u ∉ D₁.roots ∧ (v ∉ D₁.roots → v < u)) ∧
      ((u, v) ∉ D₂.edgeFinset → (v, u) ∉ D₂.edgeFinset) ∧
      ((u, v) ∈ D₂.edgeFinset →
        (D₁.deleteLeaf u).IsAugmentedNearlyIncreasing ∧
        (D₂.contractSorted u v).IsAugmentedNearlyIncreasing ∧
        (D₁.deleteLeaf u).vertexFinset = D₁.vertexFinset.erase u ∧
        (D₂.contractSorted u v).vertexFinset = D₁.vertexFinset.erase u ∧
        (D₁.deleteLeaf u).roots = D₁.roots ∧ (D₂.contractSorted u v).roots = D₁.roots ∧
        (D₁.deleteLeaf u).edgeCount = D₁.edgeCount - 1 ∧
        (D₂.contractSorted u v).edgeCount = D₁.edgeCount - 1 ∧
        D₁.deleteLeaf u ≠ D₂.contractSorted u v) := by
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp hpos; obtain ⟨t₁, ht₁, het₁⟩ := mem_edgeFinset_iff.mp he₀
  have hcs₁ : t₁.children ≠ [] := by cases t₁ with | node r cs => rintro rfl; simp at het₁
  obtain ⟨u, v, hrm⟩ := OrderedTree.exists_rightmost_leaf_edge hcs₁
  have hd₁ := D₁.distinct_labels t₁ ht₁; obtain ⟨hnh₁, hs₁⟩ := hD₁ t₁ ht₁
  have huv_dir₁ := hrm.mem_directedEdges
  have huv_t₁ : (u, v) ∈ t₁.edgeFinset := OrderedTree.mem_edgeFinset_iff.mpr huv_dir₁
  have hu_t₁ := OrderedTree.fst_mem_vertexFinset_of_mem_edgeFinset huv_t₁
  have hv_t₁ := OrderedTree.snd_mem_vertexFinset_of_mem_edgeFinset huv_t₁
  have hu_not_roots := D₁.fst_notMem_roots_of_mem_edgeFinset ht₁ huv_t₁
  have hv_lt : v ∉ D₁.roots → v < u := fun hvr ↦
    OrderedTree.lt_of_isNearlyHeapOrdered_of_mem_directedEdges hnh₁ huv_dir₁ fun hEq ↦
      hvr (hEq ▸ Finset.mem_image_of_mem _ ht₁)
  have hvu_not : (v, u) ∉ D₂.edgeFinset := fun hvu₂ ↦ by
    obtain ⟨t₂, ht₂, hvu_t₂⟩ := mem_edgeFinset_iff.mp hvu₂
    exact lt_asymm (hv_lt (hR ▸ D₂.fst_notMem_roots_of_mem_edgeFinset ht₂ hvu_t₂))
      (OrderedTree.lt_of_isNearlyHeapOrdered_of_mem_directedEdges (hD₂ t₂ ht₂).1
        (OrderedTree.mem_edgeFinset_iff.mp hvu_t₂) fun hEq ↦
        (hR ▸ hu_not_roots) (hEq ▸ Finset.mem_image_of_mem _ ht₂))
  refine ⟨u, v, ⟨mem_edgeFinset_iff.mpr ⟨t₁, ht₁, huv_t₁⟩, ⟨t₁, ht₁, hrm⟩, hu_not_roots, hv_lt⟩,
    fun _ ↦ hvu_not, fun huv₂ ↦ ?_⟩
  have hec_eq : D₂.edgeCount = D₁.edgeCount := by
    rw [D₂.edgeCount_eq_sub, D₁.edgeCount_eq_sub, hV, ← D₁.card_roots, hR, D₂.card_roots]
  refine ⟨isAugmentedNearlyIncreasing_deleteLeaf hD₁ u,
    isAugmentedNearlyIncreasing_contractSorted hD₂ u v,
    vertexFinset_deleteLeaf ht₁ hrm.isLeafEdge, hV ▸ vertexFinset_contractSorted huv₂,
    roots_deleteLeaf D₁ u, hR ▸ roots_contractSorted D₂ u v,
    edgeCount_deleteLeaf ht₁ hrm.isLeafEdge, hec_eq ▸ edgeCount_contractSorted huv₂, fun hEq ↦ ?_⟩
  obtain ⟨t₂, ht₂, huv_t₂⟩ := mem_edgeFinset_iff.mp huv₂
  have hd₂ := D₂.distinct_labels t₂ ht₂; obtain ⟨hnh₂, hs₂⟩ := hD₂ t₂ ht₂
  have huv_ne : u ≠ v := OrderedTree.ne_of_mem_directedEdges hd₁ huv_dir₁
  have hv_t₂ := OrderedTree.snd_mem_vertexFinset_of_mem_edgeFinset huv_t₂
  have hs_eq : t₁.deleteLeaf u = t₂.contractSorted u v :=
    (D₁.deleteLeaf u).eq_of_mem_trees_of_mem_vertexFinset (Finset.mem_image_of_mem _ ht₁)
      (hEq.symm ▸ Finset.mem_image_of_mem _ ht₂)
      (OrderedTree.vertexFinset_deleteLeaf hd₁ hrm.isLeafEdge ▸
        Finset.mem_erase.mpr ⟨huv_ne.symm, hv_t₁⟩)
      (OrderedTree.vertexFinset_contractSorted hd₂ huv_t₂ ▸
        Finset.mem_erase.mpr ⟨huv_ne.symm, hv_t₂⟩)
  have hl₁₂ : t₁.label = t₂.label := by simpa using congrArg OrderedTree.label hs_eq
  have he_eq : t₁.edgeFinset.erase (u, v) =
      (t₂.edgeFinset.erase (u, v)).image fun e ↦ (e.1, if e.2 = u then v else e.2) := by
    have h := congrArg OrderedTree.edgeFinset hs_eq
    rwa [OrderedTree.edgeFinset_deleteLeaf hd₁ hrm.isLeafEdge,
      OrderedTree.edgeFinset_contractSorted hd₂ huv_t₂] at h
  by_cases hwu : ∃ w, (w, u) ∈ t₂.edgeFinset
  · obtain ⟨w, hwu_t₂⟩ := hwu
    have hu_lt_w : u < w := OrderedTree.lt_of_isNearlyHeapOrdered_of_mem_directedEdges hnh₂
      (OrderedTree.mem_edgeFinset_iff.mp hwu_t₂)
      fun hEq ↦ (hR ▸ hu_not_roots) (hEq ▸ Finset.mem_image_of_mem _ ht₂)
    have hwv_mem : (w, v) ∈ t₁.edgeFinset.erase (u, v) := he_eq ▸ Finset.mem_image.mpr
      ⟨(w, u), Finset.mem_erase.mpr ⟨fun h ↦ huv_ne (Prod.mk.inj h).2, hwu_t₂⟩, by simp⟩
    exact lt_asymm hu_lt_w (OrderedTree.lt_of_isRightmostLeafEdge_of_mem_edgeFinset hd₁ hs₁ hrm
      (Finset.mem_of_mem_erase hwv_mem) (ne_of_gt hu_lt_w))
  · have himg : ((t₂.edgeFinset.erase (u, v)).image fun e ↦ (e.1, if e.2 = u then v else e.2)) =
        t₂.edgeFinset.erase (u, v) := OrderedTree.image_eq_self_of_forall fun ⟨a, b⟩ hab ↦ by
      simp only [Prod.mk.injEq, ite_eq_right_iff, true_and]
      exact fun hbu ↦ absurd ⟨a, hbu ▸ Finset.mem_of_mem_erase hab⟩ hwu
    have ht₁₂ : t₁ = t₂ := OrderedTree.ext_of_isChildSorted_edgeFinset hd₁ hd₂ hs₁ hs₂ hl₁₂
      (by rw [← Finset.insert_erase huv_t₁, he_eq, himg, Finset.insert_erase huv_t₂])
    have hsub : D₁.trees ⊆ D₂.trees := fun t ht ↦ by
      by_cases htt₁ : t = t₁
      · exact htt₁ ▸ ht₁₂ ▸ ht₂
      · have hnu : u ∉ t.vertexFinset := fun hut ↦
          htt₁ (D₁.eq_of_mem_trees_of_mem_vertexFinset ht ht₁ hut hu_t₁)
        have htdel : t.deleteLeaf u = t := OrderedTree.deleteLeaf_eq_self_of_notMem
          (mt OrderedTree.mem_vertexFinset_iff.mpr hnu)
        have ht_in : t ∈ (D₂.contractSorted u v).trees :=
          hEq ▸ htdel ▸ Finset.mem_image_of_mem (·.deleteLeaf u) ht
        obtain ⟨r, hr, hrt⟩ := Finset.mem_image.mp ht_in
        have hrt₂ : r ≠ t₂ := fun hrt₂_eq ↦ htt₁ <| D₁.label_injOn_trees ht ht₁ <| by
          rw [← hrt, OrderedTree.label_contractSorted, hrt₂_eq, hl₁₂]
        have hnv : v ∉ r.vertexFinset := fun hvr ↦
          hrt₂ (D₂.eq_of_mem_trees_of_mem_vertexFinset hr ht₂ hvr hv_t₂)
        rw [OrderedTree.contractSorted_eq_self_of_snd_notMem
          (mt OrderedTree.mem_vertexFinset_iff.mpr hnv)] at hrt; exact hrt ▸ hr
    exact hne (OrderedForest.ext (Finset.eq_of_subset_of_card_le hsub
      (by rw [← D₁.card_roots, hR, D₂.card_roots])))

end ContractionSeparation

section ForestWitnesses

/-- Concrete augmented nearly increasing forest on `ℕ` with positive edge count, not increasing. -/
theorem exists_isAugmentedNearlyIncreasing :
    ∃ D : OrderedForest ℕ, D.IsAugmentedNearlyIncreasing ∧ ¬ D.IsIncreasing ∧ 0 < D.edgeCount :=
  ⟨ofTree (.node 2 [.node 0 [.node 1 []]]) (by decide), by decide⟩
/-- Concrete ordered forest on `ℕ` that is not augmented nearly increasing. -/
theorem exists_not_isAugmentedNearlyIncreasing :
    ∃ D : OrderedForest ℕ, ¬ D.IsAugmentedNearlyIncreasing :=
  ⟨ofTree (.node 0 [.node 2 [], .node 1 []]) (by decide), by decide⟩
/-- Concrete non-vacuity witness for `exists_rightmost_leaf_edge_and_contract_ne` on `ℕ`. -/
theorem exists_distinct_same_vertices_roots :
    ∃ D₁ D₂ : OrderedForest ℕ, D₁.IsAugmentedNearlyIncreasing ∧ D₂.IsAugmentedNearlyIncreasing ∧
      D₁ ≠ D₂ ∧ D₁.vertexFinset = D₂.vertexFinset ∧ D₁.roots = D₂.roots ∧ 0 < D₁.edgeCount :=
  ⟨ofTree (.node 0 [.node 1 [], .node 2 []]) (by decide),
   ofTree (.node 0 [.node 1 [.node 2 []]]) (by decide), by decide⟩

end ForestWitnesses

end OrderedForest

end
