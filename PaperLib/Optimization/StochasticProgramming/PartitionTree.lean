module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Partition.Finpartition
public import PaperLib.Optimization.StochasticProgramming.PartitionJensen

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Partition Refinement Trees and Recursive Leaf-Sum Evaluation

Reusable multi-way cell-tree infrastructure for dynamic partition refinement in stochastic
optimization:

1. **Partition refinement trees (`PartTree`)**: inductive cell trees with `.leaf cell` and
   `.node cell children`, `rootCell`, `leavesList`, structural partition validity
   `IsPartitionTree` (nonempty leaves, nonempty child lists on internal nodes, pairwise disjoint
   child root cells whose union equals each parent cell), convenient binary constructor
   `PartTree.branch`, and conversion `toPartition : Finpartition T.rootCell`.
2. **Conditional parent-to-child edge probabilities and recursive epigraph evaluation**:
   `condEdgeProb p Δ Δ' = cellProb p Δ' / cellProb p Δ` (totalized to `0` when `cellProb p Δ = 0`),
   the exact cancellation identity `condEdgeProb_mul_parentProb` valid on zero-probability cells,
   recursive tree-epigraph evaluation `treeEpiEval`, leafwise monotonicity `treeEpiEval_mono`, and
   the exact root-to-leaf probability-weighted sum identities `cellProb_mul_treeEpiEval` and
   `treeEpiEval_eq_sum_leaves`.
3. **Concrete two-leaf and multi-way partition tree witnesses**:
   `exists_nontrivial_partTree_leaf_sum` on `{0, 2}` and `exists_multiway_partTree_leaf_sum` on a
   3-way branch.

## Main declarations

- `Optimization.PartTree`, `Optimization.PartTree.branch`, `Optimization.PartTree.rootCell`,
  `Optimization.PartTree.IsPartitionTree`, `Optimization.PartTree.leavesList`,
  `Optimization.PartTree.toPartition`.
- `Optimization.PartTree.condEdgeProb`, `Optimization.PartTree.condEdgeProb_mul_parentProb`,
  `Optimization.PartTree.treeEpiEval`, `Optimization.PartTree.treeEpiEval_mono`,
  `Optimization.PartTree.cellProb_mul_treeEpiEval`,
  `Optimization.PartTree.treeEpiEval_eq_sum_leaves`.
- `Optimization.exists_nontrivial_partTree_leaf_sum`,
  `Optimization.exists_multiway_partTree_leaf_sum`.

## References

* Samuel Affar, Hugh Medal, *A Successive Refinement Algorithm for Tri-Level Stochastic
  Defender-Attacker Problems with Decision-Dependent Probability Distributions*,
  arXiv:2409.08385 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Optimization

open scoped BigOperators

section PartitionTree

/-- Multi-way tree of finite support cells modeling recursive partition refinement. -/
inductive PartTree (E : Type*) where
  | /-- A leaf node holding a single finite support cell. -/
    leaf (cell : Finset E) : PartTree E
  | /-- An internal node splitting `cell` into a finite list of child subtrees `children`. -/
    node (cell : Finset E) (children : List (PartTree E)) : PartTree E

namespace PartTree

variable {E : Type*}

private theorem indList {P : PartTree E → Prop}
    (hleaf : ∀ cell, P (.leaf cell))
    (hnode : ∀ cell children, (∀ ch ∈ children, P ch) → P (.node cell children)) :
    ∀ (children : List (PartTree E)) (ch : PartTree E), ch ∈ children → P ch
  | [], _, h => nomatch h
  | hd :: tl, ch, h => by
    rcases List.mem_cons.mp h with hhd | htl
    · subst hhd
      cases ch with
      | leaf c => exact hleaf c
      | node c cs => exact hnode c cs (indList hleaf hnode cs)
    · exact indList hleaf hnode tl ch htl

/-- Custom structural induction principle for multi-way `PartTree E`. -/
@[induction_eliminator]
theorem ind {P : PartTree E → Prop}
    (leaf : ∀ cell, P (.leaf cell))
    (node : ∀ cell children, (∀ ch ∈ children, P ch) → P (.node cell children)) :
    ∀ T : PartTree E, P T
  | .leaf cell => leaf cell
  | .node cell children => node cell children (indList leaf node children)

/-- Binary branch constructor splitting `cell` into two child subtrees `left` and `right`. -/
def branch (cell : Finset E) (left right : PartTree E) : PartTree E :=
  .node cell [left, right]

lemma branch_def (cell : Finset E) (left right : PartTree E) :
    branch cell left right = .node cell [left, right] := rfl

/-- The finite cell associated with the root node of `T`. -/
def rootCell : PartTree E → Finset E
  | .leaf cell => cell
  | .node cell _ => cell

lemma rootCell_def (T : PartTree E) :
    T.rootCell = match T with | .leaf cell => cell | .node cell _ => cell := rfl

@[simp, grind =] lemma rootCell_leaf (cell : Finset E) :
    (PartTree.leaf cell).rootCell = cell := rfl

@[simp, grind =] lemma rootCell_node (cell : Finset E) (children : List (PartTree E)) :
    (PartTree.node cell children).rootCell = cell := rfl

@[simp, grind =] lemma rootCell_branch (cell : Finset E) (left right : PartTree E) :
    (PartTree.branch cell left right).rootCell = cell := rfl

mutual
  /-- Structural validity predicate for a multi-way partition refinement tree `T`: every leaf is
  nonempty, and every internal node has a nonempty list of valid child subtrees whose root cells are
  pairwise disjoint and union to `cell`. -/
  def IsPartitionTree [DecidableEq E] : PartTree E → Prop
    | .leaf cell => cell.Nonempty
    | .node cell children =>
        children ≠ [] ∧
        isPartitionTreeList children ∧
        children.Pairwise (fun a b ↦ Disjoint a.rootCell b.rootCell) ∧
        (children.foldr (fun ch acc ↦ ch.rootCell ∪ acc) ∅) = cell

  /-- Validity of a list of child partition trees. -/
  def isPartitionTreeList [DecidableEq E] : List (PartTree E) → Prop
    | [] => True
    | ch :: cs => IsPartitionTree ch ∧ isPartitionTreeList cs
end

lemma isPartitionTreeList_def [DecidableEq E] (cs : List (PartTree E)) :
    isPartitionTreeList cs =
      match cs with | [] => True | ch :: cs => IsPartitionTree ch ∧ isPartitionTreeList cs := by
  cases cs <;> rfl

@[simp, grind =] theorem isPartitionTreeList_iff [DecidableEq E] :
    ∀ (cs : List (PartTree E)), isPartitionTreeList cs ↔ ∀ ch ∈ cs, IsPartitionTree ch
  | [] => by simp [isPartitionTreeList]
  | ch :: cs => by
      simp [isPartitionTreeList, isPartitionTreeList_iff cs, List.mem_cons]

@[simp, grind =] lemma isPartitionTree_leaf [DecidableEq E] (cell : Finset E) :
    IsPartitionTree (PartTree.leaf cell) ↔ cell.Nonempty := by
  rw [IsPartitionTree]

@[simp, grind =] lemma isPartitionTree_node [DecidableEq E] (cell : Finset E)
    (children : List (PartTree E)) :
    IsPartitionTree (PartTree.node cell children) ↔
      children ≠ [] ∧
      (∀ ch ∈ children, IsPartitionTree ch) ∧
      children.Pairwise (fun a b ↦ Disjoint a.rootCell b.rootCell) ∧
      (children.foldr (fun ch acc ↦ ch.rootCell ∪ acc) ∅) = cell := by
  rw [IsPartitionTree, isPartitionTreeList_iff]

@[simp, grind =] lemma isPartitionTree_branch [DecidableEq E] (cell : Finset E)
    (left right : PartTree E) :
    IsPartitionTree (PartTree.branch cell left right) ↔
      IsPartitionTree left ∧ IsPartitionTree right ∧
      Disjoint left.rootCell right.rootCell ∧ left.rootCell ∪ right.rootCell = cell := by
  simp only [branch, isPartitionTree_node, ne_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.pairwise_cons, List.Pairwise.nil, and_true, List.foldr_cons,
    List.foldr_nil, Finset.union_empty]
  tauto

mutual
  /-- Ordered list of leaf cells of a partition tree `T`. -/
  def leavesList : PartTree E → List (Finset E)
    | .leaf cell => [cell]
    | .node _ children => leavesListList children

  /-- Flattened list of leaf cells across child subtrees. -/
  def leavesListList : List (PartTree E) → List (Finset E)
    | [] => []
    | ch :: cs => leavesList ch ++ leavesListList cs
end

lemma leavesListList_def (cs : List (PartTree E)) :
    leavesListList cs =
      match cs with | [] => [] | ch :: cs => leavesList ch ++ leavesListList cs := by
  cases cs <;> rfl

@[simp, grind =] theorem leavesListList_eq_flatMap :
    ∀ cs : List (PartTree E), leavesListList cs = cs.flatMap leavesList
  | [] => rfl
  | ch :: cs => by
      simp [leavesListList, List.flatMap_cons, leavesListList_eq_flatMap cs]

@[simp, grind =] lemma leavesList_leaf (cell : Finset E) :
    (PartTree.leaf cell).leavesList = [cell] := rfl

@[simp, grind =] lemma leavesList_node (cell : Finset E) (children : List (PartTree E)) :
    (PartTree.node cell children).leavesList = children.flatMap leavesList := by
  rw [leavesList, leavesListList_eq_flatMap]

@[simp, grind =] lemma leavesList_branch (cell : Finset E) (left right : PartTree E) :
    (PartTree.branch cell left right).leavesList = left.leavesList ++ right.leavesList := by
  simp [branch, leavesList_node]

/-- Every leaf cell of a valid `PartTree` is nonempty. -/
theorem nonempty_of_mem_leavesList [DecidableEq E]
    {T : PartTree E} (hT : IsPartitionTree T) {Δ : Finset E} (hmem : Δ ∈ T.leavesList) :
    Δ.Nonempty := by
  induction T generalizing Δ with
  | leaf cell =>
    rw [isPartitionTree_leaf] at hT
    simp only [leavesList_leaf, List.mem_singleton] at hmem
    rw [hmem]
    exact hT
  | node cell children ih =>
    rw [isPartitionTree_node] at hT
    rw [leavesList_node, List.mem_flatMap] at hmem
    obtain ⟨ch, hch, hΔ⟩ := hmem
    exact ih ch hch (hT.2.1 ch hch) hΔ

/-- Every leaf cell of a valid `PartTree` is a subset of `T.rootCell`. -/
theorem subset_rootCell_of_mem_leavesList [DecidableEq E]
    {T : PartTree E} (hT : IsPartitionTree T) {Δ : Finset E} (hmem : Δ ∈ T.leavesList) :
    Δ ⊆ T.rootCell := by
  have hfold_sub : ∀ (cs : List (PartTree E)) {ch : PartTree E}, ch ∈ cs →
      ch.rootCell ⊆ cs.foldr (fun c acc ↦ c.rootCell ∪ acc) ∅ := by
    intro cs ch hch
    induction cs with
    | nil => nomatch hch
    | cons hd tl ihtl =>
      rcases List.mem_cons.mp hch with rfl | htl
      · exact Finset.subset_union_left
      · exact (ihtl htl).trans Finset.subset_union_right
  induction T generalizing Δ with
  | leaf cell =>
    simp only [leavesList_leaf, List.mem_singleton] at hmem
    rw [hmem, rootCell_leaf]
  | node cell children ih =>
    rw [isPartitionTree_node] at hT
    rw [leavesList_node, List.mem_flatMap] at hmem
    obtain ⟨ch, hch, hΔ⟩ := hmem
    rw [rootCell_node, ← hT.2.2.2]
    exact (ih ch hch (hT.2.1 ch hch) hΔ).trans (hfold_sub children hch)

private theorem pairwise_disjoint_flatMap_leavesList [DecidableEq E] :
    ∀ {cs : List (PartTree E)},
      (∀ ch ∈ cs, IsPartitionTree ch) →
      cs.Pairwise (fun a b ↦ Disjoint a.rootCell b.rootCell) →
      (∀ ch ∈ cs, ch.leavesList.Pairwise Disjoint) →
      (cs.flatMap leavesList).Pairwise Disjoint
  | [], _, _, _ => List.Pairwise.nil
  | hd :: tl, hvalid, hpw, hrec => by
    rw [List.pairwise_cons] at hpw
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hrec hd List.mem_cons_self,
      pairwise_disjoint_flatMap_leavesList (fun c hc ↦ hvalid c (List.mem_cons_of_mem hd hc))
        hpw.2 (fun c hc ↦ hrec c (List.mem_cons_of_mem hd hc)),
      ?_⟩
    intro Δ₁ hΔ₁ Δ₂ hΔ₂
    rw [List.mem_flatMap] at hΔ₂
    obtain ⟨ch, hch, hΔ₂⟩ := hΔ₂
    have hdisj := hpw.1 ch hch
    exact hdisj.mono
      (subset_rootCell_of_mem_leavesList (hvalid hd List.mem_cons_self) hΔ₁)
      (subset_rootCell_of_mem_leavesList (hvalid ch (List.mem_cons_of_mem hd hch)) hΔ₂)

/-- `T.leavesList` is pairwise disjoint for every valid `PartTree`. -/
theorem pairwise_disjoint_leavesList [DecidableEq E]
    {T : PartTree E} (hT : IsPartitionTree T) : T.leavesList.Pairwise Disjoint := by
  induction T with
  | leaf cell =>
    rw [leavesList_leaf]
    exact List.pairwise_singleton _ _
  | node cell children ih =>
    rw [isPartitionTree_node] at hT
    rw [leavesList_node]
    exact pairwise_disjoint_flatMap_leavesList hT.2.1 hT.2.2.1
      fun ch hch ↦ ih ch hch (hT.2.1 ch hch)

private theorem sup_flatMap_leavesList [DecidableEq E] :
    ∀ (cs : List (PartTree E)),
      (∀ ch ∈ cs, ch.leavesList.toFinset.sup id = ch.rootCell) →
      (cs.flatMap leavesList).toFinset.sup id = cs.foldr (fun ch acc ↦ ch.rootCell ∪ acc) ∅
  | [], _ => by simp
  | hd :: tl, hsup => by
    rw [List.flatMap_cons, List.toFinset_append, Finset.sup_union,
      hsup hd List.mem_cons_self,
      sup_flatMap_leavesList tl fun c hc ↦ hsup c (List.mem_cons_of_mem hd hc),
      List.foldr_cons]

/-- Union of all leaves of a valid `PartTree` equals `T.rootCell`. -/
theorem sup_leavesList [DecidableEq E] {T : PartTree E} (hT : IsPartitionTree T) :
    T.leavesList.toFinset.sup id = T.rootCell := by
  induction T with
  | leaf cell =>
    rw [leavesList_leaf, rootCell_leaf]
    simp
  | node cell children ih =>
    rw [isPartitionTree_node] at hT
    rw [leavesList_node, rootCell_node, ← hT.2.2.2]
    exact sup_flatMap_leavesList children fun ch hch ↦ ih ch hch (hT.2.1 ch hch)

/-- The `Finpartition` of `T.rootCell` induced by the leaves of a valid `PartTree`. -/
def toPartition [DecidableEq E] (T : PartTree E) (hT : IsPartitionTree T) :
    Finpartition T.rootCell where
  parts := T.leavesList.toFinset
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hne
    change A ∈ T.leavesList.toFinset at hA
    change B ∈ T.leavesList.toFinset at hB
    rw [List.mem_toFinset] at hA hB
    have hpw := pairwise_disjoint_leavesList hT
    have hmem : ∀ {l : List (Finset E)}, l.Pairwise Disjoint →
        ∀ {X Y : Finset E}, X ∈ l → Y ∈ l → X ≠ Y → Disjoint X Y := by
      intro l hl
      induction l with
      | nil => intro _ _ hX; simp at hX
      | cons hd tl ih =>
        intro X Y hX hY hXY
        rw [List.pairwise_cons] at hl
        simp only [List.mem_cons] at hX hY
        rcases hX with rfl | hX <;> rcases hY with rfl | hY
        · exact absurd rfl hXY
        · exact hl.1 _ hY
        · exact (hl.1 _ hX).symm
        · exact ih hl.2 hX hY hXY
    exact hmem hpw hA hB hne
  sup_parts := sup_leavesList hT
  bot_notMem := by
    intro hbot
    rw [List.mem_toFinset] at hbot
    exact (nonempty_of_mem_leavesList hT hbot).ne_empty rfl

@[simp, grind =] lemma toPartition_parts [DecidableEq E] (T : PartTree E)
    (hT : IsPartitionTree T) :
    (T.toPartition hT).parts = T.leavesList.toFinset := rfl

/-- Conditional transition probability along a tree edge `Δ' ⊆ Δ`: `cellProb p Δ' / cellProb p Δ`
(totalized to `0` when `cellProb p Δ = 0`). -/
noncomputable def condEdgeProb (p : E → ℝ) (Δ Δ' : Finset E) : ℝ :=
  cellProb p Δ' / cellProb p Δ

lemma condEdgeProb_def (p : E → ℝ) (Δ Δ' : Finset E) :
    condEdgeProb p Δ Δ' = cellProb p Δ' / cellProb p Δ := rfl

@[simp, grind =] lemma condEdgeProb_apply (p : E → ℝ) (Δ Δ' : Finset E) :
    condEdgeProb p Δ Δ' = cellProb p Δ' / cellProb p Δ := rfl

/-- Conditional probability multiplication identity: whenever `Δ' ⊆ Δ ⊆ Ξ` and `p` is a
probability distribution on `Ξ`, `condEdgeProb p Δ Δ' * cellProb p Δ = cellProb p Δ'`. -/
theorem condEdgeProb_mul_parentProb {Ξ Δ Δ' : Finset E} {p : E → ℝ}
    (hp : IsFiniteProbDist Ξ p) (hΔ : Δ ⊆ Ξ) (hsub : Δ' ⊆ Δ) :
    condEdgeProb p Δ Δ' * cellProb p Δ = cellProb p Δ' := by
  by_cases h0 : cellProb p Δ = 0
  · have hnn : 0 ≤ cellProb p Δ' := cellProb_nonneg hp (hsub.trans hΔ)
    have hle : cellProb p Δ' ≤ cellProb p Δ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun ξ hξ _ ↦ hp.nonneg (hΔ hξ)
    have h0' : cellProb p Δ' = 0 := le_antisymm (hle.trans h0.le) hnn
    rw [condEdgeProb_apply, h0, div_zero, zero_mul, h0']
  · rw [condEdgeProb_apply, div_mul_cancel₀ _ h0]

mutual
  /-- Recursive tree-epigraph evaluation propagating leaf values `v Δ` upward via conditional edge
  probabilities across arbitrary finite branching. -/
  noncomputable def treeEpiEval (p : E → ℝ) (v : Finset E → ℝ) : PartTree E → ℝ
    | .leaf cell => v cell
    | .node cell children => treeEpiEvalList p v cell children

  /-- Weighted sum of child `treeEpiEval` values across `children` relative to parent `cell`. -/
  noncomputable def treeEpiEvalList (p : E → ℝ) (v : Finset E → ℝ) (cell : Finset E) :
      List (PartTree E) → ℝ
    | [] => 0
    | ch :: cs => condEdgeProb p cell ch.rootCell * treeEpiEval p v ch +
        treeEpiEvalList p v cell cs
end

lemma treeEpiEvalList_def (p : E → ℝ) (v : Finset E → ℝ) (cell : Finset E)
    (cs : List (PartTree E)) :
    treeEpiEvalList p v cell cs =
      match cs with
      | [] => 0
      | ch :: cs => condEdgeProb p cell ch.rootCell * treeEpiEval p v ch +
          treeEpiEvalList p v cell cs := by
  cases cs <;> rw [treeEpiEvalList]

@[simp, grind =] theorem treeEpiEvalList_eq_sum (p : E → ℝ) (v : Finset E → ℝ) (cell : Finset E) :
    ∀ cs : List (PartTree E),
      treeEpiEvalList p v cell cs =
        (cs.map fun ch ↦ condEdgeProb p cell ch.rootCell * treeEpiEval p v ch).sum
  | [] => by simp [treeEpiEvalList]
  | ch :: cs => by
      simp only [treeEpiEvalList, List.map_cons, List.sum_cons, treeEpiEvalList_eq_sum p v cell cs]

@[simp, grind =] lemma treeEpiEval_leaf (p : E → ℝ) (v : Finset E → ℝ) (cell : Finset E) :
    treeEpiEval p v (.leaf cell) = v cell := by
  rw [treeEpiEval]

@[simp, grind =] lemma treeEpiEval_node (p : E → ℝ) (v : Finset E → ℝ) (cell : Finset E)
    (children : List (PartTree E)) :
    treeEpiEval p v (.node cell children) =
      (children.map fun ch ↦ condEdgeProb p cell ch.rootCell * treeEpiEval p v ch).sum := by
  rw [treeEpiEval, treeEpiEvalList_eq_sum]

@[simp, grind =] lemma treeEpiEval_branch (p : E → ℝ) (v : Finset E → ℝ) (cell : Finset E)
    (left right : PartTree E) :
    treeEpiEval p v (.branch cell left right) =
      condEdgeProb p cell left.rootCell * treeEpiEval p v left +
        condEdgeProb p cell right.rootCell * treeEpiEval p v right := by
  simp [branch, treeEpiEval_node]

private theorem foldr_union_subset [DecidableEq E] :
    ∀ {cs : List (PartTree E)} {ch : PartTree E},
      ch ∈ cs → ch.rootCell ⊆ cs.foldr (fun c acc ↦ c.rootCell ∪ acc) ∅
  | [], _, h => nomatch h
  | hd :: tl, ch, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact Finset.subset_union_left
    · exact (foldr_union_subset htl).trans Finset.subset_union_right

/-- Monotonicity of `treeEpiEval` in the leaf values `v ≤ w` whenever `p` is a probability
distribution on `Ξ ⊇ T.rootCell`. -/
theorem treeEpiEval_mono [DecidableEq E] {Ξ : Finset E} {p : E → ℝ} (hp : IsFiniteProbDist Ξ p)
    {v w : Finset E → ℝ} {T : PartTree E} (hT : IsPartitionTree T) (hsub : T.rootCell ⊆ Ξ)
    (hvw : ∀ Δ ∈ T.leavesList, v Δ ≤ w Δ) :
    treeEpiEval p v T ≤ treeEpiEval p w T := by
  induction T with
  | leaf cell =>
    rw [treeEpiEval_leaf, treeEpiEval_leaf]
    exact hvw cell (by simp)
  | node cell children ih =>
    rw [isPartitionTree_node] at hT
    rw [rootCell_node] at hsub
    rw [treeEpiEval_node, treeEpiEval_node]
    have hlist : ∀ cs : List (PartTree E),
        (∀ ch ∈ cs, ch ∈ children) →
        (cs.map fun ch ↦ condEdgeProb p cell ch.rootCell * treeEpiEval p v ch).sum ≤
          (cs.map fun ch ↦ condEdgeProb p cell ch.rootCell * treeEpiEval p w ch).sum := by
      intro cs hcs
      induction cs with
      | nil => simp
      | cons ch tl ihtl =>
        have hch : ch ∈ children := hcs ch List.mem_cons_self
        have hsubCh : ch.rootCell ⊆ cell := hT.2.2.2 ▸ foldr_union_subset hch
        have hcond : 0 ≤ condEdgeProb p cell ch.rootCell :=
          div_nonneg (cellProb_nonneg hp (hsubCh.trans hsub)) (cellProb_nonneg hp hsub)
        have ihch := ih ch hch (hT.2.1 ch hch) (hsubCh.trans hsub) fun Δ hΔ ↦
          hvw Δ (by rw [leavesList_node, List.mem_flatMap]; exact ⟨ch, hch, hΔ⟩)
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (mul_le_mul_of_nonneg_left ihch hcond)
          (ihtl fun c hc ↦ hcs c (List.mem_cons_of_mem ch hc))
    exact hlist children fun _ h ↦ h

private theorem sum_flatMap_disjoint_leaves [DecidableEq E] (f : Finset E → ℝ) :
    ∀ {cs : List (PartTree E)},
      (∀ ch ∈ cs, IsPartitionTree ch) →
      cs.Pairwise (fun a b ↦ Disjoint a.rootCell b.rootCell) →
      (cs.map fun ch ↦ ∑ Δ ∈ ch.leavesList.toFinset, f Δ).sum =
        ∑ Δ ∈ (cs.flatMap leavesList).toFinset, f Δ
  | [], _, _ => by simp
  | hd :: tl, hvalid, hpw => by
    rw [List.pairwise_cons] at hpw
    have hdisj : Disjoint hd.leavesList.toFinset (tl.flatMap leavesList).toFinset := by
      rw [Finset.disjoint_left]
      intro Δ hL hR
      rw [List.mem_toFinset] at hL hR
      rw [List.mem_flatMap] at hR
      obtain ⟨ch, hch, hΔR⟩ := hR
      obtain ⟨ξ, hξ⟩ := nonempty_of_mem_leavesList (hvalid hd List.mem_cons_self) hL
      exact Finset.disjoint_left.mp (hpw.1 ch hch)
        (subset_rootCell_of_mem_leavesList (hvalid hd List.mem_cons_self) hL hξ)
        (subset_rootCell_of_mem_leavesList (hvalid ch (List.mem_cons_of_mem hd hch)) hΔR hξ)
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.toFinset_append,
      Finset.sum_union hdisj,
      sum_flatMap_disjoint_leaves f (fun c hc ↦ hvalid c (List.mem_cons_of_mem hd hc)) hpw.2]

/-- Recursive tree-epigraph identity: for any valid partition tree `T` with `T.rootCell ⊆ Ξ`,
`cellProb p T.rootCell * treeEpiEval p v T = ∑ Δ ∈ T.leavesList.toFinset, cellProb p Δ * v Δ`. -/
theorem cellProb_mul_treeEpiEval [DecidableEq E] {Ξ : Finset E} {p : E → ℝ}
    (hp : IsFiniteProbDist Ξ p) (v : Finset E → ℝ) (T : PartTree E) (hT : IsPartitionTree T)
    (hsub : T.rootCell ⊆ Ξ) :
    cellProb p T.rootCell * treeEpiEval p v T =
      ∑ Δ ∈ T.leavesList.toFinset, cellProb p Δ * v Δ := by
  induction T with
  | leaf cell => simp
  | node cell children ih =>
    rw [isPartitionTree_node] at hT
    rw [rootCell_node] at hsub
    rw [rootCell_node, treeEpiEval_node, leavesList_node]
    have hsum_terms :
        cellProb p cell *
            (children.map fun ch ↦ condEdgeProb p cell ch.rootCell * treeEpiEval p v ch).sum =
          (children.map fun ch ↦ ∑ Δ ∈ ch.leavesList.toFinset, cellProb p Δ * v Δ).sum := by
      have haux : ∀ cs : List (PartTree E), (∀ ch ∈ cs, ch ∈ children) →
          cellProb p cell *
              (cs.map fun ch ↦ condEdgeProb p cell ch.rootCell * treeEpiEval p v ch).sum =
            (cs.map fun ch ↦ ∑ Δ ∈ ch.leavesList.toFinset, cellProb p Δ * v Δ).sum := by
        intro cs hcs
        induction cs with
        | nil => simp
        | cons ch tl ihtl =>
          have hch : ch ∈ children := hcs ch List.mem_cons_self
          have hsubCh : ch.rootCell ⊆ cell := hT.2.2.2 ▸ foldr_union_subset hch
          have ihch := ih ch hch (hT.2.1 ch hch) (hsubCh.trans hsub)
          have hterm : cellProb p cell * (condEdgeProb p cell ch.rootCell * treeEpiEval p v ch) =
              cellProb p ch.rootCell * treeEpiEval p v ch := by
            rw [← mul_assoc, mul_comm (cellProb p cell),
              condEdgeProb_mul_parentProb hp hsub hsubCh]
          simp only [List.map_cons, List.sum_cons, mul_add]
          rw [hterm, ihch, ihtl fun c hc ↦ hcs c (List.mem_cons_of_mem ch hc)]
      exact haux children fun _ h ↦ h
    rw [hsum_terms, sum_flatMap_disjoint_leaves (fun Δ ↦ cellProb p Δ * v Δ) hT.2.1 hT.2.2.1]

/-- For a valid partition tree covering the whole support `T.rootCell = Ξ`, `treeEpiEval p v T`
equals `∑ Δ ∈ (T.toPartition hT).parts, cellProb p Δ * v Δ`. -/
theorem treeEpiEval_eq_sum_leaves [DecidableEq E] {Ξ : Finset E} {p : E → ℝ}
    (hp : IsFiniteProbDist Ξ p) (v : Finset E → ℝ) (T : PartTree E) (hT : IsPartitionTree T)
    (hRoot : T.rootCell = Ξ) :
    treeEpiEval p v T = ∑ Δ ∈ (T.toPartition hT).parts, cellProb p Δ * v Δ := by
  have hmul := cellProb_mul_treeEpiEval hp v T hT (hRoot ▸ le_rfl)
  have hprob : cellProb p T.rootCell = 1 := by
    rw [hRoot, cellProb_apply, hp.sum_eq_one]
  rw [hprob, one_mul, ← toPartition_parts T hT] at hmul
  exact hmul

end PartTree

/-- Concrete two-leaf `PartTree` witness on `{0, 2} ⊆ ℝ` verifying `IsPartitionTree` and
`treeEpiEval_eq_sum_leaves`. -/
theorem exists_nontrivial_partTree_leaf_sum :
    ∃ (Ξ : Finset ℝ) (p : ℝ → ℝ) (T : PartTree ℝ) (hT : T.IsPartitionTree),
      IsFiniteProbDist Ξ p ∧ T.rootCell = Ξ ∧ (T.toPartition hT).parts.card = 2 ∧
        PartTree.treeEpiEval p (fun Δ ↦ (cellMean p Δ) ^ 2) T = 2 := by
  let Ξ : Finset ℝ := {0, 2}
  let p : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let T : PartTree ℝ := .branch Ξ (.leaf {0}) (.leaf {2})
  have h02 : (0 : ℝ) ≠ 2 := by norm_num
  have hT : T.IsPartitionTree := by
    rw [PartTree.isPartitionTree_branch, PartTree.isPartitionTree_leaf,
      PartTree.isPartitionTree_leaf]
    refine ⟨Finset.singleton_nonempty 0, Finset.singleton_nonempty 2, ?_, ?_⟩
    · simp [h02]
    · ext x
      simp [Ξ]
  have hp : IsFiniteProbDist Ξ p := by
    refine ⟨fun _ _ ↦ by positivity, ?_⟩
    rw [Finset.sum_pair h02]
    norm_num [p]
  have hcard : (T.toPartition hT).parts.card = 2 := by
    have hne : ({0} : Finset ℝ) ≠ {2} := by
      intro h
      have hmem : (0 : ℝ) ∈ ({2} : Finset ℝ) := h ▸ Finset.mem_singleton_self 0
      exact h02 (Finset.mem_singleton.mp hmem)
    simp [T, hne]
  have heval : PartTree.treeEpiEval p (fun Δ ↦ (cellMean p Δ) ^ 2) T = 2 := by
    rw [PartTree.treeEpiEval_eq_sum_leaves hp _ T hT rfl, PartTree.toPartition_parts,
      PartTree.leavesList_branch, PartTree.leavesList_leaf, PartTree.leavesList_leaf]
    have hne : ({0} : Finset ℝ) ≠ {2} := by
      intro h
      have hmem : (0 : ℝ) ∈ ({2} : Finset ℝ) := h ▸ Finset.mem_singleton_self 0
      exact h02 (Finset.mem_singleton.mp hmem)
    have hfin : ([({0} : Finset ℝ), {2}] : List (Finset ℝ)).toFinset = {{0}, {2}} := by ext; simp
    change ∑ Δ ∈ ([({0} : Finset ℝ), {2}] : List (Finset ℝ)).toFinset,
        cellProb p Δ * cellMean p Δ ^ 2 = 2
    rw [hfin, Finset.sum_pair hne]
    simp only [cellProb_apply, cellMean_apply, Finset.sum_singleton, smul_eq_mul]
    norm_num [p]
  exact ⟨Ξ, p, T, hT, hp, rfl, hcard, heval⟩

/-- Concrete 3-way branching `PartTree` witness on `{0, 1, 2} ⊆ ℝ` with uniform distribution
verifying `IsPartitionTree` and `treeEpiEval_eq_sum_leaves`. -/
theorem exists_multiway_partTree_leaf_sum :
    ∃ (Ξ : Finset ℝ) (p : ℝ → ℝ) (T : PartTree ℝ) (hT : T.IsPartitionTree),
      IsFiniteProbDist Ξ p ∧ T.rootCell = Ξ ∧ (T.toPartition hT).parts.card = 3 ∧
        PartTree.treeEpiEval p (fun Δ ↦ (cellMean p Δ) ^ 2) T = 5 / 3 := by
  let Ξ : Finset ℝ := {0, 1, 2}
  let p : ℝ → ℝ := fun _ ↦ (1 / 3 : ℝ)
  let T : PartTree ℝ := .node Ξ [.leaf {0}, .leaf {1}, .leaf {2}]
  have h01 : (0 : ℝ) ≠ 1 := by norm_num
  have h02 : (0 : ℝ) ≠ 2 := by norm_num
  have h12 : (1 : ℝ) ≠ 2 := by norm_num
  have hT : T.IsPartitionTree := by
    rw [PartTree.isPartitionTree_node]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro ch hch
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
      rcases hch with rfl | rfl | rfl <;>
        exact (PartTree.isPartitionTree_leaf _).mpr (Finset.singleton_nonempty _)
    · simp [h01, h02, h12]
    · ext x
      simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty, PartTree.rootCell_leaf,
        Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, Ξ]
  have hp : IsFiniteProbDist Ξ p := by
    refine ⟨fun _ _ ↦ by positivity, ?_⟩
    have h0mem : (0 : ℝ) ∉ ({1, 2} : Finset ℝ) := by simp [h01, h02]
    rw [Finset.sum_insert h0mem, Finset.sum_pair h12]
    norm_num [p]
  have hleaves : T.leavesList = [{0}, {1}, {2}] := by
    simp [T, PartTree.leavesList_node, PartTree.leavesList_leaf]
  have hcard : (T.toPartition hT).parts.card = 3 := by
    have hs01 : ({0} : Finset ℝ) ≠ {1} := by
      intro h; exact h01 (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self 0))
    have hs02 : ({0} : Finset ℝ) ≠ {2} := by
      intro h; exact h02 (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self 0))
    have hs12 : ({1} : Finset ℝ) ≠ {2} := by
      intro h; exact h12 (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self 1))
    have hfin : ([({0} : Finset ℝ), {1}, {2}] : List (Finset ℝ)).toFinset =
        {{0}, {1}, {2}} := by ext; simp
    rw [PartTree.toPartition_parts, hleaves, hfin,
      Finset.card_insert_of_notMem (by simp [hs01, hs02]), Finset.card_pair hs12]
  have heval : PartTree.treeEpiEval p (fun Δ ↦ (cellMean p Δ) ^ 2) T = 5 / 3 := by
    have hs01 : ({0} : Finset ℝ) ≠ {1} := by
      intro h; exact h01 (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self 0))
    have hs02 : ({0} : Finset ℝ) ≠ {2} := by
      intro h; exact h02 (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self 0))
    have hs12 : ({1} : Finset ℝ) ≠ {2} := by
      intro h; exact h12 (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self 1))
    rw [PartTree.treeEpiEval_eq_sum_leaves hp _ T hT rfl, PartTree.toPartition_parts, hleaves]
    have hfin : ([({0} : Finset ℝ), {1}, {2}] : List (Finset ℝ)).toFinset =
        {{0}, {1}, {2}} := by ext; simp
    rw [hfin, Finset.sum_insert (by simp [hs01, hs02]), Finset.sum_pair hs12]
    simp only [cellProb_apply, cellMean_apply, Finset.sum_singleton, smul_eq_mul]
    norm_num [p]
  exact ⟨Ξ, p, T, hT, hp, rfl, hcard, heval⟩

end PartitionTree

end Optimization
