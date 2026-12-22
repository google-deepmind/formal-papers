module

public import PaperLib.Combinatorics.RecursiveTree.OrderedForest
public import PaperLib.Combinatorics.RecursiveTree.LevelStructure
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Subtree Contour Grafting, Pre-Order Indexing, and Plane Rooted Tree Enumeration

Extends `OrderedTree α` (building on `LevelStructure.lean`'s functorial `OrderedTree.map`) with
general subtree contour grafting and parent-slot lookup (`OrderedTree.graftAtSlot`,
`OrderedTree.parentAtSlot`), inverse subtree extraction (`OrderedTree.extractSubtree`), canonical
pre-order vertex indexing (`OrderedTree.indexFrom`, `OrderedTree.indexPreOrder`), Catalan
enumeration of unlabeled plane rooted trees (`OrderedTree.planeTreesOfSize`), and ladders and
corollas (`OrderedTree.IsLadder`, `OrderedTree.IsCorolla`, `OrderedTree.ladderTree`,
`OrderedTree.corollaTree`).

## Main declarations
- `OrderedTree.graftAtSlot`, `OrderedTree.graftInChildren`,
  `OrderedTree.graftAtSlot_leaf_eq_insertAtSlot`, `OrderedTree.nodeCount_graftAtSlot`,
  `OrderedTree.slotCount_graftAtSlot`, `OrderedTree.map_graftAtSlot`,
  `OrderedTree.preOrderLabels_graftAtSlot_perm`, `OrderedTree.vertexFinset_graftAtSlot`,
  `OrderedTree.isDistinctLabels_graftAtSlot_iff`, `OrderedTree.parentAtSlot`,
  `OrderedTree.parentAtSlot_mem_preOrderLabels`, `OrderedTree.directedEdges_graftAtSlot_perm`,
  `OrderedTree.edgeFinset_graftAtSlot`.
- `OrderedTree.extractSubtree`, `OrderedTree.extractSubtreeInChildren`,
  `OrderedTree.graftAtSlot_of_extractSubtree`, `OrderedTree.extractSubtree_graftAtSlot`,
  `OrderedTree.exists_extractSubtree_of_mem_directedEdges`.
- `OrderedTree.indexFrom`, `OrderedTree.indexPreOrder`, `OrderedTree.preOrderLabels_indexFrom`,
  `OrderedTree.isDistinctLabels_indexFrom`, `OrderedTree.vertexFinset_indexFrom`,
  `OrderedTree.map_unit_indexFrom`, `OrderedTree.indexPreOrder_injective`.
- `OrderedTree.planeTreesOfSize`, `OrderedTree.mem_planeTreesOfSize_iff`,
  `OrderedTree.card_planeTreesOfSize_succ`, `OrderedTree.IsLadder`, `OrderedTree.IsCorolla`,
  `OrderedTree.ladderTree`, `OrderedTree.corollaTree`,
  `OrderedTree.filter_isLadder_planeTreesOfSize`, `OrderedTree.filter_isCorolla_planeTreesOfSize`,
  `OrderedTree.ladderTree_two_ne_corollaTree_two`.

## References

* Michael Borinsky, Gerald V. Dunne, Karen Yeats, *Tree-tubings and the combinatorics of
  resurgent Dyson-Schwinger equations*, arXiv:2408.15883 (2024) (source licensed under CC BY
  4.0).
-/
@[expose] public section
namespace OrderedTree
/-! ### 1. Subtree Contour Grafting and Parent-Slot Lookup -/


section Grafting
variable {α β : Type*}

mutual
  /-- Grafts `t₁` into `t₂` as a new child subtree at 1-indexed contour slot `pos`. -/
  def graftAtSlot : OrderedTree α → ℕ → OrderedTree α → OrderedTree α
    | .node r cs, pos, t₁ => .node r (graftInChildren cs pos t₁)

  /-- Auxiliary subtree contour grafting across sibling subtrees at 1-indexed contour slot `pos`. -/
  def graftInChildren : List (OrderedTree α) → ℕ → OrderedTree α → List (OrderedTree α)
    | [], _, t₁ => [t₁]
    | c :: cs, pos, t₁ =>
      if pos ≤ 1 then t₁ :: c :: cs
      else if pos ≤ c.slotCount + 1 then graftAtSlot c (pos - 1) t₁ :: cs
      else c :: graftInChildren cs (pos - (c.slotCount + 1)) t₁
end

/-- Definitional characterization of `OrderedTree.graftAtSlot`. -/
theorem graftAtSlot_def (t₂ : OrderedTree α) (pos : ℕ) (t₁ : OrderedTree α) :
    t₂.graftAtSlot pos t₁ = node t₂.label (graftInChildren t₂.children pos t₁) := by cases t₂; rfl

@[simp, grind =] theorem graftAtSlot_node (r : α) (cs : List (OrderedTree α)) (pos : ℕ)
    (t₁ : OrderedTree α) : (node r cs).graftAtSlot pos t₁ = node r (graftInChildren cs pos t₁) :=
  rfl

@[simp, grind =] theorem graftInChildren_nil (pos : ℕ) (t₁ : OrderedTree α) :
    graftInChildren ([] : List (OrderedTree α)) pos t₁ = [t₁] := rfl

@[simp, grind =] theorem graftInChildren_cons (c : OrderedTree α) (cs : List (OrderedTree α))
    (pos : ℕ) (t₁ : OrderedTree α) :
    graftInChildren (c :: cs) pos t₁ =
      if pos ≤ 1 then t₁ :: c :: cs
      else if pos ≤ c.slotCount + 1 then c.graftAtSlot (pos - 1) t₁ :: cs
      else c :: graftInChildren cs (pos - (c.slotCount + 1)) t₁ := rfl

private theorem graftInChildren_cons_of_le_one {c : OrderedTree α} {cs : List (OrderedTree α)}
    {pos : ℕ} (hp : pos ≤ 1) (t₁ : OrderedTree α) :
    graftInChildren (c :: cs) pos t₁ = t₁ :: c :: cs := by
  rw [graftInChildren_cons]; split_ifs; rfl

private theorem graftInChildren_cons_of_lt_le {c : OrderedTree α} {cs : List (OrderedTree α)}
    {pos : ℕ} (hp₁ : 1 < pos) (hp₂ : pos ≤ c.slotCount + 1) (t₁ : OrderedTree α) :
    graftInChildren (c :: cs) pos t₁ = c.graftAtSlot (pos - 1) t₁ :: cs := by
  rw [graftInChildren_cons]; split_ifs <;> first | rfl | omega

private theorem graftInChildren_cons_of_gt {c : OrderedTree α} {cs : List (OrderedTree α)}
    {pos : ℕ} (hp : c.slotCount + 1 < pos) (t₁ : OrderedTree α) :
    graftInChildren (c :: cs) pos t₁ = c :: graftInChildren cs (pos - (c.slotCount + 1)) t₁ := by
  rw [graftInChildren_cons]; split_ifs <;> first | rfl | omega

/-- Grafting a leaf `node x []` coincides with leaf contour insertion `insertAtSlot`. -/
@[simp, grind =] theorem graftAtSlot_leaf_eq_insertAtSlot (t : OrderedTree α) (pos : ℕ) (x : α) :
    t.graftAtSlot pos (node x []) = t.insertAtSlot pos x := by
  induction t generalizing pos with | node r cs ih =>
    rw [graftAtSlot_node, insertAtSlot_node]; congr 1
    induction cs generalizing pos with
    | nil => rfl
    | cons c cs ihcs =>
      rw [graftInChildren_cons, insertInChildren_cons]; split_ifs
      · rfl
      · rw [ih c List.mem_cons_self]
      · rw [ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))]

@[simp, grind =] theorem label_graftAtSlot (t₂ : OrderedTree α) (pos : ℕ) (t₁ : OrderedTree α) :
    (t₂.graftAtSlot pos t₁).label = t₂.label := by cases t₂; rfl

private theorem sum_map_nodeCount_graftInChildren (cs : List (OrderedTree α)) (t₁ : OrderedTree α)
    (ih : ∀ c ∈ cs, ∀ pos, (c.graftAtSlot pos t₁).nodeCount = c.nodeCount + t₁.nodeCount)
    (pos : ℕ) :
    ((graftInChildren cs pos t₁).map nodeCount).sum = (cs.map nodeCount).sum + t₁.nodeCount := by
  induction cs generalizing pos with
  | nil => simp
  | cons c cs ihcs =>
    by_cases hp₁ : pos ≤ 1
    · rw [graftInChildren_cons_of_le_one hp₁]; simp only [List.map_cons, List.sum_cons]; omega
    · by_cases hp₂ : pos ≤ c.slotCount + 1
      · rw [graftInChildren_cons_of_lt_le (by omega) hp₂]
        simp only [List.map_cons, List.sum_cons, ih c List.mem_cons_self]; omega
      · rw [graftInChildren_cons_of_gt (by omega)]
        simp only [List.map_cons, List.sum_cons,
          ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))]; omega

/-- Subtree contour grafting adds the vertex counts of `t₂` and `t₁`. -/
@[simp, grind =] theorem nodeCount_graftAtSlot (t₂ : OrderedTree α) (pos : ℕ) (t₁ : OrderedTree α) :
    (t₂.graftAtSlot pos t₁).nodeCount = t₂.nodeCount + t₁.nodeCount := by
  induction t₂ generalizing pos with | node r cs ih =>
    rw [graftAtSlot_node, nodeCount_node, nodeCount_node,
      sum_map_nodeCount_graftInChildren cs t₁ ih pos]; omega

/-- Subtree contour grafting increases the contour slot count of `t₂` by `2 * t₁.nodeCount`. -/
@[simp, grind =] theorem slotCount_graftAtSlot (t₂ : OrderedTree α) (pos : ℕ) (t₁ : OrderedTree α) :
    (t₂.graftAtSlot pos t₁).slotCount = t₂.slotCount + 2 * t₁.nodeCount := by
  have h := t₂.one_le_nodeCount; rw [slotCount_def, slotCount_def, nodeCount_graftAtSlot]; omega

/-- Functoriality of `OrderedTree.graftAtSlot` under `OrderedTree.map`. -/
@[simp, grind =] theorem map_graftAtSlot (f : α → β) (t₂ : OrderedTree α) (pos : ℕ)
    (t₁ : OrderedTree α) :
    (t₂.graftAtSlot pos t₁).map f = (t₂.map f).graftAtSlot pos (t₁.map f) := by
  induction t₂ generalizing pos with | node r cs ih =>
    rw [graftAtSlot_node, map_node, map_node, graftAtSlot_node]; congr 1
    induction cs generalizing pos with
    | nil => simp
    | cons c cs ihcs =>
      simp only [List.map_cons, graftInChildren_cons, slotCount_map]; split_ifs
      · simp
      · simp [ih c List.mem_cons_self]
      · simp [ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))]

private theorem flatten_map_preOrderLabels_graftInChildren_perm (cs : List (OrderedTree α))
    (t₁ : OrderedTree α)
    (ih : ∀ c ∈ cs, ∀ pos,
      (c.graftAtSlot pos t₁).preOrderLabels.Perm (t₁.preOrderLabels ++ c.preOrderLabels))
    (pos : ℕ) :
    ((graftInChildren cs pos t₁).map preOrderLabels).flatten.Perm
      (t₁.preOrderLabels ++ (cs.map preOrderLabels).flatten) := by
  induction cs generalizing pos with
  | nil => simp
  | cons c cs ihcs =>
    by_cases hp₁ : pos ≤ 1
    · rw [graftInChildren_cons_of_le_one hp₁]; simp
    · by_cases hp₂ : pos ≤ c.slotCount + 1
      · rw [graftInChildren_cons_of_lt_le (by omega) hp₂]
        simp only [List.map_cons, List.flatten_cons]
        simpa only [List.append_assoc] using
          (ih c List.mem_cons_self (pos - 1)).append_right (cs.map preOrderLabels).flatten
      · rw [graftInChildren_cons_of_gt (by omega)]
        simp only [List.map_cons, List.flatten_cons]
        refine ((ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))
          (pos - (c.slotCount + 1))).append_left c.preOrderLabels).trans ?_
        simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := c.preOrderLabels)
          (l₂ := t₁.preOrderLabels)).append_right (cs.map preOrderLabels).flatten

/-- The pre-order label list of `t₂.graftAtSlot pos t₁` is a permutation of
`t₁.preOrderLabels ++ t₂.preOrderLabels`. -/
theorem preOrderLabels_graftAtSlot_perm (t₂ : OrderedTree α) (pos : ℕ) (t₁ : OrderedTree α) :
    (t₂.graftAtSlot pos t₁).preOrderLabels.Perm (t₁.preOrderLabels ++ t₂.preOrderLabels) := by
  induction t₂ generalizing pos with | node r cs ih =>
    rw [graftAtSlot_node, preOrderLabels_node, preOrderLabels_node]
    exact ((flatten_map_preOrderLabels_graftInChildren_perm cs t₁ ih pos).cons r).trans
      List.perm_middle.symm

@[simp, grind =] theorem mem_preOrderLabels_graftAtSlot_iff (t₂ : OrderedTree α) (pos : ℕ)
    (t₁ : OrderedTree α) (x : α) :
    x ∈ (t₂.graftAtSlot pos t₁).preOrderLabels ↔
      x ∈ t₁.preOrderLabels ∨ x ∈ t₂.preOrderLabels := by
  simpa only [List.mem_append] using (t₂.preOrderLabels_graftAtSlot_perm pos t₁).mem_iff

@[simp, grind =] theorem vertexFinset_graftAtSlot [DecidableEq α] (t₂ : OrderedTree α) (pos : ℕ)
    (t₁ : OrderedTree α) :
    (t₂.graftAtSlot pos t₁).vertexFinset = t₁.vertexFinset ∪ t₂.vertexFinset := by ext x; simp

/-- `t₂.graftAtSlot pos t₁` has distinct labels iff `t₁` and `t₂` do and their labels are
disjoint. -/
@[simp, grind =] theorem isDistinctLabels_graftAtSlot_iff (t₂ : OrderedTree α) (pos : ℕ)
    (t₁ : OrderedTree α) :
    (t₂.graftAtSlot pos t₁).IsDistinctLabels ↔ t₁.IsDistinctLabels ∧ t₂.IsDistinctLabels ∧
      List.Disjoint t₁.preOrderLabels t₂.preOrderLabels := by
  rw [isDistinctLabels_def, (t₂.preOrderLabels_graftAtSlot_perm pos t₁).nodup_iff,
    List.nodup_append, ← List.disjoint_iff_ne, ← isDistinctLabels_def, ← isDistinctLabels_def]

mutual
  /-- Vertex label in `t` under which 1-indexed contour slot `pos` attaches a grafted subtree. -/
  def parentAtSlot : OrderedTree α → ℕ → α
    | .node r cs, pos => parentInChildren r cs pos

  /-- Auxiliary parent-label lookup for contour slot `pos` among direct children `cs` of `r`. -/
  def parentInChildren (r : α) : List (OrderedTree α) → ℕ → α
    | [], _ => r
    | c :: cs, pos =>
      if pos ≤ 1 then r
      else if pos ≤ c.slotCount + 1 then parentAtSlot c (pos - 1)
      else parentInChildren r cs (pos - (c.slotCount + 1))
end

/-- Definitional characterization of `OrderedTree.parentAtSlot`. -/
theorem parentAtSlot_def (t : OrderedTree α) (pos : ℕ) :
    t.parentAtSlot pos = parentInChildren t.label t.children pos := by cases t; rfl

@[simp, grind =] theorem parentAtSlot_leaf (r : α) (pos : ℕ) : (node r []).parentAtSlot pos = r :=
  rfl

@[simp, grind =] theorem parentAtSlot_cons (r : α) (c : OrderedTree α) (cs : List (OrderedTree α))
    (pos : ℕ) :
    (node r (c :: cs)).parentAtSlot pos =
      if pos ≤ 1 then r
      else if pos ≤ c.slotCount + 1 then c.parentAtSlot (pos - 1)
      else (node r cs).parentAtSlot (pos - (c.slotCount + 1)) := rfl

@[simp, grind =] theorem map_parentAtSlot (f : α → β) (t : OrderedTree α) (pos : ℕ) :
    (t.map f).parentAtSlot pos = f (t.parentAtSlot pos) := by
  induction t generalizing pos with | node r cs ih =>
    induction cs generalizing pos with
    | nil => rfl
    | cons c cs ihcs =>
      simp only [map_node, List.map_cons, parentAtSlot_cons, slotCount_map]; split_ifs
      · rfl
      · exact ih c List.mem_cons_self (pos - 1)
      · simpa only [map_node] using
          ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd)) (pos - (c.slotCount + 1))

/-- For any contour slot `pos`, `t.parentAtSlot pos` belongs to `t.preOrderLabels`. -/
theorem parentAtSlot_mem_preOrderLabels (t : OrderedTree α) (pos : ℕ) :
    t.parentAtSlot pos ∈ t.preOrderLabels := by
  induction t generalizing pos with | node r cs ih =>
    induction cs generalizing pos with
    | nil => simp
    | cons c cs ihcs =>
      rw [parentAtSlot_cons]; split_ifs
      · simp
      · exact mem_preOrderLabels_node_iff.mpr
          (Or.inr ⟨c, List.mem_cons_self, ih c List.mem_cons_self (pos - 1)⟩)
      · rcases mem_preOrderLabels_node_iff.mp
            (ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd)) (pos - (c.slotCount + 1))) with
          heq | ⟨d, hd, hmem⟩
        · simp [heq]
        · exact mem_preOrderLabels_node_iff.mpr (Or.inr ⟨d, List.mem_cons_of_mem c hd, hmem⟩)

private theorem flatMap_directedEdges_graftInChildren_perm (r : α) (cs : List (OrderedTree α))
    (t₁ : OrderedTree α)
    (ih : ∀ c ∈ cs, ∀ pos, (c.graftAtSlot pos t₁).directedEdges.Perm
      ((t₁.label, c.parentAtSlot pos) :: (t₁.directedEdges ++ c.directedEdges))) (pos : ℕ) :
    ((graftInChildren cs pos t₁).flatMap fun c ↦ (c.label, r) :: c.directedEdges).Perm
      ((t₁.label, parentInChildren r cs pos) ::
        (t₁.directedEdges ++ cs.flatMap fun c ↦ (c.label, r) :: c.directedEdges)) := by
  induction cs generalizing pos with
  | nil => simp [parentInChildren]
  | cons c cs ihcs =>
    let tail := cs.flatMap fun d ↦ (d.label, r) :: d.directedEdges
    by_cases hp₁ : pos ≤ 1
    · rw [graftInChildren_cons_of_le_one hp₁]; simp [parentInChildren, hp₁]
    · by_cases hp₂ : pos ≤ c.slotCount + 1
      · rw [graftInChildren_cons_of_lt_le (by omega) hp₂]
        have hpar : parentInChildren r (c :: cs) pos = c.parentAtSlot (pos - 1) := by
          simp [parentInChildren, hp₁, hp₂]
        rw [hpar]; simp only [List.flatMap_cons, label_graftAtSlot]
        refine (((ih c List.mem_cons_self (pos - 1)).cons (c.label, r)).append_right tail).trans ?_
        simp only [List.cons_append, List.append_assoc]
        refine (List.Perm.swap (t₁.label, c.parentAtSlot (pos - 1)) (c.label, r) _).trans
          (List.Perm.cons _ ?_)
        simpa only [List.append_assoc] using (List.perm_middle (a := (c.label, r))
          (l₁ := t₁.directedEdges) (l₂ := c.directedEdges ++ tail)).symm
      · rw [graftInChildren_cons_of_gt (by omega)]
        have hpar : parentInChildren r (c :: cs) pos =
            parentInChildren r cs (pos - (c.slotCount + 1)) := by simp [parentInChildren, hp₁, hp₂]
        rw [hpar]; simp only [List.flatMap_cons]
        refine ((ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))
          (pos - (c.slotCount + 1))).append_left ((c.label, r) :: c.directedEdges)).trans ?_
        let e₀ := (t₁.label, parentInChildren r cs (pos - (c.slotCount + 1)))
        have hperm₀ : (((c.label, r) :: c.directedEdges) ++ ((e₀ :: t₁.directedEdges) ++ tail)).Perm
            (((e₀ :: t₁.directedEdges) ++ ((c.label, r) :: c.directedEdges)) ++ tail) := by
          rw [← List.append_assoc]
          exact (List.perm_append_comm (l₁ := (c.label, r) :: c.directedEdges)
            (l₂ := e₀ :: t₁.directedEdges)).append_right tail
        simpa only [e₀, tail, List.cons_append, List.append_assoc] using hperm₀

/-- Grafting `t₁` into `t₂` at contour slot `pos` adds the child-to-parent edge
`(t₁.label, t₂.parentAtSlot pos)` to `t₁.directedEdges ++ t₂.directedEdges` up to permutation. -/
theorem directedEdges_graftAtSlot_perm (t₂ : OrderedTree α) (pos : ℕ) (t₁ : OrderedTree α) :
    (t₂.graftAtSlot pos t₁).directedEdges.Perm
      ((t₁.label, t₂.parentAtSlot pos) :: (t₁.directedEdges ++ t₂.directedEdges)) := by
  induction t₂ generalizing pos with | node r cs ih =>
    rw [graftAtSlot_node, directedEdges_node, directedEdges_node, parentAtSlot]
    exact flatMap_directedEdges_graftInChildren_perm r cs t₁ ih pos

@[simp, grind =] theorem edgeFinset_graftAtSlot [DecidableEq α] (t₂ : OrderedTree α) (pos : ℕ)
    (t₁ : OrderedTree α) :
    (t₂.graftAtSlot pos t₁).edgeFinset =
      insert (t₁.label, t₂.parentAtSlot pos) (t₁.edgeFinset ∪ t₂.edgeFinset) := by
  ext e; simp only [mem_edgeFinset_iff, (directedEdges_graftAtSlot_perm t₂ pos t₁).mem_iff,
    List.mem_cons, List.mem_append, Finset.mem_insert, Finset.mem_union]
end Grafting

/-! ### 3. Inverse Subtree Extraction and Round-Trip Duality -/

section ExtractSubtree
variable {α : Type*} [DecidableEq α]

mutual
  /-- Locates in depth-first pre-order the first non-root child subtree of `t` with root label
  `target`, returning `some (t₂, t₁, pos)` where `t₁` is that subtree, `t₂` is `t` after deleting
  `t₁`, and `pos` is the 1-indexed contour slot of `t₂` where `t₁` was attached. -/
  def extractSubtree : OrderedTree α → α → Option (OrderedTree α × OrderedTree α × ℕ)
    | .node r cs, target =>
      (extractSubtreeInChildren cs target).map fun p ↦ (.node r p.1, p.2.1, p.2.2)

  /-- Auxiliary depth-first subtree extraction across a list of sibling subtrees. -/
  def extractSubtreeInChildren :
      List (OrderedTree α) → α → Option (List (OrderedTree α) × OrderedTree α × ℕ)
    | [], _ => none
    | c :: cs, target =>
      if c.label = target then some (cs, c, 1)
      else match extractSubtree c target with
        | some (c₂, t₁, pos) => some (c₂ :: cs, t₁, pos + 1)
        | none => (extractSubtreeInChildren cs target).map fun p ↦
            (c :: p.1, p.2.1, p.2.2 + (c.slotCount + 1))
end

/-- Definitional characterization of `OrderedTree.extractSubtree`. -/
theorem extractSubtree_def (t : OrderedTree α) (target : α) :
    t.extractSubtree target = (extractSubtreeInChildren t.children target).map
      fun p ↦ (node t.label p.1, p.2.1, p.2.2) := by cases t; rfl

@[simp, grind =] theorem extractSubtree_node (r : α) (cs : List (OrderedTree α)) (target : α) :
    (node r cs).extractSubtree target =
      (extractSubtreeInChildren cs target).map fun p ↦ (node r p.1, p.2.1, p.2.2) := rfl

@[simp, grind =] theorem extractSubtreeInChildren_nil (target : α) :
    extractSubtreeInChildren ([] : List (OrderedTree α)) target = none := rfl

/-- Recursive unfolding of `extractSubtreeInChildren` on a nonempty child list. -/
theorem extractSubtreeInChildren_cons (c : OrderedTree α) (cs : List (OrderedTree α))
    (target : α) :
    extractSubtreeInChildren (c :: cs) target =
      if c.label = target then some (cs, c, 1)
      else match c.extractSubtree target with
        | some (c₂, t₁, pos) => some (c₂ :: cs, t₁, pos + 1)
        | none => (extractSubtreeInChildren cs target).map fun p ↦
            (c :: p.1, p.2.1, p.2.2 + (c.slotCount + 1)) := rfl

private theorem graftInChildren_of_extractSubtreeInChildren (cs : List (OrderedTree α)) (x : α)
    (ih : ∀ c ∈ cs, ∀ c₂ t₁ pos', c.extractSubtree x = some (c₂, t₁, pos') →
      t₁.label = x ∧ 1 ≤ pos' ∧ pos' ≤ c₂.slotCount ∧ c₂.graftAtSlot pos' t₁ = c)
    {cs₂ : List (OrderedTree α)} {t₁ : OrderedTree α} {pos : ℕ}
    (h : extractSubtreeInChildren cs x = some (cs₂, t₁, pos)) :
    t₁.label = x ∧ 1 ≤ pos ∧ pos ≤ 1 + (cs₂.map fun d ↦ d.slotCount + 1).sum ∧
      graftInChildren cs₂ pos t₁ = cs := by
  induction cs generalizing cs₂ t₁ pos with
  | nil => simp at h
  | cons c cs ihcs =>
    rw [extractSubtreeInChildren_cons] at h; split_ifs at h with hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨hc, Nat.le_refl 1, Nat.le_add_right 1 _, ?_⟩
      cases cs with | nil => rfl | cons d ds => exact graftInChildren_cons_of_le_one (le_refl 1) c
    · cases hsub : c.extractSubtree x with
      | some q =>
        rcases q with ⟨c₂, u₁, pos'⟩; rw [hsub] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
        obtain ⟨hl, h1, h2, hgraft⟩ := ih c List.mem_cons_self c₂ u₁ pos' hsub
        refine ⟨hl, by omega, by simp only [List.map_cons, List.sum_cons]; omega, ?_⟩
        rw [graftInChildren_cons_of_lt_le (by omega) (by omega), Nat.add_sub_cancel, hgraft]
      | none =>
        rw [hsub] at h; dsimp only at h
        cases hrest : extractSubtreeInChildren cs x with
        | none => simp [hrest] at h
        | some q =>
          rcases q with ⟨rest₂, u₁, pos'⟩; rw [hrest, Option.map_some] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
          obtain ⟨hl, h1, h2, hgraft⟩ :=
            ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd)) hrest
          have hc_pos := c.one_le_slotCount
          refine ⟨hl, by omega, by simp only [List.map_cons, List.sum_cons]; omega, ?_⟩
          rw [graftInChildren_cons_of_gt (by omega), Nat.add_sub_cancel, hgraft]

/-- Round-trip right inverse: whenever `t.extractSubtree x = some (t₂, t₁, pos)`, `t₁.label = x`,
`1 ≤ pos ≤ t₂.slotCount`, and `t₂.graftAtSlot pos t₁ = t`. -/
theorem graftAtSlot_of_extractSubtree {t t₂ t₁ : OrderedTree α} {x : α} {pos : ℕ}
    (h : t.extractSubtree x = some (t₂, t₁, pos)) :
    t₁.label = x ∧ 1 ≤ pos ∧ pos ≤ t₂.slotCount ∧ t₂.graftAtSlot pos t₁ = t := by
  induction t generalizing t₂ t₁ pos with | node r cs ih =>
    rw [extractSubtree_node] at h
    cases hcs : extractSubtreeInChildren cs x with
    | none => simp [hcs] at h
    | some q =>
      rcases q with ⟨cs₂, u₁, pos'⟩; rw [hcs, Option.map_some] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      obtain ⟨hl, h1, h2, hgraft⟩ := graftInChildren_of_extractSubtreeInChildren cs x ih hcs
      exact ⟨hl, h1, by simpa only [slotCount_node] using h2, by rw [graftAtSlot_node, hgraft]⟩

/-- If `t.extractSubtree x = some (t₂, t₁, pos)`, then `x` occurs in `t.preOrderLabels`. -/
theorem mem_preOrderLabels_of_extractSubtree {t t₂ t₁ : OrderedTree α} {x : α} {pos : ℕ}
    (h : t.extractSubtree x = some (t₂, t₁, pos)) : x ∈ t.preOrderLabels := by
  obtain ⟨hl, _, _, hgraft⟩ := graftAtSlot_of_extractSubtree h
  rw [← hgraft, mem_preOrderLabels_graftAtSlot_iff, ← hl]; exact Or.inl t₁.label_mem_preOrderLabels

/-- If `x ∉ t.preOrderLabels`, then `t.extractSubtree x = none`. -/
theorem extractSubtree_eq_none_of_notMem_preOrderLabels {t : OrderedTree α} {x : α}
    (hx : x ∉ t.preOrderLabels) : t.extractSubtree x = none := by
  cases h : t.extractSubtree x with
  | none => rfl
  | some _ => exact absurd (mem_preOrderLabels_of_extractSubtree h) hx

private theorem extractSubtreeInChildren_graftInChildren (cs : List (OrderedTree α))
    (t₁ : OrderedTree α)
    (ih : ∀ c ∈ cs, ∀ pos, 1 ≤ pos → pos ≤ c.slotCount → t₁.label ∉ c.preOrderLabels →
      (c.graftAtSlot pos t₁).extractSubtree t₁.label = some (c, t₁, pos))
    (hnot : ∀ c ∈ cs, t₁.label ∉ c.preOrderLabels) (pos : ℕ) (h1 : 1 ≤ pos)
    (h2 : pos ≤ 1 + (cs.map fun c ↦ c.slotCount + 1).sum) :
    extractSubtreeInChildren (graftInChildren cs pos t₁) t₁.label = some (cs, t₁, pos) := by
  induction cs generalizing pos with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at h2
    obtain rfl : pos = 1 := by omega
    simp [extractSubtreeInChildren_cons]
  | cons c cs ihcs =>
    have hxc : t₁.label ∉ c.preOrderLabels := hnot c List.mem_cons_self
    have hclab : c.label ≠ t₁.label := fun hEq ↦ hxc (hEq ▸ c.label_mem_preOrderLabels)
    by_cases hp₁ : pos ≤ 1
    · obtain rfl : pos = 1 := by omega
      rw [graftInChildren_cons_of_le_one (le_refl 1), extractSubtreeInChildren_cons]; simp
    · by_cases hp₂ : pos ≤ c.slotCount + 1
      · rw [graftInChildren_cons_of_lt_le (by omega) hp₂, extractSubtreeInChildren_cons]
        have hglab : (c.graftAtSlot (pos - 1) t₁).label ≠ t₁.label := by rwa [label_graftAtSlot]
        simp only [hglab, ↓reduceIte, ih c List.mem_cons_self (pos - 1) (by omega) (by omega) hxc]
        rw [Nat.sub_add_cancel (by omega)]
      · rw [graftInChildren_cons_of_gt (by omega), extractSubtreeInChildren_cons]
        have hnone := extractSubtree_eq_none_of_notMem_preOrderLabels hxc
        simp only [List.map_cons, List.sum_cons] at h2
        have hrest := ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd))
          (fun d hd ↦ hnot d (List.mem_cons_of_mem c hd)) (pos - (c.slotCount + 1))
          (by omega) (by omega)
        simp only [hclab, ↓reduceIte, hnone, hrest, Option.map_some]
        rw [Nat.sub_add_cancel (by omega)]

/-- Round-trip left inverse: if `1 ≤ pos ≤ t₂.slotCount` and `t₁.label ∉ t₂.preOrderLabels`, then
extracting `t₁.label` from `t₂.graftAtSlot pos t₁` recovers `some (t₂, t₁, pos)`. -/
theorem extractSubtree_graftAtSlot {t₂ t₁ : OrderedTree α} {pos : ℕ}
    (h1 : 1 ≤ pos) (h2 : pos ≤ t₂.slotCount) (hx : t₁.label ∉ t₂.preOrderLabels) :
    (t₂.graftAtSlot pos t₁).extractSubtree t₁.label = some (t₂, t₁, pos) := by
  induction t₂ generalizing pos with | node r cs ih =>
    rw [graftAtSlot_node, extractSubtree_node]; rw [slotCount_node] at h2
    have hnot : ∀ c ∈ cs, t₁.label ∉ c.preOrderLabels := fun c hc hmem ↦
      hx (mem_preOrderLabels_node_iff.mpr (Or.inr ⟨c, hc, hmem⟩))
    rw [extractSubtreeInChildren_graftInChildren cs t₁ ih hnot pos h1 h2]; rfl

private theorem isSome_extractSubtreeInChildren_of_exists_mem {u : α} (cs : List (OrderedTree α))
    (ih : ∀ c ∈ cs, u ∈ c.preOrderLabels → u ≠ c.label → (c.extractSubtree u).isSome)
    (hex : ∃ c ∈ cs, u ∈ c.preOrderLabels) : (extractSubtreeInChildren cs u).isSome := by
  induction cs with
  | nil => rcases hex with ⟨_, hc, _⟩; exact nomatch hc
  | cons c cs ihcs =>
    rw [extractSubtreeInChildren_cons]; by_cases hclab : c.label = u
    · simp [hclab]
    · simp only [hclab, ↓reduceIte]; by_cases huc : u ∈ c.preOrderLabels
      · obtain ⟨⟨c₂, t₁, pos⟩, hsub⟩ :=
          Option.isSome_iff_exists.mp (ih c List.mem_cons_self huc (Ne.symm hclab))
        simp [hsub]
      · have hrest : ∃ d ∈ cs, u ∈ d.preOrderLabels := by
          rcases hex with ⟨d, hd, hud⟩; rcases List.mem_cons.mp hd with rfl | hds
          · exact absurd hud huc
          · exact ⟨d, hds, hud⟩
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
          (ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd)) hrest)
        simp [extractSubtree_eq_none_of_notMem_preOrderLabels huc, hq]

private theorem exists_extractSubtree_of_mem_preOrderLabels {t : OrderedTree α} {u : α}
    (hu : u ∈ t.preOrderLabels) (hne : u ≠ t.label) :
    ∃ t₂ t₁ pos, t.extractSubtree u = some (t₂, t₁, pos) := by
  have hisSome : (t.extractSubtree u).isSome := by
    induction t with | node r cs ih =>
      rw [label_node] at hne
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp
        (isSome_extractSubtreeInChildren_of_exists_mem cs ih
          ((mem_preOrderLabels_node_iff.mp hu).resolve_left hne))
      simp [extractSubtree_node, hq]
  obtain ⟨⟨t₂, t₁, pos⟩, h⟩ := Option.isSome_iff_exists.mp hisSome; exact ⟨t₂, t₁, pos, h⟩

private theorem cons_label_map_fst_directedEdges {β : Type*} (t : OrderedTree β) :
    t.label :: t.directedEdges.map Prod.fst = t.preOrderLabels := by
  induction t with | node r cs ih =>
    rw [label_node, directedEdges_node, preOrderLabels_node]; congr 1
    induction cs with
    | nil => rfl
    | cons c cs ihcs =>
      simp only [List.flatMap_cons, List.map_append, List.map_cons, List.flatten_cons]
      rw [ih c List.mem_cons_self, ihcs fun d hd ↦ ih d (List.mem_cons_of_mem c hd)]

/-- In a distinct-label tree `t`, every directed edge `(u, v) ∈ t.directedEdges` yields a subtree
extraction `t.extractSubtree u = some (t₂, t₁, pos)` with `t₂.parentAtSlot pos = v`. -/
theorem exists_extractSubtree_of_mem_directedEdges {t : OrderedTree α} {u v : α}
    (ht : t.IsDistinctLabels) (he : (u, v) ∈ t.directedEdges) :
    ∃ t₂ t₁ pos, t.extractSubtree u = some (t₂, t₁, pos) ∧ t₂.parentAtSlot pos = v := by
  have hnodup_cons : (t.label :: t.directedEdges.map Prod.fst).Nodup := by
    rwa [cons_label_map_fst_directedEdges]
  have hu_fst : u ∈ t.directedEdges.map Prod.fst := List.mem_map.mpr ⟨(u, v), he, rfl⟩
  have hu_mem : u ∈ t.preOrderLabels := by
    rw [← cons_label_map_fst_directedEdges]; exact List.mem_cons_of_mem _ hu_fst
  have hu_ne : u ≠ t.label := fun hEq ↦ (List.nodup_cons.mp hnodup_cons).1 (hEq ▸ hu_fst)
  obtain ⟨t₂, t₁, pos, hex⟩ := exists_extractSubtree_of_mem_preOrderLabels hu_mem hu_ne
  obtain ⟨hl, _, _, hgraft⟩ := graftAtSlot_of_extractSubtree hex
  have hmem_par : (u, t₂.parentAtSlot pos) ∈ t.directedEdges := by
    rw [← hgraft, (directedEdges_graftAtSlot_perm t₂ pos t₁).mem_iff, hl]; exact List.mem_cons_self
  have hinj := (List.nodup_map_iff_inj_on (directedEdges_nodup_of_isDistinctLabels ht)).mp
    (List.nodup_cons.mp hnodup_cons).2
  exact ⟨t₂, t₁, pos, hex, (Prod.mk.inj (hinj _ hmem_par _ he rfl)).2⟩
end ExtractSubtree

/-! ### 4. Canonical Pre-Order Vertex Indexing -/

section PreOrderIndexing
variable {α : Type*}

mutual
  /-- Assigns consecutive labels `k, k + 1, ..., k + t.nodeCount - 1` to `t` in pre-order. -/
  def indexFrom : OrderedTree α → ℕ → OrderedTree ℕ
    | .node _ cs, k => .node k (indexChildren cs (k + 1))

  /-- Auxiliary depth-first pre-order vertex indexing across sibling subtrees starting at `k`. -/
  def indexChildren : List (OrderedTree α) → ℕ → List (OrderedTree ℕ)
    | [], _ => []
    | c :: cs, k => indexFrom c k :: indexChildren cs (k + c.nodeCount)
end

/-- Canonical 0-indexed depth-first pre-order vertex labelling `0, ..., t.nodeCount - 1` of `t`. -/
def indexPreOrder (t : OrderedTree α) : OrderedTree ℕ := t.indexFrom 0

/-- Definitional characterization of `OrderedTree.indexFrom`. -/
theorem indexFrom_def (t : OrderedTree α) (k : ℕ) :
    t.indexFrom k = node k (indexChildren t.children (k + 1)) := by cases t; rfl

/-- Definitional characterization of `OrderedTree.indexPreOrder`. -/
theorem indexPreOrder_def (t : OrderedTree α) : t.indexPreOrder = t.indexFrom 0 := rfl

@[simp, grind =] theorem indexFrom_node (l : α) (cs : List (OrderedTree α)) (k : ℕ) :
    (node l cs).indexFrom k = node k (indexChildren cs (k + 1)) := rfl

@[simp, grind =] theorem indexChildren_nil (k : ℕ) :
    indexChildren ([] : List (OrderedTree α)) k = [] := rfl

@[simp, grind =] theorem indexChildren_cons (c : OrderedTree α) (cs : List (OrderedTree α))
    (k : ℕ) : indexChildren (c :: cs) k = c.indexFrom k :: indexChildren cs (k + c.nodeCount) :=
  rfl

@[simp, grind =] theorem label_indexFrom (t : OrderedTree α) (k : ℕ) : (t.indexFrom k).label = k :=
  by cases t; rfl

@[simp, grind =] theorem label_indexPreOrder (t : OrderedTree α) : t.indexPreOrder.label = 0 :=
  t.label_indexFrom 0

private theorem flatten_preOrderLabels_indexChildren (cs : List (OrderedTree α))
    (ih : ∀ c ∈ cs, ∀ k, (c.indexFrom k).preOrderLabels = List.range' k c.nodeCount) (k : ℕ) :
    ((indexChildren cs k).map preOrderLabels).flatten = List.range' k (cs.map nodeCount).sum := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ihcs =>
    simp only [indexChildren_cons, List.map_cons, List.flatten_cons, List.sum_cons,
      ih c List.mem_cons_self k,
      ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd)) (k + c.nodeCount)]
    exact List.range'_append_1

/-- The pre-order label list of `t.indexFrom k` is `[k, k + 1, ..., k + t.nodeCount - 1]`. -/
@[simp, grind =] theorem preOrderLabels_indexFrom (t : OrderedTree α) (k : ℕ) :
    (t.indexFrom k).preOrderLabels = List.range' k t.nodeCount := by
  induction t generalizing k with | node l cs ih =>
    rw [indexFrom_node, preOrderLabels_node, nodeCount_node,
      flatten_preOrderLabels_indexChildren cs ih (k + 1), Nat.add_comm 1]; rfl

@[simp, grind =] theorem nodeCount_indexFrom (t : OrderedTree α) (k : ℕ) :
    (t.indexFrom k).nodeCount = t.nodeCount := by
  rw [← length_preOrderLabels, preOrderLabels_indexFrom, List.length_range']

@[simp, grind =] theorem slotCount_indexFrom (t : OrderedTree α) (k : ℕ) :
    (t.indexFrom k).slotCount = t.slotCount := by
  rw [slotCount_def, slotCount_def, nodeCount_indexFrom]

@[simp, grind =] theorem nodeCount_indexPreOrder (t : OrderedTree α) :
    t.indexPreOrder.nodeCount = t.nodeCount := t.nodeCount_indexFrom 0

@[simp, grind =] theorem slotCount_indexPreOrder (t : OrderedTree α) :
    t.indexPreOrder.slotCount = t.slotCount := t.slotCount_indexFrom 0

/-- Every pre-order indexed tree `t.indexFrom k` has pairwise distinct vertex labels. -/
theorem isDistinctLabels_indexFrom (t : OrderedTree α) (k : ℕ) :
    (t.indexFrom k).IsDistinctLabels := by
  rw [isDistinctLabels_def, preOrderLabels_indexFrom]; exact List.nodup_range'

/-- Every canonically 0-indexed tree `t.indexPreOrder` has pairwise distinct vertex labels. -/
theorem isDistinctLabels_indexPreOrder (t : OrderedTree α) :
    t.indexPreOrder.IsDistinctLabels := t.isDistinctLabels_indexFrom 0

@[simp, grind =] theorem vertexFinset_indexFrom (t : OrderedTree α) (k : ℕ) :
    (t.indexFrom k).vertexFinset = Finset.Ico k (k + t.nodeCount) := by
  ext x; simp only [mem_vertexFinset_iff, preOrderLabels_indexFrom, List.mem_range'_1,
    Finset.mem_Ico]

/-- Forgetting vertex labels after `indexFrom` on `OrderedTree Unit` recovers the original tree. -/
@[simp, grind =] theorem map_unit_indexFrom (t : OrderedTree Unit) (k : ℕ) :
    (t.indexFrom k).map (fun _ ↦ ()) = t := by
  induction t generalizing k with | node l cs ih =>
    cases l; rw [indexFrom_node, map_node]; congr 1
    have hcs : ∀ m : ℕ, (indexChildren cs m).map (map fun _ ↦ ()) = cs := by
      induction cs with
      | nil => intro _; rfl
      | cons c cs ihcs =>
        intro m; simp only [indexChildren_cons, List.map_cons, ih c List.mem_cons_self m,
          ihcs (fun d hd ↦ ih d (List.mem_cons_of_mem c hd)) (m + c.nodeCount)]
    exact hcs (k + 1)

@[simp, grind =] theorem map_unit_indexPreOrder (t : OrderedTree Unit) :
    t.indexPreOrder.map (fun _ ↦ ()) = t := map_unit_indexFrom t 0

/-- Canonical pre-order vertex indexing `indexPreOrder` is injective on `OrderedTree Unit`. -/
theorem indexPreOrder_injective :
    Function.Injective (indexPreOrder : OrderedTree Unit → OrderedTree ℕ) :=
  Function.LeftInverse.injective map_unit_indexPreOrder
end PreOrderIndexing

/-! ### 5. Unlabeled Plane Rooted Trees, Catalan Count, Ladders, and Corollas -/

section PlaneRootedTrees

private theorem consChild_injective :
    Function.Injective (fun p : OrderedTree Unit × OrderedTree Unit ↦
      node () (p.1 :: p.2.children)) := by
  rintro ⟨t₁, ⟨⟨⟩, cs₁⟩⟩ ⟨t₂, ⟨⟨⟩, cs₂⟩⟩ h
  simp only [node.injEq, List.cons.injEq, children_node, true_and] at h
  exact Prod.ext h.1 (congrArg (node ()) h.2)

/-- Finite set of all unlabeled plane rooted trees `OrderedTree Unit` of exact vertex count `n`,
constructed recursively via `node () (t₁ :: cs) ↔ (t₁, node () cs)`. -/
def planeTreesOfSize : ℕ → Finset (OrderedTree Unit)
  | 0 => ∅
  | 1 => {node () []}
  | n + 2 =>
    (Finset.antidiagonal n).attach.biUnion fun ijh ↦
      (planeTreesOfSize (ijh.val.1 + 1) ×ˢ planeTreesOfSize (ijh.val.2 + 1)).image
        fun p ↦ node () (p.1 :: p.2.children)
decreasing_by
  · simp_wf; have := Finset.mem_antidiagonal.mp ijh.property; omega
  · simp_wf; have := Finset.mem_antidiagonal.mp ijh.property; omega

@[simp, grind =] theorem planeTreesOfSize_zero : planeTreesOfSize 0 = ∅ := by rw [planeTreesOfSize]

@[simp, grind =] theorem planeTreesOfSize_one : planeTreesOfSize 1 = {node () []} := by
  rw [planeTreesOfSize]

private theorem planeTreesOfSize_add_two (n : ℕ) :
    planeTreesOfSize (n + 2) =
      (Finset.antidiagonal n).biUnion fun ij ↦
        (planeTreesOfSize (ij.1 + 1) ×ˢ planeTreesOfSize (ij.2 + 1)).image
          fun p ↦ node () (p.1 :: p.2.children) := by rw [planeTreesOfSize]; ext t; simp

@[simp, grind =] theorem mem_planeTreesOfSize_iff {n : ℕ} {t : OrderedTree Unit} :
    t ∈ planeTreesOfSize n ↔ t.nodeCount = n := by
  induction n using Nat.strong_induction_on generalizing t with | _ n ih =>
    match n with
    | 0 =>
      have := t.one_le_nodeCount
      simp only [planeTreesOfSize_zero, Finset.notMem_empty, false_iff]; omega
    | 1 =>
      rcases t with ⟨⟨⟩, cs⟩
      simp only [planeTreesOfSize_one, Finset.mem_singleton, node.injEq, true_and]
      exact (nodeCount_eq_one_iff (node () cs)).symm
    | m + 2 =>
      rw [planeTreesOfSize_add_two]; rcases t with ⟨⟨⟩, _ | ⟨c, cs⟩⟩
      · simp
      · simp only [Finset.mem_biUnion, Finset.mem_antidiagonal, Finset.mem_image,
          Finset.mem_product, Prod.exists, node.injEq, List.cons.injEq, true_and]
        refine ⟨?_, fun hnc ↦ ?_⟩
        · rintro ⟨a, b, rfl, a₁, b₁, ⟨ha₁, hb₁⟩, rfl, rfl⟩
          have h1 := (ih (a + 1) (by omega)).mp ha₁; have h2 := (ih (b + 1) (by omega)).mp hb₁
          rcases b₁ with ⟨⟨⟩, cs₁⟩
          simp only [children_node, nodeCount_node, List.map_cons, List.sum_cons] at h2 ⊢; omega
        · simp only [nodeCount_node, List.map_cons, List.sum_cons] at hnc
          have hc_pos := c.one_le_nodeCount
          refine ⟨c.nodeCount - 1, (cs.map nodeCount).sum, by omega, c, node () cs, ⟨?_, ?_⟩,
            rfl, rfl⟩
          · rw [ih (c.nodeCount - 1 + 1) (by omega)]; omega
          · rw [ih ((cs.map nodeCount).sum + 1) (by omega), nodeCount_node]; omega

/-- There is a unique unlabeled plane rooted tree of vertex count `2`, `node () [node () []]`. -/
theorem planeTreesOfSize_two : planeTreesOfSize 2 = {node () [node () []]} := by
  ext t; rw [mem_planeTreesOfSize_iff, Finset.mem_singleton]; refine ⟨fun hnc ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases t with ⟨⟨⟩, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩
  · simp at hnc
  · rcases c with ⟨⟨⟩, c_cs⟩
    have hc1 : (node () c_cs).nodeCount = 1 := by
      simp only [nodeCount_node, List.map_singleton, List.sum_singleton] at hnc ⊢; omega
    have hnil : c_cs = [] := (nodeCount_eq_one_iff (node () c_cs)).mp hc1; rw [hnil]
  · have hc := c.one_le_nodeCount; have hd := d.one_le_nodeCount
    simp only [nodeCount_node, List.map_cons, List.sum_cons] at hnc; omega

/-- **Catalan enumeration of unlabeled plane rooted trees.** For every `n : ℕ`, the number of
unlabeled plane rooted trees on `n + 1` vertices equals the `n`-th Catalan number `catalan n`. -/
theorem card_planeTreesOfSize_succ (n : ℕ) :
    (planeTreesOfSize (n + 1)).card = catalan n := by
  induction n using Nat.case_strong_induction_on with
  | zero => simp
  | succ m ih =>
    rw [planeTreesOfSize_add_two, Finset.card_biUnion, catalan_succ']
    · refine Finset.sum_congr rfl fun ⟨i, j⟩ hij ↦ ?_
      have hsum := Finset.mem_antidiagonal.mp hij
      rw [Finset.card_image_of_injective _ consChild_injective, Finset.card_product,
        ih i (by omega), ih j (by omega)]
    · intro ij hij kl hkl hne
      refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ hne ?_
      simp only [Finset.mem_image, Finset.mem_product, Prod.exists] at ht₁ ht₂
      rcases ht₁ with ⟨a₁, b₁, ⟨ha₁, _⟩, rfl⟩; rcases ht₂ with ⟨a₂, b₂, ⟨ha₂, _⟩, heq⟩
      obtain ⟨rfl, _⟩ := Prod.mk.inj (consChild_injective heq)
      rw [mem_planeTreesOfSize_iff] at ha₁ ha₂
      have hij_sum := Finset.mem_antidiagonal.mp hij; have hkl_sum := Finset.mem_antidiagonal.mp hkl
      exact Prod.ext (by omega) (by omega)

section Classes
variable {α : Type*}

/-- Structural predicate asserting that `t` is a **ladder**: every node has `≤ 1` child. -/
def IsLadder (t : OrderedTree α) : Prop := ∀ s ∈ t.subtrees, s.children.length ≤ 1

/-- Definitional characterization of `OrderedTree.IsLadder`. -/
theorem isLadder_def (t : OrderedTree α) :
    t.IsLadder ↔ ∀ s ∈ t.subtrees, s.children.length ≤ 1 := Iff.rfl

/-- Computable decidability of `OrderedTree.IsLadder` for any label type `α`. -/
instance instDecidableIsLadder (t : OrderedTree α) : Decidable t.IsLadder :=
  inferInstanceAs (Decidable (∀ s ∈ t.subtrees, s.children.length ≤ 1))

@[simp, grind =] theorem isLadder_node_iff (r : α) (cs : List (OrderedTree α)) :
    (node r cs).IsLadder ↔ cs.length ≤ 1 ∧ ∀ c ∈ cs, c.IsLadder := by
  simp only [IsLadder, mem_subtrees_node]
  exact ⟨fun h ↦ ⟨h (node r cs) (Or.inl rfl), fun c hc s hs ↦ h s (Or.inr ⟨c, hc, hs⟩)⟩,
    by rintro ⟨h₀, hcs⟩ s (rfl | ⟨c, hc, hs⟩); exacts [h₀, hcs c hc s hs]⟩

/-- Every single-vertex leaf is a ladder. -/
theorem isLadder_leaf (r : α) : (node r []).IsLadder := by simp

/-- Structural predicate asserting that `t` is a **corolla**: every child of the root is a leaf. -/
def IsCorolla (t : OrderedTree α) : Prop := ∀ c ∈ t.children, c.children = []

/-- Definitional characterization of `OrderedTree.IsCorolla`. -/
theorem isCorolla_def (t : OrderedTree α) :
    t.IsCorolla ↔ ∀ c ∈ t.children, c.children = [] := Iff.rfl

/-- Computable decidability of `OrderedTree.IsCorolla` for any label type `α`. -/
instance instDecidableIsCorolla (t : OrderedTree α) : Decidable t.IsCorolla :=
  decidable_of_iff (∀ c ∈ t.children, c.children.isEmpty = true)
    (forall₂_congr fun _ _ ↦ List.isEmpty_iff)

@[simp, grind =] theorem isCorolla_node_iff (r : α) (cs : List (OrderedTree α)) :
    (node r cs).IsCorolla ↔ ∀ c ∈ cs, c.children = [] := Iff.rfl

/-- Every single-vertex leaf is a corolla. -/
theorem isCorolla_leaf (r : α) : (node r []).IsCorolla := by simp
end Classes

/-- The unique unlabeled ladder tree on `n + 1` vertices (a unary chain of edge height `n`). -/
def ladderTree : ℕ → OrderedTree Unit
  | 0 => node () []
  | n + 1 => node () [ladderTree n]

@[simp, grind =] theorem ladderTree_zero : ladderTree 0 = node () [] := rfl

@[simp, grind =] theorem ladderTree_succ (n : ℕ) : ladderTree (n + 1) = node () [ladderTree n] :=
  rfl

@[simp, grind =] theorem nodeCount_ladderTree : ∀ n : ℕ, (ladderTree n).nodeCount = n + 1
  | 0 => rfl
  | n + 1 => by
    simp only [ladderTree_succ, nodeCount_node, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, nodeCount_ladderTree n]; omega

/-- Every `ladderTree n` satisfies `OrderedTree.IsLadder`. -/
theorem isLadder_ladderTree : ∀ n : ℕ, (ladderTree n).IsLadder
  | 0 => isLadder_leaf ()
  | n + 1 => by simp [isLadder_ladderTree n]

/-- Uniqueness of unlabeled ladders: every `t : OrderedTree Unit` of size `n + 1` satisfying
`t.IsLadder` equals `ladderTree n`. -/
theorem eq_ladderTree_of_isLadder {t : OrderedTree Unit} {n : ℕ}
    (ht : t.IsLadder) (hnc : t.nodeCount = n + 1) : t = ladderTree n := by
  induction n generalizing t with
  | zero =>
    rcases t with ⟨⟨⟩, cs⟩; have hcs : cs = [] := (nodeCount_eq_one_iff (node () cs)).mp hnc
    rw [hcs]; rfl
  | succ m ih =>
    rcases t with ⟨⟨⟩, _ | ⟨c, _ | ⟨d, ds⟩⟩⟩
    · simp at hnc
    · obtain ⟨_, hcs⟩ := (isLadder_node_iff () [c]).mp ht
      simp only [nodeCount_node, List.map_singleton, List.sum_singleton] at hnc
      rw [ladderTree_succ, ih (hcs c List.mem_cons_self) (by omega)]
    · obtain ⟨hlen, _⟩ := (isLadder_node_iff () (c :: d :: ds)).mp ht; simp at hlen

/-- Among unlabeled plane rooted trees of size `n + 1`, `ladderTree n` is the unique ladder. -/
theorem filter_isLadder_planeTreesOfSize (n : ℕ) :
    {t ∈ planeTreesOfSize (n + 1) | t.IsLadder} = {ladderTree n} := by
  ext t; simp only [Finset.mem_filter, mem_planeTreesOfSize_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hnc, hl⟩ ↦ eq_ladderTree_of_isLadder hl hnc,
    fun h ↦ h ▸ ⟨nodeCount_ladderTree n, isLadder_ladderTree n⟩⟩

/-- The unique unlabeled corolla (star) tree on `n + 1` vertices: a root with `n` leaf children. -/
def corollaTree (n : ℕ) : OrderedTree Unit := node () (List.replicate n (node () []))

/-- Definitional characterization of `OrderedTree.corollaTree`. -/
theorem corollaTree_def (n : ℕ) : corollaTree n = node () (List.replicate n (node () [])) := rfl

@[simp, grind =] theorem corollaTree_zero : corollaTree 0 = node () [] := rfl

@[simp, grind =] theorem nodeCount_corollaTree (n : ℕ) : (corollaTree n).nodeCount = n + 1 := by
  rw [corollaTree_def, nodeCount_node, List.map_replicate, nodeCount_leaf, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_id, mul_one, Nat.add_comm]

/-- Every `corollaTree n` satisfies `OrderedTree.IsCorolla`. -/
theorem isCorolla_corollaTree (n : ℕ) : (corollaTree n).IsCorolla := by
  rw [corollaTree_def, isCorolla_node_iff]; intro c hc; rw [List.eq_of_mem_replicate hc]; rfl

/-- Uniqueness of unlabeled corollas: every `t : OrderedTree Unit` of size `n + 1` satisfying
`t.IsCorolla` equals `corollaTree n`. -/
theorem eq_corollaTree_of_isCorolla {t : OrderedTree Unit} {n : ℕ}
    (ht : t.IsCorolla) (hnc : t.nodeCount = n + 1) : t = corollaTree n := by
  rcases t with ⟨⟨⟩, cs⟩
  have hrep : cs = List.replicate cs.length (node () []) :=
    List.eq_replicate_iff.mpr ⟨rfl, fun c hc ↦ by
      rcases c with ⟨⟨⟩, ds⟩; have hds : ds = [] := ht (node () ds) hc; rw [hds]⟩
  have hlen : cs.length = n := by
    rw [hrep, nodeCount_node, List.map_replicate, nodeCount_leaf, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, mul_one] at hnc; omega
  rw [corollaTree_def, ← hlen, ← hrep]

/-- Among unlabeled plane rooted trees of size `n + 1`, `corollaTree n` is the unique corolla. -/
theorem filter_isCorolla_planeTreesOfSize (n : ℕ) :
    {t ∈ planeTreesOfSize (n + 1) | t.IsCorolla} = {corollaTree n} := by
  ext t; simp only [Finset.mem_filter, mem_planeTreesOfSize_iff, Finset.mem_singleton]
  exact ⟨fun ⟨hnc, hc⟩ ↦ eq_corollaTree_of_isCorolla hc hnc,
    fun h ↦ h ▸ ⟨nodeCount_corollaTree n, isCorolla_corollaTree n⟩⟩

/-- At vertex count `3`, the ladder `ladderTree 2` and corolla `corollaTree 2` are distinct. -/
theorem ladderTree_two_ne_corollaTree_two : ladderTree 2 ≠ corollaTree 2 := by decide

/-- The 3-vertex ladder `ladderTree 2` is not a corolla. -/
theorem not_isCorolla_ladderTree_two : ¬ (ladderTree 2).IsCorolla := by decide

/-- The 3-vertex corolla `corollaTree 2` is not a ladder. -/
theorem not_isLadder_corollaTree_two : ¬ (corollaTree 2).IsLadder := by decide

/-- The `catalan 2 = 2` unlabeled plane rooted trees on `3` vertices are precisely `ladderTree 2`
and `corollaTree 2`. -/
theorem planeTreesOfSize_three : planeTreesOfSize 3 = {ladderTree 2, corollaTree 2} := by
  have hsub : ({ladderTree 2, corollaTree 2} : Finset (OrderedTree Unit)) ⊆ planeTreesOfSize 3 := by
    intro t ht; rcases Finset.mem_insert.mp ht with rfl | ht'
    · rw [mem_planeTreesOfSize_iff, nodeCount_ladderTree]
    · rw [Finset.mem_singleton.mp ht', mem_planeTreesOfSize_iff, nodeCount_corollaTree]
  have hcard : ({ladderTree 2, corollaTree 2} : Finset (OrderedTree Unit)).card = 2 :=
    Finset.card_pair ladderTree_two_ne_corollaTree_two
  have hcard3 : (planeTreesOfSize 3).card = 2 := by rw [card_planeTreesOfSize_succ 2, catalan_two]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
end PlaneRootedTrees
end OrderedTree
end
