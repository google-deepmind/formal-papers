module

public import Mathlib.Order.Interval.Finset.Nat

/-!
# Binary Tree Shapes, Canonical Nonplanar Representatives, and Phylogenetic Trees

This module develops polymorphic leaf-labelled binary tree shapes `BinaryTreeShape α` over an
arbitrary label type `α`, nonplanar equivalence modulo left/right child swaps (`SameNonplanarTree`),
canonical representatives with ordered sibling subtrees (`IsCanonical`, `symmBranch`,
`canonicalize`, and the quotient bijection `nonplanarQuotientEquivCanonical`), leaf substitution
(`substLeaves`) and cherry extraction (`cherries`), bounded-fuel shape enumeration (`treesOfFuel`),
and the finite type `PhylogeneticTree n` of canonical nonplanar binary trees with `n + 1` leaves
labelled `1, ..., n + 1`.

## Main declarations

- `BinaryTreeShape`, `BinaryTreeShape.leafLabels`, `BinaryTreeShape.numBranches`,
  `BinaryTreeShape.length_leafLabels_eq_numBranches_add_one`, `BinaryTreeShape.leafLabels_ne_nil`,
  `BinaryTreeShape.numBranches_eq_zero_iff`, `BinaryTreeShape.minLabel`,
  `BinaryTreeShape.minLabel_mem_leafLabels`, `BinaryTreeShape.minLabel_le_of_mem_leafLabels`:
  polymorphic leaf-labelled binary tree shapes and basic structural invariants.
- `BinaryTreeShape.SameNonplanarTree`, `BinaryTreeShape.sameNonplanarTreeSetoid`,
  `BinaryTreeShape.IsCanonical`, `BinaryTreeShape.symmBranch`, `BinaryTreeShape.canonicalize`,
  `BinaryTreeShape.eq_of_sameNonplanarTree_of_isCanonical`,
  `BinaryTreeShape.existsUnique_isCanonical_of_nodup`,
  `BinaryTreeShape.nonplanarQuotientEquivCanonical`, `BinaryTreeShape.exists_isCanonical`,
  `BinaryTreeShape.exists_not_isCanonical`: nonplanar swap equivalence, canonical representatives,
  and the quotient-to-canonical equivalence on duplicate-free leaf-labelled trees.
- `BinaryTreeShape.substLeaves`, `BinaryTreeShape.cherries`, `BinaryTreeShape.cherries_symmBranch`,
  `BinaryTreeShape.treesOfFuel`: leaf substitution, cherry sets, and bounded-fuel enumeration.
- `IsPhylogeneticTree`, `PhylogeneticTree`, `PhylogeneticTree.ext`,
  `PhylogeneticTree.instFintype`, `PhylogeneticTree.instUniqueZero`,
  `PhylogeneticTree.instUniqueOne`, `PhylogeneticTree.instNontrivialTwo`: phylogenetic trees on
  `n + 1` leaves `1, ..., n + 1`.

## References

* Gabriel Cardona, Arnau Mir, Francesc Rossello, *The expected value under the Yule model of the
  squared path-difference distance*, arXiv:1203.2503 (2012) (source licensed under CC-PDDC).
-/

@[expose] public section

/-! ### 1. Polymorphic Binary Tree Shapes and Basic Invariants -/

/-- A rooted planar binary tree shape whose leaves carry labels in `α` and whose internal vertices
are unlabelled binary branches. -/
inductive BinaryTreeShape (α : Type*) : Type _ where
  | leaf (a : α) : BinaryTreeShape α
  | branch (left right : BinaryTreeShape α) : BinaryTreeShape α
  deriving DecidableEq, Repr

namespace BinaryTreeShape

section Basic

variable {α : Type*}

/-- Inhabited instance on `BinaryTreeShape α` via a single leaf. -/
instance instInhabited [Inhabited α] : Inhabited (BinaryTreeShape α) :=
  ⟨.leaf default⟩

/-- Nonempty instance on `BinaryTreeShape α` whenever `α` is nonempty. -/
instance instNonempty [Nonempty α] : Nonempty (BinaryTreeShape α) :=
  Nonempty.map .leaf ‹Nonempty α›

/-- Any nonempty label type yields a nontrivial type of binary tree shapes, witnessed by `.leaf a`
and `.branch (.leaf a) (.leaf a)`. -/
instance instNontrivial [Nonempty α] : Nontrivial (BinaryTreeShape α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨⟨.leaf a, .branch (.leaf a) (.leaf a), fun h ↦ by cases h⟩⟩

/-- Left-to-right list of leaf labels of a binary tree shape. -/
def leafLabels : BinaryTreeShape α → List α
  | .leaf a => [a]
  | .branch l r => l.leafLabels ++ r.leafLabels

@[simp, grind =]
theorem leafLabels_leaf (a : α) : (.leaf a : BinaryTreeShape α).leafLabels = [a] :=
  rfl

@[simp, grind =]
theorem leafLabels_branch (l r : BinaryTreeShape α) :
    (.branch l r : BinaryTreeShape α).leafLabels = l.leafLabels ++ r.leafLabels :=
  rfl

/-- Number of internal binary branch vertices of a binary tree shape. -/
def numBranches : BinaryTreeShape α → ℕ
  | .leaf _ => 0
  | .branch l r => l.numBranches + r.numBranches + 1

@[simp, grind =]
theorem numBranches_leaf (a : α) : (.leaf a : BinaryTreeShape α).numBranches = 0 :=
  rfl

@[simp, grind =]
theorem numBranches_branch (l r : BinaryTreeShape α) :
    (.branch l r : BinaryTreeShape α).numBranches = l.numBranches + r.numBranches + 1 :=
  rfl

/-- A binary tree shape with `k` internal branches has `k + 1` leaves. -/
theorem length_leafLabels_eq_numBranches_add_one (t : BinaryTreeShape α) :
    t.leafLabels.length = t.numBranches + 1 := by
  induction t with
  | leaf _ => rfl
  | branch _ _ ihl ihr =>
    simp only [leafLabels_branch, List.length_append, numBranches_branch, ihl, ihr]
    omega

/-- Every binary tree shape has at least one leaf label. -/
@[simp]
theorem leafLabels_ne_nil (t : BinaryTreeShape α) : t.leafLabels ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [length_leafLabels_eq_numBranches_add_one, List.length_nil] at hlen
  omega

/-- A binary tree shape has zero internal branches if and only if it is a single leaf. -/
@[simp]
theorem numBranches_eq_zero_iff (t : BinaryTreeShape α) :
    t.numBranches = 0 ↔ ∃ a, t = .leaf a := by
  cases t <;> simp

end Basic

section MinLabel

variable {α : Type*} [LinearOrder α]

/-- The minimum leaf label occurring in a binary tree shape. -/
def minLabel : BinaryTreeShape α → α
  | .leaf a => a
  | .branch l r => min l.minLabel r.minLabel

@[simp, grind =]
theorem minLabel_leaf (a : α) : (.leaf a : BinaryTreeShape α).minLabel = a := rfl

@[simp, grind =]
theorem minLabel_branch (l r : BinaryTreeShape α) :
    (.branch l r : BinaryTreeShape α).minLabel = min l.minLabel r.minLabel := rfl

/-- The minimum label of a binary tree shape actually occurs among its leaves. -/
theorem minLabel_mem_leafLabels (t : BinaryTreeShape α) : t.minLabel ∈ t.leafLabels := by
  induction t with
  | leaf _ => simp
  | branch l r ihl ihr =>
    simp only [minLabel_branch, leafLabels_branch, List.mem_append]
    rcases min_choice l.minLabel r.minLabel with h | h <;> rw [h]
    · exact Or.inl ihl
    · exact Or.inr ihr

/-- Every leaf label of a binary tree shape is bounded below by its minimum label. -/
theorem minLabel_le_of_mem_leafLabels {t : BinaryTreeShape α} {a : α} (ha : a ∈ t.leafLabels) :
    t.minLabel ≤ a := by
  induction t with
  | leaf _ =>
    simp only [leafLabels_leaf, List.mem_singleton] at ha
    rw [ha, minLabel_leaf]
  | branch _ _ ihl ihr =>
    simp only [leafLabels_branch, List.mem_append] at ha
    rw [minLabel_branch]
    exact ha.elim (fun hl ↦ min_le_of_left_le (ihl hl)) (fun hr ↦ min_le_of_right_le (ihr hr))

end MinLabel

/-! ### 2. Nonplanar Equivalence Relation -/

section Nonplanar

variable {α : Type*}

/-- Equivalence relation identifying two binary tree shapes up to arbitrary left/right swaps of
sibling subtrees at internal vertices. -/
inductive SameNonplanarTree : BinaryTreeShape α → BinaryTreeShape α → Prop
  | leaf (a : α) : SameNonplanarTree (.leaf a) (.leaf a)
  | branch {l₁ l₂ r₁ r₂ : BinaryTreeShape α} :
      SameNonplanarTree l₁ l₂ → SameNonplanarTree r₁ r₂ →
      SameNonplanarTree (.branch l₁ r₁) (.branch l₂ r₂)
  | branch_swap {l₁ l₂ r₁ r₂ : BinaryTreeShape α} :
      SameNonplanarTree l₁ r₂ → SameNonplanarTree r₁ l₂ →
      SameNonplanarTree (.branch l₁ r₁) (.branch l₂ r₂)

namespace SameNonplanarTree

/-- Nonplanar equivalence is reflexive. -/
theorem refl (t : BinaryTreeShape α) : SameNonplanarTree t t := by
  induction t with
  | leaf a => exact .leaf a
  | branch _ _ ihl ihr => exact .branch ihl ihr

/-- Nonplanar equivalence is symmetric. -/
theorem symm {t₁ t₂ : BinaryTreeShape α} (h : SameNonplanarTree t₁ t₂) :
    SameNonplanarTree t₂ t₁ := by
  induction h with
  | leaf a => exact .leaf a
  | branch _ _ ihl ihr => exact .branch ihl ihr
  | branch_swap _ _ ih1 ih2 => exact .branch_swap ih2 ih1

/-- Nonplanar equivalence is transitive. -/
theorem trans {t₁ t₂ t₃ : BinaryTreeShape α} (h₁ : SameNonplanarTree t₁ t₂)
    (h₂ : SameNonplanarTree t₂ t₃) : SameNonplanarTree t₁ t₃ := by
  induction h₁ generalizing t₃ with
  | leaf a => cases h₂; exact .leaf a
  | branch _ _ ihl ihr =>
    cases h₂ with
    | branch hl' hr' => exact .branch (ihl hl') (ihr hr')
    | branch_swap hl' hr' => exact .branch_swap (ihl hl') (ihr hr')
  | branch_swap _ _ ih1 ih2 =>
    cases h₂ with
    | branch hl' hr' => exact .branch_swap (ih1 hr') (ih2 hl')
    | branch_swap hl' hr' => exact .branch (ih1 hr') (ih2 hl')

/-- Swapping the two children of a branch yields a nonplanar-equivalent tree. -/
theorem branch_swap_self (l r : BinaryTreeShape α) :
    SameNonplanarTree (.branch l r) (.branch r l) :=
  .branch_swap (refl l) (refl r)

@[simp]
theorem leaf_left_iff {a : α} {t : BinaryTreeShape α} :
    SameNonplanarTree (.leaf a) t ↔ t = .leaf a :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .leaf a⟩

@[simp]
theorem leaf_right_iff {t : BinaryTreeShape α} {a : α} :
    SameNonplanarTree t (.leaf a) ↔ t = .leaf a :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .leaf a⟩

theorem branch_iff {l₁ r₁ l₂ r₂ : BinaryTreeShape α} :
    SameNonplanarTree (.branch l₁ r₁) (.branch l₂ r₂) ↔
      (SameNonplanarTree l₁ l₂ ∧ SameNonplanarTree r₁ r₂) ∨
        (SameNonplanarTree l₁ r₂ ∧ SameNonplanarTree r₁ l₂) :=
  ⟨fun h ↦ by
      cases h with
      | branch hl hr => exact .inl ⟨hl, hr⟩
      | branch_swap h1 h2 => exact .inr ⟨h1, h2⟩,
    fun h ↦ h.elim (fun ⟨hl, hr⟩ ↦ .branch hl hr) (fun ⟨h1, h2⟩ ↦ .branch_swap h1 h2)⟩

/-- Nonplanar-equivalent trees have the same number of internal branches. -/
theorem numBranches_eq {t₁ t₂ : BinaryTreeShape α} (h : SameNonplanarTree t₁ t₂) :
    t₁.numBranches = t₂.numBranches := by
  induction h with
  | leaf _ => rfl
  | branch _ _ ihl ihr => simp [ihl, ihr]
  | branch_swap _ _ ih1 ih2 => simp [ih1, ih2]; omega

/-- Nonplanar-equivalent trees have permuted leaf label lists. -/
theorem leafLabels_perm {t₁ t₂ : BinaryTreeShape α} (h : SameNonplanarTree t₁ t₂) :
    t₁.leafLabels.Perm t₂.leafLabels := by
  induction h with
  | leaf _ => exact List.Perm.refl _
  | branch _ _ ihl ihr => exact ihl.append ihr
  | branch_swap _ _ ih1 ih2 => exact (ih1.append ih2).trans List.perm_append_comm

/-- Duplicate-freeness of leaf labels is invariant under nonplanar equivalence. -/
theorem nodup_leafLabels_iff {t₁ t₂ : BinaryTreeShape α} (h : SameNonplanarTree t₁ t₂) :
    t₁.leafLabels.Nodup ↔ t₂.leafLabels.Nodup :=
  h.leafLabels_perm.nodup_iff

/-- Nonplanar-equivalent trees over a linear order share the same minimum leaf label. -/
theorem minLabel_eq [LinearOrder α] {t₁ t₂ : BinaryTreeShape α} (h : SameNonplanarTree t₁ t₂) :
    t₁.minLabel = t₂.minLabel := by
  induction h with
  | leaf _ => rfl
  | branch _ _ ihl ihr => simp [ihl, ihr]
  | branch_swap _ _ ih1 ih2 => simp [ih1, ih2, min_comm]

end SameNonplanarTree

/-- Setoid of binary tree shapes modulo nonplanar swap equivalence. -/
instance sameNonplanarTreeSetoid (α : Type*) : Setoid (BinaryTreeShape α) where
  r := SameNonplanarTree
  iseqv := ⟨SameNonplanarTree.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Decidability of nonplanar swap equivalence for decidable leaf labels. -/
instance instDecidableRelSameNonplanarTree [DecidableEq α] :
    DecidableRel (@SameNonplanarTree α)
  | .leaf a, .leaf b =>
    decidable_of_iff (a = b) ⟨fun h ↦ h ▸ .leaf a, fun h ↦ by cases h; rfl⟩
  | .leaf _, .branch _ _ => isFalse fun h ↦ by cases h
  | .branch _ _, .leaf _ => isFalse fun h ↦ by cases h
  | .branch l₁ r₁, .branch l₂ r₂ =>
    let _ : Decidable (SameNonplanarTree l₁ l₂) := instDecidableRelSameNonplanarTree l₁ l₂
    let _ : Decidable (SameNonplanarTree r₁ r₂) := instDecidableRelSameNonplanarTree r₁ r₂
    let _ : Decidable (SameNonplanarTree l₁ r₂) := instDecidableRelSameNonplanarTree l₁ r₂
    let _ : Decidable (SameNonplanarTree r₁ l₂) := instDecidableRelSameNonplanarTree r₁ l₂
    decidable_of_iff
      ((SameNonplanarTree l₁ l₂ ∧ SameNonplanarTree r₁ r₂) ∨
        (SameNonplanarTree l₁ r₂ ∧ SameNonplanarTree r₁ l₂))
      SameNonplanarTree.branch_iff.symm

end Nonplanar

/-! ### 3. Canonical Representatives of Nonplanar Trees -/

section Canonical

variable {α : Type*} [LinearOrder α]

/-- A binary tree shape is canonical when at every internal branch the minimum leaf label of the
left subtree is strictly smaller than that of the right subtree. -/
def IsCanonical : BinaryTreeShape α → Prop
  | .leaf _ => True
  | .branch l r => l.minLabel < r.minLabel ∧ l.IsCanonical ∧ r.IsCanonical

@[simp]
theorem isCanonical_leaf (a : α) : (.leaf a : BinaryTreeShape α).IsCanonical := trivial

@[simp, grind =]
theorem isCanonical_branch_iff (l r : BinaryTreeShape α) :
    (.branch l r : BinaryTreeShape α).IsCanonical ↔
      l.minLabel < r.minLabel ∧ l.IsCanonical ∧ r.IsCanonical := Iff.rfl

/-- Decidability of the canonical-representative predicate on linearly ordered leaf labels. -/
instance instDecidableIsCanonical (t : BinaryTreeShape α) : Decidable t.IsCanonical :=
  match t with
  | .leaf _ => inferInstanceAs (Decidable True)
  | .branch l r =>
    let _ : Decidable l.IsCanonical := instDecidableIsCanonical l
    let _ : Decidable r.IsCanonical := instDecidableIsCanonical r
    inferInstanceAs (Decidable (l.minLabel < r.minLabel ∧ l.IsCanonical ∧ r.IsCanonical))

/-- Combine two subtrees in canonical order by placing the one with smaller minimum label on the
left. -/
def symmBranch (t₁ t₂ : BinaryTreeShape α) : BinaryTreeShape α :=
  if t₁.minLabel ≤ t₂.minLabel then .branch t₁ t₂ else .branch t₂ t₁

/-- Definitional unfolding of `BinaryTreeShape.symmBranch`. -/
theorem symmBranch_def (t₁ t₂ : BinaryTreeShape α) :
    symmBranch t₁ t₂ = if t₁.minLabel ≤ t₂.minLabel then .branch t₁ t₂ else .branch t₂ t₁ := rfl

/-- Evaluation of `symmBranch` when the left subtree has smaller or equal minimum label. -/
theorem symmBranch_of_le {t₁ t₂ : BinaryTreeShape α} (h : t₁.minLabel ≤ t₂.minLabel) :
    symmBranch t₁ t₂ = .branch t₁ t₂ := by simp [symmBranch, h]

/-- Evaluation of `symmBranch` when the right subtree has strictly smaller minimum label. -/
theorem symmBranch_of_gt {t₁ t₂ : BinaryTreeShape α} (h : t₂.minLabel < t₁.minLabel) :
    symmBranch t₁ t₂ = .branch t₂ t₁ := by simp [symmBranch, not_le_of_gt h]

/-- `symmBranch` is commutative whenever the two subtrees have distinct minimum labels. -/
theorem symmBranch_comm (t₁ t₂ : BinaryTreeShape α) (hne : t₁.minLabel ≠ t₂.minLabel) :
    symmBranch t₁ t₂ = symmBranch t₂ t₁ := by
  rcases lt_trichotomy t₁.minLabel t₂.minLabel with hlt | heq | hgt
  · rw [symmBranch_of_le (le_of_lt hlt), symmBranch_of_gt hlt]
  · exact absurd heq hne
  · rw [symmBranch_of_gt hgt, symmBranch_of_le (le_of_lt hgt)]

/-- `symmBranch t₁ t₂` is canonical if and only if both subtrees are canonical and have distinct
minimum labels. -/
theorem isCanonical_symmBranch_iff (t₁ t₂ : BinaryTreeShape α) :
    (symmBranch t₁ t₂).IsCanonical ↔
      t₁.minLabel ≠ t₂.minLabel ∧ t₁.IsCanonical ∧ t₂.IsCanonical := by
  by_cases hle : t₁.minLabel ≤ t₂.minLabel
  · rw [symmBranch_of_le hle, isCanonical_branch_iff]
    exact ⟨fun ⟨hlt, h₁, h₂⟩ ↦ ⟨ne_of_lt hlt, h₁, h₂⟩,
      fun ⟨hne, h₁, h₂⟩ ↦ ⟨lt_of_le_of_ne hle hne, h₁, h₂⟩⟩
  · have hgt : t₂.minLabel < t₁.minLabel := lt_of_not_ge hle
    rw [symmBranch_of_gt hgt, isCanonical_branch_iff]
    exact ⟨fun ⟨_, h₂, h₁⟩ ↦ ⟨ne_of_gt hgt, h₁, h₂⟩, fun ⟨_, h₁, h₂⟩ ↦ ⟨hgt, h₂, h₁⟩⟩

/-- If `t₁` and `t₂` are canonical with distinct minimum labels, then `symmBranch t₁ t₂` is
canonical. -/
theorem isCanonical_symmBranch {t₁ t₂ : BinaryTreeShape α} (hne : t₁.minLabel ≠ t₂.minLabel)
    (h₁ : t₁.IsCanonical) (h₂ : t₂.IsCanonical) : (symmBranch t₁ t₂).IsCanonical :=
  (isCanonical_symmBranch_iff t₁ t₂).mpr ⟨hne, h₁, h₂⟩

@[simp, grind =]
theorem minLabel_symmBranch (t₁ t₂ : BinaryTreeShape α) :
    (symmBranch t₁ t₂).minLabel = min t₁.minLabel t₂.minLabel := by
  by_cases hle : t₁.minLabel ≤ t₂.minLabel
  · simp [symmBranch_of_le hle]
  · simp [symmBranch_of_gt (lt_of_not_ge hle), min_comm]

@[simp, grind =]
theorem numBranches_symmBranch (t₁ t₂ : BinaryTreeShape α) :
    (symmBranch t₁ t₂).numBranches = t₁.numBranches + t₂.numBranches + 1 := by
  by_cases hle : t₁.minLabel ≤ t₂.minLabel
  · simp [symmBranch_of_le hle]
  · simp [symmBranch_of_gt (lt_of_not_ge hle)]; omega

/-- The leaf labels of `symmBranch t₁ t₂` form a permutation of `t₁.leafLabels ++ t₂.leafLabels`. -/
theorem leafLabels_symmBranch_perm (t₁ t₂ : BinaryTreeShape α) :
    (symmBranch t₁ t₂).leafLabels.Perm (t₁.leafLabels ++ t₂.leafLabels) := by
  by_cases hle : t₁.minLabel ≤ t₂.minLabel
  · rw [symmBranch_of_le hle]; exact List.Perm.refl _
  · rw [symmBranch_of_gt (lt_of_not_ge hle)]; exact List.perm_append_comm

@[simp, grind =]
theorem toFinset_leafLabels_symmBranch (t₁ t₂ : BinaryTreeShape α) :
    (symmBranch t₁ t₂).leafLabels.toFinset = t₁.leafLabels.toFinset ∪ t₂.leafLabels.toFinset := by
  ext x
  simp only [List.mem_toFinset, (leafLabels_symmBranch_perm t₁ t₂).mem_iff, List.mem_append,
    Finset.mem_union]

/-- `symmBranch t₁ t₂` is nonplanar-equivalent to `.branch t₁ t₂`. -/
theorem sameNonplanarTree_symmBranch (t₁ t₂ : BinaryTreeShape α) :
    SameNonplanarTree (symmBranch t₁ t₂) (.branch t₁ t₂) := by
  by_cases hle : t₁.minLabel ≤ t₂.minLabel
  · rw [symmBranch_of_le hle]; exact SameNonplanarTree.refl _
  · rw [symmBranch_of_gt (lt_of_not_ge hle)]; exact SameNonplanarTree.branch_swap_self t₂ t₁

/-- Canonicalize a binary tree shape by recursively ordering sibling branches via `symmBranch`. -/
def canonicalize : BinaryTreeShape α → BinaryTreeShape α
  | .leaf a => .leaf a
  | .branch l r => symmBranch l.canonicalize r.canonicalize

@[simp, grind =]
theorem canonicalize_leaf (a : α) : (.leaf a : BinaryTreeShape α).canonicalize = .leaf a := rfl

@[simp, grind =]
theorem canonicalize_branch (l r : BinaryTreeShape α) :
    (.branch l r : BinaryTreeShape α).canonicalize = symmBranch l.canonicalize r.canonicalize := rfl

/-- Canonicalizing a binary tree shape stays in the same nonplanar equivalence class. -/
theorem sameNonplanarTree_canonicalize (t : BinaryTreeShape α) :
    SameNonplanarTree t t.canonicalize := by
  induction t with
  | leaf _ => exact SameNonplanarTree.refl _
  | branch l r ihl ihr =>
    exact (SameNonplanarTree.branch ihl ihr).trans
      (sameNonplanarTree_symmBranch l.canonicalize r.canonicalize).symm

@[simp]
theorem minLabel_canonicalize (t : BinaryTreeShape α) : t.canonicalize.minLabel = t.minLabel :=
  (sameNonplanarTree_canonicalize t).minLabel_eq.symm

@[simp]
theorem numBranches_canonicalize (t : BinaryTreeShape α) :
    t.canonicalize.numBranches = t.numBranches :=
  (sameNonplanarTree_canonicalize t).numBranches_eq.symm

/-- Canonicalization preserves the leaf labels up to permutation. -/
theorem leafLabels_canonicalize_perm (t : BinaryTreeShape α) :
    t.canonicalize.leafLabels.Perm t.leafLabels :=
  (sameNonplanarTree_canonicalize t).symm.leafLabels_perm

/-- Canonicalizing any tree with pairwise distinct leaf labels yields a canonical tree. -/
theorem isCanonical_canonicalize {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) :
    t.canonicalize.IsCanonical := by
  induction t with
  | leaf _ => simp
  | branch l r ihl ihr =>
    rw [leafLabels_branch, List.nodup_append] at hd
    rcases hd with ⟨hdl, hdr, hdisj⟩
    refine isCanonical_symmBranch ?_ (ihl hdl) (ihr hdr)
    have hml : l.canonicalize.minLabel ∈ l.leafLabels :=
      (leafLabels_canonicalize_perm l).mem_iff.mp (minLabel_mem_leafLabels l.canonicalize)
    have hmr : r.canonicalize.minLabel ∈ r.leafLabels :=
      (leafLabels_canonicalize_perm r).mem_iff.mp (minLabel_mem_leafLabels r.canonicalize)
    exact hdisj _ hml _ hmr

/-- Canonical trees are fixed points of `canonicalize`. -/
theorem canonicalize_eq_self_of_isCanonical {t : BinaryTreeShape α} (hc : t.IsCanonical) :
    t.canonicalize = t := by
  induction t with
  | leaf _ => rfl
  | branch l r ihl ihr =>
    rcases (isCanonical_branch_iff l r).mp hc with ⟨hlt, hcl, hcr⟩
    rw [canonicalize_branch, ihl hcl, ihr hcr, symmBranch_of_le (le_of_lt hlt)]

/-- Two canonical trees that are nonplanar-equivalent are literally equal. -/
theorem eq_of_sameNonplanarTree_of_isCanonical {t₁ t₂ : BinaryTreeShape α}
    (hs : SameNonplanarTree t₁ t₂) (hc₁ : t₁.IsCanonical) (hc₂ : t₂.IsCanonical) :
    t₁ = t₂ := by
  induction hs with
  | leaf _ => rfl
  | branch _ _ ihl ihr =>
    rcases (isCanonical_branch_iff _ _).mp hc₁ with ⟨_, hcl₁, hcr₁⟩
    rcases (isCanonical_branch_iff _ _).mp hc₂ with ⟨_, hcl₂, hcr₂⟩
    exact congrArg₂ BinaryTreeShape.branch (ihl hcl₁ hcl₂) (ihr hcr₁ hcr₂)
  | @branch_swap l₁ l₂ r₁ r₂ h1 h2 _ _ =>
    rcases (isCanonical_branch_iff l₁ r₁).mp hc₁ with ⟨hlt₁, _, _⟩
    rcases (isCanonical_branch_iff l₂ r₂).mp hc₂ with ⟨hlt₂, _, _⟩
    rw [h1.minLabel_eq, h2.minLabel_eq] at hlt₁
    exact absurd (lt_trans hlt₁ hlt₂) (lt_irrefl _)

@[simp]
theorem canonicalize_canonicalize {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) :
    t.canonicalize.canonicalize = t.canonicalize :=
  canonicalize_eq_self_of_isCanonical (isCanonical_canonicalize hd)

/-- Nonplanar-equivalent trees with duplicate-free leaf labels have identical canonicalizations. -/
theorem canonicalize_eq_of_sameNonplanarTree {t₁ t₂ : BinaryTreeShape α}
    (h : SameNonplanarTree t₁ t₂) (hd : t₁.leafLabels.Nodup) :
    t₁.canonicalize = t₂.canonicalize :=
  eq_of_sameNonplanarTree_of_isCanonical
    ((sameNonplanarTree_canonicalize t₁).symm.trans (h.trans (sameNonplanarTree_canonicalize t₂)))
    (isCanonical_canonicalize hd)
    (isCanonical_canonicalize (h.nodup_leafLabels_iff.mp hd))

/-- Every binary tree shape with pairwise distinct leaf labels has a unique canonical representative
in its nonplanar equivalence class. -/
theorem existsUnique_isCanonical_of_nodup {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) :
    ∃! c : BinaryTreeShape α, SameNonplanarTree t c ∧ c.IsCanonical :=
  ⟨t.canonicalize, ⟨sameNonplanarTree_canonicalize t, isCanonical_canonicalize hd⟩,
    fun c ⟨hsc, hcc⟩ ↦
      (eq_of_sameNonplanarTree_of_isCanonical (t₂ := c)
        ((sameNonplanarTree_canonicalize t).symm.trans hsc)
        (isCanonical_canonicalize hd) hcc).symm⟩

end Canonical

section QuotientEquiv

/-- Setoid restricting `SameNonplanarTree` to trees with pairwise distinct leaf labels. -/
instance nodupSameNonplanarTreeSetoid (α : Type*) :
    Setoid {t : BinaryTreeShape α // t.leafLabels.Nodup} where
  r t₁ t₂ := SameNonplanarTree t₁.val t₂.val
  iseqv := ⟨fun t ↦ SameNonplanarTree.refl t.val, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp]
theorem nodupSetoid_equiv_iff {α : Type*}
    (t₁ t₂ : {t : BinaryTreeShape α // t.leafLabels.Nodup}) :
    t₁ ≈ t₂ ↔ SameNonplanarTree t₁.val t₂.val := Iff.rfl

/-- Canonical equivalence between the quotient of duplicate-free binary tree shapes modulo
nonplanar swaps and the subtype of duplicate-free canonical binary tree shapes. -/
def nonplanarQuotientEquivCanonical {α : Type*} [LinearOrder α] :
    Quotient (nodupSameNonplanarTreeSetoid α) ≃
      {t : BinaryTreeShape α // t.leafLabels.Nodup ∧ t.IsCanonical} where
  toFun := Quotient.lift
    (fun t ↦ ⟨t.val.canonicalize,
      (sameNonplanarTree_canonicalize t.val).nodup_leafLabels_iff.mp t.property,
      isCanonical_canonicalize t.property⟩)
    (fun t₁ t₂ h ↦ Subtype.ext (canonicalize_eq_of_sameNonplanarTree (t₂ := t₂.val) h t₁.property))
  invFun t := Quotient.mk (nodupSameNonplanarTreeSetoid α) ⟨t.val, t.property.1⟩
  left_inv := Quotient.ind fun t ↦ Quotient.sound (sameNonplanarTree_canonicalize t.val).symm
  right_inv t := Subtype.ext (canonicalize_eq_self_of_isCanonical t.property.2)

@[simp]
theorem nonplanarQuotientEquivCanonical_mk {α : Type*} [LinearOrder α]
    (t : {t : BinaryTreeShape α // t.leafLabels.Nodup}) :
    nonplanarQuotientEquivCanonical (Quotient.mk (nodupSameNonplanarTreeSetoid α) t) =
      ⟨t.val.canonicalize,
        (sameNonplanarTree_canonicalize t.val).nodup_leafLabels_iff.mp t.property,
        isCanonical_canonicalize t.property⟩ := rfl

@[simp]
theorem nonplanarQuotientEquivCanonical_symm_apply {α : Type*} [LinearOrder α]
    (t : {t : BinaryTreeShape α // t.leafLabels.Nodup ∧ t.IsCanonical}) :
    nonplanarQuotientEquivCanonical.symm t =
      Quotient.mk (nodupSameNonplanarTreeSetoid α) ⟨t.val, t.property.1⟩ := rfl

end QuotientEquiv

section Witnesses

/-- Non-vacuity witness showing that `IsCanonical` holds for a nontrivial binary tree shape on
`ℕ`. -/
theorem exists_isCanonical : ∃ t : BinaryTreeShape ℕ, t.IsCanonical :=
  ⟨.branch (.leaf 1) (.leaf 2), by decide⟩

/-- Non-tautology witness showing that `IsCanonical` fails for a branch whose left label exceeds
its right label. -/
theorem exists_not_isCanonical : ∃ t : BinaryTreeShape ℕ, ¬ t.IsCanonical :=
  ⟨.branch (.leaf 2) (.leaf 1), by decide⟩

end Witnesses

/-! ### 4. Leaf Substitution and Cherry Sets -/

section SubstLeaves

variable {α : Type*} [LinearOrder α]

/-- Substitute a subtree `env a` for every leaf `.leaf a` of a binary tree shape, ordering sibling
branches canonically via `symmBranch`. -/
def substLeaves (env : α → BinaryTreeShape α) : BinaryTreeShape α → BinaryTreeShape α
  | .leaf a => env a
  | .branch l r => symmBranch (l.substLeaves env) (r.substLeaves env)

@[simp, grind =]
theorem substLeaves_leaf (env : α → BinaryTreeShape α) (a : α) :
    (.leaf a : BinaryTreeShape α).substLeaves env = env a := rfl

@[simp, grind =]
theorem substLeaves_branch (env : α → BinaryTreeShape α) (l r : BinaryTreeShape α) :
    (.branch l r : BinaryTreeShape α).substLeaves env =
      symmBranch (l.substLeaves env) (r.substLeaves env) := rfl

/-- Leaf substitution depends only on the values of `env` at leaves actually occurring in `t`. -/
theorem substLeaves_congr {env₁ env₂ : α → BinaryTreeShape α} {t : BinaryTreeShape α}
    (h : ∀ x ∈ t.leafLabels, env₁ x = env₂ x) :
    t.substLeaves env₁ = t.substLeaves env₂ := by
  induction t with
  | leaf a => exact h a (by simp)
  | branch _ _ ihl ihr =>
    simp only [substLeaves_branch]
    rw [ihl fun x hx ↦ h x (by simp [hx]), ihr fun x hx ↦ h x (by simp [hx])]

/-- Substituting `.leaf` across a canonical tree returns the tree unchanged. -/
theorem substLeaves_leaf_eq_self {t : BinaryTreeShape α} (hc : t.IsCanonical) :
    t.substLeaves BinaryTreeShape.leaf = t := by
  induction t with
  | leaf _ => rfl
  | branch l r ihl ihr =>
    rcases (isCanonical_branch_iff l r).mp hc with ⟨hlt, hcl, hcr⟩
    rw [substLeaves_branch, ihl hcl, ihr hcr, symmBranch_of_le (le_of_lt hlt)]

/-- If `env` maps every leaf label of a canonical tree `t` to itself as a singleton leaf, then
`t.substLeaves env = t`. -/
theorem substLeaves_eq_self_of_forall_eq_leaf {env : α → BinaryTreeShape α}
    {t : BinaryTreeShape α} (hc : t.IsCanonical) (henv : ∀ x ∈ t.leafLabels, env x = .leaf x) :
    t.substLeaves env = t := by
  rw [substLeaves_congr henv, substLeaves_leaf_eq_self hc]

/-- The minimum label of `t.substLeaves env` is attained by `(env x).minLabel` for some leaf
label `x` of `t`. -/
theorem exists_mem_leafLabels_minLabel_substLeaves (env : α → BinaryTreeShape α)
    (t : BinaryTreeShape α) :
    ∃ x ∈ t.leafLabels, (t.substLeaves env).minLabel = (env x).minLabel := by
  induction t with
  | leaf a => exact ⟨a, by simp, rfl⟩
  | branch l r ihl ihr =>
    simp only [substLeaves_branch, minLabel_symmBranch, leafLabels_branch, List.mem_append]
    rcases min_choice (l.substLeaves env).minLabel (r.substLeaves env).minLabel with h | h <;>
      rw [h]
    · rcases ihl with ⟨x, hx, hxeq⟩; exact ⟨x, Or.inl hx, hxeq⟩
    · rcases ihr with ⟨x, hx, hxeq⟩; exact ⟨x, Or.inr hx, hxeq⟩

/-- Leaf substitution commutes with `symmBranch` whenever the substituted subtrees retain distinct
minimum labels. -/
theorem substLeaves_symmBranch {env : α → BinaryTreeShape α} {t₁ t₂ : BinaryTreeShape α}
    (hne : (t₁.substLeaves env).minLabel ≠ (t₂.substLeaves env).minLabel) :
    (symmBranch t₁ t₂).substLeaves env = symmBranch (t₁.substLeaves env) (t₂.substLeaves env) := by
  by_cases hle : t₁.minLabel ≤ t₂.minLabel
  · rw [symmBranch_of_le hle, substLeaves_branch]
  · rw [symmBranch_of_gt (lt_of_not_ge hle), substLeaves_branch]
    exact symmBranch_comm (t₂.substLeaves env) (t₁.substLeaves env) hne.symm

/-- Disjointness of minimum labels under `env` across the leaves of `t₁` and `t₂` ensures that
the substituted trees have distinct minimum labels. -/
theorem minLabel_substLeaves_ne_of_disjoint {env : α → BinaryTreeShape α}
    {t₁ t₂ : BinaryTreeShape α}
    (hdisj : ∀ x ∈ t₁.leafLabels, ∀ y ∈ t₂.leafLabels, (env x).minLabel ≠ (env y).minLabel) :
    (t₁.substLeaves env).minLabel ≠ (t₂.substLeaves env).minLabel := by
  rcases exists_mem_leafLabels_minLabel_substLeaves env t₁ with ⟨x, hx, hxeq⟩
  rcases exists_mem_leafLabels_minLabel_substLeaves env t₂ with ⟨y, hy, hyeq⟩
  rw [hxeq, hyeq]
  exact hdisj x hx y hy

end SubstLeaves

section Cherries

variable {α : Type*} [DecidableEq α]

/-- The finite set of unordered leaf pairs `{a, b}` corresponding to the cherries
`.branch (.leaf a) (.leaf b)` of a binary tree shape. -/
def cherries : BinaryTreeShape α → Finset (Finset α)
  | .leaf _ => ∅
  | .branch (.leaf a) (.leaf b) => {{a, b}}
  | .branch l r => l.cherries ∪ r.cherries

@[simp, grind =]
theorem cherries_leaf (a : α) : (.leaf a : BinaryTreeShape α).cherries = ∅ := rfl

@[simp, grind =]
theorem cherries_cherry (a b : α) :
    (.branch (.leaf a) (.leaf b) : BinaryTreeShape α).cherries = {{a, b}} := rfl

/-- On any branch that is not itself a cherry, `cherries` is the union of the cherries of its two
subtrees. -/
theorem cherries_branch_of_not_leaves {l r : BinaryTreeShape α}
    (h : ¬ ∃ a b, l = .leaf a ∧ r = .leaf b) :
    (.branch l r : BinaryTreeShape α).cherries = l.cherries ∪ r.cherries := by
  cases l with
  | leaf a =>
    cases r with
    | leaf b => exact absurd ⟨a, b, rfl, rfl⟩ h
    | branch _ _ => rfl
  | branch _ _ => rfl

/-- Every cherry block of `t` is contained in the finset of leaf labels of `t`. -/
theorem subset_leafLabels_of_mem_cherries {t : BinaryTreeShape α} {c : Finset α}
    (hc : c ∈ t.cherries) : c ⊆ t.leafLabels.toFinset := by
  induction t with
  | leaf _ => simp at hc
  | branch l r ihl ihr =>
    by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
    · rcases hch with ⟨a, b, rfl, rfl⟩
      simp only [cherries_cherry, Finset.mem_singleton] at hc
      subst hc
      intro x hx
      simpa [leafLabels_branch, leafLabels_leaf] using hx
    · rw [cherries_branch_of_not_leaves hch, Finset.mem_union] at hc
      exact hc.elim (fun h ↦ (ihl h).trans (by simp)) (fun h ↦ (ihr h).trans (by simp))

/-- Every cherry of `l` is also a cherry of `.branch l r`. -/
theorem cherries_left_subset (l r : BinaryTreeShape α) :
    l.cherries ⊆ (.branch l r : BinaryTreeShape α).cherries := by
  by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
  · rcases hch with ⟨a, b, rfl, rfl⟩; simp
  · rw [cherries_branch_of_not_leaves hch]; exact Finset.subset_union_left

/-- Every cherry of `r` is also a cherry of `.branch l r`. -/
theorem cherries_right_subset (l r : BinaryTreeShape α) :
    r.cherries ⊆ (.branch l r : BinaryTreeShape α).cherries := by
  by_cases hch : ∃ a b, l = .leaf a ∧ r = .leaf b
  · rcases hch with ⟨a, b, rfl, rfl⟩; simp
  · rw [cherries_branch_of_not_leaves hch]; exact Finset.subset_union_right

/-- Nonplanar-equivalent trees have identical cherry sets. -/
theorem SameNonplanarTree.cherries_eq {t₁ t₂ : BinaryTreeShape α}
    (h : SameNonplanarTree t₁ t₂) : t₁.cherries = t₂.cherries := by
  induction h with
  | leaf _ => rfl
  | @branch l₁ l₂ r₁ r₂ hl hr ihl ihr =>
    by_cases hch₁ : ∃ a b, l₁ = .leaf a ∧ r₁ = .leaf b
    · rcases hch₁ with ⟨a, b, rfl, rfl⟩
      rw [SameNonplanarTree.leaf_left_iff] at hl hr
      subst hl; subst hr; rfl
    · have hch₂ : ¬ ∃ a b, l₂ = .leaf a ∧ r₂ = .leaf b := by
        rintro ⟨a, b, rfl, rfl⟩
        rw [SameNonplanarTree.leaf_right_iff] at hl hr
        exact hch₁ ⟨a, b, hl, hr⟩
      rw [cherries_branch_of_not_leaves hch₁, cherries_branch_of_not_leaves hch₂, ihl, ihr]
  | @branch_swap l₁ l₂ r₁ r₂ h1 h2 ih1 ih2 =>
    by_cases hch₁ : ∃ a b, l₁ = .leaf a ∧ r₁ = .leaf b
    · rcases hch₁ with ⟨a, b, rfl, rfl⟩
      rw [SameNonplanarTree.leaf_left_iff] at h1 h2
      subst h1; subst h2; simpa using Finset.pair_comm a b
    · have hch₂ : ¬ ∃ a b, l₂ = .leaf a ∧ r₂ = .leaf b := by
        rintro ⟨a, b, rfl, rfl⟩
        rw [SameNonplanarTree.leaf_right_iff] at h1 h2
        exact hch₁ ⟨b, a, h1, h2⟩
      rw [cherries_branch_of_not_leaves hch₁, cherries_branch_of_not_leaves hch₂,
        ih1, ih2, Finset.union_comm]

end Cherries

/-- `symmBranch` preserves the cherry set. -/
theorem cherries_symmBranch {α : Type*} [LinearOrder α] (t₁ t₂ : BinaryTreeShape α) :
    (symmBranch t₁ t₂).cherries = (.branch t₁ t₂ : BinaryTreeShape α).cherries :=
  (sameNonplanarTree_symmBranch t₁ t₂).cherries_eq

/-! ### 5. Bounded-Fuel Enumeration of Tree Shapes -/

section TreesOfFuel

variable {α : Type*}

/-- Constructive list containing every binary tree shape with at most `fuel` internal branches and
leaf labels drawn from `labels`. -/
def treesOfFuel (labels : List α) : ℕ → List (BinaryTreeShape α)
  | 0 => labels.map .leaf
  | fuel + 1 =>
    let prev := treesOfFuel labels fuel
    prev ++ prev.flatMap fun l ↦ prev.map fun r ↦ .branch l r

@[simp]
theorem treesOfFuel_zero (labels : List α) : treesOfFuel labels 0 = labels.map .leaf := rfl

@[simp]
theorem treesOfFuel_succ (labels : List α) (fuel : ℕ) :
    treesOfFuel labels (fuel + 1) =
      treesOfFuel labels fuel ++
        (treesOfFuel labels fuel).flatMap fun l ↦
          (treesOfFuel labels fuel).map fun r ↦ .branch l r := rfl

/-- Increasing the branch fuel preserves membership in `treesOfFuel`. -/
theorem mem_treesOfFuel_of_le (labels : List α) {fuel₁ fuel₂ : ℕ} (h : fuel₁ ≤ fuel₂)
    {t : BinaryTreeShape α} (ht : t ∈ treesOfFuel labels fuel₁) :
    t ∈ treesOfFuel labels fuel₂ := by
  induction h with
  | refl => exact ht
  | step _ ih => exact List.mem_append_left _ ih

/-- Every binary tree shape with at most `fuel` branches and all leaf labels in `labels` belongs to
`treesOfFuel labels fuel`. -/
theorem mem_treesOfFuel {labels : List α} {fuel : ℕ} {t : BinaryTreeShape α}
    (hsub : ∀ a ∈ t.leafLabels, a ∈ labels) (hbr : t.numBranches ≤ fuel) :
    t ∈ treesOfFuel labels fuel := by
  induction t generalizing fuel with
  | leaf a =>
    refine mem_treesOfFuel_of_le labels (Nat.zero_le fuel) ?_
    simp only [treesOfFuel_zero, List.mem_map]
    exact ⟨a, hsub a (by simp), rfl⟩
  | branch l r ihl ihr =>
    cases fuel with
    | zero => simp only [numBranches_branch] at hbr; omega
    | succ k =>
      simp only [numBranches_branch] at hbr
      have hl : l ∈ treesOfFuel labels k :=
        ihl (fun a ha ↦ hsub a (by simp [ha])) (by omega)
      have hr : r ∈ treesOfFuel labels k :=
        ihr (fun a ha ↦ hsub a (by simp [ha])) (by omega)
      rw [treesOfFuel_succ]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, List.mem_map.mpr ⟨r, hr, rfl⟩⟩)

end TreesOfFuel

end BinaryTreeShape

/-! ### 6. Phylogenetic Trees on `n + 1` Leaves -/

/-- A binary tree shape on `ℕ` is a phylogenetic tree of order `n` when it is canonical (left
subtree minimum label strictly below right subtree minimum label at every branch) and its leaf
labels are a permutation of `[1, ..., n + 1]`. -/
def IsPhylogeneticTree (n : ℕ) (t : BinaryTreeShape ℕ) : Prop :=
  t.IsCanonical ∧ t.leafLabels.Perm (List.range' 1 (n + 1))

/-- Characterization of `IsPhylogeneticTree`. -/
@[simp, grind =]
theorem isPhylogeneticTree_iff (n : ℕ) (t : BinaryTreeShape ℕ) :
    IsPhylogeneticTree n t ↔ t.IsCanonical ∧ t.leafLabels.Perm (List.range' 1 (n + 1)) := Iff.rfl

/-- Decidability of `IsPhylogeneticTree n t`. -/
instance instDecidableIsPhylogeneticTree (n : ℕ) (t : BinaryTreeShape ℕ) :
    Decidable (IsPhylogeneticTree n t) :=
  decidable_of_iff (t.IsCanonical ∧ t.leafLabels.Perm (List.range' 1 (n + 1)))
    (isPhylogeneticTree_iff n t).symm

/-- Non-vacuity witness showing that `IsPhylogeneticTree 2` is inhabited. -/
theorem exists_isPhylogeneticTree_two : ∃ t : BinaryTreeShape ℕ, IsPhylogeneticTree 2 t :=
  ⟨.branch (.leaf 1) (.branch (.leaf 2) (.leaf 3)), by decide⟩

/-- Non-tautology witness showing that a non-canonical tree on `{1, 2, 3}` fails
`IsPhylogeneticTree 2`. -/
theorem exists_not_isPhylogeneticTree_two : ∃ t : BinaryTreeShape ℕ, ¬ IsPhylogeneticTree 2 t :=
  ⟨.branch (.leaf 2) (.branch (.leaf 1) (.leaf 3)), by decide⟩

/-- The finite type of phylogenetic trees on `n + 1` leaves labelled `1, ..., n + 1`, represented
as canonical nonplanar binary tree shapes. -/
def PhylogeneticTree (n : ℕ) : Type :=
  {t : BinaryTreeShape ℕ // IsPhylogeneticTree n t}

namespace PhylogeneticTree

/-- Decidable equality on `PhylogeneticTree n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (PhylogeneticTree n) :=
  inferInstanceAs (DecidableEq {t : BinaryTreeShape ℕ // IsPhylogeneticTree n t})

/-- Bundle a canonical binary tree shape whose leaf labels permute `[1, ..., n + 1]` as a
phylogenetic tree of order `n`. -/
def mk {n : ℕ} (t : BinaryTreeShape ℕ) (ht : IsPhylogeneticTree n t) : PhylogeneticTree n :=
  ⟨t, ht⟩

@[simp]
theorem val_mk {n : ℕ} (t : BinaryTreeShape ℕ) (ht : IsPhylogeneticTree n t) :
    (mk t ht).val = t := rfl

/-- Two phylogenetic trees are equal when their underlying canonical binary tree shapes are
equal. -/
@[ext]
theorem ext {n : ℕ} {T₁ T₂ : PhylogeneticTree n} (h : T₁.val = T₂.val) : T₁ = T₂ :=
  Subtype.ext h

/-- The underlying binary tree shape satisfies `IsPhylogeneticTree n`. -/
theorem isPhylogeneticTree {n : ℕ} (T : PhylogeneticTree n) : IsPhylogeneticTree n T.val :=
    T.property

/-- Every phylogenetic tree has a canonical underlying binary tree shape. -/
@[simp]
theorem isCanonical {n : ℕ} (T : PhylogeneticTree n) : T.val.IsCanonical := T.property.1

/-- The leaf labels of a phylogenetic tree of order `n` form a permutation of `[1, ..., n + 1]`. -/
theorem leafLabels_perm {n : ℕ} (T : PhylogeneticTree n) :
    T.val.leafLabels.Perm (List.range' 1 (n + 1)) := T.property.2

/-- The leaf labels of a phylogenetic tree are pairwise distinct. -/
@[simp]
theorem nodup_leafLabels {n : ℕ} (T : PhylogeneticTree n) : T.val.leafLabels.Nodup :=
  T.leafLabels_perm.nodup_iff.mpr List.nodup_range'

/-- A phylogenetic tree of order `n` has `n + 1` leaves. -/
@[simp]
theorem length_leafLabels {n : ℕ} (T : PhylogeneticTree n) : T.val.leafLabels.length = n + 1 := by
  rw [T.leafLabels_perm.length_eq, List.length_range']

/-- A phylogenetic tree of order `n` has `n` internal branches. -/
@[simp]
theorem numBranches_eq {n : ℕ} (T : PhylogeneticTree n) : T.val.numBranches = n := by
  have h := T.length_leafLabels
  rw [BinaryTreeShape.length_leafLabels_eq_numBranches_add_one] at h
  omega

/-- Membership in the leaf labels of a phylogenetic tree of order `n` is `[1, n + 1]`. -/
@[simp]
theorem mem_leafLabels_iff {n : ℕ} (T : PhylogeneticTree n) {x : ℕ} :
    x ∈ T.val.leafLabels ↔ 1 ≤ x ∧ x ≤ n + 1 := by
  rw [T.leafLabels_perm.mem_iff, List.mem_range'_1]
  omega

/-- The finset of leaf labels of a phylogenetic tree of order `n` is `Finset.Icc 1 (n + 1)`. -/
@[simp]
theorem toFinset_leafLabels {n : ℕ} (T : PhylogeneticTree n) :
    T.val.leafLabels.toFinset = Finset.Icc 1 (n + 1) := by
  ext x; simp

/-- Constructive `Fintype` instance for `PhylogeneticTree n` via bounded-fuel tree enumeration. -/
instance instFintype (n : ℕ) : Fintype (PhylogeneticTree n) :=
  Fintype.subtype
    ((BinaryTreeShape.treesOfFuel (List.range' 1 (n + 1)) n).toFinset.filter
      (IsPhylogeneticTree n))
    fun t ↦ by
      simp only [Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
      intro ht
      refine BinaryTreeShape.mem_treesOfFuel (fun a ha ↦ ht.2.mem_iff.mp ha) ?_
      have hlen := ht.2.length_eq
      rw [BinaryTreeShape.length_leafLabels_eq_numBranches_add_one, List.length_range'] at hlen
      omega

/-- For `n = 0` (`1` leaf), there is a unique phylogenetic tree `.leaf 1`. -/
instance instUniqueZero : Unique (PhylogeneticTree 0) where
  default := ⟨.leaf 1, by decide⟩
  uniq T := by
    ext
    have hlen : T.val.leafLabels = [1] := List.perm_singleton.mp T.leafLabels_perm
    rcases (BinaryTreeShape.numBranches_eq_zero_iff T.val).mp T.numBranches_eq with ⟨a, ha⟩
    rw [ha] at hlen ⊢
    simp only [BinaryTreeShape.leafLabels_leaf, List.cons.injEq, and_true] at hlen
    rw [hlen]

@[simp]
theorem val_default_zero : (default : PhylogeneticTree 0).val = .leaf 1 := rfl

/-- For `n = 1` (`2` leaves), there is a unique phylogenetic tree `.branch (.leaf 1) (.leaf 2)`. -/
instance instUniqueOne : Unique (PhylogeneticTree 1) where
  default := ⟨.branch (.leaf 1) (.leaf 2), by decide⟩
  uniq T := by
    ext
    have hcan : T.val.IsCanonical := T.isCanonical
    have hperm : T.val.leafLabels.Perm [1, 2] := T.leafLabels_perm
    have hbr : T.val.numBranches = 1 := T.numBranches_eq
    cases hval : T.val with
    | leaf a => rw [hval, BinaryTreeShape.numBranches_leaf] at hbr; omega
    | branch l r =>
      rw [hval, BinaryTreeShape.numBranches_branch] at hbr
      rcases (BinaryTreeShape.numBranches_eq_zero_iff l).mp (by omega) with ⟨a, rfl⟩
      rcases (BinaryTreeShape.numBranches_eq_zero_iff r).mp (by omega) with ⟨b, rfl⟩
      rw [hval] at hcan hperm
      simp only [BinaryTreeShape.isCanonical_branch_iff, BinaryTreeShape.minLabel_leaf,
        BinaryTreeShape.isCanonical_leaf, and_true] at hcan
      simp only [BinaryTreeShape.leafLabels_branch, BinaryTreeShape.leafLabels_leaf,
        List.singleton_append] at hperm
      have h1 : 1 ∈ [a, b] := hperm.symm.subset (by simp)
      have h2 : 2 ∈ [a, b] := hperm.symm.subset (by simp)
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
      obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 2 := by omega
      rfl

@[simp]
theorem val_default_one : (default : PhylogeneticTree 1).val = .branch (.leaf 1) (.leaf 2) := rfl

/-- On `3` leaves (`n = 2`), `PhylogeneticTree 2` is nontrivial, witnessed by two distinct tree
shapes. -/
instance instNontrivialTwo : Nontrivial (PhylogeneticTree 2) :=
  ⟨⟨⟨.branch (.leaf 1) (.branch (.leaf 2) (.leaf 3)), by decide⟩,
    ⟨.branch (.branch (.leaf 1) (.leaf 2)) (.leaf 3), by decide⟩,
    fun h ↦ by have hv := congrArg Subtype.val h; simp at hv⟩⟩

end PhylogeneticTree
