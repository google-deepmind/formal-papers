module

public import PaperLib.Combinatorics.PhylogeneticTree.Shape
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt

/-!
# Leaf Depth, Path Distance, and Path-Difference Metric on Phylogenetic Trees

This module defines the root-to-leaf depth $\delta_t(a)$ and the combinatorial path distance
$d_t(a, b)$ on polymorphic binary tree shapes `BinaryTreeShape α` and phylogenetic trees
`PhylogeneticTree n`, establishes their invariance under nonplanar child swaps
(`SameNonplanarTree`) and canonicalization (`canonicalize`), proves structural bounds and the
triangle inequality on duplicate-free trees, and defines the Euclidean path-difference distance
$d_\nu(T_1, T_2)$ on `PhylogeneticTree n`.

## Main declarations

- `BinaryTreeShape.leafDepth`, `BinaryTreeShape.leafDepth_leaf`, `BinaryTreeShape.leafDepth_branch`,
  `BinaryTreeShape.leafDepth_branch_of_mem_left`, `BinaryTreeShape.leafDepth_branch_of_notMem_left`,
  `BinaryTreeShape.leafDepth_branch_of_mem_right`, `BinaryTreeShape.leafDepth_le_numBranches`,
  `BinaryTreeShape.SameNonplanarTree.leafDepth_eq`,
  `BinaryTreeShape.leafDepth_symmBranch_of_mem_left`,
  `BinaryTreeShape.leafDepth_symmBranch_of_mem_right`, `BinaryTreeShape.leafDepth_canonicalize`:
  root-to-leaf depth on binary tree shapes and its invariance under nonplanar swaps.
- `BinaryTreeShape.leafDist`, `BinaryTreeShape.leafDist_leaf`, `BinaryTreeShape.leafDist_branch`,
  `BinaryTreeShape.leafDist_self`, `BinaryTreeShape.leafDist_branch_left_left`,
  `BinaryTreeShape.leafDist_branch_right_right`, `BinaryTreeShape.leafDist_branch_left_right`,
  `BinaryTreeShape.leafDist_branch_right_left`, `BinaryTreeShape.leafDist_comm`,
  `BinaryTreeShape.leafDist_le_leafDepth_add_leafDepth`,
  `BinaryTreeShape.leafDist_le_two_mul_numBranches`, `BinaryTreeShape.leafDist_triangle`,
  `BinaryTreeShape.SameNonplanarTree.leafDist_eq`, `BinaryTreeShape.leafDist_symmBranch_left_left`,
  `BinaryTreeShape.leafDist_symmBranch_right_right`,
  `BinaryTreeShape.leafDist_symmBranch_left_right`,
  `BinaryTreeShape.leafDist_symmBranch_right_left`, `BinaryTreeShape.leafDist_canonicalize`:
  combinatorial leaf-to-leaf path distance, metric properties, and nonplanar invariance.
- `PhylogeneticTree.leafDepth`, `PhylogeneticTree.leafDist`, `PhylogeneticTree.pathDiffSq`,
  `PhylogeneticTree.pathDiffDist`, `PhylogeneticTree.pathDiffSq_nonneg`,
  `PhylogeneticTree.pathDiffSq_self`, `PhylogeneticTree.pathDiffSq_comm`,
  `PhylogeneticTree.pathDiffSq_eq_zero_iff`, `PhylogeneticTree.pathDiffDist_nonneg`,
  `PhylogeneticTree.pathDiffDist_self`, `PhylogeneticTree.pathDiffDist_comm`,
  `PhylogeneticTree.pathDiffDist_sq`, `PhylogeneticTree.pathDiffDist_eq_zero_iff`,
  `PhylogeneticTree.pathDiffDist_triangle`, `PhylogeneticTree.pathDiffDist_zero`,
  `PhylogeneticTree.pathDiffDist_one`, `PhylogeneticTree.exists_pathDiffDist_two_eq_sqrt_two`:
  leaf depth, path distance, and the Euclidean path-difference distance on phylogenetic trees of
  order `n`.

## References

* Gabriel Cardona, Arnau Mir, Francesc Rossello, *The expected value under the Yule model of the
  squared path-difference distance*, arXiv:1203.2503 (2012) (source licensed under CC-PDDC).
-/

public section

namespace BinaryTreeShape

/-! ### 1. Root-to-Leaf Depth on Binary Tree Shapes -/

section LeafDepth

variable {α : Type*} [DecidableEq α]

/-- Depth (number of internal branches on the root-to-leaf path) of a leaf label `a` in a binary
tree shape `t`, defaulting to `0` at a single leaf. -/
@[expose] def leafDepth : BinaryTreeShape α → α → ℕ
  | .leaf _, _ => 0
  | .branch l r, a => if a ∈ l.leafLabels then l.leafDepth a + 1 else r.leafDepth a + 1

@[simp, grind =]
theorem leafDepth_leaf (b a : α) : (.leaf b : BinaryTreeShape α).leafDepth a = 0 :=
  rfl

/-- Equation lemma unfolding `BinaryTreeShape.leafDepth` on a branch node. -/
theorem leafDepth_branch (l r : BinaryTreeShape α) (a : α) :
    (.branch l r : BinaryTreeShape α).leafDepth a =
      if a ∈ l.leafLabels then l.leafDepth a + 1 else r.leafDepth a + 1 :=
  rfl

@[simp]
theorem leafDepth_branch_of_mem_left {l r : BinaryTreeShape α} {a : α} (ha : a ∈ l.leafLabels) :
    (.branch l r : BinaryTreeShape α).leafDepth a = l.leafDepth a + 1 := by
  simp [leafDepth_branch, ha]

@[simp]
theorem leafDepth_branch_of_notMem_left {l r : BinaryTreeShape α} {a : α} (ha : a ∉ l.leafLabels) :
    (.branch l r : BinaryTreeShape α).leafDepth a = r.leafDepth a + 1 := by
  simp [leafDepth_branch, ha]

/-- When a branch has duplicate-free leaf labels, the depth of any label in the right subtree is
one more than its depth in the right subtree. -/
theorem leafDepth_branch_of_mem_right {l r : BinaryTreeShape α} {a : α}
    (hd : (.branch l r : BinaryTreeShape α).leafLabels.Nodup) (ha : a ∈ r.leafLabels) :
    (.branch l r : BinaryTreeShape α).leafDepth a = r.leafDepth a + 1 := by
  rw [leafLabels_branch, List.nodup_append] at hd
  have hnot : a ∉ l.leafLabels := fun hl ↦ hd.2.2 a hl a ha rfl
  exact leafDepth_branch_of_notMem_left hnot

/-- The root-to-leaf depth never exceeds the total number of internal branches. -/
theorem leafDepth_le_numBranches (t : BinaryTreeShape α) (a : α) :
    t.leafDepth a ≤ t.numBranches := by
  induction t with
  | leaf _ => simp
  | branch l r ihl ihr =>
    rw [leafDepth_branch, numBranches_branch]
    split_ifs <;> omega

/-- Nonplanar-equivalent duplicate-free binary tree shapes assign the same depth to every leaf
label they contain. -/
theorem SameNonplanarTree.leafDepth_eq {t₁ t₂ : BinaryTreeShape α}
    (h : SameNonplanarTree t₁ t₂) (hd : t₁.leafLabels.Nodup) {a : α} (ha : a ∈ t₁.leafLabels) :
    t₁.leafDepth a = t₂.leafDepth a := by
  induction h with
  | leaf _ => rfl
  | @branch l₁ l₂ r₁ r₂ hl hr ihl ihr =>
    have hd₁ : (BinaryTreeShape.branch l₁ r₁).leafLabels.Nodup := hd
    have hd₂ : (BinaryTreeShape.branch l₂ r₂).leafLabels.Nodup :=
      (SameNonplanarTree.branch hl hr).nodup_leafLabels_iff.mp hd₁
    rw [leafLabels_branch, List.nodup_append] at hd
    rw [leafLabels_branch, List.mem_append] at ha
    rcases ha with hal | har
    · have hal₂ : a ∈ l₂.leafLabels := hl.leafLabels_perm.mem_iff.mp hal
      rw [leafDepth_branch_of_mem_left hal, leafDepth_branch_of_mem_left hal₂, ihl hd.1 hal]
    · have har₂ : a ∈ r₂.leafLabels := hr.leafLabels_perm.mem_iff.mp har
      rw [leafDepth_branch_of_mem_right hd₁ har, leafDepth_branch_of_mem_right hd₂ har₂,
        ihr hd.2.1 har]
  | @branch_swap l₁ l₂ r₁ r₂ h1 h2 ih1 ih2 =>
    have hd₁ : (BinaryTreeShape.branch l₁ r₁).leafLabels.Nodup := hd
    have hd₂ : (BinaryTreeShape.branch l₂ r₂).leafLabels.Nodup :=
      (SameNonplanarTree.branch_swap h1 h2).nodup_leafLabels_iff.mp hd₁
    rw [leafLabels_branch, List.nodup_append] at hd
    rw [leafLabels_branch, List.mem_append] at ha
    rcases ha with hal | har
    · have har₂ : a ∈ r₂.leafLabels := h1.leafLabels_perm.mem_iff.mp hal
      rw [leafDepth_branch_of_mem_left hal, leafDepth_branch_of_mem_right hd₂ har₂, ih1 hd.1 hal]
    · have hal₂ : a ∈ l₂.leafLabels := h2.leafLabels_perm.mem_iff.mp har
      rw [leafDepth_branch_of_mem_right hd₁ har, leafDepth_branch_of_mem_left hal₂, ih2 hd.2.1 har]

end LeafDepth

section LeafDepthLinear

variable {α : Type*} [LinearOrder α]

/-- Depth of a label in `symmBranch t₁ t₂` when it belongs to `t₁` and labels are distinct. -/
theorem leafDepth_symmBranch_of_mem_left {t₁ t₂ : BinaryTreeShape α} {a : α}
    (hd : (symmBranch t₁ t₂).leafLabels.Nodup) (ha : a ∈ t₁.leafLabels) :
    (symmBranch t₁ t₂).leafDepth a = t₁.leafDepth a + 1 := by
  have hs := sameNonplanarTree_symmBranch t₁ t₂
  have hdb : (.branch t₁ t₂ : BinaryTreeShape α).leafLabels.Nodup := hs.nodup_leafLabels_iff.mp hd
  rw [← hs.symm.leafDepth_eq hdb (List.mem_append_left t₂.leafLabels ha),
    leafDepth_branch_of_mem_left ha]

/-- Depth of a label in `symmBranch t₁ t₂` when it belongs to `t₂` and labels are distinct. -/
theorem leafDepth_symmBranch_of_mem_right {t₁ t₂ : BinaryTreeShape α} {a : α}
    (hd : (symmBranch t₁ t₂).leafLabels.Nodup) (ha : a ∈ t₂.leafLabels) :
    (symmBranch t₁ t₂).leafDepth a = t₂.leafDepth a + 1 := by
  have hs := sameNonplanarTree_symmBranch t₁ t₂
  have hdb : (.branch t₁ t₂ : BinaryTreeShape α).leafLabels.Nodup := hs.nodup_leafLabels_iff.mp hd
  rw [← hs.symm.leafDepth_eq hdb (List.mem_append_right t₁.leafLabels ha),
    leafDepth_branch_of_mem_right hdb ha]

/-- Canonicalization preserves the depth of every leaf label in a duplicate-free tree shape. -/
@[simp]
theorem leafDepth_canonicalize {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) {a : α}
    (ha : a ∈ t.leafLabels) :
    t.canonicalize.leafDepth a = t.leafDepth a :=
  ((sameNonplanarTree_canonicalize t).leafDepth_eq hd ha).symm

end LeafDepthLinear

/-! ### 2. Combinatorial Leaf-to-Leaf Path Distance -/

section LeafDist

variable {α : Type*} [DecidableEq α]

/-- Combinatorial path distance (number of edges on the unique simple path) between two leaf
labels `a` and `b` in a binary tree shape `t`. -/
@[expose] def leafDist : BinaryTreeShape α → α → α → ℕ
  | .leaf _, _, _ => 0
  | .branch l r, a, b =>
    if a ∈ l.leafLabels ∧ b ∈ l.leafLabels then l.leafDist a b
    else if a ∈ r.leafLabels ∧ b ∈ r.leafLabels then r.leafDist a b
    else if a ∈ l.leafLabels then l.leafDepth a + r.leafDepth b + 2
    else r.leafDepth a + l.leafDepth b + 2

@[simp, grind =]
theorem leafDist_leaf (c a b : α) : (.leaf c : BinaryTreeShape α).leafDist a b = 0 :=
  rfl

/-- Equation lemma unfolding `BinaryTreeShape.leafDist` on a branch node. -/
theorem leafDist_branch (l r : BinaryTreeShape α) (a b : α) :
    (.branch l r : BinaryTreeShape α).leafDist a b =
      if a ∈ l.leafLabels ∧ b ∈ l.leafLabels then l.leafDist a b
      else if a ∈ r.leafLabels ∧ b ∈ r.leafLabels then r.leafDist a b
      else if a ∈ l.leafLabels then l.leafDepth a + r.leafDepth b + 2
      else r.leafDepth a + l.leafDepth b + 2 :=
  rfl

/-- The path distance from any leaf label in `t` to itself is `0`. -/
@[simp]
theorem leafDist_self {t : BinaryTreeShape α} {a : α} (ha : a ∈ t.leafLabels) :
    t.leafDist a a = 0 := by
  induction t with
  | leaf _ => rfl
  | branch l r ihl ihr =>
    rw [leafLabels_branch, List.mem_append] at ha
    rw [leafDist_branch]
    rcases ha with hl | hr
    · simp [hl, ihl hl]
    · by_cases hl : a ∈ l.leafLabels
      · simp [hl, ihl hl]
      · simp [hl, hr, ihr hr]

@[simp]
theorem leafDist_branch_left_left {l r : BinaryTreeShape α} {a b : α}
    (ha : a ∈ l.leafLabels) (hb : b ∈ l.leafLabels) :
    (.branch l r : BinaryTreeShape α).leafDist a b = l.leafDist a b := by
  simp [leafDist_branch, ha, hb]

/-- Path distance between two labels in the right subtree of a duplicate-free branch. -/
theorem leafDist_branch_right_right {l r : BinaryTreeShape α} {a b : α}
    (hd : (.branch l r : BinaryTreeShape α).leafLabels.Nodup)
    (ha : a ∈ r.leafLabels) (hb : b ∈ r.leafLabels) :
    (.branch l r : BinaryTreeShape α).leafDist a b = r.leafDist a b := by
  rw [leafLabels_branch, List.nodup_append] at hd
  have hna : a ∉ l.leafLabels := fun hl ↦ hd.2.2 a hl a ha rfl
  simp [leafDist_branch, hna, ha, hb]

/-- Path distance from a left-subtree label to a right-subtree label in a duplicate-free branch. -/
theorem leafDist_branch_left_right {l r : BinaryTreeShape α} {a b : α}
    (hd : (.branch l r : BinaryTreeShape α).leafLabels.Nodup)
    (ha : a ∈ l.leafLabels) (hb : b ∈ r.leafLabels) :
    (.branch l r : BinaryTreeShape α).leafDist a b = l.leafDepth a + r.leafDepth b + 2 := by
  rw [leafLabels_branch, List.nodup_append] at hd
  have hnb : b ∉ l.leafLabels := fun hl ↦ hd.2.2 b hl b hb rfl
  have hna : a ∉ r.leafLabels := fun hr ↦ hd.2.2 a ha a hr rfl
  simp [leafDist_branch, ha, hb, hnb, hna]

/-- Path distance from a right-subtree label to a left-subtree label in a duplicate-free branch. -/
theorem leafDist_branch_right_left {l r : BinaryTreeShape α} {a b : α}
    (hd : (.branch l r : BinaryTreeShape α).leafLabels.Nodup)
    (ha : a ∈ r.leafLabels) (hb : b ∈ l.leafLabels) :
    (.branch l r : BinaryTreeShape α).leafDist a b = r.leafDepth a + l.leafDepth b + 2 := by
  rw [leafLabels_branch, List.nodup_append] at hd
  have hna : a ∉ l.leafLabels := fun hl ↦ hd.2.2 a hl a ha rfl
  have hnb : b ∉ r.leafLabels := fun hr ↦ hd.2.2 b hb b hr rfl
  simp [leafDist_branch, ha, hb, hna, hnb]

omit [DecidableEq α] in
private theorem nodup_branch_pair_induction {P : BinaryTreeShape α → α → α → Prop}
    (hleaf : ∀ c a b, P (.leaf c) a b)
    (hll : ∀ l r a b, (.branch l r : BinaryTreeShape α).leafLabels.Nodup →
      a ∈ l.leafLabels → b ∈ l.leafLabels → P l a b → P (.branch l r) a b)
    (hlr : ∀ l r a b, (.branch l r : BinaryTreeShape α).leafLabels.Nodup →
      a ∈ l.leafLabels → b ∈ r.leafLabels → P (.branch l r) a b)
    (hrl : ∀ l r a b, (.branch l r : BinaryTreeShape α).leafLabels.Nodup →
      a ∈ r.leafLabels → b ∈ l.leafLabels → P (.branch l r) a b)
    (hrr : ∀ l r a b, (.branch l r : BinaryTreeShape α).leafLabels.Nodup →
      a ∈ r.leafLabels → b ∈ r.leafLabels → P r a b → P (.branch l r) a b)
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    {a b : α} (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels) : P t a b := by
  induction t with
  | leaf c => exact hleaf c a b
  | branch l r ihl ihr =>
    have hd' := hd
    rw [leafLabels_branch, List.nodup_append] at hd'
    rw [leafLabels_branch, List.mem_append] at ha hb
    rcases ha with hal | har <;> rcases hb with hbl | hbr
    · exact hll l r a b hd hal hbl (ihl hd'.1 hal hbl)
    · exact hlr l r a b hd hal hbr
    · exact hrl l r a b hd har hbl
    · exact hrr l r a b hd har hbr (ihr hd'.2.1 har hbr)

/-- Path distance between two leaves of a duplicate-free binary tree shape is symmetric. -/
theorem leafDist_comm {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    {a b : α} (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels) :
    t.leafDist a b = t.leafDist b a :=
  nodup_branch_pair_induction (P := fun s x y ↦ s.leafDist x y = s.leafDist y x)
    (fun _ _ _ ↦ rfl)
    (fun _ _ _ _ _ hal hbl ih ↦ by
      rw [leafDist_branch_left_left hal hbl, leafDist_branch_left_left hbl hal, ih])
    (fun _ _ _ _ hd' hal hbr ↦ by
      rw [leafDist_branch_left_right hd' hal hbr, leafDist_branch_right_left hd' hbr hal]; omega)
    (fun _ _ _ _ hd' har hbl ↦ by
      rw [leafDist_branch_right_left hd' har hbl, leafDist_branch_left_right hd' hbl har]; omega)
    (fun _ _ _ _ hd' har hbr ih ↦ by
      rw [leafDist_branch_right_right hd' har hbr, leafDist_branch_right_right hd' hbr har, ih])
    hd ha hb

/-- Path distance between two leaves is bounded above by the sum of their root-to-leaf depths. -/
theorem leafDist_le_leafDepth_add_leafDepth {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    {a b : α} (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels) :
    t.leafDist a b ≤ t.leafDepth a + t.leafDepth b :=
  nodup_branch_pair_induction (P := fun s x y ↦ s.leafDist x y ≤ s.leafDepth x + s.leafDepth y)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ _ hal hbl ih ↦ by
      rw [leafDist_branch_left_left hal hbl, leafDepth_branch_of_mem_left hal,
        leafDepth_branch_of_mem_left hbl]; omega)
    (fun _ _ _ _ hd' hal hbr ↦ by
      rw [leafDist_branch_left_right hd' hal hbr, leafDepth_branch_of_mem_left hal,
        leafDepth_branch_of_mem_right hd' hbr]; omega)
    (fun _ _ _ _ hd' har hbl ↦ by
      rw [leafDist_branch_right_left hd' har hbl, leafDepth_branch_of_mem_right hd' har,
        leafDepth_branch_of_mem_left hbl]; omega)
    (fun _ _ _ _ hd' har hbr ih ↦ by
      rw [leafDist_branch_right_right hd' har hbr, leafDepth_branch_of_mem_right hd' har,
        leafDepth_branch_of_mem_right hd' hbr]; omega)
    hd ha hb

/-- Path distance between two leaves is at most twice the number of internal branches. -/
theorem leafDist_le_two_mul_numBranches {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    {a b : α} (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels) :
    t.leafDist a b ≤ 2 * t.numBranches := by
  have h1 := leafDist_le_leafDepth_add_leafDepth hd ha hb
  have h2 := leafDepth_le_numBranches t a
  have h3 := leafDepth_le_numBranches t b
  omega

private theorem leafDepth_le_leafDist_add_leafDepth {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) {a b : α} (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels) :
    t.leafDepth a ≤ t.leafDist a b + t.leafDepth b :=
  nodup_branch_pair_induction (P := fun s x y ↦ s.leafDepth x ≤ s.leafDist x y + s.leafDepth y)
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ _ _ hal hbl ih ↦ by
      rw [leafDist_branch_left_left hal hbl, leafDepth_branch_of_mem_left hal,
        leafDepth_branch_of_mem_left hbl]; omega)
    (fun _ _ _ _ hd' hal hbr ↦ by
      rw [leafDist_branch_left_right hd' hal hbr, leafDepth_branch_of_mem_left hal,
        leafDepth_branch_of_mem_right hd' hbr]; omega)
    (fun _ _ _ _ hd' har hbl ↦ by
      rw [leafDist_branch_right_left hd' har hbl, leafDepth_branch_of_mem_right hd' har,
        leafDepth_branch_of_mem_left hbl]; omega)
    (fun _ _ _ _ hd' har hbr ih ↦ by
      rw [leafDist_branch_right_right hd' har hbr, leafDepth_branch_of_mem_right hd' har,
        leafDepth_branch_of_mem_right hd' hbr]; omega)
    hd ha hb

/-- Path distance on a duplicate-free binary tree shape satisfies the triangle inequality. -/
theorem leafDist_triangle {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    {a b c : α} (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels) (hc : c ∈ t.leafLabels) :
    t.leafDist a c ≤ t.leafDist a b + t.leafDist b c := by
  induction t with
  | leaf _ => simp
  | branch l r ihl ihr =>
    have hd' := hd
    rw [leafLabels_branch, List.nodup_append] at hd'
    rw [leafLabels_branch, List.mem_append] at ha hb hc
    rcases ha with hal | har <;> rcases hb with hbl | hbr <;> rcases hc with hcl | hcr
    · rw [leafDist_branch_left_left hal hcl, leafDist_branch_left_left hal hbl,
        leafDist_branch_left_left hbl hcl]
      exact ihl hd'.1 hal hbl hcl
    · rw [leafDist_branch_left_right hd hal hcr, leafDist_branch_left_left hal hbl,
        leafDist_branch_left_right hd hbl hcr]
      have := leafDepth_le_leafDist_add_leafDepth hd'.1 hal hbl
      omega
    · rw [leafDist_branch_left_left hal hcl, leafDist_branch_left_right hd hal hbr,
        leafDist_branch_right_left hd hbr hcl]
      have := leafDist_le_leafDepth_add_leafDepth hd'.1 hal hcl
      omega
    · rw [leafDist_branch_left_right hd hal hcr, leafDist_branch_left_right hd hal hbr,
        leafDist_branch_right_right hd hbr hcr]
      have := leafDepth_le_leafDist_add_leafDepth hd'.2.1 hcr hbr
      rw [leafDist_comm hd'.2.1 hcr hbr] at this
      omega
    · rw [leafDist_branch_right_left hd har hcl, leafDist_branch_right_left hd har hbl,
        leafDist_branch_left_left hbl hcl]
      have := leafDepth_le_leafDist_add_leafDepth hd'.1 hcl hbl
      rw [leafDist_comm hd'.1 hcl hbl] at this
      omega
    · rw [leafDist_branch_right_right hd har hcr, leafDist_branch_right_left hd har hbl,
        leafDist_branch_left_right hd hbl hcr]
      have := leafDist_le_leafDepth_add_leafDepth hd'.2.1 har hcr
      omega
    · rw [leafDist_branch_right_left hd har hcl, leafDist_branch_right_right hd har hbr,
        leafDist_branch_right_left hd hbr hcl]
      have := leafDepth_le_leafDist_add_leafDepth hd'.2.1 har hbr
      omega
    · rw [leafDist_branch_right_right hd har hcr, leafDist_branch_right_right hd har hbr,
        leafDist_branch_right_right hd hbr hcr]
      exact ihr hd'.2.1 har hbr hcr

/-- Nonplanar-equivalent duplicate-free binary tree shapes induce the same leaf-to-leaf path
distance on all pairs of leaf labels. -/
theorem SameNonplanarTree.leafDist_eq {t₁ t₂ : BinaryTreeShape α}
    (h : SameNonplanarTree t₁ t₂) (hd : t₁.leafLabels.Nodup)
    {a b : α} (ha : a ∈ t₁.leafLabels) (hb : b ∈ t₁.leafLabels) :
    t₁.leafDist a b = t₂.leafDist a b := by
  induction h with
  | leaf _ => rfl
  | branch hl hr ihl ihr =>
    have hd₁ := hd
    have hd₂ : (BinaryTreeShape.branch _ _).leafLabels.Nodup :=
      (SameNonplanarTree.branch hl hr).nodup_leafLabels_iff.mp hd₁
    rw [leafLabels_branch, List.nodup_append] at hd
    rw [leafLabels_branch, List.mem_append] at ha hb
    rcases ha with hal | har <;> rcases hb with hbl | hbr
    · have hal₂ := hl.leafLabels_perm.mem_iff.mp hal
      have hbl₂ := hl.leafLabels_perm.mem_iff.mp hbl
      rw [leafDist_branch_left_left hal hbl, leafDist_branch_left_left hal₂ hbl₂,
        ihl hd.1 hal hbl]
    · have hal₂ := hl.leafLabels_perm.mem_iff.mp hal
      have hbr₂ := hr.leafLabels_perm.mem_iff.mp hbr
      rw [leafDist_branch_left_right hd₁ hal hbr, leafDist_branch_left_right hd₂ hal₂ hbr₂,
        hl.leafDepth_eq hd.1 hal, hr.leafDepth_eq hd.2.1 hbr]
    · have har₂ := hr.leafLabels_perm.mem_iff.mp har
      have hbl₂ := hl.leafLabels_perm.mem_iff.mp hbl
      rw [leafDist_branch_right_left hd₁ har hbl, leafDist_branch_right_left hd₂ har₂ hbl₂,
        hr.leafDepth_eq hd.2.1 har, hl.leafDepth_eq hd.1 hbl]
    · have har₂ := hr.leafLabels_perm.mem_iff.mp har
      have hbr₂ := hr.leafLabels_perm.mem_iff.mp hbr
      rw [leafDist_branch_right_right hd₁ har hbr, leafDist_branch_right_right hd₂ har₂ hbr₂,
        ihr hd.2.1 har hbr]
  | @branch_swap l₁ l₂ r₁ r₂ h1 h2 ih1 ih2 =>
    have hd₁ := hd
    have hd₂ : (BinaryTreeShape.branch l₂ r₂).leafLabels.Nodup :=
      (SameNonplanarTree.branch_swap h1 h2).nodup_leafLabels_iff.mp hd₁
    rw [leafLabels_branch, List.nodup_append] at hd
    rw [leafLabels_branch, List.mem_append] at ha hb
    rcases ha with hal | har <;> rcases hb with hbl | hbr
    · have har₂ := h1.leafLabels_perm.mem_iff.mp hal
      have hbr₂ := h1.leafLabels_perm.mem_iff.mp hbl
      rw [leafDist_branch_left_left hal hbl, leafDist_branch_right_right hd₂ har₂ hbr₂,
        ih1 hd.1 hal hbl]
    · have har₂ := h1.leafLabels_perm.mem_iff.mp hal
      have hbl₂ := h2.leafLabels_perm.mem_iff.mp hbr
      rw [leafDist_branch_left_right hd₁ hal hbr, leafDist_branch_right_left hd₂ har₂ hbl₂,
        h1.leafDepth_eq hd.1 hal, h2.leafDepth_eq hd.2.1 hbr]
    · have hal₂ := h2.leafLabels_perm.mem_iff.mp har
      have hbr₂ := h1.leafLabels_perm.mem_iff.mp hbl
      rw [leafDist_branch_right_left hd₁ har hbl, leafDist_branch_left_right hd₂ hal₂ hbr₂,
        h2.leafDepth_eq hd.2.1 har, h1.leafDepth_eq hd.1 hbl]
    · have hal₂ := h2.leafLabels_perm.mem_iff.mp har
      have hbl₂ := h2.leafLabels_perm.mem_iff.mp hbr
      rw [leafDist_branch_right_right hd₁ har hbr, leafDist_branch_left_left hal₂ hbl₂,
        ih2 hd.2.1 har hbr]

end LeafDist

section LeafDistLinear

variable {α : Type*} [LinearOrder α]

/-- Path distance in `symmBranch t₁ t₂` between two labels in `t₁`. -/
theorem leafDist_symmBranch_left_left {t₁ t₂ : BinaryTreeShape α} {a b : α}
    (hd : (symmBranch t₁ t₂).leafLabels.Nodup) (ha : a ∈ t₁.leafLabels) (hb : b ∈ t₁.leafLabels) :
    (symmBranch t₁ t₂).leafDist a b = t₁.leafDist a b := by
  have hs := sameNonplanarTree_symmBranch t₁ t₂
  have hdb : (.branch t₁ t₂ : BinaryTreeShape α).leafLabels.Nodup := hs.nodup_leafLabels_iff.mp hd
  rw [← hs.symm.leafDist_eq hdb (List.mem_append_left t₂.leafLabels ha)
      (List.mem_append_left t₂.leafLabels hb),
    leafDist_branch_left_left ha hb]

/-- Path distance in `symmBranch t₁ t₂` between two labels in `t₂`. -/
theorem leafDist_symmBranch_right_right {t₁ t₂ : BinaryTreeShape α} {a b : α}
    (hd : (symmBranch t₁ t₂).leafLabels.Nodup) (ha : a ∈ t₂.leafLabels) (hb : b ∈ t₂.leafLabels) :
    (symmBranch t₁ t₂).leafDist a b = t₂.leafDist a b := by
  have hs := sameNonplanarTree_symmBranch t₁ t₂
  have hdb : (.branch t₁ t₂ : BinaryTreeShape α).leafLabels.Nodup := hs.nodup_leafLabels_iff.mp hd
  rw [← hs.symm.leafDist_eq hdb (List.mem_append_right t₁.leafLabels ha)
      (List.mem_append_right t₁.leafLabels hb),
    leafDist_branch_right_right hdb ha hb]

/-- Path distance in `symmBranch t₁ t₂` from a label in `t₁` to a label in `t₂`. -/
theorem leafDist_symmBranch_left_right {t₁ t₂ : BinaryTreeShape α} {a b : α}
    (hd : (symmBranch t₁ t₂).leafLabels.Nodup) (ha : a ∈ t₁.leafLabels) (hb : b ∈ t₂.leafLabels) :
    (symmBranch t₁ t₂).leafDist a b = t₁.leafDepth a + t₂.leafDepth b + 2 := by
  have hs := sameNonplanarTree_symmBranch t₁ t₂
  have hdb : (.branch t₁ t₂ : BinaryTreeShape α).leafLabels.Nodup := hs.nodup_leafLabels_iff.mp hd
  rw [← hs.symm.leafDist_eq hdb (List.mem_append_left t₂.leafLabels ha)
      (List.mem_append_right t₁.leafLabels hb),
    leafDist_branch_left_right hdb ha hb]

/-- Path distance in `symmBranch t₁ t₂` from a label in `t₂` to a label in `t₁`. -/
theorem leafDist_symmBranch_right_left {t₁ t₂ : BinaryTreeShape α} {a b : α}
    (hd : (symmBranch t₁ t₂).leafLabels.Nodup) (ha : a ∈ t₂.leafLabels) (hb : b ∈ t₁.leafLabels) :
    (symmBranch t₁ t₂).leafDist a b = t₂.leafDepth a + t₁.leafDepth b + 2 := by
  have hs := sameNonplanarTree_symmBranch t₁ t₂
  have hdb : (.branch t₁ t₂ : BinaryTreeShape α).leafLabels.Nodup := hs.nodup_leafLabels_iff.mp hd
  rw [← hs.symm.leafDist_eq hdb (List.mem_append_right t₁.leafLabels ha)
      (List.mem_append_left t₂.leafLabels hb),
    leafDist_branch_right_left hdb ha hb]

/-- Canonicalization preserves leaf-to-leaf path distance on duplicate-free binary tree shapes. -/
@[simp]
theorem leafDist_canonicalize {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    {a b : α} (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels) :
    t.canonicalize.leafDist a b = t.leafDist a b :=
  ((sameNonplanarTree_canonicalize t).leafDist_eq hd ha hb).symm

end LeafDistLinear

end BinaryTreeShape

/-! ### 3. Path Distance and Path-Difference Metric on Phylogenetic Trees -/

namespace PhylogeneticTree

/-- Root-to-leaf depth of leaf `i` in a phylogenetic tree `T`. -/
@[expose] def leafDepth {n : ℕ} (T : PhylogeneticTree n) (i : ℕ) : ℕ :=
  T.val.leafDepth i

/-- Definitional unfolding of `PhylogeneticTree.leafDepth`. -/
theorem leafDepth_def {n : ℕ} (T : PhylogeneticTree n) (i : ℕ) :
    T.leafDepth i = T.val.leafDepth i :=
  rfl

@[simp]
theorem leafDepth_mk {n : ℕ} (t : BinaryTreeShape ℕ) (ht : IsPhylogeneticTree n t) (i : ℕ) :
    (mk t ht).leafDepth i = t.leafDepth i :=
  rfl

/-- Leaf depth in a phylogenetic tree of order `n` is at most `n`. -/
theorem leafDepth_le {n : ℕ} (T : PhylogeneticTree n) (i : ℕ) : T.leafDepth i ≤ n :=
  (T.val.leafDepth_le_numBranches i).trans_eq T.numBranches_eq

/-- Combinatorial path distance between leaves `i` and `j` in a phylogenetic tree `T`. -/
@[expose] def leafDist {n : ℕ} (T : PhylogeneticTree n) (i j : ℕ) : ℕ :=
  T.val.leafDist i j

/-- Definitional unfolding of `PhylogeneticTree.leafDist`. -/
theorem leafDist_def {n : ℕ} (T : PhylogeneticTree n) (i j : ℕ) :
    T.leafDist i j = T.val.leafDist i j :=
  rfl

@[simp]
theorem leafDist_mk {n : ℕ} (t : BinaryTreeShape ℕ) (ht : IsPhylogeneticTree n t) (i j : ℕ) :
    (mk t ht).leafDist i j = t.leafDist i j :=
  rfl

/-- The path distance from any leaf `1 ≤ i ≤ n + 1` of a phylogenetic tree to itself is `0`. -/
@[simp]
theorem leafDist_self {n : ℕ} (T : PhylogeneticTree n) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) :
    T.leafDist i i = 0 :=
  T.val.leafDist_self (T.mem_leafLabels_iff.mpr ⟨hi1, hi2⟩)

/-- Path distance between two leaves `1 ≤ i, j ≤ n + 1` of a phylogenetic tree is symmetric. -/
theorem leafDist_comm {n : ℕ} (T : PhylogeneticTree n) {i j : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) :
    T.leafDist i j = T.leafDist j i :=
  T.val.leafDist_comm T.nodup_leafLabels
    (T.mem_leafLabels_iff.mpr ⟨hi1, hi2⟩) (T.mem_leafLabels_iff.mpr ⟨hj1, hj2⟩)

/-- Path distance between two leaves of a phylogenetic tree is at most the sum of their depths. -/
theorem leafDist_le_leafDepth_add_leafDepth {n : ℕ} (T : PhylogeneticTree n) {i j : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) :
    T.leafDist i j ≤ T.leafDepth i + T.leafDepth j :=
  T.val.leafDist_le_leafDepth_add_leafDepth T.nodup_leafLabels
    (T.mem_leafLabels_iff.mpr ⟨hi1, hi2⟩) (T.mem_leafLabels_iff.mpr ⟨hj1, hj2⟩)

/-- Path distance on a phylogenetic tree satisfies the triangle inequality. -/
theorem leafDist_triangle {n : ℕ} (T : PhylogeneticTree n) {i j k : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ n + 1) (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1)
    (hk1 : 1 ≤ k) (hk2 : k ≤ n + 1) :
    T.leafDist i k ≤ T.leafDist i j + T.leafDist j k :=
  T.val.leafDist_triangle T.nodup_leafLabels
    (T.mem_leafLabels_iff.mpr ⟨hi1, hi2⟩) (T.mem_leafLabels_iff.mpr ⟨hj1, hj2⟩)
    (T.mem_leafLabels_iff.mpr ⟨hk1, hk2⟩)

/-- Squared path-difference distance $d_\nu(T_1, T_2)^2 = \sum_{1 \le i < j \le n + 1}
(d_{T_1}(i, j) - d_{T_2}(i, j))^2$ between two phylogenetic trees of order `n`. -/
@[expose] def pathDiffSq {n : ℕ} (T₁ T₂ : PhylogeneticTree n) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
    ((T₁.leafDist i j : ℝ) - (T₂.leafDist i j : ℝ)) ^ 2

/-- Definitional unfolding of `PhylogeneticTree.pathDiffSq`. -/
theorem pathDiffSq_def {n : ℕ} (T₁ T₂ : PhylogeneticTree n) :
    T₁.pathDiffSq T₂ =
      ∑ i ∈ Finset.Icc 1 (n + 1), ∑ j ∈ (Finset.Icc 1 (n + 1)).filter (i < ·),
        ((T₁.leafDist i j : ℝ) - (T₂.leafDist i j : ℝ)) ^ 2 :=
  rfl

/-- The squared path-difference distance is always nonnegative. -/
theorem pathDiffSq_nonneg {n : ℕ} (T₁ T₂ : PhylogeneticTree n) : 0 ≤ T₁.pathDiffSq T₂ := by
  rw [pathDiffSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared path-difference distance from a phylogenetic tree to itself is `0`. -/
@[simp]
theorem pathDiffSq_self {n : ℕ} (T : PhylogeneticTree n) : T.pathDiffSq T = 0 := by
  simp [pathDiffSq_def]

/-- The squared path-difference distance is symmetric. -/
theorem pathDiffSq_comm {n : ℕ} (T₁ T₂ : PhylogeneticTree n) :
    T₁.pathDiffSq T₂ = T₂.pathDiffSq T₁ := by
  rw [pathDiffSq_def, pathDiffSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← neg_sub, neg_sq]

/-- The squared path-difference distance vanishes if and only if all pairwise leaf distances
coincide for `1 ≤ i < j ≤ n + 1`. -/
theorem pathDiffSq_eq_zero_iff {n : ℕ} (T₁ T₂ : PhylogeneticTree n) :
    T₁.pathDiffSq T₂ = 0 ↔
      ∀ i ∈ Finset.Icc 1 (n + 1), ∀ j ∈ Finset.Icc 1 (n + 1), i < j →
        T₁.leafDist i j = T₂.leafDist i j := by
  rw [pathDiffSq_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), Finset.mem_filter,
    and_imp, sq_eq_zero_iff, sub_eq_zero, Nat.cast_inj]

/-- Path-difference distance $d_\nu(T_1, T_2) = \sqrt{\sum_{1 \le i < j \le n + 1}
(d_{T_1}(i, j) - d_{T_2}(i, j))^2}$ between two phylogenetic trees of order `n`. -/
@[expose] noncomputable def pathDiffDist {n : ℕ} (T₁ T₂ : PhylogeneticTree n) : ℝ :=
  Real.sqrt (T₁.pathDiffSq T₂)

/-- Definitional unfolding of `PhylogeneticTree.pathDiffDist`. -/
theorem pathDiffDist_def {n : ℕ} (T₁ T₂ : PhylogeneticTree n) :
    T₁.pathDiffDist T₂ = Real.sqrt (T₁.pathDiffSq T₂) :=
  rfl

/-- The path-difference distance is always nonnegative. -/
theorem pathDiffDist_nonneg {n : ℕ} (T₁ T₂ : PhylogeneticTree n) : 0 ≤ T₁.pathDiffDist T₂ :=
  Real.sqrt_nonneg _

/-- The path-difference distance from a phylogenetic tree to itself is `0`. -/
@[simp]
theorem pathDiffDist_self {n : ℕ} (T : PhylogeneticTree n) : T.pathDiffDist T = 0 := by
  simp [pathDiffDist_def]

/-- The path-difference distance is symmetric. -/
theorem pathDiffDist_comm {n : ℕ} (T₁ T₂ : PhylogeneticTree n) :
    T₁.pathDiffDist T₂ = T₂.pathDiffDist T₁ := by
  rw [pathDiffDist_def, pathDiffDist_def, pathDiffSq_comm]

/-- Squaring the path-difference distance recovers `pathDiffSq`. -/
@[simp]
theorem pathDiffDist_sq {n : ℕ} (T₁ T₂ : PhylogeneticTree n) :
    (T₁.pathDiffDist T₂) ^ 2 = T₁.pathDiffSq T₂ :=
  Real.sq_sqrt (pathDiffSq_nonneg T₁ T₂)

/-- The path-difference distance vanishes if and only if all pairwise leaf distances coincide for
`1 ≤ i < j ≤ n + 1`. -/
theorem pathDiffDist_eq_zero_iff {n : ℕ} (T₁ T₂ : PhylogeneticTree n) :
    T₁.pathDiffDist T₂ = 0 ↔
      ∀ i ∈ Finset.Icc 1 (n + 1), ∀ j ∈ Finset.Icc 1 (n + 1), i < j →
        T₁.leafDist i j = T₂.leafDist i j := by
  rw [pathDiffDist_def, Real.sqrt_eq_zero (pathDiffSq_nonneg T₁ T₂), pathDiffSq_eq_zero_iff]

private theorem real_sqrt_sum_sq_add_le {ι : Type*} (s : Finset ι) (u v : ι → ℝ) :
    Real.sqrt (∑ x ∈ s, (u x + v x) ^ 2) ≤
      Real.sqrt (∑ x ∈ s, u x ^ 2) + Real.sqrt (∑ x ∈ s, v x ^ 2) := by
  set su := ∑ x ∈ s, u x ^ 2
  set sv := ∑ x ∈ s, v x ^ 2
  set suv := ∑ x ∈ s, u x * v x
  have hsu : 0 ≤ su := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsv : 0 ≤ sv := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs : suv ^ 2 ≤ su * sv := Finset.sum_mul_sq_le_sq_mul_sq s u v
  have huv_le : suv ≤ Real.sqrt su * Real.sqrt sv := by
    rw [← Real.sqrt_mul hsu]
    exact Real.le_sqrt_of_sq_le hcs
  have hsum_eq : ∑ x ∈ s, (u x + v x) ^ 2 = su + 2 * suv + sv := by
    simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, su, sv, suv]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [hsum_eq]
  nlinarith [Real.sq_sqrt hsu, Real.sq_sqrt hsv]

/-- The path-difference distance satisfies the triangle inequality on `PhylogeneticTree n`. -/
theorem pathDiffDist_triangle {n : ℕ} (T₁ T₂ T₃ : PhylogeneticTree n) :
    T₁.pathDiffDist T₃ ≤ T₁.pathDiffDist T₂ + T₂.pathDiffDist T₃ := by
  let s := (Finset.Icc 1 (n + 1)).sigma (fun i ↦ (Finset.Icc 1 (n + 1)).filter (i < ·))
  let u : (Σ _ : ℕ, ℕ) → ℝ := fun p ↦ (T₁.leafDist p.1 p.2 : ℝ) - (T₂.leafDist p.1 p.2 : ℝ)
  let v : (Σ _ : ℕ, ℕ) → ℝ := fun p ↦ (T₂.leafDist p.1 p.2 : ℝ) - (T₃.leafDist p.1 p.2 : ℝ)
  have h12 : T₁.pathDiffSq T₂ = ∑ p ∈ s, u p ^ 2 := by
    rw [pathDiffSq_def, Finset.sum_sigma']
  have h23 : T₂.pathDiffSq T₃ = ∑ p ∈ s, v p ^ 2 := by
    rw [pathDiffSq_def, Finset.sum_sigma']
  have h13 : T₁.pathDiffSq T₃ = ∑ p ∈ s, (u p + v p) ^ 2 := by
    rw [pathDiffSq_def, Finset.sum_sigma']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [u, v, sub_add_sub_cancel]
  rw [pathDiffDist_def, pathDiffDist_def, pathDiffDist_def, h13, h12, h23]
  exact real_sqrt_sum_sq_add_le s u v

/-- On `1` leaf (`n = 0`), every pair of phylogenetic trees has path-difference distance `0`. -/
@[simp]
theorem pathDiffDist_zero (T₁ T₂ : PhylogeneticTree 0) : T₁.pathDiffDist T₂ = 0 := by
  rw [Subsingleton.elim T₁ T₂, pathDiffDist_self]

/-- On `2` leaves (`n = 1`), every pair of phylogenetic trees has path-difference distance `0`. -/
@[simp]
theorem pathDiffDist_one (T₁ T₂ : PhylogeneticTree 1) : T₁.pathDiffDist T₂ = 0 := by
  rw [Subsingleton.elim T₁ T₂, pathDiffDist_self]

/-- On `3` leaves (`n = 2`), the two distinct caterpillar trees have path-difference distance
$\sqrt{2}$. -/
theorem exists_pathDiffDist_two_eq_sqrt_two :
    ∃ T₁ T₂ : PhylogeneticTree 2, T₁.pathDiffDist T₂ = Real.sqrt 2 := by
  let T₁ : PhylogeneticTree 2 :=
    mk (.branch (.leaf 1) (.branch (.leaf 2) (.leaf 3))) (by decide)
  let T₂ : PhylogeneticTree 2 :=
    mk (.branch (.branch (.leaf 1) (.leaf 2)) (.leaf 3)) (by decide)
  refine ⟨T₁, T₂, ?_⟩
  rw [pathDiffDist_def]
  congr 1
  simp only [pathDiffSq_def, leafDist_mk, T₁, T₂]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc]
  simp [BinaryTreeShape.leafDist_branch, BinaryTreeShape.leafDepth_branch,
    Finset.filter_insert, Finset.filter_singleton]
  norm_num

end PhylogeneticTree
