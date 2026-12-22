module

public import PaperLib.Statistics.Clustering.KMeans

/-!
# Complete-Linkage Hierarchical Clustering, Dendrograms, and Cophenetic Ultrametrics

Inter-cluster complete-linkage and sum-linkage distances over finite sets, the Lance–Williams
maximum recurrence, binary hierarchical dendrogram trees (`ProbabilityTheory.LinkageTree`),
complete-linkage trees and cluster diameter bounds, threshold cuts bridging to
`ProbabilityTheory.IsClusterPartition`, hierarchical refinement across cut heights, cophenetic
distance with its ultrametric triangle inequality and exact cut-cluster equivalence, greedy
minimum-linkage pair existence, and concrete finite-point separation witnesses.

## Main declarations

- `ProbabilityTheory.completeLinkageDist`, `ProbabilityTheory.completeLinkageDist_le_iff`,
  `ProbabilityTheory.completeLinkageDist_symm`, `ProbabilityTheory.completeLinkageDist_nonneg`,
  `ProbabilityTheory.completeLinkageDist_union_left`,
  `ProbabilityTheory.completeLinkageDist_union_right`: complete-linkage inter-cluster distance and
  the Lance–Williams maximum recurrence.
- `ProbabilityTheory.sumLinkageDist`, `ProbabilityTheory.completeLinkageDist_le_sumLinkageDist`:
  sum-linkage comparison functional and pointwise domination by sum linkage for nonnegative
  dissimilarities.
- `ProbabilityTheory.LinkageTree`, `ProbabilityTheory.LinkageTree.leaves`,
  `ProbabilityTheory.LinkageTree.nodeHeight`, `ProbabilityTheory.LinkageTree.IsDendrogram`,
  `ProbabilityTheory.LinkageTree.HasCompleteLinkageHeights`,
  `ProbabilityTheory.LinkageTree.IsCompleteLinkageTree`,
  `ProbabilityTheory.LinkageTree.IsCompleteLinkageTree.diam_le_nodeHeight`: hierarchical
  dendrogram trees, complete-linkage merge heights, and the subtree diameter bound.
- `ProbabilityTheory.cutClusters`, `ProbabilityTheory.cutClusters_ne_nil`,
  `ProbabilityTheory.mem_cutClusters_nonempty`, `ProbabilityTheory.isClusterPartition_cutClusters`,
  `ProbabilityTheory.mem_cutClusters_diam_le`, `ProbabilityTheory.cutClusters_refinement`:
  threshold cuts forming valid `ProbabilityTheory.IsClusterPartition` decompositions with bounded
  cluster diameters and monotone hierarchical refinement.
- `ProbabilityTheory.copheneticDist`, `ProbabilityTheory.copheneticDist_self`,
  `ProbabilityTheory.copheneticDist_nonneg`, `ProbabilityTheory.copheneticDist_symm`,
  `ProbabilityTheory.copheneticDist_triangle_max`,
  `ProbabilityTheory.same_cutCluster_iff_copheneticDist_le`: cophenetic distance, ultrametric
  triangle inequality on dendrogram leaves, and exact cut-cluster equivalence.
- `ProbabilityTheory.exists_min_completeLinkageDist`,
  `ProbabilityTheory.exists_min_completeLinkageDist_indexed`,
  `ProbabilityTheory.exists_fin4_completeLinkageTree`,
  `ProbabilityTheory.exists_fin3_sumLinkageDist_strict_and_breaks_max`: greedy agglomerative
  pair existence and concrete separation witnesses.

## References

* Evans Kiptoo Korir, Zsolt Vizi, *Clusters of African countries based on the social contacts
  and associated socioeconomic indicators relevant to the spread of the epidemic*,
  arXiv:2303.17332 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

section InterClusterLinkage
variable {α : Type*}

/-- Complete-linkage inter-cluster distance $\max_{(x, y) \in A \times B} d(x, y)$ between finite
sets `A` and `B`, evaluating to `0` if either cluster is empty. -/
noncomputable def completeLinkageDist (d : α → α → ℝ) (A B : Finset α) : ℝ :=
  if h : (A ×ˢ B).Nonempty then (A ×ˢ B).sup' h (fun p ↦ d p.1 p.2) else 0

/-- Unfolding lemma for `ProbabilityTheory.completeLinkageDist`. -/
lemma completeLinkageDist_def (d : α → α → ℝ) (A B : Finset α) :
    completeLinkageDist d A B =
      if h : (A ×ˢ B).Nonempty then (A ×ˢ B).sup' h (fun p ↦ d p.1 p.2) else 0 := rfl

/-- Evaluation of `ProbabilityTheory.completeLinkageDist` on nonempty finite sets as `Finset.sup'`.
-/
lemma completeLinkageDist_eq_sup' (d : α → α → ℝ) {A B : Finset α}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    completeLinkageDist d A B = (A ×ˢ B).sup' (hA.product hB) (fun p ↦ d p.1 p.2) := by
  rw [completeLinkageDist_def, dite_eq_left (hA.product hB)]

/-- Complete-linkage distance vanishes when the left cluster is empty. -/
@[simp, grind =]
lemma completeLinkageDist_empty_left (d : α → α → ℝ) (B : Finset α) :
    completeLinkageDist d ∅ B = 0 := by
  rw [completeLinkageDist_def, dite_eq_right (by simp)]

/-- Complete-linkage distance vanishes when the right cluster is empty. -/
@[simp, grind =]
lemma completeLinkageDist_empty_right (d : α → α → ℝ) (A : Finset α) :
    completeLinkageDist d A ∅ = 0 := by
  rw [completeLinkageDist_def, dite_eq_right (by simp)]

/-- Complete-linkage distance between singletons `{x}` and `{y}` equals `d x y`. -/
@[simp, grind =]
lemma completeLinkageDist_singleton (d : α → α → ℝ) (x y : α) :
    completeLinkageDist d {x} {y} = d x y := by
  simp [completeLinkageDist_eq_sup' d (Finset.singleton_nonempty x) (Finset.singleton_nonempty y)]

/-- Every pairwise distance between `x ∈ A` and `y ∈ B` is bounded above by
`completeLinkageDist d A B`. -/
lemma le_completeLinkageDist (d : α → α → ℝ) {A B : Finset α} {x y : α}
    (hx : x ∈ A) (hy : y ∈ B) : d x y ≤ completeLinkageDist d A B := by
  rw [completeLinkageDist_eq_sup' d ⟨x, hx⟩ ⟨y, hy⟩]
  exact Finset.le_sup' (fun p : α × α ↦ d p.1 p.2) (Finset.mk_mem_product hx hy)

/-- For nonempty finite clusters `A` and `B`, `completeLinkageDist d A B ≤ h` holds if and only if
every cross-cluster pairwise distance is at most `h`. -/
theorem completeLinkageDist_le_iff (d : α → α → ℝ) {A B : Finset α}
    (hA : A.Nonempty) (hB : B.Nonempty) (h : ℝ) :
    completeLinkageDist d A B ≤ h ↔ ∀ x ∈ A, ∀ y ∈ B, d x y ≤ h := by
  rw [completeLinkageDist_eq_sup' d hA hB, Finset.sup'_le_iff]
  simp only [Finset.mem_product, Prod.forall, and_imp]
  exact ⟨fun hle x hx y hy ↦ hle x y hx hy, fun hle x y hx hy ↦ hle x hx y hy⟩

/-- Upper bound on `completeLinkageDist d A B` valid for all finite clusters (including empty ones
when `0 ≤ h`). -/
lemma completeLinkageDist_le (d : α → α → ℝ) (A B : Finset α) {h : ℝ} (hh : 0 ≤ h)
    (hle : ∀ x ∈ A, ∀ y ∈ B, d x y ≤ h) : completeLinkageDist d A B ≤ h := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · exact (completeLinkageDist_le_iff d hA hB h).mpr hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, completeLinkageDist_empty_right]; exact hh
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, completeLinkageDist_empty_left]; exact hh

/-- On nonempty finite clusters `A` and `B`, `completeLinkageDist d A B` is attained at some pair
`x ∈ A`, `y ∈ B`. -/
theorem exists_mem_eq_completeLinkageDist (d : α → α → ℝ) {A B : Finset α}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, completeLinkageDist d A B = d x y := by
  rw [completeLinkageDist_eq_sup' d hA hB]
  obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.exists_mem_eq_sup' (hA.product hB) (fun p : α × α ↦ d p.1 p.2)
  rw [Finset.mem_product] at hxy
  exact ⟨x, hxy.1, y, hxy.2, heq⟩

/-- Symmetry of `ProbabilityTheory.completeLinkageDist` for any symmetric dissimilarity `d`. -/
theorem completeLinkageDist_symm {d : α → α → ℝ} (hsym : ∀ x y, d x y = d y x) (A B : Finset α) :
    completeLinkageDist d A B = completeLinkageDist d B A := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · refine le_antisymm ?_ ?_
      · exact (completeLinkageDist_le_iff d hA hB _).mpr fun x hx y hy ↦ by
          rw [hsym x y]; exact le_completeLinkageDist d hy hx
      · exact (completeLinkageDist_le_iff d hB hA _).mpr fun y hy x hx ↦ by
          rw [hsym y x]; exact le_completeLinkageDist d hx hy
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, completeLinkageDist_empty_right,
        completeLinkageDist_empty_left]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, completeLinkageDist_empty_left,
      completeLinkageDist_empty_right]

/-- Nonnegativity of `ProbabilityTheory.completeLinkageDist` for any nonnegative dissimilarity `d`.
-/
lemma completeLinkageDist_nonneg {d : α → α → ℝ} (hnn : ∀ x y, 0 ≤ d x y) (A B : Finset α) :
    0 ≤ completeLinkageDist d A B := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · obtain ⟨x, hx⟩ := hA
      obtain ⟨y, hy⟩ := hB
      exact (hnn x y).trans (le_completeLinkageDist d hx hy)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, completeLinkageDist_empty_right]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, completeLinkageDist_empty_left]

/-- **Lance–Williams maximum recurrence (left union)**: for nonempty finite clusters `A, B, C`,
`completeLinkageDist d (A ∪ B) C = max (completeLinkageDist d A C) (completeLinkageDist d B C)`. -/
theorem completeLinkageDist_union_left [DecidableEq α] (d : α → α → ℝ) {A B C : Finset α}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    completeLinkageDist d (A ∪ B) C =
      max (completeLinkageDist d A C) (completeLinkageDist d B C) := by
  rw [completeLinkageDist_eq_sup' d (hA.mono Finset.subset_union_left) hC,
    completeLinkageDist_eq_sup' d hA hC, completeLinkageDist_eq_sup' d hB hC]
  simp_rw [Finset.union_product]
  rw [Finset.sup'_union (hA.product hC) (hB.product hC)]

/-- **Lance–Williams maximum recurrence (right union)**: for nonempty finite clusters `A, B, C`,
`completeLinkageDist d A (B ∪ C) = max (completeLinkageDist d A B) (completeLinkageDist d A C)`. -/
theorem completeLinkageDist_union_right [DecidableEq α] (d : α → α → ℝ) {A B C : Finset α}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    completeLinkageDist d A (B ∪ C) =
      max (completeLinkageDist d A B) (completeLinkageDist d A C) := by
  rw [completeLinkageDist_eq_sup' d hA (hB.mono Finset.subset_union_left),
    completeLinkageDist_eq_sup' d hA hB, completeLinkageDist_eq_sup' d hA hC]
  simp_rw [Finset.product_union]
  rw [Finset.sup'_union (hA.product hB) (hA.product hC)]

/-- Sum-linkage inter-cluster functional $\sum_{x \in A} \sum_{y \in B} d(x, y)$ used for
comparison against complete linkage. -/
def sumLinkageDist (d : α → α → ℝ) (A B : Finset α) : ℝ :=
  ∑ x ∈ A, ∑ y ∈ B, d x y

/-- Unfolding lemma for `ProbabilityTheory.sumLinkageDist`. -/
lemma sumLinkageDist_def (d : α → α → ℝ) (A B : Finset α) :
    sumLinkageDist d A B = ∑ x ∈ A, ∑ y ∈ B, d x y := rfl

/-- Pointwise evaluation of `ProbabilityTheory.sumLinkageDist`. -/
@[simp, grind =]
lemma sumLinkageDist_apply (d : α → α → ℝ) (A B : Finset α) :
    sumLinkageDist d A B = ∑ x ∈ A, ∑ y ∈ B, d x y := rfl

/-- Sum-linkage vanishes when the left cluster is empty. -/
lemma sumLinkageDist_empty_left (d : α → α → ℝ) (B : Finset α) :
    sumLinkageDist d ∅ B = 0 := by simp

/-- Sum-linkage vanishes when the right cluster is empty. -/
lemma sumLinkageDist_empty_right (d : α → α → ℝ) (A : Finset α) :
    sumLinkageDist d A ∅ = 0 := by simp

/-- Sum-linkage between singletons `{x}` and `{y}` equals `d x y`. -/
lemma sumLinkageDist_singleton (d : α → α → ℝ) (x y : α) :
    sumLinkageDist d {x} {y} = d x y := by simp

/-- For any nonnegative dissimilarity `d`, `completeLinkageDist d A B ≤ sumLinkageDist d A B` for
all finite sets `A` and `B`. -/
theorem completeLinkageDist_le_sumLinkageDist {d : α → α → ℝ} (hnn : ∀ x y, 0 ≤ d x y)
    (A B : Finset α) : completeLinkageDist d A B ≤ sumLinkageDist d A B := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · rw [completeLinkageDist_le_iff d hA hB]
      intro x hx y hy
      rw [sumLinkageDist_apply]
      calc d x y ≤ ∑ y' ∈ B, d x y' :=
            Finset.single_le_sum (fun y' _ ↦ hnn x y') hy
        _ ≤ ∑ x' ∈ A, ∑ y' ∈ B, d x' y' :=
            Finset.single_le_sum (fun x' _ ↦ Finset.sum_nonneg fun y' _ ↦ hnn x' y') hx
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, completeLinkageDist_empty_right,
        sumLinkageDist_empty_right]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, completeLinkageDist_empty_left,
      sumLinkageDist_empty_left]

end InterClusterLinkage

section LinkageTreeDefs

/-- Binary hierarchical clustering tree with data elements at leaves and real merge heights at
internal nodes. -/
inductive LinkageTree (α : Type*) : Type _
  | leaf (x : α) : LinkageTree α
  | merge (height : ℝ) (left right : LinkageTree α) : LinkageTree α

namespace LinkageTree
variable {α : Type*}

/-- Finite set of leaf elements appearing in a `LinkageTree`. -/
def leaves [DecidableEq α] : LinkageTree α → Finset α
  | .leaf x => {x}
  | .merge _ l r => l.leaves ∪ r.leaves

/-- Unfolding lemma for `ProbabilityTheory.LinkageTree.leaves`. -/
lemma leaves_def [DecidableEq α] (t : LinkageTree α) :
    t.leaves = match t with | .leaf x => {x} | .merge _ l r => l.leaves ∪ r.leaves := by
  cases t <;> rfl

/-- The leaf set of `LinkageTree.leaf x` is the singleton `{x}`. -/
@[simp, grind =]
lemma leaves_leaf [DecidableEq α] (x : α) : (leaf x).leaves = {x} := rfl

/-- The leaf set of `LinkageTree.merge h l r` is `l.leaves ∪ r.leaves`. -/
@[simp, grind =]
lemma leaves_merge [DecidableEq α] (h : ℝ) (l r : LinkageTree α) :
    (merge h l r).leaves = l.leaves ∪ r.leaves := rfl

/-- Every `LinkageTree` has a nonempty set of leaves. -/
lemma leaves_nonempty [DecidableEq α] (t : LinkageTree α) : t.leaves.Nonempty := by
  induction t with
  | leaf x => exact Finset.singleton_nonempty x
  | merge _ l r ihl _ => exact ihl.mono Finset.subset_union_left

/-- Height label stored at the root of a `LinkageTree` (`0` on a leaf, `h` on `merge h l r`). -/
def nodeHeight : LinkageTree α → ℝ
  | .leaf _ => 0
  | .merge h _ _ => h

/-- Unfolding lemma for `ProbabilityTheory.LinkageTree.nodeHeight`. -/
lemma nodeHeight_def (t : LinkageTree α) :
    t.nodeHeight = match t with | .leaf _ => 0 | .merge h _ _ => h := by
  cases t <;> rfl

/-- Root height of a leaf is `0`. -/
@[simp, grind =]
lemma nodeHeight_leaf (x : α) : (leaf x).nodeHeight = 0 := rfl

/-- Root height of `merge h l r` is `h`. -/
@[simp, grind =]
lemma nodeHeight_merge (h : ℝ) (l r : LinkageTree α) : (merge h l r).nodeHeight = h := rfl

/-- Well-formedness predicate for a dendrogram: every merge joins disjoint leaf sets at a
nonnegative height dominating both child heights, recursively on all subtrees. -/
def IsDendrogram [DecidableEq α] : LinkageTree α → Prop
  | .leaf _ => True
  | .merge h l r =>
      Disjoint l.leaves r.leaves ∧ 0 ≤ h ∧ l.nodeHeight ≤ h ∧ r.nodeHeight ≤ h ∧
        l.IsDendrogram ∧ r.IsDendrogram

/-- Unfolding lemma for `ProbabilityTheory.LinkageTree.IsDendrogram`. -/
lemma isDendrogram_def [DecidableEq α] (t : LinkageTree α) :
    t.IsDendrogram =
      match t with
      | .leaf _ => True
      | .merge h l r =>
          Disjoint l.leaves r.leaves ∧ 0 ≤ h ∧ l.nodeHeight ≤ h ∧ r.nodeHeight ≤ h ∧
            l.IsDendrogram ∧ r.IsDendrogram := by
  cases t <;> rfl

/-- Every leaf tree is a valid dendrogram. -/
@[simp]
lemma isDendrogram_leaf [DecidableEq α] (x : α) : (leaf x).IsDendrogram := trivial

/-- Recursive characterization of `IsDendrogram` on a merge node. -/
@[simp, grind =]
lemma isDendrogram_merge_iff [DecidableEq α] (h : ℝ) (l r : LinkageTree α) :
    (merge h l r).IsDendrogram ↔
      Disjoint l.leaves r.leaves ∧ 0 ≤ h ∧ l.nodeHeight ≤ h ∧ r.nodeHeight ≤ h ∧
        l.IsDendrogram ∧ r.IsDendrogram := Iff.rfl

/-- Every dendrogram has nonnegative root height. -/
lemma IsDendrogram.nodeHeight_nonneg [DecidableEq α] {t : LinkageTree α}
    (ht : t.IsDendrogram) : 0 ≤ t.nodeHeight := by
  cases t with
  | leaf _ => exact le_rfl
  | merge h l r => exact (isDendrogram_merge_iff h l r).mp ht |>.2.1

/-- Recursive predicate asserting that every internal merge node height in `t` equals the
complete-linkage distance between its left and right leaf sets under `d`. -/
def HasCompleteLinkageHeights [DecidableEq α] (d : α → α → ℝ) : LinkageTree α → Prop
  | .leaf _ => True
  | .merge h l r =>
      h = completeLinkageDist d l.leaves r.leaves ∧
        l.HasCompleteLinkageHeights d ∧ r.HasCompleteLinkageHeights d

/-- Unfolding lemma for `ProbabilityTheory.LinkageTree.HasCompleteLinkageHeights`. -/
lemma hasCompleteLinkageHeights_def [DecidableEq α] (d : α → α → ℝ) (t : LinkageTree α) :
    t.HasCompleteLinkageHeights d =
      match t with
      | .leaf _ => True
      | .merge h l r =>
          h = completeLinkageDist d l.leaves r.leaves ∧
            l.HasCompleteLinkageHeights d ∧ r.HasCompleteLinkageHeights d := by
  cases t <;> rfl

/-- Every leaf satisfies `HasCompleteLinkageHeights`. -/
@[simp]
lemma hasCompleteLinkageHeights_leaf [DecidableEq α] (d : α → α → ℝ) (x : α) :
    (leaf x).HasCompleteLinkageHeights d := trivial

/-- Recursive characterization of `HasCompleteLinkageHeights` on a merge node. -/
@[simp, grind =]
lemma hasCompleteLinkageHeights_merge_iff [DecidableEq α] (d : α → α → ℝ) (h : ℝ)
    (l r : LinkageTree α) :
    (merge h l r).HasCompleteLinkageHeights d ↔
      h = completeLinkageDist d l.leaves r.leaves ∧
        l.HasCompleteLinkageHeights d ∧ r.HasCompleteLinkageHeights d := Iff.rfl

/-- Predicate asserting that `t` is a well-formed dendrogram whose every merge height equals the
complete-linkage distance between its child leaf clusters under `d`. -/
def IsCompleteLinkageTree [DecidableEq α] (d : α → α → ℝ) (t : LinkageTree α) : Prop :=
  t.IsDendrogram ∧ t.HasCompleteLinkageHeights d

/-- Unfolding lemma for `ProbabilityTheory.LinkageTree.IsCompleteLinkageTree`. -/
lemma isCompleteLinkageTree_def [DecidableEq α] (d : α → α → ℝ) (t : LinkageTree α) :
    t.IsCompleteLinkageTree d = (t.IsDendrogram ∧ t.HasCompleteLinkageHeights d) := rfl

/-- Characterization of `ProbabilityTheory.LinkageTree.IsCompleteLinkageTree`. -/
@[simp, grind =]
lemma isCompleteLinkageTree_iff [DecidableEq α] (d : α → α → ℝ) (t : LinkageTree α) :
    t.IsCompleteLinkageTree d ↔ t.IsDendrogram ∧ t.HasCompleteLinkageHeights d := Iff.rfl

/-- Every leaf tree is a valid complete-linkage tree. -/
theorem isCompleteLinkageTree_leaf [DecidableEq α] (d : α → α → ℝ) (x : α) :
    (leaf x).IsCompleteLinkageTree d := by simp

/-- Recursive characterization of `IsCompleteLinkageTree` on a merge node. -/
theorem isCompleteLinkageTree_merge_iff [DecidableEq α] (d : α → α → ℝ) (h : ℝ)
    (l r : LinkageTree α) :
    (merge h l r).IsCompleteLinkageTree d ↔
      Disjoint l.leaves r.leaves ∧ 0 ≤ h ∧ l.nodeHeight ≤ h ∧ r.nodeHeight ≤ h ∧
        h = completeLinkageDist d l.leaves r.leaves ∧
        l.IsCompleteLinkageTree d ∧ r.IsCompleteLinkageTree d := by
  simp only [isCompleteLinkageTree_iff, isDendrogram_merge_iff, hasCompleteLinkageHeights_merge_iff]
  tauto

/-- Extracting `IsDendrogram` from `IsCompleteLinkageTree`. -/
lemma IsCompleteLinkageTree.isDendrogram [DecidableEq α] {d : α → α → ℝ} {t : LinkageTree α}
    (ht : t.IsCompleteLinkageTree d) : t.IsDendrogram := ht.1

/-- Extracting `HasCompleteLinkageHeights` from `IsCompleteLinkageTree`. -/
lemma IsCompleteLinkageTree.hasCompleteLinkageHeights [DecidableEq α] {d : α → α → ℝ}
    {t : LinkageTree α} (ht : t.IsCompleteLinkageTree d) : t.HasCompleteLinkageHeights d := ht.2

/-- **Complete-linkage diameter bound**: in any complete-linkage tree `t` for a symmetric
dissimilarity `d` vanishing on the diagonal, every pair of leaves in `t.leaves` satisfies
`d x y ≤ t.nodeHeight`. -/
theorem IsCompleteLinkageTree.diam_le_nodeHeight [DecidableEq α] {d : α → α → ℝ}
    (hdiag : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x) {t : LinkageTree α}
    (ht : t.IsCompleteLinkageTree d) : ∀ x ∈ t.leaves, ∀ y ∈ t.leaves, d x y ≤ t.nodeHeight := by
  induction t with
  | leaf a =>
    intro x hx y hy
    rw [leaves_leaf, Finset.mem_singleton] at hx hy
    rw [hx, hy, hdiag a, nodeHeight_leaf]
  | merge h l r ihl ihr =>
    rw [isCompleteLinkageTree_merge_iff] at ht
    rcases ht with ⟨_, _, hlh, hrh, hh, hl, hr⟩
    intro x hx y hy
    rw [leaves_merge, Finset.mem_union] at hx hy
    rw [nodeHeight_merge]
    rcases hx with hxl | hxr <;> rcases hy with hyl | hyr
    · exact (ihl hl x hxl y hyl).trans hlh
    · rw [hh]; exact le_completeLinkageDist d hxl hyr
    · rw [hh, hsym x y]; exact le_completeLinkageDist d hyl hxr
    · exact (ihr hr x hxr y hyr).trans hrh

end LinkageTree
end LinkageTreeDefs

section ThresholdCuts
variable {α : Type*}

/-- List of clusters obtained by cutting a linkage tree `t` at threshold height `h`. -/
noncomputable def cutClusters [DecidableEq α] : LinkageTree α → ℝ → List (Finset α)
  | .leaf x, _ => [{x}]
  | .merge h₀ l r, h =>
      if h₀ ≤ h then [l.leaves ∪ r.leaves] else cutClusters l h ++ cutClusters r h

/-- Cutting a leaf tree at any threshold returns the singleton cluster list `[{x}]`. -/
@[simp, grind =]
lemma cutClusters_leaf [DecidableEq α] (x : α) (h : ℝ) :
    cutClusters (.leaf x) h = [{x}] := rfl

/-- Evaluation of `cutClusters` on a merge node. -/
lemma cutClusters_merge [DecidableEq α] (h₀ : ℝ) (l r : LinkageTree α) (h : ℝ) :
    cutClusters (.merge h₀ l r) h =
      if h₀ ≤ h then [l.leaves ∪ r.leaves] else cutClusters l h ++ cutClusters r h := rfl

/-- Unfolding lemma for `ProbabilityTheory.cutClusters`. -/
lemma cutClusters_def [DecidableEq α] (t : LinkageTree α) (h : ℝ) :
    cutClusters t h =
      if t.nodeHeight ≤ h then [t.leaves]
      else
        match t with
        | .leaf x => [{x}]
        | .merge _ l r => cutClusters l h ++ cutClusters r h := by
  cases t with
  | leaf x => by_cases h0 : (0 : ℝ) ≤ h <;> simp [cutClusters_leaf, h0]
  | merge h₀ l r => by_cases hle : h₀ ≤ h <;> simp [cutClusters_merge, hle]

/-- When `t.nodeHeight ≤ h`, cutting at `h` returns the single cluster `[t.leaves]`. -/
lemma cutClusters_of_le [DecidableEq α] {t : LinkageTree α} {h : ℝ} (hle : t.nodeHeight ≤ h) :
    cutClusters t h = [t.leaves] := by
  cases t with
  | leaf x => simp
  | merge h₀ l r =>
    simp only [LinkageTree.nodeHeight_merge] at hle
    rw [cutClusters_merge, ite_eq_left hle, LinkageTree.leaves_merge]

/-- When `h < h'`, cutting `merge h' l r` at `h` concatenates the cuts of `l` and `r`. -/
lemma cutClusters_merge_of_lt [DecidableEq α] {h' : ℝ} (l r : LinkageTree α) {h : ℝ}
    (hlt : h < h') : cutClusters (.merge h' l r) h = cutClusters l h ++ cutClusters r h := by
  rw [cutClusters_merge, ite_eq_right (not_le_of_gt hlt)]

/-- Every threshold cut list is nonempty. -/
theorem cutClusters_ne_nil [DecidableEq α] (t : LinkageTree α) (h : ℝ) : cutClusters t h ≠ [] := by
  induction t with
  | leaf x => simp
  | merge h' l r ihl _ =>
    rw [cutClusters_merge]
    split_ifs
    · simp
    · exact List.append_ne_nil_of_left_ne_nil ihl _

/-- Every threshold cut list has strictly positive length. -/
lemma cutClusters_length_pos [DecidableEq α] (t : LinkageTree α) (h : ℝ) :
    0 < (cutClusters t h).length :=
  List.length_pos_iff.mpr (cutClusters_ne_nil t h)

/-- Every cluster produced by `cutClusters t h` is nonempty. -/
theorem mem_cutClusters_nonempty [DecidableEq α] (t : LinkageTree α) (h : ℝ) {C : Finset α}
    (hC : C ∈ cutClusters t h) : C.Nonempty := by
  induction t with
  | leaf x =>
    rw [cutClusters_leaf, List.mem_singleton] at hC
    rw [hC]; exact Finset.singleton_nonempty x
  | merge h' l r ihl ihr =>
    rw [cutClusters_merge] at hC
    split_ifs at hC
    · rw [List.mem_singleton] at hC
      rw [hC]; exact (LinkageTree.merge h' l r).leaves_nonempty
    · rw [List.mem_append] at hC
      exact hC.elim ihl ihr

/-- Every cluster produced by `cutClusters t h` is a subset of `t.leaves`. -/
lemma subset_leaves_of_mem_cutClusters [DecidableEq α] (t : LinkageTree α) (h : ℝ) {C : Finset α}
    (hC : C ∈ cutClusters t h) : C ⊆ t.leaves := by
  induction t with
  | leaf x =>
    rw [cutClusters_leaf, List.mem_singleton] at hC
    rw [hC]; rfl
  | merge h' l r ihl ihr =>
    rw [cutClusters_merge] at hC
    split_ifs at hC
    · rw [List.mem_singleton] at hC
      rw [hC]; rfl
    · rw [List.mem_append] at hC
      rw [LinkageTree.leaves_merge]
      exact hC.elim (fun hCl ↦ (ihl hCl).trans Finset.subset_union_left)
        (fun hCr ↦ (ihr hCr).trans Finset.subset_union_right)

/-- A point belongs to `t.leaves` if and only if it belongs to some cluster in `cutClusters t h`.
-/
theorem mem_leaves_iff_exists_mem_cutClusters [DecidableEq α] (t : LinkageTree α) (h : ℝ)
    (x : α) : x ∈ t.leaves ↔ ∃ C ∈ cutClusters t h, x ∈ C := by
  induction t with
  | leaf a => simp
  | merge h' l r ihl ihr =>
    rw [cutClusters_merge]
    split_ifs
    · simp
    · simp only [LinkageTree.leaves_merge, Finset.mem_union, List.mem_append]
      rw [ihl, ihr]
      exact ⟨fun hmem ↦ hmem.elim (fun ⟨C, hC, hx⟩ ↦ ⟨C, Or.inl hC, hx⟩)
        (fun ⟨C, hC, hx⟩ ↦ ⟨C, Or.inr hC, hx⟩),
        fun ⟨C, hC, hx⟩ ↦ hC.elim (fun hCl ↦ Or.inl ⟨C, hCl, hx⟩)
          (fun hCr ↦ Or.inr ⟨C, hCr, hx⟩)⟩

/-- On any dendrogram `t`, the clusters in `cutClusters t h` are pairwise disjoint along the list.
-/
theorem pairwise_disjoint_cutClusters [DecidableEq α] {t : LinkageTree α} (ht : t.IsDendrogram)
    (h : ℝ) : (cutClusters t h).Pairwise Disjoint := by
  induction t with
  | leaf a => simp
  | merge h' l r ihl ihr =>
    rw [LinkageTree.isDendrogram_merge_iff] at ht
    rcases ht with ⟨hdisj, _, _, _, hl, hr⟩
    rw [cutClusters_merge]
    split_ifs
    · simp
    · rw [List.pairwise_append]
      refine ⟨ihl hl, ihr hr, fun A hA B hB ↦ ?_⟩
      exact hdisj.mono (subset_leaves_of_mem_cutClusters l h hA)
        (subset_leaves_of_mem_cutClusters r h hB)

/-- Distinct indices into `cutClusters t h` give disjoint clusters whenever `t` is a dendrogram. -/
theorem disjoint_cutClusters_get [DecidableEq α] {t : LinkageTree α} (ht : t.IsDendrogram)
    {h : ℝ} {i j : Fin (cutClusters t h).length} (hij : i ≠ j) :
    Disjoint ((cutClusters t h).get i) ((cutClusters t h).get j) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (pairwise_disjoint_cutClusters ht h).rel_get_of_lt hlt
  · exact ((pairwise_disjoint_cutClusters ht h).rel_get_of_lt hgt).symm

/-- **Cut-cluster partition theorem**: for any dendrogram `t` and threshold `h : ℝ`, the indexed
clusters `fun i : Fin (cutClusters t h).length ↦ (cutClusters t h).get i` form an
`IsClusterPartition` of `t.leaves`. -/
theorem isClusterPartition_cutClusters [DecidableEq α] {t : LinkageTree α} (ht : t.IsDendrogram)
    (h : ℝ) :
    IsClusterPartition t.leaves Finset.univ
      (fun i : Fin (cutClusters t h).length ↦ (cutClusters t h).get i) := by
  rw [isClusterPartition_iff]
  refine ⟨Finset.ext fun x ↦ ?_, fun i _ j _ hij ↦ disjoint_cutClusters_get ht hij⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  rw [mem_leaves_iff_exists_mem_cutClusters t h x]
  constructor
  · rintro ⟨i, hx⟩
    exact ⟨(cutClusters t h).get i, List.get_mem _ i, hx⟩
  · rintro ⟨C, hC, hx⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hC
    exact ⟨i, hx⟩

/-- **Cluster diameter theorem**: in any complete-linkage tree `t` for a symmetric dissimilarity
`d` vanishing on the diagonal, for every threshold `h ≥ 0`, every cluster `C ∈ cutClusters t h` has
diameter at most `h`. -/
theorem mem_cutClusters_diam_le [DecidableEq α] {d : α → α → ℝ} (hdiag : ∀ x, d x x = 0)
    (hsym : ∀ x y, d x y = d y x) {t : LinkageTree α} (ht : t.IsCompleteLinkageTree d) {h : ℝ}
    (hh : 0 ≤ h) {C : Finset α} (hC : C ∈ cutClusters t h) : ∀ x ∈ C, ∀ y ∈ C, d x y ≤ h := by
  induction t with
  | leaf a =>
    rw [cutClusters_of_le (by simpa only [LinkageTree.nodeHeight_leaf] using hh),
      List.mem_singleton] at hC
    intro x hx y hy
    rw [hC, LinkageTree.leaves_leaf, Finset.mem_singleton] at hx hy
    rw [hx, hy, hdiag a]
    exact hh
  | merge h' l r ihl ihr =>
    by_cases hle : h' ≤ h
    · rw [cutClusters_of_le (by simpa only [LinkageTree.nodeHeight_merge] using hle),
        List.mem_singleton] at hC
      intro x hx y hy
      rw [hC] at hx hy
      exact (ht.diam_le_nodeHeight hdiag hsym x hx y hy).trans
        (by simpa only [LinkageTree.nodeHeight_merge] using hle)
    · rw [cutClusters_merge_of_lt l r (lt_of_not_ge hle), List.mem_append] at hC
      rw [LinkageTree.isCompleteLinkageTree_merge_iff] at ht
      rcases hC with hCl | hCr
      · exact ihl ht.2.2.2.2.2.1 hCl
      · exact ihr ht.2.2.2.2.2.2 hCr

/-- Every cluster in `cutClusters t h` has `completeLinkageDist d C C ≤ h` under the hypotheses
of the cluster diameter theorem. -/
theorem completeLinkageDist_cutClusters_le [DecidableEq α] {d : α → α → ℝ}
    (hdiag : ∀ x, d x x = 0) (hsym : ∀ x y, d x y = d y x) {t : LinkageTree α}
    (ht : t.IsCompleteLinkageTree d) {h : ℝ} (hh : 0 ≤ h) {C : Finset α}
    (hC : C ∈ cutClusters t h) : completeLinkageDist d C C ≤ h :=
  completeLinkageDist_le d C C hh (mem_cutClusters_diam_le hdiag hsym ht hh hC)

/-- **Hierarchical refinement**: whenever `h₁ ≤ h₂`, every cluster in `cutClusters t h₁` is a
subset of some cluster in `cutClusters t h₂`. -/
theorem cutClusters_refinement [DecidableEq α] (t : LinkageTree α) {h₁ h₂ : ℝ} (hle : h₁ ≤ h₂) :
    ∀ C ∈ cutClusters t h₁, ∃ C' ∈ cutClusters t h₂, C ⊆ C' := by
  induction t with
  | leaf a =>
    intro C hC
    rw [cutClusters_leaf, List.mem_singleton] at hC
    rw [cutClusters_leaf]
    exact ⟨{a}, by simp, hC.subset⟩
  | merge h' l r ihl ihr =>
    intro C hC
    by_cases h2 : (LinkageTree.merge h' l r).nodeHeight ≤ h₂
    · exact ⟨(LinkageTree.merge h' l r).leaves, by rw [cutClusters_of_le h2]; simp,
        subset_leaves_of_mem_cutClusters _ _ hC⟩
    · have hlt2 : h₂ < h' := lt_of_not_ge (by simpa only [LinkageTree.nodeHeight_merge] using h2)
      have hlt1 : h₁ < h' := lt_of_le_of_lt hle hlt2
      rw [cutClusters_merge_of_lt l r hlt1, List.mem_append] at hC
      rw [cutClusters_merge_of_lt l r hlt2]
      rcases hC with hCl | hCr
      · obtain ⟨C', hC'l, hsub⟩ := ihl C hCl
        exact ⟨C', List.mem_append_left _ hC'l, hsub⟩
      · obtain ⟨C', hC'r, hsub⟩ := ihr C hCr
        exact ⟨C', List.mem_append_right _ hC'r, hsub⟩

end ThresholdCuts

section CopheneticDistance
variable {α : Type*}

/-- Cophenetic distance `copheneticDist t x y` induced by a linkage tree `t`: the height of the
lowest merge node separating `x` and `y`, returning `0` if `x = y` or not both belong to
`t.leaves`. -/
def copheneticDist [DecidableEq α] : LinkageTree α → α → α → ℝ
  | .leaf _, _, _ => 0
  | .merge h l r, x, y =>
      if x ∈ l.leaves ∧ y ∈ l.leaves then copheneticDist l x y
      else if x ∈ r.leaves ∧ y ∈ r.leaves then copheneticDist r x y
      else if (x ∈ l.leaves ∧ y ∈ r.leaves) ∨ (x ∈ r.leaves ∧ y ∈ l.leaves) then h
      else 0

/-- Unfolding lemma for `ProbabilityTheory.copheneticDist`. -/
lemma copheneticDist_def [DecidableEq α] (t : LinkageTree α) (x y : α) :
    copheneticDist t x y =
      match t with
      | .leaf _ => 0
      | .merge h l r =>
          if x ∈ l.leaves ∧ y ∈ l.leaves then copheneticDist l x y
          else if x ∈ r.leaves ∧ y ∈ r.leaves then copheneticDist r x y
          else if (x ∈ l.leaves ∧ y ∈ r.leaves) ∨ (x ∈ r.leaves ∧ y ∈ l.leaves) then h
          else 0 := by
  cases t <;> rfl

/-- Cophenetic distance on any leaf tree vanishes identically. -/
@[simp, grind =]
lemma copheneticDist_leaf [DecidableEq α] (a x y : α) :
    copheneticDist (.leaf a) x y = 0 := rfl

/-- Evaluation of `copheneticDist` on a merge node. -/
lemma copheneticDist_merge [DecidableEq α] (h : ℝ) (l r : LinkageTree α) (x y : α) :
    copheneticDist (.merge h l r) x y =
      if x ∈ l.leaves ∧ y ∈ l.leaves then copheneticDist l x y
      else if x ∈ r.leaves ∧ y ∈ r.leaves then copheneticDist r x y
      else if (x ∈ l.leaves ∧ y ∈ r.leaves) ∨ (x ∈ r.leaves ∧ y ∈ l.leaves) then h
      else 0 := rfl

/-- Evaluation of `copheneticDist` on a merge node when both points lie in the left subtree. -/
lemma copheneticDist_merge_left [DecidableEq α] (h : ℝ) (l r : LinkageTree α) {x y : α}
    (hx : x ∈ l.leaves) (hy : y ∈ l.leaves) :
    copheneticDist (.merge h l r) x y = copheneticDist l x y := by
  rw [copheneticDist_merge, ite_eq_left ⟨hx, hy⟩]

/-- Evaluation of `copheneticDist` on a merge node with disjoint child leaves when both points lie
in the right subtree. -/
lemma copheneticDist_merge_right [DecidableEq α] (h : ℝ) {l r : LinkageTree α}
    (hdisj : Disjoint l.leaves r.leaves) {x y : α} (hx : x ∈ r.leaves) (hy : y ∈ r.leaves) :
    copheneticDist (.merge h l r) x y = copheneticDist r x y := by
  have hnx : x ∉ l.leaves := Finset.disjoint_right.mp hdisj hx
  rw [copheneticDist_merge, ite_eq_right (fun hxy ↦ hnx hxy.1), ite_eq_left ⟨hx, hy⟩]

/-- Evaluation of `copheneticDist` on a merge node with disjoint child leaves when `x ∈ l.leaves`
and `y ∈ r.leaves`. -/
lemma copheneticDist_merge_split_left [DecidableEq α] (h : ℝ) {l r : LinkageTree α}
    (hdisj : Disjoint l.leaves r.leaves) {x y : α} (hx : x ∈ l.leaves) (hy : y ∈ r.leaves) :
    copheneticDist (.merge h l r) x y = h := by
  have hny : y ∉ l.leaves := Finset.disjoint_right.mp hdisj hy
  have hnx : x ∉ r.leaves := Finset.disjoint_left.mp hdisj hx
  rw [copheneticDist_merge, ite_eq_right (fun hxy ↦ hny hxy.2),
    ite_eq_right (fun hxy ↦ hnx hxy.1), ite_eq_left (Or.inl ⟨hx, hy⟩)]

/-- Evaluation of `copheneticDist` on a merge node with disjoint child leaves when `x ∈ r.leaves`
and `y ∈ l.leaves`. -/
lemma copheneticDist_merge_split_right [DecidableEq α] (h : ℝ) {l r : LinkageTree α}
    (hdisj : Disjoint l.leaves r.leaves) {x y : α} (hx : x ∈ r.leaves) (hy : y ∈ l.leaves) :
    copheneticDist (.merge h l r) x y = h := by
  have hnx : x ∉ l.leaves := Finset.disjoint_right.mp hdisj hx
  have hny : y ∉ r.leaves := Finset.disjoint_left.mp hdisj hy
  rw [copheneticDist_merge, ite_eq_right (fun hxy ↦ hnx hxy.1),
    ite_eq_right (fun hxy ↦ hny hxy.2), ite_eq_left (Or.inr ⟨hx, hy⟩)]

/-- Cophenetic distance vanishes whenever `x ∉ t.leaves`. -/
lemma copheneticDist_of_not_mem_left [DecidableEq α] {t : LinkageTree α} {x : α}
    (hx : x ∉ t.leaves) (y : α) : copheneticDist t x y = 0 := by
  cases t with
  | leaf a => rfl
  | merge h l r =>
    rw [LinkageTree.leaves_merge, Finset.mem_union, not_or] at hx
    rw [copheneticDist_merge, ite_eq_right (fun hxy ↦ hx.1 hxy.1),
      ite_eq_right (fun hxy ↦ hx.2 hxy.1),
      ite_eq_right (by rintro (⟨hxl, _⟩ | ⟨hxr, _⟩) <;> [exact hx.1 hxl; exact hx.2 hxr])]

/-- Cophenetic distance vanishes whenever `y ∉ t.leaves`. -/
lemma copheneticDist_of_not_mem_right [DecidableEq α] {t : LinkageTree α} (x : α) {y : α}
    (hy : y ∉ t.leaves) : copheneticDist t x y = 0 := by
  cases t with
  | leaf a => rfl
  | merge h l r =>
    rw [LinkageTree.leaves_merge, Finset.mem_union, not_or] at hy
    rw [copheneticDist_merge, ite_eq_right (fun hxy ↦ hy.1 hxy.2),
      ite_eq_right (fun hxy ↦ hy.2 hxy.2),
      ite_eq_right (by rintro (⟨_, hyr⟩ | ⟨_, hyl⟩) <;> [exact hy.2 hyr; exact hy.1 hyl])]

/-- Cophenetic self-distance is always `0`. -/
@[simp, grind =]
lemma copheneticDist_self [DecidableEq α] (t : LinkageTree α) (x : α) :
    copheneticDist t x x = 0 := by
  induction t with
  | leaf a => rfl
  | merge h l r ihl ihr =>
    rw [copheneticDist_merge]
    split_ifs with h1 h2 h3
    · exact ihl
    · exact ihr
    · exfalso
      rcases h3 with ⟨hxl, hxr⟩ | ⟨hxr, hxl⟩ <;> exact h1 ⟨hxl, hxl⟩
    · rfl

/-- Nonnegativity of `copheneticDist` on any dendrogram `t`. -/
lemma copheneticDist_nonneg [DecidableEq α] {t : LinkageTree α} (ht : t.IsDendrogram)
    (x y : α) : 0 ≤ copheneticDist t x y := by
  induction t with
  | leaf a => simp
  | merge h l r ihl ihr =>
    rw [LinkageTree.isDendrogram_merge_iff] at ht
    rcases ht with ⟨_, hh, _, _, hl, hr⟩
    rw [copheneticDist_merge]
    split_ifs
    · exact ihl hl
    · exact ihr hr
    · exact hh
    · exact le_rfl

/-- Symmetry of `copheneticDist` for any linkage tree `t`. -/
theorem copheneticDist_symm [DecidableEq α] (t : LinkageTree α) (x y : α) :
    copheneticDist t x y = copheneticDist t y x := by
  induction t with
  | leaf a => rfl
  | merge h l r ihl ihr =>
    rw [copheneticDist_merge, copheneticDist_merge]
    by_cases hxl : x ∈ l.leaves <;> by_cases hyl : y ∈ l.leaves <;>
      by_cases hxr : x ∈ r.leaves <;> by_cases hyr : y ∈ r.leaves <;>
      simp [hxl, hyl, hxr, hyr, ihl, ihr]

/-- Every pairwise cophenetic distance in a dendrogram `t` is bounded above by `t.nodeHeight`. -/
theorem copheneticDist_le_nodeHeight [DecidableEq α] {t : LinkageTree α} (ht : t.IsDendrogram)
    (x y : α) : copheneticDist t x y ≤ t.nodeHeight := by
  induction t with
  | leaf a => simp
  | merge h l r ihl ihr =>
    rw [LinkageTree.isDendrogram_merge_iff] at ht
    rcases ht with ⟨_, hh, hlh, hrh, hl, hr⟩
    rw [LinkageTree.nodeHeight_merge, copheneticDist_merge]
    split_ifs
    · exact (ihl hl).trans hlh
    · exact (ihr hr).trans hrh
    · exact le_rfl
    · exact hh

/-- **Ultrametric triangle inequality**: for any dendrogram `t` and any points `x, y, z` with
`y ∈ t.leaves`, `copheneticDist t x z ≤ max (copheneticDist t x y) (copheneticDist t y z)`. -/
theorem copheneticDist_triangle_max [DecidableEq α] {t : LinkageTree α} (ht : t.IsDendrogram)
    {x y z : α} (hy : y ∈ t.leaves) :
    copheneticDist t x z ≤ max (copheneticDist t x y) (copheneticDist t y z) := by
  induction t with
  | leaf a => simp
  | merge h l r ihl ihr =>
    rw [LinkageTree.isDendrogram_merge_iff] at ht
    rcases ht with ⟨hdisj, hh, hlh, hrh, hl, hr⟩
    by_cases hx : x ∈ (LinkageTree.merge h l r).leaves
    · by_cases hz : z ∈ (LinkageTree.merge h l r).leaves
      · simp only [LinkageTree.leaves_merge, Finset.mem_union] at hx hy hz
        rcases hx with hxl | hxr <;> rcases hy with hyl | hyr <;> rcases hz with hzl | hzr
        · simpa only [copheneticDist_merge_left h l r hxl hzl,
            copheneticDist_merge_left h l r hxl hyl,
            copheneticDist_merge_left h l r hyl hzl] using ihl hl hyl
        · rw [copheneticDist_merge_split_left h hdisj hxl hzr,
            copheneticDist_merge_split_left h hdisj hyl hzr]
          exact le_max_right _ _
        · rw [copheneticDist_merge_left h l r hxl hzl,
            copheneticDist_merge_split_left h hdisj hxl hyr]
          exact ((copheneticDist_le_nodeHeight hl x z).trans hlh).trans (le_max_left _ _)
        · rw [copheneticDist_merge_split_left h hdisj hxl hzr,
            copheneticDist_merge_split_left h hdisj hxl hyr]
          exact le_max_left _ _
        · rw [copheneticDist_merge_split_right h hdisj hxr hzl,
            copheneticDist_merge_split_right h hdisj hxr hyl]
          exact le_max_left _ _
        · rw [copheneticDist_merge_right h hdisj hxr hzr,
            copheneticDist_merge_split_right h hdisj hxr hyl]
          exact ((copheneticDist_le_nodeHeight hr x z).trans hrh).trans (le_max_left _ _)
        · rw [copheneticDist_merge_split_right h hdisj hxr hzl,
            copheneticDist_merge_split_right h hdisj hyr hzl]
          exact le_max_right _ _
        · simpa only [copheneticDist_merge_right h hdisj hxr hzr,
            copheneticDist_merge_right h hdisj hxr hyr,
            copheneticDist_merge_right h hdisj hyr hzr] using ihr hr hyr
      · rw [copheneticDist_of_not_mem_right x hz]
        exact le_max_of_le_left (copheneticDist_nonneg
          ((LinkageTree.isDendrogram_merge_iff h l r).mpr ⟨hdisj, hh, hlh, hrh, hl, hr⟩) x y)
    · rw [copheneticDist_of_not_mem_left hx z]
      exact le_max_of_le_left (copheneticDist_nonneg
        ((LinkageTree.isDendrogram_merge_iff h l r).mpr ⟨hdisj, hh, hlh, hrh, hl, hr⟩) x y)

/-- **Exact cut equivalence**: for any dendrogram `t` and threshold `h ≥ 0`, two points lie in the
same cluster of `cutClusters t h` if and only if both belong to `t.leaves` and their cophenetic
distance is at most `h`. -/
theorem same_cutCluster_iff_copheneticDist_le [DecidableEq α] {t : LinkageTree α}
    (ht : t.IsDendrogram) {h : ℝ} (hh : 0 ≤ h) (x y : α) :
    (∃ C ∈ cutClusters t h, x ∈ C ∧ y ∈ C) ↔
      x ∈ t.leaves ∧ y ∈ t.leaves ∧ copheneticDist t x y ≤ h := by
  induction t with
  | leaf a =>
    rw [cutClusters_of_le (by simpa only [LinkageTree.nodeHeight_leaf] using hh)]
    simp [hh]
  | merge h₀ l r ihl ihr =>
    by_cases hle : h₀ ≤ h
    · rw [cutClusters_of_le (by simpa only [LinkageTree.nodeHeight_merge] using hle)]
      simp only [List.mem_singleton, exists_eq_left]
      exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, hy, (copheneticDist_le_nodeHeight ht x y).trans
        (by simpa only [LinkageTree.nodeHeight_merge] using hle)⟩, fun ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩⟩
    · have hlt : h < h₀ := lt_of_not_ge hle
      rw [LinkageTree.isDendrogram_merge_iff] at ht
      rcases ht with ⟨hdisj, _, _, _, hl, hr⟩
      rw [cutClusters_merge_of_lt l r hlt]
      simp only [List.mem_append, LinkageTree.leaves_merge, Finset.mem_union]
      constructor
      · rintro ⟨C, hCl | hCr, hx, hy⟩
        · obtain ⟨hxl, hyl, hcd⟩ := (ihl hl).mp ⟨C, hCl, hx, hy⟩
          rw [copheneticDist_merge_left h₀ l r hxl hyl]
          exact ⟨Or.inl hxl, Or.inl hyl, hcd⟩
        · obtain ⟨hxr, hyr, hcd⟩ := (ihr hr).mp ⟨C, hCr, hx, hy⟩
          rw [copheneticDist_merge_right h₀ hdisj hxr hyr]
          exact ⟨Or.inr hxr, Or.inr hyr, hcd⟩
      · rintro ⟨hxl | hxr, hyl | hyr, hcd⟩
        · rw [copheneticDist_merge_left h₀ l r hxl hyl] at hcd
          obtain ⟨C, hCl, hx, hy⟩ := (ihl hl).mpr ⟨hxl, hyl, hcd⟩
          exact ⟨C, Or.inl hCl, hx, hy⟩
        · rw [copheneticDist_merge_split_left h₀ hdisj hxl hyr] at hcd
          exact absurd hcd (not_le_of_gt hlt)
        · rw [copheneticDist_merge_split_right h₀ hdisj hxr hyl] at hcd
          exact absurd hcd (not_le_of_gt hlt)
        · rw [copheneticDist_merge_right h₀ hdisj hxr hyr] at hcd
          obtain ⟨C, hCr, hx, hy⟩ := (ihr hr).mpr ⟨hxr, hyr, hcd⟩
          exact ⟨C, Or.inr hCr, hx, hy⟩

end CopheneticDistance

section GreedyExistenceAndWitnesses
variable {α ι : Type*}

/-- **Greedy merge existence (cluster collection)**: among any finite collection `𝒞` of at least
two clusters, there exists a distinct pair `A, B ∈ 𝒞` minimizing `completeLinkageDist d A B`. -/
theorem exists_min_completeLinkageDist (d : α → α → ℝ) {𝒞 : Finset (Finset α)}
    (hcard : 2 ≤ 𝒞.card) :
    ∃ A ∈ 𝒞, ∃ B ∈ 𝒞, A ≠ B ∧
      ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ →
        completeLinkageDist d A B ≤ completeLinkageDist d C₁ C₂ := by
  classical
  obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
  have hne : 𝒞.offDiag.Nonempty := ⟨(A, B), Finset.mem_offDiag.mpr ⟨hA, hB, hAB⟩⟩
  obtain ⟨⟨A₀, B₀⟩, hmem, hmin⟩ :=
    Finset.exists_min_image 𝒞.offDiag
      (fun p : Finset α × Finset α ↦ completeLinkageDist d p.1 p.2) hne
  rw [Finset.mem_offDiag] at hmem
  refine ⟨A₀, hmem.1, B₀, hmem.2.1, hmem.2.2, fun C₁ hC₁ C₂ hC₂ hneC ↦ ?_⟩
  exact hmin (C₁, C₂) (Finset.mem_offDiag.mpr ⟨hC₁, hC₂, hneC⟩)

/-- **Greedy merge existence (indexed cluster family)**: over any finite label set `C` with
`2 ≤ C.card`, there exist distinct labels `i, j ∈ C` minimizing
`completeLinkageDist d (K i) (K j)`. -/
theorem exists_min_completeLinkageDist_indexed (d : α → α → ℝ) {C : Finset ι}
    (hcard : 2 ≤ C.card) (K : ι → Finset α) :
    ∃ i ∈ C, ∃ j ∈ C, i ≠ j ∧
      ∀ i' ∈ C, ∀ j' ∈ C, i' ≠ j' →
        completeLinkageDist d (K i) (K j) ≤ completeLinkageDist d (K i') (K j') := by
  classical
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
  have hne : C.offDiag.Nonempty := ⟨(i, j), Finset.mem_offDiag.mpr ⟨hi, hj, hij⟩⟩
  obtain ⟨⟨i₀, j₀⟩, hmem, hmin⟩ :=
    Finset.exists_min_image C.offDiag (fun p : ι × ι ↦ completeLinkageDist d (K p.1) (K p.2)) hne
  rw [Finset.mem_offDiag] at hmem
  refine ⟨i₀, hmem.1, j₀, hmem.2.1, hmem.2.2, fun i' hi' j' hj' hne' ↦ ?_⟩
  exact hmin (i', j') (Finset.mem_offDiag.mpr ⟨hi', hj', hne'⟩)

/-- Concrete `Fin 4` complete-linkage witness on `{0, 1, 5, 6} ⊂ ℝ` with merge heights `1, 1, 6`,
two-cluster partition `{{0, 1}, {5, 6}}` at cut `h = 2.5`, and one-cluster cut `{{0, 1, 5, 6}}` at
`h = 8`. -/
theorem exists_fin4_completeLinkageTree :
    let pts : Fin 4 → ℝ := ![0, 1, 5, 6]
    let d : Fin 4 → Fin 4 → ℝ := fun i j ↦ dist (pts i) (pts j)
    ∃ t : LinkageTree (Fin 4),
      t.IsCompleteLinkageTree d ∧
      t.leaves = Finset.univ ∧
      t.nodeHeight = 6 ∧
      (cutClusters t (5 / 2)).length = 2 ∧
      cutClusters t (5 / 2) = [{0, 1}, {2, 3}] ∧
      (cutClusters t (5 / 2)).map (Finset.image pts) = [{0, 1}, {5, 6}] ∧
      IsClusterPartition t.leaves Finset.univ
        (fun i : Fin (cutClusters t (5 / 2)).length ↦ (cutClusters t (5 / 2)).get i) ∧
      (cutClusters t 8).length = 1 ∧
      cutClusters t 8 = [Finset.univ] ∧
      (cutClusters t 8).map (Finset.image pts) = [{0, 1, 5, 6}] ∧
      copheneticDist t 0 1 = 1 ∧
      copheneticDist t 2 3 = 1 ∧
      copheneticDist t 0 3 = 6 := by
  let pts : Fin 4 → ℝ := ![0, 1, 5, 6]
  let d : Fin 4 → Fin 4 → ℝ := fun i j ↦ dist (pts i) (pts j)
  let l : LinkageTree (Fin 4) := .merge 1 (.leaf 0) (.leaf 1)
  let r : LinkageTree (Fin 4) := .merge 1 (.leaf 2) (.leaf 3)
  let t : LinkageTree (Fin 4) := .merge 6 l r
  have h01 : d 0 1 = 1 := by simp [d, pts, Real.dist_eq]
  have h23 : d 2 3 = 1 := by simp [d, pts, Real.dist_eq]; norm_num
  have h02 : d 0 2 = 5 := by simp [d, pts, Real.dist_eq]
  have h03 : d 0 3 = 6 := by simp [d, pts, Real.dist_eq]
  have h12 : d 1 2 = 4 := by simp [d, pts, Real.dist_eq]; norm_num
  have h13 : d 1 3 = 5 := by simp [d, pts, Real.dist_eq]; norm_num
  have hl_cl : l.IsCompleteLinkageTree d := by
    rw [LinkageTree.isCompleteLinkageTree_merge_iff]
    refine ⟨by decide, by norm_num, by simp, by simp, ?_,
      LinkageTree.isCompleteLinkageTree_leaf d 0, LinkageTree.isCompleteLinkageTree_leaf d 1⟩
    simp [h01]
  have hr_cl : r.IsCompleteLinkageTree d := by
    rw [LinkageTree.isCompleteLinkageTree_merge_iff]
    refine ⟨by decide, by norm_num, by simp, by simp, ?_,
      LinkageTree.isCompleteLinkageTree_leaf d 2, LinkageTree.isCompleteLinkageTree_leaf d 3⟩
    simp [h23]
  have hl_leaves : l.leaves = ({0} : Finset (Fin 4)) ∪ {1} := rfl
  have hr_leaves : r.leaves = ({2} : Finset (Fin 4)) ∪ {3} := rfl
  have h_link : completeLinkageDist d l.leaves r.leaves = 6 := by
    rw [hl_leaves, hr_leaves, completeLinkageDist_union_left d (Finset.singleton_nonempty 0)
        (Finset.singleton_nonempty 1) ((Finset.singleton_nonempty 2).mono Finset.subset_union_left),
      completeLinkageDist_union_right d (Finset.singleton_nonempty 0) (Finset.singleton_nonempty 2)
        (Finset.singleton_nonempty 3),
      completeLinkageDist_union_right d (Finset.singleton_nonempty 1) (Finset.singleton_nonempty 2)
        (Finset.singleton_nonempty 3)]
    simp only [completeLinkageDist_singleton, h02, h03, h12, h13]
    norm_num
  have ht_cl : t.IsCompleteLinkageTree d := by
    rw [LinkageTree.isCompleteLinkageTree_merge_iff]
    refine ⟨by decide, by norm_num, by simp [l], by simp [r], h_link.symm, hl_cl, hr_cl⟩
  have ht_leaves : t.leaves = Finset.univ := by
    simp only [t, l, r, LinkageTree.leaves_merge, LinkageTree.leaves_leaf]
    decide
  have hcut25 : cutClusters t (5 / 2) = [{0, 1}, {2, 3}] := by
    rw [cutClusters_merge_of_lt l r (by norm_num),
      cutClusters_of_le (by simp [l]; norm_num), cutClusters_of_le (by simp [r]; norm_num),
      List.singleton_append]
    simp only [List.cons.injEq, and_true]
    exact ⟨by decide, by decide⟩
  have hcut8 : cutClusters t 8 = [Finset.univ] := by
    rw [cutClusters_of_le (by simp [t]; norm_num), ht_leaves]
  have hmap25 : (cutClusters t (5 / 2)).map (Finset.image pts) = [{0, 1}, {5, 6}] := by
    rw [hcut25]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    have h2 : pts 2 = 5 := by simp [pts]
    have h3 : pts 3 = 6 := by simp [pts]
    refine ⟨?_, ?_⟩
    · ext y
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, pts,
        exists_eq_or_imp, exists_eq_left, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      tauto
    · ext y
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
        exists_eq_or_imp, exists_eq_left, h2, h3]
      tauto
  have hmap8 : (cutClusters t 8).map (Finset.image pts) = [{0, 1, 5, 6}] := by
    rw [hcut8]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false,
      Finset.mem_insert, Finset.mem_singleton, pts]
    tauto
  refine ⟨t, ht_cl, ht_leaves, rfl, by rw [hcut25]; rfl, hcut25, hmap25,
    isClusterPartition_cutClusters ht_cl.isDendrogram (5 / 2), by rw [hcut8]; rfl, hcut8, hmap8,
    ?_, ?_, ?_⟩
  · rw [copheneticDist_merge_left 6 l r (by simp [l]) (by simp [l]),
      copheneticDist_merge_split_left 1 (by decide) (by simp) (by simp)]
  · rw [copheneticDist_merge_right 6 (by decide) (by simp [r]) (by simp [r]),
      copheneticDist_merge_split_left 1 (by decide) (by simp) (by simp)]
  · exact copheneticDist_merge_split_left 6 (by decide) (by simp [l]) (by simp [r])

/-- Concrete `Fin 3` witness on `{0, 1, 3} ⊂ ℝ` showing that `sumLinkageDist` strictly exceeds
`completeLinkageDist` and breaks the Lance–Williams maximum recurrence. -/
theorem exists_fin3_sumLinkageDist_strict_and_breaks_max :
    let pts : Fin 3 → ℝ := ![0, 1, 3]
    let d : Fin 3 → Fin 3 → ℝ := fun i j ↦ dist (pts i) (pts j)
    let A : Finset (Fin 3) := {0}
    let B : Finset (Fin 3) := {1}
    let C : Finset (Fin 3) := {2}
    A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧
      completeLinkageDist d (A ∪ B) C < sumLinkageDist d (A ∪ B) C ∧
      sumLinkageDist d (A ∪ B) C ≠ max (sumLinkageDist d A C) (sumLinkageDist d B C) := by
  let pts : Fin 3 → ℝ := ![0, 1, 3]
  let d : Fin 3 → Fin 3 → ℝ := fun i j ↦ dist (pts i) (pts j)
  let A : Finset (Fin 3) := {0}
  let B : Finset (Fin 3) := {1}
  let C : Finset (Fin 3) := {2}
  have h02 : d 0 2 = 3 := by simp [d, pts, Real.dist_eq]
  have h12 : d 1 2 = 2 := by simp [d, pts, Real.dist_eq]; norm_num
  have hcl : completeLinkageDist d (A ∪ B) C = 3 := by
    rw [completeLinkageDist_union_left d (Finset.singleton_nonempty 0)
      (Finset.singleton_nonempty 1) (Finset.singleton_nonempty 2)]
    simp only [completeLinkageDist_singleton, h02, h12]
    norm_num
  have hsumAB : sumLinkageDist d (A ∪ B) C = 5 := by
    have hdisj : Disjoint A B := by decide
    simp only [sumLinkageDist_apply, Finset.sum_union hdisj, A, B, C, Finset.sum_singleton, h02,
      h12]
    norm_num
  have hsumMax : max (sumLinkageDist d A C) (sumLinkageDist d B C) = 3 := by
    simp only [A, B, C, sumLinkageDist_singleton, h02, h12]
    norm_num
  refine ⟨Finset.singleton_nonempty 0, Finset.singleton_nonempty 1, Finset.singleton_nonempty 2,
    ?_, ?_⟩
  · rw [hcl, hsumAB]; norm_num
  · rw [hsumAB, hsumMax]; norm_num

/-- Negative witness on `Fin 2`: merging two trees with overlapping leaves violates `IsDendrogram`.
-/
theorem exists_fin2_not_isDendrogram_overlap :
    ¬ (LinkageTree.merge 1 (.leaf (0 : Fin 2)) (.leaf 0)).IsDendrogram := by
  rw [LinkageTree.isDendrogram_merge_iff]
  rintro ⟨hdisj, _⟩
  exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self 0) (Finset.mem_singleton_self 0)

/-- Negative witness on `Fin 3`: a height inversion (`l.nodeHeight > h`) violates `IsDendrogram`.
-/
theorem exists_fin3_not_isDendrogram_inversion :
    ¬ (LinkageTree.merge 1 (.merge 2 (.leaf (0 : Fin 3)) (.leaf 1)) (.leaf 2)).IsDendrogram := by
  rw [LinkageTree.isDendrogram_merge_iff]
  rintro ⟨_, _, hlh, _⟩
  simp only [LinkageTree.nodeHeight_merge] at hlh
  norm_num at hlh

/-- Sharpness witness on `Fin 3`: when `y ∉ t.leaves`, totalizing `copheneticDist` to `0`
outside `t.leaves` breaks the ultrametric triangle inequality. -/
theorem exists_fin3_not_copheneticDist_triangle_max_of_not_mem :
    let t : LinkageTree (Fin 3) := .merge 1 (.leaf 0) (.leaf 1)
    t.IsDendrogram ∧ (2 : Fin 3) ∉ t.leaves ∧
      max (copheneticDist t 0 2) (copheneticDist t 2 1) < copheneticDist t 0 1 := by
  let t : LinkageTree (Fin 3) := .merge 1 (.leaf 0) (.leaf 1)
  have ht : t.IsDendrogram := by
    rw [LinkageTree.isDendrogram_merge_iff]
    exact ⟨by decide, by norm_num, by simp, by simp,
      LinkageTree.isDendrogram_leaf 0, LinkageTree.isDendrogram_leaf 1⟩
  have h2 : (2 : Fin 3) ∉ t.leaves := by simp [t]
  have h01 : copheneticDist t 0 1 = 1 :=
    copheneticDist_merge_split_left 1 (by decide) (by simp) (by simp)
  have h02 : copheneticDist t 0 2 = 0 := copheneticDist_of_not_mem_right 0 h2
  have h21 : copheneticDist t 2 1 = 0 := copheneticDist_of_not_mem_left h2 1
  refine ⟨ht, h2, ?_⟩
  rw [h01, h02, h21]
  norm_num

/-- Sharpness witness on `Fin 2`: when `h < 0`, points in the same leaf cluster of
`cutClusters t h` can fail `copheneticDist t x y ≤ h`. -/
theorem exists_fin2_cutCluster_lt_zero_not_copheneticDist_le :
    let t : LinkageTree (Fin 2) := .leaf 0
    t.IsDendrogram ∧ (∃ C ∈ cutClusters t (-1), (0 : Fin 2) ∈ C ∧ (0 : Fin 2) ∈ C) ∧
      ¬ copheneticDist t 0 0 ≤ (-1 : ℝ) := by
  refine ⟨LinkageTree.isDendrogram_leaf 0, ⟨{0}, ?_, by simp, by simp⟩, ?_⟩
  · rw [cutClusters_leaf]
    simp
  · rw [copheneticDist_self]
    norm_num

end GreedyExistenceAndWitnesses

end ProbabilityTheory
