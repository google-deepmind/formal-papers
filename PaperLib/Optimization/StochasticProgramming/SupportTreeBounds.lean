module

public import PaperLib.Optimization.StochasticProgramming.SupportRefinement

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Positivity

/-!
# Partition-Tree Probabilities, Conditional Expectations, and Jensen Bounds

Reusable optimization infrastructure over `ℝ` for computing closed-form leaf probabilities,
conditional expectations, and monotone Jensen lower and upper bounds across product-space
partition trees `Optimization.SupportPartitionTree`:

1. **Leaf probabilities and conditional expectations (`Optimization.leafProb`,
   `Optimization.leafCondExp`)**: path product probabilities summing to `1`, exact agreement with
   leaf-cell probability sums `leafProb_eq_sum_leafCell`, membership in `supportBox n K`, and the
   product-moment identity `leafProb_smul_leafCondExp_eq_sum_cell`.
2. **Partition-tree bounds and monotone tightening (`Optimization.partitionTreeLowerBound`,
   `Optimization.partitionTreeUpperBound`)**: branching and endpoint identities
   (`partitionTreeLowerBound_root`, `partitionTreeLowerBound_fullTree`), Jensen lower bounds
   `partitionTreeLowerBound_le_expectation`, monotone tightening under refinement
   `partitionTreeLowerBound_mono_refines`, and dual concave upper bounds
   `expectation_le_partitionTreeUpperBound` and `partitionTreeUpperBound_antitone_refines`.
3. **Two-dimensional strict separation witness
   (`Optimization.exists_strict_supportPartitionTree_chain`)**: explicit `n = 2`, `K = 1` witness
   with uniform product marginals and convex `(z 0 - z 1) ^ 2` realizing strict tightening across
   root, single-coordinate split, and full trees.

## Main declarations

- **Branch/leaf sums & path moments**: `sum_supportLeaf_leaf`, `sum_supportLeaf_branch`,
  `leafProb`, `leafProb_def`, `leafProb_leaf`, `leafProb_branch`, `leafProb_nonneg`,
  `sum_leafProb_eq_one`, `leafProb_eq_sum_leafCell`, `leafCondExp`, `leafCondExp_def`,
  `leafCondExp_leaf`, `leafCondExp_branch`, `leafCondExp_mem_box`,
  `leafProb_smul_leafCondExp_eq_sum_cell`.
- **Bounds & monotonicity**: `partitionTreeLowerBound`, `partitionTreeLowerBound_def`,
  `partitionTreeLowerBound_apply`, `partitionTreeUpperBound`, `partitionTreeUpperBound_def`,
  `partitionTreeUpperBound_apply`, `partitionTreeLowerBound_branch`, `partitionTreeLowerBound_root`,
  `partitionTreeLowerBound_fullTree`, `partitionTreeLowerBound_le_expectation`,
  `partitionTreeLowerBound_mono_refines`, `expectation_le_partitionTreeUpperBound`,
  `partitionTreeUpperBound_antitone_refines`.
- **Witness**: `exists_strict_supportPartitionTree_chain`.

## References

* Hugh Medal, Samuel Affar, *A Successive Refinement for Solving Stochastic Programs with
  Decision-Dependent Random Capacities*, arXiv:2409.08403 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Optimization

/-! ### 1. Leaf probabilities and conditional expectations -/

section LeafProbAndCondExp

/-- Summing a function over the leaves of the trivial root tree `.leaf` evaluates at `.here`. -/
theorem sum_supportLeaf_leaf {n K : ℕ} {M : Type*} [AddCommMonoid M]
    (f : SupportLeaf (.leaf : SupportPartitionTree n K) → M) :
    ∑ l : SupportLeaf (.leaf : SupportPartitionTree n K), f l = f .here := by
  rw [Fintype.sum_equiv (supportLeafEquivOption .leaf) _ (fun _ ↦ f .here)
    (fun l ↦ by cases l; rfl)]
  simp

/-- Summing a function over the leaves of `.branch i c` decomposes by child branch `κ`. -/
theorem sum_supportLeaf_branch {n K : ℕ} {M : Type*} [AddCommMonoid M]
    (i : Fin n) (c : Fin (K + 1) → SupportPartitionTree n K)
    (f : SupportLeaf (.branch i c) → M) :
    ∑ l : SupportLeaf (.branch i c), f l =
      ∑ κ : Fin (K + 1), ∑ l' : SupportLeaf (c κ), f (.child κ l') := by
  rw [Fintype.sum_equiv (supportLeafEquivOption (.branch i c)) _
      (fun x ↦ f ((supportLeafEquivOption (.branch i c)).symm x)) (fun _ ↦ by simp)]
  rw [Fintype.sum_sigma]
  rfl

/-- Path product probability `leafProb p T l` obtained by multiplying `p i κ` along the
root-to-`l` branch. -/
def leafProb {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) :
    (T : SupportPartitionTree n K) → SupportLeaf T → ℝ
  | .leaf, .here => 1
  | .branch i c, .child κ l => p i κ * leafProb p (c κ) l

lemma leafProb_def {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    (T : SupportPartitionTree n K) (l : SupportLeaf T) :
    leafProb p T l = match T, l with
      | .leaf, .here => 1
      | .branch i c, .child κ l => p i κ * leafProb p (c κ) l := by
  cases l <;> rfl

@[simp, grind =] lemma leafProb_leaf {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) :
    leafProb p (.leaf : SupportPartitionTree n K) .here = 1 := rfl

@[simp, grind =] lemma leafProb_branch {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    {i : Fin n} {c : Fin (K + 1) → SupportPartitionTree n K} (κ : Fin (K + 1))
    (l : SupportLeaf (c κ)) :
    leafProb p (.branch i c) (.child κ l) = p i κ * leafProb p (c κ) l := rfl

/-- Nonnegativity of `leafProb p T l` when all marginal weights are nonnegative. -/
theorem leafProb_nonneg {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, ∀ κ : Fin (K + 1), 0 ≤ p i κ)
    {T : SupportPartitionTree n K} (l : SupportLeaf T) :
    0 ≤ leafProb p T l := by
  induction T with
  | leaf =>
    cases l
    exact zero_le_one
  | branch i c ih =>
    cases l with
    | child κ l' => exact mul_nonneg (hp i κ) (ih κ l')

/-- Leaf probabilities of any `SupportPartitionTree n K` sum to `1`. -/
theorem sum_leafProb_eq_one {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, ∑ κ : Fin (K + 1), p i κ = 1) (T : SupportPartitionTree n K) :
    ∑ l : SupportLeaf T, leafProb p T l = 1 := by
  induction T with
  | leaf =>
    rw [sum_supportLeaf_leaf, leafProb_leaf]
  | branch i c ih =>
    rw [sum_supportLeaf_branch]
    have hSub : ∀ κ : Fin (K + 1),
        ∑ l' : SupportLeaf (c κ), p i κ * leafProb p (c κ) l' = p i κ := fun κ ↦ by
      rw [← Finset.mul_sum, ih κ, mul_one]
    simp only [leafProb_branch, hSub, hp i]

private def nodePathFixed {n K : ℕ} :
    {T : SupportPartitionTree n K} → SupportNode T → Finset (Fin n)
  | .leaf, .root => ∅
  | .branch _ _, .nodeHere => ∅
  | .branch i _, .child _ η => insert i (nodePathFixed η)

private def nodePathVal {n K : ℕ} :
    {T : SupportPartitionTree n K} → SupportNode T → Fin n → Fin (K + 1)
  | .leaf, .root => fun _ ↦ 0
  | .branch _ _, .nodeHere => fun _ ↦ 0
  | .branch i _, .child κ η => Function.update (nodePathVal η) i κ

private lemma pathDistinctFrom_child {n K : ℕ} {T : SupportPartitionTree n K}
    {fixed : Finset (Fin n)} (hT : T.PathDistinctFrom fixed) (l : SupportLeaf T) :
    ∀ j ∈ l.fixedCoords, j ∉ fixed := by
  induction l generalizing fixed with
  | here => simp
  | child κ l' ih =>
    rw [SupportPartitionTree.pathDistinctFrom_branch] at hT
    intro j hj
    rw [SupportLeaf.fixedCoords_child, Finset.mem_insert] at hj
    rcases hj with rfl | hj'
    · exact hT.1
    · intro hMem
      exact ih (hT.2 κ) j hj' (Finset.mem_insert_of_mem hMem)

private lemma nodePathFixed_toNode {n K : ℕ} :
    ∀ {T : SupportPartitionTree n K} (l : SupportLeaf T),
      nodePathFixed l.toNode = l.fixedCoords
  | .leaf, .here => rfl
  | .branch _ _, .child _ l => by
    simp [nodePathFixed, SupportLeaf.fixedCoords_child, nodePathFixed_toNode l]

private lemma leafCell_eq_filter_path {n K : ℕ} :
    ∀ {T : SupportPartitionTree n K} {fixed : Finset (Fin n)}, T.PathDistinctFrom fixed →
      ∀ (l : SupportLeaf T),
        leafCell T l = Finset.univ.filter
          (fun ξ : Fin n → Fin (K + 1) ↦ ∀ j ∈ nodePathFixed l.toNode, ξ j = nodePathVal l.toNode j)
  | .leaf, _, _, .here => by
    ext ξ
    simp [nodePathFixed]
  | .branch i c, fixed, hT, .child κ l => by
    rw [SupportPartitionTree.pathDistinctFrom_branch] at hT
    have ih := leafCell_eq_filter_path (hT.2 κ) l
    have hiNot : i ∉ nodePathFixed l.toNode := by
      rw [nodePathFixed_toNode]
      intro hMem
      exact pathDistinctFrom_child (hT.2 κ) l i hMem (Finset.mem_insert_self i fixed)
    ext ξ
    simp only [leafCell_branch, ih, Finset.mem_filter, Finset.mem_univ, true_and,
      SupportLeaf.toNode_child, nodePathFixed, Finset.mem_insert, nodePathVal]
    constructor
    · rintro ⟨hAll, hξi⟩ j (rfl | hj)
      · simp [Function.update_self, hξi]
      · have hne : j ≠ i := fun hEq ↦ hiNot (hEq ▸ hj)
        simpa [Function.update_of_ne hne] using hAll j hj
    · intro hAll
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · have hne : j ≠ i := fun hEq ↦ hiNot (hEq ▸ hj)
        simpa [Function.update_of_ne hne] using hAll j (Or.inr hj)
      · simpa [Function.update_self] using hAll i (Or.inl rfl)

private lemma prod_nodePathVal_eq_leafProb {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) :
    ∀ {T : SupportPartitionTree n K} {fixed : Finset (Fin n)}, T.PathDistinctFrom fixed →
      ∀ (l : SupportLeaf T),
        ∏ j ∈ nodePathFixed l.toNode, p j (nodePathVal l.toNode j) = leafProb p T l
  | .leaf, _, _, .here => by simp [nodePathFixed]
  | .branch i c, fixed, hT, .child κ l => by
    rw [SupportPartitionTree.pathDistinctFrom_branch] at hT
    have hiNot : i ∉ nodePathFixed l.toNode := by
      rw [nodePathFixed_toNode]
      intro hMem
      exact pathDistinctFrom_child (hT.2 κ) l i hMem (Finset.mem_insert_self i fixed)
    have ih := prod_nodePathVal_eq_leafProb p (hT.2 κ) l
    simp only [SupportLeaf.toNode_child, nodePathFixed, nodePathVal, Finset.prod_insert hiNot,
      Function.update_self, leafProb_branch]
    have hCongr :
        ∏ j ∈ nodePathFixed l.toNode, p j (Function.update (nodePathVal l.toNode) i κ j) =
          ∏ j ∈ nodePathFixed l.toNode, p j (nodePathVal l.toNode j) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hne : j ≠ i := fun hEq ↦ hiNot (hEq ▸ hj)
        rw [Function.update_of_ne hne]
    rw [hCongr, ih]

/-- For a path-distinct tree `T`, `leafProb p T l` equals the sum of product weights over
`leafCell T l`. -/
theorem leafProb_eq_sum_leafCell {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, IsProbWeights (p i)) {T : SupportPartitionTree n K} (hT : T.IsPathDistinct)
    (l : SupportLeaf T) :
    leafProb p T l = ∑ ξ ∈ leafCell T l, prodProbWeights p ξ := by
  rw [leafCell_eq_filter_path hT l,
    sum_prodProbWeights_filter_eq (fun i ↦ (hp i).sum_eq_one) (nodePathFixed l.toNode)
      (nodePathVal l.toNode),
    prod_nodePathVal_eq_leafProb p hT l]

/-- Conditional expectation vector `leafCondExp p T l : Fin n → ℝ`: equals `(κ : ℝ)` at
coordinates split to `κ` along the path to `l`, and `prodExpectation p j` at unsplit coordinates.
-/
def leafCondExp {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) :
    (T : SupportPartitionTree n K) → SupportLeaf T → Fin n → ℝ
  | .leaf, .here => prodExpectation p
  | .branch i c, .child κ l => Function.update (leafCondExp p (c κ) l) i (κ : ℝ)

lemma leafCondExp_def {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    (T : SupportPartitionTree n K) (l : SupportLeaf T) :
    leafCondExp p T l = match T, l with
      | .leaf, .here => prodExpectation p
      | .branch i c, .child κ l => Function.update (leafCondExp p (c κ) l) i (κ : ℝ) := by
  cases l <;> rfl

@[simp, grind =] lemma leafCondExp_leaf {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) :
    leafCondExp p (.leaf : SupportPartitionTree n K) .here = prodExpectation p := rfl

@[simp, grind =] lemma leafCondExp_branch {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    {i : Fin n} {c : Fin (K + 1) → SupportPartitionTree n K} (κ : Fin (K + 1))
    (l : SupportLeaf (c κ)) :
    leafCondExp p (.branch i c) (.child κ l) =
      Function.update (leafCondExp p (c κ) l) i (κ : ℝ) := rfl

/-- Every leaf conditional expectation lies in the convex hypercube `supportBox n K`. -/
theorem leafCondExp_mem_box {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, IsProbWeights (p i)) {T : SupportPartitionTree n K} (l : SupportLeaf T) :
    leafCondExp p T l ∈ supportBox n K := by
  induction T with
  | leaf =>
    cases l
    exact prodExpectation_mem_box hp
  | branch i c ih =>
    cases l with
    | child κ l' =>
      intro j
      rw [leafCondExp_branch]
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.le_of_lt_succ κ.isLt)⟩
      · rw [Function.update_of_ne hji]
        exact ih κ l' j

private lemma leafCondExp_eq_ite_path {n K : ℕ} :
    ∀ {T : SupportPartitionTree n K} {fixed : Finset (Fin n)}, T.PathDistinctFrom fixed →
      ∀ (p : Fin n → Fin (K + 1) → ℝ) (l : SupportLeaf T) (j : Fin n),
        leafCondExp p T l j =
          if j ∈ nodePathFixed l.toNode then (nodePathVal l.toNode j : ℝ)
          else prodExpectation p j
  | .leaf, _, _, p, .here, j => by simp [nodePathFixed]
  | .branch i c, fixed, hT, p, .child κ l, j => by
    rw [SupportPartitionTree.pathDistinctFrom_branch] at hT
    have ih := leafCondExp_eq_ite_path (hT.2 κ) p l j
    simp only [leafCondExp_branch, SupportLeaf.toNode_child, nodePathFixed, Finset.mem_insert,
      nodePathVal]
    by_cases hji : j = i
    · subst hji
      simp [Function.update_self]
    · simp only [Function.update_of_ne hji, ih, hji, false_or]

/-- Product-moment cell identity: `leafProb p T l • leafCondExp p T l` equals the weighted sum
`∑ ξ ∈ leafCell T l, prodProbWeights p ξ • (fun i ↦ (ξ i : ℝ))` for any path-distinct tree `T`.
-/
theorem leafProb_smul_leafCondExp_eq_sum_cell {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, IsProbWeights (p i)) {T : SupportPartitionTree n K} (hT : T.IsPathDistinct)
    (l : SupportLeaf T) :
    leafProb p T l • leafCondExp p T l =
      ∑ ξ ∈ leafCell T l, prodProbWeights p ξ • (fun i : Fin n ↦ (ξ i : ℝ)) := by
  ext m
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [leafCell_eq_filter_path hT l, leafCondExp_eq_ite_path hT p l m,
    ← prod_nodePathVal_eq_leafProb p hT l]
  by_cases hm : m ∈ nodePathFixed l.toNode
  · simp only [hm, ↓reduceIte]
    have hConst :
        ∑ ξ ∈ Finset.univ.filter
              (fun ξ : Fin n → Fin (K + 1) ↦
                ∀ j ∈ nodePathFixed l.toNode, ξ j = nodePathVal l.toNode j),
            prodProbWeights p ξ * (ξ m : ℝ) =
          ∑ ξ ∈ Finset.univ.filter
              (fun ξ : Fin n → Fin (K + 1) ↦
                ∀ j ∈ nodePathFixed l.toNode, ξ j = nodePathVal l.toNode j),
            prodProbWeights p ξ * (nodePathVal l.toNode m : ℝ) := by
      refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
      rw [Finset.mem_filter] at hξ
      rw [hξ.2 m hm]
    rw [hConst, ← Finset.sum_mul,
      sum_prodProbWeights_filter_eq (fun i ↦ (hp i).sum_eq_one) (nodePathFixed l.toNode)
        (nodePathVal l.toNode),
      mul_comm]
  · simp only [hm, ↓reduceIte]
    exact (sum_prodWeights_mul_coord (fun i ↦ (hp i).sum_eq_one) (nodePathFixed l.toNode)
      (nodePathVal l.toNode) m hm).symm

end LeafProbAndCondExp

/-! ### 2. Partition-tree lower and upper bounds, Jensen inequality, and monotonicity -/

section TreeBounds

/-- Partition-tree lower bound `∑ l : SupportLeaf T, leafProb p T l * Θ (leafCondExp p T l)`. -/
def partitionTreeLowerBound {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) (Θ : (Fin n → ℝ) → ℝ)
    (T : SupportPartitionTree n K) : ℝ :=
  ∑ l : SupportLeaf T, leafProb p T l * Θ (leafCondExp p T l)

lemma partitionTreeLowerBound_def {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) (Θ : (Fin n → ℝ) → ℝ)
    (T : SupportPartitionTree n K) :
    partitionTreeLowerBound p Θ T =
      ∑ l : SupportLeaf T, leafProb p T l * Θ (leafCondExp p T l) := rfl

@[simp, grind =] lemma partitionTreeLowerBound_apply {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) (T : SupportPartitionTree n K) :
    partitionTreeLowerBound p Θ T =
      ∑ l : SupportLeaf T, leafProb p T l * Θ (leafCondExp p T l) := rfl

/-- Dual partition-tree upper bound (for concave `Θtilde`), sharing the leaf-expectation weighted
sum. -/
def partitionTreeUpperBound {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) (Θtilde : (Fin n → ℝ) → ℝ)
    (T : SupportPartitionTree n K) : ℝ :=
  partitionTreeLowerBound p Θtilde T

lemma partitionTreeUpperBound_def {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    (Θtilde : (Fin n → ℝ) → ℝ) (T : SupportPartitionTree n K) :
    partitionTreeUpperBound p Θtilde T = partitionTreeLowerBound p Θtilde T := rfl

@[simp, grind =] lemma partitionTreeUpperBound_apply {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    (Θtilde : (Fin n → ℝ) → ℝ) (T : SupportPartitionTree n K) :
    partitionTreeUpperBound p Θtilde T =
      ∑ l : SupportLeaf T, leafProb p T l * Θtilde (leafCondExp p T l) := rfl

/-- Branching identity when evaluating the updated conditional expectation through `Θ`. -/
theorem partitionTreeLowerBound_branch {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) (i : Fin n) (c : Fin (K + 1) → SupportPartitionTree n K) :
    partitionTreeLowerBound p Θ (.branch i c) =
      ∑ κ : Fin (K + 1),
        p i κ * ∑ l : SupportLeaf (c κ),
          leafProb p (c κ) l * Θ (Function.update (leafCondExp p (c κ) l) i (κ : ℝ)) := by
  rw [partitionTreeLowerBound_apply, sum_supportLeaf_branch]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [leafProb_branch, leafCondExp_branch, mul_assoc]

/-- Root-tree identity: `partitionTreeLowerBound p Θ .leaf = Θ (prodExpectation p)`. -/
theorem partitionTreeLowerBound_root {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    (Θ : (Fin n → ℝ) → ℝ) :
    partitionTreeLowerBound p Θ .leaf = Θ (prodExpectation p) := by
  rw [partitionTreeLowerBound_apply, sum_supportLeaf_leaf, leafProb_leaf, one_mul, leafCondExp_leaf]

private lemma mem_leafCell_of_leafCondExp_eq_aux {n K : ℕ} :
    ∀ {T : SupportPartitionTree n K} {fixed : Finset (Fin n)}, T.PathDistinctFrom fixed →
      ∀ (p : Fin n → Fin (K + 1) → ℝ) (l : SupportLeaf T) (ξ : Fin n → Fin (K + 1)),
        ξ ∈ leafCell T l → ∀ j ∈ nodePathFixed l.toNode,
          leafCondExp p T l j = (ξ j : ℝ)
  | .leaf, _, _, p, .here, ξ, _, j, hj => by simp [nodePathFixed] at hj
  | .branch i c, fixed, hT, p, .child κ l, ξ, hξ, j, hj => by
    rw [SupportPartitionTree.pathDistinctFrom_branch] at hT
    rw [leafCell_branch, Finset.mem_filter] at hξ
    rw [SupportLeaf.toNode_child, nodePathFixed, Finset.mem_insert] at hj
    rw [leafCondExp_branch]
    rcases hj with rfl | hj'
    · rw [Function.update_self, hξ.2]
    · have hiNot : i ∉ nodePathFixed l.toNode := by
        rw [nodePathFixed_toNode]
        intro hMem
        exact pathDistinctFrom_child (hT.2 κ) l i hMem (Finset.mem_insert_self i fixed)
      have hne : j ≠ i := fun hEq ↦ hiNot (hEq ▸ hj')
      rw [Function.update_of_ne hne]
      exact mem_leafCell_of_leafCondExp_eq_aux (hT.2 κ) p l ξ hξ.1 j hj'

/-- Full-tree identity: `partitionTreeLowerBound p Θ (fullTree n K)` equals the full grid
expectation `∑ ξ, prodProbWeights p ξ * Θ (fun i ↦ (ξ i : ℝ))`. -/
theorem partitionTreeLowerBound_fullTree {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, IsProbWeights (p i)) (Θ : (Fin n → ℝ) → ℝ) :
    partitionTreeLowerBound p Θ (fullTree n K) =
      ∑ ξ : Fin n → Fin (K + 1), prodProbWeights p ξ * Θ (fun i : Fin n ↦ (ξ i : ℝ)) := by
  rw [partitionTreeLowerBound_apply]
  have hT : (fullTree n K).IsPathDistinct := isPathDistinct_fullTree n K
  have hTerm :
      ∀ l : SupportLeaf (fullTree n K),
        leafProb p (fullTree n K) l * Θ (leafCondExp p (fullTree n K) l) =
          prodProbWeights p (fullTreeLeafEquiv n K l) *
            Θ (fun i : Fin n ↦ ((fullTreeLeafEquiv n K l) i : ℝ)) := by
    intro l
    have hProb : leafProb p (fullTree n K) l = prodProbWeights p (fullTreeLeafEquiv n K l) := by
      rw [leafProb_eq_sum_leafCell hp hT l, leafCell_fullTreeLeafEquiv, Finset.sum_singleton]
    have hMem : fullTreeLeafEquiv n K l ∈ leafCell (fullTree n K) l := by
      rw [leafCell_fullTreeLeafEquiv]
      exact Finset.mem_singleton_self _
    have hExp : leafCondExp p (fullTree n K) l =
        fun i : Fin n ↦ ((fullTreeLeafEquiv n K l) i : ℝ) := by
      ext j
      have hj : j ∈ nodePathFixed l.toNode := by
        rw [nodePathFixed_toNode]
        have hl : SupportLeaf (fullTree n K) = SupportLeaf (fullTreeSuffix n K n) := by
          rw [fullTree_def]
        exact fixedCoords_fullTreeSuffix n le_rfl (cast (congrArg SupportLeaf (fullTree_def n K)) l)
          j (by simp)
      exact mem_leafCell_of_leafCondExp_eq_aux hT p l (fullTreeLeafEquiv n K l) hMem j hj
    rw [hProb, hExp]
  rw [Finset.sum_congr rfl (fun l _ ↦ hTerm l)]
  exact Fintype.sum_equiv (fullTreeLeafEquiv n K) _
    (fun ξ ↦ prodProbWeights p ξ * Θ (fun i : Fin n ↦ (ξ i : ℝ))) (fun _ ↦ rfl)

private lemma leafCondExp_sub_cell_jensen {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, IsProbWeights (p i)) {T : SupportPartitionTree n K} (hT : T.IsPathDistinct)
    {Θ : (Fin n → ℝ) → ℝ} (hΘ : ConvexOn ℝ (supportBox n K) Θ) (l : SupportLeaf T) :
    leafProb p T l * Θ (leafCondExp p T l) ≤
      ∑ ξ ∈ leafCell T l, prodProbWeights p ξ * Θ (fun i : Fin n ↦ (ξ i : ℝ)) := by
  have hPosNonneg : ∀ ξ ∈ leafCell T l, 0 ≤ prodProbWeights p ξ := fun ξ _ ↦
    prodProbWeights_nonneg (fun i ↦ (hp i).nonneg) ξ
  rcases eq_or_ne (leafProb p T l) 0 with h0 | hNe
  · have hSum0 : ∑ ξ ∈ leafCell T l, prodProbWeights p ξ = 0 := by
      rw [← leafProb_eq_sum_leafCell hp hT l, h0]
    have hAll0 : ∀ ξ ∈ leafCell T l, prodProbWeights p ξ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hPosNonneg).mp hSum0
    rw [h0, zero_mul, Finset.sum_eq_zero]
    intro ξ hξ
    rw [hAll0 ξ hξ, zero_mul]
  · have hPPos : 0 < leafProb p T l :=
      lt_of_le_of_ne (leafProb_nonneg (fun i ↦ (hp i).nonneg) l) (Ne.symm hNe)
    let w : (Fin n → Fin (K + 1)) → ℝ := fun ξ ↦ (leafProb p T l)⁻¹ * prodProbWeights p ξ
    have hwNonneg : ∀ ξ ∈ leafCell T l, 0 ≤ w ξ := fun ξ hξ ↦
      mul_nonneg (inv_nonneg.mpr hPPos.le) (hPosNonneg ξ hξ)
    have hwSum : ∑ ξ ∈ leafCell T l, w ξ = 1 := by
      simp only [w, ← Finset.mul_sum, ← leafProb_eq_sum_leafCell hp hT l, inv_mul_cancel₀ hNe]
    have hMean :
        ∑ ξ ∈ leafCell T l, w ξ • (fun i : Fin n ↦ (ξ i : ℝ)) = leafCondExp p T l := by
      simp only [w]
      have hFactor :
          ∑ ξ ∈ leafCell T l, ((leafProb p T l)⁻¹ * prodProbWeights p ξ) •
              (fun i : Fin n ↦ (ξ i : ℝ)) =
            (leafProb p T l)⁻¹ •
              ∑ ξ ∈ leafCell T l, prodProbWeights p ξ • (fun i : Fin n ↦ (ξ i : ℝ)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        rw [smul_smul]
      rw [hFactor, ← leafProb_smul_leafCondExp_eq_sum_cell hp hT l, smul_smul,
        inv_mul_cancel₀ hNe, one_smul]
    have hJensen := hΘ.map_sum_le hwNonneg hwSum (fun ξ _ ↦ gridPoint_mem_supportBox ξ)
    rw [hMean] at hJensen
    have hScaled := mul_le_mul_of_nonneg_left hJensen hPPos.le
    have hRhs :
        leafProb p T l * ∑ ξ ∈ leafCell T l, w ξ • Θ (fun i : Fin n ↦ (ξ i : ℝ)) =
          ∑ ξ ∈ leafCell T l, prodProbWeights p ξ * Θ (fun i : Fin n ↦ (ξ i : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ ↦ ?_
      simp only [w, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hNe, one_mul]
    exact hScaled.trans_eq hRhs

/-- **Partition-tree Jensen lower bound**: for product probability weights `p`, path-distinct tree
`T`, and `Θ` convex on `supportBox n K`,
`partitionTreeLowerBound p Θ T ≤ ∑ ξ, prodProbWeights p ξ * Θ (fun i ↦ (ξ i : ℝ))`. -/
theorem partitionTreeLowerBound_le_expectation {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, IsProbWeights (p i)) {T : SupportPartitionTree n K}
    (hT : T.IsPathDistinct) {Θ : (Fin n → ℝ) → ℝ} (hΘ : ConvexOn ℝ (supportBox n K) Θ) :
    partitionTreeLowerBound p Θ T ≤
      ∑ ξ : Fin n → Fin (K + 1), prodProbWeights p ξ * Θ (fun i : Fin n ↦ (ξ i : ℝ)) := by
  have hPart := isScenarioPartition_leafCell hT
  rw [partitionTreeLowerBound_apply,
    ← hPart.sum_eq_sum (fun ξ ↦ prodProbWeights p ξ * Θ (fun i : Fin n ↦ (ξ i : ℝ)))]
  exact Finset.sum_le_sum fun l _ ↦ leafCondExp_sub_cell_jensen hp hT hΘ l

/-- **Refinement monotonicity**: if `T.Refines T'` with `T'` path-distinct and `Θ` convex on
`supportBox n K`, then `partitionTreeLowerBound p Θ T ≤ partitionTreeLowerBound p Θ T'`. -/
theorem partitionTreeLowerBound_mono_refines {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, IsProbWeights (p i)) {T T' : SupportPartitionTree n K}
    (hT' : T'.IsPathDistinct) (hRef : T.Refines T') {Θ : (Fin n → ℝ) → ℝ}
    (hΘ : ConvexOn ℝ (supportBox n K) Θ) :
    partitionTreeLowerBound p Θ T ≤ partitionTreeLowerBound p Θ T' := by
  classical
  have hT : T.IsPathDistinct := hT'.of_refines hRef
  have hPartT := isScenarioPartition_leafCell hT
  have hPartT' := isScenarioPartition_leafCell hT'
  have hPartRef := refinesPartition_of_refines hRef
  let σ : SupportLeaf T' → SupportLeaf T := hPartT'.refinementMap hPartT hPartRef
  have hSub : ∀ l' : SupportLeaf T', leafCell T' l' ⊆ leafCell T (σ l') :=
    (hPartT'.refinementMap_spec hPartT hPartRef).2
  rw [partitionTreeLowerBound_apply, partitionTreeLowerBound_apply,
    ← Finset.sum_fiberwise (Finset.univ : Finset (SupportLeaf T')) σ
      (fun l' ↦ leafProb p T' l' * Θ (leafCondExp p T' l'))]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  let fib := Finset.univ.filter (fun l' : SupportLeaf T' ↦ σ l' = l)
  have hProbFiber : ∑ l' ∈ fib, leafProb p T' l' = leafProb p T l := by
    have hCongr :
        ∑ l' ∈ fib, leafProb p T' l' =
          ∑ l' ∈ fib, ∑ ξ ∈ leafCell T' l', prodProbWeights p ξ :=
      Finset.sum_congr rfl fun l' _ ↦ leafProb_eq_sum_leafCell hp hT' l'
    rw [hCongr, hPartT'.sum_fiber_eq hPartT hSub l (prodProbWeights p),
      leafProb_eq_sum_leafCell hp hT l]
  have hExpFiber :
      ∑ l' ∈ fib, leafProb p T' l' • leafCondExp p T' l' =
        leafProb p T l • leafCondExp p T l := by
    have hCongr :
        ∑ l' ∈ fib, leafProb p T' l' • leafCondExp p T' l' =
          ∑ l' ∈ fib, ∑ ξ ∈ leafCell T' l', prodProbWeights p ξ • (fun i : Fin n ↦ (ξ i : ℝ)) :=
      Finset.sum_congr rfl fun l' _ ↦ leafProb_smul_leafCondExp_eq_sum_cell hp hT' l'
    rw [hCongr, hPartT'.sum_fiber_eq hPartT hSub l
        (fun ξ ↦ prodProbWeights p ξ • (fun i : Fin n ↦ (ξ i : ℝ))),
      leafProb_smul_leafCondExp_eq_sum_cell hp hT l]
  rcases eq_or_ne (leafProb p T l) 0 with h0 | hNe
  · have hAll0 : ∀ l' ∈ fib, leafProb p T' l' = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun l' _ ↦
        leafProb_nonneg (fun i ↦ (hp i).nonneg) l')).mp (hProbFiber.trans h0)
    rw [h0, zero_mul, Finset.sum_eq_zero]
    intro l' hl'
    rw [hAll0 l' hl', zero_mul]
  · have hPPos : 0 < leafProb p T l :=
      lt_of_le_of_ne (leafProb_nonneg (fun i ↦ (hp i).nonneg) l) (Ne.symm hNe)
    let w : SupportLeaf T' → ℝ := fun l' ↦ (leafProb p T l)⁻¹ * leafProb p T' l'
    have hwNonneg : ∀ l' ∈ fib, 0 ≤ w l' := fun l' _ ↦
      mul_nonneg (inv_nonneg.mpr hPPos.le) (leafProb_nonneg (fun i ↦ (hp i).nonneg) l')
    have hwSum : ∑ l' ∈ fib, w l' = 1 := by
      simp only [w, ← Finset.mul_sum, hProbFiber, inv_mul_cancel₀ hNe]
    have hMean : ∑ l' ∈ fib, w l' • leafCondExp p T' l' = leafCondExp p T l := by
      simp only [w]
      have hFactor :
          ∑ l' ∈ fib, ((leafProb p T l)⁻¹ * leafProb p T' l') • leafCondExp p T' l' =
            (leafProb p T l)⁻¹ • ∑ l' ∈ fib, leafProb p T' l' • leafCondExp p T' l' := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        rw [smul_smul]
      rw [hFactor, hExpFiber, smul_smul, inv_mul_cancel₀ hNe, one_smul]
    have hJensen := hΘ.map_sum_le hwNonneg hwSum (fun l' _ ↦ leafCondExp_mem_box hp l')
    rw [hMean] at hJensen
    have hScaled := mul_le_mul_of_nonneg_left hJensen hPPos.le
    have hRhs :
        leafProb p T l * ∑ l' ∈ fib, w l' • Θ (leafCondExp p T' l') =
          ∑ l' ∈ fib, leafProb p T' l' * Θ (leafCondExp p T' l') := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l' _ ↦ ?_
      simp only [w, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hNe, one_mul]
    exact hScaled.trans_eq hRhs

/-- **Dual concave upper bound**: if `Θtilde` is concave on `supportBox n K` and dominates `Θ` on
grid points, then
`∑ ξ, prodProbWeights p ξ * Θ (fun i ↦ (ξ i : ℝ)) ≤ partitionTreeUpperBound p Θtilde T`. -/
theorem expectation_le_partitionTreeUpperBound {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, IsProbWeights (p i)) {T : SupportPartitionTree n K}
    (hT : T.IsPathDistinct) {Θ Θtilde : (Fin n → ℝ) → ℝ}
    (hΘtilde : ConcaveOn ℝ (supportBox n K) Θtilde)
    (hDom : ∀ ξ : Fin n → Fin (K + 1),
      Θ (fun i : Fin n ↦ (ξ i : ℝ)) ≤ Θtilde (fun i : Fin n ↦ (ξ i : ℝ))) :
    ∑ ξ : Fin n → Fin (K + 1), prodProbWeights p ξ * Θ (fun i : Fin n ↦ (ξ i : ℝ)) ≤
      partitionTreeUpperBound p Θtilde T := by
  have hNegConv : ConvexOn ℝ (supportBox n K) (-Θtilde) := hΘtilde.neg
  have hBound := partitionTreeLowerBound_le_expectation hp hT hNegConv
  have hNegLb : partitionTreeLowerBound p (-Θtilde) T = -partitionTreeUpperBound p Θtilde T := by
    simp [partitionTreeUpperBound_apply, partitionTreeLowerBound_apply, Finset.sum_neg_distrib]
  have hNegExp :
      ∑ ξ : Fin n → Fin (K + 1), prodProbWeights p ξ * (-Θtilde) (fun i : Fin n ↦ (ξ i : ℝ)) =
        -∑ ξ : Fin n → Fin (K + 1), prodProbWeights p ξ * Θtilde (fun i : Fin n ↦ (ξ i : ℝ)) := by
    simp [Finset.sum_neg_distrib]
  have hDomExp :
      ∑ ξ : Fin n → Fin (K + 1), prodProbWeights p ξ * Θ (fun i : Fin n ↦ (ξ i : ℝ)) ≤
        ∑ ξ : Fin n → Fin (K + 1), prodProbWeights p ξ * Θtilde (fun i : Fin n ↦ (ξ i : ℝ)) :=
    Finset.sum_le_sum fun ξ _ ↦
      mul_le_mul_of_nonneg_left (hDom ξ) (prodProbWeights_nonneg (fun i ↦ (hp i).nonneg) ξ)
  linarith

/-- **Refinement antitonicity for concave upper bounds**: under `T.Refines T'`,
`partitionTreeUpperBound p Θtilde T' ≤ partitionTreeUpperBound p Θtilde T`. -/
theorem partitionTreeUpperBound_antitone_refines {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, IsProbWeights (p i)) {T T' : SupportPartitionTree n K}
    (hT' : T'.IsPathDistinct) (hRef : T.Refines T') {Θtilde : (Fin n → ℝ) → ℝ}
    (hΘtilde : ConcaveOn ℝ (supportBox n K) Θtilde) :
    partitionTreeUpperBound p Θtilde T' ≤ partitionTreeUpperBound p Θtilde T := by
  have hBound := partitionTreeLowerBound_mono_refines hp hT' hRef hΘtilde.neg
  simp only [partitionTreeUpperBound_apply, partitionTreeLowerBound_apply, Pi.neg_apply,
    mul_neg, Finset.sum_neg_distrib] at hBound ⊢
  linarith

end TreeBounds

/-! ### 3. Two-dimensional binary witness of strict support-refinement tightening -/

section Witnesses

private lemma convexOn_diffSq :
    ConvexOn ℝ (supportBox 2 1) (fun z : Fin 2 → ℝ ↦ (z 0 - z 1) ^ 2) := by
  refine ⟨convex_supportBox 2 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hDiff :
      a * (x 0 - x 1) ^ 2 + b * (y 0 - y 1) ^ 2 -
          ((a * x 0 + b * y 0) - (a * x 1 + b * y 1)) ^ 2 =
        a * b * ((x 0 - x 1) - (y 0 - y 1)) ^ 2 := by
    rw [← one_mul (a * (x 0 - x 1) ^ 2 + b * (y 0 - y 1) ^ 2), ← hab]
    ring
  nlinarith [mul_nonneg ha hb, sq_nonneg ((x 0 - x 1) - (y 0 - y 1))]

/-- Concrete `n = 2`, `K = 1` witness with uniform product marginals `p i κ = 1 / 2` and convex
`Θ z = (z 0 - z 1) ^ 2`, realizing strict tightening across the refinement chain
`rootTree 2 1 ⪯ branch0 ⪯ fullTree 2 1`:
`partitionTreeLowerBound p Θ (rootTree 2 1) = 0 < 1 / 4 < 1 / 2`. -/
theorem exists_strict_supportPartitionTree_chain :
    let p : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let Θ : (Fin 2 → ℝ) → ℝ := fun z ↦ (z 0 - z 1) ^ 2
    let branch0 : SupportPartitionTree 2 1 := .branch 0 (fun _ ↦ .leaf)
    (∀ i : Fin 2, IsProbWeights (p i)) ∧
      ConvexOn ℝ (supportBox 2 1) Θ ∧
      (rootTree 2 1).IsPathDistinct ∧
      branch0.IsPathDistinct ∧
      (fullTree 2 1).IsPathDistinct ∧
      (rootTree 2 1).Refines branch0 ∧
      branch0.Refines (fullTree 2 1) ∧
      partitionTreeLowerBound p Θ (rootTree 2 1) = 0 ∧
      partitionTreeLowerBound p Θ branch0 = 1 / 4 ∧
      partitionTreeLowerBound p Θ (fullTree 2 1) = 1 / 2 ∧
      partitionTreeLowerBound p Θ (rootTree 2 1) < partitionTreeLowerBound p Θ branch0 ∧
      partitionTreeLowerBound p Θ branch0 < partitionTreeLowerBound p Θ (fullTree 2 1) := by
  intro p Θ branch0
  have hp : ∀ i : Fin 2, IsProbWeights (p i) := fun _ ↦
    ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num [p]⟩
  have hΘ : ConvexOn ℝ (supportBox 2 1) Θ := convexOn_diffSq
  have hExp : prodExpectation p = fun _ ↦ 1 / 2 := by
    ext i
    rw [prodExpectation_apply, Fin.sum_univ_two]
    norm_num [p]
  have hRootVal : partitionTreeLowerBound p Θ (rootTree 2 1) = 0 := by
    rw [rootTree_eq, partitionTreeLowerBound_root, hExp]
    norm_num [Θ]
  have hBranchDistinct : branch0.IsPathDistinct := by
    rw [SupportPartitionTree.isPathDistinct_branch]
    intro κ
    exact .leaf {0}
  have hBranchVal : partitionTreeLowerBound p Θ branch0 = 1 / 4 := by
    rw [partitionTreeLowerBound_branch, Fin.sum_univ_two]
    have hLeafSum : ∀ κ : Fin 2,
        ∑ l : SupportLeaf .leaf,
            leafProb p .leaf l * Θ (Function.update (leafCondExp p .leaf l) 0 (κ : ℝ)) =
          ((κ : ℝ) - 1 / 2) ^ 2 := fun κ ↦ by
      rw [sum_supportLeaf_leaf, leafProb_leaf, one_mul, leafCondExp_leaf, hExp]
      simp [Θ, Function.update_self]
    rw [hLeafSum 0, hLeafSum 1]
    norm_num [p]
  have hFullVal : partitionTreeLowerBound p Θ (fullTree 2 1) = 1 / 2 := by
    rw [partitionTreeLowerBound_fullTree hp Θ]
    have hProd : ∀ ξ : Fin 2 → Fin 2, prodProbWeights p ξ = 1 / 4 := fun ξ ↦ by
      rw [prodProbWeights_apply, Fin.prod_univ_two]
      norm_num [p]
    simp only [hProd, ← Finset.mul_sum]
    have hSumGrid :
        ∑ ξ : Fin 2 → Fin 2, Θ (fun i ↦ (ξ i : ℝ)) =
          ∑ ξ₀ : Fin 2, ∑ ξ₁ : Fin 2, ((ξ₀ : ℝ) - (ξ₁ : ℝ)) ^ 2 := by
      let hPair : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
        { toFun := fun ξ ↦ (ξ 0, ξ 1)
          invFun := fun q i ↦ if i = 0 then q.1 else q.2
          left_inv := fun ξ ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun q ↦ by ext <;> rfl }
      have hCongr :
          ∀ ξ : Fin 2 → Fin 2, Θ (fun i ↦ (ξ i : ℝ)) = ((hPair ξ).1 : ℝ) ^ 2 -
            2 * ((hPair ξ).1 : ℝ) * ((hPair ξ).2 : ℝ) + ((hPair ξ).2 : ℝ) ^ 2 := by
        intro ξ
        simp only [Θ, hPair, Equiv.coe_fn_mk]
        ring
      have hCongr2 :
          ∀ q : Fin 2 × Fin 2,
            ((q.1 : ℝ) ^ 2 - 2 * (q.1 : ℝ) * (q.2 : ℝ) + (q.2 : ℝ) ^ 2) =
              ((q.1 : ℝ) - (q.2 : ℝ)) ^ 2 := fun q ↦ by ring
      rw [Finset.sum_congr rfl (fun ξ _ ↦ hCongr ξ), Fintype.sum_equiv hPair _
        (fun q ↦ (q.1 : ℝ) ^ 2 - 2 * (q.1 : ℝ) * (q.2 : ℝ) + (q.2 : ℝ) ^ 2) (fun _ ↦ rfl)]
      rw [Finset.sum_congr rfl (fun q _ ↦ hCongr2 q), Fintype.sum_prod_type]
    rw [hSumGrid, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  have hRefBranchFull : branch0.Refines (fullTree 2 1) := by
    rw [fullTree_def, fullTreeSuffix_succ_eq (n := 2) (m := 1) le_rfl]
    exact .branch 0 _ _ fun _ ↦ .leaf _
  refine ⟨hp, hΘ, SupportPartitionTree.isPathDistinct_leaf 2 1, hBranchDistinct,
    isPathDistinct_fullTree 2 1, .leaf branch0, hRefBranchFull, hRootVal, hBranchVal, hFullVal,
    ?_, ?_⟩
  · linarith
  · linarith

end Witnesses

end Optimization
