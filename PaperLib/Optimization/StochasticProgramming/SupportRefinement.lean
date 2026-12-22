module

public import PaperLib.Optimization.StochasticProgramming.ScenarioGrouping

import Mathlib.Tactic.Positivity

/-!
# Product-Space Support Partition Trees and Scenario Cells

Reusable optimization infrastructure over `ℝ` for hierarchical product-grid partitions
`Fin n → Fin (K + 1)` embedded in the convex hypercube `supportBox n K ⊆ Fin n → ℝ`:

1. **Product probability weights and marginal expectations (`Optimization.prodProbWeights`,
   `Optimization.prodExpectation`, `Optimization.supportBox`)**: product laws
   `ξ ↦ ∏ i : Fin n, p i (ξ i)`, probability-weight closure `isProbWeights_prodProbWeights`,
   marginal expectation identity `scenarioExpectation_prodProbWeights`, and hypercube convexity and
   membership `prodExpectation_mem_box`.
2. **Product-space partition trees and refinement (`Optimization.SupportPartitionTree`,
   `Optimization.SupportLeaf`, `Optimization.SupportNode`, `Optimization.leafCell`,
   `Optimization.fullTree`): inductive `(K + 1)`-ary coordinate-splitting trees with path
   distinctness `SupportPartitionTree.PathDistinctFrom` / `SupportPartitionTree.IsPathDistinct`,
   finite leaf and node indices with canonical embedding `SupportLeaf.toNode`, leaf splitting
   `refineLeaf`, structural refinement partial order `SupportPartitionTree.Refines`,
   product-cylinder leaf cells forming a scenario partition `isScenarioPartition_leafCell`,
   refinement fiber equivalence `refinesPartition_of_refines`, and full-tree bijection
   `fullTreeLeafEquiv`.
3. **Distinctness witnesses
   (`Optimization.exists_pathDistinct_and_repeated_supportPartitionTree`)**: positive and negative
   `n = 2, K = 1` witnesses distinguishing distinct-coordinate paths from repeated-coordinate
   paths.

## Main declarations

- **Product laws & support box**: `supportBox`, `supportBox_def`, `mem_supportBox_iff`,
  `convex_supportBox`, `gridPoint_mem_supportBox`, `prodProbWeights`, `prodProbWeights_def`,
  `prodProbWeights_apply`, `prodProbWeights_nonneg`, `sum_prodProbWeights_eq_one`,
  `isProbWeights_prodProbWeights`, `prodExpectation`, `prodExpectation_def`,
  `prodExpectation_apply`, `scenarioExpectation_prodProbWeights`, `prodExpectation_mem_box`.
- **Partition trees, leaves, nodes & cells**: `SupportPartitionTree`,
  `SupportPartitionTree.PathDistinctFrom`, `SupportPartitionTree.IsPathDistinct`,
  `SupportPartitionTree.isPathDistinct_def`, `SupportPartitionTree.isPathDistinct_iff`,
  `SupportPartitionTree.pathDistinctFrom_leaf`, `SupportPartitionTree.pathDistinctFrom_branch`,
  `SupportPartitionTree.isPathDistinct_leaf`, `SupportPartitionTree.isPathDistinct_branch`,
  `SupportLeaf`, `SupportNode`, `supportLeafEquivOption`, `supportNodeEquivSum`,
  `SupportLeaf.toNode`, `SupportLeaf.toNode_here`, `SupportLeaf.toNode_child`,
  `SupportLeaf.toNode_injective`, `SupportPartitionTree.refineLeaf`,
  `SupportPartitionTree.refineLeaf_leaf`, `SupportPartitionTree.refineLeaf_branch`,
  `SupportLeaf.fixedCoords`, `SupportLeaf.fixedCoords_here`, `SupportLeaf.fixedCoords_child`,
  `SupportPartitionTree.isPathDistinct_refineLeaf`, `SupportPartitionTree.Refines`,
  `SupportPartitionTree.Refines.refl`, `SupportPartitionTree.Refines.trans`,
  `SupportPartitionTree.refines_refineLeaf`, `SupportPartitionTree.IsPathDistinct.of_refines`,
  `leafCell`, `leafCell_def`, `leafCell_leaf`, `leafCell_branch`, `isScenarioPartition_leafCell`,
  `refinesPartition_of_refines`, `rootTree`, `rootTree_def`, `rootTree_eq`, `fullTreeSuffix`,
  `fullTree`, `fullTree_def`, `isPathDistinct_fullTree`, `castLeaf`, `castLeaf_def`,
  `castLeaf_apply`, `castLeaf_symm_apply`, `fullTreeSuffixEquiv`, `fullTreeLeafEquiv`,
  `leafCell_fullTreeLeafEquiv`, `exists_pathDistinct_and_repeated_supportPartitionTree`.

## References

* Hugh Medal, Samuel Affar, *A Successive Refinement for Solving Stochastic Programs with
  Decision-Dependent Random Capacities*, arXiv:2409.08403 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Optimization

/-! ### 1. Product probability laws and marginal expectations on grid boxes -/

section ProductProbability

/-- The closed hypercube `[0, K]^n` in `Fin n → ℝ` containing the discrete grid
`Fin n → Fin (K + 1)`. -/
def supportBox (n K : ℕ) : Set (Fin n → ℝ) :=
  {z : Fin n → ℝ | ∀ i : Fin n, 0 ≤ z i ∧ z i ≤ (K : ℝ)}

lemma supportBox_def (n K : ℕ) :
    supportBox n K = {z : Fin n → ℝ | ∀ i : Fin n, 0 ≤ z i ∧ z i ≤ (K : ℝ)} := rfl

@[simp, grind =] lemma mem_supportBox_iff {n K : ℕ} {z : Fin n → ℝ} :
    z ∈ supportBox n K ↔ ∀ i : Fin n, 0 ≤ z i ∧ z i ≤ (K : ℝ) := Iff.rfl

/-- The support box `supportBox n K` is convex in `Fin n → ℝ`. -/
theorem convex_supportBox (n K : ℕ) : Convex ℝ (supportBox n K) := by
  intro x hx y hy a b ha hb hab i
  refine ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1), ?_⟩
  calc
    a * x i + b * y i ≤ a * (K : ℝ) + b * (K : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha) (mul_le_mul_of_nonneg_left (hy i).2 hb)
    _ = (a + b) * (K : ℝ) := by ring
    _ = (K : ℝ) := by rw [hab, one_mul]

/-- Every discrete realization `ξ : Fin n → Fin (K + 1)` embeds into `supportBox n K`. -/
theorem gridPoint_mem_supportBox {n K : ℕ} (ξ : Fin n → Fin (K + 1)) :
    (fun i : Fin n ↦ (ξ i : ℝ)) ∈ supportBox n K := by
  intro i
  refine ⟨Nat.cast_nonneg _, ?_⟩
  dsimp only
  exact Nat.cast_le.mpr (Nat.le_of_lt_succ (ξ i).isLt)

/-- Product probability weights `∏ i : Fin n, p i (ξ i)` on `Fin n → Fin (K + 1)`. -/
def prodProbWeights {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    (ξ : Fin n → Fin (K + 1)) : ℝ :=
  ∏ i : Fin n, p i (ξ i)

lemma prodProbWeights_def {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    (ξ : Fin n → Fin (K + 1)) :
    prodProbWeights p ξ = ∏ i : Fin n, p i (ξ i) := rfl

@[simp, grind =] lemma prodProbWeights_apply {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    (ξ : Fin n → Fin (K + 1)) :
    prodProbWeights p ξ = ∏ i : Fin n, p i (ξ i) := rfl

/-- Nonnegativity of product weights when all marginal weights are nonnegative. -/
theorem prodProbWeights_nonneg {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, ∀ κ : Fin (K + 1), 0 ≤ p i κ) (ξ : Fin n → Fin (K + 1)) :
    0 ≤ prodProbWeights p ξ :=
  Finset.prod_nonneg fun i _ ↦ hp i (ξ i)

/-- Total mass of product probability weights equals `1` when each coordinate marginal sums to
`1`. -/
theorem sum_prodProbWeights_eq_one {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, ∑ κ : Fin (K + 1), p i κ = 1) :
    ∑ ξ : Fin n → Fin (K + 1), prodProbWeights p ξ = 1 := by
  simp only [prodProbWeights_apply, ← Fintype.prod_sum p, hp, Finset.prod_const_one]

/-- Product of coordinate probability weight families forms probability weights on the product
grid. -/
theorem isProbWeights_prodProbWeights {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, IsProbWeights (p i)) :
    IsProbWeights (prodProbWeights p) :=
  ⟨fun ξ ↦ prodProbWeights_nonneg (fun i ↦ (hp i).nonneg) ξ,
    sum_prodProbWeights_eq_one (fun i ↦ (hp i).sum_eq_one)⟩

/-- Coordinatewise marginal expectation `i ↦ ∑ κ : Fin (K + 1), (κ : ℝ) * p i κ`. -/
def prodExpectation {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) : Fin n → ℝ :=
  fun i ↦ ∑ κ : Fin (K + 1), (κ : ℝ) * p i κ

lemma prodExpectation_def {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) :
    prodExpectation p = fun i ↦ ∑ κ : Fin (K + 1), (κ : ℝ) * p i κ := rfl

@[simp, grind =] lemma prodExpectation_apply {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    (i : Fin n) :
    prodExpectation p i = ∑ κ : Fin (K + 1), (κ : ℝ) * p i κ := rfl

lemma sum_prodProbWeights_filter_eq {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, ∑ κ : Fin (K + 1), p i κ = 1)
    (fixed : Finset (Fin n)) (α : Fin n → Fin (K + 1)) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin n → Fin (K + 1) ↦ ∀ j ∈ fixed, ξ j = α j),
        prodProbWeights p ξ =
      ∏ j ∈ fixed, p j (α j) := by
  classical
  let s : Fin n → Finset (Fin (K + 1)) := fun j ↦ if j ∈ fixed then {α j} else Finset.univ
  have hFilt :
      Finset.univ.filter (fun ξ : Fin n → Fin (K + 1) ↦ ∀ j ∈ fixed, ξ j = α j) =
        Fintype.piFinset s := by
    ext ξ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, s]
    constructor
    · intro h j
      split_ifs with hj
      · exact Finset.mem_singleton.mpr (h j hj)
      · exact Finset.mem_univ _
    · intro h j hj
      have hmem := h j
      simp only [hj, ↓reduceIte, Finset.mem_singleton] at hmem
      exact hmem
  rw [hFilt, Finset.sum_congr rfl (fun ξ _ ↦ prodProbWeights_apply p ξ), ← Finset.prod_univ_sum s p]
  have hCongr :
      ∏ j : Fin n, ∑ κ ∈ s j, p j κ = ∏ j : Fin n, if j ∈ fixed then p j (α j) else 1 := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [s]
    split_ifs
    · simp
    · exact hp j
  rw [hCongr, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
    Finset.univ_inter]

lemma sum_prodWeights_mul_coord {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, ∑ κ : Fin (K + 1), p i κ = 1)
    (fixed : Finset (Fin n)) (α : Fin n → Fin (K + 1)) (i : Fin n) (hi : i ∉ fixed) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : Fin n → Fin (K + 1) ↦ ∀ j ∈ fixed, ξ j = α j),
        prodProbWeights p ξ * (ξ i : ℝ) =
      (∏ j ∈ fixed, p j (α j)) * prodExpectation p i := by
  classical
  let s : Fin n → Finset (Fin (K + 1)) := fun j ↦ if j ∈ fixed then {α j} else Finset.univ
  have hFilt :
      Finset.univ.filter (fun ξ : Fin n → Fin (K + 1) ↦ ∀ j ∈ fixed, ξ j = α j) =
        Fintype.piFinset s := by
    ext ξ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, s]
    constructor
    · intro h j
      split_ifs with hj
      · exact Finset.mem_singleton.mpr (h j hj)
      · exact Finset.mem_univ _
    · intro h j hj
      have hmem := h j
      simp only [hj, ↓reduceIte, Finset.mem_singleton] at hmem
      exact hmem
  let f : (j : Fin n) → Fin (K + 1) → ℝ :=
    fun j κ ↦ if j = i then (κ : ℝ) * p j κ else p j κ
  have hTerm :
      ∀ ξ : Fin n → Fin (K + 1), prodProbWeights p ξ * (ξ i : ℝ) = ∏ j : Fin n, f j (ξ j) := by
    intro ξ
    have hProdSplit :
        ∏ j : Fin n, f j (ξ j) =
          f i (ξ i) * ∏ j ∈ Finset.univ.erase i, f j (ξ j) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ f j (ξ j)) (Finset.mem_univ i)).symm
    have hProdP :
        ∏ j : Fin n, p j (ξ j) =
          p i (ξ i) * ∏ j ∈ Finset.univ.erase i, p j (ξ j) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ p j (ξ j)) (Finset.mem_univ i)).symm
    have hRest :
        ∏ j ∈ Finset.univ.erase i, f j (ξ j) = ∏ j ∈ Finset.univ.erase i, p j (ξ j) :=
      Finset.prod_congr rfl fun j hj ↦ by simp [f, Finset.ne_of_mem_erase hj]
    rw [prodProbWeights_apply, hProdSplit, hProdP, hRest]
    simp only [f, ↓reduceIte]
    ring
  rw [hFilt, Finset.sum_congr rfl (fun ξ _ ↦ hTerm ξ), ← Finset.prod_univ_sum s f]
  have hSplit :
      ∏ j : Fin n, ∑ κ ∈ s j, f j κ =
        (∑ κ ∈ s i, f i κ) * ∏ j ∈ Finset.univ.erase i, ∑ κ ∈ s j, f j κ :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ ∑ κ ∈ s j, f j κ) (Finset.mem_univ i)).symm
  have hAtI : ∑ κ ∈ s i, f i κ = prodExpectation p i := by
    simp [s, hi, f, prodExpectation_apply]
  have hOther :
      ∏ j ∈ Finset.univ.erase i, ∑ κ ∈ s j, f j κ = ∏ j ∈ fixed, p j (α j) := by
    have hCongr :
        ∏ j ∈ Finset.univ.erase i, ∑ κ ∈ s j, f j κ =
          ∏ j ∈ Finset.univ.erase i, if j ∈ fixed then p j (α j) else 1 := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [s, f, hne, ↓reduceIte]
      split_ifs
      · simp
      · exact hp j
    have hSub : fixed ⊆ Finset.univ.erase i := fun j hj ↦
      Finset.mem_erase.mpr ⟨fun hEq ↦ hi (hEq ▸ hj), Finset.mem_univ j⟩
    rw [hCongr, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hSub]
  rw [hSplit, hAtI, hOther, mul_comm]

/-- Under product probability weights, `scenarioExpectation` of the coordinate embedding equals the
coordinatewise marginal expectation `prodExpectation p`. -/
theorem scenarioExpectation_prodProbWeights {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, IsProbWeights (p i)) :
    scenarioExpectation (prodProbWeights p) (fun ξ i ↦ (ξ i : ℝ)) = prodExpectation p := by
  ext i
  rw [scenarioExpectation_apply, Finset.sum_apply]
  have hCell := sum_prodWeights_mul_coord (fun j ↦ (hp j).sum_eq_one) ∅ (fun _ ↦ 0) i
    (Finset.notMem_empty i)
  simp only [Finset.notMem_empty, false_implies, implies_true, Finset.filter_true,
    Finset.prod_empty, one_mul] at hCell
  simpa [Pi.smul_apply, smul_eq_mul] using hCell

/-- For coordinate probability weights `p`, `prodExpectation p` lies in `supportBox n K`. -/
theorem prodExpectation_mem_box {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, IsProbWeights (p i)) :
    prodExpectation p ∈ supportBox n K := by
  intro i
  rw [prodExpectation_apply]
  refine ⟨Finset.sum_nonneg fun κ _ ↦ mul_nonneg (Nat.cast_nonneg _) ((hp i).nonneg κ), ?_⟩
  calc
    ∑ κ : Fin (K + 1), (κ : ℝ) * p i κ
        ≤ ∑ κ : Fin (K + 1), (K : ℝ) * p i κ := by
          refine Finset.sum_le_sum fun κ _ ↦ mul_le_mul_of_nonneg_right ?_ ((hp i).nonneg κ)
          exact Nat.cast_le.mpr (Nat.le_of_lt_succ κ.isLt)
    _ = (K : ℝ) * ∑ κ : Fin (K + 1), p i κ := by rw [Finset.mul_sum]
    _ = (K : ℝ) := by rw [(hp i).sum_eq_one, mul_one]

end ProductProbability

/-! ### 2. Product-space partition trees, leaves, nodes, cells, and refinement -/

section SupportTrees

/-- A rooted `(K + 1)`-ary coordinate-splitting partition tree on `Fin n → Fin (K + 1)`. -/
inductive SupportPartitionTree (n K : ℕ) : Type
  | leaf : SupportPartitionTree n K
  | branch (splitComp : Fin n) (children : Fin (K + 1) → SupportPartitionTree n K) :
      SupportPartitionTree n K

/-- Inductive `fixed`-distinctness of a `SupportPartitionTree n K`: no split coordinate repeats
along any root-to-node path, and no coordinate in `fixed` is split. -/
inductive SupportPartitionTree.PathDistinctFrom {n K : ℕ} :
    Finset (Fin n) → SupportPartitionTree n K → Prop
  | leaf (fixed : Finset (Fin n)) : SupportPartitionTree.PathDistinctFrom fixed .leaf
  | branch {fixed : Finset (Fin n)} {i : Fin n}
      {c : Fin (K + 1) → SupportPartitionTree n K}
      (hi : i ∉ fixed)
      (hc : ∀ κ : Fin (K + 1), SupportPartitionTree.PathDistinctFrom (insert i fixed) (c κ)) :
      SupportPartitionTree.PathDistinctFrom fixed (.branch i c)

/-- A `SupportPartitionTree n K` has pairwise distinct split coordinates along every root-to-node
path when it satisfies `PathDistinctFrom ∅`. -/
def SupportPartitionTree.IsPathDistinct {n K : ℕ} (T : SupportPartitionTree n K) : Prop :=
  SupportPartitionTree.PathDistinctFrom ∅ T

lemma SupportPartitionTree.isPathDistinct_def {n K : ℕ} (T : SupportPartitionTree n K) :
    T.IsPathDistinct = SupportPartitionTree.PathDistinctFrom ∅ T := rfl

@[simp, grind =] lemma SupportPartitionTree.isPathDistinct_iff {n K : ℕ}
    {T : SupportPartitionTree n K} :
    T.IsPathDistinct ↔ SupportPartitionTree.PathDistinctFrom ∅ T := Iff.rfl

/-- A leaf tree `.leaf` always satisfies `PathDistinctFrom fixed`. -/
@[simp] theorem SupportPartitionTree.pathDistinctFrom_leaf {n K : ℕ}
    (fixed : Finset (Fin n)) :
    SupportPartitionTree.PathDistinctFrom fixed (.leaf : SupportPartitionTree n K) :=
  .leaf fixed

/-- A branching tree `.branch i c` satisfies `PathDistinctFrom fixed` iff `i ∉ fixed` and every
child satisfies `PathDistinctFrom (insert i fixed)`. -/
@[simp, grind =] theorem SupportPartitionTree.pathDistinctFrom_branch {n K : ℕ}
    {fixed : Finset (Fin n)} {i : Fin n} {c : Fin (K + 1) → SupportPartitionTree n K} :
    SupportPartitionTree.PathDistinctFrom fixed (.branch i c) ↔
      i ∉ fixed ∧
        ∀ κ : Fin (K + 1), SupportPartitionTree.PathDistinctFrom (insert i fixed) (c κ) :=
  ⟨fun h ↦ by cases h with | branch hi hc => exact ⟨hi, hc⟩, fun ⟨hi, hc⟩ ↦ .branch hi hc⟩

/-- The trivial leaf tree has distinct split coordinates along every path. -/
theorem SupportPartitionTree.isPathDistinct_leaf (n K : ℕ) :
    (.leaf : SupportPartitionTree n K).IsPathDistinct :=
  .leaf ∅

/-- Characterization of path distinctness for `.branch i c`. -/
theorem SupportPartitionTree.isPathDistinct_branch {n K : ℕ}
    {i : Fin n} {c : Fin (K + 1) → SupportPartitionTree n K} :
    (SupportPartitionTree.branch i c).IsPathDistinct ↔
      ∀ κ : Fin (K + 1), SupportPartitionTree.PathDistinctFrom {i} (c κ) := by
  simp [SupportPartitionTree.isPathDistinct_iff]

/-- Leaf addresses of a `SupportPartitionTree n K`. -/
inductive SupportLeaf {n K : ℕ} : SupportPartitionTree n K → Type
  | here : SupportLeaf .leaf
  | child {i : Fin n} {c : Fin (K + 1) → SupportPartitionTree n K}
      (κ : Fin (K + 1)) (l : SupportLeaf (c κ)) : SupportLeaf (.branch i c)
  deriving DecidableEq

/-- Node addresses (internal nodes and leaves) of a `SupportPartitionTree n K`. -/
inductive SupportNode {n K : ℕ} : SupportPartitionTree n K → Type
  | root : SupportNode .leaf
  | nodeHere {i : Fin n} {c : Fin (K + 1) → SupportPartitionTree n K} : SupportNode (.branch i c)
  | child {i : Fin n} {c : Fin (K + 1) → SupportPartitionTree n K}
      (κ : Fin (K + 1)) (η : SupportNode (c κ)) : SupportNode (.branch i c)
  deriving DecidableEq

/-- Equivalence exposing the recursive sigma structure of `SupportLeaf T`. -/
def supportLeafEquivOption {n K : ℕ} (T : SupportPartitionTree n K) :
    SupportLeaf T ≃ match T with
      | .leaf => Unit
      | .branch _ c => Σ κ : Fin (K + 1), SupportLeaf (c κ) where
  toFun
    | .here => ()
    | .child κ l => ⟨κ, l⟩
  invFun := match T with
    | .leaf => fun _ ↦ .here
    | .branch _ _ => fun ⟨κ, l⟩ ↦ .child κ l
  left_inv x := by cases x <;> rfl
  right_inv y := by cases T <;> cases y <;> rfl

instance instFintypeSupportLeaf {n K : ℕ} :
    (T : SupportPartitionTree n K) → Fintype (SupportLeaf T)
  | .leaf => Fintype.ofEquiv Unit (supportLeafEquivOption .leaf).symm
  | .branch i c =>
      let _ : ∀ κ, Fintype (SupportLeaf (c κ)) := fun κ ↦ instFintypeSupportLeaf (c κ)
      Fintype.ofEquiv (Σ κ : Fin (K + 1), SupportLeaf (c κ))
        (supportLeafEquivOption (.branch i c)).symm

private def supportLeafDefault {n K : ℕ} : (T : SupportPartitionTree n K) → SupportLeaf T
  | .leaf => .here
  | .branch _ c => .child 0 (supportLeafDefault (c 0))

instance {n K : ℕ} (T : SupportPartitionTree n K) : Nonempty (SupportLeaf T) :=
  ⟨supportLeafDefault T⟩

/-- Equivalence exposing the recursive sum-and-sigma structure of `SupportNode T`. -/
def supportNodeEquivSum {n K : ℕ} (T : SupportPartitionTree n K) :
    SupportNode T ≃ match T with
      | .leaf => Unit
      | .branch _ c => Unit ⊕ Σ κ : Fin (K + 1), SupportNode (c κ) where
  toFun
    | .root => ()
    | .nodeHere => Sum.inl ()
    | .child κ η => Sum.inr ⟨κ, η⟩
  invFun := match T with
    | .leaf => fun _ ↦ .root
    | .branch _ _ => Sum.elim (fun _ ↦ .nodeHere) (fun ⟨κ, η⟩ ↦ .child κ η)
  left_inv x := by cases x <;> rfl
  right_inv y := by cases T <;> rcases y with ⟨⟩ | ⟨κ, η⟩ <;> rfl

instance instFintypeSupportNode {n K : ℕ} :
    (T : SupportPartitionTree n K) → Fintype (SupportNode T)
  | .leaf => Fintype.ofEquiv Unit (supportNodeEquivSum .leaf).symm
  | .branch i c =>
      let _ : ∀ κ, Fintype (SupportNode (c κ)) := fun κ ↦ instFintypeSupportNode (c κ)
      Fintype.ofEquiv (Unit ⊕ Σ κ : Fin (K + 1), SupportNode (c κ))
        (supportNodeEquivSum (.branch i c)).symm

private def supportNodeDefault {n K : ℕ} : (T : SupportPartitionTree n K) → SupportNode T
  | .leaf => .root
  | .branch _ _ => .nodeHere

instance {n K : ℕ} (T : SupportPartitionTree n K) : Nonempty (SupportNode T) :=
  ⟨supportNodeDefault T⟩

/-- Canonical embedding of a leaf address into the node addresses of `T`. -/
def SupportLeaf.toNode {n K : ℕ} : {T : SupportPartitionTree n K} → SupportLeaf T → SupportNode T
  | .leaf, .here => .root
  | .branch _ _, .child κ l => .child κ l.toNode

@[simp, grind =] lemma SupportLeaf.toNode_here {n K : ℕ} :
    (SupportLeaf.here : SupportLeaf (.leaf : SupportPartitionTree n K)).toNode = .root := rfl

@[simp, grind =] lemma SupportLeaf.toNode_child {n K : ℕ} {i : Fin n}
    {c : Fin (K + 1) → SupportPartitionTree n K} (κ : Fin (K + 1)) (l : SupportLeaf (c κ)) :
    (SupportLeaf.child κ l : SupportLeaf (.branch i c)).toNode = .child κ l.toNode := rfl

/-- `SupportLeaf.toNode` is injective on `SupportLeaf T`. -/
theorem SupportLeaf.toNode_injective {n K : ℕ} {T : SupportPartitionTree n K} :
    Function.Injective (SupportLeaf.toNode (T := T)) := by
  intro l₁ l₂ h
  induction T with
  | leaf =>
    cases l₁; cases l₂; rfl
  | branch i c ih =>
    cases l₁ with
    | child κ₁ l₁' =>
      cases l₂ with
      | child κ₂ l₂' =>
        injection h with _ _ κ_eq η_eq
        subst κ_eq
        congr 1
        exact ih κ₁ (eq_of_heq η_eq)

/-- Split leaf `l` of `T` along coordinate `i` into `K + 1` new leaves. -/
def SupportPartitionTree.refineLeaf {n K : ℕ} :
    (T : SupportPartitionTree n K) → SupportLeaf T → Fin n → SupportPartitionTree n K
  | .leaf, .here, i => .branch i (fun _ ↦ .leaf)
  | .branch j c, .child κ l, i =>
      .branch j (fun κ' ↦ if κ' = κ then refineLeaf (c κ) l i else c κ')

lemma SupportPartitionTree.refineLeaf_leaf {n K : ℕ} (i : Fin n) :
    SupportPartitionTree.refineLeaf (.leaf : SupportPartitionTree n K) .here i =
      .branch i (fun _ ↦ .leaf) := rfl

lemma SupportPartitionTree.refineLeaf_branch {n K : ℕ} {j : Fin n}
    {c : Fin (K + 1) → SupportPartitionTree n K} (κ : Fin (K + 1)) (l : SupportLeaf (c κ))
    (i : Fin n) :
    SupportPartitionTree.refineLeaf (.branch j c) (.child κ l) i =
      .branch j (fun κ' ↦ if κ' = κ then refineLeaf (c κ) l i else c κ') := rfl

/-- Coordinates fixed along the path from the root of `T` to leaf `l`. -/
def SupportLeaf.fixedCoords {n K : ℕ} :
    {T : SupportPartitionTree n K} → SupportLeaf T → Finset (Fin n)
  | .leaf, .here => ∅
  | .branch i _, .child _ l => insert i l.fixedCoords

@[simp, grind =] lemma SupportLeaf.fixedCoords_here {n K : ℕ} :
    (SupportLeaf.here : SupportLeaf (.leaf : SupportPartitionTree n K)).fixedCoords = ∅ := rfl

@[simp, grind =] lemma SupportLeaf.fixedCoords_child {n K : ℕ} {i : Fin n}
    {c : Fin (K + 1) → SupportPartitionTree n K} (κ : Fin (K + 1)) (l : SupportLeaf (c κ)) :
    (SupportLeaf.child κ l : SupportLeaf (.branch i c)).fixedCoords =
      insert i l.fixedCoords := rfl

private lemma pathDistinctFrom_refineLeaf {n K : ℕ} :
    ∀ {T : SupportPartitionTree n K} {fixed : Finset (Fin n)},
      T.PathDistinctFrom fixed → ∀ (l : SupportLeaf T) {i : Fin n},
      i ∉ fixed → i ∉ l.fixedCoords → (T.refineLeaf l i).PathDistinctFrom fixed
  | .leaf, fixed, _, .here, i, hi, _ => .branch hi fun _ ↦ .leaf (insert i fixed)
  | .branch j c, fixed, hT, .child κ l, i, hi, hl => by
    rw [SupportPartitionTree.pathDistinctFrom_branch] at hT
    rw [SupportLeaf.fixedCoords_child, Finset.mem_insert, not_or] at hl
    refine .branch hT.1 fun κ' ↦ ?_
    by_cases hEq : κ' = κ
    · subst hEq
      simp only [↓reduceIte]
      exact pathDistinctFrom_refineLeaf (hT.2 κ') l (by simp [hl.1, hi]) hl.2
    · simp only [hEq, ↓reduceIte]
      exact hT.2 κ'

/-- Splitting a path-distinct tree's leaf `l` on an unfixed coordinate `i ∉ l.fixedCoords`
preserves path distinctness. -/
theorem SupportPartitionTree.isPathDistinct_refineLeaf {n K : ℕ} {T : SupportPartitionTree n K}
    (hT : T.IsPathDistinct) (l : SupportLeaf T) {i : Fin n} (hi : i ∉ l.fixedCoords) :
    (T.refineLeaf l i).IsPathDistinct :=
  pathDistinctFrom_refineLeaf hT l (Finset.notMem_empty i) hi

/-- Tree refinement relation `T.Refines T'` (`T'` expands `T` by splitting leaves). -/
inductive SupportPartitionTree.Refines {n K : ℕ} :
    SupportPartitionTree n K → SupportPartitionTree n K → Prop
  | leaf (T : SupportPartitionTree n K) : SupportPartitionTree.Refines .leaf T
  | branch (i : Fin n) (c c' : Fin (K + 1) → SupportPartitionTree n K) :
      (∀ κ : Fin (K + 1), SupportPartitionTree.Refines (c κ) (c' κ)) →
      SupportPartitionTree.Refines (.branch i c) (.branch i c')

/-- Tree refinement is reflexive. -/
theorem SupportPartitionTree.Refines.refl {n K : ℕ} (T : SupportPartitionTree n K) :
    T.Refines T := by
  induction T with
  | leaf => exact .leaf .leaf
  | branch i c ih => exact .branch i c c ih

/-- Tree refinement is transitive. -/
theorem SupportPartitionTree.Refines.trans {n K : ℕ}
    {T₁ T₂ T₃ : SupportPartitionTree n K}
    (h₁₂ : T₁.Refines T₂) (h₂₃ : T₂.Refines T₃) : T₁.Refines T₃ := by
  induction h₁₂ generalizing T₃ with
  | leaf _ => exact .leaf T₃
  | branch i c₁ c₂ _ ih =>
    cases h₂₃ with
    | branch _ _ c₃ h₂₃' => exact .branch i c₁ c₃ fun κ ↦ ih κ (h₂₃' κ)

/-- Every leaf split produces a refinement `T.Refines (T.refineLeaf l i)`. -/
theorem SupportPartitionTree.refines_refineLeaf {n K : ℕ} (T : SupportPartitionTree n K)
    (l : SupportLeaf T) (i : Fin n) : T.Refines (T.refineLeaf l i) := by
  induction T with
  | leaf =>
    cases l
    exact .leaf _
  | branch j c ih =>
    cases l with
    | child κ l' =>
      refine .branch j c _ fun κ' ↦ ?_
      split_ifs with hEq
      · subst hEq; exact ih κ' l'
      · exact .refl (c κ')

private lemma pathDistinctFrom_of_refines {n K : ℕ} :
    ∀ {T₁ T₂ : SupportPartitionTree n K} {fixed : Finset (Fin n)},
      T₁.Refines T₂ → T₂.PathDistinctFrom fixed → T₁.PathDistinctFrom fixed
  | .leaf, _, fixed, _, _ => .leaf fixed
  | .branch i c₁, .branch _ c₂, fixed, hRef, hT₂ => by
    cases hRef with
    | branch _ _ _ hc =>
      rw [SupportPartitionTree.pathDistinctFrom_branch] at hT₂ ⊢
      exact ⟨hT₂.1, fun κ ↦ pathDistinctFrom_of_refines (hc κ) (hT₂.2 κ)⟩

/-- Path distinctness inherits downwards along tree refinement `T₁.Refines T₂`. -/
theorem SupportPartitionTree.IsPathDistinct.of_refines {n K : ℕ}
    {T₁ T₂ : SupportPartitionTree n K} (hRef : T₁.Refines T₂) (hT₂ : T₂.IsPathDistinct) :
    T₁.IsPathDistinct :=
  pathDistinctFrom_of_refines hRef hT₂

/-- Product-cylinder leaf cell of `l : SupportLeaf T` inside `Fin n → Fin (K + 1)`. -/
def leafCell {n K : ℕ} :
    (T : SupportPartitionTree n K) → SupportLeaf T → Finset (Fin n → Fin (K + 1))
  | .leaf, .here => Finset.univ
  | .branch i c, .child κ l => (leafCell (c κ) l).filter (fun ξ ↦ ξ i = κ)

lemma leafCell_def {n K : ℕ} (T : SupportPartitionTree n K) (l : SupportLeaf T) :
    leafCell T l = match T, l with
      | .leaf, .here => Finset.univ
      | .branch i c, .child κ l => (leafCell (c κ) l).filter (fun ξ ↦ ξ i = κ) := by
  cases l <;> rfl

@[simp, grind =] lemma leafCell_leaf {n K : ℕ} :
    leafCell (.leaf : SupportPartitionTree n K) .here = Finset.univ := rfl

@[simp, grind =] lemma leafCell_branch {n K : ℕ} {i : Fin n}
    {c : Fin (K + 1) → SupportPartitionTree n K} (κ : Fin (K + 1)) (l : SupportLeaf (c κ)) :
    leafCell (.branch i c) (.child κ l) = (leafCell (c κ) l).filter (fun ξ ↦ ξ i = κ) := rfl

private lemma mem_leafCell_of_update {n K : ℕ} :
    ∀ {T : SupportPartitionTree n K} {fixed : Finset (Fin n)} (_ : T.PathDistinctFrom fixed)
      (l : SupportLeaf T) (ξ : Fin n → Fin (K + 1)),
      ∃ ξ' ∈ leafCell T l, ∀ j ∈ fixed, ξ' j = ξ j
  | .leaf, fixed, _, .here, ξ => ⟨ξ, Finset.mem_univ _, fun _ _ ↦ rfl⟩
  | .branch i c, fixed, hT, .child κ l, ξ => by
    rw [SupportPartitionTree.pathDistinctFrom_branch] at hT
    obtain ⟨ξ', hξ', hEq⟩ := mem_leafCell_of_update (hT.2 κ) l (Function.update ξ i κ)
    refine ⟨ξ', Finset.mem_filter.mpr ⟨hξ', ?_⟩, fun j hj ↦ ?_⟩
    · simpa [Function.update_self] using hEq i (Finset.mem_insert_self i fixed)
    · have hne : j ≠ i := fun hEq' ↦ hT.1 (hEq' ▸ hj)
      simpa [Function.update_of_ne hne] using hEq j (Finset.mem_insert_of_mem hj)

private lemma isScenarioPartition_leafCell_of_pathDistinctFrom {n K : ℕ} :
    ∀ {T : SupportPartitionTree n K} {fixed : Finset (Fin n)},
      T.PathDistinctFrom fixed → IsScenarioPartition (leafCell T)
  | .leaf, fixed, _ => by
    refine ⟨fun l ↦ ?_, fun l₁ l₂ hNe ↦ ?_, fun ξ ↦ ⟨.here, Finset.mem_univ _⟩⟩
    · cases l; exact Finset.univ_nonempty
    · cases l₁; cases l₂; exact absurd rfl hNe
  | .branch i c, fixed, hT => by
    rw [SupportPartitionTree.pathDistinctFrom_branch] at hT
    have ih : ∀ κ : Fin (K + 1), IsScenarioPartition (leafCell (c κ)) :=
      fun κ ↦ isScenarioPartition_leafCell_of_pathDistinctFrom (hT.2 κ)
    refine ⟨fun l ↦ ?_, fun l₁ l₂ hNe ↦ ?_, fun ξ ↦ ?_⟩
    · cases l with
      | child κ l' =>
        obtain ⟨ξ, hξ, hEq⟩ := mem_leafCell_of_update (hT.2 κ) l' (fun _ ↦ κ)
        have hξi : ξ i = κ := by
          simpa using hEq i (Finset.mem_insert_self i fixed)
        exact ⟨ξ, Finset.mem_filter.mpr ⟨hξ, hξi⟩⟩
    · cases l₁ with
      | child κ₁ l₁' =>
        cases l₂ with
        | child κ₂ l₂' =>
          rw [leafCell_branch, leafCell_branch, Finset.disjoint_left]
          intro ξ h₁ h₂
          rw [Finset.mem_filter] at h₁ h₂
          by_cases hκ : κ₁ = κ₂
          · subst hκ
            have hlNe : l₁' ≠ l₂' := fun hEq ↦ hNe (congrArg (SupportLeaf.child κ₁) hEq)
            exact Finset.disjoint_left.mp ((ih κ₁).disjoint hlNe) h₁.1 h₂.1
          · exact hκ (h₁.2.symm.trans h₂.2)
    · obtain ⟨l', hl'⟩ := (ih (ξ i)).exists_mem ξ
      exact ⟨.child (ξ i) l', Finset.mem_filter.mpr ⟨hl', rfl⟩⟩

/-- For any path-distinct tree `T`, the leaf cells `leafCell T` form a finite scenario partition
of `Fin n → Fin (K + 1)`. -/
theorem isScenarioPartition_leafCell {n K : ℕ} {T : SupportPartitionTree n K}
    (hT : T.IsPathDistinct) : IsScenarioPartition (leafCell T) :=
  isScenarioPartition_leafCell_of_pathDistinctFrom hT

/-- Tree refinement induces scenario-partition refinement
`RefinesPartition (leafCell T') (leafCell T)`. -/
theorem refinesPartition_of_refines {n K : ℕ} {T T' : SupportPartitionTree n K}
    (hRef : T.Refines T') : RefinesPartition (leafCell T') (leafCell T) := by
  induction hRef with
  | leaf T' =>
    intro l'
    exact ⟨.here, Finset.subset_univ _⟩
  | branch i c c' _ ih =>
    intro l'
    cases l' with
    | child κ l'' =>
      obtain ⟨l, hl⟩ := ih κ l''
      refine ⟨.child κ l, ?_⟩
      intro ξ hξ
      rw [leafCell_branch, Finset.mem_filter] at hξ ⊢
      exact ⟨hl hξ.1, hξ.2⟩

/-- The root-only partition tree `.leaf`. -/
def rootTree (n K : ℕ) : SupportPartitionTree n K := .leaf

lemma rootTree_def (n K : ℕ) : rootTree n K = (.leaf : SupportPartitionTree n K) := rfl

@[simp, grind =] lemma rootTree_eq (n K : ℕ) :
    rootTree n K = (.leaf : SupportPartitionTree n K) := rfl

/-- Suffix-depth helper constructing a complete `(K + 1)`-ary partition tree of depth `m`
branching on coordinates `n - m, …, n - 1` when `m ≤ n`. -/
def fullTreeSuffix (n K : ℕ) : (m : ℕ) → SupportPartitionTree n K
  | 0 => .leaf
  | m + 1 =>
      if _ : m < n then
        .branch ⟨n - 1 - m, by omega⟩ (fun _ ↦ fullTreeSuffix n K m)
      else
        .leaf

/-- Canonical full partition tree branching on coordinates `0, 1, …, n - 1`. -/
def fullTree (n K : ℕ) : SupportPartitionTree n K := fullTreeSuffix n K n

lemma fullTree_def (n K : ℕ) : fullTree n K = fullTreeSuffix n K n := rfl

/-- When `m + 1 ≤ n`, `fullTreeSuffix n K (m + 1)` branches on coordinate `n - 1 - m`. -/
lemma fullTreeSuffix_succ_eq {n K m : ℕ} (hm : m + 1 ≤ n) :
    fullTreeSuffix n K (m + 1) =
      .branch ⟨n - 1 - m, by omega⟩ (fun _ ↦ fullTreeSuffix n K m) := by
  dsimp [fullTreeSuffix]
  split_ifs with hLt
  · rfl
  · omega

private lemma pathDistinctFrom_fullTreeSuffix (n K : ℕ) (m : ℕ) (hm : m ≤ n) :
    (fullTreeSuffix n K m).PathDistinctFrom
      (Finset.univ.filter (fun i : Fin n ↦ i.val < n - m)) := by
  induction m with
  | zero => exact .leaf _
  | succ m ih =>
    rw [fullTreeSuffix_succ_eq hm]
    refine .branch ?_ fun _ ↦ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · have hEq :
          insert (⟨n - 1 - m, by omega⟩ : Fin n)
              (Finset.univ.filter (fun i : Fin n ↦ i.val < n - (m + 1))) =
            Finset.univ.filter (fun i : Fin n ↦ i.val < n - m) := by
        ext i
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
        omega
      rw [hEq]
      exact ih (Nat.le_of_succ_le hm)

/-- The canonical full tree `fullTree n K` has pairwise distinct split coordinates along every
path. -/
theorem isPathDistinct_fullTree (n K : ℕ) : (fullTree n K).IsPathDistinct := by
  rw [fullTree_def, SupportPartitionTree.isPathDistinct_def]
  have hEmpty : Finset.univ.filter (fun i : Fin n ↦ i.val < n - n) = ∅ := by
    ext i; simp
  simpa [hEmpty] using pathDistinctFrom_fullTreeSuffix n K n le_rfl

/-- Leaf transport equivalence along tree equality `T₁ = T₂`. -/
def castLeaf {n K : ℕ} {T₁ T₂ : SupportPartitionTree n K} (h : T₁ = T₂) :
    SupportLeaf T₁ ≃ SupportLeaf T₂ where
  toFun := cast (congrArg SupportLeaf h)
  invFun := cast (congrArg SupportLeaf h.symm)
  left_inv x := by subst h; rfl
  right_inv y := by subst h; rfl

lemma castLeaf_def {n K : ℕ} {T₁ T₂ : SupportPartitionTree n K} (h : T₁ = T₂)
    (l : SupportLeaf T₁) :
    castLeaf h l = cast (congrArg SupportLeaf h) l := rfl

@[simp, grind =] lemma castLeaf_apply {n K : ℕ} {T₁ T₂ : SupportPartitionTree n K} (h : T₁ = T₂)
    (l : SupportLeaf T₁) :
    castLeaf h l = cast (congrArg SupportLeaf h) l := rfl

@[simp, grind =] lemma castLeaf_symm_apply {n K : ℕ} {T₁ T₂ : SupportPartitionTree n K}
    (h : T₁ = T₂) (l : SupportLeaf T₂) :
    (castLeaf h).symm l = cast (congrArg SupportLeaf h.symm) l := rfl

private lemma leafCell_castLeaf {n K : ℕ} {T₁ T₂ : SupportPartitionTree n K} (h : T₁ = T₂)
    (l : SupportLeaf T₁) : leafCell T₂ (castLeaf h l) = leafCell T₁ l := by
  subst h; rfl

private lemma fixedCoords_castLeaf {n K : ℕ} {T₁ T₂ : SupportPartitionTree n K} (h : T₁ = T₂)
    (l : SupportLeaf T₁) : (castLeaf h l).fixedCoords = l.fixedCoords := by
  subst h; rfl

/-- One-step branching equivalence for `SupportLeaf (fullTreeSuffix n K (m + 1))`. -/
def fullTreeSuffixBranchEquiv {n K m : ℕ} (hm : m + 1 ≤ n) :
    SupportLeaf (fullTreeSuffix n K (m + 1)) ≃
      Fin (K + 1) × SupportLeaf (fullTreeSuffix n K m) :=
  (castLeaf (fullTreeSuffix_succ_eq hm)).trans
    { toFun := fun | .child κ l => (κ, l)
      invFun := fun p ↦ .child p.1 p.2
      left_inv := fun l ↦ by cases l; rfl
      right_inv := fun _ ↦ rfl }

private lemma fullTreeSuffixBranchEquiv_symm_apply {n K m : ℕ} (hm : m + 1 ≤ n)
    (p : Fin (K + 1) × SupportLeaf (fullTreeSuffix n K m)) :
    (fullTreeSuffixBranchEquiv hm).symm p =
      (castLeaf (fullTreeSuffix_succ_eq hm)).symm (.child p.1 p.2) :=
  rfl

private lemma castLeaf_symm_eq {n K : ℕ} {T₁ T₂ : SupportPartitionTree n K} (h : T₁ = T₂)
    (l : SupportLeaf T₂) : (castLeaf h).symm l = castLeaf h.symm l :=
  rfl

/-- Equivalence between leaves of `fullTreeSuffix n K m` (when `m ≤ n`) and `Fin m → Fin (K + 1)`.
-/
def fullTreeSuffixEquiv (n K : ℕ) :
    (m : ℕ) → m ≤ n → SupportLeaf (fullTreeSuffix n K m) ≃ (Fin m → Fin (K + 1))
  | 0, _ =>
      { toFun := fun _ i ↦ Fin.elim0 i
        invFun := fun _ ↦ .here
        left_inv := fun l ↦ by cases l; rfl
        right_inv := fun f ↦ funext fun i ↦ Fin.elim0 i }
  | m + 1, hm =>
      (fullTreeSuffixBranchEquiv hm).trans
        ((Equiv.prodCongr (Equiv.refl _) (fullTreeSuffixEquiv n K m (Nat.le_of_succ_le hm))).trans
          { toFun := fun p ↦ Fin.cons p.1 p.2
            invFun := fun f ↦ (f 0, Fin.tail f)
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun f ↦ Fin.cons_self_tail f })

private lemma mem_leafCell_fullTreeSuffix_iff {n K : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ n) (l : SupportLeaf (fullTreeSuffix n K m)) (ξ : Fin n → Fin (K + 1)),
      ξ ∈ leafCell (fullTreeSuffix n K m) l ↔
        ∀ j : Fin m,
          ξ ⟨n - m + j.val, by omega⟩ = fullTreeSuffixEquiv n K m hm l j
  | 0, _, .here, ξ => by
    simp only [fullTreeSuffix, leafCell_leaf, Finset.mem_univ, true_iff]
    intro j; exact Fin.elim0 j
  | m + 1, hm, l, ξ => by
    let e := fullTreeSuffixBranchEquiv (n := n) (K := K) (m := m) hm
    let p := e l
    have hl : l = e.symm p := (e.symm_apply_apply l).symm
    have hCellEq :
        leafCell (fullTreeSuffix n K (m + 1)) l =
          (leafCell (fullTreeSuffix n K m) p.2).filter
            (fun ξ' ↦ ξ' ⟨n - 1 - m, by omega⟩ = p.1) := by
      rw [hl, fullTreeSuffixBranchEquiv_symm_apply, castLeaf_symm_eq]
      exact leafCell_castLeaf (fullTreeSuffix_succ_eq hm).symm (.child p.1 p.2)
    have hEqCons :
        fullTreeSuffixEquiv n K (m + 1) hm l =
          Fin.cons p.1 (fullTreeSuffixEquiv n K m (Nat.le_of_succ_le hm) p.2) := by
      have hApp :
          fullTreeSuffixEquiv n K (m + 1) hm ((fullTreeSuffixBranchEquiv hm).symm p) =
            Fin.cons (α := fun _ ↦ Fin (K + 1))
              ((fullTreeSuffixBranchEquiv hm) ((fullTreeSuffixBranchEquiv hm).symm p)).1
              (fullTreeSuffixEquiv n K m (Nat.le_of_succ_le hm)
                ((fullTreeSuffixBranchEquiv hm) ((fullTreeSuffixBranchEquiv hm).symm p)).2) := rfl
      rw [hl, hApp, Equiv.apply_symm_apply]
    have hSub := mem_leafCell_fullTreeSuffix_iff m (Nat.le_of_succ_le hm) p.2 ξ
    rw [hCellEq, hEqCons, Finset.mem_filter, hSub]
    constructor
    · rintro ⟨hAll, hHead⟩ j
      induction j using Fin.cases with
      | zero =>
        have hIdx : (⟨n - (m + 1) + (0 : Fin (m + 1)).val, by omega⟩ : Fin n) =
            ⟨n - 1 - m, by omega⟩ := by
          ext; simp; omega
        rw [hIdx, Fin.cons_zero]
        exact hHead
      | succ k =>
        have hIdx :
            (⟨n - (m + 1) + k.succ.val, by omega⟩ : Fin n) =
              ⟨n - m + k.val, by omega⟩ := by
          ext; simp; omega
        rw [hIdx, Fin.cons_succ]
        exact hAll k
    · intro hAll
      refine ⟨fun k ↦ ?_, ?_⟩
      · have hk := hAll k.succ
        have hIdx :
            (⟨n - (m + 1) + k.succ.val, by omega⟩ : Fin n) =
              ⟨n - m + k.val, by omega⟩ := by
          ext; simp; omega
        have hVal : ξ ⟨n - (m + 1) + k.succ.val, by omega⟩ =
            ξ ⟨n - m + k.val, by omega⟩ := congrArg ξ hIdx
        rw [← hVal, hk, Fin.cons_succ]
      · have h0 := hAll 0
        have hIdx : (⟨n - (m + 1) + (0 : Fin (m + 1)).val, by omega⟩ : Fin n) =
            ⟨n - 1 - m, by omega⟩ := by
          ext; simp; omega
        have hVal : ξ ⟨n - (m + 1) + (0 : Fin (m + 1)).val, by omega⟩ =
            ξ ⟨n - 1 - m, by omega⟩ := congrArg ξ hIdx
        rw [← hVal, h0, Fin.cons_zero]

/-- Coordinates fixed at every leaf of `fullTreeSuffix n K m` include all `j` with `n - m ≤ j`. -/
theorem fixedCoords_fullTreeSuffix {n K : ℕ} :
    ∀ (m : ℕ) (_hm : m ≤ n) (l : SupportLeaf (fullTreeSuffix n K m)) (j : Fin n),
      n - m ≤ j.val → j ∈ l.fixedCoords
  | 0, _, _, j, hj => by omega
  | m + 1, hm, l, j, hj => by
    let e := fullTreeSuffixBranchEquiv (n := n) (K := K) (m := m) hm
    let p := e l
    have hl : l = e.symm p := (e.symm_apply_apply l).symm
    have hFix :
        l.fixedCoords = insert ⟨n - 1 - m, by omega⟩ p.2.fixedCoords := by
      rw [hl, fullTreeSuffixBranchEquiv_symm_apply, castLeaf_symm_eq]
      exact fixedCoords_castLeaf (fullTreeSuffix_succ_eq hm).symm (.child p.1 p.2)
    rw [hFix, Finset.mem_insert]
    have hGe : n - 1 - m ≤ j.val := by omega
    rcases eq_or_lt_of_le hGe with hEq | hLt
    · exact Or.inl (Fin.ext hEq.symm)
    · exact Or.inr (fixedCoords_fullTreeSuffix m (Nat.le_of_succ_le hm) p.2 j (by omega))

/-- Bijection between leaves of `fullTree n K` and discrete grid scenarios
`Fin n → Fin (K + 1)`. -/
def fullTreeLeafEquiv (n K : ℕ) :
    SupportLeaf (fullTree n K) ≃ (Fin n → Fin (K + 1)) :=
  fullTreeSuffixEquiv n K n le_rfl

/-- Every leaf cell of `fullTree n K` is the singleton `{fullTreeLeafEquiv n K l}`. -/
theorem leafCell_fullTreeLeafEquiv (n K : ℕ) (l : SupportLeaf (fullTree n K)) :
    leafCell (fullTree n K) l = {fullTreeLeafEquiv n K l} := by
  ext ξ
  rw [Finset.mem_singleton]
  have h := mem_leafCell_fullTreeSuffix_iff n le_rfl l ξ
  simp only [fullTree_def, fullTreeLeafEquiv, Nat.sub_self, zero_add] at h ⊢
  rw [h, funext_iff]
  constructor
  · intro hAll j
    exact hAll j
  · intro hAll j
    exact hAll ⟨j.val, j.isLt⟩

end SupportTrees

/-! ### 3. Positive and negative path-distinctness witnesses -/

section Witnesses

/-- Positive and negative `n = 2, K = 1` witnesses separating path-distinct coordinate-splitting
trees (`fullTree 2 1`) from trees that repeat a split coordinate along a path. -/
theorem exists_pathDistinct_and_repeated_supportPartitionTree :
    let distinctTree : SupportPartitionTree 2 1 := .branch 0 (fun _ ↦ .branch 1 (fun _ ↦ .leaf))
    let repeatedTree : SupportPartitionTree 2 1 := .branch 0 (fun _ ↦ .branch 0 (fun _ ↦ .leaf))
    distinctTree.IsPathDistinct ∧ ¬ repeatedTree.IsPathDistinct := by
  intro distinctTree repeatedTree
  refine ⟨?_, fun hRep ↦ ?_⟩
  · rw [SupportPartitionTree.isPathDistinct_branch]
    intro _
    rw [SupportPartitionTree.pathDistinctFrom_branch]
    exact ⟨by decide, fun _ ↦ .leaf _⟩
  · rw [SupportPartitionTree.isPathDistinct_branch] at hRep
    have hSub := hRep 0
    rw [SupportPartitionTree.pathDistinctFrom_branch] at hSub
    exact hSub.1 (Finset.mem_singleton_self 0)

end Witnesses

end Optimization
