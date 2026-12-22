module

public import PaperLib.Optimization.StochasticProgramming.SupportTreeBounds

import Mathlib.Analysis.Convex.Jensen

/-!
# Dynamic Tree-Epigraph Recursion and Leaf-Refinement Preservation

Reusable optimization infrastructure over `ℝ` for recursive node-wise epigraph formulations on
product-space partition trees `Optimization.SupportPartitionTree`:

1. **Dynamic tree-epigraph feasibility and canonical attainment
   (`Optimization.SupportNode.rootNode`, `Optimization.IsTreeEpigraphFeasible`,
   `Optimization.canonicalTreeEpigraph`)**: recursive internal-node expectation inequalities and
   leaf lower-bound constraints, root lower bound `sum_leafProb_mul_le_root`, and exact bottom-up
   attainment `canonicalTreeEpigraph_root_eq`.
2. **Dynamic leaf-splitting preservation (`Optimization.liftRefineNode`,
   `Optimization.refinedChildLeaf`, `Optimization.refineLeaf_epigraph_equiv`)**: lifting nodes into
   a refined tree, child leaf probability and conditional expectation identities
   (`leafProb_refinedChildLeaf`, `leafCondExp_refinedChildLeaf`,
   `leafCondExp_of_notMem_fixedCoords`, `sum_smul_leafCondExp_refinedChildLeaf`), unsplit-leaf
   embedding `unsplitLeaf`, exact leaf-sum splitting under `refineLeaf`
   (`sum_supportLeaf_refineLeaf`), one-step leaf Jensen bounds, and preservation of the epigraph
   feasible set and optimal root value when retaining historical leaf constraints under
   `T.refineLeaf l i`.
3. **Tree-epigraph witness (`Optimization.exists_strict_treeEpigraph_refinement_witness`)**:
   explicit `n = 2`, `K = 1` witness verifying retained root constraints and canonical attainment at
   `1 / 4` after splitting coordinate `0`.

## Main declarations

- **Tree-epigraph recursion**: `SupportNode.rootNode`, `SupportNode.rootNode_leaf`,
  `SupportNode.rootNode_branch`, `IsTreeEpigraphFeasible`, `isTreeEpigraphFeasible_def`,
  `isTreeEpigraphFeasible_leaf_iff`, `isTreeEpigraphFeasible_branch_iff`,
  `sum_leafProb_mul_le_root`, `canonicalTreeEpigraph`, `canonicalTreeEpigraph_def`,
  `canonicalTreeEpigraph_leaf`, `canonicalTreeEpigraph_branch_root`,
  `canonicalTreeEpigraph_branch_child`, `canonicalTreeEpigraph_root_eq`,
  `isTreeEpigraphFeasible_canonicalTreeEpigraph`.
- **Leaf refinement & constraint preservation**: `liftRefineNode`, `refinedChildLeaf`,
  `unsplitLeaf`, `liftRefineNode_rootNode`, `leafProb_refinedChildLeaf`,
  `leafCondExp_refinedChildLeaf`, `leafProb_unsplitLeaf`, `leafCondExp_unsplitLeaf`,
  `leafCondExp_of_notMem_fixedCoords`, `sum_smul_leafCondExp_refinedChildLeaf`,
  `le_sum_mul_refinedChildLeaf_of_convexOn`, `sum_mul_refinedChildLeaf_le_of_concaveOn`,
  `sum_supportLeaf_refineLeaf`, `refineLeaf_epigraph_equiv`,
  `exists_strict_treeEpigraph_refinement_witness`.

## References

* Hugh Medal, Samuel Affar, *A Successive Refinement for Solving Stochastic Programs with
  Decision-Dependent Random Capacities*, arXiv:2409.08403 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Optimization

/-! ### 1. Dynamic tree-epigraph feasibility and bottom-up attainment -/

section EpigraphRecursion

/-- Root node address in `SupportNode T`. -/
def SupportNode.rootNode {n K : ℕ} : (T : SupportPartitionTree n K) → SupportNode T
  | .leaf => .root
  | .branch _ _ => .nodeHere

@[simp, grind =] lemma SupportNode.rootNode_leaf {n K : ℕ} :
    SupportNode.rootNode (.leaf : SupportPartitionTree n K) = .root := rfl

@[simp, grind =] lemma SupportNode.rootNode_branch {n K : ℕ} (i : Fin n)
    (c : Fin (K + 1) → SupportPartitionTree n K) :
    SupportNode.rootNode (.branch i c) = .nodeHere := rfl

/-- Recursive tree-epigraph feasibility for node variables `θ : SupportNode T → ℝ` and leaf
values `g : SupportLeaf T → ℝ`: at every internal node `(i, c)` reached via prefix,
`∑ κ, p i κ * θ (child κ) ≤ θ η`, and at every leaf `l`, `g l ≤ θ l.toNode`. -/
def IsTreeEpigraphFeasible {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) :
    (T : SupportPartitionTree n K) → (SupportLeaf T → ℝ) → (SupportNode T → ℝ) → Prop
  | .leaf, g, θ => g .here ≤ θ .root
  | .branch i c, g, θ =>
      (∑ κ : Fin (K + 1), p i κ * θ (.child κ (.rootNode (c κ)))) ≤ θ .nodeHere ∧
        ∀ κ : Fin (K + 1),
          IsTreeEpigraphFeasible p (c κ) (fun l ↦ g (.child κ l)) (fun η ↦ θ (.child κ η))

lemma isTreeEpigraphFeasible_def {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    (T : SupportPartitionTree n K) (g : SupportLeaf T → ℝ) (θ : SupportNode T → ℝ) :
    IsTreeEpigraphFeasible p T g θ = match T with
      | .leaf => g .here ≤ θ .root
      | .branch i c =>
          (∑ κ : Fin (K + 1), p i κ * θ (.child κ (.rootNode (c κ)))) ≤ θ .nodeHere ∧
            ∀ κ : Fin (K + 1),
              IsTreeEpigraphFeasible p (c κ) (fun l ↦ g (.child κ l)) (fun η ↦ θ (.child κ η)) := by
  cases T <;> rfl

@[simp, grind =] lemma isTreeEpigraphFeasible_leaf_iff {n K : ℕ}
    {p : Fin n → Fin (K + 1) → ℝ} {g : SupportLeaf (.leaf : SupportPartitionTree n K) → ℝ}
    {θ : SupportNode (.leaf : SupportPartitionTree n K) → ℝ} :
    IsTreeEpigraphFeasible p .leaf g θ ↔ g .here ≤ θ .root := Iff.rfl

@[simp, grind =] lemma isTreeEpigraphFeasible_branch_iff {n K : ℕ}
    {p : Fin n → Fin (K + 1) → ℝ} {i : Fin n}
    {c : Fin (K + 1) → SupportPartitionTree n K}
    {g : SupportLeaf (.branch i c) → ℝ} {θ : SupportNode (.branch i c) → ℝ} :
    IsTreeEpigraphFeasible p (.branch i c) g θ ↔
      (∑ κ : Fin (K + 1), p i κ * θ (.child κ (.rootNode (c κ)))) ≤ θ .nodeHere ∧
        ∀ κ : Fin (K + 1),
          IsTreeEpigraphFeasible p (c κ) (fun l ↦ g (.child κ l)) (fun η ↦ θ (.child κ η)) :=
  Iff.rfl

/-- Every tree-epigraph feasible assignment `θ` satisfies `∑ l, leafProb p T l * g l ≤ θ rootNode`.
-/
theorem sum_leafProb_mul_le_root {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ i : Fin n, ∀ κ : Fin (K + 1), 0 ≤ p i κ) :
    ∀ {T : SupportPartitionTree n K} {g : SupportLeaf T → ℝ} {θ : SupportNode T → ℝ},
      IsTreeEpigraphFeasible p T g θ →
      ∑ l : SupportLeaf T, leafProb p T l * g l ≤ θ (SupportNode.rootNode T)
  | .leaf, g, θ, hFeas => by
    rw [sum_supportLeaf_leaf, leafProb_leaf, one_mul, SupportNode.rootNode_leaf]
    exact hFeas
  | .branch i c, g, θ, hFeas => by
    rw [isTreeEpigraphFeasible_branch_iff] at hFeas
    rw [sum_supportLeaf_branch, SupportNode.rootNode_branch]
    have hSub : ∀ κ : Fin (K + 1),
        ∑ l : SupportLeaf (c κ), leafProb p (.branch i c) (.child κ l) * g (.child κ l) ≤
          p i κ * θ (.child κ (.rootNode (c κ))) := fun κ ↦ by
      have hCongr :
          ∑ l : SupportLeaf (c κ), leafProb p (.branch i c) (.child κ l) * g (.child κ l) =
            p i κ * ∑ l : SupportLeaf (c κ), leafProb p (c κ) l * g (.child κ l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [leafProb_branch, mul_assoc]
      rw [hCongr]
      exact mul_le_mul_of_nonneg_left (sum_leafProb_mul_le_root hp (hFeas.2 κ)) (hp i κ)
    exact (Finset.sum_le_sum fun κ _ ↦ hSub κ).trans hFeas.1

/-- Canonical bottom-up tree-epigraph assignment `canonicalTreeEpigraph p T g : SupportNode T → ℝ`
attaining equality at every internal node and leaf. -/
def canonicalTreeEpigraph {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) :
    (T : SupportPartitionTree n K) → (SupportLeaf T → ℝ) → SupportNode T → ℝ
  | .leaf, g, .root => g .here
  | .branch i c, g, .nodeHere =>
      ∑ κ : Fin (K + 1),
        p i κ * canonicalTreeEpigraph p (c κ) (fun l ↦ g (.child κ l)) (.rootNode (c κ))
  | .branch _ c, g, .child κ η =>
      canonicalTreeEpigraph p (c κ) (fun l ↦ g (.child κ l)) η

lemma canonicalTreeEpigraph_def {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    (T : SupportPartitionTree n K) (g : SupportLeaf T → ℝ) (η : SupportNode T) :
    canonicalTreeEpigraph p T g η = match T, η with
      | .leaf, .root => g .here
      | .branch i c, .nodeHere =>
          ∑ κ : Fin (K + 1),
            p i κ * canonicalTreeEpigraph p (c κ) (fun l ↦ g (.child κ l)) (.rootNode (c κ))
      | .branch _ c, .child κ η' =>
          canonicalTreeEpigraph p (c κ) (fun l ↦ g (.child κ l)) η' := by
  cases η <;> rfl

@[simp, grind =] lemma canonicalTreeEpigraph_leaf {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    (g : SupportLeaf (.leaf : SupportPartitionTree n K) → ℝ) :
    canonicalTreeEpigraph p .leaf g .root = g .here := rfl

@[simp, grind =] lemma canonicalTreeEpigraph_branch_root {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    {i : Fin n} {c : Fin (K + 1) → SupportPartitionTree n K}
    (g : SupportLeaf (.branch i c) → ℝ) :
    canonicalTreeEpigraph p (.branch i c) g .nodeHere =
      ∑ κ : Fin (K + 1),
        p i κ * canonicalTreeEpigraph p (c κ) (fun l ↦ g (.child κ l)) (.rootNode (c κ)) := rfl

@[simp, grind =] lemma canonicalTreeEpigraph_branch_child {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    {i : Fin n} {c : Fin (K + 1) → SupportPartitionTree n K}
    (g : SupportLeaf (.branch i c) → ℝ) (κ : Fin (K + 1)) (η : SupportNode (c κ)) :
    canonicalTreeEpigraph p (.branch i c) g (.child κ η) =
      canonicalTreeEpigraph p (c κ) (fun l ↦ g (.child κ l)) η := rfl

/-- At the root node, `canonicalTreeEpigraph p T g` attains `∑ l, leafProb p T l * g l`. -/
theorem canonicalTreeEpigraph_root_eq {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) :
    ∀ (T : SupportPartitionTree n K) (g : SupportLeaf T → ℝ),
      canonicalTreeEpigraph p T g (.rootNode T) = ∑ l : SupportLeaf T, leafProb p T l * g l
  | .leaf, g => by
    rw [sum_supportLeaf_leaf, leafProb_leaf, one_mul, SupportNode.rootNode_leaf,
      canonicalTreeEpigraph_leaf]
  | .branch i c, g => by
    rw [SupportNode.rootNode_branch, canonicalTreeEpigraph_branch_root, sum_supportLeaf_branch]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [canonicalTreeEpigraph_root_eq p (c κ) (fun l ↦ g (.child κ l)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [leafProb_branch, mul_assoc]

/-- The canonical assignment `canonicalTreeEpigraph p T g` is tree-epigraph feasible. -/
theorem isTreeEpigraphFeasible_canonicalTreeEpigraph {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) :
    ∀ (T : SupportPartitionTree n K) (g : SupportLeaf T → ℝ),
      IsTreeEpigraphFeasible p T g (canonicalTreeEpigraph p T g)
  | .leaf, g => le_rfl
  | .branch i c, g => by
    rw [isTreeEpigraphFeasible_branch_iff]
    refine ⟨le_rfl, fun κ ↦ ?_⟩
    exact isTreeEpigraphFeasible_canonicalTreeEpigraph p (c κ) (fun l ↦ g (.child κ l))

end EpigraphRecursion

/-! ### 2. Leaf splitting, dynamic constraint preservation, and refinement sums -/

section DynamicRefinement

/-- Self-branch simplification helper for `SupportPartitionTree.refineLeaf`. -/
lemma refineLeaf_branch_self_eq {n K : ℕ} {c : Fin (K + 1) → SupportPartitionTree n K}
    (κ : Fin (K + 1)) (l : SupportLeaf (c κ)) (i : Fin n) :
    (if κ = κ then SupportPartitionTree.refineLeaf (c κ) l i else c κ) =
      SupportPartitionTree.refineLeaf (c κ) l i := by
  simp

/-- Off-branch simplification helper for `SupportPartitionTree.refineLeaf`. -/
lemma refineLeaf_branch_ne_eq {n K : ℕ} {c : Fin (K + 1) → SupportPartitionTree n K}
    {κ κ' : Fin (K + 1)} (h : κ' ≠ κ) (l : SupportLeaf (c κ)) (i : Fin n) :
    (if κ' = κ then SupportPartitionTree.refineLeaf (c κ) l i else c κ') = c κ' := by
  simp [h]

/-- Embedding of `SupportNode T` into `SupportNode (T.refineLeaf l i)`. -/
def liftRefineNode {n K : ℕ} :
    {T : SupportPartitionTree n K} → (l : SupportLeaf T) → (i : Fin n) →
      SupportNode T → SupportNode (T.refineLeaf l i)
  | .leaf, .here, _, .root => .nodeHere
  | .branch _ _, .child _ _, _, .nodeHere => .nodeHere
  | .branch _ c, .child κ l, i, .child κ' η =>
      if h : κ' = κ then
        .child κ (cast (congrArg SupportNode (refineLeaf_branch_self_eq κ l i).symm)
          (liftRefineNode l i (cast (congrArg SupportNode (congrArg c h)) η)))
      else
        .child κ' (cast (congrArg SupportNode (refineLeaf_branch_ne_eq h l i).symm) η)

/-- The `κ`-th child leaf created when splitting `l` of `T` on coordinate `i`. -/
def refinedChildLeaf {n K : ℕ} :
    {T : SupportPartitionTree n K} → (l : SupportLeaf T) → (i : Fin n) → Fin (K + 1) →
      SupportLeaf (T.refineLeaf l i)
  | .leaf, .here, _, κ => .child κ .here
  | .branch _ _, .child κ l, i, κ' =>
      .child κ (cast (congrArg SupportLeaf (refineLeaf_branch_self_eq κ l i).symm)
        (refinedChildLeaf l i κ'))

/-- Canonical embedding of every leaf `l' ≠ l` of `T` into `SupportLeaf (T.refineLeaf l i)`. -/
def unsplitLeaf {n K : ℕ} :
    {T : SupportPartitionTree n K} → (l : SupportLeaf T) → (i : Fin n) →
      {l' : SupportLeaf T // l' ≠ l} → SupportLeaf (T.refineLeaf l i)
  | .leaf, .here, _, ⟨.here, h⟩ => absurd rfl h
  | .branch _ c, .child κ₀ l₀, i, ⟨.child κ' l', h⟩ =>
      if hEq : κ' = κ₀ then
        .child κ₀ (cast (congrArg SupportLeaf (refineLeaf_branch_self_eq κ₀ l₀ i).symm)
          (unsplitLeaf l₀ i ⟨cast (congrArg SupportLeaf (congrArg c hEq)) l', fun hEq' ↦ by
            apply h
            subst hEq
            rw [cast_eq] at hEq'
            subst hEq'
            rfl⟩))
      else
        .child κ' (cast (congrArg SupportLeaf (refineLeaf_branch_ne_eq hEq l₀ i).symm) l')

private lemma unsplitLeaf_branch_self {n K : ℕ} {j : Fin n}
    {c : Fin (K + 1) → SupportPartitionTree n K} (κ₀ : Fin (K + 1)) (l₀ l' : SupportLeaf (c κ₀))
    (i : Fin n) (h : SupportLeaf.child κ₀ l' ≠ SupportLeaf.child κ₀ l₀) :
    unsplitLeaf (.child κ₀ l₀ : SupportLeaf (.branch j c)) i ⟨.child κ₀ l', h⟩ =
      .child κ₀ (cast (congrArg SupportLeaf (refineLeaf_branch_self_eq κ₀ l₀ i).symm)
        (unsplitLeaf l₀ i ⟨l', fun hEq ↦ h (by subst hEq; rfl)⟩)) := by
  simp only [unsplitLeaf, ↓reduceDIte, cast_eq]; rfl

private lemma unsplitLeaf_branch_ne {n K : ℕ} {j : Fin n}
    {c : Fin (K + 1) → SupportPartitionTree n K} {κ₀ κ' : Fin (K + 1)} (hEq : κ' ≠ κ₀)
    (l₀ : SupportLeaf (c κ₀)) (l' : SupportLeaf (c κ')) (i : Fin n)
    (h : SupportLeaf.child κ' l' ≠ SupportLeaf.child κ₀ l₀) :
    unsplitLeaf (.child κ₀ l₀ : SupportLeaf (.branch j c)) i ⟨.child κ' l', h⟩ =
      .child κ' (cast (congrArg SupportLeaf (refineLeaf_branch_ne_eq hEq l₀ i).symm) l') := by
  simp only [unsplitLeaf, hEq, ↓reduceDIte]; rfl

/-- Lifting the root node of `T` under `refineLeaf l i` lands at the root node of
`T.refineLeaf l i`. -/
theorem liftRefineNode_rootNode {n K : ℕ} :
    ∀ {T : SupportPartitionTree n K} (l : SupportLeaf T) (i : Fin n),
      liftRefineNode l i (.rootNode T) = .rootNode (T.refineLeaf l i)
  | .leaf, .here, _ => rfl
  | .branch _ _, .child _ _, _ => rfl

private lemma leafProb_cast {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    {T₁ T₂ : SupportPartitionTree n K} (h : T₁ = T₂) (a : SupportLeaf T₁) :
    leafProb p T₂ (cast (congrArg SupportLeaf h) a) = leafProb p T₁ a := by
  subst h; rfl

/-- Product probability of a split child leaf `refinedChildLeaf l i κ` factors as
`leafProb p T l * p i κ`. -/
theorem leafProb_refinedChildLeaf {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) :
    ∀ {T : SupportPartitionTree n K} (l : SupportLeaf T) (i : Fin n) (κ : Fin (K + 1)),
      leafProb p (T.refineLeaf l i) (refinedChildLeaf l i κ) = leafProb p T l * p i κ
  | .leaf, .here, i, κ => by
    have h1 : leafProb p (SupportPartitionTree.refineLeaf .leaf .here i)
        (refinedChildLeaf .here i κ) =
        leafProb p (.branch i (fun _ ↦ .leaf)) (.child κ .here) := rfl
    rw [h1, leafProb_branch, leafProb_leaf, mul_one, one_mul]
  | .branch j c, .child κ₀ l', i, κ => by
    have ih := leafProb_refinedChildLeaf p l' i κ
    have h1 : leafProb p ((SupportPartitionTree.branch j c).refineLeaf (.child κ₀ l') i)
        (refinedChildLeaf (.child κ₀ l') i κ) =
        leafProb p (.branch j (fun κ' ↦ if κ' = κ₀ then (c κ₀).refineLeaf l' i else c κ'))
          (.child κ₀ (cast (congrArg SupportLeaf (refineLeaf_branch_self_eq κ₀ l' i).symm)
            (refinedChildLeaf l' i κ))) := rfl
    rw [h1, leafProb_branch, leafProb_cast p (refineLeaf_branch_self_eq κ₀ l' i).symm, ih,
      leafProb_branch, mul_assoc]

private lemma leafCondExp_cast {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    {T₁ T₂ : SupportPartitionTree n K} (h : T₁ = T₂) (a : SupportLeaf T₁) :
    leafCondExp p T₂ (cast (congrArg SupportLeaf h) a) = leafCondExp p T₁ a := by
  subst h; rfl

/-- Conditional expectation of a split child leaf `refinedChildLeaf l i κ` updates coordinate `i`
to `(κ : ℝ)` whenever `i ∉ l.fixedCoords`. -/
theorem leafCondExp_refinedChildLeaf {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) :
    ∀ {T : SupportPartitionTree n K} (l : SupportLeaf T) {i : Fin n},
      i ∉ l.fixedCoords → ∀ (κ : Fin (K + 1)),
      leafCondExp p (T.refineLeaf l i) (refinedChildLeaf l i κ) =
        Function.update (leafCondExp p T l) i (κ : ℝ)
  | .leaf, .here, i, _, κ => by
    have h1 : leafCondExp p (SupportPartitionTree.refineLeaf .leaf .here i)
        (refinedChildLeaf .here i κ) =
        leafCondExp p (.branch i (fun _ ↦ .leaf)) (.child κ .here) := rfl
    rw [h1, leafCondExp_branch, leafCondExp_leaf]
  | .branch j c, .child κ₀ l', i, hi, κ => by
    rw [SupportLeaf.fixedCoords_child, Finset.mem_insert, not_or] at hi
    have ih := leafCondExp_refinedChildLeaf p l' hi.2 κ
    have h1 : leafCondExp p ((SupportPartitionTree.branch j c).refineLeaf (.child κ₀ l') i)
        (refinedChildLeaf (.child κ₀ l') i κ) =
        leafCondExp p (.branch j (fun κ' ↦ if κ' = κ₀ then (c κ₀).refineLeaf l' i else c κ'))
          (.child κ₀ (cast (congrArg SupportLeaf (refineLeaf_branch_self_eq κ₀ l' i).symm)
            (refinedChildLeaf l' i κ))) := rfl
    rw [h1, leafCondExp_branch, leafCondExp_cast p (refineLeaf_branch_self_eq κ₀ l' i).symm, ih,
      leafCondExp_branch, Function.update_comm (Ne.symm hi.1)]

/-- Unsplit leaves preserve `leafProb p` under `T.refineLeaf l i`. -/
theorem leafProb_unsplitLeaf {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) :
    ∀ {T : SupportPartitionTree n K} (l : SupportLeaf T) (i : Fin n)
      (l' : {x : SupportLeaf T // x ≠ l}),
      leafProb p (T.refineLeaf l i) (unsplitLeaf l i l') = leafProb p T l'.val
  | .leaf, .here, _, ⟨.here, h⟩ => absurd rfl h
  | .branch j c, .child κ₀ l₀, i, ⟨.child κ' l', h⟩ => by
    by_cases hEq : κ' = κ₀
    · subst hEq
      have hSub := unsplitLeaf_branch_self (j := j) κ' l₀ l' i h
      have hLHS :
          leafProb p ((SupportPartitionTree.branch j c).refineLeaf (.child κ' l₀) i)
              (unsplitLeaf (.child κ' l₀ : SupportLeaf (.branch j c)) i ⟨.child κ' l', h⟩) =
            leafProb p (.branch j (fun κ'' ↦ if κ'' = κ' then (c κ').refineLeaf l₀ i else c κ''))
              (.child κ' (cast (congrArg SupportLeaf (refineLeaf_branch_self_eq κ' l₀ i).symm)
                (unsplitLeaf l₀ i ⟨l', fun hEq' ↦ h (by subst hEq'; rfl)⟩))) := by
        rw [hSub]
        rfl
      rw [hLHS, leafProb_branch, leafProb_cast p (refineLeaf_branch_self_eq κ' l₀ i).symm,
        leafProb_unsplitLeaf p l₀ i _, leafProb_branch]
    · have hSub := unsplitLeaf_branch_ne (j := j) hEq l₀ l' i h
      have hLHS :
          leafProb p ((SupportPartitionTree.branch j c).refineLeaf (.child κ₀ l₀) i)
              (unsplitLeaf (.child κ₀ l₀ : SupportLeaf (.branch j c)) i ⟨.child κ' l', h⟩) =
            leafProb p (.branch j (fun κ'' ↦ if κ'' = κ₀ then (c κ₀).refineLeaf l₀ i else c κ''))
              (.child κ' (cast (congrArg SupportLeaf (refineLeaf_branch_ne_eq hEq l₀ i).symm)
                l')) := by
        rw [hSub]
        rfl
      rw [hLHS, leafProb_branch, leafProb_cast p (refineLeaf_branch_ne_eq hEq l₀ i).symm,
        leafProb_branch]

/-- Unsplit leaves preserve `leafCondExp p` under `T.refineLeaf l i`. -/
theorem leafCondExp_unsplitLeaf {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) :
    ∀ {T : SupportPartitionTree n K} (l : SupportLeaf T) (i : Fin n)
      (l' : {x : SupportLeaf T // x ≠ l}),
      leafCondExp p (T.refineLeaf l i) (unsplitLeaf l i l') = leafCondExp p T l'.val
  | .leaf, .here, _, ⟨.here, h⟩ => absurd rfl h
  | .branch j c, .child κ₀ l₀, i, ⟨.child κ' l', h⟩ => by
    by_cases hEq : κ' = κ₀
    · subst hEq
      have hSub := unsplitLeaf_branch_self (j := j) κ' l₀ l' i h
      have hLHS :
          leafCondExp p ((SupportPartitionTree.branch j c).refineLeaf (.child κ' l₀) i)
              (unsplitLeaf (.child κ' l₀ : SupportLeaf (.branch j c)) i ⟨.child κ' l', h⟩) =
            leafCondExp p
                (.branch j (fun κ'' ↦ if κ'' = κ' then (c κ').refineLeaf l₀ i else c κ''))
              (.child κ' (cast (congrArg SupportLeaf (refineLeaf_branch_self_eq κ' l₀ i).symm)
                (unsplitLeaf l₀ i ⟨l', fun hEq' ↦ h (by subst hEq'; rfl)⟩))) := by
        rw [hSub]
        rfl
      rw [hLHS, leafCondExp_branch, leafCondExp_cast p (refineLeaf_branch_self_eq κ' l₀ i).symm,
        leafCondExp_unsplitLeaf p l₀ i _, leafCondExp_branch]
    · have hSub := unsplitLeaf_branch_ne (j := j) hEq l₀ l' i h
      have hLHS :
          leafCondExp p ((SupportPartitionTree.branch j c).refineLeaf (.child κ₀ l₀) i)
              (unsplitLeaf (.child κ₀ l₀ : SupportLeaf (.branch j c)) i ⟨.child κ' l', h⟩) =
            leafCondExp p
                (.branch j (fun κ'' ↦ if κ'' = κ₀ then (c κ₀).refineLeaf l₀ i else c κ''))
              (.child κ' (cast (congrArg SupportLeaf (refineLeaf_branch_ne_eq hEq l₀ i).symm)
                l')) := by
        rw [hSub]
        rfl
      rw [hLHS, leafCondExp_branch, leafCondExp_cast p (refineLeaf_branch_ne_eq hEq l₀ i).symm,
        leafCondExp_branch]

/-- On any coordinate `i ∉ l.fixedCoords`, the leaf conditional expectation `leafCondExp p T l i`
equals the marginal expectation `prodExpectation p i`. -/
theorem leafCondExp_of_notMem_fixedCoords {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ) :
    ∀ {T : SupportPartitionTree n K} (l : SupportLeaf T) {i : Fin n},
      i ∉ l.fixedCoords → leafCondExp p T l i = prodExpectation p i
  | .leaf, .here, _, _ => rfl
  | .branch _ _, .child _ l', i, hi => by
    rw [SupportLeaf.fixedCoords_child, Finset.mem_insert, not_or] at hi
    rw [leafCondExp_branch, Function.update_of_ne hi.1]
    exact leafCondExp_of_notMem_fixedCoords p l' hi.2

/-- Splitting leaf `l` on an unfixed coordinate `i ∉ l.fixedCoords` preserves the conditional mean:
the `p i`-weighted convex combination of child conditional expectations equals `leafCondExp p T l`.
-/
theorem sum_smul_leafCondExp_refinedChildLeaf {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    {i : Fin n} (hp : IsProbWeights (p i)) {T : SupportPartitionTree n K} (l : SupportLeaf T)
    (hi : i ∉ l.fixedCoords) :
    ∑ κ : Fin (K + 1), p i κ • leafCondExp p (T.refineLeaf l i) (refinedChildLeaf l i κ) =
      leafCondExp p T l := by
  ext m
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, leafCondExp_refinedChildLeaf p l hi]
  by_cases hm : m = i
  · subst hm
    simp only [Function.update_self, leafCondExp_of_notMem_fixedCoords p l hi,
      prodExpectation_apply]
    refine Finset.sum_congr rfl fun κ _ ↦ mul_comm _ _
  · simp only [Function.update_of_ne hm, ← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- One-step convex Jensen lower bound when splitting leaf `l` along `i ∉ l.fixedCoords`. -/
theorem le_sum_mul_refinedChildLeaf_of_convexOn {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ j : Fin n, IsProbWeights (p j)) {T : SupportPartitionTree n K} (l : SupportLeaf T)
    {i : Fin n} (hi : i ∉ l.fixedCoords) {Θ : (Fin n → ℝ) → ℝ}
    (hΘ : ConvexOn ℝ (supportBox n K) Θ) :
    Θ (leafCondExp p T l) ≤
      ∑ κ : Fin (K + 1),
        p i κ * Θ (leafCondExp p (T.refineLeaf l i) (refinedChildLeaf l i κ)) := by
  have hMem : ∀ κ ∈ (Finset.univ : Finset (Fin (K + 1))),
      leafCondExp p (T.refineLeaf l i) (refinedChildLeaf l i κ) ∈ supportBox n K :=
    fun _ _ ↦ leafCondExp_mem_box hp _
  have hJ := hΘ.map_sum_le (fun κ _ ↦ (hp i).nonneg κ) (hp i).sum_eq_one hMem
  rw [sum_smul_leafCondExp_refinedChildLeaf (hp i) l hi] at hJ
  simpa only [smul_eq_mul] using hJ

/-- One-step concave Jensen upper bound when splitting leaf `l` along `i ∉ l.fixedCoords`. -/
theorem sum_mul_refinedChildLeaf_le_of_concaveOn {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ j : Fin n, IsProbWeights (p j)) {T : SupportPartitionTree n K} (l : SupportLeaf T)
    {i : Fin n} (hi : i ∉ l.fixedCoords) {Θtilde : (Fin n → ℝ) → ℝ}
    (hΘtilde : ConcaveOn ℝ (supportBox n K) Θtilde) :
    ∑ κ : Fin (K + 1),
        p i κ * Θtilde (leafCondExp p (T.refineLeaf l i) (refinedChildLeaf l i κ)) ≤
      Θtilde (leafCondExp p T l) := by
  have h := le_sum_mul_refinedChildLeaf_of_convexOn hp l hi hΘtilde.neg
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h
  linarith

private def branchLeafNeEquiv {n K : ℕ} {j : Fin n}
    {c : Fin (K + 1) → SupportPartitionTree n K} (κ₀ : Fin (K + 1)) (l₀ : SupportLeaf (c κ₀)) :
    {x : SupportLeaf (.branch j c) // x ≠ .child κ₀ l₀} ≃
      {x : SupportLeaf (c κ₀) // x ≠ l₀} ⊕
        Σ κ' : {κ : Fin (K + 1) // κ ≠ κ₀}, SupportLeaf (c κ'.val)
  where
  toFun
    | ⟨.child κ' y, h⟩ =>
        if hEq : κ' = κ₀ then
          Sum.inl ⟨cast (congrArg SupportLeaf (congrArg c hEq)) y, fun hEq' ↦ by
            apply h
            subst hEq
            rw [cast_eq] at hEq'
            subst hEq'
            rfl⟩
        else
          Sum.inr ⟨⟨κ', hEq⟩, y⟩
  invFun
    | Sum.inl ⟨y, hy⟩ => ⟨.child κ₀ y, fun hC ↦ by
        injection hC with _ _ _ hY
        exact hy hY⟩
    | Sum.inr ⟨⟨κ', hNe⟩, y⟩ => ⟨.child κ' y, fun hC ↦ hNe (by injection hC)⟩
  left_inv
    | ⟨.child κ' y, h⟩ => by
        dsimp only
        by_cases hEq : κ' = κ₀
        · subst hEq
          simp only [↓reduceDIte, cast_eq]
        · simp only [hEq, ↓reduceDIte]
  right_inv
    | Sum.inl ⟨y, hy⟩ => by simp only [↓reduceDIte, cast_eq]
    | Sum.inr ⟨⟨κ', hNe⟩, y⟩ => by simp only [hNe, ↓reduceDIte]

/-- Exact leaf-sum decomposition under splitting leaf `l` along coordinate `i`. -/
theorem sum_supportLeaf_refineLeaf {n K : ℕ} {M : Type*} [AddCommMonoid M] :
    ∀ {T : SupportPartitionTree n K} (l : SupportLeaf T) (i : Fin n)
      (f' : SupportLeaf (T.refineLeaf l i) → M),
      ∑ a : SupportLeaf (T.refineLeaf l i), f' a =
        (∑ l' : {x : SupportLeaf T // x ≠ l}, f' (unsplitLeaf l i l')) +
          ∑ κ : Fin (K + 1), f' (refinedChildLeaf l i κ)
  | .leaf, .here, i, f' => by
    have hEmpty : IsEmpty {x : SupportLeaf (.leaf : SupportPartitionTree n K) // x ≠ .here} :=
      ⟨fun ⟨x, hx⟩ ↦ by cases x; exact hx rfl⟩
    have hZero :
        (∑ l' : {x : SupportLeaf (.leaf : SupportPartitionTree n K) // x ≠ .here},
          f' (unsplitLeaf .here i l')) = 0 :=
      Fintype.sum_empty _
    rw [hZero, zero_add]
    let e : Fin (K + 1) ≃ SupportLeaf (SupportPartitionTree.refineLeaf .leaf .here i) :=
      { toFun := fun κ ↦ refinedChildLeaf .here i κ
        invFun := fun a ↦
          match (castLeaf (SupportPartitionTree.refineLeaf_leaf i) a) with
          | .child κ .here => κ
        left_inv := fun _ ↦ rfl
        right_inv := fun a ↦ by
          let e0 := castLeaf (SupportPartitionTree.refineLeaf_leaf (n := n) (K := K) i)
          obtain ⟨b, rfl⟩ := e0.symm.surjective a
          cases b with
          | child κ b' =>
            cases b'
            rfl }
    exact (Fintype.sum_equiv e (fun κ ↦ f' (e κ)) f' (fun _ ↦ rfl)).symm
  | .branch j c, .child κ₀ l₀, i, f' => by
    classical
    let c' : Fin (K + 1) → SupportPartitionTree n K :=
      fun κ' ↦ if κ' = κ₀ then (c κ₀).refineLeaf l₀ i else c κ'
    have hEqT : SupportPartitionTree.refineLeaf (.branch j c) (.child κ₀ l₀) i =
        .branch j c' := rfl
    let fB : SupportLeaf (.branch j c') → M :=
      fun a ↦ f' (cast (congrArg SupportLeaf hEqT.symm) a)
    have hEqSum :
        ∑ a : SupportLeaf ((SupportPartitionTree.branch j c).refineLeaf (.child κ₀ l₀) i), f' a =
          ∑ a : SupportLeaf (.branch j c'), fB a :=
      (Fintype.sum_equiv (castLeaf hEqT) _ fB
        (fun _ ↦ by
          simp only [fB, castLeaf_apply]
          exact congrArg f' (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)).symm))).symm
    rw [hEqSum, sum_supportLeaf_branch j c' fB,
      ← Finset.add_sum_erase Finset.univ (fun κ' ↦ ∑ x : SupportLeaf (c' κ'), fB (.child κ' x))
        (Finset.mem_univ κ₀)]
    let e0 : SupportLeaf (c' κ₀) ≃ SupportLeaf ((c κ₀).refineLeaf l₀ i) :=
      castLeaf (refineLeaf_branch_self_eq κ₀ l₀ i)
    have hSelf :
        ∑ x : SupportLeaf (c' κ₀), fB (.child κ₀ x) =
          (∑ l' : {x : SupportLeaf (c κ₀) // x ≠ l₀},
            fB (.child κ₀ (cast (congrArg SupportLeaf (refineLeaf_branch_self_eq κ₀ l₀ i).symm)
              (unsplitLeaf l₀ i l')))) +
            ∑ κ : Fin (K + 1), f' (refinedChildLeaf (.child κ₀ l₀) i κ) := by
      rw [Fintype.sum_equiv e0 _ (fun x ↦ fB (.child κ₀
        (cast (congrArg SupportLeaf (refineLeaf_branch_self_eq κ₀ l₀ i).symm) x)))
        (fun x ↦ by
          dsimp only [e0]
          rw [castLeaf_apply]
          exact congrArg (fun z ↦ fB (.child κ₀ z))
            (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)).symm))]
      have hRec := sum_supportLeaf_refineLeaf l₀ i (fun x ↦ fB (.child κ₀
        (cast (congrArg SupportLeaf (refineLeaf_branch_self_eq κ₀ l₀ i).symm) x)))
      rw [hRec]
      rfl
    have hRest :
        ∑ κ' ∈ Finset.univ.erase κ₀, ∑ x : SupportLeaf (c' κ'), fB (.child κ' x) =
          ∑ κ' : {κ : Fin (K + 1) // κ ≠ κ₀}, ∑ x : SupportLeaf (c κ'.val),
            fB (.child κ'.val
              (cast (congrArg SupportLeaf
                (refineLeaf_branch_ne_eq κ'.property l₀ i).symm) x)) := by
      have hSub :
          ∑ κ' : {κ : Fin (K + 1) // κ ≠ κ₀}, ∑ x : SupportLeaf (c' κ'.val),
              fB (.child κ'.val x) =
            ∑ κ' ∈ Finset.univ.erase κ₀, ∑ x : SupportLeaf (c' κ'), fB (.child κ' x) :=
        (Finset.sum_subtype (Finset.univ.erase κ₀)
          (fun _ ↦ by simp only [Finset.mem_erase, Finset.mem_univ, and_true])
          (fun κ' ↦ ∑ x : SupportLeaf (c' κ'), fB (.child κ' x))).symm
      rw [← hSub]
      refine Finset.sum_congr rfl fun κ' _ ↦ ?_
      let eNe : SupportLeaf (c' κ'.val) ≃ SupportLeaf (c κ'.val) :=
        castLeaf (refineLeaf_branch_ne_eq κ'.property l₀ i)
      exact Fintype.sum_equiv eNe _ _ fun x ↦ by
        dsimp only [eNe]
        rw [castLeaf_apply]
        exact congrArg (fun z ↦ fB (.child κ'.val z))
          (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)).symm)
    have hRHS :
        ∑ l' : {x : SupportLeaf (.branch j c) // x ≠ .child κ₀ l₀},
            f' (unsplitLeaf (.child κ₀ l₀) i l') =
          (∑ l' : {x : SupportLeaf (c κ₀) // x ≠ l₀},
            fB (.child κ₀ (cast (congrArg SupportLeaf (refineLeaf_branch_self_eq κ₀ l₀ i).symm)
              (unsplitLeaf l₀ i l')))) +
            ∑ κ' : {κ : Fin (K + 1) // κ ≠ κ₀}, ∑ x : SupportLeaf (c κ'.val),
              fB (.child κ'.val
                (cast (congrArg SupportLeaf
                  (refineLeaf_branch_ne_eq κ'.property l₀ i).symm) x)) := by
      rw [Fintype.sum_equiv (branchLeafNeEquiv κ₀ l₀) _
          (Sum.elim
            (fun l' ↦ fB (.child κ₀
              (cast (congrArg SupportLeaf (refineLeaf_branch_self_eq κ₀ l₀ i).symm)
                (unsplitLeaf l₀ i l'))))
            (fun p ↦ fB (.child p.1.val
              (cast (congrArg SupportLeaf
                (refineLeaf_branch_ne_eq p.1.property l₀ i).symm) p.2))))
          (fun x ↦ ?_),
        Fintype.sum_sum_type, Fintype.sum_sigma]
      · rfl
      · rcases x with ⟨x', hx'⟩
        cases x' with
        | child κ' y =>
          dsimp only [branchLeafNeEquiv, Equiv.coe_fn_mk]
          by_cases hEq : κ' = κ₀
          · subst hEq
            simp only [↓reduceDIte, Sum.elim_inl, cast_eq]
            rw [unsplitLeaf_branch_self (j := j)]
            exact congrArg f' (eq_of_heq (cast_heq _ _).symm)
          · simp only [hEq, ↓reduceDIte, Sum.elim_inr]
            rw [unsplitLeaf_branch_ne (j := j) hEq]
            exact congrArg f' (eq_of_heq (cast_heq _ _).symm)
    rw [hSelf, hRest, hRHS]
    abel_nf

private lemma isTreeEpigraphFeasible_cast {n K : ℕ} (p : Fin n → Fin (K + 1) → ℝ)
    {T₁ T₂ : SupportPartitionTree n K} (h : T₁ = T₂)
    (g₁ : SupportLeaf T₁ → ℝ) (θ₁ : SupportNode T₁ → ℝ) :
    IsTreeEpigraphFeasible p T₁ g₁ θ₁ →
      IsTreeEpigraphFeasible p T₂
        (fun a ↦ g₁ (cast (congrArg SupportLeaf h.symm) a))
        (fun η ↦ θ₁ (cast (congrArg SupportNode h.symm) η)) := by
  subst h; exact id

private lemma liftRefineNode_branch_child_self {n K : ℕ} {j : Fin n}
    {c : Fin (K + 1) → SupportPartitionTree n K} (κ : Fin (K + 1)) (l : SupportLeaf (c κ))
    (i : Fin n) (η : SupportNode (c κ)) :
    liftRefineNode (.child κ l : SupportLeaf (.branch j c)) i (.child κ η) =
      .child κ (cast (congrArg SupportNode (refineLeaf_branch_self_eq κ l i).symm)
        (liftRefineNode l i η)) := by
  have h1 :
      liftRefineNode (.child κ l : SupportLeaf (.branch j c)) i (.child κ η) =
        if h : κ = κ then
          SupportNode.child κ
            (cast (congrArg SupportNode (refineLeaf_branch_self_eq κ l i).symm)
              (liftRefineNode l i (cast (congrArg SupportNode (congrArg c h)) η)))
        else
          SupportNode.child κ
            (cast (congrArg SupportNode (refineLeaf_branch_ne_eq h l i).symm) η) :=
    rfl
  rw [h1]
  simp only [↓reduceDIte, cast_eq]
  rfl

private lemma isTreeEpigraphFeasible_refineLeaf_branch {n K : ℕ}
    {p : Fin n → Fin (K + 1) → ℝ} {j : Fin n} {c : Fin (K + 1) → SupportPartitionTree n K}
    {κ₀ : Fin (K + 1)} {l' : SupportLeaf (c κ₀)} {i : Fin n}
    {g' : SupportLeaf (.branch j fun κ' ↦ if κ' = κ₀ then (c κ₀).refineLeaf l' i else c κ') → ℝ}
    {θ' : SupportNode (.branch j fun κ' ↦ if κ' = κ₀ then (c κ₀).refineLeaf l' i else c κ') → ℝ}
    (hFeas :
      IsTreeEpigraphFeasible p
        (.branch j fun κ' ↦ if κ' = κ₀ then (c κ₀).refineLeaf l' i else c κ') g' θ') :
    IsTreeEpigraphFeasible p ((c κ₀).refineLeaf l' i)
      (fun a ↦
        g' (.child κ₀ (cast (congrArg SupportLeaf (refineLeaf_branch_self_eq κ₀ l' i).symm) a)))
      (fun η ↦
        θ' (.child κ₀ (cast (congrArg SupportNode (refineLeaf_branch_self_eq κ₀ l' i).symm) η))) :=
  isTreeEpigraphFeasible_cast p (refineLeaf_branch_self_eq κ₀ l' i) _ _
    ((isTreeEpigraphFeasible_branch_iff.mp hFeas).2 κ₀)

private lemma refinedChildLeaf_eq_le {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ j : Fin n, ∀ κ : Fin (K + 1), 0 ≤ p j κ) :
    ∀ {T : SupportPartitionTree n K} (l : SupportLeaf T) (i : Fin n)
      (g' : SupportLeaf (T.refineLeaf l i) → ℝ) (θ' : SupportNode (T.refineLeaf l i) → ℝ),
      IsTreeEpigraphFeasible p (T.refineLeaf l i) g' θ' →
      ∑ κ : Fin (K + 1), p i κ * g' (refinedChildLeaf l i κ) ≤ θ' (liftRefineNode l i l.toNode)
  | .leaf, .here, i, g', θ', hFeas => by
    have hEq := SupportPartitionTree.refineLeaf_leaf (n := n) (K := K) i
    let g'' : SupportLeaf (.branch i (fun _ : Fin (K + 1) ↦ .leaf)) → ℝ :=
      fun a ↦ g' (cast (congrArg SupportLeaf hEq.symm) a)
    let θ'' : SupportNode (.branch i (fun _ : Fin (K + 1) ↦ .leaf)) → ℝ :=
      fun η ↦ θ' (cast (congrArg SupportNode hEq.symm) η)
    have hFeas' : IsTreeEpigraphFeasible p (.branch i (fun _ ↦ .leaf)) g'' θ'' :=
      isTreeEpigraphFeasible_cast p hEq g' θ' hFeas
    rw [isTreeEpigraphFeasible_branch_iff] at hFeas'
    have hSum :
        ∑ κ : Fin (K + 1), p i κ * g'' (.child κ .here) ≤
          ∑ κ : Fin (K + 1), p i κ * θ'' (.child κ .root) :=
      Finset.sum_le_sum fun κ _ ↦ mul_le_mul_of_nonneg_left (hFeas'.2 κ) (hp i κ)
    have hRes := hSum.trans hFeas'.1
    have hLhs : ∀ κ : Fin (K + 1), g'' (.child κ .here) = g' (refinedChildLeaf .here i κ) :=
      fun κ ↦ rfl
    have hRhs : θ'' .nodeHere = θ' (liftRefineNode .here i SupportLeaf.here.toNode) := rfl
    simpa only [hLhs, hRhs] using hRes
  | .branch j c, .child κ₀ l', i, g', θ', hFeas => by
    have hEq := refineLeaf_branch_self_eq κ₀ l' i
    let g'' : SupportLeaf (SupportPartitionTree.refineLeaf (c κ₀) l' i) → ℝ :=
      fun a ↦ g' (.child κ₀ (cast (congrArg SupportLeaf hEq.symm) a))
    let θ'' : SupportNode (SupportPartitionTree.refineLeaf (c κ₀) l' i) → ℝ :=
      fun η ↦ θ' (.child κ₀ (cast (congrArg SupportNode hEq.symm) η))
    have hFeasSub :
        IsTreeEpigraphFeasible p (SupportPartitionTree.refineLeaf (c κ₀) l' i) g'' θ'' :=
      isTreeEpigraphFeasible_refineLeaf_branch hFeas
    have ih := refinedChildLeaf_eq_le hp l' i g'' θ'' hFeasSub
    have hLhs :
        ∑ κ : Fin (K + 1), p i κ * g' (refinedChildLeaf (.child κ₀ l') i κ) =
          ∑ κ : Fin (K + 1), p i κ * g'' (refinedChildLeaf l' i κ) := rfl
    have hRhs :
        θ' (liftRefineNode (.child κ₀ l') i (SupportLeaf.child κ₀ l').toNode) =
          θ'' (liftRefineNode l' i l'.toNode) := by
      rw [SupportLeaf.toNode_child, liftRefineNode_branch_child_self]
    rw [hLhs, hRhs]
    exact ih

/-- **Dynamic refinement constraint preservation**: splitting leaf `l` of `T` on coordinate `i`
to `T' = T.refineLeaf l i` preserves epigraph feasibility of every `θ' : SupportNode T' → ℝ`
together with the retained historical leaf constraint `g l ≤ θ' (liftRefineNode l i l.toNode)`, and
canonical bottom-up attainment yields the exact same infimal root value
`∑ l', leafProb p T' l' * g' l'`. -/
theorem refineLeaf_epigraph_equiv {n K : ℕ} {p : Fin n → Fin (K + 1) → ℝ}
    (hp : ∀ j : Fin n, ∀ κ : Fin (K + 1), 0 ≤ p j κ)
    {T : SupportPartitionTree n K} (l : SupportLeaf T) {i : Fin n}
    {g : SupportLeaf T → ℝ} {g' : SupportLeaf (T.refineLeaf l i) → ℝ}
    (hSplit : g l ≤ ∑ κ : Fin (K + 1), p i κ * g' (refinedChildLeaf l i κ)) :
    (∀ θ' : SupportNode (T.refineLeaf l i) → ℝ,
      IsTreeEpigraphFeasible p (T.refineLeaf l i) g' θ' →
        g l ≤ θ' (liftRefineNode l i l.toNode)) ∧
      (let θStar := canonicalTreeEpigraph p (T.refineLeaf l i) g'
       IsTreeEpigraphFeasible p (T.refineLeaf l i) g' θStar ∧
         g l ≤ θStar (liftRefineNode l i l.toNode) ∧
         θStar (.rootNode (T.refineLeaf l i)) =
           ∑ l' : SupportLeaf (T.refineLeaf l i), leafProb p (T.refineLeaf l i) l' * g' l') := by
  have hRetain : ∀ θ' : SupportNode (T.refineLeaf l i) → ℝ,
      IsTreeEpigraphFeasible p (T.refineLeaf l i) g' θ' →
        g l ≤ θ' (liftRefineNode l i l.toNode) := fun θ' hFeas ↦
    hSplit.trans (refinedChildLeaf_eq_le hp l i g' θ' hFeas)
  have hCanFeas := isTreeEpigraphFeasible_canonicalTreeEpigraph p (T.refineLeaf l i) g'
  refine ⟨hRetain, hCanFeas, hRetain _ hCanFeas,
    canonicalTreeEpigraph_root_eq p (T.refineLeaf l i) g'⟩

end DynamicRefinement

/-! ### 3. Two-dimensional tree-epigraph refinement witness -/

section Witnesses

/-- Concrete `n = 2`, `K = 1` epigraph witness showing that splitting `rootTree 2 1` along
coordinate `0` preserves the historical root inequality `0 ≤ θ' rootNode` while strictly
tightening the optimal canonical epigraph root value from `0` to `1 / 4`. -/
theorem exists_strict_treeEpigraph_refinement_witness :
    let p : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let Θ : (Fin 2 → ℝ) → ℝ := fun z ↦ (z 0 - z 1) ^ 2
    let T0 : SupportPartitionTree 2 1 := rootTree 2 1
    let T1 : SupportPartitionTree 2 1 := T0.refineLeaf .here 0
    let g0 : SupportLeaf T0 → ℝ := fun l ↦ Θ (leafCondExp p T0 l)
    let g1 : SupportLeaf T1 → ℝ := fun l ↦ Θ (leafCondExp p T1 l)
    let θStar := canonicalTreeEpigraph p T1 g1
    IsTreeEpigraphFeasible p T1 g1 θStar ∧
      g0 .here ≤ θStar (liftRefineNode .here 0 SupportLeaf.here.toNode) ∧
      canonicalTreeEpigraph p T0 g0 (.rootNode T0) = 0 ∧
      θStar (.rootNode T1) = 1 / 4 := by
  intro p Θ T0 T1 g0 g1 θStar
  have hp : ∀ i : Fin 2, IsProbWeights (p i) := fun _ ↦
    ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_two]; norm_num [p]⟩
  have hExp : prodExpectation p = fun _ ↦ 1 / 2 := by
    ext i
    rw [prodExpectation_apply, Fin.sum_univ_two]
    norm_num [p]
  have h0Val : canonicalTreeEpigraph p T0 g0 (.rootNode T0) = 0 := by
    dsimp only [T0, g0, rootTree_eq]
    rw [canonicalTreeEpigraph_root_eq, ← partitionTreeLowerBound_apply,
      partitionTreeLowerBound_root, hExp]
    norm_num [Θ]
  have hSplit : g0 .here ≤ ∑ κ : Fin 2, p 0 κ * g1 (refinedChildLeaf .here 0 κ) := by
    have hg0 : g0 .here = 0 := by
      simp only [g0, T0, rootTree_eq, leafCondExp_leaf, hExp, Θ]
      norm_num
    rw [hg0]
    refine Finset.sum_nonneg fun κ _ ↦ mul_nonneg ((hp 0).nonneg κ) ?_
    exact sq_nonneg _
  obtain ⟨_, hCanFeas, hRetain, hRoot1⟩ :=
    refineLeaf_epigraph_equiv (fun i ↦ (hp i).nonneg) (.here : SupportLeaf T0) hSplit
  have hRootVal : θStar (.rootNode T1) = 1 / 4 := by
    dsimp only [θStar, T1, T0, rootTree_eq] at *
    rw [hRoot1]
    change partitionTreeLowerBound p Θ (SupportPartitionTree.refineLeaf .leaf .here 0) = 1 / 4
    have hT1Eq : SupportPartitionTree.refineLeaf (.leaf : SupportPartitionTree 2 1) .here 0 =
        .branch 0 (fun _ ↦ .leaf) := rfl
    rw [hT1Eq, partitionTreeLowerBound_branch, Fin.sum_univ_two]
    have hLeafSum : ∀ κ : Fin 2,
        ∑ l : SupportLeaf .leaf,
            leafProb p .leaf l * Θ (Function.update (leafCondExp p .leaf l) 0 (κ : ℝ)) =
          ((κ : ℝ) - 1 / 2) ^ 2 := fun κ ↦ by
      rw [sum_supportLeaf_leaf, leafProb_leaf, one_mul, leafCondExp_leaf, hExp]
      simp [Θ, Function.update_self]
    rw [hLeafSum 0, hLeafSum 1]
    norm_num [p]
  exact ⟨hCanFeas, hRetain, h0Val, hRootVal⟩

end Witnesses

end Optimization
