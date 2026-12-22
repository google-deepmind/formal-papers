module

public import PaperLib.Probability.Decision.OnlineRegret.Littlestone
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.Linarith

/-!
# Weighted Littlestone Mistake Trees and Threshold Dimension

This module develops real-valued weighted mistake trees and the $\alpha$-weighted (threshold)
Littlestone dimension for classes of real-valued functions $F \subseteq \mathbb{R}^X$ and real
matrices $A: X \times Y \to \mathbb{R}$. It proves path-realization equivalence, weight-bound
and monotonicity properties, the exponential cardinality lower bound $2^d \le |F|$ for positive
margins $\alpha > 0$, submatrix monotonicity, and the exact equivalence with classical binary
Littlestone shattering for $\{-1, 1\}$-valued functions at $\alpha = 2$.

## Main declarations

- `ProbabilityTheory.WeightedMistakeTree`, `ProbabilityTheory.WeightedMistakeTree.queryAt`,
  `ProbabilityTheory.WeightedMistakeTree.weightAt`,
  `ProbabilityTheory.WeightedMistakeTree.toMistakeTree`,
  `ProbabilityTheory.WeightedMistakeTree.mapQuery`: weighted mistake trees, path accessors, and
  forgetting/reindexing maps.
- `ProbabilityTheory.WeightedMistakeTree.AlphaShatteredBy`,
  `ProbabilityTheory.WeightedMistakeTree.alphaShatteredBy_iff_forall_path`,
  `ProbabilityTheory.WeightedMistakeTree.AlphaShatteredBy.anti_alpha`,
  `ProbabilityTheory.WeightedMistakeTree.AlphaShatteredBy.abs_weight_le`: inductive and
  pathwise $\alpha$-shattering, margin antitonicity, and uniform weight bounds.
- `ProbabilityTheory.HasWeightedLittlestoneDimGe`, `ProbabilityTheory.weightedLittlestoneDim`,
  `ProbabilityTheory.matrixWeightedLittlestoneDim`,
  `ProbabilityTheory.two_pow_le_ncard_of_alphaShatteredBy`,
  `ProbabilityTheory.two_pow_le_card_of_alphaShatteredBy`,
  `ProbabilityTheory.matrixWeightedLittlestoneDim_submatrix_le`,
  `ProbabilityTheory.hasWeightedLittlestoneDimGe_of_le_matrixWeightedLittlestoneDim`: weighted
  Littlestone dimension, exponential cardinality lower bounds, and matrix wrapper API.
- `ProbabilityTheory.MistakeTree.toWeightedMistakeTree`,
  `ProbabilityTheory.MistakeTree.toWeightedMistakeTree_alphaShatteredBy_iff`,
  `ProbabilityTheory.hasWeightedLittlestoneDimGe_boolToSign_iff`: exact bridge to classical
  binary Littlestone trees and `ProbabilityTheory.HasLittlestoneDimGe`.
- `ProbabilityTheory.exists_nontrivial_hasWeightedLittlestoneDimGe`,
  `ProbabilityTheory.exists_nontrivial_not_hasWeightedLittlestoneDimGe`: nontrivial positive and
  negative witnesses on `Bool → ℝ`.

## Source correspondence

- Section Definition
: `ProbabilityTheory.WeightedMistakeTree`,
  `ProbabilityTheory.WeightedMistakeTree.queryAt`,
  `ProbabilityTheory.WeightedMistakeTree.weightAt`,
  `ProbabilityTheory.WeightedMistakeTree.toMistakeTree`,
  `ProbabilityTheory.WeightedMistakeTree.AlphaShatteredBy`,
  `ProbabilityTheory.HasWeightedLittlestoneDimGe`, `ProbabilityTheory.weightedLittlestoneDim`,
  `ProbabilityTheory.matrixWeightedLittlestoneDim`.
- Proposition:
  `ProbabilityTheory.WeightedMistakeTree.alphaShatteredBy_iff_forall_path`,
  `ProbabilityTheory.WeightedMistakeTree.AlphaShatteredBy.anti_alpha`,
  `ProbabilityTheory.WeightedMistakeTree.AlphaShatteredBy.abs_weight_le`,
  `ProbabilityTheory.HasWeightedLittlestoneDimGe.anti_depth`,
  `ProbabilityTheory.HasWeightedLittlestoneDimGe.anti_alpha`.
- Theorem:
  `ProbabilityTheory.two_pow_le_ncard_of_alphaShatteredBy`,
  `ProbabilityTheory.two_pow_le_card_of_alphaShatteredBy`,
  `ProbabilityTheory.matrixWeightedLittlestoneDim_submatrix_le`,
  `ProbabilityTheory.hasWeightedLittlestoneDimGe_of_le_matrixWeightedLittlestoneDim`.
- Theorem:
  `ProbabilityTheory.MistakeTree.toWeightedMistakeTree`,
  `ProbabilityTheory.MistakeTree.toWeightedMistakeTree_alphaShatteredBy_iff`,
  `ProbabilityTheory.hasWeightedLittlestoneDimGe_boolToSign_iff`,
  `ProbabilityTheory.exists_nontrivial_hasWeightedLittlestoneDimGe`,
  `ProbabilityTheory.exists_nontrivial_not_hasWeightedLittlestoneDimGe`.

## References

* Marcel K. Goh, Hamed Hatami, *Block complexity and idempotent Schur multipliers*,
  arXiv:2506.21752 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

/-! ### Weighted Mistake Trees and Alpha-Shattering -/

section WeightedLittlestone

/-- A weighted Littlestone mistake tree of depth $d \in \mathbb{N}$ over an instance domain $X$:
a complete binary decision tree of height $d$ whose internal nodes carry an instance $x \in X$ and
a real threshold weight $w \in \mathbb{R}$, and whose leaves at depth $0$ are unlabeled. -/
inductive WeightedMistakeTree (X : Type*) : ℕ → Type _
  /-- Unlabeled leaf of depth $0$. -/
  | leaf : WeightedMistakeTree X 0
  /-- Internal threshold-query node at instance `x` and weight `w` with `false`-branch `left`
  and `true`-branch `right`. -/
  | node {d : ℕ} (x : X) (w : ℝ) (left right : WeightedMistakeTree X d) :
      WeightedMistakeTree X (d + 1)

/-- Instance queried at depth $i \in \mathrm{Fin}\,d$ along the root-to-leaf path
$b : \mathrm{Fin}\,d \to \mathrm{Bool}$ in a weighted mistake tree (`false` branches to `left`,
`true` branches to `right`). -/
def WeightedMistakeTree.queryAt {X : Type*} :
    ∀ {d : ℕ}, WeightedMistakeTree X d → (Fin d → Bool) → Fin d → X
  | _ + 1, .node x _ left right, b, i =>
    Fin.cases x (fun j ↦ (if b 0 then right else left).queryAt (fun k ↦ b k.succ) j) i

/-- At depth $0$, `WeightedMistakeTree.queryAt` returns the root instance of an internal node. -/
@[simp, grind =]
lemma WeightedMistakeTree.queryAt_node_zero {X : Type*} {d : ℕ} (x : X) (w : ℝ)
    (left right : WeightedMistakeTree X d) (b : Fin (d + 1) → Bool) :
    (WeightedMistakeTree.node x w left right).queryAt b 0 = x := by
  rw [WeightedMistakeTree.queryAt.eq_1]; rfl

/-- At a successor depth `j.succ`, `WeightedMistakeTree.queryAt` recurses into the branch
selected by `b 0`. -/
@[simp, grind =]
lemma WeightedMistakeTree.queryAt_node_succ {X : Type*} {d : ℕ} (x : X) (w : ℝ)
    (left right : WeightedMistakeTree X d) (b : Fin (d + 1) → Bool) (j : Fin d) :
    (WeightedMistakeTree.node x w left right).queryAt b j.succ =
      (if b 0 then right else left).queryAt (fun k ↦ b k.succ) j := by
  rw [WeightedMistakeTree.queryAt.eq_1]; rfl

/-- Threshold weight at depth $i \in \mathrm{Fin}\,d$ along the root-to-leaf path
$b : \mathrm{Fin}\,d \to \mathrm{Bool}$ in a weighted mistake tree. -/
def WeightedMistakeTree.weightAt {X : Type*} :
    ∀ {d : ℕ}, WeightedMistakeTree X d → (Fin d → Bool) → Fin d → ℝ
  | _ + 1, .node _ w left right, b, i =>
    Fin.cases w (fun j ↦ (if b 0 then right else left).weightAt (fun k ↦ b k.succ) j) i

/-- At depth $0$, `WeightedMistakeTree.weightAt` returns the root weight of an internal node. -/
@[simp, grind =]
lemma WeightedMistakeTree.weightAt_node_zero {X : Type*} {d : ℕ} (x : X) (w : ℝ)
    (left right : WeightedMistakeTree X d) (b : Fin (d + 1) → Bool) :
    (WeightedMistakeTree.node x w left right).weightAt b 0 = w := by
  rw [WeightedMistakeTree.weightAt.eq_1]; rfl

/-- At a successor depth `j.succ`, `WeightedMistakeTree.weightAt` recurses into the branch
selected by `b 0`. -/
@[simp, grind =]
lemma WeightedMistakeTree.weightAt_node_succ {X : Type*} {d : ℕ} (x : X) (w : ℝ)
    (left right : WeightedMistakeTree X d) (b : Fin (d + 1) → Bool) (j : Fin d) :
    (WeightedMistakeTree.node x w left right).weightAt b j.succ =
      (if b 0 then right else left).weightAt (fun k ↦ b k.succ) j := by
  rw [WeightedMistakeTree.weightAt.eq_1]; rfl

/-- Forget the real threshold weights of a `WeightedMistakeTree` to obtain an underlying
unweighted `ProbabilityTheory.MistakeTree`. -/
def WeightedMistakeTree.toMistakeTree {X : Type*} :
    ∀ {d : ℕ}, WeightedMistakeTree X d → MistakeTree X d
  | 0, .leaf => .leaf
  | _ + 1, .node x _ left right => .node x left.toMistakeTree right.toMistakeTree

/-- Converting a leaf weighted mistake tree yields the leaf mistake tree. -/
@[simp, grind =]
lemma WeightedMistakeTree.toMistakeTree_leaf {X : Type*} :
    (WeightedMistakeTree.leaf : WeightedMistakeTree X 0).toMistakeTree = .leaf := by
  rw [WeightedMistakeTree.toMistakeTree.eq_1]

/-- Converting an internal weighted mistake tree forgets its root weight and recurses on both
children. -/
@[simp, grind =]
lemma WeightedMistakeTree.toMistakeTree_node {X : Type*} {d : ℕ} (x : X) (w : ℝ)
    (left right : WeightedMistakeTree X d) :
    (WeightedMistakeTree.node x w left right).toMistakeTree =
      .node x left.toMistakeTree right.toMistakeTree := by
  rw [WeightedMistakeTree.toMistakeTree.eq_2]

/-- Querying along a path in `T.toMistakeTree` agrees with `T.queryAt`. -/
@[simp, grind =]
lemma WeightedMistakeTree.queryAt_toMistakeTree {X : Type*} {d : ℕ}
    (T : WeightedMistakeTree X d) (b : Fin d → Bool) (i : Fin d) :
    T.toMistakeTree.queryAt b i = T.queryAt b i := by
  induction T with
  | leaf => exact i.elim0
  | node x w left right ihL ihR =>
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    rw [toMistakeTree_node, MistakeTree.queryAt_node_succ, queryAt_node_succ]
    cases b 0 <;> simp [ihL, ihR]

/-- Push forward the instance labels of a weighted mistake tree along a map `r : X → X'`,
preserving weights and tree structure. -/
def WeightedMistakeTree.mapQuery {X X' : Type*} (r : X → X') :
    ∀ {d : ℕ}, WeightedMistakeTree X d → WeightedMistakeTree X' d
  | 0, .leaf => .leaf
  | _ + 1, .node x w left right => .node (r x) w (left.mapQuery r) (right.mapQuery r)

@[simp, grind =]
lemma WeightedMistakeTree.mapQuery_leaf {X X' : Type*} (r : X → X') :
    (WeightedMistakeTree.leaf : WeightedMistakeTree X 0).mapQuery r = .leaf := by
  rw [WeightedMistakeTree.mapQuery.eq_1]

@[simp, grind =]
lemma WeightedMistakeTree.mapQuery_node {X X' : Type*} (r : X → X') {d : ℕ} (x : X) (w : ℝ)
    (left right : WeightedMistakeTree X d) :
    (WeightedMistakeTree.node x w left right).mapQuery r =
      .node (r x) w (left.mapQuery r) (right.mapQuery r) := by
  rw [WeightedMistakeTree.mapQuery.eq_2]

@[simp, grind =]
lemma WeightedMistakeTree.queryAt_mapQuery {X X' : Type*} (r : X → X') {d : ℕ}
    (T : WeightedMistakeTree X d) (b : Fin d → Bool) (i : Fin d) :
    (T.mapQuery r).queryAt b i = r (T.queryAt b i) := by
  induction T with
  | leaf => exact i.elim0
  | node x w left right ihL ihR =>
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    rw [mapQuery_node, queryAt_node_succ, queryAt_node_succ]
    cases b 0 <;> simp [ihL, ihR]

@[simp, grind =]
lemma WeightedMistakeTree.weightAt_mapQuery {X X' : Type*} (r : X → X') {d : ℕ}
    (T : WeightedMistakeTree X d) (b : Fin d → Bool) (i : Fin d) :
    (T.mapQuery r).weightAt b i = T.weightAt b i := by
  induction T with
  | leaf => exact i.elim0
  | node x w left right ihL ihR =>
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    rw [mapQuery_node, weightAt_node_succ, weightAt_node_succ]
    cases b 0 <;> simp [ihL, ihR]

/-- A weighted mistake tree $T$ of depth $d$ is $\alpha$-*shattered* by a function class
$F \subseteq \mathbb{R}^X$ if every root-to-leaf path is realized with margin $\alpha / 2$ around
each internal weight $w$ (`left` requiring $f(x) \ge w + \alpha/2$ and `right` requiring
$f(x) \le w - \alpha/2$). -/
def WeightedMistakeTree.AlphaShatteredBy {X : Type*} (α : ℝ) :
    ∀ {d : ℕ}, WeightedMistakeTree X d → Set (X → ℝ) → Prop
  | 0, .leaf, F => F.Nonempty
  | _ + 1, .node x w left right, F =>
    left.AlphaShatteredBy α {f ∈ F | w + α / 2 ≤ f x} ∧
      right.AlphaShatteredBy α {f ∈ F | f x ≤ w - α / 2}

/-- A leaf weighted mistake tree is $\alpha$-shattered by $F$ if and only if $F$ is nonempty. -/
@[simp, grind =]
lemma WeightedMistakeTree.alphaShatteredBy_leaf {X : Type*} {α : ℝ} {F : Set (X → ℝ)} :
    (WeightedMistakeTree.leaf : WeightedMistakeTree X 0).AlphaShatteredBy α F ↔ F.Nonempty := by
  rw [WeightedMistakeTree.AlphaShatteredBy.eq_1]

/-- An internal weighted mistake tree node is $\alpha$-shattered by $F$ if and only if its
`left` and `right` subtrees are $\alpha$-shattered by the upper and lower margin slices of $F$. -/
@[simp, grind =]
lemma WeightedMistakeTree.alphaShatteredBy_node {X : Type*} {d : ℕ} {α : ℝ} {x : X} {w : ℝ}
    {left right : WeightedMistakeTree X d} {F : Set (X → ℝ)} :
    (WeightedMistakeTree.node x w left right).AlphaShatteredBy α F ↔
      left.AlphaShatteredBy α {f ∈ F | w + α / 2 ≤ f x} ∧
        right.AlphaShatteredBy α {f ∈ F | f x ≤ w - α / 2} := by
  rw [WeightedMistakeTree.AlphaShatteredBy.eq_2]

/-- $\alpha$-shattering of a weighted mistake tree is monotone under enlarging the function class
$F$. -/
lemma WeightedMistakeTree.AlphaShatteredBy.mono {X : Type*} {d : ℕ} {T : WeightedMistakeTree X d}
    {α : ℝ} {F₁ F₂ : Set (X → ℝ)} (hT : T.AlphaShatteredBy α F₁) (hsub : F₁ ⊆ F₂) :
    T.AlphaShatteredBy α F₂ := by
  induction T generalizing F₁ F₂ with
  | leaf => rw [alphaShatteredBy_leaf] at hT ⊢; exact Set.Nonempty.mono hsub hT
  | node x w left right ihL ihR =>
    rw [alphaShatteredBy_node] at hT ⊢
    exact ⟨ihL hT.1 fun _ hf ↦ ⟨hsub hf.1, hf.2⟩, ihR hT.2 fun _ hf ↦ ⟨hsub hf.1, hf.2⟩⟩

/-- Any function class $\alpha$-shattering a weighted mistake tree is nonempty. -/
lemma WeightedMistakeTree.AlphaShatteredBy.nonempty {X : Type*} {d : ℕ}
    {T : WeightedMistakeTree X d} {α : ℝ} {F : Set (X → ℝ)} (hT : T.AlphaShatteredBy α F) :
    F.Nonempty := by
  induction T generalizing F with
  | leaf => exact alphaShatteredBy_leaf.mp hT
  | node _ _ _ _ ihL _ =>
    rw [alphaShatteredBy_node] at hT
    obtain ⟨f, hf, _⟩ := ihL hT.1
    exact ⟨f, hf⟩

/-- **Equivalence of inductive $\alpha$-shattering and root-to-leaf path realization**: a weighted
mistake tree $T$ of depth $d$ is $\alpha$-shattered by $F$ if and only if for every path
$b : \mathrm{Fin}\,d \to \mathrm{Bool}$ there exists $f \in F$ satisfying
$f(x_i) \ge w_i + \alpha / 2$ when $b(i) = \mathrm{false}$ and $f(x_i) \le w_i - \alpha / 2$ when
$b(i) = \mathrm{true}$. -/
theorem WeightedMistakeTree.alphaShatteredBy_iff_forall_path {X : Type*} {d : ℕ}
    (T : WeightedMistakeTree X d) (α : ℝ) (F : Set (X → ℝ)) :
    T.AlphaShatteredBy α F ↔
      ∀ b : Fin d → Bool, ∃ f ∈ F, ∀ i : Fin d,
        if b i then f (T.queryAt b i) ≤ T.weightAt b i - α / 2
        else T.weightAt b i + α / 2 ≤ f (T.queryAt b i) := by
  induction T generalizing F with
  | leaf =>
    simp only [alphaShatteredBy_leaf, Set.Nonempty, IsEmpty.forall_iff, and_true]
    exact ⟨fun ⟨f, hf⟩ _ ↦ ⟨f, hf⟩, fun hall ↦ hall Fin.elim0⟩
  | node x w left right ihL ihR =>
    rw [alphaShatteredBy_node, ihL, ihR]; constructor
    · rintro ⟨hL, hR⟩ b; cases hb0 : b 0
      · obtain ⟨f, ⟨hf, hfx⟩, hpath⟩ := hL (fun j ↦ b j.succ)
        refine ⟨f, hf, Fin.forall_fin_succ.mpr ⟨by simp [hb0, hfx], fun j ↦ ?_⟩⟩
        simpa [hb0] using hpath j
      · obtain ⟨f, ⟨hf, hfx⟩, hpath⟩ := hR (fun j ↦ b j.succ)
        refine ⟨f, hf, Fin.forall_fin_succ.mpr ⟨by simp [hb0, hfx], fun j ↦ ?_⟩⟩
        simpa [hb0] using hpath j
    · intro hall; refine ⟨fun b' ↦ ?_, fun b' ↦ ?_⟩
      · obtain ⟨f, hf, hpath⟩ := hall (Fin.cons false b'); rw [Fin.forall_fin_succ] at hpath
        exact ⟨f, ⟨hf, by simpa using hpath.1⟩, fun j ↦ by simpa using hpath.2 j⟩
      · obtain ⟨f, hf, hpath⟩ := hall (Fin.cons true b'); rw [Fin.forall_fin_succ] at hpath
        exact ⟨f, ⟨hf, by simpa using hpath.1⟩, fun j ↦ by simpa using hpath.2 j⟩

/-- $\alpha$-shattering is antitone in the margin parameter $\alpha$. -/
lemma WeightedMistakeTree.AlphaShatteredBy.anti_alpha {X : Type*} {d : ℕ}
    {T : WeightedMistakeTree X d} {α₁ α₂ : ℝ} {F : Set (X → ℝ)}
    (hT : T.AlphaShatteredBy α₂ F) (hle : α₁ ≤ α₂) : T.AlphaShatteredBy α₁ F := by
  induction T generalizing F with
  | leaf => exact hT
  | node x w left right ihL ihR =>
    rw [alphaShatteredBy_node] at hT ⊢
    refine ⟨(ihL hT.1).mono fun _ hf ↦ ⟨hf.1, by linarith [hf.2]⟩,
      (ihR hT.2).mono fun _ hf ↦ ⟨hf.1, by linarith [hf.2]⟩⟩

/-- If every function in $F$ is bounded in absolute value by $M$, then every threshold weight
along an $\alpha$-shattered tree satisfies $|w| + \alpha / 2 \le M$. -/
lemma WeightedMistakeTree.AlphaShatteredBy.abs_weight_add_half_le {X : Type*} {d : ℕ}
    {T : WeightedMistakeTree X d} {α M : ℝ} {F : Set (X → ℝ)}
    (hT : T.AlphaShatteredBy α F) (hM : ∀ f ∈ F, ∀ x, |f x| ≤ M)
    (b : Fin d → Bool) (i : Fin d) : |T.weightAt b i| + α / 2 ≤ M := by
  induction T generalizing F with
  | leaf => exact i.elim0
  | node x w left right ihL ihR =>
    rw [alphaShatteredBy_node] at hT
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [weightAt_node_zero]
      obtain ⟨f₁, hf₁, hf₁x⟩ := hT.1.nonempty
      obtain ⟨f₂, hf₂, hf₂x⟩ := hT.2.nonempty
      have h1 := (abs_le.mp (hM f₁ hf₁ x)).2
      have h2 := (abs_le.mp (hM f₂ hf₂ x)).1
      have hw : |w| ≤ M - α / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · rw [weightAt_node_succ]
      cases hb0 : b 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ihL hT.1 (fun f hf ↦ hM f hf.1) (fun k ↦ b k.succ) j
      · simp only [↓reduceIte]
        exact ihR hT.2 (fun f hf ↦ hM f hf.1) (fun k ↦ b k.succ) j

/-- For $\alpha > 0$, if every function in $F$ is uniformly bounded by $M$, then every node
threshold weight along any path of an $\alpha$-shattered tree satisfies $|w| \le M$. -/
lemma WeightedMistakeTree.AlphaShatteredBy.abs_weight_le {X : Type*} {d : ℕ}
    {T : WeightedMistakeTree X d} {α M : ℝ} {F : Set (X → ℝ)}
    (hT : T.AlphaShatteredBy α F) (hα : 0 < α) (hM : ∀ f ∈ F, ∀ x, |f x| ≤ M)
    (b : Fin d → Bool) (i : Fin d) : |T.weightAt b i| ≤ M := by
  linarith [hT.abs_weight_add_half_le hM b i]

/-- Reindexing query points of a weighted mistake tree corresponds to pulling back the function
class along the reindexing map. -/
lemma WeightedMistakeTree.alphaShatteredBy_mapQuery_iff {X X' : Type*} (r : X → X') {d : ℕ}
    (T : WeightedMistakeTree X d) (α : ℝ) (F : Set (X' → ℝ)) :
    (T.mapQuery r).AlphaShatteredBy α F ↔
      T.AlphaShatteredBy α ((fun f x ↦ f (r x)) '' F) := by
  rw [alphaShatteredBy_iff_forall_path, alphaShatteredBy_iff_forall_path]
  constructor
  · intro h b
    obtain ⟨f, hf, hpath⟩ := h b
    refine ⟨fun x ↦ f (r x), ⟨f, hf, rfl⟩, fun i ↦ ?_⟩
    simpa [queryAt_mapQuery, weightAt_mapQuery] using hpath i
  · intro h b
    obtain ⟨g, ⟨f, hf, rfl⟩, hpath⟩ := h b
    refine ⟨f, hf, fun i ↦ ?_⟩
    simpa [queryAt_mapQuery, weightAt_mapQuery] using hpath i

/-- Weighted Littlestone dimension lower-bound predicate $\mathrm{WLdim}_\alpha(F) \ge d$:
$F$ $\alpha$-shatters at least one weighted mistake tree of depth $d$ over $X$. -/
def HasWeightedLittlestoneDimGe {X : Type*} (F : Set (X → ℝ)) (α : ℝ) (d : ℕ) : Prop :=
  ∃ T : WeightedMistakeTree X d, T.AlphaShatteredBy α F

/-- Definitional equality for `ProbabilityTheory.HasWeightedLittlestoneDimGe`. -/
lemma hasWeightedLittlestoneDimGe_def {X : Type*} (F : Set (X → ℝ)) (α : ℝ) (d : ℕ) :
    HasWeightedLittlestoneDimGe F α d = ∃ T : WeightedMistakeTree X d, T.AlphaShatteredBy α F := by
  rfl

/-- A function class $F$ has $\alpha$-weighted Littlestone dimension at least $0$ if and only if
$F$ is nonempty. -/
@[simp, grind =]
lemma hasWeightedLittlestoneDimGe_zero_iff {X : Type*} {F : Set (X → ℝ)} {α : ℝ} :
    HasWeightedLittlestoneDimGe F α 0 ↔ F.Nonempty := by
  rw [hasWeightedLittlestoneDimGe_def]
  refine ⟨fun ⟨T, hT⟩ ↦ ?_, fun hne ↦ ⟨.leaf, WeightedMistakeTree.alphaShatteredBy_leaf.mpr hne⟩⟩
  cases T; exact WeightedMistakeTree.alphaShatteredBy_leaf.mp hT

/-- Recursive step characterization of `ProbabilityTheory.HasWeightedLittlestoneDimGe`: $F$
$\alpha$-shatters a depth-$(d + 1)$ tree if and only if some query point $x \in X$ and threshold
weight $w \in \mathbb{R}$ split $F$ into two margin slices each $\alpha$-shattering depth $d$. -/
lemma hasWeightedLittlestoneDimGe_succ_iff {X : Type*} {F : Set (X → ℝ)} {α : ℝ} {d : ℕ} :
    HasWeightedLittlestoneDimGe F α (d + 1) ↔
      ∃ (x : X) (w : ℝ),
        HasWeightedLittlestoneDimGe {f ∈ F | w + α / 2 ≤ f x} α d ∧
          HasWeightedLittlestoneDimGe {f ∈ F | f x ≤ w - α / 2} α d := by
  simp only [hasWeightedLittlestoneDimGe_def]; constructor
  · rintro ⟨T, hT⟩; cases T with
    | node x w left right =>
      rw [WeightedMistakeTree.alphaShatteredBy_node] at hT
      exact ⟨x, w, ⟨left, hT.1⟩, ⟨right, hT.2⟩⟩
  · rintro ⟨x, w, ⟨left, hL⟩, ⟨right, hR⟩⟩
    exact ⟨.node x w left right, WeightedMistakeTree.alphaShatteredBy_node.mpr ⟨hL, hR⟩⟩

/-- `ProbabilityTheory.HasWeightedLittlestoneDimGe` is monotone with respect to inclusion of
function classes. -/
lemma HasWeightedLittlestoneDimGe.mono_set {X : Type*} {F₁ F₂ : Set (X → ℝ)} {α : ℝ} {d : ℕ}
    (h : HasWeightedLittlestoneDimGe F₁ α d) (hsub : F₁ ⊆ F₂) :
    HasWeightedLittlestoneDimGe F₂ α d := by
  rw [hasWeightedLittlestoneDimGe_def] at h ⊢
  obtain ⟨T, hT⟩ := h
  exact ⟨T, hT.mono hsub⟩

/-- `ProbabilityTheory.HasWeightedLittlestoneDimGe` is antitone in the depth parameter $d$. -/
lemma HasWeightedLittlestoneDimGe.anti_depth {X : Type*} {F : Set (X → ℝ)} {α : ℝ} {d₁ d₂ : ℕ}
    (h : HasWeightedLittlestoneDimGe F α d₂) (hle : d₁ ≤ d₂) :
    HasWeightedLittlestoneDimGe F α d₁ := by
  have hpred : ∀ k : ℕ, ∀ V : Set (X → ℝ), HasWeightedLittlestoneDimGe V α (k + 1) →
      HasWeightedLittlestoneDimGe V α k := fun k V hk ↦ by
    obtain ⟨_, _, hL, _⟩ := hasWeightedLittlestoneDimGe_succ_iff.mp hk
    exact hL.mono_set fun _ hf ↦ hf.1
  induction hle with
  | refl => exact h
  | @step m _ ih => exact ih (hpred m F h)

/-- `ProbabilityTheory.HasWeightedLittlestoneDimGe` is antitone in the margin parameter
$\alpha$. -/
lemma HasWeightedLittlestoneDimGe.anti_alpha {X : Type*} {F : Set (X → ℝ)} {α₁ α₂ : ℝ} {d : ℕ}
    (h : HasWeightedLittlestoneDimGe F α₂ d) (hle : α₁ ≤ α₂) :
    HasWeightedLittlestoneDimGe F α₁ d := by
  rw [hasWeightedLittlestoneDimGe_def] at h ⊢
  obtain ⟨T, hT⟩ := h
  exact ⟨T, hT.anti_alpha hle⟩

/-- Any class satisfying `HasWeightedLittlestoneDimGe F α d` is nonempty. -/
lemma HasWeightedLittlestoneDimGe.nonempty {X : Type*} {F : Set (X → ℝ)} {α : ℝ} {d : ℕ}
    (h : HasWeightedLittlestoneDimGe F α d) : F.Nonempty :=
  hasWeightedLittlestoneDimGe_zero_iff.mp (h.anti_depth (Nat.zero_le d))

/-! ### Cardinality Finiteness, Dimension, and Matrix Wrapper -/

private lemma WeightedMistakeTree.queryAt_and_weightAt_eq_of_prefix_eq {X : Type*} {d : ℕ}
    (T : WeightedMistakeTree X d) {b₁ b₂ : Fin d → Bool} {i₀ : Fin d}
    (hpre : ∀ j : Fin d, j < i₀ → b₁ j = b₂ j) :
    T.queryAt b₁ i₀ = T.queryAt b₂ i₀ ∧ T.weightAt b₁ i₀ = T.weightAt b₂ i₀ := by
  induction T with
  | leaf => exact i₀.elim0
  | node x w left right ihL ihR =>
    rcases Fin.eq_zero_or_eq_succ i₀ with rfl | ⟨j, rfl⟩
    · simp
    · have hb0 : b₁ 0 = b₂ 0 := hpre 0 (Fin.succ_pos j)
      have hpre' : ∀ k : Fin _, k < j → b₁ k.succ = b₂ k.succ :=
        fun k hkj ↦ hpre k.succ (Fin.succ_lt_succ_iff.mpr hkj)
      rw [queryAt_node_succ, queryAt_node_succ, weightAt_node_succ, weightAt_node_succ, hb0]
      cases hb2 : b₂ 0
      · exact ihL hpre'
      · exact ihR hpre'

/-- **Exponential cardinality lower bound for $\alpha$-shattered classes**: if a finite class
$F \subseteq \mathbb{R}^X$ $\alpha$-shatters a weighted mistake tree of depth $d$ at margin
$\alpha > 0$, then distinct root-to-leaf paths map to distinct functions in $F$, yielding
$2^d \le |F|$. -/
theorem two_pow_le_ncard_of_alphaShatteredBy {X : Type*} {d : ℕ}
    {T : WeightedMistakeTree X d} {α : ℝ} {F : Set (X → ℝ)}
    (hT : T.AlphaShatteredBy α F) (hα : 0 < α) (hF : F.Finite) : 2 ^ d ≤ F.ncard := by
  classical
  rw [WeightedMistakeTree.alphaShatteredBy_iff_forall_path] at hT
  choose φ hφF hφpath using hT
  have hinj : Function.Injective (fun b : Fin d → Bool ↦ (⟨φ b, hφF b⟩ : F)) := by
    intro b₁ b₂ heq
    by_contra hne
    have hne_idx : ∃ i : Fin d, b₁ i ≠ b₂ i := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    let S : Finset (Fin d) := Finset.univ.filter fun i ↦ b₁ i ≠ b₂ i
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hne_idx
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ : Fin d := S.min' hSne
    have hi₀_mem : b₁ i₀ ≠ b₂ i₀ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
    have hpre : ∀ j : Fin d, j < i₀ → b₁ j = b₂ j := by
      intro j hj
      by_contra hjb
      have hjmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjb⟩
      exact absurd (S.min'_le j hjmem) (not_le_of_gt hj)
    obtain ⟨hq, hw⟩ := T.queryAt_and_weightAt_eq_of_prefix_eq hpre
    have h1 := hφpath b₁ i₀
    have h2 := hφpath b₂ i₀
    have hφeq : φ b₁ = φ b₂ := congrArg Subtype.val heq
    rw [hq, hw, hφeq] at h1
    cases hb1 : b₁ i₀ <;> cases hb2 : b₂ i₀
    · exact hi₀_mem (hb1.trans hb2.symm)
    · rw [hb1] at h1; rw [hb2] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h1
      simp only [↓reduceIte] at h2; linarith
    · rw [hb1] at h1; rw [hb2] at h2; simp only [↓reduceIte] at h1
      simp only [Bool.false_eq_true, ↓reduceIte] at h2; linarith
    · exact hi₀_mem (hb1.trans hb2.symm)
  have : Fintype F := hF.fintype
  have hcard : Fintype.card (Fin d → Bool) ≤ Fintype.card F := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  have hcardF : (Fintype.card F : ℕ∞) = F.encard := Set.coe_fintypeCard F
  have hncard : Fintype.card F = F.ncard := by
    rw [Set.ncard_def, ← hcardF, ENat.toNat_natCast]
  omega

/-- **Matrix cardinality lower bound**: if the columns of a matrix $A : X \times Y \to \mathbb{R}$
with finite column index $Y$ $\alpha$-shatter a weighted mistake tree of depth $d$ at margin
$\alpha > 0$, then $2^d \le |Y|$. -/
theorem two_pow_le_card_of_alphaShatteredBy {X Y : Type*} [Fintype Y] {d : ℕ}
    {T : WeightedMistakeTree X d} {α : ℝ} (A : Matrix X Y ℝ)
    (hT : T.AlphaShatteredBy α (Set.range fun y x ↦ A x y)) (hα : 0 < α) :
    2 ^ d ≤ Fintype.card Y := by
  have hncard : 2 ^ d ≤ (Set.range fun y x ↦ A x y).ncard :=
    two_pow_le_ncard_of_alphaShatteredBy hT hα (Set.finite_range _)
  have hle : (Set.range fun y x ↦ A x y).ncard ≤ Fintype.card Y := by
    rw [← Set.image_univ]
    have himg := Set.ncard_image_le (f := fun y x ↦ A x y) (s := Set.univ)
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using himg
  exact hncard.trans hle

/-- The $\alpha$-weighted Littlestone dimension of a function class $F \subseteq \mathbb{R}^X$,
defined as the supremum of all depths $d \in \mathbb{N}$ of $\alpha$-shattered weighted mistake
trees (taking the junk value $0$ in $\mathbb{N}$ when $F = \emptyset$ or unbounded). -/
noncomputable def weightedLittlestoneDim {X : Type*} (F : Set (X → ℝ)) (α : ℝ) : ℕ :=
  sSup { d : ℕ | HasWeightedLittlestoneDimGe F α d }

/-- Definitional equality for `ProbabilityTheory.weightedLittlestoneDim`. -/
lemma weightedLittlestoneDim_def {X : Type*} (F : Set (X → ℝ)) (α : ℝ) :
    weightedLittlestoneDim F α = sSup { d : ℕ | HasWeightedLittlestoneDimGe F α d } := by rfl

/-- For a finite class $F$ and positive margin $\alpha > 0$, the set of $\alpha$-shatterable
depths is bounded above by `F.ncard`. -/
lemma bddAbove_hasWeightedLittlestoneDimGe_of_finite {X : Type*} {F : Set (X → ℝ)} {α : ℝ}
    (hF : F.Finite) (hα : 0 < α) : BddAbove { d : ℕ | HasWeightedLittlestoneDimGe F α d } := by
  refine ⟨F.ncard, fun d hd ↦ ?_⟩
  rw [Set.mem_ofPred_eq, hasWeightedLittlestoneDimGe_def] at hd
  obtain ⟨T, hT⟩ := hd
  exact (Nat.lt_two_pow_self.le).trans (two_pow_le_ncard_of_alphaShatteredBy hT hα hF)

/-- When $F$ is nonempty and its $\alpha$-shatterable depths are bounded above,
$d \le \mathrm{WLdim}_\alpha(F)$ holds if and only if $F$ $\alpha$-shatters depth $d$. -/
lemma le_weightedLittlestoneDim_iff {X : Type*} {F : Set (X → ℝ)} {α : ℝ} {d : ℕ}
    (hne : F.Nonempty) (hbdd : BddAbove { k : ℕ | HasWeightedLittlestoneDimGe F α k }) :
    d ≤ weightedLittlestoneDim F α ↔ HasWeightedLittlestoneDimGe F α d := by
  have hS_ne : { k : ℕ | HasWeightedLittlestoneDimGe F α k }.Nonempty :=
    ⟨0, hasWeightedLittlestoneDimGe_zero_iff.mpr hne⟩
  rw [weightedLittlestoneDim_def]
  exact ⟨fun hd ↦ (Nat.sSup_mem hS_ne hbdd).anti_depth hd, fun hd ↦ le_csSup hbdd hd⟩

/-- When $F$ is nonempty and its $\alpha$-shatterable depths are bounded above,
$\mathrm{WLdim}_\alpha(F) < d$ holds if and only if $F$ does not $\alpha$-shatter depth $d$. -/
lemma weightedLittlestoneDim_lt_iff {X : Type*} {F : Set (X → ℝ)} {α : ℝ} {d : ℕ}
    (hne : F.Nonempty) (hbdd : BddAbove { k : ℕ | HasWeightedLittlestoneDimGe F α k }) :
    weightedLittlestoneDim F α < d ↔ ¬ HasWeightedLittlestoneDimGe F α d := by
  rw [← not_le, le_weightedLittlestoneDim_iff hne hbdd]

/-- When the $\alpha$-shatterable depths of $F$ are bounded above,
$\mathrm{WLdim}_\alpha(F) \le d$ holds if and only if $F$ does not $\alpha$-shatter depth
$d + 1$. -/
lemma weightedLittlestoneDim_le_iff {X : Type*} {F : Set (X → ℝ)} {α : ℝ} {d : ℕ}
    (hbdd : BddAbove { k : ℕ | HasWeightedLittlestoneDimGe F α k }) :
    weightedLittlestoneDim F α ≤ d ↔ ¬ HasWeightedLittlestoneDimGe F α (d + 1) := by
  by_cases hne : F.Nonempty
  · rw [← Nat.lt_succ_iff, weightedLittlestoneDim_lt_iff hne hbdd]
  · have hemp : { k : ℕ | HasWeightedLittlestoneDimGe F α k } = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hk; exact hne hk.nonempty
    rw [weightedLittlestoneDim_def, hemp, sSup_empty]
    exact ⟨fun _ h ↦ hne h.nonempty, fun _ ↦ Nat.zero_le d⟩

/-- `ProbabilityTheory.weightedLittlestoneDim` is monotone with respect to class inclusion when
the larger class has bounded $\alpha$-shatterable depths. -/
lemma weightedLittlestoneDim_mono_set {X : Type*} {F₁ F₂ : Set (X → ℝ)} {α : ℝ}
    (hsub : F₁ ⊆ F₂) (hbdd : BddAbove { d : ℕ | HasWeightedLittlestoneDimGe F₂ α d }) :
    weightedLittlestoneDim F₁ α ≤ weightedLittlestoneDim F₂ α := by
  by_cases hne : F₁.Nonempty
  · rw [weightedLittlestoneDim_def, weightedLittlestoneDim_def]
    exact csSup_le_csSup hbdd ⟨0, hasWeightedLittlestoneDimGe_zero_iff.mpr hne⟩
      fun _ hd ↦ hd.mono_set hsub
  · have hemp : { d : ℕ | HasWeightedLittlestoneDimGe F₁ α d } = ∅ := by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hd; exact hne hd.nonempty
    rw [weightedLittlestoneDim_def, hemp, sSup_empty]
    exact Nat.zero_le _

/-- `ProbabilityTheory.weightedLittlestoneDim` is antitone in the margin parameter $\alpha$ when
the smaller margin has bounded shatterable depths. -/
lemma weightedLittlestoneDim_anti_alpha {X : Type*} {F : Set (X → ℝ)} {α₁ α₂ : ℝ}
    (hle : α₁ ≤ α₂) (hbdd : BddAbove { d : ℕ | HasWeightedLittlestoneDimGe F α₁ d }) :
    weightedLittlestoneDim F α₂ ≤ weightedLittlestoneDim F α₁ := by
  by_cases hne : F.Nonempty
  · rw [weightedLittlestoneDim_def, weightedLittlestoneDim_def]
    exact csSup_le_csSup hbdd ⟨0, hasWeightedLittlestoneDimGe_zero_iff.mpr hne⟩
      fun _ hd ↦ hd.anti_alpha hle
  · have hemp : { d : ℕ | HasWeightedLittlestoneDimGe F α₂ d } = ∅ := by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hd; exact hne hd.nonempty
    rw [weightedLittlestoneDim_def, hemp, sSup_empty]
    exact Nat.zero_le _

/-- Exponential upper bound $2^{\mathrm{WLdim}_\alpha(F)} \le |F|$ for a nonempty finite class
at positive margin $\alpha > 0$. -/
theorem two_pow_weightedLittlestoneDim_le_ncard {X : Type*} {F : Set (X → ℝ)} {α : ℝ}
    (hne : F.Nonempty) (hF : F.Finite) (hα : 0 < α) :
    2 ^ weightedLittlestoneDim F α ≤ F.ncard := by
  have hbdd := bddAbove_hasWeightedLittlestoneDimGe_of_finite hF hα
  have hge := (le_weightedLittlestoneDim_iff hne hbdd).mp le_rfl
  rw [hasWeightedLittlestoneDimGe_def] at hge
  obtain ⟨T, hT⟩ := hge
  exact two_pow_le_ncard_of_alphaShatteredBy hT hα hF

/-- The $\alpha$-weighted Littlestone dimension of a matrix $A : X \times Y \to \mathbb{R}$,
viewing its columns $y \mapsto (x \mapsto A(x, y))$ as a function class on $X$. -/
noncomputable def matrixWeightedLittlestoneDim {X Y : Type*} (A : Matrix X Y ℝ) (α : ℝ) : ℕ :=
  weightedLittlestoneDim (Set.range fun y x ↦ A x y) α

/-- Definitional equality for `ProbabilityTheory.matrixWeightedLittlestoneDim`. -/
lemma matrixWeightedLittlestoneDim_def {X Y : Type*} (A : Matrix X Y ℝ) (α : ℝ) :
    matrixWeightedLittlestoneDim A α = weightedLittlestoneDim (Set.range fun y x ↦ A x y) α := by
  rfl

/-- For a matrix with finite column index $Y$ and positive margin $\alpha > 0$, the set of
$\alpha$-shatterable depths is bounded above. -/
lemma bddAbove_hasWeightedLittlestoneDimGe_matrix {X Y : Type*} [Finite Y] (A : Matrix X Y ℝ)
    {α : ℝ} (hα : 0 < α) :
    BddAbove { d : ℕ | HasWeightedLittlestoneDimGe (Set.range fun y x ↦ A x y) α d } :=
  bddAbove_hasWeightedLittlestoneDimGe_of_finite (Set.finite_range _) hα

/-- Reindexing rows and columns via `Matrix.submatrix` cannot increase the $\alpha$-weighted
Littlestone dimension when the ambient matrix has finitely many columns and $\alpha > 0$. -/
theorem matrixWeightedLittlestoneDim_submatrix_le {X Y X' Y' : Type*} [Finite Y]
    (A : Matrix X Y ℝ) (r : X' → X) (c : Y' → Y) {α : ℝ} (hα : 0 < α) :
    matrixWeightedLittlestoneDim (A.submatrix r c) α ≤ matrixWeightedLittlestoneDim A α := by
  have hbdd := bddAbove_hasWeightedLittlestoneDimGe_matrix A hα
  by_cases hY' : Nonempty Y'
  · have : Nonempty Y := hY'.map c
    have hne : (Set.range fun y' x' ↦ (A.submatrix r c) x' y').Nonempty :=
      Set.range_nonempty _
    rw [matrixWeightedLittlestoneDim_def, weightedLittlestoneDim_def]
    refine csSup_le ⟨0, hasWeightedLittlestoneDimGe_zero_iff.mpr hne⟩ fun d hd ↦ ?_
    rw [Set.mem_ofPred_eq, hasWeightedLittlestoneDimGe_def] at hd
    obtain ⟨T', hT'⟩ := hd
    rw [matrixWeightedLittlestoneDim_def]
    refine (le_weightedLittlestoneDim_iff (Set.range_nonempty _) hbdd).mpr ?_
    rw [hasWeightedLittlestoneDimGe_def]
    refine ⟨T'.mapQuery r, ?_⟩
    rw [WeightedMistakeTree.alphaShatteredBy_mapQuery_iff]
    refine hT'.mono ?_
    rintro _ ⟨y', rfl⟩
    exact ⟨fun x ↦ A x (c y'), ⟨c y', rfl⟩, rfl⟩
  · have hemp : { d : ℕ | HasWeightedLittlestoneDimGe
        (Set.range fun y' x' ↦ (A.submatrix r c) x' y') α d } = ∅ := by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hd; obtain ⟨_, y', _⟩ := hd.nonempty; exact hY' ⟨y'⟩
    rw [matrixWeightedLittlestoneDim_def, weightedLittlestoneDim_def, hemp, sSup_empty]
    exact Nat.zero_le _

/-- Any depth $d \le \mathrm{WLdim}_\alpha(A)$ for a nonempty finite column index $Y$ and
$\alpha > 0$ is witnessed by an $\alpha$-shattered weighted mistake tree. -/
theorem hasWeightedLittlestoneDimGe_of_le_matrixWeightedLittlestoneDim {X Y : Type*}
    [Finite Y] [Nonempty Y] (A : Matrix X Y ℝ) {α : ℝ} (hα : 0 < α) {d : ℕ}
    (hd : d ≤ matrixWeightedLittlestoneDim A α) :
    HasWeightedLittlestoneDimGe (Set.range fun y x ↦ A x y) α d := by
  rw [matrixWeightedLittlestoneDim_def] at hd
  exact (le_weightedLittlestoneDim_iff (Set.range_nonempty _)
    (bddAbove_hasWeightedLittlestoneDimGe_matrix A hα)).mp hd

/-- Exponential upper bound $2^{\mathrm{WLdim}_\alpha(A)} \le |Y|$ for a nonempty finite column
index $Y$ and $\alpha > 0$. -/
theorem two_pow_matrixWeightedLittlestoneDim_le_card {X Y : Type*} [Fintype Y] [Nonempty Y]
    (A : Matrix X Y ℝ) {α : ℝ} (hα : 0 < α) :
    2 ^ matrixWeightedLittlestoneDim A α ≤ Fintype.card Y := by
  have hge := hasWeightedLittlestoneDimGe_of_le_matrixWeightedLittlestoneDim A hα le_rfl
  rw [hasWeightedLittlestoneDimGe_def] at hge
  obtain ⟨T, hT⟩ := hge
  exact two_pow_le_card_of_alphaShatteredBy A hT hα

/-! ### Exact Bridge to Binary Littlestone Trees and Nontrivial Witnesses -/

/-- Embed a classical binary `ProbabilityTheory.MistakeTree` as a zero-weight
`WeightedMistakeTree` by reversing the `false`/`true` branches to match the upper/lower margin
convention (`left` for $+1$, `right` for $-1$). -/
def MistakeTree.toWeightedMistakeTree {X : Type*} :
    ∀ {d : ℕ}, MistakeTree X d → WeightedMistakeTree X d
  | 0, .leaf => .leaf
  | _ + 1, .node x left right =>
    .node x 0 right.toWeightedMistakeTree left.toWeightedMistakeTree

/-- Embedding a leaf binary mistake tree produces a leaf weighted mistake tree. -/
@[simp, grind =]
lemma MistakeTree.toWeightedMistakeTree_leaf {X : Type*} :
    (MistakeTree.leaf : MistakeTree X 0).toWeightedMistakeTree = .leaf := by
  rw [MistakeTree.toWeightedMistakeTree.eq_1]

/-- Embedding an internal binary mistake tree sets the root threshold weight to $0$ and swaps the
embedded subtrees. -/
@[simp, grind =]
lemma MistakeTree.toWeightedMistakeTree_node {X : Type*} {d : ℕ} (x : X)
    (left right : MistakeTree X d) :
    (MistakeTree.node x left right).toWeightedMistakeTree =
      .node x 0 right.toWeightedMistakeTree left.toWeightedMistakeTree := by
  rw [MistakeTree.toWeightedMistakeTree.eq_2]

/-- **Tree-level equivalence for $\{-1, 1\}$-valued classes**: a binary mistake tree $T$ is
shattered by $H \subseteq \mathrm{Bool}^X$ if and only if its zero-weight embedding is
$2$-shattered by the $\{-1, 1\}$-encoded class. -/
theorem MistakeTree.toWeightedMistakeTree_alphaShatteredBy_iff {X : Type*} {d : ℕ}
    (T : MistakeTree X d) (H : Set (X → Bool)) :
    T.toWeightedMistakeTree.AlphaShatteredBy 2
        ((fun h x ↦ if h x then (1 : ℝ) else -1) '' H) ↔ T.ShatteredBy H := by
  induction T generalizing H with
  | leaf =>
    simp [Set.Nonempty]
  | node x left right ihL ihR =>
    have hslice_false : {f ∈ (fun h x ↦ if h x then (1 : ℝ) else -1) '' H | f x ≤ 0 - 2 / 2} =
        (fun h x ↦ if h x then (1 : ℝ) else -1) '' {h ∈ H | h x = false} := by
      ext f; simp only [Set.mem_sep_iff, Set.mem_image, zero_sub]
      constructor
      · rintro ⟨⟨h, hh, rfl⟩, hfx⟩
        refine ⟨h, ⟨hh, ?_⟩, rfl⟩
        cases hbx : h x <;> simp [hbx] at hfx ⊢
        linarith
      · rintro ⟨h, ⟨hh, hhx⟩, rfl⟩
        exact ⟨⟨h, hh, rfl⟩, by simp [hhx]⟩
    have hslice_true : {f ∈ (fun h x ↦ if h x then (1 : ℝ) else -1) '' H | 0 + 2 / 2 ≤ f x} =
        (fun h x ↦ if h x then (1 : ℝ) else -1) '' {h ∈ H | h x = true} := by
      ext f; simp only [Set.mem_sep_iff, Set.mem_image, zero_add]
      constructor
      · rintro ⟨⟨h, hh, rfl⟩, hfx⟩
        refine ⟨h, ⟨hh, ?_⟩, rfl⟩
        cases hbx : h x <;> simp [hbx] at hfx ⊢
        linarith
      · rintro ⟨h, ⟨hh, hhx⟩, rfl⟩
        exact ⟨⟨h, hh, rfl⟩, by simp [hhx]⟩
    rw [toWeightedMistakeTree_node, WeightedMistakeTree.alphaShatteredBy_node,
      MistakeTree.shatteredBy_node, hslice_false, hslice_true, ihR, ihL, and_comm]

/-- Every node weight of a weighted mistake tree $2$-shattered by a $\{-1, 1\}$-valued class is
forced to equal $0$. -/
lemma WeightedMistakeTree.weightAt_eq_zero_of_alphaShatteredBy_boolToSign {X : Type*} {d : ℕ}
    {T : WeightedMistakeTree X d} {H : Set (X → Bool)}
    (hT : T.AlphaShatteredBy 2 ((fun h x ↦ if h x then (1 : ℝ) else -1) '' H))
    (b : Fin d → Bool) (i : Fin d) : T.weightAt b i = 0 := by
  have hM : ∀ f ∈ (fun h x ↦ if h x then (1 : ℝ) else -1) '' H, ∀ x, |f x| ≤ (1 : ℝ) := by
    rintro _ ⟨h, _, rfl⟩ x; dsimp only; split_ifs <;> norm_num
  have hle := hT.abs_weight_add_half_le hM b i
  norm_num at hle
  exact hle

private def WeightedMistakeTree.toFlippedMistakeTree {X : Type*} :
    ∀ {d : ℕ}, WeightedMistakeTree X d → MistakeTree X d
  | 0, .leaf => .leaf
  | _ + 1, .node x _ left right =>
    .node x right.toFlippedMistakeTree left.toFlippedMistakeTree

/-- **Exact dimension equivalence for $\{-1, 1\}$-valued classes**: a concept class
$H \subseteq \mathrm{Bool}^X$ has Littlestone dimension at least $d$ if and only if its
$\{-1, 1\}$-encoding has $2$-weighted Littlestone dimension at least $d$. -/
theorem hasWeightedLittlestoneDimGe_boolToSign_iff {X : Type*} (H : Set (X → Bool)) (d : ℕ) :
    HasWeightedLittlestoneDimGe ((fun h x ↦ if h x then (1 : ℝ) else -1) '' H) 2 d ↔
      HasLittlestoneDimGe H d := by
  constructor
  · rw [hasWeightedLittlestoneDimGe_def, hasLittlestoneDimGe_def]
    rintro ⟨T, hT⟩
    refine ⟨T.toFlippedMistakeTree, ?_⟩
    induction T generalizing H with
    | leaf =>
      simp only [WeightedMistakeTree.toFlippedMistakeTree, MistakeTree.shatteredBy_leaf]
      simpa [Set.Nonempty] using hT
    | node x w left right ihL ihR =>
      rw [WeightedMistakeTree.alphaShatteredBy_node] at hT
      have hTnode : (WeightedMistakeTree.node x w left right).AlphaShatteredBy 2
          ((fun h x ↦ if h x then (1 : ℝ) else -1) '' H) :=
        WeightedMistakeTree.alphaShatteredBy_node.mpr hT
      have hw0 : w = 0 :=
        WeightedMistakeTree.weightAt_eq_zero_of_alphaShatteredBy_boolToSign hTnode
          (fun _ ↦ false) 0
      subst hw0
      have hslice_false :
          {f ∈ (fun h x ↦ if h x then (1 : ℝ) else -1) '' H | f x ≤ 0 - 2 / 2} =
            (fun h x ↦ if h x then (1 : ℝ) else -1) '' {h ∈ H | h x = false} := by
        ext f; simp only [Set.mem_sep_iff, Set.mem_image, zero_sub]
        constructor
        · rintro ⟨⟨h, hh, rfl⟩, hfx⟩
          refine ⟨h, ⟨hh, ?_⟩, rfl⟩
          cases hbx : h x <;> simp [hbx] at hfx ⊢; linarith
        · rintro ⟨h, ⟨hh, hhx⟩, rfl⟩; exact ⟨⟨h, hh, rfl⟩, by simp [hhx]⟩
      have hslice_true :
          {f ∈ (fun h x ↦ if h x then (1 : ℝ) else -1) '' H | 0 + 2 / 2 ≤ f x} =
            (fun h x ↦ if h x then (1 : ℝ) else -1) '' {h ∈ H | h x = true} := by
        ext f; simp only [Set.mem_sep_iff, Set.mem_image, zero_add]
        constructor
        · rintro ⟨⟨h, hh, rfl⟩, hfx⟩
          refine ⟨h, ⟨hh, ?_⟩, rfl⟩
          cases hbx : h x <;> simp [hbx] at hfx ⊢; linarith
        · rintro ⟨h, ⟨hh, hhx⟩, rfl⟩; exact ⟨⟨h, hh, rfl⟩, by simp [hhx]⟩
      rw [hslice_true] at hT
      rw [hslice_false] at hT
      simp only [WeightedMistakeTree.toFlippedMistakeTree, MistakeTree.shatteredBy_node]
      exact ⟨ihR _ hT.2, ihL _ hT.1⟩
  · rw [hasLittlestoneDimGe_def, hasWeightedLittlestoneDimGe_def]
    rintro ⟨T, hT⟩
    exact ⟨T.toWeightedMistakeTree, (T.toWeightedMistakeTree_alphaShatteredBy_iff H).mpr hT⟩

/-- Nontrivial positive witness on `Bool → ℝ`: the $2 \times 2$ sign-matching matrix
$A(x, y) = \pm 1$ $\alpha$-shatters depth $1$ at $\alpha = 2$ and satisfies
`matrixWeightedLittlestoneDim A 2 = 1`. -/
lemma exists_nontrivial_hasWeightedLittlestoneDimGe :
    ∃ (X : Type) (_ : Nontrivial X) (Y : Type) (_ : Fintype Y) (_ : Nontrivial Y)
      (A : Matrix X Y ℝ) (T : WeightedMistakeTree X 1),
      T.AlphaShatteredBy 2 (Set.range fun y x ↦ A x y) ∧
        HasWeightedLittlestoneDimGe (Set.range fun y x ↦ A x y) 2 1 ∧
        matrixWeightedLittlestoneDim A 2 = 1 := by
  let A : Matrix Bool Bool ℝ := Matrix.of fun x y ↦ if x = y then 1 else -1
  let T : WeightedMistakeTree Bool 1 := .node false 0 .leaf .leaf
  have hT : T.AlphaShatteredBy 2 (Set.range fun y x ↦ A x y) := by
    rw [WeightedMistakeTree.alphaShatteredBy_node]
    refine ⟨WeightedMistakeTree.alphaShatteredBy_leaf.mpr ?_,
      WeightedMistakeTree.alphaShatteredBy_leaf.mpr ?_⟩
    · refine ⟨fun x ↦ A x false, ⟨false, rfl⟩, ?_⟩
      norm_num [A]
    · refine ⟨fun x ↦ A x true, ⟨true, rfl⟩, ?_⟩
      norm_num [A]
  have hge1 : HasWeightedLittlestoneDimGe (Set.range fun y x ↦ A x y) 2 1 := by
    rw [hasWeightedLittlestoneDimGe_def]; exact ⟨T, hT⟩
  have hdim_le : matrixWeightedLittlestoneDim A 2 ≤ 1 := by
    rw [matrixWeightedLittlestoneDim_def,
      weightedLittlestoneDim_le_iff (bddAbove_hasWeightedLittlestoneDimGe_matrix A (by norm_num))]
    rw [hasWeightedLittlestoneDimGe_def]
    rintro ⟨T2, hT2⟩
    have hcard := two_pow_le_card_of_alphaShatteredBy A hT2 (by norm_num)
    norm_num at hcard
  have hdim_ge : 1 ≤ matrixWeightedLittlestoneDim A 2 := by
    rw [matrixWeightedLittlestoneDim_def]
    exact (le_weightedLittlestoneDim_iff (Set.range_nonempty _)
      (bddAbove_hasWeightedLittlestoneDimGe_matrix A (by norm_num))).mpr hge1
  exact ⟨Bool, inferInstance, Bool, inferInstance, inferInstance, A, T, hT, hge1,
    le_antisymm hdim_le hdim_ge⟩

/-- Nontrivial negative witness on `Bool → ℝ`: the $2 \times 2$ sign-matching matrix shatters
depth $1$ at $\alpha = 2$ yet fails to $2$-shatter any depth-$2$ weighted mistake tree, and a
nonempty singleton class fails depth-$1$ $2$-shattering. -/
lemma exists_nontrivial_not_hasWeightedLittlestoneDimGe :
    (∃ (X : Type) (_ : Nontrivial X) (Y : Type) (_ : Fintype Y) (_ : Nontrivial Y)
      (A : Matrix X Y ℝ),
      HasWeightedLittlestoneDimGe (Set.range fun y x ↦ A x y) 2 1 ∧
        ¬ HasWeightedLittlestoneDimGe (Set.range fun y x ↦ A x y) 2 2 ∧
        ∀ T : WeightedMistakeTree X 2, ¬ T.AlphaShatteredBy 2 (Set.range fun y x ↦ A x y)) ∧
    (∃ (X : Type) (_ : Nontrivial X) (F : Set (X → ℝ)),
      F.Nonempty ∧ ¬ HasWeightedLittlestoneDimGe F 2 1 ∧ weightedLittlestoneDim F 2 = 0) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨X, hX, Y, hFY, hNY, A, _, _, hge1, hdim1⟩ :=
      exists_nontrivial_hasWeightedLittlestoneDimGe
    have := hFY
    have hne : (Set.range fun y x ↦ A x y).Nonempty := hge1.nonempty
    have hnot2 : ¬ HasWeightedLittlestoneDimGe (Set.range fun y x ↦ A x y) 2 2 := by
      rw [← weightedLittlestoneDim_lt_iff hne
        (bddAbove_hasWeightedLittlestoneDimGe_matrix A (by norm_num)),
        ← matrixWeightedLittlestoneDim_def, hdim1]
      norm_num
    refine ⟨X, hX, Y, hFY, hNY, A, hge1, hnot2, fun T hT ↦ hnot2 ?_⟩
    rw [hasWeightedLittlestoneDimGe_def]; exact ⟨T, hT⟩
  · let f₀ : Bool → ℝ := fun _ ↦ 0
    have hnot1 : ¬ HasWeightedLittlestoneDimGe ({f₀} : Set (Bool → ℝ)) 2 1 := by
      rw [hasWeightedLittlestoneDimGe_def]
      rintro ⟨T, hT⟩
      have hcard := two_pow_le_ncard_of_alphaShatteredBy hT (by norm_num) (Set.finite_singleton f₀)
      norm_num at hcard
    have hdim0 : weightedLittlestoneDim ({f₀} : Set (Bool → ℝ)) 2 ≤ 0 :=
      (weightedLittlestoneDim_le_iff
        (bddAbove_hasWeightedLittlestoneDimGe_of_finite (Set.finite_singleton f₀)
          (by norm_num))).mpr hnot1
    exact ⟨Bool, inferInstance, {f₀}, Set.singleton_nonempty f₀, hnot1,
      Nat.eq_zero_of_le_zero hdim0⟩

end WeightedLittlestone

end ProbabilityTheory
