module

public import PaperLib.Computability.DecisionTree.BreadthFirstIndexing
public import Mathlib.Data.Matrix.Mul
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Oblique and Axis-Aligned Hyperplane Decision Trees over Ordered Rings

This module formalizes multivariate (oblique) and univariate (axis-aligned) affine hyperplane
decision trees over general semirings, rings, linearly ordered semirings, and linearly ordered
rings, building on breadth-first binary decision tree indexing:

- Affine hyperplane evaluation (`hyperplaneEval`) over `[Fintype J] [Semiring R]`, Euclidean dot
  pairing identity (`eval_eq_dot_add`), zero-vector/intercept identities, and commutativity over
  `[CommSemiring R]`, together with computable single-step oblique branching (`routeStep`) over
  `[Fintype J] [Semiring R] [LinearOrder R]` and child/depth/level invariants.
- Bundled multivariate oblique decision trees (`ObliqueDecisionTree`), recursive $k$-step routing
  (`routeFrom`), terminal leaf assignment (`routedLeaf`), leaf regions (`leafRegion`), prediction
  functions (`predict`), node-locality congruence (`routeFrom_congr`, `routedLeaf_congr`,
  `predict_congr`), feature-space partition (`disjoint_region`, `leafRegion_eq_empty_of_notMem`,
  `iUnion_leafRegion`), semiring one-hot indicator expansion (`predict_eq_sum`), and the $2^D$
  image cardinality bound (`natCard_range_predict_le`).
- Coordinate unit weight vectors (`univariateWeight`), threshold intercepts (`univariateIntercept`),
  axis-aligned trees (`ObliqueDecisionTree.IsAxisAligned`), depth-$1$ coordinate stumps
  (`univariateStump`), bivariate oblique stumps (`obliquePairStump`), strict generalization of
  axis-aligned trees by oblique trees (`not_isAxisAligned_obliquePairStump`,
  `exists_isAxisAligned_and_not_isAxisAligned`), and nontriviality/separation witnesses
  (`exists_routedLeaf_ne`, `exists_predict_ne`, `instNontrivialObliqueDecisionTree`).

## Main declarations

- `BinaryDecisionTree.hyperplaneEval`, `BinaryDecisionTree.routeStep`: affine hyperplane evaluation
  and computable single-step oblique branching on breadth-first node indices.
- `BinaryDecisionTree.ObliqueDecisionTree`, `BinaryDecisionTree.ObliqueDecisionTree.routeFrom`,
  `BinaryDecisionTree.ObliqueDecisionTree.routedLeaf`,
  `BinaryDecisionTree.ObliqueDecisionTree.leafRegion`,
  `BinaryDecisionTree.ObliqueDecisionTree.predict`: oblique decision tree data, recursive
  root-to-leaf routing, leaf regions, and decision functions.
- `BinaryDecisionTree.ObliqueDecisionTree.routeFrom_congr`,
  `BinaryDecisionTree.ObliqueDecisionTree.routedLeaf_congr`,
  `BinaryDecisionTree.ObliqueDecisionTree.predict_congr`,
  `BinaryDecisionTree.ObliqueDecisionTree.natCard_range_predict_le`: node-locality congruence on
  $\mathcal{B}_D$ and $\mathcal{L}_D$ and $2^D$ range cardinality bound.
- `BinaryDecisionTree.univariateWeight`, `BinaryDecisionTree.univariateIntercept`,
  `BinaryDecisionTree.ObliqueDecisionTree.IsAxisAligned`, `BinaryDecisionTree.univariateStump`,
  `BinaryDecisionTree.obliquePairStump`: coordinate unit weights, threshold intercepts, axis-aligned
  predicate, coordinate stumps, and bivariate oblique stumps.
- `BinaryDecisionTree.not_isAxisAligned_obliquePairStump`,
  `BinaryDecisionTree.exists_isAxisAligned_and_not_isAxisAligned`,
  `BinaryDecisionTree.instNontrivialObliqueDecisionTree`: strict separation of oblique from
  axis-aligned decision trees and carrier nontriviality over nontrivial rings.

## References

* Shrisha Rao, *The Limits of AI Explainability: An Algorithmic Information Theory Approach*,
  arXiv:2504.20676 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BinaryDecisionTree

section HyperplaneSemiring

variable {J R : Type*} [Fintype J] [Semiring R]

/-- Affine hyperplane evaluation $h(a, b, x) = \sum_{j \in J} a_j x_j + b$ for a weight vector
$a : J \to R$, an intercept $b \in R$, and a feature vector $x : J \to R$ over a finite index type
$J$ and a semiring $R$. -/
def hyperplaneEval (a : J → R) (b : R) (x : J → R) : R :=
  ∑ j, a j * x j + b

/-- Definitional equality for `hyperplaneEval`. -/
lemma hyperplaneEval_def (a : J → R) (b : R) :
    hyperplaneEval a b = fun x ↦ ∑ j, a j * x j + b :=
  rfl

/-- Unfolding formula for affine hyperplane evaluation $h(a, b, x) = \sum_{j \in J} a_j x_j + b$. -/
@[grind =]
lemma hyperplaneEval_apply (a : J → R) (b : R) (x : J → R) :
    hyperplaneEval a b x = ∑ j, a j * x j + b :=
  rfl

/-- Affine hyperplane evaluation $h(a, b, x)$ equals the dot pairing $a \cdot x$ plus the
intercept $b$. -/
lemma eval_eq_dot_add (a : J → R) (b : R) (x : J → R) :
    hyperplaneEval a b x = a ⬝ᵥ x + b :=
  rfl

/-- Evaluating an affine hyperplane with the zero weight vector $0 : J \to R$ returns its
intercept $b$. -/
@[simp]
lemma eval_zero_weight (b : R) (x : J → R) :
    hyperplaneEval (0 : J → R) b x = b := by
  simp [hyperplaneEval_apply]

/-- Evaluating an affine hyperplane at the zero feature vector $0 : J \to R$ returns its
intercept $b$. -/
@[simp]
lemma eval_zero_sample (a : J → R) (b : R) :
    hyperplaneEval a b (0 : J → R) = b := by
  simp [hyperplaneEval_apply]

/-- Adding $b_2$ to the hyperplane intercept shifts $h(a, b_1, x)$ by $+ b_2$. -/
lemma eval_add_intercept (a : J → R) (b₁ b₂ : R) (x : J → R) :
    hyperplaneEval a (b₁ + b₂) x = hyperplaneEval a b₁ x + b₂ := by
  rw [hyperplaneEval_apply, hyperplaneEval_apply, add_assoc]

end HyperplaneSemiring

section HyperplaneCommSemiring

variable {J R : Type*} [Fintype J] [CommSemiring R]

/-- Over a commutative semiring $R$, affine hyperplane evaluation is symmetric in the weight vector
$a$ and feature vector $x$. -/
lemma eval_comm (a : J → R) (b : R) (x : J → R) :
    hyperplaneEval a b x = hyperplaneEval x b a := by
  simp only [hyperplaneEval_apply, mul_comm]

end HyperplaneCommSemiring

section RouteStepOrderedSemiring

variable {J R : Type*} [Fintype J] [Semiring R] [LinearOrder R]

/-- Single-step oblique branching map $\tau(a, b, t, x)$ at breadth-first node $t \in \mathbb{N}$:
inputs in the closed half-space $h(a, b, x) \le 0$ route to $\mathrm{left}(t) = 2t + 1$, while
inputs in the open half-space $h(a, b, x) > 0$ route to $\mathrm{right}(t) = 2t + 2$. -/
def routeStep (a : J → R) (b : R) (t : ℕ) (x : J → R) : ℕ :=
  if hyperplaneEval a b x ≤ 0 then leftChild t else rightChild t

/-- Definitional equality for `routeStep`. -/
lemma routeStep_def (a : J → R) (b : R) (t : ℕ) :
    routeStep a b t = fun x ↦ if hyperplaneEval a b x ≤ 0 then leftChild t else rightChild t :=
  rfl

/-- Unfolding formula for single-step oblique routing $\tau(a, b, t, x)$. -/
@[grind =]
lemma routeStep_apply (a : J → R) (b : R) (t : ℕ) (x : J → R) :
    routeStep a b t x = if hyperplaneEval a b x ≤ 0 then leftChild t else rightChild t :=
  rfl

/-- When $h(a, b, x) \le 0$, single-step oblique routing sends $x$ to $\mathrm{left}(t)$. -/
lemma routeStep_left {a : J → R} {b : R} {t : ℕ} {x : J → R}
    (h : hyperplaneEval a b x ≤ 0) : routeStep a b t x = leftChild t := by
  simp only [routeStep_apply, h, ↓reduceIte]

/-- Arithmetic form of left-branch routing: when $h(a, b, x) \le 0$,
$\tau(a, b, t, x) = 2t + 1$. -/
lemma routeStep_left_eq {a : J → R} {b : R} {t : ℕ} {x : J → R}
    (h : hyperplaneEval a b x ≤ 0) : routeStep a b t x = 2 * t + 1 := by
  rw [routeStep_left h, leftChild_apply]

/-- When $0 < h(a, b, x)$, single-step oblique routing sends $x$ to $\mathrm{right}(t)$. -/
lemma routeStep_right {a : J → R} {b : R} {t : ℕ} {x : J → R}
    (h : 0 < hyperplaneEval a b x) : routeStep a b t x = rightChild t := by
  simp only [routeStep_apply, not_le.mpr h, ↓reduceIte]

/-- Arithmetic form of right-branch routing: when $0 < h(a, b, x)$,
$\tau(a, b, t, x) = 2t + 2$. -/
lemma routeStep_right_eq {a : J → R} {b : R} {t : ℕ} {x : J → R}
    (h : 0 < hyperplaneEval a b x) : routeStep a b t x = 2 * t + 2 := by
  rw [routeStep_right h, rightChild_apply]

/-- At any node $t \in \mathbb{N}$, $\tau(a, b, t, x)$ equals either $\mathrm{left}(t)$ or
$\mathrm{right}(t)$. -/
lemma routeStep_cases (a : J → R) (b : R) (t : ℕ) (x : J → R) :
    routeStep a b t x = leftChild t ∨ routeStep a b t x = rightChild t := by
  rw [routeStep_apply]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Single-step oblique routing from node $t$ always lands in the $1$-step descendant set
$\mathcal{L}^{(1)}(t)$. -/
lemma routeStep_mem_sub (a : J → R) (b : R) (t : ℕ) (x : J → R) :
    routeStep a b t x ∈ subtreeLeaves 1 t := by
  rw [subtreeLeaves_succ, subtreeLeaves_zero, subtreeLeaves_zero, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_singleton]
  exact routeStep_cases a b t x

/-- Single-step oblique routing increments logarithmic node depth by $1$. -/
@[simp]
lemma nodeDepth_routeStep (a : J → R) (b : R) (t : ℕ) (x : J → R) :
    nodeDepth (routeStep a b t x) = nodeDepth t + 1 := by
  rcases routeStep_cases a b t x with h | h
  · rw [h, depth_leftChild]
  · rw [h, depth_rightChild]

/-- If $t \in \mathcal{B}(d)$, then single-step oblique routing sends any feature vector $x$ to a
node in $\mathcal{B}(d + 1)$. -/
lemma routeStep_level (a : J → R) (b : R) {d t : ℕ} (ht : t ∈ levelBranchNodes d) (x : J → R) :
    routeStep a b t x ∈ levelBranchNodes (d + 1) := by
  rcases routeStep_cases a b t x with h | h
  · rw [h]
    exact left_mem_level ht
  · rw [h]
    exact right_mem_level ht

end RouteStepOrderedSemiring

/-- A multivariate (oblique) complete binary decision tree over a feature index type $J$ and scalar
carrier $R$, consisting of a tree depth $D \in \mathbb{N}$, node weight vectors $a_t : J \to R$
($t \in \mathbb{N}$), node intercepts $b_t \in R$ ($t \in \mathbb{N}$), and leaf labels
$c_\ell \in R$ ($\ell \in \mathbb{N}$). -/
@[ext]
structure ObliqueDecisionTree (J R : Type*) where
  /-- Tree depth $\mathrm{depth}(T) = D \in \mathbb{N}$ of the complete binary decision tree. -/
  depth : ℕ
  /-- Splitting hyperplane weight vector $a_t : J \to R$ at breadth-first node $t$. -/
  weight : ℕ → J → R
  /-- Splitting hyperplane intercept $b_t \in R$ at breadth-first node $t \in \mathbb{N}$. -/
  intercept : ℕ → R
  /-- Output label $c_\ell \in R$ assigned to leaf index $\ell \in \mathbb{N}$. -/
  leafLabel : ℕ → R

namespace ObliqueDecisionTree

section MkProjections

variable {J R : Type*}

/-- Constructor projection for `ObliqueDecisionTree.depth`. -/
@[simp]
lemma mk_depth (D : ℕ) (w : ℕ → J → R) (b : ℕ → R) (c : ℕ → R) :
    (ObliqueDecisionTree.mk D w b c).depth = D :=
  rfl

/-- Constructor projection for `ObliqueDecisionTree.weight`. -/
@[simp]
lemma mk_weight (D : ℕ) (w : ℕ → J → R) (b : ℕ → R) (c : ℕ → R) :
    (ObliqueDecisionTree.mk D w b c).weight = w :=
  rfl

/-- Constructor projection for `ObliqueDecisionTree.intercept`. -/
@[simp]
lemma mk_intercept (D : ℕ) (w : ℕ → J → R) (b : ℕ → R) (c : ℕ → R) :
    (ObliqueDecisionTree.mk D w b c).intercept = b :=
  rfl

/-- Constructor projection for `ObliqueDecisionTree.leafLabel`. -/
@[simp]
lemma mk_leafLabel (D : ℕ) (w : ℕ → J → R) (b : ℕ → R) (c : ℕ → R) :
    (ObliqueDecisionTree.mk D w b c).leafLabel = c :=
  rfl

end MkProjections

section RoutingAndPartition

variable {J R : Type*} [Fintype J] [Semiring R] [LinearOrder R]

/-- Recursive $k$-step routing map $\tau_T^{(k)}(t, x)$ of a feature vector $x : J \to R$ in an
oblique decision tree $T$ starting from breadth-first node $t \in \mathbb{N}$. -/
def routeFrom (T : ObliqueDecisionTree J R) : ℕ → ℕ → (J → R) → ℕ
  | 0, t, _ => t
  | k + 1, t, x => T.routeFrom k (routeStep (T.weight t) (T.intercept t) t x) x

/-- Zero steps of oblique tree routing from node $t$ return $t$. -/
@[simp]
lemma routeFrom_zero (T : ObliqueDecisionTree J R) (t : ℕ) (x : J → R) :
    T.routeFrom 0 t x = t :=
  rfl

/-- Unfolding one step of $k$-step oblique tree routing from node $t$. -/
@[simp]
lemma routeFrom_succ (T : ObliqueDecisionTree J R) (k t : ℕ) (x : J → R) :
    T.routeFrom (k + 1) t x = T.routeFrom k (routeStep (T.weight t) (T.intercept t) t x) x :=
  rfl

/-- Step-addition composition for oblique tree routing:
$\tau_T^{(k_1 + k_2)}(t, x) = \tau_T^{(k_2)}(\tau_T^{(k_1)}(t, x), x)$. -/
lemma routeFrom_add (T : ObliqueDecisionTree J R) (k₁ k₂ t : ℕ) (x : J → R) :
    T.routeFrom (k₁ + k₂) t x = T.routeFrom k₂ (T.routeFrom k₁ t x) x := by
  induction k₁ generalizing t with
  | zero => simp
  | succ k₁ ih =>
    rw [Nat.succ_add, routeFrom_succ, routeFrom_succ, ih]

/-- The terminal routed leaf $\ell_T(x) = \tau_T^{(D)}(0, x)$ reached by routing $x : J \to R$ for
$D = T.\mathrm{depth}$ steps from the root node $0$. -/
def routedLeaf (T : ObliqueDecisionTree J R) (x : J → R) : ℕ :=
  T.routeFrom T.depth 0 x

/-- Definitional equality for `ObliqueDecisionTree.routedLeaf`. -/
lemma routedLeaf_def (T : ObliqueDecisionTree J R) :
    T.routedLeaf = fun x ↦ T.routeFrom T.depth 0 x :=
  rfl

/-- Unfolding formula for the terminal leaf $\ell_T(x) = \tau_T^{(D)}(0, x)$. -/
@[grind =]
lemma routedLeaf_apply (T : ObliqueDecisionTree J R) (x : J → R) :
    T.routedLeaf x = T.routeFrom T.depth 0 x :=
  rfl

/-- Constructor unfolding of `ObliqueDecisionTree.routedLeaf` on an explicit
`ObliqueDecisionTree.mk`. -/
@[simp, grind =]
lemma routedLeaf_mk (D : ℕ) (w : ℕ → J → R) (b : ℕ → R) (c : ℕ → R) (x : J → R) :
    (ObliqueDecisionTree.mk D w b c).routedLeaf x =
      (ObliqueDecisionTree.mk D w b c).routeFrom D 0 x :=
  rfl

/-- The leaf region $R_T(\ell) = \{x : J \to R \mid \ell_T(x) = \ell\}$ of inputs routed by $T$ to
node index $\ell \in \mathbb{N}$. -/
def leafRegion (T : ObliqueDecisionTree J R) (ℓ : ℕ) : Set (J → R) :=
  {x | T.routedLeaf x = ℓ}

/-- Definitional equality for `ObliqueDecisionTree.leafRegion`. -/
lemma leafRegion_def (T : ObliqueDecisionTree J R) :
    T.leafRegion = fun ℓ ↦ {x | T.routedLeaf x = ℓ} :=
  rfl

/-- Unfolding formula for the leaf region $R_T(\ell) = \{x : J \to R \mid \ell_T(x) = \ell\}$. -/
@[grind =]
lemma leafRegion_apply (T : ObliqueDecisionTree J R) (ℓ : ℕ) :
    T.leafRegion ℓ = {x | T.routedLeaf x = ℓ} :=
  rfl

/-- A feature vector $x : J \to R$ belongs to $R_T(\ell)$ if and only if $\ell_T(x) = \ell$. -/
@[simp, grind =]
lemma mem_leafRegion (T : ObliqueDecisionTree J R) (ℓ : ℕ) (x : J → R) :
    x ∈ T.leafRegion ℓ ↔ T.routedLeaf x = ℓ :=
  Iff.rfl

/-- Decision function $F_T(x) = c_{\ell_T(x)}$ of an oblique decision tree $T$, returning the leaf
label at the terminal leaf reached by $x$. -/
def predict (T : ObliqueDecisionTree J R) (x : J → R) : R :=
  T.leafLabel (T.routedLeaf x)

/-- Definitional equality for `ObliqueDecisionTree.predict`. -/
lemma predict_def (T : ObliqueDecisionTree J R) :
    T.predict = fun x ↦ T.leafLabel (T.routedLeaf x) :=
  rfl

/-- Unfolding formula for the decision function $F_T(x) = c_{\ell_T(x)}$. -/
@[simp, grind =]
lemma predict_apply (T : ObliqueDecisionTree J R) (x : J → R) :
    T.predict x = T.leafLabel (T.routedLeaf x) :=
  rfl

/-- Starting from any node $t \in \mathbb{N}$, $k$ steps of oblique tree routing land in the
$k$-step descendant set $\mathcal{L}^{(k)}(t)$. -/
lemma routeFrom_mem_sub (T : ObliqueDecisionTree J R) (k t : ℕ) (x : J → R) :
    T.routeFrom k t x ∈ subtreeLeaves k t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [routeFrom_succ, subtreeLeaves_succ, Finset.mem_union]
    rcases routeStep_cases (T.weight t) (T.intercept t) t x with h | h
    · exact Or.inl (h ▸ ih (leftChild t))
    · exact Or.inr (h ▸ ih (rightChild t))

/-- Routing $k$ steps from node $t$ increments logarithmic node depth by $k$:
$\mathrm{depth}(\tau_T^{(k)}(t, x)) = \mathrm{depth}(t) + k$. -/
@[simp]
lemma nodeDepth_routeFrom (T : ObliqueDecisionTree J R) (k t : ℕ) (x : J → R) :
    nodeDepth (T.routeFrom k t x) = nodeDepth t + k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [routeFrom_succ, ih, nodeDepth_routeStep]
    omega

/-- Starting from a node $t \in \mathcal{B}(d)$, $k$ steps of oblique tree routing land in
$\mathcal{B}(d + k)$. -/
lemma routeFrom_level (T : ObliqueDecisionTree J R) {d t : ℕ} (k : ℕ)
    (ht : t ∈ levelBranchNodes d) (x : J → R) :
    T.routeFrom k t x ∈ levelBranchNodes (d + k) := by
  rw [mem_level_iff, nodeDepth_routeFrom, mem_level_iff.mp ht]

/-- For every feature vector $x : J \to R$, the terminal leaf $\ell_T(x)$ belongs to
$\mathcal{L}_D$ at depth $D = T.\mathrm{depth}$. -/
lemma routedLeaf_mem (T : ObliqueDecisionTree J R) (x : J → R) :
    T.routedLeaf x ∈ leafNodes T.depth := by
  rw [← subtreeLeaves_root, routedLeaf_apply]
  exact T.routeFrom_mem_sub T.depth 0 x

/-- The terminal leaf $\ell_T(x)$ has logarithmic node depth $T.\mathrm{depth}$. -/
@[simp]
lemma nodeDepth_routedLeaf (T : ObliqueDecisionTree J R) (x : J → R) :
    nodeDepth (T.routedLeaf x) = T.depth := by
  rw [routedLeaf_apply, nodeDepth_routeFrom, nodeDepth_zero, zero_add]

/-- Node-locality congruence for $k$-step oblique routing: if $\mathrm{depth}(t) + k \le D$ and
$T_1, T_2$ have identical hyperplane weights and intercepts on all branch nodes in $\mathcal{B}_D$,
then $\tau_{T_1}^{(k)}(t, x) = \tau_{T_2}^{(k)}(t, x)$. -/
lemma routeFrom_congr {T₁ T₂ : ObliqueDecisionTree J R} {D k t : ℕ} (hk : nodeDepth t + k ≤ D)
    (hw : ∀ u ∈ branchNodes D, T₁.weight u = T₂.weight u ∧ T₁.intercept u = T₂.intercept u)
    (x : J → R) :
    T₁.routeFrom k t x = T₂.routeFrom k t x := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    have ht_lt : nodeDepth t < D := by omega
    obtain ⟨hwt, hbt⟩ := hw t (mem_branch_iff_lt.mpr ht_lt)
    rw [routeFrom_succ, routeFrom_succ, hwt, hbt]
    refine ih ?_
    rw [nodeDepth_routeStep]
    omega

/-- Node-locality congruence for terminal routed leaves: two oblique decision trees of the same
depth $D$ with identical hyperplane weights and intercepts on $\mathcal{B}_D$ route every feature
vector $x : J \to R$ to the same terminal leaf. -/
lemma routedLeaf_congr {T₁ T₂ : ObliqueDecisionTree J R} (hD : T₁.depth = T₂.depth)
    (hw : ∀ t ∈ branchNodes T₁.depth, T₁.weight t = T₂.weight t ∧ T₁.intercept t = T₂.intercept t)
    (x : J → R) :
    T₁.routedLeaf x = T₂.routedLeaf x := by
  rw [routedLeaf_apply, routedLeaf_apply, ← hD]
  exact routeFrom_congr (by simp) hw x

/-- Node-locality congruence for predictions: two oblique decision trees of the same depth $D$ with
identical hyperplane weights and intercepts on $\mathcal{B}_D$ and identical leaf labels on
$\mathcal{L}_D$ compute the same decision function on $J \to R$. -/
lemma predict_congr {T₁ T₂ : ObliqueDecisionTree J R} (hD : T₁.depth = T₂.depth)
    (hw : ∀ t ∈ branchNodes T₁.depth, T₁.weight t = T₂.weight t ∧ T₁.intercept t = T₂.intercept t)
    (hc : ∀ ℓ ∈ leafNodes T₁.depth, T₁.leafLabel ℓ = T₂.leafLabel ℓ) (x : J → R) :
    T₁.predict x = T₂.predict x := by
  have hleaf : T₁.routedLeaf x = T₂.routedLeaf x := routedLeaf_congr hD hw x
  rw [predict_apply, predict_apply, ← hleaf]
  exact hc (T₁.routedLeaf x) (T₁.routedLeaf_mem x)

/-- Distinct node indices $\ell_1 \ne \ell_2$ have disjoint leaf regions $R_T(\ell_1)$ and
$R_T(\ell_2)$. -/
lemma disjoint_region (T : ObliqueDecisionTree J R) {ℓ₁ ℓ₂ : ℕ} (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (T.leafRegion ℓ₁) (T.leafRegion ℓ₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_leafRegion] at hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- For every node index $\ell \notin \mathcal{L}_D$ outside the depth-$D$ leaf set, the leaf region
$R_T(\ell)$ is empty. -/
lemma leafRegion_eq_empty_of_notMem (T : ObliqueDecisionTree J R) {ℓ : ℕ}
    (hℓ : ℓ ∉ leafNodes T.depth) :
    T.leafRegion ℓ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_leafRegion] at hx
  exact hℓ (hx ▸ T.routedLeaf_mem x)

/-- The leaf regions $R_T(\ell)$ over $\ell \in \mathcal{L}_D$ cover the entire feature space
$J \to R$. -/
lemma iUnion_leafRegion (T : ObliqueDecisionTree J R) :
    (⋃ ℓ ∈ leafNodes T.depth, T.leafRegion ℓ) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_leafRegion, Set.mem_univ, iff_true]
  exact ⟨T.routedLeaf x, T.routedLeaf_mem x, rfl⟩

/-- Semiring one-hot indicator expansion of the decision function:
$F_T(x) = \sum_{\ell \in \mathcal{L}_D} c_\ell \cdot \mathbf{1}_{\ell_T(x) = \ell}$. -/
lemma predict_eq_sum (T : ObliqueDecisionTree J R) (x : J → R) :
    T.predict x =
      ∑ ℓ ∈ leafNodes T.depth, T.leafLabel ℓ * (if T.routedLeaf x = ℓ then 1 else 0) := by
  rw [predict_apply, Finset.sum_eq_single (T.routedLeaf x)]
  · simp
  · intro ℓ _ hne
    simp [hne.symm]
  · exact fun hnot ↦ absurd (T.routedLeaf_mem x) hnot

/-- Every value predicted by $T$ belongs to the image of $\mathcal{L}_D$ under `T.leafLabel`. -/
lemma range_predict_subset (T : ObliqueDecisionTree J R) :
    Set.range T.predict ⊆ T.leafLabel '' (leafNodes T.depth : Set ℕ) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨T.routedLeaf x, Finset.mem_coe.mpr (T.routedLeaf_mem x), rfl⟩

/-- The range of the decision function $F_T : (J \to R) \to R$ is finite. -/
theorem finite_range_predict (T : ObliqueDecisionTree J R) :
    (Set.range T.predict).Finite :=
  ((leafNodes T.depth).finite_toSet.image T.leafLabel).subset T.range_predict_subset

/-- The range of the decision function $F_T : (J \to R) \to R$ has cardinality at most
$2^{T.\mathrm{depth}}$. -/
theorem natCard_range_predict_le (T : ObliqueDecisionTree J R) :
    Nat.card (Set.range T.predict) ≤ 2 ^ T.depth := by
  have hfin : (T.leafLabel '' (leafNodes T.depth : Set ℕ)).Finite :=
    (leafNodes T.depth).finite_toSet.image T.leafLabel
  calc
    Nat.card (Set.range T.predict)
      ≤ Nat.card (T.leafLabel '' (leafNodes T.depth : Set ℕ)) :=
        Nat.card_mono hfin T.range_predict_subset
    _ ≤ Nat.card (leafNodes T.depth : Set ℕ) :=
        Nat.card_image_le (leafNodes T.depth).finite_toSet
    _ = (leafNodes T.depth).card := Nat.card_eq_finsetCard (leafNodes T.depth)
    _ = 2 ^ T.depth := card_leafNodes T.depth

end RoutingAndPartition

end ObliqueDecisionTree

section UnivariateSemiring

variable {J R : Type*} [DecidableEq J] [Semiring R]

/-- Coordinate unit weight vector $e_j : J \to R$ with $1$ at coordinate $j$ and $0$ elsewhere. -/
def univariateWeight (j : J) : J → R :=
  Pi.single j 1

/-- Definitional equality for `univariateWeight`. -/
lemma univariateWeight_def (j : J) :
    (univariateWeight j : J → R) = Pi.single j 1 :=
  rfl

/-- Applying the coordinate unit vector $e_j : J \to R$ at index $k$ yields $1$ if $k = j$ and $0$
otherwise. -/
@[simp]
lemma univWeight_apply (j k : J) :
    (univariateWeight j k : R) = if k = j then 1 else 0 :=
  Pi.single_apply j (1 : R) k

/-- An oblique decision tree $T$ over $(J, R)$ is *axis-aligned* if at every internal branch node
$t \in \mathcal{B}_D$ its splitting weight vector $a_t$ equals a coordinate unit vector $e_j$ for
some feature $j \in J$. -/
def ObliqueDecisionTree.IsAxisAligned (T : ObliqueDecisionTree J R) : Prop :=
  ∀ t ∈ branchNodes T.depth, ∃ j : J, T.weight t = univariateWeight j

/-- Definitional equality for `ObliqueDecisionTree.IsAxisAligned`. -/
lemma ObliqueDecisionTree.isAxisAligned_def (T : ObliqueDecisionTree J R) :
    T.IsAxisAligned = ∀ t ∈ branchNodes T.depth, ∃ j : J, T.weight t = univariateWeight j :=
  rfl

/-- Characterization of axis-aligned oblique decision trees via coordinate unit weight vectors on
$\mathcal{B}_D$. -/
@[simp, grind =]
lemma ObliqueDecisionTree.isAxisAligned_iff (T : ObliqueDecisionTree J R) :
    T.IsAxisAligned ↔ ∀ t ∈ branchNodes T.depth, ∃ j : J, T.weight t = univariateWeight j :=
  Iff.rfl

end UnivariateSemiring

section UnivariateInterceptRing

variable {R : Type*} [Ring R]

/-- Univariate threshold intercept $b_{\mathrm{univ}}(\theta) = -\theta$ in a ring $R$. -/
def univariateIntercept (θ : R) : R :=
  -θ

/-- Definitional equality for `univariateIntercept`. -/
lemma univariateIntercept_def : (univariateIntercept : R → R) = fun θ ↦ -θ :=
  rfl

/-- Unfolding formula for the univariate threshold intercept
$b_{\mathrm{univ}}(\theta) = -\theta$. -/
@[simp, grind =]
lemma univIntercept_eq (θ : R) : univariateIntercept θ = -θ :=
  rfl

end UnivariateInterceptRing

section UnivariateStumpRing

variable {J R : Type*} [DecidableEq J] [Ring R]

/-- Depth-$1$ coordinate stump $S_{j,\theta}$ over $(J, R)$, splitting on feature $j \in J$ with
constant weight $e_j$, constant intercept $-\theta$, and parity-alternating binary leaf class labels
$c_\ell \in \{-1, 1\} \subseteq R$. -/
def univariateStump (j : J) (θ : R) : ObliqueDecisionTree J R where
  depth := 1
  weight := fun _ ↦ univariateWeight j
  intercept := fun _ ↦ univariateIntercept θ
  leafLabel := leafClassLabel

/-- Definitional equality for `univariateStump`. -/
lemma univariateStump_def (j : J) (θ : R) :
    univariateStump j θ =
      ObliqueDecisionTree.mk 1 (fun _ ↦ univariateWeight j) (fun _ ↦ univariateIntercept θ)
        leafClassLabel :=
  rfl

/-- The tree depth of the coordinate stump $S_{j,\theta}$ is $1$. -/
@[simp, grind =]
lemma univariateStump_depth (j : J) (θ : R) :
    (univariateStump j θ).depth = 1 :=
  rfl

/-- At every node $t \in \mathbb{N}$, the weight vector of $S_{j,\theta}$ is $e_j$. -/
@[simp, grind =]
lemma univariateStump_weight (j : J) (θ : R) (t : ℕ) :
    (univariateStump j θ).weight t = univariateWeight j :=
  rfl

/-- At every node $t \in \mathbb{N}$, the intercept of $S_{j,\theta}$ is
$b_{\mathrm{univ}}(\theta)$. -/
@[simp, grind =]
lemma univariateStump_intercept (j : J) (θ : R) (t : ℕ) :
    (univariateStump j θ).intercept t = univariateIntercept θ :=
  rfl

/-- At every leaf index $\ell \in \mathbb{N}$, the leaf label of $S_{j,\theta}$ is the canonical
alternating binary class label $c_\ell \in R$. -/
@[simp, grind =]
lemma univariateStump_leafLabel (j : J) (θ : R) (ℓ : ℕ) :
    (univariateStump j θ).leafLabel ℓ = leafClassLabel ℓ :=
  rfl

/-- Every coordinate stump $S_{j,\theta}$ is axis-aligned. -/
lemma isAxisAligned_univariateStump (j : J) (θ : R) :
    (univariateStump j θ).IsAxisAligned :=
  fun _ _ ↦ ⟨j, rfl⟩

/-- Depth-$1$ bivariate oblique stump over $(J, R)$ with root weight $e_{j_0} + e_{j_1}$, intercept
$-\theta$, and canonical alternating binary leaf class labels $c_\ell \in \{-1, 1\} \subseteq R$. -/
def obliquePairStump (j₀ j₁ : J) (θ : R) : ObliqueDecisionTree J R where
  depth := 1
  weight := fun _ ↦ univariateWeight j₀ + univariateWeight j₁
  intercept := fun _ ↦ univariateIntercept θ
  leafLabel := leafClassLabel

/-- Definitional equality for `obliquePairStump`. -/
lemma obliquePairStump_def (j₀ j₁ : J) (θ : R) :
    obliquePairStump j₀ j₁ θ =
      ObliqueDecisionTree.mk 1 (fun _ ↦ univariateWeight j₀ + univariateWeight j₁)
        (fun _ ↦ univariateIntercept θ) leafClassLabel :=
  rfl

/-- The tree depth of `obliquePairStump j₀ j₁ θ` is $1$. -/
@[simp, grind =]
lemma obliquePairStump_depth (j₀ j₁ : J) (θ : R) :
    (obliquePairStump j₀ j₁ θ).depth = 1 :=
  rfl

/-- At every node $t \in \mathbb{N}$, the weight vector of `obliquePairStump j₀ j₁ θ` is
$e_{j_0} + e_{j_1}$. -/
@[simp, grind =]
lemma obliquePairStump_weight (j₀ j₁ : J) (θ : R) (t : ℕ) :
    (obliquePairStump j₀ j₁ θ).weight t = univariateWeight j₀ + univariateWeight j₁ :=
  rfl

/-- At every node $t \in \mathbb{N}$, the intercept of `obliquePairStump j₀ j₁ θ` is
$b_{\mathrm{univ}}(\theta)$. -/
@[simp, grind =]
lemma obliquePairStump_intercept (j₀ j₁ : J) (θ : R) (t : ℕ) :
    (obliquePairStump j₀ j₁ θ).intercept t = univariateIntercept θ :=
  rfl

/-- At every leaf index $\ell \in \mathbb{N}$, the leaf label of `obliquePairStump j₀ j₁ θ` is the
canonical alternating binary class label $c_\ell \in R$. -/
@[simp, grind =]
lemma obliquePairStump_leafLabel (j₀ j₁ : J) (θ : R) (ℓ : ℕ) :
    (obliquePairStump j₀ j₁ θ).leafLabel ℓ = leafClassLabel ℓ :=
  rfl

end UnivariateStumpRing

section UnivariateEvalFintypeRing

variable {J R : Type*} [Fintype J] [DecidableEq J] [Ring R]

/-- Evaluating an affine hyperplane with coordinate unit weight $e_j$ and intercept $-\theta$ on
$x : J \to R$ yields $x_j - \theta$. -/
@[simp]
lemma eval_univ_neg (j : J) (θ : R) (x : J → R) :
    hyperplaneEval (univariateWeight j) (-θ) x = x j - θ := by
  rw [hyperplaneEval_apply, Fintype.sum_eq_single j]
  · simp [sub_eq_add_neg]
  · intro k hkj
    simp [hkj]

/-- Evaluating an affine hyperplane with coordinate unit weight $e_j$ and threshold intercept
$b_{\mathrm{univ}}(\theta)$ on $x : J \to R$ yields $x_j - \theta$. -/
lemma eval_univariate (j : J) (θ : R) (x : J → R) :
    hyperplaneEval (univariateWeight j) (univariateIntercept θ) x = x j - θ := by
  simp

end UnivariateEvalFintypeRing

section UnivariateOrderedRing

variable {J R : Type*} [Fintype J] [DecidableEq J] [Ring R] [LinearOrder R] [IsOrderedRing R]

/-- Over a linearly ordered ring $R$, the univariate hyperplane $h(e_j, -\theta, x)$ satisfies
$h(e_j, -\theta, x) \le 0$ if and only if $x_j \le \theta$. -/
lemma eval_univ_le_iff (j : J) (θ : R) (x : J → R) :
    hyperplaneEval (univariateWeight j) (univariateIntercept θ) x ≤ 0 ↔ x j ≤ θ := by
  rw [eval_univariate, sub_nonpos]

/-- Over a linearly ordered ring $R$, the univariate hyperplane $h(e_j, -\theta, x)$ satisfies
$0 < h(e_j, -\theta, x)$ if and only if $\theta < x_j$. -/
lemma eval_univ_pos_iff (j : J) (θ : R) (x : J → R) :
    0 < hyperplaneEval (univariateWeight j) (univariateIntercept θ) x ↔ θ < x j := by
  rw [eval_univariate, sub_pos]

/-- Single-step oblique routing with coordinate unit weight $e_j$ and intercept $-\theta$ branches
to $\mathrm{left}(t)$ when $x_j \le \theta$ and to $\mathrm{right}(t)$ otherwise. -/
@[simp]
lemma routeStep_univ_neg (j : J) (θ : R) (t : ℕ) (x : J → R) :
    routeStep (univariateWeight j) (-θ) t x = if x j ≤ θ then leftChild t else rightChild t := by
  simp only [routeStep_apply, eval_univ_neg, sub_nonpos]

/-- A univariate split at node $t$ routes $x$ to $\mathrm{left}(t)$ if and only if
$x_j \le \theta$. -/
lemma route_univ_left (j : J) (θ : R) (t : ℕ) (x : J → R) :
    routeStep (univariateWeight j) (univariateIntercept θ) t x = leftChild t ↔ x j ≤ θ := by
  rw [univIntercept_eq, routeStep_univ_neg]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (leftChild_ne_rightChild t t).symm h

/-- A univariate split at node $t$ routes $x$ to $\mathrm{right}(t)$ if and only if
$\theta < x_j$. -/
lemma route_univ_right (j : J) (θ : R) (t : ℕ) (x : J → R) :
    routeStep (univariateWeight j) (univariateIntercept θ) t x = rightChild t ↔ θ < x j := by
  rw [univIntercept_eq, routeStep_univ_neg]
  split_ifs with h
  · exact iff_of_false (leftChild_ne_rightChild t t) (not_lt.mpr h)
  · exact iff_of_true rfl (not_le.mp h)

/-- When $x_j \le \theta$, the depth-$1$ coordinate stump $S_{j,\theta}$ routes $x$ to leaf $1$. -/
lemma routedLeaf_univStump_of_le (j : J) (θ : R) {x : J → R} (hx : x j ≤ θ) :
    (univariateStump j θ).routedLeaf x = 1 := by
  rw [ObliqueDecisionTree.routedLeaf_apply, univariateStump_depth,
    ObliqueDecisionTree.routeFrom_succ, ObliqueDecisionTree.routeFrom_zero,
    univariateStump_weight, univariateStump_intercept, (route_univ_left j θ 0 x).mpr hx,
    leftChild_apply]

/-- When $\theta < x_j$, the depth-$1$ coordinate stump $S_{j,\theta}$ routes $x$ to leaf $2$. -/
lemma routedLeaf_univStump_of_lt (j : J) (θ : R) {x : J → R} (hx : θ < x j) :
    (univariateStump j θ).routedLeaf x = 2 := by
  rw [ObliqueDecisionTree.routedLeaf_apply, univariateStump_depth,
    ObliqueDecisionTree.routeFrom_succ, ObliqueDecisionTree.routeFrom_zero,
    univariateStump_weight, univariateStump_intercept, (route_univ_right j θ 0 x).mpr hx,
    rightChild_apply]

/-- When $x_j \le \theta$, the depth-$1$ coordinate stump $S_{j,\theta}$ predicts $-1 \in R$. -/
lemma predict_univStump_of_le (j : J) (θ : R) {x : J → R} (hx : x j ≤ θ) :
    (univariateStump j θ).predict x = -1 := by
  rw [ObliqueDecisionTree.predict_apply, routedLeaf_univStump_of_le j θ hx,
    univariateStump_leafLabel, leafClassLabel_one]

/-- When $\theta < x_j$, the depth-$1$ coordinate stump $S_{j,\theta}$ predicts $1 \in R$. -/
lemma predict_univStump_of_lt (j : J) (θ : R) {x : J → R} (hx : θ < x j) :
    (univariateStump j θ).predict x = 1 := by
  rw [ObliqueDecisionTree.predict_apply, routedLeaf_univStump_of_lt j θ hx,
    univariateStump_leafLabel]
  exact leafLabel_right 0

/-- Over a nontrivial linearly ordered ring $R$, for distinct features $j_0 \ne j_1$ in a finite
index type $J$, the coordinate stump $S_{j_1, 0}$ routes the coordinate unit vectors $e_{j_0}$ and
$e_{j_1}$ to distinct terminal leaves ($1 \ne 2$). -/
theorem routedLeaf_univStump_ne [Nontrivial R] {j₀ j₁ : J} (hne : j₀ ≠ j₁) :
    (univariateStump j₁ (0 : R)).routedLeaf (univariateWeight j₀) ≠
      (univariateStump j₁ (0 : R)).routedLeaf (univariateWeight j₁) := by
  have hle : (univariateWeight j₀ j₁ : R) ≤ 0 := by simp [hne.symm]
  have hlt : (0 : R) < univariateWeight j₁ j₁ := by simp
  rw [routedLeaf_univStump_of_le j₁ 0 hle, routedLeaf_univStump_of_lt j₁ 0 hlt]
  omega

/-- Over a nontrivial linearly ordered ring $R$, for distinct features $j_0 \ne j_1$ in a finite
index type $J$, the coordinate stump $S_{j_1, 0}$ assigns distinct predicted labels ($-1 \ne 1$)
to $e_{j_0}$ and $e_{j_1}$. -/
theorem predict_univStump_ne [Nontrivial R] {j₀ j₁ : J} (hne : j₀ ≠ j₁) :
    (univariateStump j₁ (0 : R)).predict (univariateWeight j₀) ≠
      (univariateStump j₁ (0 : R)).predict (univariateWeight j₁) := by
  have hle : (univariateWeight j₀ j₁ : R) ≤ 0 := by simp [hne.symm]
  have hlt : (0 : R) < univariateWeight j₁ j₁ := by simp
  rw [predict_univStump_of_le j₁ 0 hle, predict_univStump_of_lt j₁ 0 hlt]
  exact (neg_one_lt_zero.trans zero_lt_one).ne

end UnivariateOrderedRing

section StrictSeparationAndNontriviality

/-- Over any nontrivial ring $R$, for distinct features $j_0 \ne j_1$ in $J$ and threshold
$\theta \in R$, the bivariate oblique stump `obliquePairStump j₀ j₁ θ` with root weight
$e_{j_0} + e_{j_1}$ is not axis-aligned. -/
theorem not_isAxisAligned_obliquePairStump {J R : Type*} [DecidableEq J] [Ring R] [Nontrivial R]
    {j₀ j₁ : J} (hne : j₀ ≠ j₁) (θ : R) :
    ¬ (obliquePairStump j₀ j₁ θ).IsAxisAligned := by
  intro haxis
  have h0 : 0 ∈ branchNodes (obliquePairStump j₀ j₁ θ).depth := by
    rw [obliquePairStump_depth, zero_mem_branch]
    exact Nat.zero_lt_one
  obtain ⟨j, hj⟩ := haxis 0 h0
  rw [obliquePairStump_weight] at hj
  have hj₀ : (1 : R) = univariateWeight j j₀ := by
    have h := congrFun hj j₀
    simpa [Pi.add_apply, univWeight_apply, hne] using h
  have hj₁ : (1 : R) = univariateWeight j j₁ := by
    have h := congrFun hj j₁
    simpa [Pi.add_apply, univWeight_apply, hne.symm] using h
  rw [univWeight_apply] at hj₀ hj₁
  have h0j : j₀ = j := by
    by_contra h0j
    simp only [h0j, ↓reduceIte] at hj₀
    exact zero_ne_one hj₀.symm
  have h1j : j₁ = j := by
    by_contra h1j
    simp only [h1j, ↓reduceIte] at hj₁
    exact zero_ne_one hj₁.symm
  exact hne (h0j.trans h1j.symm)

/-- Over any nontrivial feature index type $J$ with decidable equality and nontrivial ring $R$,
there exist both an axis-aligned oblique decision tree and a non-axis-aligned oblique decision
tree. -/
theorem exists_isAxisAligned_and_not_isAxisAligned {J R : Type*} [DecidableEq J] [Nontrivial J]
    [Ring R] [Nontrivial R] :
    (∃ T : ObliqueDecisionTree J R, T.IsAxisAligned) ∧
      (∃ T : ObliqueDecisionTree J R, ¬ T.IsAxisAligned) := by
  obtain ⟨j₀, j₁, hne⟩ := exists_pair_ne J
  exact ⟨⟨univariateStump j₀ 0, isAxisAligned_univariateStump j₀ 0⟩,
    ⟨obliquePairStump j₀ j₁ 0, not_isAxisAligned_obliquePairStump hne 0⟩⟩

/-- Over any finite nontrivial feature index type $J$ and nontrivial linearly ordered ring $R$,
there exist an oblique decision tree $T$ and feature vectors $x_0, x_1 : J \to R$ routed to
distinct terminal leaves. -/
theorem exists_routedLeaf_ne {J R : Type*} [Fintype J] [Nontrivial J] [Ring R] [LinearOrder R]
    [IsOrderedRing R] [Nontrivial R] :
    ∃ (T : ObliqueDecisionTree J R) (x₀ x₁ : J → R), T.routedLeaf x₀ ≠ T.routedLeaf x₁ := by
  classical
  obtain ⟨j₀, j₁, hne⟩ := exists_pair_ne J
  exact ⟨univariateStump j₁ 0, univariateWeight j₀, univariateWeight j₁,
    routedLeaf_univStump_ne hne⟩

/-- Over any finite nontrivial feature index type $J$ and nontrivial linearly ordered ring $R$,
there exist an oblique decision tree $T$ and feature vectors $x_0, x_1 : J \to R$ receiving
distinct predicted labels. -/
theorem exists_predict_ne {J R : Type*} [Fintype J] [Nontrivial J] [Ring R] [LinearOrder R]
    [IsOrderedRing R] [Nontrivial R] :
    ∃ (T : ObliqueDecisionTree J R) (x₀ x₁ : J → R), T.predict x₀ ≠ T.predict x₁ := by
  classical
  obtain ⟨j₀, j₁, hne⟩ := exists_pair_ne J
  exact ⟨univariateStump j₁ 0, univariateWeight j₀, univariateWeight j₁,
    predict_univStump_ne hne⟩

/-- Over any nontrivial feature index type $J$ and nontrivial ring $R$, the carrier
`ObliqueDecisionTree J R` is nontrivial. -/
instance instNontrivialObliqueDecisionTree {J R : Type*} [Nontrivial J] [Ring R] [Nontrivial R] :
    Nontrivial (ObliqueDecisionTree J R) := by
  classical
  obtain ⟨j₀, j₁, hne⟩ := exists_pair_ne J
  refine ⟨univariateStump j₀ 0, obliquePairStump j₀ j₁ 0, fun h ↦ ?_⟩
  exact not_isAxisAligned_obliquePairStump hne (0 : R) (h ▸ isAxisAligned_univariateStump j₀ 0)

end StrictSeparationAndNontriviality

end BinaryDecisionTree
