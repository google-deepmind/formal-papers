module

public import PaperLib.Computability.DecisionTree.QueryDecisionTree

import Mathlib.Tactic.Ring

/-!
# Axis-Aligned Complete Binary Decision Trees, Subtree Indexing, and Subtree Grafting

This module develops breadth-first descendant and local index translations on complete binary trees
over $\mathbb{N}$ together with universe-polymorphic axis-aligned complete binary decision trees
over feature index type $J$, linearly ordered threshold carrier $R$, and output label type $Y$:

- Breadth-first subtree index translation (`descendantAt`, `localIndex`) and cumulative $k$-level
  subtree node sets (`subtreeNodeSet`), including child equivariance, depth additivity, monoid
  associativity, left/right inversion on $k$-step descendant slices, and pairwise disjointness of
  subtrees rooted at distinct nodes of equal depth.
- Axis-aligned complete binary decision trees (`AxisAlignedTree`), canonical embedding into
  deterministic query decision trees (`AxisAlignedTree.toQueryDecisionTree`), root-to-leaf routing
  (`AxisAlignedTree.routeFrom`, `AxisAlignedTree.routedLeaf`), leaf regions
  (`AxisAlignedTree.leafRegion`), evaluation (`AxisAlignedTree.eval`), node reachability
  (`AxisAlignedTree.reachesNode`), and level-wise reachability partitions.
- Recursive tree assembly and surgery primitives following classical classification and regression
  tree structure (Breiman, Friedman, Olshen, and Stone, *Classification and Regression Trees*,
  1984): constant trees (`AxisAlignedTree.constTree`), subtree extraction
  (`AxisAlignedTree.subtreeAt`), root-split assembly (`AxisAlignedTree.joinSubtrees`), and in-place
  subtree grafting (`AxisAlignedTree.replaceSubtree`), with level-slice characterizations, routing
  invariance above the graft depth, and exact reached/unreached evaluation theorems.

## Main declarations

- `BinaryDecisionTree.descendantAt`, `BinaryDecisionTree.localIndex`,
  `BinaryDecisionTree.subtreeNodeSet`: breadth-first descendant translation, local index recovery,
  and cumulative $k$-step subtree node sets.
- `BinaryDecisionTree.AxisAlignedTree`: bundled complete binary axis-aligned decision tree over
  feature carrier `J`, threshold carrier `R`, and output carrier `Y`.
- `BinaryDecisionTree.AxisAlignedTree.toQueryDecisionTree`,
  `BinaryDecisionTree.AxisAlignedTree.routeFrom`,
  `BinaryDecisionTree.AxisAlignedTree.routedLeaf`,
  `BinaryDecisionTree.AxisAlignedTree.leafRegion`,
  `BinaryDecisionTree.AxisAlignedTree.eval`,
  `BinaryDecisionTree.AxisAlignedTree.reachesNode`: query-tree embedding, routing, leaf regions,
  evaluation, and node reachability.
- `BinaryDecisionTree.AxisAlignedTree.constTree`,
  `BinaryDecisionTree.AxisAlignedTree.subtreeAt`,
  `BinaryDecisionTree.AxisAlignedTree.joinSubtrees`,
  `BinaryDecisionTree.AxisAlignedTree.replaceSubtree`: constant trees, subtree extraction,
  root-split assembly, and subtree grafting.

## References

* Chenxuanyin Zou, Jiayang Ren, Qiangqiang Mao, Jing Liu, Marcus Lai, et al., *A Moving-Horizon
  Approximate Branch-and-Reduce Method for Deep Classification Trees*, arXiv:2609.38194 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BinaryDecisionTree

section SubtreeIndexTranslation

/-- Breadth-first descendant translation $\delta(t, u) = t \cdot 2^{\mathrm{depth}(u)} + u$,
mapping a local breadth-first index $u \in \mathbb{N}$ in the binary subtree rooted at node
$t \in \mathbb{N}$ to its global breadth-first node index. -/
def descendantAt (t u : ℕ) : ℕ := t * 2 ^ nodeDepth u + u

/-- Definitional unfolding of `descendantAt`. -/
lemma descendantAt_def (t u : ℕ) : descendantAt t u = t * 2 ^ nodeDepth u + u := rfl

/-- At the global root $t = 0$, local and global breadth-first indices coincide:
$\delta(0, u) = u$. -/
@[simp, grind =]
lemma descendantAt_zero_left (u : ℕ) : descendantAt 0 u = u := by
  simp [descendantAt_def]

/-- The local root $u = 0$ of the subtree at $t$ maps to $t$: $\delta(t, 0) = t$. -/
@[simp, grind =]
lemma descendantAt_zero_right (t : ℕ) : descendantAt t 0 = t := by
  simp [descendantAt_def]

/-- Arithmetic form of left-child descendant translation:
$\delta(t, 2u + 1) = 2 \delta(t, u) + 1$. -/
@[simp, grind =]
lemma descendantAt_mul_two_add_one (t u : ℕ) :
    descendantAt t (2 * u + 1) = 2 * descendantAt t u + 1 := by
  rw [descendantAt_def, descendantAt_def, nodeDepth_odd, pow_succ]
  ring

/-- Arithmetic form of right-child descendant translation:
$\delta(t, 2u + 2) = 2 \delta(t, u) + 2$. -/
@[simp, grind =]
lemma descendantAt_mul_two_add_two (t u : ℕ) :
    descendantAt t (2 * u + 2) = 2 * descendantAt t u + 2 := by
  rw [descendantAt_def, descendantAt_def, nodeDepth_even, pow_succ]
  ring

/-- Descendant translation intertwines with `leftChild`:
$\delta(t, \mathrm{left}(u)) = \mathrm{left}(\delta(t, u))$. -/
@[grind =]
lemma descendantAt_leftChild (t u : ℕ) :
    descendantAt t (leftChild u) = leftChild (descendantAt t u) :=
  descendantAt_mul_two_add_one t u

/-- Descendant translation intertwines with `rightChild`:
$\delta(t, \mathrm{right}(u)) = \mathrm{right}(\delta(t, u))$. -/
@[grind =]
lemma descendantAt_rightChild (t u : ℕ) :
    descendantAt t (rightChild u) = rightChild (descendantAt t u) :=
  descendantAt_mul_two_add_two t u

/-- Descendant translation intertwines with single-step Boolean routing `routeStepBool`. -/
@[simp, grind =]
lemma descendantAt_routeStepBool (g : Bool) (t u : ℕ) :
    descendantAt t (routeStepBool g u) = routeStepBool g (descendantAt t u) := by
  cases g <;> simp

/-- If $u \in \mathcal{B}(k)$, then $\delta(t, u) \in \mathcal{L}^{(k)}(t)$. -/
lemma descendantAt_mem_subtreeLeaves {k u : ℕ} (t : ℕ) (hu : u ∈ levelBranchNodes k) :
    descendantAt t u ∈ subtreeLeaves k t := by
  rw [descendantAt_def, nodeDepth_eq_level hu, subtree_eq_Ico, Finset.mem_Ico]
  rw [mem_levelNodes] at hu
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h1 : (t + 1) * 2 ^ k = t * 2 ^ k + 2 ^ k := by ring
  have h2 : (t + 2) * 2 ^ k = t * 2 ^ k + 2 ^ (k + 1) := by
    rw [pow_succ]
    ring
  omega

/-- Every translated node $\delta(t, u)$ belongs to $\mathcal{L}^{(\mathrm{depth}(u))}(t)$. -/
lemma descendantAt_mem_subtreeLeaves_nodeDepth (t u : ℕ) :
    descendantAt t u ∈ subtreeLeaves (nodeDepth u) t :=
  descendantAt_mem_subtreeLeaves t (mem_level_depth u)

/-- Every $k$-step descendant $v \in \mathcal{L}^{(k)}(t)$ has logarithmic node depth
$\mathrm{depth}(v) = \mathrm{depth}(t) + k$. -/
lemma nodeDepth_of_mem_subtreeLeaves {k t v : ℕ} (hv : v ∈ subtreeLeaves k t) :
    nodeDepth v = nodeDepth t + k :=
  mem_leafNodes_iff_nodeDepth.mp (subtree_subset (mem_level_depth t) rfl hv)

/-- Logarithmic node depth is additive under `descendantAt`:
$\mathrm{depth}(\delta(t, u)) = \mathrm{depth}(t) + \mathrm{depth}(u)$. -/
@[simp, grind =]
lemma nodeDepth_descendantAt (t u : ℕ) :
    nodeDepth (descendantAt t u) = nodeDepth t + nodeDepth u :=
  nodeDepth_of_mem_subtreeLeaves (descendantAt_mem_subtreeLeaves_nodeDepth t u)

/-- Breadth-first descendant translation is associative:
$\delta(t, \delta(u, w)) = \delta(\delta(t, u), w)$. -/
lemma descendantAt_assoc (t u w : ℕ) :
    descendantAt t (descendantAt u w) = descendantAt (descendantAt t u) w := by
  rw [descendantAt_def t (descendantAt u w), nodeDepth_descendantAt, pow_add,
    descendantAt_def (descendantAt t u) w, descendantAt_def u w, descendantAt_def t u]
  ring

/-- Local breadth-first index
$\lambda(t, v) = v - t \cdot 2^{\mathrm{depth}(v) - \mathrm{depth}(t)}$ of a global node
$v \in \mathbb{N}$ relative to the binary subtree rooted at $t \in \mathbb{N}$. -/
def localIndex (t v : ℕ) : ℕ := v - t * 2 ^ (nodeDepth v - nodeDepth t)

/-- Definitional unfolding of `localIndex`. -/
lemma localIndex_def (t v : ℕ) :
    localIndex t v = v - t * 2 ^ (nodeDepth v - nodeDepth t) := rfl

/-- Relative to the global root $t = 0$, the local index of $v$ is $v$ itself. -/
@[simp, grind =]
lemma localIndex_zero_left (v : ℕ) : localIndex 0 v = v := by
  simp [localIndex_def]

/-- Left-inverse identity: `localIndex t` recovers `u` from `descendantAt t u` for all
$t, u \in \mathbb{N}$. -/
@[simp, grind =]
lemma localIndex_descendantAt (t u : ℕ) : localIndex t (descendantAt t u) = u := by
  rw [localIndex_def, nodeDepth_descendantAt, Nat.add_sub_cancel_left, descendantAt_def,
    Nat.add_sub_cancel_left]

/-- For every anchor node $t \in \mathbb{N}$, `descendantAt t` is injective on $\mathbb{N}$. -/
lemma descendantAt_injective (t : ℕ) : Function.Injective (descendantAt t) :=
  Function.LeftInverse.injective (localIndex_descendantAt t)

/-- If $v \in \mathcal{L}^{(k)}(t)$, then its local index $\lambda(t, v)$ belongs to
$\mathcal{B}(k)$. -/
lemma localIndex_mem_levelBranchNodes {k t v : ℕ} (hv : v ∈ subtreeLeaves k t) :
    localIndex t v ∈ levelBranchNodes k := by
  have hdepth : nodeDepth v = nodeDepth t + k := nodeDepth_of_mem_subtreeLeaves hv
  rw [localIndex_def, hdepth, Nat.add_sub_cancel_left, mem_levelNodes]
  rw [subtree_eq_Ico, Finset.mem_Ico] at hv
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h1 : (t + 1) * 2 ^ k = t * 2 ^ k + 2 ^ k := by ring
  have h2 : (t + 2) * 2 ^ k = t * 2 ^ k + 2 ^ (k + 1) := by
    rw [pow_succ]
    ring
  omega

/-- Right-inverse identity on $k$-step descendants: if $v \in \mathcal{L}^{(k)}(t)$, then
$\delta(t, \lambda(t, v)) = v$. -/
lemma descendantAt_localIndex {k t v : ℕ} (hv : v ∈ subtreeLeaves k t) :
    descendantAt t (localIndex t v) = v := by
  have hmem : localIndex t v ∈ levelBranchNodes k := localIndex_mem_levelBranchNodes hv
  have hdepth : nodeDepth v = nodeDepth t + k := nodeDepth_of_mem_subtreeLeaves hv
  rw [descendantAt_def, nodeDepth_eq_level hmem, localIndex_def, hdepth, Nat.add_sub_cancel_left]
  rw [subtree_eq_Ico, Finset.mem_Ico] at hv
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h1 : (t + 1) * 2 ^ k = t * 2 ^ k + 2 ^ k := by ring
  omega

/-- Cumulative $k$-level subtree node set
$\mathcal{T}^{(k)}(t) = \bigcup_{j=0}^{k} \mathcal{L}^{(j)}(t)$ consisting of all descendants of
node $t$ at relative depth at most $k$. -/
def subtreeNodeSet (k t : ℕ) : Finset ℕ :=
  (Finset.Iic k).biUnion (fun j ↦ subtreeLeaves j t)

/-- Definitional unfolding of `subtreeNodeSet`. -/
lemma subtreeNodeSet_def (k t : ℕ) :
    subtreeNodeSet k t = (Finset.Iic k).biUnion (fun j ↦ subtreeLeaves j t) := rfl

/-- Membership characterization of `subtreeNodeSet`: $v \in \mathcal{T}^{(k)}(t)$ if and only if
$v \in \mathcal{L}^{(j)}(t)$ for some $j \le k$. -/
@[simp, grind =]
lemma mem_subtreeNodeSet_iff {k t v : ℕ} :
    v ∈ subtreeNodeSet k t ↔ ∃ j ≤ k, v ∈ subtreeLeaves j t := by
  simp [subtreeNodeSet_def]

/-- Depth bounds for members of $\mathcal{T}^{(k)}(t)$: every $v \in \mathcal{T}^{(k)}(t)$
satisfies $\mathrm{depth}(t) \le \mathrm{depth}(v) \le \mathrm{depth}(t) + k$. -/
lemma nodeDepth_le_of_mem_subtreeNodeSet {k t v : ℕ} (hv : v ∈ subtreeNodeSet k t) :
    nodeDepth t ≤ nodeDepth v ∧ nodeDepth v ≤ nodeDepth t + k := by
  rcases mem_subtreeNodeSet_iff.mp hv with ⟨j, hjk, hvj⟩
  have hd : nodeDepth v = nodeDepth t + j := nodeDepth_of_mem_subtreeLeaves hvj
  omega

/-- If $u \in \mathcal{T}_k$, then $\delta(t, u) \in \mathcal{T}^{(k)}(t)$. -/
lemma descendantAt_mem_subtreeNodeSet {k t u : ℕ} (hu : u ∈ allTreeNodes k) :
    descendantAt t u ∈ subtreeNodeSet k t :=
  mem_subtreeNodeSet_iff.mpr ⟨nodeDepth u, mem_allTreeNodes_iff_nodeDepth.mp hu,
    descendantAt_mem_subtreeLeaves_nodeDepth t u⟩

/-- Distinct anchor nodes $t_1 \ne t_2$ at equal depth $\mathrm{depth}(t_1) = \mathrm{depth}(t_2)$
have disjoint cumulative $k$-level subtree node sets $\mathcal{T}^{(k)}(t_1)$ and
$\mathcal{T}^{(k)}(t_2)$. -/
lemma disjoint_subtreeNodeSet {k t₁ t₂ : ℕ} (hne : t₁ ≠ t₂)
    (hdepth : nodeDepth t₁ = nodeDepth t₂) :
    Disjoint (subtreeNodeSet k t₁) (subtreeNodeSet k t₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rcases mem_subtreeNodeSet_iff.mp hv₁ with ⟨j₁, _, hj₁⟩
  rcases mem_subtreeNodeSet_iff.mp hv₂ with ⟨j₂, _, hj₂⟩
  have hd₁ : nodeDepth v = nodeDepth t₁ + j₁ := nodeDepth_of_mem_subtreeLeaves hj₁
  have hd₂ : nodeDepth v = nodeDepth t₂ + j₂ := nodeDepth_of_mem_subtreeLeaves hj₂
  have hj : j₁ = j₂ := by omega
  subst hj
  exact Finset.disjoint_left.mp (disjoint_subtreeLeaves j₁ hne) hj₁ hj₂

end SubtreeIndexTranslation

/-- An axis-aligned complete binary decision tree over feature index carrier $J$, threshold carrier
$R$, and leaf output carrier $Y$, specified by its depth $D \in \mathbb{N}$, node split features
$f_t \in J$, node split thresholds $\theta_t \in R$, and leaf output labels $y_\ell \in Y$ indexed
by breadth-first node indices in $\mathbb{N}$. -/
@[ext]
structure AxisAlignedTree (J R Y : Type*) where
  /-- The tree depth $\mathrm{depth}(T) \in \mathbb{N}$. -/
  depth : ℕ
  /-- The coordinate split feature $f_t \in J$ tested at breadth-first node index
  $t \in \mathbb{N}$. -/
  splitFeature : ℕ → J
  /-- The split threshold $\theta_t \in R$ tested at breadth-first node index $t \in \mathbb{N}$. -/
  splitThreshold : ℕ → R
  /-- The output label $y_\ell \in Y$ assigned to breadth-first leaf index $\ell \in \mathbb{N}$. -/
  leafLabel : ℕ → Y

namespace AxisAlignedTree

section Structure

variable {J R Y : Type*}

/-- Constructor projection for `AxisAlignedTree.depth`. -/
@[simp]
lemma mk_depth (D : ℕ) (f : ℕ → J) (θ : ℕ → R) (y : ℕ → Y) :
    (AxisAlignedTree.mk D f θ y).depth = D := rfl

/-- Constructor projection for `AxisAlignedTree.splitFeature`. -/
@[simp]
lemma mk_splitFeature (D : ℕ) (f : ℕ → J) (θ : ℕ → R) (y : ℕ → Y) :
    (AxisAlignedTree.mk D f θ y).splitFeature = f := rfl

/-- Constructor projection for `AxisAlignedTree.splitThreshold`. -/
@[simp]
lemma mk_splitThreshold (D : ℕ) (f : ℕ → J) (θ : ℕ → R) (y : ℕ → Y) :
    (AxisAlignedTree.mk D f θ y).splitThreshold = θ := rfl

/-- Constructor projection for `AxisAlignedTree.leafLabel`. -/
@[simp]
lemma mk_leafLabel (D : ℕ) (f : ℕ → J) (θ : ℕ → R) (y : ℕ → Y) :
    (AxisAlignedTree.mk D f θ y).leafLabel = y := rfl

end Structure

section RoutingAndEvaluation

variable {J R Y : Type*} [LinearOrder R]

/-- Canonical embedding of an axis-aligned binary decision tree $T$ into a deterministic complete
binary query decision tree from $J \to R$ to $Y$, branching left at node $t$ when
$x(f_t) \le \theta_t$ and right when $\theta_t < x(f_t)$. -/
def toQueryDecisionTree (T : AxisAlignedTree J R Y) : QueryDecisionTree (J → R) Y where
  depth := T.depth
  branchLeft := fun t x ↦ decide (x (T.splitFeature t) ≤ T.splitThreshold t)
  leafLabel := T.leafLabel

/-- Definitional unfolding of `AxisAlignedTree.toQueryDecisionTree`. -/
lemma toQueryDecisionTree_def (T : AxisAlignedTree J R Y) :
    T.toQueryDecisionTree =
      QueryDecisionTree.mk T.depth
        (fun t x ↦ decide (x (T.splitFeature t) ≤ T.splitThreshold t)) T.leafLabel := rfl

/-- Depth projection of `AxisAlignedTree.toQueryDecisionTree`. -/
@[simp, grind =]
lemma toQueryDecisionTree_depth (T : AxisAlignedTree J R Y) :
    T.toQueryDecisionTree.depth = T.depth := rfl

/-- Branching predicate projection of `AxisAlignedTree.toQueryDecisionTree`. -/
@[simp, grind =]
lemma toQueryDecisionTree_branchLeft (T : AxisAlignedTree J R Y) (t : ℕ) (x : J → R) :
    T.toQueryDecisionTree.branchLeft t x =
      decide (x (T.splitFeature t) ≤ T.splitThreshold t) := rfl

/-- Leaf-label projection of `AxisAlignedTree.toQueryDecisionTree`. -/
@[simp, grind =]
lemma toQueryDecisionTree_leafLabel (T : AxisAlignedTree J R Y) (ℓ : ℕ) :
    T.toQueryDecisionTree.leafLabel ℓ = T.leafLabel ℓ := rfl

/-- Recursive $k$-step routing map $\rho_T^{(k)}(t, x)$ of an axis-aligned tree $T$ starting from
node $t \in \mathbb{N}$ on feature vector $x : J \to R$. -/
def routeFrom (T : AxisAlignedTree J R Y) (k t : ℕ) (x : J → R) : ℕ :=
  T.toQueryDecisionTree.routeFrom k t x

/-- Definitional unfolding of `AxisAlignedTree.routeFrom`. -/
lemma routeFrom_def (T : AxisAlignedTree J R Y) (k t : ℕ) (x : J → R) :
    T.routeFrom k t x = T.toQueryDecisionTree.routeFrom k t x := rfl

/-- Zero routing steps leave the starting node $t$ unchanged. -/
@[simp, grind =]
lemma routeFrom_zero (T : AxisAlignedTree J R Y) (t : ℕ) (x : J → R) :
    T.routeFrom 0 t x = t := rfl

/-- One routing step tests $x(f_t) \le \theta_t$, stepping to `leftChild t` when true and
`rightChild t` otherwise, followed by $k$ remaining routing steps. -/
@[simp, grind =]
lemma routeFrom_succ (T : AxisAlignedTree J R Y) (k t : ℕ) (x : J → R) :
    T.routeFrom (k + 1) t x =
      T.routeFrom k
        (if x (T.splitFeature t) ≤ T.splitThreshold t then leftChild t else rightChild t) x := by
  simp only [routeFrom_def, QueryDecisionTree.routeFrom_succ, toQueryDecisionTree_branchLeft]
  by_cases h : x (T.splitFeature t) ≤ T.splitThreshold t <;> simp [h]

/-- Step-addition composition identity for axis-aligned routing:
$\rho_T^{(k_1 + k_2)}(t, x) = \rho_T^{(k_2)}(\rho_T^{(k_1)}(t, x), x)$. -/
lemma routeFrom_add (T : AxisAlignedTree J R Y) (k₁ k₂ t : ℕ) (x : J → R) :
    T.routeFrom (k₁ + k₂) t x = T.routeFrom k₂ (T.routeFrom k₁ t x) x :=
  T.toQueryDecisionTree.routeFrom_add k₁ k₂ t x

/-- After $k$ routing steps from node $t$, $\rho_T^{(k)}(t, x) \in \mathcal{L}^{(k)}(t)$. -/
lemma routeFrom_mem_subtreeLeaves (T : AxisAlignedTree J R Y) (k t : ℕ) (x : J → R) :
    T.routeFrom k t x ∈ subtreeLeaves k t :=
  T.toQueryDecisionTree.routeFrom_mem_subtreeLeaves k t x

/-- Routing $k$ steps from node $t$ increments logarithmic node depth by $k$. -/
@[simp, grind =]
lemma nodeDepth_routeFrom (T : AxisAlignedTree J R Y) (k t : ℕ) (x : J → R) :
    nodeDepth (T.routeFrom k t x) = nodeDepth t + k :=
  T.toQueryDecisionTree.nodeDepth_routeFrom k t x

/-- If $t \in \mathcal{B}(d)$, then $\rho_T^{(k)}(t, x) \in \mathcal{B}(d + k)$. -/
lemma routeFrom_mem_levelBranchNodes (T : AxisAlignedTree J R Y) {d t : ℕ} (k : ℕ)
    (ht : t ∈ levelBranchNodes d) (x : J → R) :
    T.routeFrom k t x ∈ levelBranchNodes (d + k) :=
  T.toQueryDecisionTree.routeFrom_mem_levelBranchNodes k ht x

/-- Routing $\ell$ steps from the root $0$ always lands in $\mathcal{B}(\ell)$. -/
lemma routeFrom_zero_mem_levelBranchNodes (T : AxisAlignedTree J R Y) (ℓ : ℕ) (x : J → R) :
    T.routeFrom ℓ 0 x ∈ levelBranchNodes ℓ := by
  have h0 : (0 : ℕ) ∈ levelBranchNodes 0 := by simp [levelNodes_zero]
  simpa using T.routeFrom_mem_levelBranchNodes ℓ h0 x

/-- Terminal routed leaf $\ell_T(x) = \rho_T^{(\mathrm{depth}(T))}(0, x)$ reached from the root $0$
on input $x : J \to R$. -/
def routedLeaf (T : AxisAlignedTree J R Y) (x : J → R) : ℕ :=
  T.toQueryDecisionTree.routedLeaf x

/-- Definitional unfolding of `AxisAlignedTree.routedLeaf`. -/
lemma routedLeaf_def (T : AxisAlignedTree J R Y) (x : J → R) :
    T.routedLeaf x = T.toQueryDecisionTree.routedLeaf x := rfl

/-- Characterization of `routedLeaf` as `T.depth` routing steps from root $0$. -/
lemma routedLeaf_eq_routeFrom (T : AxisAlignedTree J R Y) (x : J → R) :
    T.routedLeaf x = T.routeFrom T.depth 0 x := rfl

/-- For every input $x : J \to R$, the terminal routed leaf lies in
$\mathcal{L}_{\mathrm{depth}(T)}$. -/
lemma routedLeaf_mem_leafNodes (T : AxisAlignedTree J R Y) (x : J → R) :
    T.routedLeaf x ∈ leafNodes T.depth :=
  T.toQueryDecisionTree.routedLeaf_mem_leafNodes x

/-- Logarithmic depth of the terminal routed leaf equals `T.depth`. -/
@[simp, grind =]
lemma nodeDepth_routedLeaf (T : AxisAlignedTree J R Y) (x : J → R) :
    nodeDepth (T.routedLeaf x) = T.depth :=
  T.toQueryDecisionTree.nodeDepth_routedLeaf x

/-- Axis-aligned leaf region $R_T(\ell) = \{x : J \to R \mid \ell_T(x) = \ell\}$. -/
def leafRegion (T : AxisAlignedTree J R Y) (ℓ : ℕ) : Set (J → R) :=
  T.toQueryDecisionTree.leafRegion ℓ

/-- Definitional unfolding of `AxisAlignedTree.leafRegion`. -/
lemma leafRegion_def (T : AxisAlignedTree J R Y) (ℓ : ℕ) :
    T.leafRegion ℓ = T.toQueryDecisionTree.leafRegion ℓ := rfl

/-- Membership characterization of `AxisAlignedTree.leafRegion`. -/
@[simp, grind =]
lemma mem_leafRegion {T : AxisAlignedTree J R Y} {ℓ : ℕ} {x : J → R} :
    x ∈ T.leafRegion ℓ ↔ T.routedLeaf x = ℓ := Iff.rfl

/-- Distinct leaf indices have disjoint leaf regions. -/
lemma disjoint_leafRegion (T : AxisAlignedTree J R Y) {ℓ₁ ℓ₂ : ℕ} (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (T.leafRegion ℓ₁) (T.leafRegion ℓ₂) :=
  T.toQueryDecisionTree.disjoint_leafRegion hne

/-- Outside $\mathcal{L}_{\mathrm{depth}(T)}$, every leaf region is empty. -/
lemma leafRegion_eq_empty_of_notMem {T : AxisAlignedTree J R Y} {ℓ : ℕ}
    (hℓ : ℓ ∉ leafNodes T.depth) : T.leafRegion ℓ = ∅ :=
  T.toQueryDecisionTree.leafRegion_eq_empty_of_notMem hℓ

/-- The leaf regions over $\ell \in \mathcal{L}_{\mathrm{depth}(T)}$ cover the entire feature space
$J \to R$. -/
lemma iUnion_leafRegion (T : AxisAlignedTree J R Y) :
    (⋃ ℓ ∈ leafNodes T.depth, T.leafRegion ℓ) = Set.univ :=
  T.toQueryDecisionTree.iUnion_leafRegion

/-- Evaluation map $E_T(x) = y_{\ell_T(x)}$ of an axis-aligned decision tree $T$ on input
$x : J \to R$. -/
def eval (T : AxisAlignedTree J R Y) (x : J → R) : Y :=
  T.toQueryDecisionTree.eval x

/-- Definitional unfolding of `AxisAlignedTree.eval`. -/
lemma eval_def (T : AxisAlignedTree J R Y) (x : J → R) :
    T.eval x = T.toQueryDecisionTree.eval x := rfl

/-- Evaluation equals the leaf label at the terminal routed leaf. -/
lemma eval_eq_leafLabel_routedLeaf (T : AxisAlignedTree J R Y) (x : J → R) :
    T.eval x = T.leafLabel (T.routedLeaf x) := rfl

/-- Node-locality congruence for $k$-step routing when split decisions agree at $x$ across
$\mathcal{B}_D$. -/
lemma routeFrom_congr {T₁ T₂ : AxisAlignedTree J R Y} {D k t : ℕ} {x : J → R}
    (hle : nodeDepth t + k ≤ D)
    (hq : ∀ u ∈ branchNodes D,
      (x (T₁.splitFeature u) ≤ T₁.splitThreshold u) ↔
        (x (T₂.splitFeature u) ≤ T₂.splitThreshold u)) :
    T₁.routeFrom k t x = T₂.routeFrom k t x := by
  refine QueryDecisionTree.routeFrom_congr hle (fun u hu ↦ ?_)
  simp only [toQueryDecisionTree_branchLeft, decide_eq_decide]
  exact hq u hu

/-- Node-locality congruence for terminal routed leaves when split features and thresholds agree on
$\mathcal{B}_{\mathrm{depth}(T_1)}$. -/
lemma routedLeaf_congr {T₁ T₂ : AxisAlignedTree J R Y} {x : J → R} (hD : T₁.depth = T₂.depth)
    (hf : ∀ t ∈ branchNodes T₁.depth, T₁.splitFeature t = T₂.splitFeature t)
    (hθ : ∀ t ∈ branchNodes T₁.depth, T₁.splitThreshold t = T₂.splitThreshold t) :
    T₁.routedLeaf x = T₂.routedLeaf x := by
  refine QueryDecisionTree.routedLeaf_congr hD (fun t ht ↦ ?_)
  simp only [toQueryDecisionTree_depth] at ht
  simp only [toQueryDecisionTree_branchLeft, hf t ht, hθ t ht]

/-- Node-locality congruence for axis-aligned tree evaluation when depth, split features and
thresholds on $\mathcal{B}_{\mathrm{depth}(T_1)}$, and leaf labels on
$\mathcal{L}_{\mathrm{depth}(T_1)}$ agree. -/
lemma eval_congr {T₁ T₂ : AxisAlignedTree J R Y} {x : J → R} (hD : T₁.depth = T₂.depth)
    (hf : ∀ t ∈ branchNodes T₁.depth, T₁.splitFeature t = T₂.splitFeature t)
    (hθ : ∀ t ∈ branchNodes T₁.depth, T₁.splitThreshold t = T₂.splitThreshold t)
    (hy : ∀ ℓ ∈ leafNodes T₁.depth, T₁.leafLabel ℓ = T₂.leafLabel ℓ) :
    T₁.eval x = T₂.eval x := by
  have hleaf : T₁.routedLeaf x = T₂.routedLeaf x := routedLeaf_congr hD hf hθ
  rw [eval_eq_leafLabel_routedLeaf, eval_eq_leafLabel_routedLeaf, ← hleaf]
  exact hy (T₁.routedLeaf x) (T₁.routedLeaf_mem_leafNodes x)

/-- Pointwise decision-congruence for axis-aligned tree evaluation at a fixed input $x$. -/
lemma eval_congr_decision {T₁ T₂ : AxisAlignedTree J R Y} {x : J → R} (hD : T₁.depth = T₂.depth)
    (hq : ∀ t ∈ branchNodes T₁.depth,
      (x (T₁.splitFeature t) ≤ T₁.splitThreshold t) ↔
        (x (T₂.splitFeature t) ≤ T₂.splitThreshold t))
    (hy : ∀ ℓ ∈ leafNodes T₁.depth, T₁.leafLabel ℓ = T₂.leafLabel ℓ) :
    T₁.eval x = T₂.eval x := by
  refine QueryDecisionTree.eval_congr hD (fun t ht ↦ ?_) hy
  simp only [toQueryDecisionTree_depth] at ht
  simp only [toQueryDecisionTree_branchLeft, decide_eq_decide]
  exact hq t ht

/-- Predicate asserting that root-to-leaf routing in $T$ on input $x : J \to R$ visits breadth-first
node $t \in \mathbb{N}$ at step $\mathrm{depth}(t)$. -/
def reachesNode (T : AxisAlignedTree J R Y) (t : ℕ) (x : J → R) : Prop :=
  T.routeFrom (nodeDepth t) 0 x = t

/-- Definitional unfolding of `AxisAlignedTree.reachesNode`. -/
lemma reachesNode_def (T : AxisAlignedTree J R Y) (t : ℕ) (x : J → R) :
    T.reachesNode t x ↔ T.routeFrom (nodeDepth t) 0 x = t := Iff.rfl

/-- Characterization of `AxisAlignedTree.reachesNode` via `nodeDepth t` routing steps from root
$0$. -/
@[simp, grind =]
lemma reachesNode_iff {T : AxisAlignedTree J R Y} {t : ℕ} {x : J → R} :
    T.reachesNode t x ↔ T.routeFrom (nodeDepth t) 0 x = t := Iff.rfl

/-- Decidability of `AxisAlignedTree.reachesNode`. -/
instance instDecidableReachesNode (T : AxisAlignedTree J R Y) (t : ℕ) (x : J → R) :
    Decidable (T.reachesNode t x) :=
  inferInstanceAs (Decidable (T.routeFrom (nodeDepth t) 0 x = t))

/-- Every input $x : J \to R$ reaches the root node $0$. -/
lemma reachesNode_zero (T : AxisAlignedTree J R Y) (x : J → R) : T.reachesNode 0 x := by
  rw [reachesNode_iff, nodeDepth_zero, routeFrom_zero]

/-- For a node $t \in \mathcal{B}(\ell)$ at level $\ell$, $T$ reaches $t$ on $x$ if and only if
$\rho_T^{(\ell)}(0, x) = t$. -/
lemma reachesNode_iff_of_mem_levelBranchNodes {T : AxisAlignedTree J R Y} {ℓ t : ℕ}
    (ht : t ∈ levelBranchNodes ℓ) (x : J → R) :
    T.reachesNode t x ↔ T.routeFrom ℓ 0 x = t := by
  rw [reachesNode_iff, nodeDepth_eq_level ht]

/-- An input $x$ reaches `leftChild t` if and only if $x$ reaches $t$ and
$x(f_t) \le \theta_t$. -/
lemma reachesNode_leftChild_iff {T : AxisAlignedTree J R Y} {t : ℕ} {x : J → R} :
    T.reachesNode (leftChild t) x ↔
      T.reachesNode t x ∧ x (T.splitFeature t) ≤ T.splitThreshold t := by
  rw [reachesNode_iff, depth_leftChild, routeFrom_add, routeFrom_succ, routeFrom_zero,
    reachesNode_iff]
  set s := T.routeFrom (nodeDepth t) 0 x
  by_cases h : x (T.splitFeature s) ≤ T.splitThreshold s
  · simp only [h, ↓reduceIte]
    exact ⟨fun heq ↦ ⟨leftChild_injective heq, leftChild_injective heq ▸ h⟩,
      fun ⟨hs, _⟩ ↦ congrArg leftChild hs⟩
  · simp only [h, ↓reduceIte]
    exact ⟨fun heq ↦ absurd heq.symm (leftChild_ne_rightChild t s),
      fun ⟨hs, hle⟩ ↦ absurd (hs ▸ hle) h⟩

/-- An input $x$ reaches `rightChild t` if and only if $x$ reaches $t$ and
$\theta_t < x(f_t)$. -/
lemma reachesNode_rightChild_iff {T : AxisAlignedTree J R Y} {t : ℕ} {x : J → R} :
    T.reachesNode (rightChild t) x ↔
      T.reachesNode t x ∧ T.splitThreshold t < x (T.splitFeature t) := by
  rw [reachesNode_iff, depth_rightChild, routeFrom_add, routeFrom_succ, routeFrom_zero,
    reachesNode_iff, ← not_le]
  set s := T.routeFrom (nodeDepth t) 0 x
  by_cases h : x (T.splitFeature s) ≤ T.splitThreshold s
  · simp only [h, ↓reduceIte]
    exact ⟨fun heq ↦ absurd heq (leftChild_ne_rightChild s t),
      fun ⟨hs, hnle⟩ ↦ absurd (hs ▸ h) hnle⟩
  · simp only [h, ↓reduceIte]
    exact ⟨fun heq ↦ ⟨rightChild_injective heq, rightChild_injective heq ▸ h⟩,
      fun ⟨hs, _⟩ ↦ congrArg rightChild hs⟩

/-- At every depth level $\ell \in \mathbb{N}$ and input $x : J \to R$, there exists a node
$t \in \mathcal{B}(\ell)$ reached by $x$. -/
lemma exists_mem_levelBranchNodes_reachesNode (T : AxisAlignedTree J R Y) (ℓ : ℕ) (x : J → R) :
    ∃ t ∈ levelBranchNodes ℓ, T.reachesNode t x :=
  ⟨T.routeFrom ℓ 0 x, T.routeFrom_zero_mem_levelBranchNodes ℓ x,
    (reachesNode_iff_of_mem_levelBranchNodes (T.routeFrom_zero_mem_levelBranchNodes ℓ x) x).mpr rfl⟩

/-- At any common logarithmic depth, an input $x$ can reach at most one node. -/
lemma reachesNode_eq_of_nodeDepth_eq {T : AxisAlignedTree J R Y} {t₁ t₂ : ℕ} {x : J → R}
    (h₁ : T.reachesNode t₁ x) (h₂ : T.reachesNode t₂ x) (hd : nodeDepth t₁ = nodeDepth t₂) :
    t₁ = t₂ := by
  rw [reachesNode_iff] at h₁ h₂
  exact h₁.symm.trans (hd ▸ h₂)

/-- Distinct nodes $t_1 \ne t_2$ in the same level $\mathcal{B}(\ell)$ have disjoint reachability
regions. -/
lemma disjoint_setOf_reachesNode {T : AxisAlignedTree J R Y} {ℓ t₁ t₂ : ℕ}
    (ht₁ : t₁ ∈ levelBranchNodes ℓ) (ht₂ : t₂ ∈ levelBranchNodes ℓ) (hne : t₁ ≠ t₂) :
    Disjoint {x | T.reachesNode t₁ x} {x | T.reachesNode t₂ x} := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  exact hne (reachesNode_eq_of_nodeDepth_eq hx₁ hx₂
    ((nodeDepth_eq_level ht₁).trans (nodeDepth_eq_level ht₂).symm))

/-- Across any level $\ell \in \mathbb{N}$, the reachability sets over $t \in \mathcal{B}(\ell)$
cover the entire feature space $J \to R$. -/
lemma biUnion_setOf_reachesNode (T : AxisAlignedTree J R Y) (ℓ : ℕ) :
    (⋃ t ∈ levelBranchNodes ℓ, {x | T.reachesNode t x}) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  obtain ⟨t, ht, hreach⟩ := T.exists_mem_levelBranchNodes_reachesNode ℓ x
  exact ⟨t, ht, hreach⟩

end RoutingAndEvaluation

section Constructions

variable {J R Y : Type*}

/-- Constant axis-aligned decision tree of depth $D$ with default split feature $j_0 \in J$,
default split threshold $\theta_0 \in R$, and uniform leaf label $c \in Y$. -/
def constTree (D : ℕ) (j₀ : J) (θ₀ : R) (c : Y) : AxisAlignedTree J R Y where
  depth := D
  splitFeature _ := j₀
  splitThreshold _ := θ₀
  leafLabel _ := c

/-- Definitional unfolding of `AxisAlignedTree.constTree`. -/
lemma constTree_def (D : ℕ) (j₀ : J) (θ₀ : R) (c : Y) :
    constTree D j₀ θ₀ c = AxisAlignedTree.mk D (fun _ ↦ j₀) (fun _ ↦ θ₀) (fun _ ↦ c) := rfl

/-- Depth of `constTree`. -/
@[simp, grind =]
lemma constTree_depth (D : ℕ) (j₀ : J) (θ₀ : R) (c : Y) :
    (constTree D j₀ θ₀ c).depth = D := rfl

/-- Split feature of `constTree`. -/
@[simp, grind =]
lemma constTree_splitFeature (D : ℕ) (j₀ : J) (θ₀ : R) (c : Y) (t : ℕ) :
    (constTree D j₀ θ₀ c).splitFeature t = j₀ := rfl

/-- Split threshold of `constTree`. -/
@[simp, grind =]
lemma constTree_splitThreshold (D : ℕ) (j₀ : J) (θ₀ : R) (c : Y) (t : ℕ) :
    (constTree D j₀ θ₀ c).splitThreshold t = θ₀ := rfl

/-- Leaf label of `constTree`. -/
@[simp, grind =]
lemma constTree_leafLabel (D : ℕ) (j₀ : J) (θ₀ : R) (c : Y) (ℓ : ℕ) :
    (constTree D j₀ θ₀ c).leafLabel ℓ = c := rfl

/-- Subtree extraction $T|_t$ rooted at breadth-first node $t \in \mathbb{N}$, reindexing
descendants via `descendantAt t` and assigning truncated depth
$\mathrm{depth}(T) - \mathrm{depth}(t)$. -/
def subtreeAt (T : AxisAlignedTree J R Y) (t : ℕ) : AxisAlignedTree J R Y where
  depth := T.depth - nodeDepth t
  splitFeature u := T.splitFeature (descendantAt t u)
  splitThreshold u := T.splitThreshold (descendantAt t u)
  leafLabel ℓ := T.leafLabel (descendantAt t ℓ)

/-- Definitional unfolding of `AxisAlignedTree.subtreeAt`. -/
lemma subtreeAt_def (T : AxisAlignedTree J R Y) (t : ℕ) :
    T.subtreeAt t = AxisAlignedTree.mk (T.depth - nodeDepth t)
      (fun u ↦ T.splitFeature (descendantAt t u))
      (fun u ↦ T.splitThreshold (descendantAt t u))
      (fun ℓ ↦ T.leafLabel (descendantAt t ℓ)) := rfl

/-- Depth of `T.subtreeAt t`. -/
@[simp, grind =]
lemma subtreeAt_depth (T : AxisAlignedTree J R Y) (t : ℕ) :
    (T.subtreeAt t).depth = T.depth - nodeDepth t := rfl

/-- Split feature of `T.subtreeAt t` at local index $u$. -/
@[simp, grind =]
lemma subtreeAt_splitFeature (T : AxisAlignedTree J R Y) (t u : ℕ) :
    (T.subtreeAt t).splitFeature u = T.splitFeature (descendantAt t u) := rfl

/-- Split threshold of `T.subtreeAt t` at local index $u$. -/
@[simp, grind =]
lemma subtreeAt_splitThreshold (T : AxisAlignedTree J R Y) (t u : ℕ) :
    (T.subtreeAt t).splitThreshold u = T.splitThreshold (descendantAt t u) := rfl

/-- Leaf label of `T.subtreeAt t` at local index $\ell$. -/
@[simp, grind =]
lemma subtreeAt_leafLabel (T : AxisAlignedTree J R Y) (t ℓ : ℕ) :
    (T.subtreeAt t).leafLabel ℓ = T.leafLabel (descendantAt t ℓ) := rfl

/-- Extracting the subtree at the root $0$ recovers $T$ identically. -/
@[simp, grind =]
lemma subtreeAt_zero_eq (T : AxisAlignedTree J R Y) : T.subtreeAt 0 = T := by
  ext <;> simp

/-- Iterated subtree extraction composes via `descendantAt`:
$(T|_t)|_u = T|_{\delta(t, u)}$. -/
lemma subtreeAt_subtreeAt (T : AxisAlignedTree J R Y) (t u : ℕ) :
    (T.subtreeAt t).subtreeAt u = T.subtreeAt (descendantAt t u) := by
  ext <;> simp [Nat.sub_sub, descendantAt_assoc]

/-- Root-split assembly joining a left subtree $T_L$ and right subtree $T_R$ beneath a root test
$x_a \le \theta$ at depth $\mathrm{depth}(T_L) + 1$, embedding $T_L$ at node $1 = \mathrm{left}(0)$
and $T_R$ at node $2 = \mathrm{right}(0)$ via `localIndex`. -/
def joinSubtrees (a : J) (θ : R) (T_L T_R : AxisAlignedTree J R Y) : AxisAlignedTree J R Y where
  depth := T_L.depth + 1
  splitFeature v :=
    if v = 0 then a
    else if v ∈ subtreeNodeSet T_L.depth 1 then T_L.splitFeature (localIndex 1 v)
    else T_R.splitFeature (localIndex 2 v)
  splitThreshold v :=
    if v = 0 then θ
    else if v ∈ subtreeNodeSet T_L.depth 1 then T_L.splitThreshold (localIndex 1 v)
    else T_R.splitThreshold (localIndex 2 v)
  leafLabel ℓ :=
    if ℓ ∈ subtreeLeaves T_L.depth 1 then T_L.leafLabel (localIndex 1 ℓ)
    else T_R.leafLabel (localIndex 2 ℓ)

/-- Definitional unfolding of `AxisAlignedTree.joinSubtrees`. -/
lemma joinSubtrees_def (a : J) (θ : R) (T_L T_R : AxisAlignedTree J R Y) :
    joinSubtrees a θ T_L T_R = AxisAlignedTree.mk (T_L.depth + 1)
      (fun v ↦ if v = 0 then a else if v ∈ subtreeNodeSet T_L.depth 1 then
        T_L.splitFeature (localIndex 1 v) else T_R.splitFeature (localIndex 2 v))
      (fun v ↦ if v = 0 then θ else if v ∈ subtreeNodeSet T_L.depth 1 then
        T_L.splitThreshold (localIndex 1 v) else T_R.splitThreshold (localIndex 2 v))
      (fun ℓ ↦ if ℓ ∈ subtreeLeaves T_L.depth 1 then T_L.leafLabel (localIndex 1 ℓ)
        else T_R.leafLabel (localIndex 2 ℓ)) := rfl

/-- Depth of `joinSubtrees a θ T_L T_R`. -/
@[simp, grind =]
lemma joinSubtrees_depth (a : J) (θ : R) (T_L T_R : AxisAlignedTree J R Y) :
    (joinSubtrees a θ T_L T_R).depth = T_L.depth + 1 := rfl

/-- Root split feature of `joinSubtrees a θ T_L T_R`. -/
@[simp, grind =]
lemma joinSubtrees_splitFeature_zero (a : J) (θ : R) (T_L T_R : AxisAlignedTree J R Y) :
    (joinSubtrees a θ T_L T_R).splitFeature 0 = a := rfl

/-- Root split threshold of `joinSubtrees a θ T_L T_R`. -/
@[simp, grind =]
lemma joinSubtrees_splitThreshold_zero (a : J) (θ : R) (T_L T_R : AxisAlignedTree J R Y) :
    (joinSubtrees a θ T_L T_R).splitThreshold 0 = θ := rfl

/-- In-place subtree grafting replacing the subtree of $T$ rooted at breadth-first node $t$ (up to
remaining tree depth $\mathrm{depth}(T) - \mathrm{depth}(t)$) by $T_{\mathrm{sub}}$ via
`localIndex t`. -/
def replaceSubtree (T : AxisAlignedTree J R Y) (t : ℕ) (T_sub : AxisAlignedTree J R Y) :
    AxisAlignedTree J R Y where
  depth := T.depth
  splitFeature v :=
    if v ∈ subtreeNodeSet (T.depth - nodeDepth t) t then T_sub.splitFeature (localIndex t v)
    else T.splitFeature v
  splitThreshold v :=
    if v ∈ subtreeNodeSet (T.depth - nodeDepth t) t then T_sub.splitThreshold (localIndex t v)
    else T.splitThreshold v
  leafLabel ℓ :=
    if ℓ ∈ subtreeLeaves (T.depth - nodeDepth t) t then T_sub.leafLabel (localIndex t ℓ)
    else T.leafLabel ℓ

/-- Definitional unfolding of `AxisAlignedTree.replaceSubtree`. -/
lemma replaceSubtree_def (T : AxisAlignedTree J R Y) (t : ℕ) (T_sub : AxisAlignedTree J R Y) :
    T.replaceSubtree t T_sub = AxisAlignedTree.mk T.depth
      (fun v ↦ if v ∈ subtreeNodeSet (T.depth - nodeDepth t) t then
        T_sub.splitFeature (localIndex t v) else T.splitFeature v)
      (fun v ↦ if v ∈ subtreeNodeSet (T.depth - nodeDepth t) t then
        T_sub.splitThreshold (localIndex t v) else T.splitThreshold v)
      (fun ℓ ↦ if ℓ ∈ subtreeLeaves (T.depth - nodeDepth t) t then
        T_sub.leafLabel (localIndex t ℓ) else T.leafLabel ℓ) := rfl

/-- Subtree grafting preserves total tree depth. -/
@[simp, grind =]
lemma replaceSubtree_depth (T : AxisAlignedTree J R Y) (t : ℕ) (T_sub : AxisAlignedTree J R Y) :
    (T.replaceSubtree t T_sub).depth = T.depth := rfl

/-- Outside $\mathcal{T}^{(\mathrm{depth}(T) - \mathrm{depth}(t))}(t)$, `replaceSubtree` preserves
the original split feature. -/
lemma replaceSubtree_splitFeature_of_notMem {T : AxisAlignedTree J R Y} {t v : ℕ}
    (T_sub : AxisAlignedTree J R Y) (hv : v ∉ subtreeNodeSet (T.depth - nodeDepth t) t) :
    (T.replaceSubtree t T_sub).splitFeature v = T.splitFeature v := by
  simp only [replaceSubtree_def, mk_splitFeature, hv, ↓reduceIte]

/-- Outside $\mathcal{T}^{(\mathrm{depth}(T) - \mathrm{depth}(t))}(t)$, `replaceSubtree` preserves
the original split threshold. -/
lemma replaceSubtree_splitThreshold_of_notMem {T : AxisAlignedTree J R Y} {t v : ℕ}
    (T_sub : AxisAlignedTree J R Y) (hv : v ∉ subtreeNodeSet (T.depth - nodeDepth t) t) :
    (T.replaceSubtree t T_sub).splitThreshold v = T.splitThreshold v := by
  simp only [replaceSubtree_def, mk_splitThreshold, hv, ↓reduceIte]

/-- Outside $\mathcal{L}^{(\mathrm{depth}(T) - \mathrm{depth}(t))}(t)$, `replaceSubtree` preserves
the original leaf label. -/
lemma replaceSubtree_leafLabel_of_notMem {T : AxisAlignedTree J R Y} {t ℓ : ℕ}
    (T_sub : AxisAlignedTree J R Y) (hℓ : ℓ ∉ subtreeLeaves (T.depth - nodeDepth t) t) :
    (T.replaceSubtree t T_sub).leafLabel ℓ = T.leafLabel ℓ := by
  simp only [replaceSubtree_def, mk_leafLabel, hℓ, ↓reduceIte]

/-- On every local node $u \in \mathcal{T}_{\mathrm{depth}(T) - \mathrm{depth}(t)}$,
`replaceSubtree` assigns `T_sub.splitFeature u` at $\delta(t, u)$. -/
lemma replaceSubtree_splitFeature_allTreeNodes {T : AxisAlignedTree J R Y} {t u : ℕ}
    (T_sub : AxisAlignedTree J R Y) (hu : u ∈ allTreeNodes (T.depth - nodeDepth t)) :
    (T.replaceSubtree t T_sub).splitFeature (descendantAt t u) = T_sub.splitFeature u := by
  have hmem : descendantAt t u ∈ subtreeNodeSet (T.depth - nodeDepth t) t :=
    descendantAt_mem_subtreeNodeSet hu
  simp only [replaceSubtree_def, mk_splitFeature, hmem, ↓reduceIte, localIndex_descendantAt]

/-- On every local node $u \in \mathcal{T}_{\mathrm{depth}(T) - \mathrm{depth}(t)}$,
`replaceSubtree` assigns `T_sub.splitThreshold u` at $\delta(t, u)$. -/
lemma replaceSubtree_splitThreshold_allTreeNodes {T : AxisAlignedTree J R Y} {t u : ℕ}
    (T_sub : AxisAlignedTree J R Y) (hu : u ∈ allTreeNodes (T.depth - nodeDepth t)) :
    (T.replaceSubtree t T_sub).splitThreshold (descendantAt t u) = T_sub.splitThreshold u := by
  have hmem : descendantAt t u ∈ subtreeNodeSet (T.depth - nodeDepth t) t :=
    descendantAt_mem_subtreeNodeSet hu
  simp only [replaceSubtree_def, mk_splitThreshold, hmem, ↓reduceIte, localIndex_descendantAt]

/-- Level-slice characterization of grafted split features: for $j < \mathrm{depth}(T) -
\mathrm{depth}(t)$ and $u \in \mathcal{B}(j)$, the split feature at $\delta(t, u)$ equals
`T_sub.splitFeature u`. -/
lemma replaceSubtree_splitFeature_descendantAt {T : AxisAlignedTree J R Y} {t j u : ℕ}
    (T_sub : AxisAlignedTree J R Y) (hj : j < T.depth - nodeDepth t)
    (hu : u ∈ levelBranchNodes j) :
    (T.replaceSubtree t T_sub).splitFeature (descendantAt t u) = T_sub.splitFeature u :=
  replaceSubtree_splitFeature_allTreeNodes T_sub
    (branch_subset_all _ (levelNodes_subset hj hu))

/-- Level-slice characterization of grafted split thresholds: for $j < \mathrm{depth}(T) -
\mathrm{depth}(t)$ and $u \in \mathcal{B}(j)$, the split threshold at $\delta(t, u)$ equals
`T_sub.splitThreshold u`. -/
lemma replaceSubtree_splitThreshold_descendantAt {T : AxisAlignedTree J R Y} {t j u : ℕ}
    (T_sub : AxisAlignedTree J R Y) (hj : j < T.depth - nodeDepth t)
    (hu : u ∈ levelBranchNodes j) :
    (T.replaceSubtree t T_sub).splitThreshold (descendantAt t u) = T_sub.splitThreshold u :=
  replaceSubtree_splitThreshold_allTreeNodes T_sub
    (branch_subset_all _ (levelNodes_subset hj hu))

/-- Leaf-slice characterization of grafted leaf labels: for
$\ell \in \mathcal{L}_{\mathrm{depth}(T) - \mathrm{depth}(t)}$, the leaf label at $\delta(t, \ell)$
equals `T_sub.leafLabel ℓ`. -/
lemma replaceSubtree_leafLabel_descendantAt {T : AxisAlignedTree J R Y} {t ℓ : ℕ}
    (T_sub : AxisAlignedTree J R Y) (hℓ : ℓ ∈ leafNodes (T.depth - nodeDepth t)) :
    (T.replaceSubtree t T_sub).leafLabel (descendantAt t ℓ) = T_sub.leafLabel ℓ := by
  rw [← levelNodes_eq_leaf] at hℓ
  have hmem : descendantAt t ℓ ∈ subtreeLeaves (T.depth - nodeDepth t) t :=
    descendantAt_mem_subtreeLeaves t hℓ
  simp only [replaceSubtree_def, mk_leafLabel, hmem, ↓reduceIte, localIndex_descendantAt]

end Constructions

section ConstructionEvaluation

variable {J R Y : Type*} [LinearOrder R]

/-- Evaluating `constTree D j₀ θ₀ c` at any feature vector returns the constant $c$. -/
@[simp, grind =]
lemma eval_constTree (D : ℕ) (j₀ : J) (θ₀ : R) (c : Y) (x : J → R) :
    (constTree D j₀ θ₀ c).eval x = c := rfl

/-- Routing $k$ steps from local node $u$ in `T.subtreeAt t` translates via `descendantAt t` to
routing $k$ steps from $\delta(t, u)$ in $T$. -/
lemma routeFrom_subtreeAt (T : AxisAlignedTree J R Y) (t k u : ℕ) (x : J → R) :
    descendantAt t ((T.subtreeAt t).routeFrom k u x) = T.routeFrom k (descendantAt t u) x := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [routeFrom_succ, routeFrom_succ, subtreeAt_splitFeature, subtreeAt_splitThreshold, ih]
    by_cases h : x (T.splitFeature (descendantAt t u)) ≤ T.splitThreshold (descendantAt t u) <;>
      simp [h]

/-- If $\mathrm{depth}(t) \le \mathrm{depth}(T)$ and input $x$ reaches node $t$ in $T$, then
evaluating the extracted subtree `T.subtreeAt t` at $x$ agrees with `T.eval x`. -/
lemma eval_subtreeAt_of_reachesNode {T : AxisAlignedTree J R Y} {t : ℕ}
    (ht : nodeDepth t ≤ T.depth) {x : J → R} (hx : T.reachesNode t x) :
    (T.subtreeAt t).eval x = T.eval x := by
  have hstep :
      T.routeFrom (T.depth - nodeDepth t) (T.routeFrom (nodeDepth t) 0 x) x =
        T.routeFrom (T.depth - nodeDepth t) t x := by
    rw [reachesNode_iff.mp hx]
  have hroute : T.routeFrom (T.depth - nodeDepth t) t x = T.routeFrom T.depth 0 x := by
    rw [← hstep, ← routeFrom_add, Nat.add_sub_of_le ht]
  rw [eval_eq_leafLabel_routedLeaf, eval_eq_leafLabel_routedLeaf, routedLeaf_eq_routeFrom,
    routedLeaf_eq_routeFrom, subtreeAt_depth, subtreeAt_leafLabel, routeFrom_subtreeAt,
    descendantAt_zero_right, hroute]

private lemma descendantAt_pos_of_pos {t : ℕ} (ht : 0 < t) (u : ℕ) :
    0 < descendantAt t u := by
  rw [descendantAt_def]
  have hpow : 1 ≤ 2 ^ nodeDepth u := Nat.one_le_two_pow
  have hmul : 1 ≤ t * 2 ^ nodeDepth u := by
    simpa only [one_mul] using Nat.mul_le_mul ht hpow
  omega

/-- Evaluating `joinSubtrees a θ T_L T_R` on two subtrees of equal depth evaluates $T_L$ when
$x(a) \le \theta$ and $T_R$ otherwise. -/
lemma eval_joinSubtrees {T_L T_R : AxisAlignedTree J R Y} (hD : T_L.depth = T_R.depth)
    (a : J) (θ : R) (x : J → R) :
    (joinSubtrees a θ T_L T_R).eval x = if x a ≤ θ then T_L.eval x else T_R.eval x := by
  have hdepth1 : nodeDepth 1 = 1 := depth_leftChild 0
  have hdepth2 : nodeDepth 2 = 1 := depth_rightChild 0
  by_cases h : x a ≤ θ
  · simp only [h, ↓reduceIte]
    have hreach : (joinSubtrees a θ T_L T_R).reachesNode (leftChild 0) x :=
      reachesNode_leftChild_iff.mpr ⟨(joinSubtrees a θ T_L T_R).reachesNode_zero x, h⟩
    have hreach1 : (joinSubtrees a θ T_L T_R).reachesNode 1 x := hreach
    rw [← eval_subtreeAt_of_reachesNode (by rw [joinSubtrees_depth, hdepth1]; omega) hreach1]
    refine eval_congr (by simp [hdepth1]) (fun u hu ↦ ?_) (fun u hu ↦ ?_) (fun ℓ hℓ ↦ ?_)
    · simp only [subtreeAt_depth, joinSubtrees_depth, hdepth1, Nat.add_sub_cancel] at hu
      have hmem : descendantAt 1 u ∈ subtreeNodeSet T_L.depth 1 :=
        descendantAt_mem_subtreeNodeSet (branch_subset_all _ hu)
      have hne0 : descendantAt 1 u ≠ 0 := (descendantAt_pos_of_pos (by omega) u).ne'
      simp only [subtreeAt_splitFeature, joinSubtrees_def, hne0, hmem, ↓reduceIte,
        localIndex_descendantAt]
    · simp only [subtreeAt_depth, joinSubtrees_depth, hdepth1, Nat.add_sub_cancel] at hu
      have hmem : descendantAt 1 u ∈ subtreeNodeSet T_L.depth 1 :=
        descendantAt_mem_subtreeNodeSet (branch_subset_all _ hu)
      have hne0 : descendantAt 1 u ≠ 0 := (descendantAt_pos_of_pos (by omega) u).ne'
      simp only [subtreeAt_splitThreshold, joinSubtrees_def, hne0, hmem, ↓reduceIte,
        localIndex_descendantAt]
    · simp only [subtreeAt_depth, joinSubtrees_depth, hdepth1, Nat.add_sub_cancel,
        ← levelNodes_eq_leaf] at hℓ
      have hmem : descendantAt 1 ℓ ∈ subtreeLeaves T_L.depth 1 :=
        descendantAt_mem_subtreeLeaves 1 hℓ
      simp only [subtreeAt_leafLabel, joinSubtrees_def, hmem, ↓reduceIte, localIndex_descendantAt]
  · simp only [h, ↓reduceIte]
    have hgt : θ < x a := lt_of_not_ge h
    have hreach : (joinSubtrees a θ T_L T_R).reachesNode (rightChild 0) x :=
      reachesNode_rightChild_iff.mpr ⟨(joinSubtrees a θ T_L T_R).reachesNode_zero x, hgt⟩
    have hreach2 : (joinSubtrees a θ T_L T_R).reachesNode 2 x := hreach
    rw [← eval_subtreeAt_of_reachesNode (by rw [joinSubtrees_depth, hdepth2]; omega) hreach2]
    have hdisjN : Disjoint (subtreeNodeSet T_L.depth 1) (subtreeNodeSet T_L.depth 2) :=
      disjoint_subtreeNodeSet (by omega) (hdepth1.trans hdepth2.symm)
    have hdisjL : Disjoint (subtreeLeaves T_L.depth 1) (subtreeLeaves T_L.depth 2) :=
      disjoint_subtreeLeaves T_L.depth (by omega)
    refine eval_congr (by simp [hdepth2, hD]) (fun u hu ↦ ?_) (fun u hu ↦ ?_) (fun ℓ hℓ ↦ ?_)
    · simp only [subtreeAt_depth, joinSubtrees_depth, hdepth2, Nat.add_sub_cancel] at hu
      have hmem2 : descendantAt 2 u ∈ subtreeNodeSet T_L.depth 2 :=
        descendantAt_mem_subtreeNodeSet (branch_subset_all _ hu)
      have hnot1 : descendantAt 2 u ∉ subtreeNodeSet T_L.depth 1 :=
        Finset.disjoint_right.mp hdisjN hmem2
      have hne0 : descendantAt 2 u ≠ 0 := (descendantAt_pos_of_pos (by omega) u).ne'
      simp only [subtreeAt_splitFeature, joinSubtrees_def, hne0, hnot1, ↓reduceIte,
        localIndex_descendantAt]
    · simp only [subtreeAt_depth, joinSubtrees_depth, hdepth2, Nat.add_sub_cancel] at hu
      have hmem2 : descendantAt 2 u ∈ subtreeNodeSet T_L.depth 2 :=
        descendantAt_mem_subtreeNodeSet (branch_subset_all _ hu)
      have hnot1 : descendantAt 2 u ∉ subtreeNodeSet T_L.depth 1 :=
        Finset.disjoint_right.mp hdisjN hmem2
      have hne0 : descendantAt 2 u ≠ 0 := (descendantAt_pos_of_pos (by omega) u).ne'
      simp only [subtreeAt_splitThreshold, joinSubtrees_def, hne0, hnot1, ↓reduceIte,
        localIndex_descendantAt]
    · simp only [subtreeAt_depth, joinSubtrees_depth, hdepth2, Nat.add_sub_cancel,
        ← levelNodes_eq_leaf] at hℓ
      have hmem2 : descendantAt 2 ℓ ∈ subtreeLeaves T_L.depth 2 :=
        descendantAt_mem_subtreeLeaves 2 hℓ
      have hnot1 : descendantAt 2 ℓ ∉ subtreeLeaves T_L.depth 1 :=
        Finset.disjoint_right.mp hdisjL hmem2
      simp only [subtreeAt_leafLabel, joinSubtrees_def, hnot1, ↓reduceIte, localIndex_descendantAt]

/-- Grafting a subtree at node $t$ leaves root routing unchanged up to step $k \le
\mathrm{depth}(t)$. -/
lemma routeFrom_replaceSubtree_le_nodeDepth (T : AxisAlignedTree J R Y) (t : ℕ)
    (T_sub : AxisAlignedTree J R Y) {k : ℕ} (hk : k ≤ nodeDepth t) (x : J → R) :
    (T.replaceSubtree t T_sub).routeFrom k 0 x = T.routeFrom k 0 x := by
  refine routeFrom_congr (D := nodeDepth t) (by simpa using hk) (fun u hu ↦ ?_)
  have hlt : nodeDepth u < nodeDepth t := mem_branch_iff_lt.mp hu
  have hnot : u ∉ subtreeNodeSet (T.depth - nodeDepth t) t := by
    intro hmem
    have hle := (nodeDepth_le_of_mem_subtreeNodeSet hmem).1
    omega
  rw [replaceSubtree_splitFeature_of_notMem T_sub hnot,
    replaceSubtree_splitThreshold_of_notMem T_sub hnot]

/-- Grafting a subtree at node $t$ leaves reachability invariant at every node $s$ with
$\mathrm{depth}(s) \le \mathrm{depth}(t)$. -/
lemma reachesNode_replaceSubtree_of_le_nodeDepth (T : AxisAlignedTree J R Y) {t s : ℕ}
    (T_sub : AxisAlignedTree J R Y) (hs : nodeDepth s ≤ nodeDepth t) (x : J → R) :
    (T.replaceSubtree t T_sub).reachesNode s x ↔ T.reachesNode s x := by
  rw [reachesNode_iff, reachesNode_iff, routeFrom_replaceSubtree_le_nodeDepth T t T_sub hs x]

/-- If $\mathrm{depth}(t) \le \mathrm{depth}(T)$, $\mathrm{depth}(T_{\mathrm{sub}}) =
\mathrm{depth}(T) - \mathrm{depth}(t)$, and input $x$ reaches node $t$ in $T$, then the grafted
tree evaluates as $T_{\mathrm{sub}}$ at $x$. -/
lemma eval_replaceSubtree_of_reachesNode {T : AxisAlignedTree J R Y} {t : ℕ}
    {T_sub : AxisAlignedTree J R Y} (ht : nodeDepth t ≤ T.depth)
    (hD : T_sub.depth = T.depth - nodeDepth t) {x : J → R} (hx : T.reachesNode t x) :
    (T.replaceSubtree t T_sub).eval x = T_sub.eval x := by
  have hreach' : (T.replaceSubtree t T_sub).reachesNode t x :=
    (reachesNode_replaceSubtree_of_le_nodeDepth T T_sub le_rfl x).mpr hx
  rw [← eval_subtreeAt_of_reachesNode (by simpa using ht) hreach']
  refine eval_congr (by simp [hD]) (fun u hu ↦ ?_) (fun u hu ↦ ?_) (fun ℓ hℓ ↦ ?_)
  · simp only [subtreeAt_depth, replaceSubtree_depth] at hu
    simpa using replaceSubtree_splitFeature_allTreeNodes T_sub (branch_subset_all _ hu)
  · simp only [subtreeAt_depth, replaceSubtree_depth] at hu
    simpa using replaceSubtree_splitThreshold_allTreeNodes T_sub (branch_subset_all _ hu)
  · simp only [subtreeAt_depth, replaceSubtree_depth] at hℓ
    simpa using replaceSubtree_leafLabel_descendantAt T_sub hℓ

/-- If $\mathrm{depth}(t) \le \mathrm{depth}(T)$ and input $x$ does not reach node $t$ in $T$,
then grafting $T_{\mathrm{sub}}$ at $t$ leaves the prediction at $x$ unchanged. -/
lemma eval_replaceSubtree_of_not_reachesNode {T : AxisAlignedTree J R Y} {t : ℕ}
    (T_sub : AxisAlignedTree J R Y) (ht : nodeDepth t ≤ T.depth) {x : J → R}
    (hx : ¬ T.reachesNode t x) :
    (T.replaceSubtree t T_sub).eval x = T.eval x := by
  set s := T.routeFrom (nodeDepth t) 0 x
  have hs_mem : s ∈ levelBranchNodes (nodeDepth t) :=
    T.routeFrom_zero_mem_levelBranchNodes (nodeDepth t) x
  have hs_depth : nodeDepth s = nodeDepth t := nodeDepth_eq_level hs_mem
  have hs_ne : s ≠ t := fun hst ↦ hx (reachesNode_iff.mpr hst)
  have hs_reach : T.reachesNode s x := by
    rw [reachesNode_iff, hs_depth]
  have hs_reach' : (T.replaceSubtree t T_sub).reachesNode s x :=
    (reachesNode_replaceSubtree_of_le_nodeDepth T T_sub hs_depth.le x).mpr hs_reach
  have hs_le : nodeDepth s ≤ T.depth := hs_depth.le.trans ht
  rw [← eval_subtreeAt_of_reachesNode (by simpa using hs_le) hs_reach',
    ← eval_subtreeAt_of_reachesNode hs_le hs_reach]
  have hdisjN :
      Disjoint (subtreeNodeSet (T.depth - nodeDepth t) s)
        (subtreeNodeSet (T.depth - nodeDepth t) t) :=
    disjoint_subtreeNodeSet hs_ne hs_depth
  have hdisjL :
      Disjoint (subtreeLeaves (T.depth - nodeDepth t) s)
        (subtreeLeaves (T.depth - nodeDepth t) t) :=
    disjoint_subtreeLeaves (T.depth - nodeDepth t) hs_ne
  refine eval_congr (by simp) (fun u hu ↦ ?_) (fun u hu ↦ ?_) (fun ℓ hℓ ↦ ?_)
  · simp only [subtreeAt_depth, replaceSubtree_depth, hs_depth] at hu
    have hmem_s : descendantAt s u ∈ subtreeNodeSet (T.depth - nodeDepth t) s :=
      descendantAt_mem_subtreeNodeSet (branch_subset_all _ hu)
    have hnot_t : descendantAt s u ∉ subtreeNodeSet (T.depth - nodeDepth t) t :=
      Finset.disjoint_left.mp hdisjN hmem_s
    simp [replaceSubtree_splitFeature_of_notMem T_sub hnot_t]
  · simp only [subtreeAt_depth, replaceSubtree_depth, hs_depth] at hu
    have hmem_s : descendantAt s u ∈ subtreeNodeSet (T.depth - nodeDepth t) s :=
      descendantAt_mem_subtreeNodeSet (branch_subset_all _ hu)
    have hnot_t : descendantAt s u ∉ subtreeNodeSet (T.depth - nodeDepth t) t :=
      Finset.disjoint_left.mp hdisjN hmem_s
    simp [replaceSubtree_splitThreshold_of_notMem T_sub hnot_t]
  · simp only [subtreeAt_depth, replaceSubtree_depth, hs_depth, ← levelNodes_eq_leaf] at hℓ
    have hmem_s : descendantAt s ℓ ∈ subtreeLeaves (T.depth - nodeDepth t) s :=
      descendantAt_mem_subtreeLeaves s hℓ
    have hnot_t : descendantAt s ℓ ∉ subtreeLeaves (T.depth - nodeDepth t) t :=
      Finset.disjoint_left.mp hdisjL hmem_s
    simp [replaceSubtree_leafLabel_of_notMem T_sub hnot_t]

/-- Combined evaluation formula for `replaceSubtree`: when
$\mathrm{depth}(t) \le \mathrm{depth}(T)$ and
$\mathrm{depth}(T_{\mathrm{sub}}) = \mathrm{depth}(T) - \mathrm{depth}(t)$, evaluating the grafted
tree at $x$ returns `T_sub.eval x` if $x$ reaches $t$ in $T$ and `T.eval x` otherwise. -/
lemma eval_replaceSubtree {T : AxisAlignedTree J R Y} {t : ℕ} {T_sub : AxisAlignedTree J R Y}
    (ht : nodeDepth t ≤ T.depth) (hD : T_sub.depth = T.depth - nodeDepth t) (x : J → R) :
    (T.replaceSubtree t T_sub).eval x =
      if T.reachesNode t x then T_sub.eval x else T.eval x := by
  by_cases hx : T.reachesNode t x
  · simp only [hx, ↓reduceIte, eval_replaceSubtree_of_reachesNode ht hD hx]
  · simp only [hx, ↓reduceIte, eval_replaceSubtree_of_not_reachesNode T_sub ht hx]

end ConstructionEvaluation

section Nontriviality

/-- Over nonempty feature and threshold carriers and a nontrivial output carrier, the type of
axis-aligned binary decision trees is nontrivial. -/
instance instNontrivial {J R Y : Type*} [Nonempty J] [Nonempty R] [Nontrivial Y] :
    Nontrivial (AxisAlignedTree J R Y) := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  obtain ⟨r₀⟩ := ‹Nonempty R›
  obtain ⟨y₀, y₁, hne⟩ := exists_pair_ne Y
  refine ⟨constTree 0 j₀ r₀ y₀, constTree 0 j₀ r₀ y₁, fun h ↦ hne ?_⟩
  exact congrFun (congrArg leafLabel h) 0

/-- Genuine depth-$2$, two-feature non-vacuity and separation witness for `joinSubtrees` and
`replaceSubtree`: over nontrivial feature, threshold, and output carriers, there exist a depth-$2$
tree $T$, a depth-$1$ replacement subtree $T_{\mathrm{sub}}$ grafted at node $1$, and inputs
$x_1, x_2, x_3 : J \to R$ such that $x_1$ and $x_2$ reach node $1$ with distinct predictions under
$T$, grafting $T_{\mathrm{sub}}$ at node $1$ strictly changes the prediction at $x_1$, and $x_3$
avoids node $1$ with unchanged prediction under grafting. -/
theorem exists_joinSubtrees_replaceSubtree_sep {J R Y : Type*} [Nontrivial J] [LinearOrder R]
    [Nontrivial R] [Nontrivial Y] :
    ∃ (T T_sub : AxisAlignedTree J R Y) (x₁ x₂ x₃ : J → R),
      T.depth = 2 ∧ T_sub.depth = 1 ∧
      T.reachesNode 1 x₁ ∧ T.reachesNode 1 x₂ ∧ ¬ T.reachesNode 1 x₃ ∧
      T.eval x₁ ≠ T.eval x₂ ∧
      (T.replaceSubtree 1 T_sub).eval x₁ ≠ T.eval x₁ ∧
      (T.replaceSubtree 1 T_sub).eval x₃ = T.eval x₃ := by
  classical
  obtain ⟨j₀, j₁, hj⟩ := exists_pair_ne J
  obtain ⟨a, b, hab⟩ := exists_pair_ne R
  obtain ⟨r₀, r₁, hr⟩ : ∃ r₀ r₁ : R, r₀ < r₁ := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a, b, hlt⟩
    · exact ⟨b, a, hgt⟩
  obtain ⟨y₀, y₁, hy⟩ := exists_pair_ne Y
  let T_L : AxisAlignedTree J R Y :=
    joinSubtrees j₁ r₀ (constTree 0 j₀ r₀ y₀) (constTree 0 j₀ r₀ y₁)
  let T_R : AxisAlignedTree J R Y := constTree 1 j₁ r₀ y₀
  let T : AxisAlignedTree J R Y := joinSubtrees j₀ r₀ T_L T_R
  let T_sub : AxisAlignedTree J R Y := constTree 1 j₁ r₀ y₁
  let x₁ : J → R := fun _ ↦ r₀
  let x₂ : J → R := fun j ↦ if j = j₀ then r₀ else r₁
  let x₃ : J → R := fun _ ↦ r₁
  have h1 : (1 : ℕ) = leftChild 0 := rfl
  have hdepth1 : nodeDepth 1 = 1 := depth_leftChild 0
  have hTL_depth : T_L.depth = 1 := rfl
  have hTR_depth : T_R.depth = 1 := rfl
  have hT_depth : T.depth = 2 := rfl
  have hTsub_depth : T_sub.depth = 1 := rfl
  have hx₁_reach : T.reachesNode 1 x₁ := by
    rw [h1, reachesNode_leftChild_iff]
    exact ⟨T.reachesNode_zero x₁, le_rfl⟩
  have hx₂_reach : T.reachesNode 1 x₂ := by
    rw [h1, reachesNode_leftChild_iff]
    refine ⟨T.reachesNode_zero x₂, ?_⟩
    simp [T, x₂]
  have hx₃_not_reach : ¬ T.reachesNode 1 x₃ := by
    rw [h1, reachesNode_leftChild_iff]
    rintro ⟨_, hle⟩
    have hle' : r₁ ≤ r₀ := by simpa [T, x₃] using hle
    exact not_le_of_gt hr hle'
  have hT_x₁ : T.eval x₁ = y₀ := by
    dsimp only [T, T_L, T_R, x₁]
    rw [eval_joinSubtrees (by simp)]
    simp only [le_rfl, ↓reduceIte]
    rw [eval_joinSubtrees (by simp)]
    simp
  have hT_x₂ : T.eval x₂ = y₁ := by
    have hj₁₀ : j₁ ≠ j₀ := hj.symm
    have hx₂_j₁ : ¬ r₁ ≤ r₀ := not_le_of_gt hr
    dsimp only [T, T_L, T_R, x₂]
    rw [eval_joinSubtrees (by simp)]
    simp only [↓reduceIte, le_rfl]
    rw [eval_joinSubtrees (by simp)]
    simp [hj₁₀, hx₂_j₁]
  have ht1 : nodeDepth 1 ≤ T.depth := by
    rw [hdepth1, hT_depth]
    omega
  have hD1 : T_sub.depth = T.depth - nodeDepth 1 := by
    rw [hTsub_depth, hT_depth, hdepth1]
  have hrep_x₁ : (T.replaceSubtree 1 T_sub).eval x₁ = y₁ := by
    rw [eval_replaceSubtree_of_reachesNode ht1 hD1 hx₁_reach]
    rfl
  have hrep_x₃ : (T.replaceSubtree 1 T_sub).eval x₃ = T.eval x₃ :=
    eval_replaceSubtree_of_not_reachesNode T_sub ht1 hx₃_not_reach
  refine ⟨T, T_sub, x₁, x₂, x₃, hT_depth, hTsub_depth, hx₁_reach, hx₂_reach, hx₃_not_reach,
    ?_, ?_, hrep_x₃⟩
  · rw [hT_x₁, hT_x₂]
    exact hy
  · rw [hrep_x₁, hT_x₁]
    exact hy.symm

end Nontriviality

end AxisAlignedTree

end BinaryDecisionTree
