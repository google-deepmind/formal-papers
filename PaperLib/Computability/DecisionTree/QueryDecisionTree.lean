module

public import PaperLib.Computability.DecisionTree.BreadthFirstIndexing
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Deterministic Complete Binary Query Decision Trees and Depth Complexity

This module formalizes deterministic complete binary query decision trees computing functions
$f : X \to Y$ between arbitrary types $X$ and $Y$ over breadth-first node indices in $\mathbb{N}$,
together with big-endian Boolean cube leaf bijections, canonical coordinate query trees, and sharp
depth lower bounds:

- Single-step Boolean branching (`routeStepBool`), mapping `true` to `leftChild` and `false` to
  `rightChild`, with subtree, parent, logarithmic depth, and level-transition invariants.
- Complete binary query decision trees (`QueryDecisionTree`), recursive $k$-step routing
  (`QueryDecisionTree.routeFrom`), terminal routed leaves (`QueryDecisionTree.routedLeaf`), leaf
  regions (`QueryDecisionTree.leafRegion`), evaluation (`QueryDecisionTree.eval`), and function
  computation (`QueryDecisionTree.Computes`).
- Node-locality congruence (`QueryDecisionTree.routeFrom_congr`,
  `QueryDecisionTree.routedLeaf_congr`, `QueryDecisionTree.eval_congr`), leaf-region partitions of
  the input domain, indicator expansions over commutative additive monoids and semirings, and the
  $2^D$ range cardinality upper bound (`QueryDecisionTree.natCard_range_eval_le`).
- Big-endian Boolean cube encoding (`boolCubeCode`), leaf bit decoding (`decodeBoolCubeLeaf`),
  their explicit equivalence `(Fin D → Bool) ≃ {ℓ : ℕ // ℓ ∈ leafNodes D}`
  (`boolCubeLeafEquiv`), universal coordinate trees (`QueryDecisionTree.ofBoolCube`), sharp depth
  lower bounds for injective maps (`QueryDecisionTree.depth_le_of_computes_injective`), and
  nontriviality/separation witnesses.

## Main declarations

- `BinaryDecisionTree.routeStepBool`: single-step Boolean child routing on breadth-first indices.
- `BinaryDecisionTree.QueryDecisionTree`: bundled deterministic complete binary query decision tree
  from `X` to `Y`.
- `BinaryDecisionTree.QueryDecisionTree.routeFrom`,
  `BinaryDecisionTree.QueryDecisionTree.routedLeaf`,
  `BinaryDecisionTree.QueryDecisionTree.leafRegion`,
  `BinaryDecisionTree.QueryDecisionTree.eval`,
  `BinaryDecisionTree.QueryDecisionTree.Computes`: root-to-leaf routing, leaf regions, evaluation,
  and function computation.
- `BinaryDecisionTree.boolCubeCode`, `BinaryDecisionTree.decodeBoolCubeLeaf`,
  `BinaryDecisionTree.boolCubeLeafEquiv`: big-endian Boolean cube encoding, leaf decoding, and
  explicit bijection with `leafNodes D`.
- `BinaryDecisionTree.QueryDecisionTree.ofBoolCube`,
  `BinaryDecisionTree.QueryDecisionTree.depth_le_of_computes_injective`: canonical coordinate query
  tree and sharp depth lower bound on the Boolean cube.
-/

@[expose] public section

namespace BinaryDecisionTree

section RouteStepBool

/-- Single-step Boolean child routing $\beta(g, t)$ on breadth-first node indices, routing `true`
to $\mathrm{left}(t) = 2t + 1$ and `false` to $\mathrm{right}(t) = 2t + 2$. -/
def routeStepBool (goLeft : Bool) (t : ℕ) : ℕ :=
  if goLeft then leftChild t else rightChild t

/-- Definitional equality for `routeStepBool`. -/
lemma routeStepBool_def :
    routeStepBool = fun goLeft t ↦ if goLeft then leftChild t else rightChild t := rfl

/-- Unfolding formula for single-step Boolean child routing `routeStepBool`. -/
@[grind =]
lemma routeStepBool_apply (goLeft : Bool) (t : ℕ) :
    routeStepBool goLeft t = if goLeft then leftChild t else rightChild t := rfl

/-- When the branching Boolean is `true`, `routeStepBool` selects `leftChild t`. -/
@[simp, grind =]
lemma routeStepBool_true (t : ℕ) : routeStepBool true t = leftChild t := rfl

/-- When the branching Boolean is `false`, `routeStepBool` selects `rightChild t`. -/
@[simp, grind =]
lemma routeStepBool_false (t : ℕ) : routeStepBool false t = rightChild t := rfl

/-- For every Boolean $g$ and node index $t$, $\beta(g, t)$ equals either $\mathrm{left}(t)$ or
$\mathrm{right}(t)$. -/
lemma routeStepBool_cases (g : Bool) (t : ℕ) :
    routeStepBool g t = leftChild t ∨ routeStepBool g t = rightChild t := by
  cases g
  · exact Or.inr (routeStepBool_false t)
  · exact Or.inl (routeStepBool_true t)

/-- Every single-step Boolean transition $\beta(g, t)$ lies in the $1$-step subtree leaf set
$\mathcal{L}^{(1)}(t)$. -/
lemma routeStepBool_mem_subtreeLeaves (g : Bool) (t : ℕ) :
    routeStepBool g t ∈ subtreeLeaves 1 t := by
  rw [subtreeLeaves_succ, subtreeLeaves_zero, subtreeLeaves_zero]
  rcases routeStepBool_cases g t with h | h <;>
    simp only [h, Finset.mem_union, Finset.mem_singleton, true_or, or_true]

/-- The parent of any single-step Boolean child $\beta(g, t)$ is $t$. -/
@[simp, grind =]
lemma parentNode_routeStepBool (g : Bool) (t : ℕ) : parentNode (routeStepBool g t) = t := by
  rcases routeStepBool_cases g t with h | h <;> rw [h]
  · exact parentNode_leftChild t
  · exact parentNode_rightChild t

/-- Any single-step Boolean transition $\beta(g, t)$ increments logarithmic node depth by $1$. -/
@[simp, grind =]
lemma nodeDepth_routeStepBool (g : Bool) (t : ℕ) :
    nodeDepth (routeStepBool g t) = nodeDepth t + 1 := by
  rcases routeStepBool_cases g t with h | h <;> rw [h]
  · exact depth_leftChild t
  · exact depth_rightChild t

/-- If $t \in \mathcal{B}(d)$, then $\beta(g, t) \in \mathcal{B}(d + 1)$ for either Boolean $g$. -/
lemma routeStepBool_mem_levelBranchNodes {d t : ℕ} (g : Bool) (ht : t ∈ levelBranchNodes d) :
    routeStepBool g t ∈ levelBranchNodes (d + 1) := by
  rcases routeStepBool_cases g t with h | h <;> rw [h]
  · exact left_mem_level ht
  · exact right_mem_level ht

end RouteStepBool

/-- A deterministic complete binary query decision tree from $X$ to $Y$, specified by its depth
$D \in \mathbb{N}$, node Boolean branching predicates $q_t : X \to \mathrm{Bool}$ indexed by
$t \in \mathbb{N}$ (routing `true` to `leftChild t` and `false` to `rightChild t`), and leaf output
labels $y_\ell \in Y$ indexed by $\ell \in \mathbb{N}$. -/
@[ext]
structure QueryDecisionTree (X Y : Type*) where
  /-- The tree depth $\mathrm{depth}(T) \in \mathbb{N}$. -/
  depth : ℕ
  /-- The node Boolean branching predicates $q_t : X \to \mathrm{Bool}$ indexed by
  $t \in \mathbb{N}$. -/
  branchLeft : ℕ → X → Bool
  /-- The leaf output labels $y_\ell \in Y$ indexed by $\ell \in \mathbb{N}$. -/
  leafLabel : ℕ → Y

namespace QueryDecisionTree

section RoutingAndPartition

variable {X Y : Type*}

/-- Constructor projection for `QueryDecisionTree.depth`. -/
@[simp]
lemma mk_depth (D : ℕ) (q : ℕ → X → Bool) (y : ℕ → Y) :
    (QueryDecisionTree.mk D q y).depth = D := rfl

/-- Constructor projection for `QueryDecisionTree.branchLeft`. -/
@[simp]
lemma mk_branchLeft (D : ℕ) (q : ℕ → X → Bool) (y : ℕ → Y) :
    (QueryDecisionTree.mk D q y).branchLeft = q := rfl

/-- Constructor projection for `QueryDecisionTree.leafLabel`. -/
@[simp]
lemma mk_leafLabel (D : ℕ) (q : ℕ → X → Bool) (y : ℕ → Y) :
    (QueryDecisionTree.mk D q y).leafLabel = y := rfl

/-- Recursive $k$-step routing map $\rho_T^{(k)}(t, x)$ of a query decision tree $T$ starting at
node index $t \in \mathbb{N}$ on input $x \in X$. -/
def routeFrom (T : QueryDecisionTree X Y) : ℕ → ℕ → X → ℕ
  | 0, t, _ => t
  | k + 1, t, x => T.routeFrom k (routeStepBool (T.branchLeft t x) t) x

/-- Zero routing steps leave the starting node $t$ unchanged: $\rho_T^{(0)}(t, x) = t$. -/
@[simp, grind =]
lemma routeFrom_zero (T : QueryDecisionTree X Y) (t : ℕ) (x : X) :
    T.routeFrom 0 t x = t := rfl

/-- One routing step transitions to $\beta(q_t(x), t)$ followed by $k$ remaining steps. -/
@[simp, grind =]
lemma routeFrom_succ (T : QueryDecisionTree X Y) (k t : ℕ) (x : X) :
    T.routeFrom (k + 1) t x = T.routeFrom k (routeStepBool (T.branchLeft t x) t) x := rfl

/-- Step-addition identity for tree routing:
$\rho_T^{(k_1 + k_2)}(t, x) = \rho_T^{(k_2)}(\rho_T^{(k_1)}(t, x), x)$. -/
lemma routeFrom_add (T : QueryDecisionTree X Y) (k₁ k₂ t : ℕ) (x : X) :
    T.routeFrom (k₁ + k₂) t x = T.routeFrom k₂ (T.routeFrom k₁ t x) x := by
  induction k₁ generalizing t with
  | zero => simp only [zero_add, routeFrom_zero]
  | succ k₁ ih => rw [Nat.succ_add, routeFrom_succ, routeFrom_succ, ih]

/-- Terminal routed leaf $\ell_T(x) = \rho_T^{(\mathrm{depth}(T))}(0, x)$ reached from the root $0$
on input $x \in X$. -/
def routedLeaf (T : QueryDecisionTree X Y) (x : X) : ℕ :=
  T.routeFrom T.depth 0 x

/-- Definitional equality for `QueryDecisionTree.routedLeaf`. -/
lemma routedLeaf_def (T : QueryDecisionTree X Y) :
    T.routedLeaf = fun x ↦ T.routeFrom T.depth 0 x := rfl

/-- Unfolding formula for `QueryDecisionTree.routedLeaf`. -/
@[grind =]
lemma routedLeaf_apply (T : QueryDecisionTree X Y) (x : X) :
    T.routedLeaf x = T.routeFrom T.depth 0 x := rfl

/-- Terminal routed leaf of an explicitly constructed query decision tree. -/
@[simp, grind =]
lemma routedLeaf_mk (D : ℕ) (q : ℕ → X → Bool) (y : ℕ → Y) (x : X) :
    (QueryDecisionTree.mk D q y).routedLeaf x = (QueryDecisionTree.mk D q y).routeFrom D 0 x := rfl

/-- Leaf region $R_T(\ell) = \{x \in X \mid \ell_T(x) = \ell\}$ of inputs routed to leaf index
$\ell \in \mathbb{N}$. -/
def leafRegion (T : QueryDecisionTree X Y) (ℓ : ℕ) : Set X :=
  {x | T.routedLeaf x = ℓ}

/-- Definitional equality for `QueryDecisionTree.leafRegion`. -/
lemma leafRegion_def (T : QueryDecisionTree X Y) :
    T.leafRegion = fun ℓ ↦ {x | T.routedLeaf x = ℓ} := rfl

/-- Unfolding formula for `QueryDecisionTree.leafRegion`. -/
@[grind =]
lemma leafRegion_apply (T : QueryDecisionTree X Y) (ℓ : ℕ) :
    T.leafRegion ℓ = {x | T.routedLeaf x = ℓ} := rfl

/-- An input $x \in X$ belongs to $R_T(\ell)$ if and only if $\ell_T(x) = \ell$. -/
@[simp, grind =]
lemma mem_leafRegion {T : QueryDecisionTree X Y} {ℓ : ℕ} {x : X} :
    x ∈ T.leafRegion ℓ ↔ T.routedLeaf x = ℓ := Iff.rfl

/-- Evaluation map $E_T(x) = y_{\ell_T(x)}$ returning the label of the terminal routed leaf on
input $x \in X$. -/
def eval (T : QueryDecisionTree X Y) (x : X) : Y :=
  T.leafLabel (T.routedLeaf x)

/-- Definitional equality for `QueryDecisionTree.eval`. -/
lemma eval_def (T : QueryDecisionTree X Y) :
    T.eval = fun x ↦ T.leafLabel (T.routedLeaf x) := rfl

/-- Unfolding formula for `QueryDecisionTree.eval`. -/
@[grind =]
lemma eval_apply (T : QueryDecisionTree X Y) (x : X) :
    T.eval x = T.leafLabel (T.routedLeaf x) := rfl

/-- Evaluation of an explicitly constructed query decision tree. -/
@[simp, grind =]
lemma eval_mk (D : ℕ) (q : ℕ → X → Bool) (y : ℕ → Y) (x : X) :
    (QueryDecisionTree.mk D q y).eval x = y ((QueryDecisionTree.mk D q y).routeFrom D 0 x) := rfl

/-- Predicate asserting that the query decision tree $T$ computes $f : X \to Y$ pointwise on $X$. -/
def Computes (T : QueryDecisionTree X Y) (f : X → Y) : Prop :=
  ∀ x, T.eval x = f x

/-- Definitional characterization of `QueryDecisionTree.Computes`. -/
lemma computes_def (T : QueryDecisionTree X Y) (f : X → Y) :
    T.Computes f ↔ ∀ x, T.eval x = f x := Iff.rfl

/-- Pointwise characterization of `QueryDecisionTree.Computes`. -/
@[simp, grind =]
lemma computes_iff {T : QueryDecisionTree X Y} {f : X → Y} :
    T.Computes f ↔ ∀ x, T.eval x = f x := Iff.rfl

/-- After $k$ routing steps from node $t$, $\rho_T^{(k)}(t, x) \in \mathcal{L}^{(k)}(t)$. -/
lemma routeFrom_mem_subtreeLeaves (T : QueryDecisionTree X Y) (k t : ℕ) (x : X) :
    T.routeFrom k t x ∈ subtreeLeaves k t := by
  induction k generalizing t with
  | zero =>
    rw [routeFrom_zero, subtreeLeaves_zero]
    exact Finset.mem_singleton_self t
  | succ k ih =>
    rw [routeFrom_succ, subtreeLeaves_succ]
    rcases routeStepBool_cases (T.branchLeft t x) t with h | h <;> rw [h]
    · exact Finset.mem_union_left _ (ih (leftChild t))
    · exact Finset.mem_union_right _ (ih (rightChild t))

/-- Routing $k$ steps from node $t$ increases logarithmic node depth by $k$:
$\mathrm{depth}(\rho_T^{(k)}(t, x)) = \mathrm{depth}(t) + k$. -/
@[simp, grind =]
lemma nodeDepth_routeFrom (T : QueryDecisionTree X Y) (k t : ℕ) (x : X) :
    nodeDepth (T.routeFrom k t x) = nodeDepth t + k := by
  induction k generalizing t with
  | zero => rw [routeFrom_zero, Nat.add_zero]
  | succ k ih =>
    rw [routeFrom_succ, ih, nodeDepth_routeStepBool]
    omega

/-- If $t \in \mathcal{B}(d)$, then $\rho_T^{(k)}(t, x) \in \mathcal{B}(d + k)$ for all $k$ and
$x$. -/
lemma routeFrom_mem_levelBranchNodes (T : QueryDecisionTree X Y) {d t : ℕ} (k : ℕ)
    (ht : t ∈ levelBranchNodes d) (x : X) :
    T.routeFrom k t x ∈ levelBranchNodes (d + k) := by
  rw [mem_level_iff, nodeDepth_routeFrom, nodeDepth_eq_level ht]

/-- For every input $x \in X$, the terminal routed leaf $\ell_T(x)$ lies in
$\mathcal{L}_{\mathrm{depth}(T)}$. -/
lemma routedLeaf_mem_leafNodes (T : QueryDecisionTree X Y) (x : X) :
    T.routedLeaf x ∈ leafNodes T.depth := by
  rw [routedLeaf_apply, ← subtreeLeaves_root]
  exact T.routeFrom_mem_subtreeLeaves T.depth 0 x

/-- For every input $x \in X$, $\mathrm{depth}(\ell_T(x)) = \mathrm{depth}(T)$. -/
@[simp, grind =]
lemma nodeDepth_routedLeaf (T : QueryDecisionTree X Y) (x : X) :
    nodeDepth (T.routedLeaf x) = T.depth :=
  mem_leafNodes_iff_nodeDepth.mp (T.routedLeaf_mem_leafNodes x)

/-- Node-locality congruence for $k$-step routing: if $\mathrm{depth}(t) + k \le D$ and $T_1, T_2$
have identical branching decisions at $x$ on $\mathcal{B}_D$, then
$\rho_{T_1}^{(k)}(t, x) = \rho_{T_2}^{(k)}(t, x)$. -/
lemma routeFrom_congr {T₁ T₂ : QueryDecisionTree X Y} {D k t : ℕ} {x : X}
    (hle : nodeDepth t + k ≤ D)
    (hq : ∀ u ∈ branchNodes D, T₁.branchLeft u x = T₂.branchLeft u x) :
    T₁.routeFrom k t x = T₂.routeFrom k t x := by
  induction k generalizing t with
  | zero => simp only [routeFrom_zero]
  | succ k ih =>
    have ht : t ∈ branchNodes D := mem_branch_iff_lt.mpr (by omega)
    rw [routeFrom_succ, routeFrom_succ, hq t ht]
    exact ih (by rw [nodeDepth_routeStepBool]; omega)

/-- Node-locality congruence for terminal routed leaves: two trees of equal depth $D$ whose
branching predicates agree at $x$ on $\mathcal{B}_D$ route $x$ to the same leaf. -/
lemma routedLeaf_congr {T₁ T₂ : QueryDecisionTree X Y} {x : X} (hD : T₁.depth = T₂.depth)
    (hq : ∀ t ∈ branchNodes T₁.depth, T₁.branchLeft t x = T₂.branchLeft t x) :
    T₁.routedLeaf x = T₂.routedLeaf x := by
  rw [routedLeaf_apply, routedLeaf_apply, ← hD]
  exact routeFrom_congr (by rw [nodeDepth_zero, zero_add]) hq

/-- Node-locality congruence for tree evaluation: two trees of equal depth $D$ agreeing in
branching decisions at $x$ on $\mathcal{B}_D$ and in leaf labels on $\mathcal{L}_D$ evaluate
identically at $x$. -/
lemma eval_congr {T₁ T₂ : QueryDecisionTree X Y} {x : X} (hD : T₁.depth = T₂.depth)
    (hq : ∀ t ∈ branchNodes T₁.depth, T₁.branchLeft t x = T₂.branchLeft t x)
    (hy : ∀ ℓ ∈ leafNodes T₁.depth, T₁.leafLabel ℓ = T₂.leafLabel ℓ) :
    T₁.eval x = T₂.eval x := by
  have hleaf : T₁.routedLeaf x = T₂.routedLeaf x := routedLeaf_congr hD hq
  rw [eval_apply, eval_apply, ← hleaf]
  exact hy (T₁.routedLeaf x) (T₁.routedLeaf_mem_leafNodes x)

/-- Distinct leaf indices $\ell_1 \ne \ell_2$ have disjoint leaf regions $R_T(\ell_1)$ and
$R_T(\ell_2)$. -/
lemma disjoint_leafRegion (T : QueryDecisionTree X Y) {ℓ₁ ℓ₂ : ℕ}
    (hne : ℓ₁ ≠ ℓ₂) : Disjoint (T.leafRegion ℓ₁) (T.leafRegion ℓ₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_leafRegion] at hx₁ hx₂
  exact hne (hx₁.symm.trans hx₂)

/-- Outside $\mathcal{L}_{\mathrm{depth}(T)}$, every leaf region $R_T(\ell)$ is empty. -/
lemma leafRegion_eq_empty_of_notMem {T : QueryDecisionTree X Y} {ℓ : ℕ}
    (hℓ : ℓ ∉ leafNodes T.depth) : T.leafRegion ℓ = ∅ := by
  ext x
  simp only [mem_leafRegion, Set.mem_empty_iff_false, iff_false]
  rintro rfl
  exact hℓ (T.routedLeaf_mem_leafNodes x)

/-- The leaf regions $R_T(\ell)$ indexed by $\ell \in \mathcal{L}_{\mathrm{depth}(T)}$ cover the
entire input domain $X$. -/
lemma iUnion_leafRegion (T : QueryDecisionTree X Y) :
    (⋃ ℓ ∈ leafNodes T.depth, T.leafRegion ℓ) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, mem_leafRegion, Set.mem_univ, iff_true]
  exact ⟨T.routedLeaf x, T.routedLeaf_mem_leafNodes x, rfl⟩

/-- The image $\mathrm{range}(E_T)$ is contained in the image of $\mathcal{L}_{\mathrm{depth}(T)}$
under `leafLabel`. -/
lemma range_eval_subset (T : QueryDecisionTree X Y) :
    Set.range T.eval ⊆ T.leafLabel '' (leafNodes T.depth : Set ℕ) := by
  rintro y ⟨x, rfl⟩
  exact ⟨T.routedLeaf x, Finset.mem_coe.mpr (T.routedLeaf_mem_leafNodes x), rfl⟩

/-- For every query decision tree $T$, the range $\mathrm{range}(E_T)$ is finite. -/
lemma finite_range_eval (T : QueryDecisionTree X Y) : (Set.range T.eval).Finite :=
  ((leafNodes T.depth).finite_toSet.image T.leafLabel).subset T.range_eval_subset

/-- The range of a depth-$D$ query decision tree has cardinality at most $2^D$. -/
lemma natCard_range_eval_le (T : QueryDecisionTree X Y) :
    Nat.card (Set.range T.eval) ≤ 2 ^ T.depth := by
  have hsub : Nat.card (Set.range T.eval) ≤
      Nat.card (T.leafLabel '' (leafNodes T.depth : Set ℕ)) :=
    Nat.card_mono ((leafNodes T.depth).finite_toSet.image T.leafLabel) T.range_eval_subset
  have himg : Nat.card (T.leafLabel '' (leafNodes T.depth : Set ℕ)) ≤
      Nat.card (leafNodes T.depth : Set ℕ) :=
    Nat.card_image_le (leafNodes T.depth).finite_toSet
  have hcard : Nat.card (leafNodes T.depth : Set ℕ) = 2 ^ T.depth := by
    rw [Nat.subtype_card (leafNodes T.depth) (fun _ ↦ Finset.mem_coe.symm), card_leafNodes]
  exact hsub.trans (hcard ▸ himg)

/-- Any function $f : X \to Y$ computed by a query decision tree has finite range. -/
lemma Computes.finite_range {T : QueryDecisionTree X Y} {f : X → Y} (hc : T.Computes f) :
    (Set.range f).Finite := by
  rw [← funext hc]
  exact T.finite_range_eval

/-- If a depth-$D$ query decision tree computes $f : X \to Y$, then
$|\mathrm{range}(f)| \le 2^D$. -/
lemma Computes.natCard_range_le {T : QueryDecisionTree X Y} {f : X → Y} (hc : T.Computes f) :
    Nat.card (Set.range f) ≤ 2 ^ T.depth := by
  rw [← funext hc]
  exact T.natCard_range_eval_le

/-- If a depth-$D$ query decision tree computes an injective map $f : X \to Y$ on a finite domain
$X$, then $|X| \le 2^D$. -/
lemma Computes.natCard_domain_le [Finite X] {T : QueryDecisionTree X Y} {f : X → Y}
    (hc : T.Computes f) (hinj : Function.Injective f) : Nat.card X ≤ 2 ^ T.depth := by
  have hbij : Function.Bijective (Set.rangeFactorization f) :=
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  rw [((Nat.bijective_iff_surjective_and_card (Set.rangeFactorization f)).mp hbij).2]
  exact hc.natCard_range_le

end RoutingAndPartition

section IndicatorAddCommMonoid

variable {X M : Type*} [AddCommMonoid M]

/-- Indicator sum expansion of $E_T(x)$ over a commutative additive monoid $M$. -/
lemma eval_eq_sum_ite (T : QueryDecisionTree X M) (x : X) :
    T.eval x =
      ∑ ℓ ∈ leafNodes T.depth, if T.routedLeaf x = ℓ then T.leafLabel ℓ else 0 := by
  rw [Finset.sum_ite_eq, eval_apply]
  simp only [T.routedLeaf_mem_leafNodes x, ↓reduceIte]

end IndicatorAddCommMonoid

section IndicatorSemiring

variable {X R : Type*} [Semiring R]

/-- One-hot indicator expansion of $E_T(x)$ over a semiring $R$:
$E_T(x) = \sum_{\ell \in \mathcal{L}_D} y_\ell \cdot \mathbf{1}_{\ell_T(x) = \ell}$. -/
lemma eval_eq_sum_mul_ite (T : QueryDecisionTree X R) (x : X) :
    T.eval x =
      ∑ ℓ ∈ leafNodes T.depth, T.leafLabel ℓ * (if T.routedLeaf x = ℓ then 1 else 0) := by
  simp only [mul_ite, mul_one, mul_zero, ← T.eval_eq_sum_ite x]

end IndicatorSemiring

end QueryDecisionTree

section BooleanCube

/-- Big-endian binary value $\mathrm{code}_D(x) = \sum_{i=0}^{D-1} b(x_i) 2^{D - 1 - i}$ of a
Boolean tuple $x : \mathrm{Fin}\, D \to \mathrm{Bool}$. -/
def boolCubeCode : ∀ {D : ℕ}, (Fin D → Bool) → ℕ
  | 0, _ => 0
  | D + 1, x => (if x 0 then 2 ^ D else 0) + boolCubeCode (Fin.tail x)

/-- At dimension $0$, $\mathrm{code}_0(x) = 0$. -/
@[simp, grind =]
lemma boolCubeCode_zero (x : Fin 0 → Bool) : boolCubeCode x = 0 := rfl

/-- Recursive unfolding of $\mathrm{code}_{D+1}(x)$ along head coordinate $x_0$ and tail
`Fin.tail x`. -/
@[simp, grind =]
lemma boolCubeCode_succ {D : ℕ} (x : Fin (D + 1) → Bool) :
    boolCubeCode x = (if x 0 then 2 ^ D else 0) + boolCubeCode (Fin.tail x) := rfl

/-- Leaf bit decoding map $\mathrm{decode}_D(\ell)_i = \mathrm{bit}(\ell - (2^D - 1), D - 1 - i)$
extracting a Boolean tuple $\mathrm{Fin}\, D \to \mathrm{Bool}$ from a leaf index
$\ell \in \mathbb{N}$. -/
def decodeBoolCubeLeaf (D ℓ : ℕ) (i : Fin D) : Bool :=
  Nat.testBit (ℓ - (2 ^ D - 1)) (D - 1 - i.val)

/-- Definitional equality for `decodeBoolCubeLeaf`. -/
lemma decodeBoolCubeLeaf_def (D ℓ : ℕ) :
    decodeBoolCubeLeaf D ℓ = fun i ↦ Nat.testBit (ℓ - (2 ^ D - 1)) (D - 1 - i.val) := rfl

/-- Coordinatewise unfolding formula for `decodeBoolCubeLeaf`. -/
@[grind =]
lemma decodeBoolCubeLeaf_apply (D ℓ : ℕ) (i : Fin D) :
    decodeBoolCubeLeaf D ℓ i = Nat.testBit (ℓ - (2 ^ D - 1)) (D - 1 - i.val) := rfl

private lemma testBit_eq_decide_div_mod (m r : ℕ) :
    Nat.testBit m r = decide ((m / 2 ^ r) % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ r) with h | h <;> simp [h]

/-- Arithmetic floor-division and parity formula for `decodeBoolCubeLeaf`:
$\mathrm{decode}_D(\ell)_i = \mathrm{true}$ iff
$\lfloor (\ell - (2^D - 1)) / 2^{D - 1 - i} \rfloor \bmod 2 = 1$. -/
lemma decodeBoolCubeLeaf_eq_div_mod (D ℓ : ℕ) (i : Fin D) :
    decodeBoolCubeLeaf D ℓ i = decide (((ℓ - (2 ^ D - 1)) / 2 ^ (D - 1 - i.val)) % 2 = 1) := by
  rw [decodeBoolCubeLeaf_apply, testBit_eq_decide_div_mod]

/-- For every Boolean tuple $x : \mathrm{Fin}\, D \to \mathrm{Bool}$, $\mathrm{code}_D(x) < 2^D$. -/
lemma boolCubeCode_lt {D : ℕ} (x : Fin D → Bool) : boolCubeCode x < 2 ^ D := by
  induction D with
  | zero => simp only [boolCubeCode_zero, pow_zero, Nat.lt_one_iff]
  | succ D ih =>
    rw [boolCubeCode_succ, pow_succ]
    have htail : boolCubeCode (Fin.tail x) < 2 ^ D := ih (Fin.tail x)
    cases x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      omega
    · simp only [↓reduceIte]
      omega

/-- Shifting $\mathrm{code}_D(x)$ by $2^D - 1$ lands in the depth-$D$ leaf node set
$\mathcal{L}_D$. -/
lemma add_boolCubeCode_mem_leafNodes {D : ℕ} (x : Fin D → Bool) :
    (2 ^ D - 1) + boolCubeCode x ∈ leafNodes D := by
  rw [mem_leafNodes, pow_succ]
  have hlt : boolCubeCode x < 2 ^ D := boolCubeCode_lt x
  have hpow : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  omega

private lemma testBit_two_pow_add_self {D m : ℕ} (hm : m < 2 ^ D) :
    Nat.testBit (2 ^ D + m) D = true := by
  rw [testBit_eq_decide_div_mod, decide_eq_true_eq]
  have hdiv : (2 ^ D + m) / 2 ^ D = 1 := by
    rw [show 2 ^ D + m = m + 1 * 2 ^ D by omega,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos D), Nat.div_eq_of_lt hm]
  rw [hdiv]

private lemma testBit_two_pow_add_of_lt {D m r : ℕ} (hr : r < D) :
    Nat.testBit (2 ^ D + m) r = Nat.testBit m r := by
  rw [testBit_eq_decide_div_mod, testBit_eq_decide_div_mod]
  have hexp : D = ((D - 1 - r) + 1) + r := by omega
  have hpow : 2 ^ D = (2 * 2 ^ (D - 1 - r)) * 2 ^ r := by
    conv_lhs => rw [hexp]
    rw [pow_add, pow_succ']
  have hdiv : (2 ^ D + m) / 2 ^ r = m / 2 ^ r + 2 * 2 ^ (D - 1 - r) := by
    rw [hpow, add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos r)]
  have hmod : (m / 2 ^ r + 2 * 2 ^ (D - 1 - r)) % 2 = (m / 2 ^ r) % 2 := by omega
  rw [hdiv, hmod]

private lemma testBit_boolCubeCode {D : ℕ} (x : Fin D → Bool) (i : Fin D) :
    Nat.testBit (boolCubeCode x) (D - 1 - i.val) = x i := by
  induction D with
  | zero => exact i.elim0
  | succ D ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, boolCubeCode_succ]
      have htail : boolCubeCode (Fin.tail x) < 2 ^ D := boolCubeCode_lt (Fin.tail x)
      cases hx : x 0
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        exact Nat.testBit_lt_two_pow htail
      · simp only [↓reduceIte]
        exact testBit_two_pow_add_self htail
    · have hsub : D + 1 - 1 - (j.succ).val = D - 1 - j.val := by
        rw [Fin.val_succ]
        omega
      rw [hsub, boolCubeCode_succ]
      cases hx : x 0
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        exact ih (Fin.tail x) j
      · simp only [↓reduceIte]
        rw [testBit_two_pow_add_of_lt (by omega)]
        exact ih (Fin.tail x) j

/-- Decoding the shifted big-endian leaf index $(2^D - 1) + \mathrm{code}_D(x)$ recovers $x$. -/
@[simp, grind =]
lemma decodeBoolCubeLeaf_add_boolCubeCode {D : ℕ} (x : Fin D → Bool) :
    decodeBoolCubeLeaf D ((2 ^ D - 1) + boolCubeCode x) = x := by
  ext i
  rw [decodeBoolCubeLeaf_apply, Nat.add_sub_cancel_left]
  exact testBit_boolCubeCode x i

private lemma boolCubeCode_testBit {D m : ℕ} (hm : m < 2 ^ D) :
    boolCubeCode (fun i : Fin D ↦ Nat.testBit m (D - 1 - i.val)) = m := by
  induction D generalizing m with
  | zero =>
    rw [boolCubeCode_zero]
    omega
  | succ D ih =>
    rw [boolCubeCode_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
    have htail_eq :
        Fin.tail (fun i : Fin (D + 1) ↦ Nat.testBit m (D - i.val)) =
          fun j : Fin D ↦ Nat.testBit m (D - 1 - j.val) := by
      ext j
      simp only [Fin.tail, Fin.val_succ]
      congr 1
      omega
    rw [htail_eq]
    by_cases hlt : m < 2 ^ D
    · rw [Nat.testBit_lt_two_pow hlt]
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih hlt
    · have hle : 2 ^ D ≤ m := Nat.le_of_not_lt hlt
      have hm' : m - 2 ^ D < 2 ^ D := by
        rw [pow_succ] at hm
        omega
      have hdecomp : m = 2 ^ D + (m - 2 ^ D) := (Nat.add_sub_of_le hle).symm
      have hbitD : Nat.testBit m D = true := by
        rw [hdecomp]
        exact testBit_two_pow_add_self hm'
      have hbits :
          (fun j : Fin D ↦ Nat.testBit m (D - 1 - j.val)) =
            fun j : Fin D ↦ Nat.testBit (m - 2 ^ D) (D - 1 - j.val) := by
        ext j
        conv_lhs => rw [hdecomp]
        exact testBit_two_pow_add_of_lt (by omega)
      rw [hbitD, hbits, ih hm']
      simp only [↓reduceIte]
      omega

/-- Encoding $\mathrm{decode}_D(\ell)$ and shifting by $2^D - 1$ recovers any leaf index
$\ell \in \mathcal{L}_D$. -/
lemma add_boolCubeCode_decodeBoolCubeLeaf {D ℓ : ℕ} (hℓ : ℓ ∈ leafNodes D) :
    (2 ^ D - 1) + boolCubeCode (decodeBoolCubeLeaf D ℓ) = ℓ := by
  rw [mem_leafNodes, pow_succ] at hℓ
  have hpow : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have hm : ℓ - (2 ^ D - 1) < 2 ^ D := by omega
  rw [decodeBoolCubeLeaf_def, boolCubeCode_testBit hm]
  omega

/-- Explicit equivalence between the $D$-dimensional Boolean cube
$\mathrm{Fin}\, D \to \mathrm{Bool}$ and the subtype of depth-$D$ leaf nodes
$\{\ell : \mathbb{N} \mid \ell \in \mathcal{L}_D\}$. -/
def boolCubeLeafEquiv (D : ℕ) : (Fin D → Bool) ≃ {ℓ : ℕ // ℓ ∈ leafNodes D} where
  toFun x := ⟨(2 ^ D - 1) + boolCubeCode x, add_boolCubeCode_mem_leafNodes x⟩
  invFun ℓ := decodeBoolCubeLeaf D ℓ.val
  left_inv x := decodeBoolCubeLeaf_add_boolCubeCode x
  right_inv ℓ := Subtype.ext (add_boolCubeCode_decodeBoolCubeLeaf ℓ.property)

/-- Definitional equality for `boolCubeLeafEquiv`. -/
lemma boolCubeLeafEquiv_def (D : ℕ) :
    boolCubeLeafEquiv D =
      { toFun := fun x ↦ ⟨(2 ^ D - 1) + boolCubeCode x, add_boolCubeCode_mem_leafNodes x⟩
        invFun := fun ℓ ↦ decodeBoolCubeLeaf D ℓ.val
        left_inv := decodeBoolCubeLeaf_add_boolCubeCode
        right_inv := fun ℓ ↦ Subtype.ext (add_boolCubeCode_decodeBoolCubeLeaf ℓ.property) } := rfl

/-- Forward application of `boolCubeLeafEquiv`. -/
@[simp]
lemma boolCubeLeafEquiv_apply (D : ℕ) (x : Fin D → Bool) :
    boolCubeLeafEquiv D x =
      ⟨(2 ^ D - 1) + boolCubeCode x, add_boolCubeCode_mem_leafNodes x⟩ := rfl

/-- Inverse application of `boolCubeLeafEquiv`. -/
@[simp]
lemma boolCubeLeafEquiv_symm_apply (D : ℕ) (ℓ : {ℓ : ℕ // ℓ ∈ leafNodes D}) :
    (boolCubeLeafEquiv D).symm ℓ = decodeBoolCubeLeaf D ℓ.val := rfl

private lemma boolCubeCode_eq_two_mul_init {d : ℕ} (g : Fin (d + 1) → Bool) :
    boolCubeCode g = 2 * boolCubeCode (Fin.init g) + (if g (Fin.last d) then 1 else 0) := by
  induction d with
  | zero =>
    rw [boolCubeCode_succ, boolCubeCode_zero (Fin.tail g), boolCubeCode_zero (Fin.init g)]
    have hlast : Fin.last 0 = (0 : Fin 1) := rfl
    rw [hlast]
    cases g 0 <;> rfl
  | succ d ih =>
    rw [boolCubeCode_succ g, boolCubeCode_succ (Fin.init g)]
    have hinit_zero : Fin.init g 0 = g 0 := rfl
    have hinit_tail : Fin.init (Fin.tail g) = Fin.tail (Fin.init g) := by
      ext i
      rfl
    have hlast_tail : Fin.tail g (Fin.last d) = g (Fin.last (d + 1)) := rfl
    rw [hinit_zero, ih (Fin.tail g), hinit_tail, hlast_tail, mul_add, ← add_assoc]
    congr 1
    cases g 0
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
    · simp only [↓reduceIte, pow_succ']

namespace QueryDecisionTree

/-- Canonical depth-$D$ coordinate query decision tree $T^{\mathrm{bool}}_f$ computing an arbitrary
function $f : (\mathrm{Fin}\, D \to \mathrm{Bool}) \to Y$ on the $D$-dimensional Boolean cube by
testing $\neg x_{\mathrm{depth}(t)}$ at branch nodes $t \in \mathcal{B}_D$. -/
def ofBoolCube {D : ℕ} {Y : Type*} (f : (Fin D → Bool) → Y) :
    QueryDecisionTree (Fin D → Bool) Y where
  depth := D
  branchLeft t x := if h : nodeDepth t < D then !(x ⟨nodeDepth t, h⟩) else true
  leafLabel ℓ := f (decodeBoolCubeLeaf D ℓ)

/-- Definitional equality for `QueryDecisionTree.ofBoolCube`. -/
lemma ofBoolCube_def {D : ℕ} {Y : Type*} (f : (Fin D → Bool) → Y) :
    ofBoolCube f =
      { depth := D
        branchLeft := fun t x ↦ if h : nodeDepth t < D then !(x ⟨nodeDepth t, h⟩) else true
        leafLabel := fun ℓ ↦ f (decodeBoolCubeLeaf D ℓ) } := rfl

/-- The canonical Boolean cube query tree `ofBoolCube f` has depth $D$. -/
@[simp, grind =]
lemma ofBoolCube_depth {D : ℕ} {Y : Type*} (f : (Fin D → Bool) → Y) :
    (ofBoolCube f).depth = D := rfl

/-- Branching predicate of `ofBoolCube f` at node index $t$ and Boolean tuple $x$. -/
@[simp, grind =]
lemma ofBoolCube_branchLeft {D : ℕ} {Y : Type*} (f : (Fin D → Bool) → Y) (t : ℕ)
    (x : Fin D → Bool) :
    (ofBoolCube f).branchLeft t x =
      if h : nodeDepth t < D then !(x ⟨nodeDepth t, h⟩) else true := rfl

/-- Leaf output label of `ofBoolCube f` at leaf index $\ell \in \mathbb{N}$. -/
@[simp, grind =]
lemma ofBoolCube_leafLabel {D : ℕ} {Y : Type*} (f : (Fin D → Bool) → Y) (ℓ : ℕ) :
    (ofBoolCube f).leafLabel ℓ = f (decodeBoolCubeLeaf D ℓ) := rfl

private lemma routeFrom_ofBoolCube_prefix {D : ℕ} {Y : Type*} (f : (Fin D → Bool) → Y)
    (x : Fin D → Bool) :
    ∀ (d : ℕ) (hd : d ≤ D),
      (ofBoolCube f).routeFrom d 0 x =
        (2 ^ d - 1) + boolCubeCode (fun i : Fin d ↦ x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩)
  | 0, _ => by simp only [routeFrom_zero, pow_zero, Nat.sub_self, boolCubeCode_zero, add_zero]
  | d + 1, hd => by
    have hd' : d ≤ D := Nat.le_of_succ_le hd
    let pref_d : Fin d → Bool := fun i ↦ x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd'⟩
    let pref_succ : Fin (d + 1) → Bool := fun i ↦ x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hd⟩
    have hstep := (ofBoolCube f).routeFrom_add d 1 0 x
    rw [hstep, routeFrom_ofBoolCube_prefix f x d hd', routeFrom_succ, routeFrom_zero]
    set td : ℕ := (2 ^ d - 1) + boolCubeCode pref_d
    have htd_depth : nodeDepth td = d :=
      mem_leafNodes_iff_nodeDepth.mp (add_boolCubeCode_mem_leafNodes pref_d)
    have htd_lt : nodeDepth td < D := by omega
    rw [ofBoolCube_branchLeft]
    simp only [htd_lt, ↓reduceDIte]
    have hfin_eq : (⟨nodeDepth td, htd_lt⟩ : Fin D) = ⟨d, hd⟩ := Fin.ext htd_depth
    rw [hfin_eq]
    have hcode : boolCubeCode pref_succ =
        2 * boolCubeCode pref_d + (if x ⟨d, hd⟩ then 1 else 0) := by
      have hinit : Fin.init pref_succ = pref_d := by ext i; rfl
      have hlast : pref_succ (Fin.last d) = x ⟨d, hd⟩ := rfl
      rw [boolCubeCode_eq_two_mul_init pref_succ, hinit, hlast]
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have hpow_succ : 2 ^ (d + 1) = 2 * 2 ^ d := pow_succ' 2 d
    cases hx : x ⟨d, hd⟩
    · simp only [Bool.not_false, routeStepBool_true, leftChild_apply]
      rw [hcode, hx]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      omega
    · simp only [Bool.not_true, routeStepBool_false, rightChild_apply]
      rw [hcode, hx]
      simp only [↓reduceIte]
      omega

/-- The canonical coordinate query tree $T^{\mathrm{bool}}_f$ routes every input
$x : \mathrm{Fin}\, D \to \mathrm{Bool}$ to leaf $(2^D - 1) + \mathrm{code}_D(x)$. -/
@[simp, grind =]
lemma routedLeaf_ofBoolCube {D : ℕ} {Y : Type*} (f : (Fin D → Bool) → Y)
    (x : Fin D → Bool) :
    (ofBoolCube f).routedLeaf x = (2 ^ D - 1) + boolCubeCode x := by
  rw [routedLeaf_apply, ofBoolCube_depth]
  exact routeFrom_ofBoolCube_prefix f x D le_rfl

/-- Evaluating $T^{\mathrm{bool}}_f$ at any $x : \mathrm{Fin}\, D \to \mathrm{Bool}$ yields
$f(x)$. -/
@[simp, grind =]
lemma eval_ofBoolCube {D : ℕ} {Y : Type*} (f : (Fin D → Bool) → Y) (x : Fin D → Bool) :
    (ofBoolCube f).eval x = f x := by
  rw [eval_apply, routedLeaf_ofBoolCube, ofBoolCube_leafLabel, decodeBoolCubeLeaf_add_boolCubeCode]

/-- Every function $f : (\mathrm{Fin}\, D \to \mathrm{Bool}) \to Y$ is computed at depth $D$ by
`ofBoolCube f`. -/
lemma computes_ofBoolCube {D : ℕ} {Y : Type*} (f : (Fin D → Bool) → Y) :
    (ofBoolCube f).Computes f :=
  eval_ofBoolCube f

/-- Sharp depth lower bound on the Boolean cube: any query decision tree computing an injective
map $f : (\mathrm{Fin}\, D \to \mathrm{Bool}) \to Y$ has depth at least $D$. -/
lemma depth_le_of_computes_injective {D : ℕ} {Y : Type*}
    {T : QueryDecisionTree (Fin D → Bool) Y} {f : (Fin D → Bool) → Y}
    (hc : T.Computes f) (hinj : Function.Injective f) : D ≤ T.depth := by
  have hfin_leaf : Finite {ℓ : ℕ // ℓ ∈ leafNodes D} := (leafNodes D).finite_toSet
  have hfin_cube : Finite (Fin D → Bool) := Finite.of_equiv _ (boolCubeLeafEquiv D).symm
  have hle : Nat.card (Fin D → Bool) ≤ 2 ^ T.depth := hc.natCard_domain_le hinj
  have hcard : Nat.card (Fin D → Bool) = 2 ^ D := by
    rw [Nat.card_congr (boolCubeLeafEquiv D),
      Nat.subtype_card (leafNodes D) (fun _ ↦ Iff.rfl), card_leafNodes]
  rw [hcard] at hle
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle

/-- Over any nontrivial output carrier $Y$, the type of query decision trees from $X$ to $Y$ is
nontrivial. -/
instance instNontrivial {X Y : Type*} [Nontrivial Y] : Nontrivial (QueryDecisionTree X Y) := by
  obtain ⟨y₀, y₁, hne⟩ := exists_pair_ne Y
  refine ⟨⟨0, fun _ _ ↦ true, fun _ ↦ y₀⟩, ⟨0, fun _ _ ↦ true, fun _ ↦ y₁⟩,
    fun h ↦ hne ?_⟩
  exact congrFun (congrArg leafLabel h) 0

/-- Over nontrivial input and output carriers $X$ and $Y$, there exist a query decision tree $T$
and maps $f_0, f_1 : X \to Y$ such that $T$ computes $f_0$ and does not compute $f_1$. -/
lemma exists_computes_and_not_computes {X Y : Type*} [Nontrivial X] [Nontrivial Y] :
    ∃ (T : QueryDecisionTree X Y) (f₀ f₁ : X → Y),
      T.Computes f₀ ∧ ¬ T.Computes f₁ := by
  obtain ⟨x₀, _, _⟩ := exists_pair_ne X
  obtain ⟨y₀, y₁, hne⟩ := exists_pair_ne Y
  refine ⟨⟨0, fun _ _ ↦ true, fun _ ↦ y₀⟩, fun _ ↦ y₀, fun _ ↦ y₁,
    fun _ ↦ rfl, fun hc ↦ ?_⟩
  exact hne (hc x₀)

end QueryDecisionTree

end BooleanCube

end BinaryDecisionTree
