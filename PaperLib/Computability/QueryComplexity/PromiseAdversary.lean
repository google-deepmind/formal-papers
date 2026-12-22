module

public import PaperLib.Computability.QueryComplexity.DecisionTree
public import PaperLib.Computability.QueryComplexity.RelationalYao

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite-Support Randomized Decision Trees, Nonadaptive Algorithms, and Promise Relational
Adversaries

This module builds on the deterministic decision-tree and queried-set foundations of
`PaperLib.Computability.QueryComplexity.DecisionTree` and
`PaperLib.Computability.QueryComplexity.RelationalYao` to develop finite-support randomized
decision trees, nonadaptive query algorithms, and Aaronson's classical relational adversary lower
bound for promise functions under standard Lean axioms.

## Main definitions

- `PaperLib.QueryComplexity.FinRandDTree`: finite-support randomized decision tree represented by
  a finite probability weight vector `QueryComplexity.IsProbVec` over deterministic decision trees,
  together with deterministic embedding `PaperLib.QueryComplexity.FinRandDTree.ofDTree`, expected
  query cost `PaperLib.QueryComplexity.FinRandDTree.expectedCost`, promise-domain query bounds
  `PaperLib.QueryComplexity.FinRandDTree.HasQueryBoundOn`, and pointwise error and success
  probabilities `PaperLib.QueryComplexity.FinRandDTree.errorProb` and
  `PaperLib.QueryComplexity.FinRandDTree.successProb`.
- `PaperLib.QueryComplexity.queryList`: sequential deterministic decision tree querying a list of
  coordinates and feeding the collected oracle answers to a continuation.
- `PaperLib.QueryComplexity.NonadaptiveAlg`: nonadaptive deterministic query algorithm with fixed
  finite query set, evaluation `PaperLib.QueryComplexity.NonadaptiveAlg.eval`, query count
  `PaperLib.QueryComplexity.NonadaptiveAlg.queryCount`, and faithful decision-tree compilation
  `PaperLib.QueryComplexity.NonadaptiveAlg.toDTree`.
- `PaperLib.QueryComplexity.relRowWeight`, `PaperLib.QueryComplexity.relTotalWeight`,
  `PaperLib.QueryComplexity.relDisagreeWeight`, `PaperLib.QueryComplexity.relRatio`: row weights,
  total matrix weight, coordinate disagreement weights, and relational adversary ratios for an
  adversary weight matrix on a finite promise index set.

## Main results

- `PaperLib.QueryComplexity.queriedSet_eq_of_eqOn_queriedSet`,
  `PaperLib.QueryComplexity.cost_eq_of_eqOn_queriedSet`,
  `PaperLib.QueryComplexity.exists_mem_queriedSet_inter_of_eval_ne`: queried-set and path-cost
  invariance under oracle agreement and mutual query separation for `QueryComplexity.DTree`.
- `PaperLib.QueryComplexity.FinRandDTree.errorProb_add_successProb_eq_one`,
  `PaperLib.QueryComplexity.FinRandDTree.expectedCost_le_of_hasQueryBoundOn`: fundamental
  probability and expected-cost bounds for finite-support randomized decision trees.
- `PaperLib.QueryComplexity.NonadaptiveAlg.eval_toDTree`,
  `PaperLib.QueryComplexity.NonadaptiveAlg.cost_toDTree`,
  `PaperLib.QueryComplexity.NonadaptiveAlg.queriedSet_toDTree`: exact fidelity of compiling
  nonadaptive query algorithms into adaptive decision trees.
- `PaperLib.QueryComplexity.relAdversary_sum_cost_ge`,
  `PaperLib.QueryComplexity.FinRandDTree.relAdversary_expectedCost_ge`,
  `PaperLib.QueryComplexity.FinRandDTree.exists_relAdversary_expectedCost_ge`,
  `PaperLib.QueryComplexity.FinRandDTree.relAdversary_queryBound_ge`: Aaronson's classical
  relational adversary lower bound for promise functions in deterministic cost-error trade-off,
  weighted expected-cost, worst-case expected-cost, and worst-case query-bound forms.

## References

- Scott Aaronson, *Lower Bounds for Local Search by Quantum Arguments*, SIAM Journal on Computing
  35(4) (2006), 804–824, doi:10.1137/S0097539704447237.
- Harry Buhrman and Ronald de Wolf, *Complexity measures and decision tree complexity: a survey*,
  Theoretical Computer Science 288(1) (2002), 21–43, doi:10.1016/S0304-3975(01)00144-X.
* Zekun Ye, Yunqi Huang, Lvzhou Li, Yuyi Wang, *Query complexity of generalized Simon's
  problem*, arXiv:1907.07367 (2019) (source licensed under CC BY 4.0).
-/

public section

open QueryComplexity (DTree IsProbVec)

namespace PaperLib.QueryComplexity

/-! ### Queried-Set Agreement Invariance and Mutual Separation -/

section DTreeSeparation

variable {I A O : Type*}

/-- If two input oracles $x, y : I \to A$ agree on every index queried by $T$ on $x$, then $T$
queries the exact same finite set of indices on $x$ and $y$. -/
lemma queriedSet_eq_of_eqOn_queriedSet [DecidableEq I] (T : DTree I A O) {x y : I → A}
    (h : ∀ i ∈ T.queriedSet x, x i = y i) : T.queriedSet x = T.queriedSet y := by
  induction T with
  | leaf o =>
    rw [DTree.queriedSet_leaf, DTree.queriedSet_leaf]
  | node i k ih =>
    rw [DTree.queriedSet_node] at h
    have hi : x i = y i := h i (Finset.mem_insert_self i _)
    rw [DTree.queriedSet_node, DTree.queriedSet_node, ← hi,
      ih (x i) fun j hj ↦ h j (Finset.mem_insert_of_mem hj)]

/-- If two input oracles $x, y : I \to A$ agree on every index queried by $T$ on $x$, then $T$ has
the same path query cost on $x$ and $y$. -/
lemma cost_eq_of_eqOn_queriedSet [DecidableEq I] (T : DTree I A O) {x y : I → A}
    (h : ∀ i ∈ T.queriedSet x, x i = y i) : T.cost x = T.cost y := by
  induction T with
  | leaf o =>
    rw [DTree.cost_leaf, DTree.cost_leaf]
  | node i k ih =>
    rw [DTree.queriedSet_node] at h
    have hi : x i = y i := h i (Finset.mem_insert_self i _)
    rw [DTree.cost_node, DTree.cost_node, ← hi,
      ih (x i) fun j hj ↦ h j (Finset.mem_insert_of_mem hj)]

/-- Mutual query separation for deterministic decision trees: if $T$ outputs distinct values on
$x, y : I \to A$, then there exists an index $i$ queried on both $x$ and $y$ at which
$x(i) \ne y(i)$. -/
theorem exists_mem_queriedSet_inter_of_eval_ne [DecidableEq I] (T : DTree I A O)
    {x y : I → A} (hne : T.eval x ≠ T.eval y) :
    ∃ i ∈ T.queriedSet x ∩ T.queriedSet y, x i ≠ y i := by
  induction T with
  | leaf o =>
    rw [DTree.eval_leaf, DTree.eval_leaf] at hne
    exact False.elim (hne rfl)
  | node i k ih =>
    by_cases hi : x i = y i
    · rw [DTree.eval_node, DTree.eval_node, ← hi] at hne
      obtain ⟨j, hj, hxy⟩ := ih (x i) hne
      rw [Finset.mem_inter] at hj
      refine ⟨j, Finset.mem_inter.mpr ⟨?_, ?_⟩, hxy⟩
      · rw [DTree.queriedSet_node]
        exact Finset.mem_insert_of_mem hj.1
      · rw [DTree.queriedSet_node, ← hi]
        exact Finset.mem_insert_of_mem hj.2
    · refine ⟨i, Finset.mem_inter.mpr ⟨?_, ?_⟩, hi⟩
      · rw [DTree.queriedSet_node]
        exact Finset.mem_insert_self i _
      · rw [DTree.queriedSet_node]
        exact Finset.mem_insert_self i _

end DTreeSeparation

/-! ### Finite-Support Randomized Decision Trees -/

section FinRandDTreeSection

/-- A finite-support randomized decision tree over query indices $I$, answers $A$, and outputs $O$,
represented as a probability weight vector over a finite family of deterministic decision trees. -/
@[ext]
structure FinRandDTree (I A O : Type*) where
  /-- Number of random seeds in the finite support. -/
  numSeeds : ℕ
  /-- Probability weight assigned to each random seed. -/
  weights : Fin numSeeds → ℝ
  /-- Proof that `weights` is a probability weight vector. -/
  isProb : IsProbVec weights
  /-- Deterministic decision tree executed for each random seed. -/
  tree : Fin numSeeds → DTree I A O

namespace FinRandDTree

variable {I A O : Type*}

/-- Embeds a deterministic decision tree $T$ as a finite-support randomized decision tree with a
single seed of probability weight $1$. -/
def ofDTree (T : DTree I A O) : FinRandDTree I A O where
  numSeeds := 1
  weights := fun _ ↦ 1
  isProb := ⟨fun _ ↦ by norm_num, by simp⟩
  tree := fun _ ↦ T

/-- `ofDTree T` has `1` seed. -/
@[simp, grind =]
lemma ofDTree_numSeeds (T : DTree I A O) : (ofDTree T).numSeeds = 1 := by
  rfl

/-- `ofDTree T` assigns weight `1` to every seed. -/
@[simp, grind =]
lemma ofDTree_weights (T : DTree I A O) (s : Fin (ofDTree T).numSeeds) :
    (ofDTree T).weights s = 1 := by
  rfl

/-- `ofDTree T` executes `T` on every seed. -/
@[simp, grind =]
lemma ofDTree_tree (T : DTree I A O) (s : Fin (ofDTree T).numSeeds) :
    (ofDTree T).tree s = T := by
  rfl

/-- Expected query cost $\sum_s w_s \cdot \mathrm{cost}(T_s, x)$ of a finite-support randomized
decision tree `R` on input $x : I \to A$. -/
def expectedCost (R : FinRandDTree I A O) (x : I → A) : ℝ :=
  ∑ s, R.weights s * ((R.tree s).cost x : ℝ)

/-- Sum formula for `PaperLib.QueryComplexity.FinRandDTree.expectedCost`. -/
lemma expectedCost_eq_sum (R : FinRandDTree I A O) (x : I → A) :
    R.expectedCost x = ∑ s, R.weights s * ((R.tree s).cost x : ℝ) := by
  rfl

/-- Constructor unfolding of `PaperLib.QueryComplexity.FinRandDTree.expectedCost`. -/
@[simp, grind =]
lemma expectedCost_mk (m : ℕ) (w : Fin m → ℝ) (hw : IsProbVec w) (t : Fin m → DTree I A O)
    (x : I → A) :
    (FinRandDTree.mk m w hw t).expectedCost x = ∑ s, w s * ((t s).cost x : ℝ) := by
  rfl

/-- The expected query cost of a finite-support randomized decision tree on any input is
non-negative. -/
lemma expectedCost_nonneg (R : FinRandDTree I A O) (x : I → A) : 0 ≤ R.expectedCost x :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (R.isProb.nonneg s) (Nat.cast_nonneg _)

/-- The expected query cost of `PaperLib.QueryComplexity.FinRandDTree.ofDTree` at $T$ equals
`T.cost`. -/
@[simp, grind =]
lemma expectedCost_ofDTree (T : DTree I A O) (x : I → A) :
    (ofDTree T).expectedCost x = (T.cost x : ℝ) := by
  rw [expectedCost_eq_sum, ofDTree]
  simp only [Fin.sum_univ_one, one_mul]

/-- Predicate asserting that every seed tree of a finite-support randomized decision tree `R` makes
at most $q$ queries on every input oracle $x : I \to A$ satisfying the promise $P(x)$. -/
def HasQueryBoundOn (R : FinRandDTree I A O) (P : (I → A) → Prop) (q : ℕ) : Prop :=
  ∀ s x, P x → (R.tree s).cost x ≤ q

/-- Characterization of `PaperLib.QueryComplexity.FinRandDTree.HasQueryBoundOn`. -/
lemma hasQueryBoundOn_iff {R : FinRandDTree I A O} {P : (I → A) → Prop} {q : ℕ} :
    R.HasQueryBoundOn P q ↔ ∀ s x, P x → (R.tree s).cost x ≤ q :=
  Iff.rfl

/-- If `R` has query bound $q$ on $P$, then every seed tree makes at most $q$ queries on every
promise input. -/
lemma HasQueryBoundOn.cost_le {R : FinRandDTree I A O} {P : (I → A) → Prop} {q : ℕ}
    (h : R.HasQueryBoundOn P q) (s : Fin R.numSeeds) {x : I → A} (hx : P x) :
    (R.tree s).cost x ≤ q :=
  h s x hx

/-- Monotonicity of `PaperLib.QueryComplexity.FinRandDTree.HasQueryBoundOn` in the query budget and
promise domain. -/
lemma HasQueryBoundOn.mono {R : FinRandDTree I A O} {P Q : (I → A) → Prop} {q₁ q₂ : ℕ}
    (h : R.HasQueryBoundOn P q₁) (hQP : ∀ x, Q x → P x) (hq : q₁ ≤ q₂) :
    R.HasQueryBoundOn Q q₂ :=
  fun s x hx ↦ (h s x (hQP x hx)).trans hq

/-- If `R` satisfies `PaperLib.QueryComplexity.FinRandDTree.HasQueryBoundOn` with promise $P$ and
bound $q$, then on every input $x$ with $P(x)$ the expected query cost is at most $q$. -/
lemma expectedCost_le_of_hasQueryBoundOn {R : FinRandDTree I A O} {P : (I → A) → Prop} {q : ℕ}
    (h : R.HasQueryBoundOn P q) {x : I → A} (hx : P x) :
    R.expectedCost x ≤ (q : ℝ) := by
  calc
    R.expectedCost x = ∑ s, R.weights s * ((R.tree s).cost x : ℝ) := R.expectedCost_eq_sum x
    _ ≤ ∑ s, R.weights s * (q : ℝ) :=
      Finset.sum_le_sum fun s _ ↦
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h s x hx)) (R.isProb.nonneg s)
    _ = (∑ s, R.weights s) * (q : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (q : ℝ) := by rw [R.isProb.sum_eq_one, one_mul]

/-- Error probability $\Pr_s[T_s(x) \ne \mathrm{out}]$ of a finite-support randomized decision tree
`R` on input $x : I \to A$ relative to target output $\mathrm{out} \in O$. -/
noncomputable def errorProb (R : FinRandDTree I A O) (x : I → A) (out : O) : ℝ := by
  classical exact ∑ s, R.weights s * if (R.tree s).eval x = out then 0 else 1

/-- Given decidable equality on $O$, `PaperLib.QueryComplexity.FinRandDTree.errorProb` agrees with
the weighted sum of the decidable error indicator. -/
lemma errorProb_eq_sum_ite [DecidableEq O] (R : FinRandDTree I A O) (x : I → A) (out : O) :
    R.errorProb x out = ∑ s, R.weights s * if (R.tree s).eval x = out then 0 else 1 := by
  simp only [errorProb]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> rfl

/-- Success probability $\Pr_s[T_s(x) = \mathrm{out}]$ of a finite-support randomized decision tree
`R` on input $x : I \to A$ relative to target output $\mathrm{out} \in O$. -/
noncomputable def successProb (R : FinRandDTree I A O) (x : I → A) (out : O) : ℝ := by
  classical exact ∑ s, R.weights s * if (R.tree s).eval x = out then 1 else 0

/-- Given decidable equality on $O$, `PaperLib.QueryComplexity.FinRandDTree.successProb` agrees
with the weighted sum of the decidable success indicator. -/
lemma successProb_eq_sum_ite [DecidableEq O] (R : FinRandDTree I A O) (x : I → A) (out : O) :
    R.successProb x out = ∑ s, R.weights s * if (R.tree s).eval x = out then 1 else 0 := by
  simp only [successProb]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs <;> rfl

/-- Error probability and success probability of a finite-support randomized decision tree sum to
$1$. -/
lemma errorProb_add_successProb_eq_one (R : FinRandDTree I A O) (x : I → A) (out : O) :
    R.errorProb x out + R.successProb x out = 1 := by
  classical
  rw [errorProb_eq_sum_ite, successProb_eq_sum_ite, ← Finset.sum_add_distrib]
  have hsum :
      (∑ s, (R.weights s * (if (R.tree s).eval x = out then (0 : ℝ) else 1) +
        R.weights s * (if (R.tree s).eval x = out then (1 : ℝ) else 0))) = ∑ s, R.weights s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> ring
  rw [hsum, R.isProb.sum_eq_one]

/-- The error probability of a finite-support randomized decision tree is non-negative. -/
lemma errorProb_nonneg (R : FinRandDTree I A O) (x : I → A) (out : O) : 0 ≤ R.errorProb x out := by
  classical
  rw [errorProb_eq_sum_ite]
  refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (R.isProb.nonneg s) ?_
  split_ifs <;> norm_num

/-- The success probability of a finite-support randomized decision tree is non-negative. -/
lemma successProb_nonneg (R : FinRandDTree I A O) (x : I → A) (out : O) :
    0 ≤ R.successProb x out := by
  classical
  rw [successProb_eq_sum_ite]
  refine Finset.sum_nonneg fun s _ ↦ mul_nonneg (R.isProb.nonneg s) ?_
  split_ifs <;> norm_num

/-- The error probability of a finite-support randomized decision tree is at most $1$. -/
lemma errorProb_le_one (R : FinRandDTree I A O) (x : I → A) (out : O) : R.errorProb x out ≤ 1 := by
  linarith [R.errorProb_add_successProb_eq_one x out, R.successProb_nonneg x out]

/-- The success probability of a finite-support randomized decision tree is at most $1$. -/
lemma successProb_le_one (R : FinRandDTree I A O) (x : I → A) (out : O) :
    R.successProb x out ≤ 1 := by
  linarith [R.errorProb_add_successProb_eq_one x out, R.errorProb_nonneg x out]

/-- If a deterministic tree $T$ evaluates to $\mathrm{out}$ on $x$, then its deterministic embedding
`PaperLib.QueryComplexity.FinRandDTree.ofDTree` has error probability $0$ on $(x, \mathrm{out})$. -/
lemma errorProb_ofDTree_eq_zero {T : DTree I A O} {x : I → A} {out : O} (h : T.eval x = out) :
    (ofDTree T).errorProb x out = 0 := by
  classical
  rw [errorProb_eq_sum_ite, ofDTree]
  simp [h]

/-- If a deterministic tree $T$ evaluates to a value other than $\mathrm{out}$ on $x$, then its
deterministic embedding has error probability $1$ on $(x, \mathrm{out})$. -/
lemma errorProb_ofDTree_eq_one {T : DTree I A O} {x : I → A} {out : O} (h : T.eval x ≠ out) :
    (ofDTree T).errorProb x out = 1 := by
  classical
  rw [errorProb_eq_sum_ite, ofDTree]
  simp [h]

/-- If a deterministic tree $T$ evaluates to $\mathrm{out}$ on $x$, then its deterministic embedding
`PaperLib.QueryComplexity.FinRandDTree.ofDTree` has success probability $1$ on
$(x, \mathrm{out})$. -/
lemma successProb_ofDTree_eq_one {T : DTree I A O} {x : I → A} {out : O} (h : T.eval x = out) :
    (ofDTree T).successProb x out = 1 := by
  classical
  rw [successProb_eq_sum_ite, ofDTree]
  simp [h]

/-- If a deterministic tree $T$ evaluates to a value other than $\mathrm{out}$ on $x$, then its
deterministic embedding has success probability $0$ on $(x, \mathrm{out})$. -/
lemma successProb_ofDTree_eq_zero {T : DTree I A O} {x : I → A} {out : O} (h : T.eval x ≠ out) :
    (ofDTree T).successProb x out = 0 := by
  classical
  rw [successProb_eq_sum_ite, ofDTree]
  simp [h]

end FinRandDTree

end FinRandDTreeSection

/-! ### Nonadaptive Deterministic Query Algorithms -/

section NonadaptiveAlgSection

variable {I A O : Type*}

/-- Constructs a deterministic decision tree querying the indices in `l` sequentially from head to
tail and passing the collected oracle answers on `l` to the continuation `k`. -/
def queryList [DecidableEq I] :
    (l : List I) → ((∀ i, i ∈ l → A) → O) → DTree I A O
  | [], k => .leaf (k fun _ h ↦ False.elim (List.not_mem_nil h))
  | i :: tl, k =>
    .node i fun a ↦
      queryList tl fun f ↦
        k fun j hj ↦
          if hji : j = i then a
          else f j ((List.mem_cons.mp hj).resolve_left hji)

/-- Querying the empty index list returns `k` immediately at a leaf. -/
@[simp, grind =]
lemma queryList_nil [DecidableEq I] (k : (∀ i, i ∈ ([] : List I) → A) → O) :
    queryList ([] : List I) k = .leaf (k fun _ h ↦ False.elim (List.not_mem_nil h)) := by
  rfl

/-- Querying `i :: tl` branches at index `i` and recursively queries `tl`. -/
@[simp, grind =]
lemma queryList_cons [DecidableEq I] (i : I) (tl : List I)
    (k : (∀ j, j ∈ i :: tl → A) → O) :
    queryList (i :: tl) k =
      .node i fun a ↦
        queryList tl fun f ↦
          k fun j hj ↦
            if hji : j = i then a
            else f j ((List.mem_cons.mp hj).resolve_left hji) := by
  rfl

/-- Evaluating `PaperLib.QueryComplexity.queryList` on input $x : I \to A$ supplies the restriction
of $x$ to `l` into the continuation `k`. -/
@[simp, grind =]
lemma eval_queryList [DecidableEq I] (l : List I) (k : (∀ i, i ∈ l → A) → O) (x : I → A) :
    (queryList l k).eval x = k (fun i _ ↦ x i) := by
  induction l with
  | nil =>
    rw [queryList_nil, DTree.eval_leaf]
    congr 1
    funext i hi
    exact False.elim (List.not_mem_nil hi)
  | cons i tl ih =>
    rw [queryList_cons, DTree.eval_node, ih]
    congr 1
    funext j hj
    split_ifs with hji
    · rw [hji]
    · rfl

/-- The path query cost of `PaperLib.QueryComplexity.queryList` on any input equals `l.length`. -/
@[simp, grind =]
lemma cost_queryList [DecidableEq I] (l : List I) (k : (∀ i, i ∈ l → A) → O) (x : I → A) :
    (queryList l k).cost x = l.length := by
  induction l with
  | nil =>
    rw [queryList_nil, DTree.cost_leaf, List.length_nil]
  | cons i tl ih =>
    rw [queryList_cons, DTree.cost_node, ih, List.length_cons, Nat.add_comm]

/-- The queried index set of `PaperLib.QueryComplexity.queryList` on any input equals
`l.toFinset`. -/
@[simp, grind =]
lemma queriedSet_queryList [DecidableEq I] (l : List I) (k : (∀ i, i ∈ l → A) → O) (x : I → A) :
    (queryList l k).queriedSet x = l.toFinset := by
  induction l with
  | nil =>
    rw [queryList_nil, DTree.queriedSet_leaf, List.toFinset_nil]
  | cons i tl ih =>
    rw [queryList_cons, DTree.queriedSet_node, ih, List.toFinset_cons]

/-- A nonadaptive deterministic query algorithm over query indices $I$, answers $A$, and outputs
$O$, consisting of a fixed finite query set and a decision map on oracle restrictions to that
set. -/
@[ext]
structure NonadaptiveAlg (I A O : Type*) where
  /-- Fixed finite set of indices queried in parallel. -/
  querySet : Finset I
  /-- Decision function computing the output from the oracle answers on `querySet`. -/
  decide : (querySet → A) → O

namespace NonadaptiveAlg

/-- Evaluates a nonadaptive query algorithm `alg` on an input oracle $x : I \to A$. -/
def eval (alg : NonadaptiveAlg I A O) (x : I → A) : O :=
  alg.decide fun i ↦ x i.val

/-- Evaluation formula for `PaperLib.QueryComplexity.NonadaptiveAlg.eval`. -/
lemma eval_eq_decide (alg : NonadaptiveAlg I A O) (x : I → A) :
    alg.eval x = alg.decide fun i ↦ x i.val := by
  rfl

/-- Constructor unfolding of `PaperLib.QueryComplexity.NonadaptiveAlg.eval`. -/
@[simp, grind =]
lemma eval_mk (S : Finset I) (d : (S → A) → O) (x : I → A) :
    (NonadaptiveAlg.mk S d).eval x = d fun i ↦ x i.val := by
  rfl

/-- If two input oracles $x, y : I \to A$ agree on `alg.querySet`, then `alg` produces the same
output on $x$ and $y$. -/
lemma eval_eq_of_eqOn (alg : NonadaptiveAlg I A O) {x y : I → A}
    (h : ∀ i ∈ alg.querySet, x i = y i) : alg.eval x = alg.eval y := by
  rw [eval_eq_decide, eval_eq_decide]
  congr 1
  exact funext fun i ↦ h i.val i.property

/-- Total number of queries issued by a nonadaptive algorithm `alg`, equal to
`alg.querySet.card`. -/
def queryCount (alg : NonadaptiveAlg I A O) : ℕ :=
  alg.querySet.card

/-- Cardinality formula for `PaperLib.QueryComplexity.NonadaptiveAlg.queryCount`. -/
lemma queryCount_eq_card (alg : NonadaptiveAlg I A O) :
    alg.queryCount = alg.querySet.card := by
  rfl

/-- Constructor unfolding of `PaperLib.QueryComplexity.NonadaptiveAlg.queryCount`. -/
@[simp, grind =]
lemma queryCount_mk (S : Finset I) (d : (S → A) → O) :
    (NonadaptiveAlg.mk S d).queryCount = S.card := by
  rfl

/-- Compiles a nonadaptive deterministic query algorithm `alg` into an adaptive deterministic
decision tree by querying `alg.querySet.toList` sequentially and applying `alg.decide`. -/
noncomputable def toDTree [DecidableEq I] (alg : NonadaptiveAlg I A O) : DTree I A O :=
  queryList alg.querySet.toList fun f ↦
    alg.decide fun i ↦ f i.val (Finset.mem_toList.mpr i.property)

/-- Evaluating the compiled decision tree `alg.toDTree` on $x$ agrees with `alg.eval x`. -/
@[simp, grind =]
lemma eval_toDTree [DecidableEq I] (alg : NonadaptiveAlg I A O) (x : I → A) :
    alg.toDTree.eval x = alg.eval x := by
  rw [toDTree, eval_queryList, eval_eq_decide]

/-- The path query cost of the compiled decision tree `alg.toDTree` on any input equals
`alg.querySet.card`. -/
@[simp, grind =]
lemma cost_toDTree [DecidableEq I] (alg : NonadaptiveAlg I A O) (x : I → A) :
    alg.toDTree.cost x = alg.querySet.card := by
  rw [toDTree, cost_queryList, Finset.length_toList]

/-- The queried index set of the compiled decision tree `alg.toDTree` on any input equals
`alg.querySet`. -/
@[simp, grind =]
lemma queriedSet_toDTree [DecidableEq I] (alg : NonadaptiveAlg I A O) (x : I → A) :
    alg.toDTree.queriedSet x = alg.querySet := by
  rw [toDTree, queriedSet_queryList, Finset.toList_toFinset]

end NonadaptiveAlg

end NonadaptiveAlgSection

/-! ### Aaronson's Classical Relational Adversary Bound for Promise Functions -/

section PromiseRelationalAdversary

variable {I A O ι : Type*}

/-- Row weight $W_y = \sum_z R(y, z)$ of an adversary weight matrix
$R : \iota \to \iota \to \mathbb{R}$ at index $y \in \iota$. -/
def relRowWeight [Fintype ι] (R : ι → ι → ℝ) (y : ι) : ℝ :=
  ∑ z, R y z

/-- Sum formula for `PaperLib.QueryComplexity.relRowWeight`. -/
lemma relRowWeight_eq_sum [Fintype ι] (R : ι → ι → ℝ) (y : ι) :
    relRowWeight R y = ∑ z, R y z := by
  rfl

/-- Every row weight of a non-negative adversary matrix is non-negative. -/
lemma relRowWeight_nonneg [Fintype ι] {R : ι → ι → ℝ} (hnonneg : ∀ y z, 0 ≤ R y z) (y : ι) :
    0 ≤ relRowWeight R y :=
  Finset.sum_nonneg fun z _ ↦ hnonneg y z

/-- Total weight $\sum_y W_y = \sum_{y, z} R(y, z)$ of an adversary weight matrix
$R : \iota \to \iota \to \mathbb{R}$. -/
def relTotalWeight [Fintype ι] (R : ι → ι → ℝ) : ℝ :=
  ∑ y, relRowWeight R y

/-- Sum formula for `PaperLib.QueryComplexity.relTotalWeight`. -/
lemma relTotalWeight_eq_sum [Fintype ι] (R : ι → ι → ℝ) :
    relTotalWeight R = ∑ y, relRowWeight R y := by
  rfl

/-- The total weight of a non-negative adversary matrix is non-negative. -/
lemma relTotalWeight_nonneg [Fintype ι] {R : ι → ι → ℝ} (hnonneg : ∀ y z, 0 ≤ R y z) :
    0 ≤ relTotalWeight R :=
  Finset.sum_nonneg fun y _ ↦ relRowWeight_nonneg hnonneg y

private lemma exists_relRowWeight_pos_of_relTotalWeight_pos [Fintype ι] {R : ι → ι → ℝ}
    (htot : 0 < relTotalWeight R) :
    ∃ y, 0 < relRowWeight R y := by
  by_contra! hle
  have hzero : relTotalWeight R ≤ 0 := by
    rw [relTotalWeight_eq_sum]
    exact Finset.sum_nonpos fun y _ ↦ hle y
  linarith

/-- Disagreement weight $D(y, i) = \sum_{z : F_y(i) \ne F_z(i)} R(y, z)$ of index $y$ at query
coordinate $i \in I$. -/
noncomputable def relDisagreeWeight [Fintype ι] (F : ι → (I → A)) (R : ι → ι → ℝ) (y : ι)
    (i : I) : ℝ := by
  classical exact ∑ z, if F y i ≠ F z i then R y z else 0

/-- Given decidable equality on $A$, `PaperLib.QueryComplexity.relDisagreeWeight` agrees with the
decidable conditional sum over $z \in \iota$. -/
lemma relDisagreeWeight_eq_sum_ite [Fintype ι] [DecidableEq A] (F : ι → (I → A)) (R : ι → ι → ℝ)
    (y : ι) (i : I) :
    relDisagreeWeight F R y i = ∑ z, if F y i ≠ F z i then R y z else 0 := by
  simp only [relDisagreeWeight]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs <;> rfl

/-- Every disagreement weight of a non-negative adversary matrix is non-negative. -/
lemma relDisagreeWeight_nonneg [Fintype ι] {F : ι → (I → A)} {R : ι → ι → ℝ}
    (hnonneg : ∀ y z, 0 ≤ R y z) (y : ι) (i : I) :
    0 ≤ relDisagreeWeight F R y i := by
  classical
  rw [relDisagreeWeight_eq_sum_ite]
  refine Finset.sum_nonneg fun z _ ↦ ?_
  by_cases h : F y i = F z i
  · simp [h]
  · simp [h, hnonneg y z]

/-- If $F_y(i) \ne F_z(i)$ and $R$ is non-negative, then $R(y, z)$ is bounded above by the
disagreement weight $D(y, i)$. -/
lemma le_relDisagreeWeight_of_ne [Fintype ι] {F : ι → (I → A)} {R : ι → ι → ℝ}
    (hnonneg : ∀ y z, 0 ≤ R y z) {y z : ι} {i : I} (hne : F y i ≠ F z i) :
    R y z ≤ relDisagreeWeight F R y i := by
  classical
  rw [relDisagreeWeight_eq_sum_ite]
  have hterm : R y z = if F y i ≠ F z i then R y z else 0 := by
    simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte]
  rw [hterm]
  refine Finset.single_le_sum (f := fun w ↦ if F y i ≠ F w i then R y w else 0)
    (fun w _ ↦ ?_) (Finset.mem_univ z)
  by_cases h : F y i = F w i
  · simp [h]
  · simp [h, hnonneg y w]

/-- If $0 < R(y, z)$ and $F_y(i) \ne F_z(i)$ for a non-negative adversary matrix $R$, then the
disagreement weight $D(y, i)$ is strictly positive. -/
lemma relDisagreeWeight_pos_of_pos_of_ne [Fintype ι] {F : ι → (I → A)} {R : ι → ι → ℝ}
    (hnonneg : ∀ y z, 0 ≤ R y z) {y z : ι} {i : I} (hpos : 0 < R y z) (hne : F y i ≠ F z i) :
    0 < relDisagreeWeight F R y i :=
  lt_of_lt_of_le hpos (le_relDisagreeWeight_of_ne hnonneg hne)

/-- Relational adversary ratio $\rho(y, i) = W_y / D(y, i)$ at index $y \in \iota$ and query
coordinate $i \in I$ (with $W_y / 0 = 0$ in $\mathbb{R}$). -/
noncomputable def relRatio [Fintype ι] (F : ι → (I → A)) (R : ι → ι → ℝ) (y : ι) (i : I) : ℝ :=
  relRowWeight R y / relDisagreeWeight F R y i

/-- Quotient formula for `PaperLib.QueryComplexity.relRatio`. -/
lemma relRatio_eq_div [Fintype ι] (F : ι → (I → A)) (R : ι → ι → ℝ) (y : ι) (i : I) :
    relRatio F R y i = relRowWeight R y / relDisagreeWeight F R y i := by
  rfl

/-- Every relational adversary ratio of a non-negative adversary matrix is non-negative. -/
lemma relRatio_nonneg [Fintype ι] {F : ι → (I → A)} {R : ι → ι → ℝ}
    (hnonneg : ∀ y z, 0 ≤ R y z) (y : ι) (i : I) :
    0 ≤ relRatio F R y i :=
  div_nonneg (relRowWeight_nonneg hnonneg y) (relDisagreeWeight_nonneg hnonneg y i)

/-- Deterministic classical relational adversary bound for a promise function $(F, P)$: given a
symmetric non-negative weight matrix $R$ vanishing on pairs with $P(y) = P(z)$ and a threshold
$v > 0$ bounded by $\max(\rho(y, i), \rho(z, i))$ whenever $R(y, z) > 0$ and $F_y(i) \ne F_z(i)$,
every deterministic decision tree $T$ satisfies
$v (W_{\mathrm{tot}} - 2 \sum_{y : T(F_y) \ne P_y} W_y) \le
2 \sum_y W_y \, T.\mathrm{cost}(F_y)$. -/
theorem relAdversary_sum_cost_ge [Fintype ι]
    (T : DTree I A O) (F : ι → (I → A)) (P : ι → O) (R : ι → ι → ℝ) {v : ℝ}
    (hnonneg : ∀ y z, 0 ≤ R y z) (hsymm : ∀ y z, R y z = R z y)
    (hzero : ∀ y z, P y = P z → R y z = 0) (hv : 0 < v)
    (hcond : ∀ y z i, 0 < R y z → F y i ≠ F z i →
      v ≤ max (relRatio F R y i) (relRatio F R z i)) :
    v * (relTotalWeight R - 2 * ∑ y,
        by classical exact if T.eval (F y) = P y then 0 else relRowWeight R y) ≤
      2 * ∑ y, relRowWeight R y * (T.cost (F y) : ℝ) := by
  classical
  let succ : ι → ℝ := fun y ↦ if T.eval (F y) = P y then 1 else 0
  let good (y : ι) : Finset I :=
    (T.queriedSet (F y)).filter fun i ↦ v * relDisagreeWeight F R y i ≤ relRowWeight R y
  let dis (y z : ι) (i : I) : ℝ := if F y i ≠ F z i then R y z else 0
  have hdis_nonneg (y z : ι) (i : I) : 0 ≤ dis y z i := by
    dsimp only [dis]
    by_cases h : F y i = F z i
    · simp [h]
    · simp [h, hnonneg y z]
  have hsum_dis (y : ι) (i : I) : ∑ z, dis y z i = relDisagreeWeight F R y i :=
    (Finset.sum_congr rfl fun z _ ↦ rfl).trans
      (relDisagreeWeight_eq_sum_ite F R y i).symm
  -- Step 1: Lower-bound the pair-success weight by total weight minus twice the error weight.
  have hpair_lower :
      relTotalWeight R -
          2 * ∑ y, (by classical exact if T.eval (F y) = P y then 0 else relRowWeight R y) ≤
        ∑ y, ∑ z, succ y * succ z * R y z := by
    have hpt :
        ∑ y, ∑ z, (succ y + succ z - 1) * R y z ≤ ∑ y, ∑ z, succ y * succ z * R y z := by
      refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦
        mul_le_mul_of_nonneg_right ?_ (hnonneg y z)
      have hy : succ y ≤ 1 := by dsimp [succ]; split_ifs <;> norm_num
      have hz : succ z ≤ 1 := by dsimp [succ]; split_ifs <;> norm_num
      nlinarith
    have hsymm_sum :
        ∑ y, ∑ z, (1 - succ z) * R y z = ∑ y, ∑ z, (1 - succ y) * R y z := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [hsymm y z]
    have hsub :
        ∑ y, ∑ z, (succ y + succ z - 1) * R y z =
          ∑ y, ∑ z, R y z - ∑ y, ∑ z, (1 - succ y) * R y z - ∑ y, ∑ z, (1 - succ z) * R y z := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have herr :
        ∑ y, ∑ z, (1 - succ y) * R y z =
          ∑ y, (by classical exact if T.eval (F y) = P y then 0 else relRowWeight R y) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.mul_sum, ← relRowWeight_eq_sum]
      dsimp [succ]
      split_ifs <;> ring
    have htot : ∑ y, ∑ z, R y z = relTotalWeight R := by
      rw [relTotalWeight_eq_sum]
      rfl
    linarith
  -- Step 2: Charge each correctly solved positive-weight pair to a high-ratio queried coordinate.
  have hpair_charge (y z : ι) :
      succ y * succ z * R y z ≤
        (∑ i ∈ good y, dis y z i) + (∑ i ∈ good z, dis z y i) := by
    have hrhs_nonneg : 0 ≤ (∑ i ∈ good y, dis y z i) + (∑ i ∈ good z, dis z y i) :=
      add_nonneg (Finset.sum_nonneg fun i _ ↦ hdis_nonneg y z i)
        (Finset.sum_nonneg fun i _ ↦ hdis_nonneg z y i)
    by_cases hR : 0 < R y z
    · by_cases hy : T.eval (F y) = P y
      · by_cases hz : T.eval (F z) = P z
        · have hne_eval : T.eval (F y) ≠ T.eval (F z) := by
            intro heq
            have hP : P y = P z := by rw [← hy, ← hz, heq]
            linarith [hzero y z hP]
          obtain ⟨i, hi, hFi⟩ := exists_mem_queriedSet_inter_of_eval_ne T hne_eval
          rw [Finset.mem_inter] at hi
          have hmax := hcond y z i hR hFi
          have hlhs : succ y * succ z * R y z = R y z := by
            dsimp [succ]
            simp [hy, hz]
          rw [hlhs]
          rcases le_max_iff.mp hmax with hvy | hvz
          · have hDpos : 0 < relDisagreeWeight F R y i :=
              relDisagreeWeight_pos_of_pos_of_ne hnonneg hR hFi
            have hgood : i ∈ good y := by
              refine Finset.mem_filter.mpr ⟨hi.1, ?_⟩
              exact (le_div_iff₀ hDpos).mp (by simpa [relRatio_eq_div] using hvy)
            have hsingle : R y z ≤ ∑ j ∈ good y, dis y z j := by
              have hle := Finset.single_le_sum (fun j _ ↦ hdis_nonneg y z j) hgood
              simpa [dis, hFi] using hle
            exact hsingle.trans
              (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hdis_nonneg z y j))
          · have hRzy : 0 < R z y := by rwa [hsymm z y]
            have hFzi : F z i ≠ F y i := hFi.symm
            have hDpos : 0 < relDisagreeWeight F R z i :=
              relDisagreeWeight_pos_of_pos_of_ne hnonneg hRzy hFzi
            have hgood : i ∈ good z := by
              refine Finset.mem_filter.mpr ⟨hi.2, ?_⟩
              exact (le_div_iff₀ hDpos).mp (by simpa [relRatio_eq_div] using hvz)
            have hsingle : R y z ≤ ∑ j ∈ good z, dis z y j := by
              have hle := Finset.single_le_sum (fun j _ ↦ hdis_nonneg z y j) hgood
              rw [hsymm y z]
              simpa [dis, hFzi] using hle
            exact hsingle.trans
              (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ hdis_nonneg y z j))
        · have hlhs : succ y * succ z * R y z = 0 := by dsimp [succ]; simp [hz]
          linarith
      · have hlhs : succ y * succ z * R y z = 0 := by dsimp [succ]; simp [hy]
        linarith
    · have hReq : R y z = 0 := le_antisymm (not_lt.mp hR) (hnonneg y z)
      rw [hReq, mul_zero]
      exact hrhs_nonneg
  -- Step 3: Double-count high-ratio coordinates and bound each row by the path query cost.
  have hsum :
      ∑ y, ∑ z, succ y * succ z * R y z ≤ 2 * ∑ y, ∑ i ∈ good y, relDisagreeWeight F R y i := by
    have hstep1 :
        ∑ y, ∑ z, succ y * succ z * R y z ≤
          (∑ y, ∑ z, ∑ i ∈ good y, dis y z i) + ∑ y, ∑ z, ∑ i ∈ good z, dis z y i := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun z _ ↦ hpair_charge y z
    have hswap :
        ∑ y, ∑ z, ∑ i ∈ good z, dis z y i = ∑ y, ∑ z, ∑ i ∈ good y, dis y z i := by
      rw [Finset.sum_comm]
    have hinner (y : ι) :
        ∑ z, ∑ i ∈ good y, dis y z i = ∑ i ∈ good y, relDisagreeWeight F R y i := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ hsum_dis y i
    rw [hswap] at hstep1
    have hdouble :
        (∑ y, ∑ z, ∑ i ∈ good y, dis y z i) + ∑ y, ∑ z, ∑ i ∈ good y, dis y z i =
          2 * ∑ y, ∑ i ∈ good y, relDisagreeWeight F R y i := by
      simp_rw [hinner]
      ring
    linarith
  have hrow (y : ι) :
      v * ∑ i ∈ good y, relDisagreeWeight F R y i ≤ relRowWeight R y * (T.cost (F y) : ℝ) := by
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ good y, v * relDisagreeWeight F R y i
        ≤ ∑ _i ∈ good y, relRowWeight R y :=
          Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = ((good y).card : ℝ) * relRowWeight R y := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (T.cost (F y) : ℝ) * relRowWeight R y := by
          refine mul_le_mul_of_nonneg_right ?_ (relRowWeight_nonneg hnonneg y)
          exact Nat.cast_le.mpr
            ((Finset.card_filter_le _ _).trans (T.card_queriedSet_le_cost (F y)))
      _ = relRowWeight R y * (T.cost (F y) : ℝ) := mul_comm _ _
  calc
    v * (relTotalWeight R -
        2 * ∑ y, (by classical exact if T.eval (F y) = P y then 0 else relRowWeight R y))
      ≤ v * ∑ y, ∑ z, succ y * succ z * R y z := mul_le_mul_of_nonneg_left hpair_lower hv.le
    _ ≤ v * (2 * ∑ y, ∑ i ∈ good y, relDisagreeWeight F R y i) :=
        mul_le_mul_of_nonneg_left hsum hv.le
    _ = 2 * ∑ y, v * ∑ i ∈ good y, relDisagreeWeight F R y i := by
        simp_rw [← Finset.mul_sum]
        ring
    _ ≤ 2 * ∑ y, relRowWeight R y * (T.cost (F y) : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ ↦ hrow y) (by norm_num)

/-- Randomized expected-cost relational adversary bound for a promise function $(F, P)$: if a
finite-support randomized decision tree `Alg` has error probability at most $\varepsilon$ on every
promise input $F(y)$, then
$\frac{1 - 2\varepsilon}{2} v \, W_{\mathrm{tot}} \le
\sum_y W_y \, \mathrm{Alg.expectedCost}(F_y)$. -/
theorem FinRandDTree.relAdversary_expectedCost_ge [Fintype ι]
    (Alg : FinRandDTree I A O) (F : ι → (I → A)) (P : ι → O) (R : ι → ι → ℝ) {v ε : ℝ}
    (hnonneg : ∀ y z, 0 ≤ R y z) (hsymm : ∀ y z, R y z = R z y)
    (hzero : ∀ y z, P y = P z → R y z = 0) (hv : 0 < v)
    (hcond : ∀ y z i, 0 < R y z → F y i ≠ F z i →
      v ≤ max (relRatio F R y i) (relRatio F R z i))
    (hε : ∀ y, Alg.errorProb (F y) (P y) ≤ ε) :
    ((1 - 2 * ε) / 2) * v * relTotalWeight R ≤
      ∑ y, relRowWeight R y * Alg.expectedCost (F y) := by
  classical
  have hseed (s : Fin Alg.numSeeds) :
      Alg.weights s * (v * (relTotalWeight R - 2 * ∑ y,
          (by classical exact if (Alg.tree s).eval (F y) = P y then 0 else relRowWeight R y))) ≤
        Alg.weights s * (2 * ∑ y, relRowWeight R y * ((Alg.tree s).cost (F y) : ℝ)) :=
    mul_le_mul_of_nonneg_left
      (relAdversary_sum_cost_ge (Alg.tree s) F P R hnonneg hsymm hzero hv hcond)
      (Alg.isProb.nonneg s)
  have hsum :
      ∑ s : Fin Alg.numSeeds, Alg.weights s * (v * (relTotalWeight R - 2 * ∑ y,
          (by classical exact if (Alg.tree s).eval (F y) = P y then 0 else relRowWeight R y))) ≤
        ∑ s : Fin Alg.numSeeds,
          Alg.weights s * (2 * ∑ y, relRowWeight R y * ((Alg.tree s).cost (F y) : ℝ)) :=
    Finset.sum_le_sum fun s _ ↦ hseed s
  have hrhs :
      ∑ s, Alg.weights s * (2 * ∑ y, relRowWeight R y * ((Alg.tree s).cost (F y) : ℝ)) =
        2 * ∑ y, relRowWeight R y * Alg.expectedCost (F y) := by
    simp only [FinRandDTree.expectedCost_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hlhs_eq :
      ∑ s, Alg.weights s * (v * (relTotalWeight R - 2 * ∑ y,
          (by classical exact if (Alg.tree s).eval (F y) = P y then 0 else relRowWeight R y))) =
        v * (relTotalWeight R - 2 * ∑ y, relRowWeight R y * Alg.errorProb (F y) (P y)) := by
    have hterm (s : Fin Alg.numSeeds) :
        Alg.weights s * (v * (relTotalWeight R - 2 * ∑ y,
            (by classical exact if (Alg.tree s).eval (F y) = P y then 0 else relRowWeight R y))) =
          v * (Alg.weights s * relTotalWeight R -
            2 * ∑ y, relRowWeight R y * (Alg.weights s *
              if (Alg.tree s).eval (F y) = P y then (0 : ℝ) else 1)) := by
      have hinner :
          Alg.weights s * ∑ y,
              (by classical exact if (Alg.tree s).eval (F y) = P y then 0 else relRowWeight R y) =
            ∑ y, relRowWeight R y * (Alg.weights s *
              if (Alg.tree s).eval (F y) = P y then (0 : ℝ) else 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> ring
      calc
        Alg.weights s * (v * (relTotalWeight R - 2 * ∑ y,
            (by classical exact if (Alg.tree s).eval (F y) = P y then 0 else relRowWeight R y)))
          = v * (Alg.weights s * relTotalWeight R) -
              v * (2 * (Alg.weights s * ∑ y,
                (by classical exact
                  if (Alg.tree s).eval (F y) = P y then 0 else relRowWeight R y))) := by
              ring
        _ = v * (Alg.weights s * relTotalWeight R -
              2 * ∑ y, relRowWeight R y * (Alg.weights s *
                if (Alg.tree s).eval (F y) = P y then (0 : ℝ) else 1)) := by
              rw [hinner]
              ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Alg.isProb.sum_eq_one, one_mul, ← Finset.mul_sum]
    have hcomm :
        ∑ s, ∑ y, relRowWeight R y * (Alg.weights s *
            if (Alg.tree s).eval (F y) = P y then (0 : ℝ) else 1) =
          ∑ y, relRowWeight R y * Alg.errorProb (F y) (P y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.mul_sum]
      exact congr_arg (relRowWeight R y * ·)
        ((Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> rfl).trans
          (Alg.errorProb_eq_sum_ite (F y) (P y)).symm)
    rw [hcomm]
  have herr_le :
      ∑ y, relRowWeight R y * Alg.errorProb (F y) (P y) ≤ ε * relTotalWeight R := by
    calc
      ∑ y, relRowWeight R y * Alg.errorProb (F y) (P y)
        ≤ ∑ y, relRowWeight R y * ε :=
          Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (hε y) (relRowWeight_nonneg hnonneg y)
      _ = (∑ y, relRowWeight R y) * ε := (Finset.sum_mul _ _ _).symm
      _ = ε * relTotalWeight R := by rw [relTotalWeight_eq_sum, mul_comm]
  rw [hlhs_eq, hrhs] at hsum
  have hlower :
      2 * (((1 - 2 * ε) / 2) * v * relTotalWeight R) ≤
        v * (relTotalWeight R - 2 * ∑ y, relRowWeight R y * Alg.errorProb (F y) (P y)) := by
    have hstep :
        v * (relTotalWeight R - 2 * (ε * relTotalWeight R)) ≤
          v * (relTotalWeight R - 2 * ∑ y, relRowWeight R y * Alg.errorProb (F y) (P y)) :=
      mul_le_mul_of_nonneg_left (by linarith) hv.le
    linarith
  linarith

/-- Worst-case input extraction for the randomized relational adversary bound: when
$W_{\mathrm{tot}} > 0$ and `Alg` achieves error probability at most $\varepsilon$ on every promise
input $F(y)$, there exists an index $y \in \iota$ with expected query cost at least
$\frac{1 - 2\varepsilon}{2} v$. -/
theorem FinRandDTree.exists_relAdversary_expectedCost_ge [Fintype ι]
    (Alg : FinRandDTree I A O) (F : ι → (I → A)) (P : ι → O) (R : ι → ι → ℝ) {v ε : ℝ}
    (hnonneg : ∀ y z, 0 ≤ R y z) (hsymm : ∀ y z, R y z = R z y)
    (hzero : ∀ y z, P y = P z → R y z = 0) (hv : 0 < v)
    (hcond : ∀ y z i, 0 < R y z → F y i ≠ F z i →
      v ≤ max (relRatio F R y i) (relRatio F R z i))
    (htot : 0 < relTotalWeight R) (hε : ∀ y, Alg.errorProb (F y) (P y) ≤ ε) :
    ∃ y, ((1 - 2 * ε) / 2) * v ≤ Alg.expectedCost (F y) := by
  by_contra! hlt
  obtain ⟨y₀, hy₀⟩ := exists_relRowWeight_pos_of_relTotalWeight_pos htot
  have hsum_lt :
      ∑ y, relRowWeight R y * Alg.expectedCost (F y) <
        ∑ y, relRowWeight R y * (((1 - 2 * ε) / 2) * v) := by
    refine Finset.sum_lt_sum (fun y _ ↦ ?_) ⟨y₀, Finset.mem_univ y₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left (hlt y).le (relRowWeight_nonneg hnonneg y)
    · exact mul_lt_mul_of_pos_left (hlt y₀) hy₀
  have hge := Alg.relAdversary_expectedCost_ge F P R hnonneg hsymm hzero hv hcond hε
  rw [← Finset.sum_mul, ← relTotalWeight_eq_sum, mul_comm (relTotalWeight R)] at hsum_lt
  linarith

/-- Worst-case query-bound lower bound from Aaronson's relational adversary method: if
$W_{\mathrm{tot}} > 0$, `Alg` has error probability at most $\varepsilon$ on every $F(y)$, and
every seed tree of `Alg` makes at most $q$ queries on the promise image $\{F(y) \mid y \in \iota\}$,
then $\frac{1 - 2\varepsilon}{2} v \le q$. -/
theorem FinRandDTree.relAdversary_queryBound_ge [Fintype ι]
    (Alg : FinRandDTree I A O) (F : ι → (I → A)) (P : ι → O) (R : ι → ι → ℝ) {v ε : ℝ} {q : ℕ}
    (hnonneg : ∀ y z, 0 ≤ R y z) (hsymm : ∀ y z, R y z = R z y)
    (hzero : ∀ y z, P y = P z → R y z = 0) (hv : 0 < v)
    (hcond : ∀ y z i, 0 < R y z → F y i ≠ F z i →
      v ≤ max (relRatio F R y i) (relRatio F R z i))
    (htot : 0 < relTotalWeight R) (hε : ∀ y, Alg.errorProb (F y) (P y) ≤ ε)
    (hq : Alg.HasQueryBoundOn (fun x ↦ ∃ y, x = F y) q) :
    ((1 - 2 * ε) / 2) * v ≤ (q : ℝ) := by
  obtain ⟨y, hy⟩ :=
    Alg.exists_relAdversary_expectedCost_ge F P R hnonneg hsymm hzero hv hcond htot hε
  exact hy.trans (Alg.expectedCost_le_of_hasQueryBoundOn hq ⟨y, rfl⟩)

end PromiseRelationalAdversary

/-! ### Concrete Non-Vacuity and Separation Checks on 3-Bit Disjunction -/

section OrFinThreeExamples

private theorem exists_finRandDTree_or_fin_three :
    ∃ Alg : FinRandDTree (Fin 3) Bool Bool,
      Alg.HasQueryBoundOn (fun _ ↦ True) 3 ∧
      ¬ Alg.HasQueryBoundOn (fun _ ↦ True) 2 ∧
      ∀ x : Fin 3 → Bool, Alg.errorProb x (x 0 || x 1 || x 2) = 0 := by
  let na : NonadaptiveAlg (Fin 3) Bool Bool :=
    { querySet := Finset.univ
      decide := fun f ↦ f ⟨0, Finset.mem_univ 0⟩ || f ⟨1, Finset.mem_univ 1⟩ ||
        f ⟨2, Finset.mem_univ 2⟩ }
  refine ⟨FinRandDTree.ofDTree na.toDTree, ?_, ?_, ?_⟩
  · intro s x _
    simp [FinRandDTree.ofDTree, na]
  · intro h2
    have hcost := h2 ⟨0, Nat.zero_lt_one⟩ (fun _ ↦ false) trivial
    simp [FinRandDTree.ofDTree, na] at hcost
  · intro x
    refine FinRandDTree.errorProb_ofDTree_eq_zero ?_
    simp [na]

private theorem not_exists_finRandDTree_or_fin_three_queryBound_one :
    ¬ ∃ Alg : FinRandDTree (Fin 3) Bool Bool,
        Alg.HasQueryBoundOn (fun _ ↦ True) 1 ∧
        ∀ x : Fin 3 → Bool, Alg.errorProb x (x 0 || x 1 || x 2) ≤ (1 / 10 : ℝ) := by
  rintro ⟨Alg, hq, herr⟩
  let F : Option (Fin 3) → (Fin 3 → Bool)
    | none => fun _ ↦ false
    | some j => fun i ↦ decide (i = j)
  let P : Option (Fin 3) → Bool := fun y ↦ F y 0 || F y 1 || F y 2
  let R : Option (Fin 3) → Option (Fin 3) → ℝ
    | none, some _ => 1
    | some _, none => 1
    | _, _ => 0
  have hP_none : P none = false := rfl
  have hP_some (j : Fin 3) : P (some j) = true := by
    fin_cases j <;> rfl
  have hrow_none : relRowWeight R none = 3 := by
    rw [relRowWeight_eq_sum, Fintype.sum_option]
    simp [R]
  have hrow_some (j : Fin 3) : relRowWeight R (some j) = 1 := by
    rw [relRowWeight_eq_sum, Fintype.sum_option]
    simp [R]
  have htot : 0 < relTotalWeight R := by
    rw [relTotalWeight_eq_sum, Fintype.sum_option, hrow_none]
    simp_rw [hrow_some]
    norm_num
  have hnonneg : ∀ y z, 0 ≤ R y z := by
    intro y z
    cases y <;> cases z <;> norm_num [R]
  have hsymm : ∀ y z, R y z = R z y := by
    intro y z
    cases y <;> cases z <;> rfl
  have hzero : ∀ y z, P y = P z → R y z = 0 := by
    intro y z hP
    cases y with
    | none =>
      cases z with
      | none => rfl
      | some j =>
        rw [hP_none, hP_some j] at hP
        cases hP
    | some j =>
      cases z with
      | none =>
        rw [hP_some j, hP_none] at hP
        cases hP
      | some k => rfl
  have hdis_none (j : Fin 3) : relDisagreeWeight F R none j = 1 := by
    rw [relDisagreeWeight_eq_sum_ite, Fintype.sum_option]
    simp [F, R]
  have hcond : ∀ y z i, 0 < R y z → F y i ≠ F z i →
      (3 : ℝ) ≤ max (relRatio F R y i) (relRatio F R z i) := by
    intro y z i hpos hne
    cases y with
    | none =>
      cases z with
      | none => norm_num [R] at hpos
      | some j =>
        have hij : i = j := by
          by_contra h
          exact hne (by simp [F, h])
        subst hij
        refine le_trans ?_ (le_max_left _ _)
        rw [relRatio_eq_div, hrow_none, hdis_none i, div_one]
    | some j =>
      cases z with
      | none =>
        have hij : i = j := by
          by_contra h
          exact hne (by simp [F, h])
        subst hij
        refine le_trans ?_ (le_max_right _ _)
        rw [relRatio_eq_div, hrow_none, hdis_none i, div_one]
      | some k => norm_num [R] at hpos
  have hbound :=
    Alg.relAdversary_queryBound_ge F P R hnonneg hsymm hzero (by norm_num : (0 : ℝ) < 3) hcond
      htot (fun y ↦ herr (F y)) (fun s x _ ↦ hq s x trivial)
  norm_num at hbound

end OrFinThreeExamples

end PaperLib.QueryComplexity
