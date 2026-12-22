module

public import PaperLib.Computability.QueryComplexity.DecisionTree
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import PaperLib.Optimization.GameTheory.ZeroSum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relational Decision-Tree Complexity and Yao's Minimax Principle

This module develops deterministic, randomized, and distributional query complexity for general
relations $R \subseteq (I \to A) \times O$ on decision trees `QueryComplexity.DTree`, together with
both directions of Yao's Minimax Principle, coordinate/output reindexing equivalences, simulation
lower-bound transfers, and concrete complexity witnesses:

1. **Relational computation, queried variable sets, and deterministic complexity**:
   `QueryComplexity.DTree.ComputesRel`, path-queried coordinate sets
   `QueryComplexity.DTree.queriedSet` with cardinality bounds (`card_queriedSet_le_cost`,
   `cost_le_depth`, `card_queriedSet_le_depth`) and path-agreement congruence
   `QueryComplexity.DTree.eval_eq_of_eqOn_queriedSet`, complete query trees on finite index sets
   `QueryComplexity.DTree.ofAllQueries`, and deterministic relational query complexity
   `QueryComplexity.DTree.relQueryComplexity`.
2. **Randomized decision trees and randomized relational complexity**:
   `QueryComplexity.RandDTree` (probability mass functions over `DTree I A O` with bounded depth),
   worst-case support depth `QueryComplexity.RandDTree.maxDepth`, deterministic embeddings
   `QueryComplexity.RandDTree.ofDTree`, worst-case error probability
   `QueryComplexity.RandDTree.errorProb`, bounded-error relational computation
   `QueryComplexity.RandDTree.ComputesRelWithError`, and randomized relational query complexity
   `QueryComplexity.RandDTree.relQueryComplexity` with deterministic and cardinality upper bounds
   and error-threshold monotonicity.
3. **Distributional error and Yao's Minimax Principle**:
   distributional error `QueryComplexity.DTree.distError`, distributional relational query
   complexity `QueryComplexity.DTree.distRelQueryComplexity`, the distributional lower-bound
   transfer `QueryComplexity.yao_minimax_lower_bound`, depth-indexed finite tree types
   `QueryComplexity.BoundedDTree`, and the full minimax equivalence
   `QueryComplexity.yao_minimax_iff` derived from von Neumann's saddle-point theorem
   `GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff`.
4. **Reindexing and simulation lower-bound transfer**:
   equivalence invariance `QueryComplexity.DTree.relQueryComplexity_congr` and
   `QueryComplexity.RandDTree.relQueryComplexity_congr` along `I ≃ I'` and `O ≃ O'`, and simulation
   reductions `QueryComplexity.DTree.le_relQueryComplexity_of_simulation` and
   `QueryComplexity.le_relQueryComplexity_of_simulation` under coordinate-or-constant input
   embeddings.
5. **Nontrivial benchmark witnesses**:
   exact zero complexity for constant relations and exact depth-$1$ complexity for the single-bit
   dictator relation `QueryComplexity.dictatorRel` in both deterministic and randomized models.

## Main declarations

- `QueryComplexity.DTree.ComputesRel`, `QueryComplexity.DTree.queriedSet`,
  `QueryComplexity.DTree.eval_eq_of_eqOn_queriedSet`, `QueryComplexity.DTree.ofAllQueries`,
  `QueryComplexity.DTree.relQueryComplexity`,
  `QueryComplexity.DTree.exists_dtree_relQueryComplexity`: relational correctness, queried
  coordinate sets, complete query trees, and deterministic relational query complexity.
- `QueryComplexity.RandDTree`, `QueryComplexity.RandDTree.maxDepth`,
  `QueryComplexity.RandDTree.ofDTree`, `QueryComplexity.RandDTree.errorProb`,
  `QueryComplexity.RandDTree.ComputesRelWithError`, `QueryComplexity.RandDTree.relQueryComplexity`:
  randomized decision trees, support depth, error probability, and randomized relational query
  complexity.
- `QueryComplexity.DTree.distError`, `QueryComplexity.DTree.distRelQueryComplexity`,
  `QueryComplexity.yao_minimax_lower_bound`, `QueryComplexity.BoundedDTree`,
  `QueryComplexity.yao_minimax_iff`: distributional relational complexity and both directions of
  Yao's Minimax Principle.
- `QueryComplexity.DTree.relQueryComplexity_congr`,
  `QueryComplexity.RandDTree.relQueryComplexity_congr`,
  `QueryComplexity.DTree.le_relQueryComplexity_of_simulation`,
  `QueryComplexity.le_relQueryComplexity_of_simulation`: reindexing and simulation lower-bound
  transfers.
- `QueryComplexity.dictatorRel`, `QueryComplexity.relQueryComplexity_const_true`,
  `QueryComplexity.randRelQueryComplexity_const_true`,
  `QueryComplexity.relQueryComplexity_dictatorRel`,
  `QueryComplexity.randRelQueryComplexity_dictatorRel`: exact constant and dictator complexity
  witnesses.

## References

* Ziad Ismaili Alaoui, Nikhil S. Mande, *Hardness of Finding Kings and Strong Kings*,
  arXiv:2504.19386 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal

namespace QueryComplexity

/-! ### Relational Computation, Queried Variable Sets, and Deterministic Complexity -/

section DeterministicRelational

variable {I A O : Type*}

/-- A deterministic decision tree $T$ computes a relation $R \subseteq (I \to A) \times O$ if
$R(x, \mathrm{eval}(T, x))$ holds for every input oracle $x : I \to A$. -/
def DTree.ComputesRel (T : DTree I A O) (R : (I → A) → O → Prop) : Prop :=
  ∀ x : I → A, R x (T.eval x)

/-- Definitional unfolding of `QueryComplexity.DTree.ComputesRel`. -/
lemma DTree.computesRel_def (T : DTree I A O) (R : (I → A) → O → Prop) :
    T.ComputesRel R = ∀ x : I → A, R x (T.eval x) := rfl

/-- Unfolding characterization of `QueryComplexity.DTree.ComputesRel`. -/
@[simp, grind =]
lemma DTree.computesRel_iff (T : DTree I A O) (R : (I → A) → O → Prop) :
    T.ComputesRel R ↔ ∀ x : I → A, R x (T.eval x) := Iff.rfl

/-- Finite set of coordinates in $I$ queried by deterministic decision tree $T$ along the execution
path of input oracle $x : I \to A$. -/
def DTree.queriedSet [DecidableEq I] : DTree I A O → (I → A) → Finset I
  | .leaf _, _ => ∅
  | .node i k, x => insert i ((k (x i)).queriedSet x)

/-- Definitional unfolding of `QueryComplexity.DTree.queriedSet`. -/
lemma DTree.queriedSet_def [DecidableEq I] (T : DTree I A O) (x : I → A) :
    T.queriedSet x =
      match T with
      | .leaf _ => ∅
      | .node i k => insert i ((k (x i)).queriedSet x) := by
  cases T <;> rfl

/-- A leaf node queries no coordinates. -/
@[simp, grind =]
lemma DTree.queriedSet_leaf [DecidableEq I] (o : O) (x : I → A) :
    (DTree.leaf o : DTree I A O).queriedSet x = ∅ := rfl

/-- An internal query node `DTree.node i k` queries `i` together with the coordinates queried by
the chosen continuation `k (x i)`. -/
@[simp, grind =]
lemma DTree.queriedSet_node [DecidableEq I] (i : I) (k : A → DTree I A O) (x : I → A) :
    (DTree.node i k).queriedSet x = insert i ((k (x i)).queriedSet x) := rfl

/-- The number of distinct queried coordinates along any path is at most the path query cost. -/
lemma DTree.card_queriedSet_le_cost [DecidableEq I] (T : DTree I A O) (x : I → A) :
    (T.queriedSet x).card ≤ T.cost x := by
  induction T with
  | leaf o => rw [DTree.queriedSet_leaf, DTree.cost_leaf, Finset.card_empty]
  | node i k ih =>
    rw [DTree.queriedSet_node, DTree.cost_node]
    exact (Finset.card_insert_le i _).trans (by have h := ih (x i); omega)

/-- The path query cost of any deterministic decision tree is at most its worst-case depth. -/
lemma DTree.cost_le_depth [Fintype A] (T : DTree I A O) (x : I → A) :
    T.cost x ≤ T.depth := by
  induction T with
  | leaf o => rw [DTree.cost_leaf, DTree.depth_leaf]
  | node i k ih =>
    rw [DTree.cost_node, DTree.depth_node]
    have hsub : (k (x i)).cost x ≤ Finset.univ.sup fun a ↦ (k a).depth :=
      (ih (x i)).trans (Finset.le_sup (f := fun a ↦ (k a).depth) (Finset.mem_univ (x i)))
    omega

/-- The number of distinct queried coordinates along any path is at most the worst-case depth. -/
lemma DTree.card_queriedSet_le_depth [DecidableEq I] [Fintype A] (T : DTree I A O) (x : I → A) :
    (T.queriedSet x).card ≤ T.depth :=
  (T.card_queriedSet_le_cost x).trans (T.cost_le_depth x)

/-- Path-agreement congruence: if two input oracles $x, y : I \to A$ agree on every coordinate in
`T.queriedSet x`, then $T$ evaluates to the same output on $y$ and $x$. -/
theorem DTree.eval_eq_of_eqOn_queriedSet [DecidableEq I] (T : DTree I A O) {x y : I → A}
    (h : ∀ i ∈ T.queriedSet x, y i = x i) :
    T.eval y = T.eval x := by
  induction T with
  | leaf o => rw [DTree.eval_leaf, DTree.eval_leaf]
  | node i k ih =>
    rw [DTree.queriedSet_node] at h
    have hi : y i = x i := h i (Finset.mem_insert_self i _)
    rw [DTree.eval_node, DTree.eval_node, hi]
    exact ih (x i) fun j hj ↦ h j (Finset.mem_insert_of_mem hj)

/-- Updates a partial assignment `g` outside `i :: rest` with the observed value `a : A` at
coordinate `i`. -/
def DTree.consAssign [DecidableEq I] {i : I} {rest : List I}
    (g : {j : I // j ∉ i :: rest} → A) (a : A) : {j : I // j ∉ rest} → A :=
  fun ⟨j, hj⟩ ↦ if hji : j = i then a else g ⟨j, by simp [hji, hj]⟩

/-- Auxiliary decision tree querying the indices in a list `l : List I` sequentially while
recording observed answers into a partial oracle assignment `g`, and evaluating `f` once all
coordinates have been determined. -/
def DTree.ofListQueries [DecidableEq I] (f : (I → A) → O) :
    (l : List I) → ({i : I // i ∉ l} → A) → DTree I A O
  | [], g => DTree.leaf (f fun i ↦ g ⟨i, List.not_mem_nil⟩)
  | i :: rest, g => DTree.node i fun a ↦ DTree.ofListQueries f rest (DTree.consAssign g a)

/-- Definitional unfolding of `QueryComplexity.DTree.ofListQueries`. -/
lemma DTree.ofListQueries_def [DecidableEq I] (f : (I → A) → O)
    (l : List I) (g : {i : I // i ∉ l} → A) :
    DTree.ofListQueries f l g =
      match l with
      | [] => DTree.leaf (f fun i ↦ g ⟨i, List.not_mem_nil⟩)
      | i :: rest => DTree.node i fun a ↦ DTree.ofListQueries f rest (DTree.consAssign g a) := by
  cases l <;> rfl

/-- Evaluation of `QueryComplexity.DTree.ofListQueries` recovers `f x` whenever the partial
assignment `g` agrees with `x` outside `l`. -/
lemma DTree.eval_ofListQueries [DecidableEq I] (f : (I → A) → O)
    (l : List I) (g : {i : I // i ∉ l} → A) (x : I → A)
    (hg : ∀ j (hj : j ∉ l), g ⟨j, hj⟩ = x j) :
    (DTree.ofListQueries f l g).eval x = f x := by
  induction l with
  | nil =>
    rw [DTree.ofListQueries_def, DTree.eval_leaf]
    congr 1
    exact funext fun i ↦ hg i List.not_mem_nil
  | cons i rest ih =>
    rw [DTree.ofListQueries_def, DTree.eval_node]
    refine ih _ fun j hj ↦ ?_
    dsimp only [DTree.consAssign]
    split_ifs with hji
    · subst hji; rfl
    · exact hg j (by simp [hji, hj])

/-- The worst-case depth of `QueryComplexity.DTree.ofListQueries f l g` is at most `l.length`. -/
lemma DTree.depth_ofListQueries_le [DecidableEq I] [Fintype A] (f : (I → A) → O)
    (l : List I) (g : {i : I // i ∉ l} → A) :
    (DTree.ofListQueries f l g).depth ≤ l.length := by
  induction l with
  | nil => rw [DTree.ofListQueries_def, DTree.depth_leaf, List.length_nil]
  | cons i rest ih =>
    rw [DTree.ofListQueries_def, DTree.depth_node, List.length_cons]
    have hsup : (Finset.univ.sup fun a : A ↦
        (DTree.ofListQueries f rest (DTree.consAssign g a)).depth) ≤ rest.length :=
      Finset.sup_le fun a _ ↦ ih (DTree.consAssign g a)
    omega

/-- Complete deterministic decision tree over a finite index type `I` that queries every index in
`(Finset.univ : Finset I).toList` and evaluates `f : (I → A) → O`. -/
noncomputable def DTree.ofAllQueries [Fintype I] [DecidableEq I]
    (f : (I → A) → O) : DTree I A O :=
  DTree.ofListQueries f (Finset.univ : Finset I).toList
    fun ⟨i, hi⟩ ↦ False.elim (hi (Finset.mem_toList.mpr (Finset.mem_univ i)))

/-- Definitional unfolding of `QueryComplexity.DTree.ofAllQueries`. -/
lemma DTree.ofAllQueries_def [Fintype I] [DecidableEq I] (f : (I → A) → O) :
    DTree.ofAllQueries f =
      DTree.ofListQueries f (Finset.univ : Finset I).toList
        fun ⟨i, hi⟩ ↦ False.elim (hi (Finset.mem_toList.mpr (Finset.mem_univ i))) := rfl

/-- Evaluating `QueryComplexity.DTree.ofAllQueries f` on any input oracle `x : I → A` returns
`f x`. -/
@[simp, grind =]
theorem DTree.eval_ofAllQueries [Fintype I] [DecidableEq I]
    (f : (I → A) → O) (x : I → A) :
    (DTree.ofAllQueries f).eval x = f x :=
  DTree.eval_ofListQueries f _ _ x fun i hi ↦
    False.elim (hi (Finset.mem_toList.mpr (Finset.mem_univ i)))

/-- The worst-case depth of `QueryComplexity.DTree.ofAllQueries f` is at most `Fintype.card I`. -/
theorem DTree.depth_ofAllQueries_le [Fintype I] [DecidableEq I] [Fintype A]
    (f : (I → A) → O) :
    (DTree.ofAllQueries f).depth ≤ Fintype.card I :=
  (DTree.depth_ofListQueries_le f _ _).trans_eq (by rw [Finset.length_toList, Finset.card_univ])

/-- When the answer type `A` is nonempty, `QueryComplexity.DTree.ofAllQueries f` has worst-case
depth equal to `Fintype.card I`. -/
theorem DTree.depth_ofAllQueries [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (f : (I → A) → O) :
    (DTree.ofAllQueries f).depth = Fintype.card I := by
  have aux : ∀ (l : List I) (g : {i : I // i ∉ l} → A),
      (DTree.ofListQueries f l g).depth = l.length := by
    intro l
    induction l with
    | nil => intro g; rw [DTree.ofListQueries_def, DTree.depth_leaf, List.length_nil]
    | cons i rest ih =>
      intro g
      rw [DTree.ofListQueries_def, DTree.depth_node, List.length_cons]
      have hsup : (Finset.univ.sup fun a : A ↦
          (DTree.ofListQueries f rest (DTree.consAssign g a)).depth) = rest.length := by
        simp_rw [ih]
        exact Finset.sup_const Finset.univ_nonempty rest.length
      omega
  rw [DTree.ofAllQueries_def, aux, Finset.length_toList, Finset.card_univ]

/-- Deterministic relational decision-tree query complexity of $R \subseteq (I \to A) \times O$:
the minimum worst-case depth of a deterministic decision tree computing $R$ (with `sInf ∅ = 0` on
$\mathbb{N}$ when no finite-depth tree computes $R$). -/
noncomputable def DTree.relQueryComplexity [Fintype A] (R : (I → A) → O → Prop) : ℕ :=
  sInf {d : ℕ | ∃ T : DTree I A O, T.ComputesRel R ∧ T.depth ≤ d}

/-- Definitional unfolding of `QueryComplexity.DTree.relQueryComplexity`. -/
lemma DTree.relQueryComplexity_def [Fintype A] (R : (I → A) → O → Prop) :
    DTree.relQueryComplexity R =
      sInf {d : ℕ | ∃ T : DTree I A O, T.ComputesRel R ∧ T.depth ≤ d} := rfl

/-- Any deterministic decision tree computing $R$ bounds `DTree.relQueryComplexity R` above by its
worst-case depth. -/
lemma DTree.relQueryComplexity_le_of_computesRel [Fintype A] {R : (I → A) → O → Prop}
    {T : DTree I A O} (hT : T.ComputesRel R) :
    DTree.relQueryComplexity R ≤ T.depth :=
  Nat.sInf_le ⟨T, hT, le_rfl⟩

/-- Any total relation on a finite index type `I` admits a deterministic decision tree computing
it with depth at most `Fintype.card I`. -/
lemma DTree.exists_computesRel_of_total [Fintype I] [Fintype A]
    {R : (I → A) → O → Prop} (hR : ∀ x, ∃ o, R x o) :
    ∃ T : DTree I A O, T.ComputesRel R ∧ T.depth ≤ Fintype.card I := by
  classical
  let f : (I → A) → O := fun x ↦ Classical.choose (hR x)
  refine ⟨DTree.ofAllQueries f, fun x ↦ ?_, DTree.depth_ofAllQueries_le f⟩
  rw [DTree.eval_ofAllQueries]
  exact Classical.choose_spec (hR x)

/-- The deterministic relational query complexity of any total relation on a finite index type `I`
is at most `Fintype.card I`. -/
theorem DTree.relQueryComplexity_le_card [Fintype I] [Fintype A]
    {R : (I → A) → O → Prop} (hR : ∀ x, ∃ o, R x o) :
    DTree.relQueryComplexity R ≤ Fintype.card I := by
  obtain ⟨T, hT, hd⟩ := DTree.exists_computesRel_of_total hR
  exact (DTree.relQueryComplexity_le_of_computesRel hT).trans hd

/-- Whenever some deterministic decision tree computes $R$, there exists an optimal deterministic
decision tree computing $R$ of depth at most `DTree.relQueryComplexity R`. -/
lemma DTree.exists_dtree_relQueryComplexity_of_exists [Fintype A] {R : (I → A) → O → Prop}
    (hex : ∃ T : DTree I A O, T.ComputesRel R) :
    ∃ T : DTree I A O, T.ComputesRel R ∧ T.depth ≤ DTree.relQueryComplexity R := by
  obtain ⟨T₀, hT₀⟩ := hex
  exact Nat.sInf_mem
    (s := {d : ℕ | ∃ T : DTree I A O, T.ComputesRel R ∧ T.depth ≤ d}) ⟨T₀.depth, T₀, hT₀, le_rfl⟩

/-- For any total relation on a finite index type `I`, there exists an optimal deterministic
decision tree computing $R$ of depth at most `DTree.relQueryComplexity R`. -/
theorem DTree.exists_dtree_relQueryComplexity [Finite I] [Fintype A]
    {R : (I → A) → O → Prop} (hR : ∀ x, ∃ o, R x o) :
    ∃ T : DTree I A O, T.ComputesRel R ∧ T.depth ≤ DTree.relQueryComplexity R := by
  cases nonempty_fintype I
  obtain ⟨T₀, hT₀, _⟩ := DTree.exists_computesRel_of_total hR
  exact DTree.exists_dtree_relQueryComplexity_of_exists ⟨T₀, hT₀⟩

end DeterministicRelational

/-! ### Randomized Decision Trees and Randomized Relational Query Complexity -/

section RandomizedRelational

variable {I A O : Type*}

/-- A randomized decision tree is a probability mass function over deterministic decision trees
`DTree I A O` whose support has bounded worst-case depth. -/
@[ext]
structure RandDTree (I A O : Type*) [Fintype A] where
  /-- Probability mass function over deterministic decision trees. -/
  dist : PMF (DTree I A O)
  /-- Upper bound on the worst-case depths of trees in the support. -/
  bddDepth : BddAbove (DTree.depth '' dist.support)

/-- Worst-case depth of a randomized decision tree: the supremum of `DTree.depth` over all trees
in the support of `A_tree.dist`. -/
noncomputable def RandDTree.maxDepth [Fintype A] (A_tree : RandDTree I A O) : ℕ :=
  sSup (DTree.depth '' A_tree.dist.support)

/-- Definitional unfolding of `QueryComplexity.RandDTree.maxDepth`. -/
lemma RandDTree.maxDepth_def [Fintype A] (A_tree : RandDTree I A O) :
    A_tree.maxDepth = sSup (DTree.depth '' A_tree.dist.support) := rfl

/-- Characterization of `RandDTree.maxDepth ≤ k`: every tree in the support has depth at most
`k`. -/
@[simp, grind =]
lemma RandDTree.maxDepth_le_iff [Fintype A] (A_tree : RandDTree I A O) {k : ℕ} :
    A_tree.maxDepth ≤ k ↔ ∀ T ∈ A_tree.dist.support, T.depth ≤ k := by
  rw [RandDTree.maxDepth_def,
    csSup_le_iff A_tree.bddDepth (A_tree.dist.support_nonempty.image DTree.depth)]
  simp

/-- Embeds a deterministic decision tree $T$ as a point-mass randomized decision tree. -/
noncomputable def RandDTree.ofDTree [Fintype A] (T : DTree I A O) : RandDTree I A O where
  dist := PMF.pure T
  bddDepth := ⟨T.depth, by rintro _ ⟨T', hT', rfl⟩; rw [PMF.support_pure] at hT'; simp_all⟩

/-- Underlying distribution of `QueryComplexity.RandDTree.ofDTree`. -/
@[simp, grind =]
lemma RandDTree.dist_ofDTree [Fintype A] (T : DTree I A O) :
    (RandDTree.ofDTree T).dist = PMF.pure T := rfl

/-- The maximum depth of `RandDTree.ofDTree T` equals `T.depth`. -/
@[simp, grind =]
lemma RandDTree.maxDepth_ofDTree [Fintype A] (T : DTree I A O) :
    (RandDTree.ofDTree T).maxDepth = T.depth := by
  apply le_antisymm
  · rw [RandDTree.maxDepth_le_iff]
    intro T' hT'
    rw [RandDTree.dist_ofDTree, PMF.support_pure, Set.mem_singleton_iff] at hT'
    rw [hT']
  · rw [RandDTree.maxDepth_def]
    exact le_csSup (RandDTree.ofDTree T).bddDepth ⟨T, by simp, rfl⟩

/-- Error probability of a randomized decision tree `A_tree` on input oracle $x : I \to A$ with
respect to relation $R \subseteq (I \to A) \times O$. -/
noncomputable def RandDTree.errorProb [Fintype A] (A_tree : RandDTree I A O)
    (R : (I → A) → O → Prop) (x : I → A) : ℝ :=
  (A_tree.dist.toOuterMeasure {T : DTree I A O | ¬ R x (T.eval x)}).toReal

/-- Definitional unfolding of `QueryComplexity.RandDTree.errorProb`. -/
lemma RandDTree.errorProb_def [Fintype A] (A_tree : RandDTree I A O)
    (R : (I → A) → O → Prop) (x : I → A) :
    A_tree.errorProb R x =
      (A_tree.dist.toOuterMeasure {T : DTree I A O | ¬ R x (T.eval x)}).toReal := rfl

/-- The error probability `RandDTree.errorProb` is always non-negative. -/
lemma RandDTree.errorProb_nonneg [Fintype A] (A_tree : RandDTree I A O)
    (R : (I → A) → O → Prop) (x : I → A) :
    0 ≤ A_tree.errorProb R x :=
  ENNReal.toReal_nonneg

private lemma pmf_outerMeasure_lt_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s < ⊤ := by
  have huniv : p.toOuterMeasure Set.univ = 1 :=
    (p.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  have hle : p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ :=
    p.toOuterMeasure.mono (Set.subset_univ _)
  rw [huniv] at hle
  exact lt_of_le_of_lt hle ENNReal.one_lt_top

/-- The error probability `RandDTree.errorProb` is at most $1$. -/
lemma RandDTree.errorProb_le_one [Fintype A] (A_tree : RandDTree I A O)
    (R : (I → A) → O → Prop) (x : I → A) :
    A_tree.errorProb R x ≤ 1 := by
  rw [RandDTree.errorProb_def]
  have huniv : A_tree.dist.toOuterMeasure Set.univ = 1 :=
    (A_tree.dist.toOuterMeasure_apply_eq_one_iff Set.univ).mpr (Set.subset_univ _)
  have hle : A_tree.dist.toOuterMeasure {T : DTree I A O | ¬ R x (T.eval x)} ≤ 1 :=
    huniv ▸ A_tree.dist.toOuterMeasure.mono (Set.subset_univ _)
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one

/-- Error probability of a deterministic point-mass tree `RandDTree.ofDTree T` on input `x`. -/
@[simp, grind =]
lemma RandDTree.errorProb_ofDTree [Fintype A] (T : DTree I A O)
    (R : (I → A) → O → Prop) (x : I → A) [Decidable (R x (T.eval x))] :
    (RandDTree.ofDTree T).errorProb R x = if R x (T.eval x) then 0 else 1 := by
  rw [RandDTree.errorProb_def, RandDTree.dist_ofDTree, PMF.toOuterMeasure_pure_apply]
  simp only [Set.mem_ofPred_eq]
  by_cases h : R x (T.eval x) <;> simp [h]

/-- A randomized decision tree `A_tree` computes relation $R$ with error at most $\varepsilon$ if
its error probability is at most $\varepsilon$ on every input oracle $x : I \to A$. -/
def RandDTree.ComputesRelWithError [Fintype A] (A_tree : RandDTree I A O)
    (ε : ℝ) (R : (I → A) → O → Prop) : Prop :=
  ∀ x : I → A, A_tree.errorProb R x ≤ ε

/-- Definitional unfolding of `QueryComplexity.RandDTree.ComputesRelWithError`. -/
lemma RandDTree.computesRelWithError_def [Fintype A] (A_tree : RandDTree I A O)
    (ε : ℝ) (R : (I → A) → O → Prop) :
    A_tree.ComputesRelWithError ε R = ∀ x : I → A, A_tree.errorProb R x ≤ ε := rfl

/-- Unfolding characterization of `QueryComplexity.RandDTree.ComputesRelWithError`. -/
@[simp, grind =]
lemma RandDTree.computesRelWithError_iff [Fintype A] (A_tree : RandDTree I A O)
    (ε : ℝ) (R : (I → A) → O → Prop) :
    A_tree.ComputesRelWithError ε R ↔ ∀ x : I → A, A_tree.errorProb R x ≤ ε := Iff.rfl

/-- Any deterministic decision tree computing $R$ yields a randomized decision tree computing $R$
with error at most $\varepsilon$ for any $\varepsilon \ge 0$. -/
lemma RandDTree.computesRelWithError_ofDTree [Fintype A] {ε : ℝ} (hε : 0 ≤ ε)
    {R : (I → A) → O → Prop} {T : DTree I A O} (hT : T.ComputesRel R) :
    (RandDTree.ofDTree T).ComputesRelWithError ε R := by
  classical
  intro x
  rw [RandDTree.errorProb_ofDTree]
  split_ifs with hx
  · exact hε
  · exact False.elim (hx (hT x))

/-- $\varepsilon$-error randomized relational decision-tree query complexity of $R$: the minimum
worst-case depth of a randomized decision tree computing $R$ with error at most $\varepsilon$
(with `sInf ∅ = 0` on $\mathbb{N}$). -/
noncomputable def RandDTree.relQueryComplexity [Fintype A]
    (ε : ℝ) (R : (I → A) → O → Prop) : ℕ :=
  sInf {d : ℕ | ∃ A_tree : RandDTree I A O,
    A_tree.ComputesRelWithError ε R ∧ A_tree.maxDepth ≤ d}

/-- Definitional unfolding of `QueryComplexity.RandDTree.relQueryComplexity`. -/
lemma RandDTree.relQueryComplexity_def [Fintype A] (ε : ℝ) (R : (I → A) → O → Prop) :
    RandDTree.relQueryComplexity ε R =
      sInf {d : ℕ | ∃ A_tree : RandDTree I A O,
        A_tree.ComputesRelWithError ε R ∧ A_tree.maxDepth ≤ d} := rfl

/-- Any randomized decision tree computing $R$ with error at most $\varepsilon$ bounds
`RandDTree.relQueryComplexity ε R` above by its maximum depth. -/
lemma RandDTree.relQueryComplexity_le_of_computesRelWithError [Fintype A]
    {ε : ℝ} {R : (I → A) → O → Prop} {A_tree : RandDTree I A O}
    (hA : A_tree.ComputesRelWithError ε R) :
    RandDTree.relQueryComplexity ε R ≤ A_tree.maxDepth :=
  Nat.sInf_le ⟨A_tree, hA, le_rfl⟩

/-- Whenever some deterministic decision tree computes $R$, the $\varepsilon$-error randomized
query complexity ($\varepsilon \ge 0$) is at most the deterministic query complexity. -/
lemma RandDTree.relQueryComplexity_le_det_of_exists [Fintype A] {ε : ℝ} (hε : 0 ≤ ε)
    {R : (I → A) → O → Prop} (hex : ∃ T : DTree I A O, T.ComputesRel R) :
    RandDTree.relQueryComplexity ε R ≤ DTree.relQueryComplexity R := by
  obtain ⟨T, hT, hd⟩ := DTree.exists_dtree_relQueryComplexity_of_exists hex
  calc
    RandDTree.relQueryComplexity ε R ≤ (RandDTree.ofDTree T).maxDepth :=
      RandDTree.relQueryComplexity_le_of_computesRelWithError
        (RandDTree.computesRelWithError_ofDTree hε hT)
    _ = T.depth := RandDTree.maxDepth_ofDTree T
    _ ≤ DTree.relQueryComplexity R := hd

/-- For any total relation on a finite index type `I` and $\varepsilon \ge 0$, the randomized
relational query complexity is at most the deterministic relational query complexity. -/
theorem RandDTree.relQueryComplexity_le_det [Finite I] [Fintype A] {ε : ℝ} (hε : 0 ≤ ε)
    {R : (I → A) → O → Prop} (hR : ∀ x, ∃ o, R x o) :
    RandDTree.relQueryComplexity ε R ≤ DTree.relQueryComplexity R := by
  cases nonempty_fintype I
  obtain ⟨T, hT, _⟩ := DTree.exists_computesRel_of_total hR
  exact RandDTree.relQueryComplexity_le_det_of_exists hε ⟨T, hT⟩

/-- For any total relation on a finite index type `I` and $\varepsilon \ge 0$, the randomized
relational query complexity is at most `Fintype.card I`. -/
theorem RandDTree.relQueryComplexity_le_card [Fintype I] [Fintype A]
    {ε : ℝ} (hε : 0 ≤ ε) {R : (I → A) → O → Prop} (hR : ∀ x, ∃ o, R x o) :
    RandDTree.relQueryComplexity ε R ≤ Fintype.card I :=
  (RandDTree.relQueryComplexity_le_det hε hR).trans (DTree.relQueryComplexity_le_card hR)

/-- Monotonicity of `RandDTree.relQueryComplexity` in the error threshold $\varepsilon$ whenever a
randomized tree achieves error $\varepsilon_1$. -/
lemma RandDTree.relQueryComplexity_mono_eps_of_exists [Fintype A] {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    {R : (I → A) → O → Prop}
    (hex : ∃ A_tree : RandDTree I A O, A_tree.ComputesRelWithError ε₁ R) :
    RandDTree.relQueryComplexity ε₂ R ≤ RandDTree.relQueryComplexity ε₁ R := by
  obtain ⟨A₀, hA₀⟩ := hex
  refine csInf_le_csInf (OrderBot.bddBelow _) ⟨A₀.maxDepth, A₀, hA₀, le_rfl⟩ ?_
  rintro d ⟨A_tree, hA, hd⟩
  exact ⟨A_tree, fun x ↦ (hA x).trans hε, hd⟩

/-- Monotonicity of `RandDTree.relQueryComplexity` in the error threshold $0 \le \varepsilon_1 \le
\varepsilon_2$ for any total relation on a finite index type `I`. -/
theorem RandDTree.relQueryComplexity_mono_eps [Finite I] [Fintype A] {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (hε : ε₁ ≤ ε₂) {R : (I → A) → O → Prop} (hR : ∀ x, ∃ o, R x o) :
    RandDTree.relQueryComplexity ε₂ R ≤ RandDTree.relQueryComplexity ε₁ R := by
  cases nonempty_fintype I
  obtain ⟨T, hT, _⟩ := DTree.exists_computesRel_of_total hR
  exact RandDTree.relQueryComplexity_mono_eps_of_exists hε
    ⟨RandDTree.ofDTree T, RandDTree.computesRelWithError_ofDTree hε₁ hT⟩

end RandomizedRelational

/-! ### Distributional Error and Yao's Minimax Principle -/

section YaoMinimaxRelational

/-- Distributional error of deterministic decision tree $T$ on relation $R$ under input weight
function $\mu : (I \to A) \to \mathbb{R}$. -/
noncomputable def DTree.distError {I A O : Type*} [Fintype I] [Fintype A] (T : DTree I A O)
    (μ : (I → A) → ℝ) (R : (I → A) → O → Prop) : ℝ := by
  classical exact ∑ x : I → A, if R x (T.eval x) then 0 else μ x

/-- Definitional unfolding of `QueryComplexity.DTree.distError`. -/
lemma DTree.distError_def {I A O : Type*} [Fintype I] [Fintype A] (T : DTree I A O)
    (μ : (I → A) → ℝ) (R : (I → A) → O → Prop) :
    T.distError μ R =
      by classical exact ∑ x : I → A, if R x (T.eval x) then 0 else μ x := rfl

/-- Expression for `QueryComplexity.DTree.distError` with an explicit `Fintype (I → A)` and
decidability instance. -/
lemma DTree.distError_eq_sum_ite {I A O : Type*} [Fintype I] [Fintype A] [Fintype (I → A)]
    (T : DTree I A O) (μ : (I → A) → ℝ) (R : (I → A) → O → Prop)
    [DecidablePred (fun x ↦ R x (T.eval x))] :
    T.distError μ R = ∑ x : I → A, if R x (T.eval x) then 0 else μ x := by
  rw [DTree.distError_def]
  exact Finset.sum_congr
    (congr_arg (@Finset.univ (I → A)) (Subsingleton.elim _ _))
    fun x _ ↦ by split_ifs <;> rfl

/-- Distributional error is non-negative under any non-negative input weight vector. -/
lemma DTree.distError_nonneg {I A O : Type*} [Fintype I] [Fintype A] (T : DTree I A O)
    {μ : (I → A) → ℝ} (hμ : ∀ x, 0 ≤ μ x) (R : (I → A) → O → Prop) :
    0 ≤ T.distError μ R := by
  classical
  rw [DTree.distError_eq_sum_ite]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hμ x

/-- Distributional error under any probability weight vector is at most $1$. -/
lemma DTree.distError_le_one {I A O : Type*} [Fintype I] [Fintype A] [Fintype (I → A)]
    (T : DTree I A O) {μ : (I → A) → ℝ} (hμ : IsProbVec μ) (R : (I → A) → O → Prop) :
    T.distError μ R ≤ 1 := by
  classical
  rw [DTree.distError_eq_sum_ite, ← hμ.sum_eq_one]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  split_ifs
  · exact hμ.nonneg x
  · exact le_rfl

/-- Any deterministic decision tree computing $R$ has distributional error $0$. -/
lemma DTree.distError_of_computesRel {I A O : Type*} [Fintype I] [Fintype A] {T : DTree I A O}
    {R : (I → A) → O → Prop} (hT : T.ComputesRel R) (μ : (I → A) → ℝ) :
    T.distError μ R = 0 := by
  classical
  rw [DTree.distError_eq_sum_ite]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  split_ifs with hx
  · rfl
  · exact False.elim (hx (hT x))

/-- $\varepsilon$-error distributional relational query complexity of $R$ under $\mu$: the minimum
worst-case depth of a deterministic decision tree with distributional error at most $\varepsilon$
(with `sInf ∅ = 0` on $\mathbb{N}$). -/
noncomputable def DTree.distRelQueryComplexity {I A O : Type*} [Fintype I] [Fintype A]
    (ε : ℝ) (μ : (I → A) → ℝ) (R : (I → A) → O → Prop) : ℕ :=
  sInf {d : ℕ | ∃ T : DTree I A O, T.distError μ R ≤ ε ∧ T.depth ≤ d}

/-- Definitional unfolding of `QueryComplexity.DTree.distRelQueryComplexity`. -/
lemma DTree.distRelQueryComplexity_def {I A O : Type*} [Fintype I] [Fintype A]
    (ε : ℝ) (μ : (I → A) → ℝ) (R : (I → A) → O → Prop) :
    DTree.distRelQueryComplexity ε μ R =
      sInf {d : ℕ | ∃ T : DTree I A O, T.distError μ R ≤ ε ∧ T.depth ≤ d} := rfl

/-- Any deterministic decision tree achieving distributional error at most $\varepsilon$ bounds
`DTree.distRelQueryComplexity ε μ R` above by its worst-case depth. -/
lemma DTree.distRelQueryComplexity_le_of_distError {I A O : Type*} [Fintype I] [Fintype A]
    {ε : ℝ} {μ : (I → A) → ℝ} {R : (I → A) → O → Prop} {T : DTree I A O}
    (hT : T.distError μ R ≤ ε) :
    DTree.distRelQueryComplexity ε μ R ≤ T.depth :=
  Nat.sInf_le ⟨T, hT, le_rfl⟩

private lemma errorProb_eq_tsum_toReal {I A O : Type*} [Fintype A] (A_tree : RandDTree I A O)
    (R : (I → A) → O → Prop) (x : I → A) [DecidablePred fun T : DTree I A O ↦ R x (T.eval x)] :
    A_tree.errorProb R x =
      ∑' T : DTree I A O, (A_tree.dist T).toReal * if R x (T.eval x) then 0 else 1 := by
  rw [RandDTree.errorProb_def, PMF.toOuterMeasure_apply,
    ENNReal.tsum_toReal_eq fun T ↦ ne_of_lt (lt_of_le_of_lt
      (Set.indicator_apply_le fun _ ↦ le_rfl) (A_tree.dist.apply_lt_top T))]
  refine tsum_congr fun T ↦ ?_
  by_cases h : R x (T.eval x) <;> simp [Set.mem_ofPred_eq, h]

private lemma sum_mul_errorProb_eq_tsum_distError {I A O : Type*} [Fintype I] [Fintype A]
    [Fintype (I → A)] (A_tree : RandDTree I A O) (μ : (I → A) → ℝ) (R : (I → A) → O → Prop) :
    ∑ x : I → A, μ x * A_tree.errorProb R x =
      ∑' T : DTree I A O, (A_tree.dist T).toReal * T.distError μ R := by
  classical
  let p : DTree I A O → ℝ := fun T ↦ (A_tree.dist T).toReal
  let err : DTree I A O → (I → A) → ℝ := fun T x ↦ if R x (T.eval x) then 0 else 1
  have hp_sum : Summable p := ENNReal.summable_toReal A_tree.dist.tsum_coe_ne_top
  have herr_sum : ∀ x : I → A, Summable fun T ↦ p T * err T x := by
    intro x
    refine Summable.of_nonneg_of_le (fun T ↦ ?_) (fun T ↦ ?_) hp_sum
    · dsimp [p, err]; split_ifs <;> positivity
    · dsimp [p, err]; split_ifs <;> simp
  calc
    ∑ x : I → A, μ x * A_tree.errorProb R x
      = ∑ x : I → A, μ x * ∑' T : DTree I A O, p T * err T x :=
          Finset.sum_congr rfl fun x _ ↦ by rw [errorProb_eq_tsum_toReal A_tree R x]
    _ = ∑ x : I → A, ∑' T : DTree I A O, μ x * (p T * err T x) :=
          Finset.sum_congr rfl fun x _ ↦ ((herr_sum x).tsum_mul_left (μ x)).symm
    _ = ∑' T : DTree I A O, ∑ x : I → A, μ x * (p T * err T x) :=
          (Summable.tsum_finsetSum fun x _ ↦ (herr_sum x).mul_left (μ x)).symm
    _ = ∑' T : DTree I A O, p T * T.distError μ R := by
          refine tsum_congr fun T ↦ ?_
          rw [DTree.distError_eq_sum_ite, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp [err]; split_ifs <;> ring

/-- **Yao's Minimax Principle (distributional lower-bound direction)**: if $\mu$ is a probability
distribution on $I \to A$ such that every deterministic decision tree of depth $< k$ incurs
distributional error $> \varepsilon$ on $R$, and some randomized decision tree achieves error
$\le \varepsilon$ on $R$, then every $\varepsilon$-error randomized decision tree has worst-case
depth $\ge k$. -/
theorem yao_minimax_lower_bound {I A O : Type*} [Fintype I] [Fintype A] [Fintype (I → A)]
    {ε : ℝ} {R : (I → A) → O → Prop} {μ : (I → A) → ℝ} (hμ : IsProbVec μ) {k : ℕ}
    (hk : ∀ T : DTree I A O, T.depth < k → ε < T.distError μ R)
    (hex : ∃ A_tree : RandDTree I A O, A_tree.ComputesRelWithError ε R) :
    k ≤ RandDTree.relQueryComplexity ε R := by
  obtain ⟨A₀, hA₀⟩ := hex
  rw [RandDTree.relQueryComplexity_def]
  refine le_csInf ⟨A₀.maxDepth, A₀, hA₀, le_rfl⟩ ?_
  rintro d ⟨B_tree, hB_err, hB_depth⟩
  by_contra! hdk
  let p : DTree I A O → ℝ := fun T ↦ (B_tree.dist T).toReal
  have hp_nonneg : ∀ T : DTree I A O, 0 ≤ p T := fun _ ↦ ENNReal.toReal_nonneg
  have hp_sum : Summable p := ENNReal.summable_toReal B_tree.dist.tsum_coe_ne_top
  have hp_tsum : ∑' T : DTree I A O, p T = 1 := by
    rw [← ENNReal.tsum_toReal_eq B_tree.dist.apply_ne_top, B_tree.dist.tsum_coe,
      ENNReal.toReal_one]
  have hdist_sum : Summable fun T : DTree I A O ↦ p T * T.distError μ R :=
    Summable.of_nonneg_of_le
      (fun T ↦ mul_nonneg (hp_nonneg T) (T.distError_nonneg hμ.nonneg R))
      (fun T ↦ (mul_le_mul_of_nonneg_left (T.distError_le_one hμ R) (hp_nonneg T)).trans_eq
        (mul_one _)) hp_sum
  obtain ⟨T₀, hT₀⟩ := B_tree.dist.support_nonempty
  have hp₀_pos : 0 < p T₀ :=
    ENNReal.toReal_pos ((B_tree.dist.mem_support_iff T₀).mp hT₀) (B_tree.dist.apply_ne_top T₀)
  have hT₀_lt : p T₀ * ε < p T₀ * T₀.distError μ R :=
    mul_lt_mul_of_pos_left
      (hk T₀ (((B_tree.maxDepth_le_iff.mp hB_depth) T₀ hT₀).trans_lt hdk)) hp₀_pos
  have hle_pt : ∀ T : DTree I A O, p T * ε ≤ p T * T.distError μ R := by
    intro T
    by_cases hT : T ∈ B_tree.dist.support
    · exact mul_le_mul_of_nonneg_left
        (hk T (((B_tree.maxDepth_le_iff.mp hB_depth) T hT).trans_lt hdk)).le (hp_nonneg T)
    · have hp0 : p T = 0 := by simp [p, (B_tree.dist.apply_eq_zero_iff T).mpr hT]
      simp [hp0]
  have hlt_tsum : (∑' T : DTree I A O, p T * ε) < ∑' T : DTree I A O, p T * T.distError μ R :=
    Summable.tsum_lt_tsum hle_pt hT₀_lt (hp_sum.mul_right ε) hdist_sum
  have htsum_eps : (∑' T : DTree I A O, p T * ε) = ε := by
    rw [hp_sum.tsum_mul_right, hp_tsum, one_mul]
  have hsum_le : (∑ x : I → A, μ x * B_tree.errorProb R x) ≤ ε := by
    calc
      ∑ x : I → A, μ x * B_tree.errorProb R x
        ≤ ∑ x : I → A, μ x * ε :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hB_err x) (hμ.nonneg x)
      _ = (∑ x : I → A, μ x) * ε := (Finset.sum_mul _ _ _).symm
      _ = ε := by rw [hμ.sum_eq_one, one_mul]
  rw [htsum_eps, ← sum_mul_errorProb_eq_tsum_distError] at hlt_tsum
  exact lt_irrefl ε (hlt_tsum.trans_le hsum_le)

/-- Depth-indexed deterministic decision tree of worst-case depth at most `d`. -/
inductive BoundedDTree (I A O : Type*) : ℕ → Type _ where
  /-- Leaf node at any depth budget `d`, returning `o : O`. -/
  | leaf {d : ℕ} (o : O) : BoundedDTree I A O d
  /-- Internal query node at depth budget `d + 1`, querying `i : I` with depth-`d` subtrees. -/
  | node {d : ℕ} (i : I) (k : A → BoundedDTree I A O d) : BoundedDTree I A O (d + 1)

/-- Embeds a depth-bounded decision tree `BoundedDTree I A O d` into `DTree I A O`. -/
def BoundedDTree.toDTree {I A O : Type*} {d : ℕ} : BoundedDTree I A O d → DTree I A O
  | .leaf o => DTree.leaf o
  | .node i k => DTree.node i fun a ↦ (k a).toDTree

/-- Embedding a leaf `BoundedDTree.leaf o` yields `DTree.leaf o`. -/
@[simp, grind =]
lemma BoundedDTree.toDTree_leaf {I A O : Type*} {d : ℕ} (o : O) :
    (BoundedDTree.leaf (I := I) (A := A) (d := d) o).toDTree = DTree.leaf o := rfl

/-- Embedding an internal node `BoundedDTree.node i k` yields
`DTree.node i (fun a ↦ (k a).toDTree)`. -/
@[simp, grind =]
lemma BoundedDTree.toDTree_node {I A O : Type*} {d : ℕ} (i : I)
    (k : A → BoundedDTree I A O d) :
    (BoundedDTree.node i k).toDTree = DTree.node i fun a ↦ (k a).toDTree := rfl

/-- Every `t : BoundedDTree I A O d` embeds into a deterministic decision tree of depth `≤ d`. -/
lemma BoundedDTree.depth_toDTree_le {I A O : Type*} [Fintype A] {d : ℕ}
    (t : BoundedDTree I A O d) :
    t.toDTree.depth ≤ d := by
  induction t with
  | leaf o => rw [BoundedDTree.toDTree_leaf, DTree.depth_leaf]; exact Nat.zero_le _
  | node i k ih =>
    rw [BoundedDTree.toDTree_node, DTree.depth_node]
    have hsup : (Finset.univ.sup fun a ↦ (k a).toDTree.depth) ≤ _ :=
      Finset.sup_le fun a _ ↦ ih a
    omega

/-- Lifts any deterministic decision tree `T` with `T.depth ≤ d` into `BoundedDTree I A O d`. -/
def DTree.toBoundedDTree {I A O : Type*} [Fintype A] :
    (T : DTree I A O) → (d : ℕ) → T.depth ≤ d → BoundedDTree I A O d
  | .leaf o, _, _ => BoundedDTree.leaf o
  | .node i k, 0, h => by rw [DTree.depth_node] at h; omega
  | .node i k, d + 1, h =>
      BoundedDTree.node i fun a ↦
        (k a).toBoundedDTree d (by
          rw [DTree.depth_node] at h
          have ha : (k a).depth ≤ Finset.univ.sup fun b ↦ (k b).depth :=
            Finset.le_sup (f := fun b ↦ (k b).depth) (Finset.mem_univ a)
          omega)

/-- Lifting `T` to `BoundedDTree I A O d` and embedding back recovers `T`. -/
@[simp, grind =]
lemma DTree.toDTree_toBoundedDTree {I A O : Type*} [Fintype A] (T : DTree I A O)
    (d : ℕ) (h : T.depth ≤ d) :
    (T.toBoundedDTree d h).toDTree = T := by
  induction T generalizing d with
  | leaf o => rfl
  | node i k ih =>
    cases d with
    | zero => rw [DTree.depth_node] at h; omega
    | succ d =>
      simp only [DTree.toBoundedDTree, BoundedDTree.toDTree_node]
      congr 1
      exact funext fun a ↦ ih a d _

/-- Equivalence between depth-`0` bounded decision trees and leaf outputs `O`. -/
def BoundedDTree.zeroEquiv (I A O : Type*) : BoundedDTree I A O 0 ≃ O where
  toFun := fun | .leaf o => o
  invFun := BoundedDTree.leaf
  left_inv := fun | .leaf _ => rfl
  right_inv _ := rfl

/-- Equivalence decomposing depth-`(d + 1)` bounded decision trees into leaves and internal
nodes. -/
def BoundedDTree.succEquiv (I A O : Type*) (d : ℕ) :
    BoundedDTree I A O (d + 1) ≃ O ⊕ (I × (A → BoundedDTree I A O d)) where
  toFun := fun
    | .leaf o => Sum.inl o
    | .node i k => Sum.inr (i, k)
  invFun := fun
    | Sum.inl o => BoundedDTree.leaf o
    | Sum.inr (i, k) => BoundedDTree.node i k
  left_inv := fun
    | .leaf _ => rfl
    | .node _ _ => rfl
  right_inv := fun
    | Sum.inl _ => rfl
    | Sum.inr (_, _) => rfl

noncomputable instance BoundedDTree.instFintype (I A O : Type*) [Fintype I] [Fintype A]
    [Fintype O] : (d : ℕ) → Fintype (BoundedDTree I A O d)
  | 0 => Fintype.ofEquiv O (BoundedDTree.zeroEquiv I A O).symm
  | d + 1 =>
      have : Fintype (BoundedDTree I A O d) := BoundedDTree.instFintype I A O d
      have := Classical.decEq A
      Fintype.ofEquiv (O ⊕ (I × (A → BoundedDTree I A O d)))
        (BoundedDTree.succEquiv I A O d).symm

instance BoundedDTree.instNonempty (I A O : Type*) [Nonempty O] (d : ℕ) :
    Nonempty (BoundedDTree I A O d) :=
  ⟨BoundedDTree.leaf (Classical.arbitrary O)⟩

private noncomputable def pmfOfSimplex {α : Type*} [Fintype α]
    (p : Convexity.StdSimplex ℝ α) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (p.weights a))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ p.weights_nonneg a), p.total_of_fintype,
        ENNReal.ofReal_one])

private noncomputable def randDTreeOfSimplex {I A O : Type*} [Fintype I] [Fintype A] [Fintype O]
    {d : ℕ} (p : Convexity.StdSimplex ℝ (BoundedDTree I A O d)) : RandDTree I A O where
  dist := (pmfOfSimplex p).map BoundedDTree.toDTree
  bddDepth := by
    refine ⟨d, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    rw [PMF.support_map] at hT
    rcases hT with ⟨t, _, rfl⟩
    exact t.depth_toDTree_le

private lemma maxDepth_randDTreeOfSimplex_le {I A O : Type*} [Fintype I] [Fintype A] [Fintype O]
    {d : ℕ} (p : Convexity.StdSimplex ℝ (BoundedDTree I A O d)) :
    (randDTreeOfSimplex p).maxDepth ≤ d := by
  rw [RandDTree.maxDepth_le_iff]
  intro T hT
  dsimp only [randDTreeOfSimplex] at hT
  rw [PMF.support_map] at hT
  rcases hT with ⟨t, _, rfl⟩
  exact t.depth_toDTree_le

private lemma errorProb_randDTreeOfSimplex_eq {I A O : Type*} [Fintype I] [Fintype A] [Fintype O]
    {d : ℕ} (p : Convexity.StdSimplex ℝ (BoundedDTree I A O d))
    (R : (I → A) → O → Prop) (x : I → A)
    [DecidablePred fun t : BoundedDTree I A O d ↦ R x (t.toDTree.eval x)] :
    (randDTreeOfSimplex p).errorProb R x =
      ∑ t : BoundedDTree I A O d, p.weights t * (if R x (t.toDTree.eval x) then 0 else 1) := by
  let S : Set (DTree I A O) := {T : DTree I A O | ¬ R x (T.eval x)}
  have houter : (randDTreeOfSimplex p).dist.toOuterMeasure S =
      ∑ t : BoundedDTree I A O d,
        ENNReal.ofReal (p.weights t * (if R x (t.toDTree.eval x) then 0 else 1)) := by
    dsimp only [randDTreeOfSimplex, pmfOfSimplex]
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_ofFintype_apply,
      tsum_eq_sum (s := Finset.univ) fun _ h ↦ False.elim (h (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h : R x (t.toDTree.eval x) <;> simp [S, Set.mem_ofPred_eq, h]
  have hnonneg : ∀ t : BoundedDTree I A O d,
      0 ≤ p.weights t * (if R x (t.toDTree.eval x) then 0 else 1) := by
    intro t
    split_ifs
    · simp
    · simp [p.weights_nonneg t]
  rw [RandDTree.errorProb_def]
  change ((randDTreeOfSimplex p).dist.toOuterMeasure S).toReal = _
  rw [houter, ← ENNReal.ofReal_sum_of_nonneg (fun t _ ↦ hnonneg t),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun t _ ↦ hnonneg t)]

/-- **Yao's Minimax Principle (full equivalence)**: on finite index, answer, and output types
with `O` and `I → A` nonempty, for any total relation $R \subseteq (I \to A) \times O$ and
$\varepsilon \ge 0$, the randomized $\varepsilon$-error query complexity of $R$ is at least $k$ if
and only if there exists a probability distribution $\mu$ on $I \to A$ under which the
distributional $\varepsilon$-error query complexity of $R$ is at least $k$. -/
theorem yao_minimax_iff {I A O : Type*} [Fintype I] [Fintype A] [Finite O] [Fintype (I → A)]
    [Nonempty O] [Nonempty (I → A)] {ε : ℝ} (hε : 0 ≤ ε)
    {R : (I → A) → O → Prop} (hR : ∀ x, ∃ o, R x o) (k : ℕ) :
    k ≤ RandDTree.relQueryComplexity ε R ↔
      ∃ μ : (I → A) → ℝ, IsProbVec μ ∧ k ≤ DTree.distRelQueryComplexity ε μ R := by
  cases nonempty_fintype O
  classical
  have hex_det : ∃ T : DTree I A O, T.ComputesRel R := by
    obtain ⟨T, hT, _⟩ := DTree.exists_computesRel_of_total hR
    exact ⟨T, hT⟩
  constructor
  · intro hk_rand
    cases k with
    | zero => exact ⟨fun _ ↦ (Fintype.card (I → A) : ℝ)⁻¹, isProbVec_unif, Nat.zero_le _⟩
    | succ d =>
      let errMat : BoundedDTree I A O d → (I → A) → ℝ :=
        fun t x ↦ if R x (t.toDTree.eval x) then 0 else 1
      obtain ⟨p, q, hsaddle⟩ := GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff errMat
      let v : ℝ := GameTheory.matrixBilinearPayoff errMat p q
      by_cases hv : v ≤ ε
      · exfalso
        have hA_err : (randDTreeOfSimplex p).ComputesRelWithError ε R := by
          intro x
          rw [errorProb_randDTreeOfSimplex_eq p R x]
          have hpay : (∑ t : BoundedDTree I A O d, p.weights t * errMat t x) =
              GameTheory.matrixBilinearPayoff errMat p (Convexity.StdSimplex.single x) :=
            (GameTheory.matrixBilinearPayoff_single_right errMat p x).symm
          exact hpay.trans_le
            ((hsaddle p (Set.mem_univ p) (Convexity.StdSimplex.single x) (Set.mem_univ _)).trans
              hv)
        have hle_d : RandDTree.relQueryComplexity ε R ≤ d :=
          (RandDTree.relQueryComplexity_le_of_computesRelWithError hA_err).trans
            (maxDepth_randDTreeOfSimplex_le p)
        omega
      · push Not at hv
        refine ⟨q.weights, ⟨fun x ↦ q.weights_nonneg x, q.total_of_fintype⟩, ?_⟩
        obtain ⟨T₀, hT₀⟩ := hex_det
        have hT₀_dist : T₀.distError q.weights R ≤ ε := by
          rw [DTree.distError_of_computesRel hT₀]; exact hε
        rw [DTree.distRelQueryComplexity_def]
        refine le_csInf ⟨T₀.depth, T₀, hT₀_dist, le_rfl⟩ ?_
        rintro m ⟨T, hT_dist, hT_depth⟩
        by_contra! hm
        have hTd : T.depth ≤ d := by omega
        let t : BoundedDTree I A O d := T.toBoundedDTree d hTd
        have ht_eq : t.toDTree = T := T.toDTree_toBoundedDTree d hTd
        have hv_le : v ≤ GameTheory.matrixBilinearPayoff errMat (Convexity.StdSimplex.single t) q :=
          hsaddle (Convexity.StdSimplex.single t) (Set.mem_univ _) q (Set.mem_univ _)
        rw [GameTheory.matrixBilinearPayoff_single_left] at hv_le
        have hsum_eq : (∑ x : I → A, errMat t x * q.weights x) = T.distError q.weights R := by
          rw [DTree.distError_eq_sum_ite]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          dsimp [errMat]; rw [ht_eq]; split_ifs <;> ring
        linarith
  · rintro ⟨μ, hμ, hk_dist⟩
    obtain ⟨T₀, hT₀⟩ := hex_det
    refine yao_minimax_lower_bound hμ (fun T hTd ↦ ?_)
      ⟨RandDTree.ofDTree T₀, RandDTree.computesRelWithError_ofDTree hε hT₀⟩
    by_contra! hle
    exact not_le_of_gt ((DTree.distRelQueryComplexity_le_of_distError hle).trans_lt hTd) hk_dist

end YaoMinimaxRelational

/-! ### Reindexing and Simulation Lower-Bound Transfer -/

section ReindexingAndSimulation

/-- Reindexes the query coordinates along `eI : I ≃ I'` and leaf outputs along `eO : O ≃ O'`. -/
def DTree.reindex {I I' A O O' : Type*} (eI : I ≃ I') (eO : O ≃ O') :
    DTree I A O → DTree I' A O'
  | .leaf o => DTree.leaf (eO o)
  | .node i k => DTree.node (eI i) fun a ↦ (k a).reindex eI eO

/-- Reindexing a leaf `DTree.leaf o` yields `DTree.leaf (eO o)`. -/
@[simp, grind =]
lemma DTree.reindex_leaf {I I' A O O' : Type*} (eI : I ≃ I') (eO : O ≃ O') (o : O) :
    (DTree.leaf o : DTree I A O).reindex eI eO = DTree.leaf (eO o) := rfl

/-- Reindexing an internal node `DTree.node i k` reindexes the queried index and subtrees. -/
@[simp, grind =]
lemma DTree.reindex_node {I I' A O O' : Type*} (eI : I ≃ I') (eO : O ≃ O')
    (i : I) (k : A → DTree I A O) :
    (DTree.node i k).reindex eI eO = DTree.node (eI i) fun a ↦ (k a).reindex eI eO := rfl

/-- Evaluating a reindexed decision tree on `x' : I' → A` maps `T.eval (x' ∘ eI)` through `eO`. -/
@[simp, grind =]
lemma DTree.eval_reindex {I I' A O O' : Type*} (eI : I ≃ I') (eO : O ≃ O')
    (T : DTree I A O) (x' : I' → A) :
    (T.reindex eI eO).eval x' = eO (T.eval (x' ∘ eI)) := by
  induction T with
  | leaf o => rw [DTree.reindex_leaf, DTree.eval_leaf, DTree.eval_leaf]
  | node i k ih => rw [DTree.reindex_node, DTree.eval_node, DTree.eval_node]; exact ih (x' (eI i))

/-- Reindexing preserves the worst-case depth of a deterministic decision tree. -/
@[simp, grind =]
lemma DTree.depth_reindex {I I' A O O' : Type*} [Fintype A] (eI : I ≃ I') (eO : O ≃ O')
    (T : DTree I A O) :
    (T.reindex eI eO).depth = T.depth := by
  induction T with
  | leaf o => rw [DTree.reindex_leaf, DTree.depth_leaf, DTree.depth_leaf]
  | node i k ih => simp only [DTree.reindex_node, DTree.depth_node, ih]

/-- Reindexing a deterministic decision tree along `eI, eO` and then `eI.symm, eO.symm` is the
identity. -/
@[simp]
lemma DTree.reindex_symm_reindex {I I' A O O' : Type*} (eI : I ≃ I') (eO : O ≃ O')
    (T : DTree I A O) :
    (T.reindex eI eO).reindex eI.symm eO.symm = T := by
  induction T with
  | leaf o => simp [DTree.reindex_leaf]
  | node i k ih => simp only [DTree.reindex_node, Equiv.symm_apply_apply]; congr 1; exact funext ih

private lemma rel_symm_of_equiv {I I' A O O' : Type*} (eI : I ≃ I') (eO : O ≃ O')
    {R : (I → A) → O → Prop} {R' : (I' → A) → O' → Prop}
    (hR : ∀ x' : I' → A, ∀ o : O, R (x' ∘ eI) o ↔ R' x' (eO o)) :
    ∀ x : I → A, ∀ o' : O', R' (x ∘ eI.symm) o' ↔ R x (eO.symm o') := by
  intro x o'
  have hx : (x ∘ eI.symm) ∘ eI = x := by ext i; simp
  simpa only [hx, eO.apply_symm_apply] using (hR (x ∘ eI.symm) (eO.symm o')).symm

/-- Invariance of deterministic relational query complexity under coordinate and output
equivalences `eI : I ≃ I'` and `eO : O ≃ O'`. -/
theorem DTree.relQueryComplexity_congr {I I' A O O' : Type*} [Fintype A]
    (eI : I ≃ I') (eO : O ≃ O')
    {R : (I → A) → O → Prop} {R' : (I' → A) → O' → Prop}
    (hR : ∀ x' : I' → A, ∀ o : O, R (x' ∘ eI) o ↔ R' x' (eO o)) :
    DTree.relQueryComplexity R = DTree.relQueryComplexity R' := by
  have hR_symm := rel_symm_of_equiv eI eO hR
  rw [DTree.relQueryComplexity_def, DTree.relQueryComplexity_def]
  congr 1
  ext d
  constructor
  · rintro ⟨T, hT, hd⟩
    refine ⟨T.reindex eI eO, fun x' ↦ ?_, (DTree.depth_reindex eI eO T).trans_le hd⟩
    rw [DTree.eval_reindex, ← hR x' (T.eval (x' ∘ eI))]; exact hT (x' ∘ eI)
  · rintro ⟨T', hT', hd⟩
    refine ⟨T'.reindex eI.symm eO.symm, fun x ↦ ?_,
      (DTree.depth_reindex eI.symm eO.symm T').trans_le hd⟩
    rw [DTree.eval_reindex, ← hR_symm x (T'.eval (x ∘ eI.symm))]; exact hT' (x ∘ eI.symm)

/-- Reindexes a randomized decision tree along `eI : I ≃ I'` and `eO : O ≃ O'`. -/
noncomputable def RandDTree.reindex {I I' A O O' : Type*} [Fintype A]
    (eI : I ≃ I') (eO : O ≃ O') (A_tree : RandDTree I A O) : RandDTree I' A O' where
  dist := A_tree.dist.map (DTree.reindex eI eO)
  bddDepth := by
    rcases A_tree.bddDepth with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨T', hT', rfl⟩
    rw [PMF.support_map] at hT'
    rcases hT' with ⟨T, hT, rfl⟩
    rw [DTree.depth_reindex]
    exact hM ⟨T, hT, rfl⟩

/-- Reindexing preserves the maximum depth of a randomized decision tree. -/
@[simp, grind =]
lemma RandDTree.maxDepth_reindex {I I' A O O' : Type*} [Fintype A]
    (eI : I ≃ I') (eO : O ≃ O') (A_tree : RandDTree I A O) :
    (A_tree.reindex eI eO).maxDepth = A_tree.maxDepth := by
  apply le_antisymm
  · rw [RandDTree.maxDepth_le_iff]
    intro T' hT'
    dsimp only [RandDTree.reindex] at hT'
    rw [PMF.support_map] at hT'
    rcases hT' with ⟨T, hT, rfl⟩
    rw [DTree.depth_reindex]
    exact A_tree.maxDepth_le_iff.mp le_rfl T hT
  · rw [RandDTree.maxDepth_le_iff]
    intro T hT
    have hT' : T.reindex eI eO ∈ (A_tree.reindex eI eO).dist.support := by
      dsimp only [RandDTree.reindex]; rw [PMF.support_map]; exact ⟨T, hT, rfl⟩
    rw [← DTree.depth_reindex eI eO T]
    exact (A_tree.reindex eI eO).maxDepth_le_iff.mp le_rfl (T.reindex eI eO) hT'

/-- Invariance of randomized relational query complexity under coordinate and output equivalences
`eI : I ≃ I'` and `eO : O ≃ O'`. -/
theorem RandDTree.relQueryComplexity_congr {I I' A O O' : Type*} [Fintype A]
    (eI : I ≃ I') (eO : O ≃ O') (ε : ℝ)
    {R : (I → A) → O → Prop} {R' : (I' → A) → O' → Prop}
    (hR : ∀ x' : I' → A, ∀ o : O, R (x' ∘ eI) o ↔ R' x' (eO o)) :
    RandDTree.relQueryComplexity ε R = RandDTree.relQueryComplexity ε R' := by
  have hR_symm := rel_symm_of_equiv eI eO hR
  rw [RandDTree.relQueryComplexity_def, RandDTree.relQueryComplexity_def]
  congr 1
  ext d
  constructor
  · rintro ⟨A_tree, hA, hd⟩
    refine ⟨A_tree.reindex eI eO, fun x' ↦ ?_, (A_tree.maxDepth_reindex eI eO).trans_le hd⟩
    have herr : (A_tree.reindex eI eO).errorProb R' x' = A_tree.errorProb R (x' ∘ eI) := by
      rw [RandDTree.errorProb_def, RandDTree.errorProb_def]
      dsimp only [RandDTree.reindex]; rw [PMF.toOuterMeasure_map_apply]
      congr 2; ext T; simp [DTree.eval_reindex, hR x' (T.eval (x' ∘ eI))]
    rw [herr]; exact hA (x' ∘ eI)
  · rintro ⟨A_tree', hA', hd⟩
    refine ⟨A_tree'.reindex eI.symm eO.symm, fun x ↦ ?_,
      (A_tree'.maxDepth_reindex eI.symm eO.symm).trans_le hd⟩
    have herr : (A_tree'.reindex eI.symm eO.symm).errorProb R x =
        A_tree'.errorProb R' (x ∘ eI.symm) := by
      rw [RandDTree.errorProb_def, RandDTree.errorProb_def]
      dsimp only [RandDTree.reindex]; rw [PMF.toOuterMeasure_map_apply]
      congr 2; ext T'; simp [DTree.eval_reindex, hR_symm x (T'.eval (x ∘ eI.symm))]
    rw [herr]; exact hA' (x ∘ eI.symm)

private noncomputable def simulateDTree {I I' A O O' : Type*}
    (embed : (I → A) → (I' → A)) (proj : O' → O)
    (hquery : ∀ i' : I',
      (∃ i : I, ∀ x : I → A, embed x i' = x i) ∨
        (∃ a : A, ∀ x : I → A, embed x i' = a)) :
    DTree I' A O' → DTree I A O
  | .leaf o' => DTree.leaf (proj o')
  | .node i' k' =>
      by
        classical
        exact if h : ∃ i : I, ∀ x : I → A, embed x i' = x i then
          DTree.node (Classical.choose h) fun a ↦ simulateDTree embed proj hquery (k' a)
        else
          have ha : ∃ a : A, ∀ x : I → A, embed x i' = a := (hquery i').resolve_left h
          simulateDTree embed proj hquery (k' (Classical.choose ha))

private lemma eval_simulateDTree {I I' A O O' : Type*}
    (embed : (I → A) → (I' → A)) (proj : O' → O)
    (hquery : ∀ i' : I',
      (∃ i : I, ∀ x : I → A, embed x i' = x i) ∨
        (∃ a : A, ∀ x : I → A, embed x i' = a))
    (T' : DTree I' A O') (x : I → A) :
    (simulateDTree embed proj hquery T').eval x = proj (T'.eval (embed x)) := by
  classical
  induction T' with
  | leaf o' => rw [simulateDTree, DTree.eval_leaf, DTree.eval_leaf]
  | node i' k' ih =>
    rw [simulateDTree]
    split_ifs with h
    · rw [DTree.eval_node, DTree.eval_node, ih, Classical.choose_spec h x]
    · have ha : ∃ a : A, ∀ x : I → A, embed x i' = a := (hquery i').resolve_left h
      rw [DTree.eval_node, ih, Classical.choose_spec ha x]

private lemma depth_simulateDTree_le {I I' A O O' : Type*} [Fintype A]
    (embed : (I → A) → (I' → A)) (proj : O' → O)
    (hquery : ∀ i' : I',
      (∃ i : I, ∀ x : I → A, embed x i' = x i) ∨
        (∃ a : A, ∀ x : I → A, embed x i' = a))
    (T' : DTree I' A O') :
    (simulateDTree embed proj hquery T').depth ≤ T'.depth := by
  classical
  induction T' with
  | leaf o' => rw [simulateDTree, DTree.depth_leaf, DTree.depth_leaf]
  | node i' k' ih =>
    rw [simulateDTree]
    split_ifs with h
    · rw [DTree.depth_node, DTree.depth_node]
      have hsup : (Finset.univ.sup fun a ↦ (simulateDTree embed proj hquery (k' a)).depth) ≤
          Finset.univ.sup fun a ↦ (k' a).depth :=
        Finset.sup_le fun a _ ↦
          (ih a).trans (Finset.le_sup (f := fun b ↦ (k' b).depth) (Finset.mem_univ a))
      omega
    · have ha : ∃ a : A, ∀ x : I → A, embed x i' = a := (hquery i').resolve_left h
      rw [DTree.depth_node]
      have hle : (k' (Classical.choose ha)).depth ≤ Finset.univ.sup fun b ↦ (k' b).depth :=
        Finset.le_sup (f := fun b ↦ (k' b).depth) (Finset.mem_univ _)
      exact (ih (Classical.choose ha)).trans (hle.trans (Nat.le_add_left _ 1))

/-- **Deterministic simulation lower-bound transfer**: if inputs $x : I \to A$ embed into
$\mathrm{embed}(x) : I' \to A$ such that every coordinate $\mathrm{embed}(x)(i')$ is either a
fixed coordinate $x(i)$ or a constant $a \in A$, and valid outputs for $R'$ on $\mathrm{embed}(x)$
project via $\mathrm{proj} : O' \to O$ to valid outputs for $R$ on $x$, then
`DTree.relQueryComplexity R ≤ DTree.relQueryComplexity R'`. -/
theorem DTree.le_relQueryComplexity_of_simulation {I I' A O O' : Type*} [Fintype A]
    {R : (I → A) → O → Prop} {R' : (I' → A) → O' → Prop}
    (embed : (I → A) → (I' → A)) (proj : O' → O)
    (hsim : ∀ x : I → A, ∀ o' : O', R' (embed x) o' → R x (proj o'))
    (hquery : ∀ i' : I',
      (∃ i : I, ∀ x : I → A, embed x i' = x i) ∨
        (∃ a : A, ∀ x : I → A, embed x i' = a))
    (hex' : ∃ T' : DTree I' A O', T'.ComputesRel R') :
    DTree.relQueryComplexity R ≤ DTree.relQueryComplexity R' := by
  obtain ⟨T', hT', hd'⟩ := DTree.exists_dtree_relQueryComplexity_of_exists hex'
  let T : DTree I A O := simulateDTree embed proj hquery T'
  have hT : T.ComputesRel R := by
    intro x; rw [eval_simulateDTree]; exact hsim x (T'.eval (embed x)) (hT' (embed x))
  exact (DTree.relQueryComplexity_le_of_computesRel hT).trans
    ((depth_simulateDTree_le embed proj hquery T').trans hd')

/-- Deterministic simulation lower-bound transfer for total relations $R'$ on finite `I'`. -/
theorem DTree.le_relQueryComplexity_of_simulation_of_total {I I' A O O' : Type*}
    [Finite I'] [Fintype A] {R : (I → A) → O → Prop} {R' : (I' → A) → O' → Prop}
    (embed : (I → A) → (I' → A)) (proj : O' → O)
    (hsim : ∀ x : I → A, ∀ o' : O', R' (embed x) o' → R x (proj o'))
    (hquery : ∀ i' : I',
      (∃ i : I, ∀ x : I → A, embed x i' = x i) ∨
        (∃ a : A, ∀ x : I → A, embed x i' = a))
    (hR' : ∀ x' : I' → A, ∃ o' : O', R' x' o') :
    DTree.relQueryComplexity R ≤ DTree.relQueryComplexity R' := by
  cases nonempty_fintype I'
  obtain ⟨T', hT', _⟩ := DTree.exists_computesRel_of_total hR'
  exact DTree.le_relQueryComplexity_of_simulation embed proj hsim hquery ⟨T', hT'⟩

/-- **Randomized simulation lower-bound transfer**: if inputs $x : I \to A$ embed into
$\mathrm{embed}(x) : I' \to A$ such that every coordinate $\mathrm{embed}(x)(i')$ is either a
fixed coordinate $x(i)$ or a constant $a \in A$, and valid outputs for $R'$ on $\mathrm{embed}(x)$
project via $\mathrm{proj} : O' \to O$ to valid outputs for $R$ on $x$, then
`RandDTree.relQueryComplexity ε R ≤ RandDTree.relQueryComplexity ε R'`. -/
theorem le_relQueryComplexity_of_simulation {I I' A O O' : Type*} [Fintype A]
    {ε : ℝ} {R : (I → A) → O → Prop} {R' : (I' → A) → O' → Prop}
    (embed : (I → A) → (I' → A)) (proj : O' → O)
    (hsim : ∀ x : I → A, ∀ o' : O', R' (embed x) o' → R x (proj o'))
    (hquery : ∀ i' : I',
      (∃ i : I, ∀ x : I → A, embed x i' = x i) ∨
        (∃ a : A, ∀ x : I → A, embed x i' = a))
    (hex' : ∃ A_tree' : RandDTree I' A O', A_tree'.ComputesRelWithError ε R') :
    RandDTree.relQueryComplexity ε R ≤ RandDTree.relQueryComplexity ε R' := by
  obtain ⟨A₀', hA₀'⟩ := hex'
  rw [RandDTree.relQueryComplexity_def]
  refine le_csInf ⟨A₀'.maxDepth, A₀', hA₀', le_rfl⟩ ?_
  rintro d ⟨A_tree', hA', hd'⟩
  let sim : DTree I' A O' → DTree I A O := simulateDTree embed proj hquery
  let A_tree : RandDTree I A O :=
    { dist := A_tree'.dist.map sim
      bddDepth := by
        rcases A_tree'.bddDepth with ⟨M, hM⟩
        refine ⟨M, ?_⟩
        rintro _ ⟨T, hT, rfl⟩
        rw [PMF.support_map] at hT
        rcases hT with ⟨T', hT', rfl⟩
        exact (depth_simulateDTree_le embed proj hquery T').trans (hM ⟨T', hT', rfl⟩) }
  have hmax : A_tree.maxDepth ≤ d := by
    rw [RandDTree.maxDepth_le_iff]
    intro T hT
    change T ∈ (A_tree'.dist.map sim).support at hT
    rw [PMF.support_map] at hT
    rcases hT with ⟨T', hT', rfl⟩
    exact (depth_simulateDTree_le embed proj hquery T').trans
      ((A_tree'.maxDepth_le_iff.mp hd') T' hT')
  have herr : A_tree.ComputesRelWithError ε R := by
    intro x
    rw [RandDTree.errorProb_def]
    change ((A_tree'.dist.map sim).toOuterMeasure {T : DTree I A O | ¬ R x (T.eval x)}).toReal ≤ ε
    rw [PMF.toOuterMeasure_map_apply]
    have hsub : sim ⁻¹' {T : DTree I A O | ¬ R x (T.eval x)} ⊆
        {T' : DTree I' A O' | ¬ R' (embed x) (T'.eval (embed x))} := by
      intro T' hT' hR'_ok
      apply hT'
      rw [eval_simulateDTree]
      exact hsim x (T'.eval (embed x)) hR'_ok
    exact (ENNReal.toReal_mono (ne_of_lt (pmf_outerMeasure_lt_top A_tree'.dist _))
      (A_tree'.dist.toOuterMeasure.mono hsub)).trans (hA' (embed x))
  exact (RandDTree.relQueryComplexity_le_of_computesRelWithError herr).trans hmax

/-- Randomized simulation lower-bound transfer for total relations $R'$ on finite `I'` and
$\varepsilon \ge 0$. -/
theorem le_relQueryComplexity_of_simulation_of_total {I I' A O O' : Type*}
    [Finite I'] [Fintype A] {ε : ℝ} (hε : 0 ≤ ε)
    {R : (I → A) → O → Prop} {R' : (I' → A) → O' → Prop}
    (embed : (I → A) → (I' → A)) (proj : O' → O)
    (hsim : ∀ x : I → A, ∀ o' : O', R' (embed x) o' → R x (proj o'))
    (hquery : ∀ i' : I',
      (∃ i : I, ∀ x : I → A, embed x i' = x i) ∨
        (∃ a : A, ∀ x : I → A, embed x i' = a))
    (hR' : ∀ x' : I' → A, ∃ o' : O', R' x' o') :
    RandDTree.relQueryComplexity ε R ≤ RandDTree.relQueryComplexity ε R' := by
  cases nonempty_fintype I'
  obtain ⟨T', hT', _⟩ := DTree.exists_computesRel_of_total hR'
  exact le_relQueryComplexity_of_simulation embed proj hsim hquery
    ⟨RandDTree.ofDTree T', RandDTree.computesRelWithError_ofDTree hε hT'⟩

end ReindexingAndSimulation

/-! ### Nontrivial Benchmark Witnesses -/

section Witnesses

/-- Any relation admitting a single universal output $o_0 \in O$ valid on all inputs has
deterministic relational query complexity $0$. -/
lemma DTree.relQueryComplexity_eq_zero_of_const {I A O : Type*} [Fintype A]
    {R : (I → A) → O → Prop} (o₀ : O) (hR : ∀ x : I → A, R x o₀) :
    DTree.relQueryComplexity R = 0 :=
  Nat.eq_zero_of_le_zero
    ((DTree.relQueryComplexity_le_of_computesRel (T := DTree.leaf o₀) hR).trans_eq
      (DTree.depth_leaf o₀))

/-- Any relation admitting a single universal output $o_0 \in O$ valid on all inputs has
randomized $\varepsilon$-error relational query complexity $0$ for every $\varepsilon \ge 0$. -/
lemma RandDTree.relQueryComplexity_eq_zero_of_const {I A O : Type*} [Fintype A]
    {ε : ℝ} (hε : 0 ≤ ε) {R : (I → A) → O → Prop} (o₀ : O) (hR : ∀ x : I → A, R x o₀) :
    RandDTree.relQueryComplexity ε R = 0 :=
  Nat.eq_zero_of_le_zero
    ((RandDTree.relQueryComplexity_le_of_computesRelWithError
        (RandDTree.computesRelWithError_ofDTree hε (T := DTree.leaf o₀) hR)).trans_eq
      ((RandDTree.maxDepth_ofDTree (DTree.leaf o₀)).trans (DTree.depth_leaf o₀)))

/-- Concrete constant-relation witness: the identically true relation on `Fin 2 → Bool` has
deterministic relational query complexity $0$. -/
theorem relQueryComplexity_const_true :
    DTree.relQueryComplexity (fun (_ : Fin 2 → Bool) (_ : Bool) ↦ True) = 0 :=
  DTree.relQueryComplexity_eq_zero_of_const true fun _ ↦ trivial

/-- Concrete constant-relation witness: the identically true relation on `Fin 2 → Bool` has
zero-error randomized relational query complexity $0$. -/
theorem randRelQueryComplexity_const_true :
    RandDTree.relQueryComplexity 0 (fun (_ : Fin 2 → Bool) (_ : Bool) ↦ True) = 0 :=
  RandDTree.relQueryComplexity_eq_zero_of_const le_rfl true fun _ ↦ trivial

/-- Single-coordinate dictator relation on `Fin 2 → Bool` requiring output $b = x(0)$. -/
def dictatorRel (x : Fin 2 → Bool) (b : Bool) : Prop :=
  b = x 0

/-- Definitional unfolding of `QueryComplexity.dictatorRel`. -/
lemma dictatorRel_def (x : Fin 2 → Bool) (b : Bool) :
    dictatorRel x b = (b = x 0) := rfl

/-- Unfolding characterization of `QueryComplexity.dictatorRel`. -/
@[simp, grind =]
lemma dictatorRel_iff (x : Fin 2 → Bool) (b : Bool) :
    dictatorRel x b ↔ b = x 0 := Iff.rfl

private lemma depth_dictator_zero : (DTree.dictator (0 : Fin 2)).depth = 1 := by
  rw [DTree.dictator_def, DTree.depth_node]
  have hsup :
      (Finset.univ.sup fun b : Bool ↦ (DTree.leaf b : DTree (Fin 2) Bool Bool).depth) = 0 := by
    simp only [DTree.depth_leaf]
    exact Finset.sup_const Finset.univ_nonempty 0
  omega

private lemma dictator_zero_computesRel : (DTree.dictator (0 : Fin 2)).ComputesRel dictatorRel := by
  intro x; rw [dictatorRel_iff, DTree.eval_dictator]

private lemma one_third_lt_distError_dictatorRel (T : DTree (Fin 2) Bool Bool) (hT : T.depth < 1) :
    (1 / 3 : ℝ) < T.distError (fun _ ↦ (Fintype.card (Fin 2 → Bool) : ℝ)⁻¹) dictatorRel := by
  classical
  cases T with
  | leaf b =>
    let μ : (Fin 2 → Bool) → ℝ := fun _ ↦ (Fintype.card (Fin 2 → Bool) : ℝ)⁻¹
    have hμ_val : ∀ x : Fin 2 → Bool, μ x = (1 / 4 : ℝ) := by
      intro x; dsimp [μ]; simp [Fintype.card_pi, Fintype.card_bool]
    let x₁ : Fin 2 → Bool := ![!b, false]
    let x₂ : Fin 2 → Bool := ![!b, true]
    have hx₁₂ : x₁ ≠ x₂ := by
      intro h; have h1 := congr_fun h 1; simp [x₁, x₂] at h1
    have hsum_le : (∑ x ∈ ({x₁, x₂} : Finset (Fin 2 → Bool)),
          if dictatorRel x ((DTree.leaf b).eval x) then 0 else μ x) ≤
        (DTree.leaf b).distError μ dictatorRel := by
      rw [DTree.distError_eq_sum_ite]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ ?_
      split_ifs
      · exact le_rfl
      · rw [hμ_val x]; norm_num
    have hpair : (∑ x ∈ ({x₁, x₂} : Finset (Fin 2 → Bool)),
          if dictatorRel x ((DTree.leaf b).eval x) then 0 else μ x) = (1 / 2 : ℝ) := by
      rw [Finset.sum_pair hx₁₂]
      have hf₁ : ¬ dictatorRel x₁ ((DTree.leaf b).eval x₁) := by
        cases b <;> simp [dictatorRel_iff, x₁]
      have hf₂ : ¬ dictatorRel x₂ ((DTree.leaf b).eval x₂) := by
        cases b <;> simp [dictatorRel_iff, x₂]
      rw [ite_eq_right (fun h ↦ False.elim (hf₁ h)), ite_eq_right (fun h ↦ False.elim (hf₂ h)),
        hμ_val x₁]
      norm_num
    linarith
  | node i k => rw [DTree.depth_node] at hT; omega

/-- Concrete single-coordinate dictator witness: `DTree.relQueryComplexity dictatorRel = 1`. -/
theorem relQueryComplexity_dictatorRel :
    DTree.relQueryComplexity dictatorRel = 1 := by
  apply le_antisymm
  · exact (DTree.relQueryComplexity_le_of_computesRel dictator_zero_computesRel).trans_eq
      depth_dictator_zero
  · have hrand_le : RandDTree.relQueryComplexity (1 / 3) dictatorRel ≤
        DTree.relQueryComplexity dictatorRel :=
      RandDTree.relQueryComplexity_le_det (by norm_num) fun x ↦ ⟨x 0, rfl⟩
    have hex : ∃ A_tree : RandDTree (Fin 2) Bool Bool,
        A_tree.ComputesRelWithError (1 / 3) dictatorRel :=
      ⟨RandDTree.ofDTree (DTree.dictator 0),
        RandDTree.computesRelWithError_ofDTree (by norm_num) dictator_zero_computesRel⟩
    exact (yao_minimax_lower_bound (isProbVec_unif (α := Fin 2 → Bool))
      one_third_lt_distError_dictatorRel hex).trans hrand_le

/-- Concrete single-coordinate dictator witness:
`RandDTree.relQueryComplexity (1 / 3) dictatorRel = 1`. -/
theorem randRelQueryComplexity_dictatorRel :
    RandDTree.relQueryComplexity (1 / 3) dictatorRel = 1 := by
  apply le_antisymm
  · exact (RandDTree.relQueryComplexity_le_of_computesRelWithError
      (RandDTree.computesRelWithError_ofDTree (by norm_num) dictator_zero_computesRel)).trans_eq
      ((RandDTree.maxDepth_ofDTree (DTree.dictator 0)).trans depth_dictator_zero)
  · have hex : ∃ A_tree : RandDTree (Fin 2) Bool Bool,
        A_tree.ComputesRelWithError (1 / 3) dictatorRel :=
      ⟨RandDTree.ofDTree (DTree.dictator 0),
        RandDTree.computesRelWithError_ofDTree (by norm_num) dictator_zero_computesRel⟩
    exact yao_minimax_lower_bound (isProbVec_unif (α := Fin 2 → Bool))
      one_third_lt_distError_dictatorRel hex

/-- Concrete distributional dictator witness under the uniform distribution on `Fin 2 → Bool`:
`DTree.distRelQueryComplexity (1 / 3) μ dictatorRel = 1`. -/
theorem distRelQueryComplexity_dictatorRel :
    DTree.distRelQueryComplexity (1 / 3)
      (fun _ ↦ (Fintype.card (Fin 2 → Bool) : ℝ)⁻¹) dictatorRel = 1 := by
  apply le_antisymm
  · have hzero : (DTree.dictator (0 : Fin 2)).distError
        (fun _ ↦ (Fintype.card (Fin 2 → Bool) : ℝ)⁻¹) dictatorRel ≤ (1 / 3 : ℝ) := by
      rw [DTree.distError_of_computesRel dictator_zero_computesRel]; norm_num
    exact (DTree.distRelQueryComplexity_le_of_distError hzero).trans_eq depth_dictator_zero
  · rw [DTree.distRelQueryComplexity_def]
    refine le_csInf ⟨1, DTree.dictator 0, ?_, depth_dictator_zero.le⟩ ?_
    · rw [DTree.distError_of_computesRel dictator_zero_computesRel]; norm_num
    · rintro d ⟨T, hT_err, hT_depth⟩
      by_contra! hd
      exact not_lt_of_ge hT_err (one_third_lt_distError_dictatorRel T (hd.trans_le' hT_depth))

end Witnesses

end QueryComplexity

end
