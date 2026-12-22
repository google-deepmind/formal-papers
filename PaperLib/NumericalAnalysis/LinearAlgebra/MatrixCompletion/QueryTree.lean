module

public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Probability.Distributions.Bernoulli

/-!
# Adaptive Query Trees and Sequential Product-Measure Supermartingales

This module develops deterministic adaptive query trees and sequential product-measure
supermartingale and stopping-time bounds used in adaptive matrix completion:

1. **Adaptive query trees and obliviousness (`PaperLib.ProbabilityTheory.AdaptiveQueryTree`)**: an
   inductive query-tree model over index type `ι`, answer type `Val`, and output type `Out`,
   together with path evaluation `eval`, query count `queryCount`, observed index set `observed`,
   the cardinality bound `card_observed_le_queryCount`, and non-peeking / obliviousness theorems
   (`eval_eq_of_eqOn`, `observed_eq_of_eqOn`, `queryCount_eq_of_eqOn`).
2. **Query-tree combinators**: monadic sequential composition (`bind`), index-reindexing
   (`liftIdx`), list-indexed and `Fin m`-indexed batch queries (`queryList`, `queryFin`), and
   fixed-horizon sequential state loops (`seqFin`) with full `@[simp, grind =]` evaluator laws and
   query bounds.
3. **Sequential product-measure supermartingales and rank-budget bounds
   (`PaperLib.ProbabilityTheory.seqRun`)**: sequential trajectories on `(i : Fin N) → α i` under
   `MeasureTheory.Measure.pi μ`, coordinate prefix-dependence (`seqRun_eq_of_eq_lt`,
   `seqRun_insertNth_of_le`), supermartingale expectation bounds (`integral_seqRun_le_of_step`,
   `integral_seqRun_le_of_step_finite`), rank-budget stopping-time failure bounds
   (`measureReal_seqRun_fail_le_of_rankBudget`), and first-failure stopping union bounds
   (`measureReal_seqRun_stoppedFail_le`).
4. **Concrete witnesses on `Bool` and `Fin 2`**: query-count equality and strict-inequality
   witnesses, obliviousness separation, exact rank-budget sharpness, multi-step rank-budget and
   supermartingale equality witnesses, and a counterexample showing necessity of the budget-full
   stability hypothesis.

## Main declarations

- `PaperLib.ProbabilityTheory.AdaptiveQueryTree`,
  `PaperLib.ProbabilityTheory.AdaptiveQueryTree.eval`,
  `PaperLib.ProbabilityTheory.AdaptiveQueryTree.queryCount`,
  `PaperLib.ProbabilityTheory.AdaptiveQueryTree.observed`,
  `PaperLib.ProbabilityTheory.AdaptiveQueryTree.card_observed_le_queryCount`,
  `PaperLib.ProbabilityTheory.AdaptiveQueryTree.eval_eq_of_eqOn`,
  `PaperLib.ProbabilityTheory.AdaptiveQueryTree.observed_eq_of_eqOn`,
  `PaperLib.ProbabilityTheory.AdaptiveQueryTree.queryCount_eq_of_eqOn`.
- `PaperLib.ProbabilityTheory.AdaptiveQueryTree.bind`,
  `PaperLib.ProbabilityTheory.AdaptiveQueryTree.liftIdx`,
  `PaperLib.ProbabilityTheory.AdaptiveQueryTree.queryList`,
  `PaperLib.ProbabilityTheory.AdaptiveQueryTree.queryFin`,
  `PaperLib.ProbabilityTheory.AdaptiveQueryTree.seqFin`,
  `PaperLib.ProbabilityTheory.AdaptiveQueryTree.queryCount_seqFin_le_sum`,
  `PaperLib.ProbabilityTheory.AdaptiveQueryTree.queryCount_seqFin_le`.
- `PaperLib.ProbabilityTheory.seqRun`, `PaperLib.ProbabilityTheory.seqRun_eq_foldl`,
  `PaperLib.ProbabilityTheory.seqRun_eq_of_eq_lt`,
  `PaperLib.ProbabilityTheory.seqRun_insertNth_of_le`,
  `PaperLib.ProbabilityTheory.seqRun_insertNth_removeNth_of_le`,
  `PaperLib.ProbabilityTheory.integral_seqRun_le_of_step`,
  `PaperLib.ProbabilityTheory.integral_seqRun_le_of_step_finite`,
  `PaperLib.ProbabilityTheory.measureReal_seqRun_fail_le_of_rankBudget`,
  `PaperLib.ProbabilityTheory.seqRunFirstFail`,
  `PaperLib.ProbabilityTheory.seqRun_fail_eq_iUnion_firstFail`,
  `PaperLib.ProbabilityTheory.pairwise_disjoint_seqRunFirstFail`,
  `PaperLib.ProbabilityTheory.measureReal_seqRun_fail_eq_sum_firstFail`,
  `PaperLib.ProbabilityTheory.measureReal_seqRun_firstFail_le`,
  `PaperLib.ProbabilityTheory.measureReal_seqRun_stoppedFail_le`.
- `PaperLib.ProbabilityTheory.exists_adaptiveQueryTree_card_observed_eq_queryCount_fin_two`,
  `PaperLib.ProbabilityTheory.exists_adaptiveQueryTree_card_observed_lt_queryCount_fin_two`,
  `PaperLib.ProbabilityTheory.exists_adaptiveQueryTree_oblivious_separation_fin_two`,
  `PaperLib.ProbabilityTheory.exists_measureReal_seqRun_fail_eq_rankBudget_fin_two`,
  `PaperLib.ProbabilityTheory.exists_measureReal_seqRun_fail_strict_rankBudget_fin_two`,
  `PaperLib.ProbabilityTheory.exists_measureReal_seqRun_fail_gt_of_not_budgetFull_fin_two`,
  `PaperLib.ProbabilityTheory.exists_measureReal_seqRun_stoppedFail_eq_fin_two`,
  `PaperLib.ProbabilityTheory.exists_integral_seqRun_eq_fin_two`.

## References

* Cullen Haselby, Santhosh Karnik, Mark Iwen, *Tensor Sandwich: Tensor Completion for Low
  CP-Rank Tensors via Adaptive Random Sampling*, arXiv:2307.01297 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open MeasureTheory

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### 1. Adaptive Query Trees, Core Evaluators, and Obliviousness -/

section Core

/-- An adaptive deterministic query tree querying indices in `ι`, observing answers in `Val`,
and terminating with an output in `Out`. -/
inductive AdaptiveQueryTree (ι Val Out : Type*) : Type _
  /-- Terminal leaf returning `out : Out`. -/
  | done (out : Out) : AdaptiveQueryTree ι Val Out
  /-- Internal node querying index `idx : ι` and branching via `next : Val → AdaptiveQueryTree`. -/
  | query (idx : ι) (next : Val → AdaptiveQueryTree ι Val Out) : AdaptiveQueryTree ι Val Out

variable {ι Val Out : Type*}

/-- Evaluate an adaptive query tree `t` against an oracle `x : ι → Val`. -/
@[expose] def AdaptiveQueryTree.eval (t : AdaptiveQueryTree ι Val Out) (x : ι → Val) : Out :=
  match t with
  | .done out => out
  | .query idx next => (next (x idx)).eval x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.AdaptiveQueryTree.eval`. -/
lemma AdaptiveQueryTree.eval_def (t : AdaptiveQueryTree ι Val Out) (x : ι → Val) :
    t.eval x = match t with
      | .done out => out
      | .query idx next => (next (x idx)).eval x := by
  cases t <;> rfl

/-- Evaluating a terminal leaf returns its output value. -/
@[simp, grind =]
lemma AdaptiveQueryTree.eval_done (out : Out) (x : ι → Val) :
    (AdaptiveQueryTree.done out : AdaptiveQueryTree ι Val Out).eval x = out := rfl

/-- Evaluating a query node inspects `x idx` and recurses into `next (x idx)`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.eval_query (idx : ι) (next : Val → AdaptiveQueryTree ι Val Out)
    (x : ι → Val) :
    (AdaptiveQueryTree.query idx next).eval x = (next (x idx)).eval x := rfl

/-- Number of oracle queries executed by `t` on input `x : ι → Val`. -/
@[expose] def AdaptiveQueryTree.queryCount (t : AdaptiveQueryTree ι Val Out) (x : ι → Val) : ℕ :=
  match t with
  | .done _ => 0
  | .query idx next => 1 + (next (x idx)).queryCount x

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.AdaptiveQueryTree.queryCount`. -/
lemma AdaptiveQueryTree.queryCount_def (t : AdaptiveQueryTree ι Val Out) (x : ι → Val) :
    t.queryCount x = match t with
      | .done _ => 0
      | .query idx next => 1 + (next (x idx)).queryCount x := by
  cases t <;> rfl

/-- A terminal leaf makes zero queries. -/
@[simp, grind =]
lemma AdaptiveQueryTree.queryCount_done (out : Out) (x : ι → Val) :
    (AdaptiveQueryTree.done out : AdaptiveQueryTree ι Val Out).queryCount x = 0 := rfl

/-- A query node adds `1` to the query count of its active branch `next (x idx)`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.queryCount_query (idx : ι) (next : Val → AdaptiveQueryTree ι Val Out)
    (x : ι → Val) :
    (AdaptiveQueryTree.query idx next).queryCount x = 1 + (next (x idx)).queryCount x := rfl

/-- Finset of oracle indices observed by `t` along the execution path on `x : ι → Val`. -/
@[expose] def AdaptiveQueryTree.observed [DecidableEq ι] (t : AdaptiveQueryTree ι Val Out)
    (x : ι → Val) : Finset ι :=
  match t with
  | .done _ => ∅
  | .query idx next => insert idx ((next (x idx)).observed x)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.AdaptiveQueryTree.observed`. -/
lemma AdaptiveQueryTree.observed_def [DecidableEq ι] (t : AdaptiveQueryTree ι Val Out)
    (x : ι → Val) :
    t.observed x = match t with
      | .done _ => ∅
      | .query idx next => insert idx ((next (x idx)).observed x) := by
  cases t <;> rfl

/-- A terminal leaf observes no indices. -/
@[simp, grind =]
lemma AdaptiveQueryTree.observed_done [DecidableEq ι] (out : Out) (x : ι → Val) :
    (AdaptiveQueryTree.done out : AdaptiveQueryTree ι Val Out).observed x = ∅ := rfl

/-- A query node inserts `idx` into the observed set of its active branch `next (x idx)`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.observed_query [DecidableEq ι] (idx : ι)
    (next : Val → AdaptiveQueryTree ι Val Out) (x : ι → Val) :
    (AdaptiveQueryTree.query idx next).observed x = insert idx ((next (x idx)).observed x) := rfl

/-- The number of distinct observed indices never exceeds the total query count. -/
theorem AdaptiveQueryTree.card_observed_le_queryCount [DecidableEq ι]
    (t : AdaptiveQueryTree ι Val Out) (x : ι → Val) :
    (t.observed x).card ≤ t.queryCount x := by
  induction t with
  | done _ => simp
  | query idx next ih =>
    simp only [observed_query, queryCount_query]
    exact (Finset.card_insert_le _ _).trans (by have := ih (x idx); omega)

/-- **Obliviousness of evaluation**: if `x` and `y` agree on every index observed by `t` on `x`,
then `t` produces the same output on `x` and `y`. -/
theorem AdaptiveQueryTree.eval_eq_of_eqOn [DecidableEq ι] (t : AdaptiveQueryTree ι Val Out)
    {x y : ι → Val} (h : ∀ i ∈ t.observed x, x i = y i) :
    t.eval x = t.eval y := by
  induction t with
  | done _ => rfl
  | query idx next ih =>
    have hx : x idx = y idx := h idx (by simp)
    simp only [eval_query, ← hx]
    exact ih (x idx) fun i hi ↦ h i (by simp [hi])

/-- **Obliviousness of observed indices**: if `x` and `y` agree on every index observed by `t` on
`x`, then `t` observes the exact same set of indices on `x` and `y`. -/
theorem AdaptiveQueryTree.observed_eq_of_eqOn [DecidableEq ι] (t : AdaptiveQueryTree ι Val Out)
    {x y : ι → Val} (h : ∀ i ∈ t.observed x, x i = y i) :
    t.observed x = t.observed y := by
  induction t with
  | done _ => rfl
  | query idx next ih =>
    have hx : x idx = y idx := h idx (by simp)
    simp only [observed_query, ← hx]
    congr 1
    exact ih (x idx) fun i hi ↦ h i (by simp [hi])

/-- **Obliviousness of query count**: if `x` and `y` agree on every index observed by `t` on `x`,
then `t` executes the same number of queries on `x` and `y`. -/
theorem AdaptiveQueryTree.queryCount_eq_of_eqOn [DecidableEq ι] (t : AdaptiveQueryTree ι Val Out)
    {x y : ι → Val} (h : ∀ i ∈ t.observed x, x i = y i) :
    t.queryCount x = t.queryCount y := by
  induction t with
  | done _ => rfl
  | query idx next ih =>
    have hx : x idx = y idx := h idx (by simp)
    simp only [queryCount_query, ← hx]
    congr 1
    exact ih (x idx) fun i hi ↦ h i (by simp [hi])

end Core

/-! ### 2. Combinators for Adaptive Query Trees -/

section Combinators

variable {ι ι₁ ι₂ ι₃ Val Out Out₁ Out₂ Out₃ : Type*}

/-- Sequential monadic composition of adaptive query trees: run `t` to obtain `out`, then continue
with `k out`. -/
@[expose] def AdaptiveQueryTree.bind (t : AdaptiveQueryTree ι Val Out₁)
    (k : Out₁ → AdaptiveQueryTree ι Val Out₂) : AdaptiveQueryTree ι Val Out₂ :=
  match t with
  | .done out => k out
  | .query idx next => .query idx fun v ↦ (next v).bind k

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.AdaptiveQueryTree.bind`. -/
lemma AdaptiveQueryTree.bind_def (t : AdaptiveQueryTree ι Val Out₁)
    (k : Out₁ → AdaptiveQueryTree ι Val Out₂) :
    t.bind k = match t with
      | .done out => k out
      | .query idx next => .query idx fun v ↦ (next v).bind k := by
  cases t <;> rfl

/-- Binding a terminal leaf passes its output directly to the continuation `k`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.bind_done (out : Out₁) (k : Out₁ → AdaptiveQueryTree ι Val Out₂) :
    (AdaptiveQueryTree.done out : AdaptiveQueryTree ι Val Out₁).bind k = k out := rfl

/-- Binding a query node distributes `bind` into each branch continuation. -/
@[simp, grind =]
lemma AdaptiveQueryTree.bind_query (idx : ι) (next : Val → AdaptiveQueryTree ι Val Out₁)
    (k : Out₁ → AdaptiveQueryTree ι Val Out₂) :
    (AdaptiveQueryTree.query idx next).bind k = .query idx fun v ↦ (next v).bind k := rfl

/-- Evaluating `t.bind k` evaluates `k` at the output of `t`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.eval_bind (t : AdaptiveQueryTree ι Val Out₁)
    (k : Out₁ → AdaptiveQueryTree ι Val Out₂) (x : ι → Val) :
    (t.bind k).eval x = (k (t.eval x)).eval x := by
  induction t with
  | done _ => rfl
  | query idx next ih => simp [ih]

/-- The query count of `t.bind k` is the sum of the query counts of `t` and `k (t.eval x)`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.queryCount_bind (t : AdaptiveQueryTree ι Val Out₁)
    (k : Out₁ → AdaptiveQueryTree ι Val Out₂) (x : ι → Val) :
    (t.bind k).queryCount x = t.queryCount x + (k (t.eval x)).queryCount x := by
  induction t with
  | done _ => simp
  | query idx next ih => simp [ih, add_assoc]

/-- The observed set of `t.bind k` is the union of the observed sets of `t` and
`k (t.eval x)`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.observed_bind [DecidableEq ι] (t : AdaptiveQueryTree ι Val Out₁)
    (k : Out₁ → AdaptiveQueryTree ι Val Out₂) (x : ι → Val) :
    (t.bind k).observed x = t.observed x ∪ (k (t.eval x)).observed x := by
  induction t with
  | done _ => simp
  | query idx next ih => simp [ih, Finset.insert_union]

/-- Associativity of `PaperLib.ProbabilityTheory.AdaptiveQueryTree.bind`. -/
lemma AdaptiveQueryTree.bind_assoc (t : AdaptiveQueryTree ι Val Out₁)
    (k₁ : Out₁ → AdaptiveQueryTree ι Val Out₂) (k₂ : Out₂ → AdaptiveQueryTree ι Val Out₃) :
    (t.bind k₁).bind k₂ = t.bind fun o ↦ (k₁ o).bind k₂ := by
  induction t with
  | done _ => rfl
  | query idx next ih => simp [ih]

/-- Pull back an adaptive query tree over `ι₁` along an index map `f : ι₁ → ι₂`. -/
@[expose] def AdaptiveQueryTree.liftIdx (f : ι₁ → ι₂) (t : AdaptiveQueryTree ι₁ Val Out) :
    AdaptiveQueryTree ι₂ Val Out :=
  match t with
  | .done out => .done out
  | .query idx next => .query (f idx) fun v ↦ (next v).liftIdx f

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.AdaptiveQueryTree.liftIdx`. -/
lemma AdaptiveQueryTree.liftIdx_def (f : ι₁ → ι₂) (t : AdaptiveQueryTree ι₁ Val Out) :
    t.liftIdx f = match t with
      | .done out => .done out
      | .query idx next => .query (f idx) fun v ↦ (next v).liftIdx f := by
  cases t <;> rfl

/-- Lifting indices across a terminal leaf preserves the leaf. -/
@[simp, grind =]
lemma AdaptiveQueryTree.liftIdx_done (f : ι₁ → ι₂) (out : Out) :
    (AdaptiveQueryTree.done out : AdaptiveQueryTree ι₁ Val Out).liftIdx f = .done out := rfl

/-- Lifting indices across a query node maps the queried index by `f`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.liftIdx_query (f : ι₁ → ι₂) (idx : ι₁)
    (next : Val → AdaptiveQueryTree ι₁ Val Out) :
    (AdaptiveQueryTree.query idx next).liftIdx f = .query (f idx) fun v ↦ (next v).liftIdx f :=
  rfl

/-- Evaluating `t.liftIdx f` on `x` agrees with evaluating `t` on `fun i ↦ x (f i)`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.eval_liftIdx (f : ι₁ → ι₂) (t : AdaptiveQueryTree ι₁ Val Out)
    (x : ι₂ → Val) :
    (t.liftIdx f).eval x = t.eval fun i ↦ x (f i) := by
  induction t with
  | done _ => rfl
  | query idx next ih => simp [ih]

/-- Lifting indices preserves the path query count on `fun i ↦ x (f i)`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.queryCount_liftIdx (f : ι₁ → ι₂) (t : AdaptiveQueryTree ι₁ Val Out)
    (x : ι₂ → Val) :
    (t.liftIdx f).queryCount x = t.queryCount fun i ↦ x (f i) := by
  induction t with
  | done _ => rfl
  | query idx next ih => simp [ih]

/-- The observed indices of `t.liftIdx f` on `x` equal the image under `f` of the observed indices
of `t` on `fun i ↦ x (f i)`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.observed_liftIdx [DecidableEq ι₁] [DecidableEq ι₂] (f : ι₁ → ι₂)
    (t : AdaptiveQueryTree ι₁ Val Out) (x : ι₂ → Val) :
    (t.liftIdx f).observed x = (t.observed fun i ↦ x (f i)).image f := by
  induction t with
  | done _ => simp
  | query idx next ih => simp [ih, Finset.image_insert]

/-- Lifting along the identity map leaves an adaptive query tree unchanged. -/
@[simp, grind =]
lemma AdaptiveQueryTree.liftIdx_id (t : AdaptiveQueryTree ι Val Out) :
    t.liftIdx id = t := by
  induction t with
  | done _ => rfl
  | query idx next ih => simp [ih]

/-- Functoriality of `PaperLib.ProbabilityTheory.AdaptiveQueryTree.liftIdx` under composition. -/
@[simp, grind =]
lemma AdaptiveQueryTree.liftIdx_comp (g : ι₂ → ι₃) (f : ι₁ → ι₂)
    (t : AdaptiveQueryTree ι₁ Val Out) :
    (t.liftIdx f).liftIdx g = t.liftIdx (g ∘ f) := by
  induction t with
  | done _ => rfl
  | query idx next ih => simp [ih]

/-- Non-adaptively query a list of indices `qs : List ι` in order, then pass the list of
responses to `k`. -/
@[expose] def AdaptiveQueryTree.queryList (qs : List ι)
    (k : List Val → AdaptiveQueryTree ι Val Out) : AdaptiveQueryTree ι Val Out :=
  match qs with
  | [] => k []
  | q :: qs' => .query q fun v ↦ queryList qs' fun vs ↦ k (v :: vs)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.AdaptiveQueryTree.queryList`. -/
lemma AdaptiveQueryTree.queryList_def (qs : List ι)
    (k : List Val → AdaptiveQueryTree ι Val Out) :
    AdaptiveQueryTree.queryList qs k = match qs with
      | [] => k []
      | q :: qs' => .query q fun v ↦ queryList qs' fun vs ↦ k (v :: vs) := by
  cases qs <;> rfl

/-- Querying the empty list immediately invokes the continuation `k []`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.queryList_nil (k : List Val → AdaptiveQueryTree ι Val Out) :
    AdaptiveQueryTree.queryList [] k = k [] := rfl

/-- Querying `q :: qs` queries `q` and prepends its answer to the remaining responses. -/
@[simp, grind =]
lemma AdaptiveQueryTree.queryList_cons (q : ι) (qs : List ι)
    (k : List Val → AdaptiveQueryTree ι Val Out) :
    AdaptiveQueryTree.queryList (q :: qs) k =
      .query q fun v ↦ queryList qs fun vs ↦ k (v :: vs) := rfl

/-- Evaluating `queryList qs k` on `x` evaluates `k (qs.map x)` on `x`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.eval_queryList (qs : List ι)
    (k : List Val → AdaptiveQueryTree ι Val Out) (x : ι → Val) :
    (AdaptiveQueryTree.queryList qs k).eval x = (k (qs.map x)).eval x := by
  induction qs generalizing k with
  | nil => rfl
  | cons q qs ih => simp [ih]

/-- The query count of `queryList qs k` is `qs.length` plus the query count of `k (qs.map x)`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.queryCount_queryList (qs : List ι)
    (k : List Val → AdaptiveQueryTree ι Val Out) (x : ι → Val) :
    (AdaptiveQueryTree.queryList qs k).queryCount x = qs.length + (k (qs.map x)).queryCount x := by
  induction qs generalizing k with
  | nil => simp
  | cons q qs ih => simp [ih]; omega

/-- The observed set of `queryList qs k` is `qs.toFinset` union the observed set of
`k (qs.map x)`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.observed_queryList [DecidableEq ι] (qs : List ι)
    (k : List Val → AdaptiveQueryTree ι Val Out) (x : ι → Val) :
    (AdaptiveQueryTree.queryList qs k).observed x = qs.toFinset ∪ (k (qs.map x)).observed x := by
  induction qs generalizing k with
  | nil => simp
  | cons q qs ih => simp [ih, Finset.insert_union]

/-- Non-adaptively query `m` indices `qs : Fin m → ι` in order, then pass the response vector
`Fin m → Val` to `k`. -/
@[expose] def AdaptiveQueryTree.queryFin :
    {m : ℕ} → (Fin m → ι) → ((Fin m → Val) → AdaptiveQueryTree ι Val Out) →
      AdaptiveQueryTree ι Val Out
  | 0, _, k => k Fin.elim0
  | _ + 1, qs, k =>
    .query (qs 0) fun v ↦ queryFin (fun i ↦ qs i.succ) fun vs ↦ k (Fin.cons v vs)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.AdaptiveQueryTree.queryFin`. -/
lemma AdaptiveQueryTree.queryFin_def {m : ℕ} (qs : Fin m → ι)
    (k : (Fin m → Val) → AdaptiveQueryTree ι Val Out) :
    AdaptiveQueryTree.queryFin qs k = match m, qs, k with
      | 0, _, k => k Fin.elim0
      | _ + 1, qs, k =>
        .query (qs 0) fun v ↦ queryFin (fun i ↦ qs i.succ) fun vs ↦ k (Fin.cons v vs) := by
  cases m <;> rfl

/-- Querying zero indices immediately invokes `k Fin.elim0`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.queryFin_zero (qs : Fin 0 → ι)
    (k : (Fin 0 → Val) → AdaptiveQueryTree ι Val Out) :
    AdaptiveQueryTree.queryFin qs k = k Fin.elim0 := rfl

/-- Querying `m + 1` indices queries `qs 0` and recurses on the tail `fun i ↦ qs i.succ`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.queryFin_succ {m : ℕ} (qs : Fin (m + 1) → ι)
    (k : (Fin (m + 1) → Val) → AdaptiveQueryTree ι Val Out) :
    AdaptiveQueryTree.queryFin qs k =
      .query (qs 0) fun v ↦ queryFin (fun i ↦ qs i.succ) fun vs ↦ k (Fin.cons v vs) := rfl

private lemma fin_cons_succ_eq {m : ℕ} (qs : Fin (m + 1) → ι) (x : ι → Val) :
    Fin.cons (x (qs 0)) (fun i : Fin m ↦ x (qs i.succ)) = fun i ↦ x (qs i) := by
  ext i
  cases i using Fin.cases <;> rfl

/-- Evaluating `queryFin qs k` on `x` evaluates `k (fun i ↦ x (qs i))` on `x`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.eval_queryFin {m : ℕ} (qs : Fin m → ι)
    (k : (Fin m → Val) → AdaptiveQueryTree ι Val Out) (x : ι → Val) :
    (AdaptiveQueryTree.queryFin qs k).eval x = (k fun i ↦ x (qs i)).eval x := by
  induction m with
  | zero =>
    have h0 : (fun i : Fin 0 ↦ x (qs i)) = Fin.elim0 := Subsingleton.elim _ _
    simp [h0]
  | succ m ih => simp only [queryFin_succ, eval_query, ih, fin_cons_succ_eq]

/-- The query count of `queryFin qs k` is `m` plus the query count of `k (fun i ↦ x (qs i))`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.queryCount_queryFin {m : ℕ} (qs : Fin m → ι)
    (k : (Fin m → Val) → AdaptiveQueryTree ι Val Out) (x : ι → Val) :
    (AdaptiveQueryTree.queryFin qs k).queryCount x = m + (k fun i ↦ x (qs i)).queryCount x := by
  induction m with
  | zero =>
    have h0 : (fun i : Fin 0 ↦ x (qs i)) = Fin.elim0 := Subsingleton.elim _ _
    simp [h0]
  | succ m ih =>
    simp only [queryFin_succ, queryCount_query, ih, fin_cons_succ_eq]
    omega

/-- The observed set of `queryFin qs k` is the image `Finset.univ.image qs` union the observed
set of `k (fun i ↦ x (qs i))`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.observed_queryFin [DecidableEq ι] {m : ℕ} (qs : Fin m → ι)
    (k : (Fin m → Val) → AdaptiveQueryTree ι Val Out) (x : ι → Val) :
    (AdaptiveQueryTree.queryFin qs k).observed x =
      Finset.univ.image qs ∪ (k fun i ↦ x (qs i)).observed x := by
  induction m with
  | zero =>
    have h0 : (fun i : Fin 0 ↦ x (qs i)) = Fin.elim0 := Subsingleton.elim _ _
    simp [h0]
  | succ m ih =>
    simp only [queryFin_succ, observed_query, ih, fin_cons_succ_eq]
    rw [← Finset.insert_union]
    congr 1
    ext a
    simp [Fin.exists_fin_succ, eq_comm]

/-- Sequentially compose `N` adaptive state-transition query trees `step 0, ..., step (N - 1)`
starting from `init : S`. -/
@[expose] def AdaptiveQueryTree.seqFin :
    {N : ℕ} → {S : Type*} → S → (Fin N → S → AdaptiveQueryTree ι Val S) →
      AdaptiveQueryTree ι Val S
  | 0, _, init, _ => .done init
  | _ + 1, _, init, step => (step 0 init).bind fun s₁ ↦ seqFin s₁ fun j ↦ step j.succ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.AdaptiveQueryTree.seqFin`. -/
lemma AdaptiveQueryTree.seqFin_def {N : ℕ} {S : Type*} (init : S)
    (step : Fin N → S → AdaptiveQueryTree ι Val S) :
    AdaptiveQueryTree.seqFin init step = match N, init, step with
      | 0, init, _ => .done init
      | _ + 1, init, step => (step 0 init).bind fun s₁ ↦ seqFin s₁ fun j ↦ step j.succ := by
  cases N <;> rfl

/-- Zero-step sequential composition immediately returns `init`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.seqFin_zero {S : Type*} (init : S)
    (step : Fin 0 → S → AdaptiveQueryTree ι Val S) :
    AdaptiveQueryTree.seqFin (ι := ι) (Val := Val) init step = .done init := rfl

/-- Successor-step sequential composition executes `step 0 init` and feeds its output into the
remaining `N` steps. -/
@[simp, grind =]
lemma AdaptiveQueryTree.seqFin_succ {N : ℕ} {S : Type*} (init : S)
    (step : Fin (N + 1) → S → AdaptiveQueryTree ι Val S) :
    AdaptiveQueryTree.seqFin init step =
      (step 0 init).bind fun s₁ ↦ seqFin s₁ fun j ↦ step j.succ := rfl

/-- Evaluating `seqFin init step` on `x` equals `Fin.foldl N (fun s j ↦ (step j s).eval x)
init`. -/
@[simp, grind =]
lemma AdaptiveQueryTree.eval_seqFin {N : ℕ} {S : Type*} (init : S)
    (step : Fin N → S → AdaptiveQueryTree ι Val S) (x : ι → Val) :
    (AdaptiveQueryTree.seqFin init step).eval x =
      Fin.foldl N (fun s j ↦ (step j s).eval x) init := by
  induction N generalizing init with
  | zero => simp [Fin.foldl_zero]
  | succ N ih => simp [Fin.foldl_succ, ih]

/-- Query-count recurrence for `seqFin` at `N + 1` steps. -/
lemma AdaptiveQueryTree.queryCount_seqFin_succ {N : ℕ} {S : Type*} (init : S)
    (step : Fin (N + 1) → S → AdaptiveQueryTree ι Val S) (x : ι → Val) :
    (AdaptiveQueryTree.seqFin init step).queryCount x =
      (step 0 init).queryCount x +
        (AdaptiveQueryTree.seqFin ((step 0 init).eval x) fun j ↦ step j.succ).queryCount x := by
  simp

/-- Observed-set recurrence for `seqFin` at `N + 1` steps. -/
lemma AdaptiveQueryTree.observed_seqFin_succ [DecidableEq ι] {N : ℕ} {S : Type*} (init : S)
    (step : Fin (N + 1) → S → AdaptiveQueryTree ι Val S) (x : ι → Val) :
    (AdaptiveQueryTree.seqFin init step).observed x =
      (step 0 init).observed x ∪
        (AdaptiveQueryTree.seqFin ((step 0 init).eval x) fun j ↦ step j.succ).observed x := by
  simp

/-- Per-step query-count upper bound for `seqFin` with step-dependent budgets `B : Fin N → ℕ`. -/
theorem AdaptiveQueryTree.queryCount_seqFin_le_sum {N : ℕ} {S : Type*} (init : S)
    (step : Fin N → S → AdaptiveQueryTree ι Val S) (x : ι → Val) (B : Fin N → ℕ)
    (hB : ∀ (j : Fin N) (s : S), (step j s).queryCount x ≤ B j) :
    (AdaptiveQueryTree.seqFin init step).queryCount x ≤ ∑ j : Fin N, B j := by
  induction N generalizing init with
  | zero => simp
  | succ N ih =>
    rw [queryCount_seqFin_succ, Fin.sum_univ_succ]
    exact Nat.add_le_add (hB 0 init)
      (ih ((step 0 init).eval x) (fun j ↦ step j.succ) (fun j ↦ B j.succ)
        fun j s ↦ hB j.succ s)

/-- Uniform per-step query-count upper bound for `seqFin`: if every step makes at most `B`
queries on `x`, then `seqFin init step` makes at most `N * B` queries on `x`. -/
theorem AdaptiveQueryTree.queryCount_seqFin_le {N : ℕ} {S : Type*} (init : S)
    (step : Fin N → S → AdaptiveQueryTree ι Val S) (x : ι → Val) (B : ℕ)
    (hB : ∀ (j : Fin N) (s : S), (step j s).queryCount x ≤ B) :
    (AdaptiveQueryTree.seqFin init step).queryCount x ≤ N * B := by
  simpa using AdaptiveQueryTree.queryCount_seqFin_le_sum init step x (fun _ ↦ B) hB

end Combinators

/-! ### 3. Sequential Product-Measure Supermartingales and Stopping-Time Bounds -/

section SequentialSupermartingale

/-- Sequential state trajectory after `k` steps of `step` driven by a coordinate sample
`ω : (i : Fin N) → α i`. For `k ≥ N`, the state freezes at step `N`. -/
@[expose] def seqRun {N : ℕ} {α : Fin N → Type*} {S : Type*} (init : S)
    (step : (j : Fin N) → S → α j → S) : ℕ → ((i : Fin N) → α i) → S
  | 0, _ => init
  | k + 1, ω =>
    if hk : k < N then step ⟨k, hk⟩ (seqRun init step k ω) (ω ⟨k, hk⟩) else seqRun init step k ω

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.seqRun`. -/
lemma seqRun_def {N : ℕ} {α : Fin N → Type*} {S : Type*} (init : S)
    (step : (j : Fin N) → S → α j → S) (k : ℕ) (ω : (i : Fin N) → α i) :
    seqRun init step k ω = match k with
      | 0 => init
      | k + 1 =>
        if hk : k < N then step ⟨k, hk⟩ (seqRun init step k ω) (ω ⟨k, hk⟩)
        else seqRun init step k ω := by
  cases k <;> rfl

/-- At step `0`, `seqRun` equals the initial state `init`. -/
@[simp, grind =]
lemma seqRun_zero {N : ℕ} {α : Fin N → Type*} {S : Type*} (init : S)
    (step : (j : Fin N) → S → α j → S) (ω : (i : Fin N) → α i) :
    seqRun init step 0 ω = init := rfl

/-- At step `k + 1` with `k < N`, `seqRun` applies `step ⟨k, hk⟩` to the previous state and
coordinate `ω ⟨k, hk⟩`. -/
@[simp, grind =]
lemma seqRun_succ_of_lt {N : ℕ} {α : Fin N → Type*} {S : Type*} (init : S)
    (step : (j : Fin N) → S → α j → S) {k : ℕ} (hk : k < N) (ω : (i : Fin N) → α i) :
    seqRun init step (k + 1) ω = step ⟨k, hk⟩ (seqRun init step k ω) (ω ⟨k, hk⟩) := by
  simp [seqRun, hk]

/-- For `N ≤ k`, `seqRun` stays constant at step `k + 1`. -/
lemma seqRun_succ_of_le {N : ℕ} {α : Fin N → Type*} {S : Type*} (init : S)
    (step : (j : Fin N) → S → α j → S) {k : ℕ} (hk : N ≤ k) (ω : (i : Fin N) → α i) :
    seqRun init step (k + 1) ω = seqRun init step k ω := by
  simp [seqRun, Nat.not_lt.mpr hk]

private lemma seqRun_eq_foldl_aux {N : ℕ} {α : Fin N → Type*} {S : Type*} (init : S)
    (step : (j : Fin N) → S → α j → S) (k : ℕ) (hk : k ≤ N) (ω : (i : Fin N) → α i) :
    seqRun init step k ω =
      Fin.foldl k (fun s j ↦ step ⟨j.val, j.isLt.trans_le hk⟩ s (ω ⟨j.val,
        j.isLt.trans_le hk⟩)) init := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < N := hk
    rw [seqRun_succ_of_lt init step hk_lt, Fin.foldl_succ_last, ih hk_lt.le]
    rfl

/-- At horizon `N`, `seqRun init step N ω` coincides with `Fin.foldl` over `j : Fin N`. -/
theorem seqRun_eq_foldl {N : ℕ} {α : Fin N → Type*} {S : Type*} (init : S)
    (step : (j : Fin N) → S → α j → S) (ω : (i : Fin N) → α i) :
    seqRun init step N ω = Fin.foldl N (fun s j ↦ step j s (ω j)) init :=
  seqRun_eq_foldl_aux init step N le_rfl ω

/-- Prefix invariance of `seqRun`: `seqRun init step k ω` depends only on coordinates `i` with
`i.1 < k`. -/
theorem seqRun_eq_of_eq_lt {N : ℕ} {α : Fin N → Type*} {S : Type*} (init : S)
    (step : (j : Fin N) → S → α j → S) {k : ℕ} {ω₁ ω₂ : (i : Fin N) → α i}
    (h : ∀ i : Fin N, i.val < k → ω₁ i = ω₂ i) :
    seqRun init step k ω₁ = seqRun init step k ω₂ := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < N
    · rw [seqRun_succ_of_lt init step hk, seqRun_succ_of_lt init step hk,
        ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · have hle : N ≤ k := Nat.not_lt.mp hk
      rw [seqRun_succ_of_le init step hle, seqRun_succ_of_le init step hle]
      exact ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)

/-- Independence from later coordinates via `Fin.insertNth`: for `k ≤ j.1`, replacing the
`j`-th coordinate in `j.insertNth · ω` leaves `seqRun init step k` unchanged. -/
theorem seqRun_insertNth_of_le {n : ℕ} {α : Fin (n + 1) → Type*} {S : Type*} (init : S)
    (step : (j : Fin (n + 1)) → S → α j → S) {k : ℕ} {j : Fin (n + 1)} (hk : k ≤ j.val)
    (a b : α j) (ω : ∀ i : Fin n, α (j.succAbove i)) :
    seqRun init step k (j.insertNth a ω) = seqRun init step k (j.insertNth b ω) := by
  refine seqRun_eq_of_eq_lt init step fun i hi ↦ ?_
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
  · exact False.elim (Nat.not_lt.mpr hk hi)
  · simp

/-- Prefix invariance with `Fin.removeNth`: for `k ≤ j.1`, `seqRun init step k` on
`j.insertNth a (j.removeNth ω)` equals `seqRun init step k ω`. -/
theorem seqRun_insertNth_removeNth_of_le {n : ℕ} {α : Fin (n + 1) → Type*} {S : Type*} (init : S)
    (step : (j : Fin (n + 1)) → S → α j → S) {k : ℕ} {j : Fin (n + 1)} (hk : k ≤ j.val)
    (a : α j) (ω : ∀ i : Fin (n + 1), α i) :
    seqRun init step k (j.insertNth a (j.removeNth ω)) = seqRun init step k ω := by
  refine seqRun_eq_of_eq_lt init step fun i hi ↦ ?_
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨m, rfl⟩
  · exact False.elim (Nat.not_lt.mpr hk hi)
  · simp [Fin.removeNth_apply]

/-- Single-step expectation monotonicity for `seqRun` along coordinate `k < N`. -/
private lemma integral_seqRun_succ_le {N : ℕ} {α : Fin N → Type*} {S : Type*}
    [∀ i, MeasurableSpace (α i)] (μ : (i : Fin N) → Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] (init : S) (step : (j : Fin N) → S → α j → S)
    (Φ : S → ℝ) {k : ℕ} (hk : k < N)
    (h_int_k : Integrable (fun ω ↦ Φ (seqRun init step k ω)) (Measure.pi μ))
    (h_int_succ : Integrable (fun ω ↦ Φ (seqRun init step (k + 1) ω)) (Measure.pi μ))
    (h_step : ∀ s : S, ∫ a, Φ (step ⟨k, hk⟩ s a) ∂(μ ⟨k, hk⟩) ≤ Φ s) :
    ∫ ω, Φ (seqRun init step (k + 1) ω) ∂(Measure.pi μ) ≤
      ∫ ω, Φ (seqRun init step k ω) ∂(Measure.pi μ) := by
  cases N with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n =>
    let j : Fin (n + 1) := ⟨k, hk⟩
    let π' : Measure (∀ i : Fin n, α (j.succAbove i)) :=
      Measure.pi fun i ↦ μ (j.succAbove i)
    have mp := MeasureTheory.measurePreserving_piFinSuccAbove μ j
    obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure (μ j)
    have hf_prod : Integrable (fun p : α j × (∀ i : Fin n, α (j.succAbove i)) ↦
        Φ (seqRun init step (k + 1) (j.insertNth p.1 p.2))) ((μ j).prod π') := by
      simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply] using mp.symm.integrable_comp_of_integrable h_int_succ
    have hg_prod : Integrable (fun p : α j × (∀ i : Fin n, α (j.succAbove i)) ↦
        Φ (seqRun init step k (j.insertNth p.1 p.2))) ((μ j).prod π') := by
      simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv_apply] using mp.symm.integrable_comp_of_integrable h_int_k
    have hL : ∫ ω, Φ (seqRun init step (k + 1) ω) ∂(Measure.pi μ) =
        ∫ ω', ∫ a, Φ (seqRun init step (k + 1) (j.insertNth a ω')) ∂(μ j) ∂π' := by
      rw [← mp.symm.integral_comp']
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      exact integral_prod_symm _ hf_prod
    have hR : ∫ ω, Φ (seqRun init step k ω) ∂(Measure.pi μ) =
        ∫ ω', ∫ a, Φ (seqRun init step k (j.insertNth a ω')) ∂(μ j) ∂π' := by
      rw [← mp.symm.integral_comp']
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      exact integral_prod_symm _ hg_prod
    rw [hL, hR]
    refine integral_mono hf_prod.integral_prod_right hg_prod.integral_prod_right fun ω' ↦ ?_
    let s₀ : S := seqRun init step k (j.insertNth a₀ ω')
    have h_lhs : (fun a ↦ Φ (seqRun init step (k + 1) (j.insertNth a ω'))) =
        fun a ↦ Φ (step j s₀ a) := by
      funext a
      rw [seqRun_succ_of_lt init step hk,
        seqRun_insertNth_of_le init step (le_rfl : k ≤ j.val) a a₀ ω',
        Fin.insertNth_apply_same]
    have h_rhs : (fun a ↦ Φ (seqRun init step k (j.insertNth a ω'))) = fun _ ↦ Φ s₀ := by
      funext a
      rw [seqRun_insertNth_of_le init step (le_rfl : k ≤ j.val) a a₀ ω']
    rw [h_lhs, h_rhs, integral_const, probReal_univ, one_smul]
    exact h_step s₀

/-- **Sequential product-measure supermartingale theorem**: if `Φ ∘ step j s` has conditional
expectation at most `Φ s` under `μ j` at every step `j : Fin N` and state `s : S`, and all
intermediate potentials `Φ ∘ seqRun init step k` (`k ≤ N`) are integrable under `Measure.pi μ`,
then the terminal expectation is at most `Φ init`. -/
theorem integral_seqRun_le_of_step {N : ℕ} {α : Fin N → Type*} {S : Type*}
    [∀ i, MeasurableSpace (α i)] (μ : (i : Fin N) → Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] (init : S) (step : (j : Fin N) → S → α j → S)
    (Φ : S → ℝ)
    (h_int : ∀ k ≤ N, Integrable (fun ω ↦ Φ (seqRun init step k ω)) (Measure.pi μ))
    (h_step : ∀ (j : Fin N) (s : S),
      Integrable (fun a ↦ Φ (step j s a)) (μ j) ∧ ∫ a, Φ (step j s a) ∂(μ j) ≤ Φ s) :
    ∫ ω, Φ (seqRun init step N ω) ∂(Measure.pi μ) ≤ Φ init := by
  have h_prefix : ∀ k ≤ N, ∫ ω, Φ (seqRun init step k ω) ∂(Measure.pi μ) ≤ Φ init := by
    intro k hk
    induction k with
    | zero => simp only [seqRun_zero, integral_const, probReal_univ, one_smul, le_refl]
    | succ k ih =>
      have hk_lt : k < N := hk
      have h_step_k : ∫ ω, Φ (seqRun init step (k + 1) ω) ∂(Measure.pi μ) ≤
          ∫ ω, Φ (seqRun init step k ω) ∂(Measure.pi μ) :=
        integral_seqRun_succ_le μ init step Φ hk_lt (h_int k hk_lt.le) (h_int (k + 1) hk)
          fun s ↦ (h_step ⟨k, hk_lt⟩ s).2
      exact h_step_k.trans (ih hk_lt.le)
  exact h_prefix N le_rfl

/-- **Finite discrete supermartingale specialization**: when every coordinate space `α i` is
finite with discrete measurable space, integrability holds automatically and
`integral_seqRun_le_of_step` requires only the one-step conditional expectation bound. -/
theorem integral_seqRun_le_of_step_finite {N : ℕ} {α : Fin N → Type*} {S : Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, DiscreteMeasurableSpace (α i)]
    (μ : (i : Fin N) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (init : S)
    (step : (j : Fin N) → S → α j → S) (Φ : S → ℝ)
    (h_step : ∀ (j : Fin N) (s : S), ∫ a, Φ (step j s a) ∂(μ j) ≤ Φ s) :
    ∫ ω, Φ (seqRun init step N ω) ∂(Measure.pi μ) ≤ Φ init :=
  integral_seqRun_le_of_step μ init step Φ (fun _ _ ↦ Integrable.of_finite)
    fun j s ↦ ⟨Integrable.of_finite, h_step j s⟩

/-- **Rank-budget stopping-time bound**: if failure (`ok s = false`) is absorbing, reaching
`maxRank ≤ rank s` stabilizes `ok = true` without decreasing `rank`, and every prior live step
either is passive (preserving `ok = true` without decreasing `rank`) or is active (failing with
probability at most `p` and strictly incrementing `rank` on survival), then the terminal failure
probability is at most `maxRank * p`. -/
theorem measureReal_seqRun_fail_le_of_rankBudget {N : ℕ} {α : Fin N → Type*} {S : Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, DiscreteMeasurableSpace (α i)]
    (μ : (i : Fin N) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (init : S)
    (step : (j : Fin N) → S → α j → S) (ok : S → Bool) (rank : S → ℕ)
    (maxRank : ℕ) (p : ℝ) (hp : 0 ≤ p)
    (h_init_ok : ok init = true) (h_init_rank : rank init = 0)
    (h_fail_absorbing : ∀ (j : Fin N) (s : S) (a : α j), ok s = false → ok (step j s a) = false)
    (h_budget_full : ∀ (j : Fin N) (s : S), ok s = true → maxRank ≤ rank s →
      ∀ a : α j, ok (step j s a) = true ∧ rank s ≤ rank (step j s a))
    (h_step_budget : ∀ (j : Fin N) (s : S), ok s = true → rank s < maxRank →
      (∀ a : α j, ok (step j s a) = true ∧ rank s ≤ rank (step j s a)) ∨
        ((μ j).real {a | ok (step j s a) = false} ≤ p ∧
          ∀ a : α j, ok (step j s a) = true → rank s + 1 ≤ rank (step j s a))) :
    (Measure.pi μ).real {ω | ok (seqRun init step N ω) = false} ≤ (maxRank : ℝ) * p := by
  let Φ : S → ℝ := fun s ↦ if ok s = false then 1 else ((maxRank - rank s : ℕ) : ℝ) * p
  have hΦ_init : Φ init = (maxRank : ℝ) * p := by simp [Φ, h_init_ok, h_init_rank]
  have h_step_super : ∀ (j : Fin N) (s : S), ∫ a, Φ (step j s a) ∂(μ j) ≤ Φ s := by
    intro j s
    cases hs : ok s
    · have h_all : ∀ a, Φ (step j s a) = 1 := fun a ↦ by simp [Φ, h_fail_absorbing j s a hs]
      simp [Φ, hs, h_all]
    · by_cases h_full : maxRank ≤ rank s
      · have h_all : ∀ a, Φ (step j s a) = 0 := fun a ↦ by
          obtain ⟨hok, hr⟩ := h_budget_full j s hs h_full a
          simp [Φ, hok, Nat.sub_eq_zero_of_le (h_full.trans hr)]
        simp [Φ, hs, Nat.sub_eq_zero_of_le h_full, h_all]
      · have h_lt : rank s < maxRank := Nat.lt_of_not_le h_full
        rcases h_step_budget j s hs h_lt with h_passive | ⟨h_fail_p, h_rank_inc⟩
        · have h_le : ∀ a, Φ (step j s a) ≤ Φ s := fun a ↦ by
            obtain ⟨hok, hr⟩ := h_passive a
            simp only [Φ, hok, hs, Bool.true_eq_false, ↓reduceIte]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left hr maxRank)) hp
          have h_mono : ∫ a, Φ (step j s a) ∂(μ j) ≤ ∫ _a, Φ s ∂(μ j) :=
            integral_mono Integrable.of_finite Integrable.of_finite h_le
          simpa [integral_const, probReal_univ] using h_mono
        · let F : Set (α j) := {a | ok (step j s a) = false}
          have hΦ_s : Φ s = ((maxRank - rank s : ℕ) : ℝ) * p := by simp [Φ, hs]
          have h_sub_pos : 1 ≤ maxRank - rank s := Nat.sub_pos_of_lt h_lt
          have h_diff_nonneg : 0 ≤ Φ s - p := by
            rw [hΦ_s]
            have h1 : (1 : ℝ) ≤ ((maxRank - rank s : ℕ) : ℝ) := by exact_mod_cast h_sub_pos
            nlinarith
          have h_pt : ∀ a : α j,
              Φ (step j s a) ≤ F.indicator (fun _ ↦ 1) a + Fᶜ.indicator (fun _ ↦ Φ s - p) a := by
            intro a
            cases ha : ok (step j s a)
            · have haF : a ∈ F := ha
              simp [Φ, ha, haF]
            · have haFc : a ∈ Fᶜ := by simp [F, ha]
              have hr : rank s + 1 ≤ rank (step j s a) := h_rank_inc a ha
              have h_sub_le : maxRank - rank (step j s a) ≤ maxRank - rank s - 1 := by omega
              have h_cast : ((maxRank - rank (step j s a) : ℕ) : ℝ) ≤
                  ((maxRank - rank s : ℕ) : ℝ) - 1 := by
                have h_le1 : ((maxRank - rank (step j s a) : ℕ) : ℝ) ≤
                    ((maxRank - rank s - 1 : ℕ) : ℝ) := Nat.cast_le.mpr h_sub_le
                have h_cast_sub : ((maxRank - rank s - 1 : ℕ) : ℝ) =
                    ((maxRank - rank s : ℕ) : ℝ) - 1 := by
                  rw [Nat.cast_sub h_sub_pos, Nat.cast_one]
                linarith
              have h_bound : ((maxRank - rank (step j s a) : ℕ) : ℝ) * p ≤ Φ s - p := by
                rw [hΦ_s]
                nlinarith
              have haF : a ∉ F := by simp [F, ha]
              simpa [Φ, ha, haF, haFc] using h_bound
          have h_int_bound : ∫ a, Φ (step j s a) ∂(μ j) ≤
              ∫ a, F.indicator (fun _ ↦ (1 : ℝ)) a + Fᶜ.indicator (fun _ ↦ Φ s - p) a ∂(μ j) :=
            integral_mono Integrable.of_finite Integrable.of_finite h_pt
          have h_eval : ∫ a, F.indicator (fun _ ↦ (1 : ℝ)) a +
              Fᶜ.indicator (fun _ ↦ Φ s - p) a ∂(μ j) =
              (μ j).real F * 1 + (μ j).real Fᶜ * (Φ s - p) := by
            rw [integral_add Integrable.of_finite Integrable.of_finite,
              integral_indicator_const (1 : ℝ) .of_discrete,
              integral_indicator_const (Φ s - p) .of_discrete]
            simp [smul_eq_mul]
          have h_compl : (μ j).real Fᶜ = 1 - (μ j).real F := probReal_compl_eq_one_sub .of_discrete
          have h_q_nonneg : 0 ≤ (μ j).real F := measureReal_nonneg
          rw [h_eval, h_compl] at h_int_bound
          nlinarith
  have h_sup : ∫ ω, Φ (seqRun init step N ω) ∂(Measure.pi μ) ≤ Φ init :=
    integral_seqRun_le_of_step_finite μ init step Φ h_step_super
  let E : Set ((i : Fin N) → α i) := {ω | ok (seqRun init step N ω) = false}
  have h_ind_le : ∀ ω, E.indicator (1 : ((i : Fin N) → α i) → ℝ) ω ≤
      Φ (seqRun init step N ω) := by
    intro ω
    by_cases hω : ω ∈ E
    · have hok : ok (seqRun init step N ω) = false := hω
      simp [E, hω, Φ, hok]
    · have h_nonneg : 0 ≤ Φ (seqRun init step N ω) := by
        dsimp [Φ]; split_ifs
        · exact zero_le_one
        · exact mul_nonneg (Nat.cast_nonneg _) hp
      simp [E, hω, h_nonneg]
  calc
    (Measure.pi μ).real E
        = ∫ ω, E.indicator (1 : ((i : Fin N) → α i) → ℝ) ω ∂(Measure.pi μ) :=
          (integral_indicator_one .of_discrete).symm
    _ ≤ ∫ ω, Φ (seqRun init step N ω) ∂(Measure.pi μ) :=
        integral_mono Integrable.of_finite Integrable.of_finite h_ind_le
    _ ≤ Φ init := h_sup
    _ = (maxRank : ℝ) * p := hΦ_init

/-- Absorbing failure monotonicity: once `ok (seqRun init step k₁ ω) = false`, `ok` remains
`false` at all later steps `k₂ ≥ k₁`. -/
private lemma seqRun_ok_false_mono {N : ℕ} {α : Fin N → Type*} {S : Type*} (init : S)
    (step : (j : Fin N) → S → α j → S) (ok : S → Bool)
    (h_abs : ∀ (j : Fin N) (s : S) (a : α j), ok s = false → ok (step j s a) = false)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {ω : (i : Fin N) → α i}
    (h₁ : ok (seqRun init step k₁ ω) = false) :
    ok (seqRun init step k₂ ω) = false := by
  induction k₂ with
  | zero => simpa [Nat.le_zero.mp hk] using h₁
  | succ k ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact h₁
    · have h_prev := ih (Nat.lt_succ_iff.mp hlt)
      by_cases hN : k < N
      · rw [seqRun_succ_of_lt init step hN]
        exact h_abs ⟨k, hN⟩ _ _ h_prev
      · rw [seqRun_succ_of_le init step (Nat.not_lt.mp hN)]
        exact h_prev

/-- The event that `seqRun` fails for the first time at step `j : Fin N`. -/
@[expose] def seqRunFirstFail {N : ℕ} {α : Fin N → Type*} {S : Type*} (init : S)
    (step : (j : Fin N) → S → α j → S) (ok : S → Bool) (j : Fin N) :
    Set ((i : Fin N) → α i) :=
  {ω | ok (seqRun init step j.val ω) = true ∧ ok (seqRun init step (j.val + 1) ω) = false}

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.seqRunFirstFail`. -/
lemma seqRunFirstFail_def {N : ℕ} {α : Fin N → Type*} {S : Type*} (init : S)
    (step : (j : Fin N) → S → α j → S) (ok : S → Bool) (j : Fin N) :
    seqRunFirstFail init step ok j =
      {ω | ok (seqRun init step j.val ω) = true ∧ ok (seqRun init step (j.val + 1) ω) = false} :=
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.seqRunFirstFail`. -/
@[simp, grind =]
lemma mem_seqRunFirstFail_iff {N : ℕ} {α : Fin N → Type*} {S : Type*} {init : S}
    {step : (j : Fin N) → S → α j → S} {ok : S → Bool} {j : Fin N}
    {ω : (i : Fin N) → α i} :
    ω ∈ seqRunFirstFail init step ok j ↔
      ok (seqRun init step j.val ω) = true ∧ ok (seqRun init step (j.val + 1) ω) = false :=
  Iff.rfl

/-- Decomposition of terminal failure into the union of first-failure events across steps
`j : Fin N`. -/
theorem seqRun_fail_eq_iUnion_firstFail {N : ℕ} {α : Fin N → Type*} {S : Type*} (init : S)
    (step : (j : Fin N) → S → α j → S) (ok : S → Bool)
    (h_init : ok init = true)
    (h_abs : ∀ (j : Fin N) (s : S) (a : α j), ok s = false → ok (step j s a) = false) :
    {ω | ok (seqRun init step N ω) = false} =
      ⋃ j : Fin N, seqRunFirstFail init step ok j := by
  ext ω
  simp only [Set.mem_iUnion, mem_seqRunFirstFail_iff]
  constructor
  · intro h_fail
    have h_ex : ∀ k ≤ N, ok (seqRun init step k ω) = false →
        ∃ j : Fin N, j.val < k ∧ ok (seqRun init step j.val ω) = true ∧
          ok (seqRun init step (j.val + 1) ω) = false := by
      intro k hk hfk
      induction k with
      | zero => simp [h_init] at hfk
      | succ k ih =>
        cases h_prev : ok (seqRun init step k ω)
        · obtain ⟨j, hj_lt, hj⟩ := ih (Nat.le_of_succ_le hk) h_prev
          exact ⟨j, Nat.lt_succ_of_lt hj_lt, hj⟩
        · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, h_prev, hfk⟩
    obtain ⟨j, _, hj⟩ := h_ex N le_rfl h_fail
    exact ⟨j, hj⟩
  · rintro ⟨j, _, hj_fail⟩
    exact seqRun_ok_false_mono init step ok h_abs j.isLt hj_fail

/-- The first-failure events across distinct steps `j₁ ≠ j₂` are pairwise disjoint. -/
theorem pairwise_disjoint_seqRunFirstFail {N : ℕ} {α : Fin N → Type*} {S : Type*} (init : S)
    (step : (j : Fin N) → S → α j → S) (ok : S → Bool)
    (h_abs : ∀ (j : Fin N) (s : S) (a : α j), ok s = false → ok (step j s a) = false) :
    Pairwise fun j₁ j₂ ↦
      Disjoint (seqRunFirstFail init step ok j₁) (seqRunFirstFail init step ok j₂) := by
  intro j₁ j₂ hne
  rw [Set.disjoint_left]
  intro ω h₁ h₂
  rw [mem_seqRunFirstFail_iff] at h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h_false := seqRun_ok_false_mono init step ok h_abs hlt h₁.2
    rw [h₂.1] at h_false; cases h_false
  · have h_false := seqRun_ok_false_mono init step ok h_abs hlt h₂.2
    rw [h₁.1] at h_false; cases h_false

/-- Exact sum decomposition of the terminal failure probability into first-failure probabilities
across steps `j : Fin N`. -/
theorem measureReal_seqRun_fail_eq_sum_firstFail {N : ℕ} {α : Fin N → Type*} {S : Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, DiscreteMeasurableSpace (α i)]
    (μ : (i : Fin N) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (init : S) (step : (j : Fin N) → S → α j → S) (ok : S → Bool)
    (h_init : ok init = true)
    (h_abs : ∀ (j : Fin N) (s : S) (a : α j), ok s = false → ok (step j s a) = false) :
    (Measure.pi μ).real {ω | ok (seqRun init step N ω) = false} =
      ∑ j : Fin N, (Measure.pi μ).real (seqRunFirstFail init step ok j) := by
  rw [seqRun_fail_eq_iUnion_firstFail init step ok h_init h_abs]
  exact measureReal_iUnion_fintype (pairwise_disjoint_seqRunFirstFail init step ok h_abs)
    fun _ ↦ .of_discrete

/-- Single-step conditioning bound on the first-failure event at step `j : Fin N`: if every live
state `s` fails at step `j` with probability at most `q`, then `seqRunFirstFail ... j` has
probability at most `q * P(ok (seqRun init step j.1 ω) = true)`. -/
theorem measureReal_seqRun_firstFail_le {N : ℕ} {α : Fin N → Type*} {S : Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, DiscreteMeasurableSpace (α i)]
    (μ : (i : Fin N) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (init : S) (step : (j : Fin N) → S → α j → S) (ok : S → Bool) (j : Fin N) (q : ℝ)
    (h_step : ∀ s : S, ok s = true → (μ j).real {a | ok (step j s a) = false} ≤ q) :
    (Measure.pi μ).real (seqRunFirstFail init step ok j) ≤
      q * (Measure.pi μ).real {ω | ok (seqRun init step j.val ω) = true} := by
  cases N with
  | zero => exact j.elim0
  | succ n =>
    let π' : Measure (∀ i : Fin n, α (j.succAbove i)) :=
      Measure.pi fun i ↦ μ (j.succAbove i)
    have mp := MeasureTheory.measurePreserving_piFinSuccAbove μ j
    obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure (μ j)
    let E_j : Set ((i : Fin (n + 1)) → α i) := seqRunFirstFail init step ok j
    let A_j : Set ((i : Fin (n + 1)) → α i) := {ω | ok (seqRun init step j.val ω) = true}
    have hL : (Measure.pi μ).real E_j =
        ∫ ω', ∫ a, E_j.indicator (1 : ((i : Fin (n + 1)) → α i) → ℝ)
          (j.insertNth a ω') ∂(μ j) ∂π' := by
      rw [← integral_indicator_one .of_discrete, ← mp.symm.integral_comp']
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      exact integral_prod_symm _ Integrable.of_finite
    have hR : (Measure.pi μ).real A_j =
        ∫ ω', ∫ a, A_j.indicator (1 : ((i : Fin (n + 1)) → α i) → ℝ)
          (j.insertNth a ω') ∂(μ j) ∂π' := by
      rw [← integral_indicator_one .of_discrete, ← mp.symm.integral_comp']
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      exact integral_prod_symm _ Integrable.of_finite
    rw [hL, hR, ← integral_const_mul]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun ω' ↦ ?_
    let s₀ : S := seqRun init step j.val (j.insertNth a₀ ω')
    have h_inner_R : ∫ a, A_j.indicator (1 : ((i : Fin (n + 1)) → α i) → ℝ)
        (j.insertNth a ω') ∂(μ j) = if ok s₀ = true then 1 else 0 := by
      have h_fun : (fun a ↦ A_j.indicator (1 : ((i : Fin (n + 1)) → α i) → ℝ)
          (j.insertNth a ω')) = fun _ ↦ if ok s₀ = true then 1 else 0 := by
        funext a
        have h_eq := seqRun_insertNth_of_le init step (le_rfl : j.val ≤ j.val) a a₀ ω'
        by_cases hs : ok s₀ = true
        · have hs' : ok (seqRun init step j.val (j.insertNth a₀ ω')) = true := hs
          have ha : j.insertNth a ω' ∈ A_j := by simp [A_j, h_eq, hs']
          simp [ha, hs]
        · have hs' : ok (seqRun init step j.val (j.insertNth a₀ ω')) = false :=
            Bool.eq_false_iff.mpr hs
          have ha : j.insertNth a ω' ∉ A_j := by simp [A_j, h_eq, hs']
          simp [ha, hs]
      rw [h_fun, integral_const, probReal_univ, one_smul]
    rw [h_inner_R]
    cases hs : ok s₀
    · have hs' : ok (seqRun init step j.val (j.insertNth a₀ ω')) = false := hs
      have h_zero : (fun a ↦ E_j.indicator (1 : ((i : Fin (n + 1)) → α i) → ℝ)
          (j.insertNth a ω')) = fun _ ↦ 0 := by
        funext a
        have h_eq := seqRun_insertNth_of_le init step (le_rfl : j.val ≤ j.val) a a₀ ω'
        have ha : j.insertNth a ω' ∉ E_j := by
          simp [E_j, mem_seqRunFirstFail_iff, h_eq, hs']
        simp [ha]
      simp [h_zero]
    · have hs' : ok (seqRun init step j.val (j.insertNth a₀ ω')) = true := hs
      have h_ind : (fun a ↦ E_j.indicator (1 : ((i : Fin (n + 1)) → α i) → ℝ)
          (j.insertNth a ω')) =
          {a | ok (step j s₀ a) = false}.indicator (1 : α j → ℝ) := by
        funext a
        have h_eq := seqRun_insertNth_of_le init step (le_rfl : j.val ≤ j.val) a a₀ ω'
        have h_succ : seqRun init step (j.val + 1) (j.insertNth a ω') = step j s₀ a := by
          rw [seqRun_succ_of_lt init step j.isLt, h_eq, Fin.insertNth_apply_same]
        by_cases hfail : ok (step j s₀ a) = false
        · have ha : j.insertNth a ω' ∈ E_j := by
            simp [E_j, mem_seqRunFirstFail_iff, h_eq, hs', h_succ, hfail]
          simp [ha, hfail]
        · have ha : j.insertNth a ω' ∉ E_j := by
            simp [E_j, mem_seqRunFirstFail_iff, h_succ, hfail]
          simp [ha, hfail]
      rw [h_ind, integral_indicator_one .of_discrete]
      simpa [hs] using h_step s₀ hs

/-- **Sequential stopping union bound**: if `ok init = true`, failure is absorbing, and at each
step `j : Fin N` every live state `s` fails with probability at most `p j`, then the terminal
failure probability is at most `∑ j : Fin N, p j`. -/
theorem measureReal_seqRun_stoppedFail_le {N : ℕ} {α : Fin N → Type*} {S : Type*}
    [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, DiscreteMeasurableSpace (α i)]
    (μ : (i : Fin N) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (init : S) (step : (j : Fin N) → S → α j → S) (ok : S → Bool) (p : Fin N → ℝ)
    (h_init : ok init = true)
    (h_abs : ∀ (j : Fin N) (s : S) (a : α j), ok s = false → ok (step j s a) = false)
    (h_step : ∀ (j : Fin N) (s : S), ok s = true → (μ j).real {a | ok (step j s a) = false} ≤ p j) :
    (Measure.pi μ).real {ω | ok (seqRun init step N ω) = false} ≤ ∑ j : Fin N, p j := by
  rw [measureReal_seqRun_fail_eq_sum_firstFail μ init step ok h_init h_abs]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hp_nonneg : 0 ≤ p j := measureReal_nonneg.trans (h_step j init h_init)
  have h_le : (Measure.pi μ).real (seqRunFirstFail init step ok j) ≤
      p j * (Measure.pi μ).real {ω | ok (seqRun init step j.val ω) = true} :=
    measureReal_seqRun_firstFail_le μ init step ok j (p j) (h_step j)
  exact h_le.trans (mul_le_of_le_one_right hp_nonneg measureReal_le_one)

end SequentialSupermartingale

/-! ### 4. Concrete Positive and Sharpness Witnesses on `Bool` and `Fin 2` -/

section Witnesses

/-- Positive and sharpness witness for `AdaptiveQueryTree.card_observed_le_queryCount` on
`Fin 2`: querying both coordinates `0` and `1` achieves
`(t.observed x).card = t.queryCount x = 2`. -/
theorem exists_adaptiveQueryTree_card_observed_eq_queryCount_fin_two :
    ∃ (t : AdaptiveQueryTree (Fin 2) Bool Bool) (x : Fin 2 → Bool),
      (t.observed x).card = t.queryCount x ∧ t.queryCount x = 2 := by
  let t : AdaptiveQueryTree (Fin 2) Bool Bool :=
    AdaptiveQueryTree.queryFin id fun v ↦ .done (v 0 && v 1)
  refine ⟨t, fun _ ↦ true, ?_, ?_⟩ <;> simp [t]

/-- Strict-inequality witness for `AdaptiveQueryTree.card_observed_le_queryCount` on `Fin 2`:
re-querying coordinate `0` twice yields `(t.observed x).card = 1 < 2 = t.queryCount x`. -/
theorem exists_adaptiveQueryTree_card_observed_lt_queryCount_fin_two :
    ∃ (t : AdaptiveQueryTree (Fin 2) Bool Bool) (x : Fin 2 → Bool),
      (t.observed x).card < t.queryCount x ∧ (t.observed x).card = 1 ∧ t.queryCount x = 2 := by
  let t : AdaptiveQueryTree (Fin 2) Bool Bool := .query 0 fun _ ↦ .query 0 fun v ↦ .done v
  refine ⟨t, fun _ ↦ false, ?_, ?_, ?_⟩ <;> simp [t]

/-- Positive obliviousness and uninspected-coordinate separation witness on `Fin 2 → Bool`:
a tree halting immediately when coordinate `0` is `false` agrees on two inputs differing at
coordinate `1`. -/
theorem exists_adaptiveQueryTree_oblivious_separation_fin_two :
    ∃ (t : AdaptiveQueryTree (Fin 2) Bool Bool) (x y : Fin 2 → Bool),
      x 1 ≠ y 1 ∧ (∀ i ∈ t.observed x, x i = y i) ∧
        t.eval x = t.eval y ∧ t.observed x = t.observed y ∧ t.queryCount x = t.queryCount y := by
  let t : AdaptiveQueryTree (Fin 2) Bool Bool :=
    .query 0 fun b ↦ if b then .query 1 .done else .done false
  let x : Fin 2 → Bool := fun _ ↦ false
  let y : Fin 2 → Bool := fun i ↦ if i = 0 then false else true
  have h_eqOn : ∀ i ∈ t.observed x, x i = y i := by
    intro i hi
    have hi0 : i = 0 := by simpa [t, x] using hi
    subst hi0; rfl
  refine ⟨t, x, y, by simp [x, y], h_eqOn, t.eval_eq_of_eqOn h_eqOn,
    t.observed_eq_of_eqOn h_eqOn, t.queryCount_eq_of_eqOn h_eqOn⟩

private noncomputable def fairBool : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private instance : IsProbabilityMeasure fairBool := by
  dsimp [fairBool]; infer_instance

private lemma fairBool_real_true : fairBool.real {true} = 1 / 2 :=
  bernoulliMeasure_real_apply_of_mem_of_notMem (X := Bool) (x := true) (y := false)
    ⟨1 / 2, by norm_num, by norm_num⟩ (s := {true}) .of_discrete rfl (by decide)

private lemma integral_fairBool (f : Bool → ℝ) :
    ∫ a, f a ∂fairBool = 1 / 2 * f true + 1 / 2 * f false := by
  rw [fairBool, integral_bernoulliMeasure]
  norm_num [smul_eq_mul]

private lemma pi_fin_two_real_eq (μ : Fin 2 → Measure Bool) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Set (Fin 2 → Bool)) :
    (Measure.pi μ).real S =
      ∫ a, ∫ b, S.indicator (1 : (Fin 2 → Bool) → ℝ) ![a, b] ∂(μ 1) ∂(μ 0) := by
  have mp := MeasureTheory.measurePreserving_piFinTwo μ
  rw [← integral_indicator_one .of_discrete, ← mp.symm.integral_comp']
  have h_eq : (fun p : Bool × Bool ↦
      S.indicator (1 : (Fin 2 → Bool) → ℝ) ((MeasurableEquiv.piFinTwo fun _ ↦ Bool).symm p)) =
      fun p : Bool × Bool ↦ S.indicator (1 : (Fin 2 → Bool) → ℝ) ![p.1, p.2] := by
    funext p
    have h_vec : (MeasurableEquiv.piFinTwo fun _ ↦ Bool).symm p = ![p.1, p.2] := by
      ext i; fin_cases i <;> rfl
    rw [h_vec]
  rw [h_eq]
  exact integral_prod _ Integrable.of_finite

/-- Exact sharpness witness for `measureReal_seqRun_fail_le_of_rankBudget` on `Fin 2 → Bool`:
with `N = 2`, `maxRank = 1`, step `0` passive and step `1` active with failure probability `1 / 2`,
the rank-budget bound holds with equality `1 / 2 = (1 : ℝ) * (1 / 2)`. -/
theorem exists_measureReal_seqRun_fail_eq_rankBudget_fin_two :
    ∃ (μ : Fin 2 → Measure Bool) (_ : ∀ i, IsProbabilityMeasure (μ i))
      (step : Fin 2 → (Bool × ℕ) → Bool → Bool × ℕ),
      (Measure.pi μ).real {ω | (seqRun (true, 0) step 2 ω).1 = false} = (1 : ℕ) * (1 / 2 : ℝ) := by
  let μ : Fin 2 → Measure Bool := fun _ ↦ fairBool
  let step : Fin 2 → (Bool × ℕ) → Bool → Bool × ℕ := fun j s a ↦
    if s.1 = false then (false, s.2)
    else if 1 ≤ s.2 then (true, s.2)
    else if j = 0 then (true, s.2)
    else if a = true then (false, s.2) else (true, s.2 + 1)
  have h_bound : (Measure.pi μ).real {ω | (seqRun (true, 0) step 2 ω).1 = false} ≤
      (1 : ℕ) * (1 / 2 : ℝ) := by
    refine measureReal_seqRun_fail_le_of_rankBudget μ (true, 0) step Prod.fst Prod.snd 1 (1 / 2)
      (by norm_num) rfl rfl (fun _ _ _ hs ↦ by simp [step, hs])
      (fun _ _ hs hfull _ ↦ by simp [step, hs, hfull]) fun j s hs hlt ↦ ?_
    fin_cases j
    · left; intro a; simp [step, hs]
    · right
      have h_ne : (1 : Fin 2) ≠ 0 := by decide
      have h_set : {a : Bool | (step 1 s a).1 = false} = {true} := by
        ext a; cases a <;> simp [step, hs, h_ne, Nat.not_le_of_gt hlt]
      refine ⟨?_, fun a ha ↦ ?_⟩
      · change fairBool.real {a : Bool | (step 1 s a).1 = false} ≤ 1 / 2
        rw [h_set, fairBool_real_true]
      · cases a
        · simp [step, hs, h_ne, Nat.not_le_of_gt hlt]
        · simp [step, hs, h_ne, Nat.not_le_of_gt hlt] at ha
  have h_exact : (Measure.pi μ).real {ω | (seqRun (true, 0) step 2 ω).1 = false} = 1 / 2 := by
    rw [pi_fin_two_real_eq]
    have h_ind : ∀ a b : Bool,
        ({ω | (seqRun (true, 0) step 2 ω).1 = false} : Set (Fin 2 → Bool)).indicator
          (1 : (Fin 2 → Bool) → ℝ) ![a, b] = if b = true then 1 else 0 := by
      intro a b
      cases b <;> simp [seqRun, step]
    simp_rw [h_ind, μ, integral_fairBool]
    norm_num
  refine ⟨μ, fun _ ↦ inferInstance, step, ?_⟩
  simpa using h_exact

/-- Nontrivial `maxRank = 2` positive witness for `measureReal_seqRun_fail_le_of_rankBudget` on
`Fin 2 → Bool`: two consecutive active steps each failing with probability `1 / 2` yield terminal
failure probability `3 / 4 < 2 * (1 / 2)`. -/
theorem exists_measureReal_seqRun_fail_strict_rankBudget_fin_two :
    ∃ (μ : Fin 2 → Measure Bool) (_ : ∀ i, IsProbabilityMeasure (μ i))
      (step : Fin 2 → (Bool × ℕ) → Bool → Bool × ℕ),
      (Measure.pi μ).real {ω | (seqRun (true, 0) step 2 ω).1 = false} = 3 / 4 ∧
        (Measure.pi μ).real {ω | (seqRun (true, 0) step 2 ω).1 = false} <
          (2 : ℕ) * (1 / 2 : ℝ) := by
  let μ : Fin 2 → Measure Bool := fun _ ↦ fairBool
  let step : Fin 2 → (Bool × ℕ) → Bool → Bool × ℕ := fun _ s a ↦
    if s.1 = false then (false, s.2)
    else if 2 ≤ s.2 then (true, s.2)
    else if a = true then (false, s.2) else (true, s.2 + 1)
  have h_bound : (Measure.pi μ).real {ω | (seqRun (true, 0) step 2 ω).1 = false} ≤
      (2 : ℕ) * (1 / 2 : ℝ) := by
    refine measureReal_seqRun_fail_le_of_rankBudget μ (true, 0) step Prod.fst Prod.snd 2 (1 / 2)
      (by norm_num) rfl rfl (fun _ _ _ hs ↦ by simp [step, hs])
      (fun _ _ hs hfull _ ↦ by simp [step, hs, hfull]) fun j s hs hlt ↦ ?_
    right
    have h_set : {a : Bool | (step j s a).1 = false} = {true} := by
      ext a; cases a <;> simp [step, hs, Nat.not_le_of_gt hlt]
    refine ⟨?_, fun a ha ↦ ?_⟩
    · change fairBool.real {a : Bool | (step j s a).1 = false} ≤ 1 / 2
      rw [h_set, fairBool_real_true]
    · cases a
      · simp [step, hs, Nat.not_le_of_gt hlt]
      · simp [step, hs, Nat.not_le_of_gt hlt] at ha
  have h_exact : (Measure.pi μ).real {ω | (seqRun (true, 0) step 2 ω).1 = false} = 3 / 4 := by
    rw [pi_fin_two_real_eq]
    have h_ind : ∀ a b : Bool,
        ({ω | (seqRun (true, 0) step 2 ω).1 = false} : Set (Fin 2 → Bool)).indicator
          (1 : (Fin 2 → Bool) → ℝ) ![a, b] = if a = true ∨ b = true then 1 else 0 := by
      intro a b
      cases a <;> cases b <;> simp [seqRun, step]
    simp_rw [h_ind, μ, integral_fairBool]
    norm_num
  refine ⟨μ, fun _ ↦ inferInstance, step, h_exact, ?_⟩
  linarith [h_bound]

/-- Sharpness / hypothesis-necessity witness for `measureReal_seqRun_fail_le_of_rankBudget`:
dropping the budget-full stability condition (`maxRank ≤ rank s → ok = true`) allows failure
probability `1 / 2 > (0 : ℕ) * (1 / 2)` even when `maxRank = 0`. -/
theorem exists_measureReal_seqRun_fail_gt_of_not_budgetFull_fin_two :
    ∃ (μ : Fin 2 → Measure Bool) (_ : ∀ i, IsProbabilityMeasure (μ i))
      (step : Fin 2 → Bool → Bool → Bool),
      (∀ (j : Fin 2) (s a : Bool), s = false → step j s a = false) ∧
      (∀ j : Fin 2, (μ j).real {a | step j true a = false} ≤ 1 / 2) ∧
      (0 : ℕ) * (1 / 2 : ℝ) < (Measure.pi μ).real {ω | seqRun true step 2 ω = false} := by
  let μ : Fin 2 → Measure Bool := fun _ ↦ fairBool
  let step : Fin 2 → Bool → Bool → Bool := fun j s a ↦
    if s = false then false else if j = 0 then !a else true
  refine ⟨μ, fun _ ↦ inferInstance, step, fun _ _ _ hs ↦ by simp [step, hs], ?_, ?_⟩
  · intro j
    fin_cases j
    · change fairBool.real {a : Bool | step 0 true a = false} ≤ 1 / 2
      have h_set : {a : Bool | step 0 true a = false} = {true} := by
        ext a; cases a <;> simp [step]
      rw [h_set, fairBool_real_true]
    · change fairBool.real {a : Bool | step 1 true a = false} ≤ 1 / 2
      have h_set : {a : Bool | step 1 true a = false} = ∅ := by
        ext a; cases a <;> simp [step]
      simp [h_set]
  · rw [pi_fin_two_real_eq]
    have h_ind : ∀ a b : Bool,
        ({ω | seqRun true step 2 ω = false} : Set (Fin 2 → Bool)).indicator
          (1 : (Fin 2 → Bool) → ℝ) ![a, b] = if a = true then 1 else 0 := by
      intro a b
      cases a <;> cases b <;> simp [Set.indicator_apply, seqRun, step]
    simp_rw [h_ind, μ, integral_fairBool]
    norm_num

/-- Exact sharpness witness for `measureReal_seqRun_stoppedFail_le` on `Fin 2 → Bool` with
step-dependent failure budgets `p 0 = 1 / 2` and `p 1 = 0`. -/
theorem exists_measureReal_seqRun_stoppedFail_eq_fin_two :
    ∃ (μ : Fin 2 → Measure Bool) (_ : ∀ i, IsProbabilityMeasure (μ i))
      (step : Fin 2 → Bool → Bool → Bool) (p : Fin 2 → ℝ),
      (∀ (j : Fin 2) (s a : Bool), s = false → step j s a = false) ∧
      (∀ (j : Fin 2) (s : Bool), s = true → (μ j).real {a | step j s a = false} ≤ p j) ∧
      (Measure.pi μ).real {ω | seqRun true step 2 ω = false} = ∑ j : Fin 2, p j := by
  let μ : Fin 2 → Measure Bool := fun _ ↦ fairBool
  let step : Fin 2 → Bool → Bool → Bool := fun j s a ↦
    if s = false then false else if j = 0 then !a else true
  let p : Fin 2 → ℝ := ![1 / 2, 0]
  have h_abs : ∀ (j : Fin 2) (s a : Bool), s = false → step j s a = false := fun _ _ _ hs ↦ by
    simp [step, hs]
  have h_step : ∀ (j : Fin 2) (s : Bool), s = true → (μ j).real {a | step j s a = false} ≤ p j := by
    intro j s hs
    fin_cases j
    · change fairBool.real {a : Bool | step 0 s a = false} ≤ 1 / 2
      have h_set : {a : Bool | step 0 s a = false} = {true} := by
        ext a; cases a <;> simp [step, hs]
      rw [h_set, fairBool_real_true]
    · change fairBool.real {a : Bool | step 1 s a = false} ≤ 0
      have h_set : {a : Bool | step 1 s a = false} = ∅ := by
        ext a; cases a <;> simp [step, hs]
      simp [h_set]
  have h_le := measureReal_seqRun_stoppedFail_le μ true step id p rfl h_abs h_step
  have h_exact : (Measure.pi μ).real {ω | seqRun true step 2 ω = false} = 1 / 2 := by
    rw [pi_fin_two_real_eq]
    have h_ind : ∀ a b : Bool,
        ({ω | seqRun true step 2 ω = false} : Set (Fin 2 → Bool)).indicator
          (1 : (Fin 2 → Bool) → ℝ) ![a, b] = if a = true then 1 else 0 := by
      intro a b
      cases a <;> cases b <;> simp [Set.indicator_apply, seqRun, step]
    simp_rw [h_ind, μ, integral_fairBool]
    norm_num
  have h_sum : ∑ j : Fin 2, p j = 1 / 2 := by simp [p]
  refine ⟨μ, fun _ ↦ inferInstance, step, p, h_abs, h_step, ?_⟩
  linarith [h_le, h_exact, h_sum]

/-- Exact equality witness for `integral_seqRun_le_of_step_finite` on a symmetric two-step random
walk over `Fin 2 → Bool`. -/
theorem exists_integral_seqRun_eq_fin_two :
    ∃ (μ : Fin 2 → Measure Bool) (_ : ∀ i, IsProbabilityMeasure (μ i))
      (step : Fin 2 → ℝ → Bool → ℝ),
      (∀ (j : Fin 2) (s : ℝ), ∫ a, step j s a ∂(μ j) ≤ s) ∧
        ∫ ω, seqRun (0 : ℝ) step 2 ω ∂(Measure.pi μ) = (0 : ℝ) := by
  let μ : Fin 2 → Measure Bool := fun _ ↦ fairBool
  let step : Fin 2 → ℝ → Bool → ℝ := fun _ s a ↦ if a then s + 1 else s - 1
  have h_step : ∀ (j : Fin 2) (s : ℝ), ∫ a, step j s a ∂(μ j) ≤ s := by
    intro j s
    change ∫ a, step j s a ∂fairBool ≤ s
    rw [integral_fairBool]
    simp only [step, ↓reduceIte, Bool.false_eq_true]
    linarith
  have h_le := integral_seqRun_le_of_step_finite μ (0 : ℝ) step id h_step
  have h_ge : (0 : ℝ) ≤ ∫ ω, seqRun (0 : ℝ) step 2 ω ∂(Measure.pi μ) := by
    have mp := MeasureTheory.measurePreserving_piFinTwo μ
    rw [← mp.symm.integral_comp']
    have h_eq : (fun p : Bool × Bool ↦
        seqRun (0 : ℝ) step 2 ((MeasurableEquiv.piFinTwo fun _ ↦ Bool).symm p)) =
        fun p : Bool × Bool ↦ seqRun (0 : ℝ) step 2 ![p.1, p.2] := by
      funext p
      have h_vec : (MeasurableEquiv.piFinTwo fun _ ↦ Bool).symm p = ![p.1, p.2] := by
        ext i; fin_cases i <;> rfl
      rw [h_vec]
    rw [h_eq, integral_prod _ Integrable.of_finite]
    simp_rw [μ, integral_fairBool, seqRun]
    norm_num [step]
  exact ⟨μ, fun _ ↦ inferInstance, step, h_step, le_antisymm h_le h_ge⟩

end Witnesses

end PaperLib.ProbabilityTheory
