module

public import Mathlib.Logic.Function.Iterate

/-!
# Deterministic Evaluation and Path Query Counting for Oracle Computations

This module provides universe-polymorphic deterministic evaluation and path query counting for
typed oracle programs `OracleComp spec α` under standard Lean axioms, bridging deterministic
black-box query algorithms with the bounded-iteration combinator `OracleComp.iterate` and the
path-budget predicate `OracleComp.IsQueryBounded`.

Given a deterministic oracle `oracle : (q : ι) → spec q`, `evalDet oracle program` folds the free
monad tree of `program` by answering each query `q` with `oracle q`, while
`queryCount oracle program` counts the oracle queries executed along the resulting deterministic
execution path.

## Main definitions

* `PaperLib.QueryComplexity.OracleSpec`, `PaperLib.QueryComplexity.OracleComp`: typed oracle
  specifications and free-monad oracle computations.
* `PaperLib.QueryComplexity.OracleComp.iterate`,
  `PaperLib.QueryComplexity.OracleComp.IsCostBounded`,
  `PaperLib.QueryComplexity.OracleComp.IsQueryBounded`: bounded iteration and path cost/query
  budgets.
* `PaperLib.QueryComplexity.evalDet`: deterministic output value of an `OracleComp` program against
  a pure dependent oracle `(q : ι) → spec q`.
* `PaperLib.QueryComplexity.queryCount`: exact number of oracle queries executed along the
  deterministic path of an `OracleComp` program against `(q : ι) → spec q`.

## Main results

* `PaperLib.QueryComplexity.evalDet_freeMBind`, `PaperLib.QueryComplexity.evalDet_bind`,
  `PaperLib.QueryComplexity.queryCount_freeMBind`, `PaperLib.QueryComplexity.queryCount_bind`:
  composition and additive path-query laws under monadic sequencing.
* `PaperLib.QueryComplexity.evalDet_eq_of_queryCount_eq_zero`: any deterministic execution issuing
  zero queries produces the same output against every oracle.
* `PaperLib.QueryComplexity.evalDet_iterate`, `PaperLib.QueryComplexity.queryCount_iterate_le`:
  deterministic evaluation of `OracleComp.iterate` agrees with `Function.iterate` and scales
  per-step query bounds linearly.
* `PaperLib.QueryComplexity.queryCount_le_of_isQueryBounded`,
  `PaperLib.QueryComplexity.isCostBounded_iterate`,
  `PaperLib.QueryComplexity.isQueryBounded_iterate`,
  `PaperLib.QueryComplexity.not_isQueryBounded_query_zero`: soundness and sharpness bridges between
  `queryCount` and `OracleComp.IsQueryBounded`.

## References

* Harry Buhrman and Ronald de Wolf (2002), *Complexity measures and decision tree complexity: a
  survey*, Theoretical Computer Science **288**(1), 21–43, `doi:10.1016/S0304-3975(01)00144-X`.
* Stasys Jukna (2012), *Boolean Function Complexity: Advances and Frontiers*, Algorithms and
  Combinatorics **27**, Springer, `ISBN 978-3-642-24507-7`, Chapter 14.
-/

public section

namespace PaperLib.QueryComplexity

universe u v w w'

/-- A typed oracle specification mapping each query `q : ι` to its response type. -/
abbrev OracleSpec (ι : Type u) : Type (max u (v + 1)) := ι → Type v

/-- Free-monad computation tree making queries to an oracle of specification `spec`. -/
inductive OracleComp {ι : Type u} (spec : OracleSpec.{u, v} ι) (α : Type w) :
    Type (max u v w) where
  /-- Pure return of a value `a : α`. -/
  | pure (a : α) : OracleComp spec α
  /-- Oracle query `q : ι` followed by a continuation receiving the response `spec q`. -/
  | queryBind (q : ι) (cont : spec q → OracleComp spec α) : OracleComp spec α

namespace OracleComp

/-- Single oracle query `q : ι` returning its response in `spec q`. -/
@[expose] def query {ι : Type u} {spec : OracleSpec.{u, v} ι} (q : ι) :
    OracleComp spec (spec q) :=
  .queryBind q .pure

/-- Heterogeneous monadic sequencing on `OracleComp`. -/
@[expose] def bind {ι : Type u} {spec : OracleSpec.{u, v} ι} {α : Type w} {β : Type w'} :
    OracleComp spec α → (α → OracleComp spec β) → OracleComp spec β
  | .pure a, next => next a
  | .queryBind q cont, next => .queryBind q fun r ↦ bind (cont r) next

/-- Heterogeneous functorial map on `OracleComp`. -/
@[expose] def map {ι : Type u} {spec : OracleSpec.{u, v} ι} {α : Type w} {β : Type w'}
    (f : α → β) (program : OracleComp spec α) : OracleComp spec β :=
  program.bind fun a ↦ .pure (f a)

instance instMonad {ι : Type u} {spec : OracleSpec.{u, v} ι} :
    Monad (OracleComp.{u, v, max u v} spec) where
  pure := .pure
  bind := bind

/-- Bounded `count`-fold monadic iteration of an oracle step `step`. -/
@[expose] def iterate {ι : Type u} {spec : OracleSpec.{u, v} ι} {State : Type (max u v)} :
    ℕ → (State → OracleComp spec State) → State → OracleComp spec State
  | 0, _, initial => .pure initial
  | count + 1, step, initial => (iterate count step initial).bind step

@[simp]
theorem iterate_zero {ι : Type u} {spec : OracleSpec.{u, v} ι} {State : Type (max u v)}
    (step : State → OracleComp spec State) (initial : State) :
    iterate 0 step initial = .pure initial := rfl

@[simp]
theorem iterate_succ {ι : Type u} {spec : OracleSpec.{u, v} ι} {State : Type (max u v)}
    (count : ℕ) (step : State → OracleComp spec State) (initial : State) :
    iterate (count + 1) step initial = (iterate count step initial).bind step := rfl

/-- Path-wide weighted query cost budget for an oracle computation. -/
inductive IsCostBounded {ι : Type u} {spec : OracleSpec.{u, v} ι} (cost : ι → ℕ) :
    {α : Type w} → OracleComp spec α → ℕ → Prop where
  | pure {α : Type w} (a : α) (n : ℕ) : IsCostBounded cost (.pure a) n
  | queryBind {α : Type w} (q : ι) (cont : spec q → OracleComp spec α) (n : ℕ)
      (hcost : cost q ≤ n) (hcont : ∀ r, IsCostBounded cost (cont r) (n - cost q)) :
      IsCostBounded cost (.queryBind q cont) n

theorem IsCostBounded.mono {ι : Type u} {spec : OracleSpec.{u, v} ι} {cost : ι → ℕ}
    {α : Type w} {program : OracleComp spec α} {n m : ℕ}
    (h : IsCostBounded cost program n) (hnm : n ≤ m) :
    IsCostBounded cost program m := by
  induction h generalizing m with
  | pure a _ => exact .pure a m
  | queryBind q cont _ hcost _ ih =>
    exact .queryBind q cont m (Nat.le_trans hcost hnm) fun r ↦ ih r (Nat.sub_le_sub_right hnm _)

theorem IsCostBounded.bind {ι : Type u} {spec : OracleSpec.{u, v} ι} {cost : ι → ℕ}
    {α : Type w} {β : Type w'} {program : OracleComp spec α} {next : α → OracleComp spec β}
    {n m : ℕ} (hp : IsCostBounded cost program n) (hn : ∀ a, IsCostBounded cost (next a) m) :
    IsCostBounded cost (program.bind next) (n + m) := by
  induction hp with
  | pure a n => exact (hn a).mono (Nat.le_add_left m n)
  | queryBind q cont n hcost _ ih =>
    refine .queryBind q (fun r ↦ (cont r).bind next) (n + m)
      (Nat.le_trans hcost (Nat.le_add_right n m)) fun r ↦ ?_
    have heq : n + m - cost q = n - cost q + m := Nat.sub_add_comm hcost
    rw [heq]
    exact ih r

/-- Path-wide unweighted query budget predicate (unit cost per query). -/
@[expose] def IsQueryBounded {ι : Type u} {spec : OracleSpec.{u, v} ι} {α : Type w}
    (program : OracleComp spec α) (n : ℕ) : Prop :=
  IsCostBounded (fun _ ↦ 1) program n

end OracleComp

section EvaluationAndCount

variable {ι : Type u} {spec : OracleSpec.{u, v} ι}

/-- Evaluate an `OracleComp` program deterministically by answering each query `q : ι` with
`oracle q : spec q`. -/
@[expose] def evalDet {α : Type w} (oracle : (q : ι) → spec q) : OracleComp spec α → α
  | .pure a => a
  | .queryBind q cont => evalDet oracle (cont (oracle q))

/-- Count the number of oracle queries executed along the deterministic path of `program` against
`oracle : (q : ι) → spec q`. -/
@[expose] def queryCount {α : Type w} (oracle : (q : ι) → spec q) : OracleComp spec α → ℕ
  | .pure _ => 0
  | .queryBind q cont => queryCount oracle (cont (oracle q)) + 1

/-- Deterministic evaluation of a pure value returns that value. -/
@[simp]
theorem evalDet_pure {α : Type w} (oracle : (q : ι) → spec q) (a : α) :
    evalDet oracle (.pure a : OracleComp spec α) = a := by
  rfl

/-- Evaluating a single oracle call `OracleComp.query q` returns `oracle q`. -/
@[simp]
theorem evalDet_query (oracle : (q : ι) → spec q) (q : ι) :
    evalDet oracle (OracleComp.query (spec := spec) q) = oracle q := by
  rfl

/-- Deterministic evaluation of heterogeneous sequencing feeds the first output into the
continuation. -/
@[simp]
theorem evalDet_freeMBind {α : Type w} {β : Type w'} (oracle : (q : ι) → spec q)
    (program : OracleComp spec α) (next : α → OracleComp spec β) :
    evalDet oracle (program.bind next) = evalDet oracle (next (evalDet oracle program)) := by
  induction program with
  | pure _ => rfl
  | queryBind q _ ih => exact ih (oracle q)

/-- Deterministic evaluation of monadic `>>=` feeds the first output into the continuation. -/
@[simp]
theorem evalDet_bind {α β : Type (max u v)} (oracle : (q : ι) → spec q)
    (program : OracleComp spec α) (next : α → OracleComp spec β) :
    evalDet oracle (program >>= next) = evalDet oracle (next (evalDet oracle program)) :=
  evalDet_freeMBind oracle program next

/-- Deterministic evaluation commutes with heterogeneous `OracleComp.map`. -/
@[simp]
theorem evalDet_freeMMap {α : Type w} {β : Type w'} (oracle : (q : ι) → spec q)
    (f : α → β) (program : OracleComp spec α) :
    evalDet oracle (OracleComp.map f program) = f (evalDet oracle program) := by
  rw [OracleComp.map, evalDet_freeMBind, evalDet_pure]

/-- Deterministic evaluation commutes with `<$>`. -/
@[simp]
theorem evalDet_map {α β : Type (max u v)} (oracle : (q : ι) → spec q)
    (f : α → β) (program : OracleComp spec α) :
    evalDet oracle (f <$> program) = f (evalDet oracle program) :=
  evalDet_freeMMap oracle f program

/-- Returning a pure value executes `0` oracle queries. -/
@[simp]
theorem queryCount_pure {α : Type w} (oracle : (q : ι) → spec q) (a : α) :
    queryCount oracle (.pure a : OracleComp spec α) = 0 := by
  rfl

/-- A single oracle call `OracleComp.query q` executes exactly `1` query. -/
@[simp]
theorem queryCount_query (oracle : (q : ι) → spec q) (q : ι) :
    queryCount oracle (OracleComp.query (spec := spec) q) = 1 := by
  rfl

/-- Path query count adds across heterogeneous `OracleComp.bind`. -/
@[simp]
theorem queryCount_freeMBind {α : Type w} {β : Type w'} (oracle : (q : ι) → spec q)
    (program : OracleComp spec α) (next : α → OracleComp spec β) :
    queryCount oracle (program.bind next) =
      queryCount oracle program + queryCount oracle (next (evalDet oracle program)) := by
  induction program with
  | pure _ => exact (Nat.zero_add _).symm
  | queryBind q cont ih =>
    simp only [OracleComp.bind, queryCount, evalDet, ih (oracle q)]
    omega

/-- Path query count adds across monadic `>>=`. -/
@[simp]
theorem queryCount_bind {α β : Type (max u v)} (oracle : (q : ι) → spec q)
    (program : OracleComp spec α) (next : α → OracleComp spec β) :
    queryCount oracle (program >>= next) =
      queryCount oracle program + queryCount oracle (next (evalDet oracle program)) :=
  queryCount_freeMBind oracle program next

/-- Postprocessing via `OracleComp.map` issues no additional oracle queries. -/
@[simp]
theorem queryCount_freeMMap {α : Type w} {β : Type w'} (oracle : (q : ι) → spec q)
    (f : α → β) (program : OracleComp spec α) :
    queryCount oracle (OracleComp.map f program) = queryCount oracle program := by
  rw [OracleComp.map, queryCount_freeMBind, queryCount_pure, Nat.add_zero]

/-- Postprocessing via `<$>` issues no additional oracle queries. -/
@[simp]
theorem queryCount_map {α β : Type (max u v)} (oracle : (q : ι) → spec q)
    (f : α → β) (program : OracleComp spec α) :
    queryCount oracle (f <$> program) = queryCount oracle program :=
  queryCount_freeMMap oracle f program

/-- If `program` makes `0` queries against `oracle₁`, then its deterministic output is independent
of the oracle and agrees with its evaluation against any `oracle₂`. -/
theorem evalDet_eq_of_queryCount_eq_zero {α : Type w} {oracle₁ oracle₂ : (q : ι) → spec q}
    {program : OracleComp spec α} (h : queryCount oracle₁ program = 0) :
    evalDet oracle₁ program = evalDet oracle₂ program := by
  induction program with
  | pure _ => rfl
  | queryBind q cont _ =>
    simp only [queryCount] at h
    omega

end EvaluationAndCount

section IterationAndBudgets

variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {State : Type (max u v)}

/-- Deterministic evaluation of `OracleComp.iterate count step initial` coincides with
`count`-fold iteration of the deterministic step map `fun s ↦ evalDet oracle (step s)`. -/
@[simp]
theorem evalDet_iterate (oracle : (q : ι) → spec q) (count : ℕ)
    (step : State → OracleComp spec State) (initial : State) :
    evalDet oracle (OracleComp.iterate count step initial) =
      (fun s ↦ evalDet oracle (step s))^[count] initial := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [OracleComp.iterate_succ, evalDet_freeMBind, ih, Function.iterate_succ_apply']

/-- If each step `step s` issues at most `b` queries against `oracle`, then `count` adaptive
iterations via `OracleComp.iterate` issue at most `count * b` queries. -/
theorem queryCount_iterate_le (oracle : (q : ι) → spec q) (count : ℕ)
    (step : State → OracleComp spec State) (initial : State) {b : ℕ}
    (hstep : ∀ s, queryCount oracle (step s) ≤ b) :
    queryCount oracle (OracleComp.iterate count step initial) ≤ count * b := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [OracleComp.iterate_succ, queryCount_freeMBind, Nat.succ_mul]
    exact Nat.add_le_add ih (hstep _)

/-- Every path-wide query budget `program.IsQueryBounded n` bounds the executed deterministic
query count `queryCount oracle program` against every oracle. -/
theorem queryCount_le_of_isQueryBounded {α : Type w} (oracle : (q : ι) → spec q)
    {program : OracleComp spec α} {n : ℕ} (h : program.IsQueryBounded n) :
    queryCount oracle program ≤ n := by
  induction h with
  | pure _ n => exact Nat.zero_le n
  | queryBind q _ n hcost _ ih =>
    simp only [queryCount]
    have hcont := ih (oracle q)
    omega

/-- Path-wide query cost budgets scale linearly across `OracleComp.iterate`. -/
theorem isCostBounded_iterate {cost : ι → ℕ} (count : ℕ)
    {step : State → OracleComp spec State} (initial : State) {b : ℕ}
    (hstep : ∀ s, OracleComp.IsCostBounded cost (step s) b) :
    OracleComp.IsCostBounded cost (OracleComp.iterate count step initial) (count * b) := by
  induction count with
  | zero => simpa using OracleComp.IsCostBounded.pure initial 0
  | succ count ih =>
    rw [OracleComp.iterate_succ, Nat.succ_mul]
    exact ih.bind hstep

/-- Path-wide unit query budgets `IsQueryBounded` scale linearly across
`OracleComp.iterate`. -/
theorem isQueryBounded_iterate (count : ℕ)
    {step : State → OracleComp spec State} (initial : State) {b : ℕ}
    (hstep : ∀ s, (step s).IsQueryBounded b) :
    (OracleComp.iterate count step initial).IsQueryBounded (count * b) :=
  isCostBounded_iterate count initial hstep

/-- Sharpness of zero query budgets: a single oracle call `OracleComp.query q` never
satisfies `IsQueryBounded 0` when the oracle interface `∀ q, spec q` is inhabited. -/
theorem not_isQueryBounded_query_zero (oracle : (q : ι) → spec q) (q : ι) :
    ¬ (OracleComp.query (spec := spec) q).IsQueryBounded 0 := by
  intro h
  have hle := queryCount_le_of_isQueryBounded oracle h
  rw [queryCount_query] at hle
  exact Nat.not_succ_le_zero 0 hle

end IterationAndBudgets

end PaperLib.QueryComplexity
