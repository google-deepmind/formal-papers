module

public import PaperLib.Computability.QueryComplexity.LocalMin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Deterministic Multi-Round Batch Query Algorithms and Local Search Complexity

This module formalizes the deterministic $t$-round adaptive parallel (batch) query model
(`QueryComplexity.DetQueryAlg`), its execution semantics (`run`, `queryCount`, `roundBatch`,
`queriedSet`, and `queriedSetUpTo`), round-batch decomposition identities, prefix and total oracle
agreement invariance, empty-round prefix padding, local-minimum correctness and worst-case query
bound predicates, the exhaustive $(t+1)$-round global-minimum algorithm, and the deterministic
$t$-round local search query complexity $D^{(t)}(G)$ (`QueryComplexity.detQueryComplexity`).

## Main definitions

- `QueryComplexity.DetQueryAlg`: universe-polymorphic inductive family
  $\mathcal{A}_{\mathrm{det}}^{(t)}(V, \beta)$ of deterministic $t$-round adaptive batch query
  algorithms with constructors `halt` (in $0$ rounds) and `query` (submitting a finite batch
  `Finset V` and continuing on observed responses `batch → β`).
- `QueryComplexity.DetQueryAlg.run`, `QueryComplexity.DetQueryAlg.queryCount`,
  `QueryComplexity.DetQueryAlg.roundBatch`, `QueryComplexity.DetQueryAlg.queriedSet`,
  `QueryComplexity.DetQueryAlg.queriedSetUpTo`: output vertex $\mathrm{out}(A, f)$, total query
  count $q(A, f)$, round-$i$ batch $B_i(A, f)$, total queried set $Q(A, f)$, and cumulative prefix
  queried set $Q_{<i}(A, f) = \bigcup_{j < i} B_j(A, f)$.
- `QueryComplexity.DetQueryAlg.const`, `QueryComplexity.DetQueryAlg.padSucc`: $0$-query constant
  $t$-round algorithm $\mathrm{const}_t(v_{\mathrm{out}})$ and single-round empty-batch prefix
  padding $\mathrm{pad}(A) : \mathcal{A}_{\mathrm{det}}^{(t+1)}(V, \beta)$.
- `QueryComplexity.DetQueryAlg.HasQueryBound`, `QueryComplexity.DetQueryAlg.FindsLocalMin`,
  `QueryComplexity.DetQueryAlg.exhaustive`: worst-case query bound $q(A, f) \le q$, local-minimum
  correctness on a simple graph $G$, and the $(t+1)$-round exhaustive search algorithm
  $A_{\mathrm{exh}}^{(t+1)}$.
- `QueryComplexity.detQueryComplexity`: deterministic $t$-round local search query complexity
  $D^{(t)}(G)$ defined as the infimum of achievable worst-case query bounds over $\mathbb{R}$.

## Main results

- `QueryComplexity.DetQueryAlg.roundBatch_eq_empty_of_le`,
  `QueryComplexity.DetQueryAlg.queryCount_eq_sum_card_roundBatch`,
  `QueryComplexity.DetQueryAlg.queriedSet_eq_biUnion_roundBatch`,
  `QueryComplexity.DetQueryAlg.card_queriedSet_le_queryCount`,
  `QueryComplexity.DetQueryAlg.queriedSetUpTo_self`,
  `QueryComplexity.DetQueryAlg.queriedSetUpTo_subset_queriedSet`,
  `QueryComplexity.DetQueryAlg.card_queriedSetUpTo_le`: vanishing of round batches for $i \ge t$,
  decomposition of $q(A, f)$ and $Q(A, f)$ across rounds $0 \le i < t$, and the cardinality
  hierarchy $|Q_{<i}(A, f)| \le |Q(A, f)| \le q(A, f)$.
- `QueryComplexity.DetQueryAlg.roundBatch_eq_of_eq_on_queriedSetUpTo`,
  `QueryComplexity.DetQueryAlg.queriedSetUpTo_eq_of_eq_on`,
  `QueryComplexity.DetQueryAlg.run_eq_of_eq_on`,
  `QueryComplexity.DetQueryAlg.roundBatch_eq_of_eq_on`,
  `QueryComplexity.DetQueryAlg.queriedSet_eq_of_eq_on`,
  `QueryComplexity.DetQueryAlg.queryCount_eq_of_eq_on`: prefix and total oracle agreement
  invariance of outputs, round batches, queried vertex sets, and query counts.
- `QueryComplexity.DetQueryAlg.run_const`, `QueryComplexity.DetQueryAlg.queryCount_const`,
  `QueryComplexity.DetQueryAlg.queriedSet_const`, `QueryComplexity.DetQueryAlg.hasQueryBound_const`,
  `QueryComplexity.DetQueryAlg.run_padSucc`, `QueryComplexity.DetQueryAlg.queryCount_padSucc`,
  `QueryComplexity.DetQueryAlg.queriedSet_padSucc`,
  `QueryComplexity.DetQueryAlg.HasQueryBound.padSucc`,
  `QueryComplexity.DetQueryAlg.FindsLocalMin.padSucc`: evaluation and invariance laws for constant
  and empty-round padded algorithms.
- `QueryComplexity.DetQueryAlg.findsLocalMin_exhaustive`,
  `QueryComplexity.DetQueryAlg.hasQueryBound_exhaustive`,
  `QueryComplexity.detQueryComplexity_le_card`, `QueryComplexity.exists_alg_detQueryComplexity`,
  `QueryComplexity.detQueryComplexity_anti_rounds`,
  `QueryComplexity.detQueryComplexity_eq_zero_of_subsingleton`: correctness and $|V|$-query bound
  of exhaustive search, attainment of $D^{(t)}(G)$ for $t \ge 1$, round anti-monotonicity
  $D^{(t+1)}(G) \le D^{(t)}(G) \le |V|$, and collapse to $0$ on subsingleton graphs.
- `QueryComplexity.DetQueryAlg.findsLocalMin_exhaustive_fin_three`,
  `QueryComplexity.DetQueryAlg.not_findsLocalMin_halt_fin_three`,
  `QueryComplexity.DetQueryAlg.hasQueryBound_exhaustive_fin_three`,
  `QueryComplexity.DetQueryAlg.not_hasQueryBound_exhaustive_fin_three_zero`: concrete examples
  on $K_3$.

## Notation

- `V : Type u`, `β : Type v`: vertex and oracle value types; `DetQueryAlg V β t` lives in
  `Type (max u v)`.
- `G : SimpleGraph V`: undirected irreflexive simple graph on `V`.
- `sInf {q : ℕ | ...}`: infimum in `ℕ` (`Nat.sInf`), defaulting to `0` on the empty set.

## Implementation notes

- All declarations live in `namespace QueryComplexity` under `@[expose] public section` with
  universe parameters `universe u v`.
- Every recursive or inductive definition is paired with an explicit `*_def` equation lemma and
  `@[simp, grind =]` constructor/base unfolding lemmas (`run_halt`, `run_query`, `queryCount_halt`,
  `queryCount_query`, `roundBatch_halt`, `roundBatch_query_zero`, `roundBatch_query_succ`,
  `queriedSet_halt`, `queriedSet_query`, `queriedSetUpTo_zero`, `queriedSetUpTo_halt`,
  `queriedSetUpTo_self`, `run_const`, `queryCount_const`, `queriedSet_const`, `run_padSucc`,
  `queryCount_padSucc`, `queriedSet_padSucc`, `run_exhaustive`, `queryCount_exhaustive`).
  The quantified characterizations `hasQueryBound_iff` and `findsLocalMin_iff` are not tagged
  `@[simp]` so that `simp` does not unconditionally unfold these predicates.
- `QueryComplexity.detQueryComplexity` fixes $\beta = \mathbb{R}$ so that real-valued hard families
  used in relational adversary and Yao minimax lower bounds apply directly without coercion.

## References

- L. G. Valiant, *Parallelism in comparison problems*, SIAM Journal on Computing 4 (1975), no. 3,
  348–355.
- R. Reischuk, *Probabilistic parallel algorithms for sorting and selection*, SIAM Journal on
  Computing 14 (1985), no. 2, 396–409.
- S. Aaronson, *Lower bounds for local search by quantum arguments*, SIAM Journal on Computing 35
  (2006), no. 4, 804–824.
-/

@[expose] public section

/- `DetQueryAlg V β t` lives in `Type (max u v)` because the `query` constructor bundles a finite
query batch `Finset V` (in `Type u`) together with a continuation indexed by oracle responses
`batch → β` (in `Type (max u v)`). -/
universe u v

section DetQueryAlg

namespace QueryComplexity

/-- A deterministic $t$-round query algorithm on vertex type $V$ and value type $\beta$.
In round $0$, the algorithm halts and outputs a vertex. In $t + 1$ rounds, it submits a finite
batch of vertices to the oracle, observes the restriction of $f : V \to \beta$ to that batch, and
continues with a $t$-round algorithm. -/
inductive DetQueryAlg (V : Type u) (β : Type v) : ℕ → Type (max u v)
  /-- Halt in $0$ rounds and output a given vertex. -/
  | halt (out : V) : DetQueryAlg V β 0
  /-- Submit a finite batch of vertices in the current round and continue with a $t$-round
  continuation applied to the observed oracle response on that batch. -/
  | query {t : ℕ} (batch : Finset V) (next : (batch → β) → DetQueryAlg V β t) :
      DetQueryAlg V β (t + 1)

variable {V : Type u} {β : Type v}

/-- Execute a deterministic $t$-round query algorithm $A$ on an oracle function $f : V \to \beta$
and return the output vertex. -/
def DetQueryAlg.run {t : ℕ} (A : DetQueryAlg V β t) (f : V → β) : V :=
  match A with
  | .halt out => out
  | .query _ next => (next (fun x ↦ f x.val)).run f

/-- Definitional equality for `QueryComplexity.DetQueryAlg.run`. -/
lemma DetQueryAlg.run_def {t : ℕ} (A : DetQueryAlg V β t) (f : V → β) :
    A.run f =
      match A with
      | .halt out => out
      | .query _ next => (next (fun x ↦ f x.val)).run f := by
  cases A <;> rfl

/-- Executing `QueryComplexity.DetQueryAlg.halt` returns its output vertex. -/
@[simp, grind =]
lemma DetQueryAlg.run_halt (out : V) (f : V → β) :
    (DetQueryAlg.halt (β := β) out).run f = out :=
  rfl

/-- Executing `QueryComplexity.DetQueryAlg.query` restricts $f$ to the batch and runs the
continuation. -/
@[simp, grind =]
lemma DetQueryAlg.run_query {t : ℕ} (batch : Finset V) (next : (batch → β) → DetQueryAlg V β t)
    (f : V → β) :
    (DetQueryAlg.query batch next).run f = (next (fun x ↦ f x.val)).run f :=
  rfl

/-- Total number of queries $\sum_{i=0}^{t-1} |B_i(A, f)|$ issued across all $t$ rounds by a
deterministic $t$-round algorithm $A$ on input $f : V \to \beta$. -/
def DetQueryAlg.queryCount {t : ℕ} (A : DetQueryAlg V β t) (f : V → β) : ℕ :=
  match A with
  | .halt _ => 0
  | .query batch next => batch.card + (next (fun x ↦ f x.val)).queryCount f

/-- Definitional equality for `QueryComplexity.DetQueryAlg.queryCount`. -/
lemma DetQueryAlg.queryCount_def {t : ℕ} (A : DetQueryAlg V β t) (f : V → β) :
    A.queryCount f =
      match A with
      | .halt _ => 0
      | .query batch next => batch.card + (next (fun x ↦ f x.val)).queryCount f := by
  cases A <;> rfl

/-- A $0$-round halting algorithm issues $0$ queries. -/
@[simp, grind =]
lemma DetQueryAlg.queryCount_halt (out : V) (f : V → β) :
    (DetQueryAlg.halt (β := β) out).queryCount f = 0 :=
  rfl

/-- Unfolding identity for `QueryComplexity.DetQueryAlg.queryCount` on
`QueryComplexity.DetQueryAlg.query`. -/
@[simp, grind =]
lemma DetQueryAlg.queryCount_query {t : ℕ} (batch : Finset V)
    (next : (batch → β) → DetQueryAlg V β t) (f : V → β) :
    (DetQueryAlg.query batch next).queryCount f =
      batch.card + (next (fun x ↦ f x.val)).queryCount f :=
  rfl

/-- The batch of queries submitted by $A$ in round $i$ ($0$-indexed, and $\emptyset$ for $i \ge t$)
on input $f : V \to \beta$. -/
def DetQueryAlg.roundBatch {t : ℕ} (A : DetQueryAlg V β t) (i : ℕ) (f : V → β) : Finset V :=
  match A, i with
  | .halt _, _ => ∅
  | .query batch _, 0 => batch
  | .query _ next, i + 1 => (next (fun x ↦ f x.val)).roundBatch i f

/-- Definitional equality for `QueryComplexity.DetQueryAlg.roundBatch`. -/
lemma DetQueryAlg.roundBatch_def {t : ℕ} (A : DetQueryAlg V β t) (i : ℕ) (f : V → β) :
    A.roundBatch i f =
      match A, i with
      | .halt _, _ => ∅
      | .query batch _, 0 => batch
      | .query _ next, i + 1 => (next (fun x ↦ f x.val)).roundBatch i f := by
  cases A <;> cases i <;> rfl

/-- A $0$-round halting algorithm submits the empty batch in every round $i$. -/
@[simp, grind =]
lemma DetQueryAlg.roundBatch_halt (out : V) (i : ℕ) (f : V → β) :
    (DetQueryAlg.halt (β := β) out).roundBatch i f = ∅ :=
  rfl

/-- In round $0$, `QueryComplexity.DetQueryAlg.query` submits the initial query batch. -/
@[simp, grind =]
lemma DetQueryAlg.roundBatch_query_zero {t : ℕ} (batch : Finset V)
    (next : (batch → β) → DetQueryAlg V β t) (f : V → β) :
    (DetQueryAlg.query batch next).roundBatch 0 f = batch :=
  rfl

/-- In round $i + 1$, `QueryComplexity.DetQueryAlg.query` delegates to round $i$ of its
continuation. -/
@[simp, grind =]
lemma DetQueryAlg.roundBatch_query_succ {t : ℕ} (batch : Finset V)
    (next : (batch → β) → DetQueryAlg V β t) (i : ℕ) (f : V → β) :
    (DetQueryAlg.query batch next).roundBatch (i + 1) f =
      (next (fun x ↦ f x.val)).roundBatch i f :=
  rfl

/-- For any round index $i \ge t$, a $t$-round algorithm submits the empty batch. -/
lemma DetQueryAlg.roundBatch_eq_empty_of_le {t : ℕ} (A : DetQueryAlg V β t) {i : ℕ} (hi : t ≤ i)
    (f : V → β) :
    A.roundBatch i f = ∅ := by
  induction A generalizing i with
  | halt out => rfl
  | query batch next ih =>
    cases i with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hi)
    | succ i => exact ih _ (Nat.le_of_succ_le_succ hi)

/-- The total query count equals the sum of the sizes of the batches across all $t$ rounds. -/
lemma DetQueryAlg.queryCount_eq_sum_card_roundBatch {t : ℕ} (A : DetQueryAlg V β t) (f : V → β) :
    A.queryCount f = ∑ i ∈ Finset.range t, (A.roundBatch i f).card := by
  induction A with
  | halt out => simp
  | query batch next ih =>
    rw [Finset.sum_range_succ', roundBatch_query_zero, queryCount_query, add_comm, ih]
    rfl

/-- Constant $t$-round deterministic algorithm that issues empty query batches in all $t$ rounds
and outputs $v_{\mathrm{out}}$. -/
def DetQueryAlg.const (out : V) : (t : ℕ) → DetQueryAlg V β t
  | 0 => .halt out
  | t + 1 => .query ∅ (fun _ ↦ const out t)

/-- Definitional equality for `QueryComplexity.DetQueryAlg.const`. -/
lemma DetQueryAlg.const_def (out : V) (t : ℕ) :
    DetQueryAlg.const (β := β) out t =
      match t with
      | 0 => .halt out
      | t + 1 => .query ∅ (fun _ ↦ const out t) := by
  cases t <;> rfl

/-- `QueryComplexity.DetQueryAlg.const` outputs its given vertex on every input. -/
@[simp, grind =]
lemma DetQueryAlg.run_const (out : V) (t : ℕ) (f : V → β) :
    (DetQueryAlg.const (β := β) out t).run f = out := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

/-- `QueryComplexity.DetQueryAlg.const` issues $0$ queries on every input. -/
@[simp, grind =]
lemma DetQueryAlg.queryCount_const (out : V) (t : ℕ) (f : V → β) :
    (DetQueryAlg.const (β := β) out t).queryCount f = 0 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [const, ih]

/-- Pad a $t$-round deterministic algorithm with an initial empty-batch round to obtain a
$(t + 1)$-round algorithm. -/
def DetQueryAlg.padSucc {t : ℕ} (A : DetQueryAlg V β t) : DetQueryAlg V β (t + 1) :=
  .query ∅ (fun _ ↦ A)

/-- Definitional equality for `QueryComplexity.DetQueryAlg.padSucc`. -/
lemma DetQueryAlg.padSucc_def {t : ℕ} (A : DetQueryAlg V β t) :
    A.padSucc = .query ∅ (fun _ ↦ A) :=
  rfl

/-- Padding a deterministic algorithm with an initial empty round preserves
`QueryComplexity.DetQueryAlg.run`. -/
@[simp, grind =]
lemma DetQueryAlg.run_padSucc {t : ℕ} (A : DetQueryAlg V β t) (f : V → β) :
    A.padSucc.run f = A.run f :=
  rfl

/-- Padding a deterministic algorithm with an initial empty round preserves
`QueryComplexity.DetQueryAlg.queryCount`. -/
@[simp, grind =]
lemma DetQueryAlg.queryCount_padSucc {t : ℕ} (A : DetQueryAlg V β t) (f : V → β) :
    A.padSucc.queryCount f = A.queryCount f := by
  simp [padSucc]

/-- A deterministic $t$-round algorithm $A$ has worst-case query bound $q$ if
$A.\mathrm{queryCount}(f) \le q$ for every input function $f : V \to \beta$. -/
def DetQueryAlg.HasQueryBound {t : ℕ} (A : DetQueryAlg V β t) (q : ℕ) : Prop :=
  ∀ f : V → β, A.queryCount f ≤ q

/-- Definitional equality for `QueryComplexity.DetQueryAlg.HasQueryBound`. -/
lemma DetQueryAlg.hasQueryBound_def {t : ℕ} (A : DetQueryAlg V β t) (q : ℕ) :
    A.HasQueryBound q = (∀ f : V → β, A.queryCount f ≤ q) :=
  rfl

/-- Unfolding characterization of `QueryComplexity.DetQueryAlg.HasQueryBound`. -/
lemma DetQueryAlg.hasQueryBound_iff {t : ℕ} {A : DetQueryAlg V β t} {q : ℕ} :
    A.HasQueryBound q ↔ ∀ f : V → β, A.queryCount f ≤ q :=
  Iff.rfl

/-- Monotonicity of `QueryComplexity.DetQueryAlg.HasQueryBound` in the bound $q$. -/
lemma DetQueryAlg.HasQueryBound.mono {t : ℕ} {A : DetQueryAlg V β t} {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (hA : A.HasQueryBound q₁) : A.HasQueryBound q₂ :=
  fun f ↦ (hA f).trans hq

/-- Padding a deterministic algorithm with an empty round preserves
`QueryComplexity.DetQueryAlg.HasQueryBound`. -/
lemma DetQueryAlg.HasQueryBound.padSucc {t : ℕ} {A : DetQueryAlg V β t} {q : ℕ}
    (hA : A.HasQueryBound q) : A.padSucc.HasQueryBound q := by
  intro f
  simpa using hA f

/-- `QueryComplexity.DetQueryAlg.const` has query bound $0$. -/
lemma DetQueryAlg.hasQueryBound_const (out : V) (t : ℕ) :
    (DetQueryAlg.const (β := β) out t).HasQueryBound 0 :=
  fun f ↦ by simp

end QueryComplexity

end DetQueryAlg

section QueriedVertices

namespace QueryComplexity

variable {V : Type u} [DecidableEq V] {β : Type v}

/-- The set of all vertices queried across all $t$ rounds by $A$ on input $f : V \to \beta$. -/
def DetQueryAlg.queriedSet {t : ℕ} (A : DetQueryAlg V β t) (f : V → β) :
    Finset V :=
  match A with
  | .halt _ => ∅
  | .query batch next => batch ∪ (next (fun x ↦ f x.val)).queriedSet f

/-- Definitional equality for `QueryComplexity.DetQueryAlg.queriedSet`. -/
lemma DetQueryAlg.queriedSet_def {t : ℕ} (A : DetQueryAlg V β t) (f : V → β) :
    A.queriedSet f =
      match A with
      | .halt _ => ∅
      | .query batch next => batch ∪ (next (fun x ↦ f x.val)).queriedSet f := by
  cases A <;> rfl

/-- A $0$-round halting algorithm queries the empty set of vertices. -/
@[simp, grind =]
lemma DetQueryAlg.queriedSet_halt (out : V) (f : V → β) :
    (DetQueryAlg.halt (β := β) out).queriedSet f = ∅ :=
  rfl

/-- Unfolding identity for `QueryComplexity.DetQueryAlg.queriedSet` on
`QueryComplexity.DetQueryAlg.query`. -/
@[simp, grind =]
lemma DetQueryAlg.queriedSet_query {t : ℕ} (batch : Finset V)
    (next : (batch → β) → DetQueryAlg V β t) (f : V → β) :
    (DetQueryAlg.queriedSet (DetQueryAlg.query batch next) f) =
      batch ∪ (next (fun x ↦ f x.val)).queriedSet f :=
  rfl

/-- The cardinality of the set of queried vertices is at most the total number of queries issued. -/
lemma DetQueryAlg.card_queriedSet_le_queryCount {t : ℕ} (A : DetQueryAlg V β t)
    (f : V → β) :
    (A.queriedSet f).card ≤ A.queryCount f := by
  induction A with
  | halt out => simp
  | query batch next ih =>
    simp only [queriedSet_query, queryCount_query]
    exact (Finset.card_union_le batch _).trans (Nat.add_le_add_left (ih _) _)

/-- The set of all queried vertices equals the union of the round batches over rounds $0, \dots,
t - 1$. -/
lemma DetQueryAlg.queriedSet_eq_biUnion_roundBatch {t : ℕ} (A : DetQueryAlg V β t)
    (f : V → β) :
    A.queriedSet f = (Finset.range t).biUnion (fun i ↦ A.roundBatch i f) := by
  induction A with
  | halt out => simp
  | query batch next ih =>
    ext v
    simp only [queriedSet_query, Finset.mem_union, ih, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro (hv | ⟨i, hi, hv⟩)
      · exact ⟨0, Nat.succ_pos _, hv⟩
      · exact ⟨i + 1, Nat.succ_lt_succ hi, hv⟩
    · rintro ⟨i, hi, hv⟩
      cases i with
      | zero => exact Or.inl hv
      | succ i => exact Or.inr ⟨i, Nat.lt_of_succ_lt_succ hi, hv⟩

/-- If two oracle functions $f_1$ and $f_2$ agree on all vertices queried by $A$ on $f_1$, then $A$
produces the same output on $f_1$ and $f_2$. -/
lemma DetQueryAlg.run_eq_of_eq_on {t : ℕ} (A : DetQueryAlg V β t) {f₁ f₂ : V → β}
    (h : ∀ v ∈ A.queriedSet f₁, f₁ v = f₂ v) : A.run f₁ = A.run f₂ := by
  induction A with
  | halt out => rfl
  | query batch next ih =>
    have hbatch : (fun x : batch ↦ f₁ x.val) = (fun x : batch ↦ f₂ x.val) :=
      funext fun x ↦ h x.val (Finset.mem_union_left _ x.property)
    simp only [run_query, hbatch]
    refine ih (fun x ↦ f₂ x.val) (fun v hv ↦ h v ?_)
    rw [queriedSet_query, hbatch]
    exact Finset.mem_union_right _ hv

/-- If two oracle functions $f_1$ and $f_2$ agree on all vertices queried by $A$ on $f_1$, then $A$
issues the same query batches in every round on $f_1$ and $f_2$. -/
lemma DetQueryAlg.roundBatch_eq_of_eq_on {t : ℕ} (A : DetQueryAlg V β t)
    {f₁ f₂ : V → β} (h : ∀ v ∈ A.queriedSet f₁, f₁ v = f₂ v) (i : ℕ) :
    A.roundBatch i f₁ = A.roundBatch i f₂ := by
  induction A generalizing i with
  | halt out => rfl
  | query batch next ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hbatch : (fun x : batch ↦ f₁ x.val) = (fun x : batch ↦ f₂ x.val) :=
        funext fun x ↦ h x.val (Finset.mem_union_left _ x.property)
      simp only [roundBatch_query_succ, hbatch]
      refine ih (fun x ↦ f₂ x.val) (fun v hv ↦ h v ?_) i
      rw [queriedSet_query, hbatch]
      exact Finset.mem_union_right _ hv

/-- If two oracle functions $f_1$ and $f_2$ agree on all vertices queried by $A$ on $f_1$, then $A$
queries the exact same set of vertices on $f_1$ and $f_2$. -/
lemma DetQueryAlg.queriedSet_eq_of_eq_on {t : ℕ} (A : DetQueryAlg V β t)
    {f₁ f₂ : V → β} (h : ∀ v ∈ A.queriedSet f₁, f₁ v = f₂ v) :
    A.queriedSet f₁ = A.queriedSet f₂ := by
  simp only [queriedSet_eq_biUnion_roundBatch, roundBatch_eq_of_eq_on A h]

/-- If two oracle functions $f_1$ and $f_2$ agree on all vertices queried by $A$ on $f_1$, then $A$
issues the same total number of queries on $f_1$ and $f_2$. -/
lemma DetQueryAlg.queryCount_eq_of_eq_on {t : ℕ} (A : DetQueryAlg V β t)
    {f₁ f₂ : V → β} (h : ∀ v ∈ A.queriedSet f₁, f₁ v = f₂ v) :
    A.queryCount f₁ = A.queryCount f₂ := by
  simp only [queryCount_eq_sum_card_roundBatch, roundBatch_eq_of_eq_on A h]

/-- The set of all vertices queried by a deterministic $t$-round algorithm $A$ during the first $i$
rounds ($0 \le j < i$) on input $f : V \to \beta$. -/
def DetQueryAlg.queriedSetUpTo {t : ℕ} (A : DetQueryAlg V β t) (i : ℕ)
    (f : V → β) : Finset V :=
  (Finset.range i).biUnion (fun j ↦ A.roundBatch j f)

/-- Definitional equality for `QueryComplexity.DetQueryAlg.queriedSetUpTo`. -/
lemma DetQueryAlg.queriedSetUpTo_def {t : ℕ} (A : DetQueryAlg V β t) (i : ℕ)
    (f : V → β) :
    A.queriedSetUpTo i f = (Finset.range i).biUnion (fun j ↦ A.roundBatch j f) :=
  rfl

/-- Before round $0$, no vertices have been queried. -/
@[simp, grind =]
lemma DetQueryAlg.queriedSetUpTo_zero {t : ℕ} (A : DetQueryAlg V β t)
    (f : V → β) :
    A.queriedSetUpTo 0 f = ∅ := by
  simp [queriedSetUpTo]

/-- The vertices queried up to round $i + 1$ are those queried up to round $i$ together with the
batch submitted in round $i$ ($0$-indexed). -/
lemma DetQueryAlg.queriedSetUpTo_succ {t : ℕ} (A : DetQueryAlg V β t) (i : ℕ)
    (f : V → β) :
    A.queriedSetUpTo (i + 1) f = A.queriedSetUpTo i f ∪ A.roundBatch i f := by
  simp [queriedSetUpTo, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]

/-- Membership characterization for `QueryComplexity.DetQueryAlg.queriedSetUpTo`. -/
lemma DetQueryAlg.mem_queriedSetUpTo_iff {t : ℕ} (A : DetQueryAlg V β t) (i : ℕ)
    (f : V → β) (v : V) :
    v ∈ A.queriedSetUpTo i f ↔ ∃ j < i, v ∈ A.roundBatch j f := by
  simp [queriedSetUpTo]

/-- A $0$-round halting algorithm queries no vertices up to any round $i$. -/
@[simp, grind =]
lemma DetQueryAlg.queriedSetUpTo_halt (out : V) (i : ℕ) (f : V → β) :
    (DetQueryAlg.halt (β := β) out).queriedSetUpTo i f = ∅ := by
  ext v
  simp [queriedSetUpTo]

/-- For a `QueryComplexity.DetQueryAlg.query` node and $i + 1$ rounds,
`QueryComplexity.DetQueryAlg.queriedSetUpTo` is the union of the initial batch and the vertices
queried up to round $i$ by the continuation. -/
lemma DetQueryAlg.queriedSetUpTo_query_succ {t : ℕ} (batch : Finset V)
    (next : (batch → β) → DetQueryAlg V β t) (i : ℕ) (f : V → β) :
    (DetQueryAlg.query batch next).queriedSetUpTo (i + 1) f =
      batch ∪ (next (fun x ↦ f x.val)).queriedSetUpTo i f := by
  rw [queriedSetUpTo_def, queriedSetUpTo_def]
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union]
  constructor
  · rintro ⟨j, hj, hv⟩
    cases j with
    | zero => exact Or.inl hv
    | succ j => exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ hj, hv⟩
  · rintro (hv | ⟨j, hj, hv⟩)
    · exact ⟨0, Nat.succ_pos _, hv⟩
    · exact ⟨j + 1, Nat.succ_lt_succ hj, hv⟩

/-- Monotonicity of `QueryComplexity.DetQueryAlg.queriedSetUpTo` in the round index $i$. -/
lemma DetQueryAlg.queriedSetUpTo_mono {t : ℕ} (A : DetQueryAlg V β t) {i₁ i₂ : ℕ}
    (hi : i₁ ≤ i₂) (f : V → β) :
    A.queriedSetUpTo i₁ f ⊆ A.queriedSetUpTo i₂ f :=
  Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hi)

/-- For any round $j < i$, `QueryComplexity.DetQueryAlg.roundBatch` at $j$ is contained in
`QueryComplexity.DetQueryAlg.queriedSetUpTo` at $i$. -/
lemma DetQueryAlg.roundBatch_subset_queriedSetUpTo {t : ℕ} (A : DetQueryAlg V β t)
    {j i : ℕ} (hj : j < i) (f : V → β) : A.roundBatch j f ⊆ A.queriedSetUpTo i f :=
  Finset.subset_biUnion_of_mem (fun k ↦ A.roundBatch k f) (Finset.mem_range.mpr hj)

/-- At $i = t$, `QueryComplexity.DetQueryAlg.queriedSetUpTo` equals the full set of queried vertices
`QueryComplexity.DetQueryAlg.queriedSet`. -/
@[simp, grind =]
lemma DetQueryAlg.queriedSetUpTo_self {t : ℕ} (A : DetQueryAlg V β t) (f : V → β) :
    A.queriedSetUpTo t f = A.queriedSet f :=
  (A.queriedSet_eq_biUnion_roundBatch f).symm

/-- For every $i \in \mathbb{N}$, `QueryComplexity.DetQueryAlg.queriedSetUpTo` at round $i$ is a
subset of `QueryComplexity.DetQueryAlg.queriedSet`. -/
lemma DetQueryAlg.queriedSetUpTo_subset_queriedSet {t : ℕ} (A : DetQueryAlg V β t)
    (i : ℕ) (f : V → β) :
    A.queriedSetUpTo i f ⊆ A.queriedSet f := by
  intro v hv
  obtain ⟨j, -, hjv⟩ := (A.mem_queriedSetUpTo_iff i f v).mp hv
  by_cases hjt : j < t
  · rw [queriedSet_eq_biUnion_roundBatch, Finset.mem_biUnion]
    exact ⟨j, Finset.mem_range.mpr hjt, hjv⟩
  · rw [A.roundBatch_eq_empty_of_le (Nat.le_of_not_lt hjt) f] at hjv
    exact False.elim (Finset.notMem_empty v hjv)

/-- The cardinality of `QueryComplexity.DetQueryAlg.queriedSetUpTo` at round $i$ is at most the
cardinality of `QueryComplexity.DetQueryAlg.queriedSet`. -/
lemma DetQueryAlg.card_queriedSetUpTo_le_card_queriedSet {t : ℕ} (A : DetQueryAlg V β t)
    (i : ℕ) (f : V → β) :
    (A.queriedSetUpTo i f).card ≤ (A.queriedSet f).card :=
  Finset.card_le_card (A.queriedSetUpTo_subset_queriedSet i f)

/-- The cardinality of `QueryComplexity.DetQueryAlg.queriedSetUpTo` at round $i$ is at most
`QueryComplexity.DetQueryAlg.queryCount`. -/
lemma DetQueryAlg.card_queriedSetUpTo_le {t : ℕ} (A : DetQueryAlg V β t) (i : ℕ)
    (f : V → β) :
    (A.queriedSetUpTo i f).card ≤ A.queryCount f :=
  (A.card_queriedSetUpTo_le_card_queriedSet i f).trans (A.card_queriedSet_le_queryCount f)

/-- If two oracle functions $f_1$ and $f_2$ agree on the vertices queried by $A$ up to round $i$ on
$f_1$, then $A$ submits the same query batch in every round $j \le i$. -/
lemma DetQueryAlg.roundBatch_eq_of_eq_on_queriedSetUpTo {t : ℕ}
    (A : DetQueryAlg V β t) {i j : ℕ} {f₁ f₂ : V → β}
    (h : ∀ x ∈ A.queriedSetUpTo i f₁, f₁ x = f₂ x) (hj : j ≤ i) :
    A.roundBatch j f₁ = A.roundBatch j f₂ := by
  induction A generalizing i j with
  | halt out => rfl
  | query batch next ih =>
    cases j with
    | zero => rfl
    | succ j =>
      cases i with
      | zero => exact False.elim (Nat.not_succ_le_zero j hj)
      | succ i =>
        have hbatch : (fun x : batch ↦ f₁ x.val) = (fun x : batch ↦ f₂ x.val) := by
          ext x
          refine h x.val ?_
          rw [queriedSetUpTo_query_succ]
          exact Finset.mem_union_left _ x.property
        simp only [roundBatch_query_succ, hbatch]
        refine ih (fun x ↦ f₂ x.val) (fun v hv ↦ h v ?_) (Nat.le_of_succ_le_succ hj)
        rw [queriedSetUpTo_query_succ, hbatch]
        exact Finset.mem_union_right _ hv

/-- If two oracle functions $f_1$ and $f_2$ agree on the vertices queried by $A$ up to round $i$ on
$f_1$, then they have the same `QueryComplexity.DetQueryAlg.queriedSetUpTo` at round $i$. -/
lemma DetQueryAlg.queriedSetUpTo_eq_of_eq_on {t : ℕ} (A : DetQueryAlg V β t)
    {i : ℕ} {f₁ f₂ : V → β} (h : ∀ x ∈ A.queriedSetUpTo i f₁, f₁ x = f₂ x) :
    A.queriedSetUpTo i f₁ = A.queriedSetUpTo i f₂ := by
  rw [queriedSetUpTo_def, queriedSetUpTo_def]
  refine Finset.biUnion_congr rfl (fun j hj ↦ ?_)
  exact A.roundBatch_eq_of_eq_on_queriedSetUpTo h (Finset.mem_range.mp hj).le

/-- `QueryComplexity.DetQueryAlg.const` queries the empty set of vertices on every input. -/
@[simp, grind =]
lemma DetQueryAlg.queriedSet_const (out : V) (t : ℕ) (f : V → β) :
    (DetQueryAlg.const (β := β) out t).queriedSet f = ∅ := by
  induction t with
  | zero => rfl
  | succ t ih => simp [const, ih]

/-- Padding a deterministic algorithm with an initial empty round preserves
`QueryComplexity.DetQueryAlg.queriedSet`. -/
@[simp, grind =]
lemma DetQueryAlg.queriedSet_padSucc {t : ℕ} (A : DetQueryAlg V β t) (f : V → β) :
    A.padSucc.queriedSet f = A.queriedSet f := by
  simp [padSucc]

end QueryComplexity

end QueriedVertices

section LocalSearchComplexity

namespace QueryComplexity

variable {V : Type u} {β : Type v}

/-- A deterministic $t$-round algorithm $A$ finds a local minimum on $G$ if its output on $f$ is a
local minimum of $f$ on $G$ for every input function $f : V \to \beta$. -/
def DetQueryAlg.FindsLocalMin [Preorder β] (G : SimpleGraph V) {t : ℕ}
    (A : DetQueryAlg V β t) : Prop :=
  ∀ f : V → β, IsLocalMin G f (A.run f)

/-- Definitional equality for `QueryComplexity.DetQueryAlg.FindsLocalMin`. -/
lemma DetQueryAlg.findsLocalMin_def [Preorder β] (G : SimpleGraph V) {t : ℕ}
    (A : DetQueryAlg V β t) :
    A.FindsLocalMin G = (∀ f : V → β, IsLocalMin G f (A.run f)) :=
  rfl

/-- Unfolding characterization of `QueryComplexity.DetQueryAlg.FindsLocalMin`. -/
lemma DetQueryAlg.findsLocalMin_iff [Preorder β] {G : SimpleGraph V} {t : ℕ}
    {A : DetQueryAlg V β t} :
    A.FindsLocalMin G ↔ ∀ f : V → β, IsLocalMin G f (A.run f) :=
  Iff.rfl

/-- Monotonicity of `QueryComplexity.DetQueryAlg.FindsLocalMin` under graph inclusion: if $H \le G$
and $A$ finds a local minimum on $G$, then $A$ finds a local minimum on $H$. -/
lemma DetQueryAlg.FindsLocalMin.mono [Preorder β] {G H : SimpleGraph V} (h : H ≤ G) {t : ℕ}
    {A : DetQueryAlg V β t} (hA : A.FindsLocalMin G) : A.FindsLocalMin H :=
  fun f ↦ (hA f).mono h

/-- Padding a deterministic algorithm with an empty round preserves
`QueryComplexity.DetQueryAlg.FindsLocalMin`. -/
lemma DetQueryAlg.FindsLocalMin.padSucc [Preorder β] {G : SimpleGraph V} {t : ℕ}
    {A : DetQueryAlg V β t} (hA : A.FindsLocalMin G) : A.padSucc.FindsLocalMin G :=
  hA

/-- Exhaustive $(t + 1)$-round deterministic algorithm on a finite nonempty vertex set $V$:
in round $0$, it queries all vertices in `Finset.univ`, and in the remaining $t$ rounds it issues
no queries and outputs the global minimum of the observed values. -/
noncomputable def DetQueryAlg.exhaustive [Fintype V] [Nonempty V] [LinearOrder β] (t : ℕ) :
    DetQueryAlg V β (t + 1) :=
  .query Finset.univ (fun resp ↦
    DetQueryAlg.const (globalMinVertex (fun v ↦ resp ⟨v, Finset.mem_univ v⟩)) t)

/-- Definitional equality for `QueryComplexity.DetQueryAlg.exhaustive`. -/
lemma DetQueryAlg.exhaustive_def [Fintype V] [Nonempty V] [LinearOrder β] (t : ℕ) :
    DetQueryAlg.exhaustive (V := V) (β := β) t =
      .query Finset.univ (fun resp ↦
        DetQueryAlg.const (globalMinVertex (fun v ↦ resp ⟨v, Finset.mem_univ v⟩)) t) :=
  rfl

/-- Running `QueryComplexity.DetQueryAlg.exhaustive` on $f$ returns
`QueryComplexity.globalMinVertex`. -/
@[simp, grind =]
lemma DetQueryAlg.run_exhaustive [Fintype V] [Nonempty V] [LinearOrder β] (t : ℕ) (f : V → β) :
    (DetQueryAlg.exhaustive t).run f = globalMinVertex f := by
  simp [exhaustive]

/-- The query count of `QueryComplexity.DetQueryAlg.exhaustive` on any $f$ equals
`Fintype.card`. -/
@[simp, grind =]
lemma DetQueryAlg.queryCount_exhaustive [Fintype V] [Nonempty V] [LinearOrder β] (t : ℕ)
    (f : V → β) :
    (DetQueryAlg.queryCount (DetQueryAlg.exhaustive t) f) = Fintype.card V := by
  simp [exhaustive]

/-- `QueryComplexity.DetQueryAlg.exhaustive` finds a local minimum on every simple graph $G$ on
$V$. -/
lemma DetQueryAlg.findsLocalMin_exhaustive [Fintype V] [Nonempty V] [LinearOrder β]
    (G : SimpleGraph V) (t : ℕ) :
    (DetQueryAlg.exhaustive (V := V) (β := β) t).FindsLocalMin G := by
  intro f
  rw [run_exhaustive]
  exact isLocalMin_globalMinVertex G f

/-- `QueryComplexity.DetQueryAlg.exhaustive` has worst-case query bound `Fintype.card` on $V$. -/
lemma DetQueryAlg.hasQueryBound_exhaustive [Fintype V] [Nonempty V] [LinearOrder β] (t : ℕ) :
    (DetQueryAlg.exhaustive (V := V) (β := β) t).HasQueryBound (Fintype.card V) := by
  intro f
  rw [queryCount_exhaustive]

/-- The exhaustive $1$-round algorithm finds a local minimum on the complete graph on
`Fin 3`. -/
lemma DetQueryAlg.findsLocalMin_exhaustive_fin_three :
    (DetQueryAlg.exhaustive (V := Fin 3) (β := ℕ) 0).FindsLocalMin (⊤ : SimpleGraph (Fin 3)) :=
  findsLocalMin_exhaustive (⊤ : SimpleGraph (Fin 3)) 0

/-- The $0$-round algorithm that always outputs vertex $0 \in \mathrm{Fin}(3)$ does not find a
local minimum on the complete graph on `Fin 3`. -/
lemma DetQueryAlg.not_findsLocalMin_halt_fin_three :
    ¬ (DetQueryAlg.halt (β := ℕ) (0 : Fin 3)).FindsLocalMin (⊤ : SimpleGraph (Fin 3)) := by
  intro h
  let f : Fin 3 → ℕ := fun v ↦ if v = 0 then 1 else 0
  have hmin : IsLocalMin (⊤ : SimpleGraph (Fin 3)) f 0 := by
    simpa only [findsLocalMin_iff, run_halt] using h f
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have hle : (1 : ℕ) ≤ 0 := isLocalMin_iff.mp hmin hadj
  exact Nat.not_succ_le_zero 0 hle

/-- The exhaustive $1$-round algorithm on `Fin 3` has worst-case query bound $3$. -/
lemma DetQueryAlg.hasQueryBound_exhaustive_fin_three :
    (DetQueryAlg.exhaustive (V := Fin 3) (β := ℕ) 0).HasQueryBound 3 :=
  fun f ↦ by rw [queryCount_exhaustive, Fintype.card_fin]

/-- The exhaustive $1$-round algorithm on `Fin 3` does not have query bound $0$. -/
lemma DetQueryAlg.not_hasQueryBound_exhaustive_fin_three_zero :
    ¬ (DetQueryAlg.exhaustive (V := Fin 3) (β := ℕ) 0).HasQueryBound 0 := by
  intro h
  have hle := h (fun _ ↦ 0)
  rw [queryCount_exhaustive, Fintype.card_fin] at hle
  exact Nat.not_succ_le_zero 2 hle

/-- The deterministic $t$-round query complexity of finding a local minimum on $G$: the minimum
worst-case query bound $q \in \mathbb{N}$ over all deterministic $t$-round algorithms that find a
local minimum on $G$ for every input $f : V \to \mathbb{R}$. Because this uses `Nat.sInf`, it
defaults to `0` when no such $t$-round algorithm exists (e.g., for $t = 0$ on a graph with an
edge). -/
noncomputable def detQueryComplexity (G : SimpleGraph V) (t : ℕ) : ℕ :=
  sInf {q : ℕ | ∃ A : DetQueryAlg V ℝ t, A.FindsLocalMin G ∧ A.HasQueryBound q}

/-- Definitional equality for `QueryComplexity.detQueryComplexity`. -/
lemma detQueryComplexity_def (G : SimpleGraph V) (t : ℕ) :
    detQueryComplexity G t =
      sInf {q : ℕ | ∃ A : DetQueryAlg V ℝ t, A.FindsLocalMin G ∧ A.HasQueryBound q} :=
  rfl

/-- Any deterministic $t$-round algorithm finding a local minimum on $G$ with query bound $q$
witnesses $\mathrm{detQueryComplexity}(G, t) \le q$. -/
lemma detQueryComplexity_le_of_alg {G : SimpleGraph V} {t q : ℕ} (A : DetQueryAlg V ℝ t)
    (hmin : A.FindsLocalMin G) (hq : A.HasQueryBound q) :
    detQueryComplexity G t ≤ q :=
  Nat.sInf_le ⟨A, hmin, hq⟩

/-- For $t \ge 1$ on a finite nonempty graph $G$, there exists a deterministic $t$-round algorithm
that finds a local minimum with at most $|V|$ queries. -/
lemma exists_detQueryAlg_card [Fintype V] [Nonempty V] (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    ∃ A : DetQueryAlg V ℝ t, A.FindsLocalMin G ∧ A.HasQueryBound (Fintype.card V) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact ⟨DetQueryAlg.exhaustive k, DetQueryAlg.findsLocalMin_exhaustive G k,
    DetQueryAlg.hasQueryBound_exhaustive k⟩

/-- For $t \ge 1$ on a finite nonempty graph $G$, the deterministic $t$-round query complexity is
at most $|V|$. -/
lemma detQueryComplexity_le_card [Fintype V] [Nonempty V] (G : SimpleGraph V) {t : ℕ}
    (ht : 1 ≤ t) : detQueryComplexity G t ≤ Fintype.card V := by
  obtain ⟨A, hmin, hq⟩ := exists_detQueryAlg_card G ht
  exact detQueryComplexity_le_of_alg A hmin hq

/-- For $t \ge 1$ on a finite nonempty graph $G$, there exists an optimal deterministic $t$-round
algorithm achieving `QueryComplexity.detQueryComplexity`. -/
lemma exists_alg_detQueryComplexity [Finite V] [Nonempty V] (G : SimpleGraph V) {t : ℕ}
    (ht : 1 ≤ t) :
    ∃ A : DetQueryAlg V ℝ t,
      A.FindsLocalMin G ∧ A.HasQueryBound (detQueryComplexity G t) := by
  cases nonempty_fintype V
  have hne : {q : ℕ | ∃ A : DetQueryAlg V ℝ t, A.FindsLocalMin G ∧ A.HasQueryBound q}.Nonempty :=
    ⟨Fintype.card V, exists_detQueryAlg_card G ht⟩
  exact Nat.sInf_mem hne

/-- Anti-monotonicity of `QueryComplexity.detQueryComplexity` in the number of rounds
$t \ge 1$. -/
lemma detQueryComplexity_anti_rounds [Finite V] [Nonempty V] (G : SimpleGraph V) {t : ℕ}
    (ht : 1 ≤ t) : detQueryComplexity G (t + 1) ≤ detQueryComplexity G t := by
  obtain ⟨A, hmin, hq⟩ := exists_alg_detQueryComplexity G ht
  exact detQueryComplexity_le_of_alg A.padSucc hmin.padSucc hq.padSucc

/-- On a subsingleton nonempty vertex type, the deterministic query complexity is $0$ for any
number of rounds $t$. -/
lemma detQueryComplexity_eq_zero_of_subsingleton [Subsingleton V] [Nonempty V]
    (G : SimpleGraph V) (t : ℕ) : detQueryComplexity G t = 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine Nat.eq_zero_of_le_zero (detQueryComplexity_le_of_alg (DetQueryAlg.const v₀ t) ?_ ?_)
  · rw [DetQueryAlg.findsLocalMin_iff]
    intro f
    rw [DetQueryAlg.run_const]
    exact isLocalMin_of_subsingleton G f v₀
  · exact DetQueryAlg.hasQueryBound_const v₀ t

end QueryComplexity

end LocalSearchComplexity
