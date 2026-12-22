module

public import PaperLib.Computability.QueryComplexity.DecisionTree
public import PaperLib.Computability.QueryComplexity.RandomizedBatchQuery

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Yao's Minimax Principle for Query Complexity and Multi-Round Local Search

This module proves Yao's Minimax Principle for general finite cost tables under arbitrary
probability weight vectors (`QueryComplexity.IsProbVec`), establishes finite-table bridges and
double-counting identities for randomized multi-round batch query algorithms
(`QueryComplexity.RandQueryAlg`), and derives deterministic seed extraction and distributional
lower-bound transfers for the randomized $t$-round local search query complexities
`QueryComplexity.randQueryComplexityWithProb` ($R^{(t)}_c(G)$) and
`QueryComplexity.randQueryComplexity` ($R^{(t)}(G)$):

1. **General finite-table Yao Minimax Principle**: the bilinear Fubini identity
   `QueryComplexity.sum_mul_expectedCost_eq_sum_mul_distCost` relating randomized expected cost
   `QueryComplexity.expectedCost` and distributional cost `QueryComplexity.distCost`, Yao's
   Minimax Inequality `QueryComplexity.minDistCost_le_worstCaseExpectedCost`
   ($C_{\mathrm{min}}(c, \mu) \le C_{\mathrm{wc}}(c, p)$), and deterministic algorithm extraction
   `QueryComplexity.exists_distCost_le_worstCaseExpectedCost`.
2. **Multi-round finite-table bridges and double-counting identities**: uniform seed probability
   vectors `QueryComplexity.RandQueryAlg.isProbVec_seed`, finite-table cost and success identities
   (`QueryComplexity.RandQueryAlg.expectedQueryCost_tbl`,
   `QueryComplexity.RandQueryAlg.successProb_tbl`, `QueryComplexity.RandQueryAlg.avgQueryCost_tbl`,
   `QueryComplexity.RandQueryAlg.avgSuccess_tbl`), the multi-round minimax inequality
   `QueryComplexity.RandQueryAlg.minDistCost_le`, and the seed-vs-input double-counting identities
   `QueryComplexity.RandQueryAlg.sum_avgSuccess` and
   `QueryComplexity.RandQueryAlg.sum_avgQueryCost`.
3. **Deterministic seed extraction and distributional lower-bound transfer**: extraction of a
   high-success deterministic seed `QueryComplexity.RandQueryAlg.exists_seed_ge` and bounded-cost
   deterministic algorithm `QueryComplexity.RandQueryAlg.exists_detAlg_ge`, affine query-bound
   lower bounds `QueryComplexity.RandQueryAlg.le_of_avgCost_lb`, and Yao Minimax lower-bound
   transfers `QueryComplexity.le_randComplexityWithProb_yao` and
   `QueryComplexity.le_randQueryComplexity_of_yao` to $R^{(t)}_c(G)$ and $R^{(t)}(G)$.

## Main definitions

This module introduces no new definitions; it proves theorems and bridge lemmas over the core
carriers and functionals defined in `PaperLib.Computability.QueryComplexity.DecisionTree`
(`QueryComplexity.IsProbVec`, `QueryComplexity.expectedCost`,
`QueryComplexity.worstCaseExpectedCost`, `QueryComplexity.distCost`,
`QueryComplexity.minDistCost`) and
`PaperLib.Computability.QueryComplexity.RandomizedBatchQuery`
(`QueryComplexity.RandQueryAlg`, `QueryComplexity.DetQueryAlg.avgSuccessProb`,
`QueryComplexity.DetQueryAlg.avgQueryCost`, `QueryComplexity.randQueryComplexityWithProb`,
`QueryComplexity.randQueryComplexity`).

## Main results

- `QueryComplexity.sum_mul_expectedCost_eq_sum_mul_distCost`: bilinear Fubini identity
  $\sum_{x \in X} \mu(x)\, C_{\mathrm{exp}}(c, p, x) = \sum_{t \in T} p(t)\, C_{\mathrm{dist}}(c,
  \mu, t)$
  on finite cost tables $c : T \to X \to \mathbb{R}$.
- `QueryComplexity.minDistCost_le_worstCaseExpectedCost`,
  `QueryComplexity.exists_distCost_le_worstCaseExpectedCost`: Yao's Minimax Inequality
  $C_{\mathrm{min}}(c, \mu) \le C_{\mathrm{wc}}(c, p)$ and deterministic algorithm extraction for
  probability weight vectors $p$ and $\mu$.
- `QueryComplexity.RandQueryAlg.isProbVec_seed`,
  `QueryComplexity.RandQueryAlg.expectedQueryCost_tbl`,
  `QueryComplexity.RandQueryAlg.successProb_tbl`, `QueryComplexity.RandQueryAlg.avgQueryCost_tbl`,
  `QueryComplexity.RandQueryAlg.avgSuccess_tbl`, `QueryComplexity.RandQueryAlg.minDistCost_le`:
  finite-table bridge identities and minimax inequality for randomized $t$-round algorithms under
  uniform seed and input distributions.
- `QueryComplexity.RandQueryAlg.sum_avgSuccess`, `QueryComplexity.RandQueryAlg.sum_avgQueryCost`:
  double-counting identities relating seed sums of deterministic averages to input sums of
  randomized success probabilities and expected query costs.
- `QueryComplexity.RandQueryAlg.exists_seed_ge`, `QueryComplexity.RandQueryAlg.exists_detAlg_ge`,
  `QueryComplexity.RandQueryAlg.le_of_avgCost_lb`: deterministic seed extraction and affine
  distributional lower-bound transfer for randomized $t$-round algorithms.
- `QueryComplexity.le_randComplexityWithProb_yao`,
  `QueryComplexity.le_randQueryComplexity_of_yao`: Yao Minimax lower-bound transfers
  $B \le R^{(t)}_c(G)$ and $B \le R^{(t)}(G)$ from deterministic distributional lower bounds over a
  finite nonempty input family $F : \iota \to (V \to \mathbb{R})$.

## Notation

- $c : T \to X \to \mathbb{R}$: finite cost or indicator table indexed by algorithms $T$ and
  inputs $X$.
- $p : T \to \mathbb{R}$, $\mu : X \to \mathbb{R}$: probability weight vectors (`IsProbVec`).
- $C_{\mathrm{exp}}(c, p, x)$, $C_{\mathrm{wc}}(c, p)$: expected cost `expectedCost c p x` and
  worst-case expected cost `worstCaseExpectedCost c p`.
- $C_{\mathrm{dist}}(c, \mu, t)$, $C_{\mathrm{min}}(c, \mu)$: distributional cost
  `distCost c μ t` and minimum distributional cost `minDistCost c μ`.
- $R \in \mathcal{A}_{\mathrm{rand}}^{(t)}(V, \beta)$, $m = m(R)$: randomized $t$-round batch
  query algorithm (`RandQueryAlg V β t`) with seed count `R.numSeeds`.
- $R^{(t)}_c(G)$, $R^{(t)}(G)$: randomized $t$-round local search query complexity
  `randQueryComplexityWithProb G t c` and `randQueryComplexity G t` ($c = 9/10$).

## Implementation notes

- The abstract finite-table theorems (`sum_mul_expectedCost_eq_sum_mul_distCost`,
  `minDistCost_le_worstCaseExpectedCost`, `exists_distCost_le_worstCaseExpectedCost`) operate over
  arbitrary finite index types `T` and `X` without specializing to decision trees, enabling direct
  reuse across query models.
- The multi-round local search transfer theorems `le_randComplexityWithProb_yao` and
  `le_randQueryComplexity_of_yao` combine optimal algorithm attainment
  (`QueryComplexity.exists_alg_randComplexity`) with seed extraction
  (`QueryComplexity.RandQueryAlg.exists_detAlg_ge`) so that distributional lower bounds pass
  directly to the infimum complexities $R^{(t)}_c(G)$ and $R^{(t)}(G)$.

## References

- A. C.-C. Yao, *Probabilistic computations: Toward a unified measure of complexity*, Proceedings of
  the 18th Annual Symposium on Foundations of Computer Science (FOCS 1977), pp. 222–227.
- S. Aaronson, *Lower bounds for local search by quantum arguments*, SIAM Journal on Computing 35
  (2006), no. 4, pp. 804–824.
- S. Zhang, *Tight bounds for randomized and quantum local search*, SIAM Journal on Computing 39
  (2009), no. 3, pp. 948–977.
* Sourav Chakraborty, Eldar Fischer, Arijit Ghosh, Gopinath Mishra, Sayantan Sen, *Testing of
  Index-Invariant Properties in the Huge Object Model*, arXiv:2207.12514 (2022) (source licensed
  under CC BY 4.0).
-/

public section

/- Explicit universe variables `u`, `v` parameterize the vertex type `V : Type u` and value type
`β : Type v` of `RandQueryAlg V β t` in `Type (max u v)`. -/
universe u v

section FiniteTableMinimax

namespace QueryComplexity

variable {T X : Type*} [Fintype T] [Fintype X]

/-- Bilinear Fubini identity relating randomized expected cost and distributional cost across any
finite cost table $c : T \to X \to \mathbb{R}$:
$\sum_{x \in X} \mu(x)\, C_{\mathrm{exp}}(c, p, x) =
\sum_{t \in T} p(t)\, C_{\mathrm{dist}}(c, \mu, t)$. -/
theorem sum_mul_expectedCost_eq_sum_mul_distCost (c : T → X → ℝ) (p : T → ℝ) (μ : X → ℝ) :
    ∑ x, μ x * expectedCost c p x = ∑ t, p t * distCost c μ t := by
  simp only [expectedCost_apply, distCost_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Yao's Minimax Inequality for finite cost tables: for any cost table $c : T \to X \to \mathbb{R}$
on nonempty finite algorithm and input types $T, X$ and any probability weight vectors
$p : T \to \mathbb{R}$ and $\mu : X \to \mathbb{R}$, the minimum distributional cost under $\mu$ is
at most the worst-case expected cost under $p$. -/
theorem minDistCost_le_worstCaseExpectedCost [Nonempty T] [Nonempty X]
    (c : T → X → ℝ) {p : T → ℝ} {μ : X → ℝ} (hp : IsProbVec p) (hμ : IsProbVec μ) :
    minDistCost c μ ≤ worstCaseExpectedCost c p := by
  calc
    minDistCost c μ = (∑ t, p t) * minDistCost c μ := by rw [hp.sum_eq_one, one_mul]
    _ = ∑ t, p t * minDistCost c μ := Finset.sum_mul _ _ _
    _ ≤ ∑ t, p t * distCost c μ t := Finset.sum_le_sum fun t _ ↦
        mul_le_mul_of_nonneg_left (minDistCost_le_distCost c μ t) (hp.nonneg t)
    _ = ∑ x, μ x * expectedCost c p x := (sum_mul_expectedCost_eq_sum_mul_distCost c p μ).symm
    _ ≤ ∑ x, μ x * worstCaseExpectedCost c p := Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (expectedCost_le_worstCaseExpectedCost c p x) (hμ.nonneg x)
    _ = (∑ x, μ x) * worstCaseExpectedCost c p := (Finset.sum_mul _ _ _).symm
    _ = worstCaseExpectedCost c p := by rw [hμ.sum_eq_one, one_mul]

/-- Deterministic extraction form of Yao's Minimax Principle on finite cost tables: for any
probability weight vectors $p$ on $T$ and $\mu$ on $X$, there exists a deterministic algorithm
$t \in T$ whose distributional cost under $\mu$ is at most the worst-case expected cost under
$p$. -/
theorem exists_distCost_le_worstCaseExpectedCost [Nonempty T] [Nonempty X]
    (c : T → X → ℝ) {p : T → ℝ} {μ : X → ℝ} (hp : IsProbVec p) (hμ : IsProbVec μ) :
    ∃ t : T, distCost c μ t ≤ worstCaseExpectedCost c p := by
  obtain ⟨t, _, ht⟩ := Finset.exists_min_image Finset.univ (distCost c μ) Finset.univ_nonempty
  refine ⟨t, ?_⟩
  have hmin : distCost c μ t ≤ minDistCost c μ :=
    (le_minDistCost_iff c μ (distCost c μ t)).mpr fun t' ↦ ht t' (Finset.mem_univ t')
  exact hmin.trans (minDistCost_le_worstCaseExpectedCost c hp hμ)

end QueryComplexity

end FiniteTableMinimax

section MultiRoundTableBridges

namespace QueryComplexity.RandQueryAlg

variable {V : Type u} {β : Type v} {t : ℕ}

attribute [local instance] nonempty_seeds

/-- The uniform seed distribution of a randomized $t$-round algorithm $R$ is a probability weight
vector. -/
lemma isProbVec_seed (R : RandQueryAlg V β t) :
    IsProbVec (α := Fin R.numSeeds) (fun _ ↦ (R.numSeeds : ℝ)⁻¹) := by
  simpa using isProbVec_unif (α := Fin R.numSeeds)

/-- Bridge identity expressing expected query cost on an input family $F : \iota \to (V \to \beta)$
as finite-table expected cost under the uniform seed distribution. -/
lemma expectedQueryCost_tbl {ι : Type*} (R : RandQueryAlg V β t)
    (F : ι → (V → β)) (z : ι) :
    R.expectedQueryCost (F z) =
      expectedCost
        (fun (s : Fin R.numSeeds) (x : ι) ↦ ((R.alg s).queryCount (F x) : ℝ))
        (fun _ ↦ (R.numSeeds : ℝ)⁻¹) z := by
  rw [expectedCost_apply, expectedQueryCost_def, div_eq_inv_mul, Finset.mul_sum]

/-- Bridge identity expressing success probability on an input family $F : \iota \to (V \to \beta)$
as finite-table expected cost of the local-minimum indicator table. -/
lemma successProb_tbl [Preorder β] {ι : Type*} (G : SimpleGraph V)
    (R : RandQueryAlg V β t) (F : ι → (V → β)) (z : ι) :
    R.successProb G (F z) =
      expectedCost
        (fun (s : Fin R.numSeeds) (x : ι) ↦ localMinIndicator G (F x) ((R.alg s).run (F x)))
        (fun _ ↦ (R.numSeeds : ℝ)⁻¹) z := by
  rw [expectedCost_apply, successProb_def, div_eq_inv_mul, Finset.mul_sum]

end QueryComplexity.RandQueryAlg

end MultiRoundTableBridges

section MultiRoundSeedExtraction

namespace QueryComplexity.RandQueryAlg

variable {V : Type u} {β : Type v} {ι : Type*} [Fintype ι] {t : ℕ}

attribute [local instance] nonempty_seeds

/-- Bridge identity expressing average query cost on an input family $F : \iota \to (V \to \beta)$
as finite-table distributional cost under the uniform input distribution. -/
lemma avgQueryCost_tbl (R : RandQueryAlg V β t)
    (F : ι → (V → β)) (s : Fin R.numSeeds) :
    (R.alg s).avgQueryCost F =
      distCost
        (fun (s' : Fin R.numSeeds) (x : ι) ↦ ((R.alg s').queryCount (F x) : ℝ))
        (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) s := by
  rw [distCost_apply, DetQueryAlg.avgQueryCost_def, div_eq_inv_mul, Finset.mul_sum]

/-- Bridge identity expressing average success probability on an input family
$F : \iota \to (V \to \beta)$ as finite-table distributional cost of the local-minimum indicator
table. -/
lemma avgSuccess_tbl [Preorder β]
    (G : SimpleGraph V) (R : RandQueryAlg V β t) (F : ι → (V → β)) (s : Fin R.numSeeds) :
    (R.alg s).avgSuccessProb G F =
      distCost
        (fun (s' : Fin R.numSeeds) (x : ι) ↦ localMinIndicator G (F x) ((R.alg s').run (F x)))
        (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) s := by
  rw [distCost_apply, DetQueryAlg.avgSuccessProb_def, div_eq_inv_mul, Finset.mul_sum]

/-- Let $R$ be a randomized $t$-round query algorithm and let $F : \iota \to (V \to \beta)$ be a
finite nonempty input family. Under the uniform input distribution on $\iota$ and the uniform seed
distribution of $R$, the minimum distributional query cost across seeds is at most the worst-case
expected query cost across inputs. -/
theorem minDistCost_le [Nonempty ι]
    (R : RandQueryAlg V β t) (F : ι → (V → β)) :
    minDistCost
        (fun (s : Fin R.numSeeds) (x : ι) ↦ ((R.alg s).queryCount (F x) : ℝ))
        (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) ≤
      worstCaseExpectedCost
        (fun (s : Fin R.numSeeds) (x : ι) ↦ ((R.alg s).queryCount (F x) : ℝ))
        (fun _ ↦ (R.numSeeds : ℝ)⁻¹) :=
  minDistCost_le_worstCaseExpectedCost _ R.isProbVec_seed isProbVec_unif

private lemma sum_sum_div_card_eq {α : Type*} [Fintype α] (c : ℝ) (hc : c ≠ 0)
    (g : ι → α → ℝ) :
    ∑ a : α, (∑ z : ι, g z a) / (Fintype.card ι : ℝ) =
      c * ((∑ z : ι, (∑ a : α, g z a) / c) / (Fintype.card ι : ℝ)) := by
  rw [← Finset.sum_div, Finset.sum_comm]
  have hnum : ∑ z : ι, ∑ a : α, g z a = c * ∑ z : ι, (∑ a : α, g z a) / c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    exact (mul_div_cancel₀ _ hc).symm
  rw [hnum, mul_div_assoc]

/-- Double-counting identity for success probabilities: the sum over all seeds of the average
success probability on $F$ equals $(m / |\iota|) \sum_z p_{\mathrm{succ}}(G, R, F(z))$ for $m$
seeds. -/
lemma sum_avgSuccess [Preorder β] (G : SimpleGraph V)
    (R : RandQueryAlg V β t) (F : ι → (V → β)) :
    ∑ s : Fin R.numSeeds, (R.alg s).avgSuccessProb G F =
      (R.numSeeds : ℝ) * ((∑ z : ι, R.successProb G (F z)) / (Fintype.card ι : ℝ)) := by
  simp only [DetQueryAlg.avgSuccessProb_def, successProb_def]
  exact sum_sum_div_card_eq (R.numSeeds : ℝ) R.cast_seeds_ne
    (fun z s ↦ localMinIndicator G (F z) ((R.alg s).run (F z)))

/-- Double-counting identity for query costs: the sum over all seeds of the average query cost on
$F$ equals $(m / |\iota|) \sum_z \mathbb{E}[q(R, F(z))]$ for $m$ seeds. -/
lemma sum_avgQueryCost (R : RandQueryAlg V β t) (F : ι → (V → β)) :
    ∑ s : Fin R.numSeeds, (R.alg s).avgQueryCost F =
      (R.numSeeds : ℝ) * ((∑ z : ι, R.expectedQueryCost (F z)) / (Fintype.card ι : ℝ)) := by
  simp only [DetQueryAlg.avgQueryCost_def, expectedQueryCost_def]
  exact sum_sum_div_card_eq (R.numSeeds : ℝ) R.cast_seeds_ne
    (fun z s ↦ ((R.alg s).queryCount (F z) : ℝ))

/-- Let $R$ be a randomized $t$-round algorithm that succeeds with probability at least $c$ on
every input in a finite nonempty family $F : \iota \to (V \to \beta)$. Then there exists a random
seed whose deterministic $t$-round algorithm achieves average success probability at least $c$ over
the uniform distribution on $\iota$. -/
lemma exists_seed_ge [Preorder β] [Nonempty ι]
    {G : SimpleGraph V} {R : RandQueryAlg V β t} {c : ℝ} (hR : R.SucceedsWithProb G c)
    (F : ι → (V → β)) :
    ∃ s : Fin R.numSeeds, c ≤ (R.alg s).avgSuccessProb G F := by
  by_contra! hlt
  have hne : (Finset.univ : Finset (Fin R.numSeeds)).Nonempty :=
    ⟨⟨0, R.numSeeds_pos⟩, Finset.mem_univ _⟩
  have hsum_lt :
      ∑ s : Fin R.numSeeds, (R.alg s).avgSuccessProb G F < ∑ _s : Fin R.numSeeds, c :=
    Finset.sum_lt_sum_of_nonempty hne (fun s _ ↦ hlt s)
  have hsum_ge :
      (∑ _s : Fin R.numSeeds, c) ≤ ∑ s : Fin R.numSeeds, (R.alg s).avgSuccessProb G F := by
    rw [sum_avgSuccess, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ R.cast_seeds_pos.le
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    rw [le_div_iff₀ hcard]
    calc
      c * (Fintype.card ι : ℝ) = ∑ _z : ι, c := by simp [mul_comm]
      _ ≤ ∑ z : ι, R.successProb G (F z) :=
        Finset.sum_le_sum (fun z _ ↦ R.succeedsWithProb_iff.mp hR (F z))
  exact hsum_lt.not_ge hsum_ge

/-- Let $R$ be a randomized $t$-round algorithm that succeeds with probability at least $c$ on $G$
and has worst-case query bound $q$. For any finite nonempty input family
$F : \iota \to (V \to \beta)$, there exists a deterministic $t$-round algorithm $A$ with worst-case
query bound $q$, average query cost at most $q$ on $F$, and average success probability at least
$c$ on $F$. -/
lemma exists_detAlg_ge [Preorder β] [Nonempty ι]
    {G : SimpleGraph V} {R : RandQueryAlg V β t} {c : ℝ} {q : ℕ}
    (hsucc : R.SucceedsWithProb G c) (hq : R.HasQueryBound q) (F : ι → (V → β)) :
    ∃ A : DetQueryAlg V β t,
      c ≤ A.avgSuccessProb G F ∧ A.HasQueryBound q ∧ A.avgQueryCost F ≤ q := by
  obtain ⟨s, hs⟩ := R.exists_seed_ge hsucc F
  have hs_bound : (R.alg s).HasQueryBound q := R.hasQueryBound_seed.mp hq s
  exact ⟨R.alg s, hs, hs_bound, DetQueryAlg.avgQueryCost_le hs_bound F⟩

/-- Let $F : \iota \to (V \to \beta)$ be a finite nonempty input family such that every
deterministic $t$-round algorithm $A$ with average success probability at least $c$ on $F$ has
average query cost at least $a c - b$ on $F$. Then any randomized $t$-round algorithm $R$
succeeding with probability at least $c$ on $G$ with worst-case query bound $q$ satisfies
$a c - b \le q$. -/
lemma le_of_avgCost_lb [Preorder β] [Nonempty ι]
    {G : SimpleGraph V} {R : RandQueryAlg V β t} {c a b : ℝ} {q : ℕ}
    (hsucc : R.SucceedsWithProb G c) (hq : R.HasQueryBound q) (F : ι → (V → β))
    (hdet : ∀ A : DetQueryAlg V β t, c ≤ A.avgSuccessProb G F → a * c - b ≤ A.avgQueryCost F) :
    a * c - b ≤ q := by
  obtain ⟨A, hA_succ, _, hA_cost⟩ := R.exists_detAlg_ge hsucc hq F
  exact (hdet A hA_succ).trans hA_cost

end QueryComplexity.RandQueryAlg

end MultiRoundSeedExtraction

section ComplexityLowerBoundTransfer

namespace QueryComplexity

variable {V : Type u} [Finite V] [Nonempty V] {ι : Type*} [Fintype ι] [Nonempty ι] {t : ℕ}

/-- Let $G$ be a simple graph on a finite nonempty vertex set $V$, let $t \ge 1$ and $c \le 1$, and
let $F : \iota \to (V \to \mathbb{R})$ be a finite nonempty input family. If every deterministic
$t$-round algorithm $A$ achieving average success probability at least $c$ on $F$ has average query
cost at least $B$ on $F$, then $B \le R^{(t)}_c(G)$. -/
theorem le_randComplexityWithProb_yao (G : SimpleGraph V) (ht : 1 ≤ t) {c : ℝ} (hc : c ≤ 1)
    (F : ι → (V → ℝ)) {B : ℝ}
    (hB : ∀ A : DetQueryAlg V ℝ t, c ≤ A.avgSuccessProb G F → B ≤ A.avgQueryCost F) :
    B ≤ (randQueryComplexityWithProb G t c : ℝ) := by
  obtain ⟨R, hsucc, hq⟩ := exists_alg_randComplexity G ht hc
  obtain ⟨A, hA_succ, _, hA_cost⟩ := R.exists_detAlg_ge hsucc hq F
  exact (hB A hA_succ).trans hA_cost

/-- Let $G$ be a simple graph on a finite nonempty vertex set $V$, let $t \ge 1$, and let
$F : \iota \to (V \to \mathbb{R})$ be a finite nonempty input family. If every deterministic
$t$-round algorithm $A$ achieving average success probability at least $9/10$ on $F$ has average
query cost at least $B$ on $F$, then $B \le R^{(t)}(G)$. -/
theorem le_randQueryComplexity_of_yao (G : SimpleGraph V) (ht : 1 ≤ t) (F : ι → (V → ℝ)) {B : ℝ}
    (hB : ∀ A : DetQueryAlg V ℝ t, (9 / 10 : ℝ) ≤ A.avgSuccessProb G F → B ≤ A.avgQueryCost F) :
    B ≤ (randQueryComplexity G t : ℝ) :=
  le_randComplexityWithProb_yao G ht (by norm_num) F hB

end QueryComplexity

end ComplexityLowerBoundTransfer
