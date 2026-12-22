module

public import PaperLib.Analysis.Convex.LogConcave
public import PaperLib.Combinatorics.Enumerative.LogConcaveSeq
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Lattice.Nat
public import TauCeti.Analysis.Convex.LogConcave

import Mathlib.Tactic.Ring

/-!
# Eventual Log-Concavity Thresholds, Exception Sets, and Regular-Partition Stabilization

This module develops universe-polymorphic eventual log-concavity thresholds and positive-index
exception sets for sequences $a : \mathbb{N} \to R$ over preordered monoids, proves bidirectional
characterizations for positive thresholds, global log-concavity ($M = 1$), shifted tails, finite
prefixes, discriminants, and unbounded-exception sequences ($M = 0$), establishes invariance along
multiplicative order embeddings and natural-number casts, bridges continuous log-concave functions
(`TauCeti.LogConcave` and `Convex.LogConcaveOn`) to discrete sequences and thresholds, evaluates
benchmarks across all three threshold regimes ($M = 1$, $M = 0$, and $1 < M < \infty$), and states
the eventual log-concavity threshold stabilization conjecture for $k$-regular integer partitions.

## Main declarations

- `Combinatorics.logConcaveThreshold`, `Combinatorics.logConcaveThreshold_def`,
  `Combinatorics.logConcaveThreshold_eq_iff`, `Combinatorics.logConcaveThreshold_eq_one_iff`,
  `Combinatorics.logConcaveThreshold_eq_zero_iff`: eventual log-concavity threshold
  $\inf \{N \in \mathbb{N} : \forall n \ge N,\ \mathrm{IsLogConcaveAt}\ a\ n\}$ and exact
  characterizations of positive, unit, and zero thresholds.
- `Combinatorics.logConcaveThreshold_pos_iff_eventually`,
  `Combinatorics.logConcaveThreshold_pos_iff_finite_exceptionSet`,
  `Combinatorics.logConcaveThreshold_eq_zero_iff_infinite_exceptionSet`,
  `Combinatorics.logConcaveThreshold_eq_succ_iff_isLogConcaveSeq_shift`,
  `Combinatorics.logConcaveThreshold_pos_iff_exists_isLogConcaveSeq_shift`,
  `Combinatorics.logConcaveThreshold_eq_one_iff_forall_isLogConcaveFin`: filter-eventual,
  finiteness, shifted-sequence, and finite-prefix characterizations of `logConcaveThreshold`.
- `Combinatorics.logConcaveExceptionSet_eq_setOf_logConcaveDiscr_lt_zero`,
  `Combinatorics.logConcaveExceptionSet_eq_setOf_natLogConcaveDiscr_lt_zero`,
  `Combinatorics.logConcaveThreshold_eq_one_iff_logConcaveDiscr_nonneg`,
  `Combinatorics.logConcaveThreshold_eq_one_iff_natLogConcaveDiscr_nonneg`: signed-discriminant
  characterizations of exception sets and unit thresholds.
- `Combinatorics.isLogConcaveSeq_of_logConcave`, `Combinatorics.logConcaveThreshold_of_logConcave`,
  `Combinatorics.isLogConcaveSeq_of_logConcaveOn`,
  `Combinatorics.logConcaveThreshold_of_logConcaveOn`,
  `Combinatorics.logConcaveThreshold_of_concaveOn_log`,
  `Combinatorics.logConcaveThreshold_pos_of_logConcaveOn_Ici`: discrete sampling bridges from
  `TauCeti.LogConcave` and `Convex.LogConcaveOn` to `IsLogConcaveSeq` and `logConcaveThreshold`.
- `Combinatorics.logConcaveThreshold_orderEmbedding`, `Combinatorics.logConcaveThreshold_natCast`:
  invariance of eventual log-concavity thresholds under multiplicative order embeddings and casts
  from $\mathbb{N}$ into strictly ordered semirings.
- `Combinatorics.logConcaveExceptionSet`,
  `Combinatorics.mem_logConcaveExceptionSet_iff_isStrictLogConvexAt`,
  `Combinatorics.logConcaveExceptionSet_eq_empty_iff`,
  `Combinatorics.logConcaveExceptionSet_subset_Ico_of_logConcaveThreshold_eq`,
  `Combinatorics.finite_logConcaveExceptionSet_of_logConcaveThreshold_pos`: positive-index
  log-concavity exception set $\{n \ge 1 : \neg\,\mathrm{IsLogConcaveAt}\ a\ n\}$ and its bridges
  to strict log-convexity, interval containment $[1, M)$, and finiteness.
- `Combinatorics.logConcaveThreshold_geom`, `Combinatorics.logConcaveExceptionSet_geom`,
  `Combinatorics.logConcaveThreshold_factorial`, `Combinatorics.logConcaveExceptionSet_factorial`,
  `Combinatorics.logConcaveThreshold_sq_add_four`,
  `Combinatorics.logConcaveExceptionSet_sq_add_four`: unconditional evaluations across unit ($1$),
  zero ($0$), and nontrivial positive ($3$) threshold regimes.
- `Nat.Partition.RegularLogConcaveThresholdConjectureAt`,
  `Nat.Partition.RegularLogConcaveThresholdConjecture`,
  `Nat.Partition.RegularLogConcaveThresholdConjecture.isLogConcaveAt_restricted`,
  `Nat.Partition.RegularLogConcaveThresholdConjecture.not_isLogConcaveAt_restricted_25`: open
  conjecture that for every modulus $k \ge 30$, the eventual log-concavity threshold of the
  $k$-regular partition function equals $26$ (W. Craig and A. Pun, *Research in Number Theory*
  **7** (2021), Art. 5, Remark 1.3; B. Heim and M. Neuhauser, *Research in Number Theory* **11**
  (2025), Art. 121), together with conditional corollaries.

## References

* Bernhard Heim, Markus Neuhauser, *Inequalities for $k$-regular partitions*, arXiv:2406.10987
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics

section Preorder

variable {R : Type*} [Monoid R] [Preorder R]

/-- The **eventual log-concavity threshold** of a sequence $a : \mathbb{N} \to R$, defined as
$\inf \{N \in \mathbb{N} : \forall n \ge N,\ \mathrm{IsLogConcaveAt}\ a\ n\}$. When no tail of $a$
is log-concave, the empty infimum in $\mathbb{N}$ takes value $0$; every attained tail threshold
satisfies $N \ge 1$ because `IsLogConcaveAt a 0` is `False`. -/
noncomputable def logConcaveThreshold (a : ℕ → R) : ℕ :=
  sInf {N : ℕ | ∀ n ≥ N, IsLogConcaveAt a n}

/-- Definitional unfolding of `Combinatorics.logConcaveThreshold`. -/
theorem logConcaveThreshold_def (a : ℕ → R) :
    logConcaveThreshold a = sInf {N : ℕ | ∀ n ≥ N, IsLogConcaveAt a n} := by rfl

/-- No sequence $a : \mathbb{N} \to R$ satisfies `IsLogConcaveAt a n` for every $n \ge 0$, because
`IsLogConcaveAt a 0` never holds. -/
theorem not_forall_ge_zero_isLogConcaveAt (a : ℕ → R) :
    ¬ (∀ n ≥ 0, IsLogConcaveAt a n) :=
  fun h ↦ not_isLogConcaveAt_zero a (h 0 (Nat.zero_le 0))

/-- Exact bidirectional characterization of `logConcaveThreshold a = M` for $1 \le M$: the sequence
$a$ is log-concave at every $n \ge M$ and fails to be log-concave at $M - 1$. -/
theorem logConcaveThreshold_eq_iff {a : ℕ → R} {M : ℕ} (hM : 1 ≤ M) :
    logConcaveThreshold a = M ↔
      (∀ n ≥ M, IsLogConcaveAt a n) ∧ ¬ IsLogConcaveAt a (M - 1) := by
  rw [logConcaveThreshold_def]
  set S : Set ℕ := {N : ℕ | ∀ n ≥ N, IsLogConcaveAt a n}
  constructor
  · intro hth
    have hne : S.Nonempty := by
      rcases S.eq_empty_or_nonempty with h_empty | hne
      · rw [h_empty, Nat.sInf_empty] at hth; omega
      · exact hne
    have hmem : M ∈ S := hth ▸ Nat.sInf_mem hne
    refine ⟨hmem, fun hpred ↦ ?_⟩
    have hpred_mem : M - 1 ∈ S := fun n hn ↦ by
      rcases eq_or_lt_of_le hn with rfl | hlt
      · exact hpred
      · exact hmem n (by omega)
    have hle : sInf S ≤ M - 1 := Nat.sInf_le hpred_mem
    omega
  · rintro ⟨hge, hnot⟩
    have hle : sInf S ≤ M := Nat.sInf_le hge
    have hmem : sInf S ∈ S := Nat.sInf_mem ⟨M, hge⟩
    by_contra hne
    exact hnot (hmem (M - 1) (by omega))

/-- If `logConcaveThreshold a = M` with $1 \le M$, then `IsLogConcaveAt a n` holds for every
$n \ge M$. -/
theorem isLogConcaveAt_of_logConcaveThreshold_eq {a : ℕ → R} {M n : ℕ}
    (hM : 1 ≤ M) (hth : logConcaveThreshold a = M) (hn : M ≤ n) : IsLogConcaveAt a n :=
  ((logConcaveThreshold_eq_iff hM).mp hth).1 n hn

/-- If `logConcaveThreshold a = M` with $1 \le M$, then `IsLogConcaveAt a (M - 1)` does not
hold. -/
theorem not_isLogConcaveAt_pred_of_logConcaveThreshold_eq {a : ℕ → R} {M : ℕ}
    (hM : 1 ≤ M) (hth : logConcaveThreshold a = M) : ¬ IsLogConcaveAt a (M - 1) :=
  ((logConcaveThreshold_eq_iff hM).mp hth).2

/-- A sequence $a : \mathbb{N} \to R$ has `logConcaveThreshold a = 1` if and only if $a$ is
globally log-concave (`IsLogConcaveSeq a`). -/
theorem logConcaveThreshold_eq_one_iff {a : ℕ → R} :
    logConcaveThreshold a = 1 ↔ IsLogConcaveSeq a := by
  rw [logConcaveThreshold_eq_iff le_rfl, Nat.sub_self, isLogConcaveSeq_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, not_isLogConcaveAt_zero a⟩⟩

/-- A sequence $a : \mathbb{N} \to R$ has `logConcaveThreshold a = 0` if and only if $a$ has
arbitrarily large log-concavity exceptions
($\forall N,\ \exists n \ge N,\ \neg\,\mathrm{IsLogConcaveAt}\ a\ n$). -/
theorem logConcaveThreshold_eq_zero_iff {a : ℕ → R} :
    logConcaveThreshold a = 0 ↔ ∀ N : ℕ, ∃ n ≥ N, ¬ IsLogConcaveAt a n := by
  rw [logConcaveThreshold_def, Nat.sInf_eq_zero]
  simp only [Set.mem_ofPred_eq, not_forall_ge_zero_isLogConcaveAt a, false_or,
    Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h N
    have hN := h N
    push Not at hN
    exact hN
  · intro h N hN
    obtain ⟨n, hn, hnot⟩ := h N
    exact hnot (hN n hn)

/-- The **positive-index log-concavity exception set** of $a : \mathbb{N} \to R$, consisting of
all indices $n \ge 1$ at which `IsLogConcaveAt a n` fails. -/
def logConcaveExceptionSet (a : ℕ → R) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ¬ IsLogConcaveAt a n}

/-- Definitional unfolding of `Combinatorics.logConcaveExceptionSet`. -/
theorem logConcaveExceptionSet_def (a : ℕ → R) :
    logConcaveExceptionSet a = {n : ℕ | 1 ≤ n ∧ ¬ IsLogConcaveAt a n} := by rfl

@[simp, grind =]
theorem mem_logConcaveExceptionSet {a : ℕ → R} {n : ℕ} :
    n ∈ logConcaveExceptionSet a ↔ 1 ≤ n ∧ ¬ IsLogConcaveAt a n := by rfl

/-- The boundary index $0$ never belongs to `logConcaveExceptionSet a`. -/
theorem zero_notMem_logConcaveExceptionSet (a : ℕ → R) :
    0 ∉ logConcaveExceptionSet a := by simp

/-- `logConcaveExceptionSet a` is empty if and only if $a$ is globally log-concave. -/
theorem logConcaveExceptionSet_eq_empty_iff {a : ℕ → R} :
    logConcaveExceptionSet a = ∅ ↔ IsLogConcaveSeq a := by
  rw [Set.eq_empty_iff_forall_notMem, isLogConcaveSeq_iff]
  simp only [mem_logConcaveExceptionSet, not_and, Classical.not_not]

/-- If `logConcaveThreshold a = M` with $1 \le M$, then no index $n \ge M$ lies in
`logConcaveExceptionSet a`. -/
theorem notMem_logConcaveExceptionSet_of_logConcaveThreshold_eq {a : ℕ → R} {M n : ℕ}
    (hM : 1 ≤ M) (hth : logConcaveThreshold a = M) (hn : M ≤ n) :
    n ∉ logConcaveExceptionSet a :=
  fun hmem ↦ hmem.2 (isLogConcaveAt_of_logConcaveThreshold_eq hM hth hn)

/-- If `logConcaveThreshold a = M` with $1 \le M$, then `logConcaveExceptionSet a` is contained in
the half-open integer interval $[1, M)$. -/
theorem logConcaveExceptionSet_subset_Ico_of_logConcaveThreshold_eq {a : ℕ → R} {M : ℕ}
    (hM : 1 ≤ M) (hth : logConcaveThreshold a = M) :
    logConcaveExceptionSet a ⊆ Set.Ico 1 M := fun _ hn ↦
  ⟨hn.1, lt_of_not_ge fun hge ↦
    notMem_logConcaveExceptionSet_of_logConcaveThreshold_eq hM hth hge hn⟩

/-- Whenever `0 < logConcaveThreshold a`, the exception set `logConcaveExceptionSet a` is
finite. -/
theorem finite_logConcaveExceptionSet_of_logConcaveThreshold_pos {a : ℕ → R}
    (hpos : 0 < logConcaveThreshold a) : (logConcaveExceptionSet a).Finite :=
  (Set.finite_Ico 1 (logConcaveThreshold a)).subset
    (logConcaveExceptionSet_subset_Ico_of_logConcaveThreshold_eq hpos rfl)

/-- `0 < logConcaveThreshold a` holds if and only if `a` is eventually log-concave along
`Filter.atTop`. -/
theorem logConcaveThreshold_pos_iff_eventually {a : ℕ → R} :
    0 < logConcaveThreshold a ↔ ∀ᶠ n in Filter.atTop, IsLogConcaveAt a n := by
  rw [Nat.pos_iff_ne_zero, ne_eq, logConcaveThreshold_eq_zero_iff, Filter.eventually_atTop]
  push Not
  rfl

/-- `0 < logConcaveThreshold a` holds if and only if the positive-index exception set
`logConcaveExceptionSet a` is finite. -/
theorem logConcaveThreshold_pos_iff_finite_exceptionSet {a : ℕ → R} :
    0 < logConcaveThreshold a ↔ (logConcaveExceptionSet a).Finite := by
  refine ⟨finite_logConcaveExceptionSet_of_logConcaveThreshold_pos, fun hfin ↦ ?_⟩
  rw [logConcaveThreshold_pos_iff_eventually, Filter.eventually_atTop]
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨B + 1, fun n hn ↦ ?_⟩
  by_contra hnot
  have hmem : n ∈ logConcaveExceptionSet a := ⟨by omega, hnot⟩
  have hle : n ≤ B := hB hmem
  omega

/-- `logConcaveThreshold a = 0` holds if and only if `logConcaveExceptionSet a` is infinite. -/
theorem logConcaveThreshold_eq_zero_iff_infinite_exceptionSet {a : ℕ → R} :
    logConcaveThreshold a = 0 ↔ (logConcaveExceptionSet a).Infinite := by
  rw [Set.Infinite, ← logConcaveThreshold_pos_iff_finite_exceptionSet, Nat.pos_iff_ne_zero, not_not]

private lemma isLogConcaveSeq_shift_iff_forall_ge {a : ℕ → R} {d : ℕ} :
    IsLogConcaveSeq (fun k ↦ a (k + d)) ↔ ∀ n ≥ d + 1, IsLogConcaveAt a n := by
  rw [isLogConcaveSeq_iff_succ]
  constructor
  · intro h n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hk := h k
    have heq1 : k + (d + 1) = (k + d) + 1 := by omega
    have heq2 : k + 2 + d = (k + d) + 2 := by omega
    have heq3 : k + 1 + d = (k + d) + 1 := by omega
    rw [heq1, isLogConcaveAt_succ_iff]
    simpa only [heq2, heq3] using hk
  · intro h k
    have hk := h ((k + d) + 1) (by omega)
    rw [isLogConcaveAt_succ_iff] at hk
    have heq2 : k + 2 + d = (k + d) + 2 := by omega
    have heq3 : k + 1 + d = (k + d) + 1 := by omega
    simpa only [heq2, heq3] using hk

/-- For any `d : ℕ`, `logConcaveThreshold a = d + 1` holds if and only if the `d`-shifted tail
`k ↦ a (k + d)` is globally log-concave while `a` fails log-concavity at `d`. -/
theorem logConcaveThreshold_eq_succ_iff_isLogConcaveSeq_shift {a : ℕ → R} {d : ℕ} :
    logConcaveThreshold a = d + 1 ↔
      IsLogConcaveSeq (fun k ↦ a (k + d)) ∧ ¬ IsLogConcaveAt a d := by
  rw [logConcaveThreshold_eq_iff (by omega), Nat.add_sub_cancel,
    isLogConcaveSeq_shift_iff_forall_ge]

/-- `0 < logConcaveThreshold a` holds if and only if some shift `k ↦ a (k + d)` of `a` is
globally log-concave. -/
theorem logConcaveThreshold_pos_iff_exists_isLogConcaveSeq_shift {a : ℕ → R} :
    0 < logConcaveThreshold a ↔ ∃ d : ℕ, IsLogConcaveSeq (fun k ↦ a (k + d)) := by
  rw [logConcaveThreshold_pos_iff_eventually, Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, isLogConcaveSeq_shift_iff_forall_ge.mpr fun n hn ↦ hN n (by omega)⟩
  · rintro ⟨d, hd⟩
    exact ⟨d + 1, isLogConcaveSeq_shift_iff_forall_ge.mp hd⟩

/-- `logConcaveThreshold a = 1` holds if and only if every finite prefix of `a` satisfies
`IsLogConcaveFin`. -/
theorem logConcaveThreshold_eq_one_iff_forall_isLogConcaveFin {a : ℕ → R} :
    logConcaveThreshold a = 1 ↔ ∀ m : ℕ, IsLogConcaveFin (fun i : Fin m ↦ a i.val) :=
  logConcaveThreshold_eq_one_iff.trans (isLogConcaveSeq_iff_forall_isLogConcaveFin a)

end Preorder

section TransferAndLinearOrder

/-- Multiplicative order embeddings between preordered monoids preserve `logConcaveThreshold`. -/
theorem logConcaveThreshold_orderEmbedding {R S : Type*} [Monoid R] [Preorder R]
    [Monoid S] [Preorder S] (e : R ↪o S) (hmul : ∀ x y, e (x * y) = e x * e y) (a : ℕ → R) :
    logConcaveThreshold (e ∘ a) = logConcaveThreshold a := by
  simp only [logConcaveThreshold_def, isLogConcaveAt_orderEmbedding_iff e hmul]

/-- Casting an $\mathbb{N}$-valued sequence into any strictly ordered semiring preserves
`logConcaveThreshold`. -/
theorem logConcaveThreshold_natCast {S : Type*} [Semiring S] [PartialOrder S]
    [IsStrictOrderedRing S] (a : ℕ → ℕ) :
    logConcaveThreshold (fun k ↦ (a k : S)) = logConcaveThreshold a := by
  simp only [logConcaveThreshold_def, isLogConcaveAt_natCast_iff]

/-- Over a linearly ordered monoid, membership in `logConcaveExceptionSet a` is equivalent to
strict log-convexity `IsStrictLogConvexAt a n` at every index $n \in \mathbb{N}$. -/
theorem mem_logConcaveExceptionSet_iff_isStrictLogConvexAt {R : Type*} [Monoid R] [LinearOrder R]
    {a : ℕ → R} {n : ℕ} :
    n ∈ logConcaveExceptionSet a ↔ IsStrictLogConvexAt a n := by
  by_cases hn : 1 ≤ n
  · simp only [mem_logConcaveExceptionSet, hn, true_and,
      isStrictLogConvexAt_iff_not_isLogConcaveAt hn]
  · have hn0 : n = 0 := by omega
    subst hn0
    simp

/-- Over a linearly ordered ring, `logConcaveExceptionSet a` is the set of indices where the
signed discriminant `logConcaveDiscr a n` is strictly negative. -/
theorem logConcaveExceptionSet_eq_setOf_logConcaveDiscr_lt_zero {R : Type*}
    [Ring R] [LinearOrder R] [IsOrderedAddMonoid R] (a : ℕ → R) :
    logConcaveExceptionSet a = {n : ℕ | logConcaveDiscr a n < 0} := by
  ext n
  rw [mem_logConcaveExceptionSet_iff_isStrictLogConvexAt, Set.mem_ofPred_eq,
    logConcaveDiscr_neg_iff]

/-- For an $\mathbb{N}$-valued sequence, `logConcaveExceptionSet a` is the set of indices where
the integer-valued discriminant `natLogConcaveDiscr a n` is strictly negative. -/
theorem logConcaveExceptionSet_eq_setOf_natLogConcaveDiscr_lt_zero (a : ℕ → ℕ) :
    logConcaveExceptionSet a = {n : ℕ | natLogConcaveDiscr a n < 0} := by
  ext n
  rw [mem_logConcaveExceptionSet_iff_isStrictLogConvexAt, Set.mem_ofPred_eq,
    natLogConcaveDiscr_neg_iff]

/-- Over a partially ordered ring, `logConcaveThreshold a = 1` holds if and only if
`0 ≤ logConcaveDiscr a n` for every $n \in \mathbb{N}$. -/
theorem logConcaveThreshold_eq_one_iff_logConcaveDiscr_nonneg {R : Type*}
    [Ring R] [PartialOrder R] [IsOrderedAddMonoid R] (a : ℕ → R) :
    logConcaveThreshold a = 1 ↔ ∀ n : ℕ, 0 ≤ logConcaveDiscr a n :=
  logConcaveThreshold_eq_one_iff.trans (isLogConcaveSeq_iff_logConcaveDiscr_nonneg a)

/-- For an $\mathbb{N}$-valued sequence, `logConcaveThreshold a = 1` holds if and only if
`0 ≤ natLogConcaveDiscr a n` for every $n \in \mathbb{N}$. -/
theorem logConcaveThreshold_eq_one_iff_natLogConcaveDiscr_nonneg (a : ℕ → ℕ) :
    logConcaveThreshold a = 1 ↔ ∀ n : ℕ, 0 ≤ natLogConcaveDiscr a n :=
  logConcaveThreshold_eq_one_iff.trans (isLogConcaveSeq_iff_natLogConcaveDiscr_nonneg a)

end TransferAndLinearOrder

section ContinuousBridges

/-- Sampling a `TauCeti.LogConcave` function $f : \mathbb{R} \to [0, \infty]$ at the natural
numbers yields a globally log-concave sequence. -/
theorem isLogConcaveSeq_of_logConcave {f : ℝ → ENNReal} (hf : TauCeti.LogConcave f) :
    IsLogConcaveSeq (fun n : ℕ ↦ f (n : ℝ)) := by
  rw [isLogConcaveSeq_iff_succ]
  intro k
  have hmid : ((1 / 2 : ℝ) • (k : ℝ) + (1 / 2 : ℝ) • ((k + 2 : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) := by
    push_cast
    simp only [smul_eq_mul]
    ring
  have hle := hf.rpow_mul_rpow_le (x := (k : ℝ)) (y := ((k + 2 : ℕ) : ℝ))
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  rw [hmid] at hle
  have hsq : (f (k : ℝ) ^ (1 / 2 : ℝ) * f ((k + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤
      f ((k + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left hle 2
  rw [mul_pow, ← ENNReal.rpow_natCast (f (k : ℝ) ^ (1 / 2 : ℝ)) 2,
    ← ENNReal.rpow_natCast (f ((k + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) 2,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hsq
  simpa using hsq

/-- Sampling a `TauCeti.LogConcave` function $f : \mathbb{R} \to [0, \infty]$ at the natural
numbers has eventual log-concavity threshold $1$. -/
theorem logConcaveThreshold_of_logConcave {f : ℝ → ENNReal} (hf : TauCeti.LogConcave f) :
    logConcaveThreshold (fun n : ℕ ↦ f (n : ℝ)) = 1 :=
  logConcaveThreshold_eq_one_iff.mpr (isLogConcaveSeq_of_logConcave hf)

private lemma isLogConcaveSeq_shift_of_logConcaveOn_Ici {d : ℕ} {f : ℝ → ℝ}
    (hf : Convex.LogConcaveOn (Set.Ici (d : ℝ)) f) :
    IsLogConcaveSeq (fun k : ℕ ↦ f (((k + d : ℕ) : ℝ))) := by
  rw [isLogConcaveSeq_iff_succ]
  intro k
  have hx : ((k + d : ℕ) : ℝ) ∈ Set.Ici (d : ℝ) := by
    simp only [Set.mem_Ici]
    exact_mod_cast Nat.le_add_left d k
  have hy : ((k + 2 + d : ℕ) : ℝ) ∈ Set.Ici (d : ℝ) := by
    simp only [Set.mem_Ici]
    exact_mod_cast Nat.le_add_left d (k + 2)
  have hmid : ((1 / 2 : ℝ) • ((k + d : ℕ) : ℝ) + (1 / 2 : ℝ) • ((k + 2 + d : ℕ) : ℝ)) =
      ((k + 1 + d : ℕ) : ℝ) := by
    push_cast
    simp only [smul_eq_mul]
    ring
  have hle := hf.apply_ge hx hy (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  rw [hmid] at hle
  have hnn : 0 ≤ f ((k + d : ℕ) : ℝ) ^ (1 / 2 : ℝ) * f ((k + 2 + d : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (hf.nonneg hx) _) (Real.rpow_nonneg (hf.nonneg hy) _)
  have hsq : (f ((k + d : ℕ) : ℝ) ^ (1 / 2 : ℝ) * f ((k + 2 + d : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤
      f ((k + 1 + d : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ hnn hle 2
  rw [mul_pow, ← Real.rpow_natCast (f ((k + d : ℕ) : ℝ) ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_natCast (f ((k + 2 + d : ℕ) : ℝ) ^ (1 / 2 : ℝ)) 2,
    ← Real.rpow_mul (hf.nonneg hx), ← Real.rpow_mul (hf.nonneg hy)] at hsq
  simpa using hsq

/-- Sampling a function $f : \mathbb{R} \to \mathbb{R}$ satisfying `Convex.LogConcaveOn [0, ∞)` at
the natural numbers yields a globally log-concave sequence. -/
theorem isLogConcaveSeq_of_logConcaveOn {f : ℝ → ℝ}
    (hf : Convex.LogConcaveOn (Set.Ici (0 : ℝ)) f) :
    IsLogConcaveSeq (fun n : ℕ ↦ f (n : ℝ)) := by
  simpa using isLogConcaveSeq_shift_of_logConcaveOn_Ici (d := 0) (by simpa using hf)

/-- Sampling a function $f : \mathbb{R} \to \mathbb{R}$ satisfying `Convex.LogConcaveOn [0, ∞)` at
the natural numbers has eventual log-concavity threshold $1$. -/
theorem logConcaveThreshold_of_logConcaveOn {f : ℝ → ℝ}
    (hf : Convex.LogConcaveOn (Set.Ici (0 : ℝ)) f) :
    logConcaveThreshold (fun n : ℕ ↦ f (n : ℝ)) = 1 :=
  logConcaveThreshold_eq_one_iff.mpr (isLogConcaveSeq_of_logConcaveOn hf)

/-- Sampling a strictly positive function $f : \mathbb{R} \to \mathbb{R}$ whose logarithm is
concave on $[0, \infty)$ at the natural numbers has eventual log-concavity threshold $1$. -/
theorem logConcaveThreshold_of_concaveOn_log {f : ℝ → ℝ}
    (hpos : ∀ x : ℝ, 0 ≤ x → 0 < f x)
    (hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x ↦ Real.log (f x))) :
    logConcaveThreshold (fun n : ℕ ↦ f (n : ℝ)) = 1 :=
  logConcaveThreshold_of_logConcaveOn (Convex.ConcaveOn.logConcaveOn_of_log hpos hconc)

/-- If $f : \mathbb{R} \to \mathbb{R}$ satisfies `Convex.LogConcaveOn [d, ∞)` for some $d \in
\mathbb{N}$, then the sampled sequence $n \mapsto f(n)$ has positive eventual log-concavity
threshold bounded above by $d + 1$. -/
theorem logConcaveThreshold_pos_of_logConcaveOn_Ici {d : ℕ} {f : ℝ → ℝ}
    (hf : Convex.LogConcaveOn (Set.Ici (d : ℝ)) f) :
    0 < logConcaveThreshold (fun n : ℕ ↦ f (n : ℝ)) ∧
      logConcaveThreshold (fun n : ℕ ↦ f (n : ℝ)) ≤ d + 1 := by
  have hshift : IsLogConcaveSeq (fun k : ℕ ↦ f (((k + d : ℕ) : ℝ))) :=
    isLogConcaveSeq_shift_of_logConcaveOn_Ici hf
  refine ⟨logConcaveThreshold_pos_iff_exists_isLogConcaveSeq_shift.mpr ⟨d, hshift⟩, ?_⟩
  rw [logConcaveThreshold_def]
  exact Nat.sInf_le (isLogConcaveSeq_shift_iff_forall_ge.mp hshift)

end ContinuousBridges

section Benchmarks

/-- Every geometric progression $k \mapsto c r^k$ over a preordered commutative monoid has
eventual log-concavity threshold $1$. -/
theorem logConcaveThreshold_geom {R : Type*} [CommMonoid R] [Preorder R] (c r : R) :
    logConcaveThreshold (fun k ↦ c * r ^ k) = 1 :=
  logConcaveThreshold_eq_one_iff.mpr (isLogConcaveSeq_geom c r)

/-- Every geometric progression $k \mapsto c r^k$ over a preordered commutative monoid has empty
log-concavity exception set. -/
theorem logConcaveExceptionSet_geom {R : Type*} [CommMonoid R] [Preorder R] (c r : R) :
    logConcaveExceptionSet (fun k ↦ c * r ^ k) = ∅ :=
  logConcaveExceptionSet_eq_empty_iff.mpr (isLogConcaveSeq_geom c r)

/-- The factorial sequence $n \mapsto n!$ has eventual log-concavity threshold $0$. -/
theorem logConcaveThreshold_factorial : logConcaveThreshold Nat.factorial = 0 :=
  logConcaveThreshold_eq_zero_iff.mpr fun N ↦
    ⟨max N 1, le_max_left N 1,
      (isStrictLogConvexAt_factorial (le_max_right N 1)).not_isLogConcaveAt⟩

/-- The log-concavity exception set of the factorial sequence $n \mapsto n!$ is the entire ray
$[1, \infty)$ in $\mathbb{N}$. -/
theorem logConcaveExceptionSet_factorial :
    logConcaveExceptionSet Nat.factorial = Set.Ici 1 := by
  ext n
  simp only [mem_logConcaveExceptionSet_iff_isStrictLogConvexAt, Set.mem_Ici]
  exact ⟨fun h ↦ h.1, fun hn ↦ isStrictLogConvexAt_factorial hn⟩

private lemma isLogConcaveAt_sq_add_four_iff {n : ℕ} (hn : 1 ≤ n) :
    IsLogConcaveAt (fun k : ℕ ↦ k ^ 2 + 4) n ↔ 3 ≤ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [isLogConcaveAt_succ_iff]
  constructor
  · intro h
    by_contra hlt
    have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with rfl | rfl <;> omega
  · intro h
    have hm : 2 ≤ m := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hcalc : ((d + 2 + 1) ^ 2 + 4) ^ 2 =
        ((d + 2) ^ 2 + 4) * ((d + 2 + 2) ^ 2 + 4) + (2 * d ^ 2 + 12 * d + 9) := by ring
    omega

/-- The positive quadratic sequence $n \mapsto n^2 + 4$ has eventual log-concavity threshold $3$,
witnessing the nontrivial positive threshold regime $1 < M < \infty$. -/
theorem logConcaveThreshold_sq_add_four :
    logConcaveThreshold (fun k : ℕ ↦ k ^ 2 + 4) = 3 := by
  rw [logConcaveThreshold_eq_iff (by omega)]
  refine ⟨fun n hn ↦ (isLogConcaveAt_sq_add_four_iff (by omega)).mpr hn, ?_⟩
  rw [show (3 : ℕ) - 1 = 2 by rfl, isLogConcaveAt_sq_add_four_iff (by omega)]
  omega

/-- The positive quadratic sequence $n \mapsto n^2 + 4$ has finite nonempty exception set
$\{1, 2\}$. -/
theorem logConcaveExceptionSet_sq_add_four :
    logConcaveExceptionSet (fun k : ℕ ↦ k ^ 2 + 4) = {1, 2} := by
  ext n
  simp only [mem_logConcaveExceptionSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hn : 1 ≤ n
  · rw [isLogConcaveAt_sq_add_four_iff hn]
    omega
  · omega

end Benchmarks

end Combinatorics

namespace Nat.Partition

open scoped Finset

/-- Pointwise modulus-$k$ formulation of the regular-partition log-concavity threshold
conjecture: the sequence $n \mapsto p_k(n)$ counting partitions of $n$ into parts not divisible
by $k$ has eventual log-concavity threshold $26$ (W. Craig and A. Pun, *Research in Number Theory*
**7** (2021), Art. 5, Remark 1.3; B. Heim and M. Neuhauser, *Research in Number Theory* **11**
(2025), Art. 121). -/
def RegularLogConcaveThresholdConjectureAt (k : ℕ) : Prop :=
  Combinatorics.logConcaveThreshold
    (fun n ↦ #(Nat.Partition.restricted n (fun m ↦ ¬ k ∣ m))) = 26

/-- Definitional unfolding of `Nat.Partition.RegularLogConcaveThresholdConjectureAt`. -/
theorem regularLogConcaveThresholdConjectureAt_def (k : ℕ) :
    RegularLogConcaveThresholdConjectureAt k =
      (Combinatorics.logConcaveThreshold
        (fun n ↦ #(Nat.Partition.restricted n (fun m ↦ ¬ k ∣ m))) = 26) := by
  rfl

@[simp, grind =]
theorem regularLogConcaveThresholdConjectureAt_iff {k : ℕ} :
    RegularLogConcaveThresholdConjectureAt k ↔
      Combinatorics.logConcaveThreshold
        (fun n ↦ #(Nat.Partition.restricted n (fun m ↦ ¬ k ∣ m))) = 26 := by
  rfl

/-- The **regular-partition eventual log-concavity threshold stabilization conjecture**: for every
modulus $k \ge 30$, the $k$-regular partition sequence $n \mapsto p_k(n)$ has eventual
log-concavity threshold equal to $26$ (W. Craig and A. Pun, *Research in Number Theory* **7**
(2021), Art. 5, Remark 1.3; B. Heim and M. Neuhauser, *Research in Number Theory* **11** (2025),
Art. 121). -/
def RegularLogConcaveThresholdConjecture : Prop :=
  ∀ k : ℕ, 30 ≤ k →
    Combinatorics.logConcaveThreshold
      (fun n ↦ #(Nat.Partition.restricted n (fun m ↦ ¬ k ∣ m))) = 26

/-- Definitional unfolding of `Nat.Partition.RegularLogConcaveThresholdConjecture`. -/
theorem regularLogConcaveThresholdConjecture_def :
    RegularLogConcaveThresholdConjecture =
      (∀ k : ℕ, 30 ≤ k →
        Combinatorics.logConcaveThreshold
          (fun n ↦ #(Nat.Partition.restricted n (fun m ↦ ¬ k ∣ m))) = 26) := by
  rfl

/-- Characterization of `Nat.Partition.RegularLogConcaveThresholdConjecture` as a universal
statement over all moduli $k \ge 30$. -/
theorem regularLogConcaveThresholdConjecture_iff :
    RegularLogConcaveThresholdConjecture ↔
      ∀ k : ℕ, 30 ≤ k →
        Combinatorics.logConcaveThreshold
          (fun n ↦ #(Nat.Partition.restricted n (fun m ↦ ¬ k ∣ m))) = 26 := by
  rfl

/-- Equivalence between `RegularLogConcaveThresholdConjecture` and universal quantification over
`RegularLogConcaveThresholdConjectureAt k` for all $k \ge 30$. -/
theorem regularLogConcaveThresholdConjecture_iff_forall_at :
    RegularLogConcaveThresholdConjecture ↔
      ∀ k : ℕ, 30 ≤ k → RegularLogConcaveThresholdConjectureAt k := by
  rfl

/-- Assuming `RegularLogConcaveThresholdConjecture`, for every $k \ge 30$ and $n \ge 26$ the
$k$-regular partition sequence is log-concave at $n$. -/
theorem RegularLogConcaveThresholdConjecture.isLogConcaveAt_restricted
    (h : RegularLogConcaveThresholdConjecture) {k n : ℕ} (hk : 30 ≤ k) (hn : 26 ≤ n) :
    IsLogConcaveAt (fun m ↦ #(Nat.Partition.restricted m (fun d ↦ ¬ k ∣ d))) n :=
  Combinatorics.isLogConcaveAt_of_logConcaveThreshold_eq (by omega)
    (regularLogConcaveThresholdConjecture_iff.mp h k hk) hn

/-- Assuming `RegularLogConcaveThresholdConjecture`, for every $k \ge 30$ the $k$-regular
partition sequence fails log-concavity at $n = 25$. -/
theorem RegularLogConcaveThresholdConjecture.not_isLogConcaveAt_restricted_25
    (h : RegularLogConcaveThresholdConjecture) {k : ℕ} (hk : 30 ≤ k) :
    ¬ IsLogConcaveAt (fun m ↦ #(Nat.Partition.restricted m (fun d ↦ ¬ k ∣ d))) 25 :=
  Combinatorics.not_isLogConcaveAt_pred_of_logConcaveThreshold_eq (M := 26) (by omega)
    (regularLogConcaveThresholdConjecture_iff.mp h k hk)

end Nat.Partition
