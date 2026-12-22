/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Separable Convex Integer Resource Allocation and Greedy Prefix Chains

This module develops the discrete marginal-analysis theory of separable convex integer resource
allocation due to Fox (1966) and Ibaraki and Katoh (1988) over arbitrary finite ground types `ι`
and linearly ordered additive commutative groups `K` under standard Lean axioms.

Given coordinatewise cost functions `c : ι → ℕ → K` with forward marginal increments
`marginalIncrement c i r = c i (r + 1) - c i r`:
1. **Separable cost and telescoping representation**:
   `Optimization.separableCost c n = ∑ i, c i (n i)` decomposes via coordinatewise telescoping into
   the base value `∑ i, c i 0` plus the sum of `marginalIncrement c i r` over the allocation
   epigraph `allocationSubgraph n = {(i, r) : ι × ℕ | r < n i}` of cardinality `∑ i, n i`.
2. **Greedy prefix chains (`IsGreedyPrefixChain`, `greedyPrefixChain`)**:
   repeatedly incrementing a coordinate attaining the minimum next marginal increment produces a
   nested sequence `g : ℕ → ι → ℕ` with `g 0 = 0`,
   `g (q + 1) = Function.update (g q) i (g q i + 1)`, and `∑ i, g q i = q`.
3. **Downward closure of smallest-increment sets and nested fixed-cardinality optimality**:
   when `r ↦ marginalIncrement c i r` is monotone for every `i`, any subset selecting smallest
   increments is downward closed in each coordinate under strict monotonicity, and under weak
   monotonicity the greedy prefix subgraph `allocationSubgraph (g q)` is downward closed and
   selects `q` smallest increments. By a bijection exchange argument on symmetric differences of
   equal-cardinality finite sets, `g q` minimizes `separableCost c n` over all `n : ι → ℕ` with
   `∑ i, n i = q` simultaneously for every `q : ℕ`.
4. **Joint cardinality-penalized optimization**:
   for any cardinality-only penalty `φ : ℕ → K` and bound `Kmax : ℕ`, minimizing
   `separableCost c n + φ (∑ i, n i)` over `{n : ι → ℕ | ∑ i, n i ≤ Kmax}` reduces to minimizing
   the one-dimensional prefix sequence `q ↦ separableCost c (g q) + φ q` over `q ≤ Kmax`.
5. **Non-vacuity and sharpness witnesses**:
   a concrete three-coordinate strictly convex allocation witness on `Fin 3 → ℕ` over `ℤ`, together
   with a two-coordinate non-convex counterexample demonstrating that greedy prefix selection fails
   to be optimal when marginal increments are not nondecreasing.

## Main declarations

* `Optimization.separableCost`, `Optimization.marginalIncrement`,
  `Optimization.allocationSubgraph`: separable objective, forward marginal increments, and finite
  coordinate-step subgraph.
* `Optimization.separableCost_eq_base_add_sum_marginalIncrement`,
  `Optimization.separableCost_eq_base_add_sum_allocationSubgraph`: telescoping identities.
* `Optimization.IsGreedyStep`, `Optimization.IsGreedyPrefixChain`,
  `Optimization.greedyStepChoice`, `Optimization.greedyPrefixChain`: greedy step predicate,
  nested greedy prefix chain predicate, and canonical greedy chain construction on `[Nonempty ι]`.
* `Optimization.separableCost_le_of_forall_mem_sdiff_le`,
  `Optimization.downwardClosed_of_strictMono_marginalIncrement`: symmetric-difference exchange
  bound and strict-convexity downward closure of smallest-increment selections.
* `Optimization.separableCost_le_of_isGreedyPrefixChain`,
  `Optimization.separableCost_greedyPrefixChain_le`: Fox–Ibaraki–Katoh fixed-cardinality optimality
  simultaneously for every total budget `q : ℕ`.
* `Optimization.separableCost_add_penalty_le_of_isGreedyPrefixChain`,
  `Optimization.exists_mem_Iic_isGreedyPrefixChain_global_min`,
  `Optimization.separableCost_add_penalty_greedyPrefixChain_le`: joint optimality over budgets
  `q ≤ Kmax` under an arbitrary cardinality penalty `φ : ℕ → K`.
* `Optimization.finThreeQuadraticChain_optimal`,
  `Optimization.nonMonotoneIncrement_greedy_suboptimal`: intended-domain witness and sharpness
  counterexample.

## References

* Mohammad Kazemi, Mert Ozates, *Exact Joint MAP Decoding for Unknown Load and Message Counts in
  Orthogonal Unsourced Random Access*, arXiv:2610.20389 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace Optimization

open scoped BigOperators

/-! ### 1. Separable objectives, marginal increments, and step subgraphs -/

section Objective

variable {ι K : Type*}

/-- Separable objective `∑ i, c i (n i)` of an integer resource allocation `n : ι → ℕ` on a finite
index type `ι`. -/
def separableCost [Fintype ι] [AddCommMonoid K] (c : ι → ℕ → K) (n : ι → ℕ) : K :=
  ∑ i, c i (n i)

theorem separableCost_def [Fintype ι] [AddCommMonoid K] (c : ι → ℕ → K) :
    separableCost c = fun n ↦ ∑ i, c i (n i) := by
  rfl

@[simp, grind =]
theorem separableCost_apply [Fintype ι] [AddCommMonoid K] (c : ι → ℕ → K) (n : ι → ℕ) :
    separableCost c n = ∑ i, c i (n i) := by
  rfl

theorem separableCost_zero [Fintype ι] [AddCommMonoid K] (c : ι → ℕ → K) :
    separableCost c 0 = ∑ i, c i 0 := by
  rfl

/-- Forward marginal cost increment `c i (r + 1) - c i r` of adding the `(r + 1)`-st unit to
coordinate `i`. -/
def marginalIncrement [Sub K] (c : ι → ℕ → K) (i : ι) (r : ℕ) : K :=
  c i (r + 1) - c i r

theorem marginalIncrement_def [Sub K] (c : ι → ℕ → K) :
    marginalIncrement c = fun i r ↦ c i (r + 1) - c i r := by
  rfl

@[simp, grind =]
theorem marginalIncrement_apply [Sub K] (c : ι → ℕ → K) (i : ι) (r : ℕ) :
    marginalIncrement c i r = c i (r + 1) - c i r := by
  rfl

/-- Coordinatewise telescoping identity expressing `c i k` as `c i 0` plus the sum of the first `k`
marginal increments. -/
theorem apply_eq_zero_add_sum_marginalIncrement [AddCommGroup K] (c : ι → ℕ → K) (i : ι) (k : ℕ) :
    c i k = c i 0 + ∑ r ∈ Finset.range k, marginalIncrement c i r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, marginalIncrement_apply, add_sub_cancel]

/-- Separable cost decomposes into the zero-allocation base cost plus coordinatewise sums of
marginal increments. -/
theorem separableCost_eq_base_add_sum_marginalIncrement [Fintype ι] [AddCommGroup K]
    (c : ι → ℕ → K) (n : ι → ℕ) :
    separableCost c n =
      separableCost c 0 + ∑ i, ∑ r ∈ Finset.range (n i), marginalIncrement c i r := by
  rw [separableCost_apply, separableCost_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact apply_eq_zero_add_sum_marginalIncrement c i (n i)

/-- Updating coordinate `i` of `n` from `n i` to `n i + 1` adds `marginalIncrement c i (n i)` to
`separableCost c n`. -/
theorem separableCost_update_succ [Fintype ι] [DecidableEq ι] [AddCommGroup K]
    (c : ι → ℕ → K) (n : ι → ℕ) (i : ι) :
    separableCost c (Function.update n i (n i + 1)) =
      separableCost c n + marginalIncrement c i (n i) := by
  have h1 :
      separableCost c (Function.update n i (n i + 1)) - separableCost c n =
        marginalIncrement c i (n i) := by
    simp only [separableCost_apply, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [marginalIncrement_apply]
    · intro j _ hj
      simp [hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [← h1, add_sub_cancel]

/-- Finite step subgraph `{(i, r) : ι × ℕ | r < n i}` representing an integer allocation `n` as a
prefix set of coordinate increments. -/
def allocationSubgraph [Fintype ι] (n : ι → ℕ) : Finset (ι × ℕ) :=
  (Finset.univ.sigma (fun i ↦ Finset.range (n i))).map
    ⟨fun x ↦ (x.1, x.2), fun x y h ↦ by
      cases x; cases y; cases h; rfl⟩

theorem allocationSubgraph_def [Fintype ι] (n : ι → ℕ) :
    allocationSubgraph n =
      (Finset.univ.sigma (fun i ↦ Finset.range (n i))).map
        ⟨fun x ↦ (x.1, x.2), fun x y h ↦ by
          cases x; cases y; cases h; rfl⟩ := by
  rfl

@[simp, grind =]
theorem mem_allocationSubgraph [Fintype ι] {n : ι → ℕ} {p : ι × ℕ} :
    p ∈ allocationSubgraph n ↔ p.2 < n p.1 := by
  rcases p with ⟨i, r⟩
  simp only [allocationSubgraph_def, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ,
    Finset.mem_range, true_and]
  constructor
  · rintro ⟨⟨a, b⟩, hb, hab⟩
    cases hab
    exact hb
  · intro hr
    exact ⟨⟨i, r⟩, hr, rfl⟩

@[simp]
theorem allocationSubgraph_zero [Fintype ι] :
    allocationSubgraph (0 : ι → ℕ) = ∅ := by
  ext ⟨i, r⟩
  simp

@[simp]
theorem card_allocationSubgraph [Fintype ι] (n : ι → ℕ) :
    (allocationSubgraph n).card = ∑ i, n i := by
  simp [allocationSubgraph_def]

theorem allocationSubgraph_mono [Fintype ι] {m n : ι → ℕ} (hmn : m ≤ n) :
    allocationSubgraph m ⊆ allocationSubgraph n := by
  intro ⟨i, r⟩ hp
  rw [mem_allocationSubgraph] at hp ⊢
  exact lt_of_lt_of_le hp (hmn i)

theorem allocationSubgraph_update_succ [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (i : ι) :
    allocationSubgraph (Function.update n i (n i + 1)) =
      insert (i, n i) (allocationSubgraph n) := by
  ext ⟨j, r⟩
  by_cases hj : j = i
  · subst hj
    simp only [mem_allocationSubgraph, Function.update_self, Finset.mem_insert, Prod.mk.injEq,
      true_and]
    omega
  · simp [hj]

/-- Separable cost expressed directly as the zero-allocation cost plus the sum of marginal
increments over `allocationSubgraph n`. -/
theorem separableCost_eq_base_add_sum_allocationSubgraph [Fintype ι] [AddCommGroup K]
    (c : ι → ℕ → K) (n : ι → ℕ) :
    separableCost c n =
      separableCost c 0 + ∑ p ∈ allocationSubgraph n, marginalIncrement c p.1 p.2 := by
  rw [separableCost_eq_base_add_sum_marginalIncrement, allocationSubgraph_def, Finset.sum_map,
    Finset.sum_sigma]
  rfl

end Objective

/-! ### 2. Symmetric-difference exchange and downward closure of smallest increments -/

section Exchange

variable {ι K : Type*}

private lemma sum_le_sum_of_card_eq_forall_sdiff_le {α : Type*} [DecidableEq α]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {A B : Finset α} (hcard : A.card = B.card) (w : α → K)
    (hle : ∀ a ∈ A \ B, ∀ b ∈ B \ A, w a ≤ w b) :
    ∑ a ∈ A, w a ≤ ∑ b ∈ B, w b := by
  have hcard_sdiff : (A \ B).card = (B \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2
    omega
  let e : ↥(A \ B) ≃ ↥(B \ A) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, hcard_sdiff])
  have hsdiff : ∑ a ∈ A \ B, w a ≤ ∑ b ∈ B \ A, w b := by
    rw [← Finset.sum_coe_sort (A \ B), ← Finset.sum_coe_sort (B \ A)]
    rw [← Equiv.sum_comp e (fun x : ↥(B \ A) ↦ w x.val)]
    exact Finset.sum_le_sum fun x _ ↦ hle x.val x.property (e x).val (e x).property
  have hA : ∑ a ∈ A, w a = ∑ a ∈ A \ B, w a + ∑ a ∈ A ∩ B, w a := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : ∑ b ∈ B, w b = ∑ b ∈ B \ A, w b + ∑ b ∈ A ∩ B, w b := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  rw [hA, hB]
  exact add_le_add_left hsdiff _

/-- Symmetric-difference exchange bound for separable allocations of equal total cardinality: if
every increment in `allocationSubgraph m \ allocationSubgraph n` is at most every increment in
`allocationSubgraph n \ allocationSubgraph m`, then `separableCost c m ≤ separableCost c n`. -/
theorem separableCost_le_of_forall_mem_sdiff_le [Fintype ι] [DecidableEq ι]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (c : ι → ℕ → K) {m n : ι → ℕ}
    (hsum : ∑ i, m i = ∑ i, n i)
    (hle : ∀ p ∈ allocationSubgraph m \ allocationSubgraph n,
      ∀ q ∈ allocationSubgraph n \ allocationSubgraph m,
        marginalIncrement c p.1 p.2 ≤ marginalIncrement c q.1 q.2) :
    separableCost c m ≤ separableCost c n := by
  rw [separableCost_eq_base_add_sum_allocationSubgraph c m,
    separableCost_eq_base_add_sum_allocationSubgraph c n]
  refine add_le_add_right ?_ _
  refine sum_le_sum_of_card_eq_forall_sdiff_le ?_
      (fun p : ι × ℕ ↦ marginalIncrement c p.1 p.2) hle
  simp [hsum]

/-- When every coordinate marginal increment chain `r ↦ marginalIncrement c i r` is strictly
increasing, any finite set `S : Finset (ι × ℕ)` of globally smallest increments (in the sense that
every element of `S` has increment at most every non-element `(i, s) ∉ S`) is automatically downward
closed in each coordinate. -/
theorem downwardClosed_of_strictMono_marginalIncrement [Sub K] [Preorder K]
    {c : ι → ℕ → K} (hstrict : ∀ i, StrictMono (marginalIncrement c i))
    {S : Finset (ι × ℕ)}
    (hmin : ∀ p ∈ S, ∀ q, q ∉ S → marginalIncrement c p.1 p.2 ≤ marginalIncrement c q.1 q.2)
    {i : ι} {r s : ℕ} (hs : s < r) (hr : (i, r) ∈ S) :
    (i, s) ∈ S := by
  by_contra hns
  have hle := hmin (i, r) hr (i, s) hns
  exact not_lt_of_ge hle (hstrict i hs)

/-- Any finite downward-closed set `S : Finset (ι × ℕ)` is the allocation subgraph of its
coordinatewise fiber cardinalities `n i = (S.filter (fun p ↦ p.1 = i)).card`. -/
theorem eq_allocationSubgraph_of_downwardClosed [Fintype ι] [DecidableEq ι]
    {S : Finset (ι × ℕ)} (hdown : ∀ i r s, s < r → (i, r) ∈ S → (i, s) ∈ S) :
    S = allocationSubgraph (fun i ↦ (S.filter (fun p ↦ p.1 = i)).card) := by
  have hfiber : ∀ i,
      S.filter (fun p ↦ p.1 = i) =
        (Finset.range ((S.filter (fun p ↦ p.1 = i)).card)).map
          ⟨fun r ↦ (i, r), fun a b h ↦ by cases h; rfl⟩ := by
    intro i
    set F := (S.filter (fun p ↦ p.1 = i)).image Prod.snd
    have hF_down : ∀ r s, s < r → r ∈ F → s ∈ F := by
      intro r s hsr hr
      rcases Finset.mem_image.mp hr with ⟨⟨j, r'⟩, hjr, rfl⟩
      rw [Finset.mem_filter] at hjr
      rcases hjr with ⟨hjrS, rfl⟩
      exact Finset.mem_image.mpr ⟨(j, s), Finset.mem_filter.mpr ⟨hdown j r' s hsr hjrS, rfl⟩, rfl⟩
    have hF_eq : F = Finset.range F.card := by
      apply Finset.eq_of_subset_of_card_le
      · intro r hr
        rw [Finset.mem_range]
        have hsub : Finset.range (r + 1) ⊆ F := by
          intro s hs
          rw [Finset.mem_range] at hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
          · exact hF_down r s hlt hr
          · exact hr
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_range] at hcard
        exact hcard
      · simp
    have hcard_F : F.card = (S.filter (fun p ↦ p.1 = i)).card := by
      refine Finset.card_image_of_injOn ?_
      intro ⟨j₁, r₁⟩ h₁ ⟨j₂, r₂⟩ h₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      dsimp at heq
      subst heq
      have hj₁ : j₁ = i := h₁.2
      have hj₂ : j₂ = i := h₂.2
      rw [hj₁, hj₂]
    ext ⟨j, r⟩
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨hS, rfl⟩
      refine ⟨r, ?_, rfl⟩
      rw [← hcard_F, ← Finset.mem_range, ← hF_eq]
      exact Finset.mem_image.mpr ⟨(j, r), Finset.mem_filter.mpr ⟨hS, rfl⟩, rfl⟩
    · rintro ⟨r', hr', hpair⟩
      cases hpair
      rw [← hcard_F, ← Finset.mem_range, ← hF_eq] at hr'
      rcases Finset.mem_image.mp hr' with ⟨⟨j', s⟩, hjs, rfl⟩
      rw [Finset.mem_filter] at hjs
      rcases hjs with ⟨hjS, rfl⟩
      exact ⟨hjS, rfl⟩
  ext ⟨i, r⟩
  have hmem : ((i, r) ∈ S) ↔ (i, r) ∈ S.filter (fun p ↦ p.1 = i) := by simp
  rw [hmem, hfiber i, mem_allocationSubgraph]
  simp only [Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨a, ha, hpair⟩
    cases hpair
    exact ha
  · intro hr
    exact ⟨r, hr, rfl⟩

end Exchange

/-! ### 3. Greedy prefix chains and Fox–Ibaraki–Katoh nested optimality -/

section GreedyChain

variable {ι K : Type*}

/-- `IsGreedyStep c n i` states that coordinate `i` minimizes the next forward marginal increment
`marginalIncrement c j (n j)` among all coordinates `j : ι`. -/
def IsGreedyStep [Sub K] [LE K] (c : ι → ℕ → K) (n : ι → ℕ) (i : ι) : Prop :=
  ∀ j : ι, marginalIncrement c i (n i) ≤ marginalIncrement c j (n j)

theorem isGreedyStep_def [Sub K] [LE K] (c : ι → ℕ → K) (n : ι → ℕ) (i : ι) :
    IsGreedyStep c n i = ∀ j : ι, marginalIncrement c i (n i) ≤ marginalIncrement c j (n j) := by
  rfl

@[simp, grind =]
theorem isGreedyStep_iff [Sub K] [LE K] (c : ι → ℕ → K) (n : ι → ℕ) (i : ι) :
    IsGreedyStep c n i ↔ ∀ j : ι, marginalIncrement c i (n i) ≤ marginalIncrement c j (n j) := by
  rfl

/-- `IsGreedyPrefixChain c g` states that `g : ℕ → ι → ℕ` starts at `0` and advances at each step
`q` by incrementing a single coordinate attaining the minimum marginal increment at `g q`. -/
def IsGreedyPrefixChain [DecidableEq ι] [Sub K] [LE K] (c : ι → ℕ → K) (g : ℕ → ι → ℕ) : Prop :=
  g 0 = 0 ∧ ∀ q : ℕ, ∃ i : ι, IsGreedyStep c (g q) i ∧
    g (q + 1) = Function.update (g q) i (g q i + 1)

theorem isGreedyPrefixChain_def [DecidableEq ι] [Sub K] [LE K]
    (c : ι → ℕ → K) (g : ℕ → ι → ℕ) :
    IsGreedyPrefixChain c g =
      (g 0 = 0 ∧ ∀ q : ℕ, ∃ i : ι, IsGreedyStep c (g q) i ∧
        g (q + 1) = Function.update (g q) i (g q i + 1)) := by
  rfl

@[simp, grind =]
theorem isGreedyPrefixChain_iff [DecidableEq ι] [Sub K] [LE K]
    (c : ι → ℕ → K) (g : ℕ → ι → ℕ) :
    IsGreedyPrefixChain c g ↔
      g 0 = 0 ∧ ∀ q : ℕ, ∃ i : ι, IsGreedyStep c (g q) i ∧
        g (q + 1) = Function.update (g q) i (g q i + 1) := by
  rfl

/-- Every greedy prefix chain is pointwise nondecreasing (`q₁ ≤ q₂ → g q₁ ≤ g q₂`), so the
fixed-load allocations are nested coordinatewise. -/
theorem IsGreedyPrefixChain.monotone [DecidableEq ι] [Sub K] [LE K]
    {c : ι → ℕ → K} {g : ℕ → ι → ℕ} (hg : IsGreedyPrefixChain c g) :
    Monotone g := by
  refine monotone_nat_of_le_succ fun q j ↦ ?_
  rcases hg.2 q with ⟨i, _, hstep⟩
  rw [hstep]
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- At step `q`, any greedy prefix chain has total allocated mass `∑ i, g q i = q`. -/
theorem IsGreedyPrefixChain.sum_eq [Fintype ι] [DecidableEq ι] [Sub K] [LE K]
    {c : ι → ℕ → K} {g : ℕ → ι → ℕ} (hg : IsGreedyPrefixChain c g) (q : ℕ) :
    ∑ i, g q i = q := by
  induction q with
  | zero => simp [hg.1]
  | succ q ih =>
    rcases hg.2 q with ⟨i, _, hstep⟩
    have hdiff : ∑ j, g (q + 1) j = ∑ j, g q j + 1 := by
      rw [hstep, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ g q j) (Finset.mem_univ i)]
      simp only [Function.update_self]
      have herase :
          ∑ j ∈ Finset.univ.erase i, Function.update (g q) i (g q i + 1) j =
            ∑ j ∈ Finset.univ.erase i, g q j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [herase]
      omega
    omega

/-- In a greedy prefix chain under nondecreasing coordinatewise marginal increments, every step
included in `g q` has marginal increment at most every step `(j, s)` with `g q j ≤ s`. -/
theorem IsGreedyPrefixChain.marginalIncrement_le_of_lt_of_le
    [DecidableEq ι] [AddCommGroup K] [LinearOrder K]
    {c : ι → ℕ → K} (hmono : ∀ i, Monotone (marginalIncrement c i))
    {g : ℕ → ι → ℕ} (hg : IsGreedyPrefixChain c g)
    {q : ℕ} {i j : ι} {r s : ℕ} (hr : r < g q i) (hs : g q j ≤ s) :
    marginalIncrement c i r ≤ marginalIncrement c j s := by
  induction q generalizing i r with
  | zero =>
    rw [hg.1] at hr
    exact absurd hr (Nat.not_lt_zero r)
  | succ q ih =>
    rcases hg.2 q with ⟨i₀, hgreedy, hstep⟩
    have hle_next : g q j ≤ g (q + 1) j := hg.monotone (Nat.le_succ q) j
    have hs' : g q j ≤ s := le_trans hle_next hs
    rw [hstep] at hr
    by_cases hi : i = i₀
    · subst hi
      rw [Function.update_self] at hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · exact ih hlt hs'
      · exact le_trans (hgreedy j) (hmono j hs')
    · rw [Function.update_of_ne hi] at hr
      exact ih hr hs'

/-- **Fox–Ibaraki–Katoh Nested Separable Convex Optimality**: if `r ↦ marginalIncrement c i r` is
monotone for every coordinate `i : ι` and `g` is any greedy prefix chain for `c`, then for every
budget `q : ℕ` and every allocation `n : ι → ℕ` with `∑ i, n i = q`,
`separableCost c (g q) ≤ separableCost c n`. -/
theorem separableCost_le_of_isGreedyPrefixChain [Fintype ι] [DecidableEq ι]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {c : ι → ℕ → K} (hmono : ∀ i, Monotone (marginalIncrement c i))
    {g : ℕ → ι → ℕ} (hg : IsGreedyPrefixChain c g)
    {q : ℕ} {n : ι → ℕ} (hn : ∑ i, n i = q) :
    separableCost c (g q) ≤ separableCost c n := by
  refine separableCost_le_of_forall_mem_sdiff_le c ((hg.sum_eq q).trans hn.symm) ?_
  intro ⟨i, r⟩ hir ⟨j, s⟩ hjs
  rw [Finset.mem_sdiff, mem_allocationSubgraph, mem_allocationSubgraph, not_lt] at hir hjs
  exact hg.marginalIncrement_le_of_lt_of_le hmono hir.1 hjs.2

/-- Canonical choice of a greedy coordinate at allocation `n` on a finite nonempty index type. -/
noncomputable def greedyStepChoice [Fintype ι] [Nonempty ι] [Sub K] [LinearOrder K]
    (c : ι → ℕ → K) (n : ι → ℕ) : ι :=
  (Finset.univ.exists_min_image (fun i ↦ marginalIncrement c i (n i)) Finset.univ_nonempty).choose

theorem isGreedyStep_greedyStepChoice [Fintype ι] [Nonempty ι] [Sub K] [LinearOrder K]
    (c : ι → ℕ → K) (n : ι → ℕ) :
    IsGreedyStep c n (greedyStepChoice c n) := by
  intro j
  exact (Finset.univ.exists_min_image (fun i ↦ marginalIncrement c i (n i))
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)

/-- Canonical greedy prefix chain on a finite nonempty index type `ι` constructed recursively via
`greedyStepChoice`. -/
noncomputable def greedyPrefixChain [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Sub K] [LinearOrder K] (c : ι → ℕ → K) : ℕ → ι → ℕ
  | 0 => 0
  | q + 1 =>
    let n := greedyPrefixChain c q
    let i := greedyStepChoice c n
    Function.update n i (n i + 1)

@[simp]
theorem greedyPrefixChain_zero [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Sub K] [LinearOrder K] (c : ι → ℕ → K) :
    greedyPrefixChain c 0 = 0 := by
  rfl

theorem greedyPrefixChain_succ [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Sub K] [LinearOrder K] (c : ι → ℕ → K) (q : ℕ) :
    greedyPrefixChain c (q + 1) =
      Function.update (greedyPrefixChain c q)
        (greedyStepChoice c (greedyPrefixChain c q))
        (greedyPrefixChain c q (greedyStepChoice c (greedyPrefixChain c q)) + 1) := by
  rfl

/-- `greedyPrefixChain c` satisfies `IsGreedyPrefixChain c`. -/
theorem isGreedyPrefixChain_greedyPrefixChain [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Sub K] [LinearOrder K] (c : ι → ℕ → K) :
    IsGreedyPrefixChain c (greedyPrefixChain c) :=
  ⟨greedyPrefixChain_zero c, fun q ↦ ⟨greedyStepChoice c (greedyPrefixChain c q),
    isGreedyStep_greedyStepChoice c (greedyPrefixChain c q), greedyPrefixChain_succ c q⟩⟩

@[simp]
theorem sum_greedyPrefixChain [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Sub K] [LinearOrder K] (c : ι → ℕ → K) (q : ℕ) :
    ∑ i, greedyPrefixChain c q i = q :=
  (isGreedyPrefixChain_greedyPrefixChain c).sum_eq q

/-- Fixed-cardinality optimality of the canonical `greedyPrefixChain` under nondecreasing
coordinatewise marginal increments. -/
theorem separableCost_greedyPrefixChain_le [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {c : ι → ℕ → K} (hmono : ∀ i, Monotone (marginalIncrement c i))
    {q : ℕ} {n : ι → ℕ} (hn : ∑ i, n i = q) :
    separableCost c (greedyPrefixChain c q) ≤ separableCost c n :=
  separableCost_le_of_isGreedyPrefixChain hmono (isGreedyPrefixChain_greedyPrefixChain c) hn

/-- **Joint Cardinality-Penalized Prefix Reduction**: for any cardinality penalty `φ : ℕ → K` and
any greedy prefix chain `g`, at `q = ∑ i, n i` the prefix `g q` achieves penalized objective at most
that of `n`. -/
theorem separableCost_add_penalty_le_of_isGreedyPrefixChain [Fintype ι] [DecidableEq ι]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {c : ι → ℕ → K} (hmono : ∀ i, Monotone (marginalIncrement c i))
    {g : ℕ → ι → ℕ} (hg : IsGreedyPrefixChain c g)
    (φ : ℕ → K) (n : ι → ℕ) :
    separableCost c (g (∑ i, n i)) + φ (∑ i, g (∑ i, n i) i) ≤
      separableCost c n + φ (∑ i, n i) := by
  rw [hg.sum_eq (∑ i, n i)]
  exact add_le_add_left (separableCost_le_of_isGreedyPrefixChain hmono hg rfl) _

/-- Minimizing `separableCost c n + φ (∑ i, n i)` over all `n : ι → ℕ` satisfying `∑ i, n i ≤ Kmax`
and a cardinality support predicate `P (∑ i, n i)` reduces to selecting a prefix index `q ≤ Kmax`
with `P q` minimizing `separableCost c (g q) + φ q`. -/
theorem exists_mem_Iic_isGreedyPrefixChain_global_min [Fintype ι] [DecidableEq ι]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {c : ι → ℕ → K} (hmono : ∀ i, Monotone (marginalIncrement c i))
    {g : ℕ → ι → ℕ} (hg : IsGreedyPrefixChain c g)
    (φ : ℕ → K) (Kmax : ℕ) {P : ℕ → Prop}
    (hsupp : ∃ q ≤ Kmax, P q) :
    ∃ qhat ≤ Kmax, P qhat ∧ ∑ i, g qhat i = qhat ∧
      ∀ n : ι → ℕ, ∑ i, n i ≤ Kmax → P (∑ i, n i) →
        separableCost c (g qhat) + φ (∑ i, g qhat i) ≤
          separableCost c n + φ (∑ i, n i) := by
  classical
  let S := (Finset.Iic Kmax).filter P
  have hS : S.Nonempty := by
    rcases hsupp with ⟨q, hqK, hPq⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hqK, hPq⟩⟩
  obtain ⟨qhat, hqhat_mem, hqhat_min⟩ :=
    S.exists_min_image (fun q ↦ separableCost c (g q) + φ q) hS
  rcases Finset.mem_filter.mp hqhat_mem with ⟨hqhat_le, hPqhat⟩
  refine ⟨qhat, Finset.mem_Iic.mp hqhat_le, hPqhat, hg.sum_eq qhat, ?_⟩
  intro n hn_le hPn
  rw [hg.sum_eq qhat]
  have hn_mem : ∑ i, n i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hn_le, hPn⟩
  have h1 := hqhat_min (∑ i, n i) hn_mem
  have h2 := separableCost_le_of_isGreedyPrefixChain hmono hg (rfl : ∑ i, n i = ∑ i, n i)
  exact le_trans h1 (add_le_add_left h2 _)

/-- Unconstrained-support specialization of `exists_mem_Iic_isGreedyPrefixChain_global_min`:
minimizing `separableCost c (g q) + φ q` over `q ∈ Finset.Iic Kmax` yields a global minimizer over
all `{n : ι → ℕ | ∑ i, n i ≤ Kmax}`. -/
theorem separableCost_add_penalty_greedyPrefixChain_le [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {c : ι → ℕ → K} (hmono : ∀ i, Monotone (marginalIncrement c i))
    (φ : ℕ → K) {qhat Kmax : ℕ}
    (hmin : ∀ q ≤ Kmax,
      separableCost c (greedyPrefixChain c qhat) + φ qhat ≤
        separableCost c (greedyPrefixChain c q) + φ q)
    {n : ι → ℕ} (hn : ∑ i, n i ≤ Kmax) :
    separableCost c (greedyPrefixChain c qhat) + φ (∑ i, greedyPrefixChain c qhat i) ≤
      separableCost c n + φ (∑ i, n i) := by
  rw [sum_greedyPrefixChain]
  exact le_trans (hmin (∑ i, n i) hn)
    (add_le_add_left (separableCost_greedyPrefixChain_le hmono rfl) _)

end GreedyChain

/-! ### 4. Concrete three-coordinate witness and non-convex sharpness counterexample -/

section Witnesses

/-- Strictly convex quadratic coordinate costs on `Fin 3` over `ℤ`:
`c 0 r = r^2 - 5r`, `c 1 r = r^2 - 2r`, `c 2 r = r^2 + r`, with strictly increasing increments
`2r - 4`, `2r - 1`, `2r + 2`. -/
def finThreeQuadraticCost (i : Fin 3) (r : ℕ) : ℤ :=
  match i with
  | 0 => (r : ℤ) ^ 2 - 5 * (r : ℤ)
  | 1 => (r : ℤ) ^ 2 - 2 * (r : ℤ)
  | 2 => (r : ℤ) ^ 2 + (r : ℤ)

theorem finThreeQuadraticCost_def :
    finThreeQuadraticCost = fun i r ↦
      match i with
      | 0 => (r : ℤ) ^ 2 - 5 * (r : ℤ)
      | 1 => (r : ℤ) ^ 2 - 2 * (r : ℤ)
      | 2 => (r : ℤ) ^ 2 + (r : ℤ) := by
  rfl

theorem strictMono_marginalIncrement_finThreeQuadraticCost (i : Fin 3) :
    StrictMono (marginalIncrement finThreeQuadraticCost i) := by
  intro r s hrs
  have hrsZ : (r : ℤ) < (s : ℤ) := Int.ofNat_lt.mpr hrs
  fin_cases i <;>
  · simp only [marginalIncrement_apply, finThreeQuadraticCost, Nat.cast_add, Nat.cast_one]
    linarith

/-- Non-vacuity witness: `finThreeQuadraticCost` has strictly increasing marginal increments, its
canonical `greedyPrefixChain` evaluates at `q = 3` to optimal separable cost `-7`, and minimizes
`separableCost finThreeQuadraticCost` over every `n : Fin 3 → ℕ` with `∑ i, n i = 3`. -/
theorem finThreeQuadraticChain_optimal :
    (∀ i, StrictMono (marginalIncrement finThreeQuadraticCost i)) ∧
      separableCost finThreeQuadraticCost (greedyPrefixChain finThreeQuadraticCost 3) = -7 ∧
      ∀ n : Fin 3 → ℕ, ∑ i, n i = 3 →
        -7 ≤ separableCost finThreeQuadraticCost n := by
  have hstrict := strictMono_marginalIncrement_finThreeQuadraticCost
  have hmono : ∀ i, Monotone (marginalIncrement finThreeQuadraticCost i) :=
    fun i ↦ (hstrict i).monotone
  have hsum3 : ∑ i : Fin 3, (![2, 1, 0] : Fin 3 → ℕ) i = 3 := by decide
  have hcost_le :
      separableCost finThreeQuadraticCost (greedyPrefixChain finThreeQuadraticCost 3) ≤
        separableCost finThreeQuadraticCost ![2, 1, 0] :=
    separableCost_greedyPrefixChain_le hmono hsum3
  have heval_target : separableCost finThreeQuadraticCost ![2, 1, 0] = -7 := by
    simp [separableCost_apply, Fin.sum_univ_three, finThreeQuadraticCost]
  have hlower : ∀ n : Fin 3 → ℕ, ∑ i, n i = 3 →
      -7 ≤ separableCost finThreeQuadraticCost n := by
    intro n hn
    rw [Fin.sum_univ_three] at hn
    rw [separableCost_apply, Fin.sum_univ_three]
    dsimp [finThreeQuadraticCost]
    have hn0 : n 0 ≤ 3 := by omega
    have hn1 : n 1 ≤ 3 := by omega
    have hn2 : n 2 ≤ 3 := by omega
    interval_cases n 0 <;> interval_cases n 1 <;> interval_cases n 2 <;> omega
  have hcost_ge :
      -7 ≤ separableCost finThreeQuadraticCost (greedyPrefixChain finThreeQuadraticCost 3) :=
    hlower _ (sum_greedyPrefixChain finThreeQuadraticCost 3)
  exact ⟨hstrict, le_antisymm (hcost_le.trans_eq heval_target) hcost_ge, hlower⟩

/-- Non-convex two-coordinate cost where coordinate `0` has constant increment `2` (`0, 2, 4, ...`)
while coordinate `1` has decreasing increments `3, 0` (`0, 3, 3, ...`), violating increment
monotonicity. -/
def nonConvexTwoBinCost (i : Fin 2) (r : ℕ) : ℤ :=
  match i with
  | 0 => 2 * (r : ℤ)
  | 1 => if r = 0 then 0 else 3

theorem nonConvexTwoBinCost_def :
    nonConvexTwoBinCost = fun i r ↦
      match i with
      | 0 => 2 * (r : ℤ)
      | 1 => if r = 0 then 0 else 3 := by
  rfl

/-- Sharpness counterexample: when coordinate marginal increments fail to be monotone, there exists
a greedy prefix chain whose size-`2` prefix (`![2, 0]`, cost `4`) is strictly suboptimal relative to
`![0, 2]` (cost `3`). -/
theorem nonMonotoneIncrement_greedy_suboptimal :
    ¬ (∀ i, Monotone (marginalIncrement nonConvexTwoBinCost i)) ∧
      ∃ g : ℕ → Fin 2 → ℕ, IsGreedyPrefixChain nonConvexTwoBinCost g ∧
        separableCost nonConvexTwoBinCost ![0, 2] <
          separableCost nonConvexTwoBinCost (g 2) ∧
        ∑ i : Fin 2, (![0, 2] : Fin 2 → ℕ) i = 2 := by
  refine ⟨?_, fun q ↦ ![q, 0], ?_, ?_, by decide⟩
  · intro hmono
    have h := hmono 1 (by decide : 0 ≤ 1)
    simp [marginalIncrement_apply, nonConvexTwoBinCost] at h
  · refine ⟨by ext i; fin_cases i <;> rfl, fun q ↦ ⟨0, ?_, ?_⟩⟩
    · intro j
      fin_cases j
      · simp
      · simp [marginalIncrement_apply, nonConvexTwoBinCost]
        omega
    · ext j
      fin_cases j <;> simp
  · simp [separableCost_apply, Fin.sum_univ_two, nonConvexTwoBinCost]

end Witnesses

end Optimization
