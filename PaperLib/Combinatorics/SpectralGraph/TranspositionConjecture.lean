/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.CayleySpectrum

import Mathlib.Tactic.Linarith
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

/-!
# Transposition Graph Quadratic Spectrum Conjectures

This module defines the quadratic-length spectral segment endpoints and canonical open spectral
conjectures for the transposition graph $T_n = \mathrm{Cay}(\mathfrak{S}_n, \{(i\; j) : i \ne j\})$
(`SimpleGraph.transpositionGraph n`) on top of
`PaperLib.Combinatorics.SpectralGraph.CayleySpectrum`:

1. **Quadratic spectral segment endpoints**:
   - `SimpleGraph.transpositionLowerQuadraticEndpoint`:
     $y_1(n) = \binom{\lfloor (n + 2) / 3 \rfloor + 1}{2} - 2(\lfloor 2n / 3 \rfloor - 1)$.
   - `SimpleGraph.transpositionUpperQuadraticEndpoint`:
     $y_2(n) = \binom{\lfloor (2n + 1) / 3 \rfloor}{2}$.
   - For all $n \ge 48$, these satisfy $n + 1 \le y_1(n) \le y_2(n)$, so the linear interval
     $[-n, n]$, the gap interval $[n + 1, y_1(n)]$, and the upper quadratic segment
     $[y_1(n), y_2(n)]$ are nonempty and properly ordered.
2. **Canonical open conjectures**:
   - `SimpleGraph.TranspositionGapConjectureAt` and `SimpleGraph.TranspositionGapConjecture`:
     asserting that for all sufficiently large $n$, every integer in $[n + 1, y_1(n)]$ belongs to
     the adjacency spectrum of $T_n$.
   - `SimpleGraph.TranspositionQuadraticSpectrumConjectureAt` and
     `SimpleGraph.TranspositionQuadraticSpectrumConjecture`: asserting that for all sufficiently
     large $n$, every integer in the symmetric quadratic-length interval $[-y_2(n), y_2(n)]$ belongs
     to the adjacency spectrum of $T_n$.
3. **Unconditional base cases, counterexamples, and segment-gluing reductions**:
   - Exact evaluations at $n \in \{0, 1, 2, 3, 36, 48\}$, showing that
     `TranspositionQuadraticSpectrumConjectureAt` holds at $n = 0, 1$ and fails at $n = 2, 3$
     (since $0 \notin \mathrm{Spec}(T_2)$ and $1 \notin \mathrm{Spec}(T_3)$), while
     `TranspositionGapConjectureAt 3` holds vacuously ($y_1(3) = -1 < 4$).
   - Conditional reduction (`SimpleGraph.transpositionQuadraticSpectrumConjectureAt_of_segments` and
     `SimpleGraph.transpositionQuadraticSpectrumConjecture_of_forall_ge`) gluing the linear segment
     $[-n, n]$, the gap conjecture $[n + 1, y_1(n)]$, and the upper quadratic segment
     $[y_1(n), y_2(n)]$ via bipartite spectral symmetry
     (`SimpleGraph.neg_mem_adjSpectrum_transpositionGraph_iff`).

## Main declarations

- **Quadratic endpoints & ordering**: `SimpleGraph.transpositionLowerQuadraticEndpoint`,
  `SimpleGraph.transpositionLowerQuadraticEndpoint_def`,
  `SimpleGraph.transpositionUpperQuadraticEndpoint`,
  `SimpleGraph.transpositionUpperQuadraticEndpoint_def`,
  `SimpleGraph.transpositionUpperQuadraticEndpoint_nonneg`,
  `SimpleGraph.add_one_le_transpositionLowerQuadraticEndpoint`,
  `SimpleGraph.transpositionLowerQuadraticEndpoint_le_upper`.
- **Canonical open conjectures**: `SimpleGraph.TranspositionGapConjectureAt`,
  `SimpleGraph.transpositionGapConjectureAt_def`, `SimpleGraph.transpositionGapConjectureAt_iff`,
  `SimpleGraph.TranspositionGapConjecture`, `SimpleGraph.transpositionGapConjecture_def`,
  `SimpleGraph.TranspositionGapConjecture.at`,
  `SimpleGraph.TranspositionQuadraticSpectrumConjectureAt`,
  `SimpleGraph.transpositionQuadraticSpectrumConjectureAt_def`,
  `SimpleGraph.transpositionQuadraticSpectrumConjectureAt_iff`,
  `SimpleGraph.TranspositionQuadraticSpectrumConjecture`,
  `SimpleGraph.transpositionQuadraticSpectrumConjecture_def`,
  `SimpleGraph.TranspositionQuadraticSpectrumConjecture.at`.
- **Unconditional witnesses, counterexamples, and segment reductions**:
  `SimpleGraph.transpositionQuadraticSpectrumConjectureAt_zero`,
  `SimpleGraph.transpositionQuadraticSpectrumConjectureAt_one`,
  `SimpleGraph.not_transpositionQuadraticSpectrumConjectureAt_two`,
  `SimpleGraph.not_transpositionQuadraticSpectrumConjectureAt_three`,
  `SimpleGraph.transpositionGapConjectureAt_three`,
  `SimpleGraph.transpositionQuadraticSpectrumConjectureAt_of_segments`,
  `SimpleGraph.transpositionQuadraticSpectrumConjecture_of_forall_ge`.

## References

* Artem Kravchuk, *Constructing segments of quadratic length in $Spec(T_n)$ through segments of
  linear length*, arXiv:2404.00410 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Private Arithmetic and Partition Helpers -/

section PrivateHelpers

private lemma two_mul_choose_two_succ (m : ℕ) :
    2 * Nat.choose (m + 1) 2 = (m + 1) * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih, Nat.mul_comm 2 (m + 1),
      ← Nat.mul_add, Nat.add_comm m 2, Nat.mul_comm]

private lemma two_mul_choose_two_int (k : ℕ) :
    (2 : ℤ) * (Nat.choose k 2 : ℕ) = (k : ℤ) * ((k : ℤ) - 1) := by
  cases k with
  | zero => rfl
  | succ m =>
    have h := congrArg (Nat.cast : ℕ → ℤ) (two_mul_choose_two_succ m)
    push_cast at h ⊢
    linarith

private lemma sort_replicate_one (k : ℕ) :
    (Multiset.replicate k (1 : ℕ)).sort (· ≥ ·) = List.replicate k 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.sort_cons _ _ _
      (fun b hb ↦ by simp [Multiset.mem_replicate.mp hb]), ih]
    rfl

private lemma partition_two_cases (lam : (2 : ℕ).Partition) :
    lam = Nat.Partition.indiscrete 2 ∨ lam = TauCeti.Nat.Partition.ones 2 := by
  have hsort : lam.parts.sort (· ≥ ·) = [2] ∨ lam.parts.sort (· ≥ ·) = [1, 1] := by
    have hs := Multiset.pairwise_sort lam.parts (· ≥ ·)
    have hp : ∀ x ∈ lam.parts.sort (· ≥ ·), 0 < x :=
      fun _ hx ↦ lam.parts_pos (by simpa using hx)
    have hsum : (lam.parts.sort (· ≥ ·)).sum = 2 := lam.sum_sort_parts
    generalize lam.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
    all_goals simp_all
    all_goals omega
  rcases hsort with h | h
  · left
    refine Nat.Partition.sort_parts_injective ?_
    dsimp only
    rw [h]
    simp
  · right
    refine Nat.Partition.sort_parts_injective ?_
    dsimp only
    rw [h, TauCeti.Nat.Partition.ones_parts, sort_replicate_one 2]
    rfl

private lemma partition_three_cases (lam : (3 : ℕ).Partition) :
    lam = Nat.Partition.indiscrete 3 ∨
      lam = TauCeti.Nat.Partition.singletonSecondRow 1 ∨
      lam = TauCeti.Nat.Partition.ones 3 := by
  have hsort :
      lam.parts.sort (· ≥ ·) = [3] ∨ lam.parts.sort (· ≥ ·) = [2, 1] ∨
        lam.parts.sort (· ≥ ·) = [1, 1, 1] := by
    have hs := Multiset.pairwise_sort lam.parts (· ≥ ·)
    have hp : ∀ x ∈ lam.parts.sort (· ≥ ·), 0 < x :=
      fun _ hx ↦ lam.parts_pos (by simpa using hx)
    have hsum : (lam.parts.sort (· ≥ ·)).sum = 3 := lam.sum_sort_parts
    generalize lam.parts.sort (· ≥ ·) = w at hs hp hsum ⊢
    rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
    all_goals simp_all
    all_goals omega
  rcases hsort with h | h | h
  · left
    refine Nat.Partition.sort_parts_injective ?_
    dsimp only
    rw [h]
    simp
  · right
    left
    exact Nat.Partition.sort_parts_injective
      (h.trans (TauCeti.Nat.Partition.sort_parts_singletonSecondRow 1).symm)
  · right
    right
    refine Nat.Partition.sort_parts_injective ?_
    dsimp only
    rw [h, TauCeti.Nat.Partition.ones_parts, sort_replicate_one 3]
    rfl

end PrivateHelpers

/-! ### 1. Quadratic Spectral Segment Endpoints and Ordering Bounds -/

section QuadraticEndpoints

/-- The lower quadratic spectral segment endpoint
$$y_1(n) = \binom{\lfloor (n + 2) / 3 \rfloor + 1}{2} - 2\bigl(\lfloor 2n / 3 \rfloor - 1\bigr)$$
for the transposition graph $T_n$. -/
def transpositionLowerQuadraticEndpoint (n : ℕ) : ℤ :=
  ((Nat.choose ((n + 2) / 3 + 1) 2 : ℕ) : ℤ) - 2 * (((2 * n) / 3 : ℤ) - 1)

/-- Definitional unfolding of `SimpleGraph.transpositionLowerQuadraticEndpoint`. -/
theorem transpositionLowerQuadraticEndpoint_def (n : ℕ) :
    transpositionLowerQuadraticEndpoint n =
      ((Nat.choose ((n + 2) / 3 + 1) 2 : ℕ) : ℤ) - 2 * (((2 * n) / 3 : ℤ) - 1) :=
  rfl

/-- The upper quadratic spectral segment endpoint
$$y_2(n) = \binom{\lfloor (2n + 1) / 3 \rfloor}{2}$$
for the transposition graph $T_n$. -/
def transpositionUpperQuadraticEndpoint (n : ℕ) : ℤ :=
  ((Nat.choose ((2 * n + 1) / 3) 2 : ℕ) : ℤ)

/-- Definitional unfolding of `SimpleGraph.transpositionUpperQuadraticEndpoint`. -/
theorem transpositionUpperQuadraticEndpoint_def (n : ℕ) :
    transpositionUpperQuadraticEndpoint n = ((Nat.choose ((2 * n + 1) / 3) 2 : ℕ) : ℤ) :=
  rfl

/-- `SimpleGraph.transpositionUpperQuadraticEndpoint n` is always nonnegative. -/
@[simp]
theorem transpositionUpperQuadraticEndpoint_nonneg (n : ℕ) :
    0 ≤ transpositionUpperQuadraticEndpoint n :=
  Int.natCast_nonneg _

/-- Evaluation of `SimpleGraph.transpositionUpperQuadraticEndpoint` at `n = 0`. -/
@[simp]
theorem transpositionUpperQuadraticEndpoint_zero :
    transpositionUpperQuadraticEndpoint 0 = 0 :=
  rfl

/-- Evaluation of `SimpleGraph.transpositionUpperQuadraticEndpoint` at `n = 1`. -/
@[simp]
theorem transpositionUpperQuadraticEndpoint_one :
    transpositionUpperQuadraticEndpoint 1 = 0 :=
  rfl

/-- Evaluation of `SimpleGraph.transpositionUpperQuadraticEndpoint` at `n = 2`. -/
@[simp]
theorem transpositionUpperQuadraticEndpoint_two :
    transpositionUpperQuadraticEndpoint 2 = 0 :=
  rfl

/-- Evaluation of `SimpleGraph.transpositionUpperQuadraticEndpoint` at `n = 3`. -/
@[simp]
theorem transpositionUpperQuadraticEndpoint_three :
    transpositionUpperQuadraticEndpoint 3 = 1 :=
  rfl

/-- Evaluation of `SimpleGraph.transpositionLowerQuadraticEndpoint` at `n = 3`. -/
@[simp]
theorem transpositionLowerQuadraticEndpoint_three :
    transpositionLowerQuadraticEndpoint 3 = -1 :=
  rfl

/-- Evaluation of `SimpleGraph.transpositionLowerQuadraticEndpoint` at `n = 48`. -/
theorem transpositionLowerQuadraticEndpoint_48 :
    transpositionLowerQuadraticEndpoint 48 = 74 :=
  rfl

/-- Evaluation of `SimpleGraph.transpositionUpperQuadraticEndpoint` at `n = 48`. -/
theorem transpositionUpperQuadraticEndpoint_48 :
    transpositionUpperQuadraticEndpoint 48 = 496 :=
  rfl

/-- At `n = 36`, `transpositionLowerQuadraticEndpoint 36 = 32 < 37`, showing that the linear
segment and the lower quadratic endpoint do not yet separate below `n = 37`. -/
theorem not_add_one_le_transpositionLowerQuadraticEndpoint_36 :
    ¬ ((36 : ℤ) + 1 ≤ transpositionLowerQuadraticEndpoint 36) := by
  rw [show transpositionLowerQuadraticEndpoint 36 = 32 from rfl]
  omega

/-- For all `n ≥ 48`, the linear spectral segment upper bound `n` lies strictly below
`transpositionLowerQuadraticEndpoint n`: `(n : ℤ) + 1 ≤ transpositionLowerQuadraticEndpoint n`. -/
theorem add_one_le_transpositionLowerQuadraticEndpoint {n : ℕ} (hn : 48 ≤ n) :
    (n : ℤ) + 1 ≤ transpositionLowerQuadraticEndpoint n := by
  rw [transpositionLowerQuadraticEndpoint_def]
  set q₁ : ℕ := (n + 2) / 3
  set r₁ : ℕ := (n + 2) % 3
  set q₂ : ℕ := (2 * n) / 3
  set r₂ : ℕ := (2 * n) % 3
  have hnz : (48 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hd1 : (3 : ℤ) * (q₁ : ℤ) + (r₁ : ℤ) = (n : ℤ) + 2 := by
    exact_mod_cast Nat.div_add_mod (n + 2) 3
  have hr1_lt : r₁ < 3 := Nat.mod_lt (n + 2) (by decide)
  have hr1_ge : (0 : ℤ) ≤ (r₁ : ℤ) := Int.natCast_nonneg r₁
  have hr1_le : (r₁ : ℤ) ≤ 2 := by omega
  have hd2 : (3 : ℤ) * (q₂ : ℤ) + (r₂ : ℤ) = 2 * (n : ℤ) := by
    exact_mod_cast Nat.div_add_mod (2 * n) 3
  have hr2_lt : r₂ < 3 := Nat.mod_lt (2 * n) (by decide)
  have hr2_ge : (0 : ℤ) ≤ (r₂ : ℤ) := Int.natCast_nonneg r₂
  have hr2_le : (r₂ : ℤ) ≤ 2 := by omega
  have hc := two_mul_choose_two_int (q₁ + 1)
  push_cast at hc
  rw [add_sub_cancel_right] at hc
  change (n : ℤ) + 1 ≤ ((Nat.choose (q₁ + 1) 2 : ℕ) : ℤ) - 2 * ((q₂ : ℤ) - 1)
  suffices h : (2 : ℤ) * ((n : ℤ) + 1) ≤
      (2 : ℤ) * ((Nat.choose (q₁ + 1) 2 : ℕ) : ℤ) - 4 * ((q₂ : ℤ) - 1) by
    omega
  rw [hc]
  nlinarith

/-- For all `n ≥ 48`, the lower quadratic endpoint is at most the upper quadratic endpoint:
`transpositionLowerQuadraticEndpoint n ≤ transpositionUpperQuadraticEndpoint n`. -/
theorem transpositionLowerQuadraticEndpoint_le_upper {n : ℕ} (hn : 48 ≤ n) :
    transpositionLowerQuadraticEndpoint n ≤ transpositionUpperQuadraticEndpoint n := by
  rw [transpositionLowerQuadraticEndpoint_def, transpositionUpperQuadraticEndpoint_def]
  set q₁ : ℕ := (n + 2) / 3
  set r₁ : ℕ := (n + 2) % 3
  set q₂ : ℕ := (2 * n) / 3
  set r₂ : ℕ := (2 * n) % 3
  set q₃ : ℕ := (2 * n + 1) / 3
  set r₃ : ℕ := (2 * n + 1) % 3
  have hnz : (48 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hd1 : (3 : ℤ) * (q₁ : ℤ) + (r₁ : ℤ) = (n : ℤ) + 2 := by
    exact_mod_cast Nat.div_add_mod (n + 2) 3
  have hr1_lt : r₁ < 3 := Nat.mod_lt (n + 2) (by decide)
  have hr1_ge : (0 : ℤ) ≤ (r₁ : ℤ) := Int.natCast_nonneg r₁
  have hr1_le : (r₁ : ℤ) ≤ 2 := by omega
  have hd2 : (3 : ℤ) * (q₂ : ℤ) + (r₂ : ℤ) = 2 * (n : ℤ) := by
    exact_mod_cast Nat.div_add_mod (2 * n) 3
  have hr2_lt : r₂ < 3 := Nat.mod_lt (2 * n) (by decide)
  have hr2_ge : (0 : ℤ) ≤ (r₂ : ℤ) := Int.natCast_nonneg r₂
  have hr2_le : (r₂ : ℤ) ≤ 2 := by omega
  have hd3 : (3 : ℤ) * (q₃ : ℤ) + (r₃ : ℤ) = 2 * (n : ℤ) + 1 := by
    exact_mod_cast Nat.div_add_mod (2 * n + 1) 3
  have hr3_lt : r₃ < 3 := Nat.mod_lt (2 * n + 1) (by decide)
  have hr3_ge : (0 : ℤ) ≤ (r₃ : ℤ) := Int.natCast_nonneg r₃
  have hr3_le : (r₃ : ℤ) ≤ 2 := by omega
  have hc1 := two_mul_choose_two_int (q₁ + 1)
  push_cast at hc1
  rw [add_sub_cancel_right] at hc1
  have hc3 := two_mul_choose_two_int q₃
  change ((Nat.choose (q₁ + 1) 2 : ℕ) : ℤ) - 2 * ((q₂ : ℤ) - 1) ≤
    ((Nat.choose q₃ 2 : ℕ) : ℤ)
  suffices h : (2 : ℤ) * ((Nat.choose (q₁ + 1) 2 : ℕ) : ℤ) - 4 * ((q₂ : ℤ) - 1) ≤
      (2 : ℤ) * ((Nat.choose q₃ 2 : ℕ) : ℤ) by
    omega
  rw [hc1, hc3]
  nlinarith

end QuadraticEndpoints

/-! ### 2. Canonical Open Spectral Conjectures for the Transposition Graph -/

section OpenConjectures

/-- Pointwise **transposition gap conjecture** at order `n`: every integer `m` in the gap interval
`[n + 1, transpositionLowerQuadraticEndpoint n]` belongs to the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
def TranspositionGapConjectureAt (n : ℕ) : Prop :=
  ∀ m : ℤ, (n : ℤ) + 1 ≤ m → m ≤ transpositionLowerQuadraticEndpoint n →
    (m : ℝ) ∈ (transpositionGraph n).adjSpectrum

/-- Definitional unfolding of `SimpleGraph.TranspositionGapConjectureAt`. -/
theorem transpositionGapConjectureAt_def (n : ℕ) :
    TranspositionGapConjectureAt n =
      (∀ m : ℤ, (n : ℤ) + 1 ≤ m → m ≤ transpositionLowerQuadraticEndpoint n →
        (m : ℝ) ∈ (transpositionGraph n).adjSpectrum) :=
  rfl

/-- Logical characterization of `SimpleGraph.TranspositionGapConjectureAt`. -/
@[simp, grind =]
theorem transpositionGapConjectureAt_iff (n : ℕ) :
    TranspositionGapConjectureAt n ↔
      (∀ m : ℤ, (n : ℤ) + 1 ≤ m → m ≤ transpositionLowerQuadraticEndpoint n →
        (m : ℝ) ∈ (transpositionGraph n).adjSpectrum) :=
  Iff.rfl

/-- **Transposition Gap Conjecture** (open): for all sufficiently large `n : ℕ`, every integer in
`[n + 1, transpositionLowerQuadraticEndpoint n]` lies in the adjacency spectrum of
`SimpleGraph.transpositionGraph n`. -/
def TranspositionGapConjecture : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, TranspositionGapConjectureAt n

/-- Definitional unfolding of `SimpleGraph.TranspositionGapConjecture`. -/
theorem transpositionGapConjecture_def :
    TranspositionGapConjecture = (∃ n₀ : ℕ, ∀ n ≥ n₀, TranspositionGapConjectureAt n) :=
  rfl

/-- Unpacks `SimpleGraph.TranspositionGapConjecture` into its asymptotic threshold `n₀` and
pointwise family `SimpleGraph.TranspositionGapConjectureAt n` for all `n ≥ n₀`. -/
theorem TranspositionGapConjecture.at (h : TranspositionGapConjecture) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, TranspositionGapConjectureAt n :=
  h

/-- Pointwise **transposition quadratic spectrum conjecture** at order `n`: every integer `m` in the
symmetric quadratic-length interval
`[-transpositionUpperQuadraticEndpoint n, transpositionUpperQuadraticEndpoint n]` belongs to the
adjacency spectrum of `SimpleGraph.transpositionGraph n`. -/
def TranspositionQuadraticSpectrumConjectureAt (n : ℕ) : Prop :=
  ∀ m : ℤ, -transpositionUpperQuadraticEndpoint n ≤ m →
    m ≤ transpositionUpperQuadraticEndpoint n →
    (m : ℝ) ∈ (transpositionGraph n).adjSpectrum

/-- Definitional unfolding of `SimpleGraph.TranspositionQuadraticSpectrumConjectureAt`. -/
theorem transpositionQuadraticSpectrumConjectureAt_def (n : ℕ) :
    TranspositionQuadraticSpectrumConjectureAt n =
      (∀ m : ℤ, -transpositionUpperQuadraticEndpoint n ≤ m →
        m ≤ transpositionUpperQuadraticEndpoint n →
        (m : ℝ) ∈ (transpositionGraph n).adjSpectrum) :=
  rfl

/-- Logical characterization of `SimpleGraph.TranspositionQuadraticSpectrumConjectureAt`. -/
@[simp, grind =]
theorem transpositionQuadraticSpectrumConjectureAt_iff (n : ℕ) :
    TranspositionQuadraticSpectrumConjectureAt n ↔
      (∀ m : ℤ, -transpositionUpperQuadraticEndpoint n ≤ m →
        m ≤ transpositionUpperQuadraticEndpoint n →
        (m : ℝ) ∈ (transpositionGraph n).adjSpectrum) :=
  Iff.rfl

/-- **Transposition Quadratic Spectrum Conjecture** (open): for all sufficiently large `n : ℕ`,
every integer in
`[-transpositionUpperQuadraticEndpoint n, transpositionUpperQuadraticEndpoint n]` lies in the
adjacency spectrum of `SimpleGraph.transpositionGraph n`. -/
def TranspositionQuadraticSpectrumConjecture : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, TranspositionQuadraticSpectrumConjectureAt n

/-- Definitional unfolding of `SimpleGraph.TranspositionQuadraticSpectrumConjecture`. -/
theorem transpositionQuadraticSpectrumConjecture_def :
    TranspositionQuadraticSpectrumConjecture =
      (∃ n₀ : ℕ, ∀ n ≥ n₀, TranspositionQuadraticSpectrumConjectureAt n) :=
  rfl

/-- Unpacks `SimpleGraph.TranspositionQuadraticSpectrumConjecture` into its asymptotic threshold
`n₀` and pointwise family `SimpleGraph.TranspositionQuadraticSpectrumConjectureAt n` for all
`n ≥ n₀`. -/
theorem TranspositionQuadraticSpectrumConjecture.at
    (h : TranspositionQuadraticSpectrumConjecture) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, TranspositionQuadraticSpectrumConjectureAt n :=
  h

end OpenConjectures

/-! ### 3. Unconditional Base Cases, Counterexamples, and Segment Gluing -/

section BaseCasesAndReductions

/-- At `n = 0`, `SimpleGraph.TranspositionQuadraticSpectrumConjectureAt 0` holds unconditionally:
`transpositionUpperQuadraticEndpoint 0 = 0`, and `0` is the total content of the unique partition
of `0`. -/
theorem transpositionQuadraticSpectrumConjectureAt_zero :
    TranspositionQuadraticSpectrumConjectureAt 0 := by
  rw [transpositionQuadraticSpectrumConjectureAt_iff, transpositionUpperQuadraticEndpoint_zero]
  intro m hm_lo hm_hi
  have hm0 : m = 0 := by omega
  subst hm0
  have hmem := totalContent_mem_adjSpectrum_transpositionGraph 0 (Nat.Partition.indiscrete 0)
  simpa using hmem

/-- At `n = 1`, `SimpleGraph.TranspositionQuadraticSpectrumConjectureAt 1` holds unconditionally:
`transpositionUpperQuadraticEndpoint 1 = 0`, and `0` is the total content of the unique partition
of `1`. -/
theorem transpositionQuadraticSpectrumConjectureAt_one :
    TranspositionQuadraticSpectrumConjectureAt 1 := by
  rw [transpositionQuadraticSpectrumConjectureAt_iff, transpositionUpperQuadraticEndpoint_one]
  intro m hm_lo hm_hi
  have hm0 : m = 0 := by omega
  subst hm0
  have hmem := totalContent_mem_adjSpectrum_transpositionGraph 1 (Nat.Partition.indiscrete 1)
  simpa using hmem

/-- At `n = 2`, `SimpleGraph.TranspositionQuadraticSpectrumConjectureAt 2` fails unconditionally:
`transpositionUpperQuadraticEndpoint 2 = 0`, whereas the two partitions `(2)` and `(1, 1)` of `2`
have total contents `1` and `-1`, so `0 ∉ Spec(T₂)`. -/
theorem not_transpositionQuadraticSpectrumConjectureAt_two :
    ¬ TranspositionQuadraticSpectrumConjectureAt 2 := by
  rw [transpositionQuadraticSpectrumConjectureAt_iff, transpositionUpperQuadraticEndpoint_two]
  intro h
  have hmem : ((0 : ℤ) : ℝ) ∈ (transpositionGraph 2).adjSpectrum := h 0 (by omega) (by omega)
  rw [Int.cast_zero, mem_adjSpectrum_transpositionGraph_iff] at hmem
  obtain ⟨lam, hlam⟩ := hmem
  have hzero : lam.totalContent = 0 := Int.cast_eq_zero.mp hlam
  rcases partition_two_cases lam with rfl | rfl
  · rw [Nat.Partition.totalContent_indiscrete] at hzero
    norm_num at hzero
  · rw [Nat.Partition.totalContent_ones] at hzero
    norm_num at hzero

/-- At `n = 3`, `SimpleGraph.TranspositionQuadraticSpectrumConjectureAt 3` fails unconditionally:
`transpositionUpperQuadraticEndpoint 3 = 1`, whereas the three partitions `(3)`, `(2, 1)`, and
`(1, 1, 1)` of `3` have total contents `3`, `0`, and `-3`, so `1 ∉ Spec(T₃)`. -/
theorem not_transpositionQuadraticSpectrumConjectureAt_three :
    ¬ TranspositionQuadraticSpectrumConjectureAt 3 := by
  rw [transpositionQuadraticSpectrumConjectureAt_iff, transpositionUpperQuadraticEndpoint_three]
  intro h
  have hmem : ((1 : ℤ) : ℝ) ∈ (transpositionGraph 3).adjSpectrum := h 1 (by omega) (by omega)
  rw [Int.cast_one, mem_adjSpectrum_transpositionGraph_iff] at hmem
  obtain ⟨lam, hlam⟩ := hmem
  have hone : lam.totalContent = 1 := by exact_mod_cast hlam
  rcases partition_three_cases lam with rfl | rfl | rfl
  · rw [Nat.Partition.totalContent_indiscrete_three] at hone
    omega
  · rw [Nat.Partition.totalContent_singletonSecondRow_one] at hone
    omega
  · rw [Nat.Partition.totalContent_ones_three] at hone
    omega

/-- At `n = 3`, `SimpleGraph.TranspositionGapConjectureAt 3` holds vacuously because
`transpositionLowerQuadraticEndpoint 3 = -1 < 4 = 3 + 1`. -/
theorem transpositionGapConjectureAt_three :
    TranspositionGapConjectureAt 3 := by
  rw [transpositionGapConjectureAt_iff, transpositionLowerQuadraticEndpoint_three]
  intro m hm_lo hm_hi
  omega

/-- **Pointwise segment-gluing reduction**: if for a given `n : ℕ` the adjacency spectrum of `T_n`
contains all integers in the linear segment `[-n, n]`, the gap segment
`[n + 1, transpositionLowerQuadraticEndpoint n]`, and the upper quadratic segment
`[transpositionLowerQuadraticEndpoint n, transpositionUpperQuadraticEndpoint n]`, then bipartite
spectral symmetry (`SimpleGraph.neg_mem_adjSpectrum_transpositionGraph_iff`) extends spectral
membership across the full symmetric quadratic interval
`[-transpositionUpperQuadraticEndpoint n, transpositionUpperQuadraticEndpoint n]`. -/
theorem transpositionQuadraticSpectrumConjectureAt_of_segments {n : ℕ}
    (hLin : ∀ m : ℤ, -(n : ℤ) ≤ m → m ≤ (n : ℤ) →
      (m : ℝ) ∈ (transpositionGraph n).adjSpectrum)
    (hGap : TranspositionGapConjectureAt n)
    (hQuad : ∀ m : ℤ, transpositionLowerQuadraticEndpoint n ≤ m →
      m ≤ transpositionUpperQuadraticEndpoint n →
      (m : ℝ) ∈ (transpositionGraph n).adjSpectrum) :
    TranspositionQuadraticSpectrumConjectureAt n := by
  rw [transpositionQuadraticSpectrumConjectureAt_iff]
  rw [transpositionGapConjectureAt_iff] at hGap
  have hPosTail : ∀ k : ℤ, (n : ℤ) + 1 ≤ k → k ≤ transpositionUpperQuadraticEndpoint n →
      (k : ℝ) ∈ (transpositionGraph n).adjSpectrum := by
    intro k hk_lo hk_hi
    rcases le_or_gt k (transpositionLowerQuadraticEndpoint n) with hk_gap | hk_quad
    · exact hGap k hk_lo hk_gap
    · exact hQuad k (le_of_lt hk_quad) hk_hi
  intro m hm_lo hm_hi
  rcases lt_or_ge m (-(n : ℤ)) with hm_neg | hm_ge_neg
  · have hk_mem : ((-m : ℤ) : ℝ) ∈ (transpositionGraph n).adjSpectrum :=
      hPosTail (-m) (by omega) (by omega)
    rw [Int.cast_neg, neg_mem_adjSpectrum_transpositionGraph_iff] at hk_mem
    exact hk_mem
  · rcases le_or_gt m (n : ℤ) with hm_le_n | hm_pos
    · exact hLin m hm_ge_neg hm_le_n
    · exact hPosTail m (by omega) hm_hi

/-- **Asymptotic segment-gluing reduction**: if for all `n ≥ N` the adjacency spectrum of `T_n`
contains the linear segment `[-n, n]` and the upper quadratic segment
`[transpositionLowerQuadraticEndpoint n, transpositionUpperQuadraticEndpoint n]`, and if
`SimpleGraph.TranspositionGapConjecture` holds, then
`SimpleGraph.TranspositionQuadraticSpectrumConjecture` holds (with threshold `max N n₀`, where
`n₀` is the threshold of `TranspositionGapConjecture`). -/
theorem transpositionQuadraticSpectrumConjecture_of_forall_ge {N : ℕ}
    (hLin : ∀ n ≥ N, ∀ m : ℤ, -(n : ℤ) ≤ m → m ≤ (n : ℤ) →
      (m : ℝ) ∈ (transpositionGraph n).adjSpectrum)
    (hGap : TranspositionGapConjecture)
    (hQuad : ∀ n ≥ N, ∀ m : ℤ, transpositionLowerQuadraticEndpoint n ≤ m →
      m ≤ transpositionUpperQuadraticEndpoint n →
      (m : ℝ) ∈ (transpositionGraph n).adjSpectrum) :
    TranspositionQuadraticSpectrumConjecture := by
  obtain ⟨n₀, hn₀⟩ := hGap.at
  exact ⟨max N n₀, fun n hn ↦ transpositionQuadraticSpectrumConjectureAt_of_segments
    (hLin n (le_trans (le_max_left N n₀) hn))
    (hn₀ n (le_trans (le_max_right N n₀) hn))
    (hQuad n (le_trans (le_max_left N n₀) hn))⟩

end BaseCasesAndReductions

end SimpleGraph
