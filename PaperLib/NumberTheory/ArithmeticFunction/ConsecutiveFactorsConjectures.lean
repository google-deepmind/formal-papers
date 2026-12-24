module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Erdős Conjectures on Prime Factors and Divisors of Consecutive Integers

Canonical `Prop` definitions for Paul Erdős's open problems #413 (1979), #826 (1974), and #679
(1979) on uniform bounds for `ω(n - k)`, `Ω(n - k)`, and `τ(n + k)` across consecutive shifts,
together with basic structural projections and concrete finite sanity checks.

## Main declarations

- `ArithmeticFunction.Erdos413Conjecture`, `ArithmeticFunction.erdos413Conjecture_def`:
  infinitely many `n` satisfy `ω(n - k) ≤ k` for all `1 ≤ k < n`.
- `ArithmeticFunction.Erdos826Conjecture`, `ArithmeticFunction.erdos826Conjecture_def`:
  there exists `C > 0` such that infinitely many `n` satisfy `τ(n + k) ≤ C * k` for all `k ≥ 1`.
- `ArithmeticFunction.Erdos679ConjecturePart1`, `ArithmeticFunction.Erdos679ConjecturePart2`
  (with `_def` lemmas): the separate `ω(n - k)` and `Ω(n - k)` bounds from Erdős Problem #679.
- `ArithmeticFunction.Erdos679Conjecture` and its `_def`/`_iff` lemmas: simultaneous bounds on
  the same infinitely many `n`, with a common cutoff `k₀ ≥ 3`.
- `ArithmeticFunction.erdos679ConjecturePart1_of_erdos679Conjecture`,
  `ArithmeticFunction.erdos679ConjecturePart2_of_erdos679Conjecture`,
  `ArithmeticFunction.erdos679Conjecture_iff`,
  `ArithmeticFunction.erdos413Conjecture_witness_five`:
  structural projections and concrete finite shift witness.

## References

* P. Erdős, *Some unconventional problems in number theory*, Acta Math. Acad. Sci. Hungar.
  **33** (1979), 71–80, equation (3), p. 72.
* Cheuk Fung (Joshua) Lau, *On the number of prime factors of consecutive integers*,
  arXiv:2604.15042v3 (2026), Conjecture 4 (source licensed under CC BY 4.0).
-/

public section

namespace ArithmeticFunction

/-- Erdős Problem #413 (Erdős, 1979): there are infinitely many natural numbers `n` such that
`ω(n - k) ≤ k` for every integer `1 ≤ k < n`. -/
@[expose] def Erdos413Conjecture : Prop :=
  {n : ℕ | ∀ k : ℕ, 1 ≤ k → k < n → cardDistinctFactors (n - k) ≤ k}.Infinite

/-- Definitional unfolding of `ArithmeticFunction.Erdos413Conjecture`. -/
lemma erdos413Conjecture_def :
    Erdos413Conjecture =
      {n : ℕ | ∀ k : ℕ, 1 ≤ k → k < n → cardDistinctFactors (n - k) ≤ k}.Infinite :=
  rfl

/-- Erdős Problem #826 (Erdős, 1974): there exists `C > 0` such that for infinitely many natural
numbers `n`, `τ(n + k) ≤ C * k` for every integer `k ≥ 1`. -/
@[expose] def Erdos826Conjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧
    {n : ℕ | ∀ k : ℕ, 1 ≤ k → ((n + k).divisors.card : ℝ) ≤ C * (k : ℝ)}.Infinite

/-- Definitional unfolding of `ArithmeticFunction.Erdos826Conjecture`. -/
lemma erdos826Conjecture_def :
    Erdos826Conjecture =
      (∃ C : ℝ, 0 < C ∧
        {n : ℕ | ∀ k : ℕ, 1 ≤ k → ((n + k).divisors.card : ℝ) ≤ C * (k : ℝ)}.Infinite) :=
  rfl

/-- First part of Erdős Problem #679 (Erdős, 1979): for every `ε > 0`, there exists `k₀` such
that for infinitely many `n`, `ω(n - k) ≤ (1 + ε) * log k / log (log k)` for all `k₀ ≤ k < n`. -/
@[expose] def Erdos679ConjecturePart1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ,
    {n : ℕ | ∀ k : ℕ, k₀ ≤ k → k < n →
      (cardDistinctFactors (n - k) : ℝ) ≤
        (1 + ε) * Real.log k / Real.log (Real.log k)}.Infinite

/-- Definitional unfolding of `ArithmeticFunction.Erdos679ConjecturePart1`. -/
lemma erdos679ConjecturePart1_def :
    Erdos679ConjecturePart1 =
      (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ,
        {n : ℕ | ∀ k : ℕ, k₀ ≤ k → k < n →
          (cardDistinctFactors (n - k) : ℝ) ≤
            (1 + ε) * Real.log k / Real.log (Real.log k)}.Infinite) :=
  rfl

/-- Second part of Erdős Problem #679 (Erdős, 1979): for every `ε > 0`, there exists `k₀` such
that for infinitely many `n`, `Ω(n - k) ≤ (1 + ε) * log k / log 2` for all `k₀ ≤ k < n`. -/
@[expose] def Erdos679ConjecturePart2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ,
    {n : ℕ | ∀ k : ℕ, k₀ ≤ k → k < n →
      (cardFactors (n - k) : ℝ) ≤ (1 + ε) * Real.log k / Real.log 2}.Infinite

/-- Definitional unfolding of `ArithmeticFunction.Erdos679ConjecturePart2`. -/
lemma erdos679ConjecturePart2_def :
    Erdos679ConjecturePart2 =
      (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ,
        {n : ℕ | ∀ k : ℕ, k₀ ≤ k → k < n →
          (cardFactors (n - k) : ℝ) ≤ (1 + ε) * Real.log k / Real.log 2}.Infinite) :=
  rfl

/-- The simultaneous bounds in Erdős (1979), equation (3), in the formulation of Lau (2026),
Conjecture 4: for each positive `ε`, both bounds hold for every sufficiently large shift `k < n`
on the same infinite set of `n`. The cutoff `k₀ ≥ 3` keeps the logarithmic denominators positive.
The original strict inequalities give the same conjecture by adjusting the cutoff and using
half the requested `ε`. -/
@[expose] def Erdos679Conjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, 3 ≤ k₀ ∧
    {n : ℕ | ∀ k : ℕ, k₀ ≤ k → k < n →
      (cardDistinctFactors (n - k) : ℝ) ≤
        (1 + ε) * Real.log k / Real.log (Real.log k) ∧
      (cardFactors (n - k) : ℝ) ≤ (1 + ε) * Real.log k / Real.log 2}.Infinite

/-- Definitional unfolding of `ArithmeticFunction.Erdos679Conjecture`. -/
lemma erdos679Conjecture_def :
    Erdos679Conjecture =
      (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, 3 ≤ k₀ ∧
        {n : ℕ | ∀ k : ℕ, k₀ ≤ k → k < n →
          (cardDistinctFactors (n - k) : ℝ) ≤
            (1 + ε) * Real.log k / Real.log (Real.log k) ∧
          (cardFactors (n - k) : ℝ) ≤ (1 + ε) * Real.log k / Real.log 2}.Infinite) :=
  rfl

/-- Equivalence unfolding the simultaneous bounds in `ArithmeticFunction.Erdos679Conjecture`. -/
@[simp]
theorem erdos679Conjecture_iff :
    Erdos679Conjecture ↔
      ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, 3 ≤ k₀ ∧
        {n : ℕ | ∀ k : ℕ, k₀ ≤ k → k < n →
          (cardDistinctFactors (n - k) : ℝ) ≤
            (1 + ε) * Real.log k / Real.log (Real.log k) ∧
          (cardFactors (n - k) : ℝ) ≤ (1 + ε) * Real.log k / Real.log 2}.Infinite :=
  Iff.rfl

/-- Projection to the separate bound on the number of distinct prime factors. -/
theorem erdos679ConjecturePart1_of_erdos679Conjecture (h : Erdos679Conjecture) :
    Erdos679ConjecturePart1 := by
  intro ε hε
  obtain ⟨k₀, -, hInf⟩ := h ε hε
  refine ⟨k₀, Set.Infinite.mono ?_ hInf⟩
  intro n hn k hk hkn
  exact (hn k hk hkn).1

/-- Projection to the separate bound on the number of prime factors with multiplicity. -/
theorem erdos679ConjecturePart2_of_erdos679Conjecture (h : Erdos679Conjecture) :
    Erdos679ConjecturePart2 := by
  intro ε hε
  obtain ⟨k₀, -, hInf⟩ := h ε hε
  refine ⟨k₀, Set.Infinite.mono ?_ hInf⟩
  intro n hn k hk hkn
  exact (hn k hk hkn).2

/-- Concrete finite sanity check for the Erdős Problem #413 condition at `n = 5`. -/
theorem erdos413Conjecture_witness_five :
    ∀ k : ℕ, 1 ≤ k → k < 5 → cardDistinctFactors (5 - k) ≤ k := by
  intro k hk1 hk5
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · have h4 : cardDistinctFactors 4 = 1 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, cardDistinctFactors_apply_prime_pow Nat.prime_two
        (by norm_num)]
    simp [h4]
  · have h3 : cardDistinctFactors 3 = 1 := cardDistinctFactors_apply_prime Nat.prime_three
    simp [h3]
  · have h2 : cardDistinctFactors 2 = 1 := cardDistinctFactors_apply_prime Nat.prime_two
    simp [h2]
  · have h1 : cardDistinctFactors 1 = 0 := cardDistinctFactors_one
    simp [h1]

end ArithmeticFunction

end
