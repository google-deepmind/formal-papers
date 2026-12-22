module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-!
# Ternary Prime Representations, Distinct-Prime Triples, and Parity Bounds

This module develops the elementary combinatorics, counting bounds, small-integer benchmarks, and
parity-sharpness estimates for ternary prime decompositions $N = p_1 + p_2 + p_3$ of natural
numbers. Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `megatheorem` declarations, zero
`@[megatheorem_corollary]` tags, zero `sorry`, and zero `native_decide`.

## Main declarations

- **Ordered and distinct ternary prime triples and representation counts** (`namespace Goldbach`):
  - `Goldbach.ternaryTriples`, `Goldbach.ternaryTriples_def`, `Goldbach.mem_ternaryTriples_iff`:
    the finite set of ordered prime triples $(p_1, p_2, p_3)$ summing to $N$.
  - `Goldbach.ternaryRepCount`, `Goldbach.ternaryRepCount_def`,
    `Goldbach.ternaryRepCount_pos_iff`, `Goldbach.ternaryRepCount_eq_zero_iff`:
    the unweighted ordered ternary representation count $R_3(N) = |T_3(N)|$.
  - `Goldbach.distinctTernaryTriples`, `Goldbach.distinctTernaryTriples_def`,
    `Goldbach.mem_distinctTernaryTriples_iff`: ordered triples of pairwise distinct primes
    summing to $N$.
  - `Goldbach.IsSumOfThreePrimes`, `Goldbach.IsSumOfThreeDistinctPrimes`,
    `Goldbach.ternaryRepCount_pos_iff_isSumOfThreePrimes`,
    `Goldbach.distinctTernaryTriples_nonempty_iff`,
    `Goldbach.isSumOfThreeDistinctPrimes_iff_exists_finset`:
    existential predicates and their equivalence with nonempty triple finsets and cardinality-$3$
    prime subsets.
- **Diagonal counting bounds and distinct-prime extraction** (`namespace Goldbach`):
  - `Goldbach.card_ternaryTriples_fst_eq_snd_le`, `Goldbach.card_ternaryTriples_fst_eq_trd_le`,
    `Goldbach.card_ternaryTriples_snd_eq_trd_le`,
    `Goldbach.card_ternaryTriples_sdiff_distinct_le`,
    `Goldbach.ternaryRepCount_le_card_distinct_add_three_mul`,
    `Goldbach.isSumOfThreeDistinctPrimes_of_three_mul_lt_ternaryRepCount`:
    each repeated-prime diagonal has cardinality at most $N$, so $R_3(N) > 3 N$ forces a
    representation as a sum of three pairwise distinct primes.
- **Small benchmarks and parity-sharpness bounds** (`namespace Goldbach`):
  - `Goldbach.ternaryRepCount_eq_zero_of_le_five`, `Goldbach.ternaryRepCount_six`,
    `Goldbach.ternaryRepCount_seven`, `Goldbach.ternaryRepCount_nine`,
    `Goldbach.not_isSumOfThreeDistinctPrimes_of_le_nine`,
    `Goldbach.not_isSumOfThreeDistinctPrimes_eleven`,
    `Goldbach.isSumOfThreeDistinctPrimes_ten`, `Goldbach.isSumOfThreeDistinctPrimes_fifteen`.
  - `Goldbach.ternaryRepCount_le_three_mul_of_even`, `Goldbach.eventually_mul_lt_div_pow_log`,
    `Goldbach.not_exists_vinogradov_lower_bound_all_nat`: for even $N$, every prime triple
    contains $2$ and satisfies $R_3(N) \le 3 N$, refuting any $N^2 / (\log N)^3$ lower bound when
    the oddness hypothesis is omitted.

## References

* John M. Campbell, *On a problem on partitions into distinct primes*, arXiv:2610.19534 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Goldbach

/-! ### 1. Ternary Prime Triples, Representation Counts, and Predicates -/

/-- For $N \in \mathbb{N}$, `PaperLib.Goldbach.ternaryTriples N` is the finite set of ordered prime
triples $(p_1, p_2, p_3) \in \mathbb{N}^3$ satisfying $p_1 + p_2 + p_3 = N$. -/
def ternaryTriples (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Nat.primesLE N) ×ˢ (Nat.primesLE N) ×ˢ (Nat.primesLE N)).filter
    (fun t ↦ t.1 + t.2.1 + t.2.2 = N)

/-- Definitional unfolding of `PaperLib.Goldbach.ternaryTriples`. -/
lemma ternaryTriples_def (N : ℕ) :
    ternaryTriples N =
      ((Nat.primesLE N) ×ˢ (Nat.primesLE N) ×ˢ (Nat.primesLE N)).filter
        (fun t ↦ t.1 + t.2.1 + t.2.2 = N) := by
  rfl

/-- Membership characterization for `PaperLib.Goldbach.ternaryTriples`. -/
@[grind =]
theorem mem_ternaryTriples_iff {N : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ ternaryTriples N ↔ t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧ t.1 + t.2.1 + t.2.2 = N := by
  simp only [ternaryTriples, Finset.mem_filter, Finset.mem_product, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨⟨_, hp1⟩, ⟨_, hp2⟩, _, hp3⟩, hsum⟩
    exact ⟨hp1, hp2, hp3, hsum⟩
  · rintro ⟨hp1, hp2, hp3, hsum⟩
    exact ⟨⟨⟨by omega, hp1⟩, ⟨by omega, hp2⟩, by omega, hp3⟩, hsum⟩

/-- The unweighted ordered ternary prime representation count $R_3(N) := |T_3(N)|$. -/
def ternaryRepCount (N : ℕ) : ℕ :=
  (ternaryTriples N).card

/-- Definitional unfolding of `PaperLib.Goldbach.ternaryRepCount`. -/
lemma ternaryRepCount_def (N : ℕ) : ternaryRepCount N = (ternaryTriples N).card := by
  rfl

/-- Positivity of `PaperLib.Goldbach.ternaryRepCount N` is equivalent to nonemptiness of
`PaperLib.Goldbach.ternaryTriples N`. -/
theorem ternaryRepCount_pos_iff {N : ℕ} :
    0 < ternaryRepCount N ↔ (ternaryTriples N).Nonempty := by
  exact Finset.card_pos

/-- Vanishing of `PaperLib.Goldbach.ternaryRepCount N` is equivalent to emptiness of
`PaperLib.Goldbach.ternaryTriples N`. -/
theorem ternaryRepCount_eq_zero_iff {N : ℕ} :
    ternaryRepCount N = 0 ↔ ternaryTriples N = ∅ := by
  exact Finset.card_eq_zero

/-- For $N \in \mathbb{N}$, `PaperLib.Goldbach.distinctTernaryTriples N` is the finite set of
ordered triples $(p_1, p_2, p_3)$ of pairwise distinct primes summing to $N$. -/
def distinctTernaryTriples (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (ternaryTriples N).filter (fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)

/-- Definitional unfolding of `PaperLib.Goldbach.distinctTernaryTriples`. -/
lemma distinctTernaryTriples_def (N : ℕ) :
    distinctTernaryTriples N =
      (ternaryTriples N).filter (fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) := by
  rfl

/-- Membership characterization for `PaperLib.Goldbach.distinctTernaryTriples`. -/
@[grind =]
theorem mem_distinctTernaryTriples_iff {N : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ distinctTernaryTriples N ↔
      t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = N := by
  simp only [distinctTernaryTriples, Finset.mem_filter, mem_ternaryTriples_iff]
  tauto

/-- `PaperLib.Goldbach.IsSumOfThreePrimes N` asserts that $N$ can be written as a sum
$p_1 + p_2 + p_3$ of three (not necessarily distinct) prime numbers. -/
def IsSumOfThreePrimes (N : ℕ) : Prop :=
  ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ + p₂ + p₃ = N

/-- Definitional equality for `PaperLib.Goldbach.IsSumOfThreePrimes`. -/
lemma isSumOfThreePrimes_def (N : ℕ) :
    IsSumOfThreePrimes N =
      (∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ + p₂ + p₃ = N) := by
  rfl

/-- Unfolding equivalence for `PaperLib.Goldbach.IsSumOfThreePrimes`. -/
@[grind =]
theorem isSumOfThreePrimes_iff {N : ℕ} :
    IsSumOfThreePrimes N ↔
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ + p₂ + p₃ = N := by
  rfl

/-- `PaperLib.Goldbach.ternaryTriples N` is nonempty if and only if
`PaperLib.Goldbach.IsSumOfThreePrimes N` holds. -/
theorem ternaryTriples_nonempty_iff {N : ℕ} :
    (ternaryTriples N).Nonempty ↔ IsSumOfThreePrimes N := by
  constructor
  · rintro ⟨⟨p₁, p₂, p₃⟩, ht⟩
    rw [mem_ternaryTriples_iff] at ht
    exact ⟨p₁, p₂, p₃, ht⟩
  · rintro ⟨p₁, p₂, p₃, h⟩
    exact ⟨(p₁, p₂, p₃), mem_ternaryTriples_iff.mpr h⟩

/-- Positivity of `PaperLib.Goldbach.ternaryRepCount N` is equivalent to
`PaperLib.Goldbach.IsSumOfThreePrimes N`. -/
theorem ternaryRepCount_pos_iff_isSumOfThreePrimes {N : ℕ} :
    0 < ternaryRepCount N ↔ IsSumOfThreePrimes N :=
  ternaryRepCount_pos_iff.trans ternaryTriples_nonempty_iff

/-- `PaperLib.Goldbach.IsSumOfThreeDistinctPrimes N` asserts that $N$ can be written as a sum
$p_1 + p_2 + p_3$ of three pairwise distinct prime numbers. -/
def IsSumOfThreeDistinctPrimes (N : ℕ) : Prop :=
  ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ + p₂ + p₃ = N

/-- Definitional equality for `PaperLib.Goldbach.IsSumOfThreeDistinctPrimes`. -/
lemma isSumOfThreeDistinctPrimes_def (N : ℕ) :
    IsSumOfThreeDistinctPrimes N =
      (∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ + p₂ + p₃ = N) := by
  rfl

/-- Unfolding equivalence for `PaperLib.Goldbach.IsSumOfThreeDistinctPrimes`. -/
@[grind =]
theorem isSumOfThreeDistinctPrimes_iff {N : ℕ} :
    IsSumOfThreeDistinctPrimes N ↔
      ∃ p₁ p₂ p₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
        p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ p₁ + p₂ + p₃ = N := by
  rfl

/-- Every sum of three distinct primes is in particular a sum of three primes. -/
theorem IsSumOfThreeDistinctPrimes.isSumOfThreePrimes {N : ℕ}
    (h : IsSumOfThreeDistinctPrimes N) : IsSumOfThreePrimes N := by
  rcases h with ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, _, _, _, hsum⟩
  exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hsum⟩

/-- `Goldbach.distinctTernaryTriples N` is nonempty if and only if
`Goldbach.IsSumOfThreeDistinctPrimes N` holds. -/
theorem distinctTernaryTriples_nonempty_iff {N : ℕ} :
    (distinctTernaryTriples N).Nonempty ↔ IsSumOfThreeDistinctPrimes N := by
  constructor
  · rintro ⟨⟨p₁, p₂, p₃⟩, ht⟩
    rw [mem_distinctTernaryTriples_iff] at ht
    exact ⟨p₁, p₂, p₃, ht⟩
  · rintro ⟨p₁, p₂, p₃, h⟩
    exact ⟨(p₁, p₂, p₃), mem_distinctTernaryTriples_iff.mpr h⟩

/-- A natural number $N$ is a sum of three pairwise distinct primes if and only if there exists a
$3$-element finite set $C \subset \mathbb{N}$ of primes whose sum equals $N$. -/
theorem isSumOfThreeDistinctPrimes_iff_exists_finset {N : ℕ} :
    IsSumOfThreeDistinctPrimes N ↔
      ∃ C : Finset ℕ, (∀ p ∈ C, p.Prime) ∧ C.card = 3 ∧ ∑ p ∈ C, p = N := by
  constructor
  · rintro ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h12, h13, h23, hsum⟩
    refine ⟨{p₁, p₂, p₃}, ?_, ?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    · exact Finset.card_eq_three.mpr ⟨p₁, p₂, p₃, h12, h13, h23, rfl⟩
    · have h1 : p₁ ∉ ({p₂, p₃} : Finset ℕ) := by simp [h12, h13]
      have h2 : p₂ ∉ ({p₃} : Finset ℕ) := by simp [h23]
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
      omega
  · rintro ⟨C, hprime, hcard, hsum⟩
    rcases Finset.card_eq_three.mp hcard with ⟨p₁, p₂, p₃, h12, h13, h23, rfl⟩
    have hp₁ : p₁.Prime := hprime p₁ (by simp)
    have hp₂ : p₂.Prime := hprime p₂ (by simp)
    have hp₃ : p₃.Prime := hprime p₃ (by simp)
    have h1 : p₁ ∉ ({p₂, p₃} : Finset ℕ) := by simp [h12, h13]
    have h2 : p₂ ∉ ({p₃} : Finset ℕ) := by simp [h23]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton] at hsum
    exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h12, h13, h23, by omega⟩

/-! ### 2. Diagonal / Repeated-Prime Counting Bounds -/

private lemma card_ternaryTriples_filter_le (N : ℕ) (P : ℕ × ℕ × ℕ → Prop) [DecidablePred P]
    (f : ℕ × ℕ × ℕ → ℕ)
    (hlt : ∀ p₁ p₂ p₃ : ℕ, p₁.Prime → p₂.Prime → p₃.Prime → p₁ + p₂ + p₃ = N →
      P (p₁, p₂, p₃) → f (p₁, p₂, p₃) < N)
    (hinj : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : ℕ,
      a₁ + a₂ + a₃ = N → P (a₁, a₂, a₃) →
      b₁ + b₂ + b₃ = N → P (b₁, b₂, b₃) →
      f (a₁, a₂, a₃) = f (b₁, b₂, b₃) → a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃) :
    ((ternaryTriples N).filter P).card ≤ N := by
  calc ((ternaryTriples N).filter P).card
      ≤ (Finset.range N).card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · rintro ⟨p₁, p₂, p₃⟩ ht
          simp only [Finset.mem_coe, Finset.mem_filter, mem_ternaryTriples_iff,
            Finset.mem_range] at ht ⊢
          exact hlt p₁ p₂ p₃ ht.1.1 ht.1.2.1 ht.1.2.2.1 ht.1.2.2.2 ht.2
        · rintro ⟨a₁, a₂, a₃⟩ ha ⟨b₁, b₂, b₃⟩ hb hab
          simp only [Finset.mem_coe, Finset.mem_filter, mem_ternaryTriples_iff] at ha hb
          simp only [Prod.mk.injEq]
          exact hinj a₁ a₂ a₃ b₁ b₂ b₃ ha.1.2.2.2 ha.2 hb.1.2.2.2 hb.2 hab
    _ = N := Finset.card_range N

/-- The subset of ternary prime triples $(p_1, p_2, p_3)$ for $N$ with $p_1 = p_2$ has cardinality
at most $N$. -/
theorem card_ternaryTriples_fst_eq_snd_le (N : ℕ) :
    ((ternaryTriples N).filter (fun t ↦ t.1 = t.2.1)).card ≤ N := by
  refine card_ternaryTriples_filter_le N _ (fun t ↦ t.1) ?_ ?_
  · intro p₁ p₂ p₃ _ _ hp₃ _ hP
    have h3 := hp₃.two_le
    dsimp only at hP ⊢
    omega
  · intro a₁ a₂ a₃ b₁ b₂ b₃ _ hPa _ hPb hf
    dsimp only at hPa hPb hf
    omega

/-- The subset of ternary prime triples $(p_1, p_2, p_3)$ for $N$ with $p_1 = p_3$ has cardinality
at most $N$. -/
theorem card_ternaryTriples_fst_eq_trd_le (N : ℕ) :
    ((ternaryTriples N).filter (fun t ↦ t.1 = t.2.2)).card ≤ N := by
  refine card_ternaryTriples_filter_le N _ (fun t ↦ t.1) ?_ ?_
  · intro p₁ p₂ p₃ _ hp₂ _ _ hP
    have h2 := hp₂.two_le
    dsimp only at hP ⊢
    omega
  · intro a₁ a₂ a₃ b₁ b₂ b₃ _ hPa _ hPb hf
    dsimp only at hPa hPb hf
    omega

/-- The subset of ternary prime triples $(p_1, p_2, p_3)$ for $N$ with $p_2 = p_3$ has cardinality
at most $N$. -/
theorem card_ternaryTriples_snd_eq_trd_le (N : ℕ) :
    ((ternaryTriples N).filter (fun t ↦ t.2.1 = t.2.2)).card ≤ N := by
  refine card_ternaryTriples_filter_le N _ (fun t ↦ t.2.1) ?_ ?_
  · intro p₁ p₂ p₃ hp₁ _ _ _ hP
    have h1 := hp₁.two_le
    dsimp only at hP ⊢
    omega
  · intro a₁ a₂ a₃ b₁ b₂ b₃ _ hPa _ hPb hf
    dsimp only at hPa hPb hf
    omega

/-- At most $3 N$ ordered prime triples summing to $N$ have two or more equal coordinates. -/
theorem card_ternaryTriples_sdiff_distinct_le (N : ℕ) :
    (ternaryTriples N \ distinctTernaryTriples N).card ≤ 3 * N := by
  have hsub : ternaryTriples N \ distinctTernaryTriples N ⊆
      ((ternaryTriples N).filter (fun t ↦ t.1 = t.2.1)) ∪
        ((ternaryTriples N).filter (fun t ↦ t.1 = t.2.2)) ∪
        ((ternaryTriples N).filter (fun t ↦ t.2.1 = t.2.2)) := by
    intro t ht
    simp only [Finset.mem_sdiff, distinctTernaryTriples, Finset.mem_filter,
      Finset.mem_union] at ht ⊢
    rcases ht with ⟨ht, hndist⟩
    by_contra! h
    exact hndist ⟨ht, h.1.1 ht, h.1.2 ht, h.2 ht⟩
  have hcard := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le
    (((ternaryTriples N).filter (fun t ↦ t.1 = t.2.1)) ∪
      ((ternaryTriples N).filter (fun t ↦ t.1 = t.2.2)))
    ((ternaryTriples N).filter (fun t ↦ t.2.1 = t.2.2))
  have hu2 := Finset.card_union_le
    ((ternaryTriples N).filter (fun t ↦ t.1 = t.2.1))
    ((ternaryTriples N).filter (fun t ↦ t.1 = t.2.2))
  have hc1 := card_ternaryTriples_fst_eq_snd_le N
  have hc2 := card_ternaryTriples_fst_eq_trd_le N
  have hc3 := card_ternaryTriples_snd_eq_trd_le N
  omega

/-- The total ordered ternary prime representation count exceeds the distinct-triple count by at
most $3 N$. -/
theorem ternaryRepCount_le_card_distinct_add_three_mul (N : ℕ) :
    ternaryRepCount N ≤ (distinctTernaryTriples N).card + 3 * N := by
  have hsub : distinctTernaryTriples N ⊆ ternaryTriples N :=
    Finset.filter_subset _ _
  have heq : (ternaryTriples N \ distinctTernaryTriples N).card +
      (distinctTernaryTriples N).card = (ternaryTriples N).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hdiag := card_ternaryTriples_sdiff_distinct_le N
  rw [ternaryRepCount_def]
  omega

/-- Whenever `3 * N < ternaryRepCount N`, at least one prime triple for $N$ consists of pairwise
distinct primes, so `IsSumOfThreeDistinctPrimes N` holds. -/
theorem isSumOfThreeDistinctPrimes_of_three_mul_lt_ternaryRepCount {N : ℕ}
    (h : 3 * N < ternaryRepCount N) : IsSumOfThreeDistinctPrimes N := by
  have hle := ternaryRepCount_le_card_distinct_add_three_mul N
  have hpos : 0 < (distinctTernaryTriples N).card := by omega
  exact distinctTernaryTriples_nonempty_iff.mp (Finset.card_pos.mp hpos)

/-! ### 3. Base Cases & Hypothesis-Sharpness Witnesses -/

private lemma prime_le_eleven_iff {p : ℕ} (hp : p ≤ 11) :
    p.Prime ↔ p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := by
  interval_cases p <;> norm_num

private lemma prime_cases_of_add_le_eleven {p₁ p₂ p₃ N : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime)
    (hsum : p₁ + p₂ + p₃ = N) (hN : N ≤ 11) :
    (p₁ = 2 ∨ p₁ = 3 ∨ p₁ = 5 ∨ p₁ = 7) ∧
      (p₂ = 2 ∨ p₂ = 3 ∨ p₂ = 5 ∨ p₂ = 7) ∧
      (p₃ = 2 ∨ p₃ = 3 ∨ p₃ = 5 ∨ p₃ = 7) := by
  have h1 := hp₁.two_le
  have h2 := hp₂.two_le
  have h3 := hp₃.two_le
  have hp₁' := (prime_le_eleven_iff (by omega : p₁ ≤ 11)).mp hp₁
  have hp₂' := (prime_le_eleven_iff (by omega : p₂ ≤ 11)).mp hp₂
  have hp₃' := (prime_le_eleven_iff (by omega : p₃ ≤ 11)).mp hp₃
  omega

/-- No natural number $N \le 5$ admits a ternary prime decomposition, so `ternaryTriples N = ∅`. -/
theorem ternaryTriples_eq_empty_of_le_five {N : ℕ} (hN : N ≤ 5) :
    ternaryTriples N = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr ?_
  intro t ht
  rw [mem_ternaryTriples_iff] at ht
  have h1 : 2 ≤ t.1 := ht.1.two_le
  have h2 : 2 ≤ t.2.1 := ht.2.1.two_le
  have h3 : 2 ≤ t.2.2 := ht.2.2.1.two_le
  omega

/-- For $N \le 5$, the ternary prime representation count vanishes. -/
theorem ternaryRepCount_eq_zero_of_le_five {N : ℕ} (hN : N ≤ 5) :
    ternaryRepCount N = 0 :=
  ternaryRepCount_eq_zero_iff.mpr (ternaryTriples_eq_empty_of_le_five hN)

/-- Exact evaluation `ternaryRepCount 6 = 1`, witnessed uniquely by $(2, 2, 2)$. -/
theorem ternaryRepCount_six : ternaryRepCount 6 = 1 := by
  have hset : ternaryTriples 6 = {(2, 2, 2)} := by
    ext ⟨p₁, p₂, p₃⟩
    simp only [mem_ternaryTriples_iff, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hp₁, hp₂, hp₃, hsum⟩
      have h1 := hp₁.two_le
      have h2 := hp₂.two_le
      have h3 := hp₃.two_le
      omega
    · rintro ⟨rfl, rfl, rfl⟩
      norm_num
  rw [ternaryRepCount_def, hset, Finset.card_singleton]

/-- Exact evaluation `ternaryRepCount 7 = 3`, witnessed by the permutations of $(2, 2, 3)$. -/
theorem ternaryRepCount_seven : ternaryRepCount 7 = 3 := by
  have hset : ternaryTriples 7 = {(2, 2, 3), (2, 3, 2), (3, 2, 2)} := by
    ext ⟨p₁, p₂, p₃⟩
    simp only [mem_ternaryTriples_iff, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hp₁, hp₂, hp₃, hsum⟩
      have hcases := prime_cases_of_add_le_eleven hp₁ hp₂ hp₃ hsum (by omega)
      omega
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
  rw [ternaryRepCount_def, hset]
  decide

/-- Exact evaluation `ternaryRepCount 9 = 4`, witnessed by $(3, 3, 3)$ and the three permutations
of $(2, 2, 5)$. -/
theorem ternaryRepCount_nine : ternaryRepCount 9 = 4 := by
  have hset : ternaryTriples 9 = {(2, 2, 5), (2, 5, 2), (5, 2, 2), (3, 3, 3)} := by
    ext ⟨p₁, p₂, p₃⟩
    simp only [mem_ternaryTriples_iff, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hp₁, hp₂, hp₃, hsum⟩
      have hcases := prime_cases_of_add_le_eleven hp₁ hp₂ hp₃ hsum (by omega)
      omega
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        norm_num
  rw [ternaryRepCount_def, hset]
  decide

/-- Since the smallest three distinct primes sum to $2 + 3 + 5 = 10$, no natural number $N \le 9$
is a sum of three distinct primes. -/
theorem not_isSumOfThreeDistinctPrimes_of_le_nine {N : ℕ} (hN : N ≤ 9) :
    ¬ IsSumOfThreeDistinctPrimes N := by
  rintro ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h12, h13, h23, hsum⟩
  have hcases := prime_cases_of_add_le_eleven hp₁ hp₂ hp₃ hsum (by omega)
  omega

/-- Odd sharpness witness: $11$ is an odd integer strictly greater than $5$ (with
$11 = 3 + 3 + 5$), yet $11$ cannot be represented as a sum of three pairwise distinct primes. -/
theorem not_isSumOfThreeDistinctPrimes_eleven :
    ¬ IsSumOfThreeDistinctPrimes 11 := by
  rintro ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h12, h13, h23, hsum⟩
  have hcases := prime_cases_of_add_le_eleven hp₁ hp₂ hp₃ hsum (le_refl 11)
  omega

/-- Minimal positive witness: $10 = 2 + 3 + 5$ is a sum of three distinct primes. -/
theorem isSumOfThreeDistinctPrimes_ten : IsSumOfThreeDistinctPrimes 10 := by
  exact ⟨2, 3, 5, by norm_num, by norm_num, by norm_num, by omega, by omega, by omega, by omega⟩

/-- Minimal odd positive witness: $15 = 3 + 5 + 7$ is an odd sum of three distinct primes. -/
theorem isSumOfThreeDistinctPrimes_fifteen : IsSumOfThreeDistinctPrimes 15 := by
  exact ⟨3, 5, 7, by norm_num, by norm_num, by norm_num, by omega, by omega, by omega, by omega⟩

/-! ### 4. Parity-Hypothesis Sharpness for Vinogradov's Theorem -/

private lemma card_ternaryTriples_fst_eq_two_le (N : ℕ) :
    ((ternaryTriples N).filter (fun t ↦ t.1 = 2)).card ≤ N := by
  refine card_ternaryTriples_filter_le N _ (fun t ↦ t.2.1) ?_ ?_
  · intro p₁ p₂ p₃ _ _ hp₃ _ hP
    have h3 := hp₃.two_le
    dsimp only at hP ⊢
    omega
  · intro a₁ a₂ a₃ b₁ b₂ b₃ _ hPa _ hPb hf
    dsimp only at hPa hPb hf
    omega

private lemma card_ternaryTriples_snd_eq_two_le (N : ℕ) :
    ((ternaryTriples N).filter (fun t ↦ t.2.1 = 2)).card ≤ N := by
  refine card_ternaryTriples_filter_le N _ (fun t ↦ t.1) ?_ ?_
  · intro p₁ p₂ p₃ _ _ hp₃ _ hP
    have h3 := hp₃.two_le
    dsimp only at hP ⊢
    omega
  · intro a₁ a₂ a₃ b₁ b₂ b₃ _ hPa _ hPb hf
    dsimp only at hPa hPb hf
    omega

private lemma card_ternaryTriples_trd_eq_two_le (N : ℕ) :
    ((ternaryTriples N).filter (fun t ↦ t.2.2 = 2)).card ≤ N := by
  refine card_ternaryTriples_filter_le N _ (fun t ↦ t.1) ?_ ?_
  · intro p₁ p₂ p₃ _ hp₂ _ _ hP
    have h2 := hp₂.two_le
    dsimp only at hP ⊢
    omega
  · intro a₁ a₂ a₃ b₁ b₂ b₃ _ hPa _ hPb hf
    dsimp only at hPa hPb hf
    omega

/-- For every even natural number $N$, any prime triple $(p_1, p_2, p_3)$ summing to $N$ must
contain $2$ as one of its coordinates, whence `ternaryRepCount N ≤ 3 * N`. -/
theorem ternaryRepCount_le_three_mul_of_even {N : ℕ} (hN : Even N) :
    ternaryRepCount N ≤ 3 * N := by
  have hsub : ternaryTriples N ⊆
      ((ternaryTriples N).filter (fun t ↦ t.1 = 2)) ∪
        ((ternaryTriples N).filter (fun t ↦ t.2.1 = 2)) ∪
        ((ternaryTriples N).filter (fun t ↦ t.2.2 = 2)) := by
    intro t ht
    simp only [Finset.mem_union, Finset.mem_filter]
    have ht' := mem_ternaryTriples_iff.mp ht
    rcases ht' with ⟨hp1, hp2, hp3, hsum⟩
    by_contra! hne
    have ho1 : Odd t.1 := hp1.odd_of_ne_two (hne.1.1 ht)
    have ho2 : Odd t.2.1 := hp2.odd_of_ne_two (hne.1.2 ht)
    have ho3 : Odd t.2.2 := hp3.odd_of_ne_two (hne.2 ht)
    rcases ho1 with ⟨k₁, hk₁⟩
    rcases ho2 with ⟨k₂, hk₂⟩
    rcases ho3 with ⟨k₃, hk₃⟩
    rcases hN with ⟨m, hm⟩
    omega
  have hcard := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le
    (((ternaryTriples N).filter (fun t ↦ t.1 = 2)) ∪
      ((ternaryTriples N).filter (fun t ↦ t.2.1 = 2)))
    ((ternaryTriples N).filter (fun t ↦ t.2.2 = 2))
  have hu2 := Finset.card_union_le
    ((ternaryTriples N).filter (fun t ↦ t.1 = 2))
    ((ternaryTriples N).filter (fun t ↦ t.2.1 = 2))
  have hc1 := card_ternaryTriples_fst_eq_two_le N
  have hc2 := card_ternaryTriples_snd_eq_two_le N
  have hc3 := card_ternaryTriples_trd_eq_two_le N
  rw [ternaryRepCount_def]
  omega

/-- For any $c > 0$ and $K \in \mathbb{R}$, $c N^2 / (\log N)^3$ eventually dominates $K N$ as
$N \to \infty$ in $\mathbb{N}$. -/
theorem eventually_mul_lt_div_pow_log {c K : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in Filter.atTop,
      K * (N : ℝ) < c * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3 := by
  let M : ℝ := max K 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
  have hKM : K ≤ M := le_max_left K 1
  have htend_real : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ 3 / x) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  have htend : Filter.Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) ^ 3 / (N : ℝ))
      Filter.atTop (nhds 0) :=
    htend_real.comp tendsto_natCast_atTop_atTop
  have hev_lt : ∀ᶠ N : ℕ in Filter.atTop, (Real.log (N : ℝ)) ^ 3 / (N : ℝ) < c / M :=
    htend.eventually (Iio_mem_nhds (div_pos hc hM_pos))
  filter_upwards [hev_lt, Filter.eventually_ge_atTop 3] with N hratio hN3
  have hN_gt_one : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : 0 < (N : ℝ) := lt_trans zero_lt_one hN_gt_one
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt_one
  have hpow_pos : 0 < (Real.log (N : ℝ)) ^ 3 := pow_pos hlog_pos 3
  rw [lt_div_iff₀ hpow_pos]
  rw [div_lt_div_iff₀ hN_pos hM_pos] at hratio
  have hKN : K * (N : ℝ) ≤ M * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hKM hN_pos.le
  calc K * (N : ℝ) * (Real.log (N : ℝ)) ^ 3
      ≤ M * (N : ℝ) * (Real.log (N : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_right hKN hpow_pos.le
    _ = (Real.log (N : ℝ)) ^ 3 * M * (N : ℝ) := by ring
    _ < c * (N : ℝ) * (N : ℝ) := mul_lt_mul_of_pos_right hratio hN_pos
    _ = c * (N : ℝ) ^ 2 := by ring

/-- Parity-hypothesis sharpness for Vinogradov's lower bound: there do not exist $c > 0$ and
$N_0 \ge 2$ such that $c N^2 / (\log N)^3 \le R_3(N)$ holds for *all* integers $N \ge N_0$
(without restricting to odd $N$), because even integers satisfy $R_3(N) \le 3 N$. -/
theorem not_exists_vinogradov_lower_bound_all_nat :
    ¬ ∃ c : ℝ, ∃ N₀ : ℕ, 0 < c ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        c * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3 ≤ (ternaryRepCount N : ℝ) := by
  rintro ⟨c, N₀, hc, _, hbound⟩
  rcases Filter.eventually_atTop.mp (eventually_mul_lt_div_pow_log (K := 3) hc) with ⟨N₁, hN₁⟩
  let N : ℕ := 2 * (N₀ + N₁ + 1)
  have hge₀ : N₀ ≤ N := by omega
  have hge₁ : N₁ ≤ N := by omega
  have heven : Even N := ⟨N₀ + N₁ + 1, by omega⟩
  have hupper : (ternaryRepCount N : ℝ) ≤ 3 * (N : ℝ) := by
    exact_mod_cast ternaryRepCount_le_three_mul_of_even heven
  have hlower : 3 * (N : ℝ) < c * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3 := hN₁ N hge₁
  have hvino : c * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3 ≤ (ternaryRepCount N : ℝ) :=
    hbound N hge₀
  linarith

end PaperLib.Goldbach
