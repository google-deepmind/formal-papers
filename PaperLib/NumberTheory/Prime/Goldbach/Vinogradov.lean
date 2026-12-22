module

public import PaperLib.NumberTheory.Prime.Goldbach.Ternary
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic

import PaperLib.NumberTheory.Prime.Goldbach.CircleMethodAsymptotic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vinogradov's Three-Primes Asymptotic Theorem and Distinct-Prime Corollaries

This module establishes I. M. Vinogradov's 1937 asymptotic lower bound on unweighted ternary prime
representations of sufficiently large odd integers unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), accompanied by unconditional finite-range base cases,
threshold-sharpness witnesses, and standard consequences for arbitrary linear lower bounds, sums of
three primes, sums of three pairwise distinct primes, cardinality-$3$ prime finsets, and infinitude
of odd sums of three distinct primes.

## Main declarations

- **Base case and threshold-sharpness bounds** (`namespace PaperLib.Goldbach`):
  - `PaperLib.Goldbach.exists_vinogradov_lower_bound_odd_le_fifteen`: unconditional positive
    constant $c > 0$ satisfying $c N^2 / (\log N)^3 \le R_3(N)$ for every odd integer
    $7 \le N \le 15$.
  - `PaperLib.Goldbach.six_le_of_vinogradov_lower_bound`,
    `PaperLib.Goldbach.not_exists_vinogradov_lower_bound_five_le`: any valid threshold $N_0$ for
    Vinogradov's lower bound on odd integers satisfies $6 \le N_0$ (witnessed at $N = 5$).
  - `PaperLib.Goldbach.twelve_le_of_odd_isSumOfThreeDistinctPrimes`: any threshold $N_0$ above which
    every odd integer is a sum of three distinct primes satisfies $12 \le N_0$ (witnessed at
    $N = 11$).
- **Vinogradov's three-primes asymptotic lower bound** (`namespace PaperLib.Goldbach`):
  - `PaperLib.Goldbach.vinogradov_ternaryRepCount_lower_bound`: Vinogradov's theorem (1937;
    Davenport 2000, Ch. 26) asserting $\exists c > 0,\; \exists N_0 \ge 2,\; \forall N \ge N_0,\;
    \mathrm{Odd}\,N \to c N^2 / (\log N)^3 \le R_3(N)$, proved unconditionally from the
    circle-method lower bound on $R_3^{\Lambda}(N)$ and prime-power transfer estimate.
- **Distinct-prime and infinitude corollaries** (`namespace PaperLib.Goldbach`):
  - `PaperLib.Goldbach.vinogradov_ternaryRepCount_gt_mul_linear`: for every $K \in \mathbb{R}$, all
    sufficiently large odd $N$ satisfy $K N < R_3(N)$.
  - `PaperLib.Goldbach.vinogradov_three_primes`: every sufficiently large odd integer is a sum of
    three primes.
  - `PaperLib.Goldbach.vinogradov_three_distinct_primes`: every sufficiently large odd integer is a
    sum of three pairwise distinct primes.
  - `PaperLib.Goldbach.vinogradov_exists_finset_card_three`: every sufficiently large odd integer is
    the sum of a $3$-element finite set of primes.
  - `PaperLib.Goldbach.infinite_odd_isSumOfThreeDistinctPrimes`: infinitely many odd natural numbers
    are sums of three pairwise distinct primes.

## References

* John M. Campbell, *On a problem on partitions into distinct primes*, arXiv:2610.19534 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Goldbach

/-! ### 1. Unconditional Base Case and Threshold Sharpness -/

/-- Unconditional finite-range base case (proved under standard Lean axioms): there exists a real
constant $c > 0$ such that for every odd integer $N$ with $7 \le N \le 15$,
`c * N ^ 2 / (log N) ^ 3 ≤ ternaryRepCount N`. -/
theorem exists_vinogradov_lower_bound_odd_le_fifteen :
    ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, 7 ≤ N → N ≤ 15 → Odd N →
        c * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3 ≤ (ternaryRepCount N : ℝ) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  refine ⟨(Real.log (2 : ℝ)) ^ 3 / 225, by positivity, ?_⟩
  intro N h7 h15 hodd
  have hsum3 : IsSumOfThreePrimes N := by
    rw [isSumOfThreePrimes_iff]
    rcases hodd with ⟨k, hk⟩
    interval_cases N
    · exact ⟨2, 2, 3, by norm_num, by norm_num, by norm_num, by omega⟩
    · omega
    · exact ⟨3, 3, 3, by norm_num, by norm_num, by norm_num, by omega⟩
    · omega
    · exact ⟨3, 3, 5, by norm_num, by norm_num, by norm_num, by omega⟩
    · omega
    · exact ⟨3, 5, 5, by norm_num, by norm_num, by norm_num, by omega⟩
    · omega
    · exact ⟨3, 5, 7, by norm_num, by norm_num, by norm_num, by omega⟩
  have hrep_pos : 0 < ternaryRepCount N :=
    ternaryRepCount_pos_iff_isSumOfThreePrimes.mpr hsum3
  have hrep_one : (1 : ℝ) ≤ (ternaryRepCount N : ℝ) := by exact_mod_cast hrep_pos
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 ≤ N)
  have hN15 : (N : ℝ) ≤ 15 := by exact_mod_cast h15
  have hlogN_ge : Real.log (2 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) hN2
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2 hlogN_ge
  have hpow_pos : 0 < (Real.log (N : ℝ)) ^ 3 := pow_pos hlogN_pos 3
  have hpow_le : (Real.log (2 : ℝ)) ^ 3 ≤ (Real.log (N : ℝ)) ^ 3 :=
    pow_le_pow_left₀ hlog2.le hlogN_ge 3
  have hsq_le : (N : ℝ) ^ 2 ≤ 225 := by nlinarith
  have hdiv_le_one :
      (Real.log (2 : ℝ)) ^ 3 / 225 * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3 ≤ 1 := by
    rw [div_le_one hpow_pos]
    calc (Real.log (2 : ℝ)) ^ 3 / 225 * (N : ℝ) ^ 2
        ≤ (Real.log (2 : ℝ)) ^ 3 / 225 * 225 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
      _ = (Real.log (2 : ℝ)) ^ 3 := by ring
      _ ≤ (Real.log (N : ℝ)) ^ 3 := hpow_le
  exact hdiv_le_one.trans hrep_one

/-- Threshold necessity (proved under standard Lean axioms): any real constant $c > 0$ and
threshold $N_0 \in \mathbb{N}$ satisfying Vinogradov's lower bound on all odd integers $N \ge N_0$
must satisfy $6 \le N_0$, since $5$ is odd with `ternaryRepCount 5 = 0`. -/
theorem six_le_of_vinogradov_lower_bound {c : ℝ} {N₀ : ℕ} (hc : 0 < c)
    (h : ∀ N : ℕ, N₀ ≤ N → Odd N →
      c * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3 ≤ (ternaryRepCount N : ℝ)) :
    6 ≤ N₀ := by
  by_contra hlt
  have h5 : N₀ ≤ 5 := by omega
  have hodd5 : Odd 5 := ⟨2, by omega⟩
  have hbound := h 5 h5 hodd5
  rw [ternaryRepCount_eq_zero_of_le_five (le_refl 5), Nat.cast_zero] at hbound
  have hlog5 : 0 < Real.log ((5 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  have hpos : 0 < c * ((5 : ℕ) : ℝ) ^ 2 / (Real.log ((5 : ℕ) : ℝ)) ^ 3 := by positivity
  linarith

/-- Threshold-sharpness counterexample (proved under standard Lean axioms): Vinogradov's asymptotic
lower bound cannot hold uniformly for all odd integers $N \ge 5$. -/
theorem not_exists_vinogradov_lower_bound_five_le :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, 5 ≤ N → Odd N →
        c * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3 ≤ (ternaryRepCount N : ℝ) := by
  rintro ⟨c, hc, h⟩
  have h6 : 6 ≤ 5 := six_le_of_vinogradov_lower_bound hc h
  omega

/-- Distinct-prime threshold necessity (proved under standard Lean axioms): any threshold
$N_0 \in \mathbb{N}$ above which every odd integer is a sum of three pairwise distinct primes must
satisfy $12 \le N_0$, witnessed by the odd non-example $N = 11$. -/
theorem twelve_le_of_odd_isSumOfThreeDistinctPrimes {N₀ : ℕ}
    (h : ∀ N : ℕ, N₀ ≤ N → Odd N → IsSumOfThreeDistinctPrimes N) :
    12 ≤ N₀ := by
  by_contra hlt
  have h11 : N₀ ≤ 11 := by omega
  have hodd11 : Odd 11 := ⟨5, by omega⟩
  exact not_isSumOfThreeDistinctPrimes_eleven (h 11 h11 hodd11)

/-! ### 2. Vinogradov's Three-Primes Asymptotic Lower Bound (Vinogradov 1937) -/

/-- **Vinogradov's Three-Primes Asymptotic Lower Bound** (I. M. Vinogradov, *Some theorems
concerning the theory of primes*, Rec. Math. Moscou, n. Ser. 2 (44) (1937), 179–195;
H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer GTM 74, 2000, Ch. 26): there
exist a real constant `c > 0` and an integer threshold `N₀ ≥ 2` such that for every odd integer
`N ≥ N₀`, the unweighted ternary prime representation count `ternaryRepCount N` satisfies
`c * N ^ 2 / (log N) ^ 3 ≤ ternaryRepCount N`. -/
theorem vinogradov_ternaryRepCount_lower_bound :
    ∃ c : ℝ, ∃ N₀ : ℕ, 0 < c ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → Odd N →
        c * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3 ≤ (ternaryRepCount N : ℝ) := by
  obtain ⟨N₁, hN₁, hweighted⟩ := exists_weightedTernaryCount_lower_bound
  have ho := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < (1 : ℝ) / 96)
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      3 * (Real.log x) ^ 3 ≤ (1 / 32 : ℝ) * x ^ (1 / 2 : ℝ) := by
    filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hx0 : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hx0] at hx
    rw [← Real.rpow_natCast (Real.log x) 3]
    calc 3 * (Real.log x) ^ (3 : ℝ)
        ≤ 3 * ((1 / 96 : ℝ) * x ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hx (by norm_num)
      _ = (1 / 32 : ℝ) * x ^ (1 / 2 : ℝ) := by ring
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨1 / 32, max N₁ N₂, by norm_num, by omega, fun N hN hodd ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left N₁ N₂).trans hN
  have hN2 : N₂ ≤ N := (le_max_right N₁ N₂).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have h1 : (1 / 16 : ℝ) * (N : ℝ) ^ 2 ≤ weightedTernaryCount N := hweighted N hN1 hodd
  have h2 : weightedTernaryCount N ≤
      (ternaryRepCount N : ℝ) * (Real.log (N : ℝ)) ^ 3 +
        3 * (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 3 :=
    weightedTernaryCount_le_ternaryRepCount_mul_log_cube_add (by omega)
  have h3 : 3 * (Real.log (N : ℝ)) ^ 3 ≤ (1 / 32 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := hN₂ N hN2
  have h4 : 3 * (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 3 ≤
      (1 / 32 : ℝ) * (N : ℝ) ^ 2 := by
    have hrpow : (N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ 2 := by
      rw [← Real.rpow_add hN_pos]
      norm_num
    calc 3 * (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 3
        = (N : ℝ) ^ (3 / 2 : ℝ) * (3 * (Real.log (N : ℝ)) ^ 3) := by ring
      _ ≤ (N : ℝ) ^ (3 / 2 : ℝ) * ((1 / 32 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hN_pos.le _)
      _ = (1 / 32 : ℝ) * ((N : ℝ) ^ (3 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = (1 / 32 : ℝ) * (N : ℝ) ^ 2 := by rw [hrpow]
  rw [div_le_iff₀ (pow_pos hL_pos 3)]
  linarith

/-! ### 3. Distinct-Prime and Infinitude Corollaries -/

/-- Superlinear growth of ternary prime representations for odd integers: for every real constant
$K \in \mathbb{R}$, there exists a threshold $N_0 \in \mathbb{N}$ such that every odd integer
$N \ge N_0$ satisfies $K N < R_3(N)$. -/
theorem vinogradov_ternaryRepCount_gt_mul_linear (K : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → K * (N : ℝ) < (ternaryRepCount N : ℝ) := by
  rcases vinogradov_ternaryRepCount_lower_bound with ⟨c, N₁, hc, _, hvino⟩
  rcases Filter.eventually_atTop.mp (eventually_mul_lt_div_pow_log (K := K) hc) with ⟨N₂, hgrowth⟩
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN hodd
  have hlt : K * (N : ℝ) < c * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3 :=
    hgrowth N ((le_max_right N₁ N₂).trans hN)
  have hle : c * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ 3 ≤ (ternaryRepCount N : ℝ) :=
    hvino N ((le_max_left N₁ N₂).trans hN) hodd
  exact hlt.trans_le hle

/-- **Vinogradov's Three-Primes Theorem**: every sufficiently large odd natural number can be
represented as a sum of three prime numbers. -/
theorem vinogradov_three_primes :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → IsSumOfThreePrimes N := by
  rcases vinogradov_ternaryRepCount_gt_mul_linear 0 with ⟨N₀, h⟩
  refine ⟨N₀, ?_⟩
  intro N hN hodd
  have hpos_real : (0 : ℝ) < (ternaryRepCount N : ℝ) := by
    simpa using h N hN hodd
  have hpos : 0 < ternaryRepCount N := Nat.cast_pos.mp hpos_real
  exact ternaryRepCount_pos_iff_isSumOfThreePrimes.mp hpos

/-- **Vinogradov's Theorem for Distinct Primes**: every sufficiently large odd natural number can
be represented as a sum of three pairwise distinct prime numbers. -/
theorem vinogradov_three_distinct_primes :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → IsSumOfThreeDistinctPrimes N := by
  rcases vinogradov_ternaryRepCount_gt_mul_linear 3 with ⟨N₀, h⟩
  refine ⟨N₀, ?_⟩
  intro N hN hodd
  have hlt_real : (3 : ℝ) * (N : ℝ) < (ternaryRepCount N : ℝ) := h N hN hodd
  have hlt : 3 * N < ternaryRepCount N := by exact_mod_cast hlt_real
  exact isSumOfThreeDistinctPrimes_of_three_mul_lt_ternaryRepCount hlt

/-- Finite-set formulation of Vinogradov's distinct-primes theorem: every sufficiently large odd
natural number equals the sum of a $3$-element finite set of primes. -/
theorem vinogradov_exists_finset_card_three :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N →
      ∃ C : Finset ℕ, (∀ p ∈ C, p.Prime) ∧ C.card = 3 ∧ ∑ p ∈ C, p = N := by
  rcases vinogradov_three_distinct_primes with ⟨N₀, h⟩
  refine ⟨N₀, ?_⟩
  intro N hN hodd
  exact isSumOfThreeDistinctPrimes_iff_exists_finset.mp (h N hN hodd)

/-- Infinitely many odd natural numbers are sums of three pairwise distinct prime numbers. -/
theorem infinite_odd_isSumOfThreeDistinctPrimes :
    {N : ℕ | Odd N ∧ IsSumOfThreeDistinctPrimes N}.Infinite := by
  rcases vinogradov_three_distinct_primes with ⟨N₀, h⟩
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * (N₀ + k) + 1) ?_ ?_
  · intro a b hab
    dsimp only at hab
    omega
  · intro k
    have hodd : Odd (2 * (N₀ + k) + 1) := ⟨N₀ + k, rfl⟩
    have hge : N₀ ≤ 2 * (N₀ + k) + 1 := by omega
    exact ⟨hodd, h (2 * (N₀ + k) + 1) hge hodd⟩

end PaperLib.Goldbach
