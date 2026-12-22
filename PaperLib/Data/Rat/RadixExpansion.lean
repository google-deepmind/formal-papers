/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.Data.ZMod.OrderOf

/-!
# Repeating Base-`b` Radix Expansions of Rational Numbers

This module formalizes repeating base-`b` positional radix expansions of rational numbers
$x \in \mathbb{Q}$ in integer bases $b \ge 2$:

1. **Fractional remainders and digits**: recursive remainder sequence `Rat.radixRem`
   ($r_0(b, x) = \{x\}$, $r_{k+1}(b, x) = \{b \, r_k(b, x)\}$) and base-`b` digit sequence
   `Rat.radixDigit` ($d_k(b, x) = |\lfloor b \, r_k(b, x) \rfloor|$), digit and remainder bounds,
   closed-form shift and floor-modulo formulas $r_k(b, x) = \{b^k x\}$ and
   $d_k(b, x) = |\lfloor b^{k+1} x \rfloor \bmod b|$, and integer quotient specialization
   $d_k(b, q / p) = \lfloor b^{k+1} q / p \rfloor \bmod b$.
2. **Finite telescoping identity and real series convergence**: the exact rational decomposition
   $x = \lfloor x \rfloor + \sum_{k=0}^{N-1} d_k(b, x) / b^{k+1} + r_N(b, x) / b^N$ and
   unconditional real `HasSum` / `tsum` convergence.
3. **Terminating expansions, $b$-coprime denominator reduction, and multiplicative order**:
   characterization of terminating expansions (`Rat.IsTerminatingRadix`) via vanishing remainders,
   $b^N$-divisibility of `x.den`, and triviality of the $b$-coprime part `Rat.radixCoprimePart`,
   eventual periodicity equivalence with $\mathrm{den}(x) \mid b^s (b^T - 1)$, identification of
   the base-`b` period set `Rat.radixPeriodSet` with multiples of
   $\mathrm{ord}_{\mathrm{den}(x)^{(b)}}(b)$, exact period equality
   `Rat.repeatingCycleLen_eq_orderOf`, reduced-fraction period invariance, and coprime LCM and
   divisibility laws.
4. **Preperiod, repetend, and the rational repetend identity**: minimal preperiod
   `Rat.radixPreperiod`, repetend `Rat.repetend`, vanishing on terminating rationals, the exact
   rational identity $b^s x = \lfloor b^s x \rfloor + c_b(x) / (b^T - 1)$, unit-fraction formulas
   for $\gcd(p, b) = 1$ with $p \ge 2$, and concrete base-$10$ evaluations on $1/7$ and $1/2$.

All results are proved under standard Lean axioms.

## Main definitions

* `Rat.radixRem`: recursive fractional base-`b` remainder sequence $r_k(b, x) = \{b^k x\}$.
* `Rat.radixDigit`: $k$-th fractional base-`b` digit $d_k(b, x) = |\lfloor b \, r_k(b, x) \rfloor|$.
* `Rat.IsTerminatingRadix`: predicate that the base-`b` digit sequence of $x$ is eventually zero.
* `Rat.radixCoprimePart`: the $b$-coprime part $n^{(b)} = n / \prod_{p \mid b} p^{v_p(n)}$ of
  $n \in \mathbb{N}$.
* `Rat.radixPeriodSet`: the set $\mathcal{P}_b(x)$ of positive eventual periods of the base-`b`
  digits of $x$.
* `Rat.repeatingCycleLen`: repeating base-`b` cycle length $l_b(x)$ ($1$ if terminating,
  $\min \mathcal{P}_b(x)$ otherwise).
* `Rat.radixPreperiod`: minimal preperiod $s_b(x)$ from which the base-`b` digits repeat with
  period $l_b(x)$.
* `Rat.repetend`: integer value $c_b(x)$ of the repeating block of length $l_b(x)$ starting at
  $s_b(x)$.

## Main results

* `Rat.radixDigit_lt`, `Rat.mul_radixRem_eq`, `Rat.radixRem_eq_fract_pow_mul`,
  `Rat.radixDigit_eq_floor_mod`, `Rat.radixDigit_natCast_div`: digit bounds, Euclidean step
  recurrence, and closed-form remainder and floor-modulo formulas.
* `Rat.eq_floor_add_sum_radixDigit_add_radixRem`, `Rat.hasSum_radixDigit`,
  `Rat.cast_eq_floor_add_tsum_radixDigit`, `Rat.hasSum_radixDigit_shift`: finite telescoping
  identity and unconditional real series convergence.
* `Rat.forall_ge_radixDigit_add_eq_iff_radixRem_eq`, `Rat.radixRem_add_eq_iff_den_dvd`,
  `Rat.isTerminatingRadix_iff_exists_radixRem_eq_zero`, `Rat.isTerminatingRadix_iff_den_dvd_pow`,
  `Rat.isTerminatingRadix_iff_radixCoprimePart_eq_one`: periodicity and terminating-expansion
  characterizations.
* `Rat.mem_radixPeriodSet_iff_orderOf_dvd`, `Rat.repeatingCycleLen_eq_orderOf`,
  `Rat.repeatingCycleLen_one_div_of_coprime`, `Rat.repeatingCycleLen_div_eq_of_coprime`,
  `Rat.repeatingCycleLen_one_div_mul_of_coprime`, `Rat.repeatingCycleLen_one_div_dvd_of_dvd`:
  multiplicative-order characterization and arithmetic laws for the repeating cycle length.
* `Rat.pow_mul_eq_floor_add_repetend_div`, `Rat.one_div_eq_repetend_div_of_coprime`,
  `Rat.mul_repetend_one_div_eq_of_coprime`, `Rat.repetend_one_div_eq_div_of_coprime`,
  `Rat.repetend_one_div_pos_of_coprime`: exact rational repetend identity and unit-fraction
  formulas.
* `Rat.repeatingCycleLen_ten_one_div_seven`, `Rat.repetend_ten_one_div_seven`,
  `Rat.repeatingCycleLen_ten_one_div_two`, `Rat.repetend_ten_one_div_two`,
  `Rat.not_isTerminatingRadix_ten_one_div_seven`: concrete base-$10$ evaluations.

## References

* G. H. Hardy, E. M. Wright, D. R. Heath-Brown, and J. H. Silverman, *An Introduction to the Theory
  of Numbers*, 6th ed., Oxford University Press, 2008, Chapter IX (Sections 9.1–9.3, Theorem 135),
  `doi:10.1093/oso/9780199219858.001.0001`, `ISBN 978-0-19-921986-5`.
* D. E. Knuth, *The Art of Computer Programming, Vol. 2: Seminumerical Algorithms*, 2nd ed.,
  Addison-Wesley, 1981, Section 4.1.
* Siqiong Yao, Akira Toyohara, *The length of the repeating decimal*, arXiv:2507.01295 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace Rat

/-! ### Fractional Base-`b` Remainders and Digits -/

/-- The sequence of fractional base-`b` remainders of $x \in \mathbb{Q}$, defined recursively by
$r_0(b, x) = \{x\}$ and $r_{k+1}(b, x) = \{b \, r_k(b, x)\}$. -/
@[expose] def radixRem (b : ℕ) (x : ℚ) : ℕ → ℚ
  | 0 => Int.fract x
  | k + 1 => Int.fract ((b : ℚ) * radixRem b x k)

/-- The $k$-th fractional base-`b` digit of $x \in \mathbb{Q}$, defined by
$d_k(b, x) = |\lfloor b \, r_k(b, x) \rfloor|$. -/
@[expose] def radixDigit (b : ℕ) (x : ℚ) (k : ℕ) : ℕ :=
  ⌊(b : ℚ) * radixRem b x k⌋.natAbs

/-- Base-case remainder equation `radixRem b x 0 = Int.fract x`. -/
@[simp, grind =]
lemma radixRem_zero (b : ℕ) (x : ℚ) : radixRem b x 0 = Int.fract x := rfl

/-- Recursive step equation `radixRem b x (k + 1) = Int.fract ((b : ℚ) * radixRem b x k)`. -/
@[simp, grind =]
lemma radixRem_succ (b : ℕ) (x : ℚ) (k : ℕ) :
    radixRem b x (k + 1) = Int.fract ((b : ℚ) * radixRem b x k) := rfl

/-- Definitional equation for the $k$-th fractional base-`b` digit `Rat.radixDigit`. -/
lemma radixDigit_def (b : ℕ) (x : ℚ) (k : ℕ) :
    radixDigit b x k = ⌊(b : ℚ) * radixRem b x k⌋.natAbs := rfl

/-- Every fractional base-`b` remainder of an integer vanishes. -/
@[simp, grind =]
theorem radixRem_intCast (b : ℕ) (n : ℤ) (k : ℕ) : radixRem b (n : ℚ) k = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Every fractional base-`b` digit of an integer vanishes. -/
@[simp, grind =]
theorem radixDigit_intCast (b : ℕ) (n : ℤ) (k : ℕ) : radixDigit b (n : ℚ) k = 0 := by
  simp [radixDigit_def]

/-- Every fractional base-`b` remainder of a natural number vanishes. -/
@[simp, grind =]
theorem radixRem_natCast (b n k : ℕ) : radixRem b (n : ℚ) k = 0 := by
  simpa using radixRem_intCast b (n : ℤ) k

/-- Every fractional base-`b` digit of a natural number vanishes. -/
@[simp, grind =]
theorem radixDigit_natCast (b n k : ℕ) : radixDigit b (n : ℚ) k = 0 := by
  simpa using radixDigit_intCast b (n : ℤ) k

/-- Every fractional base-`b` remainder is nonnegative: $0 \le r_k(b, x)$. -/
theorem radixRem_nonneg (b : ℕ) (x : ℚ) (k : ℕ) : 0 ≤ radixRem b x k := by
  cases k with
  | zero => exact Int.fract_nonneg x
  | succ k => exact Int.fract_nonneg _

/-- Every fractional base-`b` remainder is strictly less than $1$: $r_k(b, x) < 1$. -/
theorem radixRem_lt_one (b : ℕ) (x : ℚ) (k : ℕ) : radixRem b x k < 1 := by
  cases k with
  | zero => exact Int.fract_lt_one x
  | succ k => exact Int.fract_lt_one _

private lemma floor_mul_radixRem_nonneg (b : ℕ) (x : ℚ) (k : ℕ) :
    0 ≤ ⌊(b : ℚ) * radixRem b x k⌋ :=
  Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg b) (radixRem_nonneg b x k))

private lemma floor_mul_radixRem_lt {b : ℕ} (hb : 0 < b) (x : ℚ) (k : ℕ) :
    ⌊(b : ℚ) * radixRem b x k⌋ < (b : ℤ) := by
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr hb
  have hmul_lt : (b : ℚ) * radixRem b x k < (b : ℚ) := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left (radixRem_lt_one b x k) hb_pos
  exact Int.floor_lt.mpr (by exact_mod_cast hmul_lt)

/-- For every radix $b \ge 2$, every fractional base-`b` digit satisfies $d_k(b, x) < b$. -/
theorem radixDigit_lt {b : ℕ} (hb : 2 ≤ b) (x : ℚ) (k : ℕ) : radixDigit b x k < b := by
  have hfloor_nonneg := floor_mul_radixRem_nonneg b x k
  have hfloor_lt := floor_mul_radixRem_lt (by omega : 0 < b) x k
  rw [radixDigit_def]
  omega

/-- Casting `radixDigit b x k` to $\mathbb{Q}$ equals $\lfloor b \, r_k(b, x) \rfloor$. -/
theorem cast_radixDigit (b : ℕ) (x : ℚ) (k : ℕ) :
    (radixDigit b x k : ℚ) = (⌊(b : ℚ) * radixRem b x k⌋ : ℚ) := by
  rw [radixDigit_def, ← Int.cast_natCast, Int.natAbs_of_nonneg (floor_mul_radixRem_nonneg b x k)]

/-- Euclidean step identity $b \, r_k(b, x) = d_k(b, x) + r_{k+1}(b, x)$ in $\mathbb{Q}$. -/
theorem mul_radixRem_eq (b : ℕ) (x : ℚ) (k : ℕ) :
    (b : ℚ) * radixRem b x k = (radixDigit b x k : ℚ) + radixRem b x (k + 1) := by
  rw [cast_radixDigit, radixRem_succ, add_comm, Int.fract_add_floor]

/-- Closed-form formula $r_k(b, x) = \{b^k x\}$ for the $k$-th fractional remainder. -/
theorem radixRem_eq_fract_pow_mul (b : ℕ) (x : ℚ) (k : ℕ) :
    radixRem b x k = Int.fract ((b : ℚ) ^ k * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [radixRem_succ, ih, pow_succ', mul_assoc]
    have hsplit : (b : ℚ) ^ k * x =
        Int.fract ((b : ℚ) ^ k * x) + (⌊(b : ℚ) ^ k * x⌋ : ℚ) :=
      (Int.fract_add_floor _).symm
    conv_rhs =>
      rw [hsplit, mul_add, ← Int.cast_natCast b, ← Int.cast_mul, Int.fract_add_intCast]
    push_cast
    rfl

/-- Shifting the rational input by $b^s$ shifts the remainder sequence by $s$ indices:
$r_j(b, b^s x) = r_{s+j}(b, x)$. -/
theorem radixRem_shift (b : ℕ) (x : ℚ) (s j : ℕ) :
    radixRem b ((b : ℚ) ^ s * x) j = radixRem b x (s + j) := by
  rw [radixRem_eq_fract_pow_mul, radixRem_eq_fract_pow_mul, ← mul_assoc, ← pow_add, add_comm j s]

/-- Shifting the rational input by $b^s$ shifts the digit sequence by $s$ indices:
$d_j(b, b^s x) = d_{s+j}(b, x)$. -/
theorem radixDigit_shift (b : ℕ) (x : ℚ) (s j : ℕ) :
    radixDigit b ((b : ℚ) ^ s * x) j = radixDigit b x (s + j) := by
  simp only [radixDigit_def, radixRem_shift]

/-- Closed-form floor-modulo formula $d_k(b, x) = |\lfloor b^{k+1} x \rfloor \bmod b|$. -/
theorem radixDigit_eq_floor_mod (b : ℕ) (x : ℚ) (k : ℕ) :
    radixDigit b x k = (⌊(b : ℚ) ^ (k + 1) * x⌋ % (b : ℤ)).natAbs := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [radixDigit_def]
  · have hsplit : (b : ℚ) ^ (k + 1) * x =
        (b : ℚ) * radixRem b x k + (((b : ℤ) * ⌊(b : ℚ) ^ k * x⌋ : ℤ) : ℚ) := by
      rw [radixRem_eq_fract_pow_mul, pow_succ', mul_assoc]
      conv_lhs => rw [← Int.fract_add_floor ((b : ℚ) ^ k * x)]
      push_cast
      ring
    rw [hsplit, Int.floor_add_intCast, Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (floor_mul_radixRem_nonneg b x k) (floor_mul_radixRem_lt hb x k),
      radixDigit_def]

/-- Integer quotient specialization $d_k(b, q / p) = \lfloor b^{k+1} q / p \rfloor \bmod b$
for $q, p \in \mathbb{N}$. -/
theorem radixDigit_natCast_div (b q p k : ℕ) :
    radixDigit b ((q : ℚ) / (p : ℚ)) k = (b ^ (k + 1) * q / p) % b := by
  rw [radixDigit_eq_floor_mod]
  have hcast :
      (b : ℚ) ^ (k + 1) * ((q : ℚ) / (p : ℚ)) =
        ((b ^ (k + 1) * q : ℕ) : ℚ) / (p : ℚ) := by
    push_cast
    ring
  rw [hcast, Rat.floor_natCast_div_natCast, ← Int.natCast_ediv, ← Int.natCast_emod,
    Int.natAbs_natCast]

/-! ### Finite Telescoping Identity and Unconditional Real Series Convergence -/

/-- Exact rational telescoping identity for $b \ge 2$, $x \in \mathbb{Q}$, and $N \in \mathbb{N}$:
$x = \lfloor x \rfloor + \sum_{k=0}^{N-1} d_k(b, x) / b^{k+1} + r_N(b, x) / b^N$. -/
theorem eq_floor_add_sum_radixDigit_add_radixRem {b : ℕ} (hb : 2 ≤ b) (x : ℚ) (N : ℕ) :
    x = (⌊x⌋ : ℚ) +
      (∑ k ∈ Finset.range N, (radixDigit b x k : ℚ) / (b : ℚ) ^ (k + 1)) +
      radixRem b x N / (b : ℚ) ^ N := by
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, div_one, radixRem_zero]
    exact (Int.fract_add_floor x).symm.trans (add_comm _ _)
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep : radixRem b x N / (b : ℚ) ^ N =
        (radixDigit b x N : ℚ) / (b : ℚ) ^ (N + 1) +
          radixRem b x (N + 1) / (b : ℚ) ^ (N + 1) := by
      rw [← add_div, ← mul_radixRem_eq, pow_succ', mul_div_mul_left _ _ hb_ne]
    conv_lhs => rw [ih]
    rw [hstep]
    ring

/-- The infinite base-`b` fractional digit series $\sum_{k=0}^\infty d_k(b, x) / b^{k+1}$
converges unconditionally (`HasSum`) in $\mathbb{R}$ to $(x : \mathbb{R}) - \lfloor x \rfloor$. -/
theorem hasSum_radixDigit {b : ℕ} (hb : 2 ≤ b) (x : ℚ) :
    HasSum (fun k : ℕ ↦ (radixDigit b x k : ℝ) / (b : ℝ) ^ (k + 1))
      ((x : ℝ) - (⌊x⌋ : ℝ)) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hinv_nonneg : 0 ≤ (b : ℝ)⁻¹ := inv_nonneg.mpr hb_pos.le
  have hinv_lt : (b : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < b))
  have hnonneg : ∀ k : ℕ, 0 ≤ (radixDigit b x k : ℝ) / (b : ℝ) ^ (k + 1) :=
    fun k ↦ by positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  -- Step 1: Bound the tail remainder `radixRem b x N / b^N` by `(b⁻¹)^N → 0`.
  have hrem_tendsto : Filter.Tendsto (fun N : ℕ ↦ (radixRem b x N : ℝ) / (b : ℝ) ^ N)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt) (fun N ↦
        div_nonneg (Rat.cast_nonneg.mpr (radixRem_nonneg b x N)) (pow_nonneg hb_pos.le N))
      (fun N ↦ ?_)
    rw [inv_pow, div_eq_mul_inv]
    simpa only [Rat.cast_one, one_mul] using
      mul_le_mul_of_nonneg_right (Rat.cast_le.mpr (radixRem_lt_one b x N).le)
        (inv_nonneg.mpr (pow_nonneg hb_pos.le N))
  -- Step 2: Express partial sums via the finite telescoping identity and take limits.
  have hsum_eq :
      (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (radixDigit b x k : ℝ) / (b : ℝ) ^ (k + 1)) =
      fun N : ℕ ↦ ((x : ℝ) - (⌊x⌋ : ℝ)) - (radixRem b x N : ℝ) / (b : ℝ) ^ N := by
    ext N
    have hq := congrArg (fun q : ℚ ↦ (q : ℝ)) (eq_floor_add_sum_radixDigit_add_radixRem hb x N)
    push_cast at hq
    linarith
  rw [hsum_eq]
  simpa using Filter.Tendsto.sub tendsto_const_nhds hrem_tendsto

/-- For every $b \ge 2$ and $x \in \mathbb{Q}$, $(x : \mathbb{R}) = \lfloor x \rfloor +
\sum'_{k : \mathbb{N}} d_k(b, x) / b^{k+1}$ in $\mathbb{R}$. -/
theorem cast_eq_floor_add_tsum_radixDigit {b : ℕ} (hb : 2 ≤ b) (x : ℚ) :
    (x : ℝ) = (⌊x⌋ : ℝ) + ∑' k : ℕ, (radixDigit b x k : ℝ) / (b : ℝ) ^ (k + 1) := by
  rw [(hasSum_radixDigit hb x).tsum_eq]
  ring

/-- Shifted unconditional real series convergence: for every $s \in \mathbb{N}$,
$\sum_{j=0}^\infty d_{s+j}(b, x) / b^{j+1}$ converges unconditionally (`HasSum`) in $\mathbb{R}$
to $(r_s(b, x) : \mathbb{R})$. -/
theorem hasSum_radixDigit_shift {b : ℕ} (hb : 2 ≤ b) (x : ℚ) (s : ℕ) :
    HasSum (fun j : ℕ ↦ (radixDigit b x (s + j) : ℝ) / (b : ℝ) ^ (j + 1))
      (radixRem b x s : ℝ) := by
  have h := hasSum_radixDigit hb ((b : ℚ) ^ s * x)
  have hfunc : (fun j : ℕ ↦ (radixDigit b ((b : ℚ) ^ s * x) j : ℝ) / (b : ℝ) ^ (j + 1)) =
      fun j : ℕ ↦ (radixDigit b x (s + j) : ℝ) / (b : ℝ) ^ (j + 1) := by
    ext j
    rw [radixDigit_shift]
  have hval : (((b : ℚ) ^ s * x : ℚ) : ℝ) - (⌊(b : ℚ) ^ s * x⌋ : ℝ) = (radixRem b x s : ℝ) := by
    have hq : (b : ℚ) ^ s * x - (⌊(b : ℚ) ^ s * x⌋ : ℚ) = radixRem b x s := by
      rw [radixRem_eq_fract_pow_mul, Int.fract]
    have hr := congrArg (fun q : ℚ ↦ (q : ℝ)) hq
    rwa [Rat.cast_sub, Rat.cast_intCast] at hr
  rwa [hfunc, hval] at h

/-! ### Terminating Expansions, Periodicity, and $b$-Coprime Denominators -/

/-- Predicate that $x \in \mathbb{Q}$ has a terminating base-`b` radix expansion, i.e.,
$d_k(b, x) = 0$ for all sufficiently large $k \in \mathbb{N}$. -/
@[expose] def IsTerminatingRadix (b : ℕ) (x : ℚ) : Prop :=
  ∃ N : ℕ, ∀ k ≥ N, radixDigit b x k = 0

/-- Definitional equality for `Rat.IsTerminatingRadix`. -/
lemma isTerminatingRadix_def (b : ℕ) (x : ℚ) :
    IsTerminatingRadix b x = (∃ N : ℕ, ∀ k ≥ N, radixDigit b x k = 0) :=
  rfl

/-- Logical equivalence unfolding `Rat.IsTerminatingRadix`. -/
lemma isTerminatingRadix_iff {b : ℕ} {x : ℚ} :
    IsTerminatingRadix b x ↔ ∃ N : ℕ, ∀ k ≥ N, radixDigit b x k = 0 :=
  Iff.rfl

/-- Eventual digit periodicity $d_{k+T}(b, x) = d_k(b, x)$ for all $k \ge s$ holds if and only
if the remainders coincide at $s + T$ and $s$: $r_{s+T}(b, x) = r_s(b, x)$. -/
theorem forall_ge_radixDigit_add_eq_iff_radixRem_eq {b : ℕ} (hb : 2 ≤ b) (x : ℚ) (s T : ℕ) :
    (∀ k ≥ s, radixDigit b x (k + T) = radixDigit b x k) ↔
      radixRem b x (s + T) = radixRem b x s := by
  refine ⟨fun h ↦ ?_, fun h k hk ↦ ?_⟩
  · have h1 := hasSum_radixDigit_shift hb x (s + T)
    have h2 := hasSum_radixDigit_shift hb x s
    have hfn : (fun j : ℕ ↦ (radixDigit b x (s + T + j) : ℝ) / (b : ℝ) ^ (j + 1)) =
        fun j : ℕ ↦ (radixDigit b x (s + j) : ℝ) / (b : ℝ) ^ (j + 1) := by
      ext j
      rw [show s + T + j = (s + j) + T by omega, h (s + j) (by omega)]
    rw [hfn] at h1
    exact Rat.cast_injective (h1.unique h2)
  · have hrem : ∀ j : ℕ, radixRem b x (s + j + T) = radixRem b x (s + j) := by
      intro j
      induction j with
      | zero => simpa using h
      | succ j ih =>
        rw [show s + (j + 1) + T = (s + j + T) + 1 by omega,
          show s + (j + 1) = (s + j) + 1 by omega, radixRem_succ, radixRem_succ, ih]
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = s + j := ⟨k - s, by omega⟩
    simp only [radixDigit_def, hrem j]

/-- Remainder periodicity $r_{s+T}(b, x) = r_s(b, x)$ holds if and only if the reduced denominator
`x.den` divides $b^s (b^T - 1)$. -/
theorem radixRem_add_eq_iff_den_dvd {b : ℕ} (hb : 2 ≤ b) (x : ℚ) (s T : ℕ) :
    radixRem b x (s + T) = radixRem b x s ↔ x.den ∣ b ^ s * (b ^ T - 1) := by
  rw [radixRem_eq_fract_pow_mul, radixRem_eq_fract_pow_mul, Int.fract_eq_fract]
  have h1le : 1 ≤ b ^ T := Nat.one_le_pow T b (by omega)
  have hmul : (b : ℚ) ^ (s + T) * x - (b : ℚ) ^ s * x =
      x * (((b ^ s * (b ^ T - 1) : ℕ) : ℤ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one]
    push_cast
    ring
  rw [hmul, ← Rat.den_dvd_iff_exists_mul_intCast_eq, Int.natCast_dvd_natCast]

/-- For $b \ge 2$, $x \in \mathbb{Q}$ has a terminating base-`b` expansion if and only if
$r_N(b, x) = 0$ for some $N \in \mathbb{N}$. -/
theorem isTerminatingRadix_iff_exists_radixRem_eq_zero {b : ℕ} (hb : 2 ≤ b) (x : ℚ) :
    IsTerminatingRadix b x ↔ ∃ N : ℕ, radixRem b x N = 0 := by
  refine ⟨fun ⟨N, hN⟩ ↦ ⟨N, ?_⟩, fun ⟨N, hN⟩ ↦ ⟨N, fun k hk ↦ ?_⟩⟩
  · have hsum := hasSum_radixDigit_shift hb x N
    have hzero : (fun j : ℕ ↦ (radixDigit b x (N + j) : ℝ) / (b : ℝ) ^ (j + 1)) =
        fun _ ↦ 0 := by
      ext j
      simp [hN (N + j) (by omega)]
    rw [hzero] at hsum
    have h0 : HasSum (fun _ : ℕ ↦ (0 : ℝ)) ((0 : ℚ) : ℝ) := by
      simp [hasSum_zero]
    exact Rat.cast_injective (hsum.unique h0)
  · have hrem : ∀ j : ℕ, radixRem b x (N + j) = 0 := by
      intro j
      induction j with
      | zero => simpa using hN
      | succ j ih =>
        rw [← add_assoc, radixRem_succ, ih, mul_zero, Int.fract_zero]
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = N + j := ⟨k - N, by omega⟩
    simp [radixDigit_def, hrem j]

/-- For $b \ge 2$, $x \in \mathbb{Q}$ has a terminating base-`b` expansion if and only if
`x.den` divides $b^N$ for some $N \in \mathbb{N}$. -/
theorem isTerminatingRadix_iff_den_dvd_pow {b : ℕ} (hb : 2 ≤ b) (x : ℚ) :
    IsTerminatingRadix b x ↔ ∃ N : ℕ, x.den ∣ b ^ N := by
  rw [isTerminatingRadix_iff_exists_radixRem_eq_zero hb x]
  refine exists_congr fun N ↦ ?_
  rw [radixRem_eq_fract_pow_mul, Int.fract_eq_zero_iff]
  have hcast : (((b ^ N : ℕ) : ℤ) : ℚ) = (b : ℚ) ^ N := by push_cast; rfl
  have hdvd := Rat.den_dvd_iff_exists_mul_intCast_eq x ((b ^ N : ℕ) : ℤ)
  rw [Int.natCast_dvd_natCast, hcast] at hdvd
  rw [hdvd]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z, by linarith⟩, fun ⟨z, hz⟩ ↦ ⟨z, by linarith⟩⟩

/-- The $b$-coprime part $n^{(b)} = n / \prod_{p \mid b} p^{v_p(n)}$ of a natural number $n$. -/
@[expose] def radixCoprimePart (b n : ℕ) : ℕ :=
  n / ∏ p ∈ b.primeFactors, p ^ n.factorization p

/-- Definitional equality for `Rat.radixCoprimePart`. -/
lemma radixCoprimePart_def (b n : ℕ) :
    radixCoprimePart b n = n / ∏ p ∈ b.primeFactors, p ^ n.factorization p :=
  rfl

private def radixSmoothPart (b n : ℕ) : ℕ :=
  ∏ p ∈ b.primeFactors, p ^ n.factorization p

private lemma radixSmoothPart_pos (b n : ℕ) : 0 < radixSmoothPart b n :=
  Finset.prod_pos fun _ hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

private lemma radixSmoothPart_dvd (b n : ℕ) : radixSmoothPart b n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · have hsub : ∏ p ∈ b.primeFactors, p ^ n.factorization p =
        ∏ p ∈ b.primeFactors ∩ n.primeFactors, p ^ n.factorization p := by
      refine (Finset.prod_subset Finset.inter_subset_left fun p hp hnot ↦ ?_).symm
      have hnot_n : p ∉ n.primeFactors := fun hpn ↦ hnot (Finset.mem_inter.mpr ⟨hp, hpn⟩)
      rw [← Nat.support_factorization n] at hnot_n
      rw [Finsupp.notMem_support_iff.mp hnot_n, pow_zero]
    rw [radixSmoothPart, hsub]
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right

private lemma radixSmoothPart_mul_radixCoprimePart (b n : ℕ) :
    radixSmoothPart b n * radixCoprimePart b n = n :=
  Nat.mul_div_cancel' (radixSmoothPart_dvd b n)

private lemma radixSmoothPart_mul (b m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    radixSmoothPart b (m * n) = radixSmoothPart b m * radixSmoothPart b n := by
  simp only [radixSmoothPart, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Nat.factorization_mul hm hn, FunLike.coe_add, Pi.add_apply, pow_add]

/-- For every positive natural number $n > 0$, its $b$-coprime part `radixCoprimePart b n` is
strictly positive. -/
theorem radixCoprimePart_pos {b n : ℕ} (hn : 0 < n) : 0 < radixCoprimePart b n :=
  Nat.pos_of_mul_pos_left ((radixSmoothPart_mul_radixCoprimePart b n).symm ▸ hn)

/-- The $b$-coprime part `radixCoprimePart b n` divides $n$. -/
theorem radixCoprimePart_dvd (b n : ℕ) : radixCoprimePart b n ∣ n :=
  ⟨radixSmoothPart b n, (radixSmoothPart_mul_radixCoprimePart b n).symm.trans (mul_comm _ _)⟩

/-- For $b > 0$ and $n > 0$, `radixCoprimePart b n` is coprime to $b$. -/
theorem radixCoprimePart_coprime {b n : ℕ} (hb : 0 < b) (hn : 0 < n) :
    Nat.Coprime (radixCoprimePart b n) b := by
  by_contra hnot
  obtain ⟨p, hp, hpc, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hpmem : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpb, hb.ne'⟩
  have hc_pos : 0 < radixCoprimePart b n := radixCoprimePart_pos hn
  have hs_pos : 0 < radixSmoothPart b n := radixSmoothPart_pos b n
  have hvc : 1 ≤ (radixCoprimePart b n).factorization p :=
    hp.factorization_pos_of_dvd hc_pos.ne' hpc
  have hvs : n.factorization p ≤ (radixSmoothPart b n).factorization p :=
    (hp.pow_dvd_iff_le_factorization hs_pos.ne').mp
      (Finset.dvd_prod_of_mem (fun q ↦ q ^ n.factorization q) hpmem)
  have hvn : n.factorization p =
      (radixSmoothPart b n).factorization p + (radixCoprimePart b n).factorization p := by
    conv_lhs => rw [← radixSmoothPart_mul_radixCoprimePart b n]
    rw [Nat.factorization_mul hs_pos.ne' hc_pos.ne', FunLike.coe_add, Pi.add_apply]
  omega

/-- Every natural number $n$ divides $b^s \cdot \mathrm{radixCoprimePart}(b, n)$ for some
$s \in \mathbb{N}$. -/
theorem exists_dvd_pow_mul_radixCoprimePart (b n : ℕ) :
    ∃ s : ℕ, n ∣ b ^ s * radixCoprimePart b n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨0, ⟨0, by simp [radixCoprimePart]⟩⟩
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨0, by simp [radixCoprimePart]⟩
  have hs_pos : 0 < radixSmoothPart b n := radixSmoothPart_pos b n
  have hsub : (radixSmoothPart b n).primeFactors ⊆ b.primeFactors := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ radixSmoothPart b n := Nat.dvd_of_mem_primeFactors hq
    by_contra hnot
    have hcop : Nat.Coprime q (radixSmoothPart b n) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      have hne : q ≠ p := fun hqp ↦ hnot (hqp ▸ hp)
      exact ((Nat.coprime_primes hq_prime (Nat.prime_of_mem_primeFactors hp)).mpr hne).pow_right _
    exact hq_prime.not_dvd_one (hcop.dvd_of_dvd_mul_right (by simpa using hq_dvd))
  obtain ⟨s, hs⟩ := (Nat.exists_dvd_pow_iff hs_pos.ne' hb).mpr hsub
  refine ⟨s, ?_⟩
  conv_lhs => rw [← radixSmoothPart_mul_radixCoprimePart b n]
  exact mul_dvd_mul_right hs _

/-- Whenever $\gcd(n, b) = 1$, `radixCoprimePart b n = n`. -/
theorem radixCoprimePart_eq_self_of_coprime {b n : ℕ} (h : Nat.Coprime n b) :
    radixCoprimePart b n = n := by
  have hprod : ∏ p ∈ b.primeFactors, p ^ n.factorization p = 1 := by
    refine Finset.prod_eq_one fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpb : p ∣ b := Nat.dvd_of_mem_primeFactors hp
    have hnot : ¬ p ∣ n := fun hpn ↦ by
      have hdvd1 : p ∣ Nat.gcd n b := Nat.dvd_gcd hpn hpb
      rw [h.gcd_eq_one] at hdvd1
      exact hp_prime.not_dvd_one hdvd1
    rw [Nat.factorization_eq_zero_of_not_dvd hnot, pow_zero]
  rw [radixCoprimePart_def, hprod, Nat.div_one]

/-- For $b > 0$ and $n > 0$, `radixCoprimePart b n = 1` if and only if $n \mid b^s$ for some
$s \in \mathbb{N}$. -/
theorem radixCoprimePart_eq_one_iff_exists_dvd_pow {b n : ℕ} (hb : 0 < b) (hn : 0 < n) :
    radixCoprimePart b n = 1 ↔ ∃ s : ℕ, n ∣ b ^ s := by
  refine ⟨fun h1 ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
  · obtain ⟨s, hs⟩ := exists_dvd_pow_mul_radixCoprimePart b n
    rw [h1, mul_one] at hs
    exact ⟨s, hs⟩
  · have hdvd : radixCoprimePart b n ∣ b ^ s := (radixCoprimePart_dvd b n).trans hs
    have hcop : Nat.Coprime (radixCoprimePart b n) (b ^ s) :=
      (radixCoprimePart_coprime hb hn).pow_right s
    exact Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_right (by simpa using hdvd))

/-- Multiplicativity of the $b$-coprime part:
`radixCoprimePart b (m * n) = radixCoprimePart b m * radixCoprimePart b n`. -/
theorem radixCoprimePart_mul (b m n : ℕ) :
    radixCoprimePart b (m * n) = radixCoprimePart b m * radixCoprimePart b n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [radixCoprimePart]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [radixCoprimePart]
  have hprod : radixSmoothPart b (m * n) * radixCoprimePart b (m * n) =
      radixSmoothPart b (m * n) * (radixCoprimePart b m * radixCoprimePart b n) := by
    rw [radixSmoothPart_mul_radixCoprimePart, radixSmoothPart_mul b m n hm hn]
    calc
      m * n = (radixSmoothPart b m * radixCoprimePart b m) *
          (radixSmoothPart b n * radixCoprimePart b n) := by
        rw [radixSmoothPart_mul_radixCoprimePart, radixSmoothPart_mul_radixCoprimePart]
      _ = radixSmoothPart b m * radixSmoothPart b n *
          (radixCoprimePart b m * radixCoprimePart b n) := by ring
  exact Nat.eq_of_mul_eq_mul_left (radixSmoothPart_pos b (m * n)) hprod

/-- For $b \ge 2$, $x \in \mathbb{Q}$ has a terminating base-`b` expansion if and only if
`radixCoprimePart b x.den = 1`. -/
theorem isTerminatingRadix_iff_radixCoprimePart_eq_one {b : ℕ} (hb : 2 ≤ b) (x : ℚ) :
    IsTerminatingRadix b x ↔ radixCoprimePart b x.den = 1 :=
  (isTerminatingRadix_iff_den_dvd_pow hb x).trans
    (radixCoprimePart_eq_one_iff_exists_dvd_pow (by omega) x.pos).symm

/-! ### Period Set, Repeating Cycle Length, and Multiplicative Order -/

/-- The set $\mathcal{P}_b(x)$ of positive eventual periods $T \ge 1$ of the base-`b` digit
sequence of $x \in \mathbb{Q}$. -/
@[expose] def radixPeriodSet (b : ℕ) (x : ℚ) : Set ℕ :=
  { T : ℕ | 0 < T ∧ ∃ s : ℕ, ∀ k ≥ s, radixDigit b x (k + T) = radixDigit b x k }

/-- Definitional equality for `Rat.radixPeriodSet`. -/
lemma radixPeriodSet_def (b : ℕ) (x : ℚ) :
    radixPeriodSet b x =
      { T : ℕ | 0 < T ∧ ∃ s : ℕ, ∀ k ≥ s, radixDigit b x (k + T) = radixDigit b x k } :=
  rfl

/-- Membership characterization for `Rat.radixPeriodSet`. -/
@[simp, grind =]
lemma mem_radixPeriodSet_iff {b : ℕ} {x : ℚ} {T : ℕ} :
    T ∈ radixPeriodSet b x ↔
      0 < T ∧ ∃ s : ℕ, ∀ k ≥ s, radixDigit b x (k + T) = radixDigit b x k :=
  Iff.rfl

/-- For every $b \ge 2$, $x \in \mathbb{Q}$, and $T > 0$, one has $T \in \mathcal{P}_b(x)$ if and
only if $\mathrm{ord}_{\mathrm{den}(x)^{(b)}}(b) \mid T$. -/
theorem mem_radixPeriodSet_iff_orderOf_dvd {b : ℕ} (hb : 2 ≤ b) (x : ℚ) {T : ℕ}
    (hT : 0 < T) :
    T ∈ radixPeriodSet b x ↔
      orderOf (b : ZMod (radixCoprimePart b x.den)) ∣ T := by
  have hb0 : 0 < b := by omega
  have hcop : Nat.Coprime (radixCoprimePart b x.den) b :=
    radixCoprimePart_coprime hb0 x.pos
  rw [mem_radixPeriodSet_iff, and_iff_right hT]
  simp only [forall_ge_radixDigit_add_eq_iff_radixRem_eq hb x, radixRem_add_eq_iff_den_dvd hb x]
  have hdvd_iff : (∃ s : ℕ, x.den ∣ b ^ s * (b ^ T - 1)) ↔
      radixCoprimePart b x.den ∣ b ^ T - 1 := by
    refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun h ↦ ?_⟩
    · exact (hcop.pow_right s).dvd_of_dvd_mul_left ((radixCoprimePart_dvd b x.den).trans hs)
    · obtain ⟨s, hs⟩ := exists_dvd_pow_mul_radixCoprimePart b x.den
      exact ⟨s, hs.trans (mul_dvd_mul_left (b ^ s) h)⟩
  exact hdvd_iff.trans (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd hb0 T)

private lemma orderOf_radixCoprimePart_mem_radixPeriodSet {b : ℕ} (hb : 2 ≤ b) (x : ℚ) :
    orderOf (b : ZMod (radixCoprimePart b x.den)) ∈ radixPeriodSet b x := by
  have hcop : Nat.Coprime b (radixCoprimePart b x.den) :=
    (radixCoprimePart_coprime (by omega) x.pos).symm
  have ho_pos : 0 < orderOf (b : ZMod (radixCoprimePart b x.den)) := by
    rw [← ZMod.coe_unitOfCoprime b hcop, orderOf_units]
    exact orderOf_pos (ZMod.unitOfCoprime b hcop)
  exact (mem_radixPeriodSet_iff_orderOf_dvd hb x ho_pos).mpr dvd_rfl

/-- For every $b \ge 2$ and $x \in \mathbb{Q}$, the period set `radixPeriodSet b x` is nonempty. -/
theorem radixPeriodSet_nonempty {b : ℕ} (hb : 2 ≤ b) (x : ℚ) :
    (radixPeriodSet b x).Nonempty :=
  ⟨_, orderOf_radixCoprimePart_mem_radixPeriodSet hb x⟩

/-- The repeating base-`b` cycle length $l_b(x)$ of $x \in \mathbb{Q}$, equal to $1$ if $x$
terminates in base $b$ and $\min \mathcal{P}_b(x)$ otherwise. -/
@[expose] noncomputable def repeatingCycleLen (b : ℕ) (x : ℚ) : ℕ :=
  @ite ℕ (IsTerminatingRadix b x) (Classical.propDecidable _) 1 (sInf (radixPeriodSet b x))

/-- Definitional equality for `Rat.repeatingCycleLen`. -/
lemma repeatingCycleLen_def (b : ℕ) (x : ℚ) :
    repeatingCycleLen b x =
      @ite ℕ (IsTerminatingRadix b x) (Classical.propDecidable _) 1 (sInf (radixPeriodSet b x)) :=
  rfl

/-- For a terminating base-`b` expansion, `repeatingCycleLen b x = 1`. -/
@[simp, grind =]
lemma repeatingCycleLen_of_isTerminatingRadix {b : ℕ} {x : ℚ}
    (hx : IsTerminatingRadix b x) :
    repeatingCycleLen b x = 1 :=
  ite_eq_left hx

/-- For a non-terminating base-`b` expansion,
`repeatingCycleLen b x = sInf (radixPeriodSet b x)`. -/
lemma repeatingCycleLen_of_not_isTerminatingRadix {b : ℕ} {x : ℚ}
    (hx : ¬ IsTerminatingRadix b x) :
    repeatingCycleLen b x = sInf (radixPeriodSet b x) :=
  ite_eq_right hx

/-- Every integer has repeating base-`b` cycle length $1$. -/
@[simp, grind =]
theorem repeatingCycleLen_intCast (b : ℕ) (n : ℤ) :
    repeatingCycleLen b (n : ℚ) = 1 :=
  repeatingCycleLen_of_isTerminatingRadix ⟨0, fun k _ ↦ radixDigit_intCast b n k⟩

/-- Every natural number has repeating base-`b` cycle length $1$. -/
@[simp, grind =]
theorem repeatingCycleLen_natCast (b n : ℕ) :
    repeatingCycleLen b (n : ℚ) = 1 := by
  simpa using repeatingCycleLen_intCast b (n : ℤ)

/-- For every $b \ge 2$ and $x \in \mathbb{Q}$, the repeating cycle length
`repeatingCycleLen b x` is strictly positive. -/
theorem repeatingCycleLen_pos {b : ℕ} (hb : 2 ≤ b) (x : ℚ) :
    0 < repeatingCycleLen b x := by
  by_cases hx : IsTerminatingRadix b x
  · rw [repeatingCycleLen_of_isTerminatingRadix hx]
    exact Nat.one_pos
  · rw [repeatingCycleLen_of_not_isTerminatingRadix hx]
    exact (Nat.sInf_mem (radixPeriodSet_nonempty hb x)).1

/-- For every $b \ge 2$ and $x \in \mathbb{Q}$, `repeatingCycleLen b x` belongs to
`radixPeriodSet b x`. -/
theorem repeatingCycleLen_mem_radixPeriodSet {b : ℕ} (hb : 2 ≤ b) (x : ℚ) :
    repeatingCycleLen b x ∈ radixPeriodSet b x := by
  by_cases hx : IsTerminatingRadix b x
  · rw [repeatingCycleLen_of_isTerminatingRadix hx]
    rcases hx with ⟨N, hN⟩
    exact ⟨Nat.one_pos, N, fun k hk ↦ by rw [hN (k + 1) (by omega), hN k hk]⟩
  · rw [repeatingCycleLen_of_not_isTerminatingRadix hx]
    exact Nat.sInf_mem (radixPeriodSet_nonempty hb x)

/-- For every $b \ge 2$ and $x \in \mathbb{Q}$, `repeatingCycleLen b x` divides every period
$T \in \mathcal{P}_b(x)$. -/
theorem repeatingCycleLen_dvd_of_mem_radixPeriodSet {b : ℕ} (hb : 2 ≤ b) (x : ℚ) {T : ℕ}
    (hT : T ∈ radixPeriodSet b x) :
    repeatingCycleLen b x ∣ T := by
  by_cases hx : IsTerminatingRadix b x
  · rw [repeatingCycleLen_of_isTerminatingRadix hx]
    exact one_dvd T
  · have hsInf_eq : sInf (radixPeriodSet b x) =
        orderOf (b : ZMod (radixCoprimePart b x.den)) :=
      le_antisymm (Nat.sInf_le (orderOf_radixCoprimePart_mem_radixPeriodSet hb x))
        (le_csInf (radixPeriodSet_nonempty hb x) fun U hU ↦
          Nat.le_of_dvd hU.1 ((mem_radixPeriodSet_iff_orderOf_dvd hb x hU.1).mp hU))
    rw [repeatingCycleLen_of_not_isTerminatingRadix hx, hsInf_eq]
    exact (mem_radixPeriodSet_iff_orderOf_dvd hb x hT.1).mp hT

/-- For every $b \ge 2$ and $x \in \mathbb{Q}$, the repeating cycle length equals the
multiplicative order of $b$ modulo `radixCoprimePart b x.den`:
$l_b(x) = \mathrm{ord}_{\mathrm{den}(x)^{(b)}}(b)$. -/
theorem repeatingCycleLen_eq_orderOf {b : ℕ} (hb : 2 ≤ b) (x : ℚ) :
    repeatingCycleLen b x = orderOf (b : ZMod (radixCoprimePart b x.den)) :=
  dvd_antisymm
    (repeatingCycleLen_dvd_of_mem_radixPeriodSet hb x
      (orderOf_radixCoprimePart_mem_radixPeriodSet hb x))
    ((mem_radixPeriodSet_iff_orderOf_dvd hb x (repeatingCycleLen_pos hb x)).mp
      (repeatingCycleLen_mem_radixPeriodSet hb x))

private lemma one_div_natCast_den_of_pos {n : ℕ} (hn : 0 < n) :
    ((1 : ℚ) / (n : ℚ)).den = n := by
  rw [one_div, Rat.inv_natCast_den_of_pos hn]

/-- For $b \ge 2$, $p > 0$, and $\gcd(p, b) = 1$, the repeating cycle length of $1 / p$ in
base $b$ is $\mathrm{ord}_p(b)$. -/
theorem repeatingCycleLen_one_div_of_coprime {b p : ℕ} (hb : 2 ≤ b) (hp : 0 < p)
    (hpb : Nat.Coprime p b) :
    repeatingCycleLen b (1 / (p : ℚ)) = orderOf (b : ZMod p) := by
  rw [repeatingCycleLen_eq_orderOf hb, one_div_natCast_den_of_pos hp,
    radixCoprimePart_eq_self_of_coprime hpb]

/-- For $b \ge 2$, $p > 0$, and $\gcd(q, p) = 1$, $l_b(q / p) = l_b(1 / p)$. -/
theorem repeatingCycleLen_div_eq_of_coprime {b q p : ℕ} (hb : 2 ≤ b) (hp : 0 < p)
    (hqp : Nat.Coprime q p) :
    repeatingCycleLen b ((q : ℚ) / (p : ℚ)) = repeatingCycleLen b (1 / (p : ℚ)) := by
  have hden1 : ((q : ℚ) / (p : ℚ)).den = p := by
    have h := Rat.den_div_eq_of_coprime (a := (q : ℤ)) (b := (p : ℤ)) (by exact_mod_cast hp)
      (by simpa using hqp)
    simpa using h
  rw [repeatingCycleLen_eq_orderOf hb, repeatingCycleLen_eq_orderOf hb, hden1,
    one_div_natCast_den_of_pos hp]

/-- For $b \ge 2$ and coprime $m, n > 0$,
$l_b(1 / (m n)) = \mathrm{lcm}(l_b(1 / m), l_b(1 / n))$. -/
theorem repeatingCycleLen_one_div_mul_of_coprime {b m n : ℕ} (hb : 2 ≤ b) (hm : 0 < m)
    (hn : 0 < n) (hmn : Nat.Coprime m n) :
    repeatingCycleLen b (1 / ((m * n : ℕ) : ℚ)) =
      Nat.lcm (repeatingCycleLen b (1 / (m : ℚ))) (repeatingCycleLen b (1 / (n : ℚ))) := by
  have hb0 : 0 < b := by omega
  rw [repeatingCycleLen_eq_orderOf hb, repeatingCycleLen_eq_orderOf hb,
    repeatingCycleLen_eq_orderOf hb, one_div_natCast_den_of_pos (Nat.mul_pos hm hn),
    one_div_natCast_den_of_pos hm, one_div_natCast_den_of_pos hn, radixCoprimePart_mul]
  set u := radixCoprimePart b m
  set v := radixCoprimePart b n
  have huv : Nat.Coprime u v :=
    (hmn.coprime_dvd_left (radixCoprimePart_dvd b m)).coprime_dvd_right
      (radixCoprimePart_dvd b n)
  refine dvd_antisymm ?_ (Nat.lcm_dvd ?_ ?_)
  · rw [← ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd hb0]
    refine huv.mul_dvd_of_dvd_of_dvd ?_ ?_
    · rw [ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd hb0]
      exact Nat.dvd_lcm_left _ _
    · rw [ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd hb0]
      exact Nat.dvd_lcm_right _ _
  · exact ZMod.orderOf_natCast_dvd_orderOf_natCast (dvd_mul_right u v) b
  · exact ZMod.orderOf_natCast_dvd_orderOf_natCast (dvd_mul_left v u) b

/-- For $b \ge 2$ and $m \mid n$ with $n > 0$, $l_b(1 / m) \mid l_b(1 / n)$. -/
theorem repeatingCycleLen_one_div_dvd_of_dvd {b m n : ℕ} (hb : 2 ≤ b) (hn : 0 < n)
    (hmn : m ∣ n) :
    repeatingCycleLen b (1 / (m : ℚ)) ∣ repeatingCycleLen b (1 / (n : ℚ)) := by
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmn hn
  obtain ⟨k, rfl⟩ := hmn
  rw [repeatingCycleLen_eq_orderOf hb, repeatingCycleLen_eq_orderOf hb,
    one_div_natCast_den_of_pos hm, one_div_natCast_den_of_pos hn, radixCoprimePart_mul]
  exact ZMod.orderOf_natCast_dvd_orderOf_natCast
    (dvd_mul_right (radixCoprimePart b m) (radixCoprimePart b k)) b

/-- For $b \ge 2$, if $p \mid b^N$, then $1 / p$ has a terminating base-`b` expansion. -/
theorem isTerminatingRadix_one_div_of_dvd_pow {b p N : ℕ} (hb : 2 ≤ b) (hdvd : p ∣ b ^ N) :
    IsTerminatingRadix b (1 / (p : ℚ)) := by
  have hp : 0 < p := Nat.pos_of_dvd_of_pos hdvd (pow_pos (by omega) N)
  rw [isTerminatingRadix_iff_den_dvd_pow hb, one_div_natCast_den_of_pos hp]
  exact ⟨N, hdvd⟩

/-! ### Preperiod, Repetend, and the Rational Repetend Identity -/

/-- The base-`b` preperiod $s_b(x)$ of $x \in \mathbb{Q}$, defined as the least index $s$ from
which the base-`b` digit sequence of $x$ is periodic with period `repeatingCycleLen b x`. -/
@[expose] noncomputable def radixPreperiod (b : ℕ) (x : ℚ) : ℕ :=
  sInf { s : ℕ | ∀ k ≥ s, radixDigit b x (k + repeatingCycleLen b x) = radixDigit b x k }

/-- Definitional equality for `Rat.radixPreperiod`. -/
lemma radixPreperiod_def (b : ℕ) (x : ℚ) :
    radixPreperiod b x =
      sInf { s : ℕ | ∀ k ≥ s, radixDigit b x (k + repeatingCycleLen b x) = radixDigit b x k } :=
  rfl

/-- From index `radixPreperiod b x` onward, the base-`b` digits of $x$ repeat with period
`repeatingCycleLen b x`. -/
theorem forall_ge_radixDigit_add_repeatingCycleLen_eq {b : ℕ} (hb : 2 ≤ b) (x : ℚ) :
    ∀ k ≥ radixPreperiod b x,
      radixDigit b x (k + repeatingCycleLen b x) = radixDigit b x k := by
  have hne : { s : ℕ | ∀ k ≥ s,
      radixDigit b x (k + repeatingCycleLen b x) = radixDigit b x k }.Nonempty :=
    (mem_radixPeriodSet_iff.mp (repeatingCycleLen_mem_radixPeriodSet hb x)).2
  exact Nat.sInf_mem hne

/-- For $b \ge 2$, $p \ge 2$, and $\gcd(p, b) = 1$, the unit fraction $1 / p$ has preperiod
$s_b(1 / p) = 0$. -/
theorem radixPreperiod_one_div_eq_zero_of_coprime {b p : ℕ} (hb : 2 ≤ b) (hp : 2 ≤ p)
    (hpb : Nat.Coprime p b) :
    radixPreperiod b (1 / (p : ℚ)) = 0 := by
  have hp_pos : 0 < p := by omega
  have hb_pos : 0 < b := by omega
  set x : ℚ := 1 / (p : ℚ)
  set T : ℕ := repeatingCycleLen b x
  have hT_eq : T = orderOf (b : ZMod p) := repeatingCycleLen_one_div_of_coprime hb hp_pos hpb
  have hp_dvd : p ∣ b ^ T - 1 :=
    (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd hb_pos T).mpr (hT_eq ▸ dvd_rfl)
  have hden_dvd : x.den ∣ b ^ 0 * (b ^ T - 1) := by
    have hden : x.den = p := one_div_natCast_den_of_pos hp_pos
    simpa [hden] using hp_dvd
  have hper : ∀ k ≥ 0, radixDigit b x (k + T) = radixDigit b x k :=
    (forall_ge_radixDigit_add_eq_iff_radixRem_eq hb x 0 T).mpr
      ((radixRem_add_eq_iff_den_dvd hb x 0 T).mpr hden_dvd)
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le hper)

/-- The base-`b` repetend $c_b(x)$ of $x \in \mathbb{Q}$, defined as the base-`b` integer value of
the repeating block of length `repeatingCycleLen b x` starting at `radixPreperiod b x`. -/
@[expose] noncomputable def repetend (b : ℕ) (x : ℚ) : ℕ :=
  ∑ j ∈ Finset.range (repeatingCycleLen b x),
    radixDigit b x (radixPreperiod b x + j) * b ^ (repeatingCycleLen b x - 1 - j)

/-- Definitional equality for `Rat.repetend`. -/
lemma repetend_def (b : ℕ) (x : ℚ) :
    repetend b x =
      ∑ j ∈ Finset.range (repeatingCycleLen b x),
        radixDigit b x (radixPreperiod b x + j) * b ^ (repeatingCycleLen b x - 1 - j) :=
  rfl

/-- Every integer has base-`b` repetend $0$. -/
@[simp, grind =]
theorem repetend_intCast (b : ℕ) (n : ℤ) : repetend b (n : ℚ) = 0 := by
  simp [repetend_def]

/-- Every natural number has base-`b` repetend $0$. -/
@[simp, grind =]
theorem repetend_natCast (b n : ℕ) : repetend b (n : ℚ) = 0 := by
  simpa using repetend_intCast b (n : ℤ)

/-- Every rational number with a terminating base-`b` expansion has repetend $c_b(x) = 0$. -/
theorem repetend_eq_zero_of_isTerminatingRadix {b : ℕ} {x : ℚ} (hx : IsTerminatingRadix b x) :
    repetend b x = 0 := by
  have hT : repeatingCycleLen b x = 1 := repeatingCycleLen_of_isTerminatingRadix hx
  rcases hx with ⟨N, hN⟩
  have hne : { s : ℕ | ∀ k ≥ s,
      radixDigit b x (k + repeatingCycleLen b x) = radixDigit b x k }.Nonempty :=
    ⟨N, fun k hk ↦ by rw [hN (k + repeatingCycleLen b x) (by omega), hN k hk]⟩
  have hmem : ∀ k ≥ radixPreperiod b x,
      radixDigit b x (k + repeatingCycleLen b x) = radixDigit b x k := Nat.sInf_mem hne
  have hper : ∀ k ≥ radixPreperiod b x, radixDigit b x (k + 1) = radixDigit b x k := by
    simpa only [hT] using hmem
  have hconst : ∀ m : ℕ, radixDigit b x (radixPreperiod b x + m) =
      radixDigit b x (radixPreperiod b x) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, hper (radixPreperiod b x + m) (by omega), ih]
  have hzero_digit : radixDigit b x (radixPreperiod b x) = 0 := by
    rcases le_total (radixPreperiod b x) N with hle | hle
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, radixPreperiod b x + m = N := ⟨N - radixPreperiod b x, by omega⟩
      rw [← hconst m, hm]
      exact hN N le_rfl
    · exact hN (radixPreperiod b x) hle
  simp [repetend_def, hT, hzero_digit]

/-- Exact rational repetend identity: with $s = s_b(x)$ and $T = l_b(x)$,
$b^s x = \lfloor b^s x \rfloor + c_b(x) / (b^T - 1)$ in $\mathbb{Q}$. -/
theorem pow_mul_eq_floor_add_repetend_div {b : ℕ} (hb : 2 ≤ b) (x : ℚ) :
    (b : ℚ) ^ radixPreperiod b x * x =
      (⌊(b : ℚ) ^ radixPreperiod b x * x⌋ : ℚ) +
        (repetend b x : ℚ) / ((b : ℚ) ^ repeatingCycleLen b x - 1) := by
  set s := radixPreperiod b x
  set T := repeatingCycleLen b x
  have hT_pos : 0 < T := repeatingCycleLen_pos hb x
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbT_ne : (b : ℚ) ^ T ≠ 0 := pow_ne_zero T hb_ne
  have hbT_gt_one : (1 : ℚ) < (b : ℚ) ^ T := by
    have hnat : 1 < b ^ T := Nat.one_lt_pow hT_pos.ne' (by omega)
    exact_mod_cast hnat
  have hbT_sub_ne : (b : ℚ) ^ T - 1 ≠ 0 := sub_ne_zero.mpr hbT_gt_one.ne'
  -- Step 1: Identify the shifted telescoping sum with `repetend b x / b^T`.
  have hrem_eq : radixRem b x (s + T) = radixRem b x s :=
    (forall_ge_radixDigit_add_eq_iff_radixRem_eq hb x s T).mp
      (forall_ge_radixDigit_add_repeatingCycleLen_eq hb x)
  have htele := eq_floor_add_sum_radixDigit_add_radixRem hb ((b : ℚ) ^ s * x) T
  have hsum_eq :
      (∑ j ∈ Finset.range T, (radixDigit b ((b : ℚ) ^ s * x) j : ℚ) / (b : ℚ) ^ (j + 1)) =
        (repetend b x : ℚ) / (b : ℚ) ^ T := by
    rw [repetend_def, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < T := Finset.mem_range.mp hj
    have hexp : (T - 1 - j) + (j + 1) = T := by omega
    rw [radixDigit_shift, Nat.cast_mul, Nat.cast_pow, ← div_eq_mul_inv, mul_div_assoc,
      div_eq_mul_inv (radixDigit b x (s + j) : ℚ)]
    change (radixDigit b x (s + j) : ℚ) * ((b : ℚ) ^ (j + 1))⁻¹ =
      (radixDigit b x (s + j) : ℚ) * ((b : ℚ) ^ (T - 1 - j) / (b : ℚ) ^ T)
    congr 1
    rw [← one_div, div_eq_div_iff (pow_ne_zero (j + 1) hb_ne) hbT_ne, one_mul, ← pow_add, hexp]
  -- Step 2: Solve the periodic remainder equation `(b^T - 1) * r_s = c_b(x)` in `ℚ`.
  have hrem_shift : radixRem b ((b : ℚ) ^ s * x) T = radixRem b x s := by
    rw [radixRem_shift, hrem_eq]
  have hfrac : (b : ℚ) ^ s * x - (⌊(b : ℚ) ^ s * x⌋ : ℚ) = radixRem b x s := by
    rw [radixRem_eq_fract_pow_mul, Int.fract]
  rw [hsum_eq, hrem_shift] at htele
  have hrel : radixRem b x s * ((b : ℚ) ^ T - 1) = (repetend b x : ℚ) := by
    have hmul := congrArg (fun q : ℚ ↦ q * (b : ℚ) ^ T) (show radixRem b x s =
        (repetend b x : ℚ) / (b : ℚ) ^ T + radixRem b x s / (b : ℚ) ^ T by linarith)
    rw [add_mul, div_mul_cancel₀ _ hbT_ne, div_mul_cancel₀ _ hbT_ne] at hmul
    linarith
  have hrem_div : radixRem b x s = (repetend b x : ℚ) / ((b : ℚ) ^ T - 1) :=
    (eq_div_iff hbT_sub_ne).mpr hrel
  linarith

/-- For $b \ge 2$, $p \ge 2$, and $\gcd(p, b) = 1$,
$1 / p = c_b(1 / p) / (b^{l_b(1 / p)} - 1)$ in $\mathbb{Q}$. -/
theorem one_div_eq_repetend_div_of_coprime {b p : ℕ} (hb : 2 ≤ b) (hp : 2 ≤ p)
    (hpb : Nat.Coprime p b) :
    (1 : ℚ) / (p : ℚ) =
      (repetend b (1 / (p : ℚ)) : ℚ) /
        ((b : ℚ) ^ repeatingCycleLen b (1 / (p : ℚ)) - 1) := by
  have hs : radixPreperiod b (1 / (p : ℚ)) = 0 :=
    radixPreperiod_one_div_eq_zero_of_coprime hb hp hpb
  have hid := pow_mul_eq_floor_add_repetend_div hb (1 / (p : ℚ))
  rw [hs, pow_zero, one_mul] at hid
  have hfloor : ⌊(1 : ℚ) / (p : ℚ)⌋ = 0 := by
    refine Int.floor_eq_zero_iff.mpr ⟨by positivity, ?_⟩
    rw [div_lt_one (by exact_mod_cast (by omega : 0 < p))]
    exact_mod_cast (by omega : 1 < p)
  rw [hfloor, Int.cast_zero, zero_add] at hid
  exact hid

/-- For $b \ge 2$, $p \ge 2$, and $\gcd(p, b) = 1$,
$p \cdot c_b(1 / p) = b^{l_b(1 / p)} - 1$ in $\mathbb{N}$. -/
theorem mul_repetend_one_div_eq_of_coprime {b p : ℕ} (hb : 2 ≤ b) (hp : 2 ≤ p)
    (hpb : Nat.Coprime p b) :
    p * repetend b (1 / (p : ℚ)) = b ^ repeatingCycleLen b (1 / (p : ℚ)) - 1 := by
  have hq := one_div_eq_repetend_div_of_coprime hb hp hpb
  set T := repeatingCycleLen b (1 / (p : ℚ))
  have hT_pos : 0 < T := repeatingCycleLen_pos hb (1 / (p : ℚ))
  have h1le : 1 ≤ b ^ T := Nat.one_le_pow T b (by omega)
  have hbT_sub_ne : ((b ^ T - 1 : ℕ) : ℚ) ≠ 0 := by
    have h1lt : 1 < b ^ T := Nat.one_lt_pow hT_pos.ne' (by omega)
    exact Nat.cast_ne_zero.mpr (by omega)
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq' : (1 : ℚ) / (p : ℚ) = (repetend b (1 / (p : ℚ)) : ℚ) / ((b ^ T - 1 : ℕ) : ℚ) := by
    simpa [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one] using hq
  rw [div_eq_div_iff hp_ne hbT_sub_ne, one_mul, mul_comm] at hq'
  have hcast : ((p * repetend b (1 / (p : ℚ)) : ℕ) : ℚ) = ((b ^ T - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_mul]
    exact hq'.symm
  exact Nat.cast_injective hcast

/-- For $b \ge 2$, $p \ge 2$, and $\gcd(p, b) = 1$,
$c_b(1 / p) = (b^{l_b(1 / p)} - 1) / p$ in $\mathbb{N}$. -/
theorem repetend_one_div_eq_div_of_coprime {b p : ℕ} (hb : 2 ≤ b) (hp : 2 ≤ p)
    (hpb : Nat.Coprime p b) :
    repetend b (1 / (p : ℚ)) = (b ^ repeatingCycleLen b (1 / (p : ℚ)) - 1) / p :=
  Nat.eq_div_of_mul_eq_right (by omega) (mul_repetend_one_div_eq_of_coprime hb hp hpb)

/-- For $b \ge 2$, $p \ge 2$, and $\gcd(p, b) = 1$, the repetend $c_b(1 / p)$ is strictly
positive. -/
theorem repetend_one_div_pos_of_coprime {b p : ℕ} (hb : 2 ≤ b) (hp : 2 ≤ p)
    (hpb : Nat.Coprime p b) :
    0 < repetend b (1 / (p : ℚ)) := by
  have hT_pos : 0 < repeatingCycleLen b (1 / (p : ℚ)) :=
    repeatingCycleLen_pos hb (1 / (p : ℚ))
  have hsub_pos : 0 < b ^ repeatingCycleLen b (1 / (p : ℚ)) - 1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow hT_pos.ne' (by omega))
  rw [← mul_repetend_one_div_eq_of_coprime hb hp hpb] at hsub_pos
  exact Nat.pos_of_mul_pos_left hsub_pos

/-! ### Concrete Base-10 Witnesses -/

/-- The decimal repeating cycle length of $1 / 7$ is $6$. -/
theorem repeatingCycleLen_ten_one_div_seven :
    repeatingCycleLen 10 (1 / 7 : ℚ) = 6 := by
  rw [show (1 / 7 : ℚ) = (1 : ℚ) / (7 : ℕ) by norm_num,
    repeatingCycleLen_one_div_of_coprime (by decide) (by decide) (by decide),
    orderOf_eq_iff (by decide)]
  decide

/-- The decimal repetend of $1 / 7$ is $142857$. -/
theorem repetend_ten_one_div_seven :
    repetend 10 (1 / 7 : ℚ) = 142857 := by
  have hdiv := repetend_one_div_eq_div_of_coprime (b := 10) (p := 7)
    (by decide) (by decide) (by decide)
  have harg : (1 : ℚ) / ((7 : ℕ) : ℚ) = (1 / 7 : ℚ) := by norm_num
  rw [harg, repeatingCycleLen_ten_one_div_seven] at hdiv
  rw [hdiv]
  decide

private lemma isTerminatingRadix_ten_one_div_two :
    IsTerminatingRadix 10 (1 / 2 : ℚ) := by
  have hterm := isTerminatingRadix_one_div_of_dvd_pow (b := 10) (p := 2) (N := 1)
    (by decide) (by decide)
  have harg : (1 : ℚ) / ((2 : ℕ) : ℚ) = (1 / 2 : ℚ) := by norm_num
  rwa [harg] at hterm

/-- The decimal repeating cycle length of $1 / 2$ is $1$ (terminating). -/
theorem repeatingCycleLen_ten_one_div_two :
    repeatingCycleLen 10 (1 / 2 : ℚ) = 1 :=
  repeatingCycleLen_of_isTerminatingRadix isTerminatingRadix_ten_one_div_two

/-- The decimal repetend of $1 / 2$ is $0$ (terminating). -/
theorem repetend_ten_one_div_two :
    repetend 10 (1 / 2 : ℚ) = 0 :=
  repetend_eq_zero_of_isTerminatingRadix isTerminatingRadix_ten_one_div_two

/-- Negative witness: $1 / 7$ does not have a terminating decimal expansion. -/
theorem not_isTerminatingRadix_ten_one_div_seven :
    ¬ IsTerminatingRadix 10 (1 / 7 : ℚ) := by
  rw [isTerminatingRadix_iff_den_dvd_pow (by decide)]
  rintro ⟨N, hdvd⟩
  have hden : (1 / 7 : ℚ).den = 7 := by norm_num
  rw [hden] at hdvd
  have h7 : 7 ∣ 10 := Nat.Prime.dvd_of_dvd_pow (by decide) hdvd
  exact absurd h7 (by decide)

end Rat

end
