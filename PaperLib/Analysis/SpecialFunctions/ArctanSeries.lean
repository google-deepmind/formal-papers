/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Milgram's Arctangent Power Series, Boundary Convergence, and Odd-Harmonic Expansions

This module develops Milgram's power-series representation for integer powers of the arctangent
function, the recursive Milgram constants `Real.milgramConst`, alternating summation-by-parts
and Abel boundary convergence on $[-1, 1]$, divergence and radial Abel regularization of the
termwise differentiated Milgram series, and explicit odd-harmonic Taylor expansions for
$(\arctan x)^2$, $(\arctan x)^3$, and $(\arctan x)/(1 + x^2)$:

1. **Milgram constants (`Real.milgramConst`)**: recursive construction, left and right
   recurrences, exact evaluations at $k = 0$, $n = 0$, $n = 1$, and $n = 2$ in terms of odd
   harmonic numbers `Harmonic.oddHarmonic`, strict positivity, monotonicity in $k$, and the
   logarithmic upper bound `milgramConst k n ≤ (2 * (1 + Real.log ((k : ℝ) + 1))) ^ n`.
2. **Alternating summation by parts and boundary Abel limits**: convergence of
   $\sum (-1)^n a_n$ whenever $a_n \to 0$ and $\sum |a_n - a_{n+1}| < \infty$, together with
   limit identification via `Real.tendsto_tsum_powerSeries_nhdsWithin_lt` from `HasSum` on
   $(0, 1)$ and left continuity at $1$.
3. **Milgram's power series**: open-unit-interval `HasSum` for $(\arctan x)^p$ (valid on $|x| < 1$
   including $x = 0$) and $(\arctan x / x)^p$ (for $x \neq 0$, $|x| < 1$) proved by induction on
   $p \ge 1$ via Cauchy products with $(1 + x^2)^{-1}$ and termwise differentiation, boundary
   convergence on $0 < |x| \le 1$ (including $x = \pm 1$, where coefficients need not be monotone
   for $p \ge 4$), divergence outside $[-1, 1]$, and divergence on $|x| \ge 1$ alongside the
   radial Abel limit as $r \to 1^-$ for the termwise differentiated series.
4. **Odd-harmonic arctangent expansions**: `HasSum` on $|x| < 1$, endpoint convergence on
   $|x| \le 1$, and divergence outside $[-1, 1]$ for the odd-harmonic series of $(\arctan x)^2$,
   $(\arctan x)^3$, and $(\arctan x)/(1 + x^2)$.

## Main declarations

* `Real.milgramConst`, `Real.milgramConst_def`, `Real.milgramConst_zero_right`,
  `Real.milgramConst_succ_right`, `Real.milgramConst_succ_left`, `Real.milgramConst_zero_left`,
  `Real.milgramConst_one_right`, `Real.milgramConst_two_right`, `Real.milgramConst_nonneg`,
  `Real.milgramConst_pos`, `Real.milgramConst_mono_left`, `Real.milgramConst_le_pow_log`:
  Milgram constants, closed forms, positivity, monotonicity, and logarithmic power bound.
* `Real.tendsto_sum_neg_one_pow_mul_of_summable_diff`,
  `Real.tendsto_sum_powerSeries_neg_one_of_summable_diff`: alternating summation-by-parts
  convergence and Abel boundary identification.
* `Real.summable_milgram_series`, `Real.hasSum_arctan_pow_milgram`,
  `Real.hasSum_arctan_div_pow`, `Real.tendsto_sum_arctan_div_pow_of_abs_le_one`,
  `Real.not_tendsto_milgram_series_of_one_lt`,
  `Real.not_tendsto_diff_milgram_series_of_one_le`,
  `Real.tendsto_tsum_diff_milgram_series_nhdsWithin_lt`: Milgram's arctangent power series on
  $(-1, 1)$ and $[-1, 1]$, exterior divergence, and differentiated Abel limit.
* `Real.hasSum_arctan_sq`, `Real.tendsto_sum_arctan_sq_of_abs_le_one`,
  `Real.hasSum_arctan_cube`, `Real.tendsto_sum_arctan_cube_of_abs_le_one`,
  `Real.hasSum_arctan_div_one_add_sq`, `Real.not_tendsto_arctan_sq_series_of_one_lt`,
  `Real.not_tendsto_arctan_cube_series_of_one_lt`: odd-harmonic arctangent series expansions and
  divergence outside $[-1, 1]$.

## References

* Xiaoyu Liu, Xinhua Xiong, *Values and recurrence relations for integrals of powers of arctan
  and logarithm and associated Euler-like sums*, arXiv:2308.01583 (2023) (source licensed under
  CC0 1.0).
-/

@[expose] public section

open Filter Finset
open scoped Nat Topology

namespace Real

/-! ### Milgram Constants -/

/-- The recursive Milgram constant $t_k(n)$: $t_k(0) = 1$ and
$t_k(n + 1) = \sum_{m=0}^k \frac{t_m(n)}{m + (n + 1)/2}$. -/
noncomputable def milgramConst (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ m ∈ Finset.range (k + 1), milgramConst m n / ((m : ℝ) + ((n + 1 : ℕ) : ℝ) / 2)

/-- Definitional unfolding of `Real.milgramConst`. -/
theorem milgramConst_def (k n : ℕ) :
    milgramConst k n =
      match n with
      | 0 => 1
      | m + 1 =>
        ∑ j ∈ Finset.range (k + 1), milgramConst j m / ((j : ℝ) + ((m + 1 : ℕ) : ℝ) / 2) := by
  cases n <;> rfl

/-- Base case $t_k(0) = 1$ of `Real.milgramConst`. -/
@[simp, grind =]
theorem milgramConst_zero_right (k : ℕ) : milgramConst k 0 = 1 := rfl

/-- Right recursion for `Real.milgramConst` at index $n + 1$. -/
theorem milgramConst_succ_right (k n : ℕ) :
    milgramConst k (n + 1) =
      ∑ m ∈ Finset.range (k + 1), milgramConst m n / ((m : ℝ) + ((n + 1 : ℕ) : ℝ) / 2) :=
  rfl

/-- Left step recursion $t_{k+1}(n+1) = t_k(n+1) + \frac{t_{k+1}(n)}{(k + 1) + (n + 1)/2}$
for `Real.milgramConst`. -/
theorem milgramConst_succ_left (k n : ℕ) :
    milgramConst (k + 1) (n + 1) =
      milgramConst k (n + 1) +
        milgramConst (k + 1) n / (((k + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) / 2) := by
  rw [milgramConst_succ_right, milgramConst_succ_right, sum_range_succ]

/-- Closed form $t_0(n) = 2^n / n!$ at $k = 0$. -/
theorem milgramConst_zero_left (n : ℕ) : milgramConst 0 n = (2 : ℝ) ^ n / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [milgramConst_succ_right, range_one, sum_singleton, ih, Nat.factorial_succ]
    have hfac : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- Closed form $t_k(1) = 2\,h_{k+1, 1}$ in terms of odd harmonic numbers. -/
@[simp, grind =]
theorem milgramConst_one_right (k : ℕ) :
    milgramConst k 1 = 2 * Harmonic.oddHarmonic (k + 1) 1 := by
  rw [milgramConst_succ_right, Harmonic.oddHarmonic_eq_sum_range, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [milgramConst_zero_right, Nat.cast_one, rpow_neg_one]
  have hm : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Closed form $t_k(2) = 2 \sum_{i=1}^{k+1} \frac{h_{i, 1}}{i}$ in terms of odd harmonic
numbers. -/
theorem milgramConst_two_right (k : ℕ) :
    milgramConst k 2 = 2 * ∑ i ∈ Finset.Icc 1 (k + 1), Harmonic.oddHarmonic i 1 / (i : ℝ) := by
  rw [milgramConst_succ_right]
  have h_reidx :
      (∑ m ∈ range (k + 1), milgramConst m 1 / ((m : ℝ) + ((2 : ℕ) : ℝ) / 2)) =
        2 * ∑ m ∈ range (k + 1), Harmonic.oddHarmonic (m + 1) 1 / ((m : ℝ) + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [milgramConst_one_right, Nat.cast_ofNat]
    norm_num
    ring
  rw [h_reidx]
  clear h_reidx
  congr 1
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, sum_Icc_succ_top (by omega : 1 ≤ k + 2)]
    push_cast
    rfl

/-- Nonnegativity $0 \le t_k(n)$ for all $k, n \in \mathbb{N}$. -/
theorem milgramConst_nonneg (k n : ℕ) : 0 ≤ milgramConst k n := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [milgramConst_succ_right]
    exact sum_nonneg fun m _ ↦ div_nonneg (ih m) (by positivity)

/-- Strict positivity $0 < t_k(n)$ for all $k, n \in \mathbb{N}$. -/
theorem milgramConst_pos (k n : ℕ) : 0 < milgramConst k n := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [milgramConst_succ_right]
    exact sum_pos (fun m _ ↦ div_pos (ih m) (by positivity)) ⟨0, mem_range.mpr (Nat.succ_pos k)⟩

/-- Monotonicity $t_j(n) \le t_k(n)$ for $j \le k$. -/
theorem milgramConst_mono_left {j k : ℕ} (hjk : j ≤ k) (n : ℕ) :
    milgramConst j n ≤ milgramConst k n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [milgramConst_succ_right, milgramConst_succ_right]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hjk))
      fun m _ _ ↦ div_nonneg (milgramConst_nonneg m n) (by positivity)

/-- Logarithmic power upper bound $t_k(n) \le (2 (1 + \log(k + 1)))^n$. -/
theorem milgramConst_le_pow_log (k n : ℕ) :
    milgramConst k n ≤ (2 * (1 + Real.log ((k : ℝ) + 1))) ^ n := by
  have hlog_nonneg : 0 ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hbase_nonneg : 0 ≤ 2 * (1 + Real.log ((k : ℝ) + 1)) := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : milgramConst k (n + 1) ≤
        milgramConst k n * (2 * Harmonic.oddHarmonic (k + 1) 1) := by
      rw [milgramConst_succ_right, Harmonic.oddHarmonic_eq_sum_range, mul_sum, mul_sum]
      refine sum_le_sum fun m hm ↦ ?_
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hm)
      have hden_le : (m : ℝ) + (1 : ℝ) / 2 ≤ (m : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 := by
        have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos n)
        linarith
      have hdiv : milgramConst m n / ((m : ℝ) + ((n + 1 : ℕ) : ℝ) / 2) ≤
          milgramConst k n / ((m : ℝ) + 1 / 2) :=
        div_le_div₀ (milgramConst_nonneg k n) (milgramConst_mono_left hmk n)
          (by positivity) hden_le
      refine hdiv.trans_eq ?_
      rw [rpow_neg_one]
      have hm1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    have hodd_le : 2 * Harmonic.oddHarmonic (k + 1) 1 ≤ 2 * (1 + Real.log ((k : ℝ) + 1)) := by
      have hh := Harmonic.oddHarmonic_one_le_one_add_half_log (Nat.succ_pos k)
      have hodd_pos : 0 < 2 * ((k + 1 : ℕ) : ℝ) - 1 := by
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsq_le : 2 * ((k + 1 : ℕ) : ℝ) - 1 ≤ ((k : ℝ) + 1) ^ 2 := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hlog_le : Real.log (2 * ((k + 1 : ℕ) : ℝ) - 1) ≤ 2 * Real.log ((k : ℝ) + 1) := by
        calc
          Real.log (2 * ((k + 1 : ℕ) : ℝ) - 1) ≤ Real.log (((k : ℝ) + 1) ^ 2) :=
            Real.log_le_log hodd_pos hsq_le
          _ = 2 * Real.log ((k : ℝ) + 1) := by rw [Real.log_pow]; norm_num
      linarith
    calc
      milgramConst k (n + 1) ≤ milgramConst k n * (2 * Harmonic.oddHarmonic (k + 1) 1) := hstep
      _ ≤ (2 * (1 + Real.log ((k : ℝ) + 1))) ^ n * (2 * (1 + Real.log ((k : ℝ) + 1))) :=
        mul_le_mul ih hodd_le (mul_nonneg zero_le_two (Harmonic.oddHarmonic_nonneg (k + 1) 1))
          (pow_nonneg hbase_nonneg n)
      _ = (2 * (1 + Real.log ((k : ℝ) + 1))) ^ (n + 1) := (pow_succ _ _).symm

/-! ### Alternating Summation by Parts and Boundary Abel Limits -/

/-- Alternating series convergence by summation by parts: if $a_n \to 0$ and
$\sum_{n=0}^\infty |a_n - a_{n+1}| < \infty$, then the partial sums
$\sum_{n=0}^{N-1} (-1)^n a_n$ converge as $N \to \infty$. -/
theorem tendsto_sum_neg_one_pow_mul_of_summable_diff {a : ℕ → ℝ}
    (hlim : Tendsto a atTop (𝓝 0))
    (hdiff : Summable fun n : ℕ ↦ |a n - a (n + 1)|) :
    ∃ L : ℝ, Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, (-1 : ℝ) ^ n * a n) atTop (𝓝 L) := by
  let B : ℕ → ℝ := fun m ↦ ∑ j ∈ range m, (-1 : ℝ) ^ j
  have hB_bound (m : ℕ) : ‖B m‖ ≤ 1 := norm_sum_neg_one_pow_le m
  let g : ℕ → ℝ := fun i ↦ (a (i + 1) - a i) * B (i + 1)
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded hdiff fun i ↦ ?_
    rw [norm_mul, Real.norm_eq_abs, abs_sub_comm]
    simpa [one_mul] using
      mul_le_mul_of_nonneg_left (hB_bound (i + 1)) (abs_nonneg (a i - a (i + 1)))
  have hhead : Tendsto (fun N : ℕ ↦ a N * B (N + 1)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp hlim)
    rw [norm_mul]
    simpa using mul_le_mul_of_nonneg_left (hB_bound (N + 1)) (norm_nonneg (a N))
  have htail : Tendsto (fun N : ℕ ↦ ∑ i ∈ range N, g i) atTop (𝓝 (∑' i, g i)) :=
    hg_sum.hasSum.tendsto_sum_nat
  have hs_shift :
      Tendsto (fun N : ℕ ↦ ∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * a n) atTop
        (𝓝 (0 - ∑' i, g i)) := by
    have h_eq (N : ℕ) : (∑ n ∈ range (N + 1), (-1 : ℝ) ^ n * a n) =
        a N * B (N + 1) - ∑ i ∈ range N, g i := by
      have hbp := Finset.sum_range_by_parts a (fun j ↦ (-1 : ℝ) ^ j) (N + 1)
      simp only [smul_eq_mul, Nat.add_sub_cancel] at hbp
      simpa [mul_comm, B, g] using hbp
    simp_rw [h_eq]
    exact hhead.sub htail
  exact ⟨-(∑' i, g i), (tendsto_add_atTop_iff_nat 1).mp (by simpa using hs_shift)⟩

/-- If $a_n \to 0$, $\sum |a_n - a_{n+1}| < \infty$, the power series
$\sum_{n=0}^\infty (-1)^n a_n r^n$ has sum $f(r)$ for every $r \in (0, 1)$, and
$f(r) \to L$ as $r \to 1^-$, then the alternating partial sums at $r = 1$ converge to $L$. -/
theorem tendsto_sum_powerSeries_neg_one_of_summable_diff {a : ℕ → ℝ} {f : ℝ → ℝ} {L : ℝ}
    (hlim : Tendsto a atTop (𝓝 0))
    (hdiff : Summable fun n : ℕ ↦ |a n - a (n + 1)|)
    (hsum : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * a n * r ^ n) (f r))
    (hcont : Tendsto f (𝓝[<] 1) (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, (-1 : ℝ) ^ n * a n) atTop (𝓝 L) := by
  obtain ⟨L', hL'⟩ := tendsto_sum_neg_one_pow_mul_of_summable_diff hlim hdiff
  have habel : Tendsto (fun r : ℝ ↦ ∑' n : ℕ, ((-1 : ℝ) ^ n * a n) * r ^ n) (𝓝[<] 1) (𝓝 L') :=
    Real.tendsto_tsum_powerSeries_nhdsWithin_lt hL'
  have hev : (fun r : ℝ ↦ ∑' n : ℕ, ((-1 : ℝ) ^ n * a n) * r ^ n) =ᶠ[𝓝[<] 1] f := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
    exact (hsum r hr).tsum_eq
  have hL'_eq : L' = L := tendsto_nhds_unique (habel.congr' hev) hcont
  rwa [← hL'_eq]

/-! ### Polynomial-Growth Bound and Summability of Milgram Series -/

private lemma milgramConst_le_const_mul_sqrt (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, milgramConst k q ≤ C * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
  let ε : ℝ := 1 / (2 * (q + 1 : ℝ))
  have hε_pos : 0 < ε := by positivity
  refine ⟨(2 * (1 + 1 / ε)) ^ q, by positivity, fun k ↦ ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlog : Real.log ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) ^ ε / ε :=
    Real.log_le_rpow_div (by positivity) hε_pos
  have hrpow1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ ε := Real.one_le_rpow hk1 hε_pos.le
  have hinner : 2 * (1 + Real.log ((k : ℝ) + 1)) ≤ 2 * (1 + 1 / ε) * ((k : ℝ) + 1) ^ ε := by
    calc
      2 * (1 + Real.log ((k : ℝ) + 1)) ≤ 2 * (1 + ((k : ℝ) + 1) ^ ε / ε) := by linarith
      _ ≤ 2 * (((k : ℝ) + 1) ^ ε + ((k : ℝ) + 1) ^ ε / ε) := by linarith
      _ = 2 * (1 + 1 / ε) * ((k : ℝ) + 1) ^ ε := by ring
  have hpow : (2 * (1 + Real.log ((k : ℝ) + 1))) ^ q ≤
      (2 * (1 + 1 / ε)) ^ q * (((k : ℝ) + 1) ^ ε) ^ q := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hk1]) hinner q
  have hpow_rpow : (((k : ℝ) + 1) ^ ε) ^ q ≤ ((k : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (((k : ℝ) + 1) ^ ε) q, ← Real.rpow_mul (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
    have hq_le : (q : ℝ) ≤ q + 1 := by linarith
    calc
      ε * (q : ℝ) = (q : ℝ) / (2 * ((q : ℝ) + 1)) := by
        rw [show ε = 1 / (2 * ((q : ℝ) + 1)) from rfl]
        ring
      _ ≤ ((q : ℝ) + 1) / (2 * ((q : ℝ) + 1)) := by gcongr
      _ = 1 / 2 := by
        have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
        field_simp
  calc
    milgramConst k q ≤ (2 * (1 + Real.log ((k : ℝ) + 1))) ^ q := milgramConst_le_pow_log k q
    _ ≤ (2 * (1 + 1 / ε)) ^ q * (((k : ℝ) + 1) ^ ε) ^ q := hpow
    _ ≤ (2 * (1 + 1 / ε)) ^ q * ((k : ℝ) + 1) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow_rpow (by positivity)

private lemma summable_nat_add_one_pow_mul_geometric (q : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ q * s ^ n := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · refine (summable_nat_add_iff 1).mp ?_
    simp [zero_pow (Nat.succ_ne_zero _)]
  · have hs_norm : ‖s‖ < 1 := by rwa [Real.norm_of_nonneg hs0]
    have hsum := (summable_pow_mul_geometric_of_norm_lt_one q hs_norm).comp_injective
      (add_left_injective 1)
    have hsum' : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ q * s ^ (n + 1) := by
      refine hsum.congr fun n ↦ ?_
      simp [Nat.cast_add, Nat.cast_one]
    refine (hsum'.mul_right s⁻¹).congr fun n ↦ ?_
    rw [pow_succ]
    field_simp [hs_pos.ne']

private lemma milgramConst_le_two_pow_mul_nat_add_one_pow (k q : ℕ) :
    milgramConst k q ≤ (2 : ℝ) ^ q * ((k : ℝ) + 1) ^ q := by
  have hk1 : 0 < (k : ℝ) + 1 := by positivity
  have hlog : Real.log ((k : ℝ) + 1) ≤ (k : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hk1]
  have hle : 2 * (1 + Real.log ((k : ℝ) + 1)) ≤ 2 * ((k : ℝ) + 1) := by linarith
  have hnonneg : 0 ≤ 2 * (1 + Real.log ((k : ℝ) + 1)) := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)]
  calc
    milgramConst k q ≤ (2 * (1 + Real.log ((k : ℝ) + 1))) ^ q := milgramConst_le_pow_log k q
    _ ≤ (2 * ((k : ℝ) + 1)) ^ q := pow_le_pow_left₀ hnonneg hle q
    _ = (2 : ℝ) ^ q * ((k : ℝ) + 1) ^ q := mul_pow _ _ _

private lemma summable_norm_milgram_series {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ ↦ ‖(-x ^ 2) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)‖ := by
  have hx2_nonneg : 0 ≤ x ^ 2 := sq_nonneg x
  have hx2_lt : x ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have hbase := (summable_nat_add_one_pow_mul_geometric (p - 1) hx2_nonneg hx2_lt).mul_left
    ((2 : ℝ) ^ (p - 1) * 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbase
  have hden_ge : (1 / 2 : ℝ) ≤ (n : ℝ) + (p : ℝ) / 2 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnorm :
      ‖(-x ^ 2) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)‖ =
        milgramConst n (p - 1) * (x ^ 2) ^ n / ((n : ℝ) + (p : ℝ) / 2) := by
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_sq,
      abs_of_nonneg (milgramConst_nonneg n (p - 1)),
      abs_of_pos (by linarith : 0 < (n : ℝ) + (p : ℝ) / 2)]
    ring
  rw [hnorm]
  calc
    milgramConst n (p - 1) * (x ^ 2) ^ n / ((n : ℝ) + (p : ℝ) / 2)
      ≤ milgramConst n (p - 1) * (x ^ 2) ^ n / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (milgramConst_nonneg n (p - 1)) (pow_nonneg (sq_nonneg x) n))
          (by norm_num) hden_ge
    _ = 2 * (milgramConst n (p - 1) * (x ^ 2) ^ n) := by ring
    _ ≤ 2 * (((2 : ℝ) ^ (p - 1) * ((n : ℝ) + 1) ^ (p - 1)) * (x ^ 2) ^ n) := by
        gcongr
        exact milgramConst_le_two_pow_mul_nat_add_one_pow n (p - 1)
    _ = ((2 : ℝ) ^ (p - 1) * 2) * (((n : ℝ) + 1) ^ (p - 1) * (x ^ 2) ^ n) := by ring

/-! ### Milgram's Power Series on `(-1, 1)` and `[-1, 1]` -/

/-- Summability of Milgram's series $\sum_{n=0}^\infty \frac{(-x^2)^n t_n(p - 1)}{n + p/2}$
for $p \ge 1$ and $|x| < 1$. -/
theorem summable_milgram_series {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : |x| < 1) :
    Summable fun n : ℕ ↦ (-x ^ 2) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2) :=
  (summable_norm_milgram_series hp hx).of_norm

private lemma hasSum_arctan_pow_milgram_base {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦
        ((1 ! : ℝ) / 2 ^ 1) *
          ((-1 : ℝ) ^ n * milgramConst n 0 * x ^ (2 * n + 1) / ((n : ℝ) + (1 : ℝ) / 2)))
      (arctan x ^ 1) := by
  have hx_norm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs]
  have h := Real.hasSum_arctan hx_norm
  rw [pow_one (arctan x)]
  refine h.congr_fun fun n ↦ ?_
  rw [Nat.factorial_one, Nat.cast_one, pow_one, milgramConst_zero_right, mul_one]
  have hn1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) + 1 / 2) ≠ 0 := by positivity
  push_cast
  field_simp

private lemma summable_milgram_pow_series_norm {p : ℕ} (hp : 1 ≤ p) {y : ℝ} (hy : |y| < 1) :
    Summable fun m : ℕ ↦
      ‖((p ! : ℝ) / 2 ^ p) *
        ((-1 : ℝ) ^ m * milgramConst m (p - 1) * y ^ (2 * m + p) / ((m : ℝ) + (p : ℝ) / 2))‖ := by
  have hsm := (summable_norm_milgram_series hp hy).mul_left (((p ! : ℝ) / 2 ^ p) * |y| ^ p)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsm
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (p ! : ℝ) / 2 ^ p),
    abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (milgramConst_nonneg m (p - 1)), abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + (p : ℝ) / 2),
    abs_div, abs_mul, abs_pow, abs_neg, abs_pow,
    abs_of_nonneg (milgramConst_nonneg m (p - 1)),
    abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + (p : ℝ) / 2),
    pow_add, pow_mul]
  refine le_of_eq ?_
  ring

private lemma cauchy_product_milgram_series {p : ℕ} (hp : 1 ≤ p) {y : ℝ} (hy : |y| < 1)
    (hy_sum : HasSum
      (fun m : ℕ ↦
        ((p ! : ℝ) / 2 ^ p) *
          ((-1 : ℝ) ^ m * milgramConst m (p - 1) * y ^ (2 * m + p) / ((m : ℝ) + (p : ℝ) / 2)))
      (arctan y ^ p)) :
    arctan y ^ p * (1 + y ^ 2)⁻¹ =
      ∑' n : ℕ, ((p ! : ℝ) / 2 ^ p) * ((-1 : ℝ) ^ n * milgramConst n p * y ^ (2 * n + p)) := by
  let F : ℕ → ℝ := fun m ↦
    ((p ! : ℝ) / 2 ^ p) *
      ((-1 : ℝ) ^ m * milgramConst m (p - 1) * y ^ (2 * m + p) / ((m : ℝ) + (p : ℝ) / 2))
  let G : ℕ → ℝ := fun k ↦ (-y ^ 2) ^ k
  have hF_norm : Summable fun m ↦ ‖F m‖ := summable_milgram_pow_series_norm hp hy
  have hy2_norm : ‖-y ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_neg, abs_sq, ← sq_abs]
    nlinarith [abs_nonneg y]
  have hG_norm : Summable fun k ↦ ‖G k‖ := by
    simpa [G, norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hy2_norm
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hF_norm hG_norm
  have hG_val : ∑' k, G k = (1 + y ^ 2)⁻¹ := by
    simpa [G, sub_neg_eq_add] using tsum_geometric_of_norm_lt_one hy2_norm
  have hsum_term (n : ℕ) : (∑ m ∈ range (n + 1), F m * G (n - m)) =
      ((p ! : ℝ) / 2 ^ p) * ((-1 : ℝ) ^ n * milgramConst n p * y ^ (2 * n + p)) := by
    have hfactor : ∀ m ∈ range (n + 1), F m * G (n - m) =
        ((p ! : ℝ) / 2 ^ p) * ((-1 : ℝ) ^ n * y ^ (2 * n + p)) *
          (milgramConst m (p - 1) / ((m : ℝ) + (p : ℝ) / 2)) := by
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
      dsimp [F, G]
      rw [neg_pow (y ^ 2) (n - m), ← pow_mul,
        show ((p ! : ℝ) / 2 ^ p) * ((-1 : ℝ) ^ m * milgramConst m (p - 1) * y ^ (2 * m + p) /
          ((m : ℝ) + (p : ℝ) / 2)) * ((-1 : ℝ) ^ (n - m) * y ^ (2 * (n - m))) =
          ((p ! : ℝ) / 2 ^ p) * ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (n - m)) *
            (y ^ (2 * m + p) * y ^ (2 * (n - m))) *
            (milgramConst m (p - 1) / ((m : ℝ) + (p : ℝ) / 2)) by ring]
      rw [← pow_add (-1 : ℝ) m (n - m), Nat.add_sub_of_le hmn,
        ← pow_add y (2 * m + p) (2 * (n - m)), show 2 * m + p + 2 * (n - m) = 2 * n + p by omega]
      ring
    rw [sum_congr rfl hfactor, ← mul_sum]
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
    rw [Nat.add_sub_cancel, ← milgramConst_succ_right n q]
    ring
  simp_rw [hsum_term] at hcauchy
  rw [← hy_sum.tsum_eq, ← hG_val]
  exact hcauchy

private lemma hasSum_arctan_pow_milgram_step {p : ℕ} (hp : 1 ≤ p)
    (ih : ∀ {y : ℝ}, |y| < 1 →
      HasSum
        (fun n : ℕ ↦
          ((p ! : ℝ) / 2 ^ p) *
            ((-1 : ℝ) ^ n * milgramConst n (p - 1) * y ^ (2 * n + p) / ((n : ℝ) + (p : ℝ) / 2)))
        (arctan y ^ p))
    {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦
        (((p + 1)! : ℝ) / 2 ^ (p + 1)) *
          ((-1 : ℝ) ^ n * milgramConst n p * x ^ (2 * n + (p + 1)) /
            ((n : ℝ) + ((p + 1 : ℕ) : ℝ) / 2)))
      (arctan x ^ (p + 1)) := by
  let r : ℝ := (|x| + 1) / 2
  have hr_pos : 0 < r := by positivity [abs_nonneg x]
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hx_mem : x ∈ Set.Ioo (-r) r := by dsimp [r]; exact abs_lt.mp (by linarith)
  let t : Set ℝ := Set.Ioo (-r) r
  let g : ℕ → ℝ → ℝ := fun n y ↦
    (((p + 1)! : ℝ) / 2 ^ (p + 1)) *
      ((-1 : ℝ) ^ n * milgramConst n p * y ^ (2 * n + (p + 1)) /
        ((n : ℝ) + ((p + 1 : ℕ) : ℝ) / 2))
  let g' : ℕ → ℝ → ℝ := fun n y ↦
    ((p + 1 : ℕ) : ℝ) * ((p ! : ℝ) / 2 ^ p) * ((-1 : ℝ) ^ n * milgramConst n p * y ^ (2 * n + p))
  have hderiv : ∀ n y, y ∈ t → HasDerivAt (g n) (g' n y) y := fun n y _ ↦ by
    have hpow : HasDerivAt (fun z : ℝ ↦ z ^ (2 * n + (p + 1)))
        (((2 * n + (p + 1) : ℕ) : ℝ) * y ^ (2 * n + p)) y := by
      simpa [Nat.add_sub_cancel] using hasDerivAt_pow (2 * n + (p + 1)) y
    have hscale := ((hpow.const_mul ((-1 : ℝ) ^ n * milgramConst n p)).div_const
      ((n : ℝ) + ((p + 1 : ℕ) : ℝ) / 2)).const_mul (((p + 1)! : ℝ) / 2 ^ (p + 1))
    refine (show HasDerivAt (g n) _ y from hscale).congr_deriv ?_
    dsimp [g']
    have hden : (n : ℝ) + ((p + 1 : ℕ) : ℝ) / 2 ≠ 0 := by positivity
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  let u : ℕ → ℝ := fun n ↦
    ((p + 1 : ℕ) : ℝ) * (p ! : ℝ) * r ^ p * (((n : ℝ) + 1) ^ p * (r ^ 2) ^ n)
  have hu_sum : Summable u :=
    (summable_nat_add_one_pow_mul_geometric p (sq_nonneg r) (by nlinarith)).mul_left _
  have hbound : ∀ n y, y ∈ t → ‖g' n y‖ ≤ u n := fun n y hy ↦ by
    have hyr : |y| ≤ r := (abs_lt.mpr hy).le
    have hnorm_g' : ‖g' n y‖ =
        ((p + 1 : ℕ) : ℝ) * ((p ! : ℝ) / 2 ^ p) * (milgramConst n p * |y| ^ (2 * n + p)) := by
      rw [Real.norm_eq_abs]; dsimp [g']
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_of_pos (by positivity : (0 : ℝ) < ((p + 1 : ℕ) : ℝ)),
        abs_of_pos (by positivity : (0 : ℝ) < (p ! : ℝ) / 2 ^ p),
        abs_of_nonneg (milgramConst_nonneg n p)]
    rw [hnorm_g']
    have hpow_y : |y| ^ (2 * n + p) ≤ r ^ (2 * n + p) :=
      pow_le_pow_left₀ (abs_nonneg y) hyr (2 * n + p)
    have hmc := milgramConst_le_two_pow_mul_nat_add_one_pow n p
    calc
      ((p + 1 : ℕ) : ℝ) * ((p ! : ℝ) / 2 ^ p) * (milgramConst n p * |y| ^ (2 * n + p))
        ≤ ((p + 1 : ℕ) : ℝ) * ((p ! : ℝ) / 2 ^ p) *
            ((2 ^ p * ((n : ℝ) + 1) ^ p) * r ^ (2 * n + p)) := by gcongr
      _ = u n := by
          dsimp [u]; rw [pow_add, ← pow_mul, mul_comm 2 n]
          have h2p : (2 : ℝ) ^ p ≠ 0 := by positivity
          field_simp
  have hg0_sum : Summable fun n ↦ g n 0 := by
    have hzero : (fun n ↦ g n 0) = 0 := by
      ext n; dsimp [g]; rw [zero_pow (by omega), mul_zero, zero_div, mul_zero]
    rw [hzero]; exact summable_zero
  have hx_sum : Summable fun n ↦ g n x :=
    summable_of_summable_hasDerivAt_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
      hderiv hbound ⟨by linarith, hr_pos⟩ hg0_sum hx_mem
  have htsum_deriv : ∀ y ∈ t,
      HasDerivAt (fun z ↦ ∑' n, g n z) (((p + 1 : ℕ) : ℝ) * arctan y ^ p * (1 + y ^ 2)⁻¹) y := by
    intro y hy
    have hdt := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
      hderiv hbound ⟨by linarith, hr_pos⟩ hg0_sum hy
    have hy_abs : |y| < 1 := by have : |y| < r := abs_lt.mpr hy; linarith
    have hcauchy := cauchy_product_milgram_series hp hy_abs (ih hy_abs)
    have hg'_eq : (fun n ↦ g' n y) = fun n ↦
        ((p + 1 : ℕ) : ℝ) *
          (((p ! : ℝ) / 2 ^ p) * ((-1 : ℝ) ^ n * milgramConst n p * y ^ (2 * n + p))) := by
      ext n; dsimp [g']; ring
    have htsum_eq : (∑' n, g' n y) = ((p + 1 : ℕ) : ℝ) * arctan y ^ p * (1 + y ^ 2)⁻¹ := by
      rw [hg'_eq, tsum_mul_left, ← hcauchy]; ring
    rwa [htsum_eq] at hdt
  have heqOn : t.EqOn (fun z ↦ ∑' n, g n z) (fun z ↦ arctan z ^ (p + 1)) := by
    refine isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
      (fun y hy ↦ (htsum_deriv y hy).differentiableAt.differentiableWithinAt)
      (fun y _ ↦ ((hasDerivAt_arctan' y).pow (p + 1)).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ ?_) ⟨by linarith, hr_pos⟩ ?_
    · have harc : HasDerivAt (fun z : ℝ ↦ arctan z ^ (p + 1))
          (((p + 1 : ℕ) : ℝ) * arctan y ^ p * (1 + y ^ 2)⁻¹) y := by
        simpa [Nat.add_sub_cancel] using (hasDerivAt_arctan' y).fun_pow (p + 1)
      rw [(htsum_deriv y hy).deriv, harc.deriv]
    · have h0 : (fun n ↦ g n 0) = 0 := by
        ext n; dsimp [g]; rw [zero_pow (by omega), mul_zero, zero_div, mul_zero]
      rw [h0, arctan_zero, zero_pow (Nat.succ_ne_zero p)]
      exact (tsum_zero : (∑' _ : ℕ, (0 : ℝ)) = 0)
  have hx_tsum : (∑' n, g n x) = arctan x ^ (p + 1) := heqOn hx_mem
  rw [← hx_tsum]
  exact hx_sum.hasSum

/-- Milgram's power series for $(\arctan x)^p$: for every $p \ge 1$ and $|x| < 1$ (including
$x = 0$),
$$(\arctan x)^p = \frac{p!}{2^p} \sum_{n=0}^\infty \frac{(-1)^n t_n(p - 1)}{n + p/2} x^{2n+p}.$$ -/
theorem hasSum_arctan_pow_milgram {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦
        ((p ! : ℝ) / 2 ^ p) *
          ((-1 : ℝ) ^ n * milgramConst n (p - 1) * x ^ (2 * n + p) / ((n : ℝ) + (p : ℝ) / 2)))
      (arctan x ^ p) := by
  induction p, hp using Nat.le_induction generalizing x with
  | base => simpa using hasSum_arctan_pow_milgram_base hx
  | succ p hp ih => exact hasSum_arctan_pow_milgram_step hp (fun {_} hy ↦ ih hy) hx

/-- Milgram's power series for $(\frac{\arctan x}{x})^p$: for every $p \ge 1$ and $x \in (-1, 1)$
with $x \neq 0$,
$$\left(\frac{\arctan x}{x}\right)^p
  = \frac{p!}{2^p} \sum_{n=0}^\infty \frac{(-x^2)^n t_n(p - 1)}{n + p/2}.$$ -/
theorem hasSum_arctan_div_pow {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦
        ((p ! : ℝ) / 2 ^ p) *
          ((-x ^ 2) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)))
      ((arctan x / x) ^ p) := by
  have h := (hasSum_arctan_pow_milgram hp hx).div_const (x ^ p)
  rw [div_pow]
  refine h.congr_fun fun n ↦ ?_
  have hxp : x ^ p ≠ 0 := pow_ne_zero p hx0
  rw [neg_pow (x ^ 2) n, ← pow_mul, pow_add x (2 * n) p]
  field_simp [hxp]

private lemma tendsto_milgram_coeff_zero (p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦ ((p ! : ℝ) / 2 ^ p) * (milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hC⟩ := milgramConst_le_const_mul_sqrt (p - 1)
  have hsqrt : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hdom : Tendsto (fun n : ℕ ↦ ((p ! : ℝ) / 2 ^ p) * (2 * C) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by
    simpa using hsqrt.const_mul (((p ! : ℝ) / 2 ^ p) * (2 * C))
  refine squeeze_zero (fun n ↦ by positivity [milgramConst_nonneg n (p - 1)]) (fun n ↦ ?_) hdom
  have hk1 : 0 < (n : ℝ) + 1 := by positivity
  have hden : ((n : ℝ) + 1) / 2 ≤ (n : ℝ) + (p : ℝ) / 2 := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfrac : milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2) ≤
      (2 * C) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
    calc
      milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)
        ≤ (C * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) / (((n : ℝ) + 1) / 2) :=
          div_le_div₀ (by positivity) (hC n) (by positivity) hden
      _ = (2 * C) * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1)) := by
          field_simp
      _ = (2 * C) * ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
          congr 1
          rw [← Real.rpow_sub_one hk1.ne']
          norm_num
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hfrac (by positivity)

private lemma summable_abs_sub_milgram_coeff {p : ℕ} (hp : 1 ≤ p) :
    Summable fun n : ℕ ↦
      |((p ! : ℝ) / 2 ^ p) * (milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)) -
        ((p ! : ℝ) / 2 ^ p) *
          (milgramConst (n + 1) (p - 1) / (((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2))| := by
  have hp_sum : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    have h := (Real.summable_nat_rpow_inv.mpr (by norm_num : 1 < (3 / 2 : ℝ))).comp_injective
      (add_left_injective 1)
    refine h.congr fun n ↦ ?_
    rw [Function.comp_apply, Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
  rcases eq_or_lt_of_le hp with rfl | hp2
  · refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (hp_sum.mul_left 2)
    simp only [Nat.factorial_one, Nat.cast_one, pow_one, Nat.sub_self, milgramConst_zero_right]
    have h1 : 0 < (n : ℝ) + (1 : ℝ) / 2 := by positivity
    have h2 : 0 < ((n + 1 : ℕ) : ℝ) + (1 : ℝ) / 2 := by positivity
    have hdiff_eq :
        (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1 / 2)) - (1 / 2) * (1 / (((n + 1 : ℕ) : ℝ) + 1 / 2)) =
          1 / (2 * ((n : ℝ) + 1 / 2) * (((n + 1 : ℕ) : ℝ) + 1 / 2)) := by
      push_cast; field_simp; ring
    rw [hdiff_eq, abs_of_pos (by positivity)]
    have hden : ((n : ℝ) + 1) ^ (3 / 2 : ℝ) ≤
        4 * ((n : ℝ) + 1 / 2) * (((n + 1 : ℕ) : ℝ) + 1 / 2) := by
      have hk1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      have h_half : ((n : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
        rw [← Real.rpow_natCast ((n : ℝ) + 1) 2]
        exact Real.rpow_le_rpow_of_exponent_le
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
      have h_quad :
          ((n : ℝ) + 1) ^ 2 ≤ 4 * ((n : ℝ) + 1 / 2) * (((n + 1 : ℕ) : ℝ) + 1 / 2) := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact h_half.trans h_quad
    calc
      1 / (2 * ((n : ℝ) + 1 / 2) * (((n + 1 : ℕ) : ℝ) + 1 / 2))
        = 2 / (4 * ((n : ℝ) + 1 / 2) * (((n + 1 : ℕ) : ℝ) + 1 / 2)) := by
          field_simp
          norm_num
      _ ≤ 2 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      _ = 2 * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), div_eq_mul_inv]
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, p - 1 = q + 1 := ⟨p - 2, by omega⟩
    obtain ⟨C1, _, hC1⟩ := milgramConst_le_const_mul_sqrt q
    obtain ⟨C2, _, hC2⟩ := milgramConst_le_const_mul_sqrt (q + 1)
    let K : ℝ := ((p ! : ℝ) / 2 ^ p) * (2 * C1 + C2)
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (hp_sum.mul_left K)
    rw [hq, milgramConst_succ_left]
    have hden1 : (n : ℝ) + 1 ≤ (n : ℝ) + (p : ℝ) / 2 := by
      have hp2' : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp2
      linarith
    have hden2 : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2 := by
      have hp2' : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp2
      push_cast; linarith
    have hden3 : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) / 2 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) q]
    have hsplit :
        ((p ! : ℝ) / 2 ^ p) * (milgramConst n (q + 1) / ((n : ℝ) + (p : ℝ) / 2)) -
          ((p ! : ℝ) / 2 ^ p) *
            ((milgramConst n (q + 1) +
              milgramConst (n + 1) q / (((n + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) / 2)) /
              (((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2)) =
          ((p ! : ℝ) / 2 ^ p) *
            (milgramConst n (q + 1) /
                (((n : ℝ) + (p : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2)) -
              milgramConst (n + 1) q /
                ((((n + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) / 2) *
                  (((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2))) := by
      have ha : (n : ℝ) + (p : ℝ) / 2 ≠ 0 := by positivity
      have hb : ((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2 ≠ 0 := by positivity
      have hc : ((n + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) / 2 ≠ 0 := by positivity
      push_cast at ha hb hc ⊢
      field_simp
      ring
    rw [hsplit, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (p ! : ℝ) / 2 ^ p)]
    have hsqrt2 : (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      have hle : ((n + 1 : ℕ) : ℝ) + 1 ≤ 4 * ((n : ℝ) + 1) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      calc
        (((n + 1 : ℕ) : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (4 * ((n : ℝ) + 1)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hle (by norm_num)
        _ = (4 : ℝ) ^ (1 / 2 : ℝ) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) (by positivity)
        _ = 2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
          congr 1
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
            ← Real.rpow_mul (by norm_num)]
          norm_num
    have hterm1 :
        milgramConst n (q + 1) / (((n : ℝ) + (p : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2)) ≤
          C2 * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      have hk1 : 0 < (n : ℝ) + 1 := by positivity
      calc
        milgramConst n (q + 1) / (((n : ℝ) + (p : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2))
          ≤ (C2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) / (((n : ℝ) + 1) * ((n : ℝ) + 1)) :=
            div_le_div₀ (by positivity) (hC2 n) (by positivity)
              (mul_le_mul hden1 hden2 (by positivity) (by positivity))
        _ = C2 * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 2) := by ring
        _ = C2 * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
            congr 1
            rw [← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_sub hk1]
            norm_num
    have hterm2 :
        milgramConst (n + 1) q /
            ((((n + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2)) ≤
          2 * C1 * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      have hk1 : 0 < (n : ℝ) + 1 := by positivity
      calc
        milgramConst (n + 1) q /
            ((((n + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2))
          ≤ (C1 * (2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ))) / (((n : ℝ) + 1) * ((n : ℝ) + 1)) :=
            div_le_div₀ (by positivity)
              ((hC1 (n + 1)).trans (mul_le_mul_of_nonneg_left hsqrt2 (by positivity)))
              (by positivity) (mul_le_mul hden3 hden2 (by positivity) (by positivity))
        _ = 2 * C1 * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 2) := by ring
        _ = 2 * C1 * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
            congr 1
            rw [← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_sub hk1]
            norm_num
    have habs_le :
        |milgramConst n (q + 1) / (((n : ℝ) + (p : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2)) -
          milgramConst (n + 1) q /
            ((((n + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) / 2) *
              (((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2))| ≤
          (2 * C1 + C2) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (div_nonneg (milgramConst_nonneg _ _) (by positivity)),
        abs_of_nonneg (div_nonneg (milgramConst_nonneg _ _) (by positivity))]
      linarith
    calc
      ((p ! : ℝ) / 2 ^ p) *
          |milgramConst n (q + 1) /
              (((n : ℝ) + (p : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2)) -
            milgramConst (n + 1) q /
              ((((n + 1 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) / 2) *
                (((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2))|
        ≤ ((p ! : ℝ) / 2 ^ p) * ((2 * C1 + C2) * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left habs_le (by positivity)
      _ = K * ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by dsimp [K]; ring

/-- Endpoint-inclusive convergence of Milgram's series for $(\frac{\arctan x}{x})^p$: for every
$p \ge 1$ and $0 < |x| \le 1$ (including $x = \pm 1$),
$$\lim_{N \to \infty} \frac{p!}{2^p} \sum_{n=0}^{N-1} \frac{(-x^2)^n t_n(p - 1)}{n + p/2}
  = \left(\frac{\arctan x}{x}\right)^p.$$ -/
theorem tendsto_sum_arctan_div_pow_of_abs_le_one {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx0 : x ≠ 0)
    (hx : |x| ≤ 1) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ range N,
        ((p ! : ℝ) / 2 ^ p) *
          ((-x ^ 2) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)))
      atTop (𝓝 ((arctan x / x) ^ p)) := by
  rcases hx.lt_or_eq with hx_lt | hx_eq
  · exact (hasSum_arctan_div_pow hp hx0 hx_lt).tendsto_sum_nat
  · have hx2 : x ^ 2 = 1 := by
      rw [← sq_abs, hx_eq, one_pow]
    have hx_pm : x = 1 ∨ x = -1 := abs_eq zero_le_one |>.mp hx_eq
    have hL : (arctan x / x) ^ p = arctan 1 ^ p := by
      rcases hx_pm with rfl | rfl <;> simp [arctan_neg]
    have ha_sum : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        HasSum
          (fun n : ℕ ↦ (-1 : ℝ) ^ n *
            (((p ! : ℝ) / 2 ^ p) * (milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2))) * r ^ n)
          ((arctan (√r) / √r) ^ p) := by
      intro r hr
      have hy0 : √r ≠ 0 := (Real.sqrt_pos.mpr hr.1).ne'
      have hy_abs : |√r| < 1 := by
        rw [abs_of_nonneg (Real.sqrt_nonneg r), ← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt hr.1.le hr.2
      refine (hasSum_arctan_div_pow hp hy0 hy_abs).congr_fun fun n ↦ ?_
      rw [Real.sq_sqrt hr.1.le, neg_pow r n]
      ring
    have hf_cont : Tendsto (fun r : ℝ ↦ (arctan (√r) / √r) ^ p) (𝓝[<] 1) (𝓝 (arctan 1 ^ p)) := by
      have hsqrt : Tendsto Real.sqrt (𝓝[<] 1) (𝓝 1) := by
        simpa [Real.sqrt_one] using
          (Real.continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds
      have harctan : Tendsto (fun r : ℝ ↦ arctan (√r)) (𝓝[<] 1) (𝓝 (arctan 1)) := by
        simpa [Function.comp_def] using (continuous_arctan.tendsto 1).comp hsqrt
      have hq : Tendsto (fun r : ℝ ↦ arctan (√r) / √r) (𝓝[<] 1) (𝓝 (arctan 1 / 1)) :=
        (harctan.div hsqrt one_ne_zero).congr fun _ ↦ rfl
      simpa using (hq.pow p).congr fun _ ↦ rfl
    have hlim := tendsto_sum_powerSeries_neg_one_of_summable_diff
      (tendsto_milgram_coeff_zero p hp) (summable_abs_sub_milgram_coeff hp) ha_sum hf_cont
    rw [hL]
    refine hlim.congr fun N ↦ sum_congr rfl fun n _ ↦ ?_
    rw [hx2]
    ring

/-! ### Exterior Divergence and Differentiated Abel Limit -/

private lemma not_tendsto_sum_of_term_not_tendsto_zero {u : ℕ → ℝ}
    (hu : ¬ Tendsto u atTop (𝓝 0)) :
    ¬ ∃ L : ℝ, Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, u n) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  apply hu
  have hL1 : Tendsto (fun N : ℕ ↦ ∑ n ∈ range (N + 1), u n) atTop (𝓝 L) :=
    hL.comp (tendsto_add_atTop_nat 1)
  simpa [sum_range_succ] using hL1.sub hL

private lemma tendsto_add_div_const_mul_inv_pow_zero (c : ℝ) {a : ℝ} (ha : 1 < a) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + c) * a⁻¹ ^ n) atTop (𝓝 0) := by
  have ha0 : 0 < a := by linarith
  have hnorm : ‖a⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ ha
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * a⁻¹ ^ n) atTop (𝓝 0) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).tendsto_atTop_zero
  have h2 : Tendsto (fun n : ℕ ↦ c * a⁻¹ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ ha)).const_mul c
  simpa [add_mul] using h1.add h2

/-- Divergence of Milgram's series outside $[-1, 1]$: for $p \ge 1$ and $|x| > 1$, the partial
sums $\sum_{n=0}^{N-1} \frac{(-x^2)^n t_n(p - 1)}{n + p/2}$ do not converge. -/
theorem not_tendsto_milgram_series_of_one_lt {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 1 < |x|) :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ range N, (-x ^ 2) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2))
      atTop (𝓝 L) := by
  let u : ℕ → ℝ := fun n ↦ (-x ^ 2) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)
  refine not_tendsto_sum_of_term_not_tendsto_zero fun hu ↦ ?_
  have hx2 : 1 < x ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have hfac : Tendsto (fun n : ℕ ↦ ((n : ℝ) + (p : ℝ) / 2) * (x ^ 2)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_add_div_const_mul_inv_pow_zero ((p : ℝ) / 2) hx2
  have hprod : Tendsto (fun n : ℕ ↦ |u n * (((n : ℝ) + (p : ℝ) / 2) * (x ^ 2)⁻¹ ^ n)|)
      atTop (𝓝 0) := by
    simpa using (hu.mul hfac).abs
  have hge : ∀ n : ℕ, milgramConst 0 (p - 1) ≤
      |u n * (((n : ℝ) + (p : ℝ) / 2) * (x ^ 2)⁻¹ ^ n)| := fun n ↦ by
    have hx2_ne : x ^ 2 ≠ 0 := by linarith
    have hden : (n : ℝ) + (p : ℝ) / 2 ≠ 0 := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
      positivity
    have heq : u n * (((n : ℝ) + (p : ℝ) / 2) * (x ^ 2)⁻¹ ^ n) =
        (-1 : ℝ) ^ n * milgramConst n (p - 1) := by
      dsimp [u]
      have hcancel : (x ^ 2) ^ n * (x ^ 2)⁻¹ ^ n = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hx2_ne, one_pow]
      rw [neg_pow (x ^ 2) n]
      calc
        (-1 : ℝ) ^ n * (x ^ 2) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2) *
            (((n : ℝ) + (p : ℝ) / 2) * (x ^ 2)⁻¹ ^ n)
          = (-1 : ℝ) ^ n * milgramConst n (p - 1) * ((x ^ 2) ^ n * (x ^ 2)⁻¹ ^ n) *
              (((n : ℝ) + (p : ℝ) / 2) / ((n : ℝ) + (p : ℝ) / 2)) := by ring
        _ = (-1 : ℝ) ^ n * milgramConst n (p - 1) := by
            rw [hcancel, div_self hden, mul_one, mul_one]
    rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (milgramConst_nonneg n (p - 1))]
    exact milgramConst_mono_left (Nat.zero_le n) (p - 1)
  have hle0 : milgramConst 0 (p - 1) ≤ 0 := ge_of_tendsto hprod (Eventually.of_forall hge)
  linarith [milgramConst_pos 0 (p - 1)]

/-- Divergence of the termwise differentiated Milgram series on $|x| \ge 1$: for $p \ge 1$ and
$|x| \ge 1$, the partial sums $\sum_{n=0}^{N-1} \frac{n (-x^2)^n t_n(p - 1)}{n + p/2}$ do not
converge. -/
theorem not_tendsto_diff_milgram_series_of_one_le {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : 1 ≤ |x|) :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ range N,
        (n : ℝ) * (-x ^ 2) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2))
      atTop (𝓝 L) := by
  let u : ℕ → ℝ := fun n ↦
    (n : ℝ) * (-x ^ 2) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)
  refine not_tendsto_sum_of_term_not_tendsto_zero fun hu ↦ ?_
  have hx2 : 1 ≤ x ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  let c : ℝ := milgramConst 0 (p - 1) / (1 + (p : ℝ) / 2)
  have hc_pos : 0 < c := div_pos (milgramConst_pos 0 (p - 1)) (by positivity)
  have habs_ge : ∀ᶠ n : ℕ in atTop, c ≤ |u n| := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hden_pos : 0 < (n : ℝ) + (p : ℝ) / 2 := by positivity
    rw [show u n = (-1 : ℝ) ^ n * ((n : ℝ) * (x ^ 2) ^ n * milgramConst n (p - 1) /
        ((n : ℝ) + (p : ℝ) / 2)) by dsimp [u]; rw [neg_pow (x ^ 2) n]; ring]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (pow_nonneg (sq_nonneg x) n)) (milgramConst_nonneg n (p - 1))) hden_pos.le)]
    have hx_pow : 1 ≤ (x ^ 2) ^ n := one_le_pow₀ hx2
    have hratio : 1 / (1 + (p : ℝ) / 2) ≤ (n : ℝ) / ((n : ℝ) + (p : ℝ) / 2) := by
      have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith
    have hmc := milgramConst_mono_left (Nat.zero_le n) (p - 1)
    calc
      c = milgramConst 0 (p - 1) * (1 / (1 + (p : ℝ) / 2)) := by dsimp [c]; ring
      _ ≤ milgramConst n (p - 1) * ((n : ℝ) / ((n : ℝ) + (p : ℝ) / 2)) :=
          mul_le_mul hmc hratio (by positivity) (milgramConst_nonneg n (p - 1))
      _ ≤ (n : ℝ) * (x ^ 2) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2) := by
          rw [show (n : ℝ) * (x ^ 2) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2) =
              (x ^ 2) ^ n * (milgramConst n (p - 1) * ((n : ℝ) / ((n : ℝ) + (p : ℝ) / 2))) by ring]
          exact le_mul_of_one_le_left
            (mul_nonneg (milgramConst_nonneg n (p - 1)) (by positivity)) hx_pow
  have hu_abs : Tendsto (fun n : ℕ ↦ |u n|) atTop (𝓝 0) := by
    simpa using hu.abs
  have hle0 : c ≤ 0 := ge_of_tendsto hu_abs habs_ge
  linarith

private lemma hasDerivAt_tsum_milgram_neg {p : ℕ} (hp : 1 ≤ p) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    let g' : ℕ → ℝ → ℝ := fun n y ↦
      -(n : ℝ) * (-y) ^ (n - 1) * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)
    Summable (fun n ↦ g' n r) ∧
      HasDerivAt (fun y : ℝ ↦ ∑' n : ℕ, (-y) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2))
        (∑' n, g' n r) r := by
  let g : ℕ → ℝ → ℝ := fun n y ↦ (-y) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)
  let g' : ℕ → ℝ → ℝ := fun n y ↦
    -(n : ℝ) * (-y) ^ (n - 1) * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)
  let R : ℝ := (r + 1) / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith [hr.1]
  have hR_lt : R < 1 := by dsimp [R]; linarith [hr.2]
  let t : Set ℝ := Set.Ioo (-R) R
  have hr_mem : r ∈ t := ⟨by linarith [hr.1], by dsimp [R]; linarith [hr.2]⟩
  have hderiv_g : ∀ n y, y ∈ t → HasDerivAt (g n) (g' n y) y := fun n y _ ↦ by
    cases n with
    | zero =>
      have hconst : g 0 = fun _ ↦ milgramConst 0 (p - 1) / (0 + (p : ℝ) / 2) := by
        ext z; simp [g]
      rw [hconst]
      simpa [g'] using hasDerivAt_const y (milgramConst 0 (p - 1) / (0 + (p : ℝ) / 2))
    | succ n =>
      have hpow : HasDerivAt (fun z : ℝ ↦ (-z) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (-y) ^ n * (-1)) y := by
        simpa [Nat.add_sub_cancel] using (hasDerivAt_id' y).neg.fun_pow (n + 1)
      have hsc := (hpow.mul_const (milgramConst (n + 1) (p - 1))).div_const
        (((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2)
      exact hsc.congr_deriv (by dsimp [g']; ring)
  let u : ℕ → ℝ := fun n ↦
    (2 : ℝ) ^ (p - 1) * 2 * ((n : ℝ) * ((n : ℝ) + 1) ^ (p - 1) * R ^ (n - 1))
  have hu_sum : Summable u := by
    have h1 : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ p * R ^ m :=
      summable_nat_add_one_pow_mul_geometric p hR_pos.le hR_lt
    have h1_scaled : Summable fun m : ℕ ↦
        ((2 : ℝ) ^ (p - 1) * 2 * (2 : ℝ) ^ (p - 1)) * (((m : ℝ) + 1) ^ p * R ^ m) :=
      h1.mul_left _
    have hu_succ : Summable fun m : ℕ ↦ u (m + 1) := by
      refine Summable.of_nonneg_of_le (fun m ↦ by dsimp [u]; positivity [hR_pos.le])
        (fun m ↦ ?_) h1_scaled
      dsimp [u]
      have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
      have hm2 : ((m + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hpow_le : (((m + 1 : ℕ) : ℝ) + 1) ^ (p - 1) ≤
          (2 : ℝ) ^ (p - 1) * ((m : ℝ) + 1) ^ (p - 1) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hm2 (p - 1)
      have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
      have hR_nn : 0 ≤ R ^ m := pow_nonneg hR_pos.le m
      calc
        (2 : ℝ) ^ (p - 1) * 2 *
            (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) ^ (p - 1) * R ^ m)
          ≤ (2 : ℝ) ^ (p - 1) * 2 *
              (((m : ℝ) + 1) * ((2 : ℝ) ^ (p - 1) * ((m : ℝ) + 1) ^ (p - 1)) * R ^ m) := by
            rw [hm1] at hpow_le ⊢; gcongr
        _ = ((2 : ℝ) ^ (p - 1) * 2 * (2 : ℝ) ^ (p - 1)) * (((m : ℝ) + 1) ^ p * R ^ m) := by
            conv_rhs => enter [2, 1]; rw [hp_eq, pow_succ']
            ring
    exact (summable_nat_add_iff 1).mp hu_succ
  have hbound : ∀ n y, y ∈ t → ‖g' n y‖ ≤ u n := fun n y hy ↦ by
    cases n with
    | zero => simp [g', u]
    | succ n =>
      have hyR : |y| ≤ R := (abs_lt.mpr hy).le
      have hden : (1 / 2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2 := by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [Real.norm_eq_abs]; dsimp [g', u]
      rw [abs_div, abs_mul, abs_mul, abs_neg, abs_pow, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)),
        abs_of_nonneg (milgramConst_nonneg (n + 1) (p - 1)),
        abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2)]
      have hpow_y : |y| ^ n ≤ R ^ n := pow_le_pow_left₀ (abs_nonneg y) hyR n
      have hmc : milgramConst (n + 1) (p - 1) ≤
          (2 : ℝ) ^ (p - 1) * (((n + 1 : ℕ) : ℝ) + 1) ^ (p - 1) := by
        simpa using milgramConst_le_two_pow_mul_nat_add_one_pow (n + 1) (p - 1)
      have hnum : ((n + 1 : ℕ) : ℝ) * |y| ^ n * milgramConst (n + 1) (p - 1) ≤
          ((n + 1 : ℕ) : ℝ) * R ^ n *
            ((2 : ℝ) ^ (p - 1) * (((n + 1 : ℕ) : ℝ) + 1) ^ (p - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hpow_y (by positivity)) hmc
          (milgramConst_nonneg _ _) (by positivity)
      calc
        ((n + 1 : ℕ) : ℝ) * |y| ^ n * milgramConst (n + 1) (p - 1) /
            (((n + 1 : ℕ) : ℝ) + (p : ℝ) / 2)
          ≤ ((n + 1 : ℕ) : ℝ) * R ^ n *
              ((2 : ℝ) ^ (p - 1) * (((n + 1 : ℕ) : ℝ) + 1) ^ (p - 1)) / (1 / 2 : ℝ) :=
            div_le_div₀ (by positivity) hnum (by norm_num) hden
        _ = (2 : ℝ) ^ (p - 1) * 2 *
              (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) ^ (p - 1) * R ^ n) := by ring
  have hg0_sum : Summable fun n ↦ g n 0 := by
    have h0 : ∀ n ≥ 1, g n 0 = 0 := fun n hn ↦ by
      dsimp [g]; rw [neg_zero, zero_pow (by omega), zero_mul, zero_div]
    exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦
      h0 n (Nat.one_le_iff_ne_zero.mpr (by simpa using hn))
  exact ⟨.of_norm_bounded hu_sum fun n ↦ hbound n r hr_mem,
    hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
      hderiv_g hbound ⟨by linarith, hR_pos⟩ hg0_sum hr_mem⟩

private lemma tsum_diff_milgram_series_eq_of_mem_Ioo {p : ℕ} (hp : 1 ≤ p)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∑' n : ℕ, (n : ℝ) * (-r) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)) =
      (2 : ℝ) ^ (p - 1) / ((p - 1)! : ℝ) *
        (arctan (√r) / √r) ^ (p - 1) * ((1 + r)⁻¹ - arctan (√r) / √r) := by
  let S : ℝ → ℝ := fun y ↦ ∑' n : ℕ, (-y) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)
  obtain ⟨hsum_g', hS_deriv⟩ := hasDerivAt_tsum_milgram_neg hp hr
  have hclosed : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      S y = (2 : ℝ) ^ p / (p ! : ℝ) * (arctan (√y) / √y) ^ p := fun y hy ↦ by
    have hy0 : √y ≠ 0 := (Real.sqrt_pos.mpr hy.1).ne'
    have hy_abs : |√y| < 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg y), ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hy.1.le hy.2
    have hs := (hasSum_arctan_div_pow hp hy0 hy_abs).mul_left ((2 : ℝ) ^ p / (p ! : ℝ))
    have hfac : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    have hsimp : (2 : ℝ) ^ p / (p ! : ℝ) * (arctan (√y) / √y) ^ p =
        ∑' n : ℕ, (-y) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2) := by
      rw [← hs.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      rw [Real.sq_sqrt hy.1.le]
      field_simp [hfac]
    exact hsimp.symm
  have hS_eq : S =ᶠ[𝓝 r] fun y : ℝ ↦ (2 : ℝ) ^ p / (p ! : ℝ) * (arctan (√y) / √y) ^ p := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with y hy
    exact hclosed y hy
  have hr_pos : 0 < r := hr.1
  have hsqrt_d : HasDerivAt Real.sqrt (1 / (2 * √r)) r := Real.hasDerivAt_sqrt hr_pos.ne'
  have harctan_d : HasDerivAt (fun y : ℝ ↦ arctan (√y)) ((1 + r)⁻¹ * (1 / (2 * √r))) r := by
    have h := (hasDerivAt_arctan' (√r)).comp r hsqrt_d
    simpa [Function.comp_def, Real.sq_sqrt hr_pos.le] using h
  have hq_d : HasDerivAt (fun y : ℝ ↦ arctan (√y) / √y)
      ((1 / (2 * r)) * ((1 + r)⁻¹ - arctan (√r) / √r)) r := by
    have hsqrt_ne : √r ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    have hd := harctan_d.div hsqrt_d hsqrt_ne
    refine hd.congr_deriv ?_
    rw [Real.sq_sqrt hr_pos.le]
    field_simp [hsqrt_ne, hr_pos.ne']
  have hrhs_d : HasDerivAt (fun y : ℝ ↦ (2 : ℝ) ^ p / (p ! : ℝ) * (arctan (√y) / √y) ^ p)
      ((2 : ℝ) ^ p / (p ! : ℝ) *
        ((p : ℝ) * (arctan (√r) / √r) ^ (p - 1) *
          ((1 / (2 * r)) * ((1 + r)⁻¹ - arctan (√r) / √r)))) r :=
    (hq_d.pow p).const_mul ((2 : ℝ) ^ p / (p ! : ℝ))
  have hd_eq := ((hS_deriv.congr_of_eventuallyEq hS_eq.symm).unique hrhs_d)
  have hmul_r : r * (∑' n : ℕ,
      -(n : ℝ) * (-r) ^ (n - 1) * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)) =
      r * ((2 : ℝ) ^ p / (p ! : ℝ) *
        ((p : ℝ) * (arctan (√r) / √r) ^ (p - 1) *
          ((1 / (2 * r)) * ((1 + r)⁻¹ - arctan (√r) / √r)))) := by
    simpa using congrArg (r * ·) hd_eq
  have h_lhs : r * (∑' n : ℕ,
      -(n : ℝ) * (-r) ^ (n - 1) * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)) =
      ∑' n : ℕ, (n : ℝ) * (-r) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2) := by
    rw [← (by simpa using hsum_g' : Summable fun n : ℕ ↦
      -(n : ℝ) * (-r) ^ (n - 1) * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2)).tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, pow_succ (-r) n]
      ring
  have h_rhs : r * ((2 : ℝ) ^ p / (p ! : ℝ) *
      ((p : ℝ) * (arctan (√r) / √r) ^ (p - 1) *
        ((1 / (2 * r)) * ((1 + r)⁻¹ - arctan (√r) / √r)))) =
      (2 : ℝ) ^ (p - 1) / ((p - 1)! : ℝ) *
        (arctan (√r) / √r) ^ (p - 1) * ((1 + r)⁻¹ - arctan (√r) / √r) := by
    have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
    have hcast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast hp_eq.symm
    have hfac : (p ! : ℝ) = (p : ℝ) * ((p - 1)! : ℝ) := by
      conv_lhs => rw [hp_eq, Nat.factorial_succ]
      push_cast
      rw [hcast]
    have h2p : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
      conv_lhs => rw [hp_eq, pow_succ']
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_ne : ((p - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac, h2p]
    field_simp [hr_pos.ne', hp_ne, hfac_ne]
  linarith

/-- Radial Abel limit of the termwise differentiated Milgram series as $r \to 1^-$:
$$\lim_{r \to 1^-} \sum_{n=0}^\infty \frac{n (-r)^n t_n(p - 1)}{n + p/2}
  = \frac{2^{p-1}}{(p - 1)!} \left(\frac{1}{2}\left(\frac{\pi}{4}\right)^{p - 1}
    - \left(\frac{\pi}{4}\right)^p\right).$$ -/
theorem tendsto_tsum_diff_milgram_series_nhdsWithin_lt {p : ℕ} (hp : 1 ≤ p) :
    Tendsto
      (fun r : ℝ ↦ ∑' n : ℕ, (n : ℝ) * (-r) ^ n * milgramConst n (p - 1) / ((n : ℝ) + (p : ℝ) / 2))
      (𝓝[<] 1)
      (𝓝 ((2 : ℝ) ^ (p - 1) / ((p - 1)! : ℝ) *
        (1 / 2 * (π / 4) ^ (p - 1) - (π / 4) ^ p))) := by
  have hcont : Tendsto
      (fun r : ℝ ↦ (2 : ℝ) ^ (p - 1) / ((p - 1)! : ℝ) *
        (arctan (√r) / √r) ^ (p - 1) * ((1 + r)⁻¹ - arctan (√r) / √r))
      (𝓝[<] 1)
      (𝓝 ((2 : ℝ) ^ (p - 1) / ((p - 1)! : ℝ) * (1 / 2 * (π / 4) ^ (p - 1) - (π / 4) ^ p))) := by
    have hsqrt : Tendsto Real.sqrt (𝓝[<] 1) (𝓝 1) := by
      simpa [Real.sqrt_one] using
        (Real.continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds
    have harctan : Tendsto (fun r : ℝ ↦ arctan (√r)) (𝓝[<] 1) (𝓝 (π / 4)) := by
      simpa [Function.comp_def, arctan_one] using (continuous_arctan.tendsto 1).comp hsqrt
    have hq : Tendsto (fun r : ℝ ↦ arctan (√r) / √r) (𝓝[<] 1) (𝓝 (π / 4)) := by
      rw [show (π / 4 : ℝ) = π / 4 / 1 by norm_num]
      exact (harctan.div hsqrt one_ne_zero).congr fun _ ↦ rfl
    have hinv : Tendsto (fun r : ℝ ↦ (1 + r)⁻¹) (𝓝[<] 1) (𝓝 (1 / 2 : ℝ)) := by
      have h1 : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] 1) (𝓝 2) := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num]
        exact (((continuous_const.add continuous_id :
          Continuous fun r : ℝ ↦ 1 + r).tendsto 1).mono_left nhdsWithin_le_nhds).congr
            fun _ ↦ rfl
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num]
      exact (h1.inv₀ two_ne_zero).congr fun _ ↦ rfl
    have hlim := ((hq.pow (p - 1)).const_mul ((2 : ℝ) ^ (p - 1) / ((p - 1)! : ℝ))).mul (hinv.sub hq)
    rw [show (2 : ℝ) ^ (p - 1) / ((p - 1)! : ℝ) * (1 / 2 * (π / 4) ^ (p - 1) - (π / 4) ^ p) =
        (2 : ℝ) ^ (p - 1) / ((p - 1)! : ℝ) * (π / 4) ^ (p - 1) * (1 / 2 - π / 4) by
      have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
      conv_lhs => enter [2, 2]; rw [hp_eq, pow_succ]
      ring]
    exact hlim.congr fun _ ↦ rfl
  refine hcont.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with r hr
  exact (tsum_diff_milgram_series_eq_of_mem_Ioo hp hr).symm

/-! ### Odd-Harmonic Arctangent Expansions -/

/-- Odd-harmonic power series expansion for $(\arctan x)^2$: for $|x| < 1$,
$$(\arctan x)^2 = \sum_{n=0}^\infty \frac{(-1)^n h_{n+1, 1}}{n + 1} x^{2n + 2}.$$ -/
theorem hasSum_arctan_sq {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 * x ^ (2 * n + 2) / ((n : ℝ) + 1))
      (arctan x ^ 2) := by
  refine (hasSum_arctan_pow_milgram (p := 2) (by decide) hx).congr_fun fun n ↦ ?_
  rw [show (2 - 1 : ℕ) = 1 by rfl, milgramConst_one_right]
  norm_num [Nat.factorial]
  ring

/-- Endpoint-inclusive convergence of the odd-harmonic series for $(\arctan x)^2$: for
$|x| \le 1$,
$$\lim_{N \to \infty} \sum_{n=0}^{N-1} \frac{(-1)^n h_{n+1, 1}}{n + 1} x^{2n + 2}
  = (\arctan x)^2.$$ -/
theorem tendsto_sum_arctan_sq_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ range N,
        (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 * x ^ (2 * n + 2) / ((n : ℝ) + 1))
      atTop (𝓝 (arctan x ^ 2)) := by
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · have h := (tendsto_sum_arctan_div_pow_of_abs_le_one (p := 2) (by decide) hx0 hx).mul_const
      (x ^ 2)
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hx0)] at h
    refine h.congr fun N ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [show (2 - 1 : ℕ) = 1 by rfl, milgramConst_one_right, neg_pow (x ^ 2) n, ← pow_mul,
      pow_add x (2 * n) 2]
    norm_num [Nat.factorial]
    ring

/-- Odd-harmonic power series expansion for $(\arctan x)^3$: for $|x| < 1$,
$$(\arctan x)^3 = 3 \sum_{n=0}^\infty \frac{(-1)^n}{2n + 3}
  \left(\sum_{i=1}^{n+1} \frac{h_{i, 1}}{i}\right) x^{2n + 3}.$$ -/
theorem hasSum_arctan_cube {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦
        3 * (-1 : ℝ) ^ n * (∑ i ∈ Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) *
          x ^ (2 * n + 3) / (2 * (n : ℝ) + 3))
      (arctan x ^ 3) := by
  refine (hasSum_arctan_pow_milgram (p := 3) (by decide) hx).congr_fun fun n ↦ ?_
  rw [show (3 - 1 : ℕ) = 2 by rfl, milgramConst_two_right]
  have hn : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have hn' : (n : ℝ) + (3 : ℝ) / 2 ≠ 0 := by positivity
  norm_num [Nat.factorial]
  field_simp
  ring

/-- Endpoint-inclusive convergence of the odd-harmonic series for $(\arctan x)^3$: for $|x| \le 1$,
$$\lim_{N \to \infty} 3 \sum_{n=0}^{N-1} \frac{(-1)^n}{2n + 3}
  \left(\sum_{i=1}^{n+1} \frac{h_{i, 1}}{i}\right) x^{2n + 3} = (\arctan x)^3.$$ -/
theorem tendsto_sum_arctan_cube_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    Tendsto
      (fun N : ℕ ↦ ∑ n ∈ range N,
        3 * (-1 : ℝ) ^ n * (∑ i ∈ Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) *
          x ^ (2 * n + 3) / (2 * (n : ℝ) + 3))
      atTop (𝓝 (arctan x ^ 3)) := by
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · have h := (tendsto_sum_arctan_div_pow_of_abs_le_one (p := 3) (by decide) hx0 hx).mul_const
      (x ^ 3)
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hx0)] at h
    refine h.congr fun N ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [show (3 - 1 : ℕ) = 2 by rfl, milgramConst_two_right, neg_pow (x ^ 2) n, ← pow_mul,
      pow_add x (2 * n) 3]
    have hn : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    have hn' : (n : ℝ) + (3 : ℝ) / 2 ≠ 0 := by positivity
    norm_num [Nat.factorial]
    field_simp
    ring

/-- Odd-harmonic power series expansion for $\frac{\arctan x}{1 + x^2}$: for $|x| < 1$,
$$\frac{\arctan x}{1 + x^2} = \sum_{n=0}^\infty (-1)^n h_{n+1, 1} x^{2n + 1}.$$ -/
theorem hasSum_arctan_div_one_add_sq {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 * x ^ (2 * n + 1))
      (arctan x / (1 + x ^ 2)) := by
  have hx_norm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs]
  let F : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m * x ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)
  let G : ℕ → ℝ := fun k ↦ (-x ^ 2) ^ k
  have hF_norm : Summable fun m ↦ ‖F m‖ := by
    have hgeom : Summable fun m : ℕ ↦ |x| * (x ^ 2) ^ m :=
      (summable_geometric_of_lt_one (sq_nonneg x)
        (by rw [← sq_abs]; nlinarith [abs_nonneg x])).mul_left |x|
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hgeom
    rw [Real.norm_eq_abs]
    dsimp [F]
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_pow, abs_of_pos (by positivity : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ)),
      pow_add, pow_one, pow_mul, sq_abs]
    calc
      (x ^ 2) ^ m * |x| / ((2 * m + 1 : ℕ) : ℝ) ≤ (x ^ 2) ^ m * |x| / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one
          (Nat.one_le_cast.mpr (by omega))
      _ = |x| * (x ^ 2) ^ m := by ring
  have hx2_norm : ‖-x ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_neg, abs_sq, ← sq_abs]
    nlinarith [abs_nonneg x]
  have hG_norm : Summable fun k ↦ ‖G k‖ := by
    simpa [G, norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hx2_norm
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hF_norm hG_norm
  have hF_val : (∑' m, F m) = arctan x := (Real.hasSum_arctan hx_norm).tsum_eq
  have hG_val : (∑' k, G k) = (1 + x ^ 2)⁻¹ := by
    simpa [G, sub_neg_eq_add] using tsum_geometric_of_norm_lt_one hx2_norm
  rw [hF_val, hG_val, ← div_eq_mul_inv] at hcauchy
  refine hcauchy.congr_fun fun n ↦ ?_
  have hfactor : ∀ m ∈ range (n + 1), F m * G (n - m) =
      (-1 : ℝ) ^ n * x ^ (2 * n + 1) * (1 / (2 * (m : ℝ) + 1)) := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    dsimp [F, G]
    rw [neg_pow (x ^ 2) (n - m), ← pow_mul,
      show (-1 : ℝ) ^ m * x ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ) *
          ((-1 : ℝ) ^ (n - m) * x ^ (2 * (n - m))) =
        ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (n - m)) * (x ^ (2 * m + 1) * x ^ (2 * (n - m))) *
          (1 / ((2 * m + 1 : ℕ) : ℝ)) by ring]
    rw [← pow_add (-1 : ℝ) m (n - m), Nat.add_sub_of_le hmn,
      ← pow_add x (2 * m + 1) (2 * (n - m)), show 2 * m + 1 + 2 * (n - m) = 2 * n + 1 by omega]
    push_cast
    rfl
  rw [sum_congr rfl hfactor, ← mul_sum, Harmonic.oddHarmonic_eq_sum_range]
  simp_rw [Real.rpow_neg_one, one_div]
  ring

/-- Divergence of the odd-harmonic series for $(\arctan x)^2$ outside $[-1, 1]$: for $|x| > 1$,
the partial sums $\sum_{n=0}^{N-1} \frac{(-1)^n h_{n+1, 1}}{n + 1} x^{2n + 2}$ do not converge. -/
theorem not_tendsto_arctan_sq_series_of_one_lt {x : ℝ} (hx : 1 < |x|) :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ range N,
        (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 * x ^ (2 * n + 2) / ((n : ℝ) + 1))
      atTop (𝓝 L) := by
  let u : ℕ → ℝ := fun n ↦
    (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 * x ^ (2 * n + 2) / ((n : ℝ) + 1)
  refine not_tendsto_sum_of_term_not_tendsto_zero fun hu ↦ ?_
  have hx2 : 1 < x ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have hfac : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (x ^ 2)⁻¹ ^ (n + 1)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (x ^ 2)⁻¹ ^ n * (x ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_add_div_const_mul_inv_pow_zero 1 hx2).mul_const (x ^ 2)⁻¹
    refine h.congr fun n ↦ ?_
    rw [pow_succ]
    ring
  have hprod : Tendsto (fun n : ℕ ↦ |u n * (((n : ℝ) + 1) * (x ^ 2)⁻¹ ^ (n + 1))|)
      atTop (𝓝 0) := by
    simpa using (hu.mul hfac).abs
  have hge : ∀ n : ℕ, 1 ≤ |u n * (((n : ℝ) + 1) * (x ^ 2)⁻¹ ^ (n + 1))| := fun n ↦ by
    have hx2_ne : x ^ 2 ≠ 0 := by linarith
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have heq : u n * (((n : ℝ) + 1) * (x ^ 2)⁻¹ ^ (n + 1)) =
        (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 := by
      dsimp [u]
      have hcancel : (x ^ 2) ^ (n + 1) * (x ^ 2)⁻¹ ^ (n + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hx2_ne, one_pow]
      rw [show 2 * n + 2 = 2 * (n + 1) by omega, pow_mul]
      calc
        (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 * (x ^ 2) ^ (n + 1) / ((n : ℝ) + 1) *
            (((n : ℝ) + 1) * (x ^ 2)⁻¹ ^ (n + 1))
          = (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 *
              ((x ^ 2) ^ (n + 1) * (x ^ 2)⁻¹ ^ (n + 1)) * (((n : ℝ) + 1) / ((n : ℝ) + 1)) := by ring
        _ = (-1 : ℝ) ^ n * Harmonic.oddHarmonic (n + 1) 1 := by
            rw [hcancel, div_self hn1, mul_one, mul_one]
    rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Harmonic.oddHarmonic_nonneg (n + 1) 1)]
    simpa using Harmonic.oddHarmonic_mono_left (Nat.succ_pos n) 1
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hprod (Eventually.of_forall hge)
  linarith

/-- Divergence of the odd-harmonic series for $(\arctan x)^3$ outside $[-1, 1]$: for $|x| > 1$,
the partial sums $3 \sum_{n=0}^{N-1} \frac{(-1)^n}{2n + 3}
\left(\sum_{i=1}^{n+1} \frac{h_{i, 1}}{i}\right) x^{2n + 3}$ do not converge. -/
theorem not_tendsto_arctan_cube_series_of_one_lt {x : ℝ} (hx : 1 < |x|) :
    ¬ ∃ L : ℝ, Tendsto
      (fun N : ℕ ↦ ∑ n ∈ range N,
        3 * (-1 : ℝ) ^ n * (∑ i ∈ Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) *
          x ^ (2 * n + 3) / (2 * (n : ℝ) + 3))
      atTop (𝓝 L) := by
  let u : ℕ → ℝ := fun n ↦
    3 * (-1 : ℝ) ^ n * (∑ i ∈ Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) *
      x ^ (2 * n + 3) / (2 * (n : ℝ) + 3)
  refine not_tendsto_sum_of_term_not_tendsto_zero fun hu ↦ ?_
  have hx2 : 1 < x ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have hfac : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) + 3) * (x ^ 2)⁻¹ ^ (n + 1)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ 2 * (x ^ 2)⁻¹ * (((n : ℝ) + 3 / 2) * (x ^ 2)⁻¹ ^ n))
        atTop (𝓝 0) := by
      simpa using (tendsto_add_div_const_mul_inv_pow_zero (3 / 2 : ℝ) hx2).const_mul (2 * (x ^ 2)⁻¹)
    refine h.congr fun n ↦ ?_
    rw [pow_succ]
    ring
  have hprod : Tendsto (fun n : ℕ ↦ |u n * ((2 * (n : ℝ) + 3) * (x ^ 2)⁻¹ ^ (n + 1))|)
      atTop (𝓝 0) := by
    simpa using (hu.mul hfac).abs
  have hge : ∀ n : ℕ, 3 ≤ |u n * ((2 * (n : ℝ) + 3) * (x ^ 2)⁻¹ ^ (n + 1))| := fun n ↦ by
    have hx2_ne : x ^ 2 ≠ 0 := by linarith
    have hn3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    have heq : u n * ((2 * (n : ℝ) + 3) * (x ^ 2)⁻¹ ^ (n + 1)) =
        3 * (-1 : ℝ) ^ n * x * (∑ i ∈ Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) := by
      dsimp [u]
      have hcancel : (x ^ 2) ^ (n + 1) * (x ^ 2)⁻¹ ^ (n + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hx2_ne, one_pow]
      rw [show 2 * n + 3 = 2 * (n + 1) + 1 by omega, pow_add, pow_one, pow_mul]
      calc
        3 * (-1 : ℝ) ^ n * (∑ i ∈ Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) *
            ((x ^ 2) ^ (n + 1) * x) / (2 * (n : ℝ) + 3) *
            ((2 * (n : ℝ) + 3) * (x ^ 2)⁻¹ ^ (n + 1))
          = 3 * (-1 : ℝ) ^ n * x *
              (∑ i ∈ Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) *
              ((x ^ 2) ^ (n + 1) * (x ^ 2)⁻¹ ^ (n + 1)) *
              ((2 * (n : ℝ) + 3) / (2 * (n : ℝ) + 3)) := by ring
        _ = 3 * (-1 : ℝ) ^ n * x *
              (∑ i ∈ Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ)) := by
            rw [hcancel, div_self hn3, mul_one, mul_one]
    have hsum_ge : 1 ≤ ∑ i ∈ Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ) := by
      have hle := single_le_sum (f := fun i : ℕ ↦ Harmonic.oddHarmonic i 1 / (i : ℝ))
        (fun i _ ↦ div_nonneg (Harmonic.oddHarmonic_nonneg i 1) (Nat.cast_nonneg i))
        (mem_Icc.mpr ⟨le_rfl, Nat.succ_pos n⟩)
      simpa using hle
    have hsum_nonneg : 0 ≤ ∑ i ∈ Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ) := by linarith
    rw [heq, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow,
      abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg hsum_nonneg]
    have hx_le : 1 ≤ |x| := hx.le
    calc
      (3 : ℝ) = 3 * 1 * 1 := by ring
      _ ≤ 3 * |x| * ∑ i ∈ Icc 1 (n + 1), Harmonic.oddHarmonic i 1 / (i : ℝ) := by gcongr
  have hle0 : (3 : ℝ) ≤ 0 := ge_of_tendsto hprod (Eventually.of_forall hge)
  linarith

end Real
