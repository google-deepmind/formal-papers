/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Cantor Series Representations on the Unit Interval

Given a variable sequence of integer radices $m : \mathbb{N} \to \mathbb{N}$ with $m_i \ge 2$,
Georg Cantor introduced in 1869 the mixed-radix series representation
$$\alpha = \sum_{j=0}^{\infty} \frac{d_j}{m_0 m_1 \cdots m_j}, \qquad 0 \le d_j < m_j,$$
for real numbers $\alpha \in [0, 1]$. This module develops the base-product arithmetic, telescoping
maximal-digit tails, summability, canonical greedy digit extraction `PaperLib.Real.cantorDigit`,
existence and uniqueness of proper Cantor expansions on $[0, 1)$, half-open cylinder partitions
`PaperLib.Real.cantorCylinder`, and the computable mixed-radix prefix bijection
`PaperLib.Real.cantorPrefixEquiv`. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Real.cantorBaseProd`: the partial base product $B_n(m) = \prod_{i=0}^{n-1} m_i$.
* `PaperLib.Real.cantorSeriesSum`: the real Cantor series evaluation
  $\sum_{j=0}^{\infty} d_j / B_{j+1}(m)$.
* `PaperLib.Real.cantorDigit`: the canonical greedy Cantor digit sequence $c_j(m, \alpha)$.
* `PaperLib.Real.cantorCylinder`: the $(n, j)$-th half-open Cantor cylinder interval
  $[j / B_n(m), (j + 1) / B_n(m))$.
* `PaperLib.Real.cantorPrefixEncode`, `PaperLib.Real.cantorPrefixEquiv`: mixed-radix prefix
  integer encoding and computable equivalence
  `((i : Fin n) → Fin (m i)) ≃ Fin (cantorBaseProd m n)`.

## Main results

* `PaperLib.Real.cantorBaseProd_pos`, `PaperLib.Real.cantorBaseProd_dvd_of_le`,
  `PaperLib.Real.two_pow_le_cantorBaseProd`, `PaperLib.Real.tendsto_inv_cantorBaseProd_atTop`:
  positivity, divisibility monotonicity, exponential growth $2^n \le B_n(m)$, and convergence
  $B_n(m)^{-1} \to 0$.
* `PaperLib.Real.summable_cantorSeries`, `PaperLib.Real.tsum_cantor_tail_max`,
  `PaperLib.Real.tsum_cantor_tail_le`, `PaperLib.Real.tsum_cantor_tail_lt`,
  `PaperLib.Real.cantorSeriesSum_le_one`, `PaperLib.Real.cantorSeriesSum_lt_one`,
  `PaperLib.Real.cantorSeriesSum_max_digits`, `PaperLib.Real.cantorSeriesSum_eq_sum_add_tail`:
  summability, telescoping maximal-digit tails, prefix-plus-tail splitting, and upper bounds.
* `PaperLib.Real.sum_cantorDigit_div_eq_floor_div`, `PaperLib.Real.cantorSeriesSum_cantorDigit`,
  `PaperLib.Real.frequently_cantorDigit_lt_pred`,
  `PaperLib.Real.cantorDigit_eq_of_cantorSeriesSum_eq`: existence and uniqueness of proper Cantor
  expansions on $[0, 1)$.
* `PaperLib.Real.ordConnected_cantorCylinder`, `PaperLib.Real.measurableSet_cantorCylinder`,
  `PaperLib.Real.cantorCylinder_subset_Ico`, `PaperLib.Real.disjoint_cantorCylinder_of_ne`,
  `PaperLib.Real.biUnion_cantorCylinder_eq_Ico`, `PaperLib.Real.volume_real_cantorCylinder`,
  `PaperLib.Real.cantorPrefixEncode_succ`, `PaperLib.Real.sum_div_eq_cantorPrefixEncode_div`,
  `PaperLib.Real.mem_cantorCylinder_iff_floor_eq`,
  `PaperLib.Real.mem_cantorCylinder_iff_cantorDigit`: cylinder interval partitions of $[0, 1)$,
  Lebesgue measure, prefix recurrences, and symbolic digit cylinder characterization.

## References

* G. Cantor, *Über die einfachen Zahlensysteme*, *Z. Math. Phys.* **14** (1869), 121–128.
* O. Perron, *Irrationalzahlen*, Walter de Gruyter, Berlin, 1921.
* A. H. Copeland and P. Erdős, *Note on normal numbers*, *Bull. Amer. Math. Soc.* **52** (1946),
  no. 10, 857–860, `doi:10.1090/s0002-9904-1946-08657-7`.
* M. Drmota and R. F. Tichy, *Sequences, Discrepancies and Applications*, Lecture Notes in
  Mathematics **1651**, Springer, Berlin, 1997, `doi:10.1007/bfb0093404`.
* J. Hančl and R. Tijdeman, *On the irrationality of Cantor series*, *J. Reine Angew. Math.*
  **2004** (2004), no. 571, `doi:10.1515/crll.2004.038`.
* B. Mance, *Number theoretic applications of a class of Cantor series fractal functions. I*,
  *Acta Math. Hungar.* **144** (2014), no. 2, 449–493, `doi:10.1007/s10474-014-0456-7`.
* Milan Pasteka, *On one type of ud-preserving mapping*, arXiv:2603.18121 (2026) (source
  licensed under CC BY 4.0).

## Tags

Cantor series, mixed-radix expansion, cylinder interval, equidistribution, normal numbers
-/

public section

namespace PaperLib.Real

/-! ### Radix base products -/

/-- The $n$-th Cantor base product $B_n(m) = \prod_{i=0}^{n-1} m_i$ of a radix sequence
$m : \mathbb{N} \to \mathbb{N}$. -/
def cantorBaseProd (m : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, m i

/-- Definitional equality for `PaperLib.Real.cantorBaseProd`. -/
theorem cantorBaseProd_def (m : ℕ → ℕ) (n : ℕ) :
    cantorBaseProd m n = ∏ i ∈ Finset.range n, m i := by
  rfl

/-- At $n = 0$, the Cantor base product equals $1$. -/
@[simp]
theorem cantorBaseProd_zero (m : ℕ → ℕ) : cantorBaseProd m 0 = 1 := by
  simp [cantorBaseProd]

/-- Step recurrence $B_{n+1}(m) = B_n(m)\,m_n$ for Cantor base products. -/
theorem cantorBaseProd_succ (m : ℕ → ℕ) (n : ℕ) :
    cantorBaseProd m (n + 1) = cantorBaseProd m n * m n :=
  Finset.prod_range_succ m n

/-- Positivity of `PaperLib.Real.cantorBaseProd` when every radix satisfies $1 \le m_i$. -/
theorem cantorBaseProd_pos {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (n : ℕ) :
    0 < cantorBaseProd m n :=
  Finset.prod_pos fun i _ ↦ hm i

/-- Monotone divisibility $B_a(m) \mid B_b(m)$ for $a \le b$. -/
theorem cantorBaseProd_dvd_of_le (m : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    cantorBaseProd m a ∣ cantorBaseProd m b :=
  Finset.prod_dvd_prod_of_subset (Finset.range a) (Finset.range b) m (Finset.range_mono hab)

/-- Exponential lower bound $2^n \le B_n(m)$ when $2 \le m_i$ for every $i \in \mathbb{N}$. -/
theorem two_pow_le_cantorBaseProd {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (n : ℕ) :
    2 ^ n ≤ cantorBaseProd m n := by
  calc 2 ^ n = ∏ _i ∈ Finset.range n, 2 := by simp
    _ ≤ ∏ i ∈ Finset.range n, m i := Finset.prod_le_prod fun i _ ↦ hm i

/-- When $2 \le m_i$ for every $i \in \mathbb{N}$, the reciprocal base products $1 / B_n(m)$
converge to $0$ as $n \to \infty$. -/
theorem tendsto_inv_cantorBaseProd_atTop {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) :
    Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (cantorBaseProd m n : ℝ)) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num))
    (fun _ ↦ by positivity) fun n ↦ ?_
  rw [one_div_pow]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact_mod_cast two_pow_le_cantorBaseProd hm n

/-! ### Cantor series evaluation and tail bounds -/

/-- The real value $\sum_{j=0}^{\infty} d_j / B_{j+1}(m)$ of the Cantor series with radix sequence
$m$ and digit sequence $d$. -/
noncomputable def cantorSeriesSum (m : ℕ → ℕ) (d : ℕ → ℕ) : ℝ :=
  ∑' j : ℕ, (d j : ℝ) / (cantorBaseProd m (j + 1) : ℝ)

/-- Definitional equality for `PaperLib.Real.cantorSeriesSum`. -/
theorem cantorSeriesSum_def (m : ℕ → ℕ) (d : ℕ → ℕ) :
    cantorSeriesSum m d = ∑' j : ℕ, (d j : ℝ) / (cantorBaseProd m (j + 1) : ℝ) := by
  rfl

/-- Unconditional nonnegativity of `PaperLib.Real.cantorSeriesSum`. -/
theorem cantorSeriesSum_nonneg (m d : ℕ → ℕ) : 0 ≤ cantorSeriesSum m d :=
  tsum_nonneg fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The identically zero digit sequence evaluates to `0` in `PaperLib.Real.cantorSeriesSum`. -/
@[simp]
theorem cantorSeriesSum_zero_digits (m : ℕ → ℕ) : cantorSeriesSum m (fun _ ↦ 0) = 0 := by
  simp [cantorSeriesSum]

private lemma cantor_max_term_eq_sub {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (r : ℕ) :
    ((m r - 1 : ℕ) : ℝ) / (cantorBaseProd m (r + 1) : ℝ) =
      (1 : ℝ) / (cantorBaseProd m r : ℝ) - (1 : ℝ) / (cantorBaseProd m (r + 1) : ℝ) := by
  have hmr : 1 ≤ m r := hm r
  have hB : (cantorBaseProd m r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (cantorBaseProd_pos hm r)).ne'
  have hm_ne : (m r : ℝ) ≠ 0 := (Nat.cast_pos.mpr hmr).ne'
  rw [cantorBaseProd_succ, Nat.cast_mul, Nat.cast_sub hmr, Nat.cast_one]
  field_simp [hB, hm_ne]

private lemma hasSum_cantor_tail_max {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (n : ℕ) :
    HasSum (fun k : ℕ ↦ ((m (n + k) - 1 : ℕ) : ℝ) / (cantorBaseProd m (n + k + 1) : ℝ))
      ((1 : ℝ) / (cantorBaseProd m n : ℝ)) := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
  have hsum : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ((m (n + k) - 1 : ℕ) : ℝ) / (cantorBaseProd m (n + k + 1) : ℝ)) =
        (1 : ℝ) / (cantorBaseProd m n : ℝ) - (1 : ℝ) / (cantorBaseProd m (N + n) : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, cantor_max_term_eq_sub hm₁ (n + N)]
      have hcomm1 : N + n = n + N := Nat.add_comm N n
      have hcomm2 : N + 1 + n = n + N + 1 := by omega
      rw [hcomm1, hcomm2]
      ring
  simp_rw [hsum]
  have htend : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (cantorBaseProd m (N + n) : ℝ))
      Filter.atTop (nhds 0) :=
    (tendsto_inv_cantorBaseProd_atTop hm).comp (Filter.tendsto_add_atTop_nat n)
  simpa using tendsto_const_nhds.sub htend

private lemma cantor_term_le_max {m d : ℕ → ℕ} (hd : ∀ j, d j < m j) (r : ℕ) :
    (d r : ℝ) / (cantorBaseProd m (r + 1) : ℝ) ≤
      ((m r - 1 : ℕ) : ℝ) / (cantorBaseProd m (r + 1) : ℝ) :=
  div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_sub_one_of_lt (hd r)) (Nat.cast_nonneg _)

private lemma summable_cantor_tail {m d : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (hd : ∀ j, d j < m j)
    (n : ℕ) :
    Summable (fun k : ℕ ↦ (d (n + k) : ℝ) / (cantorBaseProd m (n + k + 1) : ℝ)) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ cantor_term_le_max hd (n + k))
    (hasSum_cantor_tail_max hm n).summable

/-- Summability of a Cantor series when $2 \le m_i$ and $d_j < m_j$ for all
$i, j \in \mathbb{N}$. -/
theorem summable_cantorSeries {m d : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (hd : ∀ j, d j < m j) :
    Summable (fun j : ℕ ↦ (d j : ℝ) / (cantorBaseProd m (j + 1) : ℝ)) := by
  simpa using summable_cantor_tail hm hd 0

/-- Telescoping evaluation of the maximal-digit Cantor tail starting at index $n$:
$\sum_{k=0}^{\infty} (m_{n+k} - 1) / B_{n+k+1}(m) = 1 / B_n(m)$. -/
theorem tsum_cantor_tail_max {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (n : ℕ) :
    (∑' k : ℕ, ((m (n + k) - 1 : ℕ) : ℝ) / (cantorBaseProd m (n + k + 1) : ℝ)) =
      (1 : ℝ) / (cantorBaseProd m n : ℝ) :=
  (hasSum_cantor_tail_max hm n).tsum_eq

/-- Upper bound $\sum_{k=0}^{\infty} d_{n+k} / B_{n+k+1}(m) \le 1 / B_n(m)$ on the $n$-th tail of a
Cantor series. -/
theorem tsum_cantor_tail_le {m d : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (hd : ∀ j, d j < m j) (n : ℕ) :
    (∑' k : ℕ, (d (n + k) : ℝ) / (cantorBaseProd m (n + k + 1) : ℝ)) ≤
      (1 : ℝ) / (cantorBaseProd m n : ℝ) := by
  rw [← tsum_cantor_tail_max hm n]
  exact (summable_cantor_tail hm hd n).tsum_le_tsum (fun k ↦ cantor_term_le_max hd (n + k))
    (hasSum_cantor_tail_max hm n).summable

/-- Strict tail bound $\sum_{k=0}^{\infty} d_{n+k} / B_{n+k+1}(m) < 1 / B_n(m)$ whenever at least
one digit at index $j \ge n$ is strictly less than $m_j - 1$. -/
theorem tsum_cantor_tail_lt {m d : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (hd : ∀ j, d j < m j) {n : ℕ}
    (hlt : ∃ j ≥ n, d j < m j - 1) :
    (∑' k : ℕ, (d (n + k) : ℝ) / (cantorBaseProd m (n + k + 1) : ℝ)) <
      (1 : ℝ) / (cantorBaseProd m n : ℝ) := by
  obtain ⟨j, hjn, hdj⟩ := hlt
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  rw [← tsum_cantor_tail_max hm n]
  refine Summable.tsum_lt_tsum_of_nonneg (i := j - n) (fun _ ↦ by positivity)
    (fun k ↦ cantor_term_le_max hd (n + k)) ?_ (hasSum_cantor_tail_max hm n).summable
  rw [Nat.add_sub_cancel' hjn]
  exact div_lt_div_of_pos_right (by exact_mod_cast hdj)
    (Nat.cast_pos.mpr (cantorBaseProd_pos hm₁ (j + 1)))

/-- Every valid Cantor series satisfies `cantorSeriesSum m d ≤ 1`. -/
theorem cantorSeriesSum_le_one {m d : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (hd : ∀ j, d j < m j) :
    cantorSeriesSum m d ≤ 1 := by
  simpa [cantorSeriesSum] using tsum_cantor_tail_le hm hd 0

/-- Every proper Cantor series (satisfying $d_j < m_j - 1$ infinitely often) is strictly less than
$1$. -/
theorem cantorSeriesSum_lt_one {m d : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (hd : ∀ j, d j < m j)
    (hfreq : ∃ᶠ j in Filter.atTop, d j < m j - 1) :
    cantorSeriesSum m d < 1 := by
  obtain ⟨j, hj0, hdj⟩ := (Filter.frequently_atTop.mp hfreq) 0
  simpa [cantorSeriesSum] using tsum_cantor_tail_lt hm hd ⟨j, hj0, hdj⟩

/-- The Cantor series with maximal digits $d_j = m_j - 1$ sums to $1$. -/
theorem cantorSeriesSum_max_digits {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) :
    cantorSeriesSum m (fun j ↦ m j - 1) = 1 := by
  simpa [cantorSeriesSum] using tsum_cantor_tail_max hm 0

/-- Decomposition of a Cantor series into its $n$-term finite prefix sum plus its infinite tail. -/
theorem cantorSeriesSum_eq_sum_add_tail {m d : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (hd : ∀ j, d j < m j)
    (n : ℕ) :
    cantorSeriesSum m d =
      (∑ j ∈ Finset.range n, (d j : ℝ) / (cantorBaseProd m (j + 1) : ℝ)) +
        ∑' k : ℕ, (d (n + k) : ℝ) / (cantorBaseProd m (n + k + 1) : ℝ) := by
  rw [cantorSeriesSum_def, ← (summable_cantorSeries hm hd).sum_add_tsum_nat_add n]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [Nat.add_comm k n]

/-! ### Canonical Cantor digits and uniqueness on `[0, 1)` -/

/-- The $j$-th canonical Cantor digit of $\alpha \in \mathbb{R}$ with respect to radix sequence $m$,
equal to $m_j - 1$ at $\alpha = 1$ and $\lfloor \alpha B_{j+1}(m) \rfloor_+ \bmod m_j$ for
$\alpha \neq 1$. -/
noncomputable def cantorDigit (m : ℕ → ℕ) (α : ℝ) (j : ℕ) : ℕ :=
  by classical exact if α = 1 then m j - 1 else ⌊α * (cantorBaseProd m (j + 1) : ℝ)⌋₊ % m j

/-- Definitional equality for `PaperLib.Real.cantorDigit`. -/
theorem cantorDigit_def (m : ℕ → ℕ) (α : ℝ) (j : ℕ) :
    cantorDigit m α j = (by
      classical
      exact if α = 1 then m j - 1 else ⌊α * (cantorBaseProd m (j + 1) : ℝ)⌋₊ % m j) := by
  rfl

/-- At $\alpha = 1$, the $j$-th canonical Cantor digit is $m_j - 1$. -/
@[simp]
theorem cantorDigit_one (m : ℕ → ℕ) (j : ℕ) : cantorDigit m 1 j = m j - 1 := by
  simp [cantorDigit]

/-- For $\alpha \neq 1$, the $j$-th canonical Cantor digit is
$\lfloor \alpha B_{j+1}(m) \rfloor_+ \bmod m_j$. -/
theorem cantorDigit_of_ne_one {m : ℕ → ℕ} {α : ℝ} (hα : α ≠ 1) (j : ℕ) :
    cantorDigit m α j = ⌊α * (cantorBaseProd m (j + 1) : ℝ)⌋₊ % m j := by
  simp [cantorDigit, hα]

/-- At $\alpha = 0$, every canonical Cantor digit vanishes. -/
@[simp]
theorem cantorDigit_zero (m : ℕ → ℕ) (j : ℕ) : cantorDigit m 0 j = 0 := by
  simp [cantorDigit]

/-- Upper bound `cantorDigit m α j < m j` whenever $1 \le m_i$ for all $i \in \mathbb{N}$. -/
theorem cantorDigit_lt {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (α : ℝ) (j : ℕ) :
    cantorDigit m α j < m j := by
  classical
  rw [cantorDigit_def]
  split_ifs
  · exact Nat.sub_lt (hm j) Nat.one_pos
  · exact Nat.mod_lt _ (hm j)

/-- For $\alpha \in [0, 1)$, the $n$-th partial Cantor sum of `PaperLib.Real.cantorDigit` equals
$\lfloor \alpha B_n(m) \rfloor_+ / B_n(m)$. -/
theorem sum_cantorDigit_div_eq_floor_div {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    (∑ j ∈ Finset.range n, (cantorDigit m α j : ℝ) / (cantorBaseProd m (j + 1) : ℝ)) =
      (⌊α * (cantorBaseProd m n : ℝ)⌋₊ : ℝ) / (cantorBaseProd m n : ℝ) := by
  have hne : α ≠ 1 := ne_of_lt hα.2
  induction n with
  | zero =>
    simp [Nat.floor_eq_zero.mpr hα.2]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, cantorDigit_of_ne_one hne n]
    have hBn_pos : (0 : ℝ) < (cantorBaseProd m n : ℝ) :=
      Nat.cast_pos.mpr (cantorBaseProd_pos hm n)
    have hmn_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (hm n)
    set k := ⌊α * (cantorBaseProd m (n + 1) : ℝ)⌋₊
    have hdiv : k / m n = ⌊α * (cantorBaseProd m n : ℝ)⌋₊ := by
      rw [← Nat.floor_div_natCast, cantorBaseProd_succ, Nat.cast_mul, mul_div_assoc,
        mul_div_cancel_right₀ _ hmn_pos.ne']
    have heucl : ⌊α * (cantorBaseProd m n : ℝ)⌋₊ * m n + k % m n = k := by
      rw [← hdiv, Nat.div_add_mod']
    have hB_succ : (cantorBaseProd m (n + 1) : ℝ) = (cantorBaseProd m n : ℝ) * (m n : ℝ) := by
      rw [cantorBaseProd_succ, Nat.cast_mul]
    calc (⌊α * (cantorBaseProd m n : ℝ)⌋₊ : ℝ) / (cantorBaseProd m n : ℝ) +
          ((k % m n : ℕ) : ℝ) / (cantorBaseProd m (n + 1) : ℝ)
        = (⌊α * (cantorBaseProd m n : ℝ)⌋₊ : ℝ) / (cantorBaseProd m n : ℝ) +
            ((k % m n : ℕ) : ℝ) / ((cantorBaseProd m n : ℝ) * (m n : ℝ)) := by
          rw [hB_succ]
      _ = (((⌊α * (cantorBaseProd m n : ℝ)⌋₊ * m n + k % m n : ℕ) : ℝ)) /
            ((cantorBaseProd m n : ℝ) * (m n : ℝ)) := by
          push_cast
          field_simp
      _ = (k : ℝ) / (cantorBaseProd m (n + 1) : ℝ) := by
          rw [heucl, ← hB_succ]

/-- Every $\alpha \in [0, 1]$ is reconstructed by the Cantor series of its canonical digits
`PaperLib.Real.cantorDigit`. -/
theorem cantorSeriesSum_cantorDigit {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    cantorSeriesSum m (cantorDigit m α) = α := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  rcases eq_or_lt_of_le hα.2 with rfl | hlt
  · have hdig : cantorDigit m 1 = fun j ↦ m j - 1 := funext (cantorDigit_one m)
    rw [hdig, cantorSeriesSum_max_digits hm]
  · -- Step 1: Partial sums converge to `cantorSeriesSum m (cantorDigit m α)`.
    have hIco : α ∈ Set.Ico (0 : ℝ) 1 := ⟨hα.1, hlt⟩
    have hsum : Summable (fun j : ℕ ↦ (cantorDigit m α j : ℝ) / (cantorBaseProd m (j + 1) : ℝ)) :=
      summable_cantorSeries hm (cantorDigit_lt hm₁ α)
    have ht1 : Filter.Tendsto
        (fun n : ℕ ↦ (⌊α * (cantorBaseProd m n : ℝ)⌋₊ : ℝ) / (cantorBaseProd m n : ℝ))
        Filter.atTop (nhds (cantorSeriesSum m (cantorDigit m α))) := by
      rw [cantorSeriesSum_def]
      simpa [sum_cantorDigit_div_eq_floor_div hm₁ hIco] using hsum.hasSum.tendsto_sum_nat
    -- Step 2: Squeeze `⌊α * B_n(m)⌋₊ / B_n(m)` between `α - 1 / B_n(m)` and `α`.
    have ht_low : Filter.Tendsto
        (fun n : ℕ ↦ α - (1 : ℝ) / (cantorBaseProd m n : ℝ)) Filter.atTop (nhds α) := by
      simpa [sub_zero] using tendsto_const_nhds.sub (tendsto_inv_cantorBaseProd_atTop hm)
    have ht2 : Filter.Tendsto
        (fun n : ℕ ↦ (⌊α * (cantorBaseProd m n : ℝ)⌋₊ : ℝ) / (cantorBaseProd m n : ℝ))
        Filter.atTop (nhds α) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht_low tendsto_const_nhds
        (fun n ↦ ?_) (fun n ↦ ?_)
      · have hBn : (0 : ℝ) < (cantorBaseProd m n : ℝ) :=
          Nat.cast_pos.mpr (cantorBaseProd_pos hm₁ n)
        have hlt_fl : α * (cantorBaseProd m n : ℝ) - 1 ≤
            (⌊α * (cantorBaseProd m n : ℝ)⌋₊ : ℝ) :=
          sub_le_iff_le_add.mpr (le_of_lt (Nat.lt_floor_add_one _))
        calc α - (1 : ℝ) / (cantorBaseProd m n : ℝ)
            = (α * (cantorBaseProd m n : ℝ) - 1) / (cantorBaseProd m n : ℝ) := by field_simp
          _ ≤ (⌊α * (cantorBaseProd m n : ℝ)⌋₊ : ℝ) / (cantorBaseProd m n : ℝ) :=
            div_le_div_of_nonneg_right hlt_fl hBn.le
      · have hBn : (0 : ℝ) < (cantorBaseProd m n : ℝ) :=
          Nat.cast_pos.mpr (cantorBaseProd_pos hm₁ n)
        have hfl_le : (⌊α * (cantorBaseProd m n : ℝ)⌋₊ : ℝ) ≤ α * (cantorBaseProd m n : ℝ) :=
          Nat.floor_le (mul_nonneg hα.1 hBn.le)
        exact (div_le_iff₀ hBn).mpr hfl_le
    exact tendsto_nhds_unique ht1 ht2

/-- Properness of canonical Cantor digits on $[0, 1)$: for every $\alpha \in [0, 1)$, infinitely
many canonical digits satisfy `cantorDigit m α j < m j - 1`. -/
theorem frequently_cantorDigit_lt_pred {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    ∃ᶠ j in Filter.atTop, cantorDigit m α j < m j - 1 := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  by_contra hnot
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot
  obtain ⟨N, hN⟩ := hnot
  have heq : ∀ k : ℕ, cantorDigit m α (N + k) = m (N + k) - 1 := by
    intro k
    have hle : m (N + k) - 1 ≤ cantorDigit m α (N + k) :=
      not_lt.mp (hN (N + k) (Nat.le_add_right _ _))
    have hlt : cantorDigit m α (N + k) < m (N + k) := cantorDigit_lt hm₁ α (N + k)
    omega
  have hdecomp := cantorSeriesSum_eq_sum_add_tail hm (cantorDigit_lt hm₁ α) N
  rw [cantorSeriesSum_cantorDigit hm ⟨hα.1, hα.2.le⟩, sum_cantorDigit_div_eq_floor_div hm₁ hα N]
    at hdecomp
  have htail : (∑' k : ℕ, (cantorDigit m α (N + k) : ℝ) / (cantorBaseProd m (N + k + 1) : ℝ)) =
      (1 : ℝ) / (cantorBaseProd m N : ℝ) := by
    simp_rw [heq]
    exact tsum_cantor_tail_max hm N
  rw [htail] at hdecomp
  have hBn : (0 : ℝ) < (cantorBaseProd m N : ℝ) := Nat.cast_pos.mpr (cantorBaseProd_pos hm₁ N)
  have hlt_fl : α * (cantorBaseProd m N : ℝ) < (⌊α * (cantorBaseProd m N : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hlt_α : α < (⌊α * (cantorBaseProd m N : ℝ)⌋₊ : ℝ) / (cantorBaseProd m N : ℝ) +
      (1 : ℝ) / (cantorBaseProd m N : ℝ) := by
    rw [← add_div, lt_div_iff₀ hBn]
    exact hlt_fl
  linarith

private def cantorNatPrefix (m d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cantorNatPrefix m d n * m n + d n

private lemma cantorNatPrefix_div_eq_sum {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (d : ℕ → ℕ) (n : ℕ) :
    (cantorNatPrefix m d n : ℝ) / (cantorBaseProd m n : ℝ) =
      ∑ j ∈ Finset.range n, (d j : ℝ) / (cantorBaseProd m (j + 1) : ℝ) := by
  induction n with
  | zero => simp [cantorNatPrefix]
  | succ n ih =>
    have hBn : (0 : ℝ) < (cantorBaseProd m n : ℝ) := Nat.cast_pos.mpr (cantorBaseProd_pos hm n)
    have hmn : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (hm n)
    rw [Finset.sum_range_succ, ← ih, cantorNatPrefix, cantorBaseProd_succ]
    push_cast
    field_simp

/-- Uniqueness of proper Cantor expansions on $[0, 1)$: if $d_j < m_j$ for all $j$ and
$d_j < m_j - 1$ infinitely often, then $\alpha = \mathrm{cantorSeriesSum}\, m\, d \in [0, 1)$ and
every canonical digit `cantorDigit m α j` equals $d_j$. -/
theorem cantorDigit_eq_of_cantorSeriesSum_eq {m d : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i)
    (hd : ∀ j, d j < m j) (hfreq : ∃ᶠ j in Filter.atTop, d j < m j - 1) :
    cantorSeriesSum m d ∈ Set.Ico (0 : ℝ) 1 ∧
      ∀ j, cantorDigit m (cantorSeriesSum m d) j = d j := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  have hIco : cantorSeriesSum m d ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨cantorSeriesSum_nonneg m d, cantorSeriesSum_lt_one hm hd hfreq⟩
  refine ⟨hIco, fun j ↦ ?_⟩
  set α := cantorSeriesSum m d
  have hBn : (0 : ℝ) < (cantorBaseProd m (j + 1) : ℝ) :=
    Nat.cast_pos.mpr (cantorBaseProd_pos hm₁ (j + 1))
  have hdecomp := cantorSeriesSum_eq_sum_add_tail hm hd (j + 1)
  rw [← cantorNatPrefix_div_eq_sum hm₁ d (j + 1)] at hdecomp
  have htail_nn : 0 ≤ ∑' k : ℕ, (d (j + 1 + k) : ℝ) / (cantorBaseProd m (j + 1 + k + 1) : ℝ) :=
    tsum_nonneg fun _ ↦ by positivity
  obtain ⟨r, hr, hdr⟩ := (Filter.frequently_atTop.mp hfreq) (j + 1)
  have htail_lt := tsum_cantor_tail_lt hm hd ⟨r, hr, hdr⟩
  have hfl : ⌊α * (cantorBaseProd m (j + 1) : ℝ)⌋₊ = cantorNatPrefix m d (j + 1) := by
    rw [Nat.floor_eq_iff (mul_nonneg hIco.1 hBn.le)]
    constructor
    · rw [← div_le_iff₀ hBn]
      linarith
    · rw [← lt_div_iff₀ hBn, add_div]
      linarith
  rw [cantorDigit_of_ne_one (ne_of_lt hIco.2) j, hfl, cantorNatPrefix,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (hd j)]

/-! ### Cylinder intervals and mixed-radix prefix equivalence -/

/-- The $(n, j)$-th Cantor cylinder interval
$[j / B_n(m), (j + 1) / B_n(m)) \subseteq \mathbb{R}$. -/
noncomputable def cantorCylinder (m : ℕ → ℕ) (n j : ℕ) : Set ℝ :=
  Set.Ico ((j : ℝ) / (cantorBaseProd m n : ℝ)) (((j + 1 : ℕ) : ℝ) / (cantorBaseProd m n : ℝ))

/-- Definitional equality for `PaperLib.Real.cantorCylinder`. -/
theorem cantorCylinder_def (m : ℕ → ℕ) (n j : ℕ) :
    cantorCylinder m n j =
      Set.Ico ((j : ℝ) / (cantorBaseProd m n : ℝ))
        (((j + 1 : ℕ) : ℝ) / (cantorBaseProd m n : ℝ)) := by
  rfl

/-- Every Cantor cylinder interval is order-connected. -/
theorem ordConnected_cantorCylinder (m : ℕ → ℕ) (n j : ℕ) :
    (cantorCylinder m n j).OrdConnected :=
  Set.ordConnected_Ico

/-- Every Cantor cylinder interval is Borel measurable. -/
@[measurability]
theorem measurableSet_cantorCylinder (m : ℕ → ℕ) (n j : ℕ) :
    MeasurableSet (cantorCylinder m n j) :=
  measurableSet_Ico

/-- For $j < B_n(m)$ and $1 \le m_i$, the cylinder interval `cantorCylinder m n j` lies in
$[0, 1)$. -/
theorem cantorCylinder_subset_Ico {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) {n j : ℕ}
    (hj : j < cantorBaseProd m n) :
    cantorCylinder m n j ⊆ Set.Ico (0 : ℝ) 1 := by
  intro x hx
  have hBn : (0 : ℝ) < (cantorBaseProd m n : ℝ) := Nat.cast_pos.mpr (cantorBaseProd_pos hm n)
  refine ⟨le_trans (by positivity) hx.1, lt_of_lt_of_le hx.2 ?_⟩
  rw [div_le_one hBn]
  exact_mod_cast Nat.succ_le_of_lt hj

/-- For $j < B_n(m)$ and $1 \le m_i$, the cylinder interval `cantorCylinder m n j` lies in
$[0, 1]$. -/
theorem cantorCylinder_subset_Icc {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) {n j : ℕ}
    (hj : j < cantorBaseProd m n) :
    cantorCylinder m n j ⊆ Set.Icc (0 : ℝ) 1 :=
  Set.Subset.trans (cantorCylinder_subset_Ico hm hj) Set.Ico_subset_Icc_self

/-- Distinct cylinder indices $i \neq j$ yield disjoint Cantor cylinder intervals. -/
theorem disjoint_cantorCylinder_of_ne (m : ℕ → ℕ) (n : ℕ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (cantorCylinder m n i) (cantorCylinder m n j) := by
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (Nat.lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hle : ((i + 1 : ℕ) : ℝ) / (cantorBaseProd m n : ℝ) ≤
      (j : ℝ) / (cantorBaseProd m n : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast Nat.succ_le_of_lt hlt
  exact not_lt_of_ge (le_trans hle hxj.1) hxi.2

/-- Pairwise disjointness of `cantorCylinder m n` across $\mathbb{N}$. -/
theorem pairwise_disjoint_cantorCylinder (m : ℕ → ℕ) (n : ℕ) :
    Pairwise (Function.onFun Disjoint (cantorCylinder m n)) :=
  fun _ _ hij ↦ disjoint_cantorCylinder_of_ne m n hij

/-- Set-indexed pairwise disjointness of `cantorCylinder m n` on any index set $s \subseteq
\mathbb{N}$. -/
theorem pairwiseDisjoint_cantorCylinder (m : ℕ → ℕ) (n : ℕ) (s : Set ℕ) :
    s.PairwiseDisjoint (cantorCylinder m n) :=
  (pairwise_disjoint_cantorCylinder m n).pairwiseDisjoint s

/-- The $B_n(m)$ cylinder intervals at depth $n$ partition $[0, 1)$. -/
theorem biUnion_cantorCylinder_eq_Ico {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (n : ℕ) :
    (⋃ j ∈ Finset.range (cantorBaseProd m n), cantorCylinder m n j) = Set.Ico (0 : ℝ) 1 := by
  have hBn : (0 : ℝ) < (cantorBaseProd m n : ℝ) := Nat.cast_pos.mpr (cantorBaseProd_pos hm n)
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨j, hj, hxj⟩
    exact cantorCylinder_subset_Ico hm hj hxj
  · refine ⟨⌊x * (cantorBaseProd m n : ℝ)⌋₊, ?_, ?_⟩
    · rw [Nat.floor_lt (mul_nonneg hx.1 hBn.le)]
      simpa using mul_lt_mul_of_pos_right hx.2 hBn
    · refine ⟨?_, ?_⟩
      · rw [div_le_iff₀ hBn]
        exact Nat.floor_le (mul_nonneg hx.1 hBn.le)
      · rw [lt_div_iff₀ hBn]
        push_cast
        exact Nat.lt_floor_add_one _

/-- Indexed `Fin`-union form of the depth-$n$ Cantor cylinder partition of $[0, 1)$. -/
theorem iUnion_fin_cantorCylinder_eq_Ico {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (n : ℕ) :
    (⋃ j : Fin (cantorBaseProd m n), cantorCylinder m n j.val) = Set.Ico (0 : ℝ) 1 := by
  rw [← biUnion_cantorCylinder_eq_Ico hm n]
  ext x
  simp [Fin.exists_iff]

/-- Real Lebesgue measure $\lambda(I_{n, j}(m)) = 1 / B_n(m)$ of each Cantor cylinder interval. -/
theorem volume_real_cantorCylinder {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (n j : ℕ) :
    MeasureTheory.volume.real (cantorCylinder m n j) = (1 : ℝ) / (cantorBaseProd m n : ℝ) := by
  have hBn : (0 : ℝ) < (cantorBaseProd m n : ℝ) := Nat.cast_pos.mpr (cantorBaseProd_pos hm n)
  have hle : (j : ℝ) / (cantorBaseProd m n : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (cantorBaseProd m n : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hBn.le
    exact_mod_cast Nat.le_succ j
  rw [cantorCylinder_def, _root_.Real.volume_real_Ico_of_le hle, ← sub_div]
  push_cast
  ring

/-- Mixed-radix integer encoding $\sum_{i=0}^{n-1} b_i\,(B_n(m) / B_{i+1}(m))$ of a length-$n$
digit prefix $b : \prod_{i : \mathrm{Fin}\,n} \mathrm{Fin}(m_i)$. -/
def cantorPrefixEncode (m : ℕ → ℕ) (n : ℕ) (b : (i : Fin n) → Fin (m i)) : ℕ :=
  ∑ i : Fin n, (b i).val * (cantorBaseProd m n / cantorBaseProd m (i.val + 1))

/-- Definitional equality for `PaperLib.Real.cantorPrefixEncode`. -/
theorem cantorPrefixEncode_def (m : ℕ → ℕ) (n : ℕ) (b : (i : Fin n) → Fin (m i)) :
    cantorPrefixEncode m n b =
      ∑ i : Fin n, (b i).val * (cantorBaseProd m n / cantorBaseProd m (i.val + 1)) := by
  rfl

/-- Encoding of the empty prefix at $n = 0$ is $0$. -/
@[simp]
theorem cantorPrefixEncode_zero (m : ℕ → ℕ) (b : (i : Fin 0) → Fin (m i)) :
    cantorPrefixEncode m 0 b = 0 := by
  simp [cantorPrefixEncode]

/-- Step recurrence $E_{n+1}(m, b) = E_n(m, b \circ \mathrm{castSucc})\,m_n + b_n$ for mixed-radix
prefix encoding. -/
theorem cantorPrefixEncode_succ {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (n : ℕ)
    (b : (i : Fin (n + 1)) → Fin (m i)) :
    cantorPrefixEncode m (n + 1) b =
      cantorPrefixEncode m n (fun i ↦ b i.castSucc) * m n + (b (Fin.last n)).val := by
  rw [cantorPrefixEncode_def, Fin.sum_univ_castSucc]
  congr 1
  · rw [cantorPrefixEncode_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.val_castSucc]
    have hdvd : cantorBaseProd m (i.val + 1) ∣ cantorBaseProd m n :=
      cantorBaseProd_dvd_of_le m (Nat.succ_le_of_lt i.isLt)
    rw [cantorBaseProd_succ, Nat.mul_assoc]
    congr 1
    obtain ⟨q, hq⟩ := hdvd
    have hpos : 0 < cantorBaseProd m (i.val + 1) := cantorBaseProd_pos hm (i.val + 1)
    rw [hq, Nat.mul_assoc, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]
  · simp [Nat.div_self (cantorBaseProd_pos hm (n + 1))]

/-- Dividing `cantorPrefixEncode m n b` by $B_n(m)$ recovers the finite Cantor prefix sum
$\sum_{i=0}^{n-1} b_i / B_{i+1}(m)$. -/
theorem sum_div_eq_cantorPrefixEncode_div {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (n : ℕ)
    (b : (i : Fin n) → Fin (m i)) :
    (∑ i : Fin n, ((b i).val : ℝ) / (cantorBaseProd m (i.val + 1) : ℝ)) =
      (cantorPrefixEncode m n b : ℝ) / (cantorBaseProd m n : ℝ) := by
  have hBn : (0 : ℝ) < (cantorBaseProd m n : ℝ) := Nat.cast_pos.mpr (cantorBaseProd_pos hm n)
  rw [cantorPrefixEncode_def, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdvd : cantorBaseProd m (i.val + 1) ∣ cantorBaseProd m n :=
    cantorBaseProd_dvd_of_le m (Nat.succ_le_of_lt i.isLt)
  have hBi : (0 : ℝ) < (cantorBaseProd m (i.val + 1) : ℝ) :=
    Nat.cast_pos.mpr (cantorBaseProd_pos hm (i.val + 1))
  rw [Nat.cast_mul, Nat.cast_div hdvd hBi.ne']
  field_simp

/-- Strict upper bound `cantorPrefixEncode m n b < cantorBaseProd m n` for every mixed-radix
prefix $b$. -/
theorem cantorPrefixEncode_lt {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (n : ℕ)
    (b : (i : Fin n) → Fin (m i)) :
    cantorPrefixEncode m n b < cantorBaseProd m n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cantorPrefixEncode_succ hm n b, cantorBaseProd_succ]
    have h1 : cantorPrefixEncode m n (fun i ↦ b i.castSucc) + 1 ≤ cantorBaseProd m n :=
      Nat.succ_le_of_lt (ih (fun i ↦ b i.castSucc))
    have h2 : (b (Fin.last n)).val < m n := by simp
    calc cantorPrefixEncode m n (fun i ↦ b i.castSucc) * m n + (b (Fin.last n)).val
        < cantorPrefixEncode m n (fun i ↦ b i.castSucc) * m n + m n := by omega
      _ = (cantorPrefixEncode m n (fun i ↦ b i.castSucc) + 1) * m n := by ring
      _ ≤ cantorBaseProd m n * m n := Nat.mul_le_mul_right (m n) h1

private lemma cantorPrefixDecode_div_lt {m : ℕ → ℕ} {n x : ℕ}
    (hx : x < cantorBaseProd m (n + 1)) : x / m n < cantorBaseProd m n :=
  Nat.div_lt_of_lt_mul (by rw [mul_comm, ← cantorBaseProd_succ]; exact hx)

private def cantorPrefixDecode {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) :
    (n : ℕ) → Fin (cantorBaseProd m n) → ((i : Fin n) → Fin (m i))
  | 0, _ => fun i ↦ i.elim0
  | n + 1, x =>
    Fin.snoc (α := fun i ↦ Fin (m i.val))
      (cantorPrefixDecode hm n ⟨x.val / m n, cantorPrefixDecode_div_lt x.isLt⟩)
      ⟨x.val % m n, Nat.mod_lt _ (hm n)⟩

private lemma cantorPrefixDecode_encode {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (n : ℕ)
    (b : (i : Fin n) → Fin (m i)) :
    cantorPrefixDecode hm n ⟨cantorPrefixEncode m n b, cantorPrefixEncode_lt hm n b⟩ = b := by
  induction n with
  | zero =>
    funext i
    exact i.elim0
  | succ n ih =>
    funext i
    simp only [cantorPrefixDecode]
    have hlt_b : (b (Fin.last n)).val < m n := by simp
    have hdiv : cantorPrefixEncode m (n + 1) b / m n =
        cantorPrefixEncode m n (fun j ↦ b j.castSucc) := by
      rw [cantorPrefixEncode_succ hm n b, mul_comm _ (m n), Nat.mul_add_div (hm n),
        Nat.div_eq_of_lt hlt_b, add_zero]
    have hmod : cantorPrefixEncode m (n + 1) b % m n = (b (Fin.last n)).val := by
      rw [cantorPrefixEncode_succ hm n b, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt_b]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last]
      exact Fin.ext hmod
    · rw [Fin.snoc_castSucc]
      have harg : (⟨cantorPrefixEncode m (n + 1) b / m n,
          cantorPrefixDecode_div_lt (cantorPrefixEncode_lt hm (n + 1) b)⟩ :
            Fin (cantorBaseProd m n)) =
          ⟨cantorPrefixEncode m n (fun k ↦ b k.castSucc),
            cantorPrefixEncode_lt hm n (fun k ↦ b k.castSucc)⟩ :=
        Fin.ext hdiv
      rw [harg, ih (fun k ↦ b k.castSucc)]

private lemma cantorPrefixEncode_decode {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (n : ℕ)
    (x : Fin (cantorBaseProd m n)) :
    cantorPrefixEncode m n (cantorPrefixDecode hm n x) = x.val := by
  induction n with
  | zero =>
    have hx : x.val < 1 := by simpa using x.isLt
    simp [Nat.lt_one_iff.mp hx]
  | succ n ih =>
    rw [cantorPrefixEncode_succ hm n (cantorPrefixDecode hm (n + 1) x)]
    dsimp only [cantorPrefixDecode]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have hstep := ih ⟨x.val / m n, cantorPrefixDecode_div_lt x.isLt⟩
    rw [hstep, Nat.div_add_mod']

/-- Computable equivalence between length-$n$ mixed-radix digit prefixes
$\prod_{i : \mathrm{Fin}\,n} \mathrm{Fin}(m_i)$ and cylinder indices $\mathrm{Fin}(B_n(m))$. -/
def cantorPrefixEquiv {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (n : ℕ) :
    ((i : Fin n) → Fin (m i)) ≃ Fin (cantorBaseProd m n) where
  toFun b := ⟨cantorPrefixEncode m n b, cantorPrefixEncode_lt hm n b⟩
  invFun := cantorPrefixDecode hm n
  left_inv b := cantorPrefixDecode_encode hm n b
  right_inv x := Fin.ext (cantorPrefixEncode_decode hm n x)

/-- Applying `PaperLib.Real.cantorPrefixEquiv` evaluates on `Fin.val` to
`PaperLib.Real.cantorPrefixEncode`. -/
@[simp]
theorem val_cantorPrefixEquiv_apply {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (n : ℕ)
    (b : (i : Fin n) → Fin (m i)) :
    (cantorPrefixEquiv hm n b).val = cantorPrefixEncode m n b := by
  rfl

/-- Encoding the inverse of `PaperLib.Real.cantorPrefixEquiv` at $x$ recovers `x.val`. -/
@[simp]
theorem cantorPrefixEncode_cantorPrefixEquiv_symm {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) (n : ℕ)
    (x : Fin (cantorBaseProd m n)) :
    cantorPrefixEncode m n ((cantorPrefixEquiv hm n).symm x) = x.val :=
  congrArg Fin.val ((cantorPrefixEquiv hm n).apply_symm_apply x)

/-- Floor-value characterization of Cantor cylinder intervals: for $1 \le m_i$ and $j < B_n(m)$,
$\alpha$ belongs to `cantorCylinder m n j` if and only if $\alpha \in [0, 1)$ and
$\lfloor \alpha B_n(m) \rfloor_+ = j$. -/
theorem mem_cantorCylinder_iff_floor_eq {m : ℕ → ℕ} (hm : ∀ i, 1 ≤ m i) {n j : ℕ}
    (hj : j < cantorBaseProd m n) (α : ℝ) :
    α ∈ cantorCylinder m n j ↔
      α ∈ Set.Ico (0 : ℝ) 1 ∧ ⌊α * (cantorBaseProd m n : ℝ)⌋₊ = j := by
  have hBn : (0 : ℝ) < (cantorBaseProd m n : ℝ) := Nat.cast_pos.mpr (cantorBaseProd_pos hm n)
  refine ⟨fun h ↦ ?_, fun ⟨hα, hfl⟩ ↦ ?_⟩
  · have hα : α ∈ Set.Ico (0 : ℝ) 1 := cantorCylinder_subset_Ico hm hj h
    refine ⟨hα, (Nat.floor_eq_iff (mul_nonneg hα.1 hBn.le)).mpr ⟨?_, ?_⟩⟩
    · exact (div_le_iff₀ hBn).mp h.1
    · simpa [Nat.cast_add, Nat.cast_one] using (lt_div_iff₀ hBn).mp h.2
  · refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hBn, ← hfl]
      exact Nat.floor_le (mul_nonneg hα.1 hBn.le)
    · rw [lt_div_iff₀ hBn, ← hfl]
      push_cast
      exact Nat.lt_floor_add_one _

/-- Symbolic characterization of Cantor cylinder intervals: $\alpha$ belongs to the cylinder of
index `cantorPrefixEncode m n b` if and only if $\alpha \in [0, 1)$ and its first $n$ canonical
Cantor digits match $b$. -/
theorem mem_cantorCylinder_iff_cantorDigit {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) (n : ℕ)
    (b : (i : Fin n) → Fin (m i)) (α : ℝ) :
    α ∈ cantorCylinder m n (cantorPrefixEncode m n b) ↔
      α ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ i : Fin n, cantorDigit m α i.val = (b i).val := by
  have hm₁ : ∀ i, 1 ≤ m i := fun i ↦ Nat.one_le_of_lt (hm i)
  have hBn : (0 : ℝ) < (cantorBaseProd m n : ℝ) := Nat.cast_pos.mpr (cantorBaseProd_pos hm₁ n)
  rw [mem_cantorCylinder_iff_floor_eq hm₁ (cantorPrefixEncode_lt hm₁ n b)]
  refine and_congr_right fun hα ↦ ?_
  let a : (i : Fin n) → Fin (m i) := fun i ↦ ⟨cantorDigit m α i.val, cantorDigit_lt hm₁ α i.val⟩
  have hfl_eq : ⌊α * (cantorBaseProd m n : ℝ)⌋₊ = cantorPrefixEncode m n a := by
    have hreal : (⌊α * (cantorBaseProd m n : ℝ)⌋₊ : ℝ) / (cantorBaseProd m n : ℝ) =
        (cantorPrefixEncode m n a : ℝ) / (cantorBaseProd m n : ℝ) := by
      rw [← sum_cantorDigit_div_eq_floor_div hm₁ hα n, ← sum_div_eq_cantorPrefixEncode_div hm₁ n a,
        ← Fin.sum_univ_eq_sum_range]
    exact Nat.cast_inj.mp ((div_left_inj₀ hBn.ne').mp hreal)
  rw [hfl_eq]
  refine ⟨fun henc i ↦ ?_, fun hdig ↦ ?_⟩
  · have heq : cantorPrefixEquiv hm₁ n a = cantorPrefixEquiv hm₁ n b := Fin.ext henc
    exact congrArg Fin.val (congrFun ((cantorPrefixEquiv hm₁ n).injective heq) i)
  · congr 1
    funext i
    exact Fin.ext (hdig i)

/-! ### Concrete non-vacuity example -/

example :
    let m : ℕ → ℕ := fun i ↦ i + 2
    cantorBaseProd m 3 = 24 ∧ cantorSeriesSum m (cantorDigit m (1 / 3 : ℝ)) = (1 / 3 : ℝ) := by
  refine ⟨by simp [cantorBaseProd, Finset.prod_range_succ], ?_⟩
  exact cantorSeriesSum_cantorDigit (fun i ↦ by omega) ⟨by norm_num, by norm_num⟩

end PaperLib.Real
