module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import PaperLib.NumberTheory.DiophantineApproximation.VariedSimultaneousDirichlet

/-!
# Simultaneous Dirichlet Approximation Theorem

This module proves Dirichlet's simultaneous Diophantine approximation theorem for arbitrary finite
families $\alpha : \iota \to \mathbb{R}$ via the pigeonhole principle on the unit hypercube
$[0, 1)^{\iota}$.

Given an integer $N \ge 1$ and $M = N^{|\iota|}$, partitioning $[0, 1)^{\iota}$ into $M$ half-open
subcubes of side length $1/N$ and examining the $M + 1$ fractional-part vectors
$(\{m \alpha_i\})_{i \in \iota}$ for $0 \le m \le M$ yields two distinct indices $0 \le m_1 < m_2
\le M$ in the same subcube. Setting $q = m_2 - m_1 \in \{1, \dots, M\}$ and
$l_i = \lfloor m_2 \alpha_i \rfloor - \lfloor m_1 \alpha_i \rfloor \in \mathbb{Z}$ gives
$|q \alpha_i - l_i| < 1/N$ simultaneously for all $i \in \iota$.

## Main declarations

- `Real.exists_nat_int_abs_mul_sub_lt`: strict simultaneous Dirichlet approximation
  $|q \alpha_i - l_i| < 1/N$ with $1 \le q \le N^{|\iota|}$.
- `Real.exists_nat_int_abs_mul_sub_le`: non-strict simultaneous Dirichlet approximation
  $|q \alpha_i - l_i| \le 1/N$ with $1 \le q \le N^{|\iota|}$.
- `Real.exists_nat_int_abs_mul_sub_lt_fin`: specialization to $d$-tuples $\alpha : \mathrm{Fin}\,d
  \to \mathbb{R}$ with $1 \le q \le N^d$.
- `Real.exists_nat_int_abs_mul_sub_lt_rpow`: power-law simultaneous approximation
  $|q \alpha_i - l_i| < q^{-1/|\iota|}$ for nonempty finite index sets.
- `Real.exists_nat_int_abs_div_sub_lt_rpow`: rational power-law simultaneous approximation
  $|\alpha_i - l_i / q| < q^{-1 - 1/|\iota|}$ for nonempty finite index sets.
- `Real.exists_nat_int_abs_sub_mul_sub_lt`: simultaneous rational approximation
  $|(\alpha_i - \alpha_j) - (l_i - l_j)/q| < 1/(N q)$ to all pairwise differences with
  $1 \le q \le (2N)^{|\iota|}$.

## References

* Chaitanya Gupta, Anthony J. Short, *Recurrence Time for Finite Quantum Systems*,
  arXiv:2604.14995 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Real

section SimultaneousDirichlet

/-! ### Simultaneous Dirichlet Approximation Theorems -/

/-- **Simultaneous Dirichlet Approximation Theorem (Strict Form):**
For any finite family of real numbers `α : ι → ℝ` and any positive integer `N ≥ 1`, there exist a
positive integer denominator `1 ≤ q ≤ N ^ Fintype.card ι` and integers `l : ι → ℤ` such that
`|(q : ℝ) * α i - l i| < 1 / (N : ℝ)` simultaneously for all `i : ι`. -/
theorem exists_nat_int_abs_mul_sub_lt {ι : Type*} [Fintype ι]
    (α : ι → ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ (q : ℕ) (l : ι → ℤ), 1 ≤ q ∧ q ≤ N ^ Fintype.card ι ∧
      ∀ i : ι, |(q : ℝ) * α i - l i| < 1 / (N : ℝ) := by
  simpa only [Finset.prod_const, Finset.card_univ] using
    _root_.PaperLib.Real.exists_nat_int_abs_mul_sub_lt_varied α (fun _ : ι ↦ N) (fun _ ↦ hN)

/-- **Simultaneous Dirichlet Approximation Theorem (Weak Form):**
For any finite family of real numbers `α : ι → ℝ` and any positive integer `N ≥ 1`, there exist a
positive integer denominator `1 ≤ q ≤ N ^ Fintype.card ι` and integers `l : ι → ℤ` such that
`|(q : ℝ) * α i - l i| ≤ 1 / (N : ℝ)` simultaneously for all `i : ι`. -/
theorem exists_nat_int_abs_mul_sub_le {ι : Type*} [Fintype ι]
    (α : ι → ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ (q : ℕ) (l : ι → ℤ), 1 ≤ q ∧ q ≤ N ^ Fintype.card ι ∧
      ∀ i : ι, |(q : ℝ) * α i - l i| ≤ 1 / (N : ℝ) := by
  obtain ⟨q, l, hq1, hqN, hlt⟩ := exists_nat_int_abs_mul_sub_lt α hN
  exact ⟨q, l, hq1, hqN, fun i ↦ (hlt i).le⟩

/-- **Simultaneous Dirichlet Approximation Theorem on `Fin d`:**
For any `d`-tuple of real numbers `α : Fin d → ℝ` and any positive integer `N ≥ 1`, there exist a
positive integer denominator `1 ≤ q ≤ N ^ d` and integers `l : Fin d → ℤ` such that
`|(q : ℝ) * α i - l i| < 1 / (N : ℝ)` simultaneously for all `i : Fin d`. -/
theorem exists_nat_int_abs_mul_sub_lt_fin {d : ℕ}
    (α : Fin d → ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ (q : ℕ) (l : Fin d → ℤ), 1 ≤ q ∧ q ≤ N ^ d ∧
      ∀ i : Fin d, |(q : ℝ) * α i - l i| < 1 / (N : ℝ) := by
  simpa only [Fintype.card_fin] using exists_nat_int_abs_mul_sub_lt α hN

/-- **Power-Law Simultaneous Dirichlet Approximation Theorem:**
For any nonempty finite family of real numbers `α : ι → ℝ` and any positive integer `N ≥ 1`, there
exist a positive integer denominator `1 ≤ q ≤ N ^ Fintype.card ι` and integers `l : ι → ℤ` such
that `|(q : ℝ) * α i - l i| < (q : ℝ) ^ (-(1 : ℝ) / (Fintype.card ι : ℝ))` for all `i : ι`. -/
theorem exists_nat_int_abs_mul_sub_lt_rpow {ι : Type*} [Fintype ι] [Nonempty ι]
    (α : ι → ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ (q : ℕ) (l : ι → ℤ), 1 ≤ q ∧ q ≤ N ^ Fintype.card ι ∧
      ∀ i : ι, |(q : ℝ) * α i - l i| < (q : ℝ) ^ (-(1 : ℝ) / (Fintype.card ι : ℝ)) := by
  obtain ⟨q, l, hq1, hqN, hlt⟩ := exists_nat_int_abs_mul_sub_lt α hN
  refine ⟨q, l, hq1, hqN, fun i ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hq_le_R : (q : ℝ) ≤ (N : ℝ) ^ (Fintype.card ι : ℝ) := by
    rw [rpow_natCast]
    exact_mod_cast hqN
  have hqrpow_le : (q : ℝ) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) ≤ (N : ℝ) := by
    calc
      (q : ℝ) ^ ((1 : ℝ) / (Fintype.card ι : ℝ))
          ≤ ((N : ℝ) ^ (Fintype.card ι : ℝ)) ^ ((1 : ℝ) / (Fintype.card ι : ℝ)) :=
            rpow_le_rpow hq_pos.le hq_le_R (by positivity)
      _ = (N : ℝ) ^ ((Fintype.card ι : ℝ) * ((1 : ℝ) / (Fintype.card ι : ℝ))) :=
            (rpow_mul hN_pos.le _ _).symm
      _ = (N : ℝ) := by
            rw [mul_one_div_cancel hd_pos.ne', rpow_one]
  have hinv_le : 1 / (N : ℝ) ≤ (q : ℝ) ^ (-(1 : ℝ) / (Fintype.card ι : ℝ)) := by
    rw [neg_div, rpow_neg hq_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (rpow_pos_of_pos hq_pos _) hqrpow_le
  exact (hlt i).trans_le hinv_le

/-- **Power-Law Rational Simultaneous Approximation Theorem:**
For any nonempty finite family of real numbers `α : ι → ℝ` and any positive integer `N ≥ 1`, there
exist a positive integer denominator `1 ≤ q ≤ N ^ Fintype.card ι` and integers `l : ι → ℤ` such
that `|α i - (l i : ℝ) / (q : ℝ)| < (q : ℝ) ^ (-1 - (1 : ℝ) / (Fintype.card ι : ℝ))` for all
`i : ι`. -/
theorem exists_nat_int_abs_div_sub_lt_rpow {ι : Type*} [Fintype ι] [Nonempty ι]
    (α : ι → ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ (q : ℕ) (l : ι → ℤ), 1 ≤ q ∧ q ≤ N ^ Fintype.card ι ∧
      ∀ i : ι, |α i - (l i : ℝ) / (q : ℝ)| <
        (q : ℝ) ^ (-1 - (1 : ℝ) / (Fintype.card ι : ℝ)) := by
  obtain ⟨q, l, hq1, hqN, hlt⟩ := exists_nat_int_abs_mul_sub_lt_rpow α hN
  refine ⟨q, l, hq1, hqN, fun i ↦ ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hquot : |α i - (l i : ℝ) / (q : ℝ)| = |(q : ℝ) * α i - l i| / (q : ℝ) := by
    have h1 : α i - (l i : ℝ) / (q : ℝ) = ((q : ℝ) * α i - l i) / (q : ℝ) := by
      field_simp [hq_pos.ne']
    rw [h1, abs_div, abs_of_pos hq_pos]
  have hexp : (q : ℝ) ^ (-(1 : ℝ) / (Fintype.card ι : ℝ)) / (q : ℝ) =
      (q : ℝ) ^ (-1 - (1 : ℝ) / (Fintype.card ι : ℝ)) := by
    rw [sub_eq_neg_add, add_comm, rpow_add hq_pos, rpow_neg_one, div_eq_mul_inv, neg_div, mul_comm]
  rw [hquot, ← hexp]
  exact div_lt_div_of_pos_right (hlt i) hq_pos

/-- **Simultaneous Rational Approximation of Pairwise Differences:**
For any finite family of real numbers `α : ι → ℝ` and any positive integer `N ≥ 1`, there exist a
positive integer denominator `1 ≤ q ≤ (2 * N) ^ Fintype.card ι` and integers `l : ι → ℤ` such
that `|(α i - α j) - (l i - l j : ℝ) / (q : ℝ)| < 1 / ((N : ℝ) * (q : ℝ))` for all `i j : ι`. -/
theorem exists_nat_int_abs_sub_mul_sub_lt {ι : Type*} [Fintype ι]
    (α : ι → ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ (q : ℕ) (l : ι → ℤ), 1 ≤ q ∧ q ≤ (2 * N) ^ Fintype.card ι ∧
      ∀ i j : ι, |(α i - α j) - (l i - l j : ℝ) / (q : ℝ)| < 1 / ((N : ℝ) * (q : ℝ)) := by
  obtain ⟨q, l, hq1, hq2N, hlt⟩ := exists_nat_int_abs_mul_sub_lt α (by positivity : 0 < 2 * N)
  refine ⟨q, l, hq1, hq2N, fun i j ↦ ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have htri : |(q : ℝ) * α i - l i - ((q : ℝ) * α j - l j)| < 1 / (N : ℝ) := by
    calc
      |(q : ℝ) * α i - l i - ((q : ℝ) * α j - l j)|
          ≤ |(q : ℝ) * α i - l i| + |(q : ℝ) * α j - l j| := abs_sub _ _
      _ < 1 / ((2 * N : ℕ) : ℝ) + 1 / ((2 * N : ℕ) : ℝ) := add_lt_add (hlt i) (hlt j)
      _ = 1 / (N : ℝ) := by
          push_cast
          ring
  have hident : (q : ℝ) * ((α i - α j) - (l i - l j : ℝ) / (q : ℝ)) =
      (q : ℝ) * α i - l i - ((q : ℝ) * α j - l j) := by
    field_simp [hq_pos.ne']
    ring
  have hmul_lt : (q : ℝ) * |(α i - α j) - (l i - l j : ℝ) / (q : ℝ)| < 1 / (N : ℝ) := by
    calc
      (q : ℝ) * |(α i - α j) - (l i - l j : ℝ) / (q : ℝ)|
          = |(q : ℝ)| * |(α i - α j) - (l i - l j : ℝ) / (q : ℝ)| := by rw [abs_of_pos hq_pos]
      _ = |(q : ℝ) * ((α i - α j) - (l i - l j : ℝ) / (q : ℝ))| := (abs_mul _ _).symm
      _ = |(q : ℝ) * α i - l i - ((q : ℝ) * α j - l j)| := by rw [hident]
      _ < 1 / (N : ℝ) := htri
  calc
    |(α i - α j) - (l i - l j : ℝ) / (q : ℝ)|
        < (1 / (N : ℝ)) / (q : ℝ) := (lt_div_iff₀' hq_pos).mpr hmul_lt
    _ = 1 / ((N : ℝ) * (q : ℝ)) := by rw [div_div]

end SimultaneousDirichlet

end Real

end
