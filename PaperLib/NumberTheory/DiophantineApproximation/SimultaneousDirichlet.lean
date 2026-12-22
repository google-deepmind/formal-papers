module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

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

/-! ### Subcube Pigeonhole Helpers -/

private lemma natFloor_mul_fract_lt {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ⌊(N : ℝ) * Int.fract x⌋₊ < N := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine Nat.floor_lt (mul_nonneg hNR.le (Int.fract_nonneg x)) |>.mpr ?_
  calc
    (N : ℝ) * Int.fract x < (N : ℝ) * 1 := mul_lt_mul_of_pos_left (Int.fract_lt_one x) hNR
    _ = (N : ℝ) := mul_one _

private noncomputable def unitCubeBin {ι : Type*} (α : ι → ℝ) {N : ℕ} (hN : 0 < N)
    (m : ℕ) (i : ι) : Fin N :=
  ⟨⌊(N : ℝ) * Int.fract ((m : ℝ) * α i)⌋₊, natFloor_mul_fract_lt hN ((m : ℝ) * α i)⟩

private lemma abs_sub_mul_sub_lt_of_same_bin {N : ℕ} (hN : 0 < N) {x y : ℝ}
    (hbin : ⌊(N : ℝ) * Int.fract x⌋₊ = ⌊(N : ℝ) * Int.fract y⌋₊) :
    |(y - x) - ((⌊y⌋ : ℝ) - (⌊x⌋ : ℝ))| < 1 / (N : ℝ) := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set k : ℕ := ⌊(N : ℝ) * Int.fract x⌋₊
  have hkx_lo : (k : ℝ) ≤ (N : ℝ) * Int.fract x :=
    Nat.floor_le (mul_nonneg hNR.le (Int.fract_nonneg x))
  have hkx_hi : (N : ℝ) * Int.fract x < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one ((N : ℝ) * Int.fract x)
  have hky_lo : (k : ℝ) ≤ (N : ℝ) * Int.fract y := by
    rw [hbin]
    exact Nat.floor_le (mul_nonneg hNR.le (Int.fract_nonneg y))
  have hky_hi : (N : ℝ) * Int.fract y < (k : ℝ) + 1 := by
    rw [hbin]
    exact Nat.lt_floor_add_one ((N : ℝ) * Int.fract y)
  have hdiff_id : (y - x) - ((⌊y⌋ : ℝ) - (⌊x⌋ : ℝ)) = Int.fract y - Int.fract x := by
    simp only [Int.fract]
    ring
  have hmul_abs : (N : ℝ) * |Int.fract y - Int.fract x| < 1 := by
    rw [← abs_of_pos hNR, ← abs_mul, mul_sub, abs_lt]
    constructor <;> linarith
  rw [hdiff_id, lt_div_iff₀' hNR]
  exact hmul_abs

/-! ### Simultaneous Dirichlet Approximation Theorems -/

/-- **Simultaneous Dirichlet Approximation Theorem (Strict Form):**
For any finite family of real numbers `α : ι → ℝ` and any positive integer `N ≥ 1`, there exist a
positive integer denominator `1 ≤ q ≤ N ^ Fintype.card ι` and integers `l : ι → ℤ` such that
`|(q : ℝ) * α i - l i| < 1 / (N : ℝ)` simultaneously for all `i : ι`. -/
theorem exists_nat_int_abs_mul_sub_lt {ι : Type*} [Fintype ι]
    (α : ι → ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ (q : ℕ) (l : ι → ℤ), 1 ≤ q ∧ q ≤ N ^ Fintype.card ι ∧
      ∀ i : ι, |(q : ℝ) * α i - l i| < 1 / (N : ℝ) := by
  classical
  set M : ℕ := N ^ Fintype.card ι
  let S : Finset ℕ := Finset.range (M + 1)
  let T : Finset (ι → Fin N) := Finset.univ
  have hcard : T.card < S.card := by
    simp only [T, S, Finset.card_univ, Finset.card_range, Fintype.card_fun, Fintype.card_fin, M]
    exact Nat.lt_succ_self (N ^ Fintype.card ι)
  have hmaps : Set.MapsTo (unitCubeBin α hN) (S : Set ℕ) (T : Set (ι → Fin N)) := by
    intro m _
    exact Finset.mem_coe.mpr (Finset.mem_univ _)
  obtain ⟨a, haS, b, hbS, hab_ne, hab_eq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have ha_le : a ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp haS)
  have hb_le : b ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hbS)
  have hordered : ∃ m₁ m₂ : ℕ, m₁ < m₂ ∧ m₂ ≤ M ∧ unitCubeBin α hN m₁ = unitCubeBin α hN m₂ := by
    rcases lt_or_gt_of_ne hab_ne with hlt | hgt
    · exact ⟨a, b, hlt, hb_le, hab_eq⟩
    · exact ⟨b, a, hgt, ha_le, hab_eq.symm⟩
  obtain ⟨m₁, m₂, hm_lt, hm₂_le, hbin_eq⟩ := hordered
  refine ⟨m₂ - m₁, fun i ↦ ⌊(m₂ : ℝ) * α i⌋ - ⌊(m₁ : ℝ) * α i⌋, ?_, ?_, ?_⟩
  · omega
  · omega
  · intro i
    have hbin_i : ⌊(N : ℝ) * Int.fract ((m₁ : ℝ) * α i)⌋₊ =
        ⌊(N : ℝ) * Int.fract ((m₂ : ℝ) * α i)⌋₊ :=
      congrArg Fin.val (congrFun hbin_eq i)
    have hstrict := abs_sub_mul_sub_lt_of_same_bin hN hbin_i
    have hcast_eq : ((m₂ - m₁ : ℕ) : ℝ) * α i - ((⌊(m₂ : ℝ) * α i⌋ - ⌊(m₁ : ℝ) * α i⌋ : ℤ) : ℝ) =
        ((m₂ : ℝ) * α i - (m₁ : ℝ) * α i) - ((⌊(m₂ : ℝ) * α i⌋ : ℝ) - (⌊(m₁ : ℝ) * α i⌋ : ℝ)) := by
      rw [Nat.cast_sub hm_lt.le, Int.cast_sub]
      ring
    rw [hcast_eq]
    exact hstrict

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
