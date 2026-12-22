/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ZetaDerivativeMoments.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Quantitative Prime-Factor, Logarithmic Dirichlet Series, and Weighted Mean-Value Bounds

This module establishes analytic upper bounds for distinct prime factor counts, logarithmic
Dirichlet series, and weighted bilinear Dirichlet polynomial mean values on intervals $[T_1, T_2]$,
under standard Lean axioms.

## Main declarations

* `RiemannZeta.DerivativeMoments.exists_card_primeFactors_le_div_log_log`: quantitative prime-factor
  bound $\omega(n) \le (\log n / \log \log n)(1 + C / \log \log n)$ for $n \ge 3$.
* `RiemannZeta.DerivativeMoments.exists_tsum_log_pow_div_rpow_le`: logarithmic Dirichlet series
  bound $\sum_{n \ge 1} (\log n)^i / n^\sigma \le C / (\sigma - 1)^{i + 1}$ for $1 < \sigma \le 2$.
* `RiemannZeta.DerivativeMoments.exists_dirichlet_poly_bilinear_mean_value_sub_le`: bilinear
  mean-value theorem for Dirichlet polynomials on $[0, T]$.
* `RiemannZeta.DerivativeMoments.exists_weighted_dirichlet_poly_mean_value_sub_le`,
  `RiemannZeta.DerivativeMoments.exists_real_weighted_dirichlet_poly_mean_value_sub_le`: weighted
  bilinear mean-value theorem for Dirichlet polynomials on $[T_1, T_2]$ ($0 < T_1 \le T_2$).

## References

* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Complex Filter Finset MeasureTheory Real
open scoped ArithmeticFunction ComplexConjugate Interval Topology

namespace RiemannZeta.DerivativeMoments

/-! ## Section 1: Quantitative Distinct Prime-Factor Bound -/

private lemma theta_le_log_of_primeCounting_le {n : ℕ} {y : ℝ} (hn : 3 ≤ n) (hy : 2 ≤ y)
    (hcard : Nat.primeCounting ⌊y⌋₊ ≤ n.primeFactors.card) :
    Chebyshev.theta y ≤ Real.log n := by
  set P : Finset ℕ := (Finset.Iic ⌊y⌋₊).filter Nat.Prime
  set Q : Finset ℕ := n.primeFactors
  have hP_card : P.card = Nat.primeCounting ⌊y⌋₊ := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1; ext p; simp [P]
  have hsdiff_card : (P \ Q).card ≤ (Q \ P).card := by
    have h1 := Finset.card_sdiff_add_card_inter P Q
    have h2 := Finset.card_sdiff_add_card_inter Q P
    rw [Finset.inter_comm Q P] at h2; omega
  have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hsum_PQ : ∑ p ∈ P \ Q, Real.log p ≤ ∑ q ∈ Q \ P, Real.log q := calc
    ∑ p ∈ P \ Q, Real.log p ≤ ∑ _ ∈ P \ Q, Real.log y := Finset.sum_le_sum fun p hp ↦ by
        have hpP := (Finset.mem_sdiff.mp hp).1
        exact Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_filter.mp hpP).2.pos)
          ((Nat.cast_le.mpr (Finset.mem_Iic.mp (Finset.mem_filter.mp hpP).1)).trans
            (Nat.floor_le (by linarith)))
    _ = ((P \ Q).card : ℝ) * Real.log y := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Q \ P).card : ℝ) * Real.log y :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsdiff_card) hlogy_nn
    _ = ∑ _ ∈ Q \ P, Real.log y := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ q ∈ Q \ P, Real.log q := Finset.sum_le_sum fun q hq ↦ by
        obtain ⟨hqQ, hqnP⟩ := Finset.mem_sdiff.mp hq
        have hnotle : ¬ (q ≤ ⌊y⌋₊) := fun hle ↦ hqnP
          (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hle, Nat.prime_of_mem_primeFactors hqQ⟩)
        exact Real.log_le_log (by linarith) ((Nat.lt_floor_add_one y).trans_le
          (by exact_mod_cast (by omega : ⌊y⌋₊ + 1 ≤ q))).le
  have hsum_full : ∑ p ∈ P, Real.log p ≤ ∑ q ∈ Q, Real.log q := by
    have h1 := Finset.sum_sdiff (f := fun x : ℕ ↦ Real.log x) (Finset.inter_subset_left : P ∩ Q ⊆ P)
    have h2 := Finset.sum_sdiff (f := fun x : ℕ ↦ Real.log x) (Finset.inter_subset_left : Q ∩ P ⊆ Q)
    rw [Finset.sdiff_inter_self_left] at h1
    rw [Finset.sdiff_inter_self_left, Finset.inter_comm] at h2
    linarith
  have htheta_eq : Chebyshev.theta y = ∑ p ∈ P, Real.log p := by
    rw [Chebyshev.theta_eq_sum_Icc]
    exact Finset.sum_congr (by ext p; simp [P]) fun _ _ ↦ rfl
  have hQ_le : ∑ q ∈ Q, Real.log q ≤ Real.log n := by
    have hprod_pos : (0 : ℝ) < ∏ q ∈ Q, (q : ℝ) :=
      Finset.prod_pos fun q hq ↦ Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hq).pos
    have hprod_le : (∏ q ∈ Q, (q : ℝ)) ≤ n := by
      rw [← Nat.cast_prod]
      exact Nat.cast_le.mpr (Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n))
    rw [← Real.log_prod
      (fun q hq ↦ Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    exact Real.log_le_log hprod_pos hprod_le
  exact htheta_eq.symm ▸ hsum_full.trans hQ_le

/-- Quantitative bound on the number of distinct prime factors: there exists `C > 0` such that
for all `n ≥ 3`, `ω(n) ≤ (log n / log (log n)) * (1 + C / log (log n))`. -/
theorem exists_card_primeFactors_le_div_log_log :
    ∃ C > 0, ∀ n : ℕ, 3 ≤ n →
      (n.primeFactors.card : ℝ) ≤
        Real.log n / Real.log (Real.log n) * (1 + C / Real.log (Real.log n)) := by
  obtain ⟨c, C₁, hc, hC₁, htheta⟩ := Chebyshev.exists_abs_theta_sub_self_le_exp_sqrt_log
  obtain ⟨C₂, hC₂, hpi_bigO⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.exists_pos
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hpi_bigO.bound
  set A : ℝ := 2 * C₁ / c ^ 2
  have hA_nn : 0 ≤ A := by positivity
  have htheta_err : ∀ y : ℝ, 2 ≤ y → |Chebyshev.theta y - y| ≤ A * y / Real.log y := fun y hy ↦ by
    have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith)
    set t : ℝ := c * Real.sqrt (Real.log y)
    have hquad := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t by positivity)
    have ht_eq : t ^ 2 = c ^ 2 * Real.log y := by
      dsimp only [t]; rw [mul_pow, Real.sq_sqrt hlog_pos.le]
    have ht_nn : 0 ≤ t := by positivity
    have hhalf_le : (c ^ 2 * Real.log y) / 2 ≤ Real.exp t := by linarith
    have hexp_le : Real.exp (-c * Real.sqrt (Real.log y)) ≤ 2 / (c ^ 2 * Real.log y) := by
      rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos t) (by positivity)]
      linarith
    calc
      |Chebyshev.theta y - y| ≤ C₁ * y * Real.exp (-c * Real.sqrt (Real.log y)) := htheta y hy
      _ ≤ C₁ * y * (2 / (c ^ 2 * Real.log y)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = A * y / Real.log y := by dsimp only [A]; ring
  set X₀ : ℝ := max (max 8 X₁) (Real.exp (A ^ 2 + 2 * A + 2))
  set B₀ : ℝ := Real.log X₀
  have hX₀_ge8 : 8 ≤ X₀ := (le_max_left 8 X₁).trans (le_max_left _ _)
  have hX₀_geX₁ : X₁ ≤ X₀ := (le_max_right 8 X₁).trans (le_max_left _ _)
  have hB₀_pos : 2 ≤ B₀ := by
    have he2 : Real.exp 2 ≤ 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    simpa [B₀, Real.log_exp] using Real.log_le_log (Real.exp_pos 2) (he2.trans hX₀_ge8)
  have hB₀_geA : A ^ 2 + 2 * A + 2 ≤ B₀ := by
    simpa [B₀, Real.log_exp] using Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  set C_large : ℝ := A + 1 + (A + C₂) * (A + 2)
  set N₀ : ℕ := max 3 (Nat.ceil (Real.exp (Real.exp B₀)))
  have hN₀_gt3 : 3 ≤ N₀ := le_max_left 3 _
  set f_err : ℕ → ℝ := fun n ↦
    ((n.primeFactors.card : ℝ) * Real.log (Real.log n) / Real.log n - 1) * Real.log (Real.log n)
  set C : ℝ := max C_large ((Finset.Ico 3 (N₀ + 1)).sup'
    ⟨3, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hN₀_gt3⟩⟩ fun n ↦ max 1 (f_err n))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun n hn3 ↦ ?_⟩
  have hlogn_gt1 : 1 < Real.log n := by
    have hlt3 : Real.exp 1 < (n : ℝ) :=
      (lt_trans Real.exp_one_lt_d9 (by norm_num)).trans_le (Nat.cast_le.mpr hn3)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlt3
  have hlln_pos : 0 < Real.log (Real.log n) := Real.log_pos hlogn_gt1
  by_cases hn_small : n < N₀ + 1
  · have hsup : f_err n ≤ C := (le_max_right 1 (f_err n)).trans
      ((Finset.le_sup' (fun m ↦ max 1 (f_err m)) (Finset.mem_Ico.mpr ⟨hn3, hn_small⟩)).trans
        (le_max_right _ _))
    have hmul2 : (n.primeFactors.card : ℝ) * Real.log (Real.log n) / Real.log n ≤
        1 + C / Real.log (Real.log n) := by linarith [(le_div_iff₀ hlln_pos).mpr hsup]
    calc
      (n.primeFactors.card : ℝ)
        = (Real.log n / Real.log (Real.log n)) *
            ((n.primeFactors.card : ℝ) * Real.log (Real.log n) / Real.log n) := by
            field_simp [hlln_pos.ne', (by linarith : Real.log n ≠ 0)]
      _ ≤ (Real.log n / Real.log (Real.log n)) * (1 + C / Real.log (Real.log n)) :=
            mul_le_mul_of_nonneg_left hmul2 (div_pos (by linarith) hlln_pos).le
  · push Not at hn_small
    have hexp_le : Real.exp (Real.exp B₀) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 3 _).trans (by omega)))
    have hlog_le : Real.exp B₀ ≤ Real.log n := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
    have hB₀_le_lln : B₀ ≤ Real.log (Real.log n) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlog_le
    set L : ℝ := Real.log (Real.log n)
    have hL_ge2 : 2 ≤ L := hB₀_le_lln.trans' hB₀_pos
    have hL_geA : A ^ 2 + 2 * A + 2 ≤ L := hB₀_le_lln.trans' hB₀_geA
    have hL_pos : 0 < L := by linarith
    set y : ℝ := Real.log n * (1 + (A + 1) / L)
    have hy_ge_logn : Real.log n ≤ y :=
      le_mul_of_one_le_right (by linarith) (by linarith [show 0 ≤ (A + 1) / L by positivity])
    have hy_ge_X₀ : X₀ ≤ y := by
      have hX₀_log : X₀ ≤ Real.log n := by
        simpa [B₀, Real.exp_log (by linarith : 0 < X₀)] using hlog_le
      exact hX₀_log.trans hy_ge_logn
    have hlogy_geL : L ≤ Real.log y := Real.log_le_log (by linarith) hy_ge_logn
    have htheta_gt : Real.log n < Chebyshev.theta y := by
      have herr := (abs_le.mp (htheta_err y (by linarith))).1
      have hsub : y * (1 - A / Real.log y) = y - A * y / Real.log y := by
        have hne : Real.log y ≠ 0 := by linarith
        field_simp [hne]
      have h1 : y * (1 - A / Real.log y) ≤ Chebyshev.theta y := by linarith
      have h2 : y * (1 - A / L) ≤ y * (1 - A / Real.log y) :=
        mul_le_mul_of_nonneg_left (by gcongr) (by linarith)
      have h3 : Real.log n * ((1 + (A + 1) / L) * (1 - A / L)) ≤ Chebyshev.theta y := by
        have hmul : Real.log n * ((1 + (A + 1) / L) * (1 - A / L)) = y * (1 - A / L) := by
          dsimp only [y]; ring
        linarith
      have hpos_num : 0 < L - A * (A + 1) := by nlinarith [hA_nn]
      have h4 : 1 < (1 + (A + 1) / L) * (1 - A / L) := by
        have heq : (1 + (A + 1) / L) * (1 - A / L) - 1 = (L - A * (A + 1)) / L ^ 2 := by
          field_simp [hL_pos.ne']; ring
        rw [← sub_pos, heq]; exact div_pos hpos_num (sq_pos_of_pos hL_pos)
      exact (lt_mul_of_one_lt_right (by linarith) h4).trans_le h3
    have hcard_lt : n.primeFactors.card < Nat.primeCounting ⌊y⌋₊ := by
      by_contra hle; push Not at hle
      exact absurd (theta_le_log_of_primeCounting_le hn3 (by linarith) hle) (not_le.mpr htheta_gt)
    have hpi_bd : (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤
        (y / Real.log y) * (1 + (A + C₂) / Real.log y) := by
      have hpi1 := (abs_le.mp (hX₁ y (hX₀_geX₁.trans hy_ge_X₀))).2
      have hth1 := (abs_le.mp (htheta_err y (by linarith))).2
      rw [Real.norm_of_nonneg (by positivity)] at hpi1
      have hlogy_pos : 0 < Real.log y := by linarith
      have hdiv_le : Chebyshev.theta y / Real.log y ≤ (y + A * y / Real.log y) / Real.log y :=
        div_le_div_of_nonneg_right (by linarith) hlogy_pos.le
      calc
        (Nat.primeCounting ⌊y⌋₊ : ℝ)
          ≤ Chebyshev.theta y / Real.log y + C₂ * (y / Real.log y ^ 2) := by linarith
        _ ≤ (y + A * y / Real.log y) / Real.log y + C₂ * (y / Real.log y ^ 2) :=
            add_le_add hdiv_le le_rfl
        _ = (y / Real.log y) * (1 + (A + C₂) / Real.log y) := by
            field_simp [hlogy_pos.ne']; ring
    have hmain_bd : (n.primeFactors.card : ℝ) ≤ (Real.log n / L) * (1 + C_large / L) := by
      have h1 : (n.primeFactors.card : ℝ) ≤ (Nat.primeCounting ⌊y⌋₊ : ℝ) :=
        Nat.cast_le.mpr hcard_lt.le
      have h2 : y / Real.log y ≤ (Real.log n / L) * (1 + (A + 1) / L) := calc
        y / Real.log y = Real.log n * (1 + (A + 1) / L) * (Real.log y)⁻¹ := by
          dsimp only [y]; ring
        _ ≤ Real.log n * (1 + (A + 1) / L) * L⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hL_pos hlogy_geL) (by positivity)
        _ = (Real.log n / L) * (1 + (A + 1) / L) := by ring
      have h3 : 1 + (A + C₂) / Real.log y ≤ 1 + (A + C₂) / L := by gcongr
      have h4 : (1 + (A + 1) / L) * (1 + (A + C₂) / L) ≤ 1 + C_large / L := by
        have hinv1 : 1 + (A + 1) * (1 / L) ≤ A + 2 := by
          have h1L : 1 / L ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          nlinarith [show 0 ≤ A + 1 by positivity]
        have heq : (1 + (A + 1) / L) * (1 + (A + C₂) / L) =
            1 + ((A + 1) + (A + C₂) * (1 + (A + 1) * (1 / L))) / L := by
          field_simp [hL_pos.ne']; ring
        rw [heq]
        have hnum : (A + 1) + (A + C₂) * (1 + (A + 1) * (1 / L)) ≤ C_large := by
          dsimp only [C_large]
          exact add_le_add (le_refl (A + 1))
            (mul_le_mul_of_nonneg_left hinv1 (show 0 ≤ A + C₂ by positivity))
        gcongr
      have hlogL_nn : 0 ≤ (Real.log n / L) * (1 + (A + 1) / L) :=
        mul_nonneg (div_nonneg (by linarith) hL_pos.le) (by positivity)
      have hdiv_nn : 0 ≤ Real.log n / L := div_nonneg (by linarith) hL_pos.le
      have hlogy_pos : 0 < Real.log y := by linarith
      calc
        (n.primeFactors.card : ℝ) ≤
            (y / Real.log y) * (1 + (A + C₂) / Real.log y) := h1.trans hpi_bd
        _ ≤ ((Real.log n / L) * (1 + (A + 1) / L)) * (1 + (A + C₂) / L) :=
              mul_le_mul h2 h3 (by positivity) hlogL_nn
        _ = (Real.log n / L) * ((1 + (A + 1) / L) * (1 + (A + C₂) / L)) := by ring
        _ ≤ (Real.log n / L) * (1 + C_large / L) := mul_le_mul_of_nonneg_left h4 hdiv_nn
    have hC_le : 1 + C_large / L ≤ 1 + C / L :=
      add_le_add (le_refl 1) (div_le_div_of_nonneg_right (le_max_left C_large _) hL_pos.le)
    have hlogn_nn : 0 ≤ Real.log n := (zero_lt_one.trans hlogn_gt1).le
    exact hmain_bd.trans (mul_le_mul_of_nonneg_left hC_le (div_nonneg hlogn_nn hL_pos.le))

/-! ## Section 2: Logarithmic Dirichlet Series Bound -/

private lemma sum_antidiagonal_choose_add (m i : ℕ) :
    ∑ x ∈ Finset.antidiagonal m, Nat.choose (x.1 + i) i = Nat.choose (m + i + 1) (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.Nat.sum_antidiagonal_succ', ih, show m + 1 + i = m + i + 1 by omega,
      ← Nat.choose_succ_succ']

private lemma antidiagonal_choose_term_eq (m i : ℕ) (q : ℝ) :
    ∑ x ∈ Finset.antidiagonal m,
        (((Nat.choose (x.1 + i) i : ℕ) : ℝ) * q ^ x.1) * q ^ x.2 =
      ((Nat.choose (m + (i + 1)) (i + 1) : ℕ) : ℝ) * q ^ m := by
  have hterm : (∑ x ∈ Finset.antidiagonal m,
      (((Nat.choose (x.1 + i) i : ℕ) : ℝ) * q ^ x.1) * q ^ x.2) =
      ((∑ x ∈ Finset.antidiagonal m, Nat.choose (x.1 + i) i : ℕ) : ℝ) * q ^ m := by
    rw [Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [mul_assoc, ← pow_add, Finset.mem_antidiagonal.mp hx]
  rw [hterm, sum_antidiagonal_choose_add, Nat.add_assoc m i 1]

private lemma tsum_choose_add_pow_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∀ i : ℕ, Summable (fun m : ℕ ↦ ((Nat.choose (m + i) i : ℕ) : ℝ) * q ^ m) ∧
      ∑' m : ℕ, ((Nat.choose (m + i) i : ℕ) : ℝ) * q ^ m = (1 - q)⁻¹ ^ (i + 1) := by
  intro i
  induction i with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add, pow_one]
    exact ⟨summable_geometric_of_lt_one hq0 hq1, tsum_geometric_of_lt_one hq0 hq1⟩
  | succ i ih =>
    have hprod := ih.1.mul_of_nonneg (summable_geometric_of_lt_one hq0 hq1)
      (fun m ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 m)) (fun m ↦ pow_nonneg hq0 m)
    have hsum_anti := summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun m : ℕ ↦ ((Nat.choose (m + i) i : ℕ) : ℝ) * q ^ m) (g := fun m : ℕ ↦ q ^ m) hprod
    have htsum_eq :
        (∑' m : ℕ, ((Nat.choose (m + (i + 1)) (i + 1) : ℕ) : ℝ) * q ^ m) =
          ∑' m : ℕ, ∑ x ∈ Finset.antidiagonal m,
            (((Nat.choose (x.1 + i) i : ℕ) : ℝ) * q ^ x.1) * q ^ x.2 :=
      tsum_congr fun m ↦ (antidiagonal_choose_term_eq m i q).symm
    refine ⟨hsum_anti.congr fun m ↦ antidiagonal_choose_term_eq m i q, ?_⟩
    calc
      ∑' m : ℕ, ((Nat.choose (m + (i + 1)) (i + 1) : ℕ) : ℝ) * q ^ m
        = ∑' m : ℕ, ∑ x ∈ Finset.antidiagonal m,
            (((Nat.choose (x.1 + i) i : ℕ) : ℝ) * q ^ x.1) * q ^ x.2 := htsum_eq
      _ = (∑' m : ℕ, ((Nat.choose (m + i) i : ℕ) : ℝ) * q ^ m) * ∑' m : ℕ, q ^ m :=
            (Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal
              (f := fun m : ℕ ↦ ((Nat.choose (m + i) i : ℕ) : ℝ) * q ^ m)
              (g := fun m : ℕ ↦ q ^ m) ih.1
              (summable_geometric_of_lt_one hq0 hq1) hprod).symm
      _ = (1 - q)⁻¹ ^ (i + 1) * (1 - q)⁻¹ := by
            rw [ih.2, tsum_geometric_of_lt_one hq0 hq1]
      _ = (1 - q)⁻¹ ^ (i + 1 + 1) := (pow_succ _ _).symm

private lemma succ_mul_choose_eq (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => rw [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      rw [Nat.choose_succ_succ' (n + 1) (k + 1), Nat.choose_succ_succ' n (k + 1),
        Nat.choose_succ_succ' n k]
      rw [Nat.choose_succ_succ' n k] at h1
      rw [Nat.choose_succ_succ' n (k + 1)] at h2
      zify at h1 h2 ⊢
      linear_combination h1 + h2

private lemma pow_le_factorial_mul_choose (m i : ℕ) :
    (m : ℝ) ^ i ≤ (i.factorial : ℝ) * ((Nat.choose (m + i) i : ℕ) : ℝ) := by
  have hnat : m ^ i ≤ i.factorial * Nat.choose (m + i) i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hch := succ_mul_choose_eq (m + i) i
      calc
        m ^ (i + 1) = m * m ^ i := by ring
        _ ≤ (m + i + 1) * (i.factorial * Nat.choose (m + i) i) :=
              Nat.mul_le_mul (by omega) ih
        _ = i.factorial * ((m + i + 1) * Nat.choose (m + i) i) := by ring
        _ = i.factorial * ((i + 1) * Nat.choose (m + i + 1) (i + 1)) := by rw [hch]
        _ = (i + 1).factorial * Nat.choose (m + (i + 1)) (i + 1) := by
              rw [Nat.factorial_succ, show m + (i + 1) = m + i + 1 by omega]; ring
  calc
    (m : ℝ) ^ i = ((m ^ i : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((i.factorial * Nat.choose (m + i) i : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    _ = (i.factorial : ℝ) * ((Nat.choose (m + i) i : ℕ) : ℝ) := by push_cast; rfl

/-- Logarithmic Dirichlet series bound: for every `i : ℕ`, there exists `C > 0` such that for all
`1 < σ ≤ 2`, `∑' n : ℕ, (Real.log n) ^ i / (n : ℝ) ^ σ ≤ C / (σ - 1) ^ (i + 1)`. -/
theorem exists_tsum_log_pow_div_rpow_le :
    ∀ i : ℕ, ∃ C > 0, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      Summable (fun n : ℕ ↦ (Real.log n) ^ i / (n : ℝ) ^ σ) ∧
        ∑' n : ℕ, (Real.log n) ^ i / (n : ℝ) ^ σ ≤ C / (σ - 1) ^ (i + 1) := by
  intro i
  set C₀ : ℝ := (2 * Real.log 2) ^ i * (i.factorial : ℝ) * (2 / Real.log 2) ^ (i + 1)
  refine ⟨1 + C₀, by positivity, fun σ hσ1 hσ2 ↦ ?_⟩
  set f : ℕ → ℝ := fun n ↦ (Real.log n) ^ i / (n : ℝ) ^ σ
  have hf_nn : ∀ n : ℕ, 0 ≤ f n := fun n ↦
    div_nonneg (pow_nonneg (Real.log_natCast_nonneg n) i) (Real.rpow_nonneg (Nat.cast_nonneg n) σ)
  set q : ℝ := (2 : ℝ) ^ (-(σ - 1))
  have hq0 : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq1 : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr (sub_pos.mpr hσ1))
  obtain ⟨hchoose_sum, hchoose_val⟩ := tsum_choose_add_pow_eq hq0.le hq1 i
  set g : ℕ → ℝ := fun m ↦
    (2 * Real.log 2) ^ i * (i.factorial : ℝ) * (((Nat.choose (m + i) i : ℕ) : ℝ) * q ^ m)
  have hg_sum : Summable g := hchoose_sum.mul_left _
  have hdyadic_block : ∀ m : ℕ, 1 ≤ m →
      ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n ≤ g m := fun m hm ↦ by
    have hterm : ∀ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
        f n ≤ ((2 * Real.log 2) ^ i * (m : ℝ) ^ i) / ((2 : ℝ) ^ (m : ℝ)) ^ σ := fun n hn ↦ by
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hlo)
      have hlog_le : Real.log n ≤ (2 * Real.log 2) * (m : ℝ) := by
        have h1 : Real.log n ≤ Real.log ((2 ^ (m + 1) : ℕ) : ℝ) :=
          Real.log_le_log hn_pos (Nat.cast_le.mpr hhi.le)
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
        have hm_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 2 * m)
        calc
          Real.log n ≤ ((m + 1 : ℕ) : ℝ) * Real.log 2 := h1
          _ ≤ (2 * (m : ℝ)) * Real.log 2 :=
                mul_le_mul_of_nonneg_right hm_le (Real.log_nonneg one_le_two)
          _ = (2 * Real.log 2) * (m : ℝ) := by ring
      have hnum : (Real.log n) ^ i ≤ (2 * Real.log 2) ^ i * (m : ℝ) ^ i := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Real.log_natCast_nonneg n) hlog_le i
      have hden : ((2 : ℝ) ^ (m : ℝ)) ^ σ ≤ (n : ℝ) ^ σ := by
        rw [Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlo) (by linarith)
      exact div_le_div₀ (by positivity) hnum (by positivity) hden
    have hcard : (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card = 2 ^ m := by
      rw [Nat.card_Ico, pow_succ]; omega
    have hpow_eq : (2 : ℝ) ^ (m : ℝ) / ((2 : ℝ) ^ (m : ℝ)) ^ σ = q ^ m := by
      rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), ← Real.rpow_mul zero_lt_two.le,
        ← Real.rpow_add zero_lt_two, ← Real.rpow_natCast q m, ← Real.rpow_mul zero_lt_two.le]
      congr 1; ring
    have hfac_m := pow_le_factorial_mul_choose m i
    calc
      ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n
        ≤ ∑ _ ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
            ((2 * Real.log 2) ^ i * (m : ℝ) ^ i) / ((2 : ℝ) ^ (m : ℝ)) ^ σ :=
              Finset.sum_le_sum hterm
      _ = (2 * Real.log 2) ^ i * (m : ℝ) ^ i * q ^ m := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
              ← Real.rpow_natCast (2 : ℝ) m, ← hpow_eq]
            ring
      _ ≤ (2 * Real.log 2) ^ i * ((i.factorial : ℝ) * ((Nat.choose (m + i) i : ℕ) : ℝ)) * q ^ m :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfac_m (by positivity)) (by positivity)
      _ = g m := by dsimp only [g]; ring
  have hpart_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, f n ≤ f 1 + ∑' m : ℕ, g m := fun N ↦ by
    have hsub : Finset.range N ⊆ insert 0 (insert 1
        ((Finset.range N).biUnion fun m ↦ Finset.Ico (2 ^ m) (2 ^ (m + 1)))) := fun n hn ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Finset.mem_insert_self _ _
      rcases eq_or_ne n 1 with rfl | hn1
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ?_))
      have hm1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
      exact ⟨Nat.log 2 n, Finset.mem_range.mpr (lt_of_le_of_lt (Nat.lt_pow_self one_lt_two).le
        (hm1.trans_lt (Finset.mem_range.mp hn))),
        Finset.mem_Ico.mpr ⟨hm1, Nat.lt_pow_succ_log_self one_lt_two n⟩⟩
    have hf0 : f 0 = 0 := by simp [f, Real.zero_rpow (by linarith : σ ≠ 0)]
    have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ)
        fun m ↦ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := fun a _ b _ hab ↦
      Finset.disjoint_left.mpr fun x hxa hxb ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Ico.mp hxa; obtain ⟨_, _⟩ := Finset.mem_Ico.mp hxb
        rcases lt_or_gt_of_ne hab with hlt | hlt
        · have := Nat.pow_le_pow_right two_pos hlt; omega
        · have := Nat.pow_le_pow_right two_pos hlt; omega
    have hins : ∀ (a : ℕ) (s : Finset ℕ), ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := fun a s ↦ by
      by_cases ha : a ∈ s
      · rw [Finset.insert_eq_of_mem ha]; exact le_add_of_nonneg_left (hf_nn a)
      · rw [Finset.sum_insert ha]
    have hbi : ∑ m ∈ Finset.range N, ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n ≤
        ∑ m ∈ Finset.range N, g m := Finset.sum_le_sum fun m _ ↦ by
      rcases eq_or_ne m 0 with rfl | hm
      · have hIco12 : Finset.Ico (2 ^ 0) (2 ^ 1) = {1} := by decide
        rw [hIco12, Finset.sum_singleton]
        have hg0_eq : g 0 = (2 * Real.log 2) ^ i * (i.factorial : ℝ) := by simp [g]
        rw [hg0_eq]
        rcases eq_or_ne i 0 with rfl | hi
        · simp [f]
        · simp only [f, Nat.cast_one, Real.log_one, zero_pow hi, zero_div]
          positivity
      · exact hdyadic_block m (Nat.pos_of_ne_zero hm)
    calc
      ∑ n ∈ Finset.range N, f n
        ≤ ∑ n ∈ insert 0 (insert 1
            ((Finset.range N).biUnion fun m ↦ Finset.Ico (2 ^ m) (2 ^ (m + 1)))), f n :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hf_nn n
      _ ≤ f 0 + (f 1 + ∑ n ∈ (Finset.range N).biUnion
            (fun m ↦ Finset.Ico (2 ^ m) (2 ^ (m + 1))), f n) :=
              (hins _ _).trans (add_le_add_right (hins _ _) (f 0))
      _ = f 1 + ∑ m ∈ Finset.range N, ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), f n := by
            rw [hf0, zero_add, Finset.sum_biUnion hdisj]
      _ ≤ f 1 + ∑ m ∈ Finset.range N, g m := by gcongr
      _ ≤ f 1 + ∑' m : ℕ, g m := by
            gcongr
            exact hg_sum.sum_le_tsum (Finset.range N) fun m _ ↦ by dsimp only [g]; positivity
  have hf_sum : Summable f := summable_of_sum_range_le hf_nn hpart_le
  refine ⟨hf_sum, ?_⟩
  have hf1_le : f 1 ≤ 1 / (σ - 1) ^ (i + 1) := by
    have h1_le : 1 ≤ 1 / (σ - 1) ^ (i + 1) :=
      (one_le_div (pow_pos (sub_pos.mpr hσ1) _)).mpr
        (pow_le_one₀ (sub_nonneg.mpr hσ1.le) (by linarith))
    rcases eq_or_ne i 0 with rfl | hi
    · simpa [f] using h1_le
    · simp only [f, Nat.cast_one, Real.log_one, zero_pow hi, zero_div, one_div]
      positivity
  have hg_tsum_le : ∑' m : ℕ, g m ≤ C₀ / (σ - 1) ^ (i + 1) := by
    have hinv_le : (1 - q)⁻¹ ≤ (2 / Real.log 2) / (σ - 1) := by
      set t : ℝ := (σ - 1) * Real.log 2
      have ht0 : 0 < t := mul_pos (sub_pos.mpr hσ1) (Real.log_pos one_lt_two)
      have ht1 : t ≤ 1 := by
        have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
        nlinarith
      have hge : t / 2 ≤ 1 - q := by
        rw [show q = Real.exp (-t) by
          dsimp only [q, t]; rw [Real.rpow_def_of_pos zero_lt_two]; congr 1; ring, Real.exp_neg]
        have hinv : (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ :=
          inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp t])
        have hfrac : t / 2 ≤ 1 - (1 + t)⁻¹ := by
          rw [le_sub_iff_add_le, inv_eq_one_div, div_add_div _ _ two_ne_zero (by linarith),
            div_le_one (by positivity)]
          nlinarith
        linarith
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (sub_pos.mpr hσ1)]
      calc
        1 * (σ - 1) = (2 / Real.log 2) * (t / 2) := by
          dsimp only [t]; field_simp [Real.log_ne_zero_of_pos_of_ne_one zero_lt_two (by norm_num)]
        _ ≤ (2 / Real.log 2) * (1 - q) := mul_le_mul_of_nonneg_left hge (by positivity)
    rw [tsum_mul_left, hchoose_val]
    calc
      (2 * Real.log 2) ^ i * (i.factorial : ℝ) * (1 - q)⁻¹ ^ (i + 1)
        ≤ (2 * Real.log 2) ^ i * (i.factorial : ℝ) * ((2 / Real.log 2) / (σ - 1)) ^ (i + 1) := by
            gcongr
      _ = C₀ / (σ - 1) ^ (i + 1) := by dsimp only [C₀]; rw [div_pow]; ring
  calc
    ∑' n : ℕ, f n ≤ f 1 + ∑' m : ℕ, g m := hf_sum.tsum_le_of_sum_range_le hpart_le
    _ ≤ 1 / (σ - 1) ^ (i + 1) + C₀ / (σ - 1) ^ (i + 1) := add_le_add hf1_le hg_tsum_le
    _ = (1 + C₀) / (σ - 1) ^ (i + 1) := by ring

/-! ## Section 3: Weighted Dirichlet Polynomial Mean Value -/

private lemma four_mul_eq_polarization (z w : ℂ) :
    (4 : ℂ) * (z * star w) =
      (((‖z + w‖ ^ 2 - ‖z - w‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((‖z + Complex.I * w‖ ^ 2 - ‖z - Complex.I * w‖ ^ 2 : ℝ) : ℂ)) := by
  have hsq : ∀ u : ℂ, ((‖u‖ ^ 2 : ℝ) : ℂ) = u * star u := fun u ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [Complex.ofReal_sub, Complex.ofReal_sub, hsq, hsq, hsq, hsq]
  simp only [map_add, map_sub, map_mul, Complex.star_def, Complex.conj_I]
  ring_nf; rw [Complex.I_sq]; ring

private lemma dirichlet_poly_norm_sub_le {C₀ : ℝ}
    (hMV : ∀ (c : ℕ → ℂ), c 0 = 0 →
      Summable (fun n : ℕ ↦ ‖c n‖) → Summable (fun n : ℕ ↦ (n : ℝ) * ‖c n‖ ^ 2) → ∀ T : ℝ,
        |(∫ t in (0 : ℝ)..T, ‖∑' n : ℕ, c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
          T * ∑' n : ℕ, ‖c n‖ ^ 2| ≤ 2 * C₀ * ∑' n : ℕ, (n : ℝ) * ‖c n‖ ^ 2)
    (N : ℕ) (c : ℕ → ℂ) (T : ℝ) :
    |(∫ t in (0 : ℝ)..T, ‖∑ n ∈ Finset.Icc 1 N, c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) -
      T * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2| ≤
      2 * C₀ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2 := by
  let c' : ℕ → ℂ := fun n ↦ if 1 ≤ n ∧ n ≤ N then c n else 0
  have hc'out : ∀ n ∉ Finset.Icc 1 N, c' n = 0 := fun n hn ↦ by
    rw [Finset.mem_Icc] at hn; simp [c', hn]
  have hsum1 : Summable (fun n : ℕ ↦ ‖c' n‖) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun n hn ↦ by simp [hc'out n hn]
  have hsum2 : Summable (fun n : ℕ ↦ (n : ℝ) * ‖c' n‖ ^ 2) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 N) fun n hn ↦ by simp [hc'out n hn]
  have htsum2 : (∑' n : ℕ, (n : ℝ) * ‖c' n‖ ^ 2) = ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2 := by
    rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun n hn ↦ by simp [hc'out n hn])]
    exact Finset.sum_congr rfl fun n hn ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn; simp [c', h1, h2]
  have htsum_sq : (∑' n : ℕ, ‖c' n‖ ^ 2) = ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2 := by
    rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun n hn ↦ by simp [hc'out n hn])]
    exact Finset.sum_congr rfl fun n hn ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn; simp [c', h1, h2]
  have hpoly : ∀ t : ℝ, (∑' n : ℕ, c' n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) =
      ∑ n ∈ Finset.Icc 1 N, c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I) := fun t ↦ by
    rw [tsum_eq_sum (s := Finset.Icc 1 N) (fun n hn ↦ by simp [hc'out n hn])]
    exact Finset.sum_congr rfl fun n hn ↦ by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn; simp [c', h1, h2]
  have hmain := hMV c' (by simp [c']) hsum1 hsum2 T
  simp_rw [hpoly] at hmain
  rwa [htsum_sq, htsum2] at hmain

private lemma continuous_dirichletPoly (N : ℕ) (a : ℕ → ℂ) :
    Continuous (fun t : ℝ ↦ ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
  have hsum : ∀ s : Finset ℕ, (∀ n ∈ s, n ≠ 0) →
      Continuous (fun t : ℝ ↦ ∑ n ∈ s, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact continuous_const
    | @insert n s hn ih =>
      intro hs
      simp only [Finset.sum_insert hn]
      refine Continuous.add (continuous_const.mul ?_)
        (ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))
      have hn_ne : n ≠ 0 := hs n (Finset.mem_insert_self n s)
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
      refine Continuous.congr
        (f := fun t : ℝ ↦ Complex.exp (-(t : ℂ) * (Real.log n : ℂ) * Complex.I))
        (by fun_prop) fun t ↦ ?_
      rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log (Nat.cast_nonneg n)]
      congr 1; ring
  exact hsum (Finset.Icc 1 N) fun n hn ↦ Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1

/-- Bilinear mean-value theorem for Dirichlet polynomials on `[0, T]`. -/
theorem exists_dirichlet_poly_bilinear_mean_value_sub_le :
    ∃ C > 0, ∀ (N : ℕ) (a b : ℕ → ℂ) (T : ℝ),
      ‖(∫ t in (0 : ℝ)..T,
          (∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) *
            star (∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))) -
        (T : ℂ) * ∑ n ∈ Finset.Icc 1 N, a n * star (b n)‖ ≤
        C * Real.sqrt ((∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖a n‖ ^ 2) *
          (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖b n‖ ^ 2)) := by
  obtain ⟨C₀, hC₀, hMV⟩ := RiemannZeta.PairCorrelation.exists_dirichlet_series_mean_value_sub_le
  refine ⟨4 * C₀, by positivity, fun N a b T ↦ ?_⟩
  let D : (ℕ → ℂ) → ℝ → ℂ := fun c t ↦
    ∑ n ∈ Finset.Icc 1 N, c n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)
  let Q : (ℕ → ℂ) → ℝ := fun c ↦
    (∫ t in (0 : ℝ)..T, ‖D c t‖ ^ 2) - T * ∑ n ∈ Finset.Icc 1 N, ‖c n‖ ^ 2
  have hQ_bd : ∀ c : ℕ → ℂ, |Q c| ≤ 2 * C₀ * ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖c n‖ ^ 2 :=
    fun c ↦ dirichlet_poly_norm_sub_le hMV N c T
  have hlin_bd : ∀ u v : ℕ → ℂ,
      ‖(∫ t in (0 : ℝ)..T, D u t * star (D v t)) -
        (T : ℂ) * ∑ n ∈ Finset.Icc 1 N, u n * star (v n)‖ ≤
        2 * C₀ * ((∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖u n‖ ^ 2) +
          (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖v n‖ ^ 2)) := fun u v ↦ by
    have hcontU : Continuous (D u) := continuous_dirichletPoly N u
    have hcontV : Continuous (D v) := continuous_dirichletPoly N v
    have hint : ∀ f : ℝ → ℂ, Continuous f → IntervalIntegrable (fun t ↦ ‖f t‖ ^ 2) volume 0 T :=
      fun f hf ↦ (hf.norm.pow 2).intervalIntegrable 0 T
    have hpol_int :
        (4 : ℂ) * (∫ t in (0 : ℝ)..T, D u t * star (D v t)) =
          (((∫ t in (0 : ℝ)..T, ‖D u t + D v t‖ ^ 2) -
              ∫ t in (0 : ℝ)..T, ‖D u t - D v t‖ ^ 2 : ℝ) : ℂ) +
            Complex.I * (((∫ t in (0 : ℝ)..T, ‖D u t + Complex.I * D v t‖ ^ 2) -
              ∫ t in (0 : ℝ)..T, ‖D u t - Complex.I * D v t‖ ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      simp_rw [four_mul_eq_polarization (D u _) (D v _)]
      have h12 : IntervalIntegrable
          (fun t ↦ ((‖D u t + D v t‖ ^ 2 - ‖D u t - D v t‖ ^ 2 : ℝ) : ℂ)) volume 0 T :=
        Complex.continuous_ofReal.comp ((hcontU.add hcontV).norm.pow 2 |>.sub
          ((hcontU.sub hcontV).norm.pow 2)) |>.intervalIntegrable 0 T
      have h34 : IntervalIntegrable
          (fun t ↦ Complex.I * ((‖D u t + Complex.I * D v t‖ ^ 2 -
            ‖D u t - Complex.I * D v t‖ ^ 2 : ℝ) : ℂ)) volume 0 T :=
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((hcontU.add (continuous_const.mul hcontV)).norm.pow 2 |>.sub
            ((hcontU.sub (continuous_const.mul hcontV)).norm.pow 2)))).intervalIntegrable 0 T
      rw [intervalIntegral.integral_add h12 h34, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_sub (hint (fun t ↦ D u t + D v t) (hcontU.add hcontV))
          (hint (fun t ↦ D u t - D v t) (hcontU.sub hcontV)),
        intervalIntegral.integral_sub
          (hint (fun t ↦ D u t + Complex.I * D v t) (hcontU.add (continuous_const.mul hcontV)))
          (hint (fun t ↦ D u t - Complex.I * D v t) (hcontU.sub (continuous_const.mul hcontV)))]
    have hpol_sum :
        (4 : ℂ) * ((T : ℂ) * ∑ n ∈ Finset.Icc 1 N, u n * star (v n)) =
          (((T * ∑ n ∈ Finset.Icc 1 N, ‖u n + v n‖ ^ 2 -
              T * ∑ n ∈ Finset.Icc 1 N, ‖u n - v n‖ ^ 2 : ℝ) : ℂ) +
            Complex.I * ((T * ∑ n ∈ Finset.Icc 1 N, ‖u n + Complex.I * v n‖ ^ 2 -
              T * ∑ n ∈ Finset.Icc 1 N, ‖u n - Complex.I * v n‖ ^ 2 : ℝ) : ℂ)) := by
      have hsub_sum : ∀ f g : ℕ → ℝ,
          ((T * ∑ n ∈ Finset.Icc 1 N, f n - T * ∑ n ∈ Finset.Icc 1 N, g n : ℝ) : ℂ) =
            (T : ℂ) * ∑ n ∈ Finset.Icc 1 N, ((f n - g n : ℝ) : ℂ) := fun f g ↦ by
        rw [← mul_sub, ← Finset.sum_sub_distrib, Complex.ofReal_mul, Complex.ofReal_sum]
      have hrhs : (T : ℂ) * ∑ n ∈ Finset.Icc 1 N, ((‖u n + v n‖ ^ 2 - ‖u n - v n‖ ^ 2 : ℝ) : ℂ) +
          Complex.I * ((T : ℂ) * ∑ n ∈ Finset.Icc 1 N,
            ((‖u n + Complex.I * v n‖ ^ 2 - ‖u n - Complex.I * v n‖ ^ 2 : ℝ) : ℂ)) =
          (T : ℂ) * ∑ n ∈ Finset.Icc 1 N,
            (((‖u n + v n‖ ^ 2 - ‖u n - v n‖ ^ 2 : ℝ) : ℂ) +
              Complex.I *
                ((‖u n + Complex.I * v n‖ ^ 2 - ‖u n - Complex.I * v n‖ ^ 2 : ℝ) : ℂ)) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
      have hlhs : (4 : ℂ) * ((T : ℂ) * ∑ n ∈ Finset.Icc 1 N, u n * star (v n)) =
          (T : ℂ) * ∑ n ∈ Finset.Icc 1 N, (4 : ℂ) * (u n * star (v n)) := by
        rw [← mul_assoc, mul_comm (4 : ℂ) (T : ℂ), mul_assoc, Finset.mul_sum]
      rw [hsub_sum, hsub_sum, hrhs, hlhs]
      exact congrArg ((T : ℂ) * ·)
        (Finset.sum_congr rfl fun n _ ↦ four_mul_eq_polarization (u n) (v n))
    have hQ_comb : ∀ α : ℂ, Q (fun n ↦ u n + α * v n) =
        (∫ t in (0 : ℝ)..T, ‖D u t + α * D v t‖ ^ 2) -
          T * ∑ n ∈ Finset.Icc 1 N, ‖u n + α * v n‖ ^ 2 := fun α ↦ by
      dsimp only [Q]
      have hint_eq : (∫ t in (0 : ℝ)..T, ‖D (fun n ↦ u n + α * v n) t‖ ^ 2) =
          ∫ t in (0 : ℝ)..T, ‖D u t + α * D v t‖ ^ 2 :=
        intervalIntegral.integral_congr fun t _ ↦ by
          congr 2; simp only [D, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hint_eq]
    have hdiff_eq :
        (4 : ℂ) * ((∫ t in (0 : ℝ)..T, D u t * star (D v t)) -
            (T : ℂ) * ∑ n ∈ Finset.Icc 1 N, u n * star (v n)) =
          ((Q (fun n ↦ u n + v n) - Q (fun n ↦ u n - v n) : ℝ) : ℂ) +
            Complex.I * ((Q (fun n ↦ u n + Complex.I * v n) -
              Q (fun n ↦ u n - Complex.I * v n) : ℝ) : ℂ) := by
      have hQ1 := by simpa using hQ_comb 1
      have hQ2 := by simpa [sub_eq_add_neg] using hQ_comb (-1)
      have hQ3 := hQ_comb Complex.I
      have hQ4 := by simpa [sub_eq_add_neg] using hQ_comb (-Complex.I)
      rw [mul_sub, hpol_int, hpol_sum]
      simp only [sub_eq_add_neg] at hQ1 hQ2 hQ3 hQ4 ⊢
      rw [hQ1, hQ2, hQ3, hQ4]; push_cast; ring
    have hnorm4 :
        4 * ‖(∫ t in (0 : ℝ)..T, D u t * star (D v t)) -
            (T : ℂ) * ∑ n ∈ Finset.Icc 1 N, u n * star (v n)‖ ≤
          |Q (fun n ↦ u n + v n)| + |Q (fun n ↦ u n - v n)| +
            |Q (fun n ↦ u n + Complex.I * v n)| + |Q (fun n ↦ u n - Complex.I * v n)| := by
      have hnrm := congrArg norm hdiff_eq
      rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num] at hnrm
      rw [hnrm]
      calc
        ‖((Q (fun n ↦ u n + v n) - Q (fun n ↦ u n - v n) : ℝ) : ℂ) +
            Complex.I * ((Q (fun n ↦ u n + Complex.I * v n) -
              Q (fun n ↦ u n - Complex.I * v n) : ℝ) : ℂ)‖
          ≤ ‖((Q (fun n ↦ u n + v n) - Q (fun n ↦ u n - v n) : ℝ) : ℂ)‖ +
              ‖Complex.I * ((Q (fun n ↦ u n + Complex.I * v n) -
                Q (fun n ↦ u n - Complex.I * v n) : ℝ) : ℂ)‖ := norm_add_le _ _
        _ = |Q (fun n ↦ u n + v n) - Q (fun n ↦ u n - v n)| +
              |Q (fun n ↦ u n + Complex.I * v n) - Q (fun n ↦ u n - Complex.I * v n)| := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ |Q (fun n ↦ u n + v n)| + |Q (fun n ↦ u n - v n)| +
              |Q (fun n ↦ u n + Complex.I * v n)| + |Q (fun n ↦ u n - Complex.I * v n)| := by
              linarith [abs_sub (Q fun n ↦ u n + v n) (Q fun n ↦ u n - v n),
                abs_sub (Q fun n ↦ u n + Complex.I * v n) (Q fun n ↦ u n - Complex.I * v n)]
    have hsum_par :
        (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖u n + v n‖ ^ 2) +
          (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖u n - v n‖ ^ 2) +
          (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖u n + Complex.I * v n‖ ^ 2) +
          (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖u n - Complex.I * v n‖ ^ 2) =
          4 * ((∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖u n‖ ^ 2) +
            (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖v n‖ ^ 2)) := by
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have p1 := parallelogram_law_with_norm ℂ (u n) (v n)
      have p2 := parallelogram_law_with_norm ℂ (u n) (Complex.I * v n)
      rw [norm_mul, Complex.norm_I, one_mul] at p2
      calc
        (n : ℝ) * ‖u n + v n‖ ^ 2 + (n : ℝ) * ‖u n - v n‖ ^ 2 +
            (n : ℝ) * ‖u n + Complex.I * v n‖ ^ 2 + (n : ℝ) * ‖u n - Complex.I * v n‖ ^ 2
          = (n : ℝ) * ((‖u n + v n‖ ^ 2 + ‖u n - v n‖ ^ 2) +
              (‖u n + Complex.I * v n‖ ^ 2 + ‖u n - Complex.I * v n‖ ^ 2)) := by ring
        _ = (n : ℝ) * (2 * (‖u n‖ ^ 2 + ‖v n‖ ^ 2) + 2 * (‖u n‖ ^ 2 + ‖v n‖ ^ 2)) := by
            rw [p1, p2]
        _ = 4 * ((n : ℝ) * ‖u n‖ ^ 2 + (n : ℝ) * ‖v n‖ ^ 2) := by ring
    have hlin :
        2 * C₀ * (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖u n + v n‖ ^ 2) +
          2 * C₀ * (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖u n - v n‖ ^ 2) +
          2 * C₀ * (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖u n + Complex.I * v n‖ ^ 2) +
          2 * C₀ * (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖u n - Complex.I * v n‖ ^ 2) =
          4 * (2 * C₀ * ((∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖u n‖ ^ 2) +
            (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖v n‖ ^ 2))) := by
      rw [← mul_add, ← mul_add, ← mul_add, hsum_par]; ring
    have hq1 := hQ_bd (fun n ↦ u n + v n)
    have hq2 := hQ_bd (fun n ↦ u n - v n)
    have hq3 := hQ_bd (fun n ↦ u n + Complex.I * v n)
    have hq4 := hQ_bd (fun n ↦ u n - Complex.I * v n)
    linarith
  set Sa : ℝ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖a n‖ ^ 2
  set Sb : ℝ := ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖b n‖ ^ 2
  have hSa_nn : 0 ≤ Sa := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hSb_nn : 0 ≤ Sb := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hzero_left : ∀ x y : ℕ → ℂ, (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖x n‖ ^ 2) = 0 →
      ‖(∫ t in (0 : ℝ)..T, D x t * star (D y t)) -
        (T : ℂ) * ∑ n ∈ Finset.Icc 1 N, x n * star (y n)‖ = 0 := fun x y hSx0 ↦ by
    have hx0 : ∀ n ∈ Finset.Icc 1 N, x n = 0 := fun n hn ↦ by
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ by positivity)).mp hSx0 n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
      rcases mul_eq_zero.mp hterm0 with h | h
      · linarith
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have hX0 : ∀ t : ℝ, D x t = 0 := fun t ↦ Finset.sum_eq_zero fun n hn ↦ by simp [hx0 n hn]
    have hsum0 : ∑ n ∈ Finset.Icc 1 N, x n * star (y n) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by simp [hx0 n hn]
    rw [hsum0]; simp [hX0]
  have hzero_right : ∀ x y : ℕ → ℂ, (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖y n‖ ^ 2) = 0 →
      ‖(∫ t in (0 : ℝ)..T, D x t * star (D y t)) -
        (T : ℂ) * ∑ n ∈ Finset.Icc 1 N, x n * star (y n)‖ = 0 := fun x y hSy0 ↦ by
    have hy0 : ∀ n ∈ Finset.Icc 1 N, y n = 0 := fun n hn ↦ by
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ ↦ by positivity)).mp hSy0 n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
      rcases mul_eq_zero.mp hterm0 with h | h
      · linarith
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    have hY0 : ∀ t : ℝ, D y t = 0 := fun t ↦ Finset.sum_eq_zero fun n hn ↦ by simp [hy0 n hn]
    have hsum0 : ∑ n ∈ Finset.Icc 1 N, x n * star (y n) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by simp [hy0 n hn]
    rw [hsum0]; simp [hY0]
  rcases eq_or_lt_of_le hSa_nn with hSa0 | hSa_pos
  · exact (hzero_left a b hSa0.symm).le.trans (by positivity)
  rcases eq_or_lt_of_le hSb_nn with hSb0 | hSb_pos
  · exact (hzero_right a b hSb0.symm).le.trans (by positivity)
  set lam : ℝ := Real.sqrt (Real.sqrt (Sb / Sa))
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (div_pos hSb_pos hSa_pos))
  let u : ℕ → ℂ := fun n ↦ (lam : ℂ) * a n
  let v : ℕ → ℂ := fun n ↦ (lam⁻¹ : ℂ) * b n
  have huv_int : ∀ t : ℝ, D u t * star (D v t) = D a t * star (D b t) := fun t ↦ by
    have hU : D u t = (lam : ℂ) * D a t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [u]; ring
    have hV : D v t = (lam⁻¹ : ℂ) * D b t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [v]; ring
    rw [hU, hV, star_mul', ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
      mul_right_comm (lam : ℂ) (D a t) ((lam⁻¹ : ℝ) : ℂ), ← Complex.ofReal_mul,
      mul_inv_cancel₀ hlam_pos.ne', Complex.ofReal_one, one_mul]
  have huv_sum : ∑ n ∈ Finset.Icc 1 N, u n * star (v n) =
      ∑ n ∈ Finset.Icc 1 N, a n * star (b n) := Finset.sum_congr rfl fun n _ ↦ by
    dsimp only [u, v]
    rw [star_mul', ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
      mul_right_comm (lam : ℂ) (a n) ((lam⁻¹ : ℝ) : ℂ), ← Complex.ofReal_mul,
      mul_inv_cancel₀ hlam_pos.ne', Complex.ofReal_one, one_mul]
  have hSu : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖u n‖ ^ 2 = Real.sqrt (Sa * Sb) := by
    have hlam_sq : lam ^ 2 = Real.sqrt (Sb / Sa) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖u n‖ ^ 2 = lam ^ 2 * Sa := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp only [u]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le, mul_pow]
        ring
      _ = Real.sqrt (Sa * Sb) := by
        rw [hlam_sq, Real.sqrt_div hSb_nn, div_mul_comm, Real.div_sqrt, ← Real.sqrt_mul hSa_nn]
  have hSv : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖v n‖ ^ 2 = Real.sqrt (Sa * Sb) := by
    have hlam_inv_sq : (lam⁻¹) ^ 2 = Real.sqrt (Sa / Sb) := by
      rw [inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.sqrt_inv, inv_div]
    calc
      ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖v n‖ ^ 2 = (lam⁻¹) ^ 2 * Sb := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp only [v]
        rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
          Real.norm_of_nonneg (inv_pos.mpr hlam_pos).le, mul_pow]
        ring
      _ = Real.sqrt (Sa * Sb) := by
        rw [hlam_inv_sq, Real.sqrt_div hSa_nn, div_mul_comm, Real.div_sqrt, ← Real.sqrt_mul hSb_nn,
          mul_comm Sb Sa]
  have hbd := hlin_bd u v
  simp_rw [huv_int] at hbd
  rw [huv_sum, hSu, hSv] at hbd
  exact hbd.trans_eq (by ring)

/-- Weighted bilinear mean-value theorem for Dirichlet polynomials on `[T₁, T₂]` (`0 < T₁ ≤ T₂`)
with a complex-valued differentiable weight `w`. -/
theorem exists_weighted_dirichlet_poly_mean_value_sub_le :
    ∃ C > 0, ∀ (w w' : ℝ → ℂ) {T₁ T₂ : ℝ}, 0 < T₁ → T₁ ≤ T₂ →
      (∀ t ∈ Set.Icc T₁ T₂, HasDerivAt w (w' t) t) →
      IntervalIntegrable w' volume T₁ T₂ →
      ∀ (N : ℕ) (a b : ℕ → ℂ),
        ‖(∫ t in T₁..T₂, w t *
            (∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) *
              star (∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))) -
          (∫ t in T₁..T₂, w t) * ∑ n ∈ Finset.Icc 1 N, a n * star (b n)‖ ≤
          C * (‖w T₁‖ + ‖w T₂‖ + ∫ t in T₁..T₂, ‖w' t‖) *
            Real.sqrt ((∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖a n‖ ^ 2) *
              (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖b n‖ ^ 2)) := by
  obtain ⟨C, hC, hbil⟩ := exists_dirichlet_poly_bilinear_mean_value_sub_le
  refine ⟨C, hC, fun w w' {T₁ T₂} _ hT hw hw' N a b ↦ ?_⟩
  let A : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)
  let B : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)
  let S : ℂ := ∑ n ∈ Finset.Icc 1 N, a n * star (b n)
  let M : ℝ := Real.sqrt ((∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖a n‖ ^ 2) *
    (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖b n‖ ^ 2))
  let G : ℝ → ℂ := fun t ↦ (∫ u in (0 : ℝ)..t, A u * star (B u)) - (t : ℂ) * S
  let G' : ℝ → ℂ := fun t ↦ A t * star (B t) - S
  have hcontAB : Continuous (fun t ↦ A t * star (B t)) :=
    (continuous_dirichletPoly N a).mul (continuous_star.comp (continuous_dirichletPoly N b))
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (G' t) t := fun t ↦ by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hcontAB.intervalIntegrable 0 t)
      (hcontAB.stronglyMeasurableAtFilter _ _) hcontAB.continuousAt
    have h2 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * S) (1 * S) t :=
      Complex.ofRealCLM.hasDerivAt.mul_const S
    have h3 : HasDerivAt (fun u : ℝ ↦ (∫ x in (0 : ℝ)..u, A x * star (B x)) - (u : ℂ) * S)
        (A t * star (B t) - S) t := by
      convert h1.sub h2 using 1
      ring
    exact h3
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t ht ↦ hw t (Set.uIcc_of_le hT ▸ ht)) (fun t _ ↦ hG_deriv t)
    hw' ((hcontAB.sub continuous_const).intervalIntegrable T₁ T₂)
  have hw_cont : ContinuousOn w (Set.Icc T₁ T₂) :=
    fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt
  have hint_wAB : IntervalIntegrable (fun t ↦ w t * (A t * star (B t))) volume T₁ T₂ :=
    (hw_cont.mul hcontAB.continuousOn).intervalIntegrable_of_Icc hT
  have hint_wS : IntervalIntegrable (fun t ↦ w t * S) volume T₁ T₂ :=
    (hw_cont.mul continuousOn_const).intervalIntegrable_of_Icc hT
  have hlhs_eq : (∫ t in T₁..T₂, w t * G' t) =
      (∫ t in T₁..T₂, w t * A t * star (B t)) - (∫ t in T₁..T₂, w t) * S := by
    have hsub_fn : (fun t ↦ w t * G' t) = fun t ↦ w t * (A t * star (B t)) - w t * S := by
      ext t; dsimp only [G']; ring
    rw [hsub_fn, intervalIntegral.integral_sub hint_wAB hint_wS,
      intervalIntegral.integral_mul_const]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by ring
  have hgoal_eq : (∫ t in T₁..T₂, w t * A t * star (B t)) - (∫ t in T₁..T₂, w t) * S =
      w T₂ * G T₂ - w T₁ * G T₁ - ∫ t in T₁..T₂, w' t * G t := hlhs_eq.symm.trans hibp
  rw [show (∫ t in T₁..T₂, w t * (∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) *
      star (∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))) -
      (∫ t in T₁..T₂, w t) * ∑ n ∈ Finset.Icc 1 N, a n * star (b n) =
      (∫ t in T₁..T₂, w t * A t * star (B t)) - (∫ t in T₁..T₂, w t) * S from rfl, hgoal_eq]
  have hint_wG : IntervalIntegrable (fun t ↦ w' t * G t) volume T₁ T₂ :=
    hw'.mul_continuousOn ((continuous_iff_continuousAt.mpr fun t ↦
      (hG_deriv t).continuousAt).continuousOn)
  have hint_norm : ‖∫ t in T₁..T₂, w' t * G t‖ ≤ C * M * ∫ t in T₁..T₂, ‖w' t‖ := calc
    ‖∫ t in T₁..T₂, w' t * G t‖
      ≤ ∫ t in T₁..T₂, ‖w' t * G t‖ := intervalIntegral.norm_integral_le_integral_norm hT
    _ ≤ ∫ t in T₁..T₂, ‖w' t‖ * (C * M) := intervalIntegral.integral_mono_on hT
          hint_wG.norm (hw'.norm.mul_const (C * M)) fun t _ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbil N a b t) (norm_nonneg _)
    _ = C * M * ∫ t in T₁..T₂, ‖w' t‖ := by rw [intervalIntegral.integral_mul_const, mul_comm]
  calc
    ‖w T₂ * G T₂ - w T₁ * G T₁ - ∫ t in T₁..T₂, w' t * G t‖
      ≤ (‖w T₂ * G T₂‖ + ‖w T₁ * G T₁‖) + ‖∫ t in T₁..T₂, w' t * G t‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (‖w T₂‖ * (C * M) + ‖w T₁‖ * (C * M)) + C * M * ∫ t in T₁..T₂, ‖w' t‖ := by
          gcongr
          · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbil N a b T₂) (norm_nonneg _)
          · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbil N a b T₁) (norm_nonneg _)
    _ = C * (‖w T₁‖ + ‖w T₂‖ + ∫ t in T₁..T₂, ‖w' t‖) * M := by ring

/-- Real-weight specialization of `exists_weighted_dirichlet_poly_mean_value_sub_le`. -/
theorem exists_real_weighted_dirichlet_poly_mean_value_sub_le :
    ∃ C > 0, ∀ (w w' : ℝ → ℝ) {T₁ T₂ : ℝ}, 0 < T₁ → T₁ ≤ T₂ →
      (∀ t ∈ Set.Icc T₁ T₂, HasDerivAt w (w' t) t) →
      IntervalIntegrable w' volume T₁ T₂ →
      ∀ (N : ℕ) (a b : ℕ → ℂ),
        ‖(∫ t in T₁..T₂, ((w t : ℝ) : ℂ) *
            (∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)) *
              star (∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I))) -
          ((∫ t in T₁..T₂, w t : ℝ) : ℂ) * ∑ n ∈ Finset.Icc 1 N, a n * star (b n)‖ ≤
          C * (|w T₁| + |w T₂| + ∫ t in T₁..T₂, |w' t|) *
            Real.sqrt ((∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖a n‖ ^ 2) *
              (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * ‖b n‖ ^ 2)) := by
  obtain ⟨C, hC, hmain⟩ := exists_weighted_dirichlet_poly_mean_value_sub_le
  refine ⟨C, hC, fun w w' {T₁ T₂} hT₁ hT hw hw' N a b ↦ ?_⟩
  have hw'C : IntervalIntegrable (fun t : ℝ ↦ (w' t : ℂ)) volume T₁ T₂ :=
    ⟨Complex.ofRealCLM.integrable_comp hw'.1, Complex.ofRealCLM.integrable_comp hw'.2⟩
  have hbd := hmain (fun t ↦ (w t : ℂ)) (fun t ↦ (w' t : ℂ)) hT₁ hT
    (fun t ht ↦ (hw t ht).ofReal_comp) hw'C N a b
  simpa only [intervalIntegral.integral_ofReal, Complex.norm_real, Real.norm_eq_abs] using hbd

end RiemannZeta.DerivativeMoments
