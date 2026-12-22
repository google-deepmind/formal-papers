module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumberTheory.Diophantine.QuarticPadePolynomials
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Binomial

/-!
# Diagonal Padé Approximants to $(1 - z)^{1/4}$

This module bridges the explicit diagonal Padé approximants `(quarticPadeP r, quarticPadeQ r)`
for $(1 - z)^{1/4}$ onto the canonical carriers
`NumberTheory.QuarticPade.padeDenQ` and `NumberTheory.QuarticPade.padeNumQ` in
`PaperLib.NumberTheory.Diophantine.QuarticPadePolynomials`, establishes the exact integral
representation of the Padé remainder via iterated integration by parts, derives sharp analytic
upper bounds on the remainder and on the scaled numerator polynomials, deduces non-vanishing of
the consecutive Padé determinant away from zero from `NumberTheory.QuarticPade.pade_wronskian`,
and proves the $8^r$ denominator-clearing divisibility property for $\binom{r + 1/4}{m}$ from
`NumberTheory.QuarticPade.eight_pow_mul_ringChoose_shift_mem_int`.

All results are proved unconditionally using only standard Lean axioms.

## References

* Refik Keskin, Zafer Şiar, *A Note on Terai's Conjecture Concerning the Exponential Diophantine
  Equation x^{2}+b^{y}=c^{z}*, arXiv:2105.14814 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open scoped BigOperators

/-- The `r`-th diagonal Padé denominator-side polynomial for $(1 - z)^{1/4}$. -/
noncomputable def quarticPadeP (r : ℕ) : Polynomial ℚ :=
  (-1 : ℚ) ^ r • NumberTheory.QuarticPade.padeDenQ r

/-- The `r`-th diagonal Padé numerator-side polynomial for $(1 - z)^{1/4}$. -/
noncomputable def quarticPadeQ (r : ℕ) : Polynomial ℚ :=
  (-1 : ℚ) ^ r • NumberTheory.QuarticPade.padeNumQ r

private lemma choose_mul_choose_eq_choose_mul_choose {r n k : ℕ} (hk : k ≤ n) (hn : n ≤ r) :
    (2 * r - k).choose r * (r - k).choose (n - k) =
      (2 * r - n).choose r * (2 * r - k).choose (n - k) := by
  have h1 : (2 * r - k).choose r * r.factorial * (r - k).factorial = (2 * r - k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r - k by omega)
    rwa [show 2 * r - k - r = r - k by omega] at h
  have h2 : (r - k).choose (n - k) * (n - k).factorial * (r - n).factorial =
      (r - k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ r - k by omega)
    rwa [show r - k - (n - k) = r - n by omega] at h
  have h3 : (2 * r - n).choose r * r.factorial * (r - n).factorial = (2 * r - n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r - n by omega)
    rwa [show 2 * r - n - r = r - n by omega] at h
  have h4 : (2 * r - k).choose (n - k) * (n - k).factorial * (2 * r - n).factorial =
      (2 * r - k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ 2 * r - k by omega)
    rwa [show 2 * r - k - (n - k) = 2 * r - n by omega] at h
  have hfac_pos : 0 < r.factorial * (r - n).factorial * (n - k).factorial := by positivity
  refine Nat.mul_right_cancel hfac_pos ?_
  calc ((2 * r - k).choose r * (r - k).choose (n - k)) *
        (r.factorial * (r - n).factorial * (n - k).factorial)
      = ((2 * r - k).choose r * r.factorial) *
          ((r - k).choose (n - k) * (n - k).factorial * (r - n).factorial) := by ring
    _ = (2 * r - k).choose r * r.factorial * (r - k).factorial := by rw [h2]
    _ = (2 * r - k).factorial := h1
    _ = (2 * r - k).choose (n - k) * (n - k).factorial * (2 * r - n).factorial := h4.symm
    _ = (2 * r - k).choose (n - k) * (n - k).factorial *
          ((2 * r - n).choose r * r.factorial * (r - n).factorial) := by rw [h3]
    _ = ((2 * r - n).choose r * (2 * r - k).choose (n - k)) *
          (r.factorial * (r - n).factorial * (n - k).factorial) := by ring

private lemma ringChoose_sub_quarter_eq_sum (r n : ℕ) (hn : n ≤ r) :
    ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * ((2 * r - k).choose (n - k) : ℚ) * Ring.choose ((r : ℚ) + 1 / 4) k =
      Ring.choose ((r : ℚ) - 1 / 4) n := by
  have hanti :
      ∑ k ∈ Finset.range (n + 1),
          Ring.choose ((r : ℚ) + 1 / 4) k *
            Ring.choose (-((2 * r - n : ℕ) : ℚ) - 1) (n - k) =
        Ring.choose (((r : ℚ) + 1 / 4) + (-((2 * r - n : ℕ) : ℚ) - 1)) n := by
    have h := congrArg (PowerSeries.coeff n)
      (PowerSeries.binomialSeries_add (A := ℚ) (R := ℚ)
        ((r : ℚ) + 1 / 4) (-((2 * r - n : ℕ) : ℚ) - 1))
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.binomialSeries_coeff] at h
    simp only [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one] at h
    exact h.symm
  have hneg :
      Ring.choose ((r : ℚ) - 1 / 4) n =
        (-1 : ℚ) ^ n * Ring.choose (((r : ℚ) + 1 / 4) + (-((2 * r - n : ℕ) : ℚ) - 1)) n := by
    have h := Ring.choose_neg (-((r : ℚ) - 1 / 4)) n
    rw [neg_neg, Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul] at h
    have hexp : -((r : ℚ) - 1 / 4) + (n : ℚ) - 1 =
        ((r : ℚ) + 1 / 4) + (-((2 * r - n : ℕ) : ℚ) - 1) := by
      rw [Nat.cast_sub (by omega : n ≤ 2 * r), Nat.cast_mul, Nat.cast_ofNat]
      ring
    rwa [hexp, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  rw [hneg, ← hanti, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [TauCeti.Ring.choose_neg_natCast_sub_one (2 * r - n) (n - k),
    show 2 * r - n + (n - k) = 2 * r - k by omega]
  have hpow : (-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - k) = (-1 : ℚ) ^ k := by
    rw [← pow_add, show n + (n - k) = 2 * n - k by omega]
    have h2n : (-1 : ℚ) ^ (2 * n - k) * (-1 : ℚ) ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : k ≤ 2 * n), pow_mul]
      norm_num
    have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    linear_combination (-1 : ℚ) ^ k * h2n - (-1 : ℚ) ^ (2 * n - k) * hsq
  calc (-1 : ℚ) ^ k * ((2 * r - k).choose (n - k) : ℚ) * Ring.choose ((r : ℚ) + 1 / 4) k
      = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ (n - k)) * ((2 * r - k).choose (n - k) : ℚ) *
          Ring.choose ((r : ℚ) + 1 / 4) k := by rw [hpow]
    _ = (-1 : ℚ) ^ n * (Ring.choose ((r : ℚ) + 1 / 4) k *
          ((-1 : ℚ) ^ (n - k) * ((2 * r - k).choose (n - k) : ℚ))) := by ring

private lemma one_sub_X_pow_coeff_rat (m k : ℕ) :
    ((1 - Polynomial.X : Polynomial ℚ) ^ m).coeff k =
      if k ≤ m then (-1 : ℚ) ^ k * (m.choose k : ℚ) else 0 := by
  have h1 : (1 - Polynomial.X : Polynomial ℚ) ^ m =
      ∑ i ∈ Finset.range (m + 1),
        Polynomial.C ((-1 : ℚ) ^ i * (m.choose i : ℚ)) * Polynomial.X ^ i := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, Polynomial.C_mul,
      Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1, Polynomial.C_eq_natCast]
    ring
  rw [h1, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [Finset.sum_eq_single k (fun _ _ hki ↦ by simp [hki.symm])
      (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim)]
    simp
  · exact Finset.sum_eq_zero fun i hi ↦ by
      have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      simp [show k ≠ i by omega]

/-- Explicit binomial expansion of `quarticPadeP`. -/
theorem quarticPadeP_def (r : ℕ) :
    quarticPadeP r =
      (-1 : ℚ) ^ r • ∑ j ∈ Finset.range (r + 1),
        Polynomial.C (((r + j).choose r : ℚ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
          (Nat.factorial (r - j) : ℚ)) *
        Polynomial.X ^ (r - j) * (1 - Polynomial.X) ^ j := by
  rw [quarticPadeP]
  congr 1
  rw [← Finset.sum_range_reflect]
  ext n
  rw [NumberTheory.QuarticPade.coeff_padeDenQ, Polynomial.finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (r + 1),
      (Polynomial.C (((r + (r + 1 - 1 - k)).choose r : ℚ) *
        (∏ s ∈ Finset.range (r - (r + 1 - 1 - k)), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
        ((r - (r + 1 - 1 - k)).factorial : ℚ)) *
        Polynomial.X ^ (r - (r + 1 - 1 - k)) *
        (1 - Polynomial.X) ^ (r + 1 - 1 - k)).coeff n =
      if k ≤ n then
        ((2 * r - k).choose r : ℚ) * Ring.choose ((r : ℚ) + 1 / 4) k *
          ((1 - Polynomial.X : Polynomial ℚ) ^ (r - k)).coeff (n - k)
      else 0 := by
    intro k hk
    have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have h1 : r + 1 - 1 - k = r - k := by omega
    have h2 : r - (r - k) = k := by omega
    have h3 : r + (r - k) = 2 * r - k := by omega
    rw [h1, h2, h3, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with hkn
    · rw [NumberTheory.QuarticPade.ringChoose_eq_prod]
      ring
    · simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hn : n ≤ r
  · simp only [hn, ↓reduceIte]
    have hsub_sum :
        (∑ k ∈ Finset.range (r + 1),
          if k ≤ n then
            ((2 * r - k).choose r : ℚ) * Ring.choose ((r : ℚ) + 1 / 4) k *
              ((1 - Polynomial.X : Polynomial ℚ) ^ (r - k)).coeff (n - k)
          else 0) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ n * ((2 * r - n).choose r : ℚ) *
            ((-1 : ℚ) ^ k * ((2 * r - k).choose (n - k) : ℚ) *
              Ring.choose ((r : ℚ) + 1 / 4) k) := by
      rw [← Finset.sum_filter]
      have hfil : (Finset.range (r + 1)).filter (· ≤ n) = Finset.range (n + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfil]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hkr : k ≤ r := hkn.trans hn
      simp only [one_sub_X_pow_coeff_rat, show n - k ≤ r - k by omega, ↓reduceIte]
      have hcomb : ((2 * r - k).choose r : ℚ) * ((r - k).choose (n - k) : ℚ) =
          ((2 * r - n).choose r : ℚ) * ((2 * r - k).choose (n - k) : ℚ) := by
        exact_mod_cast choose_mul_choose_eq_choose_mul_choose hkn hn
      have hpow : (-1 : ℚ) ^ (n - k) = (-1 : ℚ) ^ n * (-1 : ℚ) ^ k := by
        have h : (-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ k = (-1 : ℚ) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hkn]
        have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        linear_combination (-1 : ℚ) ^ k * h - (-1 : ℚ) ^ (n - k) * hsq
      calc ((2 * r - k).choose r : ℚ) * Ring.choose ((r : ℚ) + 1 / 4) k *
            ((-1 : ℚ) ^ (n - k) * ((r - k).choose (n - k) : ℚ))
          = (-1 : ℚ) ^ (n - k) *
              (((2 * r - k).choose r : ℚ) * ((r - k).choose (n - k) : ℚ)) *
              Ring.choose ((r : ℚ) + 1 / 4) k := by ring
        _ = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ k) *
              (((2 * r - n).choose r : ℚ) * ((2 * r - k).choose (n - k) : ℚ)) *
              Ring.choose ((r : ℚ) + 1 / 4) k := by rw [hpow, hcomb]
        _ = (-1 : ℚ) ^ n * ((2 * r - n).choose r : ℚ) *
              ((-1 : ℚ) ^ k * ((2 * r - k).choose (n - k) : ℚ) *
                Ring.choose ((r : ℚ) + 1 / 4) k) := by ring
    rw [hsub_sum, ← Finset.mul_sum, ringChoose_sub_quarter_eq_sum r n hn]
  · simp only [hn, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    split_ifs with hkn
    · simp only [one_sub_X_pow_coeff_rat, show ¬ n - k ≤ r - k by omega, ↓reduceIte, mul_zero]
    · rfl

/-- Explicit binomial expansion of `quarticPadeQ`. -/
theorem quarticPadeQ_def (r : ℕ) :
    quarticPadeQ r =
      ∑ j ∈ Finset.range (r + 1),
        Polynomial.C ((-1 : ℚ) ^ j * ((r + j).choose r : ℚ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
          (Nat.factorial (r - j) : ℚ)) *
        Polynomial.X ^ (r - j) := by
  rw [quarticPadeQ, NumberTheory.QuarticPade.padeNumQ_def, Finset.smul_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsub : r + 1 - 1 - j = r - j := by omega
  have h2r : 2 * r - (r - j) = r + j := by omega
  rw [hsub, h2r, NumberTheory.QuarticPade.ringChoose_eq_prod, ← smul_mul_assoc]
  have hpow : (-1 : ℚ) ^ r * (-1 : ℚ) ^ (r - j) = (-1 : ℚ) ^ j := by
    rw [← pow_add, show r + (r - j) = 2 * r - j by omega]
    have heq : (-1 : ℚ) ^ (2 * r - j) * (-1 : ℚ) ^ j = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : j ≤ 2 * r), pow_mul]
      norm_num
    have hsq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    linear_combination (-1 : ℚ) ^ j * heq - (-1 : ℚ) ^ (2 * r - j) * hsq
  congr 1
  rw [Polynomial.smul_C, Polynomial.C_inj, smul_eq_mul]
  calc (-1 : ℚ) ^ r * ((-1 : ℚ) ^ (r - j) * ((r + j).choose r : ℚ) *
        (((r - j).factorial : ℚ)⁻¹ *
          ∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))))
      = ((-1 : ℚ) ^ r * (-1 : ℚ) ^ (r - j)) * ((r + j).choose r : ℚ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
          ((r - j).factorial : ℚ) := by ring
    _ = (-1 : ℚ) ^ j * ((r + j).choose r : ℚ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
          ((r - j).factorial : ℚ) := by rw [hpow]

private noncomputable def padeKernel (r : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ r * (1 - Polynomial.X) ^ r

private lemma padeKernel_natDegree_le (r : ℕ) : (padeKernel r).natDegree ≤ 2 * r := by
  unfold padeKernel
  calc ((Polynomial.X : Polynomial ℂ) ^ r * (1 - Polynomial.X) ^ r).natDegree
      ≤ (Polynomial.X ^ r : Polynomial ℂ).natDegree +
          ((1 - Polynomial.X : Polynomial ℂ) ^ r).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ r + r * (1 - Polynomial.X : Polynomial ℂ).natDegree := by
        gcongr
        · exact Polynomial.natDegree_X_pow_le r
        · exact Polynomial.natDegree_pow_le
    _ ≤ r + r * 1 := by
        gcongr
        exact Polynomial.natDegree_sub_le 1 Polynomial.X |>.trans (by simp)
    _ = 2 * r := by omega

private lemma padeKernel_comp_one_sub (r : ℕ) :
    (padeKernel r).comp (1 - Polynomial.X) = padeKernel r := by
  simp [padeKernel, Polynomial.mul_comp, Polynomial.pow_comp, mul_comm]

private lemma iterate_derivative_comp_one_sub (k : ℕ) (p : Polynomial ℂ) :
    Polynomial.derivative^[k] (p.comp (1 - Polynomial.X)) =
      (-1 : ℂ) ^ k • (Polynomial.derivative^[k] p).comp (1 - Polynomial.X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_smul,
      Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub, neg_one_mul, smul_neg, ← neg_smul,
      ← neg_one_mul ((-1 : ℂ) ^ k), ← pow_succ', Function.iterate_succ_apply']

private lemma padeKernel_iterate_derivative_eval_one (r k : ℕ) :
    (Polynomial.derivative^[k] (padeKernel r)).eval 1 =
      (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval 0 := by
  have h := congrArg (fun p : Polynomial ℂ ↦ p.eval 0)
    (iterate_derivative_comp_one_sub k (padeKernel r))
  rw [padeKernel_comp_one_sub] at h
  simp only [Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, sub_zero, smul_eq_mul] at h
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  calc (Polynomial.derivative^[k] (padeKernel r)).eval 1
      = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k *
          (Polynomial.derivative^[k] (padeKernel r)).eval 1) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval 0 := by
        rw [← h]

private lemma one_sub_X_pow_coeff (r j : ℕ) :
    ((1 - Polynomial.X : Polynomial ℂ) ^ r).coeff j =
      if j ≤ r then (-1 : ℂ) ^ j * (r.choose j : ℂ) else 0 := by
  have h1 : (1 - Polynomial.X : Polynomial ℂ) ^ r =
      ∑ i ∈ Finset.range (r + 1),
        Polynomial.C ((-1 : ℂ) ^ i * (r.choose i : ℂ)) * Polynomial.X ^ i := by
    rw [sub_eq_neg_add, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, Polynomial.C_mul,
      Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1, Polynomial.C_eq_natCast]
    ring
  rw [h1, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  split_ifs with hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro hj'
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hj'
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hne : j ≠ i := fun h ↦ hj (h ▸ hi')
    simp [hne]

private lemma padeKernel_iterate_derivative_eval_zero (r k : ℕ) :
    (Polynomial.derivative^[k] (padeKernel r)).eval 0 =
      if r ≤ k ∧ k ≤ 2 * r then
        (-1 : ℂ) ^ (k - r) * (r.choose (k - r) : ℂ) * (k.factorial : ℂ)
      else 0 := by
  have heval : (Polynomial.derivative^[k] (padeKernel r)).eval 0 =
      (k.factorial : ℂ) * (padeKernel r).coeff k := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add]
    simp [Nat.descFactorial_self]
  rw [heval]
  unfold padeKernel
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · rw [one_sub_X_pow_coeff]
    have hle : k - r ≤ r := by omega
    simp [hle]
    ring
  · rw [one_sub_X_pow_coeff]
    have hgt : ¬ k - r ≤ r := by omega
    simp [hgt]
  · exact absurd h2.1 h1
  · simp

private lemma one_sub_mul_re_pos {z : ℂ} (hz : ‖z‖ < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (1 - (t : ℂ) * z).re := by
  have h1 : t * z.re ≤ t * ‖z‖ :=
    mul_le_mul_of_nonneg_left (Complex.re_le_norm z) ht0
  have h2 : t * ‖z‖ ≤ 1 * ‖z‖ :=
    mul_le_mul_of_nonneg_right ht1 (norm_nonneg z)
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  linarith

private lemma one_sub_mul_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - (t : ℂ) * z) ∈ Complex.slitPlane :=
  Or.inl (one_sub_mul_re_pos hz ht0 ht1)

private noncomputable def padeH (r : ℕ) (z : ℂ) (m : ℕ) (t : ℝ) : ℂ :=
  (-z) ^ m * (∏ s ∈ Finset.range m, ((r : ℂ) + 1 / 4 - (s : ℂ))) *
    (1 - (t : ℂ) * z) ^ ((r : ℂ) + 1 / 4 - (m : ℂ))

private lemma hasDerivAt_padeH (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (padeH r z m) (padeH r z (m + 1) t) t := by
  unfold padeH
  have hlin : HasDerivAt (fun x : ℝ ↦ (1 : ℂ) - (x : ℂ) * z) (-z) t := by
    have h0 := ((hasDerivAt_id t).ofReal_comp.mul_const z).const_sub (1 : ℂ)
    simpa using h0
  have hcpow := (hasDerivAt_id (1 - (t : ℂ) * z)).cpow_const
    (c := (r : ℂ) + 1 / 4 - (m : ℂ)) (one_sub_mul_mem_slitPlane hz ht0 ht1)
  have hpow := hcpow.scomp t hlin
  have hmul := hpow.const_mul
    ((-z) ^ m * ∏ s ∈ Finset.range m, ((r : ℂ) + 1 / 4 - (s : ℂ)))
  refine hmul.congr_deriv ?_
  rw [Finset.prod_range_succ, pow_succ, Nat.cast_add, Nat.cast_one]
  have hexp : (r : ℂ) + 1 / 4 - ((m : ℂ) + 1) = (r : ℂ) + 1 / 4 - (m : ℂ) - 1 := by ring
  rw [hexp]
  simp only [id_eq, smul_eq_mul, mul_one]
  ring

private lemma hasDerivAt_padeF (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt
      (fun x : ℝ ↦ ∑ k ∈ Finset.range (2 * r + 1),
        (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval (x : ℂ) *
          padeH r z (2 * r - k) x)
      ((padeKernel r).eval (t : ℂ) * padeH r z (2 * r + 1) t) t := by
  have hterm : ∀ k ∈ Finset.range (2 * r + 1),
      HasDerivAt
        (fun x : ℝ ↦ (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval (x : ℂ) *
          padeH r z (2 * r - k) x)
        ((-1 : ℂ) ^ k * (Polynomial.derivative^[k + 1] (padeKernel r)).eval (t : ℂ) *
            padeH r z (2 * r - k) t +
          (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval (t : ℂ) *
            padeH r z (2 * r - k + 1) t) t := by
    intro k _
    have hp : HasDerivAt
        (fun x : ℝ ↦ (Polynomial.derivative^[k] (padeKernel r)).eval (x : ℂ))
        ((Polynomial.derivative^[k + 1] (padeKernel r)).eval (t : ℂ)) t := by
      rw [Function.iterate_succ_apply']
      exact ((Polynomial.derivative^[k] (padeKernel r)).hasDerivAt (t : ℂ)).comp_ofReal
    have hh := hasDerivAt_padeH r hz (2 * r - k) ht0 ht1
    have hprod := (hp.const_mul ((-1 : ℂ) ^ k)).mul hh
    convert hprod using 1
  have hsum := HasDerivAt.fun_sum hterm
  convert hsum using 1
  rw [Finset.sum_add_distrib]
  have hkill : (Polynomial.derivative^[2 * r + 1] (padeKernel r)).eval (t : ℂ) = 0 := by
    rw [Polynomial.iterate_derivative_eq_zero (lt_of_le_of_lt (padeKernel_natDegree_le r)
      (Nat.lt_succ_self (2 * r)))]
    simp
  rw [Finset.sum_range_succ, hkill, mul_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Function.iterate_zero_apply, Nat.sub_zero]
  have hcancel :
      (∑ k ∈ Finset.range (2 * r),
          (-1 : ℂ) ^ k * (Polynomial.derivative^[k + 1] (padeKernel r)).eval (t : ℂ) *
            padeH r z (2 * r - k) t) +
        ∑ k ∈ Finset.range (2 * r),
          (-1 : ℂ) ^ (k + 1) * (Polynomial.derivative^[k + 1] (padeKernel r)).eval (t : ℂ) *
            padeH r z (2 * r - (k + 1) + 1) t = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk' : k < 2 * r := Finset.mem_range.mp hk
    have hsub : 2 * r - (k + 1) + 1 = 2 * r - k := by omega
    rw [hsub, pow_succ]
    ring
  linear_combination -hcancel

private lemma choose_factorial_identity (r j : ℕ) (hj : j ≤ r) :
    ((r.choose j : ℂ) * ((r + j).factorial : ℂ)) / ((r.factorial : ℂ) ^ 2) =
      (((r + j).choose r : ℂ)) / (((r - j).factorial : ℂ)) := by
  have h1 : (r.choose j : ℂ) * (j.factorial : ℂ) * ((r - j).factorial : ℂ) =
      (r.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have h2 : ((r + j).choose r : ℂ) * (r.factorial : ℂ) * (j.factorial : ℂ) =
      ((r + j).factorial : ℂ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right r j)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have hr : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hjf : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hrmj : ((r - j).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - j))
  field_simp [hr, hrmj]
  have hkey : (r.choose j : ℂ) * ((r + j).factorial : ℂ) * ((r - j).factorial : ℂ) *
      (j.factorial : ℂ) =
      (r.factorial : ℂ) ^ 2 * ((r + j).choose r : ℂ) * (j.factorial : ℂ) := by
    calc (r.choose j : ℂ) * ((r + j).factorial : ℂ) * ((r - j).factorial : ℂ) *
          (j.factorial : ℂ)
        = ((r.choose j : ℂ) * (j.factorial : ℂ) * ((r - j).factorial : ℂ)) *
            ((r + j).factorial : ℂ) := by ring
      _ = (r.factorial : ℂ) * ((r + j).factorial : ℂ) := by rw [h1]
      _ = (r.factorial : ℂ) * (((r + j).choose r : ℂ) * (r.factorial : ℂ) *
            (j.factorial : ℂ)) := by rw [← h2]
      _ = (r.factorial : ℂ) ^ 2 * ((r + j).choose r : ℂ) * (j.factorial : ℂ) := by ring
  exact mul_right_cancel₀ hjf hkey

private lemma padeF_zero_div (r : ℕ) (z : ℂ) :
    (∑ k ∈ Finset.range (2 * r + 1),
      (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval 0 *
        padeH r z (2 * r - k) 0) / ((r.factorial : ℂ) ^ 2) =
      Polynomial.aeval z (quarticPadeQ r) := by
  have hsum_split :
      (∑ k ∈ Finset.range (2 * r + 1),
        (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval 0 *
          padeH r z (2 * r - k) 0) =
      ∑ j ∈ Finset.range (r + 1),
        (-1 : ℂ) ^ (r + j) *
          ((-1 : ℂ) ^ j * (r.choose j : ℂ) * ((r + j).factorial : ℂ)) *
          padeH r z (r - j) 0 := by
    rw [show 2 * r + 1 = r + (r + 1) by omega, Finset.sum_range_add]
    have hfirst : ∑ k ∈ Finset.range r,
        (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval 0 *
          padeH r z (2 * r - k) 0 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk' : k < r := Finset.mem_range.mp hk
      rw [padeKernel_iterate_derivative_eval_zero]
      have hnot : ¬ (r ≤ k ∧ k ≤ 2 * r) := by omega
      simp [hnot]
    rw [hfirst, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [padeKernel_iterate_derivative_eval_zero]
    have hcond : r ≤ r + j ∧ r + j ≤ 2 * r := by omega
    simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    have hsub : 2 * r - (r + j) = r - j := by omega
    rw [hsub]
  rw [hsum_split, Finset.sum_div, quarticPadeQ_def, map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  unfold padeH
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, Complex.one_cpow, mul_one,
    map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast, Rat.cast_div,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Rat.cast_prod,
    Rat.cast_sub, Rat.cast_add, Rat.cast_ofNat]
  have hcf := choose_factorial_identity r j hj'
  have hneg : (-1 : ℂ) ^ (r + j) * (-1 : ℂ) ^ j * (-z) ^ (r - j) =
      (-1 : ℂ) ^ j * z ^ (r - j) := by
    rw [neg_eq_neg_one_mul z, mul_pow]
    have hpow : (-1 : ℂ) ^ (r + j) * (-1 : ℂ) ^ j * (-1 : ℂ) ^ (r - j) = (-1 : ℂ) ^ j := by
      rw [← pow_add, ← pow_add]
      have heq : r + j + j + (r - j) = 2 * r + j := by omega
      rw [heq, pow_add, pow_mul]
      norm_num
    linear_combination z ^ (r - j) * hpow
  calc (-1 : ℂ) ^ (r + j) * ((-1 : ℂ) ^ j * (r.choose j : ℂ) * ((r + j).factorial : ℂ)) *
        ((-z) ^ (r - j) * ∏ s ∈ Finset.range (r - j), ((r : ℂ) + 1 / 4 - (s : ℂ))) /
        (r.factorial : ℂ) ^ 2
      = ((-1 : ℂ) ^ (r + j) * (-1 : ℂ) ^ j * (-z) ^ (r - j)) *
          ((r.choose j : ℂ) * ((r + j).factorial : ℂ) / (r.factorial : ℂ) ^ 2) *
          ∏ s ∈ Finset.range (r - j), ((r : ℂ) + 1 / 4 - (s : ℂ)) := by ring
    _ = ((-1 : ℂ) ^ j * z ^ (r - j)) *
          (((r + j).choose r : ℂ) / ((r - j).factorial : ℂ)) *
          ∏ s ∈ Finset.range (r - j), ((r : ℂ) + 1 / 4 - (s : ℂ)) := by
        rw [hneg, hcf]
    _ = (-1 : ℂ) ^ j * ((r + j).choose r : ℂ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℂ) + 1 / 4 - (s : ℂ))) /
          ((r - j).factorial : ℂ) * z ^ (r - j) := by ring

private lemma padeF_one_div (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑ k ∈ Finset.range (2 * r + 1),
      (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval 1 *
        padeH r z (2 * r - k) 1) / ((r.factorial : ℂ) ^ 2) =
      (Polynomial.aeval z (quarticPadeP r) : ℂ) * (1 - z) ^ (1 / 4 : ℂ) := by
  have h1z : (1 - z) ≠ 0 := by
    intro h
    have hre := one_sub_mul_re_pos hz (t := 1) zero_le_one le_rfl
    simp [h] at hre
  have hsum_split :
      (∑ k ∈ Finset.range (2 * r + 1),
        (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval 1 *
          padeH r z (2 * r - k) 1) =
      ∑ j ∈ Finset.range (r + 1),
        ((-1 : ℂ) ^ j * (r.choose j : ℂ) * ((r + j).factorial : ℂ)) *
          padeH r z (r - j) 1 := by
    have hsimp : ∀ k ∈ Finset.range (2 * r + 1),
        (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval 1 *
          padeH r z (2 * r - k) 1 =
        (Polynomial.derivative^[k] (padeKernel r)).eval 0 * padeH r z (2 * r - k) 1 := by
      intro k _
      rw [padeKernel_iterate_derivative_eval_one]
      have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
        rw [← mul_pow]
        norm_num
      linear_combination
        (Polynomial.derivative^[k] (padeKernel r)).eval 0 * padeH r z (2 * r - k) 1 * hsq
    rw [Finset.sum_congr rfl hsimp]
    rw [show 2 * r + 1 = r + (r + 1) by omega, Finset.sum_range_add]
    have hfirst : ∑ k ∈ Finset.range r,
        (Polynomial.derivative^[k] (padeKernel r)).eval 0 * padeH r z (2 * r - k) 1 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk' : k < r := Finset.mem_range.mp hk
      rw [padeKernel_iterate_derivative_eval_zero]
      have hnot : ¬ (r ≤ k ∧ k ≤ 2 * r) := by omega
      simp [hnot]
    rw [hfirst, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [padeKernel_iterate_derivative_eval_zero]
    have hcond : r ≤ r + j ∧ r + j ≤ 2 * r := by omega
    simp only [hcond, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    have hsub : 2 * r - (r + j) = r - j := by omega
    rw [hsub]
  rw [hsum_split, Finset.sum_div, quarticPadeP_def, map_smul, map_sum,
    Algebra.smul_def, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  unfold padeH
  simp only [Complex.ofReal_one, one_mul, map_mul, map_pow, map_sub, map_one,
    Polynomial.aeval_C, Polynomial.aeval_X, eq_ratCast, Rat.cast_div, Rat.cast_mul,
    Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Rat.cast_prod,
    Rat.cast_sub, Rat.cast_add, Rat.cast_ofNat]
  have hcf := choose_factorial_identity r j hj'
  have hpow_exp : (1 - z) ^ ((r : ℂ) + 1 / 4 - ((r - j : ℕ) : ℂ)) =
      (1 - z) ^ j * (1 - z) ^ (1 / 4 : ℂ) := by
    have hexp : (r : ℂ) + 1 / 4 - ((r - j : ℕ) : ℂ) = (j : ℂ) + (1 / 4 : ℂ) := by
      rw [Nat.cast_sub hj']
      ring
    rw [hexp, Complex.cpow_add _ _ h1z, Complex.cpow_natCast]
  have hneg : (-1 : ℂ) ^ j * (-z) ^ (r - j) = (-1 : ℂ) ^ r * z ^ (r - j) := by
    rw [neg_eq_neg_one_mul z, mul_pow]
    have hpow : (-1 : ℂ) ^ j * (-1 : ℂ) ^ (r - j) = (-1 : ℂ) ^ r := by
      rw [← pow_add, Nat.add_sub_of_le hj']
    linear_combination z ^ (r - j) * hpow
  rw [hpow_exp]
  calc ((-1 : ℂ) ^ j * (r.choose j : ℂ) * ((r + j).factorial : ℂ)) *
        ((-z) ^ (r - j) * (∏ s ∈ Finset.range (r - j), ((r : ℂ) + 1 / 4 - (s : ℂ))) *
          ((1 - z) ^ j * (1 - z) ^ (1 / 4 : ℂ))) / (r.factorial : ℂ) ^ 2
      = ((-1 : ℂ) ^ j * (-z) ^ (r - j)) *
          ((r.choose j : ℂ) * ((r + j).factorial : ℂ) / (r.factorial : ℂ) ^ 2) *
          (∏ s ∈ Finset.range (r - j), ((r : ℂ) + 1 / 4 - (s : ℂ))) *
          (1 - z) ^ j * (1 - z) ^ (1 / 4 : ℂ) := by ring
    _ = ((-1 : ℂ) ^ r * z ^ (r - j)) *
          (((r + j).choose r : ℂ) / ((r - j).factorial : ℂ)) *
          (∏ s ∈ Finset.range (r - j), ((r : ℂ) + 1 / 4 - (s : ℂ))) *
          (1 - z) ^ j * (1 - z) ^ (1 / 4 : ℂ) := by
        rw [hneg, hcf]
    _ = (-1 : ℂ) ^ r *
          (((r + j).choose r : ℂ) *
            (∏ s ∈ Finset.range (r - j), ((r : ℂ) + 1 / 4 - (s : ℂ))) /
            ((r - j).factorial : ℂ) * z ^ (r - j) * (1 - z) ^ j) *
          (1 - z) ^ (1 / 4 : ℂ) := by ring

private lemma continuousOn_padeIntegrand (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ContinuousOn
      (fun t : ℝ ↦ (t : ℂ) ^ r * (1 - (t : ℂ)) ^ r *
        (1 - (t : ℂ) * z) ^ (-(r : ℂ) - 3 / 4))
      (Set.uIcc 0 1) := by
  have h1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ r * (1 - (t : ℂ)) ^ r) (Set.uIcc 0 1) := by
    fun_prop
  have h2 : ContinuousOn
      (fun t : ℝ ↦ (1 - (t : ℂ) * z) ^ (-(r : ℂ) - 3 / 4)) (Set.uIcc 0 1) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hslit := one_sub_mul_mem_slitPlane hz ht.1 ht.2
    have hcont : ContinuousAt (fun x : ℝ ↦ (1 : ℂ) - (x : ℂ) * z) t := by fun_prop
    exact (hcont.cpow continuousAt_const hslit).continuousWithinAt
  exact h1.mul h2

/-- Exact integral representation of the `r`-th diagonal Padé remainder for $(1 - z)^{1/4}$
on the open unit disk `‖z‖ < 1`. -/
theorem quarticPade_eval_sub_eq_integral (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    (Polynomial.aeval z (quarticPadeP r) : ℂ) * (1 - z) ^ (1 / 4 : ℂ) -
      Polynomial.aeval z (quarticPadeQ r) =
    (-z) ^ (2 * r + 1) *
      ((∏ s ∈ Finset.range (2 * r + 1), ((r : ℂ) + 1 / 4 - (s : ℂ))) /
        ((Nat.factorial r : ℂ) ^ 2)) *
      ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ r * (1 - (t : ℂ)) ^ r * (1 - (t : ℂ) * z) ^ (-(r : ℂ) - 3 / 4) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun x : ℝ ↦ ∑ k ∈ Finset.range (2 * r + 1),
          (-1 : ℂ) ^ k * (Polynomial.derivative^[k] (padeKernel r)).eval (x : ℂ) *
            padeH r z (2 * r - k) x)
        ((padeKernel r).eval (t : ℂ) * padeH r z (2 * r + 1) t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_padeF r hz ht.1 ht.2
  have hfun_eq : (fun t : ℝ ↦ (padeKernel r).eval (t : ℂ) * padeH r z (2 * r + 1) t) =
      fun t : ℝ ↦ ((-z) ^ (2 * r + 1) *
        ∏ s ∈ Finset.range (2 * r + 1), ((r : ℂ) + 1 / 4 - (s : ℂ))) *
        ((t : ℂ) ^ r * (1 - (t : ℂ)) ^ r * (1 - (t : ℂ) * z) ^ (-(r : ℂ) - 3 / 4)) := by
    ext t
    unfold padeKernel padeH
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X]
    have hexp : (r : ℂ) + 1 / 4 - ((2 * r + 1 : ℕ) : ℂ) = -(r : ℂ) - 3 / 4 := by
      push_cast
      ring
    rw [hexp]
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (padeKernel r).eval (t : ℂ) * padeH r z (2 * r + 1) t)
      MeasureTheory.volume 0 1 := by
    rw [hfun_eq]
    exact ((continuousOn_padeIntegrand r hz).intervalIntegrable).const_mul _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hfun_eq, intervalIntegral.integral_const_mul] at hftc
  have hdiv := congrArg (fun w : ℂ ↦ w / ((r.factorial : ℂ) ^ 2)) hftc
  rw [sub_div, Complex.ofReal_one, Complex.ofReal_zero,
    padeF_one_div r hz, padeF_zero_div r z] at hdiv
  rw [← hdiv]
  ring

private lemma prod_quarter_norm_le (r : ℕ) :
    ‖∏ s ∈ Finset.range (2 * r + 1), ((r : ℂ) + 1 / 4 - (s : ℂ))‖ /
      ((r.factorial : ℝ) ^ 2) ≤ ((r : ℝ) + 1) / 4 := by
  rw [norm_prod]
  have hreal : ∀ s : ℕ,
      ‖(r : ℂ) + 1 / 4 - (s : ℂ)‖ = |(r : ℝ) + 1 / 4 - (s : ℝ)| := by
    intro s
    have : ((r : ℂ) + 1 / 4 - (s : ℂ)) = (((r : ℝ) + 1 / 4 - (s : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hreal]
  rw [show 2 * r + 1 = (r + 1) + r by omega, Finset.prod_range_add]
  have hfirst : ∏ s ∈ Finset.range (r + 1), |(r : ℝ) + 1 / 4 - (s : ℝ)| ≤
      (1 / 4 : ℝ) * ((r + 1).factorial : ℝ) := by
    have hrefl : ∏ s ∈ Finset.range (r + 1), |(r : ℝ) + 1 / 4 - (s : ℝ)| =
        ∏ k ∈ Finset.range (r + 1), ((k : ℝ) + 1 / 4) := by
      rw [← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hsub : r + 1 - 1 - k = r - k := by omega
      rw [hsub, Nat.cast_sub hk']
      have hpos : 0 ≤ (k : ℝ) + 1 / 4 := by positivity
      have heq : (r : ℝ) + 1 / 4 - ((r : ℝ) - (k : ℝ)) = (k : ℝ) + 1 / 4 := by ring
      rw [heq, abs_of_nonneg hpos]
    rw [hrefl, Finset.prod_range_succ']
    simp only [Nat.cast_zero, zero_add]
    rw [mul_comm]
    have hfac : ∀ n : ℕ, ((n + 1).factorial : ℝ) =
        ∏ k ∈ Finset.range n, ((k + 2 : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
        push_cast
        ring
    rw [hfac r]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine Finset.prod_le_prod₀ (fun k _ ↦ by positivity) fun k _ ↦ ?_
    push_cast
    linarith
  have hsecond : ∏ k ∈ Finset.range r, |(r : ℝ) + 1 / 4 - ((r + 1 + k : ℕ) : ℝ)| ≤
      (r.factorial : ℝ) := by
    have hfac : ∀ n : ℕ, (n.factorial : ℝ) =
        ∏ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
        push_cast
        ring
    rw [hfac r]
    refine Finset.prod_le_prod₀ (fun k _ ↦ abs_nonneg _) fun k _ ↦ ?_
    have heq : (r : ℝ) + 1 / 4 - ((r + 1 + k : ℕ) : ℝ) = -((k : ℝ) + 3 / 4) := by
      push_cast
      ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    push_cast
    linarith
  have hprod : (∏ s ∈ Finset.range (r + 1), |(r : ℝ) + 1 / 4 - (s : ℝ)|) *
      (∏ k ∈ Finset.range r, |(r : ℝ) + 1 / 4 - ((r + 1 + k : ℕ) : ℝ)|) ≤
      (1 / 4 : ℝ) * ((r + 1).factorial : ℝ) * (r.factorial : ℝ) :=
    mul_le_mul hfirst hsecond (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  have hpos : (0 : ℝ) < (r.factorial : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  calc (∏ s ∈ Finset.range (r + 1), |(r : ℝ) + 1 / 4 - (s : ℝ)|) *
        (∏ k ∈ Finset.range r, |(r : ℝ) + 1 / 4 - ((r + 1 + k : ℕ) : ℝ)|)
      ≤ (1 / 4 : ℝ) * ((r + 1).factorial : ℝ) * (r.factorial : ℝ) := hprod
    _ = ((r : ℝ) + 1) / 4 * (r.factorial : ℝ) ^ 2 := by
        rw [Nat.factorial_succ]
        push_cast
        ring

private lemma norm_padeIntegrand_le (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(t : ℂ) ^ r * (1 - (t : ℂ)) ^ r * (1 - (t : ℂ) * z) ^ (-(r : ℂ) - 3 / 4)‖ ≤
      (1 / 4 : ℝ) ^ r / (1 - ‖z‖) ^ (r + 1) := by
  have h1mz_pos : 0 < 1 - ‖z‖ := by linarith
  have h1mz_le : 1 - ‖z‖ ≤ 1 := by linarith [norm_nonneg z]
  have hnorm_ge : 1 - ‖z‖ ≤ ‖(1 : ℂ) - (t : ℂ) * z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0] at htri
    have htz : t * ‖z‖ ≤ ‖z‖ := by nlinarith [norm_nonneg z]
    linarith
  have hcpow_norm :
      ‖(1 - (t : ℂ) * z) ^ (-(r : ℂ) - 3 / 4)‖ =
        ‖(1 : ℂ) - (t : ℂ) * z‖ ^ (-(r : ℝ) - 3 / 4) := by
    have hexp : (-(r : ℂ) - 3 / 4) = ((-(r : ℝ) - 3 / 4 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hexp, Complex.norm_cpow_real]
  have hpow_le : ‖(1 : ℂ) - (t : ℂ) * z‖ ^ (-(r : ℝ) - 3 / 4) ≤
      ((1 - ‖z‖) ^ (r + 1))⁻¹ := by
    have hstep1 : ‖(1 : ℂ) - (t : ℂ) * z‖ ^ (-(r : ℝ) - 3 / 4) ≤
        (1 - ‖z‖) ^ (-(r : ℝ) - 3 / 4) :=
      Real.rpow_le_rpow_of_nonpos h1mz_pos hnorm_ge (by linarith)
    have hstep2 : (1 - ‖z‖) ^ (-(r : ℝ) - 3 / 4) ≤ (1 - ‖z‖) ^ (-((r + 1 : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_ge h1mz_pos h1mz_le ?_
      push_cast
      linarith
    have hstep3 : (1 - ‖z‖) ^ (-((r + 1 : ℕ) : ℝ)) = ((1 - ‖z‖) ^ (r + 1))⁻¹ := by
      rw [Real.rpow_neg h1mz_pos.le, Real.rpow_natCast]
    exact hstep1.trans (hstep2.trans_eq hstep3)
  have ht_prod : ‖(t : ℂ) ^ r * (1 - (t : ℂ)) ^ r‖ ≤ (1 / 4 : ℝ) ^ r := by
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
    have h1mt : (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) := by push_cast; ring
    rw [h1mt, Complex.norm_real, Real.norm_of_nonneg (by linarith), ← mul_pow]
    refine pow_le_pow_left₀ (by nlinarith) ?_ r
    nlinarith [sq_nonneg (t - 1 / 2)]
  rw [norm_mul, hcpow_norm, div_eq_mul_inv]
  exact mul_le_mul ht_prod hpow_le (by positivity) (by positivity)

/-- Explicit analytic upper bound on the `r`-th diagonal Padé remainder for $(1 - z)^{1/4}$
on `‖z‖ < 1`. -/
theorem norm_quarticPade_remainder_le (r : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖(Polynomial.aeval z (quarticPadeP r) : ℂ) * (1 - z) ^ (1 / 4 : ℂ) -
      Polynomial.aeval z (quarticPadeQ r)‖ ≤
    ((r : ℝ) + 1) / 4 * (1 / 4 : ℝ) ^ r * ‖z‖ ^ (2 * r + 1) / (1 - ‖z‖) ^ (r + 1) := by
  rw [quarticPade_eval_sub_eq_integral r hz, norm_mul, norm_mul, norm_pow, norm_neg,
    norm_div, norm_pow, Complex.norm_natCast]
  have hint_le :
      ‖∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ r * (1 - (t : ℂ)) ^ r * (1 - (t : ℂ) * z) ^ (-(r : ℂ) - 3 / 4)‖ ≤
        (1 / 4 : ℝ) ^ r / (1 - ‖z‖) ^ (r + 1) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (1 / 4 : ℝ) ^ r / (1 - ‖z‖) ^ (r + 1)) fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact norm_padeIntegrand_le r hz ht.1.le ht.2
    simpa using h
  have h1 := prod_quarter_norm_le r
  have h1mz_pos : 0 < 1 - ‖z‖ := by linarith
  calc ‖z‖ ^ (2 * r + 1) *
        (‖∏ s ∈ Finset.range (2 * r + 1), ((r : ℂ) + 1 / 4 - (s : ℂ))‖ /
          (r.factorial : ℝ) ^ 2) *
        ‖∫ t in (0 : ℝ)..1,
          (t : ℂ) ^ r * (1 - (t : ℂ)) ^ r * (1 - (t : ℂ) * z) ^ (-(r : ℂ) - 3 / 4)‖
      ≤ ‖z‖ ^ (2 * r + 1) * (((r : ℝ) + 1) / 4) *
          ((1 / 4 : ℝ) ^ r / (1 - ‖z‖) ^ (r + 1)) := by
        gcongr
    _ = ((r : ℝ) + 1) / 4 * (1 / 4 : ℝ) ^ r * ‖z‖ ^ (2 * r + 1) / (1 - ‖z‖) ^ (r + 1) := by
        ring

/-- Non-vanishing of the consecutive diagonal Padé determinant away from `z = 0`. -/
theorem quarticPade_det_ne_zero (r : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (Polynomial.aeval z (quarticPadeP r) : ℂ) * Polynomial.aeval z (quarticPadeQ (r + 1)) -
      Polynomial.aeval z (quarticPadeP (r + 1)) * Polynomial.aeval z (quarticPadeQ r) ≠ 0 := by
  have hdet :
      quarticPadeP r * quarticPadeQ (r + 1) - quarticPadeP (r + 1) * quarticPadeQ r =
        NumberTheory.QuarticPade.padeNumQ r * NumberTheory.QuarticPade.padeDenQ (r + 1) -
          NumberTheory.QuarticPade.padeNumQ (r + 1) * NumberTheory.QuarticPade.padeDenQ r := by
    simp only [quarticPadeP, quarticPadeQ, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hneg : (-1 : ℚ) ^ r * (-1 : ℚ) ^ (r + 1) = -1 := by
      rw [← pow_add, show r + (r + 1) = 2 * r + 1 by omega, pow_succ, pow_mul]
      norm_num
    have hneg' : (-1 : ℚ) ^ (r + 1) * (-1 : ℚ) ^ r = -1 := by rw [mul_comm, hneg]
    rw [hneg, hneg']
    simp only [neg_one_smul]
    ring
  have hev :
      (Polynomial.aeval z (quarticPadeP r) : ℂ) * Polynomial.aeval z (quarticPadeQ (r + 1)) -
        Polynomial.aeval z (quarticPadeP (r + 1)) * Polynomial.aeval z (quarticPadeQ r) =
        Polynomial.aeval z
          (quarticPadeP r * quarticPadeQ (r + 1) - quarticPadeP (r + 1) * quarticPadeQ r) := by
    simp only [map_sub, map_mul]
  rw [hev, hdet, NumberTheory.QuarticPade.pade_wronskian, map_mul, Polynomial.aeval_C,
    map_pow, Polynomial.aeval_X, eq_ratCast]
  have hc_pos : (0 : ℚ) < (1 / (2 * ((r + 1 : ℕ) : ℚ))) *
      Ring.choose ((r : ℚ) + 1 / 4) r * Ring.choose ((r : ℚ) - 1 / 4) r :=
    mul_pos (mul_pos (by positivity)
        (NumberTheory.QuarticPade.ringChoose_add_quarter_pos r r le_rfl))
      (NumberTheory.QuarticPade.ringChoose_sub_quarter_pos r r le_rfl)
  exact mul_ne_zero (Rat.cast_ne_zero.mpr hc_pos.ne') (pow_ne_zero _ hz)

private lemma abs_prod_quarter_div_factorial_le (r m : ℕ) (hm : m ≤ r) :
    |∏ s ∈ Finset.range m, ((r : ℝ) + 1 / 4 - (s : ℝ))| / (m.factorial : ℝ) ≤
      ((r + 1).choose m : ℝ) := by
  have hnonneg : ∀ s ∈ Finset.range m, 0 ≤ (r : ℝ) + 1 / 4 - (s : ℝ) := by
    intro s hs
    have hs' : s < m := Finset.mem_range.mp hs
    have : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hs'.le.trans hm)
    linarith
  rw [abs_of_nonneg (Finset.prod_nonneg hnonneg)]
  have hprod_le : ∏ s ∈ Finset.range m, ((r : ℝ) + 1 / 4 - (s : ℝ)) ≤
      ∏ s ∈ Finset.range m, (((r + 1 - s : ℕ) : ℝ)) := by
    refine Finset.prod_le_prod₀ hnonneg fun s hs ↦ ?_
    have hs' : s < m := Finset.mem_range.mp hs
    have hsle : s ≤ r + 1 := by omega
    rw [Nat.cast_sub hsle]
    push_cast
    linarith
  have hdesc : ∀ k : ℕ, ∏ s ∈ Finset.range k, (((r + 1 - s : ℕ) : ℝ)) =
      (((r + 1).descFactorial k : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      push_cast
      ring
  have hchoose : (((r + 1).descFactorial m : ℕ) : ℝ) =
      ((r + 1).choose m : ℝ) * (m.factorial : ℝ) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (r + 1) m
    exact_mod_cast h.trans (mul_comm _ _)
  rw [div_le_iff₀ (by positivity)]
  calc ∏ s ∈ Finset.range m, ((r : ℝ) + 1 / 4 - (s : ℝ))
      ≤ ∏ s ∈ Finset.range m, (((r + 1 - s : ℕ) : ℝ)) := hprod_le
    _ = ((r + 1).choose m : ℝ) * (m.factorial : ℝ) := (hdesc m).trans hchoose

/-- Upper bound on the scaled Padé polynomial `M ^ r * aeval z (quarticPadeP r)`. -/
theorem norm_mul_pow_quarticPadeP_le (r : ℕ) (M z : ℂ) :
    ‖M ^ r * Polynomial.aeval z (quarticPadeP r)‖ ≤
    (4 : ℝ) ^ r * ∑ j ∈ Finset.range (r + 1),
      ((r + 1).choose (r - j) : ℝ) * ‖M * z‖ ^ (r - j) * ‖M * (1 - z)‖ ^ j := by
  rw [quarticPadeP_def, map_smul, map_sum, Algebra.smul_def, eq_ratCast,
    ← mul_assoc, mul_comm (M ^ r), mul_assoc, norm_mul]
  have hneg1 : ‖(((-1 : ℚ) ^ r : ℚ) : ℂ)‖ = 1 := by
    push_cast
    simp
  rw [hneg1, one_mul, Finset.mul_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_C, Polynomial.aeval_X,
    eq_ratCast]
  have hMsplit : M ^ r *
      (((((r + j).choose r : ℚ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
          ((r - j).factorial : ℚ) : ℚ) : ℂ) * z ^ (r - j) * (1 - z) ^ j) =
      ((((r + j).choose r : ℚ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
          ((r - j).factorial : ℚ) : ℚ) : ℂ) *
        (M * z) ^ (r - j) * (M * (1 - z)) ^ j := by
    rw [mul_pow, mul_pow]
    have hMr : M ^ (r - j) * M ^ j = M ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hj']
    linear_combination
      (((((r + j).choose r : ℚ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
          ((r - j).factorial : ℚ) : ℚ) : ℂ) * z ^ (r - j) * (1 - z) ^ j) * (-hMr)
  rw [hMsplit, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_ratCast]
  have hcoeff_le :
      |((((r + j).choose r : ℚ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
          ((r - j).factorial : ℚ) : ℚ) : ℝ)| ≤
        (4 : ℝ) ^ r * ((r + 1).choose (r - j) : ℝ) := by
    push_cast
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((r + j).choose r : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((r - j).factorial : ℝ)), mul_div_assoc]
    have hchoose_le : ((r + j).choose r : ℝ) ≤ (4 : ℝ) ^ r := by
      have h1 : (r + j).choose r ≤ (2 * r).choose r :=
        Nat.choose_le_choose r (by omega)
      have h2 : (2 * r).choose r ≤ 2 ^ (2 * r) := Nat.choose_le_two_pow (2 * r) r
      have h3 : (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r := by
        rw [pow_mul]
        norm_num
      have h12 : ((r + j).choose r : ℝ) ≤ (2 : ℝ) ^ (2 * r) := by
        exact_mod_cast h1.trans h2
      linarith
    have hprod_le := abs_prod_quarter_div_factorial_le r (r - j) (Nat.sub_le r j)
    exact mul_le_mul hchoose_le hprod_le (by positivity) (by positivity)
  calc |((((r + j).choose r : ℚ) *
          (∏ s ∈ Finset.range (r - j), ((r : ℚ) + 1 / 4 - (s : ℚ))) /
          ((r - j).factorial : ℚ) : ℚ) : ℝ)| *
        ‖M * z‖ ^ (r - j) * ‖M * (1 - z)‖ ^ j
      ≤ ((4 : ℝ) ^ r * ((r + 1).choose (r - j) : ℝ)) *
          ‖M * z‖ ^ (r - j) * ‖M * (1 - z)‖ ^ j := by
        gcongr
    _ = (4 : ℝ) ^ r * (((r + 1).choose (r - j) : ℝ) *
          ‖M * z‖ ^ (r - j) * ‖M * (1 - z)‖ ^ j) := by ring

end Complex

namespace Rat

/-- The rational number `8^r * (r + 1/4) * ... * (r + 1/4 - (m - 1)) / m!` is an integer
whenever `m ≤ r`. -/
theorem exists_int_eight_pow_mul_choose_quarter (r m : ℕ) (hm : m ≤ r) :
    ∃ c : ℤ, (c : ℚ) =
      (8 : ℚ) ^ r * (∏ s ∈ Finset.range m, ((r : ℚ) + 1 / 4 - (s : ℚ))) /
        (Nat.factorial m : ℚ) := by
  obtain ⟨d, hd⟩ := (NumberTheory.QuarticPade.eight_pow_mul_ringChoose_shift_mem_int (r : ℤ) m).1
  refine ⟨(8 : ℤ) ^ (r - m) * d, ?_⟩
  rw [NumberTheory.QuarticPade.ringChoose_eq_prod, Int.cast_natCast] at hd
  have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h8 : (8 : ℚ) ^ r = (8 : ℚ) ^ (r - m) * ((8 ^ m : ℕ) : ℚ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel hm]
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hd, h8]
  field_simp [hm_ne]

end Rat

end
