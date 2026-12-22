module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Binomial-Harmonic Sum Identity

This module establishes the alternating squared-binomial harmonic sum identity
$$
  \sum_{k=0}^{2n+1} (-1)^k H_k \binom{2n+1}{k}^2
  = \frac{(-1)^{n+1} 2^{4n} (n!)^2}{(2n+1)!}
$$
for all $n \in \mathbb{N}$ via falling-factorial polynomial Chu--Vandermonde expansion,
coefficient extraction in $(1 - X)^m (1 + X)^m = (1 - X^2)^m$, and creative telescoping.

## Main declarations

* `Combinatorics.sum_alternating_choose_mul_choose`.
* `Combinatorics.sum_alternating_choose_sq_odd`.
* `Combinatorics.sum_alternating_harmonic_choose_sq`.

## References

* Xianyi Zeng, *On the Stability Barrier of Hermite Type Discretizations of Advection
  Equations*, arXiv:2505.05792 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped Polynomial

namespace Combinatorics

section AlternatingHarmonicSum

private theorem neg_one_pow_sub_of_odd {m k : ℕ} (hkm : k ≤ m) (hodd : Odd m) :
    (-1 : ℝ) ^ (m - k) = -(-1 : ℝ) ^ k := by
  obtain ⟨q, rfl⟩ := hodd
  have h1 : (-1 : ℝ) ^ (2 * q + 1 - k) * (-1 : ℝ) ^ k = -1 := by
    rw [← pow_add, show 2 * q + 1 - k + k = 2 * q + 1 by omega, pow_add, pow_mul]
    simp
  have h2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  calc
    (-1 : ℝ) ^ (2 * q + 1 - k)
        = (-1 : ℝ) ^ (2 * q + 1 - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by rw [h2, mul_one]
    _ = ((-1 : ℝ) ^ (2 * q + 1 - k) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ k := by ring
    _ = -(-1 : ℝ) ^ k := by rw [h1]; ring

private theorem choose_cast_eq_div_factorial {n k : ℕ} (hk : k ≤ n) :
    (n.choose k : ℝ) =
      (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
  have hmul : (n.choose k : ℝ) * ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) =
      (n.factorial : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hden : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  exact eq_div_of_mul_eq hden hmul

private theorem coeff_one_sub_X_pow (M a : ℕ) :
    ((1 - X : Polynomial ℝ) ^ M).coeff a = (-1 : ℝ) ^ a * (M.choose a : ℝ) := by
  by_cases haM : a ≤ M
  · have h1 : (1 - X : Polynomial ℝ) = C (-1 : ℝ) * (X + C (-1 : ℝ)) := by
      simp only [map_neg, map_one]; ring
    rw [h1, mul_pow, ← C_pow, coeff_C_mul, coeff_X_add_C_pow]
    have hpow : (-1 : ℝ) ^ M * (-1 : ℝ) ^ (M - a) = (-1 : ℝ) ^ a := by
      rw [← pow_add, show M + (M - a) = 2 * (M - a) + a by omega, pow_add, pow_mul]
      simp
    rw [← mul_assoc, hpow]
  · have hlt : M < a := Nat.lt_of_not_ge haM
    have hdeg : ((1 - X : Polynomial ℝ) ^ M).natDegree < a := by
      refine (natDegree_pow_le).trans_lt ?_
      have hlin : (1 - X : Polynomial ℝ).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      nlinarith
    rw [coeff_eq_zero_of_natDegree_lt hdeg, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

/-- Alternating squared-binomial identity with shift `K ≤ M`:
`∑ a ∈ range (K + 1), (-1)^a * M.choose a * M.choose (M - K + a) =
 if 2 ∣ K then (-1)^(K / 2) * M.choose (K / 2) else 0`. -/
theorem sum_alternating_choose_mul_choose (M K : ℕ) (hK : K ≤ M) :
    ∑ a ∈ Finset.range (K + 1),
      (-1 : ℝ) ^ a * (M.choose a : ℝ) * (M.choose (M - K + a) : ℝ) =
    if 2 ∣ K then (-1 : ℝ) ^ (K / 2) * (M.choose (K / 2) : ℝ) else 0 := by
  have hpoly : ((1 - X : Polynomial ℝ) ^ M * (1 + X : Polynomial ℝ) ^ M).coeff K =
      ((1 - X ^ 2 : Polynomial ℝ) ^ M).coeff K := by
    rw [← mul_pow]
    congr 2
    ring
  have hLHS : ((1 - X : Polynomial ℝ) ^ M * (1 + X : Polynomial ℝ) ^ M).coeff K =
      ∑ a ∈ Finset.range (K + 1),
        (-1 : ℝ) ^ a * (M.choose a : ℝ) * (M.choose (M - K + a) : ℝ) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h2 : ∀ b : ℕ, ((1 + X : Polynomial ℝ) ^ M).coeff b = (M.choose b : ℝ) := by
      intro b
      rw [add_comm]
      simp [coeff_X_add_one_pow]
    simp_rw [coeff_one_sub_X_pow, h2]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mem_range] at ha
    have hsymm : M.choose (K - a) = M.choose (M - K + a) := by
      rw [← Nat.choose_symm (by omega : K - a ≤ M)]
      congr 1
      omega
    rw [hsymm, mul_assoc]
  have hRHS : ((1 - X ^ 2 : Polynomial ℝ) ^ M).coeff K =
      if 2 ∣ K then (-1 : ℝ) ^ (K / 2) * (M.choose (K / 2) : ℝ) else 0 := by
    rw [show (1 - X ^ 2 : Polynomial ℝ) = C (-1 : ℝ) * X ^ 2 + C (1 : ℝ) by
          simp only [map_one, map_neg]; ring,
      add_pow, finsetSum_coeff]
    have hterm : ∀ s ∈ Finset.range (M + 1),
        ((C (-1 : ℝ) * X ^ 2) ^ s * (C (1 : ℝ)) ^ (M - s) *
          ((M.choose s : ℕ) : Polynomial ℝ)).coeff K =
        if 2 * s = K then (-1 : ℝ) ^ s * (M.choose s : ℝ) else 0 := by
      intro s _
      simp only [← C_pow, one_pow, C_1, mul_one, mul_pow, ← pow_mul, ← C_eq_natCast]
      rw [mul_comm (C ((-1 : ℝ) ^ s) * X ^ (2 * s)), coeff_C_mul, coeff_C_mul, coeff_X_pow]
      split_ifs with h1 h2
      · ring
      · exact absurd h1.symm h2
      · exact absurd ‹2 * s = K›.symm h1
      · ring
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hdvd
    · obtain ⟨q, hq⟩ := hdvd
      have hq_eq : K / 2 = q := by omega
      rw [hq_eq, Finset.sum_eq_single q]
      · simp [hq]
      · intro s _ hsq
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega : s = q) hsq)]
      · intro hq_mem
        exact absurd (Finset.mem_range.mpr (by omega)) hq_mem
    · refine Finset.sum_eq_zero fun s _ ↦ ?_
      exact ite_eq_right_iff.mpr (fun h ↦ absurd ⟨s, h.symm⟩ hdvd)
  rw [hLHS, hRHS] at hpoly
  exact hpoly

private noncomputable def fallingPoly (k : ℕ) : Polynomial ℝ :=
  ∏ i ∈ Finset.range k, (X - C (i : ℝ))

private theorem fallingPoly_natDegree_le (k : ℕ) : (fallingPoly k).natDegree ≤ k := by
  refine (natDegree_prod_le _ _).trans ?_
  have hterm : ∀ i ∈ Finset.range k, (X - C (i : ℝ)).natDegree ≤ 1 := fun i _ ↦
    (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  exact (Finset.sum_le_sum hterm).trans (by simp)

private theorem fallingPoly_eval_nat (k n : ℕ) :
    (fallingPoly k).eval (n : ℝ) = (n.descFactorial k : ℝ) := by
  induction k with
  | zero => simp [fallingPoly]
  | @succ k ih =>
    rw [fallingPoly, Finset.prod_range_succ, eval_mul, eval_sub, eval_X, eval_C,
      ← fallingPoly, ih, Nat.descFactorial_succ]
    by_cases hkn : k ≤ n
    · have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hkn
      rw [Nat.cast_mul, hsub, mul_comm]
    · have h0 : n.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      simp [h0]

private theorem fallingPoly_chu_vandermonde (k m : ℕ) :
    fallingPoly k =
      ∑ j ∈ Finset.range (k + 1),
        C ((m.choose (k - j) : ℝ) * (k.factorial : ℝ) / (j.factorial : ℝ)) *
          (fallingPoly j).comp (X - C (m : ℝ)) := by
  set P : Polynomial ℝ := fallingPoly k
  set Q : Polynomial ℝ := ∑ j ∈ Finset.range (k + 1),
    C ((m.choose (k - j) : ℝ) * (k.factorial : ℝ) / (j.factorial : ℝ)) *
      (fallingPoly j).comp (X - C (m : ℝ))
  have hP_deg : P.natDegree ≤ k := fallingPoly_natDegree_le k
  have hQ_deg : Q.natDegree ≤ k := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    refine (natDegree_C_mul_le _ _).trans ((natDegree_comp_le).trans ?_)
    have hlin : (X - C (m : ℝ)).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    exact ((Nat.mul_le_mul_left _ hlin).trans_eq (mul_one _)).trans
      ((fallingPoly_natDegree_le j).trans (by omega))
  have heval_eq : ∀ r ∈ Finset.range (k + 1),
      P.eval ((m + r : ℕ) : ℝ) = Q.eval ((m + r : ℕ) : ℝ) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hLHS : P.eval ((m + r : ℕ) : ℝ) = (k.factorial : ℝ) * ((m + r).choose k : ℝ) := by
      rw [fallingPoly_eval_nat, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    have hRHS : Q.eval ((m + r : ℕ) : ℝ) =
        ∑ j ∈ Finset.range (k + 1),
          (k.factorial : ℝ) * (m.choose (k - j) : ℝ) * (r.choose j : ℝ) := by
      simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_sub, eval_X]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsub : ((m + r : ℕ) : ℝ) - (m : ℝ) = (r : ℝ) := by push_cast; ring
      rw [hsub, fallingPoly_eval_nat, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp [hj_ne]
    have hvand : ((m + r).choose k : ℝ) =
        ∑ j ∈ Finset.range (k + 1), (m.choose (k - j) : ℝ) * (r.choose j : ℝ) := by
      have hv := Nat.add_choose_eq m r k
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hv
      have hv_cast : ((m + r).choose k : ℝ) =
          ∑ j ∈ Finset.range (k + 1), (m.choose j : ℝ) * (r.choose (k - j) : ℝ) := by
        exact_mod_cast hv
      rw [hv_cast, ← Finset.sum_range_reflect
        (fun j ↦ (m.choose j : ℝ) * (r.choose (k - j) : ℝ)) (k + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
      rw [show k - (k - j) = j by omega]
    rw [hLHS, hRHS, hvand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hdvd : ∀ (n : ℕ) {R_poly : Polynomial ℝ},
      (∀ r < n, R_poly.eval ((m + r : ℕ) : ℝ) = 0) →
      (∏ r ∈ Finset.range n, (X - C ((m + r : ℕ) : ℝ))) ∣ R_poly := by
    intro n
    induction n with
    | zero => intro _ _; simp
    | succ n ih =>
      intro R_poly hn
      obtain ⟨q, rfl⟩ := ih (fun r hr ↦ hn r (Nat.lt_succ_of_lt hr))
      have hprod_ne : (∏ r ∈ Finset.range n, (X - C ((m + r : ℕ) : ℝ))).eval
          ((m + n : ℕ) : ℝ) ≠ 0 := by
        rw [eval_prod, Finset.prod_ne_zero_iff]
        intro r hr; simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
        exact_mod_cast (by have := Finset.mem_range.mp hr; omega : m + n ≠ m + r)
      have hqn : q.eval ((m + n : ℕ) : ℝ) = 0 := by
        have h0 := hn n (Nat.lt_succ_self n); rw [eval_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_left hprod_ne
      obtain ⟨u, rfl⟩ := dvd_iff_isRoot.mpr hqn
      exact ⟨u, by rw [Finset.prod_range_succ]; ring⟩
  have hdeg_prod : ∀ n : ℕ,
      (∏ r ∈ Finset.range n, (X - C ((m + r : ℕ) : ℝ))).natDegree = n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hm := monic_prod_of_monic (Finset.range n)
        (fun r : ℕ ↦ X - C ((m + r : ℕ) : ℝ)) fun r _ ↦ monic_X_sub_C _
      rw [Finset.prod_range_succ, natDegree_mul hm.ne_zero (monic_X_sub_C _).ne_zero,
        ih, natDegree_X_sub_C]
  by_contra hPQ
  have hdeg_le := natDegree_le_of_dvd
    (hdvd (k + 1) (R_poly := P - Q) fun r hr ↦ by
      simp only [eval_sub, sub_eq_zero]; exact heval_eq r (Finset.mem_range.mpr hr))
    (sub_ne_zero.mpr hPQ)
  rw [hdeg_prod] at hdeg_le
  have hD_lt : (P - Q).natDegree < k + 1 :=
    ((natDegree_sub_le P Q).trans (max_le hP_deg hQ_deg)).trans_lt (Nat.lt_succ_self k)
  omega

private theorem fallingPoly_derivative_eval_self (m k : ℕ) (hkm : k ≤ m) :
    (fallingPoly k).derivative.eval (m : ℝ) =
      (k.factorial : ℝ) * (m.choose k : ℝ) * ((harmonic m : ℝ) - (harmonic (m - k) : ℝ)) := by
  induction k with
  | zero => simp [fallingPoly]
  | @succ k ih =>
    rw [fallingPoly, Finset.prod_range_succ, derivative_mul, eval_add, eval_mul, eval_mul,
      derivative_sub, derivative_X, derivative_C, sub_zero, eval_one, mul_one,
      eval_sub, eval_X, eval_C, ← fallingPoly, ih (by omega), fallingPoly_eval_nat,
      Nat.descFactorial_eq_factorial_mul_choose]
    have hmk_ne : ((m - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hchoose : ((k + 1).factorial : ℝ) * (m.choose (k + 1) : ℝ) =
        (k.factorial : ℝ) * (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) := by
      have hnat : (k + 1).factorial * m.choose (k + 1) = k.factorial * m.choose k * (m - k) := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose,
          ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_succ]
        ring
      exact_mod_cast hnat
    have hharm : (harmonic (m - k) : ℝ) - (harmonic (m - (k + 1)) : ℝ) =
        1 / ((m - k : ℕ) : ℝ) := by
      have hm_eq : m - k = (m - (k + 1)) + 1 := by omega
      rw [hm_eq, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
        Nat.cast_add, Nat.cast_one]
      ring
    have hsub_r : ((m : ℝ) - (k : ℝ)) = ((m - k : ℕ) : ℝ) := (Nat.cast_sub (by omega)).symm
    rw [Nat.cast_mul, hchoose, hsub_r]
    calc
      (k.factorial : ℝ) * (m.choose k : ℝ) * ((harmonic m : ℝ) - (harmonic (m - k) : ℝ)) *
          ((m - k : ℕ) : ℝ) +
        (k.factorial : ℝ) * (m.choose k : ℝ)
          = (k.factorial : ℝ) * (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) *
              ((harmonic m : ℝ) - ((harmonic (m - k) : ℝ) - 1 / ((m - k : ℕ) : ℝ))) := by
            field_simp [hmk_ne]
            ring
      _ = (k.factorial : ℝ) * (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) *
            ((harmonic m : ℝ) - (harmonic (m - (k + 1)) : ℝ)) := by
          rw [← hharm]
          ring

private theorem prod_Ico_one_eq_factorial (r : ℕ) :
    ∏ i ∈ Finset.Ico 1 (r + 1), (i : ℝ) = (r.factorial : ℝ) := by
  induction r with
  | zero => simp
  | @succ r ih =>
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ r + 1), ih, Nat.factorial_succ]
    push_cast
    ring

private theorem fallingPoly_comp_derivative_eval (m j : ℕ) (hj : 1 ≤ j) :
    ((fallingPoly j).comp (X - C (m : ℝ))).derivative.eval (m : ℝ) =
      (-1 : ℝ) ^ (j - 1) * ((j - 1).factorial : ℝ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hcomp : (fallingPoly (r + 1)).comp (X - C (m : ℝ)) =
      (X - C (m : ℝ)) * ∏ i ∈ Finset.Ico 1 (r + 1), (X - C ((m + i : ℕ) : ℝ)) := by
    rw [fallingPoly, ← Nat.Ico_zero_eq_range,
      Finset.prod_eq_prod_Ico_succ_bot (by omega : 0 < r + 1),
      mul_comp, sub_comp, X_comp, C_comp, Nat.cast_zero, C_0, sub_zero, prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [sub_comp, X_comp, C_comp, sub_sub, ← C_add, ← Nat.cast_add]
  rw [hcomp, derivative_mul, eval_add, eval_mul, eval_mul, derivative_sub, derivative_X,
    derivative_C, sub_zero, eval_one, one_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
    add_zero, eval_prod]
  have hterm : ∀ i ∈ Finset.Ico 1 (r + 1),
      (X - C ((m + i : ℕ) : ℝ)).eval (m : ℝ) = (-1 : ℝ) * (i : ℝ) := fun i _ ↦ by
    simp
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
    Nat.add_sub_cancel, prod_Ico_one_eq_factorial]

private theorem sum_choose_mul_choose_sub (m j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    ∑ k ∈ Finset.Icc j m,
      (-1 : ℝ) ^ k * (m.choose k : ℝ) * (m.choose (k - j) : ℝ) =
    if 2 ∣ (m - j) then
      (-1 : ℝ) ^ j * (-1 : ℝ) ^ ((m - j) / 2) * (m.choose ((m - j) / 2) : ℝ)
    else 0 := by
  have hbij :
      ∑ k ∈ Finset.Icc j m, (-1 : ℝ) ^ k * (m.choose k : ℝ) * (m.choose (k - j) : ℝ) =
      (-1 : ℝ) ^ m * ∑ a ∈ Finset.range ((m - j) + 1),
        (-1 : ℝ) ^ a * (m.choose a : ℝ) * (m.choose (m - (m - j) + a) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ m - k)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ hEq ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun a ha ↦ by
        rw [Finset.mem_range] at ha
        exact ⟨m - a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        have hch1 : m.choose (m - k) = m.choose k := Nat.choose_symm (by omega)
        have hidx : m - (m - j) + (m - k) = m - (k - j) := by omega
        have hch2 : m.choose (m - (m - j) + (m - k)) = m.choose (k - j) := by
          rw [hidx, Nat.choose_symm (by omega)]
        have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - k) = (-1 : ℝ) ^ k := by
          rw [← pow_add, show m + (m - k) = 2 * (m - k) + k by omega, pow_add, pow_mul]
          simp
        rw [hch1, hch2, ← hpow]
        ring)
  rw [hbij, sum_alternating_choose_mul_choose m (m - j) (by omega)]
  split_ifs with hdvd
  · obtain ⟨q, hq⟩ := hdvd
    have hm_eq : m = 2 * q + j := by omega
    have hpowm : (-1 : ℝ) ^ m = (-1 : ℝ) ^ j := by
      rw [hm_eq, pow_add, pow_mul]
      simp
    rw [hpowm]
    ring
  · rw [mul_zero]

/-- Alternating squared-binomial sum vanishes for odd upper index `2 * n + 1`:
`∑ k ∈ range (2 * n + 2), (-1)^k * ((2 * n + 1).choose k)^2 = 0`. -/
theorem sum_alternating_choose_sq_odd (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 2),
      (-1 : ℝ) ^ k * ((Nat.choose (2 * n + 1) k : ℝ) ^ 2) = 0 := by
  have hrefl := Finset.sum_range_reflect
    (fun k ↦ (-1 : ℝ) ^ k * ((Nat.choose (2 * n + 1) k : ℝ) ^ 2)) (2 * n + 2)
  have hneg :
      ∑ k ∈ Finset.range (2 * n + 2),
        (-1 : ℝ) ^ (2 * n + 2 - 1 - k) *
          ((Nat.choose (2 * n + 1) (2 * n + 2 - 1 - k) : ℝ) ^ 2) =
      - ∑ k ∈ Finset.range (2 * n + 2),
        (-1 : ℝ) ^ k * ((Nat.choose (2 * n + 1) k : ℝ) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hsub : 2 * n + 2 - 1 - k = 2 * n + 1 - k := by omega
    rw [hsub, Nat.choose_symm (by omega : k ≤ 2 * n + 1),
      neg_one_pow_sub_of_odd (by omega : k ≤ 2 * n + 1) ⟨n, rfl⟩]
    ring
  linarith

private theorem sum_alternating_harmonic_eq_single_sum (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 2),
      (-1 : ℝ) ^ k * (harmonic k : ℝ) * ((Nat.choose (2 * n + 1) k : ℝ) ^ 2) =
    - ∑ s ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ s * ((Nat.choose (2 * n + 1) s : ℝ) / ((2 * n + 1 : ℝ) - 2 * (s : ℝ))) := by
  set m : ℕ := 2 * n + 1
  have h1 :
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (harmonic k : ℝ) * ((m.choose k : ℝ) ^ 2) =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * ((harmonic m : ℝ) - (harmonic (m - k) : ℝ)) * ((m.choose k : ℝ) ^ 2) := by
    have hrefl := Finset.sum_range_reflect
      (fun k ↦ (-1 : ℝ) ^ k * (harmonic k : ℝ) * ((m.choose k : ℝ) ^ 2)) (m + 1)
    have hswap :
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (m + 1 - 1 - k) * (harmonic (m + 1 - 1 - k) : ℝ) *
            ((m.choose (m + 1 - 1 - k) : ℝ) ^ 2) =
        - ∑ k ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ k * (harmonic (m - k) : ℝ) * ((m.choose k : ℝ) ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hsub : m + 1 - 1 - k = m - k := by omega
      rw [hsub, Nat.choose_symm (by omega : k ≤ m),
        neg_one_pow_sub_of_odd (by omega : k ≤ m) ⟨n, rfl⟩]
      ring
    have h0 := sum_alternating_choose_sq_odd n
    have hsplit :
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * ((harmonic m : ℝ) - (harmonic (m - k) : ℝ)) * ((m.choose k : ℝ) ^ 2) =
        (harmonic m : ℝ) * ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * ((m.choose k : ℝ) ^ 2) -
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (harmonic (m - k) : ℝ) * ((m.choose k : ℝ) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit, h0, mul_zero, zero_sub, ← hswap, hrefl]
  have h2 :
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * ((harmonic m : ℝ) - (harmonic (m - k) : ℝ)) * ((m.choose k : ℝ) ^ 2) =
      ∑ j ∈ Finset.Icc 1 m,
        ((-1 : ℝ) ^ (j - 1) / (j : ℝ)) *
          ∑ k ∈ Finset.Icc j m, (-1 : ℝ) ^ k * (m.choose k : ℝ) * (m.choose (k - j) : ℝ) := by
    have hLHS_poly :
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * ((harmonic m : ℝ) - (harmonic (m - k) : ℝ)) * ((m.choose k : ℝ) ^ 2) =
        (∑ k ∈ Finset.range (m + 1),
          C ((-1 : ℝ) ^ k * (m.choose k : ℝ) / (k.factorial : ℝ)) *
            fallingPoly k).derivative.eval (m : ℝ) := by
      rw [derivative_sum, eval_finsetSum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [derivative_C_mul, eval_mul, eval_C, fallingPoly_derivative_eval_self m k (by omega)]
      have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk_ne]
    have hpoly_eq :
        ∑ k ∈ Finset.range (m + 1),
          C ((-1 : ℝ) ^ k * (m.choose k : ℝ) / (k.factorial : ℝ)) * fallingPoly k =
        ∑ j ∈ Finset.range (m + 1),
          C ((∑ k ∈ Finset.Icc j m, (-1 : ℝ) ^ k * (m.choose k : ℝ) *
            (m.choose (k - j) : ℝ)) / (j.factorial : ℝ)) *
            ((fallingPoly j).comp (X - C (m : ℝ))) := by
      have hsubst : ∀ k ∈ Finset.range (m + 1),
          C ((-1 : ℝ) ^ k * (m.choose k : ℝ) / (k.factorial : ℝ)) * fallingPoly k =
          ∑ j ∈ Finset.range (k + 1),
            C (((-1 : ℝ) ^ k * (m.choose k : ℝ) * (m.choose (k - j) : ℝ)) / (j.factorial : ℝ)) *
              ((fallingPoly j).comp (X - C (m : ℝ))) := by
        intro k _
        conv_lhs => rw [fallingPoly_chu_vandermonde k m]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_assoc, ← map_mul]
        congr 1
        have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk_ne]
      rw [Finset.sum_congr rfl hsubst]
      have hswap_sum :
          ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
            C (((-1 : ℝ) ^ k * (m.choose k : ℝ) * (m.choose (k - j) : ℝ)) / (j.factorial : ℝ)) *
              ((fallingPoly j).comp (X - C (m : ℝ))) =
          ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.Icc j m,
            C (((-1 : ℝ) ^ k * (m.choose k : ℝ) * (m.choose (k - j) : ℝ)) / (j.factorial : ℝ)) *
              ((fallingPoly j).comp (X - C (m : ℝ))) := by
        have hite1 : ∀ k ∈ Finset.range (m + 1),
            ∑ j ∈ Finset.range (k + 1),
              C (((-1 : ℝ) ^ k * (m.choose k : ℝ) * (m.choose (k - j) : ℝ)) / (j.factorial : ℝ)) *
                ((fallingPoly j).comp (X - C (m : ℝ))) =
            ∑ j ∈ Finset.range (m + 1),
              if j ≤ k then
                C (((-1 : ℝ) ^ k * (m.choose k : ℝ) * (m.choose (k - j) : ℝ)) / (j.factorial : ℝ)) *
                  ((fallingPoly j).comp (X - C (m : ℝ)))
              else 0 := by
          intro k hk
          rw [Finset.mem_range] at hk
          rw [← Finset.sum_filter, show (Finset.range (m + 1)).filter (fun j ↦ j ≤ k) =
            Finset.range (k + 1) by ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega]
        have hite2 : ∀ j ∈ Finset.range (m + 1),
            ∑ k ∈ Finset.Icc j m,
              C (((-1 : ℝ) ^ k * (m.choose k : ℝ) * (m.choose (k - j) : ℝ)) / (j.factorial : ℝ)) *
                ((fallingPoly j).comp (X - C (m : ℝ))) =
            ∑ k ∈ Finset.range (m + 1),
              if j ≤ k then
                C (((-1 : ℝ) ^ k * (m.choose k : ℝ) * (m.choose (k - j) : ℝ)) / (j.factorial : ℝ)) *
                  ((fallingPoly j).comp (X - C (m : ℝ)))
              else 0 := by
          intro j hj
          rw [Finset.mem_range] at hj
          rw [← Finset.sum_filter, show (Finset.range (m + 1)).filter (fun k ↦ j ≤ k) =
            Finset.Icc j m by
              ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega]
        rw [Finset.sum_congr rfl hite1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun j hj ↦ (hite2 j hj).symm
      rw [hswap_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, ← map_sum, ← Finset.sum_div]
    rw [hLHS_poly, hpoly_eq, derivative_sum, eval_finsetSum]
    have hsplit0 : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot0 : 0 ∉ Finset.Icc 1 m := by simp [Finset.mem_Icc]
    rw [hsplit0, Finset.sum_insert hnot0]
    have h0_zero :
        (C ((∑ k ∈ Finset.Icc 0 m, (-1 : ℝ) ^ k * (m.choose k : ℝ) *
          (m.choose (k - 0) : ℝ)) / ((0 : ℕ).factorial : ℝ)) *
          ((fallingPoly 0).comp (X - C (m : ℝ)))).derivative.eval (m : ℝ) = 0 := by
      have hfp0 : (fallingPoly 0).comp (X - C (m : ℝ)) = 1 := by
        simp [fallingPoly]
      rw [hfp0, mul_one, derivative_C, eval_zero]
    rw [h0_zero, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [derivative_C_mul, eval_mul, eval_C, fallingPoly_comp_derivative_eval m j hj.1]
    have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac_eq : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
      rw [← Nat.mul_factorial_pred (by omega : j ≠ 0), Nat.cast_mul]
    have hfac1_ne : ((j - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (j - 1))
    rw [hfac_eq]
    field_simp [hj_ne, hfac1_ne]
  rw [h1, h2]
  have hinner : ∀ j ∈ Finset.Icc 1 m,
      ((-1 : ℝ) ^ (j - 1) / (j : ℝ)) *
        ∑ k ∈ Finset.Icc j m, (-1 : ℝ) ^ k * (m.choose k : ℝ) * (m.choose (k - j) : ℝ) =
      if 2 ∣ (m - j) then
        -((-1 : ℝ) ^ ((m - j) / 2) * ((m.choose ((m - j) / 2) : ℝ) / (j : ℝ)))
      else 0 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [sum_choose_mul_choose_sub m j hj.1 hj.2]
    split_ifs with hdvd
    · have hsign : (-1 : ℝ) ^ (j - 1) * (-1 : ℝ) ^ j = -1 := by
        rw [← pow_add, show j - 1 + j = 2 * (j - 1) + 1 by omega, pow_add, pow_mul]
        simp
      calc
        ((-1 : ℝ) ^ (j - 1) / (j : ℝ)) *
            ((-1 : ℝ) ^ j * (-1 : ℝ) ^ ((m - j) / 2) * (m.choose ((m - j) / 2) : ℝ))
            = ((-1 : ℝ) ^ (j - 1) * (-1 : ℝ) ^ j) *
                ((-1 : ℝ) ^ ((m - j) / 2) * ((m.choose ((m - j) / 2) : ℝ) / (j : ℝ))) := by
              ring
        _ = -((-1 : ℝ) ^ ((m - j) / 2) * ((m.choose ((m - j) / 2) : ℝ) / (j : ℝ))) := by
              rw [hsign]; ring
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun j _ ↦ (m - j) / 2)
    (fun j hj ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      rw [Finset.mem_range]
      omega)
    (fun j₁ hj₁ j₂ hj₂ hEq ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hj₁ hj₂
      obtain ⟨q₁, hq₁⟩ := hj₁.2
      obtain ⟨q₂, hq₂⟩ := hj₂.2
      omega)
    (fun s hs ↦ by
      rw [Finset.mem_range] at hs
      refine ⟨m - 2 * s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        ⟨s, by omega⟩⟩, by omega⟩)
    (fun j hj ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hj
      obtain ⟨q, hq⟩ := hj.2
      have hq_eq : (m - j) / 2 = q := by omega
      have hj_cast : (j : ℝ) = (2 * n + 1 : ℝ) - 2 * (q : ℝ) := by
        exact_mod_cast (by omega : (j : ℤ) = 2 * n + 1 - 2 * q)
      rw [hq_eq, hj_cast])

private noncomputable def telescopingK (n s : ℕ) : ℝ :=
  2 * (s : ℝ) ^ 2 - (8 * (n : ℝ) + 11) * (s : ℝ) + (2 * (n : ℝ) + 3) * (5 * (n : ℝ) + 6)

private noncomputable def telescopingG (n s : ℕ) : ℝ :=
  if s = 0 then 0
  else (-1 : ℝ) ^ (s - 1) *
    (4 * ((n + 1 : ℕ) : ℝ) * ((2 * n + 1).factorial : ℝ)) /
    (((s - 1).factorial : ℝ) * ((2 * n + 3 - s).factorial : ℝ)) *
    (telescopingK n s / ((2 * n + 3 : ℝ) - 2 * (s : ℝ)))

private theorem telescopingG_diff (n s : ℕ) (hs : s ≤ n) :
    telescopingG n (s + 1) - telescopingG n s =
      ((2 * n + 3 : ℝ) * (2 * n + 2 : ℝ)) *
        ((-1 : ℝ) ^ s * (((2 * n + 3).choose s : ℝ) / ((2 * n + 3 : ℝ) - 2 * (s : ℝ)))) +
      (16 * ((n + 1 : ℕ) : ℝ) ^ 2) *
        ((-1 : ℝ) ^ s * (((2 * n + 1).choose s : ℝ) / ((2 * n + 1 : ℝ) - 2 * (s : ℝ)))) := by
  have hd1 : 2 * (n : ℝ) + 3 - 2 * (s : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : 2 * (n : ℤ) + 3 - 2 * s ≠ 0)
  have hd2 : 2 * (n : ℝ) + 1 - 2 * (s : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : 2 * (n : ℤ) + 1 - 2 * s ≠ 0)
  rw [choose_cast_eq_div_factorial (by omega : s ≤ 2 * n + 3),
    choose_cast_eq_div_factorial (by omega : s ≤ 2 * n + 1)]
  rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
  · have hG0 : telescopingG n 0 = 0 := by simp [telescopingG]
    have hG1 : telescopingG n 1 =
        (4 * ((n + 1 : ℕ) : ℝ) * ((2 * n + 1).factorial : ℝ)) /
          (((2 * n + 2).factorial : ℝ)) *
          (telescopingK n 1 / ((2 * n + 3 : ℝ) - 2)) := by
      simp [telescopingG]
    rw [hG0, sub_zero, hG1]
    have hfac22 : ((2 * n + 2).factorial : ℝ) =
        (2 * (n : ℝ) + 2) * ((2 * n + 1).factorial : ℝ) := by
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
    have hfac23 : ((2 * n + 3).factorial : ℝ) =
        (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 2) * ((2 * n + 1).factorial : ℝ) := by
      rw [show 2 * n + 3 = (2 * n + 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, hfac22]
      push_cast
      ring
    have hfac21_ne : ((2 * n + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h22_ne : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
    have h23_ne : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
    have h21_ne : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Nat.cast_zero, tsub_zero, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero,
      mul_zero, telescopingK]
    rw [hfac22, hfac23]
    push_cast
    rw [show 2 * (n : ℝ) + 3 - 2 = 2 * (n : ℝ) + 1 by ring]
    field_simp [hfac21_ne, h22_ne, h23_ne, h21_ne]
    ring
  · have hGs1 : telescopingG n (s + 1) =
        (-1 : ℝ) ^ s * (4 * ((n + 1 : ℕ) : ℝ) * ((2 * n + 1).factorial : ℝ)) /
          ((s.factorial : ℝ) * ((2 * n + 2 - s).factorial : ℝ)) *
          (telescopingK n (s + 1) / ((2 * n + 1 : ℝ) - 2 * (s : ℝ))) := by
      rw [telescopingG, ite_eq_right_iff.mpr (by omega)]
      simp only [Nat.add_sub_cancel]
      have hsub : 2 * n + 3 - (s + 1) = 2 * n + 2 - s := by omega
      have hcast : (2 * n + 3 : ℝ) - 2 * ((s + 1 : ℕ) : ℝ) = (2 * n + 1 : ℝ) - 2 * (s : ℝ) := by
        push_cast; ring
      rw [hsub, hcast]
    have hGs : telescopingG n s =
        (-1 : ℝ) ^ (s - 1) * (4 * ((n + 1 : ℕ) : ℝ) * ((2 * n + 1).factorial : ℝ)) /
          (((s - 1).factorial : ℝ) * ((2 * n + 3 - s).factorial : ℝ)) *
          (telescopingK n s / ((2 * n + 3 : ℝ) - 2 * (s : ℝ))) := by
      rw [telescopingG, ite_eq_right_iff.mpr (by omega)]
    rw [hGs1, hGs]
    have hfac_s : (s.factorial : ℝ) = (s : ℝ) * (((s - 1).factorial : ℝ)) := by
      rw [← Nat.mul_factorial_pred (Nat.ne_of_gt hs_pos), Nat.cast_mul]
    have hfac23 : ((2 * n + 3).factorial : ℝ) =
        (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 2) * ((2 * n + 1).factorial : ℝ) := by
      rw [show 2 * n + 3 = (2 * n + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
    have hfac_rem1 : ((2 * n + 3 - s).factorial : ℝ) =
        (2 * (n : ℝ) + 3 - (s : ℝ)) * ((2 * n + 2 - s).factorial : ℝ) := by
      rw [show 2 * n + 3 - s = (2 * n + 2 - s) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : s ≤ 2 * n + 2)]
      push_cast
      ring
    have hfac_rem2 : ((2 * n + 2 - s).factorial : ℝ) =
        (2 * (n : ℝ) + 2 - (s : ℝ)) * ((2 * n + 1 - s).factorial : ℝ) := by
      rw [show 2 * n + 2 - s = (2 * n + 1 - s) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : s ≤ 2 * n + 1)]
      push_cast
      ring
    have hsign : (-1 : ℝ) ^ (s - 1) = -(-1 : ℝ) ^ s := by
      have h := neg_one_pow_sub_of_odd (by omega : s ≤ 2 * s - 1) ⟨s - 1, by omega⟩
      rwa [show 2 * s - 1 - s = s - 1 by omega] at h
    have h1_ne : (((s - 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2_ne : ((2 * n + 1 - s).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3_ne : ((2 * n + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsign, hfac_s, hfac23, hfac_rem1, hfac_rem2]
    simp only [telescopingK]
    push_cast
    set d1 : ℝ := 2 * (n : ℝ) + 3 - 2 * (s : ℝ)
    set d2 : ℝ := 2 * (n : ℝ) + 1 - 2 * (s : ℝ)
    set r1 : ℝ := 2 * (n : ℝ) + 3 - (s : ℝ)
    set r2 : ℝ := 2 * (n : ℝ) + 2 - (s : ℝ)
    have hd1' : d1 ≠ 0 := by dsimp [d1]; exact_mod_cast (by omega : 2 * (n : ℤ) + 3 - 2 * s ≠ 0)
    have hd2' : d2 ≠ 0 := by dsimp [d2]; exact_mod_cast (by omega : 2 * (n : ℤ) + 1 - 2 * s ≠ 0)
    have hr1' : r1 ≠ 0 := by dsimp [r1]; exact_mod_cast (by omega : 2 * (n : ℤ) + 3 - s ≠ 0)
    have hr2' : r2 ≠ 0 := by dsimp [r2]; exact_mod_cast (by omega : 2 * (n : ℤ) + 2 - s ≠ 0)
    field_simp [hd1', hd2', h1_ne, h2_ne, h3_ne, hs_ne, hr1', hr2']
    simp only [d1, d2, r1, r2]
    ring

private theorem telescopingG_top (n : ℕ) :
    -telescopingG n (n + 1) =
      ((2 * n + 3 : ℝ) * (2 * n + 2 : ℝ)) *
        ((-1 : ℝ) ^ (n + 1) * (((2 * n + 3).choose (n + 1) : ℝ) /
          ((2 * n + 3 : ℝ) - 2 * ((n + 1 : ℕ) : ℝ)))) := by
  rw [telescopingG, ite_eq_right_iff.mpr (by omega),
    choose_cast_eq_div_factorial (by omega : n + 1 ≤ 2 * n + 3)]
  simp only [Nat.add_sub_cancel]
  have hsub : 2 * n + 3 - (n + 1) = n + 2 := by omega
  have hfac23 : ((2 * n + 3).factorial : ℝ) =
      (2 * (n : ℝ) + 3) * (2 * (n : ℝ) + 2) * ((2 * n + 1).factorial : ℝ) := by
    rw [show 2 * n + 3 = (2 * n + 2) + 1 by omega, Nat.factorial_succ,
      show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  have hfac_n1 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hK : telescopingK n (n + 1) = (2 * (n : ℝ) + 3) ^ 2 := by
    simp only [telescopingK]
    push_cast
    ring
  have hden : (2 * n + 3 : ℝ) - 2 * ((n + 1 : ℕ) : ℝ) = 1 := by
    push_cast
    ring
  have h1_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2_ne : ((n + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3_ne : ((2 * n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hsub, hfac23, hfac_n1, hK, hden, pow_succ (-1 : ℝ) n]
  field_simp [h1_ne, h2_ne, h3_ne, hn1_ne]
  push_cast
  ring

private noncomputable def oddAlternatingSum (n : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ s * ((Nat.choose (2 * n + 1) s : ℝ) / ((2 * n + 1 : ℝ) - 2 * (s : ℝ)))

private theorem oddAlternatingSum_recur (n : ℕ) :
    ((2 * n + 3 : ℝ) * (2 * n + 2 : ℝ)) * oddAlternatingSum (n + 1) +
      (16 * ((n + 1 : ℕ) : ℝ) ^ 2) * oddAlternatingSum n = 0 := by
  simp only [oddAlternatingSum]
  have h2n3_nat : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
  have h2n3_real : (2 * ((n + 1 : ℕ) : ℝ) + 1) = (2 * n + 3 : ℝ) := by push_cast; ring
  rw [h2n3_nat, h2n3_real,
    Finset.sum_range_succ (fun s ↦ (-1 : ℝ) ^ s *
      ((Nat.choose (2 * n + 3) s : ℝ) / ((2 * n + 3 : ℝ) - 2 * (s : ℝ)))) (n + 1),
    mul_add, Finset.mul_sum, Finset.mul_sum]
  have hcombine :
      (∑ s ∈ Finset.range (n + 1),
        ((2 * n + 3 : ℝ) * (2 * n + 2 : ℝ)) *
          ((-1 : ℝ) ^ s * ((Nat.choose (2 * n + 3) s : ℝ) / ((2 * n + 3 : ℝ) - 2 * (s : ℝ))))) +
      (∑ s ∈ Finset.range (n + 1),
        (16 * ((n + 1 : ℕ) : ℝ) ^ 2) *
          ((-1 : ℝ) ^ s * ((Nat.choose (2 * n + 1) s : ℝ) / ((2 * n + 1 : ℝ) - 2 * (s : ℝ))))) =
      ∑ s ∈ Finset.range (n + 1), (telescopingG n (s + 1) - telescopingG n s) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s hs ↦
      (telescopingG_diff n s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))).symm
  have htel :
      ∑ s ∈ Finset.range (n + 1), (telescopingG n (s + 1) - telescopingG n s) =
        telescopingG n (n + 1) - telescopingG n 0 :=
    Finset.sum_range_sub (telescopingG n) (n + 1)
  have hG0 : telescopingG n 0 = 0 := by simp [telescopingG]
  have htop :
      ((2 * n + 3 : ℝ) * (2 * n + 2 : ℝ)) *
        ((-1 : ℝ) ^ (n + 1) * ((Nat.choose (2 * n + 3) (n + 1) : ℝ) /
          ((2 * n + 3 : ℝ) - 2 * ((n + 1 : ℕ) : ℝ)))) =
      -telescopingG n (n + 1) := (telescopingG_top n).symm
  linarith

private theorem oddAlternatingSum_eq (n : ℕ) :
    oddAlternatingSum n =
      ((-1 : ℝ) ^ n * (2 : ℝ) ^ (4 * n) * ((n.factorial : ℝ) ^ 2)) /
        (((2 * n + 1).factorial : ℝ)) := by
  induction n with
  | zero => simp [oddAlternatingSum]
  | @succ n ih =>
    have hrec := oddAlternatingSum_recur n
    rw [ih] at hrec
    have hcoeff_ne : (2 * n + 3 : ℝ) * (2 * n + 2 : ℝ) ≠ 0 := by positivity
    have hval : oddAlternatingSum (n + 1) =
        -((16 * ((n + 1 : ℕ) : ℝ) ^ 2) *
          (((-1 : ℝ) ^ n * (2 : ℝ) ^ (4 * n) * ((n.factorial : ℝ) ^ 2)) /
            (((2 * n + 1).factorial : ℝ)))) /
          ((2 * n + 3 : ℝ) * (2 * n + 2 : ℝ)) :=
      eq_div_of_mul_eq hcoeff_ne (by linarith)
    rw [hval]
    have hfac23 : (((2 * (n + 1) + 1).factorial : ℝ)) =
        (2 * n + 3 : ℝ) * (2 * n + 2 : ℝ) * ((2 * n + 1).factorial : ℝ) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Nat.factorial_succ,
        show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
    have hfac_n1 : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have h1_ne : ((2 * n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2_ne : (2 * n + 3 : ℝ) ≠ 0 := by positivity
    have h3_ne : (2 * n + 2 : ℝ) ≠ 0 := by positivity
    rw [hfac23, hfac_n1, pow_succ (-1 : ℝ) n, show 4 * (n + 1) = 4 * n + 4 by omega, pow_add]
    field_simp [h1_ne, h2_ne, h3_ne]
    ring

/-- Alternating binomial-harmonic sum identity: for all `n : ℕ`,
`∑ k ∈ range (2 * n + 2), (-1)^k * H_k * ((2 * n + 1).choose k)^2 =
 (-1)^(n + 1) * 2^(4 * n) * (n!)^2 / (2 * n + 1)!`. -/
theorem sum_alternating_harmonic_choose_sq (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 2),
      (-1 : ℝ) ^ k * (harmonic k : ℝ) * ((Nat.choose (2 * n + 1) k : ℝ) ^ 2) =
      ((-1 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (4 * n) * ((n.factorial : ℝ) ^ 2)) /
        (((2 * n + 1).factorial : ℝ)) := by
  rw [sum_alternating_harmonic_eq_single_sum, ← oddAlternatingSum, oddAlternatingSum_eq,
    pow_succ (-1 : ℝ) n]
  ring

end AlternatingHarmonicSum

end Combinatorics
