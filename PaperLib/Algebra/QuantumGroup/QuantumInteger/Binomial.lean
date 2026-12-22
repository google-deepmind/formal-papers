/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial

import PaperLib.RingTheory.HabiroRing.Cyclotomic
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import TauCeti.QuantumGroups.QuantumInteger.Lucas

/-!
# Laurent Gaussian Structure, Coefficient Bounds, and Kummer Cyclotomic Carries

This module develops the structural and cyclotomic theory of symmetric Laurent Gaussian binomial
coefficients (`TauCeti.laurentQuantumBinomial`) and symmetric field-valued Gaussian binomial
coefficients (`TauCeti.quantumBinomial`): the exact monomial-shift bridge to the characteristic-free
asymmetric $q$-analogues (`QAnalogue`), coefficient positivity, palindromicity, checkerboard parity,
and support bounds in $\mathbb{Z}[T, T^{-1}]$, Kummer cyclotomic carry factorizations, and the
complete root-of-unity vanishing criterion over arbitrary fields and characteristic-zero fields.

## Main declarations

- `TauCeti.T_mul_laurentQuantumInteger_eq_toLaurent_polyQInt`,
  `TauCeti.T_mul_laurentQuantumFactorial_eq_toLaurent_polyQFactorial`,
  `TauCeti.T_mul_laurentQuantumBinomial_eq_toLaurent_polyQBinom`,
  `TauCeti.pow_mul_quantumBinomial_eq_qBinom`,
  `TauCeti.quantumInteger_natCast_eq_zpow_mul_qInt`,
  `TauCeti.quantumFactorial_eq_zpow_mul_qFactorial`: bridge between symmetric and asymmetric
  Gaussian $q$-analogues.
- `TauCeti.coeff_laurentQuantumBinomial_nonneg`, `TauCeti.coeff_laurentQuantumBinomial_neg`,
  `TauCeti.coeff_laurentQuantumBinomial_eq_zero_of_abs_gt`,
  `TauCeti.coeff_laurentQuantumBinomial_eq_zero_of_not_even`,
  `TauCeti.coeff_laurentQuantumBinomial_top`, `TauCeti.coeff_laurentQuantumBinomial_bot`,
  `TauCeti.laurentQuantumBinomial_eq_zero_iff`,
  `TauCeti.laurentEval_neg_one_laurentQuantumBinomial`: coefficient positivity, palindromicity,
  support bounds, checkerboard parity, extremal monicity, vanishing, and $v = -1$ specialization.
- `TauCeti.T_mul_laurentQuantumInteger_eq_prod_cyclotomic`,
  `TauCeti.T_mul_laurentQuantumFactorial_eq_prod_cyclotomic`,
  `TauCeti.T_mul_laurentQuantumBinomial_eq_prod_cyclotomic`,
  `TauCeti.quantumBinomial_eq_zero_iff_of_isPrimitiveRoot`,
  `TauCeti.quantumBinomial_eq_zero_iff_of_isPrimitiveRoot_charZero`: Kummer cyclotomic carry
  factorizations and complete root-of-unity vanishing criteria, with concrete complex witnesses
  `TauCeti.quantumBinomial_I_four_two` and `TauCeti.quantumBinomial_I_four_one`.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

/-! ### 1. Bridge between symmetric and asymmetric Gaussian $q$-analogues -/

section AsymmetricBridge

/-- Shifting `TauCeti.laurentQuantumInteger n` by $T^{n - 1}$ in $\mathbb{Z}[T, T^{-1}]$ yields the
Laurent embedding of `QAnalogue.polyQInt ℤ n` evaluated at $X^2$. -/
theorem T_mul_laurentQuantumInteger_eq_toLaurent_polyQInt (n : ℕ) :
    LaurentPolynomial.T ((n : ℤ) - 1) * laurentQuantumInteger n =
      ((QAnalogue.polyQInt ℤ n).comp (Polynomial.X ^ 2)).toLaurent := by
  rcases n with _ | n
  · simp [QAnalogue.polyQInt_zero]
  · apply mul_left_cancel₀ (T_sub_T_ne_zero (by decide : (2 : ℤ) ≠ 0))
    have hT : (T 2 - T 0 : ℤ[T;T⁻¹]) *
        (T (((n + 1 : ℕ) : ℤ) - 1) * laurentQuantumInteger (n + 1)) =
        T ((2 * (n + 1) : ℕ) : ℤ) - 1 := by
      have hsub := T_sub_T_neg_mul_laurentQuantumInteger (n + 1)
      have hfactor : (T 2 - T 0 : ℤ[T;T⁻¹]) * T (((n + 1 : ℕ) : ℤ) - 1) =
          T (n + 1) * (T 1 - T (-1)) := by
        simp only [sub_mul, mul_sub, ← T_add]
        congr 1 <;> congr 1 <;> push_cast <;> ring
      calc
        (T 2 - T 0 : ℤ[T;T⁻¹]) * (T (((n + 1 : ℕ) : ℤ) - 1) * laurentQuantumInteger (n + 1))
          = T (n + 1) * ((T 1 - T (-1)) * laurentQuantumInteger (n + 1)) := by
            rw [← mul_assoc, hfactor, mul_assoc]
        _ = T (n + 1) * (T (n + 1) - T (-(n + 1 : ℤ))) := by rw [hsub]
        _ = T ((2 * (n + 1) : ℕ) : ℤ) - 1 := by
            simp only [mul_sub, ← T_add]
            have h1 : ((n : ℤ) + 1) + ((n : ℤ) + 1) = ((2 * (n + 1) : ℕ) : ℤ) := by
              push_cast; ring
            have h2 : ((n : ℤ) + 1) + -((n : ℤ) + 1) = 0 := by ring
            rw [h1, h2, T_zero]
    have hP : (Polynomial.X ^ 2 - 1 : Polynomial ℤ) *
        ((QAnalogue.polyQInt ℤ (n + 1)).comp (Polynomial.X ^ 2)) =
        Polynomial.X ^ (2 * (n + 1)) - 1 := by
      have hcomp : (QAnalogue.polyQInt ℤ (n + 1)).comp (Polynomial.X ^ 2) =
          QAnalogue.qInt (Polynomial.X ^ 2 : Polynomial ℤ) (n + 1) := by
        rw [← QAnalogue.expand_polyQInt, Polynomial.expand_eq_comp_X_pow]
      rw [hcomp, mul_comm, QAnalogue.qInt_mul_sub_one, ← pow_mul]
    have hPL := congrArg Polynomial.toLaurent hP
    simp only [map_mul, map_sub, map_one, Polynomial.toLaurent_X_pow] at hPL
    rw [T_zero] at hT ⊢
    exact hT.trans hPL.symm

/-- Shifting `TauCeti.laurentQuantumFactorial n` by $T^{\binom{n}{2}}$ in $\mathbb{Z}[T, T^{-1}]$
yields the Laurent embedding of `QAnalogue.polyQFactorial ℤ n` evaluated at $X^2$. -/
theorem T_mul_laurentQuantumFactorial_eq_toLaurent_polyQFactorial (n : ℕ) :
    LaurentPolynomial.T (n.choose 2 : ℤ) * laurentQuantumFactorial n =
      ((QAnalogue.polyQFactorial ℤ n).comp (Polynomial.X ^ 2)).toLaurent := by
  induction n with
  | zero => simp [QAnalogue.polyQFactorial_zero]
  | succ n ih =>
    have hch : ((n + 1).choose 2 : ℤ) = (n.choose 2 : ℤ) + (((n + 1 : ℕ) : ℤ) - 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast
      ring
    rw [hch, T_add, laurentQuantumFactorial_succ, ← Nat.cast_add_one,
      show T (n.choose 2 : ℤ) * T (((n + 1 : ℕ) : ℤ) - 1) *
          (laurentQuantumFactorial n * laurentQuantumInteger ((n + 1 : ℕ) : ℤ)) =
        (T (n.choose 2 : ℤ) * laurentQuantumFactorial n) *
          (T (((n + 1 : ℕ) : ℤ) - 1) * laurentQuantumInteger ((n + 1 : ℕ) : ℤ)) by ring,
      ih, T_mul_laurentQuantumInteger_eq_toLaurent_polyQInt,
      QAnalogue.polyQFactorial_succ, Polynomial.mul_comp, map_mul]

/-- Shifting `TauCeti.laurentQuantumBinomial n k` by $T^{k(n - k)}$ in $\mathbb{Z}[T, T^{-1}]$
yields the Laurent embedding of `QAnalogue.polyQBinom ℤ n k` evaluated at $X^2$. -/
theorem T_mul_laurentQuantumBinomial_eq_toLaurent_polyQBinom (n k : ℕ) :
    LaurentPolynomial.T ((k * (n - k) : ℕ) : ℤ) * laurentQuantumBinomial n k =
      ((QAnalogue.polyQBinom ℤ n k).comp (Polynomial.X ^ 2)).toLaurent := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [QAnalogue.polyQBinom_zero_right]
    | succ k => simp [QAnalogue.polyQBinom_zero_left_succ]
  | succ n ih =>
    cases k with
    | zero => simp [QAnalogue.polyQBinom_zero_right]
    | succ k =>
      rcases lt_or_ge n k with hnk | hkn
      · have hlt : n + 1 < k + 1 := by omega
        rw [laurentQuantumBinomial_eq_zero_of_lt hlt, mul_zero,
          QAnalogue.polyQBinom_def, QAnalogue.qBinom_eq_zero_of_lt _ hlt,
          Polynomial.zero_comp, map_zero]
      · rw [laurentQuantumBinomial_succ_succ', mul_add, ← mul_assoc, ← mul_assoc, ← T_add, ← T_add]
        have he1 : (((k + 1) * (n + 1 - (k + 1)) : ℕ) : ℤ) + -((n : ℤ) - k) =
            ((k * (n - k) : ℕ) : ℤ) := by
          have hsub : n + 1 - (k + 1) = n - k := by omega
          rw [hsub, ← Nat.cast_sub hkn]
          push_cast
          ring
        rw [he1, ih k]
        rcases eq_or_lt_of_le hkn with rfl | hlt
        · rw [laurentQuantumBinomial_eq_zero_of_lt (Nat.lt_succ_self k), mul_zero, add_zero,
            QAnalogue.polyQBinom_succ_succ, QAnalogue.polyQBinom_def ℤ k (k + 1),
            QAnalogue.qBinom_eq_zero_of_lt _ (Nat.lt_succ_self k), mul_zero, zero_add]
        · have he2 : (((k + 1) * (n + 1 - (k + 1)) : ℕ) : ℤ) + ((k : ℤ) + 1) =
              ((2 * (k + 1) : ℕ) : ℤ) + (((k + 1) * (n - (k + 1)) : ℕ) : ℤ) := by
            have hsub1 : n + 1 - (k + 1) = n - k := by omega
            have hsub2 : n - k = n - (k + 1) + 1 := by omega
            rw [hsub1, hsub2]
            push_cast
            ring
          rw [he2, T_add, mul_assoc, ih (k + 1), QAnalogue.polyQBinom_succ_succ,
            Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
            ← pow_mul, map_add, map_mul, Polynomial.toLaurent_X_pow, add_comm]

/-- Over any semifield `K` and any nonzero parameter `q : K`, multiplying the symmetric Gaussian
binomial `quantumBinomial q n k` by $q^{k(n - k)}$ yields the asymmetric Gaussian binomial
`QAnalogue.qBinom (q ^ 2) n k`. -/
theorem pow_mul_quantumBinomial_eq_qBinom {K : Type*} [Semifield K] {q : K} (hq : q ≠ 0)
    (n k : ℕ) : q ^ (k * (n - k)) * quantumBinomial q n k = QAnalogue.qBinom (q ^ 2) n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases lt_or_ge n k with hnk | hkn
      · have hlt : n + 1 < k + 1 := by omega
        rw [quantumBinomial_eq_zero_of_lt q hlt, mul_zero,
          QAnalogue.qBinom_eq_zero_of_lt _ hlt]
      · rw [quantumBinomial_succ_succ, mul_add]
        have h1 : q ^ ((k + 1) * (n + 1 - (k + 1))) * (q ^ (n - k) * quantumBinomial q n k) =
            (q ^ 2) ^ (n - k) * (q ^ (k * (n - k)) * quantumBinomial q n k) := by
          have hsub : n + 1 - (k + 1) = n - k := by omega
          rw [hsub, ← mul_assoc, ← mul_assoc, ← pow_mul, ← pow_add, ← pow_add]
          congr 2
          ring
        rw [h1, ih k, QAnalogue.qBinom_succ_succ' (q ^ 2) n k, Nat.add_sub_add_right]
        rcases eq_or_lt_of_le hkn with rfl | hlt
        · simp
        · have h2 : q ^ ((k + 1) * (n - k)) * (q⁻¹ ^ (k + 1) * quantumBinomial q n (k + 1)) =
              q ^ ((k + 1) * (n - (k + 1))) * quantumBinomial q n (k + 1) := by
            have hsub : n - k = n - (k + 1) + 1 := by omega
            have hexp : (k + 1) * (n - k) = (k + 1) * (n - (k + 1)) + (k + 1) := by
              rw [hsub]; ring
            have hinv : q ^ (k + 1) * q⁻¹ ^ (k + 1) = 1 := by
              rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
            rw [hexp, pow_add, mul_assoc _ (q ^ (k + 1)), ← mul_assoc (q ^ (k + 1)), hinv, one_mul]
          rw [h2, ih (k + 1), add_comm]

/-- Over any field `K` and any `q : K` with `q - q⁻¹ ≠ 0`, the symmetric quantum integer
`quantumInteger q n` equals $q^{1 - n} \{n\}_{q^2}$. -/
theorem quantumInteger_natCast_eq_zpow_mul_qInt {K : Type*} [Field K] {q : K}
    (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    quantumInteger q n = q ^ (1 - (n : ℤ)) * QAnalogue.qInt (q ^ 2) n := by
  have hq0 := ne_zero_of_sub_inv_ne_zero hq
  rw [quantumInteger_natCast_eq_sum hq, QAnalogue.qInt_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hq0]
  congr 1
  push_cast
  ring

/-- Over any field `K` and any `q : K` with `q - q⁻¹ ≠ 0`, the symmetric quantum factorial
`quantumFactorial q n` equals $q^{-\binom{n}{2}} \{n\}_{q^2}!$. -/
theorem quantumFactorial_eq_zpow_mul_qFactorial {K : Type*} [Field K] {q : K}
    (hq : q - q⁻¹ ≠ 0) (n : ℕ) :
    quantumFactorial q n = q ^ (-(n.choose 2 : ℤ)) * QAnalogue.qFactorial (q ^ 2) n := by
  have hq0 := ne_zero_of_sub_inv_ne_zero hq
  induction n with
  | zero => simp
  | succ n ih =>
    have hch : -(((n + 1).choose 2 : ℕ) : ℤ) = -(n.choose 2 : ℤ) + (1 - ((n + 1 : ℕ) : ℤ)) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast
      ring
    rw [quantumFactorial_succ, ih, ← Nat.cast_add_one, quantumInteger_natCast_eq_zpow_mul_qInt hq,
      QAnalogue.qFactorial_succ, hch, zpow_add₀ hq0]
    ring

end AsymmetricBridge

/-! ### 2. Coefficient positivity, palindromicity, parity, bounds, and specializations -/

section LaurentCoefficients

private lemma coeff_toLaurent_nat {R : Type*} [Semiring R] (f : Polynomial R) (k : ℕ) :
    f.toLaurent.coeff (k : ℤ) = f.coeff k := by
  rw [← coeff_trunc, Polynomial.trunc_toLaurent]

/-- Every Laurent coefficient of `TauCeti.laurentQuantumBinomial n k` is nonnegative. -/
theorem coeff_laurentQuantumBinomial_nonneg (n k : ℕ) (m : ℤ) :
    0 ≤ (laurentQuantumBinomial n k).coeff m := by
  induction n generalizing k m with
  | zero =>
    cases k with
    | zero =>
      rw [laurentQuantumBinomial_zero_right, coeff_one]
      split_ifs <;> omega
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [laurentQuantumBinomial_zero_right, coeff_one]
      split_ifs <;> omega
    | succ k =>
      rw [laurentQuantumBinomial_succ_succ, AddMonoidAlgebra.coeff_add, add_apply,
        T_mul, T_mul, coeff_mul_T, coeff_mul_T]
      exact add_nonneg (ih k _) (ih (k + 1) _)

/-- The Laurent coefficients of `TauCeti.laurentQuantumBinomial n k` are palindromic under
exponent negation $m \mapsto -m$. -/
@[simp, grind =]
theorem coeff_laurentQuantumBinomial_neg (n k : ℕ) (m : ℤ) :
    (laurentQuantumBinomial n k).coeff (-m) = (laurentQuantumBinomial n k).coeff m := by
  rw [← invert_apply, invert_laurentQuantumBinomial]

private lemma coeff_laurentQuantumBinomial_eq_coeff_expand (n k : ℕ) (m : ℤ) :
    (laurentQuantumBinomial n k).coeff m =
      ((Polynomial.expand ℤ 2 (QAnalogue.polyQBinom ℤ n k)).toLaurent).coeff
        (m + ((k * (n - k) : ℕ) : ℤ)) := by
  have h := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff (m + ((k * (n - k) : ℕ) : ℤ)))
    (T_mul_laurentQuantumBinomial_eq_toLaurent_polyQBinom n k)
  rw [T_mul, coeff_mul_T, add_sub_cancel_right, ← Polynomial.expand_eq_comp_X_pow] at h
  exact h

/-- Support bound: the coefficient of $T^m$ in `TauCeti.laurentQuantumBinomial n k` vanishes
whenever $|m| > k(n - k)$. -/
theorem coeff_laurentQuantumBinomial_eq_zero_of_abs_gt {n k : ℕ} {m : ℤ}
    (h : ((k * (n - k) : ℕ) : ℤ) < |m|) :
    (laurentQuantumBinomial n k).coeff m = 0 := by
  rcases le_or_gt 0 m with hm | hm
  · rw [abs_of_nonneg hm] at h
    rw [← coeff_laurentQuantumBinomial_neg, coeff_laurentQuantumBinomial_eq_coeff_expand]
    exact (exists_toLaurent_eq_iff.mp ⟨_, rfl⟩) _ (by omega)
  · rw [abs_of_neg hm] at h
    rw [coeff_laurentQuantumBinomial_eq_coeff_expand]
    exact (exists_toLaurent_eq_iff.mp ⟨_, rfl⟩) _ (by omega)

/-- Checkerboard parity: the coefficient of $T^m$ in `TauCeti.laurentQuantumBinomial n k` vanishes
whenever $m + k(n - k)$ is not even. -/
theorem coeff_laurentQuantumBinomial_eq_zero_of_not_even {n k : ℕ} {m : ℤ}
    (h : ¬ Even (m + ((k * (n - k) : ℕ) : ℤ))) :
    (laurentQuantumBinomial n k).coeff m = 0 := by
  rw [coeff_laurentQuantumBinomial_eq_coeff_expand]
  rcases lt_or_ge (m + ((k * (n - k) : ℕ) : ℤ)) 0 with hneg | hnonneg
  · exact (exists_toLaurent_eq_iff.mp ⟨_, rfl⟩) _ hneg
  · obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hnonneg
    rw [hr, coeff_toLaurent_nat, Polynomial.coeff_expand (by decide : 0 < 2)]
    have hndvd : ¬ (2 ∣ r) := by
      rintro ⟨c, rfl⟩
      exact h ⟨(c : ℤ), by omega⟩
    rw [ite_eq_right hndvd]

private lemma coeff_zero_polyQBinom {n k : ℕ} (hk : k ≤ n) :
    (QAnalogue.polyQBinom ℤ n k).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, QAnalogue.eval_polyQBinom]
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [QAnalogue.qBinom_succ_succ, zero_pow (Nat.succ_ne_zero k), zero_mul, zero_add]
      exact ih (Nat.le_of_succ_le_succ hk)

/-- Lower extremal monicity: for $k \le n$, the coefficient of $T^{-k(n - k)}$ in
`TauCeti.laurentQuantumBinomial n k` equals `1`. -/
theorem coeff_laurentQuantumBinomial_bot {n k : ℕ} (hk : k ≤ n) :
    (laurentQuantumBinomial n k).coeff (-((k * (n - k) : ℕ) : ℤ)) = 1 := by
  rw [coeff_laurentQuantumBinomial_eq_coeff_expand, neg_add_cancel, ← Nat.cast_zero,
    coeff_toLaurent_nat, Polynomial.coeff_expand (by decide : 0 < 2)]
  simp only [dvd_zero, ↓reduceIte, Nat.zero_div]
  exact coeff_zero_polyQBinom hk

/-- Upper extremal monicity: for $k \le n$, the coefficient of $T^{k(n - k)}$ in
`TauCeti.laurentQuantumBinomial n k` equals `1`. -/
theorem coeff_laurentQuantumBinomial_top {n k : ℕ} (hk : k ≤ n) :
    (laurentQuantumBinomial n k).coeff ((k * (n - k) : ℕ) : ℤ) = 1 := by
  rw [← coeff_laurentQuantumBinomial_neg, coeff_laurentQuantumBinomial_bot hk]

/-- Exact vanishing characterization: `TauCeti.laurentQuantumBinomial n k = 0` in
$\mathbb{Z}[T, T^{-1}]$ if and only if $n < k$. -/
@[simp, grind =]
theorem laurentQuantumBinomial_eq_zero_iff {n k : ℕ} :
    laurentQuantumBinomial n k = 0 ↔ n < k := by
  refine ⟨fun h ↦ ?_, laurentQuantumBinomial_eq_zero_of_lt⟩
  by_contra! hle
  have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff ((k * (n - k) : ℕ) : ℤ)) h
  rw [coeff_laurentQuantumBinomial_top hle] at hc
  exact one_ne_zero hc

/-- Over any ring `R`, evaluating `TauCeti.laurentQuantumBinomial n k` at $-1 \in R^\times$ yields
$(-1)^{k(n - k)} \binom{n}{k}$. -/
@[simp, grind =]
theorem laurentEval_neg_one_laurentQuantumBinomial {R : Type*} [Ring R] (n k : ℕ) :
    laurentEval (-1 : Rˣ) (laurentQuantumBinomial n k) =
      (-1 : R) ^ (k * (n - k)) * (n.choose k : R) := by
  have hZ : laurentEval (-1 : ℤˣ) (laurentQuantumBinomial n k) =
      (-1 : ℤ) ^ (k * (n - k)) * (n.choose k : ℤ) := by
    have h := congrArg (laurentEval (-1 : ℤˣ))
      (T_mul_laurentQuantumBinomial_eq_toLaurent_polyQBinom n k)
    rw [map_mul, laurentEval_T, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one] at h
    have hR : laurentEval (-1 : ℤˣ)
        (((QAnalogue.polyQBinom ℤ n k).comp (Polynomial.X ^ 2)).toLaurent) =
        (n.choose k : ℤ) := by
      rw [laurentEval_eq_eval₂, eval₂_toLaurent, Algebra.algebraMap_self, Polynomial.eval₂_id,
        Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X, Units.val_neg,
        Units.val_one, neg_one_sq, QAnalogue.polyQBinom_eval_one]
    rw [hR] at h
    have hsq : (-1 : ℤ) ^ (k * (n - k)) * (-1 : ℤ) ^ (k * (n - k)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc
      laurentEval (-1 : ℤˣ) (laurentQuantumBinomial n k)
        = (-1 : ℤ) ^ (k * (n - k)) * ((-1 : ℤ) ^ (k * (n - k)) *
            laurentEval (-1 : ℤˣ) (laurentQuantumBinomial n k)) := by
          rw [← mul_assoc, hsq, one_mul]
      _ = (-1 : ℤ) ^ (k * (n - k)) * (n.choose k : ℤ) := by rw [h]
  have hcomp := comp_laurentEval (Int.castRingHom R).toIntAlgHom (-1 : ℤˣ)
  have happ : (Int.castRingHom R) (laurentEval (-1 : ℤˣ) (laurentQuantumBinomial n k)) =
      laurentEval (Units.map ((Int.castRingHom R).toIntAlgHom : ℤ →* R) (-1 : ℤˣ))
        (laurentQuantumBinomial n k) := DFunLike.congr_fun hcomp (laurentQuantumBinomial n k)
  have hu : Units.map ((Int.castRingHom R).toIntAlgHom : ℤ →* R) (-1 : ℤˣ) = (-1 : Rˣ) := by
    ext; simp
  rw [hu, hZ, map_mul, map_pow, map_neg, map_one, eq_intCast, Int.cast_natCast] at happ
  exact happ.symm

end LaurentCoefficients

/-! ### 3. Kummer cyclotomic factorizations and root-of-unity vanishing -/

section CyclotomicKummer

/-- Cyclotomic factorization of the shifted Laurent quantum integer: for $m \ge 1$,
$T^{m - 1} [m]_v = \prod_{d \mid 2m,\, d > 2} \Phi_d(T)$ in $\mathbb{Z}[T, T^{-1}]$. -/
theorem T_mul_laurentQuantumInteger_eq_prod_cyclotomic {m : ℕ} (hm : 1 ≤ m) :
    LaurentPolynomial.T ((m : ℤ) - 1) * laurentQuantumInteger m =
      ∏ d ∈ (Nat.divisors (2 * m)).filter (2 < ·),
        (Polynomial.cyclotomic d ℤ).toLaurent := by
  have hm2 : 0 < 2 * m := by omega
  have hpart : (2 * m).divisors =
      insert 1 (insert 2 ((2 * m).divisors.filter (2 < ·))) := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_filter, Nat.mem_divisors]
    refine ⟨fun ⟨hd, _⟩ ↦ ?_, ?_⟩
    · have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hm2
      rcases lt_or_ge 2 d with hgt | hle
      · exact Or.inr (Or.inr ⟨⟨hd, hm2.ne'⟩, hgt⟩)
      · interval_cases d
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | ⟨⟨hd, hne⟩, _⟩)
      · exact ⟨one_dvd _, hm2.ne'⟩
      · exact ⟨dvd_mul_right 2 m, hm2.ne'⟩
      · exact ⟨hd, hne⟩
  have h1 : (1 : ℕ) ∉ insert 2 ((2 * m).divisors.filter (2 < ·)) := by simp
  have h2 : (2 : ℕ) ∉ (2 * m).divisors.filter (2 < ·) := by simp
  have hpoly : (Polynomial.X ^ 2 - 1 : Polynomial ℤ) *
      ((QAnalogue.polyQInt ℤ m).comp (Polynomial.X ^ 2)) =
      (Polynomial.X ^ 2 - 1 : Polynomial ℤ) *
        ∏ d ∈ (2 * m).divisors.filter (2 < ·), Polynomial.cyclotomic d ℤ := by
    have hcomp : (QAnalogue.polyQInt ℤ m).comp (Polynomial.X ^ 2) =
        QAnalogue.qInt (Polynomial.X ^ 2 : Polynomial ℤ) m := by
      rw [← QAnalogue.expand_polyQInt, Polynomial.expand_eq_comp_X_pow]
    have hX : (Polynomial.X ^ (2 * m) - 1 : Polynomial ℤ) =
        ∏ d ∈ (2 * m).divisors, Polynomial.cyclotomic d ℤ :=
      (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm2 ℤ).symm
    rw [hpart, Finset.prod_insert h1, Finset.prod_insert h2,
      Polynomial.cyclotomic_one, Polynomial.cyclotomic_two, ← mul_assoc] at hX
    have h12 : (Polynomial.X - 1 : Polynomial ℤ) * (Polynomial.X + 1) = Polynomial.X ^ 2 - 1 := by
      ring
    rw [h12] at hX
    rw [hcomp, mul_comm, QAnalogue.qInt_mul_sub_one, ← pow_mul, hX]
  have hne : (Polynomial.X ^ 2 - 1 : Polynomial ℤ) ≠ 0 := by
    rw [← map_one (Polynomial.C : ℤ →+* Polynomial ℤ)]
    exact (Polynomial.monic_X_pow_sub_C (1 : ℤ) (by decide : 2 ≠ 0)).ne_zero
  have heq := mul_left_cancel₀ hne hpoly
  rw [T_mul_laurentQuantumInteger_eq_toLaurent_polyQInt, heq, map_prod]

private lemma dvd_two_mul_iff {d m : ℕ} (hd : 1 ≤ d) :
    d ∣ 2 * m ↔ (d / Nat.gcd d 2) ∣ m := by
  set g := Nat.gcd d 2
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left 2 hd
  have hgd : g ∣ d := Nat.gcd_dvd_left d 2
  have hg2 : g ∣ 2 := Nat.gcd_dvd_right d 2
  have hcop : Nat.Coprime (d / g) (2 / g) := Nat.coprime_div_gcd_div_gcd hgpos
  have hd_eq : (d / g) * g = d := Nat.div_mul_cancel hgd
  have h2_eq : (2 / g) * g = 2 := Nat.div_mul_cancel hg2
  constructor
  · intro h
    have h' : (d / g) * g ∣ ((2 / g) * m) * g := by
      rw [hd_eq, mul_right_comm, h2_eq]
      exact h
    exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right hgpos h')
  · rintro ⟨k, rfl⟩
    refine ⟨(2 / g) * k, ?_⟩
    calc
      2 * (d / g * k) = ((2 / g) * g) * (d / g * k) := by rw [h2_eq]
      _ = ((d / g) * g) * ((2 / g) * k) := by ring
      _ = d * (2 / g * k) := by rw [hd_eq]

private lemma prod_cyclotomic_Icc_extend {m N : ℕ} (hmN : m ≤ N) :
    ∏ d ∈ Finset.Icc 3 (2 * m),
      ((Polynomial.cyclotomic d ℤ).toLaurent) ^ (m / (d / Nat.gcd d 2)) =
    ∏ d ∈ Finset.Icc 3 (2 * N),
      ((Polynomial.cyclotomic d ℤ).toLaurent) ^ (m / (d / Nat.gcd d 2)) := by
  refine Finset.prod_subset (Finset.Icc_subset_Icc_right (by omega)) fun d hd hnot ↦ ?_
  rw [Finset.mem_Icc] at hd hnot
  have hgt2m : 2 * m < d := by omega
  have hg : Nat.gcd d 2 ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right d 2)
  have hgpos : 0 < Nat.gcd d 2 := Nat.gcd_pos_of_pos_left 2 (by omega)
  have hg_dvd : Nat.gcd d 2 ∣ d := Nat.gcd_dvd_left d 2
  have hgt : m < d / Nat.gcd d 2 := by
    have hd_eq : (d / Nat.gcd d 2) * Nat.gcd d 2 = d := Nat.div_mul_cancel hg_dvd
    interval_cases Nat.gcd d 2 <;> omega
  rw [Nat.div_eq_of_lt hgt, pow_zero]

/-- Cyclotomic factorization of the shifted Laurent quantum factorial:
$T^{\binom{n}{2}} [n]_v! = \prod_{d = 3}^{2n} \Phi_d(T)^{\lfloor n / (d / \gcd(d, 2)) \rfloor}$. -/
theorem T_mul_laurentQuantumFactorial_eq_prod_cyclotomic (n : ℕ) :
    LaurentPolynomial.T (n.choose 2 : ℤ) * laurentQuantumFactorial n =
      ∏ d ∈ Finset.Icc 3 (2 * n),
        ((Polynomial.cyclotomic d ℤ).toLaurent) ^ (n / (d / Nat.gcd d 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hch : ((n + 1).choose 2 : ℤ) = (n.choose 2 : ℤ) + (((n + 1 : ℕ) : ℤ) - 1) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      push_cast
      ring
    rw [hch, T_add, laurentQuantumFactorial_succ, ← Nat.cast_add_one,
      show T (n.choose 2 : ℤ) * T (((n + 1 : ℕ) : ℤ) - 1) *
          (laurentQuantumFactorial n * laurentQuantumInteger ((n + 1 : ℕ) : ℤ)) =
        (T (n.choose 2 : ℤ) * laurentQuantumFactorial n) *
          (T (((n + 1 : ℕ) : ℤ) - 1) * laurentQuantumInteger ((n + 1 : ℕ) : ℤ)) by ring,
      ih, T_mul_laurentQuantumInteger_eq_prod_cyclotomic (Nat.succ_pos n)]
    have hext := prod_cyclotomic_Icc_extend (Nat.le_succ n)
    have hdiv_set :
        (2 * (n + 1)).divisors.filter (2 < ·) =
          (Finset.Icc 3 (2 * (n + 1))).filter (fun d ↦ (d / Nat.gcd d 2) ∣ (n + 1)) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hd, _⟩, h2⟩
        have hd1 : 1 ≤ d := by omega
        exact ⟨⟨by omega, Nat.le_of_dvd (by omega) hd⟩, (dvd_two_mul_iff hd1).mp hd⟩
      · rintro ⟨⟨hd3, _⟩, hdvd⟩
        exact ⟨⟨(dvd_two_mul_iff (by omega)).mpr hdvd, by omega⟩, by omega⟩
    rw [hext, hdiv_set, Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    rw [Nat.succ_div]
    split_ifs
    · rw [pow_succ]
    · rw [add_zero, mul_one]

private lemma choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a * b + a.choose 2 + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.choose_succ_succ b 1, Nat.choose_one_right, ih]
    ring

private lemma kummer_floor_split {n k l : ℕ} (hk : k ≤ n) (hl : 0 < l) :
    n / l = (if n % l < k % l then 1 else 0) + (k / l + (n - k) / l) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hk_lt : k % l < l := Nat.mod_lt k hl
  have hm_lt : m % l < l := Nat.mod_lt m hl
  rw [Nat.add_sub_cancel_left, Nat.add_div hl, Nat.add_mod]
  by_cases h : l ≤ k % l + m % l
  · rw [ite_eq_left h, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega),
      ite_eq_left (by omega)]
    omega
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]
    omega

/-- Kummer carry cyclotomic factorization of the shifted Laurent Gaussian binomial: for $k \le n$,
$T^{k(n - k)} \begin{bmatrix} n \\ k \end{bmatrix}_v$ is the product of $\Phi_d(T)$ over
$3 \le d \le 2n$ such that $n \bmod \ell(d) < k \bmod \ell(d)$, where $\ell(d) = d / \gcd(d, 2)$. -/
theorem T_mul_laurentQuantumBinomial_eq_prod_cyclotomic {n k : ℕ} (hk : k ≤ n) :
    LaurentPolynomial.T ((k * (n - k) : ℕ) : ℤ) * laurentQuantumBinomial n k =
      ∏ d ∈ (Finset.Icc 3 (2 * n)).filter
          (fun d ↦ n % (d / Nat.gcd d 2) < k % (d / Nat.gcd d 2)),
        (Polynomial.cyclotomic d ℤ).toLaurent := by
  have hch : (n.choose 2 : ℤ) =
      ((k * (n - k) : ℕ) : ℤ) + (k.choose 2 : ℤ) + ((n - k).choose 2 : ℤ) := by
    have h := choose_two_add k (n - k)
    rw [Nat.add_sub_of_le hk] at h
    exact_mod_cast h
  have hfac := laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial hk
  have hmul : (T ((k * (n - k) : ℕ) : ℤ) * laurentQuantumBinomial n k) *
      ((T (k.choose 2 : ℤ) * laurentQuantumFactorial k) *
        (T ((n - k).choose 2 : ℤ) * laurentQuantumFactorial (n - k))) =
      T (n.choose 2 : ℤ) * laurentQuantumFactorial n := by
    calc
      _ = (T ((k * (n - k) : ℕ) : ℤ) * T (k.choose 2 : ℤ) * T ((n - k).choose 2 : ℤ)) *
          (laurentQuantumBinomial n k * laurentQuantumFactorial k *
            laurentQuantumFactorial (n - k)) := by ring
      _ = T (n.choose 2 : ℤ) * laurentQuantumFactorial n := by
        rw [← T_add, ← T_add, ← hch, hfac]
  have hfk : T (k.choose 2 : ℤ) * laurentQuantumFactorial k =
      ∏ d ∈ Finset.Icc 3 (2 * n),
        ((Polynomial.cyclotomic d ℤ).toLaurent) ^ (k / (d / Nat.gcd d 2)) :=
    (T_mul_laurentQuantumFactorial_eq_prod_cyclotomic k).trans (prod_cyclotomic_Icc_extend hk)
  have hfnk : T ((n - k).choose 2 : ℤ) * laurentQuantumFactorial (n - k) =
      ∏ d ∈ Finset.Icc 3 (2 * n),
        ((Polynomial.cyclotomic d ℤ).toLaurent) ^ ((n - k) / (d / Nat.gcd d 2)) :=
    (T_mul_laurentQuantumFactorial_eq_prod_cyclotomic (n - k)).trans
      (prod_cyclotomic_Icc_extend (Nat.sub_le n k))
  have hfn := T_mul_laurentQuantumFactorial_eq_prod_cyclotomic n
  have hden_ne : (T (k.choose 2 : ℤ) * laurentQuantumFactorial k) *
      (T ((n - k).choose 2 : ℤ) * laurentQuantumFactorial (n - k)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (isUnit_T _).ne_zero (laurentQuantumFactorial_ne_zero k))
      (mul_ne_zero (isUnit_T _).ne_zero (laurentQuantumFactorial_ne_zero (n - k)))
  apply mul_right_cancel₀ hden_ne
  rw [hmul, hfk, hfnk, hfn, ← Finset.prod_mul_distrib, Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d hd ↦ ?_
  have hd3 : 3 ≤ d := (Finset.mem_Icc.mp hd).1
  have hl_pos : 0 < d / Nat.gcd d 2 := by
    have hg : Nat.gcd d 2 ≤ 2 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right d 2)
    have hgpos : 0 < Nat.gcd d 2 := Nat.gcd_pos_of_pos_left 2 (by omega)
    interval_cases Nat.gcd d 2 <;> omega
  rw [← pow_add, kummer_floor_split hk hl_pos, pow_add]
  split_ifs
  · rw [pow_one]
  · rw [pow_zero, one_mul]

/-- Complete root-of-unity vanishing criterion over an arbitrary field `K`: if $q^2$ is a primitive
$l$-th root of unity with $l > 0$, then `quantumBinomial q n k = 0` if and only if
$n \bmod l < k \bmod l$ or $\binom{\lfloor n / l \rfloor}{\lfloor k / l \rfloor} = 0$ in `K`. -/
theorem quantumBinomial_eq_zero_iff_of_isPrimitiveRoot {K : Type*} [Field K] {q : K} {l : ℕ}
    (hq : IsPrimitiveRoot (q ^ 2) l) (hl : 0 < l) (n k : ℕ) :
    quantumBinomial q n k = 0 ↔ n % l < k % l ∨ ((n / l).choose (k / l) : K) = 0 := by
  have hq0 : q ≠ 0 := fun h ↦ by simpa [h, hl.ne'] using hq.pow_eq_one
  have hn_eq : (n / l) * l + n % l = n := Nat.div_add_mod' n l
  have hk_eq : (k / l) * l + k % l = k := Nat.div_add_mod' k l
  have hlucas := quantumBinomial_mul_add_mul_add hq (n / l) (k / l)
    (Nat.mod_lt n hl) (Nat.mod_lt k hl)
  rw [hn_eq, hk_eq] at hlucas
  rw [hlucas, mul_assoc, mul_eq_zero_iff_left (zpow_ne_zero _ hq0), mul_eq_zero]
  have hmod_zero : quantumBinomial q (n % l) (k % l) = 0 ↔ n % l < k % l := by
    refine ⟨fun h0 ↦ ?_, quantumBinomial_eq_zero_of_lt q⟩
    by_contra! hle
    have hfac_ne : quantumFactorial q (n % l) ≠ 0 :=
      (quantumFactorial_ne_zero_iff_lt hq hl).mpr (Nat.mod_lt n hl)
    have hprod := quantumBinomial_mul_quantumFactorial_mul_quantumFactorial q hle
    rw [h0, zero_mul, zero_mul] at hprod
    exact hfac_ne hprod.symm
  rw [hmod_zero]

/-- Complete root-of-unity vanishing criterion over a characteristic-zero field `K`: if $q^2$ is a
primitive $l$-th root of unity with $l > 0$, then `quantumBinomial q n k = 0` if and only if
$n < k$ or $n \bmod l < k \bmod l$. -/
theorem quantumBinomial_eq_zero_iff_of_isPrimitiveRoot_charZero {K : Type*} [Field K] [CharZero K]
    {q : K} {l : ℕ} (hq : IsPrimitiveRoot (q ^ 2) l) (hl : 0 < l) (n k : ℕ) :
    quantumBinomial q n k = 0 ↔ n < k ∨ n % l < k % l := by
  rw [quantumBinomial_eq_zero_iff_of_isPrimitiveRoot hq hl n k, Nat.cast_eq_zero,
    Nat.choose_eq_zero_iff]
  have hn_eq := (Nat.div_add_mod' n l).symm
  have hk_eq := (Nat.div_add_mod' k l).symm
  have hn_lt := Nat.mod_lt n hl
  have hk_lt := Nat.mod_lt k hl
  constructor
  · rintro (hmod | hdiv)
    · exact Or.inr hmod
    · left
      have h1 : (n / l + 1) * l ≤ (k / l) * l := Nat.mul_le_mul_right l hdiv
      rw [add_mul, one_mul] at h1
      omega
  · rintro (hlt | hmod)
    · rcases lt_or_ge (n / l) (k / l) with hdiv | hdiv
      · exact Or.inr hdiv
      · rcases eq_or_lt_of_le hdiv with h_eq | hgt
        · left
          rw [← h_eq] at hn_eq
          omega
        · exfalso
          have h1 : (k / l + 1) * l ≤ (n / l) * l := Nat.mul_le_mul_right l hgt
          rw [add_mul, one_mul] at h1
          omega
    · exact Or.inl hmod

/-- Concrete root-of-unity non-vanishing witness on $\mathbb{C}$: at $q = i$ ($q^2 = -1$ of
primitive order $2$), $\begin{bmatrix} 4 \\ 2 \end{bmatrix}_i = 2 \ne 0$. -/
theorem quantumBinomial_I_four_two : quantumBinomial Complex.I 4 2 = 2 := by
  have hq : IsPrimitiveRoot (Complex.I ^ 2) 2 := by
    simpa using IsPrimitiveRoot.neg_one (R := ℂ) 0 (by norm_num)
  have h := quantumBinomial_mul_add_mul_add hq 2 1 (n₀ := 0) (k₀ := 0) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Concrete root-of-unity vanishing witness on $\mathbb{C}$: at $q = i$ ($q^2 = -1$ of primitive
order $2$), $\begin{bmatrix} 4 \\ 1 \end{bmatrix}_i = 0$ since $4 \bmod 2 = 0 < 1 = 1 \bmod 2$. -/
theorem quantumBinomial_I_four_one : quantumBinomial Complex.I 4 1 = 0 := by
  have hq : IsPrimitiveRoot (Complex.I ^ 2) 2 := by
    simpa using IsPrimitiveRoot.neg_one (R := ℂ) 0 (by norm_num)
  exact (quantumBinomial_eq_zero_iff_of_isPrimitiveRoot_charZero hq (by decide) 4 1).mpr
    (Or.inr (by decide))

end CyclotomicKummer

end TauCeti
