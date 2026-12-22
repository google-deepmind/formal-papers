/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Toda's Modulus-Amplifying Polynomials

This module develops Toda's modulus-amplifying polynomials over `ℤ[X]`, including both the
optimal-degree Beigel–Tarui family `Q_t(X) = 1 - p_{2^{t-1}}(X)` of exact degree `2 ^ t - 1`, its
`(-1)`-preserving sign-conjugate `Q_t^-(X) = -Q_t(-X)`, and Toda's original iterative cubic and
quartic generators `P(X) = 3X^2 - 2X^3` and `T(X) = 4X^3 + 3X^4`, together with prime-`p`
Fermat amplification. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.ModulusAmplification.modAmpBase`: the Beigel–Tarui modulus-amplifying polynomial
  `1 - Polynomial.parityAmplifier ℓ ∈ ℤ[X]` of precision `ℓ`.
* `PaperLib.ModulusAmplification.todaQ`: Toda's optimal-degree modulus-amplifying polynomial
  `Q_t(X) = 1 - Polynomial.parityAmplifier (2 ^ (t - 1))`.
* `PaperLib.ModulusAmplification.todaQNeg`: the `(-1)`-preserving sign-conjugate
  `Q_t^-(X) = -Q_t(-X)`.
* `PaperLib.ModulusAmplification.todaStepPos`, `PaperLib.ModulusAmplification.todaIterPos`:
  Toda's cubic generator `3 * X ^ 2 - 2 * X ^ 3` and its `(t - 1)`-fold iterate.
* `PaperLib.ModulusAmplification.todaStepNeg`, `PaperLib.ModulusAmplification.todaIterNeg`:
  Toda's quartic generator `4 * X ^ 3 + 3 * X ^ 4` and its `(t - 1)`-fold iterate.

## Main results

* `PaperLib.ModulusAmplification.natDegree_todaQ`,
  `PaperLib.ModulusAmplification.leadingCoeff_todaQ`: exact degree `2 ^ t - 1` and leading
  coefficient of `todaQ t` for `t ≥ 1`.
* `PaperLib.ModulusAmplification.todaQ_eval_modEq_zero`,
  `PaperLib.ModulusAmplification.todaQ_eval_modEq_one`: congruence amplification from `m` to
  `m ^ (2 ^ (t - 1))`.
* `PaperLib.ModulusAmplification.natDegree_todaQNeg`,
  `PaperLib.ModulusAmplification.todaQNeg_eval_modEq_zero`,
  `PaperLib.ModulusAmplification.todaQNeg_eval_modEq_neg_one`: exact degree and `{0, -1}`
  congruence amplification for `todaQNeg t`.
* `PaperLib.ModulusAmplification.todaStepPos_dvd`,
  `PaperLib.ModulusAmplification.natDegree_todaIterPos`,
  `PaperLib.ModulusAmplification.todaIterPos_eval_modEq_zero`,
  `PaperLib.ModulusAmplification.todaIterPos_eval_modEq_one`: divisibility, degree `3 ^ (t - 1)`,
  and congruence amplification for `todaIterPos t`.
* `PaperLib.ModulusAmplification.todaStepNeg_dvd`,
  `PaperLib.ModulusAmplification.natDegree_todaIterNeg`,
  `PaperLib.ModulusAmplification.todaIterNeg_eval_modEq_zero`,
  `PaperLib.ModulusAmplification.todaIterNeg_eval_modEq_neg_one`: divisibility, degree
  `4 ^ (t - 1)`, and congruence amplification for `todaIterNeg t`.
* `PaperLib.ModulusAmplification.todaQ_eval_pow_pred_modEq`,
  `PaperLib.ModulusAmplification.todaIterPos_eval_pow_pred_modEq`,
  `PaperLib.ModulusAmplification.todaQNeg_eval_neg_pow_pred_modEq`,
  `PaperLib.ModulusAmplification.todaIterNeg_eval_neg_pow_pred_modEq`: prime-`p` Fermat
  amplification modulo `p ^ (2 ^ (t - 1))`.

## References

* S. Toda, *PP is as hard as the polynomial-time hierarchy*, SIAM J. Comput. 20 (1991), no. 5,
  865–877, doi:10.1137/0220053, Zbl 0733.68034.
* R. Beigel and J. Tarui, *On ACC*, Comput. Complexity 4 (1994), 350–366,
  doi:10.1007/BF01263423.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, Section 17.4, ISBN 978-0-521-42426-4, doi:10.1017/CBO9780511804090, Zbl 1193.68112.
-/

public noncomputable section

namespace PaperLib.ModulusAmplification

open Polynomial

section OptimalDegree

/-- Truncated negative-binomial series `∑_{j < n} C(k + j, j) X^j ∈ ℤ[X]`. -/
def paritySeriesAux (k n : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range n, (Nat.choose (k + j) j : ℤ[X]) * X ^ j

/-- The Beigel–Tarui kernel polynomial `∑_{j < ℓ} C(ℓ - 1 + j, j) X^j ∈ ℤ[X]`. -/
def parityKernel (ℓ : ℕ) : ℤ[X] :=
  paritySeriesAux (ℓ - 1) ℓ

/-- The Beigel–Tarui parity-amplifying polynomial `(1 - X) ^ ℓ * parityKernel ℓ ∈ ℤ[X]`. -/
def parityAmplifier (ℓ : ℕ) : ℤ[X] :=
  (1 - X) ^ ℓ * parityKernel ℓ

private theorem natDegree_parityKernel_le (ℓ : ℕ) : (parityKernel ℓ).natDegree ≤ ℓ - 1 := by
  rw [parityKernel, paritySeriesAux]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  rw [Finset.mem_range] at hj
  refine (natDegree_mul_le).trans ?_
  have h1 : ((Nat.choose (ℓ - 1 + j) j : ℤ[X])).natDegree = 0 := by
    rw [← C_eq_natCast, natDegree_C]
  rw [h1, zero_add, natDegree_X_pow]
  omega

private theorem parityAmplifier_zero : parityAmplifier 0 = 0 := by
  simp [parityAmplifier, parityKernel, paritySeriesAux]

private theorem parityAmplifier_one : parityAmplifier 1 = 1 - X := by
  simp [parityAmplifier, parityKernel, paritySeriesAux]

private theorem parityAmplifier_two : parityAmplifier 2 = 1 - 3 * X ^ 2 + 2 * X ^ 3 := by
  simp only [parityAmplifier, parityKernel, paritySeriesAux, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]
  norm_num
  ring

private theorem one_sub_X_mul_paritySeriesAux (a b : ℕ) (hb : 1 ≤ b) :
    (1 - X) * paritySeriesAux (a + 1) b =
      paritySeriesAux a b - (Nat.choose (a + b) (b - 1) : ℤ[X]) * X ^ b := by
  induction b, hb using Nat.le_induction with
  | base =>
    simp only [paritySeriesAux, Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, mul_one, Nat.sub_self, pow_one]
    ring
  | succ k hk ih =>
    have hstep (m : ℕ) : paritySeriesAux m (k + 1) =
        paritySeriesAux m k + (Nat.choose (m + k) k : ℤ[X]) * X ^ k :=
      Finset.sum_range_succ _ k
    rw [hstep (a + 1), hstep a, mul_add, ih]
    have hchoose : (Nat.choose (a + 1 + k) k : ℤ[X]) =
        (Nat.choose (a + k) (k - 1) : ℤ[X]) + (Nat.choose (a + k) k : ℤ[X]) := by
      have hk1 : a + 1 + k = (a + k) + 1 := by omega
      have hsub : k = (k - 1) + 1 := by omega
      have hnat : Nat.choose (a + 1 + k) k =
          Nat.choose (a + k) (k - 1) + Nat.choose (a + k) k := by
        rw [hk1]; conv_lhs => rw [hsub]
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hsub]
      exact_mod_cast hnat
    have hpow : (X : ℤ[X]) * (X : ℤ[X]) ^ k = (X : ℤ[X]) ^ (k + 1) := by rw [pow_succ']
    have hsubk : k + 1 - 1 = k := by omega
    rw [hsubk]
    calc paritySeriesAux a k - (Nat.choose (a + k) (k - 1) : ℤ[X]) * X ^ k +
            (1 - X) * ((Nat.choose (a + 1 + k) k : ℤ[X]) * X ^ k)
        = paritySeriesAux a k +
            ((Nat.choose (a + 1 + k) k : ℤ[X]) - (Nat.choose (a + k) (k - 1) : ℤ[X])) * X ^ k -
            (Nat.choose (a + 1 + k) k : ℤ[X]) * (X * X ^ k) := by ring
      _ = paritySeriesAux a k + (Nat.choose (a + k) k : ℤ[X]) * X ^ k -
            (Nat.choose (a + (k + 1)) k : ℤ[X]) * X ^ (k + 1) := by
          rw [hpow, show a + (k + 1) = a + 1 + k by omega, hchoose]; ring

private theorem X_pow_dvd_one_sub_mul_paritySeriesAux (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    X ^ b ∣ 1 - (1 - X) ^ a * paritySeriesAux (a - 1) b := by
  induction a, ha using Nat.le_induction with
  | base =>
    have hgeom : (1 - X) * paritySeriesAux 0 b = 1 - X ^ b := by
      induction b with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp [paritySeriesAux]
        | succ m =>
          rw [paritySeriesAux, Finset.sum_range_succ, ← paritySeriesAux, mul_add, ih (by omega)]
          simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul]
          ring
    rw [Nat.sub_self, pow_one, hgeom, sub_sub_cancel]
  | succ k hk ih =>
    have hsub1 : k + 1 - 1 = (k - 1) + 1 := by omega
    have heq : 1 - (1 - X) ^ (k + 1) * paritySeriesAux (k + 1 - 1) b =
        (1 - (1 - X) ^ k * paritySeriesAux (k - 1) b) +
          (1 - X) ^ k * ((Nat.choose (k - 1 + b) (b - 1) : ℤ[X]) * X ^ b) := by
      rw [hsub1, pow_succ, mul_assoc, one_sub_X_mul_paritySeriesAux (k - 1) b hb]
      ring
    rw [heq]
    exact dvd_add ih (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

private theorem X_pow_dvd_one_sub_parityAmplifier {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    X ^ ℓ ∣ 1 - parityAmplifier ℓ :=
  X_pow_dvd_one_sub_mul_paritySeriesAux ℓ ℓ hℓ hℓ

private theorem one_sub_X_pow_dvd_parityAmplifier (ℓ : ℕ) :
    (1 - X : ℤ[X]) ^ ℓ ∣ parityAmplifier ℓ :=
  dvd_mul_right _ _

private theorem parityAmplifier_eval_modEq_one_of_dvd (ℓ : ℕ) {m x : ℤ} (h : m ∣ x) :
    (parityAmplifier ℓ).eval x ≡ 1 [ZMOD m ^ ℓ] := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [Int.ModEq]
  · obtain ⟨q, hq⟩ := X_pow_dvd_one_sub_parityAmplifier hℓ
    have hev := congrArg (Polynomial.eval x) hq
    simp only [eval_sub, eval_one, eval_mul, eval_pow, eval_X] at hev
    have hdvd : m ^ ℓ ∣ 1 - (parityAmplifier ℓ).eval x := by
      rw [hev]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h ℓ) _
    exact Int.modEq_iff_dvd.mpr hdvd

private theorem parityAmplifier_eval_modEq_zero_of_dvd_sub_one (ℓ : ℕ) {m x : ℤ}
    (h : m ∣ x - 1) : (parityAmplifier ℓ).eval x ≡ 0 [ZMOD m ^ ℓ] := by
  obtain ⟨q, hq⟩ := one_sub_X_pow_dvd_parityAmplifier ℓ
  have hev := congrArg (Polynomial.eval x) hq
  simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X] at hev
  have h1x : m ∣ 1 - x := by
    have hneg : m ∣ -(x - 1) := dvd_neg.mpr h
    simpa [neg_sub] using hneg
  have hdvd : m ^ ℓ ∣ (parityAmplifier ℓ).eval x := by
    rw [hev]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h1x ℓ) _
  exact Int.modEq_zero_iff_dvd.mpr hdvd

private theorem natDegree_one_sub_X : (1 - X : ℤ[X]).natDegree = 1 := by
  rw [natDegree_sub_eq_right_of_natDegree_lt (by simp), natDegree_X]

private theorem leadingCoeff_one_sub_X : (1 - X : ℤ[X]).leadingCoeff = -1 := by
  rw [leadingCoeff, natDegree_one_sub_X, coeff_sub, coeff_one, coeff_X]
  norm_num

private theorem one_sub_X_pow_ne_zero (ℓ : ℕ) : (1 - X : ℤ[X]) ^ ℓ ≠ 0 := by
  intro h
  have h1 : ((1 - X : ℤ[X]) ^ ℓ).leadingCoeff = 0 := by rw [h, leadingCoeff_zero]
  rw [leadingCoeff_pow, leadingCoeff_one_sub_X] at h1
  exact pow_ne_zero ℓ (by decide) h1

private theorem natDegree_parityKernel {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (parityKernel ℓ).natDegree = ℓ - 1 := by
  refine le_antisymm (natDegree_parityKernel_le ℓ) (le_natDegree_of_ne_zero ?_)
  rw [parityKernel, paritySeriesAux, finsetSum_coeff]
  have hmem : ℓ - 1 ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
  have hsum :
      (∑ j ∈ Finset.range ℓ, ((Nat.choose (ℓ - 1 + j) j : ℤ[X]) * X ^ j).coeff (ℓ - 1)) =
        (Nat.choose (ℓ - 1 + (ℓ - 1)) (ℓ - 1) : ℤ) := by
    rw [Finset.sum_eq_single (ℓ - 1)]
    · rw [← C_eq_natCast, coeff_C_mul_X_pow]
      simp
    · intro j _ hj
      rw [← C_eq_natCast, coeff_C_mul_X_pow, ite_eq_right (fun h ↦ absurd h.symm hj)]
    · intro habs
      exact absurd hmem habs
  rw [hsum]
  exact_mod_cast (Nat.choose_pos (by omega)).ne'

private theorem leadingCoeff_parityKernel {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (parityKernel ℓ).leadingCoeff = (Nat.choose (2 * ℓ - 2) (ℓ - 1) : ℤ) := by
  rw [leadingCoeff, natDegree_parityKernel hℓ, parityKernel, paritySeriesAux, finsetSum_coeff]
  have hmem : ℓ - 1 ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (ℓ - 1)]
  · rw [← C_eq_natCast, coeff_C_mul_X_pow, show ℓ - 1 + (ℓ - 1) = 2 * ℓ - 2 by omega]
    simp
  · intro j _ hj
    rw [← C_eq_natCast, coeff_C_mul_X_pow, ite_eq_right (fun h ↦ absurd h.symm hj)]
  · intro habs
    exact absurd hmem habs

private theorem parityKernel_ne_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : parityKernel ℓ ≠ 0 := by
  intro h
  have h0 : (parityKernel ℓ).leadingCoeff = 0 := by rw [h, leadingCoeff_zero]
  rw [leadingCoeff_parityKernel hℓ] at h0
  exact (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') h0

private theorem natDegree_parityAmplifier {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (parityAmplifier ℓ).natDegree = 2 * ℓ - 1 := by
  rw [parityAmplifier, natDegree_mul (one_sub_X_pow_ne_zero ℓ) (parityKernel_ne_zero hℓ),
    natDegree_pow, natDegree_one_sub_X, mul_one, natDegree_parityKernel hℓ]
  omega

private theorem leadingCoeff_parityAmplifier {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (parityAmplifier ℓ).leadingCoeff = (-1) ^ ℓ * (Nat.choose (2 * ℓ - 2) (ℓ - 1) : ℤ) := by
  rw [parityAmplifier, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_one_sub_X,
    leadingCoeff_parityKernel hℓ]

/-- The Beigel–Tarui optimal-degree modulus-amplifying polynomial
`P_ℓ(X) = 1 - parityAmplifier ℓ ∈ ℤ[X]` of precision `ℓ`. -/
def modAmpBase (ℓ : ℕ) : ℤ[X] :=
  1 - parityAmplifier ℓ

/-- Explicit unfolding of `modAmpBase ℓ` as `1 - parityAmplifier ℓ`. -/
theorem modAmpBase_def (ℓ : ℕ) : modAmpBase ℓ = 1 - parityAmplifier ℓ := by
  rfl

/-- At precision `0`, `modAmpBase 0 = 1`. -/
@[simp]
theorem modAmpBase_zero : modAmpBase 0 = 1 := by
  simp only [modAmpBase, parityAmplifier_zero, sub_zero]

/-- At precision `1`, `modAmpBase 1 = X`. -/
theorem modAmpBase_one : modAmpBase 1 = X := by
  rw [modAmpBase, parityAmplifier_one]
  ring

/-- At precision `2`, `modAmpBase 2 = 3 * X ^ 2 - 2 * X ^ 3`. -/
theorem modAmpBase_two : modAmpBase 2 = 3 * X ^ 2 - 2 * X ^ 3 := by
  rw [modAmpBase, parityAmplifier_two]
  ring

/-- For `ℓ ≥ 1`, `X ^ ℓ` divides `modAmpBase ℓ` in `ℤ[X]`. -/
theorem X_pow_dvd_modAmpBase {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : X ^ ℓ ∣ modAmpBase ℓ := by
  rw [modAmpBase]
  exact X_pow_dvd_one_sub_parityAmplifier hℓ

/-- For all `ℓ : ℕ`, `(1 - X) ^ ℓ` divides `1 - modAmpBase ℓ` in `ℤ[X]`. -/
theorem one_sub_X_pow_dvd_one_sub_modAmpBase (ℓ : ℕ) :
    (1 - X : ℤ[X]) ^ ℓ ∣ 1 - modAmpBase ℓ := by
  rw [modAmpBase, sub_sub_cancel]
  exact one_sub_X_pow_dvd_parityAmplifier ℓ

/-- For `ℓ ≥ 1`, `modAmpBase ℓ` has exact degree `2 * ℓ - 1`. -/
theorem natDegree_modAmpBase {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (modAmpBase ℓ).natDegree = 2 * ℓ - 1 := by
  rcases eq_or_lt_of_le hℓ with rfl | hlt
  · rw [modAmpBase_one, natDegree_X]
  · rw [modAmpBase, natDegree_sub_eq_right_of_natDegree_lt, natDegree_parityAmplifier hℓ]
    rw [natDegree_one, natDegree_parityAmplifier hℓ]
    omega

/-- For `ℓ ≥ 1`, the leading coefficient of `modAmpBase ℓ` is
`(-1) ^ (ℓ + 1) * Nat.choose (2 * ℓ - 2) (ℓ - 1)`. -/
theorem leadingCoeff_modAmpBase {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (modAmpBase ℓ).leadingCoeff =
      (-1) ^ (ℓ + 1) * (Nat.choose (2 * ℓ - 2) (ℓ - 1) : ℤ) := by
  rcases eq_or_lt_of_le hℓ with rfl | hlt
  · simp [modAmpBase_one]
  · rw [leadingCoeff, natDegree_modAmpBase hℓ, modAmpBase, coeff_sub, coeff_one]
    have hpos : 2 * ℓ - 1 ≠ 0 := by omega
    rw [ite_eq_right (fun h ↦ absurd h hpos), zero_sub, ← natDegree_parityAmplifier hℓ,
      ← leadingCoeff, leadingCoeff_parityAmplifier hℓ, pow_succ']
    ring

/-- If `x ≡ 0 [ZMOD m]`, then `(modAmpBase ℓ).eval x ≡ 0 [ZMOD m ^ ℓ]`. -/
theorem modAmpBase_eval_modEq_zero (ℓ : ℕ) {m x : ℤ} (hx : x ≡ 0 [ZMOD m]) :
    (modAmpBase ℓ).eval x ≡ 0 [ZMOD m ^ ℓ] := by
  have hdvd : m ∣ x := by
    have h := Int.modEq_iff_dvd.1 hx
    simpa using h
  have h1 := parityAmplifier_eval_modEq_one_of_dvd ℓ hdvd
  rw [modAmpBase, eval_sub, eval_one]
  simpa using Int.ModEq.sub_left 1 h1

/-- If `x ≡ 1 [ZMOD m]`, then `(modAmpBase ℓ).eval x ≡ 1 [ZMOD m ^ ℓ]`. -/
theorem modAmpBase_eval_modEq_one (ℓ : ℕ) {m x : ℤ} (hx : x ≡ 1 [ZMOD m]) :
    (modAmpBase ℓ).eval x ≡ 1 [ZMOD m ^ ℓ] := by
  have hdvd : m ∣ x - 1 := by
    have h := Int.modEq_iff_dvd.1 hx.symm
    exact h
  have h0 := parityAmplifier_eval_modEq_zero_of_dvd_sub_one ℓ hdvd
  rw [modAmpBase, eval_sub, eval_one]
  simpa using Int.ModEq.sub_left 1 h0

/-- Toda's optimal-degree modulus-amplifying polynomial
`Q_t(X) = 1 - Polynomial.parityAmplifier (2 ^ (t - 1)) ∈ ℤ[X]`. -/
def todaQ (t : ℕ) : ℤ[X] :=
  1 - parityAmplifier (2 ^ (t - 1))

/-- Explicit unfolding of `todaQ t` as `1 - parityAmplifier (2 ^ (t - 1))`. -/
theorem todaQ_def (t : ℕ) : todaQ t = 1 - parityAmplifier (2 ^ (t - 1)) := by
  rfl

/-- `todaQ t` equals `modAmpBase (2 ^ (t - 1))`. -/
theorem todaQ_eq_modAmpBase (t : ℕ) : todaQ t = modAmpBase (2 ^ (t - 1)) := by
  rfl

/-- At `t = 1`, `todaQ 1 = X`. -/
theorem todaQ_one : todaQ 1 = X := by
  rw [todaQ_eq_modAmpBase, Nat.sub_self, pow_zero, modAmpBase_one]

/-- At `t = 2`, `todaQ 2 = 3 * X ^ 2 - 2 * X ^ 3`. -/
theorem todaQ_two : todaQ 2 = 3 * X ^ 2 - 2 * X ^ 3 := by
  rw [todaQ_eq_modAmpBase, show 2 - 1 = 1 by rfl, pow_one, modAmpBase_two]

/-- For all `t : ℕ`, `X ^ (2 ^ (t - 1))` divides `todaQ t` in `ℤ[X]`. -/
theorem X_pow_dvd_todaQ (t : ℕ) : X ^ (2 ^ (t - 1)) ∣ todaQ t :=
  X_pow_dvd_modAmpBase (Nat.one_le_pow _ _ (by decide))

/-- For all `t : ℕ`, `(1 - X) ^ (2 ^ (t - 1))` divides `1 - todaQ t` in `ℤ[X]`. -/
theorem one_sub_X_pow_dvd_one_sub_todaQ (t : ℕ) :
    (1 - X : ℤ[X]) ^ (2 ^ (t - 1)) ∣ 1 - todaQ t :=
  one_sub_X_pow_dvd_one_sub_modAmpBase (2 ^ (t - 1))

/-- For `t ≥ 1`, `todaQ t` has exact degree `2 ^ t - 1`. -/
theorem natDegree_todaQ {t : ℕ} (ht : 1 ≤ t) : (todaQ t).natDegree = 2 ^ t - 1 := by
  rw [todaQ_eq_modAmpBase, natDegree_modAmpBase (Nat.one_le_pow _ _ (by decide)),
    ← pow_succ', Nat.sub_add_cancel ht]

/-- For `t ≥ 1`, the leading coefficient of `todaQ t` is
`(-1) ^ (2 ^ (t - 1) + 1) * Nat.choose (2 ^ t - 2) (2 ^ (t - 1) - 1)`. -/
theorem leadingCoeff_todaQ {t : ℕ} (ht : 1 ≤ t) :
    (todaQ t).leadingCoeff =
      (-1) ^ (2 ^ (t - 1) + 1) * (Nat.choose (2 ^ t - 2) (2 ^ (t - 1) - 1) : ℤ) := by
  rw [todaQ_eq_modAmpBase, leadingCoeff_modAmpBase (Nat.one_le_pow _ _ (by decide)),
    ← pow_succ', Nat.sub_add_cancel ht]

/-- If `x ≡ 0 [ZMOD m]`, then `(todaQ t).eval x ≡ 0 [ZMOD m ^ (2 ^ (t - 1))]`. -/
theorem todaQ_eval_modEq_zero (t : ℕ) {m x : ℤ} (hx : x ≡ 0 [ZMOD m]) :
    (todaQ t).eval x ≡ 0 [ZMOD m ^ (2 ^ (t - 1))] :=
  modAmpBase_eval_modEq_zero (2 ^ (t - 1)) hx

/-- If `x ≡ 1 [ZMOD m]`, then `(todaQ t).eval x ≡ 1 [ZMOD m ^ (2 ^ (t - 1))]`. -/
theorem todaQ_eval_modEq_one (t : ℕ) {m x : ℤ} (hx : x ≡ 1 [ZMOD m]) :
    (todaQ t).eval x ≡ 1 [ZMOD m ^ (2 ^ (t - 1))] :=
  modAmpBase_eval_modEq_one (2 ^ (t - 1)) hx

/-- Sign-conjugate `(-1)`-preserving variant `Q_t^-(X) = -Q_t(-X)` of `todaQ t`. -/
def todaQNeg (t : ℕ) : ℤ[X] :=
  -(todaQ t).comp (-X)

/-- Explicit unfolding of `todaQNeg t` as `-(todaQ t).comp (-X)`. -/
theorem todaQNeg_def (t : ℕ) : todaQNeg t = -(todaQ t).comp (-X) := by
  rfl

/-- Evaluating `todaQNeg t` at `x` gives `-((todaQ t).eval (-x))`. -/
theorem todaQNeg_eval (t : ℕ) (x : ℤ) : (todaQNeg t).eval x = -((todaQ t).eval (-x)) := by
  simp only [todaQNeg, eval_neg, eval_comp, eval_X]

/-- At `t = 1`, `todaQNeg 1 = X`. -/
theorem todaQNeg_one : todaQNeg 1 = X := by
  rw [todaQNeg, todaQ_one, X_comp, neg_neg]

/-- At `t = 2`, `todaQNeg 2 = -3 * X ^ 2 - 2 * X ^ 3`. -/
theorem todaQNeg_two : todaQNeg 2 = -3 * X ^ 2 - 2 * X ^ 3 := by
  rw [todaQNeg, todaQ_two]
  simp only [sub_comp, mul_comp, ofNat_comp, pow_comp, X_comp]
  ring

/-- For `t ≥ 1`, `todaQNeg t` has exact degree `2 ^ t - 1`. -/
theorem natDegree_todaQNeg {t : ℕ} (ht : 1 ≤ t) : (todaQNeg t).natDegree = 2 ^ t - 1 := by
  rw [todaQNeg, natDegree_neg, natDegree_comp, natDegree_neg, natDegree_X, mul_one,
    natDegree_todaQ ht]

/-- For `t ≥ 1`, `todaQNeg t` has the same leading coefficient as `todaQ t`. -/
theorem leadingCoeff_todaQNeg {t : ℕ} (ht : 1 ≤ t) :
    (todaQNeg t).leadingCoeff = (todaQ t).leadingCoeff := by
  have hdeg : (-X : ℤ[X]).natDegree ≠ 0 := by simp
  have hlc : (-X : ℤ[X]).leadingCoeff = -1 := by simp
  have hodd : Odd (todaQ t).natDegree := by
    rw [natDegree_todaQ ht]
    have hpow : (2 : ℕ) ≤ 2 ^ t := by
      calc
        (2 : ℕ) = (2 : ℕ) ^ 1 := (pow_one (2 : ℕ)).symm
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
    have heven : Even (2 ^ t) := by
      rw [← Nat.sub_add_cancel ht, pow_succ']
      exact even_two_mul _
    obtain ⟨k, hk⟩ := heven
    refine ⟨k - 1, ?_⟩
    omega
  rw [todaQNeg, leadingCoeff_neg, leadingCoeff_comp hdeg, hlc, hodd.neg_one_pow]
  ring

/-- If `x ≡ 0 [ZMOD m]`, then `(todaQNeg t).eval x ≡ 0 [ZMOD m ^ (2 ^ (t - 1))]`. -/
theorem todaQNeg_eval_modEq_zero (t : ℕ) {m x : ℤ} (hx : x ≡ 0 [ZMOD m]) :
    (todaQNeg t).eval x ≡ 0 [ZMOD m ^ (2 ^ (t - 1))] := by
  rw [todaQNeg_eval]
  simpa only [neg_zero] using (todaQ_eval_modEq_zero t hx.neg).neg

/-- If `x ≡ -1 [ZMOD m]`, then `(todaQNeg t).eval x ≡ -1 [ZMOD m ^ (2 ^ (t - 1))]`. -/
theorem todaQNeg_eval_modEq_neg_one (t : ℕ) {m x : ℤ} (hx : x ≡ -1 [ZMOD m]) :
    (todaQNeg t).eval x ≡ -1 [ZMOD m ^ (2 ^ (t - 1))] := by
  rw [todaQNeg_eval]
  have hneg : -x ≡ 1 [ZMOD m] := by simpa only [neg_neg] using hx.neg
  exact (todaQ_eval_modEq_one t hneg).neg

end OptimalDegree

section IterativeGenerators

/-- Toda's cubic step polynomial `P(X) = 3 * X ^ 2 - 2 * X ^ 3` in `ℤ[X]`. -/
def todaStepPos : ℤ[X] :=
  3 * X ^ 2 - 2 * X ^ 3

/-- Explicit unfolding of `todaStepPos` as `3 * X ^ 2 - 2 * X ^ 3`. -/
theorem todaStepPos_def : todaStepPos = 3 * X ^ 2 - 2 * X ^ 3 := by
  rfl

/-- Toda's iterative positive-branch polynomial obtained by composing `todaStepPos`
`t - 1` times starting from `X`. -/
def todaIterPos (t : ℕ) : ℤ[X] :=
  (fun P ↦ todaStepPos.comp P)^[t - 1] X

/-- `X ^ 2` divides `todaStepPos` and `(X - 1) ^ 2` divides `todaStepPos - 1` in `ℤ[X]`. -/
theorem todaStepPos_dvd : X ^ 2 ∣ todaStepPos ∧ (X - 1) ^ 2 ∣ todaStepPos - 1 := by
  refine ⟨⟨3 - 2 * X, ?_⟩, ⟨-2 * X - 1, ?_⟩⟩
  · rw [todaStepPos]; ring
  · rw [todaStepPos]; ring

/-- At `t = 1`, `todaIterPos 1 = X`. -/
theorem todaIterPos_one : todaIterPos 1 = X := by
  rfl

/-- At `t = 2`, `todaIterPos 2 = todaStepPos`. -/
theorem todaIterPos_two : todaIterPos 2 = todaStepPos := by
  simp [todaIterPos]

/-- For `t ≥ 1`, `todaIterPos (t + 1) = todaStepPos.comp (todaIterPos t)`. -/
theorem todaIterPos_succ {t : ℕ} (ht : 1 ≤ t) :
    todaIterPos (t + 1) = todaStepPos.comp (todaIterPos t) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  subst hk
  rw [todaIterPos, Nat.succ_add_sub_one, Function.iterate_succ_apply']
  rw [todaIterPos, Nat.succ_sub_one]

private theorem natDegree_todaStepPos : todaStepPos.natDegree = 3 := by
  have h1 : (3 * X ^ 2 : ℤ[X]).natDegree = 2 := by
    rw [show (3 : ℤ[X]) = C 3 from rfl,
      natDegree_mul (C_ne_zero.mpr (by decide)) (pow_ne_zero 2 X_ne_zero),
      natDegree_C, zero_add, natDegree_X_pow]
  have h2 : (2 * X ^ 3 : ℤ[X]).natDegree = 3 := by
    rw [show (2 : ℤ[X]) = C 2 from rfl,
      natDegree_mul (C_ne_zero.mpr (by decide)) (pow_ne_zero 3 X_ne_zero),
      natDegree_C, zero_add, natDegree_X_pow]
  rw [todaStepPos, natDegree_sub_eq_right_of_natDegree_lt (by omega), h2]

/-- For `t ≥ 1`, `todaIterPos t` has exact degree `3 ^ (t - 1)`. -/
theorem natDegree_todaIterPos {t : ℕ} (ht : 1 ≤ t) :
    (todaIterPos t).natDegree = 3 ^ (t - 1) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  subst hk
  clear ht
  rw [todaIterPos, Nat.succ_sub_one]
  induction k with
  | zero => simp only [Function.iterate_zero_apply, natDegree_X, pow_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', natDegree_comp, natDegree_todaStepPos, ih, pow_succ']

private theorem eval_todaStepPos_modEq_zero {M y : ℤ} (hy : y ≡ 0 [ZMOD M]) :
    todaStepPos.eval y ≡ 0 [ZMOD M ^ 2] := by
  rw [Int.modEq_iff_dvd]
  have hyM : M ∣ y := by simpa using Int.modEq_iff_dvd.1 hy
  have hdvd : X ^ 2 ∣ todaStepPos := todaStepPos_dvd.left
  have hev : y ^ 2 ∣ todaStepPos.eval y := by
    simpa only [coe_evalRingHom, eval_pow, eval_X] using _root_.map_dvd (evalRingHom y) hdvd
  simpa using (pow_dvd_pow_of_dvd hyM 2).trans hev

private theorem eval_todaStepPos_modEq_one {M y : ℤ} (hy : y ≡ 1 [ZMOD M]) :
    todaStepPos.eval y ≡ 1 [ZMOD M ^ 2] := by
  rw [Int.modEq_iff_dvd]
  have hyM : M ∣ y - 1 := Int.modEq_iff_dvd.1 hy.symm
  have hdvd : (X - 1) ^ 2 ∣ todaStepPos - 1 := todaStepPos_dvd.right
  have hev : (y - 1) ^ 2 ∣ todaStepPos.eval y - 1 := by
    simpa only [coe_evalRingHom, eval_sub, eval_pow, eval_X, eval_one] using
      _root_.map_dvd (evalRingHom y) hdvd
  have hsub : M ^ 2 ∣ todaStepPos.eval y - 1 := (pow_dvd_pow_of_dvd hyM 2).trans hev
  simpa using dvd_neg.2 hsub

/-- If `x ≡ 0 [ZMOD m]`, then `(todaIterPos t).eval x ≡ 0 [ZMOD m ^ (2 ^ (t - 1))]`. -/
theorem todaIterPos_eval_modEq_zero (t : ℕ) {m x : ℤ} (hx : x ≡ 0 [ZMOD m]) :
    (todaIterPos t).eval x ≡ 0 [ZMOD m ^ (2 ^ (t - 1))] := by
  have hiter : ∀ k : ℕ, ((fun P ↦ todaStepPos.comp P)^[k] X).eval x ≡ 0 [ZMOD m ^ (2 ^ k)] := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [Function.iterate_succ_apply', eval_comp, pow_succ, pow_mul]
      exact eval_todaStepPos_modEq_zero ih
  exact hiter (t - 1)

/-- If `x ≡ 1 [ZMOD m]`, then `(todaIterPos t).eval x ≡ 1 [ZMOD m ^ (2 ^ (t - 1))]`. -/
theorem todaIterPos_eval_modEq_one (t : ℕ) {m x : ℤ} (hx : x ≡ 1 [ZMOD m]) :
    (todaIterPos t).eval x ≡ 1 [ZMOD m ^ (2 ^ (t - 1))] := by
  have hiter : ∀ k : ℕ, ((fun P ↦ todaStepPos.comp P)^[k] X).eval x ≡ 1 [ZMOD m ^ (2 ^ k)] := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [Function.iterate_succ_apply', eval_comp, pow_succ, pow_mul]
      exact eval_todaStepPos_modEq_one ih
  exact hiter (t - 1)

/-- Toda's quartic step polynomial `T(X) = 4 * X ^ 3 + 3 * X ^ 4` in `ℤ[X]`. -/
def todaStepNeg : ℤ[X] :=
  4 * X ^ 3 + 3 * X ^ 4

/-- Explicit unfolding of `todaStepNeg` as `4 * X ^ 3 + 3 * X ^ 4`. -/
theorem todaStepNeg_def : todaStepNeg = 4 * X ^ 3 + 3 * X ^ 4 := by
  rfl

/-- Toda's iterative `(-1)`-preserving polynomial obtained by composing `todaStepNeg`
`t - 1` times starting from `X`. -/
def todaIterNeg (t : ℕ) : ℤ[X] :=
  (fun P ↦ todaStepNeg.comp P)^[t - 1] X

/-- `X ^ 3` divides `todaStepNeg` and `(X + 1) ^ 2` divides `todaStepNeg + 1` in `ℤ[X]`. -/
theorem todaStepNeg_dvd : X ^ 3 ∣ todaStepNeg ∧ (X + 1) ^ 2 ∣ todaStepNeg + 1 := by
  refine ⟨⟨4 + 3 * X, ?_⟩, ⟨3 * X ^ 2 - 2 * X + 1, ?_⟩⟩
  · rw [todaStepNeg]; ring
  · rw [todaStepNeg]; ring

/-- At `t = 1`, `todaIterNeg 1 = X`. -/
theorem todaIterNeg_one : todaIterNeg 1 = X := by
  rfl

/-- At `t = 2`, `todaIterNeg 2 = todaStepNeg`. -/
theorem todaIterNeg_two : todaIterNeg 2 = todaStepNeg := by
  simp [todaIterNeg]

/-- For `t ≥ 1`, `todaIterNeg (t + 1) = todaStepNeg.comp (todaIterNeg t)`. -/
theorem todaIterNeg_succ {t : ℕ} (ht : 1 ≤ t) :
    todaIterNeg (t + 1) = todaStepNeg.comp (todaIterNeg t) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  subst hk
  rw [todaIterNeg, Nat.succ_add_sub_one, Function.iterate_succ_apply']
  rw [todaIterNeg, Nat.succ_sub_one]

private theorem natDegree_todaStepNeg : todaStepNeg.natDegree = 4 := by
  have h1 : (4 * X ^ 3 : ℤ[X]).natDegree = 3 := by
    rw [show (4 : ℤ[X]) = C 4 from rfl,
      natDegree_mul (C_ne_zero.mpr (by decide)) (pow_ne_zero 3 X_ne_zero),
      natDegree_C, zero_add, natDegree_X_pow]
  have h2 : (3 * X ^ 4 : ℤ[X]).natDegree = 4 := by
    rw [show (3 : ℤ[X]) = C 3 from rfl,
      natDegree_mul (C_ne_zero.mpr (by decide)) (pow_ne_zero 4 X_ne_zero),
      natDegree_C, zero_add, natDegree_X_pow]
  rw [todaStepNeg, natDegree_add_eq_right_of_natDegree_lt (by omega), h2]

/-- For `t ≥ 1`, `todaIterNeg t` has exact degree `4 ^ (t - 1)`. -/
theorem natDegree_todaIterNeg {t : ℕ} (ht : 1 ≤ t) :
    (todaIterNeg t).natDegree = 4 ^ (t - 1) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  subst hk
  clear ht
  rw [todaIterNeg, Nat.succ_sub_one]
  induction k with
  | zero => simp only [Function.iterate_zero_apply, natDegree_X, pow_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', natDegree_comp, natDegree_todaStepNeg, ih, pow_succ']

private theorem eval_todaStepNeg_modEq_zero {M y : ℤ} (hy : y ≡ 0 [ZMOD M]) :
    todaStepNeg.eval y ≡ 0 [ZMOD M ^ 2] := by
  rw [Int.modEq_iff_dvd]
  have hyM : M ∣ y := by simpa using Int.modEq_iff_dvd.1 hy
  have hdvd : X ^ 3 ∣ todaStepNeg := todaStepNeg_dvd.left
  have hev : y ^ 3 ∣ todaStepNeg.eval y := by
    simpa only [coe_evalRingHom, eval_pow, eval_X] using _root_.map_dvd (evalRingHom y) hdvd
  have h23 : M ^ 2 ∣ M ^ 3 := ⟨M, by ring⟩
  simpa using h23.trans ((pow_dvd_pow_of_dvd hyM 3).trans hev)

private theorem eval_todaStepNeg_modEq_neg_one {M y : ℤ} (hy : y ≡ -1 [ZMOD M]) :
    todaStepNeg.eval y ≡ -1 [ZMOD M ^ 2] := by
  rw [Int.modEq_iff_dvd]
  have hyM : M ∣ y + 1 := by
    have h := Int.modEq_iff_dvd.1 hy.symm
    simpa [sub_neg_eq_add] using h
  have hdvd : (X + 1) ^ 2 ∣ todaStepNeg + 1 := todaStepNeg_dvd.right
  have hev : (y + 1) ^ 2 ∣ todaStepNeg.eval y + 1 := by
    simpa only [coe_evalRingHom, eval_add, eval_pow, eval_X, eval_one] using
      _root_.map_dvd (evalRingHom y) hdvd
  have hadd : M ^ 2 ∣ todaStepNeg.eval y + 1 := (pow_dvd_pow_of_dvd hyM 2).trans hev
  rw [show (-1 : ℤ) - todaStepNeg.eval y = -(todaStepNeg.eval y + 1) by ring]
  exact dvd_neg.2 hadd

/-- If `x ≡ 0 [ZMOD m]`, then `(todaIterNeg t).eval x ≡ 0 [ZMOD m ^ (2 ^ (t - 1))]`. -/
theorem todaIterNeg_eval_modEq_zero (t : ℕ) {m x : ℤ} (hx : x ≡ 0 [ZMOD m]) :
    (todaIterNeg t).eval x ≡ 0 [ZMOD m ^ (2 ^ (t - 1))] := by
  have hiter : ∀ k : ℕ, ((fun P ↦ todaStepNeg.comp P)^[k] X).eval x ≡ 0 [ZMOD m ^ (2 ^ k)] := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [Function.iterate_succ_apply', eval_comp, pow_succ, pow_mul]
      exact eval_todaStepNeg_modEq_zero ih
  exact hiter (t - 1)

/-- If `x ≡ -1 [ZMOD m]`, then `(todaIterNeg t).eval x ≡ -1 [ZMOD m ^ (2 ^ (t - 1))]`. -/
theorem todaIterNeg_eval_modEq_neg_one (t : ℕ) {m x : ℤ} (hx : x ≡ -1 [ZMOD m]) :
    (todaIterNeg t).eval x ≡ -1 [ZMOD m ^ (2 ^ (t - 1))] := by
  have hiter : ∀ k : ℕ, ((fun P ↦ todaStepNeg.comp P)^[k] X).eval x ≡ -1 [ZMOD m ^ (2 ^ k)] := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [Function.iterate_succ_apply', eval_comp, pow_succ, pow_mul]
      exact eval_todaStepNeg_modEq_neg_one ih
  exact hiter (t - 1)

end IterativeGenerators

section PrimeFermat

private theorem pow_pred_modEq_of_prime {p : ℕ} (hp : p.Prime) (z : ℤ) :
    ((p : ℤ) ∣ z → z ^ (p - 1) ≡ 0 [ZMOD (p : ℤ)]) ∧
      (¬ (p : ℤ) ∣ z → z ^ (p - 1) ≡ 1 [ZMOD (p : ℤ)]) := by
  refine ⟨fun hdvd ↦ ?_, fun hndvd ↦ ?_⟩
  · have hpow : (p : ℤ) ∣ z ^ (p - 1) := dvd_pow hdvd (Nat.sub_ne_zero_of_lt hp.one_lt)
    exact Int.modEq_zero_iff_dvd.mpr hpow
  · have hcop : IsCoprime z p := by
      rw [isCoprime_comm, (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd]
      exact hndvd
    exact Int.ModEq.pow_card_sub_one_eq_one hp hcop

/-- Prime-`p` Fermat amplification for `todaQ`: `(todaQ t).eval (z ^ (p - 1))` is congruent modulo
`p ^ (2 ^ (t - 1))` to `0` if `(p : ℤ) ∣ z` and `1` otherwise. -/
theorem todaQ_eval_pow_pred_modEq {p : ℕ} (hp : p.Prime) (t : ℕ) (z : ℤ) :
    (todaQ t).eval (z ^ (p - 1)) ≡
      (if (p : ℤ) ∣ z then 0 else 1) [ZMOD (p : ℤ) ^ (2 ^ (t - 1))] := by
  obtain ⟨h0, h1⟩ := pow_pred_modEq_of_prime hp z
  split_ifs with hdvd
  · exact todaQ_eval_modEq_zero t (h0 hdvd)
  · exact todaQ_eval_modEq_one t (h1 hdvd)

/-- Prime-`p` Fermat amplification for `todaIterPos`: `(todaIterPos t).eval (z ^ (p - 1))` is
congruent modulo `p ^ (2 ^ (t - 1))` to `0` if `(p : ℤ) ∣ z` and `1` otherwise. -/
theorem todaIterPos_eval_pow_pred_modEq {p : ℕ} (hp : p.Prime) (t : ℕ) (z : ℤ) :
    (todaIterPos t).eval (z ^ (p - 1)) ≡
      (if (p : ℤ) ∣ z then 0 else 1) [ZMOD (p : ℤ) ^ (2 ^ (t - 1))] := by
  obtain ⟨h0, h1⟩ := pow_pred_modEq_of_prime hp z
  split_ifs with hdvd
  · exact todaIterPos_eval_modEq_zero t (h0 hdvd)
  · exact todaIterPos_eval_modEq_one t (h1 hdvd)

/-- Prime-`p` Fermat amplification for `todaQNeg`: `(todaQNeg t).eval (-(z ^ (p - 1)))` is
congruent modulo `p ^ (2 ^ (t - 1))` to `0` if `(p : ℤ) ∣ z` and `-1` otherwise. -/
theorem todaQNeg_eval_neg_pow_pred_modEq {p : ℕ} (hp : p.Prime) (t : ℕ) (z : ℤ) :
    (todaQNeg t).eval (-(z ^ (p - 1))) ≡
      (if (p : ℤ) ∣ z then 0 else -1) [ZMOD (p : ℤ) ^ (2 ^ (t - 1))] := by
  rw [todaQNeg_eval, neg_neg]
  have h := (todaQ_eval_pow_pred_modEq hp t z).neg
  split_ifs at h ⊢ with hdvd
  · simpa only [neg_zero] using h
  · exact h

/-- Prime-`p` Fermat amplification for `todaIterNeg`: `(todaIterNeg t).eval (-(z ^ (p - 1)))` is
congruent modulo `p ^ (2 ^ (t - 1))` to `0` if `(p : ℤ) ∣ z` and `-1` otherwise. -/
theorem todaIterNeg_eval_neg_pow_pred_modEq {p : ℕ} (hp : p.Prime) (t : ℕ) (z : ℤ) :
    (todaIterNeg t).eval (-(z ^ (p - 1))) ≡
      (if (p : ℤ) ∣ z then 0 else -1) [ZMOD (p : ℤ) ^ (2 ^ (t - 1))] := by
  obtain ⟨h0, h1⟩ := pow_pred_modEq_of_prime hp z
  split_ifs with hdvd
  · simpa only [neg_zero] using todaIterNeg_eval_modEq_zero t (h0 hdvd).neg
  · exact todaIterNeg_eval_modEq_neg_one t (h1 hdvd).neg

end PrimeFermat

section Witnesses

-- Non-degenerate degree and evaluation witnesses at t = 3, m = 2, m = 3, and p = 5.

example : (todaQ 3).natDegree = 7 ∧ (todaQNeg 3).natDegree = 7 ∧
    (todaIterPos 3).natDegree = 9 ∧ (todaIterNeg 3).natDegree = 16 := by
  refine ⟨natDegree_todaQ (by decide), natDegree_todaQNeg (by decide),
    natDegree_todaIterPos (by decide), natDegree_todaIterNeg (by decide)⟩

example : (todaQ 3).eval 2 ≡ 0 [ZMOD 16] ∧ (todaIterPos 3).eval 2 ≡ 0 [ZMOD 16] ∧
    (todaQNeg 3).eval 2 ≡ 0 [ZMOD 16] ∧ (todaIterNeg 3).eval 2 ≡ 0 [ZMOD 16] := by
  have hx : (2 : ℤ) ≡ 0 [ZMOD 2] := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using todaQ_eval_modEq_zero 3 hx
  · simpa using todaIterPos_eval_modEq_zero 3 hx
  · simpa using todaQNeg_eval_modEq_zero 3 hx
  · simpa using todaIterNeg_eval_modEq_zero 3 hx

example : (todaQ 3).eval 3 ≡ 1 [ZMOD 16] ∧ (todaIterPos 3).eval 3 ≡ 1 [ZMOD 16] ∧
    (todaQNeg 3).eval (-3) ≡ -1 [ZMOD 16] ∧ (todaIterNeg 3).eval (-3) ≡ -1 [ZMOD 16] := by
  have hx1 : (3 : ℤ) ≡ 1 [ZMOD 2] := by decide
  have hxneg : (-3 : ℤ) ≡ -1 [ZMOD 2] := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using todaQ_eval_modEq_one 3 hx1
  · simpa using todaIterPos_eval_modEq_one 3 hx1
  · simpa using todaQNeg_eval_modEq_neg_one 3 hxneg
  · simpa using todaIterNeg_eval_modEq_neg_one 3 hxneg

example : (todaQ 3).eval 3 ≡ 0 [ZMOD 81] ∧ (todaQ 3).eval 4 ≡ 1 [ZMOD 81] ∧
    (todaQNeg 3).eval (-4) ≡ -1 [ZMOD 81] ∧ (todaIterNeg 3).eval (-4) ≡ -1 [ZMOD 81] := by
  have hx0 : (3 : ℤ) ≡ 0 [ZMOD 3] := by decide
  have hx1 : (4 : ℤ) ≡ 1 [ZMOD 3] := by decide
  have hxneg : (-4 : ℤ) ≡ -1 [ZMOD 3] := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using todaQ_eval_modEq_zero 3 hx0
  · simpa using todaQ_eval_modEq_one 3 hx1
  · simpa using todaQNeg_eval_modEq_neg_one 3 hxneg
  · simpa using todaIterNeg_eval_modEq_neg_one 3 hxneg

example : (todaQ 3).eval (10 ^ 4) ≡ 0 [ZMOD 625] ∧
    (todaIterPos 3).eval (10 ^ 4) ≡ 0 [ZMOD 625] ∧
    (todaQ 3).eval (2 ^ 4) ≡ 1 [ZMOD 625] ∧
    (todaIterPos 3).eval (2 ^ 4) ≡ 1 [ZMOD 625] ∧
    (todaQNeg 3).eval (-(2 ^ 4)) ≡ -1 [ZMOD 625] ∧
    (todaIterNeg 3).eval (-(2 ^ 4)) ≡ -1 [ZMOD 625] := by
  have hp : Nat.Prime 5 := by decide
  have h10 := todaQ_eval_pow_pred_modEq hp 3 10
  have hi10 := todaIterPos_eval_pow_pred_modEq hp 3 10
  have h2 := todaQ_eval_pow_pred_modEq hp 3 2
  have hi2 := todaIterPos_eval_pow_pred_modEq hp 3 2
  have hn2 := todaQNeg_eval_neg_pow_pred_modEq hp 3 2
  have hin2 := todaIterNeg_eval_neg_pow_pred_modEq hp 3 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h10
  · simpa using hi10
  · simpa using h2
  · simpa using hi2
  · simpa using hn2
  · simpa using hin2

end Witnesses

end PaperLib.ModulusAmplification
