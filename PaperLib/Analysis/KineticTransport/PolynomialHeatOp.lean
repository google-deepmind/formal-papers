/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Univariate Polynomial Heat Operator

This module develops the univariate polynomial heat (Appell) operator
$\mathcal{T}_s = \exp(\frac{s}{2}\partial_X^2)$ on $\mathbb{R}[X]$, including its explicit
finite differential series, one-parameter group law $\mathcal{T}_s \circ \mathcal{T}_t =
\mathcal{T}_{s+t}$, commutation with differentiation, multiplication-by-$X$ recurrence, degree and
monicity invariance, and the one-dimensional heat PDE satisfied by
$(x, s) \mapsto (\mathcal{T}_s P)(x)$.

## Main declarations

- `KineticTransport.heatPolyOp`, `KineticTransport.heatPolyOp_def`,
  `KineticTransport.heatPolyOp_eq_sum_range`
- `KineticTransport.heatPolyOp_zero`, `KineticTransport.heatPolyOp_C`,
  `KineticTransport.heatPolyOp_one`, `KineticTransport.heatPolyOp_X`,
  `KineticTransport.heatPolyOp_X_pow`, `KineticTransport.heatPolyOp_X_sq`,
  `KineticTransport.heatPolyOp_X_cube`, `KineticTransport.heatPolyOp_neg_X_sub_C_sq`
- `KineticTransport.heatPolyOp_derivative`, `KineticTransport.heatPolyOp_X_mul`,
  `KineticTransport.heatPolyOp_comp`, `KineticTransport.heatPolyOp_neg_apply_self`,
  `KineticTransport.heatPolyOp_apply_neg_self`
- `KineticTransport.natDegree_heatPolyOp`, `KineticTransport.heatPolyOp_ne_zero_iff`,
  `KineticTransport.degree_heatPolyOp`, `KineticTransport.leadingCoeff_heatPolyOp`,
  `KineticTransport.Monic.heatPolyOp`
- `KineticTransport.hasDerivAt_eval_heatPolyOp_var`,
  `KineticTransport.hasDerivAt_eval_heatPolyOp_param`

## References

* Huang Qian, Chen Yihong, Yong Wen-An, *Discrete-velocity-direction models of BGK-type with
  minimum entropy: I. Basic idea*, arXiv:2206.00572 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace KineticTransport

open Polynomial

private lemma iterate_derivative_zero (m : ℕ) :
    (Polynomial.derivative^[m] (0 : ℝ[X])) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma iterate_derivative_eq_zero_of_natDegree_lt {m : ℕ} {P : ℝ[X]}
    (h : P.natDegree < m) : (Polynomial.derivative^[m] P) = 0 := by
  induction m generalizing P with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    by_cases h0 : P.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C,
        iterate_derivative_zero]
    · exact ih (by have := Polynomial.natDegree_derivative_lt h0; omega)

private lemma iterate_derivative_natDegree_le (m : ℕ) (P : ℝ[X]) :
    (Polynomial.derivative^[m] P).natDegree ≤ P.natDegree - m := by
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (Polynomial.derivative P)
    have h2 := Polynomial.natDegree_derivative_le P
    omega

private noncomputable def heatPolySum (s : ℝ) (N : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range N, C ((s / 2) ^ j / (j.factorial : ℝ)) * (Polynomial.derivative^[2 * j] P)

private lemma heatPolySum_eq_of_natDegree_lt (s : ℝ) {N : ℕ} {P : ℝ[X]} (hN : P.natDegree < N) :
    heatPolySum s (P.natDegree + 1) P = heatPolySum s N P := by
  unfold heatPolySum
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hjN hjP
  rw [Finset.mem_range] at hjN hjP
  rw [iterate_derivative_eq_zero_of_natDegree_lt (by omega), mul_zero]

private lemma iterate_derivative_add (m : ℕ) (P Q : ℝ[X]) :
    (Polynomial.derivative^[m] (P + Q)) =
      (Polynomial.derivative^[m] P) + (Polynomial.derivative^[m] Q) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, map_add]

private lemma iterate_derivative_smul (m : ℕ) (c : ℝ) (P : ℝ[X]) :
    (Polynomial.derivative^[m] (c • P)) = c • (Polynomial.derivative^[m] P) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

private lemma iterate_derivative_sum {ι : Type*} (m : ℕ) (s : Finset ι) (f : ι → ℝ[X]) :
    Polynomial.derivative^[m] (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.derivative^[m] (f i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ (Function.iterate_succ_apply' _ _ _).symm

private lemma iterate_derivative_X_pow (m k : ℕ) :
    Polynomial.derivative^[m] (X ^ k : ℝ[X]) = C (k.descFactorial m : ℝ) * X ^ (k - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow, ← mul_assoc, ← map_mul, Nat.sub_sub]
    congr 2
    exact_mod_cast (mul_comm _ _).trans (Nat.descFactorial_succ k m).symm

private lemma iterate_derivative_X_mul (m : ℕ) (P : ℝ[X]) :
    Polynomial.derivative^[m] (X * P) =
      X * (Polynomial.derivative^[m] P) + C (m : ℝ) * (Polynomial.derivative^[m - 1] P) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Polynomial.derivative_mul,
      Polynomial.derivative_X, one_mul, Polynomial.derivative_C_mul, Nat.add_sub_cancel]
    cases m with
    | zero => simp; ring
    | succ k =>
      simp only [Nat.add_sub_cancel, Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one,
        map_add, map_one]
      ring

/-- The univariate polynomial heat (Appell) operator $\mathcal{T}_s = \exp(\frac{s}{2}\partial_X^2)$
acting on $\mathbb{R}[X]$ by the finite differential series
$\mathcal{T}_s(P) = \sum_{j=0}^{\deg P} \frac{(s/2)^j}{j!} \partial_X^{2j} P$. -/
noncomputable def heatPolyOp (s : ℝ) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun P := ∑ j ∈ Finset.range (P.natDegree + 1),
    C ((s / 2) ^ j / (j.factorial : ℝ)) * (Polynomial.derivative^[2 * j] P)
  map_add' P Q := by
    let N := max P.natDegree Q.natDegree + 1
    have hPQ : (P + Q).natDegree < N := Nat.lt_succ_of_le (Polynomial.natDegree_add_le P Q)
    have hP : P.natDegree < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hQ : Q.natDegree < N := Nat.lt_succ_of_le (le_max_right _ _)
    change heatPolySum s ((P + Q).natDegree + 1) (P + Q) =
      heatPolySum s (P.natDegree + 1) P + heatPolySum s (Q.natDegree + 1) Q
    rw [heatPolySum_eq_of_natDegree_lt s hPQ, heatPolySum_eq_of_natDegree_lt s hP,
      heatPolySum_eq_of_natDegree_lt s hQ]
    unfold heatPolySum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iterate_derivative_add, mul_add]
  map_smul' c P := by
    let N := P.natDegree + 1
    have hP : (c • P).natDegree < N := Nat.lt_succ_of_le (Polynomial.natDegree_smul_le c P)
    change heatPolySum s ((c • P).natDegree + 1) (c • P) = c • heatPolySum s N P
    rw [heatPolySum_eq_of_natDegree_lt s hP]
    unfold heatPolySum
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iterate_derivative_smul, Algebra.mul_smul_comm]

/-- Explicit finite-sum formula for `heatPolyOp`. -/
theorem heatPolyOp_def (s : ℝ) (P : ℝ[X]) :
    heatPolyOp s P = ∑ j ∈ Finset.range (P.natDegree + 1),
      C ((s / 2) ^ j / (j.factorial : ℝ)) * (Polynomial.derivative^[2 * j] P) := by
  rfl

/-- Truncation invariance: for any `N > P.natDegree`, `heatPolyOp s P` equals the series summed
over `Finset.range N`. -/
theorem heatPolyOp_eq_sum_range (s : ℝ) {N : ℕ} {P : ℝ[X]} (hN : P.natDegree < N) :
    heatPolyOp s P = ∑ j ∈ Finset.range N,
      C ((s / 2) ^ j / (j.factorial : ℝ)) * (Polynomial.derivative^[2 * j] P) :=
  heatPolySum_eq_of_natDegree_lt s hN

/-- At parameter $0$, the polynomial heat operator is the identity on $\mathbb{R}[X]$. -/
@[simp]
theorem heatPolyOp_zero (P : ℝ[X]) : heatPolyOp 0 P = P := by
  rw [heatPolyOp_def, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    rw [zero_div, zero_pow hj0, zero_div, map_zero, zero_mul]
  · simp

/-- Action of `heatPolyOp` on constant polynomials. -/
@[simp]
theorem heatPolyOp_C (s c : ℝ) : heatPolyOp s (C c) = C c := by
  rw [heatPolyOp_def, Polynomial.natDegree_C]
  simp

/-- Action of `heatPolyOp` on `1`. -/
@[simp]
theorem heatPolyOp_one (s : ℝ) : heatPolyOp s 1 = 1 := by
  simpa using heatPolyOp_C s 1

/-- Action of `heatPolyOp` on `X`. -/
@[simp]
theorem heatPolyOp_X (s : ℝ) : heatPolyOp s X = X := by
  rw [heatPolyOp_def, Polynomial.natDegree_X, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- Action of `heatPolyOp` on monomials $X^k$. -/
theorem heatPolyOp_X_pow (s : ℝ) (k : ℕ) :
    heatPolyOp s (X ^ k) = ∑ j ∈ Finset.range (k + 1),
      C ((Nat.descFactorial k (2 * j) : ℝ) * ((s / 2) ^ j / (j.factorial : ℝ))) *
        X ^ (k - 2 * j) := by
  rw [heatPolyOp_def, Polynomial.natDegree_X_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iterate_derivative_X_pow, ← mul_assoc, ← map_mul]
  congr 2
  ring

/-- Action of `heatPolyOp` on $X^2$. -/
theorem heatPolyOp_X_sq (s : ℝ) : heatPolyOp s (X ^ 2) = X ^ 2 + C s := by
  rw [heatPolyOp_X_pow, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, mul_one, Nat.factorial_zero,
    div_self one_ne_zero, map_one, tsub_zero, one_mul, Nat.descFactorial_succ,
    Nat.add_one_sub_one, Nat.cast_ofNat, pow_one, Nat.factorial_one, div_one, tsub_self,
    Nat.reduceMul, Nat.reduceLeDiff, Nat.sub_eq_zero_of_le, zero_mul, CharP.cast_eq_zero,
    Nat.factorial_two, map_zero, add_zero]
  rw [show (2 : ℝ) * (s / 2) = s by ring]

/-- Action of `heatPolyOp` on $X^3$. -/
theorem heatPolyOp_X_cube (s : ℝ) : heatPolyOp s (X ^ 3) = X ^ 3 + C (3 * s) * X := by
  rw [heatPolyOp_X_pow, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.descFactorial_zero, Nat.cast_one, pow_zero, mul_one, Nat.factorial_zero,
    div_self one_ne_zero, map_one, tsub_zero, one_mul, Nat.descFactorial_succ,
    Nat.add_one_sub_one, Nat.reduceMul, Nat.cast_ofNat, pow_one, Nat.factorial_one, div_one,
    Nat.reduceSub, tsub_self, zero_mul, CharP.cast_eq_zero, Nat.factorial_two, map_zero,
    Nat.reduceLeDiff, Nat.sub_eq_zero_of_le, add_zero]
  rw [show (6 : ℝ) * (s / 2) = 3 * s by ring]

/-- Action of backward heat $\mathcal{T}_{-s}$ on a translated square $(X - a)^2$. -/
theorem heatPolyOp_neg_X_sub_C_sq (s a : ℝ) :
    heatPolyOp (-s) ((X - C a) ^ 2) = (X - C a) ^ 2 - C s := by
  have hsq : (X - C a) ^ 2 = X ^ 2 - C (2 * a) * X + C (a ^ 2) := by
    simp only [map_mul, map_pow, map_ofNat]
    ring
  rw [hsq, map_add, map_sub, heatPolyOp_X_sq, heatPolyOp_C,
    ← Polynomial.smul_eq_C_mul, LinearMap.map_smul, heatPolyOp_X, Polynomial.smul_eq_C_mul]
  simp only [map_neg, map_mul, map_pow, map_ofNat]
  ring

/-- `heatPolyOp s` commutes with polynomial differentiation. -/
theorem heatPolyOp_derivative (s : ℝ) (P : ℝ[X]) :
    heatPolyOp s (Polynomial.derivative P) = Polynomial.derivative (heatPolyOp s P) := by
  have hdeg : (Polynomial.derivative P).natDegree < P.natDegree + 1 :=
    (Polynomial.natDegree_derivative_le P).trans_lt (by omega)
  rw [heatPolyOp_eq_sum_range s hdeg, heatPolyOp_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.derivative_C_mul, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

/-- Recurrence $\mathcal{T}_s(XP) = X\mathcal{T}_s(P) + s\mathcal{T}_s(P')$ for multiplication by
$X$. -/
theorem heatPolyOp_X_mul (s : ℝ) (P : ℝ[X]) :
    heatPolyOp s (X * P) = X * heatPolyOp s P + C s * heatPolyOp s (Polynomial.derivative P) := by
  let N := P.natDegree + 2
  have hXP : (X * P).natDegree < N :=
    Polynomial.natDegree_mul_le.trans_lt (by rw [Polynomial.natDegree_X]; omega)
  have hdP : (Polynomial.derivative P).natDegree < P.natDegree + 1 :=
    (Polynomial.natDegree_derivative_le P).trans_lt (by omega)
  rw [heatPolyOp_eq_sum_range s hXP, heatPolyOp_eq_sum_range s (by omega : P.natDegree < N),
    heatPolyOp_eq_sum_range s hdP, Finset.mul_sum, Finset.mul_sum]
  simp_rw [iterate_derivative_X_mul, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ by ring
  · change _ =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        C s * (C ((s / 2) ^ j / (j.factorial : ℝ)) *
          (Polynomial.derivative^[2 * j] (Polynomial.derivative P)))
    rw [show N = P.natDegree + 1 + 1 from rfl, Finset.sum_range_succ']
    simp only [Nat.cast_zero, map_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiter : Polynomial.derivative^[2 * (j + 1) - 1] P =
        Polynomial.derivative^[2 * j] (Polynomial.derivative P) := by
      rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, Function.iterate_succ_apply]
    have hsc : ((s / 2) ^ (j + 1) / ((j + 1).factorial : ℝ)) * ((2 * (j + 1) : ℕ) : ℝ) =
        s * ((s / 2) ^ j / (j.factorial : ℝ)) := by
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hiter, ← mul_assoc, ← map_mul, hsc, map_mul, mul_assoc]

private lemma natDegree_heatPolyOp_le (s : ℝ) (P : ℝ[X]) :
    (heatPolyOp s P).natDegree ≤ P.natDegree := by
  rw [heatPolyOp_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((iterate_derivative_natDegree_le (2 * j) P).trans (Nat.sub_le _ _))

private lemma sum_antidiagonal_pow_div_factorial (a b : ℝ) (m : ℕ) :
    ∑ ij ∈ Finset.antidiagonal m,
      (a ^ ij.1 / (ij.1.factorial : ℝ)) * (b ^ ij.2 / (ij.2.factorial : ℝ)) =
        (a + b) ^ m / (m.factorial : ℝ) := by
  rw [(Commute.all a b).add_pow' m, Finset.sum_div]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  rw [nsmul_eq_mul]
  have hfac : (m.choose ij.1 : ℝ) * (ij.1.factorial : ℝ) * (ij.2.factorial : ℝ) =
      (m.factorial : ℝ) := by
    have hnat := Nat.add_choose_mul_factorial_mul_factorial ij.2 ij.1
    rw [Nat.add_comm ij.2 ij.1, hij] at hnat
    have hcast : (m.choose ij.1 : ℝ) * (ij.2.factorial : ℝ) * (ij.1.factorial : ℝ) =
        (m.factorial : ℝ) := by exact_mod_cast hnat
    linarith
  have hi0 : (ij.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj0 : (ij.2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  rw [← hfac]
  ring

/-- One-parameter group law $\mathcal{T}_s \circ \mathcal{T}_t = \mathcal{T}_{s+t}$. -/
theorem heatPolyOp_comp (s t : ℝ) (P : ℝ[X]) :
    heatPolyOp s (heatPolyOp t P) = heatPolyOp (s + t) P := by
  set N := P.natDegree + 1
  rw [heatPolyOp_eq_sum_range s (Nat.lt_succ_of_le (natDegree_heatPolyOp_le t P))]
  simp_rw [heatPolyOp_def]
  have hiter : ∀ i : ℕ, Polynomial.derivative^[2 * i]
      (∑ j ∈ Finset.range (P.natDegree + 1),
        C ((t / 2) ^ j / (j.factorial : ℝ)) * (Polynomial.derivative^[2 * j] P)) =
      ∑ j ∈ Finset.range N,
        C ((t / 2) ^ j / (j.factorial : ℝ)) * (Polynomial.derivative^[2 * (i + j)] P) := by
    intro i
    rw [iterate_derivative_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul, iterate_derivative_smul, Polynomial.smul_eq_C_mul,
      ← Function.iterate_add_apply, ← Nat.mul_add]
  simp_rw [hiter]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  have hfilt : ∑ p ∈ Finset.range N ×ˢ Finset.range N,
      C ((s / 2) ^ p.1 / (p.1.factorial : ℝ)) *
        (C ((t / 2) ^ p.2 / (p.2.factorial : ℝ)) * (Polynomial.derivative^[2 * (p.1 + p.2)] P)) =
      ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ p.1 + p.2 < N),
      C ((s / 2) ^ p.1 / (p.1.factorial : ℝ)) *
        (C ((t / 2) ^ p.2 / (p.2.factorial : ℝ)) *
          (Polynomial.derivative^[2 * (p.1 + p.2)] P)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p _ hnot
    rw [Finset.mem_filter] at hnot
    have hge : P.natDegree + 1 ≤ p.1 + p.2 := by
      have : ¬ (p.1 + p.2 < N) := fun hlt ↦ hnot ⟨by simp_all, hlt⟩
      dsimp only [N] at this
      omega
    rw [iterate_derivative_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero]
  rw [hfilt]
  have hbij : ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ p.1 + p.2 < N),
      C ((s / 2) ^ p.1 / (p.1.factorial : ℝ)) *
        (C ((t / 2) ^ p.2 / (p.2.factorial : ℝ)) * (Polynomial.derivative^[2 * (p.1 + p.2)] P)) =
      ∑ m ∈ Finset.range N, ∑ ij ∈ Finset.antidiagonal m,
        C (((s / 2) ^ ij.1 / (ij.1.factorial : ℝ)) * ((t / 2) ^ ij.2 / (ij.2.factorial : ℝ))) *
          (Polynomial.derivative^[2 * m] P) := by
    symm
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun x _ ↦ x.2) (fun p _ ↦ ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl) ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
      exact ⟨hp.2, trivial⟩
    · rintro ⟨m, i, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
      rcases hx with ⟨_, hm⟩
      subst hm
      rfl
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
      rw [hx.2, map_mul, mul_assoc]
  rw [hbij]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum, sum_antidiagonal_pow_div_factorial, ← add_div]

/-- Applying $\mathcal{T}_{-s}$ to $\mathcal{T}_s(P)$ recovers $P$. -/
@[simp]
theorem heatPolyOp_neg_apply_self (s : ℝ) (P : ℝ[X]) :
    heatPolyOp (-s) (heatPolyOp s P) = P := by
  rw [heatPolyOp_comp, neg_add_cancel, heatPolyOp_zero]

/-- Applying $\mathcal{T}_s$ to $\mathcal{T}_{-s}(P)$ recovers $P$. -/
@[simp]
theorem heatPolyOp_apply_neg_self (s : ℝ) (P : ℝ[X]) :
    heatPolyOp s (heatPolyOp (-s) P) = P := by
  rw [heatPolyOp_comp, add_neg_cancel, heatPolyOp_zero]

/-- The polynomial heat operator preserves `natDegree`. -/
@[simp]
theorem natDegree_heatPolyOp (s : ℝ) (P : ℝ[X]) :
    (heatPolyOp s P).natDegree = P.natDegree := by
  refine le_antisymm (natDegree_heatPolyOp_le s P) ?_
  simpa only [heatPolyOp_neg_apply_self] using natDegree_heatPolyOp_le (-s) (heatPolyOp s P)

/-- `heatPolyOp s P` is nonzero if and only if `P` is nonzero. -/
theorem heatPolyOp_ne_zero_iff (s : ℝ) (P : ℝ[X]) :
    heatPolyOp s P ≠ 0 ↔ P ≠ 0 := by
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  calc P = heatPolyOp (-s) (heatPolyOp s P) := (heatPolyOp_neg_apply_self s P).symm
    _ = 0 := by rw [h, map_zero]

/-- The polynomial heat operator preserves `degree`. -/
@[simp]
theorem degree_heatPolyOp (s : ℝ) (P : ℝ[X]) :
    (heatPolyOp s P).degree = P.degree := by
  by_cases hP : P = 0
  · rw [hP, map_zero]
  · have hsP : heatPolyOp s P ≠ 0 := (heatPolyOp_ne_zero_iff s P).mpr hP
    rw [Polynomial.degree_eq_natDegree hsP, Polynomial.degree_eq_natDegree hP,
      natDegree_heatPolyOp]

/-- The polynomial heat operator preserves `leadingCoeff`. -/
@[simp]
theorem leadingCoeff_heatPolyOp (s : ℝ) (P : ℝ[X]) :
    (heatPolyOp s P).leadingCoeff = P.leadingCoeff := by
  rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, natDegree_heatPolyOp, heatPolyOp_def,
    Polynomial.finsetSum_coeff, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero, map_one, one_mul,
    Nat.mul_zero, Function.iterate_zero_apply]
  have hzero : ∑ k ∈ Finset.range P.natDegree,
      (C ((s / 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        (Polynomial.derivative^[2 * (k + 1)] P)).coeff P.natDegree = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
    have hle := iterate_derivative_natDegree_le (2 * (k + 1)) P
    omega
  rw [hzero, zero_add]

/-- The polynomial heat operator preserves monicity. -/
theorem Monic.heatPolyOp {P : ℝ[X]} (hP : P.Monic) (s : ℝ) :
    (heatPolyOp s P).Monic := by
  rw [Polynomial.Monic.def, leadingCoeff_heatPolyOp]
  exact hP.leadingCoeff

/-- Spatial derivative of $y \mapsto (\mathcal{T}_s P)(y)$ equals $(\mathcal{T}_s P')(x)$. -/
theorem hasDerivAt_eval_heatPolyOp_var (s : ℝ) (P : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun y ↦ (heatPolyOp s P).eval y)
      ((heatPolyOp s (Polynomial.derivative P)).eval x) x := by
  rw [heatPolyOp_derivative]
  exact Polynomial.hasDerivAt (heatPolyOp s P) x

/-- Parameter derivative $\partial_s (\mathcal{T}_s P)(x) = \frac{1}{2}(\mathcal{T}_s P'')(x)$
showing that $(\mathcal{T}_s P)(x)$ solves the one-dimensional heat equation. -/
theorem hasDerivAt_eval_heatPolyOp_param (s : ℝ) (P : ℝ[X]) (x : ℝ) :
    HasDerivAt (fun t ↦ (heatPolyOp t P).eval x)
      ((1 / 2 : ℝ) *
        (heatPolyOp s (Polynomial.derivative (Polynomial.derivative P))).eval x) s := by
  have heval : ∀ t : ℝ, (heatPolyOp t P).eval x =
      P.eval x + ∑ j ∈ Finset.range P.natDegree,
        ((t / 2) ^ (j + 1) / ((j + 1).factorial : ℝ)) *
          (Polynomial.derivative^[2 * j]
            (Polynomial.derivative (Polynomial.derivative P))).eval x := by
    intro t
    rw [heatPolyOp_def, Polynomial.eval_finsetSum, Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_self one_ne_zero, map_one,
      one_mul, Nat.mul_zero, Function.iterate_zero_apply]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, show 2 * (j + 1) = 2 * j + 2 by ring,
      Function.iterate_add_apply]
    rfl
  simp_rw [heval]
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ j ∈ Finset.range P.natDegree,
        ((t / 2) ^ (j + 1) / ((j + 1).factorial : ℝ)) *
          (Polynomial.derivative^[2 * j]
            (Polynomial.derivative (Polynomial.derivative P))).eval x)
      (∑ j ∈ Finset.range P.natDegree,
        ((1 / 2 : ℝ) * ((s / 2) ^ j / (j.factorial : ℝ))) *
          (Polynomial.derivative^[2 * j]
            (Polynomial.derivative (Polynomial.derivative P))).eval x) s := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have ht : HasDerivAt (fun t : ℝ ↦ (t / 2) ^ (j + 1) / ((j + 1).factorial : ℝ))
        ((1 / 2 : ℝ) * ((s / 2) ^ j / (j.factorial : ℝ))) s := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) s := by
        simpa using (hasDerivAt_id s).div_const (2 : ℝ)
      have h2 := (h1.pow (j + 1)).div_const ((j + 1).factorial : ℝ)
      convert h2 using 1
      rw [Nat.factorial_succ]
      push_cast
      have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    exact ht.mul_const _
  have htot := (hasDerivAt_const s (P.eval x)).add hsum
  rw [zero_add] at htot
  convert htot using 1
  by_cases hP0 : P.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hP0]
    simp
  · have hdd : (Polynomial.derivative (Polynomial.derivative P)).natDegree < P.natDegree := by
      have h1 := Polynomial.natDegree_derivative_lt hP0
      have h2 := Polynomial.natDegree_derivative_le (Polynomial.derivative P)
      omega
    rw [heatPolyOp_eq_sum_range s hdd, Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]

end KineticTransport
