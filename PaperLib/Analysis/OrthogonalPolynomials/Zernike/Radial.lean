module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import PaperLib.Analysis.OrthogonalPolynomials.Zernike
public import PaperLib.Analysis.OrthogonalPolynomials.Zernike.Defs
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Zernike Radial Polynomials

This module defines the Zernike radial polynomials $R_n^{|m|}(X) \in K[X]$ over any commutative
ring `K` together with their radial-square factorization $R_n^{|m|}(X) = X^{|m|} P_n^{|m|}(X^2)$
(`Zernike.radialSqPart`), and establishes their foundational algebraic, analytical, and
orthogonal-polynomial properties:

1. **Definitions and basic identities**: `Zernike.radialCoeff`,
   `Zernike.radialSqPart`, `Zernike.radialPoly`, symmetry $R_n^{-m} = R_n^m$,
   parity $R_n^m(-X) = (-1)^n R_n^m(X)$, boundary value $R_n^m(1) = 1$, base-change functoriality,
   and exact factorial coefficient equivalence with the standard Zernike formula.
2. **Exact degrees and low-degree witnesses**: `Zernike.natDegree_radialPoly`,
   `Zernike.degree_radialPoly`, `Zernike.leadingCoeff_radialPoly`,
   `Zernike.natDegree_radialSqPart`, and explicit forms for $R_0^0, R_1^1, R_2^0, R_3^1$.
3. **Kintner three-term recurrence**: `Zernike.radialPoly_recurrence` holding
   unconditionally for all $n \ge 2$ and $m \in \mathbb{Z}$.
4. **Classical bridges**: exact shifted Jacobi polynomial representation
   $R_n^{|m|}(X) = (-1)^{(n-|m|)/2} X^{|m|} P_{(n-|m|)/2}^{(|m|, 0)}(1 - 2X^2)$
   (`Zernike.radialPoly_eq_jacobiPoly`), and Janssen's Chebyshev second-kind integral
   representation `Zernike.eval_radialPoly_eq_integral_chebyshevU`.

## Main declarations

* `Zernike.radialCoeff`, `Zernike.radialSqPart`, `Zernike.radialPoly`.
* `Zernike.radialPoly_eq_X_pow_mul_sqPart`, `Zernike.radialPoly_neg`,
  `Zernike.radialPoly_self`, `Zernike.radialPoly_comp_neg_X`,
  `Zernike.eval_one_radialPoly`, `Zernike.radialCoeff_eq_factorial`.
* `Zernike.degree_radialPoly`, `Zernike.natDegree_radialPoly`,
  `Zernike.leadingCoeff_radialPoly`, `Zernike.natDegree_radialSqPart`.
* `Zernike.radialPoly_recurrence`, `Zernike.radialPoly_eq_jacobiPoly`,
  `Zernike.eval_radialPoly_eq_integral_chebyshevU`,
  `Zernike.radialPoly_eq_polynomial_zernikeRadial`,
  `Zernike.eval_radialPoly_eq_real_radialZernikePoly`.

## References

* Patrice Koehl, Stephan Tillmann, *An Edge-Based Formulation for the Exact Computation of
  High-Order Zernike Moments of 2D Shapes and Images*, arXiv:2607.11158 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace Zernike

section Helpers

private lemma natAbs_sub_one_add_one_cases (m : ℤ) :
    ((m - 1).natAbs = m.natAbs - 1 ∧ (m + 1).natAbs = m.natAbs + 1) ∨
      ((m - 1).natAbs = m.natAbs + 1 ∧ (m + 1).natAbs = m.natAbs - 1) ∨
      (m = 0 ∧ (m - 1).natAbs = 1 ∧ (m + 1).natAbs = 1) := by
  omega

private lemma choose_mul_choose_eq_factorial_div (n m k : ℕ) (hmn : m ≤ n)
    (he : Even (n - m)) (hk : k ≤ (n - m) / 2) :
    (n - k).choose k * (n - 2 * k).choose ((n - m) / 2 - k) *
        (k ! * ((n + m) / 2 - k)! * ((n - m) / 2 - k)!) = (n - k)! := by
  have hk2 : 2 * k ≤ n - m := by omega
  have hle1 : k ≤ n - k := by omega
  have hle2 : (n - m) / 2 - k ≤ n - 2 * k := by omega
  have hsub1 : (n - k) - k = n - 2 * k := by omega
  have hsub2 : (n - 2 * k) - ((n - m) / 2 - k) = (n + m) / 2 - k := by
    obtain ⟨p, hp⟩ := he
    omega
  have h1 := Nat.choose_mul_factorial_mul_factorial hle1
  have h2 := Nat.choose_mul_factorial_mul_factorial hle2
  rw [hsub1] at h1
  rw [hsub2] at h2
  calc (n - k).choose k * (n - 2 * k).choose ((n - m) / 2 - k) *
        (k ! * ((n + m) / 2 - k)! * ((n - m) / 2 - k)!)
      = (n - k).choose k * k ! *
          ((n - 2 * k).choose ((n - m) / 2 - k) * ((n - m) / 2 - k)! * ((n + m) / 2 - k)!) := by
          ring
    _ = (n - k).choose k * k ! * (n - 2 * k)! := by rw [h2]
    _ = (n - k)! := h1

private lemma choose_two_mul_eq_two_mul (m : ℕ) (hm : 1 ≤ m) :
    (2 * m).choose m = 2 * (2 * m - 1).choose (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hsym := Nat.choose_symm (show k + 1 ≤ 2 * k + 1 by omega)
  rw [show 2 * k + 1 - (k + 1) = k by omega] at hsym
  conv_lhs =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show k + 1 - 1 = k by omega,
    Nat.succ_eq_add_one, ← hsym, two_mul ((2 * k + 1).choose k)]

end Helpers

/-! ### Definition and Basic Identities -/

/-- Integer-valued Zernike radial polynomial coefficient
$\binom{n - k}{k} \binom{n - 2k}{(n - m)/2 - k}$ when `m ≤ n`, `Even (n - m)`, and
`k ≤ (n - m) / 2`, and `0` otherwise. -/
def radialCoeff (n m k : ℕ) : ℕ :=
  if m ≤ n ∧ Even (n - m) ∧ k ≤ (n - m) / 2 then
    (n - k).choose k * (n - 2 * k).choose ((n - m) / 2 - k)
  else 0

/-- Definitional expansion of `Zernike.radialCoeff`. -/
theorem radialCoeff_def (n m k : ℕ) :
    radialCoeff n m k =
      if m ≤ n ∧ Even (n - m) ∧ k ≤ (n - m) / 2 then
        (n - k).choose k * (n - 2 * k).choose ((n - m) / 2 - k)
      else 0 := by
  rfl

/-- Evaluation of `radialCoeff` in the valid index regime. -/
theorem radialCoeff_of_valid {n m k : ℕ} (hmn : m ≤ n) (he : Even (n - m))
    (hk : k ≤ (n - m) / 2) :
    radialCoeff n m k = (n - k).choose k * (n - 2 * k).choose ((n - m) / 2 - k) := by
  simp [radialCoeff, hmn, he, hk]

/-- Evaluation of `radialCoeff` outside the valid index regime. -/
theorem radialCoeff_of_not_valid {n m k : ℕ}
    (h : ¬ (m ≤ n ∧ Even (n - m) ∧ k ≤ (n - m) / 2)) :
    radialCoeff n m k = 0 := by
  simp [radialCoeff, h]

/-- At `k = 0`, `radialCoeff n m 0 = n.choose ((n - m) / 2)` for valid `(n, m)`. -/
@[simp, grind =]
theorem radialCoeff_zero_idx {n m : ℕ} (hmn : m ≤ n) (he : Even (n - m)) :
    radialCoeff n m 0 = n.choose ((n - m) / 2) := by
  simp [radialCoeff, hmn, he]

/-- Factorial ratio formula for `radialCoeff` over any characteristic-zero field `K`. -/
theorem radialCoeff_eq_factorial {K : Type*} [Field K] [CharZero K]
    {n m k : ℕ} (hmn : m ≤ n) (he : Even (n - m)) (hk : k ≤ (n - m) / 2) :
    (radialCoeff n m k : K) =
      ((n - k)! : K) / ((k ! : K) * (((n + m) / 2 - k)! : K) * (((n - m) / 2 - k)! : K)) := by
  rw [radialCoeff_of_valid hmn he hk]
  have hden :
      (k ! : K) * (((n + m) / 2 - k)! : K) * (((n - m) / 2 - k)! : K) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;>
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [eq_div_iff hden]
  exact_mod_cast choose_mul_choose_eq_factorial_div n m k hmn he hk

/-- The radial-square factor polynomial $P_n^{|m|}(u) \in K[X]$ satisfying
$R_n^{|m|}(X) = X^{|m|} P_n^{|m|}(X^2)$. -/
def radialSqPart (K : Type*) [CommRing K] (n : ℕ) (m : ℤ) : K[X] :=
  if m.natAbs ≤ n ∧ Even (n - m.natAbs) then
    ∑ k ∈ range ((n - m.natAbs) / 2 + 1),
      C ((-1 : K) ^ k * (radialCoeff n m.natAbs k : K)) * X ^ ((n - m.natAbs) / 2 - k)
  else 0

/-- Definitional expansion of `Zernike.radialSqPart`. -/
theorem radialSqPart_def (K : Type*) [CommRing K] (n : ℕ) (m : ℤ) :
    radialSqPart K n m =
      if m.natAbs ≤ n ∧ Even (n - m.natAbs) then
        ∑ k ∈ range ((n - m.natAbs) / 2 + 1),
          C ((-1 : K) ^ k * (radialCoeff n m.natAbs k : K)) * X ^ ((n - m.natAbs) / 2 - k)
      else 0 := by
  rfl

/-- The Zernike radial polynomial $R_n^{|m|}(X) \in K[X]$ over any commutative ring `K`
(vanishing when $|m| > n$ or $n - |m|$ is odd). -/
def radialPoly (K : Type*) [CommRing K] (n : ℕ) (m : ℤ) : K[X] :=
  if m.natAbs ≤ n ∧ Even (n - m.natAbs) then
    ∑ k ∈ range ((n - m.natAbs) / 2 + 1),
      C ((-1 : K) ^ k * (radialCoeff n m.natAbs k : K)) * X ^ (n - 2 * k)
  else 0

/-- Definitional expansion of `Zernike.radialPoly`. -/
theorem radialPoly_def (K : Type*) [CommRing K] (n : ℕ) (m : ℤ) :
    radialPoly K n m =
      if m.natAbs ≤ n ∧ Even (n - m.natAbs) then
        ∑ k ∈ range ((n - m.natAbs) / 2 + 1),
          C ((-1 : K) ^ k * (radialCoeff n m.natAbs k : K)) * X ^ (n - 2 * k)
      else 0 := by
  rfl

/-- Radial-square factorization $R_n^{|m|}(X) = X^{|m|} P_n^{|m|}(X^2)$ in `K[X]`. -/
theorem radialPoly_eq_X_pow_mul_sqPart (K : Type*) [CommRing K] (n : ℕ) (m : ℤ) :
    radialPoly K n m = X ^ m.natAbs * (radialSqPart K n m).comp (X ^ 2) := by
  rw [radialPoly_def, radialSqPart_def]
  split_ifs with h
  · rw [Polynomial.sum_comp, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ (n - m.natAbs) / 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, ← mul_assoc, mul_comm (X ^ m.natAbs),
      mul_assoc, ← pow_add]
    congr 2
    obtain ⟨p, hp⟩ := h.2
    have h2 : m.natAbs + 2 * ((n - m.natAbs) / 2 - k) = n - 2 * k := by omega
    rw [h2]
  · simp

/-- Negating the azimuthal index preserves `radialSqPart`. -/
@[simp, grind =]
theorem radialSqPart_neg (K : Type*) [CommRing K] (n : ℕ) (m : ℤ) :
    radialSqPart K n (-m) = radialSqPart K n m := by
  simp [radialSqPart_def]

/-- Negating the azimuthal index preserves `radialPoly`: $R_n^{-m}(X) = R_n^m(X)$. -/
@[simp, grind =]
theorem radialPoly_neg (K : Type*) [CommRing K] (n : ℕ) (m : ℤ) :
    radialPoly K n (-m) = radialPoly K n m := by
  simp [radialPoly_def]

/-- Vanishing of `radialSqPart` when $|m| > n$ or $n - |m|$ is odd. -/
theorem radialSqPart_of_not_valid (K : Type*) [CommRing K] {n : ℕ} {m : ℤ}
    (h : ¬ (m.natAbs ≤ n ∧ Even (n - m.natAbs))) :
    radialSqPart K n m = 0 := by
  simp [radialSqPart_def, h]

/-- Vanishing of `radialPoly` when $|m| > n$ or $n - |m|$ is odd. -/
theorem radialPoly_of_not_valid (K : Type*) [CommRing K] {n : ℕ} {m : ℤ}
    (h : ¬ (m.natAbs ≤ n ∧ Even (n - m.natAbs))) :
    radialPoly K n m = 0 := by
  simp [radialPoly_def, h]

/-- Ring homomorphism base-change for `radialSqPart`. -/
theorem map_radialSqPart {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (n : ℕ) (m : ℤ) :
    (radialSqPart K n m).map f = radialSqPart L n m := by
  rw [radialSqPart_def, radialSqPart_def]
  split_ifs
  · simp [Polynomial.map_sum]
  · simp

/-- Ring homomorphism base-change for `radialPoly`. -/
theorem map_radialPoly {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (n : ℕ) (m : ℤ) :
    (radialPoly K n m).map f = radialPoly L n m := by
  rw [radialPoly_def, radialPoly_def]
  split_ifs
  · simp [Polynomial.map_sum]
  · simp

/-- Initialization $R_n^n(X) = X^n$ (and $R_n^{-n}(X) = X^n$). -/
@[simp, grind =]
theorem radialPoly_self (K : Type*) [CommRing K] (n : ℕ) :
    radialPoly K n n = X ^ n := by
  simp [radialPoly_def, radialCoeff]

/-- Zeroth radial-square factor $P_n^n(X) = 1$. -/
@[simp, grind =]
theorem radialSqPart_self (K : Type*) [CommRing K] (n : ℕ) :
    radialSqPart K n n = 1 := by
  simp [radialSqPart_def, radialCoeff]

/-- Explicit values $R_0^0 = 1$, $R_1^1 = X$, $R_2^0 = 2X^2 - 1$, and $R_3^1 = 3X^3 - 2X$. -/
@[simp]
theorem radialPoly_zero_zero (K : Type*) [CommRing K] : radialPoly K 0 0 = 1 := by
  simpa using radialPoly_self K 0

@[simp]
theorem radialPoly_one_one (K : Type*) [CommRing K] : radialPoly K 1 1 = X := by
  simpa using radialPoly_self K 1

theorem radialPoly_two_zero (K : Type*) [CommRing K] :
    radialPoly K 2 0 = 2 * X ^ 2 - 1 := by
  have hvalid : (0 : ℤ).natAbs ≤ 2 ∧ Even (2 - (0 : ℤ).natAbs) := by decide
  have hc0 : radialCoeff 2 0 0 = 2 := by decide
  have hc1 : radialCoeff 2 0 1 = 1 := by decide
  rw [radialPoly_def, ite_eq_left_of_eq_true _ _ (eq_true hvalid)]
  simp [Finset.sum_range_succ, hc0, hc1]
  ring

theorem radialPoly_three_one (K : Type*) [CommRing K] :
    radialPoly K 3 1 = 3 * X ^ 3 - 2 * X := by
  have hvalid : (1 : ℤ).natAbs ≤ 3 ∧ Even (3 - (1 : ℤ).natAbs) := by decide
  have hc0 : radialCoeff 3 1 0 = 3 := by decide
  have hc1 : radialCoeff 3 1 1 = 2 := by decide
  rw [radialPoly_def, ite_eq_left_of_eq_true _ _ (eq_true hvalid)]
  simp [Finset.sum_range_succ, hc0, hc1]
  ring

/-- Parity of `radialPoly`: $R_n^m(-X) = (-1)^n R_n^m(X)$. -/
theorem radialPoly_comp_neg_X (K : Type*) [CommRing K] (n : ℕ) (m : ℤ) :
    (radialPoly K n m).comp (-X) = C ((-1 : K) ^ n) * radialPoly K n m := by
  rw [radialPoly_def]
  split_ifs with h
  · rw [Polynomial.sum_comp, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : 2 * k ≤ n := by
      have := Nat.lt_succ_iff.mp (mem_range.mp hk)
      omega
    have hpow : (-1 : K) ^ (n - 2 * k) = (-1 : K) ^ n := by
      conv_rhs => rw [show n = (n - 2 * k) + 2 * k by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, mul_one]
    rw [mul_comp, C_comp, pow_comp, X_comp, neg_eq_neg_one_mul (X : K[X]), mul_pow,
      ← map_one C, ← map_neg C, ← map_pow C, ← mul_assoc, mul_comm (C _), mul_assoc,
      ← mul_assoc (C ((-1 : K) ^ (n - 2 * k))), ← map_mul, hpow,
      ← mul_assoc (C ((-1 : K) ^ n)), ← map_mul]
  · simp

/-- Pointwise parity of `radialPoly`: $R_n^m(-r) = (-1)^n R_n^m(r)$. -/
theorem eval_neg_radialPoly (K : Type*) [CommRing K] (n : ℕ) (m : ℤ) (r : K) :
    (radialPoly K n m).eval (-r) = (-1 : K) ^ n * (radialPoly K n m).eval r := by
  simpa [eval_comp] using congrArg (eval r) (radialPoly_comp_neg_X K n m)

/-! ### Exact Coefficients, Degrees, and Leading Coefficients -/

private lemma coeff_radialSqPart_eq {K : Type*} [CommRing K] {n : ℕ} {m : ℤ}
    (hm : m.natAbs ≤ n) (he : Even (n - m.natAbs)) (j : ℕ) :
    (radialSqPart K n m).coeff j =
      if j ≤ (n - m.natAbs) / 2 then
        (-1 : K) ^ ((n - m.natAbs) / 2 - j) *
          (radialCoeff n m.natAbs ((n - m.natAbs) / 2 - j) : K)
      else 0 := by
  set p := (n - m.natAbs) / 2
  rw [radialSqPart_def, ite_eq_left_of_eq_true _ _ (eq_true ⟨hm, he⟩), finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hj : j ≤ p
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hj), Finset.sum_eq_single (p - j)]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    · intro k hk hne
      have hkp : k ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    · intro hnot
      exfalso
      exact hnot (mem_range.mpr (by omega))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hj), Finset.sum_eq_zero]
    intro k hk
    have hkp : k ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- Coefficient extraction for `radialPoly`: the coefficient of $X^d$ vanishes unless
$d \le n$ and $n - d$ is even with $(n - d)/2 \le (n - |m|)/2$. -/
theorem coeff_radialPoly {K : Type*} [CommRing K] (n : ℕ) (m : ℤ) (d : ℕ) :
    (radialPoly K n m).coeff d =
      if m.natAbs ≤ n ∧ Even (n - m.natAbs) ∧ d ≤ n ∧ Even (n - d) ∧
          (n - d) / 2 ≤ (n - m.natAbs) / 2 then
        (-1 : K) ^ ((n - d) / 2) * (radialCoeff n m.natAbs ((n - d) / 2) : K)
      else 0 := by
  rw [radialPoly_def]
  by_cases hvalid : m.natAbs ≤ n ∧ Even (n - m.natAbs)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hvalid), finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    by_cases hd : d ≤ n ∧ Even (n - d) ∧ (n - d) / 2 ≤ (n - m.natAbs) / 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hvalid.1, hvalid.2, hd.1, hd.2.1, hd.2.2⟩)]
      rw [Finset.sum_eq_single ((n - d) / 2)]
      · have hkd : n - 2 * ((n - d) / 2) = d := by
          obtain ⟨t, ht⟩ := hd.2.1
          omega
        rw [ite_eq_left_of_eq_true _ _ (eq_true hkd.symm)]
      · intro k hk hne
        have hkp : k ≤ (n - m.natAbs) / 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have hkn : 2 * k ≤ n := by omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      · intro hnot
        exfalso
        exact hnot (mem_range.mpr (by omega))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by tauto)), Finset.sum_eq_zero]
      intro k hk
      have hkp : k ≤ (n - m.natAbs) / 2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hkn : 2 * k ≤ n := by omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
      intro heq
      apply hd
      refine ⟨by omega, ⟨k, by omega⟩, by omega⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hvalid), coeff_zero,
      ite_eq_right_of_eq_false _ _ (eq_false (by tauto))]

/-- Degree bound for `radialSqPart`: $\deg P_n^{|m|} \le (n - |m|)/2$. -/
theorem natDegree_radialSqPart_le (K : Type*) [CommRing K] (n : ℕ) (m : ℤ) :
    (radialSqPart K n m).natDegree ≤ (n - m.natAbs) / 2 := by
  rw [radialSqPart_def]
  split_ifs
  · refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · simp

/-- Exact degree of `radialSqPart` over any characteristic-zero nontrivial ring. -/
theorem natDegree_radialSqPart (K : Type*) [CommRing K] [CharZero K]
    {n : ℕ} {m : ℤ} (hm : m.natAbs ≤ n) (he : Even (n - m.natAbs)) :
    (radialSqPart K n m).natDegree = (n - m.natAbs) / 2 := by
  refine le_antisymm (natDegree_radialSqPart_le K n m) ?_
  refine le_natDegree_of_ne_zero ?_
  rw [coeff_radialSqPart_eq hm he, ite_eq_left_of_eq_true _ _ (eq_true le_rfl),
    Nat.sub_self, pow_zero, one_mul, radialCoeff_zero_idx hm he]
  exact Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_trans (Nat.div_le_self _ 2)
    (Nat.sub_le n _))).ne'

/-- Degree bound for `radialPoly`: $\deg R_n^{|m|} \le n$. -/
theorem natDegree_radialPoly_le (K : Type*) [CommRing K] (n : ℕ) (m : ℤ) :
    (radialPoly K n m).natDegree ≤ n := by
  rw [radialPoly_def]
  split_ifs
  · refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · simp

/-- Coefficient of $X^n$ in `radialPoly K n m` equals $\binom{n}{(n-|m|)/2}$ in the valid
regime. -/
theorem coeff_radialPoly_self (K : Type*) [CommRing K] {n : ℕ} {m : ℤ}
    (hm : m.natAbs ≤ n) (he : Even (n - m.natAbs)) :
    (radialPoly K n m).coeff n = (n.choose ((n - m.natAbs) / 2) : K) := by
  rw [coeff_radialPoly,
    ite_eq_left_of_eq_true _ _ (eq_true ⟨hm, he, le_rfl, by simp, by simp⟩)]
  simp [radialCoeff_zero_idx hm he]

/-- Exact `natDegree` of `radialPoly` over any characteristic-zero ring: $\deg R_n^m = n$. -/
theorem natDegree_radialPoly (K : Type*) [CommRing K] [CharZero K]
    {n : ℕ} {m : ℤ} (hm : m.natAbs ≤ n) (he : Even (n - m.natAbs)) :
    (radialPoly K n m).natDegree = n := by
  refine le_antisymm (natDegree_radialPoly_le K n m) ?_
  refine le_natDegree_of_ne_zero ?_
  rw [coeff_radialPoly_self K hm he]
  exact Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_trans (Nat.div_le_self _ 2)
    (Nat.sub_le n _))).ne'

/-- Exact `degree` of `radialPoly` over any characteristic-zero ring: $\deg R_n^m = n$. -/
theorem degree_radialPoly (K : Type*) [CommRing K] [CharZero K]
    {n : ℕ} {m : ℤ} (hm : m.natAbs ≤ n) (he : Even (n - m.natAbs)) :
    (radialPoly K n m).degree = n := by
  have hne : radialPoly K n m ≠ 0 := by
    intro h0
    have hc := coeff_radialPoly_self K hm he
    rw [h0, coeff_zero] at hc
    exact (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_trans (Nat.div_le_self _ 2)
      (Nat.sub_le n _))).ne') hc.symm
  rw [degree_eq_natDegree hne, natDegree_radialPoly K hm he]

/-- Exact leading coefficient of `radialPoly`: $\binom{n}{(n-|m|)/2}$. -/
theorem leadingCoeff_radialPoly (K : Type*) [CommRing K] [CharZero K]
    {n : ℕ} {m : ℤ} (hm : m.natAbs ≤ n) (he : Even (n - m.natAbs)) :
    (radialPoly K n m).leadingCoeff = (n.choose ((n - m.natAbs) / 2) : K) := by
  rw [leadingCoeff, natDegree_radialPoly K hm he, coeff_radialPoly_self K hm he]

/-! ### Kintner Three-Term Recurrence -/

private lemma radialCoeff_step_zero {n q p : ℕ} (hqn : q < n) (hnq : n - q = 2 * p)
    (hp : 1 ≤ p) :
    radialCoeff n q 0 =
      radialCoeff (n - 1) ((q : ℤ) - 1).natAbs 0 +
        radialCoeff (n - 1) (q + 1) 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have hn2p : n = 2 * p := by omega
    have hq1 : (((0 : ℕ) : ℤ) - 1).natAbs = 1 := by decide
    have he1 : Even (n - 1 - 1) := ⟨p - 1, by omega⟩
    have hd1 : (n - 1 - 1) / 2 = p - 1 := by omega
    rw [hq1, show (0 : ℕ) + 1 = 1 by rfl, radialCoeff_zero_idx (by omega) ⟨p, by omega⟩,
      radialCoeff_zero_idx (by omega) he1,
      show (n - 0) / 2 = p by omega, hd1, ← two_mul, hn2p]
    exact choose_two_mul_eq_two_mul p hp
  · have hq1 : ((q : ℤ) - 1).natAbs = q - 1 := by omega
    have he1 : Even (n - 1 - (q - 1)) := ⟨p, by omega⟩
    have he2 : Even (n - 1 - (q + 1)) := ⟨p - 1, by omega⟩
    have hpas := Nat.choose_succ_succ (n - 1) (p - 1)
    simp only [Nat.succ_eq_add_one] at hpas
    rw [show n - 1 + 1 = n by omega, show p - 1 + 1 = p by omega, add_comm] at hpas
    rw [hq1, radialCoeff_zero_idx (by omega) ⟨p, by omega⟩,
      radialCoeff_zero_idx (by omega) he1, radialCoeff_zero_idx (by omega) he2,
      show (n - q) / 2 = p by omega, show (n - 1 - (q - 1)) / 2 = p by omega,
      show (n - 1 - (q + 1)) / 2 = p - 1 by omega]
    exact hpas

private lemma radialCoeff_step_succ {n q p k : ℕ} (hqn : q < n) (hnq : n - q = 2 * p)
    (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    radialCoeff n q k =
      radialCoeff (n - 2) q (k - 1) +
        radialCoeff (n - 1) ((q : ℤ) - 1).natAbs k +
        radialCoeff (n - 1) (q + 1) k := by
  have he : Even (n - q) := ⟨p, by omega⟩
  have he2 : Even (n - 2 - q) := ⟨p - 1, by omega⟩
  have hdiv : (n - q) / 2 = p := by omega
  have hdiv2 : (n - 2 - q) / 2 = p - 1 := by omega
  rw [radialCoeff_of_valid hqn.le he (by omega),
    radialCoeff_of_valid (by omega) he2 (by omega), hdiv, hdiv2]
  have hpas := Nat.choose_succ_succ (n - 1 - k) (k - 1)
  simp only [Nat.succ_eq_add_one] at hpas
  rw [show (n - 1 - k) + 1 = n - k by omega, show (k - 1) + 1 = k by omega, add_comm] at hpas
  have hsub2 : n - 2 - (k - 1) = n - 1 - k := by omega
  have hsub3 : n - 2 - 2 * (k - 1) = n - 2 * k := by omega
  have hsub4 : p - 1 - (k - 1) = p - k := by omega
  rw [hsub2, hsub3, hsub4, hpas, add_mul]
  rcases eq_or_ne q 0 with rfl | hq0
  · have hq1 : (((0 : ℕ) : ℤ) - 1).natAbs = 1 := by decide
    rw [hq1]
    rcases eq_or_lt_of_le hkp with rfl | hklt
    · have hnot : ¬ (1 ≤ n - 1 ∧ Even (n - 1 - 1) ∧ k ≤ (n - 1 - 1) / 2) := by omega
      simp [radialCoeff_of_not_valid hnot,
        Nat.choose_eq_zero_of_lt (by omega : n - 1 - k < k)]
    · have he1 : Even (n - 1 - 1) := ⟨p - 1, by omega⟩
      have hd1 : (n - 1 - 1) / 2 = p - 1 := by omega
      rw [radialCoeff_of_valid (by omega) he1 (by omega), hd1]
      have hn2k : n - 2 * k = 2 * (p - k) := by omega
      have hmid : (n - 2 * k).choose (p - k) = 2 * (n - 1 - 2 * k).choose (p - 1 - k) := by
        rw [hn2k, choose_two_mul_eq_two_mul (p - k) (by omega),
          show 2 * (p - k) - 1 = n - 1 - 2 * k by omega,
          show p - k - 1 = p - 1 - k by omega]
      rw [hmid]
      ring
  · have hq1 : ((q : ℤ) - 1).natAbs = q - 1 := by omega
    have he1 : Even (n - 1 - (q - 1)) := ⟨p, by omega⟩
    have hd1 : (n - 1 - (q - 1)) / 2 = p := by omega
    rw [hq1, radialCoeff_of_valid (by omega) he1 (by omega), hd1]
    rcases eq_or_lt_of_le hkp with rfl | hklt
    · have hnot : ¬ (q + 1 ≤ n - 1 ∧ Even (n - 1 - (q + 1)) ∧ k ≤ (n - 1 - (q + 1)) / 2) := by
        omega
      rw [radialCoeff_of_not_valid hnot]
      simp
      ring
    · have he3 : Even (n - 1 - (q + 1)) := ⟨p - 1, by omega⟩
      have hd3 : (n - 1 - (q + 1)) / 2 = p - 1 := by omega
      rw [radialCoeff_of_valid (by omega) he3 (by omega), hd3]
      have hpas2 := Nat.choose_succ_succ (n - 1 - 2 * k) (p - 1 - k)
      simp only [Nat.succ_eq_add_one] at hpas2
      rw [show (n - 1 - 2 * k) + 1 = n - 2 * k by omega,
        show (p - 1 - k) + 1 = p - k by omega, add_comm] at hpas2
      rw [hpas2, mul_add]
      ring

private lemma coeff_radialPoly_of_valid {n d : ℕ} {m : ℤ}
    (hm : m.natAbs ≤ n) (hem : Even (n - m.natAbs)) (hd : d ≤ n) (hed : Even (n - d))
    (hle : (n - d) / 2 ≤ (n - m.natAbs) / 2) :
    (radialPoly ℤ n m).coeff d =
      (-1 : ℤ) ^ ((n - d) / 2) * (radialCoeff n m.natAbs ((n - d) / 2) : ℤ) := by
  rw [coeff_radialPoly, ite_eq_left_of_eq_true _ _ (eq_true ⟨hm, hem, hd, hed, hle⟩)]

private lemma coeff_radialPoly_of_not_valid {n d : ℕ} {m : ℤ}
    (h : ¬ (m.natAbs ≤ n ∧ Even (n - m.natAbs) ∧ d ≤ n ∧ Even (n - d) ∧
      (n - d) / 2 ≤ (n - m.natAbs) / 2)) :
    (radialPoly ℤ n m).coeff d = 0 := by
  rw [coeff_radialPoly, ite_eq_right_of_eq_false _ _ (eq_false h)]

private lemma radialPoly_recurrence_nat_int {n q : ℕ} (hn : 2 ≤ n) :
    radialPoly ℤ n (q : ℤ) =
      X * (radialPoly ℤ (n - 1) ((q : ℤ) - 1) + radialPoly ℤ (n - 1) ((q : ℤ) + 1)) -
        radialPoly ℤ (n - 2) (q : ℤ) := by
  rcases Nat.lt_trichotomy q n with hqn | hqn_eq | hnq
  · by_cases he : Even (n - q)
    · obtain ⟨p, hp⟩ := he
      have hnq2 : n - q = 2 * p := by omega
      have hp1 : 1 ≤ p := by omega
      ext d
      simp only [coeff_sub]
      by_cases hd : d ≤ n ∧ Even (n - d)
      · obtain ⟨k, hk⟩ := hd.2
        have hnk : (n - d) / 2 = k := by omega
        by_cases hkp : k ≤ p
        · rcases eq_or_ne k 0 with rfl | hk0
          · have hdn : d = n := by omega
            subst d
            have hn0 : n = (n - 1) + 1 := by omega
            have hLHS : (radialPoly ℤ n (q : ℤ)).coeff n =
                (radialCoeff n q 0 : ℤ) := by
              rw [coeff_radialPoly_of_valid (by omega) ⟨p, hp⟩ le_rfl ⟨0, by omega⟩
                (by simp)]
              simp
            have hRHS1 : (radialPoly ℤ (n - 1) ((q : ℤ) - 1)).coeff (n - 1) =
                (radialCoeff (n - 1) ((q : ℤ) - 1).natAbs 0 : ℤ) := by
              have hle1 : ((q : ℤ) - 1).natAbs ≤ n - 1 := by omega
              have he1 : Even (n - 1 - ((q : ℤ) - 1).natAbs) := by
                rcases eq_or_ne q 0 with rfl | hq0
                · refine ⟨p - 1, ?_⟩
                  rw [show (((0 : ℕ) : ℤ) - 1).natAbs = 1 by decide]
                  omega
                · refine ⟨p, ?_⟩
                  rw [show ((q : ℤ) - 1).natAbs = q - 1 by omega]
                  omega
              rw [coeff_radialPoly_of_valid hle1 he1 le_rfl ⟨0, by omega⟩ (by simp)]
              simp
            have hRHS2 : (radialPoly ℤ (n - 1) ((q : ℤ) + 1)).coeff (n - 1) =
                (radialCoeff (n - 1) (q + 1) 0 : ℤ) := by
              have habs : ((q : ℤ) + 1).natAbs = q + 1 := by omega
              have he2 : Even (n - 1 - (q + 1)) := ⟨p - 1, by omega⟩
              rw [coeff_radialPoly_of_valid (by omega) he2 le_rfl ⟨0, by omega⟩
                (by simp), habs]
              simp
            have hRHS3 : (radialPoly ℤ (n - 2) (q : ℤ)).coeff n = 0 :=
              coeff_radialPoly_of_not_valid (by omega)
            rw [hn0, coeff_X_mul, coeff_add, ← hn0, hLHS, hRHS1, hRHS2, hRHS3, sub_zero]
            exact_mod_cast radialCoeff_step_zero hqn hnq2 hp1
          · have hLHS : (radialPoly ℤ n (q : ℤ)).coeff d =
                (-1 : ℤ) ^ k * (radialCoeff n q k : ℤ) := by
              rw [coeff_radialPoly_of_valid (by omega) ⟨p, hp⟩ hd.1 hd.2 (by omega),
                hnk, Int.natAbs_natCast]
            rcases eq_or_ne d 0 with rfl | hd0
            · have hq0 : q = 0 := by omega
              have hkp_eq : k = p := by omega
              subst hq0 hkp_eq
              have hRHS3 : (radialPoly ℤ (n - 2) ((0 : ℕ) : ℤ)).coeff 0 =
                  (-1 : ℤ) ^ (k - 1) * (radialCoeff (n - 2) 0 (k - 1) : ℤ) := by
                have he2 : Even (n - 2 - 0) := ⟨k - 1, by omega⟩
                have hd2 : (n - 2 - 0) / 2 = k - 1 := by omega
                rw [coeff_radialPoly_of_valid (by omega) he2 (Nat.zero_le _) he2 (by omega),
                  hd2, Int.natAbs_natCast]
              have hc1 : radialCoeff n 0 k = 1 := by
                rw [radialCoeff_of_valid (by omega) ⟨k, by omega⟩ (by omega),
                  show (n - 0) / 2 = k by omega, Nat.sub_self, show n - k = k by omega,
                  show n - 2 * k = 0 by omega, Nat.choose_self, Nat.choose_zero_right]
              have hc2 : radialCoeff (n - 2) 0 (k - 1) = 1 := by
                rw [radialCoeff_of_valid (by omega) ⟨k - 1, by omega⟩ (by omega),
                  show (n - 2 - 0) / 2 = k - 1 by omega, Nat.sub_self,
                  show n - 2 - (k - 1) = k - 1 by omega, show n - 2 - 2 * (k - 1) = 0 by omega,
                  Nat.choose_self, Nat.choose_zero_right]
              have hkpow : (-1 : ℤ) ^ k = -((-1 : ℤ) ^ (k - 1)) := by
                conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
                ring
              rw [coeff_X_mul_zero, hLHS, hRHS3, hc1, hc2, hkpow]
              ring
            · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
              have hdsub : (n - 1 - d') / 2 = k := by omega
              have he_d1 : Even (n - 1 - d') := ⟨k, by omega⟩
              have hRHS1 : (radialPoly ℤ (n - 1) ((q : ℤ) - 1)).coeff d' =
                  (-1 : ℤ) ^ k * (radialCoeff (n - 1) ((q : ℤ) - 1).natAbs k : ℤ) := by
                have hle1 : ((q : ℤ) - 1).natAbs ≤ n - 1 := by omega
                have he1 : Even (n - 1 - ((q : ℤ) - 1).natAbs) := by
                  rcases eq_or_ne q 0 with rfl | hq0
                  · refine ⟨p - 1, ?_⟩
                    rw [show (((0 : ℕ) : ℤ) - 1).natAbs = 1 by decide]
                    omega
                  · refine ⟨p, ?_⟩
                    rw [show ((q : ℤ) - 1).natAbs = q - 1 by omega]
                    omega
                by_cases hk_le1 : k ≤ (n - 1 - ((q : ℤ) - 1).natAbs) / 2
                · rw [coeff_radialPoly_of_valid hle1 he1 (by omega) he_d1 (by omega), hdsub]
                · have hq0 : q = 0 := by
                    by_contra hq0
                    rw [show ((q : ℤ) - 1).natAbs = q - 1 by omega] at hk_le1
                    omega
                  have hkpeq : k = p := by omega
                  subst hq0 hkpeq
                  rw [coeff_radialPoly_of_not_valid (by omega),
                    radialCoeff_of_not_valid (by omega)]
                  simp
              have hRHS2 : (radialPoly ℤ (n - 1) ((q : ℤ) + 1)).coeff d' =
                  (-1 : ℤ) ^ k * (radialCoeff (n - 1) (q + 1) k : ℤ) := by
                have habs : ((q : ℤ) + 1).natAbs = q + 1 := by omega
                have he2 : Even (n - 1 - (q + 1)) := ⟨p - 1, by omega⟩
                by_cases hk_le2 : k ≤ (n - 1 - (q + 1)) / 2
                · rw [coeff_radialPoly_of_valid (by omega) he2 (by omega) he_d1 (by omega),
                    habs, hdsub]
                · rw [coeff_radialPoly_of_not_valid (by omega),
                    radialCoeff_of_not_valid (by omega)]
                  simp
              have hRHS3 : (radialPoly ℤ (n - 2) (q : ℤ)).coeff (d' + 1) =
                  -((-1 : ℤ) ^ k * (radialCoeff (n - 2) q (k - 1) : ℤ)) := by
                have he2 : Even (n - 2 - q) := ⟨p - 1, by omega⟩
                have he_d2 : Even (n - 2 - (d' + 1)) := ⟨k - 1, by omega⟩
                have hdsub2 : (n - 2 - (d' + 1)) / 2 = k - 1 := by omega
                have hkpow : (-1 : ℤ) ^ (k - 1) = -((-1 : ℤ) ^ k) := by
                  conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
                  ring
                rw [coeff_radialPoly_of_valid (by omega) he2 (by omega) he_d2 (by omega),
                  Int.natAbs_natCast, hdsub2, hkpow]
                ring
              rw [coeff_X_mul, coeff_add, hLHS, hRHS1, hRHS2, hRHS3, sub_neg_eq_add]
              have hstep := congrArg (fun x : ℕ ↦ (-1 : ℤ) ^ k * (x : ℤ))
                (radialCoeff_step_succ hqn hnq2 (by omega) hkp)
              push_cast at hstep
              linarith
        · have hLHS : (radialPoly ℤ n (q : ℤ)).coeff d = 0 :=
            coeff_radialPoly_of_not_valid (by omega)
          have hRHS3 : (radialPoly ℤ (n - 2) (q : ℤ)).coeff d = 0 :=
            coeff_radialPoly_of_not_valid (by omega)
          rcases eq_or_ne d 0 with rfl | hd0
          · rw [hLHS, coeff_X_mul_zero, hRHS3, sub_zero]
          · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
            have hRHS1 : (radialPoly ℤ (n - 1) ((q : ℤ) - 1)).coeff d' = 0 := by
              refine coeff_radialPoly_of_not_valid fun ⟨_, _, _, _, hbad⟩ ↦ ?_
              rcases eq_or_ne q 0 with rfl | hq0
              · change _ ≤ (n - 1 - 1) / 2 at hbad; omega
              · rw [show ((q : ℤ) - 1).natAbs = q - 1 by omega] at hbad; omega
            have hRHS2 : (radialPoly ℤ (n - 1) ((q : ℤ) + 1)).coeff d' = 0 := by
              refine coeff_radialPoly_of_not_valid fun ⟨_, _, _, _, hbad⟩ ↦ ?_
              rw [show ((q : ℤ) + 1).natAbs = q + 1 by omega] at hbad; omega
            rw [hLHS, coeff_X_mul, coeff_add, hRHS1, hRHS2, hRHS3, add_zero, sub_zero]
      · have hLHS : (radialPoly ℤ n (q : ℤ)).coeff d = 0 :=
          coeff_radialPoly_of_not_valid (by tauto)
        have hRHS3 : (radialPoly ℤ (n - 2) (q : ℤ)).coeff d = 0 := by
          refine coeff_radialPoly_of_not_valid fun ⟨_, _, hd2, he2, _⟩ ↦ hd ⟨by omega, ?_⟩
          rw [show n - d = (n - 2 - d) + 2 by omega, Nat.even_add]
          simpa using he2
        rcases eq_or_ne d 0 with rfl | hd0
        · rw [hLHS, coeff_X_mul_zero, hRHS3, sub_zero]
        · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd0
          have hR : ∀ m : ℤ, (radialPoly ℤ (n - 1) m).coeff d' = 0 := fun m ↦ by
            refine coeff_radialPoly_of_not_valid fun ⟨_, _, hd1, he1, _⟩ ↦ hd ⟨by omega, ?_⟩
            rwa [show n - (d' + 1) = n - 1 - d' by omega]
          rw [hLHS, coeff_X_mul, coeff_add, hR, hR, hRHS3, add_zero, sub_zero]
    · have h1 : ¬ ((q : ℤ).natAbs ≤ n ∧ Even (n - (q : ℤ).natAbs)) := fun h ↦ he h.2
      have h2 : ¬ ((q - 1 : ℤ).natAbs ≤ n - 1 ∧ Even (n - 1 - (q - 1 : ℤ).natAbs)) := by
        intro ⟨_, h⟩
        apply he
        rcases eq_or_ne q 0 with rfl | hq0
        · change Even (n - 1 - 1) at h
          rw [show n - 0 = (n - 2) + 2 by omega, Nat.even_add]
          simpa [show n - 1 - 1 = n - 2 by omega] using h
        · have habs : ((q : ℤ) - 1).natAbs = q - 1 := by omega
          rw [habs, show n - 1 - (q - 1) = n - q by omega] at h
          exact h
      have h3 : ¬ ((q + 1 : ℤ).natAbs ≤ n - 1 ∧ Even (n - 1 - (q + 1 : ℤ).natAbs)) := by
        intro ⟨hle, h⟩
        apply he
        have habs : ((q : ℤ) + 1).natAbs = q + 1 := by omega
        rw [habs] at hle h
        rw [show n - q = (n - 1 - (q + 1)) + 2 by omega, Nat.even_add]
        simpa using h
      have h4 : ¬ ((q : ℤ).natAbs ≤ n - 2 ∧ Even (n - 2 - (q : ℤ).natAbs)) := by
        intro ⟨hle, h⟩
        apply he
        rw [Int.natAbs_natCast] at hle h
        rw [show n - q = (n - 2 - q) + 2 by omega, Nat.even_add]
        simpa using h
      rw [radialPoly_of_not_valid ℤ h1, radialPoly_of_not_valid ℤ h2,
        radialPoly_of_not_valid ℤ h3, radialPoly_of_not_valid ℤ h4]
      simp
  · subst hqn_eq
    have hq1 : ((q : ℤ) - 1) = ((q - 1 : ℕ) : ℤ) := by omega
    have h1 : radialPoly ℤ (q - 1) ((q : ℤ) - 1) = X ^ (q - 1) := by
      rw [hq1, radialPoly_self]
    have h2 : radialPoly ℤ (q - 1) ((q : ℤ) + 1) = 0 :=
      radialPoly_of_not_valid ℤ (by omega)
    have h3 : radialPoly ℤ (q - 2) (q : ℤ) = 0 :=
      radialPoly_of_not_valid ℤ (by omega)
    rw [radialPoly_self, h1, h2, h3, add_zero, sub_zero, ← pow_succ',
      show (q - 1) + 1 = q by omega]
  · rw [radialPoly_of_not_valid ℤ (by omega), radialPoly_of_not_valid ℤ (by omega),
      radialPoly_of_not_valid ℤ (by omega), radialPoly_of_not_valid ℤ (by omega)]
    simp

private lemma radialPoly_recurrence_nat (K : Type*) [CommRing K] {n q : ℕ} (hn : 2 ≤ n) :
    radialPoly K n (q : ℤ) =
      X * (radialPoly K (n - 1) ((q : ℤ) - 1) + radialPoly K (n - 1) ((q : ℤ) + 1)) -
        radialPoly K (n - 2) (q : ℤ) := by
  have hZ := congrArg (Polynomial.map (Int.castRingHom K))
    (radialPoly_recurrence_nat_int (q := q) hn)
  simpa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
    map_radialPoly] using hZ

/-- **Kintner three-term recurrence** for `radialPoly`: unconditionally for every `n ≥ 2` and
`m : ℤ`, $R_n^m(X) = X (R_{n-1}^{|m-1|}(X) + R_{n-1}^{m+1}(X)) - R_{n-2}^m(X)$ over any
commutative ring `K`. -/
theorem radialPoly_recurrence (K : Type*) [CommRing K] {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    radialPoly K n m =
      X * (radialPoly K (n - 1) (m - 1) + radialPoly K (n - 1) (m + 1)) -
        radialPoly K (n - 2) m := by
  rcases Int.le_total 0 m with hm | hm
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    exact radialPoly_recurrence_nat K hn
  · have hm' : 0 ≤ -m := by omega
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hm'
    have hnat := radialPoly_recurrence_nat K (q := q) hn
    have hmq : m = -(q : ℤ) := by omega
    rw [hmq, radialPoly_neg, radialPoly_neg]
    have hswap1 : radialPoly K (n - 1) (-(q : ℤ) - 1) =
        radialPoly K (n - 1) ((q : ℤ) + 1) := by
      rw [show -(q : ℤ) - 1 = -((q : ℤ) + 1) by ring, radialPoly_neg]
    have hswap2 : radialPoly K (n - 1) (-(q : ℤ) + 1) =
        radialPoly K (n - 1) ((q : ℤ) - 1) := by
      rw [show -(q : ℤ) + 1 = -((q : ℤ) - 1) by ring, radialPoly_neg]
    rw [hswap1, hswap2, add_comm (radialPoly K (n - 1) ((q : ℤ) + 1))]
    exact hnat

/-! ### Shifted Jacobi Representation, Endpoint Value `R_n^m(1) = 1`, and Chebyshev Integral -/

private lemma choose_jacobi_eq_choose_zernike {n q k p : ℕ} (hn : n = q + 2 * p) (hk : k ≤ p) :
    (q + p).choose k * (n - k).choose (p - k) =
      (n - k).choose k * (n - 2 * k).choose (p - k) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ q + p by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show p - k ≤ n - k by omega)
  have h3 := choose_mul_choose_eq_factorial_div n q k (by omega) ⟨p, by omega⟩ (by omega)
  rw [show (n - q) / 2 = p by omega, show (n + q) / 2 = q + p by omega] at h3
  rw [show n - k - (p - k) = q + p by omega] at h2
  have hpos : 0 < k ! * (q + p - k)! * (p - k)! * (q + p)! := by positivity
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  calc (q + p).choose k * (n - k).choose (p - k) * (k ! * (q + p - k)! * (p - k)! * (q + p)!)
      = ((q + p).choose k * k ! * (q + p - k)!) *
          ((n - k).choose (p - k) * (p - k)! * (q + p)!) := by ring
    _ = (q + p)! * (n - k)! := by rw [h1, h2]
    _ = ((n - k).choose k * (n - 2 * k).choose (p - k) *
          (k ! * (q + p - k)! * (p - k)!)) * (q + p)! := by rw [h3]; ring
    _ = (n - k).choose k * (n - 2 * k).choose (p - k) *
          (k ! * (q + p - k)! * (p - k)! * (q + p)!) := by ring

/-- **Shifted Jacobi polynomial representation** of Zernike radial polynomials over any
characteristic-zero field `K`:
$R_n^{|m|}(X) = (-1)^{(n - |m|)/2} X^{|m|} P_{(n - |m|)/2}^{(|m|, 0)}(1 - 2 X^2)$. -/
theorem radialPoly_eq_jacobiPoly (K : Type*) [Field K] [CharZero K] {n : ℕ} {m : ℤ}
    (hm : m.natAbs ≤ n) (he : Even (n - m.natAbs)) :
    radialPoly K n m =
      C ((-1 : K) ^ ((n - m.natAbs) / 2)) * X ^ m.natAbs *
        (jacobiPoly K (m.natAbs : K) 0 ((n - m.natAbs) / 2)).comp (1 - 2 * X ^ 2) := by
  set q : ℕ := m.natAbs
  set p : ℕ := (n - q) / 2
  have hnq : n = q + 2 * p := by obtain ⟨t, ht⟩ := he; omega
  have harg : C (2 : K)⁻¹ * ((1 - 2 * X ^ 2) - 1) = -X ^ 2 := by
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    calc C (2 : K)⁻¹ * ((1 - 2 * X ^ 2) - 1)
        = (C (2 : K)⁻¹ * C 2) * (-X ^ 2) := by simp only [map_ofNat]; ring
      _ = -X ^ 2 := by rw [← map_mul, inv_mul_cancel₀ h2, map_one, one_mul]
  rw [jacobiPoly_eq_sum_sub_one, Polynomial.sum_comp, mul_sum, radialPoly_def,
    ite_eq_left_of_eq_true _ _ (eq_true ⟨hm, he⟩)]
  conv_rhs => rw [← sum_range_reflect _ (p + 1)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkp : k ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hidx : p + 1 - 1 - k = p - k := by omega
  rw [hidx, mul_comp, C_comp, pow_comp, mul_comp, C_comp, sub_comp, X_comp, one_comp, harg]
  have hnegpow :
      (-X ^ 2 : K[X]) ^ (p - k) = C ((-1 : K) ^ (p - k)) * X ^ (2 * (p - k)) := by
    rw [neg_eq_neg_one_mul (X ^ 2 : K[X]), mul_pow, ← pow_mul, ← map_one C, ← map_neg C,
      ← map_pow C]
  rw [hnegpow]
  have hcast1 : Ring.choose ((q : K) + (p : K)) (p - (p - k)) = ((q + p).choose k : K) := by
    rw [Nat.sub_sub_self hkp, ← Nat.cast_add, Ring.choose_natCast]
  have hcast2 : Ring.choose ((p : K) + (q : K) + 0 + ((p - k : ℕ) : K)) (p - k) =
      ((n - k).choose (p - k) : K) := by
    have hsum : (p : K) + (q : K) + 0 + ((p - k : ℕ) : K) = ((n - k : ℕ) : K) := by
      exact_mod_cast (by omega : p + q + 0 + (p - k) = n - k)
    rw [hsum, Ring.choose_natCast]
  rw [hcast1, hcast2, radialCoeff_of_valid hm he hkp]
  have hcho : ((q + p).choose k * (n - k).choose (p - k) : K) =
      ((n - k).choose k * (n - 2 * k).choose (p - k) : K) := by
    exact_mod_cast choose_jacobi_eq_choose_zernike hnq hkp
  have hsign : (-1 : K) ^ p * (-1 : K) ^ (p - k) = (-1 : K) ^ k := by
    rw [← pow_add, show p + (p - k) = k + 2 * (p - k) by omega, pow_add, pow_mul,
      neg_one_sq, one_pow, mul_one]
  have hpowX : X ^ q * X ^ (2 * (p - k)) = (X ^ (n - 2 * k) : K[X]) := by
    rw [← pow_add]; congr 1; omega
  symm
  calc C ((-1 : K) ^ p) * X ^ q *
        (C (((q + p).choose k : K) * ((n - k).choose (p - k) : K)) *
          (C ((-1 : K) ^ (p - k)) * X ^ (2 * (p - k))))
      = C ((-1 : K) ^ p * (-1 : K) ^ (p - k)) *
          C (((q + p).choose k * (n - k).choose (p - k) : ℕ) : K) *
            (X ^ q * X ^ (2 * (p - k))) := by
          simp only [map_mul, Nat.cast_mul]; ring
    _ = C ((-1 : K) ^ k * (((n - k).choose k * (n - 2 * k).choose (p - k) : ℕ) : K)) *
          X ^ (n - 2 * k) := by
          rw [hsign, Nat.cast_mul, hcho, ← Nat.cast_mul, hpowX, ← map_mul]

/-- Boundary normalization $R_n^{|m|}(1) = 1$ in any commutative ring `K` whenever $|m| \le n$
and $n - |m|$ is even. -/
theorem eval_one_radialPoly (K : Type*) [CommRing K] {n : ℕ} {m : ℤ}
    (hm : m.natAbs ≤ n) (he : Even (n - m.natAbs)) :
    (radialPoly K n m).eval 1 = 1 := by
  have hQ : (radialPoly ℚ n m).eval 1 = 1 := by
    rw [radialPoly_eq_jacobiPoly ℚ hm he, eval_mul, eval_mul, eval_C, eval_pow, eval_X,
      one_pow, mul_one, eval_comp]
    simp only [eval_sub, eval_one, eval_mul, eval_ofNat, eval_pow, eval_X, one_pow, mul_one]
    rw [show (1 : ℚ) - 2 = -1 by norm_num, eval_neg_one_jacobiPoly, zero_add,
      Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow]
  have hZ : (radialPoly ℤ n m).eval 1 = 1 := by
    apply Int.cast_injective (α := ℚ)
    have hmap := congrArg (eval (1 : ℚ)) (map_radialPoly (Int.castRingHom ℚ) n m)
    rw [eval_map, ← (Int.castRingHom ℚ).map_one, eval₂_hom] at hmap
    simpa [hQ] using hmap
  have hK := congrArg (eval (1 : K)) (map_radialPoly (Int.castRingHom K) n m)
  rw [eval_map, ← (Int.castRingHom K).map_one, eval₂_hom, hZ, map_one] at hK
  exact hK.symm

private lemma integral_cos_int_mul_two_pi (m : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * θ) =
      if m = 0 then 2 * Real.pi else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hint := intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) hmR
      (a := (0 : ℝ)) (b := 2 * Real.pi)
    rw [mul_zero, integral_cos, show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℤ) : ℝ) * Real.pi by
      push_cast; ring, Real.sin_int_mul_pi, Real.sin_zero, sub_zero, smul_zero] at hint
    exact hint

private lemma cos_int_mul_cos_eq (m : ℤ) (θ : ℝ) :
    2 * Real.cos θ * Real.cos ((m : ℝ) * θ) =
      Real.cos (((m - 1 : ℤ) : ℝ) * θ) + Real.cos (((m + 1 : ℤ) : ℝ) * θ) := by
  have hsub : ((m - 1 : ℤ) : ℝ) * θ = (m : ℝ) * θ - θ := by push_cast; ring
  have hadd : ((m + 1 : ℤ) : ℝ) * θ = (m : ℝ) * θ + θ := by push_cast; ring
  rw [hsub, hadd, Real.cos_sub, Real.cos_add]
  ring

/-- **Janssen's Chebyshev second-kind integral formula** for Zernike radial polynomials:
$R_n^{|m|}(r) = \frac{1}{2\pi} \int_0^{2\pi} U_n(r \cos\theta) \cos(m\theta)\,d\theta$ for every
$n \in \mathbb{N}$, $m \in \mathbb{Z}$, and $r \in \mathbb{R}$ (automatically vanishing outside the
valid $|m| \le n$, $n - |m|$ even regime). -/
theorem eval_radialPoly_eq_integral_chebyshevU (n : ℕ) (m : ℤ) (r : ℝ) :
    (radialPoly ℝ n m).eval r =
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Chebyshev.U ℝ (n : ℤ)).eval (r * Real.cos θ) * Real.cos ((m : ℝ) * θ) := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    rcases n with _ | _ | n'
    · have h0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (Chebyshev.U ℝ 0).eval (r * Real.cos θ) * Real.cos ((m : ℝ) * θ) =
          if m = 0 then 2 * Real.pi else 0 := by
        simpa using integral_cos_int_mul_two_pi m
      rw [Nat.cast_zero, h0]
      split_ifs with hm
      · subst hm
        simp only [radialPoly_zero_zero, eval_one]
        exact (inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)).symm
      · rw [mul_zero, radialPoly_of_not_valid ℝ (by omega), eval_zero]
    · have h1 : (fun θ : ℝ ↦
            (Chebyshev.U ℝ 1).eval (r * Real.cos θ) * Real.cos ((m : ℝ) * θ)) =
          fun θ : ℝ ↦ r * (Real.cos (((m - 1 : ℤ) : ℝ) * θ) +
            Real.cos (((m + 1 : ℤ) : ℝ) * θ)) := by
        ext θ
        simp only [Chebyshev.U_one, eval_mul, eval_ofNat, eval_X]
        linear_combination r * cos_int_mul_cos_eq m θ
      have hc1 : Continuous fun θ : ℝ ↦ Real.cos (((m - 1 : ℤ) : ℝ) * θ) := by fun_prop
      have hc2 : Continuous fun θ : ℝ ↦ Real.cos (((m + 1 : ℤ) : ℝ) * θ) := by fun_prop
      rw [Nat.cast_one, h1, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
        integral_cos_int_mul_two_pi (m - 1), integral_cos_int_mul_two_pi (m + 1)]
      rcases eq_or_ne m 1 with rfl | hm1
      · simp
        field_simp
      · rcases eq_or_ne m (-1) with rfl | hmn1
        · rw [← radialPoly_neg, neg_neg, radialPoly_one_one, eval_X]
          simp
          field_simp
        · rw [radialPoly_of_not_valid ℝ (by rintro ⟨hle, k, hk⟩; omega), eval_zero]
          simp [sub_eq_zero.not.mpr hm1, show m + 1 ≠ 0 by omega]
    · have hrec := congrArg (eval r) (radialPoly_recurrence ℝ (show 2 ≤ n' + 2 by omega) m)
      have hn1 : n' + 2 - 1 = n' + 1 := rfl
      simp only [eval_sub, eval_mul, eval_X, eval_add, hn1, Nat.add_sub_cancel] at hrec
      rw [hrec, ih (n' + 1) (by omega) (m - 1), ih (n' + 1) (by omega) (m + 1),
        ih n' (by omega) m]
      have hU : ∀ θ : ℝ,
          (Chebyshev.U ℝ ((n' + 2 : ℕ) : ℤ)).eval (r * Real.cos θ) * Real.cos ((m : ℝ) * θ) =
            r * ((Chebyshev.U ℝ ((n' + 1 : ℕ) : ℤ)).eval (r * Real.cos θ) *
              Real.cos (((m - 1 : ℤ) : ℝ) * θ)) +
            r * ((Chebyshev.U ℝ ((n' + 1 : ℕ) : ℤ)).eval (r * Real.cos θ) *
              Real.cos (((m + 1 : ℤ) : ℝ) * θ)) -
            (Chebyshev.U ℝ (n' : ℤ)).eval (r * Real.cos θ) * Real.cos ((m : ℝ) * θ) := by
        intro θ
        have hu := congrArg (eval (r * Real.cos θ)) (Chebyshev.U_add_two ℝ (n' : ℤ))
        simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hu
        have hcos := cos_int_mul_cos_eq m θ
        rw [show ((n' + 2 : ℕ) : ℤ) = (n' : ℤ) + 2 by push_cast; ring,
          show ((n' + 1 : ℕ) : ℤ) = (n' : ℤ) + 1 by push_cast; ring, hu]
        linear_combination (Chebyshev.U ℝ ((n' : ℤ) + 1)).eval (r * Real.cos θ) * r * hcos
      have hi1 : IntervalIntegrable (fun θ : ℝ ↦
          (Chebyshev.U ℝ ((n' + 1 : ℕ) : ℤ)).eval (r * Real.cos θ) *
            Real.cos (((m - 1 : ℤ) : ℝ) * θ)) MeasureTheory.volume 0 (2 * Real.pi) :=
        ((Polynomial.continuous (Chebyshev.U ℝ _)).comp
          (continuous_const.mul Real.continuous_cos) |>.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ : ℝ ↦
          (Chebyshev.U ℝ ((n' + 1 : ℕ) : ℤ)).eval (r * Real.cos θ) *
            Real.cos (((m + 1 : ℤ) : ℝ) * θ)) MeasureTheory.volume 0 (2 * Real.pi) :=
        ((Polynomial.continuous (Chebyshev.U ℝ _)).comp
          (continuous_const.mul Real.continuous_cos) |>.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun θ : ℝ ↦
          (Chebyshev.U ℝ (n' : ℤ)).eval (r * Real.cos θ) *
            Real.cos ((m : ℝ) * θ)) MeasureTheory.volume 0 (2 * Real.pi) :=
        ((Polynomial.continuous (Chebyshev.U ℝ _)).comp
          (continuous_const.mul Real.continuous_cos) |>.mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      simp_rw [hU]
      rw [intervalIntegral.integral_sub ((hi1.const_mul r).add (hi2.const_mul r)) hi3,
        intervalIntegral.integral_add (hi1.const_mul r) (hi2.const_mul r),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring

/-! ### Upstream Bridges to `Polynomial.zernikeRadial` and `Real.radialZernikePoly` -/

/-- Exact agreement between `Zernike.radialPoly ℝ n m` and
`Polynomial.zernikeRadial n m.natAbs`. -/
theorem radialPoly_eq_polynomial_zernikeRadial (n : ℕ) (m : ℤ) :
    radialPoly ℝ n m = Polynomial.zernikeRadial n m.natAbs := by
  by_cases h : m.natAbs ≤ n ∧ Even (n - m.natAbs)
  · rw [radialPoly_eq_jacobiPoly ℝ h.1 h.2,
      Polynomial.zernikeRadial_eq_jacobiPoly h.1 (Nat.even_iff.mp h.2)]
    set k : ℕ := (n - m.natAbs) / 2
    have hcomp :
        (Polynomial.jacobiPoly ℝ (m.natAbs : ℝ) 0 k).comp (1 - 2 * X ^ 2) =
          C ((-1 : ℝ) ^ k) *
            (Polynomial.jacobiPoly ℝ 0 (m.natAbs : ℝ) k).comp (2 * X ^ 2 - 1) := by
      have harg : (1 - 2 * X ^ 2 : ℝ[X]) = (-X).comp (2 * X ^ 2 - 1) := by
        simp [neg_comp, X_comp]
      rw [harg, ← Polynomial.comp_assoc, Polynomial.jacobiPoly_comp_neg_X, Polynomial.mul_comp,
        Polynomial.C_comp]
    rw [hcomp]
    have hneg2 : C ((-1 : ℝ) ^ k) * X ^ m.natAbs * C ((-1 : ℝ) ^ k) =
        C ((-1 : ℝ) ^ (2 * k)) * X ^ m.natAbs := by
      calc C ((-1 : ℝ) ^ k) * X ^ m.natAbs * C ((-1 : ℝ) ^ k)
          = C ((-1 : ℝ) ^ k) * C ((-1 : ℝ) ^ k) * X ^ m.natAbs := by ring
        _ = C ((-1 : ℝ) ^ (2 * k)) * X ^ m.natAbs := by
            rw [← map_mul, ← pow_add, ← two_mul]
    rw [← mul_assoc, hneg2, pow_mul, neg_one_sq, one_pow, map_one, one_mul]
  · rw [radialPoly_of_not_valid ℝ h,
      Polynomial.zernikeRadial_of_not (fun h' ↦ h ⟨h'.1, Nat.even_iff.mpr h'.2⟩)]

/-- Exact pointwise agreement between `(Zernike.radialPoly ℝ n m).eval r` and
`Real.radialZernikePoly n m.natAbs r` whenever $|m| \le n$ and $n - |m|$ is even. -/
theorem eval_radialPoly_eq_real_radialZernikePoly {n : ℕ} {m : ℤ}
    (hm : m.natAbs ≤ n) (he : Even (n - m.natAbs)) (r : ℝ) :
    (radialPoly ℝ n m).eval r = Real.radialZernikePoly n m.natAbs r := by
  set k : ℕ := (n - m.natAbs) / 2
  set l : ℕ := k + m.natAbs
  have ⟨t, ht⟩ := he
  have hkl : k ≤ l := Nat.le_add_right k m.natAbs
  have hsum : k + l = n := by dsimp [k, l]; omega
  have hdiff : l - k = m.natAbs := by dsimp [k, l]; omega
  rw [← hsum, ← hdiff, Real.radialZernikePoly_eq_jacobiPoly hkl r, hsum, hdiff,
    radialPoly_eq_jacobiPoly ℝ hm he, eval_mul, eval_mul, eval_C, eval_pow, eval_X, eval_comp,
    eval_sub, eval_one, eval_mul, eval_ofNat, eval_pow, eval_X]

end Zernike
