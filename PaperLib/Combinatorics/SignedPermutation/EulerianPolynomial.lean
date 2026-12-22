module

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import PaperLib.Combinatorics.Derangements.ParametrizedEulerian
public import PaperLib.Combinatorics.SignedPermutation.Eulerian
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Type B Eulerian Numbers, Type B Eulerian Polynomials, and Real-Rootedness

This module develops the Type B Eulerian numbers $B(m, k)$ (`Nat.eulerianNumberB :=
SignedPerm.eulerianB`) and Type B Eulerian polynomials
$B_m(X) = \sum_{k = 0}^m B(m, k) X^k \in R[X]$ introduced by Brenti (*$q$-Eulerian polynomials
arising from Coxeter groups*, European J. Combin. 15, 1994, 417–441) and further studied by
Chen, Tang, and Zhao (*Derangement polynomials and excedances of type B*, Electron. J. Combin.
16, 2009, #R15).

We expose the boundary values, strict interior positivity, palindromic symmetry, and row-sum
identity $\sum_{k=0}^m B(m, k) = 2^m m!$ for $B(m, k)$ via `SignedPerm.eulerianB`; prove
functoriality, degree, monicity, self-reciprocity via `Polynomial.IsSelfReciprocal`, vanishing at
$-1$ in odd degrees, the differential recurrence, the specialization bridge
$B_m(X) = 2^m A_m^{1/2}(X)$ to `Polynomial.parametrizedEulerianPoly`, and the odd-integer power-sum
generating series $(1 - X)^{m + 1} \sum_{k=0}^\infty (2k + 1)^m X^k = B_m(X)$ in `PowerSeries R`;
and establish real-rootedness of $B_m(X)$ on $(-\infty, 0)$ with strictly increasing roots and
middle root $-1$ for odd $m$.

## Main declarations

* `Nat.eulerianNumberB`, `Nat.eulerianNumberB_def`, `Nat.eulerianNumberB_zero_zero`,
  `Nat.eulerianNumberB_zero_succ`, `Nat.eulerianNumberB_succ_zero`,
  `Nat.eulerianNumberB_zero_right`, `Nat.eulerianNumberB_succ_succ`,
  `Nat.eulerianNumberB_eq_zero_of_lt`, `Nat.eulerianNumberB_self`, `Nat.eulerianNumberB_pos`,
  `Nat.eulerianNumberB_rev`, `Nat.sum_eulerianNumberB`: Type B Eulerian numbers $B(m, k)$ factored
  onto `SignedPerm.eulerianB` and their combinatorial identities.
* `Polynomial.eulerianPolyB`, `Polynomial.eulerianPolyB_def`, `Polynomial.coeff_eulerianPolyB`,
  `Polynomial.eulerianPolyB_zero`, `Polynomial.eulerianPolyB_one`, `Polynomial.eulerianPolyB_two`,
  `Polynomial.map_eulerianPolyB`, `Polynomial.natDegree_eulerianPolyB_le`,
  `Polynomial.natDegree_eulerianPolyB`, `Polynomial.leadingCoeff_eulerianPolyB`,
  `Polynomial.monic_eulerianPolyB`, `Polynomial.eval_zero_eulerianPolyB`,
  `Polynomial.eval_one_eulerianPolyB`, `Polynomial.isSelfReciprocal_eulerianPolyB`,
  `Polynomial.eval_neg_one_eulerianPolyB_of_odd`, `Polynomial.eval_eulerianPolyB_pos`:
  univariate Type B Eulerian polynomials $B_m(X) \in R[X]$, low-degree expansions, degree and
  monicity, palindromic self-reciprocity, vanishing at $-1$ for odd $m$, and positivity on
  $[0, \infty)$.
* `Polynomial.eulerianPolyB_succ`,
  `Polynomial.eulerianPolyB_eq_two_pow_smul_parametrizedEulerianPoly`,
  `PowerSeries.one_sub_X_pow_mul_sum_two_mul_add_one_pow`: differential recurrence, scaling
  identity $B_m(X) = 2^m A_m^{1/2}(X)$, and formal power series generating function for odd-integer
  powers.
* `Polynomial.exists_strictMono_roots_eulerianPolyB`, `Polynomial.splits_eulerianPolyB_real`:
  real-rootedness of $B_m(X)$ on $(-\infty, 0)$ with $m$ strictly increasing negative roots,
  complete linear factorization, and middle root $-1$ when $m = 2n + 1$.

## References

* Luc Ramsès Talla Waffo, *Asymptotic zero distribution of the polynomials $\widetildeΞ_n$*,
  arXiv:2602.20192 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial PowerSeries

/-! ### Type B Eulerian numbers -/

namespace Nat

/-- The Type B Eulerian number $B(m, k)$, counting signed permutations in the hyperoctahedral
group $B_m$ with $k$ Type B descents (`SignedPerm.eulerianB m k`). -/
@[expose] def eulerianNumberB (m k : ℕ) : ℕ := SignedPerm.eulerianB m k

/-- Definitional pattern-matching unfolding of `Nat.eulerianNumberB`. -/
theorem eulerianNumberB_def (m k : ℕ) :
    eulerianNumberB m k =
      match m, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 1
      | m' + 1, k' + 1 =>
        (2 * k' + 3) * eulerianNumberB m' (k' + 1) +
          (2 * (m' - k') + 1) * eulerianNumberB m' k' := by
  cases m with
  | zero =>
    cases k with
    | zero => exact SignedPerm.eulerianB_zero_zero
    | succ k' => exact SignedPerm.eulerianB_zero_succ k'
  | succ m' =>
    cases k with
    | zero => exact SignedPerm.eulerianB_zero_right (m' + 1)
    | succ k' => exact SignedPerm.eulerianB_succ_succ m' k'

/-- Base case $B(0, 0) = 1$. -/
@[grind =]
theorem eulerianNumberB_zero_zero : eulerianNumberB 0 0 = 1 :=
  SignedPerm.eulerianB_zero_zero

/-- Base case $B(0, k + 1) = 0$. -/
@[simp, grind =]
theorem eulerianNumberB_zero_succ (k : ℕ) : eulerianNumberB 0 (k + 1) = 0 :=
  SignedPerm.eulerianB_zero_succ k

/-- Left boundary value $B(m + 1, 0) = 1$. -/
@[simp, grind =]
theorem eulerianNumberB_succ_zero (m : ℕ) : eulerianNumberB (m + 1) 0 = 1 :=
  SignedPerm.eulerianB_zero_right (m + 1)

/-- Left boundary value $B(m, 0) = 1$ for every $m \in \mathbb{N}$. -/
theorem eulerianNumberB_zero_right (m : ℕ) : eulerianNumberB m 0 = 1 :=
  SignedPerm.eulerianB_zero_right m

/-- Two-term recurrence $B(m + 1, k + 1) = (2k + 3) B(m, k + 1) + (2(m - k) + 1) B(m, k)$. -/
theorem eulerianNumberB_succ_succ (m k : ℕ) :
    eulerianNumberB (m + 1) (k + 1) =
      (2 * k + 3) * eulerianNumberB m (k + 1) + (2 * (m - k) + 1) * eulerianNumberB m k :=
  SignedPerm.eulerianB_succ_succ m k

/-- Vanishing above the diagonal: $B(m, k) = 0$ whenever $m < k$. -/
theorem eulerianNumberB_eq_zero_of_lt {m k : ℕ} (h : m < k) : eulerianNumberB m k = 0 :=
  SignedPerm.eulerianB_eq_zero_of_lt h

/-- Diagonal boundary value $B(m, m) = 1$ for every $m \in \mathbb{N}$. -/
@[simp, grind =]
theorem eulerianNumberB_self (m : ℕ) : eulerianNumberB m m = 1 :=
  SignedPerm.eulerianB_self m

/-- Strict positivity $B(m, k) > 0$ for all $k \le m$. -/
theorem eulerianNumberB_pos {m k : ℕ} (hk : k ≤ m) : 0 < eulerianNumberB m k :=
  SignedPerm.eulerianB_pos_of_le hk

/-- Palindromic symmetry $B(m, m - k) = B(m, k)$ for all $k \le m$. -/
theorem eulerianNumberB_rev {m k : ℕ} (hk : k ≤ m) :
    eulerianNumberB m (m - k) = eulerianNumberB m k :=
  SignedPerm.eulerianB_symm hk

/-- Row-sum identity: $\sum_{k = 0}^m B(m, k) = 2^m m!$ for every $m \in \mathbb{N}$. -/
theorem sum_eulerianNumberB (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), eulerianNumberB m k = 2 ^ m * m.factorial :=
  SignedPerm.sum_eulerianB m

end Nat

/-! ### Type B Eulerian polynomials -/

namespace Polynomial

section Semiring

variable (R : Type*) [Semiring R]

/-- The $m$-th Type B Eulerian polynomial $B_m(X) = \sum_{k = 0}^m B(m, k) X^k \in R[X]$ over a
semiring $R$. -/
@[expose] noncomputable def eulerianPolyB (m : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (m + 1), C (Nat.eulerianNumberB m k : R) * X ^ k

/-- Definitional finite-sum expansion of `Polynomial.eulerianPolyB`. -/
theorem eulerianPolyB_def (m : ℕ) :
    eulerianPolyB R m = ∑ k ∈ Finset.range (m + 1), C (Nat.eulerianNumberB m k : R) * X ^ k :=
  rfl

/-- For every $m, k \in \mathbb{N}$, the $k$-th coefficient of $B_m(X)$ is $B(m, k)$. -/
@[simp, grind =]
theorem coeff_eulerianPolyB (m k : ℕ) :
    (eulerianPolyB R m).coeff k = (Nat.eulerianNumberB m k : R) := by
  rw [eulerianPolyB_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hmem
  · rfl
  · have hlt : m < k := Nat.lt_of_not_ge fun hle ↦
      hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    rw [Nat.eulerianNumberB_eq_zero_of_lt hlt, Nat.cast_zero]

/-- At $m = 0$, $B_0(X) = 1$. -/
@[simp, grind =]
theorem eulerianPolyB_zero : eulerianPolyB R 0 = 1 := by
  rw [eulerianPolyB_def]
  simp

/-- At $m = 1$, $B_1(X) = 1 + X$. -/
@[simp, grind =]
theorem eulerianPolyB_one : eulerianPolyB R 1 = 1 + X := by
  rw [eulerianPolyB_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- At $m = 2$, $B_2(X) = 1 + 6 X + X^2$. -/
theorem eulerianPolyB_two : eulerianPolyB R 2 = 1 + 6 * X + X ^ 2 := by
  rw [eulerianPolyB_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hb21 : Nat.eulerianNumberB 2 1 = 6 := by
    rw [Nat.eulerianNumberB_succ_succ, Nat.eulerianNumberB_self, Nat.eulerianNumberB_zero_right]
  simp [hb21, C_ofNat, add_assoc]

/-- Semiring homomorphisms commute with `Polynomial.eulerianPolyB`. -/
@[simp, grind =]
theorem map_eulerianPolyB {S : Type*} [Semiring S] (f : R →+* S) (m : ℕ) :
    (eulerianPolyB R m).map f = eulerianPolyB S m := by
  ext k
  simp

/-- For every $m \in \mathbb{N}$, $\deg B_m(X) \le m$. -/
theorem natDegree_eulerianPolyB_le (m : ℕ) : (eulerianPolyB R m).natDegree ≤ m :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by
    rw [coeff_eulerianPolyB, Nat.eulerianNumberB_eq_zero_of_lt hk, Nat.cast_zero]

/-- Over a nontrivial semiring $R$, $\deg B_m(X) = m$ for every $m \in \mathbb{N}$. -/
theorem natDegree_eulerianPolyB [Nontrivial R] (m : ℕ) : (eulerianPolyB R m).natDegree = m :=
  le_antisymm (natDegree_eulerianPolyB_le R m) (le_natDegree_of_ne_zero (by simp))

/-- For every $m \in \mathbb{N}$, the leading coefficient of $B_m(X)$ is $1$. -/
@[simp, grind =]
theorem leadingCoeff_eulerianPolyB (m : ℕ) : (eulerianPolyB R m).leadingCoeff = 1 := by
  nontriviality R
  rw [leadingCoeff, natDegree_eulerianPolyB, coeff_eulerianPolyB, Nat.eulerianNumberB_self,
    Nat.cast_one]

/-- Every Type B Eulerian polynomial $B_m(X) \in R[X]$ is monic. -/
theorem monic_eulerianPolyB (m : ℕ) : (eulerianPolyB R m).Monic :=
  leadingCoeff_eulerianPolyB R m

/-- Evaluating $B_m(X)$ at $X = 0$ yields $1$. -/
@[simp, grind =]
theorem eval_zero_eulerianPolyB (m : ℕ) : (eulerianPolyB R m).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_eulerianPolyB, Nat.eulerianNumberB_zero_right, Nat.cast_one]

/-- Evaluating $B_m(X)$ at $X = 1$ yields $2^m m!$. -/
@[simp, grind =]
theorem eval_one_eulerianPolyB (m : ℕ) :
    (eulerianPolyB R m).eval 1 = (2 : R) ^ m * m.factorial := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_eulerianPolyB_le R m))]
  simp_rw [coeff_eulerianPolyB, one_pow, mul_one]
  rw [← Nat.cast_sum, Nat.sum_eulerianNumberB, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Every Type B Eulerian polynomial $B_m(X) \in R[X]$ is self-reciprocal (palindromic). -/
theorem isSelfReciprocal_eulerianPolyB (m : ℕ) : (eulerianPolyB R m).IsSelfReciprocal := by
  nontriviality R
  rw [isSelfReciprocal_iff_coeff, natDegree_eulerianPolyB]
  intro k hk
  rw [coeff_eulerianPolyB, coeff_eulerianPolyB, Nat.eulerianNumberB_rev hk]

end Semiring

section Ring

/-- Over any ring $R$, every odd-degree Type B Eulerian polynomial $B_{2n + 1}(X)$ vanishes at
$-1$. -/
theorem eval_neg_one_eulerianPolyB_of_odd (R : Type*) [Ring R] (n : ℕ) :
    (eulerianPolyB R (2 * n + 1)).eval (-1) = 0 := by
  have hlt : (eulerianPolyB R (2 * n + 1)).natDegree < 2 * n + 1 + 1 :=
    Nat.lt_succ_of_le (natDegree_eulerianPolyB_le R (2 * n + 1))
  have hk2 : 2 * n + 1 + 1 = (n + 1) + (n + 1) := by omega
  rw [eval_eq_sum_range' hlt, hk2, Finset.sum_range_add,
    ← Finset.sum_range_reflect
      (fun i ↦ (eulerianPolyB R (2 * n + 1)).coeff (n + 1 + i) * (-1 : R) ^ (n + 1 + i)) (n + 1),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  have hidx : n + 1 + (n + 1 - 1 - i) = 2 * n + 1 - i := by omega
  have hcoeff :
      (eulerianPolyB R (2 * n + 1)).coeff (2 * n + 1 - i) =
        (eulerianPolyB R (2 * n + 1)).coeff i := by
    rw [coeff_eulerianPolyB, coeff_eulerianPolyB, Nat.eulerianNumberB_rev (by omega)]
  have hmi : 2 * n + 1 - i + i = 2 * n + 1 := by omega
  have hpow : (-1 : R) ^ (2 * n + 1 - i) = -((-1 : R) ^ i) := by
    calc
      (-1 : R) ^ (2 * n + 1 - i)
        = (-1 : R) ^ (2 * n + 1 - i) * ((-1 : R) ^ i * (-1 : R) ^ i) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1 : R) ^ (2 * n + 1) * (-1 : R) ^ i := by rw [← mul_assoc, ← pow_add, hmi]
      _ = -((-1 : R) ^ i) := by
          rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]
  rw [hidx, hcoeff, hpow, mul_neg, add_neg_cancel]

/-- Over any linearly ordered semiring $R$, $B_m(x) > 0$ for every $x \ge 0$. -/
theorem eval_eulerianPolyB_pos {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (m : ℕ) {x : R} (hx : 0 ≤ x) : 0 < (eulerianPolyB R m).eval x := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_eulerianPolyB_le R m)),
    Finset.sum_range_succ']
  have hrest :
      0 ≤ ∑ k ∈ Finset.range m, (eulerianPolyB R m).coeff (k + 1) * x ^ (k + 1) :=
    Finset.sum_nonneg fun k _ ↦ by
      rw [coeff_eulerianPolyB]
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)
  have h0 : 0 < (eulerianPolyB R m).coeff 0 * x ^ 0 := by
    rw [coeff_eulerianPolyB, pow_zero, mul_one, Nat.eulerianNumberB_zero_right, Nat.cast_one]
    exact zero_lt_one
  exact add_pos_of_nonneg_of_pos hrest h0

end Ring

section CommRing

private lemma coeff_succ_two_mul_X_mul_one_sub_X_mul_derivative {R : Type*} [CommRing R]
    (P : R[X]) (k : ℕ) :
    (2 * X * (1 - X) * derivative P).coeff (k + 1) =
      2 * (((k : R) + 1) * P.coeff (k + 1) - (k : R) * P.coeff k) := by
  have hexp : 2 * X * (1 - X) * derivative P =
      C 2 * (X * derivative P - X ^ 2 * derivative P) := by
    rw [C_ofNat]
    ring
  rw [hexp, coeff_C_mul, coeff_sub, coeff_X_mul, coeff_derivative]
  congr 1
  cases k with
  | zero =>
    rw [coeff_X_pow_mul', ite_eq_right (by omega), sub_zero, Nat.cast_zero, zero_mul, sub_zero,
      zero_add, mul_comm]
  | succ j =>
    rw [coeff_X_pow_mul', ite_eq_left (by omega), show j + 1 + 1 - 2 = j by omega,
      coeff_derivative]
    push_cast
    ring

/-- Differential recurrence for Type B Eulerian polynomials over any commutative ring $R$:
$B_{m + 1}(X) = ((2m + 1) X + 1) B_m(X) + 2 X (1 - X) B_m'(X)$. -/
theorem eulerianPolyB_succ (R : Type*) [CommRing R] (m : ℕ) :
    eulerianPolyB R (m + 1) =
      (C (2 * (m : R) + 1) * X + 1) * eulerianPolyB R m +
        2 * X * (1 - X) * derivative (eulerianPolyB R m) := by
  ext k
  cases k with
  | zero =>
    rw [coeff_eulerianPolyB, Nat.eulerianNumberB_succ_zero, Nat.cast_one, coeff_add, add_mul,
      coeff_add, mul_assoc (C (2 * (m : R) + 1)) X, coeff_C_mul, coeff_X_mul_zero, mul_zero,
      one_mul, coeff_eulerianPolyB, Nat.eulerianNumberB_zero_right, Nat.cast_one, zero_add,
      mul_assoc (2 * X) (1 - X), mul_assoc (2 : R[X]) X, ← C_ofNat, coeff_C_mul,
      coeff_X_mul_zero, mul_zero, add_zero]
  | succ j =>
    rw [coeff_eulerianPolyB, Nat.eulerianNumberB_succ_succ,
      add_mul (C (2 * (m : R) + 1) * X) 1, coeff_add, coeff_add,
      mul_assoc (C (2 * (m : R) + 1)) X, coeff_C_mul, coeff_X_mul, one_mul,
      coeff_succ_two_mul_X_mul_one_sub_X_mul_derivative]
    by_cases hjm : j ≤ m
    · push_cast
      rw [Nat.cast_sub hjm, coeff_eulerianPolyB, coeff_eulerianPolyB]
      ring
    · have hmj : m < j := Nat.lt_of_not_ge hjm
      rw [coeff_eulerianPolyB, coeff_eulerianPolyB,
        Nat.eulerianNumberB_eq_zero_of_lt (by omega : m < j + 1),
        Nat.eulerianNumberB_eq_zero_of_lt hmj]
      simp

/-- Scaling bridge between Type B Eulerian polynomials and parametrized Eulerian polynomials at
$\lambda = 1/2$: over any commutative ring $R$ with `[Invertible (2 : R)]`,
$B_m(X) = 2^m \cdot A_m^{1/2}(X)$. -/
theorem eulerianPolyB_eq_two_pow_smul_parametrizedEulerianPoly
    (R : Type*) [CommRing R] [Invertible (2 : R)] (m : ℕ) :
    eulerianPolyB R m = (2 : R) ^ m • parametrizedEulerianPoly R m (⅟2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [eulerianPolyB_succ, ih, parametrizedEulerianPoly_succ, derivative_smul]
    simp only [smul_eq_C_mul, map_pow, map_ofNat, pow_succ', map_mul]
    have hc : C (2 : R) * C ((m : R) + 1 - ⅟2) = C (2 * (m : R) + 1) := by
      rw [← map_mul]
      congr 1
      calc
        (2 : R) * ((m : R) + 1 - ⅟2) = 2 * (m : R) + 2 - 2 * ⅟2 := by ring
        _ = 2 * (m : R) + 2 - 1 := by rw [mul_invOf_self]
        _ = 2 * (m : R) + 1 := by ring
    have hhalf : C (2 : R) * C (⅟2 : R) = 1 := by
      rw [← map_mul, mul_invOf_self, map_one]
    calc
      (C (2 * (m : R) + 1) * X + 1) * (C (2 : R) ^ m * parametrizedEulerianPoly R m (⅟2)) +
          2 * X * (1 - X) * (C (2 : R) ^ m * derivative (parametrizedEulerianPoly R m (⅟2)))
        = C (2 : R) ^ m * ((C (2 * (m : R) + 1) * X + 1) * parametrizedEulerianPoly R m (⅟2) +
            C 2 * X * (1 - X) * derivative (parametrizedEulerianPoly R m (⅟2))) := by
          rw [C_ofNat]
          ring
      _ = C (2 : R) ^ m * ((C (2 : R) * C ((m : R) + 1 - ⅟2) * X + C (2 : R) * C (⅟2)) *
            parametrizedEulerianPoly R m (⅟2) +
            C (2 : R) * X * (1 - X) * derivative (parametrizedEulerianPoly R m (⅟2))) := by
          rw [hc, hhalf, C_ofNat]
      _ = C (2 : R) ^ m * C (2 : R) *
            ((C (⅟2) + C ((m : R) + 1 - ⅟2) * X) * parametrizedEulerianPoly R m (⅟2) +
              X * (1 - X) * derivative (parametrizedEulerianPoly R m (⅟2))) := by
          ring
      _ = 2 * 2 ^ m *
            ((C (⅟2) + C ((m : R) + 1 - ⅟2) * X) * parametrizedEulerianPoly R m (⅟2) +
              X * (1 - X) * derivative (parametrizedEulerianPoly R m (⅟2))) := by
          simp only [C_ofNat]
          ring

end CommRing

end Polynomial

/-! ### Odd-integer power-sum generating series in `R⟦X⟧` -/

namespace PowerSeries

private theorem one_sub_X_pow_mul_sum_two_mul_add_one_pow_rat (m : ℕ) :
    (1 - PowerSeries.X : ℚ⟦X⟧) ^ (m + 1) *
        PowerSeries.mk (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℚ) ^ m) =
      (Polynomial.eulerianPolyB ℚ m : ℚ⟦X⟧) := by
  have h := congr_arg (fun f : ℚ⟦X⟧ ↦ PowerSeries.C ((2 : ℚ) ^ m) * f)
    (one_sub_X_pow_mul_sum_add_pow (R := ℚ) m (⅟2))
  have hrhs :
      PowerSeries.C ((2 : ℚ) ^ m) * (Polynomial.parametrizedEulerianPoly ℚ m (⅟2) : ℚ⟦X⟧) =
        (Polynomial.eulerianPolyB ℚ m : ℚ⟦X⟧) := by
    rw [Polynomial.eulerianPolyB_eq_two_pow_smul_parametrizedEulerianPoly ℚ m,
      Polynomial.smul_eq_C_mul, Polynomial.coe_mul, Polynomial.coe_C]
  rw [hrhs] at h
  convert h using 1
  rw [mul_left_comm]
  congr 1
  ext k
  simp only [coeff_C_mul, coeff_mk, invOf_eq_inv]
  rw [← mul_pow]
  congr 1
  push_cast
  ring

private theorem one_sub_X_pow_mul_sum_two_mul_add_one_pow_int (m : ℕ) :
    (1 - PowerSeries.X : ℤ⟦X⟧) ^ (m + 1) *
        PowerSeries.mk (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℤ) ^ m) =
      (Polynomial.eulerianPolyB ℤ m : ℤ⟦X⟧) := by
  have hq := one_sub_X_pow_mul_sum_two_mul_add_one_pow_rat m
  have hmap :
      PowerSeries.map (Int.castRingHom ℚ)
        ((1 - PowerSeries.X : ℤ⟦X⟧) ^ (m + 1) *
          PowerSeries.mk (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℤ) ^ m)) =
      PowerSeries.map (Int.castRingHom ℚ) (Polynomial.eulerianPolyB ℤ m : ℤ⟦X⟧) := by
    rw [map_mul, map_pow, map_sub, map_one, map_X]
    have hmk :
        PowerSeries.map (Int.castRingHom ℚ)
          (PowerSeries.mk (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℤ) ^ m)) =
        PowerSeries.mk (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℚ) ^ m) := by
      ext k
      simp
    have hpoly :
        PowerSeries.map (Int.castRingHom ℚ) (Polynomial.eulerianPolyB ℤ m : ℤ⟦X⟧) =
          (Polynomial.eulerianPolyB ℚ m : ℚ⟦X⟧) := by
      ext k
      simp
    rw [hmk, hpoly, hq]
  exact PowerSeries.map_injective (Int.castRingHom ℚ) Int.cast_injective hmap

/-- Formal power series generating identity for odd-integer powers over any commutative ring $R$:
$(1 - X)^{m + 1} \sum_{k = 0}^\infty (2k + 1)^m X^k = B_m(X)$ in $R⟦X⟧$. -/
theorem one_sub_X_pow_mul_sum_two_mul_add_one_pow {R : Type*} [CommRing R] (m : ℕ) :
    (1 - PowerSeries.X : R⟦X⟧) ^ (m + 1) *
        PowerSeries.mk (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : R) ^ m) =
      (Polynomial.eulerianPolyB R m : R⟦X⟧) := by
  have hmap := congr_arg (PowerSeries.map (Int.castRingHom R))
    (one_sub_X_pow_mul_sum_two_mul_add_one_pow_int m)
  rw [map_mul, map_pow, map_sub, map_one, map_X] at hmap
  have hmk :
      PowerSeries.map (Int.castRingHom R)
        (PowerSeries.mk (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℤ) ^ m)) =
      PowerSeries.mk (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : R) ^ m) := by
    ext k
    simp
  have hpoly :
      PowerSeries.map (Int.castRingHom R) (Polynomial.eulerianPolyB ℤ m : ℤ⟦X⟧) =
        (Polynomial.eulerianPolyB R m : R⟦X⟧) := by
    ext k
    simp
  rwa [hmk, hpoly] at hmap

end PowerSeries

/-! ### Real-rootedness on `(-∞, 0)` -/

namespace Polynomial

section RealRoots

private noncomputable def eulerianBWeight (m : ℕ) (z : ℝ) : ℝ :=
  Real.sqrt (-z) * (1 - z) ^ (-(m : ℝ) - 1) * (eulerianPolyB ℝ m).eval z

private lemma eulerianBWeight_zero (m : ℕ) : eulerianBWeight m 0 = 0 := by
  simp [eulerianBWeight]

private lemma eulerianBWeight_eq_zero_of_eval_eq_zero {m : ℕ} {z : ℝ}
    (hz : (eulerianPolyB ℝ m).eval z = 0) : eulerianBWeight m z = 0 := by
  simp [eulerianBWeight, hz]

private lemma continuousOn_eulerianBWeight (m : ℕ) :
    ContinuousOn (eulerianBWeight m) (Set.Iic 0) := by
  refine ((continuous_id.neg.sqrt.continuousOn).mul ?_).mul (eulerianPolyB ℝ m).continuousOn
  refine ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn ?_
  intro z hz
  left
  have hz0 : z ≤ 0 := Set.mem_Iic.mp hz
  linarith

private lemma hasDerivAt_eulerianBWeight {m : ℕ} {z : ℝ} (hz : z < 0) :
    HasDerivAt (eulerianBWeight m)
      (-(1 / 2) * (Real.sqrt (-z) / (-z)) * (1 - z) ^ (-(m : ℝ) - 2) *
        (eulerianPolyB ℝ (m + 1)).eval z) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (-x)) ((-1) / (2 * Real.sqrt (-z))) z := by
    have hc := (Real.hasDerivAt_sqrt (by linarith : -z ≠ 0)).scomp z (hasDerivAt_neg z)
    convert hc using 2
    · rfl
    · simp only [smul_eq_mul]
      ring
  have h2 :
      HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (-(m : ℝ) - 1))
        (((m : ℝ) + 1) * (1 - z) ^ (-(m : ℝ) - 2)) z := by
    have hr := (Real.hasStrictDerivAt_rpow_const_of_ne
      (by linarith : 1 - z ≠ 0) (-(m : ℝ) - 1)).hasDerivAt
    have hc := hr.scomp z ((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z))
    convert hc using 2
    · rfl
    · have hexp : -(m : ℝ) - 1 - 1 = -(m : ℝ) - 2 := by ring
      rw [hexp]
      simp only [smul_eq_mul]
      ring
  have h3 :
      HasDerivAt (fun x : ℝ ↦ (eulerianPolyB ℝ m).eval x)
        ((derivative (eulerianPolyB ℝ m)).eval z) z :=
    (eulerianPolyB ℝ m).hasDerivAt z
  have hprod :
      HasDerivAt (eulerianBWeight m)
        ((((-1) / (2 * Real.sqrt (-z))) * (1 - z) ^ (-(m : ℝ) - 1) +
            Real.sqrt (-z) * (((m : ℝ) + 1) * (1 - z) ^ (-(m : ℝ) - 2))) *
          (eulerianPolyB ℝ m).eval z +
          (Real.sqrt (-z) * (1 - z) ^ (-(m : ℝ) - 1)) *
            (derivative (eulerianPolyB ℝ m)).eval z) z :=
    (h1.mul h2).mul h3
  convert hprod using 1
  have hsq : Real.sqrt (-z) * Real.sqrt (-z) = -z := Real.mul_self_sqrt (by linarith)
  have hrpow : (1 - z) ^ (-(m : ℝ) - 1) = (1 - z) * (1 - z) ^ (-(m : ℝ) - 2) := by
    have hexp : -(m : ℝ) - 1 = 1 + (-(m : ℝ) - 2) := by ring
    rw [hexp, Real.rpow_add (by linarith : 0 < 1 - z), Real.rpow_one]
  have hsucc :
      (eulerianPolyB ℝ (m + 1)).eval z =
        ((2 * (m : ℝ) + 1) * z + 1) * (eulerianPolyB ℝ m).eval z +
          2 * z * (1 - z) * (derivative (eulerianPolyB ℝ m)).eval z := by
    rw [eulerianPolyB_succ]
    simp [add_mul]
  have hs_ne : Real.sqrt (-z) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  have hz_ne : (-z) ≠ 0 := by linarith
  have hz0 : z ≠ 0 := by linarith
  have hsqrt_div : (-1) / (2 * Real.sqrt (-z)) = -(Real.sqrt (-z) * (1 / 2)) / (-z) := by
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hs_ne) hz_ne]
    calc
      (-1) * (-z) = -(Real.sqrt (-z) * Real.sqrt (-z)) := by linarith [hsq]
      _ = -(Real.sqrt (-z) * (1 / 2)) * (2 * Real.sqrt (-z)) := by ring
  rw [hrpow, hsucc, hsqrt_div]
  field_simp [hz0]
  ring

private lemma eval_succ_eq_zero_of_deriv_eulerianBWeight_eq_zero {m : ℕ} {z : ℝ} (hz : z < 0)
    (hder : deriv (eulerianBWeight m) z = 0) :
    (eulerianPolyB ℝ (m + 1)).eval z = 0 := by
  rw [(hasDerivAt_eulerianBWeight hz).deriv] at hder
  have hpre :
      -(1 / 2) * (Real.sqrt (-z) / (-z)) * (1 - z) ^ (-(m : ℝ) - 2) ≠ 0 := by
    have hs : 0 < Real.sqrt (-z) := Real.sqrt_pos.mpr (by linarith)
    have h1z : 0 < (1 - z) ^ (-(m : ℝ) - 2) := Real.rpow_pos_of_pos (by linarith) _
    have hdiv : 0 < Real.sqrt (-z) / (-z) := div_pos hs (by linarith)
    have hneg : -(1 / 2) * (Real.sqrt (-z) / (-z)) * (1 - z) ^ (-(m : ℝ) - 2) < 0 := by
      nlinarith
    exact ne_of_lt hneg
  exact (mul_eq_zero.mp hder).resolve_left hpre

private lemma eval_derivative_prod_X_sub_C_zero {m : ℕ} (hm : 1 ≤ m) (r : Fin m → ℝ) :
    (derivative (∏ i : Fin m, (X - C (r i)))).eval (r ⟨0, hm⟩) =
      ∏ j ∈ Finset.univ.erase ⟨0, hm⟩, (r ⟨0, hm⟩ - r j) := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hprod_deriv :
      ∀ s : Finset (Fin m),
        HasDerivAt (fun x : ℝ ↦ ∏ i ∈ s, (x - r i))
          (∑ i ∈ s, ∏ j ∈ s.erase i, (r i₀ - r j)) (r i₀) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using hasDerivAt_const (r i₀) (1 : ℝ)
    | @insert a s ha ih =>
      have ha_deriv : HasDerivAt (fun x : ℝ ↦ x - r a) 1 (r i₀) :=
        (hasDerivAt_id (r i₀)).sub_const (r a)
      have hmul := ha_deriv.mul ih
      simp_rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
      convert hmul using 1
      rw [one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hai : a ≠ i := (ne_of_mem_of_not_mem hi ha).symm
      have hnot_erase : a ∉ s.erase i := fun hmem ↦ ha (Finset.mem_of_mem_erase hmem)
      rw [Finset.erase_insert_of_ne hai, Finset.prod_insert hnot_erase]
  have hpoly :
      (fun x : ℝ ↦ (∏ i : Fin m, (X - C (r i))).eval x) =
        fun x : ℝ ↦ ∏ i : Fin m, (x - r i) := by
    ext x
    simp [eval_prod]
  have hd1 := (∏ i : Fin m, (X - C (r i))).hasDerivAt (r i₀)
  rw [hpoly] at hd1
  have heq := hd1.unique (hprod_deriv Finset.univ)
  rw [heq, Finset.sum_eq_single i₀]
  · intro i _ hi
    have hmem : i₀ ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ i₀⟩
    exact Finset.prod_eq_zero hmem (sub_self _)
  · intro hnot
    exact (hnot (Finset.mem_univ i₀)).elim

private lemma exists_root_lt_first_of_step {m : ℕ} (hm : 1 ≤ m) {r : Fin m → ℝ}
    (hr : StrictMono r) (hrneg : ∀ i, r i < 0)
    (hprod : eulerianPolyB ℝ m = ∏ i : Fin m, (X - C (r i))) :
    ∃ c < r ⟨0, hm⟩, (eulerianPolyB ℝ (m + 1)).eval c = 0 := by
  let i₀ : Fin m := ⟨0, hm⟩
  let r₀ : ℝ := r i₀
  have hr₀ : r₀ < 0 := hrneg i₀
  have hBm_r₀ : (eulerianPolyB ℝ m).eval r₀ = 0 := by
    rw [hprod, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [r₀])
  have hder_sign :
      0 < (-1 : ℝ) ^ (m - 1) * (derivative (eulerianPolyB ℝ m)).eval r₀ := by
    rw [hprod, eval_derivative_prod_X_sub_C_zero hm r]
    have hprod_neg :
        ∏ j ∈ Finset.univ.erase i₀, (r₀ - r j) =
          (-1 : ℝ) ^ (Finset.univ.erase i₀).card *
            ∏ j ∈ Finset.univ.erase i₀, (r j - r₀) := by
      calc
        ∏ j ∈ Finset.univ.erase i₀, (r₀ - r j)
          = ∏ j ∈ Finset.univ.erase i₀, ((-1 : ℝ) * (r j - r₀)) := by
            refine Finset.prod_congr rfl fun j _ ↦ by ring
        _ = (∏ _ ∈ Finset.univ.erase i₀, (-1 : ℝ)) *
              ∏ j ∈ Finset.univ.erase i₀, (r j - r₀) := Finset.prod_mul_distrib
        _ = (-1 : ℝ) ^ (Finset.univ.erase i₀).card *
              ∏ j ∈ Finset.univ.erase i₀, (r j - r₀) := by rw [Finset.prod_const]
    have hcard : (Finset.univ.erase i₀).card = m - 1 := by
      simp [Finset.card_erase_of_mem]
    rw [hprod_neg, hcard, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
      one_mul]
    refine Finset.prod_pos fun j hj ↦ ?_
    have hjne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
    have hij : i₀ < j := lt_of_le_of_ne (Nat.zero_le j.val) (Ne.symm hjne)
    exact sub_pos.mpr (hr hij)
  have hpos_r₀ : 0 < (-1 : ℝ) ^ m * (eulerianPolyB ℝ (m + 1)).eval r₀ := by
    rw [eulerianPolyB_succ]
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_one, eval_ofNat,
      hBm_r₀, mul_zero, zero_add]
    have hsplit : (-1 : ℝ) ^ m = (-1 : ℝ) * (-1 : ℝ) ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1, pow_succ']
    have hmul :
        (-1 : ℝ) ^ m * (2 * r₀ * (1 - r₀) * (derivative (eulerianPolyB ℝ m)).eval r₀) =
          (-2 * r₀ * (1 - r₀)) *
            ((-1 : ℝ) ^ (m - 1) * (derivative (eulerianPolyB ℝ m)).eval r₀) := by
      rw [hsplit]
      ring
    rw [hmul]
    exact mul_pos (by nlinarith) hder_sign
  let B1 : ℝ[X] := eulerianPolyB ℝ (m + 1)
  let M : ℝ := 1 + ∑ k ∈ Finset.range (m + 1), |B1.coeff k|
  let a : ℝ := min (r₀ - 1) (-M)
  have ha_lt_r₀ : a < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ha_le_negM : a ≤ -M := min_le_right _ _
  have hM_ge_one : 1 ≤ M := by
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range (m + 1), |B1.coeff k| :=
      Finset.sum_nonneg fun k _ ↦ abs_nonneg _
    linarith
  have hneg_a_ge_M : M ≤ -a := by linarith
  have hneg_a_ge_one : 1 ≤ -a := le_trans hM_ge_one hneg_a_ge_M
  have hneg_a : (-1 : ℝ) ^ m * B1.eval a < 0 := by
    have hlt : B1.natDegree < m + 2 :=
      Nat.lt_succ_of_le (natDegree_eulerianPolyB_le ℝ (m + 1))
    have hlead : (-1 : ℝ) ^ (m + 1) * a ^ (m + 1) = (-a) ^ (m + 1) := by
      rw [← mul_pow]
      ring
    have hsum_lt : ∑ k ∈ Finset.range (m + 1), |B1.coeff k| < M := by linarith
    have hbound :
        |∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m + 1) * (B1.coeff k * a ^ k)| <
          (-a) ^ (m + 1) := by
      calc
        |∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m + 1) * (B1.coeff k * a ^ k)|
          ≤ ∑ k ∈ Finset.range (m + 1), |(-1 : ℝ) ^ (m + 1) * (B1.coeff k * a ^ k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range (m + 1), |B1.coeff k| * (-a) ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
              abs_of_neg (by linarith : a < 0)]
        _ ≤ ∑ k ∈ Finset.range (m + 1), |B1.coeff k| * (-a) ^ m := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hneg_a_ge_one hkm) (abs_nonneg _)
        _ = (∑ k ∈ Finset.range (m + 1), |B1.coeff k|) * (-a) ^ m := by
            rw [Finset.sum_mul]
        _ < M * (-a) ^ m :=
            mul_lt_mul_of_pos_right hsum_lt (pow_pos (by linarith : 0 < -a) m)
        _ ≤ (-a) * (-a) ^ m :=
            mul_le_mul_of_nonneg_right hneg_a_ge_M (pow_nonneg (by linarith) m)
        _ = (-a) ^ (m + 1) := by rw [← pow_succ']
    have hpos_m1 : 0 < (-1 : ℝ) ^ (m + 1) * B1.eval a := by
      rw [eval_eq_sum_range' hlt, Finset.sum_range_succ, coeff_eulerianPolyB,
        Nat.eulerianNumberB_self, Nat.cast_one, one_mul, mul_add, Finset.mul_sum, hlead]
      have habs := (abs_lt.mp hbound).1
      linarith
    have hrel :
        (-1 : ℝ) ^ (m + 1) * B1.eval a = -((-1 : ℝ) ^ m * B1.eval a) := by
      rw [pow_succ']
      ring
    linarith
  let f : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ m * B1.eval x
  have hf_cont : ContinuousOn f (Set.Icc a r₀) :=
    (continuous_const.mul B1.continuous).continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f a) (f r₀) := ⟨le_of_lt hneg_a, le_of_lt hpos_r₀⟩
  obtain ⟨c, hc_mem, hfc⟩ := intermediate_value_Icc (le_of_lt ha_lt_r₀) hf_cont h0_mem
  have hB1c : B1.eval c = 0 :=
    (mul_eq_zero.mp hfc).resolve_left (pow_ne_zero m (by norm_num))
  have hc_ne_r₀ : c ≠ r₀ := by
    intro hcr
    rw [hcr] at hfc
    linarith
  exact ⟨c, lt_of_le_of_ne hc_mem.2 hc_ne_r₀, hB1c⟩

private lemma eq_prod_X_sub_C_of_monic_of_strictMono_root {P : ℝ[X]} {m : ℕ}
    (hmon : P.Monic) (hdeg : P.natDegree = m) {r : Fin m → ℝ}
    (hr : StrictMono r) (hroot : ∀ i, P.eval (r i) = 0) :
    P = ∏ i : Fin m, (X - C (r i)) := by
  induction m generalizing P with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    exact eq_one_of_monic_natDegree_zero hmon hdeg
  | succ m ih =>
    let last : Fin (m + 1) := Fin.last m
    have hdvd : X - C (r last) ∣ P := dvd_iff_isRoot.mpr (hroot last)
    obtain ⟨Q, hPQ⟩ := hdvd
    have hlin_deg : (X - C (r last)).natDegree = 1 := natDegree_X_sub_C (r last)
    have hmon' : ((X - C (r last)) * Q).Monic := hPQ ▸ hmon
    have hQ_mon : Q.Monic := (monic_X_sub_C (r last)).of_mul_monic_left hmon'
    have hQ0 : Q ≠ 0 := hQ_mon.ne_zero
    have hQ_deg : Q.natDegree = m := by
      have hdeg' : ((X - C (r last)) * Q).natDegree = m + 1 := hPQ ▸ hdeg
      rw [(monic_X_sub_C (r last)).natDegree_mul' hQ0, hlin_deg] at hdeg'
      omega
    have hQ_root : ∀ i : Fin m, Q.eval (r i.castSucc) = 0 := by
      intro i
      have h0 : P.eval (r i.castSucc) = 0 := hroot i.castSucc
      rw [hPQ, eval_mul, eval_sub, eval_X, eval_C] at h0
      have hne : r i.castSucc - r last ≠ 0 :=
        sub_ne_zero.mpr (ne_of_lt (hr (Fin.castSucc_lt_last i)))
      exact (mul_eq_zero.mp h0).resolve_left hne
    have hcast_mono : StrictMono (r ∘ Fin.castSucc) :=
      fun i j hij ↦ hr (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hQ_prod : Q = ∏ i : Fin m, (X - C (r i.castSucc)) :=
      ih hQ_mon hQ_deg hcast_mono hQ_root
    rw [hPQ, hQ_prod, mul_comm]
    exact (Fin.prod_univ_castSucc fun i ↦ X - C (r i)).symm

private lemma middle_root_eq_neg_one {n : ℕ} {r : Fin (2 * n + 1) → ℝ}
    (hr : StrictMono r) (hrneg : ∀ i, r i < 0)
    (hprod : eulerianPolyB ℝ (2 * n + 1) = ∏ i : Fin (2 * n + 1), (X - C (r i))) :
    r ⟨n, by omega⟩ = -1 := by
  let m : ℕ := 2 * n + 1
  have heval_neg1 : (eulerianPolyB ℝ m).eval (-1) = 0 :=
    eval_neg_one_eulerianPolyB_of_odd ℝ n
  rw [hprod, eval_prod] at heval_neg1
  simp only [eval_sub, eval_X, eval_C] at heval_neg1
  obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp heval_neg1
  have hri₀ : r i₀ = -1 := (sub_eq_zero.mp hi₀).symm
  have hsr : (eulerianPolyB ℝ m).IsSelfReciprocal := isSelfReciprocal_eulerianPolyB ℝ m
  have hinv_root : ∀ i : Fin m, ∃ j : Fin m, r j = (r i)⁻¹ := by
    intro i
    have hri_ne : r i ≠ 0 := ne_of_lt (hrneg i)
    have hri_root : (eulerianPolyB ℝ m).eval (r i) = 0 := by
      rw [hprod, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hinv_zero : (eulerianPolyB ℝ m).eval (r i)⁻¹ = 0 :=
      (hsr.eval_inv_eq_zero_iff hri_ne).mp hri_root
    rw [hprod, eval_prod] at hinv_zero
    simp only [eval_sub, eval_X, eval_C] at hinv_zero
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hinv_zero
    exact ⟨j, (sub_eq_zero.mp hj).symm⟩
  let S_lt : Finset (Fin m) := Finset.univ.filter fun i ↦ r i < -1
  let S_gt : Finset (Fin m) := Finset.univ.filter fun i ↦ -1 < r i
  have hlt_inv_iff : ∀ i : Fin m, r i < -1 ↔ -1 < (r i)⁻¹ := by
    intro i
    have hneg : r i < 0 := hrneg i
    constructor
    · intro hlt
      have hpos : 1 < -r i := by linarith
      have hinv_lt : (-r i)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpos
      rw [inv_neg] at hinv_lt
      linarith
    · intro hgt
      have hri_inv_neg : (r i)⁻¹ < 0 := inv_lt_zero.mpr hneg
      have hinv_pos : 0 < -(r i)⁻¹ := neg_pos.mpr hri_inv_neg
      have hinv_lt : -(r i)⁻¹ < 1 := by linarith
      have hgt1 : 1 < (-(r i)⁻¹)⁻¹ := (one_lt_inv₀ hinv_pos).mpr hinv_lt
      rw [inv_neg, inv_inv] at hgt1
      linarith
  have hcard_eq : S_lt.card = S_gt.card := by
    refine Finset.card_bij (fun i _ ↦ (hinv_root i).choose) ?_ ?_ ?_
    · intro i hi
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [(hinv_root i).choose_spec]
      exact (hlt_inv_iff i).mp hi
    · intro i₁ _ i₂ _ heq
      have h1 := (hinv_root i₁).choose_spec
      have h2 := (hinv_root i₂).choose_spec
      rw [heq, h2] at h1
      exact hr.injective (inv_inj.mp h1.symm)
    · intro j hj
      simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨i, hi_eq⟩ := hinv_root j
      refine ⟨i, ?_, ?_⟩
      · simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hlt_inv_iff i, hi_eq, inv_inv]
        exact hj
      · apply hr.injective
        rw [(hinv_root i).choose_spec, hi_eq, inv_inv]
  have hS_lt_card : S_lt.card = i₀.val := by
    have hset : S_lt = Finset.univ.filter fun i : Fin m ↦ i.val < i₀.val := by
      ext i
      simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, ← hri₀, hr.lt_iff_lt,
        Fin.lt_def]
    rw [hset]
    have hbij :
        (Finset.univ.filter fun i : Fin m ↦ i.val < i₀.val).card = (Finset.range i₀.val).card := by
      refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ heq
        exact Fin.ext heq
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk], rfl⟩
    rw [hbij, Finset.card_range]
  have hS_gt_card : S_gt.card = m - 1 - i₀.val := by
    have hset : S_gt = Finset.univ.filter fun i : Fin m ↦ i₀.val < i.val := by
      ext i
      simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and, ← hri₀, hr.lt_iff_lt,
        Fin.lt_def]
    rw [hset]
    have hbij :
        (Finset.univ.filter fun i : Fin m ↦ i₀.val < i.val).card =
          (Finset.range (m - 1 - i₀.val)).card := by
      refine Finset.card_bij (fun i _ ↦ i.val - (i₀.val + 1)) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact Fin.ext (by omega)
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨i₀.val + 1 + k, by omega⟩, ?_, Nat.add_sub_cancel_left _ _⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    rw [hbij, Finset.card_range]
  have hi₀_val : i₀.val = n := by omega
  have hi₀_eq : i₀ = ⟨n, by omega⟩ := Fin.ext hi₀_val
  rwa [← hi₀_eq]

/-- **Real-rootedness of Type B Eulerian polynomials on $(-\infty, 0)$**: for every integer
$m \ge 1$, $B_m(X) \in \mathbb{R}[X]$ has $m$ strictly increasing negative roots
$r_0 < r_1 < \dots < r_{m - 1} < 0$, splits completely as
$B_m(X) = \prod_{i = 0}^{m - 1} (X - r_i)$, and satisfies $r_n = -1$ whenever $m = 2n + 1$. -/
theorem exists_strictMono_roots_eulerianPolyB {m : ℕ} (hm : 1 ≤ m) :
    ∃ r : Fin m → ℝ,
      StrictMono r ∧
      (∀ i, r i < 0) ∧
      (∀ i, (eulerianPolyB ℝ m).eval (r i) = 0) ∧
      eulerianPolyB ℝ m = ∏ i : Fin m, (X - C (r i)) ∧
      ∀ n : ℕ, (hmn : m = 2 * n + 1) → r ⟨n, by omega⟩ = -1 := by
  suffices hmain :
      ∀ d : ℕ, ∀ (hd : 1 ≤ d),
        ∃ r : Fin d → ℝ,
          StrictMono r ∧
          (∀ i, r i < 0) ∧
          (∀ i, (eulerianPolyB ℝ d).eval (r i) = 0) ∧
          eulerianPolyB ℝ d = ∏ i : Fin d, (X - C (r i)) by
    obtain ⟨r, hr, hrneg, hroot, hprod⟩ := hmain m hm
    refine ⟨r, hr, hrneg, hroot, hprod, fun n hmn ↦ ?_⟩
    subst hmn
    exact middle_root_eq_neg_one hr hrneg hprod
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      refine ⟨fun _ ↦ -1, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        fin_cases i
        fin_cases j
        exact (lt_irrefl _ hij).elim
      · intro _
        norm_num
      · intro _
        simp
      · simp [sub_eq_add_neg, add_comm]
    | succ k =>
      set m : ℕ := k + 1
      obtain ⟨r, hr, hrneg, hroot, hprod⟩ := ih (by omega : 1 ≤ m)
      obtain ⟨c_left, hc_left_lt, hc_left_root⟩ :=
        exists_root_lt_first_of_step (by omega : 1 ≤ m) hr hrneg hprod
      have hmid :
          ∀ j : Fin k, ∃ c : ℝ,
            r ⟨j.val, by omega⟩ < c ∧ c < r ⟨j.val + 1, by omega⟩ ∧
              (eulerianPolyB ℝ (m + 1)).eval c = 0 := by
        intro j
        let a : ℝ := r ⟨j.val, by omega⟩
        let b : ℝ := r ⟨j.val + 1, by omega⟩
        have hab : a < b := hr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.val))
        have hfa : eulerianBWeight m a = 0 :=
          eulerianBWeight_eq_zero_of_eval_eq_zero (hroot ⟨j.val, by omega⟩)
        have hfb : eulerianBWeight m b = 0 :=
          eulerianBWeight_eq_zero_of_eval_eq_zero (hroot ⟨j.val + 1, by omega⟩)
        have hcont : ContinuousOn (eulerianBWeight m) (Set.Icc a b) :=
          (continuousOn_eulerianBWeight m).mono fun x hx ↦
            Set.mem_Iic.mpr (le_trans hx.2 (le_of_lt (hrneg ⟨j.val + 1, by omega⟩)))
        obtain ⟨c, hc_mem, hder⟩ := exists_deriv_eq_zero hab hcont (hfa.trans hfb.symm)
        have hc_neg : c < 0 := lt_trans hc_mem.2 (hrneg ⟨j.val + 1, by omega⟩)
        exact ⟨c, hc_mem.1, hc_mem.2,
          eval_succ_eq_zero_of_deriv_eulerianBWeight_eq_zero hc_neg hder⟩
      have hright :
          ∃ c : ℝ, r ⟨k, by omega⟩ < c ∧ c < 0 ∧ (eulerianPolyB ℝ (m + 1)).eval c = 0 := by
        let a : ℝ := r ⟨k, by omega⟩
        have ha0 : a < 0 := hrneg ⟨k, by omega⟩
        have hfa : eulerianBWeight m a = 0 :=
          eulerianBWeight_eq_zero_of_eval_eq_zero (hroot ⟨k, by omega⟩)
        have hcont : ContinuousOn (eulerianBWeight m) (Set.Icc a 0) :=
          (continuousOn_eulerianBWeight m).mono fun x hx ↦ Set.mem_Iic.mpr hx.2
        obtain ⟨c, hc_mem, hder⟩ :=
          exists_deriv_eq_zero ha0 hcont (hfa.trans (eulerianBWeight_zero m).symm)
        exact ⟨c, hc_mem.1, hc_mem.2,
          eval_succ_eq_zero_of_deriv_eulerianBWeight_eq_zero hc_mem.2 hder⟩
      let s : Fin (m + 1) → ℝ := fun i ↦
        if hi0 : i.val = 0 then c_left
        else if him : i.val < m then (hmid ⟨i.val - 1, by omega⟩).choose
        else hright.choose
      have hs_lt_r : ∀ (j : ℕ) (hj : j < m), s ⟨j, by omega⟩ < r ⟨j, hj⟩ := by
        intro j hj
        cases j with
        | zero =>
          simp only [s, dite_eq_left]
          exact hc_left_lt
        | succ j' =>
          have hj'k : j' < k := by omega
          have hcond : ¬ (j' + 1 = 0) := by omega
          have hcond2 : j' + 1 < m := by omega
          simp only [s, dite_eq_right hcond, dite_eq_left hcond2, Nat.add_sub_cancel]
          exact (hmid ⟨j', hj'k⟩).choose_spec.2.1
      have hr_lt_s : ∀ (j : ℕ) (hj : j < m), r ⟨j, hj⟩ < s ⟨j + 1, by omega⟩ := by
        intro j hj
        by_cases hjk : j < k
        · have hcond : ¬ (j + 1 = 0) := by omega
          have hcond2 : j + 1 < m := by omega
          simp only [s, dite_eq_right hcond, dite_eq_left hcond2, Nat.add_sub_cancel]
          exact (hmid ⟨j, hjk⟩).choose_spec.1
        · have hjeq : j = k := by omega
          subst hjeq
          have hcond : ¬ (j + 1 = 0) := by omega
          have hcond2 : ¬ (j + 1 < m) := by omega
          simp only [s, dite_eq_right hcond, dite_eq_right hcond2]
          exact hright.choose_spec.1
      have hs_mono : StrictMono s := by
        intro i₁ i₂ hij
        have hstep : ∀ (a : ℕ) (ha : a < m), s ⟨a, by omega⟩ < s ⟨a + 1, by omega⟩ := fun a ha ↦
          lt_trans (hs_lt_r a ha) (hr_lt_s a ha)
        obtain ⟨t, ht⟩ : ∃ t : ℕ, i₂.val = i₁.val + (t + 1) :=
          ⟨i₂.val - i₁.val - 1, by omega⟩
        have hchain :
            ∀ (t : ℕ) (hbound : i₁.val + (t + 1) < m + 1),
              s i₁ < s ⟨i₁.val + (t + 1), hbound⟩ := by
          intro t
          induction t with
          | zero =>
            intro _
            exact hstep i₁.val (by omega)
          | succ t ih_t =>
            intro _
            exact lt_trans (ih_t (by omega)) (hstep (i₁.val + (t + 1)) (by omega))
        have hres := hchain t (by omega)
        have hi₂_eq : (⟨i₁.val + (t + 1), by omega⟩ : Fin (m + 1)) = i₂ := Fin.ext ht.symm
        rwa [hi₂_eq] at hres
      have hs_neg : ∀ i : Fin (m + 1), s i < 0 := by
        intro i
        by_cases him : i.val < m
        · have hi_eq : (⟨i.val, by omega⟩ : Fin (m + 1)) = i := Fin.ext rfl
          rw [← hi_eq]
          exact lt_trans (hs_lt_r i.val him) (hrneg ⟨i.val, him⟩)
        · have hcond : ¬ (i.val = 0) := by omega
          simp only [s, dite_eq_right hcond, dite_eq_right him]
          exact hright.choose_spec.2.1
      have hs_root : ∀ i : Fin (m + 1), (eulerianPolyB ℝ (m + 1)).eval (s i) = 0 := by
        intro i
        by_cases hi0 : i.val = 0
        · simp only [s, dite_eq_left hi0]
          exact hc_left_root
        · by_cases him : i.val < m
          · simp only [s, dite_eq_right hi0, dite_eq_left him]
            exact (hmid ⟨i.val - 1, by omega⟩).choose_spec.2.2
          · simp only [s, dite_eq_right hi0, dite_eq_right him]
            exact hright.choose_spec.2.2
      have hs_prod :
          eulerianPolyB ℝ (m + 1) = ∏ i : Fin (m + 1), (X - C (s i)) :=
        eq_prod_X_sub_C_of_monic_of_strictMono_root
          (monic_eulerianPolyB ℝ (m + 1)) (natDegree_eulerianPolyB ℝ (m + 1)) hs_mono hs_root
      exact ⟨s, hs_mono, hs_neg, hs_root, hs_prod⟩

/-- Over $\mathbb{R}$, every Type B Eulerian polynomial $B_m(X)$ splits into linear factors. -/
theorem splits_eulerianPolyB_real (m : ℕ) : (eulerianPolyB ℝ m).Splits := by
  cases m with
  | zero =>
    rw [eulerianPolyB_zero]
    exact Splits.one
  | succ m =>
    obtain ⟨r, _, _, _, hprod, _⟩ :=
      exists_strictMono_roots_eulerianPolyB (Nat.succ_pos m)
    rw [hprod]
    exact Splits.prod fun i _ ↦ Splits.X_sub_C (r i)

end RealRoots

end Polynomial
