module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.Analysis.OrthogonalPolynomials.JacobiShift
import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Para-Jacobi Polynomials

Defines the Calogero–Yi–Szegő para-Jacobi polynomials `Polynomial.paraJacobiPoly K N M n lam` in
`K[X]` over any characteristic-zero field `K` and develops their exact representations in terms of
classical Jacobi polynomials `Polynomial.jacobiPoly`, monicity and degree `n`, boundary
evaluations at `±1`, the second-order Jacobi differential equation with negative integer parameters
`(-N, -M)`, the first- and higher-derivative parameter-shift identities, the reflection symmetry
`X ↦ -X`, and parameter recurrences.

## Main declarations

* `Polynomial.paraJacobiTheta1`, `Polynomial.paraJacobiTheta2`, `Polynomial.paraJacobiPoly`,
  `Polynomial.paraJacobiPoly_def`, `Polynomial.paraJacobiShiftCoeff`,
  `Polynomial.paraJacobiBoundaryConst`, `Polynomial.paraJacobiCritParam`,
  `Polynomial.paraJacobiReflectMap`, `Polynomial.paraJacobiFalling`,
  `Polynomial.paraJacobiMultiShiftCoeff`, `Polynomial.paraJacobiFalling_zero`,
  `Polynomial.paraJacobiFalling_one`, `Polynomial.paraJacobiMultiShiftCoeff_zero`,
  `Polynomial.paraJacobiReflectMap_zero`, `Polynomial.paraJacobiShiftCoeff_zero_right`.
* `Polynomial.paraJacobiTerm1_eq_jacobiPoly`, `Polynomial.paraJacobiTerm2_eq_jacobiPoly`,
  `Polynomial.paraJacobiPoly_eq_jacobiPoly_of_lt`, `Polynomial.paraJacobiPoly_eq_jacobiPoly_of_le`,
  `Polynomial.paraJacobiPoly_eq_of_le`, `Polynomial.natDegree_paraJacobiPoly`,
  `Polynomial.monic_paraJacobiPoly`, `Polynomial.paraJacobiPoly_ne_zero`.
* `Polynomial.eval_neg_one_paraJacobiTheta1`, `Polynomial.eval_neg_one_paraJacobiTheta2`,
  `Polynomial.eval_neg_one_paraJacobiPoly`, `Polynomial.eval_neg_one_paraJacobiPoly_of_le`,
  `Polynomial.eval_one_paraJacobiPoly`, `Polynomial.paraJacobiPoly_ode`,
  `Polynomial.derivative_paraJacobiPoly`, `Polynomial.iterate_derivative_paraJacobiPoly`,
  `Polynomial.paraJacobiPoly_comp_neg_X`, `Polynomial.paraJacobiPoly_eval_neg`.
* `Polynomial.paraJacobiCritParam_pos`, `Polynomial.paraJacobiBoundaryConst_pos`,
  `Polynomial.paraJacobiCritParam_pred`, `Polynomial.paraJacobiCritParam_sub`,
  `Polynomial.paraJacobiBoundaryConst_pred`, `Polynomial.paraJacobiBoundaryConst_sub`,
  `Polynomial.paraJacobiBoundaryConst_swap`.

## References

* Yves Grandati, Christiane Quesne, *$m$-step rational extensions of the trigonometric
  Darboux-Pöschl-Teller potential based on para-Jacobi polynomials*, arXiv:2410.05003 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

section Definitions

variable (K : Type*) [Field K]

/-- First Calogero–Yi basis polynomial `Θ_{n,1}^{(-N,-M)}(X)` in `K[X]` (supported on
`M ≤ k ≤ n`). -/
def paraJacobiTheta1 (N M n : ℕ) : K[X] :=
  ∑ k ∈ Finset.Ico M (n + 1),
    C (((-1 : K) ^ k * (((n + k - M - N)! : ℕ) : K)) /
      ((2 : K) ^ k * ((k ! : ℕ) : K) * (((k - M)! : ℕ) : K) * (((n - k)! : ℕ) : K))) *
      (1 + X) ^ k

/-- Definitional expansion of `Polynomial.paraJacobiTheta1`. -/
theorem paraJacobiTheta1_def (N M n : ℕ) :
    paraJacobiTheta1 K N M n =
      ∑ k ∈ Finset.Ico M (n + 1),
        C (((-1 : K) ^ k * (((n + k - M - N)! : ℕ) : K)) /
          ((2 : K) ^ k * ((k ! : ℕ) : K) * (((k - M)! : ℕ) : K) * (((n - k)! : ℕ) : K))) *
          (1 + X) ^ k := by
  rfl

/-- Second Calogero–Yi basis polynomial `Θ_{n,2}^{(-N,-M)}(X)` in `K[X]` (for `n < N + M`). -/
def paraJacobiTheta2 (N M n : ℕ) : K[X] :=
  ∑ k ∈ Finset.range (N + M - n),
    C (((-1 : K) ^ k * (((M - 1 - k)! : ℕ) : K)) /
      ((2 : K) ^ k * ((k ! : ℕ) : K) * (((N + M - n - 1 - k)! : ℕ) : K) *
        (((n - k)! : ℕ) : K))) * (1 + X) ^ k

/-- Definitional expansion of `Polynomial.paraJacobiTheta2`. -/
theorem paraJacobiTheta2_def (N M n : ℕ) :
    paraJacobiTheta2 K N M n =
      ∑ k ∈ Finset.range (N + M - n),
        C (((-1 : K) ^ k * (((M - 1 - k)! : ℕ) : K)) /
          ((2 : K) ^ k * ((k ! : ℕ) : K) * (((N + M - n - 1 - k)! : ℕ) : K) *
            (((n - k)! : ℕ) : K))) * (1 + X) ^ k := by
  rfl

/-- Monic Calogero–Yi para-Jacobi polynomial `p_n^{(-N,-M)}(X; λ) ∈ K[X]` over a field `K`.
For `n ≥ N + M` (reached when taking iterated derivatives), the second basis term vanishes and
`paraJacobiPoly K N M n lam` reduces to its first basis term. -/
def paraJacobiPoly (N M n : ℕ) (lam : K) : K[X] :=
  let c1 : K := ((-2 : K) ^ n * (((n - M)! : ℕ) : K) * ((n ! : ℕ) : K)) /
    (((2 * n - M - N)! : ℕ) : K)
  let t1 : K[X] := C c1 * paraJacobiTheta1 K N M n
  if n < N + M then
    let c2 : K := ((-2 : K) ^ n * (((2 * n - M - N + 1)! : ℕ) : K) *
      (((M + N - n - 1)! : ℕ) : K)) / (((n - N)! : ℕ) : K)
    t1 + C (lam * c2) * paraJacobiTheta2 K N M n
  else
    t1

/-- Definitional expansion of `Polynomial.paraJacobiPoly`. -/
theorem paraJacobiPoly_def (N M n : ℕ) (lam : K) :
    paraJacobiPoly K N M n lam =
      let c1 : K := ((-2 : K) ^ n * (((n - M)! : ℕ) : K) * ((n ! : ℕ) : K)) /
        (((2 * n - M - N)! : ℕ) : K)
      let t1 : K[X] := C c1 * paraJacobiTheta1 K N M n
      if n < N + M then
        let c2 : K := ((-2 : K) ^ n * (((2 * n - M - N + 1)! : ℕ) : K) *
          (((M + N - n - 1)! : ℕ) : K)) / (((n - N)! : ℕ) : K)
        t1 + C (lam * c2) * paraJacobiTheta2 K N M n
      else
        t1 := by
  rfl

/-- When `N + M ≤ n`, `paraJacobiPoly K N M n lam` is independent of `lam`. -/
theorem paraJacobiPoly_eq_of_le (N M n : ℕ) (hmn : N + M ≤ n) (lam₁ lam₂ : K) :
    paraJacobiPoly K N M n lam₁ = paraJacobiPoly K N M n lam₂ := by
  rw [paraJacobiPoly_def, paraJacobiPoly_def]
  split_ifs with hlt <;> [omega; rfl]

/-- Parameter-shift multiplier `a_n^{(N,M)} = (M + N - n - 1) / n` in the derivative identity. -/
def paraJacobiShiftCoeff (N M n : ℕ) : K :=
  ((M : K) + (N : K) - (n : K) - 1) / (n : K)

/-- Definitional formula for `Polynomial.paraJacobiShiftCoeff`. -/
theorem paraJacobiShiftCoeff_def (N M n : ℕ) :
    paraJacobiShiftCoeff K N M n = ((M : K) + (N : K) - (n : K) - 1) / (n : K) := by
  rfl

/-- Boundary normalization constant `b_n^{(N,M)} = 2^n (2n - N - M + 1)! (M - 1)! / (n! (n - N)!)`
entering `p_n^{(-N,-M)}(-1; λ)`. -/
def paraJacobiBoundaryConst (N M n : ℕ) : K :=
  ((2 : K) ^ n * (((2 * n - N - M + 1)! : ℕ) : K) * (((M - 1)! : ℕ) : K)) /
    (((n ! : ℕ) : K) * (((n - N)! : ℕ) : K))

/-- Definitional formula for `Polynomial.paraJacobiBoundaryConst`. -/
theorem paraJacobiBoundaryConst_def (N M n : ℕ) :
    paraJacobiBoundaryConst K N M n =
      ((2 : K) ^ n * (((2 * n - N - M + 1)! : ℕ) : K) * (((M - 1)! : ℕ) : K)) /
        (((n ! : ℕ) : K) * (((n - N)! : ℕ) : K)) := by
  rfl

/-- Critical regularity parameter threshold
`λ_n^{(N,M)} = n! (n - M)! (n - N)! / ((2n - N - M)! (2n - N - M + 1)! (N + M - n - 1)!)`. -/
def paraJacobiCritParam (N M n : ℕ) : K :=
  (((n ! : ℕ) : K) * (((n - M)! : ℕ) : K) * (((n - N)! : ℕ) : K)) /
    ((((2 * n - N - M)! : ℕ) : K) * (((2 * n - N - M + 1)! : ℕ) : K) *
      (((N + M - n - 1)! : ℕ) : K))

/-- Definitional formula for `Polynomial.paraJacobiCritParam`. -/
theorem paraJacobiCritParam_def (N M n : ℕ) :
    paraJacobiCritParam K N M n =
      (((n ! : ℕ) : K) * (((n - M)! : ℕ) : K) * (((n - N)! : ℕ) : K)) /
        ((((2 * n - N - M)! : ℕ) : K) * (((2 * n - N - M + 1)! : ℕ) : K) *
          (((N + M - n - 1)! : ℕ) : K)) := by
  rfl

/-- Reflection map `g_n^{(N,M)}(λ) = (-1)^{n - M} * ((-1)^{n - N + 1} * λ + λ_n^{(N,M)})`. -/
def paraJacobiReflectMap (N M n : ℕ) (lam : K) : K :=
  (-1 : K) ^ (n - M) * ((-1 : K) ^ (n - N + 1) * lam + paraJacobiCritParam K N M n)

/-- Definitional formula for `Polynomial.paraJacobiReflectMap`. -/
theorem paraJacobiReflectMap_def (N M n : ℕ) (lam : K) :
    paraJacobiReflectMap K N M n lam =
      (-1 : K) ^ (n - M) * ((-1 : K) ^ (n - N + 1) * lam + paraJacobiCritParam K N M n) := by
  rfl

/-- Cast falling factorial `(m)_k = m(m - 1)⋯(m - k + 1)` in `K`. -/
def paraJacobiFalling (m k : ℕ) : K :=
  ((Nat.descFactorial m k : ℕ) : K)

/-- Definitional formula for `Polynomial.paraJacobiFalling`. -/
theorem paraJacobiFalling_def (m k : ℕ) :
    paraJacobiFalling K m k = ((Nat.descFactorial m k : ℕ) : K) := by
  rfl

/-- Iterated-derivative parameter-shift multiplier `A_n^{(N,M;k)} = (N + M - n - 1)_k / (n)_k`. -/
def paraJacobiMultiShiftCoeff (N M n k : ℕ) : K :=
  paraJacobiFalling K (N + M - n - 1) k / paraJacobiFalling K n k

/-- Definitional formula for `Polynomial.paraJacobiMultiShiftCoeff`. -/
theorem paraJacobiMultiShiftCoeff_def (N M n k : ℕ) :
    paraJacobiMultiShiftCoeff K N M n k =
      paraJacobiFalling K (N + M - n - 1) k / paraJacobiFalling K n k := by
  rfl

@[simp]
theorem paraJacobiFalling_zero (m : ℕ) : paraJacobiFalling K m 0 = 1 := by
  simp [paraJacobiFalling]

@[simp]
theorem paraJacobiFalling_one (m : ℕ) : paraJacobiFalling K m 1 = (m : K) := by
  simp [paraJacobiFalling]

@[simp]
theorem paraJacobiMultiShiftCoeff_zero (N M n : ℕ) : paraJacobiMultiShiftCoeff K N M n 0 = 1 := by
  simp [paraJacobiMultiShiftCoeff]

@[simp]
theorem paraJacobiReflectMap_zero (N M n : ℕ) :
    paraJacobiReflectMap K N M n 0 = (-1 : K) ^ (n - M) * paraJacobiCritParam K N M n := by
  simp [paraJacobiReflectMap]

@[simp]
theorem paraJacobiShiftCoeff_zero_right (N M : ℕ) : paraJacobiShiftCoeff K N M 0 = 0 := by
  simp [paraJacobiShiftCoeff]

/-- Pointwise evaluation at `X = -1` of the first basis sum: `Θ_{n,1}^{(-N,-M)}(-1) = 0`
whenever `1 ≤ M`. -/
@[simp]
theorem eval_neg_one_paraJacobiTheta1 (N M n : ℕ) (hM1 : 1 ≤ M) :
    (paraJacobiTheta1 K N M n).eval (-1) = 0 := by
  unfold paraJacobiTheta1
  rw [eval_finsetSum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkM : M ≤ k := (Finset.mem_Ico.mp hk).1
  simp [show (1 : K) + (-1 : K) = 0 by ring, zero_pow (by omega : k ≠ 0)]

/-- Pointwise evaluation at `X = -1` of the second basis sum:
`Θ_{n,2}^{(-N,-M)}(-1) = (M - 1)! / ((N + M - n - 1)! * n!)` whenever `n < N + M`. -/
theorem eval_neg_one_paraJacobiTheta2 (N M n : ℕ) (hnm : n < N + M) :
    (paraJacobiTheta2 K N M n).eval (-1) =
      (((M - 1)! : ℕ) : K) / ((((N + M - n - 1)! : ℕ) : K) * ((n ! : ℕ) : K)) := by
  unfold paraJacobiTheta2
  rw [eval_finsetSum, Finset.sum_eq_single 0]
  · simp [div_mul_eq_div_div]
  · intro k _ hk0
    simp [show (1 : K) + (-1 : K) = 0 by ring, zero_pow hk0]
  · intro h0
    exfalso
    exact h0 (Finset.mem_range.mpr (by omega))

end Definitions

section Helpers

private lemma neg_one_pow_eq_of_even {K : Type*} [Ring K] {a b : ℕ}
    (h : ∃ k : ℕ, a + b = 2 * k) : (-1 : K) ^ a = (-1 : K) ^ b := by
  rcases h with ⟨k, hk⟩
  have hab : (-1 : K) ^ a * (-1 : K) ^ b = 1 := by
    rw [← pow_add, hk, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : K) ^ a = (-1 : K) ^ a * ((-1 : K) ^ b * (-1 : K) ^ b) := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = ((-1 : K) ^ a * (-1 : K) ^ b) * (-1 : K) ^ b := by rw [mul_assoc]
    _ = (-1 : K) ^ b := by rw [hab, one_mul]

private lemma neg_two_pow_eq {K : Type*} [CommRing K] (m : ℕ) :
    (-2 : K) ^ m = (-1 : K) ^ m * (2 : K) ^ m := by
  rw [← mul_pow]
  congr 1
  ring

private lemma half_add_one_pow {K : Type*} [Field K] (j : ℕ) :
    (C (2 : K)⁻¹ * (X + 1)) ^ j = C ((2 : K) ^ j)⁻¹ * (1 + X) ^ j := by
  rw [mul_pow, ← map_pow, inv_pow]
  congr 2
  ring

private lemma negOnePow_smul_eq {K : Type*} [Ring K] (m : ℕ) (x : K) :
    Int.negOnePow m • x = (-1 : K) ^ m * x := by
  rw [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]

section ImplicitFieldHelpers

variable {K : Type*} [Field K] [CharZero K]

private lemma fac_ne_zero (m : ℕ) : ((m ! : ℕ) : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)

private lemma pow_two_ne_zero (m : ℕ) : (2 : K) ^ m ≠ 0 :=
  pow_ne_zero m two_ne_zero

private lemma ring_choose_nat_eq_factorial (a b : ℕ) (hba : b ≤ a) :
    Ring.choose (a : K) b = ((a ! : ℕ) : K) / (((b ! : ℕ) : K) * (((a - b)! : ℕ) : K)) := by
  rw [Ring.choose_natCast, Nat.choose_eq_factorial_div_factorial hba]
  have hdvd : b ! * (a - b)! ∣ a ! := Nat.factorial_mul_factorial_dvd_factorial hba
  have hne : ((b ! * (a - b)! : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero b) (Nat.factorial_ne_zero (a - b)))
  rw [Nat.cast_div hdvd hne, Nat.cast_mul]

private lemma ring_choose_neg_nat_eq_factorial (a b : ℕ) (ha : 1 ≤ a) :
    Ring.choose (-(a : K)) b =
      (-1 : K) ^ b * (((a + b - 1)! : ℕ) : K) /
        (((b ! : ℕ) : K) * (((a - 1)! : ℕ) : K)) := by
  rw [Ring.choose_neg, negOnePow_smul_eq]
  have hsum : (a : K) + (b : K) - 1 = ((a + b - 1 : ℕ) : K) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hsum, ring_choose_nat_eq_factorial (a + b - 1) b (by omega),
    show a + b - 1 - b = a - 1 by omega]
  ring

end ImplicitFieldHelpers

private lemma jacobiPoly_eq_sum_add_one (K : Type*) [Field K] [CharZero K]
    (α β : K) (m : ℕ) :
    jacobiPoly K α β m = ∑ j ∈ range (m + 1),
      C ((-1 : K) ^ (m - j) * Ring.choose (β + m) (m - j) *
        Ring.choose (m + α + β + j) j) * (C (2 : K)⁻¹ * (X + 1)) ^ j := by
  have h := congrArg (fun P : K[X] ↦ C ((-1 : K) ^ m) * P.comp (-X))
    (jacobiPoly_eq_sum_sub_one K β α m)
  have hL : C ((-1 : K) ^ m) * (jacobiPoly K β α m).comp (-X) = jacobiPoly K α β m := by
    rw [jacobiPoly_comp_neg_X, ← mul_assoc, ← map_mul, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, map_one, one_mul]
  rw [hL] at h
  refine h.trans ?_
  simp only [sum_comp, mul_comp, C_comp, pow_comp, sub_comp, X_comp, one_comp, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hneg : (C (2 : K)⁻¹ * (-X - 1)) ^ j = (-1 : K[X]) ^ j * (C (2 : K)⁻¹ * (X + 1)) ^ j := by
    rw [← mul_pow]
    congr 1
    ring
  have hpow : C ((-1 : K) ^ m) * (-1 : K[X]) ^ j = C ((-1 : K) ^ (m - j)) := by
    rw [← map_one C, ← map_neg, ← map_pow, ← map_mul, ← pow_add]
    congr 1
    exact neg_one_pow_eq_of_even ⟨m, by omega⟩
  rw [hneg]
  calc
    C ((-1 : K) ^ m) * (C (Ring.choose (β + ↑m) (m - j) *
        Ring.choose (↑m + β + α + ↑j) j) * ((-1 : K[X]) ^ j * (C 2⁻¹ * (X + 1)) ^ j))
      = (C ((-1 : K) ^ m) * (-1 : K[X]) ^ j) *
          C (Ring.choose (β + ↑m) (m - j) * Ring.choose (↑m + β + α + ↑j) j) *
          (C 2⁻¹ * (X + 1)) ^ j := by ring
    _ = C ((-1 : K) ^ (m - j) * Ring.choose (β + ↑m) (m - j) *
          Ring.choose (↑m + α + β + ↑j) j) * (C 2⁻¹ * (X + 1)) ^ j := by
        rw [hpow, ← map_mul, show (m : K) + β + α + (j : K) = (m : K) + α + β + (j : K) by ring,
          mul_assoc]

private lemma jacobiODE_linear (K : Type*) [Field K] (α β : K) (n : ℕ) :
    let L : K[X] → K[X] := fun P ↦
      (1 - X ^ 2) * P.derivative.derivative + (C (β - α) - C (α + β + 2) * X) * P.derivative +
        C ((n : K) * ((n : K) + α + β + 1)) * P
    (∀ P Q, L (P + Q) = L P + L Q) ∧ (∀ c P, L (C c * P) = C c * L P) := by
  dsimp only
  refine ⟨fun P Q ↦ ?_, fun c P ↦ ?_⟩
  · simp only [derivative_add]
    ring
  · simp only [derivative_C_mul]
    ring

end Helpers

section JacobiBridge

variable (K : Type*) [Field K] [CharZero K]

/-- Exact representation of the first Calogero–Yi basis term as
`(2^{n-M} (n-N)! (n-M)! / (2n-N-M)!) * (X + 1)^M * P_{n-M}^{(-N, M)}(X)`. -/
theorem paraJacobiTerm1_eq_jacobiPoly (N M n : ℕ) (hN : N ≤ n) (hM : M ≤ n) :
    C (((-2 : K) ^ n * (((n - M)! : ℕ) : K) * ((n ! : ℕ) : K)) /
        (((2 * n - M - N)! : ℕ) : K)) * paraJacobiTheta1 K N M n =
      C (((2 : K) ^ (n - M) * (((n - N)! : ℕ) : K) * (((n - M)! : ℕ) : K)) /
        (((2 * n - N - M)! : ℕ) : K)) *
        (X + 1) ^ M * jacobiPoly K (-(N : K)) (M : K) (n - M) := by
  rw [paraJacobiTheta1, sum_Ico_eq_sum_range, show n + 1 - M = (n - M) + 1 by omega,
    jacobiPoly_eq_sum_add_one K (-(N : K)) (M : K) (n - M), mul_sum, mul_assoc, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n - M := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hp1 : (1 + X : K[X]) ^ (M + j) = (X + 1) ^ M * (1 + X) ^ j := by
    rw [pow_add]
    congr 1
    ring
  have hch1 : Ring.choose ((M : K) + ((n - M : ℕ) : K)) (n - M - j) =
      ((n ! : ℕ) : K) / ((((n - M - j)! : ℕ) : K) * (((M + j)! : ℕ) : K)) := by
    have hMsum : (M : K) + ((n - M : ℕ) : K) = (n : K) := by
      rw [Nat.cast_sub hM]
      ring
    rw [hMsum, ring_choose_nat_eq_factorial n (n - M - j) (by omega),
      show n - (n - M - j) = M + j by omega]
  have hch2 : Ring.choose (((n - M : ℕ) : K) + (-(N : K)) + (M : K) + (j : K)) j =
      (((n - N + j)! : ℕ) : K) / (((j ! : ℕ) : K) * (((n - N)! : ℕ) : K)) := by
    have hNsum : ((n - M : ℕ) : K) + (-(N : K)) + (M : K) + (j : K) =
        ((n - N + j : ℕ) : K) := by
      rw [Nat.cast_sub hM]
      push_cast
      rw [Nat.cast_sub hN]
      ring
    rw [hNsum, ring_choose_nat_eq_factorial (n - N + j) j (by omega),
      show n - N + j - j = n - N by omega]
  rw [hp1, half_add_one_pow, hch1, hch2, show 2 * n - M - N = 2 * n - N - M by omega,
    show n + (M + j) - M - N = n - N + j by omega, show M + j - M = j by omega,
    show n - (M + j) = n - M - j by omega]
  have hL : ∀ a b : K, (C a * (C b * ((X + 1 : K[X]) ^ M * (1 + X) ^ j))) =
      C (a * b) * ((X + 1) ^ M * (1 + X) ^ j) := fun a b ↦ by
    simp only [map_mul]
    ring
  have hR : ∀ a b c : K,
      C a * (X + 1 : K[X]) ^ M * (C b * (C c * (1 + X) ^ j)) =
        C (a * b * c) * ((X + 1) ^ M * (1 + X) ^ j) := fun a b c ↦ by
    simp only [map_mul]
    ring
  rw [hL, hR]
  congr 1
  congr 1
  have hsign : (-1 : K) ^ (n - M - j) = (-1 : K) ^ n * (-1 : K) ^ (M + j) := by
    rw [← pow_add]
    exact neg_one_pow_eq_of_even ⟨n, by omega⟩
  have hpow2 : (2 : K) ^ n = (2 : K) ^ (n - M) * (2 : K) ^ M := by
    rw [← pow_add, Nat.sub_add_cancel hM]
  have hpow2j : (2 : K) ^ (M + j) = (2 : K) ^ M * (2 : K) ^ j := pow_add 2 M j
  rw [neg_two_pow_eq, hsign, hpow2, hpow2j]
  have hnz1 : (((2 * n - N - M)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz2 : (((n - N)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz3 : (((M + j)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz4 : ((j ! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz5 : (((n - M - j)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz6 : (2 : K) ^ M ≠ 0 := pow_two_ne_zero _
  have hnz7 : (2 : K) ^ j ≠ 0 := pow_two_ne_zero _
  field_simp [hnz1, hnz2, hnz3, hnz4, hnz5, hnz6, hnz7]

/-- Exact representation of the second Calogero–Yi basis term (for `max N M ≤ n < N + M`) as
`((-2)^n (2n - N - M + 1)! (N + M - 1 - n)! / n!) * P_{N + M - 1 - n}^{(-N, -M)}(X)`. -/
theorem paraJacobiTerm2_eq_jacobiPoly (N M n : ℕ) (hN : N ≤ n) (hM : M ≤ n)
    (hnm : n < N + M) :
    C (((-2 : K) ^ n * (((2 * n - M - N + 1)! : ℕ) : K) * (((M + N - n - 1)! : ℕ) : K)) /
        (((n - N)! : ℕ) : K)) * paraJacobiTheta2 K N M n =
      C (((-2 : K) ^ n * (((2 * n - N - M + 1)! : ℕ) : K) *
        (((N + M - 1 - n)! : ℕ) : K)) / ((n ! : ℕ) : K)) *
        jacobiPoly K (-(N : K)) (-(M : K)) (N + M - 1 - n) := by
  set m : ℕ := N + M - 1 - n
  have hmN : M + N - n - 1 = m := by omega
  have hm_lt_n : m < n := by omega
  rw [paraJacobiTheta2, show N + M - n = m + 1 by omega, hmN,
    jacobiPoly_eq_sum_add_one K (-(N : K)) (-(M : K)) m, mul_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hch1 : Ring.choose (-(M : K) + (m : K)) (m - k) =
      (-1 : K) ^ (m - k) * (((M - 1 - k)! : ℕ) : K) /
        ((((m - k)! : ℕ) : K) * (((n - N)! : ℕ) : K)) := by
    have harg : -(M : K) + (m : K) = -(((n - N + 1 : ℕ) : K)) := by
      rw [show m = N + M - 1 - n by rfl, Nat.cast_sub (by omega : n ≤ N + M - 1),
        Nat.cast_sub (by omega : 1 ≤ N + M)]
      push_cast
      rw [Nat.cast_sub hN]
      ring
    rw [harg, ring_choose_neg_nat_eq_factorial (n - N + 1) (m - k) (by omega),
      show n - N + 1 + (m - k) - 1 = M - 1 - k by omega,
      show n - N + 1 - 1 = n - N by omega]
  have hch2 : Ring.choose ((m : K) + (-(N : K)) + (-(M : K)) + (k : K)) k =
      (-1 : K) ^ k * ((n ! : ℕ) : K) / (((k ! : ℕ) : K) * (((n - k)! : ℕ) : K)) := by
    have harg : (m : K) + (-(N : K)) + (-(M : K)) + (k : K) =
        -(((n + 1 - k : ℕ) : K)) := by
      rw [show m = N + M - 1 - n by rfl, Nat.cast_sub (by omega : n ≤ N + M - 1),
        Nat.cast_sub (by omega : 1 ≤ N + M), Nat.cast_sub (by omega : k ≤ n + 1)]
      push_cast
      ring
    rw [harg, ring_choose_neg_nat_eq_factorial (n + 1 - k) k (by omega),
      show n + 1 - k + k - 1 = n by omega, show n + 1 - k - 1 = n - k by omega]
  rw [half_add_one_pow, hch1, hch2, show 2 * n - M - N + 1 = 2 * n - N - M + 1 by omega,
    show m + 1 - 1 - k = m - k by omega]
  have hL : ∀ a b : K, C a * (C b * (1 + X : K[X]) ^ k) = C (a * b) * (1 + X) ^ k :=
    fun a b ↦ by simp only [map_mul]; ring
  have hR : ∀ a b c : K, C a * (C b * (C c * (1 + X : K[X]) ^ k)) =
      C (a * b * c) * (1 + X) ^ k := fun a b c ↦ by simp only [map_mul]; ring
  rw [hL, hR]
  congr 1
  congr 1
  have hnz1 : ((n ! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz2 : (((n - N)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz3 : ((k ! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz4 : (((m - k)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz5 : (((n - k)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz6 : (2 : K) ^ k ≠ 0 := pow_two_ne_zero _
  have hsq : (-1 : K) ^ (m - k) * (-1 : K) ^ (m - k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [show (-1 : K) ^ (m - k) * ((-1 : K) ^ (m - k) * (((M - 1 - k)! : ℕ) : K) /
      ((((m - k)! : ℕ) : K) * (((n - N)! : ℕ) : K))) =
      ((-1 : K) ^ (m - k) * (-1 : K) ^ (m - k)) * (((M - 1 - k)! : ℕ) : K) /
        ((((m - k)! : ℕ) : K) * (((n - N)! : ℕ) : K)) by ring, hsq, one_mul]
  field_simp [hnz1, hnz2, hnz3, hnz4, hnz5, hnz6]

/-- Complete classical Jacobi representation of `paraJacobiPoly K N M n lam` for
`max N M ≤ n < N + M`. -/
theorem paraJacobiPoly_eq_jacobiPoly_of_lt (N M n : ℕ) (hN : N ≤ n) (hM : M ≤ n)
    (hnm : n < N + M) (lam : K) :
    paraJacobiPoly K N M n lam =
      C (((2 : K) ^ (n - M) * (((n - N)! : ℕ) : K) * (((n - M)! : ℕ) : K)) /
        (((2 * n - N - M)! : ℕ) : K)) *
        (X + 1) ^ M * jacobiPoly K (-(N : K)) (M : K) (n - M) +
      C (lam * (((-2 : K) ^ n * (((2 * n - N - M + 1)! : ℕ) : K) *
        (((N + M - 1 - n)! : ℕ) : K)) / ((n ! : ℕ) : K))) *
        jacobiPoly K (-(N : K)) (-(M : K)) (N + M - 1 - n) := by
  rw [paraJacobiPoly_def]
  split_ifs
  dsimp only
  rw [paraJacobiTerm1_eq_jacobiPoly K N M n hN hM, map_mul, mul_assoc (C lam),
    paraJacobiTerm2_eq_jacobiPoly K N M n hN hM hnm, ← mul_assoc (C lam), ← map_mul]

/-- Complete classical Jacobi representation of `paraJacobiPoly K N M n lam` in the degenerate
regime `max N M ≤ n` and `N + M ≤ n` (reached by high-order derivatives). -/
theorem paraJacobiPoly_eq_jacobiPoly_of_le (N M n : ℕ) (hN : N ≤ n) (hM : M ≤ n)
    (hmn : N + M ≤ n) (lam : K) :
    paraJacobiPoly K N M n lam =
      C (((2 : K) ^ (n - M) * (((n - N)! : ℕ) : K) * (((n - M)! : ℕ) : K)) /
        (((2 * n - N - M)! : ℕ) : K)) *
        (X + 1) ^ M * jacobiPoly K (-(N : K)) (M : K) (n - M) := by
  rw [paraJacobiPoly_def]
  split_ifs with hlt
  · omega
  · dsimp only
    exact paraJacobiTerm1_eq_jacobiPoly K N M n hN hM

end JacobiBridge

section Properties

variable (K : Type*) [Field K] [CharZero K]

private lemma term1_monic_and_natDegree (N M n : ℕ) (hN : N ≤ n) (hM : M ≤ n) :
    let T1 : K[X] :=
      C (((2 : K) ^ (n - M) * (((n - N)! : ℕ) : K) * (((n - M)! : ℕ) : K)) /
        (((2 * n - N - M)! : ℕ) : K)) *
        (X + 1) ^ M * jacobiPoly K (-(N : K)) (M : K) (n - M)
    T1.natDegree = n ∧ T1.Monic := by
  intro T1
  set c1 : K := ((2 : K) ^ (n - M) * (((n - N)! : ℕ) : K) * (((n - M)! : ℕ) : K)) /
    (((2 * n - N - M)! : ℕ) : K)
  set P : K[X] := jacobiPoly K (-(N : K)) (M : K) (n - M)
  have hc1_ne : c1 ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_two_ne_zero _) (fac_ne_zero _)) (fac_ne_zero _))
    (fac_ne_zero _)
  have hPcoeff : P.coeff (n - M) = c1⁻¹ := by
    dsimp only [P]
    rw [coeff_jacobiPoly_self]
    have hsum : (-(N : K) + (M : K) + 2 * ((n - M : ℕ) : K)) =
        ((2 * n - N - M : ℕ) : K) := by
      rw [Nat.cast_sub hM, Nat.cast_sub (by omega : M ≤ 2 * n - N),
        Nat.cast_sub (by omega : N ≤ 2 * n)]
      push_cast
      ring
    have hreg : n - M ≤ 2 * n - N - M := by omega
    rw [hsum, ring_choose_nat_eq_factorial (2 * n - N - M) (n - M) hreg,
      show 2 * n - N - M - (n - M) = n - N by omega]
    dsimp only [c1]
    have hnz1 : (((n - N)! : ℕ) : K) ≠ 0 := fac_ne_zero _
    have hnz2 : (((n - M)! : ℕ) : K) ≠ 0 := fac_ne_zero _
    have hnz3 : (((2 * n - N - M)! : ℕ) : K) ≠ 0 := fac_ne_zero _
    have hnz4 : (2 : K) ^ (n - M) ≠ 0 := pow_two_ne_zero _
    field_simp [hnz1, hnz2, hnz3, hnz4]
  have hPne : P ≠ 0 := fun h0 ↦ by
    rw [h0, coeff_zero] at hPcoeff
    exact inv_ne_zero hc1_ne hPcoeff.symm
  have hPdeg : P.natDegree = n - M :=
    le_antisymm (natDegree_jacobiPoly_le K _ _ (n - M))
      (le_natDegree_of_ne_zero (by rw [hPcoeff]; exact inv_ne_zero hc1_ne))
  have hXM : ((X + 1 : K[X]) ^ M).Monic := (monic_X_add_C 1).pow M
  have hXM_deg : ((X + 1 : K[X]) ^ M).natDegree = M := by
    rw [natDegree_pow, show (X + 1 : K[X]) = X + C 1 by rw [map_one], natDegree_X_add_C, mul_one]
  have hmul_deg : ((X + 1 : K[X]) ^ M * P).natDegree = n := by
    rw [hXM.natDegree_mul' hPne, hXM_deg, hPdeg, Nat.add_sub_of_le hM]
  have hdeg : T1.natDegree = n := by
    rw [show T1 = C c1 * ((X + 1 : K[X]) ^ M * P) by ring,
      natDegree_C_mul hc1_ne, hmul_deg]
  refine ⟨hdeg, ?_⟩
  have hlc_nz : ((X + 1 : K[X]) ^ M).leadingCoeff * P.leadingCoeff ≠ 0 := by
    rw [hXM.leadingCoeff, leadingCoeff, hPdeg, hPcoeff]
    exact mul_ne_zero one_ne_zero (inv_ne_zero hc1_ne)
  have hlc_prod : ((X + 1 : K[X]) ^ M * P).leadingCoeff = c1⁻¹ := by
    rw [leadingCoeff_mul' hlc_nz, hXM.leadingCoeff, one_mul, leadingCoeff, hPdeg, hPcoeff]
  have hmul_coeff : ((X + 1 : K[X]) ^ M * P).coeff n = c1⁻¹ := by
    rwa [← hmul_deg, ← leadingCoeff]
  rw [Monic, leadingCoeff, hdeg, show T1 = C c1 * ((X + 1 : K[X]) ^ M * P) by ring,
    coeff_C_mul, hmul_coeff, mul_inv_cancel₀ hc1_ne]

/-- Every para-Jacobi polynomial `p_n^{(-N,-M)}(X; λ)` with `max N M ≤ n` has exact degree `n`. -/
theorem natDegree_paraJacobiPoly (N M n : ℕ) (hN : N ≤ n) (hM : M ≤ n) (lam : K) :
    (paraJacobiPoly K N M n lam).natDegree = n := by
  by_cases hnm : n < N + M
  · rw [paraJacobiPoly_eq_jacobiPoly_of_lt K N M n hN hM hnm lam]
    obtain ⟨hdeg1, _⟩ := term1_monic_and_natDegree K N M n hN hM
    set T1 := C (((2 : K) ^ (n - M) * (((n - N)! : ℕ) : K) * (((n - M)! : ℕ) : K)) /
      (((2 * n - N - M)! : ℕ) : K)) *
      (X + 1) ^ M * jacobiPoly K (-(N : K)) (M : K) (n - M)
    set T2 := C (lam * (((-2 : K) ^ n * (((2 * n - N - M + 1)! : ℕ) : K) *
      (((N + M - 1 - n)! : ℕ) : K)) / ((n ! : ℕ) : K))) *
      jacobiPoly K (-(N : K)) (-(M : K)) (N + M - 1 - n)
    have hdeg2 : T2.natDegree < T1.natDegree := by
      rw [hdeg1]
      exact (natDegree_C_mul_le _ _).trans_lt
        ((natDegree_jacobiPoly_le K _ _ (N + M - 1 - n)).trans_lt (by omega))
    rw [natDegree_add_eq_left_of_natDegree_lt hdeg2, hdeg1]
  · rw [paraJacobiPoly_eq_jacobiPoly_of_le K N M n hN hM (by omega) lam]
    exact (term1_monic_and_natDegree K N M n hN hM).1

/-- Every para-Jacobi polynomial `p_n^{(-N,-M)}(X; λ)` with `max N M ≤ n` is monic. -/
theorem monic_paraJacobiPoly (N M n : ℕ) (hN : N ≤ n) (hM : M ≤ n) (lam : K) :
    (paraJacobiPoly K N M n lam).Monic := by
  by_cases hnm : n < N + M
  · rw [paraJacobiPoly_eq_jacobiPoly_of_lt K N M n hN hM hnm lam]
    obtain ⟨hdeg1, hmon1⟩ := term1_monic_and_natDegree K N M n hN hM
    set T1 := C (((2 : K) ^ (n - M) * (((n - N)! : ℕ) : K) * (((n - M)! : ℕ) : K)) /
      (((2 * n - N - M)! : ℕ) : K)) *
      (X + 1) ^ M * jacobiPoly K (-(N : K)) (M : K) (n - M)
    set T2 := C (lam * (((-2 : K) ^ n * (((2 * n - N - M + 1)! : ℕ) : K) *
      (((N + M - 1 - n)! : ℕ) : K)) / ((n ! : ℕ) : K))) *
      jacobiPoly K (-(N : K)) (-(M : K)) (N + M - 1 - n)
    have hdeg2 : T2.natDegree < T1.natDegree := by
      rw [hdeg1]
      exact (natDegree_C_mul_le _ _).trans_lt
        ((natDegree_jacobiPoly_le K _ _ (N + M - 1 - n)).trans_lt (by omega))
    have hT1_ne : T1 ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hdeg1
      omega
    by_cases hT2 : T2 = 0
    · rw [hT2, add_zero]
      exact hmon1
    · exact Monic.add_of_left hmon1
        (by rw [degree_eq_natDegree hT1_ne]; exact (natDegree_lt_iff_degree_lt hT2).mp hdeg2)
  · rw [paraJacobiPoly_eq_jacobiPoly_of_le K N M n hN hM (by omega) lam]
    exact (term1_monic_and_natDegree K N M n hN hM).2

/-- Every para-Jacobi polynomial `p_n^{(-N,-M)}(X; λ)` with `max N M ≤ n` is nonzero. -/
theorem paraJacobiPoly_ne_zero (N M n : ℕ) (hN : N ≤ n) (hM : M ≤ n) (lam : K) :
    paraJacobiPoly K N M n lam ≠ 0 :=
  (monic_paraJacobiPoly K N M n hN hM lam).ne_zero

/-- Pointwise evaluation at `X = -1`: `p_n^{(-N,-M)}(-1; λ) = (-1)^n * λ * b_n^{(N,M)}`
when `1 ≤ M` and `max N M ≤ n < N + M`. -/
theorem eval_neg_one_paraJacobiPoly (N M n : ℕ) (hM1 : 1 ≤ M) (hN : N ≤ n) (hM : M ≤ n)
    (hnm : n < N + M) (lam : K) :
    (paraJacobiPoly K N M n lam).eval (-1) =
      (-1 : K) ^ n * lam * paraJacobiBoundaryConst K N M n := by
  rw [paraJacobiPoly_eq_jacobiPoly_of_lt K N M n hN hM hnm lam]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_C,
    show (-1 : K) + 1 = 0 by ring, zero_pow (by omega : M ≠ 0), mul_zero, zero_mul, zero_add,
    eval_neg_one_jacobiPoly]
  have hch : Ring.choose (-(M : K) + ((N + M - 1 - n : ℕ) : K)) (N + M - 1 - n) =
      (-1 : K) ^ (N + M - 1 - n) * (((M - 1)! : ℕ) : K) /
        ((((N + M - 1 - n)! : ℕ) : K) * (((n - N)! : ℕ) : K)) := by
    have harg : -(M : K) + ((N + M - 1 - n : ℕ) : K) = -(((n - N + 1 : ℕ) : K)) := by
      rw [Nat.cast_sub (by omega : n ≤ N + M - 1), Nat.cast_sub (by omega : 1 ≤ N + M)]
      push_cast
      rw [Nat.cast_sub hN]
      ring
    rw [harg, ring_choose_neg_nat_eq_factorial (n - N + 1) (N + M - 1 - n) (by omega),
      show n - N + 1 + (N + M - 1 - n) - 1 = M - 1 by omega,
      show n - N + 1 - 1 = n - N by omega]
  rw [hch, paraJacobiBoundaryConst, neg_two_pow_eq]
  have hsq : (-1 : K) ^ (N + M - 1 - n) * (-1 : K) ^ (N + M - 1 - n) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hnz2 : (((N + M - 1 - n)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  calc
    lam * (((-1 : K) ^ n * (2 : K) ^ n * (((2 * n - N - M + 1)! : ℕ) : K) *
          (((N + M - 1 - n)! : ℕ) : K)) / ((n ! : ℕ) : K)) *
        ((-1 : K) ^ (N + M - 1 - n) *
          ((-1 : K) ^ (N + M - 1 - n) * (((M - 1)! : ℕ) : K) /
            ((((N + M - 1 - n)! : ℕ) : K) * (((n - N)! : ℕ) : K))))
      = ((-1 : K) ^ (N + M - 1 - n) * (-1 : K) ^ (N + M - 1 - n)) *
          ((-1 : K) ^ n * lam * (((2 : K) ^ n * (((2 * n - N - M + 1)! : ℕ) : K) *
            (((M - 1)! : ℕ) : K)) / (((n ! : ℕ) : K) * (((n - N)! : ℕ) : K)))) *
          ((((N + M - 1 - n)! : ℕ) : K) / (((N + M - 1 - n)! : ℕ) : K)) := by ring
    _ = 1 * ((-1 : K) ^ n * lam * (((2 : K) ^ n * (((2 * n - N - M + 1)! : ℕ) : K) *
          (((M - 1)! : ℕ) : K)) / (((n ! : ℕ) : K) * (((n - N)! : ℕ) : K)))) * 1 := by
        rw [hsq, div_self hnz2]
    _ = _ := by ring

/-- Pointwise evaluation at `X = -1` vanishes identically when `N + M ≤ n`. -/
theorem eval_neg_one_paraJacobiPoly_of_le (N M n : ℕ) (hM1 : 1 ≤ M) (hN : N ≤ n)
    (hM : M ≤ n) (hmn : N + M ≤ n) (lam : K) :
    (paraJacobiPoly K N M n lam).eval (-1) = 0 := by
  rw [paraJacobiPoly_eq_jacobiPoly_of_le K N M n hN hM hmn lam, eval_mul, eval_mul, eval_pow]
  have h0 : (X + 1 : K[X]).eval (-1) = 0 := by simp
  rw [h0, zero_pow (by omega : M ≠ 0), mul_zero, zero_mul]

/-- Repaired pointwise evaluation at `X = +1`:
`p_n^{(-N,-M)}(1; λ) = b_n^{(M,N)} * g_n^{(N,M)}(λ)` when `1 ≤ N` and
`max N M ≤ n < N + M` (note the swapped indices `(M, N)` on `paraJacobiBoundaryConst`). -/
theorem eval_one_paraJacobiPoly (N M n : ℕ) (hN1 : 1 ≤ N)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) (lam : K) :
    (paraJacobiPoly K N M n lam).eval 1 =
      paraJacobiBoundaryConst K M N n * paraJacobiReflectMap K N M n lam := by
  rw [paraJacobiPoly_eq_jacobiPoly_of_lt K N M n hN hM hnm lam]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_C, one_add_one_eq_two,
    eval_one_jacobiPoly]
  have hch1 : Ring.choose (-(N : K) + ((n - M : ℕ) : K)) (n - M) =
      (-1 : K) ^ (n - M) * (((N - 1)! : ℕ) : K) /
        ((((n - M)! : ℕ) : K) * (((N + M - 1 - n)! : ℕ) : K)) := by
    have harg : -(N : K) + ((n - M : ℕ) : K) = -(((N + M - n : ℕ) : K)) := by
      rw [Nat.cast_sub hM, Nat.cast_sub (by omega : n ≤ N + M)]
      push_cast
      ring
    rw [harg, ring_choose_neg_nat_eq_factorial (N + M - n) (n - M) (by omega),
      show N + M - n + (n - M) - 1 = N - 1 by omega,
      show N + M - n - 1 = N + M - 1 - n by omega]
  have hch2 : Ring.choose (-(N : K) + ((N + M - 1 - n : ℕ) : K)) (N + M - 1 - n) =
      (-1 : K) ^ (N + M - 1 - n) * (((N - 1)! : ℕ) : K) /
        ((((N + M - 1 - n)! : ℕ) : K) * (((n - M)! : ℕ) : K)) := by
    have harg : -(N : K) + ((N + M - 1 - n : ℕ) : K) = -(((n - M + 1 : ℕ) : K)) := by
      rw [Nat.cast_sub (by omega : n ≤ N + M - 1), Nat.cast_sub (by omega : 1 ≤ N + M)]
      push_cast
      rw [Nat.cast_sub hM]
      ring
    rw [harg, ring_choose_neg_nat_eq_factorial (n - M + 1) (N + M - 1 - n) (by omega),
      show n - M + 1 + (N + M - 1 - n) - 1 = N - 1 by omega,
      show n - M + 1 - 1 = n - M by omega]
  rw [hch1, hch2, paraJacobiBoundaryConst, paraJacobiReflectMap, paraJacobiCritParam,
    neg_two_pow_eq]
  have hp2 : (2 : K) ^ n = (2 : K) ^ (n - M) * (2 : K) ^ M := by
    rw [← pow_add, Nat.sub_add_cancel hM]
  have hpow_neg : (-1 : K) ^ n * (-1 : K) ^ (N + M - 1 - n) =
      (-1 : K) ^ (n - M) * (-1 : K) ^ (n - N + 1) := by
    rw [← pow_add, ← pow_add]
    exact neg_one_pow_eq_of_even ⟨n, by omega⟩
  have hnz1 : (((2 * n - N - M)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz2 : (((2 * n - N - M + 1)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz3 : (((n - M)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz4 : (((N + M - 1 - n)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz5 : ((n ! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hterm2 :
      lam * ((-1 : K) ^ n * ((2 : K) ^ (n - M) * (2 : K) ^ M) *
        (((2 * n - N - M + 1)! : ℕ) : K) * (((N + M - 1 - n)! : ℕ) : K) / ((n ! : ℕ) : K)) *
        ((-1 : K) ^ (N + M - 1 - n) * (((N - 1)! : ℕ) : K) /
          ((((N + M - 1 - n)! : ℕ) : K) * (((n - M)! : ℕ) : K))) =
      lam * ((-1 : K) ^ (n - M) * (-1 : K) ^ (n - N + 1)) * (2 : K) ^ (n - M) * (2 : K) ^ M *
        (((2 * n - N - M + 1)! : ℕ) : K) * (((N + M - 1 - n)! : ℕ) : K) * (((N - 1)! : ℕ) : K) /
        (((n ! : ℕ) : K) * (((N + M - 1 - n)! : ℕ) : K) * (((n - M)! : ℕ) : K)) := by
    rw [← hpow_neg]
    ring
  rw [show 2 * n - M - N + 1 = 2 * n - N - M + 1 by omega,
    show N + M - n - 1 = N + M - 1 - n by omega, hp2, hterm2]
  field_simp [hnz1, hnz2, hnz3, hnz4, hnz5]
  ring

private lemma jacobiODE_mul_X_add_one_pow (N M n : ℕ) (hM : M ≤ n) :
    let u := jacobiPoly K (-(N : K)) (M : K) (n - M)
    let Q := (X + 1 : K[X]) ^ M * u
    (1 - X ^ 2) * Q.derivative.derivative +
      (C ((N : K) - (M : K)) - C (2 - (N : K) - (M : K)) * X) * Q.derivative +
      C ((n : K) * ((n : K) - (N : K) - (M : K) + 1)) * Q = 0 := by
  intro u Q
  have hode := jacobiPoly_ode K (-(N : K)) (M : K) (n - M)
  change (1 - X ^ 2) * u.derivative.derivative +
    (C ((M : K) - -(N : K)) - C (-(N : K) + (M : K) + 2) * X) * u.derivative +
    C (((n - M : ℕ) : K) * (((n - M : ℕ) : K) + -(N : K) + (M : K) + 1)) * u = 0 at hode
  have hcast : ((n - M : ℕ) : K) = (n : K) - (M : K) := Nat.cast_sub hM
  rw [hcast] at hode
  rcases M with _ | M
  · dsimp only [Q, u] at hode ⊢
    simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero, add_zero] at hode ⊢
    rw [show (0 : K) - -(N : K) = (N : K) by ring,
      show -(N : K) + 2 = 2 - (N : K) by ring,
      show (n : K) + -(N : K) + 1 = (n : K) - (N : K) + 1 by ring] at hode
    exact hode
  · have hXM_d : ((X + 1 : K[X]) ^ (M + 1)).derivative =
        C ((M + 1 : ℕ) : K) * (X + 1 : K[X]) ^ M := by
      rw [derivative_pow, show (X + 1 : K[X]).derivative = 1 by simp, Nat.add_sub_cancel]
      simp
    have hXM_dd : (1 - X ^ 2 : K[X]) * ((X + 1 : K[X]) ^ (M + 1)).derivative.derivative =
        C (((M + 1 : ℕ) : K) * (((M + 1 : ℕ) : K) - 1)) * (1 - X) * (X + 1 : K[X]) ^ M := by
      rcases M with _ | r
      · rw [hXM_d]
        simp
      · rw [hXM_d, derivative_C_mul, derivative_pow, show (X + 1 : K[X]).derivative = 1 by simp,
          mul_one, Nat.add_sub_cancel]
        have h12 : (1 - X ^ 2 : K[X]) = (1 - X) * (X + 1) := by ring
        have hpow : (X + 1 : K[X]) * (X + 1 : K[X]) ^ r = (X + 1 : K[X]) ^ (r + 1) := by
          rw [← pow_succ']
        have hcc : C (((r + 1 + 1 : ℕ) : K)) * C (((r + 1 : ℕ) : K)) =
            C (((r + 1 + 1 : ℕ) : K) * (((r + 1 + 1 : ℕ) : K) - 1)) := by
          rw [← map_mul]
          congr 1
          push_cast
          ring
        rw [h12]
        calc
          (1 - X) * (X + 1) * (C (((r + 1 + 1 : ℕ) : K)) *
              (C (((r + 1 : ℕ) : K)) * (X + 1 : K[X]) ^ r))
            = (C (((r + 1 + 1 : ℕ) : K)) * C (((r + 1 : ℕ) : K))) * (1 - X) *
                ((X + 1) * (X + 1 : K[X]) ^ r) := by ring
          _ = C (((r + 1 + 1 : ℕ) : K) * (((r + 1 + 1 : ℕ) : K) - 1)) * (1 - X) *
                (X + 1 : K[X]) ^ (r + 1) := by rw [hcc, hpow]
    have hXM_self : (X + 1 : K[X]) ^ (M + 1) = (X + 1) * (X + 1 : K[X]) ^ M := by
      rw [pow_succ']
    have hQd : Q.derivative = C ((M + 1 : ℕ) : K) * (X + 1 : K[X]) ^ M * u +
        (X + 1) * (X + 1 : K[X]) ^ M * u.derivative := by
      dsimp only [Q]
      rw [derivative_mul, hXM_d]
      conv_lhs => rw [hXM_self]
    have hQdd : Q.derivative.derivative =
        ((X + 1 : K[X]) ^ (M + 1)).derivative.derivative * u +
        2 * C ((M + 1 : ℕ) : K) * (X + 1 : K[X]) ^ M * u.derivative +
        (X + 1 : K[X]) ^ (M + 1) * u.derivative.derivative := by
      dsimp only [Q]
      rw [derivative_mul, derivative_add, derivative_mul, derivative_mul, hXM_d]
      ring
    dsimp only [Q]
    rw [hQdd, mul_add, mul_add, ← mul_assoc (1 - X ^ 2 : K[X]),
      ← mul_assoc (1 - X ^ 2 : K[X]), hXM_dd]
    conv_lhs =>
      arg 2
      rw [hXM_self]
    rw [hQd]
    set A := (X + 1 : K[X]) ^ M
    have hpoly :
        (C (((M + 1 : ℕ) : K) * (((M + 1 : ℕ) : K) - 1)) * (1 - X) * A * u +
          (1 - X ^ 2) * (2 * C ((M + 1 : ℕ) : K) * A) * u.derivative +
          (1 - X ^ 2) * ((X + 1) ^ (M + 1) * u.derivative.derivative)) +
        (C ((N : K) - ((M + 1 : ℕ) : K)) - C (2 - (N : K) - ((M + 1 : ℕ) : K)) * X) *
          (C ((M + 1 : ℕ) : K) * A * u + (X + 1) * A * u.derivative) +
        C ((n : K) * ((n : K) - (N : K) - ((M + 1 : ℕ) : K) + 1)) * ((X + 1) * A * u) =
        (X + 1) ^ (M + 1) * ((1 - X ^ 2) * u.derivative.derivative +
          (C (((M + 1 : ℕ) : K) - -(N : K)) - C (-(N : K) + ((M + 1 : ℕ) : K) + 2) * X) *
            u.derivative +
          C (((n : K) - ((M + 1 : ℕ) : K)) *
            (((n : K) - ((M + 1 : ℕ) : K)) + -(N : K) + ((M + 1 : ℕ) : K) + 1)) * u) := by
      rw [hXM_self]
      simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat]
      ring
    rw [hpoly, hode, mul_zero]

/-- Every para-Jacobi polynomial `p_n^{(-N,-M)}(X; λ)` with `max N M ≤ n` solves the
second-order Jacobi differential equation with negative integer parameters `(-N, -M)`. -/
theorem paraJacobiPoly_ode (N M n : ℕ) (hN : N ≤ n) (hM : M ≤ n) (lam : K) :
    (1 - X ^ 2) * (paraJacobiPoly K N M n lam).derivative.derivative +
      (C ((N : K) - (M : K)) - C (2 - (N : K) - (M : K)) * X) *
        (paraJacobiPoly K N M n lam).derivative +
      C ((n : K) * ((n : K) - (N : K) - (M : K) + 1)) * paraJacobiPoly K N M n lam = 0 := by
  obtain ⟨hadd, hsmul⟩ := jacobiODE_linear K (-(N : K)) (-(M : K)) n
  have hsmul' : ∀ (c : K) (P : K[X]),
      (1 - X ^ 2) * (C c * P).derivative.derivative +
        (C ((N : K) - (M : K)) - C (2 - (N : K) - (M : K)) * X) * (C c * P).derivative +
        C ((n : K) * ((n : K) - (N : K) - (M : K) + 1)) * (C c * P) =
      C c * ((1 - X ^ 2) * P.derivative.derivative +
        (C ((N : K) - (M : K)) - C (2 - (N : K) - (M : K)) * X) * P.derivative +
        C ((n : K) * ((n : K) - (N : K) - (M : K) + 1)) * P) := fun c P ↦ by
    simpa [show (-(M : K) - -(N : K)) = (N : K) - (M : K) by ring,
      show (-(N : K) + -(M : K) + 2) = 2 - (N : K) - (M : K) by ring,
      show (n : K) + -(N : K) + -(M : K) + 1 = (n : K) - (N : K) - (M : K) + 1 by ring] using
      hsmul c P
  have h1 : (1 - X ^ 2) *
      (C (((2 : K) ^ (n - M) * (((n - N)! : ℕ) : K) * (((n - M)! : ℕ) : K)) /
        (((2 * n - N - M)! : ℕ) : K)) *
        (X + 1) ^ M * jacobiPoly K (-(N : K)) (M : K) (n - M)).derivative.derivative +
      (C ((N : K) - (M : K)) - C (2 - (N : K) - (M : K)) * X) *
      (C (((2 : K) ^ (n - M) * (((n - N)! : ℕ) : K) * (((n - M)! : ℕ) : K)) /
        (((2 * n - N - M)! : ℕ) : K)) *
        (X + 1) ^ M * jacobiPoly K (-(N : K)) (M : K) (n - M)).derivative +
      C ((n : K) * ((n : K) - (N : K) - (M : K) + 1)) *
      (C (((2 : K) ^ (n - M) * (((n - N)! : ℕ) : K) * (((n - M)! : ℕ) : K)) /
        (((2 * n - N - M)! : ℕ) : K)) *
        (X + 1) ^ M * jacobiPoly K (-(N : K)) (M : K) (n - M)) = 0 := by
    rw [mul_assoc (C _)]
    rw [hsmul', jacobiODE_mul_X_add_one_pow K N M n hM, mul_zero]
  by_cases hnm : n < N + M
  · rw [paraJacobiPoly_eq_jacobiPoly_of_lt K N M n hN hM hnm lam]
    have hadd' : ∀ P Q : K[X],
        (1 - X ^ 2) * (P + Q).derivative.derivative +
          (C ((N : K) - (M : K)) - C (2 - (N : K) - (M : K)) * X) * (P + Q).derivative +
          C ((n : K) * ((n : K) - (N : K) - (M : K) + 1)) * (P + Q) =
        ((1 - X ^ 2) * P.derivative.derivative +
          (C ((N : K) - (M : K)) - C (2 - (N : K) - (M : K)) * X) * P.derivative +
          C ((n : K) * ((n : K) - (N : K) - (M : K) + 1)) * P) +
        ((1 - X ^ 2) * Q.derivative.derivative +
          (C ((N : K) - (M : K)) - C (2 - (N : K) - (M : K)) * X) * Q.derivative +
          C ((n : K) * ((n : K) - (N : K) - (M : K) + 1)) * Q) := fun P Q ↦ by
      simpa [show (-(M : K) - -(N : K)) = (N : K) - (M : K) by ring,
        show (-(N : K) + -(M : K) + 2) = 2 - (N : K) - (M : K) by ring,
        show (n : K) + -(N : K) + -(M : K) + 1 = (n : K) - (N : K) - (M : K) + 1 by ring] using
        hadd P Q
    rw [hadd', h1, zero_add, hsmul']
    have hode2 := jacobiPoly_ode K (-(N : K)) (-(M : K)) (N + M - 1 - n)
    have hcast2 : ((N + M - 1 - n : ℕ) : K) *
        (((N + M - 1 - n : ℕ) : K) + -(N : K) + -(M : K) + 1) =
        (n : K) * ((n : K) - (N : K) - (M : K) + 1) := by
      rw [Nat.cast_sub (by omega : n ≤ N + M - 1), Nat.cast_sub (by omega : 1 ≤ N + M)]
      push_cast
      ring
    have hode2' : (1 - X ^ 2) * (jacobiPoly K (-(N : K)) (-(M : K))
          (N + M - 1 - n)).derivative.derivative +
        (C ((N : K) - (M : K)) - C (2 - (N : K) - (M : K)) * X) *
          (jacobiPoly K (-(N : K)) (-(M : K)) (N + M - 1 - n)).derivative +
        C ((n : K) * ((n : K) - (N : K) - (M : K) + 1)) *
          jacobiPoly K (-(N : K)) (-(M : K)) (N + M - 1 - n) = 0 := by
      rw [← hcast2]
      simpa [show (-(M : K) - -(N : K)) = (N : K) - (M : K) by ring,
        show (-(N : K) + -(M : K) + 2) = 2 - (N : K) - (M : K) by ring] using hode2
    rw [hode2', mul_zero]
  · rw [paraJacobiPoly_eq_jacobiPoly_of_le K N M n hN hM (by omega) lam]
    exact h1

/-- First-derivative parameter-shift identity:
`(p_n^{(-N,-M)}(X; λ))' = C n * p_{n-1}^{(-N+1, -M+1)}(X; a_n^{(N,M)} λ)` for `2 ≤ N, M ≤ n`. -/
theorem derivative_paraJacobiPoly (N M n : ℕ) (hN2 : 2 ≤ N) (hM2 : 2 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (lam : K) :
    (paraJacobiPoly K N M n lam).derivative =
      C (n : K) * paraJacobiPoly K (N - 1) (M - 1) (n - 1)
        (paraJacobiShiftCoeff K N M n * lam) := by
  have hn_pos : 1 ≤ n := by omega
  have hNp : (-(N : K) + 1 : K) = -((N - 1 : ℕ) : K) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    ring
  have hMp : ((M : K) - 1 : K) = ((M - 1 : ℕ) : K) := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  have hMp_neg : (-(M : K) + 1 : K) = -((M - 1 : ℕ) : K) := by
    rw [Nat.cast_sub (by omega : 1 ≤ M)]
    push_cast
    ring
  have hterm1 :
      (C (((2 : K) ^ (n - M) * (((n - N)! : ℕ) : K) * (((n - M)! : ℕ) : K)) /
          (((2 * n - N - M)! : ℕ) : K)) *
          (X + 1) ^ M * jacobiPoly K (-(N : K)) (M : K) (n - M)).derivative =
      C (n : K) * (C (((2 : K) ^ ((n - 1) - (M - 1)) *
          ((((n - 1) - (N - 1))! : ℕ) : K) * ((((n - 1) - (M - 1))! : ℕ) : K)) /
          (((2 * (n - 1) - (N - 1) - (M - 1))! : ℕ) : K)) *
          (X + 1) ^ (M - 1) *
          jacobiPoly K (-((N - 1 : ℕ) : K)) ((M - 1 : ℕ) : K) ((n - 1) - (M - 1))) := by
    have hshift := jacobiPoly_differential_shift K (-(N : K)) (M : K) (n - M)
    have hnb : ((n - M : ℕ) : K) + (M : K) = (n : K) := by
      rw [Nat.cast_sub hM]
      ring
    rw [hnb, hNp, hMp] at hshift
    have hXM : (X + 1 : K[X]) ^ M = (X + 1 : K[X]) ^ (M - 1) * (X + 1) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ M)]
    have hXMd : ((X + 1 : K[X]) ^ M).derivative = C (M : K) * (X + 1 : K[X]) ^ (M - 1) := by
      rw [derivative_pow, show (X + 1 : K[X]).derivative = 1 by simp]
      simp
    set u := jacobiPoly K (-(N : K)) (M : K) (n - M)
    have hder : ((X + 1 : K[X]) ^ M * u).derivative =
        (X + 1 : K[X]) ^ (M - 1) * ((X + 1) * u.derivative + C (M : K) * u) := by
      rw [derivative_mul, hXMd]
      conv_lhs => rw [hXM]
      ring
    rw [mul_assoc (C _), derivative_C_mul, hder, hshift,
      show n - M = (n - 1) - (M - 1) by omega,
      show n - N = (n - 1) - (N - 1) by omega,
      show 2 * n - N - M = 2 * (n - 1) - (N - 1) - (M - 1) by omega]
    ring
  rcases lt_trichotomy n (N + M - 1) with hlt | heq | hgt
  · have hlt1 : n < N + M := by omega
    have hlt2 : n - 1 < (N - 1) + (M - 1) := by omega
    rw [paraJacobiPoly_eq_jacobiPoly_of_lt K N M n hN hM hlt1 lam,
      paraJacobiPoly_eq_jacobiPoly_of_lt K (N - 1) (M - 1) (n - 1) (by omega) (by omega) hlt2 _,
      derivative_add, hterm1, mul_add]
    congr 1
    set m : ℕ := N + M - 2 - n
    have hm1 : N + M - 1 - n = m + 1 := by omega
    have hm2 : (N - 1) + (M - 1) - 1 - (n - 1) = m := by omega
    rw [hm1, hm2, derivative_C_mul, derivative_jacobiPoly_succ, hNp, hMp_neg,
      paraJacobiShiftCoeff]
    have hmid : ((m : ℕ) : K) + -(N : K) + -(M : K) + 2 = -(n : K) := by
      rw [show m = N + M - 2 - n by rfl, Nat.cast_sub (by omega : n ≤ N + M - 2),
        Nat.cast_sub (by omega : 2 ≤ N + M)]
      push_cast
      ring
    rw [hmid, ← mul_assoc (C _), ← mul_assoc (C (n : K)), ← map_mul, ← map_mul]
    congr 1
    have hfac1 : (n : K) * (((n - 1)! : ℕ) : K) = ((n ! : ℕ) : K) := by
      cases n with
      | zero => omega
      | succ r =>
        rw [Nat.factorial_succ]
        push_cast
        ring
    have hfac_m : (((m + 1)! : ℕ) : K) = ((m + 1 : ℕ) : K) * ((m ! : ℕ) : K) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hpow2 : (-2 : K) ^ n = (-2 : K) * (-2 : K) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn_pos]
    have hsub : (M : K) + (N : K) - (n : K) - 1 = ((m + 1 : ℕ) : K) := by
      rw [show m + 1 = N + M - 1 - n by omega, Nat.cast_sub (by omega : n ≤ N + M - 1),
        Nat.cast_sub (by omega : 1 ≤ N + M)]
      push_cast
      ring
    have hnz_n : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnz_nf : ((n ! : ℕ) : K) ≠ 0 := fac_ne_zero _
    have hnz_nm1 : (((n - 1)! : ℕ) : K) ≠ 0 := fac_ne_zero _
    rw [show 2 * n - N - M + 1 = 2 * (n - 1) - (N - 1) - (M - 1) + 1 by omega, hpow2, hsub,
      ← hfac1, hfac_m]
    field_simp [hnz_n, hnz_nf, hnz_nm1]
  · have hlt1 : n < N + M := by omega
    have hle2 : (N - 1) + (M - 1) ≤ n - 1 := by omega
    rw [paraJacobiPoly_eq_jacobiPoly_of_lt K N M n hN hM hlt1 lam,
      paraJacobiPoly_eq_jacobiPoly_of_le K (N - 1) (M - 1) (n - 1) (by omega) (by omega) hle2 _,
      show N + M - 1 - n = 0 by omega, jacobiPoly_zero, mul_one, derivative_add, derivative_C,
      add_zero, hterm1]
  · have hle1 : N + M ≤ n := by omega
    have hle2 : (N - 1) + (M - 1) ≤ n - 1 := by omega
    rw [paraJacobiPoly_eq_jacobiPoly_of_le K N M n hN hM hle1 lam,
      paraJacobiPoly_eq_jacobiPoly_of_le K (N - 1) (M - 1) (n - 1) (by omega) (by omega) hle2 _,
      hterm1]

/-- Iterated `k`-th derivative of a para-Jacobi polynomial:
`d^k/dX^k p_n^{(-N,-M)}(X; λ) = (n)_k p_{n-k}^{(-N+k, -M+k)}(X; A_n^{(N,M;k)} λ)`. -/
theorem iterate_derivative_paraJacobiPoly (k N M n : ℕ) (hkN : k + 1 ≤ N) (hkM : k + 1 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (lam : K) :
    derivative^[k] (paraJacobiPoly K N M n lam) =
      C (paraJacobiFalling K n k) *
        paraJacobiPoly K (N - k) (M - k) (n - k) (paraJacobiMultiShiftCoeff K N M n k * lam) := by
  induction k generalizing lam with
  | zero =>
    simp [paraJacobiFalling, paraJacobiMultiShiftCoeff]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega) (by omega), derivative_C_mul,
      derivative_paraJacobiPoly K (N - k) (M - k) (n - k) (by omega) (by omega) (by omega)
        (by omega),
      ← mul_assoc, ← map_mul, show N - k - 1 = N - (k + 1) by omega,
      show M - k - 1 = M - (k + 1) by omega, show n - k - 1 = n - (k + 1) by omega]
    have hfall : paraJacobiFalling K n k * ((n - k : ℕ) : K) =
        paraJacobiFalling K n (k + 1) := by
      simp only [paraJacobiFalling, Nat.descFactorial_succ, mul_comm, Nat.cast_mul]
    rw [hfall]
    by_cases hk_reg : n + k + 1 ≤ N + M
    · have hshift : paraJacobiShiftCoeff K (N - k) (M - k) (n - k) *
          (paraJacobiMultiShiftCoeff K N M n k * lam) =
          paraJacobiMultiShiftCoeff K N M n (k + 1) * lam := by
        simp only [paraJacobiShiftCoeff, paraJacobiMultiShiftCoeff, paraJacobiFalling,
          Nat.descFactorial_succ]
        have h1 : ((M - k : ℕ) : K) + ((N - k : ℕ) : K) - ((n - k : ℕ) : K) - 1 =
            (((N + M - n - 1) - k : ℕ) : K) := by
          rcases le_or_gt (k + 1) (N + M - n - 1) with hle | hlt
          · rw [Nat.cast_sub (by omega : k ≤ M), Nat.cast_sub (by omega : k ≤ N),
              Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub (by omega : k ≤ N + M - n - 1),
              Nat.cast_sub (by omega : 1 ≤ N + M - n), Nat.cast_sub (by omega : n ≤ N + M)]
            push_cast
            ring
          · have h0 : (N + M - n - 1) - k = 0 := by omega
            rw [h0, Nat.cast_zero, Nat.cast_sub (by omega : k ≤ M),
              Nat.cast_sub (by omega : k ≤ N), Nat.cast_sub (by omega : k ≤ n)]
            have hk_eq : N + M = n + k + 1 := by omega
            have hkt : (N : K) + (M : K) = (n : K) + (k : K) + 1 := by exact_mod_cast hk_eq
            linear_combination hkt
        rw [h1]
        push_cast
        ring
      rw [hshift]
    · have hdeg : (N - (k + 1)) + (M - (k + 1)) ≤ n - (k + 1) := by omega
      rw [paraJacobiPoly_eq_of_le K (N - (k + 1)) (M - (k + 1)) (n - (k + 1)) hdeg
        (paraJacobiShiftCoeff K (N - k) (M - k) (n - k) *
          (paraJacobiMultiShiftCoeff K N M n k * lam))
        (paraJacobiMultiShiftCoeff K N M n (k + 1) * lam)]

private lemma coeff_jacobi_ode_eq_local (α β : K) (n d : ℕ) {P : K[X]}
    (hd : P.natDegree = d) :
    ((1 - X ^ 2) * P.derivative.derivative + (C (β - α) - C (α + β + 2) * X) * P.derivative +
      C ((n : K) * ((n : K) + α + β + 1)) * P).coeff d =
      ((n - d : K) * ((d : K) + n + α + β + 1)) * P.coeff d := by
  have h01 : P.derivative.coeff d = 0 := by
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega), zero_mul]
  have h02 : P.derivative.derivative.coeff d = 0 := by
    rw [coeff_derivative, coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega),
      zero_mul, zero_mul]
  have hx2 : (X ^ 2 * P.derivative.derivative).coeff d = (d : K) * ((d : K) - 1) * P.coeff d := by
    rcases d with _ | _ | r
    · simp
    · simp [coeff_X_pow_mul']
    · rw [coeff_X_pow_mul, coeff_derivative, coeff_derivative, show r + 1 + 1 = r + 2 by rfl]
      push_cast
      ring
  have hx1 : (X * P.derivative).coeff d = (d : K) * P.coeff d := by
    cases d with
    | zero => simp
    | succ r =>
      rw [coeff_X_mul, coeff_derivative]
      push_cast
      ring
  rw [sub_mul, one_mul, sub_mul, mul_assoc (C (α + β + 2)) X P.derivative,
    coeff_add, coeff_add, coeff_sub, coeff_sub, h02, zero_sub, hx2, coeff_C_mul, h01, mul_zero,
    zero_sub, coeff_C_mul, hx1, coeff_C_mul]
  ring

private lemma eq_zero_of_jacobi_ode_neg_of_eval_neg_one_eq_zero (N M n : ℕ)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M)
    {D : K[X]} (hdeg : D.natDegree < n) (heval : D.eval (-1) = 0)
    (hode : (1 - X ^ 2) * D.derivative.derivative +
      (C ((M : K) - (N : K)) - C (2 - (M : K) - (N : K)) * X) * D.derivative +
      C ((n : K) * ((n : K) - (M : K) - (N : K) + 1)) * D = 0) :
    D = 0 := by
  set d : ℕ := N + M - 1 - n
  have hd_lt_n : d < n := by omega
  have huniq : ∀ P : K[X], P.natDegree < n →
      (1 - X ^ 2) * P.derivative.derivative +
        (C ((M : K) - (N : K)) - C (2 - (M : K) - (N : K)) * X) * P.derivative +
        C ((n : K) * ((n : K) - (M : K) - (N : K) + 1)) * P = 0 →
      P ≠ 0 → P.natDegree = d := by
    intro P hPdeg hPode hPne
    have hcoeff := congrArg (fun Q ↦ Q.coeff P.natDegree) hPode
    have hcoeff_eq := coeff_jacobi_ode_eq_local (K := K) (-(M : K)) (-(N : K)) n P.natDegree rfl
    have hsub1 : (-(N : K) - -(M : K) : K) = (M : K) - (N : K) := by ring
    have hsub2 : (-(M : K) + -(N : K) + 2 : K) = 2 - (M : K) - (N : K) := by ring
    have hsub3 : ((n : K) + -(M : K) + -(N : K) + 1 : K) = (n : K) - (M : K) - (N : K) + 1 := by
      ring
    rw [hsub1, hsub2, hsub3] at hcoeff_eq
    rw [hcoeff_eq, coeff_zero] at hcoeff
    rcases mul_eq_zero.mp hcoeff with h1 | hlc
    · rcases mul_eq_zero.mp h1 with hnm0 | hd0
      · exact False.elim (sub_ne_zero.mpr (Nat.cast_injective.ne hPdeg.ne') hnm0)
      · have hd_eq : (P.natDegree : K) = (d : K) := by
          rw [show d = N + M - 1 - n by rfl, Nat.cast_sub (by omega : n ≤ N + M - 1),
            Nat.cast_sub (by omega : 1 ≤ N + M)]
          push_cast
          linear_combination hd0
        exact Nat.cast_injective hd_eq
    · exact False.elim (leadingCoeff_ne_zero.mpr hPne hlc)
  set R : K[X] := jacobiPoly K (-(M : K)) (-(N : K)) d
  have hR_eval : R.eval (-1) ≠ 0 := by
    dsimp only [R]
    rw [eval_neg_one_jacobiPoly]
    have harg : -(N : K) + (d : K) = -(((n - M + 1 : ℕ) : K)) := by
      rw [show d = N + M - 1 - n by rfl, Nat.cast_sub (by omega : n ≤ N + M - 1),
        Nat.cast_sub (by omega : 1 ≤ N + M)]
      push_cast
      rw [Nat.cast_sub hM]
      ring
    rw [harg, ring_choose_neg_nat_eq_factorial (n - M + 1) d (by omega)]
    exact mul_ne_zero (pow_ne_zero d (by norm_num : (-1 : K) ≠ 0))
      (div_ne_zero (mul_ne_zero (pow_ne_zero d (by norm_num : (-1 : K) ≠ 0))
        (fac_ne_zero (n - M + 1 + d - 1)))
        (mul_ne_zero (fac_ne_zero d) (fac_ne_zero (n - M + 1 - 1))))
  have hR_ne : R ≠ 0 := fun h0 ↦ by rw [h0, eval_zero] at hR_eval; exact hR_eval rfl
  have hR_ode : (1 - X ^ 2) * R.derivative.derivative +
      (C ((M : K) - (N : K)) - C (2 - (M : K) - (N : K)) * X) * R.derivative +
      C ((n : K) * ((n : K) - (M : K) - (N : K) + 1)) * R = 0 := by
    have h0 := jacobiPoly_ode K (-(M : K)) (-(N : K)) d
    have hcast : (d : K) * ((d : K) + -(M : K) + -(N : K) + 1) =
        (n : K) * ((n : K) - (M : K) - (N : K) + 1) := by
      rw [show d = N + M - 1 - n by rfl, Nat.cast_sub (by omega : n ≤ N + M - 1),
        Nat.cast_sub (by omega : 1 ≤ N + M)]
      push_cast
      ring
    rw [hcast] at h0
    simpa [show (-(N : K) - -(M : K)) = (M : K) - (N : K) by ring,
      show (-(M : K) + -(N : K) + 2) = 2 - (M : K) - (N : K) by ring] using h0
  have hR_deg : R.natDegree = d :=
    huniq R ((natDegree_jacobiPoly_le K _ _ d).trans_lt hd_lt_n) hR_ode hR_ne
  have hR_coeff : R.coeff d ≠ 0 := by
    rw [← hR_deg]
    exact leadingCoeff_ne_zero.mpr hR_ne
  set E : K[X] := D - C (D.coeff d / R.coeff d) * R
  have hD_le : D.natDegree ≤ d := by
    by_cases hD0 : D = 0
    · simp [hD0]
    · exact le_of_eq (huniq D hdeg hode hD0)
  have hE_deg : E.natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le hD_le ((natDegree_C_mul_le _ _).trans_eq hR_deg))
  have hE_ode : (1 - X ^ 2) * E.derivative.derivative +
      (C ((M : K) - (N : K)) - C (2 - (M : K) - (N : K)) * X) * E.derivative +
      C ((n : K) * ((n : K) - (M : K) - (N : K) + 1)) * E = 0 := by
    obtain ⟨hadd, hsmul⟩ := jacobiODE_linear K (-(M : K)) (-(N : K)) n
    have hE_eq : E = D + C (-(D.coeff d / R.coeff d)) * R := by
      dsimp only [E]
      simp only [map_neg]
      ring
    have h1 := hadd D (C (-(D.coeff d / R.coeff d)) * R)
    have h2 := hsmul (-(D.coeff d / R.coeff d)) R
    simp only [show (-(N : K) - -(M : K)) = (M : K) - (N : K) by ring,
      show (-(M : K) + -(N : K) + 2) = 2 - (M : K) - (N : K) by ring,
      show (n : K) + -(M : K) + -(N : K) + 1 = (n : K) - (M : K) - (N : K) + 1 by ring] at h1 h2
    rw [hE_eq, h1, hode, zero_add, h2, hR_ode, mul_zero]
  have hE0 : E = 0 := by
    by_contra hE_ne
    have hEd := huniq E (lt_of_le_of_lt hE_deg hd_lt_n) hE_ode hE_ne
    have hEc : E.coeff d = 0 := by
      dsimp only [E]
      rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ hR_coeff, sub_self]
    rw [← hEd] at hEc
    exact leadingCoeff_ne_zero.mpr hE_ne hEc
  have hDE : D = C (D.coeff d / R.coeff d) * R := sub_eq_zero.mp hE0
  have hev : (D.coeff d / R.coeff d) * R.eval (-1) = 0 := by
    have := congrArg (eval (-1)) hDE
    simpa [heval] using this.symm
  have hc0 : D.coeff d / R.coeff d = 0 := (mul_eq_zero.mp hev).resolve_right hR_eval
  rw [hDE, hc0, map_zero, zero_mul]

/-- Reflection symmetry in `K[X]`:
`p_n^{(-N,-M)}(-X; λ) = (-1)^n p_n^{(-M,-N)}(X; g_n^{(N,M)}(λ))` when `1 ≤ N, M` and
`max N M ≤ n < N + M`. -/
theorem paraJacobiPoly_comp_neg_X (N M n : ℕ) (hN1 : 1 ≤ N)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) (lam : K) :
    (paraJacobiPoly K N M n lam).comp (-X) =
      C ((-1 : K) ^ n) * paraJacobiPoly K M N n (paraJacobiReflectMap K N M n lam) := by
  set P := paraJacobiPoly K N M n lam
  set Q := paraJacobiPoly K M N n (paraJacobiReflectMap K N M n lam)
  set D := C ((-1 : K) ^ n) * P.comp (-X) - Q
  have hPmon : P.Monic := monic_paraJacobiPoly K N M n hN hM lam
  have hQmon : Q.Monic := monic_paraJacobiPoly K M N n hM hN _
  have hPdeg : P.natDegree = n := natDegree_paraJacobiPoly K N M n hN hM lam
  have hQdeg : Q.natDegree = n := natDegree_paraJacobiPoly K M N n hM hN _
  have hcomp_deg : (C ((-1 : K) ^ n) * P.comp (-X)).natDegree = n := by
    rw [natDegree_C_mul (pow_ne_zero n (by norm_num : (-1 : K) ≠ 0)), natDegree_comp, hPdeg,
      show (-X : K[X]).natDegree = 1 by simp, mul_one]
  have hcomp_mon : (C ((-1 : K) ^ n) * P.comp (-X)).Monic := by
    have hPc : P.coeff P.natDegree = 1 := hPmon.coeff_natDegree
    rw [Monic, leadingCoeff, hcomp_deg, coeff_C_mul, show (-X : K[X]) = C (-1 : K) * X by simp,
      comp_C_mul_X_coeff, ← hPdeg, hPc, one_mul, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow]
  have hcomp_ne : C ((-1 : K) ^ n) * P.comp (-X) ≠ 0 := hcomp_mon.ne_zero
  have hQne : Q ≠ 0 := hQmon.ne_zero
  have hD_deg_lt : D.degree < (n : WithBot ℕ) := by
    have hdeg_eq : (C ((-1 : K) ^ n) * P.comp (-X)).degree = Q.degree := by
      rw [degree_eq_natDegree hcomp_ne, degree_eq_natDegree hQne, hcomp_deg, hQdeg]
    rw [← hcomp_deg, ← degree_eq_natDegree hcomp_ne]
    exact degree_sub_lt_left hdeg_eq hcomp_ne (by rw [hcomp_mon.leadingCoeff, hQmon.leadingCoeff])
  have hD_deg : D.natDegree < n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · omega
    · by_cases hD0 : D = 0
      · simp [hD0, Nat.pos_of_ne_zero hn0]
      · exact (natDegree_lt_iff_degree_lt hD0).mpr hD_deg_lt
  have hD_eval : D.eval (-1) = 0 := by
    dsimp only [D, P, Q]
    simp only [eval_sub, eval_mul, eval_comp, eval_neg, eval_X, eval_C]
    rw [neg_neg, eval_one_paraJacobiPoly K N M n hN1 hN hM hnm lam,
      eval_neg_one_paraJacobiPoly K M N n hN1 hM hN (by omega)]
    ring
  have hP_ode : (1 - X ^ 2) * P.derivative.derivative +
      (C ((N : K) - (M : K)) - C (2 - (N : K) - (M : K)) * X) * P.derivative +
      C ((n : K) * ((n : K) - (N : K) - (M : K) + 1)) * P = 0 :=
    paraJacobiPoly_ode K N M n hN hM lam
  have hPcomp_ode : (1 - X ^ 2) * (P.comp (-X)).derivative.derivative +
      (C ((M : K) - (N : K)) - C (2 - (M : K) - (N : K)) * X) * (P.comp (-X)).derivative +
      C ((n : K) * ((n : K) - (M : K) - (N : K) + 1)) * P.comp (-X) = 0 := by
    have h0 := congrArg (fun R : K[X] ↦ R.comp (-X)) hP_ode
    have hd1 : P.derivative.comp (-X) = -(P.comp (-X)).derivative := by
      have hch := derivative_comp P (-X)
      simp only [derivative_neg, derivative_X] at hch
      linear_combination hch
    have hd2 : P.derivative.derivative.comp (-X) = (P.comp (-X)).derivative.derivative := by
      have hch := derivative_comp P.derivative (-X)
      simp only [derivative_neg, derivative_X, hd1] at hch
      linear_combination hch
    have h1x : (1 - (-X : K[X]) ^ 2) = 1 - X ^ 2 := by ring
    simp only [add_comp, sub_comp, mul_comp, pow_comp, one_comp, X_comp, C_comp, zero_comp] at h0
    rw [hd1, hd2, h1x] at h0
    simp only [map_sub, map_add, map_mul, map_one, map_ofNat] at h0 ⊢
    linear_combination h0
  obtain ⟨hadd, hsmul⟩ := jacobiODE_linear K (-(M : K)) (-(N : K)) n
  have hQ_ode := paraJacobiPoly_ode K M N n hM hN (paraJacobiReflectMap K N M n lam)
  have hD_ode : (1 - X ^ 2) * D.derivative.derivative +
      (C ((M : K) - (N : K)) - C (2 - (M : K) - (N : K)) * X) * D.derivative +
      C ((n : K) * ((n : K) - (M : K) - (N : K) + 1)) * D = 0 := by
    have h1 := hadd (C ((-1 : K) ^ n) * P.comp (-X)) (C (-1 : K) * Q)
    have h2 := hsmul ((-1 : K) ^ n) (P.comp (-X))
    have h3 := hsmul (-1 : K) Q
    have hDeq : D = C ((-1 : K) ^ n) * P.comp (-X) + C (-1 : K) * Q := by
      dsimp only [D]
      simp only [map_neg, map_one]
      ring
    simp only [show (-(N : K) - -(M : K)) = (M : K) - (N : K) by ring,
      show (-(M : K) + -(N : K) + 2) = 2 - (M : K) - (N : K) by ring,
      show (n : K) + -(M : K) + -(N : K) + 1 = (n : K) - (M : K) - (N : K) + 1 by ring] at h1 h2 h3
    rw [hDeq, h1, h2, h3, hPcomp_ode, hQ_ode, mul_zero, mul_zero, add_zero]
  have hD0 := eq_zero_of_jacobi_ode_neg_of_eval_neg_one_eq_zero K N M n hN hM hnm
    hD_deg hD_eval hD_ode
  have hrel : C ((-1 : K) ^ n) * P.comp (-X) = Q := sub_eq_zero.mp hD0
  calc
    P.comp (-X) = C ((-1 : K) ^ n) * (C ((-1 : K) ^ n) * P.comp (-X)) := by
        rw [← mul_assoc, ← map_mul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, map_one,
          one_mul]
    _ = C ((-1 : K) ^ n) * Q := by rw [hrel]

/-- Pointwise reflection symmetry:
`p_n^{(-N,-M)}(-z; λ) = (-1)^n p_n^{(-M,-N)}(z; g_n^{(N,M)}(λ))` when `1 ≤ N` and
`max N M ≤ n < N + M`. -/
theorem paraJacobiPoly_eval_neg (N M n : ℕ) (hN1 : 1 ≤ N)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n < N + M) (lam z : K) :
    (paraJacobiPoly K N M n lam).eval (-z) =
      (-1 : K) ^ n * (paraJacobiPoly K M N n (paraJacobiReflectMap K N M n lam)).eval z := by
  simpa [eval_comp] using congrArg (eval z)
    (paraJacobiPoly_comp_neg_X K N M n hN1 hN hM hnm lam)

end Properties

/-- Strict positivity of the critical threshold `λ_n^{(N,M)} > 0` in any linearly ordered strict
ordered ring `K`. -/
theorem paraJacobiCritParam_pos (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (N M n : ℕ) : 0 < paraJacobiCritParam K N M n := by
  unfold paraJacobiCritParam
  positivity

/-- Strict positivity of the boundary constant `b_n^{(N,M)} > 0` in any linearly ordered strict
ordered ring `K`. -/
theorem paraJacobiBoundaryConst_pos (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (N M n : ℕ) : 0 < paraJacobiBoundaryConst K N M n := by
  unfold paraJacobiBoundaryConst
  positivity

section Recurrences

variable (K : Type*) [Field K] [CharZero K]

/-- Parameter step-down identity:
`λ_{n-1}^{(N-1, M-1)} = a_n^{(N,M)} * λ_n^{(N,M)}` for `1 ≤ N, M` and `max N M ≤ n` with
`n + 1 < N + M`. -/
theorem paraJacobiCritParam_pred (N M n : ℕ) (hN1 : 1 ≤ N) (hM1 : 1 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hnm : n + 1 < N + M) :
    paraJacobiCritParam K (N - 1) (M - 1) (n - 1) =
      paraJacobiShiftCoeff K N M n * paraJacobiCritParam K N M n := by
  rw [paraJacobiCritParam, paraJacobiCritParam, paraJacobiShiftCoeff]
  have hn_pos : 1 ≤ n := by omega
  have hfac1 : ((n ! : ℕ) : K) = (n : K) * (((n - 1)! : ℕ) : K) := by
    cases n with
    | zero => omega
    | succ r =>
      rw [Nat.factorial_succ]
      push_cast
      ring
  have hsub : (M : K) + (N : K) - (n : K) - 1 = (((N + M - n - 1 : ℕ) : K)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N + M - n), Nat.cast_sub (by omega : n ≤ N + M)]
    push_cast
    ring
  have hfac2 : (((N + M - n - 1)! : ℕ) : K) = (((N + M - n - 1 : ℕ) : K)) *
      ((((N - 1) + (M - 1) - (n - 1) - 1 : ℕ)!) : K) := by
    have hm1 : N + M - n - 1 = ((N - 1) + (M - 1) - (n - 1) - 1) + 1 := by omega
    rw [hm1, Nat.factorial_succ]
    push_cast
    ring
  rw [show (n - 1) - (M - 1) = n - M by omega,
    show (n - 1) - (N - 1) = n - N by omega,
    show 2 * (n - 1) - (N - 1) - (M - 1) = 2 * n - N - M by omega, hsub]
  have hnz_n : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnz_a : (((2 * n - N - M)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz_b : (((2 * n - N - M + 1)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz_nf : ((n ! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz_c : (((N + M - n - 1)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz_d : ((((N - 1) + (M - 1) - (n - 1) - 1)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  field_simp [hnz_n, hnz_a, hnz_b, hnz_nf, hnz_c, hnz_d]
  rw [hfac1, hfac2]
  ring

/-- Iterated parameter step-down identity:
`λ_{n-k}^{(N-k, M-k)} = A_n^{(N,M;k)} * λ_n^{(N,M)}` whenever `k + 1 ≤ N, M` and
`k ≤ N + M - n - 1`. -/
theorem paraJacobiCritParam_sub (k N M n : ℕ) (hkN : k + 1 ≤ N) (hkM : k + 1 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) (hknm : k + n < N + M) :
    paraJacobiCritParam K (N - k) (M - k) (n - k) =
      paraJacobiMultiShiftCoeff K N M n k * paraJacobiCritParam K N M n := by
  induction k with
  | zero => simp [paraJacobiMultiShiftCoeff, paraJacobiFalling]
  | succ k ih =>
    rw [show N - (k + 1) = (N - k) - 1 by omega, show M - (k + 1) = (M - k) - 1 by omega,
      show n - (k + 1) = (n - k) - 1 by omega,
      paraJacobiCritParam_pred K (N - k) (M - k) (n - k) (by omega) (by omega) (by omega)
        (by omega) (by omega),
      ih (by omega) (by omega) (by omega), ← mul_assoc]
    congr 1
    simp only [paraJacobiMultiShiftCoeff, paraJacobiShiftCoeff, paraJacobiFalling,
      Nat.descFactorial_succ]
    have hsub : ((M - k : ℕ) : K) + ((N - k : ℕ) : K) - ((n - k : ℕ) : K) - 1 =
        (((N + M - n - 1) - k : ℕ) : K) := by
      rw [Nat.cast_sub (by omega : k ≤ M), Nat.cast_sub (by omega : k ≤ N),
        Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub (by omega : k ≤ N + M - n - 1),
        Nat.cast_sub (by omega : 1 ≤ N + M - n), Nat.cast_sub (by omega : n ≤ N + M)]
      push_cast
      ring
    rw [hsub]
    push_cast
    ring

/-- Boundary constant step-down identity:
`b_{n-1}^{(N-1, M-1)} = (n / (2 * (M - 1))) * b_n^{(N,M)}` for `1 ≤ N`, `2 ≤ M ≤ n`. -/
theorem paraJacobiBoundaryConst_pred (N M n : ℕ) (hN1 : 1 ≤ N) (hM2 : 2 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) :
    paraJacobiBoundaryConst K (N - 1) (M - 1) (n - 1) =
      ((n : K) / (2 * ((M : K) - 1))) * paraJacobiBoundaryConst K N M n := by
  rw [paraJacobiBoundaryConst, paraJacobiBoundaryConst]
  have hn_pos : 1 ≤ n := by omega
  have hfac_n : (n : K) * (((n - 1)! : ℕ) : K) = ((n ! : ℕ) : K) := by
    cases n with
    | zero => omega
    | succ r =>
      rw [Nat.factorial_succ]
      push_cast
      ring
  have hsub_M : (M : K) - 1 = (((M - 1 : ℕ) : K)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  have hfac_M : (((M - 1 : ℕ) : K)) * ((((M - 1) - 1)! : ℕ) : K) = (((M - 1)! : ℕ) : K) := by
    have hm1 : M - 1 = ((M - 1) - 1) + 1 := by omega
    rw [hm1, Nat.factorial_succ]
    push_cast
    ring
  have hpow2 : (2 : K) ^ n = 2 * (2 : K) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn_pos]
  rw [show 2 * (n - 1) - (N - 1) - (M - 1) + 1 = 2 * n - N - M + 1 by omega,
    show (n - 1) - (N - 1) = n - N by omega, hsub_M, ← hfac_M, ← hfac_n, hpow2]
  have hnz_n : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnz_M1 : (((M - 1 : ℕ) : K)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnz_M2 : ((((M - 1 - 1)! : ℕ) : K)) ≠ 0 := fac_ne_zero _
  have hnz_nm1 : (((n - 1)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz_nN : (((n - N)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  field_simp [hnz_n, hnz_M1, hnz_M2, hnz_nm1, hnz_nN]

/-- Iterated boundary constant step-down identity:
`b_{n-k}^{(N-k, M-k)} = ((n)_k / (2^k (M - 1)_k)) * b_n^{(N,M)}` for `k + 1 ≤ N, M ≤ n`. -/
theorem paraJacobiBoundaryConst_sub (k N M n : ℕ) (hkN : k + 1 ≤ N) (hkM : k + 1 ≤ M)
    (hN : N ≤ n) (hM : M ≤ n) :
    paraJacobiBoundaryConst K (N - k) (M - k) (n - k) =
      (paraJacobiFalling K n k / ((2 : K) ^ k * paraJacobiFalling K (M - 1) k)) *
        paraJacobiBoundaryConst K N M n := by
  induction k with
  | zero => simp [paraJacobiFalling]
  | succ k ih =>
    rw [show N - (k + 1) = (N - k) - 1 by omega, show M - (k + 1) = (M - k) - 1 by omega,
      show n - (k + 1) = (n - k) - 1 by omega,
      paraJacobiBoundaryConst_pred K (N - k) (M - k) (n - k) (by omega) (by omega) (by omega)
        (by omega),
      ih (by omega) (by omega), ← mul_assoc]
    congr 1
    simp only [paraJacobiFalling, Nat.descFactorial_succ]
    have hM1 : ((M - k : ℕ) : K) - 1 = (((M - 1) - k : ℕ) : K) := by
      rw [Nat.cast_sub (by omega : k ≤ M), Nat.cast_sub (by omega : k ≤ M - 1),
        Nat.cast_sub (by omega : 1 ≤ M)]
      push_cast
      ring
    have hnk : ((n - k : ℕ) : K) = (n : K) - (k : K) := Nat.cast_sub (by omega : k ≤ n)
    have hMk : (((M - 1) - k : ℕ) : K) = ((M - 1 : ℕ) : K) - (k : K) :=
      Nat.cast_sub (by omega : k ≤ M - 1)
    rw [hM1, pow_succ]
    push_cast
    rw [hnk, hMk]
    have hne1 : ((M - 1 : ℕ) : K) - (k : K) ≠ 0 := by
      rw [← hMk]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hne2 : (2 : K) ^ k ≠ 0 := pow_two_ne_zero _
    have hne3 : (paraJacobiFalling K (M - 1) k : K) ≠ 0 := by
      rw [paraJacobiFalling]
      exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.descFactorial_pos.mpr (by omega)))
    field_simp [hne1, hne2, hne3]

/-- Boundary constant index-swap identity:
`b_n^{(M, N)} = (((N - 1)! * (n - N)!) / ((M - 1)! * (n - M)!)) * b_n^{(N, M)}`. -/
theorem paraJacobiBoundaryConst_swap (N M n : ℕ) (hN : N ≤ n) (hM : M ≤ n) :
    paraJacobiBoundaryConst K M N n =
      ((((N - 1)! : ℕ) : K) * (((n - N)! : ℕ) : K) /
        ((((M - 1)! : ℕ) : K) * (((n - M)! : ℕ) : K))) *
      paraJacobiBoundaryConst K N M n := by
  rw [paraJacobiBoundaryConst, paraJacobiBoundaryConst,
    show 2 * n - M - N + 1 = 2 * n - N - M + 1 by omega]
  have hnz1 : ((n ! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz2 : (((n - M)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz3 : (((M - 1)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  have hnz4 : (((n - N)! : ℕ) : K) ≠ 0 := fac_ne_zero _
  field_simp [hnz1, hnz2, hnz3, hnz4]

end Recurrences

end Polynomial
