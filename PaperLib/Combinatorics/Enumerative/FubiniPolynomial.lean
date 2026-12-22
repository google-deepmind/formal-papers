module

public import PaperLib.Combinatorics.Enumerative.BooleanChainBound
public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Classical and Degenerate Fubini Polynomials

Algebraic, polynomial, formal power-series, Euler-operator, and real-analytic theory of classical
Fubini polynomials $F_n(x)$, degenerate Fubini polynomials $F_{n, \lambda}(x)$, and order-$r$
degenerate Fubini polynomials $F_{n, \lambda}^{(r)}(y)$.

## Main declarations

- `fubiniPoly`, `Polynomial.fubini`, `fubiniPoly_one_right`, `RingHom.map_fubiniPoly`: classical
  Fubini polynomials and ordered Bell evaluation $F_n(1) = \mathrm{orderedBell}(n)$.
- `degenerateFubiniPoly`, `Polynomial.degenerateFubini`, `degenerateFubiniPoly_zero_left`,
  `degenerateFubiniPoly_one_left`, `RingHom.map_degenerateFubiniPoly`: degenerate Fubini
  polynomials $F_{n, \lambda}(x)$.
- `degenerateFubiniPolyOrder`, `Polynomial.degenerateFubiniOrder`,
  `choose_mul_degenerateStirlingSecond_eq_sum`, `Polynomial.iterate_derivative_degenerateFubini`,
  `iteratedDeriv_degenerateFubiniPoly`: order-$r$ Fubini polynomials and iterated derivatives.
- `PowerSeries.invOneSubPow_subst_degExp`,
  `PowerSeries.one_sub_degExp_pow_mul_degenerateFubiniOrder`,
  `PowerSeries.aeval_degenerateDescPochhammer_euler_invOneSubPow`,
  `PowerSeries.invOneSubPow_mul_aeval_degenerateFubiniOrder`: formal EGFs and Euler-operator laws.
- `Real.hasSum_choose_add_mul_pow`, `Real.hasSum_choose_mul_sum_choose_mul_pow`,
  `Real.hasSum_choose_mul_degenerateDescFactorial_mul_pow`,
  `Real.hasSum_inv_one_add_mul_degenerateDescFactorial`, `Real.hasSum_degenerateFubiniPolyOrder`,
  `Real.hasSum_fubiniPoly`: convergent real series and EGFs.
- `exists_fubiniPolynomial_witness`, `exists_fubiniPolynomial_guard_witness`: non-vacuity,
  separation, and domain-guard sharpness witnesses.

## References

* Rongrong Xu, Taekyun Kim, Dae San Kim, Yuankui Ma, *Probabilistic degenerate Fubini
  polynomials associated with random variables*, arXiv:2401.02638 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial
open scoped PowerSeries

private lemma coeff_sum_C_mul_X_pow {A : Type*} [CommRing A] (c : ℕ → A) (n k : ℕ)
    (hc : n < k → c k = 0) : (∑ j ∈ Finset.range (n + 1), C (c j) * X ^ j).coeff k = c k := by
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_range]
  split_ifs with hk
  · rfl
  · exact (hc (by omega)).symm

/-! ### 1. Classical Fubini polynomials -/

section ClassicalFubini

variable {A : Type*} [CommRing A]

/-- Classical Fubini polynomial
$F_n(x) = \sum_{k=0}^{n} k!\, \genfrac{\{}{\}}{0pt}{}{n}{k} x^k$ in a commutative ring $A$. -/
def fubiniPoly (x : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), (k.factorial : A) * (n.stirlingSecond k : A) * x ^ k

/-- Unfolding identity for `fubiniPoly`. -/
theorem fubiniPoly_def (x : A) (n : ℕ) : fubiniPoly x n =
    ∑ k ∈ Finset.range (n + 1), (k.factorial : A) * (n.stirlingSecond k : A) * x ^ k := rfl

variable (A) in
/-- Classical Fubini polynomial $F_n(X) \in A[X]$ over a commutative ring $A$. -/
noncomputable def _root_.Polynomial.fubini (n : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((k.factorial : A) * (n.stirlingSecond k : A)) * X ^ k

variable (A) in
/-- Unfolding identity for `Polynomial.fubini`. -/
theorem _root_.Polynomial.fubini_def (n : ℕ) : Polynomial.fubini A n =
    ∑ k ∈ Finset.range (n + 1), C ((k.factorial : A) * (n.stirlingSecond k : A)) * X ^ k := rfl

@[simp, grind =] theorem _root_.Polynomial.eval_fubini (x : A) (n : ℕ) :
    (Polynomial.fubini A n).eval x = fubiniPoly x n := by
  simp [Polynomial.fubini_def, fubiniPoly_def, Polynomial.eval_finsetSum]

@[simp, grind =] theorem _root_.Polynomial.coeff_fubini (n k : ℕ) :
    (Polynomial.fubini A n).coeff k = (k.factorial : A) * (n.stirlingSecond k : A) :=
  coeff_sum_C_mul_X_pow (fun j ↦ (j.factorial : A) * (n.stirlingSecond j : A)) n k
    fun h ↦ by simp [Nat.stirlingSecond_eq_zero_of_lt h]

@[simp, grind =] theorem fubiniPoly_zero (x : A) : fubiniPoly x 0 = 1 := by simp [fubiniPoly_def]

/-- Linear evaluation $F_1(x) = x$. -/
theorem fubiniPoly_one (x : A) : fubiniPoly x 1 = x := by
  simp [fubiniPoly_def, Finset.sum_range_succ, Nat.stirlingSecond_self]

/-- Quadratic evaluation $F_2(x) = x + 2 x^2$. -/
theorem fubiniPoly_two (x : A) : fubiniPoly x 2 = x + 2 * x ^ 2 := by
  simp [fubiniPoly_def, Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial]

@[simp, grind =] theorem fubiniPoly_zero_right (n : ℕ) :
    fubiniPoly (0 : A) n = if n = 0 then 1 else 0 := by
  cases n with | zero => simp | succ n => rw [fubiniPoly_def, Finset.sum_range_succ']; simp

/-- Evaluation at $x = 1$ recovers `Nat.orderedBell n`. -/
theorem fubiniPoly_one_right (n : ℕ) : fubiniPoly (1 : A) n = (Nat.orderedBell n : A) := by
  rw [fubiniPoly_def, Nat.orderedBell_eq_sum_factorial_mul_stirlingSecond, Nat.cast_sum]; simp

/-- Ring homomorphisms preserve classical Fubini polynomials. -/
theorem RingHom.map_fubiniPoly {B : Type*} [CommRing B] (f : A →+* B) (x : A) (n : ℕ) :
    f (fubiniPoly x n) = fubiniPoly (f x) n := by simp [fubiniPoly_def]

end ClassicalFubini

/-! ### 2. Degenerate Fubini polynomials -/

section DegenerateFubini

variable {A : Type*} [CommRing A]

/-- Degenerate Fubini polynomial
$F_{n, \lambda}(x) = \sum_{k=0}^{n} k!\, S_{2, \lambda}(n, k)\, x^k$ in a commutative ring $A$. -/
def degenerateFubiniPoly (lam x : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), (k.factorial : A) * degenerateStirlingSecond lam n k * x ^ k

/-- Unfolding identity for `degenerateFubiniPoly`. -/
theorem degenerateFubiniPoly_def (lam x : A) (n : ℕ) : degenerateFubiniPoly lam x n =
    ∑ k ∈ Finset.range (n + 1), (k.factorial : A) * degenerateStirlingSecond lam n k * x ^ k := rfl

variable (A) in
/-- Degenerate Fubini polynomial $F_{n, \lambda}(X) \in A[X]$ over a commutative ring $A$. -/
noncomputable def _root_.Polynomial.degenerateFubini (lam : A) (n : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((k.factorial : A) * degenerateStirlingSecond lam n k) * X ^ k

variable (A) in
/-- Unfolding identity for `Polynomial.degenerateFubini`. -/
theorem _root_.Polynomial.degenerateFubini_def (lam : A) (n : ℕ) :
    Polynomial.degenerateFubini A lam n = ∑ k ∈ Finset.range (n + 1),
      C ((k.factorial : A) * degenerateStirlingSecond lam n k) * X ^ k := rfl

@[simp, grind =] theorem _root_.Polynomial.eval_degenerateFubini (lam x : A) (n : ℕ) :
    (Polynomial.degenerateFubini A lam n).eval x = degenerateFubiniPoly lam x n := by
  simp [Polynomial.degenerateFubini_def, degenerateFubiniPoly_def, Polynomial.eval_finsetSum]

@[simp, grind =] theorem _root_.Polynomial.coeff_degenerateFubini (lam : A) (n k : ℕ) :
    (Polynomial.degenerateFubini A lam n).coeff k =
      (k.factorial : A) * degenerateStirlingSecond lam n k :=
  coeff_sum_C_mul_X_pow (fun j ↦ (j.factorial : A) * degenerateStirlingSecond lam n j) n k
    fun h ↦ by simp [degenerateStirlingSecond_eq_zero_of_lt lam h]

@[simp, grind =] theorem degenerateFubiniPoly_zero (lam x : A) :
    degenerateFubiniPoly lam x 0 = 1 := by simp [degenerateFubiniPoly_def]

/-- Linear evaluation $F_{1, \lambda}(x) = x$. -/
theorem degenerateFubiniPoly_one (lam x : A) : degenerateFubiniPoly lam x 1 = x := by
  simp [degenerateFubiniPoly_def, Finset.sum_range_succ]

@[simp, grind =] theorem degenerateFubiniPoly_zero_right (lam : A) (n : ℕ) :
    degenerateFubiniPoly lam (0 : A) n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp | succ n => rw [degenerateFubiniPoly_def, Finset.sum_range_succ']; simp

@[simp, grind =] theorem degenerateFubiniPoly_zero_left (x : A) (n : ℕ) :
    degenerateFubiniPoly (0 : A) x n = fubiniPoly x n := by
  simp [degenerateFubiniPoly_def, fubiniPoly_def]

/-- At $\lambda = 1$, $F_{n, 1}(x) = n!\, x^n$. -/
theorem degenerateFubiniPoly_one_left (x : A) (n : ℕ) :
    degenerateFubiniPoly (1 : A) x n = (n.factorial : A) * x ^ n := by
  simp [degenerateFubiniPoly_def]

/-- Ring homomorphisms preserve degenerate Fubini polynomials. -/
theorem RingHom.map_degenerateFubiniPoly {B : Type*} [CommRing B] (f : A →+* B)
    (lam x : A) (n : ℕ) :
    f (degenerateFubiniPoly lam x n) = degenerateFubiniPoly (f lam) (f x) n := by
  simp [degenerateFubiniPoly_def, RingHom.map_degenerateStirlingSecond]

end DegenerateFubini

/-! ### 3. Degenerate Fubini polynomials of order r and iterated derivatives -/

section DegenerateFubiniOrder

variable {A : Type*} [CommRing A]

/-- Order-$r$ degenerate Fubini polynomial
$F_{n, \lambda}^{(r)}(y) =
\sum_{k=0}^{n} \binom{k + r - 1}{k} k!\, S_{2, \lambda}(n, k)\, y^k$ in $A$. -/
def degenerateFubiniPolyOrder (r : ℕ) (lam y : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1),
    ((k + r - 1).choose k : A) * (k.factorial : A) * degenerateStirlingSecond lam n k * y ^ k

/-- Unfolding identity for `degenerateFubiniPolyOrder`. -/
theorem degenerateFubiniPolyOrder_def (r : ℕ) (lam y : A) (n : ℕ) :
    degenerateFubiniPolyOrder r lam y n = ∑ k ∈ Finset.range (n + 1),
      ((k + r - 1).choose k : A) * (k.factorial : A) * degenerateStirlingSecond lam n k * y ^ k :=
  rfl

variable (A) in
/-- Order-$r$ degenerate Fubini polynomial $F_{n, \lambda}^{(r)}(X) \in A[X]$. -/
noncomputable def _root_.Polynomial.degenerateFubiniOrder (r : ℕ) (lam : A) (n : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (n + 1),
    C (((k + r - 1).choose k : A) * (k.factorial : A) * degenerateStirlingSecond lam n k) *
      X ^ k

variable (A) in
/-- Unfolding identity for `Polynomial.degenerateFubiniOrder`. -/
theorem _root_.Polynomial.degenerateFubiniOrder_def (r : ℕ) (lam : A) (n : ℕ) :
    Polynomial.degenerateFubiniOrder A r lam n = ∑ k ∈ Finset.range (n + 1),
      C (((k + r - 1).choose k : A) * (k.factorial : A) * degenerateStirlingSecond lam n k) *
        X ^ k := rfl

@[simp, grind =] theorem _root_.Polynomial.eval_degenerateFubiniOrder (r : ℕ) (lam y : A)
    (n : ℕ) :
    (Polynomial.degenerateFubiniOrder A r lam n).eval y = degenerateFubiniPolyOrder r lam y n := by
  simp [Polynomial.degenerateFubiniOrder_def, degenerateFubiniPolyOrder_def,
    Polynomial.eval_finsetSum]

@[simp, grind =] theorem _root_.Polynomial.coeff_degenerateFubiniOrder (r : ℕ) (lam : A)
    (n k : ℕ) :
    (Polynomial.degenerateFubiniOrder A r lam n).coeff k =
      ((k + r - 1).choose k : A) * (k.factorial : A) * degenerateStirlingSecond lam n k :=
  coeff_sum_C_mul_X_pow
    (fun j ↦ ((j + r - 1).choose j : A) * (j.factorial : A) * degenerateStirlingSecond lam n j)
    n k fun h ↦ by simp [degenerateStirlingSecond_eq_zero_of_lt lam h]

@[simp, grind =] theorem degenerateFubiniPolyOrder_zero_order (lam y : A) (n : ℕ) :
    degenerateFubiniPolyOrder 0 lam y n = if n = 0 then 1 else 0 := by
  rw [degenerateFubiniPolyOrder_def, Finset.sum_range_succ']
  have htail : ∑ k ∈ Finset.range n, ((k + 1 + 0 - 1).choose (k + 1) : A) *
      ((k + 1).factorial : A) * degenerateStirlingSecond lam n (k + 1) * y ^ (k + 1) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp
  rw [htail, zero_add]; cases n <;> simp

@[simp, grind =] theorem degenerateFubiniPolyOrder_one_order (lam y : A) (n : ℕ) :
    degenerateFubiniPolyOrder 1 lam y n = degenerateFubiniPoly lam y n := by
  simp [degenerateFubiniPolyOrder_def, degenerateFubiniPoly_def]

@[simp, grind =] theorem degenerateFubiniPolyOrder_zero (r : ℕ) (lam y : A) :
    degenerateFubiniPolyOrder r lam y 0 = 1 := by simp [degenerateFubiniPolyOrder_def]

@[simp, grind =] theorem degenerateFubiniPolyOrder_zero_right (r : ℕ) (lam : A) (n : ℕ) :
    degenerateFubiniPolyOrder r lam (0 : A) n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp | succ n => rw [degenerateFubiniPolyOrder_def, Finset.sum_range_succ']; simp

@[simp, grind =] theorem degenerateFubiniPolyOrder_zero_left (r : ℕ) (y : A) (n : ℕ) :
    degenerateFubiniPolyOrder r (0 : A) y n = ∑ k ∈ Finset.range (n + 1),
      ((k + r - 1).choose k : A) * (k.factorial : A) * (n.stirlingSecond k : A) * y ^ k := by
  simp [degenerateFubiniPolyOrder_def]

/-- Ring homomorphisms preserve degenerate Fubini polynomials of order $r$. -/
theorem RingHom.map_degenerateFubiniPolyOrder {B : Type*} [CommRing B] (f : A →+* B)
    (r : ℕ) (lam y : A) (n : ℕ) :
    f (degenerateFubiniPolyOrder r lam y n) = degenerateFubiniPolyOrder r (f lam) (f y) n := by
  simp [degenerateFubiniPolyOrder_def, RingHom.map_degenerateStirlingSecond]

private lemma choose_mul_degenerateStirlingSecond_rat (lam : ℚ) (n m r : ℕ) :
    ((m + r).choose r : ℚ) * degenerateStirlingSecond lam n (m + r) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * degenerateStirlingSecond lam i m *
        degenerateStirlingSecond lam (n - i) r := by
  have hS : PowerSeries.degStirlingSecondPow ℚ lam m * PowerSeries.degStirlingSecondPow ℚ lam r =
      PowerSeries.C ((m + r).choose r : ℚ) * PowerSeries.degStirlingSecondPow ℚ lam (m + r) := by
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left r m)
    rw [Nat.add_sub_cancel] at hch
    have hq : ((m + r).choose r : ℚ) * r.factorial * m.factorial = (m + r).factorial := by
      exact_mod_cast hch
    have hmul : (1 / (m.factorial : ℚ) * (1 / (r.factorial : ℚ))) * (m + r).factorial =
        ((m + r).choose r : ℚ) := by
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)]; linarith
    rw [PowerSeries.degStirlingSecondPow_eq_inv_factorial_smul,
      PowerSeries.degStirlingSecondPow_eq_inv_factorial_smul, PowerSeries.smul_eq_C_mul,
      PowerSeries.smul_eq_C_mul, show PowerSeries.C (algebraMap ℚ ℚ (1 / ↑m.factorial)) *
        (PowerSeries.degExp lam 1 - 1) ^ m * (PowerSeries.C (algebraMap ℚ ℚ (1 / ↑r.factorial)) *
        (PowerSeries.degExp lam 1 - 1) ^ r) = PowerSeries.C (1 / (m.factorial : ℚ) *
        (1 / (r.factorial : ℚ))) * (PowerSeries.degExp lam 1 - 1) ^ (m + r) by
        rw [pow_add]; simp only [eq_ratCast, Rat.cast_eq_id, id_eq, map_mul]; ring,
      PowerSeries.degExp_one_sub_one_pow, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul, hmul]
  have hc := congrArg (fun f ↦ (n.factorial : ℚ) * PowerSeries.coeff n f) hS
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_degStirlingSecondPow] at hc
  have hlhs : ∑ i ∈ Finset.range (n + 1), (n.factorial : ℚ) *
        (PowerSeries.coeff i (PowerSeries.degStirlingSecondPow ℚ lam m) *
          PowerSeries.coeff (n - i) (PowerSeries.degStirlingSecondPow ℚ lam r)) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℚ) * degenerateStirlingSecond lam i m *
        degenerateStirlingSecond lam (n - i) r := Finset.sum_congr rfl fun i hi ↦ by
    have hch : (n.choose i : ℚ) * i.factorial * (n - i).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (mem_range.mp hi))
    rw [PowerSeries.coeff_degStirlingSecondPow, PowerSeries.coeff_degStirlingSecondPow, ← hch]
    simp only [eq_ratCast, Rat.cast_eq_id, id_eq]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - i))]
  rw [hlhs, show (n.factorial : ℚ) * (((m + r).choose r : ℚ) * (algebraMap ℚ ℚ (1 / ↑n.factorial) *
    degenerateStirlingSecond lam n (m + r))) = ((m + r).choose r : ℚ) *
    degenerateStirlingSecond lam n (m + r) by simp [field]] at hc
  exact hc.symm

private noncomputable def degStirlingSecondPolyZ (n k : ℕ) : ℤ[X] :=
  ∑ m ∈ Finset.range (n + 1),
    C (Nat.signedStirlingFirst n m * (m.stirlingSecond k : ℤ)) * X ^ (n - m)

private lemma eval₂_degStirlingSecondPolyZ (lam : A) (n k : ℕ) :
    (degStirlingSecondPolyZ n k).eval₂ (Int.castRingHom A) lam =
      degenerateStirlingSecond lam n k := by
  rw [degStirlingSecondPolyZ, eval₂_finsetSum, degenerateStirlingSecond_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, degenerateStirlingFirst_def]
  simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]; ring

/-- Convolution-product identity for degenerate Stirling numbers of the second kind:
$\binom{m + r}{r} S_{2, \lambda}(n, m + r) =
\sum_{i=0}^{n} \binom{n}{i} S_{2, \lambda}(i, m)\, S_{2, \lambda}(n - i, r)$ over $A$. -/
theorem choose_mul_degenerateStirlingSecond_eq_sum (lam : A) (n m r : ℕ) :
    ((m + r).choose r : A) * degenerateStirlingSecond lam n (m + r) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : A) * degenerateStirlingSecond lam i m *
        degenerateStirlingSecond lam (n - i) r := by
  let p₁ : ℤ[X] := C ((m + r).choose r : ℤ) * degStirlingSecondPolyZ n (m + r)
  let p₂ : ℤ[X] := ∑ i ∈ Finset.range (n + 1),
    C (n.choose i : ℤ) * degStirlingSecondPolyZ i m * degStirlingSecondPolyZ (n - i) r
  have hpq : p₁.map (Int.castRingHom ℚ) = p₂.map (Int.castRingHom ℚ) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun q _ ↦ ?_)
    simp only [Set.mem_ofPred_eq, p₁, p₂, eval_map, eval₂_mul, eval₂_C, eval₂_finsetSum,
      eval₂_degStirlingSecondPolyZ]; simpa using choose_mul_degenerateStirlingSecond_rat q n m r
  have hev := congrArg (Polynomial.eval₂ (Int.castRingHom A) lam)
    (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective hpq)
  simpa [p₁, p₂, eval₂_mul, eval₂_C, eval₂_finsetSum, eval₂_degStirlingSecondPolyZ] using hev

/-- Polynomial iterated-derivative identity for degenerate Fubini polynomials:
$\frac{\mathrm{d}^r}{\mathrm{d}X^r} F_{n, \lambda}(X) =
(r!)^2 \sum_{i=0}^{n} \binom{n}{i} S_{2, \lambda}(n - i, r)\, F_{i, \lambda}^{(r + 1)}(X)$. -/
theorem _root_.Polynomial.iterate_derivative_degenerateFubini (r : ℕ) (lam : A) (n : ℕ) :
    Polynomial.derivative^[r] (Polynomial.degenerateFubini A lam n) =
      C ((r.factorial : A) ^ 2) * ∑ i ∈ Finset.range (n + 1),
        C ((n.choose i : A) * degenerateStirlingSecond lam (n - i) r) *
          Polynomial.degenerateFubiniOrder A (r + 1) lam i := by
  ext m
  rw [Polynomial.coeff_iterate_derivative, Polynomial.coeff_degenerateFubini,
    Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_degenerateFubiniOrder,
    show m + (r + 1) - 1 = m + r by omega]
  have hfac_rhs : (r.factorial : A) * ((m + r).choose m : A) * (m.factorial : A) =
      ((m + r).factorial : A) := by
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m r)
    rw [Nat.add_sub_cancel_left] at hch; rw [← Nat.cast_mul, ← Nat.cast_mul]; congr 1; linarith
  rw [nsmul_eq_mul, show ((m + r).descFactorial r : A) = ((m + r).choose r : A) * (r.factorial : A)
      by rw [← Nat.cast_mul, Nat.descFactorial_eq_factorial_mul_choose, mul_comm],
    show ((m + r).choose r : A) * (r.factorial : A) *
      (((m + r).factorial : A) * degenerateStirlingSecond lam n (m + r)) =
    (r.factorial : A) * ((m + r).factorial : A) *
      (((m + r).choose r : A) * degenerateStirlingSecond lam n (m + r)) by ring,
    choose_mul_degenerateStirlingSecond_eq_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← hfac_rhs]; ring

/-- Evaluation form of `Polynomial.iterate_derivative_degenerateFubini`. -/
theorem _root_.Polynomial.eval_iterate_derivative_degenerateFubini (r : ℕ) (lam x : A) (n : ℕ) :
    (Polynomial.derivative^[r] (Polynomial.degenerateFubini A lam n)).eval x =
      (r.factorial : A) ^ 2 * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : A) * degenerateFubiniPolyOrder (r + 1) lam x i *
          degenerateStirlingSecond lam (n - i) r := by
  have h := congrArg (Polynomial.eval x) (Polynomial.iterate_derivative_degenerateFubini r lam n)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum] at h
  exact h.trans (congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_degenerateFubiniOrder]; ring))

/-- Analytic iterated-derivative identity for `degenerateFubiniPoly` over a nontrivially normed
field $\mathbb{k}$:
$\frac{\mathrm{d}^r}{\mathrm{d}x^r} F_{n, \lambda}(x) =
(r!)^2 \sum_{i=0}^{n} \binom{n}{i} F_{i, \lambda}^{(r + 1)}(x)\, S_{2, \lambda}(n - i, r)$. -/
theorem iteratedDeriv_degenerateFubiniPoly {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (r : ℕ) (lam x : 𝕜) (n : ℕ) :
    iteratedDeriv r (fun y ↦ degenerateFubiniPoly lam y n) x =
      (r.factorial : 𝕜) ^ 2 * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : 𝕜) * degenerateFubiniPolyOrder (r + 1) lam x i *
          degenerateStirlingSecond lam (n - i) r := by
  have hpoly : ∀ p : 𝕜[X],
      iteratedDeriv r (fun y ↦ p.eval y) x = (Polynomial.derivative^[r] p).eval x := by
    intro p; induction r generalizing p with
    | zero => simp
    | succ r ih =>
      rw [iteratedDeriv_succ', Function.iterate_succ_apply,
        show deriv (fun y ↦ p.eval y) = fun y ↦ p.derivative.eval y from funext fun y ↦ p.deriv]
      exact ih p.derivative
  rw [show (fun y ↦ degenerateFubiniPoly lam y n) =
      fun y ↦ (Polynomial.degenerateFubini 𝕜 lam n).eval y from
      funext fun y ↦ (Polynomial.eval_degenerateFubini lam y n).symm,
    hpoly, Polynomial.eval_iterate_derivative_degenerateFubini]

end DegenerateFubiniOrder

/-! ### 4. Formal exponential generating series and Euler theta-operator identities -/

namespace PowerSeries

section FormalEGF

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal EGF for higher-order degenerate Fubini polynomials:
$\bigl(1 - y (e_\lambda(X) - 1)\bigr)^{-r} =
\sum_{n=0}^{\infty} F_{n, \lambda}^{(r)}(y) \frac{X^n}{n!}$. -/
theorem invOneSubPow_subst_degExp (r : ℕ) (lam y : R) :
    (invOneSubPow R r).val.subst (C y * (degExp lam 1 - 1)) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateFubiniPolyOrder r lam y n := by
  let u : R⟦X⟧ := C y * (degExp lam 1 - 1)
  have hu : HasSubst u := HasSubst.of_constantCoeff_zero' (by simp [u, constantCoeff_degExp])
  cases r with
  | zero =>
    rw [invOneSubPow_zero, Units.val_one, ← (C (R := R)).map_one, subst_C, ← C_apply, map_one]
    ext n; cases n <;> simp
  | succ d =>
    ext n; rw [coeff_subst' hu, coeff_mk]
    have hpow_coeff : ∀ k : ℕ, coeff n (u ^ k) = y ^ k * ((k.factorial : R) *
        (algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateStirlingSecond lam n k)) := fun k ↦ by
      rw [show u ^ k = C (y ^ k) * (C (k.factorial : R) * degStirlingSecondPow R lam k) by
        simp [u, mul_pow, ← map_pow, degExp_one_sub_one_pow, smul_eq_C_mul],
        coeff_C_mul, coeff_C_mul, coeff_degStirlingSecondPow]
    have hfin : (fun k : ℕ ↦ coeff k (invOneSubPow R (d + 1)).val • coeff n (u ^ k)).support ⊆
        (Finset.range (n + 1) : Set ℕ) := fun k hk ↦ by
      rw [Function.mem_support] at hk; rw [Finset.mem_coe, Finset.mem_range]; by_contra hnk
      exact hk (by
        simp [hpow_coeff k, degenerateStirlingSecond_eq_zero_of_lt lam (by omega : n < k)])
    rw [finsum_eq_sum_of_support_subset _ hfin, degenerateFubiniPolyOrder_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [smul_eq_mul, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, hpow_coeff k,
        Nat.choose_symm_add, Nat.add_comm d k, show k + (d + 1) - 1 = k + d by omega]; ring

/-- Multiplicative inverse identity
$\bigl(1 - y(e_\lambda(X) - 1)\bigr)^r
\sum_{n=0}^{\infty} F_{n, \lambda}^{(r)}(y) \frac{X^n}{n!} = 1$. -/
theorem one_sub_degExp_pow_mul_degenerateFubiniOrder (r : ℕ) (lam y : R) :
    (1 - C y * (degExp lam 1 - 1)) ^ r *
        (PowerSeries.mk fun n ↦
          algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateFubiniPolyOrder r lam y n) = 1 := by
  let u : R⟦X⟧ := C y * (degExp lam 1 - 1)
  have hu : HasSubst u := HasSubst.of_constantCoeff_zero' (by simp [u, constantCoeff_degExp])
  have h1 : ((1 - X : R⟦X⟧) ^ r * (invOneSubPow R r).val).subst u = 1 := by
    rw [← invOneSubPow_inv_eq_one_sub_pow, (invOneSubPow R r).inv_val, ← (C (R := R)).map_one,
      subst_C, ← C_apply, map_one]
  rwa [subst_mul hu, subst_pow hu, subst_sub hu, ← (C (R := R)).map_one, subst_C, ← C_apply,
    map_one, subst_X hu, invOneSubPow_subst_degExp] at h1

/-- Formal EGF for degenerate Fubini polynomials ($r = 1$). -/
theorem invOneSubPow_one_subst_degExp (lam x : R) :
    (invOneSubPow R 1).val.subst (C x * (degExp lam 1 - 1)) = PowerSeries.mk fun n ↦
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateFubiniPoly lam x n := by
  simpa using invOneSubPow_subst_degExp 1 lam x

/-- Multiplicative inverse identity for degenerate Fubini polynomials ($r = 1$). -/
theorem one_sub_degExp_mul_degenerateFubini (lam x : R) :
    (1 - C x * (degExp lam 1 - 1)) * (PowerSeries.mk fun n ↦
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateFubiniPoly lam x n) = 1 := by
  simpa using one_sub_degExp_pow_mul_degenerateFubiniOrder 1 lam x

/-- Formal EGF for classical Fubini polynomials ($\lambda = 0$, $r = 1$). -/
theorem invOneSubPow_one_subst_exp (x : R) :
    (invOneSubPow R 1).val.subst (C x * (exp R - 1)) =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * fubiniPoly x n := by
  simpa [degExp_zero_left, rescale_one, degenerateFubiniPoly_zero_left] using
    invOneSubPow_one_subst_degExp (0 : R) x

/-- Multiplicative inverse identity for classical Fubini polynomials ($\lambda = 0$, $r = 1$). -/
theorem one_sub_exp_mul_fubini (x : R) :
    (1 - C x * (exp R - 1)) * (PowerSeries.mk fun n ↦
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * fubiniPoly x n) = 1 := by
  simpa [degExp_zero_left, rescale_one, degenerateFubiniPoly_zero_left] using
    one_sub_degExp_mul_degenerateFubini (0 : R) x

end FormalEGF

section EulerThetaIdentities

variable {A : Type*} [CommRing A]

private lemma coeff_pow_mulLeft_X_comp_derivative (l k : ℕ) (f : A⟦X⟧) :
    coeff k (((LinearMap.mulLeft A (X : A⟦X⟧) ∘ₗ (derivative (R := A)).toLinearMap) ^ l) f) =
      (k ^ l) • coeff k f := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ', _root_.mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    cases k with
    | zero => simp
    | succ m =>
      have hd : (derivative (R := A)).toLinearMap
          (((LinearMap.mulLeft A (X : A⟦X⟧) ∘ₗ (derivative (R := A)).toLinearMap) ^ l) f) =
          d⁄dX (((LinearMap.mulLeft A (X : A⟦X⟧) ∘ₗ
            (derivative (R := A)).toLinearMap) ^ l) f) := rfl
      rw [coeff_succ_X_mul, hd, coeff_derivative, ih, ← Nat.cast_add_one, mul_comm,
        ← nsmul_eq_mul, smul_smul, ← pow_succ']

/-- Applying `(X d/dX)_{n, λ}` scales `[X^k] f` by `(k)_{n, λ}`. -/
theorem coeff_aeval_degenerateDescPochhammer_euler (lam : A) (n k : ℕ) (f : A⟦X⟧) :
    coeff k ((Polynomial.aeval (LinearMap.mulLeft A (X : A⟦X⟧) ∘ₗ (derivative (R := A)).toLinearMap)
        (degenerateDescPochhammer A lam n)) f) =
      degenerateDescFactorial lam (k : A) n * coeff k f := by
  rw [degenerateDescPochhammer_eq_sum_degenerateStirlingFirst, map_sum, LinearMap.sum_apply,
    map_sum, degenerateDescFactorial_eq_sum_degenerateStirlingFirst, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply, coeff_smul,
      coeff_pow_mulLeft_X_comp_derivative, smul_eq_mul, nsmul_eq_mul, Nat.cast_pow, mul_assoc]

/-- Euler $\theta$-operator identity on $(1 - X)^{-(r + 1)}$:
$(\theta)_{n, \lambda} (1 - X)^{-(r + 1)} =
\sum_{k=0}^{\infty} \binom{k + r}{r} (k)_{n, \lambda} X^k$. -/
theorem aeval_degenerateDescPochhammer_euler_invOneSubPow (r : ℕ) (lam : A) (n : ℕ) :
    (Polynomial.aeval (LinearMap.mulLeft A (X : A⟦X⟧) ∘ₗ (derivative (R := A)).toLinearMap)
        (degenerateDescPochhammer A lam n)) (invOneSubPow A (r + 1)).val =
      PowerSeries.mk fun k ↦ ((k + r).choose r : A) * degenerateDescFactorial lam (k : A) n := by
  ext k; rw [coeff_aeval_degenerateDescPochhammer_euler, invOneSubPow_val_succ_eq_mk_add_choose,
    coeff_mk, coeff_mk, Nat.add_comm r k, mul_comm]

private lemma choose_add_mul_choose_eq (k l r : ℕ) :
    (k + r).choose r * k.choose l = (l + r).choose l * (k + r).choose (l + r) := by
  by_cases hkl : k < l
  · simp [Nat.choose_eq_zero_of_lt hkl, Nat.choose_eq_zero_of_lt (by omega : k + r < l + r)]
  · refine Nat.mul_right_cancel (by positivity : 0 < r.factorial * l.factorial * (k - l).factorial)
      ?_
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k r)
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_not_lt hkl)
    have h3 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right l r)
    have h4 := Nat.choose_mul_factorial_mul_factorial (by omega : l + r ≤ k + r)
    rw [Nat.add_sub_cancel_left] at h1 h3; rw [show k + r - (l + r) = k - l by omega] at h4
    rw [show (k + r).choose r = (k + r).choose k by rw [Nat.choose_symm_add]]
    calc (k + r).choose k * k.choose l * (r.factorial * l.factorial * (k - l).factorial)
        = (k + r).choose k * (k.choose l * l.factorial * (k - l).factorial) * r.factorial := by ring
      _ = (k + r).factorial := by rw [h2, h1]
      _ = (k + r).choose (l + r) * (l + r).factorial * (k - l).factorial := h4.symm
      _ = (l + r).choose l * (k + r).choose (l + r) *
            (r.factorial * l.factorial * (k - l).factorial) := by rw [← h3]; ring

/-- Formal power-series identity for higher-order degenerate Fubini polynomials:
$(1 - X)^{-(r + 1)} F_{n, \lambda}^{(r + 1)}\!\left(\frac{X}{1 - X}\right) =
\sum_{k=0}^{\infty} \binom{k + r}{r} (k)_{n, \lambda} X^k$. -/
theorem invOneSubPow_mul_aeval_degenerateFubiniOrder (r : ℕ) (lam : A) (n : ℕ) :
    (invOneSubPow A (r + 1)).val * Polynomial.aeval (X * (invOneSubPow A 1).val)
          (Polynomial.degenerateFubiniOrder A (r + 1) lam n) =
      PowerSeries.mk fun k ↦ ((k + r).choose r : A) * degenerateDescFactorial lam (k : A) n := by
  rw [Polynomial.degenerateFubiniOrder_def, map_sum, Finset.mul_sum]
  have hterm : ∀ l ∈ Finset.range (n + 1),
      (invOneSubPow A (r + 1)).val * Polynomial.aeval (X * (invOneSubPow A 1).val)
            (Polynomial.C (((l + (r + 1) - 1).choose l : A) * (l.factorial : A) *
                degenerateStirlingSecond lam n l) * Polynomial.X ^ l) =
        C (((l + r).choose l : A) * (l.factorial : A) * degenerateStirlingSecond lam n l) *
          (X ^ l * (invOneSubPow A (l + r + 1)).val) := fun l _ ↦ by
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq, mul_pow,
      show l + (r + 1) - 1 = l + r by omega]
    have hpow : (invOneSubPow A (r + 1)).val * (invOneSubPow A 1).val ^ l =
        (invOneSubPow A (l + r + 1)).val := by
      rw [← Units.val_pow_eq_pow_val, show (invOneSubPow A 1) ^ l = invOneSubPow A l by
        rw [invOneSubPow_eq_inv_one_sub_pow, invOneSubPow_eq_inv_one_sub_pow, pow_one],
        ← Units.val_mul, ← invOneSubPow_add, add_comm (r + 1) l, add_assoc]
    linear_combination C (((l + r).choose l : A) * (l.factorial : A) *
      degenerateStirlingSecond lam n l) * X ^ l * hpow
  rw [Finset.sum_congr rfl hterm]; ext k
  rw [map_sum, coeff_mk, degenerateDescFactorial_eq_sum_degenerateStirlingSecond, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [coeff_C_mul, coeff_X_pow_mul', descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  have hch : ((k + r).choose r : A) * (k.choose l : A) =
      ((l + r).choose l : A) * ((k + r).choose (l + r) : A) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, choose_add_mul_choose_eq]
  split_ifs with hlk
  · rw [invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, show l + r + (k - l) = k + r by omega,
      Nat.cast_mul, show ((l + r).choose l : A) * (l.factorial : A) *
        degenerateStirlingSecond lam n l * ((k + r).choose (l + r) : A) =
        degenerateStirlingSecond lam n l * (l.factorial : A) *
          (((l + r).choose l : A) * ((k + r).choose (l + r) : A)) by ring, ← hch]; ring
  · simp [Nat.choose_eq_zero_of_lt (by omega : k < l)]

/-- `PowerSeries.subst` form of `PowerSeries.invOneSubPow_mul_aeval_degenerateFubiniOrder`. -/
theorem invOneSubPow_mul_subst_degenerateFubiniOrder (r : ℕ) (lam : A) (n : ℕ) :
    (invOneSubPow A (r + 1)).val * ((Polynomial.degenerateFubiniOrder A (r + 1) lam n :
        A⟦X⟧).subst (X * (invOneSubPow A 1).val)) =
      PowerSeries.mk fun k ↦ ((k + r).choose r : A) * degenerateDescFactorial lam (k : A) n := by
  rw [subst_coe (HasSubst.of_constantCoeff_zero' (by simp)),
    invOneSubPow_mul_aeval_degenerateFubiniOrder]

/-- Euler $\theta$-operator identity on $(1 - X)^{-1}$:
$(\theta)_{n, \lambda} (1 - X)^{-1} = \sum_{k=0}^{\infty} (k)_{n, \lambda} X^k$. -/
theorem aeval_degenerateDescPochhammer_euler_invOneSubPow_one (lam : A) (n : ℕ) :
    (Polynomial.aeval (LinearMap.mulLeft A (X : A⟦X⟧) ∘ₗ (derivative (R := A)).toLinearMap)
        (degenerateDescPochhammer A lam n)) (invOneSubPow A 1).val =
      PowerSeries.mk fun k ↦ degenerateDescFactorial lam (k : A) n := by
  simpa using aeval_degenerateDescPochhammer_euler_invOneSubPow 0 lam n

/-- Formal power-series identity for degenerate Fubini polynomials:
$(1 - X)^{-1} F_{n, \lambda}\!\left(\frac{X}{1 - X}\right) =
\sum_{k=0}^{\infty} (k)_{n, \lambda} X^k$. -/
theorem invOneSubPow_one_mul_aeval_degenerateFubini (lam : A) (n : ℕ) :
    (invOneSubPow A 1).val * Polynomial.aeval (X * (invOneSubPow A 1).val)
        (Polynomial.degenerateFubini A lam n) =
      PowerSeries.mk fun k ↦ degenerateDescFactorial lam (k : A) n := by
  have hdeg : Polynomial.degenerateFubiniOrder A 1 lam n = Polynomial.degenerateFubini A lam n := by
    ext k; simp
  simpa [hdeg] using invOneSubPow_mul_aeval_degenerateFubiniOrder 0 lam n

end EulerThetaIdentities

end PowerSeries

/-! ### 5. Real-analytic HasSum / tsum identities and convergent EGFs -/

namespace Real

/-- Real negative-binomial series
$\sum_{m=0}^{\infty} \binom{m + d}{m} x^m = (1 - x)^{-(d + 1)}$ for $|x| < 1$. -/
theorem hasSum_choose_add_mul_pow (d : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ ↦ ((m + d).choose m : ℝ) * x ^ m) ((1 - x)⁻¹ ^ (d + 1)) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) ‖(1 : ℝ)‖ₑ := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_one, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]; exact hx
  refine ((Real.one_div_sub_pow_hasFPowerSeriesOnBall_zero d one_ne_zero).hasSum_sub
    hmem).congr_fun (fun m ↦ by simp [FormalMultilinearSeries.coeff_ofScalars, Nat.add_comm d m,
      Nat.choose_symm_add, mul_comm]) |>.trans_eq (by simp [one_div, inv_pow])

/-- General binomial--Stirling--Fubini `HasSum` identity for $|x| < 1$. -/
theorem hasSum_choose_mul_sum_choose_mul_pow (a : ℕ → ℝ) (n r : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ ((k + r).choose k : ℝ) *
        (∑ l ∈ Finset.range (n + 1), (k.choose l : ℝ) * (l.factorial : ℝ) * a l) * x ^ k)
      ((1 - x)⁻¹ ^ (r + 1) * ∑ l ∈ Finset.range (n + 1),
        ((l + r).choose l : ℝ) * (l.factorial : ℝ) * a l * (x / (1 - x)) ^ l) := by
  have hterm : ∀ l ∈ Finset.range (n + 1),
      HasSum (fun k : ℕ ↦
          ((k + r).choose k : ℝ) * ((k.choose l : ℝ) * (l.factorial : ℝ) * a l) * x ^ k)
        ((1 - x)⁻¹ ^ (r + 1) *
          (((l + r).choose l : ℝ) * (l.factorial : ℝ) * a l * (x / (1 - x)) ^ l)) := fun l _ ↦ by
    have hm := (hasSum_choose_add_mul_pow (l + r) hx).mul_left
      (((l + r).choose l : ℝ) * (l.factorial : ℝ) * a l * x ^ l)
    have hshift : HasSum (fun m : ℕ ↦ ((m + l + r).choose (m + l) : ℝ) *
            (((m + l).choose l : ℝ) * (l.factorial : ℝ) * a l) * x ^ (m + l))
          ((1 - x)⁻¹ ^ (r + 1) *
            (((l + r).choose l : ℝ) * (l.factorial : ℝ) * a l * (x / (1 - x)) ^ l)) := by
      refine hm.congr_fun (fun m ↦ ?_) |>.trans_eq (congrArg nhds ?_)
      · have hch : ((m + l + r).choose (m + l) : ℝ) * ((m + l).choose l : ℝ) =
            ((l + r).choose l : ℝ) * ((m + (l + r)).choose m : ℝ) := by
          rw [Nat.choose_symm_add, show (m + (l + r)).choose m = (m + l + r).choose (l + r) by
            rw [Nat.add_assoc, Nat.choose_symm_add]]
          exact_mod_cast PowerSeries.choose_add_mul_choose_eq (m + l) l r
        rw [show ((l + r).choose l : ℝ) * (l.factorial : ℝ) * a l * x ^ l *
            (((m + (l + r)).choose m : ℝ) * x ^ m) = (((l + r).choose l : ℝ) *
            ((m + (l + r)).choose m : ℝ) * (l.factorial : ℝ) * a l) * x ^ (m + l) by
          rw [add_comm m l, pow_add]; ring, ← hch]; ring
      · rw [show l + r + 1 = (r + 1) + l by omega, pow_add]
        simp only [div_eq_mul_inv, mul_pow]; ring
    rw [← sub_zero ((1 - x)⁻¹ ^ (r + 1) * _), ← (Finset.sum_eq_zero fun s hs ↦ by
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hs)] :
      ∑ s ∈ Finset.range l, ((s + r).choose s : ℝ) *
        ((s.choose l : ℝ) * (l.factorial : ℝ) * a l) * x ^ s = 0)] at hshift
    exact (hasSum_nat_add_iff' l).mp hshift
  rw [Finset.mul_sum]; refine (hasSum_sum hterm).congr_fun fun k ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Convergent real generating identity for higher-order degenerate Fubini polynomials ($|x| < 1$):
$\sum_{k=0}^{\infty} \binom{k + r}{r} (k)_{n, \lambda} x^k =
(1 - x)^{-(r + 1)} F_{n, \lambda}^{(r + 1)}\!\left(\frac{x}{1 - x}\right)$. -/
theorem hasSum_choose_mul_degenerateDescFactorial_mul_pow (lam : ℝ) (n r : ℕ) {x : ℝ}
    (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ ((k + r).choose r : ℝ) * degenerateDescFactorial lam (k : ℝ) n * x ^ k)
      ((1 - x)⁻¹ ^ (r + 1) * degenerateFubiniPolyOrder (r + 1) lam (x / (1 - x)) n) := by
  refine ((hasSum_choose_mul_sum_choose_mul_pow (fun l ↦ degenerateStirlingSecond lam n l)
    n r hx).congr_fun fun k ↦ ?_).trans_eq (by congr 1)
  rw [Nat.choose_symm_add, degenerateDescFactorial_eq_sum_degenerateStirlingSecond,
    show ∑ l ∈ Finset.range (n + 1),
        (k.choose l : ℝ) * (l.factorial : ℝ) * degenerateStirlingSecond lam n l =
      ∑ l ∈ Finset.range (n + 1), degenerateStirlingSecond lam n l *
        (descPochhammer ℝ l).eval (k : ℝ) from Finset.sum_congr rfl fun l _ ↦ by
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast; ring]

/-- `tsum` form of `Real.hasSum_choose_mul_degenerateDescFactorial_mul_pow`. -/
theorem tsum_choose_mul_degenerateDescFactorial_mul_pow (lam : ℝ) (n r : ℕ) {x : ℝ}
    (hx : |x| < 1) :
    (1 - x)⁻¹ ^ (r + 1) * degenerateFubiniPolyOrder (r + 1) lam (x / (1 - x)) n =
      ∑' k : ℕ, ((k + r).choose r : ℝ) * degenerateDescFactorial lam (k : ℝ) n * x ^ k :=
  (hasSum_choose_mul_degenerateDescFactorial_mul_pow lam n r hx).tsum_eq.symm

/-- Convergent real generating identity for degenerate Fubini polynomials ($|x| < 1$). -/
theorem hasSum_degenerateDescFactorial_mul_pow (lam : ℝ) (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam (k : ℝ) n * x ^ k)
      ((1 - x)⁻¹ * degenerateFubiniPoly lam (x / (1 - x)) n) := by
  simpa using hasSum_choose_mul_degenerateDescFactorial_mul_pow lam n 0 hx

/-- `tsum` form of `Real.hasSum_degenerateDescFactorial_mul_pow`. -/
theorem tsum_degenerateDescFactorial_mul_pow (lam : ℝ) (n : ℕ) {x : ℝ} (hx : |x| < 1) :
    (1 - x)⁻¹ * degenerateFubiniPoly lam (x / (1 - x)) n =
      ∑' k : ℕ, degenerateDescFactorial lam (k : ℝ) n * x ^ k :=
  (hasSum_degenerateDescFactorial_mul_pow lam n hx).tsum_eq.symm

/-- Convergent series representation for $x > -1/2$:
$F_{n, \lambda}(x) = (1 + x)^{-1} \sum_{k=0}^{\infty} \left(\frac{x}{1 + x}\right)^k
(k)_{n, \lambda}$. -/
theorem hasSum_inv_one_add_mul_degenerateDescFactorial (lam : ℝ) (n : ℕ) {x : ℝ}
    (hx : -(1 / 2 : ℝ) < x) :
    HasSum (fun k : ℕ ↦
        (1 + x)⁻¹ * ((x / (1 + x)) ^ k * degenerateDescFactorial lam (k : ℝ) n))
      (degenerateFubiniPoly lam x n) := by
  have h1x_pos : 0 < 1 + x := by linarith
  have h1x_ne : 1 + x ≠ 0 := h1x_pos.ne'
  have hu : |x / (1 + x)| < 1 := by
    rw [abs_div, abs_of_pos h1x_pos, div_lt_one h1x_pos, abs_lt]; constructor <;> linarith
  have h1u : 1 - x / (1 + x) = (1 + x)⁻¹ := by field_simp [h1x_ne]; ring
  refine ((hasSum_degenerateDescFactorial_mul_pow lam n hu).mul_left (1 + x)⁻¹).congr_fun
    (fun k ↦ by ring) |>.trans_eq ?_
  rw [show x / (1 + x) / (1 - x / (1 + x)) = x by rw [h1u]; field_simp [h1x_ne], h1u, inv_inv,
    ← mul_assoc, inv_mul_cancel₀ h1x_ne, one_mul]

/-- `tsum` form of `Real.hasSum_inv_one_add_mul_degenerateDescFactorial`. -/
theorem tsum_inv_one_add_mul_degenerateDescFactorial (lam : ℝ) (n : ℕ) {x : ℝ}
    (hx : -(1 / 2 : ℝ) < x) : degenerateFubiniPoly lam x n =
      (1 + x)⁻¹ * ∑' k : ℕ, (x / (1 + x)) ^ k * degenerateDescFactorial lam (k : ℝ) n := by
  rw [← tsum_mul_left]; exact (hasSum_inv_one_add_mul_degenerateDescFactorial lam n hx).tsum_eq.symm

private lemma degenerateStirlingSecond_nonneg_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (n k : ℕ) :
    0 ≤ degenerateStirlingSecond lam n k := by
  rw [degenerateStirlingSecond_def]
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg ?_ (Nat.cast_nonneg _)
  rw [degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]; push_cast
  rw [mul_assoc, mul_comm (n.stirlingFirst m : ℝ), ← mul_assoc,
    show (-1 : ℝ) ^ (n - m) * lam ^ (n - m) = (-lam) ^ (n - m) by rw [← mul_pow]; congr 1; ring]
  exact mul_nonneg (pow_nonneg (neg_nonneg.mpr hlam) _) (Nat.cast_nonneg _)

private lemma abs_degenerateStirlingSecond_le (lam : ℝ) (n k : ℕ) :
    |degenerateStirlingSecond lam n k| ≤ degenerateStirlingSecond (-|lam|) n k := by
  rw [degenerateStirlingSecond_def, degenerateStirlingSecond_def]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [degenerateStirlingFirst_def, degenerateStirlingFirst_def, Nat.signedStirlingFirst_def]
  push_cast
  have hneg : ((-1 : ℝ) ^ (n - m) * (n.stirlingFirst m : ℝ)) * (-|lam|) ^ (n - m) =
      (n.stirlingFirst m : ℝ) * |lam| ^ (n - m) := by
    rw [neg_pow |lam|, mul_comm ((-1 : ℝ) ^ (n - m)) (|lam| ^ (n - m))]
    have hsq : (-1 : ℝ) ^ (n - m) * (-1 : ℝ) ^ (n - m) = 1 := by rw [← mul_pow]; simp
    linear_combination (n.stirlingFirst m : ℝ) * |lam| ^ (n - m) * hsq
  rw [hneg, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_pow]

private lemma hasSum_degenerateStirlingSecond_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ)))
      ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ)) := by
  have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp ht).1]
  have hdegpow : ∀ j : ℕ, (Real.degenerateExp lam 1 t) ^ j = Real.degenerateExp lam (j : ℝ) t :=
    fun j ↦ by induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ih, ← Real.degenerateExp_add _ _ _ hpos, Nat.cast_succ]
  have hsum : HasSum (fun n : ℕ ↦ (k.factorial : ℝ) * (degenerateStirlingSecond lam n k *
        (t ^ n / (n.factorial : ℝ)))) ((Real.degenerateExp lam 1 t - 1) ^ k) := by
    rw [show (fun n : ℕ ↦ (k.factorial : ℝ) * (degenerateStirlingSecond lam n k *
          (t ^ n / (n.factorial : ℝ)))) = fun n ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) * (degenerateDescFactorial lam (j : ℝ) n *
          (t ^ n / (n.factorial : ℝ))) from funext fun n ↦ by
      simp_rw [← mul_assoc]; rw [← Finset.sum_mul,
        ← factorial_mul_degenerateStirlingSecond_eq_sum lam n k, mul_assoc],
      show (Real.degenerateExp lam 1 t - 1) ^ k = ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) * Real.degenerateExp lam (j : ℝ) t by
      rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hdegpow]; ring]
    exact hasSum_sum fun j _ ↦ (Real.hasSum_degenerateExp ht).mul_left _
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simpa [mul_div_cancel_left₀ _ hk0] using hsum.div_const (k.factorial : ℝ)

private lemma abs_degenerateExp_sub_one_le (lam t : ℝ) (ht : |lam * t| < 1) :
    |Real.degenerateExp lam 1 t - 1| ≤ Real.degenerateExp (-|lam|) 1 |t| - 1 := by
  have hmu : |(-|lam|) * (|t|)| < 1 := by simpa [abs_mul] using ht
  have h1 := hasSum_degenerateStirlingSecond_div_factorial lam 1 ht
  have h2 := hasSum_degenerateStirlingSecond_div_factorial (-|lam|) 1 hmu
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1 h2
  calc |Real.degenerateExp lam 1 t - 1|
      = ‖∑' n : ℕ, degenerateStirlingSecond lam n 1 * (t ^ n / (n.factorial : ℝ))‖ := by
          rw [h1.tsum_eq, Real.norm_eq_abs]
    _ ≤ ∑' n : ℕ, ‖degenerateStirlingSecond lam n 1 * (t ^ n / (n.factorial : ℝ))‖ :=
          norm_tsum_le_tsum_norm h1.summable.norm
    _ ≤ ∑' n : ℕ, degenerateStirlingSecond (-|lam|) n 1 * (|t| ^ n / (n.factorial : ℝ)) :=
          (h1.summable.norm).tsum_le_tsum (fun n ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
            exact mul_le_mul_of_nonneg_right (abs_degenerateStirlingSecond_le lam n 1)
              (by positivity)) h2.summable
    _ = Real.degenerateExp (-|lam|) 1 |t| - 1 := h2.tsum_eq

private lemma hasSum_choose_add_mul_degStirling (d : ℕ) (lam y t : ℝ) (ht : |lam * t| < 1)
    (k : ℕ) : HasSum (fun n : ℕ ↦ ((k + d).choose k : ℝ) * y ^ k *
      ((k.factorial : ℝ) * (degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ)))))
      (((k + d).choose k : ℝ) * (y * (Real.degenerateExp lam 1 t - 1)) ^ k) := by
  have hc := ((hasSum_degenerateStirlingSecond_div_factorial lam k ht).mul_left
    (k.factorial : ℝ)).mul_left (((k + d).choose k : ℝ) * y ^ k)
  refine hc.trans_eq (congrArg nhds ?_)
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), mul_assoc, ← mul_pow]

/-- Convergent real EGF for higher-order degenerate Fubini polynomials: whenever $|\lambda t| < 1$
and $|y| (e_{-|\lambda|}(|t|) - 1) < 1$,
$\sum_{n=0}^{\infty} F_{n, \lambda}^{(r)}(y) \frac{t^n}{n!} =
\bigl(1 - y(e_\lambda(t) - 1)\bigr)^{-r}$. -/
theorem hasSum_degenerateFubiniPolyOrder (r : ℕ) (lam y : ℝ) {t : ℝ} (ht : |lam * t| < 1)
    (hy : |y| * (Real.degenerateExp (-|lam|) 1 |t| - 1) < 1) :
    HasSum (fun n : ℕ ↦ degenerateFubiniPolyOrder r lam y n * (t ^ n / (n.factorial : ℝ)))
      ((1 - y * (Real.degenerateExp lam 1 t - 1))⁻¹ ^ r) := by
  cases r with
  | zero =>
    simp only [degenerateFubiniPolyOrder_zero_order, pow_zero]
    exact (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n ↦ by cases n <;> simp
  | succ d =>
    let mu : ℝ := -|lam|; let u : ℝ := y * (Real.degenerateExp lam 1 t - 1)
    let v : ℝ := |y| * (Real.degenerateExp mu 1 |t| - 1)
    have hmu : |mu * (|t|)| < 1 := by simpa [mu, abs_mul] using ht
    have hmu_ge : 0 ≤ Real.degenerateExp mu 1 |t| - 1 := by
      have h2 := hasSum_degenerateStirlingSecond_div_factorial mu 1 hmu
      simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h2; rw [← h2.tsum_eq]
      exact tsum_nonneg fun n ↦ mul_nonneg (degenerateStirlingSecond_nonneg_of_nonpos
        (neg_nonpos.mpr (abs_nonneg lam)) n 1) (by positivity)
    have hv_lt : |v| < 1 := by rwa [abs_of_nonneg (mul_nonneg (abs_nonneg y) hmu_ge)]
    have hu_lt : |u| < 1 := lt_of_le_of_lt (by
      rw [show |u| = |y| * |Real.degenerateExp lam 1 t - 1| from abs_mul _ _]
      exact mul_le_mul_of_nonneg_left (abs_degenerateExp_sub_one_le lam t ht) (abs_nonneg y)) hy
    let f : ℕ × ℕ → ℝ := fun p ↦ ((p.1 + d).choose p.1 : ℝ) * y ^ p.1 * ((p.1.factorial : ℝ) *
      (degenerateStirlingSecond lam p.2 p.1 * (t ^ p.2 / (p.2.factorial : ℝ))))
    let g : ℕ × ℕ → ℝ := fun p ↦ ((p.1 + d).choose p.1 : ℝ) * |y| ^ p.1 * ((p.1.factorial : ℝ) *
      (degenerateStirlingSecond mu p.2 p.1 * (|t| ^ p.2 / (p.2.factorial : ℝ))))
    have hg_nonneg : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (abs_nonneg y) _)) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
      (degenerateStirlingSecond_nonneg_of_nonpos (neg_nonpos.mpr (abs_nonneg lam)) _ _)
      (div_nonneg (pow_nonneg (abs_nonneg t) _) (Nat.cast_nonneg _))))
    have hg_col := hasSum_choose_add_mul_degStirling d mu |y| |t| hmu
    have hg_outer : HasSum (fun k : ℕ ↦ ∑' n, g (k, n)) ((1 - v)⁻¹ ^ (d + 1)) :=
      (hasSum_choose_add_mul_pow d hv_lt).congr_fun fun k ↦ (hg_col k).tsum_eq
    have hg_sum : Summable g :=
      (summable_prod_of_nonneg hg_nonneg).mpr ⟨fun k ↦ (hg_col k).summable, hg_outer.summable⟩
    have hf_bound : ∀ p : ℕ × ℕ, ‖f p‖ ≤ g p := fun p ↦ by
      dsimp only [f, g, mu]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_pow,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (abs_degenerateStirlingSecond_le lam p.2 p.1) (by positivity)) (Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (abs_nonneg y) _))
    have hf_sum : Summable f := Summable.of_norm_bounded hg_sum hf_bound
    have hf_col := hasSum_choose_add_mul_degStirling d lam y t ht
    have hf_outer : HasSum (fun k : ℕ ↦ ∑' n, f (k, n)) ((1 - u)⁻¹ ^ (d + 1)) :=
      (hasSum_choose_add_mul_pow d hu_lt).congr_fun fun k ↦ (hf_col k).tsum_eq
    have hrow : ∀ n : ℕ, ∑' k : ℕ, f (k, n) =
        degenerateFubiniPolyOrder (d + 1) lam y n * (t ^ n / (n.factorial : ℝ)) := fun n ↦ by
      rw [tsum_eq_sum (s := Finset.range (n + 1))]
      · rw [degenerateFubiniPolyOrder_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [f]; rw [show k + (d + 1) - 1 = k + d by omega]; ring
      · intro k hk; rw [Finset.mem_range, not_lt] at hk; dsimp only [f]
        rw [degenerateStirlingSecond_eq_zero_of_lt lam (Nat.lt_of_succ_le hk), zero_mul, mul_zero,
          mul_zero]
    have hcomm := hf_sum.tsum_comm' (fun k ↦ (hf_col k).summable)
      (fun n ↦ hf_sum.prod_symm.prod_factor n)
    have hprod := hf_sum.prod_symm.prod.hasSum
    simp only [Prod.swap_prod_mk] at hprod; rw [hcomm, hf_outer.tsum_eq] at hprod
    exact hprod.congr_fun fun n ↦ (hrow n).symm

/-- `tsum` form of `Real.hasSum_degenerateFubiniPolyOrder`. -/
theorem tsum_degenerateFubiniPolyOrder (r : ℕ) (lam y : ℝ) {t : ℝ} (ht : |lam * t| < 1)
    (hy : |y| * (Real.degenerateExp (-|lam|) 1 |t| - 1) < 1) :
    (1 - y * (Real.degenerateExp lam 1 t - 1))⁻¹ ^ r =
      ∑' n : ℕ, degenerateFubiniPolyOrder r lam y n * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_degenerateFubiniPolyOrder r lam y ht hy).tsum_eq.symm

/-- Convergent real EGF for degenerate Fubini polynomials ($r = 1$). -/
theorem hasSum_degenerateFubiniPoly (lam x : ℝ) {t : ℝ} (ht : |lam * t| < 1)
    (hx : |x| * (Real.degenerateExp (-|lam|) 1 |t| - 1) < 1) :
    HasSum (fun n : ℕ ↦ degenerateFubiniPoly lam x n * (t ^ n / (n.factorial : ℝ)))
      ((1 - x * (Real.degenerateExp lam 1 t - 1))⁻¹) := by
  simpa using hasSum_degenerateFubiniPolyOrder 1 lam x ht hx

/-- `tsum` form of `Real.hasSum_degenerateFubiniPoly`. -/
theorem tsum_degenerateFubiniPoly (lam x : ℝ) {t : ℝ} (ht : |lam * t| < 1)
    (hx : |x| * (Real.degenerateExp (-|lam|) 1 |t| - 1) < 1) :
    (1 - x * (Real.degenerateExp lam 1 t - 1))⁻¹ =
      ∑' n : ℕ, degenerateFubiniPoly lam x n * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_degenerateFubiniPoly lam x ht hx).tsum_eq.symm

/-- Convergent real EGF for classical Fubini polynomials ($|x| (e^{|t|} - 1) < 1$). -/
theorem hasSum_fubiniPoly {x t : ℝ} (hxt : |x| * (Real.exp |t| - 1) < 1) :
    HasSum (fun n : ℕ ↦ fubiniPoly x n * (t ^ n / (n.factorial : ℝ)))
      ((1 - x * (Real.exp t - 1))⁻¹) := by
  simpa [Real.degenerateExp_zero_left] using hasSum_degenerateFubiniPoly (0 : ℝ) x
    (by norm_num : |(0 : ℝ) * t| < 1) (by simpa [Real.degenerateExp_zero_left] using hxt)

/-- `tsum` form of `Real.hasSum_fubiniPoly`. -/
theorem tsum_fubiniPoly {x t : ℝ} (hxt : |x| * (Real.exp |t| - 1) < 1) :
    (1 - x * (Real.exp t - 1))⁻¹ = ∑' n : ℕ, fubiniPoly x n * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_fubiniPoly hxt).tsum_eq.symm

end Real

/-! ### 6. Non-vacuity, separation, and domain-guard sharpness witnesses -/

/-- Non-vacuity and separation witness on `ℚ`, `ℚ[X]`, and `ℚ⟦X⟧`. -/
theorem exists_fubiniPolynomial_witness :
    Nontrivial ℚ ∧ Nontrivial ℚ[X] ∧ Nontrivial ℚ⟦X⟧ ∧
      fubiniPoly (2 : ℚ) 2 = 10 ∧ fubiniPoly (1 : ℚ) 3 = 13 ∧
      degenerateFubiniPoly (2 : ℚ) 2 3 = 30 ∧ degenerateFubiniPoly (0 : ℚ) 2 3 = 74 ∧
      degenerateFubiniPolyOrder 2 (2 : ℚ) 2 2 = 20 ∧
      degenerateFubiniPolyOrder 2 (0 : ℚ) 2 2 = 28 ∧
      Polynomial.degenerateFubini ℚ 2 3 ≠ Polynomial.degenerateFubini ℚ 0 3 ∧
      Polynomial.degenerateFubiniOrder ℚ 2 2 2 ≠ Polynomial.degenerateFubiniOrder ℚ 1 2 2 ∧
      (PowerSeries.invOneSubPow ℚ 2).val.subst
          (PowerSeries.C (2 : ℚ) * (PowerSeries.degExp 2 1 - 1)) ≠
        (PowerSeries.invOneSubPow ℚ 2).val.subst
          (PowerSeries.C (2 : ℚ) * (PowerSeries.degExp 0 1 - 1)) := by
  have hs21 : degenerateStirlingSecond (2 : ℚ) 2 1 = -1 := by
    simp [degenerateStirlingSecond_def, Finset.sum_range_succ, degenerateStirlingFirst_def,
      Nat.signedStirlingFirst_def, Nat.stirlingFirst, Nat.stirlingSecond]; norm_num
  have hs31 : degenerateStirlingSecond (2 : ℚ) 3 1 = 3 := by
    simp [degenerateStirlingSecond_def, Finset.sum_range_succ, degenerateStirlingFirst_def,
      Nat.signedStirlingFirst_def, Nat.stirlingFirst, Nat.stirlingSecond]; norm_num
  have hs32 : degenerateStirlingSecond (2 : ℚ) 3 2 = -3 := by
    have hrec := degenerateStirlingSecond_succ_succ (2 : ℚ) 2 1
    rw [hs21, show (1 : ℕ) + 1 = 2 from rfl, show (2 : ℕ) + 1 = 3 from rfl,
      degenerateStirlingSecond_self] at hrec; norm_num at hrec; exact hrec
  have ho2 : degenerateFubiniPolyOrder 2 (2 : ℚ) 2 2 = 20 := by
    rw [degenerateFubiniPolyOrder_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]; simp [hs21, Nat.factorial]; norm_num
  have ho0 : degenerateFubiniPolyOrder 2 (0 : ℚ) 2 2 = 28 := by
    rw [degenerateFubiniPolyOrder_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]; simp [Nat.stirlingSecond, Nat.factorial]; norm_num
  refine ⟨inferInstance, inferInstance, inferInstance, by rw [fubiniPoly_two]; norm_num,
    by rw [fubiniPoly_one_right, Nat.orderedBell_three]; norm_num,
    by rw [degenerateFubiniPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]; simp [hs31, hs32, Nat.factorial]; norm_num,
    by simp [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial, fubiniPoly_def]; norm_num,
    ho2, ho0, fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 2) heq
    rw [Polynomial.coeff_degenerateFubini, Polynomial.coeff_degenerateFubini, hs32] at hc
    simp [Nat.stirlingSecond, Nat.factorial] at hc; norm_num at hc
  · have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 2) heq
    rw [Polynomial.coeff_degenerateFubiniOrder, Polynomial.coeff_degenerateFubiniOrder] at hc
    norm_num [Nat.factorial] at hc
  · have hc := congrArg (PowerSeries.coeff 2) heq
    rw [PowerSeries.invOneSubPow_subst_degExp, PowerSeries.invOneSubPow_subst_degExp,
      PowerSeries.coeff_mk, PowerSeries.coeff_mk, ho2, ho0] at hc; norm_num at hc

/-- Sharpness witness for the real domain guards ($x = 1$, $x = -1$, $x = -1/2$,
and $(x, t) = (1, 1)$). -/
theorem exists_fubiniPolynomial_guard_witness :
    Nontrivial ℝ ∧
      ¬ HasSum (fun k : ℕ ↦ degenerateDescFactorial (0 : ℝ) (k : ℝ) 0 * (1 : ℝ) ^ k)
          ((1 - (1 : ℝ))⁻¹ * degenerateFubiniPoly 0 (1 / (1 - 1)) 0) ∧
      (1 - (-1 : ℝ))⁻¹ ^ (1 + 1) *
          degenerateFubiniPolyOrder (1 + 1) (0 : ℝ) (-1 / (1 - (-1))) 0 ≠
        ∑' k : ℕ, ((k + 1).choose 1 : ℝ) *
          degenerateDescFactorial (0 : ℝ) (k : ℝ) 0 * (-1 : ℝ) ^ k ∧
      degenerateFubiniPoly (0 : ℝ) (-1) 0 ≠
        (1 + (-1 : ℝ))⁻¹ * ∑' k : ℕ, ((-1 : ℝ) / (1 + (-1))) ^ k *
          degenerateDescFactorial (0 : ℝ) (k : ℝ) 0 ∧
      degenerateFubiniPoly (0 : ℝ) (-(1 / 2 : ℝ)) 0 ≠
        (1 + (-(1 / 2 : ℝ)))⁻¹ * ∑' k : ℕ, ((-(1 / 2 : ℝ)) / (1 + (-(1 / 2 : ℝ)))) ^ k *
          degenerateDescFactorial (0 : ℝ) (k : ℝ) 0 ∧
      (1 - (1 : ℝ) * (Real.exp 1 - 1))⁻¹ ≠
        ∑' n : ℕ, fubiniPoly (1 : ℝ) n * ((1 : ℝ) ^ n / (n.factorial : ℝ)) := by
  have hnot1 : ¬ Summable (fun _ : ℕ ↦ (1 : ℝ)) := fun hs ↦ by
    have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero
    norm_num at h1
  have hnot_alt_lin : ¬ Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * (-1 : ℝ) ^ k) := fun hs ↦ by
    have ht := hs.tendsto_atTop_zero.norm
    rw [show (fun k : ℕ ↦ ‖((k : ℝ) + 1) * (-1 : ℝ) ^ k‖) = fun k : ℕ ↦ (k : ℝ) + 1 from funext
      fun k ↦ by rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_nonneg (by positivity)], norm_zero] at ht
    have hge : 1 ≤ (0 : ℝ) := le_of_tendsto_of_tendsto tendsto_const_nhds ht
      (Filter.Eventually.of_forall fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
    norm_num at hge
  have hnot_alt : ¬ Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k) := fun hs ↦ by
    have ht := hs.tendsto_atTop_zero.norm
    rw [show (fun k : ℕ ↦ ‖(-1 : ℝ) ^ k‖) = fun _ : ℕ ↦ (1 : ℝ) from funext fun k ↦ by simp,
      norm_zero] at ht
    have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht; norm_num at h1
  have hnot_fub : ¬ Summable (fun n : ℕ ↦
      fubiniPoly (1 : ℝ) n * ((1 : ℝ) ^ n / (n.factorial : ℝ))) := fun hs ↦ by
    have h1 : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hs.tendsto_atTop_zero
      (Filter.Eventually.of_forall fun n ↦ by
        dsimp only; rw [fubiniPoly_one_right, one_pow, one_div, ← div_eq_mul_inv,
          one_le_div (Nat.cast_pos.mpr (Nat.factorial_pos n))]
        exact_mod_cast Nat.factorial_le_orderedBell n)
    norm_num at h1
  refine ⟨inferInstance, fun h ↦ hnot1 (by simpa using h.summable), ?_, by simp, ?_, ?_⟩
  · rw [tsum_eq_zero_of_not_summable (by rw [show (fun k : ℕ ↦ ((k + 1).choose 1 : ℝ) *
        degenerateDescFactorial (0 : ℝ) (k : ℝ) 0 * (-1 : ℝ) ^ k) =
      fun k : ℕ ↦ ((k : ℝ) + 1) * (-1 : ℝ) ^ k from funext fun k ↦
        (by simp [Nat.choose_one_right])]; exact hnot_alt_lin),
      degenerateFubiniPolyOrder_zero]; norm_num
  · rw [tsum_eq_zero_of_not_summable (by rw [show (fun k : ℕ ↦ ((-(1 / 2 : ℝ)) /
        (1 + (-(1 / 2 : ℝ)))) ^ k * degenerateDescFactorial (0 : ℝ) (k : ℝ) 0) =
      fun k : ℕ ↦ (-1 : ℝ) ^ k from funext fun k ↦ (by simp; norm_num)]; exact hnot_alt)]; simp
  · rw [tsum_eq_zero_of_not_summable hnot_fub]
    have hexp := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); exact inv_ne_zero (by linarith)
