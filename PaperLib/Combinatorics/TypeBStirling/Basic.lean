module

public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.LinearAlgebra.Basis.Basic

import Mathlib.Tactic.Abel

/-!
# Type B Stirling Numbers, Type B Pochhammer Polynomials, and Stirling Inversion

This module develops the algebraic and enumerative theory of type B Stirling numbers of the second
kind $S_B(n, k)$ (OEIS A039755), signless and signed type B Stirling numbers of the first kind
$c_B(n, k)$ (OEIS A039758) and $s_B(n, k) = (-1)^{n - k} c_B(n, k)$, type B falling and rising
Pochhammer polynomials $(X)_n^B$ and $[X]_n^B$, their polynomial basis expansions over arbitrary
semirings and rings, two-sided type B Stirling orthogonality, bidirectional type B Stirling
inversion over arbitrary additive commutative groups, and explicit `Module.Basis ℕ R R[X]`
structures.

## Main declarations

- `Nat.stirlingSecondB`: type B Stirling numbers of the second kind $S_B(n, k)$ with boundary,
  diagonal, and upper-triangular vanishing identities.
- `Nat.stirlingFirstB`, `Nat.signedStirlingFirstB`: signless and signed type B Stirling numbers
  of the first kind $c_B(n, k)$ and $s_B(n, k)$ with triangular recurrences and odd double-factorial
  column-zero evaluations.
- `descPochhammerB`, `ascPochhammerB`: type B falling and rising Pochhammer polynomials with
  monicity, degree, functoriality, and $X \mapsto -X$ sign-flip identities.
- `ascPochhammerB_eq_sum_stirlingFirstB`, `coeff_ascPochhammerB`,
  `descPochhammerB_eq_sum_signedStirlingFirstB`, `coeff_descPochhammerB`,
  `X_pow_eq_sum_stirlingSecondB_descPochhammerB`,
  `pow_eq_sum_stirlingSecondB_mul_descPochhammerB_eval`,
  `X_pow_eq_sum_stirlingSecondB_signed_ascPochhammerB`: polynomial basis transitions over general
  semirings and rings.
- `Nat.sum_stirlingSecondB_mul_signedStirlingFirstB`,
  `Nat.sum_signedStirlingFirstB_mul_stirlingSecondB`, `Nat.stirlingB_inversion_iff`: two-sided
  orthogonality and bidirectional linear inversion over any `AddCommGroup`.
- `Polynomial.descPochhammerBBasis`, `Polynomial.ascPochhammerBBasis`: `Module.Basis ℕ R R[X]`
  for the type B falling and rising Pochhammer polynomials over any ring $R$.

## References

* Alnour Altoum, Hasan Arslan, Mariam Zaarour, *Cauchy numbers in type $B$*, arXiv:2312.14652
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial

/-! ### Type B Stirling numbers of the second and first kinds -/

namespace Nat

/-- Type B Stirling number of the second kind $S_B(n, k) \in \mathbb{N}$ (OEIS A039755),
defined by $S_B(0, 0) = 1$, $S_B(0, k + 1) = 0$, $S_B(n + 1, 0) = 1$, and
$S_B(n + 1, k + 1) = S_B(n, k) + (2(k + 1) + 1) S_B(n, k + 1)$. -/
@[expose] def stirlingSecondB : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => stirlingSecondB n k + (2 * (k + 1) + 1) * stirlingSecondB n (k + 1)

/-- Pattern-matching characterization of `Nat.stirlingSecondB`. -/
theorem stirlingSecondB_def (n k : ℕ) :
    stirlingSecondB n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | _ + 1, 0 => 1
      | n + 1, k + 1 => stirlingSecondB n k + (2 * (k + 1) + 1) * stirlingSecondB n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base value $S_B(0, 0) = 1$. -/
@[simp, grind =]
theorem stirlingSecondB_zero_zero : stirlingSecondB 0 0 = 1 :=
  rfl

/-- Boundary vanishing $S_B(0, k + 1) = 0$. -/
@[simp, grind =]
theorem stirlingSecondB_zero_succ (k : ℕ) : stirlingSecondB 0 (k + 1) = 0 :=
  rfl

/-- Column-zero boundary evaluation $S_B(n + 1, 0) = 1$. -/
@[simp, grind =]
theorem stirlingSecondB_succ_zero (n : ℕ) : stirlingSecondB (n + 1) 0 = 1 :=
  rfl

/-- Triangular recurrence
$S_B(n + 1, k + 1) = S_B(n, k) + (2(k + 1) + 1) S_B(n, k + 1)$. -/
@[simp, grind =]
theorem stirlingSecondB_succ_succ (n k : ℕ) :
    stirlingSecondB (n + 1) (k + 1) =
      stirlingSecondB n k + (2 * (k + 1) + 1) * stirlingSecondB n (k + 1) :=
  rfl

/-- Type B Stirling numbers of the second kind vanish above the main diagonal ($n < k$). -/
theorem stirlingSecondB_eq_zero_of_lt {n k : ℕ} (h : n < k) : stirlingSecondB n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [stirlingSecondB_succ_succ, ih (Nat.lt_of_succ_lt_succ h),
        ih (Nat.lt_of_succ_lt h)]
      simp

/-- Main-diagonal evaluation $S_B(n, n) = 1$. -/
@[simp, grind =]
theorem stirlingSecondB_self (n : ℕ) : stirlingSecondB n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stirlingSecondB_succ_succ, ih, stirlingSecondB_eq_zero_of_lt n.lt_succ_self,
      mul_zero, add_zero]

/-- Column-zero evaluation $S_B(n, 0) = 1$ for all $n \in \mathbb{N}$. -/
theorem stirlingSecondB_zero_right (n : ℕ) : stirlingSecondB n 0 = 1 := by
  cases n <;> rfl

/-- Signless type B Stirling number of the first kind $c_B(n, k) \in \mathbb{N}$ (OEIS A039758),
defined by $c_B(0, 0) = 1$, $c_B(0, k + 1) = 0$, $c_B(n + 1, 0) = (2n + 1) c_B(n, 0)$, and
$c_B(n + 1, k + 1) = c_B(n, k) + (2n + 1) c_B(n, k + 1)$. -/
@[expose] def stirlingFirstB : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (2 * n + 1) * stirlingFirstB n 0
  | n + 1, k + 1 => stirlingFirstB n k + (2 * n + 1) * stirlingFirstB n (k + 1)

/-- Pattern-matching characterization of `Nat.stirlingFirstB`. -/
theorem stirlingFirstB_def (n k : ℕ) :
    stirlingFirstB n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => (2 * n + 1) * stirlingFirstB n 0
      | n + 1, k + 1 => stirlingFirstB n k + (2 * n + 1) * stirlingFirstB n (k + 1) := by
  cases n <;> cases k <;> rfl

/-- Base value $c_B(0, 0) = 1$. -/
@[simp, grind =]
theorem stirlingFirstB_zero_zero : stirlingFirstB 0 0 = 1 :=
  rfl

/-- Boundary vanishing $c_B(0, k + 1) = 0$. -/
@[simp, grind =]
theorem stirlingFirstB_zero_succ (k : ℕ) : stirlingFirstB 0 (k + 1) = 0 :=
  rfl

/-- Column-zero recurrence $c_B(n + 1, 0) = (2n + 1) c_B(n, 0)$. -/
@[simp, grind =]
theorem stirlingFirstB_succ_zero (n : ℕ) :
    stirlingFirstB (n + 1) 0 = (2 * n + 1) * stirlingFirstB n 0 :=
  rfl

/-- Triangular recurrence $c_B(n + 1, k + 1) = c_B(n, k) + (2n + 1) c_B(n, k + 1)$. -/
@[simp, grind =]
theorem stirlingFirstB_succ_succ (n k : ℕ) :
    stirlingFirstB (n + 1) (k + 1) =
      stirlingFirstB n k + (2 * n + 1) * stirlingFirstB n (k + 1) :=
  rfl

/-- Signless type B Stirling numbers of the first kind vanish above the main diagonal ($n < k$). -/
theorem stirlingFirstB_eq_zero_of_lt {n k : ℕ} (h : n < k) : stirlingFirstB n k = 0 := by
  induction n generalizing k with
  | zero =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [stirlingFirstB_succ_succ, ih (Nat.lt_of_succ_lt_succ h),
        ih (Nat.lt_of_succ_lt h), mul_zero, add_zero]

/-- Main-diagonal evaluation $c_B(n, n) = 1$. -/
@[simp, grind =]
theorem stirlingFirstB_self (n : ℕ) : stirlingFirstB n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stirlingFirstB_succ_succ, ih, stirlingFirstB_eq_zero_of_lt n.lt_succ_self,
      mul_zero, add_zero]

/-- Column-zero odd double-factorial evaluation $c_B(n, 0) = \prod_{j < n} (2j + 1)$. -/
theorem stirlingFirstB_zero_right (n : ℕ) :
    stirlingFirstB n 0 = ∏ j ∈ Finset.range n, (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stirlingFirstB_succ_zero, ih, Finset.prod_range_succ, mul_comm]

/-- Signed type B Stirling number of the first kind
$s_B(n, k) = (-1)^{n - k} c_B(n, k) \in \mathbb{Z}$, giving the coefficient of $X^k$ in the type B
falling Pochhammer polynomial $(X)_n^B$. -/
@[expose] def signedStirlingFirstB (n k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n - k) * (stirlingFirstB n k : ℤ)

/-- Unfolding identity for `Nat.signedStirlingFirstB`. -/
theorem signedStirlingFirstB_def (n k : ℕ) :
    signedStirlingFirstB n k = (-1 : ℤ) ^ (n - k) * (stirlingFirstB n k : ℤ) :=
  rfl

/-- Base value $s_B(0, 0) = 1$. -/
@[grind =]
theorem signedStirlingFirstB_zero_zero : signedStirlingFirstB 0 0 = 1 := by
  simp [signedStirlingFirstB_def]

/-- Boundary vanishing $s_B(0, k + 1) = 0$. -/
@[simp, grind =]
theorem signedStirlingFirstB_zero_succ (k : ℕ) : signedStirlingFirstB 0 (k + 1) = 0 := by
  simp [signedStirlingFirstB_def]

/-- Signed type B Stirling numbers of the first kind vanish above the main diagonal ($n < k$). -/
theorem signedStirlingFirstB_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    signedStirlingFirstB n k = 0 := by
  simp [signedStirlingFirstB_def, stirlingFirstB_eq_zero_of_lt h]

/-- Main-diagonal evaluation $s_B(n, n) = 1$. -/
@[simp, grind =]
theorem signedStirlingFirstB_self (n : ℕ) : signedStirlingFirstB n n = 1 := by
  simp [signedStirlingFirstB_def]

/-- Column-zero recurrence $s_B(n + 1, 0) = -(2n + 1)\, s_B(n, 0)$. -/
@[simp, grind =]
theorem signedStirlingFirstB_succ_zero (n : ℕ) :
    signedStirlingFirstB (n + 1) 0 = -(2 * (n : ℤ) + 1) * signedStirlingFirstB n 0 := by
  simp only [signedStirlingFirstB_def, Nat.sub_zero, stirlingFirstB_succ_zero, Nat.cast_mul,
    Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, pow_succ]
  ring

/-- Signed triangular recurrence $s_B(n + 1, k + 1) = s_B(n, k) - (2n + 1)\, s_B(n, k + 1)$
across all $n, k \in \mathbb{N}$. -/
@[simp, grind =]
theorem signedStirlingFirstB_succ_succ (n k : ℕ) :
    signedStirlingFirstB (n + 1) (k + 1) =
      signedStirlingFirstB n k - (2 * (n : ℤ) + 1) * signedStirlingFirstB n (k + 1) := by
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [signedStirlingFirstB_eq_zero_of_lt (Nat.succ_lt_succ hlt),
      signedStirlingFirstB_eq_zero_of_lt hlt,
      signedStirlingFirstB_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]
    ring
  · rw [signedStirlingFirstB_self, signedStirlingFirstB_self,
      signedStirlingFirstB_eq_zero_of_lt n.lt_succ_self]
    ring
  · simp only [signedStirlingFirstB_def, Nat.succ_sub_succ_eq_sub, stirlingFirstB_succ_succ,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hpow : (-1 : ℤ) ^ (n - k) = -((-1 : ℤ) ^ (n - (k + 1))) := by
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hpow]
    ring

/-- Column-zero evaluation $s_B(n, 0) = (-1)^n \prod_{j < n} (2j + 1)$. -/
theorem signedStirlingFirstB_zero_right (n : ℕ) :
    signedStirlingFirstB n 0 = (-1 : ℤ) ^ n * ∏ j ∈ Finset.range n, (2 * (j : ℤ) + 1) := by
  simp only [signedStirlingFirstB_def, Nat.sub_zero, stirlingFirstB_zero_right, Nat.cast_prod,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

end Nat

/-! ### Type B falling and rising Pochhammer polynomials -/

section PochhammerB

/-- Type B falling Pochhammer polynomial
$(X)_n^B = \prod_{j=0}^{n-1} (X - (2j + 1))$ in $R[X]$ over any ring $R$. -/
@[expose] noncomputable def descPochhammerB (R : Type*) [Ring R] (n : ℕ) : R[X] :=
  ((List.range n).map fun j ↦ (X : R[X]) - C ((2 * j + 1 : ℕ) : R)).prod

/-- Unfolding identity for `descPochhammerB`. -/
theorem descPochhammerB_def (R : Type*) [Ring R] (n : ℕ) :
    descPochhammerB R n =
      ((List.range n).map fun j ↦ (X : R[X]) - C ((2 * j + 1 : ℕ) : R)).prod :=
  rfl

/-- Base value $(X)_0^B = 1$. -/
@[simp, grind =]
theorem descPochhammerB_zero (R : Type*) [Ring R] : descPochhammerB R 0 = 1 := by
  simp [descPochhammerB_def]

/-- Right-step recurrence $(X)_{n+1}^B = (X)_n^B (X - (2n + 1))$ over any ring $R$. -/
@[grind =]
theorem descPochhammerB_succ_right (R : Type*) [Ring R] (n : ℕ) :
    descPochhammerB R (n + 1) = descPochhammerB R n * (X - C ((2 * n + 1 : ℕ) : R)) := by
  simp [descPochhammerB_def, List.range_succ]

/-- Degree-one evaluation $(X)_1^B = X - 1$. -/
@[simp, grind =]
theorem descPochhammerB_one (R : Type*) [Ring R] : descPochhammerB R 1 = X - 1 := by
  simp [descPochhammerB_succ_right]

/-- Over a commutative ring $R$, $(X)_n^B$ equals the `Finset.range` product
$\prod_{j < n} (X - (2j + 1))$. -/
theorem descPochhammerB_eq_prod_range (R : Type*) [CommRing R] (n : ℕ) :
    descPochhammerB R n = ∏ j ∈ Finset.range n, ((X : R[X]) - C ((2 * j + 1 : ℕ) : R)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [descPochhammerB_succ_right, Finset.prod_range_succ, ih]

/-- Over any ring $R$, `descPochhammerB R n` is monic. -/
theorem monic_descPochhammerB (R : Type*) [Ring R] (n : ℕ) :
    Monic (descPochhammerB R n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammerB_succ_right]
    exact ih.mul (monic_X_sub_C _)

/-- Over any nontrivial ring $R$, `(descPochhammerB R n).natDegree = n`. -/
@[simp]
theorem natDegree_descPochhammerB (R : Type*) [Ring R] [Nontrivial R] (n : ℕ) :
    (descPochhammerB R n).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammerB_succ_right,
      (monic_descPochhammerB R n).natDegree_mul' (X_sub_C_ne_zero _), ih, natDegree_X_sub_C]

/-- Ring homomorphisms preserve `descPochhammerB`. -/
@[simp]
theorem descPochhammerB_map {R T : Type*} [Ring R] [Ring T] (f : R →+* T) (n : ℕ) :
    (descPochhammerB R n).map f = descPochhammerB T n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [descPochhammerB_succ_right, Polynomial.map_mul, Polynomial.map_sub, map_X,
      C_eq_natCast, Polynomial.map_natCast, ih]

/-- Evaluation recurrence $(x)_{n+1}^B = (x)_n^B (x - (2n + 1))$ over any ring $R$. -/
theorem descPochhammerB_succ_eval {R : Type*} [Ring R] (n : ℕ) (x : R) :
    (descPochhammerB R (n + 1)).eval x =
      (descPochhammerB R n).eval x * (x - ((2 * n + 1 : ℕ) : R)) := by
  rw [descPochhammerB_succ_right, mul_sub, eval_sub, eval_mul_X, C_eq_natCast, ← Nat.cast_comm,
    ← C_eq_natCast, eval_C_mul, Nat.cast_comm, ← mul_sub]

/-- Type B rising Pochhammer polynomial
$[X]_n^B = \prod_{j=0}^{n-1} (X + (2j + 1))$ in $S[X]$ over any semiring $S$. -/
@[expose] noncomputable def ascPochhammerB (S : Type*) [Semiring S] (n : ℕ) : S[X] :=
  ((List.range n).map fun j ↦ (X : S[X]) + C ((2 * j + 1 : ℕ) : S)).prod

/-- Unfolding identity for `ascPochhammerB`. -/
theorem ascPochhammerB_def (S : Type*) [Semiring S] (n : ℕ) :
    ascPochhammerB S n =
      ((List.range n).map fun j ↦ (X : S[X]) + C ((2 * j + 1 : ℕ) : S)).prod :=
  rfl

/-- Base value $[X]_0^B = 1$. -/
@[simp, grind =]
theorem ascPochhammerB_zero (S : Type*) [Semiring S] : ascPochhammerB S 0 = 1 := by
  simp [ascPochhammerB_def]

/-- Right-step recurrence $[X]_{n+1}^B = [X]_n^B (X + (2n + 1))$ over any semiring $S$. -/
@[grind =]
theorem ascPochhammerB_succ_right (S : Type*) [Semiring S] (n : ℕ) :
    ascPochhammerB S (n + 1) = ascPochhammerB S n * (X + C ((2 * n + 1 : ℕ) : S)) := by
  simp [ascPochhammerB_def, List.range_succ]

/-- Degree-one evaluation $[X]_1^B = X + 1$. -/
@[simp, grind =]
theorem ascPochhammerB_one (S : Type*) [Semiring S] : ascPochhammerB S 1 = X + 1 := by
  simp [ascPochhammerB_succ_right]

/-- Over a commutative semiring $S$, $[X]_n^B$ equals the `Finset.range` product
$\prod_{j < n} (X + (2j + 1))$. -/
theorem ascPochhammerB_eq_prod_range (S : Type*) [CommSemiring S] (n : ℕ) :
    ascPochhammerB S n = ∏ j ∈ Finset.range n, ((X : S[X]) + C ((2 * j + 1 : ℕ) : S)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammerB_succ_right, Finset.prod_range_succ, ih]

/-- Over any semiring $S$, `ascPochhammerB S n` is monic. -/
theorem monic_ascPochhammerB (S : Type*) [Semiring S] (n : ℕ) :
    Monic (ascPochhammerB S n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammerB_succ_right]
    exact ih.mul (monic_X_add_C _)

/-- Over any nontrivial semiring $S$, `(ascPochhammerB S n).natDegree = n`. -/
@[simp]
theorem natDegree_ascPochhammerB (S : Type*) [Semiring S] [Nontrivial S] (n : ℕ) :
    (ascPochhammerB S n).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammerB_succ_right,
      (monic_ascPochhammerB S n).natDegree_mul' (X_add_C_ne_zero _), ih, natDegree_X_add_C]

/-- Semiring homomorphisms preserve `ascPochhammerB`. -/
@[simp]
theorem ascPochhammerB_map {S T : Type*} [Semiring S] [Semiring T] (f : S →+* T) (n : ℕ) :
    (ascPochhammerB S n).map f = ascPochhammerB T n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ascPochhammerB_succ_right, Polynomial.map_mul, Polynomial.map_add, map_X,
      C_eq_natCast, Polynomial.map_natCast, ih]

/-- Evaluation recurrence $[x]_{n+1}^B = [x]_n^B (x + (2n + 1))$ over any semiring $S$. -/
theorem ascPochhammerB_succ_eval {S : Type*} [Semiring S] (n : ℕ) (x : S) :
    (ascPochhammerB S (n + 1)).eval x =
      (ascPochhammerB S n).eval x * (x + ((2 * n + 1 : ℕ) : S)) := by
  rw [ascPochhammerB_succ_right, mul_add, eval_add, eval_mul_X, C_eq_natCast, ← Nat.cast_comm,
    ← C_eq_natCast, eval_C_mul, Nat.cast_comm, ← mul_add]

private lemma descPochhammerB_int_comp_neg_X (n : ℕ) :
    (descPochhammerB ℤ n).comp (-X) = (-1 : ℤ) ^ n • ascPochhammerB ℤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammerB_succ_right, mul_comp_neg_X, sub_comp, X_comp, C_comp, ih,
      ascPochhammerB_succ_right, zsmul_eq_mul, zsmul_eq_mul, pow_succ]
    push_cast
    ring

/-- Negation symmetry $(-X)_n^B = (-1)^n [X]_n^B$ over any ring $R$. -/
theorem descPochhammerB_comp_neg_X (R : Type*) [Ring R] (n : ℕ) :
    (descPochhammerB R n).comp (-X) = (-1 : ℤ) ^ n • ascPochhammerB R n := by
  have h := congrArg (Polynomial.mapRingHom (Int.castRingHom R))
    (descPochhammerB_int_comp_neg_X n)
  simpa [Polynomial.coe_mapRingHom, map_comp, map_zsmul, descPochhammerB_map,
    ascPochhammerB_map] using h

private lemma ascPochhammerB_int_comp_neg_X (n : ℕ) :
    (ascPochhammerB ℤ n).comp (-X) = (-1 : ℤ) ^ n • descPochhammerB ℤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammerB_succ_right, mul_comp_neg_X, add_comp, X_comp, C_comp, ih,
      descPochhammerB_succ_right, zsmul_eq_mul, zsmul_eq_mul, pow_succ]
    push_cast
    ring

/-- Negation symmetry $[-X]_n^B = (-1)^n (X)_n^B$ over any ring $R$. -/
theorem ascPochhammerB_comp_neg_X (R : Type*) [Ring R] (n : ℕ) :
    (ascPochhammerB R n).comp (-X) = (-1 : ℤ) ^ n • descPochhammerB R n := by
  have h := congrArg (Polynomial.mapRingHom (Int.castRingHom R))
    (ascPochhammerB_int_comp_neg_X n)
  simpa [Polynomial.coe_mapRingHom, map_comp, map_zsmul, descPochhammerB_map,
    ascPochhammerB_map] using h

end PochhammerB

/-! ### Type B Pochhammer--Stirling polynomial basis expansions -/

section PochhammerBBasisExpansions

private lemma ascPochhammerB_nat_eq_sum_C_stirlingFirstB (n : ℕ) :
    ascPochhammerB ℕ n =
      ∑ k ∈ Finset.range (n + 1), C (Nat.stirlingFirstB n k) * (X : ℕ[X]) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift :
        ∑ k ∈ Finset.range (n + 1), C ((2 * n + 1) * Nat.stirlingFirstB n k) * (X : ℕ[X]) ^ k =
          C ((2 * n + 1) * Nat.stirlingFirstB n 0) * (X : ℕ[X]) ^ 0 +
            ∑ k ∈ Finset.range (n + 1),
              C ((2 * n + 1) * Nat.stirlingFirstB n (k + 1)) * (X : ℕ[X]) ^ (k + 1) := by
      have htop :
          C ((2 * n + 1) * Nat.stirlingFirstB n (n + 1)) * (X : ℕ[X]) ^ (n + 1) = 0 := by
        simp [Nat.stirlingFirstB_eq_zero_of_lt n.lt_succ_self]
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ']
      exact add_comm _ _
    rw [ascPochhammerB_succ_right, ih, Finset.sum_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc, ← pow_succ]
    have hmul :
        ∑ k ∈ Finset.range (n + 1),
            C (Nat.stirlingFirstB n k) * ((X : ℕ[X]) ^ k * ((2 * n + 1 : ℕ) : ℕ[X])) =
          ∑ k ∈ Finset.range (n + 1),
            C ((2 * n + 1) * Nat.stirlingFirstB n k) * (X : ℕ[X]) ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← C_eq_natCast, Nat.cast_id, map_mul]
      ring
    rw [C_eq_natCast, hmul, hshift, Finset.sum_range_succ' _ (n + 1), Nat.stirlingFirstB_succ_zero]
    simp only [Nat.stirlingFirstB_succ_succ, map_add, add_mul, Finset.sum_add_distrib]
    abel

/-- Monomial expansion $[X]_n^B = \sum_{k=0}^{n} c_B(n, k) X^k$ of the type B rising
Pochhammer polynomial in $S[X]$ over any semiring $S$, written with `C`-multiplication. -/
theorem ascPochhammerB_eq_sum_C_stirlingFirstB (S : Type*) [Semiring S] (n : ℕ) :
    ascPochhammerB S n =
      ∑ k ∈ Finset.range (n + 1), C (Nat.stirlingFirstB n k : S) * (X : S[X]) ^ k := by
  rw [← ascPochhammerB_map (Nat.castRingHom S), ascPochhammerB_nat_eq_sum_C_stirlingFirstB,
    Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Monomial expansion $[X]_n^B = \sum_{k=0}^{n} c_B(n, k) X^k$ of the type B rising
Pochhammer polynomial in $S[X]$ over any semiring $S$. -/
theorem ascPochhammerB_eq_sum_stirlingFirstB (S : Type*) [Semiring S] (n : ℕ) :
    ascPochhammerB S n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingFirstB n k : S) • (X : S[X]) ^ k := by
  simp_rw [smul_eq_C_mul]
  exact ascPochhammerB_eq_sum_C_stirlingFirstB S n

/-- Over any semiring $S$, the $k$-th coefficient of $[X]_n^B$ is $c_B(n, k)$. -/
@[simp, grind =]
theorem coeff_ascPochhammerB (S : Type*) [Semiring S] (n k : ℕ) :
    (ascPochhammerB S n).coeff k = (Nat.stirlingFirstB n k : S) := by
  rw [ascPochhammerB_eq_sum_C_stirlingFirstB, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · symm
    simp [Nat.stirlingFirstB_eq_zero_of_lt (by omega : n < k)]

/-- Row-sum identity $\sum_{k=0}^{n} c_B(n, k) = 2^n n!$ for signless type B Stirling numbers of
the first kind. -/
theorem Nat.sum_stirlingFirstB (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.stirlingFirstB n k = 2 ^ n * n.factorial := by
  have heval : (ascPochhammerB ℕ n).eval 1 = 2 ^ n * n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammerB_succ_eval, Nat.cast_id, ih, Nat.factorial_succ, pow_succ]
      ring
  have h := congrArg (Polynomial.eval 1) (ascPochhammerB_eq_sum_C_stirlingFirstB ℕ n)
  rw [heval, eval_finsetSum] at h
  simpa using h.symm

private lemma descPochhammerB_int_eq_sum_zsmul_signedStirlingFirstB (n : ℕ) :
    descPochhammerB ℤ n =
      ∑ k ∈ Finset.range (n + 1), Nat.signedStirlingFirstB n k • (X : ℤ[X]) ^ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
            ((2 * (n : ℤ) + 1) * Nat.signedStirlingFirstB n k) • (X : ℤ[X]) ^ k =
          ((2 * (n : ℤ) + 1) * Nat.signedStirlingFirstB n 0) • (X : ℤ[X]) ^ 0 +
            ∑ k ∈ Finset.range (n + 1),
              ((2 * (n : ℤ) + 1) * Nat.signedStirlingFirstB n (k + 1)) • (X : ℤ[X]) ^ (k + 1) := by
      have htop :
          ((2 * (n : ℤ) + 1) * Nat.signedStirlingFirstB n (n + 1)) • (X : ℤ[X]) ^ (n + 1) = 0 := by
        simp [Nat.signedStirlingFirstB_eq_zero_of_lt n.lt_succ_self]
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ']
      exact add_comm _ _
    rw [descPochhammerB_succ_right, ih, Finset.sum_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib, smul_mul_assoc, ← pow_succ]
    have hcomm :
        ∑ k ∈ Finset.range (n + 1),
            Nat.signedStirlingFirstB n k • ((X : ℤ[X]) ^ k * C ((2 * n + 1 : ℕ) : ℤ)) =
          ∑ k ∈ Finset.range (n + 1),
            ((2 * (n : ℤ) + 1) * Nat.signedStirlingFirstB n k) • (X : ℤ[X]) ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_natCast,
        Int.cast_one]
      rw [C_eq_natCast]
      push_cast
      ring
    rw [hcomm, hshift, Finset.sum_range_succ' _ (n + 1), Nat.signedStirlingFirstB_succ_zero]
    simp only [Nat.signedStirlingFirstB_succ_succ, sub_smul, Finset.sum_sub_distrib, neg_mul,
      neg_smul]
    abel

/-- Monomial expansion $(X)_n^B = \sum_{k=0}^{n} s_B(n, k) X^k$ of the type B falling
Pochhammer polynomial in $R[X]$ over any ring $R$. -/
theorem descPochhammerB_eq_sum_signedStirlingFirstB (R : Type*) [Ring R] (n : ℕ) :
    descPochhammerB R n =
      ∑ k ∈ Finset.range (n + 1), Nat.signedStirlingFirstB n k • (X : R[X]) ^ k := by
  have h := congrArg (Polynomial.mapRingHom (Int.castRingHom R))
    (descPochhammerB_int_eq_sum_zsmul_signedStirlingFirstB n)
  simpa [Polynomial.coe_mapRingHom, map_sum, map_zsmul] using h

/-- Monomial expansion $(X)_n^B = \sum_{k=0}^{n} s_B(n, k) X^k$ of the type B falling
Pochhammer polynomial in $R[X]$ over any ring $R$, written with `C`-multiplication. -/
theorem descPochhammerB_eq_sum_C_signedStirlingFirstB (R : Type*) [Ring R] (n : ℕ) :
    descPochhammerB R n =
      ∑ k ∈ Finset.range (n + 1), C (Nat.signedStirlingFirstB n k : R) * (X : R[X]) ^ k := by
  rw [descPochhammerB_eq_sum_signedStirlingFirstB]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul R, smul_eq_C_mul]

/-- Over any ring $R$, the $k$-th coefficient of $(X)_n^B$ is $s_B(n, k)$. -/
@[simp, grind =]
theorem coeff_descPochhammerB (R : Type*) [Ring R] (n k : ℕ) :
    (descPochhammerB R n).coeff k = (Nat.signedStirlingFirstB n k : R) := by
  rw [descPochhammerB_eq_sum_C_signedStirlingFirstB, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · symm
    simp [Nat.signedStirlingFirstB_eq_zero_of_lt (by omega : n < k)]

private lemma X_pow_int_eq_sum_stirlingSecondB_descPochhammerB (n : ℕ) :
    (X : ℤ[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecondB n k : ℤ) • descPochhammerB ℤ k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ k : ℕ,
        descPochhammerB ℤ k * X =
          descPochhammerB ℤ (k + 1) + ((2 * k + 1 : ℕ) : ℤ) • descPochhammerB ℤ k := by
      intro k
      rw [descPochhammerB_succ_right, zsmul_eq_mul, C_eq_natCast]
      push_cast
      ring
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
            ((Nat.stirlingSecondB n k : ℤ) * ((2 * k + 1 : ℕ) : ℤ)) • descPochhammerB ℤ k =
          (Nat.stirlingSecondB n 0 : ℤ) • descPochhammerB ℤ 0 +
            ∑ k ∈ Finset.range (n + 1),
              (((2 * (k + 1) + 1) * Nat.stirlingSecondB n (k + 1) : ℕ) : ℤ) •
                descPochhammerB ℤ (k + 1) := by
      have htop :
          ((Nat.stirlingSecondB n (n + 1) : ℤ) * ((2 * (n + 1) + 1 : ℕ) : ℤ)) •
            descPochhammerB ℤ (n + 1) = 0 := by
        simp [Nat.stirlingSecondB_eq_zero_of_lt n.lt_succ_self]
      rw [← add_zero (∑ k ∈ Finset.range (n + 1), _), ← htop,
        ← Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast
        rw [mul_comm]
    rw [pow_succ, ih, Finset.sum_mul]
    simp_rw [smul_mul_assoc, hstep, smul_add, Finset.sum_add_distrib, smul_smul]
    rw [hshift, Finset.sum_range_succ' _ (n + 1), Nat.stirlingSecondB_succ_zero,
      Nat.stirlingSecondB_zero_right]
    simp only [Nat.stirlingSecondB_succ_succ, Nat.cast_add, add_smul, Finset.sum_add_distrib,
      Nat.cast_one]
    abel

/-- Type B falling Pochhammer basis expansion
$X^n = \sum_{k=0}^{n} S_B(n, k) (X)_k^B$ of monomials in $R[X]$ over any ring $R$. -/
theorem X_pow_eq_sum_stirlingSecondB_descPochhammerB (R : Type*) [Ring R] (n : ℕ) :
    (X : R[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecondB n k : R) • descPochhammerB R k := by
  have h := congrArg (Polynomial.mapRingHom (Int.castRingHom R))
    (X_pow_int_eq_sum_stirlingSecondB_descPochhammerB n)
  simp only [Polynomial.coe_mapRingHom, map_pow, map_X, map_sum, map_zsmul,
    descPochhammerB_map] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_natCast]

/-- Scalar evaluation of the type B falling Pochhammer expansion:
$x^n = \sum_{k=0}^{n} S_B(n, k)\, (x)_k^B$ for every $x \in R$ over any ring $R$. -/
theorem pow_eq_sum_stirlingSecondB_mul_descPochhammerB_eval {R : Type*} [Ring R]
    (n : ℕ) (x : R) :
    x ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.stirlingSecondB n k : R) * (descPochhammerB R k).eval x := by
  have h := congrArg (Polynomial.eval x) (X_pow_eq_sum_stirlingSecondB_descPochhammerB R n)
  rw [eval_X_pow, eval_finsetSum] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [smul_eq_C_mul, C_eq_natCast, eval_natCast_mul]

/-- Signed type B rising Pochhammer basis expansion
$X^n = \sum_{k=0}^{n} (-1)^{n - k} S_B(n, k) [X]_k^B$ of monomials in $R[X]$ over any ring $R$. -/
theorem X_pow_eq_sum_stirlingSecondB_signed_ascPochhammerB (R : Type*) [Ring R] (n : ℕ) :
    (X : R[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ (n - k) * (Nat.stirlingSecondB n k : ℤ)) • ascPochhammerB R k := by
  have h := congrArg (fun p : ℤ[X] ↦ (-1 : ℤ) ^ n • p.comp (-X))
    (X_pow_int_eq_sum_stirlingSecondB_descPochhammerB n)
  have hzcomp : ∀ (c : ℤ) (p : ℤ[X]), (c • p).comp (-X) = c • p.comp (-X) := by
    intro c p
    simp [zsmul_eq_mul, intCast_comp]
  have hnegX : ((-1 : ℤ) ^ n • ((X : ℤ[X]) ^ n).comp (-X)) = (X : ℤ[X]) ^ n := by
    rw [pow_comp, X_comp, neg_eq_neg_one_mul (X : ℤ[X]), mul_pow, zsmul_eq_mul, ← mul_assoc]
    push_cast
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [hnegX, Polynomial.sum_comp, Finset.smul_sum] at h
  have hZ : (X : ℤ[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ (n - k) * (Nat.stirlingSecondB n k : ℤ)) • ascPochhammerB ℤ k := by
    refine h.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [hzcomp, descPochhammerB_comp_neg_X, smul_smul, smul_smul]
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : (-1 : ℤ) ^ n * (Nat.stirlingSecondB n k : ℤ) * (-1 : ℤ) ^ k =
        (-1 : ℤ) ^ (n - k) * (Nat.stirlingSecondB n k : ℤ) := by
      have h1 : (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      rw [h1]
      calc
        (-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k * (Nat.stirlingSecondB n k : ℤ) * (-1 : ℤ) ^ k
            = (-1 : ℤ) ^ (n - k) * (Nat.stirlingSecondB n k : ℤ) *
                ((-1 : ℤ) ^ k * (-1 : ℤ) ^ k) := by ring
        _ = (-1 : ℤ) ^ (n - k) * (Nat.stirlingSecondB n k : ℤ) := by
          rw [← mul_pow]
          simp
    rw [hpow]
  have hR := congrArg (Polynomial.mapRingHom (Int.castRingHom R)) hZ
  simpa [Polynomial.coe_mapRingHom, map_pow, map_X, map_sum, map_zsmul, ascPochhammerB_map] using hR

private lemma eval_zsmul {R : Type*} [Ring R] (z : ℤ) (p : R[X]) (x : R) :
    (z • p).eval x = (z : R) * p.eval x := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · rw [natCast_zsmul, nsmul_eq_mul, eval_natCast_mul, Int.cast_natCast]
  · rw [neg_smul, eval_neg, natCast_zsmul, nsmul_eq_mul, eval_natCast_mul, Int.cast_neg,
      Int.cast_natCast, neg_mul]

/-- Scalar evaluation of the signed type B rising Pochhammer expansion:
$x^n = \sum_{k=0}^{n} (-1)^{n - k} S_B(n, k)\, [x]_k^B$ for every $x \in R$ over any ring $R$. -/
theorem pow_eq_sum_stirlingSecondB_signed_mul_ascPochhammerB_eval {R : Type*} [Ring R]
    (n : ℕ) (x : R) :
    x ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (((-1 : ℤ) ^ (n - k) * (Nat.stirlingSecondB n k : ℤ) : ℤ) : R) *
          (ascPochhammerB R k).eval x := by
  have h := congrArg (Polynomial.eval x) (X_pow_eq_sum_stirlingSecondB_signed_ascPochhammerB R n)
  rw [eval_X_pow, eval_finsetSum] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  exact eval_zsmul _ _ _

end PochhammerBBasisExpansions

/-! ### Type B Stirling orthogonality and linear inversion -/

namespace Nat

private lemma eq_of_sum_zsmul_descPochhammerB_eq :
    ∀ (N : ℕ) (a b : ℕ → ℤ),
      ∑ j ∈ Finset.range N, a j • descPochhammerB ℤ j =
        ∑ j ∈ Finset.range N, b j • descPochhammerB ℤ j →
      ∀ m < N, a m = b m
  | 0, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | N + 1, a, b, h, m, hm => by
    have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff N) h
    simp only [Finset.sum_range_succ, coeff_add, finsetSum_coeff,
      AddMonoidAlgebra.coeff_smul_apply, coeff_descPochhammerB, signedStirlingFirstB_self,
      smul_eq_mul, Int.cast_id, mul_one] at hcoeff
    have hlow : ∀ c : ℕ → ℤ,
        ∑ j ∈ Finset.range N, c j * signedStirlingFirstB j N = 0 := by
      intro c
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [signedStirlingFirstB_eq_zero_of_lt (Finset.mem_range.mp hj), mul_zero]
    rw [hlow a, hlow b, zero_add, zero_add] at hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact eq_of_sum_zsmul_descPochhammerB_eq N a b (add_right_cancel h) m hlt
    · exact hcoeff

/-- First type B Stirling orthogonality identity
$\sum_{k=0}^{n} S_B(n, k)\, s_B(k, m) = \delta_{n, m}$ for all $n, m \in \mathbb{N}$. -/
theorem sum_stirlingSecondB_mul_signedStirlingFirstB (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (stirlingSecondB n k : ℤ) * signedStirlingFirstB k m =
      if n = m then 1 else 0 := by
  have h := congrArg (fun p : ℤ[X] ↦ p.coeff m)
    (X_pow_eq_sum_stirlingSecondB_descPochhammerB ℤ n)
  simpa [finsetSum_coeff, coeff_X_pow, eq_comm] using h.symm

/-- Second type B Stirling orthogonality identity
$\sum_{k=0}^{n} s_B(n, k)\, S_B(k, m) = \delta_{n, m}$ for all $n, m \in \mathbb{N}$. -/
theorem sum_signedStirlingFirstB_mul_stirlingSecondB (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), signedStirlingFirstB n k * (stirlingSecondB k m : ℤ) =
      if n = m then 1 else 0 := by
  by_cases hmn : m ≤ n
  · have hexp :
        ∑ r ∈ Finset.range (n + 1),
            (∑ k ∈ Finset.range (n + 1),
              signedStirlingFirstB n k * (stirlingSecondB k r : ℤ)) • descPochhammerB ℤ r =
          ∑ r ∈ Finset.range (n + 1),
            (if n = r then (1 : ℤ) else 0) • descPochhammerB ℤ r := by
      calc
        ∑ r ∈ Finset.range (n + 1),
            (∑ k ∈ Finset.range (n + 1),
              signedStirlingFirstB n k * (stirlingSecondB k r : ℤ)) • descPochhammerB ℤ r
            = ∑ k ∈ Finset.range (n + 1),
                signedStirlingFirstB n k •
                  ∑ r ∈ Finset.range (n + 1), (stirlingSecondB k r : ℤ) • descPochhammerB ℤ r := by
          simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]
          exact Finset.sum_comm
        _ = ∑ k ∈ Finset.range (n + 1), signedStirlingFirstB n k • (X : ℤ[X]) ^ k := by
          refine Finset.sum_congr rfl fun k hk ↦ congrArg (signedStirlingFirstB n k • ·) ?_
          rw [X_pow_eq_sum_stirlingSecondB_descPochhammerB ℤ k]
          refine (Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hk; omega))
            fun r _ hr ↦ ?_).symm
          have hkr : k < r := by simp only [Finset.mem_range, not_lt] at hr; omega
          simp [stirlingSecondB_eq_zero_of_lt hkr]
        _ = descPochhammerB ℤ n := (descPochhammerB_eq_sum_signedStirlingFirstB ℤ n).symm
        _ = ∑ r ∈ Finset.range (n + 1),
              (if n = r then (1 : ℤ) else 0) • descPochhammerB ℤ r := by
          simp [Finset.sum_ite_eq]
    exact eq_of_sum_zsmul_descPochhammerB_eq (n + 1) _ _ hexp m (Nat.lt_succ_of_le hmn)
  · have hnm : n < m := by omega
    rw [ite_eq_right hnm.ne]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkm : k < m := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnm
    simp [stirlingSecondB_eq_zero_of_lt hkm]

/-- Bidirectional type B Stirling linear inversion over any additive commutative group $M$:
$g(n) = \sum_{k=0}^{n} S_B(n, k) \cdot f(k)$ for all $n \in \mathbb{N}$ if and only if
$f(n) = \sum_{k=0}^{n} s_B(n, k) \cdot g(k)$ for all $n \in \mathbb{N}$. -/
theorem stirlingB_inversion_iff {M : Type*} [AddCommGroup M] (f g : ℕ → M) :
    (∀ n, g n = ∑ k ∈ Finset.range (n + 1), stirlingSecondB n k • f k) ↔
      (∀ n, f n = ∑ k ∈ Finset.range (n + 1), signedStirlingFirstB n k • g k) := by
  constructor
  · intro hg n
    symm
    calc
      ∑ k ∈ Finset.range (n + 1), signedStirlingFirstB n k • g k
          = ∑ k ∈ Finset.range (n + 1),
              signedStirlingFirstB n k •
                ∑ j ∈ Finset.range (n + 1), (stirlingSecondB k j : ℤ) • f j := by
        refine Finset.sum_congr rfl fun k hk ↦ congrArg (signedStirlingFirstB n k • ·) ?_
        rw [hg k]
        simp_rw [← natCast_zsmul]
        refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hk; omega))
          fun j _ hj ↦ ?_
        have hkj : k < j := by simp only [Finset.mem_range, not_lt] at hj; omega
        rw [stirlingSecondB_eq_zero_of_lt hkj, Nat.cast_zero, zero_smul]
      _ = ∑ j ∈ Finset.range (n + 1),
            (∑ k ∈ Finset.range (n + 1),
              signedStirlingFirstB n k * (stirlingSecondB k j : ℤ)) • f j := by
        simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
      _ = ∑ j ∈ Finset.range (n + 1), (if n = j then (1 : ℤ) else 0) • f j := by
        simp_rw [sum_signedStirlingFirstB_mul_stirlingSecondB]
      _ = f n := by
        simp [ite_smul, Finset.sum_ite_eq]
  · intro hf n
    symm
    calc
      ∑ k ∈ Finset.range (n + 1), stirlingSecondB n k • f k
          = ∑ k ∈ Finset.range (n + 1),
              (stirlingSecondB n k : ℤ) •
                ∑ j ∈ Finset.range (n + 1), signedStirlingFirstB k j • g j := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← natCast_zsmul, hf k]
        refine congrArg ((stirlingSecondB n k : ℤ) • ·) ?_
        refine Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hk; omega))
          fun j _ hj ↦ ?_
        have hkj : k < j := by simp only [Finset.mem_range, not_lt] at hj; omega
        rw [signedStirlingFirstB_eq_zero_of_lt hkj, zero_smul]
      _ = ∑ j ∈ Finset.range (n + 1),
            (∑ k ∈ Finset.range (n + 1),
              (stirlingSecondB n k : ℤ) * signedStirlingFirstB k j) • g j := by
        simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
      _ = ∑ j ∈ Finset.range (n + 1), (if n = j then (1 : ℤ) else 0) • g j := by
        simp_rw [sum_stirlingSecondB_mul_signedStirlingFirstB]
      _ = g n := by
        simp [ite_smul, Finset.sum_ite_eq]

end Nat

/-! ### Module bases for type B Pochhammer polynomials -/

namespace Polynomial

private lemma linearIndependent_of_coeff_triangular {R : Type*} [Ring R] (v : ℕ → R[X])
    (hdiag : ∀ i, (v i).coeff i = 1) (hgt : ∀ i j, i < j → (v i).coeff j = 0) :
    LinearIndependent R v := by
  refine linearIndependent_iff'.mpr fun s g hsum ↦ ?_
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h ↦ (hlt a h).false
    have hzero : (∑ j ∈ s, g j • v j).coeff a = 0 := by
      rw [finsetSum_coeff]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hgt j a (hlt j hj), mul_zero]
    have ha0 : g a = 0 := by
      have hc := congrArg (fun p : R[X] ↦ p.coeff a) hsum
      rw [Finset.sum_insert ha, coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
        hdiag a, mul_one, hzero, add_zero, coeff_zero] at hc
      exact hc
    rw [Finset.sum_insert ha, ha0, zero_smul, zero_add] at hsum
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ha0
    · exact ih hsum i hi

/-- Over any ring $R$, the type B falling Pochhammer polynomials are $R$-linearly independent. -/
theorem linearIndependent_descPochhammerB (R : Type*) [Ring R] :
    LinearIndependent R (descPochhammerB R) :=
  linearIndependent_of_coeff_triangular (descPochhammerB R)
    (fun i ↦ by simp) (fun i j hij ↦ by simp [Nat.signedStirlingFirstB_eq_zero_of_lt hij])

/-- Over any ring $R$, the type B falling Pochhammer polynomials span $R[X]$. -/
theorem span_descPochhammerB (R : Type*) [Ring R] :
    Submodule.span R (Set.range (descPochhammerB R)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro p
  rw [p.as_sum_support_C_mul_X_pow]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  rw [← smul_eq_C_mul, X_pow_eq_sum_stirlingSecondB_descPochhammerB R n, Finset.smul_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The type B falling Pochhammer polynomials `descPochhammerB R` form an $R$-module basis of
$R[X]$ over any ring $R$. -/
@[expose] noncomputable def descPochhammerBBasis (R : Type*) [Ring R] : Module.Basis ℕ R R[X] :=
  Module.Basis.mk (linearIndependent_descPochhammerB R) (span_descPochhammerB R).ge

/-- Evaluation of `Polynomial.descPochhammerBBasis` at `n` is `descPochhammerB R n`. -/
@[simp]
theorem descPochhammerBBasis_apply (R : Type*) [Ring R] (n : ℕ) :
    descPochhammerBBasis R n = descPochhammerB R n :=
  Module.Basis.mk_apply _ _ _

/-- Coordinates of $X^n$ in `Polynomial.descPochhammerBBasis R` are the type B Stirling numbers of
the second kind $S_B(n, k)$. -/
theorem descPochhammerBBasis_repr_X_pow (R : Type*) [Ring R] (n k : ℕ) :
    (descPochhammerBBasis R).repr (X ^ n) k = (Nat.stirlingSecondB n k : R) := by
  have hexp : (X : R[X]) ^ n =
      ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecondB n j : R) • descPochhammerBBasis R j := by
    simp only [descPochhammerBBasis_apply]
    exact X_pow_eq_sum_stirlingSecondB_descPochhammerB R n
  rw [← Module.Basis.coord_apply, hexp, map_sum]
  simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · symm
    simp [Nat.stirlingSecondB_eq_zero_of_lt (by omega : n < k)]

/-- Over any ring $R$, the type B rising Pochhammer polynomials are $R$-linearly independent. -/
theorem linearIndependent_ascPochhammerB (R : Type*) [Ring R] :
    LinearIndependent R (ascPochhammerB R) :=
  linearIndependent_of_coeff_triangular (ascPochhammerB R)
    (fun i ↦ by simp) (fun i j hij ↦ by simp [Nat.stirlingFirstB_eq_zero_of_lt hij])

/-- Over any ring $R$, the type B rising Pochhammer polynomials span $R[X]$. -/
theorem span_ascPochhammerB (R : Type*) [Ring R] :
    Submodule.span R (Set.range (ascPochhammerB R)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro p
  rw [p.as_sum_support_C_mul_X_pow]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  rw [← smul_eq_C_mul, X_pow_eq_sum_stirlingSecondB_signed_ascPochhammerB R n, Finset.smul_sum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul R, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The type B rising Pochhammer polynomials `ascPochhammerB R` form an $R$-module basis of
$R[X]$ over any ring $R$. -/
@[expose] noncomputable def ascPochhammerBBasis (R : Type*) [Ring R] : Module.Basis ℕ R R[X] :=
  Module.Basis.mk (linearIndependent_ascPochhammerB R) (span_ascPochhammerB R).ge

/-- Evaluation of `Polynomial.ascPochhammerBBasis` at `n` is `ascPochhammerB R n`. -/
@[simp]
theorem ascPochhammerBBasis_apply (R : Type*) [Ring R] (n : ℕ) :
    ascPochhammerBBasis R n = ascPochhammerB R n :=
  Module.Basis.mk_apply _ _ _

/-- Coordinates of $X^n$ in `Polynomial.ascPochhammerBBasis R` are the signed type B Stirling
numbers of the second kind $(-1)^{n - k} S_B(n, k)$. -/
theorem ascPochhammerBBasis_repr_X_pow (R : Type*) [Ring R] (n k : ℕ) :
    (ascPochhammerBBasis R).repr (X ^ n) k =
      (((-1 : ℤ) ^ (n - k) * (Nat.stirlingSecondB n k : ℤ) : ℤ) : R) := by
  have hexp : (X : R[X]) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        (((-1 : ℤ) ^ (n - j) * (Nat.stirlingSecondB n j : ℤ) : ℤ) : R) •
          ascPochhammerBBasis R j := by
    simp only [ascPochhammerBBasis_apply, Int.cast_smul_eq_zsmul]
    exact X_pow_eq_sum_stirlingSecondB_signed_ascPochhammerB R n
  rw [← Module.Basis.coord_apply, hexp, map_sum]
  simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · symm
    simp [Nat.stirlingSecondB_eq_zero_of_lt (by omega : n < k)]

end Polynomial

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness on `ℤ`: exhibits negative off-diagonal signed type B Stirling numbers
(`s_B(3, 2) = -9`), nontrivial second-kind values (`S_B(3, 2) = 9`), and distinct sequences
`f, g : ℕ → ℤ` related by type B Stirling inversion. -/
private theorem exists_stirlingB_inversion_witness_int :
    Nontrivial ℤ ∧
      Nat.signedStirlingFirstB 3 2 = -9 ∧
      Nat.stirlingSecondB 3 2 = 9 ∧
      ∃ f g : ℕ → ℤ, f 2 ≠ g 2 ∧
        (∀ n, g n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecondB n k • f k) ∧
        (∀ n, f n = ∑ k ∈ Finset.range (n + 1), Nat.signedStirlingFirstB n k • g k) := by
  refine ⟨inferInstance, ?_, by decide, ?_⟩
  · simp [Nat.signedStirlingFirstB_def]
  · let f : ℕ → ℤ := fun k ↦ (k : ℤ)
    let g : ℕ → ℤ := fun n ↦ ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecondB n k • f k
    have hfg : ∀ n, g n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecondB n k • f k :=
      fun _ ↦ rfl
    have hne : f 2 ≠ g 2 := by
      simp [f, g, Finset.sum_range_succ]
    exact ⟨f, g, hne, hfg, (Nat.stirlingB_inversion_iff f g).mp hfg⟩
