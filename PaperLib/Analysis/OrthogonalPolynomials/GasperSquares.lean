module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gasper's Critical Endpoint Sum-of-Squares Positivity Identity

This module establishes the nonnegativity of the critical $\beta = -1/2$ ($\gamma = 1/2$)
endpoint polynomial arising in Gasper's sum-of-squares positivity theorem for Jacobi polynomial
sums, proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Polynomial.gasperCriticalPoly`: the critical endpoint polynomial of degree at most `n`
  with parameter `c : ℝ`.

## Main results

* `PaperLib.Polynomial.gasperCriticalPoly_def`, `PaperLib.Polynomial.gasperCriticalPoly_eval_eq`,
  `PaperLib.Polynomial.gasperCriticalPoly_zero`, `PaperLib.Polynomial.gasperCriticalPoly_one`:
  basic unfolding and low-degree evaluations.
* `PaperLib.Polynomial.gasperCriticalPoly_eval_nonneg`: for `1 ≤ c`, `0 ≤ y`, and all `n : ℕ`,
  `0 ≤ (gasperCriticalPoly c n).eval y`.

## References

* G. Gasper, *Positive sums of the classical orthogonal polynomials*, SIAM J. Math. Anal. 8
  (1977), no. 3, 423–447.
* Yuan Xu, *Fourier orthogonal series on a paraboloid*, arXiv:2108.00247 (2021) (source licensed
  under CC BY 4.0).
-/

open Finset Polynomial
open scoped Nat Polynomial

public section

namespace PaperLib.Polynomial

/-- Critical Gasper endpoint polynomial
`∑ r ∈ range (n + 1), ((c)_{2r} / ((1/2)_r * r!) * C_{n - r}(c, r)) * X ^ r`,
where `C_N(c, r) = ∑ j ∈ range (N + 1), (c)_{N - j} / (N - j)! * (-1)^j * (c + 2*r)_j / j!`. -/
noncomputable def gasperCriticalPoly (c : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ r ∈ Finset.range (n + 1),
    C ((ascPochhammer ℝ (2 * r)).eval c /
        ((ascPochhammer ℝ r).eval (1 / 2 : ℝ) * (r ! : ℝ)) *
      ∑ j ∈ Finset.range (n - r + 1),
        (ascPochhammer ℝ (n - r - j)).eval c / ((n - r - j)! : ℝ) *
          (-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval (c + 2 * (r : ℝ)) / (j ! : ℝ)) *
    X ^ r

/-- Definitional unfolding of `gasperCriticalPoly`. -/
theorem gasperCriticalPoly_def (c : ℝ) (n : ℕ) :
    gasperCriticalPoly c n =
      ∑ r ∈ Finset.range (n + 1),
        C ((ascPochhammer ℝ (2 * r)).eval c /
            ((ascPochhammer ℝ r).eval (1 / 2 : ℝ) * (r ! : ℝ)) *
          ∑ j ∈ Finset.range (n - r + 1),
            (ascPochhammer ℝ (n - r - j)).eval c / ((n - r - j)! : ℝ) *
              (-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval (c + 2 * (r : ℝ)) / (j ! : ℝ)) *
        X ^ r := by rfl
private theorem eval_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (y : ℝ) :
    (∑ i ∈ s, f i).eval y = ∑ i ∈ s, (f i).eval y := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => rw [sum_insert ha, eval_add, ih, sum_insert ha]
private theorem coeff_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (r : ℕ) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => rw [sum_insert ha, coeff_add, ih, sum_insert ha]

/-- Evaluation formula for `gasperCriticalPoly`. -/
theorem gasperCriticalPoly_eval_eq (c y : ℝ) (n : ℕ) :
    (gasperCriticalPoly c n).eval y =
      ∑ r ∈ range (n + 1),
        ((ascPochhammer ℝ (2 * r)).eval c /
            ((ascPochhammer ℝ r).eval (1 / 2 : ℝ) * (r ! : ℝ)) *
          ∑ j ∈ range (n - r + 1),
            (ascPochhammer ℝ (n - r - j)).eval c / ((n - r - j)! : ℝ) *
              (-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval (c + 2 * (r : ℝ)) / (j ! : ℝ)) *
        y ^ r := by
  rw [gasperCriticalPoly_def, eval_sum_poly]
  exact sum_congr rfl fun r _ ↦ by simp only [eval_mul, eval_C, eval_pow, eval_X]

/-- Degree-zero evaluation of `gasperCriticalPoly`. -/
theorem gasperCriticalPoly_zero (c : ℝ) : gasperCriticalPoly c 0 = 1 := by
  simp [gasperCriticalPoly_def]

/-- Degree-one evaluation of `gasperCriticalPoly`. -/
theorem gasperCriticalPoly_one (c : ℝ) : gasperCriticalPoly c 1 = C (2 * c * (c + 1)) * X := by
  rw [gasperCriticalPoly_def, sum_range_succ, sum_range_succ, range_zero, sum_empty, zero_add]
  simp only [Nat.sub_zero, Nat.sub_self, sum_range_succ, range_zero, sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, mul_zero, mul_one,
    ascPochhammer_zero, eval_one, eval_X, div_one, ascPochhammer_succ_right, eval_mul, eval_add,
    Nat.cast_zero, add_zero]
  rw [show (1 : ℝ) * (1 * c + 1 * (-1 : ℝ) * (1 * c)) = 0 by ring,
    show (1 : ℝ) * c * (c + 1) / (1 * (1 / 2 : ℝ)) = 2 * c * (c + 1) by ring, map_zero, zero_add]

/-! ### Private Pochhammer and half-integer helpers -/

private theorem odd_half_ne_zero (z : ℤ) : (z : ℝ) + 1 / 2 ≠ 0 := by
  intro h; have h2 : (2 * z + 1 : ℤ) = 0 := by exact_mod_cast (by push_cast; linarith :
    ((2 * z + 1 : ℤ) : ℝ) = 0)
  omega
private theorem ascPochhammer_eval_succ_right (x : ℝ) (n : ℕ) :
    (ascPochhammer ℝ (n + 1)).eval x = (ascPochhammer ℝ n).eval x * (x + (n : ℝ)) := by
  rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast]
private theorem ascPochhammer_eval_succ_left (x : ℝ) (n : ℕ) :
    (ascPochhammer ℝ (n + 1)).eval x = x * (ascPochhammer ℝ n).eval (x + 1) := by
  rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
private theorem ascPochhammer_shift (x : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval x * (x + (n : ℝ)) = x * (ascPochhammer ℝ n).eval (x + 1) := by
  rw [← ascPochhammer_eval_succ_right, ascPochhammer_eval_succ_left]
private theorem ascPochhammer_eval_neg_succ (k r : ℕ) :
    (ascPochhammer ℝ (r + 1)).eval (-((k : ℝ) + 1)) =
      -((k : ℝ) + 1) * (ascPochhammer ℝ r).eval (-(k : ℝ)) := by
  rw [ascPochhammer_eval_succ_left, show -((k : ℝ) + 1) + 1 = -(k : ℝ) by ring]
private theorem ascPochhammer_eval_add (x : ℝ) (m n : ℕ) :
    (ascPochhammer ℝ (m + n)).eval x =
      (ascPochhammer ℝ m).eval x * (ascPochhammer ℝ n).eval (x + (m : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, ascPochhammer_eval_succ_right, ih, ascPochhammer_eval_succ_right]
    push_cast; ring
private theorem ascPochhammer_eval_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_eval_succ_right]; exact mul_pos ih (by positivity)
private theorem poch_ne (x : ℝ) (n : ℕ) (hx : 0 < x) : (ascPochhammer ℝ n).eval x ≠ 0 :=
  (ascPochhammer_eval_pos hx n).ne'
private theorem fac_ne (n : ℕ) : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
private theorem ascPochhammer_eval_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_eval_succ_right]; exact mul_nonneg ih (by positivity)
private def NonZeroPoch (d : ℝ) : Prop := ∀ r : ℕ, (ascPochhammer ℝ r).eval d ≠ 0
private theorem nonZeroPoch_odd_half (z : ℤ) : NonZeroPoch ((z : ℝ) + 1 / 2) := by
  intro r; induction r with
  | zero => simp
  | succ r ih =>
    rw [ascPochhammer_eval_succ_right]
    refine mul_ne_zero ih ?_
    have h := odd_half_ne_zero (z + (r : ℤ)); push_cast at h; convert h using 1; ring
private theorem NonZeroPoch.ne_zero {d : ℝ} (hd : NonZeroPoch d) : d ≠ 0 := by simpa using hd 1
private theorem NonZeroPoch.add_one {d : ℝ} (hd : NonZeroPoch d) : NonZeroPoch (d + 1) := fun r ↦ by
  have h := hd (r + 1); rw [ascPochhammer_eval_succ_left] at h; exact right_ne_zero_of_mul h
private theorem ascPochhammer_eval_neg_nat_eq_zero {k r : ℕ} (hr : k < r) :
    (ascPochhammer ℝ r).eval (-(k : ℝ)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hr; clear hr
  induction m with
  | zero => rw [ascPochhammer_eval_succ_right]; ring
  | succ m ih =>
    rw [show k + (m + 1) + 1 = (k + m + 1) + 1 by omega, ascPochhammer_eval_succ_right, ih,
      zero_mul]
private theorem ascPochhammer_eval_neg_nat_eq_factorial {k r : ℕ} (hr : r ≤ k) :
    (ascPochhammer ℝ r).eval (-(k : ℝ)) = (-1 : ℝ) ^ r * (k ! : ℝ) / ((k - r)! : ℝ) := by
  induction r with
  | zero => simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero]
  | succ r ih =>
    rw [ascPochhammer_eval_succ_right, ih (Nat.le_of_succ_le hr)]
    have hfac : ((k - r)! : ℝ) = ((k - (r + 1) + 1 : ℕ) : ℝ) * ((k - (r + 1))! : ℝ) := by
      rw [show k - r = (k - (r + 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hcast : ((k - (r + 1) + 1 : ℕ) : ℝ) = (k : ℝ) - (r : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hr, Nat.cast_add, Nat.cast_one]; ring
    rw [hfac, pow_succ]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
      (by positivity : ((k - (r + 1) + 1 : ℕ) : ℝ) ≠ 0)]
    rw [hcast]; ring
private theorem ascPochhammer_eval_neg_sub (x : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval (-x - (n : ℝ) + 1) = (-1 : ℝ) ^ n * (ascPochhammer ℝ n).eval x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_eval_succ_left, ascPochhammer_eval_succ_right, pow_succ,
      show -x - ((n + 1 : ℕ) : ℝ) + 1 + 1 = -x - (n : ℝ) + 1 by push_cast; ring, ih x,
      show -x - ((n + 1 : ℕ) : ℝ) + 1 = -(x + (n : ℝ)) by push_cast; ring]; ring
private theorem natDegree_ascPochhammer_comp_X_add_C (m : ℕ) (a : ℝ) :
    ((ascPochhammer ℝ m).comp (X + C a)).natDegree ≤ m := by
  have h1 := natDegree_comp_le (p := ascPochhammer ℝ m) (q := X + C a)
  rw [ascPochhammer_natDegree] at h1
  have h2 : (X + C a : ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
  exact h1.trans (by nlinarith)

/-! ### Step 1 & Step 2: Terminating `₂F₁` polynomial and contiguous relations -/

private noncomputable def hyp2F1Poly (k : ℕ) (b d : ℝ) : ℝ[X] :=
  ∑ r ∈ range (k + 1),
    C ((ascPochhammer ℝ r).eval (-(k : ℝ)) * (ascPochhammer ℝ r).eval b /
      ((ascPochhammer ℝ r).eval d * (r ! : ℝ))) * X ^ r
private noncomputable def xDeriv (P : ℝ[X]) : ℝ[X] := X * P.derivative
private theorem coeff_xDeriv (P : ℝ[X]) (r : ℕ) : (xDeriv P).coeff r = (r : ℝ) * P.coeff r := by
  cases r with
  | zero => simp [xDeriv]
  | succ r => simp only [xDeriv, coeff_X_mul, coeff_derivative, Nat.cast_add, Nat.cast_one]; ring
private theorem xDeriv_sub (P Q : ℝ[X]) : xDeriv (P - Q) = xDeriv P - xDeriv Q := by
  simp [xDeriv, mul_sub]
private theorem xDeriv_C_mul (a : ℝ) (P : ℝ[X]) : xDeriv (C a * P) = C a * xDeriv P := by
  simp only [xDeriv, derivative_C_mul]; ring
private theorem xDeriv_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    xDeriv (∑ i ∈ s, f i) = ∑ i ∈ s, xDeriv (f i) := by simp [xDeriv, mul_sum]
private theorem xDeriv_X_pow (m : ℕ) : xDeriv (X ^ m : ℝ[X]) = C (m : ℝ) * X ^ m := by
  ext r; simp only [coeff_xDeriv, coeff_C_mul, coeff_X_pow]; split_ifs with h <;> simp [h]
private theorem xDeriv_X_pow_mul_sq (q : ℕ) (F : ℝ[X]) :
    xDeriv (X ^ q * F ^ 2) = C (q : ℝ) * X ^ q * F ^ 2 + C 2 * X ^ q * F * xDeriv F := by
  have hsq : (F ^ 2).derivative = C 2 * F * F.derivative := by
    rw [sq, derivative_mul, map_ofNat]; ring
  calc xDeriv (X ^ q * F ^ 2)
      = (X * (X ^ q : ℝ[X]).derivative) * F ^ 2 + X ^ q * (X * (F ^ 2).derivative) := by
          simp only [xDeriv, derivative_mul]; ring
    _ = C (q : ℝ) * X ^ q * F ^ 2 + C 2 * X ^ q * F * xDeriv F := by
          rw [show X * (X ^ q : ℝ[X]).derivative = C (q : ℝ) * X ^ q from xDeriv_X_pow q, hsq]
          simp only [xDeriv]; ring
private theorem coeff_hyp2F1Poly (k : ℕ) (b d : ℝ) (r : ℕ) :
    (hyp2F1Poly k b d).coeff r =
      (ascPochhammer ℝ r).eval (-(k : ℝ)) * (ascPochhammer ℝ r).eval b /
        ((ascPochhammer ℝ r).eval d * (r ! : ℝ)) := by
  rw [hyp2F1Poly, coeff_sum_poly]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
  split_ifs with hr
  · rfl
  · rw [ascPochhammer_eval_neg_nat_eq_zero (by omega), zero_mul, zero_div]
private theorem hyp2F1Poly_zero (b d : ℝ) : hyp2F1Poly 0 b d = 1 := by simp [hyp2F1Poly]
private theorem hyp2F1_contig1 (k : ℕ) (b d : ℝ) :
    C ((k : ℝ) + 1) * hyp2F1Poly (k + 1) b d - xDeriv (hyp2F1Poly (k + 1) b d) =
      C ((k : ℝ) + 1) * hyp2F1Poly k b d := by
  ext r; simp only [coeff_sub, coeff_C_mul, coeff_xDeriv, coeff_hyp2F1Poly]
  cases r with
  | zero => simp
  | succ r =>
    rw [Nat.cast_add, Nat.cast_one, ascPochhammer_eval_neg_succ,
      ascPochhammer_eval_succ_right (-(k : ℝ)) r]; push_cast; ring
private theorem hyp2F1_contig2 (k : ℕ) (b d : ℝ) :
    C b * hyp2F1Poly k b d + xDeriv (hyp2F1Poly k b d) = C b * hyp2F1Poly k (b + 1) d := by
  ext r; simp only [coeff_add, coeff_C_mul, coeff_xDeriv, coeff_hyp2F1Poly]
  set A := (ascPochhammer ℝ r).eval (-(k : ℝ)); set D := (ascPochhammer ℝ r).eval d * (r ! : ℝ)
  calc b * (A * (ascPochhammer ℝ r).eval b / D) + (r : ℝ) * (A * (ascPochhammer ℝ r).eval b / D)
      = A * ((ascPochhammer ℝ r).eval b * (b + (r : ℝ))) / D := by ring
    _ = b * (A * (ascPochhammer ℝ r).eval (b + 1) / D) := by rw [ascPochhammer_shift]; ring
private theorem hyp2F1_contig3 (k : ℕ) (b d : ℝ) (hd : NonZeroPoch d) :
    hyp2F1Poly (k + 1) (b + 1) d - hyp2F1Poly k b d =
      C (-((k : ℝ) + b + 1) / d) * X * hyp2F1Poly k (b + 1) (d + 1) := by
  ext r; cases r with
  | zero => simp [coeff_hyp2F1Poly]
  | succ r =>
    simp only [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_hyp2F1Poly]
    rw [Nat.cast_add, Nat.cast_one, ascPochhammer_eval_neg_succ,
      ascPochhammer_eval_succ_right (-(k : ℝ)) r, ascPochhammer_eval_succ_right (b + 1) r,
      ascPochhammer_eval_succ_left b r, ascPochhammer_eval_succ_left d r, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hd.ne_zero, hd.add_one r, Nat.cast_ne_zero.mpr r.factorial_ne_zero,
      (by positivity : ((r : ℝ) + 1) ≠ 0)]; ring
private theorem hyp2F1_contig4 (k : ℕ) (b d : ℝ) (hd1 : NonZeroPoch (d - 1)) :
    C (d - 1) * (hyp2F1Poly (k + 1) b (d - 1)).derivative =
      C (-((k : ℝ) + 1) * b) * hyp2F1Poly k (b + 1) d := by
  ext r; simp only [coeff_C_mul, coeff_derivative, coeff_hyp2F1Poly]
  have hdr : (ascPochhammer ℝ r).eval d ≠ 0 := by simpa [sub_add_cancel] using hd1.add_one r
  rw [Nat.cast_add, Nat.cast_one, ascPochhammer_eval_neg_succ, ascPochhammer_eval_succ_left b r,
    ascPochhammer_eval_succ_left (d - 1) r, sub_add_cancel, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp [hd1.ne_zero, hdr, Nat.cast_ne_zero.mpr r.factorial_ne_zero,
    (by positivity : ((r : ℝ) + 1) ≠ 0)]
private theorem hyp2F1_contig5 (k : ℕ) (b d : ℝ) (hd2 : NonZeroPoch (d - 2)) :
    C (d - 2) * hyp2F1Poly k b (d - 1) + xDeriv (hyp2F1Poly k b (d - 1)) =
      C (d - 2) * hyp2F1Poly k b (d - 2) := by
  ext r; simp only [coeff_add, coeff_C_mul, coeff_xDeriv, coeff_hyp2F1Poly]
  have hd1r : (ascPochhammer ℝ r).eval (d - 1) ≠ 0 := by
    have h := hd2.add_one r; rwa [show d - 2 + 1 = d - 1 by ring] at h
  have hrel : (ascPochhammer ℝ r).eval (d - 2) * (d - 2 + (r : ℝ)) =
      (d - 2) * (ascPochhammer ℝ r).eval (d - 1) := by
    simpa [show d - 2 + 1 = d - 1 by ring] using ascPochhammer_shift (d - 2) r
  field_simp [hd2 r, hd1r, Nat.cast_ne_zero.mpr r.factorial_ne_zero]
  linear_combination (ascPochhammer ℝ r).eval (-(k : ℝ)) * (ascPochhammer ℝ r).eval b * hrel
private theorem hyp2F1_contig6 (k : ℕ) (b d : ℝ) (hd1 : NonZeroPoch (d - 1)) :
    hyp2F1Poly (k + 1) (b + 1) d - hyp2F1Poly (k + 1) b (d - 1) =
      C (((k : ℝ) + 1) * (b - d + 1) / ((d - 1) * d)) * X * hyp2F1Poly k (b + 1) (d + 1) := by
  ext r; cases r with
  | zero => simp [coeff_hyp2F1Poly]
  | succ r =>
    simp only [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_hyp2F1Poly]
    have hd : NonZeroPoch d := by simpa [sub_add_cancel] using hd1.add_one
    rw [Nat.cast_add, Nat.cast_one, ascPochhammer_eval_neg_succ,
      ascPochhammer_eval_succ_right (b + 1) r, ascPochhammer_eval_succ_left b r,
      ascPochhammer_eval_succ_left d r, ascPochhammer_eval_succ_left (d - 1) r, sub_add_cancel,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hd1.ne_zero, hd.ne_zero, hd.add_one r, hd r,
      Nat.cast_ne_zero.mpr r.factorial_ne_zero, (by positivity : ((r : ℝ) + 1) ≠ 0)]
    linear_combination -(ascPochhammer ℝ r).eval (-(k : ℝ)) * (ascPochhammer ℝ r).eval (b + 1) *
      b * ascPochhammer_shift d r

/-! ### Step 3: Sum-of-squares basis and Identities 1 & 2 -/

private noncomputable def sosBasis (c : ℝ) (q k : ℕ) : ℝ[X] :=
  C ((ascPochhammer ℝ (k + q)).eval c / (k ! : ℝ)) * X ^ q *
    (hyp2F1Poly k ((k : ℝ) + (q : ℝ) + c) ((q : ℝ) + 1 / 2)) ^ 2
private noncomputable def crossBasis (c : ℝ) (k q : ℕ) : ℝ[X] :=
  X ^ (q + 1) *
    hyp2F1Poly k ((k : ℝ) + (q : ℝ) + c + 1) ((q : ℝ) + 1 / 2) *
    hyp2F1Poly k ((k : ℝ) + (q : ℝ) + c + 1) ((q : ℝ) + 3 / 2)
private noncomputable def sosKappa (q : ℕ) : ℝ :=
  if q = 0 then 0 else ((q : ℝ) - 2) / (((q : ℝ) - 3 / 2) * ((q : ℝ) - 1 / 2))
private theorem sosKappa_zero : sosKappa 0 = 0 := by simp [sosKappa]
private theorem sosKappa_one : sosKappa 1 = 4 := by norm_num [sosKappa]
private theorem sosKappa_two : sosKappa 2 = 0 := by norm_num [sosKappa]
private theorem sosKappa_of_ne_zero {q : ℕ} (hq : q ≠ 0) :
    sosKappa q = ((q : ℝ) - 2) / (((q : ℝ) - 3 / 2) * ((q : ℝ) - 1 / 2)) := by simp [sosKappa, hq]
private theorem sosKappa_nonneg (q : ℕ) : 0 ≤ sosKappa q := by
  match q with
  | 0 => simp [sosKappa]
  | 1 => rw [sosKappa_one]; norm_num
  | 2 => rw [sosKappa_two]
  | q + 3 =>
    rw [sosKappa_of_ne_zero (by omega)]
    have hq : (3 : ℝ) ≤ (q + 3 : ℕ) := by exact_mod_cast (by omega : 3 ≤ q + 3)
    exact div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
private theorem sosBasis_zero_k (c : ℝ) (q : ℕ) :
    sosBasis c q 0 = C ((ascPochhammer ℝ q).eval c) * X ^ q := by simp [sosBasis, hyp2F1Poly_zero]
private theorem sosBasis_xDeriv_step (c : ℝ) (q k : ℕ) :
    C (2 * ((k + 1 : ℕ) : ℝ) + (q : ℝ)) * sosBasis c q (k + 1) - xDeriv (sosBasis c q (k + 1)) =
      C (2 * ((ascPochhammer ℝ (k + 1 + q)).eval c / (k ! : ℝ))) * X ^ q *
        hyp2F1Poly (k + 1) (((k + 1 : ℕ) : ℝ) + (q : ℝ) + c) ((q : ℝ) + 1 / 2) *
        hyp2F1Poly k (((k + 1 : ℕ) : ℝ) + (q : ℝ) + c) ((q : ℝ) + 1 / 2) := by
  set b := ((k + 1 : ℕ) : ℝ) + (q : ℝ) + c; set d := (q : ℝ) + 1 / 2
  set F := hyp2F1Poly (k + 1) b d; set G := hyp2F1Poly k b d
  have hC1 : C (2 * ((k + 1 : ℕ) : ℝ) + (q : ℝ)) = C (q : ℝ) + C 2 * C ((k : ℝ) + 1) := by
    rw [← map_mul, ← map_add]; congr 1; push_cast; ring
  have hC2 : C ((ascPochhammer ℝ (k + 1 + q)).eval c / ((k + 1)! : ℝ)) * C 2 * C ((k : ℝ) + 1) =
      C (2 * ((ascPochhammer ℝ (k + 1 + q)).eval c / (k ! : ℝ))) := by
    rw [← map_mul, ← map_mul]; congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [Nat.cast_ne_zero.mpr k.factorial_ne_zero, (by positivity : ((k : ℝ) + 1) ≠ 0)]
  rw [sosBasis, mul_assoc (C _), xDeriv_C_mul, xDeriv_X_pow_mul_sq]
  linear_combination C ((ascPochhammer ℝ (k + 1 + q)).eval c / ((k + 1)! : ℝ)) * X ^ q * F ^ 2 *
    hC1 + C ((ascPochhammer ℝ (k + 1 + q)).eval c / ((k + 1)! : ℝ)) * C 2 * X ^ q * F *
    hyp2F1_contig1 k b d + X ^ q * F * G * hC2
private theorem identity1 (c : ℝ) (q k : ℕ) :
    (C (2 * (k : ℝ) + (q : ℝ) + 2) * sosBasis c q (k + 1) - xDeriv (sosBasis c q (k + 1))) -
      (C (2 * (k : ℝ) + (q : ℝ) + 2 * c) * sosBasis c q k + xDeriv (sosBasis c q k)) =
      C (-2 * (c + 2 * (k : ℝ) + (q : ℝ) + 1) / ((q : ℝ) + 1 / 2) *
        ((ascPochhammer ℝ (k + q + 1)).eval c / (k ! : ℝ))) * crossBasis c k q := by
  set b : ℝ := (k : ℝ) + (q : ℝ) + c; set d : ℝ := (q : ℝ) + 1 / 2
  have hd : NonZeroPoch d := by simpa [d] using nonZeroPoch_odd_half (q : ℤ)
  set F1 := hyp2F1Poly (k + 1) (b + 1) d; set F0 := hyp2F1Poly k b d
  set G := hyp2F1Poly k (b + 1) d; set H := hyp2F1Poly k (b + 1) (d + 1)
  have hW1 : C (2 * (k : ℝ) + (q : ℝ) + 2) * sosBasis c q (k + 1) - xDeriv (sosBasis c q (k + 1)) =
      C (2 * ((ascPochhammer ℝ (k + q + 1)).eval c / (k ! : ℝ))) * X ^ q * F1 * G := by
    have h := sosBasis_xDeriv_step c q k
    rwa [show 2 * ((k + 1 : ℕ) : ℝ) + (q : ℝ) = 2 * (k : ℝ) + (q : ℝ) + 2 by push_cast; ring,
      show k + 1 + q = k + q + 1 by omega,
      show ((k + 1 : ℕ) : ℝ) + (q : ℝ) + c = b + 1 by simp only [b]; push_cast; ring] at h
  have hW0 : C (2 * (k : ℝ) + (q : ℝ) + 2 * c) * sosBasis c q k + xDeriv (sosBasis c q k) =
      C (2 * ((ascPochhammer ℝ (k + q + 1)).eval c / (k ! : ℝ))) * X ^ q * F0 * G := by
    have hC1 : C (2 * (k : ℝ) + (q : ℝ) + 2 * c) = C 2 * C b - C (q : ℝ) := by
      rw [← map_mul, ← map_sub]; congr 1; simp only [b]; ring
    have hC2 : C ((ascPochhammer ℝ (k + q)).eval c / (k ! : ℝ)) * C 2 * C b =
        C (2 * ((ascPochhammer ℝ (k + q + 1)).eval c / (k ! : ℝ))) := by
      rw [← map_mul, ← map_mul]; congr 1
      rw [ascPochhammer_eval_succ_right, Nat.cast_add,
        show c + ((k : ℝ) + (q : ℝ)) = b by simp only [b]; ring]; ring
    rw [sosBasis, mul_assoc (C _), xDeriv_C_mul, xDeriv_X_pow_mul_sq]
    linear_combination C ((ascPochhammer ℝ (k + q)).eval c / (k ! : ℝ)) * X ^ q * F0 ^ 2 * hC1 +
      C ((ascPochhammer ℝ (k + q)).eval c / (k ! : ℝ)) * C 2 * X ^ q * F0 * hyp2F1_contig2 k b d +
      X ^ q * F0 * G * hC2
  have hC3 : C (2 * ((ascPochhammer ℝ (k + q + 1)).eval c / (k ! : ℝ))) *
      C (-((k : ℝ) + b + 1) / d) =
      C (-2 * (c + 2 * (k : ℝ) + (q : ℝ) + 1) / ((q : ℝ) + 1 / 2) *
        ((ascPochhammer ℝ (k + q + 1)).eval c / (k ! : ℝ))) := by
    rw [← map_mul]; congr 1; simp only [b, d]; ring
  rw [hW1, hW0, crossBasis, show (q : ℝ) + 3 / 2 = d + 1 by simp only [d]; ring, pow_succ]
  change _ = C _ * (X ^ q * X * G * H)
  linear_combination C (2 * ((ascPochhammer ℝ (k + q + 1)).eval c / (k ! : ℝ))) * X ^ q * G *
    hyp2F1_contig3 k b d hd + X ^ q * X * G * H * hC3
private theorem identity2 (c : ℝ) {q : ℕ} (hq : 1 ≤ q) (k : ℕ) :
    C (sosKappa q) * (C (2 * (k : ℝ) + (q : ℝ)) * sosBasis c q k - xDeriv (sosBasis c q k)) +
      C 2 * xDeriv (sosBasis c (q - 1) k) =
      (if 2 ≤ q then
        C (2 * ((q : ℝ) - 1) * ((ascPochhammer ℝ (k + q - 1)).eval c / (k ! : ℝ))) *
          crossBasis c k (q - 2)
      else 0) +
      (if 1 ≤ k then
        C (2 * sosKappa q * (k : ℝ) * ((ascPochhammer ℝ (k + q)).eval c / ((k - 1)! : ℝ)) *
          ((k : ℝ) + c - 1 / 2) / (((q : ℝ) - 1 / 2) * ((q : ℝ) + 1 / 2))) *
          crossBasis c (k - 1) q
      else 0) := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add, sosBasis_zero_k, xDeriv_C_mul, xDeriv_X_pow,
      Nat.factorial_zero, Nat.cast_one, div_one, Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte,
      add_zero]
    rw [show C (q : ℝ) * (C ((ascPochhammer ℝ q).eval c) * X ^ q) -
        C ((ascPochhammer ℝ q).eval c) * (C (q : ℝ) * X ^ q) = 0 by ring, mul_zero, zero_add]
    split_ifs with hq2
    · simp only [crossBasis, hyp2F1Poly_zero, mul_one, show q - 2 + 1 = q - 1 by omega,
        Nat.cast_sub hq, Nat.cast_one, map_mul]; ring
    · obtain rfl : q = 1 := by omega
      simp
  | succ k =>
    simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte, Nat.add_sub_cancel]
    set q' := q - 1
    have hq_eq : q = q' + 1 := by omega
    have hq' : (q' : ℝ) = (q : ℝ) - 1 := by
      rw [show (q : ℝ) = (q' : ℝ) + 1 by exact_mod_cast hq_eq]; ring
    set b : ℝ := ((k + 1 : ℕ) : ℝ) + (q' : ℝ) + c; set d : ℝ := (q : ℝ) + 1 / 2
    have hd2 : NonZeroPoch (d - 2) := by
      rw [show d - 2 = (((q : ℤ) - 2 : ℤ) : ℝ) + 1 / 2 by simp only [d]; push_cast; ring]
      exact nonZeroPoch_odd_half ((q : ℤ) - 2)
    have hd1 : NonZeroPoch (d - 1) := by simpa [show d - 2 + 1 = d - 1 by ring] using hd2.add_one
    set Fq := hyp2F1Poly (k + 1) (b + 1) d; set Fqm1 := hyp2F1Poly (k + 1) b (d - 1)
    set G1 := hyp2F1Poly k (b + 1) d; set H1 := hyp2F1Poly k (b + 1) (d + 1)
    set G0 := hyp2F1Poly (k + 1) b (d - 2)
    have hb1 : ((k + 1 : ℕ) : ℝ) + (q : ℝ) + c = b + 1 := by simp only [b, hq_eq]; push_cast; ring
    have hdqm1 : (q' : ℝ) + 1 / 2 = d - 1 := by simp only [d, hq']; ring
    have ha_rel : (ascPochhammer ℝ (k + 1 + q')).eval c * b =
        (ascPochhammer ℝ (k + 1 + q)).eval c := by
      rw [show k + 1 + q = (k + 1 + q') + 1 by omega, ascPochhammer_eval_succ_right]
      congr 1; simp only [b]; push_cast; ring
    have hT1 : C (2 * ((k + 1 : ℕ) : ℝ) + (q : ℝ)) * sosBasis c q (k + 1) -
        xDeriv (sosBasis c q (k + 1)) =
        C (2 * ((ascPochhammer ℝ (k + 1 + q)).eval c / (k ! : ℝ))) * X ^ q * Fq * G1 := by
      have h := sosBasis_xDeriv_step c q k; rwa [hb1] at h
    have hkappa_id : sosKappa q * (d - 1) * (d - 2) = (q : ℝ) - 2 := by
      rw [sosKappa_of_ne_zero (by omega), show (q : ℝ) - 1 / 2 = d - 1 by simp only [d]; ring,
        show (q : ℝ) - 3 / 2 = d - 2 by simp only [d]; ring]
      field_simp [hd1.ne_zero, hd2.ne_zero]
    have hlin : C (q' : ℝ) * Fqm1 + C 2 * xDeriv Fqm1 =
        C (q' : ℝ) * G0 + C (sosKappa q * (d - 1)) * xDeriv Fqm1 := by
      refine mul_left_cancel₀ (C_ne_zero.mpr hd2.ne_zero) ?_
      have hC : C 2 * C (d - 2) = C (q' : ℝ) + C (sosKappa q * (d - 1)) * C (d - 2) := by
        rw [← map_mul, ← map_mul, ← map_add]; congr 1; linarith [hkappa_id, hq']
      linear_combination C (q' : ℝ) * hyp2F1_contig5 (k + 1) b d hd2 + xDeriv Fqm1 * hC
    have hxFqm1 : C (d - 1) * xDeriv Fqm1 = C (-((k : ℝ) + 1) * b) * X * G1 := by
      rw [show C (d - 1) * xDeriv Fqm1 = X * (C (d - 1) * Fqm1.derivative) by simp [xDeriv]; ring,
        hyp2F1_contig4 k b d hd1]; ring
    have hT2 : C 2 * xDeriv (sosBasis c q' (k + 1)) =
        C (2 * (q' : ℝ) * ((ascPochhammer ℝ (k + 1 + q')).eval c / ((k + 1)! : ℝ))) *
          (X ^ q' * G0 * Fqm1) - C (sosKappa q) *
          C (2 * ((ascPochhammer ℝ (k + 1 + q)).eval c / (k ! : ℝ))) * X ^ q * Fqm1 * G1 := by
      rw [sosBasis, hdqm1, mul_assoc (C _), xDeriv_C_mul, xDeriv_X_pow_mul_sq]
      have hC2 : C 2 * C ((ascPochhammer ℝ (k + 1 + q')).eval c / ((k + 1)! : ℝ)) *
          C (sosKappa q) * C (-((k : ℝ) + 1) * b) =
          -(C (sosKappa q) * C (2 * ((ascPochhammer ℝ (k + 1 + q)).eval c / (k ! : ℝ)))) := by
        simp only [← map_mul, ← map_neg]; congr 1
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← ha_rel]
        field_simp [fac_ne k, (by positivity : ((k : ℝ) + 1) ≠ 0)]
      have hCa : C 2 * C ((ascPochhammer ℝ (k + 1 + q')).eval c / ((k + 1)! : ℝ)) * C (q' : ℝ) =
          C (2 * (q' : ℝ) * ((ascPochhammer ℝ (k + 1 + q')).eval c / ((k + 1)! : ℝ))) := by
        rw [← map_mul, ← map_mul]; congr 1; ring
      have hterm : C (sosKappa q * (d - 1)) * xDeriv Fqm1 =
          C (sosKappa q) * C (-((k : ℝ) + 1) * b) * X * G1 := by
            rw [map_mul, mul_assoc, hxFqm1]; ring
      have hX : (X : ℝ[X]) ^ q' * X = X ^ q := by rw [hq_eq, pow_succ]
      linear_combination C 2 * C ((ascPochhammer ℝ (k + 1 + q')).eval c / ((k + 1)! : ℝ)) * X ^ q' *
        Fqm1 * (hlin.trans (by rw [hterm])) + X ^ q' * G0 * Fqm1 * hCa + X ^ q' * X * Fqm1 * G1 *
        hC2 - C (sosKappa q) * C (2 * ((ascPochhammer ℝ (k + 1 + q)).eval c / (k ! : ℝ))) * Fqm1 *
        G1 * hX
    have hpart2 : C (sosKappa q) * (C (2 * ((ascPochhammer ℝ (k + 1 + q)).eval c / (k ! : ℝ))) *
          X ^ q * Fq * G1) - C (sosKappa q) *
          C (2 * ((ascPochhammer ℝ (k + 1 + q)).eval c / (k ! : ℝ))) * X ^ q * Fqm1 * G1 =
        C (2 * sosKappa q * ((k + 1 : ℕ) : ℝ) * ((ascPochhammer ℝ (k + 1 + q)).eval c / (k ! : ℝ)) *
          (((k + 1 : ℕ) : ℝ) + c - 1 / 2) / (((q : ℝ) - 1 / 2) * ((q : ℝ) + 1 / 2))) *
          crossBasis c k q := by
      have hC6 : C (sosKappa q) * C (2 * ((ascPochhammer ℝ (k + 1 + q)).eval c / (k ! : ℝ))) *
          C (((k : ℝ) + 1) * (b - d + 1) / ((d - 1) * d)) =
          C (2 * sosKappa q * ((k + 1 : ℕ) : ℝ) * ((ascPochhammer ℝ (k + 1 + q)).eval c /
            (k ! : ℝ)) * (((k + 1 : ℕ) : ℝ) + c - 1 / 2) / (((q : ℝ) - 1 / 2) * ((q : ℝ) +
              1 / 2))) := by
        rw [← map_mul, ← map_mul]; congr 1
        rw [show b - d + 1 = ((k + 1 : ℕ) : ℝ) + c - 1 / 2 by simp only [b, d, hq']; ring,
          show d - 1 = (q : ℝ) - 1 / 2 by simp only [d]; ring]; push_cast; simp only [d]; ring
      rw [crossBasis, pow_succ, show (k : ℝ) + (q : ℝ) + c + 1 = b + 1 by
        simp only [b, hq_eq]; push_cast; ring, show (q : ℝ) + 3 / 2 = d + 1 by simp only [d]; ring]
      linear_combination C (sosKappa q) * C (2 * ((ascPochhammer ℝ (k + 1 +
        q)).eval c / (k ! : ℝ))) *
        X ^ q * G1 * hyp2F1_contig6 k b d hd1 + X ^ q * X * G1 * H1 * hC6
    have hpart1 : C (2 * (q' : ℝ) * ((ascPochhammer ℝ (k + 1 + q')).eval c / ((k + 1)! : ℝ))) *
          (X ^ q' * G0 * Fqm1) = if 2 ≤ q then C (2 * ((q : ℝ) - 1) *
          ((ascPochhammer ℝ (k + 1 + q - 1)).eval c / ((k + 1)! : ℝ))) *
          crossBasis c (k + 1) (q - 2) else 0 := by
      split_ifs with hq2
      · have hb0 : ((k + 1 : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) + c + 1 = b := by
          simp only [b]; rw [Nat.cast_sub hq2, hq']; push_cast; ring
        have hG0 : hyp2F1Poly (k + 1) (((k + 1 : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) + c + 1)
            (((q - 2 : ℕ) : ℝ) + 1 / 2) = G0 := by
          rw [hb0]; congr 1; simp only [d]; rw [Nat.cast_sub hq2]; push_cast; ring
        have hFqm : hyp2F1Poly (k + 1) (((k + 1 : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) + c + 1)
            (((q - 2 : ℕ) : ℝ) + 3 / 2) = Fqm1 := by
          rw [hb0]; congr 1; simp only [d]; rw [Nat.cast_sub hq2]; push_cast; ring
        simp only [crossBasis, show q - 2 + 1 = q' by omega,
          show k + 1 + q - 1 = k + 1 + q' by omega, hq', hG0, hFqm]
      · have : q' = 0 := by omega
        simp [this]
    rw [hT1, hT2]; linear_combination hpart1 + hpart2

/-! ### Step 4: Recursive non-negative coefficients and Relation `(★)` -/

private noncomputable def sosCoeff (c : ℝ) : ℕ → ℕ → ℝ
  | 0, q => if q = 0 then 1 else 0
  | n + 1, q =>
    if q > n + 1 ∨ (n + 1 - q) % 2 ≠ 0 then 0
    else if q = n + 1 then
      sosKappa (n + 1) * sosCoeff c n n +
        (c - 1) * (ascPochhammer ℝ n).eval c /
          (((n + 1)! : ℝ) * (ascPochhammer ℝ (n + 1)).eval (1 / 2 : ℝ))
    else sosCoeff c (n - 1) q + sosKappa q * sosCoeff c n (q - 1)
private theorem sosCoeff_zero_zero (c : ℝ) : sosCoeff c 0 0 = 1 := by simp [sosCoeff]
private theorem sosCoeff_eq_zero_of_odd (c : ℝ) {n q : ℕ} (h : (n - q) % 2 ≠ 0) :
    sosCoeff c n q = 0 := by
  cases n with | zero => simp at h | succ n => simp [sosCoeff, h]
private theorem sosCoeff_diag (c : ℝ) (n : ℕ) :
    sosCoeff c (n + 1) (n + 1) =
      sosKappa (n + 1) * sosCoeff c n n +
        (c - 1) * (ascPochhammer ℝ n).eval c /
          (((n + 1)! : ℝ) * (ascPochhammer ℝ (n + 1)).eval (1 / 2 : ℝ)) := by simp [sosCoeff]
private theorem sosCoeff_subdiag (c : ℝ) (n q : ℕ) (hq : q ≤ n) :
    sosCoeff c (n + 2) q = sosCoeff c n q + sosKappa q * sosCoeff c (n + 1) (q - 1) := by
  by_cases hpar : (n - q) % 2 = 0
  · simp [sosCoeff, show ¬(q > n + 2) by omega, show (n + 2 - q) % 2 = 0 by omega,
      show q ≠ n + 2 by omega]
  · rw [sosCoeff_eq_zero_of_odd c (by omega), sosCoeff_eq_zero_of_odd c hpar]
    cases q with
    | zero => simp [sosKappa_zero]
    | succ q => rw [Nat.add_sub_cancel, sosCoeff_eq_zero_of_odd c (by omega), mul_zero, add_zero]
private theorem sosCoeff_nonneg {c : ℝ} (hc : 1 ≤ c) : ∀ n q, 0 ≤ sosCoeff c n q := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q; cases n with
    | zero => simp only [sosCoeff]; split_ifs <;> norm_num
    | succ n =>
      simp only [sosCoeff]; split_ifs with h1 h2
      · exact le_rfl
      · exact add_nonneg (mul_nonneg (sosKappa_nonneg _) (ih n (by omega) n))
          (div_nonneg (mul_nonneg (by linarith) (ascPochhammer_eval_nonneg (by linarith) n))
            (mul_nonneg (by positivity) (ascPochhammer_eval_pos (by norm_num) (n + 1)).le))
      · exact add_nonneg (ih (n - 1) (by omega) q)
          (mul_nonneg (sosKappa_nonneg q) (ih n (by omega) (q - 1)))
private theorem sosCoeff_even_zero (c : ℝ) (m : ℕ) : sosCoeff c (2 * m) 0 = 1 := by
  induction m with
  | zero => exact sosCoeff_zero_zero c
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, sosCoeff_subdiag c (2 * m) 0 (Nat.zero_le _),
      sosKappa_zero, zero_mul, add_zero, ih]
private theorem sosCoeff_one_one (c : ℝ) : sosCoeff c 1 1 = 2 * (c + 1) := by
  rw [sosCoeff_diag, sosCoeff_zero_zero, sosKappa_one]; simp; ring
private theorem sosCoeff_two_two (c : ℝ) : sosCoeff c 2 2 = 2 / 3 * c * (c - 1) := by
  rw [sosCoeff_diag, sosKappa_two, zero_mul, zero_add, show (ascPochhammer ℝ 1).eval c = c by simp,
    show (ascPochhammer ℝ 2).eval (1 / 2 : ℝ) = 3 / 4 by
      rw [ascPochhammer_eval_succ_right]; norm_num]; norm_num; ring
private theorem clear_two_denoms {a b u v w : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : u = v / b - w / (a * b)) : w = a * (v - b * u) := by
  have hm := congr_arg (fun x ↦ a * b * x) h
  have hL : a * b * (v / b - w / (a * b)) = a * v - w := by
    rw [mul_sub, show a * b * (v / b) = a * v * (b / b) by ring, div_self hb, mul_one,
      show a * b * (w / (a * b)) = w * ((a * b) / (a * b)) by ring,
      div_self (mul_ne_zero ha hb), mul_one]
  linarith
private theorem nat_sub_half_ne (m : ℕ) : (m : ℝ) - 1 / 2 ≠ 0 ∧ (m : ℝ) - 3 / 2 ≠ 0 :=
  ⟨by have h := odd_half_ne_zero ((m : ℤ) - 1); push_cast at h; convert h using 1; ring,
   by have h := odd_half_ne_zero ((m : ℤ) - 2); push_cast at h; convert h using 1; ring⟩
private theorem sosCoeff_subdiag' (c : ℝ) {n q : ℕ} (hn : 2 ≤ n) (hq : q ≤ n - 2) :
    sosCoeff c n q = sosCoeff c (n - 2) q + sosKappa q * sosCoeff c (n - 1) (q - 1) := by
  have h := sosCoeff_subdiag c (n - 2) q hq
  rwa [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at h
private theorem sosCoeff_star (c : ℝ) :
    ∀ n q : ℕ, 2 ≤ n → q ≤ n - 2 → (n - q) % 2 = 0 →
      ((q : ℝ) + 1) * sosCoeff c (n - 1) (q + 1) =
        (c + (n : ℝ) - 1) / ((q : ℝ) + 1 / 2) * sosCoeff c (n - 2) q -
        sosKappa q * ((((n - q) / 2 - 1 : ℕ) : ℝ) + 1) *
          ((((n - q) / 2 - 1 : ℕ) : ℝ) + c + 1 / 2) /
            (((q : ℝ) - 1 / 2) * ((q : ℝ) + 1 / 2)) * sosCoeff c (n - 1) (q - 1) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hn hqn hpar
    by_cases hq0 : q = 0
    · subst hq0
      simp only [Nat.cast_zero, zero_add, one_mul, sosKappa_zero, zero_mul, zero_div, sub_zero]
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 2 := ⟨n / 2 - 1, by omega⟩
      rw [show 2 * m + 2 - 2 = 2 * m by omega, sosCoeff_even_zero c m, mul_one,
        show 2 * m + 2 - 1 = 2 * m + 1 by omega]
      have haux : ∀ t : ℕ, sosCoeff c (2 * t + 1) 1 = 2 * (c + (2 * t + 2 : ℝ) - 1) := by
        intro t; induction t with
        | zero => rw [sosCoeff_one_one]; ring
        | succ t iht =>
          rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega,
            sosCoeff_subdiag c (2 * t + 1) 1 (by omega), iht, sosKappa_one, Nat.sub_self,
            show 2 * t + 1 + 1 = 2 * (t + 1) by omega, sosCoeff_even_zero c (t + 1)]
          push_cast; ring
      rw [haux m]; push_cast; ring
    · by_cases hqn2 : q = n - 2
      · by_cases hn3 : n = 3
        · subst hn3; obtain rfl : q = 1 := by omega
          rw [show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega, show 1 - 1 = 0 by omega,
            show 1 + 1 = 2 by omega, sosCoeff_two_two, sosCoeff_one_one, sosCoeff_even_zero c 1,
            sosKappa_one]; norm_num; ring
        · set m := n - 2; have hm2 : 2 ≤ m := (by omega); subst hqn2
          rw [show (n - m) / 2 - 1 = 0 by omega, show n - 1 = m + 1 by omega]
          have hdiag0 : sosCoeff c m m = sosKappa m * sosCoeff c (m - 1) (m - 1) +
              (c - 1) * (ascPochhammer ℝ (m - 1)).eval c /
                ((m ! : ℝ) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ)) := by
            have := sosCoeff_diag c (m - 1); rwa [show m - 1 + 1 = m by omega] at this
          have hsub : sosCoeff c (m + 1) (m - 1) = sosCoeff c (m - 1) (m - 1) +
              sosKappa (m - 1) * sosCoeff c m (m - 2) := by
            simpa [show m + 1 - 2 = m - 1 by omega, show m + 1 - 1 = m by omega,
              show m - 1 - 1 = m - 2 by omega] using
              sosCoeff_subdiag' c (n := m + 1) (q := m - 1) (by omega) (by omega)
          have hIH := ih (m + 1) (by omega) (m - 1) (by omega) (by omega) (by omega)
          rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega,
            show m - 1 + 1 = m by omega, show m - 1 - 1 = m - 2 by omega,
            show (m + 1 - (m - 1)) / 2 - 1 = 0 by omega, Nat.cast_sub (by omega : 1 ≤ m),
            Nat.cast_one] at hIH
          have hDrel : (c - 1) * (ascPochhammer ℝ m).eval c /
                (((m + 1)! : ℝ) * (ascPochhammer ℝ (m + 1)).eval (1 / 2 : ℝ)) =
              (c + (m : ℝ) - 1) / (((m : ℝ) + 1) * ((m : ℝ) + 1 / 2)) *
                ((c - 1) * (ascPochhammer ℝ (m - 1)).eval c /
                  ((m ! : ℝ) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ))) := by
            have hP1 : (ascPochhammer ℝ m).eval c =
                (ascPochhammer ℝ (m - 1)).eval c * (c + (m : ℝ) - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega]
              rw [ascPochhammer_eval_succ_right, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
              ring
            rw [hP1, show (ascPochhammer ℝ (m + 1)).eval (1 / 2 : ℝ) =
                (ascPochhammer ℝ m).eval (1 / 2 : ℝ) * ((m : ℝ) + 1 / 2) by
                rw [ascPochhammer_eval_succ_right]; ring,
              Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            field_simp [fac_ne m, (by positivity : ((m : ℝ) + 1) ≠ 0),
              (by positivity : (m : ℝ) + 1 / 2 ≠ 0), poch_ne (1 / 2 : ℝ) m (by norm_num)]
          have ⟨hne2, hne3⟩ := nat_sub_half_ne m
          have hIH' : sosKappa (m - 1) * (c + 1 / 2) * sosCoeff c m (m - 2) =
              ((m : ℝ) - 3 / 2) * ((c + (m : ℝ)) * sosCoeff c (m - 1) (m - 1) -
                ((m : ℝ) - 1 / 2) * ((m : ℝ) * sosCoeff c m m)) := by
            simp only [Nat.cast_zero, zero_add, mul_one] at hIH
            rw [show (m : ℝ) - 1 + 1 = (m : ℝ) by ring, show (m : ℝ) - 1 + 1 / 2 = (m : ℝ) - 1 / 2
                by ring, show (m : ℝ) - 1 - 1 / 2 = (m : ℝ) - 3 / 2 by ring,
              show c + ((m + 1 : ℕ) : ℝ) - 1 = c + (m : ℝ) by push_cast; ring] at hIH
            exact clear_two_denoms hne3 hne2 (by rw [hIH]; ring)
          rw [show (n : ℝ) = (m : ℝ) + 2 by exact_mod_cast (by omega : n = m + 2),
            sosCoeff_diag c m, hDrel, hsub, show (c - 1) * (ascPochhammer ℝ (m - 1)).eval c /
              ((m ! : ℝ) * (ascPochhammer ℝ m).eval (1 / 2 : ℝ)) =
              sosCoeff c m m - sosKappa m * sosCoeff c (m - 1) (m - 1) by linarith [hdiag0]]
          simp only [Nat.cast_zero, zero_add, mul_one]
          rw [show sosKappa m * (c + 1 / 2) / (((m : ℝ) - 1 / 2) * ((m : ℝ) + 1 / 2)) *
                (sosCoeff c (m - 1) (m - 1) + sosKappa (m - 1) * sosCoeff c m (m - 2)) =
              sosKappa m / (((m : ℝ) - 1 / 2) * ((m : ℝ) + 1 / 2)) *
                ((c + 1 / 2) * sosCoeff c (m - 1) (m - 1) +
                  sosKappa (m - 1) * (c + 1 / 2) * sosCoeff c m (m - 2)) by ring,
            hIH', sosKappa_of_ne_zero (by omega : m + 1 ≠ 0), sosKappa_of_ne_zero (by omega)]
          set D1 := (m : ℝ) + 1 / 2; set D2 := (m : ℝ) - 1 / 2; set D3 := (m : ℝ) - 3 / 2
          rw [show ((m + 1 : ℕ) : ℝ) - 1 / 2 = D1 by simp only [D1]; push_cast; ring,
            show ((m + 1 : ℕ) : ℝ) - 3 / 2 = D2 by simp only [D2]; push_cast; ring,
            show ((m + 1 : ℕ) : ℝ) - 2 = (m : ℝ) - 1 by push_cast; ring]
          field_simp [(by positivity : (m : ℝ) + 1 / 2 ≠ 0), hne2, hne3,
            (by positivity : ((m : ℝ) + 1) ≠ 0)]; simp only [D2, D3]; ring
      · set k := (n - q) / 2 - 1; have hk1 : 1 ≤ k := (by omega)
        have hsub1 : sosCoeff c (n - 1) (q + 1) = sosCoeff c (n - 3) (q + 1) +
            sosKappa (q + 1) * sosCoeff c (n - 2) q := by
          simpa [show n - 1 - 2 = n - 3 by omega, show n - 1 - 1 = n - 2 by omega] using
            sosCoeff_subdiag' c (n := n - 1) (q := q + 1) (by omega) (by omega)
        have hsub2 : sosCoeff c (n - 2) q =
            sosCoeff c (n - 4) q + sosKappa q * sosCoeff c (n - 3) (q - 1) := by
          simpa [show n - 2 - 2 = n - 4 by omega, show n - 2 - 1 = n - 3 by omega] using
            sosCoeff_subdiag' c (n := n - 2) (q := q) (by omega) (by omega)
        have hsub3 : sosCoeff c (n - 1) (q - 1) = sosCoeff c (n - 3) (q - 1) +
            sosKappa (q - 1) * sosCoeff c (n - 2) (q - 2) := by
          simpa [show n - 1 - 2 = n - 3 by omega, show n - 1 - 1 = n - 2 by omega,
            show q - 1 - 1 = q - 2 by omega] using
            sosCoeff_subdiag' c (n := n - 1) (q := q - 1) (by omega) (by omega)
        have hIH1 := ih (n - 2) (by omega) q (by omega) (by omega) (by omega)
        have hIH2 := ih (n - 1) (by omega) (q - 1) (by omega) (by omega) (by omega)
        rw [show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega,
          show (n - 2 - q) / 2 - 1 = k - 1 by omega, Nat.cast_sub hk1, Nat.cast_one,
          show ((n - 2 : ℕ) : ℝ) = (q : ℝ) + 2 * (k : ℝ) by
            exact_mod_cast (by omega : n - 2 = q + 2 * k)] at hIH1
        rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega,
          show q - 1 + 1 = q by omega, show q - 1 - 1 = q - 2 by omega,
          show (n - 1 - (q - 1)) / 2 - 1 = k by omega, Nat.cast_sub (by omega : 1 ≤ q),
          Nat.cast_one, show ((n - 1 : ℕ) : ℝ) = (q : ℝ) + 2 * (k : ℝ) + 1 by
            exact_mod_cast (by omega : n - 1 = q + 2 * k + 1)] at hIH2
        have ⟨hqm1_ne, hqm3_ne⟩ := nat_sub_half_ne q
        have hIH2' : sosKappa (q - 1) * ((k : ℝ) + 1) * ((k : ℝ) + c + 1 / 2) *
            sosCoeff c (n - 2) (q - 2) =
            ((q : ℝ) - 3 / 2) * ((c + (q : ℝ) + 2 * (k : ℝ)) * sosCoeff c (n - 3) (q - 1) -
              ((q : ℝ) - 1 / 2) * ((q : ℝ) * sosCoeff c (n - 2) q)) := by
          rw [show (q : ℝ) - 1 + 1 = (q : ℝ) by ring, show (q : ℝ) - 1 + 1 / 2 = (q : ℝ) - 1 / 2
              by ring, show (q : ℝ) - 1 - 1 / 2 = (q : ℝ) - 3 / 2 by ring,
            show c + ((q : ℝ) + 2 * (k : ℝ) + 1) - 1 = c + (q : ℝ) + 2 * (k : ℝ) by ring] at hIH2
          exact clear_two_denoms hqm3_ne hqm1_ne (by rw [hIH2]; ring)
        rw [show sosCoeff c (n - 4) q =
            sosCoeff c (n - 2) q - sosKappa q * sosCoeff c (n - 3) (q -
              1) by linarith [hsub2]] at hIH1
        rw [hsub1, mul_add, hIH1, hsub3, show (n : ℝ) = (q : ℝ) + 2 * (k : ℝ) + 2 by
            exact_mod_cast (by omega : n = q + 2 * k + 2),
          show sosKappa q * ((k : ℝ) + 1) * ((k : ℝ) + c + 1 / 2) /
              (((q : ℝ) - 1 / 2) * ((q : ℝ) + 1 / 2)) *
              (sosCoeff c (n - 3) (q - 1) + sosKappa (q - 1) * sosCoeff c (n - 2) (q - 2)) =
            sosKappa q / (((q : ℝ) - 1 / 2) * ((q : ℝ) + 1 / 2)) *
              (((k : ℝ) + 1) * ((k : ℝ) + c + 1 / 2) * sosCoeff c (n - 3) (q - 1) +
                sosKappa (q - 1) * ((k : ℝ) + 1) * ((k : ℝ) + c + 1 / 2) *
                  sosCoeff c (n - 2) (q - 2)) by ring,
          hIH2', sosKappa_of_ne_zero (by omega : q + 1 ≠ 0), sosKappa_of_ne_zero hq0]
        set D1 := (q : ℝ) + 1 / 2; set D2 := (q : ℝ) - 1 / 2; set D3 := (q : ℝ) - 3 / 2
        rw [show ((q + 1 : ℕ) : ℝ) - 1 / 2 = D1 by simp only [D1]; push_cast; ring,
          show ((q + 1 : ℕ) : ℝ) - 3 / 2 = D2 by simp only [D2]; push_cast; ring,
          show ((q + 1 : ℕ) : ℝ) - 2 = (q : ℝ) - 1 by push_cast; ring]
        field_simp [(by positivity : (q : ℝ) + 1 / 2 ≠ 0), hqm1_ne, hqm3_ne]
        simp only [D2, D3]; ring

/-! ### Step 5: PDE for `sosPoly` and `gasperCriticalPoly` -/

private noncomputable def sosPoly (c : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ q ∈ range (n + 1), C (sosCoeff c n q) * sosBasis c q ((n - q) / 2)
private theorem sosPoly_zero (c : ℝ) : sosPoly c 0 = 1 := by
  simp [sosPoly, sosCoeff_zero_zero, sosBasis_zero_k]
private theorem sosPoly_one (c : ℝ) : sosPoly c 1 = C (2 * c * (c + 1)) * X := by
  rw [sosPoly, sum_range_succ, sum_range_succ, range_zero, sum_empty, zero_add,
    sosCoeff_eq_zero_of_odd c (n := 1) (q := 0) (by decide), map_zero, zero_mul, zero_add,
    Nat.sub_self, Nat.zero_div, sosCoeff_one_one, sosBasis_zero_k, ascPochhammer_one, eval_X,
    pow_one, ← mul_assoc, ← map_mul]
  congr 2; ring
private theorem natDegree_gasperCriticalPoly_le (c : ℝ) (n : ℕ) :
    (gasperCriticalPoly c n).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun r hr ↦
    (natDegree_C_mul_le _ _).trans
      ((natDegree_X_pow_le r).trans (Nat.lt_succ_iff.mp (mem_range.mp hr)))
private theorem sosPoly_pde (c : ℝ) (m : ℕ) :
    (C ((m + 2 : ℕ) : ℝ) * sosPoly c (m + 2) - xDeriv (sosPoly c (m + 2))) +
      C 2 * xDeriv (sosPoly c (m + 1)) -
      (C ((m : ℝ) + 2 * c) * sosPoly c m + xDeriv (sosPoly c m)) = 0 := by
  have hxpow : ∀ n : ℕ, C (n : ℝ) * sosBasis c n 0 - xDeriv (sosBasis c n 0) = 0 := fun n ↦ by
    rw [sosBasis_zero_k, xDeriv_C_mul, xDeriv_X_pow]; ring
  let L : ℕ → ℝ[X] := fun q ↦
    C ((m + 2 : ℕ) : ℝ) * sosBasis c q ((m + 2 - q) / 2) - xDeriv (sosBasis c q ((m + 2 - q) / 2))
  have hL2 : C ((m + 2 : ℕ) : ℝ) * sosPoly c (m + 2) - xDeriv (sosPoly c (m + 2)) =
      (∑ q ∈ range (m + 1), C (sosCoeff c m q) * L q) +
      ∑ q ∈ range (m + 1), C (sosKappa q * sosCoeff c (m + 1) (q - 1)) * L q := by
    rw [sosPoly, mul_sum, xDeriv_sum, ← sum_sub_distrib, sum_range_succ, sum_range_succ,
      Nat.sub_self, Nat.zero_div]; simp only [xDeriv_C_mul]
    rw [show C ((m + 2 : ℕ) : ℝ) * (C (sosCoeff c (m + 2) (m + 2)) * sosBasis c (m + 2) 0) -
          C (sosCoeff c (m + 2) (m + 2)) * xDeriv (sosBasis c (m + 2) 0) =
        C (sosCoeff c (m + 2) (m + 2)) * (C ((m + 2 : ℕ) : ℝ) * sosBasis c (m + 2) 0 -
          xDeriv (sosBasis c (m + 2) 0)) by ring, hxpow, mul_zero, add_zero,
      sosCoeff_eq_zero_of_odd c (n := m + 2) (q := m + 1) (by omega), map_zero, zero_mul, mul_zero,
      zero_mul, sub_zero, add_zero, ← sum_add_distrib]
    exact sum_congr rfl fun q hq ↦ by
      rw [sosCoeff_subdiag c m q (Nat.lt_succ_iff.mp (mem_range.mp hq)), map_add]; dsimp [L]; ring
  have hshift : ∑ q ∈ range (m + 1), C (sosKappa q * sosCoeff c (m + 1) (q - 1)) * L q =
      ∑ q' ∈ range (m + 2), C (sosCoeff c (m + 1) q') * (C (sosKappa (q' + 1)) * L (q' + 1)) := by
    rw [sum_range_succ' _ m, sosKappa_zero, zero_mul, map_zero, zero_mul, add_zero,
      sum_range_succ _ (m + 1), sum_range_succ _ m, show L (m + 1 + 1) = 0 by
        simp only [L, Nat.sub_self, Nat.zero_div]; exact hxpow _, mul_zero, mul_zero, add_zero,
      sosCoeff_eq_zero_of_odd c (n := m + 1) (q := m) (by omega), map_zero, zero_mul, add_zero]
    exact sum_congr rfl fun q' _ ↦ by rw [Nat.add_sub_cancel, map_mul]; ring
  have hPartA : (∑ q ∈ range (m + 1), C (sosCoeff c m q) * L q) -
      (C ((m : ℝ) + 2 * c) * sosPoly c m + xDeriv (sosPoly c m)) = ∑ q ∈ range (m + 1),
      if (m - q) % 2 = 0 then C (sosCoeff c m q * (-2 * (c + (m : ℝ) + 1) / ((q : ℝ) + 1 / 2) *
        ((ascPochhammer ℝ ((m - q) / 2 + q + 1)).eval c / (((m - q) / 2)! : ℝ)))) *
        crossBasis c ((m - q) / 2) q else 0 := by
    rw [sosPoly, mul_sum, xDeriv_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun q hq ↦ ?_
    have hqm : q ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hq)
    by_cases hpar : (m - q) % 2 = 0
    · simp only [hpar, ↓reduceIte, L]; set k := (m - q) / 2
      have hmR : (m : ℝ) = 2 * (k : ℝ) + (q : ℝ) := by exact_mod_cast (by omega : m = 2 * k + q)
      rw [show (m + 2 - q) / 2 = k + 1 by omega, show ((m + 2 : ℕ) : ℝ) = 2 * (k : ℝ) + (q : ℝ) + 2
          by push_cast; linarith, show (m : ℝ) + 2 * c = 2 * (k : ℝ) + (q : ℝ) + 2 * c by linarith,
        show c + (m : ℝ) + 1 = c + 2 * (k : ℝ) + (q : ℝ) + 1 by linarith, xDeriv_C_mul]
      linear_combination C (sosCoeff c m q) * identity1 c q k +
        crossBasis c k q * (map_mul C (sosCoeff c m q) _).symm
    · simp only [hpar, ↓reduceIte, sosCoeff_eq_zero_of_odd c hpar, map_zero, zero_mul, mul_zero,
        xDeriv, add_zero, sub_zero]
  let S1 : ℕ → ℝ[X] := fun q ↦ if (m - q) % 2 = 0 then C (sosCoeff c (m + 1) (q + 1) * (2 *
    ((q : ℝ) + 1) * ((ascPochhammer ℝ ((m - q) / 2 + q + 1)).eval c / (((m - q) / 2)! : ℝ)))) *
    crossBasis c ((m - q) / 2) q else 0
  let S2 : ℕ → ℝ[X] := fun q ↦ if (m - q) % 2 = 0 then C (sosCoeff c (m + 1) (q - 1) * (2 *
    sosKappa q * ((((m - q) / 2 : ℕ) : ℝ) + 1) * ((ascPochhammer ℝ ((m - q) / 2 + q + 1)).eval c /
      (((m - q) / 2)! : ℝ)) * ((((m - q) / 2 : ℕ) : ℝ) + c + 1 / 2) /
      (((q : ℝ) - 1 / 2) * ((q : ℝ) + 1 / 2)))) * crossBasis c ((m - q) / 2) q else 0
  have hPartB : (∑ q' ∈ range (m + 2), C (sosCoeff c (m + 1) q') *
        (C (sosKappa (q' + 1)) * L (q' + 1))) + C 2 * xDeriv (sosPoly c (m + 1)) =
      (∑ q ∈ range (m + 1), S1 q) + ∑ q ∈ range (m + 1), S2 q := by
    have hstep : (∑ q' ∈ range (m + 2), C (sosCoeff c (m + 1) q') *
          (C (sosKappa (q' + 1)) * L (q' + 1))) + C 2 * xDeriv (sosPoly c (m + 1)) =
        (∑ q' ∈ range (m + 2), if (m + 1 - q') % 2 = 0 ∧ 1 ≤ q' then S1 (q' - 1) else 0) +
        (∑ q' ∈ range (m + 2), if (m + 1 - q') % 2 = 0 ∧ 1 ≤ (m + 1 - q') / 2 then S2 (q' + 1)
          else 0) := by
      rw [sosPoly, xDeriv_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun q' hq' ↦ ?_
      have hq'm : q' ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hq')
      by_cases hpar : (m + 1 - q') % 2 = 0
      · set k' := (m + 1 - q') / 2
        have hcast : ((m + 2 : ℕ) : ℝ) = 2 * (k' : ℝ) + ((q' + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m + 2 = 2 * k' + (q' + 1))
        have hid := identity2 c (by omega : 1 ≤ q' + 1) k'; rw [Nat.add_sub_cancel] at hid
        simp only [L, show m + 2 - (q' + 1) = m + 1 - q' by omega, xDeriv_C_mul]
        rw [show C (sosCoeff c (m + 1) q') * (C (sosKappa (q' + 1)) * (C ((m + 2 : ℕ) : ℝ) *
              sosBasis c (q' + 1) k' - xDeriv (sosBasis c (q' + 1) k'))) +
            C 2 * (C (sosCoeff c (m + 1) q') * xDeriv (sosBasis c q' k')) =
            C (sosCoeff c (m + 1) q') * (C (sosKappa (q' + 1)) *
              (C (2 * (k' : ℝ) + ((q' + 1 : ℕ) : ℝ)) * sosBasis c (q' + 1) k' -
                xDeriv (sosBasis c (q' + 1) k')) + C 2 * xDeriv (sosBasis c q' k')) by
          rw [hcast]; ring, hid, mul_add]; congr 1
        · by_cases hq1 : 1 ≤ q'
          · simp only [S1, hpar, hq1, and_self, ↓reduceIte, show 2 ≤ q' + 1 by omega,
              show m - (q' - 1) = m + 1 - q' by omega, show q' - 1 + 1 = q' by omega,
              show k' + (q' + 1) - 1 = k' + (q' - 1) + 1 by omega,
              show q' + 1 - 2 = q' - 1 by omega, ← mul_assoc, ← map_mul]
            congr 2; rw [Nat.cast_sub hq1, Nat.cast_one]; push_cast; ring
          · simp only [hpar, hq1, and_false, ↓reduceIte, show ¬(2 ≤ q' + 1) by omega, mul_zero]
        · by_cases hk1 : 1 ≤ k'
          · simp only [S2, hpar, hk1, and_self, ↓reduceIte, show (m - (q' + 1)) % 2 = 0 by omega,
              show (m - (q' + 1)) / 2 = k' - 1 by omega, show q' + 1 - 1 = q' by omega,
              show k' + (q' + 1) = k' - 1 + (q' + 1) + 1 by omega, ← mul_assoc, ← map_mul]
            congr 2; rw [Nat.cast_sub hk1, Nat.cast_one]; push_cast; ring
          · simp only [hpar, hk1, and_false, ↓reduceIte, mul_zero]
      · simp only [hpar, false_and, ↓reduceIte, sosCoeff_eq_zero_of_odd c hpar, map_zero,
          zero_mul, xDeriv, mul_zero, add_zero]
    rw [hstep]; congr 1
    · rw [sum_range_succ' _ (m + 1)]
      simp only [Nat.not_le.mpr Nat.zero_lt_one, and_false, ↓reduceIte, add_zero]
      refine sum_congr rfl fun q _ ↦ ?_
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, and_true, Nat.add_sub_cancel,
        show m + 1 - (q + 1) = m - q by omega]
      by_cases hp : (m - q) % 2 = 0 <;> simp [S1, hp]
    · rw [sum_range_succ' _ m, show S2 0 = 0 by simp [S2, sosKappa_zero], add_zero,
        sum_range_succ _ (m + 1), sum_range_succ _ m]
      simp only [Nat.sub_self, Nat.zero_div, Nat.not_le.mpr Nat.zero_lt_one, and_false, ↓reduceIte,
        add_zero, show ¬((m + 1 - m) % 2 = 0 ∧ 1 ≤ (m + 1 - m) / 2) by omega]
      refine sum_congr rfl fun q' hq' ↦ ?_
      have hq'm : q' < m := mem_range.mp hq'
      by_cases hp : (m - (q' + 1)) % 2 = 0
      · simp only [show (m + 1 - q') % 2 = 0 ∧ 1 ≤ (m + 1 - q') / 2 by omega, and_self, ↓reduceIte]
      · simp only [show ¬((m + 1 - q') % 2 = 0 ∧ 1 ≤ (m + 1 - q') / 2) by omega, ↓reduceIte, S2, hp]
  rw [show (C ((m + 2 : ℕ) : ℝ) * sosPoly c (m + 2) - xDeriv (sosPoly c (m + 2))) + C 2 *
        xDeriv (sosPoly c (m + 1)) - (C ((m : ℝ) + 2 * c) * sosPoly c m + xDeriv (sosPoly c m)) =
      ((∑ q ∈ range (m + 1), C (sosCoeff c m q) * L q) - (C ((m : ℝ) + 2 * c) * sosPoly c m +
        xDeriv (sosPoly c m))) + ((∑ q' ∈ range (m + 2), C (sosCoeff c (m + 1) q') *
        (C (sosKappa (q' + 1)) * L (q' + 1))) + C 2 * xDeriv (sosPoly c (m + 1))) by
      rw [hL2, hshift]; ring, hPartA, hPartB, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_eq_zero fun q hq ↦ ?_
  have hqm : q ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hq)
  by_cases hpar : (m - q) % 2 = 0
  · simp only [S1, S2, hpar, ↓reduceIte]
    have hstar := sosCoeff_star c (m + 2) q (by omega) (by omega) (by omega)
    rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
      show (m + 2 - q) / 2 - 1 = (m - q) / 2 by omega,
      show c + ((m + 2 : ℕ) : ℝ) - 1 = c + (m : ℝ) + 1 by push_cast; ring] at hstar
    set P := (ascPochhammer ℝ ((m - q) / 2 + q + 1)).eval c / (((m - q) / 2)! : ℝ)
    have hcoeff : sosCoeff c m q * (-2 * (c + (m : ℝ) + 1) / ((q : ℝ) + 1 / 2) * P) +
        (sosCoeff c (m + 1) (q + 1) * (2 * ((q : ℝ) + 1) * P) +
        sosCoeff c (m + 1) (q - 1) * (2 * sosKappa q * ((((m - q) / 2 : ℕ) : ℝ) + 1) * P *
          ((((m - q) / 2 : ℕ) : ℝ) + c + 1 / 2) / (((q : ℝ) - 1 / 2) * ((q : ℝ) + 1 / 2)))) = 0 :=
      by linear_combination 2 * P * hstar
    rw [← add_mul, ← add_mul, ← map_add, ← map_add, hcoeff, map_zero, zero_mul]
  · simp [S1, S2, hpar]
private noncomputable def gasperTerm (c : ℝ) (r M j : ℕ) : ℝ :=
  (ascPochhammer ℝ (M - j)).eval c / ((M - j)! : ℝ) *
    ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval (c + 2 * (r : ℝ)) / (j ! : ℝ))
private noncomputable def gasperInner (c : ℝ) (r N : ℕ) : ℝ :=
  ∑ j ∈ range (N + 1), gasperTerm c r N j
private theorem coeff_gasperCriticalPoly (c : ℝ) (n r : ℕ) :
    (gasperCriticalPoly c n).coeff r =
      if r ≤ n then
        (ascPochhammer ℝ (2 * r)).eval c /
          ((ascPochhammer ℝ r).eval (1 / 2 : ℝ) * (r ! : ℝ)) * gasperInner c r (n - r)
      else 0 := by
  rw [gasperCriticalPoly_def, coeff_sum_poly]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range,
    Nat.lt_succ_iff]
  split_ifs with hr
  · simp only [gasperInner, gasperTerm]; congr 1; exact sum_congr rfl fun j _ ↦ by ring
  · rfl
private theorem gasperInner_zero (c : ℝ) (r : ℕ) : gasperInner c r 0 = 1 := by
  simp [gasperInner, gasperTerm]
private theorem gasperInner_one (c : ℝ) (r : ℕ) : gasperInner c r 1 = -(2 * (r : ℝ)) := by
  simp only [gasperInner, gasperTerm, sum_range_succ, range_zero, sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    ascPochhammer_zero, ascPochhammer_one, eval_one, eval_X, pow_zero, pow_one, div_one,
    one_mul, mul_one]; ring
private theorem gasperInner_shift (c : ℝ) (r M : ℕ) :
    (∑ j ∈ range (M + 2), ((M + 1 - j : ℕ) : ℝ) * gasperTerm c r (M + 1) j) =
      (∑ j ∈ range (M + 1), (c + ((M - j : ℕ) : ℝ)) * gasperTerm c r M j) ∧
    (∑ j ∈ range (M + 2), (j : ℝ) * gasperTerm c r (M + 1) j) =
      (∑ j ∈ range (M + 1), -(c + 2 * (r : ℝ) + (j : ℝ)) * gasperTerm c r M j) := by
  constructor
  · rw [sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hj)
    simp only [gasperTerm]
    rw [show M + 1 - j = (M - j) + 1 by omega, ascPochhammer_eval_succ_right, Nat.factorial_succ,
      Nat.cast_mul]
    field_simp [fac_ne (M - j), (by positivity : (((M - j) + 1 : ℕ) : ℝ) ≠ 0)]
  · rw [sum_range_succ' _ (M + 1), Nat.cast_zero, zero_mul, add_zero]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [gasperTerm]
    rw [show M + 1 - (j + 1) = M - j by omega, ascPochhammer_eval_succ_right, Nat.factorial_succ,
      Nat.cast_mul, pow_succ]
    field_simp [fac_ne j, (by positivity : ((j + 1 : ℕ) : ℝ) ≠ 0)]
private theorem gasperInner_rec (c : ℝ) (r N : ℕ) :
    ((N + 2 : ℕ) : ℝ) * gasperInner c r (N + 2) + 2 * (r : ℝ) * gasperInner c r (N + 1) -
      ((N : ℝ) + 2 * c + 2 * (r : ℝ)) * gasperInner c r N = 0 := by
  have ⟨hA1, hA2⟩ := gasperInner_shift c r (N + 1)
  have ⟨hB1, hB2⟩ := gasperInner_shift c r N
  have h1 : ((N + 2 : ℕ) : ℝ) * gasperInner c r (N + 2) =
      ∑ j ∈ range (N + 2), (((N + 1 : ℕ) : ℝ) - 2 * (r : ℝ) - 2 * (j : ℝ)) *
        gasperTerm c r (N + 1) j := by
    have hsplit : ((N + 2 : ℕ) : ℝ) * gasperInner c r (N + 2) =
        (∑ j ∈ range (N + 1 + 2), ((N + 1 + 1 - j : ℕ) : ℝ) * gasperTerm c r (N + 2) j) +
        (∑ j ∈ range (N + 1 + 2), (j : ℝ) * gasperTerm c r (N + 2) j) := by
      rw [gasperInner, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      have hs : ((N + 2 - j : ℕ) : ℝ) + (j : ℝ) = ((N + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (Nat.lt_succ_iff.mp (mem_range.mp hj))
      linear_combination gasperTerm c r (N + 2) j * (-hs)
    rw [hsplit, hA1, hA2, ← sum_add_distrib]
    exact sum_congr rfl fun j hj ↦ by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hj))]; ring
  have h2 : ((N + 2 : ℕ) : ℝ) * gasperInner c r (N + 2) + 2 * (r : ℝ) * gasperInner c r (N + 1) =
      (∑ j ∈ range (N + 2), ((N + 1 - j : ℕ) : ℝ) * gasperTerm c r (N + 1) j) -
      (∑ j ∈ range (N + 2), (j : ℝ) * gasperTerm c r (N + 1) j) := by
    rw [h1, gasperInner, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j hj ↦ by
      rw [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hj))]; ring
  rw [h2, hB1, hB2, ← sum_sub_distrib, gasperInner, mul_sum, ← sum_sub_distrib]
  exact sum_eq_zero fun j hj ↦ by
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hj))]; ring
private theorem gasperCriticalPoly_pde (c : ℝ) (m : ℕ) :
    (C ((m + 2 : ℕ) : ℝ) * gasperCriticalPoly c (m + 2) - xDeriv (gasperCriticalPoly c (m + 2))) +
      C 2 * xDeriv (gasperCriticalPoly c (m + 1)) -
      (C ((m : ℝ) + 2 * c) * gasperCriticalPoly c m + xDeriv (gasperCriticalPoly c m)) = 0 := by
  ext r
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_xDeriv, coeff_zero, coeff_gasperCriticalPoly]
  by_cases hr0 : r ≤ m
  · simp only [show r ≤ m + 2 by omega, show r ≤ m + 1 by omega, hr0, ↓reduceIte]
    set N := m - r
    have hmR : (m : ℝ) = (N : ℝ) + (r : ℝ) := by exact_mod_cast (by omega : m = N + r)
    have h1 : ((m + 2 : ℕ) : ℝ) - (r : ℝ) = ((N + 2 : ℕ) : ℝ) := by push_cast; linarith
    rw [show m + 2 - r = N + 2 by omega, show m + 1 - r = N + 1 by omega]
    set A := (ascPochhammer ℝ (2 * r)).eval c / ((ascPochhammer ℝ r).eval (1 / 2 : ℝ) * (r ! : ℝ))
    linear_combination A * gasperInner_rec c r N + A * gasperInner c r (N + 2) * h1 -
      A * gasperInner c r N * hmR
  · by_cases hr1 : r ≤ m + 1
    · obtain rfl : r = m + 1 := by omega
      simp only [show m + 1 ≤ m + 2 by omega, le_rfl, hr0, ↓reduceIte, mul_zero, add_zero,
        sub_zero, show m + 2 - (m + 1) = 1 by omega, Nat.sub_self, gasperInner_one,
        gasperInner_zero]; push_cast; ring
    · by_cases hr2 : r ≤ m + 2
      · obtain rfl : r = m + 2 := by omega
        simp only [le_rfl, hr1, hr0, ↓reduceIte, mul_zero, add_zero, sub_zero]; ring
      · simp [hr2, hr1, hr0]

/-! ### Step 6: Beta functional, algebraic orthogonality, and uniqueness -/

private noncomputable def betaFunc (c : ℝ) (P : ℝ[X]) : ℝ :=
  ∑ r ∈ Finset.range (P.natDegree + 1),
    P.coeff r * ((ascPochhammer ℝ r).eval (1 / 2 : ℝ) / (ascPochhammer ℝ r).eval (c + 1))
private theorem betaFunc_eq_sum_of_natDegree_le (c : ℝ) {P : ℝ[X]} {N : ℕ} (hN : P.natDegree ≤ N) :
    betaFunc c P = ∑ r ∈ Finset.range (N + 1),
      P.coeff r * ((ascPochhammer ℝ r).eval (1 / 2 : ℝ) / (ascPochhammer ℝ r).eval (c + 1)) := by
  rw [betaFunc]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun r _ hr ↦ ?_
  rw [coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range] using hr), zero_mul]
private theorem betaFunc_add (c : ℝ) (P Q : ℝ[X]) :
    betaFunc c (P + Q) = betaFunc c P + betaFunc c Q := by
  rw [betaFunc_eq_sum_of_natDegree_le c (natDegree_add_le P Q),
    betaFunc_eq_sum_of_natDegree_le c (le_max_left P.natDegree Q.natDegree),
    betaFunc_eq_sum_of_natDegree_le c (le_max_right P.natDegree Q.natDegree),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ by rw [coeff_add, add_mul]
private theorem betaFunc_C_mul (c a : ℝ) (P : ℝ[X]) :
    betaFunc c (C a * P) = a * betaFunc c P := by
  rw [betaFunc_eq_sum_of_natDegree_le c (natDegree_C_mul_le a P), betaFunc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by rw [coeff_C_mul, mul_assoc]
private theorem betaFunc_sub (c : ℝ) (P Q : ℝ[X]) :
    betaFunc c (P - Q) = betaFunc c P - betaFunc c Q := by
  rw [sub_eq_add_neg, betaFunc_add, show -Q = C (-1) * Q by simp, betaFunc_C_mul]; ring
private theorem betaFunc_sum {ι : Type*} (c : ℝ) (s : Finset ι) (f : ι → ℝ[X]) :
    betaFunc c (∑ i ∈ s, f i) = ∑ i ∈ s, betaFunc c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [betaFunc]
  | insert a s ha ih => simp [Finset.sum_insert ha, betaFunc_add, ih]
private theorem betaFunc_X_pow (c : ℝ) (n : ℕ) :
    betaFunc c (X ^ n) =
      (ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (ascPochhammer ℝ n).eval (c + 1) := by
  rw [betaFunc_eq_sum_of_natDegree_le c (natDegree_X_pow_le n)]; simp [coeff_X_pow]
private theorem betaFunc_X_pow_pos {c : ℝ} (hc : 0 < c) (n : ℕ) : 0 < betaFunc c (X ^ n) :=
  betaFunc_X_pow c n ▸ div_pos (ascPochhammer_eval_pos (by norm_num) n)
    (ascPochhammer_eval_pos (by linarith) n)
private theorem sum_alt_choose_succ (m : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ range (m + 2), (-1 : ℝ) ^ r * ((m + 1).choose r : ℝ) * f r =
      ∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * (m.choose r : ℝ) * (f r - f (r + 1)) := by
  have h1 := sum_range_succ' (fun r ↦ (-1 : ℝ) ^ r * (m.choose r : ℝ) * f r) (m + 1)
  rw [sum_range_succ] at h1
  simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero, pow_zero,
    Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul] at h1
  have h2 : ∑ r ∈ range (m + 2), (-1 : ℝ) ^ r * ((m + 1).choose r : ℝ) * f r =
      (∑ r ∈ range (m + 1), (-1 : ℝ) ^ (r + 1) * (m.choose (r + 1) : ℝ) * f (r + 1)) -
      (∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * (m.choose r : ℝ) * f (r + 1)) + f 0 := by
    rw [sum_range_succ' _ (m + 1)]; simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one,
      mul_one, one_mul]; congr 1; rw [← sum_sub_distrib]
    exact sum_congr rfl fun r _ ↦ by rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]; ring
  have hsub : ∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * (m.choose r : ℝ) * (f r - f (r + 1)) =
      (∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * (m.choose r : ℝ) * f r) -
      (∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * (m.choose r : ℝ) * f (r + 1)) := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun r _ ↦ by ring
  linarith
private theorem sum_alt_choose_mul_pow_eq_zero :
    ∀ m d : ℕ, d < m →
      ∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * (m.choose r : ℝ) * (r : ℝ) ^ d = 0 := by
  intro m; induction m with
  | zero => intro d hd; omega
  | succ m ih =>
    intro d hd; rw [sum_alt_choose_succ]
    have hbin : ∀ r : ℕ, (r : ℝ) ^ d - ((r + 1 : ℕ) : ℝ) ^ d =
        ∑ k ∈ range d, -(d.choose k : ℝ) * (r : ℝ) ^ k := fun r ↦ by
      rw [Nat.cast_add, Nat.cast_one, add_pow, sum_range_succ, Nat.choose_self, Nat.cast_one,
        one_pow, mul_one, mul_one, add_comm _ ((r : ℝ) ^ d), sub_add_eq_sub_sub, sub_self,
        zero_sub, ← sum_neg_distrib]
      exact sum_congr rfl fun k _ ↦ by rw [one_pow]; ring
    simp_rw [hbin, mul_sum]; rw [sum_comm]; refine sum_eq_zero fun k hk ↦ ?_
    have hfact : ∑ r ∈ range (m + 1),
        (-1 : ℝ) ^ r * (m.choose r : ℝ) * (-(d.choose k : ℝ) * (r : ℝ) ^ k) =
        -(d.choose k : ℝ) * ∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * (m.choose r : ℝ) * (r : ℝ) ^ k := by
      rw [mul_sum]; exact sum_congr rfl fun r _ ↦ by ring
    rw [hfact, ih k (by have := mem_range.mp hk; omega), mul_zero]
private theorem sum_alt_choose_mul_poly_eq_zero (m : ℕ) (P : ℝ[X])
    (hP : ∀ d, m ≤ d → P.coeff d = 0) :
    ∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * (m.choose r : ℝ) * P.eval (r : ℝ) = 0 := by
  have heval : ∀ r : ℕ, P.eval (r : ℝ) = ∑ d ∈ range m, P.coeff d * (r : ℝ) ^ d := fun r ↦ by
    rw [eval_eq_sum_range]
    by_cases hdeg : P.natDegree + 1 ≤ m
    · exact sum_subset (range_mono hdeg) fun d _ hd ↦ by
        rw [coeff_eq_zero_of_natDegree_lt (by simpa [mem_range] using hd), zero_mul]
    · exact (sum_subset (range_mono (by omega)) fun d _ hd ↦ by
        rw [hP d (by simpa [mem_range] using hd), zero_mul]).symm
  simp_rw [heval, mul_sum]; rw [sum_comm]; refine sum_eq_zero fun d hd ↦ ?_
  have hfact : ∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * (m.choose r : ℝ) * (P.coeff d * (r : ℝ) ^ d) =
      P.coeff d * ∑ r ∈ range (m + 1), (-1 : ℝ) ^ r * (m.choose r : ℝ) * (r : ℝ) ^ d := by
    rw [mul_sum]; exact sum_congr rfl fun r _ ↦ by ring
  rw [hfact, sum_alt_choose_mul_pow_eq_zero m d (mem_range.mp hd), mul_zero]
private theorem sum_alt_choose_div (x : ℝ) (k : ℕ) (hx : 0 < x) :
    ∑ r ∈ range (k + 1), (-1 : ℝ) ^ r * (k.choose r : ℝ) / (x + (r : ℝ)) =
      (k ! : ℝ) / (ascPochhammer ℝ (k + 1)).eval x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hsplit := sum_alt_choose_succ k (fun r ↦ (x + (r : ℝ))⁻¹)
    simp_rw [mul_sub, ← div_eq_mul_inv, sum_sub_distrib,
      show ∀ r : ℕ, x + ((r + 1 : ℕ) : ℝ) = x + 1 + (r : ℝ) by intro r; push_cast; ring] at hsplit
    rw [hsplit, ih x hx, ih (x + 1) (by linarith)]
    have hrel := ascPochhammer_shift x (k + 1)
    rw [Nat.factorial_succ, Nat.cast_mul, ascPochhammer_eval_succ_right x (k + 1)]
    field_simp [poch_ne x (k + 1) hx, poch_ne (x + 1) (k + 1) (by linarith), hx.ne',
      (by positivity : x + ((k + 1 : ℕ) : ℝ) ≠ 0)]
    push_cast at hrel ⊢; linear_combination -hrel
private theorem X_pow_mul_hyp2F1Poly (k : ℕ) (b d : ℝ) (s : ℕ) :
    X ^ s * hyp2F1Poly k b d =
      ∑ r ∈ range (k + 1), C ((hyp2F1Poly k b d).coeff r) * X ^ (s + r) := by
  have hF : hyp2F1Poly k b d = ∑ r ∈ range (k + 1), C ((hyp2F1Poly k b d).coeff r) * X ^ r := by
    conv_lhs => rw [hyp2F1Poly]
    exact sum_congr rfl fun r _ ↦ by rw [coeff_hyp2F1Poly]
  conv_lhs => rw [hF]
  rw [mul_sum]; exact sum_congr rfl fun r _ ↦ by rw [pow_add]; ring
private theorem betaFunc_X_pow_mul_hyp2F1Poly_eq_zero {c : ℝ} (hc : 0 < c) (q k' m : ℕ)
    (hm : m ≤ k') :
    betaFunc c (X ^ (q + m) *
      hyp2F1Poly (k' + 1) (((k' + 1 : ℕ) : ℝ) + (q : ℝ) + c) ((q : ℝ) + 1 / 2)) = 0 := by
  set F := hyp2F1Poly (k' + 1) (((k' + 1 : ℕ) : ℝ) + (q : ℝ) + c) ((q : ℝ) + 1 / 2)
  rw [X_pow_mul_hyp2F1Poly, betaFunc_sum]
  set P : ℝ[X] := (ascPochhammer ℝ m).comp (X + C ((q : ℝ) + 1 / 2)) *
    (ascPochhammer ℝ (k' - m)).comp (X + C (c + 1 + (q : ℝ) + (m : ℝ)))
  have hPdeg : ∀ d, k' + 1 ≤ d → P.coeff d = 0 := fun d hd ↦ coeff_eq_zero_of_natDegree_lt <|
    (natDegree_mul_le.trans (Nat.add_le_add (natDegree_ascPochhammer_comp_X_add_C _ _)
      (natDegree_ascPochhammer_comp_X_add_C _ _))).trans_lt (by omega)
  have hsum : ∑ r ∈ range (k' + 2), betaFunc c (C (F.coeff r) * X ^ (q + m + r)) =
      (ascPochhammer ℝ q).eval (1 / 2 : ℝ) /
        ((ascPochhammer ℝ q).eval (c + 1) * (ascPochhammer ℝ k').eval (c + 1 + (q : ℝ))) *
      ∑ r ∈ range (k' + 2), (-1 : ℝ) ^ r * ((k' + 1).choose r : ℝ) * P.eval (r : ℝ) := by
    rw [mul_sum]; refine sum_congr rfl fun r hr ↦ ?_
    have hrk : r ≤ k' + 1 := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [betaFunc_C_mul, betaFunc_X_pow, coeff_hyp2F1Poly,
      ascPochhammer_eval_neg_nat_eq_factorial hrk]
    have hchoose : ((k' + 1).choose r : ℝ) * (r ! : ℝ) * ((k' + 1 - r)! : ℝ) = ((k' + 1)! : ℝ) :=
      by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrk
    have h12 : (ascPochhammer ℝ (q + m + r)).eval (1 / 2 : ℝ) =
        (ascPochhammer ℝ q).eval (1 / 2 : ℝ) * (ascPochhammer ℝ r).eval ((q : ℝ) + 1 / 2) *
          (ascPochhammer ℝ m).eval ((r : ℝ) + ((q : ℝ) + 1 / 2)) := by
      rw [show q + m + r = (q + r) + m by omega, ascPochhammer_eval_add, ascPochhammer_eval_add,
        show (1 / 2 : ℝ) + (q : ℝ) = (q : ℝ) + 1 / 2 by ring,
        show (1 / 2 : ℝ) + ((q + r : ℕ) : ℝ) = (r : ℝ) + ((q : ℝ) + 1 / 2) by push_cast; ring]
    have hc_den : (ascPochhammer ℝ (q + m + r)).eval (c + 1) =
        (ascPochhammer ℝ q).eval (c + 1) * (ascPochhammer ℝ (m + r)).eval (c + 1 + (q : ℝ)) := by
      rw [show q + m + r = q + (m + r) by omega, ascPochhammer_eval_add]
    have hc_rel : (ascPochhammer ℝ k').eval (c + 1 + (q : ℝ)) *
          (ascPochhammer ℝ r).eval (((k' + 1 : ℕ) : ℝ) + (q : ℝ) + c) =
        (ascPochhammer ℝ (m + r)).eval (c + 1 + (q : ℝ)) *
          (ascPochhammer ℝ (k' - m)).eval ((r : ℝ) + (c + 1 + (q : ℝ) + (m : ℝ))) := by
      have h1 := ascPochhammer_eval_add (c + 1 + (q : ℝ)) k' r
      have h2 := ascPochhammer_eval_add (c + 1 + (q : ℝ)) (m + r) (k' - m)
      rw [show k' + r = (m + r) + (k' - m) by omega] at h1
      rw [h1] at h2; convert h2 using 2 <;> congr 1 <;> push_cast <;> ring
    rw [h12, hc_den, show P.eval (r : ℝ) = (ascPochhammer ℝ m).eval ((r : ℝ) + ((q : ℝ) + 1 / 2)) *
        (ascPochhammer ℝ (k' - m)).eval ((r : ℝ) + (c + 1 + (q : ℝ) + (m : ℝ))) by simp [P]]
    set P1 := (ascPochhammer ℝ r).eval ((q : ℝ) + 1 / 2); set P2 := (ascPochhammer ℝ q).eval (c + 1)
    set P3 := (ascPochhammer ℝ (m + r)).eval (c + 1 + (q : ℝ))
    set P4 := (ascPochhammer ℝ k').eval (c + 1 + (q : ℝ))
    set P6 := (ascPochhammer ℝ q).eval (1 / 2 : ℝ)
    set P7 := (ascPochhammer ℝ m).eval ((r : ℝ) + ((q : ℝ) + 1 / 2))
    set P8 := (ascPochhammer ℝ (k' - m)).eval ((r : ℝ) + (c + 1 + (q : ℝ) + (m : ℝ)))
    have h1 : P1 ≠ 0 := poch_ne _ r (by positivity); have h2 : P2 ≠ 0 := poch_ne _ q (by linarith)
    have h3 : P3 ≠ 0 := poch_ne _ _ (by positivity); have h4 : P4 ≠ 0 := poch_ne _ _ (by positivity)
    field_simp [h1, h2, h3, h4, fac_ne r, fac_ne (k' + 1 - r)]
    linear_combination P6 * P7 * (((k' + 1)! : ℝ) * hc_rel - P3 * P8 * hchoose)
  rw [hsum, sum_alt_choose_mul_poly_eq_zero (k' + 1) P hPdeg, mul_zero]
private theorem betaFunc_sosBasis {c : ℝ} (hc : 0 < c) (q k : ℕ) :
    betaFunc c (sosBasis c q k) =
      c / (c + 2 * (k : ℝ) + (q : ℝ)) * (ascPochhammer ℝ k).eval (c + 1 / 2) *
        (ascPochhammer ℝ q).eval (1 / 2 : ℝ) / (ascPochhammer ℝ k).eval ((q : ℝ) + 1 / 2) := by
  cases k with
  | zero =>
    rw [sosBasis_zero_k, betaFunc_C_mul, betaFunc_X_pow]
    simp only [Nat.cast_zero, mul_zero, add_zero, ascPochhammer_zero, eval_one, mul_one, div_one]
    have h1 := poch_ne (c + 1) q (by linarith)
    field_simp [h1, (by positivity : c + (q : ℝ) ≠ 0)]
    linear_combination (ascPochhammer ℝ q).eval (1 / 2 : ℝ) * ascPochhammer_shift c q
  | succ k' =>
    set k := k' + 1; set F := hyp2F1Poly k ((k : ℝ) + (q : ℝ) + c) ((q : ℝ) + 1 / 2)
    have hexp : sosBasis c q k = C ((ascPochhammer ℝ (k + q)).eval c / (k ! : ℝ)) *
        ∑ m ∈ range (k + 1), C (F.coeff m) * (X ^ (q + m) * F) := by
      rw [sosBasis, sq, mul_assoc (C _)]; congr 1; change X ^ q * (F * F) = _
      rw [← mul_assoc, X_pow_mul_hyp2F1Poly, sum_mul]; exact sum_congr rfl fun m _ ↦ by ring
    rw [hexp, betaFunc_C_mul, betaFunc_sum, sum_range_succ, sum_eq_zero fun m hm ↦ by
        rw [betaFunc_C_mul, betaFunc_X_pow_mul_hyp2F1Poly_eq_zero hc q k' m
          (Nat.lt_succ_iff.mp (mem_range.mp hm)), mul_zero], zero_add, betaFunc_C_mul]
    have htop : betaFunc c (X ^ (q + k) * F) =
        (ascPochhammer ℝ q).eval (1 / 2 : ℝ) /
          ((ascPochhammer ℝ q).eval (c + 1) * (ascPochhammer ℝ k').eval (c + 1 + (q : ℝ))) *
        ((-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (c + 1 / 2) *
          ((k ! : ℝ) / (ascPochhammer ℝ (k + 1)).eval (c + 1 + (q : ℝ) + (k' : ℝ)))) := by
      rw [X_pow_mul_hyp2F1Poly, betaFunc_sum]
      set P : ℝ[X] := (ascPochhammer ℝ k).comp (X + C ((q : ℝ) + 1 / 2))
      set a : ℝ := -(c + 1 + (q : ℝ) + (k' : ℝ))
      obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (show (P - C (P.eval a)).IsRoot a by simp [IsRoot])
      have hQdeg : ∀ d, k ≤ d → Q.coeff d = 0 := fun d hd ↦ by
        by_cases hQ0 : Q = 0
        · simp [hQ0]
        · apply coeff_eq_zero_of_natDegree_lt
          have := (natDegree_sub_le P (C (P.eval a))).trans
            (max_le (natDegree_ascPochhammer_comp_X_add_C _ _) (by simp))
          have : (P - C (P.eval a)).natDegree = 1 + Q.natDegree := by
            rw [hQ, natDegree_mul (X_sub_C_ne_zero a) hQ0, natDegree_X_sub_C]
          omega
      have hPa : P.eval a = (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (c + 1 / 2) := by
        simp only [P, eval_comp, eval_add, eval_X, eval_C]
        rw [show a + ((q : ℝ) + 1 / 2) = -(c + 1 / 2) - (k : ℝ) + 1 by
          simp only [a, k]; push_cast; ring, ascPochhammer_eval_neg_sub]
      have hsum : ∑ r ∈ range (k + 1), betaFunc c (C (F.coeff r) * X ^ (q + k + r)) =
          (ascPochhammer ℝ q).eval (1 / 2 : ℝ) /
            ((ascPochhammer ℝ q).eval (c + 1) * (ascPochhammer ℝ k').eval (c + 1 + (q : ℝ))) *
          (P.eval a * ∑ r ∈ range (k + 1),
              (-1 : ℝ) ^ r * (k.choose r : ℝ) / ((c + 1 + (q : ℝ) + (k' : ℝ)) + (r : ℝ)) +
            ∑ r ∈ range (k + 1), (-1 : ℝ) ^ r * (k.choose r : ℝ) * Q.eval (r : ℝ)) := by
        rw [mul_sum, ← sum_add_distrib, mul_sum]; refine sum_congr rfl fun r hr ↦ ?_
        have hrk : r ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hr)
        rw [betaFunc_C_mul, betaFunc_X_pow, coeff_hyp2F1Poly,
          ascPochhammer_eval_neg_nat_eq_factorial hrk]
        have hchoose : (k.choose r : ℝ) * (r ! : ℝ) * ((k - r)! : ℝ) = (k ! : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrk
        have h12 : (ascPochhammer ℝ (q + k + r)).eval (1 / 2 : ℝ) =
            (ascPochhammer ℝ q).eval (1 / 2 : ℝ) * (ascPochhammer ℝ r).eval ((q : ℝ) + 1 / 2) *
              P.eval (r : ℝ) := by
          rw [show q + k + r = (q + r) + k by omega, ascPochhammer_eval_add, ascPochhammer_eval_add]
          simp only [P, eval_comp, eval_add, eval_X, eval_C]
          rw [show (1 / 2 : ℝ) + (q : ℝ) = (q : ℝ) + 1 / 2 by ring,
            show (1 / 2 : ℝ) + ((q + r : ℕ) : ℝ) = (r : ℝ) + ((q : ℝ) + 1 / 2) by push_cast; ring]
        have hc_den : (ascPochhammer ℝ (q + k + r)).eval (c + 1) =
            (ascPochhammer ℝ q).eval (c + 1) * (ascPochhammer ℝ k').eval (c + 1 + (q : ℝ)) *
              (ascPochhammer ℝ r).eval ((k : ℝ) + (q : ℝ) + c) *
              ((c + 1 + (q : ℝ) + (k' : ℝ)) + (r : ℝ)) := by
          rw [show q + k + r = q + ((k' + r) + 1) by omega, ascPochhammer_eval_add,
            ascPochhammer_eval_succ_right, ascPochhammer_eval_add,
            show c + 1 + (q : ℝ) + (k' : ℝ) = (k : ℝ) + (q : ℝ) + c by
              simp only [k]; push_cast; ring,
            show c + 1 + (q : ℝ) + ((k' + r : ℕ) : ℝ) =
              c + 1 + (q : ℝ) + (k' : ℝ) + (r : ℝ) by push_cast; ring]
          simp only [k]; push_cast; ring
        have hPsplit : P.eval (r : ℝ) =
            P.eval a + ((c + 1 + (q : ℝ) + (k' : ℝ)) + (r : ℝ)) * Q.eval (r : ℝ) := by
          have h := congr_arg (fun f : ℝ[X] ↦ f.eval (r : ℝ)) hQ
          simp only [eval_sub, eval_C, eval_mul, eval_X] at h
          have : (r : ℝ) - a = (c + 1 + (q : ℝ) + (k' : ℝ)) + (r : ℝ) := by simp only [a]; ring
          linarith
        rw [h12, hc_den, hPsplit]
        set P1 := (ascPochhammer ℝ r).eval ((q : ℝ) + 1 / 2)
        set P2 := (ascPochhammer ℝ q).eval (c + 1)
        set P3 := (ascPochhammer ℝ k').eval (c + 1 + (q : ℝ))
        set P4 := (ascPochhammer ℝ r).eval ((k : ℝ) + (q : ℝ) + c)
        set P6 := (ascPochhammer ℝ q).eval (1 / 2 : ℝ)
        set S := (c + 1 + (q : ℝ) + (k' : ℝ)) + (r : ℝ)
        have h1 : P1 ≠ 0 := poch_ne _ r (by positivity)
        have h2 : P2 ≠ 0 := poch_ne _ q (by linarith)
        have h3 : P3 ≠ 0 := poch_ne _ k' (by positivity)
        have h4 : P4 ≠ 0 := poch_ne _ r (by positivity)
        field_simp [h1, h2, h3, h4, (by positivity : S ≠ 0), fac_ne r, fac_ne (k - r)]
        linear_combination P6 * (P.eval a + S * Q.eval (r : ℝ)) * (-hchoose)
      rw [hsum, sum_alt_choose_mul_poly_eq_zero k Q hQdeg, add_zero, hPa,
        sum_alt_choose_div _ k (by positivity)]
    rw [htop, coeff_hyp2F1Poly, ascPochhammer_eval_neg_nat_eq_factorial le_rfl]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [show (ascPochhammer ℝ (k + q)).eval c =
        c * ((ascPochhammer ℝ q).eval (c + 1) * (ascPochhammer ℝ k').eval (c + 1 + (q : ℝ))) by
        rw [show k + q = (q + k') + 1 by omega, ascPochhammer_eval_succ_left,
          ascPochhammer_eval_add],
      show (ascPochhammer ℝ (k + 1)).eval (c + 1 + (q : ℝ) + (k' : ℝ)) =
        (ascPochhammer ℝ k).eval ((k : ℝ) + (q : ℝ) + c) * (c + 2 * (k : ℝ) + (q : ℝ)) by
        rw [ascPochhammer_eval_succ_right,
          show c + 1 + (q : ℝ) + (k' : ℝ) = (k : ℝ) + (q : ℝ) + c by simp only [k]; push_cast; ring,
          show (k : ℝ) + (q : ℝ) + c + (k : ℝ) = c + 2 * (k : ℝ) + (q : ℝ) by ring]]
    set Q1 := (ascPochhammer ℝ q).eval (c + 1)
    set Q2 := (ascPochhammer ℝ k').eval (c + 1 + (q : ℝ))
    set Q3 := (ascPochhammer ℝ k).eval ((q : ℝ) + 1 / 2)
    set Q4 := (ascPochhammer ℝ k).eval ((k : ℝ) + (q : ℝ) + c)
    set Qc := (ascPochhammer ℝ k).eval (c + 1 / 2); set Qq := (ascPochhammer ℝ q).eval (1 / 2 : ℝ)
    have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [show (-1 : ℝ) ^ k * (k ! : ℝ) * Q4 / (Q3 * (k ! : ℝ)) * (Qq / (Q1 * Q2) *
          ((-1 : ℝ) ^ k * Qc * ((k ! : ℝ) / (Q4 * (c + 2 * (k : ℝ) + (q : ℝ)))))) =
        ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * ((k ! : ℝ) * Q4 / (Q3 * (k ! : ℝ)) * (Qq / (Q1 * Q2) *
          (Qc * ((k ! : ℝ) / (Q4 * (c + 2 * (k : ℝ) + (q : ℝ))))))) by ring, hsign, one_mul]
    have h1 : Q1 ≠ 0 := poch_ne _ q (by linarith); have h2 : Q2 ≠ 0 := poch_ne _ k' (by positivity)
    have h3 : Q3 ≠ 0 := poch_ne _ k (by positivity); have h4 : Q4 ≠ 0 := poch_ne _ k (by positivity)
    field_simp [fac_ne k, h1, h2, h3, h4, (by positivity : c + 2 * (k : ℝ) + (q : ℝ) ≠ 0)]
private theorem betaFunc_sosPoly {c : ℝ} (hc : 0 < c) :
    ∀ n : ℕ, betaFunc c (sosPoly c n) = (ascPochhammer ℝ n).eval c / (n ! : ℝ) := by
  intro n; induction n with
  | zero => rw [sosPoly_zero, show (1 : ℝ[X]) = X ^ 0 by simp, betaFunc_X_pow]; simp
  | succ n ih =>
    cases n with
    | zero =>
      rw [sosPoly_one, betaFunc_C_mul, show (X : ℝ[X]) = X ^ 1 by simp, betaFunc_X_pow]
      simp only [zero_add, ascPochhammer_one, eval_X, Nat.factorial_one, Nat.cast_one, div_one]
      field_simp [(by linarith : c + 1 ≠ 0)]
    | succ n =>
      set m := n + 1
      have hstep : ((m + 1 : ℕ) : ℝ) * betaFunc c (sosPoly c (m + 1)) =
          (c + (m : ℝ)) * betaFunc c (sosPoly c m) := by
        let M : ℕ → ℝ := fun q ↦ c / (c + (m : ℝ) + 1) * (ascPochhammer ℝ ((m - q) / 2)).eval
          (c + 1 / 2) * (ascPochhammer ℝ (q + 1)).eval (1 / 2 : ℝ) /
          (ascPochhammer ℝ ((m - q) / 2)).eval ((q : ℝ) + 1 / 2)
        let A : ℕ → ℝ := fun q ↦
          if (m - q) % 2 = 0 then ((q : ℝ) + 1) * sosCoeff c (m + 1) (q + 1) * M q else 0
        let B : ℕ → ℝ :=
          fun q ↦ if (m - q) % 2 = 0 then sosKappa q * ((((m - q) / 2 : ℕ) : ℝ) + 1) *
          ((((m - q) / 2 : ℕ) : ℝ) + c + 1 / 2) / (((q : ℝ) - 1 / 2) * ((q : ℝ) + 1 / 2)) *
          sosCoeff c (m + 1) (q - 1) * M q else 0
        let R : ℕ → ℝ := fun q ↦
          if (m - q) % 2 = 0 then
            (c + (m : ℝ) + 1) / ((q : ℝ) + 1 / 2) * sosCoeff c m q * M q else 0
        have hsum_star : (∑ q ∈ range (m + 1), A q) + ∑ q ∈ range (m + 1), B q =
            ∑ q ∈ range (m + 1), R q := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun q hq ↦ ?_
          have hqm : q ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hq)
          by_cases hpar : (m - q) % 2 = 0
          · simp only [A, B, R, hpar, ↓reduceIte]
            have hst := sosCoeff_star c (m + 2) q (by omega) (by omega) (by omega)
            rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
              show (m + 2 - q) / 2 - 1 = (m - q) / 2 by omega,
              show c + ((m + 2 : ℕ) : ℝ) - 1 = c + (m : ℝ) + 1 by push_cast; ring] at hst
            linear_combination M q * hst
          · simp [A, B, R, hpar]
        have hRHS : ∑ q ∈ range (m + 1), R q = (c + (m : ℝ)) * betaFunc c (sosPoly c m) := by
          rw [sosPoly, betaFunc_sum, mul_sum]; refine sum_congr rfl fun q hq ↦ ?_
          have hqm : q ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hq)
          rw [betaFunc_C_mul, betaFunc_sosBasis hc]
          by_cases hpar : (m - q) % 2 = 0
          · simp only [R, hpar, ↓reduceIte]; set k := (m - q) / 2
            have hkm : c + 2 * (k : ℝ) + (q : ℝ) = c + (m : ℝ) := by
              have : (m : ℝ) = 2 * (k : ℝ) + (q : ℝ) := by exact_mod_cast (by omega : m = 2 * k + q)
              linarith
            simp only [M, hkm, show (ascPochhammer ℝ (q + 1)).eval (1 / 2 : ℝ) =
              (ascPochhammer ℝ q).eval (1 / 2 : ℝ) * ((q : ℝ) + 1 / 2) by
              rw [ascPochhammer_eval_succ_right]; ring]
            set Pc := (ascPochhammer ℝ k).eval (c + 1 / 2)
            set Pq := (ascPochhammer ℝ q).eval (1 / 2 : ℝ)
            set Pk := (ascPochhammer ℝ k).eval ((q : ℝ) + 1 / 2)
            have hPk : Pk ≠ 0 := poch_ne _ k (by positivity)
            field_simp [(by positivity : c + (m : ℝ) + 1 ≠ 0),
              (by positivity : (q : ℝ) + 1 / 2 ≠ 0), (by positivity : c + (m : ℝ) ≠ 0), hPk]
          · simp [R, hpar, sosCoeff_eq_zero_of_odd c hpar]
        have hLHS1 : ∑ q ∈ range (m + 1), A q = ∑ q' ∈ range (m + 2), if (m + 1 - q') % 2 = 0 then
              (q' : ℝ) * (((q' : ℝ) - 1 / 2 + (((m + 1 - q') / 2 : ℕ) : ℝ)) / ((q' : ℝ) - 1 / 2)) *
                (sosCoeff c (m + 1) q' * betaFunc c (sosBasis c q' ((m + 1 - q') / 2))) else 0 := by
          rw [sum_range_succ' _ (m + 1)]; simp only [Nat.cast_zero, zero_mul, ite_self, add_zero]
          refine sum_congr rfl fun q hq ↦ ?_
          have hqm : q ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hq)
          rw [show m + 1 - (q + 1) = m - q by omega]
          by_cases hpar : (m - q) % 2 = 0
          · simp only [A, hpar, ↓reduceIte]; set k := (m - q) / 2; rw [betaFunc_sosBasis hc]
            have hkm : c + 2 * (k : ℝ) + ((q + 1 : ℕ) : ℝ) = c + (m : ℝ) + 1 := by
              have : (m : ℝ) = 2 * (k : ℝ) + (q : ℝ) := by exact_mod_cast (by omega : m = 2 * k + q)
              push_cast; linarith
            have hpoch : (ascPochhammer ℝ k).eval ((q : ℝ) + 1 / 2) * ((q : ℝ) + 1 / 2 + (k : ℝ)) =
                ((q : ℝ) + 1 / 2) * (ascPochhammer ℝ k).eval (((q + 1 : ℕ) : ℝ) + 1 / 2) := by
              rw [ascPochhammer_shift]; congr 2; push_cast; ring
            simp only [M, hkm, show ((q + 1 : ℕ) : ℝ) - 1 / 2 = (q : ℝ) + 1 / 2 by push_cast; ring]
            set Pc := (ascPochhammer ℝ k).eval (c + 1 / 2)
            set Pq1 := (ascPochhammer ℝ (q + 1)).eval (1 / 2 : ℝ)
            set P1 := (ascPochhammer ℝ k).eval ((q : ℝ) + 1 / 2)
            set P2 := (ascPochhammer ℝ k).eval (((q + 1 : ℕ) : ℝ) + 1 / 2)
            have h1 : P1 ≠ 0 := poch_ne _ k (by positivity)
            have h2 : P2 ≠ 0 := poch_ne _ k (by positivity)
            field_simp [(by positivity : c + (m : ℝ) + 1 ≠ 0),
              (by positivity : (q : ℝ) + 1 / 2 ≠ 0), h1, h2]; push_cast
            linear_combination -2 * sosCoeff c (m + 1) (q + 1) * Pc * Pq1 * ((q : ℝ) + 1) * hpoch
          · simp [A, hpar]
        have hLHS2 : ∑ q ∈ range (m + 1), B q = ∑ q' ∈ range (m + 2), if (m + 1 - q') % 2 = 0 then
              (((m + 1 - q') / 2 : ℕ) : ℝ) * (((q' : ℝ) - 1) / ((q' : ℝ) - 1 / 2)) *
                (sosCoeff c (m + 1) q' * betaFunc c (sosBasis c q' ((m + 1 - q') / 2))) else 0 := by
          rw [sum_range_succ' _ m]; simp only [B, sosKappa_zero, zero_mul, zero_div, ite_self,
            add_zero]
          rw [sum_range_succ _ (m + 1), sum_range_succ _ m]
          simp only [Nat.sub_self, Nat.zero_div, Nat.cast_zero, zero_mul, add_zero,
            show (m + 1 - m) % 2 ≠ 0 by omega, ↓reduceIte]
          refine sum_congr rfl fun q' hq' ↦ ?_
          have hq'm : q' < m := mem_range.mp hq'
          by_cases hpar : (m + 1 - q') % 2 = 0
          · simp only [hpar, show (m - (q' + 1)) % 2 = 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
            set k := (m - (q' + 1)) / 2
            rw [show (m + 1 - q') / 2 = k + 1 by omega, betaFunc_sosBasis hc]
            have hkm : c + 2 * ((k + 1 : ℕ) : ℝ) + (q' : ℝ) = c + (m : ℝ) + 1 := by
              have : ((m + 1 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) + (q' : ℝ) := by
                exact_mod_cast (by omega : m + 1 = 2 * (k + 1) + q')
              push_cast at this ⊢; linarith
            simp only [M, hkm, show (ascPochhammer ℝ (k + 1)).eval (c + 1 / 2) =
                (ascPochhammer ℝ k).eval (c + 1 / 2) * ((k : ℝ) + c + 1 / 2) by
                rw [ascPochhammer_eval_succ_right]; ring,
              show (ascPochhammer ℝ (q' + 2)).eval (1 / 2 : ℝ) =
                (ascPochhammer ℝ q').eval (1 / 2 : ℝ) * ((q' : ℝ) + 1 / 2) * ((q' : ℝ) + 3 / 2) by
                rw [ascPochhammer_eval_succ_right, ascPochhammer_eval_succ_right]; push_cast; ring,
              show (ascPochhammer ℝ (k + 1)).eval ((q' : ℝ) + 1 / 2) =
                ((q' : ℝ) + 1 / 2) * (ascPochhammer ℝ k).eval (((q' + 1 : ℕ) : ℝ) + 1 / 2) by
                rw [ascPochhammer_eval_succ_left]; congr 2; push_cast; ring,
              sosKappa_of_ne_zero (by omega : q' + 1 ≠ 0),
              show ((q' + 1 : ℕ) : ℝ) - 1 / 2 = (q' : ℝ) + 1 / 2 by push_cast; ring,
              show ((q' + 1 : ℕ) : ℝ) + 1 / 2 = (q' : ℝ) + 3 / 2 by push_cast; ring,
              show ((q' + 1 : ℕ) : ℝ) - 3 / 2 = (q' : ℝ) - 1 / 2 by push_cast; ring,
              show ((q' + 1 : ℕ) : ℝ) - 2 = (q' : ℝ) - 1 by push_cast; ring]
            set P5 := (ascPochhammer ℝ k).eval (((q' + 1 : ℕ) : ℝ) + 1 / 2)
            have hP5 : P5 ≠ 0 := poch_ne _ k (by positivity)
            field_simp [(by positivity : c + (m : ℝ) + 1 ≠ 0), (nat_sub_half_ne q').1,
              (by positivity : (q' : ℝ) + 1 / 2 ≠ 0), (by positivity : (q' : ℝ) + 3 / 2 ≠ 0), hP5]
            push_cast; ring
          · simp [hpar, show (m - (q' + 1)) % 2 ≠ 0 by omega]
        rw [hLHS1, hLHS2, ← sum_add_distrib, hRHS] at hsum_star
        rw [← hsum_star, sosPoly, betaFunc_sum, mul_sum]; refine sum_congr rfl fun q' hq' ↦ ?_
        have hq'm : q' ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hq'); rw [betaFunc_C_mul]
        by_cases hpar : (m + 1 - q') % 2 = 0
        · simp only [hpar, ↓reduceIte]; set k' := (m + 1 - q') / 2; set D := (q' : ℝ) - 1 / 2
          have hcoef : (q' : ℝ) * ((D + (k' : ℝ)) / D) + (k' : ℝ) * (((q' : ℝ) - 1) / D) =
              ((m + 1 : ℕ) : ℝ) := by
            have hk'm : ((m + 1 : ℕ) : ℝ) = (q' : ℝ) + 2 * (k' : ℝ) := by
              exact_mod_cast (by omega : m + 1 = q' + 2 * k')
            have hne : D ≠ 0 := (nat_sub_half_ne q').1
            rw [hk'm]; field_simp [hne]; simp only [D]; ring
          linear_combination (sosCoeff c (m + 1) q' * betaFunc c (sosBasis c q' k')) * (-hcoef)
        · simp [hpar, sosCoeff_eq_zero_of_odd c hpar]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show n + 2 = m + 1 by omega]; rw [ih] at hstep
      have hval : betaFunc c (sosPoly c (m + 1)) =
          (c + (m : ℝ)) * ((ascPochhammer ℝ m).eval c / (m ! : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
        field_simp [hm1] at hstep ⊢; linarith
      rw [hval, ascPochhammer_eval_succ_right c m, Nat.factorial_succ m, Nat.cast_mul]
      field_simp [fac_ne m, hm1]
private theorem betaFunc_gasperCriticalPoly {c : ℝ} (hc : 0 < c) (n : ℕ) :
    betaFunc c (gasperCriticalPoly c n) = (ascPochhammer ℝ n).eval c / (n ! : ℝ) := by
  rw [betaFunc_eq_sum_of_natDegree_le c (natDegree_gasperCriticalPoly_le c n)]
  have h1 : ∑ r ∈ range (n + 1), (gasperCriticalPoly c n).coeff r *
        ((ascPochhammer ℝ r).eval (1 / 2 : ℝ) / (ascPochhammer ℝ r).eval (c + 1)) =
      ∑ r ∈ range (n + 1), ∑ j ∈ range (n - r + 1), (ascPochhammer ℝ (n - r - j)).eval c /
        ((n - r - j)! : ℝ) * ((-1 : ℝ) ^ j * (ascPochhammer ℝ (2 * r + j)).eval c /
          ((ascPochhammer ℝ r).eval (c + 1) * (r ! : ℝ) * (j ! : ℝ))) := by
    refine sum_congr rfl fun r hr ↦ ?_
    rw [coeff_gasperCriticalPoly, ite_eq_left_iff.mpr (fun h ↦
        absurd (Nat.lt_succ_iff.mp (mem_range.mp hr)) h), gasperInner, mul_sum, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [gasperTerm]
    rw [show (ascPochhammer ℝ (2 * r + j)).eval c = (ascPochhammer ℝ (2 * r)).eval c *
      (ascPochhammer ℝ j).eval (c + 2 * (r : ℝ)) by rw [ascPochhammer_eval_add]; push_cast; rfl]
    set P12 := (ascPochhammer ℝ r).eval (1 / 2 : ℝ)
    have h12 : P12 ≠ 0 := poch_ne _ r (by norm_num)
    have hc1 : (ascPochhammer ℝ r).eval (c + 1) ≠ 0 := poch_ne _ r (by linarith)
    field_simp [h12, fac_ne r, fac_ne j, fac_ne (n - r - j), hc1]
  have hreindex : ∑ r ∈ range (n + 1), ∑ j ∈ range (n - r + 1),
        (ascPochhammer ℝ (n - r - j)).eval c / ((n - r - j)! : ℝ) *
          ((-1 : ℝ) ^ j * (ascPochhammer ℝ (2 * r + j)).eval c /
            ((ascPochhammer ℝ r).eval (c + 1) * (r ! : ℝ) * (j ! : ℝ))) =
      ∑ m ∈ range (n + 1), (ascPochhammer ℝ (n - m)).eval c / ((n - m)! : ℝ) *
        ∑ r ∈ range (m + 1), (-1 : ℝ) ^ (m - r) * (ascPochhammer ℝ (m + r)).eval c /
          ((ascPochhammer ℝ r).eval (c + 1) * (r ! : ℝ) * ((m - r)! : ℝ)) := by
    simp_rw [mul_sum]; rw [sum_sigma', sum_sigma']
    refine sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨r, j⟩ hp; simp only [mem_sigma, mem_range] at hp ⊢; omega
    · rintro ⟨r1, j1⟩ _ ⟨r2, j2⟩ _ h
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h; dsimp only at h1 h2
      obtain rfl : r1 = r2 := eq_of_heq h2; obtain rfl : j1 = j2 := (by omega); rfl
    · rintro ⟨m, r⟩ hm; simp only [mem_sigma, mem_range] at hm
      exact ⟨⟨r, m - r⟩, by simp only [mem_sigma, mem_range]; omega,
        Sigma.ext (by dsimp; omega) (heq_of_eq rfl)⟩
    · rintro ⟨r, j⟩ _; dsimp only
      rw [show n - r - j = n - (r + j) by omega, show r + j - r = j by omega,
        show r + j + r = 2 * r + j by omega]
  rw [h1, hreindex, sum_range_succ' _ n]
  have hzero_tail : ∑ m ∈ range n, (ascPochhammer ℝ (n - (m + 1))).eval c / ((n - (m + 1))! : ℝ) *
        ∑ r ∈ range (m + 1 + 1), (-1 : ℝ) ^ (m + 1 - r) * (ascPochhammer ℝ (m + 1 + r)).eval c /
          ((ascPochhammer ℝ r).eval (c + 1) * (r ! : ℝ) * ((m + 1 - r)! : ℝ)) = 0 := by
    refine sum_eq_zero fun m _ ↦ ?_
    set P : ℝ[X] := (ascPochhammer ℝ m).comp (X + C (c + 1))
    have hPdeg : ∀ d, m + 1 ≤ d → P.coeff d = 0 := fun d hd ↦
      coeff_eq_zero_of_natDegree_lt ((natDegree_ascPochhammer_comp_X_add_C _ _).trans_lt (by omega))
    have heq : ∑ r ∈ range (m + 1 + 1), (-1 : ℝ) ^ (m + 1 - r) *
          (ascPochhammer ℝ (m + 1 + r)).eval c /
          ((ascPochhammer ℝ r).eval (c + 1) * (r ! : ℝ) * ((m + 1 - r)! : ℝ)) =
        (-1 : ℝ) ^ (m + 1) * c / ((m + 1)! : ℝ) * ∑ r ∈ range (m + 1 + 1),
          (-1 : ℝ) ^ r * ((m + 1).choose r : ℝ) * P.eval (r : ℝ) := by
      rw [mul_sum]; refine sum_congr rfl fun r hr ↦ ?_
      have hrm : r ≤ m + 1 := Nat.lt_succ_iff.mp (mem_range.mp hr)
      have hchoose : ((m + 1).choose r : ℝ) * (r ! : ℝ) * ((m + 1 - r)! : ℝ) = ((m + 1)! : ℝ) :=
        by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrm
      have hsign : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ r = (-1 : ℝ) ^ (m + 1 - r) := by
        rw [show (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ (m + 1 - r) * (-1 : ℝ) ^ r by
          rw [← pow_add, Nat.sub_add_cancel hrm], mul_assoc, ← pow_add, ← two_mul,
          pow_mul]; norm_num
      have hc1 : (ascPochhammer ℝ r).eval (c + 1) ≠ 0 := poch_ne _ r (by linarith)
      rw [show P.eval (r : ℝ) = (ascPochhammer ℝ m).eval (c + 1 + (r : ℝ)) by
          simp only [P, eval_comp, eval_add, eval_X, eval_C]; congr 1; ring,
        show (ascPochhammer ℝ (m + 1 + r)).eval c = c * ((ascPochhammer ℝ r).eval (c + 1) *
          (ascPochhammer ℝ m).eval (c + 1 + (r : ℝ))) by
          rw [show m + 1 + r = (r + m) + 1 by omega, ascPochhammer_eval_succ_left,
            ascPochhammer_eval_add]]
      field_simp [hc1, fac_ne r, fac_ne (m + 1 - r), fac_ne (m + 1)]
      linear_combination (ascPochhammer ℝ m).eval (c + 1 + (r : ℝ)) *
        (((-1 : ℝ) ^ (m + 1 - r) * (-hchoose)) +
          (((m + 1).choose r : ℝ) * (r ! : ℝ) * ((m + 1 - r)! : ℝ) * (-hsign)))
    rw [heq, sum_alt_choose_mul_poly_eq_zero (m + 1) P hPdeg, mul_zero, mul_zero]
  rw [hzero_tail, zero_add]; simp
private theorem sosPoly_eq_gasperCriticalPoly {c : ℝ} (hc : 0 < c) :
    ∀ n : ℕ, sosPoly c n = gasperCriticalPoly c n := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [sosPoly_zero, gasperCriticalPoly_zero]
    | 1 => rw [sosPoly_one, gasperCriticalPoly_one]
    | m + 2 =>
      set D : ℝ[X] := sosPoly c (m + 2) - gasperCriticalPoly c (m + 2)
      have h1 := sosPoly_pde c m; have h2 := gasperCriticalPoly_pde c m
      rw [ih (m + 1) (by omega), ih m (by omega)] at h1
      have hD_pde : C ((m + 2 : ℕ) : ℝ) * D - xDeriv D = 0 := by
        simp only [D, xDeriv_sub]; linear_combination h1 - h2
      have hD_eq : D = C (D.coeff (m + 2)) * X ^ (m + 2) := by
        ext r; rw [coeff_C_mul, coeff_X_pow]; split_ifs with hr
        · subst hr; ring
        · have hc0 := congr_arg (fun P : ℝ[X] ↦ P.coeff r) hD_pde
          simp only [coeff_sub, coeff_C_mul, coeff_xDeriv, coeff_zero] at hc0
          have hne : ((m + 2 : ℕ) : ℝ) - (r : ℝ) ≠ 0 := fun heq ↦
            hr (by exact_mod_cast (sub_eq_zero.mp heq).symm)
          exact ((mul_eq_zero.mp (by linarith :
            (((m + 2 : ℕ) : ℝ) - (r : ℝ)) * D.coeff r = 0)).resolve_left hne).trans (by ring)
      have hbeta0 : betaFunc c D = 0 := by
        simp only [D, betaFunc_sub, betaFunc_sosPoly hc, betaFunc_gasperCriticalPoly hc, sub_self]
      rw [hD_eq, betaFunc_C_mul] at hbeta0
      have hcoeff0 := (mul_eq_zero.mp hbeta0).resolve_right (betaFunc_X_pow_pos hc (m + 2)).ne'
      exact sub_eq_zero.mp (by rw [hD_eq, hcoeff0, map_zero, zero_mul] : D = 0)

/-- Positivity of the critical Gasper endpoint polynomial: for all `1 ≤ c`, `0 ≤ y`, and `n : ℕ`,
`0 ≤ (gasperCriticalPoly c n).eval y`. -/
theorem gasperCriticalPoly_eval_nonneg {c y : ℝ} (hc : 1 ≤ c) (hy : 0 ≤ y) (n : ℕ) :
    0 ≤ (gasperCriticalPoly c n).eval y := by
  rw [← sosPoly_eq_gasperCriticalPoly (by linarith : 0 < c) n, sosPoly, eval_sum_poly]
  refine sum_nonneg fun q _ ↦ ?_
  simp only [sosBasis, eval_mul, eval_C, eval_pow, eval_X]
  refine mul_nonneg (sosCoeff_nonneg hc n q)
    (mul_nonneg (mul_nonneg (div_nonneg (ascPochhammer_eval_nonneg (by linarith) _) (by positivity))
      (pow_nonneg hy q)) (sq_nonneg _))

end PaperLib.Polynomial
