/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Basic.Real.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Chebyshev Power Formulas, Kolář–Ali Trace Identities, and Checkerboard Unimodular Semigroups

This module develops explicit rescaled-Chebyshev expansions for arbitrary natural powers and
two-matrix products of `2 × 2` unimodular matrices over a commutative ring, together with the
checkerboard sign-definite unimodular matrix semigroups over ordered commutative rings:

1. **Unimodular matrix power and trace formulas**: for any `A : Matrix (Fin 2) (Fin 2) R` with
   `A.det = 1` over a `[CommRing R]` and every `k : ℕ` (including `k = 0`), `A ^ k` expands in
   terms of `A`, `1`, and evaluations of the rescaled second-kind Chebyshev polynomials
   `Polynomial.Chebyshev.S` at `A.trace` (`PaperLib.Matrix.pow_eq_chebyshevS_smul_sub`,
   `PaperLib.Matrix.SpecialLinearGroup.coe_pow_eq_chebyshevS_smul_sub`), and `(A ^ k).trace`
   evaluates the rescaled first-kind Chebyshev polynomial `Polynomial.Chebyshev.C` at `A.trace`
   (`PaperLib.Matrix.trace_pow_eq_chebyshevC`,
   `PaperLib.Matrix.SpecialLinearGroup.trace_pow_eq_chebyshevC`).
2. **Kolář–Ali two-matrix unimodular trace identity**: expanding `(A ^ l * B ^ m).trace` for any
   `A, B` of determinant `1` and `l, m : ℕ` in terms of `A.trace`, `B.trace`, `(A * B).trace`, and
   `Polynomial.Chebyshev.S` (`PaperLib.Matrix.chebyshevS_eval_mul_sub_two_mul_pred`,
   `PaperLib.Matrix.trace_pow_mul_pow_eq`,
   `PaperLib.Matrix.SpecialLinearGroup.trace_pow_mul_pow_eq`,
   `PaperLib.Matrix.SpecialLinearGroup.trace_pow_mul_pow_succ_eq`).
3. **Checkerboard sign-definite unimodular semigroups**: the sign-definite classes
   `PaperLib.Matrix.IsPosCheckerboard` and `PaperLib.Matrix.IsNegCheckerboard` over ordered
   commutative rings, multiplicative parity closure under matrix multiplication, powers, and
   nonempty list products (`PaperLib.Matrix.IsPosCheckerboard.pow`,
   `PaperLib.Matrix.listProd_isPosOrNegCheckerboard`), and non-cancelling diagonal and trace growth
   bounds (`PaperLib.Matrix.IsPosCheckerboard.lt_abs_mul_zero_zero`,
   `PaperLib.Matrix.IsPosCheckerboard.lt_abs_mul_one_one`,
   `PaperLib.Matrix.lt_abs_mul_diag_of_pos_or_neg`,
   `PaperLib.Matrix.pow_le_abs_diag_listProd_of_isNegCheckerboard`).

## Main definitions

* `PaperLib.Matrix.IsPosCheckerboard`: positive-diagonal checkerboard unimodular `2 × 2` matrices
  (`det = 1`, positive diagonal entries, negative off-diagonal entries).
* `PaperLib.Matrix.IsNegCheckerboard`: negative-diagonal checkerboard unimodular `2 × 2` matrices
  (`-A` satisfies `PaperLib.Matrix.IsPosCheckerboard`).

## Main results

* `PaperLib.Matrix.pow_eq_chebyshevS_smul_sub`,
  `PaperLib.Matrix.SpecialLinearGroup.coe_pow_eq_chebyshevS_smul_sub`: Chebyshev-`S` expansion of
  `A ^ k` for `2 × 2` determinant-one matrices and elements of `SL(2, R)`.
* `PaperLib.Matrix.trace_pow_eq_chebyshevC`,
  `PaperLib.Matrix.SpecialLinearGroup.trace_pow_eq_chebyshevC`: trace of `A ^ k` as
  `(Polynomial.Chebyshev.C R (k : ℤ)).eval A.trace`.
* `PaperLib.Matrix.chebyshevS_eval_mul_sub_two_mul_pred`,
  `PaperLib.Matrix.trace_pow_mul_pow_eq`,
  `PaperLib.Matrix.SpecialLinearGroup.trace_pow_mul_pow_eq`,
  `PaperLib.Matrix.SpecialLinearGroup.trace_pow_mul_pow_succ_eq`: Kolář–Ali trace identity for
  `(A ^ l * B ^ m).trace` and its `m + 1` specialization.
* `PaperLib.Matrix.isPosCheckerboard_def`, `PaperLib.Matrix.isPosCheckerboard_iff`,
  `PaperLib.Matrix.IsPosCheckerboard.det_eq_one`,
  `PaperLib.Matrix.IsPosCheckerboard.zero_zero_pos`,
  `PaperLib.Matrix.IsPosCheckerboard.one_one_pos`,
  `PaperLib.Matrix.IsPosCheckerboard.zero_one_neg`,
  `PaperLib.Matrix.IsPosCheckerboard.one_zero_neg`,
  `PaperLib.Matrix.IsPosCheckerboard.trace_pos`:
  characterization and entry/trace sign lemmas for positive checkerboard matrices.
* `PaperLib.Matrix.isNegCheckerboard_def`, `PaperLib.Matrix.isNegCheckerboard_iff`,
  `PaperLib.Matrix.neg_isPosCheckerboard_iff`, `PaperLib.Matrix.isPosCheckerboard_neg_iff`,
  `PaperLib.Matrix.IsPosCheckerboard.neg`, `PaperLib.Matrix.IsNegCheckerboard.neg`,
  `PaperLib.Matrix.IsNegCheckerboard.det_eq_one`,
  `PaperLib.Matrix.IsNegCheckerboard.zero_zero_neg`,
  `PaperLib.Matrix.IsNegCheckerboard.one_one_neg`,
  `PaperLib.Matrix.IsNegCheckerboard.zero_one_pos`,
  `PaperLib.Matrix.IsNegCheckerboard.one_zero_pos`,
  `PaperLib.Matrix.IsNegCheckerboard.trace_neg`,
  `PaperLib.Matrix.abs_trace_eq_add_abs_diag`: negative checkerboard matrices and trace
  non-cancellation.
* `PaperLib.Matrix.IsPosCheckerboard.mul`, `PaperLib.Matrix.IsPosCheckerboard.pow`,
  `PaperLib.Matrix.IsNegCheckerboard.mul`,
  `PaperLib.Matrix.IsPosCheckerboard.mul_isNegCheckerboard`,
  `PaperLib.Matrix.IsNegCheckerboard.mul_isPosCheckerboard`,
  `PaperLib.Matrix.IsPosCheckerboard.lt_abs_mul_zero_zero`,
  `PaperLib.Matrix.IsPosCheckerboard.lt_abs_mul_one_one`,
  `PaperLib.Matrix.lt_abs_mul_diag_of_pos_or_neg`,
  `PaperLib.Matrix.listProd_isPosOrNegCheckerboard`,
  `PaperLib.Matrix.pow_le_abs_diag_listProd_of_pos_or_neg`,
  `PaperLib.Matrix.pow_le_abs_diag_listProd_of_isNegCheckerboard`:
  multiplicative closure and exponential diagonal/trace lower bounds.

## References

* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  DOI `10.1017/cbo9781139020411`.
* S. Lang, *Algebra*, revised 3rd ed., Springer, 2002, DOI `10.1007/978-1-4613-0041-0`.
* M. Kolář and M. K. Ali, *Trace maps of general substitutional sequences*, Phys. Rev. B **42**
  (1990), 1062–1067, DOI `10.1103/physrevb.42.1062`.
* Bryn Davies, Lorenzo Morini, *Super band gaps and periodic approximants of generalised
  Fibonacci tilings*, arXiv:2302.10063 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped MatrixGroups

/-! ### 1. Chebyshev Power Formulas and Kolář–Ali Trace Identities -/

section ChebyshevPower

variable {R : Type*} [CommRing R]

/-- **Chebyshev matrix power formula**: every natural power `A ^ k` (`k : ℕ`, including `k = 0`)
of a `2 × 2` determinant-one matrix `A` over a commutative ring is an `R`-linear combination of
`A` and `1` with coefficients given by the rescaled second-kind Chebyshev polynomials
`Polynomial.Chebyshev.S` evaluated at `A.trace`. -/
theorem pow_eq_chebyshevS_smul_sub {A : _root_.Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1)
    (k : ℕ) :
    A ^ k =
      (Polynomial.Chebyshev.S R ((k : ℤ) - 1)).eval A.trace • A -
        (Polynomial.Chebyshev.S R ((k : ℤ) - 2)).eval A.trace •
          (1 : _root_.Matrix (Fin 2) (Fin 2) R) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    simp [Polynomial.Chebyshev.S_neg_one, Polynomial.Chebyshev.S_neg_two]
  | one =>
    simp [Polynomial.Chebyshev.S_zero, Polynomial.Chebyshev.S_neg_one]
  | more k ih0 ih1 =>
    rw [pow_add_two_fin_two, hdet, one_smul, ih1, ih0]
    have hs1 :
        (Polynomial.Chebyshev.S R (((k + 2 : ℕ) : ℤ) - 1)).eval A.trace =
          A.trace * (Polynomial.Chebyshev.S R (((k + 1 : ℕ) : ℤ) - 1)).eval A.trace -
            (Polynomial.Chebyshev.S R ((k : ℤ) - 1)).eval A.trace := by
      have h := congrArg (Polynomial.eval A.trace)
        (Polynomial.Chebyshev.S_add_one R (k : ℤ))
      rw [show (((k + 2 : ℕ) : ℤ) - 1) = (k : ℤ) + 1 by push_cast; ring,
        show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by push_cast; ring]
      simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] using h
    have hs2 :
        (Polynomial.Chebyshev.S R (((k + 2 : ℕ) : ℤ) - 2)).eval A.trace =
          A.trace * (Polynomial.Chebyshev.S R (((k + 1 : ℕ) : ℤ) - 2)).eval A.trace -
            (Polynomial.Chebyshev.S R ((k : ℤ) - 2)).eval A.trace := by
      have h := congrArg (Polynomial.eval A.trace)
        (Polynomial.Chebyshev.S_add_one R ((k : ℤ) - 1))
      rw [show (k : ℤ) - 1 + 1 = (k : ℤ) by ring,
        show (k : ℤ) - 1 - 1 = (k : ℤ) - 2 by ring] at h
      rw [show (((k + 2 : ℕ) : ℤ) - 2) = (k : ℤ) by push_cast; ring,
        show (((k + 1 : ℕ) : ℤ) - 2) = (k : ℤ) - 1 by push_cast; ring]
      simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] using h
    rw [hs1, hs2]
    module

/-- **Chebyshev matrix power formula in `SL(2, R)`**: the underlying matrix of `A ^ k` equals
`(S_{k-1}(tr A)) • A - (S_{k-2}(tr A)) • 1` for every `k : ℕ`. -/
theorem SpecialLinearGroup.coe_pow_eq_chebyshevS_smul_sub
    (A : _root_.Matrix.SpecialLinearGroup (Fin 2) R) (k : ℕ) :
    ((A ^ k : _root_.Matrix.SpecialLinearGroup (Fin 2) R) : _root_.Matrix (Fin 2) (Fin 2) R) =
      (Polynomial.Chebyshev.S R ((k : ℤ) - 1)).eval
          (A : _root_.Matrix (Fin 2) (Fin 2) R).trace •
            (A : _root_.Matrix (Fin 2) (Fin 2) R) -
        (Polynomial.Chebyshev.S R ((k : ℤ) - 2)).eval
            (A : _root_.Matrix (Fin 2) (Fin 2) R).trace •
              (1 : _root_.Matrix (Fin 2) (Fin 2) R) := by
  rw [_root_.Matrix.SpecialLinearGroup.coe_pow, pow_eq_chebyshevS_smul_sub A.det_coe k]

/-- **Chebyshev trace-power identity**: for any `2 × 2` determinant-one matrix `A` over a
commutative ring and every `k : ℕ`,
`(A ^ k).trace = (Polynomial.Chebyshev.C R (k : ℤ)).eval A.trace`. -/
theorem trace_pow_eq_chebyshevC {A : _root_.Matrix (Fin 2) (Fin 2) R} (hdet : A.det = 1) (k : ℕ) :
    (A ^ k).trace = (Polynomial.Chebyshev.C R (k : ℤ)).eval A.trace := by
  rw [pow_eq_chebyshevS_smul_sub hdet k, trace_sub, trace_smul, trace_smul, trace_one,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul]
  have hC := congrArg (Polynomial.eval A.trace)
    (Polynomial.Chebyshev.C_eq_S_sub_X_mul_S R (k : ℤ))
  have hS := congrArg (Polynomial.eval A.trace) (Polynomial.Chebyshev.S_eq R (k : ℤ))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    at hC hS
  linear_combination -hC - 2 * hS

/-- **Chebyshev trace-power identity in `SL(2, R)`**: the trace of `A ^ k` equals
`(Polynomial.Chebyshev.C R (k : ℤ)).eval A.trace`. -/
theorem SpecialLinearGroup.trace_pow_eq_chebyshevC
    (A : _root_.Matrix.SpecialLinearGroup (Fin 2) R) (k : ℕ) :
    ((A ^ k : _root_.Matrix.SpecialLinearGroup (Fin 2) R) :
        _root_.Matrix (Fin 2) (Fin 2) R).trace =
      (Polynomial.Chebyshev.C R (k : ℤ)).eval
        (A : _root_.Matrix (Fin 2) (Fin 2) R).trace := by
  rw [_root_.Matrix.SpecialLinearGroup.coe_pow,
    PaperLib.Matrix.trace_pow_eq_chebyshevC A.det_coe k]

/-- Rescaled Chebyshev-`S` recurrence identity used to eliminate `A.trace` from the constant term
of the Kolář–Ali two-matrix trace expansion. -/
theorem chebyshevS_eval_mul_sub_two_mul_pred (x : R) (l : ℕ) :
    (Polynomial.Chebyshev.S R ((l : ℤ) - 1)).eval x * x -
        2 * (Polynomial.Chebyshev.S R ((l : ℤ) - 2)).eval x =
      (Polynomial.Chebyshev.S R (l : ℤ)).eval x -
        (Polynomial.Chebyshev.S R ((l : ℤ) - 2)).eval x := by
  have hS := congrArg (Polynomial.eval x) (Polynomial.Chebyshev.S_eq R (l : ℤ))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X] at hS
  linear_combination -hS

/-- **Kolář–Ali two-matrix unimodular trace identity**: over any commutative ring, the trace of
`A ^ l * B ^ m` for determinant-one `2 × 2` matrices `A` and `B` and `l, m : ℕ` expands in terms
of `A.trace`, `B.trace`, `(A * B).trace`, and `Polynomial.Chebyshev.S`. -/
theorem trace_pow_mul_pow_eq {A B : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : A.det = 1) (hB : B.det = 1) (l m : ℕ) :
    (A ^ l * B ^ m).trace =
      (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval B.trace *
          ((Polynomial.Chebyshev.S R ((l : ℤ) - 1)).eval A.trace * (A * B).trace -
            (Polynomial.Chebyshev.S R ((l : ℤ) - 2)).eval A.trace * B.trace) -
        (Polynomial.Chebyshev.S R ((m : ℤ) - 2)).eval B.trace *
          ((Polynomial.Chebyshev.S R (l : ℤ)).eval A.trace -
            (Polynomial.Chebyshev.S R ((l : ℤ) - 2)).eval A.trace) := by
  rw [pow_eq_chebyshevS_smul_sub hA l, pow_eq_chebyshevS_smul_sub hB m]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, trace_sub,
    trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  have hred := chebyshevS_eval_mul_sub_two_mul_pred A.trace l
  linear_combination
    -(Polynomial.Chebyshev.S R ((m : ℤ) - 2)).eval B.trace * hred

/-- **Kolář–Ali two-matrix unimodular trace identity in `SL(2, R)`** for `A ^ l * B ^ m`. -/
theorem SpecialLinearGroup.trace_pow_mul_pow_eq
    (A B : _root_.Matrix.SpecialLinearGroup (Fin 2) R) (l m : ℕ) :
    ((A ^ l * B ^ m : _root_.Matrix.SpecialLinearGroup (Fin 2) R) :
        _root_.Matrix (Fin 2) (Fin 2) R).trace =
      (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval
          (B : _root_.Matrix (Fin 2) (Fin 2) R).trace *
          ((Polynomial.Chebyshev.S R ((l : ℤ) - 1)).eval
              (A : _root_.Matrix (Fin 2) (Fin 2) R).trace *
            ((A * B : _root_.Matrix.SpecialLinearGroup (Fin 2) R) :
              _root_.Matrix (Fin 2) (Fin 2) R).trace -
            (Polynomial.Chebyshev.S R ((l : ℤ) - 2)).eval
                (A : _root_.Matrix (Fin 2) (Fin 2) R).trace *
              (B : _root_.Matrix (Fin 2) (Fin 2) R).trace) -
        (Polynomial.Chebyshev.S R ((m : ℤ) - 2)).eval
            (B : _root_.Matrix (Fin 2) (Fin 2) R).trace *
          ((Polynomial.Chebyshev.S R (l : ℤ)).eval
              (A : _root_.Matrix (Fin 2) (Fin 2) R).trace -
            (Polynomial.Chebyshev.S R ((l : ℤ) - 2)).eval
              (A : _root_.Matrix (Fin 2) (Fin 2) R).trace) := by
  simp only [_root_.Matrix.SpecialLinearGroup.coe_mul, _root_.Matrix.SpecialLinearGroup.coe_pow]
  exact PaperLib.Matrix.trace_pow_mul_pow_eq A.det_coe B.det_coe l m

/-- **Kolář–Ali trace identity in `SL(2, R)` with shifted right exponent** `m + 1`, matching the
auxiliary trace recurrence `(B * A ^ l * B ^ m).trace = (A ^ l * B ^ (m + 1)).trace`. -/
theorem SpecialLinearGroup.trace_pow_mul_pow_succ_eq
    (A B : _root_.Matrix.SpecialLinearGroup (Fin 2) R) (l m : ℕ) :
    ((A ^ l * B ^ (m + 1) : _root_.Matrix.SpecialLinearGroup (Fin 2) R) :
        _root_.Matrix (Fin 2) (Fin 2) R).trace =
      (Polynomial.Chebyshev.S R (m : ℤ)).eval
          (B : _root_.Matrix (Fin 2) (Fin 2) R).trace *
          ((Polynomial.Chebyshev.S R ((l : ℤ) - 1)).eval
              (A : _root_.Matrix (Fin 2) (Fin 2) R).trace *
            ((A * B : _root_.Matrix.SpecialLinearGroup (Fin 2) R) :
              _root_.Matrix (Fin 2) (Fin 2) R).trace -
            (Polynomial.Chebyshev.S R ((l : ℤ) - 2)).eval
                (A : _root_.Matrix (Fin 2) (Fin 2) R).trace *
              (B : _root_.Matrix (Fin 2) (Fin 2) R).trace) -
        (Polynomial.Chebyshev.S R ((m : ℤ) - 1)).eval
            (B : _root_.Matrix (Fin 2) (Fin 2) R).trace *
          ((Polynomial.Chebyshev.S R (l : ℤ)).eval
              (A : _root_.Matrix (Fin 2) (Fin 2) R).trace -
            (Polynomial.Chebyshev.S R ((l : ℤ) - 2)).eval
              (A : _root_.Matrix (Fin 2) (Fin 2) R).trace) := by
  have h := SpecialLinearGroup.trace_pow_mul_pow_eq A B l (m + 1)
  have hm1 : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by push_cast; ring
  have hm2 : (((m + 1 : ℕ) : ℤ) - 2) = (m : ℤ) - 1 := by push_cast; ring
  rwa [hm1, hm2] at h

end ChebyshevPower

/-! ### 2. Checkerboard Sign-Definite Unimodular Semigroups -/

section CheckerboardDefs

variable {R : Type*} [CommRing R] [PartialOrder R]

/-- A `2 × 2` matrix `A` is *positive checkerboard unimodular* (`IsPosCheckerboard`) if `A.det = 1`,
its diagonal entries are strictly positive (`0 < A 0 0`, `0 < A 1 1`), and its off-diagonal
entries are strictly negative (`A 0 1 < 0`, `A 1 0 < 0`). -/
@[expose]
def IsPosCheckerboard (A : _root_.Matrix (Fin 2) (Fin 2) R) : Prop :=
  A.det = 1 ∧ 0 < A 0 0 ∧ 0 < A 1 1 ∧ A 0 1 < 0 ∧ A 1 0 < 0

/-- Definitional equality for `PaperLib.Matrix.IsPosCheckerboard`. -/
theorem isPosCheckerboard_def (A : _root_.Matrix (Fin 2) (Fin 2) R) :
    IsPosCheckerboard A =
      (A.det = 1 ∧ 0 < A 0 0 ∧ 0 < A 1 1 ∧ A 0 1 < 0 ∧ A 1 0 < 0) :=
  rfl

/-- Characterization of `PaperLib.Matrix.IsPosCheckerboard` in terms of determinant and entry
signs. -/
theorem isPosCheckerboard_iff {A : _root_.Matrix (Fin 2) (Fin 2) R} :
    IsPosCheckerboard A ↔
      A.det = 1 ∧ 0 < A 0 0 ∧ 0 < A 1 1 ∧ A 0 1 < 0 ∧ A 1 0 < 0 :=
  Iff.rfl

/-- A positive checkerboard matrix has determinant `1`. -/
theorem IsPosCheckerboard.det_eq_one {A : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsPosCheckerboard A) : A.det = 1 :=
  hA.1

/-- The `(0, 0)` entry of a positive checkerboard matrix is strictly positive. -/
theorem IsPosCheckerboard.zero_zero_pos {A : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsPosCheckerboard A) : 0 < A 0 0 :=
  hA.2.1

/-- The `(1, 1)` entry of a positive checkerboard matrix is strictly positive. -/
theorem IsPosCheckerboard.one_one_pos {A : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsPosCheckerboard A) : 0 < A 1 1 :=
  hA.2.2.1

/-- The `(0, 1)` entry of a positive checkerboard matrix is strictly negative. -/
theorem IsPosCheckerboard.zero_one_neg {A : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsPosCheckerboard A) : A 0 1 < 0 :=
  hA.2.2.2.1

/-- The `(1, 0)` entry of a positive checkerboard matrix is strictly negative. -/
theorem IsPosCheckerboard.one_zero_neg {A : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsPosCheckerboard A) : A 1 0 < 0 :=
  hA.2.2.2.2

/-- A `2 × 2` matrix `A` is *negative checkerboard unimodular* (`IsNegCheckerboard`) if `-A` is
positive checkerboard unimodular. -/
@[expose]
def IsNegCheckerboard (A : _root_.Matrix (Fin 2) (Fin 2) R) : Prop :=
  IsPosCheckerboard (-A)

/-- Definitional equality for `PaperLib.Matrix.IsNegCheckerboard`. -/
theorem isNegCheckerboard_def (A : _root_.Matrix (Fin 2) (Fin 2) R) :
    IsNegCheckerboard A = IsPosCheckerboard (-A) :=
  rfl

/-- Equivalence between `IsPosCheckerboard (-A)` and `IsNegCheckerboard A`. -/
theorem neg_isPosCheckerboard_iff {A : _root_.Matrix (Fin 2) (Fin 2) R} :
    IsPosCheckerboard (-A) ↔ IsNegCheckerboard A :=
  Iff.rfl

/-- Equivalence between `IsPosCheckerboard A` and `IsNegCheckerboard (-A)`. -/
theorem isPosCheckerboard_neg_iff {A : _root_.Matrix (Fin 2) (Fin 2) R} :
    IsPosCheckerboard A ↔ IsNegCheckerboard (-A) := by
  rw [isNegCheckerboard_def, neg_neg]

/-- Negating a positive checkerboard matrix yields a negative checkerboard matrix. -/
theorem IsPosCheckerboard.neg {A : _root_.Matrix (Fin 2) (Fin 2) R} (hA : IsPosCheckerboard A) :
    IsNegCheckerboard (-A) :=
  isPosCheckerboard_neg_iff.mp hA

/-- Negating a negative checkerboard matrix yields a positive checkerboard matrix. -/
theorem IsNegCheckerboard.neg {A : _root_.Matrix (Fin 2) (Fin 2) R} (hA : IsNegCheckerboard A) :
    IsPosCheckerboard (-A) :=
  hA

end CheckerboardDefs

section CheckerboardOrder

variable {R : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]

/-- The trace of a positive checkerboard matrix is strictly positive. -/
theorem IsPosCheckerboard.trace_pos {A : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsPosCheckerboard A) : 0 < A.trace := by
  rw [trace_fin_two]
  exact add_pos hA.zero_zero_pos hA.one_one_pos

/-- Characterization of `PaperLib.Matrix.IsNegCheckerboard` in terms of determinant and entry
signs. -/
theorem isNegCheckerboard_iff {A : _root_.Matrix (Fin 2) (Fin 2) R} :
    IsNegCheckerboard A ↔
      A.det = 1 ∧ A 0 0 < 0 ∧ A 1 1 < 0 ∧ 0 < A 0 1 ∧ 0 < A 1 0 := by
  simp [IsNegCheckerboard, isPosCheckerboard_iff, det_neg]

/-- A negative checkerboard matrix has determinant `1`. -/
theorem IsNegCheckerboard.det_eq_one {A : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsNegCheckerboard A) : A.det = 1 :=
  (isNegCheckerboard_iff.mp hA).1

/-- The `(0, 0)` entry of a negative checkerboard matrix is strictly negative. -/
theorem IsNegCheckerboard.zero_zero_neg {A : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsNegCheckerboard A) : A 0 0 < 0 :=
  (isNegCheckerboard_iff.mp hA).2.1

/-- The `(1, 1)` entry of a negative checkerboard matrix is strictly negative. -/
theorem IsNegCheckerboard.one_one_neg {A : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsNegCheckerboard A) : A 1 1 < 0 :=
  (isNegCheckerboard_iff.mp hA).2.2.1

/-- The `(0, 1)` entry of a negative checkerboard matrix is strictly positive. -/
theorem IsNegCheckerboard.zero_one_pos {A : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsNegCheckerboard A) : 0 < A 0 1 :=
  (isNegCheckerboard_iff.mp hA).2.2.2.1

/-- The `(1, 0)` entry of a negative checkerboard matrix is strictly positive. -/
theorem IsNegCheckerboard.one_zero_pos {A : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsNegCheckerboard A) : 0 < A 1 0 :=
  (isNegCheckerboard_iff.mp hA).2.2.2.2

/-- The trace of a negative checkerboard matrix is strictly negative. -/
theorem IsNegCheckerboard.trace_neg {A : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsNegCheckerboard A) : A.trace < 0 := by
  rw [trace_fin_two]
  exact add_neg hA.zero_zero_neg hA.one_one_neg

/-- The positive checkerboard matrices form a multiplicative semigroup: if `A` and `B` satisfy
`IsPosCheckerboard`, then so does `A * B`. -/
theorem IsPosCheckerboard.mul {A B : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsPosCheckerboard A) (hB : IsPosCheckerboard B) :
    IsPosCheckerboard (A * B) := by
  refine ⟨by rw [det_mul, hA.det_eq_one, hB.det_eq_one, mul_one], ?_, ?_, ?_, ?_⟩
  · rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
    exact add_pos (mul_pos hA.zero_zero_pos hB.zero_zero_pos)
      (mul_pos_of_neg_of_neg hA.zero_one_neg hB.one_zero_neg)
  · rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
    exact add_pos (mul_pos_of_neg_of_neg hA.one_zero_neg hB.zero_one_neg)
      (mul_pos hA.one_one_pos hB.one_one_pos)
  · rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
    exact add_neg (mul_neg_of_pos_of_neg hA.zero_zero_pos hB.zero_one_neg)
      (mul_neg_of_neg_of_pos hA.zero_one_neg hB.one_one_pos)
  · rw [_root_.Matrix.mul_apply, Fin.sum_univ_two]
    exact add_neg (mul_neg_of_neg_of_pos hA.one_zero_neg hB.zero_zero_pos)
      (mul_neg_of_pos_of_neg hA.one_one_pos hB.one_zero_neg)

/-- The product of two negative checkerboard matrices is a positive checkerboard matrix. -/
theorem IsNegCheckerboard.mul {A B : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsNegCheckerboard A) (hB : IsNegCheckerboard B) :
    IsPosCheckerboard (A * B) := by
  rw [← neg_mul_neg]
  exact hA.neg.mul hB.neg

/-- Every nonzero natural power of a positive checkerboard matrix is a positive checkerboard
matrix. -/
theorem IsPosCheckerboard.pow {A : _root_.Matrix (Fin 2) (Fin 2) R} (hA : IsPosCheckerboard A)
    {k : ℕ} (hk : k ≠ 0) : IsPosCheckerboard (A ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  induction m with
  | zero => simpa using hA
  | succ m ih =>
    rw [pow_succ']
    exact hA.mul (ih m.succ_ne_zero)

/-- The product of a positive and a negative checkerboard matrix is a negative checkerboard
matrix. -/
theorem IsPosCheckerboard.mul_isNegCheckerboard {A B : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsPosCheckerboard A) (hB : IsNegCheckerboard B) :
    IsNegCheckerboard (A * B) := by
  rw [isNegCheckerboard_def, ← mul_neg]
  exact hA.mul hB.neg

/-- The product of a negative and a positive checkerboard matrix is a negative checkerboard
matrix. -/
theorem IsNegCheckerboard.mul_isPosCheckerboard {A B : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsNegCheckerboard A) (hB : IsPosCheckerboard B) :
    IsNegCheckerboard (A * B) := by
  rw [isNegCheckerboard_def, ← neg_mul]
  exact hA.neg.mul hB

/-- **Checkerboard parity for nonempty list products**: if `L` is a nonempty list of negative
checkerboard matrices, then `L.prod` is positive checkerboard when `L.length` is even and
negative checkerboard when `L.length` is odd. -/
theorem listProd_isPosOrNegCheckerboard {L : List (_root_.Matrix (Fin 2) (Fin 2) R)}
    (hL : L ≠ []) (hmem : ∀ M ∈ L, IsNegCheckerboard M) :
    (Even L.length → IsPosCheckerboard L.prod) ∧
      (Odd L.length → IsNegCheckerboard L.prod) := by
  induction L with
  | nil => exact (hL rfl).elim
  | cons M t ih =>
    by_cases ht : t = []
    · subst ht
      simp only [List.length_singleton, List.prod_singleton, Nat.not_even_one, IsEmpty.forall_iff,
        true_and]
      intro _
      exact hmem M List.mem_cons_self
    · have ih' := ih ht (fun N hN ↦ hmem N (List.mem_cons_of_mem M hN))
      have hM : IsNegCheckerboard M := hmem M List.mem_cons_self
      rw [List.length_cons, List.prod_cons]
      refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
      · exact hM.mul (ih'.2 (Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)))
      · exact hM.mul_isPosCheckerboard (ih'.1 (Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)))

end CheckerboardOrder

section CheckerboardAbs

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Non-cancellation of diagonal entries in the trace**: for any `A` in
`IsPosCheckerboard ∪ IsNegCheckerboard`, `|A.trace| = |A 0 0| + |A 1 1|`. -/
theorem abs_trace_eq_add_abs_diag {A : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsPosCheckerboard A ∨ IsNegCheckerboard A) :
    |A.trace| = |A 0 0| + |A 1 1| := by
  rcases hA with hA | hA
  · rw [abs_of_pos hA.trace_pos, trace_fin_two, abs_of_pos hA.zero_zero_pos,
      abs_of_pos hA.one_one_pos]
  · rw [abs_of_neg hA.trace_neg, trace_fin_two, abs_of_neg hA.zero_zero_neg,
      abs_of_neg hA.one_one_neg, neg_add]

/-- Non-cancelling `(0, 0)`-entry product lower bound for positive checkerboard matrices:
`|A 0 0| * |B 0 0| < |(A * B) 0 0|`. -/
theorem IsPosCheckerboard.lt_abs_mul_zero_zero {A B : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsPosCheckerboard A) (hB : IsPosCheckerboard B) :
    |A 0 0| * |B 0 0| < |(A * B) 0 0| := by
  have hprod := hA.mul hB
  rw [abs_of_pos hA.zero_zero_pos, abs_of_pos hB.zero_zero_pos,
    abs_of_pos hprod.zero_zero_pos, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  exact lt_add_of_pos_right _ (mul_pos_of_neg_of_neg hA.zero_one_neg hB.one_zero_neg)

/-- Non-cancelling `(1, 1)`-entry product lower bound for positive checkerboard matrices:
`|A 1 1| * |B 1 1| < |(A * B) 1 1|`. -/
theorem IsPosCheckerboard.lt_abs_mul_one_one {A B : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsPosCheckerboard A) (hB : IsPosCheckerboard B) :
    |A 1 1| * |B 1 1| < |(A * B) 1 1| := by
  have hprod := hA.mul hB
  rw [abs_of_pos hA.one_one_pos, abs_of_pos hB.one_one_pos,
    abs_of_pos hprod.one_one_pos, _root_.Matrix.mul_apply, Fin.sum_univ_two]
  exact lt_add_of_pos_left _ (mul_pos_of_neg_of_neg hA.one_zero_neg hB.zero_one_neg)

/-- Non-cancelling diagonal-entry product lower bounds for any pair of positive or negative
checkerboard matrices: `|A 0 0| * |B 0 0| < |(A * B) 0 0|` and
`|A 1 1| * |B 1 1| < |(A * B) 1 1|`. -/
theorem lt_abs_mul_diag_of_pos_or_neg {A B : _root_.Matrix (Fin 2) (Fin 2) R}
    (hA : IsPosCheckerboard A ∨ IsNegCheckerboard A)
    (hB : IsPosCheckerboard B ∨ IsNegCheckerboard B) :
    |A 0 0| * |B 0 0| < |(A * B) 0 0| ∧ |A 1 1| * |B 1 1| < |(A * B) 1 1| := by
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact ⟨hA.lt_abs_mul_zero_zero hB, hA.lt_abs_mul_one_one hB⟩
  · have h0 := hA.lt_abs_mul_zero_zero hB.neg
    have h1 := hA.lt_abs_mul_one_one hB.neg
    rw [_root_.Matrix.mul_neg, _root_.Matrix.neg_apply, _root_.Matrix.neg_apply, abs_neg]
      at h0 h1
    simpa only [_root_.Matrix.neg_apply, abs_neg] using And.intro h0 h1
  · have h0 := hA.neg.lt_abs_mul_zero_zero hB
    have h1 := hA.neg.lt_abs_mul_one_one hB
    rw [_root_.Matrix.neg_mul, _root_.Matrix.neg_apply, _root_.Matrix.neg_apply, abs_neg]
      at h0 h1
    simpa only [_root_.Matrix.neg_apply, abs_neg] using And.intro h0 h1
  · have h0 := hA.neg.lt_abs_mul_zero_zero hB.neg
    have h1 := hA.neg.lt_abs_mul_one_one hB.neg
    rw [neg_mul_neg] at h0 h1
    simpa only [_root_.Matrix.neg_apply, abs_neg] using And.intro h0 h1

/-- **Exponential diagonal and trace growth for checkerboard products**: if `0 ≤ c` and every
element `M` of a nonempty list `L` satisfies `IsPosCheckerboard M ∨ IsNegCheckerboard M`,
`c ≤ |M 0 0|`, and `c ≤ |M 1 1|`, then `c ^ L.length ≤ |L.prod 0 0|`, `c ^ L.length ≤ |L.prod 1 1|`,
and `2 * c ^ L.length ≤ |L.prod.trace|`. -/
theorem pow_le_abs_diag_listProd_of_pos_or_neg {c : R} (hc : 0 ≤ c)
    {L : List (_root_.Matrix (Fin 2) (Fin 2) R)} (hL : L ≠ [])
    (hmem : ∀ M ∈ L,
      (IsPosCheckerboard M ∨ IsNegCheckerboard M) ∧ c ≤ |M 0 0| ∧ c ≤ |M 1 1|) :
    c ^ L.length ≤ |L.prod 0 0| ∧ c ^ L.length ≤ |L.prod 1 1| ∧
      2 * c ^ L.length ≤ |L.prod.trace| := by
  have hind : ∀ {K : List (_root_.Matrix (Fin 2) (Fin 2) R)}, K ≠ [] →
      (∀ M ∈ K, (IsPosCheckerboard M ∨ IsNegCheckerboard M) ∧ c ≤ |M 0 0| ∧ c ≤ |M 1 1|) →
      (IsPosCheckerboard K.prod ∨ IsNegCheckerboard K.prod) ∧
        c ^ K.length ≤ |K.prod 0 0| ∧ c ^ K.length ≤ |K.prod 1 1| := by
    intro K hK hKmem
    induction K with
    | nil => exact (hK rfl).elim
    | cons M t ih =>
      have hM := hKmem M List.mem_cons_self
      by_cases ht : t = []
      · subst ht
        simpa [pow_one] using hM
      · obtain ⟨ht_cls, ih0, ih1⟩ := ih ht (fun N hN ↦ hKmem N (List.mem_cons_of_mem M hN))
        have hcls : IsPosCheckerboard (M * t.prod) ∨ IsNegCheckerboard (M * t.prod) := by
          rcases hM.1 with hMp | hMn <;> rcases ht_cls with htp | htn
          · exact Or.inl (hMp.mul htp)
          · exact Or.inr (hMp.mul_isNegCheckerboard htn)
          · exact Or.inr (hMn.mul_isPosCheckerboard htp)
          · exact Or.inl (hMn.mul htn)
        have hmul := lt_abs_mul_diag_of_pos_or_neg hM.1 ht_cls
        rw [List.length_cons, List.prod_cons, pow_succ']
        have h0 : c * c ^ t.length ≤ |M 0 0| * |t.prod 0 0| :=
          mul_le_mul hM.2.1 ih0 (pow_nonneg hc _) (abs_nonneg _)
        have h1 : c * c ^ t.length ≤ |M 1 1| * |t.prod 1 1| :=
          mul_le_mul hM.2.2 ih1 (pow_nonneg hc _) (abs_nonneg _)
        exact ⟨hcls, h0.trans hmul.1.le, h1.trans hmul.2.le⟩
  obtain ⟨hcls, h0, h1⟩ := hind hL hmem
  refine ⟨h0, h1, ?_⟩
  rw [abs_trace_eq_add_abs_diag hcls, two_mul]
  exact add_le_add h0 h1

/-- **Exponential diagonal and trace growth for negative checkerboard products**: if `0 ≤ c` and
every element `M` of a nonempty list `L` satisfies `IsNegCheckerboard M`, `c ≤ |M 0 0|`, and
`c ≤ |M 1 1|`, then `c ^ L.length ≤ |L.prod 0 0|`, `c ^ L.length ≤ |L.prod 1 1|`, and
`2 * c ^ L.length ≤ |L.prod.trace|`. -/
theorem pow_le_abs_diag_listProd_of_isNegCheckerboard {c : R} (hc : 0 ≤ c)
    {L : List (_root_.Matrix (Fin 2) (Fin 2) R)} (hL : L ≠ [])
    (hmem : ∀ M ∈ L, IsNegCheckerboard M ∧ c ≤ |M 0 0| ∧ c ≤ |M 1 1|) :
    c ^ L.length ≤ |L.prod 0 0| ∧ c ^ L.length ≤ |L.prod 1 1| ∧
      2 * c ^ L.length ≤ |L.prod.trace| :=
  pow_le_abs_diag_listProd_of_pos_or_neg hc hL fun M hM ↦
    ⟨Or.inr (hmem M hM).1, (hmem M hM).2⟩

end CheckerboardAbs

/-! ### 3. Concrete `SL(2, ℤ)` and Real Matrix Witnesses -/

section Witnesses

private theorem sl2_pow_three_trace_witness :
    ∃ A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (A : _root_.Matrix (Fin 2) (Fin 2) ℤ).trace = 3 ∧
      ((A ^ 3 : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ) :
          _root_.Matrix (Fin 2) (Fin 2) ℤ).trace = 18 ∧
      ((A ^ 3 : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ) :
          _root_.Matrix (Fin 2) (Fin 2) ℤ).trace =
        (Polynomial.Chebyshev.C ℤ 3).eval (A : _root_.Matrix (Fin 2) (Fin 2) ℤ).trace ∧
      ((A ^ 3 : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ) :
          _root_.Matrix (Fin 2) (Fin 2) ℤ) =
        (8 : ℤ) • (A : _root_.Matrix (Fin 2) (Fin 2) ℤ) - (3 : ℤ) • 1 := by
  let M : _root_.Matrix (Fin 2) (Fin 2) ℤ := _root_.Matrix.of ![![2, 1], ![1, 1]]
  let A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨M, by decide⟩
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · exact SpecialLinearGroup.trace_pow_eq_chebyshevC A 3
  · have hpow := SpecialLinearGroup.coe_pow_eq_chebyshevS_smul_sub A 3
    have htr : (A : _root_.Matrix (Fin 2) (Fin 2) ℤ).trace = 3 := by decide
    have hS2 : (Polynomial.Chebyshev.S ℤ (((3 : ℕ) : ℤ) - 1)).eval (3 : ℤ) = 8 := by
      norm_num [Polynomial.Chebyshev.S_two]
    have hS1 : (Polynomial.Chebyshev.S ℤ (((3 : ℕ) : ℤ) - 2)).eval (3 : ℤ) = 3 := by
      norm_num [Polynomial.Chebyshev.S_one]
    rw [htr, hS2, hS1] at hpow
    exact hpow

private theorem exists_isNegCheckerboard_real_witness :
    ∃ M : _root_.Matrix (Fin 2) (Fin 2) ℝ,
      IsNegCheckerboard M ∧ IsPosCheckerboard (M * M) ∧
      ∀ k : ℕ, 0 < k →
        let L := List.replicate k M
        (2 : ℝ) ^ k ≤ |L.prod 0 0| ∧ (2 : ℝ) ^ k ≤ |L.prod 1 1| ∧
          2 * (2 : ℝ) ^ k ≤ |L.prod.trace| := by
  let M : _root_.Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of ![![-2, 1], ![3, -2]]
  have hM : IsNegCheckerboard M := by
    rw [isNegCheckerboard_iff, det_fin_two]
    norm_num [M]
  refine ⟨M, hM, hM.mul hM, fun k hk ↦ ?_⟩
  have hne : List.replicate k M ≠ [] := by
    simp [List.replicate_eq_nil_iff, hk.ne']
  have hbounds := pow_le_abs_diag_listProd_of_isNegCheckerboard (c := (2 : ℝ)) (by norm_num) hne
    fun N hN ↦ by
      rcases List.eq_of_mem_replicate hN with rfl
      refine ⟨hM, ?_, ?_⟩ <;> norm_num [M]
  simpa [List.length_replicate] using hbounds

private theorem exists_trace_mul_gt_avg_sq_sub_two_witness :
    ∃ A B : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ,
      ¬ (A : _root_.Matrix (Fin 2) (Fin 2) ℤ).IsSymm ∧
      ¬ (B : _root_.Matrix (Fin 2) (Fin 2) ℤ).IsSymm ∧
      (A : _root_.Matrix (Fin 2) (Fin 2) ℤ).trace = 10 ∧
      (B : _root_.Matrix (Fin 2) (Fin 2) ℤ).trace = 10 ∧
      ((A * B : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ) :
          _root_.Matrix (Fin 2) (Fin 2) ℤ).trace = 162 ∧
      ((A : _root_.Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 +
          (B : _root_.Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2) / 2 - 2 <
        ((A * B : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ) :
          _root_.Matrix (Fin 2) (Fin 2) ℤ).trace := by
  let MA : _root_.Matrix (Fin 2) (Fin 2) ℤ := _root_.Matrix.of ![![3, 10], ![2, 7]]
  let MB : _root_.Matrix (Fin 2) (Fin 2) ℤ := _root_.Matrix.of ![![3, 2], ![10, 7]]
  let A : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨MA, by decide⟩
  let B : _root_.Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨MB, by decide⟩
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h01 := congr_fun₂ h 0 1
    simp [A, MA] at h01
  · intro h
    have h01 := congr_fun₂ h 0 1
    simp [B, MB] at h01
  · decide
  · decide
  · decide
  · decide

end Witnesses

end PaperLib.Matrix
