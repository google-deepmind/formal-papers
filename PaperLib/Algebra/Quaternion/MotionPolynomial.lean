module

public import PaperLib.Algebra.DualNumber.Basic
public import PaperLib.Algebra.Quaternion.SpatialRotation
public import Mathlib.Algebra.DualQuaternion
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Dual Quaternion Motion Polynomials and Projective Study Kinematics

This module develops dual quaternion polynomials `Polynomial ℍ[R[ε]]`, motion polynomials on
Study's quadric, the projective Study displacement action, and the rotation-versus-translation
classification of linear monic motion polynomials:

1. **Conjugate polynomials, primal/dual projections, and scalar evaluation
   (`Quaternion.conjPoly`, `Quaternion.primalPoly`, `Quaternion.dualPoly`,
   `Quaternion.evalPoly`)**:
   coefficient-wise quaternion conjugation `P ↦ P^*` as an anti-multiplicative involution on
   `Polynomial ℍ[R[ε]]`, decomposition into primal and dual quaternion polynomials and their four
   scalar coordinate polynomials, and evaluation at central scalars `t : R`.
2. **Motion polynomials (`Quaternion.IsMotionPolynomial`, `Quaternion.normPoly`)**:
   characterization of polynomials `P` whose norm polynomial `P * conjPoly P` lies in `R[t]`,
   coordinate orthogonality criteria, closure under multiplication and real-polynomial scaling,
   and pointwise Study condition on `evalPoly P t`.
3. **Projective Study embedding and displacement action (`Quaternion.projPointEmbed`,
   `Quaternion.studyAct`, `Quaternion.studyActAffine`)**:
   embedding `[x₀, x₁, x₂, x₃] ↦ x₀ + ε(x₁ i + x₂ j + x₃ k)`, the multiplicative and
   projectively invariant Study action `(p - ε d)(x₀ + ε x)(p^* + ε d^*)`, and its affine
   Euclidean specialization on `EuclideanSpace ℝ (Fin 3)`.
4. **Linear monic motion polynomials (`Quaternion.isMotionPolynomial_X_sub_C_iff`)**:
   characterization of `t - (p + ε d)` as a motion polynomial (`d₀ = 0` and
   `p₁ d₁ + p₂ d₂ + p₃ d₃ = 0`), classification into rotations (non-real roots of `‖t - h‖`,
   fixing the Plücker axis `[p₁, p₂, p₃, -d₁, -d₂, -d₃]`) and translations (real roots of
   `‖t - h‖`, translating along `[d₁, d₂, d₃]`).

Vertical Darboux motion polynomials and their trajectory and factorization properties are
developed in `PaperLib.Algebra.Quaternion.DarbouxMotion`.

## Main declarations

* `Quaternion.conjPoly`, `Quaternion.normPoly`, `Quaternion.evalPoly`: conjugate polynomial,
  norm polynomial `P * conjPoly P`, and central scalar evaluation on `Polynomial ℍ[R[ε]]`.
* `Quaternion.primalPoly`, `Quaternion.dualPoly`, `Quaternion.rePoly`, `Quaternion.imIPoly`,
  `Quaternion.imJPoly`, `Quaternion.imKPoly`: primal/dual and scalar-coordinate projections.
* `Quaternion.IsMotionPolynomial`, `Quaternion.isMotionPolynomial_iff_dualPoly_re_eq_zero`: motion
  polynomial predicate and coordinate criterion.
* `Quaternion.projPointEmbed`, `Quaternion.dualConj`, `Quaternion.studyAct`,
  `Quaternion.studyActAffine`: projective point embedding and Study rigid displacement action.
* `Quaternion.isMotionPolynomial_X_sub_C_iff`,
  `Quaternion.linearMotionPoly_rotation_fixes_plucker_axis`,
  `Quaternion.linearMotionPoly_translation_eq`: rotation/translation dichotomy and Plücker axes
  for linear monic motion polynomials.

## References

* Johannes Siegele, Martin Pfurner, *An Overconstrained Vertical Darboux Mechanism*,
  arXiv:2307.16546 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial TrivSqZeroExt DualNumber
open scoped Quaternion RealInnerProductSpace

namespace Quaternion

/-! ### 1. Conjugate polynomials, component projections, and central scalar evaluation -/

section PolynomialComponents

variable {R : Type*} [CommRing R]

private lemma coeff_sum_monomial {A B : Type*} [Semiring A] [Semiring B]
    (f : A → B) (hf : f 0 = 0) (P : Polynomial A) (n : ℕ) :
    (P.sum fun k a ↦ Polynomial.monomial k (f a)).coeff n = f (P.coeff n) := by
  rw [Polynomial.coeff_sum]
  simp only [Polynomial.coeff_monomial_apply]
  rw [Polynomial.sum_def, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, hf]

/-- Coefficient-wise quaternion conjugation `P ↦ P^*` on `Polynomial ℍ[R[ε]]`. -/
noncomputable def conjPoly (P : Polynomial ℍ[R[ε]]) : Polynomial ℍ[R[ε]] :=
  P.sum fun n q ↦ Polynomial.monomial n (star q)

/-- Explicit definition of `Quaternion.conjPoly`. -/
theorem conjPoly_def (P : Polynomial ℍ[R[ε]]) :
    conjPoly P = P.sum fun n q ↦ Polynomial.monomial n (star q) := rfl

@[simp, grind =] theorem coeff_conjPoly (P : Polynomial ℍ[R[ε]]) (n : ℕ) :
    (conjPoly P).coeff n = star (P.coeff n) :=
  coeff_sum_monomial star (star_zero _) P n

@[simp, grind =] theorem conjPoly_conjPoly (P : Polynomial ℍ[R[ε]]) :
    conjPoly (conjPoly P) = P := by
  ext n : 2; simp

@[simp, grind =] theorem conjPoly_zero : conjPoly (0 : Polynomial ℍ[R[ε]]) = 0 := by
  ext n : 2; simp

@[simp, grind =] theorem conjPoly_one : conjPoly (1 : Polynomial ℍ[R[ε]]) = 1 := by
  ext n : 2; simp only [coeff_conjPoly, Polynomial.coeff_one]; split_ifs <;> simp

@[simp, grind =] theorem conjPoly_C (q : ℍ[R[ε]]) :
    conjPoly (Polynomial.C q) = Polynomial.C (star q) := by
  ext n : 2; simp only [coeff_conjPoly, Polynomial.coeff_C]; split_ifs <;> simp

@[simp, grind =] theorem conjPoly_X :
    conjPoly (Polynomial.X : Polynomial ℍ[R[ε]]) = Polynomial.X := by
  ext n : 2; simp only [coeff_conjPoly, Polynomial.coeff_X]; split_ifs <;> simp

@[simp, grind =] theorem conjPoly_add (P Q : Polynomial ℍ[R[ε]]) :
    conjPoly (P + Q) = conjPoly P + conjPoly Q := by
  ext n : 2; simp

@[simp, grind =] theorem conjPoly_neg (P : Polynomial ℍ[R[ε]]) :
    conjPoly (-P) = -conjPoly P := by
  ext n : 2; simp

@[simp, grind =] theorem conjPoly_sub (P Q : Polynomial ℍ[R[ε]]) :
    conjPoly (P - Q) = conjPoly P - conjPoly Q := by
  ext n : 2; simp

/-- `Quaternion.conjPoly` is anti-multiplicative: `conjPoly (P * Q) = conjPoly Q * conjPoly P`. -/
@[simp, grind =] theorem conjPoly_mul (P Q : Polynomial ℍ[R[ε]]) :
    conjPoly (P * Q) = conjPoly Q * conjPoly P := by
  ext n : 2
  simp only [coeff_conjPoly, Polynomial.coeff_mul, star_sum, star_mul]
  exact Finset.sum_equiv (Equiv.prodComm ℕ ℕ)
    (fun ⟨i, j⟩ ↦ by simp [Finset.mem_antidiagonal, add_comm])
    (fun ⟨i, j⟩ _ ↦ rfl)

@[simp, grind =] theorem conjPoly_smul (r : R) (P : Polynomial ℍ[R[ε]]) :
    conjPoly (r • P) = r • conjPoly P := by
  rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_apply]
  have hstar : star (algebraMap R ℍ[R[ε]] r) = algebraMap R ℍ[R[ε]] r := by
    ext <;> simp [Algebra.algebraMap_eq_smul_one]
  ext n : 2
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, hstar, Algebra.commutes]

@[simp, grind =] theorem conjPoly_pow (P : Polynomial ℍ[R[ε]]) (n : ℕ) :
    conjPoly (P ^ n) = conjPoly P ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ', conjPoly_mul, ih]

@[simp, grind =] theorem conjPoly_map_algebraMap (f : Polynomial R) :
    conjPoly (f.map (algebraMap R ℍ[R[ε]])) = f.map (algebraMap R ℍ[R[ε]]) := by
  ext n : 2
  simp only [coeff_conjPoly, Polynomial.coeff_map]
  ext <;> simp [Algebra.algebraMap_eq_smul_one]

/-- Primal quaternion polynomial part of `P : Polynomial ℍ[R[ε]]`. -/
noncomputable def primalPoly (P : Polynomial ℍ[R[ε]]) : Polynomial ℍ[R] :=
  P.sum fun n q ↦ Polynomial.monomial n (Quaternion.dualNumberEquiv q).fst

/-- Dual quaternion polynomial part of `P : Polynomial ℍ[R[ε]]`. -/
noncomputable def dualPoly (P : Polynomial ℍ[R[ε]]) : Polynomial ℍ[R] :=
  P.sum fun n q ↦ Polynomial.monomial n (Quaternion.dualNumberEquiv q).snd

/-- Explicit definition of `Quaternion.primalPoly`. -/
theorem primalPoly_def (P : Polynomial ℍ[R[ε]]) :
    primalPoly P = P.sum fun n q ↦ Polynomial.monomial n (Quaternion.dualNumberEquiv q).fst := rfl

/-- Explicit definition of `Quaternion.dualPoly`. -/
theorem dualPoly_def (P : Polynomial ℍ[R[ε]]) :
    dualPoly P = P.sum fun n q ↦ Polynomial.monomial n (Quaternion.dualNumberEquiv q).snd := rfl

@[simp, grind =] theorem coeff_primalPoly (P : Polynomial ℍ[R[ε]]) (n : ℕ) :
    (primalPoly P).coeff n = (Quaternion.dualNumberEquiv (P.coeff n)).fst :=
  coeff_sum_monomial _ (by simp) P n

@[simp, grind =] theorem coeff_dualPoly (P : Polynomial ℍ[R[ε]]) (n : ℕ) :
    (dualPoly P).coeff n = (Quaternion.dualNumberEquiv (P.coeff n)).snd :=
  coeff_sum_monomial _ (by simp) P n

@[simp, grind =] theorem primalPoly_zero : primalPoly (0 : Polynomial ℍ[R[ε]]) = 0 := by
  ext n : 2; simp

@[simp, grind =] theorem dualPoly_zero : dualPoly (0 : Polynomial ℍ[R[ε]]) = 0 := by
  ext n : 2; simp

@[simp, grind =] theorem primalPoly_one : primalPoly (1 : Polynomial ℍ[R[ε]]) = 1 := by
  ext n : 2; simp only [coeff_primalPoly, Polynomial.coeff_one]; split_ifs <;> simp

@[simp, grind =] theorem dualPoly_one : dualPoly (1 : Polynomial ℍ[R[ε]]) = 0 := by
  ext n : 2; simp only [coeff_dualPoly, Polynomial.coeff_one, Polynomial.coeff_zero]
  split_ifs <;> simp

@[simp, grind =] theorem primalPoly_C (q : ℍ[R[ε]]) :
    primalPoly (Polynomial.C q) = Polynomial.C (Quaternion.dualNumberEquiv q).fst := by
  ext n : 2; simp only [coeff_primalPoly, Polynomial.coeff_C]; split_ifs <;> simp

@[simp, grind =] theorem dualPoly_C (q : ℍ[R[ε]]) :
    dualPoly (Polynomial.C q) = Polynomial.C (Quaternion.dualNumberEquiv q).snd := by
  ext n : 2; simp only [coeff_dualPoly, Polynomial.coeff_C]; split_ifs <;> simp

@[simp, grind =] theorem primalPoly_X :
    primalPoly (Polynomial.X : Polynomial ℍ[R[ε]]) = Polynomial.X := by
  ext n : 2; simp only [coeff_primalPoly, Polynomial.coeff_X]; split_ifs <;> simp

@[simp, grind =] theorem dualPoly_X :
    dualPoly (Polynomial.X : Polynomial ℍ[R[ε]]) = 0 := by
  ext n : 2; simp only [coeff_dualPoly, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

@[simp, grind =] theorem primalPoly_add (P Q : Polynomial ℍ[R[ε]]) :
    primalPoly (P + Q) = primalPoly P + primalPoly Q := by
  ext n : 2; simp

@[simp, grind =] theorem dualPoly_add (P Q : Polynomial ℍ[R[ε]]) :
    dualPoly (P + Q) = dualPoly P + dualPoly Q := by
  ext n : 2; simp

@[simp, grind =] theorem primalPoly_neg (P : Polynomial ℍ[R[ε]]) :
    primalPoly (-P) = -primalPoly P := by
  ext n : 2; simp

@[simp, grind =] theorem dualPoly_neg (P : Polynomial ℍ[R[ε]]) :
    dualPoly (-P) = -dualPoly P := by
  ext n : 2; simp

@[simp, grind =] theorem primalPoly_sub (P Q : Polynomial ℍ[R[ε]]) :
    primalPoly (P - Q) = primalPoly P - primalPoly Q := by
  ext n : 2; simp

@[simp, grind =] theorem dualPoly_sub (P Q : Polynomial ℍ[R[ε]]) :
    dualPoly (P - Q) = dualPoly P - dualPoly Q := by
  ext n : 2; simp

@[simp, grind =] theorem primalPoly_smul (r : R) (P : Polynomial ℍ[R[ε]]) :
    primalPoly (r • P) = r • primalPoly P := by
  ext n : 2; simp [map_smul]

@[simp, grind =] theorem dualPoly_smul (r : R) (P : Polynomial ℍ[R[ε]]) :
    dualPoly (r • P) = r • dualPoly P := by
  ext n : 2; simp [map_smul]

/-- The primal polynomial projection is multiplicative on `Polynomial ℍ[R[ε]]`. -/
@[simp, grind =] theorem primalPoly_mul (P Q : Polynomial ℍ[R[ε]]) :
    primalPoly (P * Q) = primalPoly P * primalPoly Q := by
  ext n : 2
  simp only [coeff_primalPoly, Polynomial.coeff_mul, map_sum, TrivSqZeroExt.fst_sum, map_mul,
    TrivSqZeroExt.fst_mul]

/-- Leibniz rule for the dual polynomial projection of a product in `Polynomial ℍ[R[ε]]`. -/
@[simp, grind =] theorem dualPoly_mul (P Q : Polynomial ℍ[R[ε]]) :
    dualPoly (P * Q) = primalPoly P * dualPoly Q + dualPoly P * primalPoly Q := by
  ext n : 2
  simp only [coeff_dualPoly, Polynomial.coeff_mul, map_sum, TrivSqZeroExt.snd_sum, map_mul,
    DualNumber.snd_mul, coeff_primalPoly, Polynomial.coeff_add, Finset.sum_add_distrib]

@[simp, grind =] theorem primalPoly_map_algebraMap (f : Polynomial R) :
    primalPoly (f.map (algebraMap R ℍ[R[ε]])) = f.map (algebraMap R ℍ[R]) := by
  ext n : 2
  simp only [coeff_primalPoly, Polynomial.coeff_map]
  ext <;> simp [Algebra.algebraMap_eq_smul_one]

@[simp, grind =] theorem dualPoly_map_algebraMap (f : Polynomial R) :
    dualPoly (f.map (algebraMap R ℍ[R[ε]])) = 0 := by
  ext n : 2
  simp only [coeff_dualPoly, Polynomial.coeff_map, Polynomial.coeff_zero]
  ext <;> simp [Algebra.algebraMap_eq_smul_one]

/-- Two dual-quaternion polynomials over `R` are equal when their primal and dual polynomial
projections coincide. -/
theorem poly_dualQuat_ext {P Q : Polynomial ℍ[R[ε]]}
    (hp : primalPoly P = primalPoly Q) (hd : dualPoly P = dualPoly Q) : P = Q := by
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦
    Quaternion.dualNumberEquiv.injective (TrivSqZeroExt.ext ?_ ?_)
  · simpa using congrArg (fun f : Polynomial ℍ[R] ↦ f.coeff n) hp
  · simpa using congrArg (fun f : Polynomial ℍ[R] ↦ f.coeff n) hd

/-- Scalar (`re`) polynomial projection on `Polynomial ℍ[R]`. -/
noncomputable def rePoly (P : Polynomial ℍ[R]) : Polynomial R :=
  P.sum fun n q ↦ Polynomial.monomial n q.re

/-- First imaginary (`imI`) polynomial projection on `Polynomial ℍ[R]`. -/
noncomputable def imIPoly (P : Polynomial ℍ[R]) : Polynomial R :=
  P.sum fun n q ↦ Polynomial.monomial n q.imI

/-- Second imaginary (`imJ`) polynomial projection on `Polynomial ℍ[R]`. -/
noncomputable def imJPoly (P : Polynomial ℍ[R]) : Polynomial R :=
  P.sum fun n q ↦ Polynomial.monomial n q.imJ

/-- Third imaginary (`imK`) polynomial projection on `Polynomial ℍ[R]`. -/
noncomputable def imKPoly (P : Polynomial ℍ[R]) : Polynomial R :=
  P.sum fun n q ↦ Polynomial.monomial n q.imK

@[simp, grind =] theorem coeff_rePoly (P : Polynomial ℍ[R]) (n : ℕ) :
    (rePoly P).coeff n = (P.coeff n).re := coeff_sum_monomial _ rfl P n

@[simp, grind =] theorem coeff_imIPoly (P : Polynomial ℍ[R]) (n : ℕ) :
    (imIPoly P).coeff n = (P.coeff n).imI := coeff_sum_monomial _ rfl P n

@[simp, grind =] theorem coeff_imJPoly (P : Polynomial ℍ[R]) (n : ℕ) :
    (imJPoly P).coeff n = (P.coeff n).imJ := coeff_sum_monomial _ rfl P n

@[simp, grind =] theorem coeff_imKPoly (P : Polynomial ℍ[R]) (n : ℕ) :
    (imKPoly P).coeff n = (P.coeff n).imK := coeff_sum_monomial _ rfl P n

@[simp, grind =] theorem rePoly_zero : rePoly (0 : Polynomial ℍ[R]) = 0 := by ext n : 2; simp

@[simp, grind =] theorem imIPoly_zero : imIPoly (0 : Polynomial ℍ[R]) = 0 := by ext n : 2; simp

@[simp, grind =] theorem imJPoly_zero : imJPoly (0 : Polynomial ℍ[R]) = 0 := by ext n : 2; simp

@[simp, grind =] theorem imKPoly_zero : imKPoly (0 : Polynomial ℍ[R]) = 0 := by ext n : 2; simp

@[simp, grind =] theorem rePoly_one : rePoly (1 : Polynomial ℍ[R]) = 1 := by
  ext n : 2; simp only [coeff_rePoly, Polynomial.coeff_one]; split_ifs <;> simp

@[simp, grind =] theorem imIPoly_one : imIPoly (1 : Polynomial ℍ[R]) = 0 := by
  ext n : 2; simp only [coeff_imIPoly, Polynomial.coeff_one, Polynomial.coeff_zero]
  split_ifs <;> simp

@[simp, grind =] theorem imJPoly_one : imJPoly (1 : Polynomial ℍ[R]) = 0 := by
  ext n : 2; simp only [coeff_imJPoly, Polynomial.coeff_one, Polynomial.coeff_zero]
  split_ifs <;> simp

@[simp, grind =] theorem imKPoly_one : imKPoly (1 : Polynomial ℍ[R]) = 0 := by
  ext n : 2; simp only [coeff_imKPoly, Polynomial.coeff_one, Polynomial.coeff_zero]
  split_ifs <;> simp

@[simp, grind =] theorem rePoly_C (q : ℍ[R]) :
    rePoly (Polynomial.C q) = Polynomial.C q.re := by
  ext n : 2; simp only [coeff_rePoly, Polynomial.coeff_C]; split_ifs <;> simp

@[simp, grind =] theorem imIPoly_C (q : ℍ[R]) :
    imIPoly (Polynomial.C q) = Polynomial.C q.imI := by
  ext n : 2; simp only [coeff_imIPoly, Polynomial.coeff_C]; split_ifs <;> simp

@[simp, grind =] theorem imJPoly_C (q : ℍ[R]) :
    imJPoly (Polynomial.C q) = Polynomial.C q.imJ := by
  ext n : 2; simp only [coeff_imJPoly, Polynomial.coeff_C]; split_ifs <;> simp

@[simp, grind =] theorem imKPoly_C (q : ℍ[R]) :
    imKPoly (Polynomial.C q) = Polynomial.C q.imK := by
  ext n : 2; simp only [coeff_imKPoly, Polynomial.coeff_C]; split_ifs <;> simp

@[simp, grind =] theorem rePoly_X :
    rePoly (Polynomial.X : Polynomial ℍ[R]) = Polynomial.X := by
  ext n : 2; simp only [coeff_rePoly, Polynomial.coeff_X]; split_ifs <;> simp

@[simp, grind =] theorem imIPoly_X :
    imIPoly (Polynomial.X : Polynomial ℍ[R]) = 0 := by
  ext n : 2; simp only [coeff_imIPoly, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

@[simp, grind =] theorem imJPoly_X :
    imJPoly (Polynomial.X : Polynomial ℍ[R]) = 0 := by
  ext n : 2; simp only [coeff_imJPoly, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

@[simp, grind =] theorem imKPoly_X :
    imKPoly (Polynomial.X : Polynomial ℍ[R]) = 0 := by
  ext n : 2; simp only [coeff_imKPoly, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

@[simp, grind =] theorem rePoly_add (P Q : Polynomial ℍ[R]) :
    rePoly (P + Q) = rePoly P + rePoly Q := by ext n : 2; simp

@[simp, grind =] theorem imIPoly_add (P Q : Polynomial ℍ[R]) :
    imIPoly (P + Q) = imIPoly P + imIPoly Q := by ext n : 2; simp

@[simp, grind =] theorem imJPoly_add (P Q : Polynomial ℍ[R]) :
    imJPoly (P + Q) = imJPoly P + imJPoly Q := by ext n : 2; simp

@[simp, grind =] theorem imKPoly_add (P Q : Polynomial ℍ[R]) :
    imKPoly (P + Q) = imKPoly P + imKPoly Q := by ext n : 2; simp

@[simp, grind =] theorem rePoly_neg (P : Polynomial ℍ[R]) :
    rePoly (-P) = -rePoly P := by ext n : 2; simp

@[simp, grind =] theorem imIPoly_neg (P : Polynomial ℍ[R]) :
    imIPoly (-P) = -imIPoly P := by ext n : 2; simp

@[simp, grind =] theorem imJPoly_neg (P : Polynomial ℍ[R]) :
    imJPoly (-P) = -imJPoly P := by ext n : 2; simp

@[simp, grind =] theorem imKPoly_neg (P : Polynomial ℍ[R]) :
    imKPoly (-P) = -imKPoly P := by ext n : 2; simp

@[simp, grind =] theorem rePoly_sub (P Q : Polynomial ℍ[R]) :
    rePoly (P - Q) = rePoly P - rePoly Q := by ext n : 2; simp

@[simp, grind =] theorem imIPoly_sub (P Q : Polynomial ℍ[R]) :
    imIPoly (P - Q) = imIPoly P - imIPoly Q := by ext n : 2; simp

@[simp, grind =] theorem imJPoly_sub (P Q : Polynomial ℍ[R]) :
    imJPoly (P - Q) = imJPoly P - imJPoly Q := by ext n : 2; simp

@[simp, grind =] theorem imKPoly_sub (P Q : Polynomial ℍ[R]) :
    imKPoly (P - Q) = imKPoly P - imKPoly Q := by ext n : 2; simp

@[simp, grind =] theorem rePoly_smul (r : R) (P : Polynomial ℍ[R]) :
    rePoly (r • P) = r • rePoly P := by ext n : 2; simp

@[simp, grind =] theorem imIPoly_smul (r : R) (P : Polynomial ℍ[R]) :
    imIPoly (r • P) = r • imIPoly P := by ext n : 2; simp

@[simp, grind =] theorem imJPoly_smul (r : R) (P : Polynomial ℍ[R]) :
    imJPoly (r • P) = r • imJPoly P := by ext n : 2; simp

@[simp, grind =] theorem imKPoly_smul (r : R) (P : Polynomial ℍ[R]) :
    imKPoly (r • P) = r • imKPoly P := by ext n : 2; simp

@[simp, grind =] theorem rePoly_map_algebraMap (f : Polynomial R) :
    rePoly (f.map (algebraMap R ℍ[R])) = f := by ext n : 2; simp

@[simp, grind =] theorem imIPoly_map_algebraMap (f : Polynomial R) :
    imIPoly (f.map (algebraMap R ℍ[R])) = 0 := by ext n : 2; simp

@[simp, grind =] theorem imJPoly_map_algebraMap (f : Polynomial R) :
    imJPoly (f.map (algebraMap R ℍ[R])) = 0 := by ext n : 2; simp

@[simp, grind =] theorem imKPoly_map_algebraMap (f : Polynomial R) :
    imKPoly (f.map (algebraMap R ℍ[R])) = 0 := by ext n : 2; simp

private lemma quat_re_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[R]) :
    (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma quat_imI_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[R]) :
    (∑ x ∈ s, f x).imI = ∑ x ∈ s, (f x).imI := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma quat_imJ_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[R]) :
    (∑ x ∈ s, f x).imJ = ∑ x ∈ s, (f x).imJ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma quat_imK_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[R]) :
    (∑ x ∈ s, f x).imK = ∑ x ∈ s, (f x).imK := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

@[simp, grind =] theorem rePoly_mul (P Q : Polynomial ℍ[R]) :
    rePoly (P * Q) = rePoly P * rePoly Q - imIPoly P * imIPoly Q -
      imJPoly P * imJPoly Q - imKPoly P * imKPoly Q := by
  ext n : 2
  simp only [coeff_rePoly, Polynomial.coeff_mul, Polynomial.coeff_sub,
    coeff_imIPoly, coeff_imJPoly, coeff_imKPoly, quat_re_sum, Quaternion.re_mul,
    Finset.sum_sub_distrib]

@[simp, grind =] theorem imIPoly_mul (P Q : Polynomial ℍ[R]) :
    imIPoly (P * Q) = rePoly P * imIPoly Q + imIPoly P * rePoly Q +
      imJPoly P * imKPoly Q - imKPoly P * imJPoly Q := by
  ext n : 2
  simp only [coeff_imIPoly, Polynomial.coeff_mul, Polynomial.coeff_add,
    Polynomial.coeff_sub, coeff_rePoly, coeff_imJPoly, coeff_imKPoly,
    quat_imI_sum, Quaternion.imI_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

@[simp, grind =] theorem imJPoly_mul (P Q : Polynomial ℍ[R]) :
    imJPoly (P * Q) = rePoly P * imJPoly Q - imIPoly P * imKPoly Q +
      imJPoly P * rePoly Q + imKPoly P * imIPoly Q := by
  ext n : 2
  simp only [coeff_imJPoly, Polynomial.coeff_mul, Polynomial.coeff_add,
    Polynomial.coeff_sub, coeff_rePoly, coeff_imIPoly, coeff_imKPoly,
    quat_imJ_sum, Quaternion.imJ_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

@[simp, grind =] theorem imKPoly_mul (P Q : Polynomial ℍ[R]) :
    imKPoly (P * Q) = rePoly P * imKPoly Q + imIPoly P * imJPoly Q -
      imJPoly P * imIPoly Q + imKPoly P * rePoly Q := by
  ext n : 2
  simp only [coeff_imKPoly, Polynomial.coeff_mul, Polynomial.coeff_add,
    Polynomial.coeff_sub, coeff_rePoly, coeff_imIPoly, coeff_imJPoly,
    quat_imK_sum, Quaternion.imK_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- Extensionality of quaternion polynomials via their four scalar coordinate polynomials. -/
theorem poly_quat_ext {P Q : Polynomial ℍ[R]}
    (hre : rePoly P = rePoly Q) (hi : imIPoly P = imIPoly Q)
    (hj : imJPoly P = imJPoly Q) (hk : imKPoly P = imKPoly Q) : P = Q := by
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦ QuaternionAlgebra.ext ?_ ?_ ?_ ?_
  · simpa using congrArg (fun f : Polynomial R ↦ f.coeff n) hre
  · simpa using congrArg (fun f : Polynomial R ↦ f.coeff n) hi
  · simpa using congrArg (fun f : Polynomial R ↦ f.coeff n) hj
  · simpa using congrArg (fun f : Polynomial R ↦ f.coeff n) hk

/-- Evaluation of `P : Polynomial ℍ[R[ε]]` at a central scalar `t : R`. -/
noncomputable def evalPoly (P : Polynomial ℍ[R[ε]]) (t : R) : ℍ[R[ε]] :=
  P.eval₂ (RingHom.id ℍ[R[ε]]) (algebraMap R ℍ[R[ε]] t)

/-- Explicit definition of `Quaternion.evalPoly`. -/
theorem evalPoly_def (P : Polynomial ℍ[R[ε]]) (t : R) :
    evalPoly P t = P.eval₂ (RingHom.id ℍ[R[ε]]) (algebraMap R ℍ[R[ε]] t) := rfl

@[simp, grind =] theorem evalPoly_zero (t : R) :
    evalPoly (0 : Polynomial ℍ[R[ε]]) t = 0 := by simp [evalPoly_def]

@[simp, grind =] theorem evalPoly_one (t : R) :
    evalPoly (1 : Polynomial ℍ[R[ε]]) t = 1 := by simp [evalPoly_def]

@[simp, grind =] theorem evalPoly_C (q : ℍ[R[ε]]) (t : R) :
    evalPoly (Polynomial.C q) t = q := by simp [evalPoly_def]

@[simp, grind =] theorem evalPoly_X (t : R) :
    evalPoly (Polynomial.X : Polynomial ℍ[R[ε]]) t = algebraMap R ℍ[R[ε]] t := by
  simp [evalPoly_def]

@[simp, grind =] theorem evalPoly_add (P Q : Polynomial ℍ[R[ε]]) (t : R) :
    evalPoly (P + Q) t = evalPoly P t + evalPoly Q t := by
  simp [evalPoly_def, Polynomial.eval₂_add]

@[simp, grind =] theorem evalPoly_neg (P : Polynomial ℍ[R[ε]]) (t : R) :
    evalPoly (-P) t = -evalPoly P t := by
  simp [evalPoly_def, Polynomial.eval₂_neg]

@[simp, grind =] theorem evalPoly_sub (P Q : Polynomial ℍ[R[ε]]) (t : R) :
    evalPoly (P - Q) t = evalPoly P t - evalPoly Q t := by
  simp [evalPoly_def, Polynomial.eval₂_sub]

/-- `Quaternion.evalPoly` at a central scalar `t : R` is multiplicative. -/
@[simp, grind =] theorem evalPoly_mul (P Q : Polynomial ℍ[R[ε]]) (t : R) :
    evalPoly (P * Q) t = evalPoly P t * evalPoly Q t := by
  rw [evalPoly_def, evalPoly_def, evalPoly_def]
  exact Polynomial.eval₂_mul_noncomm _ _ fun k ↦
    (Algebra.commutes (R := R) (A := ℍ[R[ε]]) t (Q.coeff k)).symm

@[simp, grind =] theorem evalPoly_pow (P : Polynomial ℍ[R[ε]]) (n : ℕ) (t : R) :
    evalPoly (P ^ n) t = (evalPoly P t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, evalPoly_mul, ih]

@[simp, grind =] theorem evalPoly_smul (r : R) (P : Polynomial ℍ[R[ε]]) (t : R) :
    evalPoly (r • P) t = r • evalPoly P t := by
  rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_apply]
  simp

@[simp, grind =] theorem evalPoly_map_algebraMap (f : Polynomial R) (t : R) :
    evalPoly (f.map (algebraMap R ℍ[R[ε]])) t = algebraMap R ℍ[R[ε]] (f.eval t) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [Polynomial.map_add, hf, hg]
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X]
      simp only [evalPoly_mul, evalPoly_C, evalPoly_pow, evalPoly_X, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow]

/-- Evaluating `conjPoly P` at a central scalar `t : R` conjugates `evalPoly P t`. -/
@[simp, grind =] theorem evalPoly_conjPoly (P : Polynomial ℍ[R[ε]]) (t : R) :
    evalPoly (conjPoly P) t = star (evalPoly P t) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial n q =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, conjPoly_mul, conjPoly_C, conjPoly_pow, conjPoly_X]
      simp only [evalPoly_mul, evalPoly_C, evalPoly_pow, evalPoly_X, star_mul, star_pow]
      have hstar_t : star (algebraMap R ℍ[R[ε]] t) = algebraMap R ℍ[R[ε]] t := by
        ext <;> simp [Algebra.algebraMap_eq_smul_one]
      rw [hstar_t]

end PolynomialComponents

/-! ### 2. Norm polynomials and motion polynomials -/

section MotionPolynomials

variable {R : Type*} [CommRing R]

/-- Norm polynomial `‖P‖ = P * P^*` of a dual quaternion polynomial `P : Polynomial ℍ[R[ε]]`. -/
noncomputable def normPoly (P : Polynomial ℍ[R[ε]]) : Polynomial ℍ[R[ε]] :=
  P * conjPoly P

/-- Explicit definition of `Quaternion.normPoly`. -/
theorem normPoly_def (P : Polynomial ℍ[R[ε]]) : normPoly P = P * conjPoly P := rfl

@[simp, grind =] theorem normPoly_one : normPoly (1 : Polynomial ℍ[R[ε]]) = 1 := by
  simp [normPoly_def]

@[simp, grind =] theorem normPoly_C (q : ℍ[R[ε]]) :
    normPoly (Polynomial.C q) = Polynomial.C (q * star q) := by
  simp [normPoly_def]

@[simp, grind =] theorem normPoly_map_algebraMap (f : Polynomial R) :
    normPoly (f.map (algebraMap R ℍ[R[ε]])) = (f * f).map (algebraMap R ℍ[R[ε]]) := by
  simp [normPoly_def, Polynomial.map_mul]

private lemma normPoly_im_eq_zero (P : Polynomial ℍ[R[ε]]) :
    imIPoly (primalPoly (normPoly P)) = 0 ∧
    imJPoly (primalPoly (normPoly P)) = 0 ∧
    imKPoly (primalPoly (normPoly P)) = 0 ∧
    imIPoly (dualPoly (normPoly P)) = 0 ∧
    imJPoly (dualPoly (normPoly P)) = 0 ∧
    imKPoly (dualPoly (normPoly P)) = 0 := by
  have hp_re : rePoly (primalPoly (conjPoly P)) = rePoly (primalPoly P) := by
    ext n : 2; simp
  have hp_i : imIPoly (primalPoly (conjPoly P)) = -imIPoly (primalPoly P) := by
    ext n : 2; simp
  have hp_j : imJPoly (primalPoly (conjPoly P)) = -imJPoly (primalPoly P) := by
    ext n : 2; simp
  have hp_k : imKPoly (primalPoly (conjPoly P)) = -imKPoly (primalPoly P) := by
    ext n : 2; simp
  have hd_re : rePoly (dualPoly (conjPoly P)) = rePoly (dualPoly P) := by
    ext n : 2; simp
  have hd_i : imIPoly (dualPoly (conjPoly P)) = -imIPoly (dualPoly P) := by
    ext n : 2; simp
  have hd_j : imJPoly (dualPoly (conjPoly P)) = -imJPoly (dualPoly P) := by
    ext n : 2; simp
  have hd_k : imKPoly (dualPoly (conjPoly P)) = -imKPoly (dualPoly P) := by
    ext n : 2; simp
  rw [normPoly_def, primalPoly_mul, dualPoly_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hp_re, hp_i, hp_j, hp_k]; ring
  · simp [hp_re, hp_i, hp_j, hp_k]; ring
  · simp [hp_re, hp_i, hp_j, hp_k]; ring
  · simp [hp_re, hp_i, hp_j, hp_k, hd_re, hd_i, hd_j, hd_k]; ring
  · simp [hp_re, hp_i, hp_j, hp_k, hd_re, hd_i, hd_j, hd_k]; ring
  · simp [hp_re, hp_i, hp_j, hp_k, hd_re, hd_i, hd_j, hd_k]; ring

/-- A dual quaternion polynomial `P : Polynomial ℍ[R[ε]]` is a *motion polynomial* if its norm
polynomial `P * conjPoly P` is a real polynomial in `R[t]`. -/
def IsMotionPolynomial (P : Polynomial ℍ[R[ε]]) : Prop :=
  ∃ f : Polynomial R, normPoly P = f.map (algebraMap R ℍ[R[ε]])

/-- Explicit definition of `Quaternion.IsMotionPolynomial`. -/
theorem isMotionPolynomial_def (P : Polynomial ℍ[R[ε]]) :
    IsMotionPolynomial P ↔ ∃ f : Polynomial R, normPoly P = f.map (algebraMap R ℍ[R[ε]]) :=
  Iff.rfl

/-- Coordinate criterion: `P` is a motion polynomial if and only if the scalar part of the dual
part of `normPoly P` vanishes identically. -/
@[simp, grind =] theorem isMotionPolynomial_iff_dualPoly_re_eq_zero (P : Polynomial ℍ[R[ε]]) :
    IsMotionPolynomial P ↔ rePoly (dualPoly (normPoly P)) = 0 := by
  obtain ⟨hpi, hpj, hpk, hdi, hdj, hdk⟩ := normPoly_im_eq_zero P
  constructor
  · rintro ⟨f, hf⟩
    rw [hf, dualPoly_map_algebraMap, rePoly_zero]
  · intro hdre
    refine ⟨rePoly (primalPoly (normPoly P)), ?_⟩
    apply poly_dualQuat_ext
    · rw [primalPoly_map_algebraMap]
      exact poly_quat_ext (by simp) (by simp [hpi]) (by simp [hpj]) (by simp [hpk])
    · rw [dualPoly_map_algebraMap]
      exact poly_quat_ext (by simp [hdre]) (by simp [hdi]) (by simp [hdj]) (by simp [hdk])

/-- Explicit real-polynomial norm witnessing `IsMotionPolynomial P`. -/
theorem IsMotionPolynomial.normPoly_eq {P : Polynomial ℍ[R[ε]]} (hP : IsMotionPolynomial P) :
    normPoly P = (rePoly (primalPoly (normPoly P))).map (algebraMap R ℍ[R[ε]]) := by
  obtain ⟨f, hf⟩ := hP
  have hf_eq : rePoly (primalPoly (normPoly P)) = f := by
    rw [hf, primalPoly_map_algebraMap, rePoly_map_algebraMap]
  rw [hf_eq, hf]

/-- The constant polynomial `1` is a motion polynomial over every commutative ring `R`. -/
theorem IsMotionPolynomial.one : IsMotionPolynomial (1 : Polynomial ℍ[R[ε]]) :=
  ⟨1, by simp⟩

/-- A constant polynomial `C q` is a motion polynomial if and only if the dual scalar part of
`q * star q` vanishes. -/
theorem isMotionPolynomial_C_iff (q : ℍ[R[ε]]) :
    IsMotionPolynomial (Polynomial.C q) ↔ (q * star q).re.snd = 0 := by
  rw [isMotionPolynomial_iff_dualPoly_re_eq_zero, normPoly_C, dualPoly_C, rePoly_C,
    Polynomial.C_eq_zero]
  rfl

/-- The product of two motion polynomials is a motion polynomial. -/
theorem IsMotionPolynomial.mul {P Q : Polynomial ℍ[R[ε]]}
    (hP : IsMotionPolynomial P) (hQ : IsMotionPolynomial Q) : IsMotionPolynomial (P * Q) := by
  obtain ⟨f, hf⟩ := hP
  obtain ⟨g, hg⟩ := hQ
  refine ⟨f * g, ?_⟩
  rw [normPoly_def, conjPoly_mul, ← mul_assoc, mul_assoc P Q (conjPoly Q), ← normPoly_def Q, hg]
  have hcomm : Commute (g.map (algebraMap R ℍ[R[ε]])) (conjPoly P) := by
    ext n : 2
    simp only [Polynomial.coeff_mul, Polynomial.coeff_map]
    exact Finset.sum_equiv (Equiv.prodComm ℕ ℕ)
      (fun ⟨i, j⟩ ↦ by simp [Finset.mem_antidiagonal, add_comm])
      (fun ⟨i, j⟩ _ ↦ Algebra.commutes (R := R) (A := ℍ[R[ε]]) _ _)
  rw [mul_assoc P, hcomm.eq, ← mul_assoc, ← normPoly_def P, hf, Polynomial.map_mul]

/-- Every natural-number power of a motion polynomial is a motion polynomial. -/
theorem IsMotionPolynomial.pow {P : Polynomial ℍ[R[ε]]}
    (hP : IsMotionPolynomial P) (n : ℕ) : IsMotionPolynomial (P ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hP

/-- Left multiplication by a scalar polynomial `f : Polynomial R` preserves
`IsMotionPolynomial`. -/
theorem IsMotionPolynomial.mul_realPoly (f : Polynomial R) {P : Polynomial ℍ[R[ε]]}
    (hP : IsMotionPolynomial P) :
    IsMotionPolynomial (f.map (algebraMap R ℍ[R[ε]]) * P) :=
  IsMotionPolynomial.mul ⟨f * f, normPoly_map_algebraMap f⟩ hP

/-- Scaling a motion polynomial by `r : R` preserves `IsMotionPolynomial`. -/
theorem IsMotionPolynomial.smul (r : R) {P : Polynomial ℍ[R[ε]]}
    (hP : IsMotionPolynomial P) : IsMotionPolynomial (r • P) := by
  simpa [Algebra.smul_def, ← Polynomial.algebraMap_eq] using hP.mul_realPoly (Polynomial.C r)

@[simp] private lemma fst_dualNumberEquiv_star (q : ℍ[R[ε]]) :
    (Quaternion.dualNumberEquiv (star q)).fst = star (Quaternion.dualNumberEquiv q).fst := by
  ext <;> simp

@[simp] private lemma snd_dualNumberEquiv_star (q : ℍ[R[ε]]) :
    (Quaternion.dualNumberEquiv (star q)).snd = star (Quaternion.dualNumberEquiv q).snd := by
  ext <;> simp

private lemma conjPoly_mul_self_eq_self_mul_conjPoly (P : Polynomial ℍ[R[ε]]) :
    Quaternion.conjPoly P * P = P * Quaternion.conjPoly P := by
  have hp_re : rePoly (primalPoly (conjPoly P)) = rePoly (primalPoly P) := by ext n : 2; simp
  have hp_i : imIPoly (primalPoly (conjPoly P)) = -imIPoly (primalPoly P) := by ext n : 2; simp
  have hp_j : imJPoly (primalPoly (conjPoly P)) = -imJPoly (primalPoly P) := by ext n : 2; simp
  have hp_k : imKPoly (primalPoly (conjPoly P)) = -imKPoly (primalPoly P) := by ext n : 2; simp
  have hd_re : rePoly (dualPoly (conjPoly P)) = rePoly (dualPoly P) := by ext n : 2; simp
  have hd_i : imIPoly (dualPoly (conjPoly P)) = -imIPoly (dualPoly P) := by ext n : 2; simp
  have hd_j : imJPoly (dualPoly (conjPoly P)) = -imJPoly (dualPoly P) := by ext n : 2; simp
  have hd_k : imKPoly (dualPoly (conjPoly P)) = -imKPoly (dualPoly P) := by ext n : 2; simp
  apply poly_dualQuat_ext
  · apply poly_quat_ext <;>
    · simp only [primalPoly_mul, rePoly_mul, imIPoly_mul, imJPoly_mul, imKPoly_mul,
        hp_re, hp_i, hp_j, hp_k]
      ring
  · apply poly_quat_ext <;>
    · simp only [dualPoly_mul, rePoly_add, rePoly_mul, imIPoly_add, imIPoly_mul,
        imJPoly_add, imJPoly_mul, imKPoly_add, imKPoly_mul,
        hp_re, hp_i, hp_j, hp_k, hd_re, hd_i, hd_j, hd_k]
      ring

/-- Coefficient-wise conjugation `Quaternion.conjPoly` preserves `IsMotionPolynomial`. -/
theorem IsMotionPolynomial.conjPoly {P : Polynomial ℍ[R[ε]]}
    (hP : IsMotionPolynomial P) : IsMotionPolynomial (Quaternion.conjPoly P) := by
  obtain ⟨f, hf⟩ := hP
  refine ⟨f, ?_⟩
  rw [normPoly_def, conjPoly_conjPoly, conjPoly_mul_self_eq_self_mul_conjPoly, ← normPoly_def, hf]

/-- Over an integral domain `R`, cancelling a nonzero scalar polynomial factor `f : Polynomial R`
from a motion polynomial yields a motion polynomial. -/
theorem IsMotionPolynomial.of_mul_realPoly [IsDomain R] {f : Polynomial R} (hf0 : f ≠ 0)
    {P : Polynomial ℍ[R[ε]]}
    (h : IsMotionPolynomial (f.map (algebraMap R ℍ[R[ε]]) * P)) :
    IsMotionPolynomial P := by
  rw [isMotionPolynomial_iff_dualPoly_re_eq_zero] at h ⊢
  have hnorm : normPoly (f.map (algebraMap R ℍ[R[ε]]) * P) =
      (f * f).map (algebraMap R ℍ[R[ε]]) * normPoly P := by
    have hcomm : Commute (f.map (algebraMap R ℍ[R[ε]])) (normPoly P) := by
      ext n : 2
      simp only [Polynomial.coeff_mul, Polynomial.coeff_map]
      exact Finset.sum_equiv (Equiv.prodComm ℕ ℕ)
        (fun ⟨i, j⟩ ↦ by simp [Finset.mem_antidiagonal, add_comm])
        (fun ⟨i, j⟩ _ ↦ Algebra.commutes (R := R) (A := ℍ[R[ε]]) _ _)
    rw [normPoly_def, conjPoly_mul, conjPoly_map_algebraMap]
    calc (f.map (algebraMap R ℍ[R[ε]]) * P) *
          (Quaternion.conjPoly P * f.map (algebraMap R ℍ[R[ε]]))
        = f.map (algebraMap R ℍ[R[ε]]) * (normPoly P * f.map (algebraMap R ℍ[R[ε]])) := by
            simp only [normPoly_def, mul_assoc]
      _ = f.map (algebraMap R ℍ[R[ε]]) * (f.map (algebraMap R ℍ[R[ε]]) * normPoly P) := by
            rw [hcomm.eq]
      _ = (f * f).map (algebraMap R ℍ[R[ε]]) * normPoly P := by
            rw [Polynomial.map_mul, mul_assoc]
  rw [hnorm, dualPoly_mul, primalPoly_map_algebraMap, dualPoly_map_algebraMap, zero_mul, add_zero,
    rePoly_mul, imIPoly_map_algebraMap, imJPoly_map_algebraMap, imKPoly_map_algebraMap,
    rePoly_map_algebraMap, zero_mul, sub_zero, zero_mul, sub_zero, zero_mul, sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hf0 hf0)

/-- Evaluating a motion polynomial `P` at any `t : R` produces an element satisfying the Study
condition `evalPoly P t * star (evalPoly P t) ∈ R`. -/
theorem IsMotionPolynomial.evalPoly_mul_star {P : Polynomial ℍ[R[ε]]}
    (hP : IsMotionPolynomial P) (t : R) :
    evalPoly P t * star (evalPoly P t) =
      algebraMap R ℍ[R[ε]] ((rePoly (primalPoly (normPoly P))).eval t) := by
  have h := congrArg (fun Q ↦ evalPoly Q t) hP.normPoly_eq
  simpa [normPoly_def] using h

end MotionPolynomials

/-! ### 3. Projective Study embedding and rigid-body displacement action -/

section StudyAction

variable {R : Type*} [CommRing R]

/-- Embed a projective point `[x₀, x₁, x₂, x₃]` into `ℍ[R[ε]]` via
`x₀ + ε(x₁ i + x₂ j + x₃ k)`. -/
def projPointEmbed (x₀ x₁ x₂ x₃ : R) : ℍ[R[ε]] :=
  ⟨TrivSqZeroExt.inl x₀, TrivSqZeroExt.inr x₁, TrivSqZeroExt.inr x₂, TrivSqZeroExt.inr x₃⟩

/-- Explicit definition of `Quaternion.projPointEmbed`. -/
theorem projPointEmbed_def (x₀ x₁ x₂ x₃ : R) :
    projPointEmbed x₀ x₁ x₂ x₃ =
      ⟨TrivSqZeroExt.inl x₀, TrivSqZeroExt.inr x₁, TrivSqZeroExt.inr x₂, TrivSqZeroExt.inr x₃⟩ :=
  rfl

@[simp, grind =] theorem re_projPointEmbed (x₀ x₁ x₂ x₃ : R) :
    (projPointEmbed x₀ x₁ x₂ x₃).re = TrivSqZeroExt.inl x₀ := rfl

@[simp, grind =] theorem imI_projPointEmbed (x₀ x₁ x₂ x₃ : R) :
    (projPointEmbed x₀ x₁ x₂ x₃).imI = TrivSqZeroExt.inr x₁ := rfl

@[simp, grind =] theorem imJ_projPointEmbed (x₀ x₁ x₂ x₃ : R) :
    (projPointEmbed x₀ x₁ x₂ x₃).imJ = TrivSqZeroExt.inr x₂ := rfl

@[simp, grind =] theorem imK_projPointEmbed (x₀ x₁ x₂ x₃ : R) :
    (projPointEmbed x₀ x₁ x₂ x₃).imK = TrivSqZeroExt.inr x₃ := rfl

/-- Injectivity of `Quaternion.projPointEmbed` on its four coordinates. -/
theorem projPointEmbed_inj {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : R} :
    projPointEmbed x₀ x₁ x₂ x₃ = projPointEmbed y₀ y₁ y₂ y₃ ↔
      x₀ = y₀ ∧ x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃ := by
  constructor
  · intro h
    refine ⟨congrArg (fun q ↦ q.re.fst) h, congrArg (fun q ↦ q.imI.snd) h,
      congrArg (fun q ↦ q.imJ.snd) h, congrArg (fun q ↦ q.imK.snd) h⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

private lemma dual_fst_smul {A : Type*} [CommSemiring A] (r : A) (x : A[ε]) :
    (r • x).fst = r * x.fst := by
  rw [Algebra.smul_def]
  rfl

private lemma dual_snd_smul {A : Type*} [CommSemiring A] (r : A) (x : A[ε]) :
    (r • x).snd = r * x.snd := by
  rw [Algebra.smul_def]
  change (TrivSqZeroExt.inl r * x).snd = r * x.snd
  simp

/-- Dual-number conjugation `p + ε d ↦ p - ε d` as an `R`-algebra automorphism of `ℍ[R[ε]]`. -/
def dualConj : ℍ[R[ε]] ≃ₐ[R] ℍ[R[ε]] where
  toFun q := ⟨DualNumber.conj q.re, DualNumber.conj q.imI,
    DualNumber.conj q.imJ, DualNumber.conj q.imK⟩
  invFun q := ⟨DualNumber.conj q.re, DualNumber.conj q.imI,
    DualNumber.conj q.imJ, DualNumber.conj q.imK⟩
  left_inv q := by ext <;> simp [DualNumber.conj_conj]
  right_inv q := by ext <;> simp [DualNumber.conj_conj]
  map_mul' x y := by
    ext1 <;> ext1 <;> simp [DualNumber.fst_conj, DualNumber.snd_conj] <;> ring
  map_add' x y := by ext <;> simp [DualNumber.conj_add]
  map_smul' r q := by
    ext1 <;> ext1 <;> simp [DualNumber.fst_conj, DualNumber.snd_conj]

@[simp, grind =] theorem re_dualConj (q : ℍ[R[ε]]) :
    (dualConj q).re = DualNumber.conj q.re := rfl

@[simp, grind =] theorem imI_dualConj (q : ℍ[R[ε]]) :
    (dualConj q).imI = DualNumber.conj q.imI := rfl

@[simp, grind =] theorem imJ_dualConj (q : ℍ[R[ε]]) :
    (dualConj q).imJ = DualNumber.conj q.imJ := rfl

@[simp, grind =] theorem imK_dualConj (q : ℍ[R[ε]]) :
    (dualConj q).imK = DualNumber.conj q.imK := rfl

@[simp, grind =] theorem dualConj_dualConj (q : ℍ[R[ε]]) :
    dualConj (dualConj q) = q := dualConj.left_inv q

/-- Projective Study displacement action of `h = p + ε d` on `y ∈ ℍ[R[ε]]`, defined by
`(p - ε d) y (p^* + ε d^*) = dualConj h * y * star h`. -/
def studyAct (h y : ℍ[R[ε]]) : ℍ[R[ε]] :=
  dualConj h * y * star h

/-- Explicit definition of `Quaternion.studyAct`. -/
theorem studyAct_def (h y : ℍ[R[ε]]) : studyAct h y = dualConj h * y * star h := rfl

@[simp, grind =] theorem studyAct_one (y : ℍ[R[ε]]) : studyAct 1 y = y := by
  simp [studyAct_def]

/-- Multiplicativity of the projective Study displacement action. -/
theorem studyAct_mul (h₁ h₂ y : ℍ[R[ε]]) :
    studyAct (h₁ * h₂) y = studyAct h₁ (studyAct h₂ y) := by
  simp only [studyAct_def, map_mul, star_mul, mul_assoc]

/-- Quadratic homogeneity of the projective Study displacement action under `R`-scaling. -/
theorem studyAct_smul (r : R) (h y : ℍ[R[ε]]) :
    studyAct (r • h) y = (r * r) • studyAct h y := by
  simp only [studyAct_def, map_smul, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Explicit coordinates of `studyAct h (projPointEmbed x₀ x₁ x₂ x₃)`: for every dual quaternion
`h = p + ε d`, `studyAct h` preserves `projPointEmbed` and maps `[x₀, x₁, x₂, x₃]` to
`[x₀ * normSq p, w.imI, w.imJ, w.imK]` where
`w = p * x * star p + x₀ • (p * star d - d * star p)`. -/
theorem studyAct_projPointEmbed (h : ℍ[R[ε]]) (x₀ x₁ x₂ x₃ : R) :
    let p := (Quaternion.dualNumberEquiv h).fst
    let d := (Quaternion.dualNumberEquiv h).snd
    let x : ℍ[R] := ⟨0, x₁, x₂, x₃⟩
    let w := p * x * star p + x₀ • (p * star d - d * star p)
    studyAct h (projPointEmbed x₀ x₁ x₂ x₃) =
      projPointEmbed (x₀ * normSq p) w.imI w.imJ w.imK := by
  rw [studyAct_def, projPointEmbed_def]
  ext1 <;> ext1 <;>
    simp [normSq_def', DualNumber.fst_conj, DualNumber.snd_conj] <;>
    ring

/-- Affine Euclidean action of a dual quaternion `h = p + ε d : ℍ[ℝ[ε]]` with `normSq p ≠ 0` on
a point `x : EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def studyActAffine (h : ℍ[ℝ[ε]]) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let p := (Quaternion.dualNumberEquiv h).fst
  let d := (Quaternion.dualNumberEquiv h).snd
  (normSq p)⁻¹ • (rotateVec p x + (p * star d - d * star p).vecPart)

/-- Explicit definition of `Quaternion.studyActAffine`. -/
theorem studyActAffine_def (h : ℍ[ℝ[ε]]) (x : EuclideanSpace ℝ (Fin 3)) :
    studyActAffine h x =
      (normSq (Quaternion.dualNumberEquiv h).fst)⁻¹ •
        (rotateVec (Quaternion.dualNumberEquiv h).fst x +
          ((Quaternion.dualNumberEquiv h).fst * star (Quaternion.dualNumberEquiv h).snd -
            (Quaternion.dualNumberEquiv h).snd *
              star (Quaternion.dualNumberEquiv h).fst).vecPart) := rfl

/-- Projective-to-affine compatibility: when `normSq p ≠ 0`, acting projectively on the affine
embedding `projPointEmbed 1 (x 0) (x 1) (x 2)` yields `normSq p` times the affine embedding of
`studyActAffine h x`. -/
theorem studyAct_projPointEmbed_eq_smul (h : ℍ[ℝ[ε]])
    (hp : normSq (Quaternion.dualNumberEquiv h).fst ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    studyAct h (projPointEmbed 1 (x 0) (x 1) (x 2)) =
      normSq (Quaternion.dualNumberEquiv h).fst •
        projPointEmbed 1 ((studyActAffine h x) 0) ((studyActAffine h x) 1)
          ((studyActAffine h x) 2) := by
  have h0 := studyAct_projPointEmbed h 1 (x 0) (x 1) (x 2)
  dsimp only at h0
  rw [h0]
  ext1 <;> ext1 <;>
    simp only [projPointEmbed_def, studyActAffine_def, rotateVec_def, vecPart_def,
      ofVec_def, mkVec_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
      QuaternionAlgebra.imK_smul, dual_fst_smul, dual_snd_smul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
      QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
      QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
      QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star,
      one_mul, mul_zero, zero_mul, add_zero, zero_add] <;>
    simp [mul_inv_cancel_left₀ hp]

end StudyAction

/-! ### 4. Linear monic motion polynomials: rotation vs. translation classification -/

section LinearMotionPolynomials

private lemma normPoly_X_sub_C_eval_eq (h : ℍ[ℝ[ε]]) :
    let p := (Quaternion.dualNumberEquiv h).fst
    let d := (Quaternion.dualNumberEquiv h).snd
    normPoly (Polynomial.X - Polynomial.C h) =
      ((Polynomial.X - Polynomial.C p.re) ^ 2 +
        Polynomial.C (p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2)).map (algebraMap ℝ ℍ[ℝ[ε]]) -
      Polynomial.C (⟨⟨0, 2 * d.re⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ : ℍ[ℝ[ε]]) * Polynomial.X +
      Polynomial.C (⟨⟨0, 2 * (p.re * d.re + p.imI * d.imI + p.imJ * d.imJ + p.imK * d.imK)⟩,
        ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ : ℍ[ℝ[ε]]) := by
  apply poly_dualQuat_ext
  · apply poly_quat_ext <;>
    · simp only [sq, normPoly_def, conjPoly_sub, conjPoly_X, conjPoly_C, Polynomial.map_add,
        Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
        primalPoly_add, primalPoly_sub, primalPoly_mul, primalPoly_X, primalPoly_C,
        rePoly_add, rePoly_sub, rePoly_mul, rePoly_X, rePoly_C,
        imIPoly_add, imIPoly_sub, imIPoly_mul, imIPoly_X, imIPoly_C,
        imJPoly_add, imJPoly_sub, imJPoly_mul, imJPoly_X, imJPoly_C,
        imKPoly_add, imKPoly_sub, imKPoly_mul, imKPoly_X, imKPoly_C]
      simp [Algebra.algebraMap_eq_smul_one]
      ring
  · apply poly_quat_ext <;>
    · simp only [sq, normPoly_def, conjPoly_sub, conjPoly_X, conjPoly_C, Polynomial.map_add,
        Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C,
        primalPoly_sub, primalPoly_X, primalPoly_C,
        dualPoly_add, dualPoly_sub, dualPoly_mul, dualPoly_X, dualPoly_C,
        rePoly_add, rePoly_sub, rePoly_mul, rePoly_X, rePoly_C,
        imIPoly_add, imIPoly_sub, imIPoly_mul, imIPoly_X, imIPoly_C,
        imJPoly_add, imJPoly_sub, imJPoly_mul, imJPoly_X, imJPoly_C,
        imKPoly_add, imKPoly_sub, imKPoly_mul, imKPoly_X, imKPoly_C]
      simp [Algebra.algebraMap_eq_smul_one, map_ofNat]
      ring

/-- A linear monic polynomial `X - C h` over `ℍ[ℝ[ε]]` is a motion polynomial if and only if
the scalar dual coordinate `d₀` vanishes and `p₁ d₁ + p₂ d₂ + p₃ d₃ = 0`. -/
theorem isMotionPolynomial_X_sub_C_iff (h : ℍ[ℝ[ε]]) :
    let p := (Quaternion.dualNumberEquiv h).fst
    let d := (Quaternion.dualNumberEquiv h).snd
    IsMotionPolynomial (Polynomial.X - Polynomial.C h) ↔
      d.re = 0 ∧ p.imI * d.imI + p.imJ * d.imJ + p.imK * d.imK = 0 := by
  rw [isMotionPolynomial_iff_dualPoly_re_eq_zero, normPoly_X_sub_C_eval_eq]
  set p := (Quaternion.dualNumberEquiv h).fst
  set d := (Quaternion.dualNumberEquiv h).snd
  simp only [dualPoly_add, dualPoly_sub, dualPoly_map_algebraMap, dualPoly_mul,
    primalPoly_C, dualPoly_C, primalPoly_X, dualPoly_X, mul_zero, zero_sub,
    rePoly_add, rePoly_neg, rePoly_mul, rePoly_C, rePoly_X, imIPoly_C, imJPoly_C, imKPoly_C,
    imIPoly_X, imJPoly_X, imKPoly_X, sub_zero, zero_add]
  constructor
  · intro heq
    have hc1 : -(2 * d.re) = 0 := by
      simpa using congrArg (fun f : Polynomial ℝ ↦ f.coeff 1) heq
    have hd0 : d.re = 0 := by linarith
    have hc0 : 2 * (p.re * d.re + p.imI * d.imI + p.imJ * d.imJ + p.imK * d.imK) = 0 := by
      simpa using congrArg (fun f : Polynomial ℝ ↦ f.coeff 0) heq
    rw [hd0] at hc0
    exact ⟨hd0, by linarith⟩
  · rintro ⟨hd0, hperp⟩
    simp [hd0, hperp]

/-- Norm polynomial of a linear monic motion polynomial `X - C h`:
`normPoly (X - C h) = ((X - C p₀)^2 + C (p₁^2 + p₂^2 + p₃^2))`. -/
theorem normPoly_X_sub_C_of_isMotionPolynomial {h : ℍ[ℝ[ε]]}
    (hm : IsMotionPolynomial (Polynomial.X - Polynomial.C h)) :
    let p := (Quaternion.dualNumberEquiv h).fst
    normPoly (Polynomial.X - Polynomial.C h) =
      ((Polynomial.X - Polynomial.C p.re) ^ 2 +
        Polynomial.C (p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2)).map (algebraMap ℝ ℍ[ℝ[ε]]) := by
  obtain ⟨hd0, hperp⟩ := (isMotionPolynomial_X_sub_C_iff h).mp hm
  have heq := normPoly_X_sub_C_eval_eq h
  dsimp only at heq ⊢
  rw [hd0] at heq
  simp only [mul_zero, zero_add] at heq
  rw [hperp, mul_zero] at heq
  have hzero : (⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩ : ℍ[ℝ[ε]]) = 0 := by
    ext1 <;> ext1 <;> rfl
  rw [hzero, Polynomial.C_0, zero_mul, sub_zero, add_zero] at heq
  exact heq

/-- Complex root dichotomy for linear monic motion polynomials: the norm polynomial
`((X - C p₀)^2 + C (p₁^2 + p₂^2 + p₃^2))` has non-real complex roots if and only if
`0 < p₁^2 + p₂^2 + p₃^2`. -/
theorem linearMotionPoly_complex_roots_iff (p₀ p₁ p₂ p₃ : ℝ) :
    (∃ z : ℂ, z.im ≠ 0 ∧
      ((Polynomial.X - Polynomial.C (p₀ : ℂ)) ^ 2 +
        Polynomial.C ((p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 : ℝ) : ℂ)).eval z = 0) ↔
      0 < p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 := by
  set r2 : ℝ := p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2
  have hr2 : 0 ≤ r2 := by positivity
  constructor
  · rintro ⟨z, him, hz⟩
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hz
    have him_eq : (z.re - p₀) * z.im = 0 := by
      have h1 := congrArg Complex.im hz
      simp only [Complex.add_im, Complex.ofReal_im, Complex.zero_im, add_zero, sub_zero,
        sq, Complex.mul_im, Complex.sub_re, Complex.ofReal_re, Complex.sub_im] at h1
      linarith
    have hre_eq : (z.re - p₀) ^ 2 - z.im ^ 2 + r2 = 0 := by
      have h1 := congrArg Complex.re hz
      simpa [sq] using h1
    have hre0 : z.re - p₀ = 0 := (mul_eq_zero.mp him_eq).resolve_right him
    rw [hre0, zero_pow two_ne_zero, zero_sub] at hre_eq
    have him_sq : 0 < z.im ^ 2 := sq_pos_of_ne_zero him
    linarith
  · intro hpos
    refine ⟨⟨p₀, Real.sqrt r2⟩, (Real.sqrt_pos.mpr hpos).ne', ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    apply Complex.ext
    · simp [sq, Real.mul_self_sqrt hr2]
    · simp [sq]

/-- Rotation case of a linear monic motion polynomial `X - C h`: when `0 < p₁^2 + p₂^2 + p₃^2`,
every point `x : EuclideanSpace ℝ (Fin 3)` lying on the line with Plücker coordinates
`[p₁, p₂, p₃, -d₁, -d₂, -d₃]` (`x × p_vec = -d_vec`) is fixed by `studyActAffine` for all
`t : ℝ`. -/
theorem linearMotionPoly_rotation_fixes_plucker_axis {h : ℍ[ℝ[ε]]}
    (hm : IsMotionPolynomial (Polynomial.X - Polynomial.C h))
    (hrot : 0 < (Quaternion.dualNumberEquiv h).fst.imI ^ 2 +
      (Quaternion.dualNumberEquiv h).fst.imJ ^ 2 +
      (Quaternion.dualNumberEquiv h).fst.imK ^ 2)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hpl1 : x 1 * (Quaternion.dualNumberEquiv h).fst.imK -
      x 2 * (Quaternion.dualNumberEquiv h).fst.imJ = -(Quaternion.dualNumberEquiv h).snd.imI)
    (hpl2 : x 2 * (Quaternion.dualNumberEquiv h).fst.imI -
      x 0 * (Quaternion.dualNumberEquiv h).fst.imK = -(Quaternion.dualNumberEquiv h).snd.imJ)
    (hpl3 : x 0 * (Quaternion.dualNumberEquiv h).fst.imJ -
      x 1 * (Quaternion.dualNumberEquiv h).fst.imI = -(Quaternion.dualNumberEquiv h).snd.imK)
    (t : ℝ) :
    studyActAffine (evalPoly (Polynomial.X - Polynomial.C h) t) x = x := by
  obtain ⟨hd0, _⟩ := (isMotionPolynomial_X_sub_C_iff h).mp hm
  set p := (Quaternion.dualNumberEquiv h).fst
  set d := (Quaternion.dualNumberEquiv h).snd
  set pt := (Quaternion.dualNumberEquiv (evalPoly (Polynomial.X - Polynomial.C h) t)).fst
  set dt := (Quaternion.dualNumberEquiv (evalPoly (Polynomial.X - Polynomial.C h) t)).snd
  have hpt_re : pt.re = t - p.re := by simp [pt, p, Algebra.algebraMap_eq_smul_one]
  have hpt_i : pt.imI = -p.imI := by simp [pt, p, Algebra.algebraMap_eq_smul_one]
  have hpt_j : pt.imJ = -p.imJ := by simp [pt, p, Algebra.algebraMap_eq_smul_one]
  have hpt_k : pt.imK = -p.imK := by simp [pt, p, Algebra.algebraMap_eq_smul_one]
  have hdt_re : dt.re = 0 := by
    have hd0' : h.re.snd = 0 := hd0
    simp [dt, Algebra.algebraMap_eq_smul_one, hd0']
  have hdt_i : dt.imI = -d.imI := by simp [dt, d, Algebra.algebraMap_eq_smul_one]
  have hdt_j : dt.imJ = -d.imJ := by simp [dt, d, Algebra.algebraMap_eq_smul_one]
  have hdt_k : dt.imK = -d.imK := by simp [dt, d, Algebra.algebraMap_eq_smul_one]
  have hnorm : normSq pt = (t - p.re) ^ 2 + (p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2) := by
    rw [normSq_def', hpt_re, hpt_i, hpt_j, hpt_k]; ring
  have hnorm_pos : 0 < normSq pt := by rw [hnorm]; positivity
  rw [studyActAffine_def]
  change (normSq pt)⁻¹ • (rotateVec pt x + (pt * star dt - dt * star pt).vecPart) = x
  rw [inv_smul_eq_iff₀ hnorm_pos.ne']
  have hnum : rotateVec pt x + (pt * star dt - dt * star pt).vecPart = normSq pt • x := by
    ext i
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rotateVec_def, vecPart_def, vecPart_def]
    fin_cases i <;>
      simp [ofVec_def, mkVec_def, hpt_re, hpt_i, hpt_j, hpt_k, hdt_re, hdt_i, hdt_j, hdt_k,
        hnorm, ← hpl1, ← hpl2, ← hpl3] <;> ring
  exact hnum

/-- Translation case of a linear monic motion polynomial `X - C h`: when `p₁ = p₂ = p₃ = 0`,
for every `t ≠ p₀`, `studyActAffine` acts as a pure translation in the direction
`[d₁, d₂, d₃]`. -/
theorem linearMotionPoly_translation_eq {h : ℍ[ℝ[ε]]}
    (hm : IsMotionPolynomial (Polynomial.X - Polynomial.C h))
    (hpi : (Quaternion.dualNumberEquiv h).fst.imI = 0)
    (hpj : (Quaternion.dualNumberEquiv h).fst.imJ = 0)
    (hpk : (Quaternion.dualNumberEquiv h).fst.imK = 0)
    (x : EuclideanSpace ℝ (Fin 3)) {t : ℝ}
    (ht : t ≠ (Quaternion.dualNumberEquiv h).fst.re) :
    studyActAffine (evalPoly (Polynomial.X - Polynomial.C h) t) x =
      x + (2 / (t - (Quaternion.dualNumberEquiv h).fst.re)) •
        (Quaternion.dualNumberEquiv h).snd.vecPart := by
  obtain ⟨hd0, _⟩ := (isMotionPolynomial_X_sub_C_iff h).mp hm
  set p := (Quaternion.dualNumberEquiv h).fst
  set d := (Quaternion.dualNumberEquiv h).snd
  set pt := (Quaternion.dualNumberEquiv (evalPoly (Polynomial.X - Polynomial.C h) t)).fst
  set dt := (Quaternion.dualNumberEquiv (evalPoly (Polynomial.X - Polynomial.C h) t)).snd
  have hpt : pt = ((t - p.re : ℝ) : ℍ[ℝ]) := by
    ext
    · simp [pt, p, Algebra.algebraMap_eq_smul_one]
    · simp [pt, p, Algebra.algebraMap_eq_smul_one, hpi]
    · simp [pt, p, Algebra.algebraMap_eq_smul_one, hpj]
    · simp [pt, p, Algebra.algebraMap_eq_smul_one, hpk]
  have hdt_re : dt.re = 0 := by
    have hd0' : h.re.snd = 0 := hd0
    simp [dt, Algebra.algebraMap_eq_smul_one, hd0']
  have hne : t - p.re ≠ 0 := sub_ne_zero.mpr ht
  rw [studyActAffine_def]
  change (normSq pt)⁻¹ • (rotateVec pt x + (pt * star dt - dt * star pt).vecPart) =
    x + (2 / (t - p.re)) • d.vecPart
  rw [hpt, normSq_coe]
  have hrot : rotateVec ((t - p.re : ℝ) : ℍ[ℝ]) x = ((t - p.re) ^ 2) • x := by
    ext i; fin_cases i <;> simp [rotateVec_def, ofVec_def, mkVec_def, vecPart_def] <;> ring
  have htr : vecPart (((t - p.re : ℝ) : ℍ[ℝ]) * star dt - dt * star ((t - p.re : ℝ) : ℍ[ℝ])) =
      (2 * (t - p.re)) • d.vecPart := by
    ext i; fin_cases i <;>
      simp [vecPart_def, dt, d, Algebra.algebraMap_eq_smul_one] <;> ring
  have hscalar : ((t - p.re) ^ 2)⁻¹ * (2 * (t - p.re)) = 2 / (t - p.re) := by
    field_simp [hne]
  rw [hrot, htr, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hne),
    one_smul, hscalar]

end LinearMotionPolynomials

end Quaternion

