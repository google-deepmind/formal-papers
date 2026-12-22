/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Quaternion.MotionPolynomial

import TauCeti.Algebra.Quaternion.NormForm

/-!
# Vertical Darboux Motion Polynomials, Planar Trajectories, and Three-Factor Impossibility

This module develops the vertical Darboux motion polynomial
`PaperLib.Quaternion.verticalDarbouxPoly b c` over `Polynomial ℍ[R[ε]]`, its norm polynomial, its
affine Euclidean action on `EuclideanSpace ℝ (Fin 3)`, Darboux's planar-trajectory theorem for every
point in `ℝ³`, and the exact characterization showing that `verticalDarbouxPoly b c` factors into
three linear motion polynomials if and only if `b = 0 ∧ c = 0`, proved unconditionally under
standard Lean axioms:

1. **Definition and Study norm**: explicit formula
   `((X^2 + 1) + ε(-b k X + c k))(X - k)` over any commutative ring `R`, norm polynomial
   `(X^2 + 1)^3 ∈ R[X]`, and Study orthogonality at every parameter `t : ℝ`.
2. **Affine Euclidean kinematics and planar trajectories**: closed-form rational trajectory of
   `studyActAffine (evalPoly (verticalDarbouxPoly b c) t) x` on `EuclideanSpace ℝ (Fin 3)` and proof
   that every point `x : EuclideanSpace ℝ (Fin 3)` traces a trajectory contained in a plane with
   nonzero normal vector.
3. **Three-factor classification**: complete classification of cubic factorizations
   `(X - a₁)(X - a₂)(X - a₃) = (X^2 + 1)(X - k)` in `ℍ[ℝ]`, reduction of arbitrary degree-1 motion
   polynomial factorizations to monic linear motion factors, proof that `verticalDarbouxPoly b c`
   admits a three-factor linear motion polynomial decomposition if and only if `b = 0 ∧ c = 0`, and
   a counterexample showing that non-motion linear dual quaternion factors exist when
   `(b, c) ≠ (0, 0)`.

## Main definitions

* `PaperLib.Quaternion.verticalDarbouxPoly`: the cubic vertical Darboux motion polynomial
  `((X^2 + 1) + ε(-b k X + c k))(X - k)`.

## Main results

* `PaperLib.Quaternion.normPoly_verticalDarbouxPoly`,
  `PaperLib.Quaternion.isMotionPolynomial_verticalDarbouxPoly`: norm polynomial `(X^2 + 1)^3` and
  motion-polynomial membership.
* `PaperLib.Quaternion.studyActAffine_verticalDarbouxPoly`: explicit affine Euclidean action of
  `verticalDarbouxPoly b c` at parameter `t : ℝ`.
* `PaperLib.Quaternion.verticalDarbouxPoly_planar_trajectory`: every point
  `x : EuclideanSpace ℝ (Fin 3)` moves in a plane with nonzero normal vector under
  `verticalDarbouxPoly b c`.
* `PaperLib.Quaternion.verticalDarbouxPoly_eq_mul_three_motion_iff`,
  `PaperLib.Quaternion.verticalDarbouxPoly_not_mul_three_motion`: `verticalDarbouxPoly b c` factors
  into three linear motion polynomials if and only if `b = 0 ∧ c = 0`.
* `PaperLib.Quaternion.exists_nonmotion_linear_factorization_verticalDarbouxPoly`: sharp separation
  witness showing that dropping the `IsMotionPolynomial` condition on the factors allows a
  three-factor linear factorization even when `b = 1`.

## References

* G. Hegedüs, J. Schicho, and H.-P. Schröcker, *Construction of Overconstrained Linkages by
  Factorization of Rational Motions*, in *Latest Advances in Robot Kinematics* (2012), Springer
  Netherlands, 213–220, `doi:10.1007/978-94-007-4620-6_27`.
* J. M. Selig, *Geometric Fundamentals of Robotics* (2005), Monographs in Computer Science, Springer
  New York, `doi:10.1007/b138859`, ISBN 978-0-387-20874-9.
* I. R. Porteous, *Clifford Algebras and the Classical Groups* (1995), Cambridge University Press,
  `doi:10.1017/cbo9780511470912`, ISBN 978-0-521-55177-9.
* Johannes Siegele, Martin Pfurner, *An Overconstrained Vertical Darboux Mechanism*,
  arXiv:2307.16546 (2023) (source licensed under CC BY 4.0).

## Tags

quaternion, dual quaternion, motion polynomial, Darboux motion, rational motion, factorization
-/

public section

open Polynomial TrivSqZeroExt DualNumber
open scoped Quaternion RealInnerProductSpace

namespace PaperLib.Quaternion

open _root_.Quaternion

/-! ### 1. Vertical Darboux motion polynomial and Study norm -/

section VerticalDarbouxDefinition

variable {R : Type*} [CommRing R]

/-- Vertical Darboux motion polynomial around the third coordinate axis with translation
parameters `b, c : R`:
`M(t) = (t^2 + 1)(t - k) + ε(-b k t + c k)(t - k)`. -/
@[expose] noncomputable def verticalDarbouxPoly (b c : R) : Polynomial ℍ[R[ε]] :=
  ((Polynomial.X ^ 2 + 1) +
    Polynomial.C (⟨0, 0, 0, ⟨0, -b⟩⟩ : ℍ[R[ε]]) * Polynomial.X +
    Polynomial.C (⟨0, 0, 0, ⟨0, c⟩⟩ : ℍ[R[ε]])) *
    (Polynomial.X - Polynomial.C (⟨0, 0, 0, 1⟩ : ℍ[R[ε]]))

/-- Explicit definition of `PaperLib.Quaternion.verticalDarbouxPoly`. -/
theorem verticalDarbouxPoly_def (b c : R) :
    verticalDarbouxPoly b c =
      ((Polynomial.X ^ 2 + 1) +
        Polynomial.C (⟨0, 0, 0, ⟨0, -b⟩⟩ : ℍ[R[ε]]) * Polynomial.X +
        Polynomial.C (⟨0, 0, 0, ⟨0, c⟩⟩ : ℍ[R[ε]])) *
        (Polynomial.X - Polynomial.C (⟨0, 0, 0, 1⟩ : ℍ[R[ε]])) := rfl

/-- Primal polynomial projection `(t^2 + 1)(t - k)` of `verticalDarbouxPoly b c` over `R`. -/
@[simp, grind =] theorem primalPoly_verticalDarbouxPoly (b c : R) :
    primalPoly (verticalDarbouxPoly b c) =
      (Polynomial.X ^ 2 + 1) * (Polynomial.X - Polynomial.C (⟨0, 0, 0, 1⟩ : ℍ[R])) := by
  apply poly_quat_ext <;> simp [verticalDarbouxPoly_def, sq]

/-- Dual polynomial projection `(-b k t + c k)(t - k)` of `verticalDarbouxPoly b c` over `R`. -/
@[simp, grind =] theorem dualPoly_verticalDarbouxPoly (b c : R) :
    dualPoly (verticalDarbouxPoly b c) =
      (Polynomial.C (⟨0, 0, 0, -b⟩ : ℍ[R]) * Polynomial.X +
        Polynomial.C (⟨0, 0, 0, c⟩ : ℍ[R])) *
        (Polynomial.X - Polynomial.C (⟨0, 0, 0, 1⟩ : ℍ[R])) := by
  apply poly_quat_ext <;> simp [verticalDarbouxPoly_def, sq]

/-- The norm polynomial of `verticalDarbouxPoly b c` is the real polynomial `(t^2 + 1)^3`. -/
@[simp, grind =] theorem normPoly_verticalDarbouxPoly (b c : R) :
    normPoly (verticalDarbouxPoly b c) =
      ((Polynomial.X ^ 2 + 1) ^ 3).map (algebraMap R ℍ[R[ε]]) := by
  set P := verticalDarbouxPoly b c
  have hp_re : rePoly (primalPoly (conjPoly P)) = rePoly (primalPoly P) := by ext n : 2; simp
  have hp_i : imIPoly (primalPoly (conjPoly P)) = -imIPoly (primalPoly P) := by ext n : 2; simp
  have hp_j : imJPoly (primalPoly (conjPoly P)) = -imJPoly (primalPoly P) := by ext n : 2; simp
  have hp_k : imKPoly (primalPoly (conjPoly P)) = -imKPoly (primalPoly P) := by ext n : 2; simp
  have hd_re : rePoly (dualPoly (conjPoly P)) = rePoly (dualPoly P) := by ext n : 2; simp
  have hd_i : imIPoly (dualPoly (conjPoly P)) = -imIPoly (dualPoly P) := by ext n : 2; simp
  have hd_j : imJPoly (dualPoly (conjPoly P)) = -imJPoly (dualPoly P) := by ext n : 2; simp
  have hd_k : imKPoly (dualPoly (conjPoly P)) = -imKPoly (dualPoly P) := by ext n : 2; simp
  have hsqH : (Polynomial.X : Polynomial ℍ[R]) ^ 2 = Polynomial.X * Polynomial.X := sq _
  have hcube : (Polynomial.X ^ 2 + 1 : Polynomial R) ^ 3 =
      (Polynomial.X * Polynomial.X + 1) * (Polynomial.X * Polynomial.X + 1) *
        (Polynomial.X * Polynomial.X + 1) := by ring
  rw [hcube]
  apply poly_dualQuat_ext
  · rw [normPoly_def, primalPoly_mul]
    apply poly_quat_ext <;>
    · simp only [rePoly_mul, imIPoly_mul, imJPoly_mul, imKPoly_mul,
        hp_re, hp_i, hp_j, hp_k, P, primalPoly_verticalDarbouxPoly, hsqH,
        primalPoly_map_algebraMap, rePoly_map_algebraMap, imIPoly_map_algebraMap,
        imJPoly_map_algebraMap, imKPoly_map_algebraMap, rePoly_add, rePoly_sub,
        rePoly_X, rePoly_one, rePoly_C, imIPoly_add, imIPoly_sub, imIPoly_X, imIPoly_one,
        imIPoly_C, imJPoly_add, imJPoly_sub, imJPoly_X, imJPoly_one, imJPoly_C,
        imKPoly_add, imKPoly_sub, imKPoly_X, imKPoly_one, imKPoly_C,
        Polynomial.C_0, Polynomial.C_1]
      ring
  · rw [normPoly_def, dualPoly_mul]
    apply poly_quat_ext <;>
    · simp only [rePoly_add, imIPoly_add, imJPoly_add, imKPoly_add,
        rePoly_mul, imIPoly_mul, imJPoly_mul, imKPoly_mul,
        hp_re, hp_i, hp_j, hp_k, hd_re, hd_i, hd_j, hd_k,
        P, primalPoly_verticalDarbouxPoly, dualPoly_verticalDarbouxPoly, hsqH,
        dualPoly_map_algebraMap, rePoly_zero, imIPoly_zero, imJPoly_zero, imKPoly_zero,
        rePoly_add, rePoly_sub, rePoly_X, rePoly_one, rePoly_C,
        imIPoly_add, imIPoly_sub, imIPoly_X, imIPoly_one, imIPoly_C,
        imJPoly_add, imJPoly_sub, imJPoly_X, imJPoly_one, imJPoly_C,
        imKPoly_add, imKPoly_sub, imKPoly_X, imKPoly_one, imKPoly_C,
        Polynomial.C_0, Polynomial.C_1, Polynomial.C_neg]
      ring

/-- `verticalDarbouxPoly b c` is a motion polynomial for all `b, c : R`. -/
theorem isMotionPolynomial_verticalDarbouxPoly (b c : R) :
    IsMotionPolynomial (verticalDarbouxPoly b c) :=
  ⟨(Polynomial.X ^ 2 + 1) ^ 3, normPoly_verticalDarbouxPoly b c⟩

end VerticalDarbouxDefinition

/-! ### 2. Affine Euclidean kinematics and planar point trajectories -/

section PlanarTrajectories

/-- Explicit coordinates of the affine Euclidean displacement
`studyActAffine (evalPoly (verticalDarbouxPoly b c) t) x` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem studyActAffine_verticalDarbouxPoly (b c t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    studyActAffine (evalPoly (verticalDarbouxPoly b c) t) x =
      !₂[((t ^ 2 - 1) * x 0 + 2 * t * x 1) / (t ^ 2 + 1),
         (-2 * t * x 0 + (t ^ 2 - 1) * x 1) / (t ^ 2 + 1),
         x 2 + 2 * (b * t - c) / (t ^ 2 + 1)] := by
  set h := evalPoly (verticalDarbouxPoly b c) t
  have ham : algebraMap ℝ ℍ[ℝ[ε]] t = ⟨TrivSqZeroExt.inl t, 0, 0, 0⟩ := by
    apply QuaternionAlgebra.ext <;> apply TrivSqZeroExt.ext <;>
      simp [Algebra.algebraMap_eq_smul_one]
  have hq1 : (⟨0, 0, 0, (⟨0, -b⟩ : ℝ[ε])⟩ : ℍ[ℝ[ε]]) = ⟨0, 0, 0, TrivSqZeroExt.inr (-b)⟩ := rfl
  have hq2 : (⟨0, 0, 0, (⟨0, c⟩ : ℝ[ε])⟩ : ℍ[ℝ[ε]]) = ⟨0, 0, 0, TrivSqZeroExt.inr c⟩ := rfl
  have hval : h = ⟨⟨t * (t ^ 2 + 1), -b * t + c⟩, 0, 0, ⟨-(t ^ 2 + 1), -b * t ^ 2 + c * t⟩⟩ := by
    rw [show h = evalPoly (verticalDarbouxPoly b c) t from rfl, verticalDarbouxPoly_def, hq1, hq2]
    simp only [evalPoly_mul, evalPoly_add, evalPoly_pow, evalPoly_X, evalPoly_one, evalPoly_sub,
      evalPoly_C, ham]
    apply QuaternionAlgebra.ext <;> apply TrivSqZeroExt.ext <;> simp [sq] <;> ring
  set p := (dualNumberEquiv h).fst
  set d := (dualNumberEquiv h).snd
  have hp_re : p.re = t * (t ^ 2 + 1) := by simp [p, hval]
  have hp_i : p.imI = 0 := by simp [p, hval]
  have hp_j : p.imJ = 0 := by simp [p, hval]
  have hp_k : p.imK = -(t ^ 2 + 1) := by simp [p, hval]
  have hd_re : d.re = -b * t + c := by simp [d, hval]
  have hd_i : d.imI = 0 := by simp [d, hval]
  have hd_j : d.imJ = 0 := by simp [d, hval]
  have hd_k : d.imK = -b * t ^ 2 + c * t := by simp [d, hval]
  have hnorm : normSq p = (t ^ 2 + 1) ^ 3 := by
    rw [normSq_def', hp_re, hp_i, hp_j, hp_k]; ring
  have ht2 : t ^ 2 + 1 ≠ 0 := by positivity
  rw [studyActAffine_def]
  change (normSq p)⁻¹ • (rotateVec p x + (p * star d - d * star p).vecPart) = _
  rw [hnorm]
  ext i
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, rotateVec_def, vecPart_def]
  fin_cases i <;>
    simp [ofVec_def, mkVec_def, hp_re, hp_i, hp_j, hp_k, hd_re, hd_i, hd_j, hd_k] <;>
    field_simp [ht2] <;> ring

/-- Every point `x : EuclideanSpace ℝ (Fin 3)` has a planar trajectory under
`verticalDarbouxPoly b c`: there exists a nonzero normal vector `n : EuclideanSpace ℝ (Fin 3)`
such that `⟪n, studyActAffine (evalPoly (verticalDarbouxPoly b c) t) x - x⟫ = 0` for all
`t : ℝ`. -/
theorem verticalDarbouxPoly_planar_trajectory (b c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ n : EuclideanSpace ℝ (Fin 3), n ≠ 0 ∧
      ∀ t : ℝ, ⟪n, studyActAffine (evalPoly (verticalDarbouxPoly b c) t) x - x⟫ = 0 := by
  by_cases hxy : x 0 = 0 ∧ x 1 = 0
  · refine ⟨!₂[1, 0, 0], ?_, fun t ↦ ?_⟩
    · intro h0
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
      simp at h1
    · rw [studyActAffine_verticalDarbouxPoly, PiLp.inner_apply, Fin.sum_univ_three]
      simp [hxy.1, hxy.2]
  · refine ⟨!₂[-c * x 0 - b * x 1, b * x 0 - c * x 1, x 0 ^ 2 + x 1 ^ 2], ?_, fun t ↦ ?_⟩
    · intro h0
      have h2 : x 0 ^ 2 + x 1 ^ 2 = 0 := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
      have hx0 : x 0 = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (x 1)]) (sq_nonneg _))
      have hx1 : x 1 = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (x 0)]) (sq_nonneg _))
      exact hxy ⟨hx0, hx1⟩
    · have ht2 : t ^ 2 + 1 ≠ 0 := by positivity
      rw [studyActAffine_verticalDarbouxPoly, PiLp.inner_apply, Fin.sum_univ_three]
      simp
      field_simp [ht2]
      ring

end PlanarTrajectories

/-! ### 3. Three-factor impossibility for non-degenerate vertical Darboux motions -/

section ThreeFactorImpossibility

private lemma prod3_sub_C_expand {A : Type*} [Ring A] (a₁ a₂ a₃ : A) :
    (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) *
      (Polynomial.X - Polynomial.C a₃) =
      Polynomial.X ^ 3 - Polynomial.C (a₁ + a₂ + a₃) * Polynomial.X ^ 2 +
        Polynomial.C (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) * Polynomial.X -
        Polynomial.C (a₁ * a₂ * a₃) := by
  have hc1 : ∀ r : A, Polynomial.X * Polynomial.C r = Polynomial.C r * Polynomial.X :=
    fun r ↦ Polynomial.X_mul_C r
  have hc2 : ∀ r : A,
      Polynomial.X * (Polynomial.C r * Polynomial.X) =
        Polynomial.C r * (Polynomial.X * Polynomial.X) := by
    intro r
    rw [← mul_assoc, hc1 r, mul_assoc]
  simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, Polynomial.C_add, Polynomial.C_mul,
    mul_assoc, hc1, hc2]
  noncomm_ring

private lemma cubic_primal_factors_classification (a₁ a₂ a₃ : ℍ[ℝ])
    (h : (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) *
      (Polynomial.X - Polynomial.C a₃) =
      (Polynomial.X ^ 2 + 1) * (Polynomial.X - Polynomial.C (⟨0, 0, 0, 1⟩ : ℍ[ℝ]))) :
    (a₃ = ⟨0, 0, 0, 1⟩ ∧ a₂ = -a₁ ∧ a₁ ^ 2 = -1) ∨
      (a₁ = ⟨0, 0, 0, 1⟩ ∧ a₃ = -a₂ ∧ a₂ ^ 2 = -1) := by
  set kQ : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
  have hk2 : kQ ^ 2 = -1 := by ext <;> simp [kQ, sq]
  have hrhs : (Polynomial.X ^ 2 + 1) * (Polynomial.X - Polynomial.C kQ) =
      Polynomial.X ^ 3 - Polynomial.C kQ * Polynomial.X ^ 2 + Polynomial.X - Polynomial.C kQ := by
    have hc1 : Polynomial.X * Polynomial.C kQ = Polynomial.C kQ * Polynomial.X :=
      Polynomial.X_mul_C kQ
    have hc2 : Polynomial.X * (Polynomial.C kQ * Polynomial.X) =
        Polynomial.C kQ * (Polynomial.X * Polynomial.X) := by
      rw [← mul_assoc, hc1, mul_assoc]
    simp only [pow_succ, pow_zero, one_mul, add_mul, mul_sub, mul_assoc, hc1, hc2]
    noncomm_ring
  rw [prod3_sub_C_expand, hrhs] at h
  have hc2 : -(a₁ + a₂ + a₃) = -kQ := by
    have hcoeff := congrArg (fun P : Polynomial ℍ[ℝ] ↦ P.coeff 2) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hcoeff
    norm_num at hcoeff
    calc -(a₁ + a₂ + a₃) = -a₃ + (-a₂ + -a₁) := by abel
      _ = -kQ := hcoeff
  have hc1 : a₁ * a₂ + a₁ * a₃ + a₂ * a₃ = 1 := by
    have hcoeff := congrArg (fun P : Polynomial ℍ[ℝ] ↦ P.coeff 1) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hcoeff
    norm_num at hcoeff
    exact hcoeff
  have hprod : a₁ * a₂ * a₃ = kQ := by
    have hcoeff := congrArg (fun P : Polynomial ℍ[ℝ] ↦ P.coeff 0) h
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hcoeff
    norm_num at hcoeff
    exact hcoeff
  have hsum : a₁ + a₂ + a₃ = kQ := neg_inj.mp hc2
  have ha12 : a₁ * a₂ = 1 - (kQ - a₃) * a₃ := by
    have h12 : a₁ + a₂ = kQ - a₃ := eq_sub_of_add_eq hsum
    calc a₁ * a₂ = 1 - (a₁ * a₃ + a₂ * a₃) := eq_sub_of_add_eq (by rw [← add_assoc]; exact hc1)
      _ = 1 - (a₁ + a₂) * a₃ := by rw [add_mul]
      _ = 1 - (kQ - a₃) * a₃ := by rw [h12]
  have hk_right : (kQ - a₃) * (a₃ ^ 2 + 1) = 0 := by
    have hk_eq : kQ = a₃ - kQ * a₃ ^ 2 + a₃ ^ 3 := by
      calc kQ = (a₁ * a₂) * a₃ := hprod.symm
        _ = (1 - (kQ - a₃) * a₃) * a₃ := by rw [ha12]
        _ = a₃ - kQ * a₃ ^ 2 + a₃ ^ 3 := by noncomm_ring
    calc (kQ - a₃) * (a₃ ^ 2 + 1)
        = kQ * a₃ ^ 2 + kQ - a₃ ^ 3 - a₃ := by noncomm_ring
      _ = kQ * a₃ ^ 2 + (a₃ - kQ * a₃ ^ 2 + a₃ ^ 3) - a₃ ^ 3 - a₃ := by nth_rw 2 [hk_eq]
      _ = 0 := by noncomm_ring
  have ha23 : a₂ * a₃ = 1 - a₁ * (kQ - a₁) := by
    have h23 : a₂ + a₃ = kQ - a₁ := eq_sub_of_add_eq (by rw [← hsum]; abel)
    calc a₂ * a₃ = 1 - (a₁ * a₂ + a₁ * a₃) := eq_sub_of_add_eq (by rw [← hc1]; abel)
      _ = 1 - a₁ * (a₂ + a₃) := by rw [mul_add]
      _ = 1 - a₁ * (kQ - a₁) := by rw [h23]
  have hk_left : (a₁ ^ 2 + 1) * (kQ - a₁) = 0 := by
    have hk_eq : kQ = a₁ - a₁ ^ 2 * kQ + a₁ ^ 3 := by
      calc kQ = a₁ * (a₂ * a₃) := by rw [← mul_assoc, hprod]
        _ = a₁ * (1 - a₁ * (kQ - a₁)) := by rw [ha23]
        _ = a₁ - a₁ ^ 2 * kQ + a₁ ^ 3 := by noncomm_ring
    calc (a₁ ^ 2 + 1) * (kQ - a₁)
        = a₁ ^ 2 * kQ - a₁ ^ 3 + kQ - a₁ := by noncomm_ring
      _ = a₁ ^ 2 * kQ - a₁ ^ 3 + (a₁ - a₁ ^ 2 * kQ + a₁ ^ 3) - a₁ := by nth_rw 2 [hk_eq]
      _ = 0 := by noncomm_ring
  rcases mul_eq_zero.mp hk_right with hk3 | ha3sq
  · left
    have ha3 : a₃ = kQ := (sub_eq_zero.mp hk3).symm
    have ha2 : a₂ = -a₁ := by
      rw [ha3] at hsum
      have h12 : a₁ + a₂ = 0 := by
        calc a₁ + a₂ = (a₁ + a₂ + kQ) - kQ := by abel
          _ = kQ - kQ := by rw [hsum]
          _ = 0 := sub_self kQ
      exact eq_neg_of_add_eq_zero_right h12
    have ha1sq : a₁ ^ 2 = -1 := by
      rw [ha2, ha3] at hc1
      have hsq : -(a₁ ^ 2) = 1 := by
        calc -(a₁ ^ 2) = a₁ * (-a₁) + a₁ * kQ + (-a₁) * kQ := by noncomm_ring
          _ = 1 := hc1
      exact neg_eq_iff_eq_neg.mp hsq
    exact ⟨ha3, ha2, ha1sq⟩
  · have ha3_sq : a₃ ^ 2 = -1 := eq_neg_of_add_eq_zero_left ha3sq
    rcases mul_eq_zero.mp hk_left with ha1sq | hk1
    · have ha1_sq : a₁ ^ 2 = -1 := eq_neg_of_add_eq_zero_left ha1sq
      by_cases ha3k : a₃ = kQ
      · left
        have ha2 : a₂ = -a₁ := by
          rw [ha3k] at hsum
          have h12 : a₁ + a₂ = 0 := by
            calc a₁ + a₂ = (a₁ + a₂ + kQ) - kQ := by abel
              _ = kQ - kQ := by rw [hsum]
              _ = 0 := sub_self kQ
          exact eq_neg_of_add_eq_zero_right h12
        exact ⟨ha3k, ha2, ha1_sq⟩
      · right
        have ha12_k : a₁ * a₂ = -kQ * a₃ := by
          calc a₁ * a₂ = (a₁ * a₂) * (-(a₃ ^ 2)) := by rw [ha3_sq, neg_neg, mul_one]
            _ = -((a₁ * a₂ * a₃) * a₃) := by noncomm_ring
            _ = -kQ * a₃ := by rw [hprod]; noncomm_ring
        have ha2_eq : a₂ = a₁ * kQ * a₃ := by
          calc a₂ = -(a₁ ^ 2) * a₂ := by rw [ha1_sq, neg_neg, one_mul]
            _ = -(a₁ * (a₁ * a₂)) := by noncomm_ring
            _ = -(a₁ * (-kQ * a₃)) := by rw [ha12_k]
            _ = a₁ * kQ * a₃ := by noncomm_ring
        have hfac : (1 + a₁ * kQ) * (kQ - a₃) = 0 := by
          calc (1 + a₁ * kQ) * (kQ - a₃)
              = kQ - a₃ + a₁ * kQ ^ 2 - a₁ * kQ * a₃ := by noncomm_ring
            _ = kQ - a₃ + a₁ * (-1) - a₂ := by rw [hk2, ← ha2_eq]
            _ = kQ - (a₁ + a₂ + a₃) := by noncomm_ring
            _ = 0 := by rw [hsum, sub_self]
        have hk3_ne : kQ - a₃ ≠ 0 := sub_ne_zero.mpr (Ne.symm ha3k)
        have h1ak : 1 + a₁ * kQ = 0 := (mul_eq_zero.mp hfac).resolve_right hk3_ne
        have ha1 : a₁ = kQ := by
          calc a₁ = a₁ * (-(kQ ^ 2)) := by rw [hk2, neg_neg, mul_one]
            _ = -((a₁ * kQ) * kQ) := by noncomm_ring
            _ = -((-1) * kQ) := by rw [eq_neg_of_add_eq_zero_right h1ak]
            _ = kQ := by noncomm_ring
        have ha3_eq : a₃ = -a₂ := by
          rw [ha1] at hsum
          have h23 : a₂ + a₃ = 0 := by
            calc a₂ + a₃ = (kQ + a₂ + a₃) - kQ := by abel
              _ = kQ - kQ := by rw [hsum]
              _ = 0 := sub_self kQ
          exact eq_neg_of_add_eq_zero_right h23
        have ha2_sq : a₂ ^ 2 = -1 := by
          calc a₂ ^ 2 = (-a₂) ^ 2 := (neg_sq a₂).symm
            _ = a₃ ^ 2 := by rw [ha3_eq]
            _ = -1 := ha3_sq
        exact ⟨ha1, ha3_eq, ha2_sq⟩
    · right
      have ha1 : a₁ = kQ := (sub_eq_zero.mp hk1).symm
      have ha3_eq : a₃ = -a₂ := by
        rw [ha1] at hsum
        have h23 : a₂ + a₃ = 0 := by
          calc a₂ + a₃ = (kQ + a₂ + a₃) - kQ := by abel
            _ = kQ - kQ := by rw [hsum]
            _ = 0 := sub_self kQ
        exact eq_neg_of_add_eq_zero_right h23
      have ha2_sq : a₂ ^ 2 = -1 := by
        calc a₂ ^ 2 = (-a₂) ^ 2 := (neg_sq a₂).symm
          _ = a₃ ^ 2 := by rw [ha3_eq]
          _ = -1 := ha3_sq
      exact ⟨ha1, ha3_eq, ha2_sq⟩

private lemma commute_C_algebraMap (a : ℝ) (P : Polynomial ℍ[ℝ[ε]]) :
    Commute (Polynomial.C (algebraMap ℝ ℍ[ℝ[ε]] a)) P := by
  ext n : 2
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, Algebra.commutes]

private lemma commute_C_map_algebraMap (q : ℍ[ℝ[ε]]) (f : Polynomial ℝ) :
    Commute (Polynomial.C q) (f.map (algebraMap ℝ ℍ[ℝ[ε]])) := by
  ext n : 2
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, Algebra.commutes]

private lemma real_mul_smul (r : ℝ) (x y : ℍ[ℝ[ε]]) : x * (r • y) = r • (x * y) := by
  ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_smul,
    QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub,
    TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_smul,
    TrivSqZeroExt.snd_smul, smul_eq_mul, op_smul_eq_mul] <;> ring

private lemma real_smul_mul (r : ℝ) (x y : ℍ[ℝ[ε]]) : (r • x) * y = r • (x * y) := by
  ext <;> simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul, QuaternionAlgebra.re_smul,
    QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
    TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub,
    TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_smul,
    TrivSqZeroExt.snd_smul, smul_eq_mul, op_smul_eq_mul] <;> ring

private lemma real_smul_smul (r s : ℝ) (x : ℍ[ℝ[ε]]) : r • (s • x) = (r * s) • x := by
  ext <;> simp <;> ring

private lemma unit_mul_inv {q : ℍ[ℝ[ε]]} {α : ℝ} (hα0 : α ≠ 0)
    (hq : q * star q = algebraMap ℝ ℍ[ℝ[ε]] α) :
    q * (α⁻¹ • star q) = 1 := by
  rw [real_mul_smul, hq, Algebra.algebraMap_eq_smul_one, real_smul_smul, inv_mul_cancel₀ hα0,
    one_smul]

private lemma unit_inv_mul_self {q : ℍ[ℝ[ε]]} {α : ℝ} (hα0 : α ≠ 0)
    (hq : q * star q = algebraMap ℝ ℍ[ℝ[ε]] α) :
    (α⁻¹ • star q) * q = 1 := by
  rw [real_smul_mul, QuaternionAlgebra.star_mul_self (-1) 0 (-1) q,
    ← QuaternionAlgebra.self_mul_star (-1) 0 (-1) q, hq, Algebra.algebraMap_eq_smul_one,
    real_smul_smul, inv_mul_cancel₀ hα0, one_smul]

private lemma unit_inv_mul_star {q : ℍ[ℝ[ε]]} {α : ℝ} (hα0 : α ≠ 0)
    (hq : q * star q = algebraMap ℝ ℍ[ℝ[ε]] α) :
    (α⁻¹ • star q) * star (α⁻¹ • star q) = algebraMap ℝ ℍ[ℝ[ε]] α⁻¹ := by
  have hstar : star (α⁻¹ • star q) = α⁻¹ • q := by simp
  rw [hstar, real_smul_mul, real_mul_smul, real_smul_smul,
    QuaternionAlgebra.star_mul_self (-1) 0 (-1) q,
    ← QuaternionAlgebra.self_mul_star (-1) 0 (-1) q, hq, Algebra.algebraMap_eq_smul_one,
    real_smul_smul, mul_assoc, inv_mul_cancel₀ hα0, mul_one, ← Algebra.algebraMap_eq_smul_one]

private lemma linear_motion_factor_exists_unit {L : Polynomial ℍ[ℝ[ε]]}
    (hm : IsMotionPolynomial L) (hdeg : L.degree ≤ 1) (hpdeg : (primalPoly L).degree = 1) :
    ∃ q h : ℍ[ℝ[ε]], ∃ α : ℝ, α ≠ 0 ∧
      q * star q = algebraMap ℝ ℍ[ℝ[ε]] α ∧
      L = Polynomial.C q * (Polynomial.X - Polynomial.C h) ∧
      IsMotionPolynomial (Polynomial.X - Polynomial.C h) := by
  have hL : L = Polynomial.C (L.coeff 1) * Polynomial.X + Polynomial.C (L.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one hdeg
  set q := L.coeff 1
  set r := L.coeff 0
  set u := (dualNumberEquiv q).fst
  have hu0 : u ≠ 0 := by
    intro hu
    have hcoeff1 : (primalPoly L).coeff 1 = 0 := by simpa [q, u] using hu
    have hp0 : (primalPoly L).degree ≤ 0 := by
      rw [Polynomial.degree_le_iff_coeff_zero]
      intro m hm1
      have hm1_nat : 0 < m := WithBot.coe_lt_coe.mp hm1
      obtain hm_eq | hm1' := Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hm1_nat)
      · rw [← hm_eq]
        exact hcoeff1
      · have hm_wb : (1 : WithBot ℕ) < m := WithBot.coe_lt_coe.mpr hm1'
        have hLm : L.coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hdeg hm_wb)
        simp [hLm]
    have hlt : (0 : WithBot ℕ) < 1 := by decide
    rw [← hpdeg] at hlt
    exact absurd (lt_of_lt_of_le hlt hp0) (lt_irrefl _)
  set α : ℝ := normSq u
  have hα0 : α ≠ 0 := mt normSq_eq_zero.mp hu0
  obtain ⟨f, hf⟩ := hm
  have hconj : conjPoly L =
      Polynomial.X * Polynomial.C (star q) + Polynomial.C (star r) := by
    simp only [hL, conjPoly_add, conjPoly_mul, conjPoly_C, conjPoly_X]
  have hqstar : q * star q = algebraMap ℝ ℍ[ℝ[ε]] (f.coeff 2) := by
    have hnorm : normPoly L = (Polynomial.C q * Polynomial.X + Polynomial.C r) *
        (Polynomial.X * Polynomial.C (star q) + Polynomial.C (star r)) := by
      rw [normPoly_def, hconj, hL]
    have hc2 := congrArg (fun P : Polynomial ℍ[ℝ[ε]] ↦ P.coeff 2) (hf.symm.trans hnorm)
    have hcoeff_lhs : ((Polynomial.C q * Polynomial.X + Polynomial.C r) *
        (Polynomial.X * Polynomial.C (star q) + Polynomial.C (star r))).coeff 2 =
        q * star q := by
      simp only [add_mul, mul_add, mul_assoc, Polynomial.X_mul_C, ← Polynomial.C_mul]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X,
        Polynomial.coeff_C]
      norm_num
    rw [hcoeff_lhs] at hc2
    simpa using hc2.symm
  have hf2 : f.coeff 2 = α := by
    have hre := congrArg (fun z : ℍ[ℝ[ε]] ↦ (dualNumberEquiv z).fst.re) hqstar
    have h1 : (dualNumberEquiv (q * star q)).fst.re = normSq u := by
      simp [u, normSq_def', TrivSqZeroExt.fst_mul]
      ring
    have h2 : (dualNumberEquiv (algebraMap ℝ ℍ[ℝ[ε]] (f.coeff 2))).fst.re =
        f.coeff 2 := by
      simp [Algebra.algebraMap_eq_smul_one]
    exact (h1.symm.trans (hre.trans h2)).symm
  rw [hf2] at hqstar
  set qInv : ℍ[ℝ[ε]] := α⁻¹ • star q
  have hq_inv : q * qInv = 1 := unit_mul_inv hα0 hqstar
  have hinv_q : qInv * q = 1 := unit_inv_mul_self hα0 hqstar
  set h : ℍ[ℝ[ε]] := -(qInv * r)
  have hL_eq : L = Polynomial.C q * (Polynomial.X - Polynomial.C h) := by
    rw [mul_sub, ← Polynomial.C_mul, hL]
    have hqr : -(q * h) = r := by
      have hneg : -(q * -(qInv * r)) = q * (qInv * r) := by
        apply QuaternionAlgebra.ext <;>
          simp only [QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg,
            QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg, QuaternionAlgebra.re_mul,
            QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;>
          ring
      calc -(q * h) = q * (qInv * r) := hneg
        _ = (q * qInv) * r := (mul_assoc _ _ _).symm
        _ = r := by rw [hq_inv, one_mul]
    rw [sub_eq_add_neg, ← Polynomial.C_neg, hqr]
  refine ⟨q, h, α, hα0, hqstar, hL_eq, ?_⟩
  refine ⟨α⁻¹ • f, ?_⟩
  have hlin_eq : Polynomial.X - Polynomial.C h = Polynomial.C qInv * L := by
    rw [hL_eq, ← mul_assoc, ← Polynomial.C_mul, hinv_q, Polynomial.C_1, one_mul]
  have hcomm := commute_C_map_algebraMap qInv f
  have hqinv_star : qInv * star qInv = algebraMap ℝ ℍ[ℝ[ε]] α⁻¹ := unit_inv_mul_star hα0 hqstar
  rw [hlin_eq, normPoly_def, conjPoly_mul, conjPoly_C, ← mul_assoc,
    mul_assoc (Polynomial.C qInv) L (conjPoly L), ← normPoly_def L, hf, hcomm.eq,
    mul_assoc (f.map (algebraMap ℝ ℍ[ℝ[ε]])) (Polynomial.C qInv) (Polynomial.C (star qInv)),
    ← Polynomial.C_mul, hqinv_star, ← Polynomial.map_C, ← Polynomial.map_mul]
  congr 1
  ext n : 2
  simp [smul_eq_mul, mul_comm]

private lemma commute_linear_unit {q : ℍ[ℝ[ε]]} {α : ℝ} (hα0 : α ≠ 0)
    (hq : q * star q = algebraMap ℝ ℍ[ℝ[ε]] α) (h : ℍ[ℝ[ε]]) :
    ∃ h' : ℍ[ℝ[ε]],
      (Polynomial.X - Polynomial.C h) * Polynomial.C q =
        Polynomial.C q * (Polynomial.X - Polynomial.C h') ∧
      (IsMotionPolynomial (Polynomial.X - Polynomial.C h) →
        IsMotionPolynomial (Polynomial.X - Polynomial.C h')) := by
  set qInv : ℍ[ℝ[ε]] := α⁻¹ • star q
  have hq_inv : q * qInv = 1 := unit_mul_inv hα0 hq
  refine ⟨qInv * h * q, ?_, ?_⟩
  · rw [sub_mul, mul_sub, Polynomial.X_mul_C, ← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 2
    rw [← mul_assoc q (qInv * h) q, ← mul_assoc q qInv h, hq_inv, one_mul]
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    have hconj : Polynomial.X - Polynomial.C (qInv * h * q) =
        Polynomial.C qInv * (Polynomial.X - Polynomial.C h) * Polynomial.C q := by
      rw [mul_sub, sub_mul, mul_assoc (Polynomial.C qInv) Polynomial.X (Polynomial.C q),
        Polynomial.X_mul_C, ← mul_assoc (Polynomial.C qInv) (Polynomial.C q) Polynomial.X,
        ← Polynomial.C_mul, unit_inv_mul_self hα0 hq, Polynomial.C_1, one_mul,
        ← Polynomial.C_mul, ← Polynomial.C_mul, mul_assoc]
    have hqinv_star : qInv * star qInv = algebraMap ℝ ℍ[ℝ[ε]] α⁻¹ := unit_inv_mul_star hα0 hq
    have hcomm := commute_C_map_algebraMap qInv g
    have hcomm2 := commute_C_algebraMap α (conjPoly (Polynomial.X - Polynomial.C h))
    have hcomm_a : algebraMap ℝ ℍ[ℝ[ε]] α * star qInv = star qInv * algebraMap ℝ ℍ[ℝ[ε]] α :=
      Algebra.commutes α (star qInv)
    rw [hconj, normPoly_def, conjPoly_mul, conjPoly_mul, conjPoly_C, conjPoly_C]
    calc (Polynomial.C qInv * (Polynomial.X - Polynomial.C h) * Polynomial.C q) *
          (Polynomial.C (star q) * (conjPoly (Polynomial.X - Polynomial.C h) *
            Polynomial.C (star qInv)))
        = Polynomial.C qInv * (Polynomial.X - Polynomial.C h) *
            (Polynomial.C (q * star q) * conjPoly (Polynomial.X - Polynomial.C h)) *
            Polynomial.C (star qInv) := by
          simp only [Polynomial.C_mul, mul_assoc]
      _ = Polynomial.C qInv *
            (normPoly (Polynomial.X - Polynomial.C h) * Polynomial.C (algebraMap ℝ ℍ[ℝ[ε]] α)) *
            Polynomial.C (star qInv) := by
          rw [hq, hcomm2.eq, normPoly_def]
          simp only [mul_assoc]
      _ = g.map (algebraMap ℝ ℍ[ℝ[ε]]) *
            Polynomial.C (qInv * (algebraMap ℝ ℍ[ℝ[ε]] α * star qInv)) := by
          rw [hg, ← mul_assoc (Polynomial.C qInv) (g.map (algebraMap ℝ ℍ[ℝ[ε]]))
            (Polynomial.C (algebraMap ℝ ℍ[ℝ[ε]] α)), hcomm.eq]
          simp only [mul_assoc, ← Polynomial.C_mul]
      _ = g.map (algebraMap ℝ ℍ[ℝ[ε]]) := by
          rw [hcomm_a, ← mul_assoc, hqinv_star, ← map_mul, inv_mul_cancel₀ hα0, map_one,
            Polynomial.C_1, mul_one]

private lemma quat_sq_eq_neg_one_re {q : ℍ[ℝ]} (hq : q ^ 2 = -1) : q.re = 0 := by
  have h0 := congrArg QuaternionAlgebra.re hq
  have h1 := congrArg QuaternionAlgebra.imI hq
  have h2 := congrArg QuaternionAlgebra.imJ hq
  have h3 := congrArg QuaternionAlgebra.imK hq
  simp only [sq, re_mul, imI_mul, imJ_mul, imK_mul, QuaternionAlgebra.re_neg,
    QuaternionAlgebra.re_one, QuaternionAlgebra.imI_neg, QuaternionAlgebra.imI_one,
    QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_neg,
    QuaternionAlgebra.imK_one] at h0 h1 h2 h3
  by_cases hre : q.re = 0
  · exact hre
  · have hi : q.imI = 0 := mul_left_cancel₀ (mul_ne_zero two_ne_zero hre) (by linarith)
    have hj : q.imJ = 0 := mul_left_cancel₀ (mul_ne_zero two_ne_zero hre) (by linarith)
    have hk : q.imK = 0 := mul_left_cancel₀ (mul_ne_zero two_ne_zero hre) (by linarith)
    rw [hi, hj, hk] at h0
    have _hsq_neg : q.re ^ 2 = -1 := by linear_combination h0
    linarith [sq_nonneg q.re]

private lemma quat_sq_eq_neg_one_normSq {q : ℍ[ℝ]} (hq : q ^ 2 = -1) :
    q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
  have h0 := congrArg QuaternionAlgebra.re hq
  simp [sq, quat_sq_eq_neg_one_re hq] at h0
  linarith

private lemma three_factors_right_k_imp_zero {b c : ℝ} {a₁ a₂ a₃ d₁ d₂ d₃ : ℍ[ℝ]}
    (ha3k : a₃ = ⟨0, 0, 0, 1⟩) (ha2_neg : a₂ = -a₁) (ha1sq : a₁ ^ 2 = -1)
    (hd10 : d₁.re = 0) (hd20 : d₂.re = 0) (hd30 : d₃.re = 0)
    (hp1 : a₁.imI * d₁.imI + a₁.imJ * d₁.imJ + a₁.imK * d₁.imK = 0)
    (hp2 : a₂.imI * d₂.imI + a₂.imJ * d₂.imJ + a₂.imK * d₂.imK = 0)
    (hp3 : a₃.imI * d₃.imI + a₃.imJ * d₃.imJ + a₃.imK * d₃.imK = 0)
    (hdc2 : d₁ + d₂ + d₃ = ⟨0, 0, 0, -b⟩)
    (hdc0 : d₁ * a₂ * a₃ + a₁ * d₂ * a₃ + a₁ * a₂ * d₃ = ⟨c, 0, 0, 0⟩) :
    b = 0 ∧ c = 0 := by
  set kQ : ℍ[ℝ] := ⟨0, 0, 0, 1⟩
  have hk2 : kQ ^ 2 = -1 := by ext <;> simp [kQ, sq]
  have ha1_re : a₁.re = 0 := quat_sq_eq_neg_one_re ha1sq
  have ha1_norm : a₁.imI ^ 2 + a₁.imJ ^ 2 + a₁.imK ^ 2 = 1 := quat_sq_eq_neg_one_normSq ha1sq
  have hd3k : d₃.imK = 0 := by
    rw [ha3k] at hp3
    simpa [kQ] using hp3
  set s₁ : ℝ := d₁.imI + d₂.imI
  set s₂ : ℝ := d₁.imJ + d₂.imJ
  set s₃ : ℝ := d₁.imK + d₂.imK
  have hs3 : s₃ = -b := by simpa [hd3k] using congrArg QuaternionAlgebra.imK hdc2
  have hd3i : d₃.imI = -s₁ := by
    have hi := congrArg QuaternionAlgebra.imI hdc2
    simp at hi
    linarith
  have hd3j : d₃.imJ = -s₂ := by
    have hj := congrArg QuaternionAlgebra.imJ hdc2
    simp at hj
    linarith
  have hps : a₁.imI * s₁ + a₁.imJ * s₂ + a₁.imK * s₃ = 0 := by
    rw [ha2_neg] at hp2
    simp only [QuaternionAlgebra.imI_neg, QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg,
      neg_mul] at hp2
    linarith [hp1, hp2]
  have h0_eq : d₁ * a₁ - a₁ * d₂ + d₃ * kQ = ⟨0, 0, 0, c⟩ := by
    have h0 := hdc0
    rw [ha3k, ha2_neg] at h0
    have hmul_k := congrArg (· * kQ) h0
    have h1 : (d₁ * (-a₁) * kQ) * kQ = d₁ * a₁ := by
      calc (d₁ * (-a₁) * kQ) * kQ = -(d₁ * a₁ * (kQ ^ 2)) := by simp only [sq]; noncomm_ring
        _ = -(d₁ * a₁ * (-1)) := by rw [hk2]
        _ = d₁ * a₁ := by noncomm_ring
    have h2 : (a₁ * d₂ * kQ) * kQ = -(a₁ * d₂) := by
      calc (a₁ * d₂ * kQ) * kQ = a₁ * d₂ * (kQ ^ 2) := by simp only [sq]; noncomm_ring
        _ = a₁ * d₂ * (-1) := by rw [hk2]
        _ = -(a₁ * d₂) := by noncomm_ring
    have h3 : (a₁ * (-a₁) * d₃) * kQ = d₃ * kQ := by
      calc (a₁ * (-a₁) * d₃) * kQ = (-(a₁ ^ 2)) * d₃ * kQ := by simp only [sq]; noncomm_ring
        _ = (-(-1)) * d₃ * kQ := by rw [ha1sq]
        _ = d₃ * kQ := by noncomm_ring
    have h4 : (⟨c, 0, 0, 0⟩ : ℍ[ℝ]) * kQ = ⟨0, 0, 0, c⟩ := by ext <;> simp [kQ]
    rw [add_mul, add_mul, h1, h2, h3, h4] at hmul_k
    simpa [sub_eq_add_neg] using hmul_k
  have hi0 : (1 - a₁.imK) * s₂ = a₁.imJ * b := by
    have hi : d₁.imJ * a₁.imK - d₁.imK * a₁.imJ - (a₁.imJ * d₂.imK - a₁.imK * d₂.imJ) + -s₂ =
        0 := by
      simpa [kQ, ha1_re, hd10, hd20, hd30, hd3j] using congrArg QuaternionAlgebra.imI h0_eq
    have hlin : (1 - a₁.imK) * s₂ - a₁.imJ * b =
        -(d₁.imJ * a₁.imK - d₁.imK * a₁.imJ - (a₁.imJ * d₂.imK - a₁.imK * d₂.imJ) + -s₂) -
          a₁.imJ * (s₃ - (-b)) := by ring
    rw [hi, hs3] at hlin
    linarith
  have hj0 : (1 - a₁.imK) * s₁ = a₁.imI * b := by
    have hj : -(d₁.imI * a₁.imK) + d₁.imK * a₁.imI - (-(a₁.imI * d₂.imK) + a₁.imK * d₂.imI) +
        (d₁.imI + d₂.imI) = 0 := by
      simpa [kQ, ha1_re, hd10, hd20, hd30, hd3i] using congrArg QuaternionAlgebra.imJ h0_eq
    have hlin : (1 - a₁.imK) * s₁ - a₁.imI * b =
        (-(d₁.imI * a₁.imK) + d₁.imK * a₁.imI -
          (-(a₁.imI * d₂.imK) + a₁.imK * d₂.imI) + (d₁.imI + d₂.imI)) -
          a₁.imI * (s₃ - (-b)) := by ring
    rw [hj, hs3] at hlin
    linarith
  have hk0 : a₁.imJ * s₁ - a₁.imI * s₂ = c := by
    have hk : d₁.imI * a₁.imJ - d₁.imJ * a₁.imI - (a₁.imI * d₂.imJ - a₁.imJ * d₂.imI) = c := by
      simpa [kQ, ha1_re, hd10, hd20, hd30] using congrArg QuaternionAlgebra.imK h0_eq
    have hlin : (a₁.imJ * s₁ - a₁.imI * s₂) - c =
        (d₁.imI * a₁.imJ - d₁.imJ * a₁.imI - (a₁.imI * d₂.imJ - a₁.imJ * d₂.imI)) - c := by
      ring
    rw [hk] at hlin
    linarith
  have hb1 : (1 - a₁.imK) * b = 0 := by
    have h0 := congrArg (fun x ↦ (1 - a₁.imK) * x) hps
    simp only [mul_zero, mul_add] at h0
    have h1 : (1 - a₁.imK) * (a₁.imI * s₁) = a₁.imI ^ 2 * b := by
      calc (1 - a₁.imK) * (a₁.imI * s₁) = a₁.imI * ((1 - a₁.imK) * s₁) := by ring
        _ = a₁.imI * (a₁.imI * b) := by rw [hj0]
        _ = a₁.imI ^ 2 * b := by ring
    have h2 : (1 - a₁.imK) * (a₁.imJ * s₂) = a₁.imJ ^ 2 * b := by
      calc (1 - a₁.imK) * (a₁.imJ * s₂) = a₁.imJ * ((1 - a₁.imK) * s₂) := by ring
        _ = a₁.imJ * (a₁.imJ * b) := by rw [hi0]
        _ = a₁.imJ ^ 2 * b := by ring
    rw [h1, h2, hs3] at h0
    calc (1 - a₁.imK) * b
        = (a₁.imI ^ 2 + a₁.imJ ^ 2 + a₁.imK ^ 2) * b - a₁.imK * b := by
            rw [ha1_norm, one_mul]; ring
      _ = a₁.imI ^ 2 * b + a₁.imJ ^ 2 * b + (1 - a₁.imK) * (a₁.imK * -b) := by ring
      _ = 0 := h0
  have hc1 : (1 - a₁.imK) * c = 0 := by
    calc (1 - a₁.imK) * c
        = a₁.imJ * ((1 - a₁.imK) * s₁) - a₁.imI * ((1 - a₁.imK) * s₂) := by
            rw [← hk0]; ring
      _ = a₁.imJ * (a₁.imI * b) - a₁.imI * (a₁.imJ * b) := by rw [hj0, hi0]
      _ = 0 := by ring
  have hij_of_k : a₁.imK = 1 → a₁.imI = 0 ∧ a₁.imJ = 0 := by
    intro ha1_k
    have hnorm' := ha1_norm
    rw [ha1_k, one_pow] at hnorm'
    have _hij : a₁.imI ^ 2 + a₁.imJ ^ 2 = 0 := by linarith
    exact ⟨sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg a₁.imJ]) (sq_nonneg _)),
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg a₁.imI]) (sq_nonneg _))⟩
  rcases mul_eq_zero.mp hb1 with ha1k1 | hb0
  · have ha1_k : a₁.imK = 1 := (sub_eq_zero.mp ha1k1).symm
    obtain ⟨ha1_i, ha1_j⟩ := hij_of_k ha1_k
    rw [ha1_i, ha1_j, ha1_k] at hps
    rw [ha1_i, ha1_j] at hk0
    exact ⟨by linarith [hps, hs3], by linarith [hk0]⟩
  · have hc0 : c = 0 := by
      rcases mul_eq_zero.mp hc1 with ha1k1 | hc0
      · obtain ⟨ha1_i, ha1_j⟩ := hij_of_k (sub_eq_zero.mp ha1k1).symm
        rw [ha1_i, ha1_j] at hk0
        linarith [hk0]
      · exact hc0
    exact ⟨hb0, hc0⟩

private lemma three_factors_left_k_imp_zero {b c : ℝ} {a₁ a₂ a₃ d₁ d₂ d₃ : ℍ[ℝ]}
    (ha1k : a₁ = ⟨0, 0, 0, 1⟩) (ha3_neg : a₃ = -a₂) (ha2sq : a₂ ^ 2 = -1)
    (hd10 : d₁.re = 0) (hd20 : d₂.re = 0) (hd30 : d₃.re = 0)
    (hp1 : a₁.imI * d₁.imI + a₁.imJ * d₁.imJ + a₁.imK * d₁.imK = 0)
    (hp2 : a₂.imI * d₂.imI + a₂.imJ * d₂.imJ + a₂.imK * d₂.imK = 0)
    (hp3 : a₃.imI * d₃.imI + a₃.imJ * d₃.imJ + a₃.imK * d₃.imK = 0)
    (hdc2 : d₁ + d₂ + d₃ = ⟨0, 0, 0, -b⟩)
    (hdc0 : d₁ * a₂ * a₃ + a₁ * d₂ * a₃ + a₁ * a₂ * d₃ = ⟨c, 0, 0, 0⟩) :
    b = 0 ∧ c = 0 := by
  have ha2_re : a₂.re = 0 := quat_sq_eq_neg_one_re ha2sq
  have ha2_norm : a₂.imI ^ 2 + a₂.imJ ^ 2 + a₂.imK ^ 2 = 1 := quat_sq_eq_neg_one_normSq ha2sq
  have hd1k : d₁.imK = 0 := by
    rw [ha1k] at hp1
    simpa using hp1
  have ha2_d3 : a₂.imI * d₃.imI + a₂.imJ * d₃.imJ + a₂.imK * d₃.imK = 0 := by
    rw [ha3_neg] at hp3
    simp only [QuaternionAlgebra.imI_neg, QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg,
      neg_mul] at hp3
    linarith
  set w₁ : ℝ := d₂.imI + d₃.imI
  set w₂ : ℝ := d₂.imJ + d₃.imJ
  set w₃ : ℝ := d₂.imK + d₃.imK
  have hw1 : d₁.imI = -w₁ := by
    have hi := congrArg QuaternionAlgebra.imI hdc2
    simp at hi
    linarith
  have hw2 : d₁.imJ = -w₂ := by
    have hj := congrArg QuaternionAlgebra.imJ hdc2
    simp at hj
    linarith
  have hw3 : w₃ = -b := by simpa [hd1k] using congrArg QuaternionAlgebra.imK hdc2
  have huw : a₂.imI * w₁ + a₂.imJ * w₂ + a₂.imK * w₃ = 0 := by
    dsimp only [w₁, w₂, w₃]
    linarith [hp2, ha2_d3]
  have h0_eq : d₁ + (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) * (a₂ * d₃ - d₂ * a₂) = ⟨c, 0, 0, 0⟩ := by
    have h0 := hdc0
    rw [ha1k, ha3_neg] at h0
    have h1 : d₁ * a₂ * (-a₂) = d₁ := by
      calc d₁ * a₂ * (-a₂) = d₁ * (-(a₂ ^ 2)) := by simp only [sq]; noncomm_ring
        _ = d₁ * (-(-1)) := by rw [ha2sq]
        _ = d₁ := by noncomm_ring
    have h2 : (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) * d₂ * (-a₂) +
        (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) * a₂ * d₃ =
        (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) * (a₂ * d₃ - d₂ * a₂) := by
      noncomm_ring
    rw [add_assoc, h1, h2] at h0
    exact h0
  set v₁ : ℝ := a₂.imJ * w₃ - a₂.imK * w₂
  set v₂ : ℝ := a₂.imK * w₁ - a₂.imI * w₃
  set v₃ : ℝ := a₂.imI * w₂ - a₂.imJ * w₁
  have hv1 : v₁ = w₂ := by
    have hj : -w₂ +
        (a₂.imJ * d₃.imK - a₂.imK * d₃.imJ - (d₂.imJ * a₂.imK - d₂.imK * a₂.imJ)) = 0 := by
      simpa [ha2_re, hd20, hd30, hw2] using congrArg QuaternionAlgebra.imJ h0_eq
    have hlin : v₁ - w₂ =
        -w₂ + (a₂.imJ * d₃.imK - a₂.imK * d₃.imJ - (d₂.imJ * a₂.imK - d₂.imK * a₂.imJ)) := by
      ring
    rw [hj] at hlin
    linarith
  have hv2 : v₂ = -w₁ := by
    have hi : -w₁ +
        (-(d₂.imI * a₂.imK) + d₂.imK * a₂.imI - (-(a₂.imI * d₃.imK) + a₂.imK * d₃.imI)) = 0 := by
      simpa [ha2_re, hd20, hd30, hw1] using congrArg QuaternionAlgebra.imI h0_eq
    have hlin : v₂ - (-w₁) =
        -(-w₁ + (-(d₂.imI * a₂.imK) + d₂.imK * a₂.imI -
          (-(a₂.imI * d₃.imK) + a₂.imK * d₃.imI))) := by
      ring
    rw [hi] at hlin
    linarith
  have hv3 : v₃ = -c := by
    have hre : d₂.imI * a₂.imJ - d₂.imJ * a₂.imI -
        (a₂.imI * d₃.imJ - a₂.imJ * d₃.imI) = c := by
      simpa [ha2_re, hd10, hd20, hd30] using congrArg QuaternionAlgebra.re h0_eq
    have hlin : v₃ - (-c) =
        -((d₂.imI * a₂.imJ - d₂.imJ * a₂.imI - (a₂.imI * d₃.imJ - a₂.imJ * d₃.imI)) - c) := by
      ring
    rw [hre] at hlin
    linarith
  have hlag : v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 = w₁ ^ 2 + w₂ ^ 2 + b ^ 2 := by
    calc v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2
        = (a₂.imI ^ 2 + a₂.imJ ^ 2 + a₂.imK ^ 2) * (w₁ ^ 2 + w₂ ^ 2 + w₃ ^ 2) -
            (a₂.imI * w₁ + a₂.imJ * w₂ + a₂.imK * w₃) ^ 2 := by
            dsimp only [v₁, v₂, v₃]; ring
      _ = 1 * (w₁ ^ 2 + w₂ ^ 2 + (-b) ^ 2) - 0 ^ 2 := by rw [ha2_norm, huw, hw3]
      _ = w₁ ^ 2 + w₂ ^ 2 + b ^ 2 := by ring
  have hbc_sq : b ^ 2 = c ^ 2 := by
    rw [hv1, hv2, hv3] at hlag
    linarith
  have hbc_mul : b * c = 0 := by
    have horth : w₁ * v₁ + w₂ * v₂ + w₃ * v₃ = 0 := by
      dsimp only [v₁, v₂, v₃]; ring
    rw [hv1, hv2, hv3, hw3] at horth
    linarith
  have hb0 : b = 0 := by
    rcases mul_eq_zero.mp hbc_mul with hb | hc
    · exact hb
    · rw [hc, zero_pow two_ne_zero] at hbc_sq
      exact sq_eq_zero_iff.mp hbc_sq
  have hc0 : c = 0 := by
    rw [hb0, zero_pow two_ne_zero] at hbc_sq
    exact sq_eq_zero_iff.mp hbc_sq.symm
  exact ⟨hb0, hc0⟩

private lemma monic_linear_three_factors_imp_zero {b c : ℝ} {h₁ h₂ h₃ : ℍ[ℝ[ε]]}
    (hm1 : IsMotionPolynomial (Polynomial.X - Polynomial.C h₁))
    (hm2 : IsMotionPolynomial (Polynomial.X - Polynomial.C h₂))
    (hm3 : IsMotionPolynomial (Polynomial.X - Polynomial.C h₃))
    (hmul : (Polynomial.X - Polynomial.C h₁) * (Polynomial.X - Polynomial.C h₂) *
      (Polynomial.X - Polynomial.C h₃) = verticalDarbouxPoly b c) :
    b = 0 ∧ c = 0 := by
  -- Step 1: Extract primal/dual components and Study orthogonality conditions on each factor.
  obtain ⟨hd1_re, hperp1⟩ := (isMotionPolynomial_X_sub_C_iff h₁).mp hm1
  obtain ⟨hd2_re, hperp2⟩ := (isMotionPolynomial_X_sub_C_iff h₂).mp hm2
  obtain ⟨hd3_re, hperp3⟩ := (isMotionPolynomial_X_sub_C_iff h₃).mp hm3
  set a₁ := (dualNumberEquiv h₁).fst
  set d₁ := -(dualNumberEquiv h₁).snd
  set a₂ := (dualNumberEquiv h₂).fst
  set d₂ := -(dualNumberEquiv h₂).snd
  set a₃ := (dualNumberEquiv h₃).fst
  set d₃ := -(dualNumberEquiv h₃).snd
  -- Step 2: Compare primal and dual polynomial projections against `verticalDarbouxPoly b c`.
  have hprimal : (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) *
      (Polynomial.X - Polynomial.C a₃) =
      (Polynomial.X ^ 2 + 1) * (Polynomial.X - Polynomial.C (⟨0, 0, 0, 1⟩ : ℍ[ℝ])) := by
    have h := congrArg primalPoly hmul
    simpa [a₁, a₂, a₃] using h
  have hdual :
      Polynomial.C (d₁ + d₂ + d₃) * Polynomial.X ^ 2 -
        Polynomial.C (d₁ * a₂ + d₁ * a₃ + a₁ * d₂ + d₂ * a₃ + a₁ * d₃ + a₂ * d₃) * Polynomial.X +
        Polynomial.C (d₁ * a₂ * a₃ + a₁ * d₂ * a₃ + a₁ * a₂ * d₃) =
      Polynomial.C (⟨0, 0, 0, -b⟩ : ℍ[ℝ]) * Polynomial.X ^ 2 +
        Polynomial.C (⟨-b, 0, 0, c⟩ : ℍ[ℝ]) * Polynomial.X +
        Polynomial.C (⟨c, 0, 0, 0⟩ : ℍ[ℝ]) := by
    have h := congrArg dualPoly hmul
    simp only [dualPoly_mul, primalPoly_mul, dualPoly_sub, dualPoly_X, dualPoly_C, primalPoly_sub,
      primalPoly_X, primalPoly_C, zero_sub, dualPoly_verticalDarbouxPoly] at h
    have hd1_eq : (dualNumberEquiv h₁).snd = -d₁ := (neg_neg _).symm
    have hd2_eq : (dualNumberEquiv h₂).snd = -d₂ := (neg_neg _).symm
    have hd3_eq : (dualNumberEquiv h₃).snd = -d₃ := (neg_neg _).symm
    rw [hd1_eq, hd2_eq, hd3_eq] at h
    have hc1 : ∀ r : ℍ[ℝ], Polynomial.X * Polynomial.C r = Polynomial.C r * Polynomial.X :=
      fun r ↦ Polynomial.X_mul_C r
    have hc2 : ∀ r : ℍ[ℝ],
        Polynomial.X * (Polynomial.C r * Polynomial.X) =
          Polynomial.C r * (Polynomial.X * Polynomial.X) := by
      intro r; rw [← mul_assoc, hc1 r, mul_assoc]
    have hlhs :
        (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) *
            (-Polynomial.C (-d₃)) +
          ((Polynomial.X - Polynomial.C a₁) * -Polynomial.C (-d₂) +
            -Polynomial.C (-d₁) * (Polynomial.X - Polynomial.C a₂)) *
            (Polynomial.X - Polynomial.C a₃) =
        Polynomial.C (d₁ + d₂ + d₃) * Polynomial.X ^ 2 -
          Polynomial.C (d₁ * a₂ + d₁ * a₃ + a₁ * d₂ + d₂ * a₃ + a₁ * d₃ + a₂ * d₃) * Polynomial.X +
          Polynomial.C (d₁ * a₂ * a₃ + a₁ * d₂ * a₃ + a₁ * a₂ * d₃) := by
      simp only [sq, Polynomial.C_neg, neg_neg, sub_mul, mul_sub, add_mul,
        Polynomial.C_add, Polynomial.C_mul, mul_assoc, hc1, hc2]
      noncomm_ring
    have hk_b : -(⟨0, 0, 0, -b⟩ * (⟨0, 0, 0, 1⟩ : ℍ[ℝ])) + ⟨0, 0, 0, c⟩ = ⟨-b, 0, 0, c⟩ := by
      ext <;> simp
    have hk_c : -(⟨0, 0, 0, c⟩ * (⟨0, 0, 0, 1⟩ : ℍ[ℝ])) = ⟨c, 0, 0, 0⟩ := by
      ext <;> simp
    have hrhs :
        (Polynomial.C (⟨0, 0, 0, -b⟩ : ℍ[ℝ]) * Polynomial.X +
          Polynomial.C (⟨0, 0, 0, c⟩ : ℍ[ℝ])) *
          (Polynomial.X - Polynomial.C (⟨0, 0, 0, 1⟩ : ℍ[ℝ])) =
        Polynomial.C (⟨0, 0, 0, -b⟩ : ℍ[ℝ]) * Polynomial.X ^ 2 +
          Polynomial.C (⟨-b, 0, 0, c⟩ : ℍ[ℝ]) * Polynomial.X +
          Polynomial.C (⟨c, 0, 0, 0⟩ : ℍ[ℝ]) := by
      rw [← hk_b, ← hk_c]
      simp only [sq, add_mul, mul_sub, Polynomial.C_add, Polynomial.C_neg, Polynomial.C_mul,
        mul_assoc, hc1]
      noncomm_ring
    have h' :
        (Polynomial.X - Polynomial.C a₁) * (Polynomial.X - Polynomial.C a₂) *
            (-Polynomial.C (-d₃)) +
          ((Polynomial.X - Polynomial.C a₁) * -Polynomial.C (-d₂) +
            -Polynomial.C (-d₁) * (Polynomial.X - Polynomial.C a₂)) *
            (Polynomial.X - Polynomial.C a₃) =
        (Polynomial.C (⟨0, 0, 0, -b⟩ : ℍ[ℝ]) * Polynomial.X +
          Polynomial.C (⟨0, 0, 0, c⟩ : ℍ[ℝ])) *
          (Polynomial.X - Polynomial.C (⟨0, 0, 0, 1⟩ : ℍ[ℝ])) := h
    rw [hlhs, hrhs] at h'
    exact h'
  have hdc2 : d₁ + d₂ + d₃ = ⟨0, 0, 0, -b⟩ := by
    have hc := congrArg (fun P : Polynomial ℍ[ℝ] ↦ P.coeff 2) hdual
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hc
    norm_num at hc
    exact hc
  have hdc0 : d₁ * a₂ * a₃ + a₁ * d₂ * a₃ + a₁ * a₂ * d₃ = ⟨c, 0, 0, 0⟩ := by
    have hc := congrArg (fun P : Polynomial ℍ[ℝ] ↦ P.coeff 0) hdual
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C] at hc
    norm_num at hc
    exact hc
  have hd10 : d₁.re = 0 := by simp [d₁, hd1_re]
  have hd20 : d₂.re = 0 := by simp [d₂, hd2_re]
  have hd30 : d₃.re = 0 := by simp [d₃, hd3_re]
  have hp1 : a₁.imI * d₁.imI + a₁.imJ * d₁.imJ + a₁.imK * d₁.imK = 0 := by
    simp only [d₁, QuaternionAlgebra.imI_neg, QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg]
    linarith [hperp1]
  have hp2 : a₂.imI * d₂.imI + a₂.imJ * d₂.imJ + a₂.imK * d₂.imK = 0 := by
    simp only [d₂, QuaternionAlgebra.imI_neg, QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg]
    linarith [hperp2]
  have hp3 : a₃.imI * d₃.imI + a₃.imJ * d₃.imJ + a₃.imK * d₃.imK = 0 := by
    simp only [d₃, QuaternionAlgebra.imI_neg, QuaternionAlgebra.imJ_neg, QuaternionAlgebra.imK_neg]
    linarith [hperp3]
  -- Step 3: Split according to the primal cubic factorization classification.
  rcases cubic_primal_factors_classification a₁ a₂ a₃ hprimal with
    ⟨ha3k, ha2_neg, ha1sq⟩ | ⟨ha1k, ha3_neg, ha2sq⟩
  · exact three_factors_right_k_imp_zero ha3k ha2_neg ha1sq hd10 hd20 hd30 hp1 hp2 hp3 hdc2 hdc0
  · exact three_factors_left_k_imp_zero ha1k ha3_neg ha2sq hd10 hd20 hd30 hp1 hp2 hp3 hdc2 hdc0

private lemma primal_deg_one_of_three_factors {L₁ L₂ L₃ : Polynomial ℍ[ℝ[ε]]}
    (d1 : L₁.degree ≤ 1) (d2 : L₂.degree ≤ 1) (d3 : L₃.degree ≤ 1)
    {b c : ℝ} (hmul : L₁ * L₂ * L₃ = verticalDarbouxPoly b c) :
    (primalPoly L₁).degree = 1 ∧ (primalPoly L₂).degree = 1 ∧ (primalPoly L₃).degree = 1 := by
  have hp_le : ∀ L : Polynomial ℍ[ℝ[ε]], L.degree ≤ 1 → (primalPoly L).degree ≤ 1 := by
    intro L hL
    rw [Polynomial.degree_le_iff_coeff_zero]
    intro m hm
    have hLm : L.coeff m = 0 := Polynomial.coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hL hm)
    simp [hLm]
  have hp1 := hp_le L₁ d1
  have hp2 := hp_le L₂ d2
  have hp3 := hp_le L₃ d3
  have hp_mul : (primalPoly (L₁ * L₂ * L₃)).degree = 3 := by
    rw [hmul, primalPoly_verticalDarbouxPoly]
    apply Polynomial.degree_eq_of_le_of_coeff_ne_zero
    · refine le_trans (Polynomial.degree_mul_le _ _) ?_
      have hq : ((Polynomial.X ^ 2 + 1 : Polynomial ℍ[ℝ])).degree ≤ 2 :=
        Polynomial.degree_add_le _ _ |>.trans (max_le (Polynomial.degree_X_pow_le 2)
          (Polynomial.degree_one_le.trans (by decide)))
      have hl : ((Polynomial.X - Polynomial.C (⟨0, 0, 0, 1⟩ : ℍ[ℝ]))).degree ≤ 1 :=
        Polynomial.degree_sub_le _ _ |>.trans (max_le Polynomial.degree_X_le
          (Polynomial.degree_C_le.trans (by decide)))
      exact add_le_add hq hl
    · have hc3 : ((Polynomial.X ^ 2 + 1) *
          (Polynomial.X - Polynomial.C (⟨0, 0, 0, 1⟩ : ℍ[ℝ]))).coeff 3 = 1 := by
        rw [sq]
        simp only [add_mul, mul_sub, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub,
          Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, Polynomial.coeff_X]
        norm_num
      rw [hc3]
      exact one_ne_zero
  have hdeg_le : (3 : WithBot ℕ) ≤
      (primalPoly L₁).degree + (primalPoly L₂).degree + (primalPoly L₃).degree := by
    have h12 := Polynomial.degree_mul_le (primalPoly L₁) (primalPoly L₂)
    have h123 := Polynomial.degree_mul_le (primalPoly L₁ * primalPoly L₂) (primalPoly L₃)
    calc (3 : WithBot ℕ)
        = (primalPoly (L₁ * L₂ * L₃)).degree := hp_mul.symm
      _ = (primalPoly L₁ * primalPoly L₂ * primalPoly L₃).degree := by
          rw [primalPoly_mul, primalPoly_mul]
      _ ≤ (primalPoly L₁ * primalPoly L₂).degree + (primalPoly L₃).degree := h123
      _ ≤ (primalPoly L₁).degree + (primalPoly L₂).degree + (primalPoly L₃).degree :=
          add_le_add h12 le_rfl
  have h_eq_one : ∀ P Q R : Polynomial ℍ[ℝ], P.degree ≤ 1 → Q.degree ≤ 1 → R.degree ≤ 1 →
      (3 : WithBot ℕ) ≤ P.degree + Q.degree + R.degree → P.degree = 1 := by
    intro P Q R hP hQ hR hsum
    by_contra hne
    have hlt : P.degree < 1 := lt_of_le_of_ne hP hne
    cases hdegP : P.degree with
    | bot =>
        have hbot : P.degree + Q.degree + R.degree = ⊥ := by simp [hdegP]
        rw [hbot] at hsum
        exact absurd hsum (by decide)
    | coe n =>
        rw [hdegP] at hlt
        have hn0 : n = 0 := Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hlt)
        have hle0 : P.degree ≤ (0 : ℕ) := le_of_eq (by rw [hdegP, hn0]; rfl)
        have hbad : (3 : WithBot ℕ) ≤ (0 : ℕ) + (1 : ℕ) + (1 : ℕ) :=
          hsum.trans (add_le_add (add_le_add hle0 hQ) hR)
        exact absurd hbad (by decide)
  refine ⟨h_eq_one _ _ _ hp1 hp2 hp3 hdeg_le,
    h_eq_one _ _ _ hp2 hp1 hp3 (by simpa [add_comm, add_left_comm, add_assoc] using hdeg_le),
    h_eq_one _ _ _ hp3 hp1 hp2 (by simpa [add_comm, add_left_comm, add_assoc] using hdeg_le)⟩

private lemma coeff_deg1_prod3_3 (a b c : ℍ[ℝ[ε]]) :
    ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c)).coeff 3 = 1 := by
  have h1 := Polynomial.monic_X_sub_C a
  have h2 := Polynomial.monic_X_sub_C b
  have h3 := Polynomial.monic_X_sub_C c
  have h12 := h1.mul h2
  have h123 := h12.mul h3
  have hdeg : ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) *
      (Polynomial.X - Polynomial.C c)).natDegree = 3 := by
    rw [h12.natDegree_mul' h3.ne_zero, h1.natDegree_mul' h2.ne_zero,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  simpa [← hdeg] using h123.leadingCoeff

private lemma coeff_verticalDarbouxPoly_3 (b c : ℝ) :
    (verticalDarbouxPoly b c).coeff 3 = 1 := by
  rw [verticalDarbouxPoly_def, sq]
  simp only [add_mul, mul_sub, one_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_sub,
    Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  norm_num

/-- A vertical Darboux motion polynomial `verticalDarbouxPoly b c` admits a factorization into three
linear motion polynomials over `ℍ[ℝ[ε]]` if and only if `b = 0 ∧ c = 0`. -/
theorem verticalDarbouxPoly_eq_mul_three_motion_iff (b c : ℝ) :
    (∃ L₁ L₂ L₃ : Polynomial ℍ[ℝ[ε]],
      IsMotionPolynomial L₁ ∧ IsMotionPolynomial L₂ ∧ IsMotionPolynomial L₃ ∧
      L₁.degree ≤ 1 ∧ L₂.degree ≤ 1 ∧ L₃.degree ≤ 1 ∧
      verticalDarbouxPoly b c = L₁ * L₂ * L₃) ↔
      b = 0 ∧ c = 0 := by
  constructor
  · rintro ⟨L₁, L₂, L₃, hm1, hm2, hm3, d1, d2, d3, hmul⟩
    -- Step 1: Show each primal factor has degree 1 and factor out invertible leading units.
    obtain ⟨hp1, hp2, hp3⟩ := primal_deg_one_of_three_factors d1 d2 d3 hmul.symm
    obtain ⟨q₁, h₁, _, _, _, hL1, hm1'⟩ := linear_motion_factor_exists_unit hm1 d1 hp1
    obtain ⟨q₂, h₂, α₂, hα2, hq2, hL2, hm2'⟩ := linear_motion_factor_exists_unit hm2 d2 hp2
    obtain ⟨q₃, h₃, α₃, hα3, hq3, hL3, hm3'⟩ := linear_motion_factor_exists_unit hm3 d3 hp3
    -- Step 2: Commute leading units to the left while preserving `IsMotionPolynomial`.
    obtain ⟨h₂', hcomm2, hm2''⟩ := commute_linear_unit hα2 hq2 h₁
    obtain ⟨h₁', hcomm1, hm1''⟩ := commute_linear_unit hα3 hq3 h₂'
    obtain ⟨h₂'', hcomm2', hm2'''⟩ := commute_linear_unit hα3 hq3 h₂
    have hprod_eq : L₁ * L₂ * L₃ =
        Polynomial.C (q₁ * q₂ * q₃) *
          ((Polynomial.X - Polynomial.C h₁') * (Polynomial.X - Polynomial.C h₂'') *
            (Polynomial.X - Polynomial.C h₃)) := by
      rw [hL1, hL2, hL3]
      calc (Polynomial.C q₁ * (Polynomial.X - Polynomial.C h₁)) *
            (Polynomial.C q₂ * (Polynomial.X - Polynomial.C h₂)) *
            (Polynomial.C q₃ * (Polynomial.X - Polynomial.C h₃))
          = Polynomial.C q₁ * ((Polynomial.X - Polynomial.C h₁) * Polynomial.C q₂) *
              (Polynomial.X - Polynomial.C h₂) * Polynomial.C q₃ *
              (Polynomial.X - Polynomial.C h₃) := by simp only [mul_assoc]
        _ = Polynomial.C (q₁ * q₂) * ((Polynomial.X - Polynomial.C h₂') *
              ((Polynomial.X - Polynomial.C h₂) * Polynomial.C q₃)) *
              (Polynomial.X - Polynomial.C h₃) := by
            rw [hcomm2]
            simp only [Polynomial.C_mul, mul_assoc]
        _ = Polynomial.C (q₁ * q₂) * (((Polynomial.X - Polynomial.C h₂') * Polynomial.C q₃) *
              (Polynomial.X - Polynomial.C h₂'')) * (Polynomial.X - Polynomial.C h₃) := by
            rw [hcomm2']
            simp only [mul_assoc]
        _ = Polynomial.C (q₁ * q₂ * q₃) *
              ((Polynomial.X - Polynomial.C h₁') * (Polynomial.X - Polynomial.C h₂'') *
                (Polynomial.X - Polynomial.C h₃)) := by
            rw [hcomm1]
            simp only [Polynomial.C_mul, mul_assoc]
    -- Step 3: Monicity forces q₁ * q₂ * q₃ = 1, reducing to the monic linear case.
    have hq123 : q₁ * q₂ * q₃ = 1 := by
      have hc3 := congrArg (fun P : Polynomial ℍ[ℝ[ε]] ↦ P.coeff 3) (hmul.trans hprod_eq)
      rw [coeff_verticalDarbouxPoly_3, Polynomial.coeff_C_mul, coeff_deg1_prod3_3, mul_one] at hc3
      exact hc3.symm
    rw [hq123, Polynomial.C_1, one_mul] at hprod_eq
    exact monic_linear_three_factors_imp_zero (hm1'' (hm2'' hm1')) (hm2''' hm2') hm3'
      (hprod_eq.symm.trans hmul.symm)
  · rintro ⟨rfl, rfl⟩
    refine ⟨Polynomial.X - Polynomial.C (⟨0, 1, 0, 0⟩ : ℍ[ℝ[ε]]),
      Polynomial.X + Polynomial.C (⟨0, 1, 0, 0⟩ : ℍ[ℝ[ε]]),
      Polynomial.X - Polynomial.C (⟨0, 0, 0, 1⟩ : ℍ[ℝ[ε]]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [isMotionPolynomial_X_sub_C_iff]; simp
    · rw [← sub_neg_eq_add, ← Polynomial.C_neg]; simp only [isMotionPolynomial_X_sub_C_iff]; simp
    · simp only [isMotionPolynomial_X_sub_C_iff]; simp
    · exact Polynomial.degree_sub_le _ _ |>.trans (max_le Polynomial.degree_X_le
        (Polynomial.degree_C_le.trans (by decide)))
    · exact Polynomial.degree_add_le _ _ |>.trans (max_le Polynomial.degree_X_le
        (Polynomial.degree_C_le.trans (by decide)))
    · exact Polynomial.degree_sub_le _ _ |>.trans (max_le Polynomial.degree_X_le
        (Polynomial.degree_C_le.trans (by decide)))
    · apply poly_dualQuat_ext <;> apply poly_quat_ext <;> simp [verticalDarbouxPoly_def, sq]

/-- A non-degenerate vertical Darboux motion polynomial (`b ≠ 0 ∨ c ≠ 0`) does not admit a
factorization into three linear motion polynomials over `ℍ[ℝ[ε]]`. -/
theorem verticalDarbouxPoly_not_mul_three_motion {b c : ℝ} (hbc : b ≠ 0 ∨ c ≠ 0)
    (L₁ L₂ L₃ : Polynomial ℍ[ℝ[ε]])
    (hm1 : IsMotionPolynomial L₁) (hm2 : IsMotionPolynomial L₂) (hm3 : IsMotionPolynomial L₃)
    (d1 : L₁.degree ≤ 1) (d2 : L₂.degree ≤ 1) (d3 : L₃.degree ≤ 1) :
    verticalDarbouxPoly b c ≠ L₁ * L₂ * L₃ := by
  intro hmul
  have hzero := (verticalDarbouxPoly_eq_mul_three_motion_iff b c).mp
    ⟨L₁, L₂, L₃, hm1, hm2, hm3, d1, d2, d3, hmul⟩
  rcases hbc with hb | hc
  · exact hb hzero.1
  · exact hc hzero.2

/-- Sharp separation witness: without requiring the factors to be motion polynomials,
`verticalDarbouxPoly 1 0` admits a three-factor degree-1 factorization over `ℍ[ℝ[ε]]` whose middle
and right factors violate `IsMotionPolynomial`. -/
theorem exists_nonmotion_linear_factorization_verticalDarbouxPoly :
    ∃ L₁ L₂ L₃ : Polynomial ℍ[ℝ[ε]],
      L₁.degree ≤ 1 ∧ L₂.degree ≤ 1 ∧ L₃.degree ≤ 1 ∧
      verticalDarbouxPoly 1 0 = L₁ * L₂ * L₃ ∧
      ¬ IsMotionPolynomial L₂ ∧ ¬ IsMotionPolynomial L₃ := by
  have h2inv_add : -(Polynomial.C (2 : ℝ)⁻¹) + -(Polynomial.C (2 : ℝ)⁻¹) =
      (-1 : Polynomial ℝ) := by
    rw [← Polynomial.C_neg, ← Polynomial.C_add, ← Polynomial.C_1, ← Polynomial.C_neg]
    congr 1
    norm_num
  refine ⟨Polynomial.X - Polynomial.C (⟨0, 0, 0, 1⟩ : ℍ[ℝ[ε]]),
    Polynomial.X + Polynomial.C (⟨0, 0, 0, (⟨1, -(2 : ℝ)⁻¹⟩ : ℝ[ε])⟩ : ℍ[ℝ[ε]]),
    Polynomial.X - Polynomial.C (⟨0, 0, 0, (⟨1, (2 : ℝ)⁻¹⟩ : ℝ[ε])⟩ : ℍ[ℝ[ε]]),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Polynomial.degree_sub_le _ _ |>.trans (max_le Polynomial.degree_X_le
      (Polynomial.degree_C_le.trans (by decide)))
  · exact Polynomial.degree_add_le _ _ |>.trans (max_le Polynomial.degree_X_le
      (Polynomial.degree_C_le.trans (by decide)))
  · exact Polynomial.degree_sub_le _ _ |>.trans (max_le Polynomial.degree_X_le
      (Polynomial.degree_C_le.trans (by decide)))
  · apply poly_dualQuat_ext
    · apply poly_quat_ext <;> simp [verticalDarbouxPoly_def, sq]
    · apply poly_quat_ext
      · suffices h : (-1 : Polynomial ℝ) * Polynomial.X =
            -(Polynomial.C (2 : ℝ)⁻¹ * Polynomial.X) +
              -(Polynomial.C (2 : ℝ)⁻¹ * Polynomial.X) by
          simpa [verticalDarbouxPoly_def, sq, mul_assoc] using h
        rw [← h2inv_add]
        ring
      · simp [verticalDarbouxPoly_def, sq]
      · simp [verticalDarbouxPoly_def, sq]
      · suffices h : Polynomial.X * ((-1 : Polynomial ℝ) * Polynomial.X) =
            Polynomial.X * (-(Polynomial.C (2 : ℝ)⁻¹ * Polynomial.X) +
              -(Polynomial.C (2 : ℝ)⁻¹ * Polynomial.X)) by
          simpa [verticalDarbouxPoly_def, sq, mul_assoc] using h
        rw [← h2inv_add]
        ring
  · rw [← sub_neg_eq_add, ← Polynomial.C_neg]
    simp only [isMotionPolynomial_X_sub_C_iff]
    simp
  · simp only [isMotionPolynomial_X_sub_C_iff]
    simp

end ThreeFactorImpossibility

end PaperLib.Quaternion
