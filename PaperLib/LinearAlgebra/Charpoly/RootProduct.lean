/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Ring-Homomorphism Transfer for Characteristic-Root Determinant Products

This module builds on the split-domain and algebraically closed characteristic-root product
formula (`Matrix.det_aeval_eq_prod_roots_charpoly_of_splits` and
`Matrix.det_aeval_eq_prod_roots_charpoly` in `TauCeti.LinearAlgebra.Matrix.Charpoly.Roots`) to
establish universe-polymorphic ring-homomorphism transfer identities expressing `φ (det (q(A)))`
as the product of `(q.map φ).eval z` over the roots `z` of `A.charpoly.map φ` (counted with
algebraic multiplicity), together with the integer-to-complex specialization, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.Matrix.det_aeval_map_eq_prod_roots_of_splits`: ring-homomorphism transfer `φ : R →+* K`
  into an integral domain `K` in which `A.charpoly.map φ` splits.
- `PaperLib.Matrix.det_aeval_map_eq_prod_roots`: ring-homomorphism transfer `φ : R →+* K` into an
  algebraically closed field `K`.
- `PaperLib.Matrix.intCast_det_aeval_eq_prod_roots`: specialization to integer matrices
  `A : Matrix n n ℤ` and polynomials `q : Polynomial ℤ` evaluated in `ℂ`.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  ISBN `978-0-521-54823-6`, `doi:10.1017/cbo9781139020411`.
- S. Lang, *Algebra*, 3rd ed., Graduate Texts in Mathematics **211**, Springer, 2002,
  ISBN `978-0-387-95385-4`, `doi:10.1007/978-1-4613-0041-0`.
* Juemin Lin, Jianchun Wu, *Deciding whether a mapping torus is of full rank*, arXiv:2306.07602
  (2023) (source licensed under CC BY 4.0).

## Tags

characteristic polynomial, matrix polynomial, determinant, eigenvalues, algebraically closed field
-/

public section

namespace PaperLib.Matrix

section RingHomTransfer

variable {R K n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

private lemma mapMatrix_aeval [CommRing K] (φ : R →+* K) (A : _root_.Matrix n n R)
    (q : Polynomial R) :
    φ.mapMatrix (Polynomial.aeval A q) = Polynomial.aeval (A.map φ) (q.map φ) := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map,
    RingHom.mapMatrix_apply]
  congr 1
  ext r i j
  simp [Algebra.algebraMap_eq_smul_one, _root_.Matrix.one_apply, apply_ite φ]

/-- Ring-homomorphism transfer of the characteristic-root determinant product formula: for a ring
homomorphism `φ : R →+* K` into an integral domain `K` such that `A.charpoly.map φ` splits over
`K`, `φ (det (q(A)))` equals the product of `(q.map φ).eval z` over the roots `z` of
`A.charpoly.map φ` counted with algebraic multiplicity. -/
theorem det_aeval_map_eq_prod_roots_of_splits [CommRing K] [IsDomain K] (φ : R →+* K)
    {A : _root_.Matrix n n R} (hA : (A.charpoly.map φ).Splits) (q : Polynomial R) :
    φ (Polynomial.aeval A q).det =
      ((A.charpoly.map φ).roots.map fun z ↦ Polynomial.eval z (q.map φ)).prod := by
  have hsplit : (A.map φ).charpoly.Splits := by
    rwa [_root_.Matrix.charpoly_map]
  rw [RingHom.map_det, mapMatrix_aeval,
    _root_.Matrix.det_aeval_eq_prod_roots_charpoly_of_splits hsplit,
    _root_.Matrix.charpoly_map]

/-- Ring-homomorphism transfer of the characteristic-root determinant product formula into an
algebraically closed field `K`: for any `φ : R →+* K`, any `A : Matrix n n R`, and any
`q : Polynomial R`, `φ (det (q(A)))` equals the product of `(q.map φ).eval z` over the roots `z`
of `A.charpoly.map φ` counted with algebraic multiplicity. -/
theorem det_aeval_map_eq_prod_roots [Field K] [IsAlgClosed K] (φ : R →+* K)
    (A : _root_.Matrix n n R) (q : Polynomial R) :
    φ (Polynomial.aeval A q).det =
      ((A.charpoly.map φ).roots.map fun z ↦ Polynomial.eval z (q.map φ)).prod := by
  rw [RingHom.map_det, mapMatrix_aeval, _root_.Matrix.det_aeval_eq_prod_roots_charpoly,
    _root_.Matrix.charpoly_map]

end RingHomTransfer

section IntCast

/-- Specialization of `det_aeval_map_eq_prod_roots` to integer matrices `A : Matrix n n ℤ` and
integer polynomials `q : Polynomial ℤ` via `Int.castRingHom ℂ`. -/
theorem intCast_det_aeval_eq_prod_roots {n : Type*} [Fintype n] [DecidableEq n]
    (A : _root_.Matrix n n ℤ) (q : Polynomial ℤ) :
    ((Polynomial.aeval A q).det : ℂ) =
      ((A.charpoly.map (Int.castRingHom ℂ)).roots.map
        fun z ↦ Polynomial.eval z (q.map (Int.castRingHom ℂ))).prod :=
  det_aeval_map_eq_prod_roots (Int.castRingHom ℂ) A q

-- Concrete `2 × 2` rotation-matrix check where `A.charpoly = X ^ 2 + 1` is irreducible over `ℤ`.
example :
    ((Polynomial.aeval (_root_.Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then (-1 : ℤ) else if i = 1 ∧ j = 0 then 1 else 0)
      (Polynomial.X + 1 : Polynomial ℤ)).det : ℂ) = 2 := by
  have h := intCast_det_aeval_eq_prod_roots
    (_root_.Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then (-1 : ℤ) else if i = 1 ∧ j = 0 then 1 else 0)
    (Polynomial.X + 1)
  have hcp :
      (_root_.Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then (-1 : ℤ) else if i = 1 ∧ j = 0 then 1 else 0).charpoly =
        Polynomial.X ^ 2 + 1 := by
    rw [_root_.Matrix.charpoly_fin_two]
    simp [_root_.Matrix.trace, _root_.Matrix.det_fin_two]
  have hpoly :
      ((_root_.Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 1 then (-1 : ℤ) else if i = 1 ∧ j = 0 then 1 else 0).charpoly.map
        (Int.castRingHom ℂ)) =
        (Polynomial.X - Polynomial.C Complex.I) * (Polynomial.X - Polynomial.C (-Complex.I)) := by
    rw [hcp]
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    have hI : Polynomial.C Complex.I ^ 2 = (-1 : Polynomial ℂ) := by
      rw [← Polynomial.C_pow, Complex.I_sq, map_neg, map_one]
    calc Polynomial.X ^ 2 + 1 = Polynomial.X ^ 2 - (-1 : Polynomial ℂ) := by ring
      _ = Polynomial.X ^ 2 - Polynomial.C Complex.I ^ 2 := by rw [hI]
      _ = (Polynomial.X - Polynomial.C Complex.I) * (Polynomial.X - Polynomial.C (-Complex.I)) := by
        rw [map_neg]; ring
  have hroots :
      ((_root_.Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 1 then (-1 : ℤ) else if i = 1 ∧ j = 0 then 1 else 0).charpoly.map
        (Int.castRingHom ℂ)).roots = {Complex.I, -Complex.I} := by
    rw [hpoly]
    have h1 : (Polynomial.X - Polynomial.C Complex.I) * (Polynomial.X - Polynomial.C (-Complex.I)) =
        (({Complex.I, -Complex.I} : Multiset ℂ).map
          fun z ↦ Polynomial.X - Polynomial.C z).prod := by
      simp [mul_comm]
    rw [h1, Polynomial.roots_multiset_prod_X_sub_C]
  rw [h, hroots]
  simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  calc (Complex.I + 1) * (-Complex.I + 1) = 1 - Complex.I ^ 2 := by ring
    _ = 2 := by rw [Complex.I_sq]; norm_num

end IntCast

end PaperLib.Matrix
