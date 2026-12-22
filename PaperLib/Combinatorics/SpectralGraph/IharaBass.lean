/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.HashimotoMatrix
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Combinatorics.SimpleGraph.Dart.Matrix

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Combinatorics.SimpleGraph.Dart.Basic

/-!
# The Ihara–Bass Determinant Formula and Spectral Containment

Develops the Bass companion matrix `SimpleGraph.bassMatrix` (`B^*`) and connects the Hashimoto
matrix `SimpleGraph.hashimotoMatrix` (`B`) and `TauCeti`'s dart-reversal matrix
`SimpleGraph.dartSymmMatrix` (`J`) to `B^*`:
`SimpleGraph.charpoly_dartSymmMatrix`, `SimpleGraph.charpoly_bassMatrix_eq_det_quadratic`, Bass's
formula `(X^2 - 1)^|V| * B.charpoly = (X^2 - 1)^|E| * (B^*).charpoly`, spectral containment for
`μ ≠ ±1`, and witnesses on `K₃`, `C₄`, and `K₂`.

## References

* Ivan Jokić, Piet Van Mieghem, *Linear Clustering Process on Networks*, arXiv:2209.11617 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Finset Matrix Polynomial

namespace SimpleGraph

section BassMatrixDef

variable {V : Type*} (G : SimpleGraph V) (R : Type*) [Fintype V] [DecidableEq V]
  [DecidableRel G.Adj] [AddGroupWithOne R]

/-- The `2 |V| × 2 |V|` Bass companion matrix `B^* = fromBlocks A (1 - D) 1 0`. -/
def bassMatrix : Matrix (V ⊕ V) (V ⊕ V) R :=
  Matrix.fromBlocks (G.adjMatrix R) (1 - G.degMatrix R) 1 0

/-- Definitional expansion of `SimpleGraph.bassMatrix`. -/
theorem bassMatrix_def :
    G.bassMatrix R = Matrix.fromBlocks (G.adjMatrix R) (1 - G.degMatrix R) 1 0 := by rfl

/-- Top-left block of `SimpleGraph.bassMatrix`. -/
@[simp] theorem bassMatrix_toBlocks₁₁ : (G.bassMatrix R).toBlocks₁₁ = G.adjMatrix R := by rfl

/-- Top-right block of `SimpleGraph.bassMatrix`. -/
@[simp] theorem bassMatrix_toBlocks₁₂ : (G.bassMatrix R).toBlocks₁₂ = 1 - G.degMatrix R := by rfl

/-- Bottom-left block of `SimpleGraph.bassMatrix`. -/
@[simp] theorem bassMatrix_toBlocks₂₁ : (G.bassMatrix R).toBlocks₂₁ = 1 := by rfl

/-- Bottom-right block of `SimpleGraph.bassMatrix`. -/
@[simp] theorem bassMatrix_toBlocks₂₂ : (G.bassMatrix R).toBlocks₂₂ = 0 := by rfl

/-- Top-left entrywise evaluation of `SimpleGraph.bassMatrix`. -/
@[simp] theorem bassMatrix_apply_inl_inl (u v : V) :
    G.bassMatrix R (Sum.inl u) (Sum.inl v) = if G.Adj u v then 1 else 0 := by rfl

/-- Top-right entrywise evaluation of `SimpleGraph.bassMatrix`. -/
@[simp] theorem bassMatrix_apply_inl_inr (u v : V) :
    G.bassMatrix R (Sum.inl u) (Sum.inr v) = if u = v then 1 - (G.degree u : R) else 0 := by
  by_cases huv : u = v <;> simp [bassMatrix, degMatrix, huv]; subst huv; rfl

/-- Bottom-left entrywise evaluation of `SimpleGraph.bassMatrix`. -/
@[simp] theorem bassMatrix_apply_inr_inl (u v : V) :
    G.bassMatrix R (Sum.inr u) (Sum.inl v) = if u = v then 1 else 0 := by
  simp [bassMatrix, Matrix.one_apply]

/-- Bottom-right entrywise evaluation of `SimpleGraph.bassMatrix`. -/
@[simp] theorem bassMatrix_apply_inr_inr (u v : V) :
    G.bassMatrix R (Sum.inr u) (Sum.inr v) = 0 := by rfl

end BassMatrixDef

section ReversalDeterminant

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma det_X_smul_sub_smul_dartSymmMatrix (R : Type*) [CommRing R] (s : R) :
    ((Polynomial.X : R[X]) • (1 : Matrix G.Dart G.Dart R[X]) -
        Polynomial.C s • (G.dartSymmMatrix R).map Polynomial.C).det =
      (Polynomial.X ^ 2 - Polynomial.C (s ^ 2)) ^ Fintype.card G.edgeSet := by
  apply Polynomial.toLaurent_injective
  let ι : R[X] →+* LaurentPolynomial R := Polynomial.toLaurent
  let t : LaurentPolynomial R := LaurentPolynomial.T 1
  let u : LaurentPolynomial R := LaurentPolynomial.T (-1)
  have htu : t * u = 1 := by dsimp only [t, u]; rw [← LaurentPolynomial.T_add]; simp
  have hιX : ι Polynomial.X = t := Polynomial.toLaurent_X
  have hLHS : ι ((Polynomial.X : R[X]) • (1 : Matrix G.Dart G.Dart R[X]) -
      Polynomial.C s • (G.dartSymmMatrix R).map Polynomial.C).det =
      (t • (1 - (LaurentPolynomial.C s * u) • G.dartSymmMatrix (LaurentPolynomial R))).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    refine Matrix.ext fun d d' ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      dartSymmMatrix_apply, smul_eq_mul, map_sub, map_mul, hιX]
    have hιC : ι (Polynomial.C s) = LaurentPolynomial.C s := Polynomial.toLaurent_C s
    rw [hιC]
    split_ifs <;> simp [mul_sub] <;> linear_combination LaurentPolynomial.C s * htu.symm
  rw [hLHS, Matrix.det_smul, G.det_one_sub_smul_dartSymmMatrix (LaurentPolynomial.C s * u),
    G.dart_card_eq_twice_card_edges, pow_mul, ← mul_pow, G.card_edgeSet]
  have hRHS : ι ((Polynomial.X ^ 2 - Polynomial.C (s ^ 2)) ^ #G.edgeFinset) =
      (t ^ 2 - LaurentPolynomial.C (s ^ 2)) ^ #G.edgeFinset := by
    simp only [map_pow, map_sub, hιX]
    rw [show ι (Polynomial.C s) = LaurentPolynomial.C s from Polynomial.toLaurent_C s]
  rw [hRHS]
  congr 1
  have htu2 : t ^ 2 * u ^ 2 = 1 := by rw [← mul_pow, htu, one_pow]
  calc t ^ 2 * (1 - (LaurentPolynomial.C s * u) ^ 2)
      = t ^ 2 - LaurentPolynomial.C (s ^ 2) * (t ^ 2 * u ^ 2) := by
        rw [map_pow]; ring
    _ = t ^ 2 - LaurentPolynomial.C (s ^ 2) := by rw [htu2, mul_one]

/-- Determinant of `X • 1 + J.map C` is `(X ^ 2 - 1) ^ |E|`. -/
theorem det_X_smul_add_dartSymmMatrix (R : Type*) [CommRing R] :
    ((Polynomial.X : R[X]) • (1 : Matrix G.Dart G.Dart R[X]) +
        (G.dartSymmMatrix R).map Polynomial.C).det =
      (Polynomial.X ^ 2 - 1) ^ Fintype.card G.edgeSet := by
  simpa [sub_eq_add_neg, neg_smul] using G.det_X_smul_sub_smul_dartSymmMatrix R (-1)

/-- Determinant of `X • 1 - J.map C` is `(X ^ 2 - 1) ^ |E|`. -/
theorem det_X_smul_sub_dartSymmMatrix (R : Type*) [CommRing R] :
    ((Polynomial.X : R[X]) • (1 : Matrix G.Dart G.Dart R[X]) -
        (G.dartSymmMatrix R).map Polynomial.C).det =
      (Polynomial.X ^ 2 - 1) ^ Fintype.card G.edgeSet := by
  simpa using G.det_X_smul_sub_smul_dartSymmMatrix R 1

/-- Characteristic polynomial of the dart reversal matrix `J`. -/
theorem charpoly_dartSymmMatrix (R : Type*) [CommRing R] :
    (G.dartSymmMatrix R).charpoly = (Polynomial.X ^ 2 - 1) ^ Fintype.card G.edgeSet := by
  have hcm : (G.dartSymmMatrix R).charmatrix = (Polynomial.X : R[X]) •
      (1 : Matrix G.Dart G.Dart R[X]) - (G.dartSymmMatrix R).map Polynomial.C := by
    ext d d'; by_cases h : d = d' <;> simp [h]
  rw [Matrix.charpoly, hcm, det_X_smul_sub_dartSymmMatrix]

end ReversalDeterminant

section BassFormula

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma scalar_eq_smul_one {n α : Type*} [Fintype n] [DecidableEq n] [CommRing α]
    (a : α) : Matrix.scalar n a = a • (1 : Matrix n n α) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h]

private lemma charmatrix_eq_smul_one_sub {n α : Type*} [Fintype n] [DecidableEq n] [CommRing α]
    (M : Matrix n n α) : M.charmatrix =
      (Polynomial.X : α[X]) • (1 : Matrix n n α[X]) - M.map Polynomial.C := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- The characteristic polynomial of `B^*` equals `(X ^ 2 • 1 - X • A + (D - 1)).det`. -/
theorem charpoly_bassMatrix_eq_det_quadratic (R : Type*) [CommRing R] :
    (G.bassMatrix R).charpoly =
      ((Polynomial.X : R[X]) ^ 2 • (1 : Matrix V V R[X]) -
        (Polynomial.X : R[X]) • (G.adjMatrix R).map Polynomial.C +
        ((G.degMatrix R).map Polynomial.C - 1)).det := by
  let A : Matrix V V R[X] := (G.adjMatrix R).map Polynomial.C
  let D : Matrix V V R[X] := (G.degMatrix R).map Polynomial.C
  let E : Matrix (V ⊕ V) (V ⊕ V) R[X] := Matrix.fromBlocks 0 (-1) 1 0
  have hE_det : E.det = 1 := by
    rw [show E = Matrix.fromBlocks (1 : Matrix V V R[X]) (-1) 0 1 *
      Matrix.fromBlocks 1 0 1 1 * Matrix.fromBlocks 1 (-1) 0 1 by
        simp [E, Matrix.fromBlocks_multiply]]; simp [Matrix.det_mul]
  have hcm : (G.bassMatrix R).charmatrix = Matrix.fromBlocks
      ((Polynomial.X : R[X]) • 1 - A) (D - 1) (-1) ((Polynomial.X : R[X]) • 1) := by
    rw [bassMatrix_def, Matrix.charmatrix_fromBlocks, charmatrix_eq_smul_one_sub,
      Matrix.charmatrix_zero, scalar_eq_smul_one]; simp [A, D, Matrix.map_sub, Matrix.map_one]
  have hprod : E * (G.bassMatrix R).charmatrix = Matrix.fromBlocks
      1 (-((Polynomial.X : R[X]) • 1)) ((Polynomial.X : R[X]) • 1 - A) (D - 1) := by
    rw [hcm]; simp [E, Matrix.fromBlocks_multiply]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, hE_det, one_mul, Matrix.det_fromBlocks_one₁₁] at hdet
  have halg : D - 1 - ((Polynomial.X : R[X]) • 1 - A) * (-((Polynomial.X : R[X]) • 1)) =
      (Polynomial.X : R[X]) ^ 2 • 1 - (Polynomial.X : R[X]) • A + (D - 1) := by
    simp only [Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, smul_sub, smul_smul, ← sq]; abel
  rw [Matrix.charpoly, hdet, halg]

/-- **Bass's determinant formula**:
`(X ^ 2 - 1) ^ |V| * B.charpoly = (X ^ 2 - 1) ^ |E| * (B^*).charpoly`. -/
theorem charpoly_hashimotoMatrix_eq (R : Type*) [CommRing R] :
    (Polynomial.X ^ 2 - 1 : R[X]) ^ Fintype.card V * (G.hashimotoMatrix R).charpoly =
      (Polynomial.X ^ 2 - 1 : R[X]) ^ Fintype.card G.edgeSet * (G.bassMatrix R).charpoly := by
  apply Polynomial.toLaurent_injective
  let ι : R[X] →+* LaurentPolynomial R := Polynomial.toLaurent
  let t : LaurentPolynomial R := LaurentPolynomial.T 1
  let u : LaurentPolynomial R := LaurentPolynomial.T (-1)
  have hut : u * t = 1 := by dsimp only [u, t]; rw [← LaurentPolynomial.T_add]; simp
  have htu : t * u = 1 := by dsimp only [u, t]; rw [← LaurentPolynomial.T_add]; simp
  have hιX : ι Polynomial.X = t := Polynomial.toLaurent_X
  have hbass := G.bass_det_identity (R := LaurentPolynomial R) u
  have h1u2 : 1 - u ^ 2 = u ^ 2 * (t ^ 2 - 1) := by
    rw [mul_sub, mul_one, show u ^ 2 * t ^ 2 = (u * t) ^ 2 by ring, hut, one_pow]
  have hLHS_mat : (1 : Matrix G.Dart G.Dart (LaurentPolynomial R)) -
      u • G.hashimotoMatrix (LaurentPolynomial R) =
      u • (t • (1 : Matrix G.Dart G.Dart (LaurentPolynomial R)) -
        G.hashimotoMatrix (LaurentPolynomial R)) := by
    rw [smul_sub, smul_smul, hut, one_smul]
  have hRHS_mat : (1 : Matrix V V (LaurentPolynomial R)) -
      u • G.adjMatrix (LaurentPolynomial R) +
      u ^ 2 • (Matrix.diagonal (fun v ↦ (G.degree v : LaurentPolynomial R)) - 1) =
      u ^ 2 • (t ^ 2 • (1 : Matrix V V (LaurentPolynomial R)) -
        t • G.adjMatrix (LaurentPolynomial R) +
        (Matrix.diagonal (fun v ↦ (G.degree v : LaurentPolynomial R)) - 1)) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    have hut2 : u ^ 2 * t ^ 2 = 1 := by rw [show u ^ 2 * t ^ 2 = (u * t) ^ 2 by ring, hut, one_pow]
    have hut1 : u ^ 2 * t = u := by rw [show u ^ 2 * t = u * (u * t) by ring, hut, mul_one]
    calc (if i = j then (1 : LaurentPolynomial R) else 0) -
          u * G.adjMatrix (LaurentPolynomial R) i j +
          u ^ 2 * ((Matrix.diagonal (fun v ↦ (G.degree v : LaurentPolynomial R)) i j) -
            if i = j then 1 else 0)
        = (u ^ 2 * t ^ 2) * (if i = j then (1 : LaurentPolynomial R) else 0) -
            (u ^ 2 * t) * G.adjMatrix (LaurentPolynomial R) i j +
            u ^ 2 * ((Matrix.diagonal (fun v ↦ (G.degree v : LaurentPolynomial R)) i j) -
              if i = j then 1 else 0) := by rw [hut2, hut1, one_mul]
      _ = u ^ 2 * (t ^ 2 * (if i = j then (1 : LaurentPolynomial R) else 0) -
            t * G.adjMatrix (LaurentPolynomial R) i j +
            ((Matrix.diagonal (fun v ↦ (G.degree v : LaurentPolynomial R)) i j) -
              if i = j then 1 else 0)) := by ring
  rw [h1u2, hLHS_mat, hRHS_mat, Matrix.det_smul, Matrix.det_smul,
    G.dart_card_eq_twice_card_edges, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hbass
  have hbass' : u ^ (2 * Fintype.card V + 2 * #G.edgeFinset) *
      ((t ^ 2 - 1) ^ Fintype.card V *
        (t • (1 : Matrix G.Dart G.Dart (LaurentPolynomial R)) -
          G.hashimotoMatrix (LaurentPolynomial R)).det) =
      u ^ (2 * Fintype.card V + 2 * #G.edgeFinset) *
      ((t ^ 2 - 1) ^ #G.edgeFinset *
        (t ^ 2 • (1 : Matrix V V (LaurentPolynomial R)) - t • G.adjMatrix (LaurentPolynomial R) +
          (Matrix.diagonal (fun v ↦ (G.degree v : LaurentPolynomial R)) - 1)).det) := by
    calc u ^ (2 * Fintype.card V + 2 * #G.edgeFinset) *
          ((t ^ 2 - 1) ^ Fintype.card V *
            (t • (1 : Matrix G.Dart G.Dart (LaurentPolynomial R)) -
              G.hashimotoMatrix (LaurentPolynomial R)).det)
        = (u ^ (2 * Fintype.card V) * (t ^ 2 - 1) ^ Fintype.card V) *
            (u ^ (2 * #G.edgeFinset) *
              (t • (1 : Matrix G.Dart G.Dart (LaurentPolynomial R)) -
                G.hashimotoMatrix (LaurentPolynomial R)).det) := by
          rw [pow_add]; ring
      _ = (u ^ (2 * #G.edgeFinset) * (t ^ 2 - 1) ^ #G.edgeFinset) *
            (u ^ (2 * Fintype.card V) *
              (t ^ 2 • (1 : Matrix V V (LaurentPolynomial R)) -
                t • G.adjMatrix (LaurentPolynomial R) +
                (Matrix.diagonal (fun v ↦ (G.degree v : LaurentPolynomial R)) - 1)).det) := hbass
      _ = u ^ (2 * Fintype.card V + 2 * #G.edgeFinset) *
            ((t ^ 2 - 1) ^ #G.edgeFinset *
              (t ^ 2 • (1 : Matrix V V (LaurentPolynomial R)) -
                t • G.adjMatrix (LaurentPolynomial R) +
                (Matrix.diagonal (fun v ↦ (G.degree v : LaurentPolynomial R)) - 1)).det) := by
          rw [pow_add]; ring
  have hu_unit : IsUnit u := ⟨⟨u, t, hut, htu⟩, rfl⟩
  have hcancel := (hu_unit.pow (2 * Fintype.card V + 2 * #G.edgeFinset)).mul_left_cancel hbass'
  have hLHS_map : ι ((Polynomial.X ^ 2 - 1 : R[X]) ^ Fintype.card V *
      (G.hashimotoMatrix R).charpoly) =
      (t ^ 2 - 1) ^ Fintype.card V *
        (t • (1 : Matrix G.Dart G.Dart (LaurentPolynomial R)) -
          G.hashimotoMatrix (LaurentPolynomial R)).det := by
    rw [Matrix.charpoly, charmatrix_eq_smul_one_sub]
    simp only [map_mul, map_pow, map_sub, map_one, hιX, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 2; refine Matrix.ext fun d d' ↦ ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.map_apply, hashimotoMatrix_apply]
    split_ifs <;> simp [hιX]
  have hRHS_map : ι ((Polynomial.X ^ 2 - 1 : R[X]) ^ Fintype.card G.edgeSet *
      (G.bassMatrix R).charpoly) =
      (t ^ 2 - 1) ^ #G.edgeFinset *
        (t ^ 2 • (1 : Matrix V V (LaurentPolynomial R)) - t • G.adjMatrix (LaurentPolynomial R) +
          (Matrix.diagonal (fun v ↦ (G.degree v : LaurentPolynomial R)) - 1)).det := by
    rw [G.charpoly_bassMatrix_eq_det_quadratic R, G.card_edgeSet]
    simp only [map_mul, map_pow, map_sub, map_one, hιX, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 2; refine Matrix.ext fun v w ↦ ?_
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.map_apply, adjMatrix_apply, degMatrix, Matrix.diagonal_apply, smul_eq_mul,
      map_add, map_sub]
    split_ifs <;> simp [hιX]
  exact hLHS_map.trans (hcancel.trans hRHS_map.symm)

/-- When `|V| = |E|`, the characteristic polynomials of `B` and `B^*` coincide. -/
theorem charpoly_hashimotoMatrix_eq_charpoly_bassMatrix_of_card_eq (R : Type*) [CommRing R]
    (hcard : Fintype.card V = Fintype.card G.edgeSet) :
    (G.hashimotoMatrix R).charpoly = (G.bassMatrix R).charpoly := by
  have h := G.charpoly_hashimotoMatrix_eq R; rw [← hcard] at h
  exact ((Polynomial.monic_X_pow_sub_one (R := R) two_ne_zero).pow _).isRegular.left h

end BassFormula

section SpectralContainment

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Over an integral domain `R`, for `μ ≠ ±1`, `B.charpoly.IsRoot μ ↔ (B^*).charpoly.IsRoot μ`. -/
theorem isRoot_charpoly_hashimotoMatrix_iff_isRoot_charpoly_bassMatrix {R : Type*}
    [CommRing R] [IsDomain R] {μ : R} (h1 : μ ≠ 1) (hneg1 : μ ≠ -1) :
    (G.hashimotoMatrix R).charpoly.IsRoot μ ↔ (G.bassMatrix R).charpoly.IsRoot μ := by
  have hev := congrArg (Polynomial.eval μ) (G.charpoly_hashimotoMatrix_eq R)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one] at hev
  have hsq : μ ^ 2 - 1 ≠ 0 := by
    rw [show μ ^ 2 - 1 = (μ - 1) * (μ + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (add_eq_zero_iff_eq_neg.not.mpr hneg1)
  constructor <;> intro hμ <;> rw [hμ.eq_zero, mul_zero] at hev
  · exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ hsq)
  · exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hsq)

/-- Over an integral domain `R`, any root `μ ≠ ±1` of `B.charpoly` is one of `(B^*).charpoly`. -/
theorem isRoot_charpoly_bassMatrix_of_isRoot_charpoly_hashimotoMatrix {R : Type*}
    [CommRing R] [IsDomain R] {μ : R}
    (hμ : (G.hashimotoMatrix R).charpoly.IsRoot μ) (h1 : μ ≠ 1) (hneg1 : μ ≠ -1) :
    (G.bassMatrix R).charpoly.IsRoot μ :=
  (G.isRoot_charpoly_hashimotoMatrix_iff_isRoot_charpoly_bassMatrix h1 hneg1).mp hμ

/-- **Angel–Friedman–Hoory**: over a field `K`, any eigenvalue `μ ≠ ±1` of `B` is in `B^*`'s
spectrum. -/
theorem mem_spectrum_bassMatrix_of_mem_spectrum_hashimotoMatrix {K : Type*} [Field K]
    {μ : K} (hμ : μ ∈ spectrum K (G.hashimotoMatrix K)) (h1 : μ ≠ 1) (hneg1 : μ ≠ -1) :
    μ ∈ spectrum K (G.bassMatrix K) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hμ ⊢
  exact G.isRoot_charpoly_bassMatrix_of_isRoot_charpoly_hashimotoMatrix hμ h1 hneg1

/-- Over any field `K`, for `μ ≠ ±1`, `μ ∈ spectrum K B ↔ μ ∈ spectrum K B^*`. -/
theorem mem_spectrum_hashimotoMatrix_iff_mem_spectrum_bassMatrix {K : Type*} [Field K]
    {μ : K} (h1 : μ ≠ 1) (hneg1 : μ ≠ -1) :
    μ ∈ spectrum K (G.hashimotoMatrix K) ↔ μ ∈ spectrum K (G.bassMatrix K) := by
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly]
  exact G.isRoot_charpoly_hashimotoMatrix_iff_isRoot_charpoly_bassMatrix h1 hneg1

/-- `Module.End.HasEigenvalue` spectral containment for `B` and `B^*`. -/
theorem hasEigenvalue_mulVecLin_bassMatrix_of_hasEigenvalue_mulVecLin_hashimotoMatrix
    {K : Type*} [Field K] {μ : K}
    (hμ : Module.End.HasEigenvalue (G.hashimotoMatrix K).mulVecLin μ)
    (h1 : μ ≠ 1) (hneg1 : μ ≠ -1) :
    Module.End.HasEigenvalue (G.bassMatrix K).mulVecLin μ := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_mulVecLin] at hμ ⊢
  exact G.mem_spectrum_bassMatrix_of_mem_spectrum_hashimotoMatrix hμ h1 hneg1

end SpectralContainment

section Witnesses

private def cycleFourSplitEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun | Sum.inl 0 => 0 | Sum.inl 1 => 2 | Sum.inr 0 => 1 | Sum.inr 1 => 3
  invFun | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inl 1 | 3 => Sum.inr 1
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Explicit Bass matrix characteristic polynomial on `completeGraph (Fin 3)`. -/
theorem charpoly_bassMatrix_completeGraph_fin_three (R : Type*) [CommRing R] :
    ((completeGraph (Fin 3)).bassMatrix R).charpoly = (Polynomial.X ^ 3 - 1) ^ 2 := by
  rw [charpoly_bassMatrix_eq_det_quadratic, show (Polynomial.X : R[X]) ^ 2 •
      (1 : Matrix (Fin 3) (Fin 3) R[X]) -
      (Polynomial.X : R[X]) • ((completeGraph (Fin 3)).adjMatrix R).map Polynomial.C +
      (((completeGraph (Fin 3)).degMatrix R).map Polynomial.C - 1) =
      Matrix.of fun i j ↦ if i = j then (Polynomial.X : R[X]) ^ 2 + 1 else -Polynomial.X by
    refine Matrix.ext fun i j ↦ ?_; by_cases hij : i = j <;> simp [degMatrix, hij, map_ofNat]
    norm_num, Matrix.det_fin_three]
  simp; ring

/-- Explicit Hashimoto characteristic polynomial on `completeGraph (Fin 3)`. -/
theorem charpoly_hashimotoMatrix_completeGraph_fin_three (R : Type*) [CommRing R] :
    ((completeGraph (Fin 3)).hashimotoMatrix R).charpoly = (Polynomial.X ^ 3 - 1) ^ 2 := by
  have hcard : Fintype.card (Fin 3) = Fintype.card (completeGraph (Fin 3)).edgeSet := by
    rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide
  rw [charpoly_hashimotoMatrix_eq_charpoly_bassMatrix_of_card_eq _ R hcard,
    charpoly_bassMatrix_completeGraph_fin_three]

/-- Explicit Bass matrix characteristic polynomial on `cycleGraph 4`. -/
theorem charpoly_bassMatrix_cycleGraph_four (R : Type*) [CommRing R] :
    ((cycleGraph 4).bassMatrix R).charpoly = (Polynomial.X ^ 4 - 1) ^ 2 := by
  rw [charpoly_bassMatrix_eq_det_quadratic]
  let Q : Matrix (Fin 4) (Fin 4) R[X] :=
    (Polynomial.X : R[X]) ^ 2 • (1 : Matrix (Fin 4) (Fin 4) R[X]) -
      (Polynomial.X : R[X]) • ((cycleGraph 4).adjMatrix R).map Polynomial.C +
      (((cycleGraph 4).degMatrix R).map Polynomial.C - 1)
  change Q.det = (Polynomial.X ^ 4 - 1) ^ 2
  let P : Matrix (Fin 2) (Fin 2) R[X] :=
    Matrix.of fun i j ↦ if i = j then Polynomial.X ^ 2 + 1 else 0
  let B : Matrix (Fin 2) (Fin 2) R[X] := Matrix.of fun _ _ ↦ -Polynomial.X
  have hQ : Q.reindex cycleFourSplitEquiv.symm cycleFourSplitEquiv.symm =
      Matrix.fromBlocks P B B P := by
    have hdeg : ∀ i : Fin 4, (cycleGraph 4).degree i = 2 :=
      fun i ↦ SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := i)
    have hadj : ∀ x y : Fin 2 ⊕ Fin 2, (cycleGraph 4).Adj
        (cycleFourSplitEquiv x) (cycleFourSplitEquiv y) ↔ x.isLeft ≠ y.isLeft := by
      intro x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
        rw [SimpleGraph.cycleGraph_adj'] <;> decide
    refine Matrix.ext fun x y ↦ ?_; rcases x with i | i <;> rcases y with j | j <;>
      simp [Q, P, B, hadj, degMatrix, hdeg, map_ofNat] <;>
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply] <;> ring
  let L : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R[X] := Matrix.fromBlocks 1 1 0 1
  let U : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R[X] := Matrix.fromBlocks 1 (-1) 0 1
  have hLU : L * Matrix.fromBlocks P B B P * U = Matrix.fromBlocks (P + B) 0 B (P - B) := by
    simp only [L, U, Matrix.fromBlocks_multiply]; refine Matrix.ext fun x y ↦ ?_
    rcases x with i | i <;> rcases y with j | j <;> simp [sub_eq_add_neg] <;> ring
  have hdet := congrArg Matrix.det hLU
  simp only [Matrix.det_mul, L, U, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
    mul_one, Matrix.det_fromBlocks_zero₁₂] at hdet
  rw [← Matrix.det_reindex_self cycleFourSplitEquiv.symm, hQ, hdet,
    Matrix.det_fin_two, Matrix.det_fin_two]; simp [P, B]; ring

/-- Explicit Hashimoto characteristic polynomial on `cycleGraph 4`. -/
theorem charpoly_hashimotoMatrix_cycleGraph_four (R : Type*) [CommRing R] :
    ((cycleGraph 4).hashimotoMatrix R).charpoly = (Polynomial.X ^ 4 - 1) ^ 2 := by
  have hcard : Fintype.card (Fin 4) = Fintype.card (cycleGraph 4).edgeSet := by
    have h2 : 2 * #(cycleGraph 4).edgeFinset = 8 := by
      rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
      simp [fun i ↦ SimpleGraph.cycleGraph_degree_three_le (n := 1) (v := i)]
    rw [SimpleGraph.card_edgeSet, Fintype.card_fin]; omega
  rw [charpoly_hashimotoMatrix_eq_charpoly_bassMatrix_of_card_eq _ R hcard,
    charpoly_bassMatrix_cycleGraph_four]

/-- On `K₂ = completeGraph (Fin 2)`, the Hashimoto matrix vanishes identically. -/
theorem hashimotoMatrix_completeGraph_fin_two (R : Type*) [Ring R] :
    (completeGraph (Fin 2)).hashimotoMatrix R = 0 := by
  ext d d'; simp only [hashimotoMatrix_apply, Matrix.zero_apply]
  split_ifs with h
  · exfalso
    rcases h with ⟨h1, h2⟩
    apply h2
    refine Dart.ext _ _ (Prod.ext h1.symm ?_)
    change d'.snd = d.fst
    have hd : d.fst.val ≠ d.snd.val := Fin.val_ne_of_ne d.fst_ne_snd
    have hd' : d'.fst.val ≠ d'.snd.val := Fin.val_ne_of_ne d'.fst_ne_snd
    have h1' : d.snd.val = d'.fst.val := congrArg Fin.val h1
    exact Fin.ext (by omega)
  · rfl

/-- Explicit Hashimoto characteristic polynomial on `completeGraph (Fin 2)`. -/
theorem charpoly_hashimotoMatrix_completeGraph_fin_two (R : Type*) [CommRing R] :
    ((completeGraph (Fin 2)).hashimotoMatrix R).charpoly = Polynomial.X ^ 2 := by
  rw [hashimotoMatrix_completeGraph_fin_two, Matrix.charpoly_zero,
    SimpleGraph.dart_card_eq_twice_card_edges,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; norm_num

/-- Explicit Bass characteristic polynomial on `completeGraph (Fin 2)` (`|V| = 2 ≠ 1 = |E|`). -/
theorem charpoly_bassMatrix_completeGraph_fin_two (R : Type*) [CommRing R] :
    ((completeGraph (Fin 2)).bassMatrix R).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X ^ 2 - 1) := by
  rw [charpoly_bassMatrix_eq_det_quadratic, show (Polynomial.X : R[X]) ^ 2 •
      (1 : Matrix (Fin 2) (Fin 2) R[X]) -
      (Polynomial.X : R[X]) • ((completeGraph (Fin 2)).adjMatrix R).map Polynomial.C +
      (((completeGraph (Fin 2)).degMatrix R).map Polynomial.C - 1) =
      Matrix.of fun i j ↦ if i = j then (Polynomial.X : R[X]) ^ 2 else -Polynomial.X by
    refine Matrix.ext fun i j ↦ ?_; by_cases hij : i = j <;> simp [degMatrix, hij, map_one],
    Matrix.det_fin_two]
  simp; ring

/-- Non-vacuous spectral witness: `Complex.I ∈ spectrum ℂ B` and `spectrum ℂ B^*` on `C₄`. -/
theorem complexI_mem_spectrum_bassMatrix_cycleGraph_four :
    Complex.I ∈ spectrum ℂ ((cycleGraph 4).hashimotoMatrix ℂ) ∧
      Complex.I ∈ spectrum ℂ ((cycleGraph 4).bassMatrix ℂ) := by
  have hmem : Complex.I ∈ spectrum ℂ ((cycleGraph 4).hashimotoMatrix ℂ) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_hashimotoMatrix_cycleGraph_four]
    simp [Polynomial.IsRoot]
  exact ⟨hmem, (cycleGraph 4).mem_spectrum_bassMatrix_of_mem_spectrum_hashimotoMatrix hmem
    (fun h ↦ by have := congrArg Complex.im h; norm_num at this)
    (fun h ↦ by have := congrArg Complex.im h; norm_num at this)⟩

end Witnesses

end SimpleGraph
