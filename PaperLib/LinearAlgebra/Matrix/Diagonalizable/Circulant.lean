/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Circulant Diagonalization Theorem, Characteristic Polynomials, Power Traces, and Reality

This module formalizes Davis's Circulant Diagonalization Theorem via discrete Fourier modes and
the transposed Vandermonde (Fourier–Vandermonde) matrix, together with explicit product formulas
for determinants and characteristic polynomials of column- and row-circulant matrices, multiset
root decompositions, combinatorial and Newton power traces, full and punctured eigenvalue moment
identities, reality of eigenvalues for real symmetric circulants at roots of unity, and internal
`Fin 3` shift and symmetric checks over `ℂ`.

## Main declarations

1. **Discrete Fourier modes, Fourier–Vandermonde matrices, and circulant eigenvalues**:
   - `PaperLib.Matrix.fourierMode`: the frequency-`j` discrete Fourier mode vector
     `fun r : Fin k ↦ ω ^ ((r : ℕ) * (j : ℕ))`, with `PaperLib.Matrix.fourierMode_ne_zero` and
     the non-DC vanishing sum `PaperLib.Matrix.sum_fourierMode_eq_zero`.
   - `PaperLib.Matrix.fourierVandermonde`: the `k × k` Fourier–Vandermonde matrix
     `(Matrix.vandermonde (fun j : Fin k ↦ ω ^ (j : ℕ)))ᵀ` whose `j`-th column is
     `PaperLib.Matrix.fourierMode ω j` (`PaperLib.Matrix.col_fourierVandermonde`).
   - `PaperLib.Matrix.circulantEigenvalue`: the eigenvalue
     `∑ r : Fin k, c (-r) * ω ^ ((r : ℕ) * (j : ℕ))` of `Matrix.circulant c`, identified with
     `(Matrix.circulantPoly (fun r ↦ c (-r))).eval (ω ^ (j : ℕ))` via
     `PaperLib.Matrix.circulantEigenvalue_eq_eval_circulantPoly`.
2. **Davis's Circulant Diagonalization Theorem and Fourier mode basis**:
   - `PaperLib.Matrix.circulant_mulVec_fourierMode`,
     `PaperLib.Matrix.hasEigenvector_circulant_fourierMode`,
     `PaperLib.Matrix.circulant_mul_fourierVandermonde`: right eigenvector and intertwining
     identities whenever `ω ^ k = 1`.
   - `PaperLib.Matrix.det_fourierVandermonde`,
     `PaperLib.Matrix.det_fourierVandermonde_ne_zero`,
     `PaperLib.Matrix.isUnit_det_fourierVandermonde`,
     `PaperLib.Matrix.isUnit_fourierVandermonde`,
     `PaperLib.Matrix.inv_fourierVandermonde_mul_circulant_mul`: closed-form Vandermonde
     determinant, nonsingularity, and similarity diagonalization under `IsPrimitiveRoot ω k`.
   - `PaperLib.Matrix.linearIndependent_fourierMode`, `PaperLib.Matrix.fourierModeBasis`,
     `PaperLib.Matrix.fourierModeBasis_apply`: linear independence and module basis of `Fin k → K`
     formed by the discrete Fourier modes over a field `K`.
3. **Characteristic polynomials, spectrum, power traces, and symmetric reality**:
   - `PaperLib.Matrix.charpoly_circulant`, `PaperLib.Matrix.charpoly_rowCirculant`,
     `PaperLib.Matrix.det_circulant_eq_prod_circulantEigenvalue`,
     `PaperLib.Matrix.roots_charpoly_circulant`: linear factorizations, determinant product, and
     root multisets of characteristic polynomials of column- and row-circulant matrices.
   - `PaperLib.Matrix.trace_circulant_eq_nsmul`, `PaperLib.Matrix.trace_circulant`,
     `PaperLib.Matrix.trace_circulant_sq`, `PaperLib.Matrix.trace_circulant_sq_of_isSymm`,
     `PaperLib.Matrix.trace_circulant_pow`, `PaperLib.Matrix.sum_circulantEigenvalue`,
     `PaperLib.Matrix.sum_circulantEigenvalue_sq`,
     `PaperLib.Matrix.sum_circulantEigenvalue_sq_of_isSymm`,
     `PaperLib.Matrix.sum_circulantEigenvalue_erase_zero`,
     `PaperLib.Matrix.sum_circulantEigenvalue_sq_erase_zero`: combinatorial traces, power-trace
     formulas, and full/punctured first and second spectral moment identities.
   - `PaperLib.Matrix.circulantEigenvalue_im_eq_zero_of_isSymm` and
     `PaperLib.Matrix.circulantEigenvalue_im_eq_zero_of_isPrimitiveRoot`: vanishing imaginary part
     of complex eigenvalues for real symmetric circulant matrices.

## References

* Jacqueline Doan, Jan Minac, Lyle Muller, Tung T. Nguyen, Federico W. Pasini, *Joins of
  circulant matrices*, arXiv:2111.10059 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Polynomial

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### Discrete Fourier modes, Fourier–Vandermonde matrices, and circulant eigenvalues -/

section FourierModeDefs

/-- The discrete Fourier mode vector `r ↦ ω ^ ((r : ℕ) * (j : ℕ))` on `Fin k` of frequency
`j : Fin k` associated to a scalar `ω : R` in a monoid `R`. -/
@[expose] def fourierMode {R : Type*} [Monoid R] {k : ℕ} (ω : R) (j : Fin k) : Fin k → R :=
  fun r ↦ ω ^ ((r : ℕ) * (j : ℕ))

theorem fourierMode_def {R : Type*} [Monoid R] {k : ℕ} (ω : R) (j : Fin k) :
    fourierMode ω j = fun r : Fin k ↦ ω ^ ((r : ℕ) * (j : ℕ)) := rfl

@[simp, grind =]
theorem fourierMode_apply {R : Type*} [Monoid R] {k : ℕ} (ω : R) (j r : Fin k) :
    fourierMode ω j r = ω ^ ((r : ℕ) * (j : ℕ)) := rfl

@[simp]
theorem fourierMode_zero_right {R : Type*} [Monoid R] {k : ℕ} [NeZero k] (ω : R) :
    fourierMode ω (0 : Fin k) = fun _ ↦ 1 := by
  ext r
  simp

@[simp high]
theorem fourierMode_apply_zero {R : Type*} [Monoid R] {k : ℕ} [NeZero k] (ω : R) (j : Fin k) :
    fourierMode ω j 0 = 1 := by
  simp [fourierMode_apply]

/-- Over a nontrivial monoid with zero and `k ≠ 0`, every discrete Fourier mode vector is nonzero
because its `0`-th coordinate equals `1`. -/
theorem fourierMode_ne_zero {R : Type*} [MonoidWithZero R] [Nontrivial R] {k : ℕ} [NeZero k]
    (ω : R) (j : Fin k) :
    fourierMode ω j ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp at h0

/-- Over an integral domain `R`, if `ω` is a primitive `k`-th root of unity and `j ≠ 0`, then the
coordinates of `fourierMode ω j` sum to zero. -/
theorem sum_fourierMode_eq_zero {R : Type*} [CommRing R] [IsDomain R] {k : ℕ} [NeZero k]
    {ω : R} (hω : IsPrimitiveRoot ω k) {j : Fin k} (hj : j ≠ 0) :
    ∑ r : Fin k, fourierMode ω j r = 0 := by
  have hj_val : (j : ℕ) ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
  have hωj_ne_one : ω ^ (j : ℕ) ≠ 1 := hω.pow_ne_one_of_pos_of_lt hj_val j.isLt
  have hωj_pow : (ω ^ (j : ℕ)) ^ k = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have hsum_eq : ∑ r : Fin k, fourierMode ω j r = ∑ r ∈ Finset.range k, (ω ^ (j : ℕ)) ^ r := by
    rw [← Fin.sum_univ_eq_sum_range (fun r ↦ (ω ^ (j : ℕ)) ^ r)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [fourierMode_apply, mul_comm, pow_mul]
  rw [hsum_eq]
  have hgeom : (∑ r ∈ Finset.range k, (ω ^ (j : ℕ)) ^ r) * (ω ^ (j : ℕ) - 1) = 0 := by
    rw [geom_sum_mul, hωj_pow, sub_self]
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hωj_ne_one)

/-- The `k × k` Fourier–Vandermonde matrix associated to `ω : R`, defined as the transpose of the
Vandermonde matrix on `(1, ω, ω ^ 2, ..., ω ^ (k - 1))` so that its `j`-th column is
`fourierMode ω j`. -/
@[expose] def fourierVandermonde {R : Type*} [CommRing R] {k : ℕ} (ω : R) :
    Matrix (Fin k) (Fin k) R :=
  (_root_.Matrix.vandermonde (fun j : Fin k ↦ ω ^ (j : ℕ)))ᵀ

theorem fourierVandermonde_def {R : Type*} [CommRing R] {k : ℕ} (ω : R) :
    fourierVandermonde ω = (_root_.Matrix.vandermonde (fun j : Fin k ↦ ω ^ (j : ℕ)))ᵀ := rfl

@[simp, grind =]
theorem fourierVandermonde_apply {R : Type*} [CommRing R] {k : ℕ} (ω : R) (r j : Fin k) :
    fourierVandermonde ω r j = ω ^ ((r : ℕ) * (j : ℕ)) := by
  rw [fourierVandermonde_def, _root_.Matrix.transpose_apply, _root_.Matrix.vandermonde_apply,
    ← pow_mul, mul_comm]

/-- The `j`-th column of `fourierVandermonde ω` is `fourierMode ω j`. -/
theorem col_fourierVandermonde {R : Type*} [CommRing R] {k : ℕ} (ω : R) (j : Fin k) :
    (fun r ↦ fourierVandermonde ω r j) = fourierMode ω j := by
  ext r
  simp

/-- The `j`-th circulant eigenvalue expression `∑ r : Fin k, c (-r) * ω ^ ((r : ℕ) * (j : ℕ))`
associated to a column-circulant generator `c : Fin k → R` and scalar `ω : R`. -/
@[expose] def circulantEigenvalue {R : Type*} [Semiring R] {k : ℕ} (c : Fin k → R) (ω : R)
    (j : Fin k) : R :=
  ∑ r : Fin k, c (-r) * ω ^ ((r : ℕ) * (j : ℕ))

theorem circulantEigenvalue_def {R : Type*} [Semiring R] {k : ℕ} (c : Fin k → R) (ω : R)
    (j : Fin k) :
    circulantEigenvalue c ω j = ∑ r : Fin k, c (-r) * ω ^ ((r : ℕ) * (j : ℕ)) := rfl

/-- `circulantEigenvalue c ω j` equals the representer polynomial of the reversed vector
`r ↦ c (-r)` evaluated at `ω ^ (j : ℕ)`. -/
theorem circulantEigenvalue_eq_eval_circulantPoly {R : Type*} [Semiring R] {k : ℕ}
    (c : Fin k → R) (ω : R) (j : Fin k) :
    circulantEigenvalue c ω j = (circulantPoly (fun r ↦ c (-r))).eval (ω ^ (j : ℕ)) := by
  rw [circulantEigenvalue_def, eval_circulantPoly]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← pow_mul, mul_comm (j : ℕ) (r : ℕ)]

@[simp]
theorem circulantEigenvalue_zero {R : Type*} [Semiring R] {k : ℕ} [NeZero k] (c : Fin k → R)
    (ω : R) :
    circulantEigenvalue c ω 0 = ∑ r : Fin k, c r := by
  rw [circulantEigenvalue_def]
  simp only [Fin.val_zero, mul_zero, pow_zero, mul_one]
  exact Fintype.sum_equiv (Equiv.neg (Fin k)) _ _ fun r ↦ rfl

/-- Ring homomorphisms commute with `circulantEigenvalue`. -/
theorem map_circulantEigenvalue {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) {k : ℕ}
    (c : Fin k → R) (ω : R) (j : Fin k) :
    f (circulantEigenvalue c ω j) = circulantEigenvalue (fun r ↦ f (c r)) (f ω) j := by
  simp [circulantEigenvalue_def, map_sum]

end FourierModeDefs

/-! ### Davis's Circulant Diagonalization Theorem and Fourier mode basis -/

section CirculantDiagonalization

private lemma rowCirculant_neg_eq_circulant {R : Type*} {k : ℕ} (c : Fin k → R) :
    rowCirculant (fun r ↦ c (-r)) = Matrix.circulant c := by
  have htr : Matrix.circulant (fun r ↦ c (-r)) = (Matrix.circulant c)ᵀ :=
    (Matrix.Fin.transpose_circulant c).symm
  calc rowCirculant (fun r ↦ c (-r))
      = (rowCirculant (fun r ↦ c (-r)))ᵀᵀ := (transpose_transpose _).symm
    _ = (Matrix.circulant (fun r ↦ c (-r)))ᵀ := by rw [transpose_rowCirculant]
    _ = (Matrix.circulant c)ᵀᵀ := by rw [htr]
    _ = Matrix.circulant c := transpose_transpose _

/-- **Circulant Fourier-mode action**: over any commutative ring `R`, if `ω ^ k = 1`, then
`Matrix.circulant c` acts on `fourierMode ω j` by scalar multiplication with
`circulantEigenvalue c ω j`. -/
theorem circulant_mulVec_fourierMode {R : Type*} [CommRing R] {k : ℕ} (c : Fin k → R) {ω : R}
    (hω : ω ^ k = 1) (j : Fin k) :
    Matrix.circulant c *ᵥ fourierMode ω j = circulantEigenvalue c ω j • fourierMode ω j := by
  have hpow : (ω ^ (j : ℕ)) ^ k = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]
  have hmode : (fun r : Fin k ↦ (ω ^ (j : ℕ)) ^ (r : ℕ)) = fourierMode ω j := by
    ext r
    rw [fourierMode_apply, ← pow_mul, mul_comm]
  have hrow := rowCirculant_mulVec_pow hpow (fun r ↦ c (-r))
  rwa [rowCirculant_neg_eq_circulant, hmode, ← circulantEigenvalue_eq_eval_circulantPoly] at hrow

/-- Over any nontrivial commutative ring `R` and `k ≠ 0`, if `ω ^ k = 1`, then `fourierMode ω j`
is a genuine eigenvector of `(Matrix.circulant c).mulVecLin` with eigenvalue
`circulantEigenvalue c ω j`. -/
theorem hasEigenvector_circulant_fourierMode {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ}
    [NeZero k] (c : Fin k → R) {ω : R} (hω : ω ^ k = 1) (j : Fin k) :
    Module.End.HasEigenvector (Matrix.circulant c).mulVecLin
      (circulantEigenvalue c ω j) (fourierMode ω j) := by
  refine Module.End.hasEigenvector_iff.mpr ⟨?_, fourierMode_ne_zero ω j⟩
  rw [Module.End.mem_genEigenspace_one, Matrix.mulVecLin_apply]
  exact circulant_mulVec_fourierMode c hω j

/-- **Matrix intertwining identity for circulants**: over any commutative ring `R`, if
`ω ^ k = 1`, then `Matrix.circulant c * fourierVandermonde ω` equals
`fourierVandermonde ω * Matrix.diagonal (circulantEigenvalue c ω)`. -/
theorem circulant_mul_fourierVandermonde {R : Type*} [CommRing R] {k : ℕ} (c : Fin k → R) {ω : R}
    (hω : ω ^ k = 1) :
    Matrix.circulant c * fourierVandermonde ω =
      fourierVandermonde ω * Matrix.diagonal (circulantEigenvalue c ω) := by
  ext r j
  have heig := congrFun (circulant_mulVec_fourierMode c hω j) r
  simp only [mulVec, dotProduct, fourierMode_apply, Pi.smul_apply, smul_eq_mul] at heig
  rw [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, fourierVandermonde_apply]
  rw [heig, mul_comm]

/-- Over any commutative ring `R`, the determinant of `fourierVandermonde ω` equals the
Vandermonde product `∏ r : Fin k, ∏ s ∈ Finset.Ioi r, (ω ^ (s : ℕ) - ω ^ (r : ℕ))`. -/
theorem det_fourierVandermonde {R : Type*} [CommRing R] {k : ℕ} (ω : R) :
    (fourierVandermonde (k := k) ω).det =
      ∏ r : Fin k, ∏ s ∈ Finset.Ioi r, (ω ^ (s : ℕ) - ω ^ (r : ℕ)) := by
  rw [fourierVandermonde_def, Matrix.det_transpose, Matrix.det_vandermonde]

/-- Over an integral domain `R`, if `ω` is a primitive `k`-th root of unity, then the
Fourier–Vandermonde matrix `fourierVandermonde ω` has nonzero determinant. -/
theorem det_fourierVandermonde_ne_zero {R : Type*} [CommRing R] [IsDomain R] {k : ℕ} {ω : R}
    (hω : IsPrimitiveRoot ω k) :
    (fourierVandermonde (k := k) ω).det ≠ 0 := by
  rw [fourierVandermonde_def, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
  intro i j hij
  exact Fin.ext (hω.pow_inj i.isLt j.isLt hij)

/-- Over a field `K`, if `ω` is a primitive `k`-th root of unity, then `(fourierVandermonde ω).det`
is a unit. -/
theorem isUnit_det_fourierVandermonde {K : Type*} [Field K] {k : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω k) :
    IsUnit (fourierVandermonde (k := k) ω).det :=
  (det_fourierVandermonde_ne_zero hω).isUnit

/-- Over a field `K`, if `ω` is a primitive `k`-th root of unity, then `fourierVandermonde ω` is
an invertible matrix. -/
theorem isUnit_fourierVandermonde {K : Type*} [Field K] {k : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω k) :
    IsUnit (fourierVandermonde (k := k) ω) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_fourierVandermonde hω)

/-- **Circulant Diagonalization Theorem (Davis)**: over any field `K` containing a primitive
`k`-th root of unity `ω`, conjugating `Matrix.circulant c` by `fourierVandermonde ω` yields the
diagonal matrix of circulant eigenvalues `Matrix.diagonal (circulantEigenvalue c ω)`. -/
theorem inv_fourierVandermonde_mul_circulant_mul {K : Type*} [Field K] {k : ℕ} (c : Fin k → K)
    {ω : K} (hω : IsPrimitiveRoot ω k) :
    (fourierVandermonde ω)⁻¹ * Matrix.circulant c * fourierVandermonde ω =
      Matrix.diagonal (circulantEigenvalue c ω) := by
  rw [Matrix.mul_assoc, circulant_mul_fourierVandermonde c hω.pow_eq_one, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_det_fourierVandermonde hω), Matrix.one_mul]

private lemma fourierVandermonde_mulVec_eq_sum_fourierMode {R : Type*} [CommRing R] {k : ℕ}
    (ω : R) (a : Fin k → R) :
    fourierVandermonde ω *ᵥ a = ∑ j : Fin k, a j • fourierMode ω j := by
  ext r
  simp only [mulVec, dotProduct, fourierVandermonde_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, fourierMode_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Over a field `K`, if `ω` is a primitive `k`-th root of unity, then the family of discrete
Fourier modes `fourierMode ω : Fin k → (Fin k → K)` is linearly independent. -/
theorem linearIndependent_fourierMode {K : Type*} [Field K] {k : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω k) :
    LinearIndependent K (fourierMode (k := k) ω) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hmul : fourierVandermonde ω *ᵥ a = 0 := by
    rw [fourierVandermonde_mulVec_eq_sum_fourierMode, ha]
  have ha0 : a = 0 := by
    calc a = 1 *ᵥ a := (one_mulVec a).symm
      _ = ((fourierVandermonde ω)⁻¹ * fourierVandermonde ω) *ᵥ a := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_det_fourierVandermonde hω)]
      _ = (fourierVandermonde ω)⁻¹ *ᵥ (fourierVandermonde ω *ᵥ a) :=
          (mulVec_mulVec a _ _).symm
      _ = 0 := by rw [hmul, mulVec_zero]
  intro j
  simp [ha0]

/-- The `K`-basis of `Fin k → K` consisting of the discrete Fourier modes `fourierMode ω j` for a
primitive `k`-th root of unity `ω` in a field `K`. -/
noncomputable def fourierModeBasis {K : Type*} [Field K] {k : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω k) :
    Module.Basis (Fin k) K (Fin k → K) :=
  Module.Basis.mk (linearIndependent_fourierMode hω) fun v _ ↦ by
    let a : Fin k → K := (fourierVandermonde ω)⁻¹ *ᵥ v
    have hv : v = ∑ j : Fin k, a j • fourierMode ω j := by
      calc v = 1 *ᵥ v := (one_mulVec v).symm
        _ = (fourierVandermonde ω * (fourierVandermonde ω)⁻¹) *ᵥ v := by
            rw [Matrix.mul_nonsing_inv _ (isUnit_det_fourierVandermonde hω)]
        _ = fourierVandermonde ω *ᵥ a := (mulVec_mulVec v _ _).symm
        _ = ∑ j : Fin k, a j • fourierMode ω j :=
            fourierVandermonde_mulVec_eq_sum_fourierMode ω a
    rw [hv]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

@[simp]
theorem fourierModeBasis_apply {K : Type*} [Field K] {k : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω k) (j : Fin k) :
    fourierModeBasis hω j = fourierMode ω j :=
  Module.Basis.mk_apply _ _ j

end CirculantDiagonalization

/-! ### Characteristic polynomials, spectrum, power traces, and symmetric reality -/

section CharpolyTraceReality

/-- Over a field `K` containing a primitive `k`-th root of unity `ω`, the characteristic
polynomial of `Matrix.circulant c` splits completely as
`∏ j : Fin k, (X - C (circulantEigenvalue c ω j))`. -/
theorem charpoly_circulant {K : Type*} [Field K] {k : ℕ} (c : Fin k → K) {ω : K}
    (hω : IsPrimitiveRoot ω k) :
    (Matrix.circulant c).charpoly =
      ∏ j : Fin k, (Polynomial.X - Polynomial.C (circulantEigenvalue c ω j)) := by
  rw [charpoly_eq_of_mul_eq_mul (det_fourierVandermonde_ne_zero hω)
    (circulant_mul_fourierVandermonde c hω.pow_eq_one), charpoly_diagonal]

/-- Over a field `K` containing a primitive `k`-th root of unity `ω`, the characteristic
polynomial of `Matrix.rowCirculant a` splits completely as
`∏ j : Fin k, (X - C ((circulantPoly a).eval (ω ^ (j : ℕ))))`. -/
theorem charpoly_rowCirculant {K : Type*} [Field K] {k : ℕ} (a : Fin k → K) {ω : K}
    (hω : IsPrimitiveRoot ω k) :
    (rowCirculant a).charpoly =
      ∏ j : Fin k, (Polynomial.X - Polynomial.C ((circulantPoly a).eval (ω ^ (j : ℕ)))) := by
  rw [rowCirculant_eq_circulant_neg, charpoly_circulant _ hω]
  cases k with
  | zero => simp
  | succ m =>
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hneg : (fun r : Fin (m + 1) ↦ a (- -r)) = a := by
      ext r
      exact congrArg a (neg_neg r)
    rw [circulantEigenvalue_eq_eval_circulantPoly, hneg]

/-- Over an integral domain `R` containing a primitive `k`-th root of unity `ω`, the determinant
of `Matrix.circulant c` equals the product of its Fourier eigenvalues
`∏ j : Fin k, circulantEigenvalue c ω j`. -/
theorem det_circulant_eq_prod_circulantEigenvalue {R : Type*} [CommRing R] [IsDomain R] {k : ℕ}
    (c : Fin k → R) {ω : R} (hω : IsPrimitiveRoot ω k) :
    (Matrix.circulant c).det = ∏ j : Fin k, circulantEigenvalue c ω j := by
  rw [← rowCirculant_neg_eq_circulant c, det_rowCirculant_eq_prod_eval hω]
  exact Finset.prod_congr rfl fun j _ ↦ (circulantEigenvalue_eq_eval_circulantPoly c ω j).symm

/-- Over a field `K` containing a primitive `k`-th root of unity `ω`, the root multiset of
`(Matrix.circulant c).charpoly` is the multiset image of `Finset.univ` under
`circulantEigenvalue c ω`. -/
theorem roots_charpoly_circulant {K : Type*} [Field K] {k : ℕ} (c : Fin k → K) {ω : K}
    (hω : IsPrimitiveRoot ω k) :
    (Matrix.circulant c).charpoly.roots = Finset.univ.val.map (circulantEigenvalue c ω) := by
  rw [charpoly_circulant c hω]
  change (Multiset.map ((fun x : K ↦ Polynomial.X - Polynomial.C x) ∘ circulantEigenvalue c ω)
      Finset.univ.val).prod.roots = _
  rw [← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]

/-- Over any additive commutative monoid `R` with `k ≠ 0`, the trace of `Matrix.circulant c`
equals `k • c 0`. -/
theorem trace_circulant_eq_nsmul {R : Type*} [AddCommMonoid R] {k : ℕ} [NeZero k]
    (c : Fin k → R) :
    (Matrix.circulant c).trace = k • c 0 := by
  simp [Matrix.trace]

/-- Over any semiring `R` with `k ≠ 0`, the trace of `Matrix.circulant c` equals `(k : R) * c 0`. -/
theorem trace_circulant {R : Type*} [Semiring R] {k : ℕ} [NeZero k] (c : Fin k → R) :
    (Matrix.circulant c).trace = (k : R) * c 0 := by
  rw [trace_circulant_eq_nsmul, nsmul_eq_mul]

/-- Over any semiring `R`, the trace of `(Matrix.circulant c) ^ 2` equals
`(k : R) * ∑ r : Fin k, c r * c (-r)`. -/
theorem trace_circulant_sq {R : Type*} [Semiring R] {k : ℕ} (c : Fin k → R) :
    ((Matrix.circulant c) ^ 2).trace = (k : R) * ∑ r : Fin k, c r * c (-r) := by
  cases k with
  | zero => simp [Matrix.trace]
  | succ m =>
    have hdiag : ∀ i : Fin (m + 1),
        ((Matrix.circulant c) ^ 2) i i = ∑ r : Fin (m + 1), c r * c (-r) := by
      intro i
      rw [sq, Matrix.mul_apply]
      refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun s ↦ ?_
      simp only [Matrix.circulant_apply, Equiv.subLeft_apply]
      rw [← neg_sub i s]
    simp [Matrix.trace, Matrix.diag_apply, hdiag, nsmul_eq_mul]

/-- If `Matrix.circulant c` is symmetric, then `((Matrix.circulant c) ^ 2).trace` equals
`(k : R) * ∑ r : Fin k, c r ^ 2`. -/
theorem trace_circulant_sq_of_isSymm {R : Type*} [Semiring R] {k : ℕ} {c : Fin k → R}
    (hc : (Matrix.circulant c).IsSymm) :
    ((Matrix.circulant c) ^ 2).trace = (k : R) * ∑ r : Fin k, c r ^ 2 := by
  rw [trace_circulant_sq]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.Fin.circulant_isSymm_apply hc r, sq]

private lemma inv_fourierVandermonde_mul_circulant_pow_mul {K : Type*} [Field K] {k : ℕ}
    (c : Fin k → K) {ω : K} (hω : IsPrimitiveRoot ω k) (p : ℕ) :
    (fourierVandermonde ω)⁻¹ * (Matrix.circulant c) ^ p * fourierVandermonde ω =
      (Matrix.diagonal (circulantEigenvalue c ω)) ^ p := by
  induction p with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ (isUnit_det_fourierVandermonde hω)]
  | succ p ih =>
    have hVV : fourierVandermonde ω * (fourierVandermonde ω)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_det_fourierVandermonde hω)
    calc (fourierVandermonde ω)⁻¹ * (Matrix.circulant c) ^ (p + 1) * fourierVandermonde ω
        = (fourierVandermonde ω)⁻¹ * ((Matrix.circulant c) ^ p * 1 * Matrix.circulant c) *
            fourierVandermonde ω := by rw [pow_succ, Matrix.mul_one]
      _ = ((fourierVandermonde ω)⁻¹ * (Matrix.circulant c) ^ p * fourierVandermonde ω) *
            ((fourierVandermonde ω)⁻¹ * Matrix.circulant c * fourierVandermonde ω) := by
            rw [← hVV]
            simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (circulantEigenvalue c ω)) ^ p *
            Matrix.diagonal (circulantEigenvalue c ω) := by
            rw [ih, inv_fourierVandermonde_mul_circulant_mul c hω]
      _ = (Matrix.diagonal (circulantEigenvalue c ω)) ^ (p + 1) := (pow_succ _ _).symm

/-- **Power-trace formula for circulant matrices**: over a field `K` containing a primitive `k`-th
root of unity `ω`, the trace of `(Matrix.circulant c) ^ p` equals the `p`-th power sum of the
circulant eigenvalues `∑ j : Fin k, (circulantEigenvalue c ω j) ^ p`. -/
theorem trace_circulant_pow {K : Type*} [Field K] {k : ℕ} (c : Fin k → K) {ω : K}
    (hω : IsPrimitiveRoot ω k) (p : ℕ) :
    ((Matrix.circulant c) ^ p).trace = ∑ j : Fin k, (circulantEigenvalue c ω j) ^ p := by
  have hconj := congrArg Matrix.trace (inv_fourierVandermonde_mul_circulant_pow_mul c hω p)
  have hlhs :
      ((fourierVandermonde ω)⁻¹ * (Matrix.circulant c) ^ p * fourierVandermonde ω).trace =
        ((Matrix.circulant c) ^ p).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_det_fourierVandermonde hω), Matrix.one_mul]
  rw [hlhs, Matrix.diagonal_pow, Matrix.trace_diagonal] at hconj
  exact hconj

/-- Over a field `K` with `k ≠ 0` and a primitive `k`-th root of unity `ω`, the sum of all
circulant eigenvalues equals `(k : K) * c 0`. -/
theorem sum_circulantEigenvalue {K : Type*} [Field K] {k : ℕ} [NeZero k] (c : Fin k → K)
    {ω : K} (hω : IsPrimitiveRoot ω k) :
    ∑ j : Fin k, circulantEigenvalue c ω j = (k : K) * c 0 := by
  have h1 := (trace_circulant_pow c hω 1).symm
  simpa only [pow_one, trace_circulant] using h1

/-- Over a field `K` containing a primitive `k`-th root of unity `ω`, the sum of squares of all
circulant eigenvalues equals `(k : K) * ∑ r : Fin k, c r * c (-r)`. -/
theorem sum_circulantEigenvalue_sq {K : Type*} [Field K] {k : ℕ} (c : Fin k → K) {ω : K}
    (hω : IsPrimitiveRoot ω k) :
    ∑ j : Fin k, (circulantEigenvalue c ω j) ^ 2 =
      (k : K) * ∑ r : Fin k, c r * c (-r) := by
  rw [← trace_circulant_pow c hω 2, trace_circulant_sq]

/-- Over a field `K` containing a primitive `k`-th root of unity `ω`, if `Matrix.circulant c` is
symmetric, then the sum of squares of its circulant eigenvalues equals
`(k : K) * ∑ r : Fin k, c r ^ 2`. -/
theorem sum_circulantEigenvalue_sq_of_isSymm {K : Type*} [Field K] {k : ℕ} {c : Fin k → K}
    (hc : (Matrix.circulant c).IsSymm) {ω : K} (hω : IsPrimitiveRoot ω k) :
    ∑ j : Fin k, (circulantEigenvalue c ω j) ^ 2 =
      (k : K) * ∑ r : Fin k, c r ^ 2 := by
  rw [← trace_circulant_pow c hω 2, trace_circulant_sq_of_isSymm hc]

/-- Over a field `K` with `k ≠ 0` and a primitive `k`-th root of unity `ω`, the sum of the
non-DC circulant eigenvalues (`j ≠ 0`) equals `(Matrix.circulant c).trace - ∑ r : Fin k, c r`. -/
theorem sum_circulantEigenvalue_erase_zero {K : Type*} [Field K] {k : ℕ} [NeZero k]
    (c : Fin k → K) {ω : K} (hω : IsPrimitiveRoot ω k) :
    ∑ j ∈ Finset.univ.erase 0, circulantEigenvalue c ω j =
      (Matrix.circulant c).trace - ∑ r : Fin k, c r := by
  have hadd := Finset.add_sum_erase Finset.univ (circulantEigenvalue c ω)
    (Finset.mem_univ (0 : Fin k))
  have htr : ∑ j : Fin k, circulantEigenvalue c ω j = (Matrix.circulant c).trace := by
    simpa only [pow_one] using (trace_circulant_pow c hω 1).symm
  rw [circulantEigenvalue_zero, htr] at hadd
  exact eq_sub_of_add_eq' hadd

/-- Over a field `K` with `k ≠ 0` and a primitive `k`-th root of unity `ω`, the sum of squares of
the non-DC circulant eigenvalues (`j ≠ 0`) equals
`((Matrix.circulant c) ^ 2).trace - (∑ r : Fin k, c r) ^ 2`. -/
theorem sum_circulantEigenvalue_sq_erase_zero {K : Type*} [Field K] {k : ℕ} [NeZero k]
    (c : Fin k → K) {ω : K} (hω : IsPrimitiveRoot ω k) :
    ∑ j ∈ Finset.univ.erase 0, (circulantEigenvalue c ω j) ^ 2 =
      ((Matrix.circulant c) ^ 2).trace - (∑ r : Fin k, c r) ^ 2 := by
  have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ (circulantEigenvalue c ω j) ^ 2)
    (Finset.mem_univ (0 : Fin k))
  rw [circulantEigenvalue_zero, ← trace_circulant_pow c hω 2] at hadd
  exact eq_sub_of_add_eq' hadd

/-- **Real spectrum of real symmetric circulants at roots of unity**: if `c : Fin k → ℝ` defines
a symmetric circulant matrix `(Matrix.circulant c).IsSymm` and `ω : ℂ` satisfies `ω ^ k = 1`, then
every complex circulant eigenvalue `circulantEigenvalue (fun r ↦ (c r : ℂ)) ω j` has zero
imaginary part. -/
theorem circulantEigenvalue_im_eq_zero_of_isSymm {k : ℕ} (c : Fin k → ℝ)
    (hc : (Matrix.circulant c).IsSymm) {ω : ℂ} (hω : ω ^ k = 1) (j : Fin k) :
    (circulantEigenvalue (fun r ↦ (c r : ℂ)) ω j).im = 0 := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ m =>
    have hnorm : ‖ω‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg ω) (Nat.succ_ne_zero m)).mp
        (by rw [← norm_pow, hω, norm_one])
    rw [← Complex.conj_eq_iff_im]
    have hω_ne : ω ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
    have hconj_mul : ω * starRingEnd ℂ ω = 1 := by
      rw [Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
    have hconj_pow : ∀ r : Fin (m + 1),
        (starRingEnd ℂ ω) ^ ((r : ℕ) * (j : ℕ)) =
          ω ^ (((-r : Fin (m + 1)) : ℕ) * (j : ℕ)) := by
      intro r
      have hmod : ((r : ℕ) + ((-r : Fin (m + 1)) : ℕ)) % (m + 1) = 0 := by
        have hzero : ((r + (-r) : Fin (m + 1)) : ℕ) = 0 := by simp
        rwa [Fin.val_add] at hzero
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
      have hprod_pow :
          ω ^ ((r : ℕ) * (j : ℕ)) * ω ^ (((-r : Fin (m + 1)) : ℕ) * (j : ℕ)) = 1 := by
        rw [← pow_add, ← Nat.add_mul, hq, mul_assoc, pow_mul, hω, one_pow]
      have hprod_conj :
          ω ^ ((r : ℕ) * (j : ℕ)) * (starRingEnd ℂ ω) ^ ((r : ℕ) * (j : ℕ)) = 1 := by
        rw [← mul_pow, hconj_mul, one_pow]
      exact mul_left_cancel₀ (pow_ne_zero _ hω_ne) (hprod_conj.trans hprod_pow.symm)
    rw [circulantEigenvalue_def, map_sum]
    simp only [map_mul, Complex.conj_ofReal, map_pow, hconj_pow]
    refine Fintype.sum_equiv (Equiv.neg (Fin (m + 1))) _ _ fun r ↦ ?_
    simp only [Equiv.neg_apply]
    have hcr : c (-r) = c (- -r) := by
      rw [neg_neg, Matrix.Fin.circulant_isSymm_apply hc r]
    rw [hcr]

/-- If `c : Fin k → ℝ` defines a symmetric circulant matrix and `ω : ℂ` is a primitive `k`-th root
of unity, then every eigenvalue `circulantEigenvalue (fun r ↦ (c r : ℂ)) ω j` has zero imaginary
part. -/
theorem circulantEigenvalue_im_eq_zero_of_isPrimitiveRoot {k : ℕ} (c : Fin k → ℝ)
    (hc : (Matrix.circulant c).IsSymm) {ω : ℂ} (hω : IsPrimitiveRoot ω k) (j : Fin k) :
    (circulantEigenvalue (fun r ↦ (c r : ℂ)) ω j).im = 0 :=
  circulantEigenvalue_im_eq_zero_of_isSymm c hc hω.pow_eq_one j

end CharpolyTraceReality

/-! ### Concrete `Fin 3` cyclic shift and symmetric circulant witnesses over `ℂ` -/

section Witnesses

/-- Concrete `Fin 3` cyclic shift circulant witness over `ℂ`: for the primitive cube root of unity
`ω = exp (2 * π * I / 3)` (`Complex.isPrimitiveRoot_exp 3 (by decide)`) and cyclic shift generator
`c = ![0, 1, 0]`, `Matrix.circulant c` is non-diagonal with Fourier eigenvalues `![1, ω ^ 2, ω]`,
the Fourier–Vandermonde similarity diagonalizes it to `diagonal ![1, ω ^ 2, ω]`, its characteristic
polynomial is `X ^ 3 - 1`, its row sum is `1`, its first and second power traces vanish (strictly
differing from the row sum and its square), and the trace of its cube is `3`. -/
private theorem circulant_fin3_shift_witness :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    let c : Fin 3 → ℂ := ![0, 1, 0]
    IsPrimitiveRoot ω 3 ∧
      ¬(Matrix.circulant c).IsDiag ∧
      circulantEigenvalue c ω = ![1, ω ^ 2, ω] ∧
      (fourierVandermonde ω)⁻¹ * Matrix.circulant c * fourierVandermonde ω =
        Matrix.diagonal ![1, ω ^ 2, ω] ∧
      (Matrix.circulant c).charpoly = Polynomial.X ^ 3 - 1 ∧
      ∑ r : Fin 3, c r = 1 ∧
      (Matrix.circulant c).trace = 0 ∧
      (Matrix.circulant c).trace ≠ ∑ r : Fin 3, c r ∧
      ((Matrix.circulant c) ^ 2).trace = 0 ∧
      ((Matrix.circulant c) ^ 2).trace ≠ (∑ r : Fin 3, c r) ^ 2 ∧
      ((Matrix.circulant c) ^ 3).trace = 3 := by
  intro ω c
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hgeom : 1 + ω + ω ^ 2 = 0 := by
    have hg := hω.geom_sum_eq_zero (by decide : 1 < 3)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      at hg
    exact hg
  have hndiag : ¬(Matrix.circulant c).IsDiag := by
    intro hd
    have h10 : Matrix.circulant c 1 0 = 0 := hd (by decide)
    simp [c] at h10
  have heig : circulantEigenvalue c ω = ![1, ω ^ 2, ω] := by
    ext j
    fin_cases j
    · simp [c, Fin.sum_univ_three]
    · simp [circulantEigenvalue_def, c, Fin.sum_univ_three]
    · simp only [circulantEigenvalue_def, Fin.sum_univ_three]
      change c (-0) * ω ^ (0 * 2) + c (-1) * ω ^ (1 * 2) + c (-2) * ω ^ (2 * 2) = ω
      have hc0 : c (-0) = 0 := rfl
      have hc1 : c (-1) = 0 := rfl
      have hc2 : c (-2) = 1 := rfl
      rw [hc0, hc1, hc2, zero_mul, zero_mul, one_mul, zero_add, zero_add,
        show (2 : ℕ) * 2 = 3 + 1 by rfl, pow_add, hω3, one_mul, pow_one]
  have hdiag :
      (fourierVandermonde ω)⁻¹ * Matrix.circulant c * fourierVandermonde ω =
        Matrix.diagonal ![1, ω ^ 2, ω] := by
    rw [inv_fourierVandermonde_mul_circulant_mul c hω, heig]
  have hchar : (Matrix.circulant c).charpoly = Polynomial.X ^ 3 - 1 := by
    rw [charpoly_circulant c hω, heig, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsum1 : (1 + ω ^ 2 + ω : ℂ) = 0 := by linear_combination hgeom
    have hsum2 : (ω ^ 2 + ω + ω ^ 3 : ℂ) = 0 := by linear_combination hgeom + hω3
    calc (Polynomial.X - Polynomial.C (1 : ℂ)) * (Polynomial.X - Polynomial.C (ω ^ 2)) *
            (Polynomial.X - Polynomial.C ω)
        = Polynomial.X ^ 3 - Polynomial.C (1 + ω ^ 2 + ω) * Polynomial.X ^ 2 +
            Polynomial.C (ω ^ 2 + ω + ω ^ 3) * Polynomial.X - Polynomial.C (ω ^ 3) := by
            simp only [map_add, map_one, map_pow]
            ring
      _ = Polynomial.X ^ 3 - 1 := by
            rw [hsum1, hsum2, hω3, map_zero, map_one]
            ring
  have hsum : ∑ r : Fin 3, c r = 1 := by
    simp [c, Fin.sum_univ_three]
  have htr1 : (Matrix.circulant c).trace = 0 := by
    simp [trace_circulant, c]
  have htr1_ne : (Matrix.circulant c).trace ≠ ∑ r : Fin 3, c r := by
    rw [htr1, hsum]
    exact zero_ne_one
  have htr2 : ((Matrix.circulant c) ^ 2).trace = 0 := by
    rw [trace_circulant_sq, Fin.sum_univ_three]
    change (3 : ℂ) * (c 0 * c (-0) + c 1 * c (-1) + c 2 * c (-2)) = 0
    have hc0 : c 0 = 0 := rfl
    have hc1m : c (-1) = 0 := rfl
    have hc2 : c 2 = 0 := rfl
    rw [hc0, hc1m, hc2]
    ring
  have htr2_ne : ((Matrix.circulant c) ^ 2).trace ≠ (∑ r : Fin 3, c r) ^ 2 := by
    rw [htr2, hsum, one_pow]
    exact zero_ne_one
  have htr3 : ((Matrix.circulant c) ^ 3).trace = 3 := by
    rw [trace_circulant_pow c hω 3, heig, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hω6 : (ω ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω3, one_pow]
    rw [one_pow, hω6, hω3]
    norm_num
  exact ⟨hω, hndiag, heig, hdiag, hchar, hsum, htr1, htr1_ne, htr2, htr2_ne, htr3⟩

/-- Concrete `Fin 3` real symmetric circulant witness over `ℂ`: for the complete-graph `K_3`
generator `c = ![0, 1, 1] : Fin 3 → ℝ` and `ω = exp (2 * π * I / 3)`, `Matrix.circulant c` is
symmetric and all three complex eigenvalues `(2, -1, -1)` have zero imaginary part. -/
private theorem circulant_fin3_symm_witness :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    let c : Fin 3 → ℝ := ![0, 1, 1]
    (Matrix.circulant c).IsSymm ∧
      circulantEigenvalue (fun r ↦ (c r : ℂ)) ω = ![2, -1, -1] ∧
      ∀ j : Fin 3, (circulantEigenvalue (fun r ↦ (c r : ℂ)) ω j).im = 0 := by
  intro ω c
  have hω : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  have hω3 : ω ^ 3 = 1 := hω.pow_eq_one
  have hgeom : 1 + ω + ω ^ 2 = 0 := by
    have hg := hω.geom_sum_eq_zero (by decide : 1 < 3)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      at hg
    exact hg
  have hsymm : (Matrix.circulant c).IsSymm := by
    rw [Matrix.Fin.circulant_isSymm_iff]
    intro i
    fin_cases i <;> rfl
  have heig : circulantEigenvalue (fun r ↦ (c r : ℂ)) ω = ![2, -1, -1] := by
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, circulantEigenvalue_zero, Fin.sum_univ_three, c]
      norm_num
    · simp only [Fin.mk_one, circulantEigenvalue_def, Fin.sum_univ_three]
      change (c (-0) : ℂ) * ω ^ (0 * 1) + (c (-1) : ℂ) * ω ^ (1 * 1) +
        (c (-2) : ℂ) * ω ^ (2 * 1) = -1
      have hc0 : c (-0) = 0 := rfl
      have hc1 : c (-1) = 1 := rfl
      have hc2 : c (-2) = 1 := rfl
      rw [hc0, hc1, hc2]
      push_cast
      linear_combination hgeom
    · simp only [Fin.reduceFinMk, circulantEigenvalue_def, Fin.sum_univ_three]
      change (c (-0) : ℂ) * ω ^ (0 * 2) + (c (-1) : ℂ) * ω ^ (1 * 2) +
        (c (-2) : ℂ) * ω ^ (2 * 2) = -1
      have hc0 : c (-0) = 0 := rfl
      have hc1 : c (-1) = 1 := rfl
      have hc2 : c (-2) = 1 := rfl
      rw [hc0, hc1, hc2, show (2 : ℕ) * 2 = 3 + 1 by rfl, pow_add, hω3]
      push_cast
      linear_combination hgeom
  exact ⟨hsymm, heig, circulantEigenvalue_im_eq_zero_of_isPrimitiveRoot c hsymm hω⟩

end Witnesses

end PaperLib.Matrix
