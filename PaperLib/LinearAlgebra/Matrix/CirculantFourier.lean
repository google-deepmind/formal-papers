/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.LinearAlgebra.Matrix.TwistedCirculant
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Unitary DFT Diagonalization, Matrix Exponentials, and Hurwitz Stability of Circulant Matrices

This module extends the complex unitary discrete Fourier transform (DFT) spectral calculus of
`PaperLib.LinearAlgebra.Matrix.CirculantDFT` (`Matrix.dftCirculantEigenvalue`, `Matrix.dftMatrix`,
`Matrix.rowCirculant`) and `PaperLib.LinearAlgebra.Matrix.TwistedCirculant` (`Matrix.posDFTMatrix`)
with positive-phase Fourier symbols, powers, characteristic polynomial factorization, trace and
Hurwitz stability (`Matrix.IsHurwitzStable` from `PaperLib.Analysis.ODE.Observability`), and
concrete `Fin 3` witnesses.

## Main declarations

1. **Discrete Fourier eigenvalues and Fourier mode eigenvectors**:
   - `Matrix.CirculantFourier.circulantEigval`, `Matrix.CirculantFourier.circulantPosEigval`:
     negative-phase (alias of `Matrix.dftCirculantEigenvalue`) and positive-phase discrete Fourier
     eigenvalue symbols of `a : Fin N → ℂ`, with linearity, representer-polynomial evaluation, and
     cyclic reflection identities
     `Matrix.CirculantFourier.circulantPosEigval_eq_circulantEigval_neg` and
     `Matrix.CirculantFourier.circulantEigval_comp_neg`.
   - `Matrix.CirculantFourier.circulantEigvec`, `Matrix.CirculantFourier.circulantPosEigvec`:
     normalized Fourier mode column vectors of `Matrix.dftMatrix` and `Matrix.posDFTMatrix`, with
     nonvanishing lemmas `Matrix.CirculantFourier.circulantEigvec_ne_zero` and
     `Matrix.CirculantFourier.circulantPosEigvec_ne_zero`.
2. **Fourier eigenvector identities and unitary circulant diagonalization**:
   - `Matrix.CirculantFourier.rowCirculant_mulVec_circulantEigvec`,
     `Matrix.CirculantFourier.rowCirculant_mulVec_circulantPosEigvec`,
     `Matrix.CirculantFourier.circulant_mulVec_circulantEigvec`.
   - `Matrix.CirculantFourier.dftMatrix_mul_conjTranspose_self`,
     `Matrix.CirculantFourier.isUnit_dftMatrix`, `Matrix.CirculantFourier.inv_dftMatrix`,
     `Matrix.CirculantFourier.rowCirculant_mul_dftMatrix`,
     `Matrix.CirculantFourier.rowCirculant_eq_dftMatrix_mul_diagonal_mul_conjTranspose`,
     `Matrix.CirculantFourier.dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix`,
     `Matrix.CirculantFourier.circulant_eq_dftMatrix_mul_diagonal_mul_conjTranspose`.
3. **Powers, matrix exponentials, characteristic polynomial, and Hurwitz stability**:
   - `Matrix.CirculantFourier.rowCirculant_pow_eq_dftMatrix`,
     `Matrix.CirculantFourier.exp_smul_rowCirculant`,
     `Matrix.CirculantFourier.exp_smul_rowCirculant_mulVec_circulantEigvec`.
   - `Matrix.CirculantFourier.charpoly_rowCirculant_eq_prod_sub`,
     `Matrix.CirculantFourier.isRoot_charpoly_rowCirculant_iff`,
     `Matrix.CirculantFourier.det_rowCirculant_eq_prod_circulantEigval`,
     `Matrix.CirculantFourier.trace_rowCirculant_eq_sum_circulantEigval`,
     `Matrix.CirculantFourier.isHurwitzStable_rowCirculant_iff`.
4. **Real and even-symmetric real circulant specialization**:
   - `Matrix.CirculantFourier.star_circulantEigval_real`,
     `Matrix.CirculantFourier.circulantEigval_real_re_eq_sum_cos`,
     `Matrix.CirculantFourier.circulantEigval_real_im_eq_neg_sum_sin`.
   - `Matrix.CirculantFourier.circulantEigval_real_neg_of_symm`,
     `Matrix.CirculantFourier.circulantPosEigval_real_eq_circulantEigval_of_symm`,
     `Matrix.CirculantFourier.circulantEigval_real_im_eq_zero_of_symm`,
     `Matrix.CirculantFourier.circulantEigval_real_eq_ofReal_sum_cos_of_symm`,
     `Matrix.CirculantFourier.circulantEigval_real_re_eq_sum_cos_of_symm`,
     `Matrix.CirculantFourier.isSymm_rowCirculant_of_symm`,
     `Matrix.CirculantFourier.isHermitian_rowCirculant_complex_of_symm`.
5. **Concrete `Fin 3` cycle and damped circulant witnesses**:
   - `Matrix.CirculantFourier.circulantEigval_fin3_cycle`,
     `Matrix.CirculantFourier.exp_smul_rowCirculant_fin3_cycle`,
     `Matrix.CirculantFourier.not_isHurwitzStable_rowCirculant_fin3_cycle`,
     `Matrix.CirculantFourier.circulantEigval_fin3_damped`,
     `Matrix.CirculantFourier.isHurwitzStable_rowCirculant_fin3_damped`,
     `Matrix.CirculantFourier.not_isHurwitzStable_rowCirculant_fin3_laplacian`.

## References

* Yashee Sinha, Priya B. Jain, Antonio Mihara, Rene O. Medrano-T, Ján Mináč, et al., *Geometric
  perspective of linear stability in finite networks of nonlinear oscillators*, arXiv:2504.06377
  (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Matrix.CirculantFourier

/-! ### Section 1: Discrete Fourier eigenvalues and Fourier mode eigenvectors -/

section DFTEigenDefs

/-- The `j`-th discrete Fourier eigenvalue (negative-phase symbol) of `Matrix.rowCirculant a`
for `a : Fin N → ℂ`, defined via `Matrix.dftCirculantEigenvalue a j`. -/
@[expose]
noncomputable def circulantEigval {N : ℕ} (a : Fin N → ℂ) (j : Fin N) : ℂ :=
  dftCirculantEigenvalue a j

theorem circulantEigval_def {N : ℕ} (a : Fin N → ℂ) :
    circulantEigval a = fun (j : Fin N) ↦
      ∑ k : Fin N, a k * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ)) :=
  rfl

theorem circulantEigval_apply {N : ℕ} (a : Fin N → ℂ) (j : Fin N) :
    circulantEigval a j =
      ∑ k : Fin N, a k * Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ)) :=
  rfl

/-- The `j`-th positive-phase discrete Fourier eigenvalue of `a : Fin N → ℂ`, given by
`∑ k : Fin N, a k * exp (2πi · j · k / N)`. -/
@[expose]
noncomputable def circulantPosEigval {N : ℕ} (a : Fin N → ℂ) (j : Fin N) : ℂ :=
  ∑ k : Fin N, a k * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ))

theorem circulantPosEigval_def {N : ℕ} (a : Fin N → ℂ) :
    circulantPosEigval a = fun (j : Fin N) ↦
      ∑ k : Fin N, a k * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ)) :=
  rfl

theorem circulantPosEigval_apply {N : ℕ} (a : Fin N → ℂ) (j : Fin N) :
    circulantPosEigval a j =
      ∑ k : Fin N, a k * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ)) :=
  rfl

/-- The `j`-th normalized negative-phase Fourier mode eigenvector in `Fin N → ℂ`, equal to the
`j`-th column of `Matrix.dftMatrix N`. -/
@[expose]
noncomputable def circulantEigvec (N : ℕ) (j : Fin N) : Fin N → ℂ :=
  fun s ↦ dftMatrix N s j

theorem circulantEigvec_def (N : ℕ) (j : Fin N) :
    circulantEigvec N j = fun s ↦ dftMatrix N s j := rfl

@[simp, grind =]
theorem circulantEigvec_apply (N : ℕ) (j s : Fin N) :
    circulantEigvec N j s = dftMatrix N s j := rfl

/-- The `j`-th normalized positive-phase Fourier mode eigenvector in `Fin N → ℂ`, equal to the
`j`-th column of `Matrix.posDFTMatrix N`. -/
@[expose]
noncomputable def circulantPosEigvec (N : ℕ) (j : Fin N) : Fin N → ℂ :=
  fun s ↦ posDFTMatrix N s j

theorem circulantPosEigvec_def (N : ℕ) (j : Fin N) :
    circulantPosEigvec N j = fun s ↦ posDFTMatrix N s j := rfl

@[simp, grind =]
theorem circulantPosEigvec_apply (N : ℕ) (j s : Fin N) :
    circulantPosEigvec N j s = posDFTMatrix N s j := rfl

@[simp, grind =]
theorem circulantEigval_zero {N : ℕ} :
    circulantEigval (0 : Fin N → ℂ) = 0 := by
  ext j; exact dftCirculantEigenvalue_zero j

theorem circulantEigval_add {N : ℕ} (a b : Fin N → ℂ) :
    circulantEigval (a + b) = circulantEigval a + circulantEigval b := by
  ext j; exact dftCirculantEigenvalue_add a b j

theorem circulantEigval_sub {N : ℕ} (a b : Fin N → ℂ) :
    circulantEigval (a - b) = circulantEigval a - circulantEigval b := by
  ext j; exact dftCirculantEigenvalue_sub a b j

theorem circulantEigval_neg {N : ℕ} (a : Fin N → ℂ) :
    circulantEigval (-a) = -circulantEigval a := by
  ext j; exact dftCirculantEigenvalue_neg a j

theorem circulantEigval_smul {S : Type*} [Semiring S] [Module S ℂ] [IsScalarTower S ℂ ℂ]
    {N : ℕ} (c : S) (a : Fin N → ℂ) :
    circulantEigval (c • a) = c • circulantEigval a := by
  ext j
  simp only [circulantEigval_apply, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum]

@[simp, grind =]
theorem circulantPosEigval_zero {N : ℕ} :
    circulantPosEigval (0 : Fin N → ℂ) = 0 := by
  ext j; simp [circulantPosEigval_apply]

theorem circulantPosEigval_add {N : ℕ} (a b : Fin N → ℂ) :
    circulantPosEigval (a + b) = circulantPosEigval a + circulantPosEigval b := by
  ext j; simp [circulantPosEigval_apply, add_mul, Finset.sum_add_distrib]

theorem circulantPosEigval_sub {N : ℕ} (a b : Fin N → ℂ) :
    circulantPosEigval (a - b) = circulantPosEigval a - circulantPosEigval b := by
  ext j; simp [circulantPosEigval_apply, sub_mul, Finset.sum_sub_distrib]

theorem circulantPosEigval_neg {N : ℕ} (a : Fin N → ℂ) :
    circulantPosEigval (-a) = -circulantPosEigval a := by
  ext j; simp [circulantPosEigval_apply, Finset.sum_neg_distrib]

theorem circulantPosEigval_smul {S : Type*} [Semiring S] [Module S ℂ] [IsScalarTower S ℂ ℂ]
    {N : ℕ} (c : S) (a : Fin N → ℂ) :
    circulantPosEigval (c • a) = c • circulantPosEigval a := by
  ext j
  simp only [circulantPosEigval_apply, Pi.smul_apply, smul_mul_assoc, Finset.smul_sum]

/-- The zero-frequency Fourier eigenvalue `circulantEigval a 0` equals the row sum `∑ k, a k`. -/
theorem circulantEigval_zero_mode {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    circulantEigval a 0 = ∑ k : Fin N, a k :=
  dftCirculantEigenvalue_apply_zero a

/-- The zero-frequency positive-phase Fourier eigenvalue equals the row sum `∑ k, a k`. -/
theorem circulantPosEigval_zero_mode {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    circulantPosEigval a 0 = ∑ k : Fin N, a k := by
  simp [circulantPosEigval_apply]

/-- Every Fourier eigenvalue of the unit vector `Pi.single 0 1` equals `1`. -/
@[grind =]
theorem circulantEigval_single_zero {N : ℕ} [NeZero N] (j : Fin N) :
    circulantEigval (Pi.single 0 (1 : ℂ) : Fin N → ℂ) j = 1 :=
  dftCirculantEigenvalue_single_zero (1 : ℂ) j

/-- `circulantEigval a j` equals `circulantPoly a` evaluated at `exp (-2πi · j / N)`. -/
theorem circulantEigval_eq_eval_circulantPoly {N : ℕ} (a : Fin N → ℂ) (j : Fin N) :
    circulantEigval a j =
      (circulantPoly a).eval (Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) :=
  dftCirculantEigenvalue_eq_eval_circulantPoly a j

/-- `circulantPosEigval a j` equals `circulantPoly a` evaluated at `exp (2πi · j / N)`. -/
theorem circulantPosEigval_eq_eval_circulantPoly {N : ℕ} (a : Fin N → ℂ) (j : Fin N) :
    circulantPosEigval a j =
      (circulantPoly a).eval (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (N : ℂ))) := by
  rw [circulantPosEigval_apply, eval_circulantPoly]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (a k * ·) ?_
  rw [← Complex.exp_natCast_mul]
  congr 1; ring

/-- Positive-phase DFT eigenvalues equal negative-phase DFT eigenvalues at the negated frequency
`-j` in `Fin N`. -/
theorem circulantPosEigval_eq_circulantEigval_neg {N : ℕ} (a : Fin N → ℂ) (j : Fin N) :
    circulantPosEigval a j = circulantEigval a (-j) := by
  have h := Matrix.star_dftCirculantEigenvalue (star ∘ a) j
  rw [show star ∘ (star ∘ a) = a by ext k; exact star_star (a k)] at h
  change circulantPosEigval a j = dftCirculantEigenvalue a (-j)
  rw [← h, circulantPosEigval_apply, dftCirculantEigenvalue_def, RCLike.star_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, Function.comp_apply, ← RCLike.star_def, star_star, RCLike.star_def,
    ← Complex.exp_conj]
  congr 2
  simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

/-- Reversing the coefficient index `k ↦ -k` in `Fin N` sends `circulantEigval` to
`circulantPosEigval`. -/
theorem circulantEigval_comp_neg {N : ℕ} (a : Fin N → ℂ) (j : Fin N) :
    circulantEigval (fun k ↦ a (-k)) j = circulantPosEigval a j :=
  (dftCirculantEigenvalue_comp_neg a j).trans (circulantPosEigval_eq_circulantEigval_neg a j).symm

/-- Every negative-phase Fourier mode vector `circulantEigvec N j` is nonzero when `N ≠ 0`. -/
theorem circulantEigvec_ne_zero {N : ℕ} [NeZero N] (j : Fin N) :
    circulantEigvec N j ≠ 0 := by
  intro h
  have h0 : circulantEigvec N j 0 = 0 := congrFun h 0
  simp only [circulantEigvec_apply, dftMatrix_apply, Fin.val_zero, Nat.cast_zero, mul_zero,
    zero_mul, zero_div, Complex.exp_zero, mul_one, inv_eq_zero, Complex.ofReal_eq_zero] at h0
  exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne' h0

/-- Every positive-phase Fourier mode vector `circulantPosEigvec N j` is nonzero when `N ≠ 0`. -/
theorem circulantPosEigvec_ne_zero {N : ℕ} [NeZero N] (j : Fin N) :
    circulantPosEigvec N j ≠ 0 := by
  intro h
  have h0 : circulantPosEigvec N j 0 = 0 := congrFun h 0
  simp only [circulantPosEigvec_apply, posDFTMatrix_apply, Fin.val_zero, Nat.cast_zero, mul_zero,
    zero_mul, zero_div, Complex.exp_zero, mul_one, inv_eq_zero, Complex.ofReal_eq_zero] at h0
  exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))).ne' h0

end DFTEigenDefs

/-! ### Section 2: Fourier eigenvector identities and unitary circulant diagonalization -/

section UnitaryDiagonalization

/-- **Fourier eigenvector identity** for `Matrix.rowCirculant`: the `j`-th column
`circulantEigvec N j` of `dftMatrix N` is an eigenvector of `rowCirculant a` with eigenvalue
`circulantEigval a j`. -/
theorem rowCirculant_mulVec_circulantEigvec {N : ℕ} (a : Fin N → ℂ) (j : Fin N) :
    rowCirculant a *ᵥ circulantEigvec N j = circulantEigval a j • circulantEigvec N j := by
  have : NeZero N := ⟨(Fin.pos j).ne'⟩
  ext i
  change (rowCirculant a *ᵥ circulantEigvec N j) i =
    (dftCirculantEigenvalue a j • circulantEigvec N j) i
  have h := congrFun (congrFun (Matrix.rowCirculant_mul_dftMatrix a) i) j
  rw [Matrix.mul_diagonal] at h
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, circulantEigvec_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm (dftCirculantEigenvalue a j)] using h

/-- **Positive-phase Fourier eigenvector identity** for `Matrix.rowCirculant`: the `j`-th column
`circulantPosEigvec N j` of `posDFTMatrix N` is an eigenvector of `rowCirculant a` with eigenvalue
`circulantPosEigval a j`. -/
theorem rowCirculant_mulVec_circulantPosEigvec {N : ℕ} (a : Fin N → ℂ) (j : Fin N) :
    rowCirculant a *ᵥ circulantPosEigvec N j =
      circulantPosEigval a j • circulantPosEigvec N j := by
  have : NeZero N := ⟨(Fin.pos j).ne'⟩
  have hvec : circulantPosEigvec N j = circulantEigvec N (-j) := by
    ext s
    calc circulantPosEigvec N j s
        = posDFTMatrix N s j := circulantPosEigvec_apply N j s
      _ = (posDFTMatrix N)ᵀ s j := by rw [transpose_posDFTMatrix]
      _ = posDFTMatrix N j s := rfl
      _ = posDFTMatrix N (- -j) s := by rw [neg_neg]
      _ = star (posDFTMatrix N (-j) s) := (star_posDFTMatrix_apply N (-j) s).symm
      _ = (posDFTMatrix N)ᴴ s (-j) := rfl
      _ = dftMatrix N s (-j) := by rw [conjTranspose_posDFTMatrix]
      _ = circulantEigvec N (-j) s := (circulantEigvec_apply N (-j) s).symm
  rw [hvec, circulantPosEigval_eq_circulantEigval_neg]
  exact rowCirculant_mulVec_circulantEigvec a (-j)

/-- **Fourier eigenvector identity** for column-circulant `Matrix.circulant`: the `j`-th column
`circulantEigvec N j` of `dftMatrix N` is an eigenvector of `Matrix.circulant a` with eigenvalue
`circulantPosEigval a j`. -/
theorem circulant_mulVec_circulantEigvec {N : ℕ} (a : Fin N → ℂ) (j : Fin N) :
    Matrix.circulant a *ᵥ circulantEigvec N j =
      circulantPosEigval a j • circulantEigvec N j := by
  have hcirc : Matrix.circulant a = rowCirculant (fun k ↦ a (-k)) := by
    rw [rowCirculant_eq_circulant_neg]; simp
  rw [hcirc, rowCirculant_mulVec_circulantEigvec, circulantEigval_comp_neg]

/-- Right unitarity of the normalized DFT matrix: `dftMatrix N * (dftMatrix N)ᴴ = 1` for `N ≠ 0`. -/
theorem dftMatrix_mul_conjTranspose_self (N : ℕ) [NeZero N] :
    dftMatrix N * (dftMatrix N)ᴴ = 1 :=
  Matrix.dftMatrix_mul_conjTranspose_self N

/-- For `N ≠ 0`, `dftMatrix N` is an invertible unit in `Matrix (Fin N) (Fin N) ℂ`. -/
theorem isUnit_dftMatrix (N : ℕ) [NeZero N] :
    IsUnit (dftMatrix N) :=
  Matrix.isUnit_dftMatrix N

/-- For `N ≠ 0`, the nonsingular inverse of `dftMatrix N` equals its conjugate transpose. -/
theorem inv_dftMatrix (N : ℕ) [NeZero N] :
    (dftMatrix N)⁻¹ = (dftMatrix N)ᴴ :=
  Matrix.inv_dftMatrix N

/-- Intertwining identity
`rowCirculant a * dftMatrix N = dftMatrix N * diagonal (circulantEigval a)` for every `N : ℕ` and
`a : Fin N → ℂ`. -/
theorem rowCirculant_mul_dftMatrix {N : ℕ} (a : Fin N → ℂ) :
    rowCirculant a * dftMatrix N = dftMatrix N * diagonal (circulantEigval a) := by
  cases N with
  | zero => ext i; exact Fin.elim0 i
  | succ _ => exact Matrix.rowCirculant_mul_dftMatrix a

/-- **Unitary Circulant Diagonalization Theorem** for `Matrix.rowCirculant`: for `N ≠ 0`,
`rowCirculant a = dftMatrix N * diagonal (circulantEigval a) * (dftMatrix N)ᴴ`. -/
theorem rowCirculant_eq_dftMatrix_mul_diagonal_mul_conjTranspose {N : ℕ} [NeZero N]
    (a : Fin N → ℂ) :
    rowCirculant a = dftMatrix N * diagonal (circulantEigval a) * (dftMatrix N)ᴴ :=
  Matrix.rowCirculant_eq_dftMatrix_mul_diagonal a

/-- Conjugating `rowCirculant a` by `(dftMatrix N)ᴴ` on the left and `dftMatrix N` on the right
yields `diagonal (circulantEigval a)`. -/
theorem dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix {N : ℕ} [NeZero N]
    (a : Fin N → ℂ) :
    (dftMatrix N)ᴴ * rowCirculant a * dftMatrix N = diagonal (circulantEigval a) :=
  Matrix.dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix a

/-- **Unitary Circulant Diagonalization Theorem** for column-circulant `Matrix.circulant`: for
`N ≠ 0`, `Matrix.circulant a = dftMatrix N * diagonal (circulantPosEigval a) * (dftMatrix N)ᴴ`. -/
theorem circulant_eq_dftMatrix_mul_diagonal_mul_conjTranspose {N : ℕ} [NeZero N]
    (a : Fin N → ℂ) :
    Matrix.circulant a = dftMatrix N * diagonal (circulantPosEigval a) * (dftMatrix N)ᴴ := by
  have hcirc : Matrix.circulant a = rowCirculant (fun k ↦ a (-k)) := by
    rw [rowCirculant_eq_circulant_neg]; simp
  rw [hcirc, rowCirculant_eq_dftMatrix_mul_diagonal_mul_conjTranspose,
    show circulantEigval (fun k ↦ a (-k)) = circulantPosEigval a from
      funext (circulantEigval_comp_neg a)]

end UnitaryDiagonalization

/-! ### Section 3: Powers, matrix exponential, characteristic polynomial, and Hurwitz stability -/

section ExponentialAndSpectrum

/-- Spectral power formula for `Matrix.rowCirculant`: for `N ≠ 0` and any `m : ℕ`,
`rowCirculant a ^ m` is unitarily diagonalized by `dftMatrix N` with diagonal entries
`(circulantEigval a j) ^ m`. -/
theorem rowCirculant_pow_eq_dftMatrix {N : ℕ} [NeZero N] (a : Fin N → ℂ) (m : ℕ) :
    (rowCirculant a) ^ m =
      dftMatrix N * diagonal (fun j ↦ (circulantEigval a j) ^ m) * (dftMatrix N)ᴴ := by
  induction m with
  | zero =>
    simp [dftMatrix_mul_conjTranspose_self N]
  | succ m ih =>
    calc
      (rowCirculant a) ^ (m + 1)
        = (rowCirculant a) ^ m * rowCirculant a := pow_succ _ _
      _ = (dftMatrix N * diagonal (fun j ↦ (circulantEigval a j) ^ m) * (dftMatrix N)ᴴ) *
            (dftMatrix N * diagonal (circulantEigval a) * (dftMatrix N)ᴴ) := by
          rw [ih, ← rowCirculant_eq_dftMatrix_mul_diagonal_mul_conjTranspose a]
      _ = dftMatrix N * diagonal (fun j ↦ (circulantEigval a j) ^ m) *
            ((dftMatrix N)ᴴ * dftMatrix N) * diagonal (circulantEigval a) * (dftMatrix N)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = dftMatrix N * diagonal (fun j ↦ (circulantEigval a j) ^ (m + 1)) * (dftMatrix N)ᴴ := by
          rw [dftMatrix_conjTranspose_mul_self N, Matrix.mul_one, Matrix.mul_assoc (dftMatrix N),
            diagonal_mul_diagonal]
          simp only [pow_succ]

/-- **Spectral matrix exponential formula** for `Matrix.rowCirculant`: for `N ≠ 0`, `a : Fin N → ℂ`,
and `t : ℂ`, `exp (t • rowCirculant a)` is unitarily diagonalized by `dftMatrix N` with diagonal
entries `Complex.exp (t * circulantEigval a j)`. -/
theorem exp_smul_rowCirculant {N : ℕ} [NeZero N] (a : Fin N → ℂ) (t : ℂ) :
    NormedSpace.exp (t • rowCirculant a) =
      dftMatrix N * diagonal (fun j ↦ Complex.exp (t * circulantEigval a j)) *
        (dftMatrix N)ᴴ :=
  Matrix.exp_smul_rowCirculant t a

/-- Action of the matrix exponential `NormedSpace.exp (t • rowCirculant a)` on the `j`-th Fourier
mode eigenvector `circulantEigvec N j`. -/
theorem exp_smul_rowCirculant_mulVec_circulantEigvec {N : ℕ} (a : Fin N → ℂ) (t : ℂ)
    (j : Fin N) :
    NormedSpace.exp (t • rowCirculant a) *ᵥ circulantEigvec N j =
      Complex.exp (t * circulantEigval a j) • circulantEigvec N j := by
  have : NeZero N := ⟨(Fin.pos j).ne'⟩
  have horth : (dftMatrix N)ᴴ *ᵥ circulantEigvec N j = Pi.single j 1 := by
    ext i
    have hi := congrFun (congrFun (dftMatrix_conjTranspose_mul_self N) i) j
    simpa only [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, mulVec, dotProduct,
      circulantEigvec_apply, eq_comm] using hi
  have hdiag :
      diagonal (fun k ↦ Complex.exp (t * circulantEigval a k)) *ᵥ Pi.single j 1 =
        Complex.exp (t * circulantEigval a j) • Pi.single j 1 := by
    ext i
    by_cases hij : i = j <;> simp [hij]
  rw [exp_smul_rowCirculant a t, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec _ (diagonal _), horth, hdiag, mulVec_smul, mulVec_single,
    MulOpposite.op_one, one_smul]
  rfl

/-- **Characteristic polynomial factorization** for `Matrix.rowCirculant` over `ℂ`: for `N ≠ 0`,
`(rowCirculant a).charpoly = ∏ j : Fin N, (X - C (circulantEigval a j))`. -/
theorem charpoly_rowCirculant_eq_prod_sub {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    (rowCirculant a).charpoly =
      ∏ j : Fin N, (Polynomial.X - Polynomial.C (circulantEigval a j)) := by
  rw [rowCirculant_eq_dftMatrix_mul_diagonal_mul_conjTranspose a,
    Matrix.charpoly_mul_comm (dftMatrix N * diagonal (circulantEigval a)) (dftMatrix N)ᴴ,
    ← Matrix.mul_assoc, dftMatrix_conjTranspose_mul_self N, Matrix.one_mul,
    Matrix.charpoly_diagonal]

/-- A complex number `μ` is a root of `(rowCirculant a).charpoly` (`N ≠ 0`) if and only if
`μ = circulantEigval a j` for some `j : Fin N`. -/
theorem isRoot_charpoly_rowCirculant_iff {N : ℕ} [NeZero N] (a : Fin N → ℂ) (μ : ℂ) :
    (rowCirculant a).charpoly.IsRoot μ ↔ ∃ j : Fin N, μ = circulantEigval a j := by
  rw [Polynomial.IsRoot.def, charpoly_rowCirculant_eq_prod_sub, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero]

/-- Determinant product formula for `Matrix.rowCirculant` in terms of
`Matrix.CirculantFourier.circulantEigval`. -/
theorem det_rowCirculant_eq_prod_circulantEigval {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    (rowCirculant a).det = ∏ j : Fin N, circulantEigval a j :=
  Matrix.det_rowCirculant_eq_prod_dftCirculantEigenvalue a

/-- Trace sum formula for `Matrix.rowCirculant` in terms of
`Matrix.CirculantFourier.circulantEigval`. -/
theorem trace_rowCirculant_eq_sum_circulantEigval {N : ℕ} [NeZero N] (a : Fin N → ℂ) :
    (rowCirculant a).trace = ∑ j : Fin N, circulantEigval a j := by
  rw [rowCirculant_eq_dftMatrix_mul_diagonal_mul_conjTranspose a,
    Matrix.trace_mul_comm (dftMatrix N * diagonal (circulantEigval a)) (dftMatrix N)ᴴ,
    ← Matrix.mul_assoc, dftMatrix_conjTranspose_mul_self N, Matrix.one_mul,
    Matrix.trace_diagonal]

/-- **Fourier Hurwitz stability criterion** for real row-circulant matrices: for `N ≠ 0` and
`a : Fin N → ℝ`, `(rowCirculant a).IsHurwitzStable` holds if and only if every DFT eigenvalue
`circulantEigval (fun k ↦ (a k : ℂ)) j` has strictly negative real part. -/
theorem isHurwitzStable_rowCirculant_iff {N : ℕ} [NeZero N] (a : Fin N → ℝ) :
    (rowCirculant a).IsHurwitzStable ↔
      ∀ j : Fin N, (circulantEigval (fun k ↦ (a k : ℂ)) j).re < 0 := by
  rw [Matrix.isHurwitzStable_iff]
  have hroot (z : ℂ) :
      Polynomial.aeval z (rowCirculant a).charpoly = 0 ↔
        ∃ j : Fin N, z = circulantEigval (fun k ↦ (a k : ℂ)) j := by
    have haeval : Polynomial.aeval z (rowCirculant a).charpoly =
        ((rowCirculant (fun k ↦ (a k : ℂ))).charpoly).eval z := by
      have hmap : (rowCirculant a).map (algebraMap ℝ ℂ) = rowCirculant (fun k ↦ (a k : ℂ)) :=
        map_rowCirculant a (algebraMap ℝ ℂ)
      rw [← hmap, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [haeval, ← Polynomial.IsRoot.def, isRoot_charpoly_rowCirculant_iff]
  simp_rw [hroot]
  exact ⟨fun h j ↦ h (circulantEigval (fun k ↦ (a k : ℂ)) j) ⟨j, rfl⟩,
    fun h _ ⟨j, hj⟩ ↦ hj ▸ h j⟩

end ExponentialAndSpectrum

/-! ### Section 4: Real and even-symmetric real circulant specialization -/

section SymmetricReal

/-- For a real coefficient vector `a : Fin N → ℝ`, complex conjugation maps `circulantEigval` to
`circulantPosEigval`. -/
theorem star_circulantEigval_real {N : ℕ} (a : Fin N → ℝ) (j : Fin N) :
    star (circulantEigval (fun k ↦ (a k : ℂ)) j) =
      circulantPosEigval (fun k ↦ (a k : ℂ)) j := by
  rw [circulantPosEigval_eq_circulantEigval_neg]
  dsimp only [circulantEigval]
  simpa [Function.comp_def] using Matrix.star_dftCirculantEigenvalue (fun k ↦ (a k : ℂ)) j

/-- Real part of `circulantEigval` for an arbitrary real vector `a : Fin N → ℝ` as a cosine sum. -/
theorem circulantEigval_real_re_eq_sum_cos {N : ℕ} (a : Fin N → ℝ) (j : Fin N) :
    (circulantEigval (fun k ↦ (a k : ℂ)) j).re =
      ∑ k : Fin N, a k * Real.cos (2 * Real.pi * (j : ℝ) * (k : ℝ) / (N : ℝ)) :=
  Matrix.re_dftCirculantEigenvalue_ofReal a j

/-- Imaginary part of `circulantEigval` for an arbitrary real vector `a : Fin N → ℝ` as a negated
sine sum. -/
theorem circulantEigval_real_im_eq_neg_sum_sin {N : ℕ} (a : Fin N → ℝ) (j : Fin N) :
    (circulantEigval (fun k ↦ (a k : ℂ)) j).im =
      -∑ k : Fin N, a k * Real.sin (2 * Real.pi * (j : ℝ) * (k : ℝ) / (N : ℝ)) :=
  Matrix.im_dftCirculantEigenvalue_ofReal a j

/-- Under cyclic even symmetry `∀ k, a (-k) = a k` of `a : Fin N → ℝ`, the DFT eigenvalues satisfy
`circulantEigval a (-j) = circulantEigval a j`. -/
theorem circulantEigval_real_neg_of_symm {N : ℕ} {a : Fin N → ℝ}
    (hsymm : ∀ k : Fin N, a (-k) = a k) (j : Fin N) :
    circulantEigval (fun k ↦ (a k : ℂ)) (-j) = circulantEigval (fun k ↦ (a k : ℂ)) j := by
  dsimp only [circulantEigval]
  rw [← Matrix.dftCirculantEigenvalue_comp_neg]
  congr 1; ext k; exact congrArg Complex.ofReal (hsymm k)

/-- Under cyclic even symmetry `∀ k, a (-k) = a k` of `a : Fin N → ℝ`, `circulantPosEigval` and
`circulantEigval` coincide at every frequency `j : Fin N`. -/
theorem circulantPosEigval_real_eq_circulantEigval_of_symm {N : ℕ} {a : Fin N → ℝ}
    (hsymm : ∀ k : Fin N, a (-k) = a k) (j : Fin N) :
    circulantPosEigval (fun k ↦ (a k : ℂ)) j = circulantEigval (fun k ↦ (a k : ℂ)) j := by
  rw [circulantPosEigval_eq_circulantEigval_neg, circulantEigval_real_neg_of_symm hsymm]

/-- Under cyclic even symmetry `∀ k, a (-k) = a k` of `a : Fin N → ℝ`, every DFT eigenvalue has
zero imaginary part. -/
theorem circulantEigval_real_im_eq_zero_of_symm {N : ℕ} {a : Fin N → ℝ}
    (hsymm : ∀ k : Fin N, a (-k) = a k) (j : Fin N) :
    (circulantEigval (fun k ↦ (a k : ℂ)) j).im = 0 :=
  Matrix.im_dftCirculantEigenvalue_eq_zero_of_symm hsymm j

/-- Under cyclic even symmetry `∀ k, a (-k) = a k` of `a : Fin N → ℝ`, every DFT eigenvalue equals
the real cosine sum `∑ k : Fin N, a k * cos (2π · j · k / N)` embedded in `ℂ`. -/
theorem circulantEigval_real_eq_ofReal_sum_cos_of_symm {N : ℕ} {a : Fin N → ℝ}
    (hsymm : ∀ k : Fin N, a (-k) = a k) (j : Fin N) :
    circulantEigval (fun k ↦ (a k : ℂ)) j =
      ((∑ k : Fin N, a k * Real.cos (2 * Real.pi * (j : ℝ) * (k : ℝ) / (N : ℝ)) : ℝ) : ℂ) :=
  Matrix.dftCirculantEigenvalue_eq_sum_cos_of_symm hsymm j

/-- Under cyclic even symmetry `∀ k, a (-k) = a k` of `a : Fin N → ℝ`, the real part of the `j`-th
DFT eigenvalue equals `∑ k : Fin N, a k * cos (2π · j · k / N)` (see also
`Matrix.CirculantFourier.circulantEigval_real_re_eq_sum_cos` for arbitrary real vectors and
`Matrix.CirculantFourier.circulantEigval_real_eq_ofReal_sum_cos_of_symm` for the full complex
identity). -/
theorem circulantEigval_real_re_eq_sum_cos_of_symm {N : ℕ} {a : Fin N → ℝ}
    (hsymm : ∀ k : Fin N, a (-k) = a k) (j : Fin N) :
    (circulantEigval (fun k ↦ (a k : ℂ)) j).re =
      ∑ k : Fin N, a k * Real.cos (2 * Real.pi * (j : ℝ) * (k : ℝ) / (N : ℝ)) := by
  rw [circulantEigval_real_eq_ofReal_sum_cos_of_symm hsymm j, Complex.ofReal_re]

/-- Any coefficient vector `a : Fin N → R` satisfying `∀ k, a (-k) = a k` produces a symmetric
row-circulant matrix `(rowCirculant a).IsSymm`. -/
theorem isSymm_rowCirculant_of_symm {R : Type*} {N : ℕ} {a : Fin N → R}
    (hsymm : ∀ k : Fin N, a (-k) = a k) :
    (rowCirculant a).IsSymm := by
  ext i j
  have : NeZero N := ⟨(Fin.pos i).ne'⟩
  have hsub : i - j = -(j - i) := (neg_sub j i).symm
  rw [transpose_apply, rowCirculant_apply, rowCirculant_apply, hsub, hsymm (j - i)]

/-- Any real coefficient vector `a : Fin N → ℝ` satisfying `∀ k, a (-k) = a k` produces a Hermitian
complex row-circulant matrix `(rowCirculant (fun k ↦ (a k : ℂ))).IsHermitian`. -/
theorem isHermitian_rowCirculant_complex_of_symm {N : ℕ} {a : Fin N → ℝ}
    (hsymm : ∀ k : Fin N, a (-k) = a k) :
    (rowCirculant (fun k ↦ (a k : ℂ))).IsHermitian := by
  ext i j
  have : NeZero N := ⟨(Fin.pos i).ne'⟩
  have hsub : i - j = -(j - i) := (neg_sub j i).symm
  simp only [conjTranspose_apply, rowCirculant_apply, RCLike.star_def, Complex.conj_ofReal]
  rw [hsub, hsymm (j - i)]

end SymmetricReal

/-! ### Section 5: Concrete `Fin 3` cycle and damped circulant witnesses -/

section ConcreteWitnesses

private lemma fin3_pair_symm (u v : ℝ) (k : Fin 3) :
    (![u, v, v] : Fin 3 → ℝ) (-k) = (![u, v, v] : Fin 3 → ℝ) k := by
  fin_cases k <;> rfl

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -(1 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]

private lemma circulantEigval_fin3_pair (u v : ℝ) (j : Fin 3) :
    circulantEigval (fun k : Fin 3 ↦ ((![u, v, v] : Fin 3 → ℝ) k : ℂ)) j =
      if j = 0 then ((u + 2 * v : ℝ) : ℂ) else ((u - v : ℝ) : ℂ) := by
  have hsymm := fin3_pair_symm u v
  have h1 : circulantEigval (fun k : Fin 3 ↦ ((![u, v, v] : Fin 3 → ℝ) k : ℂ)) 1 =
      ((u - v : ℝ) : ℂ) := by
    rw [circulantEigval_real_eq_ofReal_sum_cos_of_symm hsymm 1, Fin.sum_univ_three]
    congr 1
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_div, Real.cos_zero, mul_one]
    rw [show 2 * Real.pi * 2 / 3 = 4 * Real.pi / 3 by ring, cos_two_pi_div_three,
      cos_four_pi_div_three]
    ring
  fin_cases j
  · rw [Fin.zero_eta, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, circulantEigval_zero_mode,
      Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    push_cast; ring
  · rw [Fin.mk_one, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : (1 : Fin 3) ≠ 0), h1]
  · simp only [Fin.reduceFinMk]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : (2 : Fin 3) ≠ 0),
      show (2 : Fin 3) = -(1 : Fin 3) by decide, circulantEigval_real_neg_of_symm hsymm 1, h1]

/-- Exact DFT eigenvalues of the `Fin 3` undirected cycle adjacency vector `![0, 1, 1]`:
`circulantEigval ![0, 1, 1] 0 = 2` and `circulantEigval ![0, 1, 1] j = -1` for `j ∈ {1, 2}`. -/
theorem circulantEigval_fin3_cycle (j : Fin 3) :
    circulantEigval (![0, 1, 1] : Fin 3 → ℂ) j = if j = 0 then 2 else -1 := by
  have heq : (![0, 1, 1] : Fin 3 → ℂ) = fun k ↦ ((![0, 1, 1] : Fin 3 → ℝ) k : ℂ) := by
    ext k; fin_cases k <;> simp
  rw [heq, circulantEigval_fin3_pair 0 1 j]
  split_ifs <;> norm_num

/-- **Closed-form matrix exponential** of the `Fin 3` undirected cycle adjacency matrix
`rowCirculant ![0, 1, 1]`: for every `t : ℂ`, `exp (t • rowCirculant ![0, 1, 1])` is the
row-circulant matrix with first row
`![(exp(2t) + 2 exp(-t))/3, (exp(2t) - exp(-t))/3, (exp(2t) - exp(-t))/3]`. -/
theorem exp_smul_rowCirculant_fin3_cycle (t : ℂ) :
    NormedSpace.exp (t • rowCirculant (![0, 1, 1] : Fin 3 → ℂ)) =
      rowCirculant ![(Complex.exp (2 * t) + 2 * Complex.exp (-t)) / 3,
        (Complex.exp (2 * t) - Complex.exp (-t)) / 3,
        (Complex.exp (2 * t) - Complex.exp (-t)) / 3] := by
  set c₀ : ℂ := (Complex.exp (2 * t) + 2 * Complex.exp (-t)) / 3
  set c₁ : ℂ := (Complex.exp (2 * t) - Complex.exp (-t)) / 3
  have hdecomp : (![c₀, c₁, c₁] : Fin 3 → ℂ) =
      c₀ • (Pi.single 0 (1 : ℂ) : Fin 3 → ℂ) + c₁ • (![0, 1, 1] : Fin 3 → ℂ) := by
    ext k; fin_cases k <;> simp
  rw [exp_smul_rowCirculant (![0, 1, 1] : Fin 3 → ℂ) t,
    rowCirculant_eq_dftMatrix_mul_diagonal_mul_conjTranspose ![c₀, c₁, c₁]]
  suffices hdiag :
      (fun j : Fin 3 ↦ Complex.exp (t * circulantEigval (![0, 1, 1] : Fin 3 → ℂ) j)) =
        circulantEigval ![c₀, c₁, c₁] by
    rw [hdiag]
  ext j
  rw [hdecomp, circulantEigval_add, circulantEigval_smul, circulantEigval_smul, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, circulantEigval_single_zero, circulantEigval_fin3_cycle]
  fin_cases j
  · rw [Fin.zero_eta, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp only [smul_eq_mul, mul_one, c₀, c₁]
    rw [show t * (2 : ℂ) = 2 * t by ring]; ring
  · rw [Fin.mk_one, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : (1 : Fin 3) ≠ 0)]
    simp only [smul_eq_mul, mul_one, c₀, c₁]
    rw [show t * (-1 : ℂ) = -t by ring]; ring
  · simp only [Fin.reduceFinMk]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : (2 : Fin 3) ≠ 0)]
    simp only [smul_eq_mul, mul_one, c₀, c₁]
    rw [show t * (-1 : ℂ) = -t by ring]; ring

/-- Non-Hurwitz witness: the `Fin 3` cycle adjacency circulant `rowCirculant ![0, 1, 1]` over `ℝ`
is Hermitian over `ℂ` yet not Hurwitz stable because its `j = 0` eigenvalue is `2 ≥ 0`. -/
theorem not_isHurwitzStable_rowCirculant_fin3_cycle :
    (rowCirculant (fun k : Fin 3 ↦ ((![0, 1, 1] : Fin 3 → ℝ) k : ℂ))).IsHermitian ∧
      ¬ (rowCirculant (![0, 1, 1] : Fin 3 → ℝ)).IsHurwitzStable := by
  refine ⟨isHermitian_rowCirculant_complex_of_symm (fin3_pair_symm 0 1), ?_⟩
  rw [isHurwitzStable_rowCirculant_iff]
  intro h
  have h0 := h 0
  rw [circulantEigval_fin3_pair 0 1 0] at h0
  norm_num at h0

/-- Exact DFT eigenvalues of the `Fin 3` damped symmetric circulant `![-2, 1/2, 1/2]`:
`λ_0 = -1` and `λ_1 = λ_2 = -5/2`. -/
theorem circulantEigval_fin3_damped (j : Fin 3) :
    circulantEigval (fun k : Fin 3 ↦ ((![-2, (1 / 2 : ℝ), 1 / 2] : Fin 3 → ℝ) k : ℂ)) j =
      if j = 0 then -1 else -(5 / 2 : ℂ) := by
  rw [circulantEigval_fin3_pair (-2) (1 / 2) j]
  split_ifs <;> norm_num

/-- **Hurwitz stability witness** on `Fin 3`: the damped symmetric circulant matrix
`rowCirculant ![-2, 1/2, 1/2]` is Hurwitz stable. -/
theorem isHurwitzStable_rowCirculant_fin3_damped :
    (rowCirculant (![-2, (1 / 2 : ℝ), 1 / 2] : Fin 3 → ℝ)).IsHurwitzStable := by
  rw [isHurwitzStable_rowCirculant_iff]
  intro j
  rw [circulantEigval_fin3_damped j]
  fin_cases j <;> norm_num

/-- **Consensus boundary sharpness witness** on `Fin 3`: the zero-row-sum Laplacian circulant
`rowCirculant ![-1, 1/2, 1/2]` has strictly negative non-constant DFT eigenvalues
`λ_1 = λ_2 = -3/2 < 0`, yet fails `IsHurwitzStable` because `λ_0 = 0`. -/
theorem not_isHurwitzStable_rowCirculant_fin3_laplacian :
    (circulantEigval
        (fun k : Fin 3 ↦ ((![-1, (1 / 2 : ℝ), 1 / 2] : Fin 3 → ℝ) k : ℂ)) 1).re < 0 ∧
      (circulantEigval
        (fun k : Fin 3 ↦ ((![-1, (1 / 2 : ℝ), 1 / 2] : Fin 3 → ℝ) k : ℂ)) 2).re < 0 ∧
      (circulantEigval
        (fun k : Fin 3 ↦ ((![-1, (1 / 2 : ℝ), 1 / 2] : Fin 3 → ℝ) k : ℂ)) 0).re = 0 ∧
      ¬ (rowCirculant (![-1, (1 / 2 : ℝ), 1 / 2] : Fin 3 → ℝ)).IsHurwitzStable := by
  have h0 : (circulantEigval
      (fun k : Fin 3 ↦ ((![-1, (1 / 2 : ℝ), 1 / 2] : Fin 3 → ℝ) k : ℂ)) 0).re = 0 := by
    rw [circulantEigval_fin3_pair (-1) (1 / 2) 0]; norm_num
  have h1 : (circulantEigval
      (fun k : Fin 3 ↦ ((![-1, (1 / 2 : ℝ), 1 / 2] : Fin 3 → ℝ) k : ℂ)) 1).re < 0 := by
    rw [circulantEigval_fin3_pair (-1) (1 / 2) 1]; norm_num
  have h2 : (circulantEigval
      (fun k : Fin 3 ↦ ((![-1, (1 / 2 : ℝ), 1 / 2] : Fin 3 → ℝ) k : ℂ)) 2).re < 0 := by
    rw [circulantEigval_fin3_pair (-1) (1 / 2) 2]; norm_num
  refine ⟨h1, h2, h0, ?_⟩
  rw [isHurwitzStable_rowCirculant_iff]
  intro h
  linarith [h 0]

end ConcreteWitnesses

end Matrix.CirculantFourier
