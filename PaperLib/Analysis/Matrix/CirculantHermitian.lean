module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Combinatorics.HadamardMatrix.BackCirculant
public import PaperLib.LinearAlgebra.Matrix.CirculantDFT
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Gram

/-!
# Circulant Hermitian Algebra, DFT Spectral Closure, Haben's Row-Sum Sandwich, and Gram Equalities

For finite `n × n` matrices and rectangular matrices over `[RCLike 𝕜]`, this module extends
`Matrix.IsRowCirculant` (`PaperLib.Combinatorics.HadamardMatrix.BackCirculant`) and
`Matrix.dftCirculantEigenvalue` (`PaperLib.LinearAlgebra.Matrix.CirculantDFT`) with:

1. **Row-circulant algebra extensions**: conjugate transpose formula
   (`Matrix.rowCirculant_conjTranspose`) and closure of `Matrix.IsRowCirculant` under `0`, `1`,
   natural-number powers, conjugate transpose, entrywise maps, polynomial evaluation (`aeval`), and
   descent along injective scalar maps (`Matrix.isRowCirculant_of_map_injective`).
2. **Unitary DFT diagonalization and functional-calculus closure**: column eigenvector action
   (`Matrix.rowCirculant_mulVec_dftMatrix_col`), `n = 0`-inclusive unitary DFT diagonalization
   (`Matrix.rowCirculant_eq_dftMatrix_diag`,
   `Matrix.rowCirculant_map_ofReal_eq_dftMatrix_mul_diagonal`), inverse-DFT row-circulant
   characterization (`Matrix.dftMatrix_mul_diagonal_mul_conjTranspose_eq_rowCirculant`,
   `Matrix.isRowCirculant_dftMatrix_mul_diagonal`), and closure of `Matrix.IsRowCirculant` under
   inversion (`Matrix.IsRowCirculant.inv`, `Matrix.inv_rowCirculant_eq_dftMatrix_mul_diagonal`),
   positive-semidefinite square roots (`Matrix.IsRowCirculant.cfc_sqrt`,
   `Matrix.cfc_sqrt_rowCirculant_eq_dftMatrix_mul_diagonal`), and inverse square roots
   (`Matrix.IsRowCirculant.inv_cfc_sqrt`, `Matrix.IsRowCirculant.cfc_sqrt_inv`).
3. **Haben's PSD row-sum / `ℓ_∞` operator-norm sandwich** (under `Matrix.Norms.Operator`):
   `Matrix.PosSemidef.sum_div_card_le_maxEigenvalue`,
   `Matrix.PosSemidef.maxEigenvalue_le_linfty_opNorm`, and exact equality for entrywise nonnegative
   row-circulant PSD matrices
   (`Matrix.PosSemidef.sum_div_card_eq_linfty_opNorm_of_isRowCirculant`,
   `Matrix.PosSemidef.sum_div_card_eq_maxEigenvalue_of_isRowCirculant`,
   `Matrix.PosSemidef.maxEigenvalue_eq_linfty_opNorm_of_isRowCirculant`,
   `Matrix.PosSemidef.sum_div_card_eq_sum_row_zero_of_isRowCirculant`).
4. **Rectangular Gram eigenvalue equality**: identification of nonzero decreasing eigenvalues and
   zero tail between `Hᴴ * H` and `H * Hᴴ` over `[RCLike 𝕜]`
   (`Matrix.eigenvalues₀_conjTranspose_mul_self_castLE`,
   `Matrix.eigenvalues₀_conjTranspose_mul_self_eq_zero_of_le`,
   `Matrix.maxEigenvalue_mul_conjTranspose_self_eq`).
5. **Concrete `Fin 3` and `Fin 2 × Fin 4` witnesses**: closure and Haben equality on a positive
   definite `3 × 3` row-circulant matrix
   (`Matrix.circulant_pd_closure_and_haben_witness_fin_three`), strict Haben gap on a
   non-nonnegative-entry PSD row-circulant matrix
   (`Matrix.circulant_haben_strict_gap_witness_fin_three`), and a `2 × 4` rectangular Gram
   eigenvalue equality and zero-tail witness
   (`Matrix.rectangular_gram_eigenvalues_witness_fin_two_four`).

## Main declarations

- `Matrix.rowCirculant_conjTranspose`, `Matrix.IsRowCirculant.zero`,
  `Matrix.IsRowCirculant.one`, `Matrix.IsRowCirculant.pow`,
  `Matrix.IsRowCirculant.conjTranspose`, `Matrix.IsRowCirculant.map`,
  `Matrix.isRowCirculant_of_map_injective`, `Matrix.IsRowCirculant.aeval`.
- `Matrix.rowCirculant_mulVec_dftMatrix_col`, `Matrix.rowCirculant_eq_dftMatrix_diag`,
  `Matrix.rowCirculant_map_ofReal_eq_dftMatrix_mul_diagonal`,
  `Matrix.dftMatrix_mul_diagonal_mul_conjTranspose_eq_rowCirculant`,
  `Matrix.isRowCirculant_dftMatrix_mul_diagonal`,
  `Matrix.inv_rowCirculant_eq_dftMatrix_mul_diagonal`, `Matrix.IsRowCirculant.inv`,
  `Matrix.cfc_sqrt_rowCirculant_eq_dftMatrix_mul_diagonal`, `Matrix.IsRowCirculant.cfc_sqrt`,
  `Matrix.IsRowCirculant.inv_cfc_sqrt`, `Matrix.IsRowCirculant.cfc_sqrt_inv`.
- `Matrix.PosSemidef.sum_div_card_le_maxEigenvalue`,
  `Matrix.PosSemidef.maxEigenvalue_le_linfty_opNorm`,
  `Matrix.PosSemidef.sum_div_card_eq_linfty_opNorm_of_isRowCirculant`,
  `Matrix.PosSemidef.sum_div_card_eq_maxEigenvalue_of_isRowCirculant`,
  `Matrix.PosSemidef.maxEigenvalue_eq_linfty_opNorm_of_isRowCirculant`,
  `Matrix.PosSemidef.sum_div_card_eq_sum_row_zero_of_isRowCirculant`.
- `Matrix.eigenvalues₀_conjTranspose_mul_self_castLE`,
  `Matrix.eigenvalues₀_conjTranspose_mul_self_eq_zero_of_le`,
  `Matrix.maxEigenvalue_mul_conjTranspose_self_eq`,
  `Matrix.eigenvalues₀_mul_conjTranspose_self_castLE`,
  `Matrix.eigenvalues₀_mul_conjTranspose_self_eq_zero_of_le`.
- `Matrix.circulant_pd_closure_and_haben_witness_fin_three`,
  `Matrix.circulant_haben_strict_gap_witness_fin_three`,
  `Matrix.rectangular_gram_eigenvalues_witness_fin_two_four`.

## References

* Jemima M. Tabeart, Sarah L. Dance, Amos S. Lawless, Nancy K. Nichols, Joanne A. Waller, *New
  bounds on the condition number of the Hessian of the preconditioned variational data
  assimilation problem*, arXiv:2010.08416 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder Matrix MatrixOrder Polynomial

namespace Matrix

/-! ### 1. Row-Circulant Algebra Extensions -/

section RowCirculantExtensions

/-- The conjugate transpose of `rowCirculant a` is `rowCirculant (fun k ↦ star (a (-k)))`. -/
theorem rowCirculant_conjTranspose {R : Type*} [Star R] {n : ℕ} (a : Fin n → R) :
    (rowCirculant a)ᴴ = rowCirculant fun k ↦ star (a (-k)) := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    ext i j
    simp only [Matrix.conjTranspose_apply, rowCirculant_apply]
    congr 2
    abel

/-- The zero matrix is row-circulant. -/
theorem IsRowCirculant.zero {R : Type*} [Zero R] {n : ℕ} :
    (0 : Matrix (Fin n) (Fin n) R).IsRowCirculant :=
  ⟨0, rowCirculant_zero.symm⟩

/-- The identity matrix is row-circulant. -/
theorem IsRowCirculant.one {R : Type*} [Zero R] [One R] {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) R).IsRowCirculant := by
  cases n with
  | zero => exact ⟨Fin.elim0, ext fun i ↦ Fin.elim0 i⟩
  | succ m => exact ⟨Pi.single 0 1, rowCirculant_single_one.symm⟩

/-- Natural-number powers of a row-circulant matrix are row-circulant. -/
theorem IsRowCirculant.pow {R : Type*} [Semiring R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsRowCirculant) (k : ℕ) : (A ^ k).IsRowCirculant := by
  induction k with
  | zero => simpa only [pow_zero] using IsRowCirculant.one
  | succ k ih => simpa only [pow_succ] using ih.mul hA

/-- Conjugate transpose of a row-circulant matrix is row-circulant. -/
theorem IsRowCirculant.conjTranspose {R : Type*} [Star R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsRowCirculant) :
    Aᴴ.IsRowCirculant := by
  rcases hA with ⟨a, rfl⟩
  exact ⟨fun k ↦ star (a (-k)), rowCirculant_conjTranspose a⟩

/-- Entrywise image of a row-circulant matrix under any function is row-circulant. -/
theorem IsRowCirculant.map {R S : Type*} {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsRowCirculant) (f : R → S) : (A.map f).IsRowCirculant := by
  rcases hA with ⟨a, rfl⟩
  exact ⟨fun k ↦ f (a k), map_rowCirculant a f⟩

/-- Descent of `Matrix.IsRowCirculant` along any injective scalar map. -/
theorem isRowCirculant_of_map_injective {R S : Type*} {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} {f : R → S} (hf : Function.Injective f)
    (hA : (A.map f).IsRowCirculant) : A.IsRowCirculant := by
  cases n with
  | zero => exact ⟨Fin.elim0, ext fun i ↦ Fin.elim0 i⟩
  | succ m =>
    rw [isRowCirculant_iff_apply_eq_zero_sub] at hA ⊢
    intro i j
    apply hf
    simpa only [Matrix.map_apply] using hA i j

/-- Evaluating any polynomial `p : R[X]` at a row-circulant matrix yields a row-circulant
matrix. -/
theorem IsRowCirculant.aeval {R : Type*} [CommSemiring R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsRowCirculant) (p : R[X]) :
    (Polynomial.aeval A p).IsRowCirculant := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    exact (hA.pow k).smul c

end RowCirculantExtensions

/-! ### 2. Unitary DFT Diagonalization, Inverse, and Square-Root Closure -/

section DFTSpectralClosure

/-- Every column `(dftMatrix n).col m` of the unitary DFT matrix is an eigenvector of
`rowCirculant a` with eigenvalue `dftCirculantEigenvalue a m`. -/
theorem rowCirculant_mulVec_dftMatrix_col {n : ℕ} [NeZero n] (a : Fin n → ℂ) (m : Fin n) :
    rowCirculant a *ᵥ (dftMatrix n).col m =
      dftCirculantEigenvalue a m • (dftMatrix n).col m := by
  ext i
  have h := congrFun (congrFun (rowCirculant_mul_dftMatrix a) i) m
  rw [Matrix.mul_diagonal] at h
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm (dftCirculantEigenvalue a m)] using h

/-- Unitary DFT diagonalization of any complex row-circulant matrix `rowCirculant a`
(including `n = 0`). -/
theorem rowCirculant_eq_dftMatrix_diag {n : ℕ} (a : Fin n → ℂ) :
    rowCirculant a = dftMatrix n * diagonal (dftCirculantEigenvalue a) * (dftMatrix n)ᴴ := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m => exact rowCirculant_eq_dftMatrix_mul_diagonal a

/-- Unitary DFT diagonalization of the complexification of a real row-circulant matrix
(including `n = 0`). -/
theorem rowCirculant_map_ofReal_eq_dftMatrix_mul_diagonal {n : ℕ} (a : Fin n → ℝ) :
    (rowCirculant a).map Complex.ofReal =
      dftMatrix n * diagonal (dftCirculantEigenvalue fun k ↦ (a k : ℂ)) * (dftMatrix n)ᴴ := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ m =>
    simpa [Function.comp_def] using rowCirculant_ofReal_map_eq_dftMatrix_mul_diagonal a

private lemma fin_sub_int_dvd {n : ℕ} (i j : Fin n) :
    (n : ℤ) ∣ (((j - i : Fin n) : ℤ) - ((j : ℤ) - (i : ℤ))) := by
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  rw [Fin.val_sub]
  by_cases hij : i.val ≤ j.val
  · have hmod : (n - i.val + j.val) % n = j.val - i.val := by
      rw [show n - i.val + j.val = (j.val - i.val) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    refine ⟨0, by omega⟩
  · have hmod : (n - i.val + j.val) % n = n - i.val + j.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    refine ⟨1, by omega⟩

/-- Every matrix unitarily diagonalized by `dftMatrix n` is explicitly row-circulant, with first
row given by the inverse DFT of the eigenvalue vector `d`. -/
theorem dftMatrix_mul_diagonal_mul_conjTranspose_eq_rowCirculant {n : ℕ} (d : Fin n → ℂ) :
    dftMatrix n * diagonal d * (dftMatrix n)ᴴ =
      rowCirculant fun k ↦
        (n : ℂ)⁻¹ * ∑ m : Fin n,
          d m * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (m : ℂ) / (n : ℂ)) := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ p =>
    have hnne : ((p + 1 : ℕ) : ℂ) ≠ 0 := by positivity
    ext i j
    rw [dftMatrix_mul_diagonal_mul_conjTranspose_apply, rowCirculant_apply]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    obtain ⟨q, hq⟩ := fin_sub_int_dvd i j
    have hdiff : ((j - i : Fin (p + 1)) : ℂ) =
        (j : ℂ) - (i : ℂ) + ((p + 1 : ℕ) : ℂ) * (q : ℂ) := by
      exact_mod_cast
        (by omega : ((j - i : Fin (p + 1)) : ℤ) = (j : ℤ) - (i : ℤ) + ((p + 1 : ℕ) : ℤ) * q)
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * ((j - i : Fin (p + 1)) : ℂ) * (m : ℂ) /
            ((p + 1 : ℕ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((j : ℂ) - (i : ℂ)) /
            ((p + 1 : ℕ) : ℂ)) := by
      rw [hdiff, show 2 * Real.pi * Complex.I *
          ((j : ℂ) - (i : ℂ) + ((p + 1 : ℕ) : ℂ) * (q : ℂ)) * (m : ℂ) / ((p + 1 : ℕ) : ℂ) =
          ((q * (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          2 * Real.pi * Complex.I * (m : ℂ) * ((j : ℂ) - (i : ℂ)) / ((p + 1 : ℕ) : ℂ) by
        push_cast; field_simp [hnne]; ring]
      rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
    rw [hexp]

/-- Every matrix unitarily diagonalized by `dftMatrix n` is row-circulant. -/
theorem isRowCirculant_dftMatrix_mul_diagonal {n : ℕ} (d : Fin n → ℂ) :
    (dftMatrix n * diagonal d * (dftMatrix n)ᴴ).IsRowCirculant :=
  ⟨_, dftMatrix_mul_diagonal_mul_conjTranspose_eq_rowCirculant d⟩

/-- Explicit DFT eigenvalue nonvanishing and unitary diagonalization of the inverse
`(rowCirculant a)⁻¹` of an invertible complex row-circulant matrix. -/
theorem inv_rowCirculant_eq_dftMatrix_mul_diagonal {n : ℕ} {a : Fin n → ℂ}
    (hu : IsUnit (rowCirculant a)) :
    (∀ m : Fin n, dftCirculantEigenvalue a m ≠ 0) ∧
      (rowCirculant a)⁻¹ =
        dftMatrix n * diagonal (fun m ↦ (dftCirculantEigenvalue a m)⁻¹) * (dftMatrix n)ᴴ := by
  cases n with
  | zero =>
    refine ⟨fun m ↦ Fin.elim0 m, ?_⟩
    ext i; exact Fin.elim0 i
  | succ p =>
    let F : unitaryGroup (Fin (p + 1)) ℂ :=
      ⟨dftMatrix (p + 1), dftMatrix_mem_unitaryGroup (p + 1)⟩
    have hdiag_eq : rowCirculant a =
        (F : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ) * diagonal (dftCirculantEigenvalue a) *
          (F : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ)ᴴ :=
      rowCirculant_eq_dftMatrix_diag a
    have hdet : (rowCirculant a).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
    rw [hdiag_eq, det_unitary_mul_diagonal_mul_conjTranspose] at hdet
    have hne : ∀ m : Fin (p + 1), dftCirculantEigenvalue a m ≠ 0 :=
      fun m ↦ Finset.prod_ne_zero_iff.mp hdet m (Finset.mem_univ m)
    refine ⟨hne, ?_⟩
    rw [hdiag_eq]
    exact inv_unitary_mul_diagonal_mul_conjTranspose F hne

/-- The inverse of any invertible row-circulant matrix over a commutative ring is row-circulant. -/
theorem IsRowCirculant.inv {R : Type*} [CommRing R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsRowCirculant) (hu : IsUnit A) :
    A⁻¹.IsRowCirculant := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
  have hc0 : IsUnit (A.charpoly.coeff 0) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly]
    have hneg : Matrix.scalar (Fin n) (0 : R) - A = -A := by ext i j; simp
    rw [hneg, Matrix.det_neg, Fintype.card_fin]
    exact (isUnit_neg_one.pow n).mul hdet
  set d := A.charpoly.coeff 0
  set q := A.charpoly.divX
  have hsplit : A.charpoly = Polynomial.C d + Polynomial.X * q := by
    simp [d, q, add_comm]
  have haeval : d • (1 : Matrix (Fin n) (Fin n) R) + A * Polynomial.aeval A q = 0 := by
    have hch := Matrix.aeval_self_charpoly A
    rw [hsplit, map_add, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      Polynomial.aeval_X] at hch
    exact hch
  obtain ⟨u, hu_eq⟩ := hc0
  have hright : A * (-((u⁻¹ : Rˣ) : R) • Polynomial.aeval A q) = 1 := by
    calc A * (-((u⁻¹ : Rˣ) : R) • Polynomial.aeval A q)
        = (-((u⁻¹ : Rˣ) : R)) • (A * Polynomial.aeval A q) := by
            rw [Matrix.mul_smul]
      _ = (-((u⁻¹ : Rˣ) : R)) • (-(d • (1 : Matrix (Fin n) (Fin n) R))) := by
            rw [eq_neg_of_add_eq_zero_right haeval]
      _ = (((u⁻¹ : Rˣ) : R) * d) • (1 : Matrix (Fin n) (Fin n) R) := by
            rw [smul_neg, neg_smul, neg_neg, smul_smul]
      _ = 1 := by
            rw [← hu_eq, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  rw [Matrix.inv_eq_right_inv hright]
  exact (hA.aeval q).smul _

/-- Real nonnegativity of the DFT eigenvalues and explicit DFT diagonalization of
`CFC.sqrt (rowCirculant a)` for a complex positive semidefinite row-circulant matrix. -/
theorem cfc_sqrt_rowCirculant_eq_dftMatrix_mul_diagonal {n : ℕ} {a : Fin n → ℂ}
    (hpsd : (rowCirculant a).PosSemidef) :
    (∀ m : Fin n, (dftCirculantEigenvalue a m).im = 0 ∧
        0 ≤ (dftCirculantEigenvalue a m).re) ∧
      CFC.sqrt (rowCirculant a) =
        dftMatrix n *
          diagonal (fun m ↦
            ((Real.sqrt (RCLike.re (dftCirculantEigenvalue a m)) : ℝ) : ℂ)) *
          (dftMatrix n)ᴴ := by
  cases n with
  | zero =>
    refine ⟨fun m ↦ Fin.elim0 m, ?_⟩
    ext i; exact Fin.elim0 i
  | succ p =>
    set F := dftMatrix (p + 1)
    have hF'F : Fᴴ * F = 1 := mem_unitaryGroup_iff'.mp (dftMatrix_mem_unitaryGroup (p + 1))
    have hAeq : rowCirculant a = F * diagonal (dftCirculantEigenvalue a) * Fᴴ :=
      rowCirculant_eq_dftMatrix_diag a
    have hD_eq : diagonal (dftCirculantEigenvalue a) = Fᴴ * rowCirculant a * F := by
      calc diagonal (dftCirculantEigenvalue a)
          = (Fᴴ * F) * diagonal (dftCirculantEigenvalue a) * (Fᴴ * F) := by
              rw [hF'F, Matrix.one_mul, Matrix.mul_one]
        _ = Fᴴ * (F * diagonal (dftCirculantEigenvalue a) * Fᴴ) * F := by
              simp only [Matrix.mul_assoc]
        _ = Fᴴ * rowCirculant a * F := by rw [hAeq]
    have hD_psd : (diagonal (dftCirculantEigenvalue a)).PosSemidef := by
      rw [hD_eq]
      exact hpsd.conjTranspose_mul_mul_same F
    have hEig_nonneg : ∀ m : Fin (p + 1), 0 ≤ dftCirculantEigenvalue a m := fun m ↦ by
      simpa using hD_psd.diag_nonneg (i := m)
    have hEig_re_nonneg : ∀ m : Fin (p + 1), 0 ≤ RCLike.re (dftCirculantEigenvalue a m) :=
      fun m ↦ (RCLike.nonneg_iff.mp (hEig_nonneg m)).1
    have hEig_re_im : ∀ m : Fin (p + 1),
        (dftCirculantEigenvalue a m).im = 0 ∧ 0 ≤ (dftCirculantEigenvalue a m).re :=
      fun m ↦ ⟨(Complex.nonneg_iff.mp (hEig_nonneg m)).2.symm, hEig_re_nonneg m⟩
    have hEig_eq : ∀ m : Fin (p + 1),
        ((RCLike.re (dftCirculantEigenvalue a m) : ℝ) : ℂ) = dftCirculantEigenvalue a m :=
      fun m ↦ by
        rw [RCLike.ext_iff]
        exact ⟨by simp, by simpa using (RCLike.nonneg_iff.mp (hEig_nonneg m)).2.symm⟩
    set S : Matrix (Fin (p + 1)) (Fin (p + 1)) ℂ :=
      F * diagonal (fun m ↦
        ((Real.sqrt (RCLike.re (dftCirculantEigenvalue a m)) : ℝ) : ℂ)) * Fᴴ
    have hS_psd : S.PosSemidef := by
      have hdiag : (diagonal fun m ↦
          ((Real.sqrt (RCLike.re (dftCirculantEigenvalue a m)) : ℝ) : ℂ)).PosSemidef :=
        PosSemidef.diagonal fun m ↦ RCLike.nonneg_iff.mpr
          ⟨by simp [Real.sqrt_nonneg], by simp⟩
      simpa only [S, Matrix.mul_assoc] using hdiag.mul_mul_conjTranspose_same F
    have hSS : S * S = rowCirculant a := by
      calc S * S
          = F * (diagonal (fun m ↦
                ((Real.sqrt (RCLike.re (dftCirculantEigenvalue a m)) : ℝ) : ℂ)) *
              (Fᴴ * F) *
              diagonal (fun m ↦
                ((Real.sqrt (RCLike.re (dftCirculantEigenvalue a m)) : ℝ) : ℂ))) * Fᴴ := by
              simp only [S, Matrix.mul_assoc]
        _ = F * diagonal (dftCirculantEigenvalue a) * Fᴴ := by
              rw [hF'F, Matrix.mul_one, diagonal_mul_diagonal]
              refine congrArg (fun D ↦ F * D * Fᴴ) ?_
              congr 1
              funext m
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hEig_re_nonneg m), hEig_eq m]
        _ = rowCirculant a := hAeq.symm
    exact ⟨hEig_re_im, CFC.sqrt_unique hSS hS_psd.nonneg⟩

private lemma posSemidef_map_ringHom {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.PosSemidef) (φ : 𝕜 →+* ℂ)
    (hstar : ∀ x, φ (star x) = star (φ x)) : (M.map φ).PosSemidef := by
  have hsqrt_sq : (CFC.sqrt M)ᴴ * CFC.sqrt M = M := by
    have hh := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian
    rw [hh.eq, CFC.sqrt_mul_sqrt_self M hM.nonneg]
  have hmap_mul : (CFC.sqrt M * CFC.sqrt M).map φ = (CFC.sqrt M).map φ * (CFC.sqrt M).map φ := by
    simp only [← RingHom.mapMatrix_apply, map_mul]
  have hstar_map : ((CFC.sqrt M).map φ)ᴴ = (CFC.sqrt M).map φ := by
    have hh := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def, ← hstar]
    exact congrArg φ (congrFun (congrFun hh.eq i) j)
  have hfac : M.map φ = ((CFC.sqrt M).map φ)ᴴ * (CFC.sqrt M).map φ := by
    rw [hstar_map, ← hmap_mul]
    congr 1
    exact hsqrt_sq.symm.trans (by rw [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian.eq])
  rw [hfac]
  exact posSemidef_conjTranspose_mul_self _

private lemma isRowCirculant_cfc_sqrt_of_hom {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsRowCirculant) (hpsd : A.PosSemidef)
    (φ : 𝕜 →+* ℂ) (hstar : ∀ x, φ (star x) = star (φ x)) (hinj : Function.Injective φ) :
    (CFC.sqrt A).IsRowCirculant := by
  have hS_psd : (CFC.sqrt A).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)
  have hS_map_psd : ((CFC.sqrt A).map φ).PosSemidef := posSemidef_map_ringHom hS_psd φ hstar
  have hS_map_sq : (CFC.sqrt A).map φ * (CFC.sqrt A).map φ = A.map φ := by
    rw [← RingHom.mapMatrix_apply φ (CFC.sqrt A), ← map_mul,
      CFC.sqrt_mul_sqrt_self A hpsd.nonneg, RingHom.mapMatrix_apply]
  have hsqrt_comm : (CFC.sqrt A).map φ = CFC.sqrt (A.map φ) :=
    (CFC.sqrt_unique hS_map_sq hS_map_psd.nonneg).symm
  obtain ⟨c, hc⟩ := hA.map φ
  have hmap_circ : ((CFC.sqrt A).map φ).IsRowCirculant := by
    rw [hsqrt_comm, hc, (cfc_sqrt_rowCirculant_eq_dftMatrix_mul_diagonal
      (hc ▸ posSemidef_map_ringHom hpsd φ hstar)).2]
    exact isRowCirculant_dftMatrix_mul_diagonal _
  exact isRowCirculant_of_map_injective hinj hmap_circ

/-- For any positive semidefinite row-circulant matrix `A` over `[RCLike 𝕜]` (`ℝ` or `ℂ`),
`CFC.sqrt A` is row-circulant. -/
theorem IsRowCirculant.cfc_sqrt {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsRowCirculant) (hpsd : A.PosSemidef) :
    (CFC.sqrt A).IsRowCirculant := by
  rcases RCLike.I_mul_I_ax (K := 𝕜) with hI | hII
  · have him : ∀ z : 𝕜, RCLike.im z = 0 := fun z ↦ by
      have := RCLike.mul_im_I_ax z
      simpa [hI] using this.symm
    let φ : 𝕜 →+* ℂ :=
      { toFun := fun z ↦ (RCLike.re z : ℂ)
        map_zero' := by simp
        map_one' := by simp
        map_add' := fun x y ↦ by simp
        map_mul' := fun x y ↦ by simp [RCLike.mul_re, him x, him y] }
    have hstar : ∀ x, φ (star x) = star (φ x) := fun x ↦ by simp [φ, RCLike.star_def]
    have hinj : Function.Injective φ := fun x y hxy ↦
      RCLike.ext (Complex.ofReal_injective hxy) (by rw [him x, him y])
    exact isRowCirculant_cfc_sqrt_of_hom hA hpsd φ hstar hinj
  · let φ : 𝕜 →+* ℂ :=
      { toFun := fun z ↦ (RCLike.re z : ℂ) + (RCLike.im z : ℂ) * Complex.I
        map_zero' := by simp
        map_one' := by simp
        map_add' := fun x y ↦ by simp only [map_add, Complex.ofReal_add]; ring
        map_mul' := fun x y ↦ by
          simp only [RCLike.mul_re, RCLike.mul_im]
          calc ((RCLike.re x * RCLike.re y - RCLike.im x * RCLike.im y : ℝ) : ℂ) +
                ((RCLike.re x * RCLike.im y + RCLike.im x * RCLike.re y : ℝ) : ℂ) * Complex.I
              = (RCLike.re x : ℂ) * (RCLike.re y : ℂ) +
                  (RCLike.im x : ℂ) * (RCLike.im y : ℂ) * (Complex.I * Complex.I) +
                  ((RCLike.re x : ℂ) * (RCLike.im y : ℂ) +
                    (RCLike.im x : ℂ) * (RCLike.re y : ℂ)) * Complex.I := by
                  push_cast; rw [Complex.I_mul_I]; ring
            _ = ((RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I) *
                  ((RCLike.re y : ℂ) + (RCLike.im y : ℂ) * Complex.I) := by ring }
    have hstar : ∀ x, φ (star x) = star (φ x) := fun x ↦ by
      simp [φ, RCLike.star_def, RCLike.conj_re, RCLike.conj_im]
    have hinj : Function.Injective φ := fun x y hxy ↦ by
      have hre : RCLike.re x = RCLike.re y := by simpa [φ] using congrArg Complex.re hxy
      have him : RCLike.im x = RCLike.im y := by simpa [φ] using congrArg Complex.im hxy
      exact RCLike.ext hre him
    exact isRowCirculant_cfc_sqrt_of_hom hA hpsd φ hstar hinj

/-- For any positive definite row-circulant matrix `A` over `[RCLike 𝕜]`, `(CFC.sqrt A)⁻¹` is
row-circulant. -/
theorem IsRowCirculant.inv_cfc_sqrt {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsRowCirculant) (hpd : A.PosDef) :
    (CFC.sqrt A)⁻¹.IsRowCirculant :=
  (hA.cfc_sqrt hpd.posSemidef).inv (hpd.isStrictlyPositive.isUnit_cfcSqrt A)

/-- For any positive definite row-circulant matrix `A` over `[RCLike 𝕜]`, `CFC.sqrt A⁻¹` is
row-circulant. -/
theorem IsRowCirculant.cfc_sqrt_inv {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsRowCirculant) (hpd : A.PosDef) :
    (CFC.sqrt A⁻¹).IsRowCirculant :=
  (hA.inv hpd.isUnit).cfc_sqrt hpd.inv.posSemidef

end DFTSpectralClosure

/-! ### 3. Haben's PSD Row-Sum / `ℓ_∞` Operator-Norm Sandwich -/

section HabenSandwich

open scoped Matrix.Norms.Operator

/-- **Haben's lower bound**: for any real positive-semidefinite matrix `M` on a nonempty finite
index type `p`, the average entry sum `(card p)⁻¹ ∑_{i, j} M i j` is at most
`hM.isHermitian.maxEigenvalue`. -/
theorem PosSemidef.sum_div_card_le_maxEigenvalue {p : Type*} [Fintype p] [DecidableEq p]
    [Nonempty p] {M : Matrix p p ℝ} (hM : M.PosSemidef) :
    (Fintype.card p : ℝ)⁻¹ * ∑ i : p, ∑ j : p, M i j ≤ hM.isHermitian.maxEigenvalue := by
  let ones : p → ℝ := fun _ ↦ 1
  have hquad := hM.isHermitian.dotProduct_le_maxEigenvalue_mul ones
  have hlhs : ones ⬝ᵥ M *ᵥ ones = ∑ i : p, ∑ j : p, M i j := by
    simp [ones, dotProduct, Matrix.mulVec]
  have hrhs : ones ⬝ᵥ ones = (Fintype.card p : ℝ) := by
    simp [ones, dotProduct]
  rw [hlhs, hrhs] at hquad
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  linarith

/-- **Haben's upper bound**: for any real positive-semidefinite matrix `M` on a nonempty finite
index type `p`, `hM.isHermitian.maxEigenvalue ≤ ‖M‖` in the `ℓ_∞` operator norm
(`Matrix.Norms.Operator`). -/
theorem PosSemidef.maxEigenvalue_le_linfty_opNorm {p : Type*} [Fintype p] [DecidableEq p]
    [Nonempty p] {M : Matrix p p ℝ} (hM : M.PosSemidef) :
    hM.isHermitian.maxEigenvalue ≤ ‖M‖ := by
  obtain ⟨k, hk⟩ := hM.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  let v : p → ℝ := (hM.isHermitian.eigenvectorBasis k).ofLp
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h1 := hM.isHermitian.eigenvectorBasis.norm_eq_one k
    rw [show hM.isHermitian.eigenvectorBasis k = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at h1
    exact zero_ne_one h1
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have heig_nonneg : 0 ≤ hM.isHermitian.maxEigenvalue := by
    rw [← hk]
    exact hM.eigenvalues_nonneg k
  have hmul : M *ᵥ v = hM.isHermitian.maxEigenvalue • v := by
    simpa only [v, hk, RCLike.real_smul_eq_coe_smul, id_eq] using
      hM.isHermitian.mulVec_eigenvectorBasis k
  have hle := linfty_opNorm_mulVec M v
  rw [hmul, norm_smul, Real.norm_of_nonneg heig_nonneg] at hle
  exact le_of_mul_le_mul_right hle hv_norm_pos

private lemma sum_row_eq_sum_row_zero_of_isRowCirculant {R : Type*} [AddCommMonoid R] {p : ℕ}
    [NeZero p] {M : Matrix (Fin p) (Fin p) R} (hC : M.IsRowCirculant) (i : Fin p) :
    ∑ j : Fin p, M i j = ∑ j : Fin p, M 0 j := by
  rcases hC with ⟨a, rfl⟩
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
  simp only [rowCirculant_apply, Equiv.subRight_apply, sub_zero]

/-- For an entrywise nonnegative row-circulant real PSD matrix `M` (`[NeZero p]`), Haben's
sandwich collapses to equality: `(p : ℝ)⁻¹ * ∑ i, ∑ j, M i j = ‖M‖` in `Matrix.Norms.Operator`. -/
theorem PosSemidef.sum_div_card_eq_linfty_opNorm_of_isRowCirculant {p : ℕ} [NeZero p]
    {M : Matrix (Fin p) (Fin p) ℝ} (_hM : M.PosSemidef) (hC : M.IsRowCirculant)
    (hpos : ∀ i j, 0 ≤ M i j) :
    (p : ℝ)⁻¹ * ∑ i : Fin p, ∑ j : Fin p, M i j = ‖M‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hsum : (p : ℝ)⁻¹ * ∑ i : Fin p, ∑ j : Fin p, M i j = ∑ j : Fin p, M 0 j := by
    have hrow : ∑ i : Fin p, ∑ j : Fin p, M i j = (p : ℝ) * ∑ j : Fin p, M 0 j := by
      simp_rw [sum_row_eq_sum_row_zero_of_isRowCirculant hC]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hrow, inv_mul_cancel_left₀ hp_pos.ne']
  have hnorm : ‖M‖ = ∑ j : Fin p, M 0 j := by
    rw [linfty_opNorm_def]
    have hrow_nn : ∀ i : Fin p, ∑ j : Fin p, ‖M i j‖₊ =
        (⟨∑ j : Fin p, M 0 j, Finset.sum_nonneg fun j _ ↦ hpos 0 j⟩ : NNReal) := fun i ↦ by
      ext
      simp only [NNReal.coe_sum, coe_nnNorm, Real.norm_of_nonneg (hpos i _)]
      exact sum_row_eq_sum_row_zero_of_isRowCirculant hC i
    have hsup : Finset.univ.sup (fun i : Fin p ↦ ∑ j : Fin p, ‖M i j‖₊) =
        ⟨∑ j : Fin p, M 0 j, Finset.sum_nonneg fun j _ ↦ hpos 0 j⟩ :=
      le_antisymm (Finset.sup_le fun i _ ↦ (hrow_nn i).le)
        ((hrow_nn 0).symm.le.trans
          (Finset.le_sup (f := fun i : Fin p ↦ ∑ j : Fin p, ‖M i j‖₊)
            (Finset.mem_univ (0 : Fin p))))
    rw [hsup]
    rfl
  rw [hsum, hnorm]

/-- Under the hypotheses of
`PosSemidef.sum_div_card_eq_linfty_opNorm_of_isRowCirculant`, the average entry sum equals
`hM.isHermitian.maxEigenvalue`. -/
theorem PosSemidef.sum_div_card_eq_maxEigenvalue_of_isRowCirculant {p : ℕ} [NeZero p]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) (hC : M.IsRowCirculant)
    (hpos : ∀ i j, 0 ≤ M i j) :
    (p : ℝ)⁻¹ * ∑ i : Fin p, ∑ j : Fin p, M i j = hM.isHermitian.maxEigenvalue := by
  have hlo : (p : ℝ)⁻¹ * ∑ i : Fin p, ∑ j : Fin p, M i j ≤ hM.isHermitian.maxEigenvalue := by
    simpa only [Fintype.card_fin] using hM.sum_div_card_le_maxEigenvalue
  have hhi : hM.isHermitian.maxEigenvalue ≤ ‖M‖ := hM.maxEigenvalue_le_linfty_opNorm
  rw [← hM.sum_div_card_eq_linfty_opNorm_of_isRowCirculant hC hpos] at hhi
  exact le_antisymm hlo hhi

/-- Under the hypotheses of
`PosSemidef.sum_div_card_eq_linfty_opNorm_of_isRowCirculant`,
`hM.isHermitian.maxEigenvalue` equals `‖M‖` in `Matrix.Norms.Operator`. -/
theorem PosSemidef.maxEigenvalue_eq_linfty_opNorm_of_isRowCirculant {p : ℕ} [NeZero p]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosSemidef) (hC : M.IsRowCirculant)
    (hpos : ∀ i j, 0 ≤ M i j) :
    hM.isHermitian.maxEigenvalue = ‖M‖ :=
  (hM.sum_div_card_eq_maxEigenvalue_of_isRowCirculant hC hpos).symm.trans
    (hM.sum_div_card_eq_linfty_opNorm_of_isRowCirculant hC hpos)

/-- Under `IsRowCirculant`, the average entry sum `(p : ℝ)⁻¹ * ∑ i, ∑ j, M i j` equals the
first row sum `∑ j, M 0 j`. -/
theorem PosSemidef.sum_div_card_eq_sum_row_zero_of_isRowCirculant {p : ℕ} [NeZero p]
    {M : Matrix (Fin p) (Fin p) ℝ} (_hM : M.PosSemidef) (hC : M.IsRowCirculant) :
    (p : ℝ)⁻¹ * ∑ i : Fin p, ∑ j : Fin p, M i j = ∑ j : Fin p, M 0 j := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hrow : ∑ i : Fin p, ∑ j : Fin p, M i j = (p : ℝ) * ∑ j : Fin p, M 0 j := by
    simp_rw [sum_row_eq_sum_row_zero_of_isRowCirculant hC]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hrow, inv_mul_cancel_left₀ hp_pos.ne']

end HabenSandwich

/-! ### 4. Rectangular Gram Eigenvalue Equality -/

section RectangularGram

/-- **Rectangular Gram eigenvalue equality**: if `card p ≤ card q`, then for every
`i : Fin (card p)`, the `i`-th largest eigenvalue of `Hᴴ * H` equals the `i`-th largest
eigenvalue of `H * Hᴴ`. -/
theorem eigenvalues₀_conjTranspose_mul_self_castLE {𝕜 p q : Type*} [RCLike 𝕜]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (H : Matrix p q 𝕜) (hcard : Fintype.card p ≤ Fintype.card q) (i : Fin (Fintype.card p)) :
    (isHermitian_conjTranspose_mul_self H).eigenvalues₀ (Fin.castLE hcard i) =
      (isHermitian_mul_conjTranspose_self H).eigenvalues₀ i := by
  rw [eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues,
    eigenvalues₀_mul_conjTranspose_self_eq_sq_singularValues, Fin.val_castLE]

/-- **Rectangular Gram zero tail**: for `H : Matrix p q 𝕜`, every decreasing eigenvalue of
`Hᴴ * H` at index `j ≥ card p` vanishes. -/
theorem eigenvalues₀_conjTranspose_mul_self_eq_zero_of_le {𝕜 p q : Type*} [RCLike 𝕜]
    [Fintype p] [Fintype q] [DecidableEq q]
    (H : Matrix p q 𝕜) (j : Fin (Fintype.card q)) (hj : Fintype.card p ≤ j.val) :
    (isHermitian_conjTranspose_mul_self H).eigenvalues₀ j = 0 :=
  (posSemidef_conjTranspose_mul_self H).eigenvalues₀_eq_zero_of_rank_le
    ((rank_conjTranspose_mul_self H).trans_le H.rank_le_card_height) j hj

/-- **Symmetric rectangular Gram eigenvalue equality**: if `card q ≤ card p`, then for every
`j : Fin (card q)`, the `j`-th largest eigenvalue of `H * Hᴴ` equals the `j`-th largest
eigenvalue of `Hᴴ * H`. -/
theorem eigenvalues₀_mul_conjTranspose_self_castLE {𝕜 p q : Type*} [RCLike 𝕜]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    (H : Matrix p q 𝕜) (hcard : Fintype.card q ≤ Fintype.card p) (j : Fin (Fintype.card q)) :
    (isHermitian_mul_conjTranspose_self H).eigenvalues₀ (Fin.castLE hcard j) =
      (isHermitian_conjTranspose_mul_self H).eigenvalues₀ j := by
  rw [eigenvalues₀_mul_conjTranspose_self_eq_sq_singularValues,
    eigenvalues₀_conjTranspose_mul_self_eq_sq_singularValues, Fin.val_castLE]

/-- **Symmetric rectangular Gram zero tail**: for `H : Matrix p q 𝕜`, every decreasing eigenvalue
of `H * Hᴴ` at index `i ≥ card q` vanishes. -/
theorem eigenvalues₀_mul_conjTranspose_self_eq_zero_of_le {𝕜 p q : Type*} [RCLike 𝕜]
    [Fintype p] [DecidableEq p] [Fintype q]
    (H : Matrix p q 𝕜) (i : Fin (Fintype.card p)) (hi : Fintype.card q ≤ i.val) :
    (isHermitian_mul_conjTranspose_self H).eigenvalues₀ i = 0 :=
  (posSemidef_self_mul_conjTranspose H).eigenvalues₀_eq_zero_of_rank_le
    ((rank_self_mul_conjTranspose H).trans_le H.rank_le_card_width) i hi

/-- **Largest eigenvalue equality for rectangular Gram matrices**: for any `H : Matrix p q 𝕜`
between nonempty finite index types, `λ_max(H * Hᴴ) = λ_max(Hᴴ * H)`. -/
theorem maxEigenvalue_mul_conjTranspose_self_eq {𝕜 p q : Type*} [RCLike 𝕜]
    [Fintype p] [DecidableEq p] [Nonempty p] [Fintype q] [DecidableEq q] [Nonempty q]
    (H : Matrix p q 𝕜) :
    (isHermitian_mul_conjTranspose_self H).maxEigenvalue =
      (isHermitian_conjTranspose_mul_self H).maxEigenvalue := by
  rw [IsHermitian.maxEigenvalue_def, IsHermitian.maxEigenvalue_def]
  rcases le_total (Fintype.card p) (Fintype.card q) with hle | hle
  · exact (eigenvalues₀_conjTranspose_mul_self_castLE H hle ⟨0, Fintype.card_pos⟩).symm
  · exact eigenvalues₀_mul_conjTranspose_self_castLE H hle ⟨0, Fintype.card_pos⟩

end RectangularGram

/-! ### 5. Concrete `Fin 3` and `Fin 2 × Fin 4` Witnesses -/

section Witnesses

/-- **Concrete `Fin 3` circulant PD closure and Haben equality witness**:
`A = rowCirculant ![2, 1, 1]` is positive definite with
`A⁻¹ = rowCirculant ![3 / 4, -1 / 4, -1 / 4]` and `CFC.sqrt A = rowCirculant ![4 / 3, 1 / 3, 1 / 3]`
(all row-circulant), and attains Haben's sandwich equality
`(3 : ℝ)⁻¹ * ∑ i, ∑ j, A i j = 4 = λ_max(A) = ‖A‖` in `Matrix.Norms.Operator`. -/
theorem circulant_pd_closure_and_haben_witness_fin_three :
    let A : Matrix (Fin 3) (Fin 3) ℝ := rowCirculant ![2, 1, 1]
    ∃ hA : A.PosDef,
      A.IsRowCirculant ∧
      A⁻¹.IsRowCirculant ∧
      (CFC.sqrt A).IsRowCirculant ∧
      (CFC.sqrt A)⁻¹.IsRowCirculant ∧
      (CFC.sqrt A⁻¹).IsRowCirculant ∧
      A⁻¹ = rowCirculant ![3 / 4, -1 / 4, -1 / 4] ∧
      CFC.sqrt A = rowCirculant ![4 / 3, 1 / 3, 1 / 3] ∧
      open scoped Matrix.Norms.Operator in
        ((3 : ℝ)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, A i j = 4 ∧
          hA.isHermitian.maxEigenvalue = 4 ∧
          ‖A‖ = 4) := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℝ := rowCirculant ![2, 1, 1]
  have hA_circ : A.IsRowCirculant := isRowCirculant_rowCirculant _
  have hA_symm : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, rowCirculant_apply]
  have hA_pd : A.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos hA_symm fun x hx ↦ ?_
    have hq : x ⬝ᵥ A *ᵥ x =
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (x 0 + x 1 + x 2) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, A, rowCirculant_apply]
      norm_num
      ring
    have hsum_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      by_contra hle
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
    rw [star_trivial, hq]
    linarith [sq_nonneg (x 0 + x 1 + x 2)]
  have hA_inv : A⁻¹ = rowCirculant ![3 / 4, -1 / 4, -1 / 4] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three, rowCirculant_apply] <;> norm_num
  let S : Matrix (Fin 3) (Fin 3) ℝ := rowCirculant ![4 / 3, 1 / 3, 1 / 3]
  have hS_symm : S.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, rowCirculant_apply]
  have hS_psd : S.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hS_symm fun x ↦ ?_
    have hq : x ⬝ᵥ S *ᵥ x =
        (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + (1 / 3 : ℝ) * (x 0 + x 1 + x 2) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, S, rowCirculant_apply]
      norm_num
      ring
    rw [star_trivial, hq]
    positivity
  have hSS : S * S = A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, S, Matrix.mul_apply, Fin.sum_univ_three, rowCirculant_apply] <;> norm_num
  have hsqrt : CFC.sqrt A = S := CFC.sqrt_unique hSS hS_psd.nonneg
  have hsum4 : (3 : ℝ)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, A i j = 4 := by
    simpa only [Nat.cast_ofNat] using
      (hA_pd.posSemidef.sum_div_card_eq_sum_row_zero_of_isRowCirculant hA_circ).trans (by
        simp [A, Fin.sum_univ_three, rowCirculant_apply]; norm_num)
  have hpos_entries : ∀ i j : Fin 3, 0 ≤ A i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [A, rowCirculant_apply]
  have hmax4 : hA_pd.isHermitian.maxEigenvalue = 4 := by
    open scoped Matrix.Norms.Operator in
    have h :=
      hA_pd.posSemidef.sum_div_card_eq_maxEigenvalue_of_isRowCirculant hA_circ hpos_entries
    simpa only [Nat.cast_ofNat, hsum4] using h.symm
  have hnorm4 : open scoped Matrix.Norms.Operator in ‖A‖ = 4 := by
    open scoped Matrix.Norms.Operator in
    have h :=
      hA_pd.posSemidef.sum_div_card_eq_linfty_opNorm_of_isRowCirculant hA_circ hpos_entries
    simpa only [Nat.cast_ofNat, hsum4] using h.symm
  exact ⟨hA_pd, hA_circ, hA_circ.inv hA_pd.isUnit, hA_circ.cfc_sqrt hA_pd.posSemidef,
    hA_circ.inv_cfc_sqrt hA_pd, hA_circ.cfc_sqrt_inv hA_pd, hA_inv, hsqrt,
    hsum4, hmax4, hnorm4⟩

/-- **Concrete `Fin 3` Haben strict-gap witness**: `B = rowCirculant ![2, -1, -1]` is row-circulant
and positive semidefinite with negative off-diagonal entries, and exhibits strict inequalities at
both ends of Haben's sandwich: `(3 : ℝ)⁻¹ * ∑ i, ∑ j, B i j = 0 < 3 = λ_max(B) < 4 = ‖B‖` in
`Matrix.Norms.Operator`. -/
theorem circulant_haben_strict_gap_witness_fin_three :
    let B : Matrix (Fin 3) (Fin 3) ℝ := rowCirculant ![2, -1, -1]
    ∃ hB : B.PosSemidef,
      B.IsRowCirculant ∧
      (¬ ∀ i j : Fin 3, 0 ≤ B i j) ∧
      open scoped Matrix.Norms.Operator in
        ((3 : ℝ)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, B i j = 0 ∧
          hB.isHermitian.maxEigenvalue = 3 ∧
          ‖B‖ = 4 ∧
          (3 : ℝ)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, B i j < hB.isHermitian.maxEigenvalue ∧
          hB.isHermitian.maxEigenvalue < ‖B‖) := by
  dsimp only
  let B : Matrix (Fin 3) (Fin 3) ℝ := rowCirculant ![2, -1, -1]
  have hB_circ : B.IsRowCirculant := isRowCirculant_rowCirculant _
  have hB_symm : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, rowCirculant_apply]
  have hB_psd : B.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg hB_symm fun x ↦ ?_
    have hq : x ⬝ᵥ B *ᵥ x =
        (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, B, rowCirculant_apply]
      norm_num
      ring
    rw [star_trivial, hq]
    positivity
  have hnot_nonneg : ¬ ∀ i j : Fin 3, 0 ≤ B i j := fun h ↦ by
    have h01 := h 0 1
    simp [B, rowCirculant_apply] at h01
    norm_num at h01
  have hsum0 : (3 : ℝ)⁻¹ * ∑ i : Fin 3, ∑ j : Fin 3, B i j = 0 := by
    simpa only [Nat.cast_ofNat] using
      (hB_psd.sum_div_card_eq_sum_row_zero_of_isRowCirculant hB_circ).trans (by
        simp [B, Fin.sum_univ_three, rowCirculant_apply]; norm_num)
  have hmax3 : hB_psd.isHermitian.maxEigenvalue = 3 := by
    have hlo : 3 ≤ hB_psd.isHermitian.maxEigenvalue := by
      let v : Fin 3 → ℝ := ![1, -1, 0]
      have hq := hB_psd.isHermitian.dotProduct_le_maxEigenvalue_mul v
      have hv_dot : v ⬝ᵥ v = 2 := by simp [v, dotProduct, Fin.sum_univ_three]; norm_num
      have hv_quad : v ⬝ᵥ B *ᵥ v = 6 := by
        simp [v, B, dotProduct, Matrix.mulVec, Fin.sum_univ_three, rowCirculant_apply]; norm_num
      rw [hv_dot, hv_quad] at hq
      linarith
    have hhi : hB_psd.isHermitian.maxEigenvalue ≤ 3 := by
      obtain ⟨k, hk⟩ := hB_psd.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
      let v : Fin 3 → ℝ := (hB_psd.isHermitian.eigenvectorBasis k).ofLp
      have hv_norm : ‖hB_psd.isHermitian.eigenvectorBasis k‖ = 1 :=
        hB_psd.isHermitian.eigenvectorBasis.norm_eq_one k
      have hv_dot : v ⬝ᵥ v = 1 := by
        have hsq : ‖hB_psd.isHermitian.eigenvectorBasis k‖ ^ 2 = v ⬝ᵥ v := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [v, dotProduct, Real.norm_eq_abs, sq]
        simpa [hv_norm] using hsq.symm
      have hv_eig : B *ᵥ v = hB_psd.isHermitian.maxEigenvalue • v := by
        simpa only [v, hk, RCLike.real_smul_eq_coe_smul, id_eq] using
          hB_psd.isHermitian.mulVec_eigenvectorBasis k
      have hquad : v ⬝ᵥ B *ᵥ v =
          3 * (v ⬝ᵥ v) - (v 0 + v 1 + v 2) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, B, rowCirculant_apply]
        norm_num
        ring
      rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one] at hquad
      linarith [sq_nonneg (v 0 + v 1 + v 2)]
    exact le_antisymm hhi hlo
  have hnorm4 : open scoped Matrix.Norms.Operator in ‖B‖ = 4 := by
    open scoped Matrix.Norms.Operator in
    rw [linfty_opNorm_def]
    have hrow : ∀ i : Fin 3, ∑ j : Fin 3, ‖B i j‖₊ = (4 : NNReal) := fun i ↦ by
      ext
      fin_cases i <;> simp [B, Fin.sum_univ_three, rowCirculant_apply] <;> norm_num
    have hsup : Finset.univ.sup (fun i : Fin 3 ↦ ∑ j : Fin 3, ‖B i j‖₊) = (4 : NNReal) :=
      le_antisymm (Finset.sup_le fun i _ ↦ (hrow i).le)
        ((hrow 0).symm.le.trans
          (Finset.le_sup (f := fun i : Fin 3 ↦ ∑ j : Fin 3, ‖B i j‖₊)
            (Finset.mem_univ (0 : Fin 3))))
    rw [hsup]
    norm_num
  refine ⟨hB_psd, hB_circ, hnot_nonneg, hsum0, hmax3, hnorm4, ?_, ?_⟩
  · rw [hsum0, hmax3]; norm_num
  · rw [hmax3, hnorm4]; norm_num

/-- **Concrete `2 × 4` rectangular Gram eigenvalue equality and zero-tail witness**:
for `H = ![![1, 1, 1, 1], ![1, -1, 0, 0]] : Matrix (Fin 2) (Fin 4) 𝕜`, `H * Hᴴ = diagonal ![4, 2]`,
`Hᴴ * H` has decreasing eigenvalues `(4, 2, 0, 0)`, and
`λ_max(H * Hᴴ) = λ_max(Hᴴ * H) = 4`. -/
theorem rectangular_gram_eigenvalues_witness_fin_two_four {𝕜 : Type*} [RCLike 𝕜] :
    let H : Matrix (Fin 2) (Fin 4) 𝕜 := Matrix.of ![![1, 1, 1, 1], ![1, -1, 0, 0]]
    H * Hᴴ = diagonal ![((4 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)] ∧
    (isHermitian_mul_conjTranspose_self H).eigenvalues₀ 0 = 4 ∧
    (isHermitian_mul_conjTranspose_self H).eigenvalues₀ 1 = 2 ∧
    (isHermitian_conjTranspose_mul_self H).eigenvalues₀ 0 = 4 ∧
    (isHermitian_conjTranspose_mul_self H).eigenvalues₀ 1 = 2 ∧
    (isHermitian_conjTranspose_mul_self H).eigenvalues₀ 2 = 0 ∧
    (isHermitian_conjTranspose_mul_self H).eigenvalues₀ 3 = 0 ∧
    (isHermitian_mul_conjTranspose_self H).maxEigenvalue = 4 ∧
    (isHermitian_conjTranspose_mul_self H).maxEigenvalue = 4 := by
  dsimp only
  let H : Matrix (Fin 2) (Fin 4) 𝕜 := Matrix.of ![![1, 1, 1, 1], ![1, -1, 0, 0]]
  have hHH : H * Hᴴ = diagonal ![((4 : ℝ) : 𝕜), ((2 : ℝ) : 𝕜)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_cast
  let d : Fin 2 → ℝ := ![4, 2]
  have hd_anti : Antitone d := fun i j hij ↦ by
    (fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢); norm_num
  have hcharB : (H * Hᴴ).charpoly =
      ∏ i : Fin (Fintype.card (Fin 2)), (Polynomial.X - Polynomial.C (d i : 𝕜)) := by
    rw [hHH, charpoly_diagonal]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    fin_cases i <;> simp [d]
  have heigB : (isHermitian_mul_conjTranspose_self H).eigenvalues₀ = d :=
    (isHermitian_mul_conjTranspose_self H).eigenvalues₀_eq_of_charpoly_eq hd_anti hcharB
  have hB0 : (isHermitian_mul_conjTranspose_self H).eigenvalues₀ 0 = 4 := by
    rw [heigB]; rfl
  have hB1 : (isHermitian_mul_conjTranspose_self H).eigenvalues₀ 1 = 2 := by
    rw [heigB]; rfl
  have hcard : Fintype.card (Fin 2) ≤ Fintype.card (Fin 4) := by decide
  have hA0 : (isHermitian_conjTranspose_mul_self H).eigenvalues₀ 0 = 4 := by
    convert (eigenvalues₀_conjTranspose_mul_self_castLE H hcard 0).trans hB0
    exact Fin.ext rfl
  have hA1 : (isHermitian_conjTranspose_mul_self H).eigenvalues₀ 1 = 2 := by
    convert (eigenvalues₀_conjTranspose_mul_self_castLE H hcard 1).trans hB1
    exact Fin.ext rfl
  have hA2 : (isHermitian_conjTranspose_mul_self H).eigenvalues₀ 2 = 0 :=
    eigenvalues₀_conjTranspose_mul_self_eq_zero_of_le H 2 (by decide)
  have hA3 : (isHermitian_conjTranspose_mul_self H).eigenvalues₀ 3 = 0 :=
    eigenvalues₀_conjTranspose_mul_self_eq_zero_of_le H 3 (by decide)
  have hmaxB : (isHermitian_mul_conjTranspose_self H).maxEigenvalue = 4 := by
    rw [IsHermitian.maxEigenvalue_def]
    exact hB0
  have hmaxA : (isHermitian_conjTranspose_mul_self H).maxEigenvalue = 4 := by
    rw [← maxEigenvalue_mul_conjTranspose_self_eq H]
    exact hmaxB
  exact ⟨hHH, hB0, hB1, hA0, hA1, hA2, hA3, hmaxB, hmaxA⟩

end Witnesses

end Matrix
