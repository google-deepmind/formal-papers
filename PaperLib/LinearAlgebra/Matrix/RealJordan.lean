module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.LinearCombination

/-!
# Real Jordan Canonical Form of Semisimple Real Matrices

Reusable theory of `2 × 2` real rotation-dilation blocks `Matrix.realJordanTwoBlock`, block-diagonal
real Jordan matrices `Matrix.realJordanSum` and `Matrix.realJordanFin`, explicit unitary complex
diagonalization via `Matrix.complexifyTwoBlockBasis` and `Matrix.realJordanUnitaryGL`, invariance of
minimal polynomials under complexification `ℝ ↪ ℂ`, equivalence between complex diagonalizability
`Matrix.IsComplexificationDiagonalizable` and semisimplicity `Module.End.IsSemisimple`, and the
Horn–Johnson real Jordan canonical form theorem for semisimple real matrices.

## Main declarations

* **Two-by-two blocks and unitary complexification (`Matrix`)**: `realJordanTwoBlock`,
  `transpose_realJordanTwoBlock`, `realJordanTwoBlock_add`, `realJordanTwoBlock_mul`,
  `commute_realJordanTwoBlock`, `commute_realJordanTwoBlock_transpose`, `det_realJordanTwoBlock`,
  `trace_realJordanTwoBlock`, `charpoly_realJordanTwoBlock`, `complexifyTwoBlockBasis`,
  `complexifyTwoBlockBasisInv`, `complexifyTwoBlockBasis_mul_inv`,
  `inv_mul_complexifyTwoBlockBasis`, `inv_mul_realJordanTwoBlock_mul`,
  `inv_mul_realJordanTwoBlock_neg_mul`, `inv_mul_transpose_realJordanTwoBlock_mul`.
* **Full `(r + 2l) × (r + 2l)` real Jordan form (`Matrix`)**: `realJordanIndexEquiv`,
  `realJordanSum`, `realJordanFin`, `transpose_realJordanSum`, `transpose_realJordanFin`,
  `realJordanFin_add`, `realJordanFin_mul`, `commute_realJordanFin`,
  `commute_realJordanFin_transpose`, `det_realJordanFin`, `trace_realJordanFin`,
  `realJordanEigenvalues`, `realJordanUnitary`, `realJordanUnitaryGL`,
  `inv_mul_realJordanFin_mul`, `inv_mul_transpose_realJordanFin_mul`,
  `inv_mul_realJordanFin_pow_mul`, `spectrum_map_ofReal_realJordanFin`.
* **Semisimplicity descent, Horn–Johnson theorem, and witnesses**:
  `Matrix.IsComplexificationDiagonalizable`, `Matrix.minpoly_map_ofReal`,
  `Matrix.isComplexificationDiagonalizable_iff_squarefree_minpoly`,
  `Matrix.isComplexificationDiagonalizable_iff_isSemisimple`,
  `Module.End.IsSemisimple.exists_basis_realJordanFin`,
  `Matrix.exists_realJordanFin_pos_of_isSemisimple`, `Matrix.exists_realJordanFin_of_isSemisimple`,
  `Matrix.exists_realJordanFin_of_isComplexificationDiagonalizable`,
  `Matrix.isComplexificationDiagonalizable_iff_exists_realJordanFin`,
  `Matrix.realJordanFin_fin3_witness`, `Matrix.not_isSemisimple_shearFinTwo`,
  `Matrix.not_isComplexificationDiagonalizable_shearFinTwo`,
  `Matrix.not_exists_realJordanFin_shearFinTwo`.

## References

* Wei Miao, Gong Cheng, Jr-Shin Li, *On Uniform Ensemble Controllability of Diagonalizable
  Linear Ensemble Systems*, arXiv:2112.14301 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped Matrix Kronecker Polynomial

namespace Matrix

/-! ### 1. Two-by-two real rotation-dilation blocks and unitary complexification -/

section TwoBlockNeg

variable {R : Type*} [Neg R]

/-- The `2 × 2` rotation-dilation real Jordan block `[[α, -ω], [ω, α]]`. -/
def realJordanTwoBlock (α ω : R) : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![α, -ω], ![ω, α]]

/-- Definitional expansion of `Matrix.realJordanTwoBlock`. -/
theorem realJordanTwoBlock_def (α ω : R) :
    realJordanTwoBlock α ω = Matrix.of ![![α, -ω], ![ω, α]] := rfl

@[simp, grind =] theorem realJordanTwoBlock_zero_zero (α ω : R) :
    realJordanTwoBlock α ω 0 0 = α := rfl

@[simp, grind =] theorem realJordanTwoBlock_zero_one (α ω : R) :
    realJordanTwoBlock α ω 0 1 = -ω := rfl

@[simp, grind =] theorem realJordanTwoBlock_one_zero (α ω : R) :
    realJordanTwoBlock α ω 1 0 = ω := rfl

@[simp, grind =] theorem realJordanTwoBlock_one_one (α ω : R) :
    realJordanTwoBlock α ω 1 1 = α := rfl

end TwoBlockNeg

section TwoBlockInvolutiveNeg

variable {R : Type*} [InvolutiveNeg R]

/-- Transposing `realJordanTwoBlock α ω` negates its off-diagonal frequency parameter `ω`. -/
@[simp, grind =] theorem transpose_realJordanTwoBlock (α ω : R) :
    (realJordanTwoBlock α ω)ᵀ = realJordanTwoBlock α (-ω) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

end TwoBlockInvolutiveNeg

section TwoBlockAddCommGroup
variable {R : Type*} [AddCommGroup R]

/-- Entrywise addition of `2 × 2` rotation-dilation blocks adds their parameters. -/
@[simp] theorem realJordanTwoBlock_add (α₁ ω₁ α₂ ω₂ : R) :
    realJordanTwoBlock α₁ ω₁ + realJordanTwoBlock α₂ ω₂ =
      realJordanTwoBlock (α₁ + α₂) (ω₁ + ω₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

@[simp] theorem realJordanTwoBlock_neg (α ω : R) :
    -realJordanTwoBlock α ω = realJordanTwoBlock (-α) (-ω) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
end TwoBlockAddCommGroup

section TwoBlockRing
variable {R : Type*} [Ring R]

@[simp] theorem realJordanTwoBlock_smul (c α ω : R) :
    c • realJordanTwoBlock α ω = realJordanTwoBlock (c * α) (c * ω) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Entrywise application of a ring homomorphism preserves `realJordanTwoBlock`. -/
@[simp] theorem map_realJordanTwoBlock {S : Type*} [Ring S] (f : R →+* S) (α ω : R) :
    (realJordanTwoBlock α ω).map f = realJordanTwoBlock (f α) (f ω) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Multiplication of `2 × 2` rotation-dilation blocks follows the complex multiplication law. -/
@[simp] theorem realJordanTwoBlock_mul (α₁ ω₁ α₂ ω₂ : R) :
    realJordanTwoBlock α₁ ω₁ * realJordanTwoBlock α₂ ω₂ =
      realJordanTwoBlock (α₁ * α₂ - ω₁ * ω₂) (α₁ * ω₂ + ω₁ * α₂) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg, add_comm]

/-- The trace of `realJordanTwoBlock α ω` equals `2 * α`. -/
@[simp, grind =] theorem trace_realJordanTwoBlock (α ω : R) :
    (realJordanTwoBlock α ω).trace = 2 * α := by simp [Matrix.trace, Fin.sum_univ_two, two_mul]
end TwoBlockRing

section TwoBlockCommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring, any two `2 × 2` rotation-dilation blocks commute. -/
theorem commute_realJordanTwoBlock (α₁ ω₁ α₂ ω₂ : R) :
    Commute (realJordanTwoBlock α₁ ω₁) (realJordanTwoBlock α₂ ω₂) := by
  rw [Commute, SemiconjBy, realJordanTwoBlock_mul, realJordanTwoBlock_mul]; congr 1 <;> ring

/-- Over a commutative ring, `realJordanTwoBlock α ω` commutes with `realJordanTwoBlock α (-ω)`. -/
theorem commute_realJordanTwoBlock_neg (α ω : R) :
    Commute (realJordanTwoBlock α ω) (realJordanTwoBlock α (-ω)) :=
  commute_realJordanTwoBlock α ω α (-ω)

/-- Over a commutative ring, `realJordanTwoBlock α ω` is normal with respect to transposition. -/
theorem commute_realJordanTwoBlock_transpose (α ω : R) :
    Commute (realJordanTwoBlock α ω) (realJordanTwoBlock α ω)ᵀ := by
  rw [transpose_realJordanTwoBlock]; exact commute_realJordanTwoBlock_neg α ω

/-- The determinant of `realJordanTwoBlock α ω` equals `α ^ 2 + ω ^ 2`. -/
@[simp, grind =] theorem det_realJordanTwoBlock (α ω : R) :
    (realJordanTwoBlock α ω).det = α ^ 2 + ω ^ 2 := by
  rw [realJordanTwoBlock_def, Matrix.det_fin_two_of]; ring

/-- The characteristic polynomial of `realJordanTwoBlock α ω` is
`X ^ 2 - C (2 * α) * X + C (α ^ 2 + ω ^ 2)`. -/
theorem charpoly_realJordanTwoBlock (α ω : R) :
    (realJordanTwoBlock α ω).charpoly = X ^ 2 - C (2 * α) * X + C (α ^ 2 + ω ^ 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  have h01 : (realJordanTwoBlock α ω).charmatrix 0 1 = C ω := by
    rw [Matrix.charmatrix_apply_ne _ 0 1 (by decide), realJordanTwoBlock_zero_one, map_neg, neg_neg]
  have h10 : (realJordanTwoBlock α ω).charmatrix 1 0 = -C ω := by
    rw [Matrix.charmatrix_apply_ne _ 1 0 (by decide), realJordanTwoBlock_one_zero]
  rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, realJordanTwoBlock_zero_zero,
    realJordanTwoBlock_one_one, h01, h10]
  simp only [C_mul, C_add, C_pow, C_ofNat]; ring

end TwoBlockCommRing

@[simp] theorem map_ofReal_realJordanTwoBlock (α ω : ℝ) :
    (realJordanTwoBlock α ω).map Complex.ofReal = realJordanTwoBlock (α : ℂ) (ω : ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The `2 × 2` unitary basis matrix `(1 / √2) • [[1, 1], [i, -i]]` diagonalizing every real
`2 × 2` rotation-dilation block over `ℂ`. -/
noncomputable def complexifyTwoBlockBasis : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of ![![1, 1], ![Complex.I, -Complex.I]]

/-- Definitional expansion of `Matrix.complexifyTwoBlockBasis`. -/
theorem complexifyTwoBlockBasis_def :
    complexifyTwoBlockBasis =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of ![![1, 1], ![Complex.I, -Complex.I]] := rfl

/-- The explicit inverse `(1 / √2) • [[1, -i], [1, i]]` (= conjugate transpose) of
`Matrix.complexifyTwoBlockBasis`. -/
noncomputable def complexifyTwoBlockBasisInv : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of ![![1, -Complex.I], ![1, Complex.I]]

/-- Definitional expansion of `Matrix.complexifyTwoBlockBasisInv`. -/
theorem complexifyTwoBlockBasisInv_def :
    complexifyTwoBlockBasisInv =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of ![![1, -Complex.I], ![1, Complex.I]] := rfl

/-- The conjugate transpose of `complexifyTwoBlockBasis` equals `complexifyTwoBlockBasisInv`. -/
@[simp] theorem conjTranspose_complexifyTwoBlockBasis :
    complexifyTwoBlockBasisᴴ = complexifyTwoBlockBasisInv := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [complexifyTwoBlockBasis_def, complexifyTwoBlockBasisInv_def]

private lemma inv_sqrt_two_mul_self_complex :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
  have hreal : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = (2 : ℝ)⁻¹ := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [← Complex.ofReal_mul, hreal, Complex.ofReal_inv, Complex.ofReal_ofNat]

/-- Right-inverse identity `complexifyTwoBlockBasis * complexifyTwoBlockBasisInv = 1`. -/
@[simp] theorem complexifyTwoBlockBasis_mul_inv :
    complexifyTwoBlockBasis * complexifyTwoBlockBasisInv = 1 := by
  rw [complexifyTwoBlockBasis_def, complexifyTwoBlockBasisInv_def, smul_mul_smul_comm,
    inv_sqrt_two_mul_self_complex]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Left-inverse identity `complexifyTwoBlockBasisInv * complexifyTwoBlockBasis = 1`. -/
@[simp] theorem inv_mul_complexifyTwoBlockBasis :
    complexifyTwoBlockBasisInv * complexifyTwoBlockBasis = 1 := by
  rw [complexifyTwoBlockBasis_def, complexifyTwoBlockBasisInv_def, smul_mul_smul_comm,
    inv_sqrt_two_mul_self_complex]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- `complexifyTwoBlockBasis` belongs to the `2 × 2` complex unitary group `U(2)`. -/
theorem complexifyTwoBlockBasis_mem_unitaryGroup :
    complexifyTwoBlockBasis ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_complexifyTwoBlockBasis]
  exact complexifyTwoBlockBasis_mul_inv

/-- Over `ℂ`, conjugating `realJordanTwoBlock α ω` by `complexifyTwoBlockBasis` produces
`Matrix.diagonal ![α - Complex.I * ω, α + Complex.I * ω]`. -/
theorem inv_mul_realJordanTwoBlock_mul_complex (α ω : ℂ) :
    complexifyTwoBlockBasisInv * realJordanTwoBlock α ω * complexifyTwoBlockBasis =
      Matrix.diagonal ![α - Complex.I * ω, α + Complex.I * ω] := by
  rw [complexifyTwoBlockBasisInv_def, complexifyTwoBlockBasis_def, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, inv_sqrt_two_mul_self_complex]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, realJordanTwoBlock_zero_zero, realJordanTwoBlock_zero_one,
      realJordanTwoBlock_one_zero, realJordanTwoBlock_one_one, diagonal_apply_eq]
  · linear_combination (-(α : ℂ) / 2) * Complex.I_sq
  · rw [diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1)]
    linear_combination ((α : ℂ) / 2) * Complex.I_sq
  · rw [diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0)]
    linear_combination ((α : ℂ) / 2) * Complex.I_sq
  · linear_combination (-(α : ℂ) / 2) * Complex.I_sq

/-- Unitary diagonalization of a real `2 × 2` rotation-dilation block over `ℂ`:
`T⁻¹ * G(α, ω)_ℂ * T = diag(α - i ω, α + i ω)`. -/
theorem inv_mul_realJordanTwoBlock_mul (α ω : ℝ) :
    complexifyTwoBlockBasisInv * (realJordanTwoBlock α ω).map Complex.ofReal *
        complexifyTwoBlockBasis =
      Matrix.diagonal ![(α : ℂ) - Complex.I * ω, (α : ℂ) + Complex.I * ω] := by
  rw [map_ofReal_realJordanTwoBlock, inv_mul_realJordanTwoBlock_mul_complex]

/-- Unitary diagonalization of the negated-frequency block `realJordanTwoBlock α (-ω)` over `ℂ`:
`T⁻¹ * G(α, -ω)_ℂ * T = diag(α + i ω, α - i ω)`. -/
theorem inv_mul_realJordanTwoBlock_neg_mul (α ω : ℝ) :
    complexifyTwoBlockBasisInv * (realJordanTwoBlock α (-ω)).map Complex.ofReal *
        complexifyTwoBlockBasis =
      Matrix.diagonal ![(α : ℂ) + Complex.I * ω, (α : ℂ) - Complex.I * ω] := by
  rw [inv_mul_realJordanTwoBlock_mul]; congr 1; ext i; fin_cases i <;> simp [sub_eq_add_neg]

/-- Unitary diagonalization of the transpose block `(realJordanTwoBlock α ω)ᵀ` yields the
complex-conjugate diagonal `star ![(α : ℂ) - i ω, (α : ℂ) + i ω]`. -/
theorem inv_mul_transpose_realJordanTwoBlock_mul (α ω : ℝ) :
    complexifyTwoBlockBasisInv * ((realJordanTwoBlock α ω)ᵀ).map Complex.ofReal *
        complexifyTwoBlockBasis =
      Matrix.diagonal (star ![(α : ℂ) - Complex.I * ω, (α : ℂ) + Complex.I * ω]) := by
  rw [transpose_realJordanTwoBlock, inv_mul_realJordanTwoBlock_neg_mul]
  congr 1; ext i; fin_cases i <;> simp [sub_eq_add_neg]

/-! ### 2. Full `(r + 2l) × (r + 2l)` real Jordan block-diagonal matrices -/

/-- Canonical index equivalence `Fin r ⊕ (Fin l × Fin 2) ≃ Fin (r + 2 * l)` sending `Sum.inl i` to
`i` and `Sum.inr (j, k)` to `r + 2 * j + k`. -/
def realJordanIndexEquiv (r l : ℕ) : Fin r ⊕ (Fin l × Fin 2) ≃ Fin (r + 2 * l) :=
  (Equiv.sumCongr (Equiv.refl (Fin r))
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm l 2)))).trans finSumFinEquiv

/-- Definitional expansion of `Matrix.realJordanIndexEquiv`. -/
theorem realJordanIndexEquiv_def (r l : ℕ) :
    realJordanIndexEquiv r l =
      (Equiv.sumCongr (Equiv.refl (Fin r))
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm l 2)))).trans finSumFinEquiv := rfl

@[simp, grind =] theorem val_realJordanIndexEquiv_inl (r l : ℕ) (i : Fin r) :
    (realJordanIndexEquiv r l (Sum.inl i)).val = i.val := rfl

@[simp, grind =] theorem val_realJordanIndexEquiv_inr (r l : ℕ) (j : Fin l) (k : Fin 2) :
    (realJordanIndexEquiv r l (Sum.inr (j, k))).val = r + (k.val + 2 * j.val) := rfl

private lemma reindex_diagonal_self {ι₁ ι₂ α : Type*} [DecidableEq ι₁] [DecidableEq ι₂] [Zero α]
    (e : ι₁ ≃ ι₂) (d : ι₁ → α) :
    (Matrix.diagonal d).reindex e e = Matrix.diagonal (d ∘ e.symm) := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.reindex_apply, hij]

section RealJordanForm

variable {R : Type*}

/-- Sum-indexed real Jordan block-diagonal matrix on `Fin r ⊕ (Fin l × Fin 2)` with `1 × 1`
diagonal entries `lam` on `Fin r` and `2 × 2` blocks `realJordanTwoBlock (α j) (ω j)` on
`Fin l × Fin 2`. -/
def realJordanSum [Zero R] [Neg R] {r l : ℕ} (lam : Fin r → R) (α ω : Fin l → R) :
    Matrix (Fin r ⊕ (Fin l × Fin 2)) (Fin r ⊕ (Fin l × Fin 2)) R :=
  Matrix.fromBlocks (Matrix.diagonal lam) 0 0
    ((Matrix.blockDiagonal fun j ↦ realJordanTwoBlock (α j) (ω j)).reindex
      (Equiv.prodComm (Fin 2) (Fin l)) (Equiv.prodComm (Fin 2) (Fin l)))

/-- Definitional expansion of `Matrix.realJordanSum`. -/
theorem realJordanSum_def [Zero R] [Neg R] {r l : ℕ} (lam : Fin r → R) (α ω : Fin l → R) :
    realJordanSum lam α ω =
      Matrix.fromBlocks (Matrix.diagonal lam) 0 0
        ((Matrix.blockDiagonal fun j ↦ realJordanTwoBlock (α j) (ω j)).reindex
          (Equiv.prodComm (Fin 2) (Fin l)) (Equiv.prodComm (Fin 2) (Fin l))) := rfl

/-- `(r + 2l) × (r + 2l)` real Jordan block-diagonal matrix on `Fin (r + 2 * l)`, obtained by
reindexing `Matrix.realJordanSum` along `Matrix.realJordanIndexEquiv r l`. -/
def realJordanFin [Zero R] [Neg R] {r l : ℕ} (lam : Fin r → R) (α ω : Fin l → R) :
    Matrix (Fin (r + 2 * l)) (Fin (r + 2 * l)) R :=
  (realJordanSum lam α ω).reindex (realJordanIndexEquiv r l) (realJordanIndexEquiv r l)

/-- Definitional expansion of `Matrix.realJordanFin`. -/
theorem realJordanFin_def [Zero R] [Neg R] {r l : ℕ} (lam : Fin r → R) (α ω : Fin l → R) :
    realJordanFin lam α ω =
      (realJordanSum lam α ω).reindex (realJordanIndexEquiv r l) (realJordanIndexEquiv r l) := rfl

/-- Reindexing `Matrix.realJordanFin` back along `(realJordanIndexEquiv r l).symm` recovers
`Matrix.realJordanSum`. -/
theorem reindex_symm_realJordanFin [Zero R] [Neg R] {r l : ℕ} (lam : Fin r → R)
    (α ω : Fin l → R) :
    (realJordanFin lam α ω).reindex
        (realJordanIndexEquiv r l).symm (realJordanIndexEquiv r l).symm =
      realJordanSum lam α ω := by simp [realJordanFin_def]

@[simp, grind =] theorem submatrix_realJordanIndexEquiv_realJordanFin [Zero R] [Neg R] {r l : ℕ}
    (lam : Fin r → R) (α ω : Fin l → R) :
    (realJordanFin lam α ω).submatrix (realJordanIndexEquiv r l) (realJordanIndexEquiv r l) =
      realJordanSum lam α ω := by simp [realJordanFin_def]

@[simp, grind =] theorem realJordanSum_inl_inl [Zero R] [Neg R] {r l : ℕ} (lam : Fin r → R)
    (α ω : Fin l → R) (i₁ i₂ : Fin r) :
    realJordanSum lam α ω (Sum.inl i₁) (Sum.inl i₂) = Matrix.diagonal lam i₁ i₂ := rfl

@[simp, grind =] theorem realJordanSum_inl_inr [Zero R] [Neg R] {r l : ℕ} (lam : Fin r → R)
    (α ω : Fin l → R) (i : Fin r) (jk : Fin l × Fin 2) :
    realJordanSum lam α ω (Sum.inl i) (Sum.inr jk) = 0 := rfl

@[simp, grind =] theorem realJordanSum_inr_inl [Zero R] [Neg R] {r l : ℕ} (lam : Fin r → R)
    (α ω : Fin l → R) (jk : Fin l × Fin 2) (i : Fin r) :
    realJordanSum lam α ω (Sum.inr jk) (Sum.inl i) = 0 := rfl

@[simp, grind =] theorem realJordanSum_inr_inr_same [Zero R] [Neg R] {r l : ℕ} (lam : Fin r → R)
    (α ω : Fin l → R) (j : Fin l) (k₁ k₂ : Fin 2) :
    realJordanSum lam α ω (Sum.inr (j, k₁)) (Sum.inr (j, k₂)) =
      realJordanTwoBlock (α j) (ω j) k₁ k₂ := by simp [realJordanSum_def]

@[simp, grind =] theorem realJordanSum_inr_inr_ne [Zero R] [Neg R] {r l : ℕ} (lam : Fin r → R)
    (α ω : Fin l → R) {j₁ j₂ : Fin l} (hj : j₁ ≠ j₂) (k₁ k₂ : Fin 2) :
    realJordanSum lam α ω (Sum.inr (j₁, k₁)) (Sum.inr (j₂, k₂)) = 0 := by
  simp [realJordanSum_def, Matrix.blockDiagonal_apply, hj]

/-- Transposing `realJordanSum lam α ω` negates the frequency tuple `ω`. -/
@[simp, grind =] theorem transpose_realJordanSum [Zero R] [InvolutiveNeg R] {r l : ℕ}
    (lam : Fin r → R) (α ω : Fin l → R) :
    (realJordanSum lam α ω)ᵀ = realJordanSum lam α (-ω) := by
  rw [realJordanSum_def, realJordanSum_def, Matrix.fromBlocks_transpose, Matrix.diagonal_transpose,
    Matrix.transpose_reindex, Matrix.blockDiagonal_transpose]
  simp only [Matrix.transpose_zero, transpose_realJordanTwoBlock, Pi.neg_apply]

/-- Transposing `realJordanFin lam α ω` equals `realJordanFin lam α (-ω)`, matching the adjoint
block operator `A^*` in real Jordan canonical form. -/
@[simp, grind =] theorem transpose_realJordanFin [Zero R] [InvolutiveNeg R] {r l : ℕ}
    (lam : Fin r → R) (α ω : Fin l → R) :
    (realJordanFin lam α ω)ᵀ = realJordanFin lam α (-ω) := by
  rw [realJordanFin_def, realJordanFin_def, Matrix.transpose_reindex, transpose_realJordanSum]

/-- Entrywise addition of `realJordanSum` matrices adds their parameter tuples. -/
@[simp] theorem realJordanSum_add [AddCommGroup R] {r l : ℕ}
    (lam₁ lam₂ : Fin r → R) (α₁ α₂ ω₁ ω₂ : Fin l → R) :
    realJordanSum lam₁ α₁ ω₁ + realJordanSum lam₂ α₂ ω₂ =
      realJordanSum (lam₁ + lam₂) (α₁ + α₂) (ω₁ + ω₂) := by
  ext (i₁ | ⟨j₁, k₁⟩) (i₂ | ⟨j₂, k₂⟩)
  · by_cases hi : i₁ = i₂ <;> simp [hi]
  · simp
  · simp
  · by_cases hj : j₁ = j₂; · subst hj; simp [← realJordanTwoBlock_add]
    · simp [hj]

/-- Entrywise addition of `realJordanFin` matrices adds their parameter tuples. -/
@[simp] theorem realJordanFin_add [AddCommGroup R] {r l : ℕ}
    (lam₁ lam₂ : Fin r → R) (α₁ α₂ ω₁ ω₂ : Fin l → R) :
    realJordanFin lam₁ α₁ ω₁ + realJordanFin lam₂ α₂ ω₂ =
      realJordanFin (lam₁ + lam₂) (α₁ + α₂) (ω₁ + ω₂) := by
  ext p q; simp [realJordanFin_def, Matrix.reindex_apply, ← realJordanSum_add]

@[simp] theorem realJordanSum_neg [AddCommGroup R] {r l : ℕ} (lam : Fin r → R) (α ω : Fin l → R) :
    -realJordanSum lam α ω = realJordanSum (-lam) (-α) (-ω) := by
  ext (i₁ | ⟨j₁, k₁⟩) (i₂ | ⟨j₂, k₂⟩)
  · by_cases hi : i₁ = i₂ <;> simp [hi]
  · simp
  · simp
  · by_cases hj : j₁ = j₂; · subst hj; simp [← realJordanTwoBlock_neg]
    · simp [hj]

@[simp] theorem realJordanFin_neg [AddCommGroup R] {r l : ℕ} (lam : Fin r → R) (α ω : Fin l → R) :
    -realJordanFin lam α ω = realJordanFin (-lam) (-α) (-ω) := by
  ext p q; simp [realJordanFin_def, Matrix.reindex_apply, ← realJordanSum_neg]

/-- When `ω = 0`, `realJordanFin lam α 0` is symmetric. -/
theorem transpose_realJordanFin_zero_right [AddCommGroup R] {r l : ℕ}
    (lam : Fin r → R) (α : Fin l → R) : (realJordanFin lam α 0)ᵀ = realJordanFin lam α 0 := by
  rw [transpose_realJordanFin, neg_zero]

/-- When `lam = 0` and `α = 0`, `realJordanFin 0 0 ω` is skew-symmetric. -/
theorem transpose_realJordanFin_zero_left [AddCommGroup R] {r l : ℕ} (ω : Fin l → R) :
    (realJordanFin (0 : Fin r → R) (0 : Fin l → R) ω)ᵀ = -realJordanFin 0 0 ω := by
  rw [transpose_realJordanFin, realJordanFin_neg, neg_zero, neg_zero]

/-- Multiplication of `realJordanSum` matrices acts blockwise on `lam` and `(α, ω)`. -/
@[simp] theorem realJordanSum_mul [Ring R] {r l : ℕ}
    (lam₁ lam₂ : Fin r → R) (α₁ α₂ ω₁ ω₂ : Fin l → R) :
    realJordanSum lam₁ α₁ ω₁ * realJordanSum lam₂ α₂ ω₂ =
      realJordanSum (lam₁ * lam₂) (α₁ * α₂ - ω₁ * ω₂) (α₁ * ω₂ + ω₁ * α₂) := by
  rw [realJordanSum_def, realJordanSum_def, realJordanSum_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.diagonal_mul_diagonal]
  congr 1; rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
  simp_rw [realJordanTwoBlock_mul]; rfl

/-- Multiplication of `realJordanFin` matrices acts blockwise on `lam` and `(α, ω)`. -/
@[simp] theorem realJordanFin_mul [Ring R] {r l : ℕ}
    (lam₁ lam₂ : Fin r → R) (α₁ α₂ ω₁ ω₂ : Fin l → R) :
    realJordanFin lam₁ α₁ ω₁ * realJordanFin lam₂ α₂ ω₂ =
      realJordanFin (lam₁ * lam₂) (α₁ * α₂ - ω₁ * ω₂) (α₁ * ω₂ + ω₁ * α₂) := by
  rw [realJordanFin_def, realJordanFin_def, realJordanFin_def, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, realJordanSum_mul]

/-- Over a commutative ring, any two `realJordanFin` matrices of the same block shape commute. -/
theorem commute_realJordanFin [CommRing R] {r l : ℕ}
    (lam₁ lam₂ : Fin r → R) (α₁ α₂ ω₁ ω₂ : Fin l → R) :
    Commute (realJordanFin lam₁ α₁ ω₁) (realJordanFin lam₂ α₂ ω₂) := by
  rw [Commute, SemiconjBy, realJordanFin_mul, realJordanFin_mul]
  congr 1 <;> funext j <;> simp [Pi.mul_apply, Pi.sub_apply, Pi.add_apply] <;> ring

/-- Over a commutative ring, `realJordanFin lam α ω` commutes with its transpose (normality). -/
theorem commute_realJordanFin_transpose [CommRing R] {r l : ℕ}
    (lam : Fin r → R) (α ω : Fin l → R) :
    Commute (realJordanFin lam α ω) (realJordanFin lam α ω)ᵀ := by
  rw [transpose_realJordanFin]; exact commute_realJordanFin lam lam α α ω (-ω)

/-- Trace of `realJordanSum lam α ω`: `(∑ i, lam i) + ∑ j, 2 * α j`. -/
@[simp] theorem trace_realJordanSum [Ring R] {r l : ℕ} (lam : Fin r → R) (α ω : Fin l → R) :
    (realJordanSum lam α ω).trace = (∑ i, lam i) + ∑ j, 2 * α j := by
  simp [Matrix.trace, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, two_mul]

/-- Trace of `realJordanFin lam α ω`: `(∑ i, lam i) + ∑ j, 2 * α j`. -/
@[simp] theorem trace_realJordanFin [Ring R] {r l : ℕ} (lam : Fin r → R) (α ω : Fin l → R) :
    (realJordanFin lam α ω).trace = (∑ i, lam i) + ∑ j, 2 * α j := by
  rw [realJordanFin_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp (realJordanIndexEquiv r l).symm (fun x ↦ realJordanSum lam α ω x x)]
  exact trace_realJordanSum lam α ω

/-- Determinant of `realJordanSum lam α ω`: `(∏ i, lam i) * ∏ j, (α j ^ 2 + ω j ^ 2)`. -/
@[simp] theorem det_realJordanSum [CommRing R] {r l : ℕ} (lam : Fin r → R) (α ω : Fin l → R) :
    (realJordanSum lam α ω).det = (∏ i, lam i) * ∏ j, (α j ^ 2 + ω j ^ 2) := by
  rw [realJordanSum_def, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal,
    Matrix.det_reindex_self, Matrix.det_blockDiagonal]; simp_rw [det_realJordanTwoBlock]

/-- Determinant of `realJordanFin lam α ω`: `(∏ i, lam i) * ∏ j, (α j ^ 2 + ω j ^ 2)`. -/
@[simp] theorem det_realJordanFin [CommRing R] {r l : ℕ} (lam : Fin r → R) (α ω : Fin l → R) :
    (realJordanFin lam α ω).det = (∏ i, lam i) * ∏ j, (α j ^ 2 + ω j ^ 2) := by
  rw [realJordanFin_def, Matrix.det_reindex_self, det_realJordanSum]

@[simp] theorem map_realJordanSum [Ring R] {S : Type*} [Ring S] (f : R →+* S) {r l : ℕ}
    (lam : Fin r → R) (α ω : Fin l → R) :
    (realJordanSum lam α ω).map f = realJordanSum (f ∘ lam) (f ∘ α) (f ∘ ω) := by
  ext (i₁ | ⟨j₁, k₁⟩) (i₂ | ⟨j₂, k₂⟩)
  · by_cases hi : i₁ = i₂ <;> simp [hi]
  · simp
  · simp
  · by_cases hj : j₁ = j₂; · subst hj; simp [← map_realJordanTwoBlock]
    · simp [hj]

@[simp] theorem map_realJordanFin [Ring R] {S : Type*} [Ring S] (f : R →+* S) {r l : ℕ}
    (lam : Fin r → R) (α ω : Fin l → R) :
    (realJordanFin lam α ω).map f = realJordanFin (f ∘ lam) (f ∘ α) (f ∘ ω) := by
  ext p q; simp [realJordanFin_def, Matrix.reindex_apply, ← map_realJordanSum]

@[simp] theorem map_ofReal_realJordanSum {r l : ℕ} (lam : Fin r → ℝ) (α ω : Fin l → ℝ) :
    (realJordanSum lam α ω).map Complex.ofReal =
      realJordanSum (fun i ↦ (lam i : ℂ)) (fun j ↦ (α j : ℂ)) (fun j ↦ (ω j : ℂ)) :=
  map_realJordanSum Complex.ofRealHom lam α ω

@[simp] theorem map_ofReal_realJordanFin {r l : ℕ} (lam : Fin r → ℝ) (α ω : Fin l → ℝ) :
    (realJordanFin lam α ω).map Complex.ofReal =
      realJordanFin (fun i ↦ (lam i : ℂ)) (fun j ↦ (α j : ℂ)) (fun j ↦ (ω j : ℂ)) :=
  map_realJordanFin Complex.ofRealHom lam α ω

end RealJordanForm

/-! ### 3. Block unitary complex diagonalizer and complex spectrum -/

/-- Sum-indexed complex eigenvalue tuple on `Fin r ⊕ (Fin l × Fin 2)`. -/
def realJordanEigenvaluesSum {r l : ℕ} (lam : Fin r → ℝ) (α ω : Fin l → ℝ) :
    Fin r ⊕ (Fin l × Fin 2) → ℂ :=
  Sum.elim (fun i ↦ (lam i : ℂ))
    (fun jk ↦ ![(α jk.1 : ℂ) - Complex.I * ω jk.1, (α jk.1 : ℂ) + Complex.I * ω jk.1] jk.2)

/-- Definitional expansion of `Matrix.realJordanEigenvaluesSum`. -/
theorem realJordanEigenvaluesSum_def {r l : ℕ} (lam : Fin r → ℝ) (α ω : Fin l → ℝ) :
    realJordanEigenvaluesSum lam α ω =
      Sum.elim (fun i ↦ (lam i : ℂ))
        (fun jk ↦ ![(α jk.1 : ℂ) - Complex.I * ω jk.1, (α jk.1 : ℂ) + Complex.I * ω jk.1] jk.2) :=
  rfl

/-- Complex eigenvalue tuple on `Fin (r + 2 * l)` of `realJordanFin lam α ω`. -/
def realJordanEigenvalues {r l : ℕ} (lam : Fin r → ℝ) (α ω : Fin l → ℝ) : Fin (r + 2 * l) → ℂ :=
  realJordanEigenvaluesSum lam α ω ∘ (realJordanIndexEquiv r l).symm

/-- Definitional expansion of `Matrix.realJordanEigenvalues`. -/
theorem realJordanEigenvalues_def {r l : ℕ} (lam : Fin r → ℝ) (α ω : Fin l → ℝ) :
    realJordanEigenvalues lam α ω =
      realJordanEigenvaluesSum lam α ω ∘ (realJordanIndexEquiv r l).symm := rfl

@[simp, grind =] theorem realJordanEigenvaluesSum_inl {r l : ℕ} (lam : Fin r → ℝ) (α ω : Fin l → ℝ)
    (i : Fin r) : realJordanEigenvaluesSum lam α ω (Sum.inl i) = (lam i : ℂ) := rfl

@[simp, grind =] theorem realJordanEigenvaluesSum_inr_zero {r l : ℕ} (lam : Fin r → ℝ)
    (α ω : Fin l → ℝ) (j : Fin l) :
    realJordanEigenvaluesSum lam α ω (Sum.inr (j, 0)) = (α j : ℂ) - Complex.I * ω j := rfl

@[simp, grind =] theorem realJordanEigenvaluesSum_inr_one {r l : ℕ} (lam : Fin r → ℝ)
    (α ω : Fin l → ℝ) (j : Fin l) :
    realJordanEigenvaluesSum lam α ω (Sum.inr (j, 1)) = (α j : ℂ) + Complex.I * ω j := rfl

@[simp, grind =] theorem realJordanEigenvalues_apply_equiv {r l : ℕ} (lam : Fin r → ℝ)
    (α ω : Fin l → ℝ) (p : Fin r ⊕ (Fin l × Fin 2)) :
    realJordanEigenvalues lam α ω (realJordanIndexEquiv r l p) =
      realJordanEigenvaluesSum lam α ω p := by simp [realJordanEigenvalues_def]

/-- Negating `ω` conjugates `realJordanEigenvaluesSum` entrywise. -/
@[simp] theorem realJordanEigenvaluesSum_neg_right {r l : ℕ} (lam : Fin r → ℝ) (α ω : Fin l → ℝ) :
    realJordanEigenvaluesSum lam α (-ω) = star (realJordanEigenvaluesSum lam α ω) := by
  ext (i | ⟨j, k⟩); · simp
  fin_cases k <;> simp [sub_eq_add_neg]

/-- Negating `ω` conjugates `realJordanEigenvalues` entrywise. -/
@[simp] theorem realJordanEigenvalues_neg_right {r l : ℕ} (lam : Fin r → ℝ) (α ω : Fin l → ℝ) :
    realJordanEigenvalues lam α (-ω) = star (realJordanEigenvalues lam α ω) := by
  ext s; simp [realJordanEigenvalues_def, realJordanEigenvaluesSum_neg_right]

/-- Sum-indexed unitary diagonalizer `diag(I_r, I_l ⊗ T)` on `Fin r ⊕ (Fin l × Fin 2)`. -/
noncomputable def realJordanUnitarySum (r l : ℕ) :
    Matrix (Fin r ⊕ (Fin l × Fin 2)) (Fin r ⊕ (Fin l × Fin 2)) ℂ :=
  Matrix.fromBlocks 1 0 0 ((1 : Matrix (Fin l) (Fin l) ℂ) ⊗ₖ complexifyTwoBlockBasis)

/-- Definitional expansion of `Matrix.realJordanUnitarySum`. -/
theorem realJordanUnitarySum_def (r l : ℕ) :
    realJordanUnitarySum r l =
      Matrix.fromBlocks 1 0 0 ((1 : Matrix (Fin l) (Fin l) ℂ) ⊗ₖ complexifyTwoBlockBasis) := rfl

/-- Block unitary diagonalizer `P = diag(I_r, I_l ⊗ T)` on `Fin (r + 2 * l)`. -/
noncomputable def realJordanUnitary (r l : ℕ) : Matrix (Fin (r + 2 * l)) (Fin (r + 2 * l)) ℂ :=
  (realJordanUnitarySum r l).reindex (realJordanIndexEquiv r l) (realJordanIndexEquiv r l)

/-- Definitional expansion of `Matrix.realJordanUnitary`. -/
theorem realJordanUnitary_def (r l : ℕ) :
    realJordanUnitary r l =
      (realJordanUnitarySum r l).reindex (realJordanIndexEquiv r l) (realJordanIndexEquiv r l) :=
  rfl

private lemma one_kronecker_eq_reindex_blockDiagonal (l : ℕ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (1 : Matrix (Fin l) (Fin l) ℂ) ⊗ₖ B =
      (Matrix.blockDiagonal fun _ : Fin l ↦ B).reindex
        (Equiv.prodComm (Fin 2) (Fin l)) (Equiv.prodComm (Fin 2) (Fin l)) := by
  ext ⟨j₁, k₁⟩ ⟨j₂, k₂⟩
  by_cases hj : j₁ = j₂ <;> simp [Matrix.kroneckerMap_apply, Matrix.blockDiagonal_apply, hj]

private lemma conjTranspose_realJordanUnitarySum_eq (r l : ℕ) :
    (realJordanUnitarySum r l)ᴴ =
      Matrix.fromBlocks 1 0 0 ((1 : Matrix (Fin l) (Fin l) ℂ) ⊗ₖ complexifyTwoBlockBasisInv) := by
  rw [realJordanUnitarySum_def, one_kronecker_eq_reindex_blockDiagonal,
    one_kronecker_eq_reindex_blockDiagonal, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_one, Matrix.conjTranspose_reindex, Matrix.blockDiagonal_conjTranspose]
  simp only [Matrix.conjTranspose_zero, conjTranspose_complexifyTwoBlockBasis]

@[simp] theorem realJordanUnitarySum_mul_conjTranspose (r l : ℕ) :
    realJordanUnitarySum r l * (realJordanUnitarySum r l)ᴴ = 1 := by
  rw [conjTranspose_realJordanUnitarySum_eq, realJordanUnitarySum_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, mul_one,
    ← Matrix.mul_kronecker_mul, complexifyTwoBlockBasis_mul_inv, Matrix.one_kronecker_one,
    Matrix.fromBlocks_one]

@[simp] theorem conjTranspose_mul_realJordanUnitarySum (r l : ℕ) :
    (realJordanUnitarySum r l)ᴴ * realJordanUnitarySum r l = 1 := by
  rw [conjTranspose_realJordanUnitarySum_eq, realJordanUnitarySum_def, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, mul_one,
    ← Matrix.mul_kronecker_mul, inv_mul_complexifyTwoBlockBasis, Matrix.one_kronecker_one,
    Matrix.fromBlocks_one]

@[simp] theorem realJordanUnitary_mul_conjTranspose (r l : ℕ) :
    realJordanUnitary r l * (realJordanUnitary r l)ᴴ = 1 := by
  rw [realJordanUnitary_def, Matrix.conjTranspose_reindex, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv, realJordanUnitarySum_mul_conjTranspose,
    Matrix.submatrix_one_equiv]

@[simp] theorem conjTranspose_mul_realJordanUnitary (r l : ℕ) :
    (realJordanUnitary r l)ᴴ * realJordanUnitary r l = 1 := by
  rw [realJordanUnitary_def, Matrix.conjTranspose_reindex, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv, conjTranspose_mul_realJordanUnitarySum,
    Matrix.submatrix_one_equiv]

/-- `realJordanUnitary r l` belongs to `Matrix.unitaryGroup (Fin (r + 2 * l)) ℂ`. -/
theorem realJordanUnitary_mem_unitaryGroup (r l : ℕ) :
    realJordanUnitary r l ∈ Matrix.unitaryGroup (Fin (r + 2 * l)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact realJordanUnitary_mul_conjTranspose r l

/-- Bundled invertible block unitary diagonalizer in `GL (Fin (r + 2 * l)) ℂ`. -/
noncomputable def realJordanUnitaryGL (r l : ℕ) :
    Matrix.GeneralLinearGroup (Fin (r + 2 * l)) ℂ :=
  ⟨realJordanUnitary r l, (realJordanUnitary r l)ᴴ,
    realJordanUnitary_mul_conjTranspose r l, conjTranspose_mul_realJordanUnitary r l⟩

@[simp] theorem coe_realJordanUnitaryGL (r l : ℕ) :
    (realJordanUnitaryGL r l).val = realJordanUnitary r l := rfl

@[simp] theorem coe_inv_realJordanUnitaryGL (r l : ℕ) :
    (realJordanUnitaryGL r l)⁻¹.val = (realJordanUnitary r l)ᴴ := rfl

/-- Sum-indexed unitary diagonalization of `realJordanSum lam α ω` over `ℂ`. -/
theorem conjTranspose_mul_realJordanSum_mul {r l : ℕ} (lam : Fin r → ℝ) (α ω : Fin l → ℝ) :
    (realJordanUnitarySum r l)ᴴ * (realJordanSum lam α ω).map Complex.ofReal *
        realJordanUnitarySum r l =
      Matrix.diagonal (realJordanEigenvaluesSum lam α ω) := by
  rw [conjTranspose_realJordanUnitarySum_eq, realJordanUnitarySum_def,
    one_kronecker_eq_reindex_blockDiagonal, one_kronecker_eq_reindex_blockDiagonal,
    map_ofReal_realJordanSum, realJordanSum_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, one_mul, mul_one]
  have hblk :
      ((Matrix.blockDiagonal fun _ : Fin l ↦ complexifyTwoBlockBasisInv).reindex
          (Equiv.prodComm (Fin 2) (Fin l)) (Equiv.prodComm (Fin 2) (Fin l))) *
        ((Matrix.blockDiagonal fun j : Fin l ↦ realJordanTwoBlock (α j : ℂ) (ω j : ℂ)).reindex
          (Equiv.prodComm (Fin 2) (Fin l)) (Equiv.prodComm (Fin 2) (Fin l))) *
        ((Matrix.blockDiagonal fun _ : Fin l ↦ complexifyTwoBlockBasis).reindex
          (Equiv.prodComm (Fin 2) (Fin l)) (Equiv.prodComm (Fin 2) (Fin l))) =
      Matrix.diagonal (fun jk : Fin l × Fin 2 ↦
        ![(α jk.1 : ℂ) - Complex.I * ω jk.1, (α jk.1 : ℂ) + Complex.I * ω jk.1] jk.2) := by
    rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul,
      ← Matrix.blockDiagonal_mul]
    simp_rw [inv_mul_realJordanTwoBlock_mul_complex, Matrix.blockDiagonal_diagonal]
    ext ⟨j₁, k₁⟩ ⟨j₂, k₂⟩
    by_cases hj : (j₁, k₁) = (j₂, k₂)
    · cases hj; simp
    · have hj' : ¬ (k₁ = k₂ ∧ j₁ = j₂) := fun ⟨hk, hjj⟩ ↦ hj (Prod.ext hjj hk)
      simp [hj, hj']
  rw [hblk, realJordanEigenvaluesSum_def, Matrix.fromBlocks_diagonal]

/-- Explicit unitary complex diagonalization of `realJordanFin lam α ω`:
`P⁻¹ * (realJordanFin lam α ω)_ℂ * P = Matrix.diagonal (realJordanEigenvalues lam α ω)`. -/
theorem inv_mul_realJordanFin_mul {r l : ℕ} (lam : Fin r → ℝ) (α ω : Fin l → ℝ) :
    (realJordanUnitaryGL r l)⁻¹.val * (realJordanFin lam α ω).map Complex.ofReal *
        (realJordanUnitaryGL r l).val =
      Matrix.diagonal (realJordanEigenvalues lam α ω) := by
  have hmap : (realJordanFin lam α ω).map Complex.ofReal =
      ((realJordanSum lam α ω).map Complex.ofReal).reindex
        (realJordanIndexEquiv r l) (realJordanIndexEquiv r l) := rfl
  rw [coe_inv_realJordanUnitaryGL, coe_realJordanUnitaryGL, realJordanUnitary_def,
    Matrix.conjTranspose_reindex, hmap, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← Matrix.reindex_apply, conjTranspose_mul_realJordanSum_mul, reindex_diagonal_self,
    realJordanEigenvalues_def]

/-- Explicit unitary complex diagonalization of `(realJordanFin lam α ω)ᵀ`:
`P⁻¹ * ((realJordanFin lam α ω)ᵀ)_ℂ * P` equals
`Matrix.diagonal (star (realJordanEigenvalues lam α ω))`. -/
theorem inv_mul_transpose_realJordanFin_mul {r l : ℕ} (lam : Fin r → ℝ) (α ω : Fin l → ℝ) :
    (realJordanUnitaryGL r l)⁻¹.val * ((realJordanFin lam α ω)ᵀ).map Complex.ofReal *
        (realJordanUnitaryGL r l).val =
      Matrix.diagonal (star (realJordanEigenvalues lam α ω)) := by
  rw [transpose_realJordanFin, inv_mul_realJordanFin_mul, realJordanEigenvalues_neg_right]

private def conjByGLAlgEquiv {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (P : Matrix.GeneralLinearGroup n R) : Matrix n n R ≃ₐ[R] Matrix n n R where
  toFun M := P⁻¹.val * M * P.val
  invFun M := P.val * M * P⁻¹.val
  left_inv M := by simp [Matrix.mul_assoc, ← Matrix.mul_assoc P.val]
  right_inv M := by
    calc P⁻¹.val * (P.val * M * P⁻¹.val) * P.val = (P⁻¹.val * P.val) * M * (P⁻¹.val * P.val) := by
          simp [Matrix.mul_assoc]
      _ = M := by simp
  map_mul' M N := by
    calc P⁻¹.val * (M * N) * P.val = (P⁻¹.val * M * (P.val * P⁻¹.val)) * N * P.val := by
          simp [Matrix.mul_assoc]
      _ = (P⁻¹.val * M * P.val) * (P⁻¹.val * N * P.val) := by simp [Matrix.mul_assoc]
  map_add' M N := by simp [mul_add, add_mul]
  map_smul' r M := by simp

/-- Explicit unitary complex diagonalization of powers `(realJordanFin lam α ω) ^ k`. -/
theorem inv_mul_realJordanFin_pow_mul {r l : ℕ} (lam : Fin r → ℝ) (α ω : Fin l → ℝ) (k : ℕ) :
    (realJordanUnitaryGL r l)⁻¹.val * ((realJordanFin lam α ω) ^ k).map Complex.ofReal *
        (realJordanUnitaryGL r l).val =
      Matrix.diagonal (realJordanEigenvalues lam α ω ^ k) := by
  have hpow : ((realJordanFin lam α ω) ^ k).map Complex.ofReal =
      ((realJordanFin lam α ω).map Complex.ofReal) ^ k :=
    Complex.ofRealHom.mapMatrix.map_pow (realJordanFin lam α ω) k
  rw [hpow]
  change conjByGLAlgEquiv (realJordanUnitaryGL r l)
      (((realJordanFin lam α ω).map Complex.ofReal) ^ k) = _
  rw [map_pow]
  change ((realJordanUnitaryGL r l)⁻¹.val * (realJordanFin lam α ω).map Complex.ofReal *
      (realJordanUnitaryGL r l).val) ^ k = _
  rw [inv_mul_realJordanFin_mul, Matrix.diagonal_pow]

/-- Exact complex spectrum of `realJordanFin lam α ω`: the union of the real diagonal entries
`lam j` and the complex-conjugate pairs `α j + i ω j` and `α j - i ω j`. -/
theorem spectrum_map_ofReal_realJordanFin {r l : ℕ} (lam : Fin r → ℝ) (α ω : Fin l → ℝ) :
    spectrum ℂ ((realJordanFin lam α ω).map Complex.ofReal) =
      (Set.range fun j ↦ (lam j : ℂ)) ∪
        (Set.range fun j ↦ (α j : ℂ) + Complex.I * ω j) ∪
        (Set.range fun j ↦ (α j : ℂ) - Complex.I * ω j) := by
  have hspec := AlgEquiv.spectrum_eq (conjByGLAlgEquiv (realJordanUnitaryGL r l))
    ((realJordanFin lam α ω).map Complex.ofReal)
  change spectrum ℂ ((realJordanUnitaryGL r l)⁻¹.val *
      (realJordanFin lam α ω).map Complex.ofReal * (realJordanUnitaryGL r l).val) =
    spectrum ℂ ((realJordanFin lam α ω).map Complex.ofReal) at hspec
  rw [← hspec, inv_mul_realJordanFin_mul, _root_.spectrum_diagonal]
  refine Set.ext fun z ↦ ⟨?_, ?_⟩
  · rintro ⟨idx, rfl⟩
    rw [realJordanEigenvalues_def, Function.comp_apply]
    rcases (realJordanIndexEquiv r l).symm idx with i | ⟨j, k⟩
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · fin_cases k
      · exact Or.inr ⟨j, rfl⟩
      · exact Or.inl (Or.inr ⟨j, rfl⟩)
  · rintro ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact ⟨realJordanIndexEquiv r l (Sum.inl i), by simp⟩
    · exact ⟨realJordanIndexEquiv r l (Sum.inr (j, 1)), by simp⟩
    · exact ⟨realJordanIndexEquiv r l (Sum.inr (j, 0)), by simp⟩

/-- Two complex numbers share the same real part and squared imaginary part if and only if they are
equal or complex conjugates of each other. -/
theorem re_eq_and_im_sq_eq_iff_eq_or_eq_star {z₁ z₂ : ℂ} :
    z₁.re = z₂.re ∧ z₁.im ^ 2 = z₂.im ^ 2 ↔ z₁ = z₂ ∨ z₁ = star z₂ := by
  refine ⟨fun ⟨hre, him⟩ ↦ ?_, ?_⟩
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with him' | him'
    · exact Or.inl (Complex.ext hre him')
    · exact Or.inr (Complex.ext (by simpa using hre) (by simpa using him'))
  · rintro (rfl | rfl) <;> simp

/-! ### 4. Complex diagonalizability, semisimplicity descent, and real Jordan canonical form -/

section RealEigenplane

variable {n : Type*} [Fintype n]

/-- Real and imaginary part equations for a complex eigenvector `z` of `A.map Complex.ofReal`
with eigenvalue `α + i ω`. -/
theorem mulVec_re_im_of_map_ofReal_eigenvector {A : Matrix n n ℝ} {z : n → ℂ} {α ω : ℝ}
    (hz : A.map Complex.ofReal *ᵥ z = ((α : ℂ) + Complex.I * ω) • z) :
    A *ᵥ (fun i ↦ (z i).re) = α • (fun i ↦ (z i).re) - ω • (fun i ↦ (z i).im) ∧
      A *ᵥ (fun i ↦ (z i).im) = ω • (fun i ↦ (z i).re) + α • (fun i ↦ (z i).im) := by
  constructor <;> ext i
  · have hi := congr_arg Complex.re (congr_fun hz i)
    simp [Matrix.mulVec, dotProduct, Complex.re_sum] at hi ⊢; linarith
  · have hi := congr_arg Complex.im (congr_fun hz i)
    simp [Matrix.mulVec, dotProduct, Complex.im_sum] at hi ⊢; linarith

/-- If `z ≠ 0` satisfies `A.map Complex.ofReal *ᵥ z = (α + i ω) • z` with `ω ≠ 0`, then its
imaginary and real part vectors `(Im z, Re z)` are `ℝ`-linearly independent in `n → ℝ`. -/
theorem linearIndependent_im_re_of_map_ofReal_eigenvector {A : Matrix n n ℝ} {z : n → ℂ}
    {α ω : ℝ} (hz0 : z ≠ 0) (hω : ω ≠ 0)
    (hz : A.map Complex.ofReal *ᵥ z = ((α : ℂ) + Complex.I * ω) • z) :
    LinearIndependent ℝ ![fun i ↦ (z i).im, fun i ↦ (z i).re] := by
  obtain ⟨hre, him⟩ := mulVec_re_im_of_map_ofReal_eigenvector hz
  set u : n → ℝ := fun i ↦ (z i).re
  set v : n → ℝ := fun i ↦ (z i).im
  rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
  simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val_fin_one] at hc
  have hAc : A *ᵥ (c 0 • v + c 1 • u) = 0 := by rw [hc, Matrix.mulVec_zero]
  have hcomb : ω • (-c 1 • v + c 0 • u) = 0 := by
    have hdiff : ω • (-c 1 • v + c 0 • u) =
        (c 0 • (ω • u + α • v) + c 1 • (α • u - ω • v)) - α • (c 0 • v + c 1 • u) := by
      ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [hdiff, ← him, ← hre, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_add,
      hAc, hc, smul_zero, sub_self]
  have horth : -c 1 • v + c 0 • u = 0 := (smul_eq_zero.mp hcomb).resolve_left hω
  have hsq_u : (c 0 ^ 2 + c 1 ^ 2) • u = 0 := by
    calc (c 0 ^ 2 + c 1 ^ 2) • u = c 1 • (c 0 • v + c 1 • u) + c 0 • (-c 1 • v + c 0 • u) := by
          ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
      _ = 0 := by rw [hc, horth, smul_zero, smul_zero, add_zero]
  have hsq_v : (c 0 ^ 2 + c 1 ^ 2) • v = 0 := by
    calc (c 0 ^ 2 + c 1 ^ 2) • v = c 0 • (c 0 • v + c 1 • u) - c 1 • (-c 1 • v + c 0 • u) := by
          ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
      _ = 0 := by rw [hc, horth, smul_zero, smul_zero, sub_self]
  have hc_sq : c 0 ^ 2 + c 1 ^ 2 = 0 := by
    by_contra hne
    have hu0 : u = 0 := (smul_eq_zero.mp hsq_u).resolve_left hne
    have hv0 : v = 0 := (smul_eq_zero.mp hsq_v).resolve_left hne
    exact hz0 (funext fun i ↦ Complex.ext (by simpa [u] using congr_fun hu0 i)
      (by simpa [v] using congr_fun hv0 i))
  intro k; fin_cases k <;> dsimp <;> nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]

end RealEigenplane

section ComplexDiagonalizable

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real square matrix `A : Matrix n n ℝ` is **complexification-diagonalizable** if its
complexification `A.map Complex.ofReal` is diagonalizable by similarity in
`Matrix.GeneralLinearGroup n ℂ`. -/
def IsComplexificationDiagonalizable (A : Matrix n n ℝ) : Prop :=
  ∃ (P : Matrix.GeneralLinearGroup n ℂ) (d : n → ℂ),
    P⁻¹.val * A.map Complex.ofReal * P.val = Matrix.diagonal d

/-- Definitional expansion of `Matrix.IsComplexificationDiagonalizable`. -/
theorem isComplexificationDiagonalizable_def (A : Matrix n n ℝ) :
    IsComplexificationDiagonalizable A ↔
      ∃ (P : Matrix.GeneralLinearGroup n ℂ) (d : n → ℂ),
        P⁻¹.val * A.map Complex.ofReal * P.val = Matrix.diagonal d := Iff.rfl

@[grind =] theorem isComplexificationDiagonalizable_iff {A : Matrix n n ℝ} :
    IsComplexificationDiagonalizable A ↔
      ∃ (P : Matrix.GeneralLinearGroup n ℂ) (d : n → ℂ),
        P⁻¹.val * A.map Complex.ofReal * P.val = Matrix.diagonal d := Iff.rfl

private def ofRealMatrixAlgHom : Matrix n n ℝ →ₐ[ℝ] Matrix n n ℂ :=
  { Complex.ofRealHom.mapMatrix with
    commutes' r := by ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij] }

private lemma ofRealMatrixAlgHom_apply (M : Matrix n n ℝ) :
    ofRealMatrixAlgHom M = M.map Complex.ofReal := rfl

/-- Scalar extension `ℝ ↪ ℂ` preserves the minimal polynomial of any real square matrix:
`minpoly ℂ (A.map Complex.ofReal) = (minpoly ℝ A).map (algebraMap ℝ ℂ)`. -/
theorem minpoly_map_ofReal (A : Matrix n n ℝ) :
    minpoly ℂ (A.map Complex.ofReal) = (minpoly ℝ A).map (algebraMap ℝ ℂ) := by
  set p : ℝ[X] := minpoly ℝ A
  set q : ℂ[X] := minpoly ℂ (A.map Complex.ofReal)
  have hp_monic : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral A)
  have hq_monic : q.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (A.map Complex.ofReal))
  have hp_aeval : Polynomial.aeval (A.map Complex.ofReal) (p.map (algebraMap ℝ ℂ)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap, ← ofRealMatrixAlgHom_apply,
      Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hdvd : q ∣ p.map (algebraMap ℝ ℂ) := minpoly.dvd ℂ (A.map Complex.ofReal) hp_aeval
  set d : ℕ := q.natDegree
  let q_re : ℝ[X] := ∑ k ∈ Finset.range (d + 1), C (q.coeff k).re * X ^ k
  have hq_re_coeff_d : q_re.coeff d = 1 := by
    have hlead : q.coeff d = 1 := hq_monic.leadingCoeff
    change Polynomial.lcoeff ℝ d q_re = 1
    simp [q_re, map_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hlead]
  have hq_re_ne_zero : q_re ≠ 0 := fun h0 ↦ by
    rw [h0, coeff_zero] at hq_re_coeff_d; exact zero_ne_one hq_re_coeff_d
  have hq_re_deg : q_re.natDegree ≤ d :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (Polynomial.natDegree_C_mul_X_pow_le (q.coeff k).re k).trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hq_re_aeval : Polynomial.aeval A q_re = 0 := by
    have hq0 : Polynomial.aeval (A.map Complex.ofReal)
        (∑ k ∈ Finset.range (d + 1), C (q.coeff k) * X ^ k) = 0 := by
      rw [← Polynomial.as_sum_range_C_mul_X_pow q]
      exact minpoly.aeval ℂ (A.map Complex.ofReal)
    ext i j
    have hre := congr_arg Complex.re (congr_fun₂ hq0 i j)
    simp only [q_re, map_sum, map_mul, aeval_C, aeval_X, map_pow, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.zero_apply, Complex.zero_re, Complex.re_sum] at hre ⊢
    rw [← hre]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : ((A.map Complex.ofReal) ^ k) i j = ((A ^ k) i j : ℂ) := by
      rw [← ofRealMatrixAlgHom_apply, ← map_pow]; rfl
    rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hp_deg : p.natDegree ≤ d :=
    (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℝ A hq_re_aeval) hq_re_ne_zero).trans hq_re_deg
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hq_monic (hp_monic.map (algebraMap ℝ ℂ))
    hdvd ((Polynomial.natDegree_map (algebraMap ℝ ℂ)).trans_le hp_deg)).symm

private lemma aeval_diagonal {K : Type*} [CommRing K] (d : n → K) (p : K[X]) :
    Polynomial.aeval (Matrix.diagonal d) p = Matrix.diagonal (fun i ↦ p.eval (d i)) := by
  induction p using Polynomial.induction_on with
  | C a => ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij]
  | add p₁ p₂ hp₁ hp₂ => rw [map_add, hp₁, hp₂]; ext i j; by_cases hij : i = j <;> simp [hij]
  | monomial k a ih =>
    have hEq : C a * X ^ (k + 1) = (C a * X ^ k) * X := by ring
    rw [hEq, map_mul, aeval_X, ih, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, eval_mul]

private lemma exists_gl_conj_eq_toMatrix {K : Type*} [CommRing K] (M : Matrix n n K)
    (b : Module.Basis n K (n → K)) :
    ∃ P : Matrix.GeneralLinearGroup n K,
      P⁻¹.val * M * P.val = LinearMap.toMatrix b b M.mulVecLin := by
  let st : Module.Basis n K (n → K) := Pi.basisFun K n
  let P_mat : Matrix n n K := LinearMap.toMatrix b st LinearMap.id
  let Q_mat : Matrix n n K := LinearMap.toMatrix st b LinearMap.id
  have hPQ : P_mat * Q_mat = 1 := by
    rw [← LinearMap.toMatrix_comp st b st, LinearMap.id_comp, LinearMap.toMatrix_id]
  have hQP : Q_mat * P_mat = 1 := by
    rw [← LinearMap.toMatrix_comp b st b, LinearMap.id_comp, LinearMap.toMatrix_id]
  refine ⟨⟨P_mat, Q_mat, hPQ, hQP⟩, ?_⟩
  change Q_mat * M * P_mat = LinearMap.toMatrix b b M.mulVecLin
  have hM : M = LinearMap.toMatrix st st M.mulVecLin := by ext i j; simp [st, Matrix.mulVec_single]
  nth_rw 1 [hM]
  rw [Matrix.mul_assoc, ← LinearMap.toMatrix_comp b st st, ← LinearMap.toMatrix_comp b st b,
    LinearMap.id_comp, LinearMap.comp_id]

/-- A real square matrix `A : Matrix n n ℝ` is complexification-diagonalizable if and only if its
real minimal polynomial `minpoly ℝ A` is squarefree. -/
theorem isComplexificationDiagonalizable_iff_squarefree_minpoly {A : Matrix n n ℝ} :
    IsComplexificationDiagonalizable A ↔ Squarefree (minpoly ℝ A) := by
  refine ⟨fun ⟨P, d, hP⟩ ↦ ?_, fun hsq ↦ ?_⟩
  · let s : Finset ℂ := Finset.univ.image d
    let f : ℂ[X] := ∏ c ∈ s, (X - C c)
    have hf_sep : f.Separable := by
      dsimp only [f]; rw [← Finset.prod_coe_sort s (fun c ↦ X - C c)]
      exact Polynomial.separable_prod_X_sub_C_iff.mpr Subtype.val_injective
    have hdiag0 : Polynomial.aeval (Matrix.diagonal d) f = 0 := by
      rw [aeval_diagonal]; ext i j
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, Matrix.zero_apply, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp)
      · simp [hij]
    have hconj :=
      (Polynomial.aeval_algHom_apply (conjByGLAlgEquiv P) (A.map Complex.ofReal) f).symm
    change P⁻¹.val * Polynomial.aeval (A.map Complex.ofReal) f * P.val =
      Polynomial.aeval (P⁻¹.val * A.map Complex.ofReal * P.val) f at hconj
    rw [hP, hdiag0] at hconj
    have haev0 : Polynomial.aeval (A.map Complex.ofReal) f = 0 := by
      calc Polynomial.aeval (A.map Complex.ofReal) f
          = P.val * (P⁻¹.val * Polynomial.aeval (A.map Complex.ofReal) f * P.val) * P⁻¹.val := by
            simp [Matrix.mul_assoc, ← Matrix.mul_assoc P.val]
        _ = 0 := by rw [hconj, mul_zero, zero_mul]
    have hsq_C : Squarefree (minpoly ℂ (A.map Complex.ofReal)) :=
      hf_sep.squarefree.squarefree_of_dvd (minpoly.dvd ℂ (A.map Complex.ofReal) haev0)
    rwa [minpoly_map_ofReal, ← PerfectField.separable_iff_squarefree, Polynomial.separable_map,
      PerfectField.separable_iff_squarefree] at hsq_C
  · have hsq_C : Squarefree (minpoly ℂ (A.map Complex.ofReal)) := by
      rwa [minpoly_map_ofReal, ← PerfectField.separable_iff_squarefree, Polynomial.separable_map,
        PerfectField.separable_iff_squarefree]
    let φ : Module.End ℂ (n → ℂ) := (A.map Complex.ofReal).mulVecLin
    have hmin_eq : minpoly ℂ φ = minpoly ℂ (A.map Complex.ofReal) :=
      minpoly.algEquiv_eq Matrix.toLinAlgEquiv' (A.map Complex.ofReal)
    have hss : φ.IsSemisimple :=
      Module.End.isSemisimple_of_squarefree_aeval_eq_zero (hmin_eq ▸ hsq_C) (minpoly.aeval ℂ φ)
    have hInt : DirectSum.IsInternal φ.eigenspace :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top φ.eigenspaces_iSupIndep
        hss.iSup_eigenspace_eq_top
    let b_eig := fun μ : ℂ ↦ Module.Basis.ofVectorSpace ℂ (φ.eigenspace μ)
    let b₀ := hInt.collectedBasis b_eig
    let e := b₀.indexEquiv (Pi.basisFun ℂ n)
    let b : Module.Basis n ℂ (n → ℂ) := b₀.reindex e
    let d : n → ℂ := fun i ↦ (e.symm i).1
    have hb (i : n) : φ (b i) = d i • b i := by
      dsimp only [b]; rw [Module.Basis.reindex_apply]
      exact Module.End.mem_eigenspace_iff.mp (hInt.collectedBasis_mem b_eig (e.symm i))
    have htoMat : LinearMap.toMatrix b b φ = Matrix.diagonal d := by
      apply (Matrix.toLin b b).injective; rw [Matrix.toLin_toMatrix]
      refine b.ext fun j ↦ ?_; rw [hb j, Matrix.toLin_self, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Matrix.diagonal_apply_ne _ hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    obtain ⟨P, hP⟩ := exists_gl_conj_eq_toMatrix (A.map Complex.ofReal) b
    exact ⟨P, d, hP.trans htoMat⟩

/-- **Complexification diagonalizability equals real semisimplicity**: a real square matrix `A`
is diagonalizable over `ℂ` if and only if its linear operator `A.mulVecLin` on `n → ℝ` is
semisimple. -/
theorem isComplexificationDiagonalizable_iff_isSemisimple {A : Matrix n n ℝ} :
    IsComplexificationDiagonalizable A ↔ Module.End.IsSemisimple A.mulVecLin := by
  rw [isComplexificationDiagonalizable_iff_squarefree_minpoly]
  have hmin : minpoly ℝ (A.mulVecLin : Module.End ℝ (n → ℝ)) = minpoly ℝ A :=
    minpoly.algEquiv_eq Matrix.toLinAlgEquiv' A
  rw [← hmin]
  exact ⟨fun hsq ↦ Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsq
      (minpoly.aeval ℝ (A.mulVecLin : Module.End ℝ (n → ℝ))),
    Module.End.IsSemisimple.minpoly_squarefree⟩

/-- Every real Jordan matrix `realJordanFin lam α ω` is complexification-diagonalizable. -/
theorem isComplexificationDiagonalizable_realJordanFin {r l : ℕ} (lam : Fin r → ℝ)
    (α ω : Fin l → ℝ) :
    IsComplexificationDiagonalizable (realJordanFin lam α ω) :=
  ⟨realJordanUnitaryGL r l, realJordanEigenvalues lam α ω, inv_mul_realJordanFin_mul lam α ω⟩

/-- Reindexing rows and columns along an equivalence preserves
`IsComplexificationDiagonalizable`. -/
theorem IsComplexificationDiagonalizable.reindex {m : Type*} [Fintype m] [DecidableEq m]
    (e : n ≃ m) {A : Matrix n n ℝ} (hA : IsComplexificationDiagonalizable A) :
    IsComplexificationDiagonalizable (A.reindex e e) := by
  obtain ⟨P, d, hP⟩ := hA
  let Q : Matrix.GeneralLinearGroup m ℂ :=
    ⟨(P.val).reindex e e, (P⁻¹.val).reindex e e,
      by rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
          Units.mul_inv, Matrix.submatrix_one_equiv],
      by rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
          Units.inv_mul, Matrix.submatrix_one_equiv]⟩
  refine ⟨Q, d ∘ e.symm, ?_⟩
  have hmap : (A.reindex e e).map Complex.ofReal = (A.map Complex.ofReal).reindex e e := rfl
  change (P⁻¹.val).reindex e e * (A.reindex e e).map Complex.ofReal * (P.val).reindex e e =
    Matrix.diagonal (d ∘ e.symm)
  rw [hmap, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, ← Matrix.reindex_apply, hP,
    reindex_diagonal_self]

/-- Similarity by any `T : Matrix.GeneralLinearGroup n ℝ` preserves
`IsComplexificationDiagonalizable`. -/
theorem IsComplexificationDiagonalizable.conj {A : Matrix n n ℝ}
    (hA : IsComplexificationDiagonalizable A) (T : Matrix.GeneralLinearGroup n ℝ) :
    IsComplexificationDiagonalizable (T⁻¹.val * A * T.val) := by
  obtain ⟨P, d, hP⟩ := hA
  let Tc : Matrix.GeneralLinearGroup n ℂ := Units.map ofRealMatrixAlgHom.toMonoidHom T
  let Q : Matrix.GeneralLinearGroup n ℂ := Tc⁻¹ * P
  refine ⟨Q, d, ?_⟩
  have hmap : (T⁻¹.val * A * T.val).map Complex.ofReal =
    Tc⁻¹.val * A.map Complex.ofReal * Tc.val := by
    rw [← ofRealMatrixAlgHom_apply, map_mul, map_mul]; rfl
  have hQinv : Q⁻¹.val = P⁻¹.val * Tc.val := by
    have hinv : Q⁻¹ = P⁻¹ * Tc := by simp [Q]
    rw [hinv]; rfl
  rw [hmap, hQinv]
  change (P⁻¹.val * Tc.val) * (Tc⁻¹.val * A.map Complex.ofReal * Tc.val) * (Tc⁻¹.val * P.val) = _
  calc (P⁻¹.val * Tc.val) * (Tc⁻¹.val * A.map Complex.ofReal * Tc.val) * (Tc⁻¹.val * P.val)
      = P⁻¹.val * (Tc.val * Tc⁻¹.val) * A.map Complex.ofReal * (Tc.val * Tc⁻¹.val) * P.val := by
        simp [Matrix.mul_assoc]
    _ = P⁻¹.val * A.map Complex.ofReal * P.val := by simp
    _ = Matrix.diagonal d := hP

end ComplexDiagonalizable

/-! ### 5. Inductive proof of the Horn–Johnson real Jordan canonical form theorem -/

private def finOneSumEquiv (r : ℕ) : Fin 1 ⊕ Fin r ≃ Fin (r + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by
    rcases x with i | i
    · fin_cases i; rfl
    · simp
  right_inv i := Fin.cases (by simp) (fun _ ↦ by simp) i

private def prependRealEigenEquiv (r l : ℕ) :
    Fin 1 ⊕ (Fin r ⊕ (Fin l × Fin 2)) ≃ Fin (r + 1) ⊕ (Fin l × Fin 2) :=
  (Equiv.sumAssoc (Fin 1) (Fin r) (Fin l × Fin 2)).symm.trans
    (Equiv.sumCongr (finOneSumEquiv r) (Equiv.refl (Fin l × Fin 2)))

private lemma reindex_fromBlocks_one_realJordanSum {r l : ℕ} (μ₀ : ℝ)
    (lam : Fin r → ℝ) (α ω : Fin l → ℝ) :
    (Matrix.fromBlocks (Matrix.diagonal ![μ₀]) 0 0 (realJordanSum lam α ω)).reindex
        (prependRealEigenEquiv r l) (prependRealEigenEquiv r l) =
      realJordanSum (Fin.cons μ₀ lam) α ω := by
  ext p q
  obtain ⟨x, rfl⟩ := (prependRealEigenEquiv r l).surjective p
  obtain ⟨y, rfl⟩ := (prependRealEigenEquiv r l).surjective q
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases x with i₁ | (i₁ | ⟨j₁, k₁⟩) <;> rcases y with i₂ | (i₂ | ⟨j₂, k₂⟩)
  · fin_cases i₁; fin_cases i₂; simp [prependRealEigenEquiv, finOneSumEquiv]
  · fin_cases i₁
    simp [prependRealEigenEquiv, finOneSumEquiv,
      Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i₂).symm]
  · simp [prependRealEigenEquiv]
  · fin_cases i₂; simp [prependRealEigenEquiv, finOneSumEquiv]
  · by_cases hi : i₁ = i₂ <;> simp [prependRealEigenEquiv, finOneSumEquiv, hi]
  · simp [prependRealEigenEquiv]
  · simp [prependRealEigenEquiv]
  · simp [prependRealEigenEquiv]
  · by_cases hj : j₁ = j₂
    · subst hj; simp [prependRealEigenEquiv]
    · simp [prependRealEigenEquiv, hj]

private def finTwoProdSuccEquiv (l : ℕ) : Fin 2 ⊕ (Fin l × Fin 2) ≃ Fin (l + 1) × Fin 2 where
  toFun := Sum.elim (fun k ↦ (0, k)) (fun jk ↦ (jk.1.succ, jk.2))
  invFun ik := Fin.cases (Sum.inl ik.2) (fun j ↦ Sum.inr (j, ik.2)) ik.1
  left_inv x := by rcases x with k | ⟨j, k⟩ <;> simp
  right_inv := fun ⟨i, k⟩ ↦ Fin.cases (by simp) (fun _ ↦ by simp) i

private def prependTwoBlockEquiv (r l : ℕ) :
    Fin 2 ⊕ (Fin r ⊕ (Fin l × Fin 2)) ≃ Fin r ⊕ (Fin (l + 1) × Fin 2) :=
  ((Equiv.sumAssoc (Fin 2) (Fin r) (Fin l × Fin 2)).symm.trans
    (Equiv.sumCongr (Equiv.sumComm (Fin 2) (Fin r)) (Equiv.refl (Fin l × Fin 2)))).trans
    ((Equiv.sumAssoc (Fin r) (Fin 2) (Fin l × Fin 2)).trans
      (Equiv.sumCongr (Equiv.refl (Fin r)) (finTwoProdSuccEquiv l)))

private lemma reindex_fromBlocks_two_realJordanSum {r l : ℕ} (α₀ ω₀ : ℝ)
    (lam : Fin r → ℝ) (α ω : Fin l → ℝ) :
    (Matrix.fromBlocks (realJordanTwoBlock α₀ ω₀) 0 0 (realJordanSum lam α ω)).reindex
        (prependTwoBlockEquiv r l) (prependTwoBlockEquiv r l) =
      realJordanSum lam (Fin.cons α₀ α) (Fin.cons ω₀ ω) := by
  ext p q
  obtain ⟨x, rfl⟩ := (prependTwoBlockEquiv r l).surjective p
  obtain ⟨y, rfl⟩ := (prependTwoBlockEquiv r l).surjective q
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases x with k₁ | (i₁ | ⟨j₁, k₁⟩) <;> rcases y with k₂ | (i₂ | ⟨j₂, k₂⟩)
  · simp [prependTwoBlockEquiv, finTwoProdSuccEquiv]
  · simp [prependTwoBlockEquiv]
  · dsimp [prependTwoBlockEquiv, finTwoProdSuccEquiv]
    exact (realJordanSum_inr_inr_ne _ _ _ (Fin.succ_ne_zero j₂).symm k₁ k₂).symm
  · simp [prependTwoBlockEquiv]
  · by_cases hi : i₁ = i₂ <;> simp [prependTwoBlockEquiv, hi]
  · simp [prependTwoBlockEquiv]
  · simp [prependTwoBlockEquiv, finTwoProdSuccEquiv]
  · simp [prependTwoBlockEquiv]
  · by_cases hj : j₁ = j₂
    · subst hj; simp [prependTwoBlockEquiv, finTwoProdSuccEquiv]
    · simp [prependTwoBlockEquiv, finTwoProdSuccEquiv, hj]

private lemma toMatrix_reindex_self {ι₁ ι₂ R M : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [CommRing R] [AddCommGroup M] [Module R M]
    (b : Module.Basis ι₁ R M) (e : ι₁ ≃ ι₂) (f : Module.End R M) :
    LinearMap.toMatrix (b.reindex e) (b.reindex e) f = (LinearMap.toMatrix b b f).reindex e e := by
  ext i j; simp [LinearMap.toMatrix_apply]

private lemma toMatrix_isCompl_prod {ι₁ ι₂ R M : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] [CommRing R] [AddCommGroup M] [Module R M]
    {f : Module.End R M} {W₁ W₂ : Submodule R M}
    (hW₁ : ∀ x ∈ W₁, f x ∈ W₁) (hW₂ : ∀ x ∈ W₂, f x ∈ W₂) (hc : IsCompl W₁ W₂)
    (b₁ : Module.Basis ι₁ R W₁) (b₂ : Module.Basis ι₂ R W₂) :
    LinearMap.toMatrix ((b₁.prod b₂).map (W₁.prodEquivOfIsCompl W₂ hc))
        ((b₁.prod b₂).map (W₁.prodEquivOfIsCompl W₂ hc)) f =
      Matrix.fromBlocks (LinearMap.toMatrix b₁ b₁ (f.restrict hW₁)) 0 0
        (LinearMap.toMatrix b₂ b₂ (f.restrict hW₂)) := by
  let e := W₁.prodEquivOfIsCompl W₂ hc
  rw [LinearMap.toMatrix_map_left, LinearMap.toMatrix_map_right]
  have hprod : e.symm.toLinearMap ∘ₗ (f ∘ₗ e.toLinearMap) =
      (f.restrict hW₁).prodMap (f.restrict hW₂) := by
    refine LinearMap.ext fun p ↦ e.symm_apply_eq.mpr ?_
    change f ((p.1 : M) + (p.2 : M)) = (f (p.1 : M) : M) + (f (p.2 : M) : M)
    exact map_add f _ _
  change LinearMap.toMatrix (b₁.prod b₂) (b₁.prod b₂)
      (e.symm.toLinearMap ∘ₗ (f ∘ₗ e.toLinearMap)) = _
  rw [hprod, LinearMap.toMatrix_prodMap]

private lemma exists_basis_realJordanSum_step_real.{u} {n : ℕ} {W : Type u} [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] (hn : Module.finrank ℝ W = n) {f : Module.End ℝ W}
    (hf : f.IsSemisimple) {α₀ : ℝ} {w : W} (hw_ne : w ≠ 0) (hfw : f w = α₀ • w)
    (ih : ∀ m < n, ∀ {U : Type u} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U],
      Module.finrank ℝ U = m → ∀ {g : Module.End ℝ U}, g.IsSemisimple →
        ∃ (r l : ℕ) (_ : r + 2 * l = m) (lam : Fin r → ℝ) (α ω : Fin l → ℝ)
          (b : Module.Basis (Fin r ⊕ (Fin l × Fin 2)) ℝ U),
          (∀ j, 0 < ω j) ∧ LinearMap.toMatrix b b g = realJordanSum lam α ω) :
    ∃ (r l : ℕ) (_ : r + 2 * l = n) (lam : Fin r → ℝ) (α ω : Fin l → ℝ)
      (b : Module.Basis (Fin r ⊕ (Fin l × Fin 2)) ℝ W),
      (∀ j, 0 < ω j) ∧ LinearMap.toMatrix b b f = realJordanSum lam α ω := by
  have hli_w : LinearIndependent ℝ ![w] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    rw [Fin.sum_univ_one] at hc; exact (smul_eq_zero.mp hc).resolve_right hw_ne
  let W₁ : Submodule ℝ W := Submodule.span ℝ (Set.range ![w])
  let b₁ : Module.Basis (Fin 1) ℝ W₁ := Module.Basis.span hli_w
  have hW₁_mem : W₁ ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule, Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    change f w ∈ W₁; rw [hfw]; exact Submodule.smul_mem W₁ α₀ (Submodule.subset_span ⟨0, rfl⟩)
  have hW₁ : ∀ x ∈ W₁, f x ∈ W₁ := f.mem_invtSubmodule_iff_forall_mem_of_mem.mp hW₁_mem
  have hM₁ : LinearMap.toMatrix b₁ b₁ (f.restrict hW₁) = Matrix.diagonal ![α₀] := by
    apply (Matrix.toLin b₁ b₁).injective; rw [Matrix.toLin_toMatrix]
    refine b₁.ext fun j ↦ ?_; fin_cases j
    rw [Matrix.toLin_self, Fin.sum_univ_one]; apply Subtype.ext
    dsimp only [W₁, b₁]; simpa using hfw
  obtain ⟨W₂, hW₂_mem, hc⟩ := (Module.End.isSemisimple_iff.mp hf) W₁ hW₁_mem
  have hW₂ : ∀ x ∈ W₂, f x ∈ W₂ := f.mem_invtSubmodule_iff_forall_mem_of_mem.mp hW₂_mem
  have hdim₁ : Module.finrank ℝ W₁ = 1 := by
    rw [Module.finrank_eq_card_basis b₁, Fintype.card_fin]
  have hdim_sum : Module.finrank ℝ W₁ + Module.finrank ℝ W₂ = n := by
    rw [← Module.finrank_prod, LinearEquiv.finrank_eq (W₁.prodEquivOfIsCompl W₂ hc), hn]
  have hdim₂ : Module.finrank ℝ W₂ = n - 1 := by omega
  obtain ⟨r', l', _, lam', α', ω', b₂, hω'_pos, hM₂⟩ :=
    ih (n - 1) (by omega) hdim₂ (hf.restrict hW₂_mem)
  let b := ((b₁.prod b₂).map (W₁.prodEquivOfIsCompl W₂ hc)).reindex (prependRealEigenEquiv r' l')
  refine ⟨r' + 1, l', by omega, Fin.cons α₀ lam', α', ω', b, hω'_pos, ?_⟩
  rw [toMatrix_reindex_self, toMatrix_isCompl_prod hW₁ hW₂ hc b₁ b₂, hM₁, hM₂,
    reindex_fromBlocks_one_realJordanSum]

private lemma exists_basis_realJordanSum_step_complex.{u} {n : ℕ} {W : Type u} [AddCommGroup W]
    [Module ℝ W] [FiniteDimensional ℝ W] (hn : Module.finrank ℝ W = n) {f : Module.End ℝ W}
    (hf : f.IsSemisimple) {α₀ ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) {u v : W}
    (hli_vu : LinearIndependent ℝ ![v, u])
    (hfu : f u = α₀ • u - ω₀ • v) (hfv : f v = ω₀ • u + α₀ • v)
    (ih : ∀ m < n, ∀ {U : Type u} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U],
      Module.finrank ℝ U = m → ∀ {g : Module.End ℝ U}, g.IsSemisimple →
        ∃ (r l : ℕ) (_ : r + 2 * l = m) (lam : Fin r → ℝ) (α ω : Fin l → ℝ)
          (b : Module.Basis (Fin r ⊕ (Fin l × Fin 2)) ℝ U),
          (∀ j, 0 < ω j) ∧ LinearMap.toMatrix b b g = realJordanSum lam α ω) :
    ∃ (r l : ℕ) (_ : r + 2 * l = n) (lam : Fin r → ℝ) (α ω : Fin l → ℝ)
      (b : Module.Basis (Fin r ⊕ (Fin l × Fin 2)) ℝ W),
      (∀ j, 0 < ω j) ∧ LinearMap.toMatrix b b f = realJordanSum lam α ω := by
  set ω_pos : ℝ := |ω₀|
  have hω_pos : 0 < ω_pos := abs_pos.mpr hω₀
  let vec₂ : Fin 2 → W := if 0 < ω₀ then ![v, u] else ![u, v]
  have hli_two : LinearIndependent ℝ vec₂ := by
    dsimp only [vec₂]; split_ifs with hpos
    · exact hli_vu
    · have hswap : (![u, v] : Fin 2 → W) = ![v, u] ∘ Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl
      rw [hswap]; exact hli_vu.comp (Equiv.swap 0 1) (Equiv.swap 0 1).injective
  let W₁ : Submodule ℝ W := Submodule.span ℝ (Set.range vec₂)
  let b₁ : Module.Basis (Fin 2) ℝ W₁ := Module.Basis.span hli_two
  have hb₁_act : f (vec₂ 0) = α₀ • vec₂ 0 + ω_pos • vec₂ 1 ∧
      f (vec₂ 1) = (-ω_pos) • vec₂ 0 + α₀ • vec₂ 1 := by
    dsimp only [vec₂]; split_ifs with hpos
    · simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val_fin_one, abs_of_pos hpos,
        hfv, hfu, ω_pos]
      exact ⟨add_comm _ _, by rw [sub_eq_add_neg, neg_smul, add_comm]⟩
    · have hneg : ω₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hω₀
      simp only [Fin.isValue, cons_val_zero, cons_val_one, cons_val_fin_one, abs_of_neg hneg,
        hfu, hfv, neg_neg, neg_smul, ω_pos]
      exact ⟨sub_eq_add_neg _ _, trivial⟩
  have hW₁_mem : W₁ ∈ f.invtSubmodule := by
    rw [Module.End.mem_invtSubmodule, Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
    · change f (vec₂ 0) ∈ W₁; rw [hb₁_act.1]
      exact add_mem (Submodule.smul_mem W₁ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem W₁ _ (Submodule.subset_span ⟨1, rfl⟩))
    · change f (vec₂ 1) ∈ W₁; rw [hb₁_act.2]
      exact add_mem (Submodule.smul_mem W₁ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem W₁ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hW₁ : ∀ x ∈ W₁, f x ∈ W₁ := f.mem_invtSubmodule_iff_forall_mem_of_mem.mp hW₁_mem
  have hM₁ : LinearMap.toMatrix b₁ b₁ (f.restrict hW₁) = realJordanTwoBlock α₀ ω_pos := by
    apply (Matrix.toLin b₁ b₁).injective; rw [Matrix.toLin_toMatrix]
    refine b₁.ext fun j ↦ ?_; rw [Matrix.toLin_self, Fin.sum_univ_two]; fin_cases j
    · apply Subtype.ext; dsimp only [W₁, b₁]; simpa using hb₁_act.1
    · apply Subtype.ext; dsimp only [W₁, b₁]; simpa using hb₁_act.2
  obtain ⟨W₂, hW₂_mem, hc⟩ := (Module.End.isSemisimple_iff.mp hf) W₁ hW₁_mem
  have hW₂ : ∀ x ∈ W₂, f x ∈ W₂ := f.mem_invtSubmodule_iff_forall_mem_of_mem.mp hW₂_mem
  have hdim₁ : Module.finrank ℝ W₁ = 2 := by
    rw [Module.finrank_eq_card_basis b₁, Fintype.card_fin]
  have hdim_sum : Module.finrank ℝ W₁ + Module.finrank ℝ W₂ = n := by
    rw [← Module.finrank_prod, LinearEquiv.finrank_eq (W₁.prodEquivOfIsCompl W₂ hc), hn]
  have hdim₂ : Module.finrank ℝ W₂ = n - 2 := by omega
  obtain ⟨r', l', _, lam', α', ω', b₂, hω'_pos, hM₂⟩ :=
    ih (n - 2) (by omega) hdim₂ (hf.restrict hW₂_mem)
  let b := ((b₁.prod b₂).map (W₁.prodEquivOfIsCompl W₂ hc)).reindex (prependTwoBlockEquiv r' l')
  refine ⟨r', l' + 1, by omega, lam', Fin.cons α₀ α', Fin.cons ω_pos ω', b,
    fun j ↦ Fin.cases hω_pos hω'_pos j, ?_⟩
  rw [toMatrix_reindex_self, toMatrix_isCompl_prod hW₁ hW₂ hc b₁ b₂, hM₁, hM₂,
    reindex_fromBlocks_two_realJordanSum]

private lemma exists_basis_realJordanSum_aux.{u} :
    ∀ (n : ℕ) {W : Type u} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W],
      Module.finrank ℝ W = n → ∀ {f : Module.End ℝ W}, f.IsSemisimple →
        ∃ (r l : ℕ) (_ : r + 2 * l = n) (lam : Fin r → ℝ) (α ω : Fin l → ℝ)
          (b : Module.Basis (Fin r ⊕ (Fin l × Fin 2)) ℝ W),
          (∀ j, 0 < ω j) ∧ LinearMap.toMatrix b b f = realJordanSum lam α ω := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ hn f hf
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have : Subsingleton W := Module.finrank_zero_iff.mp hn
      refine ⟨0, 0, rfl, Fin.elim0, Fin.elim0, Fin.elim0, Module.Basis.empty W,
        fun j ↦ Fin.elim0 j, ?_⟩
      ext p _; exact p.elim Fin.elim0 (fun jk ↦ Fin.elim0 jk.1)
    · let e₀ : Module.Basis (Fin n) ℝ W := Module.finBasisOfFinrankEq ℝ W hn
      let A₀ : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix e₀ e₀ f
      have : Inhabited (Fin n) := ⟨⟨0, hn_pos⟩⟩
      have : Nontrivial (Fin n → ℂ) := Pi.nontrivial
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (A₀.map Complex.ofReal).mulVecLin
      obtain ⟨z, hz_mem, hz_ne⟩ := hμ.exists_hasEigenvector
      have hz : A₀.map Complex.ofReal *ᵥ z = ((μ.re : ℂ) + Complex.I * μ.im) • z := by
        have hz' : A₀.map Complex.ofReal *ᵥ z = μ • z := Module.End.mem_eigenspace_iff.mp hz_mem
        rwa [← Complex.re_add_im μ, mul_comm _ Complex.I] at hz'
      have hf_equiv (x : Fin n → ℝ) : f (e₀.equivFun.symm x) = e₀.equivFun.symm (A₀ *ᵥ x) := by
        apply e₀.equivFun.injective; rw [e₀.equivFun.apply_symm_apply, e₀.equivFun_symm_apply]
        rw [map_sum, map_sum]; ext i
        simp [A₀, LinearMap.toMatrix_apply, Matrix.mulVec, dotProduct, mul_comm]
      set x_re : Fin n → ℝ := fun i ↦ (z i).re
      set x_im : Fin n → ℝ := fun i ↦ (z i).im
      obtain ⟨hA_re, hA_im⟩ := mulVec_re_im_of_map_ofReal_eigenvector hz
      by_cases hω₀ : μ.im = 0
      · have hx_ne : x_re ≠ 0 ∨ x_im ≠ 0 := by
          by_contra! hboth
          exact hz_ne (funext fun i ↦ Complex.ext
            (by simpa [x_re] using congr_fun hboth.1 i)
            (by simpa [x_im] using congr_fun hboth.2 i))
        rcases hx_ne with hre_ne | him_ne
        · refine exists_basis_realJordanSum_step_real hn hf (α₀ := μ.re)
            (w := e₀.equivFun.symm x_re)
            (fun h0 ↦ hre_ne (e₀.equivFun.symm.injective (h0.trans (map_zero _).symm))) ?_ ih
          rw [hf_equiv, hA_re, hω₀, zero_smul, sub_zero, map_smul]
        · refine exists_basis_realJordanSum_step_real hn hf (α₀ := μ.re)
            (w := e₀.equivFun.symm x_im)
            (fun h0 ↦ him_ne (e₀.equivFun.symm.injective (h0.trans (map_zero _).symm))) ?_ ih
          rw [hf_equiv, hA_im, hω₀, zero_smul, zero_add, map_smul]
      · have hli_vec : LinearIndependent ℝ ![x_im, x_re] :=
          linearIndependent_im_re_of_map_ofReal_eigenvector hz_ne hω₀ hz
        have hli_vu : LinearIndependent ℝ ![e₀.equivFun.symm x_im, e₀.equivFun.symm x_re] := by
          have hcomp := (e₀.equivFun.symm.toLinearMap.linearIndependent_iff
            e₀.equivFun.symm.ker).mpr hli_vec
          convert hcomp using 1; ext i; fin_cases i <;> rfl
        refine exists_basis_realJordanSum_step_complex hn hf (α₀ := μ.re) hω₀ hli_vu ?_ ?_ ih
        · rw [hf_equiv, hA_re, map_sub, map_smul, map_smul]
        · rw [hf_equiv, hA_im, map_add, map_smul, map_smul]

/-- Coordinate-free real Jordan canonical form: every semisimple endomorphism `f` of a
finite-dimensional real vector space `V` admits an ordered basis in which `f` is represented by
`Matrix.realJordanFin lam α ω` with strictly positive frequencies `ω j > 0`. -/
theorem _root_.Module.End.IsSemisimple.exists_basis_realJordanFin
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {f : Module.End ℝ V} (hf : f.IsSemisimple) :
    ∃ (r l : ℕ) (h : r + 2 * l = Module.finrank ℝ V)
      (lam : Fin r → ℝ) (α ω : Fin l → ℝ)
      (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V),
      (∀ j, 0 < ω j) ∧
      LinearMap.toMatrix b b f =
        (realJordanFin lam α ω).reindex (finCongr h) (finCongr h) := by
  obtain ⟨r, l, h, lam, α, ω, b₀, hω, hb₀⟩ :=
    exists_basis_realJordanSum_aux (Module.finrank ℝ V) rfl hf
  refine ⟨r, l, h, lam, α, ω, (b₀.reindex (realJordanIndexEquiv r l)).reindex (finCongr h), hω, ?_⟩
  rw [toMatrix_reindex_self, toMatrix_reindex_self, hb₀, ← realJordanFin_def]

/-- **Real Jordan canonical form for semisimple real matrices (with positive frequencies)**. -/
theorem exists_realJordanFin_pos_of_isSemisimple {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Module.End.IsSemisimple A.mulVecLin) :
    ∃ (r l : ℕ) (h : r + 2 * l = n) (lam : Fin r → ℝ) (α ω : Fin l → ℝ)
      (T : Matrix.GeneralLinearGroup (Fin n) ℝ), (∀ j, 0 < ω j) ∧
      T⁻¹.val * A * T.val = (realJordanFin lam α ω).reindex (finCongr h) (finCongr h) := by
  obtain ⟨r, l, h₀, lam, α, ω, b₀, hω, hb₀⟩ :=
    exists_basis_realJordanSum_aux n (Module.finrank_fin_fun ℝ) hA
  let b := (b₀.reindex (realJordanIndexEquiv r l)).reindex (finCongr h₀)
  obtain ⟨T, hT⟩ := exists_gl_conj_eq_toMatrix A b
  refine ⟨r, l, h₀, lam, α, ω, T, hω, hT.trans ?_⟩
  rw [toMatrix_reindex_self, toMatrix_reindex_self, hb₀, ← realJordanFin_def]

/-- **Real Jordan canonical form for semisimple real matrices** (Horn & Johnson, p. 202). -/
theorem exists_realJordanFin_of_isSemisimple {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Module.End.IsSemisimple A.mulVecLin) :
    ∃ (r l : ℕ) (h : r + 2 * l = n) (lam : Fin r → ℝ) (α ω : Fin l → ℝ)
      (T : Matrix.GeneralLinearGroup (Fin n) ℝ),
      T⁻¹.val * A * T.val = (realJordanFin lam α ω).reindex (finCongr h) (finCongr h) := by
  obtain ⟨r, l, h, lam, α, ω, T, -, hT⟩ := exists_realJordanFin_pos_of_isSemisimple hA
  exact ⟨r, l, h, lam, α, ω, T, hT⟩

/-- **Real Jordan canonical form for complexification-diagonalizable real matrices**
(`0 < ω j`). -/
theorem exists_realJordanFin_pos_of_isComplexificationDiagonalizable {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsComplexificationDiagonalizable A) :
    ∃ (r l : ℕ) (h : r + 2 * l = n) (lam : Fin r → ℝ) (α ω : Fin l → ℝ)
      (T : Matrix.GeneralLinearGroup (Fin n) ℝ), (∀ j, 0 < ω j) ∧
      T⁻¹.val * A * T.val = (realJordanFin lam α ω).reindex (finCongr h) (finCongr h) :=
  exists_realJordanFin_pos_of_isSemisimple
    (isComplexificationDiagonalizable_iff_isSemisimple.mp hA)

/-- **Real Jordan canonical form for complexification-diagonalizable real matrices** (Horn &
Johnson, *Matrix Analysis*, p. 202). -/
theorem exists_realJordanFin_of_isComplexificationDiagonalizable {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsComplexificationDiagonalizable A) :
    ∃ (r l : ℕ) (h : r + 2 * l = n) (lam : Fin r → ℝ) (α ω : Fin l → ℝ)
      (T : Matrix.GeneralLinearGroup (Fin n) ℝ),
      T⁻¹.val * A * T.val = (realJordanFin lam α ω).reindex (finCongr h) (finCongr h) :=
  exists_realJordanFin_of_isSemisimple (isComplexificationDiagonalizable_iff_isSemisimple.mp hA)

/-- Full equivalence: `A : Matrix (Fin n) (Fin n) ℝ` is complexification-diagonalizable if and
only if `A` is `GL (Fin n) ℝ`-similar to a real Jordan matrix `realJordanFin lam α ω`. -/
theorem isComplexificationDiagonalizable_iff_exists_realJordanFin {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} :
    IsComplexificationDiagonalizable A ↔
      ∃ (r l : ℕ) (h : r + 2 * l = n) (lam : Fin r → ℝ) (α ω : Fin l → ℝ)
        (T : Matrix.GeneralLinearGroup (Fin n) ℝ),
        T⁻¹.val * A * T.val = (realJordanFin lam α ω).reindex (finCongr h) (finCongr h) := by
  refine ⟨exists_realJordanFin_of_isComplexificationDiagonalizable, ?_⟩
  rintro ⟨r, l, h, lam, α, ω, T, hT⟩
  have hRJ : IsComplexificationDiagonalizable (T⁻¹.val * A * T.val) := by
    rw [hT]; exact (isComplexificationDiagonalizable_realJordanFin lam α ω).reindex (finCongr h)
  have hA_eq : A = (T⁻¹)⁻¹.val * (T⁻¹.val * A * T.val) * (T⁻¹).val := by
    rw [inv_inv]; simp [Matrix.mul_assoc, ← Matrix.mul_assoc T.val]
  rw [hA_eq]; exact hRJ.conj T⁻¹

/-- Full equivalence: `Module.End.IsSemisimple A.mulVecLin` holds if and only if `A` is
`GL (Fin n) ℝ`-similar to a real Jordan matrix `realJordanFin lam α ω`. -/
theorem isSemisimple_mulVecLin_iff_exists_realJordanFin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    Module.End.IsSemisimple A.mulVecLin ↔
      ∃ (r l : ℕ) (h : r + 2 * l = n) (lam : Fin r → ℝ) (α ω : Fin l → ℝ)
        (T : Matrix.GeneralLinearGroup (Fin n) ℝ),
        T⁻¹.val * A * T.val = (realJordanFin lam α ω).reindex (finCongr h) (finCongr h) := by
  rw [← isComplexificationDiagonalizable_iff_isSemisimple,
    isComplexificationDiagonalizable_iff_exists_realJordanFin]

/-! ### 6. Concrete benchmark witnesses and hypothesis sharpness -/

/-- Positive `3 × 3` real Jordan benchmark `realJordanFin ![2] ![1] ![3]` (`r = 1`, `l = 1`):
non-diagonal, complexification-diagonalizable, and semisimple with spectrum
`{2, 1 + 3i, 1 - 3i}`, yet not diagonalizable by similarity over `ℝ`. -/
theorem realJordanFin_fin3_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := realJordanFin ![2] ![1] ![3]
    ¬ A.IsDiag ∧
      IsComplexificationDiagonalizable A ∧
      Module.End.IsSemisimple A.mulVecLin ∧
      spectrum ℂ (A.map Complex.ofReal) =
        ({(2 : ℂ)} ∪ {(1 : ℂ) + Complex.I * 3} ∪ {(1 : ℂ) - Complex.I * 3}) ∧
      ¬ ∃ (Q : Matrix.GeneralLinearGroup (Fin 3) ℝ) (d : Fin 3 → ℝ),
          Q⁻¹.val * A * Q.val = Matrix.diagonal d := by
  intro A
  have hndiag : ¬ A.IsDiag := fun h ↦ by
    have h12 := h (by decide : realJordanIndexEquiv 1 1 (Sum.inr (0, 0)) ≠
      realJordanIndexEquiv 1 1 (Sum.inr (0, 1)))
    simp [A, realJordanFin_def] at h12
  have hcd : IsComplexificationDiagonalizable A :=
    isComplexificationDiagonalizable_realJordanFin ![2] ![1] ![3]
  have hss : Module.End.IsSemisimple A.mulVecLin :=
    isComplexificationDiagonalizable_iff_isSemisimple.mp hcd
  have hspec : spectrum ℂ (A.map Complex.ofReal) =
      ({(2 : ℂ)} ∪ {(1 : ℂ) + Complex.I * 3} ∪ {(1 : ℂ) - Complex.I * 3}) := by
    rw [spectrum_map_ofReal_realJordanFin]
    simp only [Matrix.cons_val_fin_one, Set.range_const]; rfl
  refine ⟨hndiag, hcd, hss, hspec, ?_⟩
  rintro ⟨Q, d, hQ⟩
  let Qc : Matrix.GeneralLinearGroup (Fin 3) ℂ := Units.map ofRealMatrixAlgHom.toMonoidHom Q
  have hQc : Qc⁻¹.val * A.map Complex.ofReal * Qc.val = Matrix.diagonal (fun i ↦ (d i : ℂ)) := by
    have hmap := congr_arg ofRealMatrixAlgHom hQ
    rw [map_mul, map_mul] at hmap
    exact hmap.trans (by ext i j; by_cases hij : i = j <;> simp [ofRealMatrixAlgHom_apply, hij])
  have hspec_eq := AlgEquiv.spectrum_eq (conjByGLAlgEquiv Qc) (A.map Complex.ofReal)
  change spectrum ℂ (Qc⁻¹.val * A.map Complex.ofReal * Qc.val) =
    spectrum ℂ (A.map Complex.ofReal) at hspec_eq
  rw [hQc, _root_.spectrum_diagonal, hspec] at hspec_eq
  obtain ⟨i, hi⟩ : (1 : ℂ) + Complex.I * 3 ∈ Set.range (fun i : Fin 3 ↦ (d i : ℂ)) :=
    hspec_eq ▸ Or.inl (Or.inr rfl)
  simpa using congr_arg Complex.im hi

/-- Sharpness counterexample: `[[1, 1], [0, 1]]` is not semisimple on `Fin 2 → ℝ`. -/
theorem not_isSemisimple_shearFinTwo :
    ¬ Module.End.IsSemisimple (Matrix.of ![![(1 : ℝ), 1], ![0, 1]]).mulVecLin := by
  set S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  intro hss
  have hss' : Module.End.IsSemisimple ((S - 1).mulVecLin : Module.End ℝ (Fin 2 → ℝ)) := by
    have heq : ((S.mulVecLin : Module.End ℝ (Fin 2 → ℝ)) -
        algebraMap ℝ (Module.End ℝ (Fin 2 → ℝ)) 1) = (S - 1).mulVecLin := by
      ext x i; simp [Algebra.algebraMap_eq_smul_one]
    exact heq ▸ (Module.End.isSemisimple_sub_algebraMap_iff (μ := (1 : ℝ))).mpr hss
  have hnil : IsNilpotent ((S - 1).mulVecLin : Module.End ℝ (Fin 2 → ℝ)) := by
    refine ⟨2, ?_⟩
    have hsq : (S - 1) ^ 2 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S, sq, Matrix.mul_apply, Fin.sum_univ_two]
    change Matrix.toLinAlgEquiv' (S - 1) ^ 2 = 0
    rw [← map_pow, hsq, map_zero]
  have h0 := Matrix.toLinAlgEquiv'.injective
    ((Module.End.eq_zero_of_isNilpotent_isSemisimple hnil hss').trans (map_zero _).symm)
  simpa [S] using congr_fun₂ h0 0 1

/-- Sharpness counterexample: `[[1, 1], [0, 1]]` is not complexification-diagonalizable. -/
theorem not_isComplexificationDiagonalizable_shearFinTwo :
    ¬ IsComplexificationDiagonalizable (Matrix.of ![![(1 : ℝ), 1], ![0, 1]]) :=
  mt isComplexificationDiagonalizable_iff_isSemisimple.mp not_isSemisimple_shearFinTwo

/-- Sharpness counterexample: `[[1, 1], [0, 1]]` is not `GL (Fin 2) ℝ`-similar to any real Jordan
matrix `realJordanFin lam α ω`. -/
theorem not_exists_realJordanFin_shearFinTwo :
    ¬ ∃ (r l : ℕ) (h : r + 2 * l = 2) (lam : Fin r → ℝ) (α ω : Fin l → ℝ)
        (T : Matrix.GeneralLinearGroup (Fin 2) ℝ),
        T⁻¹.val * Matrix.of ![![(1 : ℝ), 1], ![0, 1]] * T.val =
          (realJordanFin lam α ω).reindex (finCongr h) (finCongr h) :=
  mt isComplexificationDiagonalizable_iff_exists_realJordanFin.mpr
    not_isComplexificationDiagonalizable_shearFinTwo

end Matrix
