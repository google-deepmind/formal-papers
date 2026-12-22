/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ComplexHessian.GardingCone
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.MeanInequalities

/-!
# Hermitian Minkowski Determinant Inequality and Real–Complex Hessian Comparison

Hermitian Minkowski determinant inequality and concavity of `A ↦ (det A).re ^ (1 / n)` on the
positive semidefinite cone of complex Hermitian matrices, together with the standard real complex
structure matrix `J`, the real-symmetric-to-Hermitian averaging map `Complex.realSymmToHermitian`,
the block determinant identity `det ((M + Jᵀ M J) / 2) = (det (realSymmToHermitian M)).re ^ 2`,
the real-to-complex determinant comparison `det M ≤ (det (realSymmToHermitian M)).re ^ 2`, and
its specialization to the real and complex Hessians of functions on `EuclideanSpace ℂ (Fin n)`.

## Main declarations

* **Hermitian determinant positivity & Minkowski inequality**:
  `Complex.det_im_eq_zero_of_isHermitian`, `Complex.det_re_nonneg_of_posSemidef`,
  `Complex.det_re_pos_of_posDef`, `Complex.det_re_rpow_add_ge`, `Complex.rpow_det_re_add_ge`,
  `Complex.rpow_det_add_ge_real`, `Complex.concaveOn_det_re_rpow`,
  `Complex.concaveOn_rpow_det_re`.
* **Complex structure & real-to-Hermitian block determinant**:
  `Complex.complexStructureMatrix`, `Complex.complexStructureMatrix_transpose`,
  `Complex.complexStructureMatrix_mul_self`, `Complex.complexStructureMatrix_transpose_mul_self`,
  `Complex.complexStructureMatrix_det`, `Complex.realSymmToHermitian`,
  `Complex.realSymmToHermitian_isHermitian`, `Complex.realSymmToHermitian_posSemidef`,
  `Complex.realSymmToHermitian_posDef`, `Complex.det_half_add_conj_complexStructureMatrix`,
  `Complex.det_le_sq_det_re_realSymmToHermitian`,
  `Complex.rpow_det_le_rpow_det_re_realSymmToHermitian`.
* **Real and complex Hessian comparison on `ℂⁿ`**:
  `Complex.realHessianMatrix`, `Complex.isHermitian_realHessianMatrix`,
  `Complex.realSymmToHermitian_realHessianMatrix`,
  `Complex.det_realHessianMatrix_eq_det_hessianOperator`,
  `Complex.det_realHessianMatrix_avg_eq`, `Complex.det_realHessianMatrix_le`,
  `Complex.rpow_det_realHessianMatrix_le`, `Complex.posSemidef_realHessianMatrix_of_convexOn`,
  `Complex.det_realHessianMatrix_le_of_convexOn`,
  `Complex.rpow_det_realHessianMatrix_le_of_convexOn`.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Finset Matrix
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace Matrix Topology

namespace Complex

/-! ### Hermitian Determinant Reality and Minkowski Inequality -/

section HermitianMinkowski

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of a complex Hermitian matrix has zero imaginary part. -/
theorem det_im_eq_zero_of_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.det.im = 0 := by
  have h := congrArg Matrix.det hA.eq
  rw [Matrix.det_conjTranspose] at h
  exact Complex.conj_eq_iff_im.mp h

/-- The real part of the determinant of a complex Hermitian positive semidefinite matrix is
nonnegative. -/
theorem det_re_nonneg_of_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    0 ≤ A.det.re :=
  (Complex.le_def.mp hA.det_nonneg).1

/-- The real part of the determinant of a complex Hermitian positive definite matrix is strictly
positive. -/
theorem det_re_pos_of_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    0 < A.det.re := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]
  exact Finset.prod_pos fun i _ ↦ hA.eigenvalues_pos i

/-- Base case of the Hermitian Minkowski determinant inequality against the identity matrix:
`1 + (det M).re ^ (1 / |ι|) ≤ (det (1 + M)).re ^ (1 / |ι|)` for Hermitian PSD `M`. -/
private lemma one_add_det_re_rpow_le [Nonempty ι] {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    1 + M.det.re ^ (Fintype.card ι : ℝ)⁻¹ ≤ (1 + M).det.re ^ (Fintype.card ι : ℝ)⁻¹ := by
  have hμ := hM.eigenvalues_nonneg
  have hw : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
    simp [Finset.card_univ, Fintype.card_ne_zero]
  have hdet : M.det.re = ∏ i : ι, hM.isHermitian.eigenvalues i := by
    rw [hM.isHermitian.det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  have hdet_one_add : (1 + M).det.re = ∏ i : ι, (1 + hM.isHermitian.eigenvalues i) := by
    have h1 : (1 + M).det = ∏ i : ι, (1 + (hM.isHermitian.eigenvalues i : ℂ)) := by
      simpa [sub_eq_add_neg] using hM.isHermitian.det_one_sub_smul (-1 : ℂ)
    rw [h1]
    have hcast : (∏ i : ι, (1 + (hM.isHermitian.eigenvalues i : ℂ))) =
        ((∏ i : ι, (1 + hM.isHermitian.eigenvalues i) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  rw [hdet, hdet_one_add, ← Real.finsetProd_rpow _ _ fun i _ ↦ hμ i,
    ← Real.finsetProd_rpow _ _ fun i _ ↦ add_nonneg zero_le_one (hμ i)]
  simpa using Real.prod_rpow_add_prod_rpow_le_prod_add_rpow Finset.univ
    (w := fun _ ↦ (Fintype.card ι : ℝ)⁻¹) (a := fun _ ↦ 1)
    (fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg _)) hw (fun _ _ ↦ zero_le_one) fun i _ ↦ hμ i

/-- **Hermitian Minkowski determinant inequality** over an arbitrary nonempty finite index type `ι`:
for Hermitian positive semidefinite matrices `A, B : Matrix ι ι ℂ`,
`A.det.re ^ (|ι| : ℝ)⁻¹ + B.det.re ^ (|ι| : ℝ)⁻¹ ≤ (A + B).det.re ^ (|ι| : ℝ)⁻¹`. -/
theorem det_re_rpow_add_ge [Nonempty ι] {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det.re ^ (Fintype.card ι : ℝ)⁻¹ + B.det.re ^ (Fintype.card ι : ℝ)⁻¹ ≤
      (A + B).det.re ^ (Fintype.card ι : ℝ)⁻¹ := by
  have hr : (Fintype.card ι : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  wlog hA' : A.PosDef generalizing A B
  · by_cases hB' : B.PosDef
    · simpa only [add_comm] using this hB hA hB'
    have hdetA0 : A.det = 0 := not_not.1 (mt hA.posDef_iff_det_ne_zero.2 hA')
    have hdetB0 : B.det = 0 := not_not.1 (mt hB.posDef_iff_det_ne_zero.2 hB')
    rw [hdetA0, hdetB0, Complex.zero_re, Real.zero_rpow hr, add_zero]
    exact Real.rpow_nonneg (det_re_nonneg_of_posSemidef (hA.add hB)) _
  let U : Matrix ι ι ℂ := hA'.isHermitian.eigenvectorUnitary
  have hU_mul : star U * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hA'.isHermitian.eigenvectorUnitary.property
  have hU_mul' : U * star U = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hA'.isHermitian.eigenvectorUnitary.property
  let d : ι → ℝ := fun i ↦ Real.sqrt (hA'.isHermitian.eigenvalues i)
  have hd_pos : ∀ i : ι, 0 < d i := fun i ↦ Real.sqrt_pos.mpr (hA'.eigenvalues_pos i)
  let C : Matrix ι ι ℂ := U * Matrix.diagonal (fun i ↦ (d i : ℂ)) * star U
  let D : Matrix ι ι ℂ := U * Matrix.diagonal (fun i ↦ ((d i)⁻¹ : ℂ)) * star U
  have hD_herm : D.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    simp only [D, star_mul, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.conjTranspose_conjTranspose, mul_assoc]
    have hdiag : Matrix.diagonal (star fun i : ι ↦ ((d i)⁻¹ : ℂ)) =
        Matrix.diagonal fun i : ι ↦ ((d i)⁻¹ : ℂ) := by
      congr 1; ext i; simp
    rw [hdiag]
  have hCC : C * C = A := by
    have h1 : C * C = U * (Matrix.diagonal (fun i ↦ (d i : ℂ)) *
        Matrix.diagonal (fun i ↦ (d i : ℂ))) * star U := by
      simp only [C, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU_mul, Matrix.one_mul]
    rw [h1, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i ↦ (d i : ℂ) * (d i : ℂ)) =
        Matrix.diagonal (fun i ↦ (hA'.isHermitian.eigenvalues i : ℂ)) := by
      congr 1; ext i
      have hsq : d i * d i = hA'.isHermitian.eigenvalues i :=
        Real.mul_self_sqrt (hA'.eigenvalues_pos i).le
      exact_mod_cast hsq
    rw [hdiag]
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hA'.isHermitian.spectral_theorem.symm
  have hCD : C * D = 1 := by
    have h1 : C * D = U * (Matrix.diagonal (fun i ↦ (d i : ℂ)) *
        Matrix.diagonal (fun i ↦ ((d i)⁻¹ : ℂ))) * star U := by
      simp only [C, D, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU_mul, Matrix.one_mul]
    rw [h1, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i ↦ (d i : ℂ) * ((d i)⁻¹ : ℂ)) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hne : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd_pos i).ne'
        simp [mul_inv_cancel₀ hne]
      · simp [hij]
    rw [hdiag, Matrix.mul_one, hU_mul']
  have hDC : D * C = 1 := by
    have h1 : D * C = U * (Matrix.diagonal (fun i ↦ ((d i)⁻¹ : ℂ)) *
        Matrix.diagonal (fun i ↦ (d i : ℂ))) * star U := by
      simp only [C, D, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU_mul, Matrix.one_mul]
    rw [h1, Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i ↦ ((d i)⁻¹ : ℂ) * (d i : ℂ)) = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have hne : (d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd_pos i).ne'
        simp [inv_mul_cancel₀ hne]
      · simp [hij]
    rw [hdiag, Matrix.mul_one, hU_mul']
  let M : Matrix ι ι ℂ := D * B * D
  have hM : M.PosSemidef := by
    simpa only [M, hD_herm.eq] using hB.mul_mul_conjTranspose_same D
  have hBM : B = C * M * C := by
    calc
      B = 1 * B * 1 := by simp
      _ = (C * D) * B * (D * C) := by rw [hCD, hDC]
      _ = C * M * C := by simp only [M, Matrix.mul_assoc]
  have hAB : A + B = C * (1 + M) * C := by
    rw [hBM, ← hCC, mul_add, add_mul, Matrix.mul_one]
  have hA_im : A.det.im = 0 := det_im_eq_zero_of_isHermitian hA'.isHermitian
  have hdetB_re : B.det.re = A.det.re * M.det.re := by
    have hdetB : B.det = A.det * M.det := by
      rw [hBM, ← hCC]
      simp only [Matrix.det_mul]
      ring
    rw [hdetB, Complex.mul_re, hA_im, zero_mul, sub_zero]
  have hdetAB_re : (A + B).det.re = A.det.re * (1 + M).det.re := by
    have hdetAB : (A + B).det = A.det * (1 + M).det := by
      rw [hAB, ← hCC]
      simp only [Matrix.det_mul]
      ring
    rw [hdetAB, Complex.mul_re, hA_im, zero_mul, sub_zero]
  have hdetA_pos : 0 < A.det.re := det_re_pos_of_posDef hA'
  rw [hdetB_re, hdetAB_re,
    Real.mul_rpow hdetA_pos.le (det_re_nonneg_of_posSemidef hM),
    Real.mul_rpow hdetA_pos.le (det_re_nonneg_of_posSemidef (Matrix.PosSemidef.one.add hM)),
    ← mul_one_add]
  exact mul_le_mul_of_nonneg_left (one_add_det_re_rpow_le hM) (Real.rpow_nonneg hdetA_pos.le _)

/-- **Hermitian Minkowski determinant inequality** on `Fin n`: for `0 < n` and Hermitian positive
semidefinite matrices `A, B : Matrix (Fin n) (Fin n) ℂ`,
`A.det.re ^ (1 / n) + B.det.re ^ (1 / n) ≤ (A + B).det.re ^ (1 / n)`. -/
theorem rpow_det_re_add_ge {n : ℕ} (hn : 0 < n) {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det.re ^ (1 / (n : ℝ)) + B.det.re ^ (1 / (n : ℝ)) ≤
      (A + B).det.re ^ (1 / (n : ℝ)) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  simpa only [one_div, Fintype.card_fin] using det_re_rpow_add_ge hA hB

/-- **Real Minkowski determinant inequality** on `Fin m`: for `0 < m` and real positive semidefinite
matrices `A, B : Matrix (Fin m) (Fin m) ℝ`,
`A.det ^ (1 / m) + B.det ^ (1 / m) ≤ (A + B).det ^ (1 / m)`. -/
theorem rpow_det_add_ge_real {m : ℕ} (hm : 0 < m) {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det ^ (1 / (m : ℝ)) + B.det ^ (1 / (m : ℝ)) ≤
      (A + B).det ^ (1 / (m : ℝ)) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  simpa only [one_div, Fintype.card_fin] using hA.det_rpow_add_det_rpow_le hB

/-- `A ↦ A.det.re ^ (|ι| : ℝ)⁻¹` is concave on the cone of complex Hermitian positive semidefinite
matrices `Matrix ι ι ℂ`. -/
theorem concaveOn_det_re_rpow :
    ConcaveOn ℝ {A : Matrix ι ι ℂ | A.PosSemidef}
      (fun A ↦ A.det.re ^ (Fintype.card ι : ℝ)⁻¹) := by
  have hsmul : ∀ {c : ℝ}, 0 ≤ c → ∀ {A : Matrix ι ι ℂ}, A.PosSemidef → (c • A).PosSemidef := by
    intro c hc A hA
    have heq : (c • A : Matrix ι ι ℂ) = (c : ℂ) • A := by
      ext i j; simp [Complex.real_smul]
    rw [heq]
    exact hA.smul (by simp [Complex.le_def, hc])
  refine ⟨fun A hA B hB a b ha hb _ ↦ (hsmul ha hA).add (hsmul hb hB), ?_⟩
  intro A hA B hB a b ha hb _
  cases isEmpty_or_nonempty ι with
  | inl _ => simp_all
  | inr _ =>
    have hhom : ∀ {c : ℝ}, 0 ≤ c → ∀ {M : Matrix ι ι ℂ}, M.PosSemidef →
        (c • M).det.re ^ (Fintype.card ι : ℝ)⁻¹ =
          c * M.det.re ^ (Fintype.card ι : ℝ)⁻¹ := by
      intro c hc M hM
      have heq : (c • M : Matrix ι ι ℂ) = (c : ℂ) • M := by
        ext i j; simp [Complex.real_smul]
      rw [heq, Matrix.det_smul]
      have hcast : ((c : ℂ) ^ Fintype.card ι * M.det).re = c ^ Fintype.card ι * M.det.re := by
        rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
      rw [hcast, Real.mul_rpow (pow_nonneg hc _) (det_re_nonneg_of_posSemidef hM),
        Real.pow_rpow_inv_natCast hc Fintype.card_ne_zero]
    simpa only [smul_eq_mul, hhom ha hA, hhom hb hB] using
      det_re_rpow_add_ge (hsmul ha hA) (hsmul hb hB)

/-- `A ↦ A.det.re ^ (1 / n)` is concave on the cone of complex Hermitian positive semidefinite
`n × n` matrices. -/
theorem concaveOn_rpow_det_re (n : ℕ) :
    ConcaveOn ℝ {A : Matrix (Fin n) (Fin n) ℂ | A.PosSemidef}
      (fun A ↦ A.det.re ^ (1 / (n : ℝ))) := by
  simpa only [one_div, Fintype.card_fin] using concaveOn_det_re_rpow (ι := Fin n)

end HermitianMinkowski

/-! ### Complex Structure Matrix, `realSymmToHermitian`, and Block Determinant Identity -/

section RealToHermitian

variable {n : ℕ}

/-- The standard `2n × 2n` real complex structure matrix $J = \begin{pmatrix} 0 & -I_n \\ I_n & 0
\end{pmatrix}$ representing multiplication by `I` on `ℂⁿ ≃ ℝⁿ ⊕ ℝⁿ`. -/
def complexStructureMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks 0 (-1) 1 0

/-- Explicit block unfolding of `Complex.complexStructureMatrix`. -/
theorem complexStructureMatrix_def (n : ℕ) :
    complexStructureMatrix n = Matrix.fromBlocks 0 (-1) 1 0 := rfl

@[simp]
theorem complexStructureMatrix_inl_inl (i j : Fin n) :
    complexStructureMatrix n (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp]
theorem complexStructureMatrix_inl_inr (i j : Fin n) :
    complexStructureMatrix n (Sum.inl i) (Sum.inr j) = -(1 : Matrix (Fin n) (Fin n) ℝ) i j := rfl

@[simp]
theorem complexStructureMatrix_inr_inl (i j : Fin n) :
    complexStructureMatrix n (Sum.inr i) (Sum.inl j) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := rfl

@[simp]
theorem complexStructureMatrix_inr_inr (i j : Fin n) :
    complexStructureMatrix n (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- The transpose of `complexStructureMatrix n` is its negation: `Jᵀ = -J`. -/
theorem complexStructureMatrix_transpose (n : ℕ) :
    (complexStructureMatrix n)ᵀ = -complexStructureMatrix n := by
  simp [complexStructureMatrix_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]

/-- Squaring `complexStructureMatrix n` yields `-1`: `J * J = -1`. -/
theorem complexStructureMatrix_mul_self (n : ℕ) :
    complexStructureMatrix n * complexStructureMatrix n = -1 := by
  rw [complexStructureMatrix_def, Matrix.fromBlocks_multiply]
  simp [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]

/-- `complexStructureMatrix n` is orthogonal: `Jᵀ * J = 1`. -/
theorem complexStructureMatrix_transpose_mul_self (n : ℕ) :
    (complexStructureMatrix n)ᵀ * complexStructureMatrix n = 1 := by
  rw [complexStructureMatrix_transpose, neg_mul, complexStructureMatrix_mul_self, neg_neg]

/-- `complexStructureMatrix n` is orthogonal: `J * Jᵀ = 1`. -/
theorem complexStructureMatrix_mul_transpose_self (n : ℕ) :
    complexStructureMatrix n * (complexStructureMatrix n)ᵀ = 1 := by
  rw [complexStructureMatrix_transpose, mul_neg, complexStructureMatrix_mul_self, neg_neg]

/-- The determinant of `complexStructureMatrix n` equals `1`. -/
@[simp]
theorem complexStructureMatrix_det (n : ℕ) : (complexStructureMatrix n).det = 1 := by
  have hfac : complexStructureMatrix n =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 1 1 *
        Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0 1 *
        Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 1 1 := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [complexStructureMatrix_def]
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one]
  ring

/-- The Hermitian part of a `2n × 2n` real matrix `M` with respect to the standard complex
structure: for block form $M = \begin{pmatrix} A & B \\ C & D \end{pmatrix}$,
`realSymmToHermitian M` has entries $\tfrac{1}{2}((A + D)_{ij} + i (C - B)_{ij})$.
On the real Hessian of a function `φ : ℂⁿ → ℝ`, this equals `2 • leviMatrix φ z`. -/
def realSymmToHermitian (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    ⟨(M (Sum.inl i) (Sum.inl j) + M (Sum.inr i) (Sum.inr j)) / 2,
     (M (Sum.inr i) (Sum.inl j) - M (Sum.inl i) (Sum.inr j)) / 2⟩

/-- Explicit unfolding of `Complex.realSymmToHermitian`. -/
theorem realSymmToHermitian_def (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    realSymmToHermitian M = Matrix.of fun i j ↦
      ⟨(M (Sum.inl i) (Sum.inl j) + M (Sum.inr i) (Sum.inr j)) / 2,
       (M (Sum.inr i) (Sum.inl j) - M (Sum.inl i) (Sum.inr j)) / 2⟩ := rfl

@[simp, grind =]
theorem realSymmToHermitian_apply_re (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (i j : Fin n) :
    (realSymmToHermitian M i j).re =
      (M (Sum.inl i) (Sum.inl j) + M (Sum.inr i) (Sum.inr j)) / 2 := rfl

@[simp, grind =]
theorem realSymmToHermitian_apply_im (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (i j : Fin n) :
    (realSymmToHermitian M i j).im =
      (M (Sum.inr i) (Sum.inl j) - M (Sum.inl i) (Sum.inr j)) / 2 := rfl

@[simp]
theorem realSymmToHermitian_zero :
    realSymmToHermitian (0 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = 0 := by
  ext i j; apply Complex.ext <;> simp

@[simp]
theorem realSymmToHermitian_one :
    realSymmToHermitian (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) = 1 := by
  ext i j; apply Complex.ext <;> (by_cases hij : i = j <;> simp [hij, Matrix.one_apply])

/-- Additivity of `Complex.realSymmToHermitian`. -/
theorem realSymmToHermitian_add (M N : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    realSymmToHermitian (M + N) = realSymmToHermitian M + realSymmToHermitian N := by
  ext i j; apply Complex.ext <;> simp <;> ring

/-- Real scalar homogeneity of `Complex.realSymmToHermitian`. -/
theorem realSymmToHermitian_smul (c : ℝ) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    realSymmToHermitian (c • M) = (c : ℂ) • realSymmToHermitian M := by
  ext i j; apply Complex.ext <;> simp <;> ring

/-- If `M` is real symmetric (`M.IsHermitian`), then `realSymmToHermitian M` is complex Hermitian.
-/
theorem realSymmToHermitian_isHermitian {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.IsHermitian) : (realSymmToHermitian M).IsHermitian := by
  ext i j
  have hsym : ∀ a b, M b a = M a b := fun a b ↦ by
    have := congrArg (fun K : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ↦ K a b) hM.eq
    simpa [Matrix.conjTranspose_apply] using this
  apply Complex.ext
  · simp [Matrix.conjTranspose_apply, hsym]
  · simp [Matrix.conjTranspose_apply, hsym]; ring

/-- Quadratic-form identity relating `realSymmToHermitian M` on `v = x + i y` to the average of
`M` on `(x, y)` and `J (x, y) = (-y, x)`. -/
theorem dotProduct_realSymmToHermitian_mulVec {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.IsHermitian) (v : Fin n → ℂ) :
    star v ⬝ᵥ (realSymmToHermitian M *ᵥ v) =
      (((Sum.elim (fun i ↦ (v i).re) (fun i ↦ (v i).im) ⬝ᵥ
          (M *ᵥ Sum.elim (fun i ↦ (v i).re) (fun i ↦ (v i).im)) +
        Sum.elim (fun i ↦ -(v i).im) (fun i ↦ (v i).re) ⬝ᵥ
          (M *ᵥ Sum.elim (fun i ↦ -(v i).im) (fun i ↦ (v i).re))) / 2 : ℝ) : ℂ) := by
  have hH := realSymmToHermitian_isHermitian hM
  apply Complex.ext
  · have hlhs : (star v ⬝ᵥ (realSymmToHermitian M *ᵥ v)).re =
        ∑ i : Fin n, ∑ j : Fin n,
          ((v i).re * ((realSymmToHermitian M i j).re * (v j).re -
              (realSymmToHermitian M i j).im * (v j).im) +
           (v i).im * ((realSymmToHermitian M i j).re * (v j).im +
              (realSymmToHermitian M i j).im * (v j).re)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum,
        Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hrhs :
        (Sum.elim (fun i ↦ (v i).re) (fun i ↦ (v i).im) ⬝ᵥ
            (M *ᵥ Sum.elim (fun i ↦ (v i).re) (fun i ↦ (v i).im)) +
          Sum.elim (fun i ↦ -(v i).im) (fun i ↦ (v i).re) ⬝ᵥ
            (M *ᵥ Sum.elim (fun i ↦ -(v i).im) (fun i ↦ (v i).re))) / 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (((v i).re * (M (Sum.inl i) (Sum.inl j) * (v j).re +
              M (Sum.inl i) (Sum.inr j) * (v j).im) +
            (v i).im * (M (Sum.inr i) (Sum.inl j) * (v j).re +
              M (Sum.inr i) (Sum.inr j) * (v j).im) +
            (-(v i).im * (M (Sum.inl i) (Sum.inl j) * -(v j).im +
              M (Sum.inl i) (Sum.inr j) * (v j).re) +
            (v i).re * (M (Sum.inr i) (Sum.inl j) * -(v j).im +
              M (Sum.inr i) (Sum.inr j) * (v j).re))) / 2) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    rw [Complex.ofReal_re, hlhs, hrhs]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [realSymmToHermitian_apply_re, realSymmToHermitian_apply_im]
    ring
  · simp only [Complex.ofReal_im]
    have hconj : star (star v ⬝ᵥ (realSymmToHermitian M *ᵥ v)) =
        star v ⬝ᵥ (realSymmToHermitian M *ᵥ v) := by
      calc star (star v ⬝ᵥ (realSymmToHermitian M *ᵥ v))
          = (star v ᵥ* (realSymmToHermitian M)ᴴ) ⬝ᵥ v := by
            rw [star_dotProduct, star_mulVec, star_star]
        _ = star v ⬝ᵥ ((realSymmToHermitian M)ᴴ *ᵥ v) := (dotProduct_mulVec _ _ _).symm
        _ = star v ⬝ᵥ (realSymmToHermitian M *ᵥ v) := by rw [hH.eq]
    exact Complex.conj_eq_iff_im.mp hconj

/-- If `M` is real positive semidefinite, then `realSymmToHermitian M` is complex Hermitian
positive semidefinite. -/
theorem realSymmToHermitian_posSemidef {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosSemidef) : (realSymmToHermitian M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨realSymmToHermitian_isHermitian hM.isHermitian, fun v ↦ ?_⟩
  rw [dotProduct_realSymmToHermitian_mulVec hM.isHermitian v, Complex.le_def]
  exact ⟨div_nonneg (add_nonneg (hM.dotProduct_mulVec_nonneg _) (hM.dotProduct_mulVec_nonneg _))
    (by norm_num), by simp⟩

/-- If `M` is real positive definite, then `realSymmToHermitian M` is complex Hermitian positive
definite. -/
theorem realSymmToHermitian_posDef {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hM : M.PosDef) : (realSymmToHermitian M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨realSymmToHermitian_isHermitian hM.isHermitian, fun v hv ↦ ?_⟩
  rw [dotProduct_realSymmToHermitian_mulVec hM.isHermitian v, Complex.lt_def]
  have hu : Sum.elim (fun i ↦ (v i).re) (fun i ↦ (v i).im) ≠ 0 := by
    intro h0
    apply hv
    ext i
    apply Complex.ext
    · simpa using congrFun h0 (Sum.inl i)
    · simpa using congrFun h0 (Sum.inr i)
  exact ⟨div_pos (add_pos_of_pos_of_nonneg (hM.dotProduct_mulVec_pos hu)
    (hM.posSemidef.dotProduct_mulVec_nonneg _)) (by norm_num), by simp⟩

/-- **Complexified block determinant identity**: for any `2n × 2n` real matrix `M`, the determinant
of the `J`-averaged matrix `(1 / 2) • (M + Jᵀ * M * J)` equals the squared modulus of
`det (realSymmToHermitian M)`. -/
theorem det_half_add_conj_complexStructureMatrix_eq_normSq
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) :
    ((1 / 2 : ℝ) • (M + (complexStructureMatrix n)ᵀ * M * complexStructureMatrix n)).det =
      Complex.normSq (realSymmToHermitian M).det := by
  let Mavg : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    (1 / 2 : ℝ) • (M + (complexStructureMatrix n)ᵀ * M * complexStructureMatrix n)
  let H : Matrix (Fin n) (Fin n) ℂ := realSymmToHermitian M
  let P : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j ↦ (((M (Sum.inl i) (Sum.inl j) + M (Sum.inr i) (Sum.inr j)) / 2 : ℝ) : ℂ)
  let Q : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j ↦ (((M (Sum.inr i) (Sum.inl j) - M (Sum.inl i) (Sum.inr j)) / 2 : ℝ) : ℂ)
  have hH_eq : H = P + Complex.I • Q := by
    ext i j; apply Complex.ext <;> simp [H, P, Q]
  have hHconj_eq : H.map (starRingEnd ℂ) = P - Complex.I • Q := by
    ext i j; apply Complex.ext <;> simp [H, P, Q]
  have hJMJ : (complexStructureMatrix n)ᵀ * M * complexStructureMatrix n =
      Matrix.fromBlocks M.toBlocks₂₂ (-M.toBlocks₂₁) (-M.toBlocks₁₂) M.toBlocks₁₁ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    rw [complexStructureMatrix_transpose, complexStructureMatrix_def, Matrix.fromBlocks_neg,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  have hMavg_map : Mavg.map Complex.ofReal = Matrix.fromBlocks P (-Q) Q P := by
    have hMavg_blocks : Mavg =
        (1 / 2 : ℝ) • (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ +
          Matrix.fromBlocks M.toBlocks₂₂ (-M.toBlocks₂₁) (-M.toBlocks₁₂) M.toBlocks₁₁) := by
      simp only [Mavg, ← hJMJ, Matrix.fromBlocks_toBlocks]
    rw [hMavg_blocks]
    ext a b
    cases a <;> cases b <;>
      simp [P, Q, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂] <;>
      ring
  let W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromBlocks 1 1 (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))
      (-(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)))
  let Winv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
    (1 / 2 : ℂ) • Matrix.fromBlocks 1 (-(Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) 1
      (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))
  have hWinvW : Winv * W = 1 := by
    simp only [Winv, W, Matrix.smul_mul, Matrix.fromBlocks_multiply, Matrix.mul_one,
      Matrix.mul_neg, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
    ext a b
    cases a <;> cases b <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply] <;>
      split_ifs <;> ring
  have hconj : Winv * Mavg.map Complex.ofReal * W =
      Matrix.fromBlocks (H.map (starRingEnd ℂ)) 0 0 H := by
    rw [hMavg_map, hHconj_eq, hH_eq]
    simp only [Winv, W, Matrix.smul_mul, Matrix.mul_smul, Matrix.fromBlocks_multiply,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul]
    ext a b
    cases a <;> cases b <;>
      simp only [Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.sub_apply,
        Matrix.neg_apply, Matrix.zero_apply, smul_eq_mul] <;>
      (ring_nf; simp only [Complex.I_sq]; ring)
  have hdet_eq : ((Mavg.det : ℝ) : ℂ) = (Complex.normSq H.det : ℂ) := by
    have hmap_det : (Mavg.map Complex.ofReal).det = ((Mavg.det : ℝ) : ℂ) :=
      (RingHom.map_det Complex.ofRealHom Mavg).symm
    have h1 : (Winv * Mavg.map Complex.ofReal * W).det = (Mavg.map Complex.ofReal).det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Winv.det * _), ← mul_assoc,
        mul_comm W.det Winv.det, ← Matrix.det_mul, hWinvW, Matrix.det_one, one_mul]
    rw [← hmap_det, ← h1, hconj, Matrix.det_fromBlocks_zero₂₁]
    have hconj_det : (H.map (starRingEnd ℂ)).det = starRingEnd ℂ H.det :=
      (RingHom.map_det (starRingEnd ℂ) H).symm
    rw [hconj_det, Complex.conj_mul', Complex.normSq_eq_norm_sq]
    push_cast; rfl
  exact Complex.ofReal_injective hdet_eq

/-- **Block determinant identity** for real symmetric matrices: if `M` is a `2n × 2n` real
symmetric matrix (`M.IsHermitian`), then
`((1 / 2) • (M + Jᵀ * M * J)).det = ((realSymmToHermitian M).det.re) ^ 2`. -/
theorem det_half_add_conj_complexStructureMatrix
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.IsHermitian) :
    ((1 / 2 : ℝ) • (M + (complexStructureMatrix n)ᵀ * M * complexStructureMatrix n)).det =
      ((realSymmToHermitian M).det.re) ^ 2 := by
  rw [det_half_add_conj_complexStructureMatrix_eq_normSq, Complex.normSq_apply,
    det_im_eq_zero_of_isHermitian (realSymmToHermitian_isHermitian hM)]
  ring

/-- **Real-to-complex determinant inequality (root form)**: for `0 < n` and any real positive
semidefinite `2n × 2n` matrix `M`,
`M.det ^ (1 / (2 * n)) ≤ (realSymmToHermitian M).det.re ^ (1 / n)`. -/
theorem rpow_det_le_rpow_det_re_realSymmToHermitian (hn : 0 < n)
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosSemidef) :
    M.det ^ (1 / (2 * (n : ℝ))) ≤ (realSymmToHermitian M).det.re ^ (1 / (n : ℝ)) := by
  let J := complexStructureMatrix n
  have hJMJ : (Jᵀ * M * J).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.conjTranspose_mul_mul_same J
  have h1 : ((1 / 2 : ℝ) • M).PosSemidef := hM.smul (by norm_num)
  have h2 : ((1 / 2 : ℝ) • (Jᵀ * M * J)).PosSemidef := hJMJ.smul (by norm_num)
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp; omega
  have hcard_real : (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * (n : ℝ) := by
    exact_mod_cast hcard
  have hmink := h1.det_rpow_add_det_rpow_le h2
  rw [hcard_real, ← one_div] at hmink
  have hdet1 : ((1 / 2 : ℝ) • M).det = (1 / 2 : ℝ) ^ (2 * n) * M.det := by
    rw [Matrix.det_smul, hcard]
  have hdet2 : ((1 / 2 : ℝ) • (Jᵀ * M * J)).det = (1 / 2 : ℝ) ^ (2 * n) * M.det := by
    rw [Matrix.det_smul, hcard, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      complexStructureMatrix_det]
    ring
  have h2n_ne : (2 * n : ℕ) ≠ 0 := by omega
  have hlhs_term : ((1 / 2 : ℝ) ^ (2 * n) * M.det) ^ (1 / (2 * (n : ℝ))) =
      (1 / 2 : ℝ) * M.det ^ (1 / (2 * (n : ℝ))) := by
    rw [Real.mul_rpow (pow_nonneg (by norm_num) _) hM.det_nonneg]
    congr 1
    have hcast : 1 / (2 * (n : ℝ)) = ((2 * n : ℕ) : ℝ)⁻¹ := by push_cast; rw [one_div]
    rw [hcast]
    exact Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2) h2n_ne
  have hsum_mat : (1 / 2 : ℝ) • M + (1 / 2 : ℝ) • (Jᵀ * M * J) =
      (1 / 2 : ℝ) • (M + Jᵀ * M * J) := by rw [smul_add]
  have hH_nn : 0 ≤ (realSymmToHermitian M).det.re :=
    det_re_nonneg_of_posSemidef (realSymmToHermitian_posSemidef hM)
  have hrhs : (((realSymmToHermitian M).det.re) ^ 2) ^ (1 / (2 * (n : ℝ))) =
      (realSymmToHermitian M).det.re ^ (1 / (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH_nn]
    congr 1
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    push_cast
    field_simp [hn0]
  rw [hdet1, hdet2, hlhs_term, hsum_mat,
    det_half_add_conj_complexStructureMatrix hM.isHermitian, hrhs] at hmink
  linarith

/-- **Real-to-complex determinant inequality**: for any real positive semidefinite `2n × 2n` matrix
`M`, `M.det ≤ ((realSymmToHermitian M).det.re) ^ 2`. -/
theorem det_le_sq_det_re_realSymmToHermitian
    {M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hM : M.PosSemidef) :
    M.det ≤ ((realSymmToHermitian M).det.re) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Matrix.det_isEmpty]
  · have hroot := rpow_det_le_rpow_det_re_realSymmToHermitian hn hM
    have hM_nn : 0 ≤ M.det := hM.det_nonneg
    have hH_nn : 0 ≤ (realSymmToHermitian M).det.re :=
      det_re_nonneg_of_posSemidef (realSymmToHermitian_posSemidef hM)
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hM_nn _) hroot (2 * n)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hlhs : (M.det ^ (1 / (2 * (n : ℝ)))) ^ (2 * n) = M.det := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM_nn]
      have hexp : 1 / (2 * (n : ℝ)) * ((2 * n : ℕ) : ℝ) = 1 := by
        push_cast; field_simp [hn0]
      rw [hexp, Real.rpow_one]
    have hrhs : ((realSymmToHermitian M).det.re ^ (1 / (n : ℝ))) ^ (2 * n) =
        ((realSymmToHermitian M).det.re) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hH_nn]
      have hexp : 1 / (n : ℝ) * ((2 * n : ℕ) : ℝ) = (2 : ℕ) := by
        push_cast; field_simp [hn0]
      rw [hexp, Real.rpow_natCast]
    rwa [hlhs, hrhs] at hpow

end RealToHermitian

/-! ### Real Hessian Matrix on `EuclideanSpace ℂ (Fin n)` and Complex Hessian Comparison -/

section RealHessianComparison

variable {n : ℕ}

private lemma real_inner_single_single (i j : Fin n) (a b : ℂ) :
    ⟪(EuclideanSpace.single i a : EuclideanSpace ℂ (Fin n)),
      (EuclideanSpace.single j b : EuclideanSpace ℂ (Fin n))⟫_ℝ =
      if i = j then (b * conj a).re else 0 := by
  rw [PiLp.inner_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (by simp)]
    simp [Complex.inner]
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hki : k = i
      · subst hki; simp [hij]
      · simp [hki]

/-- Standard real orthonormal basis `{e_i, I • e_i}` of `EuclideanSpace ℂ (Fin n)` over `ℝ`,
indexed by `Fin n ⊕ Fin n`. -/
private def standardRealOrthonormalBasis (n : ℕ) :
    OrthonormalBasis (Fin n ⊕ Fin n) ℝ (EuclideanSpace ℂ (Fin n)) := by
  let v : Fin n ⊕ Fin n → EuclideanSpace ℂ (Fin n) :=
    Sum.elim (fun i ↦ EuclideanSpace.single i (1 : ℂ))
      (fun i ↦ EuclideanSpace.single i Complex.I)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp only [v, Sum.elim_inl, real_inner_single_single, Sum.inl.injEq]
        by_cases hij : i = j <;> simp [hij]
      | inr j =>
        simp only [v, Sum.elim_inl, Sum.elim_inr, real_inner_single_single, reduceCtorEq,
          ↓reduceIte]
        by_cases hij : i = j <;> simp [hij]
    | inr i =>
      cases b with
      | inl j =>
        simp only [v, Sum.elim_inr, Sum.elim_inl, real_inner_single_single, reduceCtorEq,
          ↓reduceIte]
        by_cases hij : i = j <;> simp [hij]
      | inr j =>
        simp only [v, Sum.elim_inr, real_inner_single_single, Sum.inr.injEq]
        by_cases hij : i = j <;> simp [hij]
  have hcard : Fintype.card (Fin n ⊕ Fin n) = Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) := by
    rw [TauCeti.finrank_real_eq_two_mul_finrank_complex, finrank_euclideanSpace_fin,
      Fintype.card_sum, Fintype.card_fin]
    omega
  exact OrthonormalBasis.mk hv_ortho (by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · intro x _
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _
    · have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
      rw [← coe_basisOfOrthonormalOfCardEqFinrank hv_ortho hcard,
        (basisOfOrthonormalOfCardEqFinrank hv_ortho hcard).span_eq])

/-- The `2n × 2n` real Hessian matrix of `φ : EuclideanSpace ℂ (Fin n) → ℝ` at `z` in the
standard real orthonormal basis `{e_i, I • e_i}` indexed by `Fin n ⊕ Fin n`. -/
def realHessianMatrix (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  let v : Fin n ⊕ Fin n → EuclideanSpace ℂ (Fin n) :=
    Sum.elim (fun i ↦ EuclideanSpace.single i (1 : ℂ))
      (fun i ↦ EuclideanSpace.single i Complex.I)
  Matrix.of fun a b ↦ fderiv ℝ (fderiv ℝ φ) z (v a) (v b)

/-- Explicit unfolding of `Complex.realHessianMatrix`. -/
theorem realHessianMatrix_def (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    realHessianMatrix φ z =
      Matrix.of fun a b ↦
        fderiv ℝ (fderiv ℝ φ) z
          (Sum.elim (fun i ↦ EuclideanSpace.single i (1 : ℂ))
            (fun i ↦ EuclideanSpace.single i Complex.I) a)
          (Sum.elim (fun i ↦ EuclideanSpace.single i (1 : ℂ))
            (fun i ↦ EuclideanSpace.single i Complex.I) b) := rfl

@[simp, grind =]
theorem realHessianMatrix_inl_inl (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    realHessianMatrix φ z (Sum.inl i) (Sum.inl j) =
      fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i (1 : ℂ))
        (EuclideanSpace.single j (1 : ℂ)) := rfl

@[simp, grind =]
theorem realHessianMatrix_inl_inr (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    realHessianMatrix φ z (Sum.inl i) (Sum.inr j) =
      fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i (1 : ℂ))
        (EuclideanSpace.single j Complex.I) := rfl

@[simp, grind =]
theorem realHessianMatrix_inr_inl (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    realHessianMatrix φ z (Sum.inr i) (Sum.inl j) =
      fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i Complex.I)
        (EuclideanSpace.single j (1 : ℂ)) := rfl

@[simp, grind =]
theorem realHessianMatrix_inr_inr (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    realHessianMatrix φ z (Sum.inr i) (Sum.inr j) =
      fderiv ℝ (fderiv ℝ φ) z (EuclideanSpace.single i Complex.I)
        (EuclideanSpace.single j Complex.I) := rfl

/-- The real Hessian matrix of a `C²` function at `z` is symmetric (`IsHermitian`). -/
theorem isHermitian_realHessianMatrix {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hφ : ContDiffAt ℝ 2 φ z) :
    (realHessianMatrix φ z).IsHermitian := by
  ext a b
  simpa [realHessianMatrix_def, Matrix.conjTranspose_apply] using
    hφ.isSymmSndFDerivAt (by simp)
      (Sum.elim (fun i ↦ EuclideanSpace.single i (1 : ℂ))
        (fun i ↦ EuclideanSpace.single i Complex.I) b)
      (Sum.elim (fun i ↦ EuclideanSpace.single i (1 : ℂ))
        (fun i ↦ EuclideanSpace.single i Complex.I) a)

/-- Applying `realSymmToHermitian` to `realHessianMatrix φ z` recovers `2 • leviMatrix φ z`. -/
theorem realSymmToHermitian_realHessianMatrix (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    realSymmToHermitian (realHessianMatrix φ z) = (2 : ℂ) • leviMatrix φ z := by
  have hI : ∀ i : Fin n,
      Complex.I • (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin n)) =
        EuclideanSpace.single i Complex.I := fun i ↦ by
    ext k; simp [PiLp.single_apply]
  ext i j
  apply Complex.ext
  · simp only [realSymmToHermitian_apply_re, realHessianMatrix_inl_inl, realHessianMatrix_inr_inr,
      Matrix.smul_apply, smul_eq_mul, leviMatrix_apply, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, TauCeti.re_leviForm_apply, hI]
    ring
  · simp only [realSymmToHermitian_apply_im, realHessianMatrix_inr_inl, realHessianMatrix_inl_inr,
      Matrix.smul_apply, smul_eq_mul, leviMatrix_apply, Complex.mul_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, add_zero, TauCeti.im_leviForm_apply, hI]
    ring

/-- The determinant of `realHessianMatrix φ z` equals the determinant of `TauCeti.hessianOperator`
at `z`. -/
theorem det_realHessianMatrix_eq_det_hessianOperator (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    (realHessianMatrix φ z).det = (TauCeti.hessianOperator φ z).det := by
  rw [(standardRealOrthonormalBasis n).det_hessianOperator φ z, ← Matrix.det_transpose]
  congr 1
  ext a b
  have hbasis : (standardRealOrthonormalBasis n : Fin n ⊕ Fin n → EuclideanSpace ℂ (Fin n)) =
      Sum.elim (fun i ↦ EuclideanSpace.single i (1 : ℂ))
        (fun i ↦ EuclideanSpace.single i Complex.I) := by
    ext x; simp [standardRealOrthonormalBasis]
  simp [realHessianMatrix_def, hbasis]

/-- **Averaged real Hessian determinant identity**: for `φ` of class `C²` at `z`,
`((1 / 2) • (H + Jᵀ * H * J)).det = (2 ^ n * complexHessianOp n φ z) ^ 2` where
`H = realHessianMatrix φ z`. -/
theorem det_realHessianMatrix_avg_eq {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hφ : ContDiffAt ℝ 2 φ z) :
    ((1 / 2 : ℝ) • (realHessianMatrix φ z +
      (complexStructureMatrix n)ᵀ * realHessianMatrix φ z * complexStructureMatrix n)).det =
      (2 ^ n * complexHessianOp n φ z) ^ 2 := by
  rw [det_half_add_conj_complexStructureMatrix (isHermitian_realHessianMatrix hφ),
    realSymmToHermitian_realHessianMatrix, Matrix.det_smul, Fintype.card_fin]
  have hre : ((2 : ℂ) ^ n * (leviMatrix φ z).det).re = 2 ^ n * (leviMatrix φ z).det.re := by
    rw [show (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rw [hre, complexHessianOp_def, hermitianElemSymm_self]

/-- **Real-to-complex Hessian determinant inequality**: whenever `realHessianMatrix φ z` is
positive semidefinite, its determinant is bounded above by `(2 ^ n * complexHessianOp n φ z) ^ 2`.
-/
theorem det_realHessianMatrix_le {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hM : (realHessianMatrix φ z).PosSemidef) :
    (realHessianMatrix φ z).det ≤ (2 ^ n * complexHessianOp n φ z) ^ 2 := by
  have hle := det_le_sq_det_re_realSymmToHermitian hM
  rw [realSymmToHermitian_realHessianMatrix, Matrix.det_smul, Fintype.card_fin] at hle
  have hre : ((2 : ℂ) ^ n * (leviMatrix φ z).det).re = 2 ^ n * (leviMatrix φ z).det.re := by
    rw [show (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rwa [hre, ← hermitianElemSymm_self, ← complexHessianOp_def] at hle

/-- **Real-to-complex Hessian determinant inequality (root form)**: for `0 < n`, whenever
`realHessianMatrix φ z` is positive semidefinite,
`(realHessianMatrix φ z).det ^ (1 / (2 * n)) ≤ (2 ^ n * complexHessianOp n φ z) ^ (1 / n)`. -/
theorem rpow_det_realHessianMatrix_le (hn : 0 < n) {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)} (hM : (realHessianMatrix φ z).PosSemidef) :
    (realHessianMatrix φ z).det ^ (1 / (2 * (n : ℝ))) ≤
      (2 ^ n * complexHessianOp n φ z) ^ (1 / (n : ℝ)) := by
  have hle := rpow_det_le_rpow_det_re_realSymmToHermitian hn hM
  rw [realSymmToHermitian_realHessianMatrix, Matrix.det_smul, Fintype.card_fin] at hle
  have hre : ((2 : ℂ) ^ n * (leviMatrix φ z).det).re = 2 ^ n * (leviMatrix φ z).det.re := by
    rw [show (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rwa [hre, ← hermitianElemSymm_self, ← complexHessianOp_def] at hle

/-- The real Hessian matrix of a `C²` function that is convex on a neighborhood of `z` is
positive semidefinite at `z`. -/
theorem posSemidef_realHessianMatrix_of_convexOn {s : Set (EuclideanSpace ℂ (Fin n))}
    {φ : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ z) (hconv : ConvexOn ℝ s φ) (hs : s ∈ 𝓝 z) :
    (realHessianMatrix φ z).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_realHessianMatrix hφ, fun u ↦ ?_⟩
  let v : Fin n ⊕ Fin n → EuclideanSpace ℂ (Fin n) :=
    Sum.elim (fun i ↦ EuclideanSpace.single i (1 : ℂ))
      (fun i ↦ EuclideanSpace.single i Complex.I)
  let w : EuclideanSpace ℂ (Fin n) := ∑ a : Fin n ⊕ Fin n, u a • v a
  have hquad : star u ⬝ᵥ (realHessianMatrix φ z *ᵥ u) = fderiv ℝ (fderiv ℝ φ) z w w := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, realHessianMatrix_def, Matrix.of_apply,
      w, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    change u a * (fderiv ℝ (fderiv ℝ φ) z (v a) (v b) * u b) =
      u b * (u a * fderiv ℝ (fderiv ℝ φ) z (v a) (v b))
    ring
  rw [hquad]
  let L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ := fderiv ℝ φ z
  let ψ : EuclideanSpace ℂ (Fin n) → ℝ := fun y ↦ φ y - L (y - z)
  have hψ_c2 : ContDiffAt ℝ 2 ψ z := by
    have hL : ContDiffAt ℝ 2 (fun y ↦ L (y - z)) z :=
      L.contDiff.contDiffAt.comp z (contDiffAt_id.sub contDiffAt_const)
    exact hφ.sub hL
  have hψ_min : IsLocalMin ψ z := by
    filter_upwards [hs] with y hy
    change φ z - L (z - z) ≤ φ y - L (y - z)
    rw [sub_self, map_zero, sub_zero]
    let A : ℝ →ᵃ[ℝ] EuclideanSpace ℂ (Fin n) := AffineMap.lineMap z y
    have hD : HasDerivAt (φ ∘ A) (L (y - z)) 0 := by
      have hline : HasDerivAt A (y - z) 0 := AffineMap.hasDerivAt_lineMap
      have h0 : A 0 = z := AffineMap.lineMap_apply_zero _ _
      have hφ_diff : HasFDerivAt φ L (A 0) := by
        simpa only [h0, L] using (hφ.differentiableAt (by norm_num)).hasFDerivAt
      exact hφ_diff.comp_hasDerivAt 0 hline
    have hcomp := hconv.comp_affineMap A
    have h0mem : (0 : ℝ) ∈ A ⁻¹' s := by simpa [A] using mem_of_mem_nhds hs
    have h1mem : (1 : ℝ) ∈ A ⁻¹' s := by simpa [A] using hy
    have hslope := hcomp.le_slope_of_hasDerivAt h0mem h1mem zero_lt_one hD
    simp only [slope_def_field, Function.comp_apply, A, AffineMap.lineMap_apply_one,
      AffineMap.lineMap_apply_zero, sub_zero, div_one] at hslope
    linarith
  have hnn := TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin
    ((hψ_c2.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)) hψ_min w
  have hψ_fderiv : fderiv ℝ ψ =ᶠ[𝓝 z] fun y ↦ fderiv ℝ φ y - L := by
    filter_upwards [hφ.eventually (by norm_num)] with y hy
    have hL_deriv : HasFDerivAt (fun x ↦ L (x - z)) L y := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const z)
    exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.sub hL_deriv).fderiv
  have hψ_d2 : fderiv ℝ (fderiv ℝ ψ) z = fderiv ℝ (fderiv ℝ φ) z := by
    rw [hψ_fderiv.fderiv_eq, fderiv_sub_const]
  simpa only [hψ_d2] using hnn

/-- **Real-to-complex Hessian determinant inequality for `C²` convex functions**: if `φ` is `C²`
at `z` and convex on a neighborhood `s ∈ 𝓝 z`, then
`(realHessianMatrix φ z).det ≤ (2 ^ n * complexHessianOp n φ z) ^ 2`. -/
theorem det_realHessianMatrix_le_of_convexOn {s : Set (EuclideanSpace ℂ (Fin n))}
    {φ : EuclideanSpace ℂ (Fin n) → ℝ} {z : EuclideanSpace ℂ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ z) (hconv : ConvexOn ℝ s φ) (hs : s ∈ 𝓝 z) :
    (realHessianMatrix φ z).det ≤ (2 ^ n * complexHessianOp n φ z) ^ 2 :=
  det_realHessianMatrix_le (posSemidef_realHessianMatrix_of_convexOn hφ hconv hs)

/-- **Real-to-complex Hessian determinant inequality (root form) for `C²` convex functions**: for
`0 < n`, if `φ` is `C²` at `z` and convex on a neighborhood `s ∈ 𝓝 z`, then
`(realHessianMatrix φ z).det ^ (1 / (2 * n)) ≤ (2 ^ n * complexHessianOp n φ z) ^ (1 / n)`. -/
theorem rpow_det_realHessianMatrix_le_of_convexOn (hn : 0 < n)
    {s : Set (EuclideanSpace ℂ (Fin n))} {φ : EuclideanSpace ℂ (Fin n) → ℝ}
    {z : EuclideanSpace ℂ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ z) (hconv : ConvexOn ℝ s φ) (hs : s ∈ 𝓝 z) :
    (realHessianMatrix φ z).det ^ (1 / (2 * (n : ℝ))) ≤
      (2 ^ n * complexHessianOp n φ z) ^ (1 / (n : ℝ)) :=
  rpow_det_realHessianMatrix_le hn (posSemidef_realHessianMatrix_of_convexOn hφ hconv hs)

end RealHessianComparison

end Complex
