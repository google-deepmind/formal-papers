/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.Centrosymmetry.Basic
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Spectral Theory of Centrosymmetric Matrices: Cantoni–Butler Reduction and Real Spectra

This module develops the spectral theory of centrosymmetric matrices over `ℝ` (and symmetric
eigenvector preservation over commutative semirings), building on
`PaperLib.LinearAlgebra.Matrix.Centrosymmetry.Basic`,
`PaperLib.LinearAlgebra.Matrix.PerronReducible`, and
`TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative`:

1. **Symmetric eigenvectors and Perron–Frobenius**: if `C` is centrosymmetric and `C *ᵥ v = μ • v`,
   then `J_n *ᵥ v` is also a `μ`-eigenvector. Consequently, every positive-size entrywise
   nonnegative centrosymmetric real matrix `C` admits a nonzero nonnegative symmetric eigenvector
   `x` (`J_n *ᵥ x = x`) with eigenvalue `Matrix.perronRoot C`.
2. **Even-dimensional Cantoni–Butler orthogonal similarity (`n = 2 * m`)**: constructs
   `Matrix.centrosymEvenOrth m ∈ Matrix.orthogonalGroup (Fin (2 * m)) ℝ` conjugating
   `Matrix.centrosymEvenBlock A B` to the block-diagonal matrix
   `(A + J_m * B) ⊕ (A - J_m * B)`, proves the characteristic polynomial factorization
   `(centrosymEvenBlock A B).charpoly = (A + J_m * B).charpoly * (A - J_m * B).charpoly`, and
   proves that for entrywise nonnegative blocks `perronRoot (centrosymEvenBlock A B)` equals
   `perronRoot (A + J_m * B)` (and is an eigenvalue of `A + J_m * B` when `0 < m`).
3. **Odd-dimensional Cantoni–Butler orthogonal similarity (`n = 2 * m + 1`)**: constructs
   `Matrix.centrosymOddOrthLeft m` and `Matrix.centrosymOddOrthRight m` in
   `Matrix.orthogonalGroup (Fin (2 * m + 1)) ℝ` conjugating `Matrix.centrosymOddBlock A B x y c`
   to BOTH `[c, √2 yᵀ; √2 x, A + J_m * B] ⊕ (A - J_m * B)` and
   `[A + J_m * B, √2 x; √2 yᵀ, c] ⊕ (A - J_m * B)`, proves the characteristic polynomial
   factorizations, and proves that for entrywise nonnegative blocks
   `perronRoot (centrosymOddBlock A B x y c)` equals the Perron root of the `(m + 1) × (m + 1)`
   bordered matrix and is an eigenvalue of it.
4. **Real spectrum in dimension `3`**: every complex characteristic root of a `3 × 3` entrywise
   nonnegative centrosymmetric real matrix is real (`z.im = 0`), deduced directly from the
   `2 * 1 + 1` Cantoni–Butler reduction and the nonnegative quadratic discriminant.

## Main declarations

* `Matrix.IsCentrosym.mulVec_exchangeMatrix_mulVec`,
  `Matrix.IsCentrosym.exists_nonneg_mulVec_perronRoot`.
* `Matrix.centrosymEvenOrth`, `Matrix.centrosymEvenOrth_mem_orthogonalGroup`,
  `Matrix.centrosymEvenOrth_transpose_mul_centrosymEvenBlock_mul`,
  `Matrix.charpoly_centrosymEvenBlock`, `Matrix.perronRoot_centrosymEvenBlock`,
  `Matrix.exists_mulVec_perronRoot_centrosymEvenBlock`,
  `Matrix.perronRoot_mem_spectrum_centrosymEvenBlock`.
* `Matrix.centrosymOddBorderLeft`, `Matrix.centrosymOddBorderRight`,
  `Matrix.centrosymOddOrthLeft`, `Matrix.centrosymOddOrthRight`,
  `Matrix.centrosymOddOrthLeft_mem_orthogonalGroup`,
  `Matrix.centrosymOddOrthRight_mem_orthogonalGroup`,
  `Matrix.centrosymOddOrthLeft_transpose_mul_centrosymOddBlock_mul`,
  `Matrix.centrosymOddOrthRight_transpose_mul_centrosymOddBlock_mul`,
  `Matrix.charpoly_centrosymOddBlock_left`, `Matrix.charpoly_centrosymOddBlock_right`,
  `Matrix.perronRoot_centrosymOddBlock_left`, `Matrix.perronRoot_centrosymOddBlock_right`,
  `Matrix.exists_mulVec_perronRoot_centrosymOddBorderLeft`,
  `Matrix.exists_mulVec_perronRoot_centrosymOddBorderRight`,
  `Matrix.perronRoot_mem_spectrum_centrosymOddBorderLeft`,
  `Matrix.perronRoot_mem_spectrum_centrosymOddBorderRight`.
* `Matrix.im_eq_zero_of_isRoot_charpoly_fin_three`.

## References

* Ana I. Julio, Oscar Rojo, Ricardo L. Soto, *Centrosymmetric nonnegative realization of
  spectra*, arXiv:1902.09354 (2019) (source licensed under CC0 1.0).
-/

public section

open scoped Matrix NNReal ENNReal

namespace Matrix

/-! ### 1. Symmetric eigenvectors and Perron–Frobenius -/

section SymmetricEigenvector

/-- If `C` is centrosymmetric over a commutative semiring and `v` is an eigenvector of `C` for `μ`,
then `exchangeMatrix n R *ᵥ v` is also an eigenvector of `C` for `μ`. -/
theorem IsCentrosym.mulVec_exchangeMatrix_mulVec {n : ℕ} {R : Type*} [CommSemiring R]
    {C : Matrix (Fin n) (Fin n) R} (hC : C.IsCentrosym) {v : Fin n → R} {μ : R}
    (hv : C *ᵥ v = μ • v) :
    C *ᵥ (exchangeMatrix n R *ᵥ v) = μ • (exchangeMatrix n R *ᵥ v) := by
  rw [mulVec_mulVec, ← (isCentrosym_iff_exchangeMatrix_mul C).mp hC, ← mulVec_mulVec,
    hv, mulVec_smul]

/-- Every entrywise nonnegative centrosymmetric real matrix of positive size `n > 0` admits a
nonzero entrywise nonnegative symmetric eigenvector (`exchangeMatrix n ℝ *ᵥ x = x`) with
eigenvalue `Matrix.perronRoot C`. -/
theorem IsCentrosym.exists_nonneg_mulVec_perronRoot {n : ℕ} (hn : 0 < n)
    {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsCentrosym) (hnn : ∀ i j, 0 ≤ C i j) :
    ∃ x : Fin n → ℝ, (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧ exchangeMatrix n ℝ *ᵥ x = x ∧
      C *ᵥ x = perronRoot C • x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨r, hr, hspec, v, hv_nn, hv0, hCv⟩ := exists_mulVec_eq_smul_of_nonneg hnn
  have hr_eq : perronRoot C = r := by
    rw [perronRoot_def, hspec, ENNReal.toReal_ofReal hr]
  refine ⟨v + exchangeMatrix n ℝ *ᵥ v, fun i ↦ ?_, ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, exchangeMatrix_mulVec]
    exact add_nonneg (hv_nn i) (hv_nn i.rev)
  · intro hx0
    apply hv0
    ext i
    have hi : v i + v i.rev = 0 := by
      simpa [exchangeMatrix_mulVec] using congrFun hx0 i
    have hvi : 0 ≤ v i := hv_nn i
    have hvir : 0 ≤ v i.rev := hv_nn i.rev
    change v i = 0
    linarith
  · ext i
    simp [add_comm]
  · rw [mulVec_add, hCv, hC.mulVec_exchangeMatrix_mulVec hCv, ← smul_add, hr_eq]

end SymmetricEigenvector

/-! ### 2. Characteristic-polynomial and Perron-root helpers -/

section SpectralHelpers

private lemma charpoly_map_ofReal {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) :
    (A.map Complex.ofReal).charpoly = A.charpoly.map Complex.ofRealHom :=
  charpoly_map A Complex.ofRealHom

private lemma perronRoot_eq_of_charpoly_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℝ} {B : Matrix β β ℝ}
    (h : A.charpoly = B.charpoly) : perronRoot A = perronRoot B := by
  have hspec : spectrum ℂ (A.map Complex.ofReal) = spectrum ℂ (B.map Complex.ofReal) := by
    ext z
    rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly,
      charpoly_map_ofReal, charpoly_map_ofReal, h]
  rw [perronRoot_def, perronRoot_def, spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
    hspec]

private lemma perronRoot_le_of_charpoly_dvd {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : Matrix α α ℝ} {B : Matrix β β ℝ}
    (hdvd : A.charpoly ∣ B.charpoly) : perronRoot A ≤ perronRoot B := by
  have hsub : spectrum ℂ (A.map Complex.ofReal) ⊆ spectrum ℂ (B.map Complex.ofReal) := by
    intro z hz
    rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map_ofReal] at hz ⊢
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul, hz.eq_zero, zero_mul]
  have hle : spectralRadius ℂ (A.map Complex.ofReal) ≤ spectralRadius ℂ (B.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    exact le_iSup₂ (f := fun (w : ℂ) (_ : w ∈ spectrum ℂ (B.map Complex.ofReal)) ↦
      (‖w‖₊ : ℝ≥0∞)) z (hsub hz)
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot A,
    ← spectralRadius_map_ofReal_eq_ofReal_perronRoot B,
    ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg B)] at hle
  exact hle

private lemma le_perronRoot_of_mulVec_eq_smul {α : Type*} [Fintype α]
    {A : Matrix α α ℝ} {u : α → ℝ} (hu : u ≠ 0) {μ : ℝ} (hAu : A *ᵥ u = μ • u) :
    μ ≤ perronRoot A := by
  classical
  let z : α → ℂ := fun i ↦ (u i : ℂ)
  have hz : z ≠ 0 := by
    intro h0
    apply hu
    ext i
    exact Complex.ofReal_eq_zero.mp (congrFun h0 i)
  have hAz : A.map Complex.ofReal *ᵥ z = (μ : ℂ) • z := by
    ext i
    have hi := congrFun hAu i
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, z] at hi ⊢
    exact_mod_cast hi
  have hmem : (μ : ℂ) ∈ spectrum ℂ (A.map Complex.ofReal) :=
    mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hAz⟩
  have hle : (‖(μ : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun (w : ℂ) (_ : w ∈ spectrum ℂ (A.map Complex.ofReal)) ↦
      (‖w‖₊ : ℝ≥0∞)) (μ : ℂ) hmem
  rw [← spectralRadius_map_ofReal_eq_ofReal_perronRoot A, ENNReal.coe_nnreal_eq, coe_nnNorm,
    Complex.norm_real, Real.norm_eq_abs] at hle
  exact (le_abs_self μ).trans ((ENNReal.ofReal_le_ofReal_iff (perronRoot_nonneg A)).mp hle)

private lemma charpoly_orth_conj {n : ℕ} {Q C : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) : (Qᵀ * C * Q).charpoly = C.charpoly := by
  rw [Matrix.charpoly_mul_comm (Qᵀ * C) Q, ← Matrix.mul_assoc, hQ, Matrix.one_mul]

private lemma inv_sqrt_two_mul_inv_sqrt_two :
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]

private lemma inv_sqrt_two_add_inv_sqrt_two :
    (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]
  linarith [hsq]

end SpectralHelpers

/-! ### 3. Even-dimensional Cantoni–Butler reduction (`n = 2 * m`) -/

section EvenCantoniButler

/-- The canonical Cantoni–Butler orthogonal matrix
`2⁻¹/² * [I_m, I_m; J_m, -J_m]` on `Fin (2 * m)` over `ℝ`. -/
@[expose] noncomputable def centrosymEvenOrth (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  (fromBlocks ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
    ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
    ((Real.sqrt 2)⁻¹ • exchangeMatrix m ℝ)
    (-((Real.sqrt 2)⁻¹ • exchangeMatrix m ℝ))).reindex
    (centrosymEvenEquiv m) (centrosymEvenEquiv m)

/-- Definitional expansion of `Matrix.centrosymEvenOrth`. -/
theorem centrosymEvenOrth_def (m : ℕ) :
    centrosymEvenOrth m =
      (fromBlocks ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
        ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
        ((Real.sqrt 2)⁻¹ • exchangeMatrix m ℝ)
        (-((Real.sqrt 2)⁻¹ • exchangeMatrix m ℝ))).reindex
        (centrosymEvenEquiv m) (centrosymEvenEquiv m) :=
  rfl

private lemma centrosymEvenOrthBlock_transpose_mul_self (m : ℕ) :
    (fromBlocks ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
      ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
      ((Real.sqrt 2)⁻¹ • exchangeMatrix m ℝ)
      (-((Real.sqrt 2)⁻¹ • exchangeMatrix m ℝ)))ᵀ *
      fromBlocks ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
        ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
        ((Real.sqrt 2)⁻¹ • exchangeMatrix m ℝ)
        (-((Real.sqrt 2)⁻¹ • exchangeMatrix m ℝ)) = 1 := by
  rw [fromBlocks_transpose, transpose_smul, transpose_smul, transpose_neg, transpose_smul,
    transpose_one, exchangeMatrix_transpose, fromBlocks_multiply]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, smul_neg, neg_neg,
    Matrix.mul_one, exchangeMatrix_mul_exchangeMatrix, smul_smul, inv_sqrt_two_mul_inv_sqrt_two]
  have h1 : (2 : ℝ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) + (2 : ℝ)⁻¹ • 1 = 1 := by
    rw [← add_smul]; norm_num
  have h0 : (2 : ℝ)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) + -((2 : ℝ)⁻¹ • 1) = 0 := by simp
  rw [h1, h0, fromBlocks_one]

/-- `Matrix.centrosymEvenOrth m` lies in `Matrix.orthogonalGroup (Fin (2 * m)) ℝ`. -/
theorem centrosymEvenOrth_mem_orthogonalGroup (m : ℕ) :
    centrosymEvenOrth m ∈ orthogonalGroup (Fin (2 * m)) ℝ := by
  rw [mem_orthogonalGroup_iff', centrosymEvenOrth_def, reindex_apply, transpose_submatrix,
    submatrix_mul_equiv, centrosymEvenOrthBlock_transpose_mul_self]
  simp

/-- **Cantoni–Butler orthogonal similarity for `n = 2 * m`**: conjugating
`centrosymEvenBlock A B` by `centrosymEvenOrth m` produces the block-diagonal matrix with blocks
`A + J_m * B` and `A - J_m * B`. -/
theorem centrosymEvenOrth_transpose_mul_centrosymEvenBlock_mul {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) :
    let Q := centrosymEvenOrth m
    Qᵀ * centrosymEvenBlock A B * Q =
      (fromBlocks (A + exchangeMatrix m ℝ * B) 0 0 (A - exchangeMatrix m ℝ * B)).reindex
        (centrosymEvenEquiv m) (centrosymEvenEquiv m) := by
  intro Q
  set J : Matrix (Fin m) (Fin m) ℝ := exchangeMatrix m ℝ
  have ha2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := inv_sqrt_two_mul_inv_sqrt_two
  have hCB : centrosymEvenBlock A B =
      (fromBlocks A (B.submatrix Fin.rev Fin.rev) B (A.submatrix Fin.rev Fin.rev)).reindex
        (centrosymEvenEquiv m) (centrosymEvenEquiv m) :=
    centrosymEvenBlock_def A B
  have hQ : Q = (fromBlocks ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
      ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
      ((Real.sqrt 2)⁻¹ • J) (-((Real.sqrt 2)⁻¹ • J))).reindex
      (centrosymEvenEquiv m) (centrosymEvenEquiv m) :=
    centrosymEvenOrth_def m
  rw [hQ, hCB]
  simp only [reindex_apply, transpose_submatrix]
  rw [submatrix_mul_equiv, submatrix_mul_equiv]
  congr 1
  let Q₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
    fromBlocks ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
      ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
      ((Real.sqrt 2)⁻¹ • J) (-((Real.sqrt 2)⁻¹ • J))
  let C₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
    fromBlocks A (B.submatrix Fin.rev Fin.rev) B (A.submatrix Fin.rev Fin.rev)
  have hQ₀_inl : ∀ (v : Fin m ⊕ Fin m → ℝ) (i : Fin m),
      ∑ p : Fin m ⊕ Fin m, Q₀ p (Sum.inl i) * v p =
        (Real.sqrt 2)⁻¹ * (v (Sum.inl i) + v (Sum.inr i.rev)) := fun v i ↦ by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ k : Fin m, Q₀ (Sum.inl k) (Sum.inl i) * v (Sum.inl k) =
        (Real.sqrt 2)⁻¹ * v (Sum.inl i) := by
      rw [Finset.sum_eq_single i]
      · simp [Q₀]
      · intro k _ hki
        simp [Q₀, Matrix.one_apply_ne hki]
      · intro hi
        exact False.elim (hi (Finset.mem_univ _))
    have h2 : ∑ k : Fin m, Q₀ (Sum.inr k) (Sum.inl i) * v (Sum.inr k) =
        (Real.sqrt 2)⁻¹ * v (Sum.inr i.rev) := by
      rw [Finset.sum_eq_single i.rev]
      · simp [Q₀, J]
      · intro k _ hki
        have hne : i ≠ k.rev := fun h ↦ hki (Fin.rev_eq_iff.mp h.symm)
        simp [Q₀, J, exchangeMatrix_apply, hne]
      · intro hi
        exact False.elim (hi (Finset.mem_univ _))
    rw [h1, h2, mul_add]
  have hQ₀_inr : ∀ (v : Fin m ⊕ Fin m → ℝ) (i : Fin m),
      ∑ p : Fin m ⊕ Fin m, Q₀ p (Sum.inr i) * v p =
        (Real.sqrt 2)⁻¹ * (v (Sum.inl i) - v (Sum.inr i.rev)) := fun v i ↦ by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ k : Fin m, Q₀ (Sum.inl k) (Sum.inr i) * v (Sum.inl k) =
        (Real.sqrt 2)⁻¹ * v (Sum.inl i) := by
      rw [Finset.sum_eq_single i]
      · simp [Q₀]
      · intro k _ hki
        simp [Q₀, Matrix.one_apply_ne hki]
      · intro hi
        exact False.elim (hi (Finset.mem_univ _))
    have h2 : ∑ k : Fin m, Q₀ (Sum.inr k) (Sum.inr i) * v (Sum.inr k) =
        -((Real.sqrt 2)⁻¹ * v (Sum.inr i.rev)) := by
      rw [Finset.sum_eq_single i.rev]
      · simp [Q₀, J]
      · intro k _ hki
        have hne : i ≠ k.rev := fun h ↦ hki (Fin.rev_eq_iff.mp h.symm)
        simp [Q₀, J, exchangeMatrix_apply, hne]
      · intro hi
        exact False.elim (hi (Finset.mem_univ _))
    rw [h1, h2]
    ring
  change Q₀ᵀ * C₀ * Q₀ = _
  ext u v
  have hentry : (Q₀ᵀ * C₀ * Q₀) u v =
      ∑ p : Fin m ⊕ Fin m, Q₀ p u * (∑ q : Fin m ⊕ Fin m, Q₀ q v * C₀ p q) := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul, transpose_apply]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hentry]
  rcases u with i | i <;> rcases v with j | j
  · simp_rw [hQ₀_inl]
    simp only [C₀, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, submatrix_apply, Fin.rev_rev, Matrix.add_apply]
    rw [exchangeMatrix_mul_apply]
    linear_combination 2 * (A i j + B i.rev j) * ha2
  · simp_rw [hQ₀_inr, hQ₀_inl]
    simp only [C₀, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, submatrix_apply, Fin.rev_rev, Matrix.zero_apply]
    ring
  · simp_rw [hQ₀_inl, hQ₀_inr]
    simp only [C₀, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, submatrix_apply, Fin.rev_rev, Matrix.zero_apply]
    ring
  · simp_rw [hQ₀_inr]
    simp only [C₀, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, submatrix_apply, Fin.rev_rev, Matrix.sub_apply]
    rw [exchangeMatrix_mul_apply]
    linear_combination 2 * (A i j - B i.rev j) * ha2

/-- **Characteristic polynomial factorization in even dimension**:
`(centrosymEvenBlock A B).charpoly = (A + J_m * B).charpoly * (A - J_m * B).charpoly`. -/
theorem charpoly_centrosymEvenBlock {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    (centrosymEvenBlock A B).charpoly =
      (A + exchangeMatrix m ℝ * B).charpoly * (A - exchangeMatrix m ℝ * B).charpoly := by
  have hQ : centrosymEvenOrth m * (centrosymEvenOrth m)ᵀ = 1 :=
    (mem_orthogonalGroup_iff (Fin (2 * m)) ℝ).mp (centrosymEvenOrth_mem_orthogonalGroup m)
  rw [← charpoly_orth_conj hQ, centrosymEvenOrth_transpose_mul_centrosymEvenBlock_mul,
    charpoly_reindex, charpoly_fromBlocks_zero₂₁]

/-- When `centrosymEvenBlock A B` is entrywise nonnegative and `0 < m`, `perronRoot C` is attained
by a nonzero nonnegative eigenvector of `A + exchangeMatrix m ℝ * B`. -/
theorem exists_mulVec_perronRoot_centrosymEvenBlock {m : ℕ} (hm : 0 < m)
    {A B : Matrix (Fin m) (Fin m) ℝ} (hnn : ∀ i j, 0 ≤ centrosymEvenBlock A B i j) :
    ∃ u : Fin m → ℝ, (∀ i, 0 ≤ u i) ∧ u ≠ 0 ∧
      (A + exchangeMatrix m ℝ * B) *ᵥ u = perronRoot (centrosymEvenBlock A B) • u := by
  have h2m : 0 < 2 * m := by omega
  obtain ⟨v, hv_nn, hv0, hv_sym, hv_eig⟩ :=
    IsCentrosym.exists_nonneg_mulVec_perronRoot h2m (isCentrosym_centrosymEvenBlock A B) hnn
  let u : Fin m → ℝ := fun i ↦ v (centrosymEvenEquiv m (Sum.inl i))
  have hv_inr : ∀ j : Fin m, v (centrosymEvenEquiv m (Sum.inr j)) = u j.rev := fun j ↦ by
    have hrev := congrFun hv_sym (centrosymEvenEquiv m (Sum.inr j))
    rw [exchangeMatrix_mulVec, centrosymEvenEquiv_rev_inr] at hrev
    exact hrev.symm
  refine ⟨u, fun i ↦ hv_nn _, ?_, ?_⟩
  · intro hu0
    apply hv0
    ext k
    obtain ⟨k, rfl⟩ := (centrosymEvenEquiv m).surjective k
    rcases k with i | j
    · exact congrFun hu0 i
    · rw [hv_inr j]
      exact congrFun hu0 j.rev
  · ext i
    have hi := congrFun hv_eig (centrosymEvenEquiv m (Sum.inl i))
    rw [mulVec, dotProduct, ← (centrosymEvenEquiv m).sum_comp, Fintype.sum_sum_type] at hi
    have h1 : ∑ j : Fin m, centrosymEvenBlock A B (centrosymEvenEquiv m (Sum.inl i))
        (centrosymEvenEquiv m (Sum.inl j)) * v (centrosymEvenEquiv m (Sum.inl j)) =
        (A *ᵥ u) i := by
      simp [mulVec, dotProduct, u]
    have h2 : ∑ j : Fin m, centrosymEvenBlock A B (centrosymEvenEquiv m (Sum.inl i))
        (centrosymEvenEquiv m (Sum.inr j)) * v (centrosymEvenEquiv m (Sum.inr j)) =
        ((exchangeMatrix m ℝ * B) *ᵥ u) i := by
      simp_rw [centrosymEvenBlock_apply_inl_inr, hv_inr]
      rw [← Equiv.sum_comp Fin.revPerm]
      simp [mulVec, dotProduct]
    rw [h1, h2] at hi
    simpa [add_mulVec, u] using hi

/-- When `centrosymEvenBlock A B` is entrywise nonnegative and `0 < m`, its Perron root lies in
`spectrum ℝ (A + exchangeMatrix m ℝ * B)`. -/
theorem perronRoot_mem_spectrum_centrosymEvenBlock {m : ℕ} (hm : 0 < m)
    {A B : Matrix (Fin m) (Fin m) ℝ} (hnn : ∀ i j, 0 ≤ centrosymEvenBlock A B i j) :
    perronRoot (centrosymEvenBlock A B) ∈ spectrum ℝ (A + exchangeMatrix m ℝ * B) := by
  obtain ⟨u, _, hu0, heig⟩ := exists_mulVec_perronRoot_centrosymEvenBlock hm hnn
  exact mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨u, hu0, heig⟩

/-- **Perron-root reduction in even dimension**: for entrywise nonnegative `centrosymEvenBlock A B`,
`perronRoot (centrosymEvenBlock A B) = perronRoot (A + exchangeMatrix m ℝ * B)`. -/
theorem perronRoot_centrosymEvenBlock {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hnn : ∀ i j, 0 ≤ centrosymEvenBlock A B i j) :
    perronRoot (centrosymEvenBlock A B) = perronRoot (A + exchangeMatrix m ℝ * B) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · apply perronRoot_eq_of_charpoly_eq
    rw [charpoly_centrosymEvenBlock]
    simp
  · refine le_antisymm ?_ ?_
    · obtain ⟨u, _, hu0, heig⟩ := exists_mulVec_perronRoot_centrosymEvenBlock hm hnn
      exact le_perronRoot_of_mulVec_eq_smul hu0 heig
    · exact perronRoot_le_of_charpoly_dvd ⟨(A - exchangeMatrix m ℝ * B).charpoly,
        charpoly_centrosymEvenBlock A B⟩

end EvenCantoniButler

/-! ### 4. Odd-dimensional Cantoni–Butler reduction (`n = 2 * m + 1`) -/

section OddCantoniButler

/-- Canonical equivalence `Fin 1 ⊕ Fin m ≃ Fin (m + 1)` placing `Fin 1` at index `0`. -/
@[expose] def finOneSumFinEquiv (m : ℕ) : Fin 1 ⊕ Fin m ≃ Fin (m + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))

/-- Canonical equivalence `Fin m ⊕ Fin 1 ≃ Fin (m + 1)` placing `Fin 1` at `Fin.last m`. -/
@[expose] def finSumFinOneEquiv (m : ℕ) : Fin m ⊕ Fin 1 ≃ Fin (m + 1) :=
  finSumFinEquiv

/-- Canonical block-diagonal equivalence `Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1)`. -/
@[expose] def centrosymOddDiagEquiv (m : ℕ) : Fin (m + 1) ⊕ Fin m ≃ Fin (2 * m + 1) :=
  finSumFinEquiv.trans (finCongr (by omega : (m + 1) + m = 2 * m + 1))

/-- Permutation of `Fin (m + 1)` sending `(Fin 1 ⊕ Fin m)` indices to `(Fin m ⊕ Fin 1)` indices. -/
@[expose] def oddBorderSwapPerm (m : ℕ) : Equiv.Perm (Fin (m + 1)) :=
  (finOneSumFinEquiv m).symm.trans ((Equiv.sumComm (Fin 1) (Fin m)).trans (finSumFinOneEquiv m))

/-- Block permutation of `Fin (2 * m + 1)` applying `oddBorderSwapPerm m` on the first `m + 1`
coordinates and fixing the last `m` coordinates. -/
@[expose] def centrosymOddDiagPerm (m : ℕ) : Equiv.Perm (Fin (2 * m + 1)) :=
  (centrosymOddDiagEquiv m).symm.trans
    ((Equiv.sumCongr (oddBorderSwapPerm m) (Equiv.refl (Fin m))).trans (centrosymOddDiagEquiv m))

/-- Canonical equivalence `(Fin m ⊕ Fin 1) ⊕ Fin m ≃ Fin (2 * m + 1)`. -/
@[expose] def centrosymOddRightSumEquiv (m : ℕ) : (Fin m ⊕ Fin 1) ⊕ Fin m ≃ Fin (2 * m + 1) :=
  (Equiv.sumCongr (finSumFinOneEquiv m) (Equiv.refl (Fin m))).trans (centrosymOddDiagEquiv m)

private lemma centrosymOddEquiv_eq_rightSum {m : ℕ} (z : (Fin m ⊕ Fin 1) ⊕ Fin m) :
    centrosymOddEquiv m (Equiv.sumAssoc (Fin m) (Fin 1) (Fin m) z) =
      centrosymOddRightSumEquiv m z := by
  rcases z with (i | k) | j
  · ext
    simp only [Equiv.sumAssoc_apply_inl_inl, centrosymOddEquiv_inl, centrosymOddRightSumEquiv,
      Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, centrosymOddDiagEquiv,
      finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
    simp [finSumFinOneEquiv]
  · rcases Subsingleton.elim k 0 with rfl
    ext
    simp only [Equiv.sumAssoc_apply_inl_inr, centrosymOddEquiv_inr_inl, centrosymOddRightSumEquiv,
      Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, centrosymOddDiagEquiv,
      finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd]
    simp [finSumFinOneEquiv]
  · ext
    simp only [Equiv.sumAssoc_apply_inr, centrosymOddEquiv_inr_inr, centrosymOddRightSumEquiv,
      Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, centrosymOddDiagEquiv,
      finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast, Fin.val_natAdd]
    omega

/-- The `(m + 1) × (m + 1)` bordered matrix `[c, √2 yᵀ; √2 x, A + J_m * B]` appearing in the
first Cantoni–Butler orthogonal reduction of `centrosymOddBlock A B x y c`. -/
@[expose] noncomputable def centrosymOddBorderLeft {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) (c : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (fromBlocks (of fun _ _ : Fin 1 ↦ c) (replicateRow (Fin 1) (Real.sqrt 2 • y))
    (replicateCol (Fin 1) (Real.sqrt 2 • x)) (A + exchangeMatrix m ℝ * B)).reindex
    (finOneSumFinEquiv m) (finOneSumFinEquiv m)

/-- Definitional expansion of `Matrix.centrosymOddBorderLeft`. -/
theorem centrosymOddBorderLeft_def {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) (c : ℝ) :
    centrosymOddBorderLeft A B x y c =
      (fromBlocks (of fun _ _ : Fin 1 ↦ c) (replicateRow (Fin 1) (Real.sqrt 2 • y))
        (replicateCol (Fin 1) (Real.sqrt 2 • x)) (A + exchangeMatrix m ℝ * B)).reindex
        (finOneSumFinEquiv m) (finOneSumFinEquiv m) :=
  rfl

@[simp, grind =]
theorem centrosymOddBorderLeft_apply_inl_inl {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) (c : ℝ) (k l : Fin 1) :
    centrosymOddBorderLeft A B x y c (finOneSumFinEquiv m (Sum.inl k))
      (finOneSumFinEquiv m (Sum.inl l)) = c := by
  simp [centrosymOddBorderLeft_def]

@[simp, grind =]
theorem centrosymOddBorderLeft_apply_inl_inr {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) (c : ℝ) (k : Fin 1) (j : Fin m) :
    centrosymOddBorderLeft A B x y c (finOneSumFinEquiv m (Sum.inl k))
      (finOneSumFinEquiv m (Sum.inr j)) = Real.sqrt 2 * y j := by
  simp [centrosymOddBorderLeft_def]

@[simp, grind =]
theorem centrosymOddBorderLeft_apply_inr_inl {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) (c : ℝ) (i : Fin m) (l : Fin 1) :
    centrosymOddBorderLeft A B x y c (finOneSumFinEquiv m (Sum.inr i))
      (finOneSumFinEquiv m (Sum.inl l)) = Real.sqrt 2 * x i := by
  simp [centrosymOddBorderLeft_def]

@[simp, grind =]
theorem centrosymOddBorderLeft_apply_inr_inr {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) (c : ℝ) (i j : Fin m) :
    centrosymOddBorderLeft A B x y c (finOneSumFinEquiv m (Sum.inr i))
      (finOneSumFinEquiv m (Sum.inr j)) = (A + exchangeMatrix m ℝ * B) i j := by
  simp [centrosymOddBorderLeft_def]

/-- The `(m + 1) × (m + 1)` bordered matrix `[A + J_m * B, √2 x; √2 yᵀ, c]` appearing in the
second Cantoni–Butler orthogonal reduction of `centrosymOddBlock A B x y c`. -/
@[expose] noncomputable def centrosymOddBorderRight {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) (c : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  (fromBlocks (A + exchangeMatrix m ℝ * B) (replicateCol (Fin 1) (Real.sqrt 2 • x))
    (replicateRow (Fin 1) (Real.sqrt 2 • y)) (of fun _ _ : Fin 1 ↦ c)).reindex
    (finSumFinOneEquiv m) (finSumFinOneEquiv m)

/-- Definitional expansion of `Matrix.centrosymOddBorderRight`. -/
theorem centrosymOddBorderRight_def {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) (c : ℝ) :
    centrosymOddBorderRight A B x y c =
      (fromBlocks (A + exchangeMatrix m ℝ * B) (replicateCol (Fin 1) (Real.sqrt 2 • x))
        (replicateRow (Fin 1) (Real.sqrt 2 • y)) (of fun _ _ : Fin 1 ↦ c)).reindex
        (finSumFinOneEquiv m) (finSumFinOneEquiv m) :=
  rfl

@[simp, grind =]
theorem centrosymOddBorderRight_apply_inl_inl {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) (c : ℝ) (i j : Fin m) :
    centrosymOddBorderRight A B x y c (finSumFinOneEquiv m (Sum.inl i))
      (finSumFinOneEquiv m (Sum.inl j)) = (A + exchangeMatrix m ℝ * B) i j := by
  simp [centrosymOddBorderRight_def]

@[simp, grind =]
theorem centrosymOddBorderRight_apply_inl_inr {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) (c : ℝ) (i : Fin m) (l : Fin 1) :
    centrosymOddBorderRight A B x y c (finSumFinOneEquiv m (Sum.inl i))
      (finSumFinOneEquiv m (Sum.inr l)) = Real.sqrt 2 * x i := by
  simp [centrosymOddBorderRight_def]

@[simp, grind =]
theorem centrosymOddBorderRight_apply_inr_inl {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) (c : ℝ) (k : Fin 1) (j : Fin m) :
    centrosymOddBorderRight A B x y c (finSumFinOneEquiv m (Sum.inr k))
      (finSumFinOneEquiv m (Sum.inl j)) = Real.sqrt 2 * y j := by
  simp [centrosymOddBorderRight_def]

@[simp, grind =]
theorem centrosymOddBorderRight_apply_inr_inr {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) (c : ℝ) (k l : Fin 1) :
    centrosymOddBorderRight A B x y c (finSumFinOneEquiv m (Sum.inr k))
      (finSumFinOneEquiv m (Sum.inr l)) = c := by
  simp [centrosymOddBorderRight_def]

private lemma centrosymOddBorderLeft_eq_submatrix {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) (c : ℝ) :
    centrosymOddBorderLeft A B x y c =
      (centrosymOddBorderRight A B x y c).submatrix
        (oddBorderSwapPerm m) (oddBorderSwapPerm m) := by
  ext u v
  obtain ⟨u, rfl⟩ := (finOneSumFinEquiv m).surjective u
  obtain ⟨v, rfl⟩ := (finOneSumFinEquiv m).surjective v
  have hp : ∀ s : Fin 1 ⊕ Fin m,
      oddBorderSwapPerm m (finOneSumFinEquiv m s) =
        finSumFinOneEquiv m (Equiv.sumComm (Fin 1) (Fin m) s) := fun s ↦ by
    simp [oddBorderSwapPerm]
  rw [submatrix_apply, hp u, hp v]
  rcases u with k | i <;> rcases v with l | j <;> simp

/-- `centrosymOddBorderLeft` and `centrosymOddBorderRight` are permutation-conjugate and hence
have the same characteristic polynomial. -/
theorem charpoly_centrosymOddBorderLeft_eq_right {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) (c : ℝ) :
    (centrosymOddBorderLeft A B x y c).charpoly =
      (centrosymOddBorderRight A B x y c).charpoly := by
  rw [centrosymOddBorderLeft_eq_submatrix]
  have hre : (centrosymOddBorderRight A B x y c).submatrix
      (oddBorderSwapPerm m) (oddBorderSwapPerm m) =
      (centrosymOddBorderRight A B x y c).reindex
        (oddBorderSwapPerm m).symm (oddBorderSwapPerm m).symm := by
    ext i j
    simp
  rw [hre, charpoly_reindex]

/-- `centrosymOddBorderLeft` and `centrosymOddBorderRight` have the same Perron root. -/
theorem perronRoot_centrosymOddBorderLeft_eq_right {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) (c : ℝ) :
    perronRoot (centrosymOddBorderLeft A B x y c) =
      perronRoot (centrosymOddBorderRight A B x y c) :=
  perronRoot_eq_of_charpoly_eq (charpoly_centrosymOddBorderLeft_eq_right A B x y c)

/-- The canonical Cantoni–Butler orthogonal matrix `Q₂ ∈ O(2m + 1)` reducing
`centrosymOddBlock A B x y c` to `[A + J_m * B, √2 x; √2 yᵀ, c] ⊕ (A - J_m * B)`. -/
@[expose] noncomputable def centrosymOddOrthRight (m : ℕ) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
  (fromBlocks
    (fromBlocks ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
      (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fromRows ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
      (0 : Matrix (Fin 1) (Fin m) ℝ))
    (fromCols ((Real.sqrt 2)⁻¹ • exchangeMatrix m ℝ) (0 : Matrix (Fin m) (Fin 1) ℝ))
    (-((Real.sqrt 2)⁻¹ • exchangeMatrix m ℝ))).reindex
    (centrosymOddRightSumEquiv m) (centrosymOddRightSumEquiv m)

/-- Definitional expansion of `Matrix.centrosymOddOrthRight`. -/
theorem centrosymOddOrthRight_def (m : ℕ) :
    centrosymOddOrthRight m =
      (fromBlocks
        (fromBlocks ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
          (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (fromRows ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
          (0 : Matrix (Fin 1) (Fin m) ℝ))
        (fromCols ((Real.sqrt 2)⁻¹ • exchangeMatrix m ℝ) (0 : Matrix (Fin m) (Fin 1) ℝ))
        (-((Real.sqrt 2)⁻¹ • exchangeMatrix m ℝ))).reindex
        (centrosymOddRightSumEquiv m) (centrosymOddRightSumEquiv m) :=
  rfl

/-- The canonical Cantoni–Butler orthogonal matrix `Q₁ ∈ O(2m + 1)` reducing
`centrosymOddBlock A B x y c` to `[c, √2 yᵀ; √2 x, A + J_m * B] ⊕ (A - J_m * B)`. -/
@[expose] noncomputable def centrosymOddOrthLeft (m : ℕ) :
    Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
  (centrosymOddOrthRight m).submatrix id (centrosymOddDiagPerm m)

private noncomputable def centrosymOddOrthRightSum (m : ℕ) :
    Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) ℝ :=
  fromBlocks
    (fromBlocks ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0
      (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fromRows ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ))
      (0 : Matrix (Fin 1) (Fin m) ℝ))
    (fromCols ((Real.sqrt 2)⁻¹ • exchangeMatrix m ℝ) (0 : Matrix (Fin m) (Fin 1) ℝ))
    (-((Real.sqrt 2)⁻¹ • exchangeMatrix m ℝ))

private lemma centrosymOddOrthRight_eq_reindex (m : ℕ) :
    centrosymOddOrthRight m =
      (centrosymOddOrthRightSum m).reindex
        (centrosymOddRightSumEquiv m) (centrosymOddRightSumEquiv m) :=
  rfl

private lemma oddOrthColSum_inl_inl {m : ℕ}
    (v : (Fin m ⊕ Fin 1) ⊕ Fin m → ℝ) (i : Fin m) :
    ∑ p : (Fin m ⊕ Fin 1) ⊕ Fin m,
        centrosymOddOrthRightSum m p (Sum.inl (Sum.inl i)) * v p =
      (Real.sqrt 2)⁻¹ * (v (Sum.inl (Sum.inl i)) + v (Sum.inr i.rev)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ k : Fin m, centrosymOddOrthRightSum m (Sum.inl (Sum.inl k)) (Sum.inl (Sum.inl i)) *
      v (Sum.inl (Sum.inl k)) = (Real.sqrt 2)⁻¹ * v (Sum.inl (Sum.inl i)) := by
    rw [Finset.sum_eq_single i]
    · simp [centrosymOddOrthRightSum]
    · intro k _ hki; simp [centrosymOddOrthRightSum, Matrix.one_apply_ne hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  have h2 : ∑ l : Fin 1, centrosymOddOrthRightSum m (Sum.inl (Sum.inr l)) (Sum.inl (Sum.inl i)) *
      v (Sum.inl (Sum.inr l)) = 0 := by simp [centrosymOddOrthRightSum]
  have h3 : ∑ k : Fin m, centrosymOddOrthRightSum m (Sum.inr k) (Sum.inl (Sum.inl i)) *
      v (Sum.inr k) = (Real.sqrt 2)⁻¹ * v (Sum.inr i.rev) := by
    rw [Finset.sum_eq_single i.rev]
    · simp [centrosymOddOrthRightSum]
    · intro k _ hki
      simp [centrosymOddOrthRightSum, exchangeMatrix_apply,
        show i ≠ k.rev from fun h ↦ hki (Fin.rev_eq_iff.mp h.symm)]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  rw [h1, h2, h3, add_zero, mul_add]

private lemma oddOrthColSum_inl_inr {m : ℕ}
    (v : (Fin m ⊕ Fin 1) ⊕ Fin m → ℝ) (k : Fin 1) :
    ∑ p : (Fin m ⊕ Fin 1) ⊕ Fin m,
        centrosymOddOrthRightSum m p (Sum.inl (Sum.inr k)) * v p =
      v (Sum.inl (Sum.inr k)) := by
  rcases Subsingleton.elim k 0 with rfl
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one]
  simp [centrosymOddOrthRightSum]

private lemma oddOrthColSum_inr {m : ℕ}
    (v : (Fin m ⊕ Fin 1) ⊕ Fin m → ℝ) (i : Fin m) :
    ∑ p : (Fin m ⊕ Fin 1) ⊕ Fin m, centrosymOddOrthRightSum m p (Sum.inr i) * v p =
      (Real.sqrt 2)⁻¹ * (v (Sum.inl (Sum.inl i)) - v (Sum.inr i.rev)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ k : Fin m, centrosymOddOrthRightSum m (Sum.inl (Sum.inl k)) (Sum.inr i) *
      v (Sum.inl (Sum.inl k)) = (Real.sqrt 2)⁻¹ * v (Sum.inl (Sum.inl i)) := by
    rw [Finset.sum_eq_single i]
    · simp [centrosymOddOrthRightSum]
    · intro k _ hki; simp [centrosymOddOrthRightSum, Matrix.one_apply_ne hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  have h2 : ∑ l : Fin 1, centrosymOddOrthRightSum m (Sum.inl (Sum.inr l)) (Sum.inr i) *
      v (Sum.inl (Sum.inr l)) = 0 := by simp [centrosymOddOrthRightSum]
  have h3 : ∑ k : Fin m, centrosymOddOrthRightSum m (Sum.inr k) (Sum.inr i) * v (Sum.inr k) =
      -((Real.sqrt 2)⁻¹ * v (Sum.inr i.rev)) := by
    rw [Finset.sum_eq_single i.rev]
    · simp [centrosymOddOrthRightSum]
    · intro k _ hki
      simp [centrosymOddOrthRightSum, exchangeMatrix_apply,
        show i ≠ k.rev from fun h ↦ hki (Fin.rev_eq_iff.mp h.symm)]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  rw [h1, h2, h3]
  ring

private lemma centrosymOddOrthRightBlock_transpose_mul_self (m : ℕ) :
    (centrosymOddOrthRightSum m)ᵀ * centrosymOddOrthRightSum m = 1 := by
  have ha2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := inv_sqrt_two_mul_inv_sqrt_two
  ext u v
  rw [Matrix.mul_apply]
  simp_rw [transpose_apply]
  rcases u with (i | k) | i <;> rcases v with (j | l) | j
  · rw [oddOrthColSum_inl_inl _ i]
    by_cases hij : i = j
    · subst hij
      simp only [centrosymOddOrthRightSum, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
        fromCols_apply_inl, Matrix.smul_apply, Matrix.one_apply_eq, exchangeMatrix_apply,
        Fin.rev_rev, ↓reduceIte, smul_eq_mul, mul_one]
      linear_combination 2 * ha2
    · have hji : j ≠ i := Ne.symm hij
      simp only [centrosymOddOrthRightSum, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
        fromCols_apply_inl, Matrix.smul_apply, Matrix.one_apply, Sum.inl.injEq, hij,
        exchangeMatrix_apply, Fin.rev_rev, hji, ↓reduceIte, smul_eq_mul, mul_zero, add_zero]
  · rw [oddOrthColSum_inl_inl _ i]
    simp [centrosymOddOrthRightSum]
  · rw [oddOrthColSum_inl_inl _ i]
    by_cases hij : i = j
    · subst hij
      simp only [centrosymOddOrthRightSum, fromBlocks_apply₁₂, fromBlocks_apply₂₂,
        fromRows_apply_inl, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, reduceCtorEq,
        ↓reduceIte, exchangeMatrix_apply, Fin.rev_rev, smul_eq_mul, mul_one]
      ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [centrosymOddOrthRightSum, fromBlocks_apply₁₂, fromBlocks_apply₂₂,
        fromRows_apply_inl, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, hij,
        reduceCtorEq, exchangeMatrix_apply, Fin.rev_rev, hji, ↓reduceIte, smul_eq_mul,
        mul_zero, neg_zero, add_zero]
  · rw [oddOrthColSum_inl_inr _ k]
    simp [centrosymOddOrthRightSum]
  · rw [oddOrthColSum_inl_inr _ k]
    rcases Subsingleton.elim k 0 with rfl
    rcases Subsingleton.elim l 0 with rfl
    simp [centrosymOddOrthRightSum]
  · rw [oddOrthColSum_inl_inr _ k]
    simp [centrosymOddOrthRightSum]
  · rw [oddOrthColSum_inr _ i]
    by_cases hij : i = j
    · subst hij
      simp only [centrosymOddOrthRightSum, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
        fromCols_apply_inl, Matrix.smul_apply, Matrix.one_apply, reduceCtorEq, ↓reduceIte,
        exchangeMatrix_apply, Fin.rev_rev, smul_eq_mul, mul_one]
      ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [centrosymOddOrthRightSum, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
        fromCols_apply_inl, Matrix.smul_apply, Matrix.one_apply, hij, reduceCtorEq,
        exchangeMatrix_apply, Fin.rev_rev, hji, ↓reduceIte, smul_eq_mul, mul_zero, sub_zero]
  · rw [oddOrthColSum_inr _ i]
    simp [centrosymOddOrthRightSum]
  · rw [oddOrthColSum_inr _ i]
    by_cases hij : i = j
    · subst hij
      simp only [centrosymOddOrthRightSum, fromBlocks_apply₁₂, fromBlocks_apply₂₂,
        fromRows_apply_inl, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        exchangeMatrix_apply, Fin.rev_rev, ↓reduceIte, smul_eq_mul, mul_one]
      linear_combination 2 * ha2
    · have hji : j ≠ i := Ne.symm hij
      simp only [centrosymOddOrthRightSum, fromBlocks_apply₁₂, fromBlocks_apply₂₂,
        fromRows_apply_inl, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply, Sum.inr.injEq,
        hij, exchangeMatrix_apply, Fin.rev_rev, hji, ↓reduceIte, smul_eq_mul, mul_zero,
        neg_zero, sub_zero]

/-- `Matrix.centrosymOddOrthRight m` lies in `Matrix.orthogonalGroup (Fin (2 * m + 1)) ℝ`. -/
theorem centrosymOddOrthRight_mem_orthogonalGroup (m : ℕ) :
    centrosymOddOrthRight m ∈ orthogonalGroup (Fin (2 * m + 1)) ℝ := by
  rw [mem_orthogonalGroup_iff', centrosymOddOrthRight_eq_reindex, reindex_apply,
    transpose_submatrix, submatrix_mul_equiv, centrosymOddOrthRightBlock_transpose_mul_self]
  simp

/-- `Matrix.centrosymOddOrthLeft m` lies in `Matrix.orthogonalGroup (Fin (2 * m + 1)) ℝ`. -/
theorem centrosymOddOrthLeft_mem_orthogonalGroup (m : ℕ) :
    centrosymOddOrthLeft m ∈ orthogonalGroup (Fin (2 * m + 1)) ℝ := by
  have hQ2 : (centrosymOddOrthRight m)ᵀ * centrosymOddOrthRight m = 1 :=
    (mem_orthogonalGroup_iff' (Fin (2 * m + 1)) ℝ).mp (centrosymOddOrthRight_mem_orthogonalGroup m)
  rw [mem_orthogonalGroup_iff', centrosymOddOrthLeft]
  ext i j
  have hsum : (((centrosymOddOrthRight m).submatrix id (centrosymOddDiagPerm m))ᵀ *
      (centrosymOddOrthRight m).submatrix id (centrosymOddDiagPerm m)) i j =
      ((centrosymOddOrthRight m)ᵀ * centrosymOddOrthRight m)
        (centrosymOddDiagPerm m i) (centrosymOddDiagPerm m j) := by
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
  rw [hsum, hQ2]
  simp [Matrix.one_apply]

private lemma centrosymOddBlock_reindex_rightSum {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m → ℝ) (c : ℝ) :
    (centrosymOddBlock A B x y c).reindex
      (centrosymOddRightSumEquiv m).symm (centrosymOddRightSumEquiv m).symm =
      fromBlocks
        (fromBlocks A (replicateCol (Fin 1) x) (replicateRow (Fin 1) y) (of fun _ _ : Fin 1 ↦ c))
        (fromRows (B.submatrix Fin.rev Fin.rev) (replicateRow (Fin 1) (y ∘ Fin.rev)))
        (fromCols B (replicateCol (Fin 1) (x ∘ Fin.rev)))
        (A.submatrix Fin.rev Fin.rev) := by
  ext u v
  rw [reindex_apply, submatrix_apply]
  simp only [Equiv.symm_symm, ← centrosymOddEquiv_eq_rightSum]
  rcases u with (i | k) | i <;> rcases v with (j | l) | j <;> simp

/-- **Second Cantoni–Butler orthogonal similarity for `n = 2 * m + 1`**: conjugating
`centrosymOddBlock A B x y c` by `centrosymOddOrthRight m` produces
`[A + J_m * B, √2 x; √2 yᵀ, c] ⊕ (A - J_m * B)`. -/
theorem centrosymOddOrthRight_transpose_mul_centrosymOddBlock_mul {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m → ℝ) (c : ℝ) :
    let Q := centrosymOddOrthRight m
    Qᵀ * centrosymOddBlock A B x y c * Q =
      (fromBlocks (centrosymOddBorderRight A B x y c) 0 0 (A - exchangeMatrix m ℝ * B)).reindex
        (centrosymOddDiagEquiv m) (centrosymOddDiagEquiv m) := by
  intro Q
  have ha2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := inv_sqrt_two_mul_inv_sqrt_two
  have ha_add : (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ = Real.sqrt 2 := inv_sqrt_two_add_inv_sqrt_two
  let Csum := (centrosymOddBlock A B x y c).reindex
    (centrosymOddRightSumEquiv m).symm (centrosymOddRightSumEquiv m).symm
  have hC : centrosymOddBlock A B x y c =
      Csum.reindex (centrosymOddRightSumEquiv m) (centrosymOddRightSumEquiv m) := by simp [Csum]
  have hQ : Q = (centrosymOddOrthRightSum m).reindex
      (centrosymOddRightSumEquiv m) (centrosymOddRightSumEquiv m) :=
    centrosymOddOrthRight_eq_reindex m
  have hR : (fromBlocks (centrosymOddBorderRight A B x y c) 0 0
      (A - exchangeMatrix m ℝ * B)).reindex
      (centrosymOddDiagEquiv m) (centrosymOddDiagEquiv m) =
      (fromBlocks
        (fromBlocks (A + exchangeMatrix m ℝ * B) (replicateCol (Fin 1) (Real.sqrt 2 • x))
          (replicateRow (Fin 1) (Real.sqrt 2 • y)) (of fun _ _ : Fin 1 ↦ c))
        0 0 (A - exchangeMatrix m ℝ * B)).reindex
        (centrosymOddRightSumEquiv m) (centrosymOddRightSumEquiv m) := by
    ext u v
    obtain ⟨u, rfl⟩ := (centrosymOddRightSumEquiv m).surjective u
    obtain ⟨v, rfl⟩ := (centrosymOddRightSumEquiv m).surjective v
    have hdiag : ∀ z : (Fin m ⊕ Fin 1) ⊕ Fin m,
        (centrosymOddDiagEquiv m).symm (centrosymOddRightSumEquiv m z) =
          Equiv.sumCongr (finSumFinOneEquiv m) (Equiv.refl (Fin m)) z :=
      fun z ↦ by simp [centrosymOddRightSumEquiv]
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, hdiag]
    rcases u with (i | k) | i <;> rcases v with (j | l) | j <;> simp
  rw [hR, hQ, hC]
  simp only [reindex_apply, transpose_submatrix]
  rw [submatrix_mul_equiv, submatrix_mul_equiv]
  congr 1
  let C₀ : Matrix ((Fin m ⊕ Fin 1) ⊕ Fin m) ((Fin m ⊕ Fin 1) ⊕ Fin m) ℝ :=
    fromBlocks
      (fromBlocks A (replicateCol (Fin 1) x) (replicateRow (Fin 1) y) (of fun _ _ : Fin 1 ↦ c))
      (fromRows (B.submatrix Fin.rev Fin.rev) (replicateRow (Fin 1) (y ∘ Fin.rev)))
      (fromCols B (replicateCol (Fin 1) (x ∘ Fin.rev)))
      (A.submatrix Fin.rev Fin.rev)
  have hCsum : Csum = C₀ := centrosymOddBlock_reindex_rightSum A B x y c
  rw [hCsum]
  ext u v
  have hentry : ((centrosymOddOrthRightSum m)ᵀ * C₀ * centrosymOddOrthRightSum m) u v =
      ∑ p : (Fin m ⊕ Fin 1) ⊕ Fin m,
        centrosymOddOrthRightSum m p u *
          (∑ q : (Fin m ⊕ Fin 1) ⊕ Fin m, centrosymOddOrthRightSum m q v * C₀ p q) := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul, transpose_apply]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hentry]
  rcases u with (i | k) | i <;> rcases v with (j | l) | j
  · simp_rw [oddOrthColSum_inl_inl]
    simp only [C₀, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, fromRows_apply_inl, fromCols_apply_inl, submatrix_apply, Fin.rev_rev,
      Matrix.add_apply, exchangeMatrix_mul_apply]
    linear_combination 2 * (A i j + B i.rev j) * ha2
  · simp_rw [oddOrthColSum_inl_inr, oddOrthColSum_inl_inl]
    simp only [C₀, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromCols_apply_inr, replicateCol_apply, Function.comp_apply, Fin.rev_rev, Pi.smul_apply,
      smul_eq_mul]
    linear_combination x i * ha_add
  · simp_rw [oddOrthColSum_inr, oddOrthColSum_inl_inl]
    simp only [C₀, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, fromRows_apply_inl, fromCols_apply_inl, submatrix_apply, Fin.rev_rev,
      Matrix.zero_apply]
    ring
  · simp_rw [oddOrthColSum_inl_inl, oddOrthColSum_inl_inr]
    simp only [C₀, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromRows_apply_inr, replicateRow_apply, Function.comp_apply, Fin.rev_rev, Pi.smul_apply,
      smul_eq_mul]
    linear_combination y j * ha_add
  · simp_rw [oddOrthColSum_inl_inr]
    simp [C₀]
  · simp_rw [oddOrthColSum_inr, oddOrthColSum_inl_inr]
    simp only [C₀, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromRows_apply_inr, replicateRow_apply, Function.comp_apply, Fin.rev_rev, Matrix.zero_apply]
    ring
  · simp_rw [oddOrthColSum_inl_inl, oddOrthColSum_inr]
    simp only [C₀, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, fromRows_apply_inl, fromCols_apply_inl, submatrix_apply, Fin.rev_rev,
      Matrix.zero_apply]
    ring
  · simp_rw [oddOrthColSum_inl_inr, oddOrthColSum_inr]
    simp only [C₀, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromCols_apply_inr, replicateCol_apply, Function.comp_apply, Fin.rev_rev, Matrix.zero_apply]
    ring
  · simp_rw [oddOrthColSum_inr]
    simp only [C₀, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, fromRows_apply_inl, fromCols_apply_inl, submatrix_apply, Fin.rev_rev,
      Matrix.sub_apply, exchangeMatrix_mul_apply]
    linear_combination 2 * (A i j - B i.rev j) * ha2

/-- **First Cantoni–Butler orthogonal similarity for `n = 2 * m + 1`**: conjugating
`centrosymOddBlock A B x y c` by `centrosymOddOrthLeft m` produces
`[c, √2 yᵀ; √2 x, A + J_m * B] ⊕ (A - J_m * B)`. -/
theorem centrosymOddOrthLeft_transpose_mul_centrosymOddBlock_mul {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m → ℝ) (c : ℝ) :
    let Q := centrosymOddOrthLeft m
    Qᵀ * centrosymOddBlock A B x y c * Q =
      (fromBlocks (centrosymOddBorderLeft A B x y c) 0 0 (A - exchangeMatrix m ℝ * B)).reindex
        (centrosymOddDiagEquiv m) (centrosymOddDiagEquiv m) := by
  intro Q
  have hconj : Qᵀ * centrosymOddBlock A B x y c * Q =
      ((centrosymOddOrthRight m)ᵀ * centrosymOddBlock A B x y c *
        centrosymOddOrthRight m).submatrix (centrosymOddDiagPerm m) (centrosymOddDiagPerm m) := by
    ext i j
    simp only [Q, centrosymOddOrthLeft, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq]
  rw [hconj, centrosymOddOrthRight_transpose_mul_centrosymOddBlock_mul]
  ext u v
  obtain ⟨u, rfl⟩ := (centrosymOddDiagEquiv m).surjective u
  obtain ⟨v, rfl⟩ := (centrosymOddDiagEquiv m).surjective v
  have hperm : ∀ z : Fin (m + 1) ⊕ Fin m,
      centrosymOddDiagPerm m (centrosymOddDiagEquiv m z) =
        centrosymOddDiagEquiv m (Equiv.sumCongr (oddBorderSwapPerm m) (Equiv.refl (Fin m)) z) :=
    fun z ↦ by simp [centrosymOddDiagPerm]
  rw [submatrix_apply, hperm u, hperm v, reindex_apply, submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, reindex_apply, submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases u with i | i <;> rcases v with j | j <;>
    simp [centrosymOddBorderLeft_eq_submatrix]

/-- **First characteristic polynomial factorization in odd dimension**:
`(centrosymOddBlock A B x y c).charpoly =
  (centrosymOddBorderLeft A B x y c).charpoly * (A - J_m * B).charpoly`. -/
theorem charpoly_centrosymOddBlock_left {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) (c : ℝ) :
    (centrosymOddBlock A B x y c).charpoly =
      (centrosymOddBorderLeft A B x y c).charpoly * (A - exchangeMatrix m ℝ * B).charpoly := by
  have hQ : centrosymOddOrthLeft m * (centrosymOddOrthLeft m)ᵀ = 1 :=
    (mem_orthogonalGroup_iff (Fin (2 * m + 1)) ℝ).mp (centrosymOddOrthLeft_mem_orthogonalGroup m)
  rw [← charpoly_orth_conj hQ, centrosymOddOrthLeft_transpose_mul_centrosymOddBlock_mul,
    charpoly_reindex, charpoly_fromBlocks_zero₂₁]

/-- **Second characteristic polynomial factorization in odd dimension**:
`(centrosymOddBlock A B x y c).charpoly =
  (centrosymOddBorderRight A B x y c).charpoly * (A - J_m * B).charpoly`. -/
theorem charpoly_centrosymOddBlock_right {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) (c : ℝ) :
    (centrosymOddBlock A B x y c).charpoly =
      (centrosymOddBorderRight A B x y c).charpoly * (A - exchangeMatrix m ℝ * B).charpoly := by
  rw [charpoly_centrosymOddBlock_left, charpoly_centrosymOddBorderLeft_eq_right]

private lemma exists_odd_sym_eig_components {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    {x y : Fin m → ℝ} {c : ℝ} (hnn : ∀ i j, 0 ≤ centrosymOddBlock A B x y c i j) :
    ∃ (u : Fin m → ℝ) (α : ℝ),
      (∀ i, 0 ≤ u i) ∧ 0 ≤ α ∧ (u ≠ 0 ∨ α ≠ 0) ∧
      (A + exchangeMatrix m ℝ * B) *ᵥ u + α • x = perronRoot (centrosymOddBlock A B x y c) • u ∧
      y ⬝ᵥ u + c * α + y ⬝ᵥ u = perronRoot (centrosymOddBlock A B x y c) * α := by
  have hpos : 0 < 2 * m + 1 := Nat.succ_pos _
  obtain ⟨v, hv_nn, hv0, hv_sym, hv_eig⟩ :=
    IsCentrosym.exists_nonneg_mulVec_perronRoot hpos (isCentrosym_centrosymOddBlock A B x y c) hnn
  let u : Fin m → ℝ := fun i ↦ v (centrosymOddEquiv m (Sum.inl i))
  let α : ℝ := v (centrosymOddEquiv m (Sum.inr (Sum.inl 0)))
  have hv_inr : ∀ j : Fin m,
      v (centrosymOddEquiv m (Sum.inr (Sum.inr j))) = u j.rev := fun j ↦ by
    have hrev := congrFun hv_sym (centrosymOddEquiv m (Sum.inr (Sum.inr j)))
    rw [exchangeMatrix_mulVec, centrosymOddEquiv_rev_inr_inr] at hrev
    exact hrev.symm
  refine ⟨u, α, fun i ↦ hv_nn _, hv_nn _, ?_, ?_, ?_⟩
  · by_contra hzero
    push Not at hzero
    apply hv0
    ext k
    obtain ⟨k, rfl⟩ := (centrosymOddEquiv m).surjective k
    rcases k with i | (l | j)
    · exact congrFun hzero.1 i
    · rcases Subsingleton.elim l 0 with rfl
      exact hzero.2
    · rw [hv_inr j]
      exact congrFun hzero.1 j.rev
  · ext i
    have hi := congrFun hv_eig (centrosymOddEquiv m (Sum.inl i))
    rw [mulVec, dotProduct, ← (centrosymOddEquiv m).sum_comp, Fintype.sum_sum_type,
      Fintype.sum_sum_type] at hi
    have h1 : ∑ j : Fin m, centrosymOddBlock A B x y c (centrosymOddEquiv m (Sum.inl i))
        (centrosymOddEquiv m (Sum.inl j)) * v (centrosymOddEquiv m (Sum.inl j)) =
        (A *ᵥ u) i := by
      simp [mulVec, dotProduct, u]
    have h2 : ∑ l : Fin 1, centrosymOddBlock A B x y c (centrosymOddEquiv m (Sum.inl i))
        (centrosymOddEquiv m (Sum.inr (Sum.inl l))) *
          v (centrosymOddEquiv m (Sum.inr (Sum.inl l))) = α * x i := by
      rw [Fin.sum_univ_one]
      simp [α, mul_comm]
    have h3 : ∑ j : Fin m, centrosymOddBlock A B x y c (centrosymOddEquiv m (Sum.inl i))
        (centrosymOddEquiv m (Sum.inr (Sum.inr j))) *
          v (centrosymOddEquiv m (Sum.inr (Sum.inr j))) =
        ((exchangeMatrix m ℝ * B) *ᵥ u) i := by
      simp_rw [centrosymOddBlock_apply_inl_inr_inr, hv_inr]
      rw [← Equiv.sum_comp Fin.revPerm]
      simp [mulVec, dotProduct]
    rw [h1, h2, h3] at hi
    simp only [Pi.add_apply, add_mulVec, Pi.smul_apply, smul_eq_mul]
    have hi' : (A *ᵥ u) i + (α * x i + ((exchangeMatrix m ℝ * B) *ᵥ u) i) =
        perronRoot (centrosymOddBlock A B x y c) * u i := by
      simpa [u] using hi
    linarith
  · have hmid := congrFun hv_eig (centrosymOddEquiv m (Sum.inr (Sum.inl 0)))
    rw [mulVec, dotProduct, ← (centrosymOddEquiv m).sum_comp, Fintype.sum_sum_type,
      Fintype.sum_sum_type] at hmid
    have h1 : ∑ j : Fin m,
        centrosymOddBlock A B x y c (centrosymOddEquiv m (Sum.inr (Sum.inl 0)))
          (centrosymOddEquiv m (Sum.inl j)) * v (centrosymOddEquiv m (Sum.inl j)) = y ⬝ᵥ u := by
      simp [dotProduct, u]
    have h2 : ∑ l : Fin 1,
        centrosymOddBlock A B x y c (centrosymOddEquiv m (Sum.inr (Sum.inl 0)))
          (centrosymOddEquiv m (Sum.inr (Sum.inl l))) *
            v (centrosymOddEquiv m (Sum.inr (Sum.inl l))) = c * α := by
      rw [Fin.sum_univ_one]
      simp [α]
    have h3 : ∑ j : Fin m,
        centrosymOddBlock A B x y c (centrosymOddEquiv m (Sum.inr (Sum.inl 0)))
          (centrosymOddEquiv m (Sum.inr (Sum.inr j))) *
            v (centrosymOddEquiv m (Sum.inr (Sum.inr j))) = y ⬝ᵥ u := by
      simp_rw [centrosymOddBlock_apply_inr_inl_inr_inr, hv_inr]
      rw [← Equiv.sum_comp Fin.revPerm]
      simp [dotProduct, u]
    rw [h1, h2, h3] at hmid
    have hmid' : y ⬝ᵥ u + (c * α + y ⬝ᵥ u) = perronRoot (centrosymOddBlock A B x y c) * α := by
      simpa [α] using hmid
    linarith

/-- When `centrosymOddBlock A B x y c` is entrywise nonnegative, its Perron root is attained by a
nonzero nonnegative eigenvector of `centrosymOddBorderLeft A B x y c`. -/
theorem exists_mulVec_perronRoot_centrosymOddBorderLeft {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} {x y : Fin m → ℝ} {c : ℝ}
    (hnn : ∀ i j, 0 ≤ centrosymOddBlock A B x y c i j) :
    ∃ w : Fin (m + 1) → ℝ, (∀ i, 0 ≤ w i) ∧ w ≠ 0 ∧
      centrosymOddBorderLeft A B x y c *ᵥ w = perronRoot (centrosymOddBlock A B x y c) • w := by
  obtain ⟨u, α, hu_nn, hα_nn, hne, heig1, heig2⟩ := exists_odd_sym_eig_components hnn
  let w : Fin (m + 1) → ℝ :=
    (Sum.elim (fun _ : Fin 1 ↦ α) (Real.sqrt 2 • u)) ∘ (finOneSumFinEquiv m).symm
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨w, fun k ↦ ?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := (finOneSumFinEquiv m).surjective k
    rcases k with l | i
    · simpa [w] using hα_nn
    · simpa [w] using mul_nonneg hs_pos.le (hu_nn i)
  · intro hw0
    rcases hne with hu0 | hα0
    · apply hu0
      ext i
      have hi := congrFun hw0 (finOneSumFinEquiv m (Sum.inr i))
      simp only [w, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply, mul_eq_zero, hs_pos.ne', false_or] at hi
      exact hi
    · apply hα0
      have h0 := congrFun hw0 (finOneSumFinEquiv m (Sum.inl 0))
      simpa [w] using h0
  · ext k
    obtain ⟨k, rfl⟩ := (finOneSumFinEquiv m).surjective k
    rw [mulVec, dotProduct, ← (finOneSumFinEquiv m).sum_comp, Fintype.sum_sum_type,
      Fin.sum_univ_one]
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rcases k with l | i
    · rcases Subsingleton.elim l 0 with rfl
      simp only [centrosymOddBorderLeft_apply_inl_inl, centrosymOddBorderLeft_apply_inl_inr,
        w, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        Pi.smul_apply, smul_eq_mul]
      have hsum : ∑ j : Fin m, Real.sqrt 2 * y j * (Real.sqrt 2 * u j) = 2 * (y ⬝ᵥ u) := by
        calc
          ∑ j : Fin m, Real.sqrt 2 * y j * (Real.sqrt 2 * u j)
            = ∑ j : Fin m, (Real.sqrt 2 * Real.sqrt 2) * (y j * u j) :=
              Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 2 * (y ⬝ᵥ u) := by rw [← Finset.mul_sum, hs2]; rfl
      rw [hsum]
      linarith [heig2]
    · simp only [centrosymOddBorderLeft_apply_inr_inl, centrosymOddBorderLeft_apply_inr_inr,
        w, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
        Pi.smul_apply, smul_eq_mul]
      have hsum : ∑ j : Fin m, (A + exchangeMatrix m ℝ * B) i j * (Real.sqrt 2 * u j) =
          Real.sqrt 2 * ((A + exchangeMatrix m ℝ * B) *ᵥ u) i := by
        rw [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hi1 := congrFun heig1 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1
      rw [hsum]
      nlinarith

/-- When `centrosymOddBlock A B x y c` is entrywise nonnegative, its Perron root is attained by a
nonzero nonnegative eigenvector of `centrosymOddBorderRight A B x y c`. -/
theorem exists_mulVec_perronRoot_centrosymOddBorderRight {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} {x y : Fin m → ℝ} {c : ℝ}
    (hnn : ∀ i j, 0 ≤ centrosymOddBlock A B x y c i j) :
    ∃ w : Fin (m + 1) → ℝ, (∀ i, 0 ≤ w i) ∧ w ≠ 0 ∧
      centrosymOddBorderRight A B x y c *ᵥ w = perronRoot (centrosymOddBlock A B x y c) • w := by
  obtain ⟨w₁, hw₁_nn, hw₁_ne, hw₁_eig⟩ := exists_mulVec_perronRoot_centrosymOddBorderLeft hnn
  refine ⟨w₁ ∘ (oddBorderSwapPerm m).symm, fun i ↦ hw₁_nn _, ?_, ?_⟩
  · intro h0
    apply hw₁_ne
    ext i
    simpa using congrFun h0 (oddBorderSwapPerm m i)
  · ext i
    have hi := congrFun hw₁_eig ((oddBorderSwapPerm m).symm i)
    rw [centrosymOddBorderLeft_eq_submatrix] at hi
    simp only [mulVec, dotProduct, submatrix_apply, Equiv.apply_symm_apply, Pi.smul_apply,
      smul_eq_mul] at hi
    rw [mulVec, dotProduct, ← Equiv.sum_comp (oddBorderSwapPerm m), Pi.smul_apply, smul_eq_mul,
      Function.comp_apply]
    simpa [Function.comp_apply] using hi

/-- When `centrosymOddBlock A B x y c` is entrywise nonnegative, its Perron root lies in
`spectrum ℝ (centrosymOddBorderLeft A B x y c)`. -/
theorem perronRoot_mem_spectrum_centrosymOddBorderLeft {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} {x y : Fin m → ℝ} {c : ℝ}
    (hnn : ∀ i j, 0 ≤ centrosymOddBlock A B x y c i j) :
    perronRoot (centrosymOddBlock A B x y c) ∈ spectrum ℝ (centrosymOddBorderLeft A B x y c) := by
  obtain ⟨w, _, hw0, heig⟩ := exists_mulVec_perronRoot_centrosymOddBorderLeft hnn
  exact mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw0, heig⟩

/-- When `centrosymOddBlock A B x y c` is entrywise nonnegative, its Perron root lies in
`spectrum ℝ (centrosymOddBorderRight A B x y c)`. -/
theorem perronRoot_mem_spectrum_centrosymOddBorderRight {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) ℝ} {x y : Fin m → ℝ} {c : ℝ}
    (hnn : ∀ i j, 0 ≤ centrosymOddBlock A B x y c i j) :
    perronRoot (centrosymOddBlock A B x y c) ∈ spectrum ℝ (centrosymOddBorderRight A B x y c) := by
  obtain ⟨w, _, hw0, heig⟩ := exists_mulVec_perronRoot_centrosymOddBorderRight hnn
  exact mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw0, heig⟩

/-- **First Perron-root reduction in odd dimension**: for entrywise nonnegative
`centrosymOddBlock A B x y c`,
`perronRoot (centrosymOddBlock A B x y c) = perronRoot (centrosymOddBorderLeft A B x y c)`. -/
theorem perronRoot_centrosymOddBlock_left {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    {x y : Fin m → ℝ} {c : ℝ} (hnn : ∀ i j, 0 ≤ centrosymOddBlock A B x y c i j) :
    perronRoot (centrosymOddBlock A B x y c) = perronRoot (centrosymOddBorderLeft A B x y c) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨w, _, hw0, heig⟩ := exists_mulVec_perronRoot_centrosymOddBorderLeft hnn
    exact le_perronRoot_of_mulVec_eq_smul hw0 heig
  · exact perronRoot_le_of_charpoly_dvd ⟨(A - exchangeMatrix m ℝ * B).charpoly,
      charpoly_centrosymOddBlock_left A B x y c⟩

/-- **Second Perron-root reduction in odd dimension**: for entrywise nonnegative
`centrosymOddBlock A B x y c`,
`perronRoot (centrosymOddBlock A B x y c) = perronRoot (centrosymOddBorderRight A B x y c)`. -/
theorem perronRoot_centrosymOddBlock_right {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    {x y : Fin m → ℝ} {c : ℝ} (hnn : ∀ i j, 0 ≤ centrosymOddBlock A B x y c i j) :
    perronRoot (centrosymOddBlock A B x y c) = perronRoot (centrosymOddBorderRight A B x y c) := by
  rw [perronRoot_centrosymOddBlock_left hnn, perronRoot_centrosymOddBorderLeft_eq_right]

end OddCantoniButler

/-! ### 5. Real spectrum of `3 × 3` nonnegative centrosymmetric matrices -/

section FinThreeRealSpectrum

private lemma im_eq_zero_of_sq_eq_ofReal_nonneg {w : ℂ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hw : w ^ 2 = (Δ : ℂ)) : w.im = 0 := by
  by_contra him
  have hre : w.re ^ 2 - w.im ^ 2 = Δ := by
    have := congrArg Complex.re hw
    simpa [sq, Complex.mul_re] using this
  have him2 : 2 * w.re * w.im = 0 := by
    have h := congrArg Complex.im hw
    simp only [sq, Complex.mul_im, Complex.ofReal_im] at h
    linarith
  have hre0 : w.re = 0 := by
    rcases mul_eq_zero.mp him2 with h2 | him0
    · linarith
    · exact absurd him0 him
  rw [hre0, zero_pow (by norm_num), zero_sub] at hre
  have him_sq : 0 < w.im ^ 2 := sq_pos_of_ne_zero him
  linarith

/-- **Real spectrum theorem in dimension `3`**: every complex root of the characteristic polynomial
of a `3 × 3` entrywise nonnegative centrosymmetric real matrix `C` is real (`z.im = 0`). -/
theorem im_eq_zero_of_isRoot_charpoly_fin_three {C : Matrix (Fin 3) (Fin 3) ℝ}
    (hC : C.IsCentrosym) (hnn : ∀ i j, 0 ≤ C i j) {z : ℂ}
    (hz : (C.map Complex.ofReal).charpoly.IsRoot z) : z.im = 0 := by
  obtain ⟨A, B, x, y, c, hA, hB, hx, hy, hc, rfl⟩ :=
    exists_centrosymOddBlock_nonneg_of_isCentrosym (m := 1) hC hnn
  have hchar : (centrosymOddBlock A B x y c).charpoly =
      (centrosymOddBorderLeft A B x y c).charpoly * (A - exchangeMatrix 1 ℝ * B).charpoly :=
    charpoly_centrosymOddBlock_left A B x y c
  rw [charpoly_map_ofReal, hchar, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul,
    mul_eq_zero] at hz
  rcases hz with hz_border | hz_diff
  · set M : Matrix (Fin 2) (Fin 2) ℝ := centrosymOddBorderLeft A B x y c
    have hM : M.charpoly = Polynomial.X ^ 2 - Polynomial.C M.trace * Polynomial.X +
        Polynomial.C M.det := charpoly_fin_two M
    have h0 : finOneSumFinEquiv 1 (Sum.inl 0) = (0 : Fin 2) := by decide
    have h1 : finOneSumFinEquiv 1 (Sum.inr 0) = (1 : Fin 2) := by decide
    have hM00 : M 0 0 = c := by
      rw [← h0]
      exact centrosymOddBorderLeft_apply_inl_inl A B x y c 0 0
    have hM01 : M 0 1 = Real.sqrt 2 * y 0 := by
      rw [← h0, ← h1]
      exact centrosymOddBorderLeft_apply_inl_inr A B x y c 0 0
    have hM10 : M 1 0 = Real.sqrt 2 * x 0 := by
      rw [← h1, ← h0]
      exact centrosymOddBorderLeft_apply_inr_inl A B x y c 0 0
    have hM11 : M 1 1 = A 0 0 + B 0 0 := by
      rw [← h1]
      have h := centrosymOddBorderLeft_apply_inr_inr A B x y c 0 0
      rw [Matrix.add_apply, exchangeMatrix_mul_apply, Fin.rev_zero] at h
      exact h
    have hdet : M.det = c * (A 0 0 + B 0 0) - 2 * (x 0 * y 0) := by
      rw [Matrix.det_fin_two, hM00, hM01, hM10, hM11]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc
        c * (A 0 0 + B 0 0) - Real.sqrt 2 * y 0 * (Real.sqrt 2 * x 0)
          = c * (A 0 0 + B 0 0) - (Real.sqrt 2 * Real.sqrt 2) * (x 0 * y 0) := by ring
        _ = c * (A 0 0 + B 0 0) - 2 * (x 0 * y 0) := by rw [hs2]
    have htr : M.trace = c + (A 0 0 + B 0 0) := by
      rw [Matrix.trace_fin_two, hM00, hM11]
    have hz_quad : z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) = 0 := by
      simpa [M, hM, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] using hz_border
    set Δ : ℝ := (c - (A 0 0 + B 0 0)) ^ 2 + 8 * (x 0 * y 0)
    have hΔ : 0 ≤ Δ :=
      add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (hx 0) (hy 0)))
    have hsq : (2 * z - (M.trace : ℂ)) ^ 2 = (Δ : ℂ) := by
      have hΔ_id : (Δ : ℂ) = (M.trace : ℂ) ^ 2 - 4 * (M.det : ℂ) := by
        rw [htr, hdet]
        push_cast [Δ]
        ring
      rw [hΔ_id]
      linear_combination 4 * hz_quad
    have him := im_eq_zero_of_sq_eq_ofReal_nonneg hΔ hsq
    have him2 : (2 * z - (M.trace : ℂ)).im = 2 * z.im := by simp
    linarith
  · set D : Matrix (Fin 1) (Fin 1) ℝ := A - exchangeMatrix 1 ℝ * B
    have hD : D.charpoly = Polynomial.X - Polynomial.C (D 0 0) := by
      rw [charpoly, charmatrix, Matrix.det_unique]
      simp [D]
    rw [hD, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz_diff
    simp [hz_diff]

end FinThreeRealSpectrum

/-! ### 6. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `3 × 3` entrywise nonnegative, centrosymmetric, non-symmetric witness
`[[2, 2, 1], [4, 9, 4], [1, 2, 2]]` with integer eigenvalues `1, 1, 11`. -/
private def centrosymFinThreeWitness : Matrix (Fin 3) (Fin 3) ℝ :=
  centrosymOddBlock (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ)) (Matrix.of fun _ _ : Fin 1 ↦ 1)
    (fun _ ↦ 2) (fun _ ↦ 4) 9

/-- Concrete `3 × 3` entrywise nonnegative non-centrosymmetric witness (the cyclic shift matrix)
whose characteristic polynomial `X^3 - 1` has non-real roots. -/
private def nonCentrosymFinThreeWitness : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if j = i + 1 then 1 else 0

/-- Concrete `4 × 4` entrywise nonnegative centrosymmetric witness (the 4-cycle `0 → 1 → 3 → 2 → 0`)
whose characteristic polynomial `X^4 - 1` has `i` as a non-real root. -/
private def centrosymFinFourWitness : Matrix (Fin 4) (Fin 4) ℝ :=
  centrosymEvenBlock (Matrix.of ![![(0 : ℝ), 1], ![0, 0]]) (Matrix.of ![![(1 : ℝ), 0], ![0, 0]])

/-- Positive witness: `centrosymFinThreeWitness` is centrosymmetric, entrywise nonnegative,
non-symmetric, has Perron root `11`, and has purely real complex characteristic roots. -/
private theorem centrosymFinThreeWitness_spec :
    centrosymFinThreeWitness.IsCentrosym ∧
      (∀ i j, 0 ≤ centrosymFinThreeWitness i j) ∧
      ¬ centrosymFinThreeWitness.IsSymm ∧
      perronRoot centrosymFinThreeWitness = 11 ∧
      ∀ z : ℂ, (centrosymFinThreeWitness.map Complex.ofReal).charpoly.IsRoot z → z.im = 0 := by
  have hC : centrosymFinThreeWitness.IsCentrosym := by
    rw [centrosymFinThreeWitness]
    exact isCentrosym_centrosymOddBlock _ _ _ _ _
  have hnn : ∀ i j, 0 ≤ centrosymFinThreeWitness i j := by
    rw [centrosymFinThreeWitness]
    exact (centrosymOddBlock_nonneg_iff (m := 1) _ _ _ _ _).mpr
      ⟨fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num, fun _ ↦ by norm_num,
        fun _ ↦ by norm_num, by norm_num⟩
  have hnsym : ¬ centrosymFinThreeWitness.IsSymm := by
    intro hs
    have h01 := hs.apply 1 0
    have h0 : centrosymOddEquiv 1 (Sum.inl 0) = (0 : Fin 3) := by decide
    have h1 : centrosymOddEquiv 1 (Sum.inr (Sum.inl 0)) = (1 : Fin 3) := by decide
    have hv01 : centrosymFinThreeWitness 0 1 = 2 := by
      rw [← h0, ← h1, centrosymFinThreeWitness, centrosymOddBlock_apply_inl_inr_inl]
    have hv10 : centrosymFinThreeWitness 1 0 = 4 := by
      rw [← h1, ← h0, centrosymFinThreeWitness, centrosymOddBlock_apply_inr_inl_inl]
    linarith
  have hborder : (centrosymOddBorderLeft (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ 1) (fun _ ↦ 2) (fun _ ↦ 4) 9).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 11) := by
    set M := centrosymOddBorderLeft (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))
      (Matrix.of fun _ _ : Fin 1 ↦ 1) (fun _ ↦ 2) (fun _ ↦ 4) 9
    have h0 : finOneSumFinEquiv 1 (Sum.inl 0) = (0 : Fin 2) := by decide
    have h1 : finOneSumFinEquiv 1 (Sum.inr 0) = (1 : Fin 2) := by decide
    have hM00 : M 0 0 = 9 := by
      rw [← h0]
      exact centrosymOddBorderLeft_apply_inl_inl _ _ _ _ _ 0 0
    have hM01 : M 0 1 = Real.sqrt 2 * 4 := by
      rw [← h0, ← h1]
      exact centrosymOddBorderLeft_apply_inl_inr _ _ _ _ _ 0 0
    have hM10 : M 1 0 = Real.sqrt 2 * 2 := by
      rw [← h1, ← h0]
      exact centrosymOddBorderLeft_apply_inr_inl _ _ _ _ _ 0 0
    have hM11 : M 1 1 = 3 := by
      rw [← h1]
      have h := centrosymOddBorderLeft_apply_inr_inr (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℝ))
        (Matrix.of fun _ _ : Fin 1 ↦ 1) (fun _ ↦ 2) (fun _ ↦ 4) 9 0 0
      simp only [Matrix.add_apply, Matrix.of_apply, exchangeMatrix_mul_apply] at h
      linarith
    have htr : M.trace = 12 := by rw [Matrix.trace_fin_two, hM00, hM11]; norm_num
    have hdet : M.det = 11 := by
      rw [Matrix.det_fin_two, hM00, hM01, hM10, hM11]
      have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination -8 * hs2
    rw [charpoly_fin_two, htr, hdet]
    simp only [map_one]
    rw [show (12 : ℝ) = (12 : ℕ) by norm_num, show (11 : ℝ) = (11 : ℕ) by norm_num,
      map_natCast, map_natCast]
    ring
  have hchar : centrosymFinThreeWitness.charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 11) *
        (Polynomial.X - Polynomial.C 1) := by
    rw [centrosymFinThreeWitness, charpoly_centrosymOddBlock_left, hborder]
    set D : Matrix (Fin 1) (Fin 1) ℝ :=
      Matrix.of (fun _ _ : Fin 1 ↦ (2 : ℝ)) -
        exchangeMatrix 1 ℝ * Matrix.of fun _ _ : Fin 1 ↦ 1
    have hD00 : D 0 0 = 1 := by
      simp only [D, Matrix.sub_apply, Matrix.of_apply, exchangeMatrix_mul_apply]
      norm_num
    have hD : D.charpoly = Polynomial.X - Polynomial.C 1 := by
      rw [charpoly, charmatrix, Matrix.det_unique]
      simp [hD00]
    rw [hD]
  have hperron : perronRoot centrosymFinThreeWitness = 11 := by
    have hspec : spectrum ℂ (centrosymFinThreeWitness.map Complex.ofReal) = {1, 11} := by
      ext z
      rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map_ofReal, hchar]
      simp [Polynomial.IsRoot.def, sub_eq_zero, or_comm]
    rw [perronRoot_def, spectralRadius_eq_of_unital, hspec]
    have hsup : (⨆ z ∈ ({(1 : ℂ), 11} : Set ℂ), ‖z‖ₑ) = 11 := by
      simp only [eNorm_eq_nnNorm]
      refine le_antisymm (iSup₂_le fun z hz ↦ ?_) (le_iSup₂_of_le (11 : ℂ) (by simp) (by norm_num))
      rcases hz with rfl | rfl <;> norm_num
    rw [hsup]
    norm_num
  exact ⟨hC, hnn, hnsym, hperron, fun z hz ↦ im_eq_zero_of_isRoot_charpoly_fin_three hC hnn hz⟩

/-- Sharpness witness in dimension `3`: dropping centrosymmetry allows an entrywise nonnegative
`3 × 3` real matrix with a non-real characteristic root `(-1 + i√3) / 2`. -/
private theorem nonCentrosymFinThreeWitness_spec :
    (∀ i j, 0 ≤ nonCentrosymFinThreeWitness i j) ∧
      ¬ nonCentrosymFinThreeWitness.IsCentrosym ∧
      ∃ z : ℂ, (nonCentrosymFinThreeWitness.map Complex.ofReal).charpoly.IsRoot z ∧ z.im ≠ 0 := by
  refine ⟨fun i j ↦ ?_, ?_, ⟨-1 / 2 + (Real.sqrt 3 / 2) * Complex.I, ?_, ?_⟩⟩
  · rw [nonCentrosymFinThreeWitness, Matrix.of_apply]
    split_ifs <;> norm_num
  · intro h
    have h01 := h.apply 0 1
    simp [nonCentrosymFinThreeWitness] at h01
  · have hchar : nonCentrosymFinThreeWitness.charpoly = Polynomial.X ^ 3 - 1 := by
      rw [charpoly, charmatrix, Matrix.det_fin_three]
      simp [nonCentrosymFinThreeWitness]
      ring
    rw [charpoly_map_ofReal, hchar, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
    have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num)
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (3 / 8 - (Real.sqrt 3 : ℂ) * Complex.I / 8) * hs3 +
      (-(3 / 8) * (Real.sqrt 3 : ℂ) ^ 2 + (1 / 8) * (Real.sqrt 3 : ℂ) ^ 3 * Complex.I) * hI2
  · simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']

/-- Sharpness witness in dimension `4`: an entrywise nonnegative centrosymmetric `4 × 4` matrix can
have non-real eigenvalues (`Complex.I`), showing the `3 × 3` real-spectrum theorem is sharp in
dimension. -/
private theorem centrosymFinFourWitness_spec :
    centrosymFinFourWitness.IsCentrosym ∧
      (∀ i j, 0 ≤ centrosymFinFourWitness i j) ∧
      (centrosymFinFourWitness.map Complex.ofReal).charpoly.IsRoot Complex.I ∧
      Complex.I.im ≠ 0 := by
  have hC : centrosymFinFourWitness.IsCentrosym := by
    rw [centrosymFinFourWitness]
    exact isCentrosym_centrosymEvenBlock _ _
  have hnn : ∀ i j, 0 ≤ centrosymFinFourWitness i j := by
    rw [centrosymFinFourWitness]
    exact (centrosymEvenBlock_nonneg_iff (m := 2) _ _).mpr
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
        fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num⟩
  have hchar : centrosymFinFourWitness.charpoly =
      (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2 + 1) := by
    rw [centrosymFinFourWitness, charpoly_centrosymEvenBlock]
    have hp : (Matrix.of ![![(0 : ℝ), 1], ![0, 0]] +
        exchangeMatrix 2 ℝ * Matrix.of ![![(1 : ℝ), 0], ![0, 0]]).charpoly =
        Polynomial.X ^ 2 - 1 := by
      rw [charpoly_fin_two]
      have h00 : (Matrix.of ![![(0 : ℝ), 1], ![0, 0]] +
          exchangeMatrix 2 ℝ * Matrix.of ![![(1 : ℝ), 0], ![0, 0]]) 0 0 = 0 := by
        simp [exchangeMatrix_mul_apply]
      have h11 : (Matrix.of ![![(0 : ℝ), 1], ![0, 0]] +
          exchangeMatrix 2 ℝ * Matrix.of ![![(1 : ℝ), 0], ![0, 0]]) 1 1 = 0 := by
        simp [exchangeMatrix_mul_apply]
      have h01 : (Matrix.of ![![(0 : ℝ), 1], ![0, 0]] +
          exchangeMatrix 2 ℝ * Matrix.of ![![(1 : ℝ), 0], ![0, 0]]) 0 1 = 1 := by
        simp [exchangeMatrix_mul_apply]
      have h10 : (Matrix.of ![![(0 : ℝ), 1], ![0, 0]] +
          exchangeMatrix 2 ℝ * Matrix.of ![![(1 : ℝ), 0], ![0, 0]]) 1 0 = 1 := by
        simp [exchangeMatrix_mul_apply]
      rw [Matrix.trace_fin_two, Matrix.det_fin_two, h00, h01, h10, h11]
      simp only [add_zero, zero_mul, mul_one, zero_sub, map_zero, sub_zero, map_neg, map_one]
      ring
    have hm : (Matrix.of ![![(0 : ℝ), 1], ![0, 0]] -
        exchangeMatrix 2 ℝ * Matrix.of ![![(1 : ℝ), 0], ![0, 0]]).charpoly =
        Polynomial.X ^ 2 + 1 := by
      rw [charpoly_fin_two]
      have h00 : (Matrix.of ![![(0 : ℝ), 1], ![0, 0]] -
          exchangeMatrix 2 ℝ * Matrix.of ![![(1 : ℝ), 0], ![0, 0]]) 0 0 = 0 := by
        simp [exchangeMatrix_mul_apply]
      have h11 : (Matrix.of ![![(0 : ℝ), 1], ![0, 0]] -
          exchangeMatrix 2 ℝ * Matrix.of ![![(1 : ℝ), 0], ![0, 0]]) 1 1 = 0 := by
        simp [exchangeMatrix_mul_apply]
      have h01 : (Matrix.of ![![(0 : ℝ), 1], ![0, 0]] -
          exchangeMatrix 2 ℝ * Matrix.of ![![(1 : ℝ), 0], ![0, 0]]) 0 1 = 1 := by
        simp [exchangeMatrix_mul_apply]
      have h10 : (Matrix.of ![![(0 : ℝ), 1], ![0, 0]] -
          exchangeMatrix 2 ℝ * Matrix.of ![![(1 : ℝ), 0], ![0, 0]]) 1 0 = -1 := by
        simp [exchangeMatrix_mul_apply]
      rw [Matrix.trace_fin_two, Matrix.det_fin_two, h00, h01, h10, h11]
      simp
    rw [hp, hm]
  refine ⟨hC, hnn, ?_, by simp⟩
  rw [charpoly_map_ofReal, hchar, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul]
  simp [Complex.I_sq]

end Witnesses

end Matrix
