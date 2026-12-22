/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import PaperLib.Analysis.Matrix.AscendingWeyl
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Ostrowski's Congruence Theorem, Loewner Eigenvalue Monotonicity, and Symmetrized Pencils

For finite Hermitian matrices over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module establishes Loewner and
strict Loewner monotonicity of ordered eigenvalues, Ostrowski's quantitative congruence eigenvalue
bounds (A. M. Ostrowski, *Proc. Nat. Acad. Sci. U.S.A.*, 1959; R. A. Horn and C. R. Johnson,
*Matrix Analysis*, 2nd ed., Cambridge University Press, 2013), and the spectral theory of the
positive-definite inverse square-root symmetrized pencil `(CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹`
together with simultaneous `Q`-orthonormal left-eigenvector diagonalization of `P * Q⁻¹`. All
results are proved under standard Lean axioms.

## Main declarations

- **Loewner eigenvalue monotonicity**: `Matrix.IsHermitian.eigenvaluesInc_le_of_posSemidef_sub`,
  `Matrix.IsHermitian.eigenvalues₀_le_of_posSemidef_sub_hermitian`,
  `Matrix.IsHermitian.minEigenvalue_le_of_posSemidef_sub`,
  `Matrix.IsHermitian.maxEigenvalue_le_of_posSemidef_sub`,
  `Matrix.IsHermitian.eigenvaluesInc_lt_of_posDef_sub`,
  `Matrix.IsHermitian.eigenvalues₀_lt_of_posDef_sub`.
- **Ostrowski's congruence bounds**: `Matrix.posDef_conjTranspose_mul_of_isUnit`,
  `Matrix.posDef_mul_conjTranspose_of_isUnit`, `Matrix.eigenvaluesInc_conjTranspose_mul_self_eq`,
  `Matrix.minEigenvalue_conjTranspose_mul_self_eq`,
  `Matrix.maxEigenvalue_conjTranspose_mul_self_eq`,
  `Matrix.IsHermitian.ostrowski_eigenvaluesInc_bounds_of_nonneg`,
  `Matrix.IsHermitian.ostrowski_eigenvaluesInc_bounds`,
  `Matrix.PosSemidef.ostrowski_eigenvaluesInc_bounds`,
  `Matrix.IsHermitian.ostrowski_eigenvaluesInc_bounds_of_nonpos`,
  `Matrix.IsHermitian.exists_ostrowski_factor_eigenvaluesInc`,
  `Matrix.IsHermitian.ostrowski_eigenvaluesInc_transpose_bounds_of_nonneg`.
- **Symmetrized positive-definite pencils and left-eigenvector basis**:
  `Matrix.PosDef.isUnit_inv_cfcSqrt`, `Matrix.isHermitian_inv_cfcSqrt`,
  `Matrix.PosDef.inv_cfcSqrt_mul_inv_cfcSqrt`, `Matrix.isHermitian_inv_cfcSqrt_conj`,
  `Matrix.posSemidef_inv_cfcSqrt_conj`, `Matrix.PosDef.posDef_inv_cfcSqrt_conj`,
  `Matrix.PosDef.charpoly_inv_cfcSqrt_conj_eq_mul_inv`,
  `Matrix.PosDef.charpoly_inv_cfcSqrt_conj_eq_inv_mul`, `Matrix.PosDef.det_inv_cfcSqrt_conj`,
  `Matrix.PosDef.eigenvaluesInc_inv_cfcSqrt_conj_bounds_of_nonneg`,
  `Matrix.PosDef.eigenvaluesInc_inv_cfcSqrt_conj_bounds_of_posSemidef`,
  `Matrix.PosDef.eigenvaluesInc_inv_cfcSqrt_conj_le_one_of_posSemidef_sub`,
  `Matrix.PosDef.eigenvaluesInc_inv_cfcSqrt_conj_mem_Icc_of_posSemidef_sub`,
  `Matrix.PosDef.eigenvaluesInc_inv_cfcSqrt_conj_lt_one_of_posDef_sub`,
  `Matrix.PosDef.eigenvaluesInc_inv_cfcSqrt_conj_mem_Ioo_of_posDef_sub`,
  `Matrix.PosDef.eigenvaluesInc_inv_cfcSqrt_conj_antitone`,
  `Matrix.PosDef.spectrum_mul_inv_eq_range_eigenvaluesInc`,
  `Matrix.PosDef.spectrum_inv_mul_eq_range_eigenvaluesInc`,
  `Matrix.PosDef.exists_left_eigenvector_basis_mul_inv`.
- **Two-dimensional witnesses**: `Matrix.ostrowski_strict_separation_fin_two`,
  `Matrix.ostrowski_indefinite_sign_reversal_fin_two`,
  `Matrix.exists_nonsymm_pencil_left_eigenvector_fin_two`.

## References

* Parinaz Farajiparvar, Ahmad Beirami, Matthew Nokleby, *Information Bottleneck Methods for
  Distributed Learning*, arXiv:1810.11499 (2018) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Matrix

/-! ### Loewner Monotonicity of Ordered Eigenvalues -/

section LoewnerMonotonicity

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Loewner monotonicity of ascending eigenvalues**: if `B - A` is positive semidefinite, every
ascending eigenvalue of `A` is bounded above by the corresponding eigenvalue of `B`. -/
theorem IsHermitian.eigenvaluesInc_le_of_posSemidef_sub {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosSemidef)
    (i : Fin (Fintype.card n)) : hA.eigenvaluesInc i ≤ hB.eigenvaluesInc i := by
  have hn : 0 < Fintype.card n := Nat.zero_lt_of_lt i.isLt
  have hsum : (A + (B - A)).IsHermitian := by simpa only [add_sub_cancel] using hB
  have hw := hA.le_eigenvaluesInc_add hBA.isHermitian hsum i ⟨0, hn⟩
    (show (⟨0, hn⟩ : Fin (Fintype.card n)) ≤ i from Nat.zero_le i.val)
  have h0 : 0 ≤ hBA.isHermitian.eigenvaluesInc ⟨0, hn⟩ := hBA.eigenvaluesInc_nonneg ⟨0, hn⟩
  have heq : hsum.eigenvaluesInc i = hB.eigenvaluesInc i :=
    congrFun (hsum.eigenvaluesInc_congr (add_sub_cancel A B) hB) i
  have hidx : (⟨i.val - 0, by omega⟩ : Fin (Fintype.card n)) = i := Fin.ext (Nat.sub_zero i.val)
  rw [hidx, heq] at hw; linarith

/-- **Loewner monotonicity of descending eigenvalues**: if `B - A` is positive semidefinite, every
descending eigenvalue of `A` is bounded above by the corresponding eigenvalue of `B`. -/
theorem IsHermitian.eigenvalues₀_le_of_posSemidef_sub_hermitian {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosSemidef)
    (i : Fin (Fintype.card n)) : hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
  rw [← hA.eigenvaluesInc_rev_eq_eigenvalues₀, ← hB.eigenvaluesInc_rev_eq_eigenvalues₀]
  exact hA.eigenvaluesInc_le_of_posSemidef_sub hB hBA i.rev

/-- Loewner monotonicity for the smallest eigenvalue of a Hermitian matrix. -/
theorem IsHermitian.minEigenvalue_le_of_posSemidef_sub [Nonempty n] {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosSemidef) :
    hA.minEigenvalue ≤ hB.minEigenvalue := by
  rw [minEigenvalue_def, minEigenvalue_def]
  exact hA.eigenvaluesInc_le_of_posSemidef_sub hB hBA ⟨0, Fintype.card_pos⟩

/-- Loewner monotonicity for the largest eigenvalue of a Hermitian matrix. -/
theorem IsHermitian.maxEigenvalue_le_of_posSemidef_sub [Nonempty n] {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosSemidef) :
    hA.maxEigenvalue ≤ hB.maxEigenvalue := by
  rw [maxEigenvalue_def, maxEigenvalue_def]
  exact hA.eigenvalues₀_le_of_posSemidef_sub_hermitian hB hBA ⟨0, Fintype.card_pos⟩

/-- **Strict Loewner monotonicity of ascending eigenvalues**: if `B - A` is positive definite,
every ascending eigenvalue of `A` is strictly smaller than the corresponding eigenvalue of `B`. -/
theorem IsHermitian.eigenvaluesInc_lt_of_posDef_sub {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosDef)
    (i : Fin (Fintype.card n)) : hA.eigenvaluesInc i < hB.eigenvaluesInc i := by
  have hn : 0 < Fintype.card n := Nat.zero_lt_of_lt i.isLt
  have : Nonempty n := Fintype.card_pos_iff.mp hn
  have hsum : (A + (B - A)).IsHermitian := by simpa only [add_sub_cancel] using hB
  have hw := hA.le_eigenvaluesInc_add hBA.isHermitian hsum i ⟨0, hn⟩
    (show (⟨0, hn⟩ : Fin (Fintype.card n)) ≤ i from Nat.zero_le i.val)
  have hpos : 0 < hBA.isHermitian.eigenvaluesInc ⟨0, hn⟩ := by
    simpa only [minEigenvalue_def] using hBA.minEigenvalue_pos
  have heq : hsum.eigenvaluesInc i = hB.eigenvaluesInc i :=
    congrFun (hsum.eigenvaluesInc_congr (add_sub_cancel A B) hB) i
  have hidx : (⟨i.val - 0, by omega⟩ : Fin (Fintype.card n)) = i := Fin.ext (Nat.sub_zero i.val)
  rw [hidx, heq] at hw; linarith

/-- **Strict Loewner monotonicity of descending eigenvalues**: if `B - A` is positive definite,
every descending eigenvalue of `A` is strictly smaller than the corresponding eigenvalue of `B`. -/
theorem IsHermitian.eigenvalues₀_lt_of_posDef_sub {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosDef)
    (i : Fin (Fintype.card n)) : hA.eigenvalues₀ i < hB.eigenvalues₀ i := by
  rw [← hA.eigenvaluesInc_rev_eq_eigenvalues₀, ← hB.eigenvaluesInc_rev_eq_eigenvalues₀]
  exact hA.eigenvaluesInc_lt_of_posDef_sub hB hBA i.rev

end LoewnerMonotonicity

/-! ### Ostrowski's Congruence Theorem -/

section OstrowskiCongruence

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma maxEigenvalue_congr_eq [Nonempty n] {A B : Matrix n n 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

private lemma eigenvalues₀_congr_eq {A B : Matrix n n 𝕜} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

/-- For an invertible square matrix `S`, the right Gram matrix `Sᴴ * S` is positive definite. -/
theorem posDef_conjTranspose_mul_of_isUnit {S : Matrix n n 𝕜} (hS : IsUnit S) :
    (Sᴴ * S).PosDef := by
  simpa only [Matrix.mul_one, star_eq_conjTranspose] using
    (Matrix.IsUnit.posDef_star_left_conjugate_iff hS).mpr Matrix.PosDef.one

/-- For an invertible square matrix `S`, the left Gram matrix `S * Sᴴ` is positive definite. -/
theorem posDef_mul_conjTranspose_of_isUnit {S : Matrix n n 𝕜} (hS : IsUnit S) :
    (S * Sᴴ).PosDef := by
  have hSh : IsUnit Sᴴ := by rw [← star_eq_conjTranspose]; exact hS.star
  simpa only [conjTranspose_conjTranspose] using posDef_conjTranspose_mul_of_isUnit hSh

private lemma eigenvalues₀_eq_of_charpoly_eq {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hchar : A.charpoly = B.charpoly) :
    hA.eigenvalues₀ = hB.eigenvalues₀ := by
  have hlist : List.ofFn hA.eigenvalues₀ = List.ofFn hB.eigenvalues₀ := by
    rw [← hA.sort_roots_charpoly_eq_eigenvalues₀, ← hB.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  simpa only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] using hget

/-- The Gram matrices `Sᴴ * S` and `S * Sᴴ` share identical ascending eigenvalues. -/
theorem eigenvaluesInc_conjTranspose_mul_self_eq (S : Matrix n n 𝕜) :
    (isHermitian_conjTranspose_mul_self S).eigenvaluesInc =
      (isHermitian_mul_conjTranspose_self S).eigenvaluesInc := by
  have h0 := eigenvalues₀_eq_of_charpoly_eq (isHermitian_conjTranspose_mul_self S)
    (isHermitian_mul_conjTranspose_self S) (charpoly_mul_comm Sᴴ S)
  funext i; rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def, h0]

/-- The Gram matrices `Sᴴ * S` and `S * Sᴴ` have the same smallest eigenvalue. -/
theorem minEigenvalue_conjTranspose_mul_self_eq [Nonempty n] (S : Matrix n n 𝕜) :
    (isHermitian_conjTranspose_mul_self S).minEigenvalue =
      (isHermitian_mul_conjTranspose_self S).minEigenvalue := by
  rw [IsHermitian.minEigenvalue_def, IsHermitian.minEigenvalue_def,
    eigenvaluesInc_conjTranspose_mul_self_eq]

/-- The Gram matrices `Sᴴ * S` and `S * Sᴴ` have the same largest eigenvalue. -/
theorem maxEigenvalue_conjTranspose_mul_self_eq [Nonempty n] (S : Matrix n n 𝕜) :
    (isHermitian_conjTranspose_mul_self S).maxEigenvalue =
      (isHermitian_mul_conjTranspose_self S).maxEigenvalue := by
  rw [IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last,
    IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last, eigenvaluesInc_conjTranspose_mul_self_eq]

private lemma ostrowski_eigenvalues₀_lower_of_nonneg [Nonempty n] {A S : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hS : IsUnit S) {k : Fin (Fintype.card n)}
    (hk : 0 ≤ hA.eigenvalues₀ k) :
    (posDef_conjTranspose_mul_of_isUnit hS).isHermitian.minEigenvalue * hA.eigenvalues₀ k ≤
      (isHermitian_conjTranspose_mul_mul S hA).eigenvalues₀ k := by
  have hTA : A.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA
  have hSAS : (Sᴴ * A * S).IsHermitian := isHermitian_conjTranspose_mul_mul S hA
  have hTSAS : (Sᴴ * A * S).toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hSAS
  obtain ⟨V, hVdim, hVlow⟩ :=
    hTA.exists_submodule_forall_unit_eigenvalue_le_re_inner finrank_euclideanSpace k
  have hdet : S.det ≠ 0 := ((isUnit_iff_isUnit_det S).mp hS).ne_zero
  let e : EuclideanSpace 𝕜 n ≃ₗ[𝕜] EuclideanSpace 𝕜 n := (S.toEuclideanCLE hdet).toLinearEquiv
  let W : Submodule 𝕜 (EuclideanSpace 𝕜 n) := V.map e.symm.toLinearMap
  have hWdim : Module.finrank 𝕜 W = (k : ℕ) + 1 := by rw [LinearEquiv.finrank_map_eq, hVdim]
  obtain ⟨x, hxW, hx1, hxhi⟩ :=
    hTSAS.exists_unit_vector_re_inner_le_eigenvalue finrank_euclideanSpace k W hWdim
  obtain ⟨y, hyV, hxy⟩ := hxW
  have hx_eq : x = e.symm y := hxy.symm
  have hey : S.toEuclideanLin x = y := by
    rw [hx_eq]
    simpa only [e, ContinuousLinearEquiv.coe_toLinearEquiv, toEuclideanCLE_apply] using
      e.apply_symm_apply y
  have hquad : RCLike.re ⟪(Sᴴ * A * S).toEuclideanLin x, x⟫_𝕜 =
      RCLike.re ⟪A.toEuclideanLin y, y⟫_𝕜 := by
    rw [inner_re_symm, ← inner_toEuclideanLin_toEuclideanLin S A x, hey, inner_re_symm]
  have hy_bound : hA.eigenvalues₀ k * ‖y‖ ^ 2 ≤ RCLike.re ⟪A.toEuclideanLin y, y⟫_𝕜 := by
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
      let u : EuclideanSpace 𝕜 n := ((‖y‖⁻¹ : ℝ) : 𝕜) • y
      have hu1 : ‖u‖ = 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hyn]
      have hu := hVlow u (V.smul_mem ((‖y‖⁻¹ : ℝ) : 𝕜) hyV) hu1
      have hscale : RCLike.re ⟪A.toEuclideanLin u, u⟫_𝕜 =
          (‖y‖ ^ 2)⁻¹ * RCLike.re ⟪A.toEuclideanLin y, y⟫_𝕜 := by
        simp only [u, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
          ← mul_assoc, ← RCLike.ofReal_mul, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
          zero_mul, sub_zero]
        ring
      have hk_eq : hTA.eigenvalues finrank_euclideanSpace k = hA.eigenvalues₀ k := rfl
      rw [hk_eq, hscale] at hu
      rw [mul_comm]
      exact (le_inv_mul_iff₀ (sq_pos_of_ne_zero hyn)).mp hu
  have hgram : (posDef_conjTranspose_mul_of_isUnit hS).isHermitian.minEigenvalue ≤ ‖y‖ ^ 2 := by
    have hm :=
      (posDef_conjTranspose_mul_of_isUnit hS).isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x
    have h1id : (1 : Matrix n n 𝕜).toEuclideanLin y = y := by ext j; simp
    have hny : ‖y‖ ^ 2 = RCLike.re ⟪x, (Sᴴ * S).toEuclideanLin x⟫_𝕜 := by
      have h1 := inner_toEuclideanLin_toEuclideanLin S (1 : Matrix n n 𝕜) x
      rw [Matrix.mul_one, hey, h1id] at h1
      rw [← h1, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rwa [hx1, one_pow, mul_one, ← hny] at hm
  have hSAS_eq : hTSAS.eigenvalues finrank_euclideanSpace k = hSAS.eigenvalues₀ k := rfl
  rw [hSAS_eq, hquad] at hxhi
  calc (posDef_conjTranspose_mul_of_isUnit hS).isHermitian.minEigenvalue * hA.eigenvalues₀ k
      = hA.eigenvalues₀ k * (posDef_conjTranspose_mul_of_isUnit hS).isHermitian.minEigenvalue :=
        mul_comm _ _
    _ ≤ hA.eigenvalues₀ k * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_left hgram hk
    _ ≤ RCLike.re ⟪A.toEuclideanLin y, y⟫_𝕜 := hy_bound
    _ ≤ hSAS.eigenvalues₀ k := hxhi

private lemma ostrowski_eigenvalues₀_bounds_of_nonneg [Nonempty n] {A S : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hS : IsUnit S) {k : Fin (Fintype.card n)}
    (hk : 0 ≤ hA.eigenvalues₀ k) :
    (posDef_conjTranspose_mul_of_isUnit hS).isHermitian.minEigenvalue * hA.eigenvalues₀ k ≤
      (isHermitian_conjTranspose_mul_mul S hA).eigenvalues₀ k ∧
    (isHermitian_conjTranspose_mul_mul S hA).eigenvalues₀ k ≤
      (posDef_conjTranspose_mul_of_isUnit hS).isHermitian.maxEigenvalue * hA.eigenvalues₀ k := by
  have hlow := ostrowski_eigenvalues₀_lower_of_nonneg hA hS hk
  refine ⟨hlow, ?_⟩
  have hSAS : (Sᴴ * A * S).IsHermitian := isHermitian_conjTranspose_mul_mul S hA
  have hmin_pos : 0 < (posDef_conjTranspose_mul_of_isUnit hS).isHermitian.minEigenvalue :=
    (posDef_conjTranspose_mul_of_isUnit hS).minEigenvalue_pos
  have hSinv : IsUnit S⁻¹ := isUnit_nonsing_inv_iff.mpr hS
  have hlow_inv := ostrowski_eigenvalues₀_lower_of_nonneg hSAS hSinv
    ((mul_nonneg hmin_pos.le hk).trans hlow)
  have hundo : S⁻¹ᴴ * (Sᴴ * A * S) * S⁻¹ = A := by
    have hdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS
    have hdet_h : IsUnit Sᴴ.det := by rw [det_conjTranspose]; exact hdet.star
    calc S⁻¹ᴴ * (Sᴴ * A * S) * S⁻¹
        = (Sᴴ⁻¹ * Sᴴ) * A * (S * S⁻¹) := by
          rw [conjTranspose_nonsing_inv]; simp only [Matrix.mul_assoc]
      _ = A := by
          rw [nonsing_inv_mul _ hdet_h, mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.mul_one]
  have hgram_inv : S⁻¹ᴴ * S⁻¹ = (S * Sᴴ)⁻¹ := by
    rw [conjTranspose_nonsing_inv, Matrix.mul_inv_rev]
  have hPD_SSh : (S * Sᴴ).PosDef := posDef_mul_conjTranspose_of_isUnit hS
  have hmin_eq : (posDef_conjTranspose_mul_of_isUnit hSinv).isHermitian.minEigenvalue =
      ((posDef_conjTranspose_mul_of_isUnit hS).isHermitian.maxEigenvalue)⁻¹ := by
    rw [IsHermitian.minEigenvalue_congr hgram_inv
          (posDef_conjTranspose_mul_of_isUnit hSinv).isHermitian hPD_SSh.inv.isHermitian,
      hPD_SSh.minEigenvalue_inv, ← maxEigenvalue_conjTranspose_mul_self_eq S]
  have hSAS_undo :
      (isHermitian_conjTranspose_mul_mul S⁻¹ hSAS).eigenvalues₀ k = hA.eigenvalues₀ k :=
    congrFun (eigenvalues₀_congr_eq hundo (isHermitian_conjTranspose_mul_mul S⁻¹ hSAS) hA) k
  rw [hmin_eq, hSAS_undo] at hlow_inv
  have hmax_pos : 0 < (posDef_conjTranspose_mul_of_isUnit hS).isHermitian.maxEigenvalue :=
    hmin_pos.trans_le
      (posDef_conjTranspose_mul_of_isUnit hS).isHermitian.minEigenvalue_le_maxEigenvalue
  exact (inv_mul_le_iff₀ hmax_pos).mp hlow_inv

/-- **Ostrowski's congruence bounds for ascending eigenvalues** via `Sᴴ * S` (`0 ≤ λ_i(A)`). -/
theorem IsHermitian.ostrowski_eigenvaluesInc_bounds_of_nonneg [Nonempty n] {A S : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hS : IsUnit S) {i : Fin (Fintype.card n)}
    (hi : 0 ≤ hA.eigenvaluesInc i) :
    (posDef_conjTranspose_mul_of_isUnit hS).isHermitian.minEigenvalue * hA.eigenvaluesInc i ≤
      (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc i ∧
    (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc i ≤
      (posDef_conjTranspose_mul_of_isUnit hS).isHermitian.maxEigenvalue * hA.eigenvaluesInc i := by
  rw [IsHermitian.eigenvaluesInc_def] at hi
  rw [IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def]
  exact ostrowski_eigenvalues₀_bounds_of_nonneg hA hS hi

/-- **Ostrowski's congruence theorem** (`0 ≤ λ_i(A)`): every nonnegative ascending eigenvalue of
`Sᴴ * A * S` lies in `[λ_min(S * Sᴴ) * λ_i(A), λ_max(S * Sᴴ) * λ_i(A)]`. -/
theorem IsHermitian.ostrowski_eigenvaluesInc_bounds [Nonempty n] {A S : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hS : IsUnit S) {i : Fin (Fintype.card n)}
    (hi : 0 ≤ hA.eigenvaluesInc i) :
    (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.minEigenvalue * hA.eigenvaluesInc i ≤
      (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc i ∧
    (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc i ≤
      (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.maxEigenvalue * hA.eigenvaluesInc i := by
  have h := hA.ostrowski_eigenvaluesInc_bounds_of_nonneg hS hi
  have hmin : (posDef_conjTranspose_mul_of_isUnit hS).isHermitian.minEigenvalue =
      (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.minEigenvalue :=
    minEigenvalue_conjTranspose_mul_self_eq S
  have hmax : (posDef_conjTranspose_mul_of_isUnit hS).isHermitian.maxEigenvalue =
      (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.maxEigenvalue :=
    maxEigenvalue_conjTranspose_mul_self_eq S
  rwa [hmin, hmax] at h

/-- **Ostrowski's congruence theorem for positive-semidefinite matrices**: for `A ≥ 0` and
invertible `S`, every ascending eigenvalue of `Sᴴ * A * S` lies in
`[λ_min(S * Sᴴ) * λ_i(A), λ_max(S * Sᴴ) * λ_i(A)]`. -/
theorem PosSemidef.ostrowski_eigenvaluesInc_bounds [Nonempty n] {A S : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hS : IsUnit S) (i : Fin (Fintype.card n)) :
    (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.minEigenvalue *
      hA.isHermitian.eigenvaluesInc i ≤
      (isHermitian_conjTranspose_mul_mul S hA.isHermitian).eigenvaluesInc i ∧
    (isHermitian_conjTranspose_mul_mul S hA.isHermitian).eigenvaluesInc i ≤
      (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.maxEigenvalue *
        hA.isHermitian.eigenvaluesInc i :=
  hA.isHermitian.ostrowski_eigenvaluesInc_bounds hS (hA.eigenvaluesInc_nonneg i)

/-- **Ostrowski's congruence theorem for nonpositive eigenvalues** (`λ_i(A) ≤ 0`): the roles of
`λ_min(S * Sᴴ)` and `λ_max(S * Sᴴ)` reverse when `λ_i(A) ≤ 0`. -/
theorem IsHermitian.ostrowski_eigenvaluesInc_bounds_of_nonpos [Nonempty n] {A S : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hS : IsUnit S) {i : Fin (Fintype.card n)}
    (hi : hA.eigenvaluesInc i ≤ 0) :
    (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.maxEigenvalue * hA.eigenvaluesInc i ≤
      (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc i ∧
    (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc i ≤
      (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.minEigenvalue * hA.eigenvaluesInc i := by
  have hneg_i : 0 ≤ hA.neg.eigenvaluesInc i.rev := by
    rw [hA.eigenvaluesInc_neg, Fin.rev_rev]; linarith
  have h := hA.neg.ostrowski_eigenvaluesInc_bounds hS hneg_i
  have hSAS_neg : Sᴴ * (-A) * S = -(Sᴴ * A * S) := by simp only [Matrix.mul_neg, Matrix.neg_mul]
  have heq : (isHermitian_conjTranspose_mul_mul S hA.neg).eigenvaluesInc i.rev =
      -(isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc i := by
    rw [congrFun ((isHermitian_conjTranspose_mul_mul S hA.neg).eigenvaluesInc_congr hSAS_neg
      (isHermitian_conjTranspose_mul_mul S hA).neg) i.rev,
      (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc_neg, Fin.rev_rev]
  rw [hA.eigenvaluesInc_neg, Fin.rev_rev, heq] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **Ostrowski's multiplicative factor theorem**: for any Hermitian matrix `A`, invertible `S`,
and eigenvalue index `i`, `(Sᴴ * A * S).eigenvaluesInc i = θ * λ_i(A)` for some scaling factor
`θ ∈ [λ_min(S * Sᴴ), λ_max(S * Sᴴ)]`. -/
theorem IsHermitian.exists_ostrowski_factor_eigenvaluesInc [Nonempty n] {A S : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hS : IsUnit S) (i : Fin (Fintype.card n)) :
    ∃ θ ∈ Set.Icc (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.minEigenvalue
        (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.maxEigenvalue,
      (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc i = θ * hA.eigenvaluesInc i := by
  set m := (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.minEigenvalue
  set M := (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.maxEigenvalue
  set lam := hA.eigenvaluesInc i
  set mu := (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc i
  rcases lt_trichotomy 0 lam with hpos | hzero | hneg
  · have hb := hA.ostrowski_eigenvaluesInc_bounds hS hpos.le
    exact ⟨mu / lam, ⟨(le_div_iff₀ hpos).mpr hb.1, (div_le_iff₀ hpos).mpr hb.2⟩,
      (div_mul_cancel₀ mu hpos.ne').symm⟩
  · have hb1 := hA.ostrowski_eigenvaluesInc_bounds hS hzero.le
    have hmu0 : mu = 0 := by
      have h1 : m * lam ≤ mu := hb1.1
      have h2 : mu ≤ M * lam := hb1.2
      rw [← hzero, mul_zero] at h1 h2; linarith
    refine ⟨m, ⟨le_rfl,
      (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.minEigenvalue_le_maxEigenvalue⟩, ?_⟩
    rw [hmu0, ← hzero, mul_zero]
  · have hb := hA.ostrowski_eigenvaluesInc_bounds_of_nonpos hS hneg.le
    exact ⟨mu / lam, ⟨(le_div_iff_of_neg hneg).mpr hb.2, (div_le_iff_of_neg hneg).mpr hb.1⟩,
      (div_mul_cancel₀ mu hneg.ne).symm⟩

/-- Real transpose specialization of Ostrowski's congruence theorem for `Sᵀ * A * S`. -/
theorem IsHermitian.ostrowski_eigenvaluesInc_transpose_bounds_of_nonneg [Nonempty n]
    {A S : Matrix n n ℝ} (hA : A.IsHermitian) (hS : IsUnit S)
    (hSAS : (Sᵀ * A * S).IsHermitian) {i : Fin (Fintype.card n)}
    (hi : 0 ≤ hA.eigenvaluesInc i) :
    (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.minEigenvalue * hA.eigenvaluesInc i ≤
      hSAS.eigenvaluesInc i ∧
    hSAS.eigenvaluesInc i ≤
      (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.maxEigenvalue * hA.eigenvaluesInc i := by
  have heq : Sᵀ * A * S = Sᴴ * A * S := by simp only [conjTranspose_eq_transpose_of_trivial]
  rw [congrFun (hSAS.eigenvaluesInc_congr heq (isHermitian_conjTranspose_mul_mul S hA)) i]
  exact hA.ostrowski_eigenvaluesInc_bounds hS hi

end OstrowskiCongruence

/-! ### Symmetrized Positive-Definite Pencils and Simultaneous Left-Eigenvector Basis -/

section SymmetrizedPencil

section RCLikePencil

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- For positive-definite `Q`, the inverse matrix square root `(CFC.sqrt Q)⁻¹` is a unit. -/
theorem PosDef.isUnit_inv_cfcSqrt {Q : Matrix n n 𝕜} (hQ : Q.PosDef) :
    IsUnit ((CFC.sqrt Q)⁻¹ : Matrix n n 𝕜) :=
  Matrix.isUnit_nonsing_inv_iff.mpr (hQ.isStrictlyPositive.isUnit_cfcSqrt Q)

/-- The inverse continuous-functional-calculus square root `(CFC.sqrt Q)⁻¹` is Hermitian. -/
theorem isHermitian_inv_cfcSqrt (Q : Matrix n n 𝕜) :
    ((CFC.sqrt Q)⁻¹ : Matrix n n 𝕜).IsHermitian := by
  change ((CFC.sqrt Q)⁻¹)ᴴ = (CFC.sqrt Q)⁻¹
  rw [Matrix.conjTranspose_nonsing_inv, ← Matrix.star_eq_conjTranspose,
    (CFC.sqrt_nonneg Q).star_eq]

/-- For positive-definite `Q`, squaring `(CFC.sqrt Q)⁻¹` recovers `Q⁻¹`. -/
theorem PosDef.inv_cfcSqrt_mul_inv_cfcSqrt {Q : Matrix n n 𝕜} (hQ : Q.PosDef) :
    (CFC.sqrt Q)⁻¹ * (CFC.sqrt Q)⁻¹ = Q⁻¹ := by
  have hdet : IsUnit (CFC.sqrt Q).det :=
    (isUnit_iff_isUnit_det (CFC.sqrt Q)).mp (hQ.isStrictlyPositive.isUnit_cfcSqrt Q)
  have hsq : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  refine (Matrix.inv_eq_left_inv ?_).symm
  calc (CFC.sqrt Q)⁻¹ * (CFC.sqrt Q)⁻¹ * Q
      = (CFC.sqrt Q)⁻¹ * ((CFC.sqrt Q)⁻¹ * CFC.sqrt Q * CFC.sqrt Q) := by
        conv_lhs => enter [2]; rw [← hsq]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul _ hdet, Matrix.one_mul, nonsing_inv_mul _ hdet]

private lemma inv_cfcSqrt_conj_self {Q : Matrix n n 𝕜} (hQ : Q.PosDef) :
    (CFC.sqrt Q)⁻¹ * Q * (CFC.sqrt Q)⁻¹ = 1 := by
  have hdet : IsUnit (CFC.sqrt Q).det :=
    (isUnit_iff_isUnit_det (CFC.sqrt Q)).mp (hQ.isStrictlyPositive.isUnit_cfcSqrt Q)
  have hsq : CFC.sqrt Q * CFC.sqrt Q = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  calc (CFC.sqrt Q)⁻¹ * Q * (CFC.sqrt Q)⁻¹
      = ((CFC.sqrt Q)⁻¹ * CFC.sqrt Q) * (CFC.sqrt Q * (CFC.sqrt Q)⁻¹) := by
        conv_lhs => enter [1, 2]; rw [← hsq]
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul _ hdet, mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Sandwiching a Hermitian matrix `P` by `(CFC.sqrt Q)⁻¹` produces a Hermitian matrix. -/
theorem isHermitian_inv_cfcSqrt_conj (Q : Matrix n n 𝕜) {P : Matrix n n 𝕜}
    (hP : P.IsHermitian) : ((CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹).IsHermitian := by
  have h := isHermitian_conjTranspose_mul_mul (CFC.sqrt Q)⁻¹ hP
  rwa [(isHermitian_inv_cfcSqrt Q).eq] at h

/-- Sandwiching a positive-semidefinite matrix `P` by `(CFC.sqrt Q)⁻¹` produces a
positive-semidefinite matrix. -/
theorem posSemidef_inv_cfcSqrt_conj (Q : Matrix n n 𝕜) {P : Matrix n n 𝕜}
    (hP : P.PosSemidef) : ((CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹).PosSemidef := by
  have h := hP.conjTranspose_mul_mul_same (CFC.sqrt Q)⁻¹
  rwa [(isHermitian_inv_cfcSqrt Q).eq] at h

/-- Sandwiching a positive-definite matrix `P` by `(CFC.sqrt Q)⁻¹` produces a positive-definite
matrix. -/
theorem PosDef.posDef_inv_cfcSqrt_conj {Q P : Matrix n n 𝕜} (hQ : Q.PosDef)
    (hP : P.PosDef) : ((CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹).PosDef := by
  have h := (Matrix.IsUnit.posDef_star_left_conjugate_iff hQ.isUnit_inv_cfcSqrt).mpr hP
  rwa [star_eq_conjTranspose, (isHermitian_inv_cfcSqrt Q).eq] at h

/-- Characteristic-polynomial identity `charpoly (Q⁻¹/² P Q⁻¹/²) = charpoly (P Q⁻¹)`. -/
theorem PosDef.charpoly_inv_cfcSqrt_conj_eq_mul_inv {Q : Matrix n n 𝕜} (hQ : Q.PosDef)
    (P : Matrix n n 𝕜) :
    ((CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹).charpoly = (P * Q⁻¹).charpoly := by
  calc ((CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹).charpoly
      = ((CFC.sqrt Q)⁻¹ * ((CFC.sqrt Q)⁻¹ * P)).charpoly :=
        charpoly_mul_comm ((CFC.sqrt Q)⁻¹ * P) (CFC.sqrt Q)⁻¹
    _ = (Q⁻¹ * P).charpoly := by rw [← Matrix.mul_assoc, hQ.inv_cfcSqrt_mul_inv_cfcSqrt]
    _ = (P * Q⁻¹).charpoly := charpoly_mul_comm Q⁻¹ P

/-- Characteristic-polynomial identity `charpoly (Q⁻¹/² P Q⁻¹/²) = charpoly (Q⁻¹ P)`. -/
theorem PosDef.charpoly_inv_cfcSqrt_conj_eq_inv_mul {Q : Matrix n n 𝕜} (hQ : Q.PosDef)
    (P : Matrix n n 𝕜) :
    ((CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹).charpoly = (Q⁻¹ * P).charpoly := by
  rw [hQ.charpoly_inv_cfcSqrt_conj_eq_mul_inv P, charpoly_mul_comm P Q⁻¹]

/-- Determinant identity `det (Q⁻¹/² P Q⁻¹/²) = det (P Q⁻¹)`. -/
theorem PosDef.det_inv_cfcSqrt_conj {Q : Matrix n n 𝕜} (hQ : Q.PosDef) (P : Matrix n n 𝕜) :
    ((CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹).det = (P * Q⁻¹).det := by
  calc ((CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹).det
      = P.det * ((CFC.sqrt Q)⁻¹ * (CFC.sqrt Q)⁻¹).det := by rw [det_mul, det_mul, det_mul]; ring
    _ = (P * Q⁻¹).det := by rw [hQ.inv_cfcSqrt_mul_inv_cfcSqrt, det_mul]

/-- **Multiplicative Ostrowski bounds for the symmetrized pencil** (`0 ≤ λ_i(P)`): every
nonnegative eigenvalue of `P` yields an eigenvalue of `(CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹`
sandwiched between `λ_i(P) / λ_max(Q)` and `λ_i(P) / λ_min(Q)`. -/
theorem PosDef.eigenvaluesInc_inv_cfcSqrt_conj_bounds_of_nonneg [Nonempty n]
    {Q P : Matrix n n 𝕜} (hQ : Q.PosDef) (hP : P.IsHermitian)
    {i : Fin (Fintype.card n)} (hi : 0 ≤ hP.eigenvaluesInc i) :
    hP.eigenvaluesInc i / hQ.isHermitian.maxEigenvalue ≤
      (isHermitian_inv_cfcSqrt_conj Q hP).eigenvaluesInc i ∧
    (isHermitian_inv_cfcSqrt_conj Q hP).eigenvaluesInc i ≤
      hP.eigenvaluesInc i / hQ.isHermitian.minEigenvalue := by
  have hb := hP.ostrowski_eigenvaluesInc_bounds hQ.isUnit_inv_cfcSqrt hi
  have hgram : (CFC.sqrt Q)⁻¹ * ((CFC.sqrt Q)⁻¹)ᴴ = Q⁻¹ := by
    rw [(isHermitian_inv_cfcSqrt Q).eq, hQ.inv_cfcSqrt_mul_inv_cfcSqrt]
  have hmin :
      (posDef_mul_conjTranspose_of_isUnit hQ.isUnit_inv_cfcSqrt).isHermitian.minEigenvalue =
        (hQ.isHermitian.maxEigenvalue)⁻¹ := by
    rw [IsHermitian.minEigenvalue_congr hgram
      (posDef_mul_conjTranspose_of_isUnit hQ.isUnit_inv_cfcSqrt).isHermitian hQ.inv.isHermitian,
      hQ.minEigenvalue_inv]
  have hmax :
      (posDef_mul_conjTranspose_of_isUnit hQ.isUnit_inv_cfcSqrt).isHermitian.maxEigenvalue =
        (hQ.isHermitian.minEigenvalue)⁻¹ := by
    rw [maxEigenvalue_congr_eq hgram
      (posDef_mul_conjTranspose_of_isUnit hQ.isUnit_inv_cfcSqrt).isHermitian hQ.inv.isHermitian,
      hQ.maxEigenvalue_inv]
  have hconj : ((CFC.sqrt Q)⁻¹)ᴴ * P * (CFC.sqrt Q)⁻¹ = (CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹ := by
    rw [(isHermitian_inv_cfcSqrt Q).eq]
  have heig : (isHermitian_conjTranspose_mul_mul (CFC.sqrt Q)⁻¹ hP).eigenvaluesInc i =
      (isHermitian_inv_cfcSqrt_conj Q hP).eigenvaluesInc i :=
    congrFun ((isHermitian_conjTranspose_mul_mul (CFC.sqrt Q)⁻¹ hP).eigenvaluesInc_congr hconj
      (isHermitian_inv_cfcSqrt_conj Q hP)) i
  rwa [hmin, hmax, heig, inv_mul_eq_div, inv_mul_eq_div] at hb

/-- Multiplicative Ostrowski eigenvalue bounds for `Q⁻¹/² P Q⁻¹/²` when `P ≥ 0` and `Q > 0`. -/
theorem PosDef.eigenvaluesInc_inv_cfcSqrt_conj_bounds_of_posSemidef [Nonempty n]
    {Q P : Matrix n n 𝕜} (hQ : Q.PosDef) (hP : P.PosSemidef) (i : Fin (Fintype.card n)) :
    hP.isHermitian.eigenvaluesInc i / hQ.isHermitian.maxEigenvalue ≤
      (posSemidef_inv_cfcSqrt_conj Q hP).isHermitian.eigenvaluesInc i ∧
    (posSemidef_inv_cfcSqrt_conj Q hP).isHermitian.eigenvaluesInc i ≤
      hP.isHermitian.eigenvaluesInc i / hQ.isHermitian.minEigenvalue :=
  hQ.eigenvaluesInc_inv_cfcSqrt_conj_bounds_of_nonneg hP.isHermitian (hP.eigenvaluesInc_nonneg i)

private lemma one_sub_inv_cfcSqrt_conj_eq {Q : Matrix n n 𝕜} (hQ : Q.PosDef) (P : Matrix n n 𝕜) :
    (1 : Matrix n n 𝕜) - (CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹ =
      (CFC.sqrt Q)⁻¹ * (Q - P) * (CFC.sqrt Q)⁻¹ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, inv_cfcSqrt_conj_self hQ]

/-- When `Q - P` is positive semidefinite, every eigenvalue of `(CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹`
is at most `1`. -/
theorem PosDef.eigenvaluesInc_inv_cfcSqrt_conj_le_one_of_posSemidef_sub
    {Q P : Matrix n n 𝕜} (hQ : Q.PosDef) (hP : P.IsHermitian) (hQP : (Q - P).PosSemidef)
    (i : Fin (Fintype.card n)) :
    (isHermitian_inv_cfcSqrt_conj Q hP).eigenvaluesInc i ≤ 1 := by
  have hsub : ((1 : Matrix n n 𝕜) - (CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹).PosSemidef := by
    rw [one_sub_inv_cfcSqrt_conj_eq hQ P]; exact posSemidef_inv_cfcSqrt_conj Q hQP
  have hle := (isHermitian_inv_cfcSqrt_conj Q hP).eigenvaluesInc_le_of_posSemidef_sub
    isHermitian_one hsub i
  rwa [IsHermitian.eigenvaluesInc_one isHermitian_one i] at hle

/-- **Loewner unit-interval sandwich**: when `P ≥ 0` and `Q - P ≥ 0` with `Q > 0`, every
eigenvalue of `(CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹` lies in `[0, 1]`. -/
theorem PosDef.eigenvaluesInc_inv_cfcSqrt_conj_mem_Icc_of_posSemidef_sub
    {Q P : Matrix n n 𝕜} (hQ : Q.PosDef) (hP : P.PosSemidef) (hQP : (Q - P).PosSemidef)
    (i : Fin (Fintype.card n)) :
    (posSemidef_inv_cfcSqrt_conj Q hP).isHermitian.eigenvaluesInc i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(posSemidef_inv_cfcSqrt_conj Q hP).eigenvaluesInc_nonneg i,
    hQ.eigenvaluesInc_inv_cfcSqrt_conj_le_one_of_posSemidef_sub hP.isHermitian hQP i⟩

/-- When `Q - P` is positive definite, every eigenvalue of `(CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹`
is strictly less than `1`. -/
theorem PosDef.eigenvaluesInc_inv_cfcSqrt_conj_lt_one_of_posDef_sub
    {Q P : Matrix n n 𝕜} (hQ : Q.PosDef) (hP : P.IsHermitian) (hQP : (Q - P).PosDef)
    (i : Fin (Fintype.card n)) :
    (isHermitian_inv_cfcSqrt_conj Q hP).eigenvaluesInc i < 1 := by
  have hsub : ((1 : Matrix n n 𝕜) - (CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹).PosDef := by
    rw [one_sub_inv_cfcSqrt_conj_eq hQ P]; exact hQ.posDef_inv_cfcSqrt_conj hQP
  have hlt := (isHermitian_inv_cfcSqrt_conj Q hP).eigenvaluesInc_lt_of_posDef_sub
    isHermitian_one hsub i
  rwa [IsHermitian.eigenvaluesInc_one isHermitian_one i] at hlt

/-- **Strict open unit-interval sandwich**: when `P > 0` and `Q - P > 0`, every eigenvalue of
`(CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹` lies strictly in `(0, 1)`. -/
theorem PosDef.eigenvaluesInc_inv_cfcSqrt_conj_mem_Ioo_of_posDef_sub
    {Q P : Matrix n n 𝕜} (hQ : Q.PosDef) (hP : P.PosDef) (hQP : (Q - P).PosDef)
    (i : Fin (Fintype.card n)) :
    (hQ.posDef_inv_cfcSqrt_conj hP).isHermitian.eigenvaluesInc i ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0 : 0 < (hQ.posDef_inv_cfcSqrt_conj hP).isHermitian.eigenvaluesInc i := by
    have hlt := isHermitian_zero.eigenvaluesInc_lt_of_posDef_sub
      (hQ.posDef_inv_cfcSqrt_conj hP).isHermitian
      (by simpa only [sub_zero] using hQ.posDef_inv_cfcSqrt_conj hP) i
    rwa [IsHermitian.eigenvaluesInc_zero isHermitian_zero i] at hlt
  exact ⟨h0, hQ.eigenvaluesInc_inv_cfcSqrt_conj_lt_one_of_posDef_sub hP.isHermitian hQP i⟩

/-- **Scale antitonicity in the positive-definite denominator**: if `0 < Q₁`, `0 < Q₂`,
`(Q₂ - Q₁).PosSemidef`, and `P.PosSemidef`, every eigenvalue of
`(CFC.sqrt Q₂)⁻¹ * P * (CFC.sqrt Q₂)⁻¹` is bounded above by that of
`(CFC.sqrt Q₁)⁻¹ * P * (CFC.sqrt Q₁)⁻¹`. -/
theorem PosDef.eigenvaluesInc_inv_cfcSqrt_conj_antitone
    {Q₁ Q₂ P : Matrix n n 𝕜} (hQ₁ : Q₁.PosDef) (hQ₂ : Q₂.PosDef) (hP : P.PosSemidef)
    (hQ₁₂ : (Q₂ - Q₁).PosSemidef) (i : Fin (Fintype.card n)) :
    (posSemidef_inv_cfcSqrt_conj Q₂ hP).isHermitian.eigenvaluesInc i ≤
      (posSemidef_inv_cfcSqrt_conj Q₁ hP).isHermitian.eigenvaluesInc i := by
  have : Nonempty n := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
  set S : Matrix n n 𝕜 := CFC.sqrt Q₁ * (CFC.sqrt Q₂)⁻¹
  have hS : IsUnit S := (hQ₁.isStrictlyPositive.isUnit_cfcSqrt Q₁).mul hQ₂.isUnit_inv_cfcSqrt
  have hS_adj : Sᴴ = (CFC.sqrt Q₂)⁻¹ * CFC.sqrt Q₁ := by
    simp only [S, conjTranspose_mul, (isHermitian_inv_cfcSqrt Q₂).eq,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q₁)).isHermitian.eq]
  have hdet₁ : IsUnit (CFC.sqrt Q₁).det :=
    (isUnit_iff_isUnit_det (CFC.sqrt Q₁)).mp (hQ₁.isStrictlyPositive.isUnit_cfcSqrt Q₁)
  have hconj : Sᴴ * ((CFC.sqrt Q₁)⁻¹ * P * (CFC.sqrt Q₁)⁻¹) * S =
      (CFC.sqrt Q₂)⁻¹ * P * (CFC.sqrt Q₂)⁻¹ := by
    rw [hS_adj]
    calc ((CFC.sqrt Q₂)⁻¹ * CFC.sqrt Q₁) * ((CFC.sqrt Q₁)⁻¹ * P * (CFC.sqrt Q₁)⁻¹) *
          (CFC.sqrt Q₁ * (CFC.sqrt Q₂)⁻¹)
        = (CFC.sqrt Q₂)⁻¹ * (CFC.sqrt Q₁ * (CFC.sqrt Q₁)⁻¹) * P *
            ((CFC.sqrt Q₁)⁻¹ * CFC.sqrt Q₁) * (CFC.sqrt Q₂)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt Q₂)⁻¹ * P * (CFC.sqrt Q₂)⁻¹ := by
          rw [mul_nonsing_inv _ hdet₁, nonsing_inv_mul _ hdet₁, Matrix.mul_one, Matrix.mul_one]
  have hgram : Sᴴ * S = (CFC.sqrt Q₂)⁻¹ * Q₁ * (CFC.sqrt Q₂)⁻¹ := by
    rw [hS_adj, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt Q₁),
      CFC.sqrt_mul_sqrt_self Q₁ hQ₁.posSemidef.nonneg, Matrix.mul_assoc]
  have hmax_le : (posDef_conjTranspose_mul_of_isUnit hS).isHermitian.maxEigenvalue ≤ 1 := by
    rw [IsHermitian.maxEigenvalue_eq_eigenvaluesInc_last,
      congrFun ((posDef_conjTranspose_mul_of_isUnit hS).isHermitian.eigenvaluesInc_congr hgram
        (isHermitian_inv_cfcSqrt_conj Q₂ hQ₁.isHermitian)) _]
    exact hQ₂.eigenvaluesInc_inv_cfcSqrt_conj_le_one_of_posSemidef_sub hQ₁.isHermitian hQ₁₂ _
  have hb :=
    ((posSemidef_inv_cfcSqrt_conj Q₁ hP).isHermitian.ostrowski_eigenvaluesInc_bounds_of_nonneg
      hS ((posSemidef_inv_cfcSqrt_conj Q₁ hP).eigenvaluesInc_nonneg i)).2
  rw [congrFun ((isHermitian_conjTranspose_mul_mul S
    (posSemidef_inv_cfcSqrt_conj Q₁ hP).isHermitian).eigenvaluesInc_congr hconj
    (posSemidef_inv_cfcSqrt_conj Q₂ hP).isHermitian) i] at hb
  exact hb.trans (mul_le_of_le_one_left
    ((posSemidef_inv_cfcSqrt_conj Q₁ hP).eigenvaluesInc_nonneg i) hmax_le)

end RCLikePencil

section RealPencil

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma range_eigenvalues_eq_range_eigenvaluesInc {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    Set.range hM.eigenvalues = Set.range hM.eigenvaluesInc := by
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  ext r; simp only [Set.mem_range]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨(e.symm j).rev, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨e i.rev, ?_⟩⟩
  · rw [hM.eigenvaluesInc_def, Fin.rev_rev, ← hM.eigenvalues_apply_equivOfCardEq,
      e.apply_symm_apply, hj]
  · rw [hM.eigenvalues_apply_equivOfCardEq, ← hM.eigenvaluesInc_def, hi]

/-- The real spectrum of `P * Q⁻¹` (for real symmetric `P` and positive-definite `Q`) coincides
with the range of `eigenvaluesInc` of `(CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹`. -/
theorem PosDef.spectrum_mul_inv_eq_range_eigenvaluesInc {Q P : Matrix n n ℝ}
    (hQ : Q.PosDef) (hP : P.IsHermitian) :
    spectrum ℝ (P * Q⁻¹) = Set.range (isHermitian_inv_cfcSqrt_conj Q hP).eigenvaluesInc := by
  have hspec : spectrum ℝ (P * Q⁻¹) = spectrum ℝ ((CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹) := by
    ext r; rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly,
      hQ.charpoly_inv_cfcSqrt_conj_eq_mul_inv P]
  rw [hspec, (isHermitian_inv_cfcSqrt_conj Q hP).spectrum_real_eq_range_eigenvalues,
    range_eigenvalues_eq_range_eigenvaluesInc]

/-- The real spectrum of `Q⁻¹ * P` coincides with the range of `eigenvaluesInc` of
`(CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹`. -/
theorem PosDef.spectrum_inv_mul_eq_range_eigenvaluesInc {Q P : Matrix n n ℝ}
    (hQ : Q.PosDef) (hP : P.IsHermitian) :
    spectrum ℝ (Q⁻¹ * P) = Set.range (isHermitian_inv_cfcSqrt_conj Q hP).eigenvaluesInc := by
  have hspec : spectrum ℝ (Q⁻¹ * P) = spectrum ℝ ((CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹) := by
    ext r; rw [mem_spectrum_iff_isRoot_charpoly, mem_spectrum_iff_isRoot_charpoly,
      hQ.charpoly_inv_cfcSqrt_conj_eq_inv_mul P]
  rw [hspec, (isHermitian_inv_cfcSqrt_conj Q hP).spectrum_real_eq_range_eigenvalues,
    range_eigenvalues_eq_range_eigenvaluesInc]

/-- **Simultaneous `Q`-orthonormal congruence and left-eigenvector diagonalization of `P * Q⁻¹`**:
for real positive-definite `Q` and real symmetric `P`, there exists
`V : Matrix (Fin (Fintype.card n)) n ℝ` ordered by `λ = eigenvaluesInc` of
`(CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹` such that `V * Q * Vᵀ = 1`, `V * P * Vᵀ = diagonal λ`,
`Vᵀ * V = Q⁻¹`, `V * (P * Q⁻¹) = diagonal λ * V`, and `P * Vᵀ = Q * Vᵀ * diagonal λ`. -/
theorem PosDef.exists_left_eigenvector_basis_mul_inv {Q P : Matrix n n ℝ}
    (hQ : Q.PosDef) (hP : P.IsHermitian) :
    ∃ V : Matrix (Fin (Fintype.card n)) n ℝ,
      V * Q * Vᵀ = 1 ∧ V * P * Vᵀ = diagonal (isHermitian_inv_cfcSqrt_conj Q hP).eigenvaluesInc ∧
      Vᵀ * V = Q⁻¹ ∧
      V * (P * Q⁻¹) = diagonal (isHermitian_inv_cfcSqrt_conj Q hP).eigenvaluesInc * V ∧
      P * Vᵀ = Q * Vᵀ * diagonal (isHermitian_inv_cfcSqrt_conj Q hP).eigenvaluesInc := by
  set M := (CFC.sqrt Q)⁻¹ * P * (CFC.sqrt Q)⁻¹
  have hM : M.IsHermitian := isHermitian_inv_cfcSqrt_conj Q hP
  set U : Matrix n n ℝ := (hM.eigenvectorUnitary : Matrix n n ℝ)
  have hUtU : Uᵀ * U = 1 := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hdiag : Uᵀ * M * U = diagonal hM.eigenvalues := by
    simpa only [Unitary.conjStarAlgAut_star_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hM.conjStarAlgAut_star_eigenvectorUnitary
  let e : Fin (Fintype.card n) ≃ n := (Equiv.ofBijective Fin.rev Fin.rev_bijective).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
  have heig_e : hM.eigenvalues ∘ e = hM.eigenvaluesInc := by
    funext i; change hM.eigenvalues (Fintype.equivOfCardEq _ i.rev) = hM.eigenvaluesInc i
    rw [hM.eigenvalues_apply_equivOfCardEq, IsHermitian.eigenvaluesInc_def]
  set W : Matrix (Fin (Fintype.card n)) n ℝ := Uᵀ.submatrix e (Equiv.refl n)
  have hWt : Wᵀ = U.submatrix (Equiv.refl n) e := by ext j i; rfl
  have hWWt : W * Wᵀ = 1 := by
    rw [hWt, submatrix_mul_equiv Uᵀ U e (Equiv.refl n) e, hUtU, submatrix_one_equiv]
  have hWtW : Wᵀ * W = 1 := by
    rw [hWt, submatrix_mul_equiv U Uᵀ (Equiv.refl n) e (Equiv.refl n), hUUt]; rfl
  have hWMWt : W * M * Wᵀ = diagonal hM.eigenvaluesInc := by
    have h1 : W * M = (Uᵀ * M).submatrix e (Equiv.refl n) :=
      submatrix_mul_equiv Uᵀ M e (Equiv.refl n) (Equiv.refl n)
    rw [hWt, h1, submatrix_mul_equiv (Uᵀ * M) U e (Equiv.refl n) e, hdiag,
      submatrix_diagonal_equiv, heig_e]
  set Sinv : Matrix n n ℝ := (CFC.sqrt Q)⁻¹
  have hSinv_t : Sinvᵀ = Sinv := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (isHermitian_inv_cfcSqrt Q).eq
  have hVt : (W * Sinv)ᵀ = Sinv * Wᵀ := by rw [transpose_mul, hSinv_t]
  have hleft : (W * Sinv) * (P * Q⁻¹) = diagonal hM.eigenvaluesInc * (W * Sinv) := by
    calc (W * Sinv) * (P * Q⁻¹)
        = W * M * (Wᵀ * W) * Sinv := by
          rw [← hQ.inv_cfcSqrt_mul_inv_cfcSqrt, hWtW, Matrix.mul_one]
          simp only [M, Sinv, Matrix.mul_assoc]
      _ = diagonal hM.eigenvaluesInc * (W * Sinv) := by simp only [← Matrix.mul_assoc, hWMWt]
  refine ⟨W * Sinv, ?_, ?_, ?_, hleft, ?_⟩
  · calc W * Sinv * Q * (W * Sinv)ᵀ = W * (Sinv * Q * Sinv) * Wᵀ := by
          rw [hVt]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [inv_cfcSqrt_conj_self hQ, Matrix.mul_one, hWWt]
  · calc W * Sinv * P * (W * Sinv)ᵀ = W * (Sinv * P * Sinv) * Wᵀ := by
          rw [hVt]; simp only [Matrix.mul_assoc]
      _ = diagonal hM.eigenvaluesInc := hWMWt
  · calc (W * Sinv)ᵀ * (W * Sinv) = Sinv * (Wᵀ * W) * Sinv := by
          rw [hVt]; simp only [Matrix.mul_assoc]
      _ = Q⁻¹ := by rw [hWtW, Matrix.mul_one, hQ.inv_cfcSqrt_mul_inv_cfcSqrt]
  · have hP_t : Pᵀ = P := by simpa only [conjTranspose_eq_transpose_of_trivial] using hP.eq
    have hQinv_t : (Q⁻¹)ᵀ = Q⁻¹ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using hQ.inv.isHermitian.eq
    have htr : Q⁻¹ * P * (W * Sinv)ᵀ = (W * Sinv)ᵀ * diagonal hM.eigenvaluesInc := by
      calc Q⁻¹ * P * (W * Sinv)ᵀ = ((W * Sinv) * (P * Q⁻¹))ᵀ := by
            simp only [transpose_mul, hP_t, hQinv_t, Matrix.mul_assoc]
        _ = (W * Sinv)ᵀ * diagonal hM.eigenvaluesInc := by
            rw [hleft, transpose_mul, diagonal_transpose]
    have hQdet : IsUnit Q.det := (isUnit_iff_isUnit_det Q).mp hQ.isUnit
    calc P * (W * Sinv)ᵀ = (Q * Q⁻¹) * P * (W * Sinv)ᵀ := by
          rw [mul_nonsing_inv _ hQdet, Matrix.one_mul]
      _ = Q * (W * Sinv)ᵀ * diagonal hM.eigenvaluesInc := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q⁻¹, htr]

end RealPencil
end SymmetrizedPencil

/-! ### Two-Dimensional Non-Vacuity, Strict Separation, and Sharpness Witnesses -/

section Witnesses

private lemma fin_two_eigenvalues_of_trace_det {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian)
    {t d r : ℝ} (ht : M.trace = t) (hd : M.det = d) (hr : 0 ≤ r) (hdisc : t ^ 2 - 4 * d = r ^ 2) :
    hM.minEigenvalue = (t - r) / 2 ∧ hM.maxEigenvalue = (t + r) / 2 :=
  ⟨by rw [hM.minEigenvalue_fin_two]; simp only [RCLike.re_to_real, ht, hd, hdisc, Real.sqrt_sq hr],
   by rw [hM.maxEigenvalue_fin_two]; simp only [RCLike.re_to_real, ht, hd, hdisc, Real.sqrt_sq hr]⟩

private lemma eigenvaluesInc_fin_two_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : M.IsHermitian) :
    hM.eigenvaluesInc 0 = hM.minEigenvalue ∧ hM.eigenvaluesInc 1 = hM.maxEigenvalue := by
  refine ⟨hM.minEigenvalue_def.symm, ?_⟩
  rw [hM.maxEigenvalue_eq_eigenvaluesInc_last]
  exact congrArg hM.eigenvaluesInc (Fin.ext (by decide))

/-- **Strict interior separation in Ostrowski's congruence theorem on `Fin 2`**: for non-commuting
`A = [[5, 2], [2, 5]]` (eigenvalues `3, 7`) and `S = diag(1, 2)` (`λ_min = 1`, `λ_max = 4`),
`Sᵀ * A * S = [[5, 4], [4, 20]]` has exact eigenvalues `4` and `21`, satisfying strict two-sided
Ostrowski bounds `3 < 4 < 12` and `7 < 21 < 28`. -/
theorem ostrowski_strict_separation_fin_two :
    ∃ (A S : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian) (hS : IsUnit S),
      A * S ≠ S * A ∧ hA.eigenvaluesInc 0 = 3 ∧ hA.eigenvaluesInc 1 = 7 ∧
      (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc 0 = 4 ∧
      (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc 1 = 21 ∧
      (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.minEigenvalue * hA.eigenvaluesInc 0 <
        (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc 0 ∧
      (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc 0 <
        (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.maxEigenvalue * hA.eigenvaluesInc 0 ∧
      (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.minEigenvalue * hA.eigenvaluesInc 1 <
        (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc 1 ∧
      (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc 1 <
        (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.maxEigenvalue *
          hA.eigenvaluesInc 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 5 else 2
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  have hA : A.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hSdet : S.det = 2 := by simp [S]
  have hS : IsUnit S := (isUnit_iff_isUnit_det S).mpr (by rw [hSdet]; norm_num)
  have hAS_ne : A * S ≠ S * A := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; simp [A, S, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hAdet : A.det = 21 := by simp [A, det_fin_two]; norm_num
  have hAeig := fin_two_eigenvalues_of_trace_det hA (t := 10) (d := 21) (r := 4)
    (by simp [A, trace]; norm_num) hAdet (by norm_num) (by norm_num)
  have hSAS := isHermitian_conjTranspose_mul_mul S hA
  have hBeig := fin_two_eigenvalues_of_trace_det hSAS (t := 25) (d := 84) (r := 17)
    (by simp [A, S, trace, Fin.sum_univ_two]; norm_num)
    (by rw [det_mul, det_mul, det_conjTranspose, star_trivial, hSdet, hAdet]; norm_num)
    (by norm_num) (by norm_num)
  have hSSeig := fin_two_eigenvalues_of_trace_det
    (posDef_mul_conjTranspose_of_isUnit hS).isHermitian (t := 5) (d := 4) (r := 3)
    (by simp [S, trace, Fin.sum_univ_two]; norm_num)
    (by rw [det_mul, det_conjTranspose, star_trivial, hSdet]; norm_num) (by norm_num) (by norm_num)
  have hA0 : hA.eigenvaluesInc 0 = 3 := by rw [(eigenvaluesInc_fin_two_eq hA).1, hAeig.1]; norm_num
  have hA1 : hA.eigenvaluesInc 1 = 7 := by rw [(eigenvaluesInc_fin_two_eq hA).2, hAeig.2]; norm_num
  have hB0 : hSAS.eigenvaluesInc 0 = 4 := by
    rw [(eigenvaluesInc_fin_two_eq hSAS).1, hBeig.1]; norm_num
  have hB1 : hSAS.eigenvaluesInc 1 = 21 := by
    rw [(eigenvaluesInc_fin_two_eq hSAS).2, hBeig.2]; norm_num
  refine ⟨A, S, hA, hS, hAS_ne, hA0, hA1, hB0, hB1, ?_, ?_, ?_, ?_⟩
  · rw [hSSeig.1, hA0, hB0]; norm_num
  · rw [hSSeig.2, hA0, hB0]; norm_num
  · rw [hSSeig.1, hA1, hB1]; norm_num
  · rw [hSSeig.2, hA1, hB1]; norm_num

/-- **Sign-reversal sharpness witness on `Fin 2`**: for indefinite `A = diag(-2, 3)` and
`S = diag(2, 1)`, `λ_0(A) = -2 < 0` transforms to `λ_0(Sᵀ * A * S) = -8 < -2 = λ_min * λ_0(A)`,
demonstrating that `0 ≤ λ_i(A)` is essential and that `λ_max * λ_0(A) = -8` is attained. -/
theorem ostrowski_indefinite_sign_reversal_fin_two :
    ∃ (A S : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.IsHermitian) (hS : IsUnit S),
      hA.eigenvaluesInc 0 = -2 ∧ (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc 0 = -8 ∧
      (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc 0 <
        (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.minEigenvalue * hA.eigenvaluesInc 0 ∧
      (isHermitian_conjTranspose_mul_mul S hA).eigenvaluesInc 0 =
        (posDef_mul_conjTranspose_of_isUnit hS).isHermitian.maxEigenvalue *
          hA.eigenvaluesInc 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-2, 3]
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1]
  have hA : A.IsHermitian := isHermitian_diagonal ![-2, 3]
  have hSdet : S.det = 2 := by simp [S]
  have hS : IsUnit S := (isUnit_iff_isUnit_det S).mpr (by rw [hSdet]; norm_num)
  have hAdet : A.det = -6 := by simp [A]; norm_num
  have hAeig := fin_two_eigenvalues_of_trace_det hA (t := 1) (d := -6) (r := 5)
    (by simp [A, trace, Fin.sum_univ_two]; norm_num) hAdet (by norm_num) (by norm_num)
  have hSAS := isHermitian_conjTranspose_mul_mul S hA
  have hBeig := fin_two_eigenvalues_of_trace_det hSAS (t := -5) (d := -24) (r := 11)
    (by simp [A, S, trace, Fin.sum_univ_two]; norm_num)
    (by rw [det_mul, det_mul, det_conjTranspose, star_trivial, hSdet, hAdet]; norm_num)
    (by norm_num) (by norm_num)
  have hSSeig := fin_two_eigenvalues_of_trace_det
    (posDef_mul_conjTranspose_of_isUnit hS).isHermitian (t := 5) (d := 4) (r := 3)
    (by simp [S, trace, Fin.sum_univ_two]; norm_num)
    (by rw [det_mul, det_conjTranspose, star_trivial, hSdet]; norm_num) (by norm_num) (by norm_num)
  have hA0 : hA.eigenvaluesInc 0 = -2 := by
    rw [(eigenvaluesInc_fin_two_eq hA).1, hAeig.1]; norm_num
  have hB0 : hSAS.eigenvaluesInc 0 = -8 := by
    rw [(eigenvaluesInc_fin_two_eq hSAS).1, hBeig.1]; norm_num
  refine ⟨A, S, hA, hS, hA0, hB0, ?_, ?_⟩
  · rw [hB0, hSSeig.1, hA0]; norm_num
  · rw [hB0, hSSeig.2, hA0]; norm_num

/-- **Non-symmetric `2 × 2` pencil witness**: for `P = [[2, 1], [1, 2]] > 0` and
`Q = diag(4, 8) > 0` with `Q - P > 0`, the product `P * Q⁻¹` is non-symmetric
(`¬ (P * Q⁻¹).IsHermitian`), yet its real spectrum lies strictly inside `(0, 1)` and it admits a
`Q`-orthonormal left-eigenvector basis matrix `V` simultaneously diagonalizing `P` and `Q`. -/
theorem exists_nonsymm_pencil_left_eigenvector_fin_two :
    ∃ (P Q : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.PosDef) (hQ : Q.PosDef),
      (Q - P).PosDef ∧ ¬ (P * Q⁻¹).IsHermitian ∧ spectrum ℝ (P * Q⁻¹) ⊆ Set.Ioo (0 : ℝ) 1 ∧
      ∃ V : Matrix (Fin (Fintype.card (Fin 2))) (Fin 2) ℝ,
        V * Q * Vᵀ = (1 : Matrix (Fin (Fintype.card (Fin 2))) (Fin (Fintype.card (Fin 2))) ℝ) ∧
        V * P * Vᵀ = diagonal (hQ.posDef_inv_cfcSqrt_conj hP).isHermitian.eigenvaluesInc ∧
        Vᵀ * V = Q⁻¹ ∧
        V * (P * Q⁻¹) =
          diagonal (hQ.posDef_inv_cfcSqrt_conj hP).isHermitian.eigenvaluesInc * V := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 8]
  have hPh : P.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hQh : Q.IsHermitian := isHermitian_diagonal ![4, 8]
  have hP : P.PosDef := hPh.posDef_fin_two_iff_trace_pos_and_det_pos.mpr
    ⟨by simp [P, trace], by simp [P, det_fin_two]; norm_num⟩
  have hQ : Q.PosDef := hQh.posDef_fin_two_iff_trace_pos_and_det_pos.mpr
    ⟨by simp [Q, trace, Fin.sum_univ_two]; norm_num, by simp [Q]⟩
  have hQP : (Q - P).PosDef := (hQh.sub hPh).posDef_fin_two_iff_trace_pos_and_det_pos.mpr
    ⟨by simp [P, Q, trace, Fin.sum_univ_two]; norm_num, by simp [P, Q, det_fin_two]; norm_num⟩
  have hnonsymm : ¬ (P * Q⁻¹).IsHermitian := fun hH ↦ by
    have h01 := congrFun (congrFun hH.eq 0) 1
    have hQinv : Q⁻¹ = diagonal ![(4 : ℝ)⁻¹, (8 : ℝ)⁻¹] := by
      apply Matrix.inv_eq_left_inv; ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
    rw [hQinv] at h01; simp [P, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hspec : spectrum ℝ (P * Q⁻¹) ⊆ Set.Ioo (0 : ℝ) 1 := by
    rw [hQ.spectrum_mul_inv_eq_range_eigenvaluesInc hP.isHermitian]
    rintro _ ⟨i, rfl⟩; exact hQ.eigenvaluesInc_inv_cfcSqrt_conj_mem_Ioo_of_posDef_sub hP hQP i
  obtain ⟨V, hVQ, hVP, hVtV, hVleft, _⟩ := hQ.exists_left_eigenvector_basis_mul_inv hP.isHermitian
  exact ⟨P, Q, hP, hQ, hQP, hnonsymm, hspec, V, hVQ, hVP, hVtV, hVleft⟩

end Witnesses

end Matrix
