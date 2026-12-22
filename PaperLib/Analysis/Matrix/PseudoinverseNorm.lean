/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import PaperLib.Analysis.Matrix.PrincipalPivot.Basic
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.IterativeRefinement.LeastSquaresPerturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import PaperLib.NumericalAnalysis.PseudoinverseConditioning

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Singular Values, Spectral Norms, Orthogonal Powers, and Perturbation Bounds for `Matrix.pinv`

Euclidean spectral theory of the Moore–Penrose pseudoinverse `Matrix.pinv` over `[RCLike 𝕜]`
(`ℝ` and `ℂ`), together with unitary/orthogonal power invariance and Wedin's perturbation bounds
(building on `Matrix.toEuclideanLin_pinv`, `Matrix.l2_opNorm_pinv`, `Matrix.pinv_smul`, and
`PaperLib.Matrix.l2_opNorm_pinv_eq_inv_minSingularValue_of_mulVec_injective`):

1. **Singular values of `LinearMap.moorePenroseInverse` and bridge to `Matrix.pinv`**:
   exact reciprocal spectrum `σ_k(T⁺) = σ_{r-1-k}(T)⁻¹` for `k < r` (`0` for `k ≥ r`),
   operator norm `‖T⁺‖ = (T.smallestNonzeroSingularValue)⁻¹`, Euclidean map identification
   `A.pinv.toEuclideanLin = A.toEuclideanLin.moorePenroseInverse`, projection actions, and
   `σ_k(A.pinv) = σ_{rank A - 1 - k}(A)⁻¹`.
2. **Spectral norm of `Matrix.pinv`, full-rank formulas, and vector bounds**:
   unconditional `‖A.pinv‖ = (A.minPosSingularValue)⁻¹`, duality
   `A.pinv.minPosSingularValue = ‖A‖⁻¹` and `Aᴴ.minPosSingularValue = A.minPosSingularValue`,
   full-column/full-row-rank formulas (`‖A.pinv‖ = (Aᴴ.minSingularValue)⁻¹`), Gram norms
   `‖(Aᴴ * A).pinv‖`, vector bounds `‖A.pinv *ᵥ y‖₂ ≤ ‖y‖₂ / A.minPosSingularValue`, unit-sphere
   attainment, variational `sInf` formula, scaling `(c • A).pinv = c⁻¹ • A.pinv`, and
   `1 ≤ ‖A‖ * ‖A.pinv‖`.
3. **Unitary and orthogonal invariance and powers**:
   `(U * A * V).pinv = Vᴴ * A.pinv * Uᴴ`, invariance of `minPosSingularValue` and `‖A.pinv‖`,
   isometric action `‖(Q ^ k).toEuclideanLin x‖ = ‖x‖`, and `‖Q ^ k‖ = 1` for unitary and real
   orthogonal matrix powers.
4. **Orthogonal projector bounds and Wedin's pseudoinverse perturbation bound**:
   `‖P‖ ≤ 1` for Hermitian idempotents, Wedin's three-term identity for `B.pinv - A.pinv`, the
   spectral perturbation bound `‖B.pinv - A.pinv‖`, Weyl constant-rank stability, and continuity
   of `Matrix.pinv` on constant-rank strata `{A | A.rank = r}`.
5. **Concrete `Fin 2` and `Fin 2 × Fin 3` witnesses**:
   full-row-rank `2 × 3` separation (`minSingularValue = 0 < 1 = minPosSingularValue`), rank-1
   singular condition `1`, rank-jump blowup `|ε|⁻¹`, and `2 × 2` orthogonal rotation powers.

## Main declarations

- `LinearMap.singularValues_moorePenroseInverse`,
  `ContinuousLinearMap.opNorm_toLinearMap_moorePenroseInverse`,
  `Matrix.isMoorePenroseInverse_toEuclideanLin_pinv`,
  `Matrix.singularValues_pinv`, `Matrix.minPosSingularValue_eq_smallestNonzeroSingularValue`,
  `Matrix.minPosSingularValue_conjTranspose`.
- `Matrix.pinv_mul_self_eq_one_of_rank_eq_card`,
  `Matrix.self_mul_pinv_eq_one_of_rank_eq_card`, `Matrix.pinv_mulVec_mulVec_of_mulVec_injective`,
  `Matrix.mulVec_pinv_mulVec_of_vecMul_injective`,
  `Matrix.minPosSingularValue_eq_minSingularValue_conjTranspose_of_vecMul_injective`,
  `Matrix.minPosSingularValue_eq_minSingularValue_transpose_of_rank_eq_card`,
  `Matrix.minPosSingularValue_pos_of_rank_eq_card`.
- `Matrix.minPosSingularValue_pinv`,
  `Matrix.l2_opNorm_pinv_eq_inv_minSingularValue_conjTranspose_of_vecMul_injective`,
  `Matrix.l2_opNorm_pinv_eq_inv_minSingularValue_transpose_of_rank_eq_card`,
  `Matrix.l2_opNorm_pinv_conjTranspose_mul_self`, `Matrix.l2_opNorm_pinv_mul_conjTranspose_self`,
  `Matrix.norm_pinv_toEuclideanLin_le_inv_minPosSingularValue_mul`,
  `Matrix.norm_toLp_pinv_mulVec_le_div`,
  `Matrix.norm_toLp_pinv_mulVec_le_div_of_rank_eq_card`,
  `Matrix.exists_unit_norm_pinv_toEuclideanLin_eq`, `Matrix.minPosSingularValue_eq_sInf`,
  `Matrix.minPosSingularValue_smul`, `Matrix.l2_opNorm_pinv_smul`,
  `Matrix.one_le_l2_opNorm_mul_l2_opNorm_pinv`.
- `Matrix.pinv_unitary_mul`, `Matrix.pinv_mul_unitary`, `Matrix.pinv_unitary_mul_unitary`,
  `Matrix.pinv_orthogonal_mul`, `Matrix.pinv_mul_orthogonal`,
  `Matrix.minPosSingularValue_unitary_mul`, `Matrix.minPosSingularValue_mul_unitary`,
  `Matrix.norm_toEuclideanLin_of_mem_unitaryGroup`,
  `Matrix.norm_toEuclideanLin_pow_of_mem_unitaryGroup`,
  `Matrix.l2_opNorm_pow_eq_one_of_mem_unitaryGroup`,
  `Matrix.norm_toEuclideanLin_of_mem_orthogonalGroup`,
  `Matrix.norm_toEuclideanLin_pow_of_mem_orthogonalGroup`,
  `Matrix.l2_opNorm_pow_eq_one_of_mem_orthogonalGroup`.
- `Matrix.l2_opNorm_le_one_of_isHermitian_of_mul_self`, `Matrix.l2_opNorm_mul_pinv_le_one`,
  `Matrix.l2_opNorm_pinv_mul_le_one`, `Matrix.l2_opNorm_one_sub_mul_pinv_le_one`,
  `Matrix.l2_opNorm_one_sub_pinv_mul_le_one`, `Matrix.pinv_sub_pinv_eq`,
  `Matrix.l2_opNorm_pinv_sub_pinv_le`, `Matrix.rank_le_of_l2_opNorm_sub_lt_minPosSingularValue`,
  `Matrix.sub_le_minPosSingularValue_of_rank_le_of_l2_opNorm_sub_lt`,
  `Matrix.l2_opNorm_pinv_sub_pinv_le_of_rank_le_of_l2_opNorm_sub_lt`,
  `Matrix.continuousOn_pinv_rank_eq`.
- `Matrix.pinv_fin_two_by_three_witness`, `Matrix.pinv_rank_one_fin_two_witness`,
  `Matrix.pinv_discontinuity_fin_two_witness`, `Matrix.orthogonal_rotation_pow_witness_fin_two`.

## References

* Debasish Chatterjee, Peter Hokayem, Federico Ramponi, John Lygeros, *On mean-square
  boundedness of stochastic linear systems with quantized observations*, arXiv:1103.4959 (2011)
  (source licensed under CC BY 3.0).
-/

@[expose] public section

open Module
open scoped InnerProductSpace ComplexOrder

/-! ### 1. Singular Values of `LinearMap.moorePenroseInverse` and Euclidean Bridge -/

namespace LinearMap

section MoorePenroseSingularValues

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

private def revPrefixEquiv (n r : ℕ) (hr : r ≤ n) : Fin n ≃ Fin n where
  toFun j := if hj : (j : ℕ) < r then ⟨r - 1 - j, by omega⟩ else j
  invFun j := if hj : (j : ℕ) < r then ⟨r - 1 - j, by omega⟩ else j
  left_inv j := by
    by_cases hj : (j : ℕ) < r
    · simp only [hj, ↓reduceDIte]
      have hlt : r - 1 - (j : ℕ) < r := by omega
      simp only [hlt, ↓reduceDIte]
      ext
      dsimp
      omega
    · simp only [hj, ↓reduceDIte]
  right_inv j := by
    by_cases hj : (j : ℕ) < r
    · simp only [hj, ↓reduceDIte]
      have hlt : r - 1 - (j : ℕ) < r := by omega
      simp only [hlt, ↓reduceDIte]
      ext
      dsimp
      omega
    · simp only [hj, ↓reduceDIte]

private lemma revPrefixEquiv_apply_lt {n r : ℕ} (hr : r ≤ n) {j : Fin n} (hj : (j : ℕ) < r) :
    (revPrefixEquiv n r hr j : ℕ) = r - 1 - j := by
  simp [revPrefixEquiv, hj]

private lemma revPrefixEquiv_apply_ge {n r : ℕ} (hr : r ≤ n) {j : Fin n} (hj : r ≤ (j : ℕ)) :
    revPrefixEquiv n r hr j = j := by
  simp [revPrefixEquiv, not_lt.mpr hj]

private lemma moorePenroseInverse_leftSingularVector (T : E →ₗ[𝕜] F)
    {i₀ : Fin (finrank 𝕜 E)} (hi₀ : (i₀ : ℕ) < finrank 𝕜 (LinearMap.range T)) :
    T.moorePenroseInverse (T.leftSingularVector i₀) =
      ((T.singularValues i₀ : ℝ) : 𝕜)⁻¹ • T.rightSingularBasis i₀ := by
  have hσ₀ : T.singularValues i₀ ≠ 0 :=
    (T.singularValues_pos_iff_lt_finrank_range.mpr hi₀).ne'
  have hσ₀K : ((T.singularValues i₀ : ℝ) : 𝕜) ≠ 0 := by simpa using hσ₀
  rw [T.moorePenroseInverse_apply]
  refine (Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)).trans
    ?_
  · rw [T.apply_rightSingularBasis i, inner_smul_left, T.inner_leftSingularVector]
    simp [hi]
  · rw [T.apply_rightSingularBasis i₀, inner_smul_left, T.inner_leftSingularVector]
    simp only [↓reduceIte, and_true, ne_eq, hσ₀, not_false_eq_true, RCLike.conj_ofReal, mul_one,
      smul_smul, sq]
    congr 1
    push_cast
    field_simp [hσ₀K]

/-- The singular values of `T.moorePenroseInverse : F →ₗ[𝕜] E` are the nonzero singular values of
`T` inverted and reversed on `0 ≤ k < rank T`, padded by `0` for `k ≥ rank T`. -/
theorem singularValues_moorePenroseInverse (T : E →ₗ[𝕜] F) (k : ℕ) :
    T.moorePenroseInverse.singularValues k =
      if k < finrank 𝕜 (LinearMap.range T) then
        (T.singularValues (finrank 𝕜 (LinearMap.range T) - 1 - k))⁻¹
      else 0 := by
  set r : ℕ := finrank 𝕜 (LinearMap.range T)
  have hrE : r ≤ finrank 𝕜 E := T.finrank_range_le
  have hrF : r ≤ finrank 𝕜 F := Submodule.finrank_le (LinearMap.range T)
  obtain ⟨w, hw⟩ := T.exists_orthonormalBasis_apply_eq_leftSingularVector
  let π := revPrefixEquiv (finrank 𝕜 F) r hrF
  let w' : OrthonormalBasis (Fin (finrank 𝕜 F)) 𝕜 F := w.reindex π.symm
  have hw'_apply : ∀ j, w' j = w (π j) := fun j ↦ by
    simp [w', OrthonormalBasis.reindex_apply]
  have hmp_lt : ∀ {j : Fin (finrank 𝕜 F)} (hj : (j : ℕ) < r),
      T.moorePenroseInverse (w' j) =
        ((T.singularValues (r - 1 - j) : ℝ) : 𝕜)⁻¹ •
          T.rightSingularBasis ⟨r - 1 - j, by omega⟩ := by
    intro j hj
    let i₀ : Fin (finrank 𝕜 E) := ⟨r - 1 - j, by omega⟩
    have hi₀_lt : (i₀ : ℕ) < r := by simp [i₀]; omega
    have hσ₀ : T.singularValues i₀ ≠ 0 :=
      (T.singularValues_pos_iff_lt_finrank_range.mpr hi₀_lt).ne'
    have hπj : (i₀ : ℕ) = (π j : ℕ) := by
      simp [i₀, π, revPrefixEquiv_apply_lt hrF hj]
    have hw_eq : w' j = T.leftSingularVector i₀ := by
      rw [hw'_apply]
      exact hw i₀ (π j) hπj hσ₀
    rw [hw_eq, moorePenroseInverse_leftSingularVector T hi₀_lt]
  have hmp_ge : ∀ {j : Fin (finrank 𝕜 F)}, r ≤ (j : ℕ) →
      T.moorePenroseInverse (w' j) = 0 := by
    intro j hj
    rw [hw'_apply, revPrefixEquiv_apply_ge hrF hj, T.moorePenroseInverse_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : (i : ℕ) < r
    · have hσ : T.singularValues i ≠ 0 :=
        (T.singularValues_pos_iff_lt_finrank_range.mpr hi).ne'
      let i' : Fin (finrank 𝕜 F) := ⟨i, by omega⟩
      have hwi : T.leftSingularVector i = w i' := (hw i i' rfl hσ).symm
      have hne : i' ≠ j := fun h ↦ by
        have : (i' : ℕ) = (j : ℕ) := congrArg Fin.val h
        simp only [i'] at this
        omega
      rw [T.apply_rightSingularBasis i, hwi, inner_smul_left,
        (w.orthonormal.inner_eq_zero hne), mul_zero, zero_smul, smul_zero]
    · have hσ : T.singularValues i = 0 :=
        T.singularValues_eq_zero_iff_le_finrank_range.mpr (not_lt.mp hi)
      simp [hσ]
  let μ : Fin (finrank 𝕜 F) → ℝ := fun j ↦
    if (j : ℕ) < r then (T.singularValues (r - 1 - j))⁻¹ ^ 2 else 0
  have hμ_anti : Antitone μ := by
    intro a b hab
    have hab' : (a : ℕ) ≤ (b : ℕ) := hab
    by_cases hb : (b : ℕ) < r
    · have ha : (a : ℕ) < r := lt_of_le_of_lt hab' hb
      simp only [μ, ha, hb, ↓reduceIte]
      have hpos : 0 < T.singularValues (r - 1 - a) :=
        T.singularValues_pos_iff_lt_finrank_range.mpr (by omega)
      have hle : T.singularValues (r - 1 - a) ≤ T.singularValues (r - 1 - b) :=
        T.singularValues_antitone (by omega)
      have hinv : (T.singularValues (r - 1 - b))⁻¹ ≤ (T.singularValues (r - 1 - a))⁻¹ :=
        inv_anti₀ hpos hle
      exact pow_le_pow_left₀ (inv_nonneg.mpr (T.singularValues_nonneg _)) hinv 2
    · simp only [μ, hb, ↓reduceIte]
      split_ifs <;> positivity
  have he : ∀ j : Fin (finrank 𝕜 F),
      (LinearMap.adjoint T.moorePenroseInverse ∘ₗ T.moorePenroseInverse) (w' j) =
        (μ j : 𝕜) • w' j := by
    intro j
    refine ext_inner_left 𝕜 fun z ↦ ?_
    rw [← w'.sum_repr' z, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_smul_left]
    congr 1
    rw [comp_apply, adjoint_inner_right]
    by_cases hj : (j : ℕ) < r
    · by_cases hi : (i : ℕ) < r
      · rw [hmp_lt hi, hmp_lt hj, inner_smul_left, inner_smul_right, inner_smul_right,
          RCLike.conj_inv, RCLike.conj_ofReal, orthonormal_iff_ite.mp w'.orthonormal,
          orthonormal_iff_ite.mp T.rightSingularBasis.orthonormal]
        have hidx : (⟨r - 1 - i, by omega⟩ : Fin (finrank 𝕜 E)) = ⟨r - 1 - j, by omega⟩ ↔
            i = j := by
          simp only [Fin.ext_iff]
          omega
        simp only [μ, hj, ↓reduceIte, hidx]
        rcases eq_or_ne i j with rfl | hij <;> simp [sq, *]
      · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        rw [hmp_ge (not_lt.mp hi), inner_zero_left, inner_smul_right,
          w'.orthonormal.inner_eq_zero hij, mul_zero]
    · rw [hmp_ge (not_lt.mp hj), inner_zero_right]
      simp [μ, hj]
  rcases lt_or_ge k (finrank 𝕜 F) with hk | hk
  · have hsq := T.moorePenroseInverse.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis w'
      hμ_anti he ⟨k, hk⟩
    by_cases hkr : k < r
    · have hmu : μ ⟨k, hk⟩ = ((T.singularValues (r - 1 - k))⁻¹) ^ 2 := by simp [μ, hkr]
      rw [hmu, Fin.val_mk] at hsq
      have hpos : 0 ≤ (T.singularValues (r - 1 - k))⁻¹ :=
        inv_nonneg.mpr (T.singularValues_nonneg _)
      simp only [hkr, ↓reduceIte]
      exact (sq_eq_sq₀ (T.moorePenroseInverse.singularValues_nonneg k) hpos).mp hsq
    · have hmu : μ ⟨k, hk⟩ = 0 := by simp [μ, hkr]
      rw [hmu, Fin.val_mk] at hsq
      simp only [hkr, ↓reduceIte]
      exact sq_eq_zero_iff.mp hsq
  · have hkr : ¬ k < r := not_lt.mpr (hrF.trans hk)
    rw [T.moorePenroseInverse.singularValues_of_finrank_le hk]
    simp only [hkr, ↓reduceIte]

/-- Leading singular value of `T.moorePenroseInverse`. -/
theorem singularValues_moorePenroseInverse_zero (T : E →ₗ[𝕜] F) :
    T.moorePenroseInverse.singularValues 0 =
      if finrank 𝕜 (LinearMap.range T) = 0 then 0
      else (T.singularValues (finrank 𝕜 (LinearMap.range T) - 1))⁻¹ := by
  rw [singularValues_moorePenroseInverse]
  by_cases hr : finrank 𝕜 (LinearMap.range T) = 0
  · simp [hr]
  · simp [hr, Nat.pos_of_ne_zero hr]

end MoorePenroseSingularValues

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- The operator norm of the Moore–Penrose pseudoinverse of a finite-dimensional continuous linear
map equals `(A.smallestNonzeroSingularValue)⁻¹` (with `0⁻¹ = 0`). -/
theorem opNorm_toLinearMap_moorePenroseInverse (A : E →L[𝕜] F) :
    ‖LinearMap.toContinuousLinearMap A.toLinearMap.moorePenroseInverse‖ =
      (A.smallestNonzeroSingularValue)⁻¹ := by
  rw [LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero,
    LinearMap.singularValues_moorePenroseInverse_zero, smallestNonzeroSingularValue_def]
  split_ifs <;> simp

end ContinuousLinearMap

namespace Matrix

private lemma rank_pos_of_ne_zero {𝕜 m n : Type*} [Field 𝕜] [Finite n] {A : Matrix m n 𝕜}
    (hA : A ≠ 0) : 0 < A.rank :=
  Nat.pos_of_ne_zero (mt rank_eq_zero_iff.mp hA)

section EuclideanBridge

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The Euclidean linear maps of `A` and `A.pinv` satisfy `LinearMap.IsMoorePenroseInverse`. -/
theorem isMoorePenroseInverse_toEuclideanLin_pinv (A : Matrix m n 𝕜) :
    A.toEuclideanLin.IsMoorePenroseInverse A.pinv.toEuclideanLin :=
  isMoorePenroseInverse_toEuclideanLin_of_penrose (mul_pinv_mul_self A)
    (pinv_mul_self_mul_pinv A) (isHermitian_mul_pinv A) (isHermitian_pinv_mul A)

/-- `A.pinv` recovered from `A.toEuclideanLin.moorePenroseInverse` via `toEuclideanLin.symm`. -/
theorem pinv_eq_toEuclideanLin_symm_moorePenroseInverse (A : Matrix m n 𝕜) :
    A.pinv = toEuclideanLin.symm A.toEuclideanLin.moorePenroseInverse :=
  toEuclideanLin.injective (by simp [toEuclideanLin_pinv])

/-- Every vector `A.pinv.toEuclideanLin y` lies in the orthogonal complement of `ker A`. -/
theorem pinv_toEuclideanLin_mem_orthogonal_ker (A : Matrix m n 𝕜) (y : EuclideanSpace 𝕜 m) :
    A.pinv.toEuclideanLin y ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
  rw [toEuclideanLin_pinv]
  exact ContinuousLinearMap.moorePenroseInverse_mem_ker_orthogonal
    (LinearMap.toContinuousLinearMap A.toEuclideanLin) y

/-- `A.toEuclideanLin ∘ A.pinv.toEuclideanLin` is the orthogonal projection onto `range A`. -/
theorem mul_pinv_toEuclideanLin_eq_starProjection (A : Matrix m n 𝕜) (y : EuclideanSpace 𝕜 m) :
    A.toEuclideanLin (A.pinv.toEuclideanLin y) =
      (LinearMap.range A.toEuclideanLin).starProjection y := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (LinearMap.mem_range_self _ _) ?_).symm
  rintro _ ⟨u, rfl⟩
  have hMP := isMoorePenroseInverse_toEuclideanLin_pinv A
  rw [inner_sub_left, ← LinearMap.comp_apply (f := A.toEuclideanLin),
    hMP.isSymmetric_comp y (A.toEuclideanLin u), LinearMap.comp_apply, hMP.apply_apply_apply u,
    sub_self]

/-- `A.pinv.toEuclideanLin ∘ A.toEuclideanLin` is the orthogonal projection onto `(ker A)ᗮ`. -/
theorem pinv_mul_toEuclideanLin_eq_starProjection (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    A.pinv.toEuclideanLin (A.toEuclideanLin x) =
      (LinearMap.ker A.toEuclideanLin)ᗮ.starProjection x := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (pinv_toEuclideanLin_mem_orthogonal_ker A _) ?_).symm
  intro u hu
  have hMP := isMoorePenroseInverse_toEuclideanLin_pinv A
  have hker : u - A.pinv.toEuclideanLin (A.toEuclideanLin u) ∈ LinearMap.ker A.toEuclideanLin := by
    rw [LinearMap.mem_ker, map_sub, hMP.apply_apply_apply u, sub_self]
  have horth : u - A.pinv.toEuclideanLin (A.toEuclideanLin u) ∈
      (LinearMap.ker A.toEuclideanLin)ᗮ :=
    Submodule.sub_mem _ hu (pinv_toEuclideanLin_mem_orthogonal_ker A _)
  have hu_fix : A.pinv.toEuclideanLin (A.toEuclideanLin u) = u := by
    have h0 : ⟪u - A.pinv.toEuclideanLin (A.toEuclideanLin u),
        u - A.pinv.toEuclideanLin (A.toEuclideanLin u)⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal _ _).mp horth _ hker
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp h0)).symm
  rw [inner_sub_left, ← LinearMap.comp_apply (f := A.pinv.toEuclideanLin),
    hMP.isSymmetric_comp' x u, LinearMap.comp_apply, hu_fix, sub_self]

/-- Exact singular values of `Matrix.pinv`: `σ_k(A⁺) = σ_{rank A - 1 - k}(A)⁻¹` for `k < rank A`
and `0` for `k ≥ rank A`. -/
theorem singularValues_pinv (A : Matrix m n 𝕜) (k : ℕ) :
    A.pinv.toEuclideanLin.singularValues k =
      if k < A.rank then (A.toEuclideanLin.singularValues (A.rank - 1 - k))⁻¹ else 0 := by
  rw [toEuclideanLin_pinv, LinearMap.singularValues_moorePenroseInverse,
    A.rank_eq_finrank_range_toEuclideanLin]

/-- Leading singular value of `Matrix.pinv`: `σ₀(A⁺) = (A.minPosSingularValue)⁻¹`. -/
theorem singularValues_pinv_zero (A : Matrix m n 𝕜) :
    A.pinv.toEuclideanLin.singularValues 0 = (A.minPosSingularValue)⁻¹ := by
  rw [singularValues_pinv, minPosSingularValue_def]
  by_cases hr : A.rank = 0
  · rw [rank_eq_zero_iff.mp hr]; simp
  · simp [Nat.pos_of_ne_zero hr]

omit [DecidableEq m] in
/-- `Matrix.minPosSingularValue` coincides with `ContinuousLinearMap.smallestNonzeroSingularValue`
of `LinearMap.toContinuousLinearMap A.toEuclideanLin`. -/
theorem minPosSingularValue_eq_smallestNonzeroSingularValue (A : Matrix m n 𝕜) :
    A.minPosSingularValue =
      (LinearMap.toContinuousLinearMap A.toEuclideanLin).smallestNonzeroSingularValue := by
  rw [minPosSingularValue_def, ContinuousLinearMap.smallestNonzeroSingularValue_def,
    LinearMap.coe_toContinuousLinearMap, ← A.rank_eq_finrank_range_toEuclideanLin]
  by_cases hr : A.rank = 0
  · simp [rank_eq_zero_iff.mp hr]
  · simp [hr]

/-- Conjugate transposition preserves `Matrix.minPosSingularValue`. -/
@[simp, grind =]
theorem minPosSingularValue_conjTranspose (A : Matrix m n 𝕜) :
    Aᴴ.minPosSingularValue = A.minPosSingularValue := by
  rw [minPosSingularValue_def, minPosSingularValue_def, rank_conjTranspose,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]

private lemma minPosSingularValue_transpose (A : Matrix m n ℝ) :
    Aᵀ.minPosSingularValue = A.minPosSingularValue := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using minPosSingularValue_conjTranspose A

end EuclideanBridge

/-! ### 2. Full-Rank Inverses, Scaling, and Row-Minimum Singular Values -/

section FullRankAndScaling

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- Over a star-ordered field, if `A` has full column rank `A.rank = Fintype.card n`, then
`A.pinv * A = 1`. -/
theorem pinv_mul_self_eq_one_of_rank_eq_card [DecidableEq n] {A : Matrix m n R}
    (hA : A.rank = Fintype.card n) : A.pinv * A = 1 := by
  have hinj : Function.Injective A.mulVec := (rank_eq_card_iff_mulVec_injective A).mp hA
  have hdet : IsUnit (Aᴴ * A).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hinj)
  rw [pinv_eq_of_mulVec_injective hinj, Matrix.mul_assoc, (Aᴴ * A).nonsing_inv_mul hdet]

/-- Over a star-ordered field, if `A` has full row rank `A.rank = Fintype.card m`, then
`A * A.pinv = 1`. -/
theorem self_mul_pinv_eq_one_of_rank_eq_card [DecidableEq m] {A : Matrix m n R}
    (hA : A.rank = Fintype.card m) : A * A.pinv = 1 := by
  have hinj : Function.Injective A.vecMul := (rank_eq_card_iff_vecMul_injective A).mp hA
  have hdet : IsUnit (A * Aᴴ).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_self_mul_conjTranspose_iff_vecMul_injective A).mpr hinj)
  rw [pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc, (A * Aᴴ).mul_nonsing_inv hdet]

/-- Full-column-rank left cancellation: if `A.mulVec` is injective, then
`A.pinv *ᵥ (A *ᵥ x) = x`. -/
theorem pinv_mulVec_mulVec_of_mulVec_injective {A : Matrix m n R}
    (hA : Function.Injective A.mulVec) (x : n → R) : A.pinv *ᵥ (A *ᵥ x) = x := by
  classical
  have hdet : IsUnit (Aᴴ * A).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA)
  have hleft : A.pinv * A = 1 := by
    rw [pinv_eq_of_mulVec_injective hA, Matrix.mul_assoc, (Aᴴ * A).nonsing_inv_mul hdet]
  rw [mulVec_mulVec, hleft, one_mulVec]

/-- Full-row-rank right cancellation: if `A.vecMul` is injective, then
`A *ᵥ (A.pinv *ᵥ y) = y`. -/
theorem mulVec_pinv_mulVec_of_vecMul_injective {A : Matrix m n R}
    (hA : Function.Injective A.vecMul) (y : m → R) : A *ᵥ (A.pinv *ᵥ y) = y := by
  classical
  have hdet : IsUnit (A * Aᴴ).det :=
    (isUnit_iff_isUnit_det _).mp ((isUnit_self_mul_conjTranspose_iff_vecMul_injective A).mpr hA)
  have hright : A * A.pinv = 1 := by
    rw [pinv_eq_of_vecMul_injective hA, ← Matrix.mul_assoc, (A * Aᴴ).mul_nonsing_inv hdet]
  rw [mulVec_mulVec, hright, one_mulVec]

end FullRankAndScaling

section FullRowRankSingularValue

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- When `A.vecMul` is injective (full row rank), `A.minPosSingularValue` equals
`Aᴴ.minSingularValue`. -/
theorem minPosSingularValue_eq_minSingularValue_conjTranspose_of_vecMul_injective
    {A : Matrix m n 𝕜} (hA : Function.Injective A.vecMul) :
    A.minPosSingularValue = Aᴴ.minSingularValue := by
  have hinj : Function.Injective Aᴴ.toEuclideanLin := by
    have hmul : Function.Injective Aᴴ.mulVec := by
      intro x y hxy
      have hvec : (starRingEnd 𝕜 ∘ x) ᵥ* A = (starRingEnd 𝕜 ∘ y) ᵥ* A := by
        ext j
        have hj := congrArg (starRingEnd 𝕜) (congrFun hxy j)
        simpa [mulVec, vecMul, dotProduct, map_sum, conjTranspose_apply, mul_comm] using hj
      ext i
      exact (starRingEnd 𝕜).injective (congrFun (hA hvec) i)
    intro x y hxy
    exact WithLp.ofLp_injective _ (hmul (congrArg WithLp.ofLp hxy))
  rw [← minPosSingularValue_conjTranspose A,
    minPosSingularValue_eq_minSingularValue_of_injective hinj]

/-- Real transpose specialization of
`Matrix.minPosSingularValue_eq_minSingularValue_conjTranspose_of_vecMul_injective`. -/
theorem minPosSingularValue_eq_minSingularValue_transpose_of_vecMul_injective
    {A : Matrix m n ℝ} (hA : Function.Injective A.vecMul) :
    A.minPosSingularValue = Aᵀ.minSingularValue := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    minPosSingularValue_eq_minSingularValue_conjTranspose_of_vecMul_injective hA

/-- When `A : Matrix m n ℝ` has full row rank `A.rank = Fintype.card m`, `A.minPosSingularValue`
equals `Aᵀ.minSingularValue`. -/
theorem minPosSingularValue_eq_minSingularValue_transpose_of_rank_eq_card
    {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    A.minPosSingularValue = Aᵀ.minSingularValue :=
  minPosSingularValue_eq_minSingularValue_transpose_of_vecMul_injective
    ((rank_eq_card_iff_vecMul_injective A).mp hA)

omit [DecidableEq m] in
/-- On `[Nonempty m]`, a matrix with injective `vecMul` has strictly positive
`minPosSingularValue`. -/
theorem minPosSingularValue_pos_of_vecMul_injective [Nonempty m] {A : Matrix m n 𝕜}
    (hA : Function.Injective A.vecMul) : 0 < A.minPosSingularValue := by
  classical
  refine minPosSingularValue_pos_iff.mpr ?_
  rintro rfl
  obtain ⟨i⟩ := ‹Nonempty m›
  have h10 : Pi.single i (1 : 𝕜) = (0 : m → 𝕜) := hA (by ext j; simp)
  exact one_ne_zero (α := 𝕜) (by simpa using congrFun h10 i)

omit [DecidableEq m] in
/-- On `[Nonempty m]`, a matrix of full row rank `A.rank = Fintype.card m` has strictly positive
`minPosSingularValue`. -/
theorem minPosSingularValue_pos_of_rank_eq_card [Nonempty m] {A : Matrix m n 𝕜}
    (hA : A.rank = Fintype.card m) : 0 < A.minPosSingularValue :=
  minPosSingularValue_pos_of_vecMul_injective ((rank_eq_card_iff_vecMul_injective A).mp hA)

end FullRowRankSingularValue

/-! ### 3. Spectral Norm of `Matrix.pinv`, Vector Bounds, Attainment, and Variational Formula -/

section PseudoinverseSpectralNorm

open scoped Matrix.Norms.L2Operator

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Dual identity**: `A.pinv.minPosSingularValue = ‖A‖⁻¹`. -/
theorem minPosSingularValue_pinv (A : Matrix m n 𝕜) : A.pinv.minPosSingularValue = ‖A‖⁻¹ := by
  have h := l2_opNorm_pinv A.pinv
  rw [pinv_pinv] at h
  calc A.pinv.minPosSingularValue = ((A.pinv.minPosSingularValue)⁻¹)⁻¹ := (inv_inv _).symm
    _ = ‖A‖⁻¹ := congrArg Inv.inv h.symm

/-- Conjugate transposition preserves `‖A.pinv‖`. -/
@[grind =]
theorem l2_opNorm_pinv_conjTranspose (A : Matrix m n 𝕜) : ‖Aᴴ.pinv‖ = ‖A.pinv‖ := by
  rw [pinv_conjTranspose, l2_opNorm_conjTranspose]

/-- Real transposition preserves `‖A.pinv‖`. -/
@[simp, grind =]
theorem l2_opNorm_pinv_transpose (A : Matrix m n ℝ) : ‖Aᵀ.pinv‖ = ‖A.pinv‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_pinv_conjTranspose A

/-- For a full-column-rank matrix (`A.rank = Fintype.card n`),
`‖A.pinv‖ = (A.minSingularValue)⁻¹`. -/
theorem l2_opNorm_pinv_eq_inv_minSingularValue_of_rank_eq_card {A : Matrix m n 𝕜}
    (hA : A.rank = Fintype.card n) : ‖A.pinv‖ = (A.minSingularValue)⁻¹ :=
  PaperLib.Matrix.l2_opNorm_pinv_eq_inv_minSingularValue_of_mulVec_injective
    ((rank_eq_card_iff_mulVec_injective A).mp hA)

omit [DecidableEq n] in
/-- For a full-row-rank matrix (`A.vecMul` injective), `‖A.pinv‖ = (Aᴴ.minSingularValue)⁻¹`. -/
theorem l2_opNorm_pinv_eq_inv_minSingularValue_conjTranspose_of_vecMul_injective
    {A : Matrix m n 𝕜} (hA : Function.Injective A.vecMul) :
    ‖A.pinv‖ = (Aᴴ.minSingularValue)⁻¹ := by
  classical
  rw [l2_opNorm_pinv, minPosSingularValue_eq_minSingularValue_conjTranspose_of_vecMul_injective hA]

omit [DecidableEq n] in
/-- Real full-row-rank specialization: if `A.rank = Fintype.card m`, then
`‖A.pinv‖ = (Aᵀ.minSingularValue)⁻¹`. -/
theorem l2_opNorm_pinv_eq_inv_minSingularValue_transpose_of_rank_eq_card
    {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    ‖A.pinv‖ = (Aᵀ.minSingularValue)⁻¹ := by
  classical
  rw [l2_opNorm_pinv, minPosSingularValue_eq_minSingularValue_transpose_of_rank_eq_card hA]

omit [DecidableEq m] [DecidableEq n] in
private lemma pinv_conjTranspose_mul_self_aux (A : Matrix m n 𝕜) :
    (Aᴴ * A).pinv = A.pinv * A.pinvᴴ := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have h1 : (Aᴴ * A) * (A.pinv * A.pinvᴴ) = A.pinv * A := by
    calc (Aᴴ * A) * (A.pinv * A.pinvᴴ)
        = (Aᴴ * A * A.pinv) * A.pinvᴴ := by simp only [Matrix.mul_assoc]
      _ = Aᴴ * A.pinvᴴ := by rw [conjTranspose_mul_self_mul_pinv]
      _ = (A.pinv * A)ᴴ := (conjTranspose_mul A.pinv A).symm
      _ = A.pinv * A := (isHermitian_pinv_mul A).eq
  have h2 : (A.pinv * A.pinvᴴ) * (Aᴴ * A) = A.pinv * A := by
    calc (A.pinv * A.pinvᴴ) * (Aᴴ * A)
        = A.pinv * (A * A.pinv)ᴴ * A := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (A.pinv * A * A.pinv) * A := by
            rw [(isHermitian_mul_pinv A).eq]; simp only [Matrix.mul_assoc]
      _ = A.pinv * A := by rw [pinv_mul_self_mul_pinv]
  refine ⟨?_, ?_, h1 ▸ isHermitian_pinv_mul A, h2 ▸ isHermitian_pinv_mul A⟩
  · calc (Aᴴ * A) * (A.pinv * A.pinvᴴ) * (Aᴴ * A)
        = (A.pinv * A)ᴴ * (Aᴴ * A) := by rw [h1, (isHermitian_pinv_mul A).eq]
      _ = Aᴴ * (A * A.pinv)ᴴ * A := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Aᴴ * (A * A.pinv * A) := by
            rw [(isHermitian_mul_pinv A).eq]; simp only [Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [mul_pinv_mul_self]
  · calc (A.pinv * A.pinvᴴ) * (Aᴴ * A) * (A.pinv * A.pinvᴴ)
        = (A.pinv * A * A.pinv) * A.pinvᴴ := by rw [h2]; simp only [Matrix.mul_assoc]
      _ = A.pinv * A.pinvᴴ := by rw [pinv_mul_self_mul_pinv]

omit [DecidableEq m] in
/-- Exact spectral norm of the pseudoinverse of `Aᴴ * A`:
`‖(Aᴴ * A).pinv‖ = (A.minPosSingularValue)⁻¹ ^ 2`. -/
theorem l2_opNorm_pinv_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    ‖(Aᴴ * A).pinv‖ = (A.minPosSingularValue)⁻¹ ^ 2 := by
  classical
  rw [pinv_conjTranspose_mul_self_aux, ← l2_opNorm_pinv A, sq]
  have h := l2_opNorm_conjTranspose_mul_self A.pinvᴴ
  simpa only [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] using h

/-- Exact spectral norm of the pseudoinverse of `A * Aᴴ`:
`‖(A * Aᴴ).pinv‖ = (A.minPosSingularValue)⁻¹ ^ 2`. -/
theorem l2_opNorm_pinv_mul_conjTranspose_self (A : Matrix m n 𝕜) :
    ‖(A * Aᴴ).pinv‖ = (A.minPosSingularValue)⁻¹ ^ 2 := by
  have h := l2_opNorm_pinv_conjTranspose_mul_self Aᴴ
  simpa only [conjTranspose_conjTranspose, minPosSingularValue_conjTranspose] using h

/-- Euclidean vector norm bound for `A.pinv`:
`‖A.pinv.toEuclideanLin y‖ ≤ (A.minPosSingularValue)⁻¹ * ‖y‖`. -/
theorem norm_pinv_toEuclideanLin_le_inv_minPosSingularValue_mul (A : Matrix m n 𝕜)
    (y : EuclideanSpace 𝕜 m) :
    ‖A.pinv.toEuclideanLin y‖ ≤ (A.minPosSingularValue)⁻¹ * ‖y‖ := by
  rw [← l2_opNorm_pinv A]
  exact ContinuousLinearMap.le_opNorm
    ((toEuclideanLin (𝕜 := 𝕜) (m := n) (n := m)).trans LinearMap.toContinuousLinearMap A.pinv) y

omit [DecidableEq m] in
/-- Coordinate `mulVec` division norm bound for `A.pinv`:
`‖WithLp.toLp 2 (A.pinv *ᵥ y)‖ ≤ ‖WithLp.toLp 2 y‖ / A.minPosSingularValue`. -/
theorem norm_toLp_pinv_mulVec_le_div (A : Matrix m n 𝕜) (y : m → 𝕜) :
    ‖WithLp.toLp 2 (A.pinv *ᵥ y)‖ ≤ ‖WithLp.toLp 2 y‖ / A.minPosSingularValue := by
  classical
  rw [div_eq_mul_inv, mul_comm]
  exact norm_pinv_toEuclideanLin_le_inv_minPosSingularValue_mul A (WithLp.toLp 2 y)

omit [DecidableEq n] in
/-- Full-row-rank `mulVec` division norm bound for `A.pinv` in terms of `Aᵀ.minSingularValue`:
if `A : Matrix m n ℝ` has `A.rank = Fintype.card m`, then
`‖WithLp.toLp 2 (A.pinv *ᵥ y)‖ ≤ ‖WithLp.toLp 2 y‖ / Aᵀ.minSingularValue`. -/
theorem norm_toLp_pinv_mulVec_le_div_of_rank_eq_card {A : Matrix m n ℝ}
    (hA : A.rank = Fintype.card m) (y : m → ℝ) :
    ‖WithLp.toLp 2 (A.pinv *ᵥ y)‖ ≤ ‖WithLp.toLp 2 y‖ / Aᵀ.minSingularValue := by
  classical
  rw [← minPosSingularValue_eq_minSingularValue_transpose_of_rank_eq_card hA]
  exact norm_toLp_pinv_mulVec_le_div A y

/-- Sharp attainment of `‖A.pinv‖`: every nonzero matrix `A : Matrix m n 𝕜` admits a unit vector
`y : EuclideanSpace 𝕜 m` with `‖A.pinv.toEuclideanLin y‖ = (A.minPosSingularValue)⁻¹`. -/
theorem exists_unit_norm_pinv_toEuclideanLin_eq {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    ∃ y : EuclideanSpace 𝕜 m, ‖y‖ = 1 ∧
      ‖A.pinv.toEuclideanLin y‖ = (A.minPosSingularValue)⁻¹ := by
  have hr : 0 < A.rank := rank_pos_of_ne_zero hA
  have hrF : A.rank ≤ finrank 𝕜 (EuclideanSpace 𝕜 n) := by
    rw [A.rank_eq_finrank_range_toEuclideanLin]
    exact A.toEuclideanLin.finrank_range_le
  let i₀ : Fin (finrank 𝕜 (EuclideanSpace 𝕜 n)) := ⟨A.rank - 1, by omega⟩
  have hi₀_lt : (i₀ : ℕ) < finrank 𝕜 (LinearMap.range A.toEuclideanLin) := by
    rw [← A.rank_eq_finrank_range_toEuclideanLin]
    simp only [i₀]
    omega
  have hσ_pos : 0 < A.toEuclideanLin.singularValues i₀ :=
    A.toEuclideanLin.singularValues_pos_iff_lt_finrank_range.mpr hi₀_lt
  let y : EuclideanSpace 𝕜 m := A.toEuclideanLin.leftSingularVector i₀
  refine ⟨y, A.toEuclideanLin.orthonormal_leftSingularVector.1 ⟨i₀, hσ_pos.ne'⟩, ?_⟩
  rw [toEuclideanLin_pinv, LinearMap.moorePenroseInverse_leftSingularVector _ hi₀_lt, norm_smul,
    norm_inv, RCLike.norm_ofReal,
    abs_of_nonneg (A.toEuclideanLin.singularValues_nonneg _),
    A.toEuclideanLin.rightSingularBasis.norm_eq_one i₀, mul_one, minPosSingularValue_def]

omit [DecidableEq m] in
/-- Attainment of `A.minPosSingularValue` on the unit sphere of
`(LinearMap.ker A.toEuclideanLin)ᗮ`. -/
theorem exists_unit_mem_orthogonal_ker_norm_toEuclideanLin_eq_minPosSingularValue
    {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    ∃ x : EuclideanSpace 𝕜 n,
      x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ ∧ ‖x‖ = 1 ∧
        ‖A.toEuclideanLin x‖ = A.minPosSingularValue := by
  have hA_clm : LinearMap.toContinuousLinearMap A.toEuclideanLin ≠ 0 := fun h ↦
    hA (toEuclideanLin.injective (by simpa using congrArg ContinuousLinearMap.toLinearMap h))
  let clm := LinearMap.toContinuousLinearMap A.toEuclideanLin
  obtain ⟨x, hx_mem, hx_norm, hx_eq⟩ :=
    clm.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hA_clm
  exact ⟨x, hx_mem, hx_norm,
    by rw [minPosSingularValue_eq_smallestNonzeroSingularValue]; exact hx_eq⟩

omit [DecidableEq m] in
/-- Variational `sInf` characterization of `A.minPosSingularValue` for nonzero `A`. -/
theorem minPosSingularValue_eq_sInf {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    A.minPosSingularValue =
      sInf {‖A.toEuclideanLin x‖ |
        (x : EuclideanSpace 𝕜 n) (_ : x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ ∧ ‖x‖ = 1)} := by
  have hA_clm : LinearMap.toContinuousLinearMap A.toEuclideanLin ≠ 0 := fun h ↦
    hA (toEuclideanLin.injective (by simpa using congrArg ContinuousLinearMap.toLinearMap h))
  rw [minPosSingularValue_eq_smallestNonzeroSingularValue]
  exact (LinearMap.toContinuousLinearMap A.toEuclideanLin).smallestNonzeroSingularValue_eq_sInf
    hA_clm

omit [DecidableEq m] in
/-- Scalar scaling of `Matrix.minPosSingularValue`:
`(c • A).minPosSingularValue = ‖c‖ * A.minPosSingularValue`. -/
@[simp, grind =]
theorem minPosSingularValue_smul (c : 𝕜) (A : Matrix m n 𝕜) :
    (c • A).minPosSingularValue = ‖c‖ * A.minPosSingularValue := by
  rw [minPosSingularValue_eq_smallestNonzeroSingularValue,
    minPosSingularValue_eq_smallestNonzeroSingularValue, map_smul]
  exact (LinearMap.toContinuousLinearMap A.toEuclideanLin).smallestNonzeroSingularValue_smul c

omit [DecidableEq n] in
/-- Scalar scaling of `‖A.pinv‖`: `‖(c • A).pinv‖ = ‖c‖⁻¹ * ‖A.pinv‖`. -/
@[grind =]
theorem l2_opNorm_pinv_smul (c : 𝕜) (A : Matrix m n 𝕜) :
    ‖(c • A).pinv‖ = ‖c‖⁻¹ * ‖A.pinv‖ := by
  rw [pinv_smul, norm_smul, norm_inv]

/-- Every nonzero matrix satisfies `1 ≤ ‖A‖ * ‖A.pinv‖`. -/
theorem one_le_l2_opNorm_mul_l2_opNorm_pinv {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    1 ≤ ‖A‖ * ‖A.pinv‖ := by
  have hpos : 0 < A.minPosSingularValue := minPosSingularValue_pos_iff.mpr hA
  rw [l2_opNorm_pinv, ← div_eq_mul_inv, one_le_div hpos]
  exact A.minPosSingularValue_le_opNorm

end PseudoinverseSpectralNorm

/-! ### 4. Unitary and Orthogonal Invariance and Powers -/

section UnitaryInvarianceAndPowers

section UnitaryPinv

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- Left multiplication by a unitary matrix conjugates `Matrix.pinv` on the right by `Uᴴ`:
`(U * A).pinv = A.pinv * Uᴴ`. -/
theorem pinv_unitary_mul [DecidableEq m] {U : Matrix m m R} (hU : U ∈ unitaryGroup m R)
    (A : Matrix m n R) : (U * A).pinv = A.pinv * Uᴴ := by
  have hUl : Uᴴ * U = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (U * A) * (A.pinv * Uᴴ) * (U * A)
        = U * (A * A.pinv) * (Uᴴ * U) * A := by simp only [Matrix.mul_assoc]
      _ = U * (A * A.pinv * A) := by rw [hUl, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * A := by rw [mul_pinv_mul_self]
  · calc (A.pinv * Uᴴ) * (U * A) * (A.pinv * Uᴴ)
        = A.pinv * ((Uᴴ * U) * A) * A.pinv * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = (A.pinv * A * A.pinv) * Uᴴ := by rw [hUl, Matrix.one_mul]
      _ = A.pinv * Uᴴ := by rw [pinv_mul_self_mul_pinv]
  · have hEq : (U * A) * (A.pinv * Uᴴ) = U * (A * A.pinv) * Uᴴ := by
      rw [Matrix.mul_assoc U A (A.pinv * Uᴴ), ← Matrix.mul_assoc A A.pinv Uᴴ,
        ← Matrix.mul_assoc U (A * A.pinv) Uᴴ]
    rw [hEq, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (isHermitian_mul_pinv A).eq, ← Matrix.mul_assoc]
  · have hEq : (A.pinv * Uᴴ) * (U * A) = A.pinv * A := by
      calc (A.pinv * Uᴴ) * (U * A) = A.pinv * (Uᴴ * U) * A := by simp only [Matrix.mul_assoc]
        _ = A.pinv * A := by rw [hUl, Matrix.mul_one]
    rw [hEq]
    exact isHermitian_pinv_mul A

/-- Right multiplication by a unitary matrix conjugates `Matrix.pinv` on the left by `Vᴴ`:
`(A * V).pinv = Vᴴ * A.pinv`. -/
theorem pinv_mul_unitary [DecidableEq n] (A : Matrix m n R) {V : Matrix n n R}
    (hV : V ∈ unitaryGroup n R) : (A * V).pinv = Vᴴ * A.pinv := by
  have hVt : Vᴴ ∈ unitaryGroup n R := by
    simpa only [star_eq_conjTranspose] using Unitary.star_mem hV
  have h := pinv_unitary_mul hVt Aᴴ
  rw [← conjTranspose_mul, pinv_conjTranspose, pinv_conjTranspose, conjTranspose_conjTranspose]
    at h
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg conjTranspose h

/-- Two-sided unitary invariance of `Matrix.pinv`: `(U * A * V).pinv = Vᴴ * A.pinv * Uᴴ`. -/
theorem pinv_unitary_mul_unitary [DecidableEq m] [DecidableEq n] {U : Matrix m m R}
    (hU : U ∈ unitaryGroup m R) (A : Matrix m n R) {V : Matrix n n R}
    (hV : V ∈ unitaryGroup n R) : (U * A * V).pinv = Vᴴ * A.pinv * Uᴴ := by
  rw [pinv_mul_unitary _ hV, pinv_unitary_mul hU, Matrix.mul_assoc]

/-- Real orthogonal left invariance of `Matrix.pinv`: `(Q * A).pinv = A.pinv * Qᵀ`. -/
theorem pinv_orthogonal_mul [DecidableEq m] {Q : Matrix m m ℝ} (hQ : Q ∈ orthogonalGroup m ℝ)
    (A : Matrix m n ℝ) : (Q * A).pinv = A.pinv * Qᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_unitary_mul hQ A

/-- Real orthogonal right invariance of `Matrix.pinv`: `(A * Q).pinv = Qᵀ * A.pinv`. -/
theorem pinv_mul_orthogonal [DecidableEq n] (A : Matrix m n ℝ) {Q : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) : (A * Q).pinv = Qᵀ * A.pinv := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_mul_unitary A hQ

end UnitaryPinv

section UnitaryNormsAndPowers

open scoped Matrix.Norms.L2Operator

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Left multiplication by a unitary matrix preserves `‖A.pinv‖`. -/
theorem l2_opNorm_pinv_unitary_mul {U : Matrix m m 𝕜} (hU : U ∈ unitaryGroup m 𝕜)
    (A : Matrix m n 𝕜) : ‖(U * A).pinv‖ = ‖A.pinv‖ := by
  rw [pinv_unitary_mul hU]
  have hUh : Uᴴ ∈ unitaryGroup m 𝕜 := by
    simpa only [star_eq_conjTranspose] using Unitary.star_mem hU
  exact l2_opNorm_mul_unitary A.pinv ⟨Uᴴ, hUh⟩

/-- Right multiplication by a unitary matrix preserves `‖A.pinv‖`. -/
theorem l2_opNorm_pinv_mul_unitary (A : Matrix m n 𝕜) {V : Matrix n n 𝕜}
    (hV : V ∈ unitaryGroup n 𝕜) : ‖(A * V).pinv‖ = ‖A.pinv‖ := by
  rw [pinv_mul_unitary A hV]
  have hVh : Vᴴ ∈ unitaryGroup n 𝕜 := by
    simpa only [star_eq_conjTranspose] using Unitary.star_mem hV
  exact l2_opNorm_unitary_mul ⟨Vᴴ, hVh⟩ A.pinv

/-- Left multiplication by a unitary matrix preserves `Matrix.minPosSingularValue`. -/
theorem minPosSingularValue_unitary_mul {U : Matrix m m 𝕜} (hU : U ∈ unitaryGroup m 𝕜)
    (A : Matrix m n 𝕜) : (U * A).minPosSingularValue = A.minPosSingularValue := by
  have h1 : (U * A).minPosSingularValue = ‖(U * A).pinv‖⁻¹ := by rw [l2_opNorm_pinv, inv_inv]
  have h2 : A.minPosSingularValue = ‖A.pinv‖⁻¹ := by rw [l2_opNorm_pinv, inv_inv]
  rw [h1, h2, l2_opNorm_pinv_unitary_mul hU]

omit [DecidableEq m] in
/-- Right multiplication by a unitary matrix preserves `Matrix.minPosSingularValue`. -/
theorem minPosSingularValue_mul_unitary (A : Matrix m n 𝕜) {V : Matrix n n 𝕜}
    (hV : V ∈ unitaryGroup n 𝕜) : (A * V).minPosSingularValue = A.minPosSingularValue := by
  classical
  have h1 : (A * V).minPosSingularValue = ‖(A * V).pinv‖⁻¹ := by rw [l2_opNorm_pinv, inv_inv]
  have h2 : A.minPosSingularValue = ‖A.pinv‖⁻¹ := by rw [l2_opNorm_pinv, inv_inv]
  rw [h1, h2, l2_opNorm_pinv_mul_unitary A hV]

/-- A unitary matrix acts isometrically on `EuclideanSpace 𝕜 n`: `‖U.toEuclideanLin x‖ = ‖x‖`. -/
theorem norm_toEuclideanLin_of_mem_unitaryGroup {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜)
    (x : EuclideanSpace 𝕜 n) : ‖U.toEuclideanLin x‖ = ‖x‖ := by
  have hUtU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hsq : ‖U.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h := congrArg RCLike.re (U.inner_toEuclideanLin_toEuclideanLin (1 : Matrix n n 𝕜) x)
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one, hUtU] at h
    simpa only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re] using h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Every power `U ^ k` (`k : ℕ`) of a unitary matrix acts isometrically on `EuclideanSpace 𝕜 n`. -/
theorem norm_toEuclideanLin_pow_of_mem_unitaryGroup {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜)
    (k : ℕ) (x : EuclideanSpace 𝕜 n) : ‖(U ^ k).toEuclideanLin x‖ = ‖x‖ :=
  norm_toEuclideanLin_of_mem_unitaryGroup (pow_mem hU k) x

/-- Every power `U ^ k` of a unitary matrix has spectral operator norm at most `1`. -/
theorem l2_opNorm_pow_le_one_of_mem_unitaryGroup {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜)
    (k : ℕ) : ‖U ^ k‖ ≤ 1 :=
  l2_opNorm_unitary_le_one ⟨U ^ k, pow_mem hU k⟩

/-- On `[Nonempty n]`, every power `U ^ k` of a unitary matrix has spectral operator norm `1`. -/
theorem l2_opNorm_pow_eq_one_of_mem_unitaryGroup [Nonempty n] {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (k : ℕ) : ‖U ^ k‖ = 1 :=
  l2_opNorm_unitary_eq_one ⟨U ^ k, pow_mem hU k⟩

/-- Left multiplication by `U ^ k` (`U` unitary) preserves the spectral operator norm. -/
theorem l2_opNorm_pow_mul_of_mem_unitaryGroup {U : Matrix m m 𝕜} (hU : U ∈ unitaryGroup m 𝕜)
    (k : ℕ) (A : Matrix m n 𝕜) : ‖U ^ k * A‖ = ‖A‖ :=
  l2_opNorm_unitary_mul ⟨U ^ k, pow_mem hU k⟩ A

omit [DecidableEq m] in
/-- Right multiplication by `U ^ k` (`U` unitary) preserves the spectral operator norm. -/
theorem l2_opNorm_mul_pow_of_mem_unitaryGroup (A : Matrix m n 𝕜) {U : Matrix n n 𝕜}
    (hU : U ∈ unitaryGroup n 𝕜) (k : ℕ) : ‖A * U ^ k‖ = ‖A‖ :=
  l2_opNorm_mul_unitary A ⟨U ^ k, pow_mem hU k⟩

/-- A real orthogonal matrix acts isometrically on `EuclideanSpace ℝ n`:
`‖Q.toEuclideanLin x‖ = ‖x‖`. -/
theorem norm_toEuclideanLin_of_mem_orthogonalGroup {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ)
    (x : EuclideanSpace ℝ n) : ‖Q.toEuclideanLin x‖ = ‖x‖ :=
  norm_toEuclideanLin_of_mem_unitaryGroup hQ x

/-- Every power `Q ^ k` (`k : ℕ`) of a real orthogonal matrix acts isometrically on
`EuclideanSpace ℝ n`. -/
theorem norm_toEuclideanLin_pow_of_mem_orthogonalGroup {Q : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) (k : ℕ) (x : EuclideanSpace ℝ n) :
    ‖(Q ^ k).toEuclideanLin x‖ = ‖x‖ :=
  norm_toEuclideanLin_pow_of_mem_unitaryGroup hQ k x

/-- On `[Nonempty n]`, every real orthogonal matrix has spectral operator norm `1`. -/
theorem l2_opNorm_eq_one_of_mem_orthogonalGroup [Nonempty n] {Q : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) : ‖Q‖ = 1 :=
  l2_opNorm_unitary_eq_one ⟨Q, hQ⟩

/-- On `[Nonempty n]`, every power `Q ^ k` of a real orthogonal matrix has spectral norm `1`. -/
theorem l2_opNorm_pow_eq_one_of_mem_orthogonalGroup [Nonempty n] {Q : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) (k : ℕ) : ‖Q ^ k‖ = 1 :=
  l2_opNorm_pow_eq_one_of_mem_unitaryGroup hQ k

/-- Left multiplication by a real orthogonal matrix preserves the spectral operator norm. -/
theorem l2_opNorm_orthogonal_mul {Q : Matrix m m ℝ} (hQ : Q ∈ orthogonalGroup m ℝ)
    (A : Matrix m n ℝ) : ‖Q * A‖ = ‖A‖ :=
  l2_opNorm_unitary_mul ⟨Q, hQ⟩ A

omit [DecidableEq m] in
/-- Right multiplication by a real orthogonal matrix preserves the spectral operator norm. -/
theorem l2_opNorm_mul_orthogonal (A : Matrix m n ℝ) {Q : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) : ‖A * Q‖ = ‖A‖ :=
  l2_opNorm_mul_unitary A ⟨Q, hQ⟩

end UnitaryNormsAndPowers

end UnitaryInvarianceAndPowers

/-! ### 5. Orthogonal Projector Bounds and Wedin's Pseudoinverse Perturbation Bound -/

section WedinPerturbation

section AlgebraicIdentity

variable {R m n : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **Wedin's three-term algebraic decomposition** for `B.pinv - A.pinv` over any star-ordered
field:
`B⁺ - A⁺ = -B⁺ (B - A) A⁺ + B⁺ (B⁺)ᴴ (B - A)ᴴ (1 - A A⁺) + (1 - B⁺ B) (B - A)ᴴ (A⁺)ᴴ A⁺`. -/
theorem pinv_sub_pinv_eq (A B : Matrix m n R) :
    B.pinv - A.pinv =
      -(B.pinv * (B - A) * A.pinv) +
        B.pinv * B.pinvᴴ * (B - A)ᴴ * (1 - A * A.pinv) +
        (1 - B.pinv * B) * (B - A)ᴴ * A.pinvᴴ * A.pinv := by
  have h1 : -(B.pinv * (B - A) * A.pinv) = -(B.pinv * B * A.pinv) + B.pinv * A * A.pinv := by
    rw [Matrix.mul_sub, Matrix.sub_mul, neg_sub, sub_eq_add_neg, add_comm]
  have hBA_adj : Aᴴ * (1 - A * A.pinv) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, conjTranspose_mul_self_mul_pinv,
      sub_self]
  have hB_left : B.pinv * B.pinvᴴ * Bᴴ = B.pinv := by
    calc B.pinv * B.pinvᴴ * Bᴴ
        = B.pinv * (B * B.pinv)ᴴ := by rw [Matrix.mul_assoc, conjTranspose_mul]
      _ = B.pinv * B * B.pinv := by rw [(isHermitian_mul_pinv B).eq, Matrix.mul_assoc]
      _ = B.pinv := pinv_mul_self_mul_pinv B
  have h2 : B.pinv * B.pinvᴴ * (B - A)ᴴ * (1 - A * A.pinv) = B.pinv - B.pinv * A * A.pinv := by
    calc B.pinv * B.pinvᴴ * (B - A)ᴴ * (1 - A * A.pinv)
        = (B.pinv * B.pinvᴴ * (Bᴴ - Aᴴ)) * (1 - A * A.pinv) := by rw [conjTranspose_sub]
      _ = (B.pinv * B.pinvᴴ * Bᴴ - B.pinv * B.pinvᴴ * Aᴴ) * (1 - A * A.pinv) := by
          rw [Matrix.mul_sub (B.pinv * B.pinvᴴ) Bᴴ Aᴴ]
      _ = (B.pinv - B.pinv * B.pinvᴴ * Aᴴ) * (1 - A * A.pinv) := by rw [hB_left]
      _ = B.pinv * (1 - A * A.pinv) - B.pinv * B.pinvᴴ * (Aᴴ * (1 - A * A.pinv)) := by
          rw [Matrix.sub_mul]; simp only [Matrix.mul_assoc]
      _ = B.pinv * (1 - A * A.pinv) := by rw [hBA_adj, Matrix.mul_zero, sub_zero]
      _ = B.pinv - B.pinv * A * A.pinv := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  have hB_ker : (1 - B.pinv * B) * Bᴴ = 0 := by
    have h : B * (1 - B.pinv * B) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_pinv_mul_self, sub_self]
    simpa only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
      (isHermitian_pinv_mul B).eq, conjTranspose_zero] using congrArg conjTranspose h
  have hA_right : Aᴴ * A.pinvᴴ * A.pinv = A.pinv := by
    calc Aᴴ * A.pinvᴴ * A.pinv
        = (A.pinv * A)ᴴ * A.pinv := by rw [conjTranspose_mul]
      _ = A.pinv * A * A.pinv := by rw [(isHermitian_pinv_mul A).eq]
      _ = A.pinv := pinv_mul_self_mul_pinv A
  have h3 : (1 - B.pinv * B) * (B - A)ᴴ * A.pinvᴴ * A.pinv = -A.pinv + B.pinv * B * A.pinv := by
    calc (1 - B.pinv * B) * (B - A)ᴴ * A.pinvᴴ * A.pinv
        = ((1 - B.pinv * B) * Bᴴ - (1 - B.pinv * B) * Aᴴ) * A.pinvᴴ * A.pinv := by
          rw [conjTranspose_sub, Matrix.mul_sub]
      _ = -((1 - B.pinv * B) * (Aᴴ * A.pinvᴴ * A.pinv)) := by
          rw [hB_ker, zero_sub, Matrix.neg_mul, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
      _ = -((1 - B.pinv * B) * A.pinv) := by rw [hA_right]
      _ = -A.pinv + B.pinv * B * A.pinv := by
          rw [Matrix.sub_mul, Matrix.one_mul, neg_sub, sub_eq_add_neg, add_comm]
  rw [h1, h2, h3]
  abel

end AlgebraicIdentity

section SpectralProjectorAndWedin

open scoped Matrix.Norms.L2Operator

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq m] in
private lemma norm_toCLM_toEuclideanLin_sub (A B : Matrix m n 𝕜) :
    ‖LinearMap.toContinuousLinearMap (A.toEuclideanLin - B.toEuclideanLin)‖ = ‖B - A‖ := by
  rw [← norm_neg (B - A), neg_sub, Matrix.l2_opNorm_def]
  simp [LinearEquiv.trans_apply, map_sub]

/-- Every Hermitian idempotent matrix `P` (`P.IsHermitian`, `P * P = P`) has Euclidean spectral
operator norm at most `1`. -/
theorem l2_opNorm_le_one_of_isHermitian_of_mul_self {P : Matrix n n 𝕜} (hP : P.IsHermitian)
    (hidem : P * P = P) : ‖P‖ ≤ 1 := by
  have hsq : ‖P‖ * ‖P‖ = ‖P‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, hP.eq, hidem]
  nlinarith [norm_nonneg P]

omit [DecidableEq n] in
/-- `‖A * A.pinv‖ ≤ 1`. -/
theorem l2_opNorm_mul_pinv_le_one (A : Matrix m n 𝕜) : ‖A * A.pinv‖ ≤ 1 :=
  l2_opNorm_le_one_of_isHermitian_of_mul_self (isHermitian_mul_pinv A) <| by
    rw [← Matrix.mul_assoc, mul_pinv_mul_self]

omit [DecidableEq m] in
/-- `‖A.pinv * A‖ ≤ 1`. -/
theorem l2_opNorm_pinv_mul_le_one (A : Matrix m n 𝕜) : ‖A.pinv * A‖ ≤ 1 :=
  l2_opNorm_le_one_of_isHermitian_of_mul_self (isHermitian_pinv_mul A) <| by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, mul_pinv_mul_self]

omit [DecidableEq n] in
/-- `‖1 - A * A.pinv‖ ≤ 1`. -/
theorem l2_opNorm_one_sub_mul_pinv_le_one (A : Matrix m n 𝕜) : ‖1 - A * A.pinv‖ ≤ 1 := by
  refine l2_opNorm_le_one_of_isHermitian_of_mul_self
    (isHermitian_one.sub (isHermitian_mul_pinv A)) ?_
  have hidem : (A * A.pinv) * (A * A.pinv) = A * A.pinv := by
    rw [← Matrix.mul_assoc, mul_pinv_mul_self]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hidem, sub_self,
    sub_zero]

omit [DecidableEq m] in
/-- `‖1 - A.pinv * A‖ ≤ 1`. -/
theorem l2_opNorm_one_sub_pinv_mul_le_one (A : Matrix m n 𝕜) : ‖1 - A.pinv * A‖ ≤ 1 := by
  refine l2_opNorm_le_one_of_isHermitian_of_mul_self
    (isHermitian_one.sub (isHermitian_pinv_mul A)) ?_
  have hidem : (A.pinv * A) * (A.pinv * A) = A.pinv * A := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, mul_pinv_mul_self]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hidem, sub_self,
    sub_zero]

/-- **Wedin's spectral pseudoinverse perturbation bound**:
`‖B.pinv - A.pinv‖ ≤ (‖B.pinv‖ * ‖A.pinv‖ + ‖B.pinv‖ ^ 2 + ‖A.pinv‖ ^ 2) * ‖B - A‖`. -/
theorem l2_opNorm_pinv_sub_pinv_le (A B : Matrix m n 𝕜) :
    ‖B.pinv - A.pinv‖ ≤
      (‖B.pinv‖ * ‖A.pinv‖ + ‖B.pinv‖ ^ 2 + ‖A.pinv‖ ^ 2) * ‖B - A‖ := by
  rw [pinv_sub_pinv_eq A B]
  have ht1 : ‖-(B.pinv * (B - A) * A.pinv)‖ ≤ (‖B.pinv‖ * ‖A.pinv‖) * ‖B - A‖ := by
    rw [norm_neg]
    calc ‖B.pinv * (B - A) * A.pinv‖
        ≤ ‖B.pinv * (B - A)‖ * ‖A.pinv‖ := l2_opNorm_mul _ _
      _ ≤ (‖B.pinv‖ * ‖B - A‖) * ‖A.pinv‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = (‖B.pinv‖ * ‖A.pinv‖) * ‖B - A‖ := by ring
  have ht2 : ‖B.pinv * B.pinvᴴ * (B - A)ᴴ * (1 - A * A.pinv)‖ ≤
      ‖B.pinv‖ ^ 2 * ‖B - A‖ := by
    calc ‖B.pinv * B.pinvᴴ * (B - A)ᴴ * (1 - A * A.pinv)‖
        ≤ ‖B.pinv * B.pinvᴴ * (B - A)ᴴ‖ * ‖1 - A * A.pinv‖ := l2_opNorm_mul _ _
      _ ≤ ‖B.pinv * B.pinvᴴ * (B - A)ᴴ‖ * 1 :=
          mul_le_mul_of_nonneg_left (l2_opNorm_one_sub_mul_pinv_le_one A) (norm_nonneg _)
      _ = ‖(B.pinv * B.pinvᴴ) * (B - A)ᴴ‖ := mul_one _
      _ ≤ ‖B.pinv * B.pinvᴴ‖ * ‖(B - A)ᴴ‖ := l2_opNorm_mul _ _
      _ ≤ (‖B.pinv‖ * ‖B.pinvᴴ‖) * ‖(B - A)ᴴ‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖B.pinv‖ ^ 2 * ‖B - A‖ := by
          rw [l2_opNorm_conjTranspose, l2_opNorm_conjTranspose, sq]
  have ht3 : ‖(1 - B.pinv * B) * (B - A)ᴴ * A.pinvᴴ * A.pinv‖ ≤
      ‖A.pinv‖ ^ 2 * ‖B - A‖ := by
    calc ‖(1 - B.pinv * B) * (B - A)ᴴ * A.pinvᴴ * A.pinv‖
        = ‖(1 - B.pinv * B) * ((B - A)ᴴ * (A.pinvᴴ * A.pinv))‖ := by
          simp only [Matrix.mul_assoc]
      _ ≤ ‖1 - B.pinv * B‖ * ‖(B - A)ᴴ * (A.pinvᴴ * A.pinv)‖ := l2_opNorm_mul _ _
      _ ≤ 1 * ‖(B - A)ᴴ * (A.pinvᴴ * A.pinv)‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_one_sub_pinv_mul_le_one B) (norm_nonneg _)
      _ = ‖(B - A)ᴴ * (A.pinvᴴ * A.pinv)‖ := one_mul _
      _ ≤ ‖(B - A)ᴴ‖ * ‖A.pinvᴴ * A.pinv‖ := l2_opNorm_mul _ _
      _ ≤ ‖(B - A)ᴴ‖ * (‖A.pinvᴴ‖ * ‖A.pinv‖) :=
          mul_le_mul_of_nonneg_left (l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖A.pinv‖ ^ 2 * ‖B - A‖ := by
          rw [l2_opNorm_conjTranspose, l2_opNorm_conjTranspose, sq, mul_comm]
  calc ‖-(B.pinv * (B - A) * A.pinv) +
          B.pinv * B.pinvᴴ * (B - A)ᴴ * (1 - A * A.pinv) +
          (1 - B.pinv * B) * (B - A)ᴴ * A.pinvᴴ * A.pinv‖
      ≤ ‖-(B.pinv * (B - A) * A.pinv) +
          B.pinv * B.pinvᴴ * (B - A)ᴴ * (1 - A * A.pinv)‖ +
          ‖(1 - B.pinv * B) * (B - A)ᴴ * A.pinvᴴ * A.pinv‖ := norm_add_le _ _
    _ ≤ (‖-(B.pinv * (B - A) * A.pinv)‖ +
          ‖B.pinv * B.pinvᴴ * (B - A)ᴴ * (1 - A * A.pinv)‖) +
          ‖(1 - B.pinv * B) * (B - A)ᴴ * A.pinvᴴ * A.pinv‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ ((‖B.pinv‖ * ‖A.pinv‖) * ‖B - A‖ + ‖B.pinv‖ ^ 2 * ‖B - A‖) +
          ‖A.pinv‖ ^ 2 * ‖B - A‖ := add_le_add (add_le_add ht1 ht2) ht3
    _ = (‖B.pinv‖ * ‖A.pinv‖ + ‖B.pinv‖ ^ 2 + ‖A.pinv‖ ^ 2) * ‖B - A‖ := by ring

/-- Wedin's pseudoinverse perturbation bound expressed via `Matrix.minPosSingularValue`. -/
theorem l2_opNorm_pinv_sub_pinv_le_minPosSingularValue (A B : Matrix m n 𝕜) :
    ‖B.pinv - A.pinv‖ ≤
      ((B.minPosSingularValue)⁻¹ * (A.minPosSingularValue)⁻¹ +
        (B.minPosSingularValue)⁻¹ ^ 2 + (A.minPosSingularValue)⁻¹ ^ 2) * ‖B - A‖ := by
  simpa only [l2_opNorm_pinv] using l2_opNorm_pinv_sub_pinv_le A B

omit [DecidableEq m] in
/-- **Weyl rank lower bound**: if `A ≠ 0` and `‖B - A‖ < A.minPosSingularValue`, then
`A.rank ≤ B.rank`. -/
theorem rank_le_of_l2_opNorm_sub_lt_minPosSingularValue {A B : Matrix m n 𝕜} (hA : A ≠ 0)
    (hpert : ‖B - A‖ < A.minPosSingularValue) : A.rank ≤ B.rank := by
  have hr := rank_pos_of_ne_zero hA
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    A.toEuclideanLin B.toEuclideanLin (A.rank - 1)
  rw [norm_toCLM_toEuclideanLin_sub, ← minPosSingularValue_def] at hweyl
  have hlt : A.minPosSingularValue - B.toEuclideanLin.singularValues (A.rank - 1) <
      A.minPosSingularValue := (abs_lt.mp (hweyl.trans_lt hpert)).2
  have hpos : 0 < B.toEuclideanLin.singularValues (A.rank - 1) := by linarith
  rw [LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← B.rank_eq_finrank_range_toEuclideanLin] at hpos
  omega

omit [DecidableEq m] in
/-- **Same-rank Weyl singular-value stability**: if `A ≠ 0`, `B.rank ≤ A.rank`, and
`‖B - A‖ < A.minPosSingularValue`, then `B.rank = A.rank` and
`A.minPosSingularValue - ‖B - A‖ ≤ B.minPosSingularValue`. -/
theorem sub_le_minPosSingularValue_of_rank_le_of_l2_opNorm_sub_lt {A B : Matrix m n 𝕜}
    (hA : A ≠ 0) (hrank : B.rank ≤ A.rank) (hpert : ‖B - A‖ < A.minPosSingularValue) :
    B.rank = A.rank ∧ A.minPosSingularValue - ‖B - A‖ ≤ B.minPosSingularValue := by
  have heq : B.rank = A.rank :=
    le_antisymm hrank (rank_le_of_l2_opNorm_sub_lt_minPosSingularValue hA hpert)
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    A.toEuclideanLin B.toEuclideanLin (A.rank - 1)
  rw [norm_toCLM_toEuclideanLin_sub] at hweyl
  have hsub : A.minPosSingularValue - B.minPosSingularValue ≤ ‖B - A‖ := by
    rw [minPosSingularValue_def, minPosSingularValue_def, heq]
    exact (abs_le.mp hweyl).2
  exact ⟨heq, by linarith⟩

/-- **Same-rank pseudoinverse norm bound**: if `A ≠ 0`, `B.rank ≤ A.rank`, and
`‖B - A‖ < A.minPosSingularValue`, then `‖B.pinv‖ ≤ (A.minPosSingularValue - ‖B - A‖)⁻¹`. -/
theorem l2_opNorm_pinv_le_of_rank_le_of_l2_opNorm_sub_lt {A B : Matrix m n 𝕜}
    (hA : A ≠ 0) (hrank : B.rank ≤ A.rank) (hpert : ‖B - A‖ < A.minPosSingularValue) :
    ‖B.pinv‖ ≤ (A.minPosSingularValue - ‖B - A‖)⁻¹ := by
  obtain ⟨_, hmin⟩ := sub_le_minPosSingularValue_of_rank_le_of_l2_opNorm_sub_lt hA hrank hpert
  rw [l2_opNorm_pinv]
  exact inv_anti₀ (sub_pos.mpr hpert) hmin

/-- **Explicit constant-rank Wedin perturbation bound**: if `A ≠ 0`, `B.rank ≤ A.rank`, and
`‖B - A‖ < A.minPosSingularValue`, then
`‖B.pinv - A.pinv‖ ≤ (c * a + c ^ 2 + a ^ 2) * ‖B - A‖` where
`a = (A.minPosSingularValue)⁻¹` and `c = (A.minPosSingularValue - ‖B - A‖)⁻¹`. -/
theorem l2_opNorm_pinv_sub_pinv_le_of_rank_le_of_l2_opNorm_sub_lt {A B : Matrix m n 𝕜}
    (hA : A ≠ 0) (hrank : B.rank ≤ A.rank) (hpert : ‖B - A‖ < A.minPosSingularValue) :
    ‖B.pinv - A.pinv‖ ≤
      ((A.minPosSingularValue - ‖B - A‖)⁻¹ * (A.minPosSingularValue)⁻¹ +
        (A.minPosSingularValue - ‖B - A‖)⁻¹ ^ 2 + (A.minPosSingularValue)⁻¹ ^ 2) *
        ‖B - A‖ := by
  have hB := l2_opNorm_pinv_le_of_rank_le_of_l2_opNorm_sub_lt hA hrank hpert
  have hA_norm : ‖A.pinv‖ = (A.minPosSingularValue)⁻¹ := l2_opNorm_pinv A
  have hB_nn : 0 ≤ ‖B.pinv‖ := norm_nonneg _
  have hA_nn : 0 ≤ (A.minPosSingularValue)⁻¹ := inv_nonneg.mpr A.minPosSingularValue_nonneg
  have hbound : ‖B.pinv‖ * ‖A.pinv‖ + ‖B.pinv‖ ^ 2 + ‖A.pinv‖ ^ 2 ≤
      (A.minPosSingularValue - ‖B - A‖)⁻¹ * (A.minPosSingularValue)⁻¹ +
        (A.minPosSingularValue - ‖B - A‖)⁻¹ ^ 2 + (A.minPosSingularValue)⁻¹ ^ 2 := by
    rw [hA_norm]
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right hB hA_nn) (pow_le_pow_left₀ hB_nn hB 2)) le_rfl
  exact (l2_opNorm_pinv_sub_pinv_le A B).trans
    (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))

end SpectralProjectorAndWedin

section ContinuityStratum

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- **Continuity of `Matrix.pinv` on constant-rank strata**: for every `r : ℕ`, `A ↦ A.pinv` is
continuous on `{A : Matrix m n 𝕜 | A.rank = r}` in the standard product topology. -/
theorem continuousOn_pinv_rank_eq (r : ℕ) :
    ContinuousOn (Matrix.pinv : Matrix m n 𝕜 → Matrix n m 𝕜) {A | A.rank = r} := by
  classical
  open scoped Matrix.Norms.L2Operator in
  rw [Metric.continuousOn_iff]
  intro A hAr ε hε
  rcases eq_or_ne r 0 with rfl | hr0
  · refine ⟨1, one_pos, fun B hBr _ ↦ ?_⟩
    simpa [rank_eq_zero_iff.mp hAr, rank_eq_zero_iff.mp hBr, pinv_zero] using hε
  · have hA0 : A ≠ 0 := fun h ↦ hr0 (by simp [h] at hAr; exact hAr.symm)
    have hσ_pos : 0 < A.minPosSingularValue := minPosSingularValue_pos_iff.mpr hA0
    let C : ℝ := 7 * (A.minPosSingularValue)⁻¹ ^ 2
    have hC_pos : 0 < C := by positivity
    refine ⟨min (A.minPosSingularValue / 2) (ε / C),
      lt_min (half_pos hσ_pos) (div_pos hε hC_pos), fun B hBr hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    have hpert1 : ‖B - A‖ < A.minPosSingularValue / 2 := hdist.trans_le (min_le_left _ _)
    have hpert : ‖B - A‖ < A.minPosSingularValue := by linarith
    have hwedin := l2_opNorm_pinv_sub_pinv_le_of_rank_le_of_l2_opNorm_sub_lt hA0
      (by rw [hAr, hBr]) hpert
    have hhalf : A.minPosSingularValue / 2 ≤ A.minPosSingularValue - ‖B - A‖ := by linarith
    have hinv_le : (A.minPosSingularValue - ‖B - A‖)⁻¹ ≤ 2 * (A.minPosSingularValue)⁻¹ := by
      have h1 := inv_anti₀ (half_pos hσ_pos) hhalf
      rw [inv_div, div_eq_mul_inv] at h1
      linarith
    have hinv_nn : 0 ≤ (A.minPosSingularValue - ‖B - A‖)⁻¹ :=
      inv_nonneg.mpr (sub_pos.mpr hpert).le
    have hsq : (A.minPosSingularValue - ‖B - A‖)⁻¹ ^ 2 ≤
        4 * (A.minPosSingularValue)⁻¹ ^ 2 := by
      calc (A.minPosSingularValue - ‖B - A‖)⁻¹ ^ 2
          ≤ (2 * (A.minPosSingularValue)⁻¹) ^ 2 := pow_le_pow_left₀ hinv_nn hinv_le 2
        _ = 4 * (A.minPosSingularValue)⁻¹ ^ 2 := by ring
    have hmul : (A.minPosSingularValue - ‖B - A‖)⁻¹ * (A.minPosSingularValue)⁻¹ ≤
        2 * (A.minPosSingularValue)⁻¹ ^ 2 := by
      calc (A.minPosSingularValue - ‖B - A‖)⁻¹ * (A.minPosSingularValue)⁻¹
          ≤ (2 * (A.minPosSingularValue)⁻¹) * (A.minPosSingularValue)⁻¹ :=
            mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr hσ_pos.le)
        _ = 2 * (A.minPosSingularValue)⁻¹ ^ 2 := by ring
    have hcoeff :
        (A.minPosSingularValue - ‖B - A‖)⁻¹ * (A.minPosSingularValue)⁻¹ +
          (A.minPosSingularValue - ‖B - A‖)⁻¹ ^ 2 + (A.minPosSingularValue)⁻¹ ^ 2 ≤ C := by
      dsimp only [C]; linarith
    calc ‖B.pinv - A.pinv‖
        ≤ ((A.minPosSingularValue - ‖B - A‖)⁻¹ * (A.minPosSingularValue)⁻¹ +
            (A.minPosSingularValue - ‖B - A‖)⁻¹ ^ 2 + (A.minPosSingularValue)⁻¹ ^ 2) *
            ‖B - A‖ := hwedin
      _ ≤ C * ‖B - A‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
      _ < C * (ε / C) :=
          mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'

end ContinuityStratum

end WedinPerturbation

/-! ### 6. Concrete Finite-Dimensional Witnesses -/

section Witnesses

open scoped Matrix.Norms.L2Operator

/-- Full-row-rank `2 × 3` witness separating `minSingularValue = 0` from
`minPosSingularValue = 1 = Aᵀ.minSingularValue`, with explicit one-sided right inverse
`A * A.pinv = 1` (`A.pinv * A ≠ 1`) and exact spectral norms. -/
theorem pinv_fin_two_by_three_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![2, 0, 0], ![0, 1, 0]]
    A.rank = 2 ∧
      A.pinv = Matrix.of ![![(2 : ℝ)⁻¹, 0], ![0, 1], ![0, 0]] ∧
      A * A.pinv = 1 ∧
      A.pinv * A ≠ 1 ∧
      A.minSingularValue = 0 ∧
      A.minPosSingularValue = 1 ∧
      Aᵀ.minSingularValue = 1 ∧
      ‖A‖ = 2 ∧
      ‖A.pinv‖ = 1 ∧
      ‖A‖ * ‖A.pinv‖ = 2 := by
  intro A
  let G : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ)⁻¹, 0], ![0, 1], ![0, 0]]
  have hAG : A * G = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply, Fin.sum_univ_three]
  have hGA_herm : (G * A).IsHermitian := by
    refine IsHermitian.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply, Fin.sum_univ_two]
  have hpinv : A.pinv = G := pinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨by rw [hAG, Matrix.one_mul], by rw [Matrix.mul_assoc, hAG, Matrix.mul_one],
      hAG ▸ isHermitian_one, hGA_herm⟩
  have hGA_ne : A.pinv * A ≠ 1 := fun h ↦ by
    have h22 := congrFun (congrFun h 2) 2
    simp [hpinv, A, G, Matrix.mul_apply, Fin.sum_univ_two] at h22
  have hvec : Function.Injective A.vecMul := fun x y hxy ↦ by
    simpa only [vecMul_vecMul, hAG, vecMul_one] using congrArg (fun v : Fin 3 → ℝ ↦ v ᵥ* G) hxy
  have hrank : A.rank = 2 := by
    simpa only [Fintype.card_fin] using (rank_eq_card_iff_vecMul_injective A).mpr hvec
  have hmin0 : A.minSingularValue = 0 := by
    rw [minSingularValue_def, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← A.rank_eq_finrank_range_toEuclideanLin, hrank]
    simp
  have heig : ∀ k : Fin 3,
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin)
        (EuclideanSpace.basisFun (Fin 3) ℝ k) =
        (![4, 1, 0] k : ℝ) • EuclideanSpace.basisFun (Fin 3) ℝ k := by
    intro k
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
    ext j
    simp only [toEuclideanLin, toLpLin_apply, LinearMap.comp_apply, mulVec_mulVec,
      EuclideanSpace.basisFun_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_toLp]
    fin_cases k <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hanti : Antitone (![4, 1, 0] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hsv0 : A.toEuclideanLin.singularValues 0 = 2 := by
    have hsq := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      (EuclideanSpace.basisFun (Fin 3) ℝ) hanti heig 0
    rw [Fin.val_zero] at hsq
    exact (sq_eq_sq₀ (A.toEuclideanLin.singularValues_nonneg 0) (by norm_num)).mp
      (by simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq)
  have hsv1 : A.toEuclideanLin.singularValues 1 = 1 := by
    have hsq := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      (EuclideanSpace.basisFun (Fin 3) ℝ) hanti heig 1
    rw [Fin.val_one] at hsq
    exact (sq_eq_sq₀ (A.toEuclideanLin.singularValues_nonneg 1) zero_le_one).mp (by simpa using hsq)
  have hminPos : A.minPosSingularValue = 1 := by rw [minPosSingularValue_def, hrank]; exact hsv1
  have hTmin : Aᵀ.minSingularValue = 1 := by
    rw [← minPosSingularValue_eq_minSingularValue_transpose_of_vecMul_injective hvec, hminPos]
  have hnormA : ‖A‖ = 2 := by rw [l2_opNorm_eq_singularValues_zero, hsv0]
  have hnormP : ‖A.pinv‖ = 1 := by rw [l2_opNorm_pinv, hminPos, inv_one]
  exact ⟨hrank, hpinv, hpinv ▸ hAG, hGA_ne, hmin0, hminPos, hTmin, hnormA, hnormP,
    by rw [hnormA, hnormP, mul_one]⟩

/-- Rank-one singular `2 × 2` witness with `det A = 0`, `A.minPosSingularValue = 3`,
`‖A.pinv‖ = 3⁻¹`, and `‖A‖ * ‖A.pinv‖ = 1`. -/
theorem pinv_rank_one_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3, 0], ![0, 0]]
    A.det = 0 ∧
      A.rank = 1 ∧
      A.pinv = Matrix.of ![![(3 : ℝ)⁻¹, 0], ![0, 0]] ∧
      A.minPosSingularValue = 3 ∧
      ‖A‖ = 3 ∧
      ‖A.pinv‖ = 3⁻¹ ∧
      ‖A‖ * ‖A.pinv‖ = 1 := by
  intro A
  have hA_eq : A = diagonal ![3, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hdet : A.det = 0 := by simp [A, Matrix.det_fin_two]
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ)⁻¹, 0], ![0, 0]]
  have hG_eq : G = diagonal ![3⁻¹, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [G]
  have hAG : A * G = Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply, Fin.sum_univ_two]
  have hGA : G * A = Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, G, Matrix.mul_apply, Fin.sum_univ_two]
  have hHerm : (Matrix.of ![![(1 : ℝ), 0], ![0, 0]]).IsHermitian :=
    IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  have hpinv : A.pinv = G := pinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨by rw [hAG]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply,
        Fin.sum_univ_two],
      by rw [hGA]; ext i j; fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply,
        Fin.sum_univ_two],
      hAG ▸ hHerm, hGA ▸ hHerm⟩
  have hnormA : ‖A‖ = 3 := by
    rw [hA_eq, l2_opNorm_diagonal]
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by fin_cases i <;> norm_num)
      (by simpa using norm_le_pi_norm (![3, 0] : Fin 2 → ℝ) 0)
  have hnormG : ‖A.pinv‖ = 3⁻¹ := by
    rw [hpinv, hG_eq, l2_opNorm_diagonal]
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by fin_cases i <;> norm_num)
      (by simpa using norm_le_pi_norm (![(3 : ℝ)⁻¹, 0] : Fin 2 → ℝ) 0)
  have hminPos : A.minPosSingularValue = 3 := by
    have h := l2_opNorm_pinv A
    rw [hnormG] at h
    simpa using (congrArg Inv.inv h).symm
  have hrank : A.rank = 1 := by
    have hle : A.rank ≤ 2 := by simpa using A.rank_le_card_height
    have hne2 : A.rank ≠ 2 := fun h ↦ by
      have hu : IsUnit A :=
        mulVec_injective_iff_isUnit.mp ((rank_eq_card_iff_mulVec_injective A).mp (by simpa using h))
      exact ((isUnit_iff_isUnit_det A).mp hu).ne_zero hdet
    have hA0 : A ≠ 0 := fun h ↦ by simpa [A] using congrFun (congrFun h 0) 0
    have hpos : 0 < A.rank := rank_pos_of_ne_zero hA0
    omega
  exact ⟨hdet, hrank, hpinv, hminPos, hnormA, hnormG, by rw [hnormA, hnormG]; norm_num⟩

/-- Rank-jump discontinuity witness: for `A = diag(1, 0)` and `B(ε) = diag(1, ε)` (`ε ≠ 0`),
`‖B(ε) - A‖ = |ε|` while `‖B(ε).pinv - A.pinv‖ = |ε|⁻¹`. -/
theorem pinv_discontinuity_fin_two_witness {ε : ℝ} (hε : ε ≠ 0) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, ε]]
    ‖B - A‖ = |ε| ∧ ‖B.pinv - A.pinv‖ = |ε|⁻¹ := by
  intro A B
  have hA_eq : A = diagonal ![1, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hB_eq : B = diagonal ![1, ε] := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hHermDiag : ∀ d : Fin 2 → ℝ, (diagonal d).IsHermitian := fun d ↦
    IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  have hApinv : A.pinv = diagonal ![1, 0] := by
    rw [hA_eq]
    refine pinv_eq_iff_isMoorePenroseInverse.mpr
      ⟨by simp [diagonal_mul_diagonal], by simp [diagonal_mul_diagonal],
        by rw [diagonal_mul_diagonal]; exact hHermDiag _,
        by rw [diagonal_mul_diagonal]; exact hHermDiag _⟩
  have hBpinv : B.pinv = diagonal ![1, ε⁻¹] := by
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
    have hBR : B * diagonal ![1, ε⁻¹] = 1 := by
      rw [hB_eq, diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hε]
    have hBL : diagonal ![1, ε⁻¹] * B = 1 := by
      rw [hB_eq, diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hε]
    exact ⟨by rw [hBR, Matrix.one_mul], by rw [Matrix.mul_assoc, hBR, Matrix.mul_one],
      hBR ▸ isHermitian_one, hBL ▸ isHermitian_one⟩
  have hdiff1 : B - A = diagonal ![0, ε] := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  have hdiff2 : B.pinv - A.pinv = diagonal ![0, ε⁻¹] := by
    rw [hBpinv, hApinv]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨?_, ?_⟩
  · rw [hdiff1, l2_opNorm_diagonal]
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg (abs_nonneg ε)).mpr fun i ↦ by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm (![0, ε] : Fin 2 → ℝ) 1)
  · rw [hdiff2, l2_opNorm_diagonal, ← abs_inv]
    exact le_antisymm
      ((pi_norm_le_iff_of_nonneg (abs_nonneg ε⁻¹)).mpr fun i ↦ by fin_cases i <;> simp)
      (by simpa using norm_le_pi_norm (![0, ε⁻¹] : Fin 2 → ℝ) 1)

/-- Non-symmetric, non-involutive `2 × 2` real orthogonal rotation power witness:
`Q = ![![3/5, -4/5], ![4/5, 3/5]]` satisfies `Q ∈ orthogonalGroup (Fin 2) ℝ`, `Q ≠ Qᵀ`,
`Q ^ 2 ≠ 1`, `‖Q ^ k‖ = 1`, and `‖(Q ^ k).toEuclideanLin x‖ = ‖x‖` for all `k : ℕ`. -/
theorem orthogonal_rotation_pow_witness_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 : ℝ) / 5, -(4 / 5)], ![4 / 5, 3 / 5]]
    Q ∈ orthogonalGroup (Fin 2) ℝ ∧
      Q ≠ Qᵀ ∧
      Q ^ 2 ≠ 1 ∧
      ∀ k : ℕ,
        Q ^ k ∈ orthogonalGroup (Fin 2) ℝ ∧
          ‖Q ^ k‖ = 1 ∧
          ∀ x : EuclideanSpace ℝ (Fin 2), ‖(Q ^ k).toEuclideanLin x‖ = ‖x‖ := by
  intro Q
  have hQ : Q ∈ orthogonalGroup (Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hne_t : Q ≠ Qᵀ := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [Q] at h01
    norm_num at h01
  have hne_sq : Q ^ 2 ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [sq, Q, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  exact ⟨hQ, hne_t, hne_sq, fun k ↦
    ⟨pow_mem hQ k, l2_opNorm_pow_eq_one_of_mem_orthogonalGroup hQ k,
      fun x ↦ norm_toEuclideanLin_pow_of_mem_orthogonalGroup hQ k x⟩⟩

end Witnesses

end Matrix
