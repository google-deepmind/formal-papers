/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import PaperLib.Analysis.Matrix.SpectralStepsize
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Range Coercivity and Moore–Penrose Operator Norm via Smallest Positive Singular Values

Building on `ContinuousLinearMap.smallestNonzeroSingularValue`, `ContinuousLinearMap.moorePenrose`,
and `Matrix.minPosSingularValue`, this module establishes:

1. Exact identification of `A.toEuclideanLin.toContinuousLinearMap.smallestNonzeroSingularValue`
   with `A.minPosSingularValue`, together with conjugate-transpose invariance
   `Aᴴ.minPosSingularValue = A.minPosSingularValue`.
2. Adjoint and transpose coercivity on the range: `σ_min⁺(T) * ‖w‖ ≤ ‖T† w‖` for `w ∈ range T`,
   and `σ_min⁺(A) * ‖w‖ ≤ ‖Aᵀ w‖` for real rectangular matrices.
3. Exact range recovery `(T†)⁺ (T† w) = w` for `w ∈ range T` and the exact Moore–Penrose
   pseudoinverse operator norm `‖T⁺‖ = (σ_min⁺(T))⁻¹` (with `0⁻¹ = 0` at `T = 0`) for bounded
   operators, linear maps, and rectangular matrices.
4. A concrete rank-two `2 × 3` real matrix witness with singular values `3, 1, 0` demonstrating
   sharpness of the `(ker A)ᗮ` coercivity hypothesis.

## Main declarations

* `Matrix.smallestNonzeroSingularValue_toEuclideanLin`,
  `Matrix.minPosSingularValue_conjTranspose`: operator-to-matrix singular-value bridge and
  conjugate-transpose invariance.
* `ContinuousLinearMap.smallestNonzeroSingularValue_mul_norm_le_norm_adjoint_of_mem_range`,
  `Matrix.minPosSingularValue_mul_norm_le_norm_transpose_of_mem_range`: adjoint and real-transpose
  coercivity on the range.
* `ContinuousLinearMap.moorePenrose_adjoint_apply_of_mem_range`,
  `LinearMap.moorePenroseInverse_adjoint_apply_of_mem_range`,
  `Matrix.moorePenroseInverse_transpose_apply_of_mem_range`: exact range recovery via the adjoint
  or transpose Moore–Penrose pseudoinverse.
* `ContinuousLinearMap.norm_moorePenrose_apply_le`,
  `ContinuousLinearMap.opNorm_moorePenrose`,
  `LinearMap.norm_moorePenroseInverse_apply_le`,
  `LinearMap.opNorm_moorePenroseInverse`,
  `Matrix.norm_moorePenroseInverse_toEuclideanLin_apply_le`,
  `Matrix.opNorm_moorePenroseInverse_toEuclideanLin`,
  `Matrix.norm_moorePenroseInverse_transpose_apply_le`: pointwise and exact operator-norm formulas
  for the Moore–Penrose pseudoinverse.
* `Matrix.exists_minPosSingularValue_fin_two_three_witness`: rank-two `2 × 3` real witness.

Following R. A. Horn and C. R. Johnson, *Matrix Analysis*,
2nd ed., Cambridge University Press, 2013, Section 7.3, and G. H. Golub and C. F. Van Loan,
*Matrix Computations*, 4th ed., Johns Hopkins University Press, 2013, Section 5.5.2:
* `Matrix.smallestNonzeroSingularValue_toEuclideanLin`,
  `Matrix.minPosSingularValue_conjTranspose`.
*
  `ContinuousLinearMap.smallestNonzeroSingularValue_mul_norm_le_norm_adjoint_of_mem_range`,
  `Matrix.minPosSingularValue_mul_norm_le_norm_transpose_of_mem_range`.
*
  `ContinuousLinearMap.moorePenrose_adjoint_apply_of_mem_range`,
  `LinearMap.moorePenroseInverse_adjoint_apply_of_mem_range`,
  `Matrix.moorePenroseInverse_transpose_apply_of_mem_range`,
  `ContinuousLinearMap.norm_moorePenrose_apply_le`,
  `ContinuousLinearMap.opNorm_moorePenrose`,
  `LinearMap.norm_moorePenroseInverse_apply_le`,
  `LinearMap.opNorm_moorePenroseInverse`,
  `Matrix.norm_moorePenroseInverse_toEuclideanLin_apply_le`,
  `Matrix.opNorm_moorePenroseInverse_toEuclideanLin`,
  `Matrix.norm_moorePenroseInverse_transpose_apply_le`.
* `Matrix.exists_minPosSingularValue_fin_two_three_witness`.

## References

* Zhuoqing Zheng, Tao Liu, Xuyang Wu, *Primal-Dual Bundle Methods for Linear
  Equality-Constrained Problems*, arXiv:2511.14069 (2025) (source licensed under CC BY 4.0).
-/

public section

open Module InnerProductSpace

namespace Matrix

section Bridge

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The `ContinuousLinearMap.smallestNonzeroSingularValue` of `A.toEuclideanLin` coincides with
`A.minPosSingularValue`. -/
theorem smallestNonzeroSingularValue_toEuclideanLin (A : Matrix m n 𝕜) :
    A.toEuclideanLin.toContinuousLinearMap.smallestNonzeroSingularValue =
      A.minPosSingularValue := by
  rw [ContinuousLinearMap.smallestNonzeroSingularValue_def, Matrix.minPosSingularValue_def]
  have hto : A.toEuclideanLin.toContinuousLinearMap.toLinearMap = A.toEuclideanLin := rfl
  rw [hto, ← A.rank_eq_finrank_range_toEuclideanLin]
  split_ifs with hr
  · have hA0 : A = 0 := by
      rw [← LinearEquiv.map_eq_zero_iff Matrix.toEuclideanLin, ← LinearMap.range_eq_bot,
        ← Submodule.finrank_eq_zero, ← A.rank_eq_finrank_range_toEuclideanLin]
      exact hr
    rw [hA0, map_zero, LinearMap.singularValues_zero, zero_apply]
  · rfl

end Bridge

section ConjTranspose

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A matrix and its conjugate transpose have the same smallest positive singular value. -/
private theorem minPosSingularValue_conjTranspose (A : Matrix m n 𝕜) :
    Aᴴ.minPosSingularValue = A.minPosSingularValue := by
  rw [← smallestNonzeroSingularValue_toEuclideanLin,
    ← smallestNonzeroSingularValue_toEuclideanLin]
  have hadj : Aᴴ.toEuclideanLin.toContinuousLinearMap =
      A.toEuclideanLin.toContinuousLinearMap.adjoint := by
    apply ContinuousLinearMap.ext
    intro x
    refine ext_inner_right 𝕜 fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change inner 𝕜 (Aᴴ.toEuclideanLin x) y = inner 𝕜 x (A.toEuclideanLin y)
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  rw [hadj, ContinuousLinearMap.smallestNonzeroSingularValue_adjoint]

end ConjTranspose

end Matrix

namespace ContinuousLinearMap

section Coercivity

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [CompleteSpace F]

/-- **Adjoint coercivity on the range.** On `T.range`, the Hilbert-space adjoint `T.adjoint`
stretches every vector by at least `T.smallestNonzeroSingularValue`. -/
theorem smallestNonzeroSingularValue_mul_norm_le_norm_adjoint_of_mem_range (T : E →L[𝕜] F)
    {w : F} (hw : w ∈ T.range) :
    T.smallestNonzeroSingularValue * ‖w‖ ≤ ‖T.adjoint w‖ := by
  obtain ⟨x, rfl⟩ := hw
  have hx : T x ∈ (LinearMap.ker T.adjoint.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    rw [LinearMap.mem_ker, coe_coe] at hz
    rw [← adjoint_inner_left, hz, inner_zero_left]
  simpa only [smallestNonzeroSingularValue_adjoint, coe_coe] using
    T.adjoint.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hx

end Coercivity

section HilbertMoorePenrose

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- **Adjoint Moore–Penrose recovery on the range.** For a closed-range bounded operator `T`,
applying the Moore–Penrose pseudoinverse of `T.adjoint` to `T.adjoint w` recovers any
`w ∈ T.range`. -/
theorem moorePenrose_adjoint_apply_of_mem_range (T : H₁ →L[𝕜] H₂)
    (hT : IsClosed (T.range : Set H₂)) {w : H₂} (hw : w ∈ T.range) :
    T.adjoint.moorePenrose (T.isClosed_range_adjoint_of_isClosed_range hT) (T.adjoint w) = w := by
  have : CompleteSpace T.range := hT.completeSpace_coe
  have hsymm : (T ∘L T.moorePenrose hT).adjoint = T ∘L T.moorePenrose hT := by
    rw [T.comp_moorePenrose_eq_starProjection_range hT]
    exact ((eq_adjoint_iff _ _).mpr fun x y ↦ T.range.starProjection_isSymmetric x y).symm
  calc T.adjoint.moorePenrose (T.isClosed_range_adjoint_of_isClosed_range hT) (T.adjoint w)
      = ((T.moorePenrose hT).adjoint ∘L T.adjoint) w := by
        rw [T.moorePenrose_adjoint hT, comp_apply]
    _ = (T ∘L T.moorePenrose hT).adjoint w := by rw [← adjoint_comp]
    _ = (T ∘L T.moorePenrose hT) w := by rw [hsymm]
    _ = w := by
        rw [T.comp_moorePenrose_eq_starProjection_range hT,
          Submodule.starProjection_eq_self_iff.mpr hw]

end HilbertMoorePenrose

section FiniteDimMoorePenrose

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [CompleteSpace F]

/-- Pointwise operator-norm bound for the bounded Moore–Penrose pseudoinverse:
`‖T.moorePenrose hT y‖ ≤ (T.smallestNonzeroSingularValue)⁻¹ * ‖y‖` for every `y : F`. -/
theorem norm_moorePenrose_apply_le (T : E →L[𝕜] F) (hT : IsClosed (T.range : Set F)) (y : F) :
    ‖T.moorePenrose hT y‖ ≤ (T.smallestNonzeroSingularValue)⁻¹ * ‖y‖ := by
  rcases eq_or_ne T 0 with rfl | hT0
  · have hy : y ∈ (0 : E →L[𝕜] F).rangeᗮ := by simp
    rw [(0 : E →L[𝕜] F).moorePenrose_apply_of_mem_orthogonal_range hT hy, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr (smallestNonzeroSingularValue_nonneg _)) (norm_nonneg y)
  · have hσ : 0 < T.smallestNonzeroSingularValue := T.smallestNonzeroSingularValue_pos_iff.mpr hT0
    have hmem : T.moorePenrose hT y ∈ (LinearMap.ker T.toLinearMap)ᗮ :=
      T.moorePenrose_apply_mem_ker_orthogonal hT y
    have hcoerc := T.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hmem
    have : CompleteSpace T.range := hT.completeSpace_coe
    have hproj : ‖T (T.moorePenrose hT y)‖ ≤ ‖y‖ := by
      rw [T.apply_moorePenrose_eq_starProjection hT y]
      exact T.range.norm_starProjection_apply_le y
    exact (le_inv_mul_iff₀ hσ).mpr (hcoerc.trans hproj)

/-- **Operator norm of the bounded Moore–Penrose pseudoinverse.** For every bounded linear map
`T : E →L[𝕜] F` between finite-dimensional inner product spaces,
`‖T.moorePenrose hT‖ = (T.smallestNonzeroSingularValue)⁻¹` (with `0⁻¹ = 0` at `T = 0`). -/
theorem opNorm_moorePenrose (T : E →L[𝕜] F) (hT : IsClosed (T.range : Set F)) :
    ‖T.moorePenrose hT‖ = (T.smallestNonzeroSingularValue)⁻¹ := by
  apply le_antisymm
  · exact opNorm_le_bound _ (inv_nonneg.mpr T.smallestNonzeroSingularValue_nonneg)
      (T.norm_moorePenrose_apply_le hT)
  · rcases eq_or_ne T 0 with rfl | hT0
    · simp
    · have hσ : 0 < T.smallestNonzeroSingularValue :=
        T.smallestNonzeroSingularValue_pos_iff.mpr hT0
      obtain ⟨v, hv_mem, hv_norm, hv_eq⟩ :=
        T.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hT0
      have hTv : T.moorePenrose hT (T v) = v := by
        have hcomp := DFunLike.congr_fun
          (T.moorePenrose_comp_eq_starProjection_ker_orthogonal hT) v
        simpa only [comp_apply, Submodule.starProjection_eq_self_iff.mpr hv_mem] using hcomp
      have hbound : 1 ≤ ‖T.moorePenrose hT‖ * T.smallestNonzeroSingularValue := by
        calc (1 : ℝ) = ‖v‖ := hv_norm.symm
          _ = ‖T.moorePenrose hT (T v)‖ := by rw [hTv]
          _ ≤ ‖T.moorePenrose hT‖ * ‖T v‖ := (T.moorePenrose hT).le_opNorm (T v)
          _ = ‖T.moorePenrose hT‖ * T.smallestNonzeroSingularValue := by rw [hv_eq]
      exact (inv_le_iff_one_le_mul₀ hσ).mpr hbound

end FiniteDimMoorePenrose

end ContinuousLinearMap

namespace LinearMap

section MoorePenrose

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Adjoint Moore–Penrose recovery on the range.** Applying `(adjoint T).moorePenroseInverse` to
`adjoint T w` recovers any `w ∈ LinearMap.range T`. -/
theorem moorePenroseInverse_adjoint_apply_of_mem_range (T : E →ₗ[𝕜] F) {w : F}
    (hw : w ∈ LinearMap.range T) :
    (adjoint T).moorePenroseInverse (adjoint T w) = w := by
  obtain ⟨x, rfl⟩ := hw
  have hsymm : adjoint (T ∘ₗ T.moorePenroseInverse) = T ∘ₗ T.moorePenroseInverse :=
    T.isMoorePenroseInverse_moorePenroseInverse.isSymmetric_comp.adjoint_eq
  calc (adjoint T).moorePenroseInverse (adjoint T (T x))
      = (adjoint T.moorePenroseInverse ∘ₗ adjoint T) (T x) := by
        rw [moorePenroseInverse_adjoint, comp_apply]
    _ = adjoint (T ∘ₗ T.moorePenroseInverse) (T x) := by rw [← adjoint_comp]
    _ = (T ∘ₗ T.moorePenroseInverse) (T x) := by rw [hsymm]
    _ = T x := T.isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply x

/-- Pointwise operator-norm bound for `LinearMap.moorePenroseInverse`:
`‖T.moorePenroseInverse y‖ ≤ (T.toContinuousLinearMap.smallestNonzeroSingularValue)⁻¹ * ‖y‖`. -/
theorem norm_moorePenroseInverse_apply_le (T : E →ₗ[𝕜] F) (y : F) :
    ‖T.moorePenroseInverse y‖ ≤
      (T.toContinuousLinearMap.smallestNonzeroSingularValue)⁻¹ * ‖y‖ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  have hTc : IsClosed (T.toContinuousLinearMap.range : Set F) :=
    Submodule.isClosed_of_finiteDimensional _
  have hmp : T.moorePenroseInverse y = T.toContinuousLinearMap.moorePenrose hTc y :=
    (DFunLike.congr_fun
      (T.toContinuousLinearMap.moorePenrose_eq_linearMap_moorePenroseInverse hTc) y).symm
  rw [hmp]
  exact T.toContinuousLinearMap.norm_moorePenrose_apply_le hTc y

/-- **Operator norm of `LinearMap.moorePenroseInverse`.** For every linear map `T : E →ₗ[𝕜] F`
between finite-dimensional inner product spaces,
`‖T.moorePenroseInverse.toContinuousLinearMap‖ =
(T.toContinuousLinearMap.smallestNonzeroSingularValue)⁻¹`. -/
theorem opNorm_moorePenroseInverse (T : E →ₗ[𝕜] F) :
    ‖T.moorePenroseInverse.toContinuousLinearMap‖ =
      (T.toContinuousLinearMap.smallestNonzeroSingularValue)⁻¹ := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  have hTc : IsClosed (T.toContinuousLinearMap.range : Set F) :=
    Submodule.isClosed_of_finiteDimensional _
  have hclm :
      T.moorePenroseInverse.toContinuousLinearMap = T.toContinuousLinearMap.moorePenrose hTc := by
    apply ContinuousLinearMap.ext
    intro y
    exact (DFunLike.congr_fun
      (T.toContinuousLinearMap.moorePenrose_eq_linearMap_moorePenroseInverse hTc) y).symm
  rw [hclm]
  exact T.toContinuousLinearMap.opNorm_moorePenrose hTc

end MoorePenrose

end LinearMap

namespace Matrix

section MoorePenrose

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Pointwise norm bound for the Moore–Penrose pseudoinverse of `A.toEuclideanLin`. -/
theorem norm_moorePenroseInverse_toEuclideanLin_apply_le (A : Matrix m n 𝕜)
    (y : EuclideanSpace 𝕜 m) :
    ‖A.toEuclideanLin.moorePenroseInverse y‖ ≤ (A.minPosSingularValue)⁻¹ * ‖y‖ := by
  rw [← smallestNonzeroSingularValue_toEuclideanLin]
  exact A.toEuclideanLin.norm_moorePenroseInverse_apply_le y

/-- Exact operator norm of the Moore–Penrose pseudoinverse of `A.toEuclideanLin`. -/
theorem opNorm_moorePenroseInverse_toEuclideanLin (A : Matrix m n 𝕜) :
    ‖A.toEuclideanLin.moorePenroseInverse.toContinuousLinearMap‖ =
      (A.minPosSingularValue)⁻¹ := by
  rw [← smallestNonzeroSingularValue_toEuclideanLin]
  exact A.toEuclideanLin.opNorm_moorePenroseInverse

end MoorePenrose

section RealTranspose

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- On `range A.toEuclideanLin`, `Aᵀ.toEuclideanLin` stretches every vector by at least
`A.minPosSingularValue`. -/
theorem minPosSingularValue_mul_norm_le_norm_transpose_of_mem_range {A : Matrix m n ℝ}
    {w : EuclideanSpace ℝ m} (hw : w ∈ LinearMap.range A.toEuclideanLin) :
    A.minPosSingularValue * ‖w‖ ≤ ‖Aᵀ.toEuclideanLin w‖ := by
  rw [← smallestNonzeroSingularValue_toEuclideanLin]
  have hadj : Aᵀ.toEuclideanLin w = A.toEuclideanLin.toContinuousLinearMap.adjoint w := by
    refine ext_inner_right ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change inner ℝ (Aᵀ.toEuclideanLin w) z = inner ℝ w (A.toEuclideanLin z)
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left]
  rw [hadj]
  exact ContinuousLinearMap.smallestNonzeroSingularValue_mul_norm_le_norm_adjoint_of_mem_range
    _ hw

/-- Applying `Aᵀ.toEuclideanLin.moorePenroseInverse` to `Aᵀ.toEuclideanLin w` recovers any
`w ∈ range A.toEuclideanLin`. -/
theorem moorePenroseInverse_transpose_apply_of_mem_range {A : Matrix m n ℝ}
    {w : EuclideanSpace ℝ m} (hw : w ∈ LinearMap.range A.toEuclideanLin) :
    Aᵀ.toEuclideanLin.moorePenroseInverse (Aᵀ.toEuclideanLin w) = w := by
  rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]
  exact A.toEuclideanLin.moorePenroseInverse_adjoint_apply_of_mem_range hw

/-- Pointwise norm bound for the Moore–Penrose pseudoinverse of `Aᵀ.toEuclideanLin` in terms of
`A.minPosSingularValue`. -/
theorem norm_moorePenroseInverse_transpose_apply_le (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖Aᵀ.toEuclideanLin.moorePenroseInverse x‖ ≤ (A.minPosSingularValue)⁻¹ * ‖x‖ := by
  rw [← minPosSingularValue_transpose A]
  exact Aᵀ.norm_moorePenroseInverse_toEuclideanLin_apply_le x

end RealTranspose

section Witness

private def rectSingularWitnessMatrix : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
    if i.val = 0 ∧ j.val = 0 then 3 else if i.val = 1 ∧ j.val = 1 then 1 else 0

private theorem singularValues_rectSingularWitnessMatrix :
    rectSingularWitnessMatrix.toEuclideanLin.singularValues 0 = 3 ∧
      rectSingularWitnessMatrix.toEuclideanLin.singularValues 1 = 1 ∧
      rectSingularWitnessMatrix.toEuclideanLin.singularValues 2 = 0 := by
  set A := rectSingularWitnessMatrix
  set e := EuclideanSpace.basisFun (Fin 3) ℝ
  let μ : Fin 3 → ℝ := fun k ↦ if k.val = 0 then 9 else if k.val = 1 then 1 else 0
  have hμ : Antitone μ := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals norm_num [μ] at *
  have he : ∀ i : Fin 3,
      (LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin) (e i) = μ i • e i := by
    intro i
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
    ext j
    have h33 : (3 : ℝ) * 3 = 9 := by norm_num
    fin_cases i <;> fin_cases j <;>
      simp [A, rectSingularWitnessMatrix, Function.swap, e, μ, mulVec, dotProduct, h33]
  have h0 := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ he 0
  have h1 := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ he 1
  have h2 := A.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ he 2
  have hs0 : A.toEuclideanLin.singularValues 0 = 3 := by
    have hsq : A.toEuclideanLin.singularValues 0 ^ 2 = 3 ^ 2 := by
      change A.toEuclideanLin.singularValues ((0 : Fin 3) : ℕ) ^ 2 = 3 ^ 2
      rw [h0]
      norm_num [μ]
    exact (sq_eq_sq₀ (A.toEuclideanLin.singularValues_nonneg 0) (by norm_num)).mp hsq
  have hs1 : A.toEuclideanLin.singularValues 1 = 1 := by
    have hsq : A.toEuclideanLin.singularValues 1 ^ 2 = 1 ^ 2 := by
      change A.toEuclideanLin.singularValues ((1 : Fin 3) : ℕ) ^ 2 = 1 ^ 2
      rw [h1]
      norm_num [μ]
    exact (sq_eq_sq₀ (A.toEuclideanLin.singularValues_nonneg 1) (by norm_num)).mp hsq
  have hs2 : A.toEuclideanLin.singularValues 2 = 0 := by
    have hsq : A.toEuclideanLin.singularValues 2 ^ 2 = 0 := by
      change A.toEuclideanLin.singularValues ((2 : Fin 3) : ℕ) ^ 2 = 0
      rw [h2]
      norm_num [μ]
    exact sq_eq_zero_iff.mp hsq
  exact ⟨hs0, hs1, hs2⟩

open scoped Matrix.Norms.L2Operator in
/-- Concrete rectangular `2 × 3` real matrix witness with rank `2`, singular values `3, 1, 0`,
`minPosSingularValue = 1`, Euclidean operator norm `3`, Moore–Penrose operator norm `1`, and a
unit kernel vector demonstrating sharpness of the `(ker A.toEuclideanLin)ᗮ` hypothesis in
`Matrix.minPosSingularValue_mul_norm_le_of_mem_orthogonal_ker`. -/
theorem exists_minPosSingularValue_fin_two_three_witness :
    ∃ (A : Matrix (Fin 2) (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      A.rank = 2 ∧
      A.toEuclideanLin.singularValues 0 = 3 ∧
      A.toEuclideanLin.singularValues 1 = 1 ∧
      A.toEuclideanLin.singularValues 2 = 0 ∧
      A.minPosSingularValue = 1 ∧
      ‖A‖ = 3 ∧
      ‖A.toEuclideanLin.moorePenroseInverse.toContinuousLinearMap‖ = 1 ∧
      ‖x‖ = 1 ∧
      x ∈ LinearMap.ker A.toEuclideanLin ∧
      x ∉ (LinearMap.ker A.toEuclideanLin)ᗮ ∧
      ‖A.toEuclideanLin x‖ < A.minPosSingularValue * ‖x‖ := by
  let A := rectSingularWitnessMatrix
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let x : EuclideanSpace ℝ (Fin 3) := e 2
  obtain ⟨hs0, hs1, hs2⟩ := singularValues_rectSingularWitnessMatrix
  have hrank : finrank ℝ (LinearMap.range A.toEuclideanLin) = 2 := by
    by_contra hne
    rcases lt_trichotomy (finrank ℝ (LinearMap.range A.toEuclideanLin)) 2 with hlt | heq | hgt
    · have hle : finrank ℝ (LinearMap.range A.toEuclideanLin) ≤ 1 := by omega
      have : A.toEuclideanLin.singularValues 1 = 0 :=
        A.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr hle
      linarith
    · exact hne heq
    · have hpos : 0 < A.toEuclideanLin.singularValues 2 :=
        A.toEuclideanLin.singularValues_pos_iff_lt_finrank_range.mpr hgt
      linarith
  have hArank : A.rank = 2 := by rw [A.rank_eq_finrank_range_toEuclideanLin, hrank]
  have hmin : A.minPosSingularValue = 1 := by
    rw [Matrix.minPosSingularValue_def, hArank]
    exact hs1
  have hop : ‖A‖ = 3 := by
    rw [l2_opNorm_def, LinearEquiv.trans_apply,
      A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero, hs0]
  have hmp : ‖A.toEuclideanLin.moorePenroseInverse.toContinuousLinearMap‖ = 1 := by
    rw [A.opNorm_moorePenroseInverse_toEuclideanLin, hmin, inv_one]
  have hx_norm : ‖x‖ = 1 := e.norm_eq_one 2
  have hx_ker : x ∈ LinearMap.ker A.toEuclideanLin := by
    rw [LinearMap.mem_ker]
    ext i
    fin_cases i <;>
      simp [A, rectSingularWitnessMatrix, x, e, mulVec, dotProduct]
  have hx_not_orth : x ∉ (LinearMap.ker A.toEuclideanLin)ᗮ := by
    intro horth
    have h0 : inner ℝ x x = 0 :=
      (Submodule.mem_orthogonal (LinearMap.ker A.toEuclideanLin) x).mp horth x hx_ker
    rw [real_inner_self_eq_norm_sq, hx_norm] at h0
    norm_num at h0
  have hx_lt : ‖A.toEuclideanLin x‖ < A.minPosSingularValue * ‖x‖ := by
    rw [LinearMap.mem_ker.mp hx_ker, norm_zero, hmin, hx_norm, mul_one]
    exact zero_lt_one
  exact ⟨A, x, hArank, hs0, hs1, hs2, hmin, hop, hmp, hx_norm, hx_ker, hx_not_orth, hx_lt⟩

end Witness

end Matrix
