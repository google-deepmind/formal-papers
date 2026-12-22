module

public import Mathlib.Analysis.InnerProductSpace.NormDet

import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# The Linear Coarea Formula and Normal Gram Jacobian

This module develops the coordinate-free theory of the normal Gram operator `T ∘ₗ T†` and the
normal Jacobian `√(det (T ∘ₗ T†))` for linear maps `T : E →ₗ[ℝ] F` between finite-dimensional
real inner product spaces, constructs the canonical orthogonal restriction equivalence
`(ker T)ᗮ ≃ₗ[ℝ] F` for surjective `T`, proves matrix and determinant formulas (including the
Euclidean matrix identity `M * Mᵀ` in `EuclideanSpace.basisFun`), and derives the exact Linear
Coarea Formula in extended-valued Lebesgue (`lintegral`), measure (`volume` / `volume.real`),
and Bochner (`integral`) forms.

## Main declarations

- Normal Gram & Jacobian: `LinearMap.normalGram`, `LinearMap.normalGram_def`,
  `LinearMap.normalGram_apply`, `LinearMap.normalJacobian`, `LinearMap.normalJacobian_def`,
  `LinearMap.normalJacobian_eq_sqrt_det_normalGram`, `LinearMap.normalGram_zero`,
  `LinearMap.normalGram_id`, `LinearMap.normalGram_neg`, `LinearMap.normalGram_smul`,
  `LinearMap.isSymmetric_normalGram`, `LinearMap.inner_self_normalGram_eq_norm_sq`,
  `LinearMap.ker_normalGram`, `LinearMap.range_normalGram`, `LinearMap.normalJacobian_zero`,
  `LinearMap.normalJacobian_id`, `LinearMap.normalJacobian_of_subsingleton`,
  `LinearMap.normalJacobian_neg`, `LinearMap.normalJacobian_smul`,
  `LinearMap.normalJacobian_eq_normDet_adjoint`.
- Orthogonal restriction & matrices: `LinearMap.orthogonalRestrictionEquiv`,
  `LinearMap.orthogonalRestrictionEquiv_apply`, `LinearMap.apply_orthogonalRestrictionEquiv_symm`,
  `LinearMap.comp_adjoint_subtype_orthogonal_ker`, `LinearMap.det_comp_adjoint_eq_det_toMatrix_sq`,
  `LinearMap.det_normalGram_pos`, `LinearMap.normalJacobian_pos`,
  `LinearMap.det_normalGram_pos_iff`, `LinearMap.normalJacobian_pos_iff`,
  `LinearMap.toMatrix_normalGram`, `LinearMap.toMatrix_normalGram_basisFun`,
  `LinearMap.det_normalGram_euclideanSpace`, `LinearMap.normalJacobian_toEuclideanLin`.
- Linear Coarea Formulas: `MeasureTheory.map_coe_vadd_orthogonalRestrictionEquiv_symm`,
  `MeasureTheory.map_orthogonalRestrictionEquiv_volume`,
  `MeasureTheory.lintegral_eq_normalJacobian_inv_mul_lintegral_fiber`,
  `MeasureTheory.volume_eq_normalJacobian_inv_mul_lintegral_fiber`,
  `MeasureTheory.integrable_fiber_hausdorffMeasureReal_inter`,
  `MeasureTheory.volume_real_eq_normalJacobian_inv_mul_integral_fiber`,
  `MeasureTheory.ae_integrableOn_fiber`, `MeasureTheory.integrable_integral_fiber`,
  `MeasureTheory.integral_eq_normalJacobian_inv_smul_integral_fiber`,
  `MeasureTheory.integral_eq_normalJacobian_inv_mul_integral_fiber`.
- Witnesses: `LinearMap.witnessSurjectiveFinTwoToOne`,
  `LinearMap.normalJacobian_witnessSurjectiveFinTwoToOne`,
  `MeasureTheory.integral_witnessSurjectiveFinTwoToOne_eq`,
  `LinearMap.witnessNonSurjectiveFinOneToTwo`,
  `LinearMap.det_normalGram_witnessNonSurjectiveFinOneToTwo`,
  `LinearMap.witnessNonSurjectiveProjFinTwo`,
  `LinearMap.det_normalGram_witnessNonSurjectiveProjFinTwo`.

## References

* Quan-Hui Yang, Lilu Zhao, *Products of Two Integers Avoiding Perfect Powers*, arXiv:2608.11921
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Measure Module Set
open scoped ENNReal Matrix RealInnerProductSpace

/-! ### Section 1: The Normal Gram Operator and Normal Jacobian -/

namespace LinearMap

section NormalGram

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The normal Gram endomorphism `T ∘ₗ T.adjoint : F →ₗ[ℝ] F` of a linear map
`T : E →ₗ[ℝ] F`. -/
noncomputable def normalGram (T : E →ₗ[ℝ] F) : F →ₗ[ℝ] F :=
  T ∘ₗ T.adjoint

/-- Definitional unfolding of `LinearMap.normalGram`. -/
theorem normalGram_def (T : E →ₗ[ℝ] F) : T.normalGram = T ∘ₗ T.adjoint :=
  rfl

/-- Evaluation of `LinearMap.normalGram`. -/
@[simp, grind =]
theorem normalGram_apply (T : E →ₗ[ℝ] F) (y : F) : T.normalGram y = T (T.adjoint y) :=
  rfl

/-- The normal Jacobian `√(det (T ∘ₗ T.adjoint))` of a linear map `T : E →ₗ[ℝ] F`. -/
noncomputable def normalJacobian (T : E →ₗ[ℝ] F) : ℝ :=
  √(LinearMap.det (T ∘ₗ T.adjoint))

/-- Definitional unfolding of `LinearMap.normalJacobian`. -/
theorem normalJacobian_def (T : E →ₗ[ℝ] F) :
    T.normalJacobian = √(LinearMap.det (T ∘ₗ T.adjoint)) :=
  rfl

/-- Expressing `LinearMap.normalJacobian` in terms of `LinearMap.normalGram`. -/
theorem normalJacobian_eq_sqrt_det_normalGram (T : E →ₗ[ℝ] F) :
    T.normalJacobian = √(LinearMap.det T.normalGram) :=
  rfl

@[simp]
theorem normalGram_zero : (0 : E →ₗ[ℝ] F).normalGram = 0 := by
  simp [normalGram_def]

@[simp]
theorem normalGram_id : (LinearMap.id : E →ₗ[ℝ] E).normalGram = LinearMap.id := by
  simp [normalGram_def]

@[simp]
theorem normalGram_neg (T : E →ₗ[ℝ] F) : (-T).normalGram = T.normalGram := by
  simp [normalGram_def]

@[simp]
theorem normalGram_smul (c : ℝ) (T : E →ₗ[ℝ] F) :
    (c • T).normalGram = (c ^ 2) • T.normalGram := by
  ext y
  simp [normalGram_def, map_smul, smul_smul, sq]

/-- The normal Gram operator `T.normalGram` is symmetric. -/
theorem isSymmetric_normalGram (T : E →ₗ[ℝ] F) : T.normalGram.IsSymmetric :=
  isSymmetric_self_comp_adjoint T

/-- The quadratic form of `T.normalGram` equals `‖T.adjoint y‖ ^ 2`. -/
theorem inner_self_normalGram_eq_norm_sq (T : E →ₗ[ℝ] F) (y : F) :
    ⟪y, T.normalGram y⟫ = ‖T.adjoint y‖ ^ 2 := by
  rw [normalGram_apply, ← adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- The normal Gram operator `T.normalGram` is positive semidefinite. -/
theorem inner_self_normalGram_nonneg (T : E →ₗ[ℝ] F) (y : F) :
    0 ≤ ⟪y, T.normalGram y⟫ := by
  rw [inner_self_normalGram_eq_norm_sq]
  exact sq_nonneg _

/-- The kernel of `T.normalGram` equals the kernel of `T.adjoint` (and `T.rangeᗮ`). -/
theorem ker_normalGram (T : E →ₗ[ℝ] F) : T.normalGram.ker = T.adjoint.ker :=
  ker_self_comp_adjoint T

/-- The range of `T.normalGram` equals the range of `T`. -/
theorem range_normalGram (T : E →ₗ[ℝ] F) : T.normalGram.range = T.range :=
  range_self_comp_adjoint T

/-- `T.normalJacobian` is nonnegative. -/
theorem normalJacobian_nonneg (T : E →ₗ[ℝ] F) : 0 ≤ T.normalJacobian :=
  Real.sqrt_nonneg _

@[simp]
theorem normalJacobian_of_subsingleton [Subsingleton F] (T : E →ₗ[ℝ] F) :
    T.normalJacobian = 1 := by
  rw [normalJacobian_def, Subsingleton.elim (T ∘ₗ T.adjoint) LinearMap.id, det_id, Real.sqrt_one]

@[simp]
theorem normalJacobian_zero [Nontrivial F] : (0 : E →ₗ[ℝ] F).normalJacobian = 0 := by
  rw [normalJacobian_def, ← normalGram_def, normalGram_zero, det_zero,
    zero_pow Module.finrank_pos.ne', Real.sqrt_zero]

@[simp]
theorem normalJacobian_id : (LinearMap.id : E →ₗ[ℝ] E).normalJacobian = 1 := by
  rw [normalJacobian_def, ← normalGram_def, normalGram_id, det_id, Real.sqrt_one]

@[simp]
theorem normalJacobian_neg (T : E →ₗ[ℝ] F) : (-T).normalJacobian = T.normalJacobian := by
  rw [normalJacobian_def, ← normalGram_def, normalGram_neg, normalJacobian_eq_sqrt_det_normalGram]

@[simp]
theorem normalJacobian_smul (c : ℝ) (T : E →ₗ[ℝ] F) :
    (c • T).normalJacobian = |c| ^ Module.finrank ℝ F * T.normalJacobian := by
  rw [normalJacobian_def, ← normalGram_def, normalGram_smul, det_smul,
    show (c ^ 2) ^ Module.finrank ℝ F = (|c| ^ Module.finrank ℝ F) ^ 2 by
      rw [← sq_abs c, ← pow_mul, mul_comm 2, pow_mul],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    normalJacobian_eq_sqrt_det_normalGram]

/-- `T.normalJacobian` coincides with the norm determinant `T.adjoint.normDet` of the adjoint. -/
theorem normalJacobian_eq_normDet_adjoint (T : E →ₗ[ℝ] F) :
    T.normalJacobian = T.adjoint.normDet := by
  have hsq := T.adjoint.normDet_sq
  simp only [RCLike.ofReal_real_eq_id, id_eq, adjoint_adjoint] at hsq
  rw [normalJacobian_def, ← hsq, Real.sqrt_sq T.adjoint.normDet_nonneg]

end NormalGram

/-! ### Section 2: Orthogonal Restriction, Determinant Positivity, and Matrices -/

section OrthogonalRestriction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A surjective linear map `T : E →ₗ[ℝ] F` restricts to a linear equivalence from `(ker T)ᗮ`
onto `F`. -/
noncomputable def orthogonalRestrictionEquiv [AddCommGroup F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) : (LinearMap.ker T)ᗮ ≃ₗ[ℝ] F :=
  LinearEquiv.ofBijective (T ∘ₗ (LinearMap.ker T)ᗮ.subtype)
    ⟨by
      refine (injective_iff_map_eq_zero _).2 fun w hw ↦ Subtype.ext ?_
      have hk : (w : E) ∈ LinearMap.ker T := by simpa using hw
      exact inner_self_eq_zero.1 (Submodule.inner_right_of_mem_orthogonal hk w.property),
    fun y ↦ by
      obtain ⟨x, rfl⟩ := hT y
      refine ⟨⟨x - (LinearMap.ker T).starProjection x,
        (LinearMap.ker T).sub_starProjection_mem_orthogonal x⟩, ?_⟩
      simp only [comp_apply, Submodule.coe_subtype, map_sub]
      have hx : (LinearMap.ker T).starProjection x ∈ LinearMap.ker T :=
        Submodule.starProjection_apply_mem (LinearMap.ker T) x
      rw [mem_ker.1 hx, sub_zero]⟩

@[simp]
theorem orthogonalRestrictionEquiv_apply [AddCommGroup F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) (x : (LinearMap.ker T)ᗮ) :
    T.orthogonalRestrictionEquiv hT x = T x :=
  rfl

/-- As a linear map, `T.orthogonalRestrictionEquiv hT` is `T ∘ₗ (ker T)ᗮ.subtype`. -/
theorem toLinearMap_orthogonalRestrictionEquiv [AddCommGroup F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) :
    (T.orthogonalRestrictionEquiv hT : (LinearMap.ker T)ᗮ →ₗ[ℝ] F) =
      T ∘ₗ (LinearMap.ker T)ᗮ.subtype :=
  rfl

@[simp]
theorem apply_orthogonalRestrictionEquiv_symm [AddCommGroup F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) (y : F) :
    T ((T.orthogonalRestrictionEquiv hT).symm y : E) = y := by
  simpa only [orthogonalRestrictionEquiv_apply] using
    (T.orthogonalRestrictionEquiv hT).apply_symm_apply y

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Restricting `T` to `(ker T)ᗮ` does not change `T ∘ₗ T.adjoint`:
`(T ∘ₗ (ker T)ᗮ.subtype) ∘ₗ (T ∘ₗ (ker T)ᗮ.subtype).adjoint = T ∘ₗ T.adjoint`. -/
theorem comp_adjoint_subtype_orthogonal_ker (T : E →ₗ[ℝ] F) :
    (T ∘ₗ (LinearMap.ker T)ᗮ.subtype) ∘ₗ (T ∘ₗ (LinearMap.ker T)ᗮ.subtype).adjoint =
      T ∘ₗ T.adjoint := by
  ext y
  have hy : T.adjoint y ∈ (LinearMap.ker T)ᗮ := by
    rw [T.orthogonal_ker]
    exact LinearMap.mem_range_self _ y
  have hadj : (T ∘ₗ (LinearMap.ker T)ᗮ.subtype).adjoint y = ⟨T.adjoint y, hy⟩ := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [adjoint_inner_left]
    change ⟪y, T (w : E)⟫ = ⟪T.adjoint y, (w : E)⟫
    rw [← adjoint_inner_left]
  simp only [comp_apply, hadj, Submodule.coe_subtype]

/-- For surjective `T`, `T.normalGram` equals `T₀ ∘ₗ T₀.adjoint` where `T₀` is the orthogonal
restriction equivalence `(ker T)ᗮ ≃ₗ[ℝ] F`. -/
theorem normalGram_eq_orthogonalRestrictionEquiv_comp_adjoint (T : E →ₗ[ℝ] F)
    (hT : Function.Surjective T) :
    T.normalGram =
      (T.orthogonalRestrictionEquiv hT : (LinearMap.ker T)ᗮ →ₗ[ℝ] F) ∘ₗ
        (T.orthogonalRestrictionEquiv hT : (LinearMap.ker T)ᗮ →ₗ[ℝ] F).adjoint :=
  (T.comp_adjoint_subtype_orthogonal_ker).symm

/-- For orthonormal bases `bK` of `(ker T)ᗮ` and `bF` of `F`, the determinant of `T ∘ₗ T.adjoint`
equals `(det B) ^ 2`, where `B` is the matrix of `T ∘ₗ (ker T)ᗮ.subtype` in `bK` and `bF`. -/
theorem det_comp_adjoint_eq_det_toMatrix_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : E →ₗ[ℝ] F) (bK : OrthonormalBasis ι ℝ (LinearMap.ker T)ᗮ)
    (bF : OrthonormalBasis ι ℝ F) :
    LinearMap.det (T ∘ₗ T.adjoint) =
      ((T ∘ₗ (LinearMap.ker T)ᗮ.subtype).toMatrix bK.toBasis bF.toBasis).det ^ 2 := by
  let T₀ : (LinearMap.ker T)ᗮ →ₗ[ℝ] F := T ∘ₗ (LinearMap.ker T)ᗮ.subtype
  have hcomp : T ∘ₗ T.adjoint = T₀ ∘ₗ T₀.adjoint := T.comp_adjoint_subtype_orthogonal_ker.symm
  rw [hcomp, ← det_toMatrix bF.toBasis, toMatrix_comp bF.toBasis bK.toBasis bF.toBasis,
    toMatrix_adjoint bK bF, Matrix.det_mul, Matrix.det_conjTranspose]
  simp only [star_trivial, sq, T₀]

/-- Variant of `det_comp_adjoint_eq_det_toMatrix_sq` stated directly in terms of
`T.normalGram` and `T.orthogonalRestrictionEquiv hT`. -/
theorem det_normalGram_eq_det_toMatrix_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : E →ₗ[ℝ] F) (hT : Function.Surjective T)
    (bK : OrthonormalBasis ι ℝ (LinearMap.ker T)ᗮ) (bF : OrthonormalBasis ι ℝ F) :
    LinearMap.det T.normalGram =
      ((T.orthogonalRestrictionEquiv hT : (LinearMap.ker T)ᗮ →ₗ[ℝ] F).toMatrix
        bK.toBasis bF.toBasis).det ^ 2 :=
  T.det_comp_adjoint_eq_det_toMatrix_sq bK bF

/-- `LinearMap.det (T ∘ₗ T.adjoint)` is always nonnegative. -/
theorem det_normalGram_nonneg (T : E →ₗ[ℝ] F) : 0 ≤ LinearMap.det (T ∘ₗ T.adjoint) := by
  have hsq := T.adjoint.normDet_sq
  simp only [RCLike.ofReal_real_eq_id, id_eq, adjoint_adjoint] at hsq
  rw [← hsq]
  exact sq_nonneg _

/-- Squaring `T.normalJacobian` recovers `LinearMap.det (T ∘ₗ T.adjoint)`. -/
theorem normalJacobian_sq (T : E →ₗ[ℝ] F) :
    T.normalJacobian ^ 2 = LinearMap.det (T ∘ₗ T.adjoint) := by
  rw [normalJacobian_def, Real.sq_sqrt T.det_normalGram_nonneg]

/-- `0 < LinearMap.det (T ∘ₗ T.adjoint)` if and only if `T` is surjective. -/
theorem det_normalGram_pos_iff (T : E →ₗ[ℝ] F) :
    0 < LinearMap.det (T ∘ₗ T.adjoint) ↔ Function.Surjective T := by
  rw [← T.normalJacobian_sq, sq_pos_iff, ne_eq, normalJacobian_eq_normDet_adjoint,
    normDet_eq_zero_iff_ker_ne_bot, not_not, ← orthogonal_range,
    Submodule.orthogonal_eq_bot_iff, range_eq_top]

/-- For surjective `T`, `LinearMap.det (T ∘ₗ T.adjoint)` is strictly positive. -/
theorem det_normalGram_pos (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) :
    0 < LinearMap.det (T ∘ₗ T.adjoint) :=
  T.det_normalGram_pos_iff.mpr hT

/-- `0 < T.normalJacobian` if and only if `T` is surjective. -/
theorem normalJacobian_pos_iff (T : E →ₗ[ℝ] F) :
    0 < T.normalJacobian ↔ Function.Surjective T := by
  rw [normalJacobian_def, Real.sqrt_pos, T.det_normalGram_pos_iff]

/-- For surjective `T`, `T.normalJacobian` is strictly positive. -/
theorem normalJacobian_pos (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) :
    0 < T.normalJacobian :=
  T.normalJacobian_pos_iff.mpr hT

/-- `LinearMap.det (T ∘ₗ T.adjoint) = 0` if and only if `T` is not surjective. -/
theorem det_normalGram_eq_zero_iff (T : E →ₗ[ℝ] F) :
    LinearMap.det (T ∘ₗ T.adjoint) = 0 ↔ ¬ Function.Surjective T := by
  rw [← T.det_normalGram_pos_iff, not_lt, le_antisymm_iff, and_iff_left T.det_normalGram_nonneg]

end OrthogonalRestriction

section Matrices

/-- In orthonormal bases `bE` of `E` and `bF` of `F`, the matrix of `T ∘ₗ T.adjoint` equals
`M * Mᵀ` where `M` is the matrix of `T`. -/
theorem toMatrix_normalGram {ι κ E F : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (T : E →ₗ[ℝ] F) (bE : OrthonormalBasis ι ℝ E)
    (bF : OrthonormalBasis κ ℝ F) :
    (T ∘ₗ T.adjoint).toMatrix bF.toBasis bF.toBasis =
      T.toMatrix bE.toBasis bF.toBasis * (T.toMatrix bE.toBasis bF.toBasis)ᵀ := by
  rw [toMatrix_comp bF.toBasis bE.toBasis bF.toBasis, toMatrix_adjoint bE bF]
  rfl

/-- For `T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)`, the matrix of
`T ∘ₗ T.adjoint` in `EuclideanSpace.basisFun` equals `M * Mᵀ` where `M` is the matrix of `T`. -/
theorem toMatrix_normalGram_basisFun {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    (T ∘ₗ T.adjoint).toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis =
      T.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis *
        (T.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis)ᵀ :=
  T.toMatrix_normalGram (EuclideanSpace.basisFun (Fin n) ℝ) (EuclideanSpace.basisFun (Fin m) ℝ)

/-- Determinant of `T ∘ₗ T.adjoint` on Euclidean spaces in terms of `M * Mᵀ`. -/
theorem det_normalGram_euclideanSpace {n m : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) :
    LinearMap.det (T ∘ₗ T.adjoint) =
      (T.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis *
        (T.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin m) ℝ).toBasis)ᵀ).det := by
  rw [← det_toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis, toMatrix_normalGram_basisFun]

/-- The normal Jacobian of the linear map induced by a real `m × n` matrix `M` is
`√(M * Mᵀ).det`. -/
theorem normalJacobian_toEuclideanLin {n m : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.toEuclideanLin M :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).normalJacobian =
      √(M * Mᵀ).det := by
  rw [normalJacobian_def, det_normalGram_euclideanSpace,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

end Matrices

end LinearMap

/-! ### Section 3: The Linear Coarea Formula -/

namespace LinearMap

section AffineFiber

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- For a surjective linear map `T : E →ₗ[ℝ] F` and `y : F`, the fiber `T ⁻¹' {y}` is the affine
subspace obtained by translating `LinearMap.ker T` by `(T.orthogonalRestrictionEquiv hT).symm y`. -/
theorem preimage_singleton_eq_affineSubspace (T : E →ₗ[ℝ] F) (hT : Function.Surjective T)
    (y : F) :
    (AffineSubspace.mk' ((T.orthogonalRestrictionEquiv hT).symm y : E) (LinearMap.ker T) :
      Set E) = T ⁻¹' {y} := by
  ext x
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
    map_sub, apply_orthogonalRestrictionEquiv_symm, sub_eq_zero, mem_preimage, mem_singleton_iff]

end AffineFiber

end LinearMap

namespace MeasureTheory

section AffineVolume

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma fiber_translation_isometry {F : Type*} [AddCommGroup F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) (y : F) :
    Isometry (fun a : LinearMap.ker T ↦
      ((T.orthogonalRestrictionEquiv hT).symm y : E) + (a : E)) :=
  (isometry_add_left _).comp isometry_subtypeVal

variable [MeasurableSpace E] [BorelSpace E] [AddCommGroup F] [Module ℝ F]

private lemma measurableEmbedding_fiberTranslation (T : E →ₗ[ℝ] F) (hT : Function.Surjective T)
    (y : F) :
    MeasurableEmbedding (fun a : LinearMap.ker T ↦
      ((T.orthogonalRestrictionEquiv hT).symm y : E) + (a : E)) :=
  (fiber_translation_isometry T hT y).isClosedEmbedding.measurableEmbedding

/-- Pushing forward volume on `LinearMap.ker T` by translation along
`(T.orthogonalRestrictionEquiv hT).symm y` equals the `finrank ℝ (ker T)`-dimensional Euclidean
Hausdorff measure restricted to the fiber `T ⁻¹' {y}`. -/
theorem map_coe_vadd_orthogonalRestrictionEquiv_symm (T : E →ₗ[ℝ] F)
    (hT : Function.Surjective T) (y : F) :
    Measure.map (fun a : LinearMap.ker T ↦
        ((T.orthogonalRestrictionEquiv hT).symm y : E) + (a : E))
        (volume : Measure (LinearMap.ker T)) =
      μHE[Module.finrank ℝ (LinearMap.ker T)].restrict (T ⁻¹' {y}) := by
  let p : E := ((T.orthogonalRestrictionEquiv hT).symm y : E)
  let S : AffineSubspace ℝ E := AffineSubspace.mk' p (LinearMap.ker T)
  have hS_set : (S : Set E) = T ⁻¹' {y} := T.preimage_singleton_eq_affineSubspace hT y
  have : Nonempty S := ⟨⟨p, AffineSubspace.self_mem_mk' p (LinearMap.ker T)⟩⟩
  let q : S := ⟨p, AffineSubspace.self_mem_mk' p (LinearMap.ker T)⟩
  have hφ : Measurable (fun a : LinearMap.ker T ↦ p + (a : E)) :=
    (fiber_translation_isometry T hT y).continuous.measurable
  have hdir : S.direction = LinearMap.ker T := AffineSubspace.direction_mk' p (LinearMap.ker T)
  let d : S.direction ≃ₗᵢ[ℝ] LinearMap.ker T := LinearIsometryEquiv.ofEq _ _ hdir
  ext s hs
  rw [Measure.map_apply hφ hs, Measure.restrict_apply hs]
  have hpre : (fun v : S.direction ↦ ((v +ᵥ q : S) : E)) ⁻¹' s =
      d ⁻¹' ((fun a : LinearMap.ker T ↦ p + (a : E)) ⁻¹' s) := by
    ext v
    simp [d, q, vadd_eq_add, add_comm]
  have hvol := AffineSubspace.volume_preimage_coe_vadd S q s
  rw [hpre, d.measurePreserving.measure_preimage
    ((hs.preimage hφ).nullMeasurableSet), hS_set, hdir] at hvol
  exact hvol

private lemma lintegral_fiber_eq_lintegral_ker (T : E →ₗ[ℝ] F) (hT : Function.Surjective T)
    (y : F) (g : E → ℝ≥0∞) :
    ∫⁻ z in T ⁻¹' {y}, g z ∂μHE[Module.finrank ℝ (LinearMap.ker T)] =
      ∫⁻ a : LinearMap.ker T, g (((T.orthogonalRestrictionEquiv hT).symm y : E) + (a : E)) := by
  rw [← map_coe_vadd_orthogonalRestrictionEquiv_symm T hT y]
  exact (measurableEmbedding_fiberTranslation T hT y).lintegral_map g

private lemma integral_fiber_eq_integral_ker (T : E →ₗ[ℝ] F) (hT : Function.Surjective T)
    (y : F) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G) :
    ∫ z in T ⁻¹' {y}, f z ∂μHE[Module.finrank ℝ (LinearMap.ker T)] =
      ∫ a : LinearMap.ker T, f ((a : E) + ((T.orthogonalRestrictionEquiv hT).symm y : E)) := by
  rw [← map_coe_vadd_orthogonalRestrictionEquiv_symm T hT y]
  have hφ := measurableEmbedding_fiberTranslation T hT y
  convert hφ.integral_map (μ := (volume : Measure (LinearMap.ker T))) f using 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
  simp [add_comm]

private lemma integrableOn_fiber_iff (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) (y : F)
    {G : Type*} [NormedAddCommGroup G] {f : E → G} :
    IntegrableOn f (T ⁻¹' {y}) μHE[Module.finrank ℝ (LinearMap.ker T)] ↔
      Integrable (fun a : LinearMap.ker T ↦
        f ((a : E) + ((T.orthogonalRestrictionEquiv hT).symm y : E))) volume := by
  rw [IntegrableOn, ← map_coe_vadd_orthogonalRestrictionEquiv_symm T hT y]
  have hφ := measurableEmbedding_fiberTranslation T hT y
  convert hφ.integrable_map_iff (μ := (volume : Measure (LinearMap.ker T))) (g := f) using 1
  simp [Function.comp_def, add_comm]

end AffineVolume

section CoareaCore

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

private noncomputable def orthogonalIsometryEquivF (T : E →ₗ[ℝ] F)
    (hT : Function.Surjective T) : F ≃ₗᵢ[ℝ] (LinearMap.ker T)ᗮ :=
  have hdim : Module.finrank ℝ (LinearMap.ker T)ᗮ = Module.finrank ℝ F :=
    (T.orthogonalRestrictionEquiv hT).finrank_eq
  (stdOrthonormalBasis ℝ F).equiv
    ((stdOrthonormalBasis ℝ (LinearMap.ker T)ᗮ).reindex (finCongr hdim)) (Equiv.refl _)

private noncomputable def orthogonalComposite (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) :
    F →ₗ[ℝ] F :=
  (T.orthogonalRestrictionEquiv hT : (LinearMap.ker T)ᗮ →ₗ[ℝ] F) ∘ₗ
    (orthogonalIsometryEquivF T hT).toLinearIsometry.toLinearMap

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
private lemma abs_det_orthogonalComposite (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) :
    |(orthogonalComposite T hT).det| = T.normalJacobian := by
  let u := orthogonalIsometryEquivF T hT
  let T₀ : (LinearMap.ker T)ᗮ →ₗ[ℝ] F := T ∘ₗ (LinearMap.ker T)ᗮ.subtype
  have hu_adj : u.toLinearIsometry.toLinearMap ∘ₗ u.toLinearIsometry.toLinearMap.adjoint =
      LinearMap.id := by
    rw [show u.toLinearIsometry.toLinearMap.adjoint = u.symm.toLinearIsometry.toLinearMap from
      u.adjoint_toLinearMap_eq_symm]
    ext x
    simp
  have hff : orthogonalComposite T hT ∘ₗ (orthogonalComposite T hT).adjoint = T ∘ₗ T.adjoint := by
    change (T₀ ∘ₗ u.toLinearIsometry.toLinearMap) ∘ₗ
      (T₀ ∘ₗ u.toLinearIsometry.toLinearMap).adjoint = T ∘ₗ T.adjoint
    rw [LinearMap.adjoint_comp]
    calc (T₀ ∘ₗ u.toLinearIsometry.toLinearMap) ∘ₗ
          (u.toLinearIsometry.toLinearMap.adjoint ∘ₗ T₀.adjoint)
        = T₀ ∘ₗ (u.toLinearIsometry.toLinearMap ∘ₗ
            u.toLinearIsometry.toLinearMap.adjoint) ∘ₗ T₀.adjoint := by
          simp only [LinearMap.comp_assoc]
      _ = T₀ ∘ₗ T₀.adjoint := by rw [hu_adj, LinearMap.id_comp]
      _ = T ∘ₗ T.adjoint := T.comp_adjoint_subtype_orthogonal_ker
  have hdet : (orthogonalComposite T hT ∘ₗ (orthogonalComposite T hT).adjoint).det =
      (orthogonalComposite T hT).det ^ 2 := by
    let b := stdOrthonormalBasis ℝ F
    rw [LinearMap.det_comp, ← LinearMap.det_toMatrix b.toBasis (orthogonalComposite T hT).adjoint,
      LinearMap.toMatrix_adjoint b b, Matrix.det_conjTranspose, star_trivial,
      LinearMap.det_toMatrix, sq]
  rw [LinearMap.normalJacobian_def, ← hff, hdet, Real.sqrt_sq_eq_abs]

/-- Pushing forward Lebesgue volume on `(ker T)ᗮ` by `T.orthogonalRestrictionEquiv hT` scales
Lebesgue volume on `F` by `(LinearMap.normalJacobian T)⁻¹`. -/
theorem map_orthogonalRestrictionEquiv_volume (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) :
    Measure.map (T.orthogonalRestrictionEquiv hT) (volume : Measure (LinearMap.ker T)ᗮ) =
      ENNReal.ofReal (LinearMap.normalJacobian T)⁻¹ • (volume : Measure F) := by
  let e := T.orthogonalRestrictionEquiv hT
  let u := orthogonalIsometryEquivF T hT
  have hf_abs := abs_det_orthogonalComposite T hT
  have hf_det : (orthogonalComposite T hT).det ≠ 0 := by
    rw [← abs_ne_zero, hf_abs]
    exact (T.normalJacobian_pos hT).ne'
  have he_meas : Measurable (e : (LinearMap.ker T)ᗮ → F) :=
    (e : (LinearMap.ker T)ᗮ →ₗ[ℝ] F).continuous_of_finiteDimensional.measurable
  ext s hs
  rw [Measure.map_apply he_meas hs, smul_apply, smul_eq_mul,
    ← u.measurePreserving.measure_preimage (hs.preimage he_meas).nullMeasurableSet]
  change (volume : Measure F) (orthogonalComposite T hT ⁻¹' s) = _
  rw [Measure.addHaar_preimage_linearMap volume hf_det s, abs_inv, hf_abs]

/-- Pushing forward Lebesgue volume on `F` by `(T.orthogonalRestrictionEquiv hT).symm` scales
Lebesgue volume on `(ker T)ᗮ` by `LinearMap.normalJacobian T`. -/
theorem map_orthogonalRestrictionEquiv_symm_volume (T : E →ₗ[ℝ] F)
    (hT : Function.Surjective T) :
    Measure.map (T.orthogonalRestrictionEquiv hT).symm (volume : Measure F) =
      ENNReal.ofReal T.normalJacobian • (volume : Measure (LinearMap.ker T)ᗮ) := by
  let e := T.orthogonalRestrictionEquiv hT
  let u := orthogonalIsometryEquivF T hT
  have hes_meas : Measurable (e.symm : F → (LinearMap.ker T)ᗮ) :=
    (e.symm : F →ₗ[ℝ] (LinearMap.ker T)ᗮ).continuous_of_finiteDimensional.measurable
  ext t ht
  rw [Measure.map_apply hes_meas ht, smul_apply, smul_eq_mul]
  have himg : e.symm ⁻¹' t = orthogonalComposite T hT '' (u.symm '' t) := by
    ext y
    constructor
    · intro hy
      exact ⟨u.symm (e.symm y), ⟨e.symm y, hy, rfl⟩,
        by dsimp [orthogonalComposite, u, e]; simp⟩
    · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      dsimp [orthogonalComposite, u, e]
      simp only [LinearIsometryEquiv.apply_symm_apply, mem_preimage]
      change e.symm (e w) ∈ t
      rwa [e.symm_apply_apply]
  have hu_img : (u.symm '' t) = u ⁻¹' t := by
    ext z
    exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw,
      fun hz ↦ ⟨u z, hz, u.symm_apply_apply z⟩⟩
  rw [himg, Measure.addHaar_image_linearMap volume (orthogonalComposite T hT),
    abs_det_orthogonalComposite T hT, hu_img,
    u.measurePreserving.measure_preimage ht.nullMeasurableSet]

private noncomputable def orthogonalRestrictionMeasurableEquiv (T : E →ₗ[ℝ] F)
    (hT : Function.Surjective T) : (LinearMap.ker T)ᗮ ≃ᵐ F :=
  (T.orthogonalRestrictionEquiv hT).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private lemma quasiMeasurePreserving_orthogonalRestrictionEquiv_symm (T : E →ₗ[ℝ] F)
    (hT : Function.Surjective T) :
    QuasiMeasurePreserving (orthogonalRestrictionMeasurableEquiv T hT).symm volume volume := by
  refine ⟨(orthogonalRestrictionMeasurableEquiv T hT).symm.measurable.aemeasurable, ?_⟩
  change Measure.map (T.orthogonalRestrictionEquiv hT).symm volume ≪ volume
  rw [map_orthogonalRestrictionEquiv_symm_volume T hT]
  exact Measure.smul_absolutelyContinuous

/-- **The Linear Coarea Formula** (extended-valued Lebesgue integral form).
For a surjective linear map `T : E →ₗ[ℝ] F` and any a.e. measurable function `g : E → ℝ≥0∞`,
integrating `g` over `E` equals `(T.normalJacobian)⁻¹` times the iterated integral over `y : F`
of the `(finrank ℝ (ker T))`-dimensional Euclidean Hausdorff fiber integrals over `T ⁻¹' {y}`. -/
theorem lintegral_eq_normalJacobian_inv_mul_lintegral_fiber (T : E →ₗ[ℝ] F)
    (hT : Function.Surjective T) {g : E → ℝ≥0∞} (hg : AEMeasurable g volume) :
    ∫⁻ x : E, g x =
      ENNReal.ofReal (LinearMap.normalJacobian T)⁻¹ *
        ∫⁻ y : F, ∫⁻ z in T ⁻¹' {y}, g z ∂μHE[Module.finrank ℝ (LinearMap.ker T)] := by
  let e_meas := orthogonalRestrictionMeasurableEquiv T hT
  have hmap : Measure.map e_meas (volume : Measure (LinearMap.ker T)ᗮ) =
      ENNReal.ofReal (LinearMap.normalJacobian T)⁻¹ • (volume : Measure F) :=
    map_orthogonalRestrictionEquiv_volume T hT
  have hme := e_meas.measurableEmbedding.lintegral_map
    (μ := (volume : Measure (LinearMap.ker T)ᗮ))
    (fun y : F ↦ ∫⁻ a : LinearMap.ker T,
      g (((T.orthogonalRestrictionEquiv hT).symm y : E) + (a : E)))
  have he_symm (w : (LinearMap.ker T)ᗮ) :
      (T.orthogonalRestrictionEquiv hT).symm (e_meas w) = w :=
    (T.orthogonalRestrictionEquiv hT).symm_apply_apply w
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at hme
  simp_rw [he_symm] at hme
  simp_rw [lintegral_fiber_eq_lintegral_ker T hT]
  rw [Submodule.lintegral_eq_lintegral_lintegral_add (LinearMap.ker T) hg, ← hme]

/-- **The Linear Coarea Formula** (forward Jacobian form for `lintegral`). -/
theorem lintegral_fiber_eq_normalJacobian_mul_lintegral (T : E →ₗ[ℝ] F)
    (hT : Function.Surjective T) {g : E → ℝ≥0∞} (hg : AEMeasurable g volume) :
    ∫⁻ y : F, ∫⁻ z in T ⁻¹' {y}, g z ∂μHE[Module.finrank ℝ (LinearMap.ker T)] =
      ENNReal.ofReal T.normalJacobian * ∫⁻ x : E, g x := by
  have hpos : 0 < T.normalJacobian := T.normalJacobian_pos hT
  rw [lintegral_eq_normalJacobian_inv_mul_lintegral_fiber T hT hg, ← mul_assoc,
    ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul]

/-- For a Borel set `s : Set E` and surjective `T : E →ₗ[ℝ] F`, the fiber Hausdorff measure
`y ↦ μHE[finrank ℝ (ker T)] (s ∩ T ⁻¹' {y})` is measurable. -/
theorem measurable_fiber_hausdorffMeasure_inter (T : E →ₗ[ℝ] F) (hT : Function.Surjective T)
    {s : Set E} (hs : MeasurableSet s) :
    Measurable fun y : F ↦ μHE[Module.finrank ℝ (LinearMap.ker T)] (s ∩ T ⁻¹' {y}) := by
  have hfib (y : F) :
      μHE[Module.finrank ℝ (LinearMap.ker T)] (s ∩ T ⁻¹' {y}) =
        ∫⁻ a : LinearMap.ker T, s.indicator (1 : E → ℝ≥0∞)
          (((T.orthogonalRestrictionEquiv hT).symm y : E) + (a : E)) := by
    rw [← lintegral_fiber_eq_lintegral_ker T hT y (s.indicator (1 : E → ℝ≥0∞)),
      lintegral_indicator_one hs, Measure.restrict_apply hs]
  simp_rw [hfib]
  have hsymm_meas : Measurable (fun y : F ↦ ((T.orthogonalRestrictionEquiv hT).symm y : E)) :=
    ((T.orthogonalRestrictionEquiv hT).symm :
      F →ₗ[ℝ] (LinearMap.ker T)ᗮ).continuous_of_finiteDimensional.measurable.subtypeVal
  have hm : Measurable (fun q : F × LinearMap.ker T ↦
      s.indicator (1 : E → ℝ≥0∞)
        (((T.orthogonalRestrictionEquiv hT).symm q.1 : E) + (q.2 : E))) :=
    (measurable_one.indicator hs).comp
      ((hsymm_meas.comp measurable_fst).add measurable_snd.subtypeVal)
  exact hm.lintegral_prod_right'

private lemma volume_eq_normalJacobian_inv_mul_lintegral_fiber_of_measurableSet
    (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) {s : Set E} (hs : MeasurableSet s) :
    volume s =
      ENNReal.ofReal (LinearMap.normalJacobian T)⁻¹ *
        ∫⁻ y : F, μHE[Module.finrank ℝ (LinearMap.ker T)] (s ∩ T ⁻¹' {y}) := by
  have hind (y : F) :
      ∫⁻ z in T ⁻¹' {y}, s.indicator 1 z ∂μHE[Module.finrank ℝ (LinearMap.ker T)] =
        μHE[Module.finrank ℝ (LinearMap.ker T)] (s ∩ T ⁻¹' {y}) := by
    rw [lintegral_indicator_one hs, Measure.restrict_apply hs]
  simpa only [hind, lintegral_indicator_one hs] using
    lintegral_eq_normalJacobian_inv_mul_lintegral_fiber T hT
      (measurable_one.indicator hs).aemeasurable

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
private lemma ofReal_inv_normalJacobian_ne_zero (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) :
    ENNReal.ofReal (LinearMap.normalJacobian T)⁻¹ ≠ 0 := by
  simp [T.normalJacobian_pos hT]

/-- Almost every fiber of a Lebesgue-null set under a surjective linear map is Hausdorff-null. -/
theorem ae_fiber_hausdorffMeasure_inter_eq_zero (T : E →ₗ[ℝ] F) (hT : Function.Surjective T)
    {s : Set E} (hs : volume s = 0) :
    ∀ᵐ y : F, μHE[Module.finrank ℝ (LinearMap.ker T)] (s ∩ T ⁻¹' {y}) = 0 := by
  let t := toMeasurable (volume : Measure E) s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  have hco := volume_eq_normalJacobian_inv_mul_lintegral_fiber_of_measurableSet T hT ht
  have ht0 : volume t = 0 := by simpa only [t, measure_toMeasurable] using hs
  have hzero : ∫⁻ y : F, μHE[Module.finrank ℝ (LinearMap.ker T)] (t ∩ T ⁻¹' {y}) = 0 := by
    rw [ht0, eq_comm, mul_eq_zero] at hco
    exact hco.resolve_left (ofReal_inv_normalJacobian_ne_zero T hT)
  filter_upwards [(lintegral_eq_zero_iff
    (measurable_fiber_hausdorffMeasure_inter T hT ht)).mp hzero] with y hy
  exact measure_mono_null (inter_subset_inter_left _ (subset_toMeasurable volume s)) hy

private lemma ae_fiber_hausdorffMeasure_inter_eq_of_nullMeasurableSet (T : E →ₗ[ℝ] F)
    (hT : Function.Surjective T) {s t : Set E} (hts : t ⊆ s)
    (hut : volume (toMeasurable volume s \ t) = 0) :
    ∀ᵐ y : F, μHE[Module.finrank ℝ (LinearMap.ker T)] (s ∩ T ⁻¹' {y}) =
      μHE[Module.finrank ℝ (LinearMap.ker T)] (t ∩ T ⁻¹' {y}) := by
  filter_upwards [ae_fiber_hausdorffMeasure_inter_eq_zero T hT hut] with y hy
  refine le_antisymm ?_ (measure_mono (inter_subset_inter_left _ hts))
  calc μHE[Module.finrank ℝ (LinearMap.ker T)] (s ∩ T ⁻¹' {y})
      ≤ μHE[Module.finrank ℝ (LinearMap.ker T)]
          (t ∩ T ⁻¹' {y} ∪ (toMeasurable volume s \ t) ∩ T ⁻¹' {y}) := by
        refine measure_mono fun x ⟨hxs, hxy⟩ ↦ ?_
        by_cases hxt : x ∈ t
        · exact .inl ⟨hxt, hxy⟩
        · exact .inr ⟨⟨subset_toMeasurable _ _ hxs, hxt⟩, hxy⟩
    _ ≤ _ := (measure_union_le _ _).trans (by rw [hy, add_zero])

/-- For any Lebesgue null-measurable set `s`, the fiber Hausdorff measure
`y ↦ μHE[finrank ℝ (ker T)] (s ∩ T ⁻¹' {y})` is a.e. measurable. -/
theorem aemeasurable_fiber_hausdorffMeasure_inter (T : E →ₗ[ℝ] F) (hT : Function.Surjective T)
    {s : Set E} (hs : NullMeasurableSet s volume) :
    AEMeasurable (fun y : F ↦ μHE[Module.finrank ℝ (LinearMap.ker T)] (s ∩ T ⁻¹' {y})) volume := by
  obtain ⟨t, hts, ht, hst⟩ := hs.exists_measurable_subset_ae_eq
  have hut : volume (toMeasurable volume s \ t) = 0 :=
    (ae_eq_set.1 (hs.toMeasurable_ae_eq.trans hst.symm)).1
  exact (measurable_fiber_hausdorffMeasure_inter T hT ht).aemeasurable.congr
    ((ae_fiber_hausdorffMeasure_inter_eq_of_nullMeasurableSet T hT hts hut).mono
      fun _ hy ↦ hy.symm)

/-- **The Linear Coarea Formula** (Lebesgue volume of null-measurable sets).
For a surjective linear map `T : E →ₗ[ℝ] F` and a Lebesgue null-measurable set `s : Set E`,
`volume s` equals `(T.normalJacobian)⁻¹` times the integral over `y : F` of the fiber
Hausdorff measures `μHE[finrank ℝ (ker T)] (s ∩ T ⁻¹' {y})`. -/
theorem volume_eq_normalJacobian_inv_mul_lintegral_fiber (T : E →ₗ[ℝ] F)
    (hT : Function.Surjective T) {s : Set E} (hs : NullMeasurableSet s volume) :
    volume s =
      ENNReal.ofReal (LinearMap.normalJacobian T)⁻¹ *
        ∫⁻ y : F, μHE[Module.finrank ℝ (LinearMap.ker T)] (s ∩ T ⁻¹' {y}) := by
  obtain ⟨t, hts, ht, hst⟩ := hs.exists_measurable_subset_ae_eq
  have hut : volume (toMeasurable volume s \ t) = 0 :=
    (ae_eq_set.1 (hs.toMeasurable_ae_eq.trans hst.symm)).1
  rw [← measure_congr hst,
    volume_eq_normalJacobian_inv_mul_lintegral_fiber_of_measurableSet T hT ht]
  congr 1
  exact lintegral_congr_ae
    ((ae_fiber_hausdorffMeasure_inter_eq_of_nullMeasurableSet T hT hts hut).mono
      fun _ hy ↦ hy.symm)

private lemma lintegral_fiber_hausdorffMeasure_ne_top (T : E →ₗ[ℝ] F)
    (hT : Function.Surjective T) {s : Set E} (hs : NullMeasurableSet s volume)
    (hs_fin : volume s ≠ ⊤) :
    ∫⁻ y : F, μHE[Module.finrank ℝ (LinearMap.ker T)] (s ∩ T ⁻¹' {y}) ≠ ⊤ := by
  have hco := volume_eq_normalJacobian_inv_mul_lintegral_fiber T hT hs
  intro htop
  rw [htop, ENNReal.mul_top (ofReal_inv_normalJacobian_ne_zero T hT)] at hco
  exact hs_fin hco

/-- When `s` has finite Lebesgue volume, the real-valued fiber Hausdorff measure
`y ↦ (μHE[finrank ℝ (ker T)]).real (s ∩ T ⁻¹' {y})` is integrable on `F`. -/
theorem integrable_fiber_hausdorffMeasureReal_inter (T : E →ₗ[ℝ] F)
    (hT : Function.Surjective T) {s : Set E} (hs : NullMeasurableSet s volume)
    (hs_fin : volume s ≠ ⊤) :
    Integrable (fun y : F ↦
      (μHE[Module.finrank ℝ (LinearMap.ker T)]).real (s ∩ T ⁻¹' {y})) volume := by
  simpa only [Measure.real] using
    integrable_toReal_of_lintegral_ne_top (aemeasurable_fiber_hausdorffMeasure_inter T hT hs)
      (lintegral_fiber_hausdorffMeasure_ne_top T hT hs hs_fin)

/-- **The Linear Coarea Formula** (finite real-valued volume form).
When `s : Set E` is Lebesgue null-measurable with `volume s ≠ ⊤`, `volume.real s` equals
`(T.normalJacobian)⁻¹` times the Bochner integral over `y : F` of the real fiber measures. -/
theorem volume_real_eq_normalJacobian_inv_mul_integral_fiber (T : E →ₗ[ℝ] F)
    (hT : Function.Surjective T) {s : Set E} (hs : NullMeasurableSet s volume)
    (hs_fin : volume s ≠ ⊤) :
    volume.real s =
      (LinearMap.normalJacobian T)⁻¹ *
        ∫ y : F, (μHE[Module.finrank ℝ (LinearMap.ker T)]).real (s ∩ T ⁻¹' {y}) := by
  have hco := volume_eq_normalJacobian_inv_mul_lintegral_fiber T hT hs
  have hlt := lintegral_fiber_hausdorffMeasure_ne_top T hT hs hs_fin
  have hint := integrable_fiber_hausdorffMeasureReal_inter T hT hs hs_fin
  have hae : ∀ᵐ y : F, μHE[Module.finrank ℝ (LinearMap.ker T)] (s ∩ T ⁻¹' {y}) < ⊤ :=
    ae_lt_top' (aemeasurable_fiber_hausdorffMeasure_inter T hT hs) hlt
  have hreal_int :
      ∫ y : F, (μHE[Module.finrank ℝ (LinearMap.ker T)]).real (s ∩ T ⁻¹' {y}) =
        (∫⁻ y : F, μHE[Module.finrank ℝ (LinearMap.ker T)] (s ∩ T ⁻¹' {y})).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      hint.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae (hae.mono fun y hy ↦ ?_)
    dsimp only
    rw [measureReal_def, ENNReal.ofReal_toReal hy.ne]
  rw [measureReal_def, hco, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.2 T.normalJacobian_nonneg), hreal_int]

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
private lemma integrable_comp_orthogonalDecomposition_symm (T : E →ₗ[ℝ] F) {G : Type*}
    [NormedAddCommGroup G] {f : E → G} (hf : Integrable f volume) :
    Integrable (fun q : LinearMap.ker T × (LinearMap.ker T)ᗮ ↦
      f ((q.1 : E) + (q.2 : E))) (volume.prod volume) := by
  set eK := (LinearMap.ker T).measurableEquivProd (0 : E)
  have heK : MeasurePreserving eK := by
    simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] using
      (LinearMap.ker T).measurePreserving_measurableEquivProd (0 : E)
  rw [← Measure.volume_eq_prod]
  have hcomp : Integrable (f ∘ eK.symm) volume := heK.symm.integrable_comp_of_integrable hf
  convert hcomp using 1
  ext q
  simp [eK]

/-- For a Bochner-integrable function `f` on `E` and surjective `T : E →ₗ[ℝ] F`, `f` is
integrable on `μHE[finrank ℝ (ker T)]`-almost every fiber `T ⁻¹' {y}` (specifically, for
`volume`-almost every `y : F`). -/
theorem ae_integrableOn_fiber (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) {G : Type*}
    [NormedAddCommGroup G] {f : E → G} (hf : Integrable f volume) :
    ∀ᵐ y : F, IntegrableOn f (T ⁻¹' {y}) μHE[Module.finrank ℝ (LinearMap.ker T)] := by
  have hf_prod := integrable_comp_orthogonalDecomposition_symm T hf
  have hqmp := quasiMeasurePreserving_orthogonalRestrictionEquiv_symm T hT
  filter_upwards [hqmp.ae hf_prod.prod_left_ae] with y hy
  exact (integrableOn_fiber_iff T hT y).2 hy

/-- For a Bochner-integrable function `f` on `E` and surjective `T : E →ₗ[ℝ] F`, the fiber
integral `y ↦ ∫ z in T ⁻¹' {y}, f z ∂μHE[finrank ℝ (ker T)]` is integrable on `F`. -/
theorem integrable_integral_fiber (T : E →ₗ[ℝ] F) (hT : Function.Surjective T) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} (hf : Integrable f volume) :
    Integrable (fun y : F ↦
      ∫ z in T ⁻¹' {y}, f z ∂μHE[Module.finrank ℝ (LinearMap.ker T)]) volume := by
  have hf_prod := integrable_comp_orthogonalDecomposition_symm T hf
  have houter := hf_prod.integral_prod_right
  let e_meas := orthogonalRestrictionMeasurableEquiv T hT
  have hmap : Measure.map e_meas (volume : Measure (LinearMap.ker T)ᗮ) =
      ENNReal.ofReal (LinearMap.normalJacobian T)⁻¹ • (volume : Measure F) :=
    map_orthogonalRestrictionEquiv_volume T hT
  simp_rw [integral_fiber_eq_integral_ker T hT _ f]
  have he_symm (w : (LinearMap.ker T)ᗮ) :
      (T.orthogonalRestrictionEquiv hT).symm (e_meas w) = w :=
    (T.orthogonalRestrictionEquiv hT).symm_apply_apply w
  have hint_map : Integrable (fun y : F ↦
      ∫ a : LinearMap.ker T, f ((a : E) + ((T.orthogonalRestrictionEquiv hT).symm y : E)))
      (Measure.map e_meas (volume : Measure (LinearMap.ker T)ᗮ)) := by
    rw [e_meas.measurableEmbedding.integrable_map_iff]
    simpa only [Function.comp_def, he_symm] using houter
  rw [hmap] at hint_map
  exact (integrable_smul_measure (ofReal_inv_normalJacobian_ne_zero T hT)
    ENNReal.ofReal_ne_top).1 hint_map

/-- **The Linear Coarea Formula** (vector-valued Bochner integral form).
For a surjective linear map `T : E →ₗ[ℝ] F` and `f : E → G` integrable with respect to
`volume`, `∫ x, f x = (T.normalJacobian)⁻¹ • ∫ y, ∫ z in T ⁻¹' {y}, f z ∂μHE[finrank ℝ (ker T)]`. -/
theorem integral_eq_normalJacobian_inv_smul_integral_fiber (T : E →ₗ[ℝ] F)
    (hT : Function.Surjective T) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} (hf : Integrable f volume) :
    ∫ x : E, f x =
      (LinearMap.normalJacobian T)⁻¹ •
        ∫ y : F, ∫ z in T ⁻¹' {y}, f z ∂μHE[Module.finrank ℝ (LinearMap.ker T)] := by
  set eK := (LinearMap.ker T).measurableEquivProd (0 : E)
  have heK : MeasurePreserving eK := by
    simpa only [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] using
      (LinearMap.ker T).measurePreserving_measurableEquivProd (0 : E)
  have hf_prod := integrable_comp_orthogonalDecomposition_symm T hf
  have hfub := integral_prod_symm
    (fun q : LinearMap.ker T × (LinearMap.ker T)ᗮ ↦ f ((q.1 : E) + (q.2 : E))) hf_prod
  dsimp only at hfub
  have hlhs : ∫ x : E, f x =
      ∫ q : LinearMap.ker T × (LinearMap.ker T)ᗮ, f ((q.1 : E) + (q.2 : E))
        ∂(volume.prod volume) := by
    rw [← heK.symm.integral_comp' f, ← Measure.volume_eq_prod]
    congr 1 with q
    simp [eK]
  let e_meas := orthogonalRestrictionMeasurableEquiv T hT
  have hmap : Measure.map e_meas (volume : Measure (LinearMap.ker T)ᗮ) =
      ENNReal.ofReal (LinearMap.normalJacobian T)⁻¹ • (volume : Measure F) :=
    map_orthogonalRestrictionEquiv_volume T hT
  simp_rw [integral_fiber_eq_integral_ker T hT _ f]
  have he_symm (w : (LinearMap.ker T)ᗮ) :
      (T.orthogonalRestrictionEquiv hT).symm (e_meas w) = w :=
    (T.orthogonalRestrictionEquiv hT).symm_apply_apply w
  have houter := e_meas.measurableEmbedding.integral_map
    (μ := (volume : Measure (LinearMap.ker T)ᗮ))
    (fun y : F ↦ ∫ a : LinearMap.ker T,
      f ((a : E) + ((T.orthogonalRestrictionEquiv hT).symm y : E)))
  rw [hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 T.normalJacobian_nonneg)] at houter
  simp_rw [he_symm] at houter
  rw [hlhs, hfub, ← houter]

/-- **The Linear Coarea Formula** (real-valued Bochner integral form).
For a surjective linear map `T : E →ₗ[ℝ] F` and `f : E → ℝ` integrable with respect to `volume`,
`∫ x, f x = (T.normalJacobian)⁻¹ * ∫ y, ∫ z in T ⁻¹' {y}, f z ∂μHE[finrank ℝ (ker T)]`. -/
theorem integral_eq_normalJacobian_inv_mul_integral_fiber (T : E →ₗ[ℝ] F)
    (hT : Function.Surjective T) {f : E → ℝ} (hf : Integrable f volume) :
    ∫ x : E, f x =
      (LinearMap.normalJacobian T)⁻¹ *
        ∫ y : F, ∫ z in T ⁻¹' {y}, f z ∂μHE[Module.finrank ℝ (LinearMap.ker T)] := by
  simpa only [smul_eq_mul] using
    integral_eq_normalJacobian_inv_smul_integral_fiber T hT hf

end CoareaCore

end MeasureTheory

/-! ### Section 4: Concrete Positive and Negative Witnesses -/

namespace LinearMap

/-- Positive witness map `(x₀, x₁) ↦ x₀ + 2 x₁` from `EuclideanSpace ℝ (Fin 2)` onto
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def witnessSurjectiveFinTwoToOne :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  Matrix.toEuclideanLin (Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 2)

/-- `witnessSurjectiveFinTwoToOne` is surjective. -/
theorem surjective_witnessSurjectiveFinTwoToOne :
    Function.Surjective witnessSurjectiveFinTwoToOne := by
  intro y
  refine ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then y 0 else 0), ?_⟩
  ext i
  fin_cases i
  simp [witnessSurjectiveFinTwoToOne, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The normal Jacobian of `witnessSurjectiveFinTwoToOne` equals `√5`. -/
theorem normalJacobian_witnessSurjectiveFinTwoToOne :
    witnessSurjectiveFinTwoToOne.normalJacobian = √5 := by
  let M : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 2
  have hJ : witnessSurjectiveFinTwoToOne.normalJacobian = √(M * Mᵀ).det :=
    normalJacobian_toEuclideanLin M
  have hdet : (M * Mᵀ).det = 5 := by
    rw [Matrix.det_unique]
    simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  rw [hJ, hdet]

/-- Kernel dimension of `witnessSurjectiveFinTwoToOne` equals `1`. -/
theorem finrank_ker_witnessSurjectiveFinTwoToOne :
    Module.finrank ℝ (LinearMap.ker witnessSurjectiveFinTwoToOne) = 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker witnessSurjectiveFinTwoToOne
  rw [LinearMap.range_eq_top.2 surjective_witnessSurjectiveFinTwoToOne, finrank_top,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
  omega

/-- Negative non-surjective witness map `x ↦ (x₀, 0)` from `EuclideanSpace ℝ (Fin 1)` to
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessNonSurjectiveFinOneToTwo :
    EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin (Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0)

/-- `witnessNonSurjectiveFinOneToTwo` is not surjective. -/
theorem not_surjective_witnessNonSurjectiveFinOneToTwo :
    ¬ Function.Surjective witnessNonSurjectiveFinOneToTwo := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1))
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx
  simp [witnessNonSurjectiveFinOneToTwo, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] at h1

/-- The determinant of `normalGram` for `witnessNonSurjectiveFinOneToTwo` vanishes. -/
theorem det_normalGram_witnessNonSurjectiveFinOneToTwo :
    LinearMap.det
      (witnessNonSurjectiveFinOneToTwo ∘ₗ witnessNonSurjectiveFinOneToTwo.adjoint) = 0 :=
  witnessNonSurjectiveFinOneToTwo.det_normalGram_eq_zero_iff.2
    not_surjective_witnessNonSurjectiveFinOneToTwo

/-- Negative non-surjective rank-1 projection witness `(x₀, x₁) ↦ (x₀, 0)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessNonSurjectiveProjFinTwo :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanLin (Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0)

/-- `witnessNonSurjectiveProjFinTwo` is not surjective. -/
theorem not_surjective_witnessNonSurjectiveProjFinTwo :
    ¬ Function.Surjective witnessNonSurjectiveProjFinTwo := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1))
  have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hx
  simp [witnessNonSurjectiveProjFinTwo, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] at h1

/-- The determinant of `normalGram` for `witnessNonSurjectiveProjFinTwo` vanishes. -/
theorem det_normalGram_witnessNonSurjectiveProjFinTwo :
    LinearMap.det
      (witnessNonSurjectiveProjFinTwo ∘ₗ witnessNonSurjectiveProjFinTwo.adjoint) = 0 :=
  witnessNonSurjectiveProjFinTwo.det_normalGram_eq_zero_iff.2
    not_surjective_witnessNonSurjectiveProjFinTwo

end LinearMap

namespace MeasureTheory

/-- Concrete positive Bochner coarea instantiation on `witnessSurjectiveFinTwoToOne`, yielding
factor `(√5)⁻¹` and `1`-dimensional fiber Hausdorff measure `μHE[1]`. -/
theorem integral_witnessSurjectiveFinTwoToOne_eq {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : Integrable f volume) :
    ∫ x : EuclideanSpace ℝ (Fin 2), f x =
      (√5)⁻¹ * ∫ y : EuclideanSpace ℝ (Fin 1),
        ∫ z in LinearMap.witnessSurjectiveFinTwoToOne ⁻¹' {y}, f z ∂μHE[1] := by
  have hco := integral_eq_normalJacobian_inv_mul_integral_fiber
    LinearMap.witnessSurjectiveFinTwoToOne LinearMap.surjective_witnessSurjectiveFinTwoToOne hf
  rwa [LinearMap.normalJacobian_witnessSurjectiveFinTwoToOne,
    LinearMap.finrank_ker_witnessSurjectiveFinTwoToOne] at hco

end MeasureTheory
