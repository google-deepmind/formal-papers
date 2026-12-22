/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.PosSemidef.Block
import TauCeti.Analysis.SpecificLimits.RegularizedInverse
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Inertia
import TauCeti.LinearAlgebra.Matrix.SchurComplement.PosSemidef
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Quotient
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Rank
import TauCeti.Topology.Instances.Matrix

/-!
# Hermitian Spectral Pseudoinverse, Range Projector, and Matrix-Weighted `L²` Subspace

Functional-calculus Moore–Penrose pseudoinverse and orthogonal range projector for Hermitian
matrices over any `RCLike` field `𝕜`, continuity and Borel measurability of `CFC.sqrt`, the
closed matrix-weighted Hilbert subspace `Matrix.weightedL2RangeSubmodule` of `L²(μ, 𝕜^ι)`, and
Albert's positive-semidefinite generalized Schur complement theorem with scalar-slack block
dominance.

## Main declarations

* `Matrix.cfc_sqrt_eq_cfc_real_sqrt`, `Matrix.continuousOn_cfc_sqrt`, `Matrix.measurable_cfc_sqrt`:
  square-root identification, continuity on PSD matrices, and global Borel measurability.
* `Matrix.hermitianPseudoInverse`, `Matrix.hermitianPseudoInverse_def`,
  `Matrix.isHermitian_hermitianPseudoInverse`, `Matrix.posSemidef_hermitianPseudoInverse`,
  `Matrix.commute_hermitianPseudoInverse`, `Matrix.mul_hermitianPseudoInverse_mul`,
  `Matrix.hermitianPseudoInverse_mul_self_mul`,
  `Matrix.isHermitian_mul_hermitianPseudoInverse`,
  `Matrix.isHermitian_hermitianPseudoInverse_mul`,
  `Matrix.isMoorePenroseInverse_hermitianPseudoInverse`,
  `Matrix.eq_hermitianPseudoInverse_of_penrose`, `Matrix.toEuclideanLin_hermitianPseudoInverse`,
  `Matrix.hermitianPseudoInverse_hermitianPseudoInverse`,
  `Matrix.hermitianPseudoInverse_of_isUnit`, `Matrix.hermitianPseudoInverse_of_posDef`,
  `Matrix.measurable_hermitianPseudoInverse`: Hermitian Moore–Penrose pseudoinverse via `cfc (·⁻¹)`.
* `Matrix.hermitianRangeProj`, `Matrix.hermitianRangeProj_def`,
  `Matrix.hermitianRangeProj_eq_cfc_indicator`, `Matrix.isHermitian_hermitianRangeProj`,
  `Matrix.hermitianRangeProj_mul_self`, `Matrix.hermitianRangeProj_mul_eq`,
  `Matrix.mul_hermitianRangeProj_eq`, `Matrix.hermitianRangeProj_cfc_sqrt`,
  `Matrix.toEuclideanLin_hermitianRangeProj`,
  `Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff`,
  `Matrix.measurable_hermitianRangeProj`, `Matrix.opNorm_toEuclideanCLM_hermitianRangeProj_le_one`:
  orthogonal range projector `A * A⁺`.
* `Matrix.weightedL2RangeSubmodule`, `Matrix.mem_weightedL2RangeSubmodule_iff`,
  `Matrix.mem_weightedL2RangeSubmodule_iff_mem_range_sqrt`,
  `Matrix.isClosed_weightedL2RangeSubmodule`, `Matrix.completeSpace_weightedL2RangeSubmodule`,
  `Matrix.aestronglyMeasurable_hermitianPseudoInverse_sqrt_apply`,
  `Matrix.toEuclideanLin_cfc_sqrt_hermitianPseudoInverse_ae_eq`,
  `Matrix.toEuclideanLin_hermitianPseudoInverse_sqrt_ae_eq`,
  `Matrix.opNorm_toEuclideanCLM_cfc_sqrt`, `Matrix.integrable_toEuclideanLin_cfc_sqrt_apply`,
  `Matrix.integral_inner_toEuclideanLin_eq_inner_Lp`:
  closed matrix-weighted `L²` range subspace, measurable lifting, integrability, and inner product.
* `Matrix.hermitianRangeProj_mul_eq_self_iff`,
  `Matrix.range_toEuclideanLin_le_iff_hermitianRangeProj_mul_eq_self`,
  `Matrix.range_toEuclideanLin_le_iff_one_sub_mul_hermitianPseudoInverse_mul_eq_zero`,
  `Matrix.mul_hermitianRangeProj_eq_self_iff`,
  `Matrix.one_sub_mul_hermitianPseudoInverse_of_isUnit`,
  `Matrix.one_sub_mul_hermitianPseudoInverse_of_posDef`,
  `Matrix.one_sub_mul_hermitianPseudoInverse_mul_of_posDef`,
  `Matrix.posSemidef_fromBlocks_zero_iff`,
  `Matrix.posSemidef_fromBlocks_iff_hermitianPseudoInverse₁₁`,
  `Matrix.posSemidef_fromBlocks_iff_hermitianRangeProj₁₁`,
  `Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₁₁`,
  `Matrix.posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂`,
  `Matrix.posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂`,
  `Matrix.PosDef.exists_nonneg_posSemidef_add_smul`,
  `Matrix.exists_nonneg_posSemidef_fromBlocks_add_smul_iff_of_isHermitian`,
  `Matrix.exists_nonneg_posSemidef_fromBlocks_add_smul_iff`:
  range-inclusion characterizations, Albert's generalized Schur complement theorem, and
  Archimedean scalar-slack block feasibility.
* `Matrix.exists_singular_complex_hermitianPseudoInverse_witness`,
  `Matrix.exists_grazing_obstruction_fromBlocks_witness`,
  `Matrix.exists_singular_pivot_albert_schur_witness`: rank-1 singular complex PSD, grazing
  kernel-obstruction, and singular-pivot Albert Schur witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal InnerProductSpace MatrixOrder

namespace Matrix

section SpectralCore

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]

/-! ### Square root continuity and Borel measurability -/

section Sqrt

/-- On positive-semidefinite matrices over an `RCLike` field, `CFC.sqrt` agrees with the unital
real functional calculus `cfc Real.sqrt`. -/
theorem cfc_sqrt_eq_cfc_real_sqrt [DecidableEq ι] {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    CFC.sqrt A = cfc Real.sqrt A := by
  rw [CFC.sqrt_eq_real_sqrt A hA.nonneg, cfcₙ_eq_cfc]

section
local instance instNonUnitalCFCMatrix :
    NonUnitalContinuousFunctionalCalculus ℝ (Matrix ι ι 𝕜) IsSelfAdjoint := by
  classical
  infer_instance

/-- The matrix square root `CFC.sqrt` is continuous on the cone of positive-semidefinite
matrices. -/
theorem continuousOn_cfc_sqrt :
    ContinuousOn (CFC.sqrt : Matrix ι ι 𝕜 → Matrix ι ι 𝕜) {A | A.PosSemidef} := by
  classical
  exact ((TauCeti.continuousOn_matrix_cfc Real.continuous_sqrt).mono
    (show {A : Matrix ι ι 𝕜 | A.PosSemidef} ⊆ {A | A.IsHermitian} from
      fun _ hA ↦ hA.isHermitian)).congr
    fun _ hA ↦ cfc_sqrt_eq_cfc_real_sqrt hA

/-- The matrix square root `CFC.sqrt` is Borel measurable on all of `Matrix ι ι 𝕜`. -/
@[fun_prop]
theorem measurable_cfc_sqrt : Measurable (CFC.sqrt : Matrix ι ι 𝕜 → Matrix ι ι 𝕜) := by
  classical
  have hpiece : (CFC.sqrt : Matrix ι ι 𝕜 → Matrix ι ι 𝕜) =
      {A : Matrix ι ι 𝕜 | A.PosSemidef}.piecewise (cfc Real.sqrt) 0 := by
    ext1 A
    by_cases hA : A.PosSemidef
    · simp [hA, cfc_sqrt_eq_cfc_real_sqrt hA]
    · have hnonneg : ¬ (0 : Matrix ι ι 𝕜) ≤ A := fun h ↦ hA (Matrix.nonneg_iff_posSemidef.mp h)
      simp [hA, CFC.sqrt_eq_cfc, cfc_apply_of_not_predicate A hnonneg]
  rw [hpiece]
  exact ((TauCeti.continuousOn_matrix_cfc Real.continuous_sqrt).mono
    (show {A : Matrix ι ι 𝕜 | A.PosSemidef} ⊆ {A | A.IsHermitian} from
      fun _ hA ↦ hA.isHermitian)).measurable_piecewise
    continuousOn_const isClosed_setOfPred_posSemidef.measurableSet

end

end Sqrt

variable [DecidableEq ι]

/-! ### Hermitian Moore–Penrose pseudoinverse -/

section PseudoInverse

/-- The Hermitian Moore–Penrose pseudoinverse of a matrix over an `RCLike` field, defined via
continuous functional calculus as `cfc (fun x : ℝ ↦ x⁻¹) A`. It inverts every nonzero eigenvalue
of a Hermitian matrix, vanishes on its kernel, and takes the value `0` on non-Hermitian
matrices. -/
def hermitianPseudoInverse (A : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 := cfc (fun x : ℝ ↦ x⁻¹) A

/-- Definitional characterization of `Matrix.hermitianPseudoInverse`. -/
theorem hermitianPseudoInverse_def (A : Matrix ι ι 𝕜) :
    A.hermitianPseudoInverse = cfc (fun x : ℝ ↦ x⁻¹) A := by rw [hermitianPseudoInverse]

/-- The Hermitian pseudoinverse of the zero matrix is zero. -/
@[simp]
theorem hermitianPseudoInverse_zero : (0 : Matrix ι ι 𝕜).hermitianPseudoInverse = 0 := by
  simp [hermitianPseudoInverse]

/-- A non-Hermitian matrix has zero Hermitian pseudoinverse. -/
@[simp]
theorem hermitianPseudoInverse_of_not_isHermitian {A : Matrix ι ι 𝕜} (hA : ¬ A.IsHermitian) :
    A.hermitianPseudoInverse = 0 := by
  have hA' : ¬ IsSelfAdjoint A := by rwa [← isHermitian_iff_isSelfAdjoint]
  simp [hermitianPseudoInverse, cfc_apply_of_not_predicate A hA']

/-- Every Hermitian pseudoinverse is Hermitian, including the non-Hermitian branch. -/
theorem isHermitian_hermitianPseudoInverse (A : Matrix ι ι 𝕜) :
    A.hermitianPseudoInverse.IsHermitian := by
  rw [hermitianPseudoInverse]; exact IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc

/-- The Hermitian pseudoinverse of a positive-semidefinite matrix is positive semidefinite. -/
theorem posSemidef_hermitianPseudoInverse {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    A.hermitianPseudoInverse.PosSemidef := by
  rw [hermitianPseudoInverse, ← nonneg_iff_posSemidef]
  exact cfc_nonneg fun x hx ↦ inv_nonneg.mpr (spectrum_nonneg_of_nonneg hA.nonneg hx)

/-- Every matrix commutes with its Hermitian pseudoinverse. -/
theorem commute_hermitianPseudoInverse (A : Matrix ι ι 𝕜) : Commute A A.hermitianPseudoInverse := by
  by_cases hA : A.IsHermitian
  · rw [hermitianPseudoInverse]
    simpa only [cfc_id' ℝ A hA.isSelfAdjoint] using
      cfc_commute_cfc (fun x : ℝ ↦ x) (fun x ↦ x⁻¹) A
  · simp [hA]

/-- First Penrose equation `A * A⁺ * A = A` for a Hermitian matrix. -/
theorem mul_hermitianPseudoInverse_mul {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A * A.hermitianPseudoInverse * A = A := by
  rw [hermitianPseudoInverse, hA.mul_cfc, hA.cfc_mul]
  calc cfc (fun x : ℝ ↦ x * x⁻¹ * x) A = cfc (fun x : ℝ ↦ x) A :=
        cfc_congr fun x _ ↦ mul_inv_mul_cancel x
    _ = A := cfc_id' ℝ A hA.isSelfAdjoint

/-- Second Penrose equation `A⁺ * A * A⁺ = A⁺` for every matrix. -/
theorem hermitianPseudoInverse_mul_self_mul (A : Matrix ι ι 𝕜) :
    A.hermitianPseudoInverse * A * A.hermitianPseudoInverse = A.hermitianPseudoInverse := by
  by_cases hA : A.IsHermitian
  · rw [hermitianPseudoInverse, hA.cfc_mul,
      ← cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
        (A.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by simpa only [inv_inv] using mul_inv_mul_cancel x⁻¹
  · simp [hA]

/-- Third Penrose equation: `A * A⁺` is Hermitian. -/
theorem isHermitian_mul_hermitianPseudoInverse (A : Matrix ι ι 𝕜) :
    (A * A.hermitianPseudoInverse).IsHermitian := by
  by_cases hA : A.IsHermitian
  · rw [hermitianPseudoInverse, hA.mul_cfc]; exact IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc
  · simp [hA]

/-- Fourth Penrose equation: `A⁺ * A` is Hermitian. -/
theorem isHermitian_hermitianPseudoInverse_mul (A : Matrix ι ι 𝕜) :
    (A.hermitianPseudoInverse * A).IsHermitian := by
  rw [← (commute_hermitianPseudoInverse A).eq]; exact isHermitian_mul_hermitianPseudoInverse A

/-- For a Hermitian matrix `A`, `A.hermitianPseudoInverse.toEuclideanLin` satisfies all four
Moore–Penrose equations for `A.toEuclideanLin`. -/
theorem isMoorePenroseInverse_hermitianPseudoInverse {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.toEuclideanLin.IsMoorePenroseInverse A.hermitianPseudoInverse.toEuclideanLin :=
  isMoorePenroseInverse_toEuclideanLin_of_penrose (mul_hermitianPseudoInverse_mul hA)
    (hermitianPseudoInverse_mul_self_mul A) (isHermitian_mul_hermitianPseudoInverse A)
    (isHermitian_hermitianPseudoInverse_mul A)

/-- The four matrix Penrose equations uniquely characterize `A.hermitianPseudoInverse` when `A`
is Hermitian. -/
theorem eq_hermitianPseudoInverse_of_penrose {A D : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (h₁ : A * D * A = A) (h₂ : D * A * D = D) (h₃ : (A * D).IsHermitian)
    (h₄ : (D * A).IsHermitian) : D = A.hermitianPseudoInverse :=
  toEuclideanLin.injective ((isMoorePenroseInverse_toEuclideanLin_of_penrose h₁ h₂ h₃ h₄).unique
    (isMoorePenroseInverse_hermitianPseudoInverse hA))

/-- For a Hermitian matrix `A`, the Euclidean linear map of `A.hermitianPseudoInverse` equals
`A.toEuclideanLin.moorePenroseInverse`. -/
theorem toEuclideanLin_hermitianPseudoInverse {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.hermitianPseudoInverse.toEuclideanLin = A.toEuclideanLin.moorePenroseInverse :=
  (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp
    (isMoorePenroseInverse_hermitianPseudoInverse hA)

/-- The Hermitian pseudoinverse is involutive on Hermitian matrices: `(A⁺)⁺ = A`. -/
@[simp]
theorem hermitianPseudoInverse_hermitianPseudoInverse {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.hermitianPseudoInverse.hermitianPseudoInverse = A :=
  toEuclideanLin.injective <|
    (isMoorePenroseInverse_hermitianPseudoInverse (isHermitian_hermitianPseudoInverse A)).unique
      (isMoorePenroseInverse_hermitianPseudoInverse hA).symm

/-- For an invertible Hermitian matrix, the Hermitian pseudoinverse is the ordinary inverse. -/
theorem hermitianPseudoInverse_of_isUnit {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hu : IsUnit A) :
    A.hermitianPseudoInverse = A⁻¹ := by
  rw [hermitianPseudoInverse, nonsing_inv_eq_ringInverse]
  exact cfc_ringInverse_id A hu hA.isSelfAdjoint

/-- For a positive-definite matrix, the Hermitian pseudoinverse is the ordinary inverse. -/
theorem hermitianPseudoInverse_of_posDef {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    A.hermitianPseudoInverse = A⁻¹ :=
  hermitianPseudoInverse_of_isUnit hA.isHermitian hA.isUnit

/-- The Hermitian pseudoinverse is Borel measurable on `Matrix ι ι 𝕜`. -/
@[fun_prop]
theorem measurable_hermitianPseudoInverse :
    Measurable (hermitianPseudoInverse : Matrix ι ι 𝕜 → Matrix ι ι 𝕜) :=
  TauCeti.measurable_matrix_cfc_of_tendsto (F := fun k x ↦ x / (x ^ 2 + 1 / (k + 1)))
    (fun _ ↦ continuous_id.div ((continuous_id.pow 2).add continuous_const) fun _ ↦ by positivity)
    (fun x ↦ (Real.tendsto_div_sq_add_nhdsGT_zero x).comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun _ ↦ Nat.one_div_pos_of_nat⟩))

end PseudoInverse

/-! ### Hermitian range projector -/

section RangeProj

/-- The orthogonal range projector of a Hermitian matrix, defined by `A * A.hermitianPseudoInverse`.
For non-Hermitian `A`, it takes the value `0`. -/
def hermitianRangeProj (A : Matrix ι ι 𝕜) : Matrix ι ι 𝕜 := A * A.hermitianPseudoInverse

/-- Definitional characterization of `Matrix.hermitianRangeProj`. -/
theorem hermitianRangeProj_def (A : Matrix ι ι 𝕜) :
    A.hermitianRangeProj = A * A.hermitianPseudoInverse := by rw [hermitianRangeProj]

/-- The range projector of the zero matrix is zero. -/
@[simp]
theorem hermitianRangeProj_zero : (0 : Matrix ι ι 𝕜).hermitianRangeProj = 0 := by
  simp [hermitianRangeProj]

/-- For a Hermitian matrix `A`, `A.hermitianRangeProj` is the spectral projector onto `{0}ᶜ`. -/
theorem hermitianRangeProj_eq_cfc_indicator {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.hermitianRangeProj = cfc (({(0 : ℝ)}ᶜ : Set ℝ).indicator 1) A := by
  rw [hermitianRangeProj, hermitianPseudoInverse, hA.mul_cfc]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = 0
  · subst hx; simp
  · simp [hx, mul_inv_cancel₀]

/-- Every Hermitian range projector is Hermitian. -/
theorem isHermitian_hermitianRangeProj (A : Matrix ι ι 𝕜) : A.hermitianRangeProj.IsHermitian :=
  isHermitian_mul_hermitianPseudoInverse A

/-- Every Hermitian range projector is idempotent: `P * P = P`. -/
theorem hermitianRangeProj_mul_self (A : Matrix ι ι 𝕜) :
    A.hermitianRangeProj * A.hermitianRangeProj = A.hermitianRangeProj := by
  by_cases hA : A.IsHermitian
  · calc A * A.hermitianPseudoInverse * (A * A.hermitianPseudoInverse)
        = (A * A.hermitianPseudoInverse * A) * A.hermitianPseudoInverse := by
          simp only [Matrix.mul_assoc]
      _ = A * A.hermitianPseudoInverse := by rw [mul_hermitianPseudoInverse_mul hA]
  · simp [hermitianRangeProj, hA]

/-- Left absorption: `A.hermitianRangeProj * A = A` for Hermitian `A`. -/
theorem hermitianRangeProj_mul_eq {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.hermitianRangeProj * A = A := mul_hermitianPseudoInverse_mul hA

/-- Right absorption: `A * A.hermitianRangeProj = A` for Hermitian `A`. -/
theorem mul_hermitianRangeProj_eq {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A * A.hermitianRangeProj = A := by
  rw [hermitianRangeProj, (commute_hermitianPseudoInverse A).eq, ← Matrix.mul_assoc,
    mul_hermitianPseudoInverse_mul hA]

/-- For a Hermitian matrix `A`, `A.hermitianRangeProj.toEuclideanLin` is the orthogonal projection
onto `LinearMap.range A.toEuclideanLin`. -/
theorem toEuclideanLin_hermitianRangeProj {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A.hermitianRangeProj.toEuclideanLin = A.toEuclideanLin.range.starProjection := by
  let f := A.toEuclideanLin; let g := A.hermitianPseudoInverse.toEuclideanLin
  have h := isMoorePenroseInverse_hermitianPseudoInverse hA
  have hp : (f ∘ₗ g).IsSymmetricProjection :=
    ⟨LinearMap.ext fun x ↦ h.apply_apply_apply (g x), h.isSymmetric_comp⟩
  have hr : LinearMap.range (f ∘ₗ g) = f.range :=
    le_antisymm (LinearMap.range_comp_le_range _ _) fun _ ⟨x, hx⟩ ↦
      ⟨f x, hx ▸ h.apply_apply_apply x⟩
  rw [hermitianRangeProj, toLpLin_mul_same]
  exact hp.ext (Submodule.isSymmetricProjection_starProjection f.range) (by simpa using hr)

/-- A vector `x` is fixed by `A.hermitianRangeProj.toEuclideanLin` if and only if `x` lies in
`LinearMap.range A.toEuclideanLin`. -/
theorem toEuclideanLin_hermitianRangeProj_apply_eq_self_iff {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 ι) :
    A.hermitianRangeProj.toEuclideanLin x = x ↔ x ∈ LinearMap.range A.toEuclideanLin := by
  rw [toEuclideanLin_hermitianRangeProj hA]; exact Submodule.starProjection_eq_self_iff

/-- A positive-semidefinite matrix and its square root have the same range projector. -/
theorem hermitianRangeProj_cfc_sqrt {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    (CFC.sqrt A).hermitianRangeProj = A.hermitianRangeProj := by
  have hsqrt_h : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  apply toEuclideanLin.injective
  rw [toEuclideanLin_hermitianRangeProj hsqrt_h, toEuclideanLin_hermitianRangeProj hA.isHermitian]
  simp only [hA.range_toEuclideanLin_sqrt]

/-- The Hermitian range projector is Borel measurable on `Matrix ι ι 𝕜`. -/
@[fun_prop]
theorem measurable_hermitianRangeProj :
    Measurable (hermitianRangeProj : Matrix ι ι 𝕜 → Matrix ι ι 𝕜) :=
  continuous_mul.measurable.comp (measurable_id.prodMk measurable_hermitianPseudoInverse)

/-- The Euclidean operator norm of the range projector of a Hermitian matrix is at most `1`. -/
theorem opNorm_toEuclideanCLM_hermitianRangeProj_le_one {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    ‖toEuclideanCLM (𝕜 := 𝕜) A.hermitianRangeProj‖ ≤ 1 := by
  have hclm : toEuclideanCLM (𝕜 := 𝕜) A.hermitianRangeProj =
      A.toEuclideanLin.range.starProjection := by
    ext x; simp only [toEuclideanCLM_apply, toEuclideanLin_hermitianRangeProj hA]; rfl
  rw [hclm]; exact Submodule.starProjection_norm_le (K := A.toEuclideanLin.range)

end RangeProj

/-! ### Matrix-weighted `L²` range subspace -/

section WeightedL2

variable {α : Type*} [MeasurableSpace α]

/-- Given a matrix-valued weight `φ : α → Matrix ι ι 𝕜` on a measure space `(α, μ)`,
`weightedL2RangeSubmodule φ μ` is the `𝕜`-submodule of `Lp (EuclideanSpace 𝕜 ι) 2 μ` consisting of
elements `g` whose values lie a.e. in the range of `φ t` (fixed a.e. by
`(φ t).hermitianRangeProj.toEuclideanLin`). -/
def weightedL2RangeSubmodule (φ : α → Matrix ι ι 𝕜) (μ : Measure α) :
    Submodule 𝕜 (Lp (EuclideanSpace 𝕜 ι) 2 μ) where
  carrier := {g | ∀ᵐ t ∂μ, (φ t).hermitianRangeProj.toEuclideanLin (g t) = g t}
  zero_mem' := by
    change ∀ᵐ t ∂μ, (φ t).hermitianRangeProj.toEuclideanLin
      ((0 : Lp (EuclideanSpace 𝕜 ι) 2 μ) t) = (0 : Lp (EuclideanSpace 𝕜 ι) 2 μ) t
    filter_upwards [Lp.coeFn_zero (EuclideanSpace 𝕜 ι) 2 μ] with t ht
    simp only [ht, Pi.zero_apply, map_zero]
  add_mem' {g₁ g₂} hg₁ hg₂ := by
    change ∀ᵐ t ∂μ, (φ t).hermitianRangeProj.toEuclideanLin ((g₁ + g₂) t) = (g₁ + g₂) t
    filter_upwards [Lp.coeFn_add g₁ g₂, hg₁, hg₂] with t ht h1 h2
    simp only [ht, Pi.add_apply, map_add, h1, h2]
  smul_mem' c {g} hg := by
    change ∀ᵐ t ∂μ, (φ t).hermitianRangeProj.toEuclideanLin ((c • g) t) = (c • g) t
    filter_upwards [Lp.coeFn_smul c g, hg] with t ht h1
    simp only [ht, Pi.smul_apply, map_smul, h1]

/-- Definitional characterization of membership in `Matrix.weightedL2RangeSubmodule`. -/
theorem mem_weightedL2RangeSubmodule_def {φ : α → Matrix ι ι 𝕜} {μ : Measure α}
    {g : Lp (EuclideanSpace 𝕜 ι) 2 μ} :
    g ∈ weightedL2RangeSubmodule φ μ ↔
      ∀ᵐ t ∂μ, (φ t).hermitianRangeProj.toEuclideanLin (g t) = g t := Iff.rfl

/-- Simp characterization of membership in `Matrix.weightedL2RangeSubmodule`. -/
@[simp, grind =]
theorem mem_weightedL2RangeSubmodule_iff {φ : α → Matrix ι ι 𝕜} {μ : Measure α}
    {g : Lp (EuclideanSpace 𝕜 ι) 2 μ} :
    g ∈ weightedL2RangeSubmodule φ μ ↔
      ∀ᵐ t ∂μ, (φ t).hermitianRangeProj.toEuclideanLin (g t) = g t := Iff.rfl

/-- When `φ` is positive semidefinite a.e., `g ∈ weightedL2RangeSubmodule φ μ` if and only if
`g t ∈ LinearMap.range (CFC.sqrt (φ t)).toEuclideanLin` a.e. -/
theorem mem_weightedL2RangeSubmodule_iff_mem_range_sqrt {φ : α → Matrix ι ι 𝕜} {μ : Measure α}
    (hφ : ∀ᵐ t ∂μ, (φ t).PosSemidef) {g : Lp (EuclideanSpace 𝕜 ι) 2 μ} :
    g ∈ weightedL2RangeSubmodule φ μ ↔
      ∀ᵐ t ∂μ, g t ∈ LinearMap.range (CFC.sqrt (φ t)).toEuclideanLin := by
  rw [mem_weightedL2RangeSubmodule_iff]
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · filter_upwards [hφ, hg] with t ht hgt
    rw [ht.range_toEuclideanLin_sqrt]
    exact (toEuclideanLin_hermitianRangeProj_apply_eq_self_iff ht.isHermitian (g t)).mp hgt
  · filter_upwards [hφ, hg] with t ht hgt
    rw [ht.range_toEuclideanLin_sqrt] at hgt
    exact (toEuclideanLin_hermitianRangeProj_apply_eq_self_iff ht.isHermitian (g t)).mpr hgt

/-- `Matrix.weightedL2RangeSubmodule φ μ` is norm-closed in `Lp (EuclideanSpace 𝕜 ι) 2 μ`. -/
theorem isClosed_weightedL2RangeSubmodule (φ : α → Matrix ι ι 𝕜) (μ : Measure α) :
    IsClosed (weightedL2RangeSubmodule φ μ : Set (Lp (EuclideanSpace 𝕜 ι) 2 μ)) := by
  refine isSeqClosed_iff_isClosed.mp fun u g hu hlim ↦ ?_
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hae_u : ∀ᵐ t ∂μ, ∀ k, (φ t).hermitianRangeProj.toEuclideanLin (u (ns k) t) = u (ns k) t :=
    ae_all_iff.mpr fun k ↦ mem_weightedL2RangeSubmodule_iff.mp (hu (ns k))
  rw [SetLike.mem_coe, mem_weightedL2RangeSubmodule_iff]
  filter_upwards [hns, hae_u] with t ht_lim ht_eq
  have hcont : Continuous (fun x : EuclideanSpace 𝕜 ι ↦
      (φ t).hermitianRangeProj.toEuclideanLin x) :=
    (toEuclideanCLM (𝕜 := 𝕜) (φ t).hermitianRangeProj).continuous.congr fun x ↦ by
      simp [toEuclideanCLM_apply]
  exact tendsto_nhds_unique ((hcont.tendsto (g t)).comp ht_lim)
    (by simpa only [Function.comp_def, ht_eq] using ht_lim)

/-- `Matrix.weightedL2RangeSubmodule φ μ` is a complete Hilbert space. -/
instance completeSpace_weightedL2RangeSubmodule (φ : α → Matrix ι ι 𝕜) (μ : Measure α) :
    CompleteSpace (weightedL2RangeSubmodule φ μ) :=
  (isClosed_weightedL2RangeSubmodule φ μ).completeSpace_coe

private lemma aestronglyMeasurable_toEuclideanLin_apply {M : α → Matrix ι ι 𝕜} {μ : Measure α}
    (hM : AEMeasurable M μ) (g : Lp (EuclideanSpace 𝕜 ι) 2 μ) :
    AEStronglyMeasurable (fun t ↦ (M t).toEuclideanLin (g t)) μ :=
  (continuous_uncurry_toEuclideanCLM.comp_aestronglyMeasurable
    (hM.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable g))).congr
      (Eventually.of_forall fun t ↦ by simp [toEuclideanCLM_apply])

/-- For a measurable matrix weight `φ` and any `g ∈ Lp (EuclideanSpace 𝕜 ι) 2 μ`, the lifted
field `t ↦ (CFC.sqrt (φ t)).hermitianPseudoInverse.toEuclideanLin (g t)` is
`AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_hermitianPseudoInverse_sqrt_apply {φ : α → Matrix ι ι 𝕜}
    {μ : Measure α} (hφ : AEMeasurable φ μ) (g : Lp (EuclideanSpace 𝕜 ι) 2 μ) :
    AEStronglyMeasurable
      (fun t ↦ (CFC.sqrt (φ t)).hermitianPseudoInverse.toEuclideanLin (g t)) μ :=
  aestronglyMeasurable_toEuclideanLin_apply
    (measurable_hermitianPseudoInverse.comp_aemeasurable
      (measurable_cfc_sqrt.comp_aemeasurable hφ)) g

/-- For `g ∈ weightedL2RangeSubmodule φ μ` and a.e. PSD `φ`, applying `CFC.sqrt (φ t)` to the
lifted field `u t = (CFC.sqrt (φ t))⁺ (g t)` recovers `g t` a.e. -/
theorem toEuclideanLin_cfc_sqrt_hermitianPseudoInverse_ae_eq {φ : α → Matrix ι ι 𝕜}
    {μ : Measure α} (hφ : ∀ᵐ t ∂μ, (φ t).PosSemidef)
    {g : Lp (EuclideanSpace 𝕜 ι) 2 μ} (hg : g ∈ weightedL2RangeSubmodule φ μ) :
    ∀ᵐ t ∂μ,
      (CFC.sqrt (φ t)).toEuclideanLin
        ((CFC.sqrt (φ t)).hermitianPseudoInverse.toEuclideanLin (g t)) = g t := by
  rw [mem_weightedL2RangeSubmodule_iff] at hg
  filter_upwards [hφ, hg] with t ht hgt
  calc (CFC.sqrt (φ t)).toEuclideanLin
        ((CFC.sqrt (φ t)).hermitianPseudoInverse.toEuclideanLin (g t))
      = (CFC.sqrt (φ t) * (CFC.sqrt (φ t)).hermitianPseudoInverse).toEuclideanLin (g t) := by
        simp [toEuclideanLin, toLpLin_mul_same]
    _ = (CFC.sqrt (φ t)).hermitianRangeProj.toEuclideanLin (g t) := rfl
    _ = (φ t).hermitianRangeProj.toEuclideanLin (g t) := by rw [hermitianRangeProj_cfc_sqrt ht]
    _ = g t := hgt

/-- For `g ∈ weightedL2RangeSubmodule φ μ` and a.e. PSD `φ`, applying `φ t` to the lifted field
`u t = (CFC.sqrt (φ t))⁺ (g t)` equals `(CFC.sqrt (φ t)) (g t)` a.e. -/
theorem toEuclideanLin_hermitianPseudoInverse_sqrt_ae_eq {φ : α → Matrix ι ι 𝕜}
    {μ : Measure α} (hφ : ∀ᵐ t ∂μ, (φ t).PosSemidef)
    {g : Lp (EuclideanSpace 𝕜 ι) 2 μ} (hg : g ∈ weightedL2RangeSubmodule φ μ) :
    ∀ᵐ t ∂μ,
      (φ t).toEuclideanLin ((CFC.sqrt (φ t)).hermitianPseudoInverse.toEuclideanLin (g t)) =
        (CFC.sqrt (φ t)).toEuclideanLin (g t) := by
  filter_upwards [hφ, toEuclideanLin_cfc_sqrt_hermitianPseudoInverse_ae_eq hφ hg] with t ht hrec
  nth_rw 1 [← CFC.sqrt_mul_sqrt_self (φ t) ht.nonneg]
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  exact congrArg (CFC.sqrt (φ t)).toEuclideanLin hrec

/-- For a positive-semidefinite matrix `A`, the Euclidean operator norm of `CFC.sqrt A` is the
square root of the Euclidean operator norm of `A`. -/
theorem opNorm_toEuclideanCLM_cfc_sqrt {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    ‖toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt A)‖ = Real.sqrt ‖toEuclideanCLM (𝕜 := 𝕜) A‖ := by
  have hsqrt_h : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hsq : ‖toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt A)‖ ^ 2 = ‖toEuclideanCLM (𝕜 := 𝕜) A‖ := by
    have hcstar := CStarRing.norm_star_mul_self (x := toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt A))
    rw [← map_star, Matrix.star_eq_conjTranspose, hsqrt_h.eq, ← map_mul,
      CFC.sqrt_mul_sqrt_self A hA.nonneg] at hcstar
    linarith [sq ‖toEuclideanCLM (𝕜 := 𝕜) (CFC.sqrt A)‖]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- When `φ` is a.e. positive semidefinite with integrable operator norm
`t ↦ ‖toEuclideanCLM (φ t)‖`, for every `g ∈ Lp (EuclideanSpace 𝕜 ι) 2 μ` the vector field
`t ↦ (CFC.sqrt (φ t)).toEuclideanLin (g t)` is Bochner integrable. -/
theorem integrable_toEuclideanLin_cfc_sqrt_apply {φ : α → Matrix ι ι 𝕜} {μ : Measure α}
    (hφ_meas : AEMeasurable φ μ) (hφ_psd : ∀ᵐ t ∂μ, (φ t).PosSemidef)
    (hφ_int : Integrable (fun t ↦ ‖toEuclideanCLM (𝕜 := 𝕜) (φ t)‖) μ)
    (g : Lp (EuclideanSpace 𝕜 ι) 2 μ) :
    Integrable (fun t ↦ (CFC.sqrt (φ t)).toEuclideanLin (g t)) μ := by
  have haesm := aestronglyMeasurable_toEuclideanLin_apply
    (measurable_cfc_sqrt.comp_aemeasurable hφ_meas) g
  have hsqrt_memLp : MemLp (fun t ↦ Real.sqrt ‖toEuclideanCLM (𝕜 := 𝕜) (φ t)‖) 2 μ := by
    rw [memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hφ_int.aestronglyMeasurable)]
    exact hφ_int.congr (Eventually.of_forall fun t ↦ (Real.sq_sqrt (norm_nonneg _)).symm)
  refine (hsqrt_memLp.integrable_mul (Lp.memLp g).norm).mono' haesm ?_
  filter_upwards [hφ_psd] with t ht
  rw [← toEuclideanCLM_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans_eq
    (by rw [opNorm_toEuclideanCLM_cfc_sqrt ht]; rfl)

/-- Matrix-weighted `L²` inner product identity: if `φ` is positive semidefinite a.e. and
`g = φ^{1/2} u`, `h = φ^{1/2} v` a.e., then `∫ t, ⟪(φ t) (u t), v t⟫ ∂μ = ⟪g, h⟫_{L²}`. -/
theorem integral_inner_toEuclideanLin_eq_inner_Lp {φ : α → Matrix ι ι 𝕜} {μ : Measure α}
    (hφ : ∀ᵐ t ∂μ, (φ t).PosSemidef) {g h : Lp (EuclideanSpace 𝕜 ι) 2 μ}
    {u v : α → EuclideanSpace 𝕜 ι}
    (hgu : ∀ᵐ t ∂μ, (CFC.sqrt (φ t)).toEuclideanLin (u t) = g t)
    (hhv : ∀ᵐ t ∂μ, (CFC.sqrt (φ t)).toEuclideanLin (v t) = h t) :
    ∫ t, ⟪(φ t).toEuclideanLin (u t), v t⟫_𝕜 ∂μ = ⟪g, h⟫_𝕜 := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hφ, hgu, hhv] with t ht hgt hht
  have hsymm : (CFC.sqrt (φ t)).toEuclideanLin.IsSymmetric :=
    isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (φ t))).isHermitian
  calc ⟪(φ t).toEuclideanLin (u t), v t⟫_𝕜
      = ⟪(CFC.sqrt (φ t) * CFC.sqrt (φ t)).toEuclideanLin (u t), v t⟫_𝕜 := by
        rw [CFC.sqrt_mul_sqrt_self (φ t) ht.nonneg]
    _ = ⟪(CFC.sqrt (φ t)).toEuclideanLin ((CFC.sqrt (φ t)).toEuclideanLin (u t)), v t⟫_𝕜 := by
        simp [toEuclideanLin, toLpLin_mul_same]
    _ = ⟪(CFC.sqrt (φ t)).toEuclideanLin (u t), (CFC.sqrt (φ t)).toEuclideanLin (v t)⟫_𝕜 :=
        hsymm _ _
    _ = ⟪g t, h t⟫_𝕜 := by rw [hgt, hht]

end WeightedL2

end SpectralCore

/-! ### Albert's positive-semidefinite generalized Schur complement theorem -/

section AlbertSchur

section RangeKer

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Left range-projector absorption `A.hermitianRangeProj * B = B` is equivalent to kernel-projector
annihilation `(1 - A * A.hermitianPseudoInverse) * B = 0`. -/
theorem hermitianRangeProj_mul_eq_self_iff {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} :
    A.hermitianRangeProj * B = B ↔ (1 - A * A.hermitianPseudoInverse) * B = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm, hermitianRangeProj_def]

/-- For a Hermitian matrix `A`, the range of `B.toEuclideanLin` is contained in the range of
`A.toEuclideanLin` if and only if `A.hermitianRangeProj * B = B`. -/
theorem range_toEuclideanLin_le_iff_hermitianRangeProj_mul_eq_self [Fintype n] [DecidableEq n]
    {A : Matrix m m 𝕜} (hA : A.IsHermitian) {B : Matrix m n 𝕜} :
    LinearMap.range B.toEuclideanLin ≤ LinearMap.range A.toEuclideanLin ↔
      A.hermitianRangeProj * B = B := by
  refine ⟨fun h ↦ toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_), fun h ↦ ?_⟩
  · rw [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    exact (toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hA (B.toEuclideanLin x)).mpr
      (h ⟨x, rfl⟩)
  · rintro _ ⟨x, rfl⟩
    apply (toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hA (B.toEuclideanLin x)).mp
    have hx := LinearMap.congr_fun (congrArg toEuclideanLin h) x
    simpa only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using hx

/-- For a Hermitian matrix `A`, the range of `B.toEuclideanLin` is contained in the range of
`A.toEuclideanLin` if and only if `(1 - A * A.hermitianPseudoInverse) * B = 0`. -/
theorem range_toEuclideanLin_le_iff_one_sub_mul_hermitianPseudoInverse_mul_eq_zero
    [Fintype n] [DecidableEq n] {A : Matrix m m 𝕜} (hA : A.IsHermitian) {B : Matrix m n 𝕜} :
    LinearMap.range B.toEuclideanLin ≤ LinearMap.range A.toEuclideanLin ↔
      (1 - A * A.hermitianPseudoInverse) * B = 0 :=
  (range_toEuclideanLin_le_iff_hermitianRangeProj_mul_eq_self hA).trans
    hermitianRangeProj_mul_eq_self_iff

/-- For an invertible Hermitian matrix `A`, the orthogonal kernel projector
`1 - A * A.hermitianPseudoInverse` vanishes. -/
theorem one_sub_mul_hermitianPseudoInverse_of_isUnit {A : Matrix m m 𝕜} (hA : A.IsHermitian)
    (hu : IsUnit A) : 1 - A * A.hermitianPseudoInverse = 0 := by
  rw [hermitianPseudoInverse_of_isUnit hA hu,
    mul_nonsing_inv A ((isUnit_iff_isUnit_det A).mp hu), sub_self]

/-- For a positive-definite matrix `A`, `1 - A * A.hermitianPseudoInverse = 0`. -/
theorem one_sub_mul_hermitianPseudoInverse_of_posDef {A : Matrix m m 𝕜} (hA : A.PosDef) :
    1 - A * A.hermitianPseudoInverse = 0 :=
  one_sub_mul_hermitianPseudoInverse_of_isUnit hA.isHermitian hA.isUnit

/-- For a positive-definite matrix `A` and any compatible `B`,
`(1 - A * A.hermitianPseudoInverse) * B = 0`. -/
theorem one_sub_mul_hermitianPseudoInverse_mul_of_posDef {A : Matrix m m 𝕜} (hA : A.PosDef)
    (B : Matrix m n 𝕜) : (1 - A * A.hermitianPseudoInverse) * B = 0 := by
  rw [one_sub_mul_hermitianPseudoInverse_of_posDef hA, Matrix.zero_mul]

end RangeKer

/-- Right range-projector absorption `B * D.hermitianRangeProj = B` is equivalent to right
kernel-projector annihilation `B * (1 - D * D.hermitianPseudoInverse) = 0`. -/
theorem mul_hermitianRangeProj_eq_self_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {B : Matrix m n 𝕜} {D : Matrix n n 𝕜} :
    B * D.hermitianRangeProj = B ↔ B * (1 - D * D.hermitianPseudoInverse) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm, hermitianRangeProj_def]

/-- A `2 × 2` block-diagonal matrix over an `RCLike` field is positive semidefinite if and only if
both diagonal blocks are positive semidefinite. -/
theorem posSemidef_fromBlocks_zero_iff {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Finite n]
    {A : Matrix m m 𝕜} {D : Matrix n n 𝕜} :
    (fromBlocks A (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) D).PosSemidef ↔
      A.PosSemidef ∧ D.PosSemidef := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hA, hD⟩ ↦ ?_⟩
  · simpa only [toBlocks_fromBlocks₁₁] using h.toBlocks₁₁
  · simpa only [toBlocks_fromBlocks₂₂] using h.toBlocks₂₂
  · refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_fromBlocks_iff.mpr ⟨hA.isHermitian, conjTranspose_zero, conjTranspose_zero,
        hD.isHermitian⟩) fun x ↦ ?_
    rw [← Sum.elim_comp_inl_inr x, Function.star_sumElim, fromBlocks_mulVec, dotProduct_block]
    simp only [zero_mulVec, add_zero, zero_add]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

section BlockAlbert₁₁

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Finite n] [DecidableEq m]

/-- **Albert's positive-semidefinite generalized Schur complement theorem** (`(1,1)` pivot):
for square matrices `A : Matrix m m 𝕜`, `D : Matrix n n 𝕜` and off-diagonal block
`B : Matrix m n 𝕜` over an `RCLike` field, `(fromBlocks A B Bᴴ D).PosSemidef` holds if and only if
`A` is positive semidefinite, `(1 - A * A.hermitianPseudoInverse) * B = 0`, and the generalized
Schur complement `D - Bᴴ * A.hermitianPseudoInverse * B` is positive semidefinite. -/
theorem posSemidef_fromBlocks_iff_hermitianPseudoInverse₁₁
    {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {D : Matrix n n 𝕜} :
    (fromBlocks A B Bᴴ D).PosSemidef ↔
      A.PosSemidef ∧ (1 - A * A.hermitianPseudoInverse) * B = 0 ∧
        (D - Bᴴ * A.hermitianPseudoInverse * B).PosSemidef := by
  classical
  let _ := Fintype.ofFinite n
  refine ⟨fun h ↦ ?_, fun ⟨hA, hker, hS⟩ ↦ ?_⟩
  · have hA : A.PosSemidef := by simpa only [toBlocks_fromBlocks₁₁] using h.toBlocks₁₁
    have hrange : LinearMap.range B.toEuclideanLin ≤ LinearMap.range A.toEuclideanLin := by
      simpa only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂] using
        h.range_toEuclideanLin_toBlocks₁₂_le
    exact ⟨hA, (range_toEuclideanLin_le_iff_one_sub_mul_hermitianPseudoInverse_mul_eq_zero
      hA.isHermitian).mp hrange,
      h.schur_complement₁₁ (isHermitian_hermitianPseudoInverse A)
        (hermitianPseudoInverse_mul_self_mul A)⟩
  · have habs : A * A.hermitianPseudoInverse * B = B := by
      rw [← hermitianRangeProj_def]
      exact hermitianRangeProj_mul_eq_self_iff.mpr hker
    have habs' : Bᴴ * A.hermitianPseudoInverse * A = Bᴴ := by
      simpa only [conjTranspose_mul, (isHermitian_hermitianPseudoInverse A).eq,
        hA.isHermitian.eq, Matrix.mul_assoc] using congrArg conjTranspose habs
    let U : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks 1 (A.hermitianPseudoInverse * B) 0 1
    have hcong : Uᴴ * fromBlocks A 0 0 (D - Bᴴ * A.hermitianPseudoInverse * B) * U =
        fromBlocks A B Bᴴ D := by
      simp only [U, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
        conjTranspose_mul, (isHermitian_hermitianPseudoInverse A).eq, fromBlocks_multiply,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        ← Matrix.mul_assoc, habs, habs', add_sub_cancel]
    rw [← hcong]
    exact (posSemidef_fromBlocks_zero_iff.mpr ⟨hA, hS⟩).conjTranspose_mul_mul_same U

/-- Range-projector form of Albert's `(1,1)` positive-semidefinite generalized Schur complement
theorem. -/
theorem posSemidef_fromBlocks_iff_hermitianRangeProj₁₁
    {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {D : Matrix n n 𝕜} :
    (fromBlocks A B Bᴴ D).PosSemidef ↔
      A.PosSemidef ∧ A.hermitianRangeProj * B = B ∧
        (D - Bᴴ * A.hermitianPseudoInverse * B).PosSemidef := by
  rw [posSemidef_fromBlocks_iff_hermitianPseudoInverse₁₁, hermitianRangeProj_mul_eq_self_iff]

end BlockAlbert₁₁

/-- **Albert's positive-semidefinite generalized Schur complement theorem** (`(2,2)` pivot):
`(fromBlocks A B Bᴴ D).PosSemidef` holds if and only if `D` is positive semidefinite,
`B * (1 - D * D.hermitianPseudoInverse) = 0`, and `A - B * D.hermitianPseudoInverse * Bᴴ` is
positive semidefinite. -/
theorem posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂
    {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {D : Matrix n n 𝕜} :
    (fromBlocks A B Bᴴ D).PosSemidef ↔
      D.PosSemidef ∧ B * (1 - D * D.hermitianPseudoInverse) = 0 ∧
        (A - B * D.hermitianPseudoInverse * Bᴴ).PosSemidef := by
  rw [← posSemidef_submatrix_equiv (Equiv.sumComm n m), Equiv.sumComm_apply,
    fromBlocks_submatrix_sum_swap_sum_swap]
  have h11 := posSemidef_fromBlocks_iff_hermitianPseudoInverse₁₁ (A := D) (B := Bᴴ) (D := A)
  simp only [conjTranspose_conjTranspose] at h11
  rw [h11]
  refine and_congr_right fun _ ↦ and_congr ⟨fun h ↦ ?_, fun h ↦ ?_⟩ Iff.rfl
  · simpa only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, conjTranspose_zero,
      conjTranspose_conjTranspose, (isHermitian_mul_hermitianPseudoInverse D).eq] using
        congrArg conjTranspose h
  · simpa only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, conjTranspose_zero,
      (isHermitian_mul_hermitianPseudoInverse D).eq] using congrArg conjTranspose h

/-- Real `transpose` specialization of Albert's `(1,1)` positive-semidefinite generalized Schur
complement theorem. -/
theorem posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₁₁
    {m n : Type*} [Fintype m] [Finite n] [DecidableEq m]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} :
    (fromBlocks A B Bᵀ D).PosSemidef ↔
      A.PosSemidef ∧ (1 - A * A.hermitianPseudoInverse) * B = 0 ∧
        (D - Bᵀ * A.hermitianPseudoInverse * B).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_fromBlocks_iff_hermitianPseudoInverse₁₁ (A := A) (B := B) (D := D)

/-- Real `transpose` specialization of Albert's `(2,2)` positive-semidefinite generalized Schur
complement theorem. -/
theorem posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₂₂
    {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ} :
    (fromBlocks A B Bᵀ D).PosSemidef ↔
      D.PosSemidef ∧ B * (1 - D * D.hermitianPseudoInverse) = 0 ∧
        (A - B * D.hermitianPseudoInverse * Bᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_fromBlocks_iff_hermitianPseudoInverse₂₂ (A := A) (B := B) (D := D)

section ScalarSlack

private lemma spectral_smul_one_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {c : ℝ} (hc : ∀ x ∈ spectrum ℝ A, c ≤ x) :
    c • (1 : Matrix n n 𝕜) ≤ A := by
  have hsub : A - c • (1 : Matrix n n 𝕜) = cfc (fun x : ℝ ↦ x - c) A := by
    rw [cfc_sub (fun x : ℝ ↦ x) (fun _ : ℝ ↦ c) A
      (A.finite_real_spectrum.continuousOn _) (A.finite_real_spectrum.continuousOn _),
      cfc_id' ℝ A hA.isSelfAdjoint, cfc_const c A hA.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  rw [Matrix.le_iff, ← nonneg_iff_posSemidef, hsub]
  exact cfc_nonneg fun x hx ↦ sub_nonneg.mpr (hc x hx)

/-- **Archimedean positive-definite Loewner dominance**: for any Hermitian matrix `M` and
positive-definite matrix `A` over an `RCLike` field, there exists a nonnegative real scalar `ω ≥ 0`
such that `M + ω • A` is positive semidefinite. -/
theorem PosDef.exists_nonneg_posSemidef_add_smul {𝕜 n : Type*} [RCLike 𝕜] [Finite n]
    {M A : Matrix n n 𝕜} (hM : M.IsHermitian) (hA : A.PosDef) :
    ∃ ω : ℝ, 0 ≤ ω ∧ (M + ω • A).PosSemidef := by
  classical
  let _ := Fintype.ofFinite n
  by_cases hn : Nonempty n
  · obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ hA.isHermitian.eigenvalues
      Finset.univ_nonempty
    obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ
      (fun i ↦ -hM.eigenvalues i) Finset.univ_nonempty
    let μ : ℝ := hA.isHermitian.eigenvalues i_min
    let L : ℝ := max 0 (-hM.eigenvalues i_max)
    have hμ_pos : 0 < μ := hA.eigenvalues_pos i_min
    have hL_nonneg : 0 ≤ L := le_max_left 0 _
    refine ⟨L / μ, div_nonneg hL_nonneg hμ_pos.le, nonneg_iff_posSemidef.mp ?_⟩
    have hA_loewner := spectral_smul_one_le hA.isHermitian (c := μ) fun x hx ↦ by
      rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hi_min i (Finset.mem_univ i)
    have hM_loewner := spectral_smul_one_le hM (c := -L) fun x hx ↦ by
      rw [hM.spectrum_real_eq_range_eigenvalues] at hx
      obtain ⟨i, rfl⟩ := hx
      have hi : -hM.eigenvalues i ≤ L :=
        (hi_max i (Finset.mem_univ i)).trans (le_max_right 0 _)
      linarith
    have hscale : L • (1 : Matrix n n 𝕜) ≤ (L / μ) • A := by
      rw [Matrix.le_iff] at hA_loewner ⊢
      have hsmul := hA_loewner.smul (div_nonneg hL_nonneg hμ_pos.le)
      rwa [smul_sub, smul_smul, div_mul_cancel₀ L hμ_pos.ne'] at hsmul
    calc (0 : Matrix n n 𝕜) = (-L) • 1 + L • 1 := by simp
      _ ≤ M + (L / μ) • A := add_le_add hM_loewner hscale
  · rw [not_nonempty_iff] at hn
    exact ⟨0, le_rfl, by rw [zero_smul, add_zero]; exact ⟨Subsingleton.elim _ _,
      fun x ↦ by simp [Subsingleton.elim x 0]⟩⟩

/-- **Parametric scalar-slack block feasibility** over `𝕜`: for Hermitian `Z₁₁` and
positive-definite `A`, there exists `ω ≥ 0` making `fromBlocks Z₀₀ Z₀₁ Z₀₁ᴴ (Z₁₁ + ω • A)`
positive semidefinite if and only if `Z₀₀` is positive semidefinite and
`(1 - Z₀₀ * Z₀₀.hermitianPseudoInverse) * Z₀₁ = 0`. -/
theorem exists_nonneg_posSemidef_fromBlocks_add_smul_iff_of_isHermitian
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Finite n] [DecidableEq m]
    {Z₀₀ : Matrix m m 𝕜} {Z₀₁ : Matrix m n 𝕜} {Z₁₁ A : Matrix n n 𝕜}
    (hZ₁₁ : Z₁₁.IsHermitian) (hA : A.PosDef) :
    (∃ ω : ℝ, 0 ≤ ω ∧ (fromBlocks Z₀₀ Z₀₁ Z₀₁ᴴ (Z₁₁ + ω • A)).PosSemidef) ↔
      Z₀₀.PosSemidef ∧ (1 - Z₀₀ * Z₀₀.hermitianPseudoInverse) * Z₀₁ = 0 := by
  refine ⟨fun ⟨ω, _, hpsd⟩ ↦ ?_, fun ⟨hZ₀₀, hker⟩ ↦ ?_⟩
  · rw [posSemidef_fromBlocks_iff_hermitianPseudoInverse₁₁] at hpsd
    exact ⟨hpsd.1, hpsd.2.1⟩
  · have hM : (Z₁₁ - Z₀₁ᴴ * Z₀₀.hermitianPseudoInverse * Z₀₁).IsHermitian :=
      hZ₁₁.sub (by
        simpa only [Matrix.mul_assoc] using
          isHermitian_conjTranspose_mul_mul Z₀₁ (isHermitian_hermitianPseudoInverse Z₀₀))
    obtain ⟨ω, hω, hdom⟩ := hA.exists_nonneg_posSemidef_add_smul hM
    refine ⟨ω, hω, posSemidef_fromBlocks_iff_hermitianPseudoInverse₁₁.mpr ⟨hZ₀₀, hker, ?_⟩⟩
    have heq : Z₁₁ + ω • A - Z₀₁ᴴ * Z₀₀.hermitianPseudoInverse * Z₀₁ =
        (Z₁₁ - Z₀₁ᴴ * Z₀₀.hermitianPseudoInverse * Z₀₁) + ω • A := by abel
    rwa [heq]

/-- **Parametric scalar-slack block feasibility** over `ℝ`: for symmetric `Z₁₁` and
positive-definite `A`, there exists `ω ≥ 0` making `fromBlocks Z₀₀ Z₀₁ Z₀₁ᵀ (Z₁₁ + ω • A)`
positive semidefinite if and only if `Z₀₀` is positive semidefinite and
`(1 - Z₀₀ * Z₀₀.hermitianPseudoInverse) * Z₀₁ = 0`. -/
theorem exists_nonneg_posSemidef_fromBlocks_add_smul_iff
    {m n : Type*} [Fintype m] [Finite n] [DecidableEq m]
    {Z₀₀ : Matrix m m ℝ} {Z₀₁ : Matrix m n ℝ} {Z₁₁ A : Matrix n n ℝ}
    (hZ₁₁ : Z₁₁.IsSymm) (hA : A.PosDef) :
    (∃ ω : ℝ, 0 ≤ ω ∧ (fromBlocks Z₀₀ Z₀₁ Z₀₁ᵀ (Z₁₁ + ω • A)).PosSemidef) ↔
      Z₀₀.PosSemidef ∧ (1 - Z₀₀ * Z₀₀.hermitianPseudoInverse) * Z₀₁ = 0 := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    exists_nonneg_posSemidef_fromBlocks_add_smul_iff_of_isHermitian
      (isHermitian_iff_isSymm.mpr hZ₁₁) hA

end ScalarSlack

end AlbertSchur

section Witnesses

/-! ### Non-vacuity and sharpness witnesses -/

/-- Explicit rank-1 singular `2 × 2` complex positive-semidefinite matrix witness
`A = [[1, I], [-I, 1]]`: `A` is positive semidefinite with `A.det = 0`,
`A.hermitianPseudoInverse = (1/4) • A`, and `A.hermitianRangeProj = (1/2) • A`.
Also includes a non-Hermitian matrix whose Hermitian pseudoinverse vanishes. -/
theorem exists_singular_complex_hermitianPseudoInverse_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A.PosSemidef ∧ A.det = 0 ∧
      A.hermitianPseudoInverse = ((4 : ℝ)⁻¹ : ℂ) • A ∧
      A.hermitianRangeProj = ((2 : ℝ)⁻¹ : ℂ) • A ∧
      ¬ B.IsHermitian ∧ B.hermitianPseudoInverse = 0 := by
  let B₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else Complex.I) else 0
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then 1 else Complex.I) else (if j = 0 then -Complex.I else 1)
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hA_eq : A = B₁ᴴ * B₁ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B₁, Matrix.mul_apply, conjTranspose_apply]
  have hA_psd : A.PosSemidef := hA_eq ▸ Matrix.posSemidef_conjTranspose_mul_self B₁
  have hA_sq : A * A = (2 : ℂ) • A := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf
  have hhalf_herm : (((2 : ℝ)⁻¹ : ℂ) • A).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, hA_psd.isHermitian.eq]; simp
  have hpinv : A.hermitianPseudoInverse = ((4 : ℝ)⁻¹ : ℂ) • A := by
    symm
    refine eq_hermitianPseudoInverse_of_penrose hA_psd.isHermitian ?_ ?_ ?_ ?_
    · rw [Matrix.mul_smul, Matrix.smul_mul, hA_sq, Matrix.smul_mul, hA_sq, smul_smul, smul_smul]
      have h1 : ((4 : ℝ)⁻¹ : ℂ) * 2 * 2 = 1 := by norm_num
      rw [h1, one_smul]
    · rw [Matrix.smul_mul, Matrix.mul_smul, hA_sq, Matrix.smul_mul, Matrix.smul_mul, hA_sq,
        smul_smul, smul_smul, smul_smul]
      have h1 : ((4 : ℝ)⁻¹ : ℂ) * ((4 : ℝ)⁻¹ : ℂ) * 2 * 2 = ((4 : ℝ)⁻¹ : ℂ) := by norm_num
      rw [h1]
    · rw [Matrix.mul_smul, hA_sq, smul_smul]
      have h1 : ((4 : ℝ)⁻¹ : ℂ) * 2 = ((2 : ℝ)⁻¹ : ℂ) := by norm_num
      rw [h1]; exact hhalf_herm
    · rw [Matrix.smul_mul, hA_sq, smul_smul]
      have h1 : ((4 : ℝ)⁻¹ : ℂ) * 2 = ((2 : ℝ)⁻¹ : ℂ) := by norm_num
      rw [h1]; exact hhalf_herm
  have hproj : A.hermitianRangeProj = ((2 : ℝ)⁻¹ : ℂ) • A := by
    rw [hermitianRangeProj, hpinv, Matrix.mul_smul, hA_sq, smul_smul]
    have h1 : ((4 : ℝ)⁻¹ : ℂ) * 2 = ((2 : ℝ)⁻¹ : ℂ) := by norm_num
    rw [h1]
  have hB_not_herm : ¬ B.IsHermitian := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1; simp [B, conjTranspose_apply] at h01
  exact ⟨A, B, hA_psd, by simp [Matrix.det_fin_two, A], hpinv, hproj, hB_not_herm,
    hermitianPseudoInverse_of_not_isHermitian hB_not_herm⟩

/-- Grazing kernel-obstruction witness on `Fin 1 ⊕ Fin 1` over `ℝ`: for `Z₀₀ = 0` and any nonzero
`1 × 1` off-diagonal block `B = [[b]]` (`b ≠ 0`), `(1 - Z₀₀ * Z₀₀⁺) * B ≠ 0` and
`fromBlocks Z₀₀ B Bᵀ [[c]]` fails to be positive semidefinite for every scalar `c : ℝ`. -/
theorem exists_grazing_obstruction_fromBlocks_witness :
    ∃ (Z₀₀ : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 1) ℝ),
      Z₀₀ = 0 ∧ B ≠ 0 ∧ (1 - Z₀₀ * Z₀₀.hermitianPseudoInverse) * B ≠ 0 ∧
        ∀ c : ℝ, ¬ (fromBlocks Z₀₀ B Bᵀ (Matrix.of fun _ _ ↦ c)).PosSemidef := by
  let B : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hB : B ≠ 0 := fun h ↦ by simpa [B] using congrFun (congrFun h 0) 0
  refine ⟨0, B, rfl, hB, by simpa [hermitianPseudoInverse_zero] using hB, fun c hpsd ↦ ?_⟩
  rw [posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₁₁] at hpsd
  exact hB (by simpa [hermitianPseudoInverse_zero] using hpsd.2.1)

/-- Singular-pivot positive-semidefinite block witness on `Fin 2 ⊕ Fin 1` over `ℝ`:
`Z₀₀ = diag(1, 0)` is singular (`Z₀₀.det = 0`), `Z₀₁ = [2, 0]ᵀ` is nonzero yet lies in the range
of `Z₀₀`, and `Z₁₁ = [[5]]` has positive-semidefinite generalized Schur complement `[[1]]`,
yielding `(fromBlocks Z₀₀ Z₀₁ Z₀₁ᵀ Z₁₁).PosSemidef`. -/
theorem exists_singular_pivot_albert_schur_witness :
    ∃ (Z₀₀ : Matrix (Fin 2) (Fin 2) ℝ) (Z₀₁ : Matrix (Fin 2) (Fin 1) ℝ)
      (Z₁₁ : Matrix (Fin 1) (Fin 1) ℝ),
      Z₀₀.PosSemidef ∧ Z₀₀.det = 0 ∧ Z₀₁ ≠ 0 ∧
        (1 - Z₀₀ * Z₀₀.hermitianPseudoInverse) * Z₀₁ = 0 ∧
        (fromBlocks Z₀₀ Z₀₁ Z₀₁ᵀ Z₁₁).PosSemidef := by
  let Z₀₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let Z₀₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 2 else 0
  let Z₁₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 5
  have hZ₀₀_eq : Z₀₀ = Z₀₀ᴴ * Z₀₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z₀₀, Matrix.mul_apply]
  have hZ₀₀_psd : Z₀₀.PosSemidef := hZ₀₀_eq ▸ posSemidef_conjTranspose_mul_self Z₀₀
  have hZ₀₀_idem : Z₀₀ * Z₀₀ = Z₀₀ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Z₀₀, Matrix.mul_apply]
  have hpinv : Z₀₀.hermitianPseudoInverse = Z₀₀ :=
    (eq_hermitianPseudoInverse_of_penrose hZ₀₀_psd.isHermitian
      (by rw [hZ₀₀_idem, hZ₀₀_idem]) (by rw [hZ₀₀_idem, hZ₀₀_idem])
      (hZ₀₀_idem.symm ▸ hZ₀₀_psd.isHermitian) (hZ₀₀_idem.symm ▸ hZ₀₀_psd.isHermitian)).symm
  have hker : (1 - Z₀₀ * Z₀₀.hermitianPseudoInverse) * Z₀₁ = 0 := by
    rw [hpinv, hZ₀₀_idem]
    ext i j; fin_cases j; fin_cases i <;> simp [Z₀₀, Z₀₁, Matrix.mul_apply]
  have hschur : (Z₁₁ - Z₀₁ᵀ * Z₀₀.hermitianPseudoInverse * Z₀₁).PosSemidef := by
    have heq : Z₁₁ - Z₀₁ᵀ * Z₀₀.hermitianPseudoInverse * Z₀₁ = 1 := by
      rw [hpinv]; ext i j; fin_cases i; fin_cases j
      simp [Z₀₀, Z₀₁, Z₁₁, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    exact heq ▸ PosSemidef.one
  have hZ₀₁_ne : Z₀₁ ≠ 0 := fun h ↦ by simpa [Z₀₁] using congrFun (congrFun h 0) 0
  exact ⟨Z₀₀, Z₀₁, Z₁₁, hZ₀₀_psd, by simp [Matrix.det_fin_two, Z₀₀], hZ₀₁_ne, hker,
    posSemidef_fromBlocks_transpose_iff_hermitianPseudoInverse₁₁.mpr ⟨hZ₀₀_psd, hker, hschur⟩⟩

end Witnesses

end Matrix
