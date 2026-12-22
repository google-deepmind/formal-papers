/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.Matrix.SymmetricNuclearDuality
import TauCeti.Analysis.InnerProductSpace.Polar.Unitary
import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block

/-!
# Unitary Polar Decomposition, Hermitian Symmetry Factors, and Block Congruence

For finite matrices over star-rings and `RCLike` scalar fields `𝕜` ($\mathbb{R}$ or $\mathbb{C}$),
this module develops:

1. **Symmetry matrices (`Matrix.IsSymmetry`)**: Hermitian unitary involutions ($V = V^* = V^{-1}$),
   including sign involutions $1$, $-1$, block-diagonal sums `fromBlocks V₁ 0 0 V₂`, permutation
   conjugates, and congruence invariance of positive semidefinite and positive definite matrices.
2. **Unitary polar decomposition and modulus intertwining**: positive-semidefinite square-root
   cancellation (`Matrix.PosSemidef.sq_inj`), simultaneous left/right unitary polar factors
   $A = U |A| = |A^*| U = |A^*|^{1/2} U |A|^{1/2}$ with $|A^*| = U |A| U^*$, Hermitian symmetry
   polar factorization $H = V |H|$ with $V$ commuting with $|H|$, and the Bourin–Lee block
   positivity criterion `fromBlocks (CFC.abs Zᴴ) Z Zᴴ (CFC.abs Z) ≥ 0`.
3. **Partitioned block congruences**: block swap, doubled-sum and Hadamard symmetrizations of
   positive partitioned $2 \times 2$ block matrices, polar-absorbed positive block forms, and the
   quadratic-form embedding for pairs $\pm S \le T$.

## Main declarations

- `Matrix.IsSymmetry`, `Matrix.isSymmetry_def`, `Matrix.isSymmetry_iff`,
  `Matrix.IsSymmetry.isHermitian`, `Matrix.IsSymmetry.mem_unitaryGroup`,
  `Matrix.IsSymmetry.conjTranspose_eq`, `Matrix.IsSymmetry.mul_self`,
  `Matrix.isSymmetry_iff_isHermitian_mul_self`, `Matrix.isSymmetry_one`,
  `Matrix.isSymmetry_neg_one`, `Matrix.IsSymmetry.neg`, `Matrix.IsSymmetry.fromBlocks`,
  `Matrix.IsSymmetry.submatrix_equiv`, `Matrix.IsSymmetry.conj_posSemidef`,
  `Matrix.IsSymmetry.conj_posDef`, `Matrix.IsSymmetry.isHermitian_conj`.
- `Matrix.toEuclideanLin_abs_eq_operatorAbs`, `Matrix.PosSemidef.sq_inj`,
  `Matrix.PosSemidef.eq_abs_of_mul_self_eq`, `Matrix.exists_unitary_polar_package`,
  `Matrix.exists_unitary_mul_abs_eq`, `Matrix.exists_abs_mul_unitary_eq`,
  `Matrix.exists_sqrt_abs_mul_unitary_mul_sqrt_abs_eq`,
  `Matrix.posSemidef_fromBlocks_abs_conjTranspose_abs`,
  `Matrix.IsHermitian.exists_isSymmetry_mul_abs_eq`.
- `Matrix.PosSemidef.fromBlocks_swap`, `Matrix.PosSemidef.fromBlocks_add_rev`,
  `Matrix.PosSemidef.fromBlocks_hadamard_rev`, `Matrix.PosSemidef.fromBlocks_abs_of_polar`,
  `Matrix.IsHermitian.fromBlocks_posSemidef_of_neg_le_and_le`.
- `Matrix.exists_nilpotent_polar_fin_two`, `Matrix.exists_nontrivial_isSymmetry_fin_two`.

## References

* Jean-Christophe Bourin, Eun-Young Lee, *Diagonal and off-diagonal blocks of positive definite
  partitioned matrices*, arXiv:2307.02034 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### Symmetry Matrices -/

section Symmetry

variable {n m R : Type*}

/-- A square matrix `V` is a **symmetry matrix** if it is both Hermitian (`Vᴴ = V`) and unitary
(`V ∈ unitaryGroup n R`), equivalently `V = Vᴴ = V⁻¹`. -/
def IsSymmetry [Fintype n] [DecidableEq n] [CommRing R] [StarRing R] (V : Matrix n n R) : Prop :=
  V.IsHermitian ∧ V ∈ unitaryGroup n R

/-- Definitional expansion of `Matrix.IsSymmetry`. -/
theorem isSymmetry_def [Fintype n] [DecidableEq n] [CommRing R] [StarRing R] (V : Matrix n n R) :
    V.IsSymmetry ↔ V.IsHermitian ∧ V ∈ unitaryGroup n R := by rfl

/-- Characterization of `Matrix.IsSymmetry` as Hermitian plus unitary membership. -/
@[simp, grind =]
theorem isSymmetry_iff [Fintype n] [DecidableEq n] [CommRing R] [StarRing R] (V : Matrix n n R) :
    V.IsSymmetry ↔ V.IsHermitian ∧ V ∈ unitaryGroup n R := Iff.rfl

variable [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- A symmetry matrix is Hermitian. -/
theorem IsSymmetry.isHermitian {V : Matrix n n R} (hV : V.IsSymmetry) : V.IsHermitian := hV.1

/-- A symmetry matrix belongs to the unitary group. -/
theorem IsSymmetry.mem_unitaryGroup {V : Matrix n n R} (hV : V.IsSymmetry) :
    V ∈ unitaryGroup n R := hV.2

/-- The conjugate transpose of a symmetry matrix equals itself. -/
theorem IsSymmetry.conjTranspose_eq {V : Matrix n n R} (hV : V.IsSymmetry) : Vᴴ = V := hV.1.eq

/-- Every symmetry matrix is an involution: `V * V = 1`. -/
theorem IsSymmetry.mul_self {V : Matrix n n R} (hV : V.IsSymmetry) : V * V = 1 := by
  have hu : star V * V = 1 := mem_unitaryGroup_iff'.mp hV.2
  simpa only [star_eq_conjTranspose, hV.conjTranspose_eq] using hu

/-- A matrix is a symmetry matrix iff it is Hermitian and squares to `1`. -/
theorem isSymmetry_iff_isHermitian_mul_self (V : Matrix n n R) :
    V.IsSymmetry ↔ V.IsHermitian ∧ V * V = 1 := by
  refine ⟨fun h ↦ ⟨h.isHermitian, h.mul_self⟩, fun ⟨hH, hsq⟩ ↦ ⟨hH, ?_⟩⟩
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hH.eq, hsq]

/-- The identity matrix is a symmetry matrix. -/
theorem isSymmetry_one : (1 : Matrix n n R).IsSymmetry :=
  ⟨isHermitian_one, one_mem _⟩

/-- The negative identity matrix `-1` is a symmetry matrix. -/
theorem isSymmetry_neg_one : (-1 : Matrix n n R).IsSymmetry := by
  rw [isSymmetry_iff_isHermitian_mul_self]
  exact ⟨isHermitian_one.neg, by simp⟩

/-- Negating a symmetry matrix preserves `Matrix.IsSymmetry`. -/
theorem IsSymmetry.neg {V : Matrix n n R} (hV : V.IsSymmetry) : (-V).IsSymmetry := by
  rw [isSymmetry_iff_isHermitian_mul_self]
  exact ⟨hV.isHermitian.neg, by simp [hV.mul_self]⟩

/-- The block-diagonal matrix `fromBlocks V₁ 0 0 V₂` of two symmetry matrices is a symmetry matrix.
-/
theorem IsSymmetry.fromBlocks [Fintype m] [DecidableEq m] {V₁ : Matrix n n R}
    {V₂ : Matrix m m R} (hV₁ : V₁.IsSymmetry) (hV₂ : V₂.IsSymmetry) :
    (Matrix.fromBlocks V₁ 0 0 V₂).IsSymmetry := by
  refine ⟨?_, fromBlocks_zero_zero_mem_unitary_iff.mpr ⟨hV₁.2, hV₂.2⟩⟩
  simp only [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero,
    hV₁.conjTranspose_eq, hV₂.conjTranspose_eq]

/-- Reindexing a symmetry matrix along an equivalence `m ≃ n` preserves `Matrix.IsSymmetry`. -/
theorem IsSymmetry.submatrix_equiv [Fintype m] [DecidableEq m] (e : m ≃ n) {V : Matrix n n R}
    (hV : V.IsSymmetry) : (V.submatrix e e).IsSymmetry :=
  ⟨hV.isHermitian.submatrix e, submatrix_equiv_mem_unitary.mpr hV.2⟩

/-- Conjugating a Hermitian matrix by a symmetry matrix yields a Hermitian matrix. -/
theorem IsSymmetry.isHermitian_conj {V A : Matrix n n R} (hV : V.IsSymmetry) (hA : A.IsHermitian) :
    (V * A * V).IsHermitian := by
  simpa only [hV.conjTranspose_eq] using isHermitian_mul_mul_conjTranspose V hA

/-- Conjugating a positive semidefinite matrix by a symmetry matrix preserves `PosSemidef`. -/
theorem IsSymmetry.conj_posSemidef [PartialOrder R] {V A : Matrix n n R} (hV : V.IsSymmetry)
    (hA : A.PosSemidef) : (V * A * V).PosSemidef := by
  simpa only [hV.conjTranspose_eq] using hA.mul_mul_conjTranspose_same V

/-- Conjugating a positive definite matrix by a symmetry matrix preserves `PosDef`. -/
theorem IsSymmetry.conj_posDef [PartialOrder R] {V A : Matrix n n R} (hV : V.IsSymmetry)
    (hA : A.PosDef) : (V * A * V).PosDef := by
  have hinj : Function.Injective (V.vecMul) :=
    Matrix.vecMul_injective_of_isUnit ((Unitary.toUnits ⟨V, hV.2⟩).isUnit)
  simpa only [hV.conjTranspose_eq] using hA.mul_mul_conjTranspose_same hinj

end Symmetry

/-! ### Unitary Polar Decomposition and Square-Root Intertwining -/

section UnitaryPolarDecomposition

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

section SqInj

variable [DecidableEq n]

/-- The Euclidean linear map of the matrix modulus `CFC.abs A` coincides with
`A.toEuclideanLin.operatorAbs`. -/
theorem toEuclideanLin_abs_eq_operatorAbs (A : Matrix n n 𝕜) :
    (CFC.abs A).toEuclideanLin = A.toEuclideanLin.operatorAbs := by
  refine LinearMap.IsPositive.eq_operatorAbs
    (isPositive_toEuclideanLin_iff.mpr (posSemidef_abs A)) ?_
  rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← toLpLin_mul_same, ← toLpLin_mul_same,
    abs_mul_self A]

end SqInj

section AbsUniqueness

attribute [local instance] Classical.decEq

/-- Positive semidefinite matrices with equal squares are equal (`PosSemidef` square root
uniqueness). -/
theorem PosSemidef.sq_inj {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : A * A = B * B) : A = B := by
  classical
  apply Matrix.toEuclideanLin.injective
  have hBB_psd : (B * B).PosSemidef := by
    simpa only [hB.isHermitian.eq] using posSemidef_conjTranspose_mul_self B
  have hBB : (B * B).toEuclideanLin.IsPositive := isPositive_toEuclideanLin_iff.mpr hBB_psd
  have hAsq : A.toEuclideanLin ∘ₗ A.toEuclideanLin = (B * B).toEuclideanLin := by
    rw [← toLpLin_mul_same, h]
  have hBsq : B.toEuclideanLin ∘ₗ B.toEuclideanLin = (B * B).toEuclideanLin := by
    rw [← toLpLin_mul_same]
  rw [hBB.sqrt_unique (isPositive_toEuclideanLin_iff.mpr hA) hAsq,
    hBB.sqrt_unique (isPositive_toEuclideanLin_iff.mpr hB) hBsq]

/-- Any positive semidefinite matrix whose square equals `Aᴴ * A` coincides with `CFC.abs A`. -/
theorem PosSemidef.eq_abs_of_mul_self_eq {A B : Matrix n n 𝕜} (hB : B.PosSemidef)
    (h : B * B = Aᴴ * A) : B = CFC.abs A :=
  hB.sq_inj (posSemidef_abs A) (h.trans (abs_mul_self A).symm)

end AbsUniqueness

section PolarPackage

variable [DecidableEq n]

/-- **Combined unitary polar decomposition package.** Every square matrix `A` admits a unitary
matrix `U ∈ unitaryGroup n 𝕜` satisfying all four polar relations simultaneously:
`U * |A| = A`, `|Aᴴ| * U = A`, `|Aᴴ| = U * |A| * Uᴴ`, and `√|Aᴴ| * U * √|A| = A`. -/
theorem exists_unitary_polar_package (A : Matrix n n 𝕜) :
    ∃ U : unitaryGroup n 𝕜,
      (U : Matrix n n 𝕜) * CFC.abs A = A ∧
        CFC.abs Aᴴ * (U : Matrix n n 𝕜) = A ∧
          CFC.abs Aᴴ = (U : Matrix n n 𝕜) * CFC.abs A * (U : Matrix n n 𝕜)ᴴ ∧
            CFC.sqrt (CFC.abs Aᴴ) * (U : Matrix n n 𝕜) * CFC.sqrt (CFC.abs A) = A := by
  obtain ⟨Ulin, hUlin⟩ :=
    A.toEuclideanLin.exists_linearIsometryEquiv_comp_operatorAbs_eq rfl
  obtain ⟨U, hU⟩ := (UnitaryGroup.toLinearIsometryEquiv (ι := n) (𝕜 := 𝕜)).surjective Ulin
  have hUA : (U : Matrix n n 𝕜) * CFC.abs A = A := by
    apply Matrix.toEuclideanLin.injective
    have hcoe : (Ulin : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) =
        (U : Matrix n n 𝕜).toEuclideanLin := by
      refine LinearMap.ext fun x ↦ ?_
      have h1 := LinearIsometryEquiv.congr_fun hU.symm x
      rw [UnitaryGroup.toLinearIsometryEquiv_apply] at h1
      change Ulin x = (U : Matrix n n 𝕜).toEuclideanLin x
      rw [toEuclideanLin, toLpLin_apply]
      exact h1
    rw [toLpLin_mul_same]
    change (U : Matrix n n 𝕜).toEuclideanLin ∘ₗ (CFC.abs A).toEuclideanLin = A.toEuclideanLin
    rw [toEuclideanLin_abs_eq_operatorAbs, ← hcoe]
    exact hUlin
  have hUU' : (U : Matrix n n 𝕜)ᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  have hconj : CFC.abs Aᴴ = (U : Matrix n n 𝕜) * CFC.abs A * (U : Matrix n n 𝕜)ᴴ := by
    have hpsd : ((U : Matrix n n 𝕜) * CFC.abs A * (U : Matrix n n 𝕜)ᴴ).PosSemidef :=
      (posSemidef_abs A).mul_mul_conjTranspose_same (U : Matrix n n 𝕜)
    refine (hpsd.eq_abs_of_mul_self_eq ?_).symm
    calc ((U : Matrix n n 𝕜) * CFC.abs A * (U : Matrix n n 𝕜)ᴴ) *
          ((U : Matrix n n 𝕜) * CFC.abs A * (U : Matrix n n 𝕜)ᴴ)
        = (U : Matrix n n 𝕜) * CFC.abs A * ((U : Matrix n n 𝕜)ᴴ * U) *
            CFC.abs A * (U : Matrix n n 𝕜)ᴴ := by simp only [Matrix.mul_assoc]
      _ = ((U : Matrix n n 𝕜) * CFC.abs A) * ((U : Matrix n n 𝕜) * CFC.abs A)ᴴ := by
          rw [hUU', Matrix.mul_one, conjTranspose_mul, (isHermitian_abs A).eq]
          simp only [Matrix.mul_assoc]
      _ = (Aᴴ)ᴴ * Aᴴ := by rw [hUA, conjTranspose_conjTranspose]
  have hAU : CFC.abs Aᴴ * (U : Matrix n n 𝕜) = A := by
    rw [hconj, Matrix.mul_assoc, Matrix.mul_assoc, hUU', Matrix.mul_one, hUA]
  have hsqrt : CFC.sqrt (CFC.abs Aᴴ) * (U : Matrix n n 𝕜) * CFC.sqrt (CFC.abs A) = A := by
    have hinter := (isHermitian_abs Aᴴ).cfc_mul_eq_mul_cfc (isHermitian_abs A)
      (hAU.trans hUA.symm) Real.sqrt
    have hs1 : CFC.sqrt (CFC.abs Aᴴ) = cfc Real.sqrt (CFC.abs Aᴴ) := by
      rw [CFC.sqrt_eq_real_sqrt _ (posSemidef_abs Aᴴ).nonneg, cfcₙ_eq_cfc]
    have hs2 : CFC.sqrt (CFC.abs A) = cfc Real.sqrt (CFC.abs A) := by
      rw [CFC.sqrt_eq_real_sqrt _ (posSemidef_abs A).nonneg, cfcₙ_eq_cfc]
    rw [hs1, hs2, hinter, ← hs2, Matrix.mul_assoc,
      CFC.sqrt_mul_sqrt_self _ (posSemidef_abs A).nonneg, hUA]
  exact ⟨U, hUA, hAU, hconj, hsqrt⟩

/-- **Left unitary polar decomposition**: every square matrix `A` factors as `A = U * CFC.abs A`
with `U ∈ unitaryGroup n 𝕜`. -/
theorem exists_unitary_mul_abs_eq (A : Matrix n n 𝕜) :
    ∃ U ∈ unitaryGroup n 𝕜, U * CFC.abs A = A := by
  obtain ⟨U, hUA, -⟩ := exists_unitary_polar_package A
  exact ⟨U, U.property, hUA⟩

/-- **Right unitary polar decomposition**: every square matrix `A` factors as `A = CFC.abs Aᴴ * U`
with `U ∈ unitaryGroup n 𝕜`. -/
theorem exists_abs_mul_unitary_eq (A : Matrix n n 𝕜) :
    ∃ U ∈ unitaryGroup n 𝕜, CFC.abs Aᴴ * U = A := by
  obtain ⟨U, _, hAU, -⟩ := exists_unitary_polar_package A
  exact ⟨U, U.property, hAU⟩

/-- **Symmetric square-root polar factorization**: every square matrix `A` factors as
`CFC.sqrt (CFC.abs Aᴴ) * U * CFC.sqrt (CFC.abs A) = A` with `U ∈ unitaryGroup n 𝕜`. -/
theorem exists_sqrt_abs_mul_unitary_mul_sqrt_abs_eq (A : Matrix n n 𝕜) :
    ∃ U ∈ unitaryGroup n 𝕜, CFC.sqrt (CFC.abs Aᴴ) * U * CFC.sqrt (CFC.abs A) = A := by
  obtain ⟨U, _, _, _, hsqrt⟩ := exists_unitary_polar_package A
  exact ⟨U, U.property, hsqrt⟩

/-- **Hermitian symmetry polar decomposition**: every Hermitian matrix `H` satisfies `H = V * |H|`
(and `|H| * V = H`) for a symmetry matrix `V` commuting with `|H|`. -/
theorem IsHermitian.exists_isSymmetry_mul_abs_eq {H : Matrix n n 𝕜} (hH : H.IsHermitian) :
    ∃ V : Matrix n n 𝕜, V.IsSymmetry ∧ Commute V (CFC.abs H) ∧ V * CFC.abs H = H := by
  let f : ℝ → ℝ := fun t ↦ if 0 ≤ t then 1 else -1
  let V : Matrix n n 𝕜 := cfc f H
  have hV_herm : V.IsHermitian := IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc
  have hV_sq : V * V = 1 := by
    rw [← _root_.cfc_mul f f H (H.finite_real_spectrum.continuousOn f)
      (H.finite_real_spectrum.continuousOn f)]
    have h1 : cfc (fun t : ℝ ↦ f t * f t) H = cfc (fun _ : ℝ ↦ (1 : ℝ)) H :=
      cfc_congr fun t _ ↦ by dsimp [f]; split_ifs <;> norm_num
    rw [h1, cfc_const (1 : ℝ) H hH.isSelfAdjoint, map_one]
  have hV_symm : V.IsSymmetry := (isSymmetry_iff_isHermitian_mul_self V).mpr ⟨hV_herm, hV_sq⟩
  have hV_comm : Commute V (CFC.abs H) := by
    rw [hH.abs_eq_cfc_abs]
    exact cfc_commute_cfc f abs H
  have hV_mul : V * CFC.abs H = H := by
    rw [hH.abs_eq_cfc_abs, ← _root_.cfc_mul f abs H (H.finite_real_spectrum.continuousOn f)
      (H.finite_real_spectrum.continuousOn abs)]
    calc cfc (fun t : ℝ ↦ f t * |t|) H = cfc (fun t : ℝ ↦ t) H :=
          cfc_congr fun t _ ↦ by
            dsimp [f]; split_ifs with ht
            · simp [abs_of_nonneg ht]
            · simp [abs_of_neg (lt_of_not_ge ht)]
      _ = H := cfc_id' ℝ H hH.isSelfAdjoint
  exact ⟨V, hV_symm, hV_comm, hV_mul⟩

end PolarPackage

section BlockAbsPositivity

attribute [local instance] Classical.decEq

/-- **Modulus block positivity criterion**: for every square matrix `Z`, the partitioned block
matrix `[[|Zᴴ|, Z], [Zᴴ, |Z|]]` is positive semidefinite. -/
theorem posSemidef_fromBlocks_abs_conjTranspose_abs (Z : Matrix n n 𝕜) :
    (Matrix.fromBlocks (CFC.abs Zᴴ) Z Zᴴ (CFC.abs Z)).PosSemidef := by
  obtain ⟨U, _, _, _, hsqrt⟩ := exists_unitary_polar_package Z
  let X : Matrix n n 𝕜 := CFC.sqrt (CFC.abs Zᴴ)
  let Y : Matrix n n 𝕜 := CFC.sqrt (CFC.abs Z) * (U : Matrix n n 𝕜)ᴴ
  let C : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := Matrix.fromBlocks X 0 Y 0
  have hX : X.IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (CFC.abs Zᴴ))).isHermitian
  have hY : Yᴴ = (U : Matrix n n 𝕜) * CFC.sqrt (CFC.abs Z) := by
    have hsqrtH : (CFC.sqrt (CFC.abs Z)).IsHermitian :=
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (CFC.abs Z))).isHermitian
    simp only [Y, conjTranspose_mul, conjTranspose_conjTranspose, hsqrtH.eq]
  have hUU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property
  have h11 : X * Xᴴ = CFC.abs Zᴴ := by
    simp only [X, hX.eq, CFC.sqrt_mul_sqrt_self _ (posSemidef_abs Zᴴ).nonneg]
  have h12 : X * Yᴴ = Z := by
    simpa only [X, Y, hY, Matrix.mul_assoc] using hsqrt
  have h21 : Y * Xᴴ = Zᴴ := by
    calc Y * Xᴴ = (X * Yᴴ)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      _ = Zᴴ := by rw [h12]
  have h22 : Y * Yᴴ = CFC.abs Z := by
    calc Y * Yᴴ = CFC.sqrt (CFC.abs Z) * ((U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜)) *
          CFC.sqrt (CFC.abs Z) := by simp only [Y, hY, Matrix.mul_assoc]
      _ = CFC.sqrt (CFC.abs Z) * CFC.sqrt (CFC.abs Z) := by rw [hUU, Matrix.mul_one]
      _ = CFC.abs Z := CFC.sqrt_mul_sqrt_self _ (posSemidef_abs Z).nonneg
  have hCC : C * Cᴴ = Matrix.fromBlocks (CFC.abs Zᴴ) Z Zᴴ (CFC.abs Z) := by
    simp only [C, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
      Matrix.mul_zero, add_zero, h11, h12, h21, h22]
  exact hCC ▸ posSemidef_self_mul_conjTranspose C

end BlockAbsPositivity

end UnitaryPolarDecomposition

/-! ### Partitioned Block Congruences and Symmetrizations -/

section BlockCongruence

section BlockSwap

variable {R n m : Type*} [Ring R] [PartialOrder R] [StarRing R]

/-- Swapping the two diagonal components reorders `fromBlocks A X Xᴴ B ≥ 0` into
`fromBlocks B Xᴴ X A ≥ 0`. -/
theorem PosSemidef.fromBlocks_swap {A : Matrix n n R} {B : Matrix m m R} {X : Matrix n m R}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    (Matrix.fromBlocks B Xᴴ X A).PosSemidef := by
  have heq : Matrix.fromBlocks B Xᴴ X A =
      (Matrix.fromBlocks A X Xᴴ B).submatrix Sum.swap Sum.swap := by
    ext (i | i) (j | j) <;> rfl
  rw [heq]
  exact hM.submatrix Sum.swap

end BlockSwap

section BlockSymmetrization

/-- Symmetrized sum of a positive `2 × 2` block matrix with its block swap:
`fromBlocks (A + B) (X + Xᴴ) (X + Xᴴ) (A + B) ≥ 0`. -/
theorem PosSemidef.fromBlocks_add_rev {R n : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [AddLeftMono R] {A B X : Matrix n n R}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    (Matrix.fromBlocks (A + B) (X + Xᴴ) (X + Xᴴ) (A + B)).PosSemidef := by
  have hadd : Matrix.fromBlocks (A + B) (X + Xᴴ) (X + Xᴴ) (A + B) =
      Matrix.fromBlocks A X Xᴴ B + Matrix.fromBlocks B Xᴴ X A := by
    ext (i | i) (j | j) <;> simp [add_comm]
  rw [hadd]
  exact hM.add hM.fromBlocks_swap

/-- Hadamard symmetrization of a positive `2 × 2` block matrix with its block swap:
`fromBlocks (A ⊙ B) (X ⊙ Xᴴ) (X ⊙ Xᴴ) (A ⊙ B) ≥ 0`. -/
theorem PosSemidef.fromBlocks_hadamard_rev {𝕜 n : Type*} [RCLike 𝕜] {A B X : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A X Xᴴ B).PosSemidef) :
    (Matrix.fromBlocks (A ⊙ B) (X ⊙ Xᴴ) (X ⊙ Xᴴ) (A ⊙ B)).PosSemidef := by
  have hhad : Matrix.fromBlocks (A ⊙ B) (X ⊙ Xᴴ) (X ⊙ Xᴴ) (A ⊙ B) =
      (Matrix.fromBlocks A X Xᴴ B) ⊙ (Matrix.fromBlocks B Xᴴ X A) := by
    ext (i | i) (j | j) <;> simp [mul_comm]
  rw [hhad]
  exact hM.hadamard hM.fromBlocks_swap

/-- If Hermitian matrices `S, T` satisfy `-S ≤ T` and `S ≤ T`, then the symmetric block matrix
`[[T, S], [S, T]]` is positive semidefinite. -/
theorem IsHermitian.fromBlocks_posSemidef_of_neg_le_and_le {𝕜 n : Type*} [RCLike 𝕜] [Finite n]
    {S T : Matrix n n 𝕜} (hS : S.IsHermitian) (hT : T.IsHermitian)
    (hneg : -S ≤ T) (hpos : S ≤ T) :
    (Matrix.fromBlocks T S S T).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  have hTS_add : (T + S).PosSemidef := by
    rw [Matrix.le_iff] at hneg
    simpa only [sub_neg_eq_add] using hneg
  have hTS_sub : (T - S).PosSemidef := Matrix.le_iff.mp hpos
  have hHerm : (Matrix.fromBlocks T S S T).IsHermitian := by
    simp only [IsHermitian, fromBlocks_conjTranspose, hT.eq, hS.eq]
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun w ↦ ?_⟩
  let u : n → 𝕜 := w ∘ Sum.inl
  let v : n → 𝕜 := w ∘ Sum.inr
  have q1 : 0 ≤ star (u + v) ⬝ᵥ (T + S) *ᵥ (u + v) := hTS_add.dotProduct_mulVec_nonneg (u + v)
  have q2 : 0 ≤ star (u - v) ⬝ᵥ (T - S) *ᵥ (u - v) := hTS_sub.dotProduct_mulVec_nonneg (u - v)
  have hquad : star w ⬝ᵥ (Matrix.fromBlocks T S S T) *ᵥ w =
      ((2⁻¹ : ℝ) : 𝕜) *
        (star (u + v) ⬝ᵥ (T + S) *ᵥ (u + v) + star (u - v) ⬝ᵥ (T - S) *ᵥ (u - v)) := by
    have hl : star w ⬝ᵥ (Matrix.fromBlocks T S S T) *ᵥ w =
        star u ⬝ᵥ (T *ᵥ u) + star u ⬝ᵥ (S *ᵥ v) +
          star v ⬝ᵥ (S *ᵥ u) + star v ⬝ᵥ (T *ᵥ v) := by
      rw [fromBlocks_mulVec, dotProduct_block]
      simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.star_apply, dotProduct_add, u,
        v]
      abel
    have hr : star (u + v) ⬝ᵥ (T + S) *ᵥ (u + v) + star (u - v) ⬝ᵥ (T - S) *ᵥ (u - v) =
        ((2 : ℝ) : 𝕜) * (star u ⬝ᵥ (T *ᵥ u) + star u ⬝ᵥ (S *ᵥ v) +
          star v ⬝ᵥ (S *ᵥ u) + star v ⬝ᵥ (T *ᵥ v)) := by
      simp only [star_add, star_sub, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_add,
        Matrix.mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
      rw [show ((2 : ℝ) : 𝕜) = (2 : 𝕜) from RCLike.ofReal_ofNat 2, two_mul]
      abel
    rw [hl, hr, ← mul_assoc, ← RCLike.ofReal_mul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num,
      RCLike.ofReal_one, one_mul]
  rw [hquad]
  exact mul_nonneg (RCLike.ofReal_nonneg.mpr (by norm_num)) (add_nonneg q1 q2)

end BlockSymmetrization

section BlockPolar

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Polar unitary congruence absorbing the unitary factor `X = V * |X|` into the lower-right
diagonal block of `[[A, Xᴴ], [X, B]] ≥ 0`, yielding `[[A, |X|], [|X|, Vᴴ * B * V]] ≥ 0`. -/
theorem PosSemidef.fromBlocks_abs_of_polar {A B X V : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks A Xᴴ X B).PosSemidef)
    (hV : V ∈ unitaryGroup n 𝕜) (hVX : V * CFC.abs X = X) :
    (Matrix.fromBlocks A (CFC.abs X) (CFC.abs X) (Vᴴ * B * V)).PosSemidef := by
  let Q : Matrix (n ⊕ n) (n ⊕ n) 𝕜 := Matrix.fromBlocks 1 0 0 V
  have hcon : Matrix.fromBlocks A (CFC.abs X) (CFC.abs X) (Vᴴ * B * V) =
      Qᴴ * Matrix.fromBlocks A Xᴴ X B * Q := by
    have hVabs : Vᴴ * X = CFC.abs X := by
      have hVV : Vᴴ * V = 1 := by
        simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hV
      nth_rw 1 [← hVX]
      rw [← Matrix.mul_assoc, hVV, Matrix.one_mul]
    have hXabs : Xᴴ * V = CFC.abs X := by
      calc Xᴴ * V = (Vᴴ * X)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
        _ = (CFC.abs X)ᴴ := by rw [hVabs]
        _ = CFC.abs X := (isHermitian_abs X).eq
    simp only [Q, fromBlocks_conjTranspose, conjTranspose_one, conjTranspose_zero,
      fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add, hVabs, hXabs, Matrix.mul_assoc]
  rw [hcon]
  exact hM.conjTranspose_mul_mul_same Q

/-- Symmetrized polar congruence for a Hermitian off-diagonal block `H = V * |H|`:
from `[[T, H], [H, T]] ≥ 0` with `V.IsSymmetry` and `V * |H| = H`, we obtain
`[[T, |H|], [|H|, V * T * V]] ≥ 0`. -/
theorem IsSymmetry.fromBlocks_abs_of_hermitian {T H V : Matrix n n 𝕜}
    (hM : (Matrix.fromBlocks T H H T).PosSemidef) (hH : H.IsHermitian)
    (hV : V.IsSymmetry) (hVH : V * CFC.abs H = H) :
    (Matrix.fromBlocks T (CFC.abs H) (CFC.abs H) (V * T * V)).PosSemidef := by
  have hM' : (Matrix.fromBlocks T Hᴴ H T).PosSemidef := by simpa only [hH.eq] using hM
  simpa only [hV.conjTranspose_eq] using hM'.fromBlocks_abs_of_polar hV.mem_unitaryGroup hVH

end BlockPolar

end BlockCongruence

/-! ### Concrete `Fin 2` Polar and Symmetry Witnesses -/

section Witnesses

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Concrete singular nilpotent `Fin 2` witness `E₀₁ = Matrix.single 0 1 1` verifying the
modulus `|E₀₁| = diag(0, 1)`, left unitary swap polar factor `E₀₁ = U * |E₀₁|`, and positivity of
the Bourin–Lee block matrix `[[|E₀₁ᴴ|, E₀₁], [E₀₁ᴴ, |E₀₁|]]`. -/
theorem exists_nilpotent_polar_fin_two :
    let Z : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.single 0 1 1
    let U : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j : Fin 2 ↦ if i ≠ j then 1 else 0
    U ∈ unitaryGroup (Fin 2) 𝕜 ∧
      CFC.abs Z = Matrix.diagonal ![0, (1 : 𝕜)] ∧
        CFC.abs Zᴴ = Matrix.diagonal ![(1 : 𝕜), 0] ∧
          U * CFC.abs Z = Z ∧
            (Matrix.fromBlocks (CFC.abs Zᴴ) Z Zᴴ (CFC.abs Z)).PosSemidef := by
  intro Z U
  have hU_mem : U ∈ unitaryGroup (Fin 2) 𝕜 := by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hZZ : Zᴴ * Z = Matrix.diagonal ![0, (1 : 𝕜)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z, Matrix.mul_apply, Matrix.single]
  have hZZh : (Zᴴ)ᴴ * Zᴴ = Matrix.diagonal ![(1 : 𝕜), 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z, Matrix.mul_apply, Matrix.single]
  have hd01 : (Matrix.diagonal ![0, (1 : 𝕜)] : Matrix (Fin 2) (Fin 2) 𝕜).PosSemidef :=
    PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hd10 : (Matrix.diagonal ![(1 : 𝕜), 0] : Matrix (Fin 2) (Fin 2) 𝕜).PosSemidef :=
    PosSemidef.diagonal fun i ↦ by fin_cases i <;> simp
  have hsq01 : Matrix.diagonal ![0, (1 : 𝕜)] * Matrix.diagonal ![0, (1 : 𝕜)] = Zᴴ * Z := by
    rw [diagonal_mul_diagonal, hZZ]
    congr 1; ext i; fin_cases i <;> simp
  have hsq10 :
      Matrix.diagonal ![(1 : 𝕜), 0] * Matrix.diagonal ![(1 : 𝕜), 0] = (Zᴴ)ᴴ * Zᴴ := by
    rw [diagonal_mul_diagonal, hZZh]
    congr 1; ext i; fin_cases i <;> simp
  have habs : CFC.abs Z = Matrix.diagonal ![0, (1 : 𝕜)] :=
    (hd01.eq_abs_of_mul_self_eq hsq01).symm
  have habsh : CFC.abs Zᴴ = Matrix.diagonal ![(1 : 𝕜), 0] :=
    (hd10.eq_abs_of_mul_self_eq hsq10).symm
  have hUZ : U * CFC.abs Z = Z := by
    rw [habs]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Z, Matrix.mul_diagonal, Matrix.single]
  exact ⟨hU_mem, habs, habsh, hUZ, posSemidef_fromBlocks_abs_conjTranspose_abs Z⟩

/-- Concrete nontrivial `Fin 2` witness for `Matrix.IsSymmetry`: the indefinite diagonal
involution `V = diag(1, -1)` is a non-scalar symmetry matrix factoring the indefinite Hermitian
matrix `H = diag(2, -3) = V * |H|`. -/
theorem exists_nontrivial_isSymmetry_fin_two :
    let V : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal ![(1 : 𝕜), -1]
    let H : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.diagonal ![(2 : 𝕜), -3]
    V.IsSymmetry ∧ V ≠ 1 ∧ V ≠ -1 ∧
      CFC.abs H = Matrix.diagonal ![(2 : 𝕜), 3] ∧ V * CFC.abs H = H := by
  intro V H
  have hV_herm : V.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V]
  have hV_sq : V * V = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hV_symm : V.IsSymmetry := (isSymmetry_iff_isHermitian_mul_self V).mpr ⟨hV_herm, hV_sq⟩
  have hne1 : V ≠ 1 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1
    simp [V] at h11
    norm_num at h11
  have hne_neg1 : V ≠ -1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [V] at h00
    norm_num at h00
  have habs_psd : (Matrix.diagonal ![(2 : 𝕜), 3] : Matrix (Fin 2) (Fin 2) 𝕜).PosSemidef :=
    PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hsq : Matrix.diagonal ![(2 : 𝕜), 3] * Matrix.diagonal ![(2 : 𝕜), 3] = Hᴴ * H := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.mul_diagonal, diagonal_conjTranspose]
  have habs : CFC.abs H = Matrix.diagonal ![(2 : 𝕜), 3] :=
    (habs_psd.eq_abs_of_mul_self_eq hsq).symm
  have hprod : V * CFC.abs H = H := by
    rw [habs, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  exact ⟨hV_symm, hne1, hne_neg1, habs, hprod⟩

end Witnesses

end Matrix
