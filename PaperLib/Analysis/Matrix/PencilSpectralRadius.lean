/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# Matrix Pencil Positivity and Spectral Radius Criteria (Horn–Johnson Theorem 7.7.3)

For finite square matrices `A` and `B` over an `RCLike` scalar field (`ℝ` or `ℂ`), with `A.PosDef`,
this module develops the normalized square-root similarity reduction `K := (CFC.sqrt A)⁻¹ * B *
(CFC.sqrt A)⁻¹` and establishes the spectral-radius characterizations of `A - B` being positive
semidefinite or positive definite (Horn–Johnson, *Matrix Analysis*, Theorem 7.7.3):

1. **Normalized square-root similarity**: `(CFC.sqrt A)⁻¹` is Hermitian and invertible, so `K`
   inherits Hermiticity and positive semidefiniteness from `B`; `A ∓ B = CFC.sqrt A * (1 ∓ K) *
   CFC.sqrt A`; and `A⁻¹ * B` is similar to `K` via `CFC.sqrt A`, hence shares the same
   characteristic polynomial, `𝕜`-spectrum, `ℝ`-spectrum, and complex spectral radius.
2. **Hermitian pencil spectral criteria**: `(A - B).PosSemidef ↔ ∀ i, hK.eigenvalues i ≤ 1` and
   `(A - B).PosDef ↔ ∀ i, hK.eigenvalues i < 1`; for two-sided bounds on Hermitian `B`,
   `((A - B).PosSemidef ∧ (A + B).PosSemidef) ↔ spectralRadius ℂ (A⁻¹ * B) ≤ 1` and
   `((A - B).PosDef ∧ (A + B).PosDef) ↔ spectralRadius ℂ (A⁻¹ * B) < 1`.
3. **Horn–Johnson Theorem 7.7.3 (`A.PosDef`, `B.PosSemidef`)**:
   - `spectrum 𝕜 (A⁻¹ * B)` consists of images of nonnegative real numbers;
   - `(A - B).PosSemidef ↔ spectralRadius ℂ (A⁻¹ * B) ≤ 1 ↔ ‖K‖ ≤ 1` (and over `ℝ` via
     `Complex.ofReal`), and on `[Nonempty n]`, `↔ hK.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ 1 ↔
     sSup (spectrum ℝ (A⁻¹ * B)) ≤ 1`;
   - `(A - B).PosDef ↔ spectralRadius ℂ (A⁻¹ * B) < 1 ↔ ‖K‖ < 1`, and on `[Nonempty n]`,
     `↔ hK.eigenvalues₀ ⟨0, Fintype.card_pos⟩ < 1 ↔ sSup (spectrum ℝ (A⁻¹ * B)) < 1`.
4. **Coupled `Fin 2` witnesses and sharpness counterexamples**: strictly definite interior
   (`ρ < 1`), semidefinite boundary (`ρ = 1`, `PosSemidef` yet `¬ PosDef`), supercritical failure
   (`ρ > 1`), and necessity of `B.PosSemidef` (symmetric indefinite `B` with `A - B > 0` and
   `ρ > 1`).

## Main declarations

- `Matrix.PosDef.isHermitian_cfcSqrtInv_mul_mul_cfcSqrtInv`,
  `Matrix.PosDef.posSemidef_cfcSqrtInv_mul_mul_cfcSqrtInv`,
  `Matrix.PosDef.sub_eq_cfcSqrt_mul_one_sub_mul_cfcSqrt`,
  `Matrix.PosDef.add_eq_cfcSqrt_mul_one_add_mul_cfcSqrt`,
  `Matrix.PosDef.cfcSqrt_mul_inv_mul_mul_cfcSqrtInv`,
  `Matrix.PosDef.charpoly_inv_mul_eq_cfcSqrtInv_mul`,
  `Matrix.PosDef.spectrum_inv_mul_eq_cfcSqrtInv_mul`,
  `Matrix.PosDef.spectrum_real_inv_mul_eq_cfcSqrtInv_mul`,
  `Matrix.PosDef.spectralRadius_inv_mul_eq_cfcSqrtInv_mul`.
- `Matrix.IsHermitian.one_sub_posSemidef_iff_eigenvalues_le_one`,
  `Matrix.IsHermitian.one_sub_posDef_iff_eigenvalues_lt_one`,
  `Matrix.IsHermitian.one_add_posSemidef_iff_neg_one_le_eigenvalues`,
  `Matrix.IsHermitian.one_add_posDef_iff_neg_one_lt_eigenvalues`,
  `Matrix.IsHermitian.spectralRadius_eq_iSup_nnnorm_eigenvalues`,
  `Matrix.IsHermitian.spectralRadius_le_one_iff_abs_eigenvalues_le_one`,
  `Matrix.IsHermitian.spectralRadius_lt_one_iff_abs_eigenvalues_lt_one`,
  `Matrix.PosDef.sub_posSemidef_iff_eigenvalues_le_one`,
  `Matrix.PosDef.sub_posDef_iff_eigenvalues_lt_one`,
  `Matrix.PosDef.sub_posSemidef_and_add_posSemidef_iff_spectralRadius_le_one`,
  `Matrix.PosDef.sub_posDef_and_add_posDef_iff_spectralRadius_lt_one`,
  `Matrix.PosDef.sub_posSemidef_and_add_posSemidef_iff_spectralRadius_map_ofReal_le_one`,
  `Matrix.PosDef.sub_posDef_and_add_posDef_iff_spectralRadius_map_ofReal_lt_one`.
- `Matrix.PosDef.spectrum_inv_mul_subset_ofReal_nonneg`,
  `Matrix.PosDef.sub_posSemidef_iff_spectralRadius_le_one`,
  `Matrix.PosDef.sub_posDef_iff_spectralRadius_lt_one`,
  `Matrix.PosDef.sub_posSemidef_iff_spectralRadius_map_ofReal_le_one`,
  `Matrix.PosDef.sub_posDef_iff_spectralRadius_map_ofReal_lt_one`,
  `Matrix.PosDef.sub_posSemidef_iff_l2_opNorm_cfcSqrtInv_le_one`,
  `Matrix.PosDef.sub_posDef_iff_l2_opNorm_cfcSqrtInv_lt_one`,
  `Matrix.PosDef.isGreatest_spectrum_real_inv_mul`,
  `Matrix.PosDef.sSup_spectrum_real_inv_mul_eq`,
  `Matrix.PosDef.spectralRadius_inv_mul_eq_ofReal_eigenvalues₀_zero`,
  `Matrix.PosDef.spectralRadius_inv_mul_eq_ofReal_sSup_spectrum_real`,
  `Matrix.PosDef.sub_posSemidef_iff_eigenvalues₀_zero_le_one`,
  `Matrix.PosDef.sub_posDef_iff_eigenvalues₀_zero_lt_one`,
  `Matrix.PosDef.sub_posSemidef_iff_sSup_spectrum_real_le_one`,
  `Matrix.PosDef.sub_posDef_iff_sSup_spectrum_real_lt_one`.
- `Matrix.pencilSpectralRadius_posDef_witness_fin_two`,
  `Matrix.pencilSpectralRadius_boundary_posSemidef_witness_fin_two`,
  `Matrix.not_posSemidef_of_one_lt_spectralRadius_witness_fin_two`,
  `Matrix.not_posSemidef_sharpness_indefinite_fin_two`.

## References

* Mehdi Makhdomi, Davod Khojasteh Salkuyeh, Morad Ahmadnasab, *A block preconditioner with two
  parameters for double saddle point systems in liquid crystal director modeling*,
  arXiv:2608.09603 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder NNReal ENNReal

namespace Matrix

/-! ### 1. Normalized square-root similarity -/

section NormalizedSqrtSandwich

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma cfcSqrt_isUnit {A : Matrix n n 𝕜} (hA : A.PosDef) :
    IsUnit (CFC.sqrt A) :=
  hA.isStrictlyPositive.isUnit_cfcSqrt A

private lemma cfcSqrtInv_isHermitian (A : Matrix n n 𝕜) :
    ((CFC.sqrt A)⁻¹).IsHermitian := by
  rw [IsHermitian, conjTranspose_nonsing_inv,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq]

private lemma cfcSqrt_mul_cfcSqrtInv {A : Matrix n n 𝕜} (hA : A.PosDef) :
    CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
  mul_nonsing_inv (CFC.sqrt A) ((isUnit_iff_isUnit_det _).mp (cfcSqrt_isUnit hA))

private lemma cfcSqrtInv_mul_cfcSqrt {A : Matrix n n 𝕜} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
  nonsing_inv_mul (CFC.sqrt A) ((isUnit_iff_isUnit_det _).mp (cfcSqrt_isUnit hA))

private lemma inv_eq_cfcSqrtInv_mul_cfcSqrtInv {A : Matrix n n 𝕜} (hA : A.PosDef) :
    A⁻¹ = (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  calc
    A * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹)
      = CFC.sqrt A * (CFC.sqrt A * (CFC.sqrt A)⁻¹) * (CFC.sqrt A)⁻¹ := by
          nth_rewrite 1 [← hsq]
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [cfcSqrt_mul_cfcSqrtInv hA, Matrix.mul_one, cfcSqrt_mul_cfcSqrtInv hA]

/-- The square-root normalization `(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹` is Hermitian whenever
`B` is Hermitian. -/
theorem PosDef.isHermitian_cfcSqrtInv_mul_mul_cfcSqrtInv {A B : Matrix n n 𝕜}
    (_hA : A.PosDef) (hB : B.IsHermitian) :
    ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).IsHermitian := by
  simpa only [(cfcSqrtInv_isHermitian A).eq] using
    isHermitian_conjTranspose_mul_mul (CFC.sqrt A)⁻¹ hB

/-- The square-root normalization `(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹` is positive semidefinite
whenever `B` is positive semidefinite. -/
theorem PosDef.posSemidef_cfcSqrtInv_mul_mul_cfcSqrtInv {A B : Matrix n n 𝕜}
    (_hA : A.PosDef) (hB : B.PosSemidef) :
    ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).PosSemidef := by
  simpa only [(cfcSqrtInv_isHermitian A).eq] using
    hB.conjTranspose_mul_mul_same (CFC.sqrt A)⁻¹

/-- Congruence identity `A - B = CFC.sqrt A * (1 - (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) *
CFC.sqrt A`. -/
theorem PosDef.sub_eq_cfcSqrt_mul_one_sub_mul_cfcSqrt {A B : Matrix n n 𝕜} (hA : A.PosDef) :
    A - B = CFC.sqrt A * (1 - (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  symm
  calc
    CFC.sqrt A * (1 - (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A
      = CFC.sqrt A * CFC.sqrt A -
          ((CFC.sqrt A * (CFC.sqrt A)⁻¹) * B * ((CFC.sqrt A)⁻¹ * CFC.sqrt A)) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = A - B := by
          rw [hsq, cfcSqrt_mul_cfcSqrtInv hA, cfcSqrtInv_mul_cfcSqrt hA, Matrix.one_mul,
            Matrix.mul_one]

/-- Congruence identity `A + B = CFC.sqrt A * (1 + (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) *
CFC.sqrt A`. -/
theorem PosDef.add_eq_cfcSqrt_mul_one_add_mul_cfcSqrt {A B : Matrix n n 𝕜} (hA : A.PosDef) :
    A + B = CFC.sqrt A * (1 + (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  symm
  calc
    CFC.sqrt A * (1 + (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) * CFC.sqrt A
      = CFC.sqrt A * CFC.sqrt A +
          ((CFC.sqrt A * (CFC.sqrt A)⁻¹) * B * ((CFC.sqrt A)⁻¹ * CFC.sqrt A)) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = A + B := by
          rw [hsq, cfcSqrt_mul_cfcSqrtInv hA, cfcSqrtInv_mul_cfcSqrt hA, Matrix.one_mul,
            Matrix.mul_one]

/-- Similarity identity `CFC.sqrt A * (A⁻¹ * B) * (CFC.sqrt A)⁻¹ = (CFC.sqrt A)⁻¹ * B *
(CFC.sqrt A)⁻¹` for positive-definite `A`. -/
theorem PosDef.cfcSqrt_mul_inv_mul_mul_cfcSqrtInv {A : Matrix n n 𝕜} (hA : A.PosDef)
    (B : Matrix n n 𝕜) :
    CFC.sqrt A * (A⁻¹ * B) * (CFC.sqrt A)⁻¹ = (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ := by
  rw [inv_eq_cfcSqrtInv_mul_cfcSqrtInv hA]
  calc
    CFC.sqrt A * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ * B) * (CFC.sqrt A)⁻¹
      = ((CFC.sqrt A * (CFC.sqrt A)⁻¹) * (CFC.sqrt A)⁻¹) * B * (CFC.sqrt A)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹ := by
          rw [cfcSqrt_mul_cfcSqrtInv hA, Matrix.one_mul]

/-- The generalized iteration matrix `A⁻¹ * B` and its symmetric square-root normalization
`(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹` have the same characteristic polynomial. -/
theorem PosDef.charpoly_inv_mul_eq_cfcSqrtInv_mul {A : Matrix n n 𝕜} (hA : A.PosDef)
    (B : Matrix n n 𝕜) :
    (A⁻¹ * B).charpoly = ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹).charpoly := by
  rw [inv_eq_cfcSqrtInv_mul_cfcSqrtInv hA, Matrix.mul_assoc,
    Matrix.charpoly_mul_comm (CFC.sqrt A)⁻¹ ((CFC.sqrt A)⁻¹ * B)]

private def cfcSqrtAlgEquiv {A : Matrix n n 𝕜} (hA : A.PosDef) :
    Matrix n n 𝕜 ≃ₐ[𝕜] Matrix n n 𝕜 :=
  let h1 : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 := cfcSqrt_mul_cfcSqrtInv hA
  let h2 : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 := cfcSqrtInv_mul_cfcSqrt hA
  { toFun := fun X ↦ CFC.sqrt A * X * (CFC.sqrt A)⁻¹
    invFun := fun X ↦ (CFC.sqrt A)⁻¹ * X * CFC.sqrt A
    left_inv := fun X ↦ by
      simp only [Matrix.mul_assoc, h2, Matrix.mul_one]
      rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
    right_inv := fun X ↦ by
      simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
      rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    map_mul' := fun X Y ↦ by
      calc
        CFC.sqrt A * (X * Y) * (CFC.sqrt A)⁻¹
          = CFC.sqrt A * X * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * Y * (CFC.sqrt A)⁻¹ := by
              rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (CFC.sqrt A * X * (CFC.sqrt A)⁻¹) * (CFC.sqrt A * Y * (CFC.sqrt A)⁻¹) := by
              simp only [Matrix.mul_assoc]
    map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun r X ↦ by
      simp only [Matrix.mul_smul, Matrix.smul_mul] }

/-- The matrices `A⁻¹ * B` and `(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹` have the same spectrum over
`𝕜`. -/
theorem PosDef.spectrum_inv_mul_eq_cfcSqrtInv_mul {A : Matrix n n 𝕜} (hA : A.PosDef)
    (B : Matrix n n 𝕜) :
    spectrum 𝕜 (A⁻¹ * B) = spectrum 𝕜 ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) := by
  rw [← AlgEquiv.spectrum_eq (cfcSqrtAlgEquiv hA) (A⁻¹ * B)]
  exact congrArg (spectrum 𝕜) (hA.cfcSqrt_mul_inv_mul_mul_cfcSqrtInv B)

/-- The matrices `A⁻¹ * B` and `(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹` have the same real
spectrum `spectrum ℝ`. -/
theorem PosDef.spectrum_real_inv_mul_eq_cfcSqrtInv_mul {A : Matrix n n 𝕜} (hA : A.PosDef)
    (B : Matrix n n 𝕜) :
    spectrum ℝ (A⁻¹ * B) = spectrum ℝ ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) := by
  rw [← AlgEquiv.spectrum_eq ((cfcSqrtAlgEquiv hA).restrictScalars ℝ) (A⁻¹ * B)]
  exact congrArg (spectrum ℝ) (hA.cfcSqrt_mul_inv_mul_mul_cfcSqrtInv B)

/-- Over `ℂ`, `A⁻¹ * B` and `(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹` have the same spectral radius.
-/
theorem PosDef.spectralRadius_inv_mul_eq_cfcSqrtInv_mul {A : Matrix n n ℂ} (hA : A.PosDef)
    (B : Matrix n n ℂ) :
    spectralRadius ℂ (A⁻¹ * B) = spectralRadius ℂ ((CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹) := by
  rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital,
    hA.spectrum_inv_mul_eq_cfcSqrtInv_mul B]

end NormalizedSqrtSandwich

/-! ### 2. Hermitian pencil eigenvalue and two-sided spectral radius criteria -/

section HermitianPencilCriteria

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- A Hermitian pencil `1 - K` is positive semidefinite iff every eigenvalue of `K` satisfies
`≤ 1`. -/
theorem IsHermitian.one_sub_posSemidef_iff_eigenvalues_le_one {K : Matrix n n 𝕜}
    (hK : K.IsHermitian) :
    (1 - K).PosSemidef ↔ ∀ i : n, hK.eigenvalues i ≤ 1 := by
  have hentry (i : n) : (1 : 𝕜) - 1 * (hK.eigenvalues i : 𝕜) =
      ((1 - hK.eigenvalues i : ℝ) : 𝕜) := by
    push_cast; ring
  have hdiag : (1 : Matrix n n 𝕜) - K =
      (hK.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun j : n ↦ (1 : 𝕜) - 1 * (hK.eigenvalues j : 𝕜)) *
        star (hK.eigenvectorUnitary : Matrix n n 𝕜) := by
    have h := hK.one_sub_smul_eq_conjStarAlgAut_diagonal (1 : 𝕜)
    simpa only [one_smul, Unitary.conjStarAlgAut_apply] using h
  rw [hdiag, IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe,
    posSemidef_diagonal_iff]
  refine forall_congr' fun i ↦ ?_
  rw [hentry, RCLike.ofReal_nonneg, sub_nonneg]

/-- A Hermitian pencil `1 - K` is positive definite iff every eigenvalue of `K` satisfies `< 1`.
-/
theorem IsHermitian.one_sub_posDef_iff_eigenvalues_lt_one {K : Matrix n n 𝕜}
    (hK : K.IsHermitian) :
    (1 - K).PosDef ↔ ∀ i : n, hK.eigenvalues i < 1 := by
  simpa using hK.posDef_one_sub_smul_iff (1 : ℝ)

/-- A Hermitian pencil `1 + K` is positive semidefinite iff every eigenvalue of `K` satisfies
`-1 ≤ hK.eigenvalues i`. -/
theorem IsHermitian.one_add_posSemidef_iff_neg_one_le_eigenvalues {K : Matrix n n 𝕜}
    (hK : K.IsHermitian) :
    (1 + K).PosSemidef ↔ ∀ i : n, -1 ≤ hK.eigenvalues i := by
  have hentry (i : n) : (1 : 𝕜) - ((-1 : ℝ) : 𝕜) * (hK.eigenvalues i : 𝕜) =
      ((1 + hK.eigenvalues i : ℝ) : 𝕜) := by
    push_cast; ring
  have hdiag : (1 : Matrix n n 𝕜) + K =
      (hK.eigenvectorUnitary : Matrix n n 𝕜) *
        diagonal (fun j : n ↦ (1 : 𝕜) - ((-1 : ℝ) : 𝕜) * (hK.eigenvalues j : 𝕜)) *
        star (hK.eigenvectorUnitary : Matrix n n 𝕜) := by
    have h1 : (1 + K : Matrix n n 𝕜) = 1 - ((-1 : ℝ) : 𝕜) • K := by
      rw [show ((-1 : ℝ) : 𝕜) = -1 by push_cast; rfl, neg_smul, one_smul, sub_neg_eq_add]
    have h := hK.one_sub_smul_eq_conjStarAlgAut_diagonal ((-1 : ℝ) : 𝕜)
    simpa only [← h1, Unitary.conjStarAlgAut_apply] using h
  rw [hdiag, IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe,
    posSemidef_diagonal_iff]
  refine forall_congr' fun i ↦ ?_
  rw [hentry, RCLike.ofReal_nonneg]
  constructor <;> intro h <;> linarith

/-- A Hermitian pencil `1 + K` is positive definite iff every eigenvalue of `K` satisfies
`-1 < hK.eigenvalues i`. -/
theorem IsHermitian.one_add_posDef_iff_neg_one_lt_eigenvalues {K : Matrix n n 𝕜}
    (hK : K.IsHermitian) :
    (1 + K).PosDef ↔ ∀ i : n, -1 < hK.eigenvalues i := by
  have h1 : (1 + K : Matrix n n 𝕜) = 1 - (-1 : ℝ) • K := by
    rw [neg_smul, one_smul, sub_neg_eq_add]
  rw [h1, hK.posDef_one_sub_smul_iff (-1 : ℝ)]
  refine forall_congr' fun i ↦ ?_
  constructor <;> intro h <;> linarith

/-- For a complex Hermitian matrix `K`, `spectralRadius ℂ K` is the supremum of `‖(hK.eigenvalues i
: ℂ)‖₊` over `i : n`. -/
theorem IsHermitian.spectralRadius_eq_iSup_nnnorm_eigenvalues {K : Matrix n n ℂ}
    (hK : K.IsHermitian) :
    spectralRadius ℂ K = ⨆ i : n, (‖(hK.eigenvalues i : ℂ)‖₊ : ℝ≥0∞) := by
  rw [spectralRadius_eq_of_unital, hK.spectrum_eq_image_range]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun z hz ↦ ?_
    obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hz
    exact le_iSup (fun j : n ↦ (‖(hK.eigenvalues j : ℂ)‖₊ : ℝ≥0∞)) i
  · refine iSup_le fun i ↦ ?_
    exact le_iSup₂ (f := fun z (_ : z ∈ Complex.ofReal '' Set.range hK.eigenvalues) ↦
      (‖z‖₊ : ℝ≥0∞)) (hK.eigenvalues i : ℂ) ⟨hK.eigenvalues i, ⟨i, rfl⟩, rfl⟩

/-- A complex Hermitian matrix satisfies `spectralRadius ℂ K ≤ 1` iff every eigenvalue has
absolute value `≤ 1`. -/
theorem IsHermitian.spectralRadius_le_one_iff_abs_eigenvalues_le_one {K : Matrix n n ℂ}
    (hK : K.IsHermitian) :
    spectralRadius ℂ K ≤ 1 ↔ ∀ i : n, |hK.eigenvalues i| ≤ 1 := by
  rw [hK.spectralRadius_eq_iSup_nnnorm_eigenvalues, iSup_le_iff]
  refine forall_congr' fun i ↦ ?_
  have hnorm : (‖(hK.eigenvalues i : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal |hK.eigenvalues i| := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, ENNReal.ofReal_le_one]

/-- A complex Hermitian matrix satisfies `spectralRadius ℂ K < 1` iff every eigenvalue has
absolute value `< 1`. -/
theorem IsHermitian.spectralRadius_lt_one_iff_abs_eigenvalues_lt_one {K : Matrix n n ℂ}
    (hK : K.IsHermitian) :
    spectralRadius ℂ K < 1 ↔ ∀ i : n, |hK.eigenvalues i| < 1 := by
  rw [hK.spectralRadius_eq_iSup_nnnorm_eigenvalues]
  have hsup : (⨆ i : n, (‖(hK.eigenvalues i : ℂ)‖₊ : ℝ≥0∞)) =
      Finset.univ.sup (fun i : n ↦ (‖(hK.eigenvalues i : ℂ)‖₊ : ℝ≥0∞)) := by
    rw [Finset.sup_eq_iSup]; simp
  rw [hsup, Finset.sup_lt_iff (zero_lt_one : (0 : ℝ≥0∞) < 1)]
  simp only [Finset.mem_univ, forall_true_left]
  refine forall_congr' fun i ↦ ?_
  have hnorm : (‖(hK.eigenvalues i : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal |hK.eigenvalues i| := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, ENNReal.ofReal_lt_one]

/-- Given `A.PosDef` and Hermitian `B`, `(A - B).PosSemidef` iff every eigenvalue of the
normalized matrix `(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹` is `≤ 1`. -/
theorem PosDef.sub_posSemidef_iff_eigenvalues_le_one {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.IsHermitian) :
    (A - B).PosSemidef ↔
      ∀ i : n, (hA.isHermitian_cfcSqrtInv_mul_mul_cfcSqrtInv hB).eigenvalues i ≤ 1 := by
  have hR_unit : IsUnit (CFC.sqrt A) := cfcSqrt_isUnit hA
  have hR_star : star (CFC.sqrt A) = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [hA.sub_eq_cfcSqrt_mul_one_sub_mul_cfcSqrt]
  nth_rewrite 4 [← hR_star]
  rw [IsUnit.posSemidef_star_right_conjugate_iff hR_unit,
    (hA.isHermitian_cfcSqrtInv_mul_mul_cfcSqrtInv hB).one_sub_posSemidef_iff_eigenvalues_le_one]

/-- Given `A.PosDef` and Hermitian `B`, `(A - B).PosDef` iff every eigenvalue of the normalized
matrix `(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹` is `< 1`. -/
theorem PosDef.sub_posDef_iff_eigenvalues_lt_one {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.IsHermitian) :
    (A - B).PosDef ↔
      ∀ i : n, (hA.isHermitian_cfcSqrtInv_mul_mul_cfcSqrtInv hB).eigenvalues i < 1 := by
  have hR_unit : IsUnit (CFC.sqrt A) := cfcSqrt_isUnit hA
  have hR_star : star (CFC.sqrt A) = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [hA.sub_eq_cfcSqrt_mul_one_sub_mul_cfcSqrt]
  nth_rewrite 4 [← hR_star]
  rw [IsUnit.posDef_star_right_conjugate_iff hR_unit,
    (hA.isHermitian_cfcSqrtInv_mul_mul_cfcSqrtInv hB).one_sub_posDef_iff_eigenvalues_lt_one]

private theorem PosDef.add_posSemidef_iff_neg_one_le_eigenvalues {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.IsHermitian) :
    (A + B).PosSemidef ↔
      ∀ i : n, -1 ≤ (hA.isHermitian_cfcSqrtInv_mul_mul_cfcSqrtInv hB).eigenvalues i := by
  have hR_unit : IsUnit (CFC.sqrt A) := cfcSqrt_isUnit hA
  have hR_star : star (CFC.sqrt A) = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [hA.add_eq_cfcSqrt_mul_one_add_mul_cfcSqrt]
  nth_rewrite 4 [← hR_star]
  rw [IsUnit.posSemidef_star_right_conjugate_iff hR_unit,
    (hA.isHermitian_cfcSqrtInv_mul_mul_cfcSqrtInv
      hB).one_add_posSemidef_iff_neg_one_le_eigenvalues]

private theorem PosDef.add_posDef_iff_neg_one_lt_eigenvalues {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.IsHermitian) :
    (A + B).PosDef ↔
      ∀ i : n, -1 < (hA.isHermitian_cfcSqrtInv_mul_mul_cfcSqrtInv hB).eigenvalues i := by
  have hR_unit : IsUnit (CFC.sqrt A) := cfcSqrt_isUnit hA
  have hR_star : star (CFC.sqrt A) = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [hA.add_eq_cfcSqrt_mul_one_add_mul_cfcSqrt]
  nth_rewrite 4 [← hR_star]
  rw [IsUnit.posDef_star_right_conjugate_iff hR_unit,
    (hA.isHermitian_cfcSqrtInv_mul_mul_cfcSqrtInv
      hB).one_add_posDef_iff_neg_one_lt_eigenvalues]

/-- Two-sided Hermitian pencil criterion over `ℂ`: for `A.PosDef` and `B.IsHermitian`,
`(A - B).PosSemidef ∧ (A + B).PosSemidef ↔ spectralRadius ℂ (A⁻¹ * B) ≤ 1`. -/
theorem PosDef.sub_posSemidef_and_add_posSemidef_iff_spectralRadius_le_one
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.IsHermitian) :
    ((A - B).PosSemidef ∧ (A + B).PosSemidef) ↔ spectralRadius ℂ (A⁻¹ * B) ≤ 1 := by
  have hK := hA.isHermitian_cfcSqrtInv_mul_mul_cfcSqrtInv hB
  rw [hA.sub_posSemidef_iff_eigenvalues_le_one hB,
    hA.add_posSemidef_iff_neg_one_le_eigenvalues hB,
    hA.spectralRadius_inv_mul_eq_cfcSqrtInv_mul B,
    hK.spectralRadius_le_one_iff_abs_eigenvalues_le_one]
  simp only [abs_le]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h2 i, h1 i⟩, fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩⟩

/-- Two-sided Hermitian pencil criterion over `ℂ`: for `A.PosDef` and `B.IsHermitian`,
`(A - B).PosDef ∧ (A + B).PosDef ↔ spectralRadius ℂ (A⁻¹ * B) < 1`. -/
theorem PosDef.sub_posDef_and_add_posDef_iff_spectralRadius_lt_one
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.IsHermitian) :
    ((A - B).PosDef ∧ (A + B).PosDef) ↔ spectralRadius ℂ (A⁻¹ * B) < 1 := by
  have hK := hA.isHermitian_cfcSqrtInv_mul_mul_cfcSqrtInv hB
  rw [hA.sub_posDef_iff_eigenvalues_lt_one hB,
    hA.add_posDef_iff_neg_one_lt_eigenvalues hB,
    hA.spectralRadius_inv_mul_eq_cfcSqrtInv_mul B,
    hK.spectralRadius_lt_one_iff_abs_eigenvalues_lt_one]
  simp only [abs_lt]
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h2 i, h1 i⟩, fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩⟩

end HermitianPencilCriteria

section RealTransfer

private lemma inv_map_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) :
    (A.map Complex.ofReal)⁻¹ = A⁻¹.map Complex.ofReal := by
  refine Matrix.inv_eq_right_inv ?_
  change Complex.ofRealHom.mapMatrix A * Complex.ofRealHom.mapMatrix A⁻¹ = 1
  rw [← map_mul, mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA), map_one]

private lemma complex_quadForm_map_ofReal {n : Type*} {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (x : n →₀ ℂ) :
    (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (A.map Complex.ofReal i j) * xj) =
      (((x.mapRange Complex.re Complex.zero_re).sum
          (fun i xi ↦ (x.mapRange Complex.re Complex.zero_re).sum
            fun j xj ↦ star xi * A i j * xj) +
        (x.mapRange Complex.im Complex.zero_im).sum
          (fun i xi ↦ (x.mapRange Complex.im Complex.zero_im).sum
            fun j xj ↦ star xi * A i j * xj) : ℝ) : ℂ) := by
  have hmap_quad (f : ℂ → ℝ) (hf0 : f 0 = 0) :
      ((x.mapRange f hf0).sum fun i xi ↦
        (x.mapRange f hf0).sum fun j xj ↦ star xi * A i j * xj) =
        x.sum fun i ai ↦ x.sum fun j aj ↦ f ai * A i j * f aj := by
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    simp only [star_trivial]
  have him :
      (x.sum fun i ai ↦ x.sum fun j aj ↦
        (ai.re * aj.im - ai.im * aj.re) * A i j) = 0 := by
    have h1 :
        (x.sum fun i ai ↦ x.sum fun j aj ↦ ai.re * aj.im * A i j) =
          x.sum fun i ai ↦ x.sum fun j aj ↦ ai.im * aj.re * A i j := by
      rw [Finsupp.sum_comm]
      refine Finsupp.sum_congr fun i _ ↦ Finsupp.sum_congr fun j _ ↦ ?_
      have hsym : A j i = A i j := by simpa using hA.apply i j
      rw [hsym]
      ring
    have hdiff :
        (x.sum fun i ai ↦ x.sum fun j aj ↦
          (ai.re * aj.im - ai.im * aj.re) * A i j) =
          (x.sum fun i ai ↦ x.sum fun j aj ↦ ai.re * aj.im * A i j) -
            (x.sum fun i ai ↦ x.sum fun j aj ↦ ai.im * aj.re * A i j) := by
      simp only [sub_mul, Finsupp.sum, Finset.sum_sub_distrib]
    linarith
  rw [hmap_quad Complex.re Complex.zero_re, hmap_quad Complex.im Complex.zero_im]
  apply Complex.ext
  · have hre :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (A.map Complex.ofReal i j) * xj).re =
          x.sum fun i ai ↦ x.sum fun j aj ↦ ai.re * A i j * aj.re + ai.im * A i j * aj.im := by
      simp only [Finsupp.sum]
      rw [show (∑ i ∈ x.support, ∑ j ∈ x.support, star (x i) * A.map Complex.ofReal i j * x j).re =
          ∑ i ∈ x.support, ∑ j ∈ x.support, (star (x i) * A.map Complex.ofReal i j * x j).re by
        simp]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [map_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    rw [hre, Complex.ofReal_re]
    simp only [Finsupp.sum, ← Finset.sum_add_distrib]
  · have him_eq :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (A.map Complex.ofReal i j) * xj).im =
          x.sum fun i ai ↦ x.sum fun j aj ↦ (ai.re * aj.im - ai.im * aj.re) * A i j := by
      simp only [Finsupp.sum]
      rw [show (∑ i ∈ x.support, ∑ j ∈ x.support, star (x i) * A.map Complex.ofReal i j * x j).im =
          ∑ i ∈ x.support, ∑ j ∈ x.support, (star (x i) * A.map Complex.ofReal i j * x j).im by
        simp]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [map_apply, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [him_eq, him, Complex.ofReal_im]

private lemma quadForm_mapRange_ofReal {n : Type*} (A : Matrix n n ℝ) (x : n →₀ ℝ) :
    ((x.mapRange Complex.ofReal Complex.ofReal_zero).sum fun i xi ↦
        (x.mapRange Complex.ofReal Complex.ofReal_zero).sum fun j xj ↦
          star xi * (A.map Complex.ofReal i j) * xj) =
      ((x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj : ℝ) : ℂ) := by
  rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
  have hin : ∀ (i : n) (xi : ℝ),
      ((x.mapRange Complex.ofReal Complex.ofReal_zero).sum fun j xj ↦
        star (xi : ℂ) * A.map Complex.ofReal i j * xj) =
        ((x.sum fun j xj ↦ star xi * A i j * xj : ℝ) : ℂ) := fun i xi ↦ by
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    simp only [Finsupp.sum, Complex.ofReal_sum, map_apply, RCLike.star_def,
      Complex.conj_ofReal, star_trivial, Complex.ofReal_mul]
  simp_rw [hin]
  simp only [Finsupp.sum, Complex.ofReal_sum]

private lemma posSemidef_map_ofReal_iff {n : Type*} {A : Matrix n n ℝ} :
    (A.map Complex.ofReal).PosSemidef ↔ A.PosSemidef := by
  refine ⟨fun hC ↦ ⟨?_, fun x ↦ ?_⟩, fun hA ↦ ⟨hA.1.map_ofReal, fun x ↦ ?_⟩⟩
  · ext i j
    have h := hC.isHermitian.apply j i
    simp only [map_apply, RCLike.star_def, Complex.conj_ofReal] at h
    exact (Complex.ofReal_injective h).symm
  · have hnn := hC.2 (x.mapRange Complex.ofReal Complex.ofReal_zero)
    rw [quadForm_mapRange_ofReal, Complex.zero_le_real] at hnn
    exact hnn
  · rw [complex_quadForm_map_ofReal hA.isHermitian, Complex.zero_le_real]
    exact add_nonneg (hA.2 _) (hA.2 _)

private lemma posDef_map_ofReal_iff {n : Type*} {A : Matrix n n ℝ} :
    (A.map Complex.ofReal).PosDef ↔ A.PosDef := by
  refine ⟨fun hC ↦ ⟨(posSemidef_map_ofReal_iff.mp hC.posSemidef).isHermitian, fun x hx ↦ ?_⟩,
    fun hA ↦ ⟨hA.isHermitian.map_ofReal, fun x hx ↦ ?_⟩⟩
  · have hxc : x.mapRange Complex.ofReal Complex.ofReal_zero ≠ 0 := by
      intro hzero
      apply hx
      ext i
      have hi := DFunLike.congr_fun hzero i
      simpa using Complex.ofReal_injective hi
    have hpos := hC.2 hxc
    rw [quadForm_mapRange_ofReal, Complex.zero_lt_real] at hpos
    exact hpos
  · rw [complex_quadForm_map_ofReal hA.isHermitian, Complex.zero_lt_real]
    set xr : n →₀ ℝ := x.mapRange Complex.re Complex.zero_re
    set xi : n →₀ ℝ := x.mapRange Complex.im Complex.zero_im
    by_cases hxr : xr = 0
    · have hxi : xi ≠ 0 := by
        intro hzero
        apply hx
        ext i
        apply Complex.ext
        · have hi := DFunLike.congr_fun hxr i
          simpa [xr] using hi
        · have hi := DFunLike.congr_fun hzero i
          simpa [xi] using hi
      exact add_pos_of_nonneg_of_pos (hA.posSemidef.2 xr) (hA.2 hxi)
    · exact add_pos_of_pos_of_nonneg (hA.2 hxr) (hA.posSemidef.2 xi)

/-- Real two-sided Hermitian pencil criterion (`≤ 1`): for `A.PosDef` and symmetric `B` over `ℝ`,
`(A - B).PosSemidef ∧ (A + B).PosSemidef ↔ spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) ≤ 1`.
-/
theorem PosDef.sub_posSemidef_and_add_posSemidef_iff_spectralRadius_map_ofReal_le_one
    {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ} (hA : A.PosDef)
    (hB : B.IsHermitian) :
    ((A - B).PosSemidef ∧ (A + B).PosSemidef) ↔
      spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) ≤ 1 := by
  have hA_C : (A.map Complex.ofReal).PosDef := posDef_map_ofReal_iff.mpr hA
  have hB_C : (B.map Complex.ofReal).IsHermitian := hB.map_ofReal
  have hmul_C : (A⁻¹ * B).map Complex.ofReal =
      (A.map Complex.ofReal)⁻¹ * (B.map Complex.ofReal) := by
    rw [inv_map_ofReal hA.isUnit]
    exact Complex.ofRealHom.mapMatrix.map_mul A⁻¹ B
  have hsub_C : (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal :=
    Complex.ofRealHom.mapMatrix.map_sub A B
  have hadd_C : (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal :=
    Complex.ofRealHom.mapMatrix.map_add A B
  rw [← posSemidef_map_ofReal_iff (A := A - B), ← posSemidef_map_ofReal_iff (A := A + B),
    hsub_C, hadd_C, hmul_C]
  exact hA_C.sub_posSemidef_and_add_posSemidef_iff_spectralRadius_le_one hB_C

/-- Real two-sided Hermitian pencil criterion (`< 1`): for `A.PosDef` and symmetric `B` over `ℝ`,
`(A - B).PosDef ∧ (A + B).PosDef ↔ spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) < 1`. -/
theorem PosDef.sub_posDef_and_add_posDef_iff_spectralRadius_map_ofReal_lt_one
    {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ} (hA : A.PosDef)
    (hB : B.IsHermitian) :
    ((A - B).PosDef ∧ (A + B).PosDef) ↔
      spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) < 1 := by
  have hA_C : (A.map Complex.ofReal).PosDef := posDef_map_ofReal_iff.mpr hA
  have hB_C : (B.map Complex.ofReal).IsHermitian := hB.map_ofReal
  have hmul_C : (A⁻¹ * B).map Complex.ofReal =
      (A.map Complex.ofReal)⁻¹ * (B.map Complex.ofReal) := by
    rw [inv_map_ofReal hA.isUnit]
    exact Complex.ofRealHom.mapMatrix.map_mul A⁻¹ B
  have hsub_C : (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal :=
    Complex.ofRealHom.mapMatrix.map_sub A B
  have hadd_C : (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal :=
    Complex.ofRealHom.mapMatrix.map_add A B
  rw [← posDef_map_ofReal_iff (A := A - B), ← posDef_map_ofReal_iff (A := A + B),
    hsub_C, hadd_C, hmul_C]
  exact hA_C.sub_posDef_and_add_posDef_iff_spectralRadius_lt_one hB_C

end RealTransfer

/-! ### 3. Horn–Johnson Theorem 7.7.3 for positive-definite minus positive-semidefinite pencils -/

section HornJohnsonPencil

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Every spectral value of `A⁻¹ * B` for `A.PosDef` and `B.PosSemidef` is the scalar image of a
nonnegative real number. -/
theorem PosDef.spectrum_inv_mul_subset_ofReal_nonneg {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    ∀ μ ∈ spectrum 𝕜 (A⁻¹ * B), ∃ r : ℝ, 0 ≤ r ∧ (r : 𝕜) = μ := by
  intro μ hμ
  rw [hA.spectrum_inv_mul_eq_cfcSqrtInv_mul B,
    (hA.posSemidef_cfcSqrtInv_mul_mul_cfcSqrtInv hB).isHermitian.spectrum_eq_image_range] at hμ
  obtain ⟨r, ⟨i, rfl⟩, rfl⟩ := hμ
  exact ⟨_, (hA.posSemidef_cfcSqrtInv_mul_mul_cfcSqrtInv hB).eigenvalues_nonneg i, rfl⟩

/-- **Horn–Johnson Theorem 7.7.3 (semidefinite form over `ℂ`)**: for `A.PosDef` and
`B.PosSemidef`, `(A - B).PosSemidef ↔ spectralRadius ℂ (A⁻¹ * B) ≤ 1`. -/
theorem PosDef.sub_posSemidef_iff_spectralRadius_le_one {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    (A - B).PosSemidef ↔ spectralRadius ℂ (A⁻¹ * B) ≤ 1 := by
  have hadd : (A + B).PosSemidef := hA.posSemidef.add hB
  simpa only [hadd, and_true] using
    hA.sub_posSemidef_and_add_posSemidef_iff_spectralRadius_le_one hB.isHermitian

/-- **Horn–Johnson Theorem 7.7.3 (definite form over `ℂ`)**: for `A.PosDef` and
`B.PosSemidef`, `(A - B).PosDef ↔ spectralRadius ℂ (A⁻¹ * B) < 1`. -/
theorem PosDef.sub_posDef_iff_spectralRadius_lt_one {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    (A - B).PosDef ↔ spectralRadius ℂ (A⁻¹ * B) < 1 := by
  have hadd : (A + B).PosDef := hA.add_posSemidef hB
  simpa only [hadd, and_true] using
    hA.sub_posDef_and_add_posDef_iff_spectralRadius_lt_one hB.isHermitian

/-- **Horn–Johnson Theorem 7.7.3 (semidefinite form over `ℝ`)**: for real `A.PosDef` and
`B.PosSemidef`, `(A - B).PosSemidef ↔ spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) ≤ 1`. -/
theorem PosDef.sub_posSemidef_iff_spectralRadius_map_ofReal_le_one {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    (A - B).PosSemidef ↔ spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) ≤ 1 := by
  have hadd : (A + B).PosSemidef := hA.posSemidef.add hB
  simpa only [hadd, and_true] using
    hA.sub_posSemidef_and_add_posSemidef_iff_spectralRadius_map_ofReal_le_one hB.isHermitian

/-- **Horn–Johnson Theorem 7.7.3 (definite form over `ℝ`)**: for real `A.PosDef` and
`B.PosSemidef`, `(A - B).PosDef ↔ spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) < 1`. -/
theorem PosDef.sub_posDef_iff_spectralRadius_map_ofReal_lt_one {A B : Matrix n n ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    (A - B).PosDef ↔ spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) < 1 := by
  have hadd : (A + B).PosDef := hA.add_posSemidef hB
  simpa only [hadd, and_true] using
    hA.sub_posDef_and_add_posDef_iff_spectralRadius_map_ofReal_lt_one hB.isHermitian

/-- **Horn–Johnson Theorem 7.7.3 (`ℓ²` operator norm semidefinite form)**: for `A.PosDef` and
`B.PosSemidef`, `(A - B).PosSemidef ↔ ‖(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹‖ ≤ 1`. -/
theorem PosDef.sub_posSemidef_iff_l2_opNorm_cfcSqrtInv_le_one {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    (A - B).PosSemidef ↔ ‖(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹‖ ≤ 1 := by
  have hK := hA.posSemidef_cfcSqrtInv_mul_mul_cfcSqrtInv hB
  rw [hA.sub_posSemidef_iff_eigenvalues_le_one hB.isHermitian,
    hK.isHermitian.l2_opNorm_eq_norm_eigenvalues, pi_norm_le_iff_of_nonneg zero_le_one]
  refine forall_congr' fun i ↦ ?_
  rw [Real.norm_of_nonneg (hK.eigenvalues_nonneg i)]

/-- **Horn–Johnson Theorem 7.7.3 (`ℓ²` operator norm definite form)**: for `A.PosDef` and
`B.PosSemidef`, `(A - B).PosDef ↔ ‖(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹‖ < 1`. -/
theorem PosDef.sub_posDef_iff_l2_opNorm_cfcSqrtInv_lt_one {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    (A - B).PosDef ↔ ‖(CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹‖ < 1 := by
  have hK := hA.posSemidef_cfcSqrtInv_mul_mul_cfcSqrtInv hB
  rw [hA.sub_posDef_iff_eigenvalues_lt_one hB.isHermitian,
    hK.isHermitian.l2_opNorm_eq_norm_eigenvalues, pi_norm_lt_iff zero_lt_one]
  refine forall_congr' fun i ↦ ?_
  rw [Real.norm_of_nonneg (hK.eigenvalues_nonneg i)]

section NonemptyMaxEigenvalue

variable [Nonempty n]

/-- On a nonempty finite index type, the largest eigenvalue `hK.isHermitian.eigenvalues₀ ⟨0, _⟩`
of `K := (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹` is the greatest element of `spectrum ℝ (A⁻¹ * B)`.
-/
theorem PosDef.isGreatest_spectrum_real_inv_mul {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    IsGreatest (spectrum ℝ (A⁻¹ * B))
      ((hA.posSemidef_cfcSqrtInv_mul_mul_cfcSqrtInv hB).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩) := by
  have hK := hA.posSemidef_cfcSqrtInv_mul_mul_cfcSqrtInv hB
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [hA.spectrum_real_inv_mul_eq_cfcSqrtInv_mul B,
    hK.isHermitian.spectrum_real_eq_range_eigenvalues]
  refine ⟨⟨e ⟨0, Fintype.card_pos⟩, by simp [IsHermitian.eigenvalues, e]⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact hK.isHermitian.eigenvalues₀_antitone (Fin.zero_le (e.symm i))

/-- On a nonempty finite index type, `sSup (spectrum ℝ (A⁻¹ * B))` equals the largest eigenvalue of
`K := (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹`. -/
theorem PosDef.sSup_spectrum_real_inv_mul_eq {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    sSup (spectrum ℝ (A⁻¹ * B)) =
      (hA.posSemidef_cfcSqrtInv_mul_mul_cfcSqrtInv hB).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩ :=
  (hA.isGreatest_spectrum_real_inv_mul hB).csSup_eq

/-- On a nonempty finite index type, `spectralRadius ℂ (A⁻¹ * B)` equals `ENNReal.ofReal` of the
largest eigenvalue of `K := (CFC.sqrt A)⁻¹ * B * (CFC.sqrt A)⁻¹`. -/
theorem PosDef.spectralRadius_inv_mul_eq_ofReal_eigenvalues₀_zero {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    spectralRadius ℂ (A⁻¹ * B) = ENNReal.ofReal
      ((hA.posSemidef_cfcSqrtInv_mul_mul_cfcSqrtInv hB).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩) := by
  have hK := hA.posSemidef_cfcSqrtInv_mul_mul_cfcSqrtInv hB
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hmax_nn : 0 ≤ hK.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
    hK.eigenvalues₀_nonneg _
  rw [hA.spectralRadius_inv_mul_eq_cfcSqrtInv_mul B,
    hK.isHermitian.spectralRadius_eq_iSup_nnnorm_eigenvalues]
  refine le_antisymm (iSup_le fun i ↦ ?_) ?_
  · have hnorm : (‖(hK.isHermitian.eigenvalues i : ℂ)‖₊ : ℝ≥0∞) =
        ENNReal.ofReal (hK.isHermitian.eigenvalues i) := by
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real,
        Real.norm_of_nonneg (hK.eigenvalues_nonneg i)]
    have hle :
        hK.isHermitian.eigenvalues i ≤ hK.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      hK.isHermitian.eigenvalues₀_antitone (Fin.zero_le (e.symm i))
    rw [hnorm]
    exact ENNReal.ofReal_le_ofReal hle
  · have hnorm :
        (‖(hK.isHermitian.eigenvalues (e ⟨0, Fintype.card_pos⟩) : ℂ)‖₊ : ℝ≥0∞) =
          ENNReal.ofReal (hK.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩) := by
      rw [show hK.isHermitian.eigenvalues (e ⟨0, Fintype.card_pos⟩) =
          hK.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ by simp [IsHermitian.eigenvalues, e],
        ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hmax_nn]
    rw [← hnorm]
    exact le_iSup (fun j : n ↦ (‖(hK.isHermitian.eigenvalues j : ℂ)‖₊ : ℝ≥0∞)) _

/-- On a nonempty finite index type, `spectralRadius ℂ (A⁻¹ * B) = ENNReal.ofReal (sSup (spectrum
ℝ (A⁻¹ * B)))`. -/
theorem PosDef.spectralRadius_inv_mul_eq_ofReal_sSup_spectrum_real {A B : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    spectralRadius ℂ (A⁻¹ * B) = ENNReal.ofReal (sSup (spectrum ℝ (A⁻¹ * B))) := by
  rw [hA.sSup_spectrum_real_inv_mul_eq hB, hA.spectralRadius_inv_mul_eq_ofReal_eigenvalues₀_zero hB]

/-- On a nonempty finite index type, `(A - B).PosSemidef ↔ hK.eigenvalues₀ ⟨0, _⟩ ≤ 1`. -/
theorem PosDef.sub_posSemidef_iff_eigenvalues₀_zero_le_one {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    (A - B).PosSemidef ↔
      (hA.posSemidef_cfcSqrtInv_mul_mul_cfcSqrtInv hB).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩ ≤ 1 := by
  have hK := hA.posSemidef_cfcSqrtInv_mul_mul_cfcSqrtInv hB
  rw [hA.sub_posSemidef_iff_l2_opNorm_cfcSqrtInv_le_one hB, hK.l2_opNorm_eq_eigenvalues₀_zero]

/-- On a nonempty finite index type, `(A - B).PosDef ↔ hK.eigenvalues₀ ⟨0, _⟩ < 1`. -/
theorem PosDef.sub_posDef_iff_eigenvalues₀_zero_lt_one {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    (A - B).PosDef ↔
      (hA.posSemidef_cfcSqrtInv_mul_mul_cfcSqrtInv hB).isHermitian.eigenvalues₀
        ⟨0, Fintype.card_pos⟩ < 1 := by
  have hK := hA.posSemidef_cfcSqrtInv_mul_mul_cfcSqrtInv hB
  rw [hA.sub_posDef_iff_l2_opNorm_cfcSqrtInv_lt_one hB, hK.l2_opNorm_eq_eigenvalues₀_zero]

/-- On a nonempty finite index type, `(A - B).PosSemidef ↔ sSup (spectrum ℝ (A⁻¹ * B)) ≤ 1`. -/
theorem PosDef.sub_posSemidef_iff_sSup_spectrum_real_le_one {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    (A - B).PosSemidef ↔ sSup (spectrum ℝ (A⁻¹ * B)) ≤ 1 := by
  rw [hA.sSup_spectrum_real_inv_mul_eq hB, hA.sub_posSemidef_iff_eigenvalues₀_zero_le_one hB]

/-- On a nonempty finite index type, `(A - B).PosDef ↔ sSup (spectrum ℝ (A⁻¹ * B)) < 1`. -/
theorem PosDef.sub_posDef_iff_sSup_spectrum_real_lt_one {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    (A - B).PosDef ↔ sSup (spectrum ℝ (A⁻¹ * B)) < 1 := by
  rw [hA.sSup_spectrum_real_inv_mul_eq hB, hA.sub_posDef_iff_eigenvalues₀_zero_lt_one hB]

end NonemptyMaxEigenvalue

end HornJohnsonPencil

/-! ### 4. Coupled `Fin 2` witnesses and sharpness counterexamples -/

section Witnesses

private def witnessStiffness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else -1

private lemma witnessStiffness_posDef : witnessStiffness.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [witnessStiffness]
  · have hq : star x ⬝ᵥ witnessStiffness *ᵥ x =
        (x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [witnessStiffness, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    by_contra hle
    push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)

private def witnessRankOne (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ c

private lemma witnessRankOne_posSemidef {c : ℝ} (hc : 0 ≤ c) :
    (witnessRankOne c).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · have hq : star x ⬝ᵥ witnessRankOne c *ᵥ x = c * (x 0 + x 1) ^ 2 := by
      simp [witnessRankOne, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    exact mul_nonneg hc (sq_nonneg _)

private lemma inv_witnessStiffness_mul_witnessRankOne (c : ℝ) :
    ((witnessStiffness⁻¹ * witnessRankOne c).map Complex.ofReal) *ᵥ (![1, 1] : Fin 2 → ℂ) =
      ((2 * c : ℝ) : ℂ) • (![1, 1] : Fin 2 → ℂ) := by
  have hAinv : witnessStiffness⁻¹ * witnessRankOne c = witnessRankOne c := by
    have hA_mul : witnessStiffness * witnessRankOne c = witnessRankOne c := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [witnessStiffness, witnessRankOne] <;> ring
    have hdet : IsUnit witnessStiffness.det :=
      witnessStiffness.isUnit_iff_isUnit_det.mp witnessStiffness_posDef.isUnit
    calc
      witnessStiffness⁻¹ * witnessRankOne c
        = witnessStiffness⁻¹ * (witnessStiffness * witnessRankOne c) := by rw [hA_mul]
      _ = (witnessStiffness⁻¹ * witnessStiffness) * witnessRankOne c := by
          rw [Matrix.mul_assoc]
      _ = witnessRankOne c := by rw [nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [hAinv]
  ext i; fin_cases i <;>
    simp [witnessRankOne, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma not_spectralRadius_lt_one_witnessRankOne {c : ℝ} (hc : 1 ≤ 2 * c) :
    ¬ spectralRadius ℂ ((witnessStiffness⁻¹ * witnessRankOne c).map Complex.ofReal) < 1 := by
  intro hlt
  have hmem : ((2 * c : ℝ) : ℂ) ∈
      spectrum ℂ ((witnessStiffness⁻¹ * witnessRankOne c).map Complex.ofReal) := by
    rw [mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨![1, 1], fun h0 ↦ by simpa using congrFun h0 0,
      inv_witnessStiffness_mul_witnessRankOne c⟩
  have hle : (‖((2 * c : ℝ) : ℂ)‖₊ : ℝ≥0∞) ≤
      spectralRadius ℂ ((witnessStiffness⁻¹ * witnessRankOne c).map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun μ _ ↦ (‖μ‖₊ : ℝ≥0∞)) ((2 * c : ℝ) : ℂ) hmem
  have hbound : ‖((2 * c : ℝ) : ℂ)‖ < 1 := by exact_mod_cast hle.trans_lt hlt
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hbound
  linarith

/-- **Strictly definite `Fin 2` coupled witness**: for `A = [[2, -1], [-1, 2]]` and
`B = (1 / 4) [[1, 1], [1, 1]]`, `A.PosDef`, `B.PosSemidef`, `(A - B).PosDef`, and
`spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) < 1`. -/
theorem pencilSpectralRadius_posDef_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 4
    A.PosDef ∧ B.PosSemidef ∧ (A - B).PosDef ∧
      spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) < 1 := by
  dsimp only
  change witnessStiffness.PosDef ∧ (witnessRankOne (1 / 4)).PosSemidef ∧
    (witnessStiffness - witnessRankOne (1 / 4)).PosDef ∧
    spectralRadius ℂ ((witnessStiffness⁻¹ * witnessRankOne (1 / 4)).map Complex.ofReal) < 1
  have hA := witnessStiffness_posDef
  have hB := witnessRankOne_posSemidef (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hsub : (witnessStiffness - witnessRankOne (1 / 4)).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [witnessStiffness, witnessRankOne]
    · have hq : star x ⬝ᵥ (witnessStiffness - witnessRankOne (1 / 4)) *ᵥ x =
          (1 / 4 : ℝ) * (x 0 + x 1) ^ 2 + (3 / 2 : ℝ) * (x 0 - x 1) ^ 2 := by
        simp [witnessStiffness, witnessRankOne, dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [hq]
      by_contra hle
      push Not at hle
      have hp : x 0 + x 1 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 + x 1)]
      have hm : x 0 - x 1 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0 + x 1)]
      have hx0 : x 0 = 0 := by linarith
      have hx1 : x 1 = 0 := by linarith
      exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  exact ⟨hA, hB, hsub, (hA.sub_posDef_iff_spectralRadius_map_ofReal_lt_one hB).mp hsub⟩

/-- **Semidefinite boundary `Fin 2` coupled witness**: for `A = [[2, -1], [-1, 2]]` and
`B = (1 / 2) [[1, 1], [1, 1]]`, `A.PosDef`, `B.PosSemidef`, `(A - B).PosSemidef`,
`¬ (A - B).PosDef`, and `spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) = 1`. -/
theorem pencilSpectralRadius_boundary_posSemidef_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1 / 2
    A.PosDef ∧ B.PosSemidef ∧ (A - B).PosSemidef ∧ ¬ (A - B).PosDef ∧
      spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) = 1 := by
  dsimp only
  change witnessStiffness.PosDef ∧ (witnessRankOne (1 / 2)).PosSemidef ∧
    (witnessStiffness - witnessRankOne (1 / 2)).PosSemidef ∧
    ¬ (witnessStiffness - witnessRankOne (1 / 2)).PosDef ∧
    spectralRadius ℂ ((witnessStiffness⁻¹ * witnessRankOne (1 / 2)).map Complex.ofReal) = 1
  have hA := witnessStiffness_posDef
  have hB := witnessRankOne_posSemidef (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hsub_psd : (witnessStiffness - witnessRankOne (1 / 2)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [witnessStiffness, witnessRankOne]
    · have hq : star x ⬝ᵥ (witnessStiffness - witnessRankOne (1 / 2)) *ᵥ x =
          (3 / 2 : ℝ) * (x 0 - x 1) ^ 2 := by
        simp [witnessStiffness, witnessRankOne, dotProduct, mulVec, Fin.sum_univ_two]; ring
      rw [hq]
      exact mul_nonneg (by norm_num) (sq_nonneg _)
  have hnot_pd : ¬ (witnessStiffness - witnessRankOne (1 / 2)).PosDef := by
    intro hpd
    have hpos := hpd.dotProduct_mulVec_pos (x := ![1, 1]) (fun h0 ↦ by simpa using congrFun h0 0)
    have hzero : star (![1, 1] : Fin 2 → ℝ) ⬝ᵥ
        (witnessStiffness - witnessRankOne (1 / 2)) *ᵥ (![1, 1] : Fin 2 → ℝ) = 0 := by
      simp [witnessStiffness, witnessRankOne, dotProduct, mulVec, Fin.sum_univ_two]; norm_num
    linarith
  have hle : spectralRadius ℂ
      ((witnessStiffness⁻¹ * witnessRankOne (1 / 2)).map Complex.ofReal) ≤ 1 :=
    (hA.sub_posSemidef_iff_spectralRadius_map_ofReal_le_one hB).mp hsub_psd
  have hnot_lt : ¬ spectralRadius ℂ
      ((witnessStiffness⁻¹ * witnessRankOne (1 / 2)).map Complex.ofReal) < 1 :=
    not_spectralRadius_lt_one_witnessRankOne (by norm_num)
  exact ⟨hA, hB, hsub_psd, hnot_pd, le_antisymm hle (not_lt.mp hnot_lt)⟩

/-- **Supercritical `Fin 2` coupled witness**: for `A = [[2, -1], [-1, 2]]` and
`B = [[1, 1], [1, 1]]`, `A.PosDef`, `B.PosSemidef`, `1 < spectralRadius ℂ ((A⁻¹ * B).map
Complex.ofReal)`, and `¬ (A - B).PosSemidef`. -/
theorem not_posSemidef_of_one_lt_spectralRadius_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    A.PosDef ∧ B.PosSemidef ∧
      1 < spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) ∧ ¬ (A - B).PosSemidef := by
  dsimp only
  change witnessStiffness.PosDef ∧ (witnessRankOne 1).PosSemidef ∧
    1 < spectralRadius ℂ ((witnessStiffness⁻¹ * witnessRankOne 1).map Complex.ofReal) ∧
    ¬ (witnessStiffness - witnessRankOne 1).PosSemidef
  have hA := witnessStiffness_posDef
  have hB := witnessRankOne_posSemidef (by norm_num : (0 : ℝ) ≤ 1)
  have hmem : (2 : ℂ) ∈
      spectrum ℂ ((witnessStiffness⁻¹ * witnessRankOne 1).map Complex.ofReal) := by
    rw [mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨![1, 1], fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
    simpa using inv_witnessStiffness_mul_witnessRankOne 1
  have hle : (‖(2 : ℂ)‖₊ : ℝ≥0∞) ≤
      spectralRadius ℂ ((witnessStiffness⁻¹ * witnessRankOne 1).map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun μ _ ↦ (‖μ‖₊ : ℝ≥0∞)) (2 : ℂ) hmem
  have hlt : 1 < spectralRadius ℂ ((witnessStiffness⁻¹ * witnessRankOne 1).map Complex.ofReal) := by
    refine lt_of_lt_of_le ?_ hle
    have hnorm : (‖(2 : ℂ)‖₊ : ℝ≥0∞) = 2 := by norm_num
    rw [hnorm]
    norm_num
  have hnot_psd : ¬ (witnessStiffness - witnessRankOne 1).PosSemidef := by
    rw [hA.sub_posSemidef_iff_spectralRadius_map_ofReal_le_one hB]
    exact not_le.mpr hlt
  exact ⟨hA, hB, hlt, hnot_psd⟩

/-- **Sharpness of `B.PosSemidef`**: dropping `B.PosSemidef` allows symmetric indefinite `B` such
that `A.PosDef` and `(A - B).PosDef` while `1 < spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal)`.
-/
theorem not_posSemidef_sharpness_indefinite_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-2, 0]
    A.PosDef ∧ B.IsHermitian ∧ ¬ B.PosSemidef ∧ (A - B).PosDef ∧
      1 < spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := 1
  set B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-2, 0]
  have hBherm : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hBnot_psd : ¬ B.PosSemidef := fun hpsd ↦ by
    have h0 := hpsd.dotProduct_mulVec_nonneg ![1, 0]
    simp [B, dotProduct, mulVec, Fin.sum_univ_two] at h0
    linarith
  have hsub : (A - B).PosDef := by
    have heq : A - B = diagonal ![3, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]; norm_num
    rw [heq]
    exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hmem : (-2 : ℂ) ∈ spectrum ℂ ((A⁻¹ * B).map Complex.ofReal) := by
    rw [mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨![1, 0], fun h0 ↦ by simpa using congrFun h0 0, ?_⟩
    ext i; fin_cases i <;> simp [A, B, mulVec, dotProduct, Fin.sum_univ_two]
  have hle : (‖(-2 : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun μ _ ↦ (‖μ‖₊ : ℝ≥0∞)) (-2 : ℂ) hmem
  have hlt : 1 < spectralRadius ℂ ((A⁻¹ * B).map Complex.ofReal) := by
    refine lt_of_lt_of_le ?_ hle
    have hnorm : (‖(-2 : ℂ)‖₊ : ℝ≥0∞) = 2 := by norm_num
    rw [hnorm]
    norm_num
  exact ⟨PosDef.one, hBherm, hBnot_psd, hsub, hlt⟩

end Witnesses

end Matrix
