/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares

import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
import PaperLib.Analysis.Matrix.PolarFrobeniusPerturbation
import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Canonical Thin Polar Factorizations and Ren-Cang Li's Polar Perturbation Bounds

This module develops canonical thin polar factorizations and non-asymptotic Euclidean spectral
perturbation bounds for the unitary polar factors of rectangular full-column-rank matrices over
`𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`):

1. **Canonical thin polar factorization and uniqueness (`Matrix.thinPolarModulus`,
   `Matrix.thinPolarFactor`)**: for any rectangular matrix `B : Matrix n r 𝕜`, defines
   `B.thinPolarModulus = CFC.sqrt (Bᴴ * B)` and `B.thinPolarFactor = B * (B.thinPolarModulus)⁻¹`,
   proves that whenever `Function.Injective B.mulVec` (in particular whenever
   `0 < B.minSingularValue`), `B.thinPolarModulus` is positive definite and a unit,
   `B.thinPolarFactor` has unitary columns (`Uᴴ * U = 1`), `B = U * H`, and `(U, H)` is the unique
   such factorization, coinciding with `PaperLib.Matrix.polarFactor` on full-column-rank matrices.
2. **Hermitian quadratic coercivity and Sylvester identity**: proves
   `H.minSingularValue * ‖v‖^2 ≤ RCLike.re ⟪H v, v⟫` for positive-semidefinite `H` and derives the
   exact Sylvester equation
   `H₂ * (U₂ᴴ * U₁ - 1) + (U₂ᴴ * U₁ - 1) * H₁ = U₂ᴴ * (B₁ - B₂) - (B₁ - B₂)ᴴ * U₁`.
3. **Ren-Cang Li's polar factor perturbation bounds**: routes the inner unitary-defect bound, the
   square unitary bound, the rectangular thin polar perturbation bound, the symmetric `max`
   sharpening, and the `3 / σ_min(B₁)` simplified corollary through the canonical
   `PaperLib.Matrix.polarFactor` / `PolarFrobeniusPerturbation` machinery.
4. **Two-dimensional attainment and boundary witnesses**: constructs an exact `2 × 2` equality
   witness for `2 / (σ_min(B₁) + σ_min(B₂))` and a rank-deficient boundary witness showing the
   non-degeneracy condition cannot be removed.

## Main declarations

- `Matrix.thinPolarModulus`, `Matrix.thinPolarFactor`,
  `Matrix.posDef_thinPolarModulus_of_mulVec_injective`,
  `Matrix.isUnit_thinPolarModulus_of_mulVec_injective`,
  `Matrix.isUnitaryCols_thinPolarFactor_of_mulVec_injective`,
  `Matrix.thinPolarFactor_mul_thinPolarModulus_of_mulVec_injective`,
  `Matrix.eq_thinPolarModulus_of_eq_mul`, `Matrix.eq_thinPolarFactor_of_eq_mul`,
  `Matrix.minSingularValue_thinPolarModulus_of_eq_mul`.
- `Matrix.PosSemidef.minSingularValue_mul_norm_sq_le_re_inner`,
  `Matrix.polar_conjTranspose_mul_sub_one_sylvester_eq`,
  `Matrix.l2_opNorm_conjTranspose_mul_sub_one_le`,
  `Matrix.l2_opNorm_sub_le_of_square_polar`,
  `Matrix.l2_opNorm_sub_le_of_polar`,
  `Matrix.l2_opNorm_sub_le_max_of_polar`,
  `Matrix.l2_opNorm_sub_le_three_div_of_polar`,
  `Matrix.l2_opNorm_thinPolarFactor_sub_le`,
  `Matrix.l2_opNorm_thinPolarFactor_sub_le_three_div`.
- `Matrix.polarPerturbation_square_sharp_fin_two`,
  `Matrix.not_exists_thinPolar_zero_fin_two`.

## References

* Eleanor Jones, Yuji Nakatsukasa, *SubApSnap: Solving parameter-dependent linear systems with a
  snapshot and subsampling*, arXiv:2510.04825 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator MatrixOrder

namespace Matrix

/-! ### 1. Canonical Thin Polar Factorization and Uniqueness -/

section ThinPolarDefs

variable {𝕜 r : Type*} [RCLike 𝕜] [Fintype r] [DecidableEq r]

/-- Canonical positive-semidefinite modulus `(Bᴴ * B)^{1/2}` of a rectangular matrix `B`. -/
noncomputable def thinPolarModulus {n : Type*} [Fintype n] (B : Matrix n r 𝕜) : Matrix r r 𝕜 :=
  CFC.sqrt (Bᴴ * B)

/-- Definitional expansion of `Matrix.thinPolarModulus`. -/
theorem thinPolarModulus_def {n : Type*} [Fintype n] (B : Matrix n r 𝕜) :
    B.thinPolarModulus = CFC.sqrt (Bᴴ * B) := by rfl

/-- Canonical thin unitary polar factor `B * (Bᴴ * B)^{-1/2}` of a rectangular matrix `B`
(using Mathlib's nonsingular matrix inverse convention). -/
noncomputable def thinPolarFactor {n : Type*} [Fintype n] (B : Matrix n r 𝕜) : Matrix n r 𝕜 :=
  B * (B.thinPolarModulus)⁻¹

/-- Definitional expansion of `Matrix.thinPolarFactor`. -/
theorem thinPolarFactor_def {n : Type*} [Fintype n] (B : Matrix n r 𝕜) :
    B.thinPolarFactor = B * (B.thinPolarModulus)⁻¹ := by rfl

/-- The thin polar modulus of the zero matrix is `0`. -/
@[simp, grind =]
theorem thinPolarModulus_zero {n : Type*} [Fintype n] :
    (0 : Matrix n r 𝕜).thinPolarModulus = 0 := by
  simp [thinPolarModulus_def]

/-- The thin polar factor of the zero matrix is `0`. -/
@[simp, grind =]
theorem thinPolarFactor_zero {n : Type*} [Fintype n] :
    (0 : Matrix n r 𝕜).thinPolarFactor = 0 := by
  simp [thinPolarFactor_def]

/-- The thin polar modulus of the identity matrix is `1`. -/
@[simp, grind =]
theorem thinPolarModulus_one : (1 : Matrix r r 𝕜).thinPolarModulus = 1 := by
  simp [thinPolarModulus_def]

/-- The thin polar factor of the identity matrix is `1`. -/
@[simp, grind =]
theorem thinPolarFactor_one : (1 : Matrix r r 𝕜).thinPolarFactor = 1 := by
  simp [thinPolarFactor_def]

variable {n : Type*} [Fintype n]

/-- For every rectangular matrix `B`, `B.thinPolarModulus` is positive semidefinite. -/
theorem posSemidef_thinPolarModulus (B : Matrix n r 𝕜) : B.thinPolarModulus.PosSemidef := by
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Bᴴ * B))

/-- For every rectangular matrix `B`, `B.thinPolarModulus` is Hermitian. -/
theorem isHermitian_thinPolarModulus (B : Matrix n r 𝕜) : B.thinPolarModulus.IsHermitian :=
  B.posSemidef_thinPolarModulus.isHermitian

/-- Squaring `B.thinPolarModulus` recovers the Gram matrix `Bᴴ * B`. -/
@[simp]
theorem thinPolarModulus_mul_self (B : Matrix n r 𝕜) :
    B.thinPolarModulus * B.thinPolarModulus = Bᴴ * B := by
  exact CFC.sqrt_mul_sqrt_self (Bᴴ * B) (posSemidef_conjTranspose_mul_self B).nonneg

/-- For a full-column-rank matrix `B`, `B.thinPolarModulus` is Hermitian positive definite. -/
theorem posDef_thinPolarModulus_of_mulVec_injective {B : Matrix n r 𝕜}
    (hB : Function.Injective B.mulVec) : B.thinPolarModulus.PosDef := by
  have hG : (Bᴴ * B).PosDef := posDef_conjTranspose_mul_self_of_mulVec_injective hB
  have hunit : IsUnit B.thinPolarModulus := hG.isStrictlyPositive.isUnit_cfcSqrt (Bᴴ * B)
  exact B.posSemidef_thinPolarModulus.posDef_iff_det_ne_zero.mpr
    ((isUnit_iff_isUnit_det B.thinPolarModulus).mp hunit).ne_zero

/-- For a full-column-rank matrix `B`, `B.thinPolarModulus` is a unit. -/
theorem isUnit_thinPolarModulus_of_mulVec_injective {B : Matrix n r 𝕜}
    (hB : Function.Injective B.mulVec) : IsUnit B.thinPolarModulus :=
  (B.posDef_thinPolarModulus_of_mulVec_injective hB).isUnit

/-- For a full-column-rank matrix `B`, `B.thinPolarFactor` has unitary columns (`Uᴴ * U = 1`). -/
theorem isUnitaryCols_thinPolarFactor_of_mulVec_injective {B : Matrix n r 𝕜}
    (hB : Function.Injective B.mulVec) : B.thinPolarFactor.IsUnitaryCols := by
  have hH_unit : IsUnit B.thinPolarModulus := B.isUnit_thinPolarModulus_of_mulVec_injective hB
  have hH_det : IsUnit B.thinPolarModulus.det := (isUnit_iff_isUnit_det _).mp hH_unit
  rw [isUnitaryCols_iff, thinPolarFactor_def]
  calc (B * (B.thinPolarModulus)⁻¹)ᴴ * (B * (B.thinPolarModulus)⁻¹)
      = ((B.thinPolarModulus)⁻¹)ᴴ * (Bᴴ * B) * (B.thinPolarModulus)⁻¹ := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = ((B.thinPolarModulus)⁻¹ * B.thinPolarModulus) *
          (B.thinPolarModulus * (B.thinPolarModulus)⁻¹) := by
          rw [conjTranspose_nonsing_inv, B.isHermitian_thinPolarModulus.eq,
            ← B.thinPolarModulus_mul_self]
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [nonsing_inv_mul _ hH_det, mul_nonsing_inv _ hH_det, Matrix.one_mul]

/-- Canonical thin polar factorization identity: `B.thinPolarFactor * B.thinPolarModulus = B`
whenever `Function.Injective B.mulVec`. -/
theorem thinPolarFactor_mul_thinPolarModulus_of_mulVec_injective {B : Matrix n r 𝕜}
    (hB : Function.Injective B.mulVec) :
    B.thinPolarFactor * B.thinPolarModulus = B := by
  have hH_det : IsUnit B.thinPolarModulus.det :=
    (isUnit_iff_isUnit_det _).mp (B.isUnit_thinPolarModulus_of_mulVec_injective hB)
  rw [thinPolarFactor_def, Matrix.mul_assoc, nonsing_inv_mul _ hH_det, Matrix.mul_one]

/-- **Uniqueness of the positive polar modulus**: if `B = U * H` with `U.IsUnitaryCols` and
`H.PosSemidef`, then `H = B.thinPolarModulus`. -/
theorem eq_thinPolarModulus_of_eq_mul {B U : Matrix n r 𝕜} {H : Matrix r r 𝕜}
    (hU : U.IsUnitaryCols) (hH : H.PosSemidef) (hBUH : B = U * H) :
    H = B.thinPolarModulus := by
  have hH_sq : H * H = Bᴴ * B := by
    calc H * H = Hᴴ * H := by rw [hH.isHermitian.eq]
      _ = Hᴴ * (Uᴴ * U) * H := by rw [isUnitaryCols_iff.mp hU, Matrix.mul_one]
      _ = (U * H)ᴴ * (U * H) := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = Bᴴ * B := by rw [← hBUH]
  exact (CFC.sqrt_unique (a := Bᴴ * B) (b := H) hH_sq hH.nonneg).symm

/-- **Uniqueness of the thin unitary polar factor**: if `B = U * H` with `U.IsUnitaryCols` and
`H.PosDef`, then `U = B.thinPolarFactor`. -/
theorem eq_thinPolarFactor_of_eq_mul {B U : Matrix n r 𝕜} {H : Matrix r r 𝕜}
    (hU : U.IsUnitaryCols) (hH : H.PosDef) (hBUH : B = U * H) :
    U = B.thinPolarFactor := by
  have hHeq : H = B.thinPolarModulus := eq_thinPolarModulus_of_eq_mul hU hH.posSemidef hBUH
  have hH_det : IsUnit H.det := (isUnit_iff_isUnit_det H).mp hH.isUnit
  calc U = U * (H * H⁻¹) := by rw [mul_nonsing_inv H hH_det, Matrix.mul_one]
    _ = (U * H) * H⁻¹ := by rw [Matrix.mul_assoc]
    _ = B * (B.thinPolarModulus)⁻¹ := by rw [← hBUH, hHeq]
    _ = B.thinPolarFactor := (thinPolarFactor_def B).symm

/-- When `B = U * H` with `U.IsUnitaryCols` and `H.PosSemidef`, the minimum singular value of
`H` equals `B.minSingularValue`. -/
theorem minSingularValue_eq_of_eq_mul {B U : Matrix n r 𝕜} {H : Matrix r r 𝕜}
    (hU : U.IsUnitaryCols) (hBUH : B = U * H) :
    H.minSingularValue = B.minSingularValue := by
  rw [hBUH, hU.minSingularValue_mul]

/-- When `Function.Injective B.mulVec`, `B.thinPolarModulus.minSingularValue =
B.minSingularValue`. -/
theorem minSingularValue_thinPolarModulus_of_eq_mul {B : Matrix n r 𝕜}
    (hB : Function.Injective B.mulVec) :
    B.thinPolarModulus.minSingularValue = B.minSingularValue :=
  minSingularValue_eq_of_eq_mul
    (B.isUnitaryCols_thinPolarFactor_of_mulVec_injective hB)
    (B.thinPolarFactor_mul_thinPolarModulus_of_mulVec_injective hB).symm

/-- Positive `minSingularValue` yields injectivity of `B.mulVec` and nonemptiness of `r`. -/
theorem mulVec_injective_of_minSingularValue_pos {B : Matrix n r 𝕜}
    (hσ : 0 < B.minSingularValue) : Nonempty r ∧ Function.Injective B.mulVec := by
  obtain ⟨hn, hinj⟩ := B.minSingularValue_pos_iff.mp hσ
  refine ⟨hn, fun x y hxy ↦ ?_⟩
  have hlin : B.toEuclideanLin (WithLp.toLp 2 x) = B.toEuclideanLin (WithLp.toLp 2 y) :=
    WithLp.ofLp_injective 2 hxy
  exact congrArg WithLp.ofLp (hinj hlin)

private lemma thinPolarFactor_eq_polarFactor_of_mulVec_injective {B : Matrix n r 𝕜}
    (hB : Function.Injective B.mulVec) :
    B.thinPolarFactor = PaperLib.Matrix.polarFactor B :=
  (eq_thinPolarFactor_of_eq_mul
    (PaperLib.Matrix.isUnitaryCols_polarFactor_of_mulVec_injective hB)
    (B.posDef_thinPolarModulus_of_mulVec_injective hB)
    (PaperLib.Matrix.polarFactor_mul_sqrt_conjTranspose_mul_self B).symm).symm

end ThinPolarDefs

/-! ### 2. Quadratic Coercivity and Sylvester Polar Identity -/

section SylvesterPolar

variable {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n] [Fintype r]

/-- **Positive-semidefinite Rayleigh coercivity via `minSingularValue`**: for every
`H : Matrix r r 𝕜` with `H.PosSemidef` and every `v : EuclideanSpace 𝕜 r`,
`H.minSingularValue * ‖v‖ ^ 2 ≤ RCLike.re ⟪H.toEuclideanLin v, v⟫_𝕜`. -/
theorem PosSemidef.minSingularValue_mul_norm_sq_le_re_inner [DecidableEq r] {H : Matrix r r 𝕜}
    (hH : H.PosSemidef) (v : EuclideanSpace 𝕜 r) :
    H.minSingularValue * ‖v‖ ^ 2 ≤ RCLike.re ⟪H.toEuclideanLin v, v⟫_𝕜 := by
  by_cases hr : Nonempty r
  · let lastIdx : Fin (Fintype.card r) :=
      ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    have hmin : H.minSingularValue = hH.isHermitian.eigenvalues₀ lastIdx := by
      rw [minSingularValue_def]
      exact singularValues_toEuclideanLin_of_posSemidef hH lastIdx
    rw [hmin]
    exact hH.mul_norm_sq_le_re_inner_of_eigenvalues
      hH.isHermitian.eigenvalues₀_last_le_eigenvalues v
  · have : IsEmpty r := not_nonempty_iff.mp hr
    have hv0 : v = 0 := Subsingleton.elim v 0
    simp [hv0]

/-- **Exact Sylvester equation for the thin unitary polar defect `U₂ᴴ * U₁ - 1`**: whenever
`B₁ = U₁ * H₁` and `B₂ = U₂ * H₂` with `U₁.IsUnitaryCols`, `U₂.IsUnitaryCols`,
`H₁.IsHermitian`, and `H₂.IsHermitian`,
`H₂ * (U₂ᴴ * U₁ - 1) + (U₂ᴴ * U₁ - 1) * H₁ = U₂ᴴ * (B₁ - B₂) - (B₁ - B₂)ᴴ * U₁`. -/
theorem polar_conjTranspose_mul_sub_one_sylvester_eq [DecidableEq r]
    {B₁ B₂ U₁ U₂ : Matrix n r 𝕜} {H₁ H₂ : Matrix r r 𝕜}
    (hU₁ : U₁.IsUnitaryCols) (hU₂ : U₂.IsUnitaryCols)
    (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hB₁ : B₁ = U₁ * H₁) (hB₂ : B₂ = U₂ * H₂) :
    H₂ * (U₂ᴴ * U₁ - 1) + (U₂ᴴ * U₁ - 1) * H₁ =
      U₂ᴴ * (B₁ - B₂) - (B₁ - B₂)ᴴ * U₁ := by
  have hB₁_adj : B₁ᴴ * U₁ = H₁ := by
    calc B₁ᴴ * U₁ = H₁ᴴ * (U₁ᴴ * U₁) := by
          rw [hB₁, conjTranspose_mul, Matrix.mul_assoc]
      _ = H₁ := by rw [hH₁.eq, isUnitaryCols_iff.mp hU₁, Matrix.mul_one]
  have hB₂_adj : U₂ᴴ * B₂ = H₂ := by
    calc U₂ᴴ * B₂ = (U₂ᴴ * U₂) * H₂ := by rw [hB₂, Matrix.mul_assoc]
      _ = H₂ := by rw [isUnitaryCols_iff.mp hU₂, Matrix.one_mul]
  have hU₁_adj : U₂ᴴ * B₁ = (U₂ᴴ * U₁) * H₁ := by rw [hB₁, Matrix.mul_assoc]
  have hB₂_U₁ : B₂ᴴ * U₁ = H₂ * (U₂ᴴ * U₁) := by
    calc B₂ᴴ * U₁ = (H₂ᴴ * U₂ᴴ) * U₁ := by rw [hB₂, conjTranspose_mul]
      _ = H₂ * (U₂ᴴ * U₁) := by rw [hH₂.eq, Matrix.mul_assoc]
  calc H₂ * (U₂ᴴ * U₁ - 1) + (U₂ᴴ * U₁ - 1) * H₁
      = H₂ * (U₂ᴴ * U₁) - H₂ + ((U₂ᴴ * U₁) * H₁ - H₁) := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    _ = U₂ᴴ * B₁ - U₂ᴴ * B₂ - (B₁ᴴ * U₁ - B₂ᴴ * U₁) := by
          rw [hU₁_adj, hB₂_adj, hB₁_adj, hB₂_U₁]; abel
    _ = U₂ᴴ * (B₁ - B₂) - (B₁ - B₂)ᴴ * U₁ := by
          rw [Matrix.mul_sub, conjTranspose_sub, Matrix.sub_mul]

/-- **Ren-Cang Li's unitary-defect Sylvester bound**: whenever `B₁ = U₁ * H₁` and `B₂ = U₂ * H₂`
with `Uᵢ.IsUnitaryCols`, `Hᵢ.PosSemidef`, and `0 < B₁.minSingularValue + B₂.minSingularValue`,
`‖U₂ᴴ * U₁ - 1‖ ≤ (2 / (B₁.minSingularValue + B₂.minSingularValue)) * ‖B₁ - B₂‖`. -/
theorem l2_opNorm_conjTranspose_mul_sub_one_le [DecidableEq r]
    {B₁ B₂ U₁ U₂ : Matrix n r 𝕜} {H₁ H₂ : Matrix r r 𝕜}
    (hU₁ : U₁.IsUnitaryCols) (hU₂ : U₂.IsUnitaryCols)
    (hH₁ : H₁.PosSemidef) (hH₂ : H₂.PosSemidef)
    (hB₁ : B₁ = U₁ * H₁) (hB₂ : B₂ = U₂ * H₂)
    (hσ : 0 < B₁.minSingularValue + B₂.minSingularValue) :
    ‖U₂ᴴ * U₁ - 1‖ ≤ (2 / (B₁.minSingularValue + B₂.minSingularValue)) * ‖B₁ - B₂‖ := by
  have : Nonempty r := by
    rcases lt_or_ge 0 B₁.minSingularValue with h1 | h1
    · exact (mulVec_injective_of_minSingularValue_pos h1).1
    · exact (mulVec_injective_of_minSingularValue_pos (by linarith)).1
  let lastIdx : Fin (Fintype.card r) :=
    ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hσ₁ : B₁.minSingularValue = hH₁.isHermitian.eigenvalues₀ lastIdx := by
    rw [← minSingularValue_eq_of_eq_mul hU₁ hB₁, minSingularValue_def]
    exact singularValues_toEuclideanLin_of_posSemidef hH₁ lastIdx
  have hσ₂ : B₂.minSingularValue = hH₂.isHermitian.eigenvalues₀ lastIdx := by
    rw [← minSingularValue_eq_of_eq_mul hU₂ hB₂, minSingularValue_def]
    exact singularValues_toEuclideanLin_of_posSemidef hH₂ lastIdx
  rw [hσ₁, hσ₂] at hσ ⊢
  exact l2_opNorm_conjTranspose_mul_sub_one_le_of_polar_eigenvalues
    hU₁ hU₂ hH₁ hH₂ hB₁ hB₂ hσ
    hH₁.isHermitian.eigenvalues₀_last_le_eigenvalues
    hH₂.isHermitian.eigenvalues₀_last_le_eigenvalues

end SylvesterPolar

/-! ### 3. Ren-Cang Li's Polar Factor Perturbation Bounds -/

section LiPolarPerturbation

variable {𝕜 n r : Type*} [RCLike 𝕜] [Fintype n] [Fintype r]

/-- **Square unitary polar factor perturbation bound (Ren-Cang Li)**: when `U₂` is unitary on
both sides (`U₂ * U₂ᴴ = 1`), `‖U₁ - U₂‖ = ‖U₂ᴴ * U₁ - 1‖`, so
`‖U₁ - U₂‖ ≤ (2 / (B₁.minSingularValue + B₂.minSingularValue)) * ‖B₁ - B₂‖`. -/
theorem l2_opNorm_sub_le_of_square_polar [DecidableEq n] [DecidableEq r]
    {B₁ B₂ U₁ U₂ : Matrix n r 𝕜} {H₁ H₂ : Matrix r r 𝕜}
    (hU₁ : U₁.IsUnitaryCols) (hU₂ : U₂.IsUnitaryCols) (hU₂_sq : U₂ * U₂ᴴ = 1)
    (hH₁ : H₁.PosSemidef) (hH₂ : H₂.PosSemidef)
    (hB₁ : B₁ = U₁ * H₁) (hB₂ : B₂ = U₂ * H₂)
    (hσ : 0 < B₁.minSingularValue + B₂.minSingularValue) :
    ‖U₁ - U₂‖ ≤ (2 / (B₁.minSingularValue + B₂.minSingularValue)) * ‖B₁ - B₂‖ := by
  have hid : U₁ - U₂ = U₂ * (U₂ᴴ * U₁ - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU₂_sq, Matrix.one_mul]
  rw [hid, hU₂.l2_opNorm_mul]
  exact l2_opNorm_conjTranspose_mul_sub_one_le hU₁ hU₂ hH₁ hH₂ hB₁ hB₂ hσ

/-- **Ren-Cang Li's thin polar factor perturbation bound**: for rectangular matrices
`B₁ = U₁ * H₁` and `B₂ = U₂ * H₂` with `Uᵢ.IsUnitaryCols`, `H₁.PosDef`, `H₂.PosSemidef`, and
`0 < B₁.minSingularValue`,
`‖U₁ - U₂‖ ≤
  (2 / (B₁.minSingularValue + B₂.minSingularValue) + 1 / B₁.minSingularValue) * ‖B₁ - B₂‖`. -/
theorem l2_opNorm_sub_le_of_polar [DecidableEq r]
    {B₁ B₂ U₁ U₂ : Matrix n r 𝕜} {H₁ H₂ : Matrix r r 𝕜}
    (hU₁ : U₁.IsUnitaryCols) (hU₂ : U₂.IsUnitaryCols)
    (hH₁ : H₁.PosDef) (hH₂ : H₂.PosSemidef)
    (hB₁ : B₁ = U₁ * H₁) (hB₂ : B₂ = U₂ * H₂)
    (hσ₁ : 0 < B₁.minSingularValue) :
    ‖U₁ - U₂‖ ≤
      (2 / (B₁.minSingularValue + B₂.minSingularValue) + 1 / B₁.minSingularValue) * ‖B₁ - B₂‖ := by
  obtain ⟨hn, _⟩ := mulVec_injective_of_minSingularValue_pos hσ₁
  have : Nonempty r := hn
  let lastIdx : Fin (Fintype.card r) :=
    ⟨Fintype.card r - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hσB₁ : B₁.minSingularValue = hH₁.isHermitian.eigenvalues₀ lastIdx := by
    rw [← minSingularValue_eq_of_eq_mul hU₁ hB₁, minSingularValue_def]
    exact singularValues_toEuclideanLin_of_posSemidef hH₁.posSemidef lastIdx
  have hσB₂ : B₂.minSingularValue = hH₂.isHermitian.eigenvalues₀ lastIdx := by
    rw [← minSingularValue_eq_of_eq_mul hU₂ hB₂, minSingularValue_def]
    exact singularValues_toEuclideanLin_of_posSemidef hH₂ lastIdx
  rw [hσB₁] at hσ₁
  rw [hσB₁, hσB₂]
  exact l2_opNorm_sub_le_of_polar_eigenvalues hU₁ hU₂ hH₁ hH₂ hB₁ hB₂
    hσ₁ (by rw [← hσB₂]; exact B₂.minSingularValue_nonneg)
    hH₁.isHermitian.eigenvalues₀_last_le_eigenvalues
    hH₂.isHermitian.eigenvalues₀_last_le_eigenvalues

/-- **Symmetric sharpening of Ren-Cang Li's thin polar bound**: when both `H₁` and `H₂` are
positive definite (`0 < B₁.minSingularValue` and `0 < B₂.minSingularValue`),
`‖U₁ - U₂‖ ≤ (2 / (σ_min(B₁) + σ_min(B₂)) + 1 / max σ_min(B₁) σ_min(B₂)) * ‖B₁ - B₂‖`. -/
theorem l2_opNorm_sub_le_max_of_polar [DecidableEq r]
    {B₁ B₂ U₁ U₂ : Matrix n r 𝕜} {H₁ H₂ : Matrix r r 𝕜}
    (hU₁ : U₁.IsUnitaryCols) (hU₂ : U₂.IsUnitaryCols)
    (hH₁ : H₁.PosDef) (hH₂ : H₂.PosDef)
    (hB₁ : B₁ = U₁ * H₁) (hB₂ : B₂ = U₂ * H₂)
    (hσ₁ : 0 < B₁.minSingularValue) (hσ₂ : 0 < B₂.minSingularValue) :
    ‖U₁ - U₂‖ ≤
      (2 / (B₁.minSingularValue + B₂.minSingularValue) +
        1 / max B₁.minSingularValue B₂.minSingularValue) * ‖B₁ - B₂‖ := by
  rcases le_total B₂.minSingularValue B₁.minSingularValue with hle | hle
  · rw [max_eq_left hle]
    exact l2_opNorm_sub_le_of_polar hU₁ hU₂ hH₁ hH₂.posSemidef hB₁ hB₂ hσ₁
  · rw [max_eq_right hle, norm_sub_rev U₁ U₂, norm_sub_rev B₁ B₂, add_comm B₁.minSingularValue]
    exact l2_opNorm_sub_le_of_polar hU₂ hU₁ hH₂ hH₁.posSemidef hB₂ hB₁ hσ₂

/-- **Three-over-`σ_min(B₁)` polar factor perturbation bound**: under the hypotheses of
`Matrix.l2_opNorm_sub_le_of_polar`,
`‖U₁ - U₂‖ ≤ (3 / B₁.minSingularValue) * ‖B₁ - B₂‖`. -/
theorem l2_opNorm_sub_le_three_div_of_polar [DecidableEq r]
    {B₁ B₂ U₁ U₂ : Matrix n r 𝕜} {H₁ H₂ : Matrix r r 𝕜}
    (hU₁ : U₁.IsUnitaryCols) (hU₂ : U₂.IsUnitaryCols)
    (hH₁ : H₁.PosDef) (hH₂ : H₂.PosSemidef)
    (hB₁ : B₁ = U₁ * H₁) (hB₂ : B₂ = U₂ * H₂)
    (hσ₁ : 0 < B₁.minSingularValue) :
    ‖U₁ - U₂‖ ≤ (3 / B₁.minSingularValue) * ‖B₁ - B₂‖ := by
  refine (l2_opNorm_sub_le_of_polar hU₁ hU₂ hH₁ hH₂ hB₁ hB₂ hσ₁).trans ?_
  have hle : B₁.minSingularValue ≤ B₁.minSingularValue + B₂.minSingularValue :=
    le_add_of_nonneg_right B₂.minSingularValue_nonneg
  have hdiv : 2 / (B₁.minSingularValue + B₂.minSingularValue) ≤ 2 / B₁.minSingularValue :=
    div_le_div_of_nonneg_left zero_le_two hσ₁ hle
  have hcoeff :
      2 / (B₁.minSingularValue + B₂.minSingularValue) + 1 / B₁.minSingularValue ≤
        3 / B₁.minSingularValue := by
    linarith [show 2 / B₁.minSingularValue + 1 / B₁.minSingularValue = 3 / B₁.minSingularValue by
      ring]
  exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

/-- **Canonical thin polar factor perturbation bound**: for full-column-rank matrices
`B₁, B₂ : Matrix n r 𝕜` (`0 < B₁.minSingularValue` and `0 < B₂.minSingularValue`),
`‖B₁.thinPolarFactor - B₂.thinPolarFactor‖ ≤
  (2 / (B₁.minSingularValue + B₂.minSingularValue) + 1 / B₁.minSingularValue) * ‖B₁ - B₂‖`. -/
theorem l2_opNorm_thinPolarFactor_sub_le [DecidableEq r]
    {B₁ B₂ : Matrix n r 𝕜} (hσ₁ : 0 < B₁.minSingularValue) (hσ₂ : 0 < B₂.minSingularValue) :
    ‖B₁.thinPolarFactor - B₂.thinPolarFactor‖ ≤
      (2 / (B₁.minSingularValue + B₂.minSingularValue) + 1 / B₁.minSingularValue) *
        ‖B₁ - B₂‖ := by
  obtain ⟨hn, hinj₁⟩ := mulVec_injective_of_minSingularValue_pos hσ₁
  have : Nonempty r := hn
  obtain ⟨_, hinj₂⟩ := mulVec_injective_of_minSingularValue_pos hσ₂
  rw [B₁.thinPolarFactor_eq_polarFactor_of_mulVec_injective hinj₁,
    B₂.thinPolarFactor_eq_polarFactor_of_mulVec_injective hinj₂,
    minSingularValue_def B₁, minSingularValue_def B₂]
  exact PaperLib.Matrix.l2_opNorm_polarFactor_sub_le_of_singularValues hinj₁ hinj₂

/-- **Canonical `3 / σ_min(B₁)` thin polar perturbation bound**: for full-column-rank matrices
`B₁, B₂ : Matrix n r 𝕜` (`0 < B₁.minSingularValue` and `0 < B₂.minSingularValue`),
`‖B₁.thinPolarFactor - B₂.thinPolarFactor‖ ≤ (3 / B₁.minSingularValue) * ‖B₁ - B₂‖`. -/
theorem l2_opNorm_thinPolarFactor_sub_le_three_div [DecidableEq r]
    {B₁ B₂ : Matrix n r 𝕜} (hσ₁ : 0 < B₁.minSingularValue) (hσ₂ : 0 < B₂.minSingularValue) :
    ‖B₁.thinPolarFactor - B₂.thinPolarFactor‖ ≤ (3 / B₁.minSingularValue) * ‖B₁ - B₂‖ := by
  refine (l2_opNorm_thinPolarFactor_sub_le hσ₁ hσ₂).trans ?_
  have hle : B₁.minSingularValue ≤ B₁.minSingularValue + B₂.minSingularValue :=
    le_add_of_nonneg_right B₂.minSingularValue_nonneg
  have hdiv : 2 / (B₁.minSingularValue + B₂.minSingularValue) ≤ 2 / B₁.minSingularValue :=
    div_le_div_of_nonneg_left zero_le_two hσ₁ hle
  have hcoeff :
      2 / (B₁.minSingularValue + B₂.minSingularValue) + 1 / B₁.minSingularValue ≤
        3 / B₁.minSingularValue := by
    linarith [show 2 / B₁.minSingularValue + 1 / B₁.minSingularValue = 3 / B₁.minSingularValue by
      ring]
  exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

end LiPolarPerturbation

/-! ### 4. Two-Dimensional Attainment and Boundary Witnesses -/

section Witnesses

private lemma l2_opNorm_smul_one_fin_two (c : ℝ) :
    ‖c • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, ← Matrix.diagonal_one, l2_opNorm_diagonal]
  simp [Pi.norm_def, Finset.sup_const]

private lemma minSingularValue_one_fin_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).minSingularValue = 1 := by
  let k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
    ⟨1, by rw [finrank_euclideanSpace]; decide⟩
  have hk : (1 : Matrix (Fin 2) (Fin 2) ℝ).minSingularValue =
      ‖(1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
        ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.rightSingularBasis k)‖ := by
    rw [minSingularValue_def]
    simpa [k] using
      ((1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin.norm_apply_rightSingularBasis k).symm
  rw [hk, (isUnitaryCols_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsUnitaryCols).norm_toEuclideanLin,
    OrthonormalBasis.norm_eq_one]

/-- **Sharp equality witness for the square polar bound on `Fin 2 × Fin 2` over `ℝ`**:
taking `B₁ = 1` and `B₂ = -1` gives `‖U₁ - U₂‖ = (2 / (σ_min(B₁) + σ_min(B₂))) * ‖B₁ - B₂‖ = 2`. -/
theorem polarPerturbation_square_sharp_fin_two :
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B₂ : Matrix (Fin 2) (Fin 2) ℝ := -1
    B₁.thinPolarFactor = 1 ∧ B₂.thinPolarFactor = -1 ∧
      0 < B₁.minSingularValue ∧ 0 < B₂.minSingularValue ∧
      ‖B₁.thinPolarFactor - B₂.thinPolarFactor‖ =
        (2 / (B₁.minSingularValue + B₂.minSingularValue)) * ‖B₁ - B₂‖ := by
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ := -1
  have hU₁ : B₁.thinPolarFactor = 1 := thinPolarFactor_one
  have hU₂ : B₂.thinPolarFactor = -1 := by
    have heq : B₂ = (-1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 := by simp [B₂]
    have hunit : (-1 : Matrix (Fin 2) (Fin 2) ℝ).IsUnitaryCols := by
      rw [isUnitaryCols_iff]; simp
    exact (eq_thinPolarFactor_of_eq_mul hunit PosDef.one heq).symm
  have hσ₁ : B₁.minSingularValue = 1 := minSingularValue_one_fin_two
  have hσ₂ : B₂.minSingularValue = 1 := by
    rw [show B₂ = (-1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 by simp [B₂]]
    have hunit : (-1 : Matrix (Fin 2) (Fin 2) ℝ).IsUnitaryCols := by
      rw [isUnitaryCols_iff]; simp
    rw [hunit.minSingularValue_mul]; exact minSingularValue_one_fin_two
  have hnorm : ‖B₁ - B₂‖ = 2 := by
    rw [show B₁ - B₂ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by ext i j; simp [B₁, B₂]; ring,
      l2_opNorm_smul_one_fin_two]; norm_num
  refine ⟨hU₁, hU₂, by rw [hσ₁]; exact zero_lt_one, by rw [hσ₂]; exact zero_lt_one, ?_⟩
  rw [hU₁, hU₂, hnorm, hσ₁, hσ₂]; norm_num

/-- **Rectangular `2 × 1` perturbation witness**: for `s > 0`, `B₁ = [[s], [0]]` and
`B₂ = [[s], [s]]` are full-column-rank `2 × 1` matrices satisfying
`0 < B₁.minSingularValue = s`, `0 < B₂.minSingularValue`, and the strict Li bound
`‖B₁.thinPolarFactor - B₂.thinPolarFactor‖ ≤ (3 / B₁.minSingularValue) * ‖B₁ - B₂‖ = 3`
while `B₁.thinPolarFactor ≠ B₂.thinPolarFactor`. -/
private theorem polarPerturbation_rect_witness_fin_two {s : ℝ} (hs : 0 < s) :
    let B₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then s else 0
    let B₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ s
    0 < B₁.minSingularValue ∧ 0 < B₂.minSingularValue ∧
      B₁.thinPolarFactor ≠ B₂.thinPolarFactor ∧
      ‖B₁.thinPolarFactor - B₂.thinPolarFactor‖ ≤
        (2 / (B₁.minSingularValue + B₂.minSingularValue) + 1 / B₁.minSingularValue) *
          ‖B₁ - B₂‖ := by
  let B₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then s else 0
  let B₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ s
  have hinj₁ : Function.Injective B₁.toEuclideanLin := fun x y hxy ↦ WithLp.ofLp_injective 2 <| by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hxy
    simp only [B₁, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_one, of_apply,
      ↓reduceIte] at h0
    ext j; fin_cases j; exact mul_left_cancel₀ hs.ne' h0
  have hinj₂ : Function.Injective B₂.toEuclideanLin := fun x y hxy ↦ WithLp.ofLp_injective 2 <| by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hxy
    simp only [B₂, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_one, of_apply] at h0
    ext j; fin_cases j; exact mul_left_cancel₀ hs.ne' h0
  have hσ₁ : 0 < B₁.minSingularValue := B₁.minSingularValue_pos_iff.mpr ⟨⟨0⟩, hinj₁⟩
  have hσ₂ : 0 < B₂.minSingularValue := B₂.minSingularValue_pos_iff.mpr ⟨⟨0⟩, hinj₂⟩
  have hne : B₁.thinPolarFactor ≠ B₂.thinPolarFactor := by
    intro heq
    let U₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let U₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (Real.sqrt 2)⁻¹
    let H₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ s
    let H₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ Real.sqrt 2 * s
    have hU₁_orth : U₁.IsUnitaryCols := by
      rw [isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j; simp [U₁, Matrix.mul_apply]
    have hU₂_orth : U₂.IsUnitaryCols := by
      rw [isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j
      simp [U₂, Matrix.mul_apply, ← sq]
    have hH₁_herm : H₁.IsHermitian := by
      rw [IsHermitian]; ext i j; fin_cases i; fin_cases j; rfl
    have hH₂_herm : H₂.IsHermitian := by
      rw [IsHermitian]; ext i j; fin_cases i; fin_cases j; rfl
    have hH₁_pd : H₁.PosDef := PosDef.of_dotProduct_mulVec_pos hH₁_herm fun x hx ↦ by
      have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
      simp only [H₁, dotProduct, mulVec, Fin.sum_univ_one, of_apply, star_trivial]
      nlinarith [sq_pos_of_ne_zero hx0]
    have hH₂_pd : H₂.PosDef := PosDef.of_dotProduct_mulVec_pos hH₂_herm fun x hx ↦ by
      have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
      have hx2 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
      have hs2 : 0 < Real.sqrt 2 * s := mul_pos (Real.sqrt_pos.mpr zero_lt_two) hs
      simp only [H₂, dotProduct, mulVec, Fin.sum_univ_one, of_apply, star_trivial]
      nlinarith
    have hB₁_eq : B₁ = U₁ * H₁ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B₁, U₁, H₁, Matrix.mul_apply]
    have hB₂_eq : B₂ = U₂ * H₂ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B₂, U₂, H₂, Matrix.mul_apply]
    rw [← eq_thinPolarFactor_of_eq_mul hU₁_orth hH₁_pd hB₁_eq,
      ← eq_thinPolarFactor_of_eq_mul hU₂_orth hH₂_pd hB₂_eq] at heq
    have h10 : (0 : ℝ) = Real.sqrt 2 := by
      simpa [U₁, U₂] using congrFun (congrFun heq 1) 0
    exact (Real.sqrt_pos.mpr zero_lt_two).ne h10
  exact ⟨hσ₁, hσ₂, hne, l2_opNorm_thinPolarFactor_sub_le hσ₁ hσ₂⟩

/-- **Boundary non-existence witness**: the zero matrix `0 : Matrix (Fin 2) (Fin 1) ℝ` admits no
thin polar factorization `0 = U * H` with `U.IsUnitaryCols`, showing full-column-rank regularity
cannot be omitted. -/
theorem not_exists_thinPolar_zero_fin_two :
    ¬ ∃ (U : Matrix (Fin 2) (Fin 1) ℝ) (H : Matrix (Fin 1) (Fin 1) ℝ),
      U.IsUnitaryCols ∧ H.PosDef ∧ (0 : Matrix (Fin 2) (Fin 1) ℝ) = U * H := by
  rintro ⟨U, H, hU, hH, h0⟩
  have hHU : H = 0 := by
    calc H = (Uᴴ * U) * H := by rw [isUnitaryCols_iff.mp hU, Matrix.one_mul]
      _ = Uᴴ * (U * H) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [← h0, Matrix.mul_zero]
  have hdiag : (0 : ℝ) < H 0 0 := hH.diag_pos
  rw [hHU] at hdiag
  exact lt_irrefl (0 : ℝ) hdiag

end Witnesses

end Matrix
