/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
public import PaperLib.Analysis.Matrix.UnitaryStiefel
public import TauCeti.Analysis.InnerProductSpace.Projection.FrobeniusSine

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Procrustes
import TauCeti.Analysis.InnerProductSpace.Sylvester.Basic
import TauCeti.Analysis.InnerProductSpace.Sylvester.Integral
import TauCeti.Analysis.InnerProductSpace.Sylvester.Pairwise
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Frobenius and Operator-Norm Polar Perturbation and Procrustes Stiefel Alignment

For finite matrices over an `RCLike` scalar field `𝕜 ∈ {ℝ, ℂ}`, this module develops Frobenius
unitary invariance, positive-semidefinite Sylvester coercivity, Ren-Cang Li's (1995) unitary and
rectangular polar factor perturbation bounds in both the Frobenius norm and the `ℓ²` operator norm
(including specializations to `PaperLib.Matrix.polarFactor`), and Procrustes alignment of
orthonormal subspace frames:

1. **Unitary Frobenius invariance, Sylvester PSD coercivity, and Li's (1995) unitary & rectangular
   Frobenius polar bounds**: unitary invariance of `Matrix.matrixFrobNorm`; the
   positive-semidefinite Sylvester lower bound `(λ_min(Λ₁) + λ_min(Λ₂)) ‖X‖_F ≤ ‖Λ₁ X + X Λ₂‖_F`;
   Li's factor-`2` inequality `(σ_min(A) + σ_min(B)) ‖U - V‖_F ≤ 2 ‖A - B‖_F` for square and
   rectangular polar decompositions `A = W₁ Λ₁`, `B = W₂ Λ₂` (`Wᵢ.IsUnitaryCols`), and its
   right-unitary and `PaperLib.Matrix.polarFactor` counterparts.
2. **Canonical `ℓ²` operator-norm Sylvester and Li bounds**: quadratic coercivity
   `a ‖v‖^2 ≤ Re ⟪H v, v⟫`, the inner unitary-defect bound `‖U₂ᴴ U₁ - 1‖₂ ≤ 2/(a + b) ‖B₁ - B₂‖₂`,
   square and rectangular `ℓ²` perturbation bounds, and `PaperLib.Matrix.polarFactor` corollaries.
3. **Matrix Procrustes alignment**: optimal unitary Procrustes alignment of isometric frames
   `P, P_star : Matrix m (Fin k) 𝕜` (`IsUnitaryCols`) attaining
   `‖P - P_star * Qᴴ‖_F² = 2 ∑ i, (1 - cos θᵢ)` and two-sided `Submodule.sinThetaFrobenius`
   bounds.
4. **Concrete `Fin 2` `ℂ` sharpness witness**:
   exact attainment of `2` in Li's Frobenius polar perturbation bound on `diag(1, Complex.I)`.

## Main declarations

- `Matrix.matrixFrobNorm_unitary_mul`, `Matrix.matrixFrobNorm_mul_unitary`,
  `Matrix.matrixFrobNorm_unitary_mul_mul_unitary`, `Matrix.matrixFrobNorm_unitary_conj`,
  `Matrix.IsHermitian.eigenvalues₀_last_le_eigenvalues`,
  `Matrix.PosSemidef.eigenvalues₀_last_add_mul_matrixFrobNorm_le_rect`,
  `Matrix.PosSemidef.eigenvalues₀_last_add_mul_matrixFrobNorm_le`,
  `Matrix.mul_matrixFrobNorm_unitary_sub_le_two_mul_matrixFrobNorm_sub`,
  `Matrix.matrixFrobNorm_unitary_sub_le_two_div_mul_matrixFrobNorm_sub`,
  `Matrix.mul_matrixFrobNorm_unitary_sub_le_two_mul_matrixFrobNorm_sub_right`,
  `Matrix.mul_matrixFrobNorm_sub_le_two_mul_matrixFrobNorm_sub_of_polar_eigenvalues`,
  `Matrix.matrixFrobNorm_sub_le_two_div_mul_matrixFrobNorm_sub_of_polar_eigenvalues`,
  `Matrix.mul_matrixFrobNorm_sub_le_two_mul_matrixFrobNorm_sub_of_polar`,
  `PaperLib.Matrix.isUnitaryCols_polarFactor_of_mulVec_injective`,
  `PaperLib.Matrix.mul_matrixFrobNorm_polarFactor_sub_le_two_mul_matrixFrobNorm_sub`,
  `PaperLib.Matrix.matrixFrobNorm_polarFactor_sub_le_two_div`.
- `Matrix.PosSemidef.mul_norm_sq_le_re_inner_of_eigenvalues`,
  `Matrix.l2_opNorm_conjTranspose_mul_sub_one_le_of_polar_eigenvalues`,
  `Matrix.l2_opNorm_sub_le_of_square_polar_eigenvalues`,
  `Matrix.l2_opNorm_sub_le_of_polar_eigenvalues`,
  `PaperLib.Matrix.l2_opNorm_polarFactor_sub_le_of_eigenvalues`,
  `PaperLib.Matrix.l2_opNorm_polarFactor_sub_le_of_singularValues`,
  `PaperLib.Matrix.l2_opNorm_polarFactor_sub_le_of_isUnit`.
- `Matrix.exists_unitaryGroup_matrixFrobNorm_sub_mul_conjTranspose_sq_eq`,
  `Matrix.exists_unitaryGroup_matrixFrobNorm_sub_sq_le_two_mul_sinThetaFrobenius_sq`,
  `Matrix.exists_unitaryGroup_matrixFrobNorm_sub_le_sqrt_two_mul_sinThetaFrobenius`,
  `Matrix.sinThetaFrobenius_sq_le_matrixFrobNorm_sub_mul_conjTranspose_sq`.
- `Matrix.li_unitary_polar_perturbation_sharp_fin_two_complex`.

## References

* Ren-Cang Li, *Approximations of extremal eigenspace and orthonormal polar factor*,
  arXiv:2601.04479 (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator InnerProductSpace Matrix MatrixOrder ComplexOrder

namespace Matrix

/-! ### 1. Sylvester PSD Lower Bound & Li's (1995) Unitary Polar Factor Perturbation Bound -/

section UnitaryFrobAndPolar

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Left multiplication by a unitary matrix preserves `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_unitary_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (U : Matrix.unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    ((U : Matrix m m 𝕜) * A).matrixFrobNorm = A.matrixFrobNorm := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_eq_frobenius_norm]
  exact frobenius_norm_unitary_mul U A

/-- Right multiplication by a unitary matrix preserves `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_mul_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (V : Matrix.unitaryGroup n 𝕜) :
    (A * (V : Matrix n n 𝕜)).matrixFrobNorm = A.matrixFrobNorm := by
  open scoped Matrix.Norms.Frobenius in
  rw [matrixFrobNorm_eq_frobenius_norm, matrixFrobNorm_eq_frobenius_norm]
  exact frobenius_norm_mul_unitary A V

/-- Two-sided unitary multiplication preserves `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_unitary_mul_mul_unitary {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (U : Matrix.unitaryGroup m 𝕜) (A : Matrix m n 𝕜)
    (V : Matrix.unitaryGroup n 𝕜) :
    ((U : Matrix m m 𝕜) * A * (V : Matrix n n 𝕜)).matrixFrobNorm = A.matrixFrobNorm := by
  rw [matrixFrobNorm_mul_unitary, matrixFrobNorm_unitary_mul]

/-- Unitary conjugation `U * A * Uᴴ` preserves `Matrix.matrixFrobNorm`. -/
theorem matrixFrobNorm_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n 𝕜) (A : Matrix n n 𝕜) :
    ((U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)ᴴ).matrixFrobNorm = A.matrixFrobNorm := by
  have hstar : (U : Matrix n n 𝕜)ᴴ = ((star U : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) := rfl
  rw [hstar, matrixFrobNorm_mul_unitary, matrixFrobNorm_unitary_mul]

/-- The smallest sorted eigenvalue `λ_{|n|-1}(H)` is at most `hH.eigenvalues i` for every
index `i : n`. -/
theorem IsHermitian.eigenvalues₀_last_le_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {H : Matrix n n 𝕜} (hH : H.IsHermitian) (i : n) :
    hH.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      hH.eigenvalues i := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  rw [← e.apply_symm_apply i, hH.eigenvalues_apply_equivOfCardEq]
  exact hH.eigenvalues₀_antitone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (e.symm i).isLt))

private lemma IsHermitian.star_eigenvectorUnitary_mul {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n 𝕜} (hH : H.IsHermitian) :
    ((star hH.eigenvectorUnitary : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) * H =
      diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
        ((star hH.eigenvectorUnitary : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) := by
  let U := hH.eigenvectorUnitary
  let Us : Matrix n n 𝕜 := (star U : Matrix.unitaryGroup n 𝕜)
  have hspec : H = (U : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Us := by
    simpa only [U, Us, Unitary.conjStarAlgAut_apply, Unitary.coe_star] using hH.spectral_theorem
  have hmul : Us * (U : Matrix n n 𝕜) = 1 := Unitary.star_mul_self_of_mem U.property
  calc Us * H = (Us * (U : Matrix n n 𝕜)) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Us := by
        conv_lhs => rw [hspec]
        simp only [Matrix.mul_assoc]
    _ = diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Us := by rw [hmul, Matrix.one_mul]

private lemma IsHermitian.mul_eigenvectorUnitary {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n 𝕜} (hH : H.IsHermitian) :
    H * (hH.eigenvectorUnitary : Matrix n n 𝕜) =
      (hH.eigenvectorUnitary : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
  let U := hH.eigenvectorUnitary
  let Us : Matrix n n 𝕜 := (star U : Matrix.unitaryGroup n 𝕜)
  have hspec : H = (U : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Us := by
    simpa only [U, Us, Unitary.conjStarAlgAut_apply, Unitary.coe_star] using hH.spectral_theorem
  have hmul : Us * (U : Matrix n n 𝕜) = 1 := Unitary.star_mul_self_of_mem U.property
  calc H * (U : Matrix n n 𝕜)
      = (U : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
          (Us * (U : Matrix n n 𝕜)) := by
        conv_lhs => rw [hspec]
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
        rw [hmul, Matrix.mul_one]

/-- **Rectangular Sylvester Frobenius lower bound for positive-semidefinite coefficients.**
For positive-semidefinite `Λ₁ : Matrix m m 𝕜` and `Λ₂ : Matrix n n 𝕜` on nonempty finite index
types and any rectangular `X : Matrix m n 𝕜`,
`(λ_min(Λ₁) + λ_min(Λ₂)) * X.matrixFrobNorm ≤ (Λ₁ * X + X * Λ₂).matrixFrobNorm`. -/
theorem PosSemidef.eigenvalues₀_last_add_mul_matrixFrobNorm_le_rect
    {m n : Type*} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype n] [DecidableEq n] [Nonempty n]
    {Λ₁ : Matrix m m 𝕜} {Λ₂ : Matrix n n 𝕜} (hΛ₁ : Λ₁.PosSemidef) (hΛ₂ : Λ₂.PosSemidef)
    (X : Matrix m n 𝕜) :
    (hΛ₁.isHermitian.eigenvalues₀
          ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ +
        hΛ₂.isHermitian.eigenvalues₀
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) *
      X.matrixFrobNorm ≤ (Λ₁ * X + X * Λ₂).matrixFrobNorm := by
  let U₁ := hΛ₁.isHermitian.eigenvectorUnitary
  let U₂ := hΛ₂.isHermitian.eigenvectorUnitary
  let d₁ := hΛ₁.isHermitian.eigenvalues
  let d₂ := hΛ₂.isHermitian.eigenvalues
  let Q₁s : Matrix m m 𝕜 := (star U₁ : Matrix.unitaryGroup m 𝕜)
  let Q₂ : Matrix n n 𝕜 := U₂
  let Y : Matrix m n 𝕜 := Q₁s * X * Q₂
  let D : Matrix m n 𝕜 := diagonal (RCLike.ofReal ∘ d₁) * Y + Y * diagonal (RCLike.ofReal ∘ d₂)
  let μ₁ :=
    hΛ₁.isHermitian.eigenvalues₀ ⟨Fintype.card m - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let μ₂ :=
    hΛ₂.isHermitian.eigenvalues₀ ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hμ : 0 ≤ μ₁ + μ₂ := add_nonneg (hΛ₁.eigenvalues₀_nonneg _) (hΛ₂.eigenvalues₀_nonneg _)
  have hconj : Q₁s * (Λ₁ * X + X * Λ₂) * Q₂ = D := by
    have h1 := hΛ₁.isHermitian.star_eigenvectorUnitary_mul
    have h2 := hΛ₂.isHermitian.mul_eigenvectorUnitary
    simp only [Y, D, Matrix.mul_add, Matrix.add_mul]
    congr 1
    · dsimp only [Q₁s, d₁, U₁]
      rw [← Matrix.mul_assoc _ Λ₁ X, h1]; simp only [Matrix.mul_assoc]
    · dsimp only [Q₂, d₂, U₂]
      rw [Matrix.mul_assoc, Matrix.mul_assoc X Λ₂ _, h2]; simp only [Matrix.mul_assoc]
  rw [(matrixFrobNorm_unitary_mul_mul_unitary (star U₁) X U₂).symm,
    (matrixFrobNorm_unitary_mul_mul_unitary (star U₁) (Λ₁ * X + X * Λ₂) U₂).symm, hconj]
  refine (sq_le_sq₀ (mul_nonneg hμ (matrixFrobNorm_nonneg Y)) (matrixFrobNorm_nonneg D)).mp ?_
  rw [mul_pow, matrixFrobNorm_sq, matrixFrobNorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hentry : D i j = ((d₁ i + d₂ j : ℝ) : 𝕜) * Y i j := by
    simp only [D, Matrix.add_apply, diagonal_mul, mul_diagonal, Function.comp_apply,
      RCLike.ofReal_add]
    ring
  have hd_le : μ₁ + μ₂ ≤ d₁ i + d₂ j :=
    add_le_add (hΛ₁.isHermitian.eigenvalues₀_last_le_eigenvalues i)
      (hΛ₂.isHermitian.eigenvalues₀_last_le_eigenvalues j)
  rw [hentry, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hμ.trans hd_le), mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ hd_le 2) (sq_nonneg _)

/-- **Sylvester Frobenius lower bound for positive-semidefinite matrices.**
For positive-semidefinite `Λ₁, Λ₂ : Matrix n n 𝕜` on a nonempty finite index type `n` and any
`X : Matrix n n 𝕜`,
`(λ_{n-1}(Λ₁) + λ_{n-1}(Λ₂)) * X.matrixFrobNorm ≤ (Λ₁ * X + X * Λ₂).matrixFrobNorm`. -/
theorem PosSemidef.eigenvalues₀_last_add_mul_matrixFrobNorm_le
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {Λ₁ Λ₂ : Matrix n n 𝕜} (hΛ₁ : Λ₁.PosSemidef) (hΛ₂ : Λ₂.PosSemidef) (X : Matrix n n 𝕜) :
    (hΛ₁.isHermitian.eigenvalues₀
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ +
        hΛ₂.isHermitian.eigenvalues₀
          ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) *
      X.matrixFrobNorm ≤ (Λ₁ * X + X * Λ₂).matrixFrobNorm :=
  hΛ₁.eigenvalues₀_last_add_mul_matrixFrobNorm_le_rect hΛ₂ X

/-- **Unitary polar factor perturbation bound (multiplicative Frobenius form).**
If `A = U * Λ₁` and `B = V * Λ₂` are left-unitary polar decompositions over `[RCLike 𝕜]` on a
nonempty finite index type `n`, with `U, V : Matrix.unitaryGroup n 𝕜` and positive-semidefinite
`Λ₁, Λ₂ : Matrix n n 𝕜`, then
`(σ_min(A) + σ_min(B)) * (U - V).matrixFrobNorm ≤ 2 * (A - B).matrixFrobNorm`. -/
theorem mul_matrixFrobNorm_unitary_sub_le_two_mul_matrixFrobNorm_sub
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B Λ₁ Λ₂ : Matrix n n 𝕜} {U V : Matrix.unitaryGroup n 𝕜}
    (hΛ₁ : Λ₁.PosSemidef) (hΛ₂ : Λ₂.PosSemidef)
    (hA : A = (U : Matrix n n 𝕜) * Λ₁) (hB : B = (V : Matrix n n 𝕜) * Λ₂) :
    ((toEuclideanLin A).singularValues (Fintype.card n - 1) +
        (toEuclideanLin B).singularValues (Fintype.card n - 1)) *
      ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)).matrixFrobNorm ≤
    2 * (A - B).matrixFrobNorm := by
  let lastIdx : Fin (Fintype.card n) :=
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let Q_u : Matrix.unitaryGroup n 𝕜 := star U * V
  let Q : Matrix n n 𝕜 := Q_u
  let E : Matrix n n 𝕜 := ((star U : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) * (A - B)
  have hQ_def : Q = (U : Matrix n n 𝕜)ᴴ * (V : Matrix n n 𝕜) := rfl
  have hUU : (U : Matrix n n 𝕜)ᴴ * (U : Matrix n n 𝕜) = 1 := mem_unitaryGroup_iff'.mp U.property
  have hQQ : Qᴴ * Q = 1 := mem_unitaryGroup_iff'.mp Q_u.property
  have hE_eq : E = Λ₁ - Q * Λ₂ := by
    change (U : Matrix n n 𝕜)ᴴ * (A - B) = Λ₁ - Q * Λ₂
    rw [hA, hB, Matrix.mul_sub, ← Matrix.mul_assoc, hUU, Matrix.one_mul, ← Matrix.mul_assoc, hQ_def]
  have hSyl : E - Eᴴ * Q = Λ₁ * (1 - Q) + (1 - Q) * Λ₂ := by
    have hEh : Eᴴ = Λ₁ - Λ₂ * Qᴴ := by
      rw [hE_eq, conjTranspose_sub, conjTranspose_mul, hΛ₁.isHermitian.eq, hΛ₂.isHermitian.eq]
    rw [hEh, hE_eq, Matrix.sub_mul, Matrix.mul_assoc Λ₂, hQQ, Matrix.mul_one, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hUV_norm : ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)).matrixFrobNorm =
      (1 - Q).matrixFrobNorm := by
    have hmul : ((star U : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) *
        ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)) = 1 - Q := by
      change (U : Matrix n n 𝕜)ᴴ * ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)) = 1 - Q
      rw [Matrix.mul_sub, hUU, hQ_def]
    rw [← matrixFrobNorm_unitary_mul (star U) ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)), hmul]
  have hE_norm : E.matrixFrobNorm = (A - B).matrixFrobNorm :=
    matrixFrobNorm_unitary_mul (star U) (A - B)
  have hEhQ_norm : (Eᴴ * Q).matrixFrobNorm = (A - B).matrixFrobNorm := by
    rw [matrixFrobNorm_mul_unitary Eᴴ Q_u, matrixFrobNorm_conjTranspose, hE_norm]
  have hσA : (toEuclideanLin A).singularValues (Fintype.card n - 1) =
      hΛ₁.isHermitian.eigenvalues₀ lastIdx := by
    rw [hA, singularValues_toEuclideanLin_unitary_mul]
    exact singularValues_toEuclideanLin_of_posSemidef hΛ₁ lastIdx
  have hσB : (toEuclideanLin B).singularValues (Fintype.card n - 1) =
      hΛ₂.isHermitian.eigenvalues₀ lastIdx := by
    rw [hB, singularValues_toEuclideanLin_unitary_mul]
    exact singularValues_toEuclideanLin_of_posSemidef hΛ₂ lastIdx
  calc ((toEuclideanLin A).singularValues (Fintype.card n - 1) +
          (toEuclideanLin B).singularValues (Fintype.card n - 1)) *
        ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)).matrixFrobNorm
      = (hΛ₁.isHermitian.eigenvalues₀ lastIdx + hΛ₂.isHermitian.eigenvalues₀ lastIdx) *
          (1 - Q).matrixFrobNorm := by rw [hσA, hσB, hUV_norm]
    _ ≤ (Λ₁ * (1 - Q) + (1 - Q) * Λ₂).matrixFrobNorm :=
          hΛ₁.eigenvalues₀_last_add_mul_matrixFrobNorm_le hΛ₂ (1 - Q)
    _ = (E - Eᴴ * Q).matrixFrobNorm := by rw [hSyl]
    _ ≤ E.matrixFrobNorm + (-(Eᴴ * Q)).matrixFrobNorm := by
          rw [sub_eq_add_neg]; exact matrixFrobNorm_add_le E (-(Eᴴ * Q))
    _ = 2 * (A - B).matrixFrobNorm := by rw [matrixFrobNorm_neg, hE_norm, hEhQ_norm]; ring

/-- **Unitary polar factor perturbation bound (divided Frobenius form).**
When `0 < σ_min(A) + σ_min(B)` in polar decompositions `A = U * Λ₁` and `B = V * Λ₂` with
`Λ₁, Λ₂` positive semidefinite,
`(U - V).matrixFrobNorm ≤ (2 / (σ_min(A) + σ_min(B))) * (A - B).matrixFrobNorm`. -/
theorem matrixFrobNorm_unitary_sub_le_two_div_mul_matrixFrobNorm_sub
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B Λ₁ Λ₂ : Matrix n n 𝕜} {U V : Matrix.unitaryGroup n 𝕜}
    (hΛ₁ : Λ₁.PosSemidef) (hΛ₂ : Λ₂.PosSemidef)
    (hA : A = (U : Matrix n n 𝕜) * Λ₁) (hB : B = (V : Matrix n n 𝕜) * Λ₂)
    (hpos : 0 < (toEuclideanLin A).singularValues (Fintype.card n - 1) +
      (toEuclideanLin B).singularValues (Fintype.card n - 1)) :
    ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)).matrixFrobNorm ≤
      2 / ((toEuclideanLin A).singularValues (Fintype.card n - 1) +
          (toEuclideanLin B).singularValues (Fintype.card n - 1)) *
        (A - B).matrixFrobNorm := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm ((U : Matrix n n 𝕜) - V).matrixFrobNorm]
  exact mul_matrixFrobNorm_unitary_sub_le_two_mul_matrixFrobNorm_sub hΛ₁ hΛ₂ hA hB

/-- **Right-unitary polar factor perturbation bound.**
If `A = Λ₁ * U` and `B = Λ₂ * V` with `U, V : Matrix.unitaryGroup n 𝕜` and positive-semidefinite
`Λ₁, Λ₂ : Matrix n n 𝕜`, then
`(σ_min(A) + σ_min(B)) * (U - V).matrixFrobNorm ≤ 2 * (A - B).matrixFrobNorm`. -/
theorem mul_matrixFrobNorm_unitary_sub_le_two_mul_matrixFrobNorm_sub_right
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B Λ₁ Λ₂ : Matrix n n 𝕜} {U V : Matrix.unitaryGroup n 𝕜}
    (hΛ₁ : Λ₁.PosSemidef) (hΛ₂ : Λ₂.PosSemidef)
    (hA : A = Λ₁ * (U : Matrix n n 𝕜)) (hB : B = Λ₂ * (V : Matrix n n 𝕜)) :
    ((toEuclideanLin A).singularValues (Fintype.card n - 1) +
        (toEuclideanLin B).singularValues (Fintype.card n - 1)) *
      ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)).matrixFrobNorm ≤
    2 * (A - B).matrixFrobNorm := by
  have hAh : Aᴴ = ((star U : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) * Λ₁ := by
    rw [hA, conjTranspose_mul, hΛ₁.isHermitian.eq]; rfl
  have hBh : Bᴴ = ((star V : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) * Λ₂ := by
    rw [hB, conjTranspose_mul, hΛ₂.isHermitian.eq]; rfl
  have hmain := mul_matrixFrobNorm_unitary_sub_le_two_mul_matrixFrobNorm_sub hΛ₁ hΛ₂ hAh hBh
  have hσ (M : Matrix n n 𝕜) :
      (toEuclideanLin Mᴴ).singularValues = (toEuclideanLin M).singularValues := by
    rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  have hUV : (((star U : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) -
      ((star V : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)).matrixFrobNorm =
      ((U : Matrix n n 𝕜) - (V : Matrix n n 𝕜)).matrixFrobNorm := by
    change ((U : Matrix n n 𝕜)ᴴ - (V : Matrix n n 𝕜)ᴴ).matrixFrobNorm = _
    rw [← conjTranspose_sub, matrixFrobNorm_conjTranspose]
  have hAB : (Aᴴ - Bᴴ).matrixFrobNorm = (A - B).matrixFrobNorm := by
    rw [← conjTranspose_sub, matrixFrobNorm_conjTranspose]
  rwa [hσ A, hσ B, hUV, hAB] at hmain

end UnitaryFrobAndPolar

/-! ### 1b. Rectangular Frobenius Polar Perturbation Bounds and `polarFactor` Corollaries -/

section RectFrobAndPolar

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma isUnitaryCols_matrixFrobNorm_split
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {U : Matrix m n 𝕜} (hU : U.IsUnitaryCols) (X : Matrix m n 𝕜) :
    X.matrixFrobNorm ^ 2 =
      (Uᴴ * X).matrixFrobNorm ^ 2 + (((1 - U * Uᴴ) * X)).matrixFrobNorm ^ 2 := by
  rw [add_comm, ← matrixFrobNorm_sub_mul_conjTranspose_mul_eq U X]
  exact (hU.matrixFrobNorm_sub_mul_conjTranspose_mul_sq_add X).symm

private lemma matrixFrobNorm_sq_mul_diagonal_ge
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n 𝕜) {s : n → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hs : ∀ j, c ≤ s j) :
    c ^ 2 * M.matrixFrobNorm ^ 2 ≤
      (-(M * diagonal (RCLike.ofReal ∘ s)) : Matrix m n 𝕜).matrixFrobNorm ^ 2 := by
  rw [matrixFrobNorm_neg, matrixFrobNorm_sq, matrixFrobNorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_diagonal, Function.comp_apply, mul_comm (M i j), norm_mul, RCLike.norm_ofReal,
    abs_of_nonneg (hc0.trans (hs j)), mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc0 (hs j) 2) (sq_nonneg _)

/-- **Rectangular Frobenius polar factor perturbation bound (multiplicative form).**
For rectangular matrices `A = W₁ * Λ₁` and `B = W₂ * Λ₂` in `Matrix m n 𝕜` with
`W₁.IsUnitaryCols`, `W₂.IsUnitaryCols`, `Λ₁.PosSemidef`, `Λ₂.PosSemidef`, and eigenvalue lower
bounds `0 ≤ a ≤ λᵢ(Λ₁)` and `0 ≤ b ≤ λⱼ(Λ₂)`,
`(a + b) * (W₁ - W₂).matrixFrobNorm ≤ 2 * (A - B).matrixFrobNorm`.
Unlike square-matrix unitary bounds, this applies to rectangular tall matrices and remains valid
when one factor is singular (e.g., `a = 0 < b`). -/
theorem mul_matrixFrobNorm_sub_le_two_mul_matrixFrobNorm_sub_of_polar_eigenvalues
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A B W₁ W₂ : Matrix m n 𝕜} {Λ₁ Λ₂ : Matrix n n 𝕜}
    (hW₁ : W₁.IsUnitaryCols) (hW₂ : W₂.IsUnitaryCols)
    (hΛ₁ : Λ₁.PosSemidef) (hΛ₂ : Λ₂.PosSemidef)
    (hA : A = W₁ * Λ₁) (hB : B = W₂ * Λ₂)
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : ∀ i, a ≤ hΛ₁.isHermitian.eigenvalues i)
    (hb : ∀ j, b ≤ hΛ₂.isHermitian.eigenvalues j) :
    (a + b) * (W₁ - W₂).matrixFrobNorm ≤ 2 * (A - B).matrixFrobNorm := by
  classical
  let V₁ : Matrix.unitaryGroup n 𝕜 := hΛ₁.isHermitian.eigenvectorUnitary
  let V₂ : Matrix.unitaryGroup n 𝕜 := hΛ₂.isHermitian.eigenvectorUnitary
  let V₁m : Matrix n n 𝕜 := V₁
  let V₂m : Matrix n n 𝕜 := V₂
  let V₁s : Matrix n n 𝕜 := (star V₁ : Matrix.unitaryGroup n 𝕜)
  let V₂s : Matrix n n 𝕜 := (star V₂ : Matrix.unitaryGroup n 𝕜)
  let σ : n → ℝ := hΛ₁.isHermitian.eigenvalues
  let τ : n → ℝ := hΛ₂.isHermitian.eigenvalues
  let U₁ : Matrix m n 𝕜 := W₁ * V₁m
  let U₂ : Matrix m n 𝕜 := W₂ * V₂m
  have hU₁ : U₁.IsUnitaryCols := hW₁.mul (IsUnitaryCols.of_mem_unitaryGroup V₁.property)
  have hU₂ : U₂.IsUnitaryCols := hW₂.mul (IsUnitaryCols.of_mem_unitaryGroup V₂.property)
  have hV₁sV₁ : V₁s * V₁m = 1 := Unitary.star_mul_self_of_mem V₁.property
  have hV₁V₁s : V₁m * V₁s = 1 := Unitary.mul_star_self_of_mem V₁.property
  have hV₂sV₂ : V₂s * V₂m = 1 := Unitary.star_mul_self_of_mem V₂.property
  have hV₂V₂s : V₂m * V₂s = 1 := Unitary.mul_star_self_of_mem V₂.property
  have hW₁_eq : W₁ = U₁ * V₁s := by simp only [U₁, Matrix.mul_assoc, hV₁V₁s, Matrix.mul_one]
  have hW₂_eq : W₂ = U₂ * V₂s := by simp only [U₂, Matrix.mul_assoc, hV₂V₂s, Matrix.mul_one]
  have hA_eq : A = U₁ * diagonal (RCLike.ofReal ∘ σ) * V₁s := by
    have hspec : Λ₁ = V₁m * diagonal (RCLike.ofReal ∘ σ) * V₁s := by
      simpa only [V₁m, V₁s, σ, Unitary.conjStarAlgAut_apply, Unitary.coe_star] using
        hΛ₁.isHermitian.spectral_theorem
    rw [hA, hspec]
    simp only [U₁, Matrix.mul_assoc]
  have hB_eq : B = U₂ * diagonal (RCLike.ofReal ∘ τ) * V₂s := by
    have hspec : Λ₂ = V₂m * diagonal (RCLike.ofReal ∘ τ) * V₂s := by
      simpa only [V₂m, V₂s, τ, Unitary.conjStarAlgAut_apply, Unitary.coe_star] using
        hΛ₂.isHermitian.spectral_theorem
    rw [hB, hspec]
    simp only [U₂, Matrix.mul_assoc]
  let C : Matrix n n 𝕜 := U₁ᴴ * U₂
  let D : Matrix n n 𝕜 := V₁s * V₂m
  let Q₁ : Matrix m m 𝕜 := 1 - U₁ * U₁ᴴ
  let Q₂ : Matrix m m 𝕜 := 1 - U₂ * U₂ᴴ
  have hU₁U₁ : U₁ᴴ * U₁ = 1 := isUnitaryCols_iff.mp hU₁
  have hU₂U₂ : U₂ᴴ * U₂ = 1 := isUnitaryCols_iff.mp hU₂
  have hQ₁U₁ : Q₁ * U₁ = 0 := by
    simp only [Q₁, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU₁U₁, Matrix.mul_one,
      sub_self]
  have hQ₂U₂ : Q₂ * U₂ = 0 := by
    simp only [Q₂, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU₂U₂, Matrix.mul_one,
      sub_self]
  have hW_split :
      (W₁ - W₂).matrixFrobNorm ^ 2 = (D - C).matrixFrobNorm ^ 2 + (Q₁ * U₂).matrixFrobNorm ^ 2 := by
    rw [← matrixFrobNorm_mul_unitary (W₁ - W₂) V₂, isUnitaryCols_matrixFrobNorm_split hU₁]
    rw [show U₁ᴴ * ((W₁ - W₂) * V₂m) = D - C by
        rw [hW₁_eq, hW₂_eq]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U₁ᴴ U₁, hU₁U₁, Matrix.one_mul, hV₂sV₂, Matrix.mul_one],
      show Q₁ * ((W₁ - W₂) * V₂m) = -(Q₁ * U₂) by
        rw [hW₁_eq, hW₂_eq]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q₁ U₁, hQ₁U₁, Matrix.zero_mul, zero_sub, hV₂sV₂, Matrix.mul_one],
      matrixFrobNorm_neg]
  have hS_eq : (Q₁ * U₂).matrixFrobNorm ^ 2 = (Q₂ * U₁).matrixFrobNorm ^ 2 := by
    have h1 := isUnitaryCols_matrixFrobNorm_split hU₁ U₂
    have h2 := isUnitaryCols_matrixFrobNorm_split hU₂ U₁
    rw [hU₁.matrixFrobNorm_eq_sqrt_card, Real.sq_sqrt (Nat.cast_nonneg _)] at h2
    rw [hU₂.matrixFrobNorm_eq_sqrt_card, Real.sq_sqrt (Nat.cast_nonneg _)] at h1
    have hC : (U₂ᴴ * U₁).matrixFrobNorm = C.matrixFrobNorm := by
      rw [← matrixFrobNorm_conjTranspose C]
      simp [C, conjTranspose_mul]
    rw [hC] at h2
    change (Fintype.card n : ℝ) = C.matrixFrobNorm ^ 2 + (Q₁ * U₂).matrixFrobNorm ^ 2 at h1
    change (Fintype.card n : ℝ) = C.matrixFrobNorm ^ 2 + (Q₂ * U₁).matrixFrobNorm ^ 2 at h2
    linarith
  let A₁ : Matrix n n 𝕜 := U₁ᴴ * (A - B) * V₂m
  let A₂ : Matrix n n 𝕜 := U₂ᴴ * (B - A) * V₁m
  let B₁ : Matrix m n 𝕜 := Q₁ * (A - B) * V₂m
  let B₂ : Matrix m n 𝕜 := Q₂ * (B - A) * V₁m
  have hA₁_eq : A₁ = diagonal (RCLike.ofReal ∘ σ) * D - C * diagonal (RCLike.ofReal ∘ τ) := by
    simp only [A₁, hA_eq, hB_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₁ᴴ U₁, hU₁U₁, Matrix.one_mul, hV₂sV₂, Matrix.mul_one,
      ← Matrix.mul_assoc U₁ᴴ]
  have hA₂_eq : A₂ = diagonal (RCLike.ofReal ∘ τ) * Dᴴ - Cᴴ * diagonal (RCLike.ofReal ∘ σ) := by
    simp only [A₂, hA_eq, hB_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U₂ᴴ U₂, hU₂U₂, Matrix.one_mul, hV₁sV₁, Matrix.mul_one,
      ← Matrix.mul_assoc U₂ᴴ]
    simp only [C, D, conjTranspose_mul, conjTranspose_conjTranspose]
    have hV₂_eq : V₂mᴴ = V₂s := rfl
    have hV₁_eq : V₁sᴴ = V₁m := conjTranspose_conjTranspose _
    rw [hV₂_eq, hV₁_eq]
  have hB₁_eq : B₁ = -(Q₁ * U₂ * diagonal (RCLike.ofReal ∘ τ)) := by
    simp only [B₁, hA_eq, hB_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q₁ U₁, hQ₁U₁, Matrix.zero_mul, zero_sub, hV₂sV₂, Matrix.mul_one,
      ← Matrix.mul_assoc Q₁]
  have hB₂_eq : B₂ = -(Q₂ * U₁ * diagonal (RCLike.ofReal ∘ σ)) := by
    simp only [B₂, hA_eq, hB_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q₂ U₂, hQ₂U₂, Matrix.zero_mul, zero_sub, hV₁sV₁, Matrix.mul_one,
      ← Matrix.mul_assoc Q₂]
  have hAB₁ : (A - B).matrixFrobNorm ^ 2 = A₁.matrixFrobNorm ^ 2 + B₁.matrixFrobNorm ^ 2 := by
    rw [← matrixFrobNorm_mul_unitary (A - B) V₂]
    simpa only [A₁, B₁, Q₁, Matrix.mul_assoc] using
      isUnitaryCols_matrixFrobNorm_split hU₁ ((A - B) * V₂m)
  have hAB₂ : (A - B).matrixFrobNorm ^ 2 = A₂.matrixFrobNorm ^ 2 + B₂.matrixFrobNorm ^ 2 := by
    have hrev : (B - A).matrixFrobNorm = (A - B).matrixFrobNorm := by
      rw [← matrixFrobNorm_neg (A - B), neg_sub]
    rw [← hrev, ← matrixFrobNorm_mul_unitary (B - A) V₁]
    simpa only [A₂, B₂, Q₂, Matrix.mul_assoc] using
      isUnitaryCols_matrixFrobNorm_split hU₂ ((B - A) * V₁m)
  have hab0 : 0 ≤ a + b := add_nonneg ha0 hb0
  have hDC_bound : (a + b) ^ 2 * (D - C).matrixFrobNorm ^ 2 ≤
      2 * (A₁.matrixFrobNorm ^ 2 + A₂.matrixFrobNorm ^ 2) := by
    rw [matrixFrobNorm_sq, matrixFrobNorm_sq, matrixFrobNorm_sq]
    rw [show 2 * (∑ i, ∑ j, ‖A₁ i j‖ ^ 2 + ∑ i, ∑ j, ‖A₂ i j‖ ^ 2) =
        ∑ i, ∑ j, 2 * (‖A₁ i j‖ ^ 2 + ‖A₂ j i‖ ^ 2) by
      rw [← (Finset.sum_comm : ∑ i : n, ∑ j : n, ‖A₂ j i‖ ^ 2 = ∑ i : n, ∑ j : n, ‖A₂ i j‖ ^ 2),
        ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_add_distrib, Finset.mul_sum]]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsum_entry : A₁ i j + star (A₂ j i) = ((σ i + τ j : ℝ) : 𝕜) * (D i j - C i j) := by
      rw [hA₁_eq, hA₂_eq, Matrix.sub_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal,
        diagonal_mul, mul_diagonal, Function.comp_apply, Function.comp_apply, star_sub,
        star_mul, star_mul, conjTranspose_apply, conjTranspose_apply, star_star, star_star,
        RCLike.star_def, RCLike.conj_ofReal, RCLike.conj_ofReal, RCLike.ofReal_add]
      ring
    have hστ_nn : 0 ≤ σ i + τ j := hab0.trans (add_le_add (ha i) (hb j))
    have h1 : (a + b) ^ 2 * ‖(D - C) i j‖ ^ 2 ≤
        (σ i + τ j) ^ 2 * ‖(D - C) i j‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hab0 (add_le_add (ha i) (hb j)) 2) (sq_nonneg _)
    have h2 : (σ i + τ j) ^ 2 * ‖(D - C) i j‖ ^ 2 = ‖A₁ i j + star (A₂ j i)‖ ^ 2 := by
      rw [hsum_entry, norm_mul, RCLike.norm_ofReal, abs_of_nonneg hστ_nn, mul_pow, Matrix.sub_apply]
    have htri : ‖A₁ i j + star (A₂ j i)‖ ≤ ‖A₁ i j‖ + ‖A₂ j i‖ := by
      simpa only [norm_star] using norm_add_le (A₁ i j) (star (A₂ j i))
    have h3 : ‖A₁ i j + star (A₂ j i)‖ ^ 2 ≤ 2 * (‖A₁ i j‖ ^ 2 + ‖A₂ j i‖ ^ 2) := by
      nlinarith [norm_nonneg (A₁ i j + star (A₂ j i)), sq_nonneg (‖A₁ i j‖ - ‖A₂ j i‖)]
    exact h1.trans (h2.symm ▸ h3)
  have hQ_bound : (a + b) ^ 2 * (Q₁ * U₂).matrixFrobNorm ^ 2 ≤
      2 * (B₁.matrixFrobNorm ^ 2 + B₂.matrixFrobNorm ^ 2) := by
    have hb1 := hB₁_eq ▸ matrixFrobNorm_sq_mul_diagonal_ge (Q₁ * U₂) hb0 hb
    have hb2 := hB₂_eq ▸ matrixFrobNorm_sq_mul_diagonal_ge (Q₂ * U₁) ha0 ha
    calc (a + b) ^ 2 * (Q₁ * U₂).matrixFrobNorm ^ 2
        ≤ 2 * (a ^ 2 + b ^ 2) * (Q₁ * U₂).matrixFrobNorm ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (a - b)]) (sq_nonneg _)
      _ = 2 * (b ^ 2 * (Q₁ * U₂).matrixFrobNorm ^ 2 + a ^ 2 * (Q₂ * U₁).matrixFrobNorm ^ 2) := by
          rw [hS_eq]; ring
      _ ≤ 2 * (B₁.matrixFrobNorm ^ 2 + B₂.matrixFrobNorm ^ 2) := by linarith
  have htot : ((a + b) * (W₁ - W₂).matrixFrobNorm) ^ 2 ≤ (2 * (A - B).matrixFrobNorm) ^ 2 := by
    rw [mul_pow, hW_split, mul_add]
    linarith [hDC_bound, hQ_bound, hAB₁, hAB₂]
  exact (sq_le_sq₀ (mul_nonneg hab0 (matrixFrobNorm_nonneg _))
    (mul_nonneg zero_le_two (matrixFrobNorm_nonneg _))).mp htot

/-- **Rectangular Frobenius polar factor perturbation bound (division form).** -/
theorem matrixFrobNorm_sub_le_two_div_mul_matrixFrobNorm_sub_of_polar_eigenvalues
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A B W₁ W₂ : Matrix m n 𝕜} {Λ₁ Λ₂ : Matrix n n 𝕜}
    (hW₁ : W₁.IsUnitaryCols) (hW₂ : W₂.IsUnitaryCols)
    (hΛ₁ : Λ₁.PosSemidef) (hΛ₂ : Λ₂.PosSemidef)
    (hA : A = W₁ * Λ₁) (hB : B = W₂ * Λ₂)
    {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : 0 < a + b)
    (ha : ∀ i, a ≤ hΛ₁.isHermitian.eigenvalues i)
    (hb : ∀ j, b ≤ hΛ₂.isHermitian.eigenvalues j) :
    (W₁ - W₂).matrixFrobNorm ≤ (2 / (a + b)) * (A - B).matrixFrobNorm := by
  rw [div_mul_eq_mul_div, le_div_iff₀' hab]
  exact mul_matrixFrobNorm_sub_le_two_mul_matrixFrobNorm_sub_of_polar_eigenvalues
    hW₁ hW₂ hΛ₁ hΛ₂ hA hB ha0 hb0 ha hb

private lemma singularValues_toEuclideanLin_isUnitaryCols_mul
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {W : Matrix m n 𝕜} (hW : W.IsUnitaryCols) (Λ : Matrix n n 𝕜) :
    (toEuclideanLin (W * Λ)).singularValues = (toEuclideanLin Λ).singularValues := by
  let L : EuclideanSpace 𝕜 n →ₗᵢ[𝕜] EuclideanSpace 𝕜 m :=
    ⟨W.toEuclideanLin, hW.norm_toEuclideanLin⟩
  have hcomp : toEuclideanLin (W * Λ) = L.toLinearMap ∘ₗ toEuclideanLin Λ :=
    toLpLin_mul (p := 2) (q := 2) (r := 2) W Λ
  rw [hcomp]
  exact LinearMap.singularValues_linearIsometry_comp L (toEuclideanLin Λ)

/-- **Rectangular Frobenius polar factor perturbation bound in terms of smallest singular values.**
For `A = W₁ * Λ₁` and `B = W₂ * Λ₂` in `Matrix m n 𝕜` with `[Nonempty n]`, `Wᵢ.IsUnitaryCols`, and
`Λᵢ.PosSemidef`,
`(σ_min(A) + σ_min(B)) * (W₁ - W₂).matrixFrobNorm ≤ 2 * (A - B).matrixFrobNorm`. -/
theorem mul_matrixFrobNorm_sub_le_two_mul_matrixFrobNorm_sub_of_polar
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
    {A B W₁ W₂ : Matrix m n 𝕜} {Λ₁ Λ₂ : Matrix n n 𝕜}
    (hW₁ : W₁.IsUnitaryCols) (hW₂ : W₂.IsUnitaryCols)
    (hΛ₁ : Λ₁.PosSemidef) (hΛ₂ : Λ₂.PosSemidef)
    (hA : A = W₁ * Λ₁) (hB : B = W₂ * Λ₂) :
    ((toEuclideanLin A).singularValues (Fintype.card n - 1) +
        (toEuclideanLin B).singularValues (Fintype.card n - 1)) *
      (W₁ - W₂).matrixFrobNorm ≤
    2 * (A - B).matrixFrobNorm := by
  let lastIdx : Fin (Fintype.card n) :=
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hσA : (toEuclideanLin A).singularValues (Fintype.card n - 1) =
      hΛ₁.isHermitian.eigenvalues₀ lastIdx := by
    rw [hA, singularValues_toEuclideanLin_isUnitaryCols_mul hW₁ Λ₁]
    exact singularValues_toEuclideanLin_of_posSemidef hΛ₁ lastIdx
  have hσB : (toEuclideanLin B).singularValues (Fintype.card n - 1) =
      hΛ₂.isHermitian.eigenvalues₀ lastIdx := by
    rw [hB, singularValues_toEuclideanLin_isUnitaryCols_mul hW₂ Λ₂]
    exact singularValues_toEuclideanLin_of_posSemidef hΛ₂ lastIdx
  rw [hσA, hσB]
  exact mul_matrixFrobNorm_sub_le_two_mul_matrixFrobNorm_sub_of_polar_eigenvalues
    hW₁ hW₂ hΛ₁ hΛ₂ hA hB (hΛ₁.eigenvalues₀_nonneg lastIdx) (hΛ₂.eigenvalues₀_nonneg lastIdx)
    hΛ₁.isHermitian.eigenvalues₀_last_le_eigenvalues
    hΛ₂.isHermitian.eigenvalues₀_last_le_eigenvalues

end RectFrobAndPolar

end Matrix

namespace PaperLib.Matrix

open _root_.Matrix

section PolarFactorPerturbation

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma posDef_conjTranspose_mul_self_of_mulVec_injective_aux
    {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n 𝕜}
    (hA : Function.Injective A.mulVec) : (Aᴴ * A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_conjTranspose_mul_self A, fun x hx ↦ ?_⟩
  have hAx : A *ᵥ x ≠ 0 := fun h0 ↦ hx (hA (by simpa using h0))
  have hquad : star x ⬝ᵥ (Aᴴ * A) *ᵥ x = star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  rw [hquad]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hAx
  have hpos_diag : 0 < star ((A *ᵥ x) i) * (A *ᵥ x) i := by
    rw [RCLike.star_def, RCLike.conj_mul]
    exact_mod_cast sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)
  have hsum_pos : 0 < ∑ j, star ((A *ᵥ x) j) * (A *ᵥ x) j :=
    Finset.sum_pos' (fun j _ ↦ by
      rw [RCLike.star_def, RCLike.conj_mul]
      exact_mod_cast sq_nonneg ‖(A *ᵥ x) j‖) ⟨i, Finset.mem_univ i, hpos_diag⟩
  exact hsum_pos

/-- A full-column-rank matrix `A : Matrix m n 𝕜` (`Function.Injective A.mulVec`) has a canonical
polar factor `PaperLib.Matrix.polarFactor A` with unitary columns (`(polarFactor A)ᴴ *
polarFactor A = 1`). -/
theorem isUnitaryCols_polarFactor_of_mulVec_injective
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n 𝕜} (hA : Function.Injective A.mulVec) :
    (polarFactor A).IsUnitaryCols := by
  let H : Matrix n n 𝕜 := CFC.sqrt (Aᴴ * A)
  have hG : (Aᴴ * A).PosDef := posDef_conjTranspose_mul_self_of_mulVec_injective_aux hA
  have hH_pd : H.PosDef := by
    have hH_psd : H.PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
    have hH_unit : IsUnit H := hG.isStrictlyPositive.isUnit_cfcSqrt (Aᴴ * A)
    exact hH_psd.posDef_iff_det_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det H).mp hH_unit).ne_zero
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH_pd.isUnit
  have hHH : H * H = Aᴴ * A :=
    CFC.sqrt_mul_sqrt_self (Aᴴ * A) (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have hWH : polarFactor A * H = A := polarFactor_mul_sqrt_conjTranspose_mul_self A
  have hH_sym : Hᴴ = H := hH_pd.isHermitian.eq
  have hconj : H * ((polarFactor A)ᴴ * polarFactor A) * H = H * 1 * H := by
    calc H * ((polarFactor A)ᴴ * polarFactor A) * H
        = (Hᴴ * (polarFactor A)ᴴ) * (polarFactor A * H) := by
            rw [hH_sym]; simp only [Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [← Matrix.conjTranspose_mul, hWH]
      _ = H * 1 * H := by rw [Matrix.mul_one, hHH]
  rw [Matrix.isUnitaryCols_iff]
  calc (polarFactor A)ᴴ * polarFactor A
      = (H⁻¹ * H) * ((polarFactor A)ᴴ * polarFactor A) * (H * H⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hH_det, Matrix.mul_nonsing_inv _ hH_det,
            Matrix.one_mul, Matrix.mul_one]
    _ = H⁻¹ * (H * ((polarFactor A)ᴴ * polarFactor A) * H) * H⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = H⁻¹ * (H * 1 * H) * H⁻¹ := by rw [hconj]
    _ = (H⁻¹ * H) * 1 * (H * H⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hH_det, Matrix.mul_nonsing_inv _ hH_det,
            Matrix.one_mul, Matrix.mul_one]

/-- **Ren-Cang Li's Frobenius perturbation bound for `PaperLib.Matrix.polarFactor`
(multiplicative form).** -/
theorem mul_matrixFrobNorm_polarFactor_sub_le_two_mul_matrixFrobNorm_sub
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix m n 𝕜}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec) :
    ((toEuclideanLin A).singularValues (Fintype.card n - 1) +
        (toEuclideanLin B).singularValues (Fintype.card n - 1)) *
      (polarFactor A - polarFactor B).matrixFrobNorm ≤
    2 * (A - B).matrixFrobNorm :=
  Matrix.mul_matrixFrobNorm_sub_le_two_mul_matrixFrobNorm_sub_of_polar
    (isUnitaryCols_polarFactor_of_mulVec_injective hA)
    (isUnitaryCols_polarFactor_of_mulVec_injective hB)
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A)))
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Bᴴ * B)))
    (polarFactor_mul_sqrt_conjTranspose_mul_self A).symm
    (polarFactor_mul_sqrt_conjTranspose_mul_self B).symm

/-- **Ren-Cang Li's Frobenius perturbation bound for `PaperLib.Matrix.polarFactor`
(division form).** -/
theorem matrixFrobNorm_polarFactor_sub_le_two_div
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix m n 𝕜}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec)
    (hpos : 0 < (toEuclideanLin A).singularValues (Fintype.card n - 1) +
      (toEuclideanLin B).singularValues (Fintype.card n - 1)) :
    (polarFactor A - polarFactor B).matrixFrobNorm ≤
      2 / ((toEuclideanLin A).singularValues (Fintype.card n - 1) +
          (toEuclideanLin B).singularValues (Fintype.card n - 1)) *
        (A - B).matrixFrobNorm := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos,
    mul_comm (polarFactor A - polarFactor B).matrixFrobNorm]
  exact mul_matrixFrobNorm_polarFactor_sub_le_two_mul_matrixFrobNorm_sub hA hB

end PolarFactorPerturbation

end PaperLib.Matrix

namespace Matrix

/-! ### 1c. Canonical `ℓ²` Operator-Norm Sylvester and Li Polar Perturbation Bounds -/

section L2OperatorPolarPerturbation

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Positive-semidefinite Rayleigh coercivity from eigenvalue lower bounds.** -/
theorem PosSemidef.mul_norm_sq_le_re_inner_of_eigenvalues
    {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    {a : ℝ} (ha : ∀ i, a ≤ hH.isHermitian.eigenvalues i) (v : EuclideanSpace 𝕜 n) :
    a * ‖v‖ ^ 2 ≤ RCLike.re ⟪H.toEuclideanLin v, v⟫_𝕜 := by
  let U : Matrix.unitaryGroup n 𝕜 := hH.isHermitian.eigenvectorUnitary
  let Um : Matrix n n 𝕜 := U
  let Us : Matrix n n 𝕜 := (star U : Matrix.unitaryGroup n 𝕜)
  let d : n → ℝ := hH.isHermitian.eigenvalues
  let x : EuclideanSpace 𝕜 n := Us.toEuclideanLin v
  have hx_norm : ‖x‖ = ‖v‖ :=
    (IsUnitaryCols.of_mem_unitaryGroup (star U).property).norm_toEuclideanLin v
  have hspec : H = Um * diagonal (RCLike.ofReal ∘ d) * Us := by
    simpa only [Um, Us, d, Unitary.conjStarAlgAut_apply, Unitary.coe_star] using
      hH.isHermitian.spectral_theorem
  have hinner_diag :
      ⟪H.toEuclideanLin v, v⟫_𝕜 =
        ⟪(diagonal (RCLike.ofReal ∘ d)).toEuclideanLin x, x⟫_𝕜 := by
    have hlin : H.toEuclideanLin v =
        Um.toEuclideanLin ((diagonal (RCLike.ofReal ∘ d)).toEuclideanLin x) := by
      rw [hspec, Matrix.mul_assoc,
        toLpLin_mul (p := 2) (q := 2) (r := 2) Um (diagonal (RCLike.ofReal ∘ d) * Us),
        LinearMap.comp_apply,
        toLpLin_mul (p := 2) (q := 2) (r := 2) (diagonal (RCLike.ofReal ∘ d)) Us]
      rfl
    have hadj : (Um.toEuclideanLin).adjoint = Us.toEuclideanLin := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint]
      rfl
    calc ⟪H.toEuclideanLin v, v⟫_𝕜
        = ⟪Um.toEuclideanLin ((diagonal (RCLike.ofReal ∘ d)).toEuclideanLin x), v⟫_𝕜 := by
          rw [hlin]
      _ = ⟪(diagonal (RCLike.ofReal ∘ d)).toEuclideanLin x, (Um.toEuclideanLin).adjoint v⟫_𝕜 :=
          (LinearMap.adjoint_inner_right Um.toEuclideanLin _ v).symm
      _ = ⟪(diagonal (RCLike.ofReal ∘ d)).toEuclideanLin x, x⟫_𝕜 := by rw [hadj]
  have hre : RCLike.re ⟪(diagonal (RCLike.ofReal ∘ d)).toEuclideanLin x, x⟫_𝕜 =
      ∑ i : n, d i * ‖x i‖ ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, toLpLin_apply, mulVec_diagonal,
      Function.comp_apply, map_mul, RCLike.conj_ofReal]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : x i * ((d i : 𝕜) * starRingEnd 𝕜 (x i)) =
        ((d i : ℝ) : 𝕜) * (x i * starRingEnd 𝕜 (x i)) := by ring
    rw [hmul, mul_comm (x i), RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
      RCLike.ofReal_re]
  rw [hinner_diag, hre, ← hx_norm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)

private lemma isUnitaryCols_l2_opNorm_le_one {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n 𝕜} (hU : U.IsUnitaryCols) : ‖U‖ ≤ 1 := by
  have hmul := hU.l2_opNorm_mul (1 : Matrix n n 𝕜)
  rw [Matrix.mul_one] at hmul
  rw [hmul]
  exact l2_opNorm_one_le

private lemma isUnitaryCols_l2_opNorm_one_sub_mul_conjTranspose_le_one
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {U : Matrix m n 𝕜} (hU : U.IsUnitaryCols) : ‖(1 : Matrix m m 𝕜) - U * Uᴴ‖ ≤ 1 := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have heq : ((1 : Matrix m m 𝕜) - U * Uᴴ).toEuclideanLin v =
      v - U.toEuclideanLin (Uᴴ.toEuclideanLin v) := WithLp.ofLp_injective 2 <| by
    simp [toLpLin_apply, mulVec_mulVec]
  have hpyth := hU.norm_sq_eq_add_norm_sq_sub_proj v
  have hsq : ‖((1 : Matrix m m 𝕜) - U * Uᴴ).toEuclideanLin v‖ ^ 2 ≤ (1 * ‖v‖) ^ 2 := by
    rw [heq, one_mul, hpyth]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg v))).mp hsq

/-- **Ren-Cang Li's unitary-defect Sylvester bound in `L2Operator` norm.** -/
theorem l2_opNorm_conjTranspose_mul_sub_one_le_of_polar_eigenvalues
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {B₁ B₂ U₁ U₂ : Matrix m n 𝕜} {H₁ H₂ : Matrix n n 𝕜}
    (hU₁ : U₁.IsUnitaryCols) (hU₂ : U₂.IsUnitaryCols)
    (hH₁ : H₁.PosSemidef) (hH₂ : H₂.PosSemidef)
    (hB₁ : B₁ = U₁ * H₁) (hB₂ : B₂ = U₂ * H₂)
    {a b : ℝ} (hab : 0 < a + b)
    (ha : ∀ i, a ≤ hH₁.isHermitian.eigenvalues i)
    (hb : ∀ j, b ≤ hH₂.isHermitian.eigenvalues j) :
    ‖U₂ᴴ * U₁ - 1‖ ≤ (2 / (a + b)) * ‖B₁ - B₂‖ := by
  classical
  let A : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n := H₂.toEuclideanLin.toContinuousLinearMap
  let C : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n := H₁.toEuclideanLin.toContinuousLinearMap
  let X : EuclideanSpace 𝕜 n →L[𝕜] EuclideanSpace 𝕜 n :=
    (U₂ᴴ * U₁ - 1).toEuclideanLin.toContinuousLinearMap
  have hA : ∀ x : EuclideanSpace 𝕜 n, b * ‖x‖ ^ 2 ≤ RCLike.re ⟪A x, x⟫_𝕜 :=
    fun x ↦ hH₂.mul_norm_sq_le_re_inner_of_eigenvalues hb x
  have hC : ∀ y : EuclideanSpace 𝕜 n, a * ‖y‖ ^ 2 ≤ RCLike.re ⟪C y, y⟫_𝕜 :=
    fun y ↦ hH₁.mul_norm_sq_le_re_inner_of_eigenvalues ha y
  have hB₁_adj : B₁ᴴ * U₁ = H₁ := by
    calc B₁ᴴ * U₁ = H₁ᴴ * (U₁ᴴ * U₁) := by rw [hB₁, conjTranspose_mul, Matrix.mul_assoc]
      _ = H₁ := by rw [hH₁.isHermitian.eq, isUnitaryCols_iff.mp hU₁, Matrix.mul_one]
  have hB₂_adj : U₂ᴴ * B₂ = H₂ := by
    calc U₂ᴴ * B₂ = (U₂ᴴ * U₂) * H₂ := by rw [hB₂, Matrix.mul_assoc]
      _ = H₂ := by rw [isUnitaryCols_iff.mp hU₂, Matrix.one_mul]
  have hsyl_mat :
      H₂ * (U₂ᴴ * U₁ - 1) + (U₂ᴴ * U₁ - 1) * H₁ = U₂ᴴ * (B₁ - B₂) - (B₁ - B₂)ᴴ * U₁ := by
    have h1 : U₂ᴴ * B₁ = (U₂ᴴ * U₁) * H₁ := by rw [hB₁, Matrix.mul_assoc]
    have h2 : B₂ᴴ * U₁ = H₂ * (U₂ᴴ * U₁) := by
      rw [hB₂, conjTranspose_mul, hH₂.isHermitian.eq, Matrix.mul_assoc]
    calc H₂ * (U₂ᴴ * U₁ - 1) + (U₂ᴴ * U₁ - 1) * H₁
        = H₂ * (U₂ᴴ * U₁) - H₂ + ((U₂ᴴ * U₁) * H₁ - H₁) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
      _ = U₂ᴴ * B₁ - U₂ᴴ * B₂ - (B₁ᴴ * U₁ - B₂ᴴ * U₁) := by
            rw [h1, hB₂_adj, hB₁_adj, h2]; abel
      _ = U₂ᴴ * (B₁ - B₂) - (B₁ - B₂)ᴴ * U₁ := by
            rw [Matrix.mul_sub, conjTranspose_sub, Matrix.sub_mul]
  have hsyl : A ∘L X + X ∘L C =
      (U₂ᴴ * (B₁ - B₂) - (B₁ - B₂)ᴴ * U₁).toEuclideanLin.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun v ↦ WithLp.ofLp_injective 2 ?_
    change H₂ *ᵥ ((U₂ᴴ * U₁ - 1) *ᵥ v.ofLp) + (U₂ᴴ * U₁ - 1) *ᵥ (H₁ *ᵥ v.ofLp) =
      (U₂ᴴ * (B₁ - B₂) - (B₁ - B₂)ᴴ * U₁) *ᵥ v.ofLp
    rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, hsyl_mat]
  have hbound : (b + a) * ‖X‖ ≤ ‖U₂ᴴ * (B₁ - B₂) - (B₁ - B₂)ᴴ * U₁‖ := by
    calc (b + a) * ‖X‖ ≤ ‖A ∘L X + X ∘L C‖ :=
          ContinuousLinearMap.add_mul_norm_le_norm_comp_add_comp hA hC X
      _ = ‖U₂ᴴ * (B₁ - B₂) - (B₁ - B₂)ᴴ * U₁‖ := by rw [hsyl]; rfl
  have hU₂_le : ‖U₂ᴴ‖ ≤ 1 := by
    rw [l2_opNorm_conjTranspose]; exact isUnitaryCols_l2_opNorm_le_one hU₂
  have hU₁_le : ‖U₁‖ ≤ 1 := isUnitaryCols_l2_opNorm_le_one hU₁
  have hrhs : ‖U₂ᴴ * (B₁ - B₂) - (B₁ - B₂)ᴴ * U₁‖ ≤ 2 * ‖B₁ - B₂‖ := by
    have h1 : ‖U₂ᴴ * (B₁ - B₂)‖ ≤ ‖B₁ - B₂‖ :=
      (l2_opNorm_mul _ _).trans <| by simpa using mul_le_mul_of_nonneg_right hU₂_le (norm_nonneg _)
    have h2 : ‖(B₁ - B₂)ᴴ * U₁‖ ≤ ‖B₁ - B₂‖ :=
      (l2_opNorm_mul _ _).trans <| by
        rw [l2_opNorm_conjTranspose]
        simpa using mul_le_mul_of_nonneg_left hU₁_le (norm_nonneg _)
    calc ‖U₂ᴴ * (B₁ - B₂) - (B₁ - B₂)ᴴ * U₁‖
        ≤ ‖U₂ᴴ * (B₁ - B₂)‖ + ‖(B₁ - B₂)ᴴ * U₁‖ := norm_sub_le _ _
      _ ≤ ‖B₁ - B₂‖ + ‖B₁ - B₂‖ := add_le_add h1 h2
      _ = 2 * ‖B₁ - B₂‖ := by ring
  change ‖X‖ ≤ (2 / (a + b)) * ‖B₁ - B₂‖
  rw [div_mul_eq_mul_div, le_div_iff₀ hab, mul_comm _ (a + b), add_comm a b]
  exact hbound.trans hrhs

/-- **Square unitary polar factor perturbation bound in `L2Operator` norm.** -/
theorem l2_opNorm_sub_le_of_square_polar_eigenvalues
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {B₁ B₂ U₁ U₂ : Matrix m n 𝕜} {H₁ H₂ : Matrix n n 𝕜}
    (hU₁ : U₁.IsUnitaryCols) (hU₂ : U₂.IsUnitaryCols) (hU₂_sq : U₂ * U₂ᴴ = 1)
    (hH₁ : H₁.PosSemidef) (hH₂ : H₂.PosSemidef)
    (hB₁ : B₁ = U₁ * H₁) (hB₂ : B₂ = U₂ * H₂)
    {a b : ℝ} (hab : 0 < a + b)
    (ha : ∀ i, a ≤ hH₁.isHermitian.eigenvalues i)
    (hb : ∀ j, b ≤ hH₂.isHermitian.eigenvalues j) :
    ‖U₁ - U₂‖ ≤ (2 / (a + b)) * ‖B₁ - B₂‖ := by
  have hid : U₁ - U₂ = U₂ * (U₂ᴴ * U₁ - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU₂_sq, Matrix.one_mul]
  rw [hid, hU₂.l2_opNorm_mul]
  exact l2_opNorm_conjTranspose_mul_sub_one_le_of_polar_eigenvalues
    hU₁ hU₂ hH₁ hH₂ hB₁ hB₂ hab ha hb

private lemma posDef_l2_opNorm_inv_le_of_eigenvalues
    {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n 𝕜} (hH : H.PosDef)
    {a : ℝ} (ha0 : 0 < a) (ha : ∀ i, a ≤ hH.isHermitian.eigenvalues i) :
    ‖H⁻¹‖ ≤ a⁻¹ := by
  have hdet : IsUnit H.det := (isUnit_iff_isUnit_det H).mp hH.isUnit
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr ha0.le) fun y ↦ ?_
  let x : EuclideanSpace 𝕜 n := H⁻¹.toEuclideanLin y
  have hHx : H.toEuclideanLin x = y := by
    change H.toEuclideanLin (H⁻¹.toEuclideanLin y) = y
    rw [← LinearMap.comp_apply, ← toLpLin_mul (p := 2) (q := 2) (r := 2) H H⁻¹,
      mul_nonsing_inv H hdet, toLpLin_one]
    rfl
  have hcoerc : a * ‖x‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by
    calc a * ‖x‖ ^ 2 ≤ RCLike.re ⟪H.toEuclideanLin x, x⟫_𝕜 :=
          hH.posSemidef.mul_norm_sq_le_re_inner_of_eigenvalues ha x
      _ = RCLike.re ⟪y, x⟫_𝕜 := by rw [hHx]
      _ ≤ ‖⟪y, x⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖y‖ * ‖x‖ := norm_inner_le_norm y x
  change ‖x‖ ≤ a⁻¹ * ‖y‖
  by_cases hx0 : ‖x‖ = 0
  · rw [hx0]; positivity
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    have hax : a * ‖x‖ ≤ ‖y‖ := by
      nlinarith
    rw [inv_mul_eq_div, le_div_iff₀' ha0]
    exact hax

/-- **Ren-Cang Li's thin polar factor perturbation bound in `L2Operator` norm.** -/
theorem l2_opNorm_sub_le_of_polar_eigenvalues
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {B₁ B₂ U₁ U₂ : Matrix m n 𝕜} {H₁ H₂ : Matrix n n 𝕜}
    (hU₁ : U₁.IsUnitaryCols) (hU₂ : U₂.IsUnitaryCols)
    (hH₁ : H₁.PosDef) (hH₂ : H₂.PosSemidef)
    (hB₁ : B₁ = U₁ * H₁) (hB₂ : B₂ = U₂ * H₂)
    {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 ≤ b)
    (ha : ∀ i, a ≤ hH₁.isHermitian.eigenvalues i)
    (hb : ∀ j, b ≤ hH₂.isHermitian.eigenvalues j) :
    ‖U₁ - U₂‖ ≤ (2 / (a + b) + 1 / a) * ‖B₁ - B₂‖ := by
  classical
  have hab : 0 < a + b := add_pos_of_pos_of_nonneg ha0 hb0
  have hH₁_det : IsUnit H₁.det := (isUnit_iff_isUnit_det H₁).mp hH₁.isUnit
  have hsplit : U₁ - U₂ = U₂ * (U₂ᴴ * U₁ - 1) + (1 - U₂ * U₂ᴴ) * (B₁ - B₂) * H₁⁻¹ := by
    have hproj_U₂ : (1 - U₂ * U₂ᴴ) * B₂ = 0 := by
      calc (1 - U₂ * U₂ᴴ) * B₂
          = (U₂ - U₂ * (U₂ᴴ * U₂)) * H₂ := by
              rw [hB₂, ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc U₂]
        _ = 0 := by rw [isUnitaryCols_iff.mp hU₂, Matrix.mul_one, sub_self, Matrix.zero_mul]
    have hproj_B₁ : (1 - U₂ * U₂ᴴ) * B₁ * H₁⁻¹ = (1 - U₂ * U₂ᴴ) * U₁ := by
      calc (1 - U₂ * U₂ᴴ) * B₁ * H₁⁻¹
          = (1 - U₂ * U₂ᴴ) * U₁ * (H₁ * H₁⁻¹) := by rw [hB₁]; simp only [Matrix.mul_assoc]
        _ = (1 - U₂ * U₂ᴴ) * U₁ := by rw [mul_nonsing_inv H₁ hH₁_det, Matrix.mul_one]
    calc U₁ - U₂
        = U₂ * (U₂ᴴ * U₁ - 1) + (1 - U₂ * U₂ᴴ) * U₁ := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc U₂]
            abel
      _ = U₂ * (U₂ᴴ * U₁ - 1) + (1 - U₂ * U₂ᴴ) * B₁ * H₁⁻¹ := by rw [hproj_B₁]
      _ = U₂ * (U₂ᴴ * U₁ - 1) + (1 - U₂ * U₂ᴴ) * (B₁ - B₂) * H₁⁻¹ := by
            rw [Matrix.mul_sub (1 - U₂ * U₂ᴴ) B₁ B₂, hproj_U₂, sub_zero]
  have hterm1 : ‖U₂ * (U₂ᴴ * U₁ - 1)‖ ≤ (2 / (a + b)) * ‖B₁ - B₂‖ := by
    rw [hU₂.l2_opNorm_mul]
    exact l2_opNorm_conjTranspose_mul_sub_one_le_of_polar_eigenvalues
      hU₁ hU₂ hH₁.posSemidef hH₂ hB₁ hB₂ hab ha hb
  have hterm2 : ‖(1 - U₂ * U₂ᴴ) * (B₁ - B₂) * H₁⁻¹‖ ≤ (1 / a) * ‖B₁ - B₂‖ := by
    have hH₁_inv : ‖H₁⁻¹‖ ≤ a⁻¹ := posDef_l2_opNorm_inv_le_of_eigenvalues hH₁ ha0 ha
    calc ‖(1 - U₂ * U₂ᴴ) * (B₁ - B₂) * H₁⁻¹‖
        ≤ ‖(1 - U₂ * U₂ᴴ) * (B₁ - B₂)‖ * ‖H₁⁻¹‖ := l2_opNorm_mul _ _
      _ ≤ (‖(1 : Matrix m m 𝕜) - U₂ * U₂ᴴ‖ * ‖B₁ - B₂‖) * ‖H₁⁻¹‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖B₁ - B₂‖) * a⁻¹ :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right
              (isUnitaryCols_l2_opNorm_one_sub_mul_conjTranspose_le_one hU₂) (norm_nonneg _))
            hH₁_inv (norm_nonneg _) (by positivity)
      _ = (1 / a) * ‖B₁ - B₂‖ := by rw [one_mul, one_div, mul_comm]
  calc ‖U₁ - U₂‖
      = ‖U₂ * (U₂ᴴ * U₁ - 1) + (1 - U₂ * U₂ᴴ) * (B₁ - B₂) * H₁⁻¹‖ := by rw [hsplit]
    _ ≤ ‖U₂ * (U₂ᴴ * U₁ - 1)‖ + ‖(1 - U₂ * U₂ᴴ) * (B₁ - B₂) * H₁⁻¹‖ := norm_add_le _ _
    _ ≤ (2 / (a + b)) * ‖B₁ - B₂‖ + (1 / a) * ‖B₁ - B₂‖ := add_le_add hterm1 hterm2
    _ = (2 / (a + b) + 1 / a) * ‖B₁ - B₂‖ := by ring

end L2OperatorPolarPerturbation

end Matrix

namespace PaperLib.Matrix

open _root_.Matrix

section L2OperatorPolarFactorPerturbation

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma posDef_sqrt_conjTranspose_mul_self_of_mulVec_injective
    {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n 𝕜} (hA : Function.Injective A.mulVec) :
    (CFC.sqrt (Aᴴ * A)).PosDef := by
  classical
  have hG : (Aᴴ * A).PosDef := posDef_conjTranspose_mul_self_of_mulVec_injective_aux hA
  have hH_psd : (CFC.sqrt (Aᴴ * A)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  have hH_unit : IsUnit (CFC.sqrt (Aᴴ * A)) := hG.isStrictlyPositive.isUnit_cfcSqrt (Aᴴ * A)
  exact hH_psd.posDef_iff_det_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hH_unit).ne_zero

/-- **Ren-Cang Li's `L2Operator` perturbation bound for `PaperLib.Matrix.polarFactor`
(eigenvalue-bound form).** -/
theorem l2_opNorm_polarFactor_sub_le_of_eigenvalues
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A B : Matrix m n 𝕜} (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec)
    {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 ≤ b)
    (ha : ∀ i, a ≤ (Matrix.nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg (Aᴴ * A))).isHermitian.eigenvalues i)
    (hb : ∀ j, b ≤ (Matrix.nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg (Bᴴ * B))).isHermitian.eigenvalues j) :
    ‖polarFactor A - polarFactor B‖ ≤ (2 / (a + b) + 1 / a) * ‖A - B‖ :=
  Matrix.l2_opNorm_sub_le_of_polar_eigenvalues
    (isUnitaryCols_polarFactor_of_mulVec_injective hA)
    (isUnitaryCols_polarFactor_of_mulVec_injective hB)
    (posDef_sqrt_conjTranspose_mul_self_of_mulVec_injective hA)
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Bᴴ * B)))
    (polarFactor_mul_sqrt_conjTranspose_mul_self A).symm
    (polarFactor_mul_sqrt_conjTranspose_mul_self B).symm
    ha0 hb0 ha hb

/-- **Ren-Cang Li's `L2Operator` perturbation bound for `PaperLib.Matrix.polarFactor`
(singular-value form).** -/
theorem l2_opNorm_polarFactor_sub_le_of_singularValues
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix m n 𝕜}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec) :
    ‖polarFactor A - polarFactor B‖ ≤
      (2 / ((toEuclideanLin A).singularValues (Fintype.card n - 1) +
          (toEuclideanLin B).singularValues (Fintype.card n - 1)) +
        1 / (toEuclideanLin A).singularValues (Fintype.card n - 1)) * ‖A - B‖ := by
  let lastIdx : Fin (Fintype.card n) :=
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let H₁ := CFC.sqrt (Aᴴ * A)
  let H₂ := CFC.sqrt (Bᴴ * B)
  have hH₁ : H₁.PosDef := posDef_sqrt_conjTranspose_mul_self_of_mulVec_injective hA
  have hH₂ : H₂.PosDef := posDef_sqrt_conjTranspose_mul_self_of_mulVec_injective hB
  have hσA : (toEuclideanLin A).singularValues (Fintype.card n - 1) =
      hH₁.isHermitian.eigenvalues₀ lastIdx := by
    rw [← polarFactor_mul_sqrt_conjTranspose_mul_self A,
      singularValues_toEuclideanLin_isUnitaryCols_mul
        (isUnitaryCols_polarFactor_of_mulVec_injective hA) H₁]
    exact singularValues_toEuclideanLin_of_posSemidef hH₁.posSemidef lastIdx
  have hσB : (toEuclideanLin B).singularValues (Fintype.card n - 1) =
      hH₂.isHermitian.eigenvalues₀ lastIdx := by
    rw [← polarFactor_mul_sqrt_conjTranspose_mul_self B,
      singularValues_toEuclideanLin_isUnitaryCols_mul
        (isUnitaryCols_polarFactor_of_mulVec_injective hB) H₂]
    exact singularValues_toEuclideanLin_of_posSemidef hH₂.posSemidef lastIdx
  have ha0 : 0 < (toEuclideanLin A).singularValues (Fintype.card n - 1) := by
    rw [hσA, ← hH₁.isHermitian.eigenvalues_apply_equivOfCardEq lastIdx]
    exact hH₁.eigenvalues_pos _
  rw [hσA, hσB]
  exact l2_opNorm_polarFactor_sub_le_of_eigenvalues hA hB
    (by rw [← hσA]; exact ha0) (hH₂.posSemidef.eigenvalues₀_nonneg lastIdx)
    hH₁.isHermitian.eigenvalues₀_last_le_eigenvalues
    hH₂.isHermitian.eigenvalues₀_last_le_eigenvalues

/-- **Ren-Cang Li's square `L2Operator` perturbation bound for `PaperLib.Matrix.polarFactor`
on nonsingular square matrices.** -/
theorem l2_opNorm_polarFactor_sub_le_of_isUnit
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n 𝕜} (hA : IsUnit A) (hB : IsUnit B) :
    ‖polarFactor A - polarFactor B‖ ≤
      (2 / ((toEuclideanLin A).singularValues (Fintype.card n - 1) +
          (toEuclideanLin B).singularValues (Fintype.card n - 1))) * ‖A - B‖ := by
  let lastIdx : Fin (Fintype.card n) :=
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let H₁ := CFC.sqrt (Aᴴ * A)
  let H₂ := CFC.sqrt (Bᴴ * B)
  have hinjA : Function.Injective A.mulVec := Matrix.mulVec_injective_of_isUnit hA
  have hinjB : Function.Injective B.mulVec := Matrix.mulVec_injective_of_isUnit hB
  have hH₁ : H₁.PosDef := posDef_sqrt_conjTranspose_mul_self_of_mulVec_injective hinjA
  have hH₂ : H₂.PosDef := posDef_sqrt_conjTranspose_mul_self_of_mulVec_injective hinjB
  have hσA : (toEuclideanLin A).singularValues (Fintype.card n - 1) =
      hH₁.isHermitian.eigenvalues₀ lastIdx := by
    rw [← polarFactor_mul_sqrt_conjTranspose_mul_self A,
      singularValues_toEuclideanLin_isUnitaryCols_mul
        (isUnitaryCols_polarFactor_of_mulVec_injective hinjA) H₁]
    exact singularValues_toEuclideanLin_of_posSemidef hH₁.posSemidef lastIdx
  have hσB : (toEuclideanLin B).singularValues (Fintype.card n - 1) =
      hH₂.isHermitian.eigenvalues₀ lastIdx := by
    rw [← polarFactor_mul_sqrt_conjTranspose_mul_self B,
      singularValues_toEuclideanLin_isUnitaryCols_mul
        (isUnitaryCols_polarFactor_of_mulVec_injective hinjB) H₂]
    exact singularValues_toEuclideanLin_of_posSemidef hH₂.posSemidef lastIdx
  have hσA_pos : 0 < (toEuclideanLin A).singularValues (Fintype.card n - 1) := by
    rw [hσA, ← hH₁.isHermitian.eigenvalues_apply_equivOfCardEq lastIdx]
    exact hH₁.eigenvalues_pos _
  rw [hσA, hσB]
  exact Matrix.l2_opNorm_sub_le_of_square_polar_eigenvalues
    (isUnitaryCols_polarFactor_of_mulVec_injective hinjA)
    (isUnitaryCols_polarFactor_of_mulVec_injective hinjB)
    (polarFactor_mul_conjTranspose_self_of_isUnit hB)
    hH₁.posSemidef hH₂.posSemidef
    (polarFactor_mul_sqrt_conjTranspose_mul_self A).symm
    (polarFactor_mul_sqrt_conjTranspose_mul_self B).symm
    (add_pos_of_pos_of_nonneg (by rw [← hσA]; exact hσA_pos)
      (hH₂.posSemidef.eigenvalues₀_nonneg lastIdx))
    hH₁.isHermitian.eigenvalues₀_last_le_eigenvalues
    hH₂.isHermitian.eigenvalues₀_last_le_eigenvalues

end L2OperatorPolarFactorPerturbation

end PaperLib.Matrix

namespace Matrix

/-! ### 2. Procrustes Alignment of Orthonormal Frames -/

section ProcrustesAlignment

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma matrixFrobNorm_sq_eq_sum_norm_toEuclideanLin_basisFun_sq
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n 𝕜) :
    M.matrixFrobNorm ^ 2 = ∑ j : n, ‖M.toEuclideanLin (EuclideanSpace.basisFun n 𝕜 j)‖ ^ 2 := by
  rw [matrixFrobNorm_sq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp [toEuclideanLin, EuclideanSpace.basisFun_apply, Matrix.mulVec_single]

private lemma synthesisMapIsometry_toEuclideanLin_basisFun_apply
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {P : Matrix m n 𝕜}
    (hv : Orthonormal 𝕜 (fun j : n ↦ P.toEuclideanLin (EuclideanSpace.basisFun n 𝕜 j)))
    (a : EuclideanSpace 𝕜 n) :
    hv.synthesisMapIsometry a = P.toEuclideanLin a := by
  let e := EuclideanSpace.basisFun n 𝕜
  rw [Orthonormal.synthesisMapIsometry_apply]
  simp_rw [← map_smul, ← map_sum]
  exact congrArg P.toEuclideanLin (by simpa [e] using e.sum_repr a)

/-- **Matrix Procrustes alignment via principal cosines.**
For unitary-column frames `P, P_star : Matrix m (Fin k) 𝕜` (`P.IsUnitaryCols`,
`P_star.IsUnitaryCols`), there exists a unitary matrix `Q : Matrix.unitaryGroup (Fin k) 𝕜` aligning
the columns of `P_star` to `P` with exact squared Frobenius error
`(P - P_star * Qᴴ).matrixFrobNorm ^ 2 = 2 * ∑ i : Fin k, (1 - cos θᵢ(ran P, ran P_star))`. -/
theorem exists_unitaryGroup_matrixFrobNorm_sub_mul_conjTranspose_sq_eq
    {m : Type*} [Fintype m] {k : ℕ} {P P_star : Matrix m (Fin k) 𝕜}
    (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols) :
    ∃ Q : Matrix.unitaryGroup (Fin k) 𝕜,
      (P - P_star * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ).matrixFrobNorm ^ 2 =
        2 * ∑ i : Fin k,
          (1 - (LinearMap.range P.toEuclideanLin).principalCosines
            (LinearMap.range P_star.toEuclideanLin) i) := by
  let e := EuclideanSpace.basisFun (Fin k) 𝕜
  let u : Fin k → EuclideanSpace 𝕜 m := fun j ↦ P.toEuclideanLin (e j)
  let v : Fin k → EuclideanSpace 𝕜 m := fun j ↦ P_star.toEuclideanLin (e j)
  have hu : Orthonormal 𝕜 u := by
    simpa only [u, e, EuclideanSpace.basisFun_apply] using hP.orthonormal_cols
  have hv : Orthonormal 𝕜 v := by
    simpa only [v, e, EuclideanSpace.basisFun_apply] using hP_star.orthonormal_cols
  have hspan_u : Submodule.span 𝕜 (Set.range u) = LinearMap.range P.toEuclideanLin := by
    simpa only [u, e, EuclideanSpace.basisFun_apply] using span_cols_eq_range_toEuclideanLin P
  have hspan_v : Submodule.span 𝕜 (Set.range v) = LinearMap.range P_star.toEuclideanLin := by
    simpa only [v, e, EuclideanSpace.basisFun_apply] using
      span_cols_eq_range_toEuclideanLin P_star
  obtain ⟨W, hW⟩ :=
    (TauCeti.overlapOperator 𝕜 u v).exists_linearIsometryEquiv_trace_comp_eq_kyFanSum
  let M_u : Matrix.unitaryGroup (Fin k) 𝕜 :=
    ⟨W.toLinearEquiv.toLinearMap.toMatrix e.toBasis e.toBasis, W.toMatrix_mem_unitaryGroup e e⟩
  let Q : Matrix.unitaryGroup (Fin k) 𝕜 := star M_u
  have hM_lin : (M_u : Matrix (Fin k) (Fin k) 𝕜).toEuclideanLin = W.toLinearEquiv.toLinearMap := by
    rw [toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_toMatrix e.toBasis e.toBasis W.toLinearEquiv.toLinearMap
  let w : Fin k → EuclideanSpace 𝕜 m :=
    fun j ↦ (P_star * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ).toEuclideanLin (e j)
  have hw_eq (j : Fin k) : w j = hv.synthesisMapIsometry (W (e j)) := by
    rw [synthesisMapIsometry_toEuclideanLin_basisFun_apply hv]
    have hmul := toLpLin_mul (p := 2) (q := 2) (r := 2) P_star (M_u : Matrix (Fin k) (Fin k) 𝕜)
    dsimp only [w]
    rw [show (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ = M_u from conjTranspose_conjTranspose _, hmul,
      LinearMap.comp_apply, hM_lin]
    rfl
  have hw : Orthonormal 𝕜 w := by
    rw [funext hw_eq]
    exact e.orthonormal.comp_linearIsometry (hv.synthesisMapIsometry.comp W.toLinearIsometry)
  have hcos := hu.principalCosines_eq_cosPrincipalAngles hv hspan_u hspan_v
  have hinner_sum :
      ∑ j : Fin k, ⟪u j, w j⟫_𝕜 = ((∑ i : Fin k, TauCeti.cosPrincipalAngles hu hv i : ℝ) : 𝕜) := by
    rw [finrank_euclideanSpace, Fintype.card_fin,
      ← TauCeti.sum_range_cosPrincipalAngles_eq_kyFanSum hu hv,
      LinearMap.trace_eq_sum_inner _ e] at hW
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ TauCeti.cosPrincipalAngles hu hv i) k, ← hW]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw_eq j, EuclideanSpace.basisFun_inner, TauCeti.overlapOperator_def, LinearMap.comp_apply,
      LinearMap.comp_apply, TauCeti.analysisMap_apply, ← hv.synthesisMapIsometry_toLinearMap,
      LinearIsometry.coe_toLinearMap]
    rfl
  refine ⟨Q, ?_⟩
  calc (P - P_star * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ).matrixFrobNorm ^ 2
      = ∑ j : Fin k, ‖w j - u j‖ ^ 2 := by
        rw [matrixFrobNorm_sq_eq_sum_norm_toEuclideanLin_basisFun_sq]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_sub, norm_sub_rev]; rfl
    _ = 2 * ((Fintype.card (Fin k) : ℝ) - RCLike.re (∑ j : Fin k, ⟪u j, w j⟫_𝕜)) :=
        hu.sum_norm_sub_sq_eq hw
    _ = 2 * ∑ i : Fin k,
          (1 - (LinearMap.range P.toEuclideanLin).principalCosines
            (LinearMap.range P_star.toEuclideanLin) i) := by
        rw [hinner_sum, RCLike.ofReal_re, hcos, Fintype.card_fin, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **Procrustes squared-Frobenius sine upper bound.**
For unitary-column frames `P, P_star : Matrix m (Fin k) 𝕜` (`P.IsUnitaryCols`,
`P_star.IsUnitaryCols`), there exists `Q : Matrix.unitaryGroup (Fin k) 𝕜` such that
`(P - P_star * Qᴴ).matrixFrobNorm ^ 2 ≤ 2 * sinThetaFrobenius(ran P, ran P_star) ^ 2`. -/
theorem exists_unitaryGroup_matrixFrobNorm_sub_sq_le_two_mul_sinThetaFrobenius_sq
    {m : Type*} [Fintype m] {k : ℕ} {P P_star : Matrix m (Fin k) 𝕜}
    (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols) :
    ∃ Q : Matrix.unitaryGroup (Fin k) 𝕜,
      (P - P_star * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ).matrixFrobNorm ^ 2 ≤
        2 * ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
          (LinearMap.range P_star.toEuclideanLin)) ^ 2 := by
  obtain ⟨Q, hQ⟩ := exists_unitaryGroup_matrixFrobNorm_sub_mul_conjTranspose_sq_eq hP hP_star
  refine ⟨Q, hQ.le.trans ?_⟩
  let hu : Orthonormal 𝕜 (fun j : Fin k ↦ P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) 𝕜 j)) :=
    by simpa only [EuclideanSpace.basisFun_apply] using hP.orthonormal_cols
  let hv : Orthonormal 𝕜
      (fun j : Fin k ↦ P_star.toEuclideanLin (EuclideanSpace.basisFun (Fin k) 𝕜 j)) := by
    simpa only [EuclideanSpace.basisFun_apply] using hP_star.orthonormal_cols
  have hspan_u :
      Submodule.span 𝕜 (Set.range
        fun j : Fin k ↦ P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) 𝕜 j)) =
        LinearMap.range P.toEuclideanLin := by
    simpa only [EuclideanSpace.basisFun_apply] using span_cols_eq_range_toEuclideanLin P
  have hspan_v :
      Submodule.span 𝕜 (Set.range
        fun j : Fin k ↦ P_star.toEuclideanLin (EuclideanSpace.basisFun (Fin k) 𝕜 j)) =
        LinearMap.range P_star.toEuclideanLin := by
    simpa only [EuclideanSpace.basisFun_apply] using span_cols_eq_range_toEuclideanLin P_star
  have hdim : Module.finrank 𝕜 (LinearMap.range P.toEuclideanLin) =
      Module.finrank 𝕜 (LinearMap.range P_star.toEuclideanLin) := by
    rw [hP.finrank_range_toEuclideanLin, hP_star.finrank_range_toEuclideanLin]
  rw [(LinearMap.range P.toEuclideanLin).sinThetaFrobenius_comm
      (LinearMap.range P_star.toEuclideanLin) hdim,
    Submodule.sq_sinThetaFrobenius_eq_sinThetaSq_of_orthonormal _ _ hu hv hspan_u hspan_v,
    TauCeti.sinThetaSq_def, Fintype.card_fin,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ 1 - TauCeti.cosPrincipalAngles hu hv i ^ 2) k,
    hu.principalCosines_eq_cosPrincipalAngles hv hspan_u hspan_v]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) zero_le_two
  nlinarith [TauCeti.cosPrincipalAngles_nonneg hu hv i, TauCeti.cosPrincipalAngles_le_one hu hv i]

/-- **Procrustes Frobenius sine upper bound (unsquared form).**
For unitary-column frames `P, P_star : Matrix m (Fin k) 𝕜`, there exists
`Q : Matrix.unitaryGroup (Fin k) 𝕜` such that
`(P - P_star * Qᴴ).matrixFrobNorm ≤ √2 * sinThetaFrobenius(ran P, ran P_star)`. -/
theorem exists_unitaryGroup_matrixFrobNorm_sub_le_sqrt_two_mul_sinThetaFrobenius
    {m : Type*} [Fintype m] {k : ℕ} {P P_star : Matrix m (Fin k) 𝕜}
    (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols) :
    ∃ Q : Matrix.unitaryGroup (Fin k) 𝕜,
      (P - P_star * (Q : Matrix (Fin k) (Fin k) 𝕜)ᴴ).matrixFrobNorm ≤
        Real.sqrt 2 * (LinearMap.range P.toEuclideanLin).sinThetaFrobenius
          (LinearMap.range P_star.toEuclideanLin) := by
  obtain ⟨Q, hQ⟩ :=
    exists_unitaryGroup_matrixFrobNorm_sub_sq_le_two_mul_sinThetaFrobenius_sq hP hP_star
  refine ⟨Q, (sq_le_sq₀ (matrixFrobNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Submodule.sinThetaFrobenius_nonneg _ _))).mp ?_⟩
  rwa [mul_pow, Real.sq_sqrt zero_le_two]

/-- **Procrustes lower bound over all unitary alignments.**
For unitary-column frames `P, P_star : Matrix m (Fin k) 𝕜` and every
`R : Matrix.unitaryGroup (Fin k) 𝕜`,
`sinThetaFrobenius(ran P, ran P_star) ^ 2 ≤ (P - P_star * Rᴴ).matrixFrobNorm ^ 2`. -/
theorem sinThetaFrobenius_sq_le_matrixFrobNorm_sub_mul_conjTranspose_sq
    {m : Type*} [Fintype m] {k : ℕ} {P P_star : Matrix m (Fin k) 𝕜}
    (hP : P.IsUnitaryCols) (hP_star : P_star.IsUnitaryCols) (R : Matrix.unitaryGroup (Fin k) 𝕜) :
    ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
      (LinearMap.range P_star.toEuclideanLin)) ^ 2 ≤
      (P - P_star * (R : Matrix (Fin k) (Fin k) 𝕜)ᴴ).matrixFrobNorm ^ 2 := by
  let e := EuclideanSpace.basisFun (Fin k) 𝕜
  let u : Fin k → EuclideanSpace 𝕜 m := fun j ↦ P.toEuclideanLin (e j)
  let v : Fin k → EuclideanSpace 𝕜 m := fun j ↦ P_star.toEuclideanLin (e j)
  let w : Fin k → EuclideanSpace 𝕜 m :=
    fun j ↦ (P_star * (R : Matrix (Fin k) (Fin k) 𝕜)ᴴ).toEuclideanLin (e j)
  have hu : Orthonormal 𝕜 u := by
    simpa only [u, e, EuclideanSpace.basisFun_apply] using hP.orthonormal_cols
  have hv : Orthonormal 𝕜 v := by
    simpa only [v, e, EuclideanSpace.basisFun_apply] using hP_star.orthonormal_cols
  have hPR : (P_star * (R : Matrix (Fin k) (Fin k) 𝕜)ᴴ).IsUnitaryCols :=
    hP_star.mul (IsUnitaryCols.of_mem_unitaryGroup (star R).property)
  have hw : Orthonormal 𝕜 w := by
    simpa only [w, e, EuclideanSpace.basisFun_apply] using hPR.orthonormal_cols
  have hspan_u : Submodule.span 𝕜 (Set.range u) = LinearMap.range P.toEuclideanLin := by
    simpa only [u, e, EuclideanSpace.basisFun_apply] using span_cols_eq_range_toEuclideanLin P
  have hspan_v : Submodule.span 𝕜 (Set.range v) = LinearMap.range P_star.toEuclideanLin := by
    simpa only [v, e, EuclideanSpace.basisFun_apply] using
      span_cols_eq_range_toEuclideanLin P_star
  have hwv : ∀ j, w j ∈ Submodule.span 𝕜 (Set.range v) := fun j ↦ by
    rw [hspan_v]
    refine ⟨(R : Matrix (Fin k) (Fin k) 𝕜)ᴴ.toEuclideanLin (e j), ?_⟩
    have hmul := toLpLin_mul (p := 2) (q := 2) (r := 2) P_star (R : Matrix (Fin k) (Fin k) 𝕜)ᴴ
    dsimp only [w]
    rw [hmul, LinearMap.comp_apply]
  have hdim : Module.finrank 𝕜 (LinearMap.range P.toEuclideanLin) =
      Module.finrank 𝕜 (LinearMap.range P_star.toEuclideanLin) := by
    rw [hP.finrank_range_toEuclideanLin, hP_star.finrank_range_toEuclideanLin]
  calc ((LinearMap.range P.toEuclideanLin).sinThetaFrobenius
          (LinearMap.range P_star.toEuclideanLin)) ^ 2
      = TauCeti.sinThetaSq hu hv := by
        rw [(LinearMap.range P.toEuclideanLin).sinThetaFrobenius_comm
            (LinearMap.range P_star.toEuclideanLin) hdim,
          Submodule.sq_sinThetaFrobenius_eq_sinThetaSq_of_orthonormal _ _ hu hv hspan_u hspan_v]
    _ ≤ 2 * ∑ i ∈ Finset.range (Fintype.card (Fin k)),
          (1 - TauCeti.cosPrincipalAngles hu hv i) := by
        rw [TauCeti.sinThetaSq_def, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ by
          nlinarith [TauCeti.cosPrincipalAngles_nonneg hu hv i,
            TauCeti.cosPrincipalAngles_le_one hu hv i]
    _ ≤ ∑ j : Fin k, ‖w j - u j‖ ^ 2 :=
        TauCeti.two_mul_sum_one_sub_cosPrincipalAngles_le_sum_norm_sub_sq hu hv hw hwv
    _ = (P - P_star * (R : Matrix (Fin k) (Fin k) 𝕜)ᴴ).matrixFrobNorm ^ 2 := by
        rw [matrixFrobNorm_sq_eq_sum_norm_toEuclideanLin_basisFun_sq]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_sub, norm_sub_rev]; rfl

end ProcrustesAlignment

/-! ### 3. Concrete `Fin 2` `ℂ` Sharpness Witness -/

section FinTwoComplexWitness

/-- **Sharpness and attainment of Li's unitary polar bound on `Matrix (Fin 2) (Fin 2) ℂ`.**
For `A = 1` and the `90°` complex phase perturbation `B = diagonal ![1, Complex.I]`, the unitary
polar factors `U = 1` and `V = diagonal ![1, Complex.I]` with `Λ₁ = Λ₂ = 1` satisfy
`0 < (A - B).matrixFrobNorm` (`= √2`) and attain exact equality
`(σ_min(A) + σ_min(B)) * (U - V).matrixFrobNorm = 2 * √2 = 2 * (A - B).matrixFrobNorm`
in `Matrix.mul_matrixFrobNorm_unitary_sub_le_two_mul_matrixFrobNorm_sub`. -/
theorem li_unitary_polar_perturbation_sharp_fin_two_complex :
    ∃ (A B Λ₁ Λ₂ : Matrix (Fin 2) (Fin 2) ℂ) (U V : Matrix.unitaryGroup (Fin 2) ℂ),
      A = 1 ∧ B = diagonal ![1, Complex.I] ∧
      Λ₁.PosSemidef ∧ Λ₂.PosSemidef ∧
      A = (U : Matrix (Fin 2) (Fin 2) ℂ) * Λ₁ ∧
      B = (V : Matrix (Fin 2) (Fin 2) ℂ) * Λ₂ ∧
      0 < (A - B).matrixFrobNorm ∧
      ((toEuclideanLin A).singularValues (Fintype.card (Fin 2) - 1) +
          (toEuclideanLin B).singularValues (Fintype.card (Fin 2) - 1)) *
        ((U : Matrix (Fin 2) (Fin 2) ℂ) - (V : Matrix (Fin 2) (Fin 2) ℂ)).matrixFrobNorm =
        2 * Real.sqrt 2 ∧
      2 * (A - B).matrixFrobNorm = 2 * Real.sqrt 2 := by
  let d : Fin 2 → ℂ := ![1, Complex.I]
  have hV_mem : diagonal d ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [d, star_eq_conjTranspose, diagonal_conjTranspose]
  let U : Matrix.unitaryGroup (Fin 2) ℂ := 1
  let V : Matrix.unitaryGroup (Fin 2) ℂ := ⟨diagonal d, hV_mem⟩
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal d
  have hAB_frob : (A - B).matrixFrobNorm = Real.sqrt 2 := by
    rw [matrixFrobNorm_def, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, A, B, d, Matrix.sub_apply, Matrix.one_apply, diagonal_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte,
      Nat.succ_ne_self, Fin.one_eq_zero_iff, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_add, add_zero]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
  have hσ_one : (toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℂ)).singularValues 1 = 1 :=
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
      (1 : Matrix (Fin 2) (Fin 2) ℂ) (fun _ ↦ 1) (fun _ ↦ zero_le_one) antitone_const
      (1 : Matrix.unitaryGroup (Fin 2) ℂ) (1 : Matrix.unitaryGroup (Fin 2) ℂ) (by simp) (1 : Fin 2)
  have hσ_B : (toEuclideanLin B).singularValues 1 = 1 := by
    rw [show B = (V : Matrix (Fin 2) (Fin 2) ℂ) * 1 from (Matrix.mul_one _).symm,
      singularValues_toEuclideanLin_unitary_mul, hσ_one]
  refine ⟨A, B, 1, 1, U, V, rfl, rfl, PosSemidef.one, PosSemidef.one,
    (Matrix.mul_one _).symm, (Matrix.mul_one _).symm, by rw [hAB_frob]; positivity, ?_,
    by rw [hAB_frob]⟩
  rw [show Fintype.card (Fin 2) - 1 = 1 by simp,
    show ((U : Matrix (Fin 2) (Fin 2) ℂ) - V) = A - B from rfl, hAB_frob,
    show A = 1 from rfl, hσ_one, hσ_B]
  ring

end FinTwoComplexWitness

end Matrix
