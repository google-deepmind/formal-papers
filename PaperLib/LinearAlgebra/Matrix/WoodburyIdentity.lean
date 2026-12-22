/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.RCLike.Basic

/-!
# Woodbury Matrix Inversion Identity and Positive-Definite Tikhonov Minimization

General Woodbury matrix inversion over commutative rings and fields, together with symmetric
positive-definite Tikhonov / Gauss–Newton capacitance positivity, Tikhonov Woodbury inversion,
exact quadratic completion of squares, and closed-form global minimizer uniqueness over `ℝ`.
All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Matrix.generalizedTikhonovObjective`: regularized generalized least-squares (Tikhonov /
  Gauss–Newton) quadratic objective functional over `ℝ`.
* `Matrix.tikhonovMinimizer`: closed-form global minimizer of
  `Matrix.generalizedTikhonovObjective` via the dual capacitance inverse.

## Main results

* `Matrix.woodbury_inv`, `Matrix.isUnit_woodbury`, `Matrix.woodbury_inv_eq`:
  general Woodbury matrix inversion identity
  `(A + U * C * V)⁻¹ = A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹`
  together with invertibility of `A + U * C * V` from invertibility of `A`, `C`, and
  `C⁻¹ + V * A⁻¹ * U`.
* `Matrix.posDef_inv_add_smul_transpose_mul`:
  positive definiteness of the Tikhonov normal-equation operator `K⁻¹ + lam⁻¹ • (Fᵀ * F)` when
  `K.PosDef` and `0 < lam`.
* `Matrix.posDef_mul_posDef_mul_transpose_add_smul`:
  positive definiteness of the dual capacitance operator `F * K * Fᵀ + lam • 1` when `K.PosDef`
  and `0 < lam`.
* `Matrix.tikhonov_woodbury_inv`:
  symmetric positive-definite Tikhonov / Gauss–Newton Woodbury identity
  `(K⁻¹ + lam⁻¹ • (Fᵀ * F))⁻¹ = K - K * Fᵀ * (F * K * Fᵀ + lam • 1)⁻¹ * F * K`.
* `Matrix.tikhonov_minimizer_eq`, `Matrix.tikhonov_minimizer_le`, `Matrix.tikhonov_minimizer_lt`,
  `Matrix.tikhonov_minimizer_unique`:
  exact quadratic completion of squares around `Matrix.tikhonovMinimizer` and strict global
  minimizer uniqueness.
* `Matrix.exists_tikhonov_woodbury_witness`:
  concrete `2 × 2` real positive-definite witness evaluating the Tikhonov Woodbury inverse,
  closed-form minimizer, and global minimum value.

## References

* Gene H. Golub and Charles F. Van Loan, *Matrix Computations*, Johns Hopkins University Press,
  2012, `doi:10.56021/9781421407944`.
* William W. Hager, *Updating the Inverse of a Matrix*, SIAM Review (1989),
  `doi:10.1137/1031049`.
* Harold V. Henderson and Shayle R. Searle, *On Deriving the Inverse of a Sum of Matrices*,
  SIAM Review (1981), `doi:10.1137/1023004`.
* Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2013, `doi:10.1017/cbo9781139020411`, `ISBN 978-0-521-54823-6`.
* Nicholas Krämer, Philipp Hennig, *Linear-Time Probabilistic Solutions of Boundary Value
  Problems*, arXiv:2106.07761 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. General Woodbury matrix inversion identity -/

section WoodburyGeneral

variable {m k R : Type*} [CommRing R] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- **General Woodbury matrix inversion identity**: over any commutative ring `R` (and in
particular any field), if `A`, `C`, and the capacitance matrix `C⁻¹ + V * A⁻¹ * U` are invertible,
then `A + U * C * V` is invertible and
`(A + U * C * V)⁻¹ = A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹`. -/
theorem woodbury_inv {A : Matrix m m R} (U : Matrix m k R) {C : Matrix k k R} (V : Matrix k m R)
    (hA : IsUnit A) (hC : IsUnit C) (hCap : IsUnit (C⁻¹ + V * A⁻¹ * U)) :
    IsUnit (A + U * C * V) ∧
      (A + U * C * V)⁻¹ = A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹ := by
  have hAdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  have hCdet : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hC
  have hCapdet : IsUnit (C⁻¹ + V * A⁻¹ * U).det := (isUnit_iff_isUnit_det _).mp hCap
  set D : Matrix k k R := (C⁻¹ + V * A⁻¹ * U)⁻¹
  set W : Matrix m m R := A⁻¹ - A⁻¹ * U * D * V * A⁻¹
  have hCD : (C⁻¹ + V * A⁻¹ * U) * D = 1 := mul_nonsing_inv _ hCapdet
  have hfac : U + U * C * V * A⁻¹ * U = U * C * (C⁻¹ + V * A⁻¹ * U) := by
    calc U + U * C * V * A⁻¹ * U
        = U * (C * C⁻¹) + U * C * V * A⁻¹ * U := by rw [mul_nonsing_inv C hCdet, Matrix.mul_one]
      _ = U * C * (C⁻¹ + V * A⁻¹ * U) := by simp only [Matrix.mul_add, Matrix.mul_assoc]
  have hterm : U * D * V * A⁻¹ + U * C * V * A⁻¹ * U * D * V * A⁻¹ = U * C * V * A⁻¹ := by
    calc U * D * V * A⁻¹ + U * C * V * A⁻¹ * U * D * V * A⁻¹
        = (U + U * C * V * A⁻¹ * U) * D * V * A⁻¹ := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = U * C * ((C⁻¹ + V * A⁻¹ * U) * D) * V * A⁻¹ := by
          rw [hfac]; simp only [Matrix.mul_assoc]
      _ = U * C * V * A⁻¹ := by rw [hCD, Matrix.mul_one]
  have hAinv : A * (A⁻¹ * U * D * V * A⁻¹) = U * D * V * A⁻¹ := by
    calc A * (A⁻¹ * U * D * V * A⁻¹)
        = (A * A⁻¹) * U * D * V * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = U * D * V * A⁻¹ := by rw [mul_nonsing_inv A hAdet, Matrix.one_mul]
  have hmul : (A + U * C * V) * W = 1 := by
    calc (A + U * C * V) * (A⁻¹ - A⁻¹ * U * D * V * A⁻¹)
        = A * A⁻¹ + U * C * V * A⁻¹ -
            (A * (A⁻¹ * U * D * V * A⁻¹) + U * C * V * (A⁻¹ * U * D * V * A⁻¹)) := by
          simp only [Matrix.add_mul, Matrix.mul_sub]
      _ = 1 + U * C * V * A⁻¹ - (U * D * V * A⁻¹ + U * C * V * A⁻¹ * U * D * V * A⁻¹) := by
          rw [mul_nonsing_inv A hAdet, hAinv]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hterm, add_sub_cancel_right]
  refine ⟨?_, inv_eq_right_inv hmul⟩
  have hdet := congrArg Matrix.det hmul
  rw [det_mul, det_one] at hdet
  exact (isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one _ hdet)

/-- Invertibility of `A + U * C * V` from invertibility of `A`, `C`, and `C⁻¹ + V * A⁻¹ * U`. -/
theorem isUnit_woodbury {A : Matrix m m R} (U : Matrix m k R) {C : Matrix k k R} (V : Matrix k m R)
    (hA : IsUnit A) (hC : IsUnit C) (hCap : IsUnit (C⁻¹ + V * A⁻¹ * U)) :
    IsUnit (A + U * C * V) :=
  (woodbury_inv U V hA hC hCap).1

/-- Formula projection of `Matrix.woodbury_inv`. -/
theorem woodbury_inv_eq {A : Matrix m m R} (U : Matrix m k R) {C : Matrix k k R} (V : Matrix k m R)
    (hA : IsUnit A) (hC : IsUnit C) (hCap : IsUnit (C⁻¹ + V * A⁻¹ * U)) :
    (A + U * C * V)⁻¹ = A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹ :=
  (woodbury_inv U V hA hC hCap).2

end WoodburyGeneral

/-! ### 2. Positive-definite Tikhonov operators and Woodbury identity -/

section TikhonovPosDef

open scoped ComplexOrder

/-- If `K` is real symmetric positive definite and `0 < lam`, then `K⁻¹ + lam⁻¹ • (Fᵀ * F)` is
positive definite. -/
theorem posDef_inv_add_smul_transpose_mul {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]
    {K : Matrix m m ℝ} (hK : K.PosDef) (F : Matrix k m ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (K⁻¹ + lam⁻¹ • (Fᵀ * F)).PosDef := by
  have hFtF : (Fᵀ * F).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      posSemidef_conjTranspose_mul_self F
  exact hK.inv.add_posSemidef (PosSemidef.smul hFtF (inv_nonneg.mpr hlam.le))

/-- If `K` is real symmetric positive definite and `0 < lam`, then `F * K * Fᵀ + lam • 1` is
positive definite. -/
theorem posDef_mul_posDef_mul_transpose_add_smul {m k : Type*} [Fintype m] [Finite k]
    [DecidableEq k] {K : Matrix m m ℝ} (hK : K.PosDef) (F : Matrix k m ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    (F * K * Fᵀ + lam • (1 : Matrix k k ℝ)).PosDef := by
  have := Fintype.ofFinite k
  have hgram : (F * K * Fᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hK.posSemidef.mul_mul_conjTranspose_same F
  exact PosDef.posSemidef_add hgram (PosDef.one.smul hlam)

/-- **Symmetric positive-definite Tikhonov / Gauss–Newton Woodbury identity**: for real symmetric
positive-definite `K` and `0 < lam`,
`(K⁻¹ + lam⁻¹ • (Fᵀ * F))⁻¹ = K - K * Fᵀ * (F * K * Fᵀ + lam • 1)⁻¹ * F * K`. -/
theorem tikhonov_woodbury_inv {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
    {K : Matrix m m ℝ} (hK : K.PosDef) (F : Matrix k m ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (K⁻¹ + lam⁻¹ • (Fᵀ * F))⁻¹ =
      K - K * Fᵀ * (F * K * Fᵀ + lam • (1 : Matrix k k ℝ))⁻¹ * F * K := by
  have hKinvK : (K⁻¹)⁻¹ = K := by
    have := hK.isUnit.invertible
    exact inv_inv_of_invertible K
  have hC : IsUnit (lam⁻¹ • (1 : Matrix k k ℝ)) :=
    (PosDef.one.smul (inv_pos.mpr hlam)).isUnit
  have hCinv : (lam⁻¹ • (1 : Matrix k k ℝ))⁻¹ = lam • (1 : Matrix k k ℝ) :=
    inv_eq_right_inv (by simp [smul_smul, hlam.ne'])
  have hmul : Fᵀ * (lam⁻¹ • (1 : Matrix k k ℝ)) * F = lam⁻¹ • (Fᵀ * F) := by
    simp [Matrix.mul_smul, Matrix.smul_mul]
  have hCap : IsUnit ((lam⁻¹ • (1 : Matrix k k ℝ))⁻¹ + F * (K⁻¹)⁻¹ * Fᵀ) := by
    rw [hCinv, hKinvK, add_comm]
    exact (posDef_mul_posDef_mul_transpose_add_smul hK F hlam).isUnit
  have hW := woodbury_inv_eq Fᵀ F hK.inv.isUnit hC hCap
  rw [hmul, hKinvK, hCinv, add_comm (lam • (1 : Matrix k k ℝ)) (F * K * Fᵀ)] at hW
  exact hW

end TikhonovPosDef

/-! ### 3. Regularized least-squares objective and closed-form minimizer -/

section TikhonovObjectiveDefs

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k]

/-- Regularized generalized least-squares (Tikhonov / Gauss–Newton) objective functional
`(1 / 2) * ((x - m₀) ⬝ᵥ (K⁻¹ *ᵥ (x - m₀))) + (1 / (2 * lam)) * ((F *ᵥ x + b) ⬝ᵥ (F *ᵥ x + b))`. -/
@[expose] noncomputable def generalizedTikhonovObjective (K : Matrix m m ℝ) (m₀ : m → ℝ)
    (F : Matrix k m ℝ) (b : k → ℝ) (lam : ℝ) (x : m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((x - m₀) ⬝ᵥ (K⁻¹ *ᵥ (x - m₀))) +
    (1 / (2 * lam)) * ((F *ᵥ x + b) ⬝ᵥ (F *ᵥ x + b))

/-- Definitional equation for `Matrix.generalizedTikhonovObjective`. -/
theorem generalizedTikhonovObjective_def (K : Matrix m m ℝ) (m₀ : m → ℝ) (F : Matrix k m ℝ)
    (b : k → ℝ) (lam : ℝ) :
    generalizedTikhonovObjective K m₀ F b lam = fun x ↦
      (1 / 2 : ℝ) * ((x - m₀) ⬝ᵥ (K⁻¹ *ᵥ (x - m₀))) +
        (1 / (2 * lam)) * ((F *ᵥ x + b) ⬝ᵥ (F *ᵥ x + b)) :=
  rfl

/-- Evaluation equation for `Matrix.generalizedTikhonovObjective`. -/
@[simp, grind =]
theorem generalizedTikhonovObjective_apply (K : Matrix m m ℝ) (m₀ : m → ℝ) (F : Matrix k m ℝ)
    (b : k → ℝ) (lam : ℝ) (x : m → ℝ) :
    generalizedTikhonovObjective K m₀ F b lam x =
      (1 / 2 : ℝ) * ((x - m₀) ⬝ᵥ (K⁻¹ *ᵥ (x - m₀))) +
        (1 / (2 * lam)) * ((F *ᵥ x + b) ⬝ᵥ (F *ᵥ x + b)) :=
  rfl

end TikhonovObjectiveDefs

section TikhonovMinimizerDefs

variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]

/-- Closed-form global minimizer `m₀ - K *ᵥ (Fᵀ *ᵥ ((F * K * Fᵀ + lam • 1)⁻¹ *ᵥ (F *ᵥ m₀ + b)))`
of `Matrix.generalizedTikhonovObjective`. -/
@[expose] noncomputable def tikhonovMinimizer (K : Matrix m m ℝ) (m₀ : m → ℝ) (F : Matrix k m ℝ)
    (b : k → ℝ) (lam : ℝ) : m → ℝ :=
  m₀ - K *ᵥ (Fᵀ *ᵥ ((F * K * Fᵀ + lam • (1 : Matrix k k ℝ))⁻¹ *ᵥ (F *ᵥ m₀ + b)))

/-- Definitional equation for `Matrix.tikhonovMinimizer`. -/
theorem tikhonovMinimizer_def (K : Matrix m m ℝ) (m₀ : m → ℝ) (F : Matrix k m ℝ) (b : k → ℝ)
    (lam : ℝ) :
    tikhonovMinimizer K m₀ F b lam =
      m₀ - K *ᵥ (Fᵀ *ᵥ ((F * K * Fᵀ + lam • (1 : Matrix k k ℝ))⁻¹ *ᵥ (F *ᵥ m₀ + b))) :=
  rfl

/-- Coordinate application equation for `Matrix.tikhonovMinimizer`. -/
@[simp, grind =]
theorem tikhonovMinimizer_apply (K : Matrix m m ℝ) (m₀ : m → ℝ) (F : Matrix k m ℝ) (b : k → ℝ)
    (lam : ℝ) (i : m) :
    tikhonovMinimizer K m₀ F b lam i =
      (m₀ - K *ᵥ (Fᵀ *ᵥ ((F * K * Fᵀ + lam • (1 : Matrix k k ℝ))⁻¹ *ᵥ (F *ᵥ m₀ + b)))) i :=
  rfl

end TikhonovMinimizerDefs

section TikhonovMinimization

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

private theorem symm_quad_expand {n : Type*} [Fintype n] (M : Matrix n n ℝ) (hM : Mᵀ = M)
    (u v : n → ℝ) :
    (u + v) ⬝ᵥ (M *ᵥ (u + v)) =
      u ⬝ᵥ (M *ᵥ u) + 2 * (v ⬝ᵥ (M *ᵥ u)) + v ⬝ᵥ (M *ᵥ v) := by
  have hcross : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    calc u ⬝ᵥ (M *ᵥ v) = (u ᵥ* M) ⬝ᵥ v := dotProduct_mulVec u M v
      _ = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [mulVec_transpose]
      _ = (M *ᵥ u) ⬝ᵥ v := by rw [hM]
      _ = v ⬝ᵥ (M *ᵥ u) := dotProduct_comm _ _
  calc (u + v) ⬝ᵥ (M *ᵥ (u + v))
      = (u + v) ⬝ᵥ (M *ᵥ u + M *ᵥ v) := by rw [mulVec_add]
    _ = u ⬝ᵥ (M *ᵥ u) + u ⬝ᵥ (M *ᵥ v) + (v ⬝ᵥ (M *ᵥ u) + v ⬝ᵥ (M *ᵥ v)) := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add]
    _ = u ⬝ᵥ (M *ᵥ u) + 2 * (v ⬝ᵥ (M *ᵥ u)) + v ⬝ᵥ (M *ᵥ v) := by rw [hcross]; ring

private theorem dotProduct_add_expand {n : Type*} [Fintype n] (p q : n → ℝ) :
    (p + q) ⬝ᵥ (p + q) = p ⬝ᵥ p + 2 * (q ⬝ᵥ p) + q ⬝ᵥ q := by
  calc (p + q) ⬝ᵥ (p + q)
      = p ⬝ᵥ p + p ⬝ᵥ q + (q ⬝ᵥ p + q ⬝ᵥ q) := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add]
    _ = p ⬝ᵥ p + 2 * (q ⬝ᵥ p) + q ⬝ᵥ q := by rw [dotProduct_comm p q]; ring

/-- **Exact quadratic completion-of-squares identity** for `Matrix.generalizedTikhonovObjective`
around `Matrix.tikhonovMinimizer`: for real symmetric positive-definite `K` and `0 < lam`,
`generalizedTikhonovObjective K m₀ F b lam x` decomposes into its value at
`tikhonovMinimizer K m₀ F b lam` plus
`(1 / 2) * ((x - x⋆) ⬝ᵥ ((K⁻¹ + lam⁻¹ • (Fᵀ * F)) *ᵥ (x - x⋆)))`. -/
theorem tikhonov_minimizer_eq {K : Matrix m m ℝ} (hK : K.PosDef) (m₀ : m → ℝ)
    (F : Matrix k m ℝ) (b : k → ℝ) {lam : ℝ} (hlam : 0 < lam) (x : m → ℝ) :
    generalizedTikhonovObjective K m₀ F b lam x =
      generalizedTikhonovObjective K m₀ F b lam (tikhonovMinimizer K m₀ F b lam) +
        (1 / 2 : ℝ) * ((x - tikhonovMinimizer K m₀ F b lam) ⬝ᵥ
          ((K⁻¹ + lam⁻¹ • (Fᵀ * F)) *ᵥ (x - tikhonovMinimizer K m₀ F b lam))) := by
  -- Step 1: Set up the dual capacitance matrix `S`, residual `r₀`, dual vector `w`, and offset `d`.
  set S : Matrix k k ℝ := F * K * Fᵀ + lam • (1 : Matrix k k ℝ)
  set xstar : m → ℝ := tikhonovMinimizer K m₀ F b lam
  set d : m → ℝ := x - xstar
  set r₀ : k → ℝ := F *ᵥ m₀ + b
  set w : k → ℝ := S⁻¹ *ᵥ r₀
  have hS : S.PosDef := posDef_mul_posDef_mul_transpose_add_smul hK F hlam
  have hSdet : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hS.isUnit
  have hKdet : IsUnit K.det := (isUnit_iff_isUnit_det K).mp hK.isUnit
  have hKinvSymm : (K⁻¹)ᵀ = K⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hK.inv.isHermitian.eq
  have hx_sub_m₀ : x - m₀ = (xstar - m₀) + d := by
    dsimp [d]; abel
  have hFx_add_b : F *ᵥ x + b = (F *ᵥ xstar + b) + F *ᵥ d := by
    have hx : x = xstar + d := by dsimp [d]; abel
    rw [hx, mulVec_add]; abel
  -- Step 2: Evaluate the optimality relations `K⁻¹ (x⋆ - m₀) = -Fᵀ w` and `F x⋆ + b = λ w`.
  have hxstar_sub : xstar - m₀ = -(K *ᵥ (Fᵀ *ᵥ w)) := by
    simp [xstar, tikhonovMinimizer_def, w, r₀, S, sub_eq_add_neg]
  have hKinv_xstar : K⁻¹ *ᵥ (xstar - m₀) = -(Fᵀ *ᵥ w) := by
    rw [hxstar_sub, mulVec_neg, mulVec_mulVec, nonsing_inv_mul K hKdet, one_mulVec]
  have hFxstar_add : F *ᵥ xstar + b = lam • w := by
    have hFKFt : (F * K * Fᵀ) *ᵥ w = r₀ - lam • w := by
      have hSw : S *ᵥ w = r₀ := by
        dsimp [w]; rw [mulVec_mulVec, mul_nonsing_inv S hSdet, one_mulVec]
      have hsplit : S *ᵥ w = (F * K * Fᵀ) *ᵥ w + lam • w := by
        simp [S, add_mulVec, smul_mulVec]
      rw [hSw] at hsplit
      exact eq_sub_of_add_eq hsplit.symm
    calc F *ᵥ xstar + b
        = F *ᵥ (m₀ - K *ᵥ (Fᵀ *ᵥ w)) + b := rfl
      _ = (F *ᵥ m₀ + b) - F *ᵥ (K *ᵥ (Fᵀ *ᵥ w)) := by rw [mulVec_sub]; abel
      _ = r₀ - (F * K * Fᵀ) *ᵥ w := by simp [r₀, mulVec_mulVec, Matrix.mul_assoc]
      _ = r₀ - (r₀ - lam • w) := by rw [hFKFt]
      _ = lam • w := sub_sub_cancel _ _
  -- Step 3: Show the first-order cross term vanishes and group the quadratic remainder.
  have hgrad : d ⬝ᵥ (K⁻¹ *ᵥ (xstar - m₀)) + lam⁻¹ * ((F *ᵥ d) ⬝ᵥ (F *ᵥ xstar + b)) = 0 := by
    have hdotF : (F *ᵥ d) ⬝ᵥ w = d ⬝ᵥ (Fᵀ *ᵥ w) := by
      calc (F *ᵥ d) ⬝ᵥ w = w ⬝ᵥ (F *ᵥ d) := dotProduct_comm _ _
        _ = (w ᵥ* F) ⬝ᵥ d := dotProduct_mulVec w F d
        _ = (Fᵀ *ᵥ w) ⬝ᵥ d := by rw [mulVec_transpose]
        _ = d ⬝ᵥ (Fᵀ *ᵥ w) := dotProduct_comm _ _
    rw [hKinv_xstar, hFxstar_add, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul, hdotF, neg_add_cancel]
  have hquadF : (F *ᵥ d) ⬝ᵥ (F *ᵥ d) = d ⬝ᵥ ((Fᵀ * F) *ᵥ d) := by
    calc (F *ᵥ d) ⬝ᵥ (F *ᵥ d) = ((F *ᵥ d) ᵥ* F) ⬝ᵥ d := dotProduct_mulVec _ F d
      _ = (Fᵀ *ᵥ (F *ᵥ d)) ⬝ᵥ d := by rw [mulVec_transpose]
      _ = d ⬝ᵥ ((Fᵀ * F) *ᵥ d) := by rw [mulVec_mulVec, dotProduct_comm]
  have hquadH :
      d ⬝ᵥ ((K⁻¹ + lam⁻¹ • (Fᵀ * F)) *ᵥ d) =
        d ⬝ᵥ (K⁻¹ *ᵥ d) + lam⁻¹ * ((F *ᵥ d) ⬝ᵥ (F *ᵥ d)) := by
    rw [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, hquadF]
  have hdiv : (1 / (2 * lam) : ℝ) = (1 / 2 : ℝ) * lam⁻¹ := by
    rw [one_div, mul_inv, ← one_div]
  rw [generalizedTikhonovObjective_apply, generalizedTikhonovObjective_apply, hx_sub_m₀,
    hFx_add_b, symm_quad_expand K⁻¹ hKinvSymm, dotProduct_add_expand, hdiv, hquadH]
  calc (1 / 2 : ℝ) * ((xstar - m₀) ⬝ᵥ (K⁻¹ *ᵥ (xstar - m₀)) +
          2 * (d ⬝ᵥ (K⁻¹ *ᵥ (xstar - m₀))) + d ⬝ᵥ (K⁻¹ *ᵥ d)) +
        (1 / 2 : ℝ) * lam⁻¹ * ((F *ᵥ xstar + b) ⬝ᵥ (F *ᵥ xstar + b) +
          2 * ((F *ᵥ d) ⬝ᵥ (F *ᵥ xstar + b)) + (F *ᵥ d) ⬝ᵥ (F *ᵥ d))
      = ((1 / 2 : ℝ) * ((xstar - m₀) ⬝ᵥ (K⁻¹ *ᵥ (xstar - m₀))) +
          (1 / 2 : ℝ) * lam⁻¹ * ((F *ᵥ xstar + b) ⬝ᵥ (F *ᵥ xstar + b))) +
        (d ⬝ᵥ (K⁻¹ *ᵥ (xstar - m₀)) + lam⁻¹ * ((F *ᵥ d) ⬝ᵥ (F *ᵥ xstar + b))) +
        (1 / 2 : ℝ) * (d ⬝ᵥ (K⁻¹ *ᵥ d) + lam⁻¹ * ((F *ᵥ d) ⬝ᵥ (F *ᵥ d))) := by ring
    _ = (1 / 2 : ℝ) * ((xstar - m₀) ⬝ᵥ (K⁻¹ *ᵥ (xstar - m₀))) +
          (1 / 2 : ℝ) * lam⁻¹ * ((F *ᵥ xstar + b) ⬝ᵥ (F *ᵥ xstar + b)) +
          (1 / 2 : ℝ) * (d ⬝ᵥ (K⁻¹ *ᵥ d) + lam⁻¹ * ((F *ᵥ d) ⬝ᵥ (F *ᵥ d))) := by
        rw [hgrad, add_zero]

/-- Global optimality of `Matrix.tikhonovMinimizer`: for all `x`,
`generalizedTikhonovObjective K m₀ F b lam (tikhonovMinimizer K m₀ F b lam)` is at most
`generalizedTikhonovObjective K m₀ F b lam x`. -/
theorem tikhonov_minimizer_le {K : Matrix m m ℝ} (hK : K.PosDef) (m₀ : m → ℝ)
    (F : Matrix k m ℝ) (b : k → ℝ) {lam : ℝ} (hlam : 0 < lam) (x : m → ℝ) :
    generalizedTikhonovObjective K m₀ F b lam (tikhonovMinimizer K m₀ F b lam) ≤
      generalizedTikhonovObjective K m₀ F b lam x := by
  have hH : (K⁻¹ + lam⁻¹ • (Fᵀ * F)).PosDef := posDef_inv_add_smul_transpose_mul hK F hlam
  have hquad : 0 ≤ (x - tikhonovMinimizer K m₀ F b lam) ⬝ᵥ
      ((K⁻¹ + lam⁻¹ • (Fᵀ * F)) *ᵥ (x - tikhonovMinimizer K m₀ F b lam)) := by
    simpa only [star_trivial] using
      PosSemidef.dotProduct_mulVec_nonneg hH.posSemidef (x - tikhonovMinimizer K m₀ F b lam)
  rw [tikhonov_minimizer_eq hK m₀ F b hlam x]
  linarith

/-- Strict global optimality of `Matrix.tikhonovMinimizer`: for every
`x ≠ tikhonovMinimizer K m₀ F b lam`,
`generalizedTikhonovObjective K m₀ F b lam (tikhonovMinimizer K m₀ F b lam)` is strictly
less than `generalizedTikhonovObjective K m₀ F b lam x`. -/
theorem tikhonov_minimizer_lt {K : Matrix m m ℝ} (hK : K.PosDef) (m₀ : m → ℝ)
    (F : Matrix k m ℝ) (b : k → ℝ) {lam : ℝ} (hlam : 0 < lam) {x : m → ℝ}
    (hx : x ≠ tikhonovMinimizer K m₀ F b lam) :
    generalizedTikhonovObjective K m₀ F b lam (tikhonovMinimizer K m₀ F b lam) <
      generalizedTikhonovObjective K m₀ F b lam x := by
  have hH : (K⁻¹ + lam⁻¹ • (Fᵀ * F)).PosDef := posDef_inv_add_smul_transpose_mul hK F hlam
  have hd : x - tikhonovMinimizer K m₀ F b lam ≠ 0 := sub_ne_zero.mpr hx
  have hquad : 0 < (x - tikhonovMinimizer K m₀ F b lam) ⬝ᵥ
      ((K⁻¹ + lam⁻¹ • (Fᵀ * F)) *ᵥ (x - tikhonovMinimizer K m₀ F b lam)) := by
    simpa only [star_trivial] using PosDef.dotProduct_mulVec_pos hH hd
  rw [tikhonov_minimizer_eq hK m₀ F b hlam x]
  linarith

/-- **Unique global minimizer theorem** for `Matrix.generalizedTikhonovObjective`:
`tikhonovMinimizer K m₀ F b lam` achieves the global minimum of
`generalizedTikhonovObjective K m₀ F b lam`, and any `x` with
`generalizedTikhonovObjective K m₀ F b lam x ≤
  generalizedTikhonovObjective K m₀ F b lam (tikhonovMinimizer K m₀ F b lam)`
equals `tikhonovMinimizer K m₀ F b lam`. -/
theorem tikhonov_minimizer_unique {K : Matrix m m ℝ} (hK : K.PosDef) (m₀ : m → ℝ)
    (F : Matrix k m ℝ) (b : k → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (∀ x : m → ℝ,
        generalizedTikhonovObjective K m₀ F b lam (tikhonovMinimizer K m₀ F b lam) ≤
          generalizedTikhonovObjective K m₀ F b lam x) ∧
      (∀ x : m → ℝ,
        generalizedTikhonovObjective K m₀ F b lam x ≤
          generalizedTikhonovObjective K m₀ F b lam (tikhonovMinimizer K m₀ F b lam) →
        x = tikhonovMinimizer K m₀ F b lam) := by
  refine ⟨tikhonov_minimizer_le hK m₀ F b hlam, fun x hle ↦ ?_⟩
  by_contra hne
  exact not_lt_of_ge hle (tikhonov_minimizer_lt hK m₀ F b hlam hne)

end TikhonovMinimization

/-! ### 4. Concrete `2 × 2` positive-definite Tikhonov Woodbury witness -/

section Witness

open scoped ComplexOrder

/-- **Concrete `2 × 2` real positive-definite Tikhonov Woodbury witness**:
for `K = diag(2, 4)`, `F = [[1, 2]]`, `lam = 2`, `m₀ = [1, 0]`, `b = [-3]`, we verify
`(K⁻¹ + lam⁻¹ • (Fᵀ * F))⁻¹ = [[9/5, -4/5], [-4/5, 4/5]]`, closed-form minimizer
`x⋆ = [6/5, 4/5]`, and global minimum value `1/10`. -/
theorem exists_tikhonov_woodbury_witness :
    Nontrivial (Fin 2) ∧
      let K : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 4]
      let F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
      let m₀ : Fin 2 → ℝ := ![1, 0]
      let b : Fin 1 → ℝ := ![-3]
      let lam : ℝ := 2
      K.PosDef ∧
        (K⁻¹ + lam⁻¹ • (Fᵀ * F)).PosDef ∧
        (F * K * Fᵀ + lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef ∧
        (K⁻¹ + lam⁻¹ • (Fᵀ * F))⁻¹ =
          Matrix.of ![![(9 / 5 : ℝ), -(4 / 5 : ℝ)], ![-(4 / 5 : ℝ), (4 / 5 : ℝ)]] ∧
        tikhonovMinimizer K m₀ F b lam = ![(6 / 5 : ℝ), (4 / 5 : ℝ)] ∧
        generalizedTikhonovObjective K m₀ F b lam (tikhonovMinimizer K m₀ F b lam) =
          (1 / 10 : ℝ) := by
  refine ⟨⟨0, 1, by decide⟩, ?_⟩
  set K : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 4]
  set F : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
  set m₀ : Fin 2 → ℝ := ![1, 0]
  set b : Fin 1 → ℝ := ![-3]
  set lam : ℝ := 2
  have hK : K.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hKinv : K⁻¹ = diagonal ![1 / 2, 1 / 4] := inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K]
  have hCap : F * K * Fᵀ + lam • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.of ![![(20 : ℝ)]] := by
    ext i j; fin_cases i; fin_cases j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.transpose_apply, diagonal_apply, Fin.sum_univ_two, F, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, lam, K]
    norm_num
  have hCapInv : (F * K * Fᵀ + lam • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      Matrix.of ![![(1 / 20 : ℝ)]] := by
    rw [hCap]; apply inv_eq_right_inv; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hW := tikhonov_woodbury_inv hK F (by norm_num : (0 : ℝ) < lam)
  have hWinv : (K⁻¹ + lam⁻¹ • (Fᵀ * F))⁻¹ =
      Matrix.of ![![(9 / 5 : ℝ), -(4 / 5 : ℝ)], ![-(4 / 5 : ℝ), (4 / 5 : ℝ)]] := by
    rw [hW, hCapInv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        diagonal_apply, Fin.sum_univ_two, Fin.sum_univ_one, F, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, K] <;> norm_num
  have hmin : tikhonovMinimizer K m₀ F b lam = ![(6 / 5 : ℝ), (4 / 5 : ℝ)] := by
    rw [tikhonovMinimizer_def, hCapInv]
    ext i; fin_cases i <;>
      simp only [Pi.sub_apply, mulVec, dotProduct, Matrix.transpose_apply,
        diagonal_apply, Fin.sum_univ_two, Fin.sum_univ_one, F, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, m₀, b, K] <;> norm_num
  refine ⟨hK, posDef_inv_add_smul_transpose_mul hK F (by norm_num : (0 : ℝ) < lam),
    posDef_mul_posDef_mul_transpose_add_smul hK F (by norm_num : (0 : ℝ) < lam), hWinv, hmin, ?_⟩
  rw [generalizedTikhonovObjective_apply, hmin, hKinv]
  simp only [dotProduct, mulVec, Pi.sub_apply, Pi.add_apply, diagonal_apply,
    Fin.sum_univ_two, Fin.sum_univ_one, F, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, m₀, b, lam]
  norm_num

end Witness

end Matrix
