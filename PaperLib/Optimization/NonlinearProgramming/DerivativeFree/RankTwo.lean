/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Symmetric Coordinate Rank-Two Perturbations and Sherman–Morrison–Woodbury Updates

Coordinate-vector symmetric rank-two matrix perturbations
`E = vecMulVec (Pi.single k 1) w + vecMulVec w (Pi.single k 1)`, their two-column factorization
`U * V` through `Fin 2`, the associated `2 × 2` capacitance matrix and determinant lemma, and the
explicit Sherman–Morrison–Woodbury inverse update formula used in derivative-free quadratic model
and KKT-system maintenance when replacing a single interpolation point.

## Main declarations

* `PaperLib.Optimization.rankTwoSymmPerturb`, `PaperLib.Optimization.rankTwoLeftFactor`,
  `PaperLib.Optimization.rankTwoRightFactor`, `PaperLib.Optimization.isSymm_rankTwoSymmPerturb`,
  `PaperLib.Optimization.rankTwoSymmPerturb_eq_mul`:
  symmetric coordinate rank-two perturbation `e_k wᵀ + w e_kᵀ`, its symmetry, and its `U * V`
  factorization through `Fin 2`.
* `PaperLib.Optimization.smwColA`, `PaperLib.Optimization.smwColB`,
  `PaperLib.Optimization.smwAlpha`, `PaperLib.Optimization.smwQuad`,
  `PaperLib.Optimization.smwTau`, `PaperLib.Optimization.smwDenom`:
  Sherman–Morrison–Woodbury transformed vectors and scalar invariants `α = H k k`,
  `q = w ⬝ᵥ (H *ᵥ w)`, `τ = (H *ᵥ w) k`, and `Δ = (1 + τ)² - α q`.
* `PaperLib.Optimization.smwCapacitance`, `PaperLib.Optimization.det_smwCapacitance`,
  `PaperLib.Optimization.one_add_mul_rankTwoFactors_eq_smwCapacitance`,
  `PaperLib.Optimization.det_add_rankTwoSymmPerturb`,
  `PaperLib.Optimization.isUnit_add_rankTwoSymmPerturb_iff_isUnit_smwDenom`,
  `PaperLib.Optimization.isUnit_add_rankTwoSymmPerturb_iff`:
  the `2 × 2` capacitance matrix `1 + V * H * U`, its determinant `smwDenom H k w`, the matrix
  determinant lemma `(W + E).det = W.det * smwDenom W⁻¹ k w`, and the invertibility equivalence.
* `PaperLib.Optimization.smwRankTwoUpdate`, `PaperLib.Optimization.isSymm_smwRankTwoUpdate`,
  `PaperLib.Optimization.sub_mul_inv_smwCapacitance_mul_eq_smwRankTwoUpdate`,
  `PaperLib.Optimization.inv_add_rankTwoSymmPerturb`,
  `PaperLib.Optimization.mul_smwRankTwoUpdate_eq_one`,
  `PaperLib.Optimization.smwRankTwoUpdate_mul_eq_one`,
  `PaperLib.Optimization.inv_add_rankTwoSymmPerturb_of_mul_eq_one`:
  the explicit analytical rank-two Sherman–Morrison–Woodbury update and two-sided inverse theorems.

## References

* Donghan Wu, Pengcheng Xie, *Parallel Model-Based Derivative-Free Optimization via Rank-Two KKT
  Updates*, arXiv:2607.24813 (2026) (source licensed under CC0 1.0).
-/

public section

open Matrix

namespace PaperLib.Optimization

private lemma finTwo_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

/-! ### Section 1: Coordinate symmetric rank-two perturbation and two-column factorization -/

section Perturbation

variable {α K : Type*} [DecidableEq α] [CommRing K]

/-- Symmetric coordinate rank-two perturbation `e_k wᵀ + w e_kᵀ` modifying row `k` and column `k`
by a vector `w : α → K`. -/
def rankTwoSymmPerturb (k : α) (w : α → K) : Matrix α α K :=
  Matrix.vecMulVec (Pi.single k 1) w + Matrix.vecMulVec w (Pi.single k 1)

theorem rankTwoSymmPerturb_def (k : α) (w : α → K) :
    rankTwoSymmPerturb k w =
      Matrix.vecMulVec (Pi.single k 1) w + Matrix.vecMulVec w (Pi.single k 1) := by rfl

@[simp] theorem rankTwoSymmPerturb_apply (k : α) (w : α → K) (i j : α) :
    rankTwoSymmPerturb k w i j =
      (Pi.single k 1 : α → K) i * w j + w i * (Pi.single k 1 : α → K) j := by rfl

@[simp] theorem rankTwoSymmPerturb_zero (k : α) : rankTwoSymmPerturb k (0 : α → K) = 0 := by
  ext i j; simp

@[simp] theorem transpose_rankTwoSymmPerturb (k : α) (w : α → K) :
    (rankTwoSymmPerturb k w)ᵀ = rankTwoSymmPerturb k w := by
  rw [rankTwoSymmPerturb_def, transpose_add, transpose_vecMulVec, transpose_vecMulVec, add_comm]

/-- The coordinate rank-two perturbation `rankTwoSymmPerturb k w` is symmetric. -/
theorem isSymm_rankTwoSymmPerturb (k : α) (w : α → K) : (rankTwoSymmPerturb k w).IsSymm :=
  transpose_rankTwoSymmPerturb k w

/-- Left `α × 2` factor `U = [e_k | w]` of `rankTwoSymmPerturb k w`. -/
def rankTwoLeftFactor (k : α) (w : α → K) : Matrix α (Fin 2) K :=
  Matrix.of fun i j ↦ if j = 0 then (Pi.single k 1 : α → K) i else w i

theorem rankTwoLeftFactor_def (k : α) (w : α → K) :
    rankTwoLeftFactor k w =
      Matrix.of fun i j ↦ if j = 0 then (Pi.single k 1 : α → K) i else w i := by rfl

@[simp] theorem rankTwoLeftFactor_apply (k : α) (w : α → K) (i : α) (j : Fin 2) :
    rankTwoLeftFactor k w i j = if j = 0 then (Pi.single k 1 : α → K) i else w i := by rfl

/-- Right `2 × α` factor `V = [wᵀ; e_kᵀ]` of `rankTwoSymmPerturb k w`. -/
def rankTwoRightFactor (k : α) (w : α → K) : Matrix (Fin 2) α K :=
  Matrix.of fun i j ↦ if i = 0 then w j else (Pi.single k 1 : α → K) j

theorem rankTwoRightFactor_def (k : α) (w : α → K) :
    rankTwoRightFactor k w =
      Matrix.of fun i j ↦ if i = 0 then w j else (Pi.single k 1 : α → K) j := by rfl

@[simp] theorem rankTwoRightFactor_apply (k : α) (w : α → K) (i : Fin 2) (j : α) :
    rankTwoRightFactor k w i j = if i = 0 then w j else (Pi.single k 1 : α → K) j := by rfl

/-- Two-column factorization `rankTwoSymmPerturb k w = U * V` through `Fin 2`. -/
theorem rankTwoSymmPerturb_eq_mul (k : α) (w : α → K) :
    rankTwoSymmPerturb k w = rankTwoLeftFactor k w * rankTwoRightFactor k w := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]

end Perturbation

/-! ### Section 2: Sherman–Morrison–Woodbury scalars, capacitance matrix, and determinant lemma -/

section SMWCommRingNoDecidableEq

variable {α K : Type*} [Fintype α] [CommRing K]

/-- Transformed perturbation vector `b = H *ᵥ w`. -/
def smwColB (H : Matrix α α K) (w : α → K) : α → K := H.mulVec w

theorem smwColB_def (H : Matrix α α K) (w : α → K) : smwColB H w = H.mulVec w := by rfl

@[simp] theorem smwColB_apply (H : Matrix α α K) (w : α → K) (i : α) :
    smwColB H w i = (H.mulVec w) i := by rfl

@[simp] theorem smwColB_zero (H : Matrix α α K) : smwColB H (0 : α → K) = 0 := by
  simp [smwColB_def]

/-- Quadratic scalar invariant `w ⬝ᵥ (H *ᵥ w)` in the rank-two Sherman–Morrison–Woodbury update. -/
def smwQuad (H : Matrix α α K) (w : α → K) : K := dotProduct w (smwColB H w)

theorem smwQuad_def (H : Matrix α α K) (w : α → K) :
    smwQuad H w = dotProduct w (smwColB H w) := by rfl

@[simp] theorem smwQuad_zero (H : Matrix α α K) : smwQuad H (0 : α → K) = 0 := by
  simp [smwQuad_def]

end SMWCommRingNoDecidableEq

section SMWCommRing

variable {α K : Type*} [Fintype α] [DecidableEq α] [CommRing K]

/-- `k`-th column vector `a = H *ᵥ e_k` of `H`. -/
def smwColA (H : Matrix α α K) (k : α) : α → K := H.mulVec (Pi.single k 1)

theorem smwColA_def (H : Matrix α α K) (k : α) : smwColA H k = H.mulVec (Pi.single k 1) := by rfl

@[simp] theorem smwColA_apply (H : Matrix α α K) (k i : α) : smwColA H k i = H i k := by
  rw [smwColA_def, mulVec_single_one, col_apply]

/-- Diagonal pivot scalar `α = e_k ⬝ᵥ (H *ᵥ e_k) = H k k`. -/
def smwAlpha (H : Matrix α α K) (k : α) : K := dotProduct (Pi.single k 1) (smwColA H k)

theorem smwAlpha_def (H : Matrix α α K) (k : α) :
    smwAlpha H k = dotProduct (Pi.single k 1) (smwColA H k) := by rfl

@[simp] theorem smwAlpha_eq_apply (H : Matrix α α K) (k : α) : smwAlpha H k = H k k := by
  rw [smwAlpha_def, single_dotProduct, one_mul, smwColA_apply]

/-- Cross-product scalar `τ = e_k ⬝ᵥ (H *ᵥ w) = (H *ᵥ w) k`. -/
def smwTau (H : Matrix α α K) (k : α) (w : α → K) : K := dotProduct (Pi.single k 1) (smwColB H w)

theorem smwTau_def (H : Matrix α α K) (k : α) (w : α → K) :
    smwTau H k w = dotProduct (Pi.single k 1) (smwColB H w) := by rfl

@[simp] theorem smwTau_eq_mulVec_apply (H : Matrix α α K) (k : α) (w : α → K) :
    smwTau H k w = (H.mulVec w) k := by
  rw [smwTau_def, single_dotProduct, one_mul, smwColB_apply]

/-- At the zero perturbation vector, the cross-product scalar `smwTau H k 0` vanishes. -/
theorem smwTau_zero (H : Matrix α α K) (k : α) : smwTau H k (0 : α → K) = 0 := by simp

/-- For symmetric `H`, `w ⬝ᵥ smwColA H k` coincides with `smwTau H k w`. -/
theorem dotProduct_smwColA_eq_smwTau {H : Matrix α α K} (hH : H.IsSymm) (k : α) (w : α → K) :
    dotProduct w (smwColA H k) = smwTau H k w := by
  rw [smwColA_def, dotProduct_mulVec, ← hH.eq, vecMul_transpose, hH.eq, dotProduct_single_one,
    smwTau_eq_mulVec_apply]

/-- Sherman–Morrison–Woodbury denominator `(1 + τ)² - α q` of a symmetric coordinate rank-two
perturbation. -/
def smwDenom (H : Matrix α α K) (k : α) (w : α → K) : K :=
  (1 + smwTau H k w) ^ 2 - smwAlpha H k * smwQuad H w

theorem smwDenom_def (H : Matrix α α K) (k : α) (w : α → K) :
    smwDenom H k w = (1 + smwTau H k w) ^ 2 - smwAlpha H k * smwQuad H w := by rfl

@[simp] theorem smwDenom_zero (H : Matrix α α K) (k : α) : smwDenom H k (0 : α → K) = 1 := by
  simp [smwDenom_def]

/-- The `2 × 2` capacitance matrix `[[1 + τ, q], [α, 1 + τ]]` associated with `(H, k, w)`. -/
def smwCapacitance (H : Matrix α α K) (k : α) (w : α → K) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 + smwTau H k w else smwQuad H w)
    else (if j = 0 then smwAlpha H k else 1 + smwTau H k w)

theorem smwCapacitance_def (H : Matrix α α K) (k : α) (w : α → K) :
    smwCapacitance H k w =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 + smwTau H k w else smwQuad H w)
        else (if j = 0 then smwAlpha H k else 1 + smwTau H k w) := by rfl

@[simp] theorem smwCapacitance_apply (H : Matrix α α K) (k : α) (w : α → K) (i j : Fin 2) :
    smwCapacitance H k w i j =
      if i = 0 then (if j = 0 then 1 + smwTau H k w else smwQuad H w)
      else (if j = 0 then smwAlpha H k else 1 + smwTau H k w) := by rfl

/-- The determinant of the `2 × 2` capacitance matrix is `smwDenom H k w`. -/
@[simp] theorem det_smwCapacitance (H : Matrix α α K) (k : α) (w : α → K) :
    (smwCapacitance H k w).det = smwDenom H k w := by
  rw [det_fin_two, smwDenom_def]
  simp only [smwCapacitance_apply, finTwo_one_ne_zero, ↓reduceIte]
  ring

private lemma mul_rankTwoLeftFactor_apply (H : Matrix α α K) (k : α) (w : α → K)
    (i : α) (j : Fin 2) :
    (H * rankTwoLeftFactor k w) i j = if j = 0 then smwColA H k i else smwColB H w i := by
  fin_cases j
  · simp [Matrix.mul_apply, Pi.single_apply]
  · simp [Matrix.mul_apply, mulVec, dotProduct]

private lemma rankTwoRightFactor_mul_apply {H : Matrix α α K} (hH : H.IsSymm) (k : α) (w : α → K)
    (i : Fin 2) (j : α) :
    (rankTwoRightFactor k w * H) i j = if i = 0 then smwColB H w j else smwColA H k j := by
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte, Matrix.mul_apply, rankTwoRightFactor_apply, smwColB_apply,
      mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_comm, ← hH.apply l j]
  · simp [Matrix.mul_apply, Pi.single_apply, hH.apply k j]

/-- For symmetric `H`, `1 + V * H * U` equals the `2 × 2` capacitance matrix
`smwCapacitance H k w`. -/
theorem one_add_mul_rankTwoFactors_eq_smwCapacitance {H : Matrix α α K} (hH : H.IsSymm)
    (k : α) (w : α → K) :
    1 + rankTwoRightFactor k w * H * rankTwoLeftFactor k w = smwCapacitance H k w := by
  rw [Matrix.mul_assoc]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    rw [Matrix.add_apply, Matrix.mul_apply]
  · simp only [Matrix.one_apply_eq, rankTwoRightFactor_apply, ↓reduceIte,
      mul_rankTwoLeftFactor_apply, smwCapacitance_apply]
    rw [← dotProduct_smwColA_eq_smwTau hH k w, dotProduct]
  · simp only [Matrix.one_apply_ne' finTwo_one_ne_zero, zero_add, rankTwoRightFactor_apply,
      ↓reduceIte, mul_rankTwoLeftFactor_apply, finTwo_one_ne_zero, smwCapacitance_apply,
      smwQuad_def, dotProduct, smwColB_apply]
  · simp only [Matrix.one_apply_ne finTwo_one_ne_zero, zero_add, rankTwoRightFactor_apply,
      finTwo_one_ne_zero, ↓reduceIte, mul_rankTwoLeftFactor_apply, smwCapacitance_apply,
      smwAlpha_def, dotProduct]
  · simp only [Matrix.one_apply_eq, rankTwoRightFactor_apply, finTwo_one_ne_zero, ↓reduceIte,
      mul_rankTwoLeftFactor_apply, smwCapacitance_apply, smwTau_def, dotProduct]

/-- **Matrix Determinant Lemma for Coordinate Rank-Two Symmetric Perturbations**: for any
symmetric invertible matrix `W`, `(W + rankTwoSymmPerturb k w).det = W.det * smwDenom W⁻¹ k w`. -/
theorem det_add_rankTwoSymmPerturb {W : Matrix α α K} (hSymm : W.IsSymm) (hW : IsUnit W)
    (k : α) (w : α → K) :
    (W + rankTwoSymmPerturb k w).det = W.det * smwDenom W⁻¹ k w := by
  have hWdet : IsUnit W.det := (isUnit_iff_isUnit_det W).1 hW
  rw [rankTwoSymmPerturb_eq_mul, det_add_mul _ _ hWdet,
    one_add_mul_rankTwoFactors_eq_smwCapacitance hSymm.inv, det_smwCapacitance]

/-- Over a commutative ring, a coordinate rank-two symmetric perturbation of a symmetric unit
matrix `W` is a unit if and only if `smwDenom W⁻¹ k w` is a unit. -/
theorem isUnit_add_rankTwoSymmPerturb_iff_isUnit_smwDenom {W : Matrix α α K}
    (hSymm : W.IsSymm) (hW : IsUnit W) (k : α) (w : α → K) :
    IsUnit (W + rankTwoSymmPerturb k w) ↔ IsUnit (smwDenom W⁻¹ k w) := by
  have hWdet : IsUnit W.det := (isUnit_iff_isUnit_det W).1 hW
  rw [isUnit_iff_isUnit_det, det_add_rankTwoSymmPerturb hSymm hW]
  simp only [IsUnit.mul_iff, hWdet, true_and]

end SMWCommRing

/-! ### Section 3: Sherman–Morrison–Woodbury rank-two inverse update over a field -/

section SMWField

variable {α K : Type*} [Fintype α] [DecidableEq α] [Field K]

/-- Over a field, `W + rankTwoSymmPerturb k w` is invertible if and only if the capacitance
determinant `smwDenom W⁻¹ k w` is nonzero. -/
theorem isUnit_add_rankTwoSymmPerturb_iff {W : Matrix α α K} (hSymm : W.IsSymm) (hW : IsUnit W)
    (k : α) (w : α → K) :
    IsUnit (W + rankTwoSymmPerturb k w) ↔ smwDenom W⁻¹ k w ≠ 0 := by
  rw [isUnit_add_rankTwoSymmPerturb_iff_isUnit_smwDenom hSymm hW, isUnit_iff_ne_zero]

/-- Explicit analytical Sherman–Morrison–Woodbury inverse update for a symmetric coordinate
rank-two perturbation:
`H + Δ⁻¹ • (q • a aᵀ + α • b bᵀ - (1 + τ) • (a bᵀ + b aᵀ))`
with `a = smwColA H k` and `b = smwColB H w`. -/
def smwRankTwoUpdate (H : Matrix α α K) (k : α) (w : α → K) : Matrix α α K :=
  H + (smwDenom H k w)⁻¹ •
    (smwQuad H w • Matrix.vecMulVec (smwColA H k) (smwColA H k) +
      smwAlpha H k • Matrix.vecMulVec (smwColB H w) (smwColB H w) -
      (1 + smwTau H k w) •
        (Matrix.vecMulVec (smwColA H k) (smwColB H w) +
          Matrix.vecMulVec (smwColB H w) (smwColA H k)))

theorem smwRankTwoUpdate_def (H : Matrix α α K) (k : α) (w : α → K) :
    smwRankTwoUpdate H k w =
      H + (smwDenom H k w)⁻¹ •
        (smwQuad H w • Matrix.vecMulVec (smwColA H k) (smwColA H k) +
          smwAlpha H k • Matrix.vecMulVec (smwColB H w) (smwColB H w) -
          (1 + smwTau H k w) •
            (Matrix.vecMulVec (smwColA H k) (smwColB H w) +
              Matrix.vecMulVec (smwColB H w) (smwColA H k))) := by rfl

@[simp] theorem smwRankTwoUpdate_apply (H : Matrix α α K) (k : α) (w : α → K) (i j : α) :
    smwRankTwoUpdate H k w i j =
      H i j + (smwDenom H k w)⁻¹ *
        (smwQuad H w * (H i k * H j k) +
          smwAlpha H k * ((H.mulVec w) i * (H.mulVec w) j) -
          (1 + smwTau H k w) * (H i k * (H.mulVec w) j + (H.mulVec w) i * H j k)) := by
  simp only [smwRankTwoUpdate_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
    vecMulVec_apply, smwColA_apply, smwColB_apply, smul_eq_mul]

@[simp] theorem smwRankTwoUpdate_zero (H : Matrix α α K) (k : α) :
    smwRankTwoUpdate H k (0 : α → K) = H := by ext i j; simp

/-- The Sherman–Morrison–Woodbury rank-two update preserves matrix symmetry. -/
theorem isSymm_smwRankTwoUpdate {H : Matrix α α K} (hH : H.IsSymm) (k : α) (w : α → K) :
    (smwRankTwoUpdate H k w).IsSymm := by
  rw [IsSymm, smwRankTwoUpdate_def, transpose_add, hH.eq, transpose_smul, transpose_sub,
    transpose_add, transpose_smul, transpose_smul, transpose_smul, transpose_add,
    transpose_vecMulVec, transpose_vecMulVec, transpose_vecMulVec, transpose_vecMulVec,
    add_comm (Matrix.vecMulVec (smwColB H w) (smwColA H k))]

private lemma inv_smwCapacitance_apply (H : Matrix α α K) (k : α) (w : α → K)
    (i j : Fin 2) :
    (smwCapacitance H k w)⁻¹ i j = (smwDenom H k w)⁻¹ *
      if i = 0 then (if j = 0 then 1 + smwTau H k w else -smwQuad H w)
      else (if j = 0 then -smwAlpha H k else 1 + smwTau H k w) := by
  rw [inv_def, det_smwCapacitance, Ring.inverse_eq_inv', adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp

/-- Expanding `(smwCapacitance H k w)⁻¹` via its `2 × 2` adjugate reduces the Woodbury correction
`H - H * U * (smwCapacitance H k w)⁻¹ * V * H` to `smwRankTwoUpdate H k w`. -/
theorem sub_mul_inv_smwCapacitance_mul_eq_smwRankTwoUpdate {H : Matrix α α K} (hH : H.IsSymm)
    (k : α) (w : α → K) :
    H - H * rankTwoLeftFactor k w * (smwCapacitance H k w)⁻¹ * (rankTwoRightFactor k w * H) =
      smwRankTwoUpdate H k w := by
  ext i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply (M := H * rankTwoLeftFactor k w), Fin.sum_univ_two,
    Matrix.mul_apply (M := H * rankTwoLeftFactor k w), Fin.sum_univ_two, smwRankTwoUpdate_apply]
  simp only [mul_rankTwoLeftFactor_apply, inv_smwCapacitance_apply,
    rankTwoRightFactor_mul_apply hH, finTwo_one_ne_zero, ↓reduceIte, smwColA_apply, smwColB_apply]
  ring

/-- **Sherman–Morrison–Woodbury Rank-Two Inverse Theorem**: for any symmetric invertible matrix
`W` with nonzero capacitance determinant `smwDenom W⁻¹ k w ≠ 0`, the inverse of
`W + rankTwoSymmPerturb k w` is `smwRankTwoUpdate W⁻¹ k w`. -/
theorem inv_add_rankTwoSymmPerturb {W : Matrix α α K} (hSymm : W.IsSymm) (hW : IsUnit W)
    {k : α} {w : α → K} (hDenom : smwDenom W⁻¹ k w ≠ 0) :
    (W + rankTwoSymmPerturb k w)⁻¹ = smwRankTwoUpdate W⁻¹ k w := by
  have hCap : IsUnit ((1 : Matrix (Fin 2) (Fin 2) K)⁻¹ +
      rankTwoRightFactor k w * W⁻¹ * rankTwoLeftFactor k w) := by
    rw [inv_one, one_add_mul_rankTwoFactors_eq_smwCapacitance hSymm.inv, isUnit_iff_isUnit_det,
      det_smwCapacitance, isUnit_iff_ne_zero]
    exact hDenom
  have hWoodbury :=
    add_mul_mul_inv_eq_sub W (rankTwoLeftFactor k w) 1 (rankTwoRightFactor k w) hW isUnit_one hCap
  rw [Matrix.mul_one, ← rankTwoSymmPerturb_eq_mul, inv_one,
    one_add_mul_rankTwoFactors_eq_smwCapacitance hSymm.inv,
    Matrix.mul_assoc _ (rankTwoRightFactor k w) W⁻¹] at hWoodbury
  exact hWoodbury.trans (sub_mul_inv_smwCapacitance_mul_eq_smwRankTwoUpdate hSymm.inv k w)

/-- Direct right-inverse identity `(W + rankTwoSymmPerturb k w) * smwRankTwoUpdate W⁻¹ k w = 1`. -/
theorem mul_smwRankTwoUpdate_eq_one {W : Matrix α α K} (hSymm : W.IsSymm) (hW : IsUnit W)
    {k : α} {w : α → K} (hDenom : smwDenom W⁻¹ k w ≠ 0) :
    (W + rankTwoSymmPerturb k w) * smwRankTwoUpdate W⁻¹ k w = 1 := by
  have hUnit : IsUnit (W + rankTwoSymmPerturb k w) :=
    (isUnit_add_rankTwoSymmPerturb_iff hSymm hW k w).2 hDenom
  rw [← inv_add_rankTwoSymmPerturb hSymm hW hDenom]
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hUnit)

/-- Direct left-inverse identity `smwRankTwoUpdate W⁻¹ k w * (W + rankTwoSymmPerturb k w) = 1`. -/
theorem smwRankTwoUpdate_mul_eq_one {W : Matrix α α K} (hSymm : W.IsSymm) (hW : IsUnit W)
    {k : α} {w : α → K} (hDenom : smwDenom W⁻¹ k w ≠ 0) :
    smwRankTwoUpdate W⁻¹ k w * (W + rankTwoSymmPerturb k w) = 1 := by
  have hUnit : IsUnit (W + rankTwoSymmPerturb k w) :=
    (isUnit_add_rankTwoSymmPerturb_iff hSymm hW k w).2 hDenom
  rw [← inv_add_rankTwoSymmPerturb hSymm hW hDenom]
  exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hUnit)

/-- Explicit inverse-pair form of `inv_add_rankTwoSymmPerturb`: if `H` is symmetric, `W * H = 1`,
and `smwDenom H k w ≠ 0`, then `(W + rankTwoSymmPerturb k w)⁻¹ = smwRankTwoUpdate H k w` and
`smwRankTwoUpdate H k w` is a two-sided inverse of `W + rankTwoSymmPerturb k w`. -/
theorem inv_add_rankTwoSymmPerturb_of_mul_eq_one {W H : Matrix α α K} (hH : H.IsSymm)
    (hWH : W * H = 1) {k : α} {w : α → K} (hDenom : smwDenom H k w ≠ 0) :
    (W + rankTwoSymmPerturb k w)⁻¹ = smwRankTwoUpdate H k w ∧
      (W + rankTwoSymmPerturb k w) * smwRankTwoUpdate H k w = 1 ∧
      smwRankTwoUpdate H k w * (W + rankTwoSymmPerturb k w) = 1 := by
  have hHW : H * W = 1 := mul_eq_one_comm.1 hWH
  have hW : IsUnit W := ⟨⟨W, H, hWH, hHW⟩, rfl⟩
  have hInv : W⁻¹ = H := inv_eq_right_inv hWH
  have hSymmW : W.IsSymm := by
    have hW_eq : H⁻¹ = W := inv_eq_right_inv hHW
    rw [← hW_eq]
    exact hH.inv
  rw [← hInv] at hDenom ⊢
  exact ⟨inv_add_rankTwoSymmPerturb hSymmW hW hDenom,
    mul_smwRankTwoUpdate_eq_one hSymmW hW hDenom,
    smwRankTwoUpdate_mul_eq_one hSymmW hW hDenom⟩

end SMWField

/-! ### Section 4: Concrete `Fin 2` witnesses and hypothesis-sharpness counterexamples over `ℝ` -/

section Witnesses

/-- Concrete nonsingular `2 × 2` real rank-two update witness (`W = 1`, `k = 0`, `w = ![1, 2]`):
`smwDenom = -1`, `(W + E).det = -1`, `W + E` is invertible, and `(W + E)⁻¹` equals
`smwRankTwoUpdate 1 0 ![1, 2] = [[-1, 2], [2, -3]]`. -/
private theorem finTwo_one_add_rankTwoSymmPerturb_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let w : Fin 2 → ℝ := ![1, 2]
    smwDenom W⁻¹ 0 w = -1 ∧
      (W + rankTwoSymmPerturb 0 w).det = -1 ∧
      IsUnit (W + rankTwoSymmPerturb 0 w) ∧
      (W + rankTwoSymmPerturb 0 w)⁻¹ = smwRankTwoUpdate W⁻¹ 0 w ∧
      smwRankTwoUpdate W⁻¹ 0 w =
        Matrix.of fun i j : Fin 2 ↦
          if i = 0 then (if j = 0 then -1 else 2)
          else (if j = 0 then 2 else -3) := by
  dsimp only
  have hDenom1 : smwDenom (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 (![1, 2] : Fin 2 → ℝ) = -1 := by
    norm_num [smwDenom_def, smwQuad_def, mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply,
      finTwo_one_ne_zero]
  have hDenom : smwDenom (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 (![1, 2] : Fin 2 → ℝ) = -1 := by
    rwa [inv_one]
  have hNe : smwDenom (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 (![1, 2] : Fin 2 → ℝ) ≠ 0 := by
    rw [hDenom]; norm_num
  refine ⟨hDenom, ?_, (isUnit_add_rankTwoSymmPerturb_iff isSymm_one isUnit_one 0 _).2 hNe,
    inv_add_rankTwoSymmPerturb isSymm_one isUnit_one hNe, ?_⟩
  · rw [det_add_rankTwoSymmPerturb isSymm_one isUnit_one, det_one, one_mul, hDenom]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [inv_one, hDenom1, smwQuad_def, mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.one_apply, finTwo_one_ne_zero]

/-- Sharpness witness for `smwDenom W⁻¹ k w ≠ 0` on `Fin 2` over `ℝ`: for symmetric invertible
`W = 1`, `k = 0`, and full-rank perturbation vector `w = ![0, 1]`, the capacitance determinant
`smwDenom W⁻¹ 0 w` vanishes and `W + rankTwoSymmPerturb 0 w = [[1, 1], [1, 1]]` is singular
(`det = 0`, `¬ IsUnit`). -/
private theorem finTwo_singular_smwCapacitance_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let w : Fin 2 → ℝ := ![0, 1]
    W.IsSymm ∧ IsUnit W ∧
      smwDenom W⁻¹ 0 w = 0 ∧
      (W + rankTwoSymmPerturb 0 w).det = 0 ∧
      ¬ IsUnit (W + rankTwoSymmPerturb 0 w) := by
  dsimp only
  have hDenom : smwDenom (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 (![0, 1] : Fin 2 → ℝ) = 0 := by
    simp [smwDenom_def, smwQuad_def, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨isSymm_one, isUnit_one, hDenom, ?_, ?_⟩
  · rw [det_add_rankTwoSymmPerturb isSymm_one isUnit_one, det_one, one_mul, hDenom]
  · rw [isUnit_add_rankTwoSymmPerturb_iff isSymm_one isUnit_one, hDenom]
    exact not_not.2 rfl

/-- Coordinate-axis singular capacitance witness on `Fin 2` over `ℝ`: for `W = 1`, `k = 0`, and
`w = ![-(1 / 2), 0]`, `smwDenom W⁻¹ 0 w = 0` and `W + rankTwoSymmPerturb 0 w = [[0, 0], [0, 1]]`
is singular (`det = 0`, `¬ IsUnit`). -/
private theorem finTwo_half_neg_singular_smwCapacitance_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := 1
    let w : Fin 2 → ℝ := ![-(1 / 2 : ℝ), 0]
    W.IsSymm ∧ IsUnit W ∧
      smwDenom W⁻¹ 0 w = 0 ∧
      (W + rankTwoSymmPerturb 0 w).det = 0 ∧
      ¬ IsUnit (W + rankTwoSymmPerturb 0 w) := by
  dsimp only
  have hDenom :
      smwDenom (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 (![-(1 / 2 : ℝ), 0] : Fin 2 → ℝ) = 0 := by
    norm_num [inv_one, smwDenom_def, smwQuad_def, mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.one_apply, finTwo_one_ne_zero]
  refine ⟨isSymm_one, isUnit_one, hDenom, ?_, ?_⟩
  · rw [det_add_rankTwoSymmPerturb isSymm_one isUnit_one, det_one, one_mul, hDenom]
  · rw [isUnit_add_rankTwoSymmPerturb_iff isSymm_one isUnit_one, hDenom]
    exact not_not.2 rfl

/-- Concrete non-symmetric invertible `2 × 2` real matrix `[[1, 1], [0, 1]]` demonstrating that
symmetry of `W` cannot be omitted in `inv_add_rankTwoSymmPerturb` or
`det_add_rankTwoSymmPerturb`. -/
private def nonSymmFinTwoWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 0 else 1

private theorem nonSymmFinTwoWitness_def :
    nonSymmFinTwoWitness = Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 0 else 1 := rfl

private theorem nonSymmFinTwoWitness_apply (i j : Fin 2) :
    nonSymmFinTwoWitness i j = if i = 0 then 1 else if j = 0 then 0 else 1 := rfl

private lemma det_nonSymmFinTwoWitness : nonSymmFinTwoWitness.det = 1 := by
  rw [det_fin_two]; simp [nonSymmFinTwoWitness_apply]

private lemma isUnit_nonSymmFinTwoWitness : IsUnit nonSymmFinTwoWitness :=
  (isUnit_iff_isUnit_det _).2 (by rw [det_nonSymmFinTwoWitness]; exact isUnit_one)

private lemma inv_nonSymmFinTwoWitness :
    nonSymmFinTwoWitness⁻¹ =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else -1) else (if j = 0 then 0 else 1) := by
  apply inv_eq_right_inv; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, nonSymmFinTwoWitness_apply]

/-- Sharpness witness for `W.IsSymm` in `inv_add_rankTwoSymmPerturb`: `W = nonSymmFinTwoWitness`
is invertible (`IsUnit W`), `smwDenom W⁻¹ 0 ![0, 1] = -1 ≠ 0`, and
`W + rankTwoSymmPerturb 0 ![0, 1]` is invertible, yet `¬ W.IsSymm` and
`(W + rankTwoSymmPerturb 0 ![0, 1])⁻¹ ≠ smwRankTwoUpdate W⁻¹ 0 ![0, 1]`. -/
private theorem finTwo_not_isSymm_smwRankTwoUpdate_ne_inv_witness :
    let W := nonSymmFinTwoWitness; let w : Fin 2 → ℝ := ![0, 1]
    ¬ W.IsSymm ∧ IsUnit W ∧ smwDenom W⁻¹ 0 w = -1 ∧
      IsUnit (W + rankTwoSymmPerturb 0 w) ∧
      (W + rankTwoSymmPerturb 0 w)⁻¹ ≠ smwRankTwoUpdate W⁻¹ 0 w := by
  dsimp only
  have hNotSymm : ¬ nonSymmFinTwoWitness.IsSymm := fun h ↦ by
    have h01 := h.apply 0 1; simp [nonSymmFinTwoWitness_apply] at h01
  have hDenom : smwDenom nonSymmFinTwoWitness⁻¹ 0 (![0, 1] : Fin 2 → ℝ) = -1 := by
    rw [inv_nonSymmFinTwoWitness]
    simp [smwDenom_def, smwQuad_def, mulVec, dotProduct, Fin.sum_univ_two]
  have hDetPert : (nonSymmFinTwoWitness + rankTwoSymmPerturb 0 (![0, 1] : Fin 2 → ℝ)).det = -1 := by
    rw [det_fin_two]; simp [nonSymmFinTwoWitness_apply]
  have hUnitPert : IsUnit (nonSymmFinTwoWitness + rankTwoSymmPerturb 0 (![0, 1] : Fin 2 → ℝ)) :=
    (isUnit_iff_isUnit_det _).2 (by rw [hDetPert]; norm_num)
  refine ⟨hNotSymm, isUnit_nonSymmFinTwoWitness, hDenom, hUnitPert, fun hEq ↦ ?_⟩
  have hProd :
      (nonSymmFinTwoWitness + rankTwoSymmPerturb 0 (![0, 1] : Fin 2 → ℝ)) *
        smwRankTwoUpdate nonSymmFinTwoWitness⁻¹ 0 (![0, 1] : Fin 2 → ℝ) = 1 := by
    rw [← hEq]; exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hUnitPert)
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hProd
  rw [inv_nonSymmFinTwoWitness] at h11
  simp [Matrix.mul_apply, Fin.sum_univ_two, smwDenom_def, smwQuad_def, mulVec, dotProduct,
    nonSymmFinTwoWitness_apply] at h11

/-- Sharpness witness for `W.IsSymm` in `det_add_rankTwoSymmPerturb` and
`isUnit_add_rankTwoSymmPerturb_iff`: for `W = nonSymmFinTwoWitness` and `w = ![1, 1]`,
`W + rankTwoSymmPerturb 0 w` has determinant `1` (hence is invertible) whereas
`smwDenom W⁻¹ 0 w = 0`. -/
private theorem finTwo_not_isSymm_det_ne_mul_smwDenom_witness :
    let W := nonSymmFinTwoWitness; let w : Fin 2 → ℝ := ![1, 1]
    IsUnit W ∧ (W + rankTwoSymmPerturb 0 w).det = 1 ∧ smwDenom W⁻¹ 0 w = 0 ∧
      (W + rankTwoSymmPerturb 0 w).det ≠ W.det * smwDenom W⁻¹ 0 w := by
  dsimp only
  have hDetPert : (nonSymmFinTwoWitness + rankTwoSymmPerturb 0 (![1, 1] : Fin 2 → ℝ)).det = 1 := by
    rw [det_fin_two]; simp [nonSymmFinTwoWitness_apply]
  have hDenom : smwDenom nonSymmFinTwoWitness⁻¹ 0 (![1, 1] : Fin 2 → ℝ) = 0 := by
    rw [inv_nonSymmFinTwoWitness]
    simp [smwDenom_def, smwQuad_def, mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨isUnit_nonSymmFinTwoWitness, hDetPert, hDenom, ?_⟩
  rw [hDetPert, det_nonSymmFinTwoWitness, hDenom, mul_zero]; exact one_ne_zero

end Witnesses

end PaperLib.Optimization
