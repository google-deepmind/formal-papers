/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Conic.SymmFrobenius
public import PaperLib.Optimization.NonlinearProgramming.DerivativeFree.RankTwo
public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Minimum Frobenius Norm Quadratic Interpolation and KKT Structure

Minimum Frobenius norm underdetermined quadratic interpolation on `EuclideanSpace ℝ ι`: centered
quadratic difference interpolation, the geometric Gram-square block `mfnGeomBlock`, the augmented
coordinate matrix `mfnCoordBlock`, the symmetric saddle-point KKT matrix `mfnKKTMatrix`, Lagrangian
stationarity and Pythagorean Frobenius-norm optimality, positive semidefiniteness and
nonsingularity criteria, orthogonal congruence invariance, single-point replacement and
coordinate-reflection rank-two KKT perturbations, and the exact analytical KKT inverse of the
`(2n + 1)`-point orthogonal cross-stencil.

## Main declarations

- **KKT blocks and Lagrangian**: `PaperLib.Optimization.mfnShift`,
  `PaperLib.Optimization.mfnGeomBlock`, `PaperLib.Optimization.isSymm_mfnGeomBlock`,
  `PaperLib.Optimization.mfnCoordBlock`, `PaperLib.Optimization.mfnKKTMatrix`,
  `PaperLib.Optimization.isSymm_mfnKKTMatrix`, `PaperLib.Optimization.mfnHessianFromMult`,
  `PaperLib.Optimization.mfnLagrangian`,
  `PaperLib.Optimization.mfnLagrangian_eq_quadraticModel`.
- **Stationarity and Pythagorean optimality**: `PaperLib.Optimization.mfnLagrangian_expand`,
  `PaperLib.Optimization.hasFDerivAt_mfnLagrangian`,
  `PaperLib.Optimization.mfnLagrangian_stationary_iff`,
  `PaperLib.Optimization.fderiv_mfnLagrangian_eq_zero_iff`,
  `PaperLib.Optimization.isMinOn_mfnLagrangian_univ_iff`,
  `PaperLib.Optimization.mfn_inner_hessian_sub_eq_zero`,
  `PaperLib.Optimization.mfn_norm_sq_pythagorean`,
  `PaperLib.Optimization.mfn_norm_le_of_feasible`,
  `PaperLib.Optimization.mfn_eq_of_feasible_of_norm_eq`.
- **Symmetric KKT system, PSD, and unique solvability**:
  `PaperLib.Optimization.dotProduct_mfnGeomBlock_mulVec`,
  `PaperLib.Optimization.posSemidef_mfnGeomBlock`,
  `PaperLib.Optimization.mfnCoordBlock_mulVec_eq_zero_iff`,
  `PaperLib.Optimization.mfnKKTMatrix_mulVec_iff`,
  `PaperLib.Optimization.mfnKKTMatrix_mulVec_shift_iff`,
  `PaperLib.Optimization.isUnit_mfnKKTMatrix_iff`,
  `PaperLib.Optimization.existsUnique_mfn_optimal_of_isUnit`.
- **Orthogonal congruence and rank-two KKT perturbations**:
  `PaperLib.Optimization.mfnCongruenceMatrix`, `PaperLib.Optimization.mfnGeomBlock_orth`,
  `PaperLib.Optimization.mfnCoordBlock_orth`, `PaperLib.Optimization.mfnKKTMatrix_orth`,
  `PaperLib.Optimization.transpose_mul_mfnCongruenceMatrix`,
  `PaperLib.Optimization.mul_transpose_mfnCongruenceMatrix`,
  `PaperLib.Optimization.det_mfnKKTMatrix_orth`,
  `PaperLib.Optimization.isUnit_mfnKKTMatrix_orth_iff`,
  `PaperLib.Optimization.inv_mfnKKTMatrix_orth`,
  `PaperLib.Optimization.mfnSingleReplaceVec`,
  `PaperLib.Optimization.mfnKKTMatrix_update_single_eq`,
  `PaperLib.Optimization.coordReflect`, `PaperLib.Optimization.isSymm_coordReflect`,
  `PaperLib.Optimization.transpose_mul_coordReflect`,
  `PaperLib.Optimization.mfnCoordFlipVec`,
  `PaperLib.Optimization.mfnKKTMatrix_coordReflect_eq`,
  `PaperLib.Optimization.smwDenom_mfnCoordFlipVec_eq_one`.
- **Cross-stencil analytical inverse**:
  `PaperLib.Optimization.crossStencilShift`, `PaperLib.Optimization.crossStencilSolve`,
  `PaperLib.Optimization.crossStencilInv`,
  `PaperLib.Optimization.mfnKKTMatrix_crossStencil_mulVec_solve`,
  `PaperLib.Optimization.mfnKKTMatrix_crossStencil_mul_inv`,
  `PaperLib.Optimization.isUnit_mfnKKTMatrix_crossStencil`,
  `PaperLib.Optimization.inv_mfnKKTMatrix_crossStencil`.

## References

* Donghan Wu, Pengcheng Xie, *Parallel Model-Based Derivative-Free Optimization via Rank-Two KKT
  Updates*, arXiv:2607.24813 (2026) (source licensed under CC0 1.0).
-/

public section

open Matrix
open scoped InnerProductSpace
open Optimization

namespace PaperLib.Optimization

/-! ### Section 1: Shifted coordinates, KKT blocks, and scaled Lagrangian -/

section Blocks
variable {ι m : Type*}

/-- Shifted interpolation coordinates `y i = nodes i - x₀` around a base point `x₀`. -/
def mfnShift (x₀ : EuclideanSpace ℝ ι) (nodes : m → EuclideanSpace ℝ ι) (i : m) :
    EuclideanSpace ℝ ι := nodes i - x₀

lemma mfnShift_def (x₀ : EuclideanSpace ℝ ι) (nodes : m → EuclideanSpace ℝ ι) (i : m) :
    mfnShift x₀ nodes i = nodes i - x₀ := by rfl

@[simp] lemma mfnShift_apply (x₀ : EuclideanSpace ℝ ι) (nodes : m → EuclideanSpace ℝ ι) (i : m) :
    mfnShift x₀ nodes i = nodes i - x₀ := by rfl

/-- Augmented coordinate matrix `M_X : Matrix (Unit ⊕ ι) m ℝ` with top row `1` and bottom rows
`(y i).ofLp k`. -/
def mfnCoordBlock (y : m → EuclideanSpace ℝ ι) : Matrix (Unit ⊕ ι) m ℝ :=
  Matrix.of fun r i ↦ match r with | Sum.inl _ => 1 | Sum.inr k => (y i).ofLp k

lemma mfnCoordBlock_def (y : m → EuclideanSpace ℝ ι) :
    mfnCoordBlock y =
      Matrix.of fun r i ↦ match r with | Sum.inl _ => 1 | Sum.inr k => (y i).ofLp k := by rfl

@[simp] lemma mfnCoordBlock_apply_inl (y : m → EuclideanSpace ℝ ι) (u : Unit) (i : m) :
    mfnCoordBlock y (Sum.inl u) i = 1 := by rfl

@[simp] lemma mfnCoordBlock_apply_inr (y : m → EuclideanSpace ℝ ι) (k : ι) (i : m) :
    mfnCoordBlock y (Sum.inr k) i = (y i).ofLp k := by rfl

end Blocks

section FintypeIotaBlocks
variable {ι m : Type*} [Fintype ι]

/-- Geometric Gram-square matrix `A_X : Matrix m m ℝ` with entries `(1 / 2) * ⟪y i, y j⟫_ℝ ^ 2`. -/
noncomputable def mfnGeomBlock (y : m → EuclideanSpace ℝ ι) : Matrix m m ℝ :=
  Matrix.of fun i j ↦ (1 / 2 : ℝ) * ⟪y i, y j⟫_ℝ ^ 2

lemma mfnGeomBlock_def (y : m → EuclideanSpace ℝ ι) :
    mfnGeomBlock y = Matrix.of fun i j ↦ (1 / 2 : ℝ) * ⟪y i, y j⟫_ℝ ^ 2 := by rfl

@[simp] lemma mfnGeomBlock_apply (y : m → EuclideanSpace ℝ ι) (i j : m) :
    mfnGeomBlock y i j = (1 / 2 : ℝ) * ⟪y i, y j⟫_ℝ ^ 2 := by rfl

/-- The geometric Gram-square block `mfnGeomBlock y` is symmetric. -/
theorem isSymm_mfnGeomBlock (y : m → EuclideanSpace ℝ ι) : (mfnGeomBlock y).IsSymm := by
  ext i j; simp only [transpose_apply, mfnGeomBlock_apply]; rw [real_inner_comm]

/-- Minimum Frobenius norm KKT matrix
`fromBlocks (mfnGeomBlock y) (mfnCoordBlock y)ᵀ (mfnCoordBlock y) 0`. -/
noncomputable def mfnKKTMatrix (y : m → EuclideanSpace ℝ ι) :
    Matrix (m ⊕ (Unit ⊕ ι)) (m ⊕ (Unit ⊕ ι)) ℝ :=
  Matrix.fromBlocks (mfnGeomBlock y) (mfnCoordBlock y)ᵀ (mfnCoordBlock y) 0

lemma mfnKKTMatrix_def (y : m → EuclideanSpace ℝ ι) :
    mfnKKTMatrix y =
      Matrix.fromBlocks (mfnGeomBlock y) (mfnCoordBlock y)ᵀ (mfnCoordBlock y) 0 := by rfl

/-- The minimum Frobenius norm KKT matrix `mfnKKTMatrix y` is symmetric. -/
theorem isSymm_mfnKKTMatrix (y : m → EuclideanSpace ℝ ι) : (mfnKKTMatrix y).IsSymm := by
  rw [IsSymm, mfnKKTMatrix_def, fromBlocks_transpose, (isSymm_mfnGeomBlock y).eq,
    transpose_transpose, transpose_zero]

end FintypeIotaBlocks

section HessianFromMult
variable {ι m : Type*} [Fintype m]

/-- Rank-one outer-product superposition `∑ i, lam i • outerSelf (y i)` in
`Matrix.SymmFrobenius ι`. -/
def mfnHessianFromMult (y : m → EuclideanSpace ℝ ι) (lam : m → ℝ) : Matrix.SymmFrobenius ι :=
  ∑ i : m, lam i • Matrix.SymmFrobenius.outerSelf (y i)

lemma mfnHessianFromMult_def (y : m → EuclideanSpace ℝ ι) (lam : m → ℝ) :
    mfnHessianFromMult y lam = ∑ i : m, lam i • Matrix.SymmFrobenius.outerSelf (y i) := by rfl

@[simp] lemma mfnHessianFromMult_zero (y : m → EuclideanSpace ℝ ι) :
    mfnHessianFromMult y 0 = 0 := by simp [mfnHessianFromMult_def]

/-- Additivity of `mfnHessianFromMult` in the multiplier vector. -/
lemma mfnHessianFromMult_add (y : m → EuclideanSpace ℝ ι) (lam₁ lam₂ : m → ℝ) :
    mfnHessianFromMult y (lam₁ + lam₂) =
      mfnHessianFromMult y lam₁ + mfnHessianFromMult y lam₂ := by
  simp [mfnHessianFromMult_def, add_smul, Finset.sum_add_distrib]

/-- Homogeneity of `mfnHessianFromMult` in the multiplier vector. -/
lemma mfnHessianFromMult_smul (y : m → EuclideanSpace ℝ ι) (a : ℝ) (lam : m → ℝ) :
    mfnHessianFromMult y (a • lam) = a • mfnHessianFromMult y lam := by
  simp [mfnHessianFromMult_def, mul_smul, Finset.smul_sum]

end HessianFromMult

section Lagrangian
variable {ι m : Type*} [Fintype ι] [Fintype m]

/-- Scaled Lagrangian of the minimum Frobenius norm quadratic interpolation problem:
`(1 / 2) * ‖H‖ ^ 2 - 2 * ∑ i, lam i * (c + ⟪g, y i⟫_ℝ + (1 / 2) * ⟪outerSelf (y i), H⟫_ℝ - r i)`. -/
noncomputable def mfnLagrangian (y : m → EuclideanSpace ℝ ι) (r : m → ℝ)
    (H : Matrix.SymmFrobenius ι) (g : EuclideanSpace ℝ ι) (c : ℝ) (lam : m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖H‖ ^ 2 -
    2 * ∑ i : m, lam i *
      (c + ⟪g, y i⟫_ℝ + (1 / 2 : ℝ) * ⟪Matrix.SymmFrobenius.outerSelf (y i), H⟫_ℝ - r i)

lemma mfnLagrangian_def (y : m → EuclideanSpace ℝ ι) (r : m → ℝ)
    (H : Matrix.SymmFrobenius ι) (g : EuclideanSpace ℝ ι) (c : ℝ) (lam : m → ℝ) :
    mfnLagrangian y r H g c lam =
      (1 / 2 : ℝ) * ‖H‖ ^ 2 -
        2 * ∑ i : m, lam i *
          (c + ⟪g, y i⟫_ℝ + (1 / 2 : ℝ) * ⟪Matrix.SymmFrobenius.outerSelf (y i), H⟫_ℝ - r i) :=
  by rfl

/-- Bridge expressing `mfnLagrangian` directly via `quadraticModel` and `Matrix.toEuclideanCLM`. -/
theorem mfnLagrangian_eq_quadraticModel [DecidableEq ι] (x₀ : EuclideanSpace ℝ ι)
    (nodes : m → EuclideanSpace ℝ ι) (r : m → ℝ) (H : Matrix.SymmFrobenius ι)
    (g : EuclideanSpace ℝ ι) (c : ℝ) (lam : m → ℝ) :
    mfnLagrangian (mfnShift x₀ nodes) r H g c lam =
      (1 / 2 : ℝ) * ‖H‖ ^ 2 -
        2 * ∑ i : m, lam i *
          (quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ (nodes i) - r i) := by
  rw [mfnLagrangian_def]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [quadraticModel_def, mfnShift_apply, Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin,
    Matrix.toEuclideanCLM_apply]

/-! ### Section 2: Lagrangian stationarity, null-space constraints, and Pythagorean optimality -/

private lemma sum_lam_inner_outerSelf (y : m → EuclideanSpace ℝ ι) (lam : m → ℝ)
    (X : Matrix.SymmFrobenius ι) :
    ∑ i : m, lam i * ⟪Matrix.SymmFrobenius.outerSelf (y i), X⟫_ℝ =
      ⟪mfnHessianFromMult y lam, X⟫_ℝ := by
  rw [mfnHessianFromMult_def, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm

private lemma sum_lam_inner_shift (y : m → EuclideanSpace ℝ ι) (lam : m → ℝ)
    (v : EuclideanSpace ℝ ι) :
    ∑ i : m, lam i * ⟪v, y i⟫_ℝ = ⟪∑ i : m, lam i • y i, v⟫_ℝ := by
  rw [sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, real_inner_comm]

/-- Exact perturbation expansion of `mfnLagrangian` in `(H, g, c)` around any point. -/
theorem mfnLagrangian_expand (y : m → EuclideanSpace ℝ ι) (r : m → ℝ)
    (H dH : Matrix.SymmFrobenius ι) (g dg : EuclideanSpace ℝ ι) (c dc : ℝ) (lam : m → ℝ) :
    mfnLagrangian y r (H + dH) (g + dg) (c + dc) lam - mfnLagrangian y r H g c lam =
      ⟪H - mfnHessianFromMult y lam, dH⟫_ℝ - 2 * ⟪∑ i : m, lam i • y i, dg⟫_ℝ -
        2 * (∑ i : m, lam i) * dc + (1 / 2 : ℝ) * ‖dH‖ ^ 2 := by
  have hnorm : (1 / 2 : ℝ) * ‖H + dH‖ ^ 2 - (1 / 2 : ℝ) * ‖H‖ ^ 2 =
      ⟪H, dH⟫_ℝ + (1 / 2 : ℝ) * ‖dH‖ ^ 2 := by rw [norm_add_sq_real]; ring
  have hdiff :
      (∑ i : m, lam i * ((c + dc) + ⟪g + dg, y i⟫_ℝ +
          (1 / 2 : ℝ) * ⟪Matrix.SymmFrobenius.outerSelf (y i), H + dH⟫_ℝ - r i)) -
        (∑ i : m, lam i * (c + ⟪g, y i⟫_ℝ +
          (1 / 2 : ℝ) * ⟪Matrix.SymmFrobenius.outerSelf (y i), H⟫_ℝ - r i)) =
        (∑ i : m, lam i) * dc + (∑ i : m, lam i * ⟪dg, y i⟫_ℝ) +
          (1 / 2 : ℝ) * ∑ i : m, lam i * ⟪Matrix.SymmFrobenius.outerSelf (y i), dH⟫_ℝ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_add_left, inner_add_right]; ring
  rw [mfnLagrangian_def, mfnLagrangian_def]
  linear_combination hnorm - 2 * hdiff - 2 * sum_lam_inner_shift y lam dg -
    sum_lam_inner_outerSelf y lam dH - inner_sub_left (𝕜 := ℝ) H (mfnHessianFromMult y lam) dH

/-- Fréchet derivative of `p ↦ mfnLagrangian y r p.1 p.2.1 p.2.2 lam` on
`Matrix.SymmFrobenius ι × EuclideanSpace ℝ ι × ℝ`. -/
theorem hasFDerivAt_mfnLagrangian (y : m → EuclideanSpace ℝ ι) (r : m → ℝ)
    (H : Matrix.SymmFrobenius ι) (g : EuclideanSpace ℝ ι) (c : ℝ) (lam : m → ℝ) :
    HasFDerivAt
      (fun p : Matrix.SymmFrobenius ι × EuclideanSpace ℝ ι × ℝ ↦
        mfnLagrangian y r p.1 p.2.1 p.2.2 lam)
      ((innerSL ℝ (H - mfnHessianFromMult y lam)).comp
          (ContinuousLinearMap.fst ℝ (Matrix.SymmFrobenius ι) (EuclideanSpace ℝ ι × ℝ)) -
        (2 : ℝ) • ((innerSL ℝ (∑ i : m, lam i • y i)).comp
          ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) ℝ).comp
            (ContinuousLinearMap.snd ℝ (Matrix.SymmFrobenius ι) (EuclideanSpace ℝ ι × ℝ)))) -
        ((2 * ∑ i : m, lam i : ℝ) •
          ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) ℝ).comp
            (ContinuousLinearMap.snd ℝ (Matrix.SymmFrobenius ι) (EuclideanSpace ℝ ι × ℝ)))))
      (H, g, c) := by
  let fstH := ContinuousLinearMap.fst ℝ (Matrix.SymmFrobenius ι) (EuclideanSpace ℝ ι × ℝ)
  let sndP := ContinuousLinearMap.snd ℝ (Matrix.SymmFrobenius ι) (EuclideanSpace ℝ ι × ℝ)
  have hnsq : HasFDerivAt
      (fun p : Matrix.SymmFrobenius ι × EuclideanSpace ℝ ι × ℝ ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2)
      ((innerSL ℝ H).comp fstH) (H, g, c) := by
    refine (((fstH.hasFDerivAt (x := (H, g, c))).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun p ↦ ?_)
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    change (1 / 2 : ℝ) * (2 * ⟪H, p.1⟫_ℝ) = ⟪H, p.1⟫_ℝ; ring
  let L_aff : (Matrix.SymmFrobenius ι × EuclideanSpace ℝ ι × ℝ) →L[ℝ] ℝ :=
    ((2 * ∑ i : m, lam i : ℝ) • ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) ℝ).comp sndP)) +
      (2 : ℝ) • ((innerSL ℝ (∑ i : m, lam i • y i)).comp
        ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) ℝ).comp sndP)) +
      (innerSL ℝ (mfnHessianFromMult y lam)).comp fstH
  have haff_eq :
      (fun p : Matrix.SymmFrobenius ι × EuclideanSpace ℝ ι × ℝ ↦
        2 * ∑ i : m, lam i *
          (p.2.2 + ⟪p.2.1, y i⟫_ℝ +
            (1 / 2 : ℝ) * ⟪Matrix.SymmFrobenius.outerSelf (y i), p.1⟫_ℝ - r i)) =
      fun p ↦ L_aff p - 2 * ∑ i : m, lam i * r i := by
    ext ⟨pH, pg, pc⟩
    change 2 * ∑ i : m, lam i *
        (pc + ⟪pg, y i⟫_ℝ + (1 / 2 : ℝ) * ⟪Matrix.SymmFrobenius.outerSelf (y i), pH⟫_ℝ - r i) =
      (2 * ∑ i : m, lam i) * pc + 2 * ⟪∑ i : m, lam i • y i, pg⟫_ℝ +
        ⟪mfnHessianFromMult y lam, pH⟫_ℝ - 2 * ∑ i : m, lam i * r i
    have hsplit :
        ∑ i : m, lam i *
          (pc + ⟪pg, y i⟫_ℝ + (1 / 2 : ℝ) * ⟪Matrix.SymmFrobenius.outerSelf (y i), pH⟫_ℝ - r i) =
        (∑ i : m, lam i) * pc + (∑ i : m, lam i * ⟪pg, y i⟫_ℝ) +
          (1 / 2 : ℝ) * (∑ i : m, lam i * ⟪Matrix.SymmFrobenius.outerSelf (y i), pH⟫_ℝ) -
          ∑ i : m, lam i * r i := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, sum_lam_inner_shift, sum_lam_inner_outerSelf]; ring
  have haff : HasFDerivAt
      (fun p : Matrix.SymmFrobenius ι × EuclideanSpace ℝ ι × ℝ ↦
        2 * ∑ i : m, lam i *
          (p.2.2 + ⟪p.2.1, y i⟫_ℝ +
            (1 / 2 : ℝ) * ⟪Matrix.SymmFrobenius.outerSelf (y i), p.1⟫_ℝ - r i))
      L_aff (H, g, c) := by rw [haff_eq]; exact (L_aff.hasFDerivAt (x := (H, g, c))).sub_const _
  refine (hnsq.sub haff).congr_fderiv (ContinuousLinearMap.ext fun ⟨dH, dg, dc⟩ ↦ ?_)
  change ⟪H, dH⟫_ℝ - ((2 * ∑ i : m, lam i) * dc + 2 * ⟪∑ i : m, lam i • y i, dg⟫_ℝ +
      ⟪mfnHessianFromMult y lam, dH⟫_ℝ) =
    ⟪H - mfnHessianFromMult y lam, dH⟫_ℝ - 2 * ⟪∑ i : m, lam i • y i, dg⟫_ℝ -
      (2 * ∑ i : m, lam i) * dc
  rw [inner_sub_left]; ring

/-- First-order Lagrangian stationarity: the directional linear part of `mfnLagrangian` vanishes
for all `(dH, dg, dc)` iff `∑ i, lam i = 0`, `∑ i, lam i • y i = 0`, and
`H = mfnHessianFromMult y lam`. -/
theorem mfnLagrangian_stationary_iff (y : m → EuclideanSpace ℝ ι)
    (H : Matrix.SymmFrobenius ι) (lam : m → ℝ) :
    (∀ (dH : Matrix.SymmFrobenius ι) (dg : EuclideanSpace ℝ ι) (dc : ℝ),
      ⟪H - mfnHessianFromMult y lam, dH⟫_ℝ - 2 * ⟪∑ i : m, lam i • y i, dg⟫_ℝ -
        2 * (∑ i : m, lam i) * dc = 0) ↔
      (∑ i : m, lam i = 0 ∧ ∑ i : m, lam i • y i = 0 ∧ H = mfnHessianFromMult y lam) := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨hsum, hy, hH⟩ dH dg dc ↦ ?_⟩
  · have h1 := h 0 0 1; simp only [inner_zero_right, mul_zero, sub_zero, mul_one] at h1; linarith
  · simpa only [inner_zero_right, mul_zero, sub_zero, zero_sub, neg_eq_zero, mul_eq_zero,
      OfNat.ofNat_ne_zero, false_or, inner_self_eq_zero] using h 0 (∑ i : m, lam i • y i) 0
  · simpa only [inner_zero_right, mul_zero, sub_zero, inner_self_eq_zero, sub_eq_zero] using
      h (H - mfnHessianFromMult y lam) 0 0
  · rw [hsum, hy, hH, sub_self, inner_zero_left, inner_zero_left]; ring

/-- Fréchet-derivative stationarity characterization of `mfnLagrangian` on
`Matrix.SymmFrobenius ι × EuclideanSpace ℝ ι × ℝ`. -/
theorem fderiv_mfnLagrangian_eq_zero_iff (y : m → EuclideanSpace ℝ ι) (r : m → ℝ)
    (H : Matrix.SymmFrobenius ι) (g : EuclideanSpace ℝ ι) (c : ℝ) (lam : m → ℝ) :
    fderiv ℝ (fun p : Matrix.SymmFrobenius ι × EuclideanSpace ℝ ι × ℝ ↦
        mfnLagrangian y r p.1 p.2.1 p.2.2 lam) (H, g, c) = 0 ↔
      (∑ i : m, lam i = 0 ∧ ∑ i : m, lam i • y i = 0 ∧ H = mfnHessianFromMult y lam) := by
  rw [(hasFDerivAt_mfnLagrangian y r H g c lam).fderiv, ← mfnLagrangian_stationary_iff y H lam]
  exact ⟨fun h dH dg dc ↦ DFunLike.congr_fun h (dH, dg, dc),
    fun h ↦ ContinuousLinearMap.ext fun ⟨dH, dg, dc⟩ ↦ h dH dg dc⟩

/-- Global minimization of `(H', g', c') ↦ mfnLagrangian y r H' g' c' lam` is equivalent to the
null-space and outer-product stationarity equations. -/
theorem isMinOn_mfnLagrangian_univ_iff (y : m → EuclideanSpace ℝ ι) (r : m → ℝ)
    (H : Matrix.SymmFrobenius ι) (g : EuclideanSpace ℝ ι) (c : ℝ) (lam : m → ℝ) :
    IsMinOn (fun p : Matrix.SymmFrobenius ι × EuclideanSpace ℝ ι × ℝ ↦
        mfnLagrangian y r p.1 p.2.1 p.2.2 lam) Set.univ (H, g, c) ↔
      (∑ i : m, lam i = 0 ∧ ∑ i : m, lam i • y i = 0 ∧ H = mfnHessianFromMult y lam) := by
  rw [isMinOn_univ_iff]
  refine ⟨fun h ↦ (mfnLagrangian_stationary_iff y H lam).mp fun dH dg dc ↦ ?_,
    fun ⟨hsum, hy, hH⟩ ⟨H', g', c'⟩ ↦ ?_⟩
  · have h_ineq : ∀ t : ℝ, 0 ≤ t * (⟪H - mfnHessianFromMult y lam, dH⟫_ℝ -
        2 * ⟪∑ i : m, lam i • y i, dg⟫_ℝ - 2 * (∑ i : m, lam i) * dc) +
        (1 / 2 : ℝ) * t ^ 2 * ‖dH‖ ^ 2 := fun t ↦ by
      have ht := sub_nonneg.mpr (h (H + t • dH, g + t • dg, c + t • dc)); dsimp only at ht
      rw [mfnLagrangian_expand, inner_smul_right, inner_smul_right, smul_eq_mul, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs] at ht; linarith
    set L := ⟪H - mfnHessianFromMult y lam, dH⟫_ℝ -
      2 * ⟪∑ i : m, lam i • y i, dg⟫_ℝ - 2 * (∑ i : m, lam i) * dc
    by_contra hL_ne
    by_cases hdH : ‖dH‖ = 0
    · have hp := h_ineq (-L); rw [hdH] at hp; nlinarith [sq_pos_of_ne_zero hL_ne]
    · have hdH_pos : 0 < ‖dH‖ ^ 2 := sq_pos_of_ne_zero hdH
      have hp := h_ineq (-L / ‖dH‖ ^ 2)
      have hcalc : (-L / ‖dH‖ ^ 2) * L + (1 / 2 : ℝ) * (-L / ‖dH‖ ^ 2) ^ 2 * ‖dH‖ ^ 2 =
          -(L ^ 2 / (2 * ‖dH‖ ^ 2)) := by field_simp [hdH_pos.ne']; ring
      rw [hcalc] at hp
      linarith [div_pos (sq_pos_of_ne_zero hL_ne) (show (0 : ℝ) < 2 * ‖dH‖ ^ 2 by linarith)]
  · dsimp only
    have hexp := mfnLagrangian_expand y r H (H' - H) g (g' - g) c (c' - c) lam
    rw [add_sub_cancel, add_sub_cancel, add_sub_cancel, hsum, hy,
      show H - mfnHessianFromMult y lam = 0 from sub_eq_zero.mpr hH,
      inner_zero_left, inner_zero_left] at hexp
    linarith [show 0 ≤ (1 / 2 : ℝ) * ‖H' - H‖ ^ 2 by positivity]

/-- Frobenius orthogonality `⟪H, H' - H⟫_ℝ = 0` between a multiplier-generated feasible Hessian
`H = mfnHessianFromMult y lam` (`∑ lam = 0`, `∑ lam i • y i = 0`) and `H' - H` against any other
feasible triple `(c', g', H')`. -/
theorem mfn_inner_hessian_sub_eq_zero (y : m → EuclideanSpace ℝ ι) (r : m → ℝ)
    {c c' : ℝ} {g g' : EuclideanSpace ℝ ι} {H H' : Matrix.SymmFrobenius ι} {lam : m → ℝ}
    (hsum : ∑ i : m, lam i = 0) (hy : ∑ i : m, lam i • y i = 0)
    (hH : H = mfnHessianFromMult y lam)
    (hfeas : ∀ i : m,
      c + ⟪g, y i⟫_ℝ + (1 / 2 : ℝ) * ⟪Matrix.SymmFrobenius.outerSelf (y i), H⟫_ℝ = r i)
    (hfeas' : ∀ i : m,
      c' + ⟪g', y i⟫_ℝ + (1 / 2 : ℝ) * ⟪Matrix.SymmFrobenius.outerSelf (y i), H'⟫_ℝ = r i) :
    ⟪H, H' - H⟫_ℝ = 0 := by
  have hpoint : ∀ i : m,
      ⟪Matrix.SymmFrobenius.outerSelf (y i), H' - H⟫_ℝ =
        -2 * (c' - c) - 2 * ⟪g' - g, y i⟫_ℝ := fun i ↦ by
    have hi := hfeas i; have hi' := hfeas' i; rw [inner_sub_right, inner_sub_left]; linarith
  calc
    ⟪H, H' - H⟫_ℝ = ⟪mfnHessianFromMult y lam, H' - H⟫_ℝ := by rw [hH]
    _ = ∑ i : m, lam i * (-2 * (c' - c) - 2 * ⟪g' - g, y i⟫_ℝ) := by
          rw [← sum_lam_inner_outerSelf]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hpoint i]
    _ = -2 * (c' - c) * (∑ i : m, lam i) - 2 * ⟪∑ i : m, lam i • y i, g' - g⟫_ℝ := by
          rw [← sum_lam_inner_shift, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 0 := by rw [hsum, hy, inner_zero_left]; ring

/-- **Pythagorean Frobenius-Norm Identity**: for any feasible `(c, g, H)` satisfying the null-space
representation `H = mfnHessianFromMult y lam` (`∑ lam = 0`, `∑ lam i • y i = 0`) and any feasible
`(c', g', H')`, `(1 / 2) * ‖H'‖ ^ 2 = (1 / 2) * ‖H‖ ^ 2 + (1 / 2) * ‖H' - H‖ ^ 2`. -/
theorem mfn_norm_sq_pythagorean [DecidableEq ι] (x₀ : EuclideanSpace ℝ ι)
    (nodes : m → EuclideanSpace ℝ ι) (r : m → ℝ)
    {c c' : ℝ} {g g' : EuclideanSpace ℝ ι} {H H' : Matrix.SymmFrobenius ι} {lam : m → ℝ}
    (hsum : ∑ i : m, lam i = 0) (hy : ∑ i : m, lam i • mfnShift x₀ nodes i = 0)
    (hH : H = mfnHessianFromMult (mfnShift x₀ nodes) lam)
    (hfeas : ∀ i : m,
      quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ (nodes i) = r i)
    (hfeas' : ∀ i : m,
      quadraticModel c' g' (Matrix.toEuclideanCLM (𝕜 := ℝ) H'.toMatrix) x₀ (nodes i) = r i) :
    (1 / 2 : ℝ) * ‖H'‖ ^ 2 = (1 / 2 : ℝ) * ‖H‖ ^ 2 + (1 / 2 : ℝ) * ‖H' - H‖ ^ 2 := by
  have horth : ⟪H, H' - H⟫_ℝ = 0 := by
    refine mfn_inner_hessian_sub_eq_zero (c := c) (c' := c') (g := g) (g' := g')
      (mfnShift x₀ nodes) r hsum hy hH (fun i ↦ ?_) (fun i ↦ ?_)
    · simpa only [quadraticModel_def, mfnShift_apply,
        Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin, Matrix.toEuclideanCLM_apply] using
        hfeas i
    · simpa only [quadraticModel_def, mfnShift_apply,
        Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin, Matrix.toEuclideanCLM_apply] using
        hfeas' i
  conv_lhs => rw [(add_sub_cancel H H').symm, norm_add_sq_real]
  rw [horth]; ring

/-- Global Frobenius-norm optimality `‖H‖ ≤ ‖H'‖` among all feasible centered quadratic models. -/
theorem mfn_norm_le_of_feasible [DecidableEq ι] (x₀ : EuclideanSpace ℝ ι)
    (nodes : m → EuclideanSpace ℝ ι) (r : m → ℝ)
    {c c' : ℝ} {g g' : EuclideanSpace ℝ ι} {H H' : Matrix.SymmFrobenius ι} {lam : m → ℝ}
    (hsum : ∑ i : m, lam i = 0) (hy : ∑ i : m, lam i • mfnShift x₀ nodes i = 0)
    (hH : H = mfnHessianFromMult (mfnShift x₀ nodes) lam)
    (hfeas : ∀ i : m,
      quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ (nodes i) = r i)
    (hfeas' : ∀ i : m,
      quadraticModel c' g' (Matrix.toEuclideanCLM (𝕜 := ℝ) H'.toMatrix) x₀ (nodes i) = r i) :
    ‖H‖ ≤ ‖H'‖ := by
  have hpyth := mfn_norm_sq_pythagorean x₀ nodes r hsum hy hH hfeas hfeas'
  have hsq : ‖H‖ ^ 2 ≤ ‖H'‖ ^ 2 := by linarith [sq_nonneg ‖H' - H‖]
  nlinarith [norm_nonneg H, norm_nonneg H']

/-- Uniqueness of the minimum Frobenius norm Hessian: any feasible `(c', g', H')` with
`‖H'‖ ≤ ‖H‖` has `H' = H`. -/
theorem mfn_eq_of_feasible_of_norm_eq [DecidableEq ι] (x₀ : EuclideanSpace ℝ ι)
    (nodes : m → EuclideanSpace ℝ ι) (r : m → ℝ)
    {c c' : ℝ} {g g' : EuclideanSpace ℝ ι} {H H' : Matrix.SymmFrobenius ι} {lam : m → ℝ}
    (hsum : ∑ i : m, lam i = 0) (hy : ∑ i : m, lam i • mfnShift x₀ nodes i = 0)
    (hH : H = mfnHessianFromMult (mfnShift x₀ nodes) lam)
    (hfeas : ∀ i : m,
      quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ (nodes i) = r i)
    (hfeas' : ∀ i : m,
      quadraticModel c' g' (Matrix.toEuclideanCLM (𝕜 := ℝ) H'.toMatrix) x₀ (nodes i) = r i)
    (hnorm : ‖H'‖ ≤ ‖H‖) :
    H' = H := by
  have hpyth := mfn_norm_sq_pythagorean x₀ nodes r hsum hy hH hfeas hfeas'
  have hle_sq : ‖H'‖ ^ 2 ≤ ‖H‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg H') hnorm 2
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))

end Lagrangian

/-! ### Section 3: Symmetric KKT system, positive semidefiniteness, and unique solvability -/

section KKTCoordNull
variable {ι m : Type*} [Fintype m]

/-- Null-space characterization of `mfnCoordBlock y *ᵥ lam = 0` as `∑ i, lam i = 0` and
`∑ i, lam i • y i = 0`. -/
theorem mfnCoordBlock_mulVec_eq_zero_iff (y : m → EuclideanSpace ℝ ι) (lam : m → ℝ) :
    mfnCoordBlock y *ᵥ lam = 0 ↔ ∑ i : m, lam i = 0 ∧ ∑ i : m, lam i • y i = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hsum, hy⟩ ↦ ?_⟩
  · simpa only [mulVec, dotProduct, mfnCoordBlock_apply_inl, one_mul, Pi.zero_apply] using
      congrFun h (Sum.inl ())
  · ext k
    simpa only [mulVec, dotProduct, mfnCoordBlock_apply_inr, Pi.zero_apply, WithLp.ofLp_sum,
      Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero,
      mul_comm] using congrFun h (Sum.inr k)
  · funext u; rcases u with ⟨⟩ | k
    · simpa only [mulVec, dotProduct, mfnCoordBlock_apply_inl, one_mul, Pi.zero_apply] using hsum
    · simpa only [mulVec, dotProduct, mfnCoordBlock_apply_inr, Pi.zero_apply, WithLp.ofLp_sum,
        Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero,
        mul_comm] using congrFun (congrArg WithLp.ofLp hy) k

end KKTCoordNull

section KKTCoordTranspose
variable {ι m : Type*} [Fintype ι]

private lemma inner_outerSelf_outerSelf (u v : EuclideanSpace ℝ ι) :
    ⟪Matrix.SymmFrobenius.outerSelf u, Matrix.SymmFrobenius.outerSelf v⟫_ℝ = ⟪u, v⟫_ℝ ^ 2 := by
  rw [Matrix.SymmFrobenius.inner_outerSelf_eq_inner_toLp]
  have hmul : Matrix.SymmFrobenius.toMatrix (Matrix.SymmFrobenius.outerSelf v) *ᵥ u.ofLp =
      ⟪v, u⟫_ℝ • v.ofLp := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Matrix.SymmFrobenius.toMatrix_outerSelf_apply,
      Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hmul, WithLp.toLp_smul, real_inner_smul_right, real_inner_comm v u, sq]

private lemma transpose_mfnCoordBlock_mulVec_apply (y : m → EuclideanSpace ℝ ι)
    (c : ℝ) (g : EuclideanSpace ℝ ι) (i : m) :
    ((mfnCoordBlock y)ᵀ *ᵥ Sum.elim (fun _ : Unit ↦ c) g.ofLp) i = c + ⟪g, y i⟫_ℝ := by
  simp only [mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, Finset.univ_unique,
    Finset.sum_singleton, mfnCoordBlock_apply_inl, mfnCoordBlock_apply_inr, Sum.elim_inl,
    Sum.elim_inr, one_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

/-- The geometric Gram-square block `mfnGeomBlock y` is positive semidefinite. -/
theorem posSemidef_mfnGeomBlock [Finite m] (y : m → EuclideanSpace ℝ ι) :
    (mfnGeomBlock y).PosSemidef := by
  let _ : Fintype m := Fintype.ofFinite m
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_mfnGeomBlock y), fun lam ↦ ?_⟩
  have hquad : star lam ⬝ᵥ (mfnGeomBlock y *ᵥ lam) =
      (1 / 2 : ℝ) * ‖mfnHessianFromMult y lam‖ ^ 2 := by
    rw [star_trivial, ← real_inner_self_eq_norm_sq, mfnHessianFromMult_def, sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, inner_outerSelf_outerSelf,
      Finset.mul_sum, dotProduct, mulVec, mfnGeomBlock_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]; positivity

end KKTCoordTranspose

section KKTSystem
variable {ι m : Type*} [Fintype ι] [Fintype m]

/-- Quadratic-form identity
`lam ⬝ᵥ (mfnGeomBlock y *ᵥ lam) = (1 / 2) * ‖mfnHessianFromMult y lam‖ ^ 2`. -/
theorem dotProduct_mfnGeomBlock_mulVec (y : m → EuclideanSpace ℝ ι) (lam : m → ℝ) :
    lam ⬝ᵥ (mfnGeomBlock y *ᵥ lam) = (1 / 2 : ℝ) * ‖mfnHessianFromMult y lam‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, mfnHessianFromMult_def, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, inner_outerSelf_outerSelf,
    Finset.mul_sum, dotProduct, mulVec, mfnGeomBlock_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma mfnGeomBlock_mulVec_apply_eq_inner (y : m → EuclideanSpace ℝ ι)
    (lam : m → ℝ) (i : m) :
    (mfnGeomBlock y *ᵥ lam) i =
      (1 / 2 : ℝ) * ⟪Matrix.SymmFrobenius.outerSelf (y i), mfnHessianFromMult y lam⟫_ℝ := by
  rw [mfnHessianFromMult_def, inner_sum]
  simp only [real_inner_smul_right, inner_outerSelf_outerSelf, Finset.mul_sum, mulVec, dotProduct,
    mfnGeomBlock_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Equivalence between the symmetric block KKT system
`mfnKKTMatrix y *ᵥ Sum.elim lam (Sum.elim (fun _ ↦ c) g.ofLp) = Sum.elim r 0`
and Lagrangian stationarity plus centered quadratic interpolation at `0 + y i`. -/
theorem mfnKKTMatrix_mulVec_iff [DecidableEq ι] (y : m → EuclideanSpace ℝ ι) (r : m → ℝ)
    (lam : m → ℝ) (c : ℝ) (g : EuclideanSpace ℝ ι) :
    mfnKKTMatrix y *ᵥ Sum.elim lam (Sum.elim (fun _ : Unit ↦ c) g.ofLp) = Sum.elim r 0 ↔
      (∑ i : m, lam i = 0 ∧ ∑ i : m, lam i • y i = 0 ∧
        ∀ i : m, quadraticModel c g
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (mfnHessianFromMult y lam).toMatrix) 0 (y i) = r i) := by
  rw [mfnKKTMatrix_def, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero]
  have hsum_eq : ∀ (u₁ u₂ : m → ℝ) (v₁ v₂ : Unit ⊕ ι → ℝ),
      Sum.elim u₁ v₁ = Sum.elim u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := fun u₁ u₂ v₁ v₂ ↦
    ⟨fun h ↦ ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩,
      fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  rw [hsum_eq, and_comm, mfnCoordBlock_mulVec_eq_zero_iff]
  refine ⟨fun ⟨⟨hsum, hy⟩, htop⟩ ↦ ⟨hsum, hy, fun i ↦ ?_⟩,
    fun ⟨hsum, hy, hfeas⟩ ↦ ⟨⟨hsum, hy⟩, funext fun i ↦ ?_⟩⟩
  · have hi := congrFun htop i
    rw [Pi.add_apply, mfnGeomBlock_mulVec_apply_eq_inner, transpose_mfnCoordBlock_mulVec_apply,
      Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin, ← Matrix.toEuclideanCLM_apply] at hi
    rw [quadraticModel_def, sub_zero]; linarith
  · have hi := hfeas i
    rw [quadraticModel_def, sub_zero, Matrix.toEuclideanCLM_apply,
      ← Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin] at hi
    rw [Pi.add_apply, mfnGeomBlock_mulVec_apply_eq_inner, transpose_mfnCoordBlock_mulVec_apply]
    linarith

/-- Shifted-node KKT characterization around an arbitrary base point `x₀ : EuclideanSpace ℝ ι`. -/
theorem mfnKKTMatrix_mulVec_shift_iff [DecidableEq ι] (x₀ : EuclideanSpace ℝ ι)
    (nodes : m → EuclideanSpace ℝ ι) (r : m → ℝ) (lam : m → ℝ) (c : ℝ)
    (g : EuclideanSpace ℝ ι) :
    mfnKKTMatrix (mfnShift x₀ nodes) *ᵥ
        Sum.elim lam (Sum.elim (fun _ : Unit ↦ c) g.ofLp) = Sum.elim r 0 ↔
      (∑ i : m, lam i = 0 ∧ ∑ i : m, lam i • mfnShift x₀ nodes i = 0 ∧
        ∀ i : m, quadraticModel c g
          (Matrix.toEuclideanCLM (𝕜 := ℝ)
            (mfnHessianFromMult (mfnShift x₀ nodes) lam).toMatrix) x₀ (nodes i) = r i) := by
  rw [mfnKKTMatrix_mulVec_iff]; simp only [quadraticModel_def, mfnShift_apply, sub_zero]

/-- Nonsingularity criterion for `mfnKKTMatrix y`: `IsUnit (mfnKKTMatrix y)` holds iff
`ker((mfnCoordBlock y)ᵀ) = {0}` and
`{lam ∈ ker(mfnCoordBlock y) | mfnHessianFromMult y lam = 0} = {0}`. -/
theorem isUnit_mfnKKTMatrix_iff [DecidableEq ι] [DecidableEq m]
    (y : m → EuclideanSpace ℝ ι) :
    IsUnit (mfnKKTMatrix y) ↔
      (∀ v : Unit ⊕ ι → ℝ, (mfnCoordBlock y)ᵀ *ᵥ v = 0 → v = 0) ∧
        (∀ lam : m → ℝ, mfnCoordBlock y *ᵥ lam = 0 → mfnHessianFromMult y lam = 0 → lam = 0) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hinj_zero : Function.Injective (mfnKKTMatrix y).mulVec ↔
      ∀ z : m ⊕ (Unit ⊕ ι) → ℝ, mfnKKTMatrix y *ᵥ z = 0 → z = 0 :=
    ⟨fun hinj z hz ↦ hinj (by rw [hz, mulVec_zero]),
      fun h z₁ z₂ heq ↦ sub_eq_zero.mp (h (z₁ - z₂) (by rw [mulVec_sub, heq, sub_self]))⟩
  rw [hinj_zero]
  refine ⟨fun hinj ↦ ⟨fun v hv ↦ ?_, fun lam hcoord hH ↦ ?_⟩, fun ⟨hv_inj, hlam_inj⟩ z hz ↦ ?_⟩
  · have hz : mfnKKTMatrix y *ᵥ Sum.elim 0 v = 0 := by
      rw [mfnKKTMatrix_def, fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_mulVec, zero_add, hv]
      funext u; cases u <;> rfl
    exact funext fun u ↦ congrFun (hinj (Sum.elim 0 v) hz) (Sum.inr u)
  · have hA : mfnGeomBlock y *ᵥ lam = 0 := funext fun i ↦ by
      rw [mfnGeomBlock_mulVec_apply_eq_inner, hH, inner_zero_right, mul_zero, Pi.zero_apply]
    have hz : mfnKKTMatrix y *ᵥ Sum.elim lam 0 = 0 := by
      rw [mfnKKTMatrix_def, fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, add_zero, hA, hcoord]
      funext u; cases u <;> rfl
    exact funext fun i ↦ congrFun (hinj (Sum.elim lam 0) hz) (Sum.inl i)
  · let lam : m → ℝ := z ∘ Sum.inl; let v : Unit ⊕ ι → ℝ := z ∘ Sum.inr
    have hz_eq : z = Sum.elim lam v := by funext u; cases u <;> rfl
    rw [mfnKKTMatrix_def, fromBlocks_mulVec] at hz
    have htop : mfnGeomBlock y *ᵥ lam + (mfnCoordBlock y)ᵀ *ᵥ v = 0 :=
      funext fun i ↦ congrFun hz (Sum.inl i)
    have hbot : mfnCoordBlock y *ᵥ lam = 0 := funext fun u ↦ by
      simpa only [Sum.elim_inr, zero_mulVec, add_zero, Pi.zero_apply] using congrFun hz (Sum.inr u)
    have hquad : lam ⬝ᵥ (mfnGeomBlock y *ᵥ lam) = 0 := by
      have hd := congrArg (dotProduct lam) htop
      rwa [dotProduct_add, dotProduct_zero, dotProduct_mulVec lam (mfnCoordBlock y)ᵀ v,
        vecMul_transpose, hbot, zero_dotProduct, add_zero] at hd
    rw [dotProduct_mfnGeomBlock_mulVec] at hquad
    have hlam0 : lam = 0 :=
      hlam_inj lam hbot (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
    have hv0 : v = 0 := hv_inj v (by simpa only [hlam0, mulVec_zero, zero_add] using htop)
    rw [hz_eq, hlam0, hv0]; funext u; cases u <;> rfl

/-- **Unique KKT Solvability and Minimum Frobenius Norm Optimality**: when `mfnKKTMatrix` is
invertible, every residual vector `r : m → ℝ` admits a unique KKT solution `(lam, c, g)` and
`(c, g, mfnHessianFromMult (mfnShift x₀ nodes) lam)` is the unique global minimizer of `‖H'‖`
among all interpolating triples `(c', g', H')`. -/
theorem existsUnique_mfn_optimal_of_isUnit [DecidableEq ι] [DecidableEq m]
    (x₀ : EuclideanSpace ℝ ι) (nodes : m → EuclideanSpace ℝ ι)
    (hW : IsUnit (mfnKKTMatrix (mfnShift x₀ nodes))) (r : m → ℝ) :
    ∃! sol : (m → ℝ) × ℝ × EuclideanSpace ℝ ι,
      mfnKKTMatrix (mfnShift x₀ nodes) *ᵥ
        Sum.elim sol.1 (Sum.elim (fun _ : Unit ↦ sol.2.1) sol.2.2.ofLp) = Sum.elim r 0 ∧
      (∀ (c' : ℝ) (g' : EuclideanSpace ℝ ι) (H' : Matrix.SymmFrobenius ι),
        (∀ i : m, quadraticModel c' g'
          (Matrix.toEuclideanCLM (𝕜 := ℝ) H'.toMatrix) x₀ (nodes i) = r i) →
        ‖mfnHessianFromMult (mfnShift x₀ nodes) sol.1‖ ≤ ‖H'‖ ∧
          (‖H'‖ ≤ ‖mfnHessianFromMult (mfnShift x₀ nodes) sol.1‖ →
            c' = sol.2.1 ∧ g' = sol.2.2 ∧
              H' = mfnHessianFromMult (mfnShift x₀ nodes) sol.1)) := by
  set y := mfnShift x₀ nodes; set W := mfnKKTMatrix y
  let z : m ⊕ (Unit ⊕ ι) → ℝ := W⁻¹ *ᵥ Sum.elim r 0
  let lam : m → ℝ := z ∘ Sum.inl; let c : ℝ := z (Sum.inr (Sum.inl ()))
  let g : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun k ↦ z (Sum.inr (Sum.inr k)))
  have hz_elim : Sum.elim lam (Sum.elim (fun _ : Unit ↦ c) g.ofLp) = z := by
    funext u; rcases u with i | (⟨⟩ | k) <;> rfl
  have hWz : W *ᵥ Sum.elim lam (Sum.elim (fun _ : Unit ↦ c) g.ofLp) = Sum.elim r 0 := by
    rw [hz_elim, mulVec_mulVec, mul_nonsing_inv W ((isUnit_iff_isUnit_det W).mp hW), one_mulVec]
  obtain ⟨hsum, hy, hfeas⟩ := (mfnKKTMatrix_mulVec_shift_iff x₀ nodes r lam c g).mp hWz
  obtain ⟨hv_inj, _⟩ := (isUnit_mfnKKTMatrix_iff y).mp hW
  refine ⟨(lam, c, g), ⟨hWz, fun c' g' H' hfeas' ↦ ?_⟩, fun ⟨lam', c', g'⟩ ⟨hWz', _⟩ ↦ ?_⟩
  · refine ⟨mfn_norm_le_of_feasible x₀ nodes r hsum hy rfl hfeas hfeas', fun hle ↦ ?_⟩
    have hH_eq : H' = mfnHessianFromMult y lam :=
      mfn_eq_of_feasible_of_norm_eq x₀ nodes r hsum hy rfl hfeas hfeas' hle
    have hv0 := hv_inj (Sum.elim (fun _ : Unit ↦ c' - c) (g' - g).ofLp) <| funext fun i ↦ by
      rw [transpose_mfnCoordBlock_mulVec_apply, Pi.zero_apply]
      have hi := hfeas i; have hi' := hfeas' i; rw [hH_eq] at hi'
      rw [quadraticModel_def] at hi hi'
      change c' - c + ⟪g' - g, nodes i - x₀⟫_ℝ = 0; rw [inner_sub_left]; linarith
    exact ⟨sub_eq_zero.mp (congrFun hv0 (Sum.inl ())),
      by ext k; exact sub_eq_zero.mp (congrFun hv0 (Sum.inr k)), hH_eq⟩
  · have hvec_eq := Matrix.mulVec_injective_iff_isUnit.mpr hW (hWz'.trans hWz.symm)
    exact Prod.ext (funext fun i ↦ congrFun hvec_eq (Sum.inl i))
      (Prod.ext (congrFun hvec_eq (Sum.inr (Sum.inl ())))
        (by ext k; exact congrFun hvec_eq (Sum.inr (Sum.inr k))))

end KKTSystem

/-! ### Section 4: Orthogonal congruence and rank-two KKT perturbations -/

section CongruenceMatrix
variable {ι m : Type*} [DecidableEq m]

/-- Block-diagonal congruence matrix `Q_P = diag(I_m, 1, P)` associated with `P : Matrix ι ι ℝ`. -/
def mfnCongruenceMatrix (P : Matrix ι ι ℝ) :
    Matrix (m ⊕ (Unit ⊕ ι)) (m ⊕ (Unit ⊕ ι)) ℝ :=
  Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks 1 0 0 P)

lemma mfnCongruenceMatrix_def (P : Matrix ι ι ℝ) :
    mfnCongruenceMatrix (m := m) P = Matrix.fromBlocks 1 0 0 (Matrix.fromBlocks 1 0 0 P) := by rfl

end CongruenceMatrix

section OrthogonalCongruence
variable {ι m : Type*} [Fintype ι]

/-- Orthogonal invariance of `mfnGeomBlock` under `y i ↦ WithLp.toLp 2 (P *ᵥ (y i).ofLp)` when
`Pᵀ * P = 1`. -/
theorem mfnGeomBlock_orth [DecidableEq ι] {P : Matrix ι ι ℝ} (hP : Pᵀ * P = 1)
    (y : m → EuclideanSpace ℝ ι) :
    mfnGeomBlock (fun i ↦ WithLp.toLp 2 (P *ᵥ (y i).ofLp)) = mfnGeomBlock y := by
  ext i j; simp only [mfnGeomBlock_apply]; congr 2
  calc
    ⟪(WithLp.toLp 2 (P *ᵥ (y i).ofLp) : EuclideanSpace ℝ ι),
        WithLp.toLp 2 (P *ᵥ (y j).ofLp)⟫_ℝ
      = (P *ᵥ (y i).ofLp) ⬝ᵥ (P *ᵥ (y j).ofLp) := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
    _ = (y i).ofLp ⬝ᵥ ((Pᵀ * P) *ᵥ (y j).ofLp) := by
          rw [dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec]
    _ = ⟪y i, y j⟫_ℝ := by
          rw [hP, one_mulVec]
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

/-- Transformation of `mfnCoordBlock` under `y i ↦ WithLp.toLp 2 (P *ᵥ (y i).ofLp)`. -/
theorem mfnCoordBlock_orth (P : Matrix ι ι ℝ) (y : m → EuclideanSpace ℝ ι) :
    mfnCoordBlock (fun i ↦ WithLp.toLp 2 (P *ᵥ (y i).ofLp)) =
      Matrix.fromBlocks 1 0 0 P * mfnCoordBlock y := by
  ext r i; rcases r with ⟨⟩ | k
  · simp only [mfnCoordBlock_apply_inl, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.one_apply_eq,
      Matrix.zero_apply, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
  · simp only [mfnCoordBlock_apply_inr, Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      zero_add, mulVec, dotProduct]

/-- KKT congruence identity `mfnKKTMatrix y_orth = Q_P * mfnKKTMatrix y * Q_Pᵀ` for `Pᵀ * P = 1`. -/
theorem mfnKKTMatrix_orth [Fintype m] [DecidableEq ι] [DecidableEq m]
    {P : Matrix ι ι ℝ} (hP : Pᵀ * P = 1) (y : m → EuclideanSpace ℝ ι) :
    mfnKKTMatrix (fun i ↦ WithLp.toLp 2 (P *ᵥ (y i).ofLp)) =
      mfnCongruenceMatrix P * mfnKKTMatrix y * (mfnCongruenceMatrix P)ᵀ := by
  rw [mfnKKTMatrix_def, mfnGeomBlock_orth hP, mfnCoordBlock_orth, mfnKKTMatrix_def,
    mfnCongruenceMatrix_def, fromBlocks_transpose, fromBlocks_transpose]
  simp only [transpose_one, transpose_zero, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1; rw [transpose_mul, fromBlocks_transpose, transpose_one, transpose_zero, transpose_zero]

/-- When `Pᵀ * P = 1`, `mfnCongruenceMatrix P` satisfies `Qᵀ * Q = 1`. -/
theorem transpose_mul_mfnCongruenceMatrix [Fintype m] [DecidableEq ι] [DecidableEq m]
    {P : Matrix ι ι ℝ} (hP : Pᵀ * P = 1) :
    (mfnCongruenceMatrix (m := m) P)ᵀ * mfnCongruenceMatrix (m := m) P = 1 := by
  rw [mfnCongruenceMatrix_def, fromBlocks_transpose, fromBlocks_transpose]
  simp only [transpose_one, transpose_zero, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, hP, fromBlocks_one]

/-- In finite dimensions, `Pᵀ * P = 1` implies `Q * Qᵀ = 1` for `Q = mfnCongruenceMatrix P`. -/
theorem mul_transpose_mfnCongruenceMatrix [Fintype m] [DecidableEq ι] [DecidableEq m]
    {P : Matrix ι ι ℝ} (hP : Pᵀ * P = 1) :
    mfnCongruenceMatrix (m := m) P * (mfnCongruenceMatrix (m := m) P)ᵀ = 1 :=
  mul_eq_one_comm.mp (transpose_mul_mfnCongruenceMatrix hP)

/-- Orthogonal determinant invariance `(mfnKKTMatrix y_orth).det = (mfnKKTMatrix y).det`. -/
theorem det_mfnKKTMatrix_orth [Fintype m] [DecidableEq ι] [DecidableEq m]
    {P : Matrix ι ι ℝ} (hP : Pᵀ * P = 1) (y : m → EuclideanSpace ℝ ι) :
    (mfnKKTMatrix (fun i ↦ WithLp.toLp 2 (P *ᵥ (y i).ofLp))).det = (mfnKKTMatrix y).det := by
  have hQsq :
      (mfnCongruenceMatrix (m := m) P).det * (mfnCongruenceMatrix (m := m) P)ᵀ.det = 1 := by
    rw [← det_mul, mul_transpose_mfnCongruenceMatrix hP, det_one]
  rw [mfnKKTMatrix_orth hP, det_mul, det_mul]; linear_combination (mfnKKTMatrix y).det * hQsq

/-- Orthogonal nonsingularity invariance
`IsUnit (mfnKKTMatrix y_orth) ↔ IsUnit (mfnKKTMatrix y)`. -/
theorem isUnit_mfnKKTMatrix_orth_iff [Fintype m] [DecidableEq ι] [DecidableEq m]
    {P : Matrix ι ι ℝ} (hP : Pᵀ * P = 1) (y : m → EuclideanSpace ℝ ι) :
    IsUnit (mfnKKTMatrix (fun i ↦ WithLp.toLp 2 (P *ᵥ (y i).ofLp))) ↔
      IsUnit (mfnKKTMatrix y) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, det_mfnKKTMatrix_orth hP]

/-- Orthogonal congruence formula `(mfnKKTMatrix y_orth)⁻¹ = Q_P * (mfnKKTMatrix y)⁻¹ * Q_Pᵀ`. -/
theorem inv_mfnKKTMatrix_orth [Fintype m] [DecidableEq ι] [DecidableEq m]
    {P : Matrix ι ι ℝ} (hP : Pᵀ * P = 1) {y : m → EuclideanSpace ℝ ι}
    (hW : IsUnit (mfnKKTMatrix y)) :
    (mfnKKTMatrix (fun i ↦ WithLp.toLp 2 (P *ᵥ (y i).ofLp)))⁻¹ =
      mfnCongruenceMatrix P * (mfnKKTMatrix y)⁻¹ * (mfnCongruenceMatrix P)ᵀ := by
  apply inv_eq_right_inv; rw [mfnKKTMatrix_orth hP]
  set Q := mfnCongruenceMatrix (m := m) P; set W := mfnKKTMatrix y
  calc
    (Q * W * Qᵀ) * (Q * W⁻¹ * Qᵀ) = Q * W * (Qᵀ * Q) * W⁻¹ * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (W * W⁻¹) * Qᵀ := by
          rw [transpose_mul_mfnCongruenceMatrix hP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW), Matrix.mul_one,
            mul_transpose_mfnCongruenceMatrix hP]

end OrthogonalCongruence

section Perturbations
variable {ι m : Type*} [Fintype ι] [DecidableEq m]

/-- Rank-two perturbation vector `w_t : m ⊕ (Unit ⊕ ι) → ℝ` induced by replacing a single shifted
node `y t` with `y_new`. -/
noncomputable def mfnSingleReplaceVec (y : m → EuclideanSpace ℝ ι) (t : m)
    (y_new : EuclideanSpace ℝ ι) : m ⊕ (Unit ⊕ ι) → ℝ
  | Sum.inl i =>
      if i = t then (1 / 4 : ℝ) * (‖y_new‖ ^ 4 - ‖y t‖ ^ 4)
      else (1 / 2 : ℝ) * (⟪y i, y_new⟫_ℝ ^ 2 - ⟪y i, y t⟫_ℝ ^ 2)
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr j) => y_new.ofLp j - (y t).ofLp j

@[simp] lemma mfnSingleReplaceVec_inl_self (y : m → EuclideanSpace ℝ ι) (t : m)
    (y_new : EuclideanSpace ℝ ι) :
    mfnSingleReplaceVec y t y_new (Sum.inl t) = (1 / 4 : ℝ) * (‖y_new‖ ^ 4 - ‖y t‖ ^ 4) := by
  simp [mfnSingleReplaceVec]

/-- Off-diagonal multiplier component of `mfnSingleReplaceVec` for `i ≠ t`. -/
lemma mfnSingleReplaceVec_inl_of_ne (y : m → EuclideanSpace ℝ ι) {t i : m} (hi : i ≠ t)
    (y_new : EuclideanSpace ℝ ι) :
    mfnSingleReplaceVec y t y_new (Sum.inl i) =
      (1 / 2 : ℝ) * (⟪y i, y_new⟫_ℝ ^ 2 - ⟪y i, y t⟫_ℝ ^ 2) := by simp [mfnSingleReplaceVec, hi]

@[simp] lemma mfnSingleReplaceVec_inr_inl (y : m → EuclideanSpace ℝ ι) (t : m)
    (y_new : EuclideanSpace ℝ ι) (u : Unit) :
    mfnSingleReplaceVec y t y_new (Sum.inr (Sum.inl u)) = 0 := by rfl

@[simp] lemma mfnSingleReplaceVec_inr_inr (y : m → EuclideanSpace ℝ ι) (t : m)
    (y_new : EuclideanSpace ℝ ι) (j : ι) :
    mfnSingleReplaceVec y t y_new (Sum.inr (Sum.inr j)) = y_new.ofLp j - (y t).ofLp j := by rfl

/-- **Single-Point Replacement Rank-Two KKT Perturbation**: replacing node `t` by `y_new` shifts
`mfnKKTMatrix y` by `rankTwoSymmPerturb (Sum.inl t) (mfnSingleReplaceVec y t y_new)`. -/
theorem mfnKKTMatrix_update_single_eq [DecidableEq ι] (y : m → EuclideanSpace ℝ ι) (t : m)
    (y_new : EuclideanSpace ℝ ι) :
    mfnKKTMatrix (Function.update y t y_new) =
      mfnKKTMatrix y + rankTwoSymmPerturb (Sum.inl t) (mfnSingleReplaceVec y t y_new) := by
  ext u v; rcases u with i | r <;> rcases v with i' | r'
  · simp only [mfnKKTMatrix_def, fromBlocks_apply₁₁, mfnGeomBlock_apply, Matrix.add_apply,
      rankTwoSymmPerturb_apply, Pi.single_apply, Sum.inl.injEq]
    by_cases hi : i = t <;> by_cases hi' : i' = t
    · subst hi; subst hi'
      simp only [Function.update_self, ↓reduceIte, mfnSingleReplaceVec_inl_self,
        real_inner_self_eq_norm_sq]; ring
    · subst hi
      simp only [Function.update_self, Function.update_of_ne hi', hi', ↓reduceIte,
        mfnSingleReplaceVec_inl_of_ne y hi']
      rw [real_inner_comm y_new (y i'), real_inner_comm (y i) (y i')]; ring
    · subst hi'
      simp only [Function.update_self, Function.update_of_ne hi, hi, ↓reduceIte,
        mfnSingleReplaceVec_inl_of_ne y hi]; ring
    · simp [hi, hi']
  · rcases r' with ⟨⟩ | j'
    · simp [mfnKKTMatrix_def, rankTwoSymmPerturb_apply, Pi.single_apply]
    · simp only [mfnKKTMatrix_def, fromBlocks_apply₁₂, transpose_apply, mfnCoordBlock_apply_inr,
        Matrix.add_apply, rankTwoSymmPerturb_apply, Pi.single_apply, Sum.inl.injEq, reduceCtorEq,
        ↓reduceIte, mul_zero, add_zero, mfnSingleReplaceVec_inr_inr]
      by_cases hi : i = t
      · subst hi; simp
      · simp [hi]
  · rcases r with ⟨⟩ | j
    · simp [mfnKKTMatrix_def, rankTwoSymmPerturb_apply, Pi.single_apply]
    · simp only [mfnKKTMatrix_def, fromBlocks_apply₂₁, mfnCoordBlock_apply_inr, Matrix.add_apply,
        rankTwoSymmPerturb_apply, Pi.single_apply, reduceCtorEq, ↓reduceIte, zero_mul, zero_add,
        Sum.inl.injEq, mfnSingleReplaceVec_inr_inr]
      by_cases hi' : i' = t
      · subst hi'; simp
      · simp [hi']
  · simp [mfnKKTMatrix_def, rankTwoSymmPerturb_apply]

end Perturbations

section Reflection
variable {ι m : Type*}

/-- Coordinate-hyperplane Householder reflection `F_t = I - 2 e_t e_tᵀ`. -/
def coordReflect [DecidableEq ι] (t : ι) : Matrix ι ι ℝ := 1 - (2 : ℝ) • Matrix.single t t 1

lemma coordReflect_def [DecidableEq ι] (t : ι) :
    coordReflect t = 1 - (2 : ℝ) • Matrix.single t t 1 := by rfl

@[simp] lemma coordReflect_apply [DecidableEq ι] (t i j : ι) :
    coordReflect t i j = (if i = j then 1 else 0) - 2 * if i = t ∧ j = t then 1 else 0 := by
  rw [coordReflect_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]; congr 2
  exact ite_congr (propext ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁.symm, h₂.symm⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁.symm, h₂.symm⟩⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `coordReflect t` is symmetric. -/
theorem isSymm_coordReflect [DecidableEq ι] (t : ι) : (coordReflect t).IsSymm := by
  ext i j; simp only [transpose_apply, coordReflect_apply, eq_comm (a := j) (b := i), and_comm]

/-- `coordReflect t` is orthogonal (`(coordReflect t)ᵀ * coordReflect t = 1`). -/
theorem transpose_mul_coordReflect [Fintype ι] [DecidableEq ι] (t : ι) :
    (coordReflect t)ᵀ * coordReflect t = 1 := by
  rw [(isSymm_coordReflect t).eq, coordReflect_def, Matrix.sub_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
    Matrix.single_mul_single_same, mul_one]
  ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

@[simp] lemma coordReflect_mulVec_apply [Fintype ι] [DecidableEq ι] (t : ι) (v : ι → ℝ) (j : ι) :
    (coordReflect t *ᵥ v) j = if j = t then -v t else v j := by
  simp only [mulVec, dotProduct, coordReflect_apply]
  have hsum : ∑ x : ι, ((if j = x then (1 : ℝ) else 0) -
      2 * if j = t ∧ x = t then 1 else 0) * v x =
      ∑ x : ι, if x = j then (if j = t then -v t else v j) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : x = j
      · subst hx; by_cases hj : x = t
        · subst hj; simp; ring
        · simp [hj]
      · by_cases hj : j = t
        · subst hj; simp [hx, Ne.symm hx]
        · simp [hx, Ne.symm hx, hj]
  rw [hsum, Finset.sum_ite_eq']; simp

/-- Perturbation vector `w_k : m ⊕ (Unit ⊕ ι) → ℝ` (`k = Sum.inr (Sum.inr t)`) for reflecting all
shifted nodes across coordinate hyperplane `t`. -/
def mfnCoordFlipVec (y : m → EuclideanSpace ℝ ι) (t : ι) : m ⊕ (Unit ⊕ ι) → ℝ
  | Sum.inl i => -2 * (y i).ofLp t
  | Sum.inr _ => 0

@[simp] lemma mfnCoordFlipVec_inl (y : m → EuclideanSpace ℝ ι) (t : ι) (i : m) :
    mfnCoordFlipVec y t (Sum.inl i) = -2 * (y i).ofLp t := by rfl

@[simp] lemma mfnCoordFlipVec_inr (y : m → EuclideanSpace ℝ ι) (t : ι) (u : Unit ⊕ ι) :
    mfnCoordFlipVec y t (Sum.inr u) = 0 := by rfl

/-- **Coordinate-Reflection Rank-Two KKT Perturbation**: reflecting all shifted nodes by
`coordReflect t` shifts `mfnKKTMatrix y` by
`rankTwoSymmPerturb (Sum.inr (Sum.inr t)) (mfnCoordFlipVec y t)`. -/
theorem mfnKKTMatrix_coordReflect_eq [Fintype ι] [DecidableEq ι] [DecidableEq m]
    (y : m → EuclideanSpace ℝ ι) (t : ι) :
    mfnKKTMatrix (fun i ↦ WithLp.toLp 2 (coordReflect t *ᵥ (y i).ofLp)) =
      mfnKKTMatrix y + rankTwoSymmPerturb (Sum.inr (Sum.inr t)) (mfnCoordFlipVec y t) := by
  have hgeom := mfnGeomBlock_orth (transpose_mul_coordReflect t) y
  ext u v; rcases u with i | r <;> rcases v with i' | r'
  · simpa only [mfnKKTMatrix_def, fromBlocks_apply₁₁, Matrix.add_apply, rankTwoSymmPerturb_apply,
      Pi.single_apply, reduceCtorEq, ↓reduceIte, zero_mul, mul_zero, add_zero] using
      congrFun (congrFun hgeom i) i'
  · rcases r' with ⟨⟩ | j'
    · simp [mfnKKTMatrix_def, rankTwoSymmPerturb_apply]
    · simp only [mfnKKTMatrix_def, fromBlocks_apply₁₂, transpose_apply, mfnCoordBlock_apply_inr,
        coordReflect_mulVec_apply, Matrix.add_apply, rankTwoSymmPerturb_apply, Pi.single_apply,
        reduceCtorEq, ↓reduceIte, zero_mul, zero_add, Sum.inr.injEq, mfnCoordFlipVec_inl]
      by_cases hj' : j' = t
      · subst hj'; simp; ring
      · simp [hj']
  · rcases r with ⟨⟩ | j
    · simp [mfnKKTMatrix_def, rankTwoSymmPerturb_apply]
    · simp only [mfnKKTMatrix_def, fromBlocks_apply₂₁, mfnCoordBlock_apply_inr,
        coordReflect_mulVec_apply, Matrix.add_apply, rankTwoSymmPerturb_apply, Pi.single_apply,
        Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_zero, add_zero, mfnCoordFlipVec_inl]
      by_cases hj : j = t
      · subst hj; simp; ring
      · simp [hj]
  · simp [mfnKKTMatrix_def, rankTwoSymmPerturb_apply]

/-- For nonsingular `mfnKKTMatrix y`, the Sherman–Morrison–Woodbury capacitance scalar of the
coordinate-reflection perturbation equals `1` unconditionally, and the reflected KKT matrix is
invertible. -/
theorem smwDenom_mfnCoordFlipVec_eq_one [Fintype ι] [Fintype m] [DecidableEq ι] [DecidableEq m]
    {y : m → EuclideanSpace ℝ ι} (hW : IsUnit (mfnKKTMatrix y)) (t : ι) :
    smwDenom (mfnKKTMatrix y)⁻¹ (Sum.inr (Sum.inr t)) (mfnCoordFlipVec y t) = 1 ∧
      IsUnit (mfnKKTMatrix (fun i ↦ WithLp.toLp 2 (coordReflect t *ᵥ (y i).ofLp))) := by
  have hOrth : IsUnit (mfnKKTMatrix (fun i ↦ WithLp.toLp 2 (coordReflect t *ᵥ (y i).ofLp))) :=
    (isUnit_mfnKKTMatrix_orth_iff (transpose_mul_coordReflect t) y).mpr hW
  have hdet_eq := det_mfnKKTMatrix_orth (transpose_mul_coordReflect t) y
  rw [mfnKKTMatrix_coordReflect_eq,
    det_add_rankTwoSymmPerturb (isSymm_mfnKKTMatrix y) hW] at hdet_eq
  have hWdet_ne : (mfnKKTMatrix y).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp hW)
  exact ⟨mul_left_cancel₀ hWdet_ne (by rw [mul_one, hdet_eq]), hOrth⟩

end Reflection

/-! ### Section 5: Orthogonal cross-stencil analytical inverse and `Fin 2` witnesses -/

section CrossStencil
variable {ι : Type*}

/-- Shifted orthogonal cross-stencil of size `1 + 2|ι|` indexed by `Unit ⊕ (ι ⊕ ι)`:
`0` at `Sum.inl ()`, `Δ • e_j` at `Sum.inr (Sum.inl j)`, and `-Δ • e_j` at `Sum.inr (Sum.inr j)`. -/
noncomputable def crossStencilShift [DecidableEq ι] (Δ : ℝ) :
    Unit ⊕ (ι ⊕ ι) → EuclideanSpace ℝ ι
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl j) => Δ • EuclideanSpace.single j 1
  | Sum.inr (Sum.inr j) => -(Δ • EuclideanSpace.single j 1)

@[simp] lemma crossStencilShift_inl [DecidableEq ι] (Δ : ℝ) (u : Unit) :
    crossStencilShift Δ (Sum.inl u) = (0 : EuclideanSpace ℝ ι) := by rfl

@[simp] lemma crossStencilShift_inr_inl [DecidableEq ι] (Δ : ℝ) (j : ι) :
    crossStencilShift Δ (Sum.inr (Sum.inl j)) = Δ • EuclideanSpace.single j (1 : ℝ) := by rfl

@[simp] lemma crossStencilShift_inr_inr [DecidableEq ι] (Δ : ℝ) (j : ι) :
    crossStencilShift Δ (Sum.inr (Sum.inr j)) = -(Δ • EuclideanSpace.single j (1 : ℝ)) := by rfl

/-- Exact closed-form KKT linear solver for the orthogonal cross-stencil at any radius `Δ`. -/
noncomputable def crossStencilSolve [Fintype ι] (Δ : ℝ)
    (rhs : (Unit ⊕ (ι ⊕ ι)) ⊕ (Unit ⊕ ι) → ℝ) : (Unit ⊕ (ι ⊕ ι)) ⊕ (Unit ⊕ ι) → ℝ
  | Sum.inl (Sum.inl _) =>
      rhs (Sum.inr (Sum.inl ())) +
        (2 * (Fintype.card ι : ℝ) / Δ ^ 4) * rhs (Sum.inl (Sum.inl ())) -
        (1 / Δ ^ 4) * ∑ j : ι,
          (rhs (Sum.inl (Sum.inr (Sum.inl j))) + rhs (Sum.inl (Sum.inr (Sum.inr j))))
  | Sum.inl (Sum.inr (Sum.inl j)) =>
      (rhs (Sum.inl (Sum.inr (Sum.inl j))) + rhs (Sum.inl (Sum.inr (Sum.inr j))) -
          2 * rhs (Sum.inl (Sum.inl ()))) / (2 * Δ ^ 4) + rhs (Sum.inr (Sum.inr j)) / (2 * Δ)
  | Sum.inl (Sum.inr (Sum.inr j)) =>
      (rhs (Sum.inl (Sum.inr (Sum.inl j))) + rhs (Sum.inl (Sum.inr (Sum.inr j))) -
          2 * rhs (Sum.inl (Sum.inl ()))) / (2 * Δ ^ 4) - rhs (Sum.inr (Sum.inr j)) / (2 * Δ)
  | Sum.inr (Sum.inl _) => rhs (Sum.inl (Sum.inl ()))
  | Sum.inr (Sum.inr j) =>
      (rhs (Sum.inl (Sum.inr (Sum.inl j))) - rhs (Sum.inl (Sum.inr (Sum.inr j)))) / (2 * Δ)

@[simp] lemma crossStencilSolve_lam_zero [Fintype ι] (Δ : ℝ)
    (rhs : (Unit ⊕ (ι ⊕ ι)) ⊕ (Unit ⊕ ι) → ℝ) (u : Unit) :
    crossStencilSolve Δ rhs (Sum.inl (Sum.inl u)) =
      rhs (Sum.inr (Sum.inl ())) +
        (2 * (Fintype.card ι : ℝ) / Δ ^ 4) * rhs (Sum.inl (Sum.inl ())) -
        (1 / Δ ^ 4) * ∑ j : ι,
          (rhs (Sum.inl (Sum.inr (Sum.inl j))) + rhs (Sum.inl (Sum.inr (Sum.inr j)))) := by rfl

@[simp] lemma crossStencilSolve_lam_pos [Fintype ι] (Δ : ℝ)
    (rhs : (Unit ⊕ (ι ⊕ ι)) ⊕ (Unit ⊕ ι) → ℝ) (j : ι) :
    crossStencilSolve Δ rhs (Sum.inl (Sum.inr (Sum.inl j))) =
      (rhs (Sum.inl (Sum.inr (Sum.inl j))) + rhs (Sum.inl (Sum.inr (Sum.inr j))) -
          2 * rhs (Sum.inl (Sum.inl ()))) / (2 * Δ ^ 4) + rhs (Sum.inr (Sum.inr j)) / (2 * Δ) := by
  rfl

@[simp] lemma crossStencilSolve_lam_neg [Fintype ι] (Δ : ℝ)
    (rhs : (Unit ⊕ (ι ⊕ ι)) ⊕ (Unit ⊕ ι) → ℝ) (j : ι) :
    crossStencilSolve Δ rhs (Sum.inl (Sum.inr (Sum.inr j))) =
      (rhs (Sum.inl (Sum.inr (Sum.inl j))) + rhs (Sum.inl (Sum.inr (Sum.inr j))) -
          2 * rhs (Sum.inl (Sum.inl ()))) / (2 * Δ ^ 4) - rhs (Sum.inr (Sum.inr j)) / (2 * Δ) := by
  rfl

@[simp] lemma crossStencilSolve_const [Fintype ι] (Δ : ℝ)
    (rhs : (Unit ⊕ (ι ⊕ ι)) ⊕ (Unit ⊕ ι) → ℝ) (u : Unit) :
    crossStencilSolve Δ rhs (Sum.inr (Sum.inl u)) = rhs (Sum.inl (Sum.inl ())) := by rfl

@[simp] lemma crossStencilSolve_grad [Fintype ι] (Δ : ℝ)
    (rhs : (Unit ⊕ (ι ⊕ ι)) ⊕ (Unit ⊕ ι) → ℝ) (j : ι) :
    crossStencilSolve Δ rhs (Sum.inr (Sum.inr j)) =
      (rhs (Sum.inl (Sum.inr (Sum.inl j))) - rhs (Sum.inl (Sum.inr (Sum.inr j)))) / (2 * Δ) := by
  rfl

/-- Explicit analytical inverse matrix of `mfnKKTMatrix (crossStencilShift Δ)` whose columns are
`crossStencilSolve Δ (Pi.single col 1)`. -/
noncomputable def crossStencilInv [Fintype ι] [DecidableEq ι] (Δ : ℝ) :
    Matrix ((Unit ⊕ (ι ⊕ ι)) ⊕ (Unit ⊕ ι)) ((Unit ⊕ (ι ⊕ ι)) ⊕ (Unit ⊕ ι)) ℝ :=
  Matrix.of fun row col ↦ crossStencilSolve Δ (Pi.single col 1) row

lemma crossStencilInv_def [Fintype ι] [DecidableEq ι] (Δ : ℝ) :
    crossStencilInv (ι := ι) Δ =
      Matrix.of fun row col ↦ crossStencilSolve Δ (Pi.single col 1) row := by rfl

@[simp] lemma crossStencilInv_apply [Fintype ι] [DecidableEq ι] (Δ : ℝ)
    (row col : (Unit ⊕ (ι ⊕ ι)) ⊕ (Unit ⊕ ι)) :
    crossStencilInv Δ row col = crossStencilSolve Δ (Pi.single col 1) row := by rfl

private lemma ofLp_single_apply [DecidableEq ι] (j : ι) (a : ℝ) (k : ι) :
    (EuclideanSpace.single j a : EuclideanSpace ℝ ι).ofLp k = if k = j then a else 0 := by
  rw [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]

private lemma inner_single_single [Fintype ι] [DecidableEq ι] (j l : ι) :
    ⟪(EuclideanSpace.single j 1 : EuclideanSpace ℝ ι), EuclideanSpace.single l 1⟫_ℝ =
      if j = l then 1 else 0 := by
  rw [EuclideanSpace.inner_single_right, ofLp_single_apply]
  by_cases h : j = l <;> simp [h, eq_comm]

private lemma mfnGeomBlock_crossStencil_apply_axis [Fintype ι] [DecidableEq ι] (Δ : ℝ) (j : ι)
    (q : Unit ⊕ (ι ⊕ ι)) :
    mfnGeomBlock (crossStencilShift (ι := ι) Δ) (Sum.inr (Sum.inl j)) q =
      (match q with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl l) | Sum.inr (Sum.inr l) =>
          if j = l then (1 / 2 : ℝ) * Δ ^ 4 else 0) ∧
    mfnGeomBlock (crossStencilShift (ι := ι) Δ) (Sum.inr (Sum.inr j)) q =
      (match q with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl l) | Sum.inr (Sum.inr l) =>
          if j = l then (1 / 2 : ℝ) * Δ ^ 4 else 0) := by
  refine ⟨?_, ?_⟩ <;> rcases q with ⟨⟩ | (l | l) <;>
    simp only [mfnGeomBlock_apply, crossStencilShift_inl, crossStencilShift_inr_inl,
      crossStencilShift_inr_inr, inner_zero_right, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_smul_left, real_inner_smul_right, inner_single_single]
  · ring
  · by_cases hjl : j = l; · { subst hjl; simp; ring }; · simp [hjl]
  · by_cases hjl : j = l; · { subst hjl; simp; ring }; · simp [hjl]
  · ring
  · by_cases hjl : j = l; · { subst hjl; simp; ring }; · simp [hjl]
  · by_cases hjl : j = l; · { subst hjl; simp; ring }; · simp [hjl]

/-- Exact linear-system verification: for `Δ ≠ 0` and every right-hand side `rhs`,
`mfnKKTMatrix (crossStencilShift Δ) *ᵥ crossStencilSolve Δ rhs = rhs`. -/
theorem mfnKKTMatrix_crossStencil_mulVec_solve [Fintype ι] [DecidableEq ι] {Δ : ℝ} (hΔ : Δ ≠ 0)
    (rhs : (Unit ⊕ (ι ⊕ ι)) ⊕ (Unit ⊕ ι) → ℝ) :
    mfnKKTMatrix (crossStencilShift Δ) *ᵥ crossStencilSolve Δ rhs = rhs := by
  have hΔ4 : Δ ^ 4 ≠ 0 := pow_ne_zero 4 hΔ
  rw [mfnKKTMatrix_def, fromBlocks_mulVec]; funext idx
  rcases idx with (⟨⟩ | (j | j)) | (⟨⟩ | j)
  · simp only [Sum.elim_inl, Pi.add_apply, mulVec, dotProduct, mfnGeomBlock_apply,
      crossStencilShift_inl, inner_zero_left, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, transpose_apply,
      Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, mfnCoordBlock_apply_inl,
      mfnCoordBlock_apply_inr, WithLp.ofLp_zero, Pi.zero_apply, one_mul,
      Function.comp_apply, crossStencilSolve_const, add_zero]
  · have hpos := fun q ↦ (mfnGeomBlock_crossStencil_apply_axis (ι := ι) Δ j q).1
    simp only [Sum.elim_inl, Pi.add_apply, mulVec, dotProduct, Fintype.sum_sum_type,
      Finset.univ_unique, Finset.sum_singleton, hpos, zero_mul, zero_add, ite_mul,
      transpose_apply, mfnCoordBlock_apply_inl, mfnCoordBlock_apply_inr,
      crossStencilShift_inr_inl, WithLp.ofLp_smul, Pi.smul_apply, ofLp_single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, one_mul, Function.comp_apply]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      crossStencilSolve_lam_pos, crossStencilSolve_lam_neg, crossStencilSolve_const,
      crossStencilSolve_grad]; field_simp [hΔ, hΔ4]; ring
  · have hneg := fun q ↦ (mfnGeomBlock_crossStencil_apply_axis (ι := ι) Δ j q).2
    simp only [Sum.elim_inl, Pi.add_apply, mulVec, dotProduct, Fintype.sum_sum_type,
      Finset.univ_unique, Finset.sum_singleton, hneg, zero_mul, zero_add, ite_mul,
      transpose_apply, mfnCoordBlock_apply_inl, mfnCoordBlock_apply_inr,
      crossStencilShift_inr_inr, WithLp.ofLp_neg, WithLp.ofLp_smul, Pi.neg_apply, Pi.smul_apply,
      ofLp_single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, one_mul, neg_mul,
      Function.comp_apply]
    have hsum_neg :
        (∑ x : ι, -(if x = j then Δ * crossStencilSolve Δ rhs (Sum.inr (Sum.inr x)) else 0)) =
          -Δ * crossStencilSolve Δ rhs (Sum.inr (Sum.inr j)) := by
      have heq : ∀ x : ι,
          -(if x = j then Δ * crossStencilSolve Δ rhs (Sum.inr (Sum.inr x)) else 0) =
          if x = j then -Δ * crossStencilSolve Δ rhs (Sum.inr (Sum.inr x)) else 0 := fun x ↦ by
        by_cases hxj : x = j <;> simp [hxj]
      simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum_neg]; simp only [crossStencilSolve_lam_pos, crossStencilSolve_lam_neg,
      crossStencilSolve_const, crossStencilSolve_grad]; field_simp [hΔ, hΔ4]; ring
  · simp only [Sum.elim_inr, zero_mulVec, add_zero, mulVec, dotProduct, Fintype.sum_sum_type,
      Finset.univ_unique, Finset.sum_singleton, mfnCoordBlock_apply_inl, one_mul,
      Function.comp_apply, crossStencilSolve_lam_zero, crossStencilSolve_lam_pos,
      crossStencilSolve_lam_neg]
    have hpair :
        (∑ x : ι, ((rhs (Sum.inl (Sum.inr (Sum.inl x))) + rhs (Sum.inl (Sum.inr (Sum.inr x))) -
            2 * rhs (Sum.inl (Sum.inl ()))) / (2 * Δ ^ 4) + rhs (Sum.inr (Sum.inr x)) / (2 * Δ))) +
          (∑ x : ι, ((rhs (Sum.inl (Sum.inr (Sum.inl x))) + rhs (Sum.inl (Sum.inr (Sum.inr x))) -
            2 * rhs (Sum.inl (Sum.inl ()))) / (2 * Δ ^ 4) - rhs (Sum.inr (Sum.inr x)) / (2 * Δ))) =
          (1 / Δ ^ 4) * (∑ x : ι, (rhs (Sum.inl (Sum.inr (Sum.inl x))) +
            rhs (Sum.inl (Sum.inr (Sum.inr x))))) -
            (2 * (Fintype.card ι : ℝ) / Δ ^ 4) * rhs (Sum.inl (Sum.inl ())) := by
      rw [← Finset.sum_add_distrib]
      have hpoint :
          ∑ x : ι, (((rhs (Sum.inl (Sum.inr (Sum.inl x))) + rhs (Sum.inl (Sum.inr (Sum.inr x))) -
              2 * rhs (Sum.inl (Sum.inl ()))) / (2 * Δ ^ 4) +
              rhs (Sum.inr (Sum.inr x)) / (2 * Δ)) +
            ((rhs (Sum.inl (Sum.inr (Sum.inl x))) + rhs (Sum.inl (Sum.inr (Sum.inr x))) -
              2 * rhs (Sum.inl (Sum.inl ()))) / (2 * Δ ^ 4) -
              rhs (Sum.inr (Sum.inr x)) / (2 * Δ))) =
            ∑ x : ι, ((1 / Δ ^ 4) * (rhs (Sum.inl (Sum.inr (Sum.inl x))) +
              rhs (Sum.inl (Sum.inr (Sum.inr x)))) - (2 / Δ ^ 4) * rhs (Sum.inl (Sum.inl ()))) :=
        Finset.sum_congr rfl fun x _ ↦ by field_simp [hΔ, hΔ4]; ring
      rw [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]; ring
    rw [hpair]; ring
  · simp only [Sum.elim_inr, zero_mulVec, add_zero, mulVec, dotProduct, Fintype.sum_sum_type,
      Finset.univ_unique, Finset.sum_singleton, mfnCoordBlock_apply_inr, crossStencilShift_inl,
      crossStencilShift_inr_inl, crossStencilShift_inr_inr, WithLp.ofLp_zero, Pi.zero_apply,
      zero_mul, zero_add, WithLp.ofLp_smul, WithLp.ofLp_neg, Pi.neg_apply, Pi.smul_apply,
      ofLp_single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Function.comp_apply]
    have hsum1 :
        ∑ x : ι, (if j = x then Δ else 0) *
            crossStencilSolve Δ rhs (Sum.inl (Sum.inr (Sum.inl x))) =
          Δ * crossStencilSolve Δ rhs (Sum.inl (Sum.inr (Sum.inl j))) := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hsum2 :
        ∑ x : ι, -(if j = x then Δ else 0) *
            crossStencilSolve Δ rhs (Sum.inl (Sum.inr (Sum.inr x))) =
          -Δ * crossStencilSolve Δ rhs (Sum.inl (Sum.inr (Sum.inr j))) := by
      have heq : ∀ x : ι, -(if j = x then Δ else 0) *
          crossStencilSolve Δ rhs (Sum.inl (Sum.inr (Sum.inr x))) =
          if j = x then -Δ * crossStencilSolve Δ rhs (Sum.inl (Sum.inr (Sum.inr x))) else 0 :=
        fun x ↦ by by_cases hjx : j = x <;> simp [hjx]
      simp only [heq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum1, hsum2, crossStencilSolve_lam_pos, crossStencilSolve_lam_neg]
    field_simp [hΔ, hΔ4]; ring

/-- Right-inverse matrix identity
`mfnKKTMatrix (crossStencilShift Δ) * crossStencilInv Δ = 1` for `Δ ≠ 0`. -/
theorem mfnKKTMatrix_crossStencil_mul_inv [Fintype ι] [DecidableEq ι] {Δ : ℝ} (hΔ : Δ ≠ 0) :
    mfnKKTMatrix (crossStencilShift (ι := ι) Δ) * crossStencilInv (ι := ι) Δ = 1 := by
  ext row col
  have hcol :
      (mfnKKTMatrix (crossStencilShift (ι := ι) Δ) * crossStencilInv (ι := ι) Δ) row col =
        (mfnKKTMatrix (crossStencilShift (ι := ι) Δ) *ᵥ
          (fun u ↦ crossStencilInv (ι := ι) Δ u col)) row := by
    simp only [Matrix.mul_apply, mulVec, dotProduct]
  have hfun : (fun u ↦ crossStencilInv (ι := ι) Δ u col) = crossStencilSolve Δ (Pi.single col 1) :=
    funext fun u ↦ crossStencilInv_apply Δ u col
  rw [hcol, hfun, mfnKKTMatrix_crossStencil_mulVec_solve hΔ, Matrix.one_apply, Pi.single_apply,
    eq_comm]

/-- Left-inverse matrix identity
`crossStencilInv Δ * mfnKKTMatrix (crossStencilShift Δ) = 1` for `Δ ≠ 0`. -/
theorem crossStencilInv_mul_mfnKKTMatrix_crossStencil [Fintype ι] [DecidableEq ι] {Δ : ℝ}
    (hΔ : Δ ≠ 0) :
    crossStencilInv (ι := ι) Δ * mfnKKTMatrix (crossStencilShift (ι := ι) Δ) = 1 :=
  mul_eq_one_comm.mp (mfnKKTMatrix_crossStencil_mul_inv hΔ)

/-- **Orthogonal Cross-Stencil Nonsingularity**: for `Δ ≠ 0`, `mfnKKTMatrix (crossStencilShift Δ)`
is invertible. -/
theorem isUnit_mfnKKTMatrix_crossStencil [Fintype ι] [DecidableEq ι] {Δ : ℝ} (hΔ : Δ ≠ 0) :
    IsUnit (mfnKKTMatrix (crossStencilShift (ι := ι) Δ)) :=
  ⟨⟨mfnKKTMatrix (crossStencilShift Δ), crossStencilInv Δ,
    mfnKKTMatrix_crossStencil_mul_inv hΔ, crossStencilInv_mul_mfnKKTMatrix_crossStencil hΔ⟩, rfl⟩

/-- **Orthogonal Cross-Stencil Analytical Inverse**: for `Δ ≠ 0`,
`(mfnKKTMatrix (crossStencilShift Δ))⁻¹ = crossStencilInv Δ` and linear solves are given by
`crossStencilSolve Δ`. -/
theorem inv_mfnKKTMatrix_crossStencil [Fintype ι] [DecidableEq ι] {Δ : ℝ} (hΔ : Δ ≠ 0) :
    (mfnKKTMatrix (crossStencilShift (ι := ι) Δ))⁻¹ = crossStencilInv (ι := ι) Δ ∧
      ∀ rhs : (Unit ⊕ (ι ⊕ ι)) ⊕ (Unit ⊕ ι) → ℝ,
        (mfnKKTMatrix (crossStencilShift (ι := ι) Δ))⁻¹ *ᵥ rhs = crossStencilSolve Δ rhs := by
  refine ⟨inv_eq_right_inv (mfnKKTMatrix_crossStencil_mul_inv hΔ), fun rhs ↦ ?_⟩
  have hW := isUnit_mfnKKTMatrix_crossStencil (ι := ι) hΔ
  apply Matrix.mulVec_injective_iff_isUnit.mpr hW
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW), one_mulVec,
    mfnKKTMatrix_crossStencil_mulVec_solve hΔ]

end CrossStencil

section Witnesses

/-- Positive `Fin 2` cross-stencil witness (`5` nodes in `EuclideanSpace ℝ (Fin 2)` with `Δ = 1`):
`mfnKKTMatrix` is invertible (`8 × 8`), its inverse equals `crossStencilInv 1`, and for the
residual data `r = (1, 4, 2, 5, 1)` (`r₀ = 1`, `r⁺ = (4, 5)`, `r⁻ = (2, 1)`) the unique KKT
solution recovers `c = 1`, `g = (1, 2)`, `lam₀ = -8`, `lam⁺ = (2, 2)`, `lam⁻ = (2, 2)` with
diagonal Hessian `diag(4, 4)` of squared Frobenius norm `32`. -/
private theorem finTwo_crossStencil_kkt_witness :
    let y := crossStencilShift (ι := Fin 2) 1
    let r : Unit ⊕ (Fin 2 ⊕ Fin 2) → ℝ := fun idx ↦
      match idx with
      | Sum.inl _ => 1
      | Sum.inr (Sum.inl i) => if i = 0 then 4 else 5
      | Sum.inr (Sum.inr i) => if i = 0 then 2 else 1
    let sol := crossStencilSolve (ι := Fin 2) 1 (Sum.elim r 0)
    let lam : Unit ⊕ (Fin 2 ⊕ Fin 2) → ℝ := sol ∘ Sum.inl
    let c : ℝ := sol (Sum.inr (Sum.inl ()))
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun j ↦ sol (Sum.inr (Sum.inr j)))
    IsUnit (mfnKKTMatrix y) ∧ (mfnKKTMatrix y)⁻¹ = crossStencilInv (ι := Fin 2) 1 ∧
      c = 1 ∧ g.ofLp 0 = 1 ∧ g.ofLp 1 = 2 ∧ lam (Sum.inl ()) = -8 ∧
      ‖mfnHessianFromMult y lam‖ ^ 2 = 32 ∧
      ∀ idx, quadraticModel c g
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (mfnHessianFromMult y lam).toMatrix) 0 (y idx) = r idx := by
  dsimp only
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  set r : Unit ⊕ (Fin 2 ⊕ Fin 2) → ℝ := fun idx ↦
    match idx with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl i) => if i = 0 then 4 else 5
    | Sum.inr (Sum.inr i) => if i = 0 then 2 else 1
  set sol := crossStencilSolve (ι := Fin 2) 1 (Sum.elim r 0)
  set lam : Unit ⊕ (Fin 2 ⊕ Fin 2) → ℝ := sol ∘ Sum.inl
  set c : ℝ := sol (Sum.inr (Sum.inl ()))
  set g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun j ↦ sol (Sum.inr (Sum.inr j)))
  have hsol_eq : Sum.elim lam (Sum.elim (fun _ : Unit ↦ c) g.ofLp) = sol := by
    funext u; rcases u with i | (⟨⟩ | j) <;> rfl
  have hKKT : mfnKKTMatrix (crossStencilShift (ι := Fin 2) 1) *ᵥ
      Sum.elim lam (Sum.elim (fun _ : Unit ↦ c) g.ofLp) = Sum.elim r 0 := by
    rw [hsol_eq]; exact mfnKKTMatrix_crossStencil_mulVec_solve h1 (Sum.elim r 0)
  have hfeas := ((mfnKKTMatrix_mulVec_iff (crossStencilShift (ι := Fin 2) 1) r lam c g).mp hKKT).2.2
  have hg0 : g.ofLp 0 = 1 := by
    change crossStencilSolve (ι := Fin 2) 1 (Sum.elim r 0) (Sum.inr (Sum.inr 0)) = 1; norm_num [r]
  have hg1 : g.ofLp 1 = 2 := by
    change crossStencilSolve (ι := Fin 2) 1 (Sum.elim r 0) (Sum.inr (Sum.inr 1)) = 2; norm_num [r]
  have hlam0 : lam (Sum.inl ()) = -8 := by
    change crossStencilSolve (ι := Fin 2) 1 (Sum.elim r 0) (Sum.inl (Sum.inl ())) = -8
    norm_num [Fin.sum_univ_two, r]
  have hH_entry : ∀ a b : Fin 2,
      (mfnHessianFromMult (crossStencilShift (ι := Fin 2) 1) lam).toMatrix a b =
        if a = b then 4 else 0 := fun a b ↦ by
    rw [mfnHessianFromMult_def, map_sum]
    simp only [map_smul, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, crossStencilShift_inl,
      crossStencilShift_inr_inl, crossStencilShift_inr_inr, Matrix.SymmFrobenius.outerSelf_zero,
      Matrix.SymmFrobenius.outerSelf_neg, map_zero, Matrix.zero_apply, mul_zero, zero_add,
      Matrix.SymmFrobenius.toMatrix_outerSelf_apply, WithLp.ofLp_smul, Pi.smul_apply,
      ofLp_single_apply, lam, sol]
    fin_cases a <;> fin_cases b <;> norm_num [r]
  have hnorm : ‖mfnHessianFromMult (crossStencilShift (ι := Fin 2) 1) lam‖ ^ 2 = 32 := by
    rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]; simp only [Fin.sum_univ_two, hH_entry]; norm_num
  exact ⟨isUnit_mfnKKTMatrix_crossStencil (ι := Fin 2) h1,
    (inv_mfnKKTMatrix_crossStencil (ι := Fin 2) h1).1, rfl, hg0, hg1, hlam0, hnorm, hfeas⟩

/-- Negative singular witness on `EuclideanSpace ℝ (Fin 2)`: when two interpolation nodes coincide
(`y 0 = y 1 = 0`), `mfnKKTMatrix y` has nontrivial null vector `(1, -1, 0, 0, 0)` and is singular
(`¬ IsUnit (mfnKKTMatrix y)` and `(mfnKKTMatrix y).det = 0`). -/
private theorem finTwo_duplicate_nodes_singular_mfnKKTMatrix_witness :
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    ¬ IsUnit (mfnKKTMatrix y) ∧ (mfnKKTMatrix y).det = 0 := by
  dsimp only; set y : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  have hnotUnit : ¬ IsUnit (mfnKKTMatrix y) := by
    rw [isUnit_mfnKKTMatrix_iff]; rintro ⟨_, hlam_inj⟩
    let lam : Fin 2 → ℝ := ![1, -1]
    have hcoord : mfnCoordBlock y *ᵥ lam = 0 := by
      rw [mfnCoordBlock_mulVec_eq_zero_iff]; exact ⟨by simp [Fin.sum_univ_two, lam], by simp [y]⟩
    have h1 := congrFun (hlam_inj lam hcoord (by simp [mfnHessianFromMult_def, y])) 0
    norm_num [lam] at h1
  exact ⟨hnotUnit, by
    by_contra hne; exact hnotUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))⟩

end Witnesses

end PaperLib.Optimization
