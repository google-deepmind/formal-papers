/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.MinEigenvalueViscosity

import PaperLib.Optimization.FirstOrder.QuasiNewton

/-!
# Regularized Positive-Definite alphaBB Hessians and Newton Descent

Spectral stability and Newton descent guarantees for the damped `αBB` matrix shift
`Optimization.alphaBBRegHessian M α r := M + (2 * α + r) • 1`, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Structural and spectral properties**: symmetry and Hermiticity preservation, positive
   definiteness whenever `M + (2 * α) • 1` is positive semidefinite and `0 < r` (and via
   `-hM.minEigenvalue / 2 ≤ α`), exact shifted minimum and maximum eigenvalues, and inverse spectral
   operator-norm bound `‖(alphaBBRegHessian M α r)⁻¹‖ ≤ 1 / r`.
2. **Regularized Newton descent bounds**: strict descent for `g ≠ 0` (reusing
   `Optimization.dotProduct_neg_inv_mulVec_lt_zero`), Euclidean step-norm bound `‖p‖ ≤ ‖g‖ / r`,
   quantitative directional-derivative descent bounds using `hM.maxEigenvalue + 2 * α + r` and
   `‖M‖ + 2 * α + r`, and angle-type sufficient-descent bound.
3. **Non-vacuity witness**: concrete `Fin 2` diagonal saddle computation verifying positive
   definiteness, inverse norm, Newton step, and strict descent.

## Main definitions

* `Optimization.alphaBBRegHessian`, `Optimization.alphaBBRegHessian_def`,
  `Optimization.alphaBBRegHessian_apply`, `Optimization.alphaBBRegHessian_zero_right`.

## Main results

* `Optimization.isHermitian_alphaBBRegHessian`, `Optimization.isSymm_alphaBBRegHessian`,
  `Optimization.posDef_alphaBBRegHessian`,
  `Optimization.posDef_alphaBBRegHessian_of_minEigenvalue`,
  `Optimization.minEigenvalue_alphaBBRegHessian`,
  `Optimization.le_minEigenvalue_alphaBBRegHessian`,
  `Optimization.maxEigenvalue_alphaBBRegHessian`,
  `Optimization.l2_opNorm_inv_alphaBBRegHessian_le`.
* `Optimization.dotProduct_alphaBBRegHessian_neg_inv_mulVec_lt_zero`,
  `Optimization.norm_alphaBBRegHessian_neg_inv_mulVec_le`,
  `Optimization.dotProduct_alphaBBRegHessian_neg_inv_mulVec_le_maxEigenvalue`,
  `Optimization.dotProduct_alphaBBRegHessian_neg_inv_mulVec_le`,
  `Optimization.dotProduct_alphaBBRegHessian_neg_inv_mulVec_angle_le`.
* `Optimization.alphaBBRegHessian_witness_fin_two`.

## References

* C. D. Maranas and C. A. Floudas, *Global minimum potential energy conformations of small
  molecules*, J. Global Optim. **4** (1994), 135–170.
* C. A. Floudas, *Deterministic Global Optimization: Theory, Methods and Applications*, Nonconvex
  Optimization and Its Applications **37**, Kluwer Academic Publishers, 2000.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer Series in Operations
  Research and Financial Engineering, Springer, 2006, Chapter 3.
* Krishan Kumar, Ashutosh Sharma, Gauransh Dingwani, Nikhil Gupta, Vaishnavi Gupta, et al.,
  *INTHOP: A Second-Order Globally Convergent Method for Nonconvex Optimization*,
  arXiv:2510.22342 (2025) (source licensed under CC BY 4.0).
-/

public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Optimization

/-! ### 1. Regularized Hessian Matrix and Spectral Bounds -/

section RegHessian

variable {n : ℕ}

/-- Regularized `αBB` Hessian matrix `M + (2 * α + r) • 1` with damping parameter `r`. -/
@[expose] def alphaBBRegHessian (M : Matrix (Fin n) (Fin n) ℝ) (α r : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  M + (2 * α + r) • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional unfolding of `Optimization.alphaBBRegHessian`. -/
theorem alphaBBRegHessian_def (M : Matrix (Fin n) (Fin n) ℝ) (α r : ℝ) :
    alphaBBRegHessian M α r = M + (2 * α + r) • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

/-- Entrywise evaluation of `Optimization.alphaBBRegHessian`. -/
@[simp, grind =]
theorem alphaBBRegHessian_apply (M : Matrix (Fin n) (Fin n) ℝ) (α r : ℝ) (i j : Fin n) :
    alphaBBRegHessian M α r i j = M i j + if i = j then 2 * α + r else 0 := by
  simp [alphaBBRegHessian, Matrix.one_apply]

/-- Zero regularization `r = 0` recovers the `αBB` shift `M + (2 * α) • 1`. -/
@[simp, grind =]
theorem alphaBBRegHessian_zero_right (M : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    alphaBBRegHessian M α 0 = M + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp [alphaBBRegHessian]

/-- Hermiticity preservation under `Optimization.alphaBBRegHessian`. -/
theorem isHermitian_alphaBBRegHessian {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (α r : ℝ) : (alphaBBRegHessian M α r).IsHermitian :=
  hM.add (Matrix.isHermitian_one.smul (star_trivial _))

/-- Symmetry preservation under `Optimization.alphaBBRegHessian`. -/
theorem isSymm_alphaBBRegHessian {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (α r : ℝ) :
    (alphaBBRegHessian M α r).IsSymm :=
  (isHermitian_alphaBBRegHessian (Matrix.isHermitian_iff_isSymm.mpr hM) α r).isSymm

private lemma isHermitian_of_add_smul_one_posSemidef {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hpsd : (M + c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) : M.IsHermitian := by
  rw [← add_sub_cancel_right M (c • (1 : Matrix (Fin n) (Fin n) ℝ))]
  exact hpsd.isHermitian.sub (Matrix.isHermitian_one.smul (star_trivial _))

private lemma alphaBBRegHessian_eq_add_smul_one (M : Matrix (Fin n) (Fin n) ℝ) (α r : ℝ) :
    alphaBBRegHessian M α r =
      (M + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
        r • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [alphaBBRegHessian_def, add_smul, add_assoc]

/-- Positive definiteness of `Optimization.alphaBBRegHessian M α r` when `M + (2 * α) • 1` is
positive semidefinite and `0 < r`. -/
theorem posDef_alphaBBRegHessian {M : Matrix (Fin n) (Fin n) ℝ} {α r : ℝ}
    (hpsd : (M + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (hr : 0 < r) :
    (alphaBBRegHessian M α r).PosDef := by
  rw [alphaBBRegHessian_eq_add_smul_one]
  exact Matrix.PosDef.posSemidef_add hpsd (Matrix.PosDef.one.smul hr)

/-- Spectral positive definiteness criterion for `Optimization.alphaBBRegHessian` in positive
dimension `[NeZero n]`. -/
theorem posDef_alphaBBRegHessian_of_minEigenvalue [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {α r : ℝ} (hα : -hM.minEigenvalue / 2 ≤ α) (hr : 0 < r) :
    (alphaBBRegHessian M α r).PosDef := by
  have hsym : (M + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm :=
    (hM.add (Matrix.isHermitian_one.smul (star_trivial _))).isSymm
  have hpsd : (M + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [← Matrix.minEigenvalue_nonneg_iff_posSemidef hsym, Matrix.minEigenvalue_add_smul_one,
      Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hM]
    linarith
  exact posDef_alphaBBRegHessian hpsd hr

/-- Exact smallest eigenvalue shift formula for `Optimization.alphaBBRegHessian`. -/
theorem minEigenvalue_alphaBBRegHessian [NeZero n] (M : Matrix (Fin n) (Fin n) ℝ) (α r : ℝ) :
    Matrix.minEigenvalue (alphaBBRegHessian M α r) = Matrix.minEigenvalue M + (2 * α + r) := by
  rw [alphaBBRegHessian_def, Matrix.minEigenvalue_add_smul_one]

/-- Under `(M + (2 * α) • 1).PosSemidef`, the smallest eigenvalue of `alphaBBRegHessian M α r`
is at least `r`. -/
theorem le_minEigenvalue_alphaBBRegHessian [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ} {α r : ℝ}
    (hpsd : (M + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    r ≤ Matrix.minEigenvalue (alphaBBRegHessian M α r) := by
  have hnn : 0 ≤ Matrix.minEigenvalue (M + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
    (Matrix.minEigenvalue_nonneg_iff_posSemidef hpsd.isHermitian.isSymm).mpr hpsd
  rw [alphaBBRegHessian_eq_add_smul_one, Matrix.minEigenvalue_add_smul_one]
  linarith

/-- Exact largest eigenvalue shift formula for `Optimization.alphaBBRegHessian`. -/
theorem maxEigenvalue_alphaBBRegHessian [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (α r : ℝ) :
    (isHermitian_alphaBBRegHessian hM α r).maxEigenvalue = hM.maxEigenvalue + (2 * α + r) := by
  have hreg := isHermitian_alphaBBRegHessian hM α r
  have hneg_eq : -(alphaBBRegHessian M α r) =
      -M + (-(2 * α + r)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [alphaBBRegHessian_def, neg_add, neg_smul]
  have hmin_neg : hreg.neg.minEigenvalue = hM.neg.minEigenvalue + -(2 * α + r) := by
    rw [← Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hreg.neg,
      ← Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hM.neg, hneg_eq,
      Matrix.minEigenvalue_add_smul_one]
  linarith [hreg.minEigenvalue_neg, hM.minEigenvalue_neg, hmin_neg]

/-- Spectral operator-norm bound for the inverse of `Optimization.alphaBBRegHessian`:
`‖(alphaBBRegHessian M α r)⁻¹‖ ≤ 1 / r` when `(M + (2 * α) • 1).PosSemidef` and `0 < r`. -/
theorem l2_opNorm_inv_alphaBBRegHessian_le [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ} {α r : ℝ}
    (hpsd : (M + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (hr : 0 < r) :
    ‖(alphaBBRegHessian M α r)⁻¹‖ ≤ 1 / r := by
  have hpd := posDef_alphaBBRegHessian hpsd hr
  rw [hpd.l2_opNorm_inv_eq_inv_minEigenvalue, one_div]
  have hmin : r ≤ hpd.isHermitian.minEigenvalue := by
    rw [← Matrix.minEigenvalue_eq_isHermitian_minEigenvalue hpd.isHermitian]
    exact le_minEigenvalue_alphaBBRegHessian hpsd
  exact inv_anti₀ hr hmin

/-! ### 2. Regularized Newton Descent Bounds -/

/-- Strict descent of the regularized Newton step `-((alphaBBRegHessian M α r)⁻¹ *ᵥ g)` whenever
`g ≠ 0`. -/
theorem dotProduct_alphaBBRegHessian_neg_inv_mulVec_lt_zero {M : Matrix (Fin n) (Fin n) ℝ}
    {α r : ℝ} (hpsd : (M + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (hr : 0 < r)
    {g : Fin n → ℝ} (hg : g ≠ 0) :
    g ⬝ᵥ (-((alphaBBRegHessian M α r)⁻¹ *ᵥ g)) < 0 :=
  dotProduct_neg_inv_mulVec_lt_zero (posDef_alphaBBRegHessian hpsd hr) hg

/-- Euclidean norm bound on the regularized Newton step:
`‖WithLp.toLp 2 (-((alphaBBRegHessian M α r)⁻¹ *ᵥ g))‖ ≤ ‖WithLp.toLp 2 g‖ / r`. -/
theorem norm_alphaBBRegHessian_neg_inv_mulVec_le [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    {α r : ℝ} (hpsd : (M + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (hr : 0 < r)
    (g : Fin n → ℝ) :
    ‖WithLp.toLp 2 (-((alphaBBRegHessian M α r)⁻¹ *ᵥ g))‖ ≤ ‖WithLp.toLp 2 g‖ / r := by
  have hvec : WithLp.toLp 2 (-((alphaBBRegHessian M α r)⁻¹ *ᵥ g)) =
      -(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (alphaBBRegHessian M α r)⁻¹
        (WithLp.toLp 2 g)) := by
    apply WithLp.ofLp_injective 2
    simp
  rw [hvec, norm_neg]
  have hle := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
    (alphaBBRegHessian M α r)⁻¹).le_opNorm (WithLp.toLp 2 g)
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hle
  have hinv := mul_le_mul_of_nonneg_right (l2_opNorm_inv_alphaBBRegHessian_le hpsd hr)
    (norm_nonneg (WithLp.toLp 2 g))
  exact hle.trans (hinv.trans_eq (by ring))

/-- Quantitative directional-derivative descent bound using `hM.maxEigenvalue + 2 * α + r`. -/
theorem dotProduct_alphaBBRegHessian_neg_inv_mulVec_le_maxEigenvalue [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) {α r : ℝ}
    (hpsd : (M + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (hr : 0 < r)
    (g : Fin n → ℝ) :
    g ⬝ᵥ (-((alphaBBRegHessian M α r)⁻¹ *ᵥ g)) ≤
      -(g ⬝ᵥ g) / (hM.maxEigenvalue + 2 * α + r) := by
  have hpd := posDef_alphaBBRegHessian hpsd hr
  have hlow := (hpd.inv_dotProduct_bounds g).1
  have hnorm : ‖alphaBBRegHessian M α r‖ = hM.maxEigenvalue + 2 * α + r := by
    rw [hpd.posSemidef.l2_opNorm_eq_maxEigenvalue, maxEigenvalue_alphaBBRegHessian hM α r,
      add_assoc]
  rw [hnorm] at hlow
  rw [dotProduct_neg, neg_div]
  linarith [show (hM.maxEigenvalue + 2 * α + r)⁻¹ * (g ⬝ᵥ g) =
      (g ⬝ᵥ g) / (hM.maxEigenvalue + 2 * α + r) by ring]

private lemma alphaBBRegHessian_norm_den_bounds [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    {α r : ℝ} (hpsd : (M + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (hr : 0 < r) :
    let hM : M.IsHermitian := isHermitian_of_add_smul_one_posSemidef hpsd
    0 < hM.maxEigenvalue + 2 * α + r ∧ hM.maxEigenvalue + 2 * α + r ≤ ‖M‖ + 2 * α + r := by
  intro hM
  have hpd := posDef_alphaBBRegHessian hpsd hr
  have h1 := hpd.minEigenvalue_pos
  have h2 : hpd.isHermitian.minEigenvalue ≤ hpd.isHermitian.maxEigenvalue :=
    hpd.isHermitian.minEigenvalue_le_maxEigenvalue
  rw [maxEigenvalue_alphaBBRegHessian hM α r] at h2
  have hmax_le : hM.maxEigenvalue ≤ ‖M‖ := by
    rw [hM.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
    exact (le_abs_self _).trans (le_max_right _ _)
  exact ⟨by linarith, by linarith⟩

/-- Quantitative directional-derivative descent bound using `‖M‖ + 2 * α + r`:
`g ⬝ᵥ p ≤ -(g ⬝ᵥ g) / (‖M‖ + 2 * α + r)` for `p = -((alphaBBRegHessian M α r)⁻¹ *ᵥ g)`. -/
theorem dotProduct_alphaBBRegHessian_neg_inv_mulVec_le [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    {α r : ℝ} (hpsd : (M + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (hr : 0 < r)
    (g : Fin n → ℝ) :
    g ⬝ᵥ (-((alphaBBRegHessian M α r)⁻¹ *ᵥ g)) ≤ -(g ⬝ᵥ g) / (‖M‖ + 2 * α + r) := by
  have hM : M.IsHermitian := isHermitian_of_add_smul_one_posSemidef hpsd
  obtain ⟨hmax_pos, hden⟩ := alphaBBRegHessian_norm_den_bounds hpsd hr
  have hgg : 0 ≤ g ⬝ᵥ g := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (g i)
  have hdiv : (g ⬝ᵥ g) / (‖M‖ + 2 * α + r) ≤ (g ⬝ᵥ g) / (hM.maxEigenvalue + 2 * α + r) :=
    div_le_div_of_nonneg_left hgg hmax_pos hden
  have hle := dotProduct_alphaBBRegHessian_neg_inv_mulVec_le_maxEigenvalue hM hpsd hr g
  rw [neg_div] at hle ⊢
  linarith

/-- Angle-type sufficient-descent bound for the regularized Newton step:
`g ⬝ᵥ p ≤ -(r / (‖M‖ + 2 * α + r)) * ‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 p‖`. -/
theorem dotProduct_alphaBBRegHessian_neg_inv_mulVec_angle_le [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} {α r : ℝ}
    (hpsd : (M + (2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (hr : 0 < r)
    (g : Fin n → ℝ) :
    let p : Fin n → ℝ := -((alphaBBRegHessian M α r)⁻¹ *ᵥ g)
    g ⬝ᵥ p ≤ -(r / (‖M‖ + 2 * α + r)) * ‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 p‖ := by
  intro p
  obtain ⟨hmax_pos, hden⟩ := alphaBBRegHessian_norm_den_bounds hpsd hr
  have hden_pos : 0 < ‖M‖ + 2 * α + r := hmax_pos.trans_le hden
  have hp_norm : r * ‖WithLp.toLp 2 p‖ ≤ ‖WithLp.toLp 2 g‖ :=
    (le_div_iff₀' hr).mp (norm_alphaBBRegHessian_neg_inv_mulVec_le hpsd hr g)
  have hgg : ‖WithLp.toLp 2 g‖ ^ 2 = g ⬝ᵥ g := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have hmul : r * ‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 p‖ ≤ g ⬝ᵥ g := by
    rw [← hgg, pow_two]
    nlinarith [norm_nonneg (WithLp.toLp 2 g)]
  have hdiv : (r / (‖M‖ + 2 * α + r)) * ‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 p‖ ≤
      (g ⬝ᵥ g) / (‖M‖ + 2 * α + r) := by
    rw [show (r / (‖M‖ + 2 * α + r)) * ‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 p‖ =
        (r * ‖WithLp.toLp 2 g‖ * ‖WithLp.toLp 2 p‖) / (‖M‖ + 2 * α + r) by ring]
    exact div_le_div_of_nonneg_right hmul hden_pos.le
  have hle := dotProduct_alphaBBRegHessian_neg_inv_mulVec_le hpsd hr g
  rw [neg_div] at hle
  linarith

end RegHessian

/-! ### 3. Non-Vacuity Witness on `Fin 2` -/

section Witness

/-- **Regularized Hessian & Newton descent witness** on `Fin 2`: for `M = diag(2, -2)`, `α = 1`,
`r = 1`, and `g = ![1, 1]`, `alphaBBRegHessian M 1 1 = diag(5, 1)` is positive definite with
`‖(alphaBBRegHessian M 1 1)⁻¹‖ ≤ 1`, Newton step `p = ![-(1 / 5), -1]`, and strict descent
`g ⬝ᵥ p = -(6 / 5) < 0`. -/
theorem alphaBBRegHessian_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, -2]
    let g : Fin 2 → ℝ := ![1, 1]
    let A := alphaBBRegHessian M 1 1
    let p := -(A⁻¹ *ᵥ g)
    A.PosDef ∧ ‖A⁻¹‖ ≤ 1 ∧ p = ![-(1 / 5), -1] ∧ g ⬝ᵥ p = -(6 / 5) ∧
      g ⬝ᵥ p ≤ -(g ⬝ᵥ g) / (‖M‖ + 2 * 1 + 1) := by
  intro M g A p
  have hpsd : (M + (2 * (1 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    have heq : M + (2 * (1 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![4, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [M]
    rw [heq, Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hA : A = Matrix.diagonal ![5, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, alphaBBRegHessian_apply, M]
  have hAinv : A⁻¹ = Matrix.diagonal ![1 / 5, 1] := by
    refine Matrix.inv_eq_right_inv ?_; rw [hA]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hp : p = ![-(1 / 5), -1] := by
    ext i; fin_cases i <;> simp [p, hAinv, g, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨posDef_alphaBBRegHessian hpsd one_pos,
    by simpa using l2_opNorm_inv_alphaBBRegHessian_le hpsd one_pos, hp,
    by rw [hp]; norm_num [g, dotProduct, Fin.sum_univ_two],
    dotProduct_alphaBBRegHessian_neg_inv_mulVec_le hpsd one_pos g⟩

end Witness

end Optimization
