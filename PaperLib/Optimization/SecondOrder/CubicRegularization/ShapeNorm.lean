module

public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Shape-Changing $\ell_3$-Rotated Norms and Closed-Form Cubic Subproblems

Reusable infrastructure for cubic regularization in a rotated $\ell_3$ shape-changing norm:

1. **Shape-changing $\ell_3$-rotated norm**:
   `PaperLib.Optimization.shapeNorm U s := ‖WithLp.toLp 3 (Uᵀ *ᵥ s)‖` for `U : Matrix ι ι ℝ`,
   its norm properties, cubic-sum identity, and Hölder equivalence
   `n^{-1/6} ‖s‖_2 ≤ ‖s‖_U ≤ ‖s‖_2` for orthogonal `U` (`Uᵀ * U = 1`).
2. **Exact 1D cubic minimizer**: `PaperLib.Optimization.cubic1D`,
   `PaperLib.Optimization.smoothCubicCoeff`, and `PaperLib.Optimization.cubic1DMin` (handling
   both `g ≠ 0 ∨ 0 ≤ lam` and `g = 0 ∧ lam < 0`), with global optimality
   `PaperLib.Optimization.cubic1DMin_isMinOn` and
   `PaperLib.Optimization.smoothCubicCoeff_mul_neg_eq_cubic1DMin_of`.
3. **Separable cubic models & practical $\mathbf{U}_\perp$-free step**:
   `PaperLib.Optimization.cubicModel`, `PaperLib.Optimization.cubicModel_min_of_diag`,
   `PaperLib.Optimization.practicalAlphaStar`, and `PaperLib.Optimization.cubicPracticalStep`,
   globally optimal when `U_perp` is residual-aligned.
4. **Private sharpness and degeneracy witnesses**: `Fin 2` non-trivial rotation
   tightness/strictness witnesses and the `g = 0, lam = -2, mu = 1` witness showing `0` is a
   strict local maximum whereas `PaperLib.Optimization.cubic1DMin` attains the global minimum
   `-4 / 3`.

## Main declarations

- **Shape-changing norm**: `PaperLib.Optimization.shapeNorm`, `PaperLib.Optimization.shapeNorm_def`,
  `PaperLib.Optimization.shapeNorm_nonneg`, `PaperLib.Optimization.shapeNorm_zero`,
  `PaperLib.Optimization.shapeNorm_smul`, `PaperLib.Optimization.shapeNorm_add_le`,
  `PaperLib.Optimization.shapeNorm_cube_eq_sum`, `PaperLib.Optimization.shapeNorm_eq_zero_iff`,
  `PaperLib.Optimization.l3_norm_le_l2_norm`,
  `PaperLib.Optimization.l2_norm_le_card_rpow_mul_l3_norm`,
  `PaperLib.Optimization.shapeNorm_le_norm`,
  `PaperLib.Optimization.norm_le_card_rpow_mul_shapeNorm`.
- **1D cubic minimization**: `PaperLib.Optimization.cubic1D`, `PaperLib.Optimization.cubic1D_def`,
  `PaperLib.Optimization.cubic1D_zero`, `PaperLib.Optimization.smoothCubicCoeff`,
  `PaperLib.Optimization.smoothCubicCoeff_def`, `PaperLib.Optimization.smoothCubicCoeff_nonneg`,
  `PaperLib.Optimization.cubic1DMin`, `PaperLib.Optimization.cubic1DMin_def`,
  `PaperLib.Optimization.smoothCubicCoeff_mul_neg_eq_cubic1DMin_of`,
  `PaperLib.Optimization.cubic1DMin_isMinOn`, `PaperLib.Optimization.cubic1D_cubic1DMin_le_zero`.
- **Separable cubic model & practical step**: `PaperLib.Optimization.cubicModel`,
  `PaperLib.Optimization.cubicModel_def`, `PaperLib.Optimization.cubicModel_zero`,
  `PaperLib.Optimization.cubicModel_eq_sum`, `PaperLib.Optimization.cubicModel_min_of_diag`,
  `PaperLib.Optimization.practicalAlphaStar`, `PaperLib.Optimization.practicalAlphaStar_def`,
  `PaperLib.Optimization.cubicPracticalStep`, `PaperLib.Optimization.cubicPracticalStep_def`,
  `PaperLib.Optimization.gPerpNorm_eq_norm_perp`,
  `PaperLib.Optimization.cubicPracticalStep_isMin`,
  `PaperLib.Optimization.cubicPracticalStep_eq_matrix_formula`.

## References

- J. Nocedal and S. J. Wright, *Numerical Optimization*, Springer, New York, 2006,
  doi:10.1007/978-0-387-40065-5.
- Yu. Nesterov, *Lectures on Convex Optimization*, Springer, Cham, 2018,
  doi:10.1007/978-3-319-91578-4.
- Yu. E. Nesterov and B. T. Polyak, *Cubic regularization of Newton method and its global
  performance*, Math. Program. (2006), doi:10.1007/s10107-006-0706-8.
- Yu. E. Nesterov, *Accelerating the cubic regularization of Newton's method on convex problems*,
  Math. Program. (2007), doi:10.1007/s10107-006-0089-x.
- C. Cartis, N. I. M. Gould, and P. L. Toint, *Adaptive cubic regularisation methods for
  unconstrained optimization. Part I: motivation, convergence and numerical results*, Math. Program.
  (2009), doi:10.1007/s10107-009-0286-5.
* Aditya Ranganath, Mukesh Singhal, Roummel Marcia, *Symmetric Rank-One Quasi-Newton Methods for
  Deep Learning Using Cubic Regularization*, arXiv:2502.12298 (2025) (source licensed under CC
  BY 4.0).
-/

public section

namespace PaperLib.Optimization

open Matrix

/-! ### Shape-Changing $\ell_3$-Rotated Norm -/

section ShapeNorm

/-- The shape-changing $\ell_3$-rotated norm `‖s‖_U := ‖Uᵀ *ᵥ s‖₃`. -/
noncomputable def shapeNorm {ι : Type*} [Fintype ι] (U : Matrix ι ι ℝ) (s : ι → ℝ) : ℝ :=
  ‖WithLp.toLp 3 (Uᵀ *ᵥ s)‖

/-- Definitional unfolding of `shapeNorm`. -/
theorem shapeNorm_def {ι : Type*} [Fintype ι] (U : Matrix ι ι ℝ) (s : ι → ℝ) :
    shapeNorm U s = ‖WithLp.toLp 3 (Uᵀ *ᵥ s)‖ := by rfl

/-- The shape-changing norm is nonnegative. -/
theorem shapeNorm_nonneg {ι : Type*} [Fintype ι] (U : Matrix ι ι ℝ) (s : ι → ℝ) :
    0 ≤ shapeNorm U s := by
  have h3 : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  rw [shapeNorm_def]
  exact norm_nonneg (WithLp.toLp 3 (Uᵀ *ᵥ s))

/-- The shape-changing norm of the zero vector is zero. -/
@[simp, grind =]
theorem shapeNorm_zero {ι : Type*} [Fintype ι] (U : Matrix ι ι ℝ) :
    shapeNorm U 0 = 0 := by
  have h3 : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  rw [shapeNorm_def, Matrix.mulVec_zero, WithLp.toLp_zero, norm_zero]

/-- The shape-changing norm is positively homogeneous of degree `1`. -/
theorem shapeNorm_smul {ι : Type*} [Fintype ι] (U : Matrix ι ι ℝ) (a : ℝ) (s : ι → ℝ) :
    shapeNorm U (a • s) = |a| * shapeNorm U s := by
  have h3 : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  rw [shapeNorm_def, shapeNorm_def, Matrix.mulVec_smul, WithLp.toLp_smul, norm_smul,
    Real.norm_eq_abs]

/-- The shape-changing norm satisfies the triangle inequality. -/
theorem shapeNorm_add_le {ι : Type*} [Fintype ι] (U : Matrix ι ι ℝ) (s t : ι → ℝ) :
    shapeNorm U (s + t) ≤ shapeNorm U s + shapeNorm U t := by
  have h3 : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  rw [shapeNorm_def, shapeNorm_def, shapeNorm_def, Matrix.mulVec_add, WithLp.toLp_add]
  exact norm_add_le _ _

private lemma norm_toLp_three_cube_eq_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖WithLp.toLp 3 x‖ ^ 3 = ∑ i : ι, |x i| ^ 3 := by
  have hnorm : ‖WithLp.toLp 3 x‖ = (∑ i : ι, |x i| ^ 3) ^ (1 / (3 : ℝ)) := by
    have hp : 0 < (3 : ENNReal).toReal := by norm_num
    have h := PiLp.norm_eq_sum hp (WithLp.toLp 3 x)
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofNat] using h
  have hsum : 0 ≤ ∑ i : ι, |x i| ^ 3 := Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [hnorm, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hsum]
  norm_num

/-- The cube of `shapeNorm U s` equals the sum of cubes of absolute rotated coordinates. -/
theorem shapeNorm_cube_eq_sum {ι : Type*} [Fintype ι] (U : Matrix ι ι ℝ) (s : ι → ℝ) :
    shapeNorm U s ^ 3 = ∑ i : ι, |(Uᵀ *ᵥ s) i| ^ 3 := by
  rw [shapeNorm_def, norm_toLp_three_cube_eq_sum]

/-- For an orthogonal matrix (`Uᵀ * U = 1`), `shapeNorm U s = 0` if and only if `s = 0`. -/
theorem shapeNorm_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (s : ι → ℝ) :
    shapeNorm U s = 0 ↔ s = 0 := by
  have h3 : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  have hUT : U * Uᵀ = 1 := mul_eq_one_comm.mpr hU
  rw [shapeNorm_def, norm_eq_zero]
  constructor
  · intro h
    have hx : Uᵀ *ᵥ s = 0 := WithLp.toLp_injective 3 (by simpa [WithLp.toLp_zero] using h)
    calc s = (1 : Matrix ι ι ℝ) *ᵥ s := (Matrix.one_mulVec s).symm
      _ = (U * Uᵀ) *ᵥ s := by rw [hUT]
      _ = U *ᵥ (Uᵀ *ᵥ s) := (Matrix.mulVec_mulVec s U Uᵀ).symm
      _ = 0 := by rw [hx, Matrix.mulVec_zero]
  · intro h
    subst h
    simp

private lemma norm_toLp_l2_sq_eq_dotProduct {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖x i‖ ^ 2 = x i * x i
  rw [Real.norm_eq_abs, sq_abs, sq]

private lemma norm_toLp_l2_transpose_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (s : ι → ℝ) :
    ‖WithLp.toLp 2 (Uᵀ *ᵥ s)‖ = ‖WithLp.toLp 2 s‖ := by
  have hUT : U * Uᵀ = 1 := mul_eq_one_comm.mpr hU
  have hsq : ‖WithLp.toLp 2 (Uᵀ *ᵥ s)‖ ^ 2 = ‖WithLp.toLp 2 s‖ ^ 2 := by
    calc ‖WithLp.toLp 2 (Uᵀ *ᵥ s)‖ ^ 2
        = (Uᵀ *ᵥ s) ⬝ᵥ (Uᵀ *ᵥ s) := norm_toLp_l2_sq_eq_dotProduct _
      _ = (s ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ s) := by rw [Matrix.mulVec_transpose]
      _ = s ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ s)) := (Matrix.dotProduct_mulVec s U (Uᵀ *ᵥ s)).symm
      _ = s ⬝ᵥ ((U * Uᵀ) *ᵥ s) := by rw [Matrix.mulVec_mulVec]
      _ = s ⬝ᵥ s := by rw [hUT, Matrix.one_mulVec]
      _ = ‖WithLp.toLp 2 s‖ ^ 2 := (norm_toLp_l2_sq_eq_dotProduct s).symm
  nlinarith [norm_nonneg (WithLp.toLp 2 (Uᵀ *ᵥ s)), norm_nonneg (WithLp.toLp 2 s)]

/-- The $\ell_3$ norm is bounded above by the $\ell_2$ norm on any finite coordinate space. -/
theorem l3_norm_le_l2_norm {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖WithLp.toLp 3 x‖ ≤ ‖WithLp.toLp 2 x‖ := by
  have hcube : ‖WithLp.toLp 3 x‖ ^ 3 ≤ ‖WithLp.toLp 2 x‖ ^ 3 := by
    rw [norm_toLp_three_cube_eq_sum]
    have hcoord : ∀ i : ι, |x i| ^ 3 ≤ |x i| ^ 2 * ‖WithLp.toLp 2 x‖ := fun i ↦ by
      have hi : |x i| ≤ ‖WithLp.toLp 2 x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 x) i
      calc |x i| ^ 3 = |x i| ^ 2 * |x i| := by ring
        _ ≤ |x i| ^ 2 * ‖WithLp.toLp 2 x‖ := by gcongr
    calc ∑ i : ι, |x i| ^ 3 ≤ ∑ i : ι, |x i| ^ 2 * ‖WithLp.toLp 2 x‖ :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (∑ i : ι, |x i| ^ 2) * ‖WithLp.toLp 2 x‖ := (Finset.sum_mul _ _ _).symm
      _ = ‖WithLp.toLp 2 x‖ ^ 2 * ‖WithLp.toLp 2 x‖ := by
          rw [PiLp.norm_sq_eq_of_L2]
          simp [Real.norm_eq_abs]
      _ = ‖WithLp.toLp 2 x‖ ^ 3 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg _) hcube

/-- By Hölder's inequality with exponents `3 / 2` and `3`, the $\ell_2$ norm on `ι → ℝ` is at most
`(Fintype.card ι) ^ (1 / 6)` times the $\ell_3$ norm. -/
theorem l2_norm_le_card_rpow_mul_l3_norm {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ‖WithLp.toLp 2 x‖ ≤ (Fintype.card ι : ℝ) ^ (1 / 6 : ℝ) * ‖WithLp.toLp 3 x‖ := by
  have h3 : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun i : ι ↦ |x i| ^ 2) (g := fun _ : ι ↦ (1 : ℝ)) hpq
    (fun i _ ↦ sq_nonneg _) (fun _ _ ↦ zero_le_one)
  have hsum2 : ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : ι, |x i| ^ 2 * 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  have hsum3 : ∑ i : ι, (|x i| ^ 2) ^ (3 / 2 : ℝ) = ‖WithLp.toLp 3 x‖ ^ 3 := by
    rw [norm_toLp_three_cube_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast |x i| 2, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_natCast |x i| 3]
    norm_num
  have h3pow : (‖WithLp.toLp 3 x‖ ^ 3) ^ (1 / (3 / 2 : ℝ)) = ‖WithLp.toLp 3 x‖ ^ 2 := by
    rw [← Real.rpow_natCast ‖WithLp.toLp 3 x‖ 3, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast ‖WithLp.toLp 3 x‖ 2]
    norm_num
  have hcardpow : (Fintype.card ι : ℝ) ^ (1 / 3 : ℝ) =
      ((Fintype.card ι : ℝ) ^ (1 / 6 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hpow2 : ‖WithLp.toLp 2 x‖ ^ 2 ≤
      ((Fintype.card ι : ℝ) ^ (1 / 6 : ℝ) * ‖WithLp.toLp 3 x‖) ^ 2 := by
    calc ‖WithLp.toLp 2 x‖ ^ 2
        = ∑ i : ι, |x i| ^ 2 * 1 := hsum2
      _ ≤ (∑ i : ι, (|x i| ^ 2) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) *
            (∑ _i : ι, (1 : ℝ) ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) := hholder
      _ = ‖WithLp.toLp 3 x‖ ^ 2 * (Fintype.card ι : ℝ) ^ (1 / 3 : ℝ) := by
          rw [hsum3, h3pow]
          simp [Finset.card_univ]
      _ = ((Fintype.card ι : ℝ) ^ (1 / 6 : ℝ) * ‖WithLp.toLp 3 x‖) ^ 2 := by
          rw [hcardpow]
          ring
  exact le_of_pow_le_pow_left₀ (by norm_num)
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg (WithLp.toLp 3 x))) hpow2

/-- For an orthogonal matrix `U` (`Uᵀ * U = 1`), the shape-changing norm is at most the
Euclidean $\ell_2$ norm. -/
theorem shapeNorm_le_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (s : ι → ℝ) :
    shapeNorm U s ≤ ‖WithLp.toLp 2 s‖ := by
  rw [shapeNorm_def, ← norm_toLp_l2_transpose_mulVec hU s]
  exact l3_norm_le_l2_norm (Uᵀ *ᵥ s)

/-- For an orthogonal matrix `U` (`Uᵀ * U = 1`), the Euclidean $\ell_2$ norm is at most
`(Fintype.card ι) ^ (1 / 6)` times `shapeNorm U s`. -/
theorem norm_le_card_rpow_mul_shapeNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (s : ι → ℝ) :
    ‖WithLp.toLp 2 s‖ ≤ (Fintype.card ι : ℝ) ^ (1 / 6 : ℝ) * shapeNorm U s := by
  rw [shapeNorm_def, ← norm_toLp_l2_transpose_mulVec hU s]
  exact l2_norm_le_card_rpow_mul_l3_norm (Uᵀ *ᵥ s)

end ShapeNorm

/-! ### Exact 1D Piecewise Cubic Minimizer -/

section Cubic1D

/-- One-dimensional regularized cubic model `g * s + (1 / 2) * lam * s^2 + (mu / 3) * |s|^3`. -/
noncomputable def cubic1D (g lam mu s : ℝ) : ℝ :=
  g * s + (1 / 2) * lam * s ^ 2 + (mu / 3) * |s| ^ 3

/-- Definitional unfolding of `cubic1D`. -/
theorem cubic1D_def (g lam mu s : ℝ) :
    cubic1D g lam mu s = g * s + (1 / 2) * lam * s ^ 2 + (mu / 3) * |s| ^ 3 := by rfl

/-- Evaluating `cubic1D` at `0` yields `0`. -/
@[simp, grind =]
theorem cubic1D_zero (g lam mu : ℝ) : cubic1D g lam mu 0 = 0 := by
  simp [cubic1D_def]

/-- Smooth-branch step coefficient `2 / (lam + √(lam^2 + 4 * |g| * mu))`. -/
noncomputable def smoothCubicCoeff (g lam mu : ℝ) : ℝ :=
  2 / (lam + Real.sqrt (lam ^ 2 + 4 * |g| * mu))

/-- Definitional unfolding of `smoothCubicCoeff`. -/
theorem smoothCubicCoeff_def (g lam mu : ℝ) :
    smoothCubicCoeff g lam mu = 2 / (lam + Real.sqrt (lam ^ 2 + 4 * |g| * mu)) := by rfl

private lemma lam_add_sqrt_nonneg (g lam : ℝ) {mu : ℝ} (hmu : 0 ≤ mu) :
    0 ≤ lam + Real.sqrt (lam ^ 2 + 4 * |g| * mu) := by
  have hsq : lam ^ 2 ≤ lam ^ 2 + 4 * |g| * mu := by
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (abs_nonneg g)) hmu]
  have hle : |lam| ≤ Real.sqrt (lam ^ 2 + 4 * |g| * mu) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  linarith [neg_abs_le lam]

private lemma lam_add_sqrt_pos {g lam mu : ℝ} (hmu : 0 < mu) (hg : g ≠ 0) :
    0 < lam + Real.sqrt (lam ^ 2 + 4 * |g| * mu) := by
  have hsq : lam ^ 2 < lam ^ 2 + 4 * |g| * mu := by
    have hpos : 0 < 4 * |g| * mu := mul_pos (mul_pos (by norm_num) (abs_pos.mpr hg)) hmu
    linarith
  have hlt : |lam| < Real.sqrt (lam ^ 2 + 4 * |g| * mu) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg lam) hsq
  linarith [neg_abs_le lam]

/-- The step coefficient `smoothCubicCoeff` is nonnegative whenever `0 ≤ mu`. -/
theorem smoothCubicCoeff_nonneg (g lam : ℝ) {mu : ℝ} (hmu : 0 ≤ mu) :
    0 ≤ smoothCubicCoeff g lam mu := by
  rw [smoothCubicCoeff_def]
  exact div_nonneg (by norm_num) (lam_add_sqrt_nonneg g lam hmu)

/-- Exact global minimizer of `cubic1D g lam mu`, handling the degenerate case `g = 0 ∧ lam < 0`
explicitly by selecting `-lam / mu`. -/
noncomputable def cubic1DMin (g lam mu : ℝ) : ℝ :=
  if g = 0 ∧ lam < 0 then -lam / mu else -2 * g / (lam + Real.sqrt (lam ^ 2 + 4 * |g| * mu))

/-- Definitional unfolding of `cubic1DMin`. -/
theorem cubic1DMin_def (g lam mu : ℝ) :
    cubic1DMin g lam mu =
      if g = 0 ∧ lam < 0 then -lam / mu
      else -2 * g / (lam + Real.sqrt (lam ^ 2 + 4 * |g| * mu)) := by
  rfl

/-- Outside the degenerate zero-gradient negative-curvature case (`g = 0 ∧ lam < 0`),
`-smoothCubicCoeff g lam mu * g` agrees with `cubic1DMin g lam mu`. -/
theorem smoothCubicCoeff_mul_neg_eq_cubic1DMin_of {g lam mu : ℝ} (h : g ≠ 0 ∨ 0 ≤ lam) :
    -smoothCubicCoeff g lam mu * g = cubic1DMin g lam mu := by
  have hnot : ¬(g = 0 ∧ lam < 0) := by
    rintro ⟨rfl, hlt⟩
    rcases h with hne | hle
    · exact hne rfl
    · linarith
  rw [smoothCubicCoeff_def, cubic1DMin_def, ite_eq_right (fun hp ↦ absurd hp hnot)]
  ring

private lemma cubic1D_zero_neg_sub (lam : ℝ) {mu : ℝ} (hmu : 0 < mu) (s : ℝ) :
    cubic1D 0 lam mu s - lam ^ 3 / (6 * mu ^ 2) =
      (mu / 3) * (|s| + lam / mu) ^ 2 * (|s| - lam / (2 * mu)) := by
  rw [cubic1D_def, zero_mul, zero_add, ← sq_abs s]
  have hmu_ne : mu ≠ 0 := hmu.ne'
  field_simp
  ring

private lemma cubic1D_nonzero_diff (g lam : ℝ) {mu : ℝ} (hmu : 0 < mu) (hg : g ≠ 0) (s : ℝ) :
    let d := lam + Real.sqrt (lam ^ 2 + 4 * |g| * mu)
    let rStar := 2 * |g| / d
    (-|g| * |s| + (1 / 2) * lam * |s| ^ 2 + (mu / 3) * |s| ^ 3) -
      (-|g| * rStar + (1 / 2) * lam * rStar ^ 2 + (mu / 3) * rStar ^ 3) =
      (|s| - rStar) ^ 2 * ((mu / 3) * |s| + (2 * mu / 3) * rStar + lam / 2) := by
  intro d rStar
  have hd : 0 < d := lam_add_sqrt_pos hmu hg
  have hd_ne : d ≠ 0 := hd.ne'
  have hrad : 0 ≤ lam ^ 2 + 4 * |g| * mu := by
    have : 0 ≤ 4 * |g| * mu := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg g)) hmu.le
    linarith [sq_nonneg lam]
  have hsq : (d - lam) ^ 2 = lam ^ 2 + 4 * |g| * mu := by
    have hsub : d - lam = Real.sqrt (lam ^ 2 + 4 * |g| * mu) := by
      dsimp [d]
      ring
    rw [hsub, Real.sq_sqrt hrad]
  have hg_eq : |g| = mu * rStar ^ 2 + lam * rStar := by
    have hd_rel : d ^ 2 - 2 * lam * d = 4 * |g| * mu := by linarith
    dsimp [rStar]
    field_simp [hd_ne]
    rw [show 2 * (|g| * mu * 2 + d * lam) = 4 * |g| * mu + 2 * lam * d by ring, ← hd_rel]
    ring
  rw [hg_eq]
  ring

/-- Global optimality of `cubic1DMin` for `cubic1D g lam mu` whenever `0 < mu`. -/
theorem cubic1DMin_isMinOn (g lam : ℝ) {mu : ℝ} (hmu : 0 < mu) (s : ℝ) :
    cubic1D g lam mu (cubic1DMin g lam mu) ≤ cubic1D g lam mu s := by
  by_cases hdeg : g = 0 ∧ lam < 0
  · rcases hdeg with ⟨rfl, hlam⟩
    rw [cubic1DMin_def, ite_eq_left ⟨rfl, hlam⟩]
    have hpos : 0 < -lam / mu := div_pos (neg_pos.mpr hlam) hmu
    have hval : cubic1D 0 lam mu (-lam / mu) = lam ^ 3 / (6 * mu ^ 2) := by
      rw [cubic1D_def, abs_of_pos hpos, zero_mul, zero_add]
      have hmu_ne : mu ≠ 0 := hmu.ne'
      field_simp
      ring
    rw [hval, ← sub_nonneg, cubic1D_zero_neg_sub lam hmu s]
    have hfac : 0 ≤ |s| - lam / (2 * mu) := by
      have hneg : lam / (2 * mu) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlam.le (by positivity)
      linarith [abs_nonneg s]
    exact mul_nonneg (mul_nonneg (div_nonneg hmu.le (by norm_num)) (sq_nonneg _)) hfac
  · rw [cubic1DMin_def, ite_eq_right (fun hp ↦ absurd hp hdeg)]
    rcases eq_or_ne g 0 with rfl | hg
    · have hlam : 0 ≤ lam := by
        by_contra hlt
        exact hdeg ⟨rfl, not_le.mp hlt⟩
      rw [neg_mul, mul_zero, neg_zero, zero_div, cubic1D_zero, cubic1D_def, zero_mul, zero_add]
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam) (sq_nonneg s)) (by positivity)
    · set d := lam + Real.sqrt (lam ^ 2 + 4 * |g| * mu) with hd_def
      set rStar := 2 * |g| / d with hrStar_def
      have hd : 0 < d := lam_add_sqrt_pos hmu hg
      have hmin_abs : |-2 * g / d| = rStar := by
        rw [abs_div, abs_mul, abs_neg, abs_two, abs_of_pos hd]
      have hmin_prod : g * (-2 * g / d) = -|g| * rStar := by
        have hgs : g * g = |g| * |g| := by rw [← sq, ← sq, sq_abs]
        calc g * (-2 * g / d) = -(2 * (g * g)) / d := by ring
          _ = -(2 * (|g| * |g|)) / d := by rw [hgs]
          _ = -|g| * rStar := by rw [hrStar_def]; ring
      have hmin_eq :
          cubic1D g lam mu (-2 * g / d) =
            -|g| * rStar + (1 / 2) * lam * rStar ^ 2 + (mu / 3) * rStar ^ 3 := by
        rw [cubic1D_def, hmin_prod, hmin_abs]
        have hsq : (-2 * g / d) ^ 2 = rStar ^ 2 := by
          rw [← sq_abs (-2 * g / d), hmin_abs]
        rw [hsq]
      have hs_ge :
          -|g| * |s| + (1 / 2) * lam * |s| ^ 2 + (mu / 3) * |s| ^ 3 ≤ cubic1D g lam mu s := by
        rw [cubic1D_def, sq_abs s]
        have hgs_le : -|g| * |s| ≤ g * s := by
          rw [neg_mul, ← abs_mul]
          exact neg_abs_le (g * s)
        linarith
      have hcoef : 0 ≤ (mu / 3) * |s| + (2 * mu / 3) * rStar + lam / 2 := by
        have h2mu_r : 2 * mu * rStar = Real.sqrt (lam ^ 2 + 4 * |g| * mu) - lam := by
          have hrad : 0 ≤ lam ^ 2 + 4 * |g| * mu := by
            have : 0 ≤ 4 * |g| * mu := mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg g)) hmu.le
            linarith [sq_nonneg lam]
          have hdiff :
              (Real.sqrt (lam ^ 2 + 4 * |g| * mu) - lam) * d = 4 * |g| * mu := by
            rw [hd_def]
            calc (Real.sqrt (lam ^ 2 + 4 * |g| * mu) - lam) *
                  (lam + Real.sqrt (lam ^ 2 + 4 * |g| * mu))
                = Real.sqrt (lam ^ 2 + 4 * |g| * mu) ^ 2 - lam ^ 2 := by ring
              _ = lam ^ 2 + 4 * |g| * mu - lam ^ 2 := by rw [Real.sq_sqrt hrad]
              _ = 4 * |g| * mu := by ring
          rw [hrStar_def]
          calc 2 * mu * (2 * |g| / d) = (4 * |g| * mu) / d := by ring
            _ = ((Real.sqrt (lam ^ 2 + 4 * |g| * mu) - lam) * d) / d := by rw [hdiff]
            _ = Real.sqrt (lam ^ 2 + 4 * |g| * mu) - lam := mul_div_cancel_right₀ _ hd.ne'
        have hsqrt_ge : |lam| ≤ Real.sqrt (lam ^ 2 + 4 * |g| * mu) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
        have hlin : 0 ≤ (2 * mu / 3) * rStar + lam / 2 := by
          have hid : (2 * mu / 3) * rStar + lam / 2 =
              (2 * Real.sqrt (lam ^ 2 + 4 * |g| * mu) + lam) / 6 := by linarith [h2mu_r]
          rw [hid]
          have hnum : 0 ≤ 2 * Real.sqrt (lam ^ 2 + 4 * |g| * mu) + lam := by
            linarith [neg_abs_le lam, abs_nonneg lam, hsqrt_ge]
          linarith
        have hterm : 0 ≤ (mu / 3) * |s| := by positivity
        linarith
      have hdiff_nonneg :
          0 ≤ (-|g| * |s| + (1 / 2) * lam * |s| ^ 2 + (mu / 3) * |s| ^ 3) -
            (-|g| * rStar + (1 / 2) * lam * rStar ^ 2 + (mu / 3) * rStar ^ 3) := by
        rw [cubic1D_nonzero_diff g lam hmu hg s]
        exact mul_nonneg (sq_nonneg _) hcoef
      linarith

/-- Evaluating `cubic1D g lam mu` at `cubic1DMin g lam mu` is always nonpositive for `0 < mu`. -/
theorem cubic1D_cubic1DMin_le_zero (g lam : ℝ) {mu : ℝ} (hmu : 0 < mu) :
    cubic1D g lam mu (cubic1DMin g lam mu) ≤ 0 := by
  simpa [cubic1D_zero] using cubic1DMin_isMinOn g lam hmu 0

end Cubic1D

/-! ### Separable $n$-Dimensional Cubic Model and Practical $\mathbf{U}_\perp$-Free Step -/

section CubicModel

/-- The $n$-dimensional cubic regularization model with shape-changing norm `shapeNorm U s`:
`f0 + g ⬝ᵥ s + (1 / 2) * (s ⬝ᵥ (B *ᵥ s)) + (mu / 3) * (shapeNorm U s)^3`. -/
noncomputable def cubicModel {ι : Type*} [Fintype ι] (f0 : ℝ) (g : ι → ℝ) (B : Matrix ι ι ℝ)
    (U : Matrix ι ι ℝ) (mu : ℝ) (s : ι → ℝ) : ℝ :=
  f0 + g ⬝ᵥ s + (1 / 2) * (s ⬝ᵥ (B *ᵥ s)) + (mu / 3) * (shapeNorm U s) ^ 3

/-- Definitional unfolding of `cubicModel`. -/
theorem cubicModel_def {ι : Type*} [Fintype ι] (f0 : ℝ) (g : ι → ℝ) (B : Matrix ι ι ℝ)
    (U : Matrix ι ι ℝ) (mu : ℝ) (s : ι → ℝ) :
    cubicModel f0 g B U mu s =
      f0 + g ⬝ᵥ s + (1 / 2) * (s ⬝ᵥ (B *ᵥ s)) + (mu / 3) * (shapeNorm U s) ^ 3 := by rfl

/-- Evaluating `cubicModel` at `0` recovers `f0`. -/
@[simp, grind =]
theorem cubicModel_zero {ι : Type*} [Fintype ι] (f0 : ℝ) (g : ι → ℝ) (B : Matrix ι ι ℝ)
    (U : Matrix ι ι ℝ) (mu : ℝ) :
    cubicModel f0 g B U mu 0 = f0 := by
  simp [cubicModel_def]

/-- When `U` is orthogonal (`Uᵀ * U = 1`) and `B = U * Matrix.diagonal lam * Uᵀ`, `cubicModel`
separates cleanly as `f0 + ∑ i, cubic1D ((Uᵀ *ᵥ g) i) (lam i) mu ((Uᵀ *ᵥ s) i)`. -/
theorem cubicModel_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f0 : ℝ) (g : ι → ℝ) {B U : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hU : Uᵀ * U = 1) (hB : B = U * Matrix.diagonal lam * Uᵀ) (mu : ℝ) (s : ι → ℝ) :
    cubicModel f0 g B U mu s =
      f0 + ∑ i : ι, cubic1D ((Uᵀ *ᵥ g) i) (lam i) mu ((Uᵀ *ᵥ s) i) := by
  have hUT : U * Uᵀ = 1 := mul_eq_one_comm.mpr hU
  have hlin : g ⬝ᵥ s = ∑ i : ι, (Uᵀ *ᵥ g) i * (Uᵀ *ᵥ s) i := by
    calc g ⬝ᵥ s = g ⬝ᵥ ((U * Uᵀ) *ᵥ s) := by rw [hUT, Matrix.one_mulVec]
      _ = g ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ s)) := by rw [Matrix.mulVec_mulVec]
      _ = (Uᵀ *ᵥ g) ⬝ᵥ (Uᵀ *ᵥ s) := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = ∑ i : ι, (Uᵀ *ᵥ g) i * (Uᵀ *ᵥ s) i := rfl
  have hquad :
      (1 / 2) * (s ⬝ᵥ (B *ᵥ s)) = ∑ i : ι, (1 / 2) * lam i * (Uᵀ *ᵥ s) i ^ 2 := by
    have hdot : s ⬝ᵥ (B *ᵥ s) = ∑ i : ι, lam i * (Uᵀ *ᵥ s) i ^ 2 := by
      calc s ⬝ᵥ (B *ᵥ s)
          = s ⬝ᵥ ((U * Matrix.diagonal lam * Uᵀ) *ᵥ s) := by rw [hB]
        _ = s ⬝ᵥ (U *ᵥ (Matrix.diagonal lam *ᵥ (Uᵀ *ᵥ s))) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = (Uᵀ *ᵥ s) ⬝ᵥ (Matrix.diagonal lam *ᵥ (Uᵀ *ᵥ s)) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = ∑ i : ι, (Uᵀ *ᵥ s) i * (lam i * (Uᵀ *ᵥ s) i) := by
            simp [dotProduct, Matrix.mulVec_diagonal]
        _ = ∑ i : ι, lam i * (Uᵀ *ᵥ s) i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcub : (mu / 3) * (shapeNorm U s) ^ 3 = ∑ i : ι, (mu / 3) * |(Uᵀ *ᵥ s) i| ^ 3 := by
    rw [shapeNorm_cube_eq_sum, Finset.mul_sum]
  rw [cubicModel_def, hlin, hquad, hcub]
  simp_rw [cubic1D_def, Finset.sum_add_distrib]
  ring

/-- Global optimality of the rotated coordinatewise 1D minimizers `cubic1DMin` for `cubicModel`
when `Uᵀ * U = 1`, `B = U * Matrix.diagonal lam * Uᵀ`, and `0 < mu`. -/
theorem cubicModel_min_of_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f0 : ℝ) (g : ι → ℝ) {B U : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hU : Uᵀ * U = 1) (hB : B = U * Matrix.diagonal lam * Uᵀ) {mu : ℝ} (hmu : 0 < mu)
    (s : ι → ℝ) :
    cubicModel f0 g B U mu (U *ᵥ fun i ↦ cubic1DMin ((Uᵀ *ᵥ g) i) (lam i) mu) ≤
      cubicModel f0 g B U mu s := by
  rw [cubicModel_eq_sum f0 g hU hB mu, cubicModel_eq_sum f0 g hU hB mu]
  have hrot : Uᵀ *ᵥ (U *ᵥ fun i ↦ cubic1DMin ((Uᵀ *ᵥ g) i) (lam i) mu) =
      fun i ↦ cubic1DMin ((Uᵀ *ᵥ g) i) (lam i) mu := by
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [hrot]
  gcongr with i
  exact cubic1DMin_isMinOn ((Uᵀ *ᵥ g) i) (lam i) hmu ((Uᵀ *ᵥ s) i)

/-- Orthogonal-complement step scalar `2 / (delta + √(delta^2 + 4 * mu * gPerpNorm))`. -/
noncomputable def practicalAlphaStar (delta mu gPerpNorm : ℝ) : ℝ :=
  2 / (delta + Real.sqrt (delta ^ 2 + 4 * mu * gPerpNorm))

/-- Definitional unfolding of `practicalAlphaStar`. -/
theorem practicalAlphaStar_def (delta mu gPerpNorm : ℝ) :
    practicalAlphaStar delta mu gPerpNorm =
      2 / (delta + Real.sqrt (delta ^ 2 + 4 * mu * gPerpNorm)) := by rfl

/-- Practical $\mathbf{U}_\perp$-free cubic subproblem step computed solely from `U_par`, `g`,
`lam_hat`, `delta`, and `mu`. -/
noncomputable def cubicPracticalStep {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U_par : Matrix ι κ ℝ) (g : ι → ℝ) (lam_hat : κ → ℝ) (delta mu : ℝ) : ι → ℝ :=
  let gPar := U_parᵀ *ᵥ g;
  let gPerpNorm := Real.sqrt (max 0 (g ⬝ᵥ g - gPar ⬝ᵥ gPar));
  let α := practicalAlphaStar delta mu gPerpNorm;
  (-α) • g + U_par *ᵥ (α • gPar + fun i ↦ cubic1DMin (gPar i) (delta + lam_hat i) mu)

/-- Definitional unfolding of `cubicPracticalStep`. -/
theorem cubicPracticalStep_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (U_par : Matrix ι κ ℝ) (g : ι → ℝ) (lam_hat : κ → ℝ) (delta mu : ℝ) :
    cubicPracticalStep U_par g lam_hat delta mu =
      let gPar := U_parᵀ *ᵥ g;
      let gPerpNorm := Real.sqrt (max 0 (g ⬝ᵥ g - gPar ⬝ᵥ gPar));
      let α := practicalAlphaStar delta mu gPerpNorm;
      (-α) • g + U_par *ᵥ (α • gPar + fun i ↦ cubic1DMin (gPar i) (delta + lam_hat i) mu) := by
  rfl

private def splitFinEquiv {n k : ℕ} (hkn : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n where
  toFun := Sum.elim (Fin.castLE hkn) (fun j ↦ ⟨k + j.val, by omega⟩)
  invFun i := if h : i.val < k then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - k, by omega⟩
  left_inv x := by
    rcases x with p | j
    · simp [p.isLt]
    · have hnot : ¬(k + j.val < k) := by omega
      simp [hnot]
  right_inv i := by
    dsimp only; split_ifs with h
    · rfl
    · apply Fin.ext; dsimp; omega

private lemma sum_fin_split {n k : ℕ} (hkn : k ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      (∑ p : Fin k, f (Fin.castLE hkn p)) + (∑ j : Fin (n - k), f ⟨k + j.val, by omega⟩) := by
  rw [← Fintype.sum_equiv (splitFinEquiv hkn) (fun x ↦ f (splitFinEquiv hkn x)) f (fun _ ↦ rfl),
    Fintype.sum_sum_type]; rfl

/-- Without forming `U_perp`, `√(max 0 (g ⬝ᵥ g - gPar ⬝ᵥ gPar))` equals `‖U_perpᵀ *ᵥ g‖₂`
whenever `U = [U_par, U_perp]` is orthogonal (`Uᵀ * U = 1`). -/
theorem gPerpNorm_eq_norm_perp {n k : ℕ} (hkn : k ≤ n)
    {U_par : Matrix (Fin n) (Fin k) ℝ} {U_perp : Matrix (Fin n) (Fin (n - k)) ℝ}
    {U : Matrix (Fin n) (Fin n) ℝ}
    (hU_par : U_par = U.submatrix id (Fin.castLE hkn))
    (hU_perp : U_perp = U.submatrix id (fun j ↦ ⟨k + j.val, by omega⟩))
    (hU : Uᵀ * U = 1) (g : Fin n → ℝ) :
    Real.sqrt (max 0 (g ⬝ᵥ g - (U_parᵀ *ᵥ g) ⬝ᵥ (U_parᵀ *ᵥ g))) =
      ‖WithLp.toLp 2 (U_perpᵀ *ᵥ g)‖ := by
  have hnorm_g : ‖WithLp.toLp 2 (Uᵀ *ᵥ g)‖ = ‖WithLp.toLp 2 g‖ :=
    norm_toLp_l2_transpose_mulVec hU g
  have hgg : g ⬝ᵥ g = (Uᵀ *ᵥ g) ⬝ᵥ (Uᵀ *ᵥ g) := by
    rw [← norm_toLp_l2_sq_eq_dotProduct, ← norm_toLp_l2_sq_eq_dotProduct, hnorm_g]
  have hpar_entry : ∀ p : Fin k, (U_parᵀ *ᵥ g) p = (Uᵀ *ᵥ g) (Fin.castLE hkn p) := fun p ↦ by
    simp [Matrix.mulVec, dotProduct, hU_par]
  have hperp_entry : ∀ j : Fin (n - k),
      (U_perpᵀ *ᵥ g) j = (Uᵀ *ᵥ g) ⟨k + j.val, by omega⟩ := fun j ↦ by
    simp [Matrix.mulVec, dotProduct, hU_perp]
  have hsplit : g ⬝ᵥ g =
      (U_parᵀ *ᵥ g) ⬝ᵥ (U_parᵀ *ᵥ g) + (U_perpᵀ *ᵥ g) ⬝ᵥ (U_perpᵀ *ᵥ g) := by
    rw [hgg]
    change (∑ i : Fin n, (Uᵀ *ᵥ g) i * (Uᵀ *ᵥ g) i) =
      (∑ p : Fin k, (U_parᵀ *ᵥ g) p * (U_parᵀ *ᵥ g) p) +
        (∑ j : Fin (n - k), (U_perpᵀ *ᵥ g) j * (U_perpᵀ *ᵥ g) j)
    rw [sum_fin_split hkn]
    simp_rw [hpar_entry, hperp_entry]
  have hsub : g ⬝ᵥ g - (U_parᵀ *ᵥ g) ⬝ᵥ (U_parᵀ *ᵥ g) =
      ‖WithLp.toLp 2 (U_perpᵀ *ᵥ g)‖ ^ 2 := by
    rw [hsplit, norm_toLp_l2_sq_eq_dotProduct]
    ring
  rw [hsub, max_eq_right (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private lemma mul_diagonal_mul_transpose_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (d : κ → ℝ) (r₁ r₂ : ι) :
    (A * Matrix.diagonal d * Aᵀ) r₁ r₂ = ∑ i : κ, A r₁ i * (d i * A r₂ i) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diagonal_mul, Matrix.transpose_apply]

private lemma mulVec_split {n k : ℕ} (hkn : k ≤ n)
    {U_par : Matrix (Fin n) (Fin k) ℝ} {U_perp : Matrix (Fin n) (Fin (n - k)) ℝ}
    {U : Matrix (Fin n) (Fin n) ℝ}
    (hU_par : U_par = U.submatrix id (Fin.castLE hkn))
    (hU_perp : U_perp = U.submatrix id (fun j ↦ ⟨k + j.val, by omega⟩)) (v : Fin n → ℝ) :
    U *ᵥ v =
      U_par *ᵥ (fun p ↦ v (Fin.castLE hkn p)) +
        U_perp *ᵥ (fun j ↦ v ⟨k + j.val, by omega⟩) := by
  ext r
  change (∑ i : Fin n, U r i * v i) =
    (∑ p : Fin k, U_par r p * v (Fin.castLE hkn p)) +
      (∑ j : Fin (n - k), U_perp r j * v ⟨k + j.val, by omega⟩)
  rw [sum_fin_split hkn]
  simp [hU_par, hU_perp]

/-- When `B = U_par * Matrix.diagonal lam_hat * U_parᵀ + delta • 1` with `0 < delta`, `0 < mu`,
and `U = [U_par, U_perp]` orthogonal with `U_perp` aligned to the residual gradient (columns
`j > 0` orthogonal to `g`), the practical $\mathbf{U}_\perp$-free step `cubicPracticalStep`
globally minimizes `cubicModel f0 g B U mu`. -/
theorem cubicPracticalStep_isMin {n k : ℕ} (hkn : k ≤ n)
    {U_par : Matrix (Fin n) (Fin k) ℝ} {U_perp : Matrix (Fin n) (Fin (n - k)) ℝ}
    {U : Matrix (Fin n) (Fin n) ℝ}
    (hU_par : U_par = U.submatrix id (Fin.castLE hkn))
    (hU_perp : U_perp = U.submatrix id (fun j ↦ ⟨k + j.val, by omega⟩))
    (hU : Uᵀ * U = 1)
    {g : Fin n → ℝ}
    (hAlign : ∀ j : Fin (n - k), 0 < (j : ℕ) → (fun r ↦ U_perp r j) ⬝ᵥ g = 0)
    {B : Matrix (Fin n) (Fin n) ℝ} {lam_hat : Fin k → ℝ} {delta : ℝ}
    (hB : B = U_par * Matrix.diagonal lam_hat * U_parᵀ + delta • 1)
    (hdelta : 0 < delta) {mu : ℝ} (hmu : 0 < mu)
    (f0 : ℝ) (s : Fin n → ℝ) :
    cubicModel f0 g B U mu (cubicPracticalStep U_par g lam_hat delta mu) ≤
      cubicModel f0 g B U mu s := by
  have hUT : U * Uᵀ = 1 := mul_eq_one_comm.mpr hU
  let lam : Fin n → ℝ := fun i ↦ if h : i.val < k then delta + lam_hat ⟨i.val, h⟩ else delta
  have hB_diag : B = U * Matrix.diagonal lam * Uᵀ := by
    ext r₁ r₂
    have hpar_part :
        ∑ p : Fin k, U r₁ (Fin.castLE hkn p) * (lam (Fin.castLE hkn p) * U r₂ (Fin.castLE hkn p)) =
          (∑ p : Fin k, U_par r₁ p * (lam_hat p * U_par r₂ p)) +
            delta * ∑ p : Fin k, U r₁ (Fin.castLE hkn p) * U r₂ (Fin.castLE hkn p) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hp : lam (Fin.castLE hkn p) = delta + lam_hat p := by simp [lam, p.isLt]
      rw [hp, hU_par]; simp only [Matrix.submatrix_apply, id_eq]; ring
    have hperp_part :
        ∑ j : Fin (n - k),
            U r₁ ⟨k + j.val, by omega⟩ * (lam ⟨k + j.val, by omega⟩ * U r₂ ⟨k + j.val, by omega⟩) =
          delta * ∑ j : Fin (n - k), U r₁ ⟨k + j.val, by omega⟩ * U r₂ ⟨k + j.val, by omega⟩ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : lam ⟨k + j.val, by omega⟩ = delta := by
        have hnot : ¬(k + j.val < k) := by omega
        simp [lam, hnot]
      rw [hj]; ring
    have hUT_entry :
        (∑ p : Fin k, U r₁ (Fin.castLE hkn p) * U r₂ (Fin.castLE hkn p)) +
            (∑ j : Fin (n - k), U r₁ ⟨k + j.val, by omega⟩ * U r₂ ⟨k + j.val, by omega⟩) =
          if r₁ = r₂ then 1 else 0 := by
      rw [← sum_fin_split hkn (fun i ↦ U r₁ i * U r₂ i)]
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
        congrFun (congrFun hUT r₁) r₂
    rw [hB, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_diagonal_mul_transpose_apply U_par lam_hat, mul_diagonal_mul_transpose_apply U lam,
      sum_fin_split hkn, hpar_part, hperp_part]
    have hsum_delta :
        delta * ∑ p : Fin k, U r₁ (Fin.castLE hkn p) * U r₂ (Fin.castLE hkn p) +
          delta * ∑ j : Fin (n - k), U r₁ ⟨k + j.val, by omega⟩ * U r₂ ⟨k + j.val, by omega⟩ =
          delta * if r₁ = r₂ then 1 else 0 := by rw [← mul_add, hUT_entry]
    linarith [hsum_delta]
  let gPar := U_parᵀ *ᵥ g
  let gPerpNorm := Real.sqrt (max 0 (g ⬝ᵥ g - gPar ⬝ᵥ gPar))
  let α := practicalAlphaStar delta mu gPerpNorm
  have hgPerpNorm : gPerpNorm = ‖WithLp.toLp 2 (U_perpᵀ *ᵥ g)‖ :=
    gPerpNorm_eq_norm_perp hkn hU_par hU_perp hU g
  have hperp_zero : ∀ j : Fin (n - k), 0 < (j : ℕ) → (U_perpᵀ *ᵥ g) j = 0 := fun j hj ↦ by
    simpa [Matrix.mulVec, dotProduct] using hAlign j hj
  have hperp_step :
      ∀ j : Fin (n - k), cubic1DMin ((U_perpᵀ *ᵥ g) j) delta mu = -α * (U_perpᵀ *ᵥ g) j := by
    intro j
    by_cases hj : 0 < (j : ℕ)
    · rw [hperp_zero j hj, cubic1DMin_def,
        ite_eq_right (fun hp ↦ absurd hp.2 (not_lt_of_ge hdelta.le))]
      simp
    · have hj0 : (j : ℕ) = 0 := Nat.eq_zero_of_not_pos hj
      have hother : ∀ j' : Fin (n - k), j' ≠ j → (U_perpᵀ *ᵥ g) j' = 0 := fun j' hne ↦
        hperp_zero j' (Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext (h0.trans hj0.symm)))
      have hnorm_j : gPerpNorm = |(U_perpᵀ *ᵥ g) j| := by
        rw [hgPerpNorm, PiLp.norm_eq_of_L2]
        have hsum_sq :
            ∑ j' : Fin (n - k), ‖(U_perpᵀ *ᵥ g) j'‖ ^ 2 = |(U_perpᵀ *ᵥ g) j| ^ 2 := by
          rw [Finset.sum_eq_single j]
          · simp [Real.norm_eq_abs]
          · intro j' _ hne
            simp [hother j' hne]
          · intro hmem
            exact absurd (Finset.mem_univ j) hmem
        rw [hsum_sq, Real.sqrt_sq (abs_nonneg _)]
      rw [cubic1DMin_def, ite_eq_right (fun hp ↦ absurd hp.2 (not_lt_of_ge hdelta.le))]
      change -2 * (U_perpᵀ *ᵥ g) j /
          (delta + Real.sqrt (delta ^ 2 + 4 * |(U_perpᵀ *ᵥ g) j| * mu)) =
        -(practicalAlphaStar delta mu gPerpNorm) * (U_perpᵀ *ᵥ g) j
      rw [practicalAlphaStar_def, hnorm_j, mul_right_comm 4 mu |(U_perpᵀ *ᵥ g) j|]
      ring
  have hstep_eq :
      cubicPracticalStep U_par g lam_hat delta mu =
        U *ᵥ fun i ↦ cubic1DMin ((Uᵀ *ᵥ g) i) (lam i) mu := by
    have hg_split : g = U_par *ᵥ gPar + U_perp *ᵥ (U_perpᵀ *ᵥ g) := by
      calc g = U *ᵥ (Uᵀ *ᵥ g) := by rw [Matrix.mulVec_mulVec, hUT, Matrix.one_mulVec]
        _ = U_par *ᵥ gPar + U_perp *ᵥ (U_perpᵀ *ᵥ g) := by
            rw [mulVec_split hkn hU_par hU_perp]
            congr 2 <;> ext idx <;> simp [gPar, Matrix.mulVec, dotProduct, hU_par, hU_perp]
    have hsplit_w :
        (U *ᵥ fun i ↦ cubic1DMin ((Uᵀ *ᵥ g) i) (lam i) mu) =
          (U_par *ᵥ fun p ↦ cubic1DMin (gPar p) (delta + lam_hat p) mu) +
            (U_perp *ᵥ fun j ↦ cubic1DMin ((U_perpᵀ *ᵥ g) j) delta mu) := by
      rw [mulVec_split hkn hU_par hU_perp]
      congr 2 <;> ext idx
      · have hlam_p : lam (Fin.castLE hkn idx) = delta + lam_hat idx := by simp [lam, idx.isLt]
        have hg_p : (Uᵀ *ᵥ g) (Fin.castLE hkn idx) = gPar idx := by
          simp [gPar, Matrix.mulVec, dotProduct, hU_par]
        rw [hlam_p, hg_p]
      · have hnot : ¬(k + idx.val < k) := by omega
        have hlam_j : lam ⟨k + idx.val, by omega⟩ = delta := by simp [lam, hnot]
        have hg_j : (Uᵀ *ᵥ g) ⟨k + idx.val, by omega⟩ = (U_perpᵀ *ᵥ g) idx := by
          simp [Matrix.mulVec, dotProduct, hU_perp]
        rw [hlam_j, hg_j]
    have hperp_lin :
        (U_perp *ᵥ fun j ↦ cubic1DMin ((U_perpᵀ *ᵥ g) j) delta mu) =
          (-α) • (U_perp *ᵥ (U_perpᵀ *ᵥ g)) := by
      ext r
      simp_rw [hperp_step]
      change (∑ j : Fin (n - k), U_perp r j * (-α * (U_perpᵀ *ᵥ g) j)) =
        -α * ∑ j : Fin (n - k), U_perp r j * (U_perpᵀ *ᵥ g) j
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [cubicPracticalStep_def]
    dsimp only
    have hg_term : (-α) • g = (-α) • (U_par *ᵥ gPar + U_perp *ᵥ (U_perpᵀ *ᵥ g)) :=
      congrArg (fun v ↦ (-α) • v) hg_split
    calc (-α) • g +
          U_par *ᵥ (α • gPar + fun p ↦ cubic1DMin (gPar p) (delta + lam_hat p) mu)
        = (-α) • (U_par *ᵥ gPar + U_perp *ᵥ (U_perpᵀ *ᵥ g)) +
            (α • (U_par *ᵥ gPar) +
              U_par *ᵥ fun p ↦ cubic1DMin (gPar p) (delta + lam_hat p) mu) := by
            rw [hg_term, Matrix.mulVec_add, Matrix.mulVec_smul]
      _ = (U_par *ᵥ fun p ↦ cubic1DMin (gPar p) (delta + lam_hat p) mu) +
            (-α) • (U_perp *ᵥ (U_perpᵀ *ᵥ g)) := by
            rw [smul_add, neg_smul, neg_smul]; abel
      _ = U *ᵥ fun i ↦ cubic1DMin ((Uᵀ *ᵥ g) i) (lam i) mu := by rw [← hperp_lin, ← hsplit_w]
  rw [hstep_eq]
  exact cubicModel_min_of_diag f0 g hU hB_diag hmu s

/-- Under the smooth-branch condition `(U_parᵀ *ᵥ g) i ≠ 0 ∨ 0 ≤ delta + lam_hat i` on every
in-subspace coordinate `i`, `cubicPracticalStep` reduces to the closed-form matrix formula
`-α • g + U_par *ᵥ ((α • 1 - Matrix.diagonal c) *ᵥ gPar)`. -/
theorem cubicPracticalStep_eq_matrix_formula {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (U_par : Matrix ι κ ℝ) (g : ι → ℝ) (lam_hat : κ → ℝ) {delta mu : ℝ}
    (hReg : ∀ i : κ, (U_parᵀ *ᵥ g) i ≠ 0 ∨ 0 ≤ delta + lam_hat i) :
    let gPar := U_parᵀ *ᵥ g;
    let α := practicalAlphaStar delta mu (Real.sqrt (max 0 (g ⬝ᵥ g - gPar ⬝ᵥ gPar)));
    cubicPracticalStep U_par g lam_hat delta mu =
      (-α) • g +
        U_par *ᵥ
          ((α • (1 : Matrix κ κ ℝ) -
            Matrix.diagonal (fun i ↦ smoothCubicCoeff (gPar i) (delta + lam_hat i) mu)) *ᵥ
            gPar) := by
  intro gPar α
  rw [cubicPracticalStep_def]
  dsimp only
  refine congrArg (fun v ↦ (-α) • g + U_par *ᵥ v) ?_
  ext i
  have hi : cubic1DMin (gPar i) (delta + lam_hat i) mu =
      -smoothCubicCoeff (gPar i) (delta + lam_hat i) mu * gPar i :=
    (smoothCubicCoeff_mul_neg_eq_cubic1DMin_of (hReg i)).symm
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec, Pi.sub_apply,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_diagonal]
  rw [hi]
  ring

end CubicModel

/-! ### Concrete Witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness with a non-trivial proper rotation `U` (`Uᵀ * U = 1`, `U ≠ 1`) and
vectors `s₁, s₂, s₃` demonstrating upper tightness (`s₁`), lower tightness (`s₂`), and simultaneous
strict inequalities (`s₃`) in `n^{-1/6} ‖s‖₂ ≤ ‖s‖_U ≤ ‖s‖₂`. -/
private theorem exists_finTwo_shapeNorm_equiv_witness :
    ∃ U : Matrix (Fin 2) (Fin 2) ℝ, Uᵀ * U = 1 ∧ U ≠ 1 ∧
      ∃ s₁ s₂ s₃ : Fin 2 → ℝ,
        (shapeNorm U s₁ = ‖WithLp.toLp 2 s₁‖ ∧
          ‖WithLp.toLp 2 s₁‖ < (Fintype.card (Fin 2) : ℝ) ^ (1 / 6 : ℝ) * shapeNorm U s₁) ∧
        (shapeNorm U s₂ < ‖WithLp.toLp 2 s₂‖ ∧
          ‖WithLp.toLp 2 s₂‖ = (Fintype.card (Fin 2) : ℝ) ^ (1 / 6 : ℝ) * shapeNorm U s₂) ∧
        (shapeNorm U s₃ < ‖WithLp.toLp 2 s₃‖ ∧
          ‖WithLp.toLp 2 s₃‖ < (Fintype.card (Fin 2) : ℝ) ^ (1 / 6 : ℝ) * shapeNorm U s₃) := by
  let c : ℝ := 1 / Real.sqrt 2
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then c else if i = 0 then -c else c
  have hc_pos : 0 < c := by positivity
  have hc2 : c ^ 2 = 1 / 2 := by dsimp [c]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hU_orth : Uᵀ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> linarith [hc2]
  have hU_ne : U ≠ 1 := by
    intro h
    have hc0 : -c = 0 := by simpa [U] using congrFun (congrFun h 0) 1
    linarith
  let s₁ : Fin 2 → ℝ := fun _ ↦ c
  let s₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else Real.sqrt 2
  let s₃ : Fin 2 → ℝ := fun i ↦ if i = 0 then -c else 3 * c
  have hs1_rot : Uᵀ *ᵥ s₁ = fun i ↦ if i = 0 then 1 else 0 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, U, s₁, Matrix.of_apply, Fin.sum_univ_two]
      linarith [hc2]
    · simp [U, s₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hs1_shape : shapeNorm U s₁ = 1 := by
    have hcube : shapeNorm U s₁ ^ 3 = 1 := by
      rw [shapeNorm_cube_eq_sum, hs1_rot, Fin.sum_univ_two]; norm_num
    nlinarith [sq_nonneg (shapeNorm U s₁ - 1), shapeNorm_nonneg U s₁]
  have hs1_l2 : ‖WithLp.toLp 2 s₁‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    have hsum : ‖s₁ 0‖ ^ 2 + ‖s₁ 1‖ ^ 2 = 1 := by
      simp [s₁, Real.norm_eq_abs, sq_abs]; linarith [hc2]
    rw [hsum, Real.sqrt_one]
  have hs2_rot : Uᵀ *ᵥ s₂ = fun _ ↦ 1 := by
    ext i
    have hc_sqrt : c * Real.sqrt 2 = 1 := by dsimp [c]; rw [one_div_mul_cancel (by positivity)]
    fin_cases i <;> simp [U, s₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc_sqrt]
  have hs2_shape : shapeNorm U s₂ = (2 : ℝ) ^ (1 / 3 : ℝ) := by
    have hcube : shapeNorm U s₂ ^ 3 = 2 := by
      rw [shapeNorm_cube_eq_sum, hs2_rot, Fin.sum_univ_two]; norm_num
    have hpow : shapeNorm U s₂ ^ 3 = ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [hcube, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]; norm_num
    exact le_antisymm
      (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow.le)
      (le_of_pow_le_pow_left₀ (by norm_num) (shapeNorm_nonneg U s₂) hpow.ge)
  have hs2_l2 : ‖WithLp.toLp 2 s₂‖ = (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    have hsum : ‖s₂ 0‖ ^ 2 + ‖s₂ 1‖ ^ 2 = 2 := by simp [s₂, Real.norm_eq_abs, sq_abs]
    rw [hsum, Real.sqrt_eq_rpow]
  have hs3_rot : Uᵀ *ᵥ s₃ = fun i ↦ if i = 0 then 1 else 2 := by
    ext i
    fin_cases i <;>
      simp [U, s₃, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring_nf <;> linarith [hc2]
  have hs3_shape : shapeNorm U s₃ ^ 3 = 9 := by
    rw [shapeNorm_cube_eq_sum, hs3_rot, Fin.sum_univ_two]; norm_num
  have hs3_l2 : ‖WithLp.toLp 2 s₃‖ = Real.sqrt 5 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    have h0 : ‖s₃ 0‖ ^ 2 = c ^ 2 := by simp [s₃, Real.norm_eq_abs]
    have h1 : ‖s₃ 1‖ ^ 2 = 9 * c ^ 2 := by
      calc ‖s₃ 1‖ ^ 2 = |3 * c| ^ 2 := by simp [s₃, Real.norm_eq_abs]
        _ = 9 * c ^ 2 := by rw [abs_mul, mul_pow, sq_abs]; norm_num
    have hsum : ‖s₃ 0‖ ^ 2 + ‖s₃ 1‖ ^ 2 = 5 := by linarith [h0, h1, hc2]
    rw [hsum]
  refine ⟨U, hU_orth, hU_ne, s₁, s₂, s₃, ?_, ?_, ?_⟩
  · refine ⟨hs1_shape.trans hs1_l2.symm, ?_⟩
    rw [hs1_l2, hs1_shape, Fintype.card_fin, Nat.cast_ofNat, mul_one]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  · refine ⟨?_, ?_⟩
    · rw [hs2_shape, hs2_l2]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    · rw [hs2_l2, hs2_shape, Fintype.card_fin, Nat.cast_ofNat, ← Real.rpow_add (by norm_num)]
      norm_num
  · have h6_shape : shapeNorm U s₃ ^ 6 = 81 := by
      calc shapeNorm U s₃ ^ 6 = (shapeNorm U s₃ ^ 3) ^ 2 := by ring
        _ = 81 := by rw [hs3_shape]; norm_num
    have h6_l2 : ‖WithLp.toLp 2 s₃‖ ^ 6 = 125 := by
      rw [hs3_l2]
      calc (Real.sqrt 5) ^ 6 = ((Real.sqrt 5) ^ 2) ^ 3 := by ring
        _ = 125 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have h6_card : ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = 2 := by
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by norm_num)]; norm_num
    refine ⟨lt_of_pow_lt_pow_left₀ 6 (norm_nonneg _) (by linarith), ?_⟩
    have hrhs : ‖WithLp.toLp 2 s₃‖ ^ 6 <
        ((Fintype.card (Fin 2) : ℝ) ^ (1 / 6 : ℝ) * shapeNorm U s₃) ^ 6 := by
      rw [Fintype.card_fin, Nat.cast_ofNat, mul_pow, h6_card, h6_shape, h6_l2]; norm_num
    exact lt_of_pow_lt_pow_left₀ 6 (mul_nonneg (by positivity) (shapeNorm_nonneg U s₃)) hrhs

/-- Concrete `g = 0`, `lam = -2`, `mu = 1` witness showing `0` is a strict local maximum
(`cubic1D 0 (-2) 1 0 = 0`), whereas `cubic1DMin 0 (-2) 1 = 2` attains the global minimum
`-4 / 3`. -/
private theorem exists_cubic1D_zero_grad_neg_curv_witness :
    cubic1D 0 (-2) 1 0 = 0 ∧
      (∀ s : ℝ, s ≠ 0 → |s| < 3 → cubic1D 0 (-2) 1 s < cubic1D 0 (-2) 1 0) ∧
      cubic1DMin 0 (-2) 1 = 2 ∧
      cubic1D 0 (-2) 1 (cubic1DMin 0 (-2) 1) = -4 / 3 ∧
      (∀ s : ℝ, -4 / 3 ≤ cubic1D 0 (-2) 1 s) := by
  have hmin2 : cubic1DMin 0 (-2) 1 = 2 := by
    rw [cubic1DMin_def, ite_eq_left ⟨rfl, by norm_num⟩]
    norm_num
  have hval_min2 : cubic1D 0 (-2) 1 (cubic1DMin 0 (-2) 1) = -4 / 3 := by
    rw [hmin2, cubic1D_def]
    norm_num
  refine ⟨cubic1D_zero 0 (-2) 1, ?_, hmin2, hval_min2, ?_⟩
  · intro s hs hlt
    rw [cubic1D_zero, cubic1D_def, zero_mul, zero_add, ← sq_abs s]
    have hpos_sq : 0 < |s| ^ 2 := sq_pos_of_pos (abs_pos.mpr hs)
    have hfac : |s| / 3 - 1 < 0 := by linarith
    calc (1 / 2 : ℝ) * (-2) * |s| ^ 2 + (1 / 3 : ℝ) * |s| ^ 3
        = |s| ^ 2 * (|s| / 3 - 1) := by ring
      _ < 0 := mul_neg_of_pos_of_neg hpos_sq hfac
  · intro s
    have hglob := cubic1DMin_isMinOn 0 (-2) (by norm_num : (0 : ℝ) < 1) s
    linarith [hval_min2]

end Witnesses

end PaperLib.Optimization
