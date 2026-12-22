module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Process.Filtration

import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Probability.Martingale.Concentration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Martingale.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# Vovk–Azoury–Warmuth Online Linear Regression Forecaster

This module develops the Vovk–Azoury–Warmuth (VAW) forecaster for online linear regression under
squared loss, following Vovk (2001), Azoury and Warmuth (2001), and Cesa-Bianchi and Lugosi (2006,
Chapter 11.8):

1. The regularized design matrix $V_t = \lambda I + \sum_{s < t} x_s x_s^\top$, response vector
   $r_t = \sum_{s < t} y_s x_s$, VAW prediction $\hat{y}_t = x_t^\top V_{t+1}^{-1} r_t$, and its
   clipped version in $[-Y, Y]$.
2. The elliptical potential lemma bounding $\sum_{t < T} x_t^\top V_{t+1}^{-1} x_t$ by
   $\log(\det V_T / \det(\lambda I))$ and by $d \log(1 + T L^2 / (d \lambda))$.
3. The exact deterministic per-step ridge-loss identity and logarithmic regret bound for both the
   unclipped and clipped VAW forecasters.
4. High-probability online squared-error conversion against a conditional linear mean via
   Freedman's exponential supermartingale inequality, together with a convenience bridge to
   `EuclideanSpace ℝ (Fin d)`.
5. A non-degenerate `Fin 2` witness verifying positive-definiteness, non-trivial prediction, and
   the exact regret bound.

## Main declarations

- `ProbabilityTheory.vawDesignMatrix`, `ProbabilityTheory.vawResponseVec`,
  `ProbabilityTheory.vawPredict`, `ProbabilityTheory.vawClippedPredict`: VAW design matrix,
  response accumulator, and unclipped/clipped forecasters.
- `ProbabilityTheory.sum_vawQuadraticForm_le_log_det`,
  `ProbabilityTheory.sum_vawQuadraticForm_le_card_mul_log`: elliptical potential inequalities.
- `ProbabilityTheory.vawRidgeMinimizer`, `ProbabilityTheory.vawRegLoss`,
  `ProbabilityTheory.vaw_sq_regret_le`, `ProbabilityTheory.vaw_clipped_sq_regret_le`: exact
  deterministic VAW squared-loss regret bounds.
- `ProbabilityTheory.vaw_clipped_sq_error_prob_le`,
  `ProbabilityTheory.vawClippedPredictEuclidean`,
  `ProbabilityTheory.vaw_euclidean_sq_error_prob_le`: high-probability online squared-error bounds
  and Euclidean-space bridge.
- `ProbabilityTheory.exists_nontrivial_vaw_fin2_witness`: concrete `Fin 2` non-vacuity witness.

## Implementation notes

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Karthik Sridharan, Seung Won Wilson Yoo, *Online Learning with Unknown Constraints*,
  arXiv:2403.04033 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators
open Matrix MeasureTheory

namespace ProbabilityTheory

/-! ### 1. VAW Design Matrix, Forecaster, and Clipped Forecaster -/

section DesignMatrix

variable {ι : Type*}

/-- The ridge-regularized design matrix
$V_t = \lambda I + \sum_{s = 0}^{t - 1} x_s x_s^\top$ at round $t$. -/
def vawDesignMatrix [DecidableEq ι] (lam : ℝ) (x : ℕ → ι → ℝ) (t : ℕ) : Matrix ι ι ℝ :=
  lam • (1 : Matrix ι ι ℝ) + ∑ s ∈ Finset.range t, Matrix.vecMulVec (x s) (x s)

/-- Definitional unfolding of `vawDesignMatrix`. -/
theorem vawDesignMatrix_def [DecidableEq ι] (lam : ℝ) (x : ℕ → ι → ℝ) (t : ℕ) :
    vawDesignMatrix lam x t =
      lam • (1 : Matrix ι ι ℝ) + ∑ s ∈ Finset.range t, Matrix.vecMulVec (x s) (x s) := by
  rfl

/-- At round `0`, the VAW design matrix equals $\lambda I$. -/
@[simp]
theorem vawDesignMatrix_zero [DecidableEq ι] (lam : ℝ) (x : ℕ → ι → ℝ) :
    vawDesignMatrix lam x 0 = lam • (1 : Matrix ι ι ℝ) := by
  simp [vawDesignMatrix]

/-- One-step rank-one update for the VAW design matrix: $V_{t+1} = V_t + x_t x_t^\top$. -/
@[simp]
theorem vawDesignMatrix_succ [DecidableEq ι] (lam : ℝ) (x : ℕ → ι → ℝ) (t : ℕ) :
    vawDesignMatrix lam x (t + 1) = vawDesignMatrix lam x t + Matrix.vecMulVec (x t) (x t) := by
  simp [vawDesignMatrix, Finset.sum_range_succ, add_assoc]

/-- For positive regularization $\lambda > 0$, the VAW design matrix is positive definite at every
round $t$. -/
theorem vawDesignMatrix_posDef [Finite ι] [DecidableEq ι] {lam : ℝ} (hlam : 0 < lam)
    (x : ℕ → ι → ℝ) (t : ℕ) : (vawDesignMatrix lam x t).PosDef := by
  induction t with
  | zero =>
    rw [vawDesignMatrix_zero, Matrix.smul_one_eq_diagonal]
    exact Matrix.PosDef.diagonal (fun _ ↦ hlam)
  | succ t ih =>
    rw [vawDesignMatrix_succ]
    simpa only [star_trivial] using ih.add_vecMulVec_self_star (x t)

/-- For $\lambda > 0$, the VAW design matrix is invertible at every round $t$. -/
theorem vawDesignMatrix_isUnit [Fintype ι] [DecidableEq ι] {lam : ℝ} (hlam : 0 < lam)
    (x : ℕ → ι → ℝ) (t : ℕ) : IsUnit (vawDesignMatrix lam x t) :=
  (vawDesignMatrix_posDef hlam x t).isUnit

/-- For $\lambda > 0$, the VAW design matrix has strictly positive determinant at every round
$t$. -/
theorem vawDesignMatrix_det_pos [Fintype ι] [DecidableEq ι] {lam : ℝ} (hlam : 0 < lam)
    (x : ℕ → ι → ℝ) (t : ℕ) : 0 < (vawDesignMatrix lam x t).det :=
  (vawDesignMatrix_posDef hlam x t).det_pos

/-- The cumulative feature-response vector $r_t = \sum_{s = 0}^{t - 1} y_s x_s$ at round $t$. -/
def vawResponseVec (x : ℕ → ι → ℝ) (y : ℕ → ℝ) (t : ℕ) : ι → ℝ :=
  ∑ s ∈ Finset.range t, y s • x s

/-- Definitional unfolding of `vawResponseVec`. -/
theorem vawResponseVec_def (x : ℕ → ι → ℝ) (y : ℕ → ℝ) (t : ℕ) :
    vawResponseVec x y t = ∑ s ∈ Finset.range t, y s • x s := by
  rfl

/-- At round `0`, the response vector is zero. -/
@[simp]
theorem vawResponseVec_zero (x : ℕ → ι → ℝ) (y : ℕ → ℝ) : vawResponseVec x y 0 = 0 := by
  simp [vawResponseVec]

/-- One-step update for the response vector: $r_{t+1} = r_t + y_t x_t$. -/
@[simp]
theorem vawResponseVec_succ (x : ℕ → ι → ℝ) (y : ℕ → ℝ) (t : ℕ) :
    vawResponseVec x y (t + 1) = vawResponseVec x y t + y t • x t := by
  simp [vawResponseVec, Finset.sum_range_succ]

/-- The unclipped Vovk–Azoury–Warmuth forecaster prediction
$\hat{y}_t = x_t^\top V_{t+1}^{-1} r_t$ at round $t$. -/
noncomputable def vawPredict [Fintype ι] [DecidableEq ι] (lam : ℝ) (x : ℕ → ι → ℝ) (y : ℕ → ℝ)
    (t : ℕ) : ℝ :=
  x t ⬝ᵥ ((vawDesignMatrix lam x (t + 1))⁻¹ *ᵥ vawResponseVec x y t)

/-- Definitional unfolding of `vawPredict`. -/
theorem vawPredict_def [Fintype ι] [DecidableEq ι] (lam : ℝ) (x : ℕ → ι → ℝ) (y : ℕ → ℝ)
    (t : ℕ) :
    vawPredict lam x y t =
      x t ⬝ᵥ ((vawDesignMatrix lam x (t + 1))⁻¹ *ᵥ vawResponseVec x y t) := by
  rfl

/-- The clipped Vovk–Azoury–Warmuth forecaster prediction
$\tilde{y}_t = \max(-Y, \min(Y, \hat{y}_t)) \in [-Y, Y]$. -/
noncomputable def vawClippedPredict [Fintype ι] [DecidableEq ι] (lam Y : ℝ) (x : ℕ → ι → ℝ)
    (y : ℕ → ℝ) (t : ℕ) : ℝ :=
  max (-Y) (min Y (vawPredict lam x y t))

/-- Definitional unfolding of `vawClippedPredict`. -/
theorem vawClippedPredict_def [Fintype ι] [DecidableEq ι] (lam Y : ℝ) (x : ℕ → ι → ℝ) (y : ℕ → ℝ)
    (t : ℕ) :
    vawClippedPredict lam Y x y t = max (-Y) (min Y (vawPredict lam x y t)) := by
  rfl

/-- For `0 ≤ Y`, the clipped VAW prediction lies in `Set.Icc (-Y) Y`. -/
theorem vawClippedPredict_mem_Icc [Fintype ι] [DecidableEq ι] {lam Y : ℝ} (hY : 0 ≤ Y)
    (x : ℕ → ι → ℝ) (y : ℕ → ℝ) (t : ℕ) :
    vawClippedPredict lam Y x y t ∈ Set.Icc (-Y) Y :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- For `0 ≤ Y`, the absolute value of the clipped VAW prediction is at most `Y`. -/
theorem abs_vawClippedPredict_le [Fintype ι] [DecidableEq ι] {lam Y : ℝ} (hY : 0 ≤ Y)
    (x : ℕ → ι → ℝ) (y : ℕ → ℝ) (t : ℕ) :
    |vawClippedPredict lam Y x y t| ≤ Y :=
  abs_le.mpr (vawClippedPredict_mem_Icc hY x y t)

/-- Clipping to `[-Y, Y]` never increases squared error against any target `y t ∈ [-Y, Y]`. -/
theorem sq_vawClippedPredict_sub_le [Fintype ι] [DecidableEq ι] (lam Y : ℝ) (x : ℕ → ι → ℝ)
    (y : ℕ → ℝ) (t : ℕ) (hy : y t ∈ Set.Icc (-Y) Y) :
    (vawClippedPredict lam Y x y t - y t) ^ 2 ≤ (vawPredict lam x y t - y t) ^ 2 := by
  rw [vawClippedPredict_def]
  set p := vawPredict lam x y t
  rcases le_total p (-Y) with hp1 | hp1
  · rw [min_eq_right (by linarith [hy.1, hy.2]), max_eq_left hp1]
    nlinarith [hy.1, hy.2]
  · rcases le_total p Y with hp2 | hp2
    · rw [min_eq_right hp2, max_eq_right hp1]
    · rw [min_eq_left hp2, max_eq_right (by linarith [hy.1, hy.2])]
      nlinarith [hy.1, hy.2]

end DesignMatrix

/-! ### 2. Elliptical Potential Lemma -/

section EllipticalPotential

variable {ι : Type*} [Fintype ι]

private lemma vecMulVec_mulVec_real (u v w : ι → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum,
    mul_left_comm, mul_comm]

private lemma smul_mulVec_real (c : ℝ) (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    (c • A) *ᵥ v = c • (A *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

variable [DecidableEq ι]

private lemma dotProduct_inv_mulVec_nonneg {A : Matrix ι ι ℝ} (hA : A.PosDef) (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ (A⁻¹ *ᵥ v) := by
  simpa only [star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg v

private lemma vecMul_inv_eq_inv_mulVec {A : Matrix ι ι ℝ} (hA : A.PosDef) (v : ι → ℝ) :
    v ᵥ* A⁻¹ = A⁻¹ *ᵥ v := by
  have hsymm : A⁻¹ᵀ = A⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.inv.isHermitian.eq
  rw [← Matrix.mulVec_transpose, hsymm]

private lemma dotProduct_inv_mulVec_comm {A : Matrix ι ι ℝ} (hA : A.PosDef) (u v : ι → ℝ) :
    u ⬝ᵥ (A⁻¹ *ᵥ v) = v ⬝ᵥ (A⁻¹ *ᵥ u) := by
  rw [dotProduct_mulVec, vecMul_inv_eq_inv_mulVec hA, dotProduct_comm]

/-- Sherman–Morrison action of $V_{t+1}^{-1}$ on $x_t$:
$V_{t+1}^{-1} x_t = (1 + x_t^\top V_t^{-1} x_t)^{-1} V_t^{-1} x_t$. -/
theorem vawDesignMatrix_inv_mulVec_self {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ι → ℝ) (t : ℕ) :
    (vawDesignMatrix lam x (t + 1))⁻¹ *ᵥ x t =
      (1 + x t ⬝ᵥ ((vawDesignMatrix lam x t)⁻¹ *ᵥ x t))⁻¹ •
        ((vawDesignMatrix lam x t)⁻¹ *ᵥ x t) := by
  set V := vawDesignMatrix lam x t
  have hV : V.PosDef := vawDesignMatrix_posDef hlam x t
  set u := x t ⬝ᵥ (V⁻¹ *ᵥ x t)
  have hu : 0 ≤ u := dotProduct_inv_mulVec_nonneg hV (x t)
  have h1u : 1 + u ≠ 0 := by linarith
  have hinv : (V + Matrix.vecMulVec (x t) (x t))⁻¹ =
      V⁻¹ - (1 + u)⁻¹ • Matrix.vecMulVec (V⁻¹ *ᵥ x t) (x t ᵥ* V⁻¹) := by
    simpa only [star_trivial] using hV.inv_add_vecMulVec_self_star (x t)
  rw [vawDesignMatrix_succ, hinv, Matrix.sub_mulVec, smul_mulVec_real,
    vecMulVec_mulVec_real, vecMul_inv_eq_inv_mulVec hV, dotProduct_comm (V⁻¹ *ᵥ x t) (x t)]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change (V⁻¹ *ᵥ x t) i - (1 + u)⁻¹ * (u * (V⁻¹ *ᵥ x t) i) = (1 + u)⁻¹ * (V⁻¹ *ᵥ x t) i
  field_simp [h1u]
  ring

/-- Quadratic-form rank-one identity:
$x_t^\top V_{t+1}^{-1} x_t = \frac{u_t}{1 + u_t}$ where $u_t = x_t^\top V_t^{-1} x_t$. -/
theorem vawQuadraticForm_succ_eq_div {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ι → ℝ) (t : ℕ) :
    x t ⬝ᵥ ((vawDesignMatrix lam x (t + 1))⁻¹ *ᵥ x t) =
      (x t ⬝ᵥ ((vawDesignMatrix lam x t)⁻¹ *ᵥ x t)) /
        (1 + x t ⬝ᵥ ((vawDesignMatrix lam x t)⁻¹ *ᵥ x t)) := by
  rw [vawDesignMatrix_inv_mulVec_self hlam x t, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]

/-- The VAW quadratic form $x_t^\top V_{t+1}^{-1} x_t$ is nonnegative. -/
theorem vawQuadraticForm_succ_nonneg {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ι → ℝ) (t : ℕ) :
    0 ≤ x t ⬝ᵥ ((vawDesignMatrix lam x (t + 1))⁻¹ *ᵥ x t) :=
  dotProduct_inv_mulVec_nonneg (vawDesignMatrix_posDef hlam x (t + 1)) (x t)

/-- The VAW quadratic form $x_t^\top V_{t+1}^{-1} x_t$ is strictly less than $1$. -/
theorem vawQuadraticForm_succ_lt_one {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ι → ℝ) (t : ℕ) :
    x t ⬝ᵥ ((vawDesignMatrix lam x (t + 1))⁻¹ *ᵥ x t) < 1 := by
  rw [vawQuadraticForm_succ_eq_div hlam x t]
  have hu : 0 ≤ x t ⬝ᵥ ((vawDesignMatrix lam x t)⁻¹ *ᵥ x t) :=
    dotProduct_inv_mulVec_nonneg (vawDesignMatrix_posDef hlam x t) (x t)
  rw [div_lt_one (by linarith)]
  linarith

/-- Matrix determinant update for the VAW design matrix:
$\det V_{t+1} = \det V_t \cdot (1 + x_t^\top V_t^{-1} x_t)$. -/
theorem vawDesignMatrix_det_succ {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ι → ℝ) (t : ℕ) :
    (vawDesignMatrix lam x (t + 1)).det =
      (vawDesignMatrix lam x t).det * (1 + x t ⬝ᵥ ((vawDesignMatrix lam x t)⁻¹ *ᵥ x t)) := by
  have hdet : (vawDesignMatrix lam x t).det ≠ 0 := (vawDesignMatrix_det_pos hlam x t).ne'
  rw [vawDesignMatrix_succ, Matrix.det_add_vecMulVec, Matrix.inv_def, Ring.inverse_eq_inv',
    smul_mulVec_real, dotProduct_smul, smul_eq_mul, mul_add, mul_one, ← mul_assoc,
    mul_inv_cancel₀ hdet, one_mul]

/-- **Elliptical potential lemma (log-determinant form)**:
$\sum_{t=0}^{T-1} x_t^\top V_{t+1}^{-1} x_t \le \log(\det V_T / \det(\lambda I))$. -/
theorem sum_vawQuadraticForm_le_log_det {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ι → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, x t ⬝ᵥ ((vawDesignMatrix lam x (t + 1))⁻¹ *ᵥ x t) ≤
      Real.log ((vawDesignMatrix lam x T).det / (lam • (1 : Matrix ι ι ℝ)).det) := by
  have hstep : ∀ t ∈ Finset.range T,
      x t ⬝ᵥ ((vawDesignMatrix lam x (t + 1))⁻¹ *ᵥ x t) ≤
        Real.log (vawDesignMatrix lam x (t + 1)).det -
          Real.log (vawDesignMatrix lam x t).det := by
    intro t _
    set u := x t ⬝ᵥ ((vawDesignMatrix lam x t)⁻¹ *ᵥ x t)
    have hu : 0 ≤ u := dotProduct_inv_mulVec_nonneg (vawDesignMatrix_posDef hlam x t) (x t)
    have h1u : 0 < 1 + u := by linarith
    have hq : x t ⬝ᵥ ((vawDesignMatrix lam x (t + 1))⁻¹ *ᵥ x t) = 1 - (1 + u)⁻¹ := by
      rw [vawQuadraticForm_succ_eq_div hlam x t]
      change u / (1 + u) = 1 - (1 + u)⁻¹
      field_simp [h1u.ne']
      ring
    have hlog : Real.log (vawDesignMatrix lam x (t + 1)).det -
        Real.log (vawDesignMatrix lam x t).det = Real.log (1 + u) := by
      rw [vawDesignMatrix_det_succ hlam x t,
        Real.log_mul (vawDesignMatrix_det_pos hlam x t).ne' h1u.ne']
      ring
    rw [hq, hlog]
    exact Real.one_sub_inv_le_log_of_pos h1u
  calc ∑ t ∈ Finset.range T, x t ⬝ᵥ ((vawDesignMatrix lam x (t + 1))⁻¹ *ᵥ x t)
      ≤ ∑ t ∈ Finset.range T,
          (Real.log (vawDesignMatrix lam x (t + 1)).det -
            Real.log (vawDesignMatrix lam x t).det) := Finset.sum_le_sum hstep
    _ = Real.log (vawDesignMatrix lam x T).det - Real.log (vawDesignMatrix lam x 0).det :=
        Finset.sum_range_sub (fun t ↦ Real.log (vawDesignMatrix lam x t).det) T
    _ = Real.log ((vawDesignMatrix lam x T).det / (lam • (1 : Matrix ι ι ℝ)).det) := by
        rw [vawDesignMatrix_zero, Real.log_div (vawDesignMatrix_det_pos hlam x T).ne'
          (by simpa [vawDesignMatrix_zero] using (vawDesignMatrix_det_pos hlam x 0).ne')]

/-- **Elliptical potential lemma (trace / AM–GM form)**: if $\|x_t\|_2^2 \le L^2$ for all
$t < T$, then
$\sum_{t=0}^{T-1} x_t^\top V_{t+1}^{-1} x_t \le d \log(1 + T L^2 / (d \lambda))$. -/
theorem sum_vawQuadraticForm_le_card_mul_log [Nonempty ι] {lam L : ℝ} (hlam : 0 < lam)
    {x : ℕ → ι → ℝ} {T : ℕ} (hx : ∀ t < T, ∑ i, (x t i) ^ 2 ≤ L ^ 2) :
    ∑ t ∈ Finset.range T, x t ⬝ᵥ ((vawDesignMatrix lam x (t + 1))⁻¹ *ᵥ x t) ≤
      (Fintype.card ι : ℝ) *
        Real.log (1 + (T : ℝ) * L ^ 2 / ((Fintype.card ι : ℝ) * lam)) := by
  have hd_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hV_posDef : (vawDesignMatrix lam x T).PosDef := vawDesignMatrix_posDef hlam x T
  have hdet0 : (lam • (1 : Matrix ι ι ℝ)).det = lam ^ Fintype.card ι := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
  have htr_sum : (vawDesignMatrix lam x T).trace =
      (Fintype.card ι : ℝ) * lam + ∑ t ∈ Finset.range T, ∑ i, (x t i) ^ 2 := by
    rw [vawDesignMatrix_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
      smul_eq_mul, mul_comm]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply, Matrix.vecMulVec_apply, ← sq]
    exact Finset.sum_comm
  have htr_nonneg : 0 ≤ (vawDesignMatrix lam x T).trace := by
    rw [htr_sum]
    exact add_nonneg (by positivity)
      (Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have htrace_le : (vawDesignMatrix lam x T).trace ≤
      (Fintype.card ι : ℝ) * lam + (T : ℝ) * L ^ 2 := by
    rw [htr_sum]
    have hsum_le : ∑ t ∈ Finset.range T, ∑ i, (x t i) ^ 2 ≤ (T : ℝ) * L ^ 2 :=
      (Finset.sum_le_sum fun t ht ↦ hx t (Finset.mem_range.mp ht)).trans_eq (by simp)
    linarith
  have hratio_le : (vawDesignMatrix lam x T).det / (lam • (1 : Matrix ι ι ℝ)).det ≤
      (1 + (T : ℝ) * L ^ 2 / ((Fintype.card ι : ℝ) * lam)) ^ Fintype.card ι := by
    rw [hdet0]
    have hbase_le : (vawDesignMatrix lam x T).trace / (Fintype.card ι : ℝ) / lam ≤
        1 + (T : ℝ) * L ^ 2 / ((Fintype.card ι : ℝ) * lam) := by
      rw [div_div, div_le_iff₀ (mul_pos hd_pos hlam)]
      have hmul : (1 + (T : ℝ) * L ^ 2 / ((Fintype.card ι : ℝ) * lam)) *
          ((Fintype.card ι : ℝ) * lam) = (Fintype.card ι : ℝ) * lam + (T : ℝ) * L ^ 2 := by
        field_simp [hd_pos.ne', hlam.ne']
      linarith
    calc (vawDesignMatrix lam x T).det / lam ^ Fintype.card ι
        ≤ ((vawDesignMatrix lam x T).trace / (Fintype.card ι : ℝ)) ^ Fintype.card ι /
            lam ^ Fintype.card ι :=
          div_le_div_of_nonneg_right hV_posDef.posSemidef.det_le_trace_div_card_pow
            (pow_nonneg hlam.le _)
      _ = ((vawDesignMatrix lam x T).trace / (Fintype.card ι : ℝ) / lam) ^ Fintype.card ι := by
          rw [← div_pow]
      _ ≤ (1 + (T : ℝ) * L ^ 2 / ((Fintype.card ι : ℝ) * lam)) ^ Fintype.card ι :=
          pow_le_pow_left₀ (div_nonneg (div_nonneg htr_nonneg hd_pos.le) hlam.le) hbase_le _
  have hratio_pos : 0 < (vawDesignMatrix lam x T).det / (lam • (1 : Matrix ι ι ℝ)).det := by
    rw [hdet0]
    exact div_pos hV_posDef.det_pos (pow_pos hlam _)
  calc ∑ t ∈ Finset.range T, x t ⬝ᵥ ((vawDesignMatrix lam x (t + 1))⁻¹ *ᵥ x t)
      ≤ Real.log ((vawDesignMatrix lam x T).det / (lam • (1 : Matrix ι ι ℝ)).det) :=
        sum_vawQuadraticForm_le_log_det hlam x T
    _ ≤ Real.log ((1 + (T : ℝ) * L ^ 2 / ((Fintype.card ι : ℝ) * lam)) ^ Fintype.card ι) :=
        Real.log_le_log hratio_pos hratio_le
    _ = (Fintype.card ι : ℝ) *
          Real.log (1 + (T : ℝ) * L ^ 2 / ((Fintype.card ι : ℝ) * lam)) := by
        rw [Real.log_pow]

end EllipticalPotential

/-! ### 3. Exact Deterministic VAW Regret Theorem -/

section DeterministicRegret

variable {ι : Type*} [Fintype ι]

/-- The ridge-regularized cumulative squared loss
$L_t(w) = \lambda \|w\|_2^2 + \sum_{s = 0}^{t - 1} (w \cdot x_s - y_s)^2$. -/
def vawRegLoss (lam : ℝ) (x : ℕ → ι → ℝ) (y : ℕ → ℝ) (t : ℕ) (w : ι → ℝ) : ℝ :=
  lam * (w ⬝ᵥ w) + ∑ s ∈ Finset.range t, (w ⬝ᵥ x s - y s) ^ 2

/-- Definitional unfolding of `vawRegLoss`. -/
theorem vawRegLoss_def (lam : ℝ) (x : ℕ → ι → ℝ) (y : ℕ → ℝ) (t : ℕ) (w : ι → ℝ) :
    vawRegLoss lam x y t w =
      lam * (w ⬝ᵥ w) + ∑ s ∈ Finset.range t, (w ⬝ᵥ x s - y s) ^ 2 := by
  rfl

/-- At round `0`, the regularized loss is $\lambda (w \cdot w)$. -/
@[simp]
theorem vawRegLoss_zero (lam : ℝ) (x : ℕ → ι → ℝ) (y : ℕ → ℝ) (w : ι → ℝ) :
    vawRegLoss lam x y 0 w = lam * (w ⬝ᵥ w) := by
  simp [vawRegLoss]

/-- One-step update for the regularized cumulative loss. -/
theorem vawRegLoss_succ (lam : ℝ) (x : ℕ → ι → ℝ) (y : ℕ → ℝ) (t : ℕ) (w : ι → ℝ) :
    vawRegLoss lam x y (t + 1) w = vawRegLoss lam x y t w + (w ⬝ᵥ x t - y t) ^ 2 := by
  simp [vawRegLoss, Finset.sum_range_succ, add_assoc]

variable [DecidableEq ι]

/-- The online ridge-regression minimizer $w_t = V_t^{-1} r_t$ after observing rounds
$0, \dots, t - 1$. -/
noncomputable def vawRidgeMinimizer (lam : ℝ) (x : ℕ → ι → ℝ) (y : ℕ → ℝ) (t : ℕ) : ι → ℝ :=
  (vawDesignMatrix lam x t)⁻¹ *ᵥ vawResponseVec x y t

/-- Definitional unfolding of `vawRidgeMinimizer`. -/
theorem vawRidgeMinimizer_def (lam : ℝ) (x : ℕ → ι → ℝ) (y : ℕ → ℝ) (t : ℕ) :
    vawRidgeMinimizer lam x y t = (vawDesignMatrix lam x t)⁻¹ *ᵥ vawResponseVec x y t := by
  rfl

/-- At round `0`, the ridge minimizer is the zero vector. -/
@[simp]
theorem vawRidgeMinimizer_zero (lam : ℝ) (x : ℕ → ι → ℝ) (y : ℕ → ℝ) :
    vawRidgeMinimizer lam x y 0 = 0 := by
  simp [vawRidgeMinimizer]

private lemma dotProduct_vawDesignMatrix_mulVec (lam : ℝ) (x : ℕ → ι → ℝ) (t : ℕ) (w : ι → ℝ) :
    w ⬝ᵥ (vawDesignMatrix lam x t *ᵥ w) =
      lam * (w ⬝ᵥ w) + ∑ s ∈ Finset.range t, (w ⬝ᵥ x s) ^ 2 := by
  rw [vawDesignMatrix_def, Matrix.add_mulVec, dotProduct_add, smul_mulVec_real,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1
  have hsum : (∑ s ∈ Finset.range t, Matrix.vecMulVec (x s) (x s)) *ᵥ w =
      ∑ s ∈ Finset.range t, (x s ⬝ᵥ w) • x s := by
    rw [Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun s _ ↦ vecMulVec_mulVec_real (x s) (x s) w
  rw [hsum, dotProduct_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, sq]

private lemma vawRegLoss_quadratic_form (lam : ℝ) (x : ℕ → ι → ℝ) (y : ℕ → ℝ) (t : ℕ)
    (w : ι → ℝ) :
    vawRegLoss lam x y t w =
      w ⬝ᵥ (vawDesignMatrix lam x t *ᵥ w) - 2 * (w ⬝ᵥ vawResponseVec x y t) +
        ∑ s ∈ Finset.range t, (y s) ^ 2 := by
  rw [vawRegLoss_def, dotProduct_vawDesignMatrix_mulVec, vawResponseVec_def, dotProduct_sum]
  have hsub : ∑ s ∈ Finset.range t, (w ⬝ᵥ x s - y s) ^ 2 =
      ∑ s ∈ Finset.range t, (w ⬝ᵥ x s) ^ 2 -
        2 * ∑ s ∈ Finset.range t, w ⬝ᵥ (y s • x s) + ∑ s ∈ Finset.range t, (y s) ^ 2 := by
    have hexp : ∀ s, (w ⬝ᵥ x s - y s) ^ 2 =
        (w ⬝ᵥ x s) ^ 2 - 2 * (w ⬝ᵥ (y s • x s)) + (y s) ^ 2 := fun s ↦ by
      rw [dotProduct_smul, smul_eq_mul]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  linarith

/-- Closed form of the minimum regularized loss:
$L_t(w_t) = \sum_{s < t} y_s^2 - r_t^\top V_t^{-1} r_t$. -/
theorem vawRegLoss_ridgeMinimizer_eq {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ι → ℝ) (y : ℕ → ℝ)
    (t : ℕ) :
    vawRegLoss lam x y t (vawRidgeMinimizer lam x y t) =
      ∑ s ∈ Finset.range t, (y s) ^ 2 -
        vawResponseVec x y t ⬝ᵥ ((vawDesignMatrix lam x t)⁻¹ *ᵥ vawResponseVec x y t) := by
  set V := vawDesignMatrix lam x t
  set r := vawResponseVec x y t
  have hV : V.PosDef := vawDesignMatrix_posDef hlam x t
  have hVr : V *ᵥ (V⁻¹ *ᵥ r) = r := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv V ((Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit), Matrix.one_mulVec]
  rw [vawRegLoss_quadratic_form, vawRidgeMinimizer_def, hVr, dotProduct_comm (V⁻¹ *ᵥ r) r]
  ring

/-- Global optimality of the ridge minimizer $w_t$: $L_t(w_t) \le L_t(w)$ for every $w$. -/
theorem vawRegLoss_ridgeMinimizer_le {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ι → ℝ) (y : ℕ → ℝ)
    (t : ℕ) (w : ι → ℝ) :
    vawRegLoss lam x y t (vawRidgeMinimizer lam x y t) ≤ vawRegLoss lam x y t w := by
  set V := vawDesignMatrix lam x t
  set r := vawResponseVec x y t
  set wt := vawRidgeMinimizer lam x y t
  have hV : V.PosDef := vawDesignMatrix_posDef hlam x t
  have hVwt : V *ᵥ wt = r := by
    change V *ᵥ (V⁻¹ *ᵥ r) = r
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv V ((Matrix.isUnit_iff_isUnit_det V).mp hV.isUnit), Matrix.one_mulVec]
  have hsymm : Vᵀ = V := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hV.isHermitian.eq
  have hcross : wt ⬝ᵥ (V *ᵥ w) = w ⬝ᵥ r := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, hVwt, dotProduct_comm]
  have hquad : 0 ≤ (w - wt) ⬝ᵥ (V *ᵥ (w - wt)) := by
    simpa only [star_trivial] using hV.posSemidef.dotProduct_mulVec_nonneg (w - wt)
  have hdiff : vawRegLoss lam x y t w - vawRegLoss lam x y t wt =
      (w - wt) ⬝ᵥ (V *ᵥ (w - wt)) := by
    rw [vawRegLoss_quadratic_form, vawRegLoss_ridgeMinimizer_eq hlam x y t, Matrix.mulVec_sub,
      sub_dotProduct, dotProduct_sub, dotProduct_sub, hVwt, hcross, dotProduct_comm wt r]
    change (w ⬝ᵥ (V *ᵥ w) - 2 * (w ⬝ᵥ r) + ∑ s ∈ Finset.range t, y s ^ 2) -
        (∑ s ∈ Finset.range t, y s ^ 2 - r ⬝ᵥ wt) =
      w ⬝ᵥ (V *ᵥ w) - w ⬝ᵥ r - (w ⬝ᵥ r - r ⬝ᵥ wt)
    ring
  linarith

/-- Exact one-step increment of the optimal ridge loss:
$L_{t+1}(w_{t+1}) - L_t(w_t) = \frac{(w_t \cdot x_t - y_t)^2}{1 + x_t^\top V_t^{-1} x_t}$. -/
theorem vawRegLoss_ridgeMinimizer_succ_sub {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ι → ℝ)
    (y : ℕ → ℝ) (t : ℕ) :
    vawRegLoss lam x y (t + 1) (vawRidgeMinimizer lam x y (t + 1)) -
        vawRegLoss lam x y t (vawRidgeMinimizer lam x y t) =
      (vawRidgeMinimizer lam x y t ⬝ᵥ x t - y t) ^ 2 /
        (1 + x t ⬝ᵥ ((vawDesignMatrix lam x t)⁻¹ *ᵥ x t)) := by
  set V := vawDesignMatrix lam x t
  set V1 := vawDesignMatrix lam x (t + 1)
  set r := vawResponseVec x y t
  have hV : V.PosDef := vawDesignMatrix_posDef hlam x t
  have hV1 : V1.PosDef := vawDesignMatrix_posDef hlam x (t + 1)
  set u := x t ⬝ᵥ (V⁻¹ *ᵥ x t)
  set α := vawRidgeMinimizer lam x y t ⬝ᵥ x t
  have hu : 0 ≤ u := dotProduct_inv_mulVec_nonneg hV (x t)
  have h1u : 1 + u ≠ 0 := by linarith
  have hα_eq : r ⬝ᵥ (V⁻¹ *ᵥ x t) = α := by
    rw [dotProduct_inv_mulVec_comm hV, dotProduct_comm (x t) (V⁻¹ *ᵥ r)]; rfl
  have hα_eq' : (x t ᵥ* V⁻¹) ⬝ᵥ r = α := by
    rw [vecMul_inv_eq_inv_mulVec hV, dotProduct_comm, hα_eq]
  have hV1_inv : V1⁻¹ = V⁻¹ - (1 + u)⁻¹ • Matrix.vecMulVec (V⁻¹ *ᵥ x t) (x t ᵥ* V⁻¹) := by
    simpa only [V1, V, vawDesignMatrix_succ, star_trivial] using
      hV.inv_add_vecMulVec_self_star (x t)
  have hrV1r : r ⬝ᵥ (V1⁻¹ *ᵥ r) = r ⬝ᵥ (V⁻¹ *ᵥ r) - α ^ 2 / (1 + u) := by
    rw [hV1_inv, Matrix.sub_mulVec, smul_mulVec_real, vecMulVec_mulVec_real,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hα_eq, hα_eq']
    field_simp [h1u]
  have hrV1x : r ⬝ᵥ (V1⁻¹ *ᵥ x t) = α / (1 + u) := by
    rw [vawDesignMatrix_inv_mulVec_self hlam x t, dotProduct_smul, smul_eq_mul, hα_eq,
      div_eq_inv_mul]
  have hxV1r : x t ⬝ᵥ (V1⁻¹ *ᵥ r) = α / (1 + u) := by
    rw [dotProduct_inv_mulVec_comm hV1, hrV1x]
  have hq_succ : x t ⬝ᵥ (V1⁻¹ *ᵥ x t) = u / (1 + u) :=
    vawQuadraticForm_succ_eq_div hlam x t
  have hquad_succ : vawResponseVec x y (t + 1) ⬝ᵥ (V1⁻¹ *ᵥ vawResponseVec x y (t + 1)) =
      r ⬝ᵥ (V⁻¹ *ᵥ r) - α ^ 2 / (1 + u) + 2 * y t * α / (1 + u) + (y t) ^ 2 * u / (1 + u) := by
    rw [vawResponseVec_succ, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
      dotProduct_add, dotProduct_add, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      hrV1r, hrV1x, hxV1r, hq_succ]
    ring
  rw [vawRegLoss_ridgeMinimizer_eq hlam x y (t + 1), vawRegLoss_ridgeMinimizer_eq hlam x y t,
    Finset.sum_range_succ]
  change (∑ s ∈ Finset.range t, (y s) ^ 2 + (y t) ^ 2 -
      vawResponseVec x y (t + 1) ⬝ᵥ (V1⁻¹ *ᵥ vawResponseVec x y (t + 1))) -
      (∑ s ∈ Finset.range t, (y s) ^ 2 - r ⬝ᵥ (V⁻¹ *ᵥ r)) = (α - y t) ^ 2 / (1 + u)
  rw [hquad_succ]; field_simp [h1u]; ring

/-- Shrinkage representation of the VAW prediction:
$\hat{y}_t = \frac{w_t \cdot x_t}{1 + x_t^\top V_t^{-1} x_t}$. -/
theorem vawPredict_eq_ridgeMinimizer_div {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ι → ℝ) (y : ℕ → ℝ)
    (t : ℕ) :
    vawPredict lam x y t =
      (vawRidgeMinimizer lam x y t ⬝ᵥ x t) /
        (1 + x t ⬝ᵥ ((vawDesignMatrix lam x t)⁻¹ *ᵥ x t)) := by
  have hV : (vawDesignMatrix lam x t).PosDef := vawDesignMatrix_posDef hlam x t
  have hV1 : (vawDesignMatrix lam x (t + 1)).PosDef := vawDesignMatrix_posDef hlam x (t + 1)
  rw [vawPredict_def, dotProduct_inv_mulVec_comm hV1, vawDesignMatrix_inv_mulVec_self hlam x t,
    dotProduct_smul, smul_eq_mul, dotProduct_inv_mulVec_comm hV (vawResponseVec x y t) (x t),
    dotProduct_comm (x t) ((vawDesignMatrix lam x t)⁻¹ *ᵥ vawResponseVec x y t),
    ← vawRidgeMinimizer_def, div_eq_inv_mul]

/-- Exact one-step VAW regret bound:
$(\hat{y}_t - y_t)^2 - (L_{t+1}(w_{t+1}) - L_t(w_t)) \le (x_t^\top V_{t+1}^{-1} x_t) y_t^2$. -/
theorem vaw_step_regret_le {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ι → ℝ) (y : ℕ → ℝ) (t : ℕ) :
    (vawPredict lam x y t - y t) ^ 2 -
        (vawRegLoss lam x y (t + 1) (vawRidgeMinimizer lam x y (t + 1)) -
          vawRegLoss lam x y t (vawRidgeMinimizer lam x y t)) ≤
      (x t ⬝ᵥ ((vawDesignMatrix lam x (t + 1))⁻¹ *ᵥ x t)) * (y t) ^ 2 := by
  rw [vawPredict_eq_ridgeMinimizer_div hlam x y t, vawRegLoss_ridgeMinimizer_succ_sub hlam x y t,
    vawQuadraticForm_succ_eq_div hlam x t]
  set u := x t ⬝ᵥ ((vawDesignMatrix lam x t)⁻¹ *ᵥ x t)
  set α := vawRidgeMinimizer lam x y t ⬝ᵥ x t
  have hu : 0 ≤ u := dotProduct_inv_mulVec_nonneg (vawDesignMatrix_posDef hlam x t) (x t)
  have h1u : 1 + u ≠ 0 := by linarith
  have hident : (α / (1 + u) - y t) ^ 2 - (α - y t) ^ 2 / (1 + u) =
      u / (1 + u) * (y t) ^ 2 - u * α ^ 2 / (1 + u) ^ 2 := by
    field_simp [h1u]; ring
  rw [hident]
  linarith [show (0 : ℝ) ≤ u * α ^ 2 / (1 + u) ^ 2 by positivity]

/-- Unbounded-target cumulative VAW regret inequality in terms of the weighted elliptical
potential $\sum_{t < T} (x_t^\top V_{t+1}^{-1} x_t) y_t^2$. -/
theorem vaw_sq_regret_le_sum_quadraticForm {lam : ℝ} (hlam : 0 < lam) (x : ℕ → ι → ℝ) (y : ℕ → ℝ)
    (T : ℕ) (w : ι → ℝ) :
    ∑ t ∈ Finset.range T, (vawPredict lam x y t - y t) ^ 2 -
        ∑ t ∈ Finset.range T, (w ⬝ᵥ x t - y t) ^ 2 ≤
      lam * (w ⬝ᵥ w) +
        ∑ t ∈ Finset.range T,
          (x t ⬝ᵥ ((vawDesignMatrix lam x (t + 1))⁻¹ *ᵥ x t)) * (y t) ^ 2 := by
  have htele := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ vaw_step_regret_le hlam x y t
  rw [Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun t ↦ vawRegLoss lam x y t (vawRidgeMinimizer lam x y t)) T] at htele
  have h0 : vawRegLoss lam x y 0 (vawRidgeMinimizer lam x y 0) = 0 := by simp
  have hopt : vawRegLoss lam x y T (vawRidgeMinimizer lam x y T) ≤
      lam * (w ⬝ᵥ w) + ∑ s ∈ Finset.range T, (w ⬝ᵥ x s - y s) ^ 2 :=
    vawRegLoss_ridgeMinimizer_le hlam x y T w
  linarith

/-- **Vovk–Azoury–Warmuth deterministic squared-loss regret theorem**: for any feature sequence
with $\|x_t\|_2^2 \le L^2$, target sequence with $|y_t| \le Y$, and comparator $w$,
$$\sum_{t<T} (\hat{y}_t - y_t)^2 - \sum_{t<T} (w \cdot x_t - y_t)^2
  \le \lambda \|w\|_2^2 + Y^2 d \log\!\left(1 + \frac{T L^2}{d \lambda}\right).$$ -/
theorem vaw_sq_regret_le [Nonempty ι] {lam L Y : ℝ} (hlam : 0 < lam)
    {x : ℕ → ι → ℝ} {y : ℕ → ℝ} {T : ℕ}
    (hx : ∀ t < T, ∑ i, (x t i) ^ 2 ≤ L ^ 2) (hy : ∀ t < T, |y t| ≤ Y) (w : ι → ℝ) :
    ∑ t ∈ Finset.range T, (vawPredict lam x y t - y t) ^ 2 -
        ∑ t ∈ Finset.range T, (w ⬝ᵥ x t - y t) ^ 2 ≤
      lam * (w ⬝ᵥ w) +
        Y ^ 2 * (Fintype.card ι : ℝ) *
          Real.log (1 + (T : ℝ) * L ^ 2 / ((Fintype.card ι : ℝ) * lam)) := by
  have h1 := vaw_sq_regret_le_sum_quadraticForm hlam x y T w
  have h2 : ∑ t ∈ Finset.range T,
        (x t ⬝ᵥ ((vawDesignMatrix lam x (t + 1))⁻¹ *ᵥ x t)) * (y t) ^ 2 ≤
      Y ^ 2 * ∑ t ∈ Finset.range T, x t ⬝ᵥ ((vawDesignMatrix lam x (t + 1))⁻¹ *ᵥ x t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hy2 : (y t) ^ 2 ≤ Y ^ 2 := by nlinarith [abs_le.mp (hy t (Finset.mem_range.mp ht))]
    rw [mul_comm (Y ^ 2)]
    exact mul_le_mul_of_nonneg_left hy2 (vawQuadraticForm_succ_nonneg hlam x t)
  have h4 := mul_le_mul_of_nonneg_left (sum_vawQuadraticForm_le_card_mul_log hlam hx)
    (sq_nonneg Y)
  linarith

/-- **Clipped Vovk–Azoury–Warmuth deterministic squared-loss regret theorem**: the clipped
forecaster $\tilde{y}_t \in [-Y, Y]$ satisfies the same logarithmic regret bound whenever
$|y_t| \le Y$. -/
theorem vaw_clipped_sq_regret_le [Nonempty ι] {lam L Y : ℝ} (hlam : 0 < lam)
    {x : ℕ → ι → ℝ} {y : ℕ → ℝ} {T : ℕ}
    (hx : ∀ t < T, ∑ i, (x t i) ^ 2 ≤ L ^ 2) (hy : ∀ t < T, |y t| ≤ Y) (w : ι → ℝ) :
    ∑ t ∈ Finset.range T, (vawClippedPredict lam Y x y t - y t) ^ 2 -
        ∑ t ∈ Finset.range T, (w ⬝ᵥ x t - y t) ^ 2 ≤
      lam * (w ⬝ᵥ w) +
        Y ^ 2 * (Fintype.card ι : ℝ) *
          Real.log (1 + (T : ℝ) * L ^ 2 / ((Fintype.card ι : ℝ) * lam)) := by
  have hclip : ∑ t ∈ Finset.range T, (vawClippedPredict lam Y x y t - y t) ^ 2 ≤
      ∑ t ∈ Finset.range T, (vawPredict lam x y t - y t) ^ 2 :=
    Finset.sum_le_sum fun t ht ↦
      sq_vawClippedPredict_sub_le lam Y x y t (abs_le.mp (hy t (Finset.mem_range.mp ht)))
  linarith [vaw_sq_regret_le hlam hx hy w]

end DeterministicRegret

/-! ### 4. High-Probability Online Squared-Error Bound via Freedman's Inequality -/

section ProbabilisticError

private lemma stronglyMeasurable_finset_sum_fun {Ω κ : Type*} {m : MeasurableSpace Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) := by
  have h : (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i := by ext ω; simp
  rw [h]
  exact Finset.stronglyMeasurable_sum s hf

private lemma integrable_of_ae_abs_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : StronglyMeasurable[m] f) (C : ℝ)
    (hC : ∀ᵐ ω ∂P, |f ω| ≤ C) : Integrable f P :=
  (MemLp.of_bound hf.aestronglyMeasurable C
    (by filter_upwards [hC] with ω hω; simpa [Real.norm_eq_abs] using hω)).integrable one_le_two

private lemma stronglyMeasurable_matrix_det {Ω ι : Type*} {m : MeasurableSpace Ω} [Fintype ι]
    [DecidableEq ι] {A : Ω → Matrix ι ι ℝ}
    (hA : ∀ i j, StronglyMeasurable[m] (fun ω ↦ A ω i j)) :
    StronglyMeasurable[m] (fun ω ↦ (A ω).det) := by
  have heq : (fun ω ↦ (A ω).det) =
      fun ω ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, A ω (σ i) i := by
    ext ω; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact stronglyMeasurable_finset_sum_fun Finset.univ fun σ _ ↦
    StronglyMeasurable.const_mul
      (Finset.stronglyMeasurable_fun_prod Finset.univ fun i _ ↦ hA (σ i) i) _

private lemma stronglyMeasurable_matrix_inv_entry {Ω ι : Type*} {m : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] {A : Ω → Matrix ι ι ℝ}
    (hA : ∀ i j, StronglyMeasurable[m] (fun ω ↦ A ω i j)) (i j : ι) :
    StronglyMeasurable[m] (fun ω ↦ (A ω)⁻¹ i j) := by
  have hdet : StronglyMeasurable[m] (fun ω ↦ (A ω).det⁻¹) :=
    (stronglyMeasurable_matrix_det hA).measurable.inv.stronglyMeasurable
  have hadj : StronglyMeasurable[m] (fun ω ↦ (A ω).adjugate i j) := by
    have heq : (fun ω ↦ (A ω).adjugate i j) =
        fun ω ↦ ((A ω).updateRow j (Pi.single i (1 : ℝ))).det := by
      ext ω; exact Matrix.adjugate_apply (A ω) i j
    rw [heq]
    refine stronglyMeasurable_matrix_det fun k l ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simpa [Matrix.updateRow_self] using stronglyMeasurable_const
    · simpa [Matrix.updateRow_ne hkj] using hA k l
  have hinv : (fun ω ↦ (A ω)⁻¹ i j) = fun ω ↦ (A ω).det⁻¹ * (A ω).adjugate i j := by
    ext ω; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [hinv]
  exact hdet.mul hadj

/-- Predictability of the unclipped VAW forecaster: if $x_s$ is $\mathcal{F}_s$-measurable for
$s \le t$ and $y_s$ is $\mathcal{F}_{s+1}$-measurable for $s < t$, then $\hat{y}_t$ is
$\mathcal{F}_t$-strongly measurable. -/
theorem stronglyMeasurable_vawPredict {Ω ι : Type*} {m : MeasurableSpace Ω} [Fintype ι]
    [DecidableEq ι] {ℱ : Filtration ℕ m} (lam : ℝ) {x : ℕ → Ω → ι → ℝ} {y : ℕ → Ω → ℝ} {t : ℕ}
    (hx : ∀ s ≤ t, StronglyMeasurable[ℱ s] (x s))
    (hy : ∀ s < t, StronglyMeasurable[ℱ (s + 1)] (y s)) :
    StronglyMeasurable[ℱ t] (fun ω ↦ vawPredict lam (fun s ↦ x s ω) (fun s ↦ y s ω) t) := by
  have hx_coord : ∀ s ≤ t, ∀ i, StronglyMeasurable[ℱ t] (fun ω ↦ x s ω i) := fun s hs i ↦
    ((continuous_apply i).comp_stronglyMeasurable (hx s hs)).mono (ℱ.mono hs)
  have hV_entry : ∀ i j,
      StronglyMeasurable[ℱ t] (fun ω ↦ vawDesignMatrix lam (fun s ↦ x s ω) (t + 1) i j) := by
    intro i j
    have heq : (fun ω ↦ vawDesignMatrix lam (fun s ↦ x s ω) (t + 1) i j) =
        fun ω ↦ (lam • (1 : Matrix ι ι ℝ)) i j +
          ∑ s ∈ Finset.range (t + 1), x s ω i * x s ω j := by
      ext ω; simp [vawDesignMatrix, Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [heq]
    refine stronglyMeasurable_const.add (stronglyMeasurable_finset_sum_fun _ fun s hs ↦ ?_)
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    exact (hx_coord s hst i).mul (hx_coord s hst j)
  have hr_entry : ∀ j,
      StronglyMeasurable[ℱ t] (fun ω ↦ vawResponseVec (fun s ↦ x s ω) (fun s ↦ y s ω) t j) := by
    intro j
    have heq : (fun ω ↦ vawResponseVec (fun s ↦ x s ω) (fun s ↦ y s ω) t j) =
        fun ω ↦ ∑ s ∈ Finset.range t, y s ω * x s ω j := by
      ext ω; simp [vawResponseVec, Finset.sum_apply]
    rw [heq]
    refine stronglyMeasurable_finset_sum_fun _ fun s hs ↦ ?_
    have hst : s < t := Finset.mem_range.mp hs
    exact ((hy s hst).mono (ℱ.mono hst)).mul (hx_coord s hst.le j)
  have heq : (fun ω ↦ vawPredict lam (fun s ↦ x s ω) (fun s ↦ y s ω) t) =
      fun ω ↦ ∑ i : ι, x t ω i *
        ∑ j : ι, (vawDesignMatrix lam (fun s ↦ x s ω) (t + 1))⁻¹ i j *
          vawResponseVec (fun s ↦ x s ω) (fun s ↦ y s ω) t j := by
    ext ω; simp [vawPredict, dotProduct, Matrix.mulVec]
  rw [heq]
  exact stronglyMeasurable_finset_sum_fun Finset.univ fun i _ ↦
    (hx_coord t le_rfl i).mul (stronglyMeasurable_finset_sum_fun Finset.univ fun j _ ↦
      (stronglyMeasurable_matrix_inv_entry hV_entry i j).mul (hr_entry j))

/-- Predictability of the clipped VAW forecaster. -/
theorem stronglyMeasurable_vawClippedPredict {Ω ι : Type*} {m : MeasurableSpace Ω} [Fintype ι]
    [DecidableEq ι] {ℱ : Filtration ℕ m} (lam Y : ℝ) {x : ℕ → Ω → ι → ℝ} {y : ℕ → Ω → ℝ} {t : ℕ}
    (hx : ∀ s ≤ t, StronglyMeasurable[ℱ s] (x s))
    (hy : ∀ s < t, StronglyMeasurable[ℱ (s + 1)] (y s)) :
    StronglyMeasurable[ℱ t]
      (fun ω ↦ vawClippedPredict lam Y (fun s ↦ x s ω) (fun s ↦ y s ω) t) :=
  (continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable
    (stronglyMeasurable_vawPredict lam hx hy)

/-- **High-probability online squared-error bound for the clipped VAW forecaster**:
on a probability space `(Ω, m, P)` with filtration `ℱ`, suppose `x_t` is `ℱ_t`-measurable with
`‖x_t‖₂² ≤ L²`, `y_t` is `ℱ_{t+1}`-measurable with `|y_t| ≤ Y`, and
`P[y_t | ℱ_t] =ᵐ wStar ⬝ᵥ x_t` for `t < T`. Then for every `δ > 0`, with probability at least
`1 - δ`,
$$\sum_{t < T} (\tilde{y}_t - w_\star \cdot x_t)^2
  \le 2\Bigl(\lambda \|w_\star\|_2^2 + Y^2 d \log\!\Bigl(1 + \frac{T L^2}{d \lambda}\Bigr)\Bigr)
      + \frac{40}{3} Y^2 \log(1 / \delta).$$ -/
theorem vaw_clipped_sq_error_prob_le {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {lam L Y δ : ℝ} (hlam : 0 < lam) (hY : 0 < Y) (hδ : 0 < δ)
    {T : ℕ} {x : ℕ → Ω → ι → ℝ} {y : ℕ → Ω → ℝ} {wStar : ι → ℝ}
    (hx_meas : ∀ t < T, StronglyMeasurable[ℱ t] (x t))
    (hy_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (y t))
    (hx_bdd : ∀ t < T, ∀ ω, ∑ i, (x t ω i) ^ 2 ≤ L ^ 2)
    (hy_bdd : ∀ t < T, ∀ ω, |y t ω| ≤ Y)
    (hmean : ∀ t < T, P[y t | ℱ t] =ᵐ[P] fun ω ↦ wStar ⬝ᵥ x t ω) :
    1 - δ ≤ P.real {ω | ∑ t ∈ Finset.range T,
        (vawClippedPredict lam Y (fun s ↦ x s ω) (fun s ↦ y s ω) t - wStar ⬝ᵥ x t ω) ^ 2 ≤
      2 * (lam * (wStar ⬝ᵥ wStar) + Y ^ 2 * (Fintype.card ι : ℝ) *
          Real.log (1 + (T : ℝ) * L ^ 2 / ((Fintype.card ι : ℝ) * lam))) +
        (40 / 3 : ℝ) * Y ^ 2 * Real.log (1 / δ)} := by
  let yhat : ℕ → Ω → ℝ := fun t ω ↦
    vawClippedPredict lam Y (fun s ↦ x s ω) (fun s ↦ y s ω) t
  let mu : ℕ → Ω → ℝ := fun t ω ↦ wStar ⬝ᵥ x t ω
  let D : ℕ → Ω → ℝ := fun k ω ↦
    if k < T then 2 * (yhat k ω - mu k ω) * (y k ω - mu k ω) else 0
  let M : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, D k ω
  have hyhat_meas : ∀ t < T, StronglyMeasurable[ℱ t] (yhat t) := fun t ht ↦
    stronglyMeasurable_vawClippedPredict lam Y
      (fun s hs ↦ hx_meas s (lt_of_le_of_lt hs ht))
      (fun s hs ↦ hy_meas s (lt_trans hs ht))
  have hmu_meas : ∀ t < T, StronglyMeasurable[ℱ t] (mu t) := fun t ht ↦ by
    have heq : mu t = fun ω ↦ ∑ i : ι, wStar i * x t ω i := by ext ω; simp [mu, dotProduct]
    rw [heq]
    exact stronglyMeasurable_finset_sum_fun Finset.univ fun i _ ↦
      StronglyMeasurable.const_mul ((continuous_apply i).comp_stronglyMeasurable (hx_meas t ht)) _
  have hy_int : ∀ t < T, Integrable (y t) P := fun t ht ↦
    integrable_of_ae_abs_le ((hy_meas t ht).mono (ℱ.le (t + 1))) Y
      (Filter.Eventually.of_forall (hy_bdd t ht))
  have hmu_ae_bdd : ∀ t < T, ∀ᵐ ω ∂P, |mu t ω| ≤ Y := by
    intro t ht
    have hlo : P[fun _ : Ω ↦ -Y | ℱ t] ≤ᵐ[P] P[y t | ℱ t] :=
      condExp_mono (integrable_const (-Y)) (hy_int t ht)
        (Filter.Eventually.of_forall fun ω ↦ (abs_le.mp (hy_bdd t ht ω)).1)
    have hhi : P[y t | ℱ t] ≤ᵐ[P] P[fun _ : Ω ↦ Y | ℱ t] :=
      condExp_mono (hy_int t ht) (integrable_const Y)
        (Filter.Eventually.of_forall fun ω ↦ (abs_le.mp (hy_bdd t ht ω)).2)
    rw [condExp_const (ℱ.le t)] at hlo hhi
    filter_upwards [hlo, hhi, hmean t ht] with ω h1 h2 h3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hD_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (D k) := by
    intro k
    by_cases hk : k < T
    · have hEq : D k = fun ω ↦ 2 * (yhat k ω - mu k ω) * (y k ω - mu k ω) := by
        ext ω; simp [D, hk]
      rw [hEq]
      have h1 := (hyhat_meas k hk).mono (ℱ.mono (Nat.le_succ k))
      have h2 := (hmu_meas k hk).mono (ℱ.mono (Nat.le_succ k))
      exact (StronglyMeasurable.const_mul (h1.sub h2) 2).mul ((hy_meas k hk).sub h2)
    · have hEq : D k = 0 := by ext ω; simp [D, hk]
      rw [hEq]; exact stronglyMeasurable_const
  have hD_bdd : ∀ k, ∀ᵐ ω ∂P, |D k ω| ≤ 8 * Y ^ 2 := by
    intro k
    by_cases hk : k < T
    · filter_upwards [hmu_ae_bdd k hk] with ω hmu
      have h1 : |yhat k ω - mu k ω| ≤ 2 * Y := by
        linarith [abs_sub (yhat k ω) (mu k ω), abs_vawClippedPredict_le (lam := lam) hY.le
          (fun s ↦ x s ω) (fun s ↦ y s ω) k]
      have h2 : |y k ω - mu k ω| ≤ 2 * Y := by
        linarith [abs_sub (y k ω) (mu k ω), hy_bdd k hk ω]
      simp only [D, hk, ↓reduceIte, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [mul_le_mul h1 h2 (abs_nonneg _) (by positivity)]
    · exact Filter.Eventually.of_forall fun ω ↦ by
        simp only [D, hk, ↓reduceIte, abs_zero]; positivity
  have hD_memLp : ∀ k, MemLp (D k) 2 P := fun k ↦
    MemLp.of_bound ((hD_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable (8 * Y ^ 2)
      (by filter_upwards [hD_bdd k] with ω hω; simpa [Real.norm_eq_abs] using hω)
  have hM_adapted : StronglyAdapted ℱ M := fun n ↦
    stronglyMeasurable_finset_sum_fun (Finset.range n) fun k hk ↦
      (hD_meas k).mono (ℱ.mono (Finset.mem_range.mp hk))
  have hM_L2 : ∀ n, MemLp (M n) 2 P := by
    intro n
    induction n with
    | zero => simp [M]
    | succ n ih =>
      have hEq : M (n + 1) = M n + D n := by ext ω; simp [M, Finset.sum_range_succ]
      rw [hEq]; exact ih.add (hD_memLp n)
  have hM_sub : ∀ k ω, M (k + 1) ω - M k ω = D k ω := fun k ω ↦ by
    simp [M, Finset.sum_range_succ]
  have hM_mart : Martingale M ℱ P := by
    refine martingale_of_condExp_sub_eq_zero_nat hM_adapted
      (fun n ↦ (hM_L2 n).integrable one_le_two) (fun k ↦ ?_)
    have hsub_eq : M (k + 1) - M k = D k := funext (hM_sub k)
    rw [hsub_eq]
    by_cases hk : k < T
    · let f : Ω → ℝ := fun ω ↦ 2 * (yhat k ω - mu k ω)
      have hf_meas : StronglyMeasurable[ℱ k] f :=
        StronglyMeasurable.const_mul ((hyhat_meas k hk).sub (hmu_meas k hk)) 2
      have hmu_int : Integrable (mu k) P :=
        integrable_of_ae_abs_le ((hmu_meas k hk).mono (ℱ.le k)) Y (hmu_ae_bdd k hk)
      have hfg_eq : D k = f * (y k - mu k) := by ext ω; simp [D, f, hk]
      rw [hfg_eq]
      have hpull := condExp_mul_of_stronglyMeasurable_left hf_meas
        (by simpa [hfg_eq] using (hD_memLp k).integrable one_le_two) ((hy_int k hk).sub hmu_int)
      have hsub_ce := condExp_sub (hy_int k hk) hmu_int (ℱ k)
      have hmu_ce := condExp_of_stronglyMeasurable (ℱ.le k) (hmu_meas k hk) hmu_int
      filter_upwards [hpull, hsub_ce, hmean k hk] with ω hp hs hm
      change P[f * (y k - mu k) | ℱ k] ω = 0
      rw [hp, Pi.mul_apply, hs, Pi.sub_apply, hmu_ce, hm, sub_self, mul_zero]
    · have hEq : D k = 0 := by ext ω; simp [D, hk]
      rw [hEq, condExp_zero]
  have hvar_step : ∀ k < T,
      P[fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
        fun ω ↦ 4 * Y ^ 2 * (yhat k ω - mu k ω) ^ 2 := by
    intro k hk
    let g : Ω → ℝ := fun ω ↦ 4 * (yhat k ω - mu k ω) ^ 2
    let h : Ω → ℝ := fun ω ↦ (y k ω - mu k ω) ^ 2
    have hg_meas : StronglyMeasurable[ℱ k] g :=
      StronglyMeasurable.const_mul (((hyhat_meas k hk).sub (hmu_meas k hk)).pow 2) 4
    have hh_int : Integrable h P :=
      integrable_of_ae_abs_le
        ((((hy_meas k hk).sub ((hmu_meas k hk).mono (ℱ.mono (Nat.le_succ k)))).pow 2).mono
          (ℱ.le (k + 1))) (4 * Y ^ 2) (by
        filter_upwards [hmu_ae_bdd k hk] with ω hmu
        have hsub : |y k ω - mu k ω| ≤ 2 * Y := by
          linarith [abs_sub (y k ω) (mu k ω), hy_bdd k hk ω]
        dsimp only [h]
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        calc |y k ω - mu k ω| ^ 2 ≤ (2 * Y) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsub 2
          _ = 4 * Y ^ 2 := by ring)
    have hgh_eq : (fun ω ↦ ‖M (k + 1) ω - M k ω‖ ^ 2) = g * h := by
      ext ω
      rw [hM_sub k ω, Real.norm_eq_abs, sq_abs]
      simp only [D, g, h, hk, ↓reduceIte, Pi.mul_apply]; ring
    have hgh_int : Integrable (g * h) P := by
      have hEq : g * h = fun ω ↦ (D k ω) ^ 2 := by
        rw [← hgh_eq]; ext ω; rw [hM_sub k ω, Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact integrable_of_ae_abs_le (((hD_meas k).pow 2).mono (ℱ.le (k + 1))) ((8 * Y ^ 2) ^ 2)
        (by
          filter_upwards [hD_bdd k] with ω hω
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
    let f1 : Ω → ℝ := fun ω ↦ (y k ω) ^ 2
    let f2 : Ω → ℝ := (fun ω ↦ -2 * mu k ω) * y k
    let f3 : Ω → ℝ := mu k ^ 2
    have hy2_int : Integrable f1 P :=
      integrable_of_ae_abs_le (((hy_meas k hk).pow 2).mono (ℱ.le (k + 1))) (Y ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [f1]
          rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith [abs_le.mp (hy_bdd k hk ω)])
    have hmu2_int : Integrable f3 P :=
      integrable_of_ae_abs_le (((hmu_meas k hk).pow 2).mono (ℱ.le k)) (Y ^ 2) (by
        filter_upwards [hmu_ae_bdd k hk] with ω hω
        dsimp only [f3, Pi.pow_apply]
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [abs_le.mp hω])
    have hcross_int : Integrable f2 P :=
      integrable_of_ae_abs_le
        ((((StronglyMeasurable.const_mul (hmu_meas k hk) (-2)).mono (ℱ.mono (Nat.le_succ k))).mul
          (hy_meas k hk)).mono (ℱ.le (k + 1))) (2 * Y ^ 2) (by
        filter_upwards [hmu_ae_bdd k hk] with ω hω
        change |(-2 * mu k ω) * y k ω| ≤ 2 * Y ^ 2
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [mul_le_mul hω (hy_bdd k hk ω) (abs_nonneg _) hY.le])
    have hh_split : h = (f1 + f2) + f3 := by
      ext ω; simp only [h, f1, f2, f3, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring
    have hce_h1 : P[h | ℱ k] =ᵐ[P] P[f1 + f2 | ℱ k] + P[f3 | ℱ k] := by
      rw [hh_split]; exact condExp_add (hy2_int.add hcross_int) hmu2_int (ℱ k)
    have hce_h2 := condExp_add hy2_int hcross_int (ℱ k)
    have hce_cross := condExp_mul_of_stronglyMeasurable_left
      (StronglyMeasurable.const_mul (hmu_meas k hk) (-2)) hcross_int (hy_int k hk)
    have hce_mu2 := condExp_of_stronglyMeasurable (ℱ.le k) ((hmu_meas k hk).pow 2) hmu2_int
    have hce_y2_le : P[f1 | ℱ k] ≤ᵐ[P] fun _ ↦ Y ^ 2 := by
      have hmono := condExp_mono (m := ℱ k) hy2_int (integrable_const (Y ^ 2))
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [f1]; nlinarith [abs_le.mp (hy_bdd k hk ω)])
      rwa [condExp_const (ℱ.le k) (Y ^ 2)] at hmono
    have hpull := condExp_mul_of_stronglyMeasurable_left hg_meas hgh_int hh_int
    rw [hgh_eq]
    filter_upwards [hpull, hce_h1, hce_h2, hce_cross, hmean k hk, hce_y2_le] with
      ω hp h1 h2 hc hm hy2
    rw [hp, Pi.mul_apply]
    have hh_le : P[h | ℱ k] ω ≤ Y ^ 2 := by
      have hval : P[h | ℱ k] ω = P[f1 | ℱ k] ω - (mu k ω) ^ 2 := by
        rw [h1, Pi.add_apply, h2, Pi.add_apply, hc, Pi.mul_apply, hm, hce_mu2]
        dsimp only [f3, Pi.pow_apply, mu]; ring
      nlinarith [sq_nonneg (mu k ω)]
    calc g ω * P[h | ℱ k] ω ≤ g ω * Y ^ 2 :=
          mul_le_mul_of_nonneg_left hh_le (by dsimp only [g]; positivity)
      _ = 4 * Y ^ 2 * (yhat k ω - mu k ω) ^ 2 := by dsimp only [g]; ring
  have hV_ae_le : ∀ᵐ ω ∂P,
      predictableQuadVariation M ℱ P T ω ≤
        4 * Y ^ 2 * ∑ k ∈ Finset.range T, (yhat k ω - mu k ω) ^ 2 := by
    have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range T,
        P[fun ω' ↦ ‖M (k + 1) ω' - M k ω'‖ ^ 2 | ℱ k] ω ≤
          4 * Y ^ 2 * (yhat k ω - mu k ω) ^ 2 :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦
        hvar_step k (Finset.mem_range.mp hk)
    filter_upwards [hall] with ω hω
    rw [predictableQuadVariation_def, Finset.mul_sum]
    exact Finset.sum_le_sum hω
  let b : ℝ := 8 * Y ^ 2
  let θ : ℝ := 3 / (20 * Y ^ 2)
  have hb0 : 0 ≤ b := by dsimp only [b]; positivity
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθb : θ * b < 3 := by
    have hEq : θ * b = 6 / 5 := by dsimp only [θ, b]; field_simp [hY.ne']; ring
    linarith
  have hψ_eq : freedmanCumulant b θ * (4 * Y ^ 2) = θ / 2 := by
    rw [freedmanCumulant_def]; dsimp only [b, θ]; field_simp [hY.ne']; ring
  have hM0 : M 0 =ᵐ[P] 0 := Filter.Eventually.of_forall fun ω ↦ by simp [M]
  have hb_inc : ∀ k, ∀ᵐ ω ∂P, M (k + 1) ω - M k ω ≤ b := fun k ↦ by
    filter_upwards [hD_bdd k] with ω hω
    rw [hM_sub k ω]; exact (abs_le.mp hω).2
  have hZ_super := hM_mart.supermartingale.freedmanProcess hM0 hM_L2 hb0 hb_inc hθ_pos.le hθb
  have hZ_int_le := hM_mart.supermartingale.integral_freedmanProcess_le_one
    hM0 hM_L2 hb0 hb_inc hθ_pos.le hθb T
  let B : ℝ := lam * (wStar ⬝ᵥ wStar) + Y ^ 2 * (Fintype.card ι : ℝ) *
      Real.log (1 + (T : ℝ) * L ^ 2 / ((Fintype.card ι : ℝ) * lam))
  let C : ℝ := 2 * B + (40 / 3 : ℝ) * Y ^ 2 * Real.log (1 / δ)
  let A : Set Ω := {ω | ∑ t ∈ Finset.range T, (yhat t ω - mu t ω) ^ 2 ≤ C}
  have hA_meas : MeasurableSet A :=
    (stronglyMeasurable_finset_sum_fun (Finset.range T) fun t ht ↦
      (((hyhat_meas t (Finset.mem_range.mp ht)).sub
        (hmu_meas t (Finset.mem_range.mp ht))).pow 2).mono (ℱ.le t)).measurable measurableSet_Iic
  have hAc_ae : ∀ᵐ ω ∂P, ω ∈ Aᶜ →
      1 / δ ≤ MeasureTheory.freedmanProcess M ℱ P b θ T ω := by
    filter_upwards [hV_ae_le] with ω hVω hωA
    have hS_gt : C < ∑ t ∈ Finset.range T, (yhat t ω - mu t ω) ^ 2 := lt_of_not_ge hωA
    have hreg : ∑ t ∈ Finset.range T, (yhat t ω - y t ω) ^ 2 -
        ∑ t ∈ Finset.range T, (mu t ω - y t ω) ^ 2 ≤ B :=
      vaw_clipped_sq_regret_le hlam
        (fun t ht ↦ hx_bdd t ht ω) (fun t ht ↦ hy_bdd t ht ω) wStar
    have hdecomp : ∑ t ∈ Finset.range T, (yhat t ω - y t ω) ^ 2 -
        ∑ t ∈ Finset.range T, (mu t ω - y t ω) ^ 2 =
        ∑ t ∈ Finset.range T, (yhat t ω - mu t ω) ^ 2 - M T ω := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t ht ↦ by
        simp only [D, Finset.mem_range.mp ht, ↓reduceIte]; ring
    have hexp_ge : Real.log (1 / δ) ≤
        θ * M T ω - freedmanCumulant b θ * predictableQuadVariation M ℱ P T ω := by
      have h1 : freedmanCumulant b θ * predictableQuadVariation M ℱ P T ω ≤
          (θ / 2) * ∑ t ∈ Finset.range T, (yhat t ω - mu t ω) ^ 2 := by
        calc freedmanCumulant b θ * predictableQuadVariation M ℱ P T ω
            ≤ freedmanCumulant b θ *
                (4 * Y ^ 2 * ∑ t ∈ Finset.range T, (yhat t ω - mu t ω) ^ 2) :=
              mul_le_mul_of_nonneg_left hVω (freedmanCumulant_nonneg hθb)
          _ = (freedmanCumulant b θ * (4 * Y ^ 2)) *
                ∑ t ∈ Finset.range T, (yhat t ω - mu t ω) ^ 2 := by ring
          _ = (θ / 2) * ∑ t ∈ Finset.range T, (yhat t ω - mu t ω) ^ 2 := by rw [hψ_eq]
      have h2 := mul_le_mul_of_nonneg_left (show ∑ t ∈ Finset.range T,
        (yhat t ω - mu t ω) ^ 2 - B ≤ M T ω by linarith) hθ_pos.le
      have h3 : (θ / 2) * C - θ * B = Real.log (1 / δ) := by
        dsimp only [C, θ]; field_simp [hY.ne']; ring
      have h4 := mul_lt_mul_of_pos_left hS_gt (half_pos hθ_pos)
      linarith
    rw [freedmanProcess_def]
    calc 1 / δ = Real.exp (Real.log (1 / δ)) := (Real.exp_log (one_div_pos.mpr hδ)).symm
      _ ≤ Real.exp (θ * M T ω - freedmanCumulant b θ * predictableQuadVariation M ℱ P T ω) :=
          Real.exp_le_exp.mpr hexp_ge
  have hAc_le_Z : P.real Aᶜ ≤
      P.real {ω | 1 / δ ≤ MeasureTheory.freedmanProcess M ℱ P b θ T ω} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hAc_ae)
  have hmarkov : (1 / δ) * P.real {ω | 1 / δ ≤ MeasureTheory.freedmanProcess M ℱ P b θ T ω} ≤ 1 :=
    (mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall (freedmanProcess_nonneg M ℱ P b θ T))
      (hZ_super.integrable T) (1 / δ)).trans hZ_int_le
  have hZ_le_δ : P.real {ω | 1 / δ ≤ MeasureTheory.freedmanProcess M ℱ P b θ T ω} ≤ δ := by
    simpa [one_div_one_div] using (le_div_iff₀' (one_div_pos.mpr hδ)).mpr hmarkov
  linarith [probReal_compl_eq_one_sub (μ := P) hA_meas]

/-! #### `EuclideanSpace ℝ (Fin d)` convenience bridge -/

/-- The clipped VAW forecaster acting directly on features in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def vawClippedPredictEuclidean {d : ℕ} (lam Y : ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (y : ℕ → ℝ) (t : ℕ) : ℝ :=
  vawClippedPredict lam Y (fun s ↦ WithLp.ofLp (x s)) y t

/-- Definitional unfolding of `vawClippedPredictEuclidean`. -/
theorem vawClippedPredictEuclidean_def {d : ℕ} (lam Y : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (y : ℕ → ℝ) (t : ℕ) :
    vawClippedPredictEuclidean lam Y x y t =
      vawClippedPredict lam Y (fun s ↦ WithLp.ofLp (x s)) y t := by
  rfl

/-- For `0 ≤ Y`, `vawClippedPredictEuclidean` lies in `Set.Icc (-Y) Y`. -/
theorem vawClippedPredictEuclidean_mem_Icc {d : ℕ} {lam Y : ℝ} (hY : 0 ≤ Y)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (y : ℕ → ℝ) (t : ℕ) :
    vawClippedPredictEuclidean lam Y x y t ∈ Set.Icc (-Y) Y :=
  vawClippedPredict_mem_Icc hY _ y t

private lemma inner_eq_dotProduct_ofLp {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u v = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma norm_sq_eq_sum_sq_ofLp {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 = ∑ i : Fin d, (WithLp.ofLp u i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_eq_dotProduct_ofLp {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 2 = WithLp.ofLp u ⬝ᵥ WithLp.ofLp u := by
  rw [norm_sq_eq_sum_sq_ofLp, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ sq _

/-- Deterministic clipped VAW regret bound for features in `EuclideanSpace ℝ (Fin d)`. -/
theorem vaw_euclidean_clipped_sq_regret_le {d : ℕ} (hd : 0 < d) {lam L Y : ℝ} (hlam : 0 < lam)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {y : ℕ → ℝ} {T : ℕ}
    (hx : ∀ t < T, ‖x t‖ ≤ L) (hy : ∀ t < T, |y t| ≤ Y) (w : EuclideanSpace ℝ (Fin d)) :
    ∑ t ∈ Finset.range T, (vawClippedPredictEuclidean lam Y x y t - y t) ^ 2 -
        ∑ t ∈ Finset.range T, (inner ℝ w (x t) - y t) ^ 2 ≤
      lam * ‖w‖ ^ 2 +
        Y ^ 2 * (d : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := vaw_clipped_sq_regret_le (ι := Fin d) hlam
    (x := fun s ↦ WithLp.ofLp (x s)) (y := y)
    (fun t ht ↦ by
      rw [← norm_sq_eq_sum_sq_ofLp]
      exact pow_le_pow_left₀ (norm_nonneg _) (hx t ht) 2)
    hy (WithLp.ofLp w)
  simpa only [vawClippedPredictEuclidean_def, inner_eq_dotProduct_ofLp,
    norm_sq_eq_dotProduct_ofLp, Fintype.card_fin] using h

/-- High-probability online squared-error bound for the clipped VAW forecaster on
`EuclideanSpace ℝ (Fin d)`. -/
theorem vaw_euclidean_sq_error_prob_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {d : ℕ} (hd : 0 < d)
    {lam L Y δ : ℝ} (hlam : 0 < lam) (hY : 0 < Y) (hδ : 0 < δ)
    {T : ℕ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {y : ℕ → Ω → ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)}
    (hx_meas : ∀ t < T, StronglyMeasurable[ℱ t] (x t))
    (hy_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (y t))
    (hx_bdd : ∀ t < T, ∀ ω, ‖x t ω‖ ≤ L)
    (hy_bdd : ∀ t < T, ∀ ω, |y t ω| ≤ Y)
    (hmean : ∀ t < T, P[y t | ℱ t] =ᵐ[P] fun ω ↦ inner ℝ wStar (x t ω)) :
    1 - δ ≤ P.real {ω | ∑ t ∈ Finset.range T,
        (vawClippedPredictEuclidean lam Y (fun s ↦ x s ω) (fun s ↦ y s ω) t -
          inner ℝ wStar (x t ω)) ^ 2 ≤
      2 * (lam * ‖wStar‖ ^ 2 +
          Y ^ 2 * (d : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam))) +
        (40 / 3 : ℝ) * Y ^ 2 * Real.log (1 / δ)} := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hofLp_cont : Continuous (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) :=
    continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  have h := vaw_clipped_sq_error_prob_le (ι := Fin d) hlam hY hδ
    (x := fun s ω ↦ WithLp.ofLp (x s ω)) (y := y) (wStar := WithLp.ofLp wStar)
    (fun t ht ↦ hofLp_cont.comp_stronglyMeasurable (hx_meas t ht))
    hy_meas
    (fun t ht ω ↦ by
      rw [← norm_sq_eq_sum_sq_ofLp]
      exact pow_le_pow_left₀ (norm_nonneg _) (hx_bdd t ht ω) 2)
    hy_bdd
    (fun t ht ↦ by
      filter_upwards [hmean t ht] with ω hω
      simpa only [inner_eq_dotProduct_ofLp] using hω)
  simpa only [vawClippedPredictEuclidean_def, inner_eq_dotProduct_ofLp,
    norm_sq_eq_dotProduct_ofLp, Fintype.card_fin] using h

end ProbabilisticError

/-! ### 5. Intended-Domain Non-Degenerate Witness -/

section Witness

/-- Concrete non-degenerate `Fin 2` witness with non-orthogonal features `x 0 = ![1, 0]` and
`x 1 = ![1, 1]`, verifying positive-definiteness and off-diagonal structure of `V_2`, exact
non-trivial prediction `vawPredict = 1 / 5 ≠ 0`, and the logarithmic VAW regret bound. -/
theorem exists_nontrivial_vaw_fin2_witness :
    ∃ (x : ℕ → Fin 2 → ℝ) (y : ℕ → ℝ) (w : Fin 2 → ℝ),
      (vawDesignMatrix 1 x 2).PosDef ∧
      vawDesignMatrix 1 x 2 0 1 ≠ 0 ∧
      (vawDesignMatrix 1 x 2).det = 5 ∧
      vawPredict 1 x y 1 = 1 / 5 ∧
      vawPredict 1 x y 1 ≠ 0 ∧
      vawClippedPredict 1 1 x y 1 = 1 / 5 ∧
      ∑ t ∈ Finset.range 2, (vawPredict 1 x y t - y t) ^ 2 -
          ∑ t ∈ Finset.range 2, (w ⬝ᵥ x t - y t) ^ 2 ≤
        1 * (w ⬝ᵥ w) +
          (1 : ℝ) ^ 2 * (Fintype.card (Fin 2) : ℝ) *
            Real.log (1 + (2 : ℝ) * (2 : ℝ) ^ 2 / ((Fintype.card (Fin 2) : ℝ) * 1)) := by
  let x : ℕ → Fin 2 → ℝ := fun t ↦ match t with
    | 0 => ![1, 0]
    | 1 => ![1, 1]
    | _ => ![0, 0]
  let y : ℕ → ℝ := fun t ↦ if t < 2 then 1 else 0
  let w : Fin 2 → ℝ := ![1, 0]
  have hV2_pos : (vawDesignMatrix 1 x 2).PosDef := vawDesignMatrix_posDef (by norm_num) x 2
  have hV2_eq : vawDesignMatrix 1 x 2 = !![3, 1; 1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [vawDesignMatrix, x, Finset.sum_range_succ] <;> norm_num
  have hV2_01 : vawDesignMatrix 1 x 2 0 1 ≠ 0 := by rw [hV2_eq]; norm_num
  have hV2_det : (vawDesignMatrix 1 x 2).det = 5 := by
    rw [hV2_eq, Matrix.det_fin_two]; norm_num
  have hV2_inv : (vawDesignMatrix 1 x 2)⁻¹ = !![2 / 5, -1 / 5; -1 / 5, 3 / 5] := by
    have hmul : vawDesignMatrix 1 x 2 * !![(2 : ℝ) / 5, -1 / 5; -1 / 5, 3 / 5] = 1 := by
      rw [hV2_eq]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    exact Matrix.inv_eq_right_inv hmul
  have hpred1 : vawPredict 1 x y 1 = 1 / 5 := by
    rw [vawPredict_def, show (1 + 1 : ℕ) = 2 from rfl, hV2_inv]
    simp [vawResponseVec, x, y, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  have hclip1 : vawClippedPredict 1 1 x y 1 = 1 / 5 := by
    rw [vawClippedPredict_def, hpred1]; norm_num
  have hreg := vaw_sq_regret_le (ι := Fin 2) (lam := 1) (L := 2) (Y := 1) (T := 2)
    (by norm_num) (x := x) (y := y)
    (fun t ht ↦ by interval_cases t <;> simp [x, Fin.sum_univ_two]; norm_num)
    (fun t ht ↦ by interval_cases t <;> simp [y])
    w
  exact ⟨x, y, w, hV2_pos, hV2_01, hV2_det, hpred1, by linarith, hclip1, hreg⟩

end Witness

end ProbabilityTheory
