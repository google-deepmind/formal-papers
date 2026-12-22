module

public import PaperLib.MeasureTheory.OptimalTransport.GelbrichBall
public import PaperLib.Optimization.Control.TimeVaryingLQG
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Purified-Output LQG Cost Functional and Probabilistic $L^2$ Expectation Bridge

Reusable quadratic cost matrices and $L^2$ expectation identities for finite-horizon time-varying
linear-quadratic-Gaussian (LQG) control in the purified-output parameterization
(`Optimization.TimeVaryingLQG`), supporting distributionally robust minimax and Frank--Wolfe
solvers:

1. **Matrix symmetrization and purified-output cost functional**: `symPart`, block-diagonal and
   trajectory-sum cost matrices (`purifiedInitStateCostMat`, `purifiedProcessTrajectoryCostMat`,
   `purifiedMeasTrajectoryCostMat`, `purifiedProcessCostMat`, `purifiedMeasCostMat`), and the
   bilinear-trace cost `purifiedLinearCost`, together with symmetry, positive semidefiniteness,
   nonnegativity, and symmetrization invariance (`purifiedLinearCost_eq_symPart`).
2. **Probabilistic $L^2$ expectation bridge**: exact equality between `expectedQuadraticCost` (and
   `expectedQuadraticCostENNReal`) under `purifiedToOutputPolicy A B C K` and `purifiedLinearCost`
   for zero-mean, block-uncorrelated square-integrable disturbances (`TauCeti.covMatrix`), plus an
   independence-to-`crossCovMatrix` zeroing bridge and a concrete `Fin 1` non-vacuity witness.

## Main declarations

- `Optimization.symPart`, `Optimization.purifiedInitStateCostMat`,
  `Optimization.purifiedProcessTrajectoryCostMat`, `Optimization.purifiedMeasTrajectoryCostMat`,
  `Optimization.purifiedProcessCostMat`, `Optimization.purifiedMeasCostMat`,
  `Optimization.purifiedLinearCost`, `Optimization.purifiedLinearCost_nonneg`,
  `Optimization.purifiedLinearCost_eq_symPart`
- `Optimization.crossCovMatrix_eq_zero_of_indepFun`,
  `Optimization.integrable_quadraticTrajectoryCost_purifiedToOutputPolicy`,
  `Optimization.expectedQuadraticCost_purifiedToOutputPolicy_eq`,
  `Optimization.expectedQuadraticCostENNReal_purifiedToOutputPolicy_eq`,
  `Optimization.exists_purifiedLinearCost_fin_one_witness`

## References

* Alain Schöbi, Nicolas Lanzetti, Florian Dörfler, Raffaello D'Andrea, Antonio Terpin,
  *Distributionally Robust Linear Quadratic Gaussian Regulator with Stationary Distributions*,
  arXiv:2410.22826 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace Matrix.Norms.Elementwise MatrixOrder NNReal

namespace Optimization

/-! ### Section 1: Matrix symmetrization and purified-output cost matrices -/

section SymPartAndCostDefs

/-- Symmetric part `(1 / 2 : ℝ) • (M + Mᵀ)` of a real square matrix. -/
def symPart {ι : Type*} (M : Matrix ι ι ℝ) : Matrix ι ι ℝ := (1 / 2 : ℝ) • (M + Mᵀ)

/-- Definitional formula for `symPart`. -/
lemma symPart_def {ι : Type*} (M : Matrix ι ι ℝ) : symPart M = (1 / 2 : ℝ) • (M + Mᵀ) := by
  rw [symPart]

/-- Entry `(i, j)` of `symPart M`. -/
@[simp, grind =] lemma symPart_apply {ι : Type*} (M : Matrix ι ι ℝ) (i j : ι) :
    symPart M i j = (1 / 2 : ℝ) * (M i j + M j i) := by
  rw [symPart_def]; rfl

/-- `symPart M` is always symmetric (`(symPart M)ᵀ = symPart M`). -/
lemma isSymm_symPart {ι : Type*} (M : Matrix ι ι ℝ) : (symPart M).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, symPart_apply, add_comm]

/-- `symPart M` is Hermitian over `ℝ`. -/
lemma isHermitian_symPart {ι : Type*} (M : Matrix ι ι ℝ) : (symPart M).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_symPart M)

/-- A symmetric real matrix equals its symmetric part. -/
lemma symPart_eq_self_of_isSymm {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    symPart M = M := by
  ext i j
  have hij : M j i = M i j := congrFun (congrFun hM i) j
  simp only [symPart_apply, hij]
  ring

/-- `symPart` preserves matrix addition. -/
lemma symPart_add {ι : Type*} (M N : Matrix ι ι ℝ) :
    symPart (M + N) = symPart M + symPart N := by
  ext i j; simp only [symPart_apply, Matrix.add_apply]; ring

/-- `symPart` preserves matrix subtraction. -/
lemma symPart_sub {ι : Type*} (M N : Matrix ι ι ℝ) :
    symPart (M - N) = symPart M - symPart N := by
  ext i j; simp only [symPart_apply, Matrix.sub_apply]; ring

/-- `symPart` commutes with real scalar multiplication. -/
lemma symPart_smul {ι : Type*} (c : ℝ) (M : Matrix ι ι ℝ) :
    symPart (c • M) = c • symPart M := by
  ext i j; simp only [symPart_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Continuity of `symPart` on `Matrix ι ι ℝ`. -/
lemma continuous_symPart {ι : Type*} : Continuous (symPart : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  rw [show (symPart : Matrix ι ι ℝ → Matrix ι ι ℝ) = fun M ↦ (1 / 2 : ℝ) • (M + Mᵀ) from
    funext symPart_def]
  exact (continuous_id.add (continuous_id (X := Matrix ι ι ℝ)).matrix_transpose).const_smul
    (1 / 2 : ℝ)

/-- For any symmetric `A`, `(A * symPart M).trace = (A * M).trace`. -/
lemma trace_mul_symPart_right {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (M : Matrix ι ι ℝ) : (A * symPart M).trace = (A * M).trace := by
  have htr : (A * Mᵀ).trace = (A * M).trace := by
    calc (A * Mᵀ).trace = ((A * Mᵀ)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (M * A).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, hA]
      _ = (A * M).trace := Matrix.trace_mul_comm M A
  rw [symPart_def, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, htr,
    smul_eq_mul]
  ring

/-- Any matrix dominating `algebraMap ℝ (Matrix ι ι ℝ) μ` for `0 < μ` is positive definite. -/
lemma posDef_of_pos_algebraMap_le {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    {μ : ℝ} (hμ : 0 < μ) (hle : algebraMap ℝ (Matrix ι ι ℝ) μ ≤ M) : M.PosDef := by
  have hdiag : (algebraMap ℝ (Matrix ι ι ℝ) μ).PosDef := by
    rw [Matrix.algebraMap_eq_diagonal]; exact Matrix.PosDef.diagonal fun _ ↦ hμ
  simpa only [add_sub_cancel] using hdiag.add_posSemidef hle

private lemma dotProduct_algebraMap_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (x : ι → ℝ) : x ⬝ᵥ (algebraMap ℝ (Matrix ι ι ℝ) c *ᵥ x) = c * (x ⬝ᵥ x) := by
  simp only [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum,
    Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Around any positive definite matrix `M₀`, there is `μ > 0` such that `μ • 1 ≤ symPart M`
and `(symPart M).PosDef` throughout a neighborhood of `M₀` (including non-symmetric
perturbations). -/
lemma eventually_algebraMap_le_symPart_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₀ : Matrix ι ι ℝ} (hM₀ : M₀.PosDef) :
    ∃ μ > 0, ∀ᶠ M in 𝓝 M₀,
      algebraMap ℝ (Matrix ι ι ℝ) μ ≤ symPart M ∧ (symPart M).PosDef := by
  rcases isEmpty_or_nonempty ι with _ | hNe
  · refine ⟨1, zero_lt_one, Eventually.of_forall fun M ↦ ?_⟩
    have hle : algebraMap ℝ (Matrix ι ι ℝ) 1 ≤ symPart M := by
      rw [Matrix.le_iff, Subsingleton.elim (symPart M - algebraMap ℝ (Matrix ι ι ℝ) 1) 0]
      exact Matrix.PosSemidef.zero
    exact ⟨hle, posDef_of_pos_algebraMap_le zero_lt_one hle⟩
  · obtain ⟨μ₀, hμ₀, hle₀⟩ := posDef_exists_pos_algebraMap_le hM₀
    have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by positivity
    let δ : ℝ := μ₀ / (2 * (Fintype.card ι : ℝ))
    refine ⟨μ₀ / 2, by positivity, ?_⟩
    filter_upwards [Metric.ball_mem_nhds M₀ (show 0 < δ by positivity)] with M hM
    have hMn : ‖M - M₀‖ ≤ δ :=
      (by simpa [Metric.mem_ball, dist_eq_norm] using hM : ‖M - M₀‖ < δ).le
    have hsym := symPart_eq_self_of_isSymm hM₀.isHermitian.isSymm
    have hd : ∀ i j, |symPart M i j - M₀ i j| ≤ δ := fun i j ↦ by
      have h1 : |M i j - M₀ i j| ≤ δ := by
        simpa only [Matrix.sub_apply, Real.norm_eq_abs] using
          (Matrix.norm_apply_le_norm (M - M₀) (i := i) (j := j)).trans hMn
      have h2 : |M j i - M₀ j i| ≤ δ := by
        simpa only [Matrix.sub_apply, Real.norm_eq_abs] using
          (Matrix.norm_apply_le_norm (M - M₀) (i := j) (j := i)).trans hMn
      rw [← hsym, show symPart M i j - symPart M₀ i j =
        (1 / 2 : ℝ) * ((M i j - M₀ i j) + (M j i - M₀ j i)) by simp only [symPart_apply]; ring,
        abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans (by linarith)
    have hle : algebraMap ℝ (Matrix ι ι ℝ) (μ₀ / 2) ≤ symPart M := by
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨(isHermitian_symPart M).sub
        (by rw [Matrix.algebraMap_eq_diagonal]; exact Matrix.isHermitian_diagonal _), fun x ↦ ?_⟩
      have h0 : 0 ≤ x ⬝ᵥ ((M₀ - algebraMap ℝ (Matrix ι ι ℝ) μ₀) *ᵥ x) := by
        simpa only [star_trivial] using hle₀.dotProduct_mulVec_nonneg x
      have hdot : ∑ i : ι, x i ^ 2 = x ⬝ᵥ x := by simp only [dotProduct, sq]
      have hsum : ∑ i : ι, ∑ j : ι, (x i ^ 2 + x j ^ 2) / 2 =
          (Fintype.card ι : ℝ) * (x ⬝ᵥ x) := by
        simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.sum_div, hdot, ← Finset.mul_sum]
        ring
      have hbd : |x ⬝ᵥ ((symPart M - M₀) *ᵥ x)| ≤ (μ₀ / 2) * (x ⬝ᵥ x) := by
        calc |x ⬝ᵥ ((symPart M - M₀) *ᵥ x)|
            = |∑ i, ∑ j, x i * (symPart M i j - M₀ i j) * x j| := by
              simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum, mul_assoc]
          _ ≤ ∑ i, ∑ j, |x i * (symPart M i j - M₀ i j) * x j| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ i, ∑ j, δ * ((x i ^ 2 + x j ^ 2) / 2) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul, abs_mul]
                have hsq : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
                  nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
                have hm := mul_le_mul (hd i j) hsq (by positivity) (by positivity)
                linarith [show |x i| * |symPart M i j - M₀ i j| * |x j| =
                  |symPart M i j - M₀ i j| * (|x i| * |x j|) by ring]
          _ = (μ₀ / 2) * (x ⬝ᵥ x) := by
              simp_rw [← Finset.mul_sum]; rw [hsum]
              have hc : (Fintype.card ι : ℝ) ≠ 0 := hcard.ne'
              dsimp only [δ]; field_simp
      have halg : algebraMap ℝ (Matrix ι ι ℝ) μ₀ = algebraMap ℝ (Matrix ι ι ℝ) (μ₀ / 2) +
          algebraMap ℝ (Matrix ι ι ℝ) (μ₀ / 2) := by rw [← map_add, add_halves]
      have hm : symPart M - algebraMap ℝ (Matrix ι ι ℝ) (μ₀ / 2) =
          (M₀ - algebraMap ℝ (Matrix ι ι ℝ) μ₀) + (symPart M - M₀) +
            algebraMap ℝ (Matrix ι ι ℝ) (μ₀ / 2) := by rw [halg]; abel
      rw [star_trivial, hm, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
        dotProduct_algebraMap_mulVec]
      linarith [(abs_le.mp hbd).1]
    exact ⟨hle, posDef_of_pos_algebraMap_le (by positivity) hle⟩

variable {T : ℕ} {n m p : Type*}

/-- Initial-state quadratic cost matrix $P_x(K) \in \mathbb{R}^{n \times n}$. -/
def purifiedInitStateCostMat [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) : Matrix n n ℝ :=
  (K * batchObsMatrix C * batchStateMatrix A)ᵀ * batchInputCostMatrix R *
      (K * batchObsMatrix C * batchStateMatrix A) +
    (batchStateMatrix A)ᵀ * (batchInputMatrix A B * K * batchObsMatrix C + 1)ᵀ *
      batchStateCostMatrix P Q * (batchInputMatrix A B * K * batchObsMatrix C + 1) *
      batchStateMatrix A

/-- Definitional formula for `purifiedInitStateCostMat`. -/
lemma purifiedInitStateCostMat_def [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) :
    purifiedInitStateCostMat P Q R A B C K =
      (K * batchObsMatrix C * batchStateMatrix A)ᵀ * batchInputCostMatrix R *
          (K * batchObsMatrix C * batchStateMatrix A) +
        (batchStateMatrix A)ᵀ * (batchInputMatrix A B * K * batchObsMatrix C + 1)ᵀ *
          batchStateCostMatrix P Q * (batchInputMatrix A B * K * batchObsMatrix C + 1) *
          batchStateMatrix A := by
  rw [purifiedInitStateCostMat]

/-- Process-noise trajectory quadratic cost matrix $P_V(K) \in \mathbb{R}^{Tn \times Tn}$. -/
def purifiedProcessTrajectoryCostMat [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) : Matrix (Fin T × n) (Fin T × n) ℝ :=
  (K * batchObsMatrix C * batchProcessMatrix A)ᵀ * batchInputCostMatrix R *
      (K * batchObsMatrix C * batchProcessMatrix A) +
    (batchProcessMatrix A)ᵀ * (batchInputMatrix A B * K * batchObsMatrix C + 1)ᵀ *
      batchStateCostMatrix P Q * (batchInputMatrix A B * K * batchObsMatrix C + 1) *
      batchProcessMatrix A

/-- Definitional formula for `purifiedProcessTrajectoryCostMat`. -/
lemma purifiedProcessTrajectoryCostMat_def [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) :
    purifiedProcessTrajectoryCostMat P Q R A B C K =
      (K * batchObsMatrix C * batchProcessMatrix A)ᵀ * batchInputCostMatrix R *
          (K * batchObsMatrix C * batchProcessMatrix A) +
        (batchProcessMatrix A)ᵀ * (batchInputMatrix A B * K * batchObsMatrix C + 1)ᵀ *
          batchStateCostMatrix P Q * (batchInputMatrix A B * K * batchObsMatrix C + 1) *
          batchProcessMatrix A := by
  rw [purifiedProcessTrajectoryCostMat]

/-- Measurement-noise trajectory quadratic cost matrix $P_W(K) \in \mathbb{R}^{Tp \times Tp}$. -/
def purifiedMeasTrajectoryCostMat [Fintype n] [Fintype m] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) : Matrix (Fin T × p) (Fin T × p) ℝ :=
  Kᵀ * batchInputCostMatrix R * K +
    (batchInputMatrix A B * K)ᵀ * batchStateCostMatrix P Q * (batchInputMatrix A B * K)

/-- Definitional formula for `purifiedMeasTrajectoryCostMat`. -/
lemma purifiedMeasTrajectoryCostMat_def [Fintype n] [Fintype m] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) :
    purifiedMeasTrajectoryCostMat P Q R A B K = Kᵀ * batchInputCostMatrix R * K +
      (batchInputMatrix A B * K)ᵀ * batchStateCostMatrix P Q * (batchInputMatrix A B * K) := by
  rw [purifiedMeasTrajectoryCostMat]

/-- Summed diagonal process-noise cost matrix $P_v(K) \in \mathbb{R}^{n \times n}$. -/
def purifiedProcessCostMat [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) : Matrix n n ℝ :=
  ∑ t : Fin T, Matrix.of fun i j ↦
    purifiedProcessTrajectoryCostMat P Q R A B C K (t, i) (t, j)

/-- Definitional sum formula for `purifiedProcessCostMat`. -/
lemma purifiedProcessCostMat_def [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) :
    purifiedProcessCostMat P Q R A B C K =
      ∑ t : Fin T, Matrix.of fun i j ↦
        purifiedProcessTrajectoryCostMat P Q R A B C K (t, i) (t, j) := by
  rw [purifiedProcessCostMat]

/-- Entry `(i, j)` of `purifiedProcessCostMat`. -/
@[simp, grind =] lemma purifiedProcessCostMat_apply [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) (i j : n) :
    purifiedProcessCostMat P Q R A B C K i j =
      ∑ t : Fin T, purifiedProcessTrajectoryCostMat P Q R A B C K (t, i) (t, j) := by
  rw [purifiedProcessCostMat_def]; simp only [Matrix.sum_apply, Matrix.of_apply]

/-- Summed diagonal measurement-noise cost matrix $P_w(K) \in \mathbb{R}^{p \times p}$. -/
def purifiedMeasCostMat [Fintype n] [Fintype m] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) : Matrix p p ℝ :=
  ∑ t : Fin T, Matrix.of fun i j ↦
    purifiedMeasTrajectoryCostMat P Q R A B K (t, i) (t, j)

/-- Definitional sum formula for `purifiedMeasCostMat`. -/
lemma purifiedMeasCostMat_def [Fintype n] [Fintype m] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) :
    purifiedMeasCostMat P Q R A B K =
      ∑ t : Fin T, Matrix.of fun i j ↦
        purifiedMeasTrajectoryCostMat P Q R A B K (t, i) (t, j) := by
  rw [purifiedMeasCostMat]

/-- Entry `(i, j)` of `purifiedMeasCostMat`. -/
@[simp, grind =] lemma purifiedMeasCostMat_apply [Fintype n] [Fintype m] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) (i j : p) :
    purifiedMeasCostMat P Q R A B K i j =
      ∑ t : Fin T, purifiedMeasTrajectoryCostMat P Q R A B K (t, i) (t, j) := by
  rw [purifiedMeasCostMat_def]; simp only [Matrix.sum_apply, Matrix.of_apply]

/-- Purified-output expected LQG cost objective linear in `(Sx, Sv, Sw)`:
$\mathrm{tr}(P_x(K) S_x) + \mathrm{tr}(P_v(K) S_v) + \mathrm{tr}(P_w(K) S_w)$. -/
def purifiedLinearCost [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) (Sx Sv : Matrix n n ℝ) (Sw : Matrix p p ℝ) : ℝ :=
  (purifiedInitStateCostMat P Q R A B C K * Sx).trace +
    (purifiedProcessCostMat P Q R A B C K * Sv).trace +
    (purifiedMeasCostMat P Q R A B K * Sw).trace

/-- Definitional trace formula for `purifiedLinearCost`. -/
lemma purifiedLinearCost_def [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) (Sx Sv : Matrix n n ℝ) (Sw : Matrix p p ℝ) :
    purifiedLinearCost P Q R A B C K Sx Sv Sw =
      (purifiedInitStateCostMat P Q R A B C K * Sx).trace +
        (purifiedProcessCostMat P Q R A B C K * Sv).trace +
        (purifiedMeasCostMat P Q R A B K * Sw).trace := by
  rw [purifiedLinearCost]

/-- Symmetry of `batchStateCostMatrix P Q` when `P` and each `Q t` are symmetric. -/
lemma isSymm_batchStateCostMatrix {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ}
    (hP : P.IsSymm) (hQ : ∀ t, (Q t).IsSymm) : (batchStateCostMatrix P Q).IsSymm := by
  ext ⟨t, i⟩ ⟨s, j⟩; simp only [Matrix.transpose_apply, batchStateCostMatrix_apply]
  split_ifs with h1 h2 h2
  · rw [← h1]
    refine Fin.lastCases ?_ (fun r ↦ ?_) s
    · simpa [Fin.snoc_last] using congrFun (congrFun hP i) j
    · simpa [Fin.snoc_castSucc] using congrFun (congrFun (hQ r) i) j
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- Symmetry of `batchInputCostMatrix R` when each `R t` is symmetric. -/
lemma isSymm_batchInputCostMatrix {R : Fin T → Matrix m m ℝ}
    (hR : ∀ t, (R t).IsSymm) : (batchInputCostMatrix R).IsSymm := by
  ext ⟨t, i⟩ ⟨s, j⟩; simp only [Matrix.transpose_apply, batchInputCostMatrix_apply]
  split_ifs with h1 h2 h2
  · rw [← h1]; exact congrFun (congrFun (hR s) i) j
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

/-- Positive semidefiniteness of `batchStateCostMatrix P Q`. -/
lemma posSemidef_batchStateCostMatrix [Finite n] {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) : (batchStateCostMatrix P Q).PosSemidef := by
  have := Fintype.ofFinite n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_batchStateCostMatrix hP.isHermitian.isSymm fun t ↦ (hQ t).isHermitian.isSymm),
    fun x ↦ ?_⟩
  have hsum : star x ⬝ᵥ (batchStateCostMatrix P Q *ᵥ x) =
      (∑ t : Fin T, (fun i ↦ x (t.castSucc, i)) ⬝ᵥ (Q t *ᵥ fun i ↦ x (t.castSucc, i))) +
        (fun i ↦ x (Fin.last T, i)) ⬝ᵥ (P *ᵥ fun i ↦ x (Fin.last T, i)) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, batchStateCostMatrix_apply,
      Fintype.sum_prod_type]
    rw [Fin.sum_univ_castSucc]; congr 1
    · refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
      rw [Finset.sum_eq_single t.castSucc
        (fun _ _ hs ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hs])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [Fin.snoc_castSucc]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
      rw [Finset.sum_eq_single (Fin.last T)
        (fun _ _ hs ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hs])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [Fin.snoc_last]
  rw [hsum]
  exact add_nonneg (Finset.sum_nonneg fun t _ ↦ by
      simpa only [star_trivial] using (hQ t).dotProduct_mulVec_nonneg _)
    (by simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg _)

/-- Positive semidefiniteness of `batchInputCostMatrix R`. -/
lemma posSemidef_batchInputCostMatrix [Finite m] {R : Fin T → Matrix m m ℝ}
    (hR : ∀ t, (R t).PosSemidef) : (batchInputCostMatrix R).PosSemidef := by
  have := Fintype.ofFinite m
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_batchInputCostMatrix fun t ↦ (hR t).isHermitian.isSymm), fun x ↦ ?_⟩
  have hsum : star x ⬝ᵥ (batchInputCostMatrix R *ᵥ x) =
      ∑ t : Fin T, (fun i ↦ x (t, i)) ⬝ᵥ (R t *ᵥ fun i ↦ x (t, i)) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, batchInputCostMatrix_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
    rw [Finset.sum_eq_single t (fun _ _ hs ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hs])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [hsum]
  exact Finset.sum_nonneg fun t _ ↦ by
    simpa only [star_trivial] using (hR t).dotProduct_mulVec_nonneg _

private lemma isSymm_transpose_mul_mul {α β : Type*} [Fintype β]
    {M : Matrix β β ℝ} (hM : M.IsSymm) (X : Matrix β α ℝ) : (Xᵀ * M * X).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hM, Matrix.mul_assoc]

private lemma transpose_mul_sandwich {α β γ : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (X : Matrix β γ ℝ) (M : Matrix α α ℝ) :
    Xᵀ * Aᵀ * M * A * X = (A * X)ᵀ * M * (A * X) := by
  rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Symmetry of `purifiedInitStateCostMat`. -/
lemma isSymm_purifiedInitStateCostMat [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.IsSymm) (hQ : ∀ t, (Q t).IsSymm) (hR : ∀ t, (R t).IsSymm)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) : (purifiedInitStateCostMat P Q R A B C K).IsSymm := by
  rw [purifiedInitStateCostMat_def, transpose_mul_sandwich]
  exact (isSymm_transpose_mul_mul (isSymm_batchInputCostMatrix hR) _).add
    (isSymm_transpose_mul_mul (isSymm_batchStateCostMatrix hP hQ) _)

/-- Symmetry of `purifiedProcessTrajectoryCostMat`. -/
lemma isSymm_purifiedProcessTrajectoryCostMat [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.IsSymm) (hQ : ∀ t, (Q t).IsSymm) (hR : ∀ t, (R t).IsSymm)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) :
    (purifiedProcessTrajectoryCostMat P Q R A B C K).IsSymm := by
  rw [purifiedProcessTrajectoryCostMat_def, transpose_mul_sandwich]
  exact (isSymm_transpose_mul_mul (isSymm_batchInputCostMatrix hR) _).add
    (isSymm_transpose_mul_mul (isSymm_batchStateCostMatrix hP hQ) _)

/-- Symmetry of `purifiedMeasTrajectoryCostMat`. -/
lemma isSymm_purifiedMeasTrajectoryCostMat [Fintype n] [Fintype m] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.IsSymm) (hQ : ∀ t, (Q t).IsSymm) (hR : ∀ t, (R t).IsSymm)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) :
    (purifiedMeasTrajectoryCostMat P Q R A B K).IsSymm := by
  rw [purifiedMeasTrajectoryCostMat_def]
  exact (isSymm_transpose_mul_mul (isSymm_batchInputCostMatrix hR) K).add
    (isSymm_transpose_mul_mul (isSymm_batchStateCostMatrix hP hQ) (batchInputMatrix A B * K))

/-- Symmetry of `purifiedProcessCostMat`. -/
lemma isSymm_purifiedProcessCostMat [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.IsSymm) (hQ : ∀ t, (Q t).IsSymm) (hR : ∀ t, (R t).IsSymm)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) : (purifiedProcessCostMat P Q R A B C K).IsSymm := by
  have hs := isSymm_purifiedProcessTrajectoryCostMat hP hQ hR A B C K
  ext i j; simp only [Matrix.transpose_apply, purifiedProcessCostMat_apply]
  exact Finset.sum_congr rfl fun t _ ↦ congrFun (congrFun hs (t, i)) (t, j)

/-- Symmetry of `purifiedMeasCostMat`. -/
lemma isSymm_purifiedMeasCostMat [Fintype n] [Fintype m] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.IsSymm) (hQ : ∀ t, (Q t).IsSymm) (hR : ∀ t, (R t).IsSymm)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) : (purifiedMeasCostMat P Q R A B K).IsSymm := by
  have hs := isSymm_purifiedMeasTrajectoryCostMat hP hQ hR A B K
  ext i j; simp only [Matrix.transpose_apply, purifiedMeasCostMat_apply]
  exact Finset.sum_congr rfl fun t _ ↦ congrFun (congrFun hs (t, i)) (t, j)

private lemma posSemidef_transpose_mul_mul_same {α β : Type*} [Fintype β]
    {M : Matrix β β ℝ} (hM : M.PosSemidef) (X : Matrix β α ℝ) : (Xᵀ * M * X).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.conjTranspose_mul_mul_same X

/-- Positive semidefiniteness of `purifiedInitStateCostMat`. -/
lemma posSemidef_purifiedInitStateCostMat [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) :
    (purifiedInitStateCostMat P Q R A B C K).PosSemidef := by
  rw [purifiedInitStateCostMat_def, transpose_mul_sandwich]
  exact (posSemidef_transpose_mul_mul_same (posSemidef_batchInputCostMatrix hR) _).add
    (posSemidef_transpose_mul_mul_same (posSemidef_batchStateCostMatrix hP hQ) _)

/-- Positive semidefiniteness of `purifiedProcessTrajectoryCostMat`. -/
lemma posSemidef_purifiedProcessTrajectoryCostMat [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) :
    (purifiedProcessTrajectoryCostMat P Q R A B C K).PosSemidef := by
  rw [purifiedProcessTrajectoryCostMat_def, transpose_mul_sandwich]
  exact (posSemidef_transpose_mul_mul_same (posSemidef_batchInputCostMatrix hR) _).add
    (posSemidef_transpose_mul_mul_same (posSemidef_batchStateCostMatrix hP hQ) _)

/-- Positive semidefiniteness of `purifiedMeasTrajectoryCostMat`. -/
lemma posSemidef_purifiedMeasTrajectoryCostMat [Fintype n] [Fintype m] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) :
    (purifiedMeasTrajectoryCostMat P Q R A B K).PosSemidef := by
  rw [purifiedMeasTrajectoryCostMat_def]
  exact (posSemidef_transpose_mul_mul_same (posSemidef_batchInputCostMatrix hR) K).add
    (posSemidef_transpose_mul_mul_same (posSemidef_batchStateCostMatrix hP hQ)
      (batchInputMatrix A B * K))

/-- Positive semidefiniteness of `purifiedProcessCostMat`. -/
lemma posSemidef_purifiedProcessCostMat [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) : (purifiedProcessCostMat P Q R A B C K).PosSemidef := by
  rw [purifiedProcessCostMat_def]
  exact Matrix.posSemidef_sum Finset.univ fun t _ ↦
    (posSemidef_purifiedProcessTrajectoryCostMat hP hQ hR A B C K).submatrix (Prod.mk t)

/-- Positive semidefiniteness of `purifiedMeasCostMat`. -/
lemma posSemidef_purifiedMeasCostMat [Fintype n] [Fintype m] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) : (purifiedMeasCostMat P Q R A B K).PosSemidef := by
  rw [purifiedMeasCostMat_def]
  exact Matrix.posSemidef_sum Finset.univ fun t _ ↦
    (posSemidef_purifiedMeasTrajectoryCostMat hP hQ hR A B K).submatrix (Prod.mk t)

private lemma posSemidef_trace_mul_nonneg {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  have hsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B
  have hRh : (CFC.sqrt B)ᴴ = CFC.sqrt B :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hpsd : (CFC.sqrt B * A * CFC.sqrt B).PosSemidef := by
    simpa only [hRh] using hA.mul_mul_conjTranspose_same (CFC.sqrt B)
  calc 0 ≤ (CFC.sqrt B * A * CFC.sqrt B).trace := hpsd.trace_nonneg
    _ = (A * CFC.sqrt B * CFC.sqrt B).trace :=
        (Matrix.trace_mul_cycle A (CFC.sqrt B) (CFC.sqrt B)).symm
    _ = (A * B).trace := by rw [Matrix.mul_assoc, hsq]

/-- Nonnegativity of `purifiedLinearCost` for positive semidefinite cost and covariance
matrices. -/
theorem purifiedLinearCost_nonneg [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) {Sx Sv : Matrix n n ℝ} {Sw : Matrix p p ℝ}
    (hSx : Sx.PosSemidef) (hSv : Sv.PosSemidef) (hSw : Sw.PosSemidef) :
    0 ≤ purifiedLinearCost P Q R A B C K Sx Sv Sw := by
  rw [purifiedLinearCost_def]
  exact add_nonneg (add_nonneg
      (posSemidef_trace_mul_nonneg (posSemidef_purifiedInitStateCostMat hP hQ hR A B C K) hSx)
      (posSemidef_trace_mul_nonneg (posSemidef_purifiedProcessCostMat hP hQ hR A B C K) hSv))
    (posSemidef_trace_mul_nonneg (posSemidef_purifiedMeasCostMat hP hQ hR A B K) hSw)

/-- Symmetrizing `(Sx, Sv, Sw)` preserves `purifiedLinearCost` when `P, Q t, R t` are symmetric. -/
theorem purifiedLinearCost_eq_symPart [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.IsSymm) (hQ : ∀ t, (Q t).IsSymm) (hR : ∀ t, (R t).IsSymm)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ) (Sx Sv : Matrix n n ℝ) (Sw : Matrix p p ℝ) :
    purifiedLinearCost P Q R A B C K Sx Sv Sw =
      purifiedLinearCost P Q R A B C K (symPart Sx) (symPart Sv) (symPart Sw) := by
  rw [purifiedLinearCost_def, purifiedLinearCost_def,
    trace_mul_symPart_right (isSymm_purifiedInitStateCostMat hP hQ hR A B C K) Sx,
    trace_mul_symPart_right (isSymm_purifiedProcessCostMat hP hQ hR A B C K) Sv,
    trace_mul_symPart_right (isSymm_purifiedMeasCostMat hP hQ hR A B K) Sw]

/-- Additivity of `purifiedLinearCost` in the covariance triple `(Sx, Sv, Sw)`. -/
lemma purifiedLinearCost_add_cov [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ)
    (Sx₁ Sx₂ Sv₁ Sv₂ : Matrix n n ℝ) (Sw₁ Sw₂ : Matrix p p ℝ) :
    purifiedLinearCost P Q R A B C K (Sx₁ + Sx₂) (Sv₁ + Sv₂) (Sw₁ + Sw₂) =
      purifiedLinearCost P Q R A B C K Sx₁ Sv₁ Sw₁ +
        purifiedLinearCost P Q R A B C K Sx₂ Sv₂ Sw₂ := by
  simp only [purifiedLinearCost_def, Matrix.mul_add, Matrix.trace_add]; ring

/-- Homogeneity of `purifiedLinearCost` in the covariance triple `(Sx, Sv, Sw)`. -/
lemma purifiedLinearCost_smul_cov [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    (K : Matrix (Fin T × m) (Fin T × p) ℝ)
    (c : ℝ) (Sx Sv : Matrix n n ℝ) (Sw : Matrix p p ℝ) :
    purifiedLinearCost P Q R A B C K (c • Sx) (c • Sv) (c • Sw) =
      c * purifiedLinearCost P Q R A B C K Sx Sv Sw := by
  simp only [purifiedLinearCost_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring

end SymPartAndCostDefs

/-! ### Section 2: Probabilistic $L^2$ expectation bridge -/

section ProbabilisticBridge

variable {T : ℕ} {n m p : Type*}

/-- Independent square-integrable random vectors have zero cross-covariance matrix. -/
theorem crossCovMatrix_eq_zero_of_indepFun {Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι] [Fintype κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (h : X ⟂ᵢ[μ] Y) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    crossCovMatrix μ X Y = 0 := by
  ext i j
  rw [crossCovMatrix_apply, Matrix.zero_apply]
  have hXY_ij : (fun ω ↦ X ω i) ⟂ᵢ[μ] (fun ω ↦ Y ω j) := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      h.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  have hXi : MemLp (fun ω ↦ X ω i) 2 μ := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX
  have hYj : MemLp (fun ω ↦ Y ω j) 2 μ := by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hY
  exact hXY_ij.covariance_eq_zero hXi hYj

private lemma integrable_sum_fin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {f : Fin k → Ω → ℝ} (hf : ∀ t, Integrable (f t) μ) :
    Integrable (fun ω ↦ ∑ t : Fin k, f t ω) μ := by
  classical
  have h : ∀ s : Finset (Fin k), Integrable (fun ω ↦ ∑ t ∈ s, f t ω) μ := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
        rw [show (fun ω ↦ ∑ t ∈ insert a s, f t ω) = fun ω ↦ f a ω + ∑ t ∈ s, f t ω from
          funext fun _ ↦ Finset.sum_insert ha]
        exact (hf a).add ih
  exact h Finset.univ

private lemma memLp_packVec {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℕ} [Fintype ι] {z : Fin T → Ω → EuclideanSpace ℝ ι}
    (hz : ∀ t, MemLp (z t) 2 μ) :
    MemLp (fun ω ↦ toLp 2 (packStepVec fun t ↦ (z t ω).ofLp)) 2 μ := by
  have hpi : AEMeasurable (fun ω (p : Fin T × ι) ↦ z p.1 ω p.2) μ :=
    aemeasurable_pi_iff.mpr fun p ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) p.2).comp_memLp' (hz p.1)).aestronglyMeasurable.aemeasurable
  have haesm : AEStronglyMeasurable
      (fun ω ↦ toLp 2 (packStepVec fun t ↦ (z t ω).ofLp)) μ :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin T × ι ↦ ℝ)).symm.continuous.measurable
      |>.comp_aemeasurable hpi).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm haesm).mpr ?_
  have hnorm : (fun ω ↦ ‖toLp 2 (packStepVec fun t ↦ (z t ω).ofLp)‖ ^ 2) =
      fun ω ↦ ∑ t : Fin T, ‖z t ω‖ ^ 2 := by
    funext ω; rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun t _ ↦ (EuclideanSpace.real_norm_sq_eq (z t ω)).symm
  rw [hnorm]
  exact integrable_sum_fin fun t ↦ (hz t).norm.integrable_sq

private lemma integral_packVec_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} [Fintype ι] {z : Fin T → Ω → EuclideanSpace ℝ ι}
    (hz : ∀ t, MemLp (z t) 2 μ) (hz_mean : ∀ t, ∫ ω, z t ω ∂μ = 0) :
    ∫ ω, toLp 2 (packStepVec fun t ↦ (z t ω).ofLp) ∂μ = 0 := by
  have hint := (memLp_packVec hz).integrable one_le_two
  ext ⟨t, i⟩; rw [PiLp.zero_apply]
  have h1 : (∫ ω, toLp 2 (packStepVec fun s ↦ (z s ω).ofLp) ∂μ) (t, i) = ∫ ω, z t ω i ∂μ := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (t, i)).integral_comp_comm hint).symm
  have h2 : (∫ ω, z t ω ∂μ) i = ∫ ω, z t ω i ∂μ := by
    simpa only [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm ((hz t).integrable one_le_two)).symm
  rw [h1, ← h2, hz_mean t, PiLp.zero_apply]

private lemma crossSecondMomentMatrix_eq_zero_of_zero_mean {Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype ι] [Fintype κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hmX : ∫ ω, X ω ∂μ = 0) (hmY : ∫ ω, Y ω ∂μ = 0)
    (hcov : crossCovMatrix μ X Y = 0) :
    crossSecondMomentMatrix μ X Y = 0 := by
  rw [crossSecondMomentMatrix_eq_crossCovMatrix_add_outer hX hY, hcov, hmX, hmY]
  ext i j; simp

private lemma crossCovMatrix_left_pack {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℕ} {X : Ω → EuclideanSpace ℝ ι} {z : Fin T → Ω → EuclideanSpace ℝ κ}
    (hcov : ∀ t, crossCovMatrix μ X (z t) = 0) :
    crossCovMatrix μ X (fun ω ↦ toLp 2 (packStepVec fun t ↦ (z t ω).ofLp)) = 0 := by
  ext i ⟨t, j⟩
  simpa only [crossCovMatrix_apply, Matrix.zero_apply] using congrFun (congrFun (hcov t) i) j

private lemma crossCovMatrix_pack_pack {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℕ} {v : Fin T → Ω → EuclideanSpace ℝ ι} {w : Fin T → Ω → EuclideanSpace ℝ κ}
    (hcov : ∀ t s, crossCovMatrix μ (v t) (w s) = 0) :
    crossCovMatrix μ (fun ω ↦ toLp 2 (packStepVec fun t ↦ (v t ω).ofLp))
      (fun ω ↦ toLp 2 (packStepVec fun t ↦ (w t ω).ofLp)) = 0 := by
  ext ⟨t, i⟩ ⟨s, j⟩
  simpa only [crossCovMatrix_apply, Matrix.zero_apply] using congrFun (congrFun (hcov t s) i) j

private lemma trace_mul_secondMomentMatrix_pack {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : ℕ} [Fintype ι]
    {z : Fin T → Ω → EuclideanSpace ℝ ι} {Sz : Matrix ι ι ℝ}
    (hz : ∀ t, MemLp (z t) 2 μ) (hz_mean : ∀ t, ∫ ω, z t ω ∂μ = 0)
    (hz_uncorr : ∀ t s, t ≠ s → crossCovMatrix μ (z t) (z s) = 0)
    (hz_cov : ∀ t, TauCeti.covMatrix (μ.map (z t)) = Sz)
    (M : Matrix (Fin T × ι) (Fin T × ι) ℝ) :
    (M * secondMomentMatrix μ (fun ω ↦ toLp 2 (packStepVec fun t ↦ (z t ω).ofLp))).trace =
      ((∑ t : Fin T, Matrix.of fun i j ↦ M (t, i) (t, j)) * Sz).trace := by
  let Z : Ω → EuclideanSpace ℝ (Fin T × ι) := fun ω ↦ toLp 2 (packStepVec fun t ↦ (z t ω).ofLp)
  have hS_block : ∀ s t : Fin T, ∀ j i : ι,
      secondMomentMatrix μ Z (s, j) (t, i) = if s = t then Sz j i else 0 := fun s t j i ↦ by
    rw [secondMomentMatrix_apply]; change ∫ ω, z s ω j * z t ω i ∂μ = _
    by_cases hst : s = t
    · subst hst
      have hsm : secondMomentMatrix μ (z s) j i = Sz j i := by
        rw [secondMomentMatrix_eq_covMatrix_add_outer (hz s), hz_cov s, hz_mean s]; simp
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact (secondMomentMatrix_apply μ (z s) j i).symm.trans hsm
    · have hcsm : crossSecondMomentMatrix μ (z s) (z t) j i = 0 := by
        rw [crossSecondMomentMatrix_eq_zero_of_zero_mean (hz s) (hz t) (hz_mean s) (hz_mean t)
          (hz_uncorr s t hst)]
        rfl
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hst]
      exact (crossSecondMomentMatrix_apply μ (z s) (z t) j i).symm.trans hcsm
  calc (M * secondMomentMatrix μ Z).trace
      = ∑ a : Fin T, ∑ b : ι, ∑ c : Fin T, ∑ d : ι,
          M (a, b) (c, d) * (if c = a then Sz d b else 0) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
          rw [hS_block c a d b]
    _ = ∑ a : Fin T, ∑ b : ι, ∑ d : ι, M (a, b) (a, d) * Sz d b := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_eq_single a (fun c _ hca ↦ Finset.sum_eq_zero fun d _ ↦ by simp [hca])
            (fun h ↦ absurd (Finset.mem_univ a) h)]
          simp
    _ = ∑ b : ι, ∑ a : Fin T, ∑ d : ι, M (a, b) (a, d) * Sz d b := Finset.sum_comm
    _ = ((∑ t : Fin T, Matrix.of fun i j ↦ M (t, i) (t, j)) * Sz).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sum_apply,
            Matrix.of_apply, Finset.sum_mul]

private lemma integrable_inner_toEuclideanLin {Ω ι₁ ι₂ τ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι₁] [Fintype ι₂] [Fintype τ] [DecidableEq ι₁] [DecidableEq ι₂]
    {X : Ω → EuclideanSpace ℝ ι₁} {Y : Ω → EuclideanSpace ℝ ι₂}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (L : Matrix τ ι₁ ℝ) (M : Matrix τ ι₂ ℝ) :
    Integrable (fun ω ↦ ⟪L.toEuclideanLin (X ω), M.toEuclideanLin (Y ω)⟫_ℝ) μ := by
  have hLX := L.toEuclideanLin.toContinuousLinearMap.comp_memLp' hX
  have hMY := M.toEuclideanLin.toContinuousLinearMap.comp_memLp' hY
  refine (hLX.norm.integrable_mul hMY.norm).mono'
    (hLX.aestronglyMeasurable.inner hMY.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  change ‖⟪L.toEuclideanLin (X ω), M.toEuclideanLin (Y ω)⟫_ℝ‖ ≤
    ‖L.toEuclideanLin (X ω)‖ * ‖M.toEuclideanLin (Y ω)‖
  simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm _ _

private lemma dotProduct_mulVec_eq_inner_toEuclideanLin {ι₁ ι₂ τ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype τ] [DecidableEq ι₁] [DecidableEq ι₂]
    (L₁ : Matrix τ ι₁ ℝ) (L₂ : Matrix τ ι₂ ℝ) (M : Matrix τ τ ℝ)
    (x : EuclideanSpace ℝ ι₁) (y : EuclideanSpace ℝ ι₂) :
    (L₁ *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ (L₂ *ᵥ y.ofLp)) =
      ⟪L₁.toEuclideanLin x, (M * L₂).toEuclideanLin y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec_mulVec, dotProduct]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

private lemma quadForm_three_eq_sum_inner {ι₁ ι₂ ι₃ τ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype τ]
    [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]
    (L₁ : Matrix τ ι₁ ℝ) (L₂ : Matrix τ ι₂ ℝ) (L₃ : Matrix τ ι₃ ℝ) (M : Matrix τ τ ℝ)
    (x₁ : EuclideanSpace ℝ ι₁) (x₂ : EuclideanSpace ℝ ι₂) (x₃ : EuclideanSpace ℝ ι₃) :
    (L₁ *ᵥ x₁.ofLp + L₂ *ᵥ x₂.ofLp + L₃ *ᵥ x₃.ofLp) ⬝ᵥ
        (M *ᵥ (L₁ *ᵥ x₁.ofLp + L₂ *ᵥ x₂.ofLp + L₃ *ᵥ x₃.ofLp)) =
      (⟪L₁.toEuclideanLin x₁, (M * L₁).toEuclideanLin x₁⟫_ℝ +
        ⟪L₁.toEuclideanLin x₁, (M * L₂).toEuclideanLin x₂⟫_ℝ +
        ⟪L₁.toEuclideanLin x₁, (M * L₃).toEuclideanLin x₃⟫_ℝ) +
      (⟪L₂.toEuclideanLin x₂, (M * L₁).toEuclideanLin x₁⟫_ℝ +
        ⟪L₂.toEuclideanLin x₂, (M * L₂).toEuclideanLin x₂⟫_ℝ +
        ⟪L₂.toEuclideanLin x₂, (M * L₃).toEuclideanLin x₃⟫_ℝ) +
      (⟪L₃.toEuclideanLin x₃, (M * L₁).toEuclideanLin x₁⟫_ℝ +
        ⟪L₃.toEuclideanLin x₃, (M * L₂).toEuclideanLin x₂⟫_ℝ +
        ⟪L₃.toEuclideanLin x₃, (M * L₃).toEuclideanLin x₃⟫_ℝ) := by
  have hexp : ∀ a₁ a₂ a₃ : τ → ℝ, (a₁ + a₂ + a₃) ⬝ᵥ (M *ᵥ (a₁ + a₂ + a₃)) =
      (a₁ ⬝ᵥ (M *ᵥ a₁) + a₁ ⬝ᵥ (M *ᵥ a₂) + a₁ ⬝ᵥ (M *ᵥ a₃)) +
      (a₂ ⬝ᵥ (M *ᵥ a₁) + a₂ ⬝ᵥ (M *ᵥ a₂) + a₂ ⬝ᵥ (M *ᵥ a₃)) +
      (a₃ ⬝ᵥ (M *ᵥ a₁) + a₃ ⬝ᵥ (M *ᵥ a₂) + a₃ ⬝ᵥ (M *ᵥ a₃)) := fun a₁ a₂ a₃ ↦ by
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]; ring
  rw [hexp]; simp only [dotProduct_mulVec_eq_inner_toEuclideanLin]

private lemma integrable_quadForm_three {Ω ι₁ ι₂ ι₃ τ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype τ]
    (L₁ : Matrix τ ι₁ ℝ) (L₂ : Matrix τ ι₂ ℝ) (L₃ : Matrix τ ι₃ ℝ) (M : Matrix τ τ ℝ)
    {X₁ : Ω → EuclideanSpace ℝ ι₁} {X₂ : Ω → EuclideanSpace ℝ ι₂} {X₃ : Ω → EuclideanSpace ℝ ι₃}
    (h₁ : MemLp X₁ 2 μ) (h₂ : MemLp X₂ 2 μ) (h₃ : MemLp X₃ 2 μ) :
    Integrable (fun ω ↦ (L₁ *ᵥ (X₁ ω).ofLp + L₂ *ᵥ (X₂ ω).ofLp + L₃ *ᵥ (X₃ ω).ofLp) ⬝ᵥ
      (M *ᵥ (L₁ *ᵥ (X₁ ω).ofLp + L₂ *ᵥ (X₂ ω).ofLp + L₃ *ᵥ (X₃ ω).ofLp))) μ := by
  classical
  simp_rw [quadForm_three_eq_sum_inner]
  exact (((integrable_inner_toEuclideanLin h₁ h₁ L₁ (M * L₁)).add
      (integrable_inner_toEuclideanLin h₁ h₂ L₁ (M * L₂))).add
      (integrable_inner_toEuclideanLin h₁ h₃ L₁ (M * L₃))).add
    (((integrable_inner_toEuclideanLin h₂ h₁ L₂ (M * L₁)).add
      (integrable_inner_toEuclideanLin h₂ h₂ L₂ (M * L₂))).add
      (integrable_inner_toEuclideanLin h₂ h₃ L₂ (M * L₃))) |>.add
    (((integrable_inner_toEuclideanLin h₃ h₁ L₃ (M * L₁)).add
      (integrable_inner_toEuclideanLin h₃ h₂ L₃ (M * L₂))).add
      (integrable_inner_toEuclideanLin h₃ h₃ L₃ (M * L₃)))

private lemma integral_add_three {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g h : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ ω, (f ω + g ω + h ω) ∂μ = (∫ ω, f ω ∂μ) + (∫ ω, g ω ∂μ) + (∫ ω, h ω ∂μ) := by
  have hfg : Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg
  rw [integral_add hfg hh, integral_add hf hg]

private lemma integral_inner_eq_zero {Ω ι₁ ι₂ τ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι₁] [Fintype ι₂] [Fintype τ] [DecidableEq ι₁] [DecidableEq ι₂]
    {X : Ω → EuclideanSpace ℝ ι₁} {Y : Ω → EuclideanSpace ℝ ι₂}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hc : crossSecondMomentMatrix μ X Y = 0) (L : Matrix τ ι₁ ℝ) (M : Matrix τ ι₂ ℝ) :
    ∫ ω, ⟪L.toEuclideanLin (X ω), M.toEuclideanLin (Y ω)⟫_ℝ ∂μ = 0 := by
  rw [integral_inner_toEuclideanLin_eq_trace_crossSecondMoment hX hY,
    ← crossSecondMomentMatrix_transpose, hc, Matrix.transpose_zero, Matrix.mul_zero,
    Matrix.trace_zero]

private lemma integral_quadForm_three_of_uncorr {Ω ι₁ ι₂ ι₃ τ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype τ]
    (L₁ : Matrix τ ι₁ ℝ) (L₂ : Matrix τ ι₂ ℝ) (L₃ : Matrix τ ι₃ ℝ) (M : Matrix τ τ ℝ)
    {X₁ : Ω → EuclideanSpace ℝ ι₁} {X₂ : Ω → EuclideanSpace ℝ ι₂} {X₃ : Ω → EuclideanSpace ℝ ι₃}
    (h₁ : MemLp X₁ 2 μ) (h₂ : MemLp X₂ 2 μ) (h₃ : MemLp X₃ 2 μ)
    (hc₁₂ : crossSecondMomentMatrix μ X₁ X₂ = 0)
    (hc₁₃ : crossSecondMomentMatrix μ X₁ X₃ = 0)
    (hc₂₃ : crossSecondMomentMatrix μ X₂ X₃ = 0) :
    ∫ ω, (L₁ *ᵥ (X₁ ω).ofLp + L₂ *ᵥ (X₂ ω).ofLp + L₃ *ᵥ (X₃ ω).ofLp) ⬝ᵥ
        (M *ᵥ (L₁ *ᵥ (X₁ ω).ofLp + L₂ *ᵥ (X₂ ω).ofLp + L₃ *ᵥ (X₃ ω).ofLp)) ∂μ =
      (L₁ᵀ * M * L₁ * secondMomentMatrix μ X₁).trace +
        (L₂ᵀ * M * L₂ * secondMomentMatrix μ X₂).trace +
        (L₃ᵀ * M * L₃ * secondMomentMatrix μ X₃).trace := by
  classical
  have hc₂₁ : crossSecondMomentMatrix μ X₂ X₁ = 0 := by
    rw [← crossSecondMomentMatrix_transpose, hc₁₂, Matrix.transpose_zero]
  have hc₃₁ : crossSecondMomentMatrix μ X₃ X₁ = 0 := by
    rw [← crossSecondMomentMatrix_transpose, hc₁₃, Matrix.transpose_zero]
  have hc₃₂ : crossSecondMomentMatrix μ X₃ X₂ = 0 := by
    rw [← crossSecondMomentMatrix_transpose, hc₂₃, Matrix.transpose_zero]
  simp_rw [quadForm_three_eq_sum_inner]
  have i11 := integrable_inner_toEuclideanLin h₁ h₁ L₁ (M * L₁)
  have i12 := integrable_inner_toEuclideanLin h₁ h₂ L₁ (M * L₂)
  have i13 := integrable_inner_toEuclideanLin h₁ h₃ L₁ (M * L₃)
  have i21 := integrable_inner_toEuclideanLin h₂ h₁ L₂ (M * L₁)
  have i22 := integrable_inner_toEuclideanLin h₂ h₂ L₂ (M * L₂)
  have i23 := integrable_inner_toEuclideanLin h₂ h₃ L₂ (M * L₃)
  have i31 := integrable_inner_toEuclideanLin h₃ h₁ L₃ (M * L₁)
  have i32 := integrable_inner_toEuclideanLin h₃ h₂ L₃ (M * L₂)
  have i33 := integrable_inner_toEuclideanLin h₃ h₃ L₃ (M * L₃)
  rw [integral_add_three (by exact (i11.add i12).add i13) (by exact (i21.add i22).add i23)
      (by exact (i31.add i32).add i33),
    integral_add_three (by exact i11) (by exact i12) (by exact i13),
    integral_add_three (by exact i21) (by exact i22) (by exact i23),
    integral_add_three (by exact i31) (by exact i32) (by exact i33),
    integral_inner_eq_zero h₁ h₂ hc₁₂ _ _, integral_inner_eq_zero h₁ h₃ hc₁₃ _ _,
    integral_inner_eq_zero h₂ h₁ hc₂₁ _ _, integral_inner_eq_zero h₂ h₃ hc₂₃ _ _,
    integral_inner_eq_zero h₃ h₁ hc₃₁ _ _, integral_inner_eq_zero h₃ h₂ hc₃₂ _ _,
    integral_inner_toEuclideanLin_eq_trace_crossSecondMoment h₁ h₁ L₁ (M * L₁),
    integral_inner_toEuclideanLin_eq_trace_crossSecondMoment h₂ h₂ L₂ (M * L₂),
    integral_inner_toEuclideanLin_eq_trace_crossSecondMoment h₃ h₃ L₃ (M * L₃),
    ← secondMomentMatrix_eq_crossSecondMomentMatrix_self,
    ← secondMomentMatrix_eq_crossSecondMomentMatrix_self,
    ← secondMomentMatrix_eq_crossSecondMomentMatrix_self]
  simp only [add_zero, zero_add, Matrix.mul_assoc]

private lemma purifiedToOutputPolicy_cost_three_sum
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq p]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {K : Matrix (Fin T × m) (Fin T × p) ℝ} (hK : K ∈ causalGainSet T m p)
    (x₀ : n → ℝ) (v : Fin T → n → ℝ) (w : Fin T → p → ℝ) :
    let traj := closedLoopTraj A B C (purifiedToOutputPolicy A B C K) x₀ v w
    let Lx := (batchInputMatrix A B * K * batchObsMatrix C + 1) * batchStateMatrix A
    let Lv := (batchInputMatrix A B * K * batchObsMatrix C + 1) * batchProcessMatrix A
    let Lw := batchInputMatrix A B * K
    let Mx := K * batchObsMatrix C * batchStateMatrix A
    let Mv := K * batchObsMatrix C * batchProcessMatrix A
    let Mw := K
    quadraticTrajectoryCost P Q R traj.1 traj.2.1 =
      (Lx *ᵥ x₀ + Lv *ᵥ packStepVec v + Lw *ᵥ packStepVec w) ⬝ᵥ
        (batchStateCostMatrix P Q *ᵥ
          (Lx *ᵥ x₀ + Lv *ᵥ packStepVec v + Lw *ᵥ packStepVec w)) +
      (Mx *ᵥ x₀ + Mv *ᵥ packStepVec v + Mw *ᵥ packStepVec w) ⬝ᵥ
        (batchInputCostMatrix R *ᵥ
          (Mx *ᵥ x₀ + Mv *ᵥ packStepVec v + Mw *ᵥ packStepVec w)) := by
  intro traj Lx Lv Lw Mx Mv Mw
  rw [purifiedToOutputPolicy_cost_eq P Q R A B C hK x₀ v w]
  have hX : (batchInputMatrix A B * K * batchObsMatrix C + 1) *ᵥ
        (batchStateMatrix A *ᵥ x₀ + batchProcessMatrix A *ᵥ packStepVec v) +
      (batchInputMatrix A B * K) *ᵥ packStepVec w =
      Lx *ᵥ x₀ + Lv *ᵥ packStepVec v + Lw *ᵥ packStepVec w := by
    simp only [Lx, Lv, Lw, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  have hKeta : K *ᵥ (batchObsMatrix C *ᵥ
        (batchStateMatrix A *ᵥ x₀ + batchProcessMatrix A *ᵥ packStepVec v) + packStepVec w) =
      Mx *ᵥ x₀ + Mv *ᵥ packStepVec v + Mw *ᵥ packStepVec w := by
    simp only [Mx, Mv, Mw, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hX, hKeta]

/-- Trajectory quadratic cost under `purifiedToOutputPolicy A B C K` is `μ`-integrable whenever
the initial state and disturbances have finite second moments. -/
theorem integrable_quadraticTrajectoryCost_purifiedToOutputPolicy
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq p]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {K : Matrix (Fin T × m) (Fin T × p) ℝ} (hK : K ∈ causalGainSet T m p)
    {x₀ : Ω → EuclideanSpace ℝ n} {v : Fin T → Ω → EuclideanSpace ℝ n}
    {w : Fin T → Ω → EuclideanSpace ℝ p}
    (hx₀ : MemLp x₀ 2 μ) (hv : ∀ t, MemLp (v t) 2 μ) (hw : ∀ t, MemLp (w t) 2 μ) :
    Integrable (fun ω ↦ quadraticTrajectoryCost P Q R
      (closedLoopTraj A B C (purifiedToOutputPolicy A B C K)
        (x₀ ω).ofLp (fun t ↦ (v t ω).ofLp) (fun t ↦ (w t ω).ofLp)).1
      (closedLoopTraj A B C (purifiedToOutputPolicy A B C K)
        (x₀ ω).ofLp (fun t ↦ (v t ω).ofLp) (fun t ↦ (w t ω).ofLp)).2.1) μ := by
  have h1 := integrable_quadForm_three
    ((batchInputMatrix A B * K * batchObsMatrix C + 1) * batchStateMatrix A)
    ((batchInputMatrix A B * K * batchObsMatrix C + 1) * batchProcessMatrix A)
    (batchInputMatrix A B * K) (batchStateCostMatrix P Q) hx₀ (memLp_packVec hv) (memLp_packVec hw)
  have h2 := integrable_quadForm_three (K * batchObsMatrix C * batchStateMatrix A)
    (K * batchObsMatrix C * batchProcessMatrix A) K (batchInputCostMatrix R)
    hx₀ (memLp_packVec hv) (memLp_packVec hw)
  exact (h1.add h2).congr (Eventually.of_forall fun ω ↦ (purifiedToOutputPolicy_cost_three_sum
    P Q R A B C hK (x₀ ω).ofLp (fun t ↦ (v t ω).ofLp) (fun t ↦ (w t ω).ofLp)).symm)

/-- Exact $L^2$ expectation identity: for zero-mean, block-uncorrelated square-integrable
disturbances with stationary covariances `(Sx, Sv, Sw)`, the expected quadratic cost under
`purifiedToOutputPolicy A B C K` equals `purifiedLinearCost P Q R A B C K Sx Sv Sw`. -/
theorem expectedQuadraticCost_purifiedToOutputPolicy_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq p]
    (P : Matrix n n ℝ) (Q : Fin T → Matrix n n ℝ) (R : Fin T → Matrix m m ℝ)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {K : Matrix (Fin T × m) (Fin T × p) ℝ} (hK : K ∈ causalGainSet T m p)
    {x₀ : Ω → EuclideanSpace ℝ n} {v : Fin T → Ω → EuclideanSpace ℝ n}
    {w : Fin T → Ω → EuclideanSpace ℝ p}
    {Sx Sv : Matrix n n ℝ} {Sw : Matrix p p ℝ}
    (hx₀ : MemLp x₀ 2 μ) (hv : ∀ t, MemLp (v t) 2 μ) (hw : ∀ t, MemLp (w t) 2 μ)
    (hx₀_mean : ∫ ω, x₀ ω ∂μ = 0) (hv_mean : ∀ t, ∫ ω, v t ω ∂μ = 0)
    (hw_mean : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hx₀v : ∀ t, crossCovMatrix μ x₀ (v t) = 0)
    (hx₀w : ∀ t, crossCovMatrix μ x₀ (w t) = 0)
    (hvv : ∀ t s, t ≠ s → crossCovMatrix μ (v t) (v s) = 0)
    (hww : ∀ t s, t ≠ s → crossCovMatrix μ (w t) (w s) = 0)
    (hvw : ∀ t s, crossCovMatrix μ (v t) (w s) = 0)
    (hx₀_cov : TauCeti.covMatrix (μ.map x₀) = Sx)
    (hv_cov : ∀ t, TauCeti.covMatrix (μ.map (v t)) = Sv)
    (hw_cov : ∀ t, TauCeti.covMatrix (μ.map (w t)) = Sw) :
    expectedQuadraticCost μ P Q R A B C (purifiedToOutputPolicy A B C K)
      (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp) =
      purifiedLinearCost P Q R A B C K Sx Sv Sw := by
  let V : Ω → EuclideanSpace ℝ (Fin T × n) := fun ω ↦ toLp 2 (packStepVec fun t ↦ (v t ω).ofLp)
  let W : Ω → EuclideanSpace ℝ (Fin T × p) := fun ω ↦ toLp 2 (packStepVec fun t ↦ (w t ω).ofLp)
  have hV := memLp_packVec hv; have hW := memLp_packVec hw
  have hV_mean := integral_packVec_eq_zero hv hv_mean
  have hW_mean := integral_packVec_eq_zero hw hw_mean
  have hx₀V := crossSecondMomentMatrix_eq_zero_of_zero_mean hx₀ hV hx₀_mean hV_mean
    (crossCovMatrix_left_pack hx₀v)
  have hx₀W := crossSecondMomentMatrix_eq_zero_of_zero_mean hx₀ hW hx₀_mean hW_mean
    (crossCovMatrix_left_pack hx₀w)
  have hVW := crossSecondMomentMatrix_eq_zero_of_zero_mean hV hW hV_mean hW_mean
    (crossCovMatrix_pack_pack hvw)
  let Lx := (batchInputMatrix A B * K * batchObsMatrix C + 1) * batchStateMatrix A
  let Lv := (batchInputMatrix A B * K * batchObsMatrix C + 1) * batchProcessMatrix A
  let Lw := batchInputMatrix A B * K
  let Mx := K * batchObsMatrix C * batchStateMatrix A
  let Mv := K * batchObsMatrix C * batchProcessMatrix A
  have hint1 := integrable_quadForm_three Lx Lv Lw (batchStateCostMatrix P Q) hx₀ hV hW
  have hint2 := integrable_quadForm_three Mx Mv K (batchInputCostMatrix R) hx₀ hV hW
  rw [expectedQuadraticCost_def, show (fun ω ↦ quadraticTrajectoryCost P Q R
      (closedLoopTraj A B C (purifiedToOutputPolicy A B C K)
        (x₀ ω).ofLp (fun t ↦ (v t ω).ofLp) (fun t ↦ (w t ω).ofLp)).1
      (closedLoopTraj A B C (purifiedToOutputPolicy A B C K)
        (x₀ ω).ofLp (fun t ↦ (v t ω).ofLp) (fun t ↦ (w t ω).ofLp)).2.1) =
      fun ω ↦ (Lx *ᵥ (x₀ ω).ofLp + Lv *ᵥ (V ω).ofLp + Lw *ᵥ (W ω).ofLp) ⬝ᵥ
          (batchStateCostMatrix P Q *ᵥ
            (Lx *ᵥ (x₀ ω).ofLp + Lv *ᵥ (V ω).ofLp + Lw *ᵥ (W ω).ofLp)) +
        (Mx *ᵥ (x₀ ω).ofLp + Mv *ᵥ (V ω).ofLp + K *ᵥ (W ω).ofLp) ⬝ᵥ
          (batchInputCostMatrix R *ᵥ
            (Mx *ᵥ (x₀ ω).ofLp + Mv *ᵥ (V ω).ofLp + K *ᵥ (W ω).ofLp)) from
      funext fun ω ↦ purifiedToOutputPolicy_cost_three_sum P Q R A B C hK
        (x₀ ω).ofLp (fun t ↦ (v t ω).ofLp) (fun t ↦ (w t ω).ofLp),
    integral_add hint1 hint2,
    integral_quadForm_three_of_uncorr Lx Lv Lw (batchStateCostMatrix P Q) hx₀ hV hW hx₀V hx₀W hVW,
    integral_quadForm_three_of_uncorr Mx Mv K (batchInputCostMatrix R) hx₀ hV hW hx₀V hx₀W hVW]
  have hx₀_sm : secondMomentMatrix μ x₀ = Sx := by
    rw [secondMomentMatrix_eq_covMatrix_add_outer hx₀, hx₀_cov, hx₀_mean]; simp
  have hx_term : (Lxᵀ * batchStateCostMatrix P Q * Lx * secondMomentMatrix μ x₀).trace +
      (Mxᵀ * batchInputCostMatrix R * Mx * secondMomentMatrix μ x₀).trace =
      (purifiedInitStateCostMat P Q R A B C K * Sx).trace := by
    rw [hx₀_sm, ← Matrix.trace_add, ← Matrix.add_mul, purifiedInitStateCostMat_def, add_comm]
    simp only [Lx, Mx, Matrix.transpose_mul, Matrix.mul_assoc]
  have hv_term : (Lvᵀ * batchStateCostMatrix P Q * Lv * secondMomentMatrix μ V).trace +
      (Mvᵀ * batchInputCostMatrix R * Mv * secondMomentMatrix μ V).trace =
      (purifiedProcessCostMat P Q R A B C K * Sv).trace := by
    rw [← Matrix.trace_add, ← Matrix.add_mul,
      trace_mul_secondMomentMatrix_pack hv hv_mean hvv hv_cov]
    congr 2; rw [purifiedProcessCostMat_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, purifiedProcessTrajectoryCostMat_def, Lv, Mv,
      Matrix.transpose_mul, Matrix.mul_assoc]
    rw [add_comm]
  have hw_term : (Lwᵀ * batchStateCostMatrix P Q * Lw * secondMomentMatrix μ W).trace +
      (Kᵀ * batchInputCostMatrix R * K * secondMomentMatrix μ W).trace =
      (purifiedMeasCostMat P Q R A B K * Sw).trace := by
    rw [← Matrix.trace_add, ← Matrix.add_mul,
      trace_mul_secondMomentMatrix_pack hw hw_mean hww hw_cov]
    congr 2; rw [purifiedMeasCostMat_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, purifiedMeasTrajectoryCostMat_def, Lw]
    rw [add_comm]
  rw [purifiedLinearCost_def, ← hx_term, ← hv_term, ← hw_term]; ring

/-- `ENNReal` Lebesgue-integral form of `expectedQuadraticCost_purifiedToOutputPolicy_eq` under
positive semidefinite stage and terminal cost matrices `P`, `Q`, `R`. -/
theorem expectedQuadraticCostENNReal_purifiedToOutputPolicy_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype n] [Fintype m] [Fintype p] [DecidableEq n] [DecidableEq p]
    {P : Matrix n n ℝ} {Q : Fin T → Matrix n n ℝ} {R : Fin T → Matrix m m ℝ}
    (hP : P.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) (hR : ∀ t, (R t).PosSemidef)
    (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ) (C : Fin T → Matrix p n ℝ)
    {K : Matrix (Fin T × m) (Fin T × p) ℝ} (hK : K ∈ causalGainSet T m p)
    {x₀ : Ω → EuclideanSpace ℝ n} {v : Fin T → Ω → EuclideanSpace ℝ n}
    {w : Fin T → Ω → EuclideanSpace ℝ p}
    {Sx Sv : Matrix n n ℝ} {Sw : Matrix p p ℝ}
    (hx₀ : MemLp x₀ 2 μ) (hv : ∀ t, MemLp (v t) 2 μ) (hw : ∀ t, MemLp (w t) 2 μ)
    (hx₀_mean : ∫ ω, x₀ ω ∂μ = 0) (hv_mean : ∀ t, ∫ ω, v t ω ∂μ = 0)
    (hw_mean : ∀ t, ∫ ω, w t ω ∂μ = 0)
    (hx₀v : ∀ t, crossCovMatrix μ x₀ (v t) = 0)
    (hx₀w : ∀ t, crossCovMatrix μ x₀ (w t) = 0)
    (hvv : ∀ t s, t ≠ s → crossCovMatrix μ (v t) (v s) = 0)
    (hww : ∀ t s, t ≠ s → crossCovMatrix μ (w t) (w s) = 0)
    (hvw : ∀ t s, crossCovMatrix μ (v t) (w s) = 0)
    (hx₀_cov : TauCeti.covMatrix (μ.map x₀) = Sx)
    (hv_cov : ∀ t, TauCeti.covMatrix (μ.map (v t)) = Sv)
    (hw_cov : ∀ t, TauCeti.covMatrix (μ.map (w t)) = Sw) :
    expectedQuadraticCostENNReal μ P Q R A B C (purifiedToOutputPolicy A B C K)
      (fun ω ↦ (x₀ ω).ofLp) (fun t ω ↦ (v t ω).ofLp) (fun t ω ↦ (w t ω).ofLp) =
      ENNReal.ofReal (purifiedLinearCost P Q R A B C K Sx Sv Sw) := by
  have hint := integrable_quadraticTrajectoryCost_purifiedToOutputPolicy P Q R A B C hK hx₀ hv hw
  rw [expectedQuadraticCostENNReal_eq_ofReal A B C _ _ _ _ hP hQ hR hint,
    expectedQuadraticCost_purifiedToOutputPolicy_eq P Q R A B C hK hx₀ hv hw
      hx₀_mean hv_mean hw_mean hx₀v hx₀w hvv hww hvw hx₀_cov hv_cov hw_cov]

/-- Concrete non-vacuity witness on `T = 1, n = m = p = Fin 1` verifying strict positivity and
positivity of purified cost matrices for unit gain and unit covariances. -/
theorem exists_purifiedLinearCost_fin_one_witness :
    let K : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ := 1
    let I1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    K ∈ causalGainSet 1 (Fin 1) (Fin 1) ∧
      0 < purifiedLinearCost I1 (fun _ ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1)
        (fun _ ↦ I1) K I1 I1 I1 := by
  intro K I1
  have hK : K ∈ causalGainSet 1 (Fin 1) (Fin 1) := by
    rw [mem_causalGainSet_iff, isBlockLowerTriangular_iff]
    intro t s hts; exact absurd hts (by fin_cases t; fin_cases s; simp)
  refine ⟨hK, ?_⟩
  have hmeas_ge : (1 : ℝ) ≤
      (purifiedMeasCostMat I1 (fun _ : Fin 1 ↦ I1) (fun _ : Fin 1 ↦ I1)
        (fun _ : Fin 1 ↦ I1) (fun _ : Fin 1 ↦ I1) K * I1).trace := by
    rw [Matrix.mul_one, Matrix.trace, Fin.sum_univ_one]
    simp only [Matrix.diag_apply, purifiedMeasCostMat_apply, Fin.sum_univ_one,
      purifiedMeasTrajectoryCostMat_def, K, I1, Matrix.transpose_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.add_apply, batchInputCostMatrix_apply, ↓reduceIte, Matrix.one_apply_eq]
    have hnn : 0 ≤ ((batchInputMatrix (fun _ : Fin 1 ↦ I1) (fun _ : Fin 1 ↦ I1))ᵀ *
        batchStateCostMatrix I1 (fun _ : Fin 1 ↦ I1) *
        batchInputMatrix (fun _ : Fin 1 ↦ I1) (fun _ : Fin 1 ↦ I1)) (0, 0) (0, 0) :=
      (posSemidef_transpose_mul_mul_same
        (posSemidef_batchStateCostMatrix Matrix.PosSemidef.one (fun _ ↦ Matrix.PosSemidef.one))
        _).diag_nonneg
    linarith
  have hx_nn := posSemidef_trace_mul_nonneg
    (posSemidef_purifiedInitStateCostMat Matrix.PosSemidef.one (fun _ ↦ Matrix.PosSemidef.one)
      (fun _ ↦ Matrix.PosSemidef.one) (fun _ : Fin 1 ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1) K)
    Matrix.PosSemidef.one
  have hv_nn := posSemidef_trace_mul_nonneg
    (posSemidef_purifiedProcessCostMat Matrix.PosSemidef.one (fun _ ↦ Matrix.PosSemidef.one)
      (fun _ ↦ Matrix.PosSemidef.one) (fun _ : Fin 1 ↦ I1) (fun _ ↦ I1) (fun _ ↦ I1) K)
    Matrix.PosSemidef.one
  rw [purifiedLinearCost_def]
  linarith

end ProbabilisticBridge

end Optimization

end
