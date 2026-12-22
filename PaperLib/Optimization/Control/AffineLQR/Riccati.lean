/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.AffineLQR.Defs
public import PaperLib.Optimization.Control.Riccati.Basic

import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Affine LQR Completion of Squares, KKT Stationarity, Optimality, and Witnesses

Dynamic programming, algebraic completion of squares, KKT stationarity and uniqueness,
stagewise-convex global optimality, homogeneous time-invariant recovery, and concrete `Fin 2`
positive-definite and indefinite witnesses for finite-horizon time-varying affine LQR over
$\mathbb{R}$:

1. **Algebraic completion of squares without `PosDef`**: under symmetry and `IsUnit (Quu t)`,
   single-step and finite-horizon completion of squares plus zero-initial scaled closed-loop cost.
2. **KKT stationarity and linear-quadratic identity**: at `α = 1`, costates `-(v_t + V_t *ᵥ x_t)`
   satisfy KKT stationarity, primal-dual KKT uniqueness holds, and at `x₀ = 0, α = 1` the linear
   term equals minus twice the quadratic Hessian form.
3. **Stagewise convexity, global optimality, and uniqueness**: backward positivity of `V_t` and
   `Quu_t` under `R_t.PosDef`, `QT.PosSemidef`, and stagewise convexity (and `M_t = 0`), global
   optimality, and strict uniqueness on `t < T`.
4. **Homogeneous recovery and private `Fin 2` witnesses**: recovery of `Matrix.lqrFiniteCost`,
   `Matrix.riccatiIter`, and `Matrix.lqrGain`, plus private strictly convex coupled and
   indefinite-`Quu` `Fin 2` witnesses.

## Main results

- `PaperLib.Matrix.affineLqr_step_completion_of_squares`,
  `PaperLib.Matrix.affineLqrCost_eq_completion_of_squares`,
  `PaperLib.Matrix.affineLqrCost_closedLoop_zero_eq`,
  `PaperLib.Matrix.affineLqrCost_closedLoop_zero_eq_qu`,
  `PaperLib.Matrix.affineLqrClosedLoop_kkt_stationarity`,
  `PaperLib.Matrix.affineLqrClosedLoop_kkt_unique`,
  `PaperLib.Matrix.affineLqr_zero_init_linear_term_eq_neg_quad`.
- `PaperLib.Matrix.posDef_affineLqrQuu_step`, `PaperLib.Matrix.posSemidef_affineRiccatiStepHess`,
  `PaperLib.Matrix.posSemidef_affineRiccatiHess`, `PaperLib.Matrix.posDef_affineLqrQuu`,
  `PaperLib.Matrix.posSemidef_affineRiccatiHess_of_zero_cross`,
  `PaperLib.Matrix.posDef_affineLqrQuu_of_zero_cross`,
  `PaperLib.Matrix.affineLqrCost_closedLoop_one_eq`,
  `PaperLib.Matrix.affineLqrCost_closedLoop_one_le`,
  `PaperLib.Matrix.affineLqrCost_eq_optimal_iff`.
- `PaperLib.Matrix.affineLqrCost_const_homog_eq_half_lqrFiniteCost`,
  `PaperLib.Matrix.affineRiccatiHess_const_eq_riccatiIter`,
  `PaperLib.Matrix.affineRiccatiFeedback_const_eq_lqrGain`.

## References

- D. H. Jacobson, *New second-order and first-order algorithms for determining optimal control:
  A differential dynamic programming approach*, Journal of Optimization Theory and Applications
  **2** (1968), no. 6, 411–440, DOI: `10.1007/bf00925746`.
- D. M. Murray, S. J. Yakowitz, *Differential dynamic programming and Newton's method for discrete
  optimal control problems*, Journal of Optimization Theory and Applications **43** (1984), no. 3,
  395–414, DOI: `10.1007/bf00934463`.
- L.-Z. Liao, C. A. Shoemaker, *Convergence in unconstrained discrete-time differential dynamic
  programming*, IEEE Transactions on Automatic Control **36** (1991), no. 6, 692–706,
  DOI: `10.1109/9.86943`.
- V. Sima, *Algorithms for Linear-Quadratic Optimization*, Chapman and Hall/CRC, 2021,
  DOI: `10.1201/9781003067450`.
- R. A. Horn, C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2012,
  DOI: `10.1017/cbo9781139020411`.
* Abhijeet, Suman Chakravorty, *A Sequential Quadratic Programming Perspective on Optimal
  Control*, arXiv:2510.03475 (2025) (source licensed under CC0 1.0).
-/

public section

open Matrix
open scoped Matrix

namespace PaperLib.Matrix

/-! ### Private matrix quadratic-form and algebraic helpers -/

section PrivateHelpers

private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) :
    S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by simpa using h x

private lemma posDef_of_isSymm_of_forall_dotProduct_mulVec_pos {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) :
    S.PosDef :=
  PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hS) fun x hx ↦ by simpa using h x hx

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosDef) (v : m → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hSv : S *ᵥ v = 0 := hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)
  exact hS.mulVec_injective (by simpa using hSv)

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma dotProduct_mulVec_eq_transpose_dot {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n m ℝ) (v : n → ℝ) (u : m → ℝ) : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (Aᵀ *ᵥ v) := by
  rw [dotProduct_comm v (A *ᵥ u), dotProduct_mulVec, vecMul_transpose]

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma closedLoop_res_eq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
    (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ) (q : ℕ → n → ℝ) (r : ℕ → m → ℝ)
    (QT : Matrix n n ℝ) (qT : n → ℝ) (T : ℕ) (α : ℝ) (x₀ : n → ℝ) {t : ℕ} (ht : t < T) :
    affineLqrClosedLoopCtrl A B Q M R q r QT qT T α x₀ t +
        affineRiccatiFeedforward A B Q M R q r QT qT T t +
        affineRiccatiFeedback A B Q M R QT T t *ᵥ
          timeVaryingTrajectory A B x₀ (affineLqrClosedLoopCtrl A B Q M R q r QT qT T α x₀) t =
      (1 - α) • affineRiccatiFeedforward A B Q M R q r QT qT T t := by
  rw [timeVaryingTrajectory_affineLqrClosedLoopCtrl,
    affineLqrClosedLoopCtrl_of_lt _ _ _ _ _ _ _ _ _ _ _ _ ht, sub_smul, one_smul, neg_smul]
  abel

private lemma control_stationarity_eq {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m n ℝ) (R : Matrix m m ℝ)
    (r : m → ℝ) (V' : Matrix n n ℝ) (v' : n → ℝ) (x : n → ℝ) (u : m → ℝ) :
    r + M *ᵥ x + R *ᵥ u + Bᵀ *ᵥ (v' + V' *ᵥ (A *ᵥ x + B *ᵥ u)) =
      affineLqrQu B r v' + affineLqrQux A B M V' *ᵥ x + affineLqrQuu B R V' *ᵥ u := by
  rw [affineLqrQu_def, affineLqrQux_def, affineLqrQuu_def, mulVec_add, mulVec_add, mulVec_add,
    add_mulVec, add_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
  abel

private lemma grad_add_hess_mulVec_eq {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (M : Matrix m n ℝ)
    (R : Matrix m m ℝ) (q : n → ℝ) (r : m → ℝ) {V' : Matrix n n ℝ} (v' : n → ℝ)
    (hV' : V'.IsSymm) (x : n → ℝ) {u : m → ℝ}
    (hu : u = -affineLqrFeedforward B R r V' v' - affineLqrFeedback A B M R V' *ᵥ x) :
    affineRiccatiStepGrad A B M R q r V' v' + affineRiccatiStepHess A B Q M R V' *ᵥ x =
      q + Q *ᵥ x + Mᵀ *ᵥ u + Aᵀ *ᵥ (v' + V' *ᵥ (A *ᵥ x + B *ᵥ u)) := by
  have hkK : affineLqrFeedforward B R r V' v' + affineLqrFeedback A B M R V' *ᵥ x = -u := by
    rw [hu]; abel
  have hQuxT : (affineLqrQux A B M V')ᵀ = Mᵀ + Aᵀ * V' * B := by
    rw [affineLqrQux_def, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      hV'.eq, ← Matrix.mul_assoc]
  rw [affineRiccatiStepGrad_def, affineRiccatiStepHess_def, affineLqrQx_def, affineLqrQxx_def,
    sub_mulVec, add_mulVec, Matrix.mul_assoc (affineLqrQux A B M V')ᵀ,
    ← affineLqrFeedback_def A B M R V', ← mulVec_mulVec (M := (affineLqrQux A B M V')ᵀ),
    sub_add_sub_comm, ← mulVec_add, hkK, mulVec_neg, sub_neg_eq_add, hQuxT, add_mulVec]
  simp only [mulVec_add, mulVec_mulVec, Matrix.mul_assoc]; abel

private lemma affineLqrCost_zero_init_zero_ctrl {n m : Type*} [Fintype n] [Fintype m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ) (Q : ℕ → Matrix n n ℝ)
    (M : ℕ → Matrix m n ℝ) (R : ℕ → Matrix m m ℝ) (q : ℕ → n → ℝ) (r : ℕ → m → ℝ)
    (QT : Matrix n n ℝ) (qT : n → ℝ) (T : ℕ) :
    affineLqrCost A B Q M R q r QT qT T 0 0 = 0 := by
  have htraj0 : ∀ t, timeVaryingTrajectory A B 0 (0 : ℕ → m → ℝ) t = 0 := fun t ↦ by
    induction t with | zero => simp | succ t ih => simp [ih]
  rw [affineLqrCost_def]; simp [htraj0]

end PrivateHelpers

/-! ### Algebraic completion of squares and zero-initial scaled closed-loop cost -/

section CompletionOfSquares
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- **Single-step algebraic completion of squares** for time-varying affine LQR, assuming only
symmetry of `R` and `V'` and invertibility (`IsUnit`) of `Quu = R + Bᵀ V' B`. -/
theorem affineLqr_step_completion_of_squares (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (M : Matrix m n ℝ) {R : Matrix m m ℝ} (q : n → ℝ) (r : m → ℝ)
    {V' : Matrix n n ℝ} (v' : n → ℝ) (hR : R.IsSymm) (hV' : V'.IsSymm)
    (hQuu : IsUnit (affineLqrQuu B R V')) (x : n → ℝ) (u : m → ℝ) :
    affineQuadStageCost Q M R q r x u + affineQuadTerminalCost V' v' (A *ᵥ x + B *ᵥ u) =
      affineQuadTerminalCost (affineRiccatiStepHess A B Q M R V')
          (affineRiccatiStepGrad A B M R q r V' v') x -
        (1 / 2 : ℝ) * (affineLqrFeedforward B R r V' v' ⬝ᵥ
          (affineLqrQuu B R V' *ᵥ affineLqrFeedforward B R r V' v')) +
        (1 / 2 : ℝ) *
          ((u + affineLqrFeedforward B R r V' v' + affineLqrFeedback A B M R V' *ᵥ x) ⬝ᵥ
            (affineLqrQuu B R V' *ᵥ (u + affineLqrFeedforward B R r V' v' +
              affineLqrFeedback A B M R V' *ᵥ x))) := by
  let Quu := affineLqrQuu B R V'; let Qux := affineLqrQux A B M V'
  let k := affineLqrFeedforward B R r V' v'; let K := affineLqrFeedback A B M R V'
  have hQuu_symm : Quu.IsSymm := isSymm_affineLqrQuu B hR hV'
  have hk_eq : Quu *ᵥ k = affineLqrQu B r v' :=
    affineLqrQuu_mulVec_affineLqrFeedforward B r v' hQuu
  have hK_eq : Quu * K = Qux := affineLqrQuu_mul_affineLqrFeedback A B M hQuu
  have hKT_eq : Kᵀ * Quu = Quxᵀ := transpose_affineLqrFeedback_mul_affineLqrQuu A B M hR hV' hQuu
  have hKTSK : Kᵀ * Quu * K = Quxᵀ * Quu⁻¹ * Qux := by
    rw [hKT_eq]; dsimp only [K]; rw [affineLqrFeedback_def, ← Matrix.mul_assoc]
  have hKTSk : Kᵀ *ᵥ (Quu *ᵥ k) = Quxᵀ *ᵥ k := by rw [mulVec_mulVec, hKT_eq]
  have h3 : u ⬝ᵥ (Quu *ᵥ u) = u ⬝ᵥ (R *ᵥ u) + (B *ᵥ u) ⬝ᵥ (V' *ᵥ (B *ᵥ u)) := by
    dsimp only [Quu]
    rw [affineLqrQuu_def, add_mulVec, dotProduct_add, dotProduct_transpose_mul_mul_mulVec]
  have h4 : (K *ᵥ x) ⬝ᵥ (Quu *ᵥ (K *ᵥ x)) = x ⬝ᵥ ((Quxᵀ * Quu⁻¹ * Qux) *ᵥ x) := by
    rw [← hKTSK, dotProduct_transpose_mul_mul_mulVec]
  have h5 : u ⬝ᵥ (Quu *ᵥ k) = r ⬝ᵥ u + v' ⬝ᵥ (B *ᵥ u) := by
    rw [hk_eq, affineLqrQu_def, dotProduct_add, dotProduct_comm u r,
      dotProduct_mulVec_eq_transpose_dot B v' u, dotProduct_comm u (Bᵀ *ᵥ v')]
  have h6 : u ⬝ᵥ (Quu *ᵥ (K *ᵥ x)) = u ⬝ᵥ (M *ᵥ x) + (A *ᵥ x) ⬝ᵥ (V' *ᵥ (B *ᵥ u)) := by
    rw [mulVec_mulVec, hK_eq]; dsimp only [Qux]
    rw [affineLqrQux_def, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
      ← dotProduct_mulVec_eq_transpose_dot B (V' *ᵥ (A *ᵥ x)) u, dotProduct_comm (V' *ᵥ (A *ᵥ x)),
      hV'.dotProduct_mulVec_comm]
  have h7 : k ⬝ᵥ (Quu *ᵥ (K *ᵥ x)) = x ⬝ᵥ (Quxᵀ *ᵥ k) := by
    rw [← hKTSk, ← dotProduct_mulVec_eq_transpose_dot K (Quu *ᵥ k) x, dotProduct_comm (Quu *ᵥ k),
      hQuu_symm.dotProduct_mulVec_comm]
  have hQuu_exp :
      (u + k + K *ᵥ x) ⬝ᵥ (Quu *ᵥ (u + k + K *ᵥ x)) =
        u ⬝ᵥ (R *ᵥ u) + (B *ᵥ u) ⬝ᵥ (V' *ᵥ (B *ᵥ u)) + k ⬝ᵥ (Quu *ᵥ k) +
          x ⬝ᵥ ((Quxᵀ * Quu⁻¹ * Qux) *ᵥ x) + 2 * (r ⬝ᵥ u + v' ⬝ᵥ (B *ᵥ u) + u ⬝ᵥ (M *ᵥ x) +
            (A *ᵥ x) ⬝ᵥ (V' *ᵥ (B *ᵥ u)) + x ⬝ᵥ (Quxᵀ *ᵥ k)) := by
    rw [hQuu_symm.add_dotProduct_mulVec_add (u + k) (K *ᵥ x),
      hQuu_symm.add_dotProduct_mulVec_add u k, h3, h4, add_dotProduct, h5, h6, h7]; ring
  change _ = affineQuadTerminalCost (affineRiccatiStepHess A B Q M R V')
      (affineRiccatiStepGrad A B M R q r V' v') x - (1 / 2 : ℝ) * (k ⬝ᵥ (Quu *ᵥ k)) +
      (1 / 2 : ℝ) * ((u + k + K *ᵥ x) ⬝ᵥ (Quu *ᵥ (u + k + K *ᵥ x)))
  rw [affineQuadStageCost_def, affineQuadTerminalCost_def, hV'.add_dotProduct_mulVec_add,
    dotProduct_add, affineQuadTerminalCost_def, affineRiccatiStepGrad_def, affineLqrQx_def,
    affineRiccatiStepHess_def, affineLqrQxx_def, sub_dotProduct, add_dotProduct,
    dotProduct_comm (Aᵀ *ᵥ v') x, ← dotProduct_mulVec_eq_transpose_dot A v' x,
    dotProduct_comm (Quxᵀ *ᵥ k) x, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add,
    dotProduct_transpose_mul_mul_mulVec, hQuu_exp]
  ring

/-- **Finite-horizon completion of squares** for time-varying affine LQR under symmetry
(`Q_t.IsSymm`, `R_t.IsSymm`, `QT.IsSymm`) and invertibility (`∀ t < T, IsUnit (Quu t)`), without
assuming positive definiteness. -/
theorem affineLqrCost_eq_completion_of_squares
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} (M : ℕ → Matrix m n ℝ) {R : ℕ → Matrix m m ℝ}
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) {QT : Matrix n n ℝ} (qT : n → ℝ) (T : ℕ)
    (hQ : ∀ t < T, (Q t).IsSymm) (hR : ∀ t < T, (R t).IsSymm) (hQT : QT.IsSymm)
    (hQuu : ∀ t < T,
      IsUnit (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1))))
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    affineLqrCost A B Q M R q r QT qT T x₀ u =
      affineQuadTerminalCost (affineRiccatiHess A B Q M R QT T 0)
          (affineRiccatiGrad A B Q M R q r QT qT T 0) x₀ -
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range T,
          affineRiccatiFeedforward A B Q M R q r QT qT T t ⬝ᵥ
            (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1)) *ᵥ
              affineRiccatiFeedforward A B Q M R q r QT qT T t) +
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range T,
          (u t + affineRiccatiFeedforward A B Q M R q r QT qT T t +
              affineRiccatiFeedback A B Q M R QT T t *ᵥ
                timeVaryingTrajectory A B x₀ u t) ⬝ᵥ
            (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1)) *ᵥ
              (u t + affineRiccatiFeedforward A B Q M R q r QT qT T t +
                affineRiccatiFeedback A B Q M R QT T t *ᵥ
                  timeVaryingTrajectory A B x₀ u t)) := by
  let x := timeVaryingTrajectory A B x₀ u; let V := affineRiccatiHess A B Q M R QT T
  let v := affineRiccatiGrad A B Q M R q r QT qT T
  let k := affineRiccatiFeedforward A B Q M R q r QT qT T
  let K := affineRiccatiFeedback A B Q M R QT T
  let Quu := fun t ↦ affineLqrQuu (B t) (R t) (V (t + 1))
  have hVs := isSymm_affineRiccatiHess A B M T hQ hR hQT
  have hstep : ∀ t < T, affineQuadStageCost (Q t) (M t) (R t) (q t) (r t) (x t) (u t) =
      (affineQuadTerminalCost (V t) (v t) (x t) -
        affineQuadTerminalCost (V (t + 1)) (v (t + 1)) (x (t + 1))) -
        (1 / 2 : ℝ) * (k t ⬝ᵥ (Quu t *ᵥ k t)) +
        (1 / 2 : ℝ) * ((u t + k t + K t *ᵥ x t) ⬝ᵥ (Quu t *ᵥ (u t + k t + K t *ᵥ x t))) :=
    fun t ht ↦ by
      have hcomp := affineLqr_step_completion_of_squares (A t) (B t) (Q t) (M t) (q t) (r t)
        (v (t + 1)) (hR t ht) (hVs (t + 1)) (hQuu t ht) (x t) (u t)
      rw [← timeVaryingTrajectory_succ A B x₀ u t,
        (affineRiccatiHess_step_of_lt A B Q M R QT ht).symm,
        (affineRiccatiGrad_step_of_lt A B Q M R q r QT qT ht).symm,
        ← affineRiccatiFeedforward_def A B Q M R q r QT qT T t,
        ← affineRiccatiFeedback_def A B Q M R QT T t] at hcomp; linarith
  have htele : ∀ M_step : ℕ, (∑ t ∈ Finset.range M_step, (affineQuadTerminalCost (V t) (v t) (x t) -
      affineQuadTerminalCost (V (t + 1)) (v (t + 1)) (x (t + 1)))) =
      affineQuadTerminalCost (V 0) (v 0) (x 0) -
        affineQuadTerminalCost (V M_step) (v M_step) (x M_step) := fun M_step ↦ by
    induction M_step with | zero => simp | succ M_step ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum :
      (∑ t ∈ Finset.range T, affineQuadStageCost (Q t) (M t) (R t) (q t) (r t) (x t) (u t)) =
      (∑ t ∈ Finset.range T, (affineQuadTerminalCost (V t) (v t) (x t) -
        affineQuadTerminalCost (V (t + 1)) (v (t + 1)) (x (t + 1)))) -
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range T, k t ⬝ᵥ (Quu t *ᵥ k t) +
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range T,
          (u t + k t + K t *ᵥ x t) ⬝ᵥ (Quu t *ᵥ (u t + k t + K t *ᵥ x t)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t ht ↦ hstep t (Finset.mem_range.mp ht)
  have hx0 : x 0 = x₀ := timeVaryingTrajectory_zero A B x₀ u
  rw [affineLqrCost_def]
  change (∑ t ∈ Finset.range T, affineQuadStageCost (Q t) (M t) (R t) (q t) (r t) (x t) (u t)) +
      affineQuadTerminalCost QT qT (x T) = _
  rw [hsum, htele T, hx0]; dsimp only [V, v, k, K, Quu]
  rw [affineRiccatiHess_T, affineRiccatiGrad_T]; ring

/-- **Zero-initial scaled closed-loop cost formula** (in terms of `k_t`): from `x₀ = 0` with
closed-loop control `u_t = -α • k_t - K_t *ᵥ x_t`, the cost equals
`-(α - α ^ 2 / 2) * ∑ t ∈ Finset.range T, k_t ⬝ᵥ (Quu_t *ᵥ k_t)`, without `PosDef`. -/
theorem affineLqrCost_closedLoop_zero_eq
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} (M : ℕ → Matrix m n ℝ) {R : ℕ → Matrix m m ℝ}
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) {QT : Matrix n n ℝ} (qT : n → ℝ) (T : ℕ)
    (hQ : ∀ t < T, (Q t).IsSymm) (hR : ∀ t < T, (R t).IsSymm) (hQT : QT.IsSymm)
    (hQuu : ∀ t < T,
      IsUnit (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1))))
    (α : ℝ) :
    affineLqrCost A B Q M R q r QT qT T 0
        (affineLqrClosedLoopCtrl A B Q M R q r QT qT T α 0) =
      -(α - α ^ 2 / 2) * ∑ t ∈ Finset.range T,
        affineRiccatiFeedforward A B Q M R q r QT qT T t ⬝ᵥ
          (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1)) *ᵥ
            affineRiccatiFeedforward A B Q M R q r QT qT T t) := by
  rw [affineLqrCost_eq_completion_of_squares A B M q r qT T hQ hR hQT hQuu 0
    (affineLqrClosedLoopCtrl A B Q M R q r QT qT T α 0), affineQuadTerminalCost_zero, zero_sub]
  have hres (t : ℕ) (ht : t ∈ Finset.range T) :
      (affineLqrClosedLoopCtrl A B Q M R q r QT qT T α 0 t +
          affineRiccatiFeedforward A B Q M R q r QT qT T t +
          affineRiccatiFeedback A B Q M R QT T t *ᵥ timeVaryingTrajectory A B 0
            (affineLqrClosedLoopCtrl A B Q M R q r QT qT T α 0) t) ⬝ᵥ
        (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1)) *ᵥ
          (affineLqrClosedLoopCtrl A B Q M R q r QT qT T α 0 t +
            affineRiccatiFeedforward A B Q M R q r QT qT T t +
            affineRiccatiFeedback A B Q M R QT T t *ᵥ timeVaryingTrajectory A B 0
              (affineLqrClosedLoopCtrl A B Q M R q r QT qT T α 0) t)) =
      (1 - α) ^ 2 * (affineRiccatiFeedforward A B Q M R q r QT qT T t ⬝ᵥ
        (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1)) *ᵥ
          affineRiccatiFeedforward A B Q M R q r QT qT T t)) := by
    rw [closedLoop_res_eq A B Q M R q r QT qT T α 0 (Finset.mem_range.mp ht),
      mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  rw [Finset.sum_congr rfl hres, ← Finset.mul_sum]; ring

/-- **Zero-initial scaled closed-loop cost formula** (in terms of `Qu_t`): from `x₀ = 0` with
closed-loop control `u_t = -α • k_t - K_t *ᵥ x_t`, the cost equals
`-(α - α ^ 2 / 2) * ∑ t ∈ Finset.range T, Qu_t ⬝ᵥ (Quu_t⁻¹ *ᵥ Qu_t)`. -/
theorem affineLqrCost_closedLoop_zero_eq_qu
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} (M : ℕ → Matrix m n ℝ) {R : ℕ → Matrix m m ℝ}
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) {QT : Matrix n n ℝ} (qT : n → ℝ) (T : ℕ)
    (hQ : ∀ t < T, (Q t).IsSymm) (hR : ∀ t < T, (R t).IsSymm) (hQT : QT.IsSymm)
    (hQuu : ∀ t < T,
      IsUnit (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1))))
    (α : ℝ) :
    affineLqrCost A B Q M R q r QT qT T 0
        (affineLqrClosedLoopCtrl A B Q M R q r QT qT T α 0) =
      -(α - α ^ 2 / 2) * ∑ t ∈ Finset.range T,
        affineLqrQu (B t) (r t) (affineRiccatiGrad A B Q M R q r QT qT T (t + 1)) ⬝ᵥ
          ((affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1)))⁻¹ *ᵥ
            affineLqrQu (B t) (r t) (affineRiccatiGrad A B Q M R q r QT qT T (t + 1))) := by
  rw [affineLqrCost_closedLoop_zero_eq A B M q r qT T hQ hR hQT hQuu α]
  congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [affineRiccatiFeedforward_def,
    affineLqrQuu_mulVec_affineLqrFeedforward (B t) (r t) _ (hQuu t (Finset.mem_range.mp ht)),
    affineLqrFeedforward_def, dotProduct_comm]

end CompletionOfSquares

/-! ### KKT stationarity, primal-dual uniqueness, and linear-quadratic identity -/

section KKTStationarity
variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- **KKT stationarity** of the `α = 1` closed-loop trajectory and costates
`λ_t = -(v_t + V_t *ᵥ x_t)` under symmetry and invertibility of `Quu t` alone. -/
theorem affineLqrClosedLoop_kkt_stationarity
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} (M : ℕ → Matrix m n ℝ) {R : ℕ → Matrix m m ℝ}
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) {QT : Matrix n n ℝ} (qT : n → ℝ) (T : ℕ)
    (hQ : ∀ t < T, (Q t).IsSymm) (hR : ∀ t < T, (R t).IsSymm) (hQT : QT.IsSymm)
    (hQuu : ∀ t < T,
      IsUnit (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1))))
    (x₀ : n → ℝ) :
    let x := affineLqrClosedLoopTraj A B Q M R q r QT qT T 1 x₀
    let u := affineLqrClosedLoopCtrl A B Q M R q r QT qT T 1 x₀
    let lam := fun t ↦ -(affineRiccatiGrad A B Q M R q r QT qT T t +
      affineRiccatiHess A B Q M R QT T t *ᵥ x t)
    (x 0 = x₀ ∧ ∀ t < T, x (t + 1) = A t *ᵥ x t + B t *ᵥ u t) ∧
      qT + QT *ᵥ x T + lam T = 0 ∧
      (∀ t < T, q t + Q t *ᵥ x t + (M t)ᵀ *ᵥ u t + lam t - (A t)ᵀ *ᵥ lam (t + 1) = 0) ∧
      (∀ t < T, r t + M t *ᵥ x t + R t *ᵥ u t - (B t)ᵀ *ᵥ lam (t + 1) = 0) := by
  intro x u lam
  have hVs := isSymm_affineRiccatiHess A B M T hQ hR hQT
  have hprimal : x 0 = x₀ ∧ ∀ t < T, x (t + 1) = A t *ᵥ x t + B t *ᵥ u t := by
    refine ⟨affineLqrClosedLoopTraj_zero .., fun t ht ↦ ?_⟩; dsimp only [x, u]
    rw [affineLqrClosedLoopTraj_succ]
    simp only [ht, ↓reduceIte, affineLqrClosedLoopCtrl_of_lt _ _ _ _ _ _ _ _ _ _ _ _ ht]
  have hu_eq : ∀ t < T,
      u t = -affineLqrFeedforward (B t) (R t) (r t)
            (affineRiccatiHess A B Q M R QT T (t + 1))
            (affineRiccatiGrad A B Q M R q r QT qT T (t + 1)) -
          affineLqrFeedback (A t) (B t) (M t) (R t)
            (affineRiccatiHess A B Q M R QT T (t + 1)) *ᵥ x t := fun t ht ↦ by
    dsimp only [u, x]
    rw [affineLqrClosedLoopCtrl_of_lt _ _ _ _ _ _ _ _ _ _ _ _ ht, neg_smul, one_smul,
      affineRiccatiFeedforward_def, affineRiccatiFeedback_def]
  have hT : qT + QT *ᵥ x T + lam T = 0 := by
    dsimp only [lam]; rw [affineRiccatiGrad_T, affineRiccatiHess_T]; abel
  have hctrl : ∀ t < T, r t + M t *ᵥ x t + R t *ᵥ u t - (B t)ᵀ *ᵥ lam (t + 1) = 0 := by
    intro t ht; dsimp only [lam]
    rw [mulVec_neg, sub_neg_eq_add, hprimal.2 t ht,
      control_stationarity_eq (A t) (B t) (M t) (R t) (r t) _ _ (x t) (u t), hu_eq t ht,
      mulVec_sub, mulVec_neg, mulVec_mulVec,
      affineLqrQuu_mulVec_affineLqrFeedforward (B t) (r t) _ (hQuu t ht),
      affineLqrQuu_mul_affineLqrFeedback (A t) (B t) (M t) (hQuu t ht)]
    abel
  have hadj : ∀ t < T,
      q t + Q t *ᵥ x t + (M t)ᵀ *ᵥ u t + lam t - (A t)ᵀ *ᵥ lam (t + 1) = 0 := by
    intro t ht
    have hgrad := grad_add_hess_mulVec_eq (A t) (B t) (Q t) (M t) (R t) (q t) (r t)
      (affineRiccatiGrad A B Q M R q r QT qT T (t + 1)) (hVs (t + 1)) (x t) (hu_eq t ht)
    rw [← affineRiccatiGrad_step_of_lt A B Q M R q r QT qT ht,
      ← affineRiccatiHess_step_of_lt A B Q M R QT ht, ← hprimal.2 t ht] at hgrad
    dsimp only [lam]; rw [mulVec_neg, sub_neg_eq_add, hgrad]; abel
  exact ⟨hprimal, hT, hadj, hctrl⟩

/-- **Primal-dual KKT uniqueness**: when every `Quu t` (`t < T`) is invertible and `Q_t, R_t, QT`
are symmetric, any primal-dual triple `(x, u, lam)` satisfying the KKT system coincides with the
`α = 1` closed-loop trajectory, control, and costates `-(v_t + V_t *ᵥ x_t)`. -/
theorem affineLqrClosedLoop_kkt_unique
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} (M : ℕ → Matrix m n ℝ) {R : ℕ → Matrix m m ℝ}
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) {QT : Matrix n n ℝ} (qT : n → ℝ) (T : ℕ)
    (hQ : ∀ t < T, (Q t).IsSymm) (hR : ∀ t < T, (R t).IsSymm) (hQT : QT.IsSymm)
    (hQuu : ∀ t < T,
      IsUnit (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1))))
    (x₀ : n → ℝ) {x : ℕ → n → ℝ} {u : ℕ → m → ℝ} {lam : ℕ → n → ℝ}
    (hx₀ : x 0 = x₀) (hdyn : ∀ t < T, x (t + 1) = A t *ᵥ x t + B t *ᵥ u t)
    (hT : qT + QT *ᵥ x T + lam T = 0)
    (hadj : ∀ t < T, q t + Q t *ᵥ x t + (M t)ᵀ *ᵥ u t + lam t - (A t)ᵀ *ᵥ lam (t + 1) = 0)
    (hctrl : ∀ t < T, r t + M t *ᵥ x t + R t *ᵥ u t - (B t)ᵀ *ᵥ lam (t + 1) = 0) :
    (∀ t ≤ T, x t = affineLqrClosedLoopTraj A B Q M R q r QT qT T 1 x₀ t) ∧
      (∀ t < T, u t = affineLqrClosedLoopCtrl A B Q M R q r QT qT T 1 x₀ t) ∧
      (∀ t ≤ T, lam t = -(affineRiccatiGrad A B Q M R q r QT qT T t +
        affineRiccatiHess A B Q M R QT T t *ᵥ
          affineLqrClosedLoopTraj A B Q M R q r QT qT T 1 x₀ t)) := by
  let V := affineRiccatiHess A B Q M R QT T; let v := affineRiccatiGrad A B Q M R q r QT qT T
  let k := affineRiccatiFeedforward A B Q M R q r QT qT T
  let K := affineRiccatiFeedback A B Q M R QT T
  have hVs := isSymm_affineRiccatiHess A B M T hQ hR hQT
  have hback : ∀ d ≤ T, lam (T - d) = -(v (T - d) + V (T - d) *ᵥ x (T - d)) ∧
      ∀ s, T - d ≤ s → s < T → u s = -k s - K s *ᵥ x s := fun d hd ↦ by
    induction d with
    | zero =>
      rw [Nat.sub_zero]
      refine ⟨?_, fun s hs1 hs2 ↦ absurd hs1 (not_le_of_gt hs2)⟩
      simpa [v, V, affineRiccatiGrad_T, affineRiccatiHess_T] using eq_neg_of_add_eq_zero_right hT
    | succ d ih =>
      obtain ⟨ihlam, ihu⟩ := ih (Nat.le_of_succ_le hd)
      set t := T - (d + 1)
      have ht : t < T := by omega
      have ht1 : t + 1 = T - d := by omega
      rw [← ht1] at ihlam; have hctrl_t := hctrl t ht
      rw [ihlam, hdyn t ht, mulVec_neg, sub_neg_eq_add,
        control_stationarity_eq (A t) (B t) (M t) (R t) (r t) (V (t + 1)) (v (t + 1))
          (x t) (u t)] at hctrl_t
      have hQuu_u : affineLqrQuu (B t) (R t) (V (t + 1)) *ᵥ u t =
          -(affineLqrQu (B t) (r t) (v (t + 1)) +
            affineLqrQux (A t) (B t) (M t) (V (t + 1)) *ᵥ x t) :=
        eq_neg_of_add_eq_zero_right hctrl_t
      have hu_t : u t = -k t - K t *ᵥ x t := by
        have hinv := congrArg ((affineLqrQuu (B t) (R t) (V (t + 1)))⁻¹ *ᵥ ·) hQuu_u
        rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (hQuu t ht)),
          one_mulVec, mulVec_neg, mulVec_add, mulVec_mulVec] at hinv
        dsimp only [k, K]
        rw [hinv, affineRiccatiFeedforward_def, affineRiccatiFeedback_def,
          affineLqrFeedforward_def, affineLqrFeedback_def]
        abel
      have hgrad := grad_add_hess_mulVec_eq (A t) (B t) (Q t) (M t) (R t) (q t) (r t)
        (v (t + 1)) (hVs (t + 1)) (x t) (by
          simpa [k, K, affineRiccatiFeedforward_def, affineRiccatiFeedback_def] using hu_t)
      rw [← affineRiccatiGrad_step_of_lt A B Q M R q r QT qT ht,
        ← affineRiccatiHess_step_of_lt A B Q M R QT ht, ← hdyn t ht] at hgrad
      have hadj_t := hadj t ht
      dsimp only [v, V] at hgrad ihlam
      rw [ihlam, mulVec_neg, sub_neg_eq_add, add_right_comm _ (lam t), ← hgrad] at hadj_t
      refine ⟨by simpa only [v, V] using eq_neg_of_add_eq_zero_right hadj_t,
        fun s hs1 hs2 ↦ ?_⟩
      rcases eq_or_lt_of_le hs1 with rfl | hlt
      · exact hu_t
      · exact ihu s (by omega) hs2
  have hlam_all : ∀ t ≤ T, lam t = -(v t + V t *ᵥ x t) := fun t ht ↦ by
    have := (hback (T - t) (Nat.sub_le T t)).1; rwa [Nat.sub_sub_self ht] at this
  have hu_all : ∀ t < T, u t = -k t - K t *ᵥ x t := fun t ht ↦ (hback T le_rfl).2 t (by omega) ht
  have hx_eq : ∀ t ≤ T, x t = affineLqrClosedLoopTraj A B Q M R q r QT qT T 1 x₀ t := by
    intro t ht; induction t with
    | zero => simpa using hx₀
    | succ t ih =>
      have ht_lt : t < T := Nat.lt_of_succ_le ht
      rw [hdyn t ht_lt, hu_all t ht_lt, ih (Nat.le_of_lt ht_lt), affineLqrClosedLoopTraj_succ]
      simp only [k, K, ht_lt, ↓reduceIte, neg_smul, one_smul]
  refine ⟨hx_eq, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hu_all t ht, hx_eq t (Nat.le_of_lt ht),
      affineLqrClosedLoopCtrl_of_lt _ _ _ _ _ _ _ _ _ _ _ _ ht, neg_smul, one_smul]
  · rw [hlam_all t ht, hx_eq t ht]

/-- **Zero-initial linear-quadratic identity**: at `x₀ = 0` and `α = 1`, the linear cost term
along the closed-loop trajectory `(x, u)` equals minus twice the quadratic Hessian form along
`(x, u)` (assuming only symmetry and invertibility of `Quu t`). -/
theorem affineLqr_zero_init_linear_term_eq_neg_quad
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} (M : ℕ → Matrix m n ℝ) {R : ℕ → Matrix m m ℝ}
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) {QT : Matrix n n ℝ} (qT : n → ℝ) (T : ℕ)
    (hQ : ∀ t < T, (Q t).IsSymm) (hR : ∀ t < T, (R t).IsSymm) (hQT : QT.IsSymm)
    (hQuu : ∀ t < T,
      IsUnit (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1)))) :
    let x := affineLqrClosedLoopTraj A B Q M R q r QT qT T 1 0
    let u := affineLqrClosedLoopCtrl A B Q M R q r QT qT T 1 0
    (∑ t ∈ Finset.range T, (q t ⬝ᵥ x t + r t ⬝ᵥ u t)) + qT ⬝ᵥ x T =
      -2 * affineLqrCost A B Q M R (fun _ ↦ 0) (fun _ ↦ 0) QT 0 T 0 u := by
  intro x u
  have h1 := affineLqrCost_closedLoop_zero_eq A B M q r qT T hQ hR hQT hQuu 1
  have hm1 := affineLqrCost_closedLoop_zero_eq A B M q r qT T hQ hR hQT hQuu (-1)
  have htraj_pos : ∀ t, timeVaryingTrajectory A B 0 u t = x t :=
    timeVaryingTrajectory_affineLqrClosedLoopCtrl A B Q M R q r QT qT T 1 0
  have hu_neg : affineLqrClosedLoopCtrl A B Q M R q r QT qT T (-1) 0 = (-1 : ℝ) • u :=
    funext fun t ↦ affineLqrClosedLoopCtrl_zero_init_smul A B Q M R q r QT qT T (-1) t
  let L : ℝ := (∑ t ∈ Finset.range T, (q t ⬝ᵥ x t + r t ⬝ᵥ u t)) + qT ⬝ᵥ x T
  let H : ℝ := affineLqrCost A B Q M R (fun _ ↦ 0) (fun _ ↦ 0) QT 0 T 0 u
  have hsplit : ∀ s : ℝ,
      affineLqrCost A B Q M R q r QT qT T 0 (s • u) = s * L + s ^ 2 * H := fun s ↦ by
    have htr : ∀ t, timeVaryingTrajectory A B 0 (s • u) t = s • x t := fun t ↦ by
      rw [← smul_zero s, timeVaryingTrajectory_smul, htraj_pos]
    rw [affineLqrCost_def]
    simp only [htr, Pi.smul_apply, affineQuadStageCost_def, affineQuadTerminalCost_def,
      dotProduct_smul, mulVec_smul, smul_dotProduct, smul_eq_mul]
    have hH_exp : H = (∑ t ∈ Finset.range T, ((1 / 2 : ℝ) * (x t ⬝ᵥ (Q t *ᵥ x t)) +
        u t ⬝ᵥ (M t *ᵥ x t) + (1 / 2 : ℝ) * (u t ⬝ᵥ (R t *ᵥ u t)))) +
        (1 / 2 : ℝ) * (x T ⬝ᵥ (QT *ᵥ x T)) := by
      dsimp only [H]; rw [affineLqrCost_def]
      simp only [htraj_pos, affineQuadStageCost_def, affineQuadTerminalCost_def,
        zero_dotProduct, zero_add]
    have hsum_eq : (∑ t ∈ Finset.range T, (s * (q t ⬝ᵥ x t) + s * (r t ⬝ᵥ u t) +
          (1 / 2 : ℝ) * (s * (s * (x t ⬝ᵥ (Q t *ᵥ x t)))) +
          s * (s * (u t ⬝ᵥ (M t *ᵥ x t))) + (1 / 2 : ℝ) * (s * (s * (u t ⬝ᵥ (R t *ᵥ u t)))))) =
        s * (∑ t ∈ Finset.range T, (q t ⬝ᵥ x t + r t ⬝ᵥ u t)) +
          s ^ 2 * ∑ t ∈ Finset.range T, ((1 / 2 : ℝ) * (x t ⬝ᵥ (Q t *ᵥ x t)) +
            u t ⬝ᵥ (M t *ᵥ x t) + (1 / 2 : ℝ) * (u t ⬝ᵥ (R t *ᵥ u t))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hH_exp, hsum_eq]; dsimp only [L]; ring
  have h1' : L + H = affineLqrCost A B Q M R q r QT qT T 0 u := by simpa using (hsplit 1).symm
  have hm1' : -L + H = affineLqrCost A B Q M R q r QT qT T 0 ((-1 : ℝ) • u) := by
    rw [hsplit (-1)]; ring
  change L = -2 * H; rw [← hu_neg] at hm1'
  change affineLqrCost A B Q M R q r QT qT T 0 u = _ at h1; linarith

end KKTStationarity

/-! ### Stagewise convexity backward induction, global optimality, and uniqueness -/

section ConvexityAndOptimality
variable {n m : Type*} [Fintype n]

/-- Single-step positive definiteness of `Quu = R + Bᵀ V' B` when `R.PosDef` and `V'.PosSemidef`.
-/
theorem posDef_affineLqrQuu_step (B : Matrix n m ℝ) {R : Matrix m m ℝ} {V' : Matrix n n ℝ}
    (hR : R.PosDef) (hV' : V'.PosSemidef) : (affineLqrQuu B R V').PosDef := by
  rw [affineLqrQuu_def]; exact hR.add_posSemidef (posSemidef_transpose_mul_mul B hV')

variable [Fintype m]

private lemma posSemidef_stage_conv_of_zero_cross
    {Q : ℕ → Matrix n n ℝ} {M : ℕ → Matrix m n ℝ} {R : ℕ → Matrix m m ℝ} (T : ℕ)
    (hM : ∀ s < T, M s = 0) (hQ : ∀ s < T, (Q s).PosSemidef) (hR : ∀ s < T, (R s).PosDef) :
    ∀ s < T, ∀ (x : n → ℝ) (u : m → ℝ),
      0 ≤ x ⬝ᵥ (Q s *ᵥ x) + 2 * (u ⬝ᵥ (M s *ᵥ x)) + u ⬝ᵥ (R s *ᵥ u) := by
  intro s hs x u
  rw [hM s hs, zero_mulVec, dotProduct_zero, mul_zero, add_zero]
  exact add_nonneg (posSemidef_quad_nonneg (hQ s hs) x)
    (posSemidef_quad_nonneg (hR s hs).posSemidef u)

variable [DecidableEq m]

/-- Single-step backward preservation of positive semidefiniteness under `R.PosDef`,
`V'.PosSemidef`, symmetry of `Q`, and joint stagewise convexity. -/
theorem posSemidef_affineRiccatiStepHess (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} (M : Matrix m n ℝ) {R : Matrix m m ℝ} {V' : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.PosDef) (hV' : V'.PosSemidef)
    (hconv : ∀ (x : n → ℝ) (u : m → ℝ),
      0 ≤ x ⬝ᵥ (Q *ᵥ x) + 2 * (u ⬝ᵥ (M *ᵥ x)) + u ⬝ᵥ (R *ᵥ u)) :
    (affineRiccatiStepHess A B Q M R V').PosSemidef := by
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hV'symm : V'.IsSymm := hV'.isHermitian.isSymm
  have hQuu_unit : IsUnit (affineLqrQuu B R V') := (posDef_affineLqrQuu_step B hR hV').isUnit
  refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
    (isSymm_affineRiccatiStepHess A B M hQ hRsymm hV'symm) fun x ↦ ?_
  let u : m → ℝ := -(affineLqrFeedback A B M R V' *ᵥ x)
  have hcomp := affineLqr_step_completion_of_squares A B Q M 0 0 0 hRsymm hV'symm hQuu_unit x u
  simp only [affineLqrFeedforward_zero, affineRiccatiStepGrad_zero, affineQuadTerminalCost_def,
    zero_dotProduct, zero_add, mul_zero, sub_zero, add_zero] at hcomp
  have hres : u + affineLqrFeedback A B M R V' *ᵥ x = 0 := by simp [u]
  rw [hres, mulVec_zero, dotProduct_zero, mul_zero, add_zero] at hcomp
  have hstage_nn : 0 ≤ affineQuadStageCost Q M R 0 0 x u := by
    rw [affineQuadStageCost_def]; simp only [zero_dotProduct, zero_add]; linarith [hconv x u]
  have hnext_nn : 0 ≤ (1 / 2 : ℝ) * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (V' *ᵥ (A *ᵥ x + B *ᵥ u))) :=
    mul_nonneg (by norm_num) (posSemidef_quad_nonneg hV' _)
  linarith [hcomp, hstage_nn, hnext_nn]

/-- **Backward positivity induction**: every backward Riccati Hessian `V_t` is positive
semidefinite under `Q_t.IsSymm`, `R_t.PosDef`, `QT.PosSemidef`, and joint stagewise convexity. -/
theorem posSemidef_affineRiccatiHess (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} (M : ℕ → Matrix m n ℝ) {R : ℕ → Matrix m m ℝ} {QT : Matrix n n ℝ}
    (T : ℕ) (hQ : ∀ s < T, (Q s).IsSymm) (hR : ∀ s < T, (R s).PosDef) (hQT : QT.PosSemidef)
    (hconv : ∀ s < T, ∀ (x : n → ℝ) (u : m → ℝ),
      0 ≤ x ⬝ᵥ (Q s *ᵥ x) + 2 * (u ⬝ᵥ (M s *ᵥ x)) + u ⬝ᵥ (R s *ᵥ u))
    (t : ℕ) : (affineRiccatiHess A B Q M R QT T t).PosSemidef := by
  have hback : ∀ d ≤ T, ∀ s, T - s = d →
      (affineRiccatiHess A B Q M R QT T s).PosSemidef := fun d hd ↦ by
    induction d with
    | zero => intro s hs; rw [affineRiccatiHess_of_le A B Q M R QT (by omega)]; exact hQT
    | succ k ih =>
      intro s hs; have hsT : s < T := by omega
      rw [affineRiccatiHess_step_of_lt A B Q M R QT hsT]
      exact posSemidef_affineRiccatiStepHess (A s) (B s) (M s) (hQ s hsT) (hR s hsT)
        (ih (Nat.le_of_succ_le hd) (s + 1) (by omega)) (hconv s hsT)
  exact hback (T - t) (Nat.sub_le T t) t rfl

/-- **Positive definiteness of control Hessians**: for every `t < T`, `Quu t` is positive definite
(and hence invertible) under `Q_t.IsSymm`, `R_t.PosDef`, `QT.PosSemidef`, and joint stagewise
convexity. -/
theorem posDef_affineLqrQuu (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} (M : ℕ → Matrix m n ℝ) {R : ℕ → Matrix m m ℝ} {QT : Matrix n n ℝ}
    (T : ℕ) (hQ : ∀ s < T, (Q s).IsSymm) (hR : ∀ s < T, (R s).PosDef) (hQT : QT.PosSemidef)
    (hconv : ∀ s < T, ∀ (x : n → ℝ) (u : m → ℝ),
      0 ≤ x ⬝ᵥ (Q s *ᵥ x) + 2 * (u ⬝ᵥ (M s *ᵥ x)) + u ⬝ᵥ (R s *ᵥ u))
    {t : ℕ} (ht : t < T) :
    (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1))).PosDef :=
  posDef_affineLqrQuu_step (B t) (hR t ht)
    (posSemidef_affineRiccatiHess A B M T hQ hR hQT hconv (t + 1))

/-- Specialized `M_t = 0` backward positivity: `(affineRiccatiHess ... T t).PosSemidef` when
`M s = 0`, `(Q s).PosSemidef`, `(R s).PosDef` (`s < T`), and `QT.PosSemidef`. -/
theorem posSemidef_affineRiccatiHess_of_zero_cross (A : ℕ → Matrix n n ℝ)
    (B : ℕ → Matrix n m ℝ) {Q : ℕ → Matrix n n ℝ} {M : ℕ → Matrix m n ℝ}
    {R : ℕ → Matrix m m ℝ} {QT : Matrix n n ℝ} (T : ℕ)
    (hM : ∀ s < T, M s = 0) (hQ : ∀ s < T, (Q s).PosSemidef) (hR : ∀ s < T, (R s).PosDef)
    (hQT : QT.PosSemidef) (t : ℕ) : (affineRiccatiHess A B Q M R QT T t).PosSemidef :=
  posSemidef_affineRiccatiHess A B M T (fun s hs ↦ (hQ s hs).isHermitian.isSymm) hR hQT
    (posSemidef_stage_conv_of_zero_cross T hM hQ hR) t

/-- Specialized `M_t = 0` control-Hessian positive definiteness: `(Quu t).PosDef` when
`M s = 0`, `(Q s).PosSemidef`, `(R s).PosDef` (`s < T`), and `QT.PosSemidef`. -/
theorem posDef_affineLqrQuu_of_zero_cross (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} {M : ℕ → Matrix m n ℝ} {R : ℕ → Matrix m m ℝ}
    {QT : Matrix n n ℝ} (T : ℕ) (hM : ∀ s < T, M s = 0) (hQ : ∀ s < T, (Q s).PosSemidef)
    (hR : ∀ s < T, (R s).PosDef) (hQT : QT.PosSemidef) {t : ℕ} (ht : t < T) :
    (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1))).PosDef :=
  posDef_affineLqrQuu A B M T (fun s hs ↦ (hQ s hs).isHermitian.isSymm) hR hQT
    (posSemidef_stage_conv_of_zero_cross T hM hQ hR) ht

/-- Exact optimal finite-horizon cost attained by `affineLqrClosedLoopCtrl ... T 1 x₀`. -/
theorem affineLqrCost_closedLoop_one_eq
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} (M : ℕ → Matrix m n ℝ) {R : ℕ → Matrix m m ℝ}
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) {QT : Matrix n n ℝ} (qT : n → ℝ) (T : ℕ)
    (hQ : ∀ s < T, (Q s).IsSymm) (hR : ∀ s < T, (R s).PosDef) (hQT : QT.PosSemidef)
    (hconv : ∀ s < T, ∀ (x : n → ℝ) (u : m → ℝ),
      0 ≤ x ⬝ᵥ (Q s *ᵥ x) + 2 * (u ⬝ᵥ (M s *ᵥ x)) + u ⬝ᵥ (R s *ᵥ u))
    (x₀ : n → ℝ) :
    affineLqrCost A B Q M R q r QT qT T x₀
        (affineLqrClosedLoopCtrl A B Q M R q r QT qT T 1 x₀) =
      affineQuadTerminalCost (affineRiccatiHess A B Q M R QT T 0)
          (affineRiccatiGrad A B Q M R q r QT qT T 0) x₀ -
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range T,
          affineRiccatiFeedforward A B Q M R q r QT qT T t ⬝ᵥ
            (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1)) *ᵥ
              affineRiccatiFeedforward A B Q M R q r QT qT T t) := by
  have hQuu_unit : ∀ t < T,
      IsUnit (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1))) :=
    fun t ht ↦ (posDef_affineLqrQuu A B M T hQ hR hQT hconv ht).isUnit
  rw [affineLqrCost_eq_completion_of_squares A B M q r qT T hQ
    (fun s hs ↦ (hR s hs).isHermitian.isSymm) hQT.isHermitian.isSymm hQuu_unit x₀
    (affineLqrClosedLoopCtrl A B Q M R q r QT qT T 1 x₀), add_eq_left, mul_eq_zero]
  right; exact Finset.sum_eq_zero fun t ht ↦ by
    rw [closedLoop_res_eq A B Q M R q r QT qT T 1 x₀ (Finset.mem_range.mp ht),
      sub_self, zero_smul, mulVec_zero, dotProduct_zero]

/-- **Global optimality of affine LQR feedback**: under `Q_t.IsSymm`, `R_t.PosDef`,
`QT.PosSemidef`, and joint stagewise convexity, `affineLqrClosedLoopCtrl ... T 1 x₀` minimizes
`affineLqrCost` over all control sequences `u : ℕ → m → ℝ`. -/
theorem affineLqrCost_closedLoop_one_le
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} (M : ℕ → Matrix m n ℝ) {R : ℕ → Matrix m m ℝ}
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) {QT : Matrix n n ℝ} (qT : n → ℝ) (T : ℕ)
    (hQ : ∀ s < T, (Q s).IsSymm) (hR : ∀ s < T, (R s).PosDef) (hQT : QT.PosSemidef)
    (hconv : ∀ s < T, ∀ (x : n → ℝ) (u : m → ℝ),
      0 ≤ x ⬝ᵥ (Q s *ᵥ x) + 2 * (u ⬝ᵥ (M s *ᵥ x)) + u ⬝ᵥ (R s *ᵥ u))
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    affineLqrCost A B Q M R q r QT qT T x₀
        (affineLqrClosedLoopCtrl A B Q M R q r QT qT T 1 x₀) ≤
      affineLqrCost A B Q M R q r QT qT T x₀ u := by
  have hQuu_pd : ∀ t < T,
      (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1))).PosDef :=
    fun t ht ↦ posDef_affineLqrQuu A B M T hQ hR hQT hconv ht
  rw [affineLqrCost_closedLoop_one_eq A B M q r qT T hQ hR hQT hconv x₀,
    affineLqrCost_eq_completion_of_squares A B M q r qT T hQ
      (fun s hs ↦ (hR s hs).isHermitian.isSymm) hQT.isHermitian.isSymm
      (fun t ht ↦ (hQuu_pd t ht).isUnit) x₀ u]
  exact le_add_of_nonneg_right <| mul_nonneg (by norm_num) <|
    Finset.sum_nonneg fun t ht ↦
      posSemidef_quad_nonneg (hQuu_pd t (Finset.mem_range.mp ht)).posSemidef _

/-- **Uniqueness of the finite-horizon affine LQR optimal control**: equality of costs holds if and
only if `u t` agrees with `affineLqrClosedLoopCtrl ... T 1 x₀ t` for all `t < T`. -/
theorem affineLqrCost_eq_optimal_iff
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    {Q : ℕ → Matrix n n ℝ} (M : ℕ → Matrix m n ℝ) {R : ℕ → Matrix m m ℝ}
    (q : ℕ → n → ℝ) (r : ℕ → m → ℝ) {QT : Matrix n n ℝ} (qT : n → ℝ) (T : ℕ)
    (hQ : ∀ s < T, (Q s).IsSymm) (hR : ∀ s < T, (R s).PosDef) (hQT : QT.PosSemidef)
    (hconv : ∀ s < T, ∀ (x : n → ℝ) (u : m → ℝ),
      0 ≤ x ⬝ᵥ (Q s *ᵥ x) + 2 * (u ⬝ᵥ (M s *ᵥ x)) + u ⬝ᵥ (R s *ᵥ u))
    (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    affineLqrCost A B Q M R q r QT qT T x₀ u =
        affineLqrCost A B Q M R q r QT qT T x₀
          (affineLqrClosedLoopCtrl A B Q M R q r QT qT T 1 x₀) ↔
      ∀ t < T, u t = affineLqrClosedLoopCtrl A B Q M R q r QT qT T 1 x₀ t := by
  have hQuu_pd : ∀ t < T,
      (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1))).PosDef :=
    fun t ht ↦ posDef_affineLqrQuu A B M T hQ hR hQT hconv ht
  rw [affineLqrCost_closedLoop_one_eq A B M q r qT T hQ hR hQT hconv x₀,
    affineLqrCost_eq_completion_of_squares A B M q r qT T hQ
      (fun s hs ↦ (hR s hs).isHermitian.isSymm) hQT.isHermitian.isSymm
      (fun t ht ↦ (hQuu_pd t ht).isUnit) x₀ u,
    add_eq_left, mul_eq_zero, or_iff_right (by norm_num)]
  let res : ℕ → m → ℝ := fun t ↦
    u t + affineRiccatiFeedforward A B Q M R q r QT qT T t +
      affineRiccatiFeedback A B Q M R QT T t *ᵥ timeVaryingTrajectory A B x₀ u t
  let Quu : ℕ → Matrix m m ℝ := fun t ↦
    affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT T (t + 1))
  have hnn : ∀ t ∈ Finset.range T, 0 ≤ res t ⬝ᵥ (Quu t *ᵥ res t) := fun t ht ↦
    posSemidef_quad_nonneg (hQuu_pd t (Finset.mem_range.mp ht)).posSemidef (res t)
  change (∑ t ∈ Finset.range T, res t ⬝ᵥ (Quu t *ᵥ res t)) = 0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h ↦ ?_, fun h t ht ↦ ?_⟩
  · have hres0 : ∀ t < T, res t = 0 := fun t ht ↦
      (posDef_quad_eq_zero_iff (hQuu_pd t ht) (res t)).mp (h t (Finset.mem_range.mpr ht))
    have hsub : ∀ t < T, u t = -affineRiccatiFeedforward A B Q M R q r QT qT T t -
        affineRiccatiFeedback A B Q M R QT T t *ᵥ timeVaryingTrajectory A B x₀ u t :=
      fun t ht ↦ funext fun i ↦ by
        have h0 := congrFun (hres0 t ht) i
        simp only [res, Pi.add_apply, Pi.zero_apply, Pi.sub_apply, Pi.neg_apply] at h0 ⊢
        linarith
    have htraj : ∀ t ≤ T, timeVaryingTrajectory A B x₀ u t =
        affineLqrClosedLoopTraj A B Q M R q r QT qT T 1 x₀ t := fun t htT ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        have ht_lt : t < T := Nat.lt_of_succ_le htT
        have iht := ih (Nat.le_of_lt ht_lt)
        rw [timeVaryingTrajectory_succ, hsub t ht_lt, iht, affineLqrClosedLoopTraj_succ]
        simp only [ht_lt, ↓reduceIte, neg_smul, one_smul]
    intro t ht
    rw [hsub t ht, htraj t (Nat.le_of_lt ht),
      affineLqrClosedLoopCtrl_of_lt _ _ _ _ _ _ _ _ _ _ _ _ ht, neg_smul, one_smul]
  · have ht' : t < T := Finset.mem_range.mp ht
    have htraj : timeVaryingTrajectory A B x₀ u t = timeVaryingTrajectory A B x₀
        (affineLqrClosedLoopCtrl A B Q M R q r QT qT T 1 x₀) t :=
      timeVaryingTrajectory_congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun s hs ↦ h s (lt_trans hs ht')
    rw [posDef_quad_eq_zero_iff (hQuu_pd t ht')]; dsimp only [res]
    rw [h t ht', htraj, timeVaryingTrajectory_affineLqrClosedLoopCtrl,
      affineLqrClosedLoopCtrl_of_lt _ _ _ _ _ _ _ _ _ _ _ _ ht', neg_smul, one_smul]; abel

end ConvexityAndOptimality

/-! ### Homogeneous time-invariant LQR recovery -/

section HomogeneousRecovery
variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Homogeneous time-invariant cost recovery**: specializing `Matrix.affineLqrCost` to constant
matrices `(A, B, Q, 0, R)` and zero linear terms recovers `(1 / 2 : ℝ) * lqrFiniteCost`. -/
theorem affineLqrCost_const_homog_eq_half_lqrFiniteCost
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (Pf : Matrix n n ℝ) (T : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    affineLqrCost (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q) (fun _ ↦ 0) (fun _ ↦ R)
        (fun _ ↦ 0) (fun _ ↦ 0) Pf 0 T x₀ u =
      (1 / 2 : ℝ) * lqrFiniteCost A B Q R Pf T x₀ u := by
  rw [affineLqrCost_def, lqrFiniteCost_def, timeVaryingTrajectory_const_eq_controlTrajectory]
  simp only [affineQuadStageCost_def, affineQuadTerminalCost_def, zero_dotProduct, zero_add,
    zero_mulVec, dotProduct_zero, add_zero]
  rw [mul_add, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by ring

private lemma isSymm_riccatiIter [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pf : Matrix n n ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) (hPf : Pf.IsSymm) (d : ℕ) :
    (riccatiIter A B Q R Pf d).IsSymm := by
  induction d with
  | zero => exact hPf
  | succ d ih => rw [riccatiIter_succ]; exact isSymm_riccatiStep A B hQ hR ih

/-- **Homogeneous time-invariant Riccati Hessian recovery**: for symmetric `(Q, R, Pf)`,
`affineRiccatiHess` on constant decoupled data agrees with `riccatiIter A B Q R Pf (T - t)`. -/
theorem affineRiccatiHess_const_eq_riccatiIter [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pf : Matrix n n ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) (hPf : Pf.IsSymm)
    (T t : ℕ) :
    affineRiccatiHess (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q) (fun _ ↦ 0) (fun _ ↦ R) Pf T t =
      riccatiIter A B Q R Pf (T - t) := by
  have hback : ∀ d s : ℕ, T - s = d →
      affineRiccatiHess (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q) (fun _ ↦ 0) (fun _ ↦ R) Pf T s =
        riccatiIter A B Q R Pf d := fun d ↦ by
    induction d with
    | zero => intro s hs; rw [affineRiccatiHess_of_le _ _ _ _ _ _ (by omega), riccatiIter_zero]
    | succ d ih =>
      intro s hs
      have hsT : s < T := by omega
      rw [affineRiccatiHess_step_of_lt _ _ _ _ _ _ hsT, ih (s + 1) (by omega), riccatiIter_succ,
        affineRiccatiStepHess_def, affineLqrQxx_def, affineLqrQux_def, affineLqrQuu_def,
        riccatiStep_def, lqrControlHessian_def, zero_add]
      have hPsymm := isSymm_riccatiIter A B hQ hR hPf d
      have htr : (Bᵀ * riccatiIter A B Q R Pf d * A)ᵀ = Aᵀ * riccatiIter A B Q R Pf d * B := by
        rw [transpose_mul, transpose_mul, transpose_transpose, hPsymm.eq, ← Matrix.mul_assoc]
      rw [htr]
  exact hback (T - t) t rfl

/-- **Homogeneous time-invariant feedback gain recovery**: for symmetric `(Q, R, Pf)`,
`affineRiccatiFeedback` recovers `Matrix.lqrGain A B R (riccatiIter A B Q R Pf (T - (t + 1)))`. -/
theorem affineRiccatiFeedback_const_eq_lqrGain [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Pf : Matrix n n ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm) (hPf : Pf.IsSymm) (T t : ℕ) :
    affineRiccatiFeedback (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Q) (fun _ ↦ 0) (fun _ ↦ R) Pf T t =
      lqrGain A B R (riccatiIter A B Q R Pf (T - (t + 1))) := by
  rw [affineRiccatiFeedback_def, affineLqrFeedback_def, affineLqrQuu_def, affineLqrQux_def,
    zero_add, lqrGain_def, lqrControlHessian_def,
    affineRiccatiHess_const_eq_riccatiIter A B hQ hR hPf T (t + 1)]

end HomogeneousRecovery

/-! ### Concrete `Fin 2` positive-definite and indefinite-`Quu` witnesses -/

section FinTwoWitnesses

private noncomputable def diag2 (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then a else b

private lemma isSymm_diag2 (a b : ℝ) : (diag2 a b).IsSymm := Matrix.isSymm_diagonal _

private lemma inv_diag2 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : (diag2 a b)⁻¹ = diag2 a⁻¹ b⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [diag2, ha, hb]

private lemma isUnit_diag2 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : IsUnit (diag2 a b) :=
  (isUnit_iff_isUnit_det _).mpr <| by rw [diag2, det_diagonal]; simp [Fin.prod_univ_two, ha, hb]

private lemma posDef_diag2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (diag2 a b).PosDef := by
  refine posDef_of_isSymm_of_forall_dotProduct_mulVec_pos (isSymm_diag2 a b) fun x hx ↦ ?_
  have hx' : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> tauto)
  simp only [dotProduct, mulVec, diag2, diagonal_apply, Fin.sum_univ_two]
  rcases hx' with h0 | h1
  · have := sq_pos_of_ne_zero h0; norm_num at *; nlinarith [sq_nonneg (x 1)]
  · have := sq_pos_of_ne_zero h1; norm_num at *; nlinarith [sq_nonneg (x 0)]

private lemma posSemidef_diag2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (diag2 a b).PosSemidef := by
  refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg (isSymm_diag2 a b) fun x ↦ ?_
  simp only [dotProduct, mulVec, diag2, diagonal_apply, Fin.sum_univ_two]
  norm_num; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

/-- **Strictly convex coupled `Fin 2` witness** ($T = 2$, $M \neq 0$, nonzero linear terms,
non-identity dynamics): verifies `R_t.PosDef`, `QT.PosSemidef`, joint stagewise convexity,
`V_t.PosSemidef`, `Quu_t.PosDef` (with `Quu 1 = 4 • 1`), unique global optimality of `α = 1`
closed-loop control, and strict cost improvement `J_2(0, u⋆) < 0 = J_2(0, 0)`. -/
private theorem affineLqr_fin_two_strictly_convex_witness :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else 2
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 3 else 4
    let M : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else 2
    let R : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 2 else 3
    let q : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else -2
    let r : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 2 else 1
    let QT : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 2 else 1
    let qT : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 3
    let uStar := affineLqrClosedLoopCtrl A B Q M R q r QT qT 2 1 0
    (∀ t, (affineRiccatiHess A B Q M R QT 2 t).PosSemidef) ∧
      (∀ t < 2, (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT 2 (t + 1))).PosDef) ∧
      affineLqrQuu (B 1) (R 1) (affineRiccatiHess A B Q M R QT 2 2) = (4 : ℝ) • 1 ∧
      (∀ u : ℕ → Fin 2 → ℝ,
        affineLqrCost A B Q M R q r QT qT 2 0 uStar ≤
          affineLqrCost A B Q M R q r QT qT 2 0 u) ∧
      (∀ u : ℕ → Fin 2 → ℝ,
        affineLqrCost A B Q M R q r QT qT 2 0 u =
            affineLqrCost A B Q M R q r QT qT 2 0 uStar ↔
          ∀ t < 2, u t = uStar t) ∧
      affineLqrCost A B Q M R q r QT qT 2 0 uStar <
        affineLqrCost A B Q M R q r QT qT 2 0 0 := by
  intro A B Q M R q r QT qT uStar
  have hQ : ∀ t < 2, (Q t).IsSymm := fun _ _ ↦ isSymm_diag2 3 4
  have hR : ∀ t < 2, (R t).PosDef := fun _ _ ↦ posDef_diag2 (by norm_num) (by norm_num)
  have hQT : QT.PosSemidef := posSemidef_diag2 (by norm_num) (by norm_num)
  have hconv : ∀ t < 2, ∀ (x u : Fin 2 → ℝ),
      0 ≤ x ⬝ᵥ (Q t *ᵥ x) + 2 * (u ⬝ᵥ (M t *ᵥ x)) + u ⬝ᵥ (R t *ᵥ u) := fun _ _ x u ↦ by
    simp only [Q, M, R, dotProduct, mulVec, diagonal_apply, Fin.sum_univ_two]; norm_num
    nlinarith [sq_nonneg (x 0 + u 0), sq_nonneg (2 * x 1 + u 1),
      sq_nonneg (x 0), sq_nonneg (u 0), sq_nonneg (u 1)]
  have hQuu1 : affineLqrQuu (B 1) (R 1) (affineRiccatiHess A B Q M R QT 2 2) = (4 : ℝ) • 1 := by
    rw [affineRiccatiHess_T, affineLqrQuu_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, R, QT] <;> norm_num
  have hQuu_pd : ∀ t < 2,
      (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT 2 (t + 1))).PosDef :=
    fun t ht ↦ posDef_affineLqrQuu A B M 2 hQ hR hQT hconv ht
  refine ⟨posSemidef_affineRiccatiHess A B M 2 hQ hR hQT hconv, hQuu_pd, hQuu1,
    fun u ↦ affineLqrCost_closedLoop_one_le A B M q r qT 2 hQ hR hQT hconv 0 u,
    fun u ↦ affineLqrCost_eq_optimal_iff A B M q r qT 2 hQ hR hQT hconv 0 u, ?_⟩
  rw [affineLqrCost_zero_init_zero_ctrl]
  have hneg := affineLqrCost_closedLoop_zero_eq A B M q r qT 2 hQ
    (fun t ht ↦ (hR t ht).isHermitian.isSymm) hQT.isHermitian.isSymm
    (fun t ht ↦ (hQuu_pd t ht).isUnit) 1
  change affineLqrCost A B Q M R q r QT qT 2 0 uStar = _ at hneg
  rw [hneg, Finset.sum_range_succ, Finset.sum_range_one]
  have hk0_nn : 0 ≤ affineRiccatiFeedforward A B Q M R q r QT qT 2 0 ⬝ᵥ
      (affineLqrQuu (B 0) (R 0) (affineRiccatiHess A B Q M R QT 2 1) *ᵥ
        affineRiccatiFeedforward A B Q M R q r QT qT 2 0) :=
    posSemidef_quad_nonneg (hQuu_pd 0 (by norm_num)).posSemidef _
  have hk1_eq : affineRiccatiFeedforward A B Q M R q r QT qT 2 1 = fun i ↦
      if i = 0 then (1 / 4 : ℝ) else 1 := by
    rw [affineRiccatiFeedforward_def, affineLqrFeedforward_def, hQuu1, affineRiccatiGrad_T,
      affineLqrQu_def, show ((4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (1 / 4 : ℝ) • 1 from
        Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;> norm_num),
      smul_mulVec]
    ext i; fin_cases i <;> simp [B, r, qT] <;> norm_num
  have hk1_pos : 0 < affineRiccatiFeedforward A B Q M R q r QT qT 2 1 ⬝ᵥ
      (affineLqrQuu (B 1) (R 1) (affineRiccatiHess A B Q M R QT 2 2) *ᵥ
        affineRiccatiFeedforward A B Q M R q r QT qT 2 1) := by
    rw [hQuu1, hk1_eq]; simp [dotProduct, mulVec]; norm_num
  linarith

/-- **Indefinite invertible-`Quu` `Fin 2` witness** ($T = 1$, $Q_{uu, 0} = \mathrm{diag}(2, -2)$):
verifies `Q_t.IsSymm`, `R_t.IsSymm`, `QT.IsSymm`, `IsUnit (Quu 0)`, strict indefiniteness of
`Quu 0` (neither `Quu 0` nor `-Quu 0` is `PosSemidef`), exact completion-of-squares identity
for all controls `u` without `PosDef`, and failure of optimality at `x₀ = 0`. -/
private theorem affineLqr_fin_two_indefinite_witness :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else -2
    let M : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    let R : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦
      Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then 1 else -3
    let q : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 2 else 4
    let r : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 0 else -2
    let QT : Matrix (Fin 2) (Fin 2) ℝ := 1
    let qT : Fin 2 → ℝ := 0
    let Quu0 := affineLqrQuu (B 0) (R 0) (affineRiccatiHess A B Q M R QT 1 1)
    let uStar := affineLqrClosedLoopCtrl A B Q M R q r QT qT 1 1 0
    Quu0.IsSymm ∧ IsUnit Quu0 ∧ ¬ Quu0.PosSemidef ∧ ¬ (-Quu0).PosSemidef ∧
      (∀ u : ℕ → Fin 2 → ℝ, affineLqrCost A B Q M R q r QT qT 1 0 u =
        1 + (1 / 2 : ℝ) * ((u 0 + fun i ↦ if i = 0 then 0 else 1) ⬝ᵥ
          (Quu0 *ᵥ (u 0 + fun i ↦ if i = 0 then 0 else 1)))) ∧
      affineLqrCost A B Q M R q r QT qT 1 0 uStar = 1 ∧
      affineLqrCost A B Q M R q r QT qT 1 0 0 = 0 ∧
      affineLqrCost A B Q M R q r QT qT 1 0 0 <
        affineLqrCost A B Q M R q r QT qT 1 0 uStar := by
  intro A B Q M R q r QT qT Quu0 uStar
  have hQ : ∀ t < 1, (Q t).IsSymm := fun _ _ ↦ isSymm_diag2 1 (-2)
  have hR : ∀ t < 1, (R t).IsSymm := fun _ _ ↦ isSymm_diag2 1 (-3)
  have hQT : QT.IsSymm := isSymm_one
  have hQuu0_eq : Quu0 = diag2 2 (-2) := by
    dsimp only [Quu0]; rw [affineRiccatiHess_T, affineLqrQuu_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, R, QT, diag2] <;> norm_num
  have hQuu_unit0 : IsUnit Quu0 := hQuu0_eq ▸ isUnit_diag2 (by norm_num) (by norm_num)
  have hQuu_unit : ∀ t < 1,
      IsUnit (affineLqrQuu (B t) (R t) (affineRiccatiHess A B Q M R QT 1 (t + 1))) :=
    fun t ht ↦ Nat.lt_one_iff.mp ht ▸ hQuu_unit0
  have hnot_psd : ¬ Quu0.PosSemidef := fun hpsd ↦ by
    have hneg := posSemidef_quad_nonneg hpsd (fun i : Fin 2 ↦ if i = 0 then 0 else 1)
    rw [hQuu0_eq] at hneg; simp [dotProduct, mulVec, diag2] at hneg; linarith
  have hnot_nsd : ¬ (-Quu0).PosSemidef := fun hnsd ↦ by
    have hpos := posSemidef_quad_nonneg hnsd (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    rw [hQuu0_eq] at hpos; simp [dotProduct, mulVec, diag2] at hpos; linarith
  have hk0 : affineRiccatiFeedforward A B Q M R q r QT qT 1 0 =
      fun i : Fin 2 ↦ if i = 0 then 0 else 1 := by
    rw [affineRiccatiFeedforward_def, affineLqrFeedforward_def,
      show affineLqrQuu (B 0) (R 0) (affineRiccatiHess A B Q M R QT 1 1) = Quu0 from rfl,
      hQuu0_eq, inv_diag2 (by norm_num) (by norm_num), affineRiccatiGrad_T, affineLqrQu_def]
    ext i; fin_cases i <;> simp [B, r, qT, diag2, mulVec_diagonal]
  have hcos : ∀ u : ℕ → Fin 2 → ℝ, affineLqrCost A B Q M R q r QT qT 1 0 u =
      1 + (1 / 2 : ℝ) * ((u 0 + fun i ↦ if i = 0 then 0 else 1) ⬝ᵥ
        (Quu0 *ᵥ (u 0 + fun i ↦ if i = 0 then 0 else 1))) := fun u ↦ by
    rw [affineLqrCost_eq_completion_of_squares A B M q r qT 1 hQ hR hQT hQuu_unit 0 u,
      affineQuadTerminalCost_zero, Finset.sum_range_one, Finset.sum_range_one, hk0,
      timeVaryingTrajectory_zero, mulVec_zero, add_zero,
      show affineLqrQuu (B 0) (R 0) (affineRiccatiHess A B Q M R QT 1 1) = Quu0 from rfl,
      hQuu0_eq]
    simp [dotProduct, mulVec, diag2]
  have huStar_eq : affineLqrCost A B Q M R q r QT qT 1 0 uStar = 1 := by
    rw [hcos uStar, show uStar 0 = -(fun i : Fin 2 ↦ if i = 0 then 0 else 1) by
      dsimp only [uStar]
      rw [affineLqrClosedLoopCtrl_of_lt _ _ _ _ _ _ _ _ _ _ _ _ (by omega), neg_smul, one_smul,
        hk0, affineLqrClosedLoopTraj_zero, mulVec_zero, sub_zero]]
    simp
  have hzero_eq := affineLqrCost_zero_init_zero_ctrl A B Q M R q r QT qT 1
  refine ⟨hQuu0_eq ▸ isSymm_diag2 2 (-2), hQuu_unit0, hnot_psd, hnot_nsd, hcos, huStar_eq,
    hzero_eq, ?_⟩
  linarith

end FinTwoWitnesses

end PaperLib.Matrix
