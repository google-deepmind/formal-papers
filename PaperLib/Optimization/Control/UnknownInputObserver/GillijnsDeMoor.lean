module

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Probability.Filtering.KalmanRecursion
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Chain
import TauCeti.LinearAlgebra.Matrix.MulVec.EigenvectorRowNorm
import TauCeti.LinearAlgebra.Matrix.MulVec.IntegralRecovery
import TauCeti.LinearAlgebra.Matrix.MulVec.LinearCombination
import TauCeti.LinearAlgebra.Matrix.MulVec.Solution

/-!
# Gillijns–De Moor Unbiased Unknown-Input Filter, Error Dynamics, and Innovation Autocovariance

This module develops the discrete-time unbiased unknown-input filter of Gillijns and De Moor for
linear time-invariant systems with direct feedthrough, its exact algebraic and stochastic error
decoupling, the forward discrete Stein–Kronecker bridge, and the stationary lagged innovation
autocovariance formulas used in autocovariance least-squares (ALS) identifiability analysis under
standard Lean axioms.

## Main definitions

- `PaperLib.Matrix.noisyUnknownInputState`, `PaperLib.Matrix.noisyUnknownInputOutput`,
  `PaperLib.Matrix.gdmPredState`, `PaperLib.Matrix.gdmInnov`, `PaperLib.Matrix.gdmInputEst`,
  `PaperLib.Matrix.gdmFiltState`, `PaperLib.Matrix.gdmCoupledGain`,
  `PaperLib.Matrix.gdmErrorMatrix`, `PaperLib.Matrix.gdmDecoupledInnov`.
- `PaperLib.Matrix.forwardSteinMap`, `PaperLib.Matrix.forwardSteinSeries`,
  `PaperLib.Matrix.IsSchurStable.forwardSteinEquiv`.
- `PaperLib.ProbabilityTheory.vecOuterMoment`.

## Main results

- `PaperLib.Matrix.fromRows_mul_eq_fromRows_one_zero_iff`, `PaperLib.Matrix.gdmInnov_eq`,
  `PaperLib.Matrix.sub_gdmInputEst_eq`,
  `PaperLib.Matrix.noisyUnknownInputState_sub_gdmFiltState_eq`,
  `PaperLib.Matrix.gdmPredError_succ_eq`, `PaperLib.Matrix.gdmPredError_add_eq`,
  `PaperLib.Matrix.gdmDecoupledInnov_eq`, `PaperLib.Matrix.gdm_unbiased_iff_forall_vecMean_eq`,
  `PaperLib.Matrix.gdmInputEst_gdmFiltState_unbiased_iff_of_init`,
  `PaperLib.Matrix.gdmPredState_succ_unbiased_of_init`.
- `PaperLib.Matrix.vec_forwardSteinMap`, `PaperLib.Matrix.IsSchurStable.isUnit_one_sub_kronecker`,
  `PaperLib.Matrix.IsSchurStable.one_sub_kronecker_inv_mulVec_vec`,
  `PaperLib.Matrix.IsSchurStable.eq_forwardStein_add_iff_vec_eq`.
- `PaperLib.ProbabilityTheory.vecOuterMoment_mulVec`,
  `PaperLib.ProbabilityTheory.vecOuterMoment_eq_zero_of_isVecUncorrelated`,
  `PaperLib.ProbabilityTheory.vecOuterMoment_self_eq_vecCov`,
  `PaperLib.ProbabilityTheory.gdmPredError_stationary_moments`,
  `PaperLib.ProbabilityTheory.gdmDecoupledInnov_vecOuterMoment_self`,
  `PaperLib.ProbabilityTheory.gdmDecoupledInnov_vecOuterMoment_lag`.

## References

- S. Gillijns and B. De Moor, *Unbiased minimum-variance input and state estimation for linear
  discrete-time systems with direct feedthrough*, Automatica 43(5):934–937 (2007),
  DOI `10.1016/j.automatica.2006.11.016`.
- M. L. J. Hautus, *Strong detectability and observers*, Linear Algebra and its Applications
  50:353–368 (1983), DOI `10.1016/0024-3795(83)90061-7`.
* He Kong, Salah Sukkarieh, Travis J. Arnold, Tianshi Chen, Wei Xing Zheng, *The Noise
  Covariances of Linear Gaussian Systems with Unknown Inputs Are Not Uniquely Identifiable Using
  Autocovariance Least-squares*, arXiv:2202.04963 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Kronecker Matrix Topology

namespace PaperLib.Matrix

/-! ### 1. Noisy unknown-input state-space model and three-step Gillijns–De Moor filter -/

section FilterDefinitions
section PlantModel
variable {n p q g : Type*} [Fintype n] [Fintype q] [Fintype g]

/-- State trajectory of a discrete-time LTI system with unknown inputs `d` and process noise `w`,
evolving via $x_0$ and $x_{k+1} = A x_k + B d_k + G w_k$. -/
def noisyUnknownInputState (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (x₀ : n → ℝ) (d : ℕ → q → ℝ) (w : ℕ → g → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => A *ᵥ noisyUnknownInputState A B G x₀ d w k + B *ᵥ d k + G *ᵥ w k
/-- Structural `Nat.rec` form of `Matrix.noisyUnknownInputState`. -/
theorem noisyUnknownInputState_def (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (x₀ : n → ℝ) (d : ℕ → q → ℝ) (w : ℕ → g → ℝ) : noisyUnknownInputState A B G x₀ d w =
      Nat.rec x₀ fun k xk ↦ A *ᵥ xk + B *ᵥ d k + G *ᵥ w k := by
  funext k; induction k with | zero => rfl | succ k ih => simp [noisyUnknownInputState, ih]
/-- Initial state `noisyUnknownInputState A B G x₀ d w 0 = x₀`. -/
@[simp, grind =] theorem noisyUnknownInputState_zero (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (G : Matrix n g ℝ) (x₀ : n → ℝ) (d : ℕ → q → ℝ) (w : ℕ → g → ℝ) :
    noisyUnknownInputState A B G x₀ d w 0 = x₀ := by rfl
/-- One-step state transition for `Matrix.noisyUnknownInputState`. -/
@[simp, grind =] theorem noisyUnknownInputState_succ (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (G : Matrix n g ℝ) (x₀ : n → ℝ) (d : ℕ → q → ℝ) (w : ℕ → g → ℝ) (k : ℕ) :
    noisyUnknownInputState A B G x₀ d w (k + 1) =
      A *ᵥ noisyUnknownInputState A B G x₀ d w k + B *ᵥ d k + G *ᵥ w k := by rfl
/-- Output trajectory $y_k = C x_k + D d_k + v_k$ of the noisy unknown-input state-space model. -/
def noisyUnknownInputOutput (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (x₀ : n → ℝ) (d : ℕ → q → ℝ) (w : ℕ → g → ℝ)
    (v : ℕ → p → ℝ) (k : ℕ) : p → ℝ :=
  C *ᵥ noisyUnknownInputState A B G x₀ d w k + D *ᵥ d k + v k
/-- Definitional unfolding of `Matrix.noisyUnknownInputOutput`. -/
theorem noisyUnknownInputOutput_def (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (x₀ : n → ℝ) (d : ℕ → q → ℝ) (w : ℕ → g → ℝ)
    (v : ℕ → p → ℝ) : noisyUnknownInputOutput A B G C D x₀ d w v =
      fun k ↦ C *ᵥ noisyUnknownInputState A B G x₀ d w k + D *ᵥ d k + v k := by rfl
/-- Evaluation of `Matrix.noisyUnknownInputOutput` at time `k`. -/
@[simp, grind =] theorem noisyUnknownInputOutput_apply (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (G : Matrix n g ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) (x₀ : n → ℝ) (d : ℕ → q → ℝ)
    (w : ℕ → g → ℝ) (v : ℕ → p → ℝ) (k : ℕ) :
    noisyUnknownInputOutput A B G C D x₀ d w v k =
      C *ᵥ noisyUnknownInputState A B G x₀ d w k + D *ᵥ d k + v k := by rfl
end PlantModel
section FilterEqs
variable {n p q : Type*} [Fintype n] [Fintype q] [Fintype p]

/-- Predicted state sequence $\widehat{x}_{k \mid k-1}$ generated by the three-step Gillijns–De Moor
unknown-input filter from initial prediction `xHat₀` and outputs `y`. -/
def gdmPredState (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (F : Matrix q p ℝ) (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) : ℕ → n → ℝ
  | 0 => xHat₀
  | k + 1 =>
      let xHat := gdmPredState A B C F L xHat₀ y k
      A *ᵥ (xHat + L *ᵥ (y k - C *ᵥ xHat)) + B *ᵥ (F *ᵥ (y k - C *ᵥ xHat))
/-- Structural `Nat.rec` form of `Matrix.gdmPredState`. -/
theorem gdmPredState_def (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (F : Matrix q p ℝ) (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) :
    gdmPredState A B C F L xHat₀ y = Nat.rec xHat₀ fun k xHat ↦
      A *ᵥ (xHat + L *ᵥ (y k - C *ᵥ xHat)) + B *ᵥ (F *ᵥ (y k - C *ᵥ xHat)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp [gdmPredState, ih]
/-- Initial predicted state `gdmPredState A B C F L xHat₀ y 0 = xHat₀`. -/
@[simp, grind =] theorem gdmPredState_zero (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) :
    gdmPredState A B C F L xHat₀ y 0 = xHat₀ := by rfl
/-- Filter innovation $\widetilde{y}_k = y_k - C \widehat{x}_{k \mid k-1}$. -/
def gdmInnov (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (F : Matrix q p ℝ) (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) (k : ℕ) : p → ℝ :=
  y k - C *ᵥ gdmPredState A B C F L xHat₀ y k
/-- Definitional unfolding of `Matrix.gdmInnov`. -/
theorem gdmInnov_def (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (F : Matrix q p ℝ) (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) :
    gdmInnov A B C F L xHat₀ y = fun k ↦ y k - C *ᵥ gdmPredState A B C F L xHat₀ y k := by rfl
/-- Evaluation of `Matrix.gdmInnov` at time `k`. -/
@[simp, grind =] theorem gdmInnov_apply (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ)
    (k : ℕ) : gdmInnov A B C F L xHat₀ y k = y k - C *ᵥ gdmPredState A B C F L xHat₀ y k := by rfl
/-- Unknown-input estimate $\widehat{d}_k = F (y_k - C \widehat{x}_{k \mid k-1})$ (step 1). -/
def gdmInputEst (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (F : Matrix q p ℝ) (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) (k : ℕ) : q → ℝ :=
  F *ᵥ gdmInnov A B C F L xHat₀ y k
/-- Definitional unfolding of `Matrix.gdmInputEst`. -/
theorem gdmInputEst_def (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (F : Matrix q p ℝ) (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) :
    gdmInputEst A B C F L xHat₀ y = fun k ↦ F *ᵥ gdmInnov A B C F L xHat₀ y k := by rfl
/-- Evaluation of `Matrix.gdmInputEst` at time `k`. -/
@[simp, grind =] theorem gdmInputEst_apply (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ)
    (k : ℕ) : gdmInputEst A B C F L xHat₀ y k = F *ᵥ gdmInnov A B C F L xHat₀ y k := by rfl
/-- Measurement-updated (filtered) state estimate
$\widehat{x}_{k \mid k} = \widehat{x}_{k \mid k-1} + L \widetilde{y}_k$ (step 2). -/
def gdmFiltState (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (F : Matrix q p ℝ) (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) (k : ℕ) : n → ℝ :=
  gdmPredState A B C F L xHat₀ y k + L *ᵥ gdmInnov A B C F L xHat₀ y k
/-- Definitional unfolding of `Matrix.gdmFiltState`. -/
theorem gdmFiltState_def (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (F : Matrix q p ℝ) (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) :
    gdmFiltState A B C F L xHat₀ y =
      fun k ↦ gdmPredState A B C F L xHat₀ y k + L *ᵥ gdmInnov A B C F L xHat₀ y k := by rfl
/-- Evaluation of `Matrix.gdmFiltState` at time `k`. -/
@[simp, grind =] theorem gdmFiltState_apply (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ)
    (k : ℕ) : gdmFiltState A B C F L xHat₀ y k =
      gdmPredState A B C F L xHat₀ y k + L *ᵥ gdmInnov A B C F L xHat₀ y k := by rfl
/-- Time-update step $\widehat{x}_{k+1 \mid k} = A \widehat{x}_{k \mid k} + B \widehat{d}_k$
(step 3 of the Gillijns–De Moor filter). -/
@[simp] theorem gdmPredState_succ (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ)
    (k : ℕ) : gdmPredState A B C F L xHat₀ y (k + 1) =
      A *ᵥ gdmFiltState A B C F L xHat₀ y k + B *ᵥ gdmInputEst A B C F L xHat₀ y k := by rfl
/-- Coupled observer gain $K = A L + B F$. -/
def gdmCoupledGain (A : Matrix n n ℝ) (B : Matrix n q ℝ) (F : Matrix q p ℝ)
    (L : Matrix n p ℝ) : Matrix n p ℝ := A * L + B * F
omit [Fintype p] in
/-- Definitional unfolding of `Matrix.gdmCoupledGain`. -/
theorem gdmCoupledGain_def (A : Matrix n n ℝ) (B : Matrix n q ℝ) (F : Matrix q p ℝ)
    (L : Matrix n p ℝ) : gdmCoupledGain A B F L = A * L + B * F := by rfl
omit [Fintype p] in
/-- Entrywise evaluation of `Matrix.gdmCoupledGain`. -/
@[simp, grind =] theorem gdmCoupledGain_apply (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (F : Matrix q p ℝ) (L : Matrix n p ℝ) (i : n) (j : p) :
    gdmCoupledGain A B F L i j = (A * L + B * F) i j := by rfl
/-- Closed-loop prediction-error transition matrix $A_c = A - K C$ where $K = A L + B F$. -/
def gdmErrorMatrix (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (F : Matrix q p ℝ) (L : Matrix n p ℝ) : Matrix n n ℝ := A - gdmCoupledGain A B F L * C
/-- Definitional unfolding of `Matrix.gdmErrorMatrix`. -/
theorem gdmErrorMatrix_def (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (F : Matrix q p ℝ) (L : Matrix n p ℝ) :
    gdmErrorMatrix A B C F L = A - gdmCoupledGain A B F L * C := by rfl
/-- Entrywise evaluation of `Matrix.gdmErrorMatrix`. -/
@[simp, grind =] theorem gdmErrorMatrix_apply (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ) (i j : n) :
    gdmErrorMatrix A B C F L i j = (A - gdmCoupledGain A B F L * C) i j := by rfl
/-- Decoupled innovation $\mathcal{Y}_k = L \widetilde{y}_k$ used for covariance estimation. -/
def gdmDecoupledInnov (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (F : Matrix q p ℝ) (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) (k : ℕ) : n → ℝ :=
  L *ᵥ gdmInnov A B C F L xHat₀ y k
/-- Definitional unfolding of `Matrix.gdmDecoupledInnov`. -/
theorem gdmDecoupledInnov_def (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ)
    (F : Matrix q p ℝ) (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ) :
    gdmDecoupledInnov A B C F L xHat₀ y = fun k ↦ L *ᵥ gdmInnov A B C F L xHat₀ y k := by rfl
/-- Evaluation of `Matrix.gdmDecoupledInnov` at time `k`. -/
@[simp, grind =] theorem gdmDecoupledInnov_apply (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ) (xHat₀ : n → ℝ) (y : ℕ → p → ℝ)
    (k : ℕ) : gdmDecoupledInnov A B C F L xHat₀ y k = L *ᵥ gdmInnov A B C F L xHat₀ y k := by rfl
end FilterEqs
end FilterDefinitions
/-! ### 2. Error decoupling and stochastic unbiasedness characterization -/

section ErrorDecoupling

/-- The block algebraic unbiasedness condition `[F; L] D = [I_q; 0]` holds if and only if
`F * D = 1` and `L * D = 0`. -/
theorem fromRows_mul_eq_fromRows_one_zero_iff {n p q : Type*} [Fintype p] [DecidableEq q]
    (F : Matrix q p ℝ) (L : Matrix n p ℝ) (D : Matrix p q ℝ) :
    Matrix.fromRows F L * D = Matrix.fromRows (1 : Matrix q q ℝ) (0 : Matrix n q ℝ) ↔
      F * D = 1 ∧ L * D = 0 := by
  rw [Matrix.fromRows_mul]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hFD, hLD⟩ ↦ by rw [hFD, hLD]⟩
  · ext i j; simpa using congr_fun (congr_fun h (Sum.inl i)) j
  · ext i j; simpa using congr_fun (congr_fun h (Sum.inr i)) j

variable {n p q g : Type*} [Fintype n] [Fintype p] [Fintype q] [Fintype g]

/-- Exact expansion of the Gillijns–De Moor filter innovation along plant trajectories:
$\widetilde{y}_k = D d_k + C (x_k - \widehat{x}_{k \mid k-1}) + v_k$. -/
theorem gdmInnov_eq (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ)
    (x₀ xHat₀ : n → ℝ) (d : ℕ → q → ℝ) (w : ℕ → g → ℝ) (v : ℕ → p → ℝ) (k : ℕ) :
    gdmInnov A B C F L xHat₀ (noisyUnknownInputOutput A B G C D x₀ d w v) k =
      D *ᵥ d k + C *ᵥ (noisyUnknownInputState A B G x₀ d w k -
        gdmPredState A B C F L xHat₀ (noisyUnknownInputOutput A B G C D x₀ d w v) k) + v k := by
  rw [gdmInnov_apply, noisyUnknownInputOutput_apply, mulVec_sub]; abel
/-- Under `F * D = 1`, the unknown-input estimation error satisfies
$d_k - \widehat{d}_k = -(F C)(x_k - \widehat{x}_{k \mid k-1}) - F v_k$, independent of `d`. -/
theorem sub_gdmInputEst_eq [DecidableEq q] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ)
    (hFD : F * D = 1) (x₀ xHat₀ : n → ℝ) (d : ℕ → q → ℝ) (w : ℕ → g → ℝ)
    (v : ℕ → p → ℝ) (k : ℕ) :
    d k - gdmInputEst A B C F L xHat₀ (noisyUnknownInputOutput A B G C D x₀ d w v) k =
      -((F * C) *ᵥ (noisyUnknownInputState A B G x₀ d w k -
        gdmPredState A B C F L xHat₀ (noisyUnknownInputOutput A B G C D x₀ d w v) k)) -
        F *ᵥ v k := by
  rw [gdmInputEst_apply, gdmInnov_eq, mulVec_add, mulVec_add, mulVec_mulVec, hFD, one_mulVec,
    mulVec_mulVec]; abel
/-- Under `L * D = 0`, the filtered state error satisfies
$x_k - \widehat{x}_{k \mid k} = (I - L C)(x_k - \widehat{x}_{k \mid k-1}) - L v_k$. -/
theorem noisyUnknownInputState_sub_gdmFiltState_eq [DecidableEq n]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ) (hLD : L * D = 0)
    (x₀ xHat₀ : n → ℝ) (d : ℕ → q → ℝ) (w : ℕ → g → ℝ) (v : ℕ → p → ℝ) (k : ℕ) :
    noisyUnknownInputState A B G x₀ d w k -
        gdmFiltState A B C F L xHat₀ (noisyUnknownInputOutput A B G C D x₀ d w v) k =
      (1 - L * C) *ᵥ (noisyUnknownInputState A B G x₀ d w k -
        gdmPredState A B C F L xHat₀ (noisyUnknownInputOutput A B G C D x₀ d w v) k) -
        L *ᵥ v k := by
  rw [gdmFiltState_apply, gdmInnov_eq, mulVec_add, mulVec_add, mulVec_mulVec, hLD, zero_mulVec,
    zero_add, mulVec_mulVec, sub_mulVec, one_mulVec]; abel
/-- Under `F * D = 1` and `L * D = 0`, the one-step prediction error satisfies the decoupled
recursion $e_{k+1} = A_c e_k + G w_k - K v_k$ with $A_c = A - K C$ and $K = A L + B F$. -/
theorem gdmPredError_succ_eq [DecidableEq q] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (G : Matrix n g ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ)
    (hFD : F * D = 1) (hLD : L * D = 0) (x₀ xHat₀ : n → ℝ) (d : ℕ → q → ℝ)
    (w : ℕ → g → ℝ) (v : ℕ → p → ℝ) (k : ℕ) :
    noisyUnknownInputState A B G x₀ d w (k + 1) -
        gdmPredState A B C F L xHat₀ (noisyUnknownInputOutput A B G C D x₀ d w v) (k + 1) =
      gdmErrorMatrix A B C F L *ᵥ (noisyUnknownInputState A B G x₀ d w k -
        gdmPredState A B C F L xHat₀ (noisyUnknownInputOutput A B G C D x₀ d w v) k) +
        G *ᵥ w k - gdmCoupledGain A B F L *ᵥ v k := by
  set y := noisyUnknownInputOutput A B G C D x₀ d w v
  set x := noisyUnknownInputState A B G x₀ d w; set xHat := gdmPredState A B C F L xHat₀ y
  have hinn : gdmInnov A B C F L xHat₀ y k = D *ᵥ d k + C *ᵥ (x k - xHat k) + v k :=
    gdmInnov_eq A B G C D F L x₀ xHat₀ d w v k
  have hFilt : A *ᵥ gdmFiltState A B C F L xHat₀ y k =
      A *ᵥ xHat k + (A * L * C) *ᵥ (x k - xHat k) + (A * L) *ᵥ v k := by
    rw [gdmFiltState_apply, hinn, mulVec_add, mulVec_add, mulVec_add, mulVec_add, mulVec_add]
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, hLD, zero_mulVec, mulVec_zero, zero_add,
      add_assoc]; rfl
  have hInput : B *ᵥ gdmInputEst A B C F L xHat₀ y k =
      B *ᵥ d k + (B * F * C) *ᵥ (x k - xHat k) + (B * F) *ᵥ v k := by
    rw [gdmInputEst_apply, hinn, mulVec_add, mulVec_add, mulVec_add, mulVec_add]
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, hFD, Matrix.mul_one, add_assoc]
  change x (k + 1) - gdmPredState A B C F L xHat₀ y (k + 1) = _
  rw [gdmPredState_succ, hFilt, hInput]
  change (A *ᵥ x k + B *ᵥ d k + G *ᵥ w k) - _ = _
  rw [gdmErrorMatrix_def, sub_mulVec, gdmCoupledGain_def, add_mulVec, Matrix.add_mul, add_mulVec,
    mulVec_sub, mulVec_sub, mulVec_sub]; abel
/-- Explicit `j`-step unrolled power-sum formula for the prediction error under `F * D = 1` and
`L * D = 0`:
$e_{k+j} = A_c^j e_k + \sum_{r=0}^{j-1} A_c^{j-1-r} (G w_{k+r} - K v_{k+r})$. -/
theorem gdmPredError_add_eq [DecidableEq n] [DecidableEq q] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (G : Matrix n g ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) (F : Matrix q p ℝ)
    (L : Matrix n p ℝ) (hFD : F * D = 1) (hLD : L * D = 0) (x₀ xHat₀ : n → ℝ)
    (d : ℕ → q → ℝ) (w : ℕ → g → ℝ) (v : ℕ → p → ℝ) (k j : ℕ) :
    noisyUnknownInputState A B G x₀ d w (k + j) -
        gdmPredState A B C F L xHat₀ (noisyUnknownInputOutput A B G C D x₀ d w v) (k + j) =
      (gdmErrorMatrix A B C F L ^ j) *ᵥ (noisyUnknownInputState A B G x₀ d w k -
        gdmPredState A B C F L xHat₀ (noisyUnknownInputOutput A B G C D x₀ d w v) k) +
        ∑ r ∈ Finset.range j,
          (gdmErrorMatrix A B C F L ^ (j - 1 - r)) *ᵥ
            (G *ᵥ w (k + r) - gdmCoupledGain A B F L *ᵥ v (k + r)) := by
  set y := noisyUnknownInputOutput A B G C D x₀ d w v
  set Ac := gdmErrorMatrix A B C F L; set K := gdmCoupledGain A B F L
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, gdmPredError_succ_eq A B G C D F L hFD hLD x₀ xHat₀ d w v (k + j),
      ih, mulVec_add, mulVec_sum, Finset.sum_range_succ, Nat.add_sub_cancel j 1, Nat.sub_self,
      pow_zero, one_mulVec]
    have hpow : Ac *ᵥ ((Ac ^ j) *ᵥ (noisyUnknownInputState A B G x₀ d w k -
        gdmPredState A B C F L xHat₀ y k)) =
        (Ac ^ (j + 1)) *ᵥ (noisyUnknownInputState A B G x₀ d w k -
          gdmPredState A B C F L xHat₀ y k) := by rw [mulVec_mulVec, ← pow_succ']
    have hsum : (∑ r ∈ Finset.range j, Ac *ᵥ ((Ac ^ (j - 1 - r)) *ᵥ (G *ᵥ w (k + r) -
        K *ᵥ v (k + r)))) = ∑ r ∈ Finset.range j,
        (Ac ^ (j + 1 - 1 - r)) *ᵥ (G *ᵥ w (k + r) - K *ᵥ v (k + r)) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrj : r < j := Finset.mem_range.mp hr
      rw [show j + 1 - 1 - r = (j - 1 - r) + 1 by omega, mulVec_mulVec, ← pow_succ']
    rw [hpow, hsum]
    simp only [Nat.add_sub_cancel, show K = gdmCoupledGain A B F L from rfl]; abel
/-- Under `L * D = 0`, the decoupled innovation satisfies
$\mathcal{Y}_k = (L C)(x_k - \widehat{x}_{k \mid k-1}) + L v_k$, independent of `d`. -/
theorem gdmDecoupledInnov_eq (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ)
    (hLD : L * D = 0) (x₀ xHat₀ : n → ℝ) (d : ℕ → q → ℝ) (w : ℕ → g → ℝ)
    (v : ℕ → p → ℝ) (k : ℕ) :
    gdmDecoupledInnov A B C F L xHat₀ (noisyUnknownInputOutput A B G C D x₀ d w v) k =
      (L * C) *ᵥ (noisyUnknownInputState A B G x₀ d w k -
        gdmPredState A B C F L xHat₀ (noisyUnknownInputOutput A B G C D x₀ d w v) k) +
        L *ᵥ v k := by
  rw [gdmDecoupledInnov_apply, gdmInnov_eq, mulVec_add, mulVec_add, mulVec_mulVec, hLD,
    zero_mulVec, zero_add, mulVec_mulVec]

section StochasticUnbiasedness
variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_mulVec_coord {ι κ : Type*} [Fintype ι] {μ : Measure Ω}
    (M : Matrix κ ι ℝ) {X : Ω → ι → ℝ} (hX : ∀ j, Integrable (fun ω ↦ X ω j) μ) (i : κ) :
    Integrable (fun ω ↦ (M *ᵥ X ω) i) μ := by
  simpa [Matrix.mulVec, dotProduct] using
    integrable_finsetSum Finset.univ fun j _ ↦ (hX j).const_mul (M i j)

private lemma integrable_noisyUnknownInputState {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) {x₀ : Ω → n → ℝ}
    (d : ℕ → q → ℝ) {w : ℕ → Ω → g → ℝ} (hx₀ : ∀ i, Integrable (fun ω ↦ x₀ ω i) μ)
    (hw : ∀ k j, Integrable (fun ω ↦ w k ω j) μ) :
    ∀ k i, Integrable (fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun t ↦ w t ω) k i) μ
  | 0, i => hx₀ i
  | k + 1, i =>
    ((integrable_mulVec_coord A (integrable_noisyUnknownInputState A B G d hx₀ hw k) i).add
      (integrable_const ((B *ᵥ d k) i))).add (integrable_mulVec_coord G (hw k) i)

omit [Fintype p] in
private lemma integrable_noisyUnknownInputOutput {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) {x₀ : Ω → n → ℝ} (d : ℕ → q → ℝ) {w : ℕ → Ω → g → ℝ}
    {v : ℕ → Ω → p → ℝ} (hx₀ : ∀ i, Integrable (fun ω ↦ x₀ ω i) μ)
    (hw : ∀ k j, Integrable (fun ω ↦ w k ω j) μ) (hv : ∀ k j, Integrable (fun ω ↦ v k ω j) μ)
    (k : ℕ) (i : p) :
    Integrable (fun ω ↦
      noisyUnknownInputOutput A B G C D (x₀ ω) d (fun t ↦ w t ω) (fun t ↦ v t ω) k i) μ :=
  ((integrable_mulVec_coord C (integrable_noisyUnknownInputState A B G d hx₀ hw k) i).add
    (integrable_const ((D *ᵥ d k) i))).add (hv k i)

omit [Fintype g] in
private lemma integrable_gdmPredState {μ : Measure Ω} (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (C : Matrix p n ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ) {xHat₀ : Ω → n → ℝ}
    {y : ℕ → Ω → p → ℝ} (hxHat₀ : ∀ i, Integrable (fun ω ↦ xHat₀ ω i) μ)
    (hy : ∀ k j, Integrable (fun ω ↦ y k ω j) μ) :
    ∀ k i, Integrable (fun ω ↦ gdmPredState A B C F L (xHat₀ ω) (fun t ↦ y t ω) k i) μ
  | 0, i => hxHat₀ i
  | k + 1, i => by
    have hprev := integrable_gdmPredState A B C F L hxHat₀ hy k
    have hinn : ∀ j, Integrable (fun ω ↦ gdmInnov A B C F L (xHat₀ ω) (fun t ↦ y t ω) k j) μ :=
      fun j ↦ (hy k j).sub (integrable_mulVec_coord C hprev j)
    have hFilt : ∀ j, Integrable (fun ω ↦ gdmFiltState A B C F L (xHat₀ ω) (fun t ↦ y t ω) k j)
        μ := fun j ↦ (hprev j).add (integrable_mulVec_coord L hinn j)
    exact (integrable_mulVec_coord A hFilt i).add
      (integrable_mulVec_coord B (fun j ↦ integrable_mulVec_coord F hinn j) i)

private lemma integrable_gdmPredError {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ) {x₀ xHat₀ : Ω → n → ℝ}
    (d : ℕ → q → ℝ) {w : ℕ → Ω → g → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx₀ : ∀ i, Integrable (fun ω ↦ x₀ ω i) μ) (hxHat₀ : ∀ i, Integrable (fun ω ↦ xHat₀ ω i) μ)
    (hw : ∀ k j, Integrable (fun ω ↦ w k ω j) μ) (hv : ∀ k j, Integrable (fun ω ↦ v k ω j) μ)
    (k : ℕ) (i : n) :
    Integrable (fun ω ↦
      noisyUnknownInputState A B G (x₀ ω) d (fun s ↦ w s ω) k i -
        gdmPredState A B C F L (xHat₀ ω)
          (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω)
            (fun s ↦ v s ω) t) k i) μ :=
  (integrable_noisyUnknownInputState A B G d hx₀ hw k i).sub
    (integrable_gdmPredState A B C F L hxHat₀
      (integrable_noisyUnknownInputOutput A B G C D d hx₀ hw hv) k i)

private lemma gdmPredError_vecMean_zero_of_unbiased [DecidableEq q] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ)
    (hFD : F * D = 1) (hLD : L * D = 0) {x₀ xHat₀ : Ω → n → ℝ} {w : ℕ → Ω → g → ℝ}
    {v : ℕ → Ω → p → ℝ} (hx₀ : ∀ i, Integrable (fun ω ↦ x₀ ω i) μ)
    (hxHat₀ : ∀ i, Integrable (fun ω ↦ xHat₀ ω i) μ)
    (hw : ∀ k j, Integrable (fun ω ↦ w k ω j) μ) (hv : ∀ k j, Integrable (fun ω ↦ v k ω j) μ)
    (hw_mean : ∀ k, vecMean μ (w k) = 0) (hv_mean : ∀ k, vecMean μ (v k) = 0)
    (hInit : vecMean μ xHat₀ = vecMean μ x₀) (d : ℕ → q → ℝ) (k : ℕ) :
    vecMean μ (fun ω ↦
      noisyUnknownInputState A B G (x₀ ω) d (fun t ↦ w t ω) k -
        gdmPredState A B C F L (xHat₀ ω)
          (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω)
            (fun s ↦ v s ω) t) k) = 0 := by
  induction k with
  | zero => exact (vecMean_sub hx₀ hxHat₀).trans (by rw [hInit, sub_self])
  | succ k ih =>
    let e : Ω → n → ℝ := fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun t ↦ w t ω) k -
      gdmPredState A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t) k
    have hdiff := integrable_gdmPredError A B G C D F L d hx₀ hxHat₀ hw hv k
    have hAe := integrable_mulVec_coord (gdmErrorMatrix A B C F L) hdiff
    have hGw := integrable_mulVec_coord G (hw k)
    have hKv := integrable_mulVec_coord (gdmCoupledGain A B F L) (hv k)
    have hstep : (fun ω ↦
        noisyUnknownInputState A B G (x₀ ω) d (fun t ↦ w t ω) (k + 1) -
          gdmPredState A B C F L (xHat₀ ω)
            (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω)
              (fun s ↦ v s ω) t) (k + 1)) =
        fun ω ↦ (gdmErrorMatrix A B C F L *ᵥ e ω + G *ᵥ w k ω) -
          gdmCoupledGain A B F L *ᵥ v k ω :=
      funext fun ω ↦ gdmPredError_succ_eq A B G C D F L hFD hLD (x₀ ω) (xHat₀ ω) d
        (fun s ↦ w s ω) (fun s ↦ v s ω) k
    have hsub := vecMean_sub (P := μ)
      (X := fun ω ↦ gdmErrorMatrix A B C F L *ᵥ e ω + G *ᵥ w k ω)
      (Y := fun ω ↦ gdmCoupledGain A B F L *ᵥ v k ω) (fun i ↦ (hAe i).add (hGw i)) hKv
    have hadd := vecMean_add (P := μ) (X := fun ω ↦ gdmErrorMatrix A B C F L *ᵥ e ω)
      (Y := fun ω ↦ G *ᵥ w k ω) hAe hGw
    have hm1 := vecMean_mulVec (P := μ) (gdmErrorMatrix A B C F L) (X := e) hdiff
    have ihk : vecMean μ e = 0 := ih
    rw [hstep]
    exact hsub.trans (by
      rw [hadd, hm1, vecMean_mulVec G (hw k), vecMean_mulVec (gdmCoupledGain A B F L) (hv k),
        ihk, hw_mean k, hv_mean k, mulVec_zero, mulVec_zero, mulVec_zero, add_zero, sub_zero])

private lemma gdmInputEst_vecMean_sub_eq_of_unbiased [DecidableEq q] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ)
    (hFD : F * D = 1) (hLD : L * D = 0) {x₀ xHat₀ : Ω → n → ℝ} {w : ℕ → Ω → g → ℝ}
    {v : ℕ → Ω → p → ℝ} (hx₀ : ∀ i, Integrable (fun ω ↦ x₀ ω i) μ)
    (hxHat₀ : ∀ i, Integrable (fun ω ↦ xHat₀ ω i) μ)
    (hw : ∀ k j, Integrable (fun ω ↦ w k ω j) μ) (hv : ∀ k j, Integrable (fun ω ↦ v k ω j) μ)
    (hw_mean : ∀ k, vecMean μ (w k) = 0) (hv_mean : ∀ k, vecMean μ (v k) = 0)
    (hInit : vecMean μ xHat₀ = vecMean μ x₀) (d : ℕ → q → ℝ) (k : ℕ) :
    vecMean μ (fun ω ↦
      gdmInputEst A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t) k) =
      d k := by
  let e : Ω → n → ℝ := fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun t ↦ w t ω) k -
    gdmPredState A B C F L (xHat₀ ω)
      (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t) k
  have hy := integrable_noisyUnknownInputOutput A B G C D d hx₀ hw hv
  have hdiff := integrable_gdmPredError A B G C D F L d hx₀ hxHat₀ hw hv k
  have hFCe := integrable_mulVec_coord (F * C) hdiff
  have hInp : ∀ j, Integrable (fun ω ↦ gdmInputEst A B C F L (xHat₀ ω)
      (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t)
      k j) μ := fun j ↦ integrable_mulVec_coord F (fun j' ↦
        (hy k j').sub (integrable_mulVec_coord C (integrable_gdmPredState A B C F L hxHat₀ hy k)
          j')) j
  have herr_id : (fun ω ↦ d k - gdmInputEst A B C F L (xHat₀ ω)
      (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t)
      k) = fun ω ↦ -((F * C) *ᵥ e ω) - F *ᵥ v k ω :=
    funext fun ω ↦ sub_gdmInputEst_eq A B G C D F L hFD (x₀ ω) (xHat₀ ω) d
      (fun s ↦ w s ω) (fun s ↦ v s ω) k
  have hsub1 := vecMean_sub (P := μ) (X := fun _ ↦ d k)
    (Y := fun ω ↦ gdmInputEst A B C F L (xHat₀ ω)
      (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t) k)
    (fun j ↦ integrable_const (d k j)) hInp
  have hsub2 := vecMean_sub (P := μ) (X := fun ω ↦ -((F * C) *ᵥ e ω)) (Y := fun ω ↦ F *ᵥ v k ω)
    (fun j ↦ (hFCe j).neg) (integrable_mulVec_coord F (hv k))
  have hm1 := vecMean_mulVec (P := μ) (F * C) (X := e) hdiff
  have he0 := gdmPredError_vecMean_zero_of_unbiased A B G C D F L hFD hLD hx₀ hxHat₀ hw hv hw_mean
    hv_mean hInit d k
  have hd_sub : d k - vecMean μ (fun ω ↦ gdmInputEst A B C F L (xHat₀ ω)
      (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t)
      k) = 0 := by
    rw [← vecMean_const μ (d k)]
    refine hsub1.symm.trans (by
      rw [herr_id]
      exact hsub2.trans (by
        rw [vecMean_neg μ (fun ω ↦ (F * C) *ᵥ e ω), hm1, vecMean_mulVec F (hv k), he0,
          hv_mean k, mulVec_zero, mulVec_zero, neg_zero, sub_zero]))
  exact (sub_eq_zero.mp hd_sub).symm

private lemma gdmFiltState_vecMean_eq_of_unbiased [DecidableEq q] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ)
    (hFD : F * D = 1) (hLD : L * D = 0) {x₀ xHat₀ : Ω → n → ℝ} {w : ℕ → Ω → g → ℝ}
    {v : ℕ → Ω → p → ℝ} (hx₀ : ∀ i, Integrable (fun ω ↦ x₀ ω i) μ)
    (hxHat₀ : ∀ i, Integrable (fun ω ↦ xHat₀ ω i) μ)
    (hw : ∀ k j, Integrable (fun ω ↦ w k ω j) μ) (hv : ∀ k j, Integrable (fun ω ↦ v k ω j) μ)
    (hw_mean : ∀ k, vecMean μ (w k) = 0) (hv_mean : ∀ k, vecMean μ (v k) = 0)
    (hInit : vecMean μ xHat₀ = vecMean μ x₀) (d : ℕ → q → ℝ) (k : ℕ) :
    vecMean μ (fun ω ↦
      gdmFiltState A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t)
        k) =
      vecMean μ (fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun t ↦ w t ω) k) := by
  classical
  let e : Ω → n → ℝ := fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun t ↦ w t ω) k -
    gdmPredState A B C F L (xHat₀ ω)
      (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t) k
  have hy := integrable_noisyUnknownInputOutput A B G C D d hx₀ hw hv
  have hdiff := integrable_gdmPredError A B G C D F L d hx₀ hxHat₀ hw hv k
  have hxHat := integrable_gdmPredState A B C F L hxHat₀ hy k
  have hFiltInt : ∀ i, Integrable (fun ω ↦ gdmFiltState A B C F L (xHat₀ ω)
      (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t)
      k i) μ := fun i ↦ (hxHat i).add (integrable_mulVec_coord L
    (fun j ↦ (hy k j).sub (integrable_mulVec_coord C hxHat j)) i)
  have herr_id : (fun ω ↦
      noisyUnknownInputState A B G (x₀ ω) d (fun t ↦ w t ω) k -
        gdmFiltState A B C F L (xHat₀ ω)
          (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω)
            (fun s ↦ v s ω) t) k) =
      fun ω ↦ (1 - L * C) *ᵥ e ω - L *ᵥ v k ω :=
    funext fun ω ↦ noisyUnknownInputState_sub_gdmFiltState_eq A B G C D F L hLD
      (x₀ ω) (xHat₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) k
  have hsub1 := vecMean_sub (P := μ)
    (X := fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun t ↦ w t ω) k)
    (Y := fun ω ↦ gdmFiltState A B C F L (xHat₀ ω)
      (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t) k)
    (integrable_noisyUnknownInputState A B G d hx₀ hw k) hFiltInt
  have hsub2 := vecMean_sub (P := μ) (X := fun ω ↦ (1 - L * C) *ᵥ e ω) (Y := fun ω ↦ L *ᵥ v k ω)
    (integrable_mulVec_coord (1 - L * C) hdiff) (integrable_mulVec_coord L (hv k))
  have hm1 := vecMean_mulVec (P := μ) (1 - L * C) (X := e) hdiff
  have he0 := gdmPredError_vecMean_zero_of_unbiased A B G C D F L hFD hLD hx₀ hxHat₀ hw hv
    hw_mean hv_mean hInit d k
  have hsub : vecMean μ (fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun t ↦ w t ω) k) -
      vecMean μ (fun ω ↦ gdmFiltState A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω)
          (fun s ↦ v s ω) t) k) = 0 :=
    hsub1.symm.trans (by
      rw [herr_id]
      exact hsub2.trans (by
        rw [hm1, vecMean_mulVec L (hv k), he0, hv_mean k, mulVec_zero, mulVec_zero, sub_zero]))
  exact (sub_eq_zero.mp hsub).symm

private lemma gdm_unbiased_gain_of_k_zero [DecidableEq q] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ)
    {x₀ xHat₀ : Ω → n → ℝ} {w : ℕ → Ω → g → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx₀ : ∀ i, Integrable (fun ω ↦ x₀ ω i) μ)
    (hxHat₀ : ∀ i, Integrable (fun ω ↦ xHat₀ ω i) μ)
    (hv : ∀ k j, Integrable (fun ω ↦ v k ω j) μ) (hv_mean : ∀ k, vecMean μ (v k) = 0)
    (hInit : vecMean μ xHat₀ = vecMean μ x₀)
    (hUnb : ∀ d : ℕ → q → ℝ,
      vecMean μ (fun ω ↦ gdmInputEst A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t) 0) =
        d 0 ∧
      vecMean μ (fun ω ↦ gdmFiltState A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t) 0) =
        vecMean μ (fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun t ↦ w t ω) 0)) :
    F * D = 1 ∧ L * D = 0 := by
  have hdiff0 : vecMean μ (fun ω ↦ x₀ ω - xHat₀ ω) = 0 := by
    rw [vecMean_sub hx₀ hxHat₀, hInit, sub_self]
  have hIntDiff : ∀ i, Integrable (fun ω ↦ (x₀ ω - xHat₀ ω) i) μ := fun i ↦
    (hx₀ i).sub (hxHat₀ i)
  have hFD_d : ∀ u : q → ℝ, (F * D) *ᵥ u = u := fun u ↦ by
    let d : ℕ → q → ℝ := fun _ ↦ u
    have h0 := (hUnb d).1
    have hinn0 : (fun ω ↦ gdmInputEst A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t)
        0) = fun ω ↦ ((F * D) *ᵥ u + (F * C) *ᵥ (x₀ ω - xHat₀ ω)) + F *ᵥ v 0 ω := by
      funext ω
      rw [gdmInputEst_apply, gdmInnov_eq, noisyUnknownInputState_zero, gdmPredState_zero,
        mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec]
    have hIntFC := integrable_mulVec_coord (F * C) hIntDiff
    have ha1 := vecMean_add (P := μ)
      (X := fun ω ↦ (F * D) *ᵥ u + (F * C) *ᵥ (x₀ ω - xHat₀ ω)) (Y := fun ω ↦ F *ᵥ v 0 ω)
      (fun i ↦ (integrable_const (((F * D) *ᵥ u) i)).add (hIntFC i))
      (integrable_mulVec_coord F (hv 0))
    have ha2 := vecMean_add (P := μ) (X := fun _ ↦ (F * D) *ᵥ u)
      (Y := fun ω ↦ (F * C) *ᵥ (x₀ ω - xHat₀ ω))
      (fun i ↦ integrable_const (((F * D) *ᵥ u) i)) hIntFC
    rw [hinn0, ha1, ha2, vecMean_const, vecMean_mulVec (F * C) hIntDiff, vecMean_mulVec F (hv 0),
      hdiff0, hv_mean 0, mulVec_zero, mulVec_zero, add_zero, add_zero] at h0
    exact h0
  have hLD_d : ∀ u : q → ℝ, (L * D) *ᵥ u = 0 := fun u ↦ by
    let d : ℕ → q → ℝ := fun _ ↦ u
    have h0 := (hUnb d).2
    have hfilt0 : (fun ω ↦ gdmFiltState A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t)
        0) = fun ω ↦ ((xHat₀ ω + (L * D) *ᵥ u) + (L * C) *ᵥ (x₀ ω - xHat₀ ω)) + L *ᵥ v 0 ω := by
      funext ω
      rw [gdmFiltState_apply, gdmInnov_eq, noisyUnknownInputState_zero, gdmPredState_zero,
        mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec, ← add_assoc, ← add_assoc]
    have hIntLC := integrable_mulVec_coord (L * C) hIntDiff
    have ha1 := vecMean_add (P := μ)
      (X := fun ω ↦ (xHat₀ ω + (L * D) *ᵥ u) + (L * C) *ᵥ (x₀ ω - xHat₀ ω))
      (Y := fun ω ↦ L *ᵥ v 0 ω)
      (fun i ↦ ((hxHat₀ i).add (integrable_const (((L * D) *ᵥ u) i))).add (hIntLC i))
      (integrable_mulVec_coord L (hv 0))
    have ha2 := vecMean_add (P := μ) (X := fun ω ↦ xHat₀ ω + (L * D) *ᵥ u)
      (Y := fun ω ↦ (L * C) *ᵥ (x₀ ω - xHat₀ ω))
      (fun i ↦ (hxHat₀ i).add (integrable_const (((L * D) *ᵥ u) i))) hIntLC
    have ha3 := vecMean_add (P := μ) (X := xHat₀) (Y := fun _ ↦ (L * D) *ᵥ u)
      hxHat₀ (fun i ↦ integrable_const (((L * D) *ᵥ u) i))
    have hx0 : (fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun t ↦ w t ω) 0) = x₀ := rfl
    rw [hfilt0, ha1, ha2, ha3, vecMean_const, vecMean_mulVec (L * C) hIntDiff,
      vecMean_mulVec L (hv 0), hdiff0, hv_mean 0, mulVec_zero, mulVec_zero, add_zero, add_zero,
      hx0, hInit] at h0
    simpa using congr_arg (· - vecMean μ x₀) h0
  exact ⟨by ext i j; simpa [mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using
      congr_fun (hFD_d (Pi.single j 1)) i,
    by ext i j; simpa [mulVec_single] using congr_fun (hLD_d (Pi.single j 1)) i⟩

/-- **Characterization of stochastic unbiasedness for the Gillijns–De Moor filter**:
for coordinatewise integrable initial states and zero-mean integrable noises `w, v`, the filter
predictions, filtered states, and unknown-input estimates are all unbiased for every unknown-input
sequence `d` and every time step `k` if and only if `𝔼[x̂₀] = 𝔼[x₀]`, `F * D = 1`, and
`L * D = 0`. -/
theorem gdm_unbiased_iff_forall_vecMean_eq [DecidableEq q] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ) {x₀ xHat₀ : Ω → n → ℝ}
    {w : ℕ → Ω → g → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx₀ : ∀ i, Integrable (fun ω ↦ x₀ ω i) μ) (hxHat₀ : ∀ i, Integrable (fun ω ↦ xHat₀ ω i) μ)
    (hw : ∀ k j, Integrable (fun ω ↦ w k ω j) μ) (hv : ∀ k j, Integrable (fun ω ↦ v k ω j) μ)
    (hw_mean : ∀ k, vecMean μ (w k) = 0) (hv_mean : ∀ k, vecMean μ (v k) = 0) :
    (∀ (d : ℕ → q → ℝ) (k : ℕ),
      vecMean μ (fun ω ↦ gdmPredState A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t)
        k) = vecMean μ (fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun t ↦ w t ω) k) ∧
      vecMean μ (fun ω ↦ gdmFiltState A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t)
        k) = vecMean μ (fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun t ↦ w t ω) k) ∧
      vecMean μ (fun ω ↦ gdmInputEst A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t)
        k) = d k) ↔
      vecMean μ xHat₀ = vecMean μ x₀ ∧ F * D = 1 ∧ L * D = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hInit, hFD, hLD⟩ d k ↦ ?_⟩
  · have hInit : vecMean μ xHat₀ = vecMean μ x₀ := by
      simpa [gdmPredState_zero, noisyUnknownInputState_zero] using (h 0 0).1
    have hGain := gdm_unbiased_gain_of_k_zero A B G C D F L hx₀ hxHat₀ hv hv_mean hInit
      fun d ↦ ⟨(h d 0).2.2, (h d 0).2.1⟩
    exact ⟨hInit, hGain.1, hGain.2⟩
  · refine ⟨?_,
      gdmFiltState_vecMean_eq_of_unbiased A B G C D F L hFD hLD hx₀ hxHat₀ hw hv hw_mean hv_mean
        hInit d k,
      gdmInputEst_vecMean_sub_eq_of_unbiased A B G C D F L hFD hLD hx₀ hxHat₀ hw hv hw_mean
        hv_mean hInit d k⟩
    have hdiff := gdmPredError_vecMean_zero_of_unbiased A B G C D F L hFD hLD hx₀ hxHat₀ hw hv
      hw_mean hv_mean hInit d k
    rw [vecMean_sub (integrable_noisyUnknownInputState A B G d hx₀ hw k)
      (integrable_gdmPredState A B C F L hxHat₀
        (integrable_noisyUnknownInputOutput A B G C D d hx₀ hw hv) k),
      sub_eq_zero] at hdiff
    exact hdiff.symm

/-- Under an unbiased initial state estimate `𝔼[x̂₀] = 𝔼[x₀]`, unbiasedness of the unknown-input
and filtered-state estimates across all `d` and `k` holds if and only if `F * D = 1` and
`L * D = 0`. -/
theorem gdmInputEst_gdmFiltState_unbiased_iff_of_init [DecidableEq q] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ)
    {x₀ xHat₀ : Ω → n → ℝ} {w : ℕ → Ω → g → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx₀ : ∀ i, Integrable (fun ω ↦ x₀ ω i) μ) (hxHat₀ : ∀ i, Integrable (fun ω ↦ xHat₀ ω i) μ)
    (hw : ∀ k j, Integrable (fun ω ↦ w k ω j) μ) (hv : ∀ k j, Integrable (fun ω ↦ v k ω j) μ)
    (hw_mean : ∀ k, vecMean μ (w k) = 0) (hv_mean : ∀ k, vecMean μ (v k) = 0)
    (hInit : vecMean μ xHat₀ = vecMean μ x₀) :
    (∀ (d : ℕ → q → ℝ) (k : ℕ),
      vecMean μ (fun ω ↦ gdmInputEst A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t)
        k) = d k ∧
      vecMean μ (fun ω ↦ gdmFiltState A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t)
        k) = vecMean μ (fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun t ↦ w t ω) k)) ↔
      F * D = 1 ∧ L * D = 0 :=
  ⟨fun h ↦ gdm_unbiased_gain_of_k_zero A B G C D F L hx₀ hxHat₀ hv hv_mean hInit fun d ↦ h d 0,
    fun ⟨hFD, hLD⟩ d k ↦ ⟨
      gdmInputEst_vecMean_sub_eq_of_unbiased A B G C D F L hFD hLD hx₀ hxHat₀ hw hv hw_mean
        hv_mean hInit d k,
      gdmFiltState_vecMean_eq_of_unbiased A B G C D F L hFD hLD hx₀ hxHat₀ hw hv hw_mean hv_mean
        hInit d k⟩⟩

/-- Under `𝔼[x̂₀] = 𝔼[x₀]`, `F * D = 1`, and `L * D = 0`, every one-step predicted state estimate
$\widehat{x}_{k+1 \mid k}$ is unbiased. -/
theorem gdmPredState_succ_unbiased_of_init [DecidableEq q] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ) (hFD : F * D = 1)
    (hLD : L * D = 0) {x₀ xHat₀ : Ω → n → ℝ} {w : ℕ → Ω → g → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx₀ : ∀ i, Integrable (fun ω ↦ x₀ ω i) μ) (hxHat₀ : ∀ i, Integrable (fun ω ↦ xHat₀ ω i) μ)
    (hw : ∀ k j, Integrable (fun ω ↦ w k ω j) μ) (hv : ∀ k j, Integrable (fun ω ↦ v k ω j) μ)
    (hw_mean : ∀ k, vecMean μ (w k) = 0) (hv_mean : ∀ k, vecMean μ (v k) = 0)
    (hInit : vecMean μ xHat₀ = vecMean μ x₀) (d : ℕ → q → ℝ) (k : ℕ) :
    vecMean μ (fun ω ↦ gdmPredState A B C F L (xHat₀ ω)
      (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t)
      (k + 1)) =
      vecMean μ (fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun t ↦ w t ω) (k + 1)) := by
  have hdiff := gdmPredError_vecMean_zero_of_unbiased A B G C D F L hFD hLD hx₀ hxHat₀ hw hv
    hw_mean hv_mean hInit d (k + 1)
  rw [vecMean_sub (integrable_noisyUnknownInputState A B G d hx₀ hw (k + 1))
    (integrable_gdmPredState A B C F L hxHat₀ (integrable_noisyUnknownInputOutput A B G C D d hx₀
      hw hv) (k + 1)), sub_eq_zero] at hdiff
  exact hdiff.symm
end StochasticUnbiasedness
end ErrorDecoupling
/-! ### 3. Forward discrete Stein operator and Kronecker bridge -/

section ForwardSteinKronecker
variable {n : Type*} [Fintype n]

/-- Forward discrete-time Stein (covariance Lyapunov) linear operator
$P \mapsto P - A P A^\top$, defined as `Matrix.steinLinearMap Aᵀ`. -/
def forwardSteinMap (A : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
  steinLinearMap Aᵀ
/-- Definitional unfolding of `Matrix.forwardSteinMap`. -/
theorem forwardSteinMap_def (A : Matrix n n ℝ) : forwardSteinMap A = steinLinearMap Aᵀ := by rfl
/-- Evaluation formula `forwardSteinMap A P = P - A * P * Aᵀ`. -/
@[simp, grind =] theorem forwardSteinMap_apply (A P : Matrix n n ℝ) :
    forwardSteinMap A P = P - A * P * Aᵀ := by simp [forwardSteinMap_def]

variable [DecidableEq n]

/-- Infinite forward Stein series $\sum_{k=0}^\infty A^k Q (A^\top)^k$, defined as
`Matrix.steinSeries Aᵀ Q`. -/
noncomputable def forwardSteinSeries (A Q : Matrix n n ℝ) : Matrix n n ℝ := steinSeries Aᵀ Q
/-- Definitional unfolding of `Matrix.forwardSteinSeries`. -/
theorem forwardSteinSeries_def (A Q : Matrix n n ℝ) :
    forwardSteinSeries A Q = steinSeries Aᵀ Q := by rfl
/-- When `A` is Schur stable, `forwardSteinMap A` upgrades to an `ℝ`-linear automorphism with
inverse `forwardSteinSeries A`. -/
noncomputable def IsSchurStable.forwardSteinEquiv {A : Matrix n n ℝ} (hA : A.IsSchurStable) :
    Matrix n n ℝ ≃ₗ[ℝ] Matrix n n ℝ :=
  (isSchurStable_transpose_iff.mpr hA).steinLinearEquiv
/-- Forward application of `IsSchurStable.forwardSteinEquiv` agrees with `forwardSteinMap A`. -/
@[simp] theorem IsSchurStable.forwardSteinEquiv_apply {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (P : Matrix n n ℝ) : IsSchurStable.forwardSteinEquiv hA P = forwardSteinMap A P := by rfl
/-- Inverse application of `IsSchurStable.forwardSteinEquiv` agrees with `forwardSteinSeries A`. -/
@[simp] theorem IsSchurStable.forwardSteinEquiv_symm_apply {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (Q : Matrix n n ℝ) :
    (IsSchurStable.forwardSteinEquiv hA).symm Q = forwardSteinSeries A Q := by rfl
/-- Column-stacking vectorization of the forward Stein operator:
$\mathrm{vec}(P - A P A^\top) = (I - A \otimes A)\,\mathrm{vec}(P)$. -/
theorem vec_forwardSteinMap (A P : Matrix n n ℝ) :
    (forwardSteinMap A P).vec = (1 - A ⊗ₖ A) *ᵥ P.vec := by
  rw [forwardSteinMap_apply, vec_sub, sub_mulVec, one_mulVec, kronecker_mulVec_vec]
/-- If `A` is Schur stable, then `1 - A ⊗ₖ A` is invertible in `Matrix (n × n) (n × n) ℝ`. -/
theorem IsSchurStable.isUnit_one_sub_kronecker {A : Matrix n n ℝ} (hA : A.IsSchurStable) :
    IsUnit (1 - A ⊗ₖ A) := by
  rw [← mulVec_injective_iff_isUnit]
  intro u v huv
  have h1 : (vecLinearEquiv ℝ).symm u = (vecLinearEquiv ℝ).symm v := by
    apply (IsSchurStable.forwardSteinEquiv hA).injective
    rw [IsSchurStable.forwardSteinEquiv_apply, IsSchurStable.forwardSteinEquiv_apply, ← vec_inj,
      vec_forwardSteinMap, vec_forwardSteinMap, vec_vecLinearEquiv_symm, vec_vecLinearEquiv_symm]
    exact huv
  exact (vecLinearEquiv ℝ).symm.injective h1
/-- For Schur-stable `A`, `(1 - A ⊗ₖ A)⁻¹ *ᵥ S.vec = (forwardSteinSeries A S).vec`. -/
theorem IsSchurStable.one_sub_kronecker_inv_mulVec_vec {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (S : Matrix n n ℝ) :
    (1 - A ⊗ₖ A)⁻¹ *ᵥ S.vec = (forwardSteinSeries A S).vec := by
  have hunit : IsUnit (1 - A ⊗ₖ A) := IsSchurStable.isUnit_one_sub_kronecker hA
  apply mulVec_injective_iff_isUnit.mpr hunit
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hunit), one_mulVec,
    ← vec_forwardSteinMap, ← IsSchurStable.forwardSteinEquiv_apply hA,
    ← IsSchurStable.forwardSteinEquiv_symm_apply hA, LinearEquiv.apply_symm_apply]
/-- For Schur-stable `A`, the covariance Stein equation `P = A * P * Aᵀ + S` holds if and only
if `P.vec = (1 - A ⊗ₖ A)⁻¹ *ᵥ S.vec`. -/
theorem IsSchurStable.eq_forwardStein_add_iff_vec_eq {A P S : Matrix n n ℝ}
    (hA : A.IsSchurStable) : P = A * P * Aᵀ + S ↔ P.vec = (1 - A ⊗ₖ A)⁻¹ *ᵥ S.vec := by
  rw [IsSchurStable.one_sub_kronecker_inv_mulVec_vec hA, vec_inj, ← sub_eq_iff_eq_add',
    ← forwardSteinMap_apply, ← IsSchurStable.forwardSteinEquiv_apply hA,
    ← IsSchurStable.forwardSteinEquiv_symm_apply hA]
  exact ⟨fun h ↦ h ▸ (((IsSchurStable.forwardSteinEquiv hA).symm_apply_apply P).symm),
    fun h ↦ h ▸ ((IsSchurStable.forwardSteinEquiv hA).apply_symm_apply S)⟩
end ForwardSteinKronecker
end PaperLib.Matrix
/-! ### 4. Vector outer moments and stationary innovation autocovariance -/

namespace PaperLib.ProbabilityTheory
open PaperLib.Matrix

section VecOuterMoment
variable {Ω ι κ ι' κ' : Type*} [MeasurableSpace Ω]

/-- Coordinatewise outer second-moment matrix $\mathbb{E}[X Y^\top]_{i,j} =
\int_\Omega X(\omega)_i Y(\omega)_j\,d\mu(\omega)$. -/
noncomputable def vecOuterMoment (μ : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    Matrix ι κ ℝ := Matrix.of fun i j ↦ ∫ ω, X ω i * Y ω j ∂μ
/-- Definitional unfolding of `ProbabilityTheory.vecOuterMoment`. -/
theorem vecOuterMoment_def (μ : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    vecOuterMoment μ X Y = Matrix.of fun i j ↦ ∫ ω, X ω i * Y ω j ∂μ := by rfl
/-- Entry `(i, j)` of `ProbabilityTheory.vecOuterMoment μ X Y`. -/
@[simp, grind =] theorem vecOuterMoment_apply (μ : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ)
    (i : ι) (j : κ) : vecOuterMoment μ X Y i j = ∫ ω, X ω i * Y ω j ∂μ := by rfl
/-- Left additivity of `ProbabilityTheory.vecOuterMoment` under coordinatewise $L^2(\mu)$
membership. -/
theorem vecOuterMoment_add_left {μ : Measure Ω} {X₁ X₂ : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX₁ : ∀ i, MemLp (fun ω ↦ X₁ ω i) 2 μ) (hX₂ : ∀ i, MemLp (fun ω ↦ X₂ ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) :
    vecOuterMoment μ (fun ω ↦ X₁ ω + X₂ ω) Y = vecOuterMoment μ X₁ Y + vecOuterMoment μ X₂ Y := by
  ext i j; simp only [vecOuterMoment_apply, Pi.add_apply, add_mul, Matrix.add_apply]
  exact integral_add ((hX₁ i).integrable_mul (hY j)) ((hX₂ i).integrable_mul (hY j))
/-- Right additivity of `ProbabilityTheory.vecOuterMoment` under coordinatewise $L^2(\mu)$
membership. -/
theorem vecOuterMoment_add_right {μ : Measure Ω} {X : Ω → ι → ℝ} {Y₁ Y₂ : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY₁ : ∀ j, MemLp (fun ω ↦ Y₁ ω j) 2 μ)
    (hY₂ : ∀ j, MemLp (fun ω ↦ Y₂ ω j) 2 μ) :
    vecOuterMoment μ X (fun ω ↦ Y₁ ω + Y₂ ω) = vecOuterMoment μ X Y₁ + vecOuterMoment μ X Y₂ := by
  ext i j; simp only [vecOuterMoment_apply, Pi.add_apply, mul_add, Matrix.add_apply]
  exact integral_add ((hX i).integrable_mul (hY₁ j)) ((hX i).integrable_mul (hY₂ j))
/-- Left subtraction linearity of `ProbabilityTheory.vecOuterMoment`. -/
theorem vecOuterMoment_sub_left {μ : Measure Ω} {X₁ X₂ : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX₁ : ∀ i, MemLp (fun ω ↦ X₁ ω i) 2 μ) (hX₂ : ∀ i, MemLp (fun ω ↦ X₂ ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) :
    vecOuterMoment μ (fun ω ↦ X₁ ω - X₂ ω) Y = vecOuterMoment μ X₁ Y - vecOuterMoment μ X₂ Y := by
  ext i j; simp only [vecOuterMoment_apply, Pi.sub_apply, sub_mul, Matrix.sub_apply]
  exact integral_sub ((hX₁ i).integrable_mul (hY j)) ((hX₂ i).integrable_mul (hY j))
/-- Right subtraction linearity of `ProbabilityTheory.vecOuterMoment`. -/
theorem vecOuterMoment_sub_right {μ : Measure Ω} {X : Ω → ι → ℝ} {Y₁ Y₂ : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY₁ : ∀ j, MemLp (fun ω ↦ Y₁ ω j) 2 μ)
    (hY₂ : ∀ j, MemLp (fun ω ↦ Y₂ ω j) 2 μ) :
    vecOuterMoment μ X (fun ω ↦ Y₁ ω - Y₂ ω) = vecOuterMoment μ X Y₁ - vecOuterMoment μ X Y₂ := by
  ext i j; simp only [vecOuterMoment_apply, Pi.sub_apply, mul_sub, Matrix.sub_apply]
  exact integral_sub ((hX i).integrable_mul (hY₁ j)) ((hX i).integrable_mul (hY₂ j))
/-- Left negation equivariance of `ProbabilityTheory.vecOuterMoment`. -/
@[simp] theorem vecOuterMoment_neg_left (μ : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    vecOuterMoment μ (fun ω ↦ -X ω) Y = -vecOuterMoment μ X Y := by ext i j; simp [integral_neg]
/-- Right negation equivariance of `ProbabilityTheory.vecOuterMoment`. -/
@[simp] theorem vecOuterMoment_neg_right (μ : Measure Ω) (X : Ω → ι → ℝ) (Y : Ω → κ → ℝ) :
    vecOuterMoment μ X (fun ω ↦ -Y ω) = -vecOuterMoment μ X Y := by ext i j; simp [integral_neg]
/-- Matrix equivariance $\mathbb{E}[(M X)(N Y)^\top] = M\,\mathbb{E}[X Y^\top]\,N^\top$ under
coordinatewise $L^2(\mu)$ membership. -/
theorem vecOuterMoment_mulVec [Fintype ι] [Fintype κ] {μ : Measure Ω}
    (M : Matrix ι' ι ℝ) (N : Matrix κ' κ ℝ) {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) :
    vecOuterMoment μ (fun ω ↦ M *ᵥ X ω) (fun ω ↦ N *ᵥ Y ω) =
      M * vecOuterMoment μ X Y * Nᵀ := by
  ext i' j'
  simp only [vecOuterMoment_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.transpose_apply]
  have hint : ∀ a b, Integrable (fun ω ↦ M i' a * X ω a * (N j' b * Y ω b)) μ :=
    fun a b ↦ (((hX a).integrable_mul (hY b)).const_mul (M i' a * N j' b)).congr
      (Eventually.of_forall fun ω ↦ by dsimp; ring)
  have hpt : (fun ω ↦ (∑ a, M i' a * X ω a) * ∑ b, N j' b * Y ω b) =
      fun ω ↦ ∑ a, ∑ b, M i' a * X ω a * (N j' b * Y ω b) :=
    funext fun ω ↦ by simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hL : (∫ ω, (∑ a, M i' a * X ω a) * ∑ b, N j' b * Y ω b ∂μ) =
      ∑ a, ∑ b, M i' a * N j' b * ∫ ω, X ω a * Y ω b ∂μ := by
    rw [hpt, integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ hint a b]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun b _ ↦ hint a b]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h1 : (fun ω ↦ M i' a * X ω a * (N j' b * Y ω b)) =
        fun ω ↦ (M i' a * N j' b) * (X ω a * Y ω b) := funext fun ω ↦ by ring
    rw [h1, integral_const_mul]
  rw [hL, Finset.sum_comm]; simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
private theorem vecOuterMoment_mulVec_left [Fintype ι] {μ : Measure Ω}
    (M : Matrix ι' ι ℝ) {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) [Finite κ] :
    vecOuterMoment μ (fun ω ↦ M *ᵥ X ω) Y = M * vecOuterMoment μ X Y := by
  classical
  cases nonempty_fintype κ
  have h1 : (fun ω ↦ (1 : Matrix κ κ ℝ) *ᵥ Y ω) = Y := funext fun ω ↦ one_mulVec (Y ω)
  exact (congrArg (vecOuterMoment μ (fun ω ↦ M *ᵥ X ω)) h1.symm).trans
    ((vecOuterMoment_mulVec M 1 hX hY).trans (by simp))
private theorem vecOuterMoment_mulVec_right [Fintype κ] {μ : Measure Ω}
    (N : Matrix κ' κ ℝ) {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) [Finite ι] :
    vecOuterMoment μ X (fun ω ↦ N *ᵥ Y ω) = vecOuterMoment μ X Y * Nᵀ := by
  classical
  cases nonempty_fintype ι
  have h1 : (fun ω ↦ (1 : Matrix ι ι ℝ) *ᵥ X ω) = X := funext fun ω ↦ one_mulVec (X ω)
  exact (congrArg (vecOuterMoment μ · (fun ω ↦ N *ᵥ Y ω)) h1.symm).trans
    ((vecOuterMoment_mulVec 1 N hX hY).trans (by simp))
/-- Finite-sum left linearity of `ProbabilityTheory.vecOuterMoment`. -/
theorem vecOuterMoment_sum_left {α : Type*} (s : Finset α) {μ : Measure Ω}
    {X : α → Ω → ι → ℝ} {Y : Ω → κ → ℝ} (hX : ∀ a ∈ s, ∀ i, MemLp (fun ω ↦ X a ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) :
    vecOuterMoment μ (fun ω ↦ ∑ a ∈ s, X a ω) Y = ∑ a ∈ s, vecOuterMoment μ (X a) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; simp [vecOuterMoment_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : ∀ i, MemLp (fun ω ↦ X a ω i) 2 μ := hX a (Finset.mem_insert_self a s)
    have h2 : ∀ i, MemLp (fun ω ↦ (∑ b ∈ s, X b ω) i) 2 μ := fun i ↦ by
      simpa using memLp_finsetSum s fun b hb ↦ hX b (Finset.mem_insert_of_mem hb) i
    have hsum_fn : (fun ω ↦ ∑ b ∈ insert a s, X b ω) = fun ω ↦ X a ω + ∑ b ∈ s, X b ω := by
      funext ω; simp [Finset.sum_insert ha]
    have hadd := vecOuterMoment_add_left h1 h2 hY
    rw [hsum_fn]
    exact hadd.trans (congrArg (vecOuterMoment μ (X a) Y + ·)
      (ih fun b hb ↦ hX b (Finset.mem_insert_of_mem hb)))
/-- If `X` and `Y` are coordinatewise $L^2(\mu)$, uncorrelated, and `X` (or `Y`) has zero mean on
a probability space, then their outer second moment vanishes: `vecOuterMoment μ X Y = 0`. -/
theorem vecOuterMoment_eq_zero_of_isVecUncorrelated {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) (hXY : IsVecUncorrelated μ X Y)
    (hmean : vecMean μ X = 0 ∨ vecMean μ Y = 0) : vecOuterMoment μ X Y = 0 := by
  ext i j
  have hcov := covariance_eq_sub (hX i) (hY j); rw [hXY i j] at hcov
  change 0 = (∫ ω, X ω i * Y ω j ∂μ) - (∫ ω, X ω i ∂μ) * (∫ ω, Y ω j ∂μ) at hcov
  rcases hmean with hmX | hmY
  · have hi : ∫ ω, X ω i ∂μ = 0 := by simpa [vecMean_apply] using congr_fun hmX i
    rw [hi, zero_mul, sub_zero] at hcov; simpa [vecOuterMoment_apply] using hcov.symm
  · have hj : ∫ ω, Y ω j ∂μ = 0 := by simpa [vecMean_apply] using congr_fun hmY j
    rw [hj, mul_zero, sub_zero] at hcov; simpa [vecOuterMoment_apply] using hcov.symm
/-- For a zero-mean coordinatewise $L^2(\mu)$ random vector on a probability space, the diagonal
outer second moment equals the covariance matrix: `vecOuterMoment μ X X = vecCov μ X`. -/
theorem vecOuterMoment_self_eq_vecCov {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ι → ℝ} (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hmean : vecMean μ X = 0) :
    vecOuterMoment μ X X = vecCov μ X := by
  ext i j; rw [vecOuterMoment_apply, vecCov_apply, covariance_eq_sub (hX i) (hX j)]
  have hi : ∫ ω, X ω i ∂μ = 0 := by simpa [vecMean_apply] using congr_fun hmean i
  change ∫ ω, X ω i * X ω j ∂μ = (∫ ω, X ω i * X ω j ∂μ) - (∫ ω, X ω i ∂μ) * (∫ ω, X ω j ∂μ)
  rw [hi, zero_mul, sub_zero]
end VecOuterMoment
section StationaryAutocovariance
variable {n p q g Ω : Type*} [Fintype n] [Fintype p] [Fintype q] [Fintype g] [MeasurableSpace Ω]

private lemma memLp_noisyUnknownInputState {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) {x₀ : Ω → n → ℝ}
    (d : ℕ → q → ℝ) {w : ℕ → Ω → g → ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 μ) (hw : ∀ k j, MemLp (fun ω ↦ w k ω j) 2 μ) :
    ∀ k i, MemLp (fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun t ↦ w t ω) k i) 2 μ
  | 0, i => hx₀ i
  | k + 1, i =>
    ((memLp_mulVec A (memLp_noisyUnknownInputState A B G d hx₀ hw k) i).add
      (memLp_const ((B *ᵥ d k) i))).add (memLp_mulVec G (hw k) i)

omit [Fintype p] in
private lemma memLp_noisyUnknownInputOutput {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) {x₀ : Ω → n → ℝ} (d : ℕ → q → ℝ) {w : ℕ → Ω → g → ℝ}
    {v : ℕ → Ω → p → ℝ} (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hw : ∀ k j, MemLp (fun ω ↦ w k ω j) 2 μ) (hv : ∀ k j, MemLp (fun ω ↦ v k ω j) 2 μ)
    (k : ℕ) (i : p) :
    MemLp (fun ω ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω)
      k i) 2 μ :=
  ((memLp_mulVec C (memLp_noisyUnknownInputState A B G d hx₀ hw k) i).add
    (memLp_const ((D *ᵥ d k) i))).add (hv k i)

omit [Fintype g] in
private lemma memLp_gdmPredState {μ : Measure Ω}
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : Matrix p n ℝ) (F : Matrix q p ℝ)
    (L : Matrix n p ℝ) {xHat₀ : Ω → n → ℝ} {y : ℕ → Ω → p → ℝ}
    (hxHat₀ : ∀ i, MemLp (fun ω ↦ xHat₀ ω i) 2 μ) (hy : ∀ k j, MemLp (fun ω ↦ y k ω j) 2 μ) :
    ∀ k i, MemLp (fun ω ↦ gdmPredState A B C F L (xHat₀ ω) (fun s ↦ y s ω) k i) 2 μ
  | 0, i => hxHat₀ i
  | k + 1, i => by
    have hx := memLp_gdmPredState A B C F L hxHat₀ hy k
    have hinn : ∀ j, MemLp (fun ω ↦ gdmInnov A B C F L (xHat₀ ω) (fun s ↦ y s ω) k j) 2 μ :=
      fun j ↦ (hy k j).sub (memLp_mulVec C hx j)
    have hfilt : ∀ j, MemLp (fun ω ↦ gdmFiltState A B C F L (xHat₀ ω) (fun s ↦ y s ω) k j) 2 μ :=
      fun j ↦ (hx j).add (memLp_mulVec L hinn j)
    exact (memLp_mulVec A hfilt i).add (memLp_mulVec B (fun j ↦ memLp_mulVec F hinn j) i)

private lemma memLp_gdmPredError {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ)
    {x₀ xHat₀ : Ω → n → ℝ} (d : ℕ → q → ℝ) {w : ℕ → Ω → g → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 μ) (hxHat₀ : ∀ i, MemLp (fun ω ↦ xHat₀ ω i) 2 μ)
    (hw : ∀ k j, MemLp (fun ω ↦ w k ω j) 2 μ) (hv : ∀ k j, MemLp (fun ω ↦ v k ω j) 2 μ)
    (k : ℕ) (i : n) :
    MemLp (fun ω ↦
      noisyUnknownInputState A B G (x₀ ω) d (fun s ↦ w s ω) k i -
        gdmPredState A B C F L (xHat₀ ω)
          (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω)
            (fun s ↦ v s ω) t) k i) 2 μ :=
  (memLp_noisyUnknownInputState A B G d hx₀ hw k i).sub
    (memLp_gdmPredState A B C F L hxHat₀
      (memLp_noisyUnknownInputOutput A B G C D d hx₀ hw hv) k i)

private lemma memLp_gdmDecoupledInnov {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ) (C : Matrix p n ℝ)
    (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ)
    {x₀ xHat₀ : Ω → n → ℝ} (d : ℕ → q → ℝ) {w : ℕ → Ω → g → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 μ) (hxHat₀ : ∀ i, MemLp (fun ω ↦ xHat₀ ω i) 2 μ)
    (hw : ∀ k j, MemLp (fun ω ↦ w k ω j) 2 μ) (hv : ∀ k j, MemLp (fun ω ↦ v k ω j) 2 μ)
    (k : ℕ) (i : n) :
    MemLp (fun ω ↦ gdmDecoupledInnov A B C F L (xHat₀ ω)
      (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t)
      k i) 2 μ := by
  have hy := memLp_noisyUnknownInputOutput A B G C D d hx₀ hw hv
  have hx := memLp_gdmPredState A B C F L hxHat₀ hy k
  exact memLp_mulVec L (fun j ↦ (hy k j).sub (memLp_mulVec C hx j)) i

private lemma isVecUncorrelated_gdmPredError_noise [DecidableEq q] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ)
    (hFD : F * D = 1) (hLD : L * D = 0) {x₀ xHat₀ : Ω → n → ℝ} (d : ℕ → q → ℝ)
    {w : ℕ → Ω → g → ℝ} {v : ℕ → Ω → p → ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 μ) (hxHat₀ : ∀ i, MemLp (fun ω ↦ xHat₀ ω i) 2 μ)
    (hw : ∀ k j, MemLp (fun ω ↦ w k ω j) 2 μ) (hv : ∀ k j, MemLp (fun ω ↦ v k ω j) 2 μ)
    (hww : ∀ k l, k ≠ l → IsVecUncorrelated μ (w k) (w l))
    (hvv : ∀ k l, k ≠ l → IsVecUncorrelated μ (v k) (v l))
    (hwv : ∀ k l, IsVecUncorrelated μ (w k) (v l))
    (hew : ∀ k, IsVecUncorrelated μ (fun ω ↦ x₀ ω - xHat₀ ω) (w k))
    (hev : ∀ k, IsVecUncorrelated μ (fun ω ↦ x₀ ω - xHat₀ ω) (v k)) :
    ∀ k l, k ≤ l →
      IsVecUncorrelated μ
        (fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun s ↦ w s ω) k -
          gdmPredState A B C F L (xHat₀ ω)
            (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω)
              (fun s ↦ v s ω) t) k) (w l) ∧
      IsVecUncorrelated μ
        (fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun s ↦ w s ω) k -
          gdmPredState A B C F L (xHat₀ ω)
            (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω)
              (fun s ↦ v s ω) t) k) (v l) := by
  intro k
  induction k with
  | zero => intro l _; exact ⟨hew l, hev l⟩
  | succ k ih =>
    intro l hkl
    have ihk := ih l (Nat.le_of_succ_le hkl); have hne : k ≠ l := Nat.ne_of_lt hkl
    let e : Ω → n → ℝ := fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun s ↦ w s ω) k -
      gdmPredState A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t) k
    have he := memLp_gdmPredError A B G C D F L d hx₀ hxHat₀ hw hv k
    have hAe := memLp_mulVec (gdmErrorMatrix A B C F L) he; have hGw := memLp_mulVec G (hw k)
    have hKv := memLp_mulVec (gdmCoupledGain A B F L) (hv k)
    have hstep : (fun ω ↦
        noisyUnknownInputState A B G (x₀ ω) d (fun s ↦ w s ω) (k + 1) -
          gdmPredState A B C F L (xHat₀ ω)
            (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω)
              (fun s ↦ v s ω) t) (k + 1)) =
        fun ω ↦ (gdmErrorMatrix A B C F L *ᵥ e ω + G *ᵥ w k ω) -
          gdmCoupledGain A B F L *ᵥ v k ω :=
      funext fun ω ↦ gdmPredError_succ_eq A B G C D F L hFD hLD (x₀ ω) (xHat₀ ω) d
        (fun s ↦ w s ω) (fun s ↦ v s ω) k
    rw [hstep]
    exact ⟨isVecUncorrelated_sub_left (fun i ↦ (hAe i).add (hGw i)) hKv (hw l)
        (isVecUncorrelated_add_left hAe hGw (hw l)
          (isVecUncorrelated_mulVec_left he (hw l) ihk.1 _)
          (isVecUncorrelated_mulVec_left (hw k) (hw l) (hww k l hne) G))
        (isVecUncorrelated_mulVec_left (hv k) (hw l) (hwv l k).symm _),
      isVecUncorrelated_sub_left (fun i ↦ (hAe i).add (hGw i)) hKv (hv l)
        (isVecUncorrelated_add_left hAe hGw (hv l)
          (isVecUncorrelated_mulVec_left he (hv l) ihk.2 _)
          (isVecUncorrelated_mulVec_left (hw k) (hv l) (hwv k l) G))
        (isVecUncorrelated_mulVec_left (hv k) (hv l) (hvv k l hne) _)⟩

/-- **Stationary prediction-error propagation theorem**: under `F * D = 1`, `L * D = 0`,
zero-mean second-order uncorrelated noises `(w, v)` with covariances `(Q, R)`, and steady-state
initial error covariance `P` solving `P = A_c * P * A_cᵀ + G * Q * Gᵀ + K * R * Kᵀ`, the
prediction error `ePred k` is coordinatewise $L^2(\mu)$, zero-mean, and has constant covariance
and outer second moment `P` for every unknown input `d` and time `k`. -/
theorem gdmPredError_stationary_moments [DecidableEq q] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ)
    (hFD : F * D = 1) (hLD : L * D = 0) {x₀ xHat₀ : Ω → n → ℝ} {w : ℕ → Ω → g → ℝ}
    {v : ℕ → Ω → p → ℝ} {P : Matrix n n ℝ} {Q : Matrix g g ℝ} {R : Matrix p p ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 μ) (hxHat₀ : ∀ i, MemLp (fun ω ↦ xHat₀ ω i) 2 μ)
    (he₀_mean : vecMean μ (fun ω ↦ x₀ ω - xHat₀ ω) = 0)
    (he₀_cov : vecCov μ (fun ω ↦ x₀ ω - xHat₀ ω) = P)
    (hw : ∀ k j, MemLp (fun ω ↦ w k ω j) 2 μ) (hv : ∀ k j, MemLp (fun ω ↦ v k ω j) 2 μ)
    (hw_mean : ∀ k, vecMean μ (w k) = 0) (hv_mean : ∀ k, vecMean μ (v k) = 0)
    (hw_cov : ∀ k, vecCov μ (w k) = Q) (hv_cov : ∀ k, vecCov μ (v k) = R)
    (hww : ∀ k l, k ≠ l → IsVecUncorrelated μ (w k) (w l))
    (hvv : ∀ k l, k ≠ l → IsVecUncorrelated μ (v k) (v l))
    (hwv : ∀ k l, IsVecUncorrelated μ (w k) (v l))
    (hew : ∀ k, IsVecUncorrelated μ (fun ω ↦ x₀ ω - xHat₀ ω) (w k))
    (hev : ∀ k, IsVecUncorrelated μ (fun ω ↦ x₀ ω - xHat₀ ω) (v k))
    (hStein : P = gdmErrorMatrix A B C F L * P * (gdmErrorMatrix A B C F L)ᵀ +
      G * Q * Gᵀ + gdmCoupledGain A B F L * R * (gdmCoupledGain A B F L)ᵀ)
    (d : ℕ → q → ℝ) (k : ℕ) :
    (∀ i, MemLp (fun ω ↦
      noisyUnknownInputState A B G (x₀ ω) d (fun s ↦ w s ω) k i -
        gdmPredState A B C F L (xHat₀ ω)
          (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω)
            (fun s ↦ v s ω) t) k i) 2 μ) ∧
    vecMean μ (fun ω ↦
      noisyUnknownInputState A B G (x₀ ω) d (fun s ↦ w s ω) k -
        gdmPredState A B C F L (xHat₀ ω)
          (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω)
            (fun s ↦ v s ω) t) k) = 0 ∧
    vecCov μ (fun ω ↦
      noisyUnknownInputState A B G (x₀ ω) d (fun s ↦ w s ω) k -
        gdmPredState A B C F L (xHat₀ ω)
          (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω)
            (fun s ↦ v s ω) t) k) = P ∧
    vecOuterMoment μ
      (fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun s ↦ w s ω) k -
        gdmPredState A B C F L (xHat₀ ω)
          (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω)
            (fun s ↦ v s ω) t) k)
      (fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun s ↦ w s ω) k -
        gdmPredState A B C F L (xHat₀ ω)
          (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω)
            (fun s ↦ v s ω) t) k) = P := by
  have hx₀_int := fun i ↦ (hx₀ i).integrable one_le_two
  have hxHat₀_int := fun i ↦ (hxHat₀ i).integrable one_le_two
  have hw_int := fun k j ↦ (hw k j).integrable one_le_two
  have hv_int := fun k j ↦ (hv k j).integrable one_le_two
  have hInit : vecMean μ xHat₀ = vecMean μ x₀ := by
    rw [vecMean_sub hx₀_int hxHat₀_int, sub_eq_zero] at he₀_mean; exact he₀_mean.symm
  have hmem := memLp_gdmPredError A B G C D F L d hx₀ hxHat₀ hw hv k
  have hmean := gdmPredError_vecMean_zero_of_unbiased A B G C D F L hFD hLD hx₀_int hxHat₀_int
    hw_int hv_int hw_mean hv_mean hInit d k
  have hcov : vecCov μ (fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun s ↦ w s ω) k -
      gdmPredState A B C F L (xHat₀ ω) (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d
        (fun s ↦ w s ω) (fun s ↦ v s ω) t) k) = P := by
    induction k with
    | zero => simpa [noisyUnknownInputState_zero, gdmPredState_zero] using he₀_cov
    | succ k ih =>
      let e : Ω → n → ℝ := fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun s ↦ w s ω) k -
        gdmPredState A B C F L (xHat₀ ω)
          (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t) k
      have he := memLp_gdmPredError A B G C D F L d hx₀ hxHat₀ hw hv k
      have hAe := memLp_mulVec (gdmErrorMatrix A B C F L) he; have hGw := memLp_mulVec G (hw k)
      have hKv := memLp_mulVec (gdmCoupledGain A B F L) (hv k)
      have hunc := isVecUncorrelated_gdmPredError_noise A B G C D F L hFD hLD d hx₀ hxHat₀ hw hv
        hww hvv hwv hew hev k k le_rfl
      have heGw : IsVecUncorrelated μ (fun ω ↦ gdmErrorMatrix A B C F L *ᵥ e ω)
          (fun ω ↦ G *ᵥ w k ω) :=
        isVecUncorrelated_mulVec_right hAe (hw k)
          (isVecUncorrelated_mulVec_left he (hw k) hunc.1 _) G
      have heKv : IsVecUncorrelated μ (fun ω ↦ gdmErrorMatrix A B C F L *ᵥ e ω + G *ᵥ w k ω)
          (fun ω ↦ -(gdmCoupledGain A B F L *ᵥ v k ω)) :=
        isVecUncorrelated_neg_right (isVecUncorrelated_add_left hAe hGw hKv
          (isVecUncorrelated_mulVec_right hAe (hv k)
            (isVecUncorrelated_mulVec_left he (hv k) hunc.2 _) _)
          (isVecUncorrelated_mulVec_right hGw (hv k)
            (isVecUncorrelated_mulVec_left (hw k) (hv k) (hwv k k) G) _))
      have hstep : (fun ω ↦
          noisyUnknownInputState A B G (x₀ ω) d (fun s ↦ w s ω) (k + 1) -
            gdmPredState A B C F L (xHat₀ ω)
              (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω)
                (fun s ↦ v s ω) t) (k + 1)) =
          fun ω ↦ (gdmErrorMatrix A B C F L *ᵥ e ω + G *ᵥ w k ω) +
            (-(gdmCoupledGain A B F L *ᵥ v k ω)) := funext fun ω ↦ by
        rw [gdmPredError_succ_eq A B G C D F L hFD hLD (x₀ ω) (xHat₀ ω) d
          (fun s ↦ w s ω) (fun s ↦ v s ω) k, sub_eq_add_neg]
      have hneg_cov : vecCov μ (fun ω ↦ -(gdmCoupledGain A B F L *ᵥ v k ω)) =
          vecCov μ (fun ω ↦ gdmCoupledGain A B F L *ᵥ v k ω) := by
        ext i j; simp [covariance_fun_neg_left, covariance_fun_neg_right]
      have hadd1 := vecCov_add_of_isVecUncorrelated (P := μ)
        (X := fun ω ↦ gdmErrorMatrix A B C F L *ᵥ e ω + G *ᵥ w k ω)
        (Y := fun ω ↦ -(gdmCoupledGain A B F L *ᵥ v k ω))
        (fun i ↦ (hAe i).add (hGw i)) (fun i ↦ (hKv i).neg) heKv
      have hadd2 := vecCov_add_of_isVecUncorrelated (P := μ)
        (X := fun ω ↦ gdmErrorMatrix A B C F L *ᵥ e ω) (Y := fun ω ↦ G *ᵥ w k ω) hAe hGw heGw
      have hcov_e := vecCov_mulVec (P := μ) (gdmErrorMatrix A B C F L) (X := e) he
      have ihk : vecCov μ e = P :=
        ih he (gdmPredError_vecMean_zero_of_unbiased A B G C D F L hFD hLD hx₀_int hxHat₀_int
          hw_int hv_int hw_mean hv_mean hInit d k)
      rw [hstep]
      exact hadd1.trans (by
        rw [hadd2, hneg_cov, hcov_e, vecCov_mulVec G (hw k), vecCov_mulVec _ (hv k),
          ihk, hw_cov k, hv_cov k]
        exact hStein.symm)
  exact ⟨hmem, hmean, hcov, (vecOuterMoment_self_eq_vecCov hmem hmean).trans hcov⟩

/-- **Same-time decoupled innovation covariance**: under the stationary assumptions of
`gdmPredError_stationary_moments`,
$\mathbb{E}[\mathcal{Y}_k \mathcal{Y}_k^\top] = (L C) P (L C)^\top + L R L^\top$, independent of
both `d` and `k`. -/
theorem gdmDecoupledInnov_vecOuterMoment_self [DecidableEq q] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (G : Matrix n g ℝ)
    (C : Matrix p n ℝ) (D : Matrix p q ℝ) (F : Matrix q p ℝ) (L : Matrix n p ℝ)
    (hFD : F * D = 1) (hLD : L * D = 0) {x₀ xHat₀ : Ω → n → ℝ} {w : ℕ → Ω → g → ℝ}
    {v : ℕ → Ω → p → ℝ} {P : Matrix n n ℝ} {Q : Matrix g g ℝ} {R : Matrix p p ℝ}
    (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 μ) (hxHat₀ : ∀ i, MemLp (fun ω ↦ xHat₀ ω i) 2 μ)
    (he₀_mean : vecMean μ (fun ω ↦ x₀ ω - xHat₀ ω) = 0)
    (he₀_cov : vecCov μ (fun ω ↦ x₀ ω - xHat₀ ω) = P)
    (hw : ∀ k j, MemLp (fun ω ↦ w k ω j) 2 μ) (hv : ∀ k j, MemLp (fun ω ↦ v k ω j) 2 μ)
    (hw_mean : ∀ k, vecMean μ (w k) = 0) (hv_mean : ∀ k, vecMean μ (v k) = 0)
    (hw_cov : ∀ k, vecCov μ (w k) = Q) (hv_cov : ∀ k, vecCov μ (v k) = R)
    (hww : ∀ k l, k ≠ l → IsVecUncorrelated μ (w k) (w l))
    (hvv : ∀ k l, k ≠ l → IsVecUncorrelated μ (v k) (v l))
    (hwv : ∀ k l, IsVecUncorrelated μ (w k) (v l))
    (hew : ∀ k, IsVecUncorrelated μ (fun ω ↦ x₀ ω - xHat₀ ω) (w k))
    (hev : ∀ k, IsVecUncorrelated μ (fun ω ↦ x₀ ω - xHat₀ ω) (v k))
    (hStein : P = gdmErrorMatrix A B C F L * P * (gdmErrorMatrix A B C F L)ᵀ +
      G * Q * Gᵀ + gdmCoupledGain A B F L * R * (gdmCoupledGain A B F L)ᵀ)
    (d : ℕ → q → ℝ) (k : ℕ) :
    vecOuterMoment μ
      (fun ω ↦ gdmDecoupledInnov A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t) k)
      (fun ω ↦ gdmDecoupledInnov A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t)
        k) =
      (L * C) * P * (L * C)ᵀ + L * R * Lᵀ := by
  let e : Ω → n → ℝ := fun ω ↦ noisyUnknownInputState A B G (x₀ ω) d (fun s ↦ w s ω) k -
    gdmPredState A B C F L (xHat₀ ω)
      (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t) k
  have hm := gdmPredError_stationary_moments A B G C D F L hFD hLD hx₀ hxHat₀ he₀_mean he₀_cov
    hw hv hw_mean hv_mean hw_cov hv_cov hww hvv hwv hew hev hStein d k
  have hunc := (isVecUncorrelated_gdmPredError_noise A B G C D F L hFD hLD d hx₀ hxHat₀ hw hv
    hww hvv hwv hew hev k k le_rfl).2
  have hLCe := memLp_mulVec (L * C) hm.1; have hLv := memLp_mulVec L (hv k)
  have hY : (fun ω ↦ gdmDecoupledInnov A B C F L (xHat₀ ω)
      (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t) k) =
      fun ω ↦ (L * C) *ᵥ e ω + L *ᵥ v k ω :=
    funext fun ω ↦ gdmDecoupledInnov_eq A B G C D F L hLD (x₀ ω) (xHat₀ ω) d
      (fun s ↦ w s ω) (fun s ↦ v s ω) k
  have hcross1 : vecOuterMoment μ (fun ω ↦ (L * C) *ᵥ e ω) (fun ω ↦ L *ᵥ v k ω) = 0 :=
    vecOuterMoment_eq_zero_of_isVecUncorrelated hLCe hLv
      (isVecUncorrelated_mulVec_right hLCe (hv k) (isVecUncorrelated_mulVec_left hm.1 (hv k) hunc _)
        L)
      (Or.inr (by rw [vecMean_mulVec L fun j ↦ (hv k j).integrable one_le_two,
        hv_mean k, mulVec_zero]))
  have hcross2 : vecOuterMoment μ (fun ω ↦ L *ᵥ v k ω) (fun ω ↦ (L * C) *ᵥ e ω) = 0 :=
    vecOuterMoment_eq_zero_of_isVecUncorrelated hLv hLCe (isVecUncorrelated_mulVec_right hLv hm.1
      (isVecUncorrelated_mulVec_left (hv k) hm.1 hunc.symm L) _) (Or.inl (by
        rw [vecMean_mulVec L fun j ↦ (hv k j).integrable one_le_two, hv_mean k, mulVec_zero]))
  have hL := vecOuterMoment_add_left (μ := μ) (X₁ := fun ω ↦ (L * C) *ᵥ e ω)
    (X₂ := fun ω ↦ L *ᵥ v k ω) (Y := fun ω ↦ (L * C) *ᵥ e ω + L *ᵥ v k ω)
    hLCe hLv (fun i ↦ (hLCe i).add (hLv i))
  have hR1 := vecOuterMoment_add_right (μ := μ) (X := fun ω ↦ (L * C) *ᵥ e ω)
    (Y₁ := fun ω ↦ (L * C) *ᵥ e ω) (Y₂ := fun ω ↦ L *ᵥ v k ω) hLCe hLCe hLv
  have hR2 := vecOuterMoment_add_right (μ := μ) (X := fun ω ↦ L *ᵥ v k ω)
    (Y₁ := fun ω ↦ (L * C) *ᵥ e ω) (Y₂ := fun ω ↦ L *ᵥ v k ω) hLv hLCe hLv
  have hml1 := vecOuterMoment_mulVec (μ := μ) (L * C) (L * C) (X := e) (Y := e) hm.1 hm.1
  have hml2 := vecOuterMoment_mulVec (μ := μ) L L (X := v k) (Y := v k) (hv k) (hv k)
  have hP : vecOuterMoment μ e e = P := hm.2.2.2
  rw [hY]
  exact hL.trans (by
    rw [hR1, hR2, hcross1, hcross2, add_zero, zero_add, hml1, hP, hml2,
      vecOuterMoment_self_eq_vecCov (hv k) (hv_mean k), hv_cov k])

/-- **Lagged decoupled innovation autocovariance** for `1 ≤ j`:
$\mathbb{E}[\mathcal{Y}_{k+j} \mathcal{Y}_k^\top] =
(L C) A_c^j P (L C)^\top - (L C) A_c^{j-1} K R L^\top$, independent of both `d` and `k`. -/
theorem gdmDecoupledInnov_vecOuterMoment_lag [DecidableEq n] [DecidableEq q]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : Matrix n n ℝ) (B : Matrix n q ℝ)
    (G : Matrix n g ℝ) (C : Matrix p n ℝ) (D : Matrix p q ℝ) (F : Matrix q p ℝ)
    (L : Matrix n p ℝ) (hFD : F * D = 1) (hLD : L * D = 0) {x₀ xHat₀ : Ω → n → ℝ}
    {w : ℕ → Ω → g → ℝ} {v : ℕ → Ω → p → ℝ} {P : Matrix n n ℝ} {Q : Matrix g g ℝ}
    {R : Matrix p p ℝ} (hx₀ : ∀ i, MemLp (fun ω ↦ x₀ ω i) 2 μ)
    (hxHat₀ : ∀ i, MemLp (fun ω ↦ xHat₀ ω i) 2 μ)
    (he₀_mean : vecMean μ (fun ω ↦ x₀ ω - xHat₀ ω) = 0)
    (he₀_cov : vecCov μ (fun ω ↦ x₀ ω - xHat₀ ω) = P)
    (hw : ∀ k j, MemLp (fun ω ↦ w k ω j) 2 μ) (hv : ∀ k j, MemLp (fun ω ↦ v k ω j) 2 μ)
    (hw_mean : ∀ k, vecMean μ (w k) = 0) (hv_mean : ∀ k, vecMean μ (v k) = 0)
    (hw_cov : ∀ k, vecCov μ (w k) = Q) (hv_cov : ∀ k, vecCov μ (v k) = R)
    (hww : ∀ k l, k ≠ l → IsVecUncorrelated μ (w k) (w l))
    (hvv : ∀ k l, k ≠ l → IsVecUncorrelated μ (v k) (v l))
    (hwv : ∀ k l, IsVecUncorrelated μ (w k) (v l))
    (hew : ∀ k, IsVecUncorrelated μ (fun ω ↦ x₀ ω - xHat₀ ω) (w k))
    (hev : ∀ k, IsVecUncorrelated μ (fun ω ↦ x₀ ω - xHat₀ ω) (v k))
    (hStein : P = gdmErrorMatrix A B C F L * P * (gdmErrorMatrix A B C F L)ᵀ +
      G * Q * Gᵀ + gdmCoupledGain A B F L * R * (gdmCoupledGain A B F L)ᵀ)
    (d : ℕ → q → ℝ) (k j : ℕ) (hj : 1 ≤ j) :
    vecOuterMoment μ
      (fun ω ↦ gdmDecoupledInnov A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t)
        (k + j))
      (fun ω ↦ gdmDecoupledInnov A B C F L (xHat₀ ω)
        (fun t ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t)
        k) =
      (L * C) * (gdmErrorMatrix A B C F L ^ j) * P * (L * C)ᵀ -
        (L * C) * (gdmErrorMatrix A B C F L ^ (j - 1)) * gdmCoupledGain A B F L * R * Lᵀ := by
  set Ac := gdmErrorMatrix A B C F L; set K := gdmCoupledGain A B F L
  let e : ℕ → Ω → n → ℝ := fun t ω ↦
    noisyUnknownInputState A B G (x₀ ω) d (fun s ↦ w s ω) t -
      gdmPredState A B C F L (xHat₀ ω)
        (fun t' ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t')
        t
  let decY : ℕ → Ω → n → ℝ := fun t ω ↦
    gdmDecoupledInnov A B C F L (xHat₀ ω)
      (fun t' ↦ noisyUnknownInputOutput A B G C D (x₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t') t
  have hm := fun t ↦ gdmPredError_stationary_moments A B G C D F L hFD hLD hx₀ hxHat₀ he₀_mean
    he₀_cov hw hv hw_mean hv_mean hw_cov hv_cov hww hvv hwv hew hev hStein d t
  have hm_k := hm k; have hm_kj := hm (k + j)
  have hdec_k_mem := memLp_gdmDecoupledInnov A B G C D F L d hx₀ hxHat₀ hw hv k
  have hdec_eq : ∀ t, decY t = fun ω ↦ (L * C) *ᵥ e t ω + L *ᵥ v t ω := fun t ↦ funext fun ω ↦
    gdmDecoupledInnov_eq A B G C D F L hLD (x₀ ω) (xHat₀ ω) d (fun s ↦ w s ω) (fun s ↦ v s ω) t
  have hdec_k_eq := hdec_eq k; have hdec_kj_eq := hdec_eq (k + j)
  have hunc_ek := isVecUncorrelated_gdmPredError_noise A B G C D F L hFD hLD d hx₀ hxHat₀ hw hv
    hww hvv hwv hew hev k
  have hvkj_mem := memLp_mulVec L (hv (k + j)); have hvk_mem := memLp_mulVec L (hv k)
  have hek_LC_mem := memLp_mulVec (L * C) hm_k.1; have hekj_LC_mem := memLp_mulVec (L * C) hm_kj.1
  have hvkj_decY : vecOuterMoment μ (fun ω ↦ L *ᵥ v (k + j) ω) (decY k) = 0 := by
    have hvkj_unc : IsVecUncorrelated μ (v (k + j)) (decY k) := by
      rw [hdec_k_eq]
      exact isVecUncorrelated_add_right (hv (k + j)) hek_LC_mem hvk_mem
        (isVecUncorrelated_mulVec_left hm_k.1 (hv (k + j))
          (hunc_ek (k + j) (Nat.le_add_right k j)).2 (L * C)).symm
        (isVecUncorrelated_mulVec_right (hv (k + j)) (hv k) (hvv (k + j) k (by omega)) L)
    exact vecOuterMoment_eq_zero_of_isVecUncorrelated hvkj_mem hdec_k_mem
      (isVecUncorrelated_mulVec_left (hv (k + j)) hdec_k_mem hvkj_unc L) (Or.inl (by
        rw [vecMean_mulVec L fun s ↦ (hv _ s).integrable one_le_two, hv_mean _, mulVec_zero]))
  have hsplit : vecOuterMoment μ (decY (k + j)) (decY k) =
      (L * C) * vecOuterMoment μ (e (k + j)) (decY k) := by
    have hadd := vecOuterMoment_add_left (μ := μ) (X₁ := fun ω ↦ (L * C) *ᵥ e (k + j) ω)
      (X₂ := fun ω ↦ L *ᵥ v (k + j) ω) (Y := decY k) hekj_LC_mem hvkj_mem hdec_k_mem
    rw [hdec_kj_eq, hadd, hvkj_decY, add_zero]
    exact vecOuterMoment_mulVec_left (L * C) hm_kj.1 hdec_k_mem
  have he_unroll : e (k + j) = fun ω ↦ (Ac ^ j) *ᵥ e k ω +
      ∑ r ∈ Finset.range j, (Ac ^ (j - 1 - r)) *ᵥ (G *ᵥ w (k + r) ω - K *ᵥ v (k + r) ω) :=
    funext fun ω ↦ gdmPredError_add_eq A B G C D F L hFD hLD (x₀ ω) (xHat₀ ω) d
      (fun s ↦ w s ω) (fun s ↦ v s ω) k j
  have hAc_ek_mem := memLp_mulVec (Ac ^ j) hm_k.1
  have hterm_mem : ∀ r i, MemLp (fun ω ↦
      ((Ac ^ (j - 1 - r)) *ᵥ (G *ᵥ w (k + r) ω - K *ᵥ v (k + r) ω)) i) 2 μ := fun r ↦
    memLp_mulVec _ fun s ↦ (memLp_mulVec G (hw (k + r)) s).sub (memLp_mulVec K (hv (k + r)) s)
  have hsum_mem : ∀ i, MemLp (fun ω ↦ (∑ r ∈ Finset.range j,
      (Ac ^ (j - 1 - r)) *ᵥ (G *ᵥ w (k + r) ω - K *ᵥ v (k + r) ω)) i) 2 μ := fun i ↦ by
    simpa using memLp_finsetSum (Finset.range j) fun r _ ↦ hterm_mem r i
  have he_ek_decY : vecOuterMoment μ (fun ω ↦ (Ac ^ j) *ᵥ e k ω) (decY k) =
      (Ac ^ j) * P * (L * C)ᵀ := by
    have hdec_unc_v : vecOuterMoment μ (e k) (fun ω ↦ L *ᵥ v k ω) = 0 :=
      vecOuterMoment_eq_zero_of_isVecUncorrelated hm_k.1 hvk_mem
        (isVecUncorrelated_mulVec_right hm_k.1 (hv k) (hunc_ek k le_rfl).2 L)
        (Or.inl hm_k.2.1)
    have h1 : vecOuterMoment μ (e k) (decY k) = P * (L * C)ᵀ := by
      have hadd := vecOuterMoment_add_right (μ := μ) (X := e k)
        (Y₁ := fun ω ↦ (L * C) *ᵥ e k ω) (Y₂ := fun ω ↦ L *ᵥ v k ω) hm_k.1 hek_LC_mem hvk_mem
      have hmr := vecOuterMoment_mulVec_right (μ := μ) (N := L * C) (X := e k) (Y := e k)
        hm_k.1 hm_k.1
      rw [hdec_k_eq]
      exact hadd.trans (by rw [hmr, show vecOuterMoment μ (e k) (e k) = P from hm_k.2.2.2,
        hdec_unc_v, add_zero])
    exact (vecOuterMoment_mulVec_left (μ := μ) (Ac ^ j) (X := e k) (Y := decY k)
      hm_k.1 hdec_k_mem).trans (by rw [h1, Matrix.mul_assoc])
  have hterm_val : ∀ r ∈ Finset.range j,
      vecOuterMoment μ
        (fun ω ↦ (Ac ^ (j - 1 - r)) *ᵥ (G *ᵥ w (k + r) ω - K *ᵥ v (k + r) ω)) (decY k) =
        if r = 0 then -((Ac ^ (j - 1)) * K * R * Lᵀ) else 0 := by
    intro r _
    have hGw_unc : IsVecUncorrelated μ (w (k + r)) (decY k) := by
      rw [hdec_k_eq]
      exact isVecUncorrelated_add_right (hw (k + r)) hek_LC_mem hvk_mem
        (isVecUncorrelated_mulVec_left hm_k.1 (hw (k + r))
          (hunc_ek (k + r) (Nat.le_add_right k r)).1 (L * C)).symm
        (isVecUncorrelated_mulVec_right (hw (k + r)) (hv k) (hwv (k + r) k) L)
    have hGw_decY : vecOuterMoment μ (fun ω ↦ G *ᵥ w (k + r) ω) (decY k) = 0 :=
      vecOuterMoment_eq_zero_of_isVecUncorrelated (memLp_mulVec G (hw (k + r))) hdec_k_mem
        (isVecUncorrelated_mulVec_left (hw (k + r)) hdec_k_mem hGw_unc G) (Or.inl (by
          rw [vecMean_mulVec G fun s ↦ (hw _ s).integrable one_le_two, hw_mean _, mulVec_zero]))
    have hdiff_mem : ∀ s, MemLp (fun ω ↦ (G *ᵥ w (k + r) ω - K *ᵥ v (k + r) ω) s) 2 μ :=
      fun s ↦ (memLp_mulVec G (hw (k + r)) s).sub (memLp_mulVec K (hv (k + r)) s)
    have hterm_split : vecOuterMoment μ
        (fun ω ↦ (Ac ^ (j - 1 - r)) *ᵥ (G *ᵥ w (k + r) ω - K *ᵥ v (k + r) ω)) (decY k) =
        -(Ac ^ (j - 1 - r) * (K * vecOuterMoment μ (v (k + r)) (decY k))) := by
      have hml := vecOuterMoment_mulVec_left (Ac ^ (j - 1 - r)) hdiff_mem hdec_k_mem
      have hsub := vecOuterMoment_sub_left (memLp_mulVec G (hw (k + r)))
        (memLp_mulVec K (hv (k + r))) hdec_k_mem
      exact hml.trans (by
        rw [hsub, hGw_decY, zero_sub, vecOuterMoment_mulVec_left K (hv (k + r)) hdec_k_mem,
          Matrix.mul_neg])
    rw [hterm_split]
    split_ifs with hr0
    · subst hr0
      have hv_ek : vecOuterMoment μ (v k) (fun ω ↦ (L * C) *ᵥ e k ω) = 0 :=
        vecOuterMoment_eq_zero_of_isVecUncorrelated (hv k) hek_LC_mem
          (isVecUncorrelated_mulVec_right (hv k) hm_k.1 (hunc_ek k le_rfl).2.symm (L * C))
          (Or.inl (hv_mean k))
      have hv_decY : vecOuterMoment μ (v k) (decY k) = R * Lᵀ := by
        have hadd := vecOuterMoment_add_right (μ := μ) (X := v k)
          (Y₁ := fun ω ↦ (L * C) *ᵥ e k ω) (Y₂ := fun ω ↦ L *ᵥ v k ω) (hv k) hek_LC_mem hvk_mem
        rw [hdec_k_eq, hadd, hv_ek, zero_add, vecOuterMoment_mulVec_right L (hv k) (hv k),
          vecOuterMoment_self_eq_vecCov (hv k) (hv_mean k), hv_cov k]
      rw [Nat.add_zero, Nat.sub_zero, hv_decY]; simp [Matrix.mul_assoc]
    · have hv_unc : IsVecUncorrelated μ (v (k + r)) (decY k) := by
        rw [hdec_k_eq]
        exact isVecUncorrelated_add_right (hv (k + r)) hek_LC_mem hvk_mem
          (isVecUncorrelated_mulVec_left hm_k.1 (hv (k + r))
            (hunc_ek (k + r) (Nat.le_add_right k r)).2 (L * C)).symm
          (isVecUncorrelated_mulVec_right (hv (k + r)) (hv k) (hvv (k + r) k (by omega)) L)
      have hv_decY0 : vecOuterMoment μ (v (k + r)) (decY k) = 0 :=
        vecOuterMoment_eq_zero_of_isVecUncorrelated (hv (k + r)) hdec_k_mem hv_unc
          (Or.inl (hv_mean (k + r)))
      rw [hv_decY0, Matrix.mul_zero, Matrix.mul_zero, neg_zero]
  have hsum_val : vecOuterMoment μ (fun ω ↦ ∑ r ∈ Finset.range j,
      (Ac ^ (j - 1 - r)) *ᵥ (G *ᵥ w (k + r) ω - K *ᵥ v (k + r) ω)) (decY k) =
      -((Ac ^ (j - 1)) * K * R * Lᵀ) := by
    rw [vecOuterMoment_sum_left (Finset.range j) (fun r _ ↦ hterm_mem r) hdec_k_mem,
      Finset.sum_congr rfl hterm_val, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h]
  have hadd_f := vecOuterMoment_add_left (μ := μ) (X₁ := fun ω ↦ (Ac ^ j) *ᵥ e k ω)
    (X₂ := fun ω ↦ ∑ r ∈ Finset.range j,
      (Ac ^ (j - 1 - r)) *ᵥ (G *ᵥ w (k + r) ω - K *ᵥ v (k + r) ω))
    (Y := decY k) hAc_ek_mem hsum_mem hdec_k_mem
  rw [hsplit, he_unroll, hadd_f, he_ek_decY, hsum_val, Matrix.mul_add, Matrix.mul_neg]
  simp only [Matrix.mul_assoc]; abel
end StationaryAutocovariance
end PaperLib.ProbabilityTheory
/-! ### 5. Concrete `Fin 2` positive and negative witnesses -/

namespace PaperLib.Matrix

private def gdmWitnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1
private def gdmWitnessB : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun | 0, 0 => 0 | 1, 0 => 1
private def gdmWitnessC : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => 1
private def gdmWitnessD : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun | 0, 0 => 1 | 1, 0 => 0
private def gdmWitnessF : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun | 0, 0 => 1 | 0, 1 => -1
private def gdmWitnessL : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 0 | 0, 1 => -1 | 1, 0 => 0 | 1, 1 => 1

-- **Positive `Fin 2` witness**: for the system `(A, B, G, C, D)` with `F * D = 1` and
-- `L * D = 0`, the filter achieves exact unknown-input decoupling on input estimation error for
-- arbitrary `d`, while `gdmErrorMatrix` is Schur stable.
private theorem gdm_fin_two_positive_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 1) ℝ)
      (F : Matrix (Fin 1) (Fin 2) ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ),
      F * D = 1 ∧ L * D = 0 ∧ (gdmErrorMatrix A B C F L).IsSchurStable ∧
      (∀ (x₀ : Fin 2 → ℝ) (d : ℕ → Fin 1 → ℝ) (w : ℕ → Fin 2 → ℝ) (v : ℕ → Fin 2 → ℝ) (k : ℕ),
        d k - gdmInputEst A B C F L x₀
            (noisyUnknownInputOutput A B (1 : Matrix (Fin 2) (Fin 2) ℝ) C D x₀ d w v) k =
          (0 : ℕ → Fin 1 → ℝ) k - gdmInputEst A B C F L x₀
            (noisyUnknownInputOutput A B (1 : Matrix (Fin 2) (Fin 2) ℝ) C D x₀ 0 w v) k) := by
  refine ⟨gdmWitnessA, gdmWitnessB, gdmWitnessC, gdmWitnessD, gdmWitnessF, gdmWitnessL, ?_⟩
  have hFD : gdmWitnessF * gdmWitnessD = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [gdmWitnessF, gdmWitnessD, Matrix.mul_apply]
  have hLD : gdmWitnessL * gdmWitnessD = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gdmWitnessL, gdmWitnessD, Matrix.mul_apply]
  have hAc : gdmErrorMatrix gdmWitnessA gdmWitnessB gdmWitnessC gdmWitnessF gdmWitnessL =
      Matrix.of fun | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => -1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [gdmErrorMatrix_apply, gdmCoupledGain_def, gdmWitnessA, gdmWitnessB, gdmWitnessC,
        gdmWitnessF, gdmWitnessL, Matrix.mul_apply]
    norm_num
  have hNil : IsNilpotent
      (gdmErrorMatrix gdmWitnessA gdmWitnessB gdmWitnessC gdmWitnessF gdmWitnessL) := by
    refine ⟨2, ?_⟩; rw [hAc, sq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hFD, hLD, hNil.isSchurStable, fun x₀ d w v k ↦ ?_⟩
  have he : ∀ t, noisyUnknownInputState gdmWitnessA gdmWitnessB 1 x₀ d w t -
      gdmPredState gdmWitnessA gdmWitnessB gdmWitnessC gdmWitnessF gdmWitnessL x₀
        (noisyUnknownInputOutput gdmWitnessA gdmWitnessB 1 gdmWitnessC gdmWitnessD x₀ d w v) t =
      noisyUnknownInputState gdmWitnessA gdmWitnessB 1 x₀ 0 w t -
      gdmPredState gdmWitnessA gdmWitnessB gdmWitnessC gdmWitnessF gdmWitnessL x₀
        (noisyUnknownInputOutput gdmWitnessA gdmWitnessB 1 gdmWitnessC gdmWitnessD x₀ 0 w v) t := by
    intro t; induction t with | zero => simp | succ t ih =>
      rw [gdmPredError_succ_eq _ _ _ _ _ _ _ hFD hLD,
        gdmPredError_succ_eq _ _ _ _ _ _ _ hFD hLD, ih]
  have hsub1 := sub_gdmInputEst_eq gdmWitnessA gdmWitnessB (1 : Matrix (Fin 2) (Fin 2) ℝ)
    gdmWitnessC gdmWitnessD gdmWitnessF gdmWitnessL hFD x₀ x₀ d w v k
  have hsub2 := sub_gdmInputEst_eq gdmWitnessA gdmWitnessB (1 : Matrix (Fin 2) (Fin 2) ℝ)
    gdmWitnessC gdmWitnessD gdmWitnessF gdmWitnessL hFD x₀ x₀ 0 w v k
  exact hsub1.trans ((congr_arg (fun z ↦ -((gdmWitnessF * gdmWitnessC) *ᵥ z) -
    gdmWitnessF *ᵥ v k) (he k)).trans hsub2.symm)

-- **Negative `Fin 2` witness**: violating the unbiasedness constraint `L * D = 0` (choosing
-- `L' = 1` with `D = [1; 0]`) yields nonzero prediction-error sensitivity to `d`.
private theorem gdm_fin_two_negative_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 2) (Fin 2) ℝ) (D : Matrix (Fin 2) (Fin 1) ℝ)
      (F : Matrix (Fin 1) (Fin 2) ℝ) (Lbad : Matrix (Fin 2) (Fin 2) ℝ),
      Lbad * D ≠ 0 ∧ ∃ (d : ℕ → Fin 1 → ℝ),
        noisyUnknownInputState A B (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 d 0 1 -
          gdmPredState A B C F Lbad 0
            (noisyUnknownInputOutput A B (1 : Matrix (Fin 2) (Fin 2) ℝ) C D 0 d 0 0) 1 ≠ 0 := by
  refine ⟨gdmWitnessA, gdmWitnessB, gdmWitnessC, gdmWitnessD, gdmWitnessF, 1, fun h ↦ ?_,
    fun _ _ ↦ 1, fun h ↦ ?_⟩
  · simpa [gdmWitnessD] using congr_fun (congr_fun h 0) 0
  · have h0 := congr_fun h 0
    simp [gdmWitnessA, gdmWitnessB, gdmWitnessC, gdmWitnessD, gdmWitnessF, noisyUnknownInputState,
      gdmPredState, noisyUnknownInputOutput, Matrix.mulVec, dotProduct, Matrix.mul_apply] at h0
end PaperLib.Matrix
