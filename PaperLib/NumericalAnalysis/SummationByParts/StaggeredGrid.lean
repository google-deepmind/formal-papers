module

public import PaperLib.NumericalAnalysis.SummationByParts.Operator
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Staggered-Grid Summation-by-Parts Operators and Compatible Interface Transfer

Reusable 1D and 3D staggered-grid summation-by-parts (SBP) operators, semi-discrete wave energy
conservation under free-surface simultaneous approximation terms (SATs), norm-compatible interface
transfer operators with split-SAT interface cancellation, and three-fold Kronecker product
identities on canonical Mathlib matrix carriers:

1. **1D staggered SBP operators**: `staggeredStiffness`, `boundaryRankOne`,
   `IsStaggeredSBPOperator` (`dual`, `discrete_ibp`, `scale`), and `IsPeriodicStaggeredSBP`.
2. **1D staggered wave energy and free-surface SATs**: `staggeredEnergy1D`, positive definiteness,
   boundary power identity, traction SAT balance, and global energy conservation.
3. **Norm-compatible interface transfer and split-SAT cancellation**: `wInner`,
   `IsCompatibleTransfer`, bilinear adjointness, uniform-weight ratio construction, 2D Kronecker
   closure, and `compatible_interface_sat_cancel`.
4. **3D tensor-product staggered SBP identities**: `kronecker3`, `faceWeight2D`, `trace3D1`,
   `trace3D2`, `trace3D3`, directional 3D staggered IBP (`ibp_kronecker3_dir1/2/3`), and lifted
   face-penalty adjointness (`dotProduct_lift3D1/2/3`).
5. **Non-vacuity and sharpness witnesses**: `(n = 2, m = 1)` and `(n = 3, m = 2)` staggered SBP
   witnesses, negative boundary-sign witness, and `1:2` interface transfer sharpness.

## Main declarations

- `NumericalAnalysis.SummationByParts`: `staggeredStiffness`, `boundaryRankOne`,
  `boundaryRankOne_eq_vecMulVec`, `boundaryRankOne_eq_replicateCol_mul_transpose`,
  `dotProduct_boundaryRankOne_mulVec`, `dotProduct_boundaryRankOne_transpose_mulVec`,
  `IsStaggeredSBPOperator`, `IsStaggeredSBPOperator.dual`, `IsStaggeredSBPOperator.discrete_ibp`,
  `IsStaggeredSBPOperator.scale`, `IsPeriodicStaggeredSBP`, `staggeredEnergy1D`,
  `staggeredEnergy1D_nonneg`, `staggeredEnergy1D_eq_zero_iff`,
  `hasDerivAt_staggeredEnergy1D_boundary`, `hasDerivAt_staggeredEnergy1D_traction_sat`,
  `hasDerivAt_staggeredEnergy1D_freeSurface_sat`, `staggeredEnergy1D_eq_of_freeSurface_sat`,
  `hasDerivAt_staggeredEnergy1D_periodic`, `staggeredEnergy1D_eq_of_periodic`, `wInner`,
  `IsCompatibleTransfer`, `isCompatibleTransfer_iff_diagonal`, `IsCompatibleTransfer.wInner_mulVec`,
  `IsCompatibleTransfer.dotProduct_diagonal_mulVec`, `isCompatibleTransfer_const_weights`,
  `IsCompatibleTransfer.kronecker`, `compatible_interface_sat_cancel`,
  `compatible_interface_sat_cancel_expanded`, `compatible_interface_sat_cancel_diagonal`,
  `kronecker3`, `kronecker3_transpose`, `kronecker3_mul`, `kronecker3_diagonal`, `kronecker3_one`,
  `faceWeight2D`, `trace3D1`, `trace3D2`, `trace3D3`, `ibp_kronecker3_dir1`, `ibp_kronecker3_dir2`,
  `ibp_kronecker3_dir3`, `dotProduct_lift3D1`, `dotProduct_lift3D2`, `dotProduct_lift3D3`,
  `isStaggeredSBPOperator_midpoint`, `isStaggeredSBPOperator_twoCell`,
  `not_isStaggeredSBPOperator_neg_eL`, `isCompatibleTransfer_oneToTwo`,
  `not_isCompatibleTransfer_oneToTwo_unweighted`, `incompatible_oneToTwo_sat_ne_zero`.

## References

* Longfei Gao, Omar Ghattas, David Keyes, *Nonuniform 3D finite difference elastic wave
  simulation on staggered grids*, arXiv:2012.13863 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section
namespace NumericalAnalysis.SummationByParts
open scoped Matrix

/-! ### 1. One-Dimensional Staggered-Grid Summation-by-Parts Operators -/

section StaggeredSBP1D
variable {n m : ℕ}

/-- Staggered stiffness sum $A_N D_M + (A_M D_N)^T \in \mathbb{R}^{n \times m}$. -/
def staggeredStiffness (aN : Fin n → ℝ) (aM : Fin m → ℝ)
    (DN : Matrix (Fin m) (Fin n) ℝ) (DM : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.diagonal aN * DM + (Matrix.diagonal aM * DN)ᵀ

theorem staggeredStiffness_def (aN : Fin n → ℝ) (aM : Fin m → ℝ)
    (DN : Matrix (Fin m) (Fin n) ℝ) (DM : Matrix (Fin n) (Fin m) ℝ) :
    staggeredStiffness aN aM DN DM = Matrix.diagonal aN * DM + (Matrix.diagonal aM * DN)ᵀ := rfl

@[simp, grind =] theorem staggeredStiffness_apply (aN : Fin n → ℝ) (aM : Fin m → ℝ)
    (DN : Matrix (Fin m) (Fin n) ℝ) (DM : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    staggeredStiffness aN aM DN DM i j = aN i * DM i j + aM j * DN j i := by
  rw [staggeredStiffness_def, Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.transpose_apply, Matrix.diagonal_mul]

/-- Transposing `staggeredStiffness` swaps the primal and dual grid roles. -/
theorem staggeredStiffness_transpose (aN : Fin n → ℝ) (aM : Fin m → ℝ)
    (DN : Matrix (Fin m) (Fin n) ℝ) (DM : Matrix (Fin n) (Fin m) ℝ) :
    (staggeredStiffness aN aM DN DM)ᵀ = staggeredStiffness aM aN DM DN := by
  ext j i; simp [add_comm]

/-- Rank-at-most-two staggered boundary projection matrix $B_{e, p} = -e_L p_L^T + e_R p_R^T$. -/
def boundaryRankOne (eL eR : Fin n → ℝ) (pL pR : Fin m → ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ -(eL i * pL j) + eR i * pR j

theorem boundaryRankOne_def (eL eR : Fin n → ℝ) (pL pR : Fin m → ℝ) :
    boundaryRankOne eL eR pL pR = Matrix.of fun i j ↦ -(eL i * pL j) + eR i * pR j := rfl

@[simp, grind =] theorem boundaryRankOne_apply (eL eR : Fin n → ℝ) (pL pR : Fin m → ℝ)
    (i : Fin n) (j : Fin m) : boundaryRankOne eL eR pL pR i j = -(eL i * pL j) + eR i * pR j := rfl

@[simp, grind =] theorem boundaryRankOne_zero (n m : ℕ) :
    boundaryRankOne (0 : Fin n → ℝ) 0 (0 : Fin m → ℝ) 0 = 0 := by ext i j; simp

/-- Outer-product factorization via `Matrix.vecMulVec`. -/
theorem boundaryRankOne_eq_vecMulVec (eL eR : Fin n → ℝ) (pL pR : Fin m → ℝ) :
    boundaryRankOne eL eR pL pR = -Matrix.vecMulVec eL pL + Matrix.vecMulVec eR pR := by
  ext i j; simp [Matrix.vecMulVec_apply]

/-- Single-column matrix product factorization via `Matrix.replicateCol Unit`. -/
theorem boundaryRankOne_eq_replicateCol_mul_transpose (eL eR : Fin n → ℝ) (pL pR : Fin m → ℝ) :
    boundaryRankOne eL eR pL pR = -(Matrix.replicateCol Unit eL * (Matrix.replicateCol Unit pL)ᵀ) +
      Matrix.replicateCol Unit eR * (Matrix.replicateCol Unit pR)ᵀ := by
  ext i j; simp [Matrix.mul_apply, Matrix.replicateCol]

/-- Transposing `boundaryRankOne` exchanges `(eL, eR)` with `(pL, pR)`. -/
theorem boundaryRankOne_transpose (eL eR : Fin n → ℝ) (pL pR : Fin m → ℝ) :
    (boundaryRankOne eL eR pL pR)ᵀ = boundaryRankOne pL pR eL eR := by ext j i; simp [mul_comm]

/-- Action of `boundaryRankOne` on a dual-grid vector $v \in \mathbb{R}^m$. -/
theorem boundaryRankOne_mulVec (eL eR : Fin n → ℝ) (pL pR v : Fin m → ℝ) :
    boundaryRankOne eL eR pL pR *ᵥ v = (-(pL ⬝ᵥ v)) • eL + (pR ⬝ᵥ v) • eR := by
  ext i; simp only [Matrix.mulVec, dotProduct, boundaryRankOne_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Action of `(boundaryRankOne eL eR pL pR)ᵀ` on a primal-grid vector $\sigma \in \mathbb{R}^n$. -/
theorem boundaryRankOne_transpose_mulVec (eL eR : Fin n → ℝ) (pL pR : Fin m → ℝ) (σ : Fin n → ℝ) :
    (boundaryRankOne eL eR pL pR)ᵀ *ᵥ σ = (-(eL ⬝ᵥ σ)) • pL + (eR ⬝ᵥ σ) • pR := by
  rw [boundaryRankOne_transpose, boundaryRankOne_mulVec]

/-- Endpoint bilinear identity for `boundaryRankOne`. -/
theorem dotProduct_boundaryRankOne_mulVec (eL eR : Fin n → ℝ) (pL pR : Fin m → ℝ)
    (σ : Fin n → ℝ) (v : Fin m → ℝ) :
    σ ⬝ᵥ (boundaryRankOne eL eR pL pR *ᵥ v) = -(eL ⬝ᵥ σ) * (pL ⬝ᵥ v) + (eR ⬝ᵥ σ) * (pR ⬝ᵥ v) := by
  rw [boundaryRankOne_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_comm σ eL, dotProduct_comm σ eR]; ring

/-- Transposed endpoint bilinear identity for `boundaryRankOne`. -/
theorem dotProduct_boundaryRankOne_transpose_mulVec (eL eR : Fin n → ℝ) (pL pR : Fin m → ℝ)
    (σ : Fin n → ℝ) (v : Fin m → ℝ) : v ⬝ᵥ ((boundaryRankOne eL eR pL pR)ᵀ *ᵥ σ) =
      -(eL ⬝ᵥ σ) * (pL ⬝ᵥ v) + (eR ⬝ᵥ σ) * (pR ⬝ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
    dotProduct_boundaryRankOne_mulVec]

/-- Predicate asserting that $(a_N, a_M, D_N, D_M)$ with boundary extrapolation vectors
$(e_L, e_R, p_L, p_R)$ forms a 1D diagonal-norm staggered-grid SBP operator pair. -/
def IsStaggeredSBPOperator (aN : Fin n → ℝ) (aM : Fin m → ℝ)
    (DN : Matrix (Fin m) (Fin n) ℝ) (DM : Matrix (Fin n) (Fin m) ℝ)
    (eL eR : Fin n → ℝ) (pL pR : Fin m → ℝ) : Prop :=
  (∀ i, 0 < aN i) ∧ (∀ j, 0 < aM j) ∧ staggeredStiffness aN aM DN DM = boundaryRankOne eL eR pL pR

theorem isStaggeredSBPOperator_def (aN : Fin n → ℝ) (aM : Fin m → ℝ)
    (DN : Matrix (Fin m) (Fin n) ℝ) (DM : Matrix (Fin n) (Fin m) ℝ)
    (eL eR : Fin n → ℝ) (pL pR : Fin m → ℝ) : IsStaggeredSBPOperator aN aM DN DM eL eR pL pR =
      ((∀ i, 0 < aN i) ∧ (∀ j, 0 < aM j) ∧
        staggeredStiffness aN aM DN DM = boundaryRankOne eL eR pL pR) := rfl

theorem isStaggeredSBPOperator_iff (aN : Fin n → ℝ) (aM : Fin m → ℝ)
    (DN : Matrix (Fin m) (Fin n) ℝ) (DM : Matrix (Fin n) (Fin m) ℝ)
    (eL eR : Fin n → ℝ) (pL pR : Fin m → ℝ) : IsStaggeredSBPOperator aN aM DN DM eL eR pL pR ↔
      (∀ i, 0 < aN i) ∧ (∀ j, 0 < aM j) ∧
        staggeredStiffness aN aM DN DM = boundaryRankOne eL eR pL pR := Iff.rfl

namespace IsStaggeredSBPOperator
variable {aN eL eR : Fin n → ℝ} {aM pL pR : Fin m → ℝ}
  {DN : Matrix (Fin m) (Fin n) ℝ} {DM : Matrix (Fin n) (Fin m) ℝ}

/-- Strict positivity of every primal-grid quadrature weight $a_{N, i} > 0$. -/
theorem aN_pos (hop : IsStaggeredSBPOperator aN aM DN DM eL eR pL pR) (i : Fin n) :
    0 < aN i := hop.1 i

/-- Strict positivity of every dual-grid quadrature weight $a_{M, j} > 0$. -/
theorem aM_pos (hop : IsStaggeredSBPOperator aN aM DN DM eL eR pL pR) (j : Fin m) :
    0 < aM j := hop.2.1 j

/-- Non-negativity of every primal-grid quadrature weight $a_{N, i} \ge 0$. -/
theorem aN_nonneg (hop : IsStaggeredSBPOperator aN aM DN DM eL eR pL pR) (i : Fin n) :
    0 ≤ aN i := (hop.aN_pos i).le

/-- Non-negativity of every dual-grid quadrature weight $a_{M, j} \ge 0$. -/
theorem aM_nonneg (hop : IsStaggeredSBPOperator aN aM DN DM eL eR pL pR) (j : Fin m) :
    0 ≤ aM j := (hop.aM_pos j).le

/-- Staggered SBP matrix identity $A_N D_M + (A_M D_N)^T = -e_L p_L^T + e_R p_R^T$. -/
theorem stiffness_eq (hop : IsStaggeredSBPOperator aN aM DN DM eL eR pL pR) :
    staggeredStiffness aN aM DN DM = boundaryRankOne eL eR pL pR := hop.2.2

/-- Entrywise staggered SBP identity. -/
theorem stiffness_apply (hop : IsStaggeredSBPOperator aN aM DN DM eL eR pL pR)
    (i : Fin n) (j : Fin m) : aN i * DM i j + aM j * DN j i = -(eL i * pL j) + eR i * pR j := by
  simpa using congr_fun (congr_fun hop.stiffness_eq i) j

/-- Primal-dual transpose symmetry of `IsStaggeredSBPOperator`. -/
theorem dual (hop : IsStaggeredSBPOperator aN aM DN DM eL eR pL pR) :
    IsStaggeredSBPOperator aM aN DM DN pL pR eL eR := by
  refine ⟨hop.aM_pos, hop.aN_pos, ?_⟩
  rw [← staggeredStiffness_transpose, hop.stiffness_eq, boundaryRankOne_transpose]

/-- Discrete staggered integration by parts:
$\sigma^T A_N D_M v + v^T A_M D_N \sigma = -(e_L^T \sigma)(p_L^T v) + (e_R^T \sigma)(p_R^T v)$. -/
theorem discrete_ibp (hop : IsStaggeredSBPOperator aN aM DN DM eL eR pL pR)
    (σ : Fin n → ℝ) (v : Fin m → ℝ) :
    σ ⬝ᵥ (Matrix.diagonal aN *ᵥ (DM *ᵥ v)) + v ⬝ᵥ (Matrix.diagonal aM *ᵥ (DN *ᵥ σ)) =
      -(eL ⬝ᵥ σ) * (pL ⬝ᵥ v) + (eR ⬝ᵥ σ) * (pR ⬝ᵥ v) := by
  have hdual : v ⬝ᵥ (Matrix.diagonal aM *ᵥ (DN *ᵥ σ)) = σ ⬝ᵥ ((Matrix.diagonal aM * DN)ᵀ *ᵥ v) := by
    symm
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm, Matrix.mulVec_mulVec]
  calc
    σ ⬝ᵥ (Matrix.diagonal aN *ᵥ (DM *ᵥ v)) + v ⬝ᵥ (Matrix.diagonal aM *ᵥ (DN *ᵥ σ))
      = σ ⬝ᵥ ((Matrix.diagonal aN * DM) *ᵥ v) + σ ⬝ᵥ ((Matrix.diagonal aM * DN)ᵀ *ᵥ v) := by
          rw [Matrix.mulVec_mulVec, hdual]
    _ = σ ⬝ᵥ (staggeredStiffness aN aM DN DM *ᵥ v) := by
          rw [← dotProduct_add, ← Matrix.add_mulVec, staggeredStiffness_def]
    _ = -(eL ⬝ᵥ σ) * (pL ⬝ᵥ v) + (eR ⬝ᵥ σ) * (pR ⬝ᵥ v) := by
          rw [hop.stiffness_eq, dotProduct_boundaryRankOne_mulVec]

/-- Explicit summation form of discrete staggered integration by parts. -/
theorem discrete_ibp_sum (hop : IsStaggeredSBPOperator aN aM DN DM eL eR pL pR)
    (σ : Fin n → ℝ) (v : Fin m → ℝ) :
    (∑ i : Fin n, aN i * σ i * (DM *ᵥ v) i) + (∑ j : Fin m, aM j * v j * (DN *ᵥ σ) j) =
      -(eL ⬝ᵥ σ) * (pL ⬝ᵥ v) + (eR ⬝ᵥ σ) * (pR ⬝ᵥ v) := by
  rw [← hop.discrete_ibp σ v]; congr 1
  · simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Mesh-spacing scaling invariance for $h > 0$. -/
theorem scale (hop : IsStaggeredSBPOperator aN aM DN DM eL eR pL pR) {h : ℝ} (hh : 0 < h) :
    IsStaggeredSBPOperator (h • aN) (h • aM) (h⁻¹ • DN) (h⁻¹ • DM) eL eR pL pR := by
  refine ⟨fun i ↦ mul_pos hh (hop.aN_pos i), fun j ↦ mul_pos hh (hop.aM_pos j), ?_⟩
  ext i j; simp only [staggeredStiffness_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_mul_mul_comm h (aN i), mul_mul_mul_comm h (aM j), mul_inv_cancel₀ hh.ne',
    one_mul, one_mul, hop.stiffness_apply]; rfl
end IsStaggeredSBPOperator

/-- Periodic 1D diagonal-norm staggered SBP operator pair $(a_N, a_M, D_N, D_M)$. -/
def IsPeriodicStaggeredSBP (aN : Fin n → ℝ) (aM : Fin m → ℝ)
    (DN : Matrix (Fin m) (Fin n) ℝ) (DM : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  IsStaggeredSBPOperator aN aM DN DM 0 0 0 0

theorem isPeriodicStaggeredSBP_def (aN : Fin n → ℝ) (aM : Fin m → ℝ)
    (DN : Matrix (Fin m) (Fin n) ℝ) (DM : Matrix (Fin n) (Fin m) ℝ) :
    IsPeriodicStaggeredSBP aN aM DN DM = IsStaggeredSBPOperator aN aM DN DM 0 0 0 0 := rfl

theorem isPeriodicStaggeredSBP_iff (aN : Fin n → ℝ) (aM : Fin m → ℝ)
    (DN : Matrix (Fin m) (Fin n) ℝ) (DM : Matrix (Fin n) (Fin m) ℝ) :
    IsPeriodicStaggeredSBP aN aM DN DM ↔
      (∀ i, 0 < aN i) ∧ (∀ j, 0 < aM j) ∧ staggeredStiffness aN aM DN DM = 0 := by
  simp [IsPeriodicStaggeredSBP, isStaggeredSBPOperator_iff]

namespace IsPeriodicStaggeredSBP
variable {aN : Fin n → ℝ} {aM : Fin m → ℝ}
  {DN : Matrix (Fin m) (Fin n) ℝ} {DM : Matrix (Fin n) (Fin m) ℝ}
/-- Strict positivity of primal quadrature weights in a periodic staggered SBP pair. -/
theorem aN_pos (hop : IsPeriodicStaggeredSBP aN aM DN DM) (i : Fin n) : 0 < aN i :=
  IsStaggeredSBPOperator.aN_pos hop i

/-- Strict positivity of dual quadrature weights in a periodic staggered SBP pair. -/
theorem aM_pos (hop : IsPeriodicStaggeredSBP aN aM DN DM) (j : Fin m) : 0 < aM j :=
  IsStaggeredSBPOperator.aM_pos hop j

/-- Skew-adjointness identity $A_N D_M + (A_M D_N)^T = 0$ for periodic staggered SBP operators. -/
theorem stiffness_eq_zero (hop : IsPeriodicStaggeredSBP aN aM DN DM) :
    staggeredStiffness aN aM DN DM = 0 := (isPeriodicStaggeredSBP_iff aN aM DN DM).mp hop |>.2.2

/-- Zero-boundary discrete integration by parts $\sigma^T A_N D_M v + v^T A_M D_N \sigma = 0$. -/
theorem discrete_ibp (hop : IsPeriodicStaggeredSBP aN aM DN DM)
    (σ : Fin n → ℝ) (v : Fin m → ℝ) :
    σ ⬝ᵥ (Matrix.diagonal aN *ᵥ (DM *ᵥ v)) + v ⬝ᵥ (Matrix.diagonal aM *ᵥ (DN *ᵥ σ)) = 0 := by
  simpa using IsStaggeredSBPOperator.discrete_ibp hop σ v

/-- Mesh-spacing scaling invariance for periodic staggered SBP operators. -/
theorem scale (hop : IsPeriodicStaggeredSBP aN aM DN DM) {h : ℝ} (hh : 0 < h) :
    IsPeriodicStaggeredSBP (h • aN) (h • aM) (h⁻¹ • DN) (h⁻¹ • DM) :=
  IsStaggeredSBPOperator.scale hop hh
end IsPeriodicStaggeredSBP
end StaggeredSBP1D

/-! ### 2. 1D Staggered Wave Semi-Discretization and Free-Surface SAT Energy Analysis -/

section StaggeredWave1D

/-- Discrete 1D staggered acoustic-elastic mechanical energy. -/
noncomputable def staggeredEnergy1D {n m : ℕ} (aN βN : Fin n → ℝ) (aM ρM : Fin m → ℝ)
    (v : Fin m → ℝ) (σ : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (v ⬝ᵥ (Matrix.diagonal (aM * ρM) *ᵥ v)) +
    (1 / 2 : ℝ) * (σ ⬝ᵥ (Matrix.diagonal (aN * βN) *ᵥ σ))

theorem staggeredEnergy1D_def {n m : ℕ} (aN βN : Fin n → ℝ) (aM ρM : Fin m → ℝ)
    (v : Fin m → ℝ) (σ : Fin n → ℝ) : staggeredEnergy1D aN βN aM ρM v σ =
      (1 / 2 : ℝ) * (v ⬝ᵥ (Matrix.diagonal (aM * ρM) *ᵥ v)) +
        (1 / 2 : ℝ) * (σ ⬝ᵥ (Matrix.diagonal (aN * βN) *ᵥ σ)) := rfl

/-- Bridge expressing `staggeredEnergy1D` via `weightedNormSq` on the dual and primal grids. -/
theorem staggeredEnergy1D_eq_weightedNormSq {n m : ℕ} (aN βN : Fin n → ℝ) (aM ρM : Fin m → ℝ)
    (v : Fin m → ℝ) (σ : Fin n → ℝ) : staggeredEnergy1D aN βN aM ρM v σ =
      (1 / 2 : ℝ) * weightedNormSq (aM * ρM) v + (1 / 2 : ℝ) * weightedNormSq (aN * βN) σ := by
  rw [staggeredEnergy1D_def, weightedNormSq_def, weightedNormSq_def,
    weightedInner_eq_dotProduct, weightedInner_eq_dotProduct]

/-- Non-negativity of `staggeredEnergy1D` for non-negative weights and material parameters. -/
theorem staggeredEnergy1D_nonneg {n m : ℕ} {aN βN : Fin n → ℝ} {aM ρM : Fin m → ℝ}
    (haN : ∀ i, 0 ≤ aN i) (hβN : ∀ i, 0 ≤ βN i) (haM : ∀ j, 0 ≤ aM j) (hρM : ∀ j, 0 ≤ ρM j)
    (v : Fin m → ℝ) (σ : Fin n → ℝ) : 0 ≤ staggeredEnergy1D aN βN aM ρM v σ := by
  rw [staggeredEnergy1D_eq_weightedNormSq]
  have hv : 0 ≤ weightedNormSq (aM * ρM) v :=
    weightedNormSq_nonneg (fun j ↦ mul_nonneg (haM j) (hρM j)) v
  have hσ : 0 ≤ weightedNormSq (aN * βN) σ :=
    weightedNormSq_nonneg (fun i ↦ mul_nonneg (haN i) (hβN i)) σ
  linarith

/-- Strict positive-definiteness of `staggeredEnergy1D` under positive weights and coefficients. -/
theorem staggeredEnergy1D_eq_zero_iff {n m : ℕ} {aN βN : Fin n → ℝ} {aM ρM : Fin m → ℝ}
    (haN : ∀ i, 0 < aN i) (hβN : ∀ i, 0 < βN i) (haM : ∀ j, 0 < aM j) (hρM : ∀ j, 0 < ρM j)
    (v : Fin m → ℝ) (σ : Fin n → ℝ) :
    staggeredEnergy1D aN βN aM ρM v σ = 0 ↔ v = 0 ∧ σ = 0 := by
  rw [staggeredEnergy1D_eq_weightedNormSq]
  have hwM : ∀ j, 0 < (aM * ρM) j := fun j ↦ mul_pos (haM j) (hρM j)
  have hwN : ∀ i, 0 < (aN * βN) i := fun i ↦ mul_pos (haN i) (hβN i)
  have hv0 := weightedNormSq_nonneg (fun j ↦ (hwM j).le) v
  have hσ0 := weightedNormSq_nonneg (fun i ↦ (hwN i).le) σ
  refine ⟨fun hzero ↦ ⟨(weightedNormSq_eq_zero_iff hwM v).mp (by linarith),
    (weightedNormSq_eq_zero_iff hwN σ).mp (by linarith)⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; rw [weightedNormSq_def, weightedNormSq_def]; simp

private lemma hasDerivAt_half_quad_diagonal {k : ℕ} (w : Fin k → ℝ)
    {U : ℝ → Fin k → ℝ} {U' : Fin k → ℝ} {t : ℝ} (hU : ∀ i, HasDerivAt (fun s ↦ U s i) (U' i) t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (U s ⬝ᵥ (Matrix.diagonal w *ᵥ U s)))
      (U t ⬝ᵥ (Matrix.diagonal w *ᵥ U')) t := by
  have hfun : (fun s ↦ (1 / 2 : ℝ) * (U s ⬝ᵥ (Matrix.diagonal w *ᵥ U s))) =
      fun s ↦ ∑ i : Fin k, (1 / 2 : ℝ) * w i * (U s i * U s i) := by
    ext s; simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hval : U t ⬝ᵥ (Matrix.diagonal w *ᵥ U') =
      ∑ i : Fin k, (1 / 2 : ℝ) * w i * (U' i * U t i + U t i * U' i) := by
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfun, hval]
  exact HasDerivAt.fun_sum fun i _ ↦ ((hU i).fun_mul (hU i)).const_mul ((1 / 2 : ℝ) * w i)

section WaveODE
variable {n m : ℕ} {aN βN : Fin n → ℝ} {aM ρM : Fin m → ℝ}
  {DN : Matrix (Fin m) (Fin n) ℝ} {DM : Matrix (Fin n) (Fin m) ℝ}

/-- Time-derivative boundary power identity for the unpenalized 1D staggered wave system. -/
theorem hasDerivAt_staggeredEnergy1D_boundary {eL eR : Fin n → ℝ} {pL pR : Fin m → ℝ}
    (hop : IsStaggeredSBPOperator aN aM DN DM eL eR pL pR)
    {V : ℝ → Fin m → ℝ} {S : ℝ → Fin n → ℝ} {V' : Fin m → ℝ} {S' : Fin n → ℝ} {t : ℝ}
    (hV : ∀ j, HasDerivAt (fun s ↦ V s j) (V' j) t) (hS : ∀ i, HasDerivAt (fun s ↦ S s i) (S' i) t)
    (hV_ode : Matrix.diagonal (aM * ρM) *ᵥ V' = Matrix.diagonal aM *ᵥ (DN *ᵥ S t))
    (hS_ode : Matrix.diagonal (aN * βN) *ᵥ S' = Matrix.diagonal aN *ᵥ (DM *ᵥ V t)) :
    HasDerivAt (fun s ↦ staggeredEnergy1D aN βN aM ρM (V s) (S s))
      (-(eL ⬝ᵥ S t) * (pL ⬝ᵥ V t) + (eR ⬝ᵥ S t) * (pR ⬝ᵥ V t)) t := by
  have hdSum := (hasDerivAt_half_quad_diagonal (aM * ρM) hV).fun_add
    (hasDerivAt_half_quad_diagonal (aN * βN) hS)
  have hrhs : V t ⬝ᵥ (Matrix.diagonal (aM * ρM) *ᵥ V') +
      S t ⬝ᵥ (Matrix.diagonal (aN * βN) *ᵥ S') =
      -(eL ⬝ᵥ S t) * (pL ⬝ᵥ V t) + (eR ⬝ᵥ S t) * (pR ⬝ᵥ V t) := by
    rw [hV_ode, hS_ode, add_comm]; exact hop.discrete_ibp (S t) (V t)
  simpa only [staggeredEnergy1D_def, hrhs] using hdSum

/-- Time-derivative boundary power identity with inhomogeneous traction SAT penalties. -/
theorem hasDerivAt_staggeredEnergy1D_traction_sat {eL eR : Fin n → ℝ} {pL pR : Fin m → ℝ}
    (hop : IsStaggeredSBPOperator aN aM DN DM eL eR pL pR)
    {V : ℝ → Fin m → ℝ} {S : ℝ → Fin n → ℝ} {V' : Fin m → ℝ} {S' : Fin n → ℝ} {gL gR t : ℝ}
    (hV : ∀ j, HasDerivAt (fun s ↦ V s j) (V' j) t) (hS : ∀ i, HasDerivAt (fun s ↦ S s i) (S' i) t)
    (hV_ode : Matrix.diagonal (aM * ρM) *ᵥ V' =
      Matrix.diagonal aM *ᵥ (DN *ᵥ S t) + (eL ⬝ᵥ S t - gL) • pL - (eR ⬝ᵥ S t - gR) • pR)
    (hS_ode : Matrix.diagonal (aN * βN) *ᵥ S' = Matrix.diagonal aN *ᵥ (DM *ᵥ V t)) :
    HasDerivAt (fun s ↦ staggeredEnergy1D aN βN aM ρM (V s) (S s))
      (-gL * (pL ⬝ᵥ V t) + gR * (pR ⬝ᵥ V t)) t := by
  have hdSum := (hasDerivAt_half_quad_diagonal (aM * ρM) hV).fun_add
    (hasDerivAt_half_quad_diagonal (aN * βN) hS)
  have hrhs : V t ⬝ᵥ (Matrix.diagonal (aM * ρM) *ᵥ V') +
      S t ⬝ᵥ (Matrix.diagonal (aN * βN) *ᵥ S') = -gL * (pL ⬝ᵥ V t) + gR * (pR ⬝ᵥ V t) := by
    rw [hV_ode, hS_ode]
    simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dotProduct_comm (V t) pL, dotProduct_comm (V t) pR]
    linarith [hop.discrete_ibp (S t) (V t)]
  simpa only [staggeredEnergy1D_def, hrhs] using hdSum

/-- Zero time derivative of `staggeredEnergy1D` under homogeneous free-surface SAT penalties. -/
theorem hasDerivAt_staggeredEnergy1D_freeSurface_sat {eL eR : Fin n → ℝ} {pL pR : Fin m → ℝ}
    (hop : IsStaggeredSBPOperator aN aM DN DM eL eR pL pR)
    {V : ℝ → Fin m → ℝ} {S : ℝ → Fin n → ℝ} {V' : Fin m → ℝ} {S' : Fin n → ℝ} {t : ℝ}
    (hV : ∀ j, HasDerivAt (fun s ↦ V s j) (V' j) t) (hS : ∀ i, HasDerivAt (fun s ↦ S s i) (S' i) t)
    (hV_ode : Matrix.diagonal (aM * ρM) *ᵥ V' =
      Matrix.diagonal aM *ᵥ (DN *ᵥ S t) + (eL ⬝ᵥ S t) • pL - (eR ⬝ᵥ S t) • pR)
    (hS_ode : Matrix.diagonal (aN * βN) *ᵥ S' = Matrix.diagonal aN *ᵥ (DM *ᵥ V t)) :
    HasDerivAt (fun s ↦ staggeredEnergy1D aN βN aM ρM (V s) (S s)) 0 t := by
  simpa using hasDerivAt_staggeredEnergy1D_traction_sat hop (gL := 0) (gR := 0) hV hS
    (by simpa using hV_ode) hS_ode

/-- Global-in-time conservation of `staggeredEnergy1D` under free-surface SAT penalties. -/
theorem staggeredEnergy1D_eq_of_freeSurface_sat {eL eR : Fin n → ℝ} {pL pR : Fin m → ℝ}
    (hop : IsStaggeredSBPOperator aN aM DN DM eL eR pL pR)
    {V : ℝ → Fin m → ℝ} {S : ℝ → Fin n → ℝ} {V' : ℝ → Fin m → ℝ} {S' : ℝ → Fin n → ℝ}
    (hV : ∀ t j, HasDerivAt (fun s ↦ V s j) (V' t j) t)
    (hS : ∀ t i, HasDerivAt (fun s ↦ S s i) (S' t i) t)
    (hV_ode : ∀ t, Matrix.diagonal (aM * ρM) *ᵥ V' t =
      Matrix.diagonal aM *ᵥ (DN *ᵥ S t) + (eL ⬝ᵥ S t) • pL - (eR ⬝ᵥ S t) • pR)
    (hS_ode : ∀ t, Matrix.diagonal (aN * βN) *ᵥ S' t = Matrix.diagonal aN *ᵥ (DM *ᵥ V t))
    (t s : ℝ) :
    staggeredEnergy1D aN βN aM ρM (V t) (S t) = staggeredEnergy1D aN βN aM ρM (V s) (S s) := by
  have hd := fun r ↦
    hasDerivAt_staggeredEnergy1D_freeSurface_sat hop (hV r) (hS r) (hV_ode r) (hS_ode r)
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) t s

/-- Zero time derivative of `staggeredEnergy1D` for periodic staggered SBP waves. -/
theorem hasDerivAt_staggeredEnergy1D_periodic (hop : IsPeriodicStaggeredSBP aN aM DN DM)
    {V : ℝ → Fin m → ℝ} {S : ℝ → Fin n → ℝ} {V' : Fin m → ℝ} {S' : Fin n → ℝ} {t : ℝ}
    (hV : ∀ j, HasDerivAt (fun s ↦ V s j) (V' j) t) (hS : ∀ i, HasDerivAt (fun s ↦ S s i) (S' i) t)
    (hV_ode : Matrix.diagonal (aM * ρM) *ᵥ V' = Matrix.diagonal aM *ᵥ (DN *ᵥ S t))
    (hS_ode : Matrix.diagonal (aN * βN) *ᵥ S' = Matrix.diagonal aN *ᵥ (DM *ᵥ V t)) :
    HasDerivAt (fun s ↦ staggeredEnergy1D aN βN aM ρM (V s) (S s)) 0 t := by
  simpa using hasDerivAt_staggeredEnergy1D_boundary hop hV hS hV_ode hS_ode

/-- Global-in-time conservation of `staggeredEnergy1D` for periodic staggered SBP waves. -/
theorem staggeredEnergy1D_eq_of_periodic (hop : IsPeriodicStaggeredSBP aN aM DN DM)
    {V : ℝ → Fin m → ℝ} {S : ℝ → Fin n → ℝ} {V' : ℝ → Fin m → ℝ} {S' : ℝ → Fin n → ℝ}
    (hV : ∀ t j, HasDerivAt (fun s ↦ V s j) (V' t j) t)
    (hS : ∀ t i, HasDerivAt (fun s ↦ S s i) (S' t i) t)
    (hV_ode : ∀ t, Matrix.diagonal (aM * ρM) *ᵥ V' t = Matrix.diagonal aM *ᵥ (DN *ᵥ S t))
    (hS_ode : ∀ t, Matrix.diagonal (aN * βN) *ᵥ S' t = Matrix.diagonal aN *ᵥ (DM *ᵥ V t))
    (t s : ℝ) :
    staggeredEnergy1D aN βN aM ρM (V t) (S t) = staggeredEnergy1D aN βN aM ρM (V s) (S s) := by
  have hd := fun r ↦ hasDerivAt_staggeredEnergy1D_periodic hop (hV r) (hS r) (hV_ode r) (hS_ode r)
  exact is_const_of_deriv_eq_zero (fun r ↦ (hd r).differentiableAt) (fun r ↦ (hd r).deriv) t s

end WaveODE
end StaggeredWave1D

/-! ### 3. Norm-Compatible Interface Transfer Operators and Split SAT Cancellation -/

section CompatibleTransfer

/-- Quadrature-weighted bilinear inner product $\langle u, v \rangle_w = \sum_i w_i u_i v_i$. -/
def wInner {ι : Type*} [Fintype ι] (w u v : ι → ℝ) : ℝ := ∑ i : ι, w i * u i * v i

theorem wInner_def {ι : Type*} [Fintype ι] (w u v : ι → ℝ) :
    wInner w u v = ∑ i : ι, w i * u i * v i := rfl

/-- On `Fin N`, `wInner` coincides with `weightedInner`. -/
theorem wInner_fin_eq_weightedInner {N : ℕ} (w u v : Fin N → ℝ) :
    wInner w u v = weightedInner w u v := by simp only [wInner_def, weightedInner_def, mul_assoc]

/-- Diagonal-matrix dot-product representation of `wInner`. -/
theorem wInner_eq_dotProduct_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (w u v : ι → ℝ) :
    wInner w u v = u ⬝ᵥ (Matrix.diagonal w *ᵥ v) := by
  simp only [wInner_def, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

section WInnerProps
variable {ι : Type*} [Fintype ι]
/-- Symmetry of `wInner`: $\langle u, v \rangle_w = \langle v, u \rangle_w$. -/
theorem wInner_comm (w u v : ι → ℝ) : wInner w u v = wInner w v u := by
  simp only [wInner_def]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem wInner_zero_left (w v : ι → ℝ) : wInner w 0 v = 0 := by simp [wInner]

@[simp, grind =] theorem wInner_zero_right (w u : ι → ℝ) : wInner w u 0 = 0 := by simp [wInner]

theorem wInner_add_right (w u v₁ v₂ : ι → ℝ) :
    wInner w u (v₁ + v₂) = wInner w u v₁ + wInner w u v₂ := by
  simp only [wInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem wInner_sub_right (w u v₁ v₂ : ι → ℝ) :
    wInner w u (v₁ - v₂) = wInner w u v₁ - wInner w u v₂ := by
  simp only [wInner_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem wInner_smul_right (w : ι → ℝ) (c : ℝ) (u v : ι → ℝ) :
    wInner w u (c • v) = c * wInner w u v := by
  simp only [wInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Non-negativity of $\langle u, u \rangle_w$ for non-negative weights $w_i \ge 0$. -/
theorem wInner_self_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (u : ι → ℝ) : 0 ≤ wInner w u u := by
  rw [wInner_def]
  exact Finset.sum_nonneg fun i _ ↦ by
    simpa only [mul_assoc] using mul_nonneg (hw i) (mul_self_nonneg (u i))

/-- Positive-definiteness of $\langle u, u \rangle_w$ for strictly positive weights $w_i > 0$. -/
theorem wInner_self_eq_zero_iff {w : ι → ℝ} (hw : ∀ i, 0 < w i) (u : ι → ℝ) :
    wInner w u u = 0 ↔ u = 0 := by
  rw [wInner_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
    simpa only [mul_assoc] using mul_nonneg (hw i).le (mul_self_nonneg (u i))]
  refine ⟨fun h ↦ funext fun i ↦ ?_, ?_⟩
  · have hi : w i * (u i * u i) = 0 := by simpa only [mul_assoc] using h i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hi).resolve_left (hw i).ne' |> mul_self_eq_zero.mp
  · rintro rfl i _; simp
end WInnerProps

/-- Norm-compatibility (quadrature-weighted adjointness) of interface transfer operators
$T_- \in \mathbb{R}^{\iota_+ \times \iota_-}$ and $T_+ \in \mathbb{R}^{\iota_- \times \iota_+}$. -/
def IsCompatibleTransfer {ιPlus ιMinus : Type*} (aPlus : ιPlus → ℝ) (aMinus : ιMinus → ℝ)
    (TMinus : Matrix ιPlus ιMinus ℝ) (TPlus : Matrix ιMinus ιPlus ℝ) : Prop :=
  ∀ i j, aPlus i * TMinus i j = aMinus j * TPlus j i

theorem isCompatibleTransfer_def {ιPlus ιMinus : Type*} (aPlus : ιPlus → ℝ) (aMinus : ιMinus → ℝ)
    (TMinus : Matrix ιPlus ιMinus ℝ) (TPlus : Matrix ιMinus ιPlus ℝ) :
    IsCompatibleTransfer aPlus aMinus TMinus TPlus =
      (∀ i j, aPlus i * TMinus i j = aMinus j * TPlus j i) := rfl

theorem isCompatibleTransfer_iff {ιPlus ιMinus : Type*}
    (aPlus : ιPlus → ℝ) (aMinus : ιMinus → ℝ)
    (TMinus : Matrix ιPlus ιMinus ℝ) (TPlus : Matrix ιMinus ιPlus ℝ) :
    IsCompatibleTransfer aPlus aMinus TMinus TPlus ↔
      ∀ i j, aPlus i * TMinus i j = aMinus j * TPlus j i := Iff.rfl

/-- Diagonal-matrix characterization $\mathrm{diag}(a_+)\,T_- = (\mathrm{diag}(a_-)\,T_+)^T$. -/
theorem isCompatibleTransfer_iff_diagonal {ιPlus ιMinus : Type*}
    [Fintype ιPlus] [Fintype ιMinus] [DecidableEq ιPlus] [DecidableEq ιMinus]
    (aPlus : ιPlus → ℝ) (aMinus : ιMinus → ℝ)
    (TMinus : Matrix ιPlus ιMinus ℝ) (TPlus : Matrix ιMinus ιPlus ℝ) :
    IsCompatibleTransfer aPlus aMinus TMinus TPlus ↔
      Matrix.diagonal aPlus * TMinus = (Matrix.diagonal aMinus * TPlus)ᵀ := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h i j ↦ ?_⟩
  · simpa [Matrix.diagonal_mul] using h i j
  · simpa [Matrix.diagonal_mul] using congr_fun (congr_fun h i) j

namespace IsCompatibleTransfer
/-- Symmetry of `IsCompatibleTransfer` upon exchanging the `+` and `-` interface sides. -/
theorem symm {ιPlus ιMinus : Type*} {aPlus : ιPlus → ℝ} {aMinus : ιMinus → ℝ}
    {TMinus : Matrix ιPlus ιMinus ℝ} {TPlus : Matrix ιMinus ιPlus ℝ}
    (h : IsCompatibleTransfer aPlus aMinus TMinus TPlus) :
    IsCompatibleTransfer aMinus aPlus TPlus TMinus := fun j i ↦ (h i j).symm

/-- Conforming identity transfer $(I, I)$ on a shared interface grid is norm-compatible. -/
theorem id {ι : Type*} [DecidableEq ι] (a : ι → ℝ) :
    IsCompatibleTransfer a a (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ) := by
  intro i j; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Composition closure of norm-compatible interface transfer operators. -/
theorem comp {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂] {a₁ : ι₁ → ℝ} {a₂ : ι₂ → ℝ} {a₃ : ι₃ → ℝ}
    {T₁₂ : Matrix ι₁ ι₂ ℝ} {T₂₁ : Matrix ι₂ ι₁ ℝ} {T₂₃ : Matrix ι₂ ι₃ ℝ} {T₃₂ : Matrix ι₃ ι₂ ℝ}
    (h₁₂ : IsCompatibleTransfer a₁ a₂ T₁₂ T₂₁) (h₂₃ : IsCompatibleTransfer a₂ a₃ T₂₃ T₃₂) :
    IsCompatibleTransfer a₁ a₃ (T₁₂ * T₂₃) (T₃₂ * T₂₁) := by
  intro i k; simp only [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    a₁ i * (T₁₂ i j * T₂₃ j k) = (a₁ i * T₁₂ i j) * T₂₃ j k := by ring
    _ = (a₂ j * T₂₃ j k) * T₂₁ j i := by rw [h₁₂ i j]; ring
    _ = a₃ k * (T₃₂ k j * T₂₁ j i) := by rw [h₂₃ j k]; ring

/-- Quadrature-weighted bilinear adjointness of norm-compatible transfers. -/
theorem wInner_mulVec {ιPlus ιMinus : Type*} [Fintype ιPlus] [Fintype ιMinus]
    {aPlus : ιPlus → ℝ} {aMinus : ιMinus → ℝ}
    {TMinus : Matrix ιPlus ιMinus ℝ} {TPlus : Matrix ιMinus ιPlus ℝ}
    (h : IsCompatibleTransfer aPlus aMinus TMinus TPlus)
    (uPlus : ιPlus → ℝ) (uMinus : ιMinus → ℝ) :
    wInner aPlus uPlus (TMinus *ᵥ uMinus) = wInner aMinus uMinus (TPlus *ᵥ uPlus) := by
  simp only [wInner_def, Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    aPlus i * uPlus i * (TMinus i j * uMinus j)
      = (aPlus i * TMinus i j) * uPlus i * uMinus j := by ring
    _ = aMinus j * uMinus j * (TPlus j i * uPlus i) := by rw [h i j]; ring

/-- Explicit summation form of quadrature-weighted adjointness without `DecidableEq`. -/
theorem sum_mul_mulVec {ιPlus ιMinus : Type*} [Fintype ιPlus] [Fintype ιMinus]
    {aPlus : ιPlus → ℝ} {aMinus : ιMinus → ℝ}
    {TMinus : Matrix ιPlus ιMinus ℝ} {TPlus : Matrix ιMinus ιPlus ℝ}
    (h : IsCompatibleTransfer aPlus aMinus TMinus TPlus)
    (uPlus : ιPlus → ℝ) (uMinus : ιMinus → ℝ) :
    ∑ i : ιPlus, aPlus i * uPlus i * (TMinus *ᵥ uMinus) i =
      ∑ j : ιMinus, aMinus j * uMinus j * (TPlus *ᵥ uPlus) j := h.wInner_mulVec uPlus uMinus

/-- Diagonal-matrix `dotProduct` form of norm-compatible adjointness. -/
theorem dotProduct_diagonal_mulVec {ιPlus ιMinus : Type*}
    [Fintype ιPlus] [Fintype ιMinus] [DecidableEq ιPlus] [DecidableEq ιMinus]
    {aPlus : ιPlus → ℝ} {aMinus : ιMinus → ℝ}
    {TMinus : Matrix ιPlus ιMinus ℝ} {TPlus : Matrix ιMinus ιPlus ℝ}
    (h : IsCompatibleTransfer aPlus aMinus TMinus TPlus)
    (uPlus : ιPlus → ℝ) (uMinus : ιMinus → ℝ) :
    uPlus ⬝ᵥ (Matrix.diagonal aPlus *ᵥ (TMinus *ᵥ uMinus)) =
      uMinus ⬝ᵥ (Matrix.diagonal aMinus *ᵥ (TPlus *ᵥ uPlus)) := by
  rw [← wInner_eq_dotProduct_diagonal, ← wInner_eq_dotProduct_diagonal]
  exact h.wInner_mulVec uPlus uMinus

/-- Two-dimensional Kronecker product closure under product surface quadrature weights. -/
theorem kronecker {ιxP ιxM ιyP ιyM : Type*} {axPlus : ιxP → ℝ} {axMinus : ιxM → ℝ}
    {TxMinus : Matrix ιxP ιxM ℝ} {TxPlus : Matrix ιxM ιxP ℝ}
    {ayPlus : ιyP → ℝ} {ayMinus : ιyM → ℝ}
    {TyMinus : Matrix ιyP ιyM ℝ} {TyPlus : Matrix ιyM ιyP ℝ}
    (hx : IsCompatibleTransfer axPlus axMinus TxMinus TxPlus)
    (hy : IsCompatibleTransfer ayPlus ayMinus TyMinus TyPlus) :
    IsCompatibleTransfer (fun p : ιxP × ιyP ↦ axPlus p.1 * ayPlus p.2)
      (fun q : ιxM × ιyM ↦ axMinus q.1 * ayMinus q.2)
      (Matrix.kroneckerMap (· * ·) TxMinus TyMinus)
      (Matrix.kroneckerMap (· * ·) TxPlus TyPlus) := by
  intro ⟨ix, iy⟩ ⟨jx, jy⟩; simp only [Matrix.kroneckerMap_apply]
  calc
    axPlus ix * ayPlus iy * (TxMinus ix jx * TyMinus iy jy)
      = (axPlus ix * TxMinus ix jx) * (ayPlus iy * TyMinus iy jy) := by ring
    _ = axMinus jx * ayMinus jy * (TxPlus jx ix * TyPlus jy iy) := by rw [hx ix jx, hy iy jy]; ring
end IsCompatibleTransfer

/-- Uniform-weight transfer construction with $T_+ = (h_+ / h_-) T_-^T$. -/
theorem isCompatibleTransfer_const_weights {ιPlus ιMinus : Type*}
    {aPlus : ιPlus → ℝ} {aMinus : ιMinus → ℝ} {hPlus hMinus : ℝ}
    {TMinus : Matrix ιPlus ιMinus ℝ} {TPlus : Matrix ιMinus ιPlus ℝ}
    (haPlus : aPlus = fun _ ↦ hPlus) (haMinus : aMinus = fun _ ↦ hMinus)
    (hhMinus : hMinus ≠ 0) (hTPlus : TPlus = (hPlus / hMinus) • TMinusᵀ) :
    IsCompatibleTransfer aPlus aMinus TMinus TPlus := by
  subst haPlus haMinus hTPlus; intro i j
  simp only [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  rw [← mul_assoc, mul_div_cancel₀ hPlus hhMinus]

section SplitSATCancel
variable {ιP ιM : Type*} [Fintype ιP] [Fintype ιM]
  {wPlus : ιP → ℝ} {wMinus : ιM → ℝ} {TMinus : Matrix ιP ιM ℝ} {TPlus : Matrix ιM ιP ℝ}
/-- Exact split-SAT interface energy cancellation identity (compact jump form). -/
theorem compatible_interface_sat_cancel (hCompat : IsCompatibleTransfer wPlus wMinus TMinus TPlus)
    (sPlus vPlus : ιP → ℝ) (sMinus vMinus : ιM → ℝ) :
    -wInner wPlus sPlus vPlus + wInner wMinus sMinus vMinus
      + (1 / 2 : ℝ) * wInner wPlus vPlus (sPlus - TMinus *ᵥ sMinus)
      + (1 / 2 : ℝ) * wInner wPlus sPlus (vPlus - TMinus *ᵥ vMinus)
      - (1 / 2 : ℝ) * wInner wMinus vMinus (sMinus - TPlus *ᵥ sPlus)
      - (1 / 2 : ℝ) * wInner wMinus sMinus (vMinus - TPlus *ᵥ vPlus) = 0 := by
  rw [wInner_sub_right, wInner_sub_right, wInner_sub_right, wInner_sub_right,
    wInner_comm wPlus vPlus sPlus, wInner_comm wMinus vMinus sMinus,
    hCompat.wInner_mulVec vPlus sMinus, hCompat.wInner_mulVec sPlus vMinus]; ring

/-- Expanded 10-term form of the split-SAT interface energy cancellation identity. -/
theorem compatible_interface_sat_cancel_expanded
    (hCompat : IsCompatibleTransfer wPlus wMinus TMinus TPlus)
    (sPlus vPlus : ιP → ℝ) (sMinus vMinus : ιM → ℝ) :
    -wInner wPlus sPlus vPlus + wInner wMinus sMinus vMinus
      + (1 / 2 : ℝ) * wInner wPlus vPlus sPlus - (1 / 2 : ℝ) * wInner wPlus vPlus (TMinus *ᵥ sMinus)
      + (1 / 2 : ℝ) * wInner wPlus sPlus vPlus - (1 / 2 : ℝ) * wInner wPlus sPlus (TMinus *ᵥ vMinus)
      - (1 / 2 : ℝ) * wInner wMinus vMinus sMinus
      + (1 / 2 : ℝ) * wInner wMinus vMinus (TPlus *ᵥ sPlus)
      - (1 / 2 : ℝ) * wInner wMinus sMinus vMinus
      + (1 / 2 : ℝ) * wInner wMinus sMinus (TPlus *ᵥ vPlus) = 0 := by
  have h := compatible_interface_sat_cancel hCompat sPlus vPlus sMinus vMinus
  rw [wInner_sub_right, wInner_sub_right, wInner_sub_right, wInner_sub_right] at h; linarith
end SplitSATCancel

/-- Diagonal-matrix `dotProduct` form of the split-SAT interface energy cancellation identity. -/
theorem compatible_interface_sat_cancel_diagonal {ιP ιM : Type*}
    [Fintype ιP] [Fintype ιM] [DecidableEq ιP] [DecidableEq ιM]
    {wPlus : ιP → ℝ} {wMinus : ιM → ℝ} {TMinus : Matrix ιP ιM ℝ} {TPlus : Matrix ιM ιP ℝ}
    (hCompat : IsCompatibleTransfer wPlus wMinus TMinus TPlus)
    (sPlus vPlus : ιP → ℝ) (sMinus vMinus : ιM → ℝ) :
    -(sPlus ⬝ᵥ (Matrix.diagonal wPlus *ᵥ vPlus)) + (sMinus ⬝ᵥ (Matrix.diagonal wMinus *ᵥ vMinus))
      + (1 / 2 : ℝ) * (vPlus ⬝ᵥ (Matrix.diagonal wPlus *ᵥ (sPlus - TMinus *ᵥ sMinus)))
      + (1 / 2 : ℝ) * (sPlus ⬝ᵥ (Matrix.diagonal wPlus *ᵥ (vPlus - TMinus *ᵥ vMinus)))
      - (1 / 2 : ℝ) * (vMinus ⬝ᵥ (Matrix.diagonal wMinus *ᵥ (sMinus - TPlus *ᵥ sPlus)))
      - (1 / 2 : ℝ) * (sMinus ⬝ᵥ (Matrix.diagonal wMinus *ᵥ (vMinus - TPlus *ᵥ vPlus))) = 0 := by
  simp only [← wInner_eq_dotProduct_diagonal]
  exact compatible_interface_sat_cancel hCompat sPlus vPlus sMinus vMinus
end CompatibleTransfer

/-! ### 4. Three-Dimensional Tensor-Product Staggered SBP Identities -/

section Tensor3D

section Kronecker3Basic
variable {I₁ I₂ I₃ J₁ J₂ J₃ : Type*}
/-- Three-fold Kronecker product $A \otimes B \otimes C$ of real matrices. -/
def kronecker3 (A : Matrix I₁ J₁ ℝ) (B : Matrix I₂ J₂ ℝ) (C : Matrix I₃ J₃ ℝ) :
    Matrix (I₁ × I₂ × I₃) (J₁ × J₂ × J₃) ℝ :=
  Matrix.of fun p q ↦ A p.1 q.1 * B p.2.1 q.2.1 * C p.2.2 q.2.2

theorem kronecker3_def (A : Matrix I₁ J₁ ℝ) (B : Matrix I₂ J₂ ℝ) (C : Matrix I₃ J₃ ℝ) :
    kronecker3 A B C = Matrix.of fun p q ↦ A p.1 q.1 * B p.2.1 q.2.1 * C p.2.2 q.2.2 := rfl

@[simp, grind =] theorem kronecker3_apply (A : Matrix I₁ J₁ ℝ) (B : Matrix I₂ J₂ ℝ)
    (C : Matrix I₃ J₃ ℝ) (p : I₁ × I₂ × I₃) (q : J₁ × J₂ × J₃) :
    kronecker3 A B C p q = A p.1 q.1 * B p.2.1 q.2.1 * C p.2.2 q.2.2 := rfl

/-- Bridge expressing `kronecker3 A B C` as nested `Matrix.kroneckerMap (· * ·)`. -/
theorem kronecker3_eq_kroneckerMap (A : Matrix I₁ J₁ ℝ) (B : Matrix I₂ J₂ ℝ) (C : Matrix I₃ J₃ ℝ) :
    kronecker3 A B C = Matrix.kroneckerMap (· * ·) A (Matrix.kroneckerMap (· * ·) B C) := by
  ext p q; simp [mul_assoc]

/-- Transpose identity $(A \otimes B \otimes C)^T = A^T \otimes B^T \otimes C^T$. -/
theorem kronecker3_transpose (A : Matrix I₁ J₁ ℝ) (B : Matrix I₂ J₂ ℝ) (C : Matrix I₃ J₃ ℝ) :
    (kronecker3 A B C)ᵀ = kronecker3 Aᵀ Bᵀ Cᵀ := rfl
end Kronecker3Basic

/-- Mixed-product property for `kronecker3`. -/
theorem kronecker3_mul {I₁ I₂ I₃ J₁ J₂ J₃ K₁ K₂ K₃ : Type*} [Fintype J₁] [Fintype J₂] [Fintype J₃]
    (A₁ : Matrix I₁ J₁ ℝ) (B₁ : Matrix I₂ J₂ ℝ) (C₁ : Matrix I₃ J₃ ℝ)
    (A₂ : Matrix J₁ K₁ ℝ) (B₂ : Matrix J₂ K₂ ℝ) (C₂ : Matrix J₃ K₃ ℝ) :
    kronecker3 A₁ B₁ C₁ * kronecker3 A₂ B₂ C₂ = kronecker3 (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  open scoped Kronecker in
  rw [kronecker3_eq_kroneckerMap, kronecker3_eq_kroneckerMap, kronecker3_eq_kroneckerMap]
  change (A₁ ⊗ₖ (B₁ ⊗ₖ C₁)) * (A₂ ⊗ₖ (B₂ ⊗ₖ C₂)) = (A₁ * A₂) ⊗ₖ ((B₁ * B₂) ⊗ₖ (C₁ * C₂))
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- Three-fold Kronecker product of diagonal matrices is the diagonal matrix of product weights. -/
theorem kronecker3_diagonal {I₁ I₂ I₃ : Type*} [DecidableEq I₁] [DecidableEq I₂] [DecidableEq I₃]
    (a : I₁ → ℝ) (b : I₂ → ℝ) (c : I₃ → ℝ) :
    kronecker3 (Matrix.diagonal a) (Matrix.diagonal b) (Matrix.diagonal c) =
      Matrix.diagonal (fun p : I₁ × I₂ × I₃ ↦ a p.1 * b p.2.1 * c p.2.2) := by
  ext ⟨i₁, i₂, i₃⟩ ⟨j₁, j₂, j₃⟩
  by_cases h1 : i₁ = j₁
  · subst h1; by_cases h2 : i₂ = j₂
    · subst h2; by_cases h3 : i₃ = j₃ <;> simp [h3]
    · simp [h2]
  · simp [h1]

/-- Three-fold Kronecker product of identity matrices is the 3D identity matrix. -/
theorem kronecker3_one {I₁ I₂ I₃ : Type*} [DecidableEq I₁] [DecidableEq I₂] [DecidableEq I₃] :
    kronecker3 (1 : Matrix I₁ I₁ ℝ) (1 : Matrix I₂ I₂ ℝ) (1 : Matrix I₃ I₃ ℝ) = 1 := by
  rw [← Matrix.diagonal_one, ← Matrix.diagonal_one, ← Matrix.diagonal_one, kronecker3_diagonal]
  simp [Matrix.diagonal_one]

/-- Coordinate-slice action of `kronecker3 Dx 1 1` along axis 1 (`x`). -/
@[simp, grind =] theorem kronecker3_mulVec_one_one {Ix Jx Iy Iz : Type*}
    [Fintype Jx] [Fintype Iy] [Fintype Iz] [DecidableEq Iy] [DecidableEq Iz]
    (Dx : Matrix Ix Jx ℝ) (u : Jx × Iy × Iz → ℝ) (p : Ix × Iy × Iz) :
    (kronecker3 Dx (1 : Matrix Iy Iy ℝ) (1 : Matrix Iz Iz ℝ) *ᵥ u) p =
      (Dx *ᵥ fun jx ↦ u (jx, p.2.1, p.2.2)) p.1 := by
  rcases p with ⟨ix, iy, iz⟩
  simp only [Matrix.mulVec, dotProduct, kronecker3_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun jx _ ↦ ?_
  rw [Fintype.sum_eq_single iy fun jy hjy ↦ by simp [Ne.symm hjy],
    Fintype.sum_eq_single iz fun jz hjz ↦ by simp [Ne.symm hjz]]; simp

/-- Coordinate-slice action of `kronecker3 1 Dy 1` along axis 2 (`y`). -/
@[simp, grind =] theorem kronecker3_one_mulVec_one {Ix Iy Jy Iz : Type*}
    [Fintype Ix] [Fintype Jy] [Fintype Iz] [DecidableEq Ix] [DecidableEq Iz]
    (Dy : Matrix Iy Jy ℝ) (u : Ix × Jy × Iz → ℝ) (p : Ix × Iy × Iz) :
    (kronecker3 (1 : Matrix Ix Ix ℝ) Dy (1 : Matrix Iz Iz ℝ) *ᵥ u) p =
      (Dy *ᵥ fun jy ↦ u (p.1, jy, p.2.2)) p.2.1 := by
  rcases p with ⟨ix, iy, iz⟩
  simp only [Matrix.mulVec, dotProduct, kronecker3_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single ix fun jx hjx ↦ by simp [Ne.symm hjx]]
  refine Finset.sum_congr rfl fun jy _ ↦ ?_
  rw [Fintype.sum_eq_single iz fun jz hjz ↦ by simp [Ne.symm hjz]]; simp

/-- Coordinate-slice action of `kronecker3 1 1 Dz` along axis 3 (`z`). -/
@[simp, grind =] theorem kronecker3_one_one_mulVec {Ix Iy Iz Jz : Type*}
    [Fintype Ix] [Fintype Iy] [Fintype Jz] [DecidableEq Ix] [DecidableEq Iy]
    (Dz : Matrix Iz Jz ℝ) (u : Ix × Iy × Jz → ℝ) (p : Ix × Iy × Iz) :
    (kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ) Dz *ᵥ u) p =
      (Dz *ᵥ fun jz ↦ u (p.1, p.2.1, jz)) p.2.2 := by
  rcases p with ⟨ix, iy, iz⟩
  simp only [Matrix.mulVec, dotProduct, kronecker3_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single ix fun jx hjx ↦ by simp [Ne.symm hjx],
    Fintype.sum_eq_single iy fun jy hjy ↦ by simp [Ne.symm hjy]]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Product quadrature weight $(q_1, q_2) \mapsto w_1(q_1)\,w_2(q_2)$ on a 2D coordinate face. -/
def faceWeight2D {I₁ I₂ : Type*} (w₁ : I₁ → ℝ) (w₂ : I₂ → ℝ) (q : I₁ × I₂) : ℝ := w₁ q.1 * w₂ q.2

theorem faceWeight2D_def {I₁ I₂ : Type*} (w₁ : I₁ → ℝ) (w₂ : I₂ → ℝ) :
    faceWeight2D w₁ w₂ = fun q ↦ w₁ q.1 * w₂ q.2 := rfl

@[simp, grind =] theorem faceWeight2D_apply {I₁ I₂ : Type*} (w₁ : I₁ → ℝ) (w₂ : I₂ → ℝ)
    (q : I₁ × I₂) : faceWeight2D w₁ w₂ q = w₁ q.1 * w₂ q.2 := rfl

/-- Boundary extrapolation trace along axis 1 (`x`) yielding a 2D face field on $I_y \times I_z$. -/
def trace3D1 {Ix Iy Iz : Type*} [Fintype Ix] (b : Ix → ℝ) (u : Ix × Iy × Iz → ℝ) (q : Iy × Iz) :
    ℝ := b ⬝ᵥ fun ix ↦ u (ix, q.1, q.2)

theorem trace3D1_def {Ix Iy Iz : Type*} [Fintype Ix] (b : Ix → ℝ) (u : Ix × Iy × Iz → ℝ) :
    trace3D1 b u = fun q ↦ b ⬝ᵥ fun ix ↦ u (ix, q.1, q.2) := rfl

@[simp, grind =] theorem trace3D1_apply {Ix Iy Iz : Type*} [Fintype Ix] (b : Ix → ℝ)
    (u : Ix × Iy × Iz → ℝ) (q : Iy × Iz) : trace3D1 b u q = b ⬝ᵥ fun ix ↦ u (ix, q.1, q.2) := rfl

/-- Boundary extrapolation trace along axis 2 (`y`) yielding a 2D face field on $I_x \times I_z$. -/
def trace3D2 {Ix Iy Iz : Type*} [Fintype Iy] (b : Iy → ℝ) (u : Ix × Iy × Iz → ℝ) (q : Ix × Iz) :
    ℝ := b ⬝ᵥ fun iy ↦ u (q.1, iy, q.2)

theorem trace3D2_def {Ix Iy Iz : Type*} [Fintype Iy] (b : Iy → ℝ) (u : Ix × Iy × Iz → ℝ) :
    trace3D2 b u = fun q ↦ b ⬝ᵥ fun iy ↦ u (q.1, iy, q.2) := rfl

@[simp, grind =] theorem trace3D2_apply {Ix Iy Iz : Type*} [Fintype Iy] (b : Iy → ℝ)
    (u : Ix × Iy × Iz → ℝ) (q : Ix × Iz) : trace3D2 b u q = b ⬝ᵥ fun iy ↦ u (q.1, iy, q.2) := rfl

/-- Boundary extrapolation trace along axis 3 (`z`) yielding a 2D face field on $I_x \times I_y$. -/
def trace3D3 {Ix Iy Iz : Type*} [Fintype Iz] (b : Iz → ℝ) (u : Ix × Iy × Iz → ℝ) (q : Ix × Iy) :
    ℝ := b ⬝ᵥ fun iz ↦ u (q.1, q.2, iz)

theorem trace3D3_def {Ix Iy Iz : Type*} [Fintype Iz] (b : Iz → ℝ) (u : Ix × Iy × Iz → ℝ) :
    trace3D3 b u = fun q ↦ b ⬝ᵥ fun iz ↦ u (q.1, q.2, iz) := rfl

@[simp, grind =] theorem trace3D3_apply {Ix Iy Iz : Type*} [Fintype Iz] (b : Iz → ℝ)
    (u : Ix × Iy × Iz → ℝ) (q : Ix × Iy) : trace3D3 b u q = b ⬝ᵥ fun iz ↦ u (q.1, q.2, iz) := rfl

private lemma fiber_dotProduct_dir1 {Kx Mx Iy Iz : Type*} [Fintype Kx] [Fintype Mx]
    [Fintype Iy] [Fintype Iz] [DecidableEq Kx] [DecidableEq Iy] [DecidableEq Iz]
    (wx : Kx → ℝ) (wy : Iy → ℝ) (wz : Iz → ℝ) (Dx : Matrix Kx Mx ℝ)
    (u : Kx × Iy × Iz → ℝ) (v : Mx × Iy × Iz → ℝ) :
    u ⬝ᵥ (kronecker3 (Matrix.diagonal wx) (Matrix.diagonal wy) (Matrix.diagonal wz) *ᵥ
        (kronecker3 Dx (1 : Matrix Iy Iy ℝ) (1 : Matrix Iz Iz ℝ) *ᵥ v)) =
      ∑ q : Iy × Iz, (wy q.1 * wz q.2) * ((fun ix ↦ u (ix, q.1, q.2)) ⬝ᵥ
        (Matrix.diagonal wx *ᵥ (Dx *ᵥ fun jx ↦ v (jx, q.1, q.2)))) := by
  rw [kronecker3_diagonal]; simp only [dotProduct, Matrix.mulVec_diagonal,
    kronecker3_mulVec_one_one, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun iy _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun iz _ ↦ Finset.sum_congr rfl fun ix _ ↦ by ring

private lemma fiber_dotProduct_dir2 {Ix Ky My Iz : Type*} [Fintype Ix] [Fintype Ky]
    [Fintype My] [Fintype Iz] [DecidableEq Ix] [DecidableEq Ky] [DecidableEq Iz]
    (wx : Ix → ℝ) (wy : Ky → ℝ) (wz : Iz → ℝ) (Dy : Matrix Ky My ℝ)
    (u : Ix × Ky × Iz → ℝ) (v : Ix × My × Iz → ℝ) :
    u ⬝ᵥ (kronecker3 (Matrix.diagonal wx) (Matrix.diagonal wy) (Matrix.diagonal wz) *ᵥ
        (kronecker3 (1 : Matrix Ix Ix ℝ) Dy (1 : Matrix Iz Iz ℝ) *ᵥ v)) =
      ∑ q : Ix × Iz, (wx q.1 * wz q.2) * ((fun iy ↦ u (q.1, iy, q.2)) ⬝ᵥ
        (Matrix.diagonal wy *ᵥ (Dy *ᵥ fun jy ↦ v (q.1, jy, q.2)))) := by
  rw [kronecker3_diagonal]; simp only [dotProduct, Matrix.mulVec_diagonal,
    kronecker3_one_mulVec_one, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ix _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun iz _ ↦ Finset.sum_congr rfl fun iy _ ↦ by ring

private lemma fiber_dotProduct_dir3 {Ix Iy Kz Mz : Type*} [Fintype Ix] [Fintype Iy]
    [Fintype Kz] [Fintype Mz] [DecidableEq Ix] [DecidableEq Iy] [DecidableEq Kz]
    (wx : Ix → ℝ) (wy : Iy → ℝ) (wz : Kz → ℝ) (Dz : Matrix Kz Mz ℝ)
    (u : Ix × Iy × Kz → ℝ) (v : Ix × Iy × Mz → ℝ) :
    u ⬝ᵥ (kronecker3 (Matrix.diagonal wx) (Matrix.diagonal wy) (Matrix.diagonal wz) *ᵥ
        (kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ) Dz *ᵥ v)) =
      ∑ q : Ix × Iy, (wx q.1 * wy q.2) * ((fun iz ↦ u (q.1, q.2, iz)) ⬝ᵥ
        (Matrix.diagonal wz *ᵥ (Dz *ᵥ fun jz ↦ v (q.1, q.2, jz)))) := by
  rw [kronecker3_diagonal]; simp only [dotProduct, Matrix.mulVec_diagonal,
    kronecker3_one_one_mulVec, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Directional 3D staggered integration by parts along axis 1 (`x`). -/
theorem ibp_kronecker3_dir1 {nx mx : ℕ} {Iy Iz : Type*}
    [Fintype Iy] [Fintype Iz] [DecidableEq Iy] [DecidableEq Iz]
    {axN eLx eRx : Fin nx → ℝ} {axM pLx pRx : Fin mx → ℝ}
    {DxN : Matrix (Fin mx) (Fin nx) ℝ} {DxM : Matrix (Fin nx) (Fin mx) ℝ}
    (hx : IsStaggeredSBPOperator axN axM DxN DxM eLx eRx pLx pRx) (wy : Iy → ℝ) (wz : Iz → ℝ)
    (σ : Fin nx × Iy × Iz → ℝ) (v : Fin mx × Iy × Iz → ℝ) :
    σ ⬝ᵥ (kronecker3 (Matrix.diagonal axN) (Matrix.diagonal wy) (Matrix.diagonal wz) *ᵥ
        (kronecker3 DxM (1 : Matrix Iy Iy ℝ) (1 : Matrix Iz Iz ℝ) *ᵥ v)) +
      v ⬝ᵥ (kronecker3 (Matrix.diagonal axM) (Matrix.diagonal wy) (Matrix.diagonal wz) *ᵥ
        (kronecker3 DxN (1 : Matrix Iy Iy ℝ) (1 : Matrix Iz Iz ℝ) *ᵥ σ)) =
      -wInner (faceWeight2D wy wz) (trace3D1 eLx σ) (trace3D1 pLx v) +
        wInner (faceWeight2D wy wz) (trace3D1 eRx σ) (trace3D1 pRx v) := by
  rw [fiber_dotProduct_dir1, fiber_dotProduct_dir1, ← Finset.sum_add_distrib]
  simp only [wInner_def, faceWeight2D_apply, trace3D1_apply, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [← mul_add, hx.discrete_ibp]; ring

/-- Directional 3D staggered integration by parts along axis 2 (`y`). -/
theorem ibp_kronecker3_dir2 {ny my : ℕ} {Ix Iz : Type*}
    [Fintype Ix] [Fintype Iz] [DecidableEq Ix] [DecidableEq Iz]
    {ayN eLy eRy : Fin ny → ℝ} {ayM pLy pRy : Fin my → ℝ}
    {DyN : Matrix (Fin my) (Fin ny) ℝ} {DyM : Matrix (Fin ny) (Fin my) ℝ}
    (hy : IsStaggeredSBPOperator ayN ayM DyN DyM eLy eRy pLy pRy) (wx : Ix → ℝ) (wz : Iz → ℝ)
    (σ : Ix × Fin ny × Iz → ℝ) (v : Ix × Fin my × Iz → ℝ) :
    σ ⬝ᵥ (kronecker3 (Matrix.diagonal wx) (Matrix.diagonal ayN) (Matrix.diagonal wz) *ᵥ
        (kronecker3 (1 : Matrix Ix Ix ℝ) DyM (1 : Matrix Iz Iz ℝ) *ᵥ v)) +
      v ⬝ᵥ (kronecker3 (Matrix.diagonal wx) (Matrix.diagonal ayM) (Matrix.diagonal wz) *ᵥ
        (kronecker3 (1 : Matrix Ix Ix ℝ) DyN (1 : Matrix Iz Iz ℝ) *ᵥ σ)) =
      -wInner (faceWeight2D wx wz) (trace3D2 eLy σ) (trace3D2 pLy v) +
        wInner (faceWeight2D wx wz) (trace3D2 eRy σ) (trace3D2 pRy v) := by
  rw [fiber_dotProduct_dir2, fiber_dotProduct_dir2, ← Finset.sum_add_distrib]
  simp only [wInner_def, faceWeight2D_apply, trace3D2_apply, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [← mul_add, hy.discrete_ibp]; ring

/-- Directional 3D staggered integration by parts along axis 3 (`z`). -/
theorem ibp_kronecker3_dir3 {nz mz : ℕ} {Ix Iy : Type*}
    [Fintype Ix] [Fintype Iy] [DecidableEq Ix] [DecidableEq Iy]
    {azN eLz eRz : Fin nz → ℝ} {azM pLz pRz : Fin mz → ℝ}
    {DzN : Matrix (Fin mz) (Fin nz) ℝ} {DzM : Matrix (Fin nz) (Fin mz) ℝ}
    (hz : IsStaggeredSBPOperator azN azM DzN DzM eLz eRz pLz pRz) (wx : Ix → ℝ) (wy : Iy → ℝ)
    (σ : Ix × Iy × Fin nz → ℝ) (v : Ix × Iy × Fin mz → ℝ) :
    σ ⬝ᵥ (kronecker3 (Matrix.diagonal wx) (Matrix.diagonal wy) (Matrix.diagonal azN) *ᵥ
        (kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ) DzM *ᵥ v)) +
      v ⬝ᵥ (kronecker3 (Matrix.diagonal wx) (Matrix.diagonal wy) (Matrix.diagonal azM) *ᵥ
        (kronecker3 (1 : Matrix Ix Ix ℝ) (1 : Matrix Iy Iy ℝ) DzN *ᵥ σ)) =
      -wInner (faceWeight2D wx wy) (trace3D3 eLz σ) (trace3D3 pLz v) +
        wInner (faceWeight2D wx wy) (trace3D3 eRz σ) (trace3D3 pRz v) := by
  rw [fiber_dotProduct_dir3, fiber_dotProduct_dir3, ← Finset.sum_add_distrib]
  simp only [wInner_def, faceWeight2D_apply, trace3D3_apply, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [← mul_add, hz.discrete_ibp]; ring

/-- Adjointness between a lifted axis-1 SAT penalty field and `trace3D1`. -/
theorem dotProduct_lift3D1 {Ix Iy Iz : Type*} [Fintype Ix] [Fintype Iy] [Fintype Iz]
    (wy : Iy → ℝ) (wz : Iz → ℝ) (b : Ix → ℝ) (u : Ix × Iy × Iz → ℝ) (g : Iy × Iz → ℝ) :
    u ⬝ᵥ (fun p : Ix × Iy × Iz ↦ wy p.2.1 * wz p.2.2 * b p.1 * g (p.2.1, p.2.2)) =
      wInner (faceWeight2D wy wz) (trace3D1 b u) g := by
  simp only [dotProduct, wInner_def, faceWeight2D_apply, trace3D1_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun iy _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun iz _ ↦ Finset.sum_congr rfl fun ix _ ↦ by ring

/-- Adjointness between a lifted axis-2 SAT penalty field and `trace3D2`. -/
theorem dotProduct_lift3D2 {Ix Iy Iz : Type*} [Fintype Ix] [Fintype Iy] [Fintype Iz]
    (wx : Ix → ℝ) (wz : Iz → ℝ) (b : Iy → ℝ) (u : Ix × Iy × Iz → ℝ) (g : Ix × Iz → ℝ) :
    u ⬝ᵥ (fun p : Ix × Iy × Iz ↦ wx p.1 * wz p.2.2 * b p.2.1 * g (p.1, p.2.2)) =
      wInner (faceWeight2D wx wz) (trace3D2 b u) g := by
  simp only [dotProduct, wInner_def, faceWeight2D_apply, trace3D2_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ix _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun iz _ ↦ Finset.sum_congr rfl fun iy _ ↦ by ring

/-- Adjointness between a lifted axis-3 SAT penalty field and `trace3D3`. -/
theorem dotProduct_lift3D3 {Ix Iy Iz : Type*} [Fintype Ix] [Fintype Iy] [Fintype Iz]
    (wx : Ix → ℝ) (wy : Iy → ℝ) (b : Iz → ℝ) (u : Ix × Iy × Iz → ℝ) (g : Ix × Iy → ℝ) :
    u ⬝ᵥ (fun p : Ix × Iy × Iz ↦ wx p.1 * wy p.2.1 * b p.2.2 * g (p.1, p.2.1)) =
      wInner (faceWeight2D wx wy) (trace3D3 b u) g := by
  simp only [dotProduct, wInner_def, faceWeight2D_apply, trace3D3_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring
end Tensor3D

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Primal endpoint weights $[1/2, 1/2]^T$ on $[0, 1]$ for the $(n = 2, m = 1)$ witness. -/
noncomputable def midpointStaggeredAN : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Dual midpoint quadrature weight $[1]^T$ on $[0, 1]$ for the $(n = 2, m = 1)$ witness. -/
def midpointStaggeredAM : Fin 1 → ℝ := ![1]

/-- Primal-to-dual central difference matrix $[-1\;\;1] \in \mathbb{R}^{1 \times 2}$ on $[0, 1]$. -/
def midpointStaggeredDN : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -1 else 1

/-- Dual-to-primal differentiation matrix $0 \in \mathbb{R}^{2 \times 1}$ on a single-cell grid. -/
def midpointStaggeredDM : Matrix (Fin 2) (Fin 1) ℝ := 0

/-- Left primal boundary selector $[1, 0]^T$ for the $(n = 2, m = 1)$ staggered grid. -/
def midpointStaggeredEL : Fin 2 → ℝ := ![1, 0]

/-- Right primal boundary selector $[0, 1]^T$ for the $(n = 2, m = 1)$ staggered grid. -/
def midpointStaggeredER : Fin 2 → ℝ := ![0, 1]

/-- Left dual constant-extrapolation vector $[1]^T$ for the $(n = 2, m = 1)$ staggered grid. -/
def midpointStaggeredPL : Fin 1 → ℝ := ![1]

/-- Right dual constant-extrapolation vector $[1]^T$ for the $(n = 2, m = 1)$ staggered grid. -/
def midpointStaggeredPR : Fin 1 → ℝ := ![1]

theorem midpointStaggeredAN_def : midpointStaggeredAN = ![1 / 2, 1 / 2] := rfl

theorem midpointStaggeredAM_def : midpointStaggeredAM = ![1] := rfl

theorem midpointStaggeredDN_def :
    midpointStaggeredDN = Matrix.of fun _ j ↦ if j = 0 then -1 else 1 := rfl

theorem midpointStaggeredDM_def : midpointStaggeredDM = 0 := rfl

theorem midpointStaggeredEL_def : midpointStaggeredEL = ![1, 0] := rfl

theorem midpointStaggeredER_def : midpointStaggeredER = ![0, 1] := rfl

theorem midpointStaggeredPL_def : midpointStaggeredPL = ![1] := rfl

theorem midpointStaggeredPR_def : midpointStaggeredPR = ![1] := rfl

/-- Non-vacuity witness: the $(n = 2, m = 1)$ operator pair satisfies `IsStaggeredSBPOperator`. -/
theorem isStaggeredSBPOperator_midpoint :
    IsStaggeredSBPOperator midpointStaggeredAN midpointStaggeredAM
      midpointStaggeredDN midpointStaggeredDM midpointStaggeredEL midpointStaggeredER
      midpointStaggeredPL midpointStaggeredPR := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · fin_cases i <;> simp [midpointStaggeredAN]
  · fin_cases j; simp [midpointStaggeredAM]
  · fin_cases i <;> fin_cases j <;>
      simp [midpointStaggeredAN, midpointStaggeredAM, midpointStaggeredDN, midpointStaggeredDM,
        midpointStaggeredEL, midpointStaggeredER, midpointStaggeredPL, midpointStaggeredPR]

/-- Primal quadrature weights $[1/2, 1, 1/2]^T$ on $[0, 2]$ for the $(n = 3, m = 2)$ witness. -/
noncomputable def twoCellStaggeredAN : Fin 3 → ℝ := ![1 / 2, 1, 1 / 2]

/-- Dual quadrature weights $[1, 1]^T$ on $[0, 2]$ for the $(n = 3, m = 2)$ witness. -/
def twoCellStaggeredAM : Fin 2 → ℝ := ![1, 1]

/-- Primal-to-dual difference matrix for the two-cell $(n = 3, m = 2)$ staggered SBP witness. -/
def twoCellStaggeredDN : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun j i ↦ if j = 0 then (if i = 0 then -1 else if i = 1 then 1 else 0)
    else (if i = 1 then -1 else if i = 2 then 1 else 0)

/-- Non-zero dual-to-primal difference matrix for the $(n = 3, m = 2)$ staggered SBP witness. -/
def twoCellStaggeredDM : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 then (if j = 0 then -1 else 1) else 0

theorem twoCellStaggeredAN_def : twoCellStaggeredAN = ![1 / 2, 1, 1 / 2] := rfl

theorem twoCellStaggeredAM_def : twoCellStaggeredAM = ![1, 1] := rfl

theorem twoCellStaggeredDN_def : twoCellStaggeredDN = Matrix.of fun j i ↦
    if j = 0 then (if i = 0 then -1 else if i = 1 then 1 else 0)
    else (if i = 1 then -1 else if i = 2 then 1 else 0) := rfl

theorem twoCellStaggeredDM_def : twoCellStaggeredDM =
    Matrix.of fun i j ↦ if i = 1 then (if j = 0 then -1 else 1) else 0 := rfl

/-- Non-vacuity witness with interior node and non-zero `DN` and `DM`. -/
theorem isStaggeredSBPOperator_twoCell :
    IsStaggeredSBPOperator twoCellStaggeredAN twoCellStaggeredAM
      twoCellStaggeredDN twoCellStaggeredDM ![1, 0, 0] ![0, 0, 1] ![1, 0] ![0, 1] := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, Matrix.ext fun i j ↦ ?_⟩
  · fin_cases i <;> simp [twoCellStaggeredAN]
  · fin_cases j <;> simp [twoCellStaggeredAM]
  · fin_cases i <;> fin_cases j <;>
      simp [twoCellStaggeredAN, twoCellStaggeredAM, twoCellStaggeredDN, twoCellStaggeredDM]

/-- Sharpness witness: flipping the sign of `eL` refutes `IsStaggeredSBPOperator`. -/
theorem not_isStaggeredSBPOperator_neg_eL :
    ¬ IsStaggeredSBPOperator midpointStaggeredAN midpointStaggeredAM
        midpointStaggeredDN midpointStaggeredDM (-midpointStaggeredEL) midpointStaggeredER
        midpointStaggeredPL midpointStaggeredPR := by
  intro hop; have h00 := hop.stiffness_apply 0 0
  simp [midpointStaggeredAN, midpointStaggeredAM, midpointStaggeredDN, midpointStaggeredDM,
    midpointStaggeredEL, midpointStaggeredER, midpointStaggeredPL, midpointStaggeredPR] at h00
  norm_num at h00

/-- Positive witness for `IsCompatibleTransfer` across a `1:2` refined interface. -/
theorem isCompatibleTransfer_oneToTwo :
    IsCompatibleTransfer (![1] : Fin 1 → ℝ) (![1 / 2, 1 / 2] : Fin 2 → ℝ)
      (Matrix.of fun _ _ ↦ (1 / 2 : ℝ)) (Matrix.of fun _ _ ↦ (1 : ℝ)) := by
  intro i j; fin_cases i; fin_cases j <;> simp

/-- Negative witness for `IsCompatibleTransfer` when omitting the $1/2$ quadrature-ratio factor. -/
theorem not_isCompatibleTransfer_oneToTwo_unweighted :
    ¬ IsCompatibleTransfer (![1] : Fin 1 → ℝ) (![1 / 2, 1 / 2] : Fin 2 → ℝ)
        (Matrix.of fun _ _ ↦ (1 : ℝ)) (Matrix.of fun _ _ ↦ (1 : ℝ)) := by
  intro h; have h00 := h 0 0; simp at h00

/-- Sharpness of `compatible_interface_sat_cancel`: omitting the $1/2$ quadrature-ratio scaling
produces a non-zero split-SAT interface energy rate of $-1/2 \neq 0$. -/
theorem incompatible_oneToTwo_sat_ne_zero :
    -wInner (![1] : Fin 1 → ℝ) ![0] ![1]
      + wInner (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1, 1] ![0, 0]
      + (1 / 2 : ℝ) * wInner (![1] : Fin 1 → ℝ) ![1]
          (![0] - (Matrix.of fun _ _ ↦ (1 : ℝ)) *ᵥ (![1, 1] : Fin 2 → ℝ))
      + (1 / 2 : ℝ) * wInner (![1] : Fin 1 → ℝ) ![0]
          (![1] - (Matrix.of fun _ _ ↦ (1 : ℝ)) *ᵥ (![0, 0] : Fin 2 → ℝ))
      - (1 / 2 : ℝ) * wInner (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![0, 0]
          (![1, 1] - (Matrix.of fun _ _ ↦ (1 : ℝ)) *ᵥ (![0] : Fin 1 → ℝ))
      - (1 / 2 : ℝ) * wInner (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![1, 1]
          (![0, 0] - (Matrix.of fun _ _ ↦ (1 : ℝ)) *ᵥ (![1] : Fin 1 → ℝ)) = -(1 / 2 : ℝ) := by
  simp [wInner, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]; norm_num

end Witnesses
end NumericalAnalysis.SummationByParts
