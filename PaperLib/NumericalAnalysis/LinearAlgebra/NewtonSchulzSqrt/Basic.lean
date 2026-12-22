module

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.SchattenNorm
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Coupled Newton–Schulz Iteration for the Matrix Square Root

This module develops the coupled Newton–Schulz (Denman–Beavers / Higham) iteration for computing
the principal square root `CFC.sqrt A` of a positive-semidefinite matrix `A : Matrix n n 𝕜` over
`𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`):

1. **Frobenius matrix norm (`Matrix.entryFrobeniusNorm`)**: unambiguous wrapper around Mathlib's
   `Matrix.frobeniusNormedAddCommGroup` together with entrywise sum-of-squares, diagonal,
   unitary-conjugation invariance, and Euclidean operator norm dominance
   `‖A‖ ≤ A.entryFrobeniusNorm`.
2. **Coupled Newton–Schulz step and sequence (`Matrix.newtonSchulzSqrtStep`,
   `Matrix.newtonSchulzSqrtPair`, `Matrix.newtonSchulzSqrtY`, `Matrix.newtonSchulzSqrtZ`,
   `Matrix.newtonSchulzSqrtApprox`)**: the coupled recurrence
   `Y_{k+1} = (1 / 2) • Y_k * (3 • 1 - Z_k * Y_k)`,
   `Z_{k+1} = (1 / 2) • (3 • 1 - Z_k * Y_k) * Z_k` initialized from
   `Y_0 = (A.entryFrobeniusNorm⁻¹ : 𝕜) • A` and `Z_0 = 1`, with scaled square-root approximant
   `newtonSchulzSqrtApprox A k = (Real.sqrt A.entryFrobeniusNorm : 𝕜) • newtonSchulzSqrtY A k`.
3. **Algebraic invariances and scalar residual contraction**: zero-matrix vanishing, unitary
   conjugation equivariance, diagonal reduction, the scalar product recurrence
   `1 - p_{k+1} = (1 / 4) * (1 - p_k) ^ 2 * (4 - p_k)`, the linear invariant `y_k = μ * z_k`,
   and the sharp coordinatewise bound `0 ≤ √μ - y_k ≤ √μ * (1 - μ) ^ (2 ^ k)` for `0 ≤ μ ≤ 1`.
4. **Doubly-exponential error bounds and quadratic convergence**: for any positive-semidefinite
   matrix `A : Matrix n n 𝕜`, `newtonSchulzSqrtApprox A k` converges quadratically to `CFC.sqrt A`
   as `k → ∞` in both the Euclidean spectral operator norm and the Frobenius norm, with explicit
   doubly-exponential `q ^ (2 ^ k)` bounds (`0 ≤ q < 1` when `A ≠ 0`) as well as `O(2 ^ (-k))`
   bounds for both `newtonSchulzSqrtApprox A k` and its matrix powers
   `(newtonSchulzSqrtApprox A k) ^ p`.
5. **Concrete `Fin 2` and `Fin 1` witnesses**: a positive non-diagonal `2 × 2` real SPD witness
   verifying exact spectral contraction and convergence, and a negative definite `1 × 1` witness
   showing failure of convergence outside the positive-semidefinite cone.

## Main declarations

- `Matrix.entryFrobeniusNorm`, `Matrix.entryFrobeniusNorm_def`, `Matrix.entryFrobeniusNorm_nonneg`,
  `Matrix.entryFrobeniusNorm_eq_zero_iff`, `Matrix.entryFrobeniusNorm_diagonal`,
  `Matrix.entryFrobeniusNorm_unitary_conj`, `Matrix.l2_opNorm_le_entryFrobeniusNorm`.
- `Matrix.newtonSchulzSqrtStep`, `Matrix.newtonSchulzSqrtStep_def`,
  `Matrix.newtonSchulzSqrtPair`, `Matrix.newtonSchulzSqrtPair_zero`,
  `Matrix.newtonSchulzSqrtPair_succ`, `Matrix.newtonSchulzSqrtY`,
  `Matrix.newtonSchulzSqrtZ`, `Matrix.newtonSchulzSqrtApprox`,
  `Matrix.newtonSchulzSqrtApprox_def`, `Matrix.scalarNewtonSchulzStep`,
  `Matrix.scalarNewtonSchulzPair`.
- `Matrix.newtonSchulzSqrtY_zero`, `Matrix.newtonSchulzSqrtApprox_zero`,
  `Matrix.newtonSchulzSqrtStep_unitary_conj`, `Matrix.newtonSchulzSqrtApprox_diagonal`,
  `Matrix.PosSemidef.newtonSchulzSqrtApprox_eq_conj`, `Matrix.PosSemidef.sqrt_eq_conj_diagonal`.
- `Matrix.PosSemidef.l2_opNorm_newtonSchulzSqrtApprox_sub_sqrt_le`,
  `Matrix.PosSemidef.entryFrobeniusNorm_newtonSchulzSqrtApprox_sub_sqrt_le`,
  `Matrix.PosSemidef.tendsto_newtonSchulzSqrtApprox`,
  `Matrix.PosSemidef.tendsto_newtonSchulzSqrtApprox_entryFrobenius`,
  `Matrix.PosSemidef.exists_l2_opNorm_newtonSchulzSqrtApprox_sub_le`,
  `Matrix.PosSemidef.exists_l2_opNorm_newtonSchulzSqrtApprox_pow_sub_le`,
  `Matrix.PosSemidef.exists_spectral_newtonSchulzSqrtApprox_sub_le`.
- `Matrix.newtonSchulzSqrtApprox_fin_two_witness`,
  `Matrix.newtonSchulzSqrtApprox_neg_one_witness`.

## References

* Naiqi Li, Yuqiu Xie, Peiyuan Liu, Tao Dai, Yong Jiang, et al., *Efficient Differentiable
  Approximation of Generalized Low-rank Regularization*, arXiv:2505.15407 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace Topology

namespace Matrix

/-! ### Frobenius norm helper -/

section FrobeniusHelper

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- The Frobenius norm `‖A‖_F = √(∑ i, ∑ j, ‖A i j‖ ^ 2)` of a matrix `A : Matrix m n 𝕜`. -/
noncomputable def entryFrobeniusNorm (A : Matrix m n 𝕜) : ℝ :=
  @Norm.norm (Matrix m n 𝕜) Matrix.frobeniusNormedAddCommGroup.toNorm A

/-- Definitional expansion of `Matrix.entryFrobeniusNorm` in terms of entrywise squared norms. -/
theorem entryFrobeniusNorm_def (A : Matrix m n 𝕜) :
    A.entryFrobeniusNorm = (∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  exact frobenius_norm_def A

/-- Squared Frobenius norm as a finite sum of squared entry norms. -/
theorem entryFrobeniusNorm_sq (A : Matrix m n 𝕜) :
    A.entryFrobeniusNorm ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [entryFrobeniusNorm_def, ← Real.sqrt_eq_rpow]
  have hnn : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Real.sq_sqrt hnn]
  simp only [Real.rpow_two]

/-- Nonnegativity of `Matrix.entryFrobeniusNorm`. -/
@[simp]
theorem entryFrobeniusNorm_nonneg (A : Matrix m n 𝕜) : 0 ≤ A.entryFrobeniusNorm := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_nonneg A

/-- The Frobenius norm of the zero matrix is `0`. -/
@[simp, grind =]
theorem entryFrobeniusNorm_zero : (0 : Matrix m n 𝕜).entryFrobeniusNorm = 0 := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_zero

/-- Definiteness of `Matrix.entryFrobeniusNorm`: `A.entryFrobeniusNorm = 0 ↔ A = 0`. -/
@[simp, grind =]
theorem entryFrobeniusNorm_eq_zero_iff {A : Matrix m n 𝕜} : A.entryFrobeniusNorm = 0 ↔ A = 0 := by
  open scoped Matrix.Norms.Frobenius in
  exact norm_eq_zero

/-- Positivity of `Matrix.entryFrobeniusNorm` for nonzero matrices. -/
theorem entryFrobeniusNorm_pos_of_ne_zero {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    0 < A.entryFrobeniusNorm :=
  lt_of_le_of_ne (entryFrobeniusNorm_nonneg A) (Ne.symm (entryFrobeniusNorm_eq_zero_iff.not.mpr hA))

/-- Frobenius norm of a diagonal matrix: `(diagonal d).entryFrobeniusNorm = √(∑ i, ‖d i‖ ^ 2)`. -/
@[simp]
theorem entryFrobeniusNorm_diagonal [DecidableEq n] (d : n → 𝕜) :
    (diagonal d).entryFrobeniusNorm = Real.sqrt (∑ i : n, ‖d i‖ ^ 2) := by
  open scoped Matrix.Norms.Frobenius in
  rw [entryFrobeniusNorm, frobenius_norm_diagonal, PiLp.norm_eq_of_L2]

/-- Unitary conjugation invariance of `Matrix.entryFrobeniusNorm`. -/
theorem entryFrobeniusNorm_unitary_conj [DecidableEq n] (U : unitaryGroup n 𝕜)
    (A : Matrix n n 𝕜) :
    ((U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)ᴴ).entryFrobeniusNorm = A.entryFrobeniusNorm := by
  open scoped Matrix.Norms.Frobenius in
  exact frobenius_norm_unitary_conj U A

open scoped Matrix.Norms.L2Operator in
/-- Dominance of the Frobenius norm over the Euclidean spectral operator norm:
`‖A‖ ≤ A.entryFrobeniusNorm` for any rectangular matrix `A : Matrix m n 𝕜`. -/
theorem l2_opNorm_le_entryFrobeniusNorm [DecidableEq n] (A : Matrix m n 𝕜) :
    ‖A‖ ≤ A.entryFrobeniusNorm := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (entryFrobeniusNorm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (entryFrobeniusNorm_nonneg A) (norm_nonneg x))).mp ?_
  have hnorm_sq :
      ‖((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) x‖ ^ 2 =
        ∑ i : m, ‖∑ j : n, A i j * x.ofLp j‖ ^ 2 := by
    rw [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', EuclideanSpace.norm_sq_eq]
    rfl
  rw [hnorm_sq, mul_pow, entryFrobeniusNorm_sq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    ‖∑ j : n, A i j * x.ofLp j‖ ^ 2
        ≤ (∑ j : n, ‖A i j‖ * ‖x.ofLp j‖) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          simpa only [norm_mul] using norm_sum_le Finset.univ (fun j ↦ A i j * x.ofLp j)
    _ ≤ (∑ j : n, ‖A i j‖ ^ 2) * ∑ j : n, ‖x.ofLp j‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖)

end FrobeniusHelper

/-! ### Coupled Newton–Schulz step and sequence definitions -/

section Definitions

/-- One coupled Newton–Schulz matrix square-root step:
`newtonSchulzSqrtStep Y Z = ((1 / 2) • (Y * (3 • 1 - Z * Y)), (1 / 2) • ((3 • 1 - Z * Y) * Z))`. -/
def newtonSchulzSqrtStep {R n : Type*} [DivisionRing R] [Fintype n] [DecidableEq n]
    (Y Z : Matrix n n R) : Matrix n n R × Matrix n n R :=
  ((1 / 2 : R) • (Y * (3 • (1 : Matrix n n R) - Z * Y)),
    (1 / 2 : R) • ((3 • (1 : Matrix n n R) - Z * Y) * Z))

/-- Definitional expansion of `Matrix.newtonSchulzSqrtStep`. -/
theorem newtonSchulzSqrtStep_def {R n : Type*} [DivisionRing R] [Fintype n] [DecidableEq n]
    (Y Z : Matrix n n R) :
    newtonSchulzSqrtStep Y Z =
      ((1 / 2 : R) • (Y * (3 • (1 : Matrix n n R) - Z * Y)),
        (1 / 2 : R) • ((3 • (1 : Matrix n n R) - Z * Y) * Z)) :=
  rfl

/-- Applying `newtonSchulzSqrtStep` with `Y = 0` yields `0` in the first component. -/
@[simp, grind =]
theorem newtonSchulzSqrtStep_zero_left {R n : Type*} [DivisionRing R] [Fintype n] [DecidableEq n]
    (Z : Matrix n n R) :
    (newtonSchulzSqrtStep (0 : Matrix n n R) Z).1 = 0 := by
  simp [newtonSchulzSqrtStep_def]

/-- Coupled Newton–Schulz matrix square-root sequence starting from `(Y₀, Z₀)`. -/
def newtonSchulzSqrtPair {R n : Type*} [DivisionRing R] [Fintype n] [DecidableEq n]
    (Y₀ Z₀ : Matrix n n R) : ℕ → Matrix n n R × Matrix n n R
  | 0 => (Y₀, Z₀)
  | k + 1 =>
    let prev := newtonSchulzSqrtPair Y₀ Z₀ k
    newtonSchulzSqrtStep prev.1 prev.2

/-- Initial pair of `Matrix.newtonSchulzSqrtPair`: `newtonSchulzSqrtPair Y₀ Z₀ 0 = (Y₀, Z₀)`. -/
@[simp, grind =]
theorem newtonSchulzSqrtPair_zero {R n : Type*} [DivisionRing R] [Fintype n] [DecidableEq n]
    (Y₀ Z₀ : Matrix n n R) :
    newtonSchulzSqrtPair Y₀ Z₀ 0 = (Y₀, Z₀) :=
  rfl

/-- Recursive step of `Matrix.newtonSchulzSqrtPair`. -/
@[simp, grind =]
theorem newtonSchulzSqrtPair_succ {R n : Type*} [DivisionRing R] [Fintype n] [DecidableEq n]
    (Y₀ Z₀ : Matrix n n R) (k : ℕ) :
    newtonSchulzSqrtPair Y₀ Z₀ (k + 1) =
      newtonSchulzSqrtStep (newtonSchulzSqrtPair Y₀ Z₀ k).1 (newtonSchulzSqrtPair Y₀ Z₀ k).2 :=
  rfl

/-- Primary Newton–Schulz iterate `Y_k` for `A : Matrix n n 𝕜`, initialized at
`Y_0 = (A.entryFrobeniusNorm⁻¹ : 𝕜) • A` and `Z_0 = 1`. -/
noncomputable def newtonSchulzSqrtY {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (k : ℕ) : Matrix n n 𝕜 :=
  (newtonSchulzSqrtPair (((A.entryFrobeniusNorm)⁻¹ : 𝕜) • A) 1 k).1

/-- Auxiliary Newton–Schulz iterate `Z_k` for `A : Matrix n n 𝕜`, initialized at
`Y_0 = (A.entryFrobeniusNorm⁻¹ : 𝕜) • A` and `Z_0 = 1`. -/
noncomputable def newtonSchulzSqrtZ {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (k : ℕ) : Matrix n n 𝕜 :=
  (newtonSchulzSqrtPair (((A.entryFrobeniusNorm)⁻¹ : 𝕜) • A) 1 k).2

/-- Scaled Newton–Schulz matrix square-root approximation
`√(A.entryFrobeniusNorm) • newtonSchulzSqrtY A k` converging to `CFC.sqrt A` when `A` is positive
semidefinite. -/
noncomputable def newtonSchulzSqrtApprox {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (k : ℕ) : Matrix n n 𝕜 :=
  (Real.sqrt A.entryFrobeniusNorm : 𝕜) • newtonSchulzSqrtY A k

/-- Definitional expansion of `Matrix.newtonSchulzSqrtApprox`. -/
theorem newtonSchulzSqrtApprox_def {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (k : ℕ) :
    newtonSchulzSqrtApprox A k = (Real.sqrt A.entryFrobeniusNorm : 𝕜) • newtonSchulzSqrtY A k :=
  rfl

/-- Initial primary iterate `newtonSchulzSqrtY A 0 = (A.entryFrobeniusNorm⁻¹ : 𝕜) • A`. -/
@[simp, grind =]
theorem newtonSchulzSqrtY_zero_step {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) :
    newtonSchulzSqrtY A 0 = ((A.entryFrobeniusNorm)⁻¹ : 𝕜) • A :=
  rfl

/-- Initial auxiliary iterate `newtonSchulzSqrtZ A 0 = 1`. -/
@[simp, grind =]
theorem newtonSchulzSqrtZ_zero_step {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) :
    newtonSchulzSqrtZ A 0 = 1 :=
  rfl

/-- Recursive step for `Matrix.newtonSchulzSqrtY`. -/
@[simp, grind =]
theorem newtonSchulzSqrtY_succ {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (k : ℕ) :
    newtonSchulzSqrtY A (k + 1) =
      (1 / 2 : 𝕜) •
        (newtonSchulzSqrtY A k * (3 • 1 - newtonSchulzSqrtZ A k * newtonSchulzSqrtY A k)) :=
  rfl

/-- Recursive step for `Matrix.newtonSchulzSqrtZ`. -/
@[simp, grind =]
theorem newtonSchulzSqrtZ_succ {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (k : ℕ) :
    newtonSchulzSqrtZ A (k + 1) =
      (1 / 2 : 𝕜) •
        ((3 • 1 - newtonSchulzSqrtZ A k * newtonSchulzSqrtY A k) * newtonSchulzSqrtZ A k) :=
  rfl

/-- Every primary Newton–Schulz iterate of the zero matrix vanishes. -/
@[simp, grind =]
theorem newtonSchulzSqrtY_zero {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (k : ℕ) :
    newtonSchulzSqrtY (0 : Matrix n n 𝕜) k = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

/-- Every scaled Newton–Schulz square-root approximant of the zero matrix vanishes. -/
@[simp, grind =]
theorem newtonSchulzSqrtApprox_zero {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (k : ℕ) :
    newtonSchulzSqrtApprox (0 : Matrix n n 𝕜) k = 0 := by
  simp [newtonSchulzSqrtApprox_def]

/-- Scalar coupled Newton–Schulz step `((1 / 2) * y * (3 - z * y), (1 / 2) * (3 - z * y) * z)`. -/
noncomputable def scalarNewtonSchulzStep (y z : ℝ) : ℝ × ℝ :=
  ((1 / 2) * y * (3 - z * y), (1 / 2) * (3 - z * y) * z)

/-- Scalar coupled Newton–Schulz sequence starting from `(y₀, z₀)`. -/
noncomputable def scalarNewtonSchulzPair (y₀ z₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (y₀, z₀)
  | k + 1 =>
    let prev := scalarNewtonSchulzPair y₀ z₀ k
    scalarNewtonSchulzStep prev.1 prev.2

end Definitions

/-! ### Unitary conjugation equivariance and diagonal reduction -/

section SpectralReduction

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

omit [Fintype n] in
private lemma smul_diagonal_eq (r : 𝕜) (d : n → 𝕜) :
    r • diagonal d = diagonal (fun i ↦ r * d i) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma entryFrobeniusNorm_conjStarAlgAut (U : unitaryGroup n 𝕜) (A : Matrix n n 𝕜) :
    (Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U A).entryFrobeniusNorm = A.entryFrobeniusNorm := by
  rw [Unitary.conjStarAlgAut_apply]
  exact entryFrobeniusNorm_unitary_conj U A

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_conjStarAlgAut (U : unitaryGroup n 𝕜) (A : Matrix n n 𝕜) :
    ‖Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U A‖ = ‖A‖ := by
  rw [Unitary.conjStarAlgAut_apply]
  exact l2_opNorm_unitary_conj U A

/-- Unitary conjugation equivariance of `Matrix.newtonSchulzSqrtStep`. -/
theorem newtonSchulzSqrtStep_unitary_conj (U : unitaryGroup n 𝕜) (Y Z : Matrix n n 𝕜) :
    let Φ := Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U
    newtonSchulzSqrtStep (Φ Y) (Φ Z) =
      (Φ (newtonSchulzSqrtStep Y Z).1, Φ (newtonSchulzSqrtStep Y Z).2) := by
  intro Φ
  simp only [newtonSchulzSqrtStep_def, map_mul, map_sub, map_smul, map_one, map_nsmul]

/-- Unitary conjugation equivariance of `Matrix.newtonSchulzSqrtPair`. -/
theorem newtonSchulzSqrtPair_unitary_conj (U : unitaryGroup n 𝕜) (Y₀ Z₀ : Matrix n n 𝕜)
    (k : ℕ) :
    let Φ := Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U
    newtonSchulzSqrtPair (Φ Y₀) (Φ Z₀) k =
      (Φ (newtonSchulzSqrtPair Y₀ Z₀ k).1, Φ (newtonSchulzSqrtPair Y₀ Z₀ k).2) := by
  intro Φ
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [newtonSchulzSqrtPair_succ, ih, newtonSchulzSqrtStep_unitary_conj]
    rfl

private lemma newtonSchulzSqrtStep_diagonal (y z : n → ℝ) :
    newtonSchulzSqrtStep
        (diagonal (fun i ↦ (y i : 𝕜))) (diagonal (fun i ↦ (z i : 𝕜))) =
      (diagonal (fun i ↦ ((scalarNewtonSchulzStep (y i) (z i)).1 : 𝕜)),
        diagonal (fun i ↦ ((scalarNewtonSchulzStep (y i) (z i)).2 : 𝕜))) := by
  have h3 : (3 • (1 : Matrix n n 𝕜)) = diagonal (fun _ : n ↦ (3 : 𝕜)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [newtonSchulzSqrtStep_def, h3, diagonal_mul_diagonal, diagonal_sub,
    diagonal_mul_diagonal, diagonal_mul_diagonal, smul_diagonal_eq, smul_diagonal_eq]
  congr 1 <;> congr 1 <;> funext i <;>
    simp only [scalarNewtonSchulzStep, RCLike.ofReal_mul, RCLike.ofReal_sub, RCLike.ofReal_div,
      RCLike.ofReal_one, RCLike.ofReal_ofNat] <;> ring

private lemma newtonSchulzSqrtPair_diagonal (y₀ z₀ : n → ℝ) (k : ℕ) :
    newtonSchulzSqrtPair
        (diagonal (fun i ↦ (y₀ i : 𝕜))) (diagonal (fun i ↦ (z₀ i : 𝕜))) k =
      (diagonal (fun i ↦ ((scalarNewtonSchulzPair (y₀ i) (z₀ i) k).1 : 𝕜)),
        diagonal (fun i ↦ ((scalarNewtonSchulzPair (y₀ i) (z₀ i) k).2 : 𝕜))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [newtonSchulzSqrtPair_succ, ih, newtonSchulzSqrtStep_diagonal]
    rfl

/-- Diagonal evaluation of `Matrix.newtonSchulzSqrtApprox` on real diagonals. -/
theorem newtonSchulzSqrtApprox_diagonal (d : n → ℝ) (k : ℕ) :
    let normD := Real.sqrt (∑ i : n, d i ^ 2)
    newtonSchulzSqrtApprox (diagonal (fun i ↦ (d i : 𝕜))) k =
      diagonal (fun i ↦
        ((Real.sqrt normD * (scalarNewtonSchulzPair (normD⁻¹ * d i) 1 k).1 : ℝ) : 𝕜)) := by
  intro normD
  have hnorm : (diagonal (fun i ↦ (d i : 𝕜))).entryFrobeniusNorm = normD := by
    rw [entryFrobeniusNorm_diagonal]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.norm_ofReal, sq_abs]
  rw [newtonSchulzSqrtApprox_def, newtonSchulzSqrtY, hnorm, ← diagonal_one, smul_diagonal_eq]
  have hsmul : (fun i : n ↦ ((normD⁻¹ : 𝕜)) * (d i : 𝕜)) =
      fun i ↦ ((normD⁻¹ * d i : ℝ) : 𝕜) := by
    funext i
    rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
  have hone : diagonal (fun _ : n ↦ (1 : 𝕜)) = diagonal (fun _ : n ↦ ((1 : ℝ) : 𝕜)) := by
    simp
  rw [hsmul, hone, newtonSchulzSqrtPair_diagonal, smul_diagonal_eq]
  congr 1
  funext i
  rw [RCLike.ofReal_mul]

/-- Spectral diagonalization of `Matrix.newtonSchulzSqrtApprox A k` for any positive-semidefinite
matrix `A : Matrix n n 𝕜`. -/
theorem PosSemidef.newtonSchulzSqrtApprox_eq_conj {A : Matrix n n 𝕜} (hA : A.PosSemidef) (k : ℕ) :
    let hH := hA.isHermitian
    let d := hH.eigenvalues
    newtonSchulzSqrtApprox A k =
      Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hH.eigenvectorUnitary
        (diagonal (fun i ↦
          ((Real.sqrt A.entryFrobeniusNorm *
            (scalarNewtonSchulzPair (A.entryFrobeniusNorm⁻¹ * d i) 1 k).1 : ℝ) : 𝕜))) := by
  intro hH d
  let U := hH.eigenvectorUnitary
  let Φ := Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U
  have hA_eq : A = Φ (diagonal (fun i ↦ (d i : 𝕜))) := by
    conv_lhs => rw [hH.spectral_theorem]
    rfl
  have hY : newtonSchulzSqrtY A k = Φ (diagonal fun i ↦
      ((scalarNewtonSchulzPair (A.entryFrobeniusNorm⁻¹ * d i) 1 k).1 : 𝕜)) := by
    rw [newtonSchulzSqrtY]
    have hY₀ : (((A.entryFrobeniusNorm)⁻¹ : 𝕜) • A) =
        Φ (diagonal (fun i ↦ ((A.entryFrobeniusNorm⁻¹ * d i : ℝ) : 𝕜))) := by
      nth_rw 2 [hA_eq]
      rw [← map_smul Φ, smul_diagonal_eq]
      congr 2
      funext i
      rw [← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
    have hone : (1 : Matrix n n 𝕜) = Φ (diagonal (fun _ : n ↦ ((1 : ℝ) : 𝕜))) := by
      have hdiag1 : diagonal (fun _ : n ↦ ((1 : ℝ) : 𝕜)) = 1 := by
        ext i j
        simp [diagonal_apply, Matrix.one_apply]
      rw [hdiag1, map_one]
    rw [hY₀, hone, newtonSchulzSqrtPair_unitary_conj, newtonSchulzSqrtPair_diagonal]
  rw [newtonSchulzSqrtApprox_def, hY, ← map_smul Φ, smul_diagonal_eq]
  congr 2
  funext i
  rw [RCLike.ofReal_mul]

end SpectralReduction

/-! ### Scalar Newton–Schulz contraction lemmas -/

section ScalarAnalysis

private lemma scalarNewtonSchulzPair_zero_left (k : ℕ) :
    (scalarNewtonSchulzPair 0 1 k).1 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scalarNewtonSchulzPair, scalarNewtonSchulzStep, ih]

private lemma scalarNewtonSchulzPair_ratio (μ : ℝ) (k : ℕ) :
    (scalarNewtonSchulzPair μ 1 k).1 = μ * (scalarNewtonSchulzPair μ 1 k).2 := by
  induction k with
  | zero => simp [scalarNewtonSchulzPair]
  | succ k ih =>
    simp only [scalarNewtonSchulzPair, scalarNewtonSchulzStep]
    rw [ih]
    ring

private lemma one_sub_prod_step (y z : ℝ) :
    1 - (scalarNewtonSchulzStep y z).1 * (scalarNewtonSchulzStep y z).2 =
      (1 / 4) * (1 - y * z) ^ 2 * (4 - y * z) := by
  simp only [scalarNewtonSchulzStep]
  ring

private lemma pow_succ_sub_le (p : ℕ) :
    ∀ s x : ℝ, 0 ≤ x → x ≤ s → s ^ (p + 1) - x ^ (p + 1) ≤ ((p + 1 : ℕ) : ℝ) * s ^ p * (s - x) := by
  induction p with
  | zero =>
    intro s x _ _
    simp
  | succ p ih =>
    intro s x hx hxs
    have ih' := ih s x hx hxs
    have hs : 0 ≤ s := hx.trans hxs
    have hdecomp : s ^ (p + 2) - x ^ (p + 2) =
        s * (s ^ (p + 1) - x ^ (p + 1)) + x ^ (p + 1) * (s - x) := by ring
    have hxpow : x ^ (p + 1) ≤ s ^ (p + 1) := pow_le_pow_left₀ hx hxs (p + 1)
    have hsub : 0 ≤ s - x := sub_nonneg.mpr hxs
    calc
      s ^ (p + 2) - x ^ (p + 2)
          = s * (s ^ (p + 1) - x ^ (p + 1)) + x ^ (p + 1) * (s - x) := hdecomp
      _ ≤ s * (((p + 1 : ℕ) : ℝ) * s ^ p * (s - x)) + s ^ (p + 1) * (s - x) :=
            add_le_add (mul_le_mul_of_nonneg_left ih' hs) (mul_le_mul_of_nonneg_right hxpow hsub)
      _ = ((p + 2 : ℕ) : ℝ) * s ^ (p + 1) * (s - x) := by
            push_cast
            ring

private lemma scalarNewtonSchulzPair_bounds {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (k : ℕ) :
    let y := (scalarNewtonSchulzPair μ 1 k).1
    let z := (scalarNewtonSchulzPair μ 1 k).2
    0 < y ∧ 0 < y * z ∧ y * z ≤ 1 ∧ 1 - y * z ≤ (1 - μ) ^ (2 ^ k) := by
  induction k with
  | zero =>
    simp only [scalarNewtonSchulzPair, mul_one, pow_zero, pow_one, le_refl, and_true]
    exact ⟨hμ0, hμ0, hμ1⟩
  | succ k ih =>
    rcases ih with ⟨hy_pos, hp_pos, hp_le, hres_le⟩
    set y := (scalarNewtonSchulzPair μ 1 k).1
    set z := (scalarNewtonSchulzPair μ 1 k).2
    set p := y * z
    have h3p : 0 < 3 - p := by linarith
    have h3zy : 0 < 3 - z * y := by linarith
    have h4 : (0 : ℝ) < 4 := by norm_num
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hquarter : (0 : ℝ) < 1 / 4 := by norm_num
    have hy' : 0 < (scalarNewtonSchulzPair μ 1 (k + 1)).1 := by
      simp only [scalarNewtonSchulzPair, scalarNewtonSchulzStep]
      positivity
    have hp'_pos :
        0 < (scalarNewtonSchulzPair μ 1 (k + 1)).1 * (scalarNewtonSchulzPair μ 1 (k + 1)).2 := by
      simp only [scalarNewtonSchulzPair, scalarNewtonSchulzStep]
      have hfactor :
          ((1 / 2) * y * (3 - z * y)) * ((1 / 2) * (3 - z * y) * z) =
            (1 / 4) * p * (3 - p) ^ 2 := by
        dsimp [p]
        ring
      rw [hfactor]
      positivity
    have h1sub :
        1 - (scalarNewtonSchulzPair μ 1 (k + 1)).1 * (scalarNewtonSchulzPair μ 1 (k + 1)).2 =
          (1 / 4) * (1 - p) ^ 2 * (4 - p) :=
      one_sub_prod_step y z
    have hp'_le :
        (scalarNewtonSchulzPair μ 1 (k + 1)).1 * (scalarNewtonSchulzPair μ 1 (k + 1)).2 ≤ 1 := by
      rw [← sub_nonneg, h1sub]
      have h4p : 0 ≤ 4 - p := by linarith
      positivity
    have hres'_le :
        1 - (scalarNewtonSchulzPair μ 1 (k + 1)).1 * (scalarNewtonSchulzPair μ 1 (k + 1)).2 ≤
          (1 - μ) ^ (2 ^ (k + 1)) := by
      rw [h1sub]
      have h4p_le : (1 / 4 : ℝ) * (4 - p) ≤ 1 := by linarith
      have hsq_nn : 0 ≤ (1 - p) ^ 2 := sq_nonneg _
      have hres_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp_le
      calc
        (1 / 4) * (1 - p) ^ 2 * (4 - p)
            = (1 - p) ^ 2 * ((1 / 4) * (4 - p)) := by ring
        _ ≤ (1 - p) ^ 2 * 1 := mul_le_mul_of_nonneg_left h4p_le hsq_nn
        _ = (1 - p) ^ 2 := mul_one _
        _ ≤ ((1 - μ) ^ (2 ^ k)) ^ 2 := pow_le_pow_left₀ hres_nn hres_le 2
        _ = (1 - μ) ^ (2 ^ (k + 1)) := by rw [← pow_mul, ← pow_succ]
    exact ⟨hy', hp'_pos, hp'_le, hres'_le⟩

private lemma scalarNewtonSchulzPair_coord_error {d M : ℝ} (hd : 0 ≤ d) (hM : 0 ≤ M)
    (hdM : d ≤ M) (k : ℕ) :
    0 ≤ Real.sqrt d - Real.sqrt M * (scalarNewtonSchulzPair (M⁻¹ * d) 1 k).1 ∧
      Real.sqrt d - Real.sqrt M * (scalarNewtonSchulzPair (M⁻¹ * d) 1 k).1 ≤
        Real.sqrt d * (1 - M⁻¹ * d) ^ (2 ^ k) := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp [scalarNewtonSchulzPair_zero_left]
  · have hM_pos : 0 < M := hd_pos.trans_le hdM
    set μ := M⁻¹ * d
    have hμ0 : 0 < μ := mul_pos (inv_pos.mpr hM_pos) hd_pos
    have hμ1 : μ ≤ 1 := by
      rw [inv_mul_le_iff₀ hM_pos, mul_one]
      exact hdM
    obtain ⟨hy_pos, hp_pos, hp_le, hres_le⟩ := scalarNewtonSchulzPair_bounds hμ0 hμ1 k
    set y := (scalarNewtonSchulzPair μ 1 k).1
    set z := (scalarNewtonSchulzPair μ 1 k).2
    set p := y * z
    have hy_sq : y ^ 2 = μ * p := by
      have hyz : y = μ * z := scalarNewtonSchulzPair_ratio μ k
      dsimp [p]
      rw [hyz]
      ring
    have hy_eq : y = Real.sqrt μ * Real.sqrt p := by
      rw [← Real.sqrt_mul hμ0.le, ← hy_sq, Real.sqrt_sq hy_pos.le]
    have hsqrt_p_le_one : Real.sqrt p ≤ 1 := by
      rw [Real.sqrt_le_iff]
      exact ⟨zero_le_one, by simpa only [one_pow] using hp_le⟩
    have hp_le_sqrt_p : p ≤ Real.sqrt p := by
      have h := mul_le_mul_of_nonneg_left hsqrt_p_le_one (Real.sqrt_nonneg p)
      rwa [Real.mul_self_sqrt hp_pos.le, mul_one] at h
    have hscaled : Real.sqrt M * Real.sqrt μ = Real.sqrt d := by
      rw [← Real.sqrt_mul hM, mul_inv_cancel_left₀ hM_pos.ne']
    have hdiff_eq :
        Real.sqrt d - Real.sqrt M * y = Real.sqrt d * (1 - Real.sqrt p) := by
      rw [hy_eq, ← mul_assoc, hscaled]
      ring
    rw [hdiff_eq]
    refine ⟨mul_nonneg (Real.sqrt_nonneg d) (sub_nonneg.mpr hsqrt_p_le_one), ?_⟩
    exact mul_le_mul_of_nonneg_left (le_trans (sub_le_sub_left hp_le_sqrt_p 1) hres_le)
      (Real.sqrt_nonneg d)

private lemma pow_two_pow_le_const_mul_half_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ C > 0, ∀ k : ℕ, q ^ (2 ^ k) ≤ C * (1 / 2 : ℝ) ^ k := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · refine ⟨1, zero_lt_one, fun k ↦ ?_⟩
    rw [zero_pow (pow_ne_zero k two_ne_zero), one_mul]
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    positivity
  · set δ := (1 - q) / q
    have hδ : 0 < δ := div_pos (sub_pos.mpr hq1) hq_pos
    have h1δ : 1 + δ = q⁻¹ := by
      dsimp [δ]
      field_simp
      ring
    refine ⟨δ⁻¹, inv_pos.mpr hδ, fun k ↦ ?_⟩
    have h2k_pos : (0 : ℝ) < (2 ^ k : ℕ) := Nat.cast_pos.mpr (pow_pos two_pos k)
    have hδ2 : (-2 : ℝ) ≤ δ := by linarith
    have hbern : (2 ^ k : ℕ) * δ ≤ (1 + δ) ^ (2 ^ k) := by
      linarith [one_add_mul_le_pow hδ2 (2 ^ k)]
    have hpow_pos : (0 : ℝ) < (2 ^ k : ℕ) * δ := mul_pos h2k_pos hδ
    have hinv : ((1 + δ) ^ (2 ^ k))⁻¹ ≤ ((2 ^ k : ℕ) * δ)⁻¹ :=
      inv_anti₀ hpow_pos hbern
    have hq_eq : q ^ (2 ^ k) = ((1 + δ) ^ (2 ^ k))⁻¹ := by
      rw [h1δ, inv_pow, inv_inv]
    rw [hq_eq]
    refine hinv.trans_eq ?_
    rw [mul_comm ((2 ^ k : ℕ) : ℝ), mul_inv, Nat.cast_pow, Nat.cast_ofNat, ← inv_pow, one_div]

end ScalarAnalysis

/-! ### Quadratic convergence and doubly-exponential bounds for PSD matrices -/

section Convergence

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- Spectral diagonalization of `CFC.sqrt A` for a positive-semidefinite matrix `A`. -/
theorem PosSemidef.sqrt_eq_conj_diagonal {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    CFC.sqrt A = Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hA.isHermitian.eigenvectorUnitary
      (diagonal (fun i ↦ ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : 𝕜))) := by
  rw [CFC.sqrt_eq_real_sqrt A, cfcₙ_eq_cfc, hA.isHermitian.cfc_eq]
  rfl

private lemma sub_diagonal_newtonSchulz_sqrt {A : Matrix n n 𝕜} (hA : A.PosSemidef) (k : ℕ) :
    (diagonal (fun i : n ↦
      ((Real.sqrt A.entryFrobeniusNorm *
        (scalarNewtonSchulzPair (A.entryFrobeniusNorm⁻¹ *
          hA.isHermitian.eigenvalues i) 1 k).1 : ℝ) : 𝕜)) -
      diagonal (fun i : n ↦ ((Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : 𝕜))) =
    diagonal (fun i : n ↦
      ((Real.sqrt A.entryFrobeniusNorm *
        (scalarNewtonSchulzPair (A.entryFrobeniusNorm⁻¹ * hA.isHermitian.eigenvalues i) 1 k).1 -
        Real.sqrt (hA.isHermitian.eigenvalues i) : ℝ) : 𝕜)) := by
  rw [diagonal_sub]
  congr 1
  funext i
  rw [← RCLike.ofReal_sub]

private lemma l2_opNorm_sub_newtonSchulzSqrtApprox_eq_pi_norm
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (k : ℕ) :
    open scoped Matrix.Norms.L2Operator in
    ‖newtonSchulzSqrtApprox A k - CFC.sqrt A‖ =
      ‖fun i : n ↦ Real.sqrt A.entryFrobeniusNorm *
        (scalarNewtonSchulzPair (A.entryFrobeniusNorm⁻¹ * hA.isHermitian.eigenvalues i) 1 k).1 -
        Real.sqrt (hA.isHermitian.eigenvalues i)‖ := by
  open scoped Matrix.Norms.L2Operator in
  let Φ := Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hA.isHermitian.eigenvectorUnitary
  rw [hA.newtonSchulzSqrtApprox_eq_conj k, PosSemidef.sqrt_eq_conj_diagonal hA, ← map_sub Φ,
    sub_diagonal_newtonSchulz_sqrt hA k, l2_opNorm_conjStarAlgAut, l2_opNorm_diagonal]
  simp only [Pi.norm_def]
  congr 2
  funext i
  apply NNReal.eq
  simp only [coe_nnNorm, RCLike.norm_ofReal, Real.norm_eq_abs]

private lemma entryFrobeniusNorm_sub_newtonSchulzSqrtApprox_eq_sqrt
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (k : ℕ) :
    (newtonSchulzSqrtApprox A k - CFC.sqrt A).entryFrobeniusNorm =
      Real.sqrt (∑ i : n, (Real.sqrt A.entryFrobeniusNorm *
        (scalarNewtonSchulzPair (A.entryFrobeniusNorm⁻¹ * hA.isHermitian.eigenvalues i) 1 k).1 -
        Real.sqrt (hA.isHermitian.eigenvalues i)) ^ 2) := by
  let Φ := Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hA.isHermitian.eigenvectorUnitary
  rw [hA.newtonSchulzSqrtApprox_eq_conj k, PosSemidef.sqrt_eq_conj_diagonal hA, ← map_sub Φ,
    sub_diagonal_newtonSchulz_sqrt hA k, entryFrobeniusNorm_conjStarAlgAut,
    entryFrobeniusNorm_diagonal]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.norm_ofReal, sq_abs]

private lemma entryFrobeniusNorm_sq_eq_sum_sq_eigenvalues {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    A.entryFrobeniusNorm ^ 2 = ∑ i : n, hA.isHermitian.eigenvalues i ^ 2 := by
  let hH := hA.isHermitian
  let d := hH.eigenvalues
  let U := hH.eigenvectorUnitary
  let Φ := Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) U
  have hA_eq : A = Φ (diagonal (fun i ↦ (d i : 𝕜))) := by
    conv_lhs => rw [hH.spectral_theorem]
    rfl
  conv_lhs => rw [hA_eq]
  rw [entryFrobeniusNorm_conjStarAlgAut, entryFrobeniusNorm_diagonal,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.norm_ofReal, sq_abs]

private lemma exists_contraction_factor_of_posSemidef_ne_zero
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hAne : A ≠ 0) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ i : n,
      ∀ k : ℕ,
        0 ≤ Real.sqrt (hA.isHermitian.eigenvalues i) - Real.sqrt A.entryFrobeniusNorm *
          (scalarNewtonSchulzPair (A.entryFrobeniusNorm⁻¹ * hA.isHermitian.eigenvalues i) 1 k).1 ∧
        Real.sqrt (hA.isHermitian.eigenvalues i) - Real.sqrt A.entryFrobeniusNorm *
          (scalarNewtonSchulzPair (A.entryFrobeniusNorm⁻¹ * hA.isHermitian.eigenvalues i) 1 k).1 ≤
          Real.sqrt (hA.isHermitian.eigenvalues i) * q ^ (2 ^ k) := by
  let hH := hA.isHermitian
  let d := hH.eigenvalues
  have hnorm_pos : 0 < A.entryFrobeniusNorm := entryFrobeniusNorm_pos_of_ne_zero hAne
  have hnorm_sq : A.entryFrobeniusNorm ^ 2 = ∑ i : n, d i ^ 2 :=
    entryFrobeniusNorm_sq_eq_sum_sq_eigenvalues hA
  have hd_le_norm (i : n) : d i ≤ A.entryFrobeniusNorm := by
    have hsq : d i ^ 2 ≤ A.entryFrobeniusNorm ^ 2 := by
      rw [hnorm_sq]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (d j)) (Finset.mem_univ i)
    exact (sq_le_sq₀ (hA.eigenvalues_nonneg i) hnorm_pos.le).mp hsq
  have hex_pos : ∃ i : n, 0 < d i := by
    by_contra hnone
    push Not at hnone
    have hsum0 : ∑ i : n, d i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have h0 : d i = 0 := le_antisymm (hnone i) (hA.eigenvalues_nonneg i)
        simp [h0]
    rw [hsum0] at hnorm_sq
    nlinarith
  let spos : Finset n := Finset.univ.filter (fun i ↦ 0 < d i)
  have hspos_ne : spos.Nonempty := by
    obtain ⟨i, hi⟩ := hex_pos
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let μmin : ℝ := spos.inf' hspos_ne (fun i ↦ A.entryFrobeniusNorm⁻¹ * d i)
  have hμmin_pos : 0 < μmin := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact mul_pos (inv_pos.mpr hnorm_pos) (Finset.mem_filter.mp hi).2
  have hμmin_le_one : μmin ≤ 1 := by
    obtain ⟨i₀, hi₀⟩ := hspos_ne
    have h1 : A.entryFrobeniusNorm⁻¹ * d i₀ ≤ 1 := by
      rw [inv_mul_le_iff₀ hnorm_pos, mul_one]
      exact hd_le_norm i₀
    exact (Finset.inf'_le (fun i ↦ A.entryFrobeniusNorm⁻¹ * d i) hi₀).trans h1
  refine ⟨1 - μmin, sub_nonneg.mpr hμmin_le_one, sub_lt_self 1 hμmin_pos, fun i k ↦ ?_⟩
  have hcoord := scalarNewtonSchulzPair_coord_error
    (hA.eigenvalues_nonneg i) hnorm_pos.le (hd_le_norm i) k
  refine ⟨hcoord.1, hcoord.2.trans ?_⟩
  rcases eq_or_lt_of_le (hA.eigenvalues_nonneg i) with hdi0 | hdipos
  · simp [← hdi0]
  · have hi_mem : i ∈ spos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdipos⟩
    have hμ_ge : μmin ≤ A.entryFrobeniusNorm⁻¹ * d i :=
      Finset.inf'_le (fun j ↦ A.entryFrobeniusNorm⁻¹ * d j) hi_mem
    have h1μ_nn : 0 ≤ 1 - A.entryFrobeniusNorm⁻¹ * d i := by
      rw [sub_nonneg, inv_mul_le_iff₀ hnorm_pos, mul_one]
      exact hd_le_norm i
    have h1μ_le : 1 - A.entryFrobeniusNorm⁻¹ * d i ≤ 1 - μmin := sub_le_sub_left hμ_ge 1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1μ_nn h1μ_le (2 ^ k)) (Real.sqrt_nonneg _)

open scoped Matrix.Norms.L2Operator in
/-- **Doubly-exponential operator-norm error bound for coupled Newton–Schulz matrix square root.**
For any nonzero positive-semidefinite matrix `A : Matrix n n 𝕜`, there exists `0 ≤ q < 1` such that
`‖newtonSchulzSqrtApprox A k - CFC.sqrt A‖ ≤ ‖CFC.sqrt A‖ * q ^ (2 ^ k)` for all `k : ℕ`. -/
theorem PosSemidef.l2_opNorm_newtonSchulzSqrtApprox_sub_sqrt_le
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hAne : A ≠ 0) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ k : ℕ,
      ‖newtonSchulzSqrtApprox A k - CFC.sqrt A‖ ≤ ‖CFC.sqrt A‖ * q ^ (2 ^ k) := by
  obtain ⟨q, hq0, hq1, hcoord⟩ := exists_contraction_factor_of_posSemidef_ne_zero hA hAne
  refine ⟨q, hq0, hq1, fun k ↦ ?_⟩
  rw [l2_opNorm_sub_newtonSchulzSqrtApprox_eq_pi_norm hA k]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hq0 _))).mpr fun i ↦ ?_
  have hci := hcoord i k
  have habs :
      |Real.sqrt A.entryFrobeniusNorm *
        (scalarNewtonSchulzPair (A.entryFrobeniusNorm⁻¹ * hA.isHermitian.eigenvalues i) 1 k).1 -
        Real.sqrt (hA.isHermitian.eigenvalues i)| =
      Real.sqrt (hA.isHermitian.eigenvalues i) - Real.sqrt A.entryFrobeniusNorm *
        (scalarNewtonSchulzPair (A.entryFrobeniusNorm⁻¹ * hA.isHermitian.eigenvalues i) 1 k).1 := by
    rw [abs_sub_comm, abs_of_nonneg hci.1]
  rw [Real.norm_eq_abs, habs]
  refine hci.2.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _))
  rw [PosSemidef.sqrt_eq_conj_diagonal hA, l2_opNorm_conjStarAlgAut, l2_opNorm_diagonal]
  have hle := norm_le_pi_norm
    (fun j : n ↦ ((Real.sqrt (hA.isHermitian.eigenvalues j) : ℝ) : 𝕜)) i
  simpa only [RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _)] using hle

/-- **Doubly-exponential Frobenius-norm error bound for coupled Newton–Schulz matrix square root.**
For any nonzero positive-semidefinite matrix `A : Matrix n n 𝕜`, there exists `0 ≤ q < 1` such that
`(newtonSchulzSqrtApprox A k - CFC.sqrt A).entryFrobeniusNorm` is bounded by
`(CFC.sqrt A).entryFrobeniusNorm * q ^ (2 ^ k)` for all `k : ℕ`. -/
theorem PosSemidef.entryFrobeniusNorm_newtonSchulzSqrtApprox_sub_sqrt_le
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (hAne : A ≠ 0) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ k : ℕ,
      (newtonSchulzSqrtApprox A k - CFC.sqrt A).entryFrobeniusNorm ≤
        (CFC.sqrt A).entryFrobeniusNorm * q ^ (2 ^ k) := by
  obtain ⟨q, hq0, hq1, hcoord⟩ := exists_contraction_factor_of_posSemidef_ne_zero hA hAne
  refine ⟨q, hq0, hq1, fun k ↦ ?_⟩
  rw [entryFrobeniusNorm_sub_newtonSchulzSqrtApprox_eq_sqrt hA k]
  have hsqrt_frob : (CFC.sqrt A).entryFrobeniusNorm =
      Real.sqrt (∑ i : n, Real.sqrt (hA.isHermitian.eigenvalues i) ^ 2) := by
    rw [PosSemidef.sqrt_eq_conj_diagonal hA, entryFrobeniusNorm_conjStarAlgAut,
      entryFrobeniusNorm_diagonal]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.norm_ofReal, sq_abs]
  rw [hsqrt_frob, ← Real.sqrt_sq (pow_nonneg hq0 (2 ^ k)),
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hci := hcoord i k
  have habs :
      (Real.sqrt A.entryFrobeniusNorm *
        (scalarNewtonSchulzPair (A.entryFrobeniusNorm⁻¹ * hA.isHermitian.eigenvalues i) 1 k).1 -
        Real.sqrt (hA.isHermitian.eigenvalues i)) ^ 2 =
      (Real.sqrt (hA.isHermitian.eigenvalues i) - Real.sqrt A.entryFrobeniusNorm *
        (scalarNewtonSchulzPair
          (A.entryFrobeniusNorm⁻¹ * hA.isHermitian.eigenvalues i) 1 k).1) ^ 2 := by
    ring
  rw [habs, ← mul_pow]
  exact pow_le_pow_left₀ hci.1 hci.2 2

/-- **Convergence of coupled Newton–Schulz matrix square root in Frobenius norm.**
For any positive-semidefinite matrix `A : Matrix n n 𝕜`,
`(newtonSchulzSqrtApprox A k - CFC.sqrt A).entryFrobeniusNorm → 0` as `k → ∞`. -/
theorem PosSemidef.tendsto_newtonSchulzSqrtApprox_entryFrobenius
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    Tendsto (fun k : ℕ ↦ (newtonSchulzSqrtApprox A k - CFC.sqrt A).entryFrobeniusNorm)
      atTop (𝓝 0) := by
  rcases eq_or_ne A 0 with hA0 | hAne
  · rw [hA0]
    simp
  · obtain ⟨q, hq0, hq1, hbound⟩ := hA.entryFrobeniusNorm_newtonSchulzSqrtApprox_sub_sqrt_le hAne
    refine squeeze_zero (fun _ ↦ entryFrobeniusNorm_nonneg _) hbound ?_
    have hpow : Tendsto (fun k : ℕ ↦ q ^ (2 ^ k)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simpa only [mul_zero] using hpow.const_mul (CFC.sqrt A).entryFrobeniusNorm

open scoped Matrix.Norms.L2Operator in
/-- **Quadratic convergence of coupled Newton–Schulz matrix square root.**
For any positive-semidefinite matrix `A : Matrix n n 𝕜`,
`newtonSchulzSqrtApprox A k → CFC.sqrt A` as `k → ∞`. -/
theorem PosSemidef.tendsto_newtonSchulzSqrtApprox
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    Tendsto (newtonSchulzSqrtApprox A) atTop (𝓝 (CFC.sqrt A)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rcases eq_or_ne A 0 with hA0 | hAne
  · rw [hA0]
    simp
  · obtain ⟨q, hq0, hq1, hbound⟩ := hA.l2_opNorm_newtonSchulzSqrtApprox_sub_sqrt_le hAne
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    have hpow : Tendsto (fun k : ℕ ↦ q ^ (2 ^ k)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    simpa only [mul_zero] using hpow.const_mul ‖CFC.sqrt A‖

open scoped Matrix.Norms.L2Operator in
/-- **Exponential `2 ^ (-k)` operator-norm bound for coupled Newton–Schulz matrix square root.**
For any positive-semidefinite matrix `A : Matrix n n 𝕜`, there exists `C > 0` such that
`‖newtonSchulzSqrtApprox A k - CFC.sqrt A‖ ≤ C * (1 / 2 : ℝ) ^ k` for all `k : ℕ`. -/
theorem PosSemidef.exists_l2_opNorm_newtonSchulzSqrtApprox_sub_le
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    ∃ C > 0, ∀ k : ℕ, ‖newtonSchulzSqrtApprox A k - CFC.sqrt A‖ ≤ C * (1 / 2 : ℝ) ^ k := by
  rcases eq_or_ne A 0 with hA0 | hAne
  · refine ⟨1, zero_lt_one, fun k ↦ ?_⟩
    rw [hA0, newtonSchulzSqrtApprox_zero, CFC.sqrt_zero, sub_self, norm_zero, one_mul]
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    positivity
  · obtain ⟨q, hq0, hq1, hqbound⟩ := hA.l2_opNorm_newtonSchulzSqrtApprox_sub_sqrt_le hAne
    obtain ⟨C₀, hC₀, hpow_le⟩ := pow_two_pow_le_const_mul_half_pow hq0 hq1
    have hsqrt_pos : 0 < ‖CFC.sqrt A‖ := by
      rw [norm_pos_iff]
      intro h0
      have hA0 : A = 0 := by
        rw [← CFC.sqrt_mul_sqrt_self A, h0, Matrix.zero_mul]
      exact hAne hA0
    refine ⟨‖CFC.sqrt A‖ * C₀, mul_pos hsqrt_pos hC₀, fun k ↦ ?_⟩
    calc
      ‖newtonSchulzSqrtApprox A k - CFC.sqrt A‖
          ≤ ‖CFC.sqrt A‖ * q ^ (2 ^ k) := hqbound k
      _ ≤ ‖CFC.sqrt A‖ * (C₀ * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left (hpow_le k) (norm_nonneg _)
      _ = (‖CFC.sqrt A‖ * C₀) * (1 / 2 : ℝ) ^ k := by ring

open scoped Matrix.Norms.L2Operator in
/-- **Exponential `2 ^ (-k)` operator-norm bound for matrix powers of coupled Newton–Schulz
approximants.** For any positive-semidefinite matrix `A : Matrix n n 𝕜` and `p : ℕ`, there exists
`C > 0` such that `‖newtonSchulzSqrtApprox A k ^ p - (CFC.sqrt A) ^ p‖ ≤ C * (1 / 2 : ℝ) ^ k`
for all `k : ℕ`. -/
theorem PosSemidef.exists_l2_opNorm_newtonSchulzSqrtApprox_pow_sub_le
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) (p : ℕ) :
    ∃ C > 0, ∀ k : ℕ,
      ‖newtonSchulzSqrtApprox A k ^ p - (CFC.sqrt A) ^ p‖ ≤ C * (1 / 2 : ℝ) ^ k := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  rcases eq_or_ne A 0 with hA0 | hAne
  · refine ⟨1, zero_lt_one, fun k ↦ ?_⟩
    rw [hA0]
    rcases p with _ | p
    · simp only [pow_zero, sub_self, norm_zero, one_mul]
      positivity
    · rw [newtonSchulzSqrtApprox_zero, CFC.sqrt_zero, zero_pow (Nat.succ_ne_zero p), sub_self,
        norm_zero, one_mul]
      positivity
  · rcases p with _ | p
    · refine ⟨1, zero_lt_one, fun k ↦ ?_⟩
      simp only [pow_zero, sub_self, norm_zero, one_mul]
      positivity
    · obtain ⟨q, hq0, hq1, hcoord⟩ := exists_contraction_factor_of_posSemidef_ne_zero hA hAne
      obtain ⟨C₀, hC₀, hpow_le⟩ := pow_two_pow_le_const_mul_half_pow hq0 hq1
      let Φ := Unitary.conjStarAlgAut 𝕜 (Matrix n n 𝕜) hA.isHermitian.eigenvectorUnitary
      have hdiff_eq (k : ℕ) :
          newtonSchulzSqrtApprox A k ^ (p + 1) - (CFC.sqrt A) ^ (p + 1) =
            Φ (diagonal (fun i ↦
              (((Real.sqrt A.entryFrobeniusNorm *
                (scalarNewtonSchulzPair (A.entryFrobeniusNorm⁻¹ *
                  hA.isHermitian.eigenvalues i) 1 k).1) ^ (p + 1) -
                Real.sqrt (hA.isHermitian.eigenvalues i) ^ (p + 1) : ℝ) : 𝕜))) := by
        rw [hA.newtonSchulzSqrtApprox_eq_conj k, PosSemidef.sqrt_eq_conj_diagonal hA, ← map_pow Φ,
          ← map_pow Φ, ← map_sub Φ, diagonal_pow, diagonal_pow, diagonal_sub]
        congr 2
        funext i
        simp only [Pi.pow_apply, ← RCLike.ofReal_pow, ← RCLike.ofReal_sub]
      have hsqrt_pow_pos : 0 < ‖(CFC.sqrt A) ^ (p + 1)‖ := by
        rw [norm_pos_iff]
        intro h0
        have hsqrt0 : CFC.sqrt A = 0 := by
          have hpow0 : ((CFC.sqrt A) ^ (p + 1)) =
              Φ (diagonal (fun i ↦
                ((Real.sqrt (hA.isHermitian.eigenvalues i) ^ (p + 1) : ℝ) : 𝕜))) := by
            rw [PosSemidef.sqrt_eq_conj_diagonal hA, ← map_pow Φ, diagonal_pow]
            congr 2
            funext i
            simp only [Pi.pow_apply, ← RCLike.ofReal_pow]
          rw [hpow0] at h0
          have hdiag0 : diagonal (fun i : n ↦
              ((Real.sqrt (hA.isHermitian.eigenvalues i) ^ (p + 1) : ℝ) : 𝕜)) = 0 := by
            have hsym := congrArg Φ.symm h0
            change Φ.symm (Φ _) = Φ.symm 0 at hsym
            rwa [StarAlgEquiv.symm_apply_apply, map_zero] at hsym
          rw [PosSemidef.sqrt_eq_conj_diagonal hA]
          convert map_zero Φ
          ext i j
          by_cases hij : i = j
          · subst hij
            have hi0 := congrFun (congrFun hdiag0 i) i
            simp only [diagonal_apply_eq, Matrix.zero_apply, RCLike.ofReal_eq_zero,
              pow_eq_zero_iff (Nat.succ_ne_zero p)] at hi0
            simp only [diagonal_apply_eq, Matrix.zero_apply, hi0, RCLike.ofReal_zero]
          · simp [diagonal_apply_ne _ hij]
        have hA0 : A = 0 := by
          rw [← CFC.sqrt_mul_sqrt_self A, hsqrt0, Matrix.zero_mul]
        exact hAne hA0
      refine ⟨((p + 1 : ℕ) : ℝ) * ‖(CFC.sqrt A) ^ (p + 1)‖ * C₀, by positivity, fun k ↦ ?_⟩
      rw [hdiff_eq k, l2_opNorm_conjStarAlgAut, l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      set x := Real.sqrt A.entryFrobeniusNorm *
        (scalarNewtonSchulzPair (A.entryFrobeniusNorm⁻¹ * hA.isHermitian.eigenvalues i) 1 k).1
      set s := Real.sqrt (hA.isHermitian.eigenvalues i)
      have hci := hcoord i k
      have hx_nn : 0 ≤ x := by
        dsimp [x]
        rcases eq_or_lt_of_le (hA.eigenvalues_nonneg i) with hdi0 | hdipos
        · rw [← hdi0, mul_zero, scalarNewtonSchulzPair_zero_left, mul_zero]
        · have hnorm_pos : 0 < A.entryFrobeniusNorm := entryFrobeniusNorm_pos_of_ne_zero hAne
          have hμ0 : 0 < A.entryFrobeniusNorm⁻¹ * hA.isHermitian.eigenvalues i :=
            mul_pos (inv_pos.mpr hnorm_pos) hdipos
          have hμ1 : A.entryFrobeniusNorm⁻¹ * hA.isHermitian.eigenvalues i ≤ 1 := by
            rw [inv_mul_le_iff₀ hnorm_pos, mul_one]
            have hnorm_sq : A.entryFrobeniusNorm ^ 2 = ∑ j : n, hA.isHermitian.eigenvalues j ^ 2 :=
              entryFrobeniusNorm_sq_eq_sum_sq_eigenvalues hA
            exact (sq_le_sq₀ (hA.eigenvalues_nonneg i) hnorm_pos.le).mp
              (hnorm_sq ▸ Finset.single_le_sum
                (fun j _ ↦ sq_nonneg (hA.isHermitian.eigenvalues j)) (Finset.mem_univ i))
          exact mul_nonneg (Real.sqrt_nonneg _)
            (scalarNewtonSchulzPair_bounds hμ0 hμ1 k).1.le
      have hxs : x ≤ s := sub_nonneg.mp hci.1
      have hpow_sub : s ^ (p + 1) - x ^ (p + 1) ≤ ((p + 1 : ℕ) : ℝ) * s ^ p * (s - x) :=
        pow_succ_sub_le p s x hx_nn hxs
      have hpow_nn : 0 ≤ s ^ (p + 1) - x ^ (p + 1) :=
        sub_nonneg.mpr (pow_le_pow_left₀ hx_nn hxs (p + 1))
      have hsp_le_norm : s ^ (p + 1) ≤ ‖(CFC.sqrt A) ^ (p + 1)‖ := by
        have hpow0 : ((CFC.sqrt A) ^ (p + 1)) =
            Φ (diagonal (fun j ↦
              ((Real.sqrt (hA.isHermitian.eigenvalues j) ^ (p + 1) : ℝ) : 𝕜))) := by
          rw [PosSemidef.sqrt_eq_conj_diagonal hA, ← map_pow Φ, diagonal_pow]
          congr 2
          funext j
          simp only [Pi.pow_apply, ← RCLike.ofReal_pow]
        rw [hpow0, l2_opNorm_conjStarAlgAut, l2_opNorm_diagonal]
        have hle := norm_le_pi_norm
          (fun j : n ↦ ((Real.sqrt (hA.isHermitian.eigenvalues j) ^ (p + 1) : ℝ) : 𝕜)) i
        simpa only [RCLike.norm_ofReal, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)] using hle
      rw [RCLike.norm_ofReal, abs_sub_comm, abs_of_nonneg hpow_nn]
      calc
        s ^ (p + 1) - x ^ (p + 1)
            ≤ ((p + 1 : ℕ) : ℝ) * s ^ p * (s - x) := hpow_sub
        _ ≤ ((p + 1 : ℕ) : ℝ) * s ^ p * (s * q ^ (2 ^ k)) :=
              mul_le_mul_of_nonneg_left hci.2 (by positivity)
        _ = ((p + 1 : ℕ) : ℝ) * s ^ (p + 1) * q ^ (2 ^ k) := by
              rw [pow_succ s p]
              ring
        _ ≤ ((p + 1 : ℕ) : ℝ) * ‖(CFC.sqrt A) ^ (p + 1)‖ * q ^ (2 ^ k) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsp_le_norm (Nat.cast_nonneg _)) (pow_nonneg hq0 _)
        _ ≤ ((p + 1 : ℕ) : ℝ) * ‖(CFC.sqrt A) ^ (p + 1)‖ * (C₀ * (1 / 2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left (hpow_le k) (by positivity)
        _ = (((p + 1 : ℕ) : ℝ) * ‖(CFC.sqrt A) ^ (p + 1)‖ * C₀) * (1 / 2 : ℝ) ^ k := by ring

/-- **Exponential `2 ^ (-k)` coordinatewise spectral error bound for coupled Newton–Schulz.**
For any positive-semidefinite matrix `A : Matrix n n 𝕜`, there exists `C > 0` such that for every
eigenindex `i : n` and step `k : ℕ`, the scalar Newton–Schulz spectral approximant
`x = √(A.entryFrobeniusNorm) * (scalarNewtonSchulzPair (A.entryFrobeniusNorm⁻¹ * d i) 1 k).1`
satisfies `0 ≤ x`, `x ≤ √(d i)`, and `√(d i) - x ≤ √(d i) * (C * (1 / 2) ^ k)`. -/
theorem PosSemidef.exists_spectral_newtonSchulzSqrtApprox_sub_le
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    ∃ C > 0, ∀ (i : n) (k : ℕ),
      let d := hA.isHermitian.eigenvalues
      let x := Real.sqrt A.entryFrobeniusNorm *
        (scalarNewtonSchulzPair (A.entryFrobeniusNorm⁻¹ * d i) 1 k).1
      0 ≤ x ∧ x ≤ Real.sqrt (d i) ∧
        Real.sqrt (d i) - x ≤ Real.sqrt (d i) * (C * (1 / 2 : ℝ) ^ k) := by
  rcases eq_or_ne A 0 with rfl | hAne
  · refine ⟨1, zero_lt_one, fun i k ↦ ?_⟩
    have hd0 : hA.isHermitian.eigenvalues i = 0 :=
      congrFun (hA.isHermitian.eigenvalues_eq_zero_iff.mpr rfl) i
    simp [hd0, scalarNewtonSchulzPair_zero_left]
  · obtain ⟨q, hq0, hq1, hcoord⟩ := exists_contraction_factor_of_posSemidef_ne_zero hA hAne
    obtain ⟨C₀, hC₀, hpow_le⟩ := pow_two_pow_le_const_mul_half_pow hq0 hq1
    refine ⟨C₀, hC₀, fun i k ↦ ?_⟩
    dsimp only
    set d := hA.isHermitian.eigenvalues
    set x := Real.sqrt A.entryFrobeniusNorm *
      (scalarNewtonSchulzPair (A.entryFrobeniusNorm⁻¹ * d i) 1 k).1
    have hci := hcoord i k
    have hx_nn : 0 ≤ x := by
      dsimp [x, d]
      rcases eq_or_lt_of_le (hA.eigenvalues_nonneg i) with hdi0 | hdipos
      · rw [← hdi0, mul_zero, scalarNewtonSchulzPair_zero_left, mul_zero]
      · have hnorm_pos : 0 < A.entryFrobeniusNorm := entryFrobeniusNorm_pos_of_ne_zero hAne
        have hμ0 : 0 < A.entryFrobeniusNorm⁻¹ * hA.isHermitian.eigenvalues i :=
          mul_pos (inv_pos.mpr hnorm_pos) hdipos
        have hμ1 : A.entryFrobeniusNorm⁻¹ * hA.isHermitian.eigenvalues i ≤ 1 := by
          rw [inv_mul_le_iff₀ hnorm_pos, mul_one]
          have hnorm_sq : A.entryFrobeniusNorm ^ 2 = ∑ j : n, hA.isHermitian.eigenvalues j ^ 2 :=
            entryFrobeniusNorm_sq_eq_sum_sq_eigenvalues hA
          exact (sq_le_sq₀ (hA.eigenvalues_nonneg i) hnorm_pos.le).mp
            (hnorm_sq ▸ Finset.single_le_sum
              (fun j _ ↦ sq_nonneg (hA.isHermitian.eigenvalues j)) (Finset.mem_univ i))
        exact mul_nonneg (Real.sqrt_nonneg _) (scalarNewtonSchulzPair_bounds hμ0 hμ1 k).1.le
    refine ⟨hx_nn, sub_nonneg.mp hci.1, hci.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (hpow_le k) (Real.sqrt_nonneg _)

end Convergence

/-! ### Concrete positive and negative witnesses -/

section Witnesses

private lemma finTwoSPD_posSemidef :
    (Matrix.of ![![(5 : ℝ), 2], ![2, 5]]).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 - x 1)]

open scoped Matrix.Norms.L2Operator in
/-- **Positive non-diagonal `Fin 2 × Fin 2` SPD witness.** For the non-diagonal positive-definite
real matrix `A = Matrix.of ![![5, 2], ![2, 5]]` (with eigenvalues `7` and `3`), `A.PosSemidef`
holds, `A.entryFrobeniusNorm = √58`, and `newtonSchulzSqrtApprox A` converges quadratically to
`CFC.sqrt A` with `∃ C > 0, ∀ k, ‖newtonSchulzSqrtApprox A k - CFC.sqrt A‖ ≤ C * (1 / 2) ^ k`. -/
theorem newtonSchulzSqrtApprox_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 2], ![2, 5]]
    A.PosSemidef ∧
      A.entryFrobeniusNorm = Real.sqrt 58 ∧
      Tendsto (newtonSchulzSqrtApprox A) atTop (𝓝 (CFC.sqrt A)) ∧
      (∃ C > 0, ∀ k : ℕ, ‖newtonSchulzSqrtApprox A k - CFC.sqrt A‖ ≤ C * (1 / 2 : ℝ) ^ k) := by
  intro A
  have hpsd : A.PosSemidef := finTwoSPD_posSemidef
  have hfrob : A.entryFrobeniusNorm = Real.sqrt 58 := by
    rw [entryFrobeniusNorm_def, ← Real.sqrt_eq_rpow]
    congr 1
    simp [A, Fin.sum_univ_two]
    norm_num
  exact ⟨hpsd, hfrob, hpsd.tendsto_newtonSchulzSqrtApprox,
    hpsd.exists_l2_opNorm_newtonSchulzSqrtApprox_sub_le⟩

/-- **Negative `Fin 1 × Fin 1` witness outside the PSD cone.** For `A = (-1 : Matrix (Fin 1)
(Fin 1) ℝ)` (which fails positive semidefiniteness), `A.entryFrobeniusNorm = 1` and
`newtonSchulzSqrtApprox A 0 = -1 ≠ CFC.sqrt A = 0`. -/
theorem newtonSchulzSqrtApprox_neg_one_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := -1
    ¬ A.PosSemidef ∧
      A.entryFrobeniusNorm = 1 ∧
      newtonSchulzSqrtApprox A 0 = -1 ∧
      newtonSchulzSqrtApprox A 0 ≠ CFC.sqrt A := by
  intro A
  have hnpsd : ¬ A.PosSemidef := by
    intro h
    have h0 : 0 ≤ A 0 0 := h.diag_nonneg
    simp [A] at h0
    linarith
  have hfrob : A.entryFrobeniusNorm = 1 := by
    rw [entryFrobeniusNorm_def, ← Real.sqrt_eq_rpow]
    simp [A]
  have happrox0 : newtonSchulzSqrtApprox A 0 = -1 := by
    dsimp only [A]
    rw [newtonSchulzSqrtApprox_def, newtonSchulzSqrtY_zero_step, hfrob]
    norm_num
  have hsqrt0 : CFC.sqrt A = 0 :=
    CFC.sqrt_of_not_nonneg fun hnonneg ↦ hnpsd (Matrix.nonneg_iff_posSemidef.mp hnonneg)
  refine ⟨hnpsd, hfrob, happrox0, ?_⟩
  rw [happrox0, hsqrt0]
  intro hEq
  have h00 := congrFun (congrFun hEq 0) 0
  simp at h00

end Witnesses

end Matrix
