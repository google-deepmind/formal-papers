module

public import PaperLib.Analysis.InnerProductSpace.LandweberRegularization
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Landweber and Tikhonov-Damped Landweber Iteration for Matrices

This module develops finite-dimensional Landweber steepest-descent and Tikhonov-damped Landweber
regularization for real and complex linear systems `T x ≈ g` (`T : Matrix m n 𝕜`, `[RCLike 𝕜]`)
with arbitrary step size `β : ℝ` and Tikhonov damping parameter `ε : ℝ`:

1. **Damped and undamped matrix Landweber operators (`Matrix.landweberDampedStep`,
   `Matrix.landweberDampedIter`, `Matrix.landweberStep`, `Matrix.landweberIter`,
   `Matrix.landweberErrorMatrix`)**: coordinate-level affine updates
   `(1 - β ε) f + β Tᴴ (g - T f)` and `(1 - β ε) I - β Tᴴ T`, fixed-point characterizations via
   normal equations and Tikhonov stationary equations, exact error propagation formulas, and
   algebraic null-space persistence (`ε = 0`) versus exponential damping `(1 - β ε)^k` (`ε > 0`).
2. **Spectral contraction and geometric convergence**: unitary diagonalization of `Tᴴ * T`,
   explicit geometric operator-norm contraction for `0 < ε` and `0 < β < 2 / (‖Tᴴ * T‖ + ε)`
   toward `T.tikhonovMatrix ε *ᵥ g` (which lies in `(ker T)ᗮ` and minimizes
   `T.tikhonovObjective`), and convergence for `ε = 0`, `0 < β`, `β * ‖Tᴴ * T‖ < 2` to
   `T.pinv *ᵥ g + P_{ker T}(f₀)`.
3. **Bridge to Hilbert-space Landweber regularization and concrete witnesses**: exact equality at
   `𝕜 = ℝ`, `β = 1`, `ε = 0` with `ContinuousLinearMap.landweberStep` and
   `ContinuousLinearMap.landweberIter`, alongside rank-deficient `Fin 2` convergence and step-size
   sharpness divergence witnesses.

## Main declarations

- **Operators and fixed points**: `Matrix.landweberDampedStep`, `Matrix.landweberDampedIter`,
  `Matrix.landweberStep`, `Matrix.landweberIter`, `Matrix.landweberErrorMatrix`,
  `Matrix.landweberDampedStep_eq_self_iff`, `Matrix.landweberStep_eq_self_iff`,
  `Matrix.landweberDampedIter_sub_tikhonovMatrix`, `Matrix.landweberIter_sub_pinv`.
- **Null-space persistence vs. Tikhonov suppression**:
  `Matrix.landweberIter_add_of_mulVec_eq_zero`,
  `Matrix.landweberDampedIter_add_of_mulVec_eq_zero`,
  `Matrix.starProjection_ker_toEuclideanLin_landweberIter`,
  `Matrix.starProjection_ker_toEuclideanLin_landweberDampedIter`,
  `Matrix.starProjection_ker_toEuclideanLin_tikhonovMatrix_mulVec`.
- **Spectral contraction and convergence**:
  `Matrix.l2_opNorm_landweberErrorMatrix_le`,
  `Matrix.norm_landweberDampedIter_sub_tikhonovMatrix_le`,
  `Matrix.tendsto_landweberDampedIter`, `Matrix.tendsto_landweberDampedIter_of_lt_div`,
  `Matrix.tendsto_toLp_landweberIter`, `Matrix.tendsto_landweberIter`,
  `Matrix.tendsto_landweberIter_eq_pinv_of_mem_orthogonal`,
  `Matrix.tendsto_landweberIter_of_mulVec_eq`.
- **Hilbert-space bridge and witnesses**:
  `Matrix.toLp_landweberStep_one_eq`, `Matrix.toLp_landweberIter_one_eq`,
  `Matrix.landweber_fin_two_rank_one_witness`, `Matrix.landweber_fin_two_step_sharpness`.

## References

* Sinethemba Neliswa Mamba, Pawel Danielewicz, *Analysis of Iterative Deblurring: No Explicit
  Noise*, arXiv:2407.03458 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Unitary Filter
open scoped Matrix ComplexOrder InnerProductSpace Topology

namespace Matrix

/-! ### 1. Matrix Landweber Operators and Fixed-Point Equations -/

section DefsAndAlgebra

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- One step of Tikhonov-damped matrix Landweber iteration:
`f ↦ (1 - (β * ε : ℝ)) • f + (β : 𝕜) • (Tᴴ *ᵥ (g - T *ᵥ f))`. -/
def landweberDampedStep (T : Matrix m n 𝕜) (g : m → 𝕜) (β ε : ℝ) (f : n → 𝕜) : n → 𝕜 :=
  ((1 - β * ε : ℝ) : 𝕜) • f + (β : 𝕜) • (Tᴴ *ᵥ (g - T *ᵥ f))

/-- Definitional expansion of `Matrix.landweberDampedStep`. -/
theorem landweberDampedStep_def (T : Matrix m n 𝕜) (g : m → 𝕜) (β ε : ℝ) :
    T.landweberDampedStep g β ε =
      fun f ↦ ((1 - β * ε : ℝ) : 𝕜) • f + (β : 𝕜) • (Tᴴ *ᵥ (g - T *ᵥ f)) :=
  rfl

/-- Pointwise evaluation of `Matrix.landweberDampedStep`. -/
@[simp, grind =]
theorem landweberDampedStep_apply (T : Matrix m n 𝕜) (g : m → 𝕜) (β ε : ℝ) (f : n → 𝕜) (i : n) :
    T.landweberDampedStep g β ε f i =
      ((1 - β * ε : ℝ) : 𝕜) * f i + (β : 𝕜) * (Tᴴ *ᵥ (g - T *ᵥ f)) i :=
  rfl

/-- Iterated Tikhonov-damped matrix Landweber sequence initialized at `f₀`. -/
def landweberDampedIter (T : Matrix m n 𝕜) (g : m → 𝕜) (β ε : ℝ) (f₀ : n → 𝕜) : ℕ → n → 𝕜
  | 0 => f₀
  | k + 1 => T.landweberDampedStep g β ε (T.landweberDampedIter g β ε f₀ k)

/-- Initial iterate of `Matrix.landweberDampedIter`. -/
@[simp, grind =]
theorem landweberDampedIter_zero (T : Matrix m n 𝕜) (g : m → 𝕜) (β ε : ℝ) (f₀ : n → 𝕜) :
    T.landweberDampedIter g β ε f₀ 0 = f₀ :=
  rfl

/-- Successor recurrence of `Matrix.landweberDampedIter`. -/
@[simp, grind =]
theorem landweberDampedIter_succ (T : Matrix m n 𝕜) (g : m → 𝕜) (β ε : ℝ) (f₀ : n → 𝕜) (k : ℕ) :
    T.landweberDampedIter g β ε f₀ (k + 1) =
      T.landweberDampedStep g β ε (T.landweberDampedIter g β ε f₀ k) :=
  rfl

/-- Identification of `Matrix.landweberDampedIter` with `Function.iterate`. -/
theorem landweberDampedIter_def (T : Matrix m n 𝕜) (g : m → 𝕜) (β ε : ℝ) (f₀ : n → 𝕜) (k : ℕ) :
    T.landweberDampedIter g β ε f₀ k = (T.landweberDampedStep g β ε)^[k] f₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [landweberDampedIter_succ, ih, Function.iterate_succ_apply']

/-- One step of undamped matrix Landweber iteration:
`f ↦ f + (β : 𝕜) • (Tᴴ *ᵥ (g - T *ᵥ f))`. -/
def landweberStep (T : Matrix m n 𝕜) (g : m → 𝕜) (β : ℝ) (f : n → 𝕜) : n → 𝕜 :=
  f + (β : 𝕜) • (Tᴴ *ᵥ (g - T *ᵥ f))

/-- Definitional expansion of `Matrix.landweberStep`. -/
theorem landweberStep_def (T : Matrix m n 𝕜) (g : m → 𝕜) (β : ℝ) :
    T.landweberStep g β = fun f ↦ f + (β : 𝕜) • (Tᴴ *ᵥ (g - T *ᵥ f)) :=
  rfl

/-- Pointwise evaluation of `Matrix.landweberStep`. -/
@[simp, grind =]
theorem landweberStep_apply (T : Matrix m n 𝕜) (g : m → 𝕜) (β : ℝ) (f : n → 𝕜) (i : n) :
    T.landweberStep g β f i = f i + (β : 𝕜) * (Tᴴ *ᵥ (g - T *ᵥ f)) i :=
  rfl

/-- `Matrix.landweberStep` is the `ε = 0` case of `Matrix.landweberDampedStep`. -/
theorem landweberStep_eq_landweberDampedStep_zero (T : Matrix m n 𝕜) (g : m → 𝕜) (β : ℝ)
    (f : n → 𝕜) :
    T.landweberStep g β f = T.landweberDampedStep g β 0 f := by
  ext i
  simp [landweberDampedStep_apply]

/-- Iterated undamped matrix Landweber sequence initialized at `f₀`. -/
def landweberIter (T : Matrix m n 𝕜) (g : m → 𝕜) (β : ℝ) (f₀ : n → 𝕜) : ℕ → n → 𝕜
  | 0 => f₀
  | k + 1 => T.landweberStep g β (T.landweberIter g β f₀ k)

/-- Initial iterate of `Matrix.landweberIter`. -/
@[simp, grind =]
theorem landweberIter_zero (T : Matrix m n 𝕜) (g : m → 𝕜) (β : ℝ) (f₀ : n → 𝕜) :
    T.landweberIter g β f₀ 0 = f₀ :=
  rfl

/-- Successor recurrence of `Matrix.landweberIter`. -/
@[simp, grind =]
theorem landweberIter_succ (T : Matrix m n 𝕜) (g : m → 𝕜) (β : ℝ) (f₀ : n → 𝕜) (k : ℕ) :
    T.landweberIter g β f₀ (k + 1) = T.landweberStep g β (T.landweberIter g β f₀ k) :=
  rfl

/-- Identification of `Matrix.landweberIter` with `Function.iterate`. -/
theorem landweberIter_def (T : Matrix m n 𝕜) (g : m → 𝕜) (β : ℝ) (f₀ : n → 𝕜) (k : ℕ) :
    T.landweberIter g β f₀ k = (T.landweberStep g β)^[k] f₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [landweberIter_succ, ih, Function.iterate_succ_apply']

/-- `Matrix.landweberIter` is the `ε = 0` case of `Matrix.landweberDampedIter`. -/
theorem landweberIter_eq_landweberDampedIter_zero (T : Matrix m n 𝕜) (g : m → 𝕜) (β : ℝ)
    (f₀ : n → 𝕜) (k : ℕ) :
    T.landweberIter g β f₀ k = T.landweberDampedIter g β 0 f₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [landweberIter_succ, landweberDampedIter_succ, ih,
      landweberStep_eq_landweberDampedStep_zero]

section ErrorMatrixDef

omit [Fintype n] in
/-- The error propagation matrix `((1 - β * ε : ℝ) : 𝕜) • 1 - (β : 𝕜) • (Tᴴ * T)` for
Tikhonov-damped Landweber iteration. -/
def landweberErrorMatrix [DecidableEq n] (T : Matrix m n 𝕜) (β ε : ℝ) : Matrix n n 𝕜 :=
  ((1 - β * ε : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) - (β : 𝕜) • (Tᴴ * T)

omit [Fintype n] in
/-- Definitional expansion of `Matrix.landweberErrorMatrix`. -/
theorem landweberErrorMatrix_def [DecidableEq n] (T : Matrix m n 𝕜) (β ε : ℝ) :
    T.landweberErrorMatrix β ε =
      ((1 - β * ε : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) - (β : 𝕜) • (Tᴴ * T) :=
  rfl

omit [Fintype n] in
/-- `T.landweberErrorMatrix β ε` is Hermitian for all real `β, ε`. -/
theorem isHermitian_landweberErrorMatrix [DecidableEq n] (T : Matrix m n 𝕜) (β ε : ℝ) :
    (T.landweberErrorMatrix β ε).IsHermitian := by
  rw [landweberErrorMatrix_def, IsHermitian, conjTranspose_sub, conjTranspose_smul,
    conjTranspose_smul, conjTranspose_one, (isHermitian_conjTranspose_mul_self T).eq]
  simp

end ErrorMatrixDef

section ErrorMatrix

variable [DecidableEq n]

/-- Affine difference formula for `Matrix.landweberDampedStep`. -/
@[simp, grind =]
theorem landweberDampedStep_sub (T : Matrix m n 𝕜) (g : m → 𝕜) (β ε : ℝ) (f₁ f₂ : n → 𝕜) :
    T.landweberDampedStep g β ε f₁ - T.landweberDampedStep g β ε f₂ =
      T.landweberErrorMatrix β ε *ᵥ (f₁ - f₂) := by
  simp only [landweberDampedStep_def, landweberErrorMatrix_def, sub_mulVec, smul_mulVec,
    one_mulVec, mulVec_sub, ← mulVec_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Affine difference formula for `Matrix.landweberStep`. -/
@[simp, grind =]
theorem landweberStep_sub (T : Matrix m n 𝕜) (g : m → 𝕜) (β : ℝ) (f₁ f₂ : n → 𝕜) :
    T.landweberStep g β f₁ - T.landweberStep g β f₂ =
      T.landweberErrorMatrix β 0 *ᵥ (f₁ - f₂) := by
  simp [landweberStep_eq_landweberDampedStep_zero]

/-- Fixed-point characterization of `Matrix.landweberDampedStep` for nonzero step size `β ≠ 0`:
`f` is fixed if and only if `(Tᴴ * T + (ε : 𝕜) • 1) *ᵥ f = Tᴴ *ᵥ g`. -/
theorem landweberDampedStep_eq_self_iff (T : Matrix m n 𝕜) (g : m → 𝕜) {β : ℝ} (hβ : β ≠ 0)
    (ε : ℝ) (f : n → 𝕜) :
    T.landweberDampedStep g β ε f = f ↔ (Tᴴ * T + (ε : 𝕜) • 1) *ᵥ f = Tᴴ *ᵥ g := by
  have hβk : (β : 𝕜) ≠ 0 := by exact_mod_cast hβ
  have hdiff : T.landweberDampedStep g β ε f - f =
      (β : 𝕜) • (Tᴴ *ᵥ g - (Tᴴ * T + (ε : 𝕜) • 1) *ᵥ f) := by
    simp only [landweberDampedStep_def, add_mulVec, smul_mulVec, one_mulVec, mulVec_sub,
      ← mulVec_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_sub,
      RCLike.ofReal_one, RCLike.ofReal_mul]
    ring
  rw [← sub_eq_zero, hdiff, smul_eq_zero, or_iff_right hβk, sub_eq_zero, eq_comm]

omit [DecidableEq n] in
/-- Fixed-point characterization of `Matrix.landweberStep` for nonzero step size `β ≠ 0`:
`f` is fixed if and only if `(Tᴴ * T) *ᵥ f = Tᴴ *ᵥ g` (the normal equations). -/
theorem landweberStep_eq_self_iff (T : Matrix m n 𝕜) (g : m → 𝕜) {β : ℝ} (hβ : β ≠ 0)
    (f : n → 𝕜) :
    T.landweberStep g β f = f ↔ (Tᴴ * T) *ᵥ f = Tᴴ *ᵥ g := by
  classical
  simpa [landweberStep_eq_landweberDampedStep_zero] using
    T.landweberDampedStep_eq_self_iff g hβ 0 f

/-- Exact fixed-point stationarity of the Tikhonov solution `T.tikhonovMatrix ε *ᵥ g` for any
`0 < ε` and any step size `β : ℝ`. -/
theorem landweberDampedStep_tikhonovMatrix_mulVec (T : Matrix m n 𝕜) (g : m → 𝕜) (β : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    T.landweberDampedStep g β ε (T.tikhonovMatrix ε *ᵥ g) = T.tikhonovMatrix ε *ᵥ g := by
  have hdet : IsUnit (Tᴴ * T + (ε : 𝕜) • 1).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_self_add_smul_one T hε)
  have hmul : (Tᴴ * T + (ε : 𝕜) • 1) * T.tikhonovMatrix ε = Tᴴ := by
    rw [tikhonovMatrix_def, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]
  have heq : (Tᴴ * T + (ε : 𝕜) • 1) *ᵥ (T.tikhonovMatrix ε *ᵥ g) = Tᴴ *ᵥ g := by
    rw [mulVec_mulVec, hmul]
  by_cases hβ : β = 0
  · subst hβ; simp [landweberDampedStep_def]
  · exact (T.landweberDampedStep_eq_self_iff g hβ ε _).mpr heq

omit [DecidableEq n] in
/-- Exact fixed-point stationarity of `T.pinv *ᵥ g` under undamped Landweber iteration for every
step size `β : ℝ`. -/
theorem landweberStep_pinv_mulVec (T : Matrix m n 𝕜) (g : m → 𝕜) (β : ℝ) :
    T.landweberStep g β (T.pinv *ᵥ g) = T.pinv *ᵥ g := by
  classical
  by_cases hβ : β = 0
  · subst hβ; simp [landweberStep_def]
  · exact (T.landweberStep_eq_self_iff g hβ _).mpr (conjTranspose_mul_self_mulVec_pinv T g)

/-- Exact error propagation identity for Tikhonov-damped Landweber iteration (`0 < ε`):
`f_k - T.tikhonovMatrix ε *ᵥ g` equals `(T.landweberErrorMatrix β ε ^ k) *ᵥ (f₀ - f_ε)`. -/
theorem landweberDampedIter_sub_tikhonovMatrix (T : Matrix m n 𝕜) (g : m → 𝕜) (β : ℝ)
    {ε : ℝ} (hε : 0 < ε) (f₀ : n → 𝕜) (k : ℕ) :
    T.landweberDampedIter g β ε f₀ k - T.tikhonovMatrix ε *ᵥ g =
      (T.landweberErrorMatrix β ε ^ k) *ᵥ (f₀ - T.tikhonovMatrix ε *ᵥ g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [landweberDampedIter_succ]
    conv_lhs => enter [2]; rw [← T.landweberDampedStep_tikhonovMatrix_mulVec g β hε]
    rw [landweberDampedStep_sub, ih, mulVec_mulVec, ← pow_succ']

/-- Exact error propagation identity for undamped Landweber iteration:
`f_k - T.pinv *ᵥ g = (T.landweberErrorMatrix β 0 ^ k) *ᵥ (f₀ - T.pinv *ᵥ g)`. -/
theorem landweberIter_sub_pinv (T : Matrix m n 𝕜) (g : m → 𝕜) (β : ℝ) (f₀ : n → 𝕜) (k : ℕ) :
    T.landweberIter g β f₀ k - T.pinv *ᵥ g =
      (T.landweberErrorMatrix β 0 ^ k) *ᵥ (f₀ - T.pinv *ᵥ g) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [landweberIter_succ]
    conv_lhs => enter [2]; rw [← T.landweberStep_pinv_mulVec g β]
    rw [landweberStep_sub, ih, mulVec_mulVec, ← pow_succ']

end ErrorMatrix

section NullSpaceBehavior

variable [DecidableEq n]

/-- Every vector `w` in the kernel of `T` (`T *ᵥ w = 0`) is an eigenvector of
`T.landweberErrorMatrix β ε` with eigenvalue `((1 - β * ε : ℝ) : 𝕜)`. -/
theorem landweberErrorMatrix_mulVec_of_mulVec_eq_zero (T : Matrix m n 𝕜)
    (β ε : ℝ) {w : n → 𝕜} (hw : T *ᵥ w = 0) :
    T.landweberErrorMatrix β ε *ᵥ w = ((1 - β * ε : ℝ) : 𝕜) • w := by
  simp only [landweberErrorMatrix_def, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, hw,
    mulVec_zero, smul_zero, sub_zero]

/-- Powers of `T.landweberErrorMatrix β ε` scale every kernel vector `w` (`T *ᵥ w = 0`) by
`(((1 - β * ε) ^ k : ℝ) : 𝕜)`. -/
theorem landweberErrorMatrix_pow_mulVec_of_mulVec_eq_zero (T : Matrix m n 𝕜)
    (β ε : ℝ) {w : n → 𝕜} (hw : T *ᵥ w = 0) (k : ℕ) :
    (T.landweberErrorMatrix β ε ^ k) *ᵥ w = (((1 - β * ε) ^ k : ℝ) : 𝕜) • w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul,
      T.landweberErrorMatrix_mulVec_of_mulVec_eq_zero β ε hw, smul_smul]
    congr 1
    rw [pow_succ]
    push_cast
    rfl

omit [DecidableEq n] in
/-- Null-space shift persistence for undamped Landweber iteration: adding `w` with `T *ᵥ w = 0` to
`f₀` shifts every iterate `k` by `w`. -/
theorem landweberIter_add_of_mulVec_eq_zero (T : Matrix m n 𝕜) (g : m → 𝕜) (β : ℝ) (f₀ : n → 𝕜)
    {w : n → 𝕜} (hw : T *ᵥ w = 0) (k : ℕ) :
    T.landweberIter g β (f₀ + w) k = T.landweberIter g β f₀ k + w := by
  classical
  have hsub : T.landweberIter g β (f₀ + w) k - T.landweberIter g β f₀ k = w := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [landweberIter_succ, landweberIter_succ, landweberStep_sub, ih]
      simpa using T.landweberErrorMatrix_mulVec_of_mulVec_eq_zero β 0 hw
  exact (sub_eq_iff_eq_add'.mp hsub)

omit [DecidableEq n] in
/-- Exponential null-space damping under Tikhonov-damped Landweber iteration: adding `w` with
`T *ᵥ w = 0` to `f₀` shifts iterate `k` by `(((1 - β * ε) ^ k : ℝ) : 𝕜) • w`. -/
theorem landweberDampedIter_add_of_mulVec_eq_zero (T : Matrix m n 𝕜) (g : m → 𝕜) (β ε : ℝ)
    (f₀ : n → 𝕜) {w : n → 𝕜} (hw : T *ᵥ w = 0) (k : ℕ) :
    T.landweberDampedIter g β ε (f₀ + w) k =
      T.landweberDampedIter g β ε f₀ k + (((1 - β * ε) ^ k : ℝ) : 𝕜) • w := by
  classical
  have hsub : T.landweberDampedIter g β ε (f₀ + w) k - T.landweberDampedIter g β ε f₀ k =
      (((1 - β * ε) ^ k : ℝ) : 𝕜) • w := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [landweberDampedIter_succ, landweberDampedIter_succ, landweberDampedStep_sub, ih,
        mulVec_smul, T.landweberErrorMatrix_mulVec_of_mulVec_eq_zero β ε hw, smul_smul]
      congr 1
      push_cast
      rw [pow_succ]
  exact (sub_eq_iff_eq_add'.mp hsub)

private lemma toLp_conjTranspose_mulVec_mem_orthogonal_ker (T : Matrix m n 𝕜) (u : m → 𝕜) :
    WithLp.toLp 2 (Tᴴ *ᵥ u) ∈ (LinearMap.ker T.toEuclideanLin)ᗮ := by
  classical
  rw [Submodule.mem_orthogonal]
  intro w hw
  rw [show WithLp.toLp 2 (Tᴴ *ᵥ u) = Tᴴ.toEuclideanLin (WithLp.toLp 2 u) from rfl,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hzero : T.toEuclideanLin w = 0 := hw
  rw [hzero, inner_zero_left]

private lemma starProjection_ker_toEuclideanLin_damped_step (T : Matrix m n 𝕜) (g : m → 𝕜)
    (β ε : ℝ) (f : n → 𝕜) :
    (LinearMap.ker T.toEuclideanLin).starProjection
        (WithLp.toLp 2 (T.landweberDampedStep g β ε f)) =
      ((1 - β * ε : ℝ) : 𝕜) •
        (LinearMap.ker T.toEuclideanLin).starProjection (WithLp.toLp 2 f) := by
  let K : Submodule 𝕜 (EuclideanSpace 𝕜 n) := LinearMap.ker T.toEuclideanLin
  have hvec : WithLp.toLp 2 (T.landweberDampedStep g β ε f) =
      ((1 - β * ε : ℝ) : 𝕜) • WithLp.toLp 2 f +
        (β : 𝕜) • WithLp.toLp 2 (Tᴴ *ᵥ (g - T *ᵥ f)) := rfl
  have horth : (β : 𝕜) • WithLp.toLp 2 (Tᴴ *ᵥ (g - T *ᵥ f)) ∈ Kᗮ :=
    Submodule.smul_mem Kᗮ _ (toLp_conjTranspose_mulVec_mem_orthogonal_ker T (g - T *ᵥ f))
  rw [hvec, map_add, map_smul, (Submodule.starProjection_apply_eq_zero_iff K).mpr horth, add_zero]

/-- Orthogonal projection invariance onto `ker T`: undamped Landweber iteration never modifies the
kernel component `(LinearMap.ker T.toEuclideanLin).starProjection` of `f₀`. -/
theorem starProjection_ker_toEuclideanLin_landweberIter (T : Matrix m n 𝕜) (g : m → 𝕜) (β : ℝ)
    (f₀ : n → 𝕜) (k : ℕ) :
    (LinearMap.ker T.toEuclideanLin).starProjection (WithLp.toLp 2 (T.landweberIter g β f₀ k)) =
      (LinearMap.ker T.toEuclideanLin).starProjection (WithLp.toLp 2 f₀) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [landweberIter_succ, landweberStep_eq_landweberDampedStep_zero,
      starProjection_ker_toEuclideanLin_damped_step, mul_zero, sub_zero, RCLike.ofReal_one,
      one_smul, ih]

/-- Geometric kernel-projection decay under Tikhonov-damped Landweber iteration:
`P_{ker T}(f_k) = (1 - β ε)^k • P_{ker T}(f₀)`. -/
theorem starProjection_ker_toEuclideanLin_landweberDampedIter (T : Matrix m n 𝕜) (g : m → 𝕜)
    (β ε : ℝ) (f₀ : n → 𝕜) (k : ℕ) :
    (LinearMap.ker T.toEuclideanLin).starProjection
        (WithLp.toLp 2 (T.landweberDampedIter g β ε f₀ k)) =
      (((1 - β * ε) ^ k : ℝ) : 𝕜) •
        (LinearMap.ker T.toEuclideanLin).starProjection (WithLp.toLp 2 f₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [landweberDampedIter_succ, starProjection_ker_toEuclideanLin_damped_step, ih, smul_smul]
    congr 1; push_cast; rw [pow_succ']

/-- For `0 < ε`, the Tikhonov solution `T.tikhonovMatrix ε *ᵥ g` is orthogonal to `ker T`. -/
theorem tikhonovMatrix_mulVec_mem_orthogonal_ker (T : Matrix m n 𝕜) (g : m → 𝕜)
    {ε : ℝ} (hε : 0 < ε) :
    WithLp.toLp 2 (T.tikhonovMatrix ε *ᵥ g) ∈ (LinearMap.ker T.toEuclideanLin)ᗮ := by
  have hfix := T.landweberDampedStep_tikhonovMatrix_mulVec g 1 hε
  have h1 := (T.landweberDampedStep_eq_self_iff g one_ne_zero ε _).mp hfix
  have heps : (ε : 𝕜) • (T.tikhonovMatrix ε *ᵥ g) =
      Tᴴ *ᵥ (g - T *ᵥ (T.tikhonovMatrix ε *ᵥ g)) := by
    rw [add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] at h1
    rw [mulVec_sub, sub_eq_add_neg, ← h1]
    ext i; simp [Algebra.smul_def]
  have heps_ne : (ε : 𝕜) ≠ 0 := by exact_mod_cast hε.ne'
  have hmem : (ε : 𝕜) • WithLp.toLp 2 (T.tikhonovMatrix ε *ᵥ g) ∈
      (LinearMap.ker T.toEuclideanLin)ᗮ := by
    change WithLp.toLp 2 ((ε : 𝕜) • (T.tikhonovMatrix ε *ᵥ g)) ∈ _
    rw [heps]
    exact toLp_conjTranspose_mulVec_mem_orthogonal_ker T _
  have hinv := (LinearMap.ker T.toEuclideanLin)ᗮ.smul_mem (ε : 𝕜)⁻¹ hmem
  rwa [inv_smul_smul₀ heps_ne] at hinv

/-- For `0 < ε`, the orthogonal projection of `T.tikhonovMatrix ε *ᵥ g` onto `ker T` is `0`. -/
@[simp]
theorem starProjection_ker_toEuclideanLin_tikhonovMatrix_mulVec (T : Matrix m n 𝕜)
    (g : m → 𝕜) {ε : ℝ} (hε : 0 < ε) :
    (LinearMap.ker T.toEuclideanLin).starProjection (WithLp.toLp 2 (T.tikhonovMatrix ε *ᵥ g)) =
      0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).mpr
    (T.tikhonovMatrix_mulVec_mem_orthogonal_ker g hε)

/-- The Moore–Penrose pseudoinverse image `T.pinv *ᵥ g` is orthogonal to `ker T`. -/
theorem pinv_mulVec_mem_orthogonal_ker (T : Matrix m n 𝕜) (g : m → 𝕜) :
    WithLp.toLp 2 (T.pinv *ᵥ g) ∈ (LinearMap.ker T.toEuclideanLin)ᗮ := by
  classical
  have hpinv : T.pinv = Tᴴ * T.pinvᴴ * T.pinv := by
    calc T.pinv = (T.pinv * T) * T.pinv := (pinv_mul_self_mul_pinv T).symm
      _ = (T.pinv * T)ᴴ * T.pinv := by rw [(isHermitian_pinv_mul T).eq]
      _ = Tᴴ * T.pinvᴴ * T.pinv := by rw [conjTranspose_mul]
  have hvec : T.pinv *ᵥ g = Tᴴ *ᵥ ((T.pinvᴴ * T.pinv) *ᵥ g) := by
    conv_lhs => rw [hpinv]
    simp [Matrix.mul_assoc, mulVec_mulVec]
  rw [hvec]
  exact toLp_conjTranspose_mulVec_mem_orthogonal_ker T _

end NullSpaceBehavior

end DefsAndAlgebra

/-! ### 2. Spectral Contraction, Convergence, and Bridge to Hilbert Spaces -/

section SpectralConvergence

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

private lemma norm_toLp_mulVec_le (A : Matrix n n 𝕜) (x : n → 𝕜) :
    open scoped Matrix.Norms.L2Operator in
    ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ :=
  A.l2_opNorm_mulVec (WithLp.toLp 2 x)

private lemma norm_eigenvalues_le_l2_opNorm_of_posSemidef {H : Matrix n n 𝕜} (hH : H.PosSemidef)
    (j : n) :
    open scoped Matrix.Norms.L2Operator in
    hH.isHermitian.eigenvalues j ≤ ‖H‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [hH.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  calc hH.isHermitian.eigenvalues j
      ≤ ‖hH.isHermitian.eigenvalues j‖ := Real.le_norm_self _
    _ ≤ ‖hH.isHermitian.eigenvalues‖ := norm_le_pi_norm hH.isHermitian.eigenvalues j

private lemma landweberErrorMatrix_pow_eq_conjStarAlgAut (T : Matrix m n 𝕜) (β ε : ℝ) (k : ℕ) :
    T.landweberErrorMatrix β ε ^ k =
      conjStarAlgAut 𝕜 _ (isHermitian_conjTranspose_mul_self T).eigenvectorUnitary
        (diagonal fun j ↦ (((1 - β *
          ((isHermitian_conjTranspose_mul_self T).eigenvalues j + ε)) ^ k : ℝ) : 𝕜)) := by
  have hH : (Tᴴ * T).IsHermitian := isHermitian_conjTranspose_mul_self T
  have hstep : T.landweberErrorMatrix β ε =
      conjStarAlgAut 𝕜 _ hH.eigenvectorUnitary
        (diagonal fun j ↦ ((1 - β * (hH.eigenvalues j + ε) : ℝ) : 𝕜)) := by
    have hdiag : (diagonal fun j : n ↦ ((1 - β * (hH.eigenvalues j + ε) : ℝ) : 𝕜)) =
        ((1 - β * ε : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) -
          (β : 𝕜) • diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp only [diagonal_apply_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          Function.comp_apply, smul_eq_mul, mul_one]
        push_cast; ring
      · simp [hij]
    rw [hdiag, map_sub, map_smul, map_one, map_smul, ← hH.spectral_theorem,
      landweberErrorMatrix_def]
  rw [hstep, ← map_pow, diagonal_pow]
  congr 2
  funext j
  simp only [Pi.pow_apply]
  push_cast; rfl

private noncomputable def kerProjMatrix (T : Matrix m n 𝕜) : Matrix n n 𝕜 :=
  let hH : (Tᴴ * T).IsHermitian := isHermitian_conjTranspose_mul_self T
  conjStarAlgAut 𝕜 _ hH.eigenvectorUnitary
    (diagonal fun j ↦ if hH.eigenvalues j = 0 then (1 : 𝕜) else 0)

private lemma kerProjMatrix_mulVec_eq_starProjection (T : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    WithLp.toLp 2 ((kerProjMatrix T) *ᵥ x.ofLp) =
      (LinearMap.ker T.toEuclideanLin).starProjection x := by
  classical
  have hH : (Tᴴ * T).IsHermitian := isHermitian_conjTranspose_mul_self T
  let U : Matrix n n 𝕜 := (hH.eigenvectorUnitary : Matrix n n 𝕜)
  have hUU : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hUU1 : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
  let D : Matrix n n 𝕜 := diagonal fun j ↦ if hH.eigenvalues j = 0 then (1 : 𝕜) else 0
  let P : Matrix n n 𝕜 := U * D * Uᴴ
  have hPk : kerProjMatrix T = P := by
    simp only [kerProjMatrix, P, D, U, conjStarAlgAut_apply, star_eq_conjTranspose]
  rw [hPk]
  have hP_herm : P.IsHermitian := by
    have hD : D.IsHermitian := by
      rw [IsHermitian, diagonal_conjTranspose]
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · by_cases hi : hH.eigenvalues i = 0 <;> simp [D, hi]
      · simp [D, hij]
    exact isHermitian_mul_mul_conjTranspose _ hD
  have hHP : (Tᴴ * T) * P = 0 := by
    have hspec : Tᴴ * T = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
      simpa only [U, conjStarAlgAut_apply, star_eq_conjTranspose] using
        hH.spectral_theorem
    have hmul0 : diagonal (RCLike.ofReal ∘ hH.eigenvalues) * D = (0 : Matrix n n 𝕜) := by
      rw [diagonal_mul_diagonal]
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · by_cases hi : hH.eigenvalues i = 0 <;> simp [hi]
      · simp [hij]
    calc (Tᴴ * T) * P
        = (U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) * (U * D * Uᴴ) := by
          conv_lhs => enter [1]; rw [hspec]
      _ = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * U) * D * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal (RCLike.ofReal ∘ hH.eigenvalues) * D) * Uᴴ := by
          rw [hUU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hmul0, Matrix.mul_zero, Matrix.zero_mul]
  have hTPx : WithLp.toLp 2 (P *ᵥ x.ofLp) ∈ LinearMap.ker T.toEuclideanLin := by
    rw [← LinearMap.ker_adjoint_comp_self T.toEuclideanLin, LinearMap.mem_ker,
      LinearMap.comp_apply, ← toEuclideanLin_conjTranspose_eq_adjoint]
    change (toLpLin 2 2 Tᴴ) ((toLpLin 2 2 T) (WithLp.toLp 2 (P *ᵥ x.ofLp))) = 0
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same]
    apply (WithLp.ofLp_injective 2)
    change (Tᴴ * T) *ᵥ (P *ᵥ x.ofLp) = 0
    rw [mulVec_mulVec, hHP, zero_mulVec]
  have hx_sub : x - WithLp.toLp 2 (P *ᵥ x.ofLp) ∈ (LinearMap.ker T.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hHw : (Tᴴ * T) *ᵥ w.ofLp = 0 := by
      have hTw : T *ᵥ w.ofLp = 0 := congrArg WithLp.ofLp hw
      rw [← mulVec_mulVec, hTw, mulVec_zero]
    have hPw : P *ᵥ w.ofLp = w.ofLp := by
      have hUw0 : ∀ j, hH.eigenvalues j ≠ 0 → (Uᴴ *ᵥ w.ofLp) j = 0 := by
        intro j hj
        have hdiag : Uᴴ * (Tᴴ * T) * U = diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
          conv_lhs => enter [1, 2]; rw [hH.spectral_theorem]
          rw [conjStarAlgAut_apply, star_eq_conjTranspose]
          calc Uᴴ * (U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) * U
              = (Uᴴ * U) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
            _ = diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
                rw [hUU1, Matrix.one_mul, Matrix.mul_one]
        have hmul : (Uᴴ * (Tᴴ * T) * U) *ᵥ (Uᴴ *ᵥ w.ofLp) = 0 := by
          calc (Uᴴ * (Tᴴ * T) * U) *ᵥ (Uᴴ *ᵥ w.ofLp)
              = Uᴴ *ᵥ ((Tᴴ * T) *ᵥ ((U * Uᴴ) *ᵥ w.ofLp)) := by
                simp only [mulVec_mulVec, Matrix.mul_assoc]
            _ = Uᴴ *ᵥ ((Tᴴ * T) *ᵥ w.ofLp) := by rw [hUU, one_mulVec]
            _ = 0 := by rw [hHw, mulVec_zero]
        have hcoord := congrFun hmul j
        rw [hdiag, mulVec_diagonal] at hcoord
        simp only [Function.comp_apply, Pi.zero_apply] at hcoord
        have hne : ((hH.eigenvalues j : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hj
        exact (mul_eq_zero.mp hcoord).resolve_left hne
      have hD : D *ᵥ (Uᴴ *ᵥ w.ofLp) = Uᴴ *ᵥ w.ofLp := by
        ext j; dsimp [D]; rw [mulVec_diagonal]
        by_cases hj : hH.eigenvalues j = 0 <;> simp [hj, hUw0]
      calc P *ᵥ w.ofLp = U *ᵥ (D *ᵥ (Uᴴ *ᵥ w.ofLp)) := by
            simp only [P, ← mulVec_mulVec]
        _ = (U * Uᴴ) *ᵥ w.ofLp := by rw [hD, mulVec_mulVec]
        _ = w.ofLp := by rw [hUU, one_mulVec]
    have hinner_eq : ⟪w, WithLp.toLp 2 (P *ᵥ x.ofLp)⟫_𝕜 = ⟪w, x⟫_𝕜 := by
      change ⟪w, P.toEuclideanLin x⟫_𝕜 = ⟪w, x⟫_𝕜
      rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hP_herm.eq]
      have hPw' : P.toEuclideanLin w = w := (WithLp.ofLp_injective 2) hPw
      rw [hPw']
    rw [inner_sub_right, sub_eq_zero, hinner_eq]
  have hsplit : x = WithLp.toLp 2 (P *ᵥ x.ofLp) + (x - WithLp.toLp 2 (P *ᵥ x.ofLp)) := by abel
  conv_rhs => rw [hsplit]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hTPx,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr hx_sub, add_zero]

open scoped Matrix.Norms.L2Operator in
/-- **Operator-norm contraction bound** for Tikhonov-damped Landweber iteration: when `0 < ε`,
`0 < β`, and `β * (‖Tᴴ * T‖ + ε) < 2`, `‖T.landweberErrorMatrix β ε‖ < 1`. -/
theorem l2_opNorm_landweberErrorMatrix_lt_one (T : Matrix m n 𝕜) {β ε : ℝ} (hβ : 0 < β)
    (hε : 0 < ε) (hstep : β * (‖Tᴴ * T‖ + ε) < 2) :
    ‖T.landweberErrorMatrix β ε‖ < 1 := by
  have hH : (Tᴴ * T).PosSemidef := posSemidef_conjTranspose_mul_self T
  have hpow : T.landweberErrorMatrix β ε = T.landweberErrorMatrix β ε ^ 1 := (pow_one _).symm
  rw [hpow, landweberErrorMatrix_pow_eq_conjStarAlgAut]
  simp only [pow_one]
  rw [conjStarAlgAut_apply, ← coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal, pi_norm_lt_iff zero_lt_one]
  intro j
  have hμ0 : 0 ≤ hH.isHermitian.eigenvalues j := hH.eigenvalues_nonneg j
  have hμ_le : hH.isHermitian.eigenvalues j ≤ ‖Tᴴ * T‖ :=
    norm_eigenvalues_le_l2_opNorm_of_posSemidef hH j
  rw [RCLike.norm_ofReal, abs_lt]
  have hpos1 : 0 < β * (hH.isHermitian.eigenvalues j + ε) :=
    mul_pos hβ (add_pos_of_nonneg_of_pos hμ0 hε)
  have hlt2 : β * (hH.isHermitian.eigenvalues j + ε) < 2 :=
    (mul_le_mul_of_nonneg_left (by linarith : hH.isHermitian.eigenvalues j + ε ≤ ‖Tᴴ * T‖ + ε)
      hβ.le).trans_lt hstep
  exact ⟨by linarith, by linarith⟩

open scoped Matrix.Norms.L2Operator in
/-- **Quantitative geometric contraction rate** for Tikhonov-damped Landweber iteration:
for `0 < ε`, `0 < β`, and `β * (‖Tᴴ * T‖ + ε) < 2`, setting
`r := max |1 - β * ε| |1 - β * (‖Tᴴ * T‖ + ε)|`, we have `r < 1` and
`‖WithLp.toLp 2 (T.landweberDampedIter g β ε f₀ k - T.tikhonovMatrix ε *ᵥ g)‖ ≤
  r ^ k * ‖WithLp.toLp 2 (f₀ - T.tikhonovMatrix ε *ᵥ g)‖`. -/
theorem norm_landweberDampedIter_sub_tikhonovMatrix_le (T : Matrix m n 𝕜) (g : m → 𝕜)
    {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hstep : β * (‖Tᴴ * T‖ + ε) < 2) (f₀ : n → 𝕜)
    (k : ℕ) :
    let r : ℝ := max |1 - β * ε| |1 - β * (‖Tᴴ * T‖ + ε)|
    r < 1 ∧
      ‖WithLp.toLp 2 (T.landweberDampedIter g β ε f₀ k - T.tikhonovMatrix ε *ᵥ g)‖ ≤
        r ^ k * ‖WithLp.toLp 2 (f₀ - T.tikhonovMatrix ε *ᵥ g)‖ := by
  intro r
  have hnorm_H : 0 ≤ ‖Tᴴ * T‖ := norm_nonneg _
  have hbe_pos : 0 < β * ε := mul_pos hβ hε
  have hbe_lt : β * ε < 2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hnorm_H) hβ.le).trans_lt hstep
  have hbh_pos : 0 < β * (‖Tᴴ * T‖ + ε) := mul_pos hβ (add_pos_of_nonneg_of_pos hnorm_H hε)
  have hr1 : |1 - β * ε| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hr2 : |1 - β * (‖Tᴴ * T‖ + ε)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hr_lt : r < 1 := max_lt hr1 hr2
  have hE : ‖T.landweberErrorMatrix β ε‖ ≤ r := by
    have hH : (Tᴴ * T).PosSemidef := posSemidef_conjTranspose_mul_self T
    have hpow : T.landweberErrorMatrix β ε = T.landweberErrorMatrix β ε ^ 1 := (pow_one _).symm
    rw [hpow, landweberErrorMatrix_pow_eq_conjStarAlgAut]
    simp only [pow_one]
    rw [conjStarAlgAut_apply, ← coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))).2 fun j ↦ ?_
    have hμ0 : 0 ≤ hH.isHermitian.eigenvalues j := hH.eigenvalues_nonneg j
    have hμ_le : hH.isHermitian.eigenvalues j ≤ ‖Tᴴ * T‖ :=
      norm_eigenvalues_le_l2_opNorm_of_posSemidef hH j
    have hle1 : 1 - β * (‖Tᴴ * T‖ + ε) ≤ 1 - β * (hH.isHermitian.eigenvalues j + ε) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) hβ.le) 1
    have hle2 : 1 - β * (hH.isHermitian.eigenvalues j + ε) ≤ 1 - β * ε :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hμ0) hβ.le) 1
    rw [RCLike.norm_ofReal, abs_le]
    refine ⟨?_, hle2.trans ((le_abs_self _).trans (le_max_left _ _))⟩
    linarith [neg_le_abs (1 - β * (‖Tᴴ * T‖ + ε)),
      le_max_right |1 - β * ε| |1 - β * (‖Tᴴ * T‖ + ε)|]
  refine ⟨hr_lt, ?_⟩
  rw [T.landweberDampedIter_sub_tikhonovMatrix g β hε f₀ k]
  calc ‖WithLp.toLp 2 ((T.landweberErrorMatrix β ε ^ k) *ᵥ (f₀ - T.tikhonovMatrix ε *ᵥ g))‖
      ≤ ‖T.landweberErrorMatrix β ε ^ k‖ * ‖WithLp.toLp 2 (f₀ - T.tikhonovMatrix ε *ᵥ g)‖ :=
        norm_toLp_mulVec_le _ _
    _ ≤ ‖T.landweberErrorMatrix β ε‖ ^ k * ‖WithLp.toLp 2 (f₀ - T.tikhonovMatrix ε *ᵥ g)‖ := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [pow_zero]; exact mul_le_mul_of_nonneg_right Matrix.l2_opNorm_one_le (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_right (norm_pow_le' _ hk) (norm_nonneg _)
    _ ≤ r ^ k * ‖WithLp.toLp 2 (f₀ - T.tikhonovMatrix ε *ᵥ g)‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hE k) (norm_nonneg _)

open scoped Matrix.Norms.L2Operator in
/-- **Global convergence of Tikhonov-damped matrix Landweber iteration**: for every `0 < ε`,
`0 < β`, and `β * (‖Tᴴ * T‖ + ε) < 2`, the iterates `T.landweberDampedIter g β ε f₀` converge
from any initialization `f₀` to `T.tikhonovMatrix ε *ᵥ g`. -/
theorem tendsto_landweberDampedIter (T : Matrix m n 𝕜) (g : m → 𝕜) {β ε : ℝ} (hβ : 0 < β)
    (hε : 0 < ε) (hstep : β * (‖Tᴴ * T‖ + ε) < 2) (f₀ : n → 𝕜) :
    Tendsto (T.landweberDampedIter g β ε f₀) atTop (𝓝 (T.tikhonovMatrix ε *ᵥ g)) := by
  let r : ℝ := max |1 - β * ε| |1 - β * (‖Tᴴ * T‖ + ε)|
  have hr_nn : 0 ≤ r := le_trans (abs_nonneg _) (le_max_left _ _)
  have hr_lt : r < 1 := (T.norm_landweberDampedIter_sub_tikhonovMatrix_le g hβ hε hstep f₀ 0).1
  have hlim_zero : Tendsto (fun k : ℕ ↦ r ^ k * ‖WithLp.toLp 2 (f₀ - T.tikhonovMatrix ε *ᵥ g)‖)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const
        ‖WithLp.toLp 2 (f₀ - T.tikhonovMatrix ε *ᵥ g)‖
  have hlim_lp : Tendsto (fun k ↦ WithLp.toLp 2 (T.landweberDampedIter g β ε f₀ k)) atTop
      (𝓝 (WithLp.toLp 2 (T.tikhonovMatrix ε *ᵥ g))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim_zero
    exact (T.norm_landweberDampedIter_sub_tikhonovMatrix_le g hβ hε hstep f₀ k).2
  exact ((PiLp.continuous_ofLp 2 (fun _ : n ↦ 𝕜)).tendsto _).comp hlim_lp

open scoped Matrix.Norms.L2Operator in
/-- Step-size division variant of `Matrix.tendsto_landweberDampedIter`:
`0 < β < 2 / (‖Tᴴ * T‖ + ε)` implies convergence to `T.tikhonovMatrix ε *ᵥ g`. -/
theorem tendsto_landweberDampedIter_of_lt_div (T : Matrix m n 𝕜) (g : m → 𝕜) {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (hstep : β < 2 / (‖Tᴴ * T‖ + ε)) (f₀ : n → 𝕜) :
    Tendsto (T.landweberDampedIter g β ε f₀) atTop (𝓝 (T.tikhonovMatrix ε *ᵥ g)) :=
  T.tendsto_landweberDampedIter g hβ hε ((lt_div_iff₀ (by positivity)).mp hstep) f₀

open scoped Matrix.Norms.L2Operator in
/-- **Strong convergence of undamped matrix Landweber iteration** in `EuclideanSpace 𝕜 n`:
for `0 < β` and `β * ‖Tᴴ * T‖ < 2`, `WithLp.toLp 2 (T.landweberIter g β f₀ k)` converges to
`WithLp.toLp 2 (T.pinv *ᵥ g) +
  (LinearMap.ker T.toEuclideanLin).starProjection (WithLp.toLp 2 f₀)`. -/
theorem tendsto_toLp_landweberIter (T : Matrix m n 𝕜) (g : m → 𝕜) {β : ℝ} (hβ : 0 < β)
    (hstep : β * ‖Tᴴ * T‖ < 2) (f₀ : n → 𝕜) :
    Tendsto (fun k ↦ WithLp.toLp 2 (T.landweberIter g β f₀ k)) atTop
      (𝓝 (WithLp.toLp 2 (T.pinv *ᵥ g) +
        (LinearMap.ker T.toEuclideanLin).starProjection (WithLp.toLp 2 f₀))) := by
  classical
  have hH : (Tᴴ * T).IsHermitian := isHermitian_conjTranspose_mul_self T
  have hPsd : (Tᴴ * T).PosSemidef := posSemidef_conjTranspose_mul_self T
  let K := LinearMap.ker T.toEuclideanLin
  have hker_pinv : K.starProjection (WithLp.toLp 2 (T.pinv *ᵥ g)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff K).mpr (T.pinv_mulVec_mem_orthogonal_ker g)
  have hproj_sub : K.starProjection (WithLp.toLp 2 (f₀ - T.pinv *ᵥ g)) =
      K.starProjection (WithLp.toLp 2 f₀) := by
    change K.starProjection (WithLp.toLp 2 f₀ - WithLp.toLp 2 (T.pinv *ᵥ g)) = _
    rw [map_sub, hker_pinv, sub_zero]
  have hdiff_eq : ∀ k : ℕ,
      WithLp.toLp 2 (T.landweberIter g β f₀ k) -
        (WithLp.toLp 2 (T.pinv *ᵥ g) + K.starProjection (WithLp.toLp 2 f₀)) =
      WithLp.toLp 2 ((T.landweberErrorMatrix β 0 ^ k - kerProjMatrix T) *ᵥ (f₀ - T.pinv *ᵥ g)) := by
    intro k
    rw [← hproj_sub, ← kerProjMatrix_mulVec_eq_starProjection]
    apply (WithLp.ofLp_injective 2)
    change T.landweberIter g β f₀ k - (T.pinv *ᵥ g + kerProjMatrix T *ᵥ (f₀ - T.pinv *ᵥ g)) =
      (T.landweberErrorMatrix β 0 ^ k - kerProjMatrix T) *ᵥ (f₀ - T.pinv *ᵥ g)
    rw [sub_mulVec, ← sub_sub, T.landweberIter_sub_pinv g β f₀ k]
  have hnorm_op_lim : Tendsto (fun k : ℕ ↦ ‖T.landweberErrorMatrix β 0 ^ k - kerProjMatrix T‖)
      atTop (𝓝 0) := by
    have hdiag_lim : Tendsto (fun k : ℕ ↦
        ‖diagonal (fun j : n ↦
          if hH.eigenvalues j = 0 then (0 : 𝕜)
          else (((1 - β * hH.eigenvalues j) ^ k : ℝ) : 𝕜))‖) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have hmode : ∀ j : n, ∃ N : ℕ, ∀ k ≥ N,
          ‖if hH.eigenvalues j = 0 then (0 : 𝕜)
           else (((1 - β * hH.eigenvalues j) ^ k : ℝ) : 𝕜)‖ < δ := by
        intro j
        by_cases hj : hH.eigenvalues j = 0
        · exact ⟨0, fun _ _ ↦ by simpa [hj] using hδ⟩
        · have hpos : 0 < hH.eigenvalues j :=
            lt_of_le_of_ne (hPsd.eigenvalues_nonneg j) (Ne.symm hj)
          have hle : hH.eigenvalues j ≤ ‖Tᴴ * T‖ :=
            norm_eigenvalues_le_l2_opNorm_of_posSemidef hPsd j
          have hbh_pos : 0 < β * hH.eigenvalues j := mul_pos hβ hpos
          have hbh_lt : β * hH.eigenvalues j < 2 :=
            (mul_le_mul_of_nonneg_left hle hβ.le).trans_lt hstep
          have habs : |1 - β * hH.eigenvalues j| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
          have ht : Tendsto (fun k : ℕ ↦ |1 - β * hH.eigenvalues j| ^ k) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) habs
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) δ hδ
          refine ⟨N, fun k hk ↦ ?_⟩
          have hk' := hN k hk
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (abs_nonneg _) _)] at hk'
          simpa only [hj, ↓reduceIte, ← RCLike.ofReal_pow, RCLike.norm_ofReal, abs_pow] using hk'
      choose N hN using hmode
      refine ⟨Finset.univ.sup N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), l2_opNorm_diagonal,
        pi_norm_lt_iff hδ]
      exact fun j ↦ hN j k ((Finset.le_sup (Finset.mem_univ j)).trans hk)
    refine hdiag_lim.congr fun k ↦ ?_
    rw [landweberErrorMatrix_pow_eq_conjStarAlgAut, kerProjMatrix, ← map_sub]
    have hdiag_sub :
        (diagonal fun j ↦ (((1 - β * (hH.eigenvalues j + 0)) ^ k : ℝ) : 𝕜)) -
          (diagonal fun j ↦ if hH.eigenvalues j = 0 then (1 : 𝕜) else 0) =
        diagonal fun j ↦ if hH.eigenvalues j = 0 then (0 : 𝕜)
          else (((1 - β * hH.eigenvalues j) ^ k : ℝ) : 𝕜) := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · by_cases hi : hH.eigenvalues i = 0 <;> simp [hi]
      · simp [hij]
    rw [hdiag_sub, conjStarAlgAut_apply, ← coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa only [zero_mul] using hnorm_op_lim.mul_const ‖WithLp.toLp 2 (f₀ - T.pinv *ᵥ g)‖)
  rw [hdiff_eq k]
  exact norm_toLp_mulVec_le _ _

open scoped Matrix.Norms.L2Operator in
/-- Coordinatewise convergence of undamped matrix Landweber iteration for `0 < β`,
`β * ‖Tᴴ * T‖ < 2` toward
`T.pinv *ᵥ g + (LinearMap.ker T.toEuclideanLin).starProjection (WithLp.toLp 2 f₀)`. -/
theorem tendsto_landweberIter (T : Matrix m n 𝕜) (g : m → 𝕜) {β : ℝ} (hβ : 0 < β)
    (hstep : β * ‖Tᴴ * T‖ < 2) (f₀ : n → 𝕜) :
    Tendsto (T.landweberIter g β f₀) atTop
      (𝓝 (T.pinv *ᵥ g +
        ((LinearMap.ker T.toEuclideanLin).starProjection (WithLp.toLp 2 f₀)).ofLp)) :=
  ((PiLp.continuous_ofLp 2 (fun _ : n ↦ 𝕜)).tendsto _).comp
    (T.tendsto_toLp_landweberIter g hβ hstep f₀)

open scoped Matrix.Norms.L2Operator in
/-- When the initialization `f₀` is orthogonal to `ker T` (in particular, `f₀ = 0`), undamped
Landweber iteration converges to the minimum-norm least-squares solution `T.pinv *ᵥ g`. -/
theorem tendsto_landweberIter_eq_pinv_of_mem_orthogonal (T : Matrix m n 𝕜) (g : m → 𝕜) {β : ℝ}
    (hβ : 0 < β) (hstep : β * ‖Tᴴ * T‖ < 2) {f₀ : n → 𝕜}
    (hf₀ : WithLp.toLp 2 f₀ ∈ (LinearMap.ker T.toEuclideanLin)ᗮ) :
    Tendsto (T.landweberIter g β f₀) atTop (𝓝 (T.pinv *ᵥ g)) := by
  have hproj : ((LinearMap.ker T.toEuclideanLin).starProjection (WithLp.toLp 2 f₀)).ofLp = 0 := by
    rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr hf₀]
    rfl
  simpa [hproj] using T.tendsto_landweberIter g hβ hstep f₀

open scoped Matrix.Norms.L2Operator in
/-- Consistent-data convergence of undamped matrix Landweber iteration: when `g = T *ᵥ F`,
`T.landweberIter (T *ᵥ F) β f₀` converges to
`F + ((LinearMap.ker T.toEuclideanLin).starProjection (WithLp.toLp 2 (f₀ - F))).ofLp`. -/
theorem tendsto_landweberIter_of_mulVec_eq (T : Matrix m n 𝕜) (F f₀ : n → 𝕜) {β : ℝ}
    (hβ : 0 < β) (hstep : β * ‖Tᴴ * T‖ < 2) :
    Tendsto (T.landweberIter (T *ᵥ F) β f₀) atTop
      (𝓝 (F + ((LinearMap.ker T.toEuclideanLin).starProjection
        (WithLp.toLp 2 (f₀ - F))).ofLp)) := by
  classical
  let K := LinearMap.ker T.toEuclideanLin
  have hdiff : WithLp.toLp 2 (T.pinv *ᵥ (T *ᵥ F)) - WithLp.toLp 2 F =
      -(K.starProjection (WithLp.toLp 2 F)) := by
    have hker : WithLp.toLp 2 (T.pinv *ᵥ (T *ᵥ F)) ∈ Kᗮ :=
      T.pinv_mulVec_mem_orthogonal_ker (T *ᵥ F)
    have hrem : WithLp.toLp 2 F - WithLp.toLp 2 (T.pinv *ᵥ (T *ᵥ F)) ∈ K := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      apply (WithLp.ofLp_injective 2)
      change T *ᵥ F = T *ᵥ (T.pinv *ᵥ (T *ᵥ F))
      rw [mulVec_mulVec, mulVec_mulVec, mul_pinv_mul_self]
    have hsplit : WithLp.toLp 2 F =
        WithLp.toLp 2 (T.pinv *ᵥ (T *ᵥ F)) +
          (WithLp.toLp 2 F - WithLp.toLp 2 (T.pinv *ᵥ (T *ᵥ F))) := by abel
    have hp : K.starProjection (WithLp.toLp 2 F) =
        WithLp.toLp 2 F - WithLp.toLp 2 (T.pinv *ᵥ (T *ᵥ F)) := by
      conv_lhs => rw [hsplit]
      rw [map_add, (Submodule.starProjection_apply_eq_zero_iff K).mpr hker, zero_add,
        Submodule.starProjection_eq_self_iff.mpr hrem]
    rw [hp]; abel
  have heq_lim : T.pinv *ᵥ (T *ᵥ F) + (K.starProjection (WithLp.toLp 2 f₀)).ofLp =
      F + (K.starProjection (WithLp.toLp 2 (f₀ - F))).ofLp := by
    apply (WithLp.toLp_injective 2)
    change WithLp.toLp 2 (T.pinv *ᵥ (T *ᵥ F)) + K.starProjection (WithLp.toLp 2 f₀) =
      WithLp.toLp 2 F + K.starProjection (WithLp.toLp 2 f₀ - WithLp.toLp 2 F)
    rw [map_sub, ← neg_add_eq_sub, hdiff.symm]; abel
  rw [← heq_lim]
  exact T.tendsto_landweberIter (T *ᵥ F) hβ hstep f₀

end SpectralConvergence

section HilbertBridge

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- For `𝕜 = ℝ` and unit step size `β = 1`, `Matrix.landweberStep` coincides with
`ContinuousLinearMap.landweberStep` on the induced Euclidean continuous linear operator. -/
theorem toLp_landweberStep_one_eq (T : Matrix m n ℝ) (g : m → ℝ) (f : n → ℝ) :
    WithLp.toLp 2 (T.landweberStep g 1 f) =
      (LinearMap.toContinuousLinearMap T.toEuclideanLin).landweberStep 0 (WithLp.toLp 2 g)
        (WithLp.toLp 2 f) := by
  classical
  rw [ContinuousLinearMap.landweberStep_def, zero_add,
    ← LinearMap.adjoint_toContinuousLinearMap, ← toEuclideanLin_conjTranspose_eq_adjoint]
  apply (WithLp.ofLp_injective 2)
  ext i
  simp [landweberStep_apply, LinearMap.coe_toContinuousLinearMap', toLpLin_apply]

/-- For `𝕜 = ℝ` and unit step size `β = 1`, `Matrix.landweberIter` coincides at every step `k`
with `ContinuousLinearMap.landweberIter` on the induced Euclidean continuous linear operator. -/
theorem toLp_landweberIter_one_eq (T : Matrix m n ℝ) (g : m → ℝ) (f₀ : n → ℝ) (k : ℕ) :
    WithLp.toLp 2 (T.landweberIter g 1 f₀ k) =
      (LinearMap.toContinuousLinearMap T.toEuclideanLin).landweberIter 0 (WithLp.toLp 2 g)
        (WithLp.toLp 2 f₀) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [landweberIter_succ, ContinuousLinearMap.landweberIter_succ, ← ih,
      toLp_landweberStep_one_eq]

end HilbertBridge

/-! ### 3. Rank-Deficient Convergence and Step-Size Sharpness Witnesses -/

section Witnesses

/-- Rank-deficient `Fin 2` witness distinguishing undamped null-space persistence from
Tikhonov-damped null-space suppression on `P = diag(1, 0)` with `g = ![1, 0]` and `f₀ = ![0, c]`. -/
theorem landweber_fin_two_rank_one_witness (c : ℝ) :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let g : Fin 2 → ℝ := ![1, 0]
    let f₀ : Fin 2 → ℝ := ![0, c]
    (∀ k : ℕ, P.landweberIter g 1 f₀ (k + 1) = ![1, c]) ∧
      Tendsto (P.landweberIter g 1 f₀) atTop (𝓝 ![1, c]) ∧
      (∀ k : ℕ, P.landweberDampedIter g 1 (1 / 2) f₀ k =
        ![(2 / 3 : ℝ) * (1 - (-1 / 2 : ℝ) ^ k), (1 / 2 : ℝ) ^ k * c]) ∧
      Tendsto (P.landweberDampedIter g 1 (1 / 2) f₀) atTop (𝓝 ![(2 / 3 : ℝ), 0]) := by
  intro P g f₀
  have hstep1 : ∀ x : Fin 2 → ℝ, P.landweberStep g 1 x = ![1, x 1] := fun x ↦ by
    ext i
    fin_cases i <;> simp [P, g, landweberStep_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hiter1 : ∀ k : ℕ, P.landweberIter g 1 f₀ (k + 1) = ![1, c] := fun k ↦ by
    cases k with
    | zero => rw [landweberIter_succ, landweberIter_zero, hstep1]; rfl
    | succ k =>
      rw [landweberIter_succ, hstep1]; ext i; fin_cases i
      · simp
      · induction k with
        | zero => simp [P, g, f₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        | succ k ih => rw [landweberIter_succ, hstep1]; simpa using ih
  have hlim1 : Tendsto (P.landweberIter g 1 f₀) atTop (𝓝 ![1, c]) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [hiter1]
    exact tendsto_const_nhds
  have hstep_d : ∀ x : Fin 2 → ℝ,
      P.landweberDampedStep g 1 (1 / 2) x = ![1 - (1 / 2 : ℝ) * x 0, (1 / 2 : ℝ) * x 1] := by
    intro x
    ext i
    fin_cases i
    · change P.landweberDampedStep g 1 (1 / 2) x 0 = 1 - (1 / 2 : ℝ) * x 0
      simp [-mul_eq_mul_right_iff, landweberDampedStep_apply, P, g, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      ring
    · change P.landweberDampedStep g 1 (1 / 2) x 1 = (1 / 2 : ℝ) * x 1
      simp [-mul_eq_mul_right_iff, landweberDampedStep_apply, P, g, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      ring
  have hiter_d : ∀ k : ℕ, P.landweberDampedIter g 1 (1 / 2) f₀ k =
      ![(2 / 3 : ℝ) * (1 - (-1 / 2 : ℝ) ^ k), (1 / 2 : ℝ) ^ k * c] := fun k ↦ by
    induction k with
    | zero => ext i; fin_cases i <;> simp [f₀]
    | succ k ih =>
      rw [landweberDampedIter_succ, ih, hstep_d]
      ext i
      fin_cases i <;> · simp; ring
  have hlim_d : Tendsto (P.landweberDampedIter g 1 (1 / 2) f₀) atTop (𝓝 ![(2 / 3 : ℝ), 0]) := by
    have h0 : (fun k ↦ P.landweberDampedIter g 1 (1 / 2) f₀ k 0) =
        fun k ↦ (2 / 3 : ℝ) * (1 - (-1 / 2 : ℝ) ^ k) := funext fun k ↦ by rw [hiter_d]; rfl
    have h1 : (fun k ↦ P.landweberDampedIter g 1 (1 / 2) f₀ k 1) =
        fun k ↦ (1 / 2 : ℝ) ^ k * c := funext fun k ↦ by rw [hiter_d]; rfl
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · change Tendsto (fun k ↦ P.landweberDampedIter g 1 (1 / 2) f₀ k 0) atTop (𝓝 (2 / 3 : ℝ))
      rw [h0]
      have hp : Tendsto (fun k : ℕ ↦ (-1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa [Real.norm_eq_abs, abs_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).const_mul (2 / 3 : ℝ)
    · change Tendsto (fun k ↦ P.landweberDampedIter g 1 (1 / 2) f₀ k 1) atTop (𝓝 0)
      rw [h1]
      have hp : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using hp.mul_const c
  exact ⟨hiter1, hlim1, hiter_d, hlim_d⟩

open scoped Matrix.Norms.L2Operator in
/-- Sharpness witness for `β * ‖Tᴴ * T‖ < 2` on `1 : Matrix (Fin 2) (Fin 2) ℝ`:
since `‖1ᴴ * 1‖ = 1`, taking `β = 3 > 2` gives exponential divergence `‖(·)‖ = 2^k → ∞`. -/
theorem landweber_fin_two_step_sharpness :
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    2 < (3 : ℝ) * ‖I₂ᴴ * I₂‖ ∧
      (∀ k : ℕ, I₂.landweberIter 0 3 ![1, 0] k = ![(-2 : ℝ) ^ k, 0]) ∧
      Tendsto (fun k : ℕ ↦ ‖WithLp.toLp 2 (I₂.landweberIter 0 3 ![1, 0] k)‖) atTop atTop := by
  intro I₂
  have hnorm_I : ‖I₂ᴴ * I₂‖ = 1 := by
    rw [conjTranspose_one, Matrix.mul_one, ← Matrix.diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_const (ι := Fin 2) (1 : ℝ)).trans norm_one
  have hstep_gt : 2 < (3 : ℝ) * ‖I₂ᴴ * I₂‖ := by rw [hnorm_I]; norm_num
  have hiter : ∀ k : ℕ, I₂.landweberIter 0 3 ![1, 0] k = ![(-2 : ℝ) ^ k, 0] := fun k ↦ by
    induction k with
    | zero => ext i; fin_cases i <;> simp
    | succ k ih =>
      rw [landweberIter_succ, ih]; ext i; fin_cases i
      · simp [I₂]; ring
      · simp [I₂]
  have hnorm_eq : ∀ k : ℕ,
      ‖WithLp.toLp 2 (I₂.landweberIter 0 3 ![1, 0] k)‖ = (2 : ℝ) ^ k := fun k ↦ by
    rw [hiter, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.norm_eq_abs, sq_abs]
    rw [← pow_mul, mul_comm k 2, pow_mul, neg_sq, ← pow_mul, mul_comm 2 k, pow_mul,
      Real.sqrt_sq (by positivity)]
  refine ⟨hstep_gt, hiter, ?_⟩
  simp_rw [hnorm_eq]
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

end Witnesses

end Matrix
