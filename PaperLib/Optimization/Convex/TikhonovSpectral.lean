module

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral and Variational Theory of Frobenius-Norm Tikhonov Regularization

Variational and spectral theory of left-multiplication Frobenius-norm Tikhonov regularization
over `ℂ` (and `RCLike`):

1. **Left-multiplication Tikhonov regularization**: objective
   `PaperLib.Optimization.frobeniusTikhonovLeftObj`, closed-form solution
   `PaperLib.Optimization.frobeniusTikhonovLeftSol`, positive definiteness and invertibility of
   `Aᴴ * A + λ I` (`0 < λ`), completing-the-square identity
   `PaperLib.Optimization.frobeniusTikhonovLeftObj_eq_add`, and unique global optimality on
   `Set.univ`.
2. **Spectral norm formula, monotonicity, upper bound, and pseudoinverse limit**: spectral formula
   `PaperLib.Optimization.frobeniusTikhonovLeftSol_norm_sq_eq_spectral_sum`, trace diagonal identity
   `PaperLib.Optimization.spectralWeight_eq_re_diag`, continuity, antitonicity, and strict
   antitonicity
   (`Aᴴ * W ≠ 0`) on `Set.Ioi 0`, explicit upper bound
   `PaperLib.Optimization.frobeniusTikhonovLeftSol_norm_sq_le_of_upperBound`, spectral formula
   `PaperLib.Optimization.pinv_eq_spectral` for `Matrix.pinv`, and zero-regularization limit
   `PaperLib.Optimization.tendsto_frobeniusTikhonovLeftSol_norm_sq_nhdsWithin_zero`.

## Main declarations

- `PaperLib.Optimization.frobeniusTikhonovLeftObj`,
  `PaperLib.Optimization.frobeniusTikhonovLeftObj_def`,
  `PaperLib.Optimization.frobeniusTikhonovLeftObj_zero_param`,
  `PaperLib.Optimization.frobeniusTikhonovLeftObj_at_zero`,
  `PaperLib.Optimization.frobeniusTikhonovLeftObj_zero_left`,
  `PaperLib.Optimization.frobeniusTikhonovLeftObj_nonneg`.
- `PaperLib.Optimization.frobeniusTikhonovLeftSol`,
  `PaperLib.Optimization.frobeniusTikhonovLeftSol_def`,
  `PaperLib.Optimization.frobeniusTikhonovLeftSol_zero_left`,
  `PaperLib.Optimization.frobeniusTikhonovLeftSol_zero_right`,
  `PaperLib.Optimization.frobeniusTikhonovLeftSol_zero_param`.
- `PaperLib.Optimization.posDef_conjTranspose_mul_add_smul_one`,
  `PaperLib.Optimization.isUnit_conjTranspose_mul_add_smul_one`,
  `PaperLib.Optimization.stationary_eq_frobeniusTikhonovLeftSol`,
  `PaperLib.Optimization.frobeniusTikhonovLeftObj_eq_add`,
  `PaperLib.Optimization.frobeniusTikhonovLeftObj_sub_sol`,
  `PaperLib.Optimization.isMinOn_univ_frobeniusTikhonovLeftSol`,
  `PaperLib.Optimization.eq_frobeniusTikhonovLeftSol_of_isMinOn`,
  `PaperLib.Optimization.isMinOn_univ_frobeniusTikhonovLeftObj_iff`.
- `PaperLib.Optimization.spectralWeight_eq_re_diag`,
  `PaperLib.Optimization.frobeniusTikhonovLeftSol_norm_sq_eq_spectral_sum`,
  `PaperLib.Optimization.frobeniusTikhonovLeftSol_norm_sq_eq_spectral_sum_re`,
  `PaperLib.Optimization.continuousOn_frobeniusTikhonovLeftSol_norm_sq`,
  `PaperLib.Optimization.antitoneOn_frobeniusTikhonovLeftSol_norm_sq`,
  `PaperLib.Optimization.strictAntiOn_frobeniusTikhonovLeftSol_norm_sq`,
  `PaperLib.Optimization.frobeniusTikhonovLeftSol_norm_sq_le_div_sq`,
  `PaperLib.Optimization.frobeniusTikhonovLeftSol_norm_sq_le_of_upperBound`,
  `PaperLib.Optimization.spectralCoeff_eq_zero_of_eigenvalue_eq_zero`,
  `PaperLib.Optimization.pinv_eq_spectral`,
  `PaperLib.Optimization.pinv_mul_norm_sq_eq_spectral_sum`,
  `PaperLib.Optimization.tendsto_frobeniusTikhonovLeftSol_norm_sq_nhdsWithin_zero`,
  `PaperLib.Optimization.frobeniusTikhonovLeftSol_norm_sq_le_pinv_mul`.

## References

* Meng Hua, Chenghong Bian, Haotian Wu, Deniz Gündüz, *Realizing Fully-Connected Layers Over the
  Air via Reconfigurable Intelligent Surfaces*, arXiv:2505.01170 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib.Optimization

open Filter Matrix Set
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix
  Matrix.Norms.Frobenius Topology

/-! ### Private Frobenius, Unitary, and Spectral Helpers -/

section PrivateHelpers

private lemma unitary_mul_conjTranspose {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) : (U : Matrix m m ℂ) * (U : Matrix m m ℂ)ᴴ = 1 := by
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self U

private lemma conjTranspose_mul_unitary {m : Type*} [Fintype m] [DecidableEq m]
    (U : Matrix.unitaryGroup m ℂ) : (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 := by
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self U

private lemma hermitian_spectral_eq {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.IsHermitian) :
    M = (hM.eigenvectorUnitary : Matrix m m ℂ) *
      Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) *
      (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
  have h := hM.spectral_theorem
  rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at h

private lemma hermitian_conjStarAlgAut_star_eq {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix m m ℂ)ᴴ * M * (hM.eigenvectorUnitary : Matrix m m ℂ) =
      Matrix.diagonal (fun i => (hM.eigenvalues i : ℂ)) := by
  have h := hM.conjStarAlgAut_star_eigenvectorUnitary
  rwa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] at h

private lemma frobenius_norm_sq_unitary_mul {p q : Type*} [Fintype p] [DecidableEq p] [Fintype q]
    (U : Matrix.unitaryGroup p ℂ) (M : Matrix p q ℂ) : ‖(U : Matrix p p ℂ) * M‖ ^ 2 = ‖M‖ ^ 2 := by
  have hsq (B : Matrix p q ℂ) : ((‖B‖ ^ 2 : ℝ) : ℂ) = (Bᴴ * B).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  apply Complex.ofReal_injective; rw [hsq, hsq]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (U : Matrix p p ℂ), conjTranspose_mul_unitary U, Matrix.one_mul]

private lemma frobenius_norm_sq_unitary_diagonal_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] (U : Matrix.unitaryGroup m ℂ) (d : m → ℝ) (C : Matrix m n ℂ) :
    ‖(U : Matrix m m ℂ) * (Matrix.diagonal (fun i => (d i : ℂ)) * C)‖ ^ 2 =
      ∑ i : m, d i ^ 2 * ∑ j : n, ‖C i j‖ ^ 2 := by
  rw [frobenius_norm_sq_unitary_mul, Matrix.frobenius_norm_sq_eq_sum_normSq]
  simp only [Complex.normSq_eq_norm_sq, Matrix.mul_apply, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  · intro k _ hki; simp [hki.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma spectral_sum_div_le {m : Type*} (s : Finset m) (w σ₁ σ₂ : m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : ∀ i ∈ s, 0 < σ₁ i) (hσ : ∀ i ∈ s, σ₁ i ≤ σ₂ i) :
    ∑ i ∈ s, w i / σ₂ i ^ 2 ≤ ∑ i ∈ s, w i / σ₁ i ^ 2 := by
  refine Finset.sum_le_sum fun i hi => ?_
  have hp := hpos i hi
  have hden : σ₁ i ^ 2 ≤ σ₂ i ^ 2 := by have := hσ i hi; gcongr
  exact div_le_div_of_nonneg_left (hw i) (sq_pos_of_pos hp) hden

end PrivateHelpers

/-! ### 1. Left-Multiplication Frobenius Tikhonov Regularization -/

section LeftTikhonov

/-- Left-multiplication Frobenius-norm Tikhonov objective `‖A * X - W‖_F^2 + lam * ‖X‖_F^2`. -/
noncomputable def frobeniusTikhonovLeftObj {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) (lam : ℝ) (X : Matrix m n ℂ) : ℝ :=
  ‖A * X - W‖ ^ 2 + lam * ‖X‖ ^ 2

/-- Definitional formula for `PaperLib.Optimization.frobeniusTikhonovLeftObj`. -/
theorem frobeniusTikhonovLeftObj_def {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) (lam : ℝ) (X : Matrix m n ℂ) :
    frobeniusTikhonovLeftObj A W lam X = ‖A * X - W‖ ^ 2 + lam * ‖X‖ ^ 2 := by rfl

/-- Evaluating `PaperLib.Optimization.frobeniusTikhonovLeftObj` at `lam = 0` gives `‖A * X -
W‖_F^2`. -/
@[simp, grind =]
theorem frobeniusTikhonovLeftObj_zero_param {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) (X : Matrix m n ℂ) :
    frobeniusTikhonovLeftObj A W 0 X = ‖A * X - W‖ ^ 2 := by simp [frobeniusTikhonovLeftObj]

/-- Evaluating `PaperLib.Optimization.frobeniusTikhonovLeftObj` at `X = 0` gives `‖W‖_F^2`. -/
@[simp, grind =]
theorem frobeniusTikhonovLeftObj_at_zero {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) (lam : ℝ) :
    frobeniusTikhonovLeftObj A W lam 0 = ‖W‖ ^ 2 := by simp [frobeniusTikhonovLeftObj]

/-- Evaluating `PaperLib.Optimization.frobeniusTikhonovLeftObj` at `A = 0` gives
`‖W‖_F^2 + lam * ‖X‖_F^2`. -/
@[simp, grind =]
theorem frobeniusTikhonovLeftObj_zero_left {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    (W : Matrix p n ℂ) (lam : ℝ) (X : Matrix m n ℂ) :
    frobeniusTikhonovLeftObj (0 : Matrix p m ℂ) W lam X = ‖W‖ ^ 2 + lam * ‖X‖ ^ 2 := by
  simp [frobeniusTikhonovLeftObj]

/-- For `0 ≤ lam`, `PaperLib.Optimization.frobeniusTikhonovLeftObj` is nonnegative. -/
theorem frobeniusTikhonovLeftObj_nonneg {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {lam : ℝ} (hlam : 0 ≤ lam) (X : Matrix m n ℂ) :
    0 ≤ frobeniusTikhonovLeftObj A W lam X := by rw [frobeniusTikhonovLeftObj_def]; positivity

/-- Closed-form left-multiplication Tikhonov regularized matrix
`(Aᴴ * A + (lam : ℂ) • (1 : Matrix m m ℂ))⁻¹ * Aᴴ * W`. -/
noncomputable def frobeniusTikhonovLeftSol {p m n : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) (lam : ℝ) : Matrix m n ℂ :=
  (Aᴴ * A + (lam : ℂ) • (1 : Matrix m m ℂ))⁻¹ * Aᴴ * W

/-- Definitional formula for `PaperLib.Optimization.frobeniusTikhonovLeftSol`. -/
theorem frobeniusTikhonovLeftSol_def {p m n : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) (lam : ℝ) :
    frobeniusTikhonovLeftSol A W lam =
      (Aᴴ * A + (lam : ℂ) • (1 : Matrix m m ℂ))⁻¹ * Aᴴ * W := by rfl

/-- The left Tikhonov solution at `A = 0` is zero. -/
@[simp, grind =]
theorem frobeniusTikhonovLeftSol_zero_left {p m n : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (W : Matrix p n ℂ) (lam : ℝ) :
    frobeniusTikhonovLeftSol (0 : Matrix p m ℂ) W lam = 0 := by simp [frobeniusTikhonovLeftSol]

/-- The left Tikhonov solution at `W = 0` is zero. -/
@[simp, grind =]
theorem frobeniusTikhonovLeftSol_zero_right {p m n : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (A : Matrix p m ℂ) (lam : ℝ) :
    frobeniusTikhonovLeftSol A (0 : Matrix p n ℂ) lam = 0 := by simp [frobeniusTikhonovLeftSol]

/-- Evaluating `PaperLib.Optimization.frobeniusTikhonovLeftSol` at `lam = 0` gives `(Aᴴ * A)⁻¹ * Aᴴ
* W`. -/
@[simp, grind =]
theorem frobeniusTikhonovLeftSol_zero_param {p m n : Type*} [Fintype p] [Fintype m] [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) :
    frobeniusTikhonovLeftSol A W 0 = (Aᴴ * A)⁻¹ * Aᴴ * W := by simp [frobeniusTikhonovLeftSol]

/-- For `0 < lam`, `Aᴴ * A + (lam : 𝕜) • (1 : Matrix m m 𝕜)` is Hermitian positive definite. -/
theorem posDef_conjTranspose_mul_add_smul_one {𝕜 p m : Type*} [RCLike 𝕜]
    [Fintype p] [DecidableEq m] (A : Matrix p m 𝕜) {lam : ℝ} (hlam : 0 < lam) :
    (Aᴴ * A + (lam : 𝕜) • (1 : Matrix m m 𝕜)).PosDef :=
  Matrix.PosDef.posSemidef_add (Matrix.posSemidef_conjTranspose_mul_self A)
    (Matrix.PosDef.one.smul (by exact_mod_cast hlam : (0 : 𝕜) < (lam : 𝕜)))

/-- For `0 < lam`, `Aᴴ * A + (lam : 𝕜) • (1 : Matrix m m 𝕜)` is nonsingular (`IsUnit`). -/
theorem isUnit_conjTranspose_mul_add_smul_one {𝕜 p m : Type*} [RCLike 𝕜]
    [Fintype p] [Fintype m] [DecidableEq m] (A : Matrix p m 𝕜) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (Aᴴ * A + (lam : 𝕜) • (1 : Matrix m m 𝕜)) :=
  (posDef_conjTranspose_mul_add_smul_one A hlam).isUnit

/-- First-order normal equation `(Aᴴ * A + (lam : ℂ) • 1) * frobeniusTikhonovLeftSol A W lam =
Aᴴ * W` for `0 < lam`. -/
theorem stationary_eq_frobeniusTikhonovLeftSol {p m n : Type*} [Fintype p] [Fintype m]
    [DecidableEq m] (A : Matrix p m ℂ) (W : Matrix p n ℂ) {lam : ℝ} (hlam : 0 < lam) :
    (Aᴴ * A + (lam : ℂ) • (1 : Matrix m m ℂ)) * frobeniusTikhonovLeftSol A W lam = Aᴴ * W := by
  have hdet : IsUnit (Aᴴ * A + (lam : ℂ) • (1 : Matrix m m ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_conjTranspose_mul_add_smul_one A hlam)
  rw [frobeniusTikhonovLeftSol_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Exact completing-the-square expansion of `PaperLib.Optimization.frobeniusTikhonovLeftObj` around
any
reference matrix `X₀ : Matrix m n ℂ`. -/
theorem frobeniusTikhonovLeftObj_eq_add {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix p m ℂ) (W : Matrix p n ℂ) (lam : ℝ) (X₀ X : Matrix m n ℂ) :
    frobeniusTikhonovLeftObj A W lam X =
      frobeniusTikhonovLeftObj A W lam X₀ +
        2 * RCLike.re
          (⟪X - X₀, (Aᴴ * A + (lam : ℂ) • (1 : Matrix m m ℂ)) * X₀ - Aᴴ * W⟫_ℂ) +
        (‖A * (X - X₀)‖ ^ 2 + lam * ‖X - X₀‖ ^ 2) := by
  set D := X - X₀
  have hX : X = X₀ + D := (add_sub_cancel X₀ X).symm
  have h1 : ‖A * X - W‖ ^ 2 =
      ‖A * X₀ - W‖ ^ 2 + 2 * RCLike.re ⟪A * X₀ - W, A * D⟫_ℂ + ‖A * D‖ ^ 2 := by
    have hsplit : A * X - W = (A * X₀ - W) + A * D := by rw [hX, Matrix.mul_add]; abel
    rw [hsplit, norm_add_sq (𝕜 := ℂ)]
  have h2 : ‖X‖ ^ 2 = ‖X₀‖ ^ 2 + 2 * RCLike.re ⟪X₀, D⟫_ℂ + ‖D‖ ^ 2 := by
    conv_lhs => rw [hX]; exact norm_add_sq (𝕜 := ℂ) X₀ D
  have hre1 : RCLike.re ⟪A * X₀ - W, A * D⟫_ℂ = RCLike.re ⟪D, Aᴴ * A * X₀ - Aᴴ * W⟫_ℂ := by
    rw [inner_re_symm, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_assoc]
  have hre2 : lam * RCLike.re ⟪X₀, D⟫_ℂ =
      RCLike.re ⟪D, ((lam : ℂ) • (1 : Matrix m m ℂ)) * X₀⟫_ℂ := by
    rw [inner_re_symm, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    exact (Complex.re_ofReal_mul lam _).symm
  have hre : RCLike.re ⟪D, Aᴴ * A * X₀ - Aᴴ * W⟫_ℂ +
      RCLike.re ⟪D, ((lam : ℂ) • (1 : Matrix m m ℂ)) * X₀⟫_ℂ =
      RCLike.re ⟪D, (Aᴴ * A + (lam : ℂ) • (1 : Matrix m m ℂ)) * X₀ - Aᴴ * W⟫_ℂ := by
    rw [← map_add, ← inner_add_right, Matrix.add_mul]; congr 2; abel
  rw [frobeniusTikhonovLeftObj_def, frobeniusTikhonovLeftObj_def, h1, h2, hre1]; linarith

/-- Exact quadratic excess identity around `PaperLib.Optimization.frobeniusTikhonovLeftSol` for
`0 < lam`. -/
theorem frobeniusTikhonovLeftObj_sub_sol {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix p m ℂ) (W : Matrix p n ℂ) {lam : ℝ} (hlam : 0 < lam)
    (X : Matrix m n ℂ) :
    frobeniusTikhonovLeftObj A W lam X -
        frobeniusTikhonovLeftObj A W lam (frobeniusTikhonovLeftSol A W lam) =
      ‖A * (X - frobeniusTikhonovLeftSol A W lam)‖ ^ 2 +
        lam * ‖X - frobeniusTikhonovLeftSol A W lam‖ ^ 2 := by
  rw [frobeniusTikhonovLeftObj_eq_add A W lam (frobeniusTikhonovLeftSol A W lam) X,
    stationary_eq_frobeniusTikhonovLeftSol A W hlam, sub_self, inner_zero_right, map_zero,
    mul_zero, add_zero]
  ring

/-- Global unconstrained optimality of `PaperLib.Optimization.frobeniusTikhonovLeftSol` on
`Set.univ`
for `0 < lam`. -/
theorem isMinOn_univ_frobeniusTikhonovLeftSol {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix p m ℂ) (W : Matrix p n ℂ) {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (frobeniusTikhonovLeftObj A W lam) Set.univ (frobeniusTikhonovLeftSol A W lam) := by
  intro X _
  have hexcess := frobeniusTikhonovLeftObj_sub_sol A W hlam X
  have hnn : 0 ≤ ‖A * (X - frobeniusTikhonovLeftSol A W lam)‖ ^ 2 +
      lam * ‖X - frobeniusTikhonovLeftSol A W lam‖ ^ 2 := by positivity
  exact sub_nonneg.mp (hexcess ▸ hnn)

/-- Uniqueness of the global unconstrained minimizer of
`PaperLib.Optimization.frobeniusTikhonovLeftObj`
for `0 < lam`. -/
theorem eq_frobeniusTikhonovLeftSol_of_isMinOn {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]
    [DecidableEq m] (A : Matrix p m ℂ) (W : Matrix p n ℂ) {lam : ℝ} (hlam : 0 < lam)
    {X : Matrix m n ℂ} (hmin : IsMinOn (frobeniusTikhonovLeftObj A W lam) Set.univ X) :
    X = frobeniusTikhonovLeftSol A W lam := by
  have hle : frobeniusTikhonovLeftObj A W lam X ≤
      frobeniusTikhonovLeftObj A W lam (frobeniusTikhonovLeftSol A W lam) := hmin (Set.mem_univ _)
  have hle0 : ‖A * (X - frobeniusTikhonovLeftSol A W lam)‖ ^ 2 +
      lam * ‖X - frobeniusTikhonovLeftSol A W lam‖ ^ 2 ≤ 0 :=
    (frobeniusTikhonovLeftObj_sub_sol A W hlam X) ▸ sub_nonpos.mpr hle
  have h1 : 0 ≤ ‖A * (X - frobeniusTikhonovLeftSol A W lam)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖X - frobeniusTikhonovLeftSol A W lam‖ ^ 2 := sq_nonneg _
  have hsq : ‖X - frobeniusTikhonovLeftSol A W lam‖ ^ 2 = 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Characterization of unconstrained global minimizers of
`PaperLib.Optimization.frobeniusTikhonovLeftObj`
for `0 < lam`. -/
theorem isMinOn_univ_frobeniusTikhonovLeftObj_iff {p m n : Type*} [Fintype p] [Fintype m]
    [Fintype n] [DecidableEq m] (A : Matrix p m ℂ) (W : Matrix p n ℂ) {lam : ℝ} (hlam : 0 < lam)
    (X : Matrix m n ℂ) :
    IsMinOn (frobeniusTikhonovLeftObj A W lam) Set.univ X ↔
      X = frobeniusTikhonovLeftSol A W lam :=
  ⟨eq_frobeniusTikhonovLeftSol_of_isMinOn A W hlam,
    fun h => h ▸ isMinOn_univ_frobeniusTikhonovLeftSol A W hlam⟩

end LeftTikhonov

/-! ### 2. Spectral Norm Formula, Monotonicity, Upper Bound, and Pseudoinverse Limit -/

section SpectralAndLimit

variable {p m n : Type*} [Fintype p] [Fintype m] [Fintype n]

private lemma inv_conjTranspose_mul_add_smul_one_eq [DecidableEq m]
    (A : Matrix p m ℂ) {lam : ℝ} (hlam : 0 < lam) :
    let U : Matrix m m ℂ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
    let σ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues
    (Aᴴ * A + (lam : ℂ) • (1 : Matrix m m ℂ))⁻¹ =
      U * Matrix.diagonal (fun i => (((σ i + lam : ℝ) : ℂ))⁻¹) * Uᴴ := by
  intro U σ
  have hU_mul := unitary_mul_conjTranspose
    (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
  have hU_mul' := conjTranspose_mul_unitary
    (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
  have hshift : Aᴴ * A + (lam : ℂ) • (1 : Matrix m m ℂ) =
      U * Matrix.diagonal (fun i => ((σ i + lam : ℝ) : ℂ)) * Uᴴ := by
    rw [hermitian_spectral_eq (Matrix.isHermitian_conjTranspose_mul_self A)]
    have hdiag : Matrix.diagonal (fun i => ((σ i + lam : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => (σ i : ℂ)) + (lam : ℂ) • (1 : Matrix m m ℂ) := by
      ext i j; rcases eq_or_ne i j with rfl | hij
      · simp [Complex.ofReal_add]
      · simp [hij]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hU_mul]
  refine Matrix.inv_eq_right_inv ?_
  rw [hshift]
  set D₁ : Matrix m m ℂ := Matrix.diagonal (fun i => ((σ i + lam : ℝ) : ℂ))
  set D₂ : Matrix m m ℂ := Matrix.diagonal (fun i => (((σ i + lam : ℝ) : ℂ))⁻¹)
  have hassoc : (U * D₁ * Uᴴ) * (U * D₂ * Uᴴ) = U * (D₁ * D₂) * Uᴴ := by
    rw [Matrix.mul_assoc (U * D₁) Uᴴ ((U * D₂) * Uᴴ), ← Matrix.mul_assoc Uᴴ (U * D₂) Uᴴ,
      ← Matrix.mul_assoc Uᴴ U D₂, hU_mul', Matrix.one_mul,
      ← Matrix.mul_assoc (U * D₁) D₂ Uᴴ, Matrix.mul_assoc U D₁ D₂]
  rw [hassoc, Matrix.diagonal_mul_diagonal]
  have hdiag1 : Matrix.diagonal
      (fun i => ((σ i + lam : ℝ) : ℂ) * (((σ i + lam : ℝ) : ℂ))⁻¹) = (1 : Matrix m m ℂ) := by
    rw [← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i => mul_inv_cancel₀ ?_)
    have hpos : 0 < σ i + lam :=
      add_pos_of_nonneg_of_pos (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A i) hlam
    exact_mod_cast hpos.ne'
  rw [hdiag1, Matrix.mul_one, hU_mul]

/-- The spectral row norm squared `∑ j, ‖(Uᴴ * Aᴴ * W) i j‖^2` equals
`RCLike.re ((Uᴴ * Aᴴ * W * Wᴴ * A * U) i i)`. -/
theorem spectralWeight_eq_re_diag [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) (i : m) :
    let U : Matrix m m ℂ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
    let C := Uᴴ * Aᴴ * W
    ∑ j : n, ‖C i j‖ ^ 2 = RCLike.re ((Uᴴ * Aᴴ * W * Wᴴ * A * U) i i) := by
  intro U C
  have hprod : Uᴴ * Aᴴ * W * Wᴴ * A * U = C * Cᴴ := by
    simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hprod, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj]
  simp only [RCLike.re_to_complex, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Exact spectral sum formula for `‖frobeniusTikhonovLeftSol A W lam‖_F^2` when `0 < lam`. -/
theorem frobeniusTikhonovLeftSol_norm_sq_eq_spectral_sum [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {lam : ℝ} (hlam : 0 < lam) :
    let U : Matrix m m ℂ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
    let σ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues
    let C := Uᴴ * Aᴴ * W
    ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2 =
      ∑ i : m, (∑ j : n, ‖C i j‖ ^ 2) / (σ i + lam) ^ 2 := by
  intro U σ C
  have hinv : (Aᴴ * A + (lam : ℂ) • (1 : Matrix m m ℂ))⁻¹ =
      U * Matrix.diagonal (fun i => (((σ i + lam : ℝ) : ℂ))⁻¹) * Uᴴ :=
    inv_conjTranspose_mul_add_smul_one_eq A hlam
  have hsol : frobeniusTikhonovLeftSol A W lam =
      U * (Matrix.diagonal (fun i => (((σ i + lam)⁻¹ : ℝ) : ℂ)) * C) := by
    rw [frobeniusTikhonovLeftSol_def, hinv]; simp only [C, Complex.ofReal_inv, Matrix.mul_assoc]
  rw [hsol, frobenius_norm_sq_unitary_diagonal_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inv_pow, div_eq_inv_mul]

/-- Spectral sum formula for `‖frobeniusTikhonovLeftSol A W lam‖_F^2` with trace diagonal
numerators `RCLike.re ((Uᴴ * Aᴴ * W * Wᴴ * A * U) i i)`. -/
theorem frobeniusTikhonovLeftSol_norm_sq_eq_spectral_sum_re [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {lam : ℝ} (hlam : 0 < lam) :
    let U : Matrix m m ℂ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
    let σ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues
    ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2 =
      ∑ i : m, RCLike.re ((Uᴴ * Aᴴ * W * Wᴴ * A * U) i i) / (σ i + lam) ^ 2 := by
  intro U σ
  rw [frobeniusTikhonovLeftSol_norm_sq_eq_spectral_sum A W hlam]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [spectralWeight_eq_re_diag A W i]

/-- Continuity of `lam ↦ ‖frobeniusTikhonovLeftSol A W lam‖_F^2` on `Set.Ioi 0`. -/
theorem continuousOn_frobeniusTikhonovLeftSol_norm_sq [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) :
    ContinuousOn (fun lam : ℝ => ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2) (Set.Ioi 0) := by
  let U : Matrix m m ℂ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
  let σ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues
  let C := Uᴴ * Aᴴ * W
  refine ContinuousOn.congr ?_ fun lam hlam =>
    frobeniusTikhonovLeftSol_norm_sq_eq_spectral_sum A W (Set.mem_Ioi.mp hlam)
  have hsum_cont : ∀ s : Finset m, ContinuousOn
      (fun lam : ℝ => ∑ i ∈ s, (∑ j : n, ‖C i j‖ ^ 2) / (σ i + lam) ^ 2) (Set.Ioi 0) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine ContinuousOn.add (ContinuousOn.div continuousOn_const
        ((continuousOn_const.add continuousOn_id).pow 2) fun lam hlam => ?_) ih
      have hpos : 0 < σ a + lam :=
        add_pos_of_nonneg_of_pos (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A a)
          (Set.mem_Ioi.mp hlam)
      exact pow_ne_zero 2 hpos.ne'
  exact hsum_cont Finset.univ

/-- Antitonicity of `lam ↦ ‖frobeniusTikhonovLeftSol A W lam‖_F^2` on `Set.Ioi 0`. -/
theorem antitoneOn_frobeniusTikhonovLeftSol_norm_sq [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) :
    AntitoneOn (fun lam : ℝ => ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2) (Set.Ioi 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hle; dsimp only
  rw [frobeniusTikhonovLeftSol_norm_sq_eq_spectral_sum A W (Set.mem_Ioi.mp hlam₁),
    frobeniusTikhonovLeftSol_norm_sq_eq_spectral_sum A W (Set.mem_Ioi.mp hlam₂)]
  exact spectral_sum_div_le Finset.univ _ _ _
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun i _ => add_pos_of_nonneg_of_pos (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A i)
      (Set.mem_Ioi.mp hlam₁))
    (fun i _ => add_le_add_right hle
      ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i))

/-- Strict antitonicity of `lam ↦ ‖frobeniusTikhonovLeftSol A W lam‖_F^2` on `Set.Ioi 0` whenever
`Aᴴ * W ≠ 0`. -/
theorem strictAntiOn_frobeniusTikhonovLeftSol_norm_sq [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) (hAW : Aᴴ * W ≠ 0) :
    StrictAntiOn (fun lam : ℝ => ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2) (Set.Ioi 0) := by
  let U : Matrix m m ℂ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
  let σ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues
  let C := Uᴴ * Aᴴ * W
  have hC_ne : C ≠ 0 := by
    intro hC; apply hAW
    calc Aᴴ * W = (U * Uᴴ) * (Aᴴ * W) := by
          rw [unitary_mul_conjTranspose
            (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary, Matrix.one_mul]
      _ = U * C := by simp only [C, Matrix.mul_assoc]
      _ = 0 := by rw [hC, Matrix.mul_zero]
  have hex : ∃ i₀ : m, 0 < ∑ j : n, ‖C i₀ j‖ ^ 2 := by
    by_contra! hall; apply hC_ne; ext i j
    have hsum0 : ∑ k : n, ‖C i k‖ ^ 2 = 0 :=
      le_antisymm (hall i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 j (Finset.mem_univ j)))
  obtain ⟨i₀, hi₀⟩ := hex
  intro lam₁ hlam₁ lam₂ hlam₂ hlt; dsimp only
  rw [frobeniusTikhonovLeftSol_norm_sq_eq_spectral_sum A W (Set.mem_Ioi.mp hlam₁),
    frobeniusTikhonovLeftSol_norm_sq_eq_spectral_sum A W (Set.mem_Ioi.mp hlam₂)]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hpos₁ : 0 < σ i + lam₁ :=
      add_pos_of_nonneg_of_pos (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A i)
        (Set.mem_Ioi.mp hlam₁)
    have hden : (σ i + lam₁) ^ 2 ≤ (σ i + lam₂) ^ 2 := by gcongr
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (sq_pos_of_pos hpos₁) hden
  · have hpos₁ : 0 < σ i₀ + lam₁ :=
      add_pos_of_nonneg_of_pos (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A i₀)
        (Set.mem_Ioi.mp hlam₁)
    have hden : (σ i₀ + lam₁) ^ 2 < (σ i₀ + lam₂) ^ 2 := by gcongr
    exact div_lt_div_of_pos_left hi₀ (sq_pos_of_pos hpos₁) hden

/-- Spectral inverse-square upper bound: for `0 < lam`,
`‖frobeniusTikhonovLeftSol A W lam‖_F^2 ≤ ‖Aᴴ * W‖_F^2 / lam^2`. -/
theorem frobeniusTikhonovLeftSol_norm_sq_le_div_sq [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {lam : ℝ} (hlam : 0 < lam) :
    ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2 ≤ ‖Aᴴ * W‖ ^ 2 / lam ^ 2 := by
  let U : Matrix m m ℂ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
  let σ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues
  let C := Uᴴ * Aᴴ * W
  have hC_norm : ‖C‖ ^ 2 = ‖Aᴴ * W‖ ^ 2 := by
    have hstar :
        (star (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix m m ℂ) =
          Uᴴ := by simp [U, Matrix.star_eq_conjTranspose]
    calc ‖C‖ ^ 2 =
          ‖(star (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix m m ℂ) *
            (Aᴴ * W)‖ ^ 2 := by rw [hstar]; simp only [C, Matrix.mul_assoc]
      _ = ‖Aᴴ * W‖ ^ 2 :=
          frobenius_norm_sq_unitary_mul
            (star (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary) (Aᴴ * W)
  rw [frobeniusTikhonovLeftSol_norm_sq_eq_spectral_sum A W hlam]
  calc ∑ i : m, (∑ j : n, ‖C i j‖ ^ 2) / (σ i + lam) ^ 2
      ≤ ∑ i : m, (∑ j : n, ‖C i j‖ ^ 2) / lam ^ 2 :=
        spectral_sum_div_le Finset.univ _ _ _
          (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun _ _ => hlam)
          (fun i _ => le_add_of_nonneg_left (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A i))
    _ = (∑ i : m, ∑ j : n, ‖C i j‖ ^ 2) / lam ^ 2 := by rw [← Finset.sum_div]
    _ = ‖C‖ ^ 2 / lam ^ 2 := by
        rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp only [Complex.normSq_eq_norm_sq]
    _ = ‖Aᴴ * W‖ ^ 2 / lam ^ 2 := by rw [hC_norm]

/-- Explicit multiplier upper bound: if `0 < P`, `√(‖Aᴴ * W‖_F^2 / P) ≤ lam`, and `0 < lam`, then
`‖frobeniusTikhonovLeftSol A W lam‖_F^2 ≤ P`. -/
theorem frobeniusTikhonovLeftSol_norm_sq_le_of_upperBound [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {P lam : ℝ}
    (hP : 0 < P) (hbound : √(‖Aᴴ * W‖ ^ 2 / P) ≤ lam) (hlam : 0 < lam) :
    ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2 ≤ P := by
  have hsq : ‖Aᴴ * W‖ ^ 2 / P ≤ lam ^ 2 := by
    have hnonneg : 0 ≤ ‖Aᴴ * W‖ ^ 2 / P := by positivity
    calc ‖Aᴴ * W‖ ^ 2 / P = (√(‖Aᴴ * W‖ ^ 2 / P)) ^ 2 := (Real.sq_sqrt hnonneg).symm
      _ ≤ lam ^ 2 := by gcongr
  have hdiv : ‖Aᴴ * W‖ ^ 2 / lam ^ 2 ≤ P := by
    rw [div_le_iff₀ (sq_pos_of_pos hlam)]; rw [div_le_iff₀ hP] at hsq; linarith
  exact (frobeniusTikhonovLeftSol_norm_sq_le_div_sq A W hlam).trans hdiv

private lemma mul_eigenvectorUnitary_apply_eq_zero_of_eigenvalue_eq_zero [DecidableEq m]
    (A : Matrix p m ℂ) {i : m}
    (hi : (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i = 0) (k : p) :
    (A * ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix m m ℂ)) k i =
      0 := by
  let U : Matrix m m ℂ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
  have hii : ((A * U)ᴴ * (A * U)) i i = 0 := by
    have heq : (A * U)ᴴ * (A * U) = Uᴴ * (Aᴴ * A) * U := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [heq, hermitian_conjStarAlgAut_star_eq (Matrix.isHermitian_conjTranspose_mul_self A),
      Matrix.diagonal_apply_eq, hi, Complex.ofReal_zero]
  have hsum : ∑ r : p, ‖(A * U) r i‖ ^ 2 = 0 := by
    have hre := congrArg RCLike.re hii
    rw [Matrix.mul_apply, map_sum, map_zero] at hre
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) hre
    rw [Matrix.conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj]
    simp only [RCLike.re_to_complex, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum k (Finset.mem_univ k)))

omit [Fintype n] in
/-- Any zero eigenvalue `σ i = 0` of `Aᴴ * A` annihilates `(Uᴴ * Aᴴ * W) i j = 0`. -/
theorem spectralCoeff_eq_zero_of_eigenvalue_eq_zero [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {i : m}
    (hi : (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i = 0) (j : n) :
    (((Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary : Matrix m m ℂ)ᴴ *
      Aᴴ * W) i j = 0 := by
  let U : Matrix m m ℂ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hconj : (Uᴴ * Aᴴ) i k = star ((A * U) k i) := by
    simp only [← Matrix.conjTranspose_mul, Matrix.conjTranspose_apply]
  rw [hconj, mul_eigenvectorUnitary_apply_eq_zero_of_eigenvalue_eq_zero A hi k, star_zero, zero_mul]

/-- Spectral representation `A.pinv = U * diag(σᵢ⁺) * Uᴴ * Aᴴ` of `Matrix.pinv`. -/
theorem pinv_eq_spectral [DecidableEq m] (A : Matrix p m ℂ) :
    let U : Matrix m m ℂ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
    let σ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues
    A.pinv =
      U * Matrix.diagonal (fun i => if σ i = 0 then (0 : ℂ) else ((σ i : ℂ))⁻¹) *
        Uᴴ * Aᴴ := by
  intro U σ
  let D : Matrix m m ℂ := Matrix.diagonal (fun i => (σ i : ℂ))
  let Dpinv : Matrix m m ℂ :=
    Matrix.diagonal (fun i => if σ i = 0 then (0 : ℂ) else ((σ i : ℂ))⁻¹)
  let G : Matrix m p ℂ := U * Dpinv * Uᴴ * Aᴴ
  have hU_mul := unitary_mul_conjTranspose
    (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
  have hU_mul' := conjTranspose_mul_unitary
    (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
  have hspec : Aᴴ * A = U * D * Uᴴ :=
    hermitian_spectral_eq (Matrix.isHermitian_conjTranspose_mul_self A)
  have hDDp : D * Dpinv = Matrix.diagonal (fun i => if σ i = 0 then (0 : ℂ) else 1) := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    by_cases hi : σ i = 0 <;> simp [hi]
  have hDpD : Dpinv * D = D * Dpinv := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)
  have hDpDDp : Dpinv * D * Dpinv = Dpinv := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    by_cases hi : σ i = 0 <;> simp [hi]
  have hAUDDp : (A * U) * (D * Dpinv) = A * U := by
    ext k i; rw [hDDp, Matrix.mul_diagonal]
    by_cases hi : σ i = 0
    · have h0 := mul_eigenvectorUnitary_apply_eq_zero_of_eigenvalue_eq_zero A hi k
      dsimp only [U]; rw [h0]; simp [hi]
    · simp [hi]
  have hGA : G * A = U * (D * Dpinv) * Uᴴ := by
    calc G * A = U * Dpinv * Uᴴ * (Aᴴ * A) := by simp only [G, Matrix.mul_assoc]
      _ = U * Dpinv * (Uᴴ * U) * D * Uᴴ := by rw [hspec]; simp only [Matrix.mul_assoc]
      _ = U * (D * Dpinv) * Uᴴ := by
          rw [hU_mul', Matrix.mul_one, ← hDpD]; simp only [Matrix.mul_assoc]
  have hDpinv_herm : Dpinv.IsHermitian := by
    refine Matrix.isHermitian_diagonal_iff.mpr fun i => ?_
    by_cases hi : σ i = 0
    · simp [hi]
    · simp [hi, IsSelfAdjoint, RCLike.star_def, Complex.conj_ofReal]
  have hDDp_herm : (D * Dpinv).IsHermitian := by
    rw [hDDp]; refine Matrix.isHermitian_diagonal_iff.mpr fun i => ?_
    by_cases hi : σ i = 0 <;> simp [hi]
  refine (Matrix.pinv_eq_iff_isMoorePenroseInverse).mpr ⟨?_, ?_, ?_, ?_⟩
  · calc A * G * A = A * (G * A) := Matrix.mul_assoc A G A
      _ = A * ((U * (D * Dpinv)) * Uᴴ) := by rw [hGA]
      _ = (A * (U * (D * Dpinv))) * Uᴴ := (Matrix.mul_assoc A (U * (D * Dpinv)) Uᴴ).symm
      _ = ((A * U) * (D * Dpinv)) * Uᴴ := by rw [← Matrix.mul_assoc A U (D * Dpinv)]
      _ = (A * U) * Uᴴ := by rw [hAUDDp]
      _ = A * (U * Uᴴ) := Matrix.mul_assoc A U Uᴴ
      _ = A := by rw [hU_mul, Matrix.mul_one]
  · calc G * A * G = (U * (Dpinv * D) * Uᴴ) * ((U * Dpinv * Uᴴ) * Aᴴ) := by rw [hGA, hDpD]
      _ = ((U * (Dpinv * D) * Uᴴ) * (U * Dpinv * Uᴴ)) * Aᴴ :=
          (Matrix.mul_assoc _ (U * Dpinv * Uᴴ) Aᴴ).symm
      _ = (U * (Dpinv * D * Dpinv) * Uᴴ) * Aᴴ := by
          congr 1
          rw [Matrix.mul_assoc (U * (Dpinv * D)), ← Matrix.mul_assoc Uᴴ (U * Dpinv) Uᴴ,
            ← Matrix.mul_assoc Uᴴ U Dpinv, hU_mul', Matrix.one_mul,
            ← Matrix.mul_assoc (U * (Dpinv * D)) Dpinv Uᴴ,
            Matrix.mul_assoc U (Dpinv * D) Dpinv]
      _ = G := by rw [hDpDDp]
  · have hAG : A * G = (A * U) * Dpinv * (A * U)ᴴ := by
      simp only [G, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hAG]; exact Matrix.isHermitian_mul_mul_conjTranspose (A * U) hDpinv_herm
  · rw [hGA]; exact Matrix.isHermitian_mul_mul_conjTranspose U hDDp_herm

/-- Spectral sum representation of `‖A.pinv * W‖_F^2` over nonzero eigenvalues of `Aᴴ * A`. -/
theorem pinv_mul_norm_sq_eq_spectral_sum [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) :
    let U : Matrix m m ℂ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
    let σ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues
    let C := Uᴴ * Aᴴ * W
    ‖A.pinv * W‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : m => σ i ≠ 0),
        (∑ j : n, ‖C i j‖ ^ 2) / σ i ^ 2 := by
  intro U σ C
  have hpinv : A.pinv =
      U * Matrix.diagonal (fun i => if σ i = 0 then (0 : ℂ) else ((σ i : ℂ))⁻¹) * Uᴴ * Aᴴ :=
    pinv_eq_spectral A
  have hmul : A.pinv * W =
      U * (Matrix.diagonal (fun i => ((if σ i = 0 then (0 : ℝ) else (σ i)⁻¹ : ℝ) : ℂ)) * C) := by
    rw [hpinv]
    have hdiag : (fun i => if σ i = 0 then (0 : ℂ) else ((σ i : ℂ))⁻¹) =
        (fun i => ((if σ i = 0 then (0 : ℝ) else (σ i)⁻¹ : ℝ) : ℂ)) := by
      funext i; by_cases hi : σ i = 0 <;> simp [hi]
    rw [hdiag]; simp only [C, Matrix.mul_assoc]
  rw [hmul, frobenius_norm_sq_unitary_diagonal_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : σ i = 0
  · simp [hi]
  · simp [hi, inv_pow, div_eq_inv_mul]

private lemma frobeniusTikhonovLeftSol_norm_sq_eq_filter_sum [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {lam : ℝ} (hlam : 0 < lam) :
    let U : Matrix m m ℂ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
    let σ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues
    let C := Uᴴ * Aᴴ * W
    ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : m => σ i ≠ 0),
        (∑ j : n, ‖C i j‖ ^ 2) / (σ i + lam) ^ 2 := by
  intro U σ C
  have hspec : ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2 =
      ∑ i : m, (∑ j : n, ‖C i j‖ ^ 2) / (σ i + lam) ^ 2 :=
    frobeniusTikhonovLeftSol_norm_sq_eq_spectral_sum A W hlam
  rw [hspec, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : σ i = 0
  · have hzero : ∑ j : n, ‖C i j‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ => by
        dsimp only [C]
        rw [spectralCoeff_eq_zero_of_eigenvalue_eq_zero A W hi j, norm_zero, sq, mul_zero]
    rw [ite_eq_right_iff.mpr fun hne => absurd hi hne, hzero, zero_div]
  · simp [hi]

/-- Zero-regularization limit: as `lam → 0⁺`, `‖frobeniusTikhonovLeftSol A W lam‖_F^2`
converges to `‖A.pinv * W‖_F^2`. -/
theorem tendsto_frobeniusTikhonovLeftSol_norm_sq_nhdsWithin_zero [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) :
    Filter.Tendsto (fun lam : ℝ => ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (‖A.pinv * W‖ ^ 2)) := by
  let U : Matrix m m ℂ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
  let σ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues
  let C := Uᴴ * Aᴴ * W
  let S := Finset.univ.filter (fun i : m => σ i ≠ 0)
  have hpinv_sum : ‖A.pinv * W‖ ^ 2 = ∑ i ∈ S, (∑ j : n, ‖C i j‖ ^ 2) / σ i ^ 2 :=
    pinv_mul_norm_sq_eq_spectral_sum A W
  rw [hpinv_sum]
  have heq : (fun lam : ℝ => ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun lam => ∑ i ∈ S, (∑ j : n, ‖C i j‖ ^ 2) / (σ i + lam) ^ 2 :=
    eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun lam hlam =>
      frobeniusTikhonovLeftSol_norm_sq_eq_filter_sum A W (Set.mem_Ioi.mp hlam))
  have hsum_tend : ∀ s : Finset m, (∀ i ∈ s, σ i ≠ 0) →
      Filter.Tendsto
        (fun lam : ℝ => ∑ i ∈ s, (∑ j : n, ‖C i j‖ ^ 2) / (σ i + lam) ^ 2)
        (nhds 0) (nhds (∑ i ∈ s, (∑ j : n, ‖C i j‖ ^ 2) / σ i ^ 2)) := by
    intro s hs; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine Filter.Tendsto.add ?_ (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))
      have ha0 : σ a ≠ 0 := hs a (Finset.mem_insert_self a s)
      have hcont : ContinuousAt
          (fun lam : ℝ => (∑ j : n, ‖C a j‖ ^ 2) / (σ a + lam) ^ 2) 0 := by
        refine ContinuousAt.div continuousAt_const
          ((continuousAt_const.add continuousAt_id).pow 2) ?_
        simp [ha0]
      simpa using hcont.tendsto
  exact Filter.Tendsto.congr' heq.symm
    ((hsum_tend S fun _ hi => (Finset.mem_filter.mp hi).2).mono_left nhdsWithin_le_nhds)

/-- For every `0 < lam`, `‖frobeniusTikhonovLeftSol A W lam‖_F^2 ≤ ‖A.pinv * W‖_F^2`. -/
theorem frobeniusTikhonovLeftSol_norm_sq_le_pinv_mul [DecidableEq m]
    (A : Matrix p m ℂ) (W : Matrix p n ℂ) {lam : ℝ} (hlam : 0 < lam) :
    ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2 ≤ ‖A.pinv * W‖ ^ 2 := by
  let U : Matrix m m ℂ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
  let σ := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues
  let C := Uᴴ * Aᴴ * W
  have h1 : ‖frobeniusTikhonovLeftSol A W lam‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : m => σ i ≠ 0),
        (∑ j : n, ‖C i j‖ ^ 2) / (σ i + lam) ^ 2 :=
    frobeniusTikhonovLeftSol_norm_sq_eq_filter_sum A W hlam
  have h2 : ‖A.pinv * W‖ ^ 2 =
      ∑ i ∈ Finset.univ.filter (fun i : m => σ i ≠ 0),
        (∑ j : n, ‖C i j‖ ^ 2) / σ i ^ 2 :=
    pinv_mul_norm_sq_eq_spectral_sum A W
  rw [h1, h2]
  exact spectral_sum_div_le _ _ _ _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun i hi => lt_of_le_of_ne (Matrix.eigenvalues_conjTranspose_mul_self_nonneg A i)
      (Ne.symm (Finset.mem_filter.mp hi).2))
    (fun _ _ => le_add_of_nonneg_right hlam.le)

end SpectralAndLimit

end PaperLib.Optimization
