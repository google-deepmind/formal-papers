module

public import PaperLib.Geometry.Finsler.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# $(\alpha, \beta)$-Metrics and the Matsumoto Slope Metric

Riemannian norms, dual covector norms, general $(\alpha, \beta)$-metrics, Shen's fundamental
tensor formula, and the Matsumoto slope metric $F = \alpha^2 / (\alpha - \beta)$ on
`EuclideanSpace ℝ (Fin n)` using canonical `Matrix (Fin n) (Fin n) ℝ` carriers.

## Main declarations

  - **Riemannian & dual**: `exists_isUnit_transpose_mul_self_eq`, `riemannianNorm`,
    `riemannianNorm_one`, `riemannianNorm_comp_jacobian`, `contDiffOn_riemannianNorm`,
    `covectorNormSq`, `covectorNormSq_one`, `sq_inner_le_covectorNormSq_mul_quad`,
    `abs_inner_le_sqrt_covectorNormSq_mul_riemannianNorm`,
    `sq_inner_eq_covectorNormSq_mul_quad_at_inv`, `covectorNormSq_congr_isUnit`,
    `covectorNormSq_pullback_le`.
  - **General $(\alpha, \beta)$**: `alphaBetaNorm`, `alphaBetaMetric`, `alphaBetaNorm_pos_smul`,
    `isPosHomogeneousOn_alphaBetaNorm`, `alphaBetaNorm_const_one`, `alphaBetaNorm_comp_mulVec`,
    `alphaBetaNorm_orthogonal_cong`, `contDiffAt_alphaBetaNorm_one`,
    `fundamentalTensor_alphaBetaNorm_one_apply_self`.
  - **Matsumoto & strong convexity**: `matsumotoProfile`, `matsumotoNorm`,
    `matsumotoNorm_eq_alphaBetaNorm`, `matsumotoNorm_zero_covector`, `matsumotoMetric`,
    `minkowskiMatsumotoNorm`, `minkowskiMatsumotoSpace`, `minkowskiMatsumoto3`,
    `isMinkowskiNorm_matsumotoNorm_of_lt_quarter`, `isMinkowskiNorm_matsumotoNorm_iff`,
    `isMinkowskiNorm_matsumotoNorm_iff_sqrt`, `isMinkowskiNorm_minkowskiMatsumotoNorm_iff`,
    `isSmoothFinslerMetric_minkowskiMatsumotoSpace_iff`,
    `isSmoothFinslerMetric_minkowskiMatsumoto3_iff`.
  - **Pullback & witnesses**: `pullback_matsumotoMetric_eq`,
    `isFinslerMetricOn_pullback_matsumotoMetric`,
    `isSmoothFinslerMetricOn_pullback_minkowskiMatsumotoSpace`,
    `isSmoothFinslerMetricOn_pullback_minkowskiMatsumoto3`,
    `isSmoothFinslerMetric_minkowskiMatsumoto3_quarter`,
    `not_isMinkowskiNorm_minkowskiMatsumotoNorm_half`,
    `minkowskiMatsumotoNorm_quarter_ne_norm`, `minkowskiMatsumotoNorm_quarter_nonreversible`.

## References

* Alexandru Oana, *Ricci identities of the Liouville d-vector fields z^(1)alpha and z^(2)alpha*,
  arXiv:1207.6510 (2012) (source licensed under CC BY 3.0).
-/

@[expose] public section

open Filter Set Matrix
open PaperLib
open scoped Topology ContDiff RealInnerProductSpace

namespace FinslerGeometry

/-! ### 1. Riemannian Norm, Dual Covector Norm, and Matrix Factorization -/

section RiemannianHelpers

variable {m n : ℕ}

private lemma inner_eq_dotProduct (u v : EuclideanSpace ℝ (Fin n)) : ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private noncomputable def mulVecCLM (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
    (M.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)).toContinuousLinearMap

private lemma mulVecCLM_inj_of_unit {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    Function.Injective (mulVecCLM M) := by
  obtain ⟨Minv, hMinv⟩ := isUnit_iff_exists_inv'.mp hM
  intro x y huv
  have h : M *ᵥ x.ofLp = M *ᵥ y.ofLp := congrArg WithLp.ofLp huv
  exact WithLp.ofLp_injective 2 (by
    simpa only [mulVec_mulVec, hMinv, one_mulVec] using congrArg (Minv *ᵥ ·) h)

private lemma dotProduct_mulVec_transpose (M : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin m → ℝ) (v : Fin n → ℝ) : (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]

private lemma inner_toLp_mulVec (z : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪b, WithLp.toLp 2 (z *ᵥ y.ofLp)⟫ = ⟪WithLp.toLp 2 (zᵀ *ᵥ b.ofLp), y⟫ := by
  rw [inner_eq_dotProduct, inner_eq_dotProduct, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    dotProduct_mulVec_transpose]

private lemma dotProduct_quad_comp (A : Matrix (Fin m) (Fin m) ℝ)
    (z : Matrix (Fin m) (Fin n) ℝ) (y : Fin n → ℝ) :
    (z *ᵥ y) ⬝ᵥ (A *ᵥ (z *ᵥ y)) = y ⬝ᵥ ((zᵀ * A * z) *ᵥ y) := by
  conv_rhs => rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose]

/-- For a positive-definite real symmetric matrix `A`, there exists an invertible matrix `M`
satisfying `Mᵀ * M = A`. -/
theorem exists_isUnit_transpose_mul_self_eq {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, IsUnit M ∧ Mᵀ * M = A := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.isHermitian.eigenvectorUnitary : Matrix _ _ ℝ)
  let lam := hA.isHermitian.eigenvalues; let D := diagonal (fun i ↦ Real.sqrt (lam i))
  have hlam : ∀ i, 0 < lam i := hA.eigenvalues_pos
  have hU : Uᵀ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  refine ⟨D * Uᵀ, isUnit_iff_exists_inv.mpr ⟨U * diagonal (fun i ↦ (Real.sqrt (lam i))⁻¹), ?_⟩, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1; ext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam i)).ne'
  · calc (D * Uᵀ)ᵀ * (D * Uᵀ) = U * (D * D) * Uᵀ := by
          simp only [transpose_mul, transpose_transpose, D, diagonal_transpose, Matrix.mul_assoc]
      _ = U * diagonal lam * Uᵀ := by
          congr 2; rw [diagonal_mul_diagonal]; congr 1; ext i; exact Real.mul_self_sqrt (hlam i).le
      _ = A := by
          simpa only [U, lam, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
            Function.id_comp, Matrix.star_eq_conjTranspose,
            conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.spectral_theorem.symm

end RiemannianHelpers

section RiemannianNorm

variable {n m : ℕ}

section Explicit
variable (A : Matrix (Fin n) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n))
/-- The Riemannian norm `√(yᵀ A y)` induced by `A : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def riemannianNorm : ℝ := Real.sqrt (y.ofLp ⬝ᵥ (A *ᵥ y.ofLp))

theorem riemannianNorm_def : riemannianNorm A = fun y ↦ Real.sqrt (y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) := rfl

@[simp, grind =] theorem riemannianNorm_apply :
    riemannianNorm A y = Real.sqrt (y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) := rfl

theorem riemannianNorm_nonneg : 0 ≤ riemannianNorm A y := Real.sqrt_nonneg _

theorem riemannianNorm_zero : riemannianNorm A 0 = 0 := by simp

/-- Positive `1`-homogeneity of `riemannianNorm A` for nonnegative scalars. -/
theorem riemannianNorm_smul_nonneg {t : ℝ} (ht : 0 ≤ t) :
    riemannianNorm A (t • y) = t * riemannianNorm A y := by
  have hq : (t • y).ofLp ⬝ᵥ (A *ᵥ (t • y).ofLp) = (t * t) * (y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) := by
    simp only [WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  rw [riemannianNorm_apply, riemannianNorm_apply, hq, Real.sqrt_mul (mul_self_nonneg t),
    Real.sqrt_mul_self ht]

/-- Positive `1`-homogeneity of `riemannianNorm A` for positive scalars. -/
theorem riemannianNorm_smul_pos {t : ℝ} (ht : 0 < t) :
    riemannianNorm A (t • y) = t * riemannianNorm A y := riemannianNorm_smul_nonneg A y ht.le

/-- Symmetry `riemannianNorm A (-y) = riemannianNorm A y`. -/
theorem riemannianNorm_neg : riemannianNorm A (-y) = riemannianNorm A y := by
  rw [riemannianNorm_apply, riemannianNorm_apply, WithLp.ofLp_neg, mulVec_neg, dotProduct_neg,
    neg_dotProduct, neg_neg]
end Explicit

/-- For the identity matrix `1`, `riemannianNorm 1 y = ‖y‖`. -/
theorem riemannianNorm_one (y : EuclideanSpace ℝ (Fin n)) :
    riemannianNorm (1 : Matrix (Fin n) (Fin n) ℝ) y = ‖y‖ := by
  rw [riemannianNorm_apply, one_mulVec, ← inner_eq_dotProduct, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg y)]

/-- Pulling back `riemannianNorm A` along `z` yields `riemannianNorm (zᵀ * A * z)`. -/
theorem riemannianNorm_comp_jacobian (A : Matrix (Fin m) (Fin m) ℝ)
    (z : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    riemannianNorm A (WithLp.toLp 2 (z *ᵥ y.ofLp)) = riemannianNorm (zᵀ * A * z) y := by
  rw [riemannianNorm_apply, riemannianNorm_apply, WithLp.ofLp_toLp, dotProduct_quad_comp]

/-- Squaring `riemannianNorm A y` recovers `y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)` when `A.PosSemidef`. -/
theorem sq_riemannianNorm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (y : EuclideanSpace ℝ (Fin n)) : riemannianNorm A y ^ 2 = y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  rw [riemannianNorm_apply, Real.sq_sqrt]
  simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg y.ofLp

/-- Strict positivity of `riemannianNorm A y` for positive-definite `A` and `y ≠ 0`. -/
theorem riemannianNorm_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) : 0 < riemannianNorm A y := by
  rw [riemannianNorm_apply, Real.sqrt_pos]
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos (hy <| WithLp.ofLp_injective 2 ·)

/-- For positive-definite `A`, `riemannianNorm A y = 0` iff `y = 0`. -/
theorem riemannianNorm_eq_zero_iff {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {y : EuclideanSpace ℝ (Fin n)} : riemannianNorm A y = 0 ↔ y = 0 :=
  ⟨fun h0 ↦ by_contra fun hy ↦ (riemannianNorm_pos hA hy).ne' h0, (· ▸ riemannianNorm_zero A)⟩

/-- For positive-definite `A`, `riemannianNorm A` is `C^∞` on `{0}ᶜ`. -/
theorem contDiffOn_riemannianNorm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ContDiffOn ℝ ∞ (riemannianNorm A) ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _) := by
  obtain ⟨M, hMu, rfl⟩ := exists_isUnit_transpose_mul_self_eq hA
  have hfun : riemannianNorm (Mᵀ * M) = (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) ∘ mulVecCLM M := by
    ext y; change riemannianNorm (Mᵀ * M) y = ‖WithLp.toLp 2 (M *ᵥ y.ofLp)‖
    rw [← riemannianNorm_one, riemannianNorm_comp_jacobian, Matrix.mul_one]
  rw [hfun]
  refine isMinkowskiNorm_norm.contDiffOn.comp (mulVecCLM M).contDiff.contDiffOn fun y hy h0 ↦ hy ?_
  exact mulVecCLM_inj_of_unit hMu (by simpa [map_zero] using h0)

end RiemannianNorm

section CovectorNormSq

variable {n m : ℕ}

section Explicit
variable (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
/-- Squared dual Riemannian norm `bᵀ A⁻¹ b` of a covector `b : EuclideanSpace ℝ (Fin n)`. -/
noncomputable def covectorNormSq : ℝ := b.ofLp ⬝ᵥ (A⁻¹ *ᵥ b.ofLp)

theorem covectorNormSq_def : covectorNormSq A = fun b ↦ b.ofLp ⬝ᵥ (A⁻¹ *ᵥ b.ofLp) := rfl

@[simp, grind =] theorem covectorNormSq_apply :
    covectorNormSq A b = b.ofLp ⬝ᵥ (A⁻¹ *ᵥ b.ofLp) := rfl

theorem covectorNormSq_zero : covectorNormSq A 0 = 0 := by simp

/-- Pairing `b` with `A⁻¹ *ᵥ b` yields `covectorNormSq A b`. -/
theorem inner_inv_mulVec_eq_covectorNormSq :
    ⟪b, WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)⟫ = covectorNormSq A b := by
  rw [inner_eq_dotProduct, WithLp.ofLp_toLp, covectorNormSq_apply]
end Explicit

/-- For the identity matrix `1`, `covectorNormSq 1 b = ‖b‖ ^ 2`. -/
theorem covectorNormSq_one (b : EuclideanSpace ℝ (Fin n)) :
    covectorNormSq (1 : Matrix (Fin n) (Fin n) ℝ) b = ‖b‖ ^ 2 := by
  rw [covectorNormSq_apply, inv_one, one_mulVec, ← inner_eq_dotProduct, real_inner_self_eq_norm_sq]

/-- Evaluation of `covectorNormSq 1` on a single coordinate vector. -/
theorem covectorNormSq_one_single (i : Fin n) (c : ℝ) :
    covectorNormSq (1 : Matrix (Fin n) (Fin n) ℝ) (EuclideanSpace.single i c) = c ^ 2 := by
  rw [covectorNormSq_one, PiLp.norm_single, Real.norm_eq_abs, sq_abs]

section PosDef
variable {A : Matrix (Fin n) (Fin n) ℝ}

/-- `covectorNormSq A b` is nonnegative whenever `A` is positive definite. -/
theorem covectorNormSq_nonneg (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin n)) :
    0 ≤ covectorNormSq A b := by
  simpa only [covectorNormSq_apply, star_trivial] using
    hA.inv.posSemidef.dotProduct_mulVec_nonneg b.ofLp

/-- `covectorNormSq A b` is strictly positive whenever `A` is positive definite and `b ≠ 0`. -/
theorem covectorNormSq_pos (hA : A.PosDef) {b : EuclideanSpace ℝ (Fin n)} (hb : b ≠ 0) :
    0 < covectorNormSq A b := by
  simpa only [covectorNormSq_apply, star_trivial] using
    hA.inv.dotProduct_mulVec_pos (hb <| WithLp.ofLp_injective 2 ·)

/-- For positive-definite `A`, `covectorNormSq A b = 0` iff `b = 0`. -/
theorem covectorNormSq_eq_zero_iff (hA : A.PosDef) {b : EuclideanSpace ℝ (Fin n)} :
    covectorNormSq A b = 0 ↔ b = 0 :=
  ⟨fun h0 ↦ by_contra fun hb ↦ (covectorNormSq_pos hA hb).ne' h0, (· ▸ covectorNormSq_zero A)⟩

/-- Quadratic form of `A` evaluated at `A⁻¹ *ᵥ b` equals `covectorNormSq A b` when `A.PosDef`. -/
theorem dotProduct_mulVec_inv_mulVec_eq_covectorNormSq (hA : A.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) :
    (A⁻¹ *ᵥ b.ofLp) ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ b.ofLp)) = covectorNormSq A b := by
  rw [mulVec_mulVec, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
    one_mulVec, dotProduct_comm, covectorNormSq_apply]

/-- **Cauchy–Schwarz Inequality for Dual Covector Norm.** For positive-definite `A`,
`⟪b, y⟫ ^ 2 ≤ covectorNormSq A b * (y.ofLp ⬝ᵥ (A *ᵥ y.ofLp))`. -/
theorem sq_inner_le_covectorNormSq_mul_quad (hA : A.PosDef) (b y : EuclideanSpace ℝ (Fin n)) :
    ⟪b, y⟫ ^ 2 ≤ covectorNormSq A b * (y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) := by
  by_cases hb : b = 0
  · subst hb; simp
  set c := covectorNormSq A b; set t := ⟪b, y⟫
  set w : Fin n → ℝ := c • y.ofLp - t • (A⁻¹ *ᵥ b.ofLp)
  have hmul : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hsymm : Aᵀ = A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have h1 : y.ofLp ⬝ᵥ (A *ᵥ (A⁻¹ *ᵥ b.ofLp)) = t := by
    rw [mulVec_mulVec, hmul, one_mulVec, dotProduct_comm, ← inner_eq_dotProduct]
  have h2 : (A⁻¹ *ᵥ b.ofLp) ⬝ᵥ (A *ᵥ y.ofLp) = t := by
    rw [← dotProduct_mulVec_transpose, hsymm, mulVec_mulVec, hmul, one_mulVec,
      ← inner_eq_dotProduct]
  have hnn : 0 ≤ w ⬝ᵥ (A *ᵥ w) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg w
  have hexp : w ⬝ᵥ (A *ᵥ w) = c * (c * (y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)) - t ^ 2) := by
    simp only [w, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, h1, h2,
      dotProduct_mulVec_inv_mulVec_eq_covectorNormSq hA b]; ring
  linarith [nonneg_of_mul_nonneg_right (hexp ▸ hnn) (covectorNormSq_pos hA hb)]

/-- Square-root Cauchy–Schwarz bound `|⟪b, y⟫| ≤ √(covectorNormSq A b) * riemannianNorm A y`. -/
theorem abs_inner_le_sqrt_covectorNormSq_mul_riemannianNorm (hA : A.PosDef)
    (b y : EuclideanSpace ℝ (Fin n)) :
    |⟪b, y⟫| ≤ Real.sqrt (covectorNormSq A b) * riemannianNorm A y := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (riemannianNorm_nonneg A y))
  rw [sq_abs, mul_pow, Real.sq_sqrt (covectorNormSq_nonneg hA b), sq_riemannianNorm hA.posSemidef y]
  exact sq_inner_le_covectorNormSq_mul_quad hA b y

/-- Equality in `sq_inner_le_covectorNormSq_mul_quad` is attained at `y = toLp 2 (A⁻¹ *ᵥ b)`. -/
theorem sq_inner_eq_covectorNormSq_mul_quad_at_inv (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin n)) :
    ⟪b, WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)⟫ ^ 2 = covectorNormSq A b *
      ((WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)).ofLp ⬝ᵥ
        (A *ᵥ (WithLp.toLp 2 (A⁻¹ *ᵥ b.ofLp)).ofLp)) := by
  rw [inner_inv_mulVec_eq_covectorNormSq, WithLp.ofLp_toLp,
    dotProduct_mulVec_inv_mulVec_eq_covectorNormSq hA b, sq]
end PosDef

/-- Congruence invariance of `covectorNormSq` under invertible matrices `M`. -/
theorem covectorNormSq_congr_isUnit (A : Matrix (Fin n) (Fin n) ℝ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) (b : EuclideanSpace ℝ (Fin n)) :
    covectorNormSq (Mᵀ * A * M) (WithLp.toLp 2 (Mᵀ *ᵥ b.ofLp)) = covectorNormSq A b := by
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMTdet : IsUnit Mᵀ.det := by rwa [det_transpose]
  rw [covectorNormSq_apply, covectorNormSq_apply, WithLp.ofLp_toLp,
    Matrix.mul_inv_rev (Mᵀ * A) M, Matrix.mul_inv_rev Mᵀ A, ← Matrix.mul_assoc, mulVec_mulVec,
    Matrix.mul_assoc (M⁻¹ * A⁻¹), Matrix.nonsing_inv_mul Mᵀ hMTdet, Matrix.mul_one,
    dotProduct_mulVec_transpose, mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv M hMdet, Matrix.one_mul]

/-- **Pullback Monotonicity of Dual Covector Norm.** Pulling back `(A, b)` along any injective
`z : Matrix (Fin m) (Fin n) ℝ` does not increase `covectorNormSq`. -/
theorem covectorNormSq_pullback_le {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef)
    {z : Matrix (Fin m) (Fin n) ℝ} (hz : Function.Injective z.mulVec)
    (b : EuclideanSpace ℝ (Fin m)) :
    covectorNormSq (zᵀ * A * z) (WithLp.toLp 2 (zᵀ *ᵥ b.ofLp)) ≤ covectorNormSq A b := by
  have hA' : (zᵀ * A * z).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same hz
  set A' := zᵀ * A * z; set b' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (zᵀ *ᵥ b.ofLp)
  set c := covectorNormSq A' b'
  by_cases hc : c = 0
  · rw [hc]; exact covectorNormSq_nonneg hA b
  have hc_pos : 0 < c := lt_of_le_of_ne (covectorNormSq_nonneg hA' b') (Ne.symm hc)
  set u := A'⁻¹ *ᵥ b'.ofLp; set w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (z *ᵥ u)
  have hinner : ⟪b, w⟫ = c := by
    change ⟪b, WithLp.toLp 2 (z *ᵥ (WithLp.toLp 2 u).ofLp)⟫ = c
    rw [inner_toLp_mulVec]; exact inner_inv_mulVec_eq_covectorNormSq A' b'
  have hquad : w.ofLp ⬝ᵥ (A *ᵥ w.ofLp) = c := by
    change (z *ᵥ u) ⬝ᵥ (A *ᵥ (z *ᵥ u)) = c
    rw [dotProduct_quad_comp]; exact dotProduct_mulVec_inv_mulVec_eq_covectorNormSq hA' b'
  have hcs := sq_inner_le_covectorNormSq_mul_quad hA b w; rw [hinner, hquad] at hcs; nlinarith

end CovectorNormSq

/-! ### 2. General $(\alpha, \beta)$-Metrics and Shen's Fundamental Tensor Formula -/

section AlphaBeta

variable {n m : ℕ}

section Explicit
variable (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (φ : ℝ → ℝ)
/-- General $(\alpha, \beta)$-norm `α(y) * φ (⟪b, y⟫ / α(y))`, vanishing at `y = 0`. -/
noncomputable def alphaBetaNorm (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if y = 0 then 0 else riemannianNorm A y * φ (⟪b, y⟫ / riemannianNorm A y)

theorem alphaBetaNorm_def : alphaBetaNorm A b φ = fun y ↦
    if y = 0 then 0 else riemannianNorm A y * φ (⟪b, y⟫ / riemannianNorm A y) := rfl

@[simp, grind =] theorem alphaBetaNorm_apply (y : EuclideanSpace ℝ (Fin n)) :
    alphaBetaNorm A b φ y =
      if y = 0 then 0 else riemannianNorm A y * φ (⟪b, y⟫ / riemannianNorm A y) := rfl

theorem alphaBetaNorm_zero : alphaBetaNorm A b φ 0 = 0 := by simp

/-- Positive `1`-homogeneity of `alphaBetaNorm A b φ`. -/
theorem alphaBetaNorm_pos_smul {t : ℝ} (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    alphaBetaNorm A b φ (t • y) = t * alphaBetaNorm A b φ y := by
  by_cases hy : y = 0
  · subst hy; simp
  simp only [alphaBetaNorm_apply, smul_ne_zero ht.ne' hy, hy, ↓reduceIte]
  rw [riemannianNorm_smul_pos A y ht, real_inner_smul_right, mul_div_mul_left _ _ ht.ne', mul_assoc]

/-- `alphaBetaNorm A b φ` is positively `1`-homogeneous on `{0}ᶜ`. -/
theorem isPosHomogeneousOn_alphaBetaNorm :
    LorentzFinsler.IsPosHomogeneousOn 1 ({(0 : EuclideanSpace ℝ (Fin n))}ᶜ : Set _)
      (alphaBetaNorm A b φ) := fun y _ _ ht ↦ by
  rw [Real.rpow_one, smul_eq_mul, alphaBetaNorm_pos_smul A b φ ht y]
end Explicit

section MetricExplicit
variable (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (φ : ℝ → ℝ)
/-- General $(\alpha, \beta)$-metric family on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def alphaBetaMetric (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  alphaBetaNorm (A x) (b x) φ y

theorem alphaBetaMetric_def :
    alphaBetaMetric A b φ = fun x y ↦ alphaBetaNorm (A x) (b x) φ y := rfl

@[simp, grind =] theorem alphaBetaMetric_apply (x y : EuclideanSpace ℝ (Fin n)) :
    alphaBetaMetric A b φ x y = alphaBetaNorm (A x) (b x) φ y := rfl
end MetricExplicit

/-- When `φ ≡ 1`, `alphaBetaNorm A b (fun _ ↦ 1)` reduces to `riemannianNorm A`. -/
theorem alphaBetaNorm_const_one (A : Matrix (Fin n) (Fin n) ℝ) (b y : EuclideanSpace ℝ (Fin n)) :
    alphaBetaNorm A b (fun _ ↦ 1) y = riemannianNorm A y := by by_cases hy : y = 0 <;> simp [hy]

/-- Matrix pullback identity for `alphaBetaNorm`. -/
theorem alphaBetaNorm_comp_mulVec (A : Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (φ : ℝ → ℝ) (z : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    alphaBetaNorm A b φ (WithLp.toLp 2 (z *ᵥ y.ofLp)) =
      alphaBetaNorm (zᵀ * A * z) (WithLp.toLp 2 (zᵀ *ᵥ b.ofLp)) φ y := by
  by_cases hy : y = 0
  · subst hy; simp
  by_cases hzy : WithLp.toLp 2 (z *ᵥ y.ofLp) = 0
  · simp only [alphaBetaNorm_apply, hzy, hy, ↓reduceIte]
    rw [show riemannianNorm (zᵀ * A * z) y = 0 by
      rw [← riemannianNorm_comp_jacobian, hzy, riemannianNorm_zero], zero_mul]
  · simp only [alphaBetaNorm_apply, hzy, hy, ↓reduceIte, riemannianNorm_comp_jacobian,
      inner_toLp_mulVec]

/-- Orthogonal congruence invariance of `alphaBetaNorm 1 b φ` when `Qᵀ * Q = 1`. -/
theorem alphaBetaNorm_orthogonal_cong (b : EuclideanSpace ℝ (Fin n)) (φ : ℝ → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Qᵀ * Q = 1) (y : EuclideanSpace ℝ (Fin n)) :
    alphaBetaNorm 1 b φ (WithLp.toLp 2 (Q *ᵥ y.ofLp)) =
      alphaBetaNorm 1 (WithLp.toLp 2 (Qᵀ *ᵥ b.ofLp)) φ y := by
  have h := alphaBetaNorm_comp_mulVec (1 : Matrix (Fin n) (Fin n) ℝ) b φ Q y
  rwa [Matrix.mul_one, hQ] at h

/-- Smoothness of `alphaBetaNorm 1 b φ` at `y ≠ 0` when `φ` is `C^k` (`k ≤ ∞`) at `⟪b, y⟫ / ‖y‖`. -/
theorem contDiffAt_alphaBetaNorm_one {b y : EuclideanSpace ℝ (Fin n)} {φ : ℝ → ℝ}
    {k : WithTop ℕ∞} (hk : k ≤ ∞) (hy : y ≠ 0) (hφ : ContDiffAt ℝ k φ (⟪b, y⟫ / ‖y‖)) :
    ContDiffAt ℝ k (alphaBetaNorm 1 b φ) y := by
  have hnorm : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) y := contDiffAt_norm ℝ hy
  have hquot : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪b, z⟫ / ‖z‖) y :=
    (innerSL ℝ b).contDiff.contDiffAt.div hnorm (norm_ne_zero_iff.mpr hy)
  refine ((hnorm.of_le hk).mul (hφ.comp y (hquot.of_le hk))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
  have hz' : z ≠ 0 := hz
  simp only [alphaBetaNorm_apply, hz', ↓reduceIte, riemannianNorm_one, Function.comp_apply]

private lemma fundamentalTensor_eq_of_hasDerivAt_line {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → ℝ} {y w : E} {f₁ : ℝ → ℝ} {D : ℝ}
    (hF : ContDiffAt ℝ 2 (halfSq F) y)
    (hf₁ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ ↦ halfSq F (y + s • w)) (f₁ t) t)
    (hD : HasDerivAt f₁ D 0) : fundamentalTensor F y w w = D := by
  let g := halfSq F; let γ : ℝ → E := fun t ↦ y + t • w
  have hγ : ∀ t : ℝ, HasDerivAt γ w t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add y
  have hγ0 : γ 0 = y := by simp [γ]
  obtain ⟨s, hs, hcs⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
  have hdiff_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g (γ t) :=
    (hγ 0).continuousAt.eventually (show ∀ᶠ z in 𝓝 (γ 0), DifferentiableAt ℝ g z by
      rw [hγ0]; exact (hcs.differentiableOn two_ne_zero).eventually_differentiableAt hs)
  have heq : f₁ =ᶠ[𝓝 (0 : ℝ)] fun t ↦ fderiv ℝ g (γ t) w := by
    filter_upwards [hf₁, hdiff_ev] with t ht hgt
    exact ht.unique (hgt.hasFDerivAt.comp_hasDerivAt t (hγ t))
  have hdfg : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hstep : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (γ t)) (fderiv ℝ (fderiv ℝ g) y w) 0 :=
    (by rw [hγ0]; exact hdfg.hasFDerivAt : HasFDerivAt (fderiv ℝ g) _ (γ 0)).comp_hasDerivAt
      (0 : ℝ) (hγ 0)
  rw [fundamentalTensor_apply]
  exact (((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    hstep).congr_of_eventuallyEq heq).unique hD

/-- **Shen's $(\alpha, \beta)$ Fundamental Tensor Formula.** For `A = 1`, `y ≠ 0`,
`s = ⟪b, y⟫ / ‖y‖`, `φ` twice continuously differentiable at `s`, and orthogonal component
`v = w - (⟪y, w⟫ / ‖y‖ ^ 2) • y`, gives the explicit quadratic-form Hessian of
`alphaBetaNorm 1 b φ` at `y` along `w`. -/
theorem fundamentalTensor_alphaBetaNorm_one_apply_self {b y : EuclideanSpace ℝ (Fin n)}
    {φ : ℝ → ℝ} (hy : y ≠ 0) (hφ : ContDiffAt ℝ 2 φ (⟪b, y⟫ / ‖y‖))
    (w : EuclideanSpace ℝ (Fin n)) :
    let s : ℝ := ⟪b, y⟫ / ‖y‖
    let v : EuclideanSpace ℝ (Fin n) := w - (⟪y, w⟫ / ‖y‖ ^ 2) • y
    fundamentalTensor (alphaBetaNorm 1 b φ) y w w =
      ((⟪y, w⟫ / ‖y‖) * φ s + ⟪b, v⟫ * deriv φ s) ^ 2 +
        φ s * (φ s - s * deriv φ s) * ‖v‖ ^ 2 +
        φ s * deriv (deriv φ) s * ⟪b, v⟫ ^ 2 := by
  intro s v
  have ha0 : 0 < ‖y‖ := norm_pos_iff.mpr hy; have ha0_ne : ‖y‖ ≠ 0 := ha0.ne'
  set c := ⟪y, w⟫; set p := ‖w‖ ^ 2; set β₀ := ⟪b, y⟫; set β₁ := ⟪b, w⟫
  have hv_norm : ‖v‖ ^ 2 = p - c ^ 2 / ‖y‖ ^ 2 := by
    simp only [v, p, c, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
      real_inner_comm w y, mul_pow, sq_abs]; field_simp; ring
  have hv_inner : ⟪b, v⟫ = β₁ - (c / ‖y‖ ^ 2) * β₀ := by
    simp only [v, β₀, β₁, c, inner_sub_right, real_inner_smul_right]
  let q : ℝ → ℝ := fun t ↦ ‖y‖ ^ 2 + 2 * c * t + p * t ^ 2
  let α : ℝ → ℝ := fun t ↦ Real.sqrt (q t); let α' : ℝ → ℝ := fun t ↦ (c + p * t) / α t
  let β : ℝ → ℝ := fun t ↦ β₀ + t * β₁; let u : ℝ → ℝ := fun t ↦ β t / α t
  let u' : ℝ → ℝ := fun t ↦ (β₁ * α t - β t * α' t) / α t ^ 2
  let f : ℝ → ℝ := fun t ↦ α t * φ (u t)
  let f' : ℝ → ℝ := fun t ↦ α' t * φ (u t) + α t * (deriv φ (u t) * u' t)
  have hnorm_eq : ∀ t, ‖y + t • w‖ = α t := fun t ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1
    simp only [q, c, p, norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
      mul_pow, sq_abs]; ring
  have hβ_eq : ∀ t, ⟪b, y + t • w⟫ = β t := fun t ↦ by
    simp only [β, β₀, β₁, inner_add_right, real_inner_smul_right]
  have hq0 : q 0 = ‖y‖ ^ 2 := by simp [q]
  have hα0 : α 0 = ‖y‖ := by rw [show α 0 = Real.sqrt (q 0) from rfl, hq0, Real.sqrt_sq ha0.le]
  have hβ0 : β 0 = β₀ := by simp [β]
  have hu0 : u 0 = s := by simp [u, hα0, hβ0, s, β₀]
  have hα'0 : α' 0 = c / ‖y‖ := by simp [α', hα0]
  have hu'0 : u' 0 = ⟪b, v⟫ / ‖y‖ := by simp only [u', hα0, hβ0, hα'0, hv_inner]; field_simp
  have hq_cont : Continuous q := by fun_prop
  have hq_pos_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < q t :=
    hq_cont.continuousAt.eventually (lt_mem_nhds (by rw [hq0]; exact sq_pos_of_pos ha0))
  have hγ_ne_ev : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • w ≠ 0 := by
    filter_upwards [hq_pos_ev] with t ht h0
    have h1 : ‖y + t • w‖ = 0 := by simp [h0]
    rw [hnorm_eq t] at h1; exact (Real.sqrt_pos.mpr ht).ne' h1
  have hu_cont : ContinuousAt u 0 :=
    (by fun_prop : Continuous β).continuousAt.div hq_cont.sqrt.continuousAt (by rwa [hα0])
  obtain ⟨U, hU, hφ_on⟩ := hφ.contDiffOn (m := 2) le_rfl (by simp)
  have hφ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ φ (u t) := hu_cont.eventually (by
    rw [hu0]; exact (hφ_on.differentiableOn two_ne_zero).eventually_differentiableAt hU)
  have hq_deriv : ∀ t, HasDerivAt q (2 * c + 2 * p * t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ ‖y‖ ^ 2 + 2 * c * x) (2 * c) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (2 * c)).const_add (‖y‖ ^ 2)
    exact h1.fun_add (by convert (hasDerivAt_pow 2 t).const_mul p using 1; ring)
  have hα_deriv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt α (α' t) t := by
    filter_upwards [hq_pos_ev] with t ht
    convert (hq_deriv t).sqrt ht.ne' using 1; simp only [α', α]; field_simp
  have hβ_deriv : ∀ t, HasDerivAt β β₁ t := fun t ↦ by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const β₁).const_add β₀
  have hu_deriv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (u' t) t := by
    filter_upwards [hq_pos_ev, hα_deriv] with t ht hαt
    exact (hβ_deriv t).div hαt (Real.sqrt_pos.mpr ht).ne'
  have hf_deriv : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (f' t) t := by
    filter_upwards [hα_deriv, hu_deriv, hφ_ev] with t hαt hut hφt
    exact hαt.mul (hφt.hasDerivAt.comp t hut)
  have hline_ev : ∀ᶠ t in 𝓝 (0 : ℝ), halfSq (alphaBetaNorm 1 b φ) (y + t • w) =
      (1 / 2 : ℝ) * f t ^ 2 := by
    filter_upwards [hγ_ne_ev] with t ht
    simp only [halfSq_apply, alphaBetaNorm_apply, ht, ↓reduceIte, riemannianNorm_one,
      hnorm_eq, hβ_eq, f, u, one_div]
  have hf₁_deriv : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun r : ℝ ↦ halfSq (alphaBetaNorm 1 b φ) (y + r • w)) (f t * f' t) t := by
    filter_upwards [eventually_eventually_nhds.mpr hline_ev, hf_deriv] with t ht hft
    exact (by convert (hft.pow 2).const_mul (1 / 2 : ℝ) using 1; ring :
      HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * f r ^ 2) _ t).congr_of_eventuallyEq ht
  have hα0_d := hα_deriv.self_of_nhds; have hu0_d := hu_deriv.self_of_nhds
  have hα''0 : HasDerivAt α' (‖v‖ ^ 2 / ‖y‖) 0 := by
    have hnum : HasDerivAt (fun t : ℝ ↦ c + p * t) p 0 := by
      simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul p).const_add c
    convert hnum.div hα0_d (by rwa [hα0]) using 1; rw [hα0, hα'0, hv_norm]; field_simp; ring
  have hu''0 : HasDerivAt u' ((- s * ‖v‖ ^ 2 - 2 * ⟪b, v⟫ * (c / ‖y‖)) / ‖y‖ ^ 2) 0 := by
    have hnum : HasDerivAt (fun t : ℝ ↦ β₁ * α t - β t * α' t) (- s * ‖v‖ ^ 2) 0 := by
      convert (hα0_d.const_mul β₁).fun_sub ((hβ_deriv 0).mul hα''0) using 1
      rw [hβ0]; simp only [s, β₀]; field_simp; ring
    have hden : HasDerivAt (fun t : ℝ ↦ α t ^ 2) (2 * ‖y‖ * α' 0) 0 := by
      convert hα0_d.pow 2 using 1; rw [hα0]; ring
    convert hnum.div hden (by rw [hα0]; exact pow_ne_zero 2 ha0_ne) using 1
    rw [hα0, hβ0, hα'0, hv_inner]; field_simp
  have hφ_d0 : HasDerivAt φ (deriv φ s) (u 0) := by
    rw [hu0]; exact (hφ.differentiableAt two_ne_zero).hasDerivAt
  have hφ'_d0 : HasDerivAt (deriv φ) (deriv (deriv φ) s) (u 0) := by
    rw [hu0]; exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp s
      ((hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)).hasDerivAt
  set α''₀ := ‖v‖ ^ 2 / ‖y‖; set u''₀ := (- s * ‖v‖ ^ 2 - 2 * ⟪b, v⟫ * (c / ‖y‖)) / ‖y‖ ^ 2
  have hf''0 : HasDerivAt f' (α''₀ * φ s + α' 0 * (deriv φ s * u' 0) +
      (α' 0 * (deriv φ s * u' 0) +
        α 0 * ((deriv (deriv φ) s * u' 0) * u' 0 + deriv φ s * u''₀))) 0 := by
    simpa only [hu0, Function.comp_apply, Pi.mul_apply] using
      (hα''0.fun_mul (hφ_d0.comp 0 hu0_d)).fun_add
        (hα0_d.fun_mul ((hφ'_d0.comp 0 hu0_d).fun_mul hu''0))
  have hD : HasDerivAt (fun t : ℝ ↦ f t * f' t)
      (((c / ‖y‖) * φ s + ⟪b, v⟫ * deriv φ s) ^ 2 + φ s * (φ s - s * deriv φ s) * ‖v‖ ^ 2 +
        φ s * deriv (deriv φ) s * ⟪b, v⟫ ^ 2) 0 := by
    convert hf_deriv.self_of_nhds.mul hf''0 using 1
    simp only [f, f', hα0, hu0, hα'0, hu'0, α''₀, u''₀]; field_simp; ring
  exact fundamentalTensor_eq_of_hasDerivAt_line
    (contDiffAt_halfSq (contDiffAt_alphaBetaNorm_one (by simp) hy hφ)) hf₁_deriv hD

end AlphaBeta

/-! ### 3. Matsumoto Slope Metric -/

section Matsumoto

variable {n m : ℕ}

/-- The Matsumoto profile function `φ(s) = (1 - s)⁻¹`. -/
noncomputable def matsumotoProfile (s : ℝ) : ℝ := (1 - s)⁻¹

theorem matsumotoProfile_def : matsumotoProfile = fun s ↦ (1 - s)⁻¹ := rfl

@[simp, grind =] theorem matsumotoProfile_apply (s : ℝ) : matsumotoProfile s = (1 - s)⁻¹ := rfl

/-- `matsumotoProfile` is `C^∞` at every `s ≠ 1`. -/
theorem contDiffAt_matsumotoProfile {s : ℝ} (hs : s ≠ 1) : ContDiffAt ℝ ∞ matsumotoProfile s :=
  (contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.mpr hs.symm)

/-- First derivative of `matsumotoProfile` at `s ≠ 1`: `((1 - s) ^ 2)⁻¹`. -/
theorem hasDerivAt_matsumotoProfile {s : ℝ} (hs : s ≠ 1) :
    HasDerivAt matsumotoProfile ((1 - s) ^ 2)⁻¹ s := by
  change HasDerivAt (fun t : ℝ ↦ (1 - t)⁻¹) _ s
  convert ((hasDerivAt_id' s).const_sub (1 : ℝ)).inv (sub_ne_zero.mpr hs.symm) using 1; field_simp

/-- `deriv matsumotoProfile s = ((1 - s) ^ 2)⁻¹` for `s ≠ 1`. -/
theorem deriv_matsumotoProfile {s : ℝ} (hs : s ≠ 1) :
    deriv matsumotoProfile s = ((1 - s) ^ 2)⁻¹ := (hasDerivAt_matsumotoProfile hs).deriv

/-- Second derivative of `matsumotoProfile` at `s ≠ 1`: `2 / (1 - s) ^ 3`. -/
theorem deriv_deriv_matsumotoProfile {s : ℝ} (hs : s ≠ 1) :
    deriv (deriv matsumotoProfile) s = 2 / (1 - s) ^ 3 := by
  have heq : deriv matsumotoProfile =ᶠ[𝓝 s] fun t : ℝ ↦ ((1 - t) ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht; exact deriv_matsumotoProfile ht
  have hd : HasDerivAt (fun t : ℝ ↦ ((1 - t) ^ 2)⁻¹) (2 / (1 - s) ^ 3) s := by
    convert (by convert ((hasDerivAt_id' s).const_sub (1 : ℝ)).pow 2 using 1; ring :
      HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (-2 * (1 - s)) s).inv
      (pow_ne_zero 2 (sub_ne_zero.mpr hs.symm)) using 1; field_simp
  exact (hd.congr_of_eventuallyEq heq).deriv

section MatsumotoNormExplicit
variable (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n))
/-- The Matsumoto slope norm `α(y)^2 / (α(y) - ⟪b, y⟫)`, vanishing at `y = 0`. -/
noncomputable def matsumotoNorm (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if y = 0 then 0 else riemannianNorm A y ^ 2 / (riemannianNorm A y - ⟪b, y⟫)

theorem matsumotoNorm_def : matsumotoNorm A b = fun y ↦
    if y = 0 then 0 else riemannianNorm A y ^ 2 / (riemannianNorm A y - ⟪b, y⟫) := rfl

@[simp, grind =] theorem matsumotoNorm_apply (y : EuclideanSpace ℝ (Fin n)) : matsumotoNorm A b y =
    if y = 0 then 0 else riemannianNorm A y ^ 2 / (riemannianNorm A y - ⟪b, y⟫) := rfl

theorem matsumotoNorm_zero : matsumotoNorm A b 0 = 0 := by simp

/-- Pointwise identity `matsumotoNorm A b y = alphaBetaNorm A b matsumotoProfile y`
whenever `riemannianNorm A y ≠ 0`. -/
theorem matsumotoNorm_eq_alphaBetaNorm_of_ne_zero (y : EuclideanSpace ℝ (Fin n))
    (hα : riemannianNorm A y ≠ 0) : matsumotoNorm A b y = alphaBetaNorm A b matsumotoProfile y := by
  by_cases hy : y = 0
  · subst hy; simp
  simp only [matsumotoNorm_apply, alphaBetaNorm_apply, hy, ↓reduceIte, matsumotoProfile_apply]
  rw [show 1 - ⟪b, y⟫ / riemannianNorm A y = (riemannianNorm A y - ⟪b, y⟫) / riemannianNorm A y by
    field_simp, inv_div, mul_div_assoc', sq]
end MatsumotoNormExplicit

/-- Functional identity `matsumotoNorm A b = alphaBetaNorm A b matsumotoProfile` for `A.PosDef`. -/
theorem matsumotoNorm_eq_alphaBetaNorm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (b : EuclideanSpace ℝ (Fin n)) : matsumotoNorm A b = alphaBetaNorm A b matsumotoProfile := by
  ext y; by_cases hy : y = 0
  · subst hy; simp
  exact matsumotoNorm_eq_alphaBetaNorm_of_ne_zero A b y (riemannianNorm_pos hA hy).ne'

/-- When `b = 0`, `matsumotoNorm A 0` coincides identically with `riemannianNorm A`. -/
theorem matsumotoNorm_zero_covector (A : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : matsumotoNorm A 0 y = riemannianNorm A y := by
  by_cases hy : y = 0
  · subst hy; simp
  simp only [matsumotoNorm_apply, hy, ↓reduceIte, inner_zero_left, sub_zero]
  by_cases hα : riemannianNorm A y = 0
  · rw [hα]; norm_num
  · rw [sq, mul_div_cancel_right₀ _ hα]

/-- Matrix pullback identity for `matsumotoNorm`. -/
theorem matsumotoNorm_comp_mulVec (A : Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (z : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    matsumotoNorm A b (WithLp.toLp 2 (z *ᵥ y.ofLp)) =
      matsumotoNorm (zᵀ * A * z) (WithLp.toLp 2 (zᵀ *ᵥ b.ofLp)) y := by
  by_cases hy : y = 0
  · subst hy; simp
  by_cases hzy : WithLp.toLp 2 (z *ᵥ y.ofLp) = 0
  · simp only [matsumotoNorm_apply, hzy, hy, ↓reduceIte]
    rw [show riemannianNorm (zᵀ * A * z) y = 0 by
      rw [← riemannianNorm_comp_jacobian, hzy, riemannianNorm_zero]]; norm_num
  · simp only [matsumotoNorm_apply, hzy, hy, ↓reduceIte, riemannianNorm_comp_jacobian,
      inner_toLp_mulVec]

section MetricExplicit
variable (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
  (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
/-- Matsumoto metric family on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matsumotoMetric (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  matsumotoNorm (A x) (b x) y

theorem matsumotoMetric_def : matsumotoMetric A b = fun x y ↦ matsumotoNorm (A x) (b x) y := rfl

@[simp, grind =] theorem matsumotoMetric_apply (x y : EuclideanSpace ℝ (Fin n)) :
    matsumotoMetric A b x y = matsumotoNorm (A x) (b x) y := rfl
end MetricExplicit

/-- Ambient `(n + 1)`-dimensional Minkowski Matsumoto norm with `A = 1` and `β = b dx^{n+1}`. -/
noncomputable def minkowskiMatsumotoNorm (n : ℕ) (b : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
  matsumotoNorm 1 (EuclideanSpace.single (Fin.last n) b)

theorem minkowskiMatsumotoNorm_def (n : ℕ) (b : ℝ) :
    minkowskiMatsumotoNorm n b = matsumotoNorm 1 (EuclideanSpace.single (Fin.last n) b) := rfl

@[simp, grind =] theorem minkowskiMatsumotoNorm_apply (n : ℕ) (b : ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiMatsumotoNorm n b y = matsumotoNorm 1 (EuclideanSpace.single (Fin.last n) b) y := rfl

/-- At `b = 0`, `minkowskiMatsumotoNorm n 0` reduces to the Euclidean norm. -/
theorem minkowskiMatsumotoNorm_zero (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiMatsumotoNorm n 0 y = ‖y‖ := by
  rw [minkowskiMatsumotoNorm_apply, show (EuclideanSpace.single (Fin.last n) (0 : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1))) = 0 by ext i; simp [EuclideanSpace.single],
    matsumotoNorm_zero_covector, riemannianNorm_one]

/-- Ambient `(n + 1)`-dimensional Minkowski Matsumoto space `(ℝ^{n+1}, F_b)`. -/
noncomputable def minkowskiMatsumotoSpace (n : ℕ) (b : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
  fun _ y ↦ minkowskiMatsumotoNorm n b y

theorem minkowskiMatsumotoSpace_def (n : ℕ) (b : ℝ) :
    minkowskiMatsumotoSpace n b = fun _ y ↦ minkowskiMatsumotoNorm n b y := rfl

@[simp, grind =] theorem minkowskiMatsumotoSpace_apply (n : ℕ) (b : ℝ)
    (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiMatsumotoSpace n b x y = minkowskiMatsumotoNorm n b y := rfl

/-- Three-dimensional Minkowski Matsumoto space `(ℝ³, F_b)` with `β = b dx²`. -/
noncomputable def minkowskiMatsumoto3 (b : ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ := minkowskiMatsumotoSpace 2 b

theorem minkowskiMatsumoto3_def (b : ℝ) : minkowskiMatsumoto3 b = minkowskiMatsumotoSpace 2 b := rfl

@[simp, grind =] theorem minkowskiMatsumoto3_apply (b : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    minkowskiMatsumoto3 b x y = minkowskiMatsumotoSpace 2 b x y := rfl

end Matsumoto

/-! ### 4. Sharp Strong-Convexity Characterization -/

section StrongConvexity

private lemma exists_nonzero_ortho {n : ℕ} (hn : 2 ≤ n) (b : EuclideanSpace ℝ (Fin n)) :
    ∃ w : EuclideanSpace ℝ (Fin n), w ≠ 0 ∧ ⟪b, w⟫ = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  by_cases h0 : b i₀ = 0 ∧ b i₁ = 0
  · refine ⟨EuclideanSpace.single i₀ 1, fun hz ↦ ?_, by
      rw [inner_eq_dotProduct, dotProduct]; simp [EuclideanSpace.single, h0.1]⟩
    have h := congrFun (congrArg WithLp.ofLp hz) i₀; simp [EuclideanSpace.single] at h
  · let w : EuclideanSpace ℝ (Fin n) :=
      (-b i₁) • EuclideanSpace.single i₀ 1 + (b i₀) • EuclideanSpace.single i₁ 1
    refine ⟨w, fun hz ↦ ?_, ?_⟩
    · have hz0 : w i₀ = 0 := by simpa using congrFun (congrArg WithLp.ofLp hz) i₀
      have hz1 : w i₁ = 0 := by simpa using congrFun (congrArg WithLp.ofLp hz) i₁
      have hwi0 : w i₀ = -b i₁ := by simp [w, EuclideanSpace.single, hne]
      have hwi1 : w i₁ = b i₀ := by simp [w, EuclideanSpace.single, hne.symm]
      exact h0 ⟨by linarith, by linarith⟩
    · have hi : ∀ i : Fin n, ⟪b, EuclideanSpace.single i (1 : ℝ)⟫ = b i := fun i ↦ by
        rw [inner_eq_dotProduct, dotProduct]; simp [EuclideanSpace.single]
      simp only [w, inner_add_right, real_inner_smul_right, hi]; ring

private lemma sq_lt_quarter_iff_abs_lt_half (r : ℝ) : r ^ 2 < 1 / 4 ↔ |r| < 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sq_lt_sq,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

private lemma exists_matsumotoNorm_congr_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin n)) :
    ∃ b' : EuclideanSpace ℝ (Fin n), ‖b'‖ ^ 2 = covectorNormSq A b ∧
      (IsMinkowskiNorm (matsumotoNorm A b) ↔ IsMinkowskiNorm (matsumotoNorm 1 b')) := by
  obtain ⟨M, hMu, rfl⟩ := exists_isUnit_transpose_mul_self_eq hA
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hMu
  have hMTdet : IsUnit Mᵀ.det := by rwa [det_transpose]
  let b' : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 ((Mᵀ)⁻¹ *ᵥ b.ofLp)
  have hMTb' : Mᵀ *ᵥ b'.ofLp = b.ofLp := by
    simp only [b', mulVec_mulVec, Matrix.mul_nonsing_inv Mᵀ hMTdet, one_mulVec]
  refine ⟨b', ?_, fun hF ↦ ?_, fun hF' ↦ ?_⟩
  · have hcongr := covectorNormSq_congr_isUnit (1 : Matrix (Fin n) (Fin n) ℝ) hMu b'
    rw [Matrix.mul_one, hMTb', WithLp.toLp_ofLp, covectorNormSq_one] at hcongr; exact hcongr.symm
  · have hcomp : matsumotoNorm 1 b' = matsumotoNorm (Mᵀ * M) b ∘ mulVecCLM M⁻¹ := by
      ext y; change _ = matsumotoNorm (Mᵀ * M) b (WithLp.toLp 2 (M⁻¹ *ᵥ y.ofLp))
      rw [matsumotoNorm_comp_mulVec, show M⁻¹ᵀ * (Mᵀ * M) * M⁻¹ = 1 by
          calc M⁻¹ᵀ * (Mᵀ * M) * M⁻¹ = (M⁻¹ᵀ * Mᵀ) * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [← transpose_mul, Matrix.mul_nonsing_inv M hMdet, transpose_one,
                Matrix.mul_one],
        show M⁻¹ᵀ *ᵥ b.ofLp = b'.ofLp by simp only [b']; rw [← Matrix.transpose_nonsing_inv M],
        WithLp.toLp_ofLp]
    rw [hcomp]; exact hF.comp_continuousLinearMap (mulVecCLM_inj_of_unit
      (isUnit_iff_exists_inv.mpr ⟨M, Matrix.nonsing_inv_mul M hMdet⟩))
  · rw [show matsumotoNorm (Mᵀ * M) b = matsumotoNorm 1 b' ∘ mulVecCLM M by
      ext y; change _ = matsumotoNorm 1 b' (WithLp.toLp 2 (M *ᵥ y.ofLp))
      rw [matsumotoNorm_comp_mulVec, Matrix.mul_one, hMTb', WithLp.toLp_ofLp]]
    exact hF'.comp_continuousLinearMap (mulVecCLM_inj_of_unit hMu)

private lemma isMinkowskiNorm_matsumotoNorm_one_of_norm_lt_half {n : ℕ}
    {b : EuclideanSpace ℝ (Fin n)} (hb : ‖b‖ < 1 / 2) : IsMinkowskiNorm (matsumotoNorm 1 b) := by
  rw [matsumotoNorm_eq_alphaBetaNorm Matrix.PosDef.one b]
  have hs_abs : ∀ {y : EuclideanSpace ℝ (Fin n)}, y ≠ 0 → |⟪b, y⟫ / ‖y‖| < 1 / 2 := fun {y} hy ↦ by
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    rw [abs_div, abs_of_pos hyn, div_lt_iff₀ hyn]
    exact lt_of_le_of_lt (abs_real_inner_le_norm b y) (mul_lt_mul_of_pos_right hb hyn)
  have hpos_ne : ∀ y ≠ (0 : EuclideanSpace ℝ (Fin n)),
      0 < alphaBetaNorm 1 b matsumotoProfile y := fun y hy ↦ by
    simp only [alphaBetaNorm_apply, hy, ↓reduceIte, riemannianNorm_one, matsumotoProfile_apply]
    exact mul_pos (norm_pos_iff.mpr hy) (inv_pos.mpr (by linarith [(abs_lt.mp (hs_abs hy)).2]))
  refine ⟨fun y ↦ by by_cases hy : y = 0 <;> [subst hy; exact (hpos_ne y hy).le]; simp,
    by simp, hpos_ne, isPosHomogeneousOn_alphaBetaNorm 1 b matsumotoProfile,
    fun y hy ↦ (contDiffAt_alphaBetaNorm_one le_rfl hy
      (contDiffAt_matsumotoProfile (by linarith [(abs_lt.mp (hs_abs hy)).2]))).contDiffWithinAt,
    fun y hy w hw ↦ ?_⟩
  set s := ⟪b, y⟫ / ‖y‖
  have hs1 : s < 1 / 2 := (abs_lt.mp (hs_abs hy)).2
  have hsne : s ≠ 1 := by linarith
  have h1ms : 0 < 1 - s := by linarith
  have h1m2s : 0 < 1 - 2 * s := by linarith
  have hform := fundamentalTensor_alphaBetaNorm_one_apply_self hy
    ((contDiffAt_matsumotoProfile hsne).of_le (by simp)) w
  dsimp only at hform; set v : EuclideanSpace ℝ (Fin n) := w - (⟪y, w⟫ / ‖y‖ ^ 2) • y
  rw [hform, matsumotoProfile_apply, deriv_matsumotoProfile hsne, deriv_deriv_matsumotoProfile hsne,
    show (1 - s)⁻¹ * ((1 - s)⁻¹ - s * ((1 - s) ^ 2)⁻¹) = (1 - 2 * s) / (1 - s) ^ 3 by
      field_simp; ring,
    show (1 - s)⁻¹ * (2 / (1 - s) ^ 3) = 2 / (1 - s) ^ 4 by field_simp]
  have ht1 : 0 ≤ (⟪y, w⟫ / ‖y‖ * (1 - s)⁻¹ + ⟪b, v⟫ * ((1 - s) ^ 2)⁻¹) ^ 2 := sq_nonneg _
  have ht2_c : 0 < (1 - 2 * s) / (1 - s) ^ 3 := div_pos h1m2s (pow_pos h1ms 3)
  have ht3 : 0 ≤ 2 / (1 - s) ^ 4 * ⟪b, v⟫ ^ 2 := by positivity
  by_cases hv : v = 0
  · have hc_ne : ⟪y, w⟫ ≠ 0 := fun hc0 ↦ hw (by simpa [v, hc0] using hv)
    have ht1_pos : 0 < (⟪y, w⟫ / ‖y‖ * (1 - s)⁻¹ + ⟪b, v⟫ * ((1 - s) ^ 2)⁻¹) ^ 2 := by
      rw [hv, inner_zero_right, zero_mul, add_zero]
      exact sq_pos_of_ne_zero (mul_ne_zero (div_ne_zero hc_ne (norm_ne_zero_iff.mpr hy))
        (inv_ne_zero h1ms.ne'))
    linarith [show 0 ≤ (1 - 2 * s) / (1 - s) ^ 3 * ‖v‖ ^ 2 by positivity]
  · linarith [mul_pos ht2_c (sq_pos_of_pos (norm_pos_iff.mpr hv))]

private lemma isMinkowskiNorm_matsumotoNorm_one_iff {n : ℕ} (hn : 2 ≤ n)
    (b : EuclideanSpace ℝ (Fin n)) : IsMinkowskiNorm (matsumotoNorm 1 b) ↔ ‖b‖ < 1 / 2 := by
  refine ⟨fun hF ↦ ?_, isMinkowskiNorm_matsumotoNorm_one_of_norm_lt_half⟩
  by_contra hge; push Not at hge
  have hb_ne : b ≠ 0 := fun h0 ↦ by simp [h0] at hge; linarith
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb_ne
  by_cases hlt1 : ‖b‖ < 1
  · obtain ⟨w, hw_ne, hbw⟩ := exists_nonzero_ortho hn b
    have hs : ⟪b, b⟫ / ‖b‖ = ‖b‖ := by
      rw [real_inner_self_eq_norm_sq, sq, mul_div_cancel_right₀ _ hb_pos.ne']
    have hform := fundamentalTensor_alphaBetaNorm_one_apply_self hb_ne
      ((contDiffAt_matsumotoProfile (by rw [hs]; linarith)).of_le (by simp)) w
    rw [← matsumotoNorm_eq_alphaBetaNorm Matrix.PosDef.one b] at hform; dsimp only at hform
    rw [show w - (⟪b, w⟫ / ‖b‖ ^ 2) • b = w by simp [hbw], hbw, hs] at hform
    simp only [zero_div, zero_mul, add_zero, sq, zero_pow two_ne_zero, mul_zero,
      matsumotoProfile_apply, deriv_matsumotoProfile (by linarith : ‖b‖ ≠ 1),
      deriv_deriv_matsumotoProfile (by linarith : ‖b‖ ≠ 1)] at hform
    have hval : fundamentalTensor (matsumotoNorm 1 b) b w w =
        (1 - 2 * ‖b‖) / (1 - ‖b‖) ^ 3 * (‖w‖ * ‖w‖) := by
      rw [hform]; have : 1 - ‖b‖ ≠ 0 := by linarith
      field_simp; ring
    have hnonpos : (1 - 2 * ‖b‖) / (1 - ‖b‖) ^ 3 * (‖w‖ * ‖w‖) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (pow_nonneg (by linarith) 3)) (mul_self_nonneg _)
    linarith [hF.fundamentalTensor_pos hb_ne hw_ne]
  · push Not at hlt1
    have hFb : matsumotoNorm 1 b b = ‖b‖ ^ 2 / (‖b‖ * (1 - ‖b‖)) := by
      simp only [matsumotoNorm_apply, hb_ne, ↓reduceIte, riemannianNorm_one,
        real_inner_self_eq_norm_sq]; congr 1; ring
    have hnonpos : ‖b‖ ^ 2 / (‖b‖ * (1 - ‖b‖)) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (mul_nonpos_of_nonneg_of_nonpos hb_pos.le (by linarith))
    linarith [hF.pos_of_ne_zero hb_ne]

/-- Sufficient strong-convexity criterion in ALL dimensions `n`: if `A.PosDef` and
`covectorNormSq A b < 1 / 4`, then `matsumotoNorm A b` is a Minkowski norm. -/
theorem isMinkowskiNorm_matsumotoNorm_of_lt_quarter {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {b : EuclideanSpace ℝ (Fin n)} (hb : covectorNormSq A b < 1 / 4) :
    IsMinkowskiNorm (matsumotoNorm A b) := by
  obtain ⟨b', hnorm_eq, hiff⟩ := exists_matsumotoNorm_congr_one hA b; rw [hiff]
  have h2 := (sq_lt_quarter_iff_abs_lt_half ‖b'‖).mp (hnorm_eq.trans_lt hb)
  exact isMinkowskiNorm_matsumotoNorm_one_of_norm_lt_half
    (by rwa [abs_of_nonneg (norm_nonneg b')] at h2)

/-- **Sharp Matsumoto Strong-Convexity Characterization.** For `n ≥ 2` and positive-definite `A`,
`matsumotoNorm A b` is a Minkowski norm if and only if `covectorNormSq A b < 1 / 4`. -/
theorem isMinkowskiNorm_matsumotoNorm_iff {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin n)) :
    IsMinkowskiNorm (matsumotoNorm A b) ↔ covectorNormSq A b < 1 / 4 := by
  obtain ⟨b', hnorm_eq, hiff⟩ := exists_matsumotoNorm_congr_one hA b
  rw [hiff, isMinkowskiNorm_matsumotoNorm_one_iff hn b', ← hnorm_eq,
    sq_lt_quarter_iff_abs_lt_half, abs_of_nonneg (norm_nonneg b')]

/-- Square-root form of `isMinkowskiNorm_matsumotoNorm_iff`: for `n ≥ 2` and `A.PosDef`,
`matsumotoNorm A b` is a Minkowski norm iff `√(covectorNormSq A b) < 1 / 2`. -/
theorem isMinkowskiNorm_matsumotoNorm_iff_sqrt {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (b : EuclideanSpace ℝ (Fin n)) :
    IsMinkowskiNorm (matsumotoNorm A b) ↔ Real.sqrt (covectorNormSq A b) < 1 / 2 := by
  rw [isMinkowskiNorm_matsumotoNorm_iff hn hA b]
  have hnn := covectorNormSq_nonneg hA b
  have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨fun hlt ↦ h14 ▸ Real.sqrt_lt_sqrt hnn hlt, fun hlt ↦ ?_⟩
  have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
  rw [Real.sq_sqrt hnn] at hsq; linarith

/-- Sufficient criterion for `minkowskiMatsumotoNorm n b` in ALL dimensions `n ≥ 0`. -/
theorem isMinkowskiNorm_minkowskiMatsumotoNorm_of_abs_lt_half {n : ℕ} {b : ℝ}
    (hb : |b| < 1 / 2) : IsMinkowskiNorm (minkowskiMatsumotoNorm n b) := by
  rw [minkowskiMatsumotoNorm_def]
  exact isMinkowskiNorm_matsumotoNorm_of_lt_quarter Matrix.PosDef.one (by
    rw [covectorNormSq_one_single, sq_lt_quarter_iff_abs_lt_half]; exact hb)

/-- Sharp strong-convexity characterization of `minkowskiMatsumotoNorm n b` for `n ≥ 1`. -/
theorem isMinkowskiNorm_minkowskiMatsumotoNorm_iff {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    IsMinkowskiNorm (minkowskiMatsumotoNorm n b) ↔ |b| < 1 / 2 := by
  rw [minkowskiMatsumotoNorm_def, isMinkowskiNorm_matsumotoNorm_iff (by omega) Matrix.PosDef.one,
    covectorNormSq_one_single, sq_lt_quarter_iff_abs_lt_half]

/-- Sharp characterization of `minkowskiMatsumotoSpace n b` as a global smooth Finsler metric
for `n ≥ 1`. -/
theorem isSmoothFinslerMetric_minkowskiMatsumotoSpace_iff {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    IsSmoothFinslerMetric (minkowskiMatsumotoSpace n b) ↔ |b| < 1 / 2 := by
  rw [minkowskiMatsumotoSpace_def, isSmoothFinslerMetric_const,
    isMinkowskiNorm_minkowskiMatsumotoNorm_iff hn b]

/-- Sharp characterization of `minkowskiMatsumoto3 b` as a global smooth Finsler metric. -/
theorem isSmoothFinslerMetric_minkowskiMatsumoto3_iff (b : ℝ) :
    IsSmoothFinslerMetric (minkowskiMatsumoto3 b) ↔ |b| < 1 / 2 :=
  isSmoothFinslerMetric_minkowskiMatsumotoSpace_iff (by omega) b

end StrongConvexity

/-! ### 5. Pullback Stability for Matsumoto Metrics -/

section PullbackStability

variable {n m : ℕ}

/-- Coordinate formula for the pullback of `matsumotoMetric A b` along any map `φ : ℝⁿ → ℝᵐ`. -/
theorem pullback_matsumotoMetric_eq
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x y : EuclideanSpace ℝ (Fin n)) :
    pullback φ (matsumotoMetric A b) x y =
      matsumotoNorm ((jacobianMatrix φ x)ᵀ * A (φ x) * jacobianMatrix φ x)
        (WithLp.toLp 2 ((jacobianMatrix φ x)ᵀ *ᵥ (b (φ x)).ofLp)) y := by
  rw [pullback_apply_eq_jacobian, matsumotoMetric_apply, matsumotoNorm_comp_mulVec]

/-- Pulling back a Matsumoto metric with `A(p).PosDef` and `covectorNormSq (A p) (b p) < 1 / 4`
along an immersion `φ : U → V` yields a Finsler metric on `U` in ALL dimensions `n, m`. -/
theorem isFinslerMetricOn_pullback_matsumotoMetric
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    {b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {V : Set (EuclideanSpace ℝ (Fin m))}
    (hUV : MapsTo φ U V) (hA : ∀ p ∈ V, (A p).PosDef)
    (hb : ∀ p ∈ V, covectorNormSq (A p) (b p) < 1 / 4) (hφ : IsImmersionOn φ U) :
    IsFinslerMetricOn (pullback φ (matsumotoMetric A b)) U :=
  IsFinslerMetricOn.pullback (fun p hp ↦
    isMinkowskiNorm_matsumotoNorm_of_lt_quarter (hA p hp) (hb p hp)) hUV hφ

/-- Pulling back `minkowskiMatsumotoSpace n b` (`|b| < 1 / 2`) along a smooth immersion `φ` on an
open set `U ⊆ ℝᵐ` yields a smooth Finsler metric on `U`. -/
theorem isSmoothFinslerMetricOn_pullback_minkowskiMatsumotoSpace {b : ℝ} (hb : |b| < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (n + 1))}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    (hφ_smooth : ContDiffOn ℝ ∞ φ U) (hφ_imm : IsImmersionOn φ U) :
    IsSmoothFinslerMetricOn (pullback φ (minkowskiMatsumotoSpace n b)) U :=
  (isSmoothFinslerMetric_const.mpr
    (isMinkowskiNorm_minkowskiMatsumotoNorm_of_abs_lt_half hb)).pullback hU (mapsTo_univ φ U)
    hφ_smooth hφ_imm

/-- Pulling back `minkowskiMatsumoto3 b` (`|b| < 1 / 2`) along a smooth immersion `φ` on an open
set `U ⊆ ℝᵐ` (in particular surfaces `m = 2`) yields a smooth Finsler metric on `U`. -/
theorem isSmoothFinslerMetricOn_pullback_minkowskiMatsumoto3 {b : ℝ} (hb : |b| < 1 / 2)
    {φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin 3)}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    (hφ_smooth : ContDiffOn ℝ ∞ φ U) (hφ_imm : IsImmersionOn φ U) :
    IsSmoothFinslerMetricOn (pullback φ (minkowskiMatsumoto3 b)) U :=
  isSmoothFinslerMetricOn_pullback_minkowskiMatsumotoSpace hb hU hφ_smooth hφ_imm

end PullbackStability

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma minkowskiMatsumotoNorm_quarter_e2 :
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1
    minkowskiMatsumotoNorm 2 (1 / 4) e₂ = 4 / 3 ∧
      minkowskiMatsumotoNorm 2 (1 / 4) (-e₂) = 4 / 5 ∧ ‖e₂‖ = 1 := by
  intro e₂
  have he₂_ne : e₂ ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrArg WithLp.ofLp h0) 2; simp [e₂, EuclideanSpace.single] at h
  have hnorm : ‖e₂‖ = 1 := by simp [e₂, PiLp.norm_single]
  have hinner : ⟪(EuclideanSpace.single (Fin.last 2) (1 / 4 : ℝ) : EuclideanSpace ℝ (Fin 3)),
      e₂⟫ = 1 / 4 := by
    rw [inner_eq_dotProduct, dotProduct, Fin.sum_univ_three]; simp [e₂, EuclideanSpace.single]
  refine ⟨?_, ?_, hnorm⟩
  · simp only [minkowskiMatsumotoNorm_apply, matsumotoNorm_apply, he₂_ne, ↓reduceIte,
      riemannianNorm_one, hnorm, hinner]; norm_num
  · simp only [minkowskiMatsumotoNorm_apply, matsumotoNorm_apply, neg_ne_zero.mpr he₂_ne,
      ↓reduceIte, riemannianNorm_one, norm_neg, hnorm, inner_neg_right, hinner]; norm_num

/-- Active witness: `minkowskiMatsumoto3 (1 / 4)` is a global smooth Finsler metric on `ℝ³`. -/
theorem isSmoothFinslerMetric_minkowskiMatsumoto3_quarter :
    IsSmoothFinslerMetric (minkowskiMatsumoto3 (1 / 4)) :=
  (isSmoothFinslerMetric_minkowskiMatsumoto3_iff (1 / 4)).mpr (by norm_num)

/-- Sharp boundary witness: for `n ≥ 1`, `minkowskiMatsumotoNorm n (1 / 2)` is NOT a Minkowski
norm (showing `< 1 / 2` cannot be weakened to `≤ 1 / 2`). -/
theorem not_isMinkowskiNorm_minkowskiMatsumotoNorm_half {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsMinkowskiNorm (minkowskiMatsumotoNorm n (1 / 2)) := by
  rw [isMinkowskiNorm_minkowskiMatsumotoNorm_iff hn]; norm_num

/-- Non-Riemannian witness: at `b = 1 / 4`, `minkowskiMatsumotoNorm 2 (1 / 4)` differs from the
Euclidean norm at `e₂ = EuclideanSpace.single 2 1` (`4 / 3 ≠ 1`). -/
theorem minkowskiMatsumotoNorm_quarter_ne_norm :
    minkowskiMatsumotoNorm 2 (1 / 4) (EuclideanSpace.single (2 : Fin 3) 1) ≠
      ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ := by
  obtain ⟨h1, _, h3⟩ := minkowskiMatsumotoNorm_quarter_e2; rw [h1, h3]; norm_num

/-- Non-reversibility witness: at `b = 1 / 4`, `F(e₂) = 4 / 3 ≠ 4 / 5 = F(-e₂)`, proving the
Matsumoto norm is genuinely asymmetric (non-reversible and non-Riemannian). -/
theorem minkowskiMatsumotoNorm_quarter_nonreversible :
    minkowskiMatsumotoNorm 2 (1 / 4) (EuclideanSpace.single (2 : Fin 3) 1) ≠
      minkowskiMatsumotoNorm 2 (1 / 4) (-EuclideanSpace.single (2 : Fin 3) 1) := by
  obtain ⟨h1, h2, _⟩ := minkowskiMatsumotoNorm_quarter_e2; rw [h1, h2]; norm_num

end Witnesses

end FinslerGeometry
