/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonlinearProgramming.DerivativeFree.Poisedness
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Inexact Linear and Quadratic Interpolation Gradient Error Bounds

Gradient error bounds on Euclidean closed balls for inexact linear (`AffineBasis`),
minimum Frobenius norm (MFN) underdetermined quadratic, and determined `\mathcal{P}_2^n`
quadratic interpolation models satisfying `|m(y_i) - f(y_i)| ≤ κ Δ²`, without requiring
an external Hessian norm bound `κ_B`.

## Main declarations

- **Symmetric operator polarization and Hessian bounds**:
  `PaperLib.Optimization.inner_symm_le_of_quadratic_le`,
  `PaperLib.Optimization.opNorm_symm_le_of_quadratic_le`,
  `PaperLib.Optimization.opNorm_hessian_le_of_abs_quadraticModel_le`,
  `PaperLib.Optimization.opNorm_mfnLagrangeHess_le`.
- **Inexact linear interpolation (`AffineBasis`)**:
  `PaperLib.Optimization.IsLinearLambdaPoised`, `PaperLib.Optimization.isLinearLambdaPoised_def`,
  `PaperLib.Optimization.isLinearLambdaPoised_iff`,
  `PaperLib.Optimization.norm_grad_sub_inexact_linear_center`,
  `PaperLib.Optimization.norm_grad_sub_inexact_linear`.
- **Inexact MFN quadratic interpolation (Hessian-free `κ_B` elimination)**:
  `PaperLib.Optimization.opNorm_hessian_inexact_mfn_le`,
  `PaperLib.Optimization.norm_grad_sub_inexact_quadratic_center`,
  `PaperLib.Optimization.norm_grad_sub_inexact_mfn`.
- **Determined `\mathcal{P}_2^n`-unisolvent quadratic models**:
  `PaperLib.Optimization.finrank_symmFrobenius`, `PaperLib.Optimization.IsQuadUnisolvent`,
  `PaperLib.Optimization.isQuadUnisolvent_def`, `PaperLib.Optimization.isQuadUnisolvent_iff`,
  `PaperLib.Optimization.isUnit_mfnKKTMatrix_of_isQuadUnisolvent`,
  `PaperLib.Optimization.eq_mfnInterpQuadratic_of_isQuadUnisolvent`,
  `PaperLib.Optimization.isLambdaPoised_of_isQuadUnisolvent`,
  `PaperLib.Optimization.norm_grad_sub_inexact_quadratic_determined`.

## References

* Anderson E. Schwertner, Francisco N. C. Sobral, *A derivative-free trust-region approach for
  Low Order-Value Optimization problems*, arXiv:2511.20783 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Matrix Set
open scoped Gradient InnerProductSpace Matrix.Norms.L2Operator

open Optimization

namespace PaperLib.Optimization

/-! ### Section 1: Symmetric Operator Polarization and Quadratic Hessian Norm Bounds -/

section Polarization

private lemma abs_quadratic_le_scaled {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : E →L[ℝ] E} {Δ M : ℝ} (hΔ : 0 < Δ)
    (hquad : ∀ v : E, ‖v‖ ≤ Δ → |⟪v, B v⟫_ℝ| ≤ M) (w : E) :
    |⟪w, B w⟫_ℝ| ≤ (M / Δ ^ 2) * ‖w‖ ^ 2 := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let c : ℝ := Δ / ‖w‖
    have hc_pos : 0 < c := div_pos hΔ hw_pos
    have hcw_norm : ‖c • w‖ ≤ Δ := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
      simp only [c, div_mul_cancel₀ _ hw_pos.ne', le_refl]
    have hq := hquad (c • w) hcw_norm
    rw [real_inner_smul_left, map_smul, real_inner_smul_right, abs_mul, abs_mul,
      abs_of_pos hc_pos] at hq
    have hscale : c * (c * |⟪w, B w⟫_ℝ|) = (Δ ^ 2 / ‖w‖ ^ 2) * |⟪w, B w⟫_ℝ| := by
      simp only [c]; ring
    rw [hscale] at hq
    have hw2_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_pos
    have hΔ2_pos : 0 < Δ ^ 2 := sq_pos_of_pos hΔ
    calc |⟪w, B w⟫_ℝ|
        = (‖w‖ ^ 2 / Δ ^ 2) * ((Δ ^ 2 / ‖w‖ ^ 2) * |⟪w, B w⟫_ℝ|) := by
          field_simp [hw2_pos.ne', hΔ2_pos.ne']
      _ ≤ (‖w‖ ^ 2 / Δ ^ 2) * M := by
          exact mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (M / Δ ^ 2) * ‖w‖ ^ 2 := by ring

/-- Bilinear polarization bound for a symmetric bounded linear operator on a real inner product
space: if `|⟪v, B v⟫_ℝ| ≤ M` on the closed ball of radius `Δ > 0`, then
`|⟪u, B v⟫_ℝ| ≤ M / Δ²` for all `‖u‖ ≤ 1`, `‖v‖ ≤ 1`. -/
theorem inner_symm_le_of_quadratic_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : E →L[ℝ] E} (hsym : ∀ u v : E, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ)
    {Δ M : ℝ} (hΔ : 0 < Δ) (hM : 0 ≤ M)
    (hquad : ∀ v : E, ‖v‖ ≤ Δ → |⟪v, B v⟫_ℝ| ≤ M)
    {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |⟪u, B v⟫_ℝ| ≤ M / Δ ^ 2 := by
  have hpol : 4 * ⟪u, B v⟫_ℝ = ⟪u + v, B (u + v)⟫_ℝ - ⟪u - v, B (u - v)⟫_ℝ := by
    have hvu : ⟪v, B u⟫_ℝ = ⟪u, B v⟫_ℝ := by
      rw [real_inner_comm, hsym u v]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, hvu]
    ring
  have h1 := abs_quadratic_le_scaled hΔ hquad (u + v)
  have h2 := abs_quadratic_le_scaled hΔ hquad (u - v)
  have hpara : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    have hp := parallelogram_law_with_norm ℝ u v
    linarith
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  have h4 : 4 * |⟪u, B v⟫_ℝ| ≤ |⟪u + v, B (u + v)⟫_ℝ| + |⟪u - v, B (u - v)⟫_ℝ| := by
    have := abs_sub ⟪u + v, B (u + v)⟫_ℝ ⟪u - v, B (u - v)⟫_ℝ
    rw [← hpol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this
    exact this
  nlinarith [div_nonneg hM (sq_nonneg Δ)]

/-- Operator norm bound from quadratic form bounds on `closedBall 0 Δ`: if `B : E →L[ℝ] E` is
symmetric and `|⟪v, B v⟫_ℝ| ≤ M` for all `‖v‖ ≤ Δ`, then `‖B‖ ≤ M / Δ²`. -/
theorem opNorm_symm_le_of_quadratic_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : E →L[ℝ] E} (hsym : ∀ u v : E, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ)
    {Δ M : ℝ} (hΔ : 0 < Δ) (hM : 0 ≤ M)
    (hquad : ∀ v : E, ‖v‖ ≤ Δ → |⟪v, B v⟫_ℝ| ≤ M) :
    ‖B‖ ≤ M / Δ ^ 2 := by
  refine B.opNorm_le_bound (div_nonneg hM (sq_nonneg Δ)) fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let v' : E := (‖v‖⁻¹) • v
    have hv'_norm : ‖v'‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    by_cases hBv : B v = 0
    · rw [hBv, norm_zero]; exact mul_nonneg (div_nonneg hM (sq_nonneg Δ)) hv_pos.le
    · have hBv_pos : 0 < ‖B v‖ := norm_pos_iff.mpr hBv
      let u : E := (‖B v‖⁻¹) • B v
      have hu_norm : ‖u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hBv_pos, inv_mul_cancel₀ hBv_pos.ne']
      have hin := inner_symm_le_of_quadratic_le hsym hΔ hM hquad hu_norm hv'_norm
      have hid : ⟪u, B v'⟫_ℝ = ‖B v‖ / ‖v‖ := by
        simp only [u, v', map_smul, real_inner_smul_left, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp [hBv_pos.ne', hv_pos.ne']
      rw [hid, abs_of_nonneg (div_nonneg hBv_pos.le hv_pos.le),
        div_le_iff₀ hv_pos] at hin
      exact hin

/-- Quadratic model Hessian norm bound from uniform value bounds on `Metric.closedBall x₀ Δ`:
if `B` is symmetric and `|quadraticModel c g B x₀ x| ≤ Λ` on `Metric.closedBall x₀ Δ`, then
`‖B‖ ≤ 4 * Λ / Δ²`. -/
theorem opNorm_hessian_le_of_abs_quadraticModel_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} {g : E} {B : E →L[ℝ] E}
    (hsym : ∀ u v : E, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ) {x₀ : E} {Δ Λ : ℝ}
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ)
    (hbound : ∀ x ∈ Metric.closedBall x₀ Δ, |quadraticModel c g B x₀ x| ≤ Λ) :
    ‖B‖ ≤ 4 * Λ / Δ ^ 2 := by
  refine opNorm_symm_le_of_quadratic_le hsym hΔ (by positivity) fun v hv ↦ ?_
  have hp : x₀ + v ∈ Metric.closedBall x₀ Δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hv
  have hm : x₀ - v ∈ Metric.closedBall x₀ Δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv
  have h0 : x₀ ∈ Metric.closedBall x₀ Δ := Metric.mem_closedBall_self hΔ.le
  have hvp := quadraticModel_add c g B x₀ v
  have hvm : quadraticModel c g B x₀ (x₀ - v) =
      c - ⟪g, v⟫_ℝ + (1 / 2 : ℝ) * ⟪v, B v⟫_ℝ := by
    rw [sub_eq_add_neg, quadraticModel_add, inner_neg_right, map_neg, inner_neg_left,
      inner_neg_right, neg_neg]; ring
  have hv0 : quadraticModel c g B x₀ x₀ = c := quadraticModel_self c g B x₀
  have hid : ⟪v, B v⟫_ℝ =
      quadraticModel c g B x₀ (x₀ + v) + quadraticModel c g B x₀ (x₀ - v) -
        2 * quadraticModel c g B x₀ x₀ := by
    rw [hvp, hvm, hv0]; ring
  have hb1 := hbound (x₀ + v) hp
  have hb2 := hbound (x₀ - v) hm
  have hb0 := hbound x₀ h0
  calc |⟪v, B v⟫_ℝ|
      = |quadraticModel c g B x₀ (x₀ + v) + quadraticModel c g B x₀ (x₀ - v) -
          2 * quadraticModel c g B x₀ x₀| := by rw [hid]
    _ ≤ |quadraticModel c g B x₀ (x₀ + v) + quadraticModel c g B x₀ (x₀ - v)| +
          |2 * quadraticModel c g B x₀ x₀| := abs_sub _ _
    _ ≤ (|quadraticModel c g B x₀ (x₀ + v)| + |quadraticModel c g B x₀ (x₀ - v)|) +
          2 * |quadraticModel c g B x₀ x₀| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (Λ + Λ) + 2 * Λ := by linarith [hb1, hb2, hb0]
    _ = 4 * Λ := by ring

private lemma toEuclideanCLM_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix.SymmFrobenius ι) (u v : EuclideanSpace ℝ ι) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) X.toMatrix u, v⟫_ℝ =
      ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) X.toMatrix v⟫_ℝ := by
  conv_lhs => rw [real_inner_comm]
  rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM, Matrix.dotProduct_mulVec]
  nth_rw 1 [← X.transpose_toMatrix]
  rw [Matrix.vecMul_transpose, dotProduct_comm]

/-- Spectral norm bound on every minimum Frobenius norm Lagrange polynomial Hessian under
`IsLambdaPoised x₀ nodes Δ Λ`: `‖mfnLagrangeHess‖ ≤ 4 * Λ / Δ²`. -/
theorem opNorm_mfnLagrangeHess_le {ι m : Type*} [Fintype ι] [Fintype m]
    [DecidableEq ι] [DecidableEq m] {x₀ : EuclideanSpace ℝ ι}
    {nodes : m → EuclideanSpace ℝ ι} {Δ Λ : ℝ}
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hpoised : IsLambdaPoised x₀ nodes Δ Λ) (i : m) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (mfnLagrangeHess (mfnShift x₀ nodes) i).toMatrix‖ ≤
      4 * Λ / Δ ^ 2 := by
  refine opNorm_hessian_le_of_abs_quadraticModel_le
    (c := mfnLagrangeConst (mfnShift x₀ nodes) i)
    (g := mfnLagrangeGrad (mfnShift x₀ nodes) i) (x₀ := x₀)
    (toEuclideanCLM_isSymm (mfnLagrangeHess (mfnShift x₀ nodes) i)) hΔ hΛ ?_
  intro x hx
  rw [← mfnLagrangePoly_def]
  exact ((isLambdaPoised_iff ..).mp hpoised).2 i x hx

end Polarization

/-! ### Section 2: Inexact Linear Interpolation Error Bounds (`AffineBasis`) -/

section LinearInexact

variable {ι m : Type*} [Fintype ι]

/-- `Λ`-poisedness of an affine basis `b : AffineBasis m ℝ (EuclideanSpace ℝ ι)` on the closed
ball `Metric.closedBall x₀ Δ`: every barycentric coordinate functional satisfies `|b.coord i x| ≤ Λ`
for all `x ∈ Metric.closedBall x₀ Δ`. -/
@[expose] def IsLinearLambdaPoised (b : AffineBasis m ℝ (EuclideanSpace ℝ ι))
    (x₀ : EuclideanSpace ℝ ι) (Δ Λ : ℝ) : Prop :=
  ∀ i : m, ∀ x ∈ Metric.closedBall x₀ Δ, |b.coord i x| ≤ Λ

lemma isLinearLambdaPoised_def (b : AffineBasis m ℝ (EuclideanSpace ℝ ι))
    (x₀ : EuclideanSpace ℝ ι) (Δ Λ : ℝ) :
    IsLinearLambdaPoised b x₀ Δ Λ =
      (∀ i : m, ∀ x ∈ Metric.closedBall x₀ Δ, |b.coord i x| ≤ Λ) := rfl

lemma isLinearLambdaPoised_iff (b : AffineBasis m ℝ (EuclideanSpace ℝ ι))
    (x₀ : EuclideanSpace ℝ ι) (Δ Λ : ℝ) :
    IsLinearLambdaPoised b x₀ Δ Λ ↔
      ∀ i : m, ∀ x ∈ Metric.closedBall x₀ Δ, |b.coord i x| ≤ Λ := Iff.rfl

variable [Fintype m]

private lemma sum_affineBasis_coord_mul_affine (b : AffineBasis m ℝ (EuclideanSpace ℝ ι))
    (x₀ : EuclideanSpace ℝ ι) (α₀ : ℝ) (α : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    ∑ i : m, (α₀ + ⟪α, b i - x₀⟫_ℝ) * b.coord i x = α₀ + ⟪α, x - x₀⟫_ℝ := by
  have hsum1 : ∑ i : m, b.coord i x = 1 := b.sum_coord_apply_eq_one x
  have hcomb : Finset.univ.affineCombination ℝ b (fun i ↦ b.coord i x) = x :=
    b.affineCombination_coord_eq_self x
  have hlin : ∑ i : m, b.coord i x • (b i - x₀) = x - x₀ := by
    have h := Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      Finset.univ (fun i ↦ b.coord i x) b hsum1 x₀
    rw [hcomb, Finset.weightedVSubOfPoint_apply, vadd_eq_add] at h
    simp only [vsub_eq_sub] at h
    exact eq_sub_of_add_eq h.symm
  calc ∑ i : m, (α₀ + ⟪α, b i - x₀⟫_ℝ) * b.coord i x
      = ∑ i : m, (α₀ * b.coord i x + b.coord i x * ⟪α, b i - x₀⟫_ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
    _ = α₀ * (∑ i : m, b.coord i x) + ⟪α, ∑ i : m, b.coord i x • (b i - x₀)⟫_ℝ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, inner_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right]
    _ = α₀ + ⟪α, x - x₀⟫_ℝ := by rw [hsum1, mul_one, hlin]

/-- Gradient error bound at the center `x₀` for an inexact linear interpolation model
`quadraticModel c g 0 x₀` on a `Λ`-poised affine basis `b` in `Metric.closedBall x₀ Δ`. -/
theorem norm_grad_sub_inexact_linear_center {f : EuclideanSpace ℝ ι → ℝ}
    {x₀ : EuclideanSpace ℝ ι} {b : AffineBasis m ℝ (EuclideanSpace ℝ ι)}
    {Δ Λ L κ c : ℝ} {g : EuclideanSpace ℝ ι}
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    (hf : ∀ x ∈ Metric.closedBall x₀ Δ, DifferentiableAt ℝ f x)
    (hlip : ∀ u ∈ Metric.closedBall x₀ Δ, ∀ v ∈ Metric.closedBall x₀ Δ,
      ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hnodes : ∀ i : m, b i ∈ Metric.closedBall x₀ Δ)
    (hpoised : IsLinearLambdaPoised b x₀ Δ Λ)
    (hinterp : ∀ i : m, |quadraticModel c g 0 x₀ (b i) - f (b i)| ≤ κ * Δ ^ 2) :
    ‖∇ f x₀ - g‖ ≤ ((Fintype.card m : ℝ) * Λ * (L / 2 + κ)) * Δ := by
  by_cases hdiff0 : g - ∇ f x₀ = 0
  · rw [show ∇ f x₀ - g = 0 by rw [← neg_sub, hdiff0, neg_zero], norm_zero]; positivity
  · have hnorm_pos : 0 < ‖g - ∇ f x₀‖ := norm_pos_iff.mpr hdiff0
    let u : EuclideanSpace ℝ ι := (‖g - ∇ f x₀‖⁻¹ : ℝ) • (g - ∇ f x₀)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_pos, inv_mul_cancel₀ hnorm_pos.ne']
    have hpos_ball : x₀ + Δ • u ∈ Metric.closedBall x₀ Δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hΔ.le, hu_norm, mul_one]
    have hneg_ball : x₀ + -(Δ • u) ∈ Metric.closedBall x₀ Δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hΔ.le, hu_norm, mul_one]
    let η : m → ℝ := fun i ↦ (c - f x₀) + ⟪g - ∇ f x₀, b i - x₀⟫_ℝ
    have hη_bound : ∀ i : m, |η i| ≤ (L / 2 + κ) * Δ ^ 2 := fun i ↦ by
      set yi := b i - x₀
      have hyi_norm : ‖yi‖ ≤ Δ := Metric.mem_closedBall.mp (hnodes i)
      have hx_eq : b i = x₀ + yi := (add_sub_cancel x₀ (b i)).symm
      have hdesc := abs_sub_sub_inner_le_half_mul_norm_sq hΔ.le hyi_norm hf hlip
      rw [← hx_eq] at hdesc
      have hlin_val : c + ⟪g, yi⟫_ℝ = quadraticModel c g 0 x₀ (b i) := by
        rw [quadraticModel_zero_operator]
      have hid : η i = (quadraticModel c g 0 x₀ (b i) - f (b i)) +
          (f (b i) - f x₀ - ⟪∇ f x₀, yi⟫_ℝ) := by
        dsimp only [η]; rw [← hlin_val, inner_sub_left]; ring
      have hyi_sq : ‖yi‖ ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (norm_nonneg yi) hyi_norm 2
      calc |η i|
          ≤ |quadraticModel c g 0 x₀ (b i) - f (b i)| +
              |f (b i) - f x₀ - ⟪∇ f x₀, yi⟫_ℝ| := by rw [hid]; exact abs_add_le _ _
        _ ≤ κ * Δ ^ 2 + (L / 2) * ‖yi‖ ^ 2 := add_le_add (hinterp i) hdesc
        _ ≤ κ * Δ ^ 2 + (L / 2) * Δ ^ 2 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hyi_sq (div_nonneg hL zero_le_two))
        _ = (L / 2 + κ) * Δ ^ 2 := by ring
    have haff_pos := sum_affineBasis_coord_mul_affine b x₀ (c - f x₀) (g - ∇ f x₀) (x₀ + Δ • u)
    have haff_neg := sum_affineBasis_coord_mul_affine b x₀ (c - f x₀) (g - ∇ f x₀)
      (x₀ + -(Δ • u))
    rw [add_sub_cancel_left, inner_smul_right] at haff_pos
    rw [add_sub_cancel_left, inner_neg_right, inner_smul_right] at haff_neg
    have hinner_u : ⟪g - ∇ f x₀, u⟫_ℝ = ‖g - ∇ f x₀‖ := by
      simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hnorm_pos.ne']
    have hdiff_eq : Δ * ‖g - ∇ f x₀‖ =
        ∑ i : m, η i * ((b.coord i (x₀ + Δ • u) - b.coord i (x₀ + -(Δ • u))) / 2) := by
      have hsub : (∑ i : m, η i * b.coord i (x₀ + Δ • u)) -
          (∑ i : m, η i * b.coord i (x₀ + -(Δ • u))) =
          2 * (Δ * ‖g - ∇ f x₀‖) := by
        dsimp only [η]; rw [haff_pos, haff_neg, hinner_u]; ring
      rw [← Finset.sum_sub_distrib] at hsub
      have hsum_half :
          (∑ i : m, (η i * b.coord i (x₀ + Δ • u) - η i * b.coord i (x₀ + -(Δ • u)))) / 2 =
            ∑ i : m, η i * ((b.coord i (x₀ + Δ • u) - b.coord i (x₀ + -(Δ • u))) / 2) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hterm_bound : ∀ i : m,
        |η i * ((b.coord i (x₀ + Δ • u) - b.coord i (x₀ + -(Δ • u))) / 2)| ≤
          ((L / 2 + κ) * Δ ^ 2) * Λ := fun i ↦ by
      rw [abs_mul]
      have hL_half : |(b.coord i (x₀ + Δ • u) - b.coord i (x₀ + -(Δ • u))) / 2| ≤ Λ := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [hpoised i (x₀ + Δ • u) hpos_ball, hpoised i (x₀ + -(Δ • u)) hneg_ball,
          abs_sub (b.coord i (x₀ + Δ • u)) (b.coord i (x₀ + -(Δ • u)))]
      exact mul_le_mul (hη_bound i) hL_half (abs_nonneg _) (by positivity)
    have hprod_le : Δ * ‖g - ∇ f x₀‖ ≤
        (Fintype.card m : ℝ) * (((L / 2 + κ) * Δ ^ 2) * Λ) := by
      rw [(abs_of_nonneg (by positivity : 0 ≤ Δ * ‖g - ∇ f x₀‖)).symm, hdiff_eq]
      calc |∑ i : m, η i * ((b.coord i (x₀ + Δ • u) - b.coord i (x₀ + -(Δ • u))) / 2)|
          ≤ ∑ i : m, |η i * ((b.coord i (x₀ + Δ • u) - b.coord i (x₀ + -(Δ • u))) / 2)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : m, ((L / 2 + κ) * Δ ^ 2) * Λ := Finset.sum_le_sum fun i _ ↦ hterm_bound i
        _ = (Fintype.card m : ℝ) * (((L / 2 + κ) * Δ ^ 2) * Λ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [norm_sub_rev]; nlinarith

/-- Uniform gradient error bound on `Metric.closedBall x₀ Δ` for an inexact linear interpolation
model `quadraticModel c g 0 x₀` on a `Λ`-poised affine basis `b`:
`∀ x ∈ Metric.closedBall x₀ Δ, ‖∇ f x - ∇ (quadraticModel c g 0 x₀) x‖ ≤
  (L + (Fintype.card m : ℝ) * Λ * (L / 2 + κ)) * Δ`. -/
theorem norm_grad_sub_inexact_linear {f : EuclideanSpace ℝ ι → ℝ}
    {x₀ : EuclideanSpace ℝ ι} {b : AffineBasis m ℝ (EuclideanSpace ℝ ι)}
    {Δ Λ L κ c : ℝ} {g : EuclideanSpace ℝ ι}
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    (hf : ∀ x ∈ Metric.closedBall x₀ Δ, DifferentiableAt ℝ f x)
    (hlip : ∀ u ∈ Metric.closedBall x₀ Δ, ∀ v ∈ Metric.closedBall x₀ Δ,
      ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hnodes : ∀ i : m, b i ∈ Metric.closedBall x₀ Δ)
    (hpoised : IsLinearLambdaPoised b x₀ Δ Λ)
    (hinterp : ∀ i : m, |quadraticModel c g 0 x₀ (b i) - f (b i)| ≤ κ * Δ ^ 2)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Metric.closedBall x₀ Δ) :
    ‖∇ f x - ∇ (quadraticModel c g 0 x₀) x‖ ≤
      (L + (Fintype.card m : ℝ) * Λ * (L / 2 + κ)) * Δ := by
  have hx₀ : x₀ ∈ Metric.closedBall x₀ Δ := Metric.mem_closedBall_self hΔ.le
  have hgrad_m : ∇ (quadraticModel c g 0 x₀) x = g := by
    rw [gradient_quadraticModel c g (fun u v ↦ by simp) x₀ x, zero_apply, add_zero]
  have hcenter := norm_grad_sub_inexact_linear_center hΔ hΛ hL hκ hf hlip hnodes hpoised hinterp
  have hfx := (hlip x hx x₀ hx₀).trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) hL)
  rw [hgrad_m]
  calc ‖∇ f x - g‖
      = ‖(∇ f x - ∇ f x₀) + (∇ f x₀ - g)‖ := by abel_nf
    _ ≤ ‖∇ f x - ∇ f x₀‖ + ‖∇ f x₀ - g‖ := norm_add_le _ _
    _ ≤ L * Δ + ((Fintype.card m : ℝ) * Λ * (L / 2 + κ)) * Δ := add_le_add hfx hcenter
    _ = (L + (Fintype.card m : ℝ) * Λ * (L / 2 + κ)) * Δ := by ring

end LinearInexact

/-! ### Section 3: Inexact MFN Quadratic Interpolation Error Bounds (`κ_B` Elimination) -/

section MFNInexact

variable {ι m : Type*} [Fintype ι] [Fintype m] [DecidableEq ι] [DecidableEq m]

private lemma mfnHessian_mfnInterpQuadratic_sub_affine (x₀ : EuclideanSpace ℝ ι)
    (nodes : m → EuclideanSpace ℝ ι) (hW : IsUnit (mfnKKTMatrix (mfnShift x₀ nodes)))
    (vals : m → ℝ) (α₀ : ℝ) (α : EuclideanSpace ℝ ι) :
    let y := mfnShift x₀ nodes
    let sol := (mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim vals 0
    mfnHessianFromMult y (sol ∘ Sum.inl) =
      ∑ i : m, (vals i - (α₀ + ⟪α, nodes i - x₀⟫_ℝ)) • mfnLagrangeHess y i := by
  intro y sol
  let r_aff : m → ℝ := fun i ↦ α₀ + ⟪α, nodes i - x₀⟫_ℝ
  have hKKT_aff : mfnKKTMatrix y *ᵥ
      Sum.elim (0 : m → ℝ) (Sum.elim (fun _ : Unit ↦ α₀) α.ofLp) = Sum.elim r_aff 0 := by
    rw [mfnKKTMatrix_mulVec_shift_iff]
    refine ⟨by simp, by simp, fun i ↦ ?_⟩
    rw [mfnHessianFromMult_zero, map_zero, map_zero, quadraticModel_zero_operator]
  have hsol_aff : (mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim r_aff 0 =
      Sum.elim (0 : m → ℝ) (Sum.elim (fun _ : Unit ↦ α₀) α.ofLp) := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hW
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW), one_mulVec, hKKT_aff]
  have hdiff_vec : (Sum.elim (vals - r_aff) 0 : m ⊕ (Unit ⊕ ι) → ℝ) =
      Sum.elim vals 0 - Sum.elim r_aff 0 := by
    funext u; rcases u with i | v <;> simp
  have hsol_diff : (mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim (vals - r_aff) 0 =
      sol - Sum.elim (0 : m → ℝ) (Sum.elim (fun _ : Unit ↦ α₀) α.ofLp) := by
    rw [hdiff_vec, mulVec_sub, hsol_aff]
  have hlam_eq : (sol ∘ Sum.inl : m → ℝ) =
      ((mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim (vals - r_aff) 0) ∘ Sum.inl := by
    rw [hsol_diff]; funext i; simp
  have hr_decomp : (Sum.elim (vals - r_aff) 0 : m ⊕ (Unit ⊕ ι) → ℝ) =
      ∑ i : m, (vals i - r_aff i) • Sum.elim (Pi.single i (1 : ℝ)) 0 := by
    funext u; rcases u with j | v <;> simp [Finset.sum_apply, Pi.single_apply]
  have hsol_sum : (mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim (vals - r_aff) 0 =
      ∑ i : m, (vals i - r_aff i) • mfnLagrangeSol y i := by
    change (mfnKKTMatrix y)⁻¹.mulVecLin (Sum.elim (vals - r_aff) 0) = _
    rw [hr_decomp, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, Matrix.mulVecLin_apply, mfnLagrangeSol_def]
  have hlam_sum : (sol ∘ Sum.inl : m → ℝ) =
      ∑ i : m, (vals i - r_aff i) • mfnLagrangeMult y i := by
    rw [hlam_eq]; funext j; simp [hsol_sum, Finset.sum_apply]
  rw [hlam_sum, mfnHessianFromMult_def]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mfnLagrangeHess_def,
    mfnHessianFromMult_def, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- Hessian operator norm bound for an inexact minimum Frobenius norm quadratic interpolant,
eliminating any external `κ_B` hypothesis: if `IsLambdaPoised x₀ nodes Δ Λ` and
`|vals i - f (nodes i)| ≤ κ Δ²`, then the MFN interpolant Hessian satisfies
`‖H‖ ≤ 4 * (Fintype.card m : ℝ) * Λ * (L / 2 + κ)`. -/
theorem opNorm_hessian_inexact_mfn_le {f : EuclideanSpace ℝ ι → ℝ}
    {x₀ : EuclideanSpace ℝ ι} {nodes : m → EuclideanSpace ℝ ι}
    {Δ Λ L κ : ℝ} (vals : m → ℝ)
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    (hf : ∀ x ∈ Metric.closedBall x₀ Δ, DifferentiableAt ℝ f x)
    (hlip : ∀ u ∈ Metric.closedBall x₀ Δ, ∀ v ∈ Metric.closedBall x₀ Δ,
      ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hnodes : ∀ i : m, nodes i ∈ Metric.closedBall x₀ Δ)
    (hpoised : IsLambdaPoised x₀ nodes Δ Λ)
    (hvals : ∀ i : m, |vals i - f (nodes i)| ≤ κ * Δ ^ 2) :
    let y := mfnShift x₀ nodes
    let sol := (mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim vals 0
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (mfnHessianFromMult y (sol ∘ Sum.inl)).toMatrix‖ ≤
      4 * (Fintype.card m : ℝ) * Λ * (L / 2 + κ) := by
  intro y sol
  have hH_eq := mfnHessian_mfnInterpQuadratic_sub_affine x₀ nodes
    ((isLambdaPoised_iff ..).mp hpoised).1 vals (f x₀) (∇ f x₀)
  change mfnHessianFromMult y (sol ∘ Sum.inl) =
      ∑ i : m, (vals i - (f x₀ + ⟪∇ f x₀, nodes i - x₀⟫_ℝ)) • mfnLagrangeHess y i at hH_eq
  have hr_bound : ∀ i : m, |vals i - (f x₀ + ⟪∇ f x₀, nodes i - x₀⟫_ℝ)| ≤ (L / 2 + κ) * Δ ^ 2 :=
    fun i ↦ by
      set yi := nodes i - x₀
      have hyi_norm : ‖yi‖ ≤ Δ := Metric.mem_closedBall.mp (hnodes i)
      have hx_eq : nodes i = x₀ + yi := (add_sub_cancel x₀ (nodes i)).symm
      have hdesc := abs_sub_sub_inner_le_half_mul_norm_sq hΔ.le hyi_norm hf hlip
      rw [← hx_eq] at hdesc
      have hyi_sq : ‖yi‖ ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (norm_nonneg yi) hyi_norm 2
      have hid : vals i - (f x₀ + ⟪∇ f x₀, yi⟫_ℝ) =
          (vals i - f (nodes i)) + (f (nodes i) - f x₀ - ⟪∇ f x₀, yi⟫_ℝ) := by ring
      calc |vals i - (f x₀ + ⟪∇ f x₀, yi⟫_ℝ)|
          ≤ |vals i - f (nodes i)| + |f (nodes i) - f x₀ - ⟪∇ f x₀, yi⟫_ℝ| := by
              rw [hid]; exact abs_add_le _ _
        _ ≤ κ * Δ ^ 2 + (L / 2) * ‖yi‖ ^ 2 := add_le_add (hvals i) hdesc
        _ ≤ κ * Δ ^ 2 + (L / 2) * Δ ^ 2 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hyi_sq (div_nonneg hL zero_le_two))
        _ = (L / 2 + κ) * Δ ^ 2 := by ring
  have hlin : (Matrix.toEuclideanCLM (𝕜 := ℝ) (mfnHessianFromMult y (sol ∘ Sum.inl)).toMatrix) =
      ∑ i : m, (vals i - (f x₀ + ⟪∇ f x₀, nodes i - x₀⟫_ℝ)) •
        Matrix.toEuclideanCLM (𝕜 := ℝ) (mfnLagrangeHess y i).toMatrix := by
    rw [hH_eq, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.SymmFrobenius.toMatrix.map_smul, map_smul]
  rw [hlin]
  calc ‖∑ i : m, (vals i - (f x₀ + ⟪∇ f x₀, nodes i - x₀⟫_ℝ)) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) (mfnLagrangeHess y i).toMatrix‖
      ≤ ∑ i : m, ‖(vals i - (f x₀ + ⟪∇ f x₀, nodes i - x₀⟫_ℝ)) •
          Matrix.toEuclideanCLM (𝕜 := ℝ) (mfnLagrangeHess y i).toMatrix‖ := norm_sum_le _ _
    _ ≤ ∑ _i : m, ((L / 2 + κ) * Δ ^ 2) * (4 * Λ / Δ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hr_bound i) (opNorm_mfnLagrangeHess_le hΔ hΛ hpoised i)
            (norm_nonneg _) (by positivity)
    _ = (Fintype.card m : ℝ) * (((L / 2 + κ) * Δ ^ 2) * (4 * Λ / Δ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 4 * (Fintype.card m : ℝ) * Λ * (L / 2 + κ) := by
          have hΔ2 : Δ ^ 2 ≠ 0 := pow_ne_zero 2 hΔ.ne'
          field_simp [hΔ2]

omit [Fintype m] [DecidableEq ι] [DecidableEq m] in
private lemma abs_affine_defect_inexact {f : EuclideanSpace ℝ ι → ℝ}
    {x₀ : EuclideanSpace ℝ ι} {nodes : m → EuclideanSpace ℝ ι}
    {Δ L κ_B κ c : ℝ} {g : EuclideanSpace ℝ ι}
    {G : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hΔ : 0 ≤ Δ) (hL : 0 ≤ L) (hκB : 0 ≤ κ_B)
    (hf : ∀ x ∈ Metric.closedBall x₀ Δ, DifferentiableAt ℝ f x)
    (hlip : ∀ u ∈ Metric.closedBall x₀ Δ, ∀ v ∈ Metric.closedBall x₀ Δ,
      ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hnodes : ∀ i : m, nodes i ∈ Metric.closedBall x₀ Δ)
    (hinterp : ∀ i : m, |quadraticModel c g G x₀ (nodes i) - f (nodes i)| ≤ κ * Δ ^ 2)
    (hG : ‖G‖ ≤ κ_B) (i : m) :
    |(c - f x₀) + ⟪g - ∇ f x₀, nodes i - x₀⟫_ℝ| ≤ ((L + κ_B) / 2 + κ) * Δ ^ 2 := by
  set yi := nodes i - x₀
  have hyi_norm : ‖yi‖ ≤ Δ := Metric.mem_closedBall.mp (hnodes i)
  have hx_eq : nodes i = x₀ + yi := (add_sub_cancel x₀ (nodes i)).symm
  have hdesc := abs_sub_sub_inner_le_half_mul_norm_sq hΔ hyi_norm hf hlip
  rw [← hx_eq] at hdesc
  have hG_quad : |(1 / 2 : ℝ) * ⟪yi, G yi⟫_ℝ| ≤ (κ_B / 2) * Δ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hyi_sq : ‖yi‖ ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (norm_nonneg yi) hyi_norm 2
    have h1 : |⟪yi, G yi⟫_ℝ| ≤ κ_B * Δ ^ 2 := by
      calc |⟪yi, G yi⟫_ℝ| ≤ ‖yi‖ * ‖G yi‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖yi‖ * (‖G‖ * ‖yi‖) := mul_le_mul_of_nonneg_left (G.le_opNorm yi) (norm_nonneg _)
        _ = ‖G‖ * ‖yi‖ ^ 2 := by ring
        _ ≤ κ_B * Δ ^ 2 := mul_le_mul hG hyi_sq (sq_nonneg _) hκB
    linarith
  have hq : quadraticModel c g G x₀ (nodes i) = c + ⟪g, yi⟫_ℝ + (1 / 2 : ℝ) * ⟪yi, G yi⟫_ℝ := by
    rw [quadraticModel_def]
  have hid : (c - f x₀) + ⟪g - ∇ f x₀, yi⟫_ℝ =
      (quadraticModel c g G x₀ (nodes i) - f (nodes i)) +
        (f (nodes i) - f x₀ - ⟪∇ f x₀, yi⟫_ℝ) - (1 / 2 : ℝ) * ⟪yi, G yi⟫_ℝ := by
    rw [hq, inner_sub_left]; ring
  have hyi_sq : ‖yi‖ ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (norm_nonneg yi) hyi_norm 2
  calc |(c - f x₀) + ⟪g - ∇ f x₀, yi⟫_ℝ|
      ≤ |quadraticModel c g G x₀ (nodes i) - f (nodes i)| +
          |f (nodes i) - f x₀ - ⟪∇ f x₀, yi⟫_ℝ| + |(1 / 2 : ℝ) * ⟪yi, G yi⟫_ℝ| := by
          rw [hid]
          linarith [abs_sub ((quadraticModel c g G x₀ (nodes i) - f (nodes i)) +
              (f (nodes i) - f x₀ - ⟪∇ f x₀, yi⟫_ℝ)) ((1 / 2 : ℝ) * ⟪yi, G yi⟫_ℝ),
            abs_add_le (quadraticModel c g G x₀ (nodes i) - f (nodes i))
              (f (nodes i) - f x₀ - ⟪∇ f x₀, yi⟫_ℝ)]
    _ ≤ κ * Δ ^ 2 + (L / 2) * ‖yi‖ ^ 2 + (κ_B / 2) * Δ ^ 2 :=
        add_le_add (add_le_add (hinterp i) hdesc) hG_quad
    _ ≤ κ * Δ ^ 2 + (L / 2) * Δ ^ 2 + (κ_B / 2) * Δ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hyi_sq (by linarith : 0 ≤ L / 2)]
    _ = ((L + κ_B) / 2 + κ) * Δ ^ 2 := by ring

/-- Inexact quadratic model gradient error at the center `x₀` given Hessian norm `‖G‖ ≤ κ_B`. -/
theorem norm_grad_sub_inexact_quadratic_center {f : EuclideanSpace ℝ ι → ℝ}
    {x₀ : EuclideanSpace ℝ ι} {nodes : m → EuclideanSpace ℝ ι}
    {Δ Λ L κ_B κ c : ℝ} {g : EuclideanSpace ℝ ι}
    {G : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hκB : 0 ≤ κ_B) (hκ : 0 ≤ κ)
    (hf : ∀ x ∈ Metric.closedBall x₀ Δ, DifferentiableAt ℝ f x)
    (hlip : ∀ u ∈ Metric.closedBall x₀ Δ, ∀ v ∈ Metric.closedBall x₀ Δ,
      ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hnodes : ∀ i : m, nodes i ∈ Metric.closedBall x₀ Δ)
    (hpoised : IsLambdaPoised x₀ nodes Δ Λ)
    (hinterp : ∀ i : m, |quadraticModel c g G x₀ (nodes i) - f (nodes i)| ≤ κ * Δ ^ 2)
    (hG : ‖G‖ ≤ κ_B) :
    ‖∇ f x₀ - g‖ ≤ ((Fintype.card m : ℝ) * Λ * ((L + κ_B) / 2 + κ)) * Δ := by
  by_cases hdiff0 : g - ∇ f x₀ = 0
  · rw [show ∇ f x₀ - g = 0 by rw [← neg_sub, hdiff0, neg_zero], norm_zero]; positivity
  · have hnorm_pos : 0 < ‖g - ∇ f x₀‖ := norm_pos_iff.mpr hdiff0
    let u : EuclideanSpace ℝ ι := (‖g - ∇ f x₀‖⁻¹ : ℝ) • (g - ∇ f x₀)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm_pos, inv_mul_cancel₀ hnorm_pos.ne']
    have hpos_ball : x₀ + Δ • u ∈ Metric.closedBall x₀ Δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hΔ.le, hu_norm, mul_one]
    have hneg_ball : x₀ + -(Δ • u) ∈ Metric.closedBall x₀ Δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hΔ.le, hu_norm, mul_one]
    obtain ⟨hW, hLag_bound⟩ := (isLambdaPoised_iff ..).mp hpoised
    let η : m → ℝ := fun i ↦ (c - f x₀) + ⟪g - ∇ f x₀, nodes i - x₀⟫_ℝ
    have haff_pos := sum_mfnLagrangePoly_mul_affine hW (c - f x₀) (g - ∇ f x₀) (x₀ + Δ • u)
    have haff_neg := sum_mfnLagrangePoly_mul_affine hW (c - f x₀) (g - ∇ f x₀) (x₀ + -(Δ • u))
    rw [add_sub_cancel_left, inner_smul_right] at haff_pos
    rw [add_sub_cancel_left, inner_neg_right, inner_smul_right] at haff_neg
    have hinner_u : ⟪g - ∇ f x₀, u⟫_ℝ = ‖g - ∇ f x₀‖ := by
      simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hnorm_pos.ne']
    have hdiff_eq : Δ * ‖g - ∇ f x₀‖ =
        ∑ i : m, η i * ((mfnLagrangePoly x₀ nodes i (x₀ + Δ • u) -
          mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u))) / 2) := by
      have hsub : (∑ i : m, η i * mfnLagrangePoly x₀ nodes i (x₀ + Δ • u)) -
          (∑ i : m, η i * mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u))) =
          2 * (Δ * ‖g - ∇ f x₀‖) := by dsimp only [η]; rw [haff_pos, haff_neg, hinner_u]; ring
      rw [← Finset.sum_sub_distrib] at hsub
      have hsum_half :
          (∑ i : m, (η i * mfnLagrangePoly x₀ nodes i (x₀ + Δ • u) -
              η i * mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u)))) / 2 =
            ∑ i : m, η i * ((mfnLagrangePoly x₀ nodes i (x₀ + Δ • u) -
              mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u))) / 2) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    have hterm_bound : ∀ i : m,
        |η i * ((mfnLagrangePoly x₀ nodes i (x₀ + Δ • u) -
          mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u))) / 2)| ≤
          (((L + κ_B) / 2 + κ) * Δ ^ 2) * Λ := fun i ↦ by
      rw [abs_mul]
      have hη := abs_affine_defect_inexact hΔ.le hL hκB hf hlip hnodes hinterp hG i
      have hL_half : |(mfnLagrangePoly x₀ nodes i (x₀ + Δ • u) -
          mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u))) / 2| ≤ Λ := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [hLag_bound i (x₀ + Δ • u) hpos_ball, hLag_bound i (x₀ + -(Δ • u)) hneg_ball,
          abs_sub (mfnLagrangePoly x₀ nodes i (x₀ + Δ • u))
            (mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u)))]
      exact mul_le_mul hη hL_half (abs_nonneg _) (by positivity)
    have hprod_le : Δ * ‖g - ∇ f x₀‖ ≤
        (Fintype.card m : ℝ) * ((((L + κ_B) / 2 + κ) * Δ ^ 2) * Λ) := by
      rw [(abs_of_nonneg (by positivity : 0 ≤ Δ * ‖g - ∇ f x₀‖)).symm, hdiff_eq]
      calc |∑ i : m, η i * ((mfnLagrangePoly x₀ nodes i (x₀ + Δ • u) -
              mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u))) / 2)|
          ≤ ∑ i : m, |η i * ((mfnLagrangePoly x₀ nodes i (x₀ + Δ • u) -
              mfnLagrangePoly x₀ nodes i (x₀ + -(Δ • u))) / 2)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : m, (((L + κ_B) / 2 + κ) * Δ ^ 2) * Λ :=
            Finset.sum_le_sum fun i _ ↦ hterm_bound i
        _ = (Fintype.card m : ℝ) * ((((L + κ_B) / 2 + κ) * Δ ^ 2) * Λ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [norm_sub_rev]; nlinarith

/-- Uniform gradient error bound on `Metric.closedBall x₀ Δ` for an inexact minimum Frobenius
norm quadratic interpolant `mfnInterpQuadratic x₀ nodes vals`, without any external `κ_B`
hypothesis (`κ_B = 4 * |m| * Λ * (L / 2 + κ)` is proved internally from `IsLambdaPoised`):
`‖∇ f x - ∇ (mfnInterpQuadratic x₀ nodes vals) x‖ ≤
  (L + |m| * Λ * ((L + κ_B) / 2 + κ) + κ_B) * Δ`. -/
theorem norm_grad_sub_inexact_mfn {f : EuclideanSpace ℝ ι → ℝ}
    {x₀ : EuclideanSpace ℝ ι} {nodes : m → EuclideanSpace ℝ ι}
    {Δ Λ L κ : ℝ} (vals : m → ℝ)
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    (hf : ∀ x ∈ Metric.closedBall x₀ Δ, DifferentiableAt ℝ f x)
    (hlip : ∀ u ∈ Metric.closedBall x₀ Δ, ∀ v ∈ Metric.closedBall x₀ Δ,
      ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hnodes : ∀ i : m, nodes i ∈ Metric.closedBall x₀ Δ)
    (hpoised : IsLambdaPoised x₀ nodes Δ Λ)
    (hvals : ∀ i : m, |vals i - f (nodes i)| ≤ κ * Δ ^ 2)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Metric.closedBall x₀ Δ) :
    let κ_B : ℝ := 4 * (Fintype.card m : ℝ) * Λ * (L / 2 + κ)
    ‖∇ f x - ∇ (mfnInterpQuadratic x₀ nodes vals) x‖ ≤
      (L + (Fintype.card m : ℝ) * Λ * ((L + κ_B) / 2 + κ) + κ_B) * Δ := by
  intro κ_B
  have hκB : 0 ≤ κ_B := by positivity
  set y := mfnShift x₀ nodes
  set sol := (mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim vals 0
  let c : ℝ := sol (Sum.inr (Sum.inl ()))
  let g : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun k ↦ sol (Sum.inr (Sum.inr k)))
  let H : Matrix.SymmFrobenius ι := mfnHessianFromMult y (sol ∘ Sum.inl)
  let B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix
  have hmq : mfnInterpQuadratic x₀ nodes vals = quadraticModel c g B x₀ := by
    funext z; exact mfnInterpQuadratic_def x₀ nodes vals z
  have hinterp : ∀ i : m, |quadraticModel c g B x₀ (nodes i) - f (nodes i)| ≤ κ * Δ ^ 2 := by
    intro i
    have hsat : mfnKKTMatrix y *ᵥ Sum.elim (sol ∘ Sum.inl) (Sum.elim (fun _ ↦ c) g.ofLp) =
        Sum.elim vals 0 := by
      have hvec : Sum.elim (sol ∘ Sum.inl) (Sum.elim (fun _ ↦ c) g.ofLp) = sol := by
        funext u; rcases u with j | (⟨⟩ | k) <;> rfl
      rw [hvec]; dsimp only [sol]; rw [mulVec_mulVec,
        mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp ((isLambdaPoised_iff ..).mp hpoised).1),
        one_mulVec]
    have hq_i : quadraticModel c g B x₀ (nodes i) = vals i :=
      ((mfnKKTMatrix_mulVec_shift_iff x₀ nodes vals (sol ∘ Sum.inl) c g).mp hsat).2.2 i
    rw [hq_i]; exact hvals i
  have hB : ‖B‖ ≤ κ_B :=
    opNorm_hessian_inexact_mfn_le vals hΔ hΛ hL hκ hf hlip hnodes hpoised hvals
  have hcenter :=
    norm_grad_sub_inexact_quadratic_center hΔ hΛ hL hκB hκ hf hlip hnodes hpoised hinterp hB
  have hx₀ : x₀ ∈ Metric.closedBall x₀ Δ := Metric.mem_closedBall_self hΔ.le
  have hfx := (hlip x hx x₀ hx₀).trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) hL)
  have hBx : ‖B (x - x₀)‖ ≤ κ_B * Δ := by
    calc ‖B (x - x₀)‖ ≤ ‖B‖ * ‖x - x₀‖ := B.le_opNorm _
      _ ≤ κ_B * Δ := mul_le_mul hB (Metric.mem_closedBall.mp hx) (norm_nonneg _) hκB
  have hgrad_m : ∇ (mfnInterpQuadratic x₀ nodes vals) x = g + B (x - x₀) := by
    rw [hmq]
    exact gradient_quadraticModel c g (fun u v ↦ toEuclideanCLM_isSymm H u v) x₀ x
  rw [hgrad_m]
  calc ‖∇ f x - (g + B (x - x₀))‖
      = ‖(∇ f x - ∇ f x₀) + (∇ f x₀ - g) - B (x - x₀)‖ := by abel_nf
    _ ≤ ‖(∇ f x - ∇ f x₀) + (∇ f x₀ - g)‖ + ‖B (x - x₀)‖ := norm_sub_le _ _
    _ ≤ (‖∇ f x - ∇ f x₀‖ + ‖∇ f x₀ - g‖) + ‖B (x - x₀)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (L * Δ + ((Fintype.card m : ℝ) * Λ * ((L + κ_B) / 2 + κ)) * Δ) + κ_B * Δ :=
        add_le_add (add_le_add hfx hcenter) hBx
    _ = (L + (Fintype.card m : ℝ) * Λ * ((L + κ_B) / 2 + κ) + κ_B) * Δ := by ring

end MFNInexact

/-! ### Section 4: Determined `\mathcal{P}_2^n`-Unisolvent Quadratic Models -/

section DeterminedQuadratic

variable {ι m : Type*}

private def upperTriCard (n : ℕ) : ℕ :=
  ∑ i : Fin n, (n - i.val)

private lemma upperTriCard_eq (n : ℕ) : 2 * upperTriCard n = n * (n + 1) := by
  induction n with
  | zero => simp [upperTriCard]
  | succ k ih =>
      simp only [upperTriCard, Fin.sum_univ_succ]
      have hshift : ∑ i : Fin k, (k + 1 - (Fin.succ i).val) = ∑ i : Fin k, (k - i.val) :=
        Finset.sum_congr rfl fun i _ ↦ by simp
      have h0 : k + 1 - (0 : Fin (k + 1)).val = k + 1 := by simp
      rw [h0, hshift]
      change 2 * (k + 1 + upperTriCard k) = (k + 1) * (k + 1 + 1)
      linarith

private lemma finrank_symmFrobenius_fin (n : ℕ) :
    Module.finrank ℝ (Matrix.SymmFrobenius (Fin n)) = n * (n + 1) / 2 := by
  let U : Type := { p : Fin n × Fin n // p.1 ≤ p.2 }
  let basisMap : (U → ℝ) →ₗ[ℝ] Matrix.SymmFrobenius (Fin n) :=
    { toFun := fun c ↦ ∑ p : U, c p • Matrix.SymmFrobenius.symmSingle p.val.1 p.val.2
      map_add' := fun a b ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hcoeff : ∀ (c : U → ℝ) (i j : Fin n) (hij : i ≤ j),
      (basisMap c).toMatrix i j = c ⟨(i, j), hij⟩ := fun c i j hij ↦ by
    simp only [basisMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
      Matrix.SymmFrobenius.toMatrix.map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    have hterm : ∀ p : U,
        c p * (if (i = p.val.1 ∧ j = p.val.2) ∨ (i = p.val.2 ∧ j = p.val.1) then (1 : ℝ) else 0) =
          if p = ⟨(i, j), hij⟩ then c ⟨(i, j), hij⟩ else 0 := fun ⟨⟨p1, p2⟩, hp12⟩ ↦ by
      have hiff : ((i = p1 ∧ j = p2) ∨ (i = p2 ∧ j = p1)) ↔
          (⟨(p1, p2), hp12⟩ : U) = ⟨(i, j), hij⟩ := by
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rfl
          · exact Subtype.ext (Prod.ext (le_antisymm hp12 hij) (le_antisymm hij hp12))
        · intro h
          obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val h)
          exact Or.inl ⟨h1.symm, h2.symm⟩
      by_cases h : (⟨(p1, p2), hp12⟩ : U) = ⟨(i, j), hij⟩
      · have h' : (i = p1 ∧ j = p2) ∨ (i = p2 ∧ j = p1) := hiff.mpr h
        simp only [h', h, ↓reduceIte, mul_one]
      · have h' : ¬((i = p1 ∧ j = p2) ∨ (i = p2 ∧ j = p1)) := fun hc ↦ h (hiff.mp hc)
        simp only [h', h, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl fun p _ ↦ hterm p]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hbij : Function.Bijective basisMap := by
    refine ⟨fun a b hab ↦ ?_, fun X ↦ ?_⟩
    · funext ⟨⟨i, j⟩, hij⟩
      have h := congrArg (fun Y : Matrix.SymmFrobenius (Fin n) ↦ Y.toMatrix i j) hab
      rwa [hcoeff a i j hij, hcoeff b i j hij] at h
    · refine ⟨fun p ↦ X.toMatrix p.val.1 p.val.2, Matrix.SymmFrobenius.ext fun i j ↦ ?_⟩
      wlog hij : i ≤ j generalizing i j
      · rw [(basisMap _).toMatrix_apply_comm i j, X.toMatrix_apply_comm i j]
        exact this j i (le_of_not_ge hij)
      · exact hcoeff (fun p ↦ X.toMatrix p.val.1 p.val.2) i j hij
  have e : (U → ℝ) ≃ₗ[ℝ] Matrix.SymmFrobenius (Fin n) := LinearEquiv.ofBijective basisMap hbij
  rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card]
  have hcard : Fintype.card U = upperTriCard n := by
    have heq : U ≃ Σ i : Fin n, { j : Fin n // i ≤ j } :=
      { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨i, ⟨j, hij⟩⟩
        invFun := fun ⟨i, ⟨j, hij⟩⟩ ↦ ⟨(i, j), hij⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Fintype.card_congr heq, Fintype.card_sigma, upperTriCard]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq2 : { j : Fin n // i ≤ j } ≃ Fin (n - i.val) :=
      { toFun := fun ⟨j, hj⟩ ↦ ⟨j.val - i.val, by omega⟩
        invFun := fun k ↦ ⟨⟨i.val + k.val, by omega⟩, Fin.mk_le_mk.mpr (by omega)⟩
        left_inv := fun ⟨j, hj⟩ ↦ by ext; have : i.val ≤ j.val := hj; simp; omega
        right_inv := fun k ↦ by ext; simp }
    exact (Fintype.card_congr heq2).trans (Fintype.card_fin _)
  rw [hcard, ← upperTriCard_eq n]
  omega

/-- Dimension of the symmetric matrix space `Matrix.SymmFrobenius ι` over `ℝ`:
`Module.finrank ℝ (Matrix.SymmFrobenius ι) = Fintype.card ι * (Fintype.card ι + 1) / 2`. -/
theorem finrank_symmFrobenius (ι : Type*) [Fintype ι] :
    Module.finrank ℝ (Matrix.SymmFrobenius ι) = Fintype.card ι * (Fintype.card ι + 1) / 2 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let reindex : Matrix.SymmFrobenius ι ≃ₗ[ℝ] Matrix.SymmFrobenius (Fin (Fintype.card ι)) :=
    { toFun := fun X ↦ Matrix.SymmFrobenius.ofIsSymm
        (Matrix.reindex e e X.toMatrix) (Matrix.ext fun a b ↦ by
          simp [Matrix.reindex_apply, X.toMatrix_apply_comm])
      invFun := fun Y ↦ Matrix.SymmFrobenius.ofIsSymm
        (Matrix.reindex e.symm e.symm Y.toMatrix) (Matrix.ext fun a b ↦ by
          simp [Matrix.reindex_apply, Y.toMatrix_apply_comm])
      map_add' := fun X Y ↦ by
        apply Matrix.SymmFrobenius.toMatrix_injective
        ext i j; simp [Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      map_smul' := fun r X ↦ by
        apply Matrix.SymmFrobenius.toMatrix_injective
        ext i j; simp [Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      left_inv := fun X ↦ by
        apply Matrix.SymmFrobenius.toMatrix_injective
        ext i j; simp [Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      right_inv := fun Y ↦ by
        apply Matrix.SymmFrobenius.toMatrix_injective
        ext i j; simp [Matrix.SymmFrobenius.toMatrix_ofIsSymm] }
  rw [reindex.finrank_eq, finrank_symmFrobenius_fin]

/-- Unisolvency of `nodes : m → EuclideanSpace ℝ ι` for degree-`≤ 2` polynomials `\mathcal{P}_2^n`:
no nonzero quadratic triple `(c, g, H)` with symmetric `H` vanishes on all `nodes i`. -/
@[expose] def IsQuadUnisolvent [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) (nodes : m → EuclideanSpace ℝ ι) : Prop :=
  ∀ (c : ℝ) (g : EuclideanSpace ℝ ι) (H : Matrix.SymmFrobenius ι),
    (∀ i : m, quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ (nodes i) = 0) →
    c = 0 ∧ g = 0 ∧ H = 0

lemma isQuadUnisolvent_def [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) (nodes : m → EuclideanSpace ℝ ι) :
    IsQuadUnisolvent x₀ nodes =
      (∀ (c : ℝ) (g : EuclideanSpace ℝ ι) (H : Matrix.SymmFrobenius ι),
        (∀ i : m, quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ (nodes i) = 0) →
        c = 0 ∧ g = 0 ∧ H = 0) := rfl

lemma isQuadUnisolvent_iff [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) (nodes : m → EuclideanSpace ℝ ι) :
    IsQuadUnisolvent x₀ nodes ↔
      (∀ (c : ℝ) (g : EuclideanSpace ℝ ι) (H : Matrix.SymmFrobenius ι),
        (∀ i : m, quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ (nodes i) = 0) →
        c = 0 ∧ g = 0 ∧ H = 0) := Iff.rfl

private noncomputable def quadEvalLin [Fintype ι] [DecidableEq ι]
    (x₀ : EuclideanSpace ℝ ι) (nodes : m → EuclideanSpace ℝ ι) :
    (Matrix.SymmFrobenius ι × EuclideanSpace ℝ ι × ℝ) →ₗ[ℝ] (m → ℝ) where
  toFun p i := quadraticModel p.2.2 p.2.1 (Matrix.toEuclideanCLM (𝕜 := ℝ) p.1.toMatrix) x₀ (nodes i)
  map_add' p q := by
    rcases p with ⟨H₁, g₁, c₁⟩; rcases q with ⟨H₂, g₂, c₂⟩; funext i
    simp only [Pi.add_apply, Prod.mk_add_mk, Matrix.SymmFrobenius.toMatrix.map_add,
      map_add, quadraticModel_def, inner_add_left, add_apply, inner_add_right]; ring
  map_smul' r p := by
    rcases p with ⟨H, g, c⟩; funext i
    simp only [Pi.smul_apply, Prod.smul_mk, smul_eq_mul, RingHom.id_apply,
      Matrix.SymmFrobenius.toMatrix.map_smul, map_smul, quadraticModel_def,
      real_inner_smul_left, smul_apply, real_inner_smul_right]; ring

private lemma bijective_quadEvalLin [Fintype ι] [Fintype m] [DecidableEq ι]
    {x₀ : EuclideanSpace ℝ ι} {nodes : m → EuclideanSpace ℝ ι}
    (hcard : Fintype.card m = Fintype.card ι * (Fintype.card ι + 3) / 2 + 1)
    (hunis : IsQuadUnisolvent x₀ nodes) :
    Function.Bijective (quadEvalLin x₀ nodes) := by
  have hinj : Function.Injective (quadEvalLin x₀ nodes) := by
    rw [injective_iff_map_eq_zero]
    intro ⟨H, g, c⟩ hp
    have hc : ∀ i : m,
        quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ (nodes i) = 0 :=
      fun i ↦ congrFun hp i
    obtain ⟨hc0, hg0, hH0⟩ := hunis c g H hc
    exact Prod.ext hH0 (Prod.ext hg0 hc0)
  have hfin : Module.finrank ℝ (Matrix.SymmFrobenius ι × EuclideanSpace ℝ ι × ℝ) =
      Module.finrank ℝ (m → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, finrank_symmFrobenius,
      finrank_euclideanSpace, Module.finrank_self, Module.finrank_fintype_fun_eq_card, hcard]
    have hmul : Fintype.card ι * (Fintype.card ι + 3) =
        Fintype.card ι * (Fintype.card ι + 1) + 2 * Fintype.card ι := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]; omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

/-- Any `\mathcal{P}_2^n`-unisolvent determined stencil of cardinality
`n (n + 3) / 2 + 1` has nonsingular MFN KKT matrix `mfnKKTMatrix (mfnShift x₀ nodes)`. -/
theorem isUnit_mfnKKTMatrix_of_isQuadUnisolvent [Fintype ι] [Fintype m]
    [DecidableEq ι] [DecidableEq m]
    {x₀ : EuclideanSpace ℝ ι} {nodes : m → EuclideanSpace ℝ ι}
    (hcard : Fintype.card m = Fintype.card ι * (Fintype.card ι + 3) / 2 + 1)
    (hunis : IsQuadUnisolvent x₀ nodes) :
    IsUnit (mfnKKTMatrix (mfnShift x₀ nodes)) := by
  rw [isUnit_mfnKKTMatrix_iff]
  have hbij := bijective_quadEvalLin hcard hunis
  refine ⟨fun v hv ↦ ?_, fun lam hcoord hH ↦ ?_⟩
  · let c : ℝ := v (Sum.inl ())
    let g : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun k ↦ v (Sum.inr k))
    have hq : ∀ i : m,
        quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) (0 : Matrix.SymmFrobenius ι).toMatrix)
          x₀ (nodes i) = 0 := fun i ↦ by
      rw [map_zero, map_zero, quadraticModel_zero_operator]
      have hvi := congrFun hv i
      rw [Pi.zero_apply] at hvi
      have hmul_eq : ((mfnCoordBlock (mfnShift x₀ nodes))ᵀ *ᵥ v) i =
          c + ⟪nodes i - x₀, g⟫_ℝ := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
          Fintype.sum_unique, mfnCoordBlock_apply_inl, mfnCoordBlock_apply_inr, mfnShift_apply,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        simp only [c, g, show (default : Unit) = () from rfl, one_mul]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hmul_eq, real_inner_comm] at hvi
      exact hvi
    obtain ⟨hc0, hg0, _⟩ := hunis c g 0 hq
    funext u; rcases u with ⟨⟩ | k
    · exact hc0
    · exact congrArg (fun z : EuclideanSpace ℝ ι ↦ z.ofLp k) hg0
  · obtain ⟨hsum, hy⟩ := (mfnCoordBlock_mulVec_eq_zero_iff (mfnShift x₀ nodes) lam).mp hcoord
    funext j
    obtain ⟨⟨H, g, c⟩, hp⟩ := hbij.2 (Pi.single j (1 : ℝ))
    have hkill : ∑ i : m, lam i * ((Pi.single j (1 : ℝ) : m → ℝ) i) = 0 := by
      have hval : ∑ i : m, lam i * ((Pi.single j (1 : ℝ) : m → ℝ) i) =
          c * (∑ i : m, lam i) + ⟪g, ∑ i : m, lam i • mfnShift x₀ nodes i⟫_ℝ +
            (1 / 2 : ℝ) * inner ℝ (mfnHessianFromMult (mfnShift x₀ nodes) lam) H := by
        rw [Finset.mul_sum, inner_sum, mfnHessianFromMult_def, sum_inner, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hpi := congrFun hp i
        change quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ (nodes i) =
          (Pi.single j (1 : ℝ) : m → ℝ) i at hpi
        rw [← hpi, quadraticModel_def, real_inner_smul_right, real_inner_smul_left,
          Matrix.SymmFrobenius.inner_outerSelf_eq_toEuclideanLin, ← Matrix.toEuclideanCLM_apply]
        simp only [mfnShift_apply]; ring
      rw [hval, hsum, hy, hH, mul_zero, inner_zero_right, inner_zero_left, mul_zero,
        add_zero, add_zero]
    simpa [Pi.single_apply] using hkill

/-- Uniqueness on a determined `\mathcal{P}_2^n`-unisolvent stencil: every quadratic model
`quadraticModel c g (Matrix.toEuclideanCLM H.toMatrix) x₀` coincides identically with
`mfnInterpQuadratic x₀ nodes (fun i ↦ quadraticModel ... (nodes i))`. -/
theorem eq_mfnInterpQuadratic_of_isQuadUnisolvent [Fintype ι] [Fintype m]
    [DecidableEq ι] [DecidableEq m]
    {x₀ : EuclideanSpace ℝ ι} {nodes : m → EuclideanSpace ℝ ι}
    (hcard : Fintype.card m = Fintype.card ι * (Fintype.card ι + 3) / 2 + 1)
    (hunis : IsQuadUnisolvent x₀ nodes) (c : ℝ) (g : EuclideanSpace ℝ ι)
    (H : Matrix.SymmFrobenius ι) :
    quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ =
      mfnInterpQuadratic x₀ nodes
        (fun i ↦ quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ (nodes i)) := by
  have hW := isUnit_mfnKKTMatrix_of_isQuadUnisolvent hcard hunis
  set y := mfnShift x₀ nodes
  let vals : m → ℝ := fun i ↦
    quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ (nodes i)
  set sol := (mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim vals 0
  let c' : ℝ := sol (Sum.inr (Sum.inl ()))
  let g' : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun k ↦ sol (Sum.inr (Sum.inr k)))
  let H' : Matrix.SymmFrobenius ι := mfnHessianFromMult y (sol ∘ Sum.inl)
  have hsat : mfnKKTMatrix y *ᵥ Sum.elim (sol ∘ Sum.inl) (Sum.elim (fun _ ↦ c') g'.ofLp) =
      Sum.elim vals 0 := by
    have hvec : Sum.elim (sol ∘ Sum.inl) (Sum.elim (fun _ ↦ c') g'.ofLp) = sol := by
      funext u; rcases u with j | (⟨⟩ | k) <;> rfl
    rw [hvec]; dsimp only [sol]; rw [mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW), one_mulVec]
  have hinterp' := ((mfnKKTMatrix_mulVec_shift_iff x₀ nodes vals (sol ∘ Sum.inl) c' g').mp hsat).2.2
  have hdiff : ∀ i : m,
      quadraticModel (c - c') (g - g')
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (H - H').toMatrix) x₀ (nodes i) = 0 := fun i ↦ by
    have ha : vals i =
        quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ (nodes i) := rfl
    have hb := hinterp' i
    rw [Matrix.SymmFrobenius.toMatrix.map_sub, map_sub]
    simp only [quadraticModel_def, inner_sub_left, sub_apply,
      inner_sub_right] at ha hb ⊢
    linarith
  obtain ⟨hc0, hg0, hH0⟩ := hunis (c - c') (g - g') (H - H') hdiff
  have hc_eq : c = c' := sub_eq_zero.mp hc0
  have hg_eq : g = g' := sub_eq_zero.mp hg0
  have hH_eq : H = H' := sub_eq_zero.mp hH0
  funext x
  rw [mfnInterpQuadratic_def]
  change quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ x =
    quadraticModel c' g' (Matrix.toEuclideanCLM (𝕜 := ℝ) H'.toMatrix) x₀ x
  rw [hc_eq, hg_eq, hH_eq]

/-- Equivalence between `Λ`-poisedness of any determined `\mathcal{P}_2^n`-unisolvent stencil
and `IsLambdaPoised x₀ nodes Δ Λ` via the unique quadratic Lagrange polynomials. -/
theorem isLambdaPoised_of_isQuadUnisolvent [Fintype ι] [Fintype m]
    [DecidableEq ι] [DecidableEq m]
    {x₀ : EuclideanSpace ℝ ι} {nodes : m → EuclideanSpace ℝ ι} {Δ Λ : ℝ}
    (hcard : Fintype.card m = Fintype.card ι * (Fintype.card ι + 3) / 2 + 1)
    (hunis : IsQuadUnisolvent x₀ nodes)
    (hlag : ∀ i : m, ∃ (c : ℝ) (g : EuclideanSpace ℝ ι) (H : Matrix.SymmFrobenius ι),
      (∀ j : m, quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ (nodes j) =
        if j = i then 1 else 0) ∧
      ∀ x ∈ Metric.closedBall x₀ Δ,
        |quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ x| ≤ Λ) :
    IsLambdaPoised x₀ nodes Δ Λ := by
  have hW := isUnit_mfnKKTMatrix_of_isQuadUnisolvent hcard hunis
  rw [isLambdaPoised_iff]
  refine ⟨hW, fun i x hx ↦ ?_⟩
  obtain ⟨c, g, H, hkr, hbd⟩ := hlag i
  have heq := eq_mfnInterpQuadratic_of_isQuadUnisolvent hcard hunis c g H
  have hval : (fun j : m ↦
      quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ (nodes j)) =
      fun j ↦ if j = i then (1 : ℝ) else 0 := funext hkr
  have hlag_eq : mfnLagrangePoly x₀ nodes i x =
      quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ x := by
    have hx_eq := congrFun heq x
    rw [hval, ← sum_smul_mfnLagrangePoly_eq] at hx_eq
    have hsum : ∑ j : m, (if j = i then (1 : ℝ) else 0) * mfnLagrangePoly x₀ nodes j x =
        mfnLagrangePoly x₀ nodes i x := by
      simp [Finset.sum_ite_eq']
    linarith
  rw [hlag_eq]; exact hbd x hx

/-- Uniform gradient error bound on `Metric.closedBall x₀ Δ` for any inexact determined quadratic
interpolant on a `Λ`-poised `\mathcal{P}_2^n`-unisolvent stencil of size `n (n + 3) / 2 + 1`,
yielding `κ_g = O(n⁴)`. -/
theorem norm_grad_sub_inexact_quadratic_determined {f : EuclideanSpace ℝ ι → ℝ}
    [Fintype ι] [Fintype m] [DecidableEq ι] [DecidableEq m]
    {x₀ : EuclideanSpace ℝ ι} {nodes : m → EuclideanSpace ℝ ι}
    {Δ Λ L κ c : ℝ} {g : EuclideanSpace ℝ ι} {H : Matrix.SymmFrobenius ι}
    (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    (hcard : Fintype.card m = Fintype.card ι * (Fintype.card ι + 3) / 2 + 1)
    (hunis : IsQuadUnisolvent x₀ nodes)
    (hf : ∀ x ∈ Metric.closedBall x₀ Δ, DifferentiableAt ℝ f x)
    (hlip : ∀ u ∈ Metric.closedBall x₀ Δ, ∀ v ∈ Metric.closedBall x₀ Δ,
      ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hnodes : ∀ i : m, nodes i ∈ Metric.closedBall x₀ Δ)
    (hlag : ∀ i : m, ∃ (c_i : ℝ) (g_i : EuclideanSpace ℝ ι) (H_i : Matrix.SymmFrobenius ι),
      (∀ j : m, quadraticModel c_i g_i
        (Matrix.toEuclideanCLM (𝕜 := ℝ) H_i.toMatrix) x₀ (nodes j) =
        if j = i then 1 else 0) ∧
      ∀ x ∈ Metric.closedBall x₀ Δ,
        |quadraticModel c_i g_i (Matrix.toEuclideanCLM (𝕜 := ℝ) H_i.toMatrix) x₀ x| ≤ Λ)
    (hinterp : ∀ i : m,
      |quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ (nodes i) -
        f (nodes i)| ≤ κ * Δ ^ 2)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Metric.closedBall x₀ Δ) :
    let κ_B : ℝ := 4 * (Fintype.card m : ℝ) * Λ * (L / 2 + κ)
    ‖∇ f x - ∇ (quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀) x‖ ≤
      (L + (Fintype.card m : ℝ) * Λ * ((L + κ_B) / 2 + κ) + κ_B) * Δ := by
  intro κ_B
  have hpoised := isLambdaPoised_of_isQuadUnisolvent hcard hunis hlag
  let vals : m → ℝ := fun i ↦
    quadraticModel c g (Matrix.toEuclideanCLM (𝕜 := ℝ) H.toMatrix) x₀ (nodes i)
  have heq := eq_mfnInterpQuadratic_of_isQuadUnisolvent hcard hunis c g H
  rw [heq]
  exact norm_grad_sub_inexact_mfn vals hΔ hΛ hL hκ hf hlip hnodes hpoised hinterp hx

end DeterminedQuadratic

/-! ### Section 5: Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

/-- Concrete `Fin 2` inexact linear interpolation gradient error witness on an orthogonal
simplex (`0`, `(1, 0)`, `(0, 1)`) of radius `Δ = 1`. -/
private theorem finTwo_inexact_linear_error_witness :
    ∃ (b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2))) (g : EuclideanSpace ℝ (Fin 2)),
      IsLinearLambdaPoised b 0 1 3 ∧
      (∀ i : Fin 3, b i ∈ Metric.closedBall 0 1) ∧
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ‖∇ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x -
          ∇ (quadraticModel 0 g 0 0) x‖ ≤
          (1 + 3 * 3 * (1 / 2 + 1)) * 1) := by
  let v0 : EuclideanSpace ℝ (Fin 2) := 0
  let v1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let v2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let pts : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![v0, v1, v2]
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ pts 0, Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : (Finset.univ : Finset { x : Fin 3 // x ≠ 0 }) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    have hc' : c ⟨1, by decide⟩ • (v1 - v0) + c ⟨2, by decide⟩ • (v2 - v0) = 0 := by
      simpa [hsum, Finset.sum_pair, vsub_eq_sub, pts] using hc
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) hc'
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hc'
    simp only [v0, v1, v2, sub_zero, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, WithLp.ofLp_zero, Pi.zero_apply, EuclideanSpace.single,
      PiLp.single_apply, Fin.isValue] at h0 h1
    rcases i with ⟨j, hj⟩
    fin_cases j
    · exact absurd rfl hj
    · simpa using h0
    · simpa using h1
  let b : AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) := ⟨pts, hind,
    (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hind).mpr
      (by rw [finrank_euclideanSpace_fin]; simp)⟩
  have hb : ∀ j : Fin 3, b j = pts j := fun _ ↦ rfl
  have hpoised_b : IsLinearLambdaPoised b 0 1 3 := by
    intro i x hx
    have hnorm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hcx : ∀ j : Fin 2, |x.ofLp j| ≤ 1 := fun j ↦
      (PiLp.norm_apply_le x j).trans hnorm
    have haff : x = Finset.univ.affineCombination ℝ b
        ![1 - x.ofLp 0 - x.ofLp 1, x.ofLp 0, x.ofLp 1] := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _
        (by simp [Fin.sum_univ_three]; ring)]
      ext k
      simp only [Fin.sum_univ_three, hb, pts, v0, v1, v2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, WithLp.ofLp_add, WithLp.ofLp_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, EuclideanSpace.single]
      fin_cases k <;> simp
    have hcoord : ∀ j : Fin 3,
        b.coord j x = ![1 - x.ofLp 0 - x.ofLp 1, x.ofLp 0, x.ofLp 1] j := fun j ↦ by
      conv_lhs => rw [haff]
      rw [b.coord_apply_combination_of_mem (Finset.mem_univ j)
        (by simp [Fin.sum_univ_three]; ring)]
    fin_cases i
    · change |b.coord 0 x| ≤ 3; rw [hcoord 0]; simp only [Matrix.cons_val_zero]
      linarith [abs_sub (1 - x.ofLp 0) (x.ofLp 1), abs_sub 1 (x.ofLp 0),
        abs_of_pos (by norm_num : (0 : ℝ) < 1), hcx 0, hcx 1]
    · change |b.coord 1 x| ≤ 3; rw [hcoord 1]; simp only [Matrix.cons_val_one]
      exact (hcx 0).trans (by norm_num)
    · change |b.coord 2 x| ≤ 3; rw [hcoord 2]; simp only [Matrix.cons_val_two]
      exact (hcx 1).trans (by norm_num)
  have hnodes_b : ∀ i : Fin 3, b i ∈ Metric.closedBall 0 1 := fun i ↦ by
    fin_cases i
    · change b 0 ∈ Metric.closedBall 0 1
      simp [hb, pts, v0, Metric.mem_closedBall]
    · change b 1 ∈ Metric.closedBall 0 1
      simp [hb, pts, v1, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.single,
        PiLp.norm_single]
    · change b 2 ∈ Metric.closedBall 0 1
      simp [hb, pts, v2, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.single,
        PiLp.norm_single]
  refine ⟨b, 0, hpoised_b, hnodes_b, fun x hx ↦ ?_⟩
  refine (norm_grad_sub_inexact_linear
    (f := fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
    (x₀ := 0) (b := b) (Δ := 1) (Λ := 3) (L := 1) (κ := 1) (c := 0) (g := 0)
    zero_lt_one (by norm_num) zero_le_one zero_le_one
    (fun z _ ↦ ((differentiableAt_id).norm_sq ℝ).const_mul (1 / 2 : ℝ))
    (fun u _ v _ ↦ by
      rw [(gradHessian_half_norm_sq u).1, (gradHessian_half_norm_sq v).1, one_mul])
    hnodes_b hpoised_b
    (fun i ↦ by
      rw [quadraticModel_zero_operator, zero_add, inner_zero_left, zero_sub, abs_neg,
        abs_of_nonneg (by positivity)]
      have hbi : ‖b i‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hnodes_b i
      nlinarith [sq_nonneg ‖b i‖, norm_nonneg (b i)])
    hx).trans_eq (by simp)

/-- Concrete `Fin 2` inexact MFN quadratic error witness on the 5-point `1`-poised cross-stencil
at radius `Δ = 2` with perturbation `κ = 1`. -/
private theorem finTwo_inexact_mfn_error_witness :
    let nodes : Unit ⊕ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun j ↦ (0 : EuclideanSpace ℝ (Fin 2)) + crossStencilShift (ι := Fin 2) 2 j
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let vals : Unit ⊕ (Fin 2 ⊕ Fin 2) → ℝ := fun j ↦ f (nodes j)
    let κ_B : ℝ := 4 * 5 * 1 * (1 / 2 + 1)
    IsLambdaPoised 0 nodes 2 1 ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
        ‖∇ f x - ∇ (mfnInterpQuadratic 0 nodes vals) x‖ ≤
          (1 + 5 * 1 * ((1 + κ_B) / 2 + 1) + κ_B) * 2 := by
  intro nodes f vals κ_B
  refine ⟨isLambdaPoised_crossStencil (by norm_num : (0 : ℝ) < 2) 0, fun x hx ↦ ?_⟩
  have hmain := norm_grad_sub_inexact_mfn (f := f) (x₀ := 0) (nodes := nodes)
    (Δ := 2) (Λ := 1) (L := 1) (κ := 1) vals
    (by norm_num) zero_le_one zero_le_one zero_le_one
    (fun z _ ↦ ((differentiableAt_id).norm_sq ℝ).const_mul (1 / 2 : ℝ))
    (fun u _ v _ ↦ by
      rw [(gradHessian_half_norm_sq u).1, (gradHessian_half_norm_sq v).1, one_mul])
    (fun j ↦ by
      rcases j with ⟨⟩ | (k | k)
      · simp [nodes, crossStencilShift_inl, Metric.mem_closedBall]
      · simp only [nodes, crossStencilShift_inr_inl, Metric.mem_closedBall, dist_zero_right,
          zero_add, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, le_refl]
      · simp only [nodes, crossStencilShift_inr_inr, Metric.mem_closedBall, dist_zero_right,
          zero_add, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one, le_refl])
    (isLambdaPoised_crossStencil (by norm_num : (0 : ℝ) < 2) 0)
    (fun j ↦ by simp [vals]) hx
  convert hmain using 1
  norm_num [κ_B]

end Witnesses

end PaperLib.Optimization
