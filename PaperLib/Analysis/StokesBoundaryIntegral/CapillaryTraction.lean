/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesBoundaryIntegral.StressletGauss

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Capillary Traction Jump, Surface Gradient, and Mean Curvature

This module defines tangential projections, surface gradients, arithmetic mean curvature along a
normal vector field, and the capillary interfacial traction jump $[f] = 2\gamma H \nu - \nabla_S
\gamma$ on $\mathbb{R}^3$, and proves the Pythagorean norm-square decomposition and the exact
mean curvature $H = R^{-1}$ of a Euclidean sphere of radius $R > 0$.

## Main declarations

* `TauCeti.PDE.tangentProjOnNormal`, `tangentProjOnNormal_def`, `tangentProjOnNormal_zero_right`,
  `tangentProjOnNormal_zero_left`, `tangentProjOnNormal_self`,
  `inner_tangentProjOnNormal_left`, `inner_tangentProjOnNormal_right`.
* `TauCeti.PDE.surfaceGradAlongNormal`, `surfaceGradAlongNormal_def`,
  `surfaceGradAlongNormal_zero`, `inner_surfaceGradAlongNormal_normal`.
* `TauCeti.PDE.normalArithmeticMeanCurvature`, `normalArithmeticMeanCurvature_def`,
  `normalArithmeticMeanCurvature_const`.
* `TauCeti.PDE.capillaryTractionJump`, `capillaryTractionJump_def`, `capillaryTractionJump_zero`.
* `TauCeti.PDE.norm_sq_capillaryTractionJump`.
* `TauCeti.PDE.normalArithmeticMeanCurvature_radial_sphere`.

## References

* J. Thomas Beale, Christina Jones, Jillian Reale, Svetlana Tlupova, *A Novel Regularization for
  Higher Accuracy in the Solution of 3D Stokes Flow*, arXiv:2108.13330 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open InnerProductSpace
open scoped Gradient RealInnerProductSpace

/-- Tangential projection $w - \langle w, \nu \rangle \nu$ of $w \in \mathbb{R}^3$ along $\nu$,
which is the orthogonal projection onto $\nu^\perp$ when $\|\nu\| = 1$. -/
def tangentProjOnNormal (ν w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  w - ⟪w, ν⟫_ℝ • ν

/-- Definitional unfolding of `tangentProjOnNormal`. -/
theorem tangentProjOnNormal_def (ν w : EuclideanSpace ℝ (Fin 3)) :
    tangentProjOnNormal ν w = w - ⟪w, ν⟫_ℝ • ν := by rfl

/-- Tangential projection of the zero vector vanishes. -/
@[simp, grind =]
theorem tangentProjOnNormal_zero_right (ν : EuclideanSpace ℝ (Fin 3)) :
    tangentProjOnNormal ν 0 = 0 := by simp [tangentProjOnNormal_def]

/-- Tangential projection along the zero vector is the identity. -/
@[simp, grind =]
theorem tangentProjOnNormal_zero_left (w : EuclideanSpace ℝ (Fin 3)) :
    tangentProjOnNormal 0 w = w := by simp [tangentProjOnNormal_def]

/-- Tangential projection of a unit normal onto itself vanishes. -/
theorem tangentProjOnNormal_self {ν : EuclideanSpace ℝ (Fin 3)} (hν : ‖ν‖ = 1) :
    tangentProjOnNormal ν ν = 0 := by
  rw [tangentProjOnNormal_def, real_inner_self_eq_norm_sq, hν, one_pow, one_smul, sub_self]

/-- Tangential projection `tangentProjOnNormal ν w` is orthogonal to a unit vector `ν`. -/
theorem inner_tangentProjOnNormal_left {ν : EuclideanSpace ℝ (Fin 3)} (hν : ‖ν‖ = 1)
    (w : EuclideanSpace ℝ (Fin 3)) : ⟪tangentProjOnNormal ν w, ν⟫_ℝ = 0 := by
  rw [tangentProjOnNormal_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hν, one_pow, mul_one, sub_self]

/-- Tangential projection `tangentProjOnNormal ν w` is orthogonal on the right to `ν`. -/
theorem inner_tangentProjOnNormal_right {ν : EuclideanSpace ℝ (Fin 3)} (hν : ‖ν‖ = 1)
    (w : EuclideanSpace ℝ (Fin 3)) : ⟪ν, tangentProjOnNormal ν w⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact inner_tangentProjOnNormal_left hν w

/-- Surface gradient $\nabla_S \gamma(x) = \Pi_{\nu(x)}(\nabla \gamma(x))$. -/
def surfaceGradAlongNormal (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (γ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  tangentProjOnNormal (ν x) (∇ γ x)

/-- Definitional unfolding of `surfaceGradAlongNormal`. -/
theorem surfaceGradAlongNormal_def (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (γ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    surfaceGradAlongNormal ν γ x = tangentProjOnNormal (ν x) (∇ γ x) := by rfl

/-- The surface gradient of the zero scalar field vanishes identically. -/
@[simp, grind =]
theorem surfaceGradAlongNormal_zero (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    surfaceGradAlongNormal ν 0 x = 0 := by simp [surfaceGradAlongNormal_def, gradient]

/-- At any point where `‖ν x‖ = 1`, `surfaceGradAlongNormal ν γ x` is orthogonal to `ν x`. -/
theorem inner_surfaceGradAlongNormal_normal
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (γ : EuclideanSpace ℝ (Fin 3) → ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hν : ‖ν x‖ = 1) :
    ⟪surfaceGradAlongNormal ν γ x, ν x⟫_ℝ = 0 := inner_tangentProjOnNormal_left hν (∇ γ x)

/-- Arithmetic mean curvature $H(x) = \frac{1}{2}\mathrm{tr}(D\nu(x) \circ (I - \nu(x) \otimes
\nu(x)))$ (oriented so that spheres of radius $R > 0$ with outward unit normal have $H = R^{-1}$).
-/
def normalArithmeticMeanCurvature (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
    ((fderiv ℝ ν x).toLinearMap.comp
      (LinearMap.id - (LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin 3)) (ν x)).comp
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (ν x)).toLinearMap))

/-- Definitional unfolding of `normalArithmeticMeanCurvature`. -/
theorem normalArithmeticMeanCurvature_def
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    normalArithmeticMeanCurvature ν x =
      (1 / 2 : ℝ) * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
        ((fderiv ℝ ν x).toLinearMap.comp
          (LinearMap.id - (LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin 3)) (ν x)).comp
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (ν x)).toLinearMap)) := by rfl

/-- The arithmetic mean curvature of a constant normal field vanishes identically. -/
theorem normalArithmeticMeanCurvature_const (ν₀ x : EuclideanSpace ℝ (Fin 3)) :
    normalArithmeticMeanCurvature (fun _ ↦ ν₀) x = 0 := by simp [normalArithmeticMeanCurvature_def]

/-- Capillary interfacial traction jump $[f](x) = 2\gamma(x) H(x)\,\nu(x) - \nabla_S \gamma(x)$. -/
def capillaryTractionJump (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (γ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (2 * γ x * normalArithmeticMeanCurvature ν x) • ν x - surfaceGradAlongNormal ν γ x

/-- Definitional unfolding of `capillaryTractionJump`. -/
theorem capillaryTractionJump_def (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (γ : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    capillaryTractionJump ν γ x =
      (2 * γ x * normalArithmeticMeanCurvature ν x) • ν x - surfaceGradAlongNormal ν γ x := by rfl

/-- Capillary traction jump vanishes when the surface tension $\gamma$ is zero. -/
@[simp, grind =]
theorem capillaryTractionJump_zero (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    capillaryTractionJump ν 0 x = 0 := by simp [capillaryTractionJump_def]

/-- **Pythagorean norm-square decomposition of the capillary traction jump.** -/
theorem norm_sq_capillaryTractionJump
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {γ : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hν : ‖ν x‖ = 1) :
    ‖capillaryTractionJump ν γ x‖ ^ 2 =
      4 * γ x ^ 2 * normalArithmeticMeanCurvature ν x ^ 2 +
        ‖surfaceGradAlongNormal ν γ x‖ ^ 2 := by
  have horth : ⟪(2 * γ x * normalArithmeticMeanCurvature ν x) • ν x,
      surfaceGradAlongNormal ν γ x⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_comm, inner_surfaceGradAlongNormal_normal γ hν, mul_zero]
  rw [capillaryTractionJump_def, norm_sub_sq_real, horth, norm_smul, Real.norm_eq_abs, hν,
    mul_one, sq_abs]; ring

/-- **Arithmetic mean curvature of a Euclidean sphere of radius $R > 0$.** -/
theorem normalArithmeticMeanCurvature_radial_sphere
    (x₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x - x₀‖ = R) :
    normalArithmeticMeanCurvature (fun z ↦ ‖z - x₀‖⁻¹ • (z - x₀)) x = R⁻¹ := by
  set r : EuclideanSpace ℝ (Fin 3) := x - x₀
  have hr : r ≠ 0 := by intro h; rw [h, norm_zero] at hx; linarith
  have hnorm_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
  let n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z ↦ ‖z - x₀‖⁻¹ • (z - x₀)
  have hsub_fd := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const x₀
  have hinv_norm : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z - x₀‖⁻¹)
      (((-1 : ℝ) * ‖r‖ ^ ((-1 : ℝ) - 2)) • innerSL ℝ r) x := by
    rw [show (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z - x₀‖⁻¹) =
        fun z ↦ ‖z - x₀‖ ^ (-1 : ℝ) from funext fun z ↦ (Real.rpow_neg_one ‖z - x₀‖).symm]
    refine ((TauCeti.hasFDerivAt_norm_rpow_of_ne (-1) hr).comp x hsub_fd).congr_fderiv ?_
    ext v; simp
  have hn_fd : HasFDerivAt n
      (((((-1 : ℝ) * ‖r‖ ^ ((-1 : ℝ) - 2)) • innerSL ℝ r).smulRight r) +
        ‖r‖⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x := by
    refine (hinv_norm.smul hsub_fd).congr_fderiv ?_; ext v i; simp [r]; ring
  let u₁ : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toSpanSingleton ℝ (EuclideanSpace ℝ (Fin 3)) (n x)
  let u₂ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (n x)).toLinearMap
  let P : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.id - u₁.comp u₂
  have hnx_norm : ‖n x‖ = 1 := by
    dsimp [n, r]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hx, inv_mul_cancel₀ hR.ne']
  have hP_apply : ∀ v, P v = v - ⟪n x, v⟫_ℝ • n x := fun v ↦ by simp [P, u₁, u₂]
  have hP_proj : ∀ v, P (P v) = P v := fun v ↦ by
    have hin : ⟪n x, v - ⟪n x, v⟫_ℝ • n x⟫_ℝ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnx_norm, one_pow,
        mul_one, sub_self]
    rw [hP_apply, hP_apply, hin, zero_smul, sub_zero]
  have hfd_eq : (fderiv ℝ n x).toLinearMap = R⁻¹ • P := by
    refine LinearMap.ext fun v ↦ ?_
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦ L v)
      hn_fd.fderiv
    have hrp3 : ‖r‖ ^ ((-1 : ℝ) - 2) = R⁻¹ ^ 3 := by
      rw [show (-1 : ℝ) - 2 = -3 by norm_num, Real.rpow_neg hnorm_pos.le,
        show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, inv_pow, hx]
    have hnx : n x = R⁻¹ • r := by dsimp [n, r]; rw [hx]
    change fderiv ℝ n x v = R⁻¹ • P v
    rw [hP_apply, hval, hrp3]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.coe_id', id_eq, innerSL_apply_apply, hnx, hx,
      real_inner_smul_left, smul_sub, smul_smul]
    have hR0 : R ≠ 0 := hR.ne'
    have hcoef : -1 * R⁻¹ ^ 3 * ⟪r, v⟫_ℝ = -(R⁻¹ * (R⁻¹ * ⟪r, v⟫_ℝ * R⁻¹)) := by field_simp
    rw [smul_eq_mul, hcoef, neg_smul, add_comm, ← sub_eq_add_neg]
  have htr_P : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) P = 2 := by
    have htr_rank1 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3)) (u₁.comp u₂) = 1 := by
      rw [LinearMap.trace_comp_comm' u₂ u₁,
        show u₂.comp u₁ = LinearMap.id from LinearMap.ext fun t ↦ by simp [u₁, u₂, hnx_norm],
        LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
    dsimp only [P]; rw [map_sub, LinearMap.trace_id, htr_rank1]; simp; norm_num
  have hcomp_eq : (fderiv ℝ n x).toLinearMap.comp P = R⁻¹ • P := by
    rw [hfd_eq]; ext v; simp [hP_proj v]
  rw [normalArithmeticMeanCurvature_def]
  change (1 / 2 : ℝ) * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
    ((fderiv ℝ n x).toLinearMap.comp P) = R⁻¹
  rw [hcomp_eq, map_smul, smul_eq_mul, htr_P]; ring

end TauCeti.PDE
end
