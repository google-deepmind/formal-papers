/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.ShapeDerivative
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Planar Orthogonal Commutation, 2D Vector Calculus, and the Periodized Biot–Savart Kernel

This module develops foundational planar vector calculus and Biot–Savart kernel infrastructure on
`EuclideanSpace ℝ (Fin 2)`, building directly on `EuclideanSpace.rotQuarterFinTwoₗᵢ` and
`EuclideanSpace.curl2Dₗᵢ` from `PaperLib.Analysis.CalculusOfVariations.ShapeDerivative`,
`TauCeti.PDE.pointwiseDiv` and `TauCeti.PDE.directionalConvection` from
`PaperLib.Analysis.PDE.IncompressibleFluid`, `gradient` and `Laplacian.laplacian` from
`TauCeti`/`Mathlib`, `InnerProductSpace.HarmonicOnNhd`, and Mathlib's cotangent Mittag–Leffler
expansion `cot_series_rep`:

1. **Planar orthogonal commutation with the quarter-turn rotation**: the orientation determinant
   `TauCeti.PDE.isometryDet2D`, its multiplicativity and $\pm 1$-valuedness, the signed
   commutation identity $Q(J v) = \det(Q)\, J(Q v)$, and the explicit orientation-preserving
   rotation `TauCeti.PDE.linearIsometryEquivOfUnit` sending $e_0 \mapsto u$ and $e_1 \mapsto J u$.
2. **2D scalar curl, perpendicular gradient, Lorentz/Lamb, and div–curl–Laplacian identities**:
   `TauCeti.PDE.scalarCurl2D` ($\partial_0 u_1 - \partial_1 u_0$), `TauCeti.PDE.perpGrad2D`
   ($J(\nabla f)$), the 2D Lorentz/Lamb identity
   $(B \cdot \nabla) B = \frac{1}{2} \nabla(\|B\|^2) + (\mathrm{curl}_{2\mathrm{D}}\,B)\, J B$,
   the 2D div–curl–Laplacian identity
   $\Delta u = \nabla(\mathrm{div}\,u) + \nabla^\perp(\mathrm{curl}_{2\mathrm{D}}\,u)$,
   the divergence-free tangential-Laplacian duality
   $\langle \Delta u, \tau \rangle = \langle \nabla(\mathrm{curl}_{2\mathrm{D}}\,u),
   \mathrm{curl}_{2\mathrm{D}}(\tau) \rangle$, and harmonicity together with symmetric
   traceless Jacobian for irrotational solenoidal $C^2$ vector fields.
3. **Periodized 2D Biot–Savart kernel**: `TauCeti.PDE.periodizedBiotSavartKernel`, its symmetric
   partial sums `TauCeti.PDE.biotSavartPartialSum`, convergence via the cotangent Mittag–Leffler
   series, exact $L^1([0, 2\pi])$ formulas for both components, explicit logarithmic upper bounds,
   and exponential-weight $L^1(\mathbb{R})$ integrability.
4. **Nontrivial witnesses**: rigid planar rotation, reflection vs. quarter-turn commutation
   witnesses, and nonzero evaluation of the periodized Biot–Savart kernel.

## Main declarations

* `TauCeti.PDE.isometryDet2D`, `TauCeti.PDE.isometryDet2D_sq`,
  `TauCeti.PDE.isometryDet2D_eq_one_or_neg_one`,
  `TauCeti.PDE.linearIsometryEquiv_rotQuarterFinTwoₗᵢ_comm`,
  `TauCeti.PDE.linearIsometryEquiv_rotQuarterFinTwoₗᵢ_comm_of_det_eq_one`,
  `TauCeti.PDE.linearIsometryEquivOfUnit`.
* `TauCeti.PDE.scalarCurl2D`, `TauCeti.PDE.perpGrad2D`,
  `TauCeti.PDE.inner_perpGrad2D_eq_inner_gradient_curl2Dₗᵢ`,
  `TauCeti.PDE.directionalConvection_self_eq_half_gradient_norm_sq_add_scalarCurl2D`,
  `TauCeti.PDE.laplacian_eq_gradient_pointwiseDiv_add_perpGrad2D_scalarCurl2D`,
  `TauCeti.PDE.inner_laplacian_eq_inner_gradient_scalarCurl2D_of_pointwiseDiv_eq_zero`,
  `TauCeti.PDE.isSymmetric_fderiv_iff_scalarCurl2D_eq_zero`,
  `TauCeti.PDE.harmonicOnNhd_of_pointwiseDiv_eq_zero_of_scalarCurl2D_eq_zero`.
* `TauCeti.PDE.periodizedBiotSavartKernel`, `TauCeti.PDE.biotSavartPartialSum`,
  `TauCeti.PDE.tendsto_biotSavartPartialSum`,
  `TauCeti.PDE.integral_abs_periodizedBiotSavartKernel_zero`,
  `TauCeti.PDE.integral_abs_periodizedBiotSavartKernel_one`,
  `TauCeti.PDE.integral_norm_periodizedBiotSavartKernel_le`,
  `TauCeti.PDE.integral_norm_periodizedBiotSavartKernel_le_log`,
  `TauCeti.PDE.integrable_exp_mul_integral_norm_periodizedBiotSavartKernel`,
  `TauCeti.PDE.integral_exp_mul_integral_norm_periodizedBiotSavartKernel_le`,
  `TauCeti.PDE.exists_integral_exp_mul_integral_norm_periodizedBiotSavartKernel_le`.
* `TauCeti.PDE.reflectAxis1ₗᵢ`, `TauCeti.PDE.scalarCurl2D_rotQuarterFinTwoₗᵢ`,
  `TauCeti.PDE.periodizedBiotSavartKernel_one_zero_ne_zero`.

## References

* Thibault Maurel-Oujia, Keigo Matsuda, Kai Schneider, *Computing differential operators of the
  particle velocity in moving particle clouds using tessellations*, arXiv:2212.03580 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace Topology

/-! ### Section 1: Planar orthogonal commutation with `rotQuarterFinTwoₗᵢ` -/

section PlanarOrthogonal

private lemma euclideanFinTwo_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma euclideanFinTwo_eq_sum_single (v : EuclideanSpace ℝ (Fin 2)) :
    v = v 0 • EuclideanSpace.single (0 : Fin 2) 1 +
      v 1 • EuclideanSpace.single (1 : Fin 2) 1 :=
  euclideanFinTwo_ext (by simp) (by simp)

private lemma norm_sq_euclideanFinTwo (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The $2 \times 2$ determinant $\det(Q)$ of a planar linear isometry equivalence
$Q : \mathbb{R}^2 \simeq_{\mathrm{li}} \mathbb{R}^2$ in the standard orthonormal basis
$(e_0, e_1)$. -/
@[expose] def isometryDet2D (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Q (EuclideanSpace.single 0 1) 0 * Q (EuclideanSpace.single 1 1) 1 -
    Q (EuclideanSpace.single 0 1) 1 * Q (EuclideanSpace.single 1 1) 0

theorem isometryDet2D_def (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    isometryDet2D Q =
      Q (EuclideanSpace.single 0 1) 0 * Q (EuclideanSpace.single 1 1) 1 -
        Q (EuclideanSpace.single 0 1) 1 * Q (EuclideanSpace.single 1 1) 0 := rfl

private lemma isometry_cols_orthonormal
    (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    Q (EuclideanSpace.single 0 1) 0 ^ 2 + Q (EuclideanSpace.single 0 1) 1 ^ 2 = 1 ∧
      Q (EuclideanSpace.single 1 1) 0 ^ 2 + Q (EuclideanSpace.single 1 1) 1 ^ 2 = 1 ∧
      Q (EuclideanSpace.single 0 1) 0 * Q (EuclideanSpace.single 1 1) 0 +
        Q (EuclideanSpace.single 0 1) 1 * Q (EuclideanSpace.single 1 1) 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : ‖Q (EuclideanSpace.single (0 : Fin 2) 1)‖ ^ 2 = 1 := by
      rw [Q.norm_map]; simp
    rwa [norm_sq_euclideanFinTwo] at h
  · have h : ‖Q (EuclideanSpace.single (1 : Fin 2) 1)‖ ^ 2 = 1 := by
      rw [Q.norm_map]; simp
    rwa [norm_sq_euclideanFinTwo] at h
  · have h := Q.inner_map_map (EuclideanSpace.single (0 : Fin 2) 1)
      (EuclideanSpace.single (1 : Fin 2) 1)
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h
    simp at h
    linarith

/-- The determinant of a planar linear isometry equivalence satisfies $(\det Q)^2 = 1$. -/
theorem isometryDet2D_sq (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    isometryDet2D Q ^ 2 = 1 := by
  obtain ⟨h0, h1, h01⟩ := isometry_cols_orthonormal Q
  rw [isometryDet2D_def]
  set a := Q (EuclideanSpace.single 0 1) 0
  set b := Q (EuclideanSpace.single 0 1) 1
  set c := Q (EuclideanSpace.single 1 1) 0
  set d := Q (EuclideanSpace.single 1 1) 1
  linear_combination (c ^ 2 + d ^ 2) * h0 + h1 - (a * c + b * d) * h01

/-- The determinant of a planar linear isometry equivalence is either $1$ or $-1$. -/
theorem isometryDet2D_eq_one_or_neg_one
    (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    isometryDet2D Q = 1 ∨ isometryDet2D Q = -1 :=
  sq_eq_one_iff.mp (isometryDet2D_sq Q)

/-- Signed commutation of a planar linear isometry equivalence $Q$ with the quarter-turn rotation
$J = \mathrm{rotQuarterFinTwoₗᵢ}$: $Q(J v) = \det(Q)\, J(Q v)$ for every $v \in \mathbb{R}^2$. -/
theorem linearIsometryEquiv_rotQuarterFinTwoₗᵢ_comm
    (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) :
    Q (EuclideanSpace.rotQuarterFinTwoₗᵢ v) =
      isometryDet2D Q • EuclideanSpace.rotQuarterFinTwoₗᵢ (Q v) := by
  obtain ⟨h0, h1, h01⟩ := isometry_cols_orthonormal Q
  set a := Q (EuclideanSpace.single 0 1) 0
  set b := Q (EuclideanSpace.single 0 1) 1
  set c := Q (EuclideanSpace.single 1 1) 0
  set d := Q (EuclideanSpace.single 1 1) 1
  have hJ0 : EuclideanSpace.rotQuarterFinTwoₗᵢ (EuclideanSpace.single (0 : Fin 2) 1) =
      EuclideanSpace.single (1 : Fin 2) 1 := euclideanFinTwo_ext (by simp) (by simp)
  have hJ1 : EuclideanSpace.rotQuarterFinTwoₗᵢ (EuclideanSpace.single (1 : Fin 2) 1) =
      -EuclideanSpace.single (0 : Fin 2) 1 := euclideanFinTwo_ext (by simp) (by simp)
  have hcomm0 : Q (EuclideanSpace.single (1 : Fin 2) 1) =
      isometryDet2D Q •
        EuclideanSpace.rotQuarterFinTwoₗᵢ (Q (EuclideanSpace.single (0 : Fin 2) 1)) := by
    refine euclideanFinTwo_ext ?_ ?_
    · change c = (a * d - b * c) * (-b)
      linear_combination -c * h0 + a * h01
    · change d = (a * d - b * c) * a
      linear_combination -d * h0 + b * h01
  have hcomm1 : -Q (EuclideanSpace.single (0 : Fin 2) 1) =
      isometryDet2D Q •
        EuclideanSpace.rotQuarterFinTwoₗᵢ (Q (EuclideanSpace.single (1 : Fin 2) 1)) := by
    refine euclideanFinTwo_ext ?_ ?_
    · change -a = (a * d - b * c) * (-d)
      linear_combination a * h1 - c * h01
    · change -b = (a * d - b * c) * c
      linear_combination b * h1 - d * h01
  conv_lhs => rw [euclideanFinTwo_eq_sum_single v]
  conv_rhs => rw [euclideanFinTwo_eq_sum_single v]
  simp only [map_add, map_smul, hJ0, hJ1, map_neg, hcomm0, hcomm1, smul_add]
  rw [smul_comm (isometryDet2D Q) (v 0), smul_comm (isometryDet2D Q) (v 1)]

/-- Orientation-preserving planar linear isometries commute with
`EuclideanSpace.rotQuarterFinTwoₗᵢ`. -/
theorem linearIsometryEquiv_rotQuarterFinTwoₗᵢ_comm_of_det_eq_one
    (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hQ : isometryDet2D Q = 1) (v : EuclideanSpace ℝ (Fin 2)) :
    Q (EuclideanSpace.rotQuarterFinTwoₗᵢ v) = EuclideanSpace.rotQuarterFinTwoₗᵢ (Q v) := by
  rw [linearIsometryEquiv_rotQuarterFinTwoₗᵢ_comm, hQ, one_smul]

@[simp, grind =]
theorem isometryDet2D_refl :
    isometryDet2D (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))) = 1 := by
  simp [isometryDet2D_def]

@[simp, grind =]
theorem isometryDet2D_trans
    (Q₁ Q₂ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    isometryDet2D (Q₁.trans Q₂) = isometryDet2D Q₁ * isometryDet2D Q₂ := by
  set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have h1 := linearIsometryEquiv_rotQuarterFinTwoₗᵢ_comm (Q₁.trans Q₂) v
  have h2 : (Q₁.trans Q₂) (EuclideanSpace.rotQuarterFinTwoₗᵢ v) =
      (isometryDet2D Q₁ * isometryDet2D Q₂) •
        EuclideanSpace.rotQuarterFinTwoₗᵢ ((Q₁.trans Q₂) v) := by
    simp only [LinearIsometryEquiv.trans_apply, linearIsometryEquiv_rotQuarterFinTwoₗᵢ_comm,
      map_smul, smul_smul]
  have hne : EuclideanSpace.rotQuarterFinTwoₗᵢ ((Q₁.trans Q₂) v) ≠ 0 := by
    intro h0
    have hn : ‖EuclideanSpace.rotQuarterFinTwoₗᵢ ((Q₁.trans Q₂) v)‖ = 1 := by simp [v]
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  exact smul_left_injective ℝ hne (h1.symm.trans h2)

@[simp, grind =]
theorem isometryDet2D_symm
    (Q : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    isometryDet2D Q.symm = isometryDet2D Q := by
  have hprod : isometryDet2D Q * isometryDet2D Q.symm = 1 := by
    rw [← isometryDet2D_trans, LinearIsometryEquiv.self_trans_symm, isometryDet2D_refl]
  rcases isometryDet2D_eq_one_or_neg_one Q with h | h <;> rw [h] at hprod ⊢ <;> linarith

/-- The unique orientation-preserving planar linear isometry sending $e_0$ to a unit vector $u$
and $e_1$ to $J u = \mathrm{rotQuarterFinTwoₗᵢ}(u)$. -/
@[expose] def linearIsometryEquivOfUnit (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![v 0 * u 0 - v 1 * u 1, v 0 * u 1 + v 1 * u 0]
  invFun w := WithLp.toLp 2 ![u 0 * w 0 + u 1 * w 1, -u 1 * w 0 + u 0 * w 1]
  map_add' v₁ v₂ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by
    have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have := congrArg (fun r : ℝ ↦ r ^ 2) hu
      simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using this
    ext i; fin_cases i
    · change u 0 * (v 0 * u 0 - v 1 * u 1) + u 1 * (v 0 * u 1 + v 1 * u 0) = v 0
      linear_combination v 0 * hu2
    · change -u 1 * (v 0 * u 0 - v 1 * u 1) + u 0 * (v 0 * u 1 + v 1 * u 0) = v 1
      linear_combination v 1 * hu2
  right_inv w := by
    have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have := congrArg (fun r : ℝ ↦ r ^ 2) hu
      simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using this
    ext i; fin_cases i
    · change (u 0 * w 0 + u 1 * w 1) * u 0 - (-u 1 * w 0 + u 0 * w 1) * u 1 = w 0
      linear_combination w 0 * hu2
    · change (u 0 * w 0 + u 1 * w 1) * u 1 + (-u 1 * w 0 + u 0 * w 1) * u 0 = w 1
      linear_combination w 1 * hu2
  norm_map' v := by
    have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have := congrArg (fun r : ℝ ↦ r ^ 2) hu
      simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using this
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    change (v 0 * u 0 - v 1 * u 1) ^ 2 + (v 0 * u 1 + v 1 * u 0) ^ 2 = v 0 ^ 2 + v 1 ^ 2
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * hu2

theorem linearIsometryEquivOfUnit_apply (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    linearIsometryEquivOfUnit u hu v = v 0 • u + v 1 • EuclideanSpace.rotQuarterFinTwoₗᵢ u :=
  euclideanFinTwo_ext
    (by change v 0 * u 0 - v 1 * u 1 = _; simp; ring)
    (by change v 0 * u 1 + v 1 * u 0 = _; simp)

theorem linearIsometryEquivOfUnit_symm_apply (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1)
    (w : EuclideanSpace ℝ (Fin 2)) :
    (linearIsometryEquivOfUnit u hu).symm w =
      WithLp.toLp 2 ![⟪u, w⟫_ℝ, ⟪EuclideanSpace.rotQuarterFinTwoₗᵢ u, w⟫_ℝ] :=
  euclideanFinTwo_ext
    (by change u 0 * w 0 + u 1 * w 1 = _; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring)
    (by change -u 1 * w 0 + u 0 * w 1 = _; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring)

@[simp, grind =]
theorem linearIsometryEquivOfUnit_single_zero (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    linearIsometryEquivOfUnit u hu (EuclideanSpace.single (0 : Fin 2) 1) = u := by
  rw [linearIsometryEquivOfUnit_apply]; simp

@[simp, grind =]
theorem linearIsometryEquivOfUnit_single_one (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    linearIsometryEquivOfUnit u hu (EuclideanSpace.single (1 : Fin 2) 1) =
      EuclideanSpace.rotQuarterFinTwoₗᵢ u := by
  rw [linearIsometryEquivOfUnit_apply]; simp

@[simp, grind =]
theorem isometryDet2D_linearIsometryEquivOfUnit (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    isometryDet2D (linearIsometryEquivOfUnit u hu) = 1 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := congrArg (fun r : ℝ ↦ r ^ 2) hu
    simpa [norm_sq_euclideanFinTwo] using this
  rw [isometryDet2D_def, linearIsometryEquivOfUnit_single_zero,
    linearIsometryEquivOfUnit_single_one]
  simp only [EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero,
    EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]
  linarith

end PlanarOrthogonal

/-! ### Section 2: 2D scalar curl, perpendicular gradient, Lorentz/Lamb, and div–curl–Laplacian -/

section PlanarVectorCalculus

/-- The 2D scalar curl (vorticity) $\mathrm{curl}_{2\mathrm{D}}\,u(x) = \partial_0 u_1(x) -
\partial_1 u_0(x)$ of a planar vector field $u : \mathbb{R}^2 \to \mathbb{R}^2$ at $x$. -/
@[expose] def scalarCurl2D (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single 0 1) 1 - fderiv ℝ u x (EuclideanSpace.single 1 1) 0

theorem scalarCurl2D_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarCurl2D u x =
      fderiv ℝ u x (EuclideanSpace.single 0 1) 1 -
        fderiv ℝ u x (EuclideanSpace.single 1 1) 0 := rfl

@[simp, grind =]
theorem scalarCurl2D_zero (x : EuclideanSpace ℝ (Fin 2)) :
    scalarCurl2D (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x = 0 := by
  simp [scalarCurl2D_def]

@[simp]
theorem scalarCurl2D_const (c x : EuclideanSpace ℝ (Fin 2)) :
    scalarCurl2D (fun _ ↦ c) x = 0 := by
  simp [scalarCurl2D_def]

theorem scalarCurl2D_add {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    scalarCurl2D (u + v) x = scalarCurl2D u x + scalarCurl2D v x := by
  simp only [scalarCurl2D_def, fderiv_add hu hv, add_apply, PiLp.add_apply]
  ring

theorem scalarCurl2D_const_smul (c : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    scalarCurl2D (c • u) x = c * scalarCurl2D u x := by
  simp only [scalarCurl2D_def, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

theorem scalarCurl2D_neg (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    scalarCurl2D (-u) x = -scalarCurl2D u x := by
  simpa using scalarCurl2D_const_smul (-1 : ℝ) u x

theorem scalarCurl2D_sub {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    scalarCurl2D (u - v) x = scalarCurl2D u x - scalarCurl2D v x := by
  rw [sub_eq_add_neg, scalarCurl2D_add hu hv.neg, scalarCurl2D_neg, sub_eq_add_neg]

/-- Explicit coordinate formula for `TauCeti.PDE.pointwiseDiv` on `EuclideanSpace ℝ (Fin 2)`:
$\mathrm{div}\,u(x) = \partial_0 u_0(x) + \partial_1 u_1(x)$. -/
theorem pointwiseDiv_euclideanFinTwo_eq
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    pointwiseDiv u x =
      fderiv ℝ u x (EuclideanSpace.single 0 1) 0 +
        fderiv ℝ u x (EuclideanSpace.single 1 1) 1 := by
  rw [pointwiseDiv_apply,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe]

/-- The 2D perpendicular gradient $\nabla^\perp f(x) = J(\nabla f(x)) = (-\partial_1 f(x),
\partial_0 f(x))$ of a scalar function $f : \mathbb{R}^2 \to \mathbb{R}$ at $x$. -/
@[expose] def perpGrad2D (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.rotQuarterFinTwoₗᵢ (gradient f x)

theorem perpGrad2D_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    perpGrad2D f x = EuclideanSpace.rotQuarterFinTwoₗᵢ (gradient f x) := rfl

@[simp, grind =]
theorem perpGrad2D_apply_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    perpGrad2D f x 0 = -gradient f x 1 := rfl

@[simp, grind =]
theorem perpGrad2D_apply_one (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    perpGrad2D f x 1 = gradient f x 0 := rfl

@[simp, grind =]
theorem perpGrad2D_zero (x : EuclideanSpace ℝ (Fin 2)) :
    perpGrad2D (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 := by
  simp [perpGrad2D_def]

@[simp]
theorem perpGrad2D_const (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    perpGrad2D (fun _ ↦ c) x = 0 := by
  simp [perpGrad2D_def]

/-- Pairing the perpendicular gradient $\nabla^\perp f(x)$ with a vector $\tau$ equals pairing
$\nabla f(x)$ with $\mathrm{curl}_{2\mathrm{D}}(\tau) = -J \tau$. -/
theorem inner_perpGrad2D_eq_inner_gradient_curl2Dₗᵢ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x τ : EuclideanSpace ℝ (Fin 2)) :
    ⟪perpGrad2D f x, τ⟫_ℝ = ⟪gradient f x, EuclideanSpace.curl2Dₗᵢ τ⟫_ℝ := by
  rw [perpGrad2D_def, EuclideanSpace.inner_rotQuarterFinTwoₗᵢ_left,
    EuclideanSpace.curl2Dₗᵢ_apply_eq_neg_rotQuarterFinTwoₗᵢ, inner_neg_right]

private lemma gradient_apply_coord (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h : ⟪gradient f x, EuclideanSpace.single i 1⟫_ℝ =
      fderiv ℝ f x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← h, PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> simp

/-- **2D Lorentz / Lamb vector identity**: for a vector field $B : \mathbb{R}^2 \to \mathbb{R}^2$
differentiable at $x$,
$$(B \cdot \nabla) B(x) = \frac{1}{2} \nabla(\|B\|^2)(x) +
  \mathrm{curl}_{2\mathrm{D}}\,B(x) \, J(B(x)).$$ -/
theorem directionalConvection_self_eq_half_gradient_norm_sq_add_scalarCurl2D
    {B : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hB : DifferentiableAt ℝ B x) :
    directionalConvection B B x =
      (1 / 2 : ℝ) • gradient (fun y ↦ ‖B y‖ ^ 2) x +
        scalarCurl2D B x • EuclideanSpace.rotQuarterFinTwoₗᵢ (B x) := by
  have hnorm : HasFDerivAt (fun y ↦ ‖B y‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (B x)).comp (fderiv ℝ B x))) x := by
    simpa [two_smul, add_smul] using hB.hasFDerivAt.norm_sq
  have hgrad_coord : ∀ i : Fin 2, gradient (fun y ↦ ‖B y‖ ^ 2) x i =
      2 * (B x 0 * fderiv ℝ B x (EuclideanSpace.single i 1) 0 +
        B x 1 * fderiv ℝ B x (EuclideanSpace.single i 1) 1) := by
    intro i
    rw [gradient_apply_coord, hnorm.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    ring
  have hconv : directionalConvection B B x =
      B x 0 • fderiv ℝ B x (EuclideanSpace.single 0 1) +
        B x 1 • fderiv ℝ B x (EuclideanSpace.single 1 1) := by
    rw [directionalConvection_apply]
    conv_lhs => rw [euclideanFinTwo_eq_sum_single (B x)]
    simp only [map_add, map_smul]
  refine euclideanFinTwo_ext ?_ ?_
  · rw [hconv]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hgrad_coord 0, scalarCurl2D_def,
      EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_zero]
    ring
  · rw [hconv]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hgrad_coord 1, scalarCurl2D_def,
      EuclideanSpace.rotQuarterFinTwoₗᵢ_apply_one]
    ring

private lemma fderiv_coord_partial
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : DifferentiableAt ℝ (fderiv ℝ u) x)
    (v w : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    fderiv ℝ (fun y ↦ fderiv ℝ u y v j) x w = fderiv ℝ (fderiv ℝ u) x w v j := by
  let L : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (EuclideanSpace.proj j).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) v)
  have hcomp : (fun y ↦ fderiv ℝ u y v j) = L ∘ fderiv ℝ u := rfl
  rw [hcomp, (L.hasFDerivAt.comp x hu.hasFDerivAt).fderiv]
  rfl

/-- **2D div–curl–Laplacian identity**: for a $C^2$ planar vector field $u : \mathbb{R}^2 \to
\mathbb{R}^2$ at $x$,
$$\Delta u(x) = \nabla(\mathrm{div}\,u)(x) + \nabla^\perp(\mathrm{curl}_{2\mathrm{D}}\,u)(x).$$ -/
theorem laplacian_eq_gradient_pointwiseDiv_add_perpGrad2D_scalarCurl2D
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    Laplacian.laplacian u x =
      gradient (pointwiseDiv u) x + perpGrad2D (scalarCurl2D u) x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) :=
    hu.isSymmSndFDerivAt (by norm_num) _ _
  have hdiff_p : ∀ (i j : Fin 2),
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) j) x := fun i j ↦ by
    let L : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj j).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single i 1))
    exact (L.hasFDerivAt.comp x hD.hasFDerivAt).differentiableAt
  have hlap : Laplacian.laplacian u x =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hD,
      Fin.sum_univ_two]
    simp only [EuclideanSpace.basisFun_apply]
    congr 1 <;> (rw [fderiv_clm_apply hD (differentiableAt_const _)]; simp)
  have hdiv_grad : ∀ k : Fin 2, gradient (pointwiseDiv u) x k =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single 0 1) 0 +
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single 1 1) 1 := by
    intro k
    rw [gradient_apply_coord,
      show pointwiseDiv u = (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 0 1) 0) +
        (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 1 1) 1) from
        funext (pointwiseDiv_euclideanFinTwo_eq u),
      fderiv_add (hdiff_p 0 0) (hdiff_p 1 1), add_apply,
      fderiv_coord_partial hD, fderiv_coord_partial hD]
  have hcurl_grad : ∀ k : Fin 2, gradient (scalarCurl2D u) x k =
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single 0 1) 1 -
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single 1 1) 0 := by
    intro k
    rw [gradient_apply_coord,
      show scalarCurl2D u = (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 0 1) 1) -
        (fun y ↦ fderiv ℝ u y (EuclideanSpace.single 1 1) 0) from funext (scalarCurl2D_def u),
      fderiv_sub (hdiff_p 0 1) (hdiff_p 1 0), sub_apply,
      fderiv_coord_partial hD, fderiv_coord_partial hD]
  refine euclideanFinTwo_ext ?_ ?_
  · rw [hlap]
    simp only [PiLp.add_apply, perpGrad2D_apply_zero, hdiv_grad 0, hcurl_grad 1, hsymm]
    ring
  · rw [hlap]
    simp only [PiLp.add_apply, perpGrad2D_apply_one, hdiv_grad 1, hcurl_grad 0, hsymm]
    ring

/-- **Divergence-free tangential-Laplacian duality**: if $u$ is $C^2$ at $x$ and divergence-free
on a neighborhood of $x$, then for every $\tau \in \mathbb{R}^2$,
$$\langle \Delta u(x), \tau \rangle =
  \langle \nabla(\mathrm{curl}_{2\mathrm{D}}\,u)(x), \mathrm{curl}_{2\mathrm{D}}(\tau) \rangle.$$ -/
theorem inner_laplacian_eq_inner_gradient_scalarCurl2D_of_pointwiseDiv_eq_zero
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x)
    (hdiv : ∀ᶠ y in 𝓝 x, pointwiseDiv u y = 0) (τ : EuclideanSpace ℝ (Fin 2)) :
    ⟪Laplacian.laplacian u x, τ⟫_ℝ =
      ⟪gradient (scalarCurl2D u) x, EuclideanSpace.curl2Dₗᵢ τ⟫_ℝ := by
  have hgrad_div : gradient (pointwiseDiv u) x = 0 := by
    have hcongr : pointwiseDiv u =ᶠ[𝓝 x] (0 : EuclideanSpace ℝ (Fin 2) → ℝ) := hdiv
    rw [gradient, hcongr.fderiv_eq]; simp
  rw [laplacian_eq_gradient_pointwiseDiv_add_perpGrad2D_scalarCurl2D hu, hgrad_div, zero_add,
    inner_perpGrad2D_eq_inner_gradient_curl2Dₗᵢ]

/-- The Jacobian $D u(x)$ of a planar vector field $u : \mathbb{R}^2 \to \mathbb{R}^2$ is
symmetric if and only if $\mathrm{curl}_{2\mathrm{D}}\,u(x) = 0$. -/
theorem isSymmetric_fderiv_iff_scalarCurl2D_eq_zero
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ u x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ↔
      scalarCurl2D u x = 0 := by
  have h01_eq : ⟪fderiv ℝ u x (EuclideanSpace.single 0 1), EuclideanSpace.single 1 1⟫_ℝ =
      fderiv ℝ u x (EuclideanSpace.single 0 1) 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  have h10_eq : ⟪EuclideanSpace.single 0 1, fderiv ℝ u x (EuclideanSpace.single 1 1)⟫_ℝ =
      fderiv ℝ u x (EuclideanSpace.single 1 1) 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  constructor
  · intro hsym
    have h := hsym (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [h01_eq, h10_eq] at h
    rw [scalarCurl2D_def, sub_eq_zero]
    exact h
  · intro hcurl v w
    rw [scalarCurl2D_def, sub_eq_zero] at hcurl
    conv_lhs => rw [euclideanFinTwo_eq_sum_single v, euclideanFinTwo_eq_sum_single w]
    conv_rhs => rw [euclideanFinTwo_eq_sum_single v, euclideanFinTwo_eq_sum_single w]
    simp only [ContinuousLinearMap.coe_coe, map_add, map_smul, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, conj_trivial]
    have h01 : ⟪fderiv ℝ u x (EuclideanSpace.single 0 1), EuclideanSpace.single 1 1⟫_ℝ =
        ⟪EuclideanSpace.single 0 1, fderiv ℝ u x (EuclideanSpace.single 1 1)⟫_ℝ := by
      rw [h01_eq, h10_eq, hcurl]
    have h10 : ⟪fderiv ℝ u x (EuclideanSpace.single 1 1), EuclideanSpace.single 0 1⟫_ℝ =
        ⟪EuclideanSpace.single 1 1, fderiv ℝ u x (EuclideanSpace.single 0 1)⟫_ℝ := by
      rw [real_inner_comm, ← h01, real_inner_comm]
    have h00 : ⟪EuclideanSpace.single (0 : Fin 2) 1,
        fderiv ℝ u x (EuclideanSpace.single 0 1)⟫_ℝ =
        ⟪fderiv ℝ u x (EuclideanSpace.single 0 1), EuclideanSpace.single 0 1⟫_ℝ :=
      real_inner_comm _ _
    have h11 : ⟪EuclideanSpace.single (1 : Fin 2) 1,
        fderiv ℝ u x (EuclideanSpace.single 1 1)⟫_ℝ =
        ⟪fderiv ℝ u x (EuclideanSpace.single 1 1), EuclideanSpace.single 1 1⟫_ℝ :=
      real_inner_comm _ _
    rw [h01, h10, h00, h11]

/-- **Harmonicity of irrotational solenoidal 2D vector fields**: a $C^2$ vector field on an open
set $\Omega \subseteq \mathbb{R}^2$ with vanishing divergence and vanishing scalar curl is
harmonic on $\Omega$. -/
theorem harmonicOnNhd_of_pointwiseDiv_eq_zero_of_scalarCurl2D_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hdiv : ∀ x ∈ Ω, pointwiseDiv u x = 0) (hcurl : ∀ x ∈ Ω, scalarCurl2D u x = 0) :
    InnerProductSpace.HarmonicOnNhd u Ω := by
  intro x hx
  refine ⟨hu.contDiffAt (hΩ.mem_nhds hx), ?_⟩
  filter_upwards [hΩ.mem_nhds hx] with y hy
  have hy_nhds : Ω ∈ 𝓝 y := hΩ.mem_nhds hy
  have hdiv_ev : pointwiseDiv u =ᶠ[𝓝 y] (0 : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    Filter.eventually_of_mem hy_nhds hdiv
  have hcurl_ev : scalarCurl2D u =ᶠ[𝓝 y] (0 : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    Filter.eventually_of_mem hy_nhds hcurl
  have hgrad_div : gradient (pointwiseDiv u) y = 0 := by rw [gradient, hdiv_ev.fderiv_eq]; simp
  have hgrad_curl : gradient (scalarCurl2D u) y = 0 := by rw [gradient, hcurl_ev.fderiv_eq]; simp
  rw [laplacian_eq_gradient_pointwiseDiv_add_perpGrad2D_scalarCurl2D (hu.contDiffAt hy_nhds),
    hgrad_div, perpGrad2D_def, hgrad_curl, map_zero, add_zero]
  rfl

/-- At any point where both the divergence and scalar curl of a planar vector field $u$ vanish,
its Jacobian $D u(x)$ is symmetric and traceless. -/
theorem fderiv_isSymmetric_and_trace_eq_zero_of_div_curl_zero
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hdiv : pointwiseDiv u x = 0)
    (hcurl : scalarCurl2D u x = 0) :
    (fderiv ℝ u x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (fderiv ℝ u x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 0 :=
  ⟨(isSymmetric_fderiv_iff_scalarCurl2D_eq_zero u x).mpr hcurl, by
    simpa [pointwiseDiv_apply] using hdiv⟩

end PlanarVectorCalculus

/-! ### Section 3: Periodized 2D Biot–Savart Kernel -/

section PeriodizedBiotSavart

private lemma cosh_sub_cos_pos {h : ℝ} (hh : h ≠ 0) (t : ℝ) : 0 < Real.cosh h - Real.cos t := by
  linarith [Real.one_lt_cosh.mpr hh, Real.cos_le_one t]

/-- The $2\pi$-periodized 2D Biot–Savart kernel at vertical offset $h$ and horizontal phase $t$:
$$K(h, t) = \left(-\frac{\sinh h}{2(\cosh h - \cos t)},\;
  \frac{\sin t}{2(\cosh h - \cos t)}\right).$$ -/
@[expose] def periodizedBiotSavartKernel (h t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(Real.sinh h) / (2 * (Real.cosh h - Real.cos t)),
      Real.sin t / (2 * (Real.cosh h - Real.cos t))]

theorem periodizedBiotSavartKernel_def (h t : ℝ) :
    periodizedBiotSavartKernel h t =
      WithLp.toLp 2
        ![-(Real.sinh h) / (2 * (Real.cosh h - Real.cos t)),
          Real.sin t / (2 * (Real.cosh h - Real.cos t))] := rfl

@[simp, grind =]
theorem periodizedBiotSavartKernel_apply_zero (h t : ℝ) :
    periodizedBiotSavartKernel h t 0 = -(Real.sinh h) / (2 * (Real.cosh h - Real.cos t)) := rfl

@[simp, grind =]
theorem periodizedBiotSavartKernel_apply_one (h t : ℝ) :
    periodizedBiotSavartKernel h t 1 = Real.sin t / (2 * (Real.cosh h - Real.cos t)) := rfl

/-- The periodized 2D Biot–Savart kernel is $2\pi$-periodic in the horizontal variable $t$. -/
theorem periodizedBiotSavartKernel_periodic (h : ℝ) :
    Function.Periodic (periodizedBiotSavartKernel h) (2 * Real.pi) := fun t ↦
  euclideanFinTwo_ext
    (by simp [Real.cos_add_two_pi])
    (by simp [Real.sin_add_two_pi, Real.cos_add_two_pi])

/-- For every nonzero vertical offset $h \neq 0$, $t \mapsto K(h, t)$ is continuous on
$\mathbb{R}$. -/
theorem continuous_periodizedBiotSavartKernel_right {h : ℝ} (hh : h ≠ 0) :
    Continuous (periodizedBiotSavartKernel h) := by
  have hden : ∀ s : ℝ, 2 * (Real.cosh h - Real.cos s) ≠ 0 := fun s ↦ by
    linarith [cosh_sub_cos_pos hh s]
  have h0 : Continuous (fun s ↦ -(Real.sinh h) / (2 * (Real.cosh h - Real.cos s))) :=
    continuous_const.div (continuous_const.mul (continuous_const.sub Real.continuous_cos)) hden
  have h1 : Continuous (fun s ↦ Real.sin s / (2 * (Real.cosh h - Real.cos s))) :=
    Real.continuous_sin.div (continuous_const.mul (continuous_const.sub Real.continuous_cos)) hden
  have hpi : Continuous
      (fun s ↦ ![-(Real.sinh h) / (2 * (Real.cosh h - Real.cos s)),
        Real.sin s / (2 * (Real.cosh h - Real.cos s))]) :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact h0; exact h1]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

/-- The symmetric $N$-th partial sum of the $2\pi$-periodized 2D Biot–Savart series:
$$S_N(h, t) = \sum_{k=-N}^{N} \frac{1}{(t - 2\pi k)^2 + h^2} (-h,\, t - 2\pi k).$$ -/
@[expose] def biotSavartPartialSum (N : ℕ) (h t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (1 / ((t - 2 * Real.pi * k) ^ 2 + h ^ 2)) • WithLp.toLp 2 ![-h, t - 2 * Real.pi * k]

theorem biotSavartPartialSum_def (N : ℕ) (h t : ℝ) :
    biotSavartPartialSum N h t =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (1 / ((t - 2 * Real.pi * k) ^ 2 + h ^ 2)) • WithLp.toLp 2 ![-h, t - 2 * Real.pi * k] := rfl

private lemma half_cot_complex_eq {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    ((1 / 2 : ℂ) * Complex.cot ((↑t + ↑h * Complex.I) / 2)).im =
      -(Real.sinh h) / (2 * (Real.cosh h - Real.cos t)) ∧
    ((1 / 2 : ℂ) * Complex.cot ((↑t + ↑h * Complex.I) / 2)).re =
      Real.sin t / (2 * (Real.cosh h - Real.cos t)) := by
  set α : ℝ := t / 2
  set β : ℝ := h / 2
  have ht : t = 2 * α := by dsimp [α]; ring
  have hh2 : h = 2 * β := by dsimp [β]; ring
  have harg : (↑t + ↑h * Complex.I) / 2 = (α : ℂ) + (β : ℂ) * Complex.I := by
    simp only [α, β, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
  have hcos : Complex.cos ((α : ℂ) + (β : ℂ) * Complex.I) =
      ↑(Real.cos α * Real.cosh β) - ↑(Real.sin α * Real.sinh β) * Complex.I := by
    rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_cosh, Complex.ofReal_sinh,
      Complex.ofReal_mul]; ring
  have hsin : Complex.sin ((α : ℂ) + (β : ℂ) * Complex.I) =
      ↑(Real.sin α * Real.cosh β) + ↑(Real.cos α * Real.sinh β) * Complex.I := by
    rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_cosh, Complex.ofReal_sinh,
      Complex.ofReal_mul]; ring
  have hsc := Real.sin_sq_add_cos_sq α
  have hch := Real.cosh_sq_sub_sinh_sq β
  set A : ℝ := Real.cos α * Real.cosh β
  set B : ℝ := Real.sin α * Real.sinh β
  set C : ℝ := Real.sin α * Real.cosh β
  set D : ℝ := Real.cos α * Real.sinh β
  have hden_id : C ^ 2 + D ^ 2 = (Real.cosh h - Real.cos t) / 2 := by
    rw [ht, hh2, Real.cos_two_mul, Real.cosh_two_mul]; dsimp [C, D]; nlinarith
  have hnum_re : A * C - B * D = Real.sin t / 2 := by
    rw [ht, Real.sin_two_mul]; dsimp [A, B, C, D]
    linear_combination Real.sin α * Real.cos α * hch
  have hnum_im : -B * C - A * D = -(Real.sinh h) / 2 := by
    rw [hh2, Real.sinh_two_mul]; dsimp [A, B, C, D]
    linear_combination -Real.sinh β * Real.cosh β * hsc
  have hpos : 0 < Real.cosh h - Real.cos t := cosh_sub_cos_pos hh t
  have hcd_ne : C ^ 2 + D ^ 2 ≠ 0 := by linarith
  have hcd : (C : ℂ) + (D : ℂ) * Complex.I ≠ 0 := fun h0 ↦ by
    have hre : C = 0 := by simpa using congrArg Complex.re h0
    have him : D = 0 := by simpa using congrArg Complex.im h0
    exact hcd_ne (by simp [hre, him])
  set u : ℝ := Real.sin t / (2 * (Real.cosh h - Real.cos t))
  set v : ℝ := -(Real.sinh h) / (2 * (Real.cosh h - Real.cos t))
  have hval : (1 / 2 : ℂ) * Complex.cot ((↑t + ↑h * Complex.I) / 2) =
      (u : ℂ) + (v : ℂ) * Complex.I := by
    rw [harg, Complex.cot, hcos, hsin, mul_div_assoc', div_eq_iff hcd]
    have hu : u = (A * C - B * D) / (2 * (C ^ 2 + D ^ 2)) := by
      dsimp [u]; rw [hnum_re, hden_id]; field_simp [hpos.ne']
    have hv : v = (-B * C - A * D) / (2 * (C ^ 2 + D ^ 2)) := by
      dsimp [v]; rw [hnum_im, hden_id]; field_simp [hpos.ne']
    apply Complex.ext
    · suffices (1 / 2 : ℝ) * A = u * C - v * D by simpa
      rw [hu, hv]; field_simp [hcd_ne]; ring
    · suffices -(1 / 2 : ℝ) * B = u * D + v * C by simpa
      rw [hu, hv]; field_simp [hcd_ne]; ring
  rw [hval]
  exact ⟨by simp, by simp⟩

private lemma complex_biotSavart_term_parts {h : ℝ} (hh : h ≠ 0) (t : ℝ) (k : ℤ) :
    (1 / ((↑t - 2 * ↑Real.pi * (k : ℂ)) + ↑h * Complex.I)).im =
      -h / ((t - 2 * Real.pi * k) ^ 2 + h ^ 2) ∧
    (1 / ((↑t - 2 * ↑Real.pi * (k : ℂ)) + ↑h * Complex.I)).re =
      (t - 2 * Real.pi * k) / ((t - 2 * Real.pi * k) ^ 2 + h ^ 2) := by
  set a : ℝ := t - 2 * Real.pi * k
  set x : ℝ := a / (a ^ 2 + h ^ 2)
  set y : ℝ := -h / (a ^ 2 + h ^ 2)
  have hden : a ^ 2 + h ^ 2 ≠ 0 := by positivity
  have hcz : (a : ℂ) + (h : ℂ) * Complex.I ≠ 0 := fun h0 ↦
    hh (by simpa using congrArg Complex.im h0)
  have heq : 1 / ((a : ℂ) + (h : ℂ) * Complex.I) = (x : ℂ) + (y : ℂ) * Complex.I := by
    rw [div_eq_iff hcz]
    apply Complex.ext
    · simp; dsimp [x, y]; field_simp [hden]; ring
    · simp; dsimp [x, y]; field_simp [hden]; ring
  rw [show (↑t - 2 * ↑Real.pi * (k : ℂ)) = (a : ℂ) by simp [a], heq]
  exact ⟨by simp, by simp⟩

private lemma sum_Icc_neg_eq_zero_add_range (f : ℤ → ℂ) (N : ℕ) :
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f k =
      f 0 + ∑ j ∈ Finset.range N, (f (j + 1 : ℤ) + f (-(j + 1 : ℤ))) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc (-(↑(n + 1) : ℤ)) (↑(n + 1) : ℤ) =
        insert (↑(n + 1) : ℤ)
          (insert (-(↑(n + 1) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : (↑(n + 1) : ℤ) ∉
        insert (-(↑(n + 1) : ℤ)) (Finset.Icc (-(n : ℤ)) (n : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : (-(↑(n + 1) : ℤ)) ∉ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, Finset.sum_range_succ]
    push_cast; ring

/-- **Convergence of the periodized 2D Biot–Savart partial sums**: for every nonzero vertical
offset $h \neq 0$ and every $t \in \mathbb{R}$, the symmetric partial sums $S_N(h, t)$ converge
to the periodized Biot–Savart kernel $K(h, t)$ as $N \to \infty$. -/
theorem tendsto_biotSavartPartialSum {h : ℝ} (hh : h ≠ 0) (t : ℝ) :
    Filter.Tendsto (fun N ↦ biotSavartPartialSum N h t) Filter.atTop
      (𝓝 (periodizedBiotSavartKernel h t)) := by
  set z : ℂ := ((t : ℂ) + (h : ℂ) * Complex.I) / (2 * Real.pi)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hpi
  have hz : z ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    have him := congrArg Complex.im hk
    have hz_im : z.im = h / (2 * Real.pi) := by
      have hz_eq : z = ((t : ℂ) + (h : ℂ) * Complex.I) / ((2 * Real.pi : ℝ) : ℂ) := by
        simp [z]
      rw [hz_eq, Complex.div_ofReal_im]
      simp
    rw [Complex.intCast_im, hz_im] at him
    exact hh ((div_eq_zero_iff.mp him.symm).resolve_right hpi)
  have htend_cot : Tendsto (fun N : ℕ ↦
      (1 / (2 * (Real.pi : ℂ))) * (1 / z + ∑ j ∈ Finset.range N, cotTerm z j))
      atTop (𝓝 ((1 / 2 : ℂ) * Complex.cot ((↑t + ↑h * Complex.I) / 2))) := by
    have hlim : (1 / (2 * (Real.pi : ℂ))) *
        (1 / z + (↑Real.pi * Complex.cot (↑Real.pi * z) - 1 / z)) =
        (1 / 2 : ℂ) * Complex.cot ((↑t + ↑h * Complex.I) / 2) := by
      have hpz : (Real.pi : ℂ) * z = (↑t + ↑h * Complex.I) / 2 := by
        simp only [z]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      rw [hpz]; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]; ring
    rw [← hlim]
    exact ((tendsto_logDeriv_euler_cot_sub hz).const_add (1 / z)).const_mul
      (1 / (2 * (Real.pi : ℂ)))
  have hsum_eq : ∀ N : ℕ,
      (1 / (2 * (Real.pi : ℂ))) * (1 / z + ∑ j ∈ Finset.range N, cotTerm z j) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (1 / ((↑t - 2 * ↑Real.pi * (k : ℂ)) + ↑h * Complex.I)) := by
    intro N
    rw [sum_Icc_neg_eq_zero_add_range (fun k : ℤ ↦
      1 / ((↑t - 2 * ↑Real.pi * (k : ℂ)) + ↑h * Complex.I)) N, mul_add, Finset.mul_sum]
    congr 1
    · simp only [z, Int.cast_zero, mul_zero, sub_zero]; field_simp [hpiC]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [cotTerm, z, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_neg]
      rw [mul_add]
      congr 1 <;> (field_simp [hpiC]; ring)
  have hcoord0 : ∀ N : ℕ, biotSavartPartialSum N h t 0 =
      ((1 / (2 * (Real.pi : ℂ))) * (1 / z + ∑ j ∈ Finset.range N, cotTerm z j)).im := by
    intro N
    rw [hsum_eq N, biotSavartPartialSum_def, Complex.im_sum]
    rw [show (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 / ((t - 2 * Real.pi * k) ^ 2 + h ^ 2)) •
        WithLp.toLp 2 ![-h, t - 2 * Real.pi * k]) 0 =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), -h / ((t - 2 * Real.pi * k) ^ 2 + h ^ 2) by
      simp [div_eq_inv_mul]]
    exact Finset.sum_congr rfl fun k _ ↦ (complex_biotSavart_term_parts hh t k).1.symm
  have hcoord1 : ∀ N : ℕ, biotSavartPartialSum N h t 1 =
      ((1 / (2 * (Real.pi : ℂ))) * (1 / z + ∑ j ∈ Finset.range N, cotTerm z j)).re := by
    intro N
    rw [hsum_eq N, biotSavartPartialSum_def, Complex.re_sum]
    rw [show (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 / ((t - 2 * Real.pi * k) ^ 2 + h ^ 2)) •
        WithLp.toLp 2 ![-h, t - 2 * Real.pi * k]) 1 =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (t - 2 * Real.pi * k) / ((t - 2 * Real.pi * k) ^ 2 + h ^ 2) by
      simp [div_eq_inv_mul]]
    exact Finset.sum_congr rfl fun k _ ↦ (complex_biotSavart_term_parts hh t k).2.symm
  obtain ⟨hlim0, hlim1⟩ := half_cot_complex_eq hh t
  have hpi_tend : Tendsto (fun N ↦ (EuclideanSpace.equiv (Fin 2) ℝ) (biotSavartPartialSum N h t))
      atTop (𝓝 ((EuclideanSpace.equiv (Fin 2) ℝ) (periodizedBiotSavartKernel h t))) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · change Tendsto (fun N ↦ biotSavartPartialSum N h t 0) atTop
        (𝓝 (periodizedBiotSavartKernel h t 0))
      simp_rw [hcoord0, periodizedBiotSavartKernel_apply_zero, ← hlim0]
      exact Complex.continuous_im.continuousAt.tendsto.comp htend_cot
    · change Tendsto (fun N ↦ biotSavartPartialSum N h t 1) atTop
        (𝓝 (periodizedBiotSavartKernel h t 1))
      simp_rw [hcoord1, periodizedBiotSavartKernel_apply_one, ← hlim1]
      exact Complex.continuous_re.continuousAt.tendsto.comp htend_cot
  simpa [Function.comp_def] using
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.tendsto.comp hpi_tend

/-- Exact $L^1([0, 2\pi])$ integral of the $0$-component of the periodized 2D Biot–Savart kernel:
for every $h \neq 0$,
$$\int_0^{2\pi} |K(h, t)_0|\,dt = \pi.$$ -/
theorem integral_abs_periodizedBiotSavartKernel_zero {h : ℝ} (hh : h ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), |periodizedBiotSavartKernel h t 0| = Real.pi := by
  set r : ℝ := Real.exp (-|h|)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [abs_pos.mpr hh])
  have hdenom_pos : ∀ t : ℝ, 0 < 1 - r * Real.cos t := fun t ↦ by nlinarith [Real.cos_le_one t]
  have hquad_pos : ∀ t : ℝ, 0 < 1 - 2 * r * Real.cos t + r ^ 2 := fun t ↦ by
    nlinarith [Real.cos_le_one t, sq_nonneg (1 - r)]
  have hpoisson : ∀ t : ℝ, |periodizedBiotSavartKernel h t 0| =
      (1 - r ^ 2) / (2 * (1 - 2 * r * Real.cos t + r ^ 2)) := by
    intro t
    have hc_pos : 0 < Real.cosh h - Real.cos t := cosh_sub_cos_pos hh t
    rw [periodizedBiotSavartKernel_apply_zero, abs_div, abs_neg,
      abs_of_pos (by linarith : 0 < 2 * (Real.cosh h - Real.cos t))]
    have habs_sinh : |Real.sinh h| = Real.sinh |h| := by
      rcases le_or_gt 0 h with hle | hlt
      · rw [abs_of_nonneg hle, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hle)]
      · rw [abs_of_neg hlt, abs_of_neg (Real.sinh_neg_iff.mpr hlt), Real.sinh_neg]
    have hcosh_abs : Real.cosh h = Real.cosh |h| := by
      rcases le_or_gt 0 h with hle | hlt
      · rw [abs_of_nonneg hle]
      · rw [abs_of_neg hlt, Real.cosh_neg]
    have he : Real.exp |h| * r = 1 := by
      simp only [r, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : Real.sinh |h| = Real.exp |h| * (1 - r ^ 2) / 2 := by
      rw [Real.sinh_eq]
      change (Real.exp |h| - r) / 2 = Real.exp |h| * (1 - r ^ 2) / 2
      linear_combination (r / 2) * he
    have h2 : Real.cosh |h| - Real.cos t = Real.exp |h| * (1 - 2 * r * Real.cos t + r ^ 2) / 2 := by
      rw [Real.cosh_eq]
      change (Real.exp |h| + r) / 2 - Real.cos t =
        Real.exp |h| * (1 - 2 * r * Real.cos t + r ^ 2) / 2
      linear_combination (Real.cos t - r / 2) * he
    rw [habs_sinh, hcosh_abs, h1, h2]
    have he_ne : Real.exp |h| ≠ 0 := (Real.exp_pos _).ne'
    have hq_ne : 1 - 2 * r * Real.cos t + r ^ 2 ≠ 0 := (hquad_pos t).ne'
    field_simp [he_ne, hq_ne]
  let G : ℝ → ℝ := fun t ↦ t / 2 + Real.arctan (r * Real.sin t / (1 - r * Real.cos t))
  have hderiv : ∀ t : ℝ,
      HasDerivAt G ((1 - r ^ 2) / (2 * (1 - 2 * r * Real.cos t + r ^ 2))) t := by
    intro t
    have hnum : HasDerivAt (fun s ↦ r * Real.sin s) (r * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul r
    have hden : HasDerivAt (fun s ↦ 1 - r * Real.cos s) (r * Real.sin t) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((Real.hasDerivAt_cos t).const_mul r)
    have harctan : HasDerivAt (fun s ↦ Real.arctan (r * Real.sin s / (1 - r * Real.cos s)))
        (1 / (1 + (r * Real.sin t / (1 - r * Real.cos t)) ^ 2) *
          ((r * Real.cos t * (1 - r * Real.cos t) - r * Real.sin t * (r * Real.sin t)) /
            (1 - r * Real.cos t) ^ 2)) t :=
      (Real.hasDerivAt_arctan _).comp t (hnum.fun_div hden (hdenom_pos t).ne')
    have hlin : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t := by
      simpa using (hasDerivAt_id t).div_const (2 : ℝ)
    convert hlin.fun_add harctan using 1
    have hd_ne : 1 - r * Real.cos t ≠ 0 := (hdenom_pos t).ne'
    have hq_ne : 1 - 2 * r * Real.cos t + r ^ 2 ≠ 0 := (hquad_pos t).ne'
    have h1u : 1 + (r * Real.sin t / (1 - r * Real.cos t)) ^ 2 =
        (1 - 2 * r * Real.cos t + r ^ 2) / (1 - r * Real.cos t) ^ 2 := by
      field_simp [hd_ne]; nlinarith [Real.sin_sq_add_cos_sq t]
    have hnum_eq : r * Real.cos t * (1 - r * Real.cos t) - r * Real.sin t * (r * Real.sin t) =
        r * Real.cos t - r ^ 2 := by linear_combination -r ^ 2 * Real.sin_sq_add_cos_sq t
    rw [h1u, hnum_eq]
    have hstep : 1 / ((1 - 2 * r * Real.cos t + r ^ 2) / (1 - r * Real.cos t) ^ 2) *
        ((r * Real.cos t - r ^ 2) / (1 - r * Real.cos t) ^ 2) =
        (r * Real.cos t - r ^ 2) / (1 - 2 * r * Real.cos t + r ^ 2) := by
      field_simp [hd_ne, hq_ne]
    rw [hstep]
    set q : ℝ := 1 - 2 * r * Real.cos t + r ^ 2
    have hq0 : q ≠ 0 := hq_ne
    have hq_def : q = 1 - 2 * r * Real.cos t + r ^ 2 := rfl
    field_simp [hq0]
    rw [hq_def]
    ring
  have hcont : Continuous (fun t ↦ (1 - r ^ 2) / (2 * (1 - 2 * r * Real.cos t + r ^ 2))) :=
    continuous_const.div (by fun_prop) (fun t ↦ by linarith [hquad_pos t])
  simp_rw [hpoisson]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hcont.intervalIntegrable 0 (2 * Real.pi))]
  simp [G, Real.sin_two_pi]

/-- Exact $L^1([0, 2\pi])$ integral of the $1$-component of the periodized 2D Biot–Savart kernel:
for every $h \neq 0$,
$$\int_0^{2\pi} |K(h, t)_1|\,dt = \log\!\left(\frac{\cosh h + 1}{\cosh h - 1}\right).$$ -/
theorem integral_abs_periodizedBiotSavartKernel_one {h : ℝ} (hh : h ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), |periodizedBiotSavartKernel h t 1| =
      Real.log ((Real.cosh h + 1) / (Real.cosh h - 1)) := by
  have hcont_abs : Continuous (fun t ↦ |periodizedBiotSavartKernel h t 1|) :=
    continuous_abs.comp ((EuclideanSpace.proj 1).continuous.comp
      (continuous_periodizedBiotSavartKernel_right hh))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_abs.intervalIntegrable 0 Real.pi)
    (hcont_abs.intervalIntegrable Real.pi (2 * Real.pi))]
  let H : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.log (Real.cosh h - Real.cos t)
  have hH_deriv : ∀ t : ℝ, HasDerivAt H (Real.sin t / (2 * (Real.cosh h - Real.cos t))) t := by
    intro t
    have hinner : HasDerivAt (fun s ↦ Real.cosh h - Real.cos s) (Real.sin t) t := by
      simpa using (hasDerivAt_const t (Real.cosh h)).fun_sub (Real.hasDerivAt_cos t)
    have hlog := hinner.log (cosh_sub_cos_pos hh t).ne'
    convert hlog.const_mul (1 / 2 : ℝ) using 1
    field_simp [(cosh_sub_cos_pos hh t).ne']
  have hcont_f : Continuous (fun t ↦ Real.sin t / (2 * (Real.cosh h - Real.cos t))) :=
    Real.continuous_sin.div (by fun_prop) (fun t ↦ by linarith [cosh_sub_cos_pos hh t])
  have hint1 : ∫ t in (0 : ℝ)..Real.pi, |periodizedBiotSavartKernel h t 1| =
      H Real.pi - H 0 := by
    have hcongr : Set.EqOn (fun t ↦ |periodizedBiotSavartKernel h t 1|)
        (fun t ↦ Real.sin t / (2 * (Real.cosh h - Real.cos t))) (Set.uIcc 0 Real.pi) := by
      intro t ht
      rw [Set.uIcc_of_le Real.pi_pos.le] at ht
      dsimp only
      rw [periodizedBiotSavartKernel_apply_one, abs_div,
        abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ht),
        abs_of_pos (by linarith [cosh_sub_cos_pos hh t])]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hH_deriv t)
        (hcont_f.intervalIntegrable 0 Real.pi)]
  have hint2 : ∫ t in Real.pi..(2 * Real.pi), |periodizedBiotSavartKernel h t 1| =
      H Real.pi - H (2 * Real.pi) := by
    have hcongr : Set.EqOn (fun t ↦ |periodizedBiotSavartKernel h t 1|)
        (fun t ↦ -(Real.sin t / (2 * (Real.cosh h - Real.cos t))))
        (Set.uIcc Real.pi (2 * Real.pi)) := by
      intro t ht
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht
      have hsin_nonpos : Real.sin t ≤ 0 := by
        have := Real.sin_nonneg_of_mem_Icc
          (show t - Real.pi ∈ Set.Icc 0 Real.pi from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        rw [Real.sin_sub_pi] at this; linarith
      dsimp only
      rw [periodizedBiotSavartKernel_apply_one, abs_div, abs_of_nonpos hsin_nonpos,
        abs_of_pos (by linarith [cosh_sub_cos_pos hh t]), neg_div]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hH_deriv t).fun_neg)
        (hcont_f.neg.intervalIntegrable Real.pi (2 * Real.pi))]
    ring
  rw [hint1, hint2]
  have h1 : 0 < Real.cosh h + 1 := by linarith [Real.one_lt_cosh.mpr hh]
  have h2 : 0 < Real.cosh h - 1 := by linarith [Real.one_lt_cosh.mpr hh]
  simp only [H, Real.cos_pi, Real.cos_zero, Real.cos_two_pi, sub_neg_eq_add]
  rw [Real.log_div h1.ne' h2.ne']; ring

/-- Pointwise $L^1([0, 2\pi])$ norm bound for the periodized 2D Biot–Savart kernel:
$$\int_0^{2\pi} \|K(h, t)\|\,dt \le \pi + \log\!\left(\frac{\cosh h + 1}{\cosh h - 1}\right).$$ -/
theorem integral_norm_periodizedBiotSavartKernel_le {h : ℝ} (hh : h ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), ‖periodizedBiotSavartKernel h t‖ ≤
      Real.pi + Real.log ((Real.cosh h + 1) / (Real.cosh h - 1)) := by
  have hcont := continuous_periodizedBiotSavartKernel_right hh
  have hcont0 : Continuous (fun t ↦ |periodizedBiotSavartKernel h t 0|) :=
    continuous_abs.comp ((EuclideanSpace.proj 0).continuous.comp hcont)
  have hcont1 : Continuous (fun t ↦ |periodizedBiotSavartKernel h t 1|) :=
    continuous_abs.comp ((EuclideanSpace.proj 1).continuous.comp hcont)
  have hle : ∀ t : ℝ, ‖periodizedBiotSavartKernel h t‖ ≤
      |periodizedBiotSavartKernel h t 0| + |periodizedBiotSavartKernel h t 1| := fun t ↦ by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_euclideanFinTwo]
    nlinarith [abs_nonneg (periodizedBiotSavartKernel h t 0),
      abs_nonneg (periodizedBiotSavartKernel h t 1),
      sq_abs (periodizedBiotSavartKernel h t 0), sq_abs (periodizedBiotSavartKernel h t 1)]
  calc ∫ t in (0 : ℝ)..(2 * Real.pi), ‖periodizedBiotSavartKernel h t‖
      ≤ ∫ t in (0 : ℝ)..(2 * Real.pi),
          (|periodizedBiotSavartKernel h t 0| + |periodizedBiotSavartKernel h t 1|) :=
        intervalIntegral.integral_mono_on (by positivity)
          (hcont.norm.intervalIntegrable _ _) ((hcont0.add hcont1).intervalIntegrable _ _)
          (fun t _ ↦ hle t)
    _ = (∫ t in (0 : ℝ)..(2 * Real.pi), |periodizedBiotSavartKernel h t 0|) +
          (∫ t in (0 : ℝ)..(2 * Real.pi), |periodizedBiotSavartKernel h t 1|) :=
        intervalIntegral.integral_add (hcont0.intervalIntegrable _ _)
          (hcont1.intervalIntegrable _ _)
    _ = Real.pi + Real.log ((Real.cosh h + 1) / (Real.cosh h - 1)) := by
        rw [integral_abs_periodizedBiotSavartKernel_zero hh,
          integral_abs_periodizedBiotSavartKernel_one hh]

private lemma cosh_sub_one_ge_half_sq (h : ℝ) : h ^ 2 / 2 ≤ Real.cosh h - 1 := by
  have h2 : Real.cosh h - 1 = 2 * Real.sinh (h / 2) ^ 2 := by
    have hh : h = 2 * (h / 2) := by ring
    conv_lhs => rw [hh, Real.cosh_two_mul]
    linarith [Real.cosh_sq_sub_sinh_sq (h / 2)]
  have hsinh_ge : |h / 2| ≤ |Real.sinh (h / 2)| := by
    rcases le_or_gt 0 (h / 2) with hle | hlt
    · rw [abs_of_nonneg hle, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hle)]
      exact Real.self_le_sinh_iff.mpr hle
    · rw [abs_of_neg hlt, abs_of_neg (Real.sinh_neg_iff.mpr hlt)]
      linarith [Real.sinh_le_self_iff.mpr hlt.le]
  have hsq : (h / 2) ^ 2 ≤ Real.sinh (h / 2) ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr hsinh_ge
  linarith

/-- Explicit logarithmic upper bound on the $L^1([0, 2\pi])$ norm of the periodized 2D
Biot–Savart kernel: for every $h \neq 0$,
$$\int_0^{2\pi} \|K(h, t)\|\,dt \le \pi + \log\!\left(1 + \frac{4}{h^2}\right).$$ -/
theorem integral_norm_periodizedBiotSavartKernel_le_log {h : ℝ} (hh : h ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), ‖periodizedBiotSavartKernel h t‖ ≤
      Real.pi + Real.log (1 + 4 / h ^ 2) := by
  refine (integral_norm_periodizedBiotSavartKernel_le hh).trans ?_
  have hpos : 0 < Real.cosh h - 1 := by linarith [Real.one_lt_cosh.mpr hh]
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hratio : (Real.cosh h + 1) / (Real.cosh h - 1) = 1 + 2 / (Real.cosh h - 1) := by
    field_simp [hpos.ne']; ring
  have hinv : 2 / (Real.cosh h - 1) ≤ 4 / h ^ 2 := by
    rw [div_le_div_iff₀ hpos hh2]; linarith [cosh_sub_one_ge_half_sq h]
  have hlog : Real.log ((Real.cosh h + 1) / (Real.cosh h - 1)) ≤ Real.log (1 + 4 / h ^ 2) := by
    rw [hratio]
    exact Real.log_le_log (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hpos]) (by linarith)
  linarith

private lemma log_one_add_four_div_sq_le {h : ℝ} (hh : h ≠ 0) :
    Real.log (1 + 4 / h ^ 2) ≤ 4 * Real.sqrt 2 * |h| ^ (-(1 / 2 : ℝ)) := by
  have hh_pos : 0 < |h| := abs_pos.mpr hh
  have hx_pos : 0 < 4 / h ^ 2 := by positivity
  set y : ℝ := (1 + 4 / h ^ 2) ^ (1 / 4 : ℝ)
  set z : ℝ := (4 / h ^ 2) ^ (1 / 4 : ℝ)
  have hy_pos : 0 < y := Real.rpow_pos_of_pos (by positivity) _
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hx_pos _
  have hlog_eq : Real.log (1 + 4 / h ^ 2) = 4 * Real.log y := by
    rw [Real.log_rpow (by positivity)]; ring
  have hy_le : y ≤ 1 + z := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
    have hy4 : y ^ (4 : ℕ) = 1 + 4 / h ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hz4 : z ^ (4 : ℕ) = 4 / h ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hy4, show (1 + z) ^ (4 : ℕ) = 1 + 4 * z + 6 * z ^ 2 + 4 * z ^ 3 + z ^ 4 by ring, hz4]
    have h1 : 0 ≤ 4 * z + 6 * z ^ 2 + 4 * z ^ 3 := by positivity
    linarith
  have hz_eq : z = Real.sqrt 2 * |h| ^ (-(1 / 2 : ℝ)) := by
    have h4 : (4 / h ^ 2 : ℝ) = 4 * (|h| ^ (2 : ℝ))⁻¹ := by
      rw [div_eq_mul_inv, Real.rpow_two, sq_abs]
    rw [show z = (4 / h ^ 2) ^ (1 / 4 : ℝ) from rfl, h4,
      Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_mul hh_pos.le, ← Real.rpow_neg hh_pos.le]
    have h4pow : (4 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        Real.sqrt_eq_rpow]; norm_num
    rw [h4pow]; norm_num
  linarith [Real.log_le_sub_one_of_pos hy_pos]

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun h : ℝ ↦ Real.exp (-c * |h|)) := by
  have h1 : IntegrableOn (fun h : ℝ ↦ Real.exp (-c * |h|)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).congr_fun
      (fun h hh ↦ by simp [abs_of_pos (Set.mem_Ioi.mp hh)]) measurableSet_Ioi
  have h2 : IntegrableOn (fun h : ℝ ↦ Real.exp (-c * |h|)) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic (a := c) hc 0).congr_fun
      (fun h hh ↦ by simp [abs_of_nonpos (Set.mem_Iic.mp hh)]) measurableSet_Iic
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

private lemma integral_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    ∫ h : ℝ, Real.exp (-c * |h|) = 2 / c := by
  have hint := integrable_exp_neg_mul_abs hc
  have hsplit : ∫ h : ℝ, Real.exp (-c * |h|) =
      (∫ h in Set.Iic 0, Real.exp (-c * |h|)) + (∫ h in Set.Ioi 0, Real.exp (-c * |h|)) := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint.integrableOn
      hint.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
  have hIoi : ∫ h in Set.Ioi 0, Real.exp (-c * |h|) = 1 / c := by
    calc ∫ h in Set.Ioi 0, Real.exp (-c * |h|)
        = ∫ h in Set.Ioi 0, Real.exp (-c * h) :=
          setIntegral_congr_fun measurableSet_Ioi (fun h hh ↦ by simp [abs_of_pos hh])
      _ = 1 / c := by rw [integral_exp_mul_Ioi (a := -c) (by linarith) 0]; simp [div_eq_mul_inv]
  have hIic : ∫ h in Set.Iic 0, Real.exp (-c * |h|) = 1 / c := by
    calc ∫ h in Set.Iic 0, Real.exp (-c * |h|)
        = ∫ h in Set.Iic 0, Real.exp (c * h) :=
          setIntegral_congr_fun measurableSet_Iic (fun h hh ↦ by simp [abs_of_nonpos hh])
      _ = 1 / c := by rw [integral_exp_mul_Iic (a := c) hc 0]; simp [div_eq_mul_inv]
  rw [hsplit, hIoi, hIic]; ring

private lemma integrable_exp_neg_mul_abs_rpow_and_le {c : ℝ} (hc : 0 < c) :
    Integrable (fun h : ℝ ↦ Real.exp (-c * |h|) * |h| ^ (-(1 / 2 : ℝ))) ∧
    ∫ h : ℝ, Real.exp (-c * |h|) * |h| ^ (-(1 / 2 : ℝ)) ≤ 4 + 2 / c := by
  set f : ℝ → ℝ := fun h ↦ Real.exp (-c * |h|) * |h| ^ (-(1 / 2 : ℝ))
  set g1 : ℝ → ℝ := Set.indicator (Set.Ioc (0 : ℝ) 1) (fun x ↦ x ^ (-(1 / 2 : ℝ)))
  set g2 : ℝ → ℝ := fun h ↦ g1 (-h)
  have hmeas : AEStronglyMeasurable f volume :=
    ((continuous_const.mul continuous_abs).rexp.measurable.mul
      (continuous_abs.measurable.pow_const _)).aestronglyMeasurable
  have hrpow : IntegrableOn (fun h : ℝ ↦ h ^ (-(1 / 2 : ℝ))) (Set.Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hg1 : Integrable g1 := (integrable_indicator_iff measurableSet_Ioc).mpr hrpow
  have hg2 : Integrable g2 := hg1.comp_neg
  have hexp := integrable_exp_neg_mul_abs hc
  have hdom : Integrable (fun h : ℝ ↦ g1 h + g2 h + Real.exp (-c * |h|)) :=
    (hg1.add hg2).add hexp
  have hg1_nonneg : ∀ h : ℝ, 0 ≤ g1 h := fun h ↦
    Set.indicator_nonneg (fun x (hx : x ∈ Set.Ioc (0 : ℝ) 1) ↦ Real.rpow_nonneg hx.1.le _) h
  have hle_ae : ∀ᵐ h : ℝ ∂volume, f h ≤ g1 h + g2 h + Real.exp (-c * |h|) := by
    filter_upwards [ae_iff.mpr (by simp : volume {h : ℝ | ¬ h ≠ 0} = 0)] with h hh
    have h1n := hg1_nonneg h
    have h2n := hg1_nonneg (-h)
    by_cases h1 : h ∈ Set.Ioc (0 : ℝ) 1
    · have hf_le : f h ≤ g1 h := by
        dsimp [f, g1]; rw [Set.indicator_of_mem h1, abs_of_pos h1.1]
        nlinarith [Real.exp_le_one_iff.mpr (by nlinarith [h1.1] : -c * h ≤ 0),
          Real.rpow_nonneg h1.1.le (-(1 / 2 : ℝ))]
      linarith [Real.exp_pos (-c * |h|)]
    · by_cases h2 : -h ∈ Set.Ioc (0 : ℝ) 1
      · have hf_le : f h ≤ g2 h := by
          dsimp [f, g2, g1]; rw [Set.indicator_of_mem h2, abs_of_neg (by linarith [h2.1])]
          nlinarith [Real.exp_le_one_iff.mpr (by nlinarith [h2.1] : -c * (-h) ≤ 0),
            Real.rpow_nonneg h2.1.le (-(1 / 2 : ℝ))]
        linarith [Real.exp_pos (-c * |h|)]
      · have hgt1 : 1 ≤ |h| := by
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at h1 h2
          rcases lt_or_gt_of_ne hh with hneg | hpos
          · rw [abs_of_neg hneg]; rcases h2 with h2a | h2b <;> linarith
          · rw [abs_of_pos hpos]; rcases h1 with h1a | h1b <;> linarith
        have hf_le : f h ≤ Real.exp (-c * |h|) := by
          dsimp [f]
          nlinarith [Real.rpow_le_one_of_one_le_of_nonpos hgt1 (by norm_num : -(1 / 2 : ℝ) ≤ 0),
            Real.exp_pos (-c * |h|)]
        linarith
  have hint : Integrable f := hdom.mono' hmeas (hle_ae.mono fun h hh ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [f]; positivity)]; exact hh)
  have hint_g1 : ∫ h : ℝ, g1 h = 2 := by
    rw [integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))]
    norm_num
  have hint_g2 : ∫ h : ℝ, g2 h = 2 := by
    dsimp [g2]; rw [MeasureTheory.integral_neg_eq_self]; exact hint_g1
  refine ⟨hint, ?_⟩
  have hg12 : Integrable (fun h : ℝ ↦ g1 h + g2 h) := hg1.add hg2
  calc ∫ h : ℝ, f h
      ≤ ∫ h : ℝ, (g1 h + g2 h + Real.exp (-c * |h|)) := integral_mono_ae hint hdom hle_ae
    _ = (∫ h : ℝ, g1 h) + (∫ h : ℝ, g2 h) + ∫ h : ℝ, Real.exp (-c * |h|) := by
        rw [integral_add hg12 hexp, integral_add hg1 hg2]
    _ = 4 + 2 / c := by rw [hint_g1, hint_g2, integral_exp_neg_mul_abs hc]; ring

/-- Exponential-weight integrability of the $L^1([0, 2\pi])$ norm of the periodized 2D Biot–Savart
kernel: for every decay rate $c > 0$,
$$h \longmapsto e^{-c |h|} \int_0^{2\pi} \|K(h, t)\|\,dt$$
is integrable on $\mathbb{R}$. -/
theorem integrable_exp_mul_integral_norm_periodizedBiotSavartKernel {c : ℝ} (hc : 0 < c) :
    Integrable (fun h : ℝ ↦
      Real.exp (-c * |h|) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖periodizedBiotSavartKernel h t‖) := by
  have hmeas_K : Measurable (fun p : ℝ × ℝ ↦ ‖periodizedBiotSavartKernel p.1 p.2‖) := by
    have hden : Measurable (fun p : ℝ × ℝ ↦ 2 * (Real.cosh p.1 - Real.cos p.2)) :=
      measurable_const.mul ((Real.continuous_cosh.comp continuous_fst).measurable.sub
        (Real.continuous_cos.comp continuous_snd).measurable)
    have h0 := (Real.continuous_sinh.comp continuous_fst).neg.measurable.div hden
    have h1 := (Real.continuous_sin.comp continuous_snd).measurable.div hden
    exact continuous_norm.measurable.comp
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.measurable.comp
        (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> [exact h0; exact h1]))
  have hmeas_int : StronglyMeasurable
      (fun h : ℝ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), ‖periodizedBiotSavartKernel h t‖) := by
    have heq :
        (fun h : ℝ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), ‖periodizedBiotSavartKernel h t‖) =
        fun h : ℝ ↦ ∫ t, ‖periodizedBiotSavartKernel h t‖
          ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
      funext fun h ↦ intervalIntegral.integral_of_le (by positivity)
    rw [heq]
    exact hmeas_K.stronglyMeasurable.integral_prod_right'
  have hmeas : AEStronglyMeasurable (fun h : ℝ ↦
      Real.exp (-c * |h|) * ∫ t in (0 : ℝ)..(2 * Real.pi), ‖periodizedBiotSavartKernel h t‖)
      volume :=
    ((continuous_const.mul continuous_abs).rexp.stronglyMeasurable.mul
      hmeas_int).aestronglyMeasurable
  have hdom : Integrable (fun h : ℝ ↦
      Real.pi * Real.exp (-c * |h|) +
        (4 * Real.sqrt 2) * (Real.exp (-c * |h|) * |h| ^ (-(1 / 2 : ℝ)))) :=
    ((integrable_exp_neg_mul_abs hc).const_mul Real.pi).add
      ((integrable_exp_neg_mul_abs_rpow_and_le hc).1.const_mul (4 * Real.sqrt 2))
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_iff.mpr (by simp : volume {h : ℝ | ¬ h ≠ 0} = 0)] with h hh
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ‖periodizedBiotSavartKernel h t‖ :=
    intervalIntegral.integral_nonneg (by positivity) (fun _ _ ↦ norm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hint_nonneg)]
  have h3 : ∫ t in (0 : ℝ)..(2 * Real.pi), ‖periodizedBiotSavartKernel h t‖ ≤
      Real.pi + 4 * Real.sqrt 2 * |h| ^ (-(1 / 2 : ℝ)) := by
    linarith [integral_norm_periodizedBiotSavartKernel_le_log hh, log_one_add_four_div_sq_le hh]
  nlinarith [Real.exp_pos (-c * |h|)]

/-- Quantitative upper bound on the exponentially weighted $L^1$ integral of the periodized 2D
Biot–Savart kernel for any decay rate $c > 0$. -/
theorem integral_exp_mul_integral_norm_periodizedBiotSavartKernel_le {c : ℝ} (hc : 0 < c) :
    ∫ h : ℝ,
      Real.exp (-c * |h|) * (∫ t in (0 : ℝ)..(2 * Real.pi), ‖periodizedBiotSavartKernel h t‖) ≤
      2 * Real.pi / c + 4 * Real.sqrt 2 * (4 + 2 / c) := by
  have hint := integrable_exp_mul_integral_norm_periodizedBiotSavartKernel hc
  have h1 := integrable_exp_neg_mul_abs hc
  have ⟨h2, h2_le⟩ := integrable_exp_neg_mul_abs_rpow_and_le hc
  have hdom : Integrable (fun h : ℝ ↦
      Real.pi * Real.exp (-c * |h|) +
        (4 * Real.sqrt 2) * (Real.exp (-c * |h|) * |h| ^ (-(1 / 2 : ℝ)))) :=
    (h1.const_mul Real.pi).add (h2.const_mul (4 * Real.sqrt 2))
  have hle_ae : ∀ᵐ h : ℝ ∂volume,
      Real.exp (-c * |h|) * (∫ t in (0 : ℝ)..(2 * Real.pi), ‖periodizedBiotSavartKernel h t‖) ≤
        Real.pi * Real.exp (-c * |h|) +
          (4 * Real.sqrt 2) * (Real.exp (-c * |h|) * |h| ^ (-(1 / 2 : ℝ))) := by
    filter_upwards [ae_iff.mpr (by simp : volume {h : ℝ | ¬ h ≠ 0} = 0)] with h hh
    have h3 : ∫ t in (0 : ℝ)..(2 * Real.pi), ‖periodizedBiotSavartKernel h t‖ ≤
        Real.pi + 4 * Real.sqrt 2 * |h| ^ (-(1 / 2 : ℝ)) := by
      linarith [integral_norm_periodizedBiotSavartKernel_le_log hh, log_one_add_four_div_sq_le hh]
    nlinarith [Real.exp_pos (-c * |h|)]
  calc ∫ h : ℝ,
        Real.exp (-c * |h|) * (∫ t in (0 : ℝ)..(2 * Real.pi), ‖periodizedBiotSavartKernel h t‖)
      ≤ ∫ h : ℝ, (Real.pi * Real.exp (-c * |h|) +
          (4 * Real.sqrt 2) * (Real.exp (-c * |h|) * |h| ^ (-(1 / 2 : ℝ)))) :=
        integral_mono_ae hint hdom hle_ae
    _ = Real.pi * (∫ h : ℝ, Real.exp (-c * |h|)) +
          4 * Real.sqrt 2 * (∫ h : ℝ, Real.exp (-c * |h|) * |h| ^ (-(1 / 2 : ℝ))) := by
        rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ 2 * Real.pi / c + 4 * Real.sqrt 2 * (4 + 2 / c) := by
        rw [integral_exp_neg_mul_abs hc]
        have hpi : Real.pi * (2 / c) = 2 * Real.pi / c := by ring
        have hsqrt : 0 ≤ 4 * Real.sqrt 2 := by positivity
        nlinarith

/-- Uniform positive upper bound on the exponentially weighted $L^1$ integral of the periodized 2D
Biot–Savart kernel for any decay rate $c > 0$. -/
theorem exists_integral_exp_mul_integral_norm_periodizedBiotSavartKernel_le {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∫ h : ℝ,
      Real.exp (-c * |h|) * (∫ t in (0 : ℝ)..(2 * Real.pi), ‖periodizedBiotSavartKernel h t‖) ≤
        C :=
  ⟨2 * Real.pi / c + 4 * Real.sqrt 2 * (4 + 2 / c), by positivity,
    integral_exp_mul_integral_norm_periodizedBiotSavartKernel_le hc⟩

end PeriodizedBiotSavart

/-! ### Section 4: Nontrivial positive and negative witnesses -/

section Witnesses

/-- Planar reflection $(x_0, x_1) \mapsto (x_0, -x_1)$ across the horizontal axis, packaged as a
linear isometry equivalence. -/
@[expose] def reflectAxis1ₗᵢ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![v 0, -v 1]
  invFun v := WithLp.toLp 2 ![v 0, -v 1]
  map_add' u v := by ext i; fin_cases i <;> simp [neg_add_rev, add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    change v 0 ^ 2 + (-v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2
    ring

theorem reflectAxis1ₗᵢ_def (v : EuclideanSpace ℝ (Fin 2)) :
    reflectAxis1ₗᵢ v = WithLp.toLp 2 ![v 0, -v 1] := rfl

@[simp, grind =]
theorem reflectAxis1ₗᵢ_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    reflectAxis1ₗᵢ v 0 = v 0 := rfl

@[simp, grind =]
theorem reflectAxis1ₗᵢ_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    reflectAxis1ₗᵢ v 1 = -v 1 := rfl

/-- The reflection `reflectAxis1ₗᵢ` is orientation-reversing ($\det = -1$). -/
@[simp, grind =]
theorem isometryDet2D_reflectAxis1ₗᵢ : isometryDet2D reflectAxis1ₗᵢ = -1 := by
  simp [isometryDet2D_def]

/-- The reflection `reflectAxis1ₗᵢ` anti-commutes with `EuclideanSpace.rotQuarterFinTwoₗᵢ`. -/
theorem reflectAxis1ₗᵢ_rotQuarterFinTwoₗᵢ_anticomm (v : EuclideanSpace ℝ (Fin 2)) :
    reflectAxis1ₗᵢ (EuclideanSpace.rotQuarterFinTwoₗᵢ v) =
      -EuclideanSpace.rotQuarterFinTwoₗᵢ (reflectAxis1ₗᵢ v) := by
  rw [linearIsometryEquiv_rotQuarterFinTwoₗᵢ_comm, isometryDet2D_reflectAxis1ₗᵢ, neg_one_smul]

/-- The quarter-turn rotation `EuclideanSpace.rotQuarterFinTwoₗᵢ` is orientation-preserving
($\det = 1$). -/
@[simp, grind =]
theorem isometryDet2D_rotQuarterFinTwoₗᵢ :
    isometryDet2D EuclideanSpace.rotQuarterFinTwoₗᵢ = 1 := by
  simp [isometryDet2D_def]

/-- Rigid planar rotation $u(x) = (-x_1, x_0)$ is pointwise divergence-free. -/
theorem pointwiseDiv_rotQuarterFinTwoₗᵢ (x : EuclideanSpace ℝ (Fin 2)) :
    pointwiseDiv (fun y ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ y) x = 0 := by
  have hf : fderiv ℝ (fun y ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ y) x =
      EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap :=
    EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [pointwiseDiv_euclideanFinTwo_eq, hf]
  simp

/-- Rigid planar rotation $u(x) = (-x_1, x_0)$ has constant nonzero scalar curl $2$. -/
theorem scalarCurl2D_rotQuarterFinTwoₗᵢ (x : EuclideanSpace ℝ (Fin 2)) :
    scalarCurl2D (fun y ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ y) x = 2 := by
  have hf : fderiv ℝ (fun y ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ y) x =
      EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap :=
    EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [scalarCurl2D_def, hf]
  simp; norm_num

/-- Rigid planar rotation $u(x) = (-x_1, x_0)$ satisfies $(u \cdot \nabla) u(x) = -x$. -/
theorem directionalConvection_rotQuarterFinTwoₗᵢ_self (x : EuclideanSpace ℝ (Fin 2)) :
    directionalConvection (fun y ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ y)
      (fun y ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ y) x = -x := by
  have hf : fderiv ℝ (fun y ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ y) x =
      EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap :=
    EuclideanSpace.rotQuarterFinTwoₗᵢ.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [directionalConvection_apply, hf]
  exact EuclideanSpace.rotQuarterFinTwoₗᵢ_rotQuarterFinTwoₗᵢ x

/-- Nonzero evaluation witness for the periodized 2D Biot–Savart kernel at $(h, t) = (1, 0)$. -/
theorem periodizedBiotSavartKernel_one_zero_ne_zero :
    periodizedBiotSavartKernel 1 0 ≠ 0 := by
  intro h0
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  simp only [periodizedBiotSavartKernel_apply_zero, Real.cos_zero, PiLp.zero_apply,
    div_eq_zero_iff, neg_eq_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hc
  rcases hc with hsinh | hcosh
  · linarith [Real.sinh_pos_iff.mpr one_pos]
  · linarith [Real.one_lt_cosh.mpr one_ne_zero]

end Witnesses

end TauCeti.PDE
