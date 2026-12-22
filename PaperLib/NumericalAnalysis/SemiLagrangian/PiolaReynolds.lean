module

public import PaperLib.NumericalAnalysis.SemiLagrangian.BilinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Deformed Quadrilateral Piola–Gauss–Green Theorem and 2D Reynolds Transport

This module develops oriented counterclockwise boundary-flux calculus, the two-dimensional Piola
divergence identity and Gauss–Green theorem on bilinearly deformed quadrilaterals, and the
two-dimensional Reynolds transport theorem on moving bilinear quadrilaterals (together with linear
advection–diffusion and nonlinear conservation–diffusion moving-cell balance laws) on `ℝ × ℝ`:

1. **Oriented quadrilateral boundary flux (`quadBoundaryFlux`) and affine edge normals**:
   individual edge outward-flux functionals (`bottomEdgeFlux`, `rightEdgeFlux`, `topEdgeFlux`,
   `leftEdgeFlux`), clockwise-rotated Euclidean unit normals (`edgeEuclideanLength`,
   `outwardUnitNormal`), unit-normal arc-length representation along the four straight edges of a
   bilinearly deformed cell, linearity in the vector field, and shared-edge cancellation across
   horizontally and vertically adjacent cells.
2. **Two-dimensional Piola identity and deformed quadrilateral Gauss–Green theorem
   (`integral_div_bilinearDeformMap_eq_quadBoundaryFlux`)**: exact divergence-to-boundary-flux
   identity on `bilinearDeformMap α β τ '' rectSet xL xR yB yT` for any `ContDiff ℝ 1` planar
   vector field `V` under `InjOn` and nonnegative Jacobian determinant.
3. **Two-dimensional Reynolds transport theorem on moving bilinear quadrilaterals
   (`hasDerivWithinAt_integral_bilinearDeformMap`, `hasDerivAt_integral_bilinearDeformMap`)**:
   both `HasDerivWithinAt` on arbitrary admissible time sets `J` (`t₀ ∈ J`) and two-sided
   `HasDerivAt` under local `nhds t₀` admissibility, together with the linear advection–diffusion
   and nonlinear scalar conservation–diffusion moving-cell identities.

## Main declarations

- `NumericalAnalysis.bottomEdgeFlux`, `NumericalAnalysis.rightEdgeFlux`,
  `NumericalAnalysis.topEdgeFlux`, `NumericalAnalysis.leftEdgeFlux`,
  `NumericalAnalysis.quadBoundaryFlux`, `NumericalAnalysis.edgeEuclideanLength`,
  `NumericalAnalysis.outwardUnitNormal`,
  `NumericalAnalysis.outwardUnitNormal_unit_sq`,
  `NumericalAnalysis.rotClockwise_eq_edgeEuclideanLength_smul_outwardUnitNormal`,
  `NumericalAnalysis.quadBoundaryFlux_bilinearDeformMap_eq_sum_arcLength_normal`,
  `NumericalAnalysis.quadBoundaryFlux_smul`, `NumericalAnalysis.quadBoundaryFlux_add`,
  `NumericalAnalysis.quadBoundaryFlux_sub`,
  `NumericalAnalysis.rightEdgeFlux_add_leftEdgeFlux_eq_zero`,
  `NumericalAnalysis.topEdgeFlux_add_bottomEdgeFlux_eq_zero`,
  `NumericalAnalysis.quadBoundaryFlux_add_horizontal_adj`,
  `NumericalAnalysis.quadBoundaryFlux_add_vertical_adj`.
- `NumericalAnalysis.integral_div_bilinearDeformMap_eq_quadBoundaryFlux`.
- `NumericalAnalysis.hasDerivWithinAt_integral_bilinearDeformMap`,
  `NumericalAnalysis.hasDerivAt_integral_bilinearDeformMap`,
  `NumericalAnalysis.hasDerivWithinAt_integral_linearAdvDiff_bilinearDeformMap`,
  `NumericalAnalysis.hasDerivAt_integral_linearAdvDiff_bilinearDeformMap`,
  `NumericalAnalysis.hasDerivAt_integral_lagrangianAdv_eq_zero`,
  `NumericalAnalysis.hasDerivWithinAt_integral_nonlinearConsDiff_bilinearDeformMap`,
  `NumericalAnalysis.hasDerivAt_integral_nonlinearConsDiff_bilinearDeformMap`.

## References

* Nanyi Zheng, Xiaofeng Cai, Jing-Mei Qiu, Jianxian Qiu, *Non-splitting Eulerian-Lagrangian WENO
  schemes for two-dimensional nonlinear convection-diffusion equations*, arXiv:2406.01479 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NumericalAnalysis

open Filter MeasureTheory Set
open scoped Topology Interval

/-! ### 1. Oriented Quadrilateral Boundary Flux and Affine Edge Normals -/

section BoundaryFlux

/-- Outward normal flux integral of `V` along the bottom deformed edge (`ξ ∈ xL..xR` at `yB`). -/
noncomputable def bottomEdgeFlux (xL xR yB : ℝ) (Φ V : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  ∫ ξ in xL..xR,
    ((V (Φ (ξ, yB))).1 * deriv (fun s ↦ (Φ (s, yB)).2) ξ -
      (V (Φ (ξ, yB))).2 * deriv (fun s ↦ (Φ (s, yB)).1) ξ)

/-- Outward normal flux integral of `V` along the right deformed edge (`η ∈ yB..yT` at `xR`). -/
noncomputable def rightEdgeFlux (xR yB yT : ℝ) (Φ V : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  ∫ η in yB..yT,
    ((V (Φ (xR, η))).1 * deriv (fun s ↦ (Φ (xR, s)).2) η -
      (V (Φ (xR, η))).2 * deriv (fun s ↦ (Φ (xR, s)).1) η)

/-- Outward normal flux integral of `V` along the top deformed edge (`-∫ ξ in xL..xR` at `yT`). -/
noncomputable def topEdgeFlux (xL xR yT : ℝ) (Φ V : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  -∫ ξ in xL..xR,
    ((V (Φ (ξ, yT))).1 * deriv (fun s ↦ (Φ (s, yT)).2) ξ -
      (V (Φ (ξ, yT))).2 * deriv (fun s ↦ (Φ (s, yT)).1) ξ)

/-- Outward normal flux integral of `V` along the left deformed edge (`-∫ η in yB..yT` at `xL`). -/
noncomputable def leftEdgeFlux (xL yB yT : ℝ) (Φ V : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  -∫ η in yB..yT,
    ((V (Φ (xL, η))).1 * deriv (fun s ↦ (Φ (xL, s)).2) η -
      (V (Φ (xL, η))).2 * deriv (fun s ↦ (Φ (xL, s)).1) η)

/-- Oriented counterclockwise boundary outward-flux functional around the deformed image of
`rectSet xL xR yB yT` under `Φ`. -/
noncomputable def quadBoundaryFlux (xL xR yB yT : ℝ) (Φ V : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  bottomEdgeFlux xL xR yB Φ V + rightEdgeFlux xR yB yT Φ V +
    topEdgeFlux xL xR yT Φ V + leftEdgeFlux xL yB yT Φ V

theorem bottomEdgeFlux_def (xL xR yB : ℝ) (Φ V : ℝ × ℝ → ℝ × ℝ) :
    bottomEdgeFlux xL xR yB Φ V =
      ∫ ξ in xL..xR,
        ((V (Φ (ξ, yB))).1 * deriv (fun s ↦ (Φ (s, yB)).2) ξ -
          (V (Φ (ξ, yB))).2 * deriv (fun s ↦ (Φ (s, yB)).1) ξ) := rfl

theorem rightEdgeFlux_def (xR yB yT : ℝ) (Φ V : ℝ × ℝ → ℝ × ℝ) :
    rightEdgeFlux xR yB yT Φ V =
      ∫ η in yB..yT,
        ((V (Φ (xR, η))).1 * deriv (fun s ↦ (Φ (xR, s)).2) η -
          (V (Φ (xR, η))).2 * deriv (fun s ↦ (Φ (xR, s)).1) η) := rfl

theorem topEdgeFlux_def (xL xR yT : ℝ) (Φ V : ℝ × ℝ → ℝ × ℝ) :
    topEdgeFlux xL xR yT Φ V =
      -∫ ξ in xL..xR,
        ((V (Φ (ξ, yT))).1 * deriv (fun s ↦ (Φ (s, yT)).2) ξ -
          (V (Φ (ξ, yT))).2 * deriv (fun s ↦ (Φ (s, yT)).1) ξ) := rfl

theorem leftEdgeFlux_def (xL yB yT : ℝ) (Φ V : ℝ × ℝ → ℝ × ℝ) :
    leftEdgeFlux xL yB yT Φ V =
      -∫ η in yB..yT,
        ((V (Φ (xL, η))).1 * deriv (fun s ↦ (Φ (xL, s)).2) η -
          (V (Φ (xL, η))).2 * deriv (fun s ↦ (Φ (xL, s)).1) η) := rfl

theorem quadBoundaryFlux_def (xL xR yB yT : ℝ) (Φ V : ℝ × ℝ → ℝ × ℝ) :
    quadBoundaryFlux xL xR yB yT Φ V =
      bottomEdgeFlux xL xR yB Φ V + rightEdgeFlux xR yB yT Φ V +
        topEdgeFlux xL xR yT Φ V + leftEdgeFlux xL yB yT Φ V := rfl

theorem quadBoundaryFlux_eq_sum_integrals (xL xR yB yT : ℝ) (Φ V : ℝ × ℝ → ℝ × ℝ) :
    quadBoundaryFlux xL xR yB yT Φ V =
      (∫ ξ in xL..xR,
        ((V (Φ (ξ, yB))).1 * deriv (fun s ↦ (Φ (s, yB)).2) ξ -
          (V (Φ (ξ, yB))).2 * deriv (fun s ↦ (Φ (s, yB)).1) ξ)) +
      (∫ η in yB..yT,
        ((V (Φ (xR, η))).1 * deriv (fun s ↦ (Φ (xR, s)).2) η -
          (V (Φ (xR, η))).2 * deriv (fun s ↦ (Φ (xR, s)).1) η)) -
      (∫ ξ in xL..xR,
        ((V (Φ (ξ, yT))).1 * deriv (fun s ↦ (Φ (s, yT)).2) ξ -
          (V (Φ (ξ, yT))).2 * deriv (fun s ↦ (Φ (s, yT)).1) ξ)) -
      (∫ η in yB..yT,
        ((V (Φ (xL, η))).1 * deriv (fun s ↦ (Φ (xL, s)).2) η -
          (V (Φ (xL, η))).2 * deriv (fun s ↦ (Φ (xL, s)).1) η)) := by
  simp only [quadBoundaryFlux_def, bottomEdgeFlux_def, rightEdgeFlux_def,
    topEdgeFlux_def, leftEdgeFlux_def]; ring

/-- Euclidean length `√(t.1^2 + t.2^2)` of a planar edge vector `t : ℝ × ℝ`. -/
noncomputable def edgeEuclideanLength (t : ℝ × ℝ) : ℝ :=
  √(t.1 ^ 2 + t.2 ^ 2)

/-- Clockwise-rotated outward unit normal `(t.2 / |t|₂, -t.1 / |t|₂)` of an oriented planar
edge vector `t : ℝ × ℝ` (`(0, 0)` when `t = 0`). -/
noncomputable def outwardUnitNormal (t : ℝ × ℝ) : ℝ × ℝ :=
  (t.2 / edgeEuclideanLength t, -t.1 / edgeEuclideanLength t)

theorem edgeEuclideanLength_def (t : ℝ × ℝ) :
    edgeEuclideanLength t = √(t.1 ^ 2 + t.2 ^ 2) :=
  rfl

theorem outwardUnitNormal_def (t : ℝ × ℝ) :
    outwardUnitNormal t = (t.2 / edgeEuclideanLength t, -t.1 / edgeEuclideanLength t) :=
  rfl

theorem edgeEuclideanLength_nonneg (t : ℝ × ℝ) : 0 ≤ edgeEuclideanLength t :=
  Real.sqrt_nonneg _

theorem edgeEuclideanLength_pos_of_ne_zero {t : ℝ × ℝ} (ht : t ≠ 0) :
    0 < edgeEuclideanLength t := by
  rw [edgeEuclideanLength_def, Real.sqrt_pos]
  by_contra hle
  have h1 : t.1 = 0 := by nlinarith [sq_nonneg t.1, sq_nonneg t.2]
  have h2 : t.2 = 0 := by nlinarith [sq_nonneg t.1, sq_nonneg t.2]
  exact ht (Prod.ext h1 h2)

/-- For any nonzero edge vector `t ≠ 0`, `outwardUnitNormal t` has unit Euclidean norm. -/
theorem outwardUnitNormal_unit_sq {t : ℝ × ℝ} (ht : t ≠ 0) :
    (outwardUnitNormal t).1 ^ 2 + (outwardUnitNormal t).2 ^ 2 = 1 := by
  have hpos := edgeEuclideanLength_pos_of_ne_zero ht
  have hsq : edgeEuclideanLength t ^ 2 = t.1 ^ 2 + t.2 ^ 2 := Real.sq_sqrt (by positivity)
  rw [outwardUnitNormal_def]; dsimp only
  rw [div_pow, div_pow, ← add_div, neg_sq, hsq]
  have hne : t.1 ^ 2 + t.2 ^ 2 ≠ 0 := by rw [← hsq]; exact pow_ne_zero 2 hpos.ne'
  rw [add_comm (t.2 ^ 2), div_self hne]

/-- `outwardUnitNormal t` is orthogonal to `t` for every `t : ℝ × ℝ`. -/
theorem outwardUnitNormal_orthog (t : ℝ × ℝ) :
    t.1 * (outwardUnitNormal t).1 + t.2 * (outwardUnitNormal t).2 = 0 := by
  rw [outwardUnitNormal_def]; dsimp only; ring

/-- Exact clockwise-tangent identity `(t.2, -t.1) = edgeEuclideanLength t • outwardUnitNormal t`
valid for every `t : ℝ × ℝ` (including `t = 0`). -/
theorem rotClockwise_eq_edgeEuclideanLength_smul_outwardUnitNormal (t : ℝ × ℝ) :
    (t.2, -t.1) = edgeEuclideanLength t • outwardUnitNormal t := by
  by_cases ht : t = 0
  · subst ht; simp [outwardUnitNormal_def, edgeEuclideanLength_def]
  · have hne := (edgeEuclideanLength_pos_of_ne_zero ht).ne'
    ext <;> simp [outwardUnitNormal_def, mul_div_cancel₀ _ hne]

private lemma affine_curve_flux_eq_arcLength {a b : ℝ} (hab : a ≠ b)
    {γ : ℝ → ℝ × ℝ} (V : ℝ × ℝ → ℝ × ℝ)
    (haff : ∀ s : ℝ, γ ((b - a) * s + a) = (1 - s) • γ a + s • γ b)
    (hd1 : ∀ u : ℝ, deriv (fun r ↦ (γ r).1) u = ((γ b).1 - (γ a).1) / (b - a))
    (hd2 : ∀ u : ℝ, deriv (fun r ↦ (γ r).2) u = ((γ b).2 - (γ a).2) / (b - a)) :
    (∫ u in a..b,
      ((V (γ u)).1 * deriv (fun r ↦ (γ r).2) u - (V (γ u)).2 * deriv (fun r ↦ (γ r).1) u)) =
      edgeEuclideanLength (γ b - γ a) *
        ∫ s in (0 : ℝ)..1,
          ((V ((1 - s) • γ a + s • γ b)).1 * (outwardUnitNormal (γ b - γ a)).1 +
            (V ((1 - s) • γ a + s • γ b)).2 * (outwardUnitNormal (γ b - γ a)).2) := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) hne a
    (f := fun u ↦ (V (γ u)).1 * deriv (fun r ↦ (γ r).2) u -
      (V (γ u)).2 * deriv (fun r ↦ (γ r).1) u)
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hcomp
  have hint_eq : (∫ u in a..b,
      ((V (γ u)).1 * deriv (fun r ↦ (γ r).2) u - (V (γ u)).2 * deriv (fun r ↦ (γ r).1) u)) =
      (b - a) * ∫ s in (0 : ℝ)..1,
        ((V (γ ((b - a) * s + a))).1 * deriv (fun r ↦ (γ r).2) ((b - a) * s + a) -
          (V (γ ((b - a) * s + a))).2 * deriv (fun r ↦ (γ r).1) ((b - a) * s + a)) := by
    have hmul := congrArg ((b - a) * ·) hcomp.symm
    rwa [← mul_assoc, mul_inv_cancel₀ hne, one_mul] at hmul
  rw [hint_eq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [hd2, hd1, haff s]
  set t := γ b - γ a
  have hrot := rotClockwise_eq_edgeEuclideanLength_smul_outwardUnitNormal t
  have hr1 : t.2 = edgeEuclideanLength t * (outwardUnitNormal t).1 := congrArg Prod.fst hrot
  have hr2 : -t.1 = edgeEuclideanLength t * (outwardUnitNormal t).2 := congrArg Prod.snd hrot
  have ht1 : (γ b).1 - (γ a).1 = t.1 := rfl
  have ht2 : (γ b).2 - (γ a).2 = t.2 := rfl
  rw [ht1, ht2]
  field_simp [hne]
  linarith [congrArg ((V ((1 - s) • γ a + s • γ b)).1 * ·) hr1,
    congrArg ((V ((1 - s) • γ a + s • γ b)).2 * ·) hr2]

/-- **Euclidean Arc-Length Outward-Normal Representation Along Deformed Bilinear Edges**: when
`xL < xR`, `yB < yT`, and `α, β` are planar bilinear functions, `quadBoundaryFlux` for
`Φ = bilinearDeformMap α β τ` equals the sum over the four counterclockwise straight edges of
`edgeEuclideanLength t_e` times the `[0, 1]` normal-component integral `V(γ_e(s)) · n_e`. -/
theorem quadBoundaryFlux_bilinearDeformMap_eq_sum_arcLength_normal
    {xL xR yB yT : ℝ} (hx : xL < xR) (hy : yB < yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    (τ : ℝ) (V : ℝ × ℝ → ℝ × ℝ) :
    quadBoundaryFlux xL xR yB yT (bilinearDeformMap α β τ) V =
      edgeEuclideanLength (bilinearDeformMap α β τ (xR, yB) - bilinearDeformMap α β τ (xL, yB)) *
        (∫ s in (0 : ℝ)..1,
          ((V ((1 - s) • bilinearDeformMap α β τ (xL, yB) +
              s • bilinearDeformMap α β τ (xR, yB))).1 *
            (outwardUnitNormal
              (bilinearDeformMap α β τ (xR, yB) - bilinearDeformMap α β τ (xL, yB))).1 +
            (V ((1 - s) • bilinearDeformMap α β τ (xL, yB) +
              s • bilinearDeformMap α β τ (xR, yB))).2 *
            (outwardUnitNormal
              (bilinearDeformMap α β τ (xR, yB) - bilinearDeformMap α β τ (xL, yB))).2)) +
      edgeEuclideanLength (bilinearDeformMap α β τ (xR, yT) - bilinearDeformMap α β τ (xR, yB)) *
        (∫ s in (0 : ℝ)..1,
          ((V ((1 - s) • bilinearDeformMap α β τ (xR, yB) +
              s • bilinearDeformMap α β τ (xR, yT))).1 *
            (outwardUnitNormal
              (bilinearDeformMap α β τ (xR, yT) - bilinearDeformMap α β τ (xR, yB))).1 +
            (V ((1 - s) • bilinearDeformMap α β τ (xR, yB) +
              s • bilinearDeformMap α β τ (xR, yT))).2 *
            (outwardUnitNormal
              (bilinearDeformMap α β τ (xR, yT) - bilinearDeformMap α β τ (xR, yB))).2)) +
      edgeEuclideanLength (bilinearDeformMap α β τ (xL, yT) - bilinearDeformMap α β τ (xR, yT)) *
        (∫ s in (0 : ℝ)..1,
          ((V ((1 - s) • bilinearDeformMap α β τ (xR, yT) +
              s • bilinearDeformMap α β τ (xL, yT))).1 *
            (outwardUnitNormal
              (bilinearDeformMap α β τ (xL, yT) - bilinearDeformMap α β τ (xR, yT))).1 +
            (V ((1 - s) • bilinearDeformMap α β τ (xR, yT) +
              s • bilinearDeformMap α β τ (xL, yT))).2 *
            (outwardUnitNormal
              (bilinearDeformMap α β τ (xL, yT) - bilinearDeformMap α β τ (xR, yT))).2)) +
      edgeEuclideanLength (bilinearDeformMap α β τ (xL, yB) - bilinearDeformMap α β τ (xL, yT)) *
        (∫ s in (0 : ℝ)..1,
          ((V ((1 - s) • bilinearDeformMap α β τ (xL, yT) +
              s • bilinearDeformMap α β τ (xL, yB))).1 *
            (outwardUnitNormal
              (bilinearDeformMap α β τ (xL, yB) - bilinearDeformMap α β τ (xL, yT))).1 +
            (V ((1 - s) • bilinearDeformMap α β τ (xL, yT) +
              s • bilinearDeformMap α β τ (xL, yB))).2 *
            (outwardUnitNormal
              (bilinearDeformMap α β τ (xL, yB) - bilinearDeformMap α β τ (xL, yT))).2)) := by
  set Φ := bilinearDeformMap α β τ
  have hΦ1 : IsBilinearFunction (fun p ↦ (Φ p).1) := hα.isBilinearFunction_deformFst τ
  have hΦ2 : IsBilinearFunction (fun p ↦ (Φ p).2) := hβ.isBilinearFunction_deformSnd τ
  have hB : bottomEdgeFlux xL xR yB Φ V = _ :=
    affine_curve_flux_eq_arcLength hx.ne (γ := fun u ↦ Φ (u, yB)) V
      (fun s ↦ by
        rw [show (xR - xL) * s + xL = (1 - s) * xL + s * xR by ring]
        exact hα.bilinearDeformMap_horizontal_affine hβ τ xL xR yB s)
      (fun u ↦ hΦ1.deriv_horizontal_eq_slope hx.ne u yB)
      (fun u ↦ hΦ2.deriv_horizontal_eq_slope hx.ne u yB)
  have hR : rightEdgeFlux xR yB yT Φ V = _ :=
    affine_curve_flux_eq_arcLength hy.ne (γ := fun u ↦ Φ (xR, u)) V
      (fun s ↦ by
        rw [show (yT - yB) * s + yB = (1 - s) * yB + s * yT by ring]
        exact hα.bilinearDeformMap_vertical_affine hβ τ xR yB yT s)
      (fun u ↦ hΦ1.deriv_vertical_eq_slope hy.ne xR u)
      (fun u ↦ hΦ2.deriv_vertical_eq_slope hy.ne xR u)
  have hT : topEdgeFlux xL xR yT Φ V =
      edgeEuclideanLength (Φ (xL, yT) - Φ (xR, yT)) *
        ∫ s in (0 : ℝ)..1,
          ((V ((1 - s) • Φ (xR, yT) + s • Φ (xL, yT))).1 *
              (outwardUnitNormal (Φ (xL, yT) - Φ (xR, yT))).1 +
            (V ((1 - s) • Φ (xR, yT) + s • Φ (xL, yT))).2 *
              (outwardUnitNormal (Φ (xL, yT) - Φ (xR, yT))).2) := by
    rw [topEdgeFlux_def, intervalIntegral.integral_symm xR xL, neg_neg]
    exact affine_curve_flux_eq_arcLength hx.ne' (γ := fun u ↦ Φ (u, yT)) V
      (fun s ↦ by
        rw [show (xL - xR) * s + xR = (1 - s) * xR + s * xL by ring]
        exact hα.bilinearDeformMap_horizontal_affine hβ τ xR xL yT s)
      (fun u ↦ hΦ1.deriv_horizontal_eq_slope hx.ne' u yT)
      (fun u ↦ hΦ2.deriv_horizontal_eq_slope hx.ne' u yT)
  have hL : leftEdgeFlux xL yB yT Φ V =
      edgeEuclideanLength (Φ (xL, yB) - Φ (xL, yT)) *
        ∫ s in (0 : ℝ)..1,
          ((V ((1 - s) • Φ (xL, yT) + s • Φ (xL, yB))).1 *
              (outwardUnitNormal (Φ (xL, yB) - Φ (xL, yT))).1 +
            (V ((1 - s) • Φ (xL, yT) + s • Φ (xL, yB))).2 *
              (outwardUnitNormal (Φ (xL, yB) - Φ (xL, yT))).2) := by
    rw [leftEdgeFlux_def, intervalIntegral.integral_symm yT yB, neg_neg]
    exact affine_curve_flux_eq_arcLength hy.ne' (γ := fun u ↦ Φ (xL, u)) V
      (fun s ↦ by
        rw [show (yB - yT) * s + yT = (1 - s) * yT + s * yB by ring]
        exact hα.bilinearDeformMap_vertical_affine hβ τ xL yT yB s)
      (fun u ↦ hΦ1.deriv_vertical_eq_slope hy.ne' xL u)
      (fun u ↦ hΦ2.deriv_vertical_eq_slope hy.ne' xL u)
  rw [quadBoundaryFlux_def, hB, hR, hT, hL]

@[simp, grind =]
theorem quadBoundaryFlux_zero (xL xR yB yT : ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) :
    quadBoundaryFlux xL xR yB yT Φ 0 = 0 := by
  simp [quadBoundaryFlux_eq_sum_integrals]

/-- Scalar homogeneity of `quadBoundaryFlux` in `V`. -/
theorem quadBoundaryFlux_smul (xL xR yB yT c : ℝ) (Φ V : ℝ × ℝ → ℝ × ℝ) :
    quadBoundaryFlux xL xR yB yT Φ (fun q ↦ c • V q) =
      c * quadBoundaryFlux xL xR yB yT Φ V := by
  simp only [quadBoundaryFlux_eq_sum_integrals, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    show ∀ a b d e : ℝ, c * a * b - c * d * e = c * (a * b - d * e) from fun _ _ _ _ ↦ by ring,
    intervalIntegral.integral_const_mul]
  ring

theorem quadBoundaryFlux_neg (xL xR yB yT : ℝ) (Φ V : ℝ × ℝ → ℝ × ℝ) :
    quadBoundaryFlux xL xR yB yT Φ (fun q ↦ -V q) =
      -quadBoundaryFlux xL xR yB yT Φ V := by
  simpa using quadBoundaryFlux_smul xL xR yB yT (-1) Φ V

private lemma intervalIntegrable_edge_horiz (a b y : ℝ)
    {Φ V : ℝ × ℝ → ℝ × ℝ} (hΦ : ContDiff ℝ 1 Φ) (hV : Continuous V) :
    IntervalIntegrable
      (fun ξ ↦ (V (Φ (ξ, y))).1 * deriv (fun s ↦ (Φ (s, y)).2) ξ -
        (V (Φ (ξ, y))).2 * deriv (fun s ↦ (Φ (s, y)).1) ξ)
      volume a b := by
  have h1 : ContDiff ℝ (0 + 1) (fun s : ℝ ↦ (Φ (s, y)).1) :=
    contDiff_fst.comp (hΦ.comp (by fun_prop))
  have h2 : ContDiff ℝ (0 + 1) (fun s : ℝ ↦ (Φ (s, y)).2) :=
    contDiff_snd.comp (hΦ.comp (by fun_prop))
  have hVΦ : Continuous (fun ξ : ℝ ↦ V (Φ (ξ, y))) :=
    hV.comp (hΦ.continuous.comp (by fun_prop))
  exact (((continuous_fst.comp hVΦ).mul h2.deriv'.continuous).sub
    ((continuous_snd.comp hVΦ).mul h1.deriv'.continuous)).intervalIntegrable a b

private lemma intervalIntegrable_edge_vert (x a b : ℝ)
    {Φ V : ℝ × ℝ → ℝ × ℝ} (hΦ : ContDiff ℝ 1 Φ) (hV : Continuous V) :
    IntervalIntegrable
      (fun η ↦ (V (Φ (x, η))).1 * deriv (fun s ↦ (Φ (x, s)).2) η -
        (V (Φ (x, η))).2 * deriv (fun s ↦ (Φ (x, s)).1) η)
      volume a b := by
  have h1 : ContDiff ℝ (0 + 1) (fun s : ℝ ↦ (Φ (x, s)).1) :=
    contDiff_fst.comp (hΦ.comp (by fun_prop))
  have h2 : ContDiff ℝ (0 + 1) (fun s : ℝ ↦ (Φ (x, s)).2) :=
    contDiff_snd.comp (hΦ.comp (by fun_prop))
  have hVΦ : Continuous (fun η : ℝ ↦ V (Φ (x, η))) :=
    hV.comp (hΦ.continuous.comp (by fun_prop))
  exact (((continuous_fst.comp hVΦ).mul h2.deriv'.continuous).sub
    ((continuous_snd.comp hVΦ).mul h1.deriv'.continuous)).intervalIntegrable a b

/-- Additivity of `quadBoundaryFlux` in `V` when `Φ` is `C^1` and `V₁, V₂` are continuous. -/
theorem quadBoundaryFlux_add (xL xR yB yT : ℝ) {Φ V₁ V₂ : ℝ × ℝ → ℝ × ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hV₁ : Continuous V₁) (hV₂ : Continuous V₂) :
    quadBoundaryFlux xL xR yB yT Φ (fun q ↦ V₁ q + V₂ q) =
      quadBoundaryFlux xL xR yB yT Φ V₁ + quadBoundaryFlux xL xR yB yT Φ V₂ := by
  simp only [quadBoundaryFlux_eq_sum_integrals, Prod.fst_add, Prod.snd_add,
    show ∀ a₁ a₂ b c₁ c₂ d : ℝ, (a₁ + a₂) * b - (c₁ + c₂) * d =
      (a₁ * b - c₁ * d) + (a₂ * b - c₂ * d) from fun _ _ _ _ _ _ ↦ by ring]
  rw [intervalIntegral.integral_add (intervalIntegrable_edge_horiz xL xR yB hΦ hV₁)
      (intervalIntegrable_edge_horiz xL xR yB hΦ hV₂),
    intervalIntegral.integral_add (intervalIntegrable_edge_vert xR yB yT hΦ hV₁)
      (intervalIntegrable_edge_vert xR yB yT hΦ hV₂),
    intervalIntegral.integral_add (intervalIntegrable_edge_horiz xL xR yT hΦ hV₁)
      (intervalIntegrable_edge_horiz xL xR yT hΦ hV₂),
    intervalIntegral.integral_add (intervalIntegrable_edge_vert xL yB yT hΦ hV₁)
      (intervalIntegrable_edge_vert xL yB yT hΦ hV₂)]
  ring

/-- Subtractivity of `quadBoundaryFlux` in `V` when `Φ` is `C^1` and `V₁, V₂` are continuous. -/
theorem quadBoundaryFlux_sub (xL xR yB yT : ℝ) {Φ V₁ V₂ : ℝ × ℝ → ℝ × ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (hV₁ : Continuous V₁) (hV₂ : Continuous V₂) :
    quadBoundaryFlux xL xR yB yT Φ (fun q ↦ V₁ q - V₂ q) =
      quadBoundaryFlux xL xR yB yT Φ V₁ - quadBoundaryFlux xL xR yB yT Φ V₂ := by
  have heq : (fun q ↦ V₁ q - V₂ q) = (fun q ↦ V₁ q + (-V₂) q) := funext fun _ ↦ sub_eq_add_neg _ _
  rw [heq, quadBoundaryFlux_add xL xR yB yT hΦ hV₁ hV₂.neg,
    show (-V₂ : ℝ × ℝ → ℝ × ℝ) = fun q ↦ -V₂ q from rfl, quadBoundaryFlux_neg]
  ring

/-- **Shared Vertical Interface Flux Cancellation**: when two horizontally adjacent cell maps
`ΦL` and `ΦR` agree along `x = xM` (`∀ η, ΦL (xM, η) = ΦR (xM, η)`), the right-edge flux of `ΦL`
and the left-edge flux of `ΦR` cancel identically for every vector field `V`. -/
theorem rightEdgeFlux_add_leftEdgeFlux_eq_zero (xM yB yT : ℝ)
    {ΦL ΦR : ℝ × ℝ → ℝ × ℝ} (hmatch : ∀ η : ℝ, ΦL (xM, η) = ΦR (xM, η))
    (V : ℝ × ℝ → ℝ × ℝ) :
    rightEdgeFlux xM yB yT ΦL V + leftEdgeFlux xM yB yT ΦR V = 0 := by
  have hfun : (fun s ↦ ΦL (xM, s)) = (fun s ↦ ΦR (xM, s)) := funext hmatch
  simp only [rightEdgeFlux_def, leftEdgeFlux_def]
  rw [show (fun s ↦ (ΦL (xM, s)).1) = fun s ↦ (ΦR (xM, s)).1 from congrArg (Prod.fst ∘ ·) hfun,
    show (fun s ↦ (ΦL (xM, s)).2) = fun s ↦ (ΦR (xM, s)).2 from congrArg (Prod.snd ∘ ·) hfun]
  simp only [hmatch]; ring

/-- **Shared Horizontal Interface Flux Cancellation**: when two vertically adjacent cell maps
`ΦB` and `ΦT` agree along `y = yM` (`∀ ξ, ΦB (ξ, yM) = ΦT (ξ, yM)`), the top-edge flux of `ΦB`
and the bottom-edge flux of `ΦT` cancel identically for every vector field `V`. -/
theorem topEdgeFlux_add_bottomEdgeFlux_eq_zero (xL xR yM : ℝ)
    {ΦB ΦT : ℝ × ℝ → ℝ × ℝ} (hmatch : ∀ ξ : ℝ, ΦB (ξ, yM) = ΦT (ξ, yM))
    (V : ℝ × ℝ → ℝ × ℝ) :
    topEdgeFlux xL xR yM ΦB V + bottomEdgeFlux xL xR yM ΦT V = 0 := by
  have hfun : (fun s ↦ ΦB (s, yM)) = (fun s ↦ ΦT (s, yM)) := funext hmatch
  simp only [topEdgeFlux_def, bottomEdgeFlux_def]
  rw [show (fun s ↦ (ΦB (s, yM)).1) = fun s ↦ (ΦT (s, yM)).1 from congrArg (Prod.fst ∘ ·) hfun,
    show (fun s ↦ (ΦB (s, yM)).2) = fun s ↦ (ΦT (s, yM)).2 from congrArg (Prod.snd ∘ ·) hfun]
  simp only [hmatch]; ring

/-- Horizontal cell-subdivision additivity of `quadBoundaryFlux` (`C^1` map `Φ`, continuous `V`). -/
theorem quadBoundaryFlux_add_horizontal_adj (xL xM xR yB yT : ℝ)
    {Φ V : ℝ × ℝ → ℝ × ℝ} (hΦ : ContDiff ℝ 1 Φ) (hV : Continuous V) :
    quadBoundaryFlux xL xM yB yT Φ V + quadBoundaryFlux xM xR yB yT Φ V =
      quadBoundaryFlux xL xR yB yT Φ V := by
  simp only [quadBoundaryFlux_eq_sum_integrals]
  have hB := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_edge_horiz xL xM yB hΦ hV)
    (intervalIntegrable_edge_horiz xM xR yB hΦ hV)
  have hT := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_edge_horiz xL xM yT hΦ hV)
    (intervalIntegrable_edge_horiz xM xR yT hΦ hV)
  linarith

/-- Vertical cell-subdivision additivity of `quadBoundaryFlux` (`C^1` map `Φ`, continuous `V`). -/
theorem quadBoundaryFlux_add_vertical_adj (xL xR yB yM yT : ℝ)
    {Φ V : ℝ × ℝ → ℝ × ℝ} (hΦ : ContDiff ℝ 1 Φ) (hV : Continuous V) :
    quadBoundaryFlux xL xR yB yM Φ V + quadBoundaryFlux xL xR yM yT Φ V =
      quadBoundaryFlux xL xR yB yT Φ V := by
  simp only [quadBoundaryFlux_eq_sum_integrals]
  have hR := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_edge_vert xR yB yM hΦ hV)
    (intervalIntegrable_edge_vert xR yM yT hΦ hV)
  have hL := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_edge_vert xL yB yM hΦ hV)
    (intervalIntegrable_edge_vert xL yM yT hΦ hV)
  linarith

end BoundaryFlux

/-! ### 2. 2D Piola Divergence Identity and Deformed Quadrilateral Gauss–Green Theorem -/

section PiolaGaussGreen

private lemma partial_x_eq_fderiv {γ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hγ : DifferentiableAt ℝ γ p) :
    deriv (fun x ↦ γ (x, p.2)) p.1 = (fderiv ℝ γ p) (1, 0) := by
  have hin : HasDerivAt (fun x : ℝ ↦ (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hγ.hasFDerivAt.comp_hasDerivAt p.1 hin).deriv

private lemma partial_y_eq_fderiv {γ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hγ : DifferentiableAt ℝ γ p) :
    deriv (fun y ↦ γ (p.1, y)) p.2 = (fderiv ℝ γ p) (0, 1) := by
  have hin : HasDerivAt (fun y : ℝ ↦ (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
  exact (hγ.hasFDerivAt.comp_hasDerivAt p.2 hin).deriv

private lemma fderiv_planar_apply {γ : ℝ × ℝ → ℝ} (hγ : ContDiff ℝ 1 γ) (q w : ℝ × ℝ) :
    (fderiv ℝ γ q) w =
      deriv (fun x ↦ γ (x, q.2)) q.1 * w.1 + deriv (fun y ↦ γ (q.1, y)) q.2 * w.2 := by
  have hd := hγ.differentiable one_ne_zero q
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, ← partial_x_eq_fderiv hd, ← partial_y_eq_fderiv hd]
  simp [mul_comm]

private lemma hasDerivAt_c1_slice_x {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ : ContDiff ℝ 1 Ψ) (p : ℝ × ℝ) :
    HasDerivAt (fun s ↦ Ψ (s, p.2))
      (deriv (fun s ↦ (Ψ (s, p.2)).1) p.1, deriv (fun s ↦ (Ψ (s, p.2)).2) p.1) p.1 := by
  have hc : ContDiff ℝ 1 (fun s : ℝ ↦ Ψ (s, p.2)) := hΨ.comp (by fun_prop)
  exact (((contDiff_fst.comp hc).differentiable one_ne_zero p.1).hasDerivAt).prodMk
    (((contDiff_snd.comp hc).differentiable one_ne_zero p.1).hasDerivAt)

private lemma hasDerivAt_c1_slice_y {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ : ContDiff ℝ 1 Ψ) (p : ℝ × ℝ) :
    HasDerivAt (fun s ↦ Ψ (p.1, s))
      (deriv (fun s ↦ (Ψ (p.1, s)).1) p.2, deriv (fun s ↦ (Ψ (p.1, s)).2) p.2) p.2 := by
  have hc : ContDiff ℝ 1 (fun s : ℝ ↦ Ψ (p.1, s)) := hΨ.comp (by fun_prop)
  exact (((contDiff_fst.comp hc).differentiable one_ne_zero p.2).hasDerivAt).prodMk
    (((contDiff_snd.comp hc).differentiable one_ne_zero p.2).hasDerivAt)

/-- Master parameter-space Piola divergence theorem on `rectSet xL xR yB yT`: for any bilinear
deformation `Ψ = bilinearDeformMap α β τ` and any `ContDiff ℝ 1` parameter-space vector field
`A = (A₁, A₂) : ℝ × ℝ → ℝ × ℝ`, the integral of
`(∂_η Ψ₂)(∂_ξ A₁) - (∂_η Ψ₁)(∂_ξ A₂) - (∂_ξ Ψ₂)(∂_η A₁) + (∂_ξ Ψ₁)(∂_η A₂)` over `rectSet`
equals the four oriented edge integrals of `A` weighted by `∂ Ψ`. -/
private lemma integral_piola_param_div_eq_edge_flux {xL xR yB yT : ℝ}
    (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    (τ : ℝ) {A : ℝ × ℝ → ℝ × ℝ} (hA : ContDiff ℝ 1 A) :
    (∫ p in rectSet xL xR yB yT,
      (deriv (fun s ↦ (bilinearDeformMap α β τ (p.1, s)).2) p.2 *
          deriv (fun s ↦ (A (s, p.2)).1) p.1 -
        deriv (fun s ↦ (bilinearDeformMap α β τ (p.1, s)).1) p.2 *
          deriv (fun s ↦ (A (s, p.2)).2) p.1 -
        deriv (fun s ↦ (bilinearDeformMap α β τ (s, p.2)).2) p.1 *
          deriv (fun s ↦ (A (p.1, s)).1) p.2 +
        deriv (fun s ↦ (bilinearDeformMap α β τ (s, p.2)).1) p.1 *
          deriv (fun s ↦ (A (p.1, s)).2) p.2)) =
      (∫ ξ in xL..xR,
        ((A (ξ, yB)).1 * deriv (fun s ↦ (bilinearDeformMap α β τ (s, yB)).2) ξ -
          (A (ξ, yB)).2 * deriv (fun s ↦ (bilinearDeformMap α β τ (s, yB)).1) ξ)) +
      (∫ η in yB..yT,
        ((A (xR, η)).1 * deriv (fun s ↦ (bilinearDeformMap α β τ (xR, s)).2) η -
          (A (xR, η)).2 * deriv (fun s ↦ (bilinearDeformMap α β τ (xR, s)).1) η)) -
      (∫ ξ in xL..xR,
        ((A (ξ, yT)).1 * deriv (fun s ↦ (bilinearDeformMap α β τ (s, yT)).2) ξ -
          (A (ξ, yT)).2 * deriv (fun s ↦ (bilinearDeformMap α β τ (s, yT)).1) ξ)) -
      (∫ η in yB..yT,
        ((A (xL, η)).1 * deriv (fun s ↦ (bilinearDeformMap α β τ (xL, s)).2) η -
          (A (xL, η)).2 * deriv (fun s ↦ (bilinearDeformMap α β τ (xL, s)).1) η)) := by
  set Ψ := bilinearDeformMap α β τ
  obtain ⟨_, a₁, a₂, a₃, _, hΨ1_ξ, hΨ1_η⟩ :=
    (hα.isBilinearFunction_deformFst τ).exists_coeffs_and_derivs
  obtain ⟨_, b₁, b₂, b₃, _, hΨ2_ξ, hΨ2_η⟩ :=
    (hβ.isBilinearFunction_deformSnd τ).exists_coeffs_and_derivs
  have hA1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (A p).1) := contDiff_fst.comp hA
  have hA2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (A p).2) := contDiff_snd.comp hA
  set W₁ : ℝ × ℝ → ℝ := fun p ↦ (b₂ + b₃ * p.1) * (A p).1 - (a₂ + a₃ * p.1) * (A p).2
  set W₂ : ℝ × ℝ → ℝ := fun p ↦ -(b₁ + b₃ * p.2) * (A p).1 + (a₁ + a₃ * p.2) * (A p).2
  have hW₁_c1 : ContDiff ℝ 1 W₁ :=
    ((contDiff_const.add (contDiff_const.mul contDiff_fst)).mul hA1).sub
      ((contDiff_const.add (contDiff_const.mul contDiff_fst)).mul hA2)
  have hW₂_c1 : ContDiff ℝ 1 W₂ :=
    (((contDiff_const.add (contDiff_const.mul contDiff_snd)).neg).mul hA1).add
      ((contDiff_const.add (contDiff_const.mul contDiff_snd)).mul hA2)
  have hdiv_pt : ∀ p : ℝ × ℝ,
      (fderiv ℝ W₁ p) (1, 0) + (fderiv ℝ W₂ p) (0, 1) =
        deriv (fun s ↦ (Ψ (p.1, s)).2) p.2 * deriv (fun s ↦ (A (s, p.2)).1) p.1 -
          deriv (fun s ↦ (Ψ (p.1, s)).1) p.2 * deriv (fun s ↦ (A (s, p.2)).2) p.1 -
          deriv (fun s ↦ (Ψ (s, p.2)).2) p.1 * deriv (fun s ↦ (A (p.1, s)).1) p.2 +
          deriv (fun s ↦ (Ψ (s, p.2)).1) p.1 * deriv (fun s ↦ (A (p.1, s)).2) p.2 := fun p ↦ by
    rw [← partial_x_eq_fderiv (hW₁_c1.differentiable one_ne_zero p),
      ← partial_y_eq_fderiv (hW₂_c1.differentiable one_ne_zero p),
      hΨ1_ξ p, hΨ1_η p, hΨ2_ξ p, hΨ2_η p]
    have hdA1x : HasDerivAt (fun s ↦ (A (s, p.2)).1) (deriv (fun s ↦ (A (s, p.2)).1) p.1) p.1 :=
      ((hA1.comp (by fun_prop : ContDiff ℝ 1 (fun s : ℝ ↦ (s, p.2)))).differentiable
        one_ne_zero p.1).hasDerivAt
    have hdA2x : HasDerivAt (fun s ↦ (A (s, p.2)).2) (deriv (fun s ↦ (A (s, p.2)).2) p.1) p.1 :=
      ((hA2.comp (by fun_prop : ContDiff ℝ 1 (fun s : ℝ ↦ (s, p.2)))).differentiable
        one_ne_zero p.1).hasDerivAt
    have hdA1y : HasDerivAt (fun s ↦ (A (p.1, s)).1) (deriv (fun s ↦ (A (p.1, s)).1) p.2) p.2 :=
      ((hA1.comp (by fun_prop : ContDiff ℝ 1 (fun s : ℝ ↦ (p.1, s)))).differentiable
        one_ne_zero p.2).hasDerivAt
    have hdA2y : HasDerivAt (fun s ↦ (A (p.1, s)).2) (deriv (fun s ↦ (A (p.1, s)).2) p.2) p.2 :=
      ((hA2.comp (by fun_prop : ContDiff ℝ 1 (fun s : ℝ ↦ (p.1, s)))).differentiable
        one_ne_zero p.2).hasDerivAt
    have hl1 : HasDerivAt (fun s : ℝ ↦ b₂ + b₃ * s) b₃ p.1 :=
      ((hasDerivAt_const p.1 b₂).add ((hasDerivAt_id' p.1).const_mul b₃)).congr_deriv (by ring)
    have hl2 : HasDerivAt (fun s : ℝ ↦ a₂ + a₃ * s) a₃ p.1 :=
      ((hasDerivAt_const p.1 a₂).add ((hasDerivAt_id' p.1).const_mul a₃)).congr_deriv (by ring)
    have hm1 : HasDerivAt (fun s : ℝ ↦ -(b₁ + b₃ * s)) (-b₃) p.2 :=
      (((hasDerivAt_const p.2 b₁).add ((hasDerivAt_id' p.2).const_mul b₃)).neg).congr_deriv
        (by ring)
    have hm2 : HasDerivAt (fun s : ℝ ↦ a₁ + a₃ * s) a₃ p.2 :=
      ((hasDerivAt_const p.2 a₁).add ((hasDerivAt_id' p.2).const_mul a₃)).congr_deriv (by ring)
    have hdW1 : HasDerivAt (fun s ↦ W₁ (s, p.2))
        ((b₃ * (A (p.1, p.2)).1 + (b₂ + b₃ * p.1) * deriv (fun s ↦ (A (s, p.2)).1) p.1) -
          (a₃ * (A (p.1, p.2)).2 + (a₂ + a₃ * p.1) * deriv (fun s ↦ (A (s, p.2)).2) p.1)) p.1 :=
      (hl1.mul hdA1x).sub (hl2.mul hdA2x)
    have hdW2 : HasDerivAt (fun s ↦ W₂ (p.1, s))
        ((-b₃ * (A (p.1, p.2)).1 + -(b₁ + b₃ * p.2) * deriv (fun s ↦ (A (p.1, s)).1) p.2) +
          (a₃ * (A (p.1, p.2)).2 + (a₁ + a₃ * p.2) * deriv (fun s ↦ (A (p.1, s)).2) p.2)) p.2 :=
      (hm1.mul hdA1y).add (hm2.mul hdA2y)
    rw [hdW1.deriv, hdW2.deriv]; ring
  have hcont_div : Continuous (fun p ↦ (fderiv ℝ W₁ p) (1, 0) + (fderiv ℝ W₂ p) (0, 1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
      (hW₁_c1.continuous_fderiv one_ne_zero)).add
      ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp
        (hW₂_c1.continuous_fderiv one_ne_zero))
  have hint : IntegrableOn (fun p ↦ (fderiv ℝ W₁ p) (1, 0) + (fderiv ℝ W₂ p) (0, 1))
      (Set.Icc (xL, yB) (xR, yT)) volume :=
    hcont_div.continuousOn.integrableOn_compact isCompact_Icc
  have hbox := MeasureTheory.integral_divergence_prod_Icc_of_hasFDerivAt_of_le
    W₁ W₂ (fderiv ℝ W₁) (fderiv ℝ W₂) (xL, yB) (xR, yT) ⟨hx, hy⟩
    hW₁_c1.continuous.continuousOn hW₂_c1.continuous.continuousOn
    (fun p _ ↦ (hW₁_c1.differentiable one_ne_zero p).hasFDerivAt)
    (fun p _ ↦ (hW₂_c1.differentiable one_ne_zero p).hasFDerivAt) hint
  rw [rectSet_eq_Icc,
    setIntegral_congr_fun measurableSet_Icc fun p _ ↦ (hdiv_pt p).symm, hbox]
  have hT_eq : (∫ ξ in xL..xR, W₂ (ξ, yT)) =
      -∫ ξ in xL..xR, ((A (ξ, yT)).1 * deriv (fun s ↦ (Ψ (s, yT)).2) ξ -
        (A (ξ, yT)).2 * deriv (fun s ↦ (Ψ (s, yT)).1) ξ) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by
      rw [hΨ2_ξ (ξ, yT), hΨ1_ξ (ξ, yT)]; simp only [W₂]; ring
  have hB_eq : -(∫ ξ in xL..xR, W₂ (ξ, yB)) =
      ∫ ξ in xL..xR, ((A (ξ, yB)).1 * deriv (fun s ↦ (Ψ (s, yB)).2) ξ -
        (A (ξ, yB)).2 * deriv (fun s ↦ (Ψ (s, yB)).1) ξ) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun ξ _ ↦ by
      rw [hΨ2_ξ (ξ, yB), hΨ1_ξ (ξ, yB)]; simp only [W₂]; ring
  have hR_eq : (∫ η in yB..yT, W₁ (xR, η)) =
      ∫ η in yB..yT, ((A (xR, η)).1 * deriv (fun s ↦ (Ψ (xR, s)).2) η -
        (A (xR, η)).2 * deriv (fun s ↦ (Ψ (xR, s)).1) η) :=
    intervalIntegral.integral_congr fun η _ ↦ by
      rw [hΨ2_η (xR, η), hΨ1_η (xR, η)]; simp only [W₁]; ring
  have hL_eq : (∫ η in yB..yT, W₁ (xL, η)) =
      ∫ η in yB..yT, ((A (xL, η)).1 * deriv (fun s ↦ (Ψ (xL, s)).2) η -
        (A (xL, η)).2 * deriv (fun s ↦ (Ψ (xL, s)).1) η) :=
    intervalIntegral.integral_congr fun η _ ↦ by
      rw [hΨ2_η (xL, η), hΨ1_η (xL, η)]; simp only [W₁]; ring
  linarith

/-- **Two-Dimensional Piola Divergence and Deformed Quadrilateral Gauss–Green Theorem**: for
`xL ≤ xR`, `yB ≤ yT`, planar bilinear displacements `α, β` such that `bilinearDeformMap α β τ` is
injective with nonnegative Jacobian determinant on `rectSet xL xR yB yT`, and any `ContDiff ℝ 1`
planar vector field `V : ℝ × ℝ → ℝ × ℝ`, the integral of `∂_x V₁ + ∂_y V₂` over the deformed
quadrilateral equals `quadBoundaryFlux xL xR yB yT (bilinearDeformMap α β τ) V`. -/
theorem integral_div_bilinearDeformMap_eq_quadBoundaryFlux
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    {τ : ℝ} (hinj : Set.InjOn (bilinearDeformMap α β τ) (rectSet xL xR yB yT))
    (hJ : ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β τ p)
    {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ 1 V) :
    (∫ q in (bilinearDeformMap α β τ) '' rectSet xL xR yB yT,
      (deriv (fun x ↦ (V (x, q.2)).1) q.1 + deriv (fun y ↦ (V (q.1, y)).2) q.2)) =
      quadBoundaryFlux xL xR yB yT (bilinearDeformMap α β τ) V := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  set Ψ := bilinearDeformMap α β τ
  set R := rectSet xL xR yB yT
  have hΨ_c1 : ContDiff ℝ 1 Ψ := hα.contDiff_bilinearDeformMap hβ τ
  have hfderiv : ∀ p ∈ R, HasFDerivWithinAt Ψ (bilinearDeformFDeriv α β τ p) R p := fun p _ ↦
    (hasFDerivAt_bilinearDeformMap hα.differentiableAt hβ.differentiableAt τ).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_rectSet xL xR yB yT) hfderiv hinj
    (fun q : ℝ × ℝ ↦ deriv (fun x ↦ (V (x, q.2)).1) q.1 + deriv (fun y ↦ (V (q.1, y)).2) q.2)]
  have hV1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (V q).1) := contDiff_fst.comp hV
  have hV2 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (V q).2) := contDiff_snd.comp hV
  have hchain : ∀ p : ℝ × ℝ,
      deriv (fun s ↦ (Ψ (p.1, s)).2) p.2 * deriv (fun s ↦ (V (Ψ (s, p.2))).1) p.1 -
        deriv (fun s ↦ (Ψ (p.1, s)).1) p.2 * deriv (fun s ↦ (V (Ψ (s, p.2))).2) p.1 -
        deriv (fun s ↦ (Ψ (s, p.2)).2) p.1 * deriv (fun s ↦ (V (Ψ (p.1, s))).1) p.2 +
        deriv (fun s ↦ (Ψ (s, p.2)).1) p.1 * deriv (fun s ↦ (V (Ψ (p.1, s))).2) p.2 =
      bilinearJacobianDet α β τ p *
        (deriv (fun x ↦ (V (x, (Ψ p).2)).1) (Ψ p).1 +
          deriv (fun y ↦ (V ((Ψ p).1, y)).2) (Ψ p).2) := fun p ↦ by
    have hdΨ_x := hasDerivAt_c1_slice_x hΨ_c1 p
    have hdΨ_y := hasDerivAt_c1_slice_y hΨ_c1 p
    have hd1x : deriv (fun s ↦ (V (Ψ (s, p.2))).1) p.1 =
        deriv (fun x ↦ (V (x, (Ψ p).2)).1) (Ψ p).1 * deriv (fun s ↦ (Ψ (s, p.2)).1) p.1 +
          deriv (fun y ↦ (V ((Ψ p).1, y)).1) (Ψ p).2 * deriv (fun s ↦ (Ψ (s, p.2)).2) p.1 := by
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ Ψ (s, p.2)) p.1
        ((hV1.differentiable one_ne_zero (Ψ p)).hasFDerivAt)
        (by simpa only [Prod.mk.eta] using hdΨ_x)
      have hd : deriv (fun s ↦ (V (Ψ (s, p.2))).1) p.1 = _ := hc.deriv
      rw [hd, fderiv_planar_apply hV1]
    have hd2x : deriv (fun s ↦ (V (Ψ (s, p.2))).2) p.1 =
        deriv (fun x ↦ (V (x, (Ψ p).2)).2) (Ψ p).1 * deriv (fun s ↦ (Ψ (s, p.2)).1) p.1 +
          deriv (fun y ↦ (V ((Ψ p).1, y)).2) (Ψ p).2 * deriv (fun s ↦ (Ψ (s, p.2)).2) p.1 := by
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ Ψ (s, p.2)) p.1
        ((hV2.differentiable one_ne_zero (Ψ p)).hasFDerivAt)
        (by simpa only [Prod.mk.eta] using hdΨ_x)
      have hd : deriv (fun s ↦ (V (Ψ (s, p.2))).2) p.1 = _ := hc.deriv
      rw [hd, fderiv_planar_apply hV2]
    have hd1y : deriv (fun s ↦ (V (Ψ (p.1, s))).1) p.2 =
        deriv (fun x ↦ (V (x, (Ψ p).2)).1) (Ψ p).1 * deriv (fun s ↦ (Ψ (p.1, s)).1) p.2 +
          deriv (fun y ↦ (V ((Ψ p).1, y)).1) (Ψ p).2 * deriv (fun s ↦ (Ψ (p.1, s)).2) p.2 := by
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ Ψ (p.1, s)) p.2
        ((hV1.differentiable one_ne_zero (Ψ p)).hasFDerivAt)
        (by simpa only [Prod.mk.eta] using hdΨ_y)
      have hd : deriv (fun s ↦ (V (Ψ (p.1, s))).1) p.2 = _ := hc.deriv
      rw [hd, fderiv_planar_apply hV1]
    have hd2y : deriv (fun s ↦ (V (Ψ (p.1, s))).2) p.2 =
        deriv (fun x ↦ (V (x, (Ψ p).2)).2) (Ψ p).1 * deriv (fun s ↦ (Ψ (p.1, s)).1) p.2 +
          deriv (fun y ↦ (V ((Ψ p).1, y)).2) (Ψ p).2 * deriv (fun s ↦ (Ψ (p.1, s)).2) p.2 := by
      have hc := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ Ψ (p.1, s)) p.2
        ((hV2.differentiable one_ne_zero (Ψ p)).hasFDerivAt)
        (by simpa only [Prod.mk.eta] using hdΨ_y)
      have hd : deriv (fun s ↦ (V (Ψ (p.1, s))).2) p.2 = _ := hc.deriv
      rw [hd, fderiv_planar_apply hV2]
    rw [hd1x, hd2x, hd1y, hd2y, hα.deriv_deform_fst_x β τ p, hα.deriv_deform_fst_y β τ p,
      hβ.deriv_deform_snd_x α τ p, hβ.deriv_deform_snd_y α τ p, bilinearJacobianDet_def]; ring
  have hpi := integral_piola_param_div_eq_edge_flux hx hy hα hβ τ (hV.comp hΨ_c1)
  dsimp only [Function.comp_apply] at hpi
  rw [← quadBoundaryFlux_eq_sum_integrals] at hpi
  rw [← hpi]
  refine setIntegral_congr_fun (measurableSet_rectSet xL xR yB yT) fun p hp ↦ ?_
  rw [det_bilinearDeformFDeriv, abs_of_nonneg (hJ p hp), smul_eq_mul, ← hchain p]

end PiolaGaussGreen

/-! ### 3. 2D Reynolds Transport on Moving Bilinear Quadrilaterals and PDE Identities -/

section ReynoldsTransport

private lemma integral_image_bilinearDeformMap_eq {xL xR yB yT : ℝ}
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β) {τ : ℝ}
    (hinj : Set.InjOn (bilinearDeformMap α β τ) (rectSet xL xR yB yT))
    (hJ : ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β τ p)
    (g : ℝ × ℝ → ℝ) :
    (∫ q in bilinearDeformMap α β τ '' rectSet xL xR yB yT, g q) =
      ∫ p in rectSet xL xR yB yT,
        bilinearJacobianDet α β τ p * g (bilinearDeformMap α β τ p) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hfderiv : ∀ p ∈ rectSet xL xR yB yT,
      HasFDerivWithinAt (bilinearDeformMap α β τ) (bilinearDeformFDeriv α β τ p)
        (rectSet xL xR yB yT) p := fun p _ ↦
    (hasFDerivAt_bilinearDeformMap hα.differentiableAt hβ.differentiableAt τ).hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_rectSet xL xR yB yT) hfderiv hinj g]
  exact setIntegral_congr_fun (measurableSet_rectSet xL xR yB yT) fun p hp ↦ by
    simp [det_bilinearDeformFDeriv, abs_of_nonneg (hJ p hp)]

private lemma continuous_deriv_time_of_contDiff {u : (ℝ × ℝ) → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (t₀ : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ deriv (u q) t₀) := by
  have heq : (fun q : ℝ × ℝ ↦ deriv (u q) t₀) =
      fun q ↦ (fderiv ℝ (Function.uncurry u) (q, t₀)) ((0, 0), 1) := by
    ext q
    have hp : HasDerivAt (fun s : ℝ ↦ (q, s)) ((0, 0), (1 : ℝ)) t₀ :=
      (hasDerivAt_const t₀ q).prodMk (hasDerivAt_id' t₀)
    exact (((hu.differentiable one_ne_zero (q, t₀)).hasFDerivAt).comp_hasDerivAt t₀ hp).deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0, 0), 1)).continuous.comp
    ((hu.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const))

/-- Core pulled-back time derivative identity on `rectSet xL xR yB yT` for the `C^1` space-time
integrand `J(t - t₁, p) * u(Φ(t)(p), t)`. -/
private lemma hasDerivAt_pulledBack_bilinear_integral
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    (t₁ t₀ : ℝ) (hinj₀ : Set.InjOn (bilinearDeformMap α β (t₀ - t₁)) (rectSet xL xR yB yT))
    (hJ₀ : ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β (t₀ - t₁) p)
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    {w : (ℝ × ℝ) → ℝ → ℝ × ℝ}
    (hw : ∀ p ∈ rectSet xL xR yB yT,
      w (bilinearDeformMap α β (t₀ - t₁) p) t₀ = (α p, β p)) :
    HasDerivAt
      (fun t ↦ ∫ p in rectSet xL xR yB yT,
        bilinearJacobianDet α β (t - t₁) p * u (bilinearDeformMap α β (t - t₁) p) t)
      ((∫ q in bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT, deriv (u q) t₀) +
        quadBoundaryFlux xL xR yB yT (bilinearDeformMap α β (t₀ - t₁))
          (fun q ↦ ((w q t₀).1 * u q t₀, (w q t₀).2 * u q t₀)))
      t₀ := by
  set Φ : ℝ → ℝ × ℝ → ℝ × ℝ := fun t ↦ bilinearDeformMap α β (t - t₁)
  set R := rectSet xL xR yB yT
  set τ₀ := t₀ - t₁
  set Ψ := Φ t₀
  set F : ℝ → (ℝ × ℝ) → ℝ := fun t p ↦ bilinearJacobianDet α β (t - t₁) p * u (Φ t p) t
  set Jdot : ℝ → (ℝ × ℝ) → ℝ := fun t p ↦
    deriv (fun x ↦ α (x, p.2)) p.1 * (1 + (t - t₁) * deriv (fun y ↦ β (p.1, y)) p.2) +
      (1 + (t - t₁) * deriv (fun x ↦ α (x, p.2)) p.1) * deriv (fun y ↦ β (p.1, y)) p.2 -
      2 * (t - t₁) * deriv (fun y ↦ α (p.1, y)) p.2 * deriv (fun x ↦ β (x, p.2)) p.1
  set Udot : ℝ → (ℝ × ℝ) → ℝ := fun t p ↦
    (fderiv ℝ (Function.uncurry u) (Φ t p, t)) ((α p, β p), 1)
  set F' : ℝ → (ℝ × ℝ) → ℝ := fun t p ↦
    Jdot t p * u (Φ t p) t + bilinearJacobianDet α β (t - t₁) p * Udot t p
  have hJ_deriv : ∀ t p, HasDerivAt (fun s ↦ bilinearJacobianDet α β (s - t₁) p) (Jdot t p) t :=
    fun t p ↦ by
      set ax := deriv (fun x ↦ α (x, p.2)) p.1
      set ay := deriv (fun y ↦ α (p.1, y)) p.2
      set bx := deriv (fun x ↦ β (x, p.2)) p.1
      set by_ := deriv (fun y ↦ β (p.1, y)) p.2
      have hsub : HasDerivAt (fun s : ℝ ↦ s - t₁) 1 t :=
        ((hasDerivAt_id' t).sub (hasDerivAt_const t t₁)).congr_deriv (by ring)
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 + (s - t₁) * ax) ax t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hsub.mul_const ax)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s : ℝ ↦ 1 + (s - t₁) * by_) by_ t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hsub.mul_const by_)).congr_deriv (by ring)
      have h3 : HasDerivAt (fun s : ℝ ↦ (s - t₁) ^ 2 * ay * bx)
          (2 * (t - t₁) * ay * bx) t :=
        (((hsub.pow 2).mul_const ay).mul_const bx).congr_deriv (by ring)
      have hcomb : HasDerivAt (fun s ↦ (1 + (s - t₁) * ax) * (1 + (s - t₁) * by_) -
          (s - t₁) ^ 2 * ay * bx) (Jdot t p) t :=
        ((h1.mul h2).sub h3).congr_deriv (by ring)
      simpa only [bilinearJacobianDet_def, ax, ay, bx, by_] using hcomb
  have hU_deriv : ∀ t p, HasDerivAt (fun s ↦ u (Φ s p) s) (Udot t p) t := fun t p ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - t₁) 1 t :=
      ((hasDerivAt_id' t).sub (hasDerivAt_const t t₁)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun s : ℝ ↦ p.1 + (s - t₁) * α p) (α p) t :=
      ((hasDerivAt_const t p.1).add (hsub.mul_const (α p))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ p.2 + (s - t₁) * β p) (β p) t :=
      ((hasDerivAt_const t p.2).add (hsub.mul_const (β p))).congr_deriv (by ring)
    have hp : HasDerivAt (fun s ↦ (Φ s p, s)) ((α p, β p), (1 : ℝ)) t :=
      (h1.prodMk h2).prodMk (hasDerivAt_id' t)
    exact HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (Φ s p, s)) t
      ((hu.differentiable one_ne_zero (Φ t p, t)).hasFDerivAt) hp
  obtain ⟨_, a₁, a₂, a₃, _, hαx_eq, hαy_eq⟩ := hα.exists_coeffs_and_derivs
  obtain ⟨_, b₁, b₂, b₃, _, hβx_eq, hβy_eq⟩ := hβ.exists_coeffs_and_derivs
  have hΦ_joint : Continuous (fun z : ℝ × (ℝ × ℝ) ↦ (Φ z.1 z.2, z.1)) :=
    (((continuous_fst.comp continuous_snd).add ((continuous_fst.sub continuous_const).mul
      (hα.continuous.comp continuous_snd))).prodMk
      ((continuous_snd.comp continuous_snd).add ((continuous_fst.sub continuous_const).mul
        (hβ.continuous.comp continuous_snd)))).prodMk continuous_fst
  have hJ_joint : Continuous (fun z : ℝ × (ℝ × ℝ) ↦ bilinearJacobianDet α β (z.1 - t₁) z.2) := by
    have heq : (fun z : ℝ × (ℝ × ℝ) ↦ bilinearJacobianDet α β (z.1 - t₁) z.2) =
        fun z ↦ (1 + (z.1 - t₁) * (a₁ + a₃ * z.2.2)) * (1 + (z.1 - t₁) * (b₂ + b₃ * z.2.1)) -
          (z.1 - t₁) ^ 2 * (a₂ + a₃ * z.2.1) * (b₁ + b₃ * z.2.2) :=
      funext fun z ↦ by rw [bilinearJacobianDet_def, hαx_eq, hαy_eq, hβx_eq, hβy_eq]
    rw [heq]; fun_prop
  have hJdot_joint : Continuous (fun z : ℝ × (ℝ × ℝ) ↦ Jdot z.1 z.2) := by
    have heq : (fun z : ℝ × (ℝ × ℝ) ↦ Jdot z.1 z.2) =
        fun z ↦ (a₁ + a₃ * z.2.2) * (1 + (z.1 - t₁) * (b₂ + b₃ * z.2.1)) +
          (1 + (z.1 - t₁) * (a₁ + a₃ * z.2.2)) * (b₂ + b₃ * z.2.1) -
          2 * (z.1 - t₁) * (a₂ + a₃ * z.2.1) * (b₁ + b₃ * z.2.2) :=
      funext fun z ↦ by simp only [Jdot, hαx_eq, hαy_eq, hβx_eq, hβy_eq]
    rw [heq]; fun_prop
  have hUdot_joint : Continuous (fun z : ℝ × (ℝ × ℝ) ↦ Udot z.1 z.2) :=
    isBoundedBilinearMap_apply.continuous.comp
      (((hu.continuous_fderiv one_ne_zero).comp hΦ_joint).prodMk
        (((hα.continuous.comp continuous_snd).prodMk
          (hβ.continuous.comp continuous_snd)).prodMk continuous_const))
  have hF_joint : Continuous (fun z : ℝ × (ℝ × ℝ) ↦ F z.1 z.2) :=
    hJ_joint.mul (hu.continuous.comp hΦ_joint)
  have hF'_joint : Continuous (fun z : ℝ × (ℝ × ℝ) ↦ F' z.1 z.2) :=
    (hJdot_joint.mul (hu.continuous.comp hΦ_joint)).add (hJ_joint.mul hUdot_joint)
  have hK := (isCompact_closedBall t₀ 1).prod (isCompact_rectSet xL xR yB yT)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF'_joint.continuousOn
  have hF_cont_t : ∀ t, Continuous (F t) := fun t ↦
    hF_joint.comp (continuous_const.prodMk continuous_id)
  have hF'_cont_t0 : Continuous (F' t₀) :=
    hF'_joint.comp (continuous_const.prodMk continuous_id)
  have hbound_ae : ∀ᵐ p ∂volume.restrict R, ∀ t ∈ Metric.closedBall t₀ 1, ‖F' t p‖ ≤ B := by
    filter_upwards [ae_restrict_mem (measurableSet_rectSet xL xR yB yT)] with p hp t ht
    exact hB (t, p) ⟨ht, hp⟩
  have hparam := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict R) (F := F) (F' := F') (bound := fun _ ↦ B)
    (Metric.closedBall_mem_nhds t₀ zero_lt_one)
    (Filter.Eventually.of_forall fun t ↦ (hF_cont_t t).aestronglyMeasurable)
    ((hF_cont_t t₀).continuousOn.integrableOn_compact (isCompact_rectSet xL xR yB yT))
    hF'_cont_t0.aestronglyMeasurable hbound_ae
    (integrableOn_const (hs := volume_rectSet_ne_top xL xR yB yT))
    (Filter.Eventually.of_forall fun p t _ ↦ (hJ_deriv t p).mul (hU_deriv t p))
  refine hparam.2.congr_deriv ?_
  have hΨ_c1 : ContDiff ℝ 1 Ψ := hα.contDiff_bilinearDeformMap hβ τ₀
  have hu_t0_c1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ u q t₀) :=
    hu.comp (contDiff_id.prodMk contDiff_const)
  set A : ℝ × ℝ → ℝ × ℝ := fun p ↦ (α p * u (Ψ p) t₀, β p * u (Ψ p) t₀)
  have hA_c1 : ContDiff ℝ 1 A :=
    (hα.contDiff.mul (hu_t0_c1.comp hΨ_c1)).prodMk (hβ.contDiff.mul (hu_t0_c1.comp hΨ_c1))
  set T₁ : ℝ × ℝ → ℝ := fun p ↦ bilinearJacobianDet α β τ₀ p * deriv (u (Ψ p)) t₀
  set T₂ : ℝ × ℝ → ℝ := fun p ↦
    deriv (fun s ↦ (Ψ (p.1, s)).2) p.2 * deriv (fun s ↦ (A (s, p.2)).1) p.1 -
      deriv (fun s ↦ (Ψ (p.1, s)).1) p.2 * deriv (fun s ↦ (A (s, p.2)).2) p.1 -
      deriv (fun s ↦ (Ψ (s, p.2)).2) p.1 * deriv (fun s ↦ (A (p.1, s)).1) p.2 +
      deriv (fun s ↦ (Ψ (s, p.2)).1) p.1 * deriv (fun s ↦ (A (p.1, s)).2) p.2
  have hpt : ∀ p : ℝ × ℝ, F' t₀ p = T₁ p + T₂ p := fun p ↦ by
    set q := Ψ p
    have hfd_u := (hu.differentiable one_ne_zero (q, t₀)).hasFDerivAt
    have hux : deriv (fun x ↦ u (x, q.2) t₀) q.1 =
        (fderiv ℝ (Function.uncurry u) (q, t₀)) ((1, 0), 0) := by
      have hp : HasDerivAt (fun x : ℝ ↦ ((x, q.2), t₀)) (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) q.1 :=
        ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2)).prodMk (hasDerivAt_const q.1 t₀)
      exact (hfd_u.comp_hasDerivAt q.1 hp).deriv
    have huy : deriv (fun y ↦ u (q.1, y) t₀) q.2 =
        (fderiv ℝ (Function.uncurry u) (q, t₀)) ((0, 1), 0) := by
      have hp : HasDerivAt (fun y : ℝ ↦ ((q.1, y), t₀)) (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) q.2 :=
        ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2)).prodMk (hasDerivAt_const q.2 t₀)
      exact (hfd_u.comp_hasDerivAt q.2 hp).deriv
    have hut : deriv (u q) t₀ = (fderiv ℝ (Function.uncurry u) (q, t₀)) ((0, 0), 1) := by
      have hp : HasDerivAt (fun s : ℝ ↦ (q, s)) ((0, 0), (1 : ℝ)) t₀ :=
        (hasDerivAt_const t₀ q).prodMk (hasDerivAt_id' t₀)
      exact (hfd_u.comp_hasDerivAt t₀ hp).deriv
    have hUdot_eq : Udot t₀ p =
        α p * deriv (fun x ↦ u (x, q.2) t₀) q.1 +
          β p * deriv (fun y ↦ u (q.1, y) t₀) q.2 + deriv (u q) t₀ := by
      have hvec : ((α p, β p), (1 : ℝ)) =
          α p • (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) +
            β p • (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) +
            (1 : ℝ) • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by ext <;> simp
      change (fderiv ℝ (Function.uncurry u) (q, t₀)) ((α p, β p), 1) = _
      conv_lhs => rw [hvec]
      rw [map_add, map_add, map_smul, map_smul, map_smul, ← hux, ← huy, ← hut]; simp [smul_eq_mul]
    have hdΨ_x := hasDerivAt_c1_slice_x hΨ_c1 p
    have hdΨ_y := hasDerivAt_c1_slice_y hΨ_c1 p
    have hdu_ξ : HasDerivAt (fun s ↦ u (Ψ (s, p.2)) t₀)
        (deriv (fun x ↦ u (x, q.2) t₀) q.1 * deriv (fun s ↦ (Ψ (s, p.2)).1) p.1 +
          deriv (fun y ↦ u (q.1, y) t₀) q.2 * deriv (fun s ↦ (Ψ (s, p.2)).2) p.1) p.1 := by
      have hc := ((hu_t0_c1.differentiable one_ne_zero q).hasFDerivAt).comp_hasDerivAt p.1
        (by simpa only [Prod.mk.eta] using hdΨ_x)
      rwa [fderiv_planar_apply hu_t0_c1] at hc
    have hdu_η : HasDerivAt (fun s ↦ u (Ψ (p.1, s)) t₀)
        (deriv (fun x ↦ u (x, q.2) t₀) q.1 * deriv (fun s ↦ (Ψ (p.1, s)).1) p.2 +
          deriv (fun y ↦ u (q.1, y) t₀) q.2 * deriv (fun s ↦ (Ψ (p.1, s)).2) p.2) p.2 := by
      have hc := ((hu_t0_c1.differentiable one_ne_zero q).hasFDerivAt).comp_hasDerivAt p.2
        (by simpa only [Prod.mk.eta] using hdΨ_y)
      rwa [fderiv_planar_apply hu_t0_c1] at hc
    have hdA1x : deriv (fun s ↦ (A (s, p.2)).1) p.1 =
        deriv (fun x ↦ α (x, p.2)) p.1 * u q t₀ +
          α p * (deriv (fun x ↦ u (x, q.2) t₀) q.1 * deriv (fun s ↦ (Ψ (s, p.2)).1) p.1 +
            deriv (fun y ↦ u (q.1, y) t₀) q.2 * deriv (fun s ↦ (Ψ (s, p.2)).2) p.1) := by
      have hm : HasDerivAt (fun s ↦ (A (s, p.2)).1) _ p.1 :=
        (hα.hasDerivAt_horizontal p.1 p.2).mul hdu_ξ
      simpa only [Prod.mk.eta] using hm.deriv
    have hdA2x : deriv (fun s ↦ (A (s, p.2)).2) p.1 =
        deriv (fun x ↦ β (x, p.2)) p.1 * u q t₀ +
          β p * (deriv (fun x ↦ u (x, q.2) t₀) q.1 * deriv (fun s ↦ (Ψ (s, p.2)).1) p.1 +
            deriv (fun y ↦ u (q.1, y) t₀) q.2 * deriv (fun s ↦ (Ψ (s, p.2)).2) p.1) := by
      have hm : HasDerivAt (fun s ↦ (A (s, p.2)).2) _ p.1 :=
        (hβ.hasDerivAt_horizontal p.1 p.2).mul hdu_ξ
      simpa only [Prod.mk.eta] using hm.deriv
    have hdA1y : deriv (fun s ↦ (A (p.1, s)).1) p.2 =
        deriv (fun y ↦ α (p.1, y)) p.2 * u q t₀ +
          α p * (deriv (fun x ↦ u (x, q.2) t₀) q.1 * deriv (fun s ↦ (Ψ (p.1, s)).1) p.2 +
            deriv (fun y ↦ u (q.1, y) t₀) q.2 * deriv (fun s ↦ (Ψ (p.1, s)).2) p.2) := by
      have hm : HasDerivAt (fun s ↦ (A (p.1, s)).1) _ p.2 :=
        (hα.hasDerivAt_vertical p.1 p.2).mul hdu_η
      simpa only [Prod.mk.eta] using hm.deriv
    have hdA2y : deriv (fun s ↦ (A (p.1, s)).2) p.2 =
        deriv (fun y ↦ β (p.1, y)) p.2 * u q t₀ +
          β p * (deriv (fun x ↦ u (x, q.2) t₀) q.1 * deriv (fun s ↦ (Ψ (p.1, s)).1) p.2 +
            deriv (fun y ↦ u (q.1, y) t₀) q.2 * deriv (fun s ↦ (Ψ (p.1, s)).2) p.2) := by
      have hm : HasDerivAt (fun s ↦ (A (p.1, s)).2) _ p.2 :=
        (hβ.hasDerivAt_vertical p.1 p.2).mul hdu_η
      simpa only [Prod.mk.eta] using hm.deriv
    simp only [F', T₁, T₂, Jdot]
    rw [hUdot_eq, hdA1x, hdA2x, hdA1y, hdA2y, hα.deriv_deform_fst_x β τ₀ p,
      hα.deriv_deform_fst_y β τ₀ p, hβ.deriv_deform_snd_x α τ₀ p,
      hβ.deriv_deform_snd_y α τ₀ p, bilinearJacobianDet_def]
    dsimp only [q, Ψ, Φ, τ₀]; ring
  have hut_cont := continuous_deriv_time_of_contDiff hu t₀
  have hT₁_cont : Continuous T₁ :=
    (hJ_joint.comp (continuous_const.prodMk continuous_id)).mul (hut_cont.comp hΨ_c1.continuous)
  have hT₁_int : IntegrableOn T₁ R volume :=
    hT₁_cont.continuousOn.integrableOn_compact (isCompact_rectSet xL xR yB yT)
  have hF'_int : IntegrableOn (F' t₀) R volume :=
    hF'_cont_t0.continuousOn.integrableOn_compact (isCompact_rectSet xL xR yB yT)
  have hT₂_int : IntegrableOn T₂ R volume := by
    have heq : T₂ = fun p ↦ F' t₀ p - T₁ p := funext fun p ↦ by rw [hpt p]; ring
    rw [heq]; exact hF'_int.sub hT₁_int
  have hsplit : (∫ p in R, F' t₀ p) = (∫ p in R, T₁ p) + (∫ p in R, T₂ p) := by
    rw [show F' t₀ = fun p ↦ T₁ p + T₂ p from funext hpt, integral_add hT₁_int hT₂_int]
  have hint_T₁ : (∫ p in R, T₁ p) = ∫ q in Ψ '' R, deriv (u q) t₀ :=
    (integral_image_bilinearDeformMap_eq hα hβ hinj₀ hJ₀ (fun q ↦ deriv (u q) t₀)).symm
  have hint_T₂ : (∫ p in R, T₂ p) =
      quadBoundaryFlux xL xR yB yT Ψ (fun q ↦ ((w q t₀).1 * u q t₀, (w q t₀).2 * u q t₀)) := by
    rw [integral_piola_param_div_eq_edge_flux hx hy hα hβ τ₀ hA_c1]
    rw [quadBoundaryFlux_eq_sum_integrals]
    have huX : Set.uIcc xL xR = Set.Icc xL xR := Set.uIcc_of_le hx
    have huY : Set.uIcc yB yT = Set.Icc yB yT := Set.uIcc_of_le hy
    have hA_eq1 : ∀ p ∈ R, (A p).1 = (w (Ψ p) t₀).1 * u (Ψ p) t₀ := fun p hp ↦ by
      dsimp only [A, Ψ, Φ, τ₀]; rw [congrArg Prod.fst (hw p hp)]
    have hA_eq2 : ∀ p ∈ R, (A p).2 = (w (Ψ p) t₀).2 * u (Ψ p) t₀ := fun p hp ↦ by
      dsimp only [A, Ψ, Φ, τ₀]; rw [congrArg Prod.snd (hw p hp)]
    have e1 := intervalIntegral.integral_congr (μ := volume) (a := xL) (b := xR)
      (f := fun ξ ↦ (A (ξ, yB)).1 * deriv (fun s ↦ (Ψ (s, yB)).2) ξ -
        (A (ξ, yB)).2 * deriv (fun s ↦ (Ψ (s, yB)).1) ξ)
      (g := fun ξ ↦ ((w (Ψ (ξ, yB)) t₀).1 * u (Ψ (ξ, yB)) t₀) * deriv (fun s ↦ (Ψ (s, yB)).2) ξ -
        ((w (Ψ (ξ, yB)) t₀).2 * u (Ψ (ξ, yB)) t₀) * deriv (fun s ↦ (Ψ (s, yB)).1) ξ)
      fun ξ hξ ↦ by
        rw [huX] at hξ
        have hm : (ξ, yB) ∈ R := mem_rectSet_iff.mpr ⟨hξ, ⟨le_rfl, hy⟩⟩
        dsimp only; rw [hA_eq1 _ hm, hA_eq2 _ hm]
    have e2 := intervalIntegral.integral_congr (μ := volume) (a := yB) (b := yT)
      (f := fun η ↦ (A (xR, η)).1 * deriv (fun s ↦ (Ψ (xR, s)).2) η -
        (A (xR, η)).2 * deriv (fun s ↦ (Ψ (xR, s)).1) η)
      (g := fun η ↦ ((w (Ψ (xR, η)) t₀).1 * u (Ψ (xR, η)) t₀) * deriv (fun s ↦ (Ψ (xR, s)).2) η -
        ((w (Ψ (xR, η)) t₀).2 * u (Ψ (xR, η)) t₀) * deriv (fun s ↦ (Ψ (xR, s)).1) η)
      fun η hη ↦ by
        rw [huY] at hη
        have hm : (xR, η) ∈ R := mem_rectSet_iff.mpr ⟨⟨hx, le_rfl⟩, hη⟩
        dsimp only; rw [hA_eq1 _ hm, hA_eq2 _ hm]
    have e3 := intervalIntegral.integral_congr (μ := volume) (a := xL) (b := xR)
      (f := fun ξ ↦ (A (ξ, yT)).1 * deriv (fun s ↦ (Ψ (s, yT)).2) ξ -
        (A (ξ, yT)).2 * deriv (fun s ↦ (Ψ (s, yT)).1) ξ)
      (g := fun ξ ↦ ((w (Ψ (ξ, yT)) t₀).1 * u (Ψ (ξ, yT)) t₀) * deriv (fun s ↦ (Ψ (s, yT)).2) ξ -
        ((w (Ψ (ξ, yT)) t₀).2 * u (Ψ (ξ, yT)) t₀) * deriv (fun s ↦ (Ψ (s, yT)).1) ξ)
      fun ξ hξ ↦ by
        rw [huX] at hξ
        have hm : (ξ, yT) ∈ R := mem_rectSet_iff.mpr ⟨hξ, ⟨hy, le_rfl⟩⟩
        dsimp only; rw [hA_eq1 _ hm, hA_eq2 _ hm]
    have e4 := intervalIntegral.integral_congr (μ := volume) (a := yB) (b := yT)
      (f := fun η ↦ (A (xL, η)).1 * deriv (fun s ↦ (Ψ (xL, s)).2) η -
        (A (xL, η)).2 * deriv (fun s ↦ (Ψ (xL, s)).1) η)
      (g := fun η ↦ ((w (Ψ (xL, η)) t₀).1 * u (Ψ (xL, η)) t₀) * deriv (fun s ↦ (Ψ (xL, s)).2) η -
        ((w (Ψ (xL, η)) t₀).2 * u (Ψ (xL, η)) t₀) * deriv (fun s ↦ (Ψ (xL, s)).1) η)
      fun η hη ↦ by
        rw [huY] at hη
        have hm : (xL, η) ∈ R := mem_rectSet_iff.mpr ⟨⟨le_rfl, hx⟩, hη⟩
        dsimp only; rw [hA_eq1 _ hm, hA_eq2 _ hm]
    rw [e1, e2, e3, e4]
  rw [hsplit, hint_T₁, hint_T₂]

/-- **2D Reynolds Transport Theorem on Moving Bilinear Quadrilaterals (`HasDerivWithinAt`)**:
for `bilinearDeformMap α β (t - t₁)` (`IsBilinearFunction α, β`, `xL ≤ xR`, `yB ≤ yT`), any
admissible time set `J` containing `t₀` on which the map is injective and has nonnegative Jacobian
determinant on `rectSet xL xR yB yT`, any space-time `ContDiff ℝ 1` scalar field `u`, and any
velocity field `w` matching `(α, β)` on the deformed rectangle at `t₀`, the within-`J` time
derivative of `t ↦ ∫ q in bilinearDeformMap α β (t - t₁) '' rectSet, u q t` at `t₀` equals
`(∫ ∂_t u) + quadBoundaryFlux ... (w u)`. -/
theorem hasDerivWithinAt_integral_bilinearDeformMap
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    {t₁ t₀ : ℝ} {J : Set ℝ} (ht₀ : t₀ ∈ J)
    (hinj : ∀ t ∈ J, Set.InjOn (bilinearDeformMap α β (t - t₁)) (rectSet xL xR yB yT))
    (hJ : ∀ t ∈ J, ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β (t - t₁) p)
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    {w : (ℝ × ℝ) → ℝ → ℝ × ℝ}
    (hw : ∀ p ∈ rectSet xL xR yB yT,
      w (bilinearDeformMap α β (t₀ - t₁) p) t₀ = (α p, β p)) :
    HasDerivWithinAt
      (fun t ↦ ∫ q in bilinearDeformMap α β (t - t₁) '' rectSet xL xR yB yT, u q t)
      ((∫ q in bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT, deriv (u q) t₀) +
        quadBoundaryFlux xL xR yB yT (bilinearDeformMap α β (t₀ - t₁))
          (fun q ↦ ((w q t₀).1 * u q t₀, (w q t₀).2 * u q t₀)))
      J t₀ := by
  have hcore := hasDerivAt_pulledBack_bilinear_integral hx hy hα hβ t₁ t₀
    (hinj t₀ ht₀) (hJ t₀ ht₀) hu hw
  have hchg : ∀ t ∈ J,
      (∫ q in bilinearDeformMap α β (t - t₁) '' rectSet xL xR yB yT, u q t) =
        ∫ p in rectSet xL xR yB yT,
          bilinearJacobianDet α β (t - t₁) p * u (bilinearDeformMap α β (t - t₁) p) t :=
    fun t ht ↦ integral_image_bilinearDeformMap_eq hα hβ (hinj t ht) (hJ t ht) (fun q ↦ u q t)
  exact hcore.hasDerivWithinAt.congr hchg (hchg t₀ ht₀)

/-- **2D Reynolds Transport Theorem on Moving Bilinear Quadrilaterals (`HasDerivAt`)**:
two-sided derivative counterpart when injectivity and Jacobian nonnegativity hold eventually in
`𝓝 t₀`. -/
theorem hasDerivAt_integral_bilinearDeformMap
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    {t₁ t₀ : ℝ}
    (hadm : ∀ᶠ t in 𝓝 t₀,
      Set.InjOn (bilinearDeformMap α β (t - t₁)) (rectSet xL xR yB yT) ∧
        ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β (t - t₁) p)
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    {w : (ℝ × ℝ) → ℝ → ℝ × ℝ}
    (hw : ∀ p ∈ rectSet xL xR yB yT,
      w (bilinearDeformMap α β (t₀ - t₁) p) t₀ = (α p, β p)) :
    HasDerivAt
      (fun t ↦ ∫ q in bilinearDeformMap α β (t - t₁) '' rectSet xL xR yB yT, u q t)
      ((∫ q in bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT, deriv (u q) t₀) +
        quadBoundaryFlux xL xR yB yT (bilinearDeformMap α β (t₀ - t₁))
          (fun q ↦ ((w q t₀).1 * u q t₀, (w q t₀).2 * u q t₀)))
      t₀ := by
  obtain ⟨hinj₀, hJ₀⟩ := hadm.self_of_nhds
  have hcore := hasDerivAt_pulledBack_bilinear_integral hx hy hα hβ t₁ t₀ hinj₀ hJ₀ hu hw
  refine hcore.congr_of_eventuallyEq ?_
  filter_upwards [hadm] with t ⟨hinj_t, hJ_t⟩
  exact integral_image_bilinearDeformMap_eq hα hβ hinj_t hJ_t (fun q ↦ u q t)

private lemma intervalIntegral_sub_edge_curve {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ 1 γ) {V : ℝ × ℝ → ℝ × ℝ} (hV : Continuous V)
    {u₀ : ℝ × ℝ → ℝ} (hu₀ : Continuous u₀)
    {αs βs : ℝ → ℝ} (hαs : Continuous αs) (hβs : Continuous βs)
    {w₀ : ℝ × ℝ → ℝ × ℝ} (hw : ∀ s ∈ Set.Icc a b, w₀ (γ s) = (αs s, βs s)) :
    (∫ s in a..b,
      (((V (γ s)).1 - (w₀ (γ s)).1 * u₀ (γ s)) * deriv (fun r ↦ (γ r).2) s -
        ((V (γ s)).2 - (w₀ (γ s)).2 * u₀ (γ s)) * deriv (fun r ↦ (γ r).1) s)) =
    (∫ s in a..b,
      ((V (γ s)).1 * deriv (fun r ↦ (γ r).2) s - (V (γ s)).2 * deriv (fun r ↦ (γ r).1) s)) -
    (∫ s in a..b,
      (((w₀ (γ s)).1 * u₀ (γ s)) * deriv (fun r ↦ (γ r).2) s -
        ((w₀ (γ s)).2 * u₀ (γ s)) * deriv (fun r ↦ (γ r).1) s)) := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have h1 : ContDiff ℝ (0 + 1) (fun r ↦ (γ r).1) := contDiff_fst.comp hγ
  have h2 : ContDiff ℝ (0 + 1) (fun r ↦ (γ r).2) := contDiff_snd.comp hγ
  have hcV : Continuous (fun s ↦
      (V (γ s)).1 * deriv (fun r ↦ (γ r).2) s - (V (γ s)).2 * deriv (fun r ↦ (γ r).1) s) :=
    (((continuous_fst.comp (hV.comp hγ.continuous)).mul h2.deriv'.continuous).sub
      ((continuous_snd.comp (hV.comp hγ.continuous)).mul h1.deriv'.continuous))
  have hcw : Continuous (fun s ↦
      (αs s * u₀ (γ s)) * deriv (fun r ↦ (γ r).2) s -
        (βs s * u₀ (γ s)) * deriv (fun r ↦ (γ r).1) s) :=
    (((hαs.mul (hu₀.comp hγ.continuous)).mul h2.deriv'.continuous).sub
      ((hβs.mul (hu₀.comp hγ.continuous)).mul h1.deriv'.continuous))
  have hrew : (∫ s in a..b,
      (((w₀ (γ s)).1 * u₀ (γ s)) * deriv (fun r ↦ (γ r).2) s -
        ((w₀ (γ s)).2 * u₀ (γ s)) * deriv (fun r ↦ (γ r).1) s)) =
      ∫ s in a..b,
        ((αs s * u₀ (γ s)) * deriv (fun r ↦ (γ r).2) s -
          (βs s * u₀ (γ s)) * deriv (fun r ↦ (γ r).1) s) :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [huIcc] at hs; rw [hw s hs]
  rw [hrew, ← intervalIntegral.integral_sub (hcV.intervalIntegrable a b)
    (hcw.intervalIntegrable a b)]
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [huIcc] at hs; rw [hw s hs]; dsimp only; ring

/-- Shared PDE reduction step converting `(∫ ∂_t u) + quadBoundaryFlux (w u)` into
`-quadBoundaryFlux (V - w u) + ε * ∫ S` whenever `∂_t u + div V = ε * S` on `Ψ '' rectSet`. -/
private lemma integral_dt_add_flux_of_div_pde
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    (t₁ t₀ ε : ℝ)
    (hinj₀ : Set.InjOn (bilinearDeformMap α β (t₀ - t₁)) (rectSet xL xR yB yT))
    (hJ₀ : ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β (t₀ - t₁) p)
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    {w : (ℝ × ℝ) → ℝ → ℝ × ℝ}
    (hw : ∀ p ∈ rectSet xL xR yB yT,
      w (bilinearDeformMap α β (t₀ - t₁) p) t₀ = (α p, β p))
    {V : ℝ × ℝ → ℝ × ℝ} (hV : ContDiff ℝ 1 V)
    {S : ℝ × ℝ → ℝ}
    (hpde : ∀ q ∈ bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
      deriv (u q) t₀ +
        (deriv (fun x ↦ (V (x, q.2)).1) q.1 + deriv (fun y ↦ (V (q.1, y)).2) q.2) = ε * S q) :
    (∫ q in bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT, deriv (u q) t₀) +
      quadBoundaryFlux xL xR yB yT (bilinearDeformMap α β (t₀ - t₁))
        (fun q ↦ ((w q t₀).1 * u q t₀, (w q t₀).2 * u q t₀)) =
      -quadBoundaryFlux xL xR yB yT (bilinearDeformMap α β (t₀ - t₁))
          (fun q ↦ ((V q).1 - (w q t₀).1 * u q t₀, (V q).2 - (w q t₀).2 * u q t₀)) +
        ε * ∫ q in bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT, S q := by
  set Ψ := bilinearDeformMap α β (t₀ - t₁)
  set R := rectSet xL xR yB yT
  set Ω := Ψ '' R
  have hΨ : ContDiff ℝ 1 Ψ := hα.contDiff_bilinearDeformMap hβ (t₀ - t₁)
  have hΩ_comp : IsCompact Ω := (isCompact_rectSet xL xR yB yT).image hΨ.continuous
  have hΩ_meas : MeasurableSet Ω := hΩ_comp.isClosed.measurableSet
  have hut_int : IntegrableOn (fun q ↦ deriv (u q) t₀) Ω volume :=
    (continuous_deriv_time_of_contDiff hu t₀).continuousOn.integrableOn_compact hΩ_comp
  have hV1 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (V q).1) := contDiff_fst.comp hV
  have hV2 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (V q).2) := contDiff_snd.comp hV
  set divV : ℝ × ℝ → ℝ := fun q ↦
    deriv (fun x ↦ (V (x, q.2)).1) q.1 + deriv (fun y ↦ (V (q.1, y)).2) q.2
  have hdiv_cont : Continuous divV := by
    have heq : divV = fun q ↦ (fderiv ℝ (fun r ↦ (V r).1) q) (1, 0) +
        (fderiv ℝ (fun r ↦ (V r).2) q) (0, 1) := funext fun q ↦ by
      simp only [divV, partial_x_eq_fderiv (hV1.differentiable one_ne_zero q),
        partial_y_eq_fderiv (hV2.differentiable one_ne_zero q)]
    rw [heq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
      (hV1.continuous_fderiv one_ne_zero)).add
      ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp
        (hV2.continuous_fderiv one_ne_zero))
  have hdiv_int : IntegrableOn divV Ω volume :=
    hdiv_cont.continuousOn.integrableOn_compact hΩ_comp
  have hεS_int : IntegrableOn (fun q ↦ ε * S q) Ω volume :=
    (hut_int.add hdiv_int).congr_fun
      (fun q hq ↦ show ((fun q ↦ deriv (u q) t₀) + divV) q = ε * S q from hpde q hq) hΩ_meas
  have hdt_int_eq : (∫ q in Ω, deriv (u q) t₀) =
      ε * (∫ q in Ω, S q) - quadBoundaryFlux xL xR yB yT Ψ V := by
    rw [setIntegral_congr_fun hΩ_meas fun q hq ↦
        show deriv (u q) t₀ = ε * S q - divV q from by linarith [hpde q hq],
      integral_sub hεS_int hdiv_int, integral_const_mul,
      integral_div_bilinearDeformMap_eq_quadBoundaryFlux hx hy hα hβ hinj₀ hJ₀ hV]
  rw [hdt_int_eq]
  have hu0_cont : Continuous (fun q : ℝ × ℝ ↦ u q t₀) :=
    hu.continuous.comp (continuous_id.prodMk continuous_const)
  have hbB := intervalIntegral_sub_edge_curve hx (hΨ.comp (by fun_prop)) hV.continuous hu0_cont
    (hα.continuous.comp (by fun_prop)) (hβ.continuous.comp (by fun_prop))
    (fun ξ hξ ↦ hw (ξ, yB) (mem_rectSet_iff.mpr ⟨hξ, ⟨le_rfl, hy⟩⟩)) (w₀ := fun q ↦ w q t₀)
  have hbR := intervalIntegral_sub_edge_curve hy (hΨ.comp (by fun_prop)) hV.continuous hu0_cont
    (hα.continuous.comp (by fun_prop)) (hβ.continuous.comp (by fun_prop))
    (fun η hη ↦ hw (xR, η) (mem_rectSet_iff.mpr ⟨⟨hx, le_rfl⟩, hη⟩)) (w₀ := fun q ↦ w q t₀)
  have hbT := intervalIntegral_sub_edge_curve hx (hΨ.comp (by fun_prop)) hV.continuous hu0_cont
    (hα.continuous.comp (by fun_prop)) (hβ.continuous.comp (by fun_prop))
    (fun ξ hξ ↦ hw (ξ, yT) (mem_rectSet_iff.mpr ⟨hξ, ⟨hy, le_rfl⟩⟩)) (w₀ := fun q ↦ w q t₀)
  have hbL := intervalIntegral_sub_edge_curve hy (hΨ.comp (by fun_prop)) hV.continuous hu0_cont
    (hα.continuous.comp (by fun_prop)) (hβ.continuous.comp (by fun_prop))
    (fun η hη ↦ hw (xL, η) (mem_rectSet_iff.mpr ⟨⟨le_rfl, hx⟩, hη⟩)) (w₀ := fun q ↦ w q t₀)
  simp only [quadBoundaryFlux_eq_sum_integrals]
  dsimp only [Function.comp_apply] at hbB hbR hbT hbL
  rw [hbB, hbR, hbT, hbL]; ring

/-- **Linear Advection–Diffusion Moving-Cell Identity (`HasDerivWithinAt`)**: if `u` satisfies
`∂_t u + ∂_x (a u) + ∂_y (b u) = ε * Δ u` on the deformed cell at `t₀`, then the within-`J`
time derivative of the moving-cell integral at `t₀` equals
`-quadBoundaryFlux ... (((a - w₁) u, (b - w₂) u)) + ε * ∫ Δ u`. -/
theorem hasDerivWithinAt_integral_linearAdvDiff_bilinearDeformMap
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    {t₁ t₀ ε : ℝ} {J : Set ℝ} (ht₀ : t₀ ∈ J)
    (hinj : ∀ t ∈ J, Set.InjOn (bilinearDeformMap α β (t - t₁)) (rectSet xL xR yB yT))
    (hJ : ∀ t ∈ J, ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β (t - t₁) p)
    {u a b : (ℝ × ℝ) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (ha : ContDiff ℝ 1 (fun q ↦ a q t₀)) (hb : ContDiff ℝ 1 (fun q ↦ b q t₀))
    {w : (ℝ × ℝ) → ℝ → ℝ × ℝ}
    (hw : ∀ p ∈ rectSet xL xR yB yT,
      w (bilinearDeformMap α β (t₀ - t₁) p) t₀ = (α p, β p))
    (hpde : ∀ q ∈ bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
      deriv (u q) t₀ +
        deriv (fun x ↦ a (x, q.2) t₀ * u (x, q.2) t₀) q.1 +
        deriv (fun y ↦ b (q.1, y) t₀ * u (q.1, y) t₀) q.2 =
        ε * (deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
          deriv (deriv fun y ↦ u (q.1, y) t₀) q.2)) :
    HasDerivWithinAt
      (fun t ↦ ∫ q in bilinearDeformMap α β (t - t₁) '' rectSet xL xR yB yT, u q t)
      (-quadBoundaryFlux xL xR yB yT (bilinearDeformMap α β (t₀ - t₁))
          (fun q ↦ ((a q t₀ - (w q t₀).1) * u q t₀, (b q t₀ - (w q t₀).2) * u q t₀)) +
        ε * ∫ q in bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
          (deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
            deriv (deriv fun y ↦ u (q.1, y) t₀) q.2))
      J t₀ := by
  have hu0 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ u q t₀) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hV : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (a q t₀ * u q t₀, b q t₀ * u q t₀)) :=
    (ha.mul hu0).prodMk (hb.mul hu0)
  have hreyn := hasDerivWithinAt_integral_bilinearDeformMap hx hy hα hβ ht₀ hinj hJ hu hw
  have hid := integral_dt_add_flux_of_div_pde hx hy hα hβ t₁ t₀ ε (hinj t₀ ht₀) (hJ t₀ ht₀)
    hu hw hV
    (S := fun q ↦ deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
      deriv (deriv fun y ↦ u (q.1, y) t₀) q.2)
    (fun q hq ↦ by simpa only [← add_assoc] using hpde q hq)
  refine hreyn.congr_deriv (hid.trans ?_)
  rw [show (fun q : ℝ × ℝ ↦
      (a q t₀ * u q t₀ - (w q t₀).1 * u q t₀, b q t₀ * u q t₀ - (w q t₀).2 * u q t₀)) =
      fun q ↦ ((a q t₀ - (w q t₀).1) * u q t₀, (b q t₀ - (w q t₀).2) * u q t₀) from
    funext fun _ ↦ Prod.ext (by ring) (by ring)]

/-- **Linear Advection–Diffusion Moving-Cell Identity (`HasDerivAt`)**: two-sided derivative
counterpart under `𝓝 t₀` admissibility. -/
theorem hasDerivAt_integral_linearAdvDiff_bilinearDeformMap
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    {t₁ t₀ ε : ℝ}
    (hadm : ∀ᶠ t in 𝓝 t₀,
      Set.InjOn (bilinearDeformMap α β (t - t₁)) (rectSet xL xR yB yT) ∧
        ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β (t - t₁) p)
    {u a b : (ℝ × ℝ) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (ha : ContDiff ℝ 1 (fun q ↦ a q t₀)) (hb : ContDiff ℝ 1 (fun q ↦ b q t₀))
    {w : (ℝ × ℝ) → ℝ → ℝ × ℝ}
    (hw : ∀ p ∈ rectSet xL xR yB yT,
      w (bilinearDeformMap α β (t₀ - t₁) p) t₀ = (α p, β p))
    (hpde : ∀ q ∈ bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
      deriv (u q) t₀ +
        deriv (fun x ↦ a (x, q.2) t₀ * u (x, q.2) t₀) q.1 +
        deriv (fun y ↦ b (q.1, y) t₀ * u (q.1, y) t₀) q.2 =
        ε * (deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
          deriv (deriv fun y ↦ u (q.1, y) t₀) q.2)) :
    HasDerivAt
      (fun t ↦ ∫ q in bilinearDeformMap α β (t - t₁) '' rectSet xL xR yB yT, u q t)
      (-quadBoundaryFlux xL xR yB yT (bilinearDeformMap α β (t₀ - t₁))
          (fun q ↦ ((a q t₀ - (w q t₀).1) * u q t₀, (b q t₀ - (w q t₀).2) * u q t₀)) +
        ε * ∫ q in bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
          (deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
            deriv (deriv fun y ↦ u (q.1, y) t₀) q.2))
      t₀ := by
  obtain ⟨hinj₀, hJ₀⟩ := hadm.self_of_nhds
  have hu0 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ u q t₀) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hV : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (a q t₀ * u q t₀, b q t₀ * u q t₀)) :=
    (ha.mul hu0).prodMk (hb.mul hu0)
  have hreyn := hasDerivAt_integral_bilinearDeformMap hx hy hα hβ hadm hu hw
  have hid := integral_dt_add_flux_of_div_pde hx hy hα hβ t₁ t₀ ε hinj₀ hJ₀ hu hw hV
    (S := fun q ↦ deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
      deriv (deriv fun y ↦ u (q.1, y) t₀) q.2)
    (fun q hq ↦ by simpa only [← add_assoc] using hpde q hq)
  refine hreyn.congr_deriv (hid.trans ?_)
  rw [show (fun q : ℝ × ℝ ↦
      (a q t₀ * u q t₀ - (w q t₀).1 * u q t₀, b q t₀ * u q t₀ - (w q t₀).2 * u q t₀)) =
      fun q ↦ ((a q t₀ - (w q t₀).1) * u q t₀, (b q t₀ - (w q t₀).2) * u q t₀) from
    funext fun _ ↦ Prod.ext (by ring) (by ring)]

/-- Pure Lagrangian conservative advection specialization (`ε = 0` and `(a, b) = (α, β)` on the
moving cell): the time derivative of the moving-cell mass vanishes identically. -/
theorem hasDerivAt_integral_lagrangianAdv_eq_zero
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    {t₁ t₀ : ℝ}
    (hadm : ∀ᶠ t in 𝓝 t₀,
      Set.InjOn (bilinearDeformMap α β (t - t₁)) (rectSet xL xR yB yT) ∧
        ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β (t - t₁) p)
    {u a b : (ℝ × ℝ) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (ha : ContDiff ℝ 1 (fun q ↦ a q t₀)) (hb : ContDiff ℝ 1 (fun q ↦ b q t₀))
    (hw_match : ∀ p ∈ rectSet xL xR yB yT,
      (a (bilinearDeformMap α β (t₀ - t₁) p) t₀, b (bilinearDeformMap α β (t₀ - t₁) p) t₀) =
        (α p, β p))
    (hpde : ∀ q ∈ bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
      deriv (u q) t₀ +
        deriv (fun x ↦ a (x, q.2) t₀ * u (x, q.2) t₀) q.1 +
        deriv (fun y ↦ b (q.1, y) t₀ * u (q.1, y) t₀) q.2 = 0) :
    HasDerivAt
      (fun t ↦ ∫ q in bilinearDeformMap α β (t - t₁) '' rectSet xL xR yB yT, u q t)
      0 t₀ := by
  have hd := hasDerivAt_integral_linearAdvDiff_bilinearDeformMap hx hy hα hβ hadm hu ha hb
    (w := fun q s ↦ (a q s, b q s)) hw_match (ε := 0) (fun q hq ↦ by rw [hpde q hq, zero_mul])
  exact hd.congr_deriv (by simp [quadBoundaryFlux_eq_sum_integrals])

/-- **Nonlinear Scalar Conservation–Diffusion Moving-Cell Identity (`HasDerivWithinAt`)**: if
`F₁, F₂` are `ContDiff ℝ 1` fluxes and `∂_t u + ∂_x (F₁(u)) + ∂_y (F₂(u)) = ε * Δ u` on the
deformed cell at `t₀`, then the within-`J` time derivative of the moving-cell integral at `t₀`
equals `-quadBoundaryFlux ... ((F₁(u) - w₁ u, F₂(u) - w₂ u)) + ε * ∫ Δ u`. -/
theorem hasDerivWithinAt_integral_nonlinearConsDiff_bilinearDeformMap
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    {t₁ t₀ ε : ℝ} {J : Set ℝ} (ht₀ : t₀ ∈ J)
    (hinj : ∀ t ∈ J, Set.InjOn (bilinearDeformMap α β (t - t₁)) (rectSet xL xR yB yT))
    (hJ : ∀ t ∈ J, ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β (t - t₁) p)
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    {F₁ F₂ : ℝ → ℝ} (hF₁ : ContDiff ℝ 1 F₁) (hF₂ : ContDiff ℝ 1 F₂)
    {w : (ℝ × ℝ) → ℝ → ℝ × ℝ}
    (hw : ∀ p ∈ rectSet xL xR yB yT,
      w (bilinearDeformMap α β (t₀ - t₁) p) t₀ = (α p, β p))
    (hpde : ∀ q ∈ bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
      deriv (u q) t₀ +
        deriv (fun x ↦ F₁ (u (x, q.2) t₀)) q.1 +
        deriv (fun y ↦ F₂ (u (q.1, y) t₀)) q.2 =
        ε * (deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
          deriv (deriv fun y ↦ u (q.1, y) t₀) q.2)) :
    HasDerivWithinAt
      (fun t ↦ ∫ q in bilinearDeformMap α β (t - t₁) '' rectSet xL xR yB yT, u q t)
      (-quadBoundaryFlux xL xR yB yT (bilinearDeformMap α β (t₀ - t₁))
          (fun q ↦ (F₁ (u q t₀) - (w q t₀).1 * u q t₀, F₂ (u q t₀) - (w q t₀).2 * u q t₀)) +
        ε * ∫ q in bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
          (deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
            deriv (deriv fun y ↦ u (q.1, y) t₀) q.2))
      J t₀ := by
  have hu0 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ u q t₀) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hV : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (F₁ (u q t₀), F₂ (u q t₀))) :=
    (hF₁.comp hu0).prodMk (hF₂.comp hu0)
  exact (hasDerivWithinAt_integral_bilinearDeformMap hx hy hα hβ ht₀ hinj hJ hu hw).congr_deriv
    (integral_dt_add_flux_of_div_pde hx hy hα hβ t₁ t₀ ε (hinj t₀ ht₀) (hJ t₀ ht₀) hu hw hV
      (S := fun q ↦ deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
        deriv (deriv fun y ↦ u (q.1, y) t₀) q.2)
      (fun q hq ↦ by simpa only [← add_assoc] using hpde q hq))

/-- **Nonlinear Scalar Conservation–Diffusion Moving-Cell Identity (`HasDerivAt`)**: two-sided
derivative counterpart under `𝓝 t₀` admissibility. -/
theorem hasDerivAt_integral_nonlinearConsDiff_bilinearDeformMap
    {xL xR yB yT : ℝ} (hx : xL ≤ xR) (hy : yB ≤ yT)
    {α β : ℝ × ℝ → ℝ} (hα : IsBilinearFunction α) (hβ : IsBilinearFunction β)
    {t₁ t₀ ε : ℝ}
    (hadm : ∀ᶠ t in 𝓝 t₀,
      Set.InjOn (bilinearDeformMap α β (t - t₁)) (rectSet xL xR yB yT) ∧
        ∀ p ∈ rectSet xL xR yB yT, 0 ≤ bilinearJacobianDet α β (t - t₁) p)
    {u : (ℝ × ℝ) → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    {F₁ F₂ : ℝ → ℝ} (hF₁ : ContDiff ℝ 1 F₁) (hF₂ : ContDiff ℝ 1 F₂)
    {w : (ℝ × ℝ) → ℝ → ℝ × ℝ}
    (hw : ∀ p ∈ rectSet xL xR yB yT,
      w (bilinearDeformMap α β (t₀ - t₁) p) t₀ = (α p, β p))
    (hpde : ∀ q ∈ bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
      deriv (u q) t₀ +
        deriv (fun x ↦ F₁ (u (x, q.2) t₀)) q.1 +
        deriv (fun y ↦ F₂ (u (q.1, y) t₀)) q.2 =
        ε * (deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
          deriv (deriv fun y ↦ u (q.1, y) t₀) q.2)) :
    HasDerivAt
      (fun t ↦ ∫ q in bilinearDeformMap α β (t - t₁) '' rectSet xL xR yB yT, u q t)
      (-quadBoundaryFlux xL xR yB yT (bilinearDeformMap α β (t₀ - t₁))
          (fun q ↦ (F₁ (u q t₀) - (w q t₀).1 * u q t₀, F₂ (u q t₀) - (w q t₀).2 * u q t₀)) +
        ε * ∫ q in bilinearDeformMap α β (t₀ - t₁) '' rectSet xL xR yB yT,
          (deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
            deriv (deriv fun y ↦ u (q.1, y) t₀) q.2))
      t₀ := by
  obtain ⟨hinj₀, hJ₀⟩ := hadm.self_of_nhds
  have hu0 : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ u q t₀) := hu.comp (contDiff_id.prodMk contDiff_const)
  have hV : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ (F₁ (u q t₀), F₂ (u q t₀))) :=
    (hF₁.comp hu0).prodMk (hF₂.comp hu0)
  exact (hasDerivAt_integral_bilinearDeformMap hx hy hα hβ hadm hu hw).congr_deriv
    (integral_dt_add_flux_of_div_pde hx hy hα hβ t₁ t₀ ε hinj₀ hJ₀ hu hw hV
      (S := fun q ↦ deriv (deriv fun x ↦ u (x, q.2) t₀) q.1 +
        deriv (deriv fun y ↦ u (q.1, y) t₀) q.2)
      (fun q hq ↦ by simpa only [← add_assoc] using hpde q hq))

end ReynoldsTransport

end NumericalAnalysis
