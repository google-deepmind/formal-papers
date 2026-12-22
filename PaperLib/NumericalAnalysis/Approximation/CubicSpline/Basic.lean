module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Clamped
import PaperLib.NumericalAnalysis.Approximation.CubicSpline.Hermite
import PaperLib.NumericalAnalysis.Approximation.CubicSpline.HermiteBasis

/-!
# Piecewise Cubic Hermite Splines and $C^2$ Clamped Cubic Splines

One-dimensional cubic Hermite panel interpolation, globally $C^1$ piecewise cubic Hermite
splines, globally $C^2$ clamped cubic splines via the strictly diagonally dominant tridiagonal slope
system, existence and uniqueness, and exactness on polynomials of degree at most $3$.

## Main declarations

* `NumericalAnalysis.hermiteCubicPanelPoly`, `NumericalAnalysis.natDegree_hermiteCubicPanelPoly_le`,
  `NumericalAnalysis.eval_hermiteCubicPanelPoly_left`,
  `NumericalAnalysis.eval_hermiteCubicPanelPoly_right`,
  `NumericalAnalysis.eval_derivative_hermiteCubicPanelPoly_left`,
  `NumericalAnalysis.eval_derivative_hermiteCubicPanelPoly_right`,
  `NumericalAnalysis.eval_secondDerivative_hermiteCubicPanelPoly_left`,
  `NumericalAnalysis.eval_secondDerivative_hermiteCubicPanelPoly_right`,
  `NumericalAnalysis.eq_hermiteCubicPanelPoly_of_natDegree_le_three`,
  `NumericalAnalysis.hermiteCubicPanel`, `NumericalAnalysis.abs_sub_hermiteCubicPanel_of_slopes_le`
* `NumericalAnalysis.activeCubicPanel`, `NumericalAnalysis.piecewiseCubicHermite`,
  `NumericalAnalysis.piecewiseCubicHermite_eq_panel`,
  `NumericalAnalysis.piecewiseCubicHermite_eq_panel_zero_of_le`,
  `NumericalAnalysis.piecewiseCubicHermite_eq_panel_last_of_ge`,
  `NumericalAnalysis.piecewiseCubicHermite_node`,
  `NumericalAnalysis.contDiff_one_piecewiseCubicHermite`,
  `NumericalAnalysis.hasDerivAt_piecewiseCubicHermite_node`
* `NumericalAnalysis.splineSlopeMu`, `NumericalAnalysis.splineSlopeLambda`,
  `NumericalAnalysis.extendSlopes`, `NumericalAnalysis.splineSlopeOperator`,
  `NumericalAnalysis.splineSlopeRHS`, `NumericalAnalysis.exists_abs_le_splineSlopeOperator`,
  `NumericalAnalysis.abs_le_max_splineSlopeOperator`,
  `NumericalAnalysis.injective_splineSlopeOperator`,
  `NumericalAnalysis.bijective_splineSlopeOperator`, `NumericalAnalysis.existsUnique_splineSlopes`,
  `NumericalAnalysis.splineSlopes`
* `NumericalAnalysis.clampedCubicSpline`, `NumericalAnalysis.clampedCubicSplineFn`,
  `NumericalAnalysis.IsClampedCubicSplineOn`, `NumericalAnalysis.contDiff_two_clampedCubicSpline`,
  `NumericalAnalysis.isClampedCubicSplineOn_clampedCubicSpline`,
  `NumericalAnalysis.exists_panel_mem_Icc`, `NumericalAnalysis.eqOn_of_isClampedCubicSplineOn`,
  `NumericalAnalysis.clampedCubicSplineFn_eqOn_of_natDegree_le_three`

## References

* J. S. C. Prentice, *Determining the Rolle function in Hermite interpolatory approximation by
  solving an appropriate differential equation*, arXiv:2303.04882 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped Matrix Polynomial

namespace NumericalAnalysis

/-! ### 1. Local Cubic Hermite Panel Interpolant -/

section HermitePanel

/-- Cubic Hermite interpolating polynomial on `[x₀, x₁]` with nodal values `y₀, y₁` and nodal
derivatives `m₀, m₁`. -/
noncomputable def hermiteCubicPanelPoly (x₀ x₁ y₀ y₁ m₀ m₁ : ℝ) : ℝ[X] :=
  PaperLib.CubicSpline.hermiteCellPoly x₀ x₁ y₀ y₁ m₀ m₁

/-- Definitional unfolding of `NumericalAnalysis.hermiteCubicPanelPoly`. -/
theorem hermiteCubicPanelPoly_def (x₀ x₁ y₀ y₁ m₀ m₁ : ℝ) :
    hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁ =
      let u := (Polynomial.X - Polynomial.C x₀) * Polynomial.C (x₁ - x₀)⁻¹
      let h := x₁ - x₀
      Polynomial.C y₀ * (Polynomial.C 1 + Polynomial.C 2 * u) * (Polynomial.C 1 - u) ^ 2 +
        Polynomial.C y₁ * (Polynomial.C 3 - Polynomial.C 2 * u) * u ^ 2 +
        Polynomial.C (h * m₀) * u * (Polynomial.C 1 - u) ^ 2 -
        Polynomial.C (h * m₁) * u ^ 2 * (Polynomial.C 1 - u) := by
  refine Polynomial.funext fun t ↦ ?_
  simp only [hermiteCubicPanelPoly, PaperLib.CubicSpline.eval_hermiteCellPoly,
    PaperLib.CubicSpline.hermiteCell_def, PaperLib.CubicSpline.hermiteH0_def,
    PaperLib.CubicSpline.hermiteH1_def, PaperLib.CubicSpline.hermiteK0_def,
    PaperLib.CubicSpline.hermiteK1_def, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat, map_one, map_ofNat, div_eq_mul_inv]
  ring

/-- `hermiteCubicPanelPoly` has degree at most `3`. -/
theorem natDegree_hermiteCubicPanelPoly_le (x₀ x₁ y₀ y₁ m₀ m₁ : ℝ) :
    (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).natDegree ≤ 3 :=
  PaperLib.CubicSpline.natDegree_hermiteCellPoly_le x₀ x₁ y₀ y₁ m₀ m₁

/-- Left endpoint value of `hermiteCubicPanelPoly`: `P(x₀) = y₀`. -/
@[simp, grind =]
theorem eval_hermiteCubicPanelPoly_left (x₀ x₁ y₀ y₁ m₀ m₁ : ℝ) :
    (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).eval x₀ = y₀ := by
  simp [hermiteCubicPanelPoly]

/-- Right endpoint value of `hermiteCubicPanelPoly`: `P(x₁) = y₁` when `x₀ ≠ x₁`. -/
theorem eval_hermiteCubicPanelPoly_right {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) (y₀ y₁ m₀ m₁ : ℝ) :
    (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).eval x₁ = y₁ := by
  rw [hermiteCubicPanelPoly, PaperLib.CubicSpline.eval_hermiteCellPoly]
  exact PaperLib.CubicSpline.hermiteCell_right hx y₀ y₁ m₀ m₁

/-- Left endpoint first derivative of `hermiteCubicPanelPoly`: `P'(x₀) = m₀` when `x₀ ≠ x₁`. -/
theorem eval_derivative_hermiteCubicPanelPoly_left {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁)
    (y₀ y₁ m₀ m₁ : ℝ) :
    (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).derivative.eval x₀ = m₀ := by
  rw [hermiteCubicPanelPoly, PaperLib.CubicSpline.hermiteCellPoly_eq_hermitePoly hx,
    PaperLib.CubicSpline.eval_derivative_hermitePoly_left]

/-- Right endpoint first derivative of `hermiteCubicPanelPoly`: `P'(x₁) = m₁` when `x₀ ≠ x₁`. -/
theorem eval_derivative_hermiteCubicPanelPoly_right {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁)
    (y₀ y₁ m₀ m₁ : ℝ) :
    (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).derivative.eval x₁ = m₁ := by
  rw [hermiteCubicPanelPoly, PaperLib.CubicSpline.hermiteCellPoly_eq_hermitePoly hx,
    PaperLib.CubicSpline.eval_derivative_hermitePoly_right hx]

/-- Exact second derivative of `hermiteCubicPanelPoly` at the left endpoint `x₀`. -/
theorem eval_secondDerivative_hermiteCubicPanelPoly_left {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁)
    (y₀ y₁ m₀ m₁ : ℝ) :
    (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).derivative.derivative.eval x₀ =
      (6 * (y₁ - y₀) / (x₁ - x₀) - 4 * m₀ - 2 * m₁) / (x₁ - x₀) := by
  rw [hermiteCubicPanelPoly, PaperLib.CubicSpline.hermiteCellPoly_eq_hermitePoly hx,
    PaperLib.CubicSpline.eval_derivative_derivative_hermitePoly_left hx]
  ring

/-- Exact second derivative of `hermiteCubicPanelPoly` at the right endpoint `x₁`. -/
theorem eval_secondDerivative_hermiteCubicPanelPoly_right {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁)
    (y₀ y₁ m₀ m₁ : ℝ) :
    (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).derivative.derivative.eval x₁ =
      (-6 * (y₁ - y₀) / (x₁ - x₀) + 2 * m₀ + 4 * m₁) / (x₁ - x₀) := by
  rw [hermiteCubicPanelPoly, PaperLib.CubicSpline.hermiteCellPoly_eq_hermitePoly hx,
    PaperLib.CubicSpline.eval_derivative_derivative_hermitePoly_right hx]
  ring

/-- Uniqueness of cubic Hermite polynomial interpolation: any polynomial of degree at most `3`
matching values and derivatives at two distinct points `x₀ ≠ x₁` equals `hermiteCubicPanelPoly`. -/
theorem eq_hermiteCubicPanelPoly_of_natDegree_le_three {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) {p : ℝ[X]}
    (hpdeg : p.natDegree ≤ 3) {y₀ y₁ m₀ m₁ : ℝ}
    (h0 : p.eval x₀ = y₀) (h1 : p.eval x₁ = y₁)
    (hm0 : p.derivative.eval x₀ = m₀) (hm1 : p.derivative.eval x₁ = m₁) :
    p = hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁ := by
  subst h0 h1 hm0 hm1
  exact PaperLib.CubicSpline.eq_hermiteCellPoly_of_natDegree_le_three hx hpdeg

/-- Local cubic Hermite panel interpolant evaluated at `t : ℝ`. -/
noncomputable def hermiteCubicPanel (x₀ x₁ y₀ y₁ m₀ m₁ t : ℝ) : ℝ :=
  PaperLib.CubicSpline.hermiteCell x₀ x₁ y₀ y₁ m₀ m₁ t

/-- Definitional unfolding of `NumericalAnalysis.hermiteCubicPanel`. -/
theorem hermiteCubicPanel_def (x₀ x₁ y₀ y₁ m₀ m₁ t : ℝ) :
    hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁ t =
      (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).eval t :=
  PaperLib.CubicSpline.hermiteCell_eq_eval_hermiteCellPoly x₀ x₁ y₀ y₁ m₀ m₁ t

/-- Left endpoint value of `hermiteCubicPanel`: `p(x₀) = y₀`. -/
@[simp, grind =]
theorem hermiteCubicPanel_left (x₀ x₁ y₀ y₁ m₀ m₁ : ℝ) :
    hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁ x₀ = y₀ :=
  PaperLib.CubicSpline.hermiteCell_left x₀ x₁ y₀ y₁ m₀ m₁

/-- Right endpoint value of `hermiteCubicPanel`: `p(x₁) = y₁` when `x₀ ≠ x₁`. -/
theorem hermiteCubicPanel_right {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) (y₀ y₁ m₀ m₁ : ℝ) :
    hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁ x₁ = y₁ :=
  PaperLib.CubicSpline.hermiteCell_right hx y₀ y₁ m₀ m₁

/-- Smoothness (`ContDiff ℝ ⊤`) of `hermiteCubicPanel`. -/
theorem contDiff_hermiteCubicPanel (x₀ x₁ y₀ y₁ m₀ m₁ : ℝ) :
    ContDiff ℝ ⊤ (hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁) :=
  PaperLib.CubicSpline.contDiff_hermiteCell x₀ x₁ y₀ y₁ m₀ m₁

/-- Analytic derivative of `hermiteCubicPanel` at any point `t : ℝ`. -/
theorem hasDerivAt_hermiteCubicPanel (x₀ x₁ y₀ y₁ m₀ m₁ t : ℝ) :
    HasDerivAt (hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁)
      ((hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).derivative.eval t) t := by
  have hfun : hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁ =
      fun u ↦ (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).eval u :=
    funext (hermiteCubicPanel_def x₀ x₁ y₀ y₁ m₀ m₁)
  rw [hfun]
  exact (hermiteCubicPanelPoly x₀ x₁ y₀ y₁ m₀ m₁).hasDerivAt t

/-- Left endpoint derivative of `hermiteCubicPanel` when `x₀ ≠ x₁`. -/
theorem deriv_hermiteCubicPanel_left {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) (y₀ y₁ m₀ m₁ : ℝ) :
    deriv (hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁) x₀ = m₀ :=
  PaperLib.CubicSpline.deriv_hermiteCell_left hx y₀ y₁ m₀ m₁

/-- Right endpoint derivative of `hermiteCubicPanel` when `x₀ ≠ x₁`. -/
theorem deriv_hermiteCubicPanel_right {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) (y₀ y₁ m₀ m₁ : ℝ) :
    deriv (hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁) x₁ = m₁ :=
  PaperLib.CubicSpline.deriv_hermiteCell_right hx y₀ y₁ m₀ m₁

/-- Exact second derivative of `hermiteCubicPanel` at `x₀` when `x₀ ≠ x₁`. -/
theorem iteratedDeriv_two_hermiteCubicPanel_left {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) (y₀ y₁ m₀ m₁ : ℝ) :
    iteratedDeriv 2 (hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁) x₀ =
      (6 * (y₁ - y₀) / (x₁ - x₀) - 4 * m₀ - 2 * m₁) / (x₁ - x₀) := by
  have hfun : hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁ =
      fun u ↦ (PaperLib.CubicSpline.hermitePoly x₀ x₁ y₀ y₁ m₀ m₁).eval u :=
    funext (PaperLib.CubicSpline.hermiteCell_eq_eval_hermitePoly hx y₀ y₁ m₀ m₁)
  rw [hfun, PaperLib.CubicSpline.iteratedDeriv_two_eval_hermitePoly_left hx]
  ring

/-- Exact second derivative of `hermiteCubicPanel` at `x₁` when `x₀ ≠ x₁`. -/
theorem iteratedDeriv_two_hermiteCubicPanel_right {x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) (y₀ y₁ m₀ m₁ : ℝ) :
    iteratedDeriv 2 (hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁) x₁ =
      (-6 * (y₁ - y₀) / (x₁ - x₀) + 2 * m₀ + 4 * m₁) / (x₁ - x₀) := by
  have hfun : hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁ =
      fun u ↦ (PaperLib.CubicSpline.hermitePoly x₀ x₁ y₀ y₁ m₀ m₁).eval u :=
    funext (PaperLib.CubicSpline.hermiteCell_eq_eval_hermitePoly hx y₀ y₁ m₀ m₁)
  rw [hfun, PaperLib.CubicSpline.iteratedDeriv_two_eval_hermitePoly_right hx]
  ring

/-- Slope stability of `hermiteCubicPanel` on `[x₀, x₁]`: changing endpoint slopes from `m₀, m₁`
to `m₀', m₁'` perturbs values on `[x₀, x₁]` by at most
`(x₁ - x₀) / 4 * max |m₀ - m₀'| |m₁ - m₁'|`. -/
theorem abs_sub_hermiteCubicPanel_of_slopes_le {x₀ x₁ : ℝ} (hx : x₀ < x₁)
    (y₀ y₁ m₀ m₁ m₀' m₁' : ℝ) {t : ℝ} (ht : t ∈ Icc x₀ x₁) :
    |hermiteCubicPanel x₀ x₁ y₀ y₁ m₀ m₁ t - hermiteCubicPanel x₀ x₁ y₀ y₁ m₀' m₁' t| ≤
      (x₁ - x₀) / 4 * max |m₀ - m₀'| |m₁ - m₁'| := by
  simp only [hermiteCubicPanel, PaperLib.CubicSpline.hermiteCell_eq_eval_hermitePoly hx.ne]
  exact PaperLib.CubicSpline.abs_eval_hermitePoly_sub_le hx y₀ y₁ m₀ m₁ m₀' m₁' ht

end HermitePanel

/-! ### 2. Piecewise Cubic Hermite Splines -/

section PiecewiseHermite

/-- Active panel index in `Fin N` for evaluating a piecewise cubic Hermite spline at `t : ℝ`
relative to `x : Fin (N + 1) → ℝ` (`1 ≤ N`). Selects the first panel `i` with `t < x i.succ`,
falling back to `⟨N - 1, _⟩` when `x ⟨N - 1, _⟩ ≤ t`. -/
noncomputable def activeCubicPanel {N : ℕ} (hN : 1 ≤ N) (x : Fin (N + 1) → ℝ) (t : ℝ) : Fin N :=
  let S := Finset.univ.filter fun i : Fin N ↦ t < x i.succ
  if hS : S.Nonempty then S.min' hS else ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩

/-- Definitional unfolding of `NumericalAnalysis.activeCubicPanel`. -/
theorem activeCubicPanel_def {N : ℕ} (hN : 1 ≤ N) (x : Fin (N + 1) → ℝ) (t : ℝ) :
    activeCubicPanel hN x t =
      let S := Finset.univ.filter fun i : Fin N ↦ t < x i.succ
      if hS : S.Nonempty then S.min' hS else ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
  rfl

/-- Piecewise cubic Hermite spline for partition `x`, nodal values `y`, and nodal slopes `m`. -/
noncomputable def piecewiseCubicHermite {N : ℕ} (x y m : Fin (N + 1) → ℝ) (t : ℝ) : ℝ :=
  if hN : 1 ≤ N then
    let i := activeCubicPanel hN x t
    hermiteCubicPanel (x i.castSucc) (x i.succ) (y i.castSucc) (y i.succ)
      (m i.castSucc) (m i.succ) t
  else y 0

/-- Definitional unfolding of `NumericalAnalysis.piecewiseCubicHermite`. -/
theorem piecewiseCubicHermite_def {N : ℕ} (x y m : Fin (N + 1) → ℝ) (t : ℝ) :
    piecewiseCubicHermite x y m t =
      if hN : 1 ≤ N then
        let i := activeCubicPanel hN x t
        hermiteCubicPanel (x i.castSucc) (x i.succ) (y i.castSucc) (y i.succ)
          (m i.castSucc) (m i.succ) t
      else y 0 := by
  rfl

private lemma activeCubicPanel_eq_of_Ico {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {i : Fin N} {t : ℝ} (ht_lt : t < x i.succ)
    (ht_ge : i.val = 0 ∨ x i.castSucc ≤ t) :
    activeCubicPanel hN x t = i := by
  classical
  let S := Finset.univ.filter fun j : Fin N ↦ t < x j.succ
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ht_lt⟩
  have hS : S.Nonempty := ⟨i, hiS⟩
  rw [activeCubicPanel_def]
  change (if hS' : S.Nonempty then S.min' hS' else _) = i
  rw [dite_eq_left_of_eq_true (eq_true hS)]
  apply le_antisymm (Finset.min'_le S i hiS)
  by_contra hlt
  push Not at hlt
  have hmin_lt : t < x (S.min' hS).succ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  rcases ht_ge with hi0 | _
  · exact absurd (Fin.lt_def.mp hlt) (by omega)
  · have hsucc_le : (S.min' hS).succ ≤ i.castSucc :=
      Fin.le_def.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; exact Fin.lt_def.mp hlt)
    linarith [hx.monotone hsucc_le]

private lemma activeCubicPanel_eq_last_of_ge {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {t : ℝ} (ht : x ⟨N - 1, by omega⟩ ≤ t) :
    activeCubicPanel hN x t = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := by
  classical
  let S := Finset.univ.filter fun j : Fin N ↦ t < x j.succ
  rw [activeCubicPanel_def]
  change (if hS' : S.Nonempty then S.min' hS' else _) = ⟨N - 1, _⟩
  split_ifs with hS
  · apply le_antisymm (Fin.le_def.mpr (by have := (S.min' hS).isLt; dsimp; omega))
    by_contra hlt
    push Not at hlt
    have hmin_lt : t < x (S.min' hS).succ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hlt_val : (S.min' hS).val < N - 1 := Fin.lt_def.mp hlt
    have hsucc_le : (S.min' hS).succ ≤ ⟨N - 1, by omega⟩ :=
      Fin.le_def.mpr (by simp only [Fin.val_succ]; omega)
    linarith [hx.monotone hsucc_le]
  · rfl

/-- On panel `[x i.castSucc, x i.succ]`, `piecewiseCubicHermite` matches `hermiteCubicPanel`. -/
theorem piecewiseCubicHermite_eq_panel {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y m : Fin (N + 1) → ℝ) (i : Fin N) {t : ℝ}
    (ht : t ∈ Icc (x i.castSucc) (x i.succ)) :
    piecewiseCubicHermite x y m t =
      hermiteCubicPanel (x i.castSucc) (x i.succ) (y i.castSucc) (y i.succ)
        (m i.castSucc) (m i.succ) t := by
  rw [piecewiseCubicHermite_def, dite_eq_left_of_eq_true (eq_true hN)]
  dsimp only
  rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
  · rw [activeCubicPanel_eq_of_Ico hN hx ht_lt (Or.inr ht.1)]
  · by_cases hi : i.val + 1 = N
    · have hi_eq : i = ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
      have hge : x ⟨N - 1, by omega⟩ ≤ x i.succ :=
        hx.monotone (Fin.le_def.mpr (by simp [Fin.val_succ]; omega))
      rw [activeCubicPanel_eq_last_of_ge hN hx hge, ← hi_eq]
    · let i' : Fin N := ⟨i.val + 1, by omega⟩
      have hcast : i'.castSucc = i.succ := Fin.ext rfl
      have ht_lt : x i.succ < x i'.succ := hx (Fin.lt_def.mpr (by simp [i']))
      rw [activeCubicPanel_eq_of_Ico hN hx ht_lt (Or.inr (le_of_eq (congrArg x hcast).symm)),
        hcast, hermiteCubicPanel_left, hermiteCubicPanel_right (hx i.castSucc_lt_succ).ne]

/-- On `(-∞, x ⟨1, _⟩]`, `piecewiseCubicHermite` matches the initial panel `0`. -/
theorem piecewiseCubicHermite_eq_panel_zero_of_le {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y m : Fin (N + 1) → ℝ) {t : ℝ} (ht : t ≤ x ⟨1, by omega⟩) :
    piecewiseCubicHermite x y m t =
      hermiteCubicPanel (x 0) (x ⟨1, by omega⟩) (y 0) (y ⟨1, by omega⟩)
        (m 0) (m ⟨1, by omega⟩) t := by
  rw [piecewiseCubicHermite_def, dite_eq_left_of_eq_true (eq_true hN)]
  dsimp only
  let i0 : Fin N := ⟨0, hN⟩
  have h0_cast : i0.castSucc = 0 := Fin.ext rfl
  have h0_succ : i0.succ = ⟨1, by omega⟩ := Fin.ext rfl
  rcases lt_or_eq_of_le ht with ht_lt | rfl
  · rw [activeCubicPanel_eq_of_Ico hN hx (i := i0) (h0_succ ▸ ht_lt) (Or.inl rfl),
      h0_cast, h0_succ]
  · by_cases hN1 : N = 1
    · subst hN1
      have hlast : activeCubicPanel (le_refl 1) x (x ⟨1, by omega⟩) = i0 :=
        activeCubicPanel_eq_last_of_ge (le_refl 1) hx (hx.monotone (by simp))
      rw [hlast, h0_cast, h0_succ]
    · let i1 : Fin N := ⟨1, by omega⟩
      have hi1_cast : i1.castSucc = ⟨1, by omega⟩ := Fin.ext rfl
      have ht_lt : x ⟨1, by omega⟩ < x i1.succ := hx (Fin.lt_def.mpr (by simp [i1]))
      rw [activeCubicPanel_eq_of_Ico hN hx ht_lt (Or.inr (le_of_eq (congrArg x hi1_cast).symm)),
        hi1_cast, hermiteCubicPanel_left,
        hermiteCubicPanel_right (hx (Fin.lt_def.mpr (by simp))).ne]

/-- On `[x ⟨N - 1, _⟩, ∞)`, `piecewiseCubicHermite` matches the final panel `N - 1`. -/
theorem piecewiseCubicHermite_eq_panel_last_of_ge {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y m : Fin (N + 1) → ℝ) {t : ℝ} (ht : x ⟨N - 1, by omega⟩ ≤ t) :
    piecewiseCubicHermite x y m t =
      hermiteCubicPanel (x ⟨N - 1, by omega⟩) (x (Fin.last N)) (y ⟨N - 1, by omega⟩)
        (y (Fin.last N)) (m ⟨N - 1, by omega⟩) (m (Fin.last N)) t := by
  rw [piecewiseCubicHermite_def, dite_eq_left_of_eq_true (eq_true hN)]
  dsimp only
  rw [activeCubicPanel_eq_last_of_ge hN hx ht]
  have hcast : (⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ : Fin N).castSucc = ⟨N - 1, by omega⟩ :=
    Fin.ext rfl
  have hsucc : (⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ : Fin N).succ = Fin.last N :=
    Fin.ext (by simp; omega)
  rw [hcast, hsucc]

/-- Nodal interpolation identity for `piecewiseCubicHermite`. -/
@[simp]
theorem piecewiseCubicHermite_node {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y m : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    piecewiseCubicHermite x y m (x k) = y k := by
  by_cases hk : k.val < N
  · let i : Fin N := ⟨k.val, hk⟩
    have hic : i.castSucc = k := Fin.ext rfl
    have hmem : x k ∈ Icc (x i.castSucc) (x i.succ) := by
      rw [← hic]; exact ⟨le_rfl, hx.monotone (Fin.le_def.mpr (by simp [Fin.val_succ]))⟩
    rw [piecewiseCubicHermite_eq_panel hN hx y m i hmem, hic, hermiteCubicPanel_left]
  · obtain rfl : k = Fin.last N := Fin.ext (by have := k.isLt; simp; omega)
    rw [piecewiseCubicHermite_eq_panel_last_of_ge hN hx y m
        (hx.monotone (Fin.le_def.mpr (by simp))),
      hermiteCubicPanel_right (hx (Fin.lt_def.mpr (by simp; omega))).ne]

/-- Locate a panel `i : Fin N` containing `t ∈ [x 0, x (Fin.last N)]`. -/
theorem exists_panel_mem_Icc {N : ℕ} (hN : 1 ≤ N) (x : Fin (N + 1) → ℝ)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last N))) :
    ∃ i : Fin N, t ∈ Icc (x i.castSucc) (x i.succ) := by
  classical
  let S := Finset.univ.filter fun i : Fin N ↦ t ≤ x i.succ
  have hS : S.Nonempty := ⟨⟨N - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    have hlast : (⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩ : Fin N).succ = Fin.last N :=
      Fin.ext (by simp; omega)
    exact hlast ▸ ht.2⟩⟩
  let i := S.min' hS
  refine ⟨i, ?_, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2⟩
  by_cases hi0 : i.val = 0
  · simpa [show i.castSucc = 0 from Fin.ext hi0] using ht.1
  · let j : Fin N := ⟨i.val - 1, by omega⟩
    have hj_not : j ∉ S := fun hm ↦ (Finset.min'_le S j hm).not_gt
      (Fin.lt_def.mpr (by dsimp [j]; omega))
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hj_not
    have hj_eq : j.succ = i.castSucc := Fin.ext (by
      simp only [Fin.val_succ, Fin.val_castSucc]; dsimp [j]; omega)
    exact hj_eq ▸ hj_not.le

private lemma piecewiseCubicHermite_eq_piecewiseHermite {n : ℕ} {x : Fin (n + 2) → ℝ}
    (hx : StrictMono x) (y m : Fin (n + 2) → ℝ) :
    piecewiseCubicHermite x y m = PaperLib.CubicSpline.piecewiseHermite x y m := by
  ext t
  by_cases ht0 : t ≤ x 1
  · rw [piecewiseCubicHermite_eq_panel_zero_of_le (by omega) hx y m ht0,
      PaperLib.CubicSpline.piecewiseHermite_eq_hermiteCell_of_le_one hx y m ht0]
    rfl
  · by_cases htN : x (Fin.last n).castSucc ≤ t
    · rw [piecewiseCubicHermite_eq_panel_last_of_ge (by omega) hx y m
          (by simpa [Fin.last] using htN),
        PaperLib.CubicSpline.piecewiseHermite_eq_hermiteCell_of_ge_last hx y m htN]
      rfl
    · push Not at ht0 htN
      have hmem : t ∈ Icc (x 0) (x (Fin.last (n + 1))) :=
        ⟨(hx Fin.zero_lt_one).le.trans ht0.le,
          htN.le.trans (hx.monotone (Fin.le_last _))⟩
      obtain ⟨i, hi⟩ := exists_panel_mem_Icc (by omega : 1 ≤ n + 1) x hmem
      rw [piecewiseCubicHermite_eq_panel (by omega) hx y m i hi,
        PaperLib.CubicSpline.piecewiseHermite_eq_hermiteCell_of_mem_Icc hx y m i hi]
      rfl

/-- Global `C^1` regularity on `ℝ` of `piecewiseCubicHermite` for any strictly increasing
partition `x` with `1 ≤ N` and any nodal values/slopes `y, m`. -/
theorem contDiff_one_piecewiseCubicHermite {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y m : Fin (N + 1) → ℝ) :
    ContDiff ℝ 1 (piecewiseCubicHermite x y m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [piecewiseCubicHermite_eq_piecewiseHermite hx]
  exact PaperLib.CubicSpline.contDiff_one_piecewiseHermite hx

/-- Derivative of `piecewiseCubicHermite` at every node `x k` equals `m k`. -/
theorem hasDerivAt_piecewiseCubicHermite_node {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y m : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    HasDerivAt (piecewiseCubicHermite x y m) (m k) (x k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [piecewiseCubicHermite_eq_piecewiseHermite hx]
  exact PaperLib.CubicSpline.hasDerivAt_piecewiseHermite_node hx y m k

end PiecewiseHermite

/-! ### 3. Tridiagonal Slope System and Strict Diagonal Dominance Maximum Principle -/

section SlopeSystem

/-- Left weight `μ_j = (x_{j+2} - x_{j+1}) / (x_{j+2} - x_j)` at interior node `j + 1`. -/
noncomputable def splineSlopeMu {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin (N - 1)) : ℝ :=
  (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩) /
    (x ⟨j.val + 2, by omega⟩ - x ⟨j.val, by omega⟩)

/-- Right weight `λ_j = (x_{j+1} - x_j) / (x_{j+2} - x_j)` at interior node `j + 1`. -/
noncomputable def splineSlopeLambda {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin (N - 1)) : ℝ :=
  (x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩) /
    (x ⟨j.val + 2, by omega⟩ - x ⟨j.val, by omega⟩)

/-- Definitional unfolding of `NumericalAnalysis.splineSlopeMu`. -/
theorem splineSlopeMu_def {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin (N - 1)) :
    splineSlopeMu x j = (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩) /
      (x ⟨j.val + 2, by omega⟩ - x ⟨j.val, by omega⟩) := by
  rfl

/-- Definitional unfolding of `NumericalAnalysis.splineSlopeLambda`. -/
theorem splineSlopeLambda_def {N : ℕ} (x : Fin (N + 1) → ℝ) (j : Fin (N - 1)) :
    splineSlopeLambda x j = (x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩) /
      (x ⟨j.val + 2, by omega⟩ - x ⟨j.val, by omega⟩) := by
  rfl

/-- Strict positivity of `splineSlopeMu` when `x` is strictly increasing. -/
theorem splineSlopeMu_pos {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (j : Fin (N - 1)) :
    0 < splineSlopeMu x j :=
  div_pos (sub_pos.mpr (hx (Fin.lt_def.mpr (by simp))))
    (sub_pos.mpr (hx (Fin.lt_def.mpr (by simp))))

/-- Strict positivity of `splineSlopeLambda` when `x` is strictly increasing. -/
theorem splineSlopeLambda_pos {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (j : Fin (N - 1)) :
    0 < splineSlopeLambda x j :=
  div_pos (sub_pos.mpr (hx (Fin.lt_def.mpr (by simp))))
    (sub_pos.mpr (hx (Fin.lt_def.mpr (by simp))))

/-- Partition of unity `μ_j + λ_j = 1` when `x` is strictly increasing. -/
@[simp, grind =]
theorem splineSlopeMu_add_splineSlopeLambda {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (j : Fin (N - 1)) :
    splineSlopeMu x j + splineSlopeLambda x j = 1 := by
  have hne : x ⟨j.val + 2, by omega⟩ - x ⟨j.val, by omega⟩ ≠ 0 :=
    (sub_pos.mpr (hx (Fin.lt_def.mpr (by simp)))).ne'
  rw [splineSlopeMu_def, splineSlopeLambda_def, ← add_div]; field_simp [hne]; ring

/-- Extend interior slopes `mInt : Fin (N - 1) → ℝ` with clamped boundary slopes `df₀, dfN` to all
`N + 1` nodes `Fin (N + 1)`. -/
def extendSlopes {N : ℕ} (df₀ dfN : ℝ) (mInt : Fin (N - 1) → ℝ) (k : Fin (N + 1)) : ℝ :=
  if hk0 : k.val = 0 then df₀ else if hkN : k.val = N then dfN else mInt ⟨k.val - 1, by omega⟩

/-- Definitional unfolding of `NumericalAnalysis.extendSlopes`. -/
theorem extendSlopes_def {N : ℕ} (df₀ dfN : ℝ) (mInt : Fin (N - 1) → ℝ) (k : Fin (N + 1)) :
    extendSlopes df₀ dfN mInt k =
      if hk0 : k.val = 0 then df₀ else if hkN : k.val =
        N then dfN else mInt ⟨k.val - 1, by omega⟩ := by
  rfl

/-- Left endpoint entry of `NumericalAnalysis.extendSlopes`. -/
@[simp, grind =]
theorem extendSlopes_zero {N : ℕ} (df₀ dfN : ℝ) (mInt : Fin (N - 1) → ℝ) :
    extendSlopes df₀ dfN mInt 0 = df₀ := by simp [extendSlopes_def]

/-- Right endpoint entry of `NumericalAnalysis.extendSlopes`. -/
@[simp, grind =]
theorem extendSlopes_last {N : ℕ} (hN : 1 ≤ N) (df₀ dfN : ℝ) (mInt : Fin (N - 1) → ℝ) :
    extendSlopes df₀ dfN mInt (Fin.last N) = dfN := by
  have h0 : N ≠ 0 := by omega
  simp [extendSlopes_def, h0]

/-- Interior entry of `NumericalAnalysis.extendSlopes`. -/
@[simp, grind =]
theorem extendSlopes_interior {N : ℕ} (df₀ dfN : ℝ) (mInt : Fin (N - 1) → ℝ) (j : Fin (N - 1)) :
    extendSlopes df₀ dfN mInt ⟨j.val + 1, by omega⟩ = mInt j := by
  have hN : j.val + 1 ≠ N := by omega
  simp [extendSlopes_def, hN]

private lemma extendSlopes_split {N : ℕ} (df₀ dfN : ℝ) (mInt : Fin (N - 1) → ℝ)
    (k : Fin (N + 1)) :
    extendSlopes df₀ dfN mInt k =
      extendSlopes 0 0 mInt k + extendSlopes df₀ dfN (0 : Fin (N - 1) → ℝ) k := by
  simp only [extendSlopes_def]; split_ifs <;> simp

private lemma extendSlopes_zero_add {N : ℕ} (u v : Fin (N - 1) → ℝ) (k : Fin (N + 1)) :
    extendSlopes 0 0 (u + v) k = extendSlopes 0 0 u k + extendSlopes 0 0 v k := by
  simp only [extendSlopes_def, Pi.add_apply]; split_ifs <;> simp

private lemma extendSlopes_zero_smul {N : ℕ} (c : ℝ) (u : Fin (N - 1) → ℝ) (k : Fin (N + 1)) :
    extendSlopes 0 0 (c • u) k = c * extendSlopes 0 0 u k := by
  simp only [extendSlopes_def, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

/-- Tridiagonal linear operator on interior nodal slopes `Fin (N - 1) → ℝ` enforcing `C^2`
continuity of a clamped cubic spline at every interior knot. -/
noncomputable def splineSlopeOperator {N : ℕ} (x : Fin (N + 1) → ℝ) :
    (Fin (N - 1) → ℝ) →ₗ[ℝ] (Fin (N - 1) → ℝ) where
  toFun mInt j :=
    splineSlopeMu x j * extendSlopes 0 0 mInt ⟨j.val, by omega⟩ +
      2 * mInt j +
      splineSlopeLambda x j * extendSlopes 0 0 mInt ⟨j.val + 2, by omega⟩
  map_add' u v := by ext j; simp only [Pi.add_apply, extendSlopes_zero_add]; ring
  map_smul' c u := by
    ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, extendSlopes_zero_smul]; ring

/-- Componentwise expansion of `NumericalAnalysis.splineSlopeOperator`. -/
@[simp, grind =]
theorem splineSlopeOperator_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (mInt : Fin (N - 1) → ℝ)
    (j : Fin (N - 1)) :
    splineSlopeOperator x mInt j =
      splineSlopeMu x j * extendSlopes 0 0 mInt ⟨j.val, by omega⟩ +
        2 * mInt j +
        splineSlopeLambda x j * extendSlopes 0 0 mInt ⟨j.val + 2, by omega⟩ := by
  rfl

/-- Right-hand side of the clamped cubic spline slope system for partition `x`, nodal values `y`,
and boundary derivatives `df₀, dfN`. -/
noncomputable def splineSlopeRHS {N : ℕ} (x y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) :
    Fin (N - 1) → ℝ := fun j ↦
  3 * splineSlopeMu x j * ((y ⟨j.val + 1, by omega⟩ - y ⟨j.val, by omega⟩) /
      (x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩)) +
    3 * splineSlopeLambda x j * ((y ⟨j.val + 2, by omega⟩ - y ⟨j.val + 1, by omega⟩) /
      (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩)) -
    (splineSlopeMu x j * extendSlopes df₀ dfN (0 : Fin (N - 1) → ℝ) ⟨j.val, by omega⟩ +
      splineSlopeLambda x j * extendSlopes df₀ dfN (0 : Fin (N - 1) → ℝ) ⟨j.val + 2, by omega⟩)

/-- Componentwise expansion of `NumericalAnalysis.splineSlopeRHS`. -/
@[simp, grind =]
theorem splineSlopeRHS_apply {N : ℕ} (x y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) (j : Fin (N - 1)) :
    splineSlopeRHS x y df₀ dfN j =
      3 * splineSlopeMu x j * ((y ⟨j.val + 1, by omega⟩ - y ⟨j.val, by omega⟩) /
          (x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩)) +
        3 * splineSlopeLambda x j * ((y ⟨j.val + 2, by omega⟩ - y ⟨j.val + 1, by omega⟩) /
          (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩)) -
        (splineSlopeMu x j * extendSlopes df₀ dfN (0 : Fin (N - 1) → ℝ) ⟨j.val, by omega⟩ +
          splineSlopeLambda x j *
            extendSlopes df₀ dfN (0 : Fin (N - 1) → ℝ) ⟨j.val + 2, by omega⟩) := by
  rfl

private lemma splineSlopeMu_eq_splineLambda {m : ℕ} (x : Fin (m + 2) → ℝ) (r : Fin m) :
    splineSlopeMu x r = _root_.CubicSpline.splineLambda x r := by
  rw [splineSlopeMu_def, _root_.CubicSpline.splineLambda_def, _root_.CubicSpline.splineStep_def,
    _root_.CubicSpline.splineStep_def]
  have hr : (x r.succ.succ - x r.succ.castSucc) /
      ((x r.succ.castSucc - x r.castSucc.castSucc) + (x r.succ.succ - x r.succ.castSucc)) =
      (x ⟨r.val + 2, by omega⟩ - x ⟨r.val + 1, by omega⟩) /
        (x ⟨r.val + 2, by omega⟩ - x ⟨r.val, by omega⟩) := by
    have h1 : r.succ.succ = ⟨r.val + 2, by omega⟩ := Fin.ext rfl
    have h2 : r.succ.castSucc = ⟨r.val + 1, by omega⟩ := Fin.ext rfl
    have h3 : r.castSucc.castSucc = ⟨r.val, by omega⟩ := Fin.ext rfl
    rw [h1, h2, h3]; ring_nf
  exact hr.symm

private lemma splineSlopeLambda_eq_splineMu {m : ℕ} (x : Fin (m + 2) → ℝ) (r : Fin m) :
    splineSlopeLambda x r = _root_.CubicSpline.splineMu x r := by
  rw [splineSlopeLambda_def, _root_.CubicSpline.splineMu_def, _root_.CubicSpline.splineStep_def,
    _root_.CubicSpline.splineStep_def]
  have hr : (x r.succ.castSucc - x r.castSucc.castSucc) /
      ((x r.succ.castSucc - x r.castSucc.castSucc) + (x r.succ.succ - x r.succ.castSucc)) =
      (x ⟨r.val + 1, by omega⟩ - x ⟨r.val, by omega⟩) /
        (x ⟨r.val + 2, by omega⟩ - x ⟨r.val, by omega⟩) := by
    have h1 : r.succ.succ = ⟨r.val + 2, by omega⟩ := Fin.ext rfl
    have h2 : r.succ.castSucc = ⟨r.val + 1, by omega⟩ := Fin.ext rfl
    have h3 : r.castSucc.castSucc = ⟨r.val, by omega⟩ := Fin.ext rfl
    rw [h1, h2, h3]; ring_nf
  exact hr.symm

private lemma splineSlopeOperator_eq_splineMatrix_mulVec {m : ℕ} (x : Fin (m + 2) → ℝ)
    (e : Fin m → ℝ) :
    splineSlopeOperator x e = _root_.CubicSpline.splineMatrix x *ᵥ e := by
  ext r
  rw [_root_.CubicSpline.splineMatrix_def, _root_.CubicSpline.kershawMatrix_mulVec,
    splineSlopeOperator_apply, splineSlopeMu_eq_splineLambda, splineSlopeLambda_eq_splineMu]
  have hL : extendSlopes (N := m + 1) 0 0 e ⟨r.val, by omega⟩ =
      if h0 : 0 < r.val then e ⟨r.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt h0 Nat.zero_lt_one)
        (Nat.le_of_lt r.isLt)⟩ else 0 := by
    simp only [extendSlopes_def]
    split_ifs <;> first | rfl | omega
  have hR : extendSlopes (N := m + 1) 0 0 e ⟨r.val + 2, by omega⟩ =
      if hr1 : r.val + 1 < m then e ⟨r.val + 1, hr1⟩ else 0 := by
    by_cases hr1 : r.val + 1 < m
    · simpa [hr1] using extendSlopes_interior (N := m + 1) 0 0 e ⟨r.val + 1, hr1⟩
    · have hlast : (⟨r.val + 2, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
        Fin.ext (by dsimp; have := r.isLt; omega)
      simp [hr1, hlast, extendSlopes_last (N := m + 1) (by omega)]
  rw [hL, hR]
  split_ifs <;> simp

private lemma splineSlopeRHS_eq_splineRhs {m : ℕ} (x y : Fin (m + 2) → ℝ) (df₀ dfN : ℝ) :
    splineSlopeRHS x y df₀ dfN = _root_.CubicSpline.splineRhs x y df₀ dfN := by
  ext r
  rw [splineSlopeRHS_apply, _root_.CubicSpline.splineRhs_def, splineSlopeMu_eq_splineLambda,
    splineSlopeLambda_eq_splineMu, _root_.CubicSpline.splineSecant_def,
    _root_.CubicSpline.splineSecant_def, _root_.CubicSpline.splineStep_def,
    _root_.CubicSpline.splineStep_def]
  have h1 : (⟨r.val + 2, by omega⟩ : Fin (m + 2)) = r.succ.succ := Fin.ext rfl
  have h2 : (⟨r.val + 1, by omega⟩ : Fin (m + 2)) = r.succ.castSucc := Fin.ext rfl
  have h2' : (⟨r.val + 1, by omega⟩ : Fin (m + 2)) = r.castSucc.succ := Fin.ext (by simp)
  have h3 : (⟨r.val, by omega⟩ : Fin (m + 2)) = r.castSucc.castSucc := Fin.ext rfl
  have hL : extendSlopes (N := m + 1) df₀ dfN (0 : Fin m → ℝ) ⟨r.val, by omega⟩ =
      if r.val = 0 then df₀ else 0 := by
    by_cases hr0 : r.val = 0
    · simp [hr0, extendSlopes_def]
    · have hint : (⟨r.val, by omega⟩ : Fin (m + 2)) = ⟨(r.val - 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa [hr0, hint] using extendSlopes_interior (N := m + 1) df₀ dfN (0 : Fin m → ℝ)
        ⟨r.val - 1, by have := r.isLt; omega⟩
  have hR : extendSlopes (N := m + 1) df₀ dfN (0 : Fin m → ℝ) ⟨r.val + 2, by omega⟩ =
      if r.val + 1 = m then dfN else 0 := by
    by_cases hrN : r.val + 1 = m
    · have hlast : (⟨r.val + 2, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) :=
        Fin.ext (by dsimp; omega)
      simp [hrN, hlast, extendSlopes_last (N := m + 1) (by omega)]
    · have hr1 : r.val + 1 < m := by have := r.isLt; omega
      simpa [hrN] using
        extendSlopes_interior (N := m + 1) df₀ dfN (0 : Fin m → ℝ) ⟨r.val + 1, hr1⟩
  rw [hL, hR, ← h1, ← h2']
  simp only [← h2, ← h3]
  split_ifs <;> ring

private lemma extendSlopes_eq_splineDerivs {m : ℕ} (x y : Fin (m + 2) → ℝ) (df₀ dfN : ℝ) :
    extendSlopes (N := m + 1) df₀ dfN (_root_.CubicSpline.splineInteriorDerivs x y df₀ dfN) =
      _root_.CubicSpline.splineDerivs x y df₀ dfN := by
  ext k
  refine Fin.cases ?_ (Fin.lastCases ?_ fun r ↦ ?_) k
  · simp
  · rw [Fin.succ_last, extendSlopes_last (by omega), _root_.CubicSpline.splineDerivs_last]
  · rw [_root_.CubicSpline.splineDerivs_castSucc_succ]
    have hk : r.castSucc.succ = ⟨r.val + 1, by omega⟩ := Fin.ext (by simp)
    rw [hk, extendSlopes_interior]

/-- Equivalence between `splineSlopeOperator x mInt = splineSlopeRHS x y df₀ dfN` and matching of
left and right panel second derivatives at every interior knot. -/
theorem splineSlopeOperator_eq_splineSlopeRHS_iff {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) (mInt : Fin (N - 1) → ℝ) :
    splineSlopeOperator x mInt = splineSlopeRHS x y df₀ dfN ↔
      ∀ j : Fin (N - 1),
        let m := extendSlopes df₀ dfN mInt
        (hermiteCubicPanelPoly (x ⟨j.val, by omega⟩) (x ⟨j.val + 1, by omega⟩)
          (y ⟨j.val, by omega⟩) (y ⟨j.val + 1, by omega⟩)
          (m ⟨j.val, by omega⟩) (m ⟨j.val + 1, by omega⟩)).derivative.derivative.eval
            (x ⟨j.val + 1, by omega⟩) =
        (hermiteCubicPanelPoly (x ⟨j.val + 1, by omega⟩) (x ⟨j.val + 2, by omega⟩)
          (y ⟨j.val + 1, by omega⟩) (y ⟨j.val + 2, by omega⟩)
          (m ⟨j.val + 1, by omega⟩) (m ⟨j.val + 2, by omega⟩)).derivative.derivative.eval
            (x ⟨j.val + 1, by omega⟩) := by
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  dsimp only
  have h1 : x ⟨j.val, by omega⟩ ≠ x ⟨j.val + 1, by omega⟩ := (hx (Fin.lt_def.mpr (by simp))).ne
  have h2 : x ⟨j.val + 1, by omega⟩ ≠ x ⟨j.val + 2, by omega⟩ := (hx (Fin.lt_def.mpr (by simp))).ne
  have hL_pos : 0 < x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩ :=
    sub_pos.mpr (hx (Fin.lt_def.mpr (by simp)))
  have hR_pos : 0 < x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩ :=
    sub_pos.mpr (hx (Fin.lt_def.mpr (by simp)))
  have hT_pos : 0 < x ⟨j.val + 2, by omega⟩ - x ⟨j.val, by omega⟩ := by linarith
  rw [eval_secondDerivative_hermiteCubicPanelPoly_right h1,
    eval_secondDerivative_hermiteCubicPanelPoly_left h2]
  simp only [splineSlopeOperator_apply, splineSlopeRHS_apply, splineSlopeMu_def,
    splineSlopeLambda_def, extendSlopes_split df₀ dfN mInt ⟨j.val, by omega⟩,
    extendSlopes_interior df₀ dfN mInt j, extendSlopes_split df₀ dfN mInt ⟨j.val + 2, by omega⟩]
  constructor
  · intro heq
    have hmul := congrArg (fun z ↦ 2 * ((x ⟨j.val + 2, by omega⟩ - x ⟨j.val, by omega⟩) /
      ((x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩) *
        (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩))) * z) heq
    field_simp [hL_pos.ne', hR_pos.ne', hT_pos.ne'] at hmul ⊢; linarith
  · intro heq
    have hmul := congrArg (fun z ↦ ((x ⟨j.val + 1, by omega⟩ - x ⟨j.val, by omega⟩) *
      (x ⟨j.val + 2, by omega⟩ - x ⟨j.val + 1, by omega⟩)) /
      (2 * (x ⟨j.val + 2, by omega⟩ - x ⟨j.val, by omega⟩)) * z) heq
    field_simp [hL_pos.ne', hR_pos.ne', hT_pos.ne'] at hmul ⊢; linarith

/-- Strict diagonal dominance maximum principle (componentwise existence form): every entry `|e j|`
is bounded by some entry `|(splineSlopeOperator x e) k|`. -/
theorem exists_abs_le_splineSlopeOperator {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (e : Fin (N - 1) → ℝ) (j : Fin (N - 1)) :
    ∃ k : Fin (N - 1), |e j| ≤ |(splineSlopeOperator x e) k| := by
  have hN0 : N ≠ 0 := by intro h0; subst h0; exact Fin.elim0 j
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (_root_.CubicSpline.isUnit_splineMatrix hx)
  have he_eq : e = (_root_.CubicSpline.splineMatrix x)⁻¹ *ᵥ splineSlopeOperator x e := by
    rw [splineSlopeOperator_eq_splineMatrix_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hnorm : ‖e‖ ≤ ‖splineSlopeOperator x e‖ := by
    calc ‖e‖ = ‖(_root_.CubicSpline.splineMatrix x)⁻¹ *ᵥ splineSlopeOperator x e‖ :=
          congrArg (‖·‖) he_eq
      _ ≤ ‖splineSlopeOperator x e‖ :=
          _root_.CubicSpline.norm_inv_splineMatrix_mulVec_le hx (splineSlopeOperator x e)
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' ⟨j, Finset.mem_univ j⟩
    (fun i : Fin n ↦ |(splineSlopeOperator x e) i|)
  refine ⟨k, ?_⟩
  have hj : |e j| ≤ ‖e‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm e j
  have hsup : ‖splineSlopeOperator x e‖ ≤ |(splineSlopeOperator x e) k| :=
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
      simpa [Real.norm_eq_abs, ← hk] using
        Finset.le_sup' (fun i : Fin n ↦ |(splineSlopeOperator x e) i|) (Finset.mem_univ i)
  exact hj.trans (hnorm.trans hsup)

/-- Maximum-norm diagonal dominance estimate for `splineSlopeOperator`. -/
theorem abs_le_max_splineSlopeOperator {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (e : Fin (N - 1) → ℝ) (j : Fin (N - 1)) :
    |e j| ≤ Finset.univ.sup' ⟨j, Finset.mem_univ j⟩ (fun k ↦ |(splineSlopeOperator x e) k|) :=
  let ⟨k, hk⟩ := exists_abs_le_splineSlopeOperator hx e j
  hk.trans (Finset.le_sup' (fun k ↦ |(splineSlopeOperator x e) k|) (Finset.mem_univ k))

/-- If every entry of `splineSlopeOperator x e` is bounded by `M`, then every entry of `e` is
bounded by `M`. -/
theorem abs_le_of_forall_abs_splineSlopeOperator_le {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (e : Fin (N - 1) → ℝ) {M : ℝ}
    (hM : ∀ k : Fin (N - 1), |(splineSlopeOperator x e) k| ≤ M) (j : Fin (N - 1)) :
    |e j| ≤ M :=
  let ⟨k, hk⟩ := exists_abs_le_splineSlopeOperator hx e j
  hk.trans (hM k)

/-- Injectivity of `splineSlopeOperator x` whenever `x` is strictly increasing. -/
theorem injective_splineSlopeOperator {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) :
    Function.Injective (splineSlopeOperator x) := by
  rw [injective_iff_map_eq_zero]
  intro e he; ext j
  exact abs_nonpos_iff.mp
    (abs_le_of_forall_abs_splineSlopeOperator_le hx e (M := 0) (fun k ↦ by rw [he]; simp) j)

/-- Bijectivity of `splineSlopeOperator x` on `Fin (N - 1) → ℝ` whenever `x` is strictly
increasing. -/
theorem bijective_splineSlopeOperator {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) :
    Function.Bijective (splineSlopeOperator x) :=
  ⟨injective_splineSlopeOperator hx,
    LinearMap.injective_iff_surjective.mp (injective_splineSlopeOperator hx)⟩

/-- Unique solvability of the clamped cubic spline interior slope system. -/
theorem existsUnique_splineSlopes {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) :
    ∃! mInt : Fin (N - 1) → ℝ, splineSlopeOperator x mInt = splineSlopeRHS x y df₀ dfN :=
  (bijective_splineSlopeOperator hx).existsUnique (splineSlopeRHS x y df₀ dfN)

/-- Canonical interior nodal slopes of the clamped cubic spline (returning `0` if `x` is not
strictly increasing). -/
noncomputable def splineSlopes {N : ℕ} (x y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) :
    Fin (N - 1) → ℝ :=
  if _ : StrictMono x then
    if hN : 1 ≤ N then
      _root_.CubicSpline.splineInteriorDerivs (m := N - 1)
        (fun k ↦ x (k.cast (by omega))) (fun k ↦ y (k.cast (by omega))) df₀ dfN
    else 0
  else 0

/-- `splineSlopes` solves `splineSlopeOperator x mInt = splineSlopeRHS x y df₀ dfN`. -/
theorem splineSlopeOperator_splineSlopes {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) :
    splineSlopeOperator x (splineSlopes x y df₀ dfN) = splineSlopeRHS x y df₀ dfN := by
  by_cases hN : 1 ≤ N
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hsp : splineSlopes x y df₀ dfN = _root_.CubicSpline.splineInteriorDerivs x y df₀ dfN := by
      simp [splineSlopes, hx]
    rw [hsp, splineSlopeOperator_eq_splineMatrix_mulVec, splineSlopeRHS_eq_splineRhs]
    exact _root_.CubicSpline.splineMatrix_mulVec_splineInteriorDerivs hx y df₀ dfN
  · ext j; exact absurd j.isLt (by omega)

/-- Any solution to `splineSlopeOperator x mInt = splineSlopeRHS x y df₀ dfN` equals
`splineSlopes`. -/
theorem eq_splineSlopes_of_splineSlopeOperator_eq {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {y : Fin (N + 1) → ℝ} {df₀ dfN : ℝ} {mInt : Fin (N - 1) → ℝ}
    (hm : splineSlopeOperator x mInt = splineSlopeRHS x y df₀ dfN) :
    mInt = splineSlopes x y df₀ dfN :=
  injective_splineSlopeOperator hx (hm.trans (splineSlopeOperator_splineSlopes hx y df₀ dfN).symm)

/-- The `C^2` clamped cubic spline interpolating `(x k, y k)` with endpoint derivatives `df₀, dfN`.
-/
noncomputable def clampedCubicSpline {N : ℕ} (x y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) : ℝ → ℝ :=
  piecewiseCubicHermite x y (extendSlopes df₀ dfN (splineSlopes x y df₀ dfN))

/-- Definitional unfolding of `NumericalAnalysis.clampedCubicSpline`. -/
theorem clampedCubicSpline_def {N : ℕ} (x y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) :
    clampedCubicSpline x y df₀ dfN =
      piecewiseCubicHermite x y (extendSlopes df₀ dfN (splineSlopes x y df₀ dfN)) := by
  rfl

/-- The `C^2` clamped cubic spline interpolating a function `f : ℝ → ℝ` at nodes `x` with clamped
endpoint derivatives `deriv f (x 0)` and `deriv f (x (Fin.last N))`. -/
noncomputable def clampedCubicSplineFn {N : ℕ} (x : Fin (N + 1) → ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  clampedCubicSpline x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N)))

/-- Definitional unfolding of `NumericalAnalysis.clampedCubicSplineFn`. -/
theorem clampedCubicSplineFn_def {N : ℕ} (x : Fin (N + 1) → ℝ) (f : ℝ → ℝ) :
    clampedCubicSplineFn x f =
      clampedCubicSpline x (f ∘ x) (deriv f (x 0)) (deriv f (x (Fin.last N))) := by
  rfl

/-- Nodal value interpolation for `NumericalAnalysis.clampedCubicSpline`. -/
@[simp]
theorem clampedCubicSpline_node {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) (k : Fin (N + 1)) :
    clampedCubicSpline x y df₀ dfN (x k) = y k :=
  piecewiseCubicHermite_node hN hx y _ k

/-- Nodal value interpolation for `NumericalAnalysis.clampedCubicSplineFn`. -/
@[simp]
theorem clampedCubicSplineFn_node {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (f : ℝ → ℝ) (k : Fin (N + 1)) :
    clampedCubicSplineFn x f (x k) = f (x k) :=
  clampedCubicSpline_node hN hx (f ∘ x) _ _ k

end SlopeSystem

/-! ### 4. Verification of `IsClampedCubicSplineOn`, Uniqueness, and Cubic Exactness -/

section ClampedCubicSplineProperties

/-- Predicate characterizing a `C^2` clamped cubic spline interpolant on `[x 0, x (Fin.last N)]`
with nodal values `y` and endpoint derivatives `df₀, dfN`. -/
@[expose]
def IsClampedCubicSplineOn {N : ℕ} (x y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) (s : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 s (Icc (x 0) (x (Fin.last N))) ∧
    (∀ i : Fin N, ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
      ∀ t ∈ Icc (x i.castSucc) (x i.succ), s t = p.eval t) ∧
    (∀ k : Fin (N + 1), s (x k) = y k) ∧
    HasDerivWithinAt s df₀ (Icc (x 0) (x (Fin.last N))) (x 0) ∧
    HasDerivWithinAt s dfN (Icc (x 0) (x (Fin.last N))) (x (Fin.last N))

/-- Definitional unfolding of `NumericalAnalysis.IsClampedCubicSplineOn`. -/
theorem isClampedCubicSplineOn_def {N : ℕ} (x y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) (s : ℝ → ℝ) :
    IsClampedCubicSplineOn x y df₀ dfN s =
      (ContDiffOn ℝ 2 s (Icc (x 0) (x (Fin.last N))) ∧
        (∀ i : Fin N, ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
          ∀ t ∈ Icc (x i.castSucc) (x i.succ), s t = p.eval t) ∧
        (∀ k : Fin (N + 1), s (x k) = y k) ∧
        HasDerivWithinAt s df₀ (Icc (x 0) (x (Fin.last N))) (x 0) ∧
        HasDerivWithinAt s dfN (Icc (x 0) (x (Fin.last N))) (x (Fin.last N))) :=
  rfl

private lemma clampedCubicSpline_eq_clampedSpline {m : ℕ} {x : Fin (m + 2) → ℝ}
    (hx : StrictMono x) (y : Fin (m + 2) → ℝ) (df₀ dfN : ℝ) :
    clampedCubicSpline x y df₀ dfN = _root_.CubicSpline.clampedSpline x y df₀ dfN := by
  have hsp : splineSlopes x y df₀ dfN = _root_.CubicSpline.splineInteriorDerivs x y df₀ dfN := by
    simp [splineSlopes, hx]
  rw [clampedCubicSpline_def, hsp, extendSlopes_eq_splineDerivs x y df₀ dfN,
    piecewiseCubicHermite_eq_piecewiseHermite hx, _root_.CubicSpline.clampedSpline_def]

/-- `clampedCubicSpline x y df₀ dfN` is globally `C^2` on all of `ℝ` for `1 ≤ N` and strictly
increasing `x`. -/
theorem contDiff_two_clampedCubicSpline {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) :
    ContDiff ℝ 2 (clampedCubicSpline x y df₀ dfN) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rw [clampedCubicSpline_eq_clampedSpline hx]
  exact _root_.CubicSpline.contDiff_two_clampedSpline hx y df₀ dfN

/-- Existence verification: `clampedCubicSpline x y df₀ dfN` satisfies `IsClampedCubicSplineOn`.
-/
theorem isClampedCubicSplineOn_clampedCubicSpline {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (y : Fin (N + 1) → ℝ) (df₀ dfN : ℝ) :
    IsClampedCubicSplineOn x y df₀ dfN (clampedCubicSpline x y df₀ dfN) := by
  let m := extendSlopes df₀ dfN (splineSlopes x y df₀ dfN)
  refine ⟨(contDiff_two_clampedCubicSpline hN hx y df₀ dfN).contDiffOn, ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ ⟨hermiteCubicPanelPoly (x i.castSucc) (x i.succ) (y i.castSucc) (y i.succ)
        (m i.castSucc) (m i.succ), natDegree_hermiteCubicPanelPoly_le .., fun t ht ↦ by
      rw [← hermiteCubicPanel_def]
      exact piecewiseCubicHermite_eq_panel hN hx y m i ht⟩
  · exact clampedCubicSpline_node hN hx y df₀ dfN
  · simpa [m, clampedCubicSpline_def] using
      (hasDerivAt_piecewiseCubicHermite_node hN hx y m 0).hasDerivWithinAt
  · simpa [m, clampedCubicSpline_def, extendSlopes_last hN] using
      (hasDerivAt_piecewiseCubicHermite_node hN hx y m (Fin.last N)).hasDerivWithinAt

/-- Uniqueness of clamped cubic splines: every `s` satisfying `IsClampedCubicSplineOn x y df₀ dfN`
agrees with `clampedCubicSpline x y df₀ dfN` on `[x 0, x (Fin.last N)]`. -/
theorem eqOn_of_isClampedCubicSplineOn {N : ℕ} (hN : 1 ≤ N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {y : Fin (N + 1) → ℝ} {df₀ dfN : ℝ} {s : ℝ → ℝ}
    (hs : IsClampedCubicSplineOn x y df₀ dfN s) :
    EqOn s (clampedCubicSpline x y df₀ dfN) (Icc (x 0) (x (Fin.last N))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  rcases hs with ⟨hsC2, hspoly, hsnode, hsd0, hsdN⟩
  let I := Icc (x 0) (x (Fin.last (m + 1)))
  have hx0N : x 0 < x (Fin.last (m + 1)) := hx (Fin.lt_def.mpr (by simp))
  have hIuniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hx0N
  let d : Fin (m + 2) → ℝ := fun k ↦ derivWithin s I (x k)
  have hd0 : d 0 = df₀ := hsd0.derivWithin (hIuniq (x 0) (left_mem_Icc.mpr hx0N.le))
  have hdN : d (Fin.last (m + 1)) = dfN :=
    hsdN.derivWithin (hIuniq (x (Fin.last (m + 1))) (right_mem_Icc.mpr hx0N.le))
  have heq : EqOn s (PaperLib.CubicSpline.piecewiseHermite x y d) I :=
    PaperLib.CubicSpline.eqOn_piecewiseHermite_of_contDiffOn_one hx (hsC2.of_le (by norm_num))
      hspoly hsnode (fun _ ↦ rfl)
  have hcd2 : ContDiffOn ℝ 2 (PaperLib.CubicSpline.piecewiseHermite x y d) I :=
    hsC2.congr heq.symm
  rw [clampedCubicSpline_eq_clampedSpline hx,
    ← _root_.CubicSpline.piecewiseHermite_eq_clampedSpline_of_contDiffOn_two hx hd0 hdN hcd2]
  exact heq

/-- Exactness on cubics: for any polynomial `p` of degree at most `3`, `clampedCubicSplineFn x
(fun t ↦ p.eval t)` agrees with `p.eval` on `[x 0, x (Fin.last N)]`. -/
theorem clampedCubicSplineFn_eqOn_of_natDegree_le_three {N : ℕ} (hN : 1 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : StrictMono x) {p : ℝ[X]} (hp : p.natDegree ≤ 3) :
    EqOn (clampedCubicSplineFn x (fun t ↦ p.eval t)) (fun t ↦ p.eval t)
      (Icc (x 0) (x (Fin.last N))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  intro t _
  rw [clampedCubicSplineFn_def, clampedCubicSpline_eq_clampedSpline hx]
  have hd0 : deriv (fun u ↦ p.eval u) (x 0) = p.derivative.eval (x 0) :=
    (p.hasDerivAt (x 0)).deriv
  have hdN : deriv (fun u ↦ p.eval u) (x (Fin.last (m + 1))) =
      p.derivative.eval (x (Fin.last (m + 1))) := (p.hasDerivAt _).deriv
  change _root_.CubicSpline.clampedSpline x (fun i ↦ p.eval (x i)) _ _ t = p.eval t
  rw [hd0, hdN]
  exact _root_.CubicSpline.clampedSpline_eq_eval_of_natDegree_le_three hx hp t

end ClampedCubicSplineProperties

end NumericalAnalysis
