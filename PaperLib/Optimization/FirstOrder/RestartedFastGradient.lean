/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Analysis.Variational.InfimalConvolution
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quadratic Growth, Least Squares, and Restarted Fast Gradient Method (R-FGM)

Reusable first-order quadratic growth theory on real normed and Hilbert spaces, smoothness and
Hoffman-driven quadratic growth for convex linear least-squares objectives (including Euclidean
box-constrained matrix least squares and compact convex polyhedra), and the Restarted Fast Gradient
Method (R-FGM) of Necoara, Nesterov, and Glineur with explicit linear convergence rate `exp (-2 k)`,
proved under standard Lean axioms.

## Main declarations

* `PaperLib.Optimization.HasQuadraticGrowthOn`, `PaperLib.Optimization.hasQuadraticGrowthOn_def`,
  `PaperLib.Optimization.hasQuadraticGrowthOn_iff`,
  `PaperLib.Optimization.HasQuadraticGrowthOn.pos`,
  `PaperLib.Optimization.HasQuadraticGrowthOn.nonempty`,
  `PaperLib.Optimization.HasQuadraticGrowthOn.convex`,
  `PaperLib.Optimization.HasQuadraticGrowthOn.isClosed`,
  `PaperLib.Optimization.HasQuadraticGrowthOn.exists_isMinOn`,
  `PaperLib.Optimization.HasQuadraticGrowthOn.mono`,
  `PaperLib.Optimization.HasQuadraticGrowthOn.congr`: quadratic growth condition on a nonempty
  closed convex set `X`.
* `PaperLib.Optimization.leastSquaresObj`, `PaperLib.Optimization.leastSquaresObj_def`,
  `PaperLib.Optimization.leastSquaresObj_apply`, `PaperLib.Optimization.leastSquaresObj_nonneg`,
  `PaperLib.Optimization.continuous_leastSquaresObj`,
  `PaperLib.Optimization.convexOn_leastSquaresObj`,
  `PaperLib.Optimization.hasLipschitzGrad_leastSquaresObj`,
  `PaperLib.Optimization.hasQuadraticGrowthOn_leastSquaresObj_of_hoffman`,
  `PaperLib.Optimization.exists_hasQuadraticGrowthOn_leastSquaresObj_polyhedron`,
  `PaperLib.Optimization.hasLipschitzGrad_matrixLeastSquares`,
  `PaperLib.Optimization.hasQuadraticGrowthOn_matrixLeastSquares_box`,
  `PaperLib.Optimization.exists_hasQuadraticGrowthOn_matrixLeastSquares_box`: smooth convex
  least-squares objectives, `‖A‖ ^ 2`-Lipschitz gradient, and Hoffman-based quadratic growth.
* `PaperLib.Optimization.rfgmRestartSteps`, `PaperLib.Optimization.rfgmRestartSteps_def`,
  `PaperLib.Optimization.rfgmRestartSteps_pos`, `PaperLib.Optimization.le_rfgmRestartSteps`,
  `PaperLib.Optimization.rfgmEpoch`, `PaperLib.Optimization.rfgmEpoch_def`,
  `PaperLib.Optimization.rfgmEpoch_zero`, `PaperLib.Optimization.restartedFGM`,
  `PaperLib.Optimization.restartedFGM_def`, `PaperLib.Optimization.restartedFGM_zero`,
  `PaperLib.Optimization.restartedFGM_succ`, `PaperLib.Optimization.rfgmEpoch_mem`,
  `PaperLib.Optimization.restartedFGM_mem`,
  `PaperLib.Optimization.rfgmEpoch_sub_le_two_mul_div_sq`,
  `PaperLib.Optimization.rfgmEpoch_sub_le`, `PaperLib.Optimization.restartedFGM_sub_le`: R-FGM
  restart schedule `⌈2 e √(L / μ)⌉`, single FISTA epoch, iterated restarted trajectory,
  feasibility invariance, `O(L / K^2)` epoch rate, and linear convergence `exp (-2 k)`.

## References

* I. Necoara, Yu. Nesterov, and F. Glineur, *Linear convergence of first order methods for
  non-strongly convex optimization*, Math. Program. **175** (2019), 69–107,
  `doi:10.1007/s10107-018-1232-1`.
* A. Beck and M. Teboulle, *A fast iterative shrinkage-thresholding algorithm for linear inverse
  problems*, SIAM J. Imaging Sci. **2** (2009), no. 1, 183–202, `doi:10.1137/080716542`.
* Y. Nesterov, *Lectures on Convex Optimization*, Springer Optimization and Its Applications,
  Springer, 2018, `doi:10.1007/978-3-319-91578-4`.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`.
* Richard Cole, Christoph Hertrich, Yixin Tao, László A. Végh, *A First Order Method for Linear
  Programming Parameterized by Circuit Imbalance*, arXiv:2311.01959 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped NNReal RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Quadratic growth on nonempty closed convex sets -/

section QuadraticGrowth

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A real-valued function `f : H → ℝ` has `μ`-quadratic growth on a set `X : Set H` if `0 < μ`,
`X` is nonempty, convex, and closed, and for every `x ∈ X` there exists a minimizer `xBar ∈ X`
of `f` on `X` satisfying `μ / 2 * ‖x - xBar‖ ^ 2 ≤ f x - f xBar`. -/
@[expose]
def HasQuadraticGrowthOn (f : H → ℝ) (X : Set H) (μ : ℝ) : Prop :=
  0 < μ ∧ X.Nonempty ∧ Convex ℝ X ∧ IsClosed X ∧
    ∀ x ∈ X, ∃ xBar ∈ X, (∀ y ∈ X, f xBar ≤ f y) ∧ μ / 2 * ‖x - xBar‖ ^ 2 ≤ f x - f xBar

/-- Defining formula for `PaperLib.Optimization.HasQuadraticGrowthOn`. -/
theorem hasQuadraticGrowthOn_def (f : H → ℝ) (X : Set H) (μ : ℝ) :
    HasQuadraticGrowthOn f X μ =
      (0 < μ ∧ X.Nonempty ∧ Convex ℝ X ∧ IsClosed X ∧
        ∀ x ∈ X, ∃ xBar ∈ X, (∀ y ∈ X, f xBar ≤ f y) ∧ μ / 2 * ‖x - xBar‖ ^ 2 ≤ f x - f xBar) :=
  rfl

/-- Unfolding equivalence for `PaperLib.Optimization.HasQuadraticGrowthOn`. -/
theorem hasQuadraticGrowthOn_iff {f : H → ℝ} {X : Set H} {μ : ℝ} :
    HasQuadraticGrowthOn f X μ ↔
      0 < μ ∧ X.Nonempty ∧ Convex ℝ X ∧ IsClosed X ∧
        ∀ x ∈ X, ∃ xBar ∈ X, (∀ y ∈ X, f xBar ≤ f y) ∧ μ / 2 * ‖x - xBar‖ ^ 2 ≤ f x - f xBar :=
  Iff.rfl

namespace HasQuadraticGrowthOn

/-- The quadratic growth modulus `μ` is strictly positive. -/
theorem pos {f : H → ℝ} {X : Set H} {μ : ℝ} (h : HasQuadraticGrowthOn f X μ) : 0 < μ := h.1

/-- The feasible set `X` is nonempty. -/
theorem nonempty {f : H → ℝ} {X : Set H} {μ : ℝ} (h : HasQuadraticGrowthOn f X μ) :
    X.Nonempty :=
  h.2.1

/-- The feasible set `X` is convex. -/
theorem convex {f : H → ℝ} {X : Set H} {μ : ℝ} (h : HasQuadraticGrowthOn f X μ) : Convex ℝ X :=
  h.2.2.1

/-- The feasible set `X` is closed. -/
theorem isClosed {f : H → ℝ} {X : Set H} {μ : ℝ} (h : HasQuadraticGrowthOn f X μ) : IsClosed X :=
  h.2.2.2.1

/-- For every `x ∈ X`, there exists a minimizer `xBar ∈ X` of `f` on `X` witnessing the
`μ`-quadratic growth lower bound. -/
theorem exists_isMinOn {f : H → ℝ} {X : Set H} {μ : ℝ} (h : HasQuadraticGrowthOn f X μ)
    {x : H} (hx : x ∈ X) :
    ∃ xBar ∈ X, (∀ y ∈ X, f xBar ≤ f y) ∧ μ / 2 * ‖x - xBar‖ ^ 2 ≤ f x - f xBar :=
  h.2.2.2.2 x hx

/-- Monotonicity of `HasQuadraticGrowthOn` in the growth parameter: `0 < μ' ≤ μ`. -/
theorem mono {f : H → ℝ} {X : Set H} {μ μ' : ℝ} (h : HasQuadraticGrowthOn f X μ)
    (hμ' : 0 < μ') (hμ'μ : μ' ≤ μ) : HasQuadraticGrowthOn f X μ' := by
  refine ⟨hμ', h.nonempty, h.convex, h.isClosed, fun x hx ↦ ?_⟩
  obtain ⟨xBar, hxBar, hmin, hgrowth⟩ := h.exists_isMinOn hx
  refine ⟨xBar, hxBar, hmin, le_trans ?_ hgrowth⟩
  gcongr

/-- Transfer of `HasQuadraticGrowthOn` between functions agreeing on `X`. -/
theorem congr {f g : H → ℝ} {X : Set H} {μ : ℝ} (h : HasQuadraticGrowthOn f X μ)
    (hfg : EqOn f g X) : HasQuadraticGrowthOn g X μ := by
  refine ⟨h.pos, h.nonempty, h.convex, h.isClosed, fun x hx ↦ ?_⟩
  obtain ⟨xBar, hxBar, hmin, hgrowth⟩ := h.exists_isMinOn hx
  refine ⟨xBar, hxBar, fun y hy ↦ ?_, ?_⟩
  · rw [← hfg hxBar, ← hfg hy]
    exact hmin y hy
  · rwa [← hfg hx, ← hfg hxBar]

end HasQuadraticGrowthOn

end QuadraticGrowth

/-! ### Linear least-squares objectives: smoothness and quadratic growth -/

section LeastSquares

section Defs

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Half squared residual least-squares objective `x ↦ (1 / 2) * ‖A x - b‖ ^ 2`. -/
@[expose]
def leastSquaresObj (A : E →L[ℝ] F) (b : F) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ‖A x - b‖ ^ 2

/-- Defining formula for `PaperLib.Optimization.leastSquaresObj`. -/
theorem leastSquaresObj_def (A : E →L[ℝ] F) (b : F) :
    leastSquaresObj A b = fun x ↦ (1 / 2 : ℝ) * ‖A x - b‖ ^ 2 :=
  rfl

/-- Evaluation formula for `PaperLib.Optimization.leastSquaresObj`. -/
@[simp, grind =]
theorem leastSquaresObj_apply (A : E →L[ℝ] F) (b : F) (x : E) :
    leastSquaresObj A b x = (1 / 2 : ℝ) * ‖A x - b‖ ^ 2 :=
  rfl

/-- `leastSquaresObj A b` is everywhere nonnegative. -/
theorem leastSquaresObj_nonneg (A : E →L[ℝ] F) (b : F) (x : E) :
    0 ≤ leastSquaresObj A b x := by
  rw [leastSquaresObj_apply]
  positivity

/-- The linear least-squares objective `leastSquaresObj A b` is globally continuous. -/
theorem continuous_leastSquaresObj (A : E →L[ℝ] F) (b : F) :
    Continuous (leastSquaresObj A b) := by
  rw [leastSquaresObj_def]
  fun_prop

end Defs

section InnerProduct

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The linear least-squares objective `x ↦ (1 / 2) * ‖A x - b‖ ^ 2` is globally convex. -/
theorem convexOn_leastSquaresObj (A : E →L[ℝ] F) (b : F) :
    ConvexOn ℝ univ (leastSquaresObj A b) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
  simp only [leastSquaresObj_apply, smul_eq_mul]
  set u := A x - b
  set v := A y - b
  have hcomb : A (a • x + c • y) - b = a • u + c • v := by
    calc A (a • x + c • y) - b
        = a • A x + c • A y - (a + c) • b := by
            rw [map_add, map_smul, map_smul, hac, one_smul]
      _ = a • u + c • v := by
            simp only [u, v, add_smul, smul_sub]
            abel
  rw [hcomb, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hc, real_inner_smul_left, real_inner_smul_right]
  have hsub : 0 ≤ a * c * ‖u - v‖ ^ 2 := mul_nonneg (mul_nonneg ha hc) (sq_nonneg _)
  rw [norm_sub_sq_real] at hsub
  have ha_sq : a ^ 2 = a - a * c := by nlinarith
  have hc_sq : c ^ 2 = c - a * c := by nlinarith
  nlinarith

/-- The linear least-squares objective `x ↦ (1 / 2) * ‖A x - b‖ ^ 2` has `‖A‖ ^ 2`-Lipschitz
gradient `x ↦ A.adjoint (A x - b)`. -/
theorem hasLipschitzGrad_leastSquaresObj [CompleteSpace E] [CompleteSpace F]
    (A : E →L[ℝ] F) (b : F) :
    TauCeti.HasLipschitzGrad (‖A‖ ^ 2) (leastSquaresObj A b) (fun x ↦ A.adjoint (A x - b)) := by
  refine ⟨sq_nonneg _, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hlin : HasFDerivAt (fun y : E ↦ A y - b) A x := A.hasFDerivAt.sub_const b
    have hsq : HasFDerivAt (fun v : F ↦ ‖v‖ ^ 2) (2 • innerSL ℝ (A x - b)) (A x - b) :=
      (hasStrictFDerivAt_norm_sq (A x - b)).hasFDerivAt
    have hcomp := (hsq.comp x hlin).const_mul (1 / 2 : ℝ)
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, ContinuousLinearMap.adjoint_inner_left]
    ring
  · have hsub : A.adjoint (A x - b) - A.adjoint (A y - b) = A.adjoint (A (x - y)) := by
      rw [← map_sub, sub_sub_sub_cancel_right, ← map_sub]
    rw [hsub]
    calc ‖A.adjoint (A (x - y))‖
        ≤ ‖A.adjoint‖ * ‖A (x - y)‖ := A.adjoint.le_opNorm _
      _ ≤ ‖A.adjoint‖ * (‖A‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ = ‖A‖ ^ 2 * ‖x - y‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map, sq, mul_assoc]

/-- First-order variational inequality for a least-squares minimizer `xStar` on a convex set `X`:
`0 ≤ ⟪A xStar - b, A (x - xStar)⟫` for all `x ∈ X`. -/
private lemma inner_residual_nonneg_of_isMinOn_leastSquaresObj
    {A : E →L[ℝ] F} {b : F} {X : Set E} (hX : Convex ℝ X) {xStar : E} (hxStar : xStar ∈ X)
    (hmin : ∀ y ∈ X, leastSquaresObj A b xStar ≤ leastSquaresObj A b y) {x : E} (hx : x ∈ X) :
    0 ≤ ⟪A xStar - b, A (x - xStar)⟫ := by
  by_contra hlt
  push Not at hlt
  set u := A xStar - b
  set d := A (x - xStar)
  have hdenom : 0 < 1 + ‖d‖ ^ 2 := by positivity
  set t : ℝ := min 1 (-⟪u, d⟫ / (1 + ‖d‖ ^ 2))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hdenom)
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have hzX : (1 - t) • xStar + t • x ∈ X :=
    hX hxStar hx (sub_nonneg.2 ht_le_one) ht_pos.le (sub_add_cancel 1 t)
  have hAz : A ((1 - t) • xStar + t • x) - b = u + t • d := by
    simp only [map_add, map_smul, map_sub, u, d, sub_smul, one_smul, smul_sub]
    abel
  have hle := hmin _ hzX
  rw [leastSquaresObj_apply, leastSquaresObj_apply, hAz, norm_add_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hle
  have h1 : 0 ≤ 2 * ⟪u, d⟫ + t * ‖d‖ ^ 2 := nonneg_of_mul_nonneg_right (by nlinarith) ht_pos
  have h2 : t * (1 + ‖d‖ ^ 2) ≤ -⟪u, d⟫ := (le_div_iff₀ hdenom).mp (min_le_right _ _)
  nlinarith

/-- **Quadratic growth of linear least squares under a Hoffman error bound** (Necoara–Nesterov–
Glineur): if `X` is closed and convex, admits a minimizer `xStar ∈ X`, and every `x ∈ X` admits a
point `yStar ∈ X` in the optimal fiber `A yStar = A xStar` with `‖x - yStar‖ ≤ θ * ‖A x - A xStar‖`
(`θ > 0`), then `leastSquaresObj A b` has `(1 / θ ^ 2)`-quadratic growth on `X`. -/
theorem hasQuadraticGrowthOn_leastSquaresObj_of_hoffman
    {A : E →L[ℝ] F} {b : F} {X : Set E} {θ : ℝ}
    (hX_conv : Convex ℝ X) (hX_closed : IsClosed X) (hθ : 0 < θ)
    (hmin_exists : ∃ xStar ∈ X, ∀ y ∈ X,
      leastSquaresObj A b xStar ≤ leastSquaresObj A b y)
    (hhoff : ∀ x ∈ X, ∀ xStar ∈ X,
      (∀ y ∈ X, leastSquaresObj A b xStar ≤ leastSquaresObj A b y) →
      ∃ yStar ∈ X, A yStar = A xStar ∧ ‖x - yStar‖ ≤ θ * ‖A x - A xStar‖) :
    HasQuadraticGrowthOn (leastSquaresObj A b) X (1 / θ ^ 2) := by
  obtain ⟨xStar, hxStar, hmin⟩ := hmin_exists
  refine ⟨by positivity, ⟨xStar, hxStar⟩, hX_conv, hX_closed, fun x hx ↦ ?_⟩
  obtain ⟨yStar, hyStar, hAy, hdist⟩ := hhoff x hx xStar hxStar hmin
  refine ⟨yStar, hyStar, fun y hy ↦ ?_, ?_⟩
  · simpa only [leastSquaresObj_apply, hAy] using hmin y hy
  · have hvi : 0 ≤ ⟪A xStar - b, A (x - xStar)⟫ :=
      inner_residual_nonneg_of_isMinOn_leastSquaresObj hX_conv hxStar hmin hx
    have hexp : leastSquaresObj A b x - leastSquaresObj A b yStar =
        ⟪A xStar - b, A (x - xStar)⟫ + (1 / 2 : ℝ) * ‖A x - A xStar‖ ^ 2 := by
      simp only [leastSquaresObj_apply, hAy]
      have hdecomp : A x - b = (A xStar - b) + A (x - xStar) := by
        rw [map_sub]; abel
      rw [hdecomp, norm_add_sq_real, map_sub]
      ring
    have hsq : ‖x - yStar‖ ^ 2 ≤ θ ^ 2 * ‖A x - A xStar‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hdist 2
      rwa [mul_pow] at h
    have hdiv : 1 / θ ^ 2 / 2 * ‖x - yStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖A x - A xStar‖ ^ 2 := by
      have hθ2 : 0 < θ ^ 2 := sq_pos_of_pos hθ
      have hmul : ‖x - yStar‖ ^ 2 / θ ^ 2 ≤ ‖A x - A xStar‖ ^ 2 :=
        (div_le_iff₀ hθ2).2 (by linarith)
      have hlhs : 1 / θ ^ 2 / 2 * ‖x - yStar‖ ^ 2 = (1 / 2 : ℝ) * (‖x - yStar‖ ^ 2 / θ ^ 2) := by
        ring
      rw [hlhs]
      linarith
    linarith

/-- **Quadratic growth of linear least squares on compact convex polyhedra**: for any nonempty
compact convex polyhedron `P` in finite-dimensional `E` and continuous linear map `A : E →L[ℝ] F`
into finite-dimensional `F`, `leastSquaresObj A b` satisfies `μ`-quadratic growth on `P` for some
`μ > 0`. -/
theorem exists_hasQuadraticGrowthOn_leastSquaresObj_polyhedron
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : E →L[ℝ] F) (b : F) {P : Set E}
    (hP_ne : P.Nonempty) (hP_compact : IsCompact P) (hP_poly : TauCeti.IsConvexPolyhedron P) :
    ∃ μ > 0, HasQuadraticGrowthOn (leastSquaresObj A b) P μ := by
  obtain ⟨x₀, hx₀P, hmin₀⟩ :=
    hP_compact.exists_isMinOn hP_ne (continuous_leastSquaresObj A b).continuousOn
  have hfib_ne : ({x ∈ P | A x = A x₀}).Nonempty := ⟨x₀, hx₀P, rfl⟩
  obtain ⟨θ, hθ_pos, hθ_bound⟩ :=
    TauCeti.exists_hoffman_bound_inter_affine hP_poly A (A x₀) hfib_ne
  refine ⟨1 / θ ^ 2, by positivity, hasQuadraticGrowthOn_leastSquaresObj_of_hoffman
    hP_poly.convex hP_poly.isClosed hθ_pos ⟨x₀, hx₀P, fun y hy ↦ hmin₀ hy⟩
    fun x hxP xStar hxStar hmin ↦ ?_⟩
  have hA_eq : A xStar = A x₀ := by
    have hxStar_opt : xStar ∈ TauCeti.polyhedralLeastSquaresOptSet A b P :=
      ⟨hxStar, fun y hy ↦ by
        have := hmin y hy
        simp only [leastSquaresObj_apply] at this
        linarith⟩
    have hx₀_opt : x₀ ∈ TauCeti.polyhedralLeastSquaresOptSet A b P :=
      ⟨hx₀P, fun y hy ↦ by
        have hle : leastSquaresObj A b x₀ ≤ leastSquaresObj A b y := hmin₀ hy
        simp only [leastSquaresObj_apply] at hle
        linarith⟩
    exact TauCeti.map_eq_of_mem_polyhedralLeastSquaresOptSet hP_poly.convex hxStar_opt hx₀_opt
  have hS_poly := TauCeti.isConvexPolyhedron_inter_affine hP_poly A (A x₀)
  let yStar := GameTheory.hilbertProjection {z ∈ P | A z = A x₀} hfib_ne
    hS_poly.isClosed.isComplete hS_poly.convex x
  have hyStar_mem : yStar ∈ {z ∈ P | A z = A x₀} :=
    GameTheory.hilbertProjection_mem _ hfib_ne hS_poly.isClosed.isComplete hS_poly.convex x
  refine ⟨yStar, hyStar_mem.1, hyStar_mem.2.trans hA_eq.symm, ?_⟩
  simpa only [hA_eq] using hθ_bound x hxP

end InnerProduct

section MatrixEuclidean

open scoped Matrix Matrix.Norms.L2Operator

/-- Matrix least-squares objective `x ↦ (1 / 2) * ‖A x - b‖₂²` on `EuclideanSpace ℝ n` has
`‖A‖₂²`-Lipschitz gradient `x ↦ Aᵀ (A x - b)`. -/
theorem hasLipschitzGrad_matrixLeastSquares {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    TauCeti.HasLipschitzGrad (‖A‖ ^ 2)
      (leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b)
      (fun x ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin x - b)) := by
  have hadj : (A.toEuclideanLin.toContinuousLinearMap).adjoint =
      Aᵀ.toEuclideanLin.toContinuousLinearMap := by
    apply ContinuousLinearMap.coe_injective
    ext x
    have h1 : (A.toEuclideanLin.toContinuousLinearMap).adjoint =
        (A.toEuclideanLin.adjoint).toContinuousLinearMap :=
      (LinearMap.adjoint_toContinuousLinearMap A.toEuclideanLin).symm
    have h2 : A.toEuclideanLin.adjoint = Aᵀ.toEuclideanLin := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    rw [h1, h2]
  have hnorm : ‖A‖ = ‖A.toEuclideanLin.toContinuousLinearMap‖ := Matrix.l2_opNorm_def A
  simpa only [← hnorm, hadj, LinearMap.coe_toContinuousLinearMap'] using
    hasLipschitzGrad_leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b

private lemma isClosed_euclideanBox {n : Type*} (l u : n → ℝ) :
    IsClosed {x : EuclideanSpace ℝ n | ∀ i, l i ≤ x i ∧ x i ≤ u i} := by
  have heq : {x : EuclideanSpace ℝ n | ∀ i, l i ≤ x i ∧ x i ≤ u i} =
      ⋂ i : n, (EuclideanSpace.proj i) ⁻¹' Icc (l i) (u i) := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

private lemma convex_euclideanBox {n : Type*} (l u : n → ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ n | ∀ i, l i ≤ x i ∧ x i ≤ u i} := by
  have heq : {x : EuclideanSpace ℝ n | ∀ i, l i ≤ x i ∧ x i ≤ u i} =
      ⋂ i : n, (EuclideanSpace.proj i).toLinearMap ⁻¹' Icc (l i) (u i) := by
    ext x
    simp
  rw [heq]
  exact convex_iInter fun i ↦ (convex_Icc (l i) (u i)).linear_preimage _

private lemma isCompact_euclideanBox {n : Type*} [Finite n] (l u : n → ℝ) :
    IsCompact {x : EuclideanSpace ℝ n | ∀ i, l i ≤ x i ∧ x i ≤ u i} := by
  have _ : Fintype n := Fintype.ofFinite n
  have heq : {x : EuclideanSpace ℝ n | ∀ i, l i ≤ x i ∧ x i ≤ u i} =
      (EuclideanSpace.equiv n ℝ).symm '' Set.univ.pi (fun i ↦ Icc (l i) (u i)) := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_univ_pi, mem_Icc]
    refine ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact hy
  rw [heq]
  exact (isCompact_univ_pi fun i ↦ isCompact_Icc).image
    (EuclideanSpace.equiv n ℝ).symm.continuous

/-- Box-constrained Euclidean matrix least squares has `(1 / θ ^ 2)`-quadratic growth on any
nonempty closed box `{x : EuclideanSpace ℝ n | ∀ i, l i ≤ x i ∧ x i ≤ u i}` (`∀ i, l i ≤ u i`)
for any Hoffman constant `θ > 0`. -/
theorem hasQuadraticGrowthOn_matrixLeastSquares_box {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (l u : n → ℝ)
    (hlu : ∀ i, l i ≤ u i) {θ : ℝ} (hθ : 0 < θ)
    (hhoff : ∀ x ∈ {x : EuclideanSpace ℝ n | ∀ i, l i ≤ x i ∧ x i ≤ u i},
      ∀ xStar ∈ {x : EuclideanSpace ℝ n | ∀ i, l i ≤ x i ∧ x i ≤ u i},
      (∀ y ∈ {x : EuclideanSpace ℝ n | ∀ i, l i ≤ x i ∧ x i ≤ u i},
        leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b xStar ≤
          leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b y) →
      ∃ yStar ∈ {x : EuclideanSpace ℝ n | ∀ i, l i ≤ x i ∧ x i ≤ u i},
        A.toEuclideanLin yStar = A.toEuclideanLin xStar ∧
          ‖x - yStar‖ ≤ θ * ‖A.toEuclideanLin x - A.toEuclideanLin xStar‖) :
    HasQuadraticGrowthOn (leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b)
      {x : EuclideanSpace ℝ n | ∀ i, l i ≤ x i ∧ x i ≤ u i} (1 / θ ^ 2) := by
  have hne : ({x : EuclideanSpace ℝ n | ∀ i, l i ≤ x i ∧ x i ≤ u i}).Nonempty :=
    ⟨WithLp.toLp 2 l, fun i ↦ ⟨le_rfl, hlu i⟩⟩
  obtain ⟨xStar, hxStar, hmin⟩ := (isCompact_euclideanBox l u).exists_isMinOn hne
    (continuous_leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b).continuousOn
  exact hasQuadraticGrowthOn_leastSquaresObj_of_hoffman (convex_euclideanBox l u)
    (isClosed_euclideanBox l u) hθ ⟨xStar, hxStar, fun y hy ↦ hmin hy⟩ hhoff

/-- Every nonempty box-constrained Euclidean matrix least-squares objective (`∀ i, l i ≤ u i`)
admits a strictly positive quadratic growth modulus `μ > 0` on
`{x : EuclideanSpace ℝ n | ∀ i, l i ≤ x i ∧ x i ≤ u i}`. -/
theorem exists_hasQuadraticGrowthOn_matrixLeastSquares_box {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (l u : n → ℝ)
    (hlu : ∀ i, l i ≤ u i) :
    ∃ μ > 0, HasQuadraticGrowthOn (leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b)
      {x : EuclideanSpace ℝ n | ∀ i, l i ≤ x i ∧ x i ≤ u i} μ := by
  let B : Set (EuclideanSpace ℝ n) := {x | ∀ i, l i ≤ x i ∧ x i ≤ u i}
  have hne : B.Nonempty := ⟨WithLp.toLp 2 l, fun i ↦ ⟨le_rfl, hlu i⟩⟩
  have hB_poly : TauCeti.IsConvexPolyhedron B := by
    let coord : n → (EuclideanSpace ℝ n →ᴬ[ℝ] ℝ) := fun i ↦
      (EuclideanSpace.proj i).toContinuousAffineMap
    let g : n ⊕ n → (EuclideanSpace ℝ n →ᴬ[ℝ] ℝ) :=
      Sum.elim (fun i ↦ ContinuousAffineMap.const ℝ _ (l i) - coord i)
        (fun i ↦ coord i - ContinuousAffineMap.const ℝ _ (u i))
    have heq : B = {x : EuclideanSpace ℝ n | ∀ idx, g idx x ≤ 0} := by
      ext x
      simp [B, g, coord, Sum.forall, forall_and]
    rw [heq]
    exact TauCeti.isConvexPolyhedron_setOf_forall g
  exact exists_hasQuadraticGrowthOn_leastSquaresObj_polyhedron
    A.toEuclideanLin.toContinuousLinearMap b hne (isCompact_euclideanBox l u) hB_poly

end MatrixEuclidean

end LeastSquares

/-! ### Restarted Fast Gradient Method (R-FGM) and linear convergence -/

section RestartedFGM

/-- Restart horizon `h_R = ⌈2 e √(L / μ)⌉` for the Restarted Fast Gradient Method (R-FGM). -/
@[expose]
def rfgmRestartSteps (L μ : ℝ) : ℕ :=
  Nat.ceil (2 * Real.exp 1 * Real.sqrt (L / μ))

/-- Defining formula for `PaperLib.Optimization.rfgmRestartSteps`. -/
theorem rfgmRestartSteps_def (L μ : ℝ) :
    rfgmRestartSteps L μ = Nat.ceil (2 * Real.exp 1 * Real.sqrt (L / μ)) :=
  rfl

/-- For `0 < L` and `0 < μ`, the R-FGM restart horizon is strictly positive. -/
theorem rfgmRestartSteps_pos {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ) :
    0 < rfgmRestartSteps L μ := by
  rw [rfgmRestartSteps_def, Nat.ceil_pos]
  positivity

/-- Lower bound `2 e √(L / μ) ≤ rfgmRestartSteps L μ`. -/
theorem le_rfgmRestartSteps (L μ : ℝ) :
    2 * Real.exp 1 * Real.sqrt (L / μ) ≤ (rfgmRestartSteps L μ : ℝ) :=
  Nat.le_ceil _

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- One epoch of R-FGM: `hR` steps of canonical FISTA (`TauCeti.fistaX` with
`TauCeti.nesterovWeight`) for smooth gradient `g`, constraint indicator `TauCeti.erealIndicator X`,
and step size `1 / L`. -/
@[expose]
def rfgmEpoch (g : H → H) (X : Set H) (L : ℝ) (hR : ℕ) (x : H) : H :=
  TauCeti.fistaX g (TauCeti.erealIndicator X) (Real.toNNReal (1 / L)) TauCeti.nesterovWeight x hR

/-- Defining formula for `PaperLib.Optimization.rfgmEpoch`. -/
theorem rfgmEpoch_def (g : H → H) (X : Set H) (L : ℝ) (hR : ℕ) (x : H) :
    rfgmEpoch g X L hR x =
      TauCeti.fistaX g (TauCeti.erealIndicator X) (Real.toNNReal (1 / L))
        TauCeti.nesterovWeight x hR :=
  rfl

/-- Zero inner steps leave the iterate unchanged. -/
@[simp, grind =]
theorem rfgmEpoch_zero (g : H → H) (X : Set H) (L : ℝ) (x : H) :
    rfgmEpoch g X L 0 x = x :=
  rfl

/-- Iterated Restarted Fast Gradient Method (R-FGM): `k` outer restarts, each running `hR` steps
of accelerated projected gradient descent from the previous epoch's output. -/
@[expose]
def restartedFGM (g : H → H) (X : Set H) (L : ℝ) (hR k : ℕ) (x0 : H) : H :=
  Nat.iterate (rfgmEpoch g X L hR) k x0

/-- Defining formula for `PaperLib.Optimization.restartedFGM`. -/
theorem restartedFGM_def (g : H → H) (X : Set H) (L : ℝ) (hR k : ℕ) (x0 : H) :
    restartedFGM g X L hR k x0 = Nat.iterate (rfgmEpoch g X L hR) k x0 :=
  rfl

/-- Initial iterate `restartedFGM g X L hR 0 x0 = x0`. -/
@[simp, grind =]
theorem restartedFGM_zero (g : H → H) (X : Set H) (L : ℝ) (hR : ℕ) (x0 : H) :
    restartedFGM g X L hR 0 x0 = x0 :=
  rfl

/-- Outer restart step:
`restartedFGM g X L hR (k + 1) x0 = rfgmEpoch g X L hR (restartedFGM g X L hR k x0)`. -/
@[simp, grind =]
theorem restartedFGM_succ (g : H → H) (X : Set H) (L : ℝ) (hR k : ℕ) (x0 : H) :
    restartedFGM g X L hR (k + 1) x0 =
      rfgmEpoch g X L hR (restartedFGM g X L hR k x0) :=
  Function.iterate_succ_apply' (rfgmEpoch g X L hR) k x0

end Hilbert

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every R-FGM epoch maps feasible points in a closed convex set `X` back into `X` (`0 < L`). -/
theorem rfgmEpoch_mem {g : H → H} {X : Set H} {L : ℝ} {hR : ℕ} {x : H}
    (hX_conv : Convex ℝ X) (hX_closed : IsClosed X) (hL : 0 < L) (hx : x ∈ X) :
    rfgmEpoch g X L hR x ∈ X := by
  cases hR with
  | zero => exact hx
  | succ m =>
    have hγ : 0 < Real.toNNReal (1 / L) := Real.toNNReal_pos.2 (one_div_pos.2 hL)
    have hψ : TauCeti.IsProper (TauCeti.erealIndicator X) :=
      TauCeti.isProper_erealIndicator_iff.2 ⟨x, hx⟩
    have hlsc : LowerSemicontinuous (TauCeti.erealIndicator X) :=
      TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hX_closed
    have hconv : Convex ℝ {p : H × ℝ | TauCeti.erealIndicator X p.1 ≤ p.2} :=
      TauCeti.convex_epigraph_erealIndicator_iff.2 hX_conv
    have htraj := TauCeti.isAcceleratedProxGradSeq_fista g (TauCeti.erealIndicator X)
      (Real.toNNReal (1 / L)) TauCeti.isNesterovWeightSeq_nesterovWeight x
    have hne := TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq hψ hlsc hconv hγ htraj m
    exact not_not.1 ((TauCeti.erealIndicator_eq_top_iff).not.1 hne)

/-- Feasibility invariance of R-FGM: if `x0 ∈ X` for closed convex `X` and `0 < L`, then every
restarted iterate `restartedFGM g X L hR k x0` stays in `X`. -/
theorem restartedFGM_mem {g : H → H} {X : Set H} {L : ℝ} {hR : ℕ} {x0 : H}
    (hX_conv : Convex ℝ X) (hX_closed : IsClosed X) (hL : 0 < L) (hx0 : x0 ∈ X) (k : ℕ) :
    restartedFGM g X L hR k x0 ∈ X := by
  induction k with
  | zero => exact hx0
  | succ k ih =>
    rw [restartedFGM_succ]
    exact rfgmEpoch_mem hX_conv hX_closed hL ih

/-- **FISTA epoch sublinear rate**: for a convex `L`-smooth function `f` (`0 < L`) on a closed
convex set `X`, any `K ≥ 1`, any `x ∈ X`, and any minimizer `xStar ∈ X` of `f` on `X`, one
`K`-step FISTA epoch satisfies
`f (rfgmEpoch g X L K x) - f xStar ≤ (2 * L / ((K : ℝ) + 1) ^ 2) * ‖x - xStar‖ ^ 2`. -/
theorem rfgmEpoch_sub_le_two_mul_div_sq {f : H → ℝ} {g : H → H} {X : Set H} {L : ℝ} {K : ℕ}
    (hf_conv : ConvexOn ℝ univ f) (hX_conv : Convex ℝ X) (hX_closed : IsClosed X)
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hK : 1 ≤ K)
    {x xStar : H} (hx : x ∈ X) (hxStar : xStar ∈ X) (hmin : ∀ y ∈ X, f xStar ≤ f y) :
    f (rfgmEpoch g X L K x) - f xStar ≤ (2 * L / ((K : ℝ) + 1) ^ 2) * ‖x - xStar‖ ^ 2 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hK
  set γ : ℝ≥0 := Real.toNNReal (1 / L)
  have hγ_pos : 0 < γ := Real.toNNReal_pos.2 (one_div_pos.2 hL)
  have hγ_coe : (γ : ℝ) = 1 / L := Real.coe_toNNReal (1 / L) (one_div_nonneg.2 hL.le)
  have hγL : (γ : ℝ) * L ≤ 1 := by rw [hγ_coe, one_div_mul_cancel hL.ne']
  have hψ : TauCeti.IsProper (TauCeti.erealIndicator X) :=
    TauCeti.isProper_erealIndicator_iff.2 ⟨x, hx⟩
  have hlsc : LowerSemicontinuous (TauCeti.erealIndicator X) :=
    TauCeti.lowerSemicontinuous_erealIndicator_iff.2 hX_closed
  have hconv : Convex ℝ {p : H × ℝ | TauCeti.erealIndicator X p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.2 hX_conv
  have htraj := TauCeti.isAcceleratedProxGradSeq_fista g (TauCeti.erealIndicator X) γ
    TauCeti.isNesterovWeightSeq_nesterovWeight x
  have hxStar_dom : TauCeti.erealIndicator X xStar ≠ ⊤ := by
    rw [TauCeti.erealIndicator_of_mem hxStar]; exact EReal.zero_ne_top
  have hxStar_min : ∀ w : H, TauCeti.erealIndicator X w ≠ ⊤ →
      TauCeti.compositeObj f (TauCeti.erealIndicator X) xStar ≤
        TauCeti.compositeObj f (TauCeti.erealIndicator X) w := by
    intro w hw
    have hwX : w ∈ X := not_not.1 ((TauCeti.erealIndicator_eq_top_iff).not.1 hw)
    simp only [TauCeti.compositeObj_def, TauCeti.erealIndicator_of_mem hxStar,
      TauCeti.erealIndicator_of_mem hwX, EReal.toReal_zero, add_zero]
    exact hmin w hwX
  have hfista := TauCeti.compositeObj_sub_le_div_two_mul_sq_of_isMin hψ hlsc hconv hγ_pos
    (fun w y ↦ hsmooth.apply_le_add_inner_add_div_norm_sq y w)
    (fun y z ↦ hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt y) z)
    hγL htraj hxStar_dom hxStar_min m
  have hx_next_mem : rfgmEpoch g X L K x ∈ X :=
    rfgmEpoch_mem hX_conv hX_closed hL hx
  have hcomp_next : TauCeti.compositeObj f (TauCeti.erealIndicator X)
      (TauCeti.fistaX g (TauCeti.erealIndicator X) γ TauCeti.nesterovWeight x (m + 1)) =
      f (rfgmEpoch g X L K x) := by
    rw [← hm, ← rfgmEpoch_def, TauCeti.compositeObj_def,
      TauCeti.erealIndicator_of_mem hx_next_mem, EReal.toReal_zero, add_zero]
  have hcomp_star : TauCeti.compositeObj f (TauCeti.erealIndicator X) xStar = f xStar := by
    rw [TauCeti.compositeObj_def, TauCeti.erealIndicator_of_mem hxStar, EReal.toReal_zero, add_zero]
  rw [hcomp_next, hcomp_star, TauCeti.fistaX_zero] at hfista
  have hwt_lower : ((K : ℝ) + 1) / 2 ≤ TauCeti.nesterovWeight m := by
    have h1 := TauCeti.half_add_two_le_nesterovWeight m
    have h2 : (K : ℝ) = (m : ℝ) + 1 := by exact_mod_cast hm
    linarith
  have hwt_sq : ((K : ℝ) + 1) ^ 2 / 4 ≤ TauCeti.nesterovWeight m ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hwt_lower 2
    linarith
  have hdenom_pos : 0 < 2 * (1 / L) * (((K : ℝ) + 1) ^ 2 / 4) := by positivity
  have hdenom_le : 2 * (1 / L) * (((K : ℝ) + 1) ^ 2 / 4) ≤
      2 * (γ : ℝ) * TauCeti.nesterovWeight m ^ 2 := by
    rw [hγ_coe]
    exact mul_le_mul_of_nonneg_left hwt_sq (by positivity)
  have hdiv_le := div_le_div_of_nonneg_left (sq_nonneg ‖x - xStar‖) hdenom_pos hdenom_le
  have hrhs_eq : ‖x - xStar‖ ^ 2 / (2 * (1 / L) * (((K : ℝ) + 1) ^ 2 / 4)) =
      (2 * L / ((K : ℝ) + 1) ^ 2) * ‖x - xStar‖ ^ 2 := by
    have hLne : L ≠ 0 := hL.ne'
    have hKne : (K : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  exact hfista.trans (hdiv_le.trans_eq hrhs_eq)

/-- **One-epoch R-FGM contraction**: for a convex `L`-smooth function `f` (`0 < L`) with
`μ`-quadratic growth on `X`, one epoch of `hR = rfgmRestartSteps L μ` FISTA steps reduces the
suboptimality gap by a factor of `exp (-2)`. -/
theorem rfgmEpoch_sub_le {f : H → ℝ} {g : H → H} {X : Set H} {L μ : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hQG : HasQuadraticGrowthOn f X μ) {x xStar : H} (hx : x ∈ X) (hxStar : xStar ∈ X)
    (hmin : ∀ y ∈ X, f xStar ≤ f y) :
    f (rfgmEpoch g X L (rfgmRestartSteps L μ) x) - f xStar ≤
      Real.exp (-2) * (f x - f xStar) := by
  set hR := rfgmRestartSteps L μ
  have hhR_pos : 1 ≤ hR := rfgmRestartSteps_pos hL hQG.pos
  obtain ⟨xBar, hxBar, hmin_bar, hgrowth⟩ := hQG.exists_isMinOn hx
  have hf_bar_eq : f xBar = f xStar := le_antisymm (hmin_bar xStar hxStar) (hmin xBar hxBar)
  have hfista := rfgmEpoch_sub_le_two_mul_div_sq hf_conv hQG.convex hQG.isClosed hL hsmooth
    hhR_pos hx hxBar hmin_bar
  have hμ : 0 < μ := hQG.pos
  have hhR_ge : 2 * Real.exp 1 * Real.sqrt (L / μ) ≤ (hR : ℝ) := le_rfgmRestartSteps L μ
  have hhR_sq : 4 * Real.exp 1 ^ 2 * (L / μ) ≤ ((hR : ℝ) + 1) ^ 2 := by
    have h1 : 2 * Real.exp 1 * Real.sqrt (L / μ) ≤ (hR : ℝ) + 1 := by linarith
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hL.le hμ.le),
      show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
  have hcoeff : 2 * L / ((hR : ℝ) + 1) ^ 2 ≤ Real.exp (-2) * (μ / 2) := by
    have hLne : L ≠ 0 := hL.ne'
    have hμne : μ ≠ 0 := hμ.ne'
    have hexp_inv : Real.exp (-2) = (Real.exp 1 ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) =
          -(((2 : ℕ) : ℝ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_natCast_mul]
    have hdiv : 2 * L / ((hR : ℝ) + 1) ^ 2 ≤ 2 * L / (4 * Real.exp 1 ^ 2 * (L / μ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hhR_sq
    refine hdiv.trans_eq ?_
    rw [hexp_inv]
    field_simp
    ring
  calc f (rfgmEpoch g X L hR x) - f xStar
      = f (rfgmEpoch g X L hR x) - f xBar := by rw [hf_bar_eq]
    _ ≤ (2 * L / ((hR : ℝ) + 1) ^ 2) * ‖x - xBar‖ ^ 2 := hfista
    _ ≤ (Real.exp (-2) * (μ / 2)) * ‖x - xBar‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    _ = Real.exp (-2) * (μ / 2 * ‖x - xBar‖ ^ 2) := by ring
    _ ≤ Real.exp (-2) * (f x - f xStar) := by
        rw [← hf_bar_eq]
        exact mul_le_mul_of_nonneg_left hgrowth (Real.exp_nonneg _)

/-- **Linear convergence of the Restarted Fast Gradient Method (R-FGM)** (Necoara–Nesterov–
Glineur): if `f : H → ℝ` is globally convex, has `L`-Lipschitz gradient `g` (`0 < L`), and has
`μ`-quadratic growth on `X`, then for `hR = rfgmRestartSteps L μ`, every `x0 ∈ X`, every
minimizer `xStar ∈ X` of `f` on `X`, and every restart count `k : ℕ`,
`f (restartedFGM g X L hR k x0) - f xStar ≤ exp (-2 * k) * (f x0 - f xStar)`. -/
theorem restartedFGM_sub_le {f : H → ℝ} {g : H → H} {X : Set H} {L μ : ℝ}
    (hf_conv : ConvexOn ℝ univ f) (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hQG : HasQuadraticGrowthOn f X μ) {x0 xStar : H} (hx0 : x0 ∈ X) (hxStar : xStar ∈ X)
    (hmin : ∀ y ∈ X, f xStar ≤ f y) (k : ℕ) :
    f (restartedFGM g X L (rfgmRestartSteps L μ) k x0) - f xStar ≤
      Real.exp (-2 * (k : ℝ)) * (f x0 - f xStar) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [restartedFGM_succ]
    have hxk : restartedFGM g X L (rfgmRestartSteps L μ) k x0 ∈ X :=
      restartedFGM_mem hQG.convex hQG.isClosed hL hx0 k
    have hone := rfgmEpoch_sub_le hf_conv hL hsmooth hQG hxk hxStar hmin
    calc f (rfgmEpoch g X L (rfgmRestartSteps L μ)
            (restartedFGM g X L (rfgmRestartSteps L μ) k x0)) - f xStar
        ≤ Real.exp (-2) * (f (restartedFGM g X L (rfgmRestartSteps L μ) k x0) - f xStar) := hone
      _ ≤ Real.exp (-2) * (Real.exp (-2 * (k : ℝ)) * (f x0 - f xStar)) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
      _ = Real.exp (-2 * ((k + 1 : ℕ) : ℝ)) * (f x0 - f xStar) := by
          rw [← mul_assoc, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
          congr 2
          ring

end Convergence

end RestartedFGM

/-! ### Non-vacuity and sharpness examples -/

section Examples

-- Positive example: `x ↦ ‖x‖ ^ 2 / 2` has `1`-quadratic growth on `Set.univ` in any real normed
-- space `H`.
example {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    HasQuadraticGrowthOn (fun x : H ↦ ‖x‖ ^ 2 / 2) univ 1 := by
  refine ⟨zero_lt_one, Set.univ_nonempty, convex_univ, isClosed_univ,
    fun x _ ↦ ⟨0, mem_univ 0, fun y _ ↦ ?_, ?_⟩⟩
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    positivity
  · simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div]
    ring_nf
    exact le_rfl

-- Negative example: `x ↦ x ^ 4 / 4` on `ℝ` fails `HasQuadraticGrowthOn` on `Set.univ` for every
-- `μ : ℝ` (quartic growth near `0` is strictly flatter than quadratic).
example (μ : ℝ) : ¬ HasQuadraticGrowthOn (fun x : ℝ ↦ x ^ 4 / 4) univ μ := by
  intro hQG
  have hμ : 0 < μ := hQG.pos
  let x : ℝ := Real.sqrt μ
  obtain ⟨xBar, -, hmin, hgrowth⟩ := hQG.exists_isMinOn (mem_univ x)
  have hxBar_zero : xBar = 0 := by
    have h0 := hmin 0 (mem_univ 0)
    have h4 : xBar ^ 4 ≤ 0 := by linarith
    have h4eq : xBar ^ 4 = 0 := le_antisymm h4 (by positivity)
    exact eq_zero_of_pow_eq_zero h4eq
  rw [hxBar_zero, sub_zero, Real.norm_eq_abs, sq_abs] at hgrowth
  have hx2 : x ^ 2 = μ := Real.sq_sqrt hμ.le
  have hx4 : x ^ 4 = μ ^ 2 := by rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2]
  rw [hx2, hx4] at hgrowth
  nlinarith

-- Active non-vacuity example on `EuclideanSpace ℝ (Fin 2)` for `restartedFGM_sub_le`:
-- `f x = ‖x‖ ^ 2 / 2` with gradient `id` is convex, `1`-smooth, and `1`-quadratically growing on
-- `Set.univ`, and from `x0 = EuclideanSpace.single 0 1` (`f 0 < f x0`), R-FGM achieves `exp (-2 k)`
-- linear decay for every restart count `k`.
example :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x0 : EuclideanSpace ℝ (Fin 2)),
      x0 ≠ 0 ∧ f 0 < f x0 ∧
        ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ HasQuadraticGrowthOn f univ 1 ∧
        ∀ k : ℕ,
          f (restartedFGM g univ 1 (rfgmRestartSteps 1 1) k x0) - f 0 ≤
            Real.exp (-2 * (k : ℝ)) * (f x0 - f 0) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let x0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hconv : ConvexOn ℝ univ f := by
    have hls := convexOn_leastSquaresObj
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) 0
    convert hls using 1
    ext x
    simp [f, leastSquaresObj_apply, div_eq_inv_mul]
  have hsmooth : TauCeti.HasLipschitzGrad 1 f id := TauCeti.hasLipschitzGrad_half_norm_sq
  have hQG : HasQuadraticGrowthOn f univ 1 := by
    refine ⟨zero_lt_one, Set.univ_nonempty, convex_univ, isClosed_univ,
      fun x _ ↦ ⟨0, mem_univ 0, fun y _ ↦ ?_, ?_⟩⟩
    · simp only [f, norm_zero, zero_pow two_ne_zero, zero_div]
      positivity
    · simp only [f, sub_zero, norm_zero, zero_pow two_ne_zero, zero_div]
      ring_nf
      exact le_rfl
  have hx0_norm : ‖x0‖ = 1 := by simp [x0]
  have hx0_ne : x0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx0_norm
    norm_num at hx0_norm
  have hfx0_gt : f 0 < f x0 := by
    simp only [f, norm_zero, hx0_norm]
    norm_num
  refine ⟨f, id, x0, hx0_ne, hfx0_gt, hconv, hsmooth, hQG, fun k ↦ ?_⟩
  exact restartedFGM_sub_le hconv zero_lt_one hsmooth hQG (mem_univ x0) (mem_univ 0)
    (fun y _ ↦ by simp only [f, norm_zero, zero_pow two_ne_zero, zero_div]; positivity) k

end Examples

end PaperLib.Optimization

end
