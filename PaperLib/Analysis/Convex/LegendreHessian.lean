/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.LegendreDuality
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.Convex.Subgradient.Image

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Convex.Extrema
import TauCeti.Analysis.Convex.Hessian

/-!
# Second-Order Legendre Duality, Subdifferential Stability, and Log-Convex Radial Oscillation

This module extends `PaperLib.Analysis.Convex.LegendreDuality` and
`TauCeti.Analysis.Convex.SubgradientImage` with four reusable convex-analytic tools:

1. **Orthonormal Hessian matrices, coercivity isomorphisms, and second-order Legendre duality**:
   `TauCeti.hessianMatrix` (on top of `TauCeti.hessianOperator`),
   `TauCeti.continuousLinearEquivOfCoercive`, Hessian operator/matrix/determinant inversion under
   Legendre duality, two-sided norm–coercivity duality, and the primal–dual trace–determinant
   PDE identity.
2. **Compact `C⁰` bounds from bounded gradient images and affine-shift invariance**:
   `0 ≤ g x ≤ M * ‖x‖` and compact `|g| < C` bounds for normalized convex potentials with bounded
   gradient range, plus gradient, Hessian, and convexity invariance under affine tangent
   subtraction `z ↦ g z - g x₀ - ⟪z - x₀, ∇g x₀⟫_ℝ`.
3. **Two-sided subdifferential image stability and Monge–Ampère Jacobian volume identities**:
   openness of `∂_Ω u(U)` for strictly convex `u`, eventual lower and upper inclusions between
   `∂_Ω u` and `∂_Ω u_k` under uniform convergence on `closure U` (with ball and differentiable
   specializations), and change-of-variables identities
   `∫_A |det D²g| dμ = μ.real (∇g '' A)` and `∫_{∇g(A)} det D²h dμ = μ.real A`.
4. **Logarithmic-convexity radial slope, oscillation vanishing, and collar ordering**:
   asymptotic Lelong slope bounds and increment limits for convex nondecreasing profiles `Φ` on
   `(-∞, T)`, radial oscillation vanishing `M(r) - M(r / c) → 0` when `ν = 0`, radial mollification
   upper bounds, collar ordering, and concrete `[Nontrivial]` witnesses.

## Main declarations

* `TauCeti.hessianMatrix`, `TauCeti.hessianMatrix_def`, `TauCeti.hessianMatrix_apply`,
  `TauCeti.det_hessianMatrix`, `TauCeti.hessianMatrix_transpose`,
  `ContDiffAt.hasStrictFDerivAt_gradient`, `TauCeti.continuousLinearEquivOfCoercive`,
  `TauCeti.norm_symm_continuousLinearEquivOfCoercive_le`,
  `TauCeti.inner_symm_continuousLinearEquivOfCoercive_le`.
* `StrictConvexOn.hasStrictFDerivAt_gradient_fenchelConjugate_toReal`,
  `StrictConvexOn.hessianOperator_fenchelConjugate_eq`,
  `StrictConvexOn.hessianOperator_fenchelConjugate_comp`,
  `StrictConvexOn.hessianOperator_comp_fenchelConjugate`,
  `StrictConvexOn.hessianOperator_comp_fenchelConjugate_at`,
  `StrictConvexOn.hessianOperator_fenchelConjugate_comp_at`,
  `StrictConvexOn.hessianMatrix_fenchelConjugate_eq_inv`,
  `StrictConvexOn.hessianMatrix_fenchelConjugate_at_eq_inv`,
  `StrictConvexOn.det_hessianMatrix_fenchelConjugate`,
  `StrictConvexOn.det_hessianMatrix_fenchelConjugate_at`,
  `StrictConvexOn.primal_dual_trace_det_eq`, `StrictConvexOn.primal_dual_trace_det_at_eq`,
  `StrictConvexOn.norm_hessianOperator_fenchelConjugate_le_of_coercive`,
  `StrictConvexOn.norm_hessianOperator_le_of_fenchelConjugate_coercive`.
* `ConvexOn.nonneg_of_eq_zero_of_gradient_zero`, `ConvexOn.le_mul_norm_of_norm_gradient_le`,
  `ConvexOn.abs_le_mul_of_norm_gradient_le`,
  `ConvexOn.exists_abs_lt_on_compact_of_isBounded_range_gradient`,
  `TauCeti.hasGradientAt_affineShift`, `TauCeti.gradient_affineShift`,
  `TauCeti.gradient_affineShift_self`, `TauCeti.hessianOperator_affineShift`,
  `TauCeti.hessianMatrix_affineShift`, `ConvexOn.affineShift`, `StrictConvexOn.affineShift`.
* `StrictConvexOn.isOpen_biUnion_subdifferential`,
  `StrictConvexOn.eventually_subdifferential_subset_of_tendstoUniformlyOn`,
  `StrictConvexOn.eventually_subdifferential_ball_subset_of_tendstoUniformlyOn`,
  `StrictConvexOn.eventually_subdifferential_ball_subset_image_gradient`,
  `StrictConvexOn.eventually_subdifferential_subset_limit_of_tendstoUniformlyOn`,
  `StrictConvexOn.eventually_subdifferential_ball_subset_limit_of_tendstoUniformlyOn`,
  `TauCeti.measure_image_gradient_eq_lintegral_abs_det`,
  `TauCeti.setIntegral_abs_det_hessianMatrix_eq_measure_real_image_gradient`,
  `StrictConvexOn.setIntegral_det_hessianMatrix_fenchelConjugate_eq_measure_real`.
* `TauCeti.tendsto_secant_atBot_of_tendsto_div`,
  `TauCeti.nonneg_of_convexOn_Iio_monotoneOn_tendsto_div`,
  `TauCeti.sub_le_mul_secant_of_convexOn_Iio`, `TauCeti.mul_le_sub_of_convexOn_Iio_tendsto_div`,
  `TauCeti.tendsto_sub_div_atBot_of_convexOn_Iio`, `TauCeti.radial_oscillation_le_log_mul_secant`,
  `TauCeti.tendsto_radial_oscillation_zero_of_convexOn_Iio`,
  `TauCeti.integral_mul_le_of_le_on_closedBall`, `TauCeti.exists_radial_collar_ordering`.
* `TauCeti.quadPotential2D`, `TauCeti.hessianMatrix_quadPotential2D`,
  `TauCeti.hessianMatrix_fenchelConjugate_quadPotential2D`,
  `TauCeti.det_hessianMatrix_fenchelConjugate_quadPotential2D`, `TauCeti.hyperboloidPotential2D`,
  `TauCeti.abs_hyperboloidPotential2D_le`, `TauCeti.negSqrtNeg`, `TauCeti.tendsto_negSqrtNeg_atBot`,
  `TauCeti.tendsto_negSqrtNeg_div_zero`, `TauCeti.tendsto_negSqrtNeg_oscillation_zero`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology Matrix ENNReal

namespace TauCeti

/-! ### Hessian matrix API and coercivity isomorphisms -/

section HessianMatrixAPI

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The matrix of `TauCeti.hessianOperator f x` with respect to an orthonormal basis `b`. -/
def hessianMatrix (b : OrthonormalBasis ι ℝ V) (f : V → ℝ) (x : V) : Matrix ι ι ℝ :=
  LinearMap.toMatrix b.toBasis b.toBasis (hessianOperator f x).toLinearMap

/-- Definitional unfolding of `TauCeti.hessianMatrix`. -/
theorem hessianMatrix_def (b : OrthonormalBasis ι ℝ V) (f : V → ℝ) (x : V) :
    hessianMatrix b f x =
      LinearMap.toMatrix b.toBasis b.toBasis (hessianOperator f x).toLinearMap := by
  rfl

@[simp, grind =]
theorem hessianMatrix_apply (b : OrthonormalBasis ι ℝ V) (f : V → ℝ) (x : V) (i j : ι) :
    hessianMatrix b f x i j = fderiv ℝ (fderiv ℝ f) x (b j) (b i) :=
  b.toMatrix_hessianOperator_apply f x i j

@[simp]
theorem det_hessianMatrix (b : OrthonormalBasis ι ℝ V) (f : V → ℝ) (x : V) :
    (hessianMatrix b f x).det = (hessianOperator f x).det := by
  rw [hessianMatrix_def, LinearMap.det_toMatrix, ContinuousLinearMap.det]

/-- For a function `C²` at `x`, the Hessian matrix in any orthonormal basis is symmetric. -/
theorem hessianMatrix_transpose (b : OrthonormalBasis ι ℝ V) {f : V → ℝ} {x : V}
    (hf : ContDiffAt ℝ 2 f x) : (hessianMatrix b f x)ᵀ = hessianMatrix b f x := by
  ext i j
  rw [Matrix.transpose_apply, hessianMatrix_apply, hessianMatrix_apply]
  exact hf.isSymmSndFDerivAt (by norm_num) (b i) (b j)

end HessianMatrixAPI

section CoerciveEquiv

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- At a `C²` point `x`, the gradient has strict Fréchet derivative
`TauCeti.hessianOperator f x`. -/
theorem _root_.ContDiffAt.hasStrictFDerivAt_gradient [CompleteSpace V] {f : V → ℝ} {x : V}
    (hf : ContDiffAt ℝ 2 f x) :
    HasStrictFDerivAt (gradient f) (hessianOperator f x) x := by
  have h1 : ContDiffAt ℝ 1 (gradient f) x := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
    have heq : gradient f = ⇑(toDual ℝ V).symm.toContinuousLinearEquiv ∘ fderiv ℝ f := by
      funext y
      simp only [Function.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
      exact (toDual ℝ V).eq_symm_apply.2 toDual_gradient
    rw [heq]
    exact (toDual ℝ V).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp x hfd
  have hstr := h1.hasStrictFDerivAt_fderiv (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  rwa [fderiv_gradient] at hstr

/-- A coercive continuous endomorphism on a finite-dimensional real inner product space is a
continuous linear equivalence. -/
def continuousLinearEquivOfCoercive [FiniteDimensional ℝ V] {T : V →L[ℝ] V} {c : ℝ} (hc : 0 < c)
    (hT : ∀ v : V, c * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) : V ≃L[ℝ] V :=
  have hinj : Function.Injective T.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hle : c * ‖v‖ ^ 2 ≤ 0 := by simpa [show T v = 0 from hv] using hT v
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _)))
  (LinearEquiv.ofBijective T.toLinearMap
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv

@[simp]
theorem coe_continuousLinearEquivOfCoercive [FiniteDimensional ℝ V] {T : V →L[ℝ] V} {c : ℝ}
    (hc : 0 < c) (hT : ∀ v : V, c * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) :
    ((continuousLinearEquivOfCoercive hc hT : V ≃L[ℝ] V) : V →L[ℝ] V) = T := by
  ext v; rfl

@[simp, grind =]
theorem continuousLinearEquivOfCoercive_apply [FiniteDimensional ℝ V] {T : V →L[ℝ] V} {c : ℝ}
    (hc : 0 < c) (hT : ∀ v : V, c * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) (v : V) :
    continuousLinearEquivOfCoercive hc hT v = T v := by
  rfl

/-- The inverse of a `c`-coercive endomorphism has operator norm at most `c⁻¹`. -/
theorem norm_symm_continuousLinearEquivOfCoercive_le [FiniteDimensional ℝ V] {T : V →L[ℝ] V}
    {c : ℝ} (hc : 0 < c) (hT : ∀ v : V, c * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) :
    ‖((continuousLinearEquivOfCoercive hc hT).symm : V →L[ℝ] V)‖ ≤ c⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hc.le) fun w ↦ ?_
  set e := continuousLinearEquivOfCoercive hc hT
  set v := e.symm w
  have hv : T v = w := by
    simpa only [e, continuousLinearEquivOfCoercive_apply] using e.apply_symm_apply w
  have h1 : c * ‖v‖ ^ 2 ≤ ‖w‖ * ‖v‖ :=
    (hT v).trans (hv ▸ real_inner_le_norm w v)
  have h2 : c * ‖v‖ ≤ ‖w‖ := by
    rcases (norm_nonneg v).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact norm_nonneg w
    · nlinarith
  rw [inv_mul_eq_div, le_div_iff₀' hc]; exact h2

/-- The inverse of a `c`-coercive endomorphism satisfies `⟪e⁻¹ w, w⟫ ≤ c⁻¹ * ‖w‖²`. -/
theorem inner_symm_continuousLinearEquivOfCoercive_le [FiniteDimensional ℝ V] {T : V →L[ℝ] V}
    {c : ℝ} (hc : 0 < c) (hT : ∀ v : V, c * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ) (w : V) :
    ⟪(continuousLinearEquivOfCoercive hc hT).symm w, w⟫_ℝ ≤ c⁻¹ * ‖w‖ ^ 2 := by
  set e := continuousLinearEquivOfCoercive hc hT
  have h1 : ‖e.symm w‖ ≤ c⁻¹ * ‖w‖ :=
    ((e.symm : V →L[ℝ] V).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (norm_symm_continuousLinearEquivOfCoercive_le hc hT)
        (norm_nonneg w))
  calc ⟪e.symm w, w⟫_ℝ ≤ ‖e.symm w‖ * ‖w‖ := real_inner_le_norm _ _
    _ ≤ (c⁻¹ * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg w)
    _ = c⁻¹ * ‖w‖ ^ 2 := by ring

end CoerciveEquiv

/-! ### Second-order Legendre transform and Hessian inversion -/

section SecondOrderLegendre

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {g : V → ℝ}

/-- **Second-order Legendre duality (strict derivative of the dual gradient)**: if `g` is globally
differentiable and strictly convex, and `∇g` has invertible strict Fréchet derivative `e` at `x`,
then `∇h` has strict Fréchet derivative `e.symm` at `∇g x`. -/
theorem _root_.StrictConvexOn.hasStrictFDerivAt_gradient_fenchelConjugate_toReal
    (hg : StrictConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    {e : V ≃L[ℝ] V} {x : V} (hgrad : HasStrictFDerivAt (gradient g) (e : V →L[ℝ] V) x) :
    HasStrictFDerivAt
      (gradient (fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (g z : EReal)) y).toReal))
      (e.symm : V →L[ℝ] V) (gradient g x) :=
  hgrad.to_local_left_inverse (Eventually.of_forall (hg.gradient_fenchelConjugate_gradient hg_diff))

/-- Identification of the dual Hessian operator at `∇g x` as `e.symm`. -/
theorem _root_.StrictConvexOn.hessianOperator_fenchelConjugate_eq
    (hg : StrictConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    {e : V ≃L[ℝ] V} {x : V} (hgrad : HasStrictFDerivAt (gradient g) (e : V →L[ℝ] V) x) :
    hessianOperator (fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (g z : EReal)) y).toReal)
      (gradient g x) = (e.symm : V →L[ℝ] V) := by
  rw [← fderiv_gradient]
  exact (hg.hasStrictFDerivAt_gradient_fenchelConjugate_toReal hg_diff hgrad).hasFDerivAt.fderiv

/-- **Left Hessian inversion**: `D²h(∇g x) ∘ D²g(x) = id`. -/
theorem _root_.StrictConvexOn.hessianOperator_fenchelConjugate_comp
    (hg : StrictConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    {e : V ≃L[ℝ] V} {x : V} (hgrad : HasStrictFDerivAt (gradient g) (e : V →L[ℝ] V) x) :
    hessianOperator (fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (g z : EReal)) y).toReal)
        (gradient g x) ∘L hessianOperator g x = ContinuousLinearMap.id ℝ V := by
  rw [hg.hessianOperator_fenchelConjugate_eq hg_diff hgrad, ← fderiv_gradient,
    hgrad.hasFDerivAt.fderiv]
  exact ContinuousLinearMap.ext fun v ↦ e.symm_apply_apply v

/-- **Right Hessian inversion**: `D²g(x) ∘ D²h(∇g x) = id`. -/
theorem _root_.StrictConvexOn.hessianOperator_comp_fenchelConjugate
    (hg : StrictConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    {e : V ≃L[ℝ] V} {x : V} (hgrad : HasStrictFDerivAt (gradient g) (e : V →L[ℝ] V) x) :
    hessianOperator g x ∘L
      hessianOperator (fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (g z : EReal)) y).toReal)
        (gradient g x) = ContinuousLinearMap.id ℝ V := by
  rw [hg.hessianOperator_fenchelConjugate_eq hg_diff hgrad, ← fderiv_gradient,
    hgrad.hasFDerivAt.fderiv]
  exact ContinuousLinearMap.ext fun v ↦ e.apply_symm_apply v

/-- **Right Hessian inversion at `y ∈ range (gradient g)`**: `D²g(∇h y) ∘ D²h(y) = id`. -/
theorem _root_.StrictConvexOn.hessianOperator_comp_fenchelConjugate_at
    (hg : StrictConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    {y : V} (hy : y ∈ range (gradient g)) {e : V ≃L[ℝ] V}
    (hgrad : HasStrictFDerivAt (gradient g) (e : V →L[ℝ] V)
      (gradient (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal) y)) :
    hessianOperator g
        (gradient (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal) y) ∘L
      hessianOperator (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal)
        y = ContinuousLinearMap.id ℝ V := by
  have hcomp := hg.hessianOperator_comp_fenchelConjugate hg_diff hgrad
  rwa [hg.gradient_gradient_fenchelConjugate hg_diff hy] at hcomp

/-- **Left Hessian inversion at `y ∈ range (gradient g)`**: `D²h(y) ∘ D²g(∇h y) = id`. -/
theorem _root_.StrictConvexOn.hessianOperator_fenchelConjugate_comp_at
    (hg : StrictConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    {y : V} (hy : y ∈ range (gradient g)) {e : V ≃L[ℝ] V}
    (hgrad : HasStrictFDerivAt (gradient g) (e : V →L[ℝ] V)
      (gradient (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal) y)) :
    hessianOperator (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal) y ∘L
      hessianOperator g
        (gradient (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal) y) =
      ContinuousLinearMap.id ℝ V := by
  have hcomp := hg.hessianOperator_fenchelConjugate_comp hg_diff hgrad
  rwa [hg.gradient_gradient_fenchelConjugate hg_diff hy] at hcomp

/-- **Matrix Hessian inversion**: in any orthonormal basis `b`, `D²h(∇g x) = (D²g(x))⁻¹`. -/
theorem _root_.StrictConvexOn.hessianMatrix_fenchelConjugate_eq_inv
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V)
    (hg : StrictConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    {e : V ≃L[ℝ] V} {x : V} (hgrad : HasStrictFDerivAt (gradient g) (e : V →L[ℝ] V) x) :
    hessianMatrix b (fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (g z : EReal)) y).toReal)
      (gradient g x) = (hessianMatrix b g x)⁻¹ := by
  symm
  refine Matrix.inv_eq_right_inv ?_
  rw [hessianMatrix_def, hessianMatrix_def, ← LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis]
  have hcomp :
      (hessianOperator g x).toLinearMap.comp
        (hessianOperator (fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (g z : EReal)) y).toReal)
          (gradient g x)).toLinearMap = LinearMap.id :=
    LinearMap.ext fun v ↦ by
      simpa using DFunLike.congr_fun (hg.hessianOperator_comp_fenchelConjugate hg_diff hgrad) v
  rw [hcomp, LinearMap.toMatrix_id]

/-- **Matrix Hessian inversion at `y ∈ range (gradient g)`**: `D²h(y) = (D²g(∇h y))⁻¹`. -/
theorem _root_.StrictConvexOn.hessianMatrix_fenchelConjugate_at_eq_inv
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V)
    (hg : StrictConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    {y : V} (hy : y ∈ range (gradient g)) {e : V ≃L[ℝ] V}
    (hgrad : HasStrictFDerivAt (gradient g) (e : V →L[ℝ] V)
      (gradient (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal) y)) :
    hessianMatrix b (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal) y =
      (hessianMatrix b g
        (gradient (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal)
          y))⁻¹ := by
  have h := hg.hessianMatrix_fenchelConjugate_eq_inv b hg_diff hgrad
  rwa [hg.gradient_gradient_fenchelConjugate hg_diff hy] at h

/-- **Determinant inversion under Legendre duality**: `det D²h(∇g x) = (det D²g(x))⁻¹`. -/
theorem _root_.StrictConvexOn.det_hessianMatrix_fenchelConjugate
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V)
    (hg : StrictConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    {e : V ≃L[ℝ] V} {x : V} (hgrad : HasStrictFDerivAt (gradient g) (e : V →L[ℝ] V) x) :
    (hessianMatrix b (fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (g z : EReal)) y).toReal)
      (gradient g x)).det = ((hessianMatrix b g x).det)⁻¹ := by
  rw [hg.hessianMatrix_fenchelConjugate_eq_inv b hg_diff hgrad, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv']

/-- **Determinant inversion at `y ∈ range (gradient g)`**: `det D²h(y) = (det D²g(∇h y))⁻¹`. -/
theorem _root_.StrictConvexOn.det_hessianMatrix_fenchelConjugate_at
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V)
    (hg : StrictConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    {y : V} (hy : y ∈ range (gradient g)) {e : V ≃L[ℝ] V}
    (hgrad : HasStrictFDerivAt (gradient g) (e : V →L[ℝ] V)
      (gradient (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal) y)) :
    (hessianMatrix b (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal)
      y).det =
      ((hessianMatrix b g
        (gradient (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal)
          y)).det)⁻¹ := by
  have h := hg.det_hessianMatrix_fenchelConjugate b hg_diff hgrad
  rwa [hg.gradient_gradient_fenchelConjugate hg_diff hy] at h

/-- **Primal–dual trace–determinant PDE equivalence** at `x`. -/
theorem _root_.StrictConvexOn.primal_dual_trace_det_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V)
    (hg : StrictConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    {e : V ≃L[ℝ] V} {x : V} (hgrad : HasStrictFDerivAt (gradient g) (e : V →L[ℝ] V) x)
    (F : Matrix ι ι ℝ) (β : ℝ) :
    Matrix.trace ((hessianMatrix b g x)⁻¹ * F) + β * (F.det / (hessianMatrix b g x).det) =
      Matrix.trace (F * hessianMatrix b
          (fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (g z : EReal)) y).toReal)
          (gradient g x)) +
        β * F.det * (hessianMatrix b
          (fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (g z : EReal)) y).toReal)
          (gradient g x)).det := by
  rw [hg.hessianMatrix_fenchelConjugate_eq_inv b hg_diff hgrad, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', Matrix.trace_mul_comm, div_eq_mul_inv]
  ring

/-- **Primal–dual trace–determinant PDE equivalence** parameterized by `y ∈ range (gradient g)`. -/
theorem _root_.StrictConvexOn.primal_dual_trace_det_at_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V)
    (hg : StrictConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    {y : V} (hy : y ∈ range (gradient g)) {e : V ≃L[ℝ] V}
    (hgrad : HasStrictFDerivAt (gradient g) (e : V →L[ℝ] V)
      (gradient (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal) y))
    (F : Matrix ι ι ℝ) (β : ℝ) :
    Matrix.trace ((hessianMatrix b g
        (gradient (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal)
          y))⁻¹ * F) +
        β * (F.det / (hessianMatrix b g
          (gradient (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal)
            y)).det) =
      Matrix.trace (F * hessianMatrix b
          (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal) y) +
        β * F.det * (hessianMatrix b
          (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal) y).det := by
  have h := hg.primal_dual_trace_det_eq b hg_diff hgrad F β
  rwa [hg.gradient_gradient_fenchelConjugate hg_diff hy] at h

/-- If `g` is `C²` at `x` with `c`-coercive Hessian (`c > 0`), then `‖D²h(∇g x)‖ ≤ c⁻¹`. -/
theorem _root_.StrictConvexOn.norm_hessianOperator_fenchelConjugate_le_of_coercive
    (hg : StrictConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g) {x : V}
    (hg2 : ContDiffAt ℝ 2 g x) {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ v : V, c * ‖v‖ ^ 2 ≤ ⟪hessianOperator g x v, v⟫_ℝ) :
    ‖hessianOperator (fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (g z : EReal)) y).toReal)
      (gradient g x)‖ ≤ c⁻¹ := by
  let e := continuousLinearEquivOfCoercive hc hcoerc
  have hgrad : HasStrictFDerivAt (gradient g) (e : V →L[ℝ] V) x := by
    simpa only [e, coe_continuousLinearEquivOfCoercive] using hg2.hasStrictFDerivAt_gradient
  rw [hg.hessianOperator_fenchelConjugate_eq hg_diff hgrad]
  exact norm_symm_continuousLinearEquivOfCoercive_le hc hcoerc

/-- Conversely, if `D²h(∇g x)` is `δ`-coercive (`δ > 0`), then `‖D²g(x)‖ ≤ δ⁻¹`. -/
theorem _root_.StrictConvexOn.norm_hessianOperator_le_of_fenchelConjugate_coercive
    (hg : StrictConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    {e : V ≃L[ℝ] V} {x : V} (hgrad : HasStrictFDerivAt (gradient g) (e : V →L[ℝ] V) x)
    {δ : ℝ} (hδ : 0 < δ)
    (hcoerc : ∀ w : V, δ * ‖w‖ ^ 2 ≤
      ⟪hessianOperator (fun y ↦ (fenchelConjugate (innerₗ V) (fun z ↦ (g z : EReal)) y).toReal)
        (gradient g x) w, w⟫_ℝ) :
    ‖hessianOperator g x‖ ≤ δ⁻¹ := by
  have hcomp := hg.hessianOperator_fenchelConjugate_eq hg_diff hgrad
  have hcoerc' : ∀ w : V, δ * ‖w‖ ^ 2 ≤ ⟪(e.symm : V →L[ℝ] V) w, w⟫_ℝ := by
    simpa only [hcomp] using hcoerc
  let e' := continuousLinearEquivOfCoercive hδ hcoerc'
  have he' : e' = e.symm := ContinuousLinearEquiv.ext (funext fun _ ↦ rfl)
  have heq : (e'.symm : V →L[ℝ] V) = hessianOperator g x := by
    rw [he', ContinuousLinearEquiv.symm_symm, ← fderiv_gradient, hgrad.hasFDerivAt.fderiv]
  rw [← heq]
  exact norm_symm_continuousLinearEquivOfCoercive_le hδ hcoerc'

end SecondOrderLegendre

/-! ### Compact `C⁰` bounds from bounded gradient image and affine-shift invariance -/

section GradientImageC0AndAffineShift

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- A globally convex function differentiable at `0` with `g 0 = 0` and `∇g 0 = 0` is
nonnegative. -/
theorem _root_.ConvexOn.nonneg_of_eq_zero_of_gradient_zero {g : V → ℝ}
    (hg : ConvexOn ℝ univ g) (hd0 : DifferentiableAt ℝ g 0)
    (hg0 : g 0 = 0) (hgrad0 : gradient g 0 = 0) (x : V) : 0 ≤ g x := by
  have h := hg.inner_gradient_sub_le hd0 x
  rw [hgrad0, inner_zero_left, hg0, sub_zero] at h
  exact h

/-- A globally convex differentiable function with `g 0 = 0` and `‖∇g x‖ ≤ M` satisfies
`g x ≤ M * ‖x‖`. -/
theorem _root_.ConvexOn.le_mul_norm_of_norm_gradient_le {g : V → ℝ}
    (hg : ConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    (hg0 : g 0 = 0) {M : ℝ} (hM : ∀ x : V, ‖gradient g x‖ ≤ M) (x : V) :
    g x ≤ M * ‖x‖ := by
  have h := hg.inner_gradient_sub_le (hg_diff x) 0
  rw [hg0, zero_sub, zero_sub, inner_neg_right] at h
  calc g x ≤ ⟪gradient g x, x⟫_ℝ := by linarith
    _ ≤ ‖gradient g x‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_right (hM x) (norm_nonneg x)

/-- Uniform `C⁰` bound on `K ⊆ closedBall 0 R` for a normalized convex potential with gradient
bounded by `M`. -/
theorem _root_.ConvexOn.abs_le_mul_of_norm_gradient_le {g : V → ℝ}
    (hg : ConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    (hg0 : g 0 = 0) (hgrad0 : gradient g 0 = 0) {M R : ℝ}
    (hM : ∀ x : V, ‖gradient g x‖ ≤ M) {K : Set V} (hKR : K ⊆ closedBall (0 : V) R)
    {x : V} (hx : x ∈ K) : |g x| ≤ M * R := by
  have hM0 : 0 ≤ M := (norm_nonneg (gradient g 0)).trans (hM 0)
  rw [abs_of_nonneg (hg.nonneg_of_eq_zero_of_gradient_zero (hg_diff 0) hg0 hgrad0 x)]
  exact (hg.le_mul_norm_of_norm_gradient_le hg_diff hg0 hM x).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (hKR hx)) hM0)

/-- For any normalized globally convex differentiable function with bounded gradient range and any
compact set `K`, `|g|` is strictly bounded on `K` by a positive constant. -/
theorem _root_.ConvexOn.exists_abs_lt_on_compact_of_isBounded_range_gradient {g : V → ℝ}
    (hg : ConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    (hg0 : g 0 = 0) (hgrad0 : gradient g 0 = 0)
    (hbd : Bornology.IsBounded (range (gradient g))) {K : Set V} (hK : IsCompact K) :
    ∃ C > 0, ∀ x ∈ K, |g x| < C := by
  obtain ⟨M, hM⟩ := hbd.subset_closedBall (0 : V)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : V)
  refine ⟨max M 0 * max R 0 + 1, by positivity, fun x hx ↦ ?_⟩
  have hle := hg.abs_le_mul_of_norm_gradient_le hg_diff hg0 hgrad0
    (fun z ↦ (mem_closedBall_zero_iff.1 (hM ⟨z, rfl⟩)).trans (le_max_left M 0))
    (hR.trans (closedBall_subset_closedBall (le_max_left R 0))) hx
  linarith

/-- Gradient of the affine tangent subtraction `z ↦ g z - g x₀ - ⟪z - x₀, ∇g x₀⟫_ℝ`. -/
theorem hasGradientAt_affineShift {g : V → ℝ} {x₀ z : V} (hd : DifferentiableAt ℝ g z) :
    HasGradientAt (fun w ↦ g w - g x₀ - ⟪w - x₀, gradient g x₀⟫_ℝ)
      (gradient g z - gradient g x₀) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun w : V ↦ ⟪w - x₀, gradient g x₀⟫_ℝ)
      (toDual ℝ V (gradient g x₀)) z := by
    have heq : (fun w : V ↦ ⟪w - x₀, gradient g x₀⟫_ℝ) =
        fun w ↦ (toDual ℝ V (gradient g x₀)) w - ⟪x₀, gradient g x₀⟫_ℝ := by
      ext w; rw [inner_sub_left, toDual_apply_apply, real_inner_comm]
    rw [heq]; exact (toDual ℝ V (gradient g x₀)).hasFDerivAt.sub_const _
  have hsub := (hd.hasGradientAt.hasFDerivAt.sub_const (g x₀)).sub hlin
  rwa [← map_sub] at hsub

/-- Formula for the gradient of the affine tangent subtraction at any point of differentiability. -/
theorem gradient_affineShift {g : V → ℝ} {x₀ z : V} (hd : DifferentiableAt ℝ g z) :
    gradient (fun w ↦ g w - g x₀ - ⟪w - x₀, gradient g x₀⟫_ℝ) z =
      gradient g z - gradient g x₀ :=
  (hasGradientAt_affineShift hd).gradient

/-- The gradient of the affine tangent subtraction vanishes at the basepoint `x₀`. -/
theorem gradient_affineShift_self {g : V → ℝ} {x₀ : V} (hd : DifferentiableAt ℝ g x₀) :
    gradient (fun w ↦ g w - g x₀ - ⟪w - x₀, gradient g x₀⟫_ℝ) x₀ = 0 := by
  rw [gradient_affineShift hd, sub_self]

/-- Affine tangent subtraction preserves the Hessian operator everywhere. -/
theorem hessianOperator_affineShift {g : V → ℝ} (hg_diff : Differentiable ℝ g) (x₀ z : V) :
    hessianOperator (fun w ↦ g w - g x₀ - ⟪w - x₀, gradient g x₀⟫_ℝ) z =
      hessianOperator g z := by
  rw [← fderiv_gradient, ← fderiv_gradient,
    show gradient (fun w ↦ g w - g x₀ - ⟪w - x₀, gradient g x₀⟫_ℝ) =
      fun w ↦ gradient g w - gradient g x₀ from funext fun w ↦ gradient_affineShift (hg_diff w),
    fderiv_sub_const]

/-- Affine tangent subtraction preserves the orthonormal Hessian matrix everywhere. -/
theorem hessianMatrix_affineShift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ V) {g : V → ℝ} (hg_diff : Differentiable ℝ g) (x₀ z : V) :
    hessianMatrix b (fun w ↦ g w - g x₀ - ⟪w - x₀, gradient g x₀⟫_ℝ) z =
      hessianMatrix b g z := by
  rw [hessianMatrix_def, hessianMatrix_def, hessianOperator_affineShift hg_diff]

omit [CompleteSpace V] in
private lemma inner_affine_comb (x₀ p x y : V) {a b : ℝ} (hab : a + b = 1) :
    ⟪(a • x + b • y) - x₀, p⟫_ℝ = a * ⟪x - x₀, p⟫_ℝ + b * ⟪y - x₀, p⟫_ℝ := by
  have hcomb : (a • x + b • y) - x₀ = a • (x - x₀) + b • (y - x₀) := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
  rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]

/-- Convexity is preserved under affine tangent subtraction. -/
theorem _root_.ConvexOn.affineShift {s : Set V} {g : V → ℝ} (hg : ConvexOn ℝ s g) (x₀ : V) :
    ConvexOn ℝ s (fun w ↦ g w - g x₀ - ⟪w - x₀, gradient g x₀⟫_ℝ) := by
  refine ⟨hg.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hg.2 hx hy ha hb hab
  have hg0 : a * g x₀ + b * g x₀ = g x₀ := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul] at h ⊢
  rw [inner_affine_comb x₀ (gradient g x₀) x y hab]
  linarith

/-- Strict convexity is preserved under affine tangent subtraction. -/
theorem _root_.StrictConvexOn.affineShift {s : Set V} {g : V → ℝ} (hg : StrictConvexOn ℝ s g)
    (x₀ : V) :
    StrictConvexOn ℝ s (fun w ↦ g w - g x₀ - ⟪w - x₀, gradient g x₀⟫_ℝ) := by
  refine ⟨hg.1, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  have h := hg.2 hx hy hne ha hb hab
  have hg0 : a * g x₀ + b * g x₀ = g x₀ := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul] at h ⊢
  rw [inner_affine_comb x₀ (gradient g x₀) x y hab]
  linarith

end GradientImageC0AndAffineShift

/-! ### Subdifferential image stability and Monge–Ampère Jacobian volume identity -/

section SubdifferentialStability

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- Strict tangent separation for a strictly convex function on `Ω`. -/
private lemma strict_subgrad_lt_of_strictConvexOn {Ω : Set V} {u : V → ℝ}
    (hu : StrictConvexOn ℝ Ω u) {x z p : V} (hx : x ∈ Ω) (hz : z ∈ Ω) (hne : x ≠ z)
    (hp : ∀ x' ∈ Ω, u x + ⟪x' - x, p⟫_ℝ ≤ u x') :
    0 < u z - u x - ⟪z - x, p⟫_ℝ := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  set m : V := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z
  have hstrict := hu.2 hx hz hne hhalf hhalf hsum
  have hsub := hp m (hu.1 hx hz hhalf.le hhalf.le hsum)
  rw [show m - x = (1 / 2 : ℝ) • (z - x) by dsimp only [m]; module, real_inner_smul_left] at hsub
  simp only [smul_eq_mul] at hstrict
  linarith

/-- Minimizing `g - ⟪·, p⟫` on `closedBall x₀ δ ⊆ U` yields a subgradient relative to `Ω` at an
interior point of the ball whenever boundary values strictly exceed the center value. -/
private lemma exists_subgrad_in_ball_of_sphere_gt {Ω U : Set V} {g : V → ℝ}
    (hΩ : IsOpen Ω) (hg : ConvexOn ℝ Ω g) (hUΩ : U ⊆ Ω)
    {x₀ p : V} {δ : ℝ} (hδ : 0 < δ) (hball : closedBall x₀ δ ⊆ U)
    (hsphere : ∀ z ∈ sphere x₀ δ, g x₀ - ⟪x₀, p⟫_ℝ < g z - ⟪z, p⟫_ℝ) :
    ∃ x₁ ∈ U, ∀ x' ∈ Ω, g x₁ + ⟪x' - x₁, p⟫_ℝ ≤ g x' := by
  set φ : V → ℝ := fun z ↦ g z - ⟪z, p⟫_ℝ
  have hcont : ContinuousOn φ (closedBall x₀ δ) :=
    ((hg.continuousOn hΩ).mono (hball.trans hUΩ)).sub
      (continuous_id.inner continuous_const).continuousOn
  obtain ⟨x₁, hx₁_mem, hmin⟩ := (isCompact_closedBall x₀ δ).exists_isMinOn
    ⟨x₀, mem_closedBall_self hδ.le⟩ hcont
  have hx₁_ball : x₁ ∈ ball x₀ δ := by
    refine mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 hx₁_mem) fun hdist ↦ ?_)
    have hlt := hsphere x₁ (mem_sphere.2 hdist)
    have hle : φ x₁ ≤ φ x₀ := isMinOn_iff.1 hmin x₀ (mem_closedBall_self hδ.le)
    dsimp only [φ] at hle; linarith
  have hx₁U : x₁ ∈ U := hball (ball_subset_closedBall hx₁_ball)
  have hconv : ConvexOn ℝ Ω φ := hg.sub ((innerₗ V).flip p |>.concaveOn hg.1)
  have hglob : IsMinOn φ Ω x₁ := IsMinOn.of_isLocalMinOn_of_convexOn (hUΩ hx₁U)
    ((hmin.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds hx₁_ball)
      ball_subset_closedBall)).isLocalMinOn Ω) hconv
  refine ⟨x₁, hx₁U, fun x' hx' ↦ ?_⟩
  have hle : φ x₁ ≤ φ x' := isMinOn_iff.1 hglob x' hx'
  dsimp only [φ] at hle; rw [inner_sub_left]; linarith

/-- **Openness of subdifferential images of strictly convex functions**: if `u` is strictly convex
on an open set `Ω` and `U ⊆ Ω` is open, then `∂_Ω u(U)` is open. -/
theorem _root_.StrictConvexOn.isOpen_biUnion_subdifferential {Ω U : Set V} {u : V → ℝ}
    (hΩ : IsOpen Ω) (hu : StrictConvexOn ℝ Ω u) (hU : IsOpen U) (hUΩ : U ⊆ Ω) :
    IsOpen (⋃ x ∈ U, {p : V | ∀ x' ∈ Ω, u x + ⟪x' - x, p⟫_ℝ ≤ u x'}) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · rw [eq_univ_of_forall fun p ↦ mem_biUnion hx₀ fun x' _ ↦ by
        rw [Subsingleton.elim x' x₀, sub_self, inner_zero_left, add_zero]]
      exact isOpen_univ
  rw [Metric.isOpen_iff]
  intro p hp
  obtain ⟨x₀, hx₀U, hx₀p⟩ := mem_iUnion₂.1 hp
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx₀U)
  have hcont : ContinuousOn (fun z ↦ u z - u x₀ - ⟪z - x₀, p⟫_ℝ) (sphere x₀ δ) :=
    (((hu.convexOn.continuousOn hΩ).mono ((sphere_subset_closedBall.trans hball).trans hUΩ)).sub
      continuousOn_const).sub
      ((continuous_id.sub continuous_const).inner continuous_const).continuousOn
  obtain ⟨z₀, hz₀S, hz₀_min⟩ := (isCompact_sphere x₀ δ).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hδ.le) hcont
  set η := u z₀ - u x₀ - ⟪z₀ - x₀, p⟫_ℝ
  have hη : 0 < η := strict_subgrad_lt_of_strictConvexOn hu (hUΩ hx₀U)
    (hUΩ (hball (sphere_subset_closedBall hz₀S))) (ne_of_mem_sphere hz₀S hδ.ne').symm hx₀p
  refine ⟨η / δ, div_pos hη hδ, fun q hq ↦ ?_⟩
  have hq_norm : ‖q - p‖ < η / δ := by simpa [Metric.mem_ball, dist_eq_norm] using hq
  obtain ⟨x₁, hx₁U, hx₁q⟩ := exists_subgrad_in_ball_of_sphere_gt hΩ hu.convexOn hUΩ hδ hball
    fun z hz ↦ by
      have hdist : ‖z - x₀‖ = δ := by simpa [mem_sphere_iff_norm] using hz
      have hgap : η ≤ u z - u x₀ - ⟪z - x₀, p⟫_ℝ := isMinOn_iff.1 hz₀_min z hz
      have hcs : ⟪z - x₀, q - p⟫_ℝ < η :=
        (real_inner_le_norm _ _).trans_lt (by rw [hdist]; exact (lt_div_iff₀' hδ).1 hq_norm)
      rw [inner_sub_left, inner_sub_right, inner_sub_right] at hcs
      rw [inner_sub_left] at hgap
      linarith
  exact mem_biUnion hx₁U hx₁q

/-- **Lower subdifferential image stability**: if `u` is strictly convex on open `Ω`, `K ⊆ U` is
compact inside open `U` with `closure U ⊆ Ω`, and eventually convex `u_k → u` uniformly on
`closure U`, then eventually `∂_Ω u(K) ⊆ ∂_Ω u_k(U)`. -/
theorem _root_.StrictConvexOn.eventually_subdifferential_subset_of_tendstoUniformlyOn
    {ι : Type*} {l : Filter ι} {Ω K U : Set V} {u : V → ℝ} {u_k : ι → V → ℝ}
    (hΩ : IsOpen Ω) (hu : StrictConvexOn ℝ Ω u)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hUcl : closure U ⊆ Ω)
    (hconv : ∀ᶠ k in l, ConvexOn ℝ Ω (u_k k))
    (hunif : TendstoUniformlyOn u_k u l (closure U)) :
    ∀ᶠ k in l,
      ⋃ x ∈ K, {p : V | ∀ x' ∈ Ω, u x + ⟪x' - x, p⟫_ℝ ≤ u x'} ⊆
        ⋃ x ∈ U, {p : V | ∀ x' ∈ Ω, u_k k x + ⟪x' - x, p⟫_ℝ ≤ u_k k x'} := by
  classical
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact Eventually.of_forall fun k p hp ↦ by
      obtain ⟨x, hxK, _⟩ := mem_iUnion₂.1 hp
      exact mem_biUnion (hKU hxK) fun x' _ ↦ by
        rw [Subsingleton.elim x' x, sub_self, inner_zero_left, add_zero]
  set G : Set (V × V) := {z | z.1 ∈ K ∧ ∀ x' ∈ Ω, u z.1 + ⟪x' - z.1, z.2⟫_ℝ ≤ u x'}
  rcases G.eq_empty_or_nonempty with hGe | hGne
  · exact Eventually.of_forall fun k p hp ↦ by
      obtain ⟨x, hxK, hxp⟩ := mem_iUnion₂.1 hp
      exact False.elim (by have : (x, p) ∈ G := ⟨hxK, hxp⟩; rwa [hGe] at this)
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open hU hKU
  have hG_comp : IsCompact G := by
    have hG_eq : G = {z : V × V | z.1 ∈ K ∧
        z.2 ∈ subdifferential (innerₗ V) (fun w ↦ if w ∈ Ω then (u w : EReal) else ⊤) z.1} := by
      ext ⟨x, p⟩
      simp only [G, mem_ofPred_eq]
      refine and_congr_right fun hx ↦ ?_
      rw [mem_subdifferential_ite_iff (innerₗ V) (hUcl (subset_closure (hKU hx)))]
      simp only [innerₗ_apply_apply]
    rw [hG_eq]
    exact isCompact_setOf_mem_subdifferential (convexOn_iff_convex_epigraph_ite.1 hu.convexOn)
      ite_ne_bot hK (by
        rw [setOf_ite_ne_top, hΩ.interior_eq]
        exact hKU.trans (subset_closure.trans hUcl))
  let Φ : (V × V) × V → ℝ := fun q ↦ u (q.1.1 + q.2) - u q.1.1 - ⟪q.2, q.1.2⟫_ℝ
  have hadd_mem : ∀ q ∈ G ×ˢ sphere (0 : V) δ, q.1.1 + q.2 ∈ Ω := fun q hq ↦ by
    have hball : closedBall q.1.1 δ ⊆ U := (closedBall_subset_cthickening hq.1.1 δ).trans hKδ
    have hnorm : ‖q.2‖ = δ := by simpa [mem_sphere_iff_norm] using hq.2
    exact hUcl (subset_closure (hball (by simp [Metric.mem_closedBall, dist_eq_norm, hnorm])))
  have hΦ_cont : ContinuousOn Φ (G ×ˢ sphere (0 : V) δ) :=
    (((hu.convexOn.continuousOn hΩ).comp ((continuous_fst.comp continuous_fst).add
        continuous_snd).continuousOn hadd_mem).sub
      ((hu.convexOn.continuousOn hΩ).comp (continuous_fst.comp continuous_fst).continuousOn
        fun q hq ↦ hUcl (subset_closure (hKU hq.1.1)))).sub
      (continuous_snd.inner (continuous_snd.comp continuous_fst)).continuousOn
  obtain ⟨q₀, hq₀, hq₀_min⟩ := (hG_comp.prod (isCompact_sphere (0 : V) δ)).exists_isMinOn
    (hGne.prod (NormedSpace.sphere_nonempty.2 hδ.le)) hΦ_cont
  set η := Φ q₀
  have hη : 0 < η := by
    have hne : q₀.1.1 ≠ q₀.1.1 + q₀.2 := fun heq ↦ by
      have h0 : q₀.2 = 0 := by simpa using heq.symm
      have hnorm : ‖q₀.2‖ = δ := by simpa [mem_sphere_iff_norm] using hq₀.2
      rw [h0, norm_zero] at hnorm; exact hδ.ne hnorm
    simpa only [η, Φ, add_sub_cancel_left] using
      strict_subgrad_lt_of_strictConvexOn hu (hUcl (subset_closure (hKU hq₀.1.1)))
        (hadd_mem q₀ hq₀) hne hq₀.1.2
  have hclose : ∀ᶠ k in l, ∀ z ∈ closure U, |u_k k z - u z| < η / 2 := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    filter_upwards [hunif (η / 2) (half_pos hη)] with k hk z hz
    simpa only [Real.dist_eq, abs_sub_comm] using hk z hz
  filter_upwards [hconv, hclose] with k hk_conv hk_close p hp
  obtain ⟨x, hxK, hxp⟩ := mem_iUnion₂.1 hp
  have hball : closedBall x δ ⊆ U := (closedBall_subset_cthickening hxK δ).trans hKδ
  obtain ⟨x₁, hx₁U, hx₁p⟩ := exists_subgrad_in_ball_of_sphere_gt hΩ hk_conv
    (subset_closure.trans hUcl) hδ hball fun z hz ↦ by
      have hw : z - x ∈ sphere (0 : V) δ := by simpa [mem_sphere_iff_norm] using hz
      have hgap : η ≤ u z - u x - ⟪z - x, p⟫_ℝ := by
        have h := isMinOn_iff.1 hq₀_min ((x, p), z - x) ⟨⟨hxK, hxp⟩, hw⟩
        simpa only [η, Φ, add_sub_cancel] using h
      have hcz := (abs_lt.1 (hk_close z (subset_closure (hball (sphere_subset_closedBall hz))))).1
      have hcx := (abs_lt.1 (hk_close x (subset_closure (hKU hxK)))).2
      rw [inner_sub_left] at hgap; linarith
  exact mem_biUnion hx₁U hx₁p

/-- Ball specialization of lower subdifferential image stability: for `r < r' < R`, eventually
`∂_{B_R} u(\overline{B_r}) ⊆ ∂_{B_R} u_k(B_{r'})`. -/
theorem _root_.StrictConvexOn.eventually_subdifferential_ball_subset_of_tendstoUniformlyOn
    {ι : Type*} {l : Filter ι} {r r' R : ℝ} (hrr' : r < r') (hr'R : r' < R)
    {u : V → ℝ} {u_k : ι → V → ℝ} (hu : StrictConvexOn ℝ (ball (0 : V) R) u)
    (hconv : ∀ᶠ k in l, ConvexOn ℝ (ball (0 : V) R) (u_k k))
    (hunif : TendstoUniformlyOn u_k u l (closedBall (0 : V) r')) :
    ∀ᶠ k in l,
      ⋃ x ∈ closedBall (0 : V) r, {p : V | ∀ x' ∈ ball (0 : V) R, u x + ⟪x' - x, p⟫_ℝ ≤ u x'} ⊆
        ⋃ x ∈ ball (0 : V) r',
          {p : V | ∀ x' ∈ ball (0 : V) R, u_k k x + ⟪x' - x, p⟫_ℝ ≤ u_k k x'} :=
  hu.eventually_subdifferential_subset_of_tendstoUniformlyOn isOpen_ball
    (isCompact_closedBall (0 : V) r) isOpen_ball (closedBall_subset_ball hrr')
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr'R)) hconv
    (hunif.mono closure_ball_subset_closedBall)

/-- Differentiable ball form of lower subdifferential image stability: when `u_k` are eventually
differentiable on `ball 0 R`, eventually `∂_{B_R} u(\overline{B_r}) ⊆ gradient (u_k k) '' B_{r'}`.
-/
theorem _root_.StrictConvexOn.eventually_subdifferential_ball_subset_image_gradient
    {ι : Type*} {l : Filter ι} {r r' R : ℝ} (hrr' : r < r') (hr'R : r' < R)
    {u : V → ℝ} {u_k : ι → V → ℝ} (hu : StrictConvexOn ℝ (ball (0 : V) R) u)
    (hconv : ∀ᶠ k in l, ConvexOn ℝ (ball (0 : V) R) (u_k k))
    (hdiff : ∀ᶠ k in l, DifferentiableOn ℝ (u_k k) (ball (0 : V) R))
    (hunif : TendstoUniformlyOn u_k u l (closedBall (0 : V) r')) :
    ∀ᶠ k in l,
      ⋃ x ∈ closedBall (0 : V) r, {p : V | ∀ x' ∈ ball (0 : V) R, u x + ⟪x' - x, p⟫_ℝ ≤ u x'} ⊆
        gradient (u_k k) '' ball (0 : V) r' := by
  filter_upwards [hu.eventually_subdifferential_ball_subset_of_tendstoUniformlyOn hrr' hr'R
      hconv hunif, hdiff] with k hk hdk p hp
  obtain ⟨x, hx, hxp⟩ := mem_iUnion₂.1 (hk hp)
  have hxR : x ∈ ball (0 : V) R := ball_subset_ball hr'R.le hx
  have hloc : IsLocalMin (fun z ↦ u_k k z - ⟪z, p⟫_ℝ) x :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hxR) fun z hz ↦ by
      have h := hxp z hz; rw [inner_sub_left] at h; linarith
  have hd : DifferentiableAt ℝ (u_k k) x := (hdk x hxR).differentiableAt (isOpen_ball.mem_nhds hxR)
  have hderiv : HasFDerivAt (fun z ↦ u_k k z - ⟪z, p⟫_ℝ)
      (toDual ℝ V (gradient (u_k k) x - p)) x := by
    have hlin : HasFDerivAt (fun z : V ↦ ⟪z, p⟫_ℝ) (toDual ℝ V p) x := by
      have heq : (fun z : V ↦ ⟪z, p⟫_ℝ) = ⇑(toDual ℝ V p) := by
        ext z; rw [toDual_apply_apply, real_inner_comm]
      exact heq ▸ (toDual ℝ V p).hasFDerivAt
    have hsub := hd.hasGradientAt.hasFDerivAt.sub hlin
    rwa [← map_sub] at hsub
  have hpeq : gradient (u_k k) x = p := sub_eq_zero.1 ((toDual ℝ V).injective
    (by simpa only [map_zero] using hloc.hasFDerivAt_eq_zero hderiv))
  exact ⟨x, hx, hpeq⟩

/-- **Upper subdifferential image stability**: if `u` is strictly convex on open `Ω`, `K ⊆ U` is
compact inside open `U` with `closure U ⊆ Ω`, and `u_k → u` uniformly on `closure U`, then
eventually `∂_Ω u_k(K) ⊆ ∂_Ω u(U)`. -/
theorem _root_.StrictConvexOn.eventually_subdifferential_subset_limit_of_tendstoUniformlyOn
    {ι : Type*} {l : Filter ι} {Ω K U : Set V} {u : V → ℝ} {u_k : ι → V → ℝ}
    (hΩ : IsOpen Ω) (hu : StrictConvexOn ℝ Ω u)
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hUcl : closure U ⊆ Ω)
    (hunif : TendstoUniformlyOn u_k u l (closure U)) :
    ∀ᶠ k in l,
      ⋃ x ∈ K, {p : V | ∀ x' ∈ Ω, u_k k x + ⟪x' - x, p⟫_ℝ ≤ u_k k x'} ⊆
        ⋃ x ∈ U, {p : V | ∀ x' ∈ Ω, u x + ⟪x' - x, p⟫_ℝ ≤ u x'} := by
  have hUΩ : U ⊆ Ω := subset_closure.trans hUcl
  have hloc : TendstoLocallyUniformlyOn u_k u l U :=
    (hunif.mono subset_closure).tendstoLocallyUniformlyOn
  have hKV : ⋃ x ∈ K, {p : V | ∀ x' ∈ U, u x + ⟪x' - x, p⟫_ℝ ≤ u x'} ⊆
      ⋃ x ∈ U, {p : V | ∀ x' ∈ Ω, u x + ⟪x' - x, p⟫_ℝ ≤ u x'} := by
    intro p hp
    obtain ⟨x, hxK, hxp⟩ := mem_iUnion₂.1 hp
    refine mem_biUnion (hKU hxK) fun x' hx' ↦ ?_
    have hglob := hu.convexOn.add_le_of_eventually_add_le (hUΩ (hKU hxK)) ((innerₗ V).flip p) (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds (hKU hxK))] with z hz
      simpa only [LinearMap.flip_apply, innerₗ_apply_apply] using hxp z hz)
    simpa only [LinearMap.flip_apply, innerₗ_apply_apply] using hglob x' hx'
  have hupper := eventually_biUnion_subset_of_tendstoLocallyUniformlyOn hU
    ((hu.convexOn.continuousOn hΩ).mono hUΩ) hloc hK hKU
    (hu.isOpen_biUnion_subdifferential hΩ hU hUΩ) hKV
  filter_upwards [hupper] with k hk p hp
  obtain ⟨x, hxK, hxp⟩ := mem_iUnion₂.1 hp
  exact hk (mem_biUnion hxK fun x' hx' ↦ hxp x' (hUΩ hx'))

/-- Ball specialization of upper subdifferential image stability: for `r < r' < R`, eventually
`∂_{B_R} u_k(\overline{B_r}) ⊆ ∂_{B_R} u(B_{r'})`. -/
theorem _root_.StrictConvexOn.eventually_subdifferential_ball_subset_limit_of_tendstoUniformlyOn
    {ι : Type*} {l : Filter ι} {r r' R : ℝ} (hrr' : r < r') (hr'R : r' < R)
    {u : V → ℝ} {u_k : ι → V → ℝ} (hu : StrictConvexOn ℝ (ball (0 : V) R) u)
    (hunif : TendstoUniformlyOn u_k u l (closedBall (0 : V) r')) :
    ∀ᶠ k in l,
      ⋃ x ∈ closedBall (0 : V) r,
        {p : V | ∀ x' ∈ ball (0 : V) R, u_k k x + ⟪x' - x, p⟫_ℝ ≤ u_k k x'} ⊆
        ⋃ x ∈ ball (0 : V) r',
          {p : V | ∀ x' ∈ ball (0 : V) R, u x + ⟪x' - x, p⟫_ℝ ≤ u x'} :=
  hu.eventually_subdifferential_subset_limit_of_tendstoUniformlyOn isOpen_ball
    (isCompact_closedBall (0 : V) r) isOpen_ball (closedBall_subset_ball hrr')
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr'R))
    (hunif.mono closure_ball_subset_closedBall)

end SubdifferentialStability

section JacobianVolume

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Jacobian measure identity for gradient images (`ENNReal`)**:
`μ (gradient g '' A) = ∫⁻ x in A, ENNReal.ofReal |(hessianOperator g x).det| ∂μ`. -/
theorem measure_image_gradient_eq_lintegral_abs_det (μ : Measure V) [μ.IsAddHaarMeasure]
    {g : V → ℝ} {A : Set V} (hA : MeasurableSet A)
    (hd : ∀ x ∈ A, DifferentiableAt ℝ (gradient g) x) (hinj : InjOn (gradient g) A) :
    μ (gradient g '' A) = ∫⁻ x in A, ENNReal.ofReal |(hessianOperator g x).det| ∂μ := by
  have hf' : ∀ x ∈ A, HasFDerivWithinAt (gradient g) (hessianOperator g x) A x := fun x hx ↦ by
    rw [← fderiv_gradient]; exact (hd x hx).hasFDerivAt.hasFDerivWithinAt
  simpa only [setLIntegral_one, mul_one] using
    lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hA hf' hinj (fun _ ↦ 1)

/-- **Jacobian Bochner-integral identity for gradient images**:
`∫ x in A, |(hessianMatrix b g x).det| ∂μ = μ.real (gradient g '' A)`. -/
theorem setIntegral_abs_det_hessianMatrix_eq_measure_real_image_gradient
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V)
    (μ : Measure V) [μ.IsAddHaarMeasure] {g : V → ℝ} {A : Set V} (hA : MeasurableSet A)
    (hd : ∀ x ∈ A, DifferentiableAt ℝ (gradient g) x) (hinj : InjOn (gradient g) A) :
    ∫ x in A, |(hessianMatrix b g x).det| ∂μ = μ.real (gradient g '' A) := by
  have hf' : ∀ x ∈ A, HasFDerivWithinAt (gradient g) (hessianOperator g x) A x := fun x hx ↦ by
    rw [← fderiv_gradient]; exact (hd x hx).hasFDerivAt.hasFDerivWithinAt
  have h := integral_image_eq_integral_abs_det_fderiv_smul μ hA hf' hinj (fun _ ↦ (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one, ← det_hessianMatrix b g] at h
  exact h.symm

/-- **Dual Monge–Ampère volume identity**: for a globally differentiable strictly convex potential
`g` that is `C²` with coercive Hessian on a measurable set `A`,
`∫ y in gradient g '' A, det D²h(y) ∂μ = μ.real A`. -/
theorem _root_.StrictConvexOn.setIntegral_det_hessianMatrix_fenchelConjugate_eq_measure_real
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V)
    (μ : Measure V) [μ.IsAddHaarMeasure] {g : V → ℝ}
    (hg : StrictConvexOn ℝ univ g) (hg_diff : Differentiable ℝ g)
    {A : Set V} (hA : MeasurableSet A)
    (hg2 : ∀ x ∈ A, ContDiffAt ℝ 2 g x)
    (hcoerc : ∀ x ∈ A, ∃ c > 0, ∀ v : V, c * ‖v‖ ^ 2 ≤ ⟪hessianOperator g x v, v⟫_ℝ) :
    ∫ y in gradient g '' A,
        (hessianMatrix b
          (fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal) y).det ∂μ =
      μ.real A := by
  set h : V → ℝ := fun z ↦ (fenchelConjugate (innerₗ V) (fun w ↦ (g w : EReal)) z).toReal
  have hGA_meas : MeasurableSet (gradient g '' A) :=
    measurable_image_of_fderivWithin hA
      (fun x hx ↦ (hg2 x hx).hasFDerivAt_gradient.hasFDerivWithinAt)
      ((hg.injective_gradient hg_diff).injOn)
  have hdh : ∀ y ∈ gradient g '' A, DifferentiableAt ℝ (gradient h) y := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hcx⟩ := hcoerc x hx
    let e := continuousLinearEquivOfCoercive hc hcx
    have hstr : HasStrictFDerivAt (gradient g) (e : V →L[ℝ] V) x := by
      simpa only [e, coe_continuousLinearEquivOfCoercive] using
        (hg2 x hx).hasStrictFDerivAt_gradient
    exact (hg.hasStrictFDerivAt_gradient_fenchelConjugate_toReal hg_diff hstr).differentiableAt
  have hinj_h : InjOn (gradient h) (gradient g '' A) := by
    rintro _ ⟨x₁, _, rfl⟩ _ ⟨x₂, _, rfl⟩ heq
    rw [hg.gradient_fenchelConjugate_gradient hg_diff x₁,
      hg.gradient_fenchelConjugate_gradient hg_diff x₂] at heq
    rw [heq]
  have himg : gradient h '' (gradient g '' A) = A := by
    ext z; simp only [mem_image]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rwa [hg.gradient_fenchelConjugate_gradient hg_diff x],
      fun hz ↦ ⟨gradient g z, ⟨z, hz, rfl⟩, hg.gradient_fenchelConjugate_gradient hg_diff z⟩⟩
  have hdet_nonneg : ∀ y ∈ gradient g '' A, 0 ≤ (hessianMatrix b h y).det := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, hc, hcx⟩ := hcoerc x hx
    let e := continuousLinearEquivOfCoercive hc hcx
    have hstr : HasStrictFDerivAt (gradient g) (e : V →L[ℝ] V) x := by
      simpa only [e, coe_continuousLinearEquivOfCoercive] using
        (hg2 x hx).hasStrictFDerivAt_gradient
    rw [hg.det_hessianMatrix_fenchelConjugate b hg_diff hstr, inv_nonneg, det_hessianMatrix]
    exact (hg.convexOn.isPositive_of_hasFDerivAt_gradient univ_mem (Eventually.of_forall hg_diff)
      (hg2 x hx).hasFDerivAt_gradient).det_nonneg
  rw [setIntegral_congr_fun hGA_meas fun y hy ↦ (abs_of_nonneg (hdet_nonneg y hy)).symm,
    setIntegral_abs_det_hessianMatrix_eq_measure_real_image_gradient b μ hGA_meas hdh hinj_h, himg]

end JacobianVolume

/-! ### Logarithmic-convexity radial slope, oscillation vanishing, and collar ordering -/

section LogConvexRadialSlope

/-- If `Φ s / s → ν` as `s → -∞`, then for every fixed `t₀ : ℝ`,
`(Φ t₀ - Φ s) / (t₀ - s) → ν` as `s → -∞`. -/
theorem tendsto_secant_atBot_of_tendsto_div {Φ : ℝ → ℝ} {ν : ℝ}
    (hν : Tendsto (fun s : ℝ ↦ Φ s / s) atBot (𝓝 ν)) (t₀ : ℝ) :
    Tendsto (fun s : ℝ ↦ (Φ t₀ - Φ s) / (t₀ - s)) atBot (𝓝 ν) := by
  have hinv : Tendsto (fun s : ℝ ↦ s⁻¹) atBot (𝓝 (0 : ℝ)) := tendsto_inv_atBot_zero
  have hnum : Tendsto (fun s : ℝ ↦ Φ s / s - Φ t₀ * s⁻¹) atBot (𝓝 ν) := by
    simpa only [mul_zero, sub_zero] using hν.sub (tendsto_const_nhds.mul hinv)
  have hden : Tendsto (fun s : ℝ ↦ (1 : ℝ) - t₀ * s⁻¹) atBot (𝓝 (1 : ℝ)) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)
  have hquot : Tendsto (fun s : ℝ ↦ (Φ s / s - Φ t₀ * s⁻¹) / (1 - t₀ * s⁻¹)) atBot (𝓝 ν) := by
    simpa only [Pi.div_def, div_one] using hnum.div hden one_ne_zero
  refine hquot.congr' ?_
  filter_upwards [eventually_lt_atBot (min t₀ 0)] with s hs
  have hs0 : s ≠ 0 := (lt_of_lt_of_le hs (min_le_right t₀ 0)).ne
  have hst : t₀ - s ≠ 0 := sub_ne_zero.2 (lt_of_lt_of_le hs (min_le_left t₀ 0)).ne'
  have hst' : s - t₀ ≠ 0 := fun h ↦ hst (by linarith)
  have h1 : 1 - t₀ * s⁻¹ = (s - t₀) / s := by field_simp [hs0]
  have h2 : Φ s / s - Φ t₀ * s⁻¹ = (Φ s - Φ t₀) / s := by field_simp [hs0]
  rw [h1, h2, div_div_div_cancel_right₀ hs0]
  field_simp [hst, hst']
  ring

/-- The asymptotic Lelong slope `ν = lim_{s → -∞} Φ s / s` of a nondecreasing function on
`(-∞, T)` is nonnegative. -/
theorem nonneg_of_convexOn_Iio_monotoneOn_tendsto_div {Φ : ℝ → ℝ} {T ν : ℝ}
    (hmono : MonotoneOn Φ (Iio T))
    (hν : Tendsto (fun s : ℝ ↦ Φ s / s) atBot (𝓝 ν)) : 0 ≤ ν := by
  refine ge_of_tendsto (tendsto_secant_atBot_of_tendsto_div hν (T - 1)) ?_
  filter_upwards [eventually_lt_atBot (T - 1)] with s hs
  exact div_nonneg (sub_nonneg.2 (hmono (show s < T by linarith) (show T - 1 < T by linarith)
    hs.le)) (sub_pos.2 hs).le

/-- **Secant upper bound**: for a convex function `Φ` on `(-∞, T)`, `h > 0`, and `t < t₀ < T`,
`Φ t - Φ (t - h) ≤ h * ((Φ t₀ - Φ t) / (t₀ - t))`. -/
theorem sub_le_mul_secant_of_convexOn_Iio {Φ : ℝ → ℝ} {T h t t₀ : ℝ}
    (hconv : ConvexOn ℝ (Iio T) Φ) (hh : 0 < h) (htt₀ : t < t₀) (ht₀T : t₀ < T) :
    Φ t - Φ (t - h) ≤ h * ((Φ t₀ - Φ t) / (t₀ - t)) := by
  have hslope := hconv.slope_mono_adjacent (show t - h < T by linarith) ht₀T
    (show t - h < t by linarith) htt₀
  rw [show t - (t - h) = h by ring] at hslope
  rwa [div_le_iff₀ hh, mul_comm] at hslope

/-- **Global asymptotic slope lower bound**: for a convex function `Φ` on `(-∞, T)` with
`Φ s / s → ν` as `s → -∞`, `ν * h ≤ Φ t - Φ (t - h)` for every `h > 0` and `t < T`. -/
theorem mul_le_sub_of_convexOn_Iio_tendsto_div {Φ : ℝ → ℝ} {T ν h t : ℝ}
    (hconv : ConvexOn ℝ (Iio T) Φ) (hν : Tendsto (fun s : ℝ ↦ Φ s / s) atBot (𝓝 ν))
    (hh : 0 < h) (ht : t < T) : ν * h ≤ Φ t - Φ (t - h) := by
  have hle : ν ≤ (Φ t - Φ (t - h)) / h := by
    refine le_of_tendsto (tendsto_secant_atBot_of_tendsto_div hν t) ?_
    filter_upwards [eventually_lt_atBot (t - h)] with s hs
    have hmono := hconv.secant_mono_aux3 (show s < T by linarith) ht hs (show t - h < t by linarith)
    rwa [show t - (t - h) = h by ring] at hmono
  rwa [le_div_iff₀ hh] at hle

/-- **Asymptotic increment limit**: for convex `Φ` on `(-∞, T)` with `Φ s / s → ν` as `s → -∞`
and `h > 0`, `(Φ t - Φ (t - h)) / h → ν` as `t → -∞`. -/
theorem tendsto_sub_div_atBot_of_convexOn_Iio {Φ : ℝ → ℝ} {T ν h : ℝ}
    (hconv : ConvexOn ℝ (Iio T) Φ) (hν : Tendsto (fun s : ℝ ↦ Φ s / s) atBot (𝓝 ν))
    (hh : 0 < h) : Tendsto (fun t : ℝ ↦ (Φ t - Φ (t - h)) / h) atBot (𝓝 ν) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_secant_atBot_of_tendsto_div hν (T - 1)) ?_ ?_
  · filter_upwards [eventually_lt_atBot T] with t ht
    exact (le_div_iff₀ hh).2 (mul_le_sub_of_convexOn_Iio_tendsto_div hconv hν hh ht)
  · filter_upwards [eventually_lt_atBot (T - 1)] with t ht
    exact (div_le_iff₀ hh).2
      (by linarith [sub_le_mul_secant_of_convexOn_Iio hconv hh ht (show T - 1 < T by linarith)])

/-- **Quantitative radial oscillation bound**: if `M r = Φ (log r)` with `Φ` convex and
nondecreasing on `(-∞, T)`, then for `0 < r < r₀ < exp T` and `c > 1`,
`0 ≤ M r - M (r / c) ≤ (log c) * (M r₀ - M r) / (log r₀ - log r)`. -/
theorem radial_oscillation_le_log_mul_secant {Φ M : ℝ → ℝ} {T r r₀ c : ℝ}
    (hconv : ConvexOn ℝ (Iio T) Φ) (hmono : MonotoneOn Φ (Iio T))
    (hM : ∀ ρ ∈ Ioo 0 (Real.exp T), M ρ = Φ (Real.log ρ))
    (hr : 0 < r) (hrr₀ : r < r₀) (hr₀T : r₀ < Real.exp T) (hc : 1 < c) :
    0 ≤ M r - M (r / c) ∧
      M r - M (r / c) ≤ Real.log c * ((M r₀ - M r) / (Real.log r₀ - Real.log r)) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hrc_lt : r / c < r := (div_lt_iff₀ hc0).2 (by nlinarith)
  have hlogc : 0 < Real.log c := Real.log_pos hc
  have hlogr₀ : Real.log r₀ < T := (Real.log_lt_iff_lt_exp (hr.trans hrr₀)).2 hr₀T
  have hlog_lt : Real.log r < Real.log r₀ := Real.log_lt_log hr hrr₀
  rw [hM r ⟨hr, hrr₀.trans hr₀T⟩, hM (r / c) ⟨div_pos hr hc0, hrc_lt.trans (hrr₀.trans hr₀T)⟩,
    hM r₀ ⟨hr.trans hrr₀, hr₀T⟩, Real.log_div hr.ne' hc0.ne']
  exact ⟨sub_nonneg.2 (hmono (show Real.log r - Real.log c < T by linarith)
    (hlog_lt.trans hlogr₀) (by linarith)),
    sub_le_mul_secant_of_convexOn_Iio hconv hlogc hlog_lt hlogr₀⟩

/-- **Zero-Lelong-slope radial oscillation vanishing**: if `Φ` is convex on `(-∞, T)` with
`Φ s / s → 0` as `s → -∞` and `M r = Φ (log r)` near `0⁺`, then `M r - M (r / c) → 0` as
`r → 0⁺` for every `c > 1`. -/
theorem tendsto_radial_oscillation_zero_of_convexOn_Iio {Φ M : ℝ → ℝ} {T c : ℝ}
    (hconv : ConvexOn ℝ (Iio T) Φ) (hν : Tendsto (fun s : ℝ ↦ Φ s / s) atBot (𝓝 (0 : ℝ)))
    (hM : ∀ᶠ r in 𝓝[>] (0 : ℝ), M r = Φ (Real.log r)) (hc : 1 < c) :
    Tendsto (fun r : ℝ ↦ M r - M (r / c)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hlogc : 0 < Real.log c := Real.log_pos hc
  have hdiff : Tendsto (fun t : ℝ ↦ Φ t - Φ (t - Real.log c)) atBot (𝓝 (0 : ℝ)) := by
    simpa only [div_mul_cancel₀ _ hlogc.ne', zero_mul] using
      (tendsto_sub_div_atBot_of_convexOn_Iio hconv hν hlogc).mul_const (Real.log c)
  have hdiv : Tendsto (fun r : ℝ ↦ r / c) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h0 : Tendsto (fun r : ℝ ↦ r / c) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa only [id_eq, zero_div] using
          (continuous_id.tendsto (0 : ℝ)).div_const c
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact div_pos hr hc0
  refine (hdiff.comp Real.tendsto_log_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hM, hdiv.eventually hM] with r (hr : 0 < r) hrM hrcM
  simp only [Function.comp_apply, hrM, hrcM, Real.log_div hr.ne' hc0.ne']

/-- **Radial mollification upper bound**: integrating `f (z - ·) ≤ M` on `closedBall 0 r` against a
nonnegative unit-mass kernel yields a value at most `M`. -/
theorem integral_mul_le_of_le_on_closedBall {V : Type*} [NormedAddCommGroup V]
    [MeasurableSpace V] [OpensMeasurableSpace V] {μ : Measure V} {K f : V → ℝ} {z : V} {r M : ℝ}
    (hK_nonneg : ∀ y ∈ closedBall (0 : V) r, 0 ≤ K y)
    (hK_int : IntegrableOn K (closedBall (0 : V) r) μ)
    (hK_mass : ∫ y in closedBall (0 : V) r, K y ∂μ = 1)
    (hf_int : IntegrableOn (fun y ↦ K y * f (z - y)) (closedBall (0 : V) r) μ)
    (hf_le : ∀ y ∈ closedBall (0 : V) r, f (z - y) ≤ M) :
    ∫ y in closedBall (0 : V) r, K y * f (z - y) ∂μ ≤ M := by
  calc ∫ y in closedBall (0 : V) r, K y * f (z - y) ∂μ
      ≤ ∫ y in closedBall (0 : V) r, K y * M ∂μ :=
        setIntegral_mono_on hf_int (hK_int.mul_const M) measurableSet_closedBall fun y hy ↦
          mul_le_mul_of_nonneg_left (hf_le y hy) (hK_nonneg y hy)
    _ = (∫ y in closedBall (0 : V) r, K y ∂μ) * M := integral_mul_const M K
    _ = M := by rw [hK_mass, one_mul]

/-- **Collar ordering lemma for radial mollifications**: combining a unit-mass mollification upper
bound, a convex log-radius profile with zero Lelong slope, a lower mollification comparison
`M_i r - η * ν_i r ≤ u_i r` with `ν_i → 0`, local chart comparison `M_j (r / 2) ≤ M_i r + S * r`,
and collar potential separation `ψ_i + Δ ≤ ψ_j` (`Δ > 0`), there exists `r₁ > 0` below which
`u^{(r)}_j - ψ_j ≤ u_i r - ψ_i - Δ / 2`. -/
theorem exists_radial_collar_ordering {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    [OpensMeasurableSpace V] {μ : Measure V} {K : ℝ → V → ℝ} {f : V → ℝ} {z : V}
    {Φ_j M_j M_i u_i ν_i : ℝ → ℝ} {T S η ψ_j ψ_i Δ : ℝ}
    (hΔ : 0 < Δ) (hconv_j : ConvexOn ℝ (Iio T) Φ_j)
    (hν_j : Tendsto (fun s : ℝ ↦ Φ_j s / s) atBot (𝓝 (0 : ℝ)))
    (hMj : ∀ᶠ r in 𝓝[>] (0 : ℝ), M_j r = Φ_j (Real.log r))
    (hν_i : Tendsto ν_i (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)))
    (hK : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∀ y ∈ closedBall (0 : V) r, 0 ≤ K r y) ∧
      IntegrableOn (K r) (closedBall (0 : V) r) μ ∧
      (∫ y in closedBall (0 : V) r, K r y ∂μ = 1) ∧
      IntegrableOn (fun y ↦ K r y * f (z - y)) (closedBall (0 : V) r) μ ∧
      ∀ y ∈ closedBall (0 : V) r, f (z - y) ≤ M_j r)
    (hcomp : ∀ᶠ r in 𝓝[>] (0 : ℝ), M_j (r / 2) ≤ M_i r + S * r)
    (hui : ∀ᶠ r in 𝓝[>] (0 : ℝ), M_i r - η * ν_i r ≤ u_i r)
    (hψ : ψ_i + Δ ≤ ψ_j) :
    ∃ r₁ > 0, ∀ r ∈ Ioo 0 r₁,
      (∫ y in closedBall (0 : V) r, K r y * f (z - y) ∂μ) - ψ_j ≤ u_i r - ψ_i - Δ / 2 := by
  have hosc := tendsto_radial_oscillation_zero_of_convexOn_Iio hconv_j hν_j hMj one_lt_two
  have hSr : Tendsto (fun r : ℝ ↦ S * r) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h0 : Tendsto (fun r : ℝ ↦ S * r) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa only [id_eq, mul_zero] using
        tendsto_const_nhds.mul (continuous_id.tendsto (0 : ℝ))
    exact h0.mono_left nhdsWithin_le_nhds
  have herr : Tendsto (fun r : ℝ ↦ (M_j r - M_j (r / 2)) + S * r + η * ν_i r)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [add_zero, mul_zero] using (hosc.add hSr).add (tendsto_const_nhds.mul hν_i)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∫ y in closedBall (0 : V) r, K r y * f (z - y) ∂μ) - ψ_j ≤ u_i r - ψ_i - Δ / 2 := by
    filter_upwards [hK, hcomp, hui, herr.eventually (Iic_mem_nhds (half_pos hΔ))] with
      r hKr hcr huir hsr
    have hmoll := integral_mul_le_of_le_on_closedBall hKr.1 hKr.2.1 hKr.2.2.1 hKr.2.2.2.1
      hKr.2.2.2.2
    linarith
  obtain ⟨r₁, hr₁, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  exact ⟨r₁, hr₁, fun r hr ↦ hIoo hr⟩

end LogConvexRadialSlope

/-! ### `[Nontrivial]` concrete witnesses -/

section Witnesses

/-- Strictly convex `C^∞` quadratic potential `x₀² + (3/2) x₁²` on `EuclideanSpace ℝ (Fin 2)`
with distinct Hessian eigenvalues `2` and `3`. -/
def quadPotential2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 + (3 / 2 : ℝ) * (x 1) ^ 2

/-- Definitional unfolding of `TauCeti.quadPotential2D`. -/
theorem quadPotential2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    quadPotential2D x = (x 0) ^ 2 + (3 / 2 : ℝ) * (x 1) ^ 2 := by
  rfl

private def diagOp2D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.single (0 : Fin 2) 1) +
    (3 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.single (1 : Fin 2) 1)

private lemma diagOp2D_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : diagOp2D v 0 = 2 * v 0 := by
  simp [diagOp2D]

private lemma diagOp2D_apply_one (v : EuclideanSpace ℝ (Fin 2)) : diagOp2D v 1 = 3 * v 1 := by
  simp [diagOp2D]

private lemma hasGradientAt_quadPotential2D (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt quadPotential2D (diagOp2D x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2)
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
    have h := hp0.pow 2
    convert h using 1
    ext v; simp
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (3 / 2 : ℝ) * (z 1) ^ 2)
      ((3 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    have h := (hp1.pow 2).const_mul (3 / 2 : ℝ)
    convert h using 1
    ext v; simp; ring
  have hadd : HasFDerivAt quadPotential2D
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (3 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := h0.add h1
  convert hadd using 1
  ext v
  rw [toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [diagOp2D_apply_zero, diagOp2D_apply_one]; ring

private lemma gradient_quadPotential2D : gradient quadPotential2D = ⇑diagOp2D :=
  funext fun x ↦ (hasGradientAt_quadPotential2D x).gradient

private lemma contDiff_quadPotential2D : ContDiff ℝ (⊤ : ℕ∞) quadPotential2D :=
  (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)))

private lemma strictConvexOn_quadPotential2D : StrictConvexOn ℝ univ quadPotential2D := by
  refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  have hdiff : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
    by_contra h; push Not at h
    exact hne (PiLp.ext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hsq : 0 < a * b * ((x 0 - y 0) ^ 2 + (3 / 2 : ℝ) * (x 1 - y 1) ^ 2) := by
    refine mul_pos (mul_pos ha hb) ?_
    rcases hdiff with h0 | h1
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 h0), sq_nonneg (x 1 - y 1)]
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 h1), sq_nonneg (x 0 - y 0)]
  have hid : a * quadPotential2D x + b * quadPotential2D y - quadPotential2D (a • x + b • y) =
      a * b * ((x 0 - y 0) ^ 2 + (3 / 2 : ℝ) * (x 1 - y 1) ^ 2) := by
    simp only [quadPotential2D_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show a = 1 - b by linarith]; ring
  simp only [smul_eq_mul]; linarith

private lemma diagOp2D_coercive (v : EuclideanSpace ℝ (Fin 2)) :
    2 * ‖v‖ ^ 2 ≤ ⟪diagOp2D v, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [star_trivial, diagOp2D_apply_zero, diagOp2D_apply_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (v 1)]

/-- Concrete Hessian matrix of `quadPotential2D` in the standard basis of `ℝ²`: `diag(2, 3)`. -/
theorem hessianMatrix_quadPotential2D (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix (EuclideanSpace.basisFun (Fin 2) ℝ) quadPotential2D x =
      Matrix.diagonal ![(2 : ℝ), 3] := by
  ext i j
  rw [hessianMatrix_def, LinearMap.toMatrix_apply,
    show hessianOperator quadPotential2D x = diagOp2D by
      rw [← fderiv_gradient, gradient_quadPotential2D, diagOp2D.fderiv]]
  simp only [EuclideanSpace.basisFun_toBasis, ContinuousLinearMap.coe_coe]
  fin_cases i <;> fin_cases j <;>
    simp [diagOp2D_apply_zero, diagOp2D_apply_one]

/-- Concrete witness for Hessian matrix inversion under Legendre duality:
`D²h(∇g x) = diag(2⁻¹, 3⁻¹)`. -/
theorem hessianMatrix_fenchelConjugate_quadPotential2D (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix (EuclideanSpace.basisFun (Fin 2) ℝ)
      (fun y ↦ (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (quadPotential2D z : EReal)) y).toReal)
      (gradient quadPotential2D x) = Matrix.diagonal ![(2 : ℝ)⁻¹, 3⁻¹] := by
  let e := continuousLinearEquivOfCoercive (by norm_num : (0 : ℝ) < 2) diagOp2D_coercive
  have hstr : HasStrictFDerivAt (gradient quadPotential2D) (e : _ →L[ℝ] _) x := by
    rw [gradient_quadPotential2D]; exact diagOp2D.hasStrictFDerivAt
  rw [strictConvexOn_quadPotential2D.hessianMatrix_fenchelConjugate_eq_inv
    (EuclideanSpace.basisFun (Fin 2) ℝ) (contDiff_quadPotential2D.differentiable (by simp)) hstr,
    hessianMatrix_quadPotential2D]
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Concrete witness for determinant inversion under Legendre duality: `det D²h(∇g x) = 6⁻¹`. -/
theorem det_hessianMatrix_fenchelConjugate_quadPotential2D (x : EuclideanSpace ℝ (Fin 2)) :
    (hessianMatrix (EuclideanSpace.basisFun (Fin 2) ℝ)
      (fun y ↦ (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun z ↦ (quadPotential2D z : EReal)) y).toReal)
      (gradient quadPotential2D x)).det = (6 : ℝ)⁻¹ := by
  rw [hessianMatrix_fenchelConjugate_quadPotential2D, Matrix.det_diagonal, Fin.prod_univ_two]
  norm_num

/-- Smooth hyperboloid potential `√(1 + ‖x‖²) - 1` on `EuclideanSpace ℝ (Fin 2)`. -/
def hyperboloidPotential2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2) - 1

/-- Definitional unfolding of `TauCeti.hyperboloidPotential2D`. -/
theorem hyperboloidPotential2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    hyperboloidPotential2D x = Real.sqrt (1 + ‖x‖ ^ 2) - 1 := by
  rfl

/-- Concrete witness for the compact `C⁰` bound from bounded gradient image: on `closedBall 0 R`,
`|hyperboloidPotential2D x| ≤ R`. -/
theorem abs_hyperboloidPotential2D_le {R : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :
    |hyperboloidPotential2D x| ≤ R := by
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasGradientAt hyperboloidPotential2D ((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • z) z := fun z ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hsq := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add (1 : ℝ)
    have hsub : HasFDerivAt hyperboloidPotential2D
        ((1 / (2 * Real.sqrt (1 + ‖z‖ ^ 2))) • ((2 : ℕ) • innerSL ℝ z)) z :=
      ((Real.hasDerivAt_sqrt (by positivity : 1 + ‖z‖ ^ 2 ≠ 0)).comp_hasFDerivAt z
        hsq).sub_const (1 : ℝ)
    convert hsub using 1
    ext v
    simp only [toDual_apply_apply, real_inner_smul_left, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      innerSL_apply_apply, smul_eq_mul]
    field_simp [(Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2)).ne']
  have hconv : ConvexOn ℝ univ hyperboloidPotential2D := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [hyperboloidPotential2D_def, smul_eq_mul]
    have hnorm : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb])
    have hcs : a * b * (1 + ‖u‖ * ‖v‖) ≤
        a * b * (Real.sqrt (1 + ‖u‖ ^ 2) * Real.sqrt (1 + ‖v‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left
        ((Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (‖u‖ - ‖v‖)])).trans_eq
          (Real.sqrt_mul (by positivity) _)) (mul_nonneg ha hb)
    have hsq_le : 1 + ‖a • u + b • v‖ ^ 2 ≤
        (a * Real.sqrt (1 + ‖u‖ ^ 2) + b * Real.sqrt (1 + ‖v‖ ^ 2)) ^ 2 := by
      have h1 : 1 + ‖a • u + b • v‖ ^ 2 ≤ (a + b) ^ 2 + (a * ‖u‖ + b * ‖v‖) ^ 2 := by
        rw [hab, one_pow]; nlinarith [norm_nonneg (a • u + b • v)]
      have hru : Real.sqrt (1 + ‖u‖ ^ 2) ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
      have hrv : Real.sqrt (1 + ‖v‖ ^ 2) ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
      have hexp : (a * Real.sqrt (1 + ‖u‖ ^ 2) + b * Real.sqrt (1 + ‖v‖ ^ 2)) ^ 2 =
          a ^ 2 * (1 + ‖u‖ ^ 2) + 2 * (a * b * (Real.sqrt (1 + ‖u‖ ^ 2) *
            Real.sqrt (1 + ‖v‖ ^ 2))) + b ^ 2 * (1 + ‖v‖ ^ 2) := by
        calc (a * Real.sqrt (1 + ‖u‖ ^ 2) + b * Real.sqrt (1 + ‖v‖ ^ 2)) ^ 2
            = a ^ 2 * Real.sqrt (1 + ‖u‖ ^ 2) ^ 2 + 2 * (a * b * (Real.sqrt (1 + ‖u‖ ^ 2) *
                Real.sqrt (1 + ‖v‖ ^ 2))) + b ^ 2 * Real.sqrt (1 + ‖v‖ ^ 2) ^ 2 := by ring
          _ = a ^ 2 * (1 + ‖u‖ ^ 2) + 2 * (a * b * (Real.sqrt (1 + ‖u‖ ^ 2) *
                Real.sqrt (1 + ‖v‖ ^ 2))) + b ^ 2 * (1 + ‖v‖ ^ 2) := by rw [hru, hrv]
      have hlhs : (a + b) ^ 2 + (a * ‖u‖ + b * ‖v‖) ^ 2 =
          a ^ 2 * (1 + ‖u‖ ^ 2) + 2 * (a * b * (1 + ‖u‖ * ‖v‖)) + b ^ 2 * (1 + ‖v‖ ^ 2) := by ring
      linarith
    linarith [Real.sqrt_le_iff.2 ⟨by positivity, hsq_le⟩]
  have hbd : ∀ z : EuclideanSpace ℝ (Fin 2), ‖gradient hyperboloidPotential2D z‖ ≤ 1 := fun z ↦ by
    rw [(hgrad z).gradient, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)),
      inv_mul_le_iff₀ (Real.sqrt_pos.2 (by positivity)), mul_one]
    exact Real.le_sqrt_of_sq_le (by linarith)
  simpa only [one_mul] using
    hconv.abs_le_mul_of_norm_gradient_le (fun z ↦ (hgrad z).differentiableAt)
      (by simp [hyperboloidPotential2D_def]) (by simp [(hgrad 0).gradient]) hbd Subset.rfl hx

/-- Unbounded convex nondecreasing logarithmic-radius profile `t ↦ -√(-t)` on `(-∞, 0)` with
zero Lelong slope `ν = 0`. -/
def negSqrtNeg (t : ℝ) : ℝ := -Real.sqrt (-t)

/-- Definitional unfolding of `TauCeti.negSqrtNeg`. -/
theorem negSqrtNeg_def (t : ℝ) : negSqrtNeg t = -Real.sqrt (-t) := by
  rfl

/-- `negSqrtNeg` diverges to `-∞` as `t → -∞` (nontrivial unbounded witness). -/
theorem tendsto_negSqrtNeg_atBot : Tendsto negSqrtNeg atBot atBot :=
  tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp tendsto_neg_atBot_atTop)

/-- `negSqrtNeg` is convex and nondecreasing on `(-∞, 0)` with zero asymptotic Lelong slope. -/
theorem tendsto_negSqrtNeg_div_zero :
    ConvexOn ℝ (Iio (0 : ℝ)) negSqrtNeg ∧ MonotoneOn negSqrtNeg (Iio (0 : ℝ)) ∧
      Tendsto (fun t : ℝ ↦ negSqrtNeg t / t) atBot (𝓝 (0 : ℝ)) := by
  have hconv : ConvexOn ℝ (Iio (0 : ℝ)) negSqrtNeg := by
    refine ⟨convex_Iio 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [negSqrtNeg_def, smul_eq_mul]
    have hconc := (Real.strictConcaveOn_sqrt.concaveOn).2
      (neg_nonneg.2 (le_of_lt hx)) (neg_nonneg.2 (le_of_lt hy)) ha hb hab
    simp only [smul_eq_mul] at hconc
    rw [show -(a * x + b * y) = a * (-x) + b * (-y) by ring]; linarith
  have hmono : MonotoneOn negSqrtNeg (Iio (0 : ℝ)) := fun _ _ _ _ hxy ↦ by
    simp only [negSqrtNeg_def, neg_le_neg_iff]; exact Real.sqrt_le_sqrt (neg_le_neg hxy)
  have hlim : Tendsto (fun t : ℝ ↦ negSqrtNeg t / t) atBot (𝓝 (0 : ℝ)) := by
    refine (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_neg_atBot_atTop)).congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    have hnt : 0 < -t := neg_pos.2 ht
    have hsq : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt hnt.le
    have hrt : Real.sqrt (-t) ≠ 0 := (Real.sqrt_pos.2 hnt).ne'
    simp only [Function.comp_apply, negSqrtNeg_def]
    field_simp [ht.ne, hrt]; linarith
  exact ⟨hconv, hmono, hlim⟩

/-- Concrete witness for zero-Lelong-slope oscillation vanishing. -/
theorem tendsto_negSqrtNeg_oscillation_zero :
    Tendsto (fun t : ℝ ↦ negSqrtNeg t - negSqrtNeg (t - Real.log 2)) atBot (𝓝 (0 : ℝ)) ∧
      Tendsto (fun r : ℝ ↦ negSqrtNeg (Real.log r) - negSqrtNeg (Real.log (r / 2)))
        (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  obtain ⟨hconv, -, hlim⟩ := tendsto_negSqrtNeg_div_zero
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨by simpa only [div_mul_cancel₀ _ hlog2.ne', zero_mul] using
      (tendsto_sub_div_atBot_of_convexOn_Iio hconv hlim hlog2).mul_const (Real.log 2),
    tendsto_radial_oscillation_zero_of_convexOn_Iio hconv hlim (Eventually.of_forall fun _ ↦ rfl)
      one_lt_two⟩

end Witnesses

end TauCeti
