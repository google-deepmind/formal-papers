/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Shifted Secant Operators, Mean Hessian Matrices, and Rayleigh Pencil Bounds

This module develops the rank-one shifted secant operator and symmetric mean Hessian matrix
associated with a strongly convex function whose gradient is Lipschitz continuous, proved under
standard Lean axioms without assuming second-order differentiability. Given a real inner product
space `E`, scalars `μ ≤ L`, and vectors `u, v : E` satisfying the shifted cocoercivity inequality
`‖v - μ • u‖ ^ 2 ≤ (L - μ) * ⟪v - μ • u, u⟫_ℝ`, the rank-one perturbation
`Optimization.secantOperator μ u v` of `μ • id` is self-adjoint, maps `u` to `v`, and has Rayleigh
quotient trapped in `[μ, L]`. Applying Baillon–Haddad cocoercivity to the quadratically shifted
potential `z ↦ f z - μ / 2 * ‖z‖ ^ 2` yields the Hilbert-space and finite-dimensional symmetric
matrix forms of the Mean Hessian Theorem, together with spectral norm (`L2Operator`) bounds for
symmetric matrix pencils and non-`C²` / non-convex sharpness witnesses.

## Main declarations

* `Optimization.secantOperator`, `Optimization.secantOperator_def`,
  `Optimization.secantOperator_apply`, `Optimization.inner_secantOperator_left`,
  `Optimization.secantOperator_eq_target`, `Optimization.le_inner_secantOperator_self`,
  `Optimization.inner_secantOperator_self_le`.
* `Optimization.inner_grad_sub_smul_nonneg`, `Optimization.norm_grad_sub_smul_sq_le`,
  `Optimization.secantOperator_hasGradientAt_eq`,
  `Optimization.exists_secantOperator_of_strongConvexOn`.
* `Optimization.meanHessianMatrix`, `Optimization.meanHessianMatrix_def`,
  `Optimization.meanHessianMatrix_apply`, `Optimization.isSymm_meanHessianMatrix`,
  `Optimization.isHermitian_meanHessianMatrix`,
  `Optimization.toEuclideanLin_meanHessianMatrix_apply`,
  `Optimization.posSemidef_meanHessianMatrix_sub_smul`,
  `Optimization.posSemidef_smul_sub_meanHessianMatrix`,
  `Optimization.toEuclideanLin_meanHessianMatrix_sub`,
  `Optimization.exists_meanHessianMatrix_of_hasGradientAt`,
  `Optimization.exists_meanHessianMatrix`.
* `Optimization.l2_opNorm_le_max_abs_of_rayleigh_sandwich`,
  `Optimization.l2_opNorm_one_sub_smul_le`, `Optimization.l2_opNorm_sub_smul_le`.
* `Optimization.piecewiseQuad_meanHessian_witness`,
  `Optimization.not_exists_posSemidef_secant_neg_half_norm_sq`.

## Source correspondence

* Y. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer (2018), Section 2.1.3
  (shifted potential cocoercivity for strongly convex functions with Lipschitz gradients).
* E. G. Larsson and N. Michelusi, *IEEE Open Journal of Signal Processing* (2025), Mean Hessian
  Theorem for `C¹` strongly convex smooth functions via rank-one secant operators.

## References

* Muhammad Faraz Ul Abrar, Nicolò Michelusi, Erik G. Larsson, *Distributed Optimization with
  Streaming Data: A Temporal Weighting Perspective*, arXiv:2608.09565 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal

namespace Optimization

section SecantOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rank-one shifted secant operator on a real inner product space `E`. For `w = v - μ • u`, it
equals `μ • id + ⟪w, u⟫_ℝ⁻¹ • (innerSL ℝ w).smulRight w` when `0 < ⟪w, u⟫_ℝ`, and `μ • id`
otherwise. -/
noncomputable def secantOperator (μ : ℝ) (u v : E) : E →L[ℝ] E :=
  let w := v - μ • u
  if 0 < ⟪w, u⟫_ℝ then
    μ • ContinuousLinearMap.id ℝ E + (⟪w, u⟫_ℝ)⁻¹ • (innerSL ℝ w).smulRight w
  else
    μ • ContinuousLinearMap.id ℝ E

theorem secantOperator_def (μ : ℝ) (u v : E) :
    secantOperator μ u v =
      if 0 < ⟪v - μ • u, u⟫_ℝ then
        μ • ContinuousLinearMap.id ℝ E +
          (⟪v - μ • u, u⟫_ℝ)⁻¹ • (innerSL ℝ (v - μ • u)).smulRight (v - μ • u)
      else
        μ • ContinuousLinearMap.id ℝ E := by
  rfl

@[simp]
theorem secantOperator_apply (μ : ℝ) (u v z : E) :
    secantOperator μ u v z =
      if 0 < ⟪v - μ • u, u⟫_ℝ then
        μ • z + (⟪v - μ • u, u⟫_ℝ)⁻¹ • (⟪v - μ • u, z⟫_ℝ • (v - μ • u))
      else
        μ • z := by
  rw [secantOperator_def]
  split_ifs <;> rfl

/-- `secantOperator μ u v` is symmetric with respect to the real inner product on `E`. -/
theorem inner_secantOperator_left (μ : ℝ) (u v x y : E) :
    ⟪secantOperator μ u v x, y⟫_ℝ = ⟪x, secantOperator μ u v y⟫_ℝ := by
  simp only [secantOperator_apply]
  split_ifs with h
  · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm x (v - μ • u)]
    ring
  · simp only [real_inner_smul_left, real_inner_smul_right]

/-- Exact secant identity `secantOperator μ u v u = v` under shifted cocoercivity
`‖v - μ • u‖ ^ 2 ≤ (L - μ) * ⟪v - μ • u, u⟫_ℝ` with `μ ≤ L`. -/
theorem secantOperator_eq_target {μ L : ℝ} {u v : E} (hμL : μ ≤ L)
    (hcoco : ‖v - μ • u‖ ^ 2 ≤ (L - μ) * ⟪v - μ • u, u⟫_ℝ) :
    secantOperator μ u v u = v := by
  rw [secantOperator_apply]
  split_ifs with hpos
  · rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, add_sub_cancel]
  · have hw0 : ‖v - μ • u‖ ^ 2 ≤ 0 := by
      have hnonpos : ⟪v - μ • u, u⟫_ℝ ≤ 0 := le_of_not_gt hpos
      have hmul : (L - μ) * ⟪v - μ • u, u⟫_ℝ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hμL) hnonpos
      exact hcoco.trans hmul
    have hnorm0 : ‖v - μ • u‖ = 0 := by
      nlinarith [norm_nonneg (v - μ • u)]
    have hveq : v - μ • u = 0 := norm_eq_zero.mp hnorm0
    exact (sub_eq_zero.mp hveq).symm

/-- Unconditional lower Rayleigh bound `μ * ‖z‖ ^ 2 ≤ ⟪secantOperator μ u v z, z⟫_ℝ`. -/
theorem le_inner_secantOperator_self (μ : ℝ) (u v z : E) :
    μ * ‖z‖ ^ 2 ≤ ⟪secantOperator μ u v z, z⟫_ℝ := by
  rw [secantOperator_apply]
  split_ifs with hpos
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hnn : 0 ≤ (⟪v - μ • u, u⟫_ℝ)⁻¹ * (⟪v - μ • u, z⟫_ℝ * ⟪v - μ • u, z⟫_ℝ) :=
      mul_nonneg (inv_nonneg.mpr hpos.le) (mul_self_nonneg _)
    linarith
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- Upper Rayleigh bound `⟪secantOperator μ u v z, z⟫_ℝ ≤ L * ‖z‖ ^ 2` under `μ ≤ L` and shifted
cocoercivity `‖v - μ • u‖ ^ 2 ≤ (L - μ) * ⟪v - μ • u, u⟫_ℝ`. -/
theorem inner_secantOperator_self_le {μ L : ℝ} {u v : E} (hμL : μ ≤ L)
    (hcoco : ‖v - μ • u‖ ^ 2 ≤ (L - μ) * ⟪v - μ • u, u⟫_ℝ) (z : E) :
    ⟪secantOperator μ u v z, z⟫_ℝ ≤ L * ‖z‖ ^ 2 := by
  rw [secantOperator_apply]
  split_ifs with hpos
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hcs : ⟪v - μ • u, z⟫_ℝ * ⟪v - μ • u, z⟫_ℝ ≤ ‖v - μ • u‖ ^ 2 * ‖z‖ ^ 2 := by
      have habs := abs_real_inner_le_norm (v - μ • u) z
      have hlo := neg_abs_le ⟪v - μ • u, z⟫_ℝ
      have hhi := le_abs_self ⟪v - μ • u, z⟫_ℝ
      nlinarith [norm_nonneg (v - μ • u), norm_nonneg z]
    have hstep : ⟪v - μ • u, z⟫_ℝ * ⟪v - μ • u, z⟫_ℝ ≤
        (L - μ) * ⟪v - μ • u, u⟫_ℝ * ‖z‖ ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_right hcoco (sq_nonneg _))
    have hdiv : (⟪v - μ • u, u⟫_ℝ)⁻¹ * (⟪v - μ • u, z⟫_ℝ * ⟪v - μ • u, z⟫_ℝ) ≤
        (L - μ) * ‖z‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hpos.le)
      have hcancel : (⟪v - μ • u, u⟫_ℝ)⁻¹ * ((L - μ) * ⟪v - μ • u, u⟫_ℝ * ‖z‖ ^ 2) =
          (L - μ) * ‖z‖ ^ 2 := by
        field_simp [hpos.ne']
      linarith
    linarith
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_le_mul_of_nonneg_right hμL (sq_nonneg _)

private lemma norm_innerSL_sub_le (u v : E) :
    ‖innerSL ℝ u - innerSL ℝ v‖ ≤ ‖u - v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  rw [← map_sub, innerSL_apply_apply, Real.norm_eq_abs]
  exact abs_real_inner_le_norm (u - v) z

end SecantOperator

section ShiftedCocoercivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma shifted_quad_upper_bound {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hg : ∀ z, HasGradientAt f (g z) z) (hL : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (u v : E) :
    (f v - μ / 2 * ‖v‖ ^ 2) ≤
      (f u - μ / 2 * ‖u‖ ^ 2) + ⟪g u - μ • u, v - u⟫_ℝ + (L - μ) / 2 * ‖v - u‖ ^ 2 := by
  have hd : ∀ z ∈ (univ : Set E), HasFDerivWithinAt f (innerSL ℝ (g z)) univ z :=
    fun z _ ↦ (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg z)).hasFDerivWithinAt
  have hlip : ∀ a ∈ (univ : Set E), ∀ b ∈ (univ : Set E),
      ‖innerSL ℝ (g a) - innerSL ℝ (g b)‖ ≤ L * ‖a - b‖ :=
    fun a _ b _ ↦ (norm_innerSL_sub_le (g a) (g b)).trans (hL a b)
  have hdesc : f v ≤ f u + ⟪g u, v - u⟫_ℝ + L / 2 * ‖v - u‖ ^ 2 := by
    simpa [innerSL_apply_apply] using le_add_fderiv_add_div_two convex_univ hd hlip trivial trivial
  have hnorm_id : ‖v‖ ^ 2 - ‖u‖ ^ 2 - 2 * ⟪u, v - u⟫_ℝ = ‖v - u‖ ^ 2 := by
    have hexp : ‖v‖ ^ 2 = ‖u + (v - u)‖ ^ 2 := by congr 1; abel_nf
    rw [hexp, norm_add_sq_real]
    ring
  rw [inner_sub_left, real_inner_smul_left]
  linarith [congrArg (fun t ↦ μ / 2 * t) hnorm_id]

/-- Monotonicity of the `μ`-shifted gradient `(g y - g x) - μ • (y - x)` for a `μ`-strongly convex
differentiable potential `f`. -/
theorem inner_grad_sub_smul_nonneg {μ : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn Set.univ μ f) (hg : ∀ z, HasGradientAt f (g z) z) (x y : E) :
    0 ≤ ⟪(g y - g x) - μ • (y - x), y - x⟫_ℝ := by
  have hmono := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hg z)).mp hf x trivial y trivial
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

/-- **Shifted gradient cocoercivity** (Nesterov): if `f : E → ℝ` is `μ`-strongly convex on
`Set.univ` with `L`-Lipschitz gradient `g` and `μ ≤ L`, then
`‖(g y - g x) - μ • (y - x)‖ ^ 2 ≤ (L - μ) * ⟪(g y - g x) - μ • (y - x), y - x⟫_ℝ`. -/
theorem norm_grad_sub_smul_sq_le {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn Set.univ μ f) (hg : ∀ z, HasGradientAt f (g z) z)
    (hL : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (hμL : μ ≤ L) (x y : E) :
    ‖(g y - g x) - μ • (y - x)‖ ^ 2 ≤
      (L - μ) * ⟪(g y - g x) - μ • (y - x), y - x⟫_ℝ := by
  let φ : E → ℝ := fun z ↦ f z - μ / 2 * ‖z‖ ^ 2
  let h : E → E := fun z ↦ g z - μ • z
  have hφ_conv : ConvexOn ℝ Set.univ φ := TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hf
  have hφ_deriv : ∀ z, HasFDerivAt φ (innerSL ℝ (h z)) z := fun z ↦
    TauCeti.hasFDerivAt_sub_half_mul_norm_sq (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg z))
  have hφ_ub : ∀ u v, φ v ≤ φ u + ⟪h u, v - u⟫_ℝ + (L - μ) / 2 * ‖v - u‖ ^ 2 :=
    fun u v ↦ shifted_quad_upper_bound hg hL u v
  have hdiff : (g y - g x) - μ • (y - x) = h y - h x := by
    dsimp only [h]
    rw [smul_sub]
    abel
  rw [hdiff]
  rcases hμL.eq_or_lt with rfl | hlt
  · have hφ_eq : ∀ z, φ z = φ 0 + (innerSL ℝ (h 0)) z := by
      intro z
      have hlo : φ 0 + ⟪h 0, z - 0⟫_ℝ ≤ φ z :=
        hφ_conv.add_inner_le_of_hasFDerivAt (hφ_deriv 0) z
      have hhi : φ z ≤ φ 0 + ⟪h 0, z - 0⟫_ℝ + (μ - μ) / 2 * ‖z - 0‖ ^ 2 := hφ_ub 0 z
      simp only [sub_zero, sub_self, zero_div, zero_mul, add_zero, innerSL_apply_apply]
        at hlo hhi ⊢
      exact le_antisymm hhi hlo
    have hconst : ∀ z, h z = h 0 := by
      intro z
      have hd_aff : HasFDerivAt (fun w ↦ φ 0 + (innerSL ℝ (h 0)) w) (innerSL ℝ (h 0)) z :=
        ((hasFDerivAt_const (φ 0) z).add (innerSL ℝ (h 0)).hasFDerivAt).congr_fderiv (zero_add _)
      have hd_eq : HasFDerivAt φ (innerSL ℝ (h 0)) z :=
        hd_aff.congr_of_eventuallyEq (Filter.Eventually.of_forall hφ_eq)
      exact innerSL_inj.mp ((hφ_deriv z).unique hd_eq)
    rw [hconst y, hconst x, sub_self]
    simp
  · have hpos : 0 < L - μ := sub_pos.mpr hlt
    exact TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hpos hφ_conv hφ_deriv hφ_ub y x

/-- Exact secant action `secantOperator μ (y - x) (g y - g x) (y - x) = g y - g x` for a
`μ`-strongly convex differentiable function with `L`-Lipschitz gradient (`μ ≤ L`). -/
theorem secantOperator_hasGradientAt_eq {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn Set.univ μ f) (hg : ∀ z, HasGradientAt f (g z) z)
    (hL : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (hμL : μ ≤ L) (x y : E) :
    secantOperator μ (y - x) (g y - g x) (y - x) = g y - g x :=
  secantOperator_eq_target hμL (norm_grad_sub_smul_sq_le hf hg hL hμL x y)

/-- **Mean Hessian Operator Theorem** on a real Hilbert space: for any `μ`-strongly convex
differentiable potential `f : E → ℝ` with `L`-Lipschitz gradient `g` (`μ ≤ L`) and any `x, y : E`,
there exists a bounded self-adjoint linear operator `A : E →L[ℝ] E` with Rayleigh quotient in
`[μ, L]` satisfying `A (y - x) = g y - g x`. -/
theorem exists_secantOperator_of_strongConvexOn {μ L : ℝ} {f : E → ℝ} {g : E → E}
    (hf : StrongConvexOn Set.univ μ f) (hg : ∀ z, HasGradientAt f (g z) z)
    (hL : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (hμL : μ ≤ L) (x y : E) :
    ∃ A : E →L[ℝ] E,
      (∀ z₁ z₂, ⟪A z₁, z₂⟫_ℝ = ⟪z₁, A z₂⟫_ℝ) ∧
      (∀ z, μ * ‖z‖ ^ 2 ≤ ⟪A z, z⟫_ℝ ∧ ⟪A z, z⟫_ℝ ≤ L * ‖z‖ ^ 2) ∧
      A (y - x) = g y - g x := by
  have hcoco := norm_grad_sub_smul_sq_le hf hg hL hμL x y
  refine ⟨secantOperator μ (y - x) (g y - g x), ?_, ?_, ?_⟩
  · exact inner_secantOperator_left μ (y - x) (g y - g x)
  · exact fun z ↦ ⟨le_inner_secantOperator_self μ (y - x) (g y - g x) z,
      inner_secantOperator_self_le hμL hcoco z⟩
  · exact secantOperator_eq_target hμL hcoco

end ShiftedCocoercivity

section MeanHessianMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_eq_dotProduct (M : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin z, z⟫_ℝ = star z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin]
  simp only [star_trivial, dotProduct, mul_comm]

private lemma posSemidef_iff_inner_toEuclideanLin {M : Matrix ι ι ℝ} :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ z : EuclideanSpace ℝ ι, 0 ≤ ⟪M.toEuclideanLin z, z⟫_ℝ := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine and_congr_right fun _ ↦ ⟨fun h z ↦ ?_, fun h v ↦ ?_⟩
  · rw [inner_toEuclideanLin_eq_dotProduct]
    exact h z.ofLp
  · have hv := h (WithLp.toLp 2 v)
    rwa [inner_toEuclideanLin_eq_dotProduct, WithLp.ofLp_toLp] at hv

private lemma toEuclideanLin_vecMulVec_apply (w z : EuclideanSpace ℝ ι) :
    (Matrix.vecMulVec w.ofLp w.ofLp).toEuclideanLin z = ⟪w, z⟫_ℝ • w := by
  ext i
  rw [Matrix.ofLp_toLpLin]
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Symmetric rank-one shifted secant ("mean Hessian") matrix on `EuclideanSpace ℝ ι` associated
with a vector field `g` and points `x, y`. -/
noncomputable def meanHessianMatrix (μ : ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x y : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  let u := y - x
  let w := (g y - g x) - μ • u
  if 0 < ⟪w, u⟫_ℝ then
    μ • (1 : Matrix ι ι ℝ) + (⟪w, u⟫_ℝ)⁻¹ • Matrix.vecMulVec w.ofLp w.ofLp
  else
    μ • (1 : Matrix ι ι ℝ)

theorem meanHessianMatrix_def (μ : ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x y : EuclideanSpace ℝ ι) :
    meanHessianMatrix μ g x y =
      if 0 < ⟪(g y - g x) - μ • (y - x), y - x⟫_ℝ then
        μ • (1 : Matrix ι ι ℝ) +
          (⟪(g y - g x) - μ • (y - x), y - x⟫_ℝ)⁻¹ •
            Matrix.vecMulVec ((g y - g x) - μ • (y - x)).ofLp ((g y - g x) - μ • (y - x)).ofLp
      else
        μ • (1 : Matrix ι ι ℝ) := by
  rfl

@[simp]
theorem meanHessianMatrix_apply (μ : ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x y : EuclideanSpace ℝ ι) (i j : ι) :
    meanHessianMatrix μ g x y i j =
      if 0 < ⟪(g y - g x) - μ • (y - x), y - x⟫_ℝ then
        μ * (1 : Matrix ι ι ℝ) i j +
          (⟪(g y - g x) - μ • (y - x), y - x⟫_ℝ)⁻¹ *
            (((g y - g x) - μ • (y - x)).ofLp i * ((g y - g x) - μ • (y - x)).ofLp j)
      else
        μ * (1 : Matrix ι ι ℝ) i j := by
  rw [meanHessianMatrix_def]
  split_ifs <;> simp [Matrix.vecMulVec_apply]

/-- `meanHessianMatrix μ g x y` is symmetric. -/
theorem isSymm_meanHessianMatrix (μ : ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x y : EuclideanSpace ℝ ι) :
    (meanHessianMatrix μ g x y).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, meanHessianMatrix_apply,
    Matrix.isSymm_one.apply i j]
  split_ifs <;> ring

/-- `meanHessianMatrix μ g x y` is Hermitian over `ℝ`. -/
theorem isHermitian_meanHessianMatrix (μ : ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x y : EuclideanSpace ℝ ι) :
    (meanHessianMatrix μ g x y).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_meanHessianMatrix μ g x y)

/-- Action of `(meanHessianMatrix μ g x y).toEuclideanLin` coincides with
`secantOperator μ (y - x) (g y - g x)`. -/
theorem toEuclideanLin_meanHessianMatrix_apply (μ : ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x y z : EuclideanSpace ℝ ι) :
    (meanHessianMatrix μ g x y).toEuclideanLin z =
      secantOperator μ (y - x) (g y - g x) z := by
  rw [meanHessianMatrix_def, secantOperator_apply]
  set w : EuclideanSpace ℝ ι := (g y - g x) - μ • (y - x)
  split_ifs with hpos
  · rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      toEuclideanLin_vecMulVec_apply w z]
  · rw [map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Unconditional Loewner lower bound `(meanHessianMatrix μ g x y - μ • 1).PosSemidef`. -/
theorem posSemidef_meanHessianMatrix_sub_smul (μ : ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x y : EuclideanSpace ℝ ι) :
    (meanHessianMatrix μ g x y - μ • (1 : Matrix ι ι ℝ)).PosSemidef := by
  rw [posSemidef_iff_inner_toEuclideanLin]
  refine ⟨(isHermitian_meanHessianMatrix μ g x y).sub
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul μ)), fun z ↦ ?_⟩
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    Matrix.toLpLin_one, LinearMap.id_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, toEuclideanLin_meanHessianMatrix_apply]
  linarith [le_inner_secantOperator_self μ (y - x) (g y - g x) z]

/-- Loewner upper bound `(L • 1 - meanHessianMatrix μ g x y).PosSemidef` for a `μ`-strongly convex
differentiable potential with `L`-Lipschitz gradient (`μ ≤ L`). -/
theorem posSemidef_smul_sub_meanHessianMatrix {μ L : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : StrongConvexOn Set.univ μ f) (hg : ∀ z, HasGradientAt f (g z) z)
    (hL : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (hμL : μ ≤ L)
    (x y : EuclideanSpace ℝ ι) :
    (L • (1 : Matrix ι ι ℝ) - meanHessianMatrix μ g x y).PosSemidef := by
  rw [posSemidef_iff_inner_toEuclideanLin]
  refine ⟨(Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_one.smul L)).sub
    (isHermitian_meanHessianMatrix μ g x y), fun z ↦ ?_⟩
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    Matrix.toLpLin_one, LinearMap.id_apply, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, toEuclideanLin_meanHessianMatrix_apply]
  have hcoco := norm_grad_sub_smul_sq_le hf hg hL hμL x y
  linarith [inner_secantOperator_self_le hμL hcoco z]

/-- Exact secant identity `(meanHessianMatrix μ g x y).toEuclideanLin (y - x) = g y - g x` for a
`μ`-strongly convex differentiable potential with `L`-Lipschitz gradient (`μ ≤ L`). -/
theorem toEuclideanLin_meanHessianMatrix_sub {μ L : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : StrongConvexOn Set.univ μ f) (hg : ∀ z, HasGradientAt f (g z) z)
    (hL : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (hμL : μ ≤ L)
    (x y : EuclideanSpace ℝ ι) :
    (meanHessianMatrix μ g x y).toEuclideanLin (y - x) = g y - g x := by
  rw [toEuclideanLin_meanHessianMatrix_apply]
  exact secantOperator_hasGradientAt_eq hf hg hL hμL x y

/-- **Symmetric Matrix Mean Hessian Theorem** (`HasGradientAt` form): for `f` `μ`-strongly convex
on `Set.univ` with `L`-Lipschitz gradient `g` (`μ ≤ L`) and any `x, y`, there exists a symmetric
matrix `A` with `μ • 1 ≤ A ≤ L • 1` in the Loewner order satisfying
`A.toEuclideanLin (y - x) = g y - g x`. -/
theorem exists_meanHessianMatrix_of_hasGradientAt {μ L : ℝ}
    {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : StrongConvexOn Set.univ μ f) (hg : ∀ z, HasGradientAt f (g z) z)
    (hL : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖) (hμL : μ ≤ L)
    (x y : EuclideanSpace ℝ ι) :
    ∃ A : Matrix ι ι ℝ,
      A.IsSymm ∧
      (A - μ • (1 : Matrix ι ι ℝ)).PosSemidef ∧
      (L • (1 : Matrix ι ι ℝ) - A).PosSemidef ∧
      A.toEuclideanLin (y - x) = g y - g x :=
  ⟨meanHessianMatrix μ g x y,
    isSymm_meanHessianMatrix μ g x y,
    posSemidef_meanHessianMatrix_sub_smul μ g x y,
    posSemidef_smul_sub_meanHessianMatrix hf hg hL hμL x y,
    toEuclideanLin_meanHessianMatrix_sub hf hg hL hμL x y⟩

/-- **Symmetric Matrix Mean Hessian Theorem** (`Differentiable` and `gradient` form): for a
differentiable `μ`-strongly convex function `f` whose `gradient f` is `L_nn`-Lipschitz (`μ ≤ L_nn`),
there exists a symmetric matrix `A` with `μ • 1 ≤ A ≤ L_nn • 1` in the Loewner order such that
`A.toEuclideanLin (y - x) = gradient f y - gradient f x`. -/
theorem exists_meanHessianMatrix {μ : ℝ} {L_nn : ℝ≥0}
    {f : EuclideanSpace ℝ ι → ℝ}
    (hf : StrongConvexOn Set.univ μ f) (hf_diff : Differentiable ℝ f)
    (hL : LipschitzWith L_nn (gradient f)) (hμL : μ ≤ (L_nn : ℝ))
    (x y : EuclideanSpace ℝ ι) :
    ∃ A : Matrix ι ι ℝ,
      A.IsSymm ∧
      (A - μ • (1 : Matrix ι ι ℝ)).PosSemidef ∧
      ((L_nn : ℝ) • (1 : Matrix ι ι ℝ) - A).PosSemidef ∧
      A.toEuclideanLin (y - x) = gradient f y - gradient f x :=
  exists_meanHessianMatrix_of_hasGradientAt hf (fun z ↦ (hf_diff z).hasGradientAt)
    (lipschitzWith_iff_norm_sub_le.mp hL) hμL x y

end MeanHessianMatrix

section SpectralNormSandwich

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Rayleigh sandwich bound for the `L²` operator norm of a symmetric matrix:** if `S.IsSymm`
and `a * ‖z‖ ^ 2 ≤ ⟪S.toEuclideanLin z, z⟫_ℝ ≤ b * ‖z‖ ^ 2` for every `z`, then
`‖S‖ ≤ max |a| |b|`. -/
theorem l2_opNorm_le_max_abs_of_rayleigh_sandwich {S : Matrix ι ι ℝ} {a b : ℝ}
    (hS : S.IsSymm)
    (hray : ∀ z : EuclideanSpace ℝ ι,
      a * ‖z‖ ^ 2 ≤ ⟪S.toEuclideanLin z, z⟫_ℝ ∧ ⟪S.toEuclideanLin z, z⟫_ℝ ≤ b * ‖z‖ ^ 2) :
    ‖S‖ ≤ max |a| |b| := by
  have hH : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS
  rw [hH.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg a))).mpr fun j ↦ ?_
  let v := hH.eigenvectorBasis j
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
  have hv_eq : ⟪S.toEuclideanLin v, v⟫_ℝ = hH.eigenvalues j := by
    rw [hH.toEuclideanLin_eigenvectorBasis, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv_norm]
    simp
  have hbds := hray v
  rw [hv_norm, hv_eq, one_pow, mul_one, mul_one] at hbds
  rw [Real.norm_eq_abs]
  rcases le_or_gt 0 (hH.eigenvalues j) with hnn | hneg
  · rw [abs_of_nonneg hnn]
    exact hbds.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))
  · rw [abs_of_neg hneg]
    have hna : -hH.eigenvalues j ≤ -a := neg_le_neg hbds.1
    exact hna.trans ((neg_le_abs a).trans (le_max_left |a| |b|))

/-- **Spectral norm bound for a general symmetric matrix pencil `M - η • A`:** if `M` has Rayleigh
quotient in `[m_min, m_max]`, `(A - μ • 1).PosSemidef`, `(L • 1 - A).PosSemidef`, and `0 ≤ η`, then
`‖M - η • A‖ ≤ max |m_max - η * μ| |m_min - η * L|`. -/
theorem l2_opNorm_sub_smul_le {M A : Matrix ι ι ℝ} {m_min m_max μ L η : ℝ}
    (hM : M.IsSymm) (hA : A.IsSymm)
    (hA_lo : (A - μ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hA_hi : (L • (1 : Matrix ι ι ℝ) - A).PosSemidef)
    (hη : 0 ≤ η)
    (hM_ray : ∀ z : EuclideanSpace ℝ ι,
      m_min * ‖z‖ ^ 2 ≤ ⟪M.toEuclideanLin z, z⟫_ℝ ∧
        ⟪M.toEuclideanLin z, z⟫_ℝ ≤ m_max * ‖z‖ ^ 2) :
    ‖M - η • A‖ ≤ max |m_max - η * μ| |m_min - η * L| := by
  rw [max_comm]
  refine l2_opNorm_le_max_abs_of_rayleigh_sandwich (hM.sub (hA.smul η)) fun z ↦ ?_
  have hlo_z := (posSemidef_iff_inner_toEuclideanLin.mp hA_lo).2 z
  have hhi_z := (posSemidef_iff_inner_toEuclideanLin.mp hA_hi).2 z
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
    LinearMap.id_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hlo_z
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.toLpLin_one,
    LinearMap.id_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hhi_z
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_left,
    real_inner_smul_left]
  have hMz := hM_ray z
  constructor
  · nlinarith
  · nlinarith

/-- **Spectral norm contraction bound for `1 - η • A`:** if `A` is symmetric with
`μ • 1 ≤ A ≤ L • 1` in the Loewner order and `0 ≤ η`, then
`‖1 - η • A‖ ≤ max |1 - η * μ| |1 - η * L|`. -/
theorem l2_opNorm_one_sub_smul_le {A : Matrix ι ι ℝ} {μ L η : ℝ}
    (hA : A.IsSymm)
    (hA_lo : (A - μ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hA_hi : (L • (1 : Matrix ι ι ℝ) - A).PosSemidef)
    (hη : 0 ≤ η) :
    ‖(1 : Matrix ι ι ℝ) - η • A‖ ≤ max |1 - η * μ| |1 - η * L| :=
  l2_opNorm_sub_smul_le Matrix.isSymm_one hA hA_lo hA_hi hη fun z ↦ by
    rw [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]
    exact ⟨le_rfl, le_rfl⟩

end SpectralNormSandwich

section Benchmarks

private lemma hasDerivAt_half_max_zero_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * max 0 s ^ 2) (max 0 t) t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hev : (fun s : ℝ ↦ (1 / 2 : ℝ) * max 0 s ^ 2) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [gt_mem_nhds hneg] with s hs
      simp [max_eq_left hs.le]
    simpa [max_eq_left hneg.le] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < 2 * c)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [zero_add, max_self, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, smul_zero,
      Real.norm_eq_abs]
    rcases le_or_gt h 0 with hh0 | hh0
    · rw [max_eq_left hh0]
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, abs_zero]
      positivity
    · rw [max_eq_right hh0.le, abs_of_nonneg (by positivity), abs_of_pos hh0]
      rw [abs_of_pos hh0] at hh
      nlinarith
  · have hev : (fun s : ℝ ↦ (1 / 2 : ℝ) * max 0 s ^ 2) =ᶠ[𝓝 t]
        fun s ↦ (1 / 2 : ℝ) * s ^ 2 := by
      filter_upwards [lt_mem_nhds hpos] with s hs
      simp [max_eq_right hs.le]
    have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
      convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1
      ring
    simpa [max_eq_right hpos.le] using hd.congr_of_eventuallyEq hev

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma not_differentiableAt_add_max_zero :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ t + max 0 t) 0 := by
  intro hd
  set d : ℝ := deriv (fun t : ℝ ↦ t + max 0 t) 0
  have hlo := (hasDerivAt_iff_isLittleO_nhds_zero.mp hd.hasDerivAt)
  have hev := (Asymptotics.isLittleO_iff.mp hlo) (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hr_dist_pos : dist r 0 < δ := by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact half_lt_self hδ_pos
  have hr_dist_neg : dist (-r) 0 < δ := by
    rw [dist_zero_right, norm_neg, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact half_lt_self hδ_pos
  have hp := hδ hr_dist_pos
  have hn := hδ hr_dist_neg
  simp only [zero_add, max_self, sub_zero, smul_eq_mul, Real.norm_eq_abs] at hp hn
  rw [max_eq_right hr_pos.le, abs_of_pos hr_pos] at hp
  rw [max_eq_left (neg_nonpos.mpr hr_pos.le), add_zero, abs_neg, abs_of_pos hr_pos] at hn
  have hp' : |(2 - d) * r| ≤ 1 / 4 * r := by
    convert hp using 2; ring
  have hn' : |(d - 1) * r| ≤ 1 / 4 * r := by
    convert hn using 2; ring
  rw [abs_mul, abs_of_pos hr_pos] at hp' hn'
  have h1 : |2 - d| ≤ 1 / 4 := le_of_mul_le_mul_right hp' hr_pos
  have h2 : |d - 1| ≤ 1 / 4 := le_of_mul_le_mul_right hn' hr_pos
  have htri : (1 : ℝ) ≤ |2 - d| + |d - 1| := by
    have hsum : (1 : ℝ) = (2 - d) + (d - 1) := by ring
    calc (1 : ℝ) = |(2 - d) + (d - 1)| := by rw [← hsum, abs_one]
      _ ≤ |2 - d| + |d - 1| := abs_add_le _ _
  linarith

/-- **Non-`C²` benchmark witness on `EuclideanSpace ℝ (Fin 2)`:** the piecewise-quadratic `C¹`
function `f x = 1 / 2 * ‖x‖ ^ 2 + 1 / 2 * max 0 (x 0) ^ 2` is `1`-strongly convex and has a
`2`-Lipschitz gradient `g` that is not differentiable at `0`, while `meanHessianMatrix 1 g (-e₀) e₀`
evaluates to `diag(3 / 2, 1)` and satisfies the exact secant equation. -/
theorem piecewiseQuad_meanHessian_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * max 0 (x.ofLp 0) ^ 2
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ x + max 0 (x.ofLp 0) • e₀
    (∀ x, HasGradientAt f (g x) x) ∧
    StrongConvexOn Set.univ 1 f ∧
    (∀ u v, ‖g u - g v‖ ≤ 2 * ‖u - v‖) ∧
    ¬ DifferentiableAt ℝ g 0 ∧
    meanHessianMatrix 1 g (-e₀) e₀ 0 0 = 3 / 2 ∧
    meanHessianMatrix 1 g (-e₀) e₀ 1 1 = 1 ∧
    (meanHessianMatrix 1 g (-e₀) e₀).toEuclideanLin (e₀ - (-e₀)) = g e₀ - g (-e₀) := by
  intro e₀ f g
  have he₀_0 : e₀.ofLp 0 = 1 := by simp [e₀]
  have he₀_1 : e₀.ofLp 1 = 0 := by simp [e₀]
  have he₀_inner : ∀ x : EuclideanSpace ℝ (Fin 2), ⟪e₀, x⟫_ℝ = x.ofLp 0 := by
    intro x
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      he₀_0, he₀_1]
    ring
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hg_grad : ∀ x, HasGradientAt f (g x) x := by
    intro x
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
        (innerSL ℝ x) x := hasFDerivAt_half_norm_sq x
    have hd_coord : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0)
        (innerSL ℝ e₀) x := by
      have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 0) = innerSL ℝ e₀ := by
        ext z; exact (he₀_inner z).symm
      rw [heq]
      exact (innerSL ℝ e₀).hasFDerivAt
    have hd2 := (hasDerivAt_half_max_zero_sq (x.ofLp 0)).comp_hasFDerivAt x hd_coord
    refine (hd1.add hd2).congr_fderiv ?_
    simp [g, map_add]
  have hf_sconv : StrongConvexOn Set.univ 1 f := by
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ (fun z _ ↦ hg_grad z)]
    intro x _ y _
    have hsub : g y - g x = (y - x) + (max 0 (y.ofLp 0) - max 0 (x.ofLp 0)) • e₀ := by
      dsimp only [g]
      rw [sub_smul]
      abel
    rw [hsub, inner_add_left, real_inner_self_eq_norm_sq, real_inner_smul_left,
      he₀_inner (y - x), PiLp.sub_apply]
    have hmono : 0 ≤ (max 0 (y.ofLp 0) - max 0 (x.ofLp 0)) * (y.ofLp 0 - x.ofLp 0) := by
      rcases le_total (x.ofLp 0) (y.ofLp 0) with hxy | hyx
      · exact mul_nonneg (sub_nonneg.mpr (max_le_max_left 0 hxy)) (sub_nonneg.mpr hxy)
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (max_le_max_left 0 hyx)) (sub_nonpos.mpr hyx)
    linarith
  have hg_lip : ∀ u v, ‖g u - g v‖ ≤ 2 * ‖u - v‖ := by
    intro u v
    have hsub : g u - g v = (u - v) + (max 0 (u.ofLp 0) - max 0 (v.ofLp 0)) • e₀ := by
      dsimp only [g]
      rw [sub_smul]
      abel
    rw [hsub]
    have hmax_lip := abs_max_zero_sub_le (u.ofLp 0) (v.ofLp 0)
    have hcoord_le : |u.ofLp 0 - v.ofLp 0| ≤ ‖u - v‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (u - v) 0
    calc ‖(u - v) + (max 0 (u.ofLp 0) - max 0 (v.ofLp 0)) • e₀‖
        ≤ ‖u - v‖ + ‖(max 0 (u.ofLp 0) - max 0 (v.ofLp 0)) • e₀‖ := norm_add_le _ _
      _ = ‖u - v‖ + |max 0 (u.ofLp 0) - max 0 (v.ofLp 0)| := by
          rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
      _ ≤ ‖u - v‖ + ‖u - v‖ := add_le_add_right (hmax_lip.trans hcoord_le) _
      _ = 2 * ‖u - v‖ := by ring
  have hg_ndiff : ¬ DifferentiableAt ℝ g 0 := by
    intro hd
    apply not_differentiableAt_add_max_zero
    have hG := hd.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e₀
    have hG0 : HasFDerivAt g (fderiv ℝ g 0) ((0 : ℝ) • e₀) := by rwa [zero_smul]
    have hstep1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ t • e₀) 0 hG0 hline
    have hstep2 := (innerSL ℝ e₀).hasFDerivAt.comp_hasDerivAt 0 hstep1
    refine (hstep2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).differentiableAt
    simp only [Function.comp_apply, innerSL_apply_apply, g, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one,
      PiLp.smul_apply, smul_eq_mul, he₀_0]
  have h_eval : meanHessianMatrix 1 g (-e₀) e₀ 0 0 = 3 / 2 ∧
      meanHessianMatrix 1 g (-e₀) e₀ 1 1 = 1 := by
    have hge_pos : g e₀ = (2 : ℝ) • e₀ := by
      simp only [g, he₀_0]
      norm_num
      module
    have hge_neg : g (-e₀) = -e₀ := by
      have hneg0 : (-e₀).ofLp 0 = -1 := by simp [he₀_0]
      simp [g, hneg0]
    have hw : (g e₀ - g (-e₀)) - (1 : ℝ) • (e₀ - (-e₀)) = e₀ := by
      rw [hge_pos, hge_neg]
      module
    have hu : e₀ - (-e₀) = (2 : ℝ) • e₀ := by module
    have hwu : ⟪(g e₀ - g (-e₀)) - (1 : ℝ) • (e₀ - (-e₀)), e₀ - (-e₀)⟫_ℝ = 2 := by
      rw [hw, hu, real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]
      norm_num
    constructor
    · rw [meanHessianMatrix_apply, hwu, hw]
      norm_num [he₀_0]
    · rw [meanHessianMatrix_apply, hwu, hw]
      norm_num [he₀_1]
  exact ⟨hg_grad, hf_sconv, hg_lip, hg_ndiff, h_eval.1, h_eval.2,
    toEuclideanLin_meanHessianMatrix_sub hf_sconv hg_grad hg_lip (by norm_num) (-e₀) e₀⟩

/-- **Sharpness when convexity fails:** the smooth concave quadratic
`f x = -(1 / 2) * ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 1)` has `1`-Lipschitz gradient `g x = -x`,
yet admits no positive semidefinite matrix `A` satisfying the secant identity between `0` and
`EuclideanSpace.single 0 1`. -/
theorem not_exists_posSemidef_secant_neg_half_norm_sq :
    let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ -x
    (∀ x, HasGradientAt f (g x) x) ∧
    (∀ u v, ‖g u - g v‖ ≤ 1 * ‖u - v‖) ∧
    ¬ ∃ A : Matrix (Fin 1) (Fin 1) ℝ,
        A.PosSemidef ∧ A.toEuclideanLin (e - 0) = g e - g 0 := by
  intro e f g
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ -((1 / 2 : ℝ) * ‖z‖ ^ 2))
        (-innerSL ℝ x) x := (hasFDerivAt_half_norm_sq x).neg
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by simp [f])
      |>.congr_fderiv ?_
    ext v
    simp [g]
  · intro u v
    have hneg : g u - g v = -(u - v) := by dsimp only [g]; abel
    rw [hneg, norm_neg, one_mul]
  · rintro ⟨A, hA_psd, hA_sec⟩
    have hnn : 0 ≤ ⟪A.toEuclideanLin (e - 0), e - 0⟫_ℝ :=
      (posSemidef_iff_inner_toEuclideanLin.mp hA_psd).2 (e - 0)
    rw [hA_sec] at hnn
    have hval : ⟪g e - g 0, e - 0⟫_ℝ = -1 := by
      have he_norm : ‖e‖ = 1 := by simp [e]
      dsimp only [g]
      rw [neg_zero, sub_zero, sub_zero, inner_neg_left, real_inner_self_eq_norm_sq, he_norm]
      norm_num
    linarith

end Benchmarks

end Optimization
