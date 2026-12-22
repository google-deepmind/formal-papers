/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.PLaplaceBochner
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Divergence-Form Linearized `p`-Laplacian and `p`-Bochner Identity for `‖∇w‖ ^ (2α)`

This module develops the (under standard Lean axioms) Riemannian calculus for the divergence-form
linearized
`p`-Laplace operator `ℒ_w(ψ) = div(‖∇w‖ ^ (p - 2) 𝒜_w(∇ψ))` on finite-dimensional Riemannian
manifolds:

1. **Linearized `p`-Laplace tensor, flux, and divergence operator**:
   Defines `linearizedPLaplaceTensor`, `linearizedPLaplaceFlux`, and `linearizedPLaplaceDiv`,
   together with linearity, symmetry, uniform ellipticity (`min 1 (p - 1)`), Cauchy–Schwarz
   boundedness (`1 + |p - 2|` and `p + 1`), and `p = 2` reduction to `laplaceBeltrami`.
2. **Exact pointwise `p`-Bochner identity for `ℒ_w(‖∇w‖ ^ (2α))`**:
   Proves `linearizedPLaplaceDiv_norm_sq_rpow` at interior points where `w` is `C³` and
   `∇w(x) ≠ 0`, valid for all real exponents `p, α : ℝ`.
3. **Orthonormal-frame Hessian bounds and normalized lower bound**:
   Establishes the radial gradient bound `four_mul_normalizedHessianGrad_sq_le`, the adapted
   Hessian lower bound `hessianSqNorm_ge_norm_mgradient_sq_add_trace_sq`, and the normalized
   `p`-Bochner inequality `div_two_mul_alpha_linearizedPLaplaceDiv_ge` for `finrank ℝ E ≥ 2`,
   `p > 1`, and `α > 3 / 2`.
4. **Local integration by parts on open subsets**:
   Proves `integral_mul_linearizedPLaplaceDiv` on boundaryless smooth Riemannian manifolds for
   any open set `U` on which `w` is `C²` with nonvanishing gradient (`C¹` flux) and `ψ` is `C²`,
   against compactly supported `C¹` test functions `φ` with `tsupport φ ⊆ U`.

## Main declarations

* `TauCeti.Manifold.linearizedPLaplaceTensor`, `TauCeti.Manifold.linearizedPLaplaceFlux`,
  `TauCeti.Manifold.linearizedPLaplaceDiv`
* `TauCeti.Manifold.inner_linearizedPLaplaceTensor_symm`,
  `TauCeti.Manifold.inner_linearizedPLaplaceTensor_self_ge`,
  `TauCeti.Manifold.abs_inner_linearizedPLaplaceTensor_le`,
  `TauCeti.Manifold.abs_inner_linearizedPLaplaceTensor_le_add_one`
* `TauCeti.Manifold.linearizedPLaplaceTensor_add`,
  `TauCeti.Manifold.linearizedPLaplaceTensor_smul`,
  `TauCeti.Manifold.linearizedPLaplaceTensor_p_two`,
  `TauCeti.Manifold.linearizedPLaplaceFlux_p_two`,
  `TauCeti.Manifold.linearizedPLaplaceDiv_p_two`
* `TauCeti.Manifold.linearizedPLaplaceDiv_norm_sq_rpow`
* `TauCeti.Manifold.four_mul_normalizedHessianGrad_sq_le`,
  `TauCeti.Manifold.hessianSqNorm_ge_norm_mgradient_sq_add_trace_sq`,
  `TauCeti.Manifold.div_two_mul_alpha_linearizedPLaplaceDiv_ge`
* `TauCeti.Manifold.integral_mul_linearizedPLaplaceDiv`

## References

* Jie He, Youde Wang, Guodong Wei, *Gradient estimate for solutions of the equation $\Delta_p
  v+av^{q}=0$ on a complete Riemannian manifold*, arXiv:2304.08238 (2023) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace TauCeti.Manifold

/-! ### 1. Linearized `p`-Laplace tensor, flux, and divergence operator -/

section TensorAndFlux

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Tensor

variable [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Linearized `p`-Laplace tensor `𝒜_w(V) = V + (p - 2) * ‖∇w‖⁻² * ⟪V, ∇w⟫ • ∇w` on `T_x M`. -/
def linearizedPLaplaceTensor (p : ℝ) (w : M → ℝ) (x : M)
    (V : TangentSpace I x) : TangentSpace I x :=
  V + ((p - 2) * (‖mgradient I w x‖ ^ 2)⁻¹ * inner ℝ V (mgradient I w x)) • mgradient I w x

/-- Definitional unfolding of `linearizedPLaplaceTensor`. -/
theorem linearizedPLaplaceTensor_def (p : ℝ) (w : M → ℝ) (x : M) (V : TangentSpace I x) :
    linearizedPLaplaceTensor I p w x V =
      V + ((p - 2) * (‖mgradient I w x‖ ^ 2)⁻¹ * inner ℝ V (mgradient I w x)) •
        mgradient I w x := by
  rw [linearizedPLaplaceTensor]

/-- `linearizedPLaplaceTensor` maps `0` to `0`. -/
@[simp, grind =]
theorem linearizedPLaplaceTensor_zero (p : ℝ) (w : M → ℝ) (x : M) :
    linearizedPLaplaceTensor I p w x 0 = 0 := by
  simp [linearizedPLaplaceTensor]

/-- Additivity of `linearizedPLaplaceTensor` in the tangent vector argument. -/
theorem linearizedPLaplaceTensor_add (p : ℝ) (w : M → ℝ) (x : M)
    (V W : TangentSpace I x) :
    linearizedPLaplaceTensor I p w x (V + W) =
      linearizedPLaplaceTensor I p w x V + linearizedPLaplaceTensor I p w x W := by
  simp only [linearizedPLaplaceTensor, inner_add_left, mul_add, add_smul]
  abel

/-- Scalar linearity of `linearizedPLaplaceTensor` in the tangent vector argument. -/
theorem linearizedPLaplaceTensor_smul (p : ℝ) (w : M → ℝ) (x : M)
    (c : ℝ) (V : TangentSpace I x) :
    linearizedPLaplaceTensor I p w x (c • V) = c • linearizedPLaplaceTensor I p w x V := by
  simp only [linearizedPLaplaceTensor, real_inner_smul_left, smul_add, smul_smul]
  congr 2; ring

/-- `linearizedPLaplaceTensor` commutes with negation. -/
@[simp]
theorem linearizedPLaplaceTensor_neg (p : ℝ) (w : M → ℝ) (x : M) (V : TangentSpace I x) :
    linearizedPLaplaceTensor I p w x (-V) = -linearizedPLaplaceTensor I p w x V := by
  simpa using linearizedPLaplaceTensor_smul I p w x (-1) V

/-- Subtractivity of `linearizedPLaplaceTensor` in the tangent vector argument. -/
theorem linearizedPLaplaceTensor_sub (p : ℝ) (w : M → ℝ) (x : M)
    (V W : TangentSpace I x) :
    linearizedPLaplaceTensor I p w x (V - W) =
      linearizedPLaplaceTensor I p w x V - linearizedPLaplaceTensor I p w x W := by
  rw [sub_eq_add_neg, linearizedPLaplaceTensor_add, linearizedPLaplaceTensor_neg, sub_eq_add_neg]

/-- At `p = 2`, the linearized `p`-Laplace tensor reduces to the identity on `T_x M`. -/
@[simp, grind =]
theorem linearizedPLaplaceTensor_p_two (w : M → ℝ) (x : M) (V : TangentSpace I x) :
    linearizedPLaplaceTensor I 2 w x V = V := by
  simp only [linearizedPLaplaceTensor, sub_self, zero_mul, zero_smul, add_zero]

/-- At a critical point `∇w(x) = 0`, `linearizedPLaplaceTensor` reduces to the identity. -/
@[simp]
theorem linearizedPLaplaceTensor_of_mgradient_eq_zero (p : ℝ) {w : M → ℝ} {x : M}
    (hg : mgradient I w x = 0) (V : TangentSpace I x) :
    linearizedPLaplaceTensor I p w x V = V := by
  simp only [linearizedPLaplaceTensor, hg, smul_zero, add_zero]

/-- Radial eigen-action of `linearizedPLaplaceTensor` along `∇w(x)` when `∇w(x) ≠ 0`. -/
theorem linearizedPLaplaceTensor_mgradient (p : ℝ) {w : M → ℝ} {x : M}
    (hg : mgradient I w x ≠ 0) :
    linearizedPLaplaceTensor I p w x (mgradient I w x) = (p - 1) • mgradient I w x := by
  have hgn2 : ‖mgradient I w x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  rw [linearizedPLaplaceTensor, real_inner_self_eq_norm_sq, mul_assoc, inv_mul_cancel₀ hgn2,
    mul_one]
  nth_rw 1 [← one_smul ℝ (mgradient I w x)]
  rw [← add_smul]
  congr 1
  ring

/-- Symmetry of `linearizedPLaplaceTensor` with respect to the Riemannian inner product. -/
theorem inner_linearizedPLaplaceTensor_symm (p : ℝ) (w : M → ℝ) (x : M)
    (V W : TangentSpace I x) :
    inner ℝ (linearizedPLaplaceTensor I p w x V) W =
      inner ℝ V (linearizedPLaplaceTensor I p w x W) := by
  simp only [linearizedPLaplaceTensor, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm W (mgradient I w x),
    real_inner_comm (mgradient I w x) V]
  ring

/-- Coercivity lower bound for `linearizedPLaplaceTensor` at all exponents `p : ℝ`:
`min 1 (p - 1) * ‖V‖ ^ 2 ≤ ⟪𝒜_w(V), V⟫` (giving uniform ellipticity when `p > 1`). -/
theorem inner_linearizedPLaplaceTensor_self_ge (p : ℝ) (w : M → ℝ) (x : M)
    (V : TangentSpace I x) :
    min 1 (p - 1) * ‖V‖ ^ 2 ≤ inner ℝ (linearizedPLaplaceTensor I p w x V) V := by
  set g := mgradient I w x
  rcases eq_or_ne g 0 with hg0 | hg
  · simp only [linearizedPLaplaceTensor, g, hg0, smul_zero, add_zero, real_inner_self_eq_norm_sq]
    nlinarith [min_le_left 1 (p - 1), sq_nonneg ‖V‖]
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hgn2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos hgn
    have hcs : inner ℝ V g ^ 2 ≤ ‖V‖ ^ 2 * ‖g‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm V g
      have h2 := mul_self_le_mul_self (abs_nonneg _) h1
      simpa only [sq, abs_mul_abs_self, mul_mul_mul_comm] using h2
    have hcs_inv : (‖g‖ ^ 2)⁻¹ * inner ℝ V g ^ 2 ≤ ‖V‖ ^ 2 := by
      rw [inv_mul_le_iff₀ hgn2, mul_comm]
      exact hcs
    have hexp : inner ℝ (linearizedPLaplaceTensor I p w x V) V =
        ‖V‖ ^ 2 + (p - 2) * ((‖g‖ ^ 2)⁻¹ * inner ℝ V g ^ 2) := by
      simp only [linearizedPLaplaceTensor, g, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm g V]
      ring
    rw [hexp]
    rcases le_total 2 p with hp2 | hp2
    · have hmin : min 1 (p - 1) = 1 := min_eq_left (by linarith)
      have hnonneg : 0 ≤ (p - 2) * ((‖g‖ ^ 2)⁻¹ * inner ℝ V g ^ 2) :=
        mul_nonneg (by linarith) (mul_nonneg (inv_nonneg.mpr hgn2.le) (sq_nonneg _))
      rw [hmin, one_mul]
      linarith
    · have hmin : min 1 (p - 1) = p - 1 := min_eq_right (by linarith)
      have hle : (p - 2) * ‖V‖ ^ 2 ≤ (p - 2) * ((‖g‖ ^ 2)⁻¹ * inner ℝ V g ^ 2) :=
        mul_le_mul_of_nonpos_left hcs_inv (by linarith)
      rw [hmin]
      linarith

/-- Sharp Cauchy–Schwarz bound for `linearizedPLaplaceTensor`:
`|⟪𝒜_w(V), W⟫| ≤ (1 + |p - 2|) * ‖V‖ * ‖W‖`. -/
theorem abs_inner_linearizedPLaplaceTensor_le (p : ℝ) (w : M → ℝ) (x : M)
    (V W : TangentSpace I x) :
    |inner ℝ (linearizedPLaplaceTensor I p w x V) W| ≤ (1 + |p - 2|) * ‖V‖ * ‖W‖ := by
  set g := mgradient I w x
  rcases eq_or_ne g 0 with hg0 | hg
  · simp only [linearizedPLaplaceTensor, g, hg0, smul_zero, add_zero]
    calc
      |inner ℝ V W| ≤ ‖V‖ * ‖W‖ := abs_real_inner_le_norm V W
      _ = 1 * ‖V‖ * ‖W‖ := by ring
      _ ≤ (1 + |p - 2|) * ‖V‖ * ‖W‖ := by
        gcongr
        linarith [abs_nonneg (p - 2)]
  · have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hgn2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos hgn
    have hexp : inner ℝ (linearizedPLaplaceTensor I p w x V) W =
        inner ℝ V W + (p - 2) * (‖g‖ ^ 2)⁻¹ * inner ℝ V g * inner ℝ g W := by
      rw [linearizedPLaplaceTensor, inner_add_left, real_inner_smul_left]
    rw [hexp]
    have h1 : |inner ℝ V W| ≤ ‖V‖ * ‖W‖ := abs_real_inner_le_norm V W
    have h2 : |(p - 2) * (‖g‖ ^ 2)⁻¹ * inner ℝ V g * inner ℝ g W| ≤ |p - 2| * ‖V‖ * ‖W‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_inv, abs_of_pos hgn2]
      calc
        |p - 2| * (‖g‖ ^ 2)⁻¹ * |inner ℝ V g| * |inner ℝ g W|
            ≤ |p - 2| * (‖g‖ ^ 2)⁻¹ * (‖V‖ * ‖g‖) * (‖g‖ * ‖W‖) := by
              gcongr
              · exact abs_real_inner_le_norm V g
              · exact abs_real_inner_le_norm g W
        _ = |p - 2| * ‖V‖ * ‖W‖ * ((‖g‖ ^ 2)⁻¹ * ‖g‖ ^ 2) := by ring
        _ = |p - 2| * ‖V‖ * ‖W‖ := by rw [inv_mul_cancel₀ hgn2.ne', mul_one]
    calc
      |inner ℝ V W + (p - 2) * (‖g‖ ^ 2)⁻¹ * inner ℝ V g * inner ℝ g W|
          ≤ |inner ℝ V W| + |(p - 2) * (‖g‖ ^ 2)⁻¹ * inner ℝ V g * inner ℝ g W| := abs_add_le _ _
      _ ≤ ‖V‖ * ‖W‖ + |p - 2| * ‖V‖ * ‖W‖ := add_le_add h1 h2
      _ = (1 + |p - 2|) * ‖V‖ * ‖W‖ := by ring

/-- Cauchy–Schwarz bound `|⟪𝒜_w(V), W⟫| ≤ (p + 1) * ‖V‖ * ‖W‖` for `p > 1`. -/
theorem abs_inner_linearizedPLaplaceTensor_le_add_one {p : ℝ} (hp : 1 < p) (w : M → ℝ) (x : M)
    (V W : TangentSpace I x) :
    |inner ℝ (linearizedPLaplaceTensor I p w x V) W| ≤ (p + 1) * ‖V‖ * ‖W‖ := by
  have hbound : 1 + |p - 2| ≤ p + 1 := by
    rcases le_total 2 p with hp2 | hp2
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  exact (abs_inner_linearizedPLaplaceTensor_le I p w x V W).trans (by gcongr)

/-- Divergence-form linearized `p`-Laplace flux vector field
`x ↦ (‖∇w x‖ ^ 2) ^ (p / 2 - 1) • 𝒜_w(∇ψ x)`. -/
def linearizedPLaplaceFlux (p : ℝ) (w ψ : M → ℝ) (x : M) : TangentSpace I x :=
  (‖mgradient I w x‖ ^ 2) ^ (p / 2 - 1) •
    linearizedPLaplaceTensor I p w x (mgradient I ψ x)

/-- Definitional unfolding of `linearizedPLaplaceFlux`. -/
theorem linearizedPLaplaceFlux_def (p : ℝ) (w ψ : M → ℝ) (x : M) :
    linearizedPLaplaceFlux I p w ψ x =
      (‖mgradient I w x‖ ^ 2) ^ (p / 2 - 1) •
        linearizedPLaplaceTensor I p w x (mgradient I ψ x) := by
  rw [linearizedPLaplaceFlux]

/-- At `p = 2`, the linearized `p`-Laplace flux reduces to `mgradient I ψ`. -/
@[simp, grind =]
theorem linearizedPLaplaceFlux_p_two (w ψ : M → ℝ) (x : M) :
    linearizedPLaplaceFlux I 2 w ψ x = mgradient I ψ x := by
  have hrpow : (2 : ℝ) / 2 - 1 = 0 := by ring
  rw [linearizedPLaplaceFlux, hrpow, Real.rpow_zero, one_smul, linearizedPLaplaceTensor_p_two]

/-- The linearized `p`-Laplace flux of a constant function vanishes. -/
@[simp]
theorem linearizedPLaplaceFlux_const (p : ℝ) (w : M → ℝ) (c : ℝ) (x : M) :
    linearizedPLaplaceFlux I p w (fun _ ↦ c) x = 0 := by
  simp only [linearizedPLaplaceFlux, mgradient_const, Pi.zero_apply,
    linearizedPLaplaceTensor_zero, smul_zero]

/-- Scalar linearity of `linearizedPLaplaceFlux` in `ψ`. -/
@[simp]
theorem linearizedPLaplaceFlux_smul (p : ℝ) (w : M → ℝ) (c : ℝ) (ψ : M → ℝ) (x : M) :
    linearizedPLaplaceFlux I p w (c • ψ) x = c • linearizedPLaplaceFlux I p w ψ x := by
  rw [linearizedPLaplaceFlux, mgradient_smul, Pi.smul_apply, linearizedPLaplaceTensor_smul,
    smul_comm, ← linearizedPLaplaceFlux]

/-- Self-flux identity: for `∇w(x) ≠ 0`, the linearized `p`-Laplace flux of `w` at `w` equals
`(p - 1) • pLaplaceVec p (∇w(x))`. -/
theorem linearizedPLaplaceFlux_self (p : ℝ) {w : M → ℝ} {x : M} (hg : mgradient I w x ≠ 0) :
    linearizedPLaplaceFlux I p w w x =
      (p - 1) • TauCeti.PDE.pLaplaceVec p (mgradient I w x) := by
  have hgn : 0 ≤ ‖mgradient I w x‖ := norm_nonneg _
  have hrpow : (‖mgradient I w x‖ ^ 2) ^ (p / 2 - 1) = ‖mgradient I w x‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast ‖mgradient I w x‖ 2, ← Real.rpow_mul hgn]
    congr 1; ring
  rw [linearizedPLaplaceFlux, hrpow, linearizedPLaplaceTensor_mgradient I p hg,
    TauCeti.PDE.pLaplaceVec_def, smul_comm]

/-- Pointwise formula for the linearized `p`-Laplace flux when `∇w(x) ≠ 0`:
`linearizedPLaplaceFlux I p w ψ x = f x ^ (p / 2 - 1) • ∇ψ x +`
`((p - 2) * f x ^ (p / 2 - 2) * ⟪∇ψ x, ∇w x⟫) • ∇w x` where `f y = ‖∇w y‖ ^ 2`. -/
theorem linearizedPLaplaceFlux_eq_of_mgradient_ne_zero (p : ℝ) {w : M → ℝ} (ψ : M → ℝ) {x : M}
    (hg : mgradient I w x ≠ 0) :
    linearizedPLaplaceFlux I p w ψ x =
      (‖mgradient I w x‖ ^ 2) ^ (p / 2 - 1) • mgradient I ψ x +
        ((p - 2) * (‖mgradient I w x‖ ^ 2) ^ (p / 2 - 2) *
          inner ℝ (mgradient I ψ x) (mgradient I w x)) • mgradient I w x := by
  have hpos : 0 < ‖mgradient I w x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hrpow : (‖mgradient I w x‖ ^ 2) ^ (p / 2 - 1) * (‖mgradient I w x‖ ^ 2)⁻¹ =
      (‖mgradient I w x‖ ^ 2) ^ (p / 2 - 2) := by
    rw [← Real.rpow_neg_one (‖mgradient I w x‖ ^ 2), ← Real.rpow_add hpos]
    congr 1; ring
  rw [linearizedPLaplaceFlux, linearizedPLaplaceTensor, smul_add, smul_smul]
  congr 2
  linear_combination (p - 2) * inner ℝ (mgradient I ψ x) (mgradient I w x) * hrpow

/-- Smoothness of `linearizedPLaplaceFlux` at a point where `w` and `ψ` are `C^(n + 1)` and
`∇w(x) ≠ 0`. -/
theorem contMDiffAt_linearizedPLaplaceFlux {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (p : ℝ) {w ψ : M → ℝ} {x : M}
    (hw : ContMDiffAt I 𝓘(ℝ) (n + 1) w x) (hψ : ContMDiffAt I 𝓘(ℝ) (n + 1) ψ x)
    (hg : mgradient I w x ≠ 0) :
    ContMDiffAt I I.tangent n (T% (linearizedPLaplaceFlux I p w ψ)) x := by
  have hgw : ContMDiffAt I I.tangent n (T% (mgradient I w)) x := contMDiffAt_mgradient hw
  have hgψ : ContMDiffAt I I.tangent n (T% (mgradient I ψ)) x := contMDiffAt_mgradient hψ
  have hf_cd : ContMDiffAt I 𝓘(ℝ) n (fun y ↦ ‖mgradient I w y‖ ^ 2) x := by
    have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) hgw hgw
    simpa only [real_inner_self_eq_norm_sq] using h1
  have hin_cd : ContMDiffAt I 𝓘(ℝ) n (fun y ↦ inner ℝ (mgradient I ψ y) (mgradient I w y)) x :=
    ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) hgψ hgw
  have hfx_pos : 0 < ‖mgradient I w x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hrpow_cd : ContMDiffAt I 𝓘(ℝ) n (fun y ↦ (‖mgradient I w y‖ ^ 2) ^ (p / 2 - 1)) x := by
    have hcd : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) n (fun t : ℝ ↦ t ^ (p / 2 - 1)) (‖mgradient I w x‖ ^ 2) :=
      (Real.contDiffAt_rpow_const_of_ne hfx_pos.ne').contMDiffAt
    exact hcd.comp x hf_cd
  have hinv_cd : ContMDiffAt I 𝓘(ℝ) n (fun y ↦ (‖mgradient I w y‖ ^ 2)⁻¹) x :=
    hf_cd.inv₀ hfx_pos.ne'
  have hcoef_cd : ContMDiffAt I 𝓘(ℝ) n
      (fun y ↦ (p - 2) * (‖mgradient I w y‖ ^ 2)⁻¹ *
        inner ℝ (mgradient I ψ y) (mgradient I w y)) x :=
    (contMDiffAt_const.mul hinv_cd).mul hin_cd
  have htensor : ContMDiffAt I I.tangent n
      (T% (fun y ↦ linearizedPLaplaceTensor I p w y (mgradient I ψ y))) x :=
    hgψ.add_section (hcoef_cd.smul_section hgw)
  exact hrpow_cd.smul_section htensor

/-- Smoothness of `linearizedPLaplaceFlux` on an open set `U` where `w` and `ψ` are `C^(n + 1)`
and `∇w` never vanishes. -/
theorem contMDiffOn_linearizedPLaplaceFlux {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    (p : ℝ) {w ψ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hw : ContMDiffOn I 𝓘(ℝ) (n + 1) w U) (hψ : ContMDiffOn I 𝓘(ℝ) (n + 1) ψ U)
    (hg : ∀ x ∈ U, mgradient I w x ≠ 0) :
    ContMDiffOn I I.tangent n (T% (linearizedPLaplaceFlux I p w ψ)) U := fun x hx ↦
  (contMDiffAt_linearizedPLaplaceFlux I p (hw.contMDiffAt (hU.mem_nhds hx))
    (hψ.contMDiffAt (hU.mem_nhds hx)) (hg x hx)).contMDiffWithinAt

end Tensor

section DivOperator

variable [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Divergence-form linearized `p`-Laplacian `ℒ_w(ψ) = div(‖∇w‖ ^ (p - 2) 𝒜_w(∇ψ))`. -/
def linearizedPLaplaceDiv (p : ℝ) (w ψ : M → ℝ) (x : M) : ℝ :=
  divergence I (linearizedPLaplaceFlux I p w ψ) x

/-- Definitional unfolding of `linearizedPLaplaceDiv`. -/
theorem linearizedPLaplaceDiv_def (p : ℝ) (w ψ : M → ℝ) (x : M) :
    linearizedPLaplaceDiv I p w ψ x = divergence I (linearizedPLaplaceFlux I p w ψ) x := by
  rw [linearizedPLaplaceDiv]

/-- At `p = 2`, the divergence-form linearized `p`-Laplacian reduces to `laplaceBeltrami`. -/
@[simp, grind =]
theorem linearizedPLaplaceDiv_p_two (w ψ : M → ℝ) (x : M) :
    linearizedPLaplaceDiv I 2 w ψ x = laplaceBeltrami I ψ x := by
  have hflux : linearizedPLaplaceFlux I 2 w ψ = mgradient I ψ :=
    funext (linearizedPLaplaceFlux_p_two I w ψ)
  rw [linearizedPLaplaceDiv, hflux, ← laplaceBeltrami_def]

/-- The divergence-form linearized `p`-Laplacian of a constant function vanishes. -/
@[simp]
theorem linearizedPLaplaceDiv_const (p : ℝ) (w : M → ℝ) (c : ℝ) (x : M) :
    linearizedPLaplaceDiv I p w (fun _ ↦ c) x = 0 := by
  have hflux : linearizedPLaplaceFlux I p w (fun _ ↦ c) = 0 :=
    funext (linearizedPLaplaceFlux_const I p w c)
  rw [linearizedPLaplaceDiv, hflux, divergence_zero]

/-- Scalar linearity of `linearizedPLaplaceDiv` at a point where `w` and `ψ` are `C²` and
`∇w(x) ≠ 0`. -/
theorem linearizedPLaplaceDiv_smul (p : ℝ) {w : M → ℝ} (c : ℝ) {ψ : M → ℝ} {x : M}
    (hw : ContMDiffAt I 𝓘(ℝ) 2 w x) (hψ : ContMDiffAt I 𝓘(ℝ) 2 ψ x)
    (hg : mgradient I w x ≠ 0) :
    linearizedPLaplaceDiv I p w (c • ψ) x = c * linearizedPLaplaceDiv I p w ψ x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hflux_md : MDiffAt (T% (linearizedPLaplaceFlux I p w ψ)) x :=
    (contMDiffAt_linearizedPLaplaceFlux I (n := 1) p hw hψ hg).mdifferentiableAt one_ne_zero
  have hflux_smul : linearizedPLaplaceFlux I p w (c • ψ) = c • linearizedPLaplaceFlux I p w ψ :=
    funext (linearizedPLaplaceFlux_smul I p w c ψ)
  rw [linearizedPLaplaceDiv, hflux_smul, divergence_smul I c _ x hflux_md, ← linearizedPLaplaceDiv]

/-- Additivity of `linearizedPLaplaceDiv` at a point where `w`, `ψ₁`, `ψ₂` are `C²` and
`∇w(x) ≠ 0`. -/
theorem linearizedPLaplaceDiv_add (p : ℝ) {w ψ₁ ψ₂ : M → ℝ} {x : M}
    (hw : ContMDiffAt I 𝓘(ℝ) 2 w x)
    (hψ₁ : ContMDiffAt I 𝓘(ℝ) 2 ψ₁ x) (hψ₂ : ContMDiffAt I 𝓘(ℝ) 2 ψ₂ x)
    (hg : mgradient I w x ≠ 0) :
    linearizedPLaplaceDiv I p w (ψ₁ + ψ₂) x =
      linearizedPLaplaceDiv I p w ψ₁ x + linearizedPLaplaceDiv I p w ψ₂ x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
  have h1 : MDiffAt (T% (linearizedPLaplaceFlux I p w ψ₁)) x :=
    (contMDiffAt_linearizedPLaplaceFlux I (n := 1) p hw hψ₁ hg).mdifferentiableAt one_ne_zero
  have h2 : MDiffAt (T% (linearizedPLaplaceFlux I p w ψ₂)) x :=
    (contMDiffAt_linearizedPLaplaceFlux I (n := 1) p hw hψ₂ hg).mdifferentiableAt one_ne_zero
  have h12 : MDiffAt (T% (linearizedPLaplaceFlux I p w (ψ₁ + ψ₂))) x :=
    (contMDiffAt_linearizedPLaplaceFlux I (n := 1) p hw (hψ₁.add hψ₂) hg).mdifferentiableAt
      one_ne_zero
  have heq : linearizedPLaplaceFlux I p w (ψ₁ + ψ₂) =ᶠ[𝓝 x]
      linearizedPLaplaceFlux I p w ψ₁ + linearizedPLaplaceFlux I p w ψ₂ := by
    filter_upwards [hψ₁.eventually_mdifferentiableAt (by norm_num),
      hψ₂.eventually_mdifferentiableAt (by norm_num)] with y hd₁ hd₂
    change linearizedPLaplaceFlux I p w (ψ₁ + ψ₂) y =
      linearizedPLaplaceFlux I p w ψ₁ y + linearizedPLaplaceFlux I p w ψ₂ y
    rw [linearizedPLaplaceFlux, mgradient_add_apply hd₁ hd₂, linearizedPLaplaceTensor_add,
      smul_add, ← linearizedPLaplaceFlux, ← linearizedPLaplaceFlux]
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  have hdiv : divergence I (linearizedPLaplaceFlux I p w (ψ₁ + ψ₂)) x =
      divergence I (linearizedPLaplaceFlux I p w ψ₁ + linearizedPLaplaceFlux I p w ψ₂) x := by
    rw [divergence_def, divergence_def,
      hcov.congr_of_eventuallyEq h12 (mdifferentiableAt_add_section h1 h2) Filter.univ_mem heq]
  rw [linearizedPLaplaceDiv, hdiv, divergence_add I _ _ x h1 h2,
    ← linearizedPLaplaceDiv, ← linearizedPLaplaceDiv]

/-- Self-evaluation identity: at a point where `w` is `C²` and `∇w(x) ≠ 0`,
`ℒ_w(w)(x) = (p - 1) * Δ_p w(x)`. -/
theorem linearizedPLaplaceDiv_self (p : ℝ) {w : M → ℝ} {x : M}
    (hw : ContMDiffAt I 𝓘(ℝ) 2 w x) (hg : mgradient I w x ≠ 0) :
    linearizedPLaplaceDiv I p w w x = (p - 1) * pLaplaceBeltrami I p w x := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
  set g := mgradient I w
  set f : M → ℝ := fun y ↦ ‖g y‖ ^ 2
  set h : M → ℝ := fun y ↦ f y ^ (p / 2 - 1)
  have hg_cd : ContMDiffAt I I.tangent 1 (T% g) x := contMDiffAt_mgradient (n := 1) hw
  have hg_md : MDiffAt (T% g) x := hg_cd.mdifferentiableAt one_ne_zero
  have hf_cd : ContMDiffAt I 𝓘(ℝ) 1 f x := by
    have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) hg_cd hg_cd
    simpa only [real_inner_self_eq_norm_sq] using h1
  have hf_md : MDifferentiableAt I 𝓘(ℝ) f x := hf_cd.mdifferentiableAt one_ne_zero
  have hfx_pos : 0 < f x := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hh_d : HasDerivAt (fun t : ℝ ↦ t ^ (p / 2 - 1))
      ((p / 2 - 1) * f x ^ (p / 2 - 2)) (f x) := by
    have h1 : (p / 2 - 1) * f x ^ (p / 2 - 1 - 1) = (p / 2 - 1) * f x ^ (p / 2 - 2) := by
      congr 2; ring
    exact h1 ▸ Real.hasDerivAt_rpow_const (x := f x) (p := p / 2 - 1) (Or.inl hfx_pos.ne')
  have hh_md : MDifferentiableAt I 𝓘(ℝ) h x := hh_d.differentiableAt.comp_mdifferentiableAt hf_md
  have hflux_md : MDiffAt (T% (linearizedPLaplaceFlux I p w w)) x :=
    (contMDiffAt_linearizedPLaplaceFlux I (n := 1) p hw hw hg).mdifferentiableAt one_ne_zero
  have hhg_md : MDiffAt (T% (h • g)) x := hh_md.smul_section hg_md
  have hphg_md : MDiffAt (T% ((p - 1) • (h • g))) x :=
    (mdifferentiableAt_const (c := p - 1)).smul_section hhg_md
  have heq : linearizedPLaplaceFlux I p w w =ᶠ[𝓝 x] (p - 1) • (h • g) := by
    filter_upwards [hf_cd.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hfx_pos)] with y hy
    have hgy : mgradient I w y ≠ 0 := by
      intro h0
      have : f y = 0 := by simp [f, g, h0]
      linarith [show (0 : ℝ) < f y from hy]
    change linearizedPLaplaceFlux I p w w y = (p - 1) • (h y • g y)
    rw [linearizedPLaplaceFlux, linearizedPLaplaceTensor_mgradient I p hgy, smul_comm]
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  have hdiv : divergence I (linearizedPLaplaceFlux I p w w) x =
      divergence I ((p - 1) • (h • g)) x := by
    rw [divergence_def, divergence_def,
      hcov.congr_of_eventuallyEq hflux_md hphg_md Filter.univ_mem heq]
  have hds : mvfderiv I f x (g x) = 2 * hessian I w x (g x) (g x) := by
    rw [show f = fun y ↦ inner ℝ (g y) (g y) from
      funext fun y ↦ (real_inner_self_eq_norm_sq _).symm]
    have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      (FiberBundle.extend E (g x)) hg_md hg_md
    dsimp only at hmc
    rw [FiberBundle.extend_apply_self, ← real_inner_comm (g x),
      ← I.hessian_eq_inner_leviCivitaConnection_mgradient] at hmc
    linarith
  have hdh : mvfderiv I h x (g x) = (p / 2 - 1) * f x ^ (p / 2 - 2) * mvfderiv I f x (g x) := by
    have hcomp := mvfderiv_comp_apply_of_differentiableAt hh_d.differentiableAt hf_md (g x)
    rw [hh_d.hasFDerivAt.fderiv] at hcomp
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_comm] using hcomp
  have hgn : 0 < ‖g x‖ := norm_pos_iff.mpr hg
  have hpow1 : h x = ‖g x‖ ^ (p - 2) := by
    change (‖g x‖ ^ 2) ^ (p / 2 - 1) = ‖g x‖ ^ (p - 2)
    rw [← Real.rpow_natCast ‖g x‖ 2, ← Real.rpow_mul hgn.le]; congr 1; ring
  have hpow2 : f x ^ (p / 2 - 2) = ‖g x‖ ^ (p - 2) / ‖g x‖ ^ 2 := by
    change (‖g x‖ ^ 2) ^ (p / 2 - 2) = ‖g x‖ ^ (p - 2) / ‖g x‖ ^ 2
    rw [← Real.rpow_natCast ‖g x‖ 2, ← Real.rpow_mul hgn.le, ← Real.rpow_sub hgn]
    congr 1; ring
  rw [linearizedPLaplaceDiv, hdiv, divergence_smul I (p - 1) _ x hhg_md,
    divergence_smul_function I h g x hh_md hg_md, hdh, hds, ← laplaceBeltrami_def,
    pLaplaceBeltrami_def, hpow1, hpow2]
  change (p - 1) * (‖g x‖ ^ (p - 2) * laplaceBeltrami I w x +
      (p / 2 - 1) * (‖g x‖ ^ (p - 2) / ‖g x‖ ^ 2) * (2 * hessian I w x (g x) (g x))) =
    (p - 1) * (‖g x‖ ^ (p - 2) * (laplaceBeltrami I w x +
      (p - 2) * (hessian I w x (g x) (g x) / ‖g x‖ ^ 2)))
  ring

end DivOperator

end TensorAndFlux

/-! ### 2. Exact pointwise `p`-Bochner identity for `ℒ_w(‖∇w‖ ^ (2α))` -/

section PointwisePBochnerDiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private lemma contMDiffAt_divergence_of_smooth [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {X : (x : M) → TangentSpace I x} {x : M}
    (hX : ContMDiffAt I I.tangent ((n : ℕ∞ω) + 1) (T% X) x) :
    ContMDiffAt I 𝓘(ℝ) n (divergence I X) x := by
  let _ : IsManifold I ((n : ℕ∞ω) + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((n : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hTm : IsManifold I.tangent ∞ (TangentBundle I M) := inferInstance
  let _ : IsManifold I.tangent ((n : ℕ∞ω) + 1) (TangentBundle I M) := hTm.of_le (by simp)
  let _ : IsContMDiffRiemannianBundle I ((n : ℕ∞ω) + 1) E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  obtain ⟨V, hVx, -, hXV⟩ := hX.contMDiffOn (m := (n : ℕ∞ω) + 1) le_rfl (by simp)
  rw [insert_eq_of_mem (mem_univ x), nhdsWithin_univ] at hVx
  obtain ⟨U, hUV, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hVx
  have hA := contMDiffOn_leviCivitaConnection (n := (n : ℕ∞ω)) (m := ∞) (k := ∞)
    hU_open (by simp) (by simp) (hXV.mono hUV)
  let e := trivializationAt E (TangentSpace I) x
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  have hUeb : IsOpen (U ∩ e.baseSet) := hU_open.inter e.open_baseSet
  have heh : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) n
      (fun y ↦ (eh ⟨y, leviCivitaConnection I M X y⟩).2) (U ∩ e.baseSet) := by
    rw [← eh.contMDiffOn_section_iff hUeb (by simp [eh])]; exact hA.mono inter_subset_left
  have ht : ContMDiffOn I 𝓘(ℝ) n
      (fun y ↦ TauCeti.traceCLM ℝ E ((eh ⟨y, leviCivitaConnection I M X y⟩).2)) (U ∩ e.baseSet) :=
    ContMDiffOn.clm_apply contMDiffOn_const heh
  refine (ht.congr fun y hy ↦ ?_).contMDiffAt
    (hUeb.mem_nhds ⟨hxU, mem_baseSet_trivializationAt E (TangentSpace I) x⟩)
  let L := e.continuousLinearEquivAt ℝ y hy.2
  have hconj : (eh ⟨y, leviCivitaConnection I M X y⟩).2 =
      L.toContinuousLinearMap.comp
        ((leviCivitaConnection I M X y).comp L.symm.toContinuousLinearMap) := by
    ext v
    simp [eh, L, Bundle.Trivialization.continuousLinearMap_apply,
      Bundle.Trivialization.symm_continuousLinearEquivAt_eq',
      e.continuousLinearMapAt_apply_of_mem ℝ hy.2]
  rw [hconj, TauCeti.traceCLM_apply, divergence_def]
  have hcomp :
      (L.toContinuousLinearMap.comp
        ((leviCivitaConnection I M X y).comp L.symm.toContinuousLinearMap)).toLinearMap =
        L.toLinearEquiv.conj (leviCivitaConnection I M X y).toLinearMap := by ext v; rfl
  rw [hcomp, LinearMap.trace_conj']

private lemma contMDiffAt_laplaceBeltrami_of_smooth [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) ((n : ℕ∞ω) + 2) f x) :
    ContMDiffAt I 𝓘(ℝ) n (laplaceBeltrami I f) x := by
  let _ : IsManifold I ((n : ℕ∞ω) + 1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I ((n : ℕ∞ω) + 1) E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hgrad : ContMDiffAt I I.tangent ((n : ℕ∞ω) + 1) (T% (mgradient I f)) x :=
    contMDiffAt_mgradient (n := (n : ℕ∞ω) + 1) (by simpa [add_assoc, one_add_one_eq_two] using hf)
  rw [show laplaceBeltrami I f = divergence I (mgradient I f) from funext (laplaceBeltrami_def I f)]
  exact contMDiffAt_divergence_of_smooth I (n := n) hgrad

/-- Gradient of `f(y) = ‖∇w(y)‖²` at a `C²` point `x`: `∇f(x) = 2 ∇_{∇w(x)}(∇w)`. -/
theorem mgradient_norm_sq_eq {I : ModelWithCorners ℝ E H} [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {w : M → ℝ} {x : M} (hw : ContMDiffAt I 𝓘(ℝ) 2 w x) :
    mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x =
      (2 : ℝ) • leviCivitaConnection I M (mgradient I w) x (mgradient I w x) := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  let _ : IsManifold I 1 M := IsManifold.of_le one_le_two
  have hgw_md : MDiffAt (T% (mgradient I w)) x :=
    (contMDiffAt_mgradient (n := 1) hw).mdifferentiableAt one_ne_zero
  apply ext_inner_right ℝ
  intro v
  have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
    (FiberBundle.extend E v) hgw_md hgw_md
  dsimp only at hmc
  rw [FiberBundle.extend_apply_self,
    ← real_inner_comm (mgradient I w x) (leviCivitaConnection I M (mgradient I w) x v),
    ← I.hessian_eq_inner_leviCivitaConnection_mgradient] at hmc
  have hmv : mvfderiv I (fun y ↦ ‖mgradient I w y‖ ^ 2) x v =
      2 * hessian I w x v (mgradient I w x) := by
    rw [show (fun y ↦ ‖mgradient I w y‖ ^ 2) =
      fun y ↦ inner ℝ (mgradient I w y) (mgradient I w y) from
        funext fun y ↦ (real_inner_self_eq_norm_sq _).symm]
    linarith
  rw [inner_mgradient, hmv, hessian_symm x hw v (mgradient I w x),
    I.hessian_eq_inner_leviCivitaConnection_mgradient, real_inner_smul_left]

/-- Inner product `⟪∇(‖∇w‖²)(x), ∇w(x)⟫ = 2 ‖∇w(x)‖² A_w(x)` at a `C²` point with `∇w(x) ≠ 0`. -/
theorem inner_mgradient_norm_sq_mgradient {I : ModelWithCorners ℝ E H} [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {w : M → ℝ} {x : M} (hw : ContMDiffAt I 𝓘(ℝ) 2 w x) (hgrad : mgradient I w x ≠ 0) :
    inner ℝ (mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x) (mgradient I w x) =
      2 * ‖mgradient I w x‖ ^ 2 * normalizedHessianGrad I w x := by
  have hgn : ‖mgradient I w x‖ ≠ 0 := norm_ne_zero_iff.mpr hgrad
  rw [mgradient_norm_sq_eq hw, real_inner_smul_left,
    ← I.hessian_eq_inner_leviCivitaConnection_mgradient, normalizedHessianGrad_def]
  field_simp [hgn]

/-- **Pointwise `p`-Bochner identity for the divergence-form linearized `p`-Laplacian.**
On a smooth Hausdorff Riemannian manifold (possibly with boundary) with smooth metric, at any
interior point `x ∉ I.boundary M` where `w` is `C³` and `∇w(x) ≠ 0`, for all `p, α : ℝ` with
`f y = ‖∇w y‖ ^ 2`:
`ℒ_w(f ^ α)(x) = α(α + p/2 - 2) f(x)^(α + p/2 - 3) ‖∇f(x)‖² +`
`2α f(x)^(α + p/2 - 2) (|H_w(x)|² + Ric_x(∇w(x), ∇w(x))) +`
`α(p - 2)(α - 1) f(x)^(α + p/2 - 4) ⟪∇f(x), ∇w(x)⟫² +`
`2α f(x)^(α - 1) ⟪∇(Δ_p w)(x), ∇w(x)⟫`. -/
theorem linearizedPLaplaceDiv_norm_sq_rpow {I : ModelWithCorners ℝ E H}
    [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (p α : ℝ) {w : M → ℝ} {x : M} (hx : x ∉ I.boundary M)
    (hw : ContMDiffAt I 𝓘(ℝ) 3 w x) (hgrad : mgradient I w x ≠ 0) :
    let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
    linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α) x =
      α * (α + p / 2 - 2) * f x ^ (α + p / 2 - 3) * ‖mgradient I f x‖ ^ 2 +
        2 * α * f x ^ (α + p / 2 - 2) *
          (hessianSqNorm I w x +
            (leviCivitaConnection I M).ricciTensor x (mgradient I w x) (mgradient I w x)) +
        α * (p - 2) * (α - 1) * f x ^ (α + p / 2 - 4) *
          inner ℝ (mgradient I f x) (mgradient I w x) ^ 2 +
        2 * α * f x ^ (α - 1) *
          inner ℝ (mgradient I (pLaplaceBeltrami I p w) x) (mgradient I w x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (2 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 2 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro f
  set g := mgradient I w x
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hgrad
  have hfx_pos : 0 < f x := sq_pos_of_pos hgn
  set A : ℝ := normalizedHessianGrad I w x
  set cov := leviCivitaConnection I M
  have hw2 : ContMDiffAt I 𝓘(ℝ) 2 w x := hw.of_le (by norm_num)
  have hgw_cd2 : ContMDiffAt I I.tangent 2 (T% (mgradient I w)) x :=
    contMDiffAt_mgradient (n := 2) (hw.of_le (by norm_num))
  have hgw_cd1 : ContMDiffAt I I.tangent 1 (T% (mgradient I w)) x := hgw_cd2.of_le one_le_two
  have hgw_md : MDiffAt (T% (mgradient I w)) x := hgw_cd1.mdifferentiableAt one_ne_zero
  have hf_cd2 : ContMDiffAt I 𝓘(ℝ) 2 f x := by
    have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) hgw_cd2 hgw_cd2
    simpa only [real_inner_self_eq_norm_sq] using h1
  have hf_md : MDifferentiableAt I 𝓘(ℝ) f x := hf_cd2.mdifferentiableAt (by norm_num)
  have hgf_cd1 : ContMDiffAt I I.tangent 1 (T% (mgradient I f)) x :=
    contMDiffAt_mgradient (n := 1) hf_cd2
  have hgf_md : MDiffAt (T% (mgradient I f)) x := hgf_cd1.mdifferentiableAt one_ne_zero
  have hgrad_f : mgradient I f x = (2 : ℝ) • cov (mgradient I w) x g := mgradient_norm_sq_eq hw2
  have hnorm_gf : ‖mgradient I f x‖ ^ 2 = 4 * ‖cov (mgradient I w) x g‖ ^ 2 := by
    rw [hgrad_f, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  have hin_fg : inner ℝ (mgradient I f x) g = 2 * f x * A :=
    inner_mgradient_norm_sq_mgradient hw2 hgrad
  have hmv_f_g : mvfderiv I f x g = 2 * f x * A := by rw [← inner_mgradient, hin_fg]
  have hmv_f_cov : mvfderiv I f x (cov (mgradient I w) x g) =
      2 * ‖cov (mgradient I w) x g‖ ^ 2 := by
    rw [← inner_mgradient, hgrad_f, real_inner_smul_left, real_inner_self_eq_norm_sq]
  -- Decompose the flux near `x` into `c₁ • ∇f + c₂ • ∇w`.
  set c₁ : M → ℝ := fun y ↦ α * f y ^ (α + p / 2 - 2)
  set c₂ : M → ℝ := fun y ↦
    α * (p - 2) * f y ^ (α + p / 2 - 3) * inner ℝ (mgradient I f y) (mgradient I w y)
  have hfα_cd2 : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ f y ^ α) x :=
    ContMDiffAt.comp (I' := 𝓘(ℝ)) x
      ((Real.contDiffAt_rpow_const (n := 2) (x := f x) (p := α) (Or.inl hfx_pos.ne')).contMDiffAt)
      hf_cd2
  have hflux_md : MDiffAt (T% (linearizedPLaplaceFlux I p w (fun y ↦ f y ^ α))) x :=
    (contMDiffAt_linearizedPLaplaceFlux I (n := 1) p hw2 hfα_cd2 hgrad).mdifferentiableAt
      one_ne_zero
  have hr1_d : HasDerivAt (fun t : ℝ ↦ t ^ (α + p / 2 - 2))
      ((α + p / 2 - 2) * f x ^ (α + p / 2 - 3)) (f x) := by
    have h1 : (α + p / 2 - 2) * f x ^ (α + p / 2 - 2 - 1) =
        (α + p / 2 - 2) * f x ^ (α + p / 2 - 3) := by congr 2; ring
    exact h1 ▸ Real.hasDerivAt_rpow_const (x := f x) (p := α + p / 2 - 2) (Or.inl hfx_pos.ne')
  have hr2_d : HasDerivAt (fun t : ℝ ↦ t ^ (α + p / 2 - 3))
      ((α + p / 2 - 3) * f x ^ (α + p / 2 - 4)) (f x) := by
    have h1 : (α + p / 2 - 3) * f x ^ (α + p / 2 - 3 - 1) =
        (α + p / 2 - 3) * f x ^ (α + p / 2 - 4) := by congr 2; ring
    exact h1 ▸ Real.hasDerivAt_rpow_const (x := f x) (p := α + p / 2 - 3) (Or.inl hfx_pos.ne')
  have hc₁_md : MDifferentiableAt I 𝓘(ℝ) c₁ x :=
    mdifferentiableAt_const.mul (hr1_d.differentiableAt.comp_mdifferentiableAt hf_md)
  have hin_fw_md : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ inner ℝ (mgradient I f y) (mgradient I w y)) x := by
    have h1 := ContMDiffAt.inner_bundle (IB := I) (F := E)
      (E := fun y : M ↦ TangentSpace I y) (b := id) hgf_cd1 hgw_cd1
    exact h1.mdifferentiableAt one_ne_zero
  have hc₂_md : MDifferentiableAt I 𝓘(ℝ) c₂ x :=
    (mdifferentiableAt_const.mul (hr2_d.differentiableAt.comp_mdifferentiableAt hf_md)).mul
      hin_fw_md
  have hflux_ev : linearizedPLaplaceFlux I p w (fun y ↦ f y ^ α) =ᶠ[𝓝 x]
      c₁ • mgradient I f + c₂ • mgradient I w := by
    filter_upwards [hf_cd2.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hfx_pos),
      hf_cd2.eventually_mdifferentiableAt (by norm_num)] with y hy_pos hy_md
    have hfy_pos : 0 < f y := hy_pos
    have hgy_ne : mgradient I w y ≠ 0 := by
      intro h0; have : f y = 0 := by simp [f, h0]
      linarith
    have hgrad_fα : mgradient I (fun z ↦ f z ^ α) y =
        (α * f y ^ (α - 1)) • mgradient I f y := by
      change mgradient I ((fun t : ℝ ↦ t ^ α) ∘ f) y = _
      exact mgradient_comp_hasDerivAt (Real.hasDerivAt_rpow_const (Or.inl hfy_pos.ne')) hy_md
    have hp1 : f y ^ (p / 2 - 1) * (α * f y ^ (α - 1)) = c₁ y := by
      dsimp only [c₁]
      have hr : f y ^ (p / 2 - 1) * f y ^ (α - 1) = f y ^ (α + p / 2 - 2) := by
        rw [← Real.rpow_add hfy_pos]; congr 1; ring
      linear_combination α * hr
    have hp2 : (p - 2) * f y ^ (p / 2 - 2) * (α * f y ^ (α - 1)) =
        α * (p - 2) * f y ^ (α + p / 2 - 3) := by
      have hr : f y ^ (p / 2 - 2) * f y ^ (α - 1) = f y ^ (α + p / 2 - 3) := by
        rw [← Real.rpow_add hfy_pos]; congr 1; ring
      linear_combination α * (p - 2) * hr
    rw [linearizedPLaplaceFlux_eq_of_mgradient_ne_zero I p _ hgy_ne, hgrad_fα]
    change f y ^ (p / 2 - 1) • ((α * f y ^ (α - 1)) • mgradient I f y) +
        ((p - 2) * f y ^ (p / 2 - 2) *
          inner ℝ ((α * f y ^ (α - 1)) • mgradient I f y) (mgradient I w y)) •
          mgradient I w y =
      c₁ y • mgradient I f y + c₂ y • mgradient I w y
    rw [real_inner_smul_left, smul_smul, hp1]
    congr 1; dsimp only [c₂]; congr 1
    linear_combination inner ℝ (mgradient I f y) (mgradient I w y) * hp2
  have hX1_md : MDiffAt (T% (c₁ • mgradient I f)) x := hc₁_md.smul_section hgf_md
  have hX2_md : MDiffAt (T% (c₂ • mgradient I w)) x := hc₂_md.smul_section hgw_md
  have hdiv_flux : linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α) x =
      (c₁ x * laplaceBeltrami I f x + mvfderiv I c₁ x (mgradient I f x)) +
        (c₂ x * laplaceBeltrami I w x + mvfderiv I c₂ x g) := by
    have hcongr : divergence I (linearizedPLaplaceFlux I p w (fun y ↦ f y ^ α)) x =
        divergence I (c₁ • mgradient I f + c₂ • mgradient I w) x := by
      rw [divergence_def, divergence_def, cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        hflux_md (mdifferentiableAt_add_section hX1_md hX2_md) Filter.univ_mem hflux_ev]
    rw [linearizedPLaplaceDiv, hcongr, divergence_add I _ _ x hX1_md hX2_md,
      divergence_smul_function I c₁ (mgradient I f) x hc₁_md hgf_md,
      divergence_smul_function I c₂ (mgradient I w) x hc₂_md hgw_md,
      ← laplaceBeltrami_def, ← laplaceBeltrami_def]
  have hmv_c₁ : mvfderiv I c₁ x (mgradient I f x) =
      α * (α + p / 2 - 2) * f x ^ (α + p / 2 - 3) * ‖mgradient I f x‖ ^ 2 := by
    have hcomp := mvfderiv_comp_apply_of_differentiableAt hr1_d.differentiableAt hf_md
      (mgradient I f x)
    rw [hr1_d.hasFDerivAt.fderiv] at hcomp
    simp only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hcomp
    rw [show c₁ = α • fun y ↦ f y ^ (α + p / 2 - 2) from rfl,
      mvfderiv_const_smul_field, smul_apply, smul_eq_mul, hcomp,
      ← inner_mgradient, real_inner_self_eq_norm_sq]
    ring
  have hmv_infw : mvfderiv I (fun y ↦ inner ℝ (mgradient I f y) (mgradient I w y)) x g =
      hessian I f x g g + (1 / 2) * ‖mgradient I f x‖ ^ 2 := by
    have h1 := hessian_apply_eq_mvfderiv_sub x hf_cd2 (mgradient I w) (mgradient I w) hgw_md
    have hev : (fun y ↦ inner ℝ (mgradient I f y) (mgradient I w y)) =
        fun y ↦ mvfderiv I f y (mgradient I w y) := funext fun y ↦ inner_mgradient _
    rw [hev]; linarith [h1, hmv_f_cov, hnorm_gf]
  have hmv_c₂ : mvfderiv I c₂ x g =
      α * (p - 2) * (α + p / 2 - 3) * f x ^ (α + p / 2 - 4) * inner ℝ (mgradient I f x) g ^ 2 +
        α * (p - 2) * f x ^ (α + p / 2 - 3) *
          (hessian I f x g g + (1 / 2) * ‖mgradient I f x‖ ^ 2) := by
    set u₁ : M → ℝ := fun y ↦ α * (p - 2) * f y ^ (α + p / 2 - 3)
    have hu₁_md : MDifferentiableAt I 𝓘(ℝ) u₁ x :=
      mdifferentiableAt_const.mul (hr2_d.differentiableAt.comp_mdifferentiableAt hf_md)
    have hmv_u₁ : mvfderiv I u₁ x g =
        α * (p - 2) * (α + p / 2 - 3) * f x ^ (α + p / 2 - 4) * inner ℝ (mgradient I f x) g := by
      have hcomp := mvfderiv_comp_apply_of_differentiableAt hr2_d.differentiableAt hf_md g
      rw [hr2_d.hasFDerivAt.fderiv] at hcomp
      simp only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hcomp
      rw [show u₁ = (α * (p - 2)) • fun y ↦ f y ^ (α + p / 2 - 3) from rfl,
        mvfderiv_const_smul_field, smul_apply, smul_eq_mul, hcomp, ← inner_mgradient]
      ring
    rw [show c₂ = fun y ↦ u₁ y * inner ℝ (mgradient I f y) (mgradient I w y) from rfl,
      mvfderiv_fun_mul hu₁_md hin_fw_md]
    simp only [add_apply, smul_apply, smul_eq_mul, hmv_u₁, hmv_infw]
    dsimp only [u₁]; ring
  have hHww_md : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ hessian I w y (mgradient I w y) (mgradient I w y)) x := by
    obtain ⟨V, hVx, -, hV⟩ := hw.contMDiffOn (m := 3) le_rfl (by simp)
    rw [insert_eq_of_mem (mem_univ x), nhdsWithin_univ] at hVx
    obtain ⟨U, hUV, hU_open, hxU⟩ := _root_.mem_nhds_iff.mp hVx
    exact (contMDiffAt_hessian_pair (n := 1) (m := ∞) (k := ∞) (by simp) (by simp)
      hU_open (hV.mono hUV) hxU hgw_cd1 hgw_cd1).mdifferentiableAt one_ne_zero
  have hH_f_gg : hessian I f x g g =
      2 * mvfderiv I (fun y ↦ hessian I w y (mgradient I w y) (mgradient I w y)) x g -
        2 * ‖cov (mgradient I w) x g‖ ^ 2 := by
    have h1 := hessian_apply_eq_mvfderiv_sub x hf_cd2 (mgradient I w) (mgradient I w) hgw_md
    have hmv_eq : (fun y ↦ mvfderiv I f y (mgradient I w y)) =ᶠ[𝓝 x]
        fun y ↦ (2 : ℝ) * hessian I w y (mgradient I w y) (mgradient I w y) := by
      filter_upwards [hgw_cd2.eventually_mdifferentiableAt (by norm_num)] with y hgm
      rw [show f = fun z ↦ inner ℝ (mgradient I w z) (mgradient I w z) from
        funext fun z ↦ (real_inner_self_eq_norm_sq _).symm]
      have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
        (mgradient I w) hgm hgm
      dsimp only at hmc
      rw [← real_inner_comm (mgradient I w y)
        (leviCivitaConnection I M (mgradient I w) y (mgradient I w y)),
        ← I.hessian_eq_inner_leviCivitaConnection_mgradient] at hmc
      linarith
    have h2 : mvfderiv I (fun y ↦ mvfderiv I f y (mgradient I w y)) x g =
        2 * mvfderiv I (fun y ↦ hessian I w y (mgradient I w y) (mgradient I w y)) x g := by
      rw [hmv_eq.mvfderiv_eq,
        show (fun y ↦ (2 : ℝ) * hessian I w y (mgradient I w y) (mgradient I w y)) =
          (2 : ℝ) • fun y ↦ hessian I w y (mgradient I w y) (mgradient I w y) from rfl,
        mvfderiv_const_smul_field, smul_apply, smul_eq_mul]
    rw [h1, h2, hmv_f_cov]
  let φ_p : ℝ → ℝ := fun t ↦ t ^ ((p - 2) / 2)
  have hφp_d : HasDerivAt φ_p (((p - 2) / 2) * f x ^ (p / 2 - 2)) (f x) := by
    have h1 : ((p - 2) / 2) * f x ^ ((p - 2) / 2 - 1) =
        ((p - 2) / 2) * f x ^ (p / 2 - 2) := by congr 2; ring
    exact h1 ▸ Real.hasDerivAt_rpow_const (x := f x) (p := (p - 2) / 2) (Or.inl hfx_pos.ne')
  have hΔp_ev : pLaplaceBeltrami I p w =ᶠ[𝓝 x]
      fun y ↦ φ_p (f y) * (laplaceBeltrami I w y +
        (p - 2) * (hessian I w y (mgradient I w y) (mgradient I w y) / f y)) := by
    filter_upwards [] with y
    rw [pLaplaceBeltrami_def]
    simp only [φ_p, f, ← Real.rpow_natCast ‖mgradient I w y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 2; ring
  have hlap_md : MDifferentiableAt I 𝓘(ℝ) (laplaceBeltrami I w) x :=
    (contMDiffAt_laplaceBeltrami_of_smooth I (n := 1) (hw.of_le (by norm_num))).mdifferentiableAt
      one_ne_zero
  have hA_md : MDifferentiableAt I 𝓘(ℝ)
      (fun y ↦ hessian I w y (mgradient I w y) (mgradient I w y) / f y) x :=
    hHww_md.div hf_md hfx_pos.ne'
  have hpow_p2 : f x ^ (p / 2 - 2) * f x = f x ^ (p / 2 - 1) := by
    rw [← Real.rpow_add_one hfx_pos.ne']; congr 1; ring
  have hmv_φf : mvfderiv I (fun y ↦ φ_p (f y)) x g = (p - 2) * f x ^ (p / 2 - 1) * A := by
    have hcomp := mvfderiv_comp_apply_of_differentiableAt hφp_d.differentiableAt hf_md g
    rw [hφp_d.hasFDerivAt.fderiv] at hcomp
    simp only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      hmv_f_g] at hcomp
    rw [hcomp]; linear_combination (p - 2) * A * hpow_p2
  have hmv_A : mvfderiv I (fun y ↦ hessian I w y (mgradient I w y) (mgradient I w y) / f y) x g =
      (1 / 2) * hessian I f x g g / f x + (1 / 4) * ‖mgradient I f x‖ ^ 2 / f x - 2 * A ^ 2 := by
    have hinv : mvfderiv I (fun y ↦ (f y)⁻¹) x g = -(f x ^ 2)⁻¹ * mvfderiv I f x g := by
      simpa only [Function.comp_def, fderiv_inv, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, mul_comm] using
        mvfderiv_comp_apply_of_differentiableAt (differentiableAt_inv (x := f x) hfx_pos.ne')
          hf_md g
    have hfinv_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (f y)⁻¹) x := hf_md.inv hfx_pos.ne'
    rw [show (fun y ↦ hessian I w y (mgradient I w y) (mgradient I w y) / f y) =
      fun y ↦ hessian I w y (mgradient I w y) (mgradient I w y) * (f y)⁻¹ from
      funext fun y ↦ div_eq_mul_inv _ _,
      mvfderiv_fun_mul hHww_md hfinv_md]
    simp only [add_apply, smul_apply, smul_eq_mul, hinv, hmv_f_g]
    have hHgg : hessian I w x g g = f x * A := by
      dsimp only [A, f]; rw [normalizedHessianGrad_def]
      have hgn' : ‖mgradient I w x‖ ≠ 0 := hgn.ne'
      change hessian I w x (mgradient I w x) (mgradient I w x) = _
      field_simp [hgn']
    have hH_mv : mvfderiv I (fun y ↦ hessian I w y (mgradient I w y) (mgradient I w y)) x g =
        (1 / 2) * hessian I f x g g + (1 / 4) * ‖mgradient I f x‖ ^ 2 := by
      linarith [hH_f_gg, hnorm_gf]
    rw [hHgg, hH_mv]; field_simp [hfx_pos.ne']; ring
  have hmv_Δp : inner ℝ (mgradient I (pLaplaceBeltrami I p w) x) g =
      f x ^ (p / 2 - 1) * inner ℝ (mgradient I (laplaceBeltrami I w) x) g +
        (p - 2) * f x ^ (p / 2 - 1) * A * laplaceBeltrami I w x +
        (p - 2) * f x ^ (p / 2 - 2) *
          ((1 / 2) * hessian I f x g g + (1 / 4) * ‖mgradient I f x‖ ^ 2) +
        (p - 2) * (p - 4) * f x ^ (p / 2 - 1) * A ^ 2 := by
    rw [inner_mgradient, inner_mgradient]
    have hφf_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ φ_p (f y)) x :=
      hφp_d.differentiableAt.comp_mdifferentiableAt hf_md
    have hpA_md : MDifferentiableAt I 𝓘(ℝ)
        (fun y ↦ (p - 2) * (hessian I w y (mgradient I w y) (mgradient I w y) / f y)) x :=
      mdifferentiableAt_const.mul hA_md
    have hsum_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ laplaceBeltrami I w y +
        (p - 2) * (hessian I w y (mgradient I w y) (mgradient I w y) / f y)) x :=
      hlap_md.add hpA_md
    rw [hΔp_ev.mvfderiv_eq, mvfderiv_fun_mul hφf_md hsum_md]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [show (fun y ↦ laplaceBeltrami I w y +
        (p - 2) * (hessian I w y (mgradient I w y) (mgradient I w y) / f y)) =
      laplaceBeltrami I w +
        fun y ↦ (p - 2) * (hessian I w y (mgradient I w y) (mgradient I w y) / f y) from rfl,
      mvfderiv_add hlap_md hpA_md, add_apply,
      show (fun y ↦ (p - 2) * (hessian I w y (mgradient I w y) (mgradient I w y) / f y)) =
        (p - 2) • fun y ↦ hessian I w y (mgradient I w y) (mgradient I w y) / f y from rfl,
      mvfderiv_const_smul_field, smul_apply, smul_eq_mul, hmv_A, hmv_φf]
    have hφf_val : φ_p (f x) = f x ^ (p / 2 - 1) := by dsimp only [φ_p]; congr 1; ring
    have hHdiv : hessian I w x g g / f x = A := by
      dsimp only [A, f]; rw [normalizedHessianGrad_def]
    rw [hφf_val, hHdiv, show f x ^ (p / 2 - 1) = f x ^ (p / 2 - 2) * f x from hpow_p2.symm]
    field_simp [hfx_pos.ne']; ring
  have hboch := laplaceBeltrami_norm_sq_mgradient_of_contMDiffAt_three hx hw
    (stdOrthonormalBasis ℝ (TangentSpace I x))
  rw [← hessianSqNorm_def] at hboch
  have hlap_f : laplaceBeltrami I f x =
      2 * (hessianSqNorm I w x + inner ℝ (mgradient I (laplaceBeltrami I w) x) g +
        cov.ricciTensor x g g) := by
    linarith [hboch]
  have hr_a3 : f x ^ (α + p / 2 - 3) = f x ^ (α + p / 2 - 4) * f x := by
    rw [← Real.rpow_add_one hfx_pos.ne']; congr 1; ring
  have hr_a2 : f x ^ (α + p / 2 - 2) = f x ^ (α + p / 2 - 4) * f x ^ 2 := by
    rw [← Real.rpow_natCast (f x) 2, ← Real.rpow_add hfx_pos]; congr 1; push_cast; ring
  have hr_am1_p1 : f x ^ (α - 1) * f x ^ (p / 2 - 1) = f x ^ (α + p / 2 - 4) * f x ^ 2 := by
    rw [← Real.rpow_add hfx_pos, ← Real.rpow_natCast (f x) 2, ← Real.rpow_add hfx_pos]
    congr 1; push_cast; ring
  have hr_am1_p2 : f x ^ (α - 1) * f x ^ (p / 2 - 2) = f x ^ (α + p / 2 - 4) * f x := by
    rw [← Real.rpow_add hfx_pos, ← Real.rpow_add_one hfx_pos.ne']; congr 1; ring
  rw [hdiv_flux, hmv_c₁, hmv_c₂, hlap_f, hmv_Δp]
  dsimp only [c₁, c₂]
  change α * f x ^ (α + p / 2 - 2) *
        (2 * (hessianSqNorm I w x + inner ℝ (mgradient I (laplaceBeltrami I w) x) g +
          cov.ricciTensor x g g)) +
      α * (α + p / 2 - 2) * f x ^ (α + p / 2 - 3) * ‖mgradient I f x‖ ^ 2 +
      (α * (p - 2) * f x ^ (α + p / 2 - 3) * inner ℝ (mgradient I f x) g *
          laplaceBeltrami I w x +
        (α * (p - 2) * (α + p / 2 - 3) * f x ^ (α + p / 2 - 4) *
            inner ℝ (mgradient I f x) g ^ 2 +
          α * (p - 2) * f x ^ (α + p / 2 - 3) *
            (hessian I f x g g + 1 / 2 * ‖mgradient I f x‖ ^ 2))) =
    α * (α + p / 2 - 2) * f x ^ (α + p / 2 - 3) * ‖mgradient I f x‖ ^ 2 +
      2 * α * f x ^ (α + p / 2 - 2) * (hessianSqNorm I w x + cov.ricciTensor x g g) +
      α * (p - 2) * (α - 1) * f x ^ (α + p / 2 - 4) * inner ℝ (mgradient I f x) g ^ 2 +
      2 * α * f x ^ (α - 1) *
        (f x ^ (p / 2 - 1) * inner ℝ (mgradient I (laplaceBeltrami I w) x) g +
          (p - 2) * f x ^ (p / 2 - 1) * A * laplaceBeltrami I w x +
          (p - 2) * f x ^ (p / 2 - 2) *
            (1 / 2 * hessian I f x g g + 1 / 4 * ‖mgradient I f x‖ ^ 2) +
          (p - 2) * (p - 4) * f x ^ (p / 2 - 1) * A ^ 2)
  rw [hin_fg, hr_a3, hr_a2]
  linear_combination
    -2 * α * inner ℝ (mgradient I (laplaceBeltrami I w) x) g * hr_am1_p1 -
    2 * α * (p - 2) * A * laplaceBeltrami I w x * hr_am1_p1 -
    2 * α * (p - 2) * (1 / 2 * hessian I f x g g + 1 / 4 * ‖mgradient I f x‖ ^ 2) * hr_am1_p2 -
    2 * α * (p - 2) * (p - 4) * A ^ 2 * hr_am1_p1

end PointwisePBochnerDiv

/-! ### 3. Orthonormal-frame Hessian bounds and normalized `p`-Bochner lower bound -/

section OrthonormalFrameBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Radial gradient inequality: at any `C²` point with `∇w(x) ≠ 0`, setting `f(y) = ‖∇w(y)‖²`,
`4 A_w(x)² ≤ ‖∇f(x)‖² / f(x)`. -/
theorem four_mul_normalizedHessianGrad_sq_le [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {w : M → ℝ} {x : M} (hw : ContMDiffAt I 𝓘(ℝ) 2 w x) (hgrad : mgradient I w x ≠ 0) :
    4 * normalizedHessianGrad I w x ^ 2 ≤
      ‖mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x‖ ^ 2 / ‖mgradient I w x‖ ^ 2 := by
  set f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
  have hf_pos : 0 < f x := sq_pos_of_pos (norm_pos_iff.mpr hgrad)
  have hin := inner_mgradient_norm_sq_mgradient hw hgrad
  have hcs : inner ℝ (mgradient I f x) (mgradient I w x) ^ 2 ≤ ‖mgradient I f x‖ ^ 2 * f x := by
    have h1 := abs_real_inner_le_norm (mgradient I f x) (mgradient I w x)
    have h2 := mul_self_le_mul_self (abs_nonneg _) h1
    simpa only [sq, abs_mul_abs_self, mul_mul_mul_comm, f] using h2
  rw [le_div_iff₀ hf_pos]
  have hsq : (2 * f x * normalizedHessianGrad I w x) ^ 2 ≤ ‖mgradient I f x‖ ^ 2 * f x := by
    rwa [← hin]
  have hmul : f x * (4 * normalizedHessianGrad I w x ^ 2 * f x - ‖mgradient I f x‖ ^ 2) ≤ 0 := by
    linarith [hsq]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hmul hf_pos)

/-- **Adapted orthonormal-frame Hessian lower bound.** In dimension `finrank ℝ E ≥ 2`, at any `C²`
point where `∇w(x) ≠ 0`, with `f(y) = ‖∇w(y)‖²`,
`|H_w(x)|² ≥ ‖∇f(x)‖² / (4 f(x)) + (Δw(x) - A_w(x))² / (finrank ℝ E - 1)`. -/
theorem hessianSqNorm_ge_norm_mgradient_sq_add_trace_sq
    (hn : 2 ≤ Module.finrank ℝ E) [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {w : M → ℝ} {x : M} (hw : ContMDiffAt I 𝓘(ℝ) 2 w x) (hgrad : mgradient I w x ≠ 0) :
    let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
    hessianSqNorm I w x ≥
      ‖mgradient I f x‖ ^ 2 / (4 * f x) +
        (laplaceBeltrami I w x - normalizedHessianGrad I w x) ^ 2 /
          ((Module.finrank ℝ E : ℝ) - 1) := by
  classical
  intro f
  set g := mgradient I w x
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr hgrad
  set ν : TangentSpace I x := ‖g‖⁻¹ • g
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgn), inv_mul_cancel₀ hgn.ne']
  have horth : Orthonormal ℝ ((↑) : ({ν} : Set (TangentSpace I x)) → TangentSpace I x) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨c, hc⟩
    simp only [Set.mem_singleton_iff] at ha hc; subst ha hc; simp [hν_norm]
  obtain ⟨uFin, b, hsub, hb_ext⟩ := horth.exists_orthonormalBasis_extension
  let i₀ : uFin := ⟨ν, hsub (Set.mem_singleton ν)⟩
  have hb0 : b i₀ = ν := by simpa [i₀] using congrFun hb_ext ⟨ν, hsub rfl⟩
  have hHν : hessian I w x ν ν = normalizedHessianGrad I w x := by
    rw [normalizedHessianGrad_def]; simp only [ν, hessian_smul_left, hessian_smul_right, g]
    field_simp [hgn.ne']
  let rest : Finset uFin := Finset.univ.erase i₀
  have hcard : rest.card + 1 = Module.finrank ℝ E := by
    have htot : Fintype.card uFin = Module.finrank ℝ E := by
      have := Module.finrank_eq_card_basis b.toBasis
      have : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
      omega
    simpa only [rest, Finset.card_univ, htot] using Finset.card_erase_add_one (Finset.mem_univ i₀)
  have hn1_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hn
    linarith
  have hrcard : (rest.card : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    have : (rest.card : ℝ) + 1 = (Module.finrank ℝ E : ℝ) := by exact_mod_cast hcard
    linarith
  have hrow0 : ∑ j, hessian I w x ν (b j) ^ 2 = ‖mgradient I f x‖ ^ 2 / (4 * f x) := by
    have hgrad_f : mgradient I f x = (2 : ℝ) • leviCivitaConnection I M (mgradient I w) x g :=
      mgradient_norm_sq_eq hw
    have hcov_ν : leviCivitaConnection I M (mgradient I w) x ν = (2 * ‖g‖)⁻¹ • mgradient I f x := by
      rw [hgrad_f, show ν = ‖g‖⁻¹ • g from rfl, map_smul, smul_smul, mul_inv_rev]
      congr 1; ring_nf
    have hsum_b : ∑ j, hessian I w x ν (b j) ^ 2 =
        ‖leviCivitaConnection I M (mgradient I w) x ν‖ ^ 2 := by
      simpa only [I.hessian_eq_inner_leviCivitaConnection_mgradient] using b.sum_sq_inner_left
        (leviCivitaConnection I M (mgradient I w) x ν)
    rw [hsum_b, hcov_ν, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (mul_pos (by norm_num) hgn)), mul_pow, inv_pow,
      show f x = ‖g‖ ^ 2 from rfl, div_eq_mul_inv]
    ring
  have hΔ : laplaceBeltrami I w x - normalizedHessianGrad I w x =
      ∑ i ∈ rest, hessian I w x (b i) (b i) := by
    have h1 : laplaceBeltrami I w x =
        normalizedHessianGrad I w x + ∑ i ∈ rest, hessian I w x (b i) (b i) := by
      rw [laplaceBeltrami_eq_sum_hessian I w x b, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        hb0, hHν]
    linarith
  have hrest_ge : (laplaceBeltrami I w x - normalizedHessianGrad I w x) ^ 2 /
        ((Module.finrank ℝ E : ℝ) - 1) ≤
      ∑ i ∈ rest, ∑ j, hessian I w x (b i) (b j) ^ 2 := by
    have hdiag : ∑ i ∈ rest, hessian I w x (b i) (b i) ^ 2 ≤
        ∑ i ∈ rest, ∑ j, hessian I w x (b i) (b j) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum
        (f := fun j ↦ hessian I w x (b i) (b j) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    refine le_trans ?_ hdiag
    rw [hΔ, div_le_iff₀ hn1_pos, mul_comm, ← hrcard]
    exact sq_sum_le_card_mul_sum_sq
  rw [hessianSqNorm_eq_sum_of_orthonormalBasis I w x b,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hb0, hrow0]
  exact add_le_add_right hrest_ge _

/-- **Normalized `p`-Bochner lower bound for `ℒ_w(‖∇w‖ ^ (2α))`.**
On a smooth Hausdorff Riemannian manifold (possibly with boundary) of dimension `finrank ℝ E ≥ 2`
with smooth metric, for `p > 1` and `α > 3 / 2`, at any interior point `x ∉ I.boundary M` where
`w` is `C³` and `∇w(x) ≠ 0`, setting `f(y) = ‖∇w(y)‖²` and `A = A_w(x)`:
`f(x)^(2 - α - p/2) / (2α) * ℒ_w(f ^ α)(x) ≥ (2α - 1)(p - 1) A² +`
`(1 / (finrank ℝ E - 1)) * (Δ_p w(x) f(x)^(1 - p/2) - (p - 1) A)² +`
`Ric_x(∇w(x), ∇w(x)) + f(x)^(1 - p/2) ⟪∇(Δ_p w)(x), ∇w(x)⟫`. -/
theorem div_two_mul_alpha_linearizedPLaplaceDiv_ge
    [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hn : 2 ≤ Module.finrank ℝ E) {p α : ℝ} (hp : 1 < p) (hα : 3 / 2 < α)
    {w : M → ℝ} {x : M} (hx : x ∉ I.boundary M)
    (hw : ContMDiffAt I 𝓘(ℝ) 3 w x) (hgrad : mgradient I w x ≠ 0) :
    let f : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
    let A : ℝ := normalizedHessianGrad I w x
    f x ^ (2 - α - p / 2) / (2 * α) * linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α) x ≥
      (2 * α - 1) * (p - 1) * A ^ 2 +
        1 / ((Module.finrank ℝ E : ℝ) - 1) *
          (pLaplaceBeltrami I p w x * f x ^ (1 - p / 2) - (p - 1) * A) ^ 2 +
        (leviCivitaConnection I M).ricciTensor x (mgradient I w x) (mgradient I w x) +
        f x ^ (1 - p / 2) *
          inner ℝ (mgradient I (pLaplaceBeltrami I p w) x) (mgradient I w x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro f A
  have hgn : 0 < ‖mgradient I w x‖ := norm_pos_iff.mpr hgrad
  have hf_pos : 0 < f x := sq_pos_of_pos hgn
  have hα_pos : 0 < α := by linarith
  have hw2 : ContMDiffAt I 𝓘(ℝ) 2 w x := hw.of_le (by norm_num)
  have hboch := linearizedPLaplaceDiv_norm_sq_rpow p α hx hw hgrad
  have hin_fg : inner ℝ (mgradient I f x) (mgradient I w x) = 2 * f x * A :=
    inner_mgradient_norm_sq_mgradient hw2 hgrad
  have hrad := four_mul_normalizedHessianGrad_sq_le hw2 hgrad
  have hhess := hessianSqNorm_ge_norm_mgradient_sq_add_trace_sq hn hw2 hgrad
  -- Express `Δw - A` in terms of `Δ_p w * f^(1 - p/2) - (p - 1) A`.
  have hΔp_rel : laplaceBeltrami I w x - A =
      pLaplaceBeltrami I p w x * f x ^ (1 - p / 2) - (p - 1) * A := by
    have hpow : ‖mgradient I w x‖ ^ (p - 2) * f x ^ (1 - p / 2) = 1 := by
      dsimp only [f]
      rw [← Real.rpow_natCast ‖mgradient I w x‖ 2, ← Real.rpow_mul hgn.le,
        ← Real.rpow_add hgn]
      convert Real.rpow_zero ‖mgradient I w x‖ using 2; ring
    rw [pLaplaceBeltrami_def, ← normalizedHessianGrad_def]
    dsimp only [A]
    linear_combination -(laplaceBeltrami I w x + (p - 2) * A) * hpow
  -- Exponent cancellations when multiplying `ℒ_w(f^α)` by `f^(2 - α - p/2) / (2α)`.
  have hr1 : f x ^ (2 - α - p / 2) * f x ^ (α + p / 2 - 3) = (f x)⁻¹ := by
    rw [← Real.rpow_add hf_pos, ← Real.rpow_neg_one (f x)]; congr 1; ring
  have hr2 : f x ^ (2 - α - p / 2) * f x ^ (α + p / 2 - 2) = 1 := by
    rw [← Real.rpow_add hf_pos]; convert Real.rpow_zero (f x) using 2; ring
  have hr3 : f x ^ (2 - α - p / 2) * f x ^ (α + p / 2 - 4) * f x ^ 2 = 1 := by
    rw [← Real.rpow_add hf_pos, ← Real.rpow_natCast (f x) 2, ← Real.rpow_add hf_pos]
    convert Real.rpow_zero (f x) using 2; push_cast; ring
  have hr4 : f x ^ (2 - α - p / 2) * f x ^ (α - 1) = f x ^ (1 - p / 2) := by
    rw [← Real.rpow_add hf_pos]; congr 1; ring
  have hnorm_eq :
      f x ^ (2 - α - p / 2) / (2 * α) * linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α) x =
        ((α + p / 2 - 2) / 2) * (‖mgradient I f x‖ ^ 2 / f x) +
          hessianSqNorm I w x +
          (leviCivitaConnection I M).ricciTensor x (mgradient I w x) (mgradient I w x) +
          2 * (p - 2) * (α - 1) * A ^ 2 +
          f x ^ (1 - p / 2) *
            inner ℝ (mgradient I (pLaplaceBeltrami I p w) x) (mgradient I w x) := by
    have h2α : (2 * α : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hα_pos.ne'
    have hmul :
        f x ^ (2 - α - p / 2) * linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α) x =
          (2 * α) * (((α + p / 2 - 2) / 2) * (‖mgradient I f x‖ ^ 2 / f x) +
            hessianSqNorm I w x +
            (leviCivitaConnection I M).ricciTensor x (mgradient I w x) (mgradient I w x) +
            2 * (p - 2) * (α - 1) * A ^ 2 +
            f x ^ (1 - p / 2) *
              inner ℝ (mgradient I (pLaplaceBeltrami I p w) x) (mgradient I w x)) := by
      rw [hboch, hin_fg]
      dsimp only
      rw [div_eq_mul_inv (‖mgradient I f x‖ ^ 2) (f x)]
      linear_combination
        α * (α + p / 2 - 2) * ‖mgradient I f x‖ ^ 2 * hr1 +
        2 * α * (hessianSqNorm I w x +
          (leviCivitaConnection I M).ricciTensor x (mgradient I w x) (mgradient I w x)) * hr2 +
        4 * α * (p - 2) * (α - 1) * A ^ 2 * hr3 +
        2 * α * inner ℝ (mgradient I (pLaplaceBeltrami I p w) x) (mgradient I w x) * hr4
    calc
      f x ^ (2 - α - p / 2) / (2 * α) * linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α) x
          = (f x ^ (2 - α - p / 2) * linearizedPLaplaceDiv I p w (fun y ↦ f y ^ α) x) /
              (2 * α) := div_mul_eq_mul_div _ _ _
      _ = _ := by rw [hmul, mul_div_cancel_left₀ _ h2α]
  have hhess' :
      ‖mgradient I f x‖ ^ 2 / (4 * f x) +
          1 / ((Module.finrank ℝ E : ℝ) - 1) *
            (pLaplaceBeltrami I p w x * f x ^ (1 - p / 2) - (p - 1) * A) ^ 2 ≤
        hessianSqNorm I w x := by
    have h1 : ‖mgradient I f x‖ ^ 2 / (4 * f x) +
        (laplaceBeltrami I w x - A) ^ 2 / ((Module.finrank ℝ E : ℝ) - 1) ≤
        hessianSqNorm I w x := hhess
    rw [hΔp_rel] at h1
    linarith [one_div_mul_eq_div ((Module.finrank ℝ E : ℝ) - 1)
      ((pLaplaceBeltrami I p w x * f x ^ (1 - p / 2) - (p - 1) * A) ^ 2)]
  have hq_split : ‖mgradient I f x‖ ^ 2 / (4 * f x) = (1 / 4) * (‖mgradient I f x‖ ^ 2 / f x) := by
    ring
  have hrad_term :
      (2 * α - 1) * (p - 1) * A ^ 2 ≤
        ((2 * α + p - 3) / 4) * (‖mgradient I f x‖ ^ 2 / f x) +
          2 * (p - 2) * (α - 1) * A ^ 2 := by
    have hc_pos : 0 ≤ (2 * α + p - 3) / 4 := by linarith
    have hrad' : 4 * A ^ 2 ≤ ‖mgradient I f x‖ ^ 2 / f x := hrad
    have hmul_rad : ((2 * α + p - 3) / 4) * (4 * A ^ 2) ≤
        ((2 * α + p - 3) / 4) * (‖mgradient I f x‖ ^ 2 / f x) :=
      mul_le_mul_of_nonneg_left hrad' hc_pos
    linarith
  rw [hnorm_eq]
  linarith [hhess', hq_split, hrad_term]

end OrthonormalFrameBounds

/-! ### 4. Integration by parts on open subsets -/

section IntegrationByParts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Local integration by parts for `linearizedPLaplaceDiv` on open subsets.**
On a boundaryless smooth Riemannian manifold, if `w` and `ψ` are `C²` on an open set `U` with
`∇w(x) ≠ 0` for all `x ∈ U`, and `φ : M → ℝ` is a compactly supported `C¹` test function with
`tsupport φ ⊆ U`, then
`∫ x in U, φ x * ℒ_w(ψ)(x) dV = -∫ x in U, ⟪‖∇w(x)‖^(p-2) 𝒜_w(∇ψ(x)), ∇φ(x)⟫ dV`. -/
theorem integral_mul_linearizedPLaplaceDiv (p : ℝ) {U : Set M} (hU : IsOpen U)
    {w ψ φ : M → ℝ} (hw : ContMDiffOn I 𝓘(ℝ) 2 w U) (hg : ∀ x ∈ U, mgradient I w x ≠ 0)
    (hψ : ContMDiffOn I 𝓘(ℝ) 2 ψ U) (hφ : ContMDiff I 𝓘(ℝ) 1 φ)
    (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x in U, φ x * linearizedPLaplaceDiv I p w ψ x ∂riemannianVolume I M =
      -∫ x in U, inner ℝ (linearizedPLaplaceFlux I p w ψ x) (mgradient I φ x)
        ∂riemannianVolume I M := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨σ, hσ, hσ1, -, hσU, -⟩ :=
    hφc.exists_contMDiff_one_nhds_tsupport_subset I hU hφU
  have hfluxU : ContMDiffOn I I.tangent 1 (T% (linearizedPLaplaceFlux I p w ψ)) U :=
    contMDiffOn_linearizedPLaplaceFlux I (n := 1) p hU
      (by simpa only [one_add_one_eq_two] using hw)
      (by simpa only [one_add_one_eq_two] using hψ) hg
  set X : (x : M) → TangentSpace I x := σ • linearizedPLaplaceFlux I p w ψ
  have hX : ContMDiff I I.tangent 1 (T% X) :=
    ((hσ.of_le (by simp)).contMDiffOn (s := U)).smul_section_of_tsupport hU hσU hfluxU
  have hφ_zero : ∀ x ∉ tsupport φ, φ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  have hgφ_zero : ∀ x ∉ tsupport φ, mgradient I φ x = 0 := fun x hx ↦
    mgradient_eq_zero_iff.mpr ((notMem_tsupport_iff_eventuallyEq.mp hx).mvfderiv_eq.trans
      mvfderiv_zero)
  have hlhs_pt : ∀ x, φ x * divergence I X x = φ x * linearizedPLaplaceDiv I p w ψ x := fun x ↦ by
    by_cases hx : x ∈ tsupport φ
    · have hxU : x ∈ U := hφU hx
      have hσ_nhds : σ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        Filter.mem_of_superset (mem_nhdsSet_iff_forall.mp hσ1 x hx) fun y hy ↦ hy
      have hX_ev : X =ᶠ[𝓝 x] linearizedPLaplaceFlux I p w ψ := by
        filter_upwards [hσ_nhds] with y hy
        change σ y • linearizedPLaplaceFlux I p w ψ y = _
        rw [hy, one_smul]
      have hfl_md : MDiffAt (T% (linearizedPLaplaceFlux I p w ψ)) x :=
        (hfluxU.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt one_ne_zero
      have hX_md : MDiffAt (T% X) x := (hX x).mdifferentiableAt one_ne_zero
      have hdiv : divergence I X x = linearizedPLaplaceDiv I p w ψ x := by
        rw [linearizedPLaplaceDiv, divergence_def, divergence_def,
          (leviCivitaConnection I M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
            hX_md hfl_md Filter.univ_mem hX_ev]
      rw [hdiv]
    · rw [hφ_zero x hx, zero_mul, zero_mul]
  have hrhs_pt : ∀ x, mvfderiv I φ x (X x) =
      inner ℝ (linearizedPLaplaceFlux I p w ψ x) (mgradient I φ x) := fun x ↦ by
    rw [← inner_mgradient_right]
    by_cases hx : x ∈ tsupport φ
    · have hσx : σ x = 1 :=
        mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hσ1 x hx)
      change inner ℝ (σ x • linearizedPLaplaceFlux I p w ψ x) (mgradient I φ x) = _
      rw [hσx, one_smul]
    · rw [hgφ_zero x hx, inner_zero_right, inner_zero_right]
  have hlhs_set : ∫ x in U, φ x * linearizedPLaplaceDiv I p w ψ x ∂riemannianVolume I M =
      ∫ x, φ x * divergence I X x ∂riemannianVolume I M := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hφ_zero x fun h ↦ hx (hφU h), zero_mul]]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hlhs_pt x).symm)
  have hrhs_set : ∫ x in U, inner ℝ (linearizedPLaplaceFlux I p w ψ x) (mgradient I φ x)
        ∂riemannianVolume I M =
      ∫ x, mvfderiv I φ x (X x) ∂riemannianVolume I M := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hgφ_zero x fun h ↦ hx (hφU h), inner_zero_right]]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ (hrhs_pt x).symm)
  rw [hlhs_set, hrhs_set]
  exact integral_mul_divergence hφ hφc hX

end IntegrationByParts

end TauCeti.Manifold
