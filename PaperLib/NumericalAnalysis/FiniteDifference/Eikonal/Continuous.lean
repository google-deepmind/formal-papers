/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Continuous Eikonal Equation, Interface Normal Flow, and Spherical Crossing-Time Maps

This module develops the continuous geometric and analytic foundations of level-set interface
propagation and stationary eikonal equations on real inner product and Hilbert spaces, proved
under standard Lean axioms:

1. **Normal and tangential velocity decomposition**: orthogonal splitting
   $v = v_{\mathrm{n}} + v_{\mathrm{t}}$ of $v \in E$ along $n \in E$ via `normalVel` and
   `tangentialVel`, with linearity, orientation invariance, idempotence, and the Pythagorean
   identity $\|v\|^2 = \|v_{\mathrm{n}}\|^2 + \|v_{\mathrm{t}}\|^2$ when $\|n\| = 1$.
2. **Crossing-time interface flow and stationary eikonal equation**: the normalized gradient
   direction `unitGradNormal`, the stationary eikonal predicate `IsStationaryEikonalOn` requiring
   pointwise differentiability and $\|\nabla \varphi(x)\| = 1 / F(x)$, and the chain-rule
   derivation along $\dot{x}(t) = F(x(t), t) \, \widehat{\nabla \varphi}(x(t))$ with
   $\frac{d}{dt}(\varphi \circ x)(t) = 1$ proving $\nabla \varphi(x(t)) \neq 0$,
   $\|\widehat{\nabla \varphi}(x(t))\| = 1$, $F(x(t), t) > 0$, and
   $\|\nabla \varphi(x(t))\| = 1 / F(x(t), t)$.
3. **Radial crossing-time solutions, spherical isocontours, and multi-source envelopes**:
   closed-form crossing-time maps `radialCrossingTime` and `unitRadialCrossingTime`, sphere
   isocontour identities (and empty-isocontour sharpness when $R + F t < 0$), radial gradient
   formulas away from the source center, non-differentiability at the center on nontrivial spaces,
   normal-ray ODE trajectories `radialRay`, and two-source minimum envelopes
   `twoSourceCrossingTime` with concrete planar examples on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* **Normal and tangential velocity decomposition**: `PaperLib.NumericalAnalysis.normalVel`,
  `PaperLib.NumericalAnalysis.tangentialVel`,
  `PaperLib.NumericalAnalysis.normalVel_add_tangentialVel`,
  `PaperLib.NumericalAnalysis.norm_normalVel_unit`,
  `PaperLib.NumericalAnalysis.inner_tangentialVel_unit`,
  `PaperLib.NumericalAnalysis.inner_normalVel_tangentialVel_eq_zero`,
  `PaperLib.NumericalAnalysis.norm_sq_eq_norm_sq_normalVel_add_tangentialVel`,
  `PaperLib.NumericalAnalysis.normalVel_eq_zero_iff`,
  `PaperLib.NumericalAnalysis.tangentialVel_eq_self_iff_normalVel_eq_zero`.
* **Crossing-time flow and stationary eikonal equation**:
  `PaperLib.NumericalAnalysis.unitGradNormal`,
  `PaperLib.NumericalAnalysis.norm_unitGradNormal`,
  `PaperLib.NumericalAnalysis.norm_smul_unitGradNormal`,
  `PaperLib.NumericalAnalysis.IsStationaryEikonalOn`,
  `PaperLib.NumericalAnalysis.IsStationaryEikonalOn.mul_norm_gradient_eq_one`,
  `PaperLib.NumericalAnalysis.hasDerivAt_comp_unitGradNormal`,
  `PaperLib.NumericalAnalysis.gradient_ne_zero_of_crossingTime`,
  `PaperLib.NumericalAnalysis.norm_unitGradNormal_eq_one_of_crossingTime`,
  `PaperLib.NumericalAnalysis.mul_norm_gradient_eq_one_of_crossingTime`,
  `PaperLib.NumericalAnalysis.speed_pos_of_crossingTime`,
  `PaperLib.NumericalAnalysis.norm_gradient_eq_inv_of_crossingTime`,
  `PaperLib.NumericalAnalysis.norm_gradient_eq_inv_of_eventuallyEq_crossingTime`.
* **Radial crossing-time maps and two-source envelopes**:
  `PaperLib.NumericalAnalysis.radialCrossingTime`,
  `PaperLib.NumericalAnalysis.unitRadialCrossingTime`,
  `PaperLib.NumericalAnalysis.radialCrossingTime_one_eq_unitRadialCrossingTime`,
  `PaperLib.NumericalAnalysis.isocontour_radialCrossingTime_eq_sphere`,
  `PaperLib.NumericalAnalysis.isocontour_unitRadialCrossingTime_eq_sphere`,
  `PaperLib.NumericalAnalysis.isocontour_radialCrossingTime_eq_empty`,
  `PaperLib.NumericalAnalysis.differentiableAt_radialCrossingTime`,
  `PaperLib.NumericalAnalysis.gradient_radialCrossingTime`,
  `PaperLib.NumericalAnalysis.gradient_unitRadialCrossingTime`,
  `PaperLib.NumericalAnalysis.isStationaryEikonalOn_radialCrossingTime`,
  `PaperLib.NumericalAnalysis.isStationaryEikonalOn_unitRadialCrossingTime`,
  `PaperLib.NumericalAnalysis.not_differentiableAt_unitRadialCrossingTime_center`,
  `PaperLib.NumericalAnalysis.radialRay`,
  `PaperLib.NumericalAnalysis.hasDerivAt_radialRay_unitGradNormal`,
  `PaperLib.NumericalAnalysis.twoSourceCrossingTime`,
  `PaperLib.NumericalAnalysis.isStationaryEikonalOn_twoSourceCrossingTime`,
  `PaperLib.NumericalAnalysis.isStationaryEikonalOn_twoSource_unitRadialCrossingTime`,
  `PaperLib.NumericalAnalysis.not_differentiableAt_twoSource_unitRadialCrossingTime_fin2`.

## References

* J. A. Sethian, *Level Set Methods and Fast Marching Methods: Evolving Interfaces in
  Computational Geometry, Fluid Mechanics, Computer Vision, and Materials Science*, 2nd ed.,
  Cambridge University Press, 1999.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics, Vol. 19,
  American Mathematical Society, 2010, DOI `10.1090/gsm/019`.
* Yuhao Huang, *Improved Fast Iterative Algorithm for Eikonal Equation for GPU Computing*,
  arXiv:2106.15869 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped Gradient

namespace PaperLib.NumericalAnalysis

/-! ### Section 1: Normal and Tangential Velocity Decomposition -/

section NormalTangentialVelocity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normal component $\langle v, n \rangle n$ of a velocity vector $v \in E$ along $n \in E$. -/
def normalVel (n v : E) : E := inner ℝ v n • n

/-- Tangential component $v - \langle v, n \rangle n$ of $v \in E$ relative to $n \in E$. -/
def tangentialVel (n v : E) : E := v - normalVel n v

theorem normalVel_def (n v : E) : normalVel n v = inner ℝ v n • n := by rfl

theorem tangentialVel_def (n v : E) : tangentialVel n v = v - normalVel n v := by rfl

/-- Decomposition of any velocity vector into its normal and tangential parts. -/
@[simp, grind =]
theorem normalVel_add_tangentialVel (n v : E) : normalVel n v + tangentialVel n v = v := by
  rw [tangentialVel_def, add_sub_cancel]

/-- Commuted additive decomposition $v_{\mathrm{t}} + v_{\mathrm{n}} = v$. -/
@[simp, grind =]
theorem tangentialVel_add_normalVel (n v : E) : tangentialVel n v + normalVel n v = v := by
  rw [tangentialVel_def, sub_add_cancel]

@[simp] theorem normalVel_zero (n : E) : normalVel n 0 = 0 := by simp [normalVel_def]

@[simp] theorem zero_normalVel (v : E) : normalVel 0 v = 0 := by simp [normalVel_def]

@[simp] theorem tangentialVel_zero (n : E) : tangentialVel n 0 = 0 := by simp [tangentialVel_def]

@[simp] theorem zero_tangentialVel (v : E) : tangentialVel 0 v = v := by simp [tangentialVel_def]

/-- A unit vector equals its own normal component. -/
@[simp]
theorem normalVel_self_unit {n : E} (hn : ‖n‖ = 1) : normalVel n n = n := by
  rw [normalVel_def, real_inner_self_eq_norm_sq, hn, one_pow, one_smul]

/-- A unit vector has zero tangential component along itself. -/
@[simp]
theorem tangentialVel_self_unit {n : E} (hn : ‖n‖ = 1) : tangentialVel n n = 0 := by
  rw [tangentialVel_def, normalVel_self_unit hn, sub_self]

/-- Scalar homogeneity of `normalVel` in the velocity slot. -/
theorem normalVel_smul_right (c : ℝ) (n v : E) : normalVel n (c • v) = c • normalVel n v := by
  rw [normalVel_def, normalVel_def, real_inner_smul_left, mul_smul]

/-- Scalar homogeneity of `tangentialVel` in the velocity slot. -/
theorem tangentialVel_smul_right (c : ℝ) (n v : E) :
    tangentialVel n (c • v) = c • tangentialVel n v := by
  rw [tangentialVel_def, tangentialVel_def, normalVel_smul_right, smul_sub]

/-- Additivity of `normalVel` in the velocity slot. -/
theorem normalVel_add_right (n v w : E) :
    normalVel n (v + w) = normalVel n v + normalVel n w := by
  rw [normalVel_def, normalVel_def, normalVel_def, inner_add_left, add_smul]

/-- Additivity of `tangentialVel` in the velocity slot. -/
theorem tangentialVel_add_right (n v w : E) :
    tangentialVel n (v + w) = tangentialVel n v + tangentialVel n w := by
  rw [tangentialVel_def, tangentialVel_def, tangentialVel_def, normalVel_add_right]; abel

/-- Reversing the normal orientation leaves `normalVel` unchanged. -/
@[simp]
theorem normalVel_neg_left (n v : E) : normalVel (-n) v = normalVel n v := by
  rw [normalVel_def, normalVel_def, inner_neg_right, neg_smul_neg]

/-- Reversing the normal orientation leaves `tangentialVel` unchanged. -/
@[simp]
theorem tangentialVel_neg_left (n v : E) : tangentialVel (-n) v = tangentialVel n v := by
  rw [tangentialVel_def, tangentialVel_def, normalVel_neg_left]

/-- For a unit normal $n$, the norm of `normalVel n v` is $|\langle v, n \rangle|$. -/
theorem norm_normalVel_unit {n : E} (hn : ‖n‖ = 1) (v : E) :
    ‖normalVel n v‖ = |inner ℝ v n| := by
  rw [normalVel_def, norm_smul, Real.norm_eq_abs, hn, mul_one]

/-- For a unit normal $n$, the tangential velocity is orthogonal to $n$. -/
theorem inner_tangentialVel_unit {n : E} (hn : ‖n‖ = 1) (v : E) :
    inner ℝ (tangentialVel n v) n = 0 := by
  rw [tangentialVel_def, normalVel_def, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self]

/-- For a unit normal $n$, the normal and tangential components of $v$ are mutually orthogonal. -/
theorem inner_normalVel_tangentialVel_eq_zero {n : E} (hn : ‖n‖ = 1) (v : E) :
    inner ℝ (normalVel n v) (tangentialVel n v) = 0 := by
  rw [normalVel_def, real_inner_smul_left, real_inner_comm (tangentialVel n v) n,
    inner_tangentialVel_unit hn, mul_zero]

/-- Pythagorean norm identity $\|v\|^2 = \|v_{\mathrm{n}}\|^2 + \|v_{\mathrm{t}}\|^2$ for any unit
normal $n$. -/
theorem norm_sq_eq_norm_sq_normalVel_add_tangentialVel {n : E} (hn : ‖n‖ = 1) (v : E) :
    ‖v‖ ^ 2 = ‖normalVel n v‖ ^ 2 + ‖tangentialVel n v‖ ^ 2 := by
  calc
    ‖v‖ ^ 2 = ‖normalVel n v + tangentialVel n v‖ ^ 2 := by rw [normalVel_add_tangentialVel]
    _ = ‖normalVel n v‖ ^ 2 + 2 * inner ℝ (normalVel n v) (tangentialVel n v) +
          ‖tangentialVel n v‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖normalVel n v‖ ^ 2 + ‖tangentialVel n v‖ ^ 2 := by
        rw [inner_normalVel_tangentialVel_eq_zero hn, mul_zero, add_zero]

/-- Idempotence of `normalVel` along a unit normal $n$. -/
@[simp]
theorem normalVel_normalVel_unit {n : E} (hn : ‖n‖ = 1) (v : E) :
    normalVel n (normalVel n v) = normalVel n v := by
  nth_rw 2 [normalVel_def]
  rw [normalVel_smul_right, normalVel_self_unit hn, ← normalVel_def]

/-- Idempotence of `tangentialVel` along a unit normal $n$. -/
@[simp]
theorem tangentialVel_tangentialVel_unit {n : E} (hn : ‖n‖ = 1) (v : E) :
    tangentialVel n (tangentialVel n v) = tangentialVel n v := by
  rw [tangentialVel_def, normalVel_def, inner_tangentialVel_unit hn, zero_smul, sub_zero]

/-- For $n \neq 0$, the normal velocity vanishes if and only if $\langle v, n \rangle = 0$. -/
theorem normalVel_eq_zero_iff {n : E} (hn : n ≠ 0) (v : E) :
    normalVel n v = 0 ↔ inner ℝ v n = 0 := by
  rw [normalVel_def, smul_eq_zero, or_iff_left hn]

/-- The tangential velocity equals $v$ if and only if the normal velocity vanishes. -/
theorem tangentialVel_eq_self_iff_normalVel_eq_zero (n v : E) :
    tangentialVel n v = v ↔ normalVel n v = 0 := by
  rw [tangentialVel_def, sub_eq_self]

end NormalTangentialVelocity

/-! ### Section 2: Crossing-Time Interface Flow and Stationary Eikonal Equation -/

section StationaryEikonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Normalized gradient direction
$\widehat{\nabla \varphi}(x) = \|\nabla \varphi(x)\|^{-1} \nabla \varphi(x)$, defaulting to $0$
when $\nabla \varphi(x) = 0$. -/
def unitGradNormal (φ : E → ℝ) (x : E) : E := ‖gradient φ x‖⁻¹ • gradient φ x

theorem unitGradNormal_def (φ : E → ℝ) (x : E) :
    unitGradNormal φ x = ‖gradient φ x‖⁻¹ • gradient φ x := by rfl

/-- Wherever $\nabla \varphi(x) \neq 0$, `unitGradNormal φ x` has unit norm. -/
theorem norm_unitGradNormal {φ : E → ℝ} {x : E} (h : gradient φ x ≠ 0) :
    ‖unitGradNormal φ x‖ = 1 := by
  rw [unitGradNormal_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Wherever $\nabla \varphi(x) = 0$, `unitGradNormal φ x` vanishes. -/
theorem unitGradNormal_eq_zero_of_gradient_eq_zero {φ : E → ℝ} {x : E} (h : gradient φ x = 0) :
    unitGradNormal φ x = 0 := by
  rw [unitGradNormal_def, h, smul_zero]

@[simp, grind =]
theorem unitGradNormal_eq_zero_iff {φ : E → ℝ} {x : E} :
    unitGradNormal φ x = 0 ↔ gradient φ x = 0 := by
  rw [unitGradNormal_def, smul_eq_zero, inv_eq_zero, norm_eq_zero, or_self]

/-- Unconditional polar identity
$\nabla \varphi(x) = \|\nabla \varphi(x)\| \, \widehat{\nabla \varphi}(x)$. -/
@[simp]
theorem norm_smul_unitGradNormal (φ : E → ℝ) (x : E) :
    ‖gradient φ x‖ • unitGradNormal φ x = gradient φ x := by
  by_cases h : gradient φ x = 0
  · rw [h, norm_zero, zero_smul]
  · rw [unitGradNormal_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

/-- Tangential velocity relative to `unitGradNormal φ x` is orthogonal to $\nabla \varphi(x)$. -/
theorem inner_gradient_tangentialVel_unitGradNormal_eq_zero (φ : E → ℝ) (x v : E) :
    inner ℝ (gradient φ x) (tangentialVel (unitGradNormal φ x) v) = 0 := by
  by_cases h : gradient φ x = 0
  · rw [h, inner_zero_left]
  · rw [← norm_smul_unitGradNormal φ x, real_inner_smul_left, real_inner_comm,
      inner_tangentialVel_unit (norm_unitGradNormal h), mul_zero]

/-- Classical stationary eikonal equation $\|\nabla \varphi(x)\| = 1 / F(x)$ on $\Omega \subseteq E$
with an explicit `DifferentiableAt ℝ φ x` guard excluding non-differentiable junk gradients. -/
@[expose] def IsStationaryEikonalOn (F : E → ℝ) (φ : E → ℝ) (Ω : Set E) : Prop :=
  ∀ x ∈ Ω, DifferentiableAt ℝ φ x ∧ ‖gradient φ x‖ = 1 / F x

theorem isStationaryEikonalOn_def (F : E → ℝ) (φ : E → ℝ) (Ω : Set E) :
    IsStationaryEikonalOn F φ Ω =
      (∀ x ∈ Ω, DifferentiableAt ℝ φ x ∧ ‖gradient φ x‖ = 1 / F x) := by rfl

@[grind =]
theorem isStationaryEikonalOn_iff (F : E → ℝ) (φ : E → ℝ) (Ω : Set E) :
    IsStationaryEikonalOn F φ Ω ↔
      ∀ x ∈ Ω, DifferentiableAt ℝ φ x ∧ ‖gradient φ x‖ = 1 / F x := by rfl

/-- Pointwise differentiability extracted from `IsStationaryEikonalOn`. -/
theorem IsStationaryEikonalOn.differentiableAt {F φ : E → ℝ} {Ω : Set E}
    (h : IsStationaryEikonalOn F φ Ω) {x : E} (hx : x ∈ Ω) : DifferentiableAt ℝ φ x :=
  (h x hx).1

/-- Pointwise eikonal norm identity extracted from `IsStationaryEikonalOn`. -/
theorem IsStationaryEikonalOn.norm_gradient_eq {F φ : E → ℝ} {Ω : Set E}
    (h : IsStationaryEikonalOn F φ Ω) {x : E} (hx : x ∈ Ω) : ‖gradient φ x‖ = 1 / F x :=
  (h x hx).2

/-- Monotonicity of `IsStationaryEikonalOn` under domain restriction
$\Omega_1 \subseteq \Omega_2$. -/
theorem IsStationaryEikonalOn.mono {F φ : E → ℝ} {Ω₁ Ω₂ : Set E}
    (h : IsStationaryEikonalOn F φ Ω₂) (hsub : Ω₁ ⊆ Ω₂) : IsStationaryEikonalOn F φ Ω₁ :=
  fun x hx ↦ h x (hsub hx)

/-- Multiplicative form $F(x) \|\nabla \varphi(x)\| = 1$ when $x \in \Omega$ and $F(x) \neq 0$. -/
theorem IsStationaryEikonalOn.mul_norm_gradient_eq_one {F φ : E → ℝ} {Ω : Set E}
    (h : IsStationaryEikonalOn F φ Ω) {x : E} (hx : x ∈ Ω) (hF : F x ≠ 0) :
    F x * ‖gradient φ x‖ = 1 := by
  rw [(h x hx).2, mul_one_div_cancel hF]

/-- Any solution of `IsStationaryEikonalOn` has nonvanishing gradient wherever $F(x) \neq 0$. -/
theorem IsStationaryEikonalOn.gradient_ne_zero {F φ : E → ℝ} {Ω : Set E}
    (h : IsStationaryEikonalOn F φ Ω) {x : E} (hx : x ∈ Ω) (hF : F x ≠ 0) :
    gradient φ x ≠ 0 := by
  intro hg
  have hmul := h.mul_norm_gradient_eq_one hx hF
  rw [hg, norm_zero, mul_zero] at hmul
  exact zero_ne_one hmul

/-- Neighborhood-congruence invariance of `IsStationaryEikonalOn`. -/
theorem IsStationaryEikonalOn.congr_nhds {F φ ψ : E → ℝ} {Ω : Set E}
    (h : IsStationaryEikonalOn F φ Ω) (hcongr : ∀ x ∈ Ω, ψ =ᶠ[𝓝 x] φ) :
    IsStationaryEikonalOn F ψ Ω := fun x hx ↦ by
  have hev := hcongr x hx
  exact ⟨hev.differentiableAt_iff.mpr (h x hx).1, by rw [hev.gradient_eq, (h x hx).2]⟩

/-- Chain rule along $\dot{x}(t) = F(x(t), t) \, \widehat{\nabla \varphi}(x(t))$: when $\varphi$ is
differentiable at $x(t)$, $\varphi \circ x$ has derivative $F(x(t), t) \|\nabla \varphi(x(t))\|$. -/
theorem hasDerivAt_comp_unitGradNormal {φ : E → ℝ} {x : ℝ → E} {F : E → ℝ → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ (x t))
    (hx : HasDerivAt x (F (x t) t • unitGradNormal φ (x t)) t) :
    HasDerivAt (φ ∘ x) (F (x t) t * ‖gradient φ (x t)‖) t := by
  refine (hφ.hasFDerivAt.comp_hasDerivAt t hx).congr_deriv ?_
  rw [← inner_gradient_left, unitGradNormal_def, smul_smul, inner_smul_right,
    real_inner_self_eq_norm_sq]
  by_cases hg : gradient φ (x t) = 0
  · simp [hg]
  · have hnorm : ‖gradient φ (x t)‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    field_simp [hnorm]

/-- Multiplicative eikonal identity $F(x(t), t) \|\nabla \varphi(x(t))\| = 1$ along a normal-speed
crossing-time trajectory satisfying $\frac{d}{dt}(\varphi \circ x)(t) = 1$. -/
theorem mul_norm_gradient_eq_one_of_crossingTime {φ : E → ℝ} {x : ℝ → E} {F : E → ℝ → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ (x t))
    (hx : HasDerivAt x (F (x t) t • unitGradNormal φ (x t)) t)
    (hcross : HasDerivAt (φ ∘ x) 1 t) :
    F (x t) t * ‖gradient φ (x t)‖ = 1 :=
  (hasDerivAt_comp_unitGradNormal hφ hx).unique hcross

/-- Along a normal-speed crossing-time trajectory with $\frac{d}{dt}(\varphi \circ x)(t) = 1$,
the gradient $\nabla \varphi(x(t))$ cannot vanish. -/
theorem gradient_ne_zero_of_crossingTime {φ : E → ℝ} {x : ℝ → E} {F : E → ℝ → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ (x t))
    (hx : HasDerivAt x (F (x t) t • unitGradNormal φ (x t)) t)
    (hcross : HasDerivAt (φ ∘ x) 1 t) :
    gradient φ (x t) ≠ 0 := by
  intro hg
  have hmul := mul_norm_gradient_eq_one_of_crossingTime hφ hx hcross
  rw [hg, norm_zero, mul_zero] at hmul
  exact zero_ne_one hmul

/-- Along a normal-speed crossing-time trajectory with $\frac{d}{dt}(\varphi \circ x)(t) = 1$,
`unitGradNormal φ (x t)` has unit norm. -/
theorem norm_unitGradNormal_eq_one_of_crossingTime {φ : E → ℝ} {x : ℝ → E} {F : E → ℝ → ℝ}
    {t : ℝ} (hφ : DifferentiableAt ℝ φ (x t))
    (hx : HasDerivAt x (F (x t) t • unitGradNormal φ (x t)) t)
    (hcross : HasDerivAt (φ ∘ x) 1 t) :
    ‖unitGradNormal φ (x t)‖ = 1 :=
  norm_unitGradNormal (gradient_ne_zero_of_crossingTime hφ hx hcross)

/-- Along a normal-speed crossing-time trajectory with $\frac{d}{dt}(\varphi \circ x)(t) = 1$,
the front speed $F(x(t), t)$ is strictly positive. -/
theorem speed_pos_of_crossingTime {φ : E → ℝ} {x : ℝ → E} {F : E → ℝ → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ (x t))
    (hx : HasDerivAt x (F (x t) t • unitGradNormal φ (x t)) t)
    (hcross : HasDerivAt (φ ∘ x) 1 t) :
    0 < F (x t) t := by
  have hmul := mul_norm_gradient_eq_one_of_crossingTime hφ hx hcross
  have hnorm : 0 < ‖gradient φ (x t)‖ :=
    norm_pos_iff.mpr (gradient_ne_zero_of_crossingTime hφ hx hcross)
  exact pos_of_mul_pos_left (hmul.symm ▸ zero_lt_one) hnorm.le

/-- Reciprocal eikonal law $\|\nabla \varphi(x(t))\| = 1 / F(x(t), t)$ along a normal-speed
crossing-time trajectory satisfying $\frac{d}{dt}(\varphi \circ x)(t) = 1$. -/
theorem norm_gradient_eq_inv_of_crossingTime {φ : E → ℝ} {x : ℝ → E} {F : E → ℝ → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ (x t))
    (hx : HasDerivAt x (F (x t) t • unitGradNormal φ (x t)) t)
    (hcross : HasDerivAt (φ ∘ x) 1 t) :
    ‖gradient φ (x t)‖ = 1 / F (x t) t :=
  eq_one_div_of_mul_eq_one_right (mul_norm_gradient_eq_one_of_crossingTime hφ hx hcross)

/-- Crossing-time derivation from the local arrival-time identity $\varphi(x(s)) = s$ near $t$. -/
theorem norm_gradient_eq_inv_of_eventuallyEq_crossingTime {φ : E → ℝ} {x : ℝ → E}
    {F : E → ℝ → ℝ} {t : ℝ} (hφ : DifferentiableAt ℝ φ (x t))
    (hx : HasDerivAt x (F (x t) t • unitGradNormal φ (x t)) t)
    (hev : ∀ᶠ s in 𝓝 t, φ (x s) = s) :
    ‖gradient φ (x t)‖ = 1 / F (x t) t :=
  norm_gradient_eq_inv_of_crossingTime hφ hx ((hasDerivAt_id t).congr_of_eventuallyEq hev)

/-- Global stationary eikonal reduction via pointwise crossing-time rays on $\Omega$. -/
theorem isStationaryEikonalOn_of_crossingTime_rays {F φ : E → ℝ} {Ω : Set E}
    (hφ : ∀ y ∈ Ω, DifferentiableAt ℝ φ y)
    (hrays : ∀ y ∈ Ω, ∃ x : ℝ → E, x (φ y) = y ∧
      HasDerivAt x (F y • unitGradNormal φ y) (φ y) ∧ ∀ᶠ s in 𝓝 (φ y), φ (x s) = s) :
    IsStationaryEikonalOn F φ Ω := fun y hy ↦ by
  obtain ⟨x, hxy, hx, hev⟩ := hrays y hy
  have hx' : HasDerivAt x
      ((fun z _ ↦ F z) (x (φ y)) (φ y) • unitGradNormal φ (x (φ y))) (φ y) := by
    simpa only [hxy] using hx
  refine ⟨hφ y hy, ?_⟩
  simpa only [hxy] using norm_gradient_eq_inv_of_eventuallyEq_crossingTime
    (F := fun z _ ↦ F z) (hxy.symm ▸ hφ y hy) hx' hev

end StationaryEikonal

/-! ### Section 3: Radial Crossing-Time Solutions, Isocontours, and Multi-Source Envelopes -/

section RadialIsocontours

variable {E : Type*} [NormedAddCommGroup E]

/-- Constant-speed radial crossing-time map $\varphi(x) = (\|x - c\| - R) / F$. -/
def radialCrossingTime (c : E) (R F : ℝ) (x : E) : ℝ := (‖x - c‖ - R) / F

/-- Unit-speed radial crossing-time map $\varphi(x) = \|x - c\| - R$. -/
def unitRadialCrossingTime (c : E) (R : ℝ) (x : E) : ℝ := ‖x - c‖ - R

theorem radialCrossingTime_def (c : E) (R F : ℝ) :
    radialCrossingTime c R F = fun x ↦ (‖x - c‖ - R) / F := by rfl

theorem unitRadialCrossingTime_def (c : E) (R : ℝ) :
    unitRadialCrossingTime c R = fun x ↦ ‖x - c‖ - R := by rfl

@[simp, grind =]
theorem radialCrossingTime_apply (c : E) (R F : ℝ) (x : E) :
    radialCrossingTime c R F x = (‖x - c‖ - R) / F := by rfl

@[simp, grind =]
theorem unitRadialCrossingTime_apply (c : E) (R : ℝ) (x : E) :
    unitRadialCrossingTime c R x = ‖x - c‖ - R := by rfl

/-- At unit speed $F = 1$, `radialCrossingTime` coincides with `unitRadialCrossingTime`. -/
@[simp, grind =]
theorem radialCrossingTime_one_eq_unitRadialCrossingTime (c : E) (R : ℝ) :
    radialCrossingTime c R 1 = unitRadialCrossingTime c R := by
  ext x; simp [radialCrossingTime_apply, unitRadialCrossingTime_apply]

/-- Value of `radialCrossingTime` at the center $c$. -/
theorem radialCrossingTime_center (c : E) (R F : ℝ) : radialCrossingTime c R F c = -R / F := by
  simp [radialCrossingTime_apply]

/-- Value of `unitRadialCrossingTime` at the center $c$. -/
theorem unitRadialCrossingTime_center (c : E) (R : ℝ) : unitRadialCrossingTime c R c = -R := by
  simp [unitRadialCrossingTime_apply]

/-- `radialCrossingTime c R F` vanishes on the initial sphere $S(c, R)$. -/
theorem radialCrossingTime_eq_zero_of_mem_sphere {c x : E} {R : ℝ} (F : ℝ)
    (hx : x ∈ Metric.sphere c R) : radialCrossingTime c R F x = 0 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hx; simp [radialCrossingTime_apply, hx]

/-- `unitRadialCrossingTime c R` vanishes on the initial sphere $S(c, R)$. -/
theorem unitRadialCrossingTime_eq_zero_of_mem_sphere {c x : E} {R : ℝ}
    (hx : x ∈ Metric.sphere c R) : unitRadialCrossingTime c R x = 0 := by
  rw [Metric.mem_sphere, dist_eq_norm] at hx; simp [unitRadialCrossingTime_apply, hx]

/-- For $F > 0$, the $t$-isocontour of `radialCrossingTime c R F` is $S(c, R + F t)$. -/
theorem isocontour_radialCrossingTime_eq_sphere (c : E) (R : ℝ) {F : ℝ} (hF : 0 < F) (t : ℝ) :
    {x : E | radialCrossingTime c R F x = t} = Metric.sphere c (R + F * t) := by
  ext x
  rw [Set.mem_ofPred_eq, radialCrossingTime_apply, Metric.mem_sphere, dist_eq_norm,
    div_eq_iff hF.ne', sub_eq_iff_eq_add]
  ring_nf

/-- The $t$-isocontour of `unitRadialCrossingTime c R` is $S(c, t + R)$. -/
theorem isocontour_unitRadialCrossingTime_eq_sphere (c : E) (R t : ℝ) :
    {x : E | unitRadialCrossingTime c R x = t} = Metric.sphere c (t + R) := by
  ext x
  rw [Set.mem_ofPred_eq, unitRadialCrossingTime_apply, Metric.mem_sphere, dist_eq_norm,
    sub_eq_iff_eq_add]

/-- Empty-isocontour sharpness: when $F > 0$ and $R + F t < 0$, the $t$-isocontour is empty. -/
theorem isocontour_radialCrossingTime_eq_empty (c : E) {R F t : ℝ} (hF : 0 < F)
    (ht : R + F * t < 0) : {x : E | radialCrossingTime c R F x = t} = ∅ := by
  rw [isocontour_radialCrossingTime_eq_sphere c R hF t, Metric.sphere_eq_empty_of_neg ht]

/-- Empty-isocontour sharpness for unit speed when $t + R < 0$. -/
theorem isocontour_unitRadialCrossingTime_eq_empty (c : E) {R t : ℝ} (ht : t + R < 0) :
    {x : E | unitRadialCrossingTime c R x = t} = ∅ := by
  rw [isocontour_unitRadialCrossingTime_eq_sphere c R t, Metric.sphere_eq_empty_of_neg ht]

end RadialIsocontours

section RadialRayBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Outward radial characteristic ray $s \mapsto c + (R + F s) u$. -/
def radialRay (c u : E) (R F s : ℝ) : E := c + (R + F * s) • u

theorem radialRay_def (c u : E) (R F : ℝ) : radialRay c u R F = fun s ↦ c + (R + F * s) • u := by
  rfl

@[simp, grind =]
theorem radialRay_apply (c u : E) (R F s : ℝ) : radialRay c u R F s = c + (R + F * s) • u := by
  rfl

/-- Along $\|u\| = 1$ with $F > 0$ and $0 \le R + F s$, `radialCrossingTime` along `radialRay`
equals $s$. -/
theorem radialCrossingTime_radialRay (c : E) {u : E} (hu : ‖u‖ = 1) {R F s : ℝ} (hF : 0 < F)
    (hs : 0 ≤ R + F * s) : radialCrossingTime c R F (radialRay c u R F s) = s := by
  rw [radialCrossingTime_apply, radialRay_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hs, hu, mul_one]
  field_simp [hF.ne']; ring

end RadialRayBasic

section RadialNonemptyAndSingularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

/-- On a nontrivial real normed space with $F > 0$, the $t$-isocontour of `radialCrossingTime c R F`
is nonempty if and only if $0 \le R + F t$. -/
theorem isocontour_radialCrossingTime_nonempty_iff (c : E) {R F t : ℝ} (hF : 0 < F) :
    {x : E | radialCrossingTime c R F x = t}.Nonempty ↔ 0 ≤ R + F * t := by
  rw [isocontour_radialCrossingTime_eq_sphere c R hF t]
  refine ⟨fun ⟨x, hx⟩ ↦ (Metric.mem_sphere.mp hx) ▸ dist_nonneg, fun hr ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨c + ((R + F * t) / ‖v‖) • v, ?_⟩
  rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hr hvn.le), div_mul_cancel₀ _ hvn.ne']

/-- Negative sharpness at the center: on any nontrivial real normed space,
`unitRadialCrossingTime c R` is not Fréchet differentiable at $c$. -/
theorem not_differentiableAt_unitRadialCrossingTime_center (c : E) (R : ℝ) :
    ¬ DifferentiableAt ℝ (unitRadialCrossingTime c R) c := by
  intro hd
  have hadd : DifferentiableAt ℝ (fun y : E ↦ y + c) (0 : E) := differentiableAt_id.add_const c
  have hd0 : DifferentiableAt ℝ (unitRadialCrossingTime c R) ((0 : E) + c) := by
    simpa only [zero_add] using hd
  have hshift : DifferentiableAt ℝ (fun y : E ↦ unitRadialCrossingTime c R (y + c) + R) 0 := by
    simpa [Function.comp_def] using (DifferentiableAt.comp (0 : E) hd0 hadd).add_const R
  have heq : (fun y : E ↦ unitRadialCrossingTime c R (y + c) + R) = (‖·‖) := by
    ext y; simp [unitRadialCrossingTime_apply]
  exact not_differentiableAt_norm_zero E (heq ▸ hshift)

/-- Negative sharpness at the center for nonzero speed $F \neq 0$. -/
theorem not_differentiableAt_radialCrossingTime_center (c : E) (R : ℝ) {F : ℝ} (hF : F ≠ 0) :
    ¬ DifferentiableAt ℝ (radialCrossingTime c R F) c := by
  intro hd
  have hmul : DifferentiableAt ℝ (fun x : E ↦ F * radialCrossingTime c R F x) c := hd.const_mul F
  have heq : (fun x : E ↦ F * radialCrossingTime c R F x) = unitRadialCrossingTime c R := by
    ext x; rw [radialCrossingTime_apply, unitRadialCrossingTime_apply, mul_div_cancel₀ _ hF]
  exact not_differentiableAt_unitRadialCrossingTime_center c R (heq ▸ hmul)

end RadialNonemptyAndSingularity

section RadialDifferentiability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `unitRadialCrossingTime c R` is Fréchet differentiable at every point $x \neq c$. -/
theorem differentiableAt_unitRadialCrossingTime {c x : E} (R : ℝ) (hx : x ≠ c) :
    DifferentiableAt ℝ (unitRadialCrossingTime c R) x := by
  rw [unitRadialCrossingTime_def]
  exact ((differentiableAt_id.sub (differentiableAt_const c)).norm ℝ (sub_ne_zero.mpr hx)).sub
    (differentiableAt_const R)

/-- `radialCrossingTime c R F` is Fréchet differentiable at every point $x \neq c$. -/
theorem differentiableAt_radialCrossingTime {c x : E} (R F : ℝ) (hx : x ≠ c) :
    DifferentiableAt ℝ (radialCrossingTime c R F) x := by
  have h := (differentiableAt_unitRadialCrossingTime R hx).const_smul F⁻¹
  have heq : F⁻¹ • unitRadialCrossingTime c R = radialCrossingTime c R F := by
    ext y
    rw [Pi.smul_apply, unitRadialCrossingTime_apply, radialCrossingTime_apply, smul_eq_mul,
      inv_mul_eq_div]
  rwa [heq] at h

end RadialDifferentiability

section RadialGradientAndEikonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- At every $x \neq c$, `unitRadialCrossingTime c R` has gradient $\|x - c\|^{-1} (x - c)$. -/
theorem hasGradientAt_unitRadialCrossingTime {c x : E} (R : ℝ) (hx : x ≠ c) :
    HasGradientAt (unitRadialCrossingTime c R) (‖x - c‖⁻¹ • (x - c)) x := by
  have hpos : 0 < ‖x - c‖ := norm_sub_pos_iff.mpr hx
  have hprof : HasDerivAt (fun u : ℝ ↦ √u - R) (1 / (2 * √(‖x - c‖ ^ 2))) (‖x - c‖ ^ 2) :=
    (Real.hasDerivAt_sqrt (pow_ne_zero 2 hpos.ne')).sub_const R
  rw [Real.sqrt_sq hpos.le] at hprof
  have hgrad := HasDerivAt.comp_hasGradientAt
    (f := fun u : ℝ ↦ √u - R) (g := fun y : E ↦ ‖y - c‖ ^ 2)
    hprof (TauCeti.hasGradientAt_norm_sq_sub c x)
  have hfun : (fun u : ℝ ↦ √u - R) ∘ (fun y : E ↦ ‖y - c‖ ^ 2) = unitRadialCrossingTime c R := by
    ext y; simp [unitRadialCrossingTime_apply, Real.sqrt_sq (norm_nonneg (y - c))]
  have hvec : (1 / (2 * ‖x - c‖)) • ((2 : ℝ) • (x - c)) = ‖x - c‖⁻¹ • (x - c) := by
    rw [smul_smul]; congr 1; field_simp [hpos.ne']
  rwa [hfun, hvec] at hgrad

/-- Explicit gradient formula $\nabla(\| \cdot - c\| - R)(x) = \|x - c\|^{-1} (x - c)$
for $x \neq c$. -/
theorem gradient_unitRadialCrossingTime {c x : E} (R : ℝ) (hx : x ≠ c) :
    gradient (unitRadialCrossingTime c R) x = ‖x - c‖⁻¹ • (x - c) :=
  (hasGradientAt_unitRadialCrossingTime R hx).gradient

/-- At every $x \neq c$, `radialCrossingTime c R F` has gradient $(F \|x - c\|)^{-1} (x - c)$. -/
theorem hasGradientAt_radialCrossingTime {c x : E} (R F : ℝ) (hx : x ≠ c) :
    HasGradientAt (radialCrossingTime c R F) ((F * ‖x - c‖)⁻¹ • (x - c)) x := by
  have hprof : HasDerivAt (fun u : ℝ ↦ u / F) (1 / F) (unitRadialCrossingTime c R x) := by
    simpa using (hasDerivAt_id (unitRadialCrossingTime c R x)).div_const F
  have hgrad := HasDerivAt.comp_hasGradientAt
    (f := fun u : ℝ ↦ u / F) (g := unitRadialCrossingTime c R)
    hprof (hasGradientAt_unitRadialCrossingTime R hx)
  have hfun : (fun u : ℝ ↦ u / F) ∘ unitRadialCrossingTime c R = radialCrossingTime c R F := rfl
  have hvec : (1 / F) • (‖x - c‖⁻¹ • (x - c)) = (F * ‖x - c‖)⁻¹ • (x - c) := by
    rw [smul_smul, one_div, ← mul_inv]
  rwa [hfun, hvec] at hgrad

/-- Explicit gradient formula $\nabla \varphi(x) = (F \|x - c\|)^{-1} (x - c)$ for
`radialCrossingTime c R F` at $x \neq c$. -/
theorem gradient_radialCrossingTime {c x : E} (R F : ℝ) (hx : x ≠ c) :
    gradient (radialCrossingTime c R F) x = (F * ‖x - c‖)⁻¹ • (x - c) :=
  (hasGradientAt_radialCrossingTime R F hx).gradient

/-- For $F > 0$ and $x \neq c$, `unitGradNormal (radialCrossingTime c R F) x` is the outward radial
unit vector $\|x - c\|^{-1} (x - c)$. -/
theorem unitGradNormal_radialCrossingTime {c x : E} (R : ℝ) {F : ℝ} (hF : 0 < F) (hx : x ≠ c) :
    unitGradNormal (radialCrossingTime c R F) x = ‖x - c‖⁻¹ • (x - c) := by
  have hpos : 0 < ‖x - c‖ := norm_sub_pos_iff.mpr hx
  rw [unitGradNormal_def, gradient_radialCrossingTime R F hx, norm_smul, norm_inv,
    Real.norm_eq_abs, abs_of_pos (mul_pos hF hpos), smul_smul]
  congr 1; field_simp [hF.ne', hpos.ne']

/-- For $F > 0$, `radialCrossingTime c R F` solves `IsStationaryEikonalOn (fun _ ↦ F)` on
$\{c\}^c$. -/
theorem isStationaryEikonalOn_radialCrossingTime (c : E) (R : ℝ) {F : ℝ} (hF : 0 < F) :
    IsStationaryEikonalOn (fun _ ↦ F) (radialCrossingTime c R F) {c}ᶜ := fun x hx ↦ by
  have hne : x ≠ c := mem_compl_singleton_iff.mp hx
  have hpos : 0 < ‖x - c‖ := norm_sub_pos_iff.mpr hne
  refine ⟨differentiableAt_radialCrossingTime R F hne, ?_⟩
  rw [gradient_radialCrossingTime R F hne, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos (mul_pos hF hpos)]
  field_simp [hF.ne', hpos.ne']

/-- `unitRadialCrossingTime c R` solves `IsStationaryEikonalOn (fun _ ↦ 1)` on $\{c\}^c$. -/
theorem isStationaryEikonalOn_unitRadialCrossingTime (c : E) (R : ℝ) :
    IsStationaryEikonalOn (fun _ ↦ 1) (unitRadialCrossingTime c R) {c}ᶜ := by
  rw [← radialCrossingTime_one_eq_unitRadialCrossingTime]
  exact isStationaryEikonalOn_radialCrossingTime c R zero_lt_one

/-- Joint non-vacuity witness for the crossing-time ODE: along $\|u\| = 1$ with $F > 0$ and
$0 < R + F t$, `radialRay c u R F` satisfies $\dot{x}(t) = F \, \widehat{\nabla \varphi}(x(t))$
and $\varphi(x(s)) = s$ near $t$ for $\varphi = \text{`radialCrossingTime` } c \, R \, F$. -/
theorem hasDerivAt_radialRay_unitGradNormal (c : E) {u : E} (hu : ‖u‖ = 1) {R F t : ℝ}
    (hF : 0 < F) (ht : 0 < R + F * t) :
    HasDerivAt (radialRay c u R F)
      (F • unitGradNormal (radialCrossingTime c R F) (radialRay c u R F t)) t ∧
    (∀ᶠ s in 𝓝 t, radialCrossingTime c R F (radialRay c u R F s) = s) := by
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hu; exact zero_ne_one hu
  have hne : radialRay c u R F t ≠ c := fun h ↦ by
    have hsmul : (R + F * t) • u = 0 := by
      simpa only [radialRay_apply, add_sub_cancel_left, sub_self] using congrArg (fun z ↦ z - c) h
    exact (smul_eq_zero.mp hsmul).elim ht.ne' hu0
  have hnorm : unitGradNormal (radialCrossingTime c R F) (radialRay c u R F t) = u := by
    rw [unitGradNormal_radialCrossingTime R hF hne, radialRay_apply, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht, hu, mul_one, smul_smul,
      inv_mul_cancel₀ ht.ne', one_smul]
  refine ⟨?_, ?_⟩
  · rw [hnorm]
    have hlin : HasDerivAt (fun s : ℝ ↦ R + F * s) F t := by
      simpa using ((hasDerivAt_id t).const_mul F).const_add R
    simpa [radialRay_def] using (hlin.smul_const u).const_add c
  · have hopen : IsOpen {s : ℝ | 0 < R + F * s} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [hopen.mem_nhds ht] with s hs
    exact radialCrossingTime_radialRay c hu hF (le_of_lt hs)

end RadialGradientAndEikonal

/-! ### Two-Source Minimum Envelopes and Euclidean Witnesses -/

section TwoSourceBasic

variable {X : Type*}

/-- Two-source first-arrival crossing-time envelope
$\varphi(x) = \min(\varphi_1(x), \varphi_2(x))$. -/
def twoSourceCrossingTime (φ₁ φ₂ : X → ℝ) (x : X) : ℝ := min (φ₁ x) (φ₂ x)

theorem twoSourceCrossingTime_def (φ₁ φ₂ : X → ℝ) :
    twoSourceCrossingTime φ₁ φ₂ = fun x ↦ min (φ₁ x) (φ₂ x) := by rfl

@[simp, grind =]
theorem twoSourceCrossingTime_apply (φ₁ φ₂ : X → ℝ) (x : X) :
    twoSourceCrossingTime φ₁ φ₂ x = min (φ₁ x) (φ₂ x) := by rfl

theorem twoSourceCrossingTime_comm (φ₁ φ₂ : X → ℝ) :
    twoSourceCrossingTime φ₁ φ₂ = twoSourceCrossingTime φ₂ φ₁ := by
  ext x; exact min_comm (φ₁ x) (φ₂ x)

@[simp]
theorem twoSourceCrossingTime_self (φ : X → ℝ) : twoSourceCrossingTime φ φ = φ := by
  ext x; exact min_self (φ x)

end TwoSourceBasic

section TwoSourceTopology

variable {X : Type*} [TopologicalSpace X]

/-- If $\varphi_1, \varphi_2$ are continuous at $x$ and $\varphi_1(x) < \varphi_2(x)$, then
`twoSourceCrossingTime φ₁ φ₂` agrees with $\varphi_1$ on a neighborhood of $x$. -/
theorem twoSourceCrossingTime_eventuallyEq_left {φ₁ φ₂ : X → ℝ} {x : X}
    (h₁ : ContinuousAt φ₁ x) (h₂ : ContinuousAt φ₂ x) (hlt : φ₁ x < φ₂ x) :
    twoSourceCrossingTime φ₁ φ₂ =ᶠ[𝓝 x] φ₁ := by
  filter_upwards [(h₂.sub h₁).tendsto (Ioi_mem_nhds (sub_pos.mpr hlt))] with y hy
  exact min_eq_left (sub_pos.mp hy).le

/-- If $\varphi_1, \varphi_2$ are continuous at $x$ and $\varphi_2(x) < \varphi_1(x)$, then
`twoSourceCrossingTime φ₁ φ₂` agrees with $\varphi_2$ on a neighborhood of $x$. -/
theorem twoSourceCrossingTime_eventuallyEq_right {φ₁ φ₂ : X → ℝ} {x : X}
    (h₁ : ContinuousAt φ₁ x) (h₂ : ContinuousAt φ₂ x) (hlt : φ₂ x < φ₁ x) :
    twoSourceCrossingTime φ₁ φ₂ =ᶠ[𝓝 x] φ₂ := by
  rw [twoSourceCrossingTime_comm]
  exact twoSourceCrossingTime_eventuallyEq_left h₂ h₁ hlt

end TwoSourceTopology

section TwoSourceEikonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Off the equidistant shock locus $\{x \mid \varphi_1(x) = \varphi_2(x)\}$, the minimum envelope
`twoSourceCrossingTime φ₁ φ₂` of two classical eikonal solutions solves the same stationary eikonal
equation. -/
theorem isStationaryEikonalOn_twoSourceCrossingTime {F φ₁ φ₂ : E → ℝ} {Ω₁ Ω₂ : Set E}
    (h₁ : IsStationaryEikonalOn F φ₁ Ω₁) (h₂ : IsStationaryEikonalOn F φ₂ Ω₂) :
    IsStationaryEikonalOn F (twoSourceCrossingTime φ₁ φ₂)
      {x ∈ Ω₁ ∩ Ω₂ | φ₁ x ≠ φ₂ x} := by
  rintro x ⟨⟨hx₁, hx₂⟩, hne⟩
  rcases hne.lt_or_gt with hlt | hgt
  · have hev := twoSourceCrossingTime_eventuallyEq_left
      (h₁ x hx₁).1.continuousAt (h₂ x hx₂).1.continuousAt hlt
    exact ⟨hev.differentiableAt_iff.mpr (h₁ x hx₁).1, by rw [hev.gradient_eq, (h₁ x hx₁).2]⟩
  · have hev := twoSourceCrossingTime_eventuallyEq_right
      (h₁ x hx₁).1.continuousAt (h₂ x hx₂).1.continuousAt hgt
    exact ⟨hev.differentiableAt_iff.mpr (h₂ x hx₂).1, by rw [hev.gradient_eq, (h₂ x hx₂).2]⟩

/-- Two-sphere unit-speed crossing-time envelope solving $\|\nabla \varphi\| = 1$ away from both
centers and their equidistant locus. -/
theorem isStationaryEikonalOn_twoSource_unitRadialCrossingTime (c₁ c₂ : E) (R₁ R₂ : ℝ) :
    IsStationaryEikonalOn (fun _ ↦ 1)
      (twoSourceCrossingTime (unitRadialCrossingTime c₁ R₁) (unitRadialCrossingTime c₂ R₂))
      {x ∈ ({c₁}ᶜ ∩ {c₂}ᶜ : Set E) |
        unitRadialCrossingTime c₁ R₁ x ≠ unitRadialCrossingTime c₂ R₂ x} :=
  isStationaryEikonalOn_twoSourceCrossingTime
    (isStationaryEikonalOn_unitRadialCrossingTime c₁ R₁)
    (isStationaryEikonalOn_unitRadialCrossingTime c₂ R₂)

/-- Two-sphere constant-speed crossing-time envelope for $F > 0$. -/
theorem isStationaryEikonalOn_twoSource_radialCrossingTime (c₁ c₂ : E) (R₁ R₂ : ℝ) {F : ℝ}
    (hF : 0 < F) :
    IsStationaryEikonalOn (fun _ ↦ F)
      (twoSourceCrossingTime (radialCrossingTime c₁ R₁ F) (radialCrossingTime c₂ R₂ F))
      {x ∈ ({c₁}ᶜ ∩ {c₂}ᶜ : Set E) |
        radialCrossingTime c₁ R₁ F x ≠ radialCrossingTime c₂ R₂ F x} :=
  isStationaryEikonalOn_twoSourceCrossingTime
    (isStationaryEikonalOn_radialCrossingTime c₁ R₁ hF)
    (isStationaryEikonalOn_radialCrossingTime c₂ R₂ hF)

end TwoSourceEikonal

section EuclideanSpecializations

/-- Specialization of `isStationaryEikonalOn_radialCrossingTime` to `EuclideanSpace ℝ (Fin d)`. -/
theorem isStationaryEikonalOn_radialCrossingTime_euclidean (d : ℕ)
    (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) {F : ℝ} (hF : 0 < F) :
    IsStationaryEikonalOn (fun _ ↦ F) (radialCrossingTime c R F) {c}ᶜ :=
  isStationaryEikonalOn_radialCrossingTime c R hF

/-- On `EuclideanSpace ℝ (Fin d)` with $d \neq 0$, `unitRadialCrossingTime c R` is not
differentiable at $c$. -/
theorem not_differentiableAt_unitRadialCrossingTime_center_euclidean (d : ℕ) [NeZero d]
    (c : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    ¬ DifferentiableAt ℝ (unitRadialCrossingTime c R) c := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, NeZero.pos d⟩) h
      simp at h0⟩⟩
  exact not_differentiableAt_unitRadialCrossingTime_center c R

/- Positive planar witness on `EuclideanSpace ℝ (Fin 2)`: for point sources at $(-1, 0)$ and
$(1, 0)$, the point $(2, 0)$ lies in the regular two-source eikonal domain, where the two-source
crossing-time map evaluates to $1$, is Fréchet differentiable, and has unit gradient norm. -/
example :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let φ := twoSourceCrossingTime
      (unitRadialCrossingTime (-e₀) 0) (unitRadialCrossingTime e₀ 0)
    (2 : ℝ) • e₀ ∈ {x ∈ ({-e₀}ᶜ ∩ {e₀}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) |
        unitRadialCrossingTime (-e₀) 0 x ≠ unitRadialCrossingTime e₀ 0 x} ∧
      φ ((2 : ℝ) • e₀) = 1 ∧
      DifferentiableAt ℝ φ ((2 : ℝ) • e₀) ∧
      ‖gradient φ ((2 : ℝ) • e₀)‖ = 1 := by
  intro e₀ φ
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have h1 : ‖(2 : ℝ) • e₀ - -e₀‖ = 3 := by
    have hsub : (2 : ℝ) • e₀ - -e₀ = (3 : ℝ) • e₀ := by module
    rw [hsub, norm_smul, Real.norm_eq_abs, he₀]; norm_num
  have h2 : ‖(2 : ℝ) • e₀ - e₀‖ = 1 := by
    have hsub : (2 : ℝ) • e₀ - e₀ = (1 : ℝ) • e₀ := by module
    rw [hsub, norm_smul, Real.norm_eq_abs, he₀]; norm_num
  have hmem : (2 : ℝ) • e₀ ∈ {x ∈ ({-e₀}ᶜ ∩ {e₀}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) |
      unitRadialCrossingTime (-e₀) 0 x ≠ unitRadialCrossingTime e₀ 0 x} := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [mem_compl_singleton_iff]
      intro hEq; rw [hEq, sub_self, norm_zero] at h1; norm_num at h1
    · rw [mem_compl_singleton_iff]
      intro hEq; rw [hEq, sub_self, norm_zero] at h2; norm_num at h2
    · rw [unitRadialCrossingTime_apply, unitRadialCrossingTime_apply, h1, h2]; norm_num
  have heik := isStationaryEikonalOn_twoSource_unitRadialCrossingTime (-e₀) e₀ 0 0
    ((2 : ℝ) • e₀) hmem
  refine ⟨hmem, ?_, heik.1, ?_⟩
  · dsimp only [φ]
    rw [twoSourceCrossingTime_apply, unitRadialCrossingTime_apply, unitRadialCrossingTime_apply,
      h1, h2]
    norm_num
  · simpa using heik.2

/-- Negative shock-seam sharpness witness on `EuclideanSpace ℝ (Fin 2)`: for point sources at
$(-1, 0)$ and $(1, 0)$, both individual radial crossing-time maps are differentiable at $(0, 0)$,
yet their minimum envelope `twoSourceCrossingTime` has a gradient jump across the equidistant axis
and is not Fréchet differentiable at $(0, 0)$. -/
theorem not_differentiableAt_twoSource_unitRadialCrossingTime_fin2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ ({-e₀}ᶜ ∩ {e₀}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ¬ DifferentiableAt ℝ
      (twoSourceCrossingTime (unitRadialCrossingTime (-e₀) 0) (unitRadialCrossingTime e₀ 0)) 0 := by
  intro e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at he₀; exact zero_ne_one he₀
  refine ⟨⟨mem_compl_singleton_iff.mpr (neg_ne_zero.mpr he₀_ne).symm,
    mem_compl_singleton_iff.mpr he₀_ne.symm⟩, fun hd ↦ ?_⟩
  let φ := twoSourceCrossingTime (unitRadialCrossingTime (-e₀) 0) (unitRadialCrossingTime e₀ 0)
  have hlin : DifferentiableAt ℝ (fun t : ℝ ↦ t • e₀) (0 : ℝ) :=
    (differentiableAt_id (x := (0 : ℝ))).smul_const e₀
  have hd0 : DifferentiableAt ℝ φ ((0 : ℝ) • e₀) := by simpa only [zero_smul] using hd
  have hslice : DifferentiableAt ℝ (fun t : ℝ ↦ φ (t • e₀)) (0 : ℝ) := by
    simpa [Function.comp_def] using DifferentiableAt.comp (0 : ℝ) hd0 hlin
  have hev : (fun t : ℝ ↦ φ (t • e₀)) =ᶠ[𝓝 0] fun t : ℝ ↦ 1 - |t| := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
      with t ht
    have hsub1 : t • e₀ - -e₀ = (t + 1) • e₀ := by module
    have hsub2 : t • e₀ - e₀ = (t - 1) • e₀ := by module
    have hn1 : ‖t • e₀ - -e₀‖ = t + 1 := by
      rw [hsub1, norm_smul, Real.norm_eq_abs, he₀, mul_one, abs_of_pos (by linarith [ht.1])]
    have hn2 : ‖t • e₀ - e₀‖ = 1 - t := by
      rw [hsub2, norm_smul, Real.norm_eq_abs, he₀, mul_one, abs_sub_comm,
        abs_of_pos (by linarith [ht.2])]
    change min (‖t • e₀ - -e₀‖ - 0) (‖t • e₀ - e₀‖ - 0) = 1 - |t|
    rw [sub_zero, sub_zero, hn1, hn2]
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, min_eq_right (by linarith)]
    · rw [abs_of_neg ht0, sub_neg_eq_add, add_comm, min_eq_left (by linarith)]
  have habs_sub : DifferentiableAt ℝ (fun t : ℝ ↦ 1 - |t|) 0 :=
    hev.symm.differentiableAt_iff.mpr hslice
  have habs : DifferentiableAt ℝ (|·|) (0 : ℝ) := by
    simpa [sub_sub_cancel_left] using (habs_sub.sub_const 1).neg
  exact not_differentiableAt_abs_zero habs

end EuclideanSpecializations

end PaperLib.NumericalAnalysis
end
end
