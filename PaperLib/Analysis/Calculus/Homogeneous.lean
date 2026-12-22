/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Integral.BathtubPrinciple
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Positively Homogeneous Calculus, Tangential Gradients, and Spherical Green Orthogonality

This module develops differential and integral calculus for positively homogeneous functions on real
normed and inner product spaces, tangential gradients on the unit sphere, Green's orthogonality on
spheres for 2-homogeneous weak-Laplacian solutions, cone null-set slicing, and quantitative
`C^{1,1}`-to-`C^1` uniform gradient convergence.

## Main declarations

* **Algebraic closure of positive homogeneity**:
  `MeasureTheory.IsPositivelyHomogeneous.neg`, `MeasureTheory.IsPositivelyHomogeneous.sub`,
  `MeasureTheory.IsPositivelyHomogeneous.mul`, `MeasureTheory.IsPositivelyHomogeneous.div`,
  `MeasureTheory.IsPositivelyHomogeneous.const_smul`,
  `MeasureTheory.IsPositivelyHomogeneous.rpow`.
* **Euler's homogeneous function theorem and derivative scaling**:
  `MeasureTheory.IsPositivelyHomogeneous.hasDerivAt_smul_self`,
  `MeasureTheory.IsPositivelyHomogeneous.hasFDerivAt_apply_self`,
  `MeasureTheory.IsPositivelyHomogeneous.fderiv_apply_self`,
  `MeasureTheory.IsPositivelyHomogeneous.inner_gradient_self`,
  `MeasureTheory.IsPositivelyHomogeneous.hasFDerivAt_smul`,
  `MeasureTheory.IsPositivelyHomogeneous.differentiableAt_smul`,
  `MeasureTheory.IsPositivelyHomogeneous.differentiableAt_smul_iff`,
  `MeasureTheory.IsPositivelyHomogeneous.fderiv_smul`,
  `MeasureTheory.IsPositivelyHomogeneous.gradient_smul`,
  `MeasureTheory.IsPositivelyHomogeneous.laplacian_smul`.
* **Tangential gradient on the unit sphere**:
  `InnerProductSpace.tangentialGrad`, `InnerProductSpace.tangentialGrad_def`,
  `InnerProductSpace.tangentialGrad_apply`,
  `InnerProductSpace.inner_tangentialGrad_self_eq_zero`,
  `InnerProductSpace.norm_gradient_sq_eq_inner_sq_add_norm_tangentialGrad_sq`,
  `MeasureTheory.IsPositivelyHomogeneous.norm_gradient_sq_eq_sq_mul_sq_add_norm_tangentialGrad_sq`
    and `norm_gradient_sq_eq_four_mul_sq_add_norm_tangentialGrad_sq`,
  `InnerProductSpace.tangentialGrad_const`, `InnerProductSpace.tangentialGrad_zero`,
  `InnerProductSpace.tangentialGrad_neg`, `InnerProductSpace.tangentialGrad_smul`,
  `InnerProductSpace.tangentialGrad_add`, `InnerProductSpace.tangentialGrad_sub`,
  `InnerProductSpace.tangentialGrad_norm_sq`.
* **Spherical Green orthogonality for 2-homogeneous weak-Laplacian functions**:
  `MeasureTheory.integral_toSphere_mul_eq_zero_of_weakLaplacian`.
* **Cone null-set slicing**:
  `MeasureTheory.Measure.toSphere_eq_zero_of_cone_measure_zero`,
  `MeasureTheory.Measure.toSphere_eq_zero_iff_cone_measure_zero`.
* **Quantitative `C^{1,1}`-to-`C^1` uniform gradient convergence**:
  `norm_gradient_sub_le_of_lipschitz_gradient`,
  `tendstoUniformlyOn_gradient_of_lipschitz_gradient`.
* **Non-vacuity and sharpness witnesses**:
  `InnerProductSpace.tangentialGrad_norm_sq_unit_witness`,
  `InnerProductSpace.harmonicQuadForm`,
  `InnerProductSpace.isPositivelyHomogeneous_harmonicQuadForm`,
  `InnerProductSpace.contDiff_harmonicQuadForm`,
  `InnerProductSpace.laplacian_harmonicQuadForm`, `exists_not_euler_fderiv_apply_self`,
  `MeasureTheory.exists_weakLaplacian_toSphere_orthogonality_witness`.

## References

* Ovidiu Savin, Hui Yu, *Concentration of cones in the Alt-Phillips problem*, arXiv:2503.03626
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Topology

/-! ### 1. Euler's Homogeneous Function Theorem and Derivative Scaling -/

namespace MeasureTheory.IsPositivelyHomogeneous

section AlgebraicClosure

variable {E : Type*} [SMul ℝ E]

/-- Negation preserves positive homogeneity of degree $\alpha$. -/
theorem neg {α : ℝ} {f : E → ℝ} (hf : IsPositivelyHomogeneous α f) :
    IsPositivelyHomogeneous α (-f) := fun _ ht x ↦ by
  simp only [Pi.neg_apply, hf ht x, mul_neg]

/-- Subtraction preserves positive homogeneity of degree $\alpha$. -/
theorem sub {α : ℝ} {f g : E → ℝ} (hf : IsPositivelyHomogeneous α f)
    (hg : IsPositivelyHomogeneous α g) :
    IsPositivelyHomogeneous α (fun x ↦ f x - g x) := fun _ ht x ↦ by
  simp only [hf ht x, hg ht x, mul_sub]

/-- Pointwise multiplication adds degrees of positive homogeneity. -/
theorem mul {α β : ℝ} {f g : E → ℝ} (hf : IsPositivelyHomogeneous α f)
    (hg : IsPositivelyHomogeneous β g) :
    IsPositivelyHomogeneous (α + β) (fun x ↦ f x * g x) := fun t ht x ↦ by
  simp only [hf ht x, hg ht x, Real.rpow_add ht]
  ring

/-- Pointwise division subtracts degrees of positive homogeneity. -/
theorem div {α β : ℝ} {f g : E → ℝ} (hf : IsPositivelyHomogeneous α f)
    (hg : IsPositivelyHomogeneous β g) :
    IsPositivelyHomogeneous (α - β) (fun x ↦ f x / g x) := fun t ht x ↦ by
  dsimp only
  rw [hf ht x, hg ht x, Real.rpow_sub ht]
  have htβ : t ^ β ≠ 0 := (Real.rpow_pos_of_pos ht β).ne'
  by_cases hgx : g x = 0
  · simp [hgx]
  · field_simp [htβ, hgx]

/-- Scalar multiplication on the target preserves positive homogeneity of degree $\alpha$. -/
theorem const_smul {α c : ℝ} {f : E → ℝ} (hf : IsPositivelyHomogeneous α f) :
    IsPositivelyHomogeneous α (c • f) := fun t ht x ↦ by
  simp only [Pi.smul_apply, smul_eq_mul, hf ht x]
  ring

/-- Raising a nonnegative degree-$\alpha$ positively homogeneous function to power $p$ yields
degree $\alpha p$. -/
theorem rpow {α p : ℝ} {f : E → ℝ} (hf : IsPositivelyHomogeneous α f) (hf0 : ∀ x, 0 ≤ f x) :
    IsPositivelyHomogeneous (α * p) (fun x ↦ (f x) ^ p) := fun t ht x ↦ by
  dsimp only
  rw [hf ht x, Real.mul_rpow (Real.rpow_nonneg ht.le _) (hf0 x), ← Real.rpow_mul ht.le]

end AlgebraicClosure

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Ray derivative of a positively homogeneous function.** For degree-$\alpha$ positively
homogeneous $f : E \to \mathbb{R}$ and $x \in E$, $t \mapsto f(t \cdot x)$ has derivative
$\alpha f(x)$ at $t = 1$. -/
theorem hasDerivAt_smul_self {α : ℝ} {f : E → ℝ} (hf : IsPositivelyHomogeneous α f) (x : E) :
    HasDerivAt (fun t : ℝ ↦ f (t • x)) (α * f x) 1 := by
  have hbase : HasDerivAt (fun t : ℝ ↦ t ^ α * f x) (α * f x) 1 := by
    simpa using ((Real.hasDerivAt_rpow_const (p := α) (Or.inl one_ne_zero)).mul_const (f x))
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with t ht
  exact hf ht x

/-- **Euler's homogeneous function theorem (Fréchet form).** If $f : E \to \mathbb{R}$ is
positively homogeneous of degree $\alpha$ and has Fréchet derivative $f'$ at $x$, then
$f'(x) = \alpha f(x)$. -/
theorem hasFDerivAt_apply_self {α : ℝ} {f : E → ℝ} (hf : IsPositivelyHomogeneous α f)
    {f' : E →L[ℝ] ℝ} {x : E} (hf' : HasFDerivAt f f' x) : f' x = α * f x := by
  have hline : HasDerivAt (fun t : ℝ ↦ f (t • x)) (f' x) 1 := by
    have hray : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    simpa [one_smul] using (one_smul ℝ x ▸ hf').comp_hasDerivAt (1 : ℝ) hray
  exact hline.unique (hf.hasDerivAt_smul_self x)

/-- **Euler's homogeneous function theorem (`fderiv` form).** If $f : E \to \mathbb{R}$ is
positively homogeneous of degree $\alpha$ and differentiable at $x$, then
$\mathrm{D}f(x)(x) = \alpha f(x)$. -/
theorem fderiv_apply_self {α : ℝ} {f : E → ℝ} (hf : IsPositivelyHomogeneous α f) {x : E}
    (hd : DifferentiableAt ℝ f x) : fderiv ℝ f x x = α * f x :=
  hf.hasFDerivAt_apply_self hd.hasFDerivAt

/-- Positive scaling of a Fréchet derivative: if $f$ is positively homogeneous of degree $\alpha$
and has Fréchet derivative $f'$ at $x$, then at $t \cdot x$ ($t > 0$) it has Fréchet derivative
$t^{\alpha - 1} f'$. -/
theorem hasFDerivAt_smul {α : ℝ} {f : E → ℝ} (hf : IsPositivelyHomogeneous α f)
    {f' : E →L[ℝ] ℝ} {x : E} (hf' : HasFDerivAt f f' x) {t : ℝ} (ht : 0 < t) :
    HasFDerivAt f (t ^ (α - 1) • f') (t • x) := by
  have hlin : HasFDerivAt (fun y : E ↦ t⁻¹ • y)
      ((t⁻¹ : ℝ) • ContinuousLinearMap.id ℝ E) (t • x) :=
    (hasFDerivAt_id (t • x)).const_smul t⁻¹
  have hcomp : HasFDerivAt (fun y : E ↦ t ^ α * f (t⁻¹ • y))
      (t ^ α • (f'.comp ((t⁻¹ : ℝ) • ContinuousLinearMap.id ℝ E))) (t • x) := by
    have hinv : t⁻¹ • (t • x) = x := inv_smul_smul₀ ht.ne' x
    exact ((hinv ▸ hf').comp (t • x) hlin).const_mul (t ^ α)
  have hfun : (fun y : E ↦ t ^ α * f (t⁻¹ • y)) = f := by
    funext y
    rw [hf (inv_pos.mpr ht) y, ← mul_assoc, ← Real.mul_rpow ht.le (inv_nonneg.mpr ht.le),
      mul_inv_cancel₀ ht.ne', Real.one_rpow, one_mul]
  rw [hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, map_smul, Real.rpow_sub_one ht.ne']
  ring

/-- Differentiability of a positively homogeneous function is preserved under positive dilation. -/
theorem differentiableAt_smul {α : ℝ} {f : E → ℝ} (hf : IsPositivelyHomogeneous α f) {x : E}
    (hd : DifferentiableAt ℝ f x) {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ f (t • x) :=
  (hf.hasFDerivAt_smul hd.hasFDerivAt ht).differentiableAt

/-- Differentiability of a positively homogeneous function is invariant under positive dilation. -/
theorem differentiableAt_smul_iff {α : ℝ} {f : E → ℝ} (hf : IsPositivelyHomogeneous α f)
    {x : E} {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ f (t • x) ↔ DifferentiableAt ℝ f x :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ ht.ne'] using hf.differentiableAt_smul h (inv_pos.mpr ht),
    fun h ↦ hf.differentiableAt_smul h ht⟩

/-- Positive homogeneity of degree $\alpha - 1$ for the Fréchet derivative of a degree-$\alpha$
positively homogeneous function ($t > 0$). -/
theorem fderiv_smul {α : ℝ} {f : E → ℝ} (hf : IsPositivelyHomogeneous α f) {t : ℝ} (ht : 0 < t)
    (x : E) : fderiv ℝ f (t • x) = t ^ (α - 1) • fderiv ℝ f x := by
  by_cases hd : DifferentiableAt ℝ f x
  · exact (hf.hasFDerivAt_smul hd.hasFDerivAt ht).fderiv
  · have hnd : ¬ DifferentiableAt ℝ f (t • x) := by
      rwa [hf.differentiableAt_smul_iff ht]
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hd, smul_zero]

end NormedSpace

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Euler's homogeneous function theorem (gradient form).** If $f : E \to \mathbb{R}$ is
positively homogeneous of degree $\alpha$ and differentiable at $x$, then
$\langle \nabla f(x), x \rangle = \alpha f(x)$. -/
theorem inner_gradient_self {α : ℝ} {f : E → ℝ} (hf : IsPositivelyHomogeneous α f) {x : E}
    (hd : DifferentiableAt ℝ f x) : ⟪∇ f x, x⟫_ℝ = α * f x := by
  rw [inner_gradient_left]
  exact hf.fderiv_apply_self hd

/-- Positive homogeneity of degree $\alpha - 1$ for the gradient of a degree-$\alpha$ positively
homogeneous function ($t > 0$). -/
theorem gradient_smul {α : ℝ} {f : E → ℝ} (hf : IsPositivelyHomogeneous α f) {t : ℝ} (ht : 0 < t)
    (x : E) : ∇ f (t • x) = t ^ (α - 1) • ∇ f x := by
  simp only [gradient, hf.fderiv_smul ht x, map_smul]

end InnerProduct

section Laplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Scaling of the Laplacian of a degree-$\alpha$ positively homogeneous $C^2$ function: for
$t > 0$, $\Delta f(t \cdot x) = t^{\alpha - 2} \Delta f(x)$. -/
theorem laplacian_smul {α : ℝ} {f : E → ℝ} (hf : IsPositivelyHomogeneous α f) {x : E}
    (hcd : ContDiffAt ℝ 2 f x) {t : ℝ} (ht : 0 < t) :
    Δ f (t • x) = t ^ (α - 2) * Δ f x := by
  have hcomp := congrFun (TauCeti.laplacian_comp_smul_right t f) x
  have hfun : (fun y : E ↦ f (t • y)) = t ^ α • f := funext fun y ↦ hf ht y
  rw [hfun, InnerProductSpace.laplacian_smul (t ^ α) hcd, smul_eq_mul, smul_eq_mul] at hcomp
  have hmul : t ^ 2 * Δ f (t • x) = t ^ α * Δ f x := hcomp.symm
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
  calc
    Δ f (t • x) = (t ^ 2)⁻¹ * (t ^ 2 * Δ f (t • x)) := by field_simp
    _ = (t ^ 2)⁻¹ * (t ^ α * Δ f x) := by rw [hmul]
    _ = (t ^ α / t ^ (2 : ℝ)) * Δ f x := by rw [Real.rpow_two]; ring
    _ = t ^ (α - 2) * Δ f x := by rw [← Real.rpow_sub ht]

end Laplacian

end MeasureTheory.IsPositivelyHomogeneous

/-! ### 2. Tangential Gradient on the Unit Sphere -/

namespace InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Tangential component of the gradient of $f : E \to \mathbb{R}$ at $x$, defined by
$\nabla_T f(x) = \nabla f(x) - \langle \nabla f(x), x \rangle x$. On the unit sphere $\|x\| = 1$,
this is the orthogonal projection of $\nabla f(x)$ onto $x^\perp$. -/
noncomputable def tangentialGrad (f : E → ℝ) (x : E) : E :=
  ∇ f x - ⟪∇ f x, x⟫_ℝ • x

/-- Definitional equality for `InnerProductSpace.tangentialGrad`. -/
theorem tangentialGrad_def (f : E → ℝ) :
    tangentialGrad f = fun x ↦ ∇ f x - ⟪∇ f x, x⟫_ℝ • x := rfl

/-- Pointwise evaluation of `InnerProductSpace.tangentialGrad`. -/
@[simp, grind =]
theorem tangentialGrad_apply (f : E → ℝ) (x : E) :
    tangentialGrad f x = ∇ f x - ⟪∇ f x, x⟫_ℝ • x := rfl

/-- On the unit sphere $\|x\| = 1$, `tangentialGrad f x` is orthogonal to $x$. -/
theorem inner_tangentialGrad_self_eq_zero (f : E → ℝ) {x : E} (hx : ‖x‖ = 1) :
    ⟪tangentialGrad f x, x⟫_ℝ = 0 := by
  rw [tangentialGrad_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hx,
    one_pow, mul_one, sub_self]

/-- On the unit sphere $\|x\| = 1$, Pythagoras's identity splits $\|\nabla f(x)\|^2$ into its
radial and tangential parts: $\|\nabla f(x)\|^2 = \langle \nabla f(x), x \rangle^2 +
\|\nabla_T f(x)\|^2$. -/
theorem norm_gradient_sq_eq_inner_sq_add_norm_tangentialGrad_sq (f : E → ℝ) {x : E}
    (hx : ‖x‖ = 1) :
    ‖∇ f x‖ ^ 2 = ⟪∇ f x, x⟫_ℝ ^ 2 + ‖tangentialGrad f x‖ ^ 2 := by
  rw [tangentialGrad_apply, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    hx, mul_one, sq_abs]
  ring

/-- The tangential gradient of a constant function vanishes everywhere. -/
theorem tangentialGrad_const (c : ℝ) (x : E) : tangentialGrad (fun _ : E ↦ c) x = 0 := by
  simp [tangentialGrad_apply]

/-- The tangential gradient of the zero function vanishes everywhere. -/
theorem tangentialGrad_zero (x : E) : tangentialGrad (0 : E → ℝ) x = 0 := by
  simp [tangentialGrad_apply]

/-- Negation commutes with `tangentialGrad`. -/
theorem tangentialGrad_neg (f : E → ℝ) (x : E) :
    tangentialGrad (-f) x = -tangentialGrad f x := by
  simp only [tangentialGrad_apply, TauCeti.gradient_neg, inner_neg_left, neg_smul, neg_sub]
  abel

/-- Scalar multiplication commutes with `tangentialGrad`. -/
theorem tangentialGrad_smul (c : ℝ) (f : E → ℝ) (x : E) :
    tangentialGrad (c • f) x = c • tangentialGrad f x := by
  simp only [tangentialGrad_apply, TauCeti.gradient_const_smul, RCLike.conj_to_real,
    real_inner_smul_left, smul_sub, smul_smul]

/-- Additivity of `tangentialGrad` at a point where both functions are differentiable. -/
theorem tangentialGrad_add {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    tangentialGrad (f + g) x = tangentialGrad f x + tangentialGrad g x := by
  simp only [tangentialGrad_apply, TauCeti.gradient_add hf hg, inner_add_left, add_smul]
  abel

/-- Subtractivity of `tangentialGrad` at a point where both functions are differentiable. -/
theorem tangentialGrad_sub {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    tangentialGrad (f - g) x = tangentialGrad f x - tangentialGrad g x := by
  rw [sub_eq_add_neg, tangentialGrad_add hf hg.neg, tangentialGrad_neg, sub_eq_add_neg]

/-- On the unit sphere $\|x\| = 1$, the radial quadratic $y \mapsto c \|y\|^2$ has vanishing
tangential gradient. -/
theorem tangentialGrad_norm_sq (c : ℝ) {x : E} (hx : ‖x‖ = 1) :
    tangentialGrad (fun y : E ↦ c * ‖y‖ ^ 2) x = 0 := by
  have hgrad : ∇ (fun y : E ↦ c * ‖y‖ ^ 2) x = (2 * c) • x := by
    have h := TauCeti.gradient_mul_norm_sq_add (E := E) (2 * c) 0 x
    simpa [show (2 * c) / 2 = c by ring] using h
  rw [tangentialGrad_apply, hgrad, real_inner_smul_left, real_inner_self_eq_norm_sq, hx, one_pow,
    mul_one, sub_self]

end InnerProductSpace

namespace MeasureTheory.IsPositivelyHomogeneous

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On the unit sphere $\|x\| = 1$, a differentiable degree-$\alpha$ positively homogeneous function
satisfies $\|\nabla f(x)\|^2 = \alpha^2 f(x)^2 + \|\nabla_T f(x)\|^2$. -/
theorem norm_gradient_sq_eq_sq_mul_sq_add_norm_tangentialGrad_sq {α : ℝ} {f : E → ℝ}
    (hf : IsPositivelyHomogeneous α f) {x : E} (hd : DifferentiableAt ℝ f x) (hx : ‖x‖ = 1) :
    ‖∇ f x‖ ^ 2 = α ^ 2 * (f x) ^ 2 + ‖tangentialGrad f x‖ ^ 2 := by
  rw [norm_gradient_sq_eq_inner_sq_add_norm_tangentialGrad_sq f hx, hf.inner_gradient_self hd]
  ring

/-- On the unit sphere $\|x\| = 1$, a differentiable $2$-homogeneous function satisfies
$\|\nabla f(x)\|^2 = 4 f(x)^2 + \|\nabla_T f(x)\|^2$. -/
theorem norm_gradient_sq_eq_four_mul_sq_add_norm_tangentialGrad_sq {f : E → ℝ}
    (hf : IsPositivelyHomogeneous 2 f) {x : E} (hd : DifferentiableAt ℝ f x) (hx : ‖x‖ = 1) :
    ‖∇ f x‖ ^ 2 = 4 * (f x) ^ 2 + ‖tangentialGrad f x‖ ^ 2 := by
  simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using
    hf.norm_gradient_sq_eq_sq_mul_sq_add_norm_tangentialGrad_sq hd hx

end MeasureTheory.IsPositivelyHomogeneous

/-! ### 3. Green's Orthogonality on Spheres and Cone Null-Set Slicing -/

namespace MeasureTheory

section GreenOrthogonality

private lemma gradient_fun_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    ∇ (fun y ↦ f y * g y) x = f x • ∇ g x + g x • ∇ f x := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, fderiv_fun_mul hf hg, map_add, map_smul, map_smul, toDual_gradient,
    toDual_gradient]

private lemma integrable_mul_inner_gradient_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {a b χ : E → ℝ}
    (ha : Continuous a) (hb : ContDiff ℝ 1 b) (hχ : ContDiff ℝ 1 χ)
    (hχ_supp : HasCompactSupport χ) :
    Integrable (fun x ↦ a x * ⟪∇ b x, ∇ χ x⟫_ℝ) μ := by
  refine (ha.mul ((hb.continuous_gradient one_ne_zero).inner
    (hχ.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport ?_
  refine hχ_supp.gradient.mono' fun x hx ↦ by_contra fun hnot ↦ ?_
  have h0 : ∇ χ x = 0 := image_eq_zero_of_notMem_tsupport hnot
  exact hx (by simp only [Pi.mul_apply, h0, inner_zero_right, mul_zero])

private lemma radial_smoothTransition_integral_pos (d : ℕ) :
    0 < ∫ s in Ioo (0 : ℝ) 1,
      s ^ (d + 1) * Real.smoothTransition (2 - 2 * s ^ 2) := by
  let w_rad : ℝ → ℝ := fun s ↦ s ^ (d + 1) * Real.smoothTransition (2 - 2 * s ^ 2)
  have hρ_cd : Continuous fun s : ℝ ↦ Real.smoothTransition (2 - 2 * s) :=
    Real.smoothTransition.continuous.comp
      (continuous_const.sub (continuous_const.mul continuous_id))
  have hw_cont : Continuous w_rad :=
    (continuous_id.pow _).mul (hρ_cd.comp (continuous_id.pow 2))
  have hw_nonneg : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ w_rad s := fun s hs ↦
    mul_nonneg (pow_nonneg hs.1.le _) (Real.smoothTransition.nonneg _)
  have hw_int : IntegrableOn w_rad (Ioo 0 1) :=
    (hw_cont.continuousOn.integrableOn_Icc (a := 0) (b := 1)).mono_set Ioo_subset_Icc_self
  have hsub : Ioo (1 / 4 : ℝ) (1 / 2) ⊆ Ioo (0 : ℝ) 1 := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hlow : ∀ s ∈ Ioo (1 / 4 : ℝ) (1 / 2), (1 / 4 : ℝ) ^ (d + 1) ≤ w_rad s := by
    intro s hs
    have hρ1 : Real.smoothTransition (2 - 2 * s ^ 2) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have hsq : s ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hs.1, hs.2]
      linarith
    rw [show w_rad s = s ^ (d + 1) * Real.smoothTransition (2 - 2 * s ^ 2) from rfl, hρ1, mul_one]
    exact pow_le_pow_left₀ (by norm_num) hs.1.le _
  have hle_sub : ∫ s in Ioo (1 / 4 : ℝ) (1 / 2), w_rad s ∂volume ≤
      ∫ s in Ioo (0 : ℝ) 1, w_rad s ∂volume :=
    setIntegral_mono_set hw_int
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ hw_nonneg s hs) hsub.eventuallySubset
  have hconst_le : (1 / 4 : ℝ) ^ (d + 1) * volume.real (Ioo (1 / 4 : ℝ) (1 / 2)) ≤
      ∫ s in Ioo (1 / 4 : ℝ) (1 / 2), w_rad s ∂volume :=
    setIntegral_ge_of_const_le_real measurableSet_Ioo (measure_Ioo_lt_top.ne) hlow
      (hw_int.mono_set hsub)
  have hvol : 0 < volume.real (Ioo (1 / 4 : ℝ) (1 / 2)) := by
    simp [Real.volume_real_Ioo]
    norm_num
  exact lt_of_lt_of_le (mul_pos (pow_pos (by norm_num) _) hvol) (hconst_le.trans hle_sub)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Spherical Green orthogonality for 2-homogeneous weak-Laplacian functions.** Suppose $w$ is
$C^1$ and positively $2$-homogeneous with weak Laplacian $g$ (positively $0$-homogeneous and
integrable on $B_1$), and $h$ is $C^2$, positively $2$-homogeneous, and harmonic ($\Delta h = 0$).
Then $h$ and $g$ are orthogonal on the unit sphere:
$\int_{S} h(\theta) g(\theta)\,d\mu_{\mathrm{sphere}}(\theta) = 0$. -/
theorem integral_toSphere_mul_eq_zero_of_weakLaplacian {w g h : E → ℝ}
    (hw1 : ContDiff ℝ 1 w) (hw2 : IsPositivelyHomogeneous 2 w)
    (hg0 : IsPositivelyHomogeneous 0 g) (hg_int : IntegrableOn g (ball 0 1) μ)
    (hweak : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      -∫ x, ⟪∇ w x, ∇ φ x⟫_ℝ ∂μ = ∫ x, φ x * g x ∂μ)
    (hh2 : ContDiff ℝ 2 h) (hh_hom : IsPositivelyHomogeneous 2 h)
    (hh_harm : ∀ x : E, Δ h x = 0) :
    ∫ θ : sphere (0 : E) 1, h (θ : E) * g (θ : E) ∂μ.toSphere = 0 := by
  let ρ : ℝ → ℝ := fun s ↦ Real.smoothTransition (2 - 2 * s)
  let χ : E → ℝ := fun x ↦ ρ (‖x‖ ^ 2)
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hχ_cd : ContDiff ℝ ∞ χ := hρ_cd.comp (contDiff_norm_sq ℝ)
  have hχ_cd1 : ContDiff ℝ 1 χ := hχ_cd.of_le (by simp)
  have hχ_zero_outside : ∀ x : E, 1 ≤ ‖x‖ → χ x = 0 := by
    intro x hx
    have hxsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hχ_supp : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1) ?_
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    exact hx (hχ_zero_outside x (not_le.mp hlt).le)
  have hχ_grad : ∀ x : E, ∇ χ x = (2 * deriv ρ (‖x‖ ^ 2)) • x := by
    intro x
    have hρ_diff : DifferentiableAt ℝ ρ (‖x‖ ^ 2) :=
      (hρ_cd.differentiable (by simp)) (‖x‖ ^ 2)
    have hnorm : HasGradientAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
      simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : E) x
    have hcomp := (HasDerivAt.comp_hasGradientAt (f := ρ) (g := fun y : E ↦ ‖y‖ ^ 2)
      hρ_diff.hasDerivAt hnorm).gradient
    simpa [χ, Function.comp_def, smul_smul, mul_comm] using hcomp
  have hh1 : ContDiff ℝ 1 h := hh2.of_le (by norm_num)
  have hφ_cd : ContDiff ℝ 1 (fun x ↦ χ x * h x) := hχ_cd1.mul hh1
  have hψ_cd : ContDiff ℝ 1 (fun x ↦ χ x * w x) := hχ_cd1.mul hw1
  have hφ_supp : HasCompactSupport (fun x ↦ χ x * h x) := hχ_supp.mul_right
  have hψ_supp : HasCompactSupport (fun x ↦ χ x * w x) := hχ_supp.mul_right
  have hw_eq := hweak (fun x ↦ χ x * h x) hφ_cd hφ_supp
  have hh_eq := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := μ)
    (fun _ _ ↦ hh2.contDiffAt) hψ_cd hψ_supp
  simp_rw [hh_harm, mul_zero, integral_zero, neg_zero] at hh_eq
  have hgrad_φ : ∀ x : E, ∇ (fun y ↦ χ y * h y) x = χ x • ∇ h x + h x • ∇ χ x := fun x ↦
    gradient_fun_mul (hχ_cd1.differentiable one_ne_zero x) (hh1.differentiable one_ne_zero x)
  have hgrad_ψ : ∀ x : E, ∇ (fun y ↦ χ y * w y) x = χ x • ∇ w x + w x • ∇ χ x := fun x ↦
    gradient_fun_mul (hχ_cd1.differentiable one_ne_zero x) (hw1.differentiable one_ne_zero x)
  have hint_main1 : Integrable (fun x ↦ χ x * ⟪∇ w x, ∇ h x⟫_ℝ) μ :=
    ((hχ_cd1.continuous.mul ((hw1.continuous_gradient one_ne_zero).inner
      (hh1.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport hχ_supp.mul_right)
  have hint_rem1 : Integrable (fun x ↦ h x * ⟪∇ w x, ∇ χ x⟫_ℝ) μ :=
    integrable_mul_inner_gradient_left hh1.continuous hw1 hχ_cd1 hχ_supp
  have hint_main2 : Integrable (fun x ↦ χ x * ⟪∇ h x, ∇ w x⟫_ℝ) μ :=
    ((hχ_cd1.continuous.mul ((hh1.continuous_gradient one_ne_zero).inner
      (hw1.continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport hχ_supp.mul_right)
  have hint_rem2 : Integrable (fun x ↦ w x * ⟪∇ h x, ∇ χ x⟫_ℝ) μ :=
    integrable_mul_inner_gradient_left hw1.continuous hh1 hχ_cd1 hχ_supp
  have hsplit1 : ∫ x, ⟪∇ w x, ∇ (fun y ↦ χ y * h y) x⟫_ℝ ∂μ =
      (∫ x, χ x * ⟪∇ w x, ∇ h x⟫_ℝ ∂μ) + ∫ x, h x * ⟪∇ w x, ∇ χ x⟫_ℝ ∂μ := by
    simp_rw [hgrad_φ, inner_add_right, real_inner_smul_right]
    exact integral_add hint_main1 hint_rem1
  have hsplit2 : ∫ x, ⟪∇ h x, ∇ (fun y ↦ χ y * w y) x⟫_ℝ ∂μ =
      (∫ x, χ x * ⟪∇ h x, ∇ w x⟫_ℝ ∂μ) + ∫ x, w x * ⟪∇ h x, ∇ χ x⟫_ℝ ∂μ := by
    simp_rw [hgrad_ψ, inner_add_right, real_inner_smul_right]
    exact integral_add hint_main2 hint_rem2
  have heuler_cancel : ∀ x : E,
      w x * ⟪∇ h x, ∇ χ x⟫_ℝ - h x * ⟪∇ w x, ∇ χ x⟫_ℝ = 0 := by
    intro x
    rw [hχ_grad x, real_inner_smul_right, real_inner_smul_right,
      hh_hom.inner_gradient_self (hh1.differentiable one_ne_zero x),
      hw2.inner_gradient_self (hw1.differentiable one_ne_zero x)]
    ring
  have hint_zero : ∫ x, (χ x * h x) * g x ∂μ = 0 := by
    have hmain_eq : ∫ x, χ x * ⟪∇ w x, ∇ h x⟫_ℝ ∂μ = ∫ x, χ x * ⟪∇ h x, ∇ w x⟫_ℝ ∂μ := by
      congr 1; ext x; rw [real_inner_comm]
    have hrem_eq : ∫ x, w x * ⟪∇ h x, ∇ χ x⟫_ℝ ∂μ = ∫ x, h x * ⟪∇ w x, ∇ χ x⟫_ℝ ∂μ := by
      rw [← sub_eq_zero, ← integral_sub hint_rem2 hint_rem1]
      simp_rw [heuler_cancel, integral_zero]
    rw [hsplit1] at hw_eq
    rw [hsplit2] at hh_eq
    linarith
  have hind_eq : (fun x ↦ (χ x * h x) * g x) =
      (ball (0 : E) 1).indicator (fun x ↦ (χ x * h x) * g x) := by
    funext x
    by_cases hx : x ∈ ball (0 : E) 1
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hχ_zero_outside x (not_lt.mp (by simpa using hx)), zero_mul,
        zero_mul]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn
    (hχ_cd1.continuous.mul hh1.continuous).continuousOn
  have hint_ball : IntegrableOn (fun x ↦ (χ x * h x) * g x) (ball 0 1) μ := by
    refine hg_int.bdd_mul (c := C)
      (hχ_cd1.continuous.mul hh1.continuous).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hC x (ball_subset_closedBall hx)
  rw [hind_eq, integral_indicator measurableSet_ball,
    TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball] at hint_zero
  have hinner : ∀ s ∈ Ioo (0 : ℝ) 1,
      s ^ (Module.finrank ℝ E - 1) •
          ∫ θ : sphere (0 : E) 1,
            (χ (s • (θ : E)) * h (s • (θ : E))) * g (s • (θ : E)) ∂μ.toSphere =
        (s ^ (Module.finrank ℝ E + 1) * ρ (s ^ 2)) *
          ∫ θ : sphere (0 : E) 1, h (θ : E) * g (θ : E) ∂μ.toSphere := by
    intro s hs
    have hcongr : (fun θ : sphere (0 : E) 1 ↦
          (χ (s • (θ : E)) * h (s • (θ : E))) * g (s • (θ : E))) =
        fun θ : sphere (0 : E) 1 ↦ (ρ (s ^ 2) * s ^ 2) * (h (θ : E) * g (θ : E)) := by
      funext θ
      have hnorm : ‖s • (θ : E)‖ = s := by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
      have hχs : χ (s • (θ : E)) = ρ (s ^ 2) := by simp [χ, hnorm]
      have hhs : h (s • (θ : E)) = s ^ 2 * h (θ : E) := by simpa using hh_hom hs.1 (θ : E)
      have hgs : g (s • (θ : E)) = g (θ : E) := by simpa using hg0 hs.1 (θ : E)
      rw [hχs, hhs, hgs]
      ring
    rw [hcongr, integral_const_mul, smul_eq_mul]
    have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
    have hpow : s ^ (Module.finrank ℝ E - 1) * s ^ 2 = s ^ (Module.finrank ℝ E + 1) := by
      rw [← pow_add, show Module.finrank ℝ E - 1 + 2 = Module.finrank ℝ E + 1 by omega]
    calc
      s ^ (Module.finrank ℝ E - 1) * (ρ (s ^ 2) * s ^ 2 *
          ∫ θ : sphere (0 : E) 1, h (θ : E) * g (θ : E) ∂μ.toSphere)
        = (s ^ (Module.finrank ℝ E - 1) * s ^ 2 * ρ (s ^ 2)) *
            ∫ θ : sphere (0 : E) 1, h (θ : E) * g (θ : E) ∂μ.toSphere := by ring
      _ = (s ^ (Module.finrank ℝ E + 1) * ρ (s ^ 2)) *
            ∫ θ : sphere (0 : E) 1, h (θ : E) * g (θ : E) ∂μ.toSphere := by rw [hpow]
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_mul_const] at hint_zero
  exact (mul_eq_zero.mp hint_zero).resolve_left
    (radial_smoothTransition_integral_pos (Module.finrank ℝ E)).ne'

end GreenOrthogonality

section ConeNullSlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Cone null-set slice lemma.** If a measurable positive-cone set $S \subseteq E$ has additive
Haar measure zero, then its trace $\{ \theta \in S^{d-1} : \theta \in S \}$ on the unit sphere has
surface measure zero. -/
theorem Measure.toSphere_eq_zero_of_cone_measure_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    {S : Set E} (hS : MeasurableSet S)
    (hcone : ∀ ⦃t : ℝ⦄, 0 < t → ∀ x : E, t • x ∈ S ↔ x ∈ S) (hμ : μ S = 0) :
    μ.toSphere {θ : sphere (0 : E) 1 | (θ : E) ∈ S} = 0 := by
  have hlint : ∫⁻ x, S.indicator (1 : E → ℝ≥0∞) x ∂μ = 0 := by
    rw [lintegral_indicator_one hS, hμ]
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
    (measurable_one.indicator hS)] at hlint
  have hae : ∀ᵐ u : sphere (0 : E) 1 ∂μ.toSphere,
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        S.indicator (1 : E → ℝ≥0∞) (r • (u : E)) = 0 := by
    refine (lintegral_eq_zero_iff' ?_).mp hlint
    let F : sphere (0 : E) 1 × ℝ → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (p.2 ^ (Module.finrank ℝ E - 1)) *
        S.indicator (1 : E → ℝ≥0∞) (p.2 • (p.1 : E))
    have hF : Measurable F := by
      refine (continuous_snd.pow _).measurable.ennreal_ofReal.mul ?_
      exact (measurable_one.indicator hS).comp
        (continuous_snd.smul (continuous_subtypeVal.comp continuous_fst)).measurable
    exact (Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ))) hF).aemeasurable
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hae] with u hu hmem
  have hge1 : (1 : ℝ≥0∞) ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
      S.indicator (1 : E → ℝ≥0∞) (r • (u : E)) := by
    have hsub : Ioo (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun r hr ↦ lt_trans zero_lt_one hr.1
    have hlow : ∀ r ∈ Ioo (1 : ℝ) 2, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        S.indicator (1 : E → ℝ≥0∞) (r • (u : E)) := by
      intro r hr
      have hr0 : 0 < r := lt_trans zero_lt_one hr.1
      have hru : r • (u : E) ∈ S := (hcone hr0 (u : E)).mpr hmem
      rw [indicator_of_mem hru, Pi.one_apply, mul_one, ENNReal.one_le_ofReal]
      exact one_le_pow₀ hr.1.le
    calc
      (1 : ℝ≥0∞) = ∫⁻ _ in Ioo (1 : ℝ) 2, 1 := by
        simp [Real.volume_Ioo]
        norm_num
      _ ≤ ∫⁻ r in Ioo (1 : ℝ) 2, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          S.indicator (1 : E → ℝ≥0∞) (r • (u : E)) := setLIntegral_mono' measurableSet_Ioo hlow
      _ ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          S.indicator (1 : E → ℝ≥0∞) (r • (u : E)) := lintegral_mono_set hsub
  rw [hu] at hge1
  exact one_ne_zero (le_antisymm hge1 zero_le_one)

/-- A measurable positive-cone set $S \subseteq E$ has additive Haar measure zero if and only if
its trace on the unit sphere has `μ.toSphere`-measure zero. -/
theorem Measure.toSphere_eq_zero_iff_cone_measure_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    {S : Set E} (hS : MeasurableSet S)
    (hcone : ∀ ⦃t : ℝ⦄, 0 < t → ∀ x : E, t • x ∈ S ↔ x ∈ S) :
    μ.toSphere {θ : sphere (0 : E) 1 | (θ : E) ∈ S} = 0 ↔ μ S = 0 := by
  refine ⟨fun hs ↦ μ.addHaar_eq_zero_of_ae_ray_notMem hS ?_,
    fun hμ ↦ μ.toSphere_eq_zero_of_cone_measure_zero hS hcone hμ⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hs] with θ hθ
  have hsub : {t : ℝ | 0 < t ∧ t • (θ : E) ∈ S} = ∅ := by
    ext t
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro ht hmem
    exact hθ ((hcone ht (θ : E)).mp hmem)
  simp [hsub]

end ConeNullSlice

end MeasureTheory

/-! ### 4. Quantitative `C^{1,1}` to `C^1` Uniform Gradient Convergence -/

section UniformGradientConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Quantitative `C^{1,1}` gradient stability estimate.** If `f, g : E → ℝ` are differentiable
on `ball 0 R`, both gradients are `L`-Lipschitz (`0 ≤ L`) on `ball 0 R`, `|f y - g y| ≤ δ` on
`ball 0 R`, and `0 < h < R - r`, then for every `x ∈ closedBall 0 r`,
`‖∇ f x - ∇ g x‖ ≤ 2 * δ / h + 2 * L * h`. -/
theorem norm_gradient_sub_le_of_lipschitz_gradient {f g : E → ℝ} {R L r h δ : ℝ}
    (hL : 0 ≤ L)
    (hf_diff : DifferentiableOn ℝ f (ball 0 R)) (hg_diff : DifferentiableOn ℝ g (ball 0 R))
    (hf_lip : ∀ x ∈ ball (0 : E) R, ∀ y ∈ ball (0 : E) R, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖)
    (hg_lip : ∀ x ∈ ball (0 : E) R, ∀ y ∈ ball (0 : E) R, ‖∇ g x - ∇ g y‖ ≤ L * ‖x - y‖)
    (hδ : ∀ y ∈ ball (0 : E) R, |f y - g y| ≤ δ)
    (hh_pos : 0 < h) (hh_lt : h < R - r) {x : E} (hx : x ∈ closedBall (0 : E) r) :
    ‖∇ f x - ∇ g x‖ ≤ 2 * δ / h + 2 * L * h := by
  set v : E := ∇ f x - ∇ g x
  have hxr : ‖x‖ ≤ r := mem_closedBall_zero_iff.mp hx
  have hxR : x ∈ ball (0 : E) R := mem_ball_zero_iff.mpr (by linarith)
  have hδ0 : 0 ≤ δ := (abs_nonneg (f x - g x)).trans (hδ x hxR)
  by_cases hv : v = 0
  · rw [show ‖∇ f x - ∇ g x‖ = ‖v‖ from rfl, hv, norm_zero]
    positivity
  · set e : E := ‖v‖⁻¹ • v
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have he_norm : ‖e‖ = 1 := by
      simp [e, norm_smul, inv_mul_cancel₀ hv_pos.ne']
    let φ : ℝ → ℝ := fun t ↦ (f (x + t • e) - g (x + t • e)) - ‖v‖ * t
    have hmem : ∀ t ∈ Icc (0 : ℝ) h, x + t • e ∈ ball (0 : E) R := by
      intro t ht
      rw [mem_ball_zero_iff]
      calc
        ‖x + t • e‖ ≤ ‖x‖ + ‖t • e‖ := norm_add_le x (t • e)
        _ = ‖x‖ + t := by rw [norm_smul, he_norm, mul_one, Real.norm_of_nonneg ht.1]
        _ ≤ r + h := add_le_add hxr ht.2
        _ < R := by linarith
    have hderiv : ∀ t ∈ Icc (0 : ℝ) h,
        HasDerivWithinAt φ (⟪∇ f (x + t • e) - ∇ g (x + t • e), e⟫_ℝ - ‖v‖) (Icc 0 h) t := by
      intro t ht
      have hy := hmem t ht
      have hf_at : HasFDerivAt f (InnerProductSpace.toDual ℝ E (∇ f (x + t • e))) (x + t • e) :=
        (hf_diff.differentiableAt (isOpen_ball.mem_nhds hy)).hasFDerivAt.congr_fderiv
          toDual_gradient.symm
      have hg_at : HasFDerivAt g (InnerProductSpace.toDual ℝ E (∇ g (x + t • e))) (x + t • e) :=
        (hg_diff.differentiableAt (isOpen_ball.mem_nhds hy)).hasFDerivAt.congr_fderiv
          toDual_gradient.symm
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add x
      have hf_d := hf_at.comp_hasDerivAt t hline
      have hg_d := hg_at.comp_hasDerivAt t hline
      have hlin_d : HasDerivAt (fun s : ℝ ↦ ‖v‖ * s) ‖v‖ t := by
        simpa using (hasDerivAt_id t).const_mul ‖v‖
      have hsub := (hf_d.sub hg_d).sub hlin_d
      refine hsub.hasDerivWithinAt.congr_deriv ?_
      simp [inner_sub_left]
    have hbound : ∀ t ∈ Icc (0 : ℝ) h,
        ‖⟪∇ f (x + t • e) - ∇ g (x + t • e), e⟫_ℝ - ‖v‖‖ ≤ 2 * L * h := by
      intro t ht
      have hve : ⟪v, e⟫_ℝ = ‖v‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hv_pos.ne']
      have hid : ⟪∇ f (x + t • e) - ∇ g (x + t • e), e⟫_ℝ - ‖v‖ =
          ⟪(∇ f (x + t • e) - ∇ f x) - (∇ g (x + t • e) - ∇ g x), e⟫_ℝ := by
        rw [← hve, ← inner_sub_left]
        congr 1
        simp only [v]
        abel
      rw [hid, Real.norm_eq_abs]
      calc
        |⟪(∇ f (x + t • e) - ∇ f x) - (∇ g (x + t • e) - ∇ g x), e⟫_ℝ|
          ≤ ‖(∇ f (x + t • e) - ∇ f x) - (∇ g (x + t • e) - ∇ g x)‖ * ‖e‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖(∇ f (x + t • e) - ∇ f x) - (∇ g (x + t • e) - ∇ g x)‖ := by rw [he_norm, mul_one]
        _ ≤ ‖∇ f (x + t • e) - ∇ f x‖ + ‖∇ g (x + t • e) - ∇ g x‖ := norm_sub_le _ _
        _ ≤ L * ‖(x + t • e) - x‖ + L * ‖(x + t • e) - x‖ :=
            add_le_add (hf_lip _ (hmem t ht) x hxR) (hg_lip _ (hmem t ht) x hxR)
        _ = 2 * L * t := by
            rw [add_sub_cancel_left, norm_smul, he_norm, mul_one, Real.norm_of_nonneg ht.1]
            ring
        _ ≤ 2 * L * h := by gcongr; exact ht.2
    have hmvt := (convex_Icc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbound ⟨le_rfl, hh_pos.le⟩ ⟨hh_pos.le, le_rfl⟩
    have hmvt' : |φ h - φ 0| ≤ (2 * L * h) * h := by
      simpa [Real.norm_eq_abs, dist_eq_norm, abs_of_pos hh_pos] using hmvt
    have hφ_eq : φ h - φ 0 =
        (f (x + h • e) - g (x + h • e)) - (f x - g x) - ‖v‖ * h := by
      simp [φ]
      ring
    have hvh : ‖v‖ * h ≤ |f (x + h • e) - g (x + h • e)| + |f x - g x| + (2 * L * h) * h := by
      have h1 : ‖v‖ * h - ((f (x + h • e) - g (x + h • e)) - (f x - g x)) ≤ 2 * L * h * h := by
        have := (abs_le.mp hmvt').1
        rw [hφ_eq] at this
        linarith
      have h2 : (f (x + h • e) - g (x + h • e)) - (f x - g x) ≤
          |f (x + h • e) - g (x + h • e)| + |f x - g x| := by
        linarith [le_abs_self (f (x + h • e) - g (x + h • e)), neg_le_abs (f x - g x)]
      linarith
    have hfh_mem : x + h • e ∈ ball (0 : E) R := hmem h ⟨hh_pos.le, le_rfl⟩
    have hsum_δ : |f (x + h • e) - g (x + h • e)| + |f x - g x| ≤ 2 * δ := by
      linarith [hδ _ hfh_mem, hδ _ hxR]
    have hvh' : ‖v‖ * h ≤ 2 * δ + (2 * L * h) * h := hvh.trans (by linarith)
    calc
      ‖∇ f x - ∇ g x‖ = (‖v‖ * h) / h := by
        change ‖v‖ = (‖v‖ * h) / h
        field_simp [hh_pos.ne']
      _ ≤ (2 * δ + (2 * L * h) * h) / h := by gcongr
      _ = 2 * δ / h + 2 * L * h := by field_simp [hh_pos.ne']

/-- **Quantitative `C^{1,1}` to `C^1` uniform convergence on inner balls.** If `u` converges
uniformly to `p` on `ball 0 R` along a filter `l`, and `u` and `p` are differentiable on `ball 0 R`
with uniformly `L`-Lipschitz gradients on `ball 0 R`, then `∇ (u n)` converges uniformly to `∇ p`
on `closedBall 0 r` for every `r < R`. -/
theorem tendstoUniformlyOn_gradient_of_lipschitz_gradient {ι : Type*} {l : Filter ι}
    {u : ι → E → ℝ} {p : E → ℝ} {R L r : ℝ}
    (hu_diff : ∀ n, DifferentiableOn ℝ (u n) (ball 0 R))
    (hp_diff : DifferentiableOn ℝ p (ball 0 R))
    (hu_lip : ∀ n, ∀ x ∈ ball (0 : E) R, ∀ y ∈ ball (0 : E) R,
      ‖∇ (u n) x - ∇ (u n) y‖ ≤ L * ‖x - y‖)
    (hp_lip : ∀ x ∈ ball (0 : E) R, ∀ y ∈ ball (0 : E) R, ‖∇ p x - ∇ p y‖ ≤ L * ‖x - y‖)
    (hu_tend : TendstoUniformlyOn u p l (ball 0 R)) (hr : r < R) :
    TendstoUniformlyOn (fun n ↦ ∇ (u n)) (∇ p) l (closedBall 0 r) := by
  by_cases hr0 : r < 0
  · rw [closedBall_eq_empty.mpr hr0]
    exact tendstoUniformlyOn_empty
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let L' : ℝ := max L 0 + 1
  have hL' : 0 < L' := by positivity
  let h : ℝ := min ((R - r) / 2) (ε / (4 * L'))
  have hh_pos : 0 < h := lt_min (by linarith) (by positivity)
  have hh_lt : h < R - r := (min_le_left _ _).trans_lt (by linarith)
  have h2Lh : 2 * L' * h ≤ ε / 2 := by
    calc
      2 * L' * h ≤ 2 * L' * (ε / (4 * L')) := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp [hL'.ne']; ring
  have hL_le : L ≤ L' := (le_max_left L 0).trans (le_add_of_nonneg_right zero_le_one)
  let δ : ℝ := ε * h / 5
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu_tend δ hδ_pos] with n hn x hx
  have hbound : ∀ y ∈ ball (0 : E) R, |u n y - p y| ≤ δ := fun y hy ↦ by
    simpa [Real.dist_eq, abs_sub_comm] using (hn y hy).le
  have hgrad_le := norm_gradient_sub_le_of_lipschitz_gradient hL'.le (hu_diff n) hp_diff
    (fun x hx y hy ↦ (hu_lip n x hx y hy).trans (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)))
    (fun x hx y hy ↦ (hp_lip x hx y hy).trans (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)))
    hbound hh_pos hh_lt hx
  have h2δh : 2 * δ / h < ε / 2 := by
    rw [show 2 * δ / h = 2 * ε / 5 by simp only [δ]; field_simp [hh_pos.ne']]
    linarith
  rw [dist_eq_norm, norm_sub_rev]
  linarith

end UniformGradientConvergence

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace InnerProductSpace

/-- Positive non-vacuity witness for `tangentialGrad`: on any nontrivial inner product space,
$x \mapsto \|x\|^2$ is positively $2$-homogeneous and has vanishing tangential gradient on the unit
sphere. -/
theorem tangentialGrad_norm_sq_unit_witness (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ x : E, ‖x‖ = 1 ∧ IsPositivelyHomogeneous 2 (fun y : E ↦ ‖y‖ ^ 2) ∧
      tangentialGrad (fun y : E ↦ ‖y‖ ^ 2) x = 0 := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  have hunit : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  refine ⟨‖y‖⁻¹ • y, hunit, ?_, ?_⟩
  · simpa using MeasureTheory.isPositivelyHomogeneous_radialWeight (E := E) 1 2
  · simpa using tangentialGrad_norm_sq (E := E) (1 : ℝ) hunit

/-- The canonical 2-homogeneous harmonic quadratic form $(x_0)^2 - (x_1)^2$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def harmonicQuadForm (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0) ^ 2 - (x 1) ^ 2

theorem harmonicQuadForm_def :
    harmonicQuadForm = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 - (x 1) ^ 2 := rfl

@[simp, grind =]
theorem harmonicQuadForm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    harmonicQuadForm x = (x 0) ^ 2 - (x 1) ^ 2 := rfl

/-- `harmonicQuadForm` is positively $2$-homogeneous. -/
theorem isPositivelyHomogeneous_harmonicQuadForm :
    IsPositivelyHomogeneous 2 harmonicQuadForm := by
  intro t ht x
  simp only [harmonicQuadForm, PiLp.smul_apply, smul_eq_mul, mul_pow]
  norm_cast
  ring

/-- `harmonicQuadForm` is $C^\infty$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_harmonicQuadForm {n : WithTop ℕ∞} : ContDiff ℝ n harmonicQuadForm := by
  have h0 : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have h1 : ContDiff ℝ n fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  exact (h0.pow 2).sub (h1.pow 2)

/-- `harmonicQuadForm` is harmonic everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem laplacian_harmonicQuadForm (x : EuclideanSpace ℝ (Fin 2)) :
    Δ harmonicQuadForm x = 0 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hcd : ContDiff ℝ 2 harmonicQuadForm := contDiff_harmonicQuadForm
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b ((hcd.fderiv_right (m := 1)
    (by norm_num)).differentiable one_ne_zero x)]
  have hfd : ∀ z : EuclideanSpace ℝ (Fin 2), ∀ i : Fin 2,
      fderiv ℝ harmonicQuadForm z (b i) =
        if i = 0 then 2 * z 0 else -2 * z 1 := by
    intro z i
    have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0) ^ 2)
        ((2 * z 0) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) z := by
      simpa [mul_comm] using ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
        (x := z)).pow 2
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 1) ^ 2)
        ((2 * z 1) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) z := by
      simpa [mul_comm] using ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
        (x := z)).pow 2
    have hsub : fderiv ℝ harmonicQuadForm z =
        (2 * z 0) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) -
        (2 * z 1) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) :=
      (h0.sub h1).fderiv
    rw [hsub]
    fin_cases i
    · simp [b, EuclideanSpace.basisFun_apply]
    · simp [b, EuclideanSpace.basisFun_apply]
  have hterm0 : fderiv ℝ (fun y ↦ fderiv ℝ harmonicQuadForm y (b 0)) x (b 0) = 2 := by
    have hfn : (fun y ↦ fderiv ℝ harmonicQuadForm y (b 0)) =
        fun y ↦ 2 * (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 y) := by
      funext y; simp [hfd y 0]
    rw [hfn, ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.const_mul 2).fderiv]
    simp [b, EuclideanSpace.basisFun_apply]
  have hterm1 : fderiv ℝ (fun y ↦ fderiv ℝ harmonicQuadForm y (b 1)) x (b 1) = -2 := by
    have hfn : (fun y ↦ fderiv ℝ harmonicQuadForm y (b 1)) =
        fun y ↦ -2 * (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 y) := by
      funext y; simp [hfd y 1]
    rw [hfn, ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.const_mul (-2)).fderiv]
    simp [b, EuclideanSpace.basisFun_apply]
  simp only [Fin.sum_univ_two, hterm0, hterm1]
  norm_num

end InnerProductSpace

/-- Sharpness witness for Euler's homogeneous function theorem: for any $\alpha \neq 0$, the
constant function $1$ fails Euler's identity $\mathrm{D}f(x)(x) = \alpha f(x)$ (and is not
positively homogeneous of degree $\alpha$). -/
theorem exists_not_euler_fderiv_apply_self (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : α ≠ 0) :
    ∃ f : E → ℝ, (∀ x : E, fderiv ℝ f x x ≠ α * f x) ∧ ¬ IsPositivelyHomogeneous α f := by
  refine ⟨fun _ ↦ 1, fun x ↦ ?_, fun hhom ↦ ?_⟩
  · simp [hα.symm]
  · have h2 := hhom zero_lt_two (0 : E)
    rw [smul_zero] at h2
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · exact (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hneg).ne (by linarith)
    · exact (Real.one_lt_rpow one_lt_two hpos).ne' (by linarith)

/-- Active non-vacuity witness for `MeasureTheory.integral_toSphere_mul_eq_zero_of_weakLaplacian`:
on `EuclideanSpace ℝ (Fin 2)`, `w x = ‖x‖^2`, `g x = 4`, and `h = harmonicQuadForm` satisfy all
hypotheses and yield $\int_{S^1} 4 ((θ_0)^2 - (θ_1)^2)\,d\sigma(θ) = 0$. -/
theorem MeasureTheory.exists_weakLaplacian_toSphere_orthogonality_witness :
    ∃ w g h : EuclideanSpace ℝ (Fin 2) → ℝ,
      w ≠ 0 ∧ g ≠ 0 ∧ h ≠ 0 ∧
      ContDiff ℝ 1 w ∧ IsPositivelyHomogeneous 2 w ∧
      IsPositivelyHomogeneous 0 g ∧ IntegrableOn g (ball 0 1) volume ∧
      (∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        -∫ x, ⟪∇ w x, ∇ φ x⟫_ℝ ∂volume = ∫ x, φ x * g x ∂volume) ∧
      ContDiff ℝ 2 h ∧ IsPositivelyHomogeneous 2 h ∧ (∀ x, Δ h x = 0) ∧
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, h (θ : EuclideanSpace ℝ (Fin 2)) *
        g (θ : EuclideanSpace ℝ (Fin 2))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
        0 := by
  let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 4
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := InnerProductSpace.harmonicQuadForm
  have hw2 : ContDiff ℝ 2 w := (contDiff_norm_sq (n := (2 : ℕ∞)) ℝ)
  have hw1 : ContDiff ℝ 1 w := hw2.of_le (by norm_num)
  have hw_hom : IsPositivelyHomogeneous 2 w := by
    simpa [w] using
      MeasureTheory.isPositivelyHomogeneous_radialWeight (E := EuclideanSpace ℝ (Fin 2)) 1 2
  have hg_hom : IsPositivelyHomogeneous 0 g := fun t ht x ↦ by simp [g]
  have hg_int : IntegrableOn g (ball 0 1) volume := integrableOn_const measure_ball_lt_top.ne
  have hweak : ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      -∫ x, ⟪∇ w x, ∇ φ x⟫_ℝ ∂volume = ∫ x, φ x * g x ∂volume := by
    intro φ hφ hφc
    rw [TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
      (fun _ _ ↦ hw2.contDiffAt) hφ hφc, neg_neg]
    congr 1; ext x
    simp [w, g, TauCeti.laplacian_norm_sq]
    norm_num
  have hh2 : ContDiff ℝ 2 h := InnerProductSpace.contDiff_harmonicQuadForm
  have hh_hom : IsPositivelyHomogeneous 2 h :=
    InnerProductSpace.isPositivelyHomogeneous_harmonicQuadForm
  have hh_harm : ∀ x, Δ h x = 0 := InnerProductSpace.laplacian_harmonicQuadForm
  refine ⟨w, g, h, ?_, ?_, ?_, hw1, hw_hom, hg_hom, hg_int, hweak, hh2, hh_hom, hh_harm, ?_⟩
  · intro hw0
    have h1 := congrFun hw0 (EuclideanSpace.basisFun (Fin 2) ℝ 0)
    simp [w] at h1
  · intro hg0
    exact four_ne_zero (congrFun hg0 0)
  · intro hh0
    have h1 := congrFun hh0 (EuclideanSpace.basisFun (Fin 2) ℝ 0)
    simp [h, InnerProductSpace.harmonicQuadForm_apply] at h1
  · exact MeasureTheory.integral_toSphere_mul_eq_zero_of_weakLaplacian
      hw1 hw_hom hg_hom hg_int hweak hh2 hh_hom hh_harm
