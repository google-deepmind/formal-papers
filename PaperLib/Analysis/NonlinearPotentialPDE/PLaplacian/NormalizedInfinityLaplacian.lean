module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.InfinityEigenvalue

import TauCeti.Analysis.Calculus.Gradient

/-!
# Normalized Infinity Laplacian and Asymptotic `p`-Laplacian Decomposition

This module defines the normalized infinity-Laplace operator
$\Delta_\infty^{\mathrm{norm}}\varphi(x) = \Delta_\infty\varphi(x) / \|\nabla\varphi(x)\|^2$ on a
complete real inner product space, establishes its fundamental invariance and positive
homogeneity properties, derives the exact decomposition of the classical $p$-Laplacian in terms
of the ordinary Laplacian and the normalized infinity Laplacian, proves the $p \to \infty$
asymptotic limit $\Delta_p\varphi(x) / ((p - 2)\|\nabla\varphi(x)\|^{p-2}) \to
\Delta_\infty^{\mathrm{norm}}\varphi(x)$ away from critical points, and evaluates the operator on
the radial quadratic benchmark $y \mapsto \|y\|^2$.

## Main declarations

* `EllipticPDE.normalizedInfinityLaplacian`, `EllipticPDE.normalizedInfinityLaplacian_def`,
  `EllipticPDE.normalizedInfinityLaplacian_mul_norm_sq`.
* `EllipticPDE.normalizedInfinityLaplacian_const`,
  `EllipticPDE.normalizedInfinityLaplacian_add_const`,
  `EllipticPDE.normalizedInfinityLaplacian_neg`,
  `EllipticPDE.normalizedInfinityLaplacian_const_smul_of_pos`.
* `EllipticPDE.classicalPLaplacian_eq_norm_rpow_mul_add_normalized`,
  `EllipticPDE.tendsto_classicalPLaplacian_div`.
* `EllipticPDE.normalizedInfinityLaplacian_norm_sq`.

## References

* Omar Lakkis, Tristan Pryer, *An adaptive finite element method for the infinity Laplacian*,
  arXiv:1311.3930 (2013) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian
open scoped Gradient InnerProductSpace Topology

namespace EllipticPDE

section NormalizedOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The **normalized infinity Laplacian**
$\Delta_\infty^{\mathrm{norm}}\varphi(x) = \Delta_\infty\varphi(x) / \|\nabla\varphi(x)\|^2$ of
a scalar function $\varphi : E \to \mathbb{R}$ at $x \in E$, defined as the quotient of
`TauCeti.PDE.infinityLaplacian` by the squared gradient norm $\|\nabla\varphi(x)\|^2$. -/
def normalizedInfinityLaplacian (φ : E → ℝ) (x : E) : ℝ :=
  TauCeti.PDE.infinityLaplacian φ x / ‖∇ φ x‖ ^ 2

/-- Definitional unfolding of `normalizedInfinityLaplacian`. -/
theorem normalizedInfinityLaplacian_def (φ : E → ℝ) (x : E) :
    normalizedInfinityLaplacian φ x = TauCeti.PDE.infinityLaplacian φ x / ‖∇ φ x‖ ^ 2 := by
  rfl

/-- Multiplying the normalized infinity Laplacian by $\|\nabla\varphi(x)\|^2$ recovers the
classical infinity Laplacian whenever $\nabla\varphi(x) \neq 0$. -/
theorem normalizedInfinityLaplacian_mul_norm_sq {φ : E → ℝ} {x : E} (hgrad : ∇ φ x ≠ 0) :
    normalizedInfinityLaplacian φ x * ‖∇ φ x‖ ^ 2 = TauCeti.PDE.infinityLaplacian φ x := by
  rw [normalizedInfinityLaplacian_def, div_mul_cancel₀]
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad)

/-- The normalized infinity Laplacian of a constant function vanishes identically. -/
@[simp]
theorem normalizedInfinityLaplacian_const (c : ℝ) (x : E) :
    normalizedInfinityLaplacian (fun _ : E ↦ c) x = 0 := by
  simp [normalizedInfinityLaplacian_def]

/-- Adding a constant does not change the normalized infinity Laplacian. -/
@[simp]
theorem normalizedInfinityLaplacian_add_const (φ : E → ℝ) (c : ℝ) (x : E) :
    normalizedInfinityLaplacian (fun y ↦ φ y + c) x = normalizedInfinityLaplacian φ x := by
  have hgrad : ∇ (fun y ↦ φ y + c) x = ∇ φ x := by
    simp only [gradient, fderiv_add_const]
  rw [normalizedInfinityLaplacian_def, normalizedInfinityLaplacian_def,
    TauCeti.PDE.infinityLaplacian_add_const, hgrad]

/-- Negation oddness of the normalized infinity Laplacian:
$\Delta_\infty^{\mathrm{norm}}(-\varphi)(x) = -\Delta_\infty^{\mathrm{norm}}\varphi(x)$. -/
@[simp, grind =]
theorem normalizedInfinityLaplacian_neg (φ : E → ℝ) (x : E) :
    normalizedInfinityLaplacian (-φ) x = -normalizedInfinityLaplacian φ x := by
  rw [normalizedInfinityLaplacian_def, normalizedInfinityLaplacian_def,
    TauCeti.PDE.infinityLaplacian_neg, TauCeti.gradient_neg, norm_neg, neg_div]

/-- Positive $1$-homogeneity of `normalizedInfinityLaplacian` under multiplication by a strictly
positive scalar $c > 0$. -/
theorem normalizedInfinityLaplacian_const_smul_of_pos {c : ℝ} (hc : 0 < c) (φ : E → ℝ) (x : E) :
    normalizedInfinityLaplacian (c • φ) x = c * normalizedInfinityLaplacian φ x := by
  have hgrad : ∇ (c • φ) x = c • ∇ φ x := by
    simpa only [starRingEnd_apply, star_trivial] using
      TauCeti.gradient_const_smul (f := φ) (x := x) c
  have hnorm : ‖∇ (c • φ) x‖ ^ 2 = c ^ 2 * ‖∇ φ x‖ ^ 2 := by
    rw [hgrad, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
  rw [normalizedInfinityLaplacian_def, normalizedInfinityLaplacian_def,
    TauCeti.PDE.infinityLaplacian_const_smul, hnorm]
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
  calc c ^ 3 * TauCeti.PDE.infinityLaplacian φ x / (c ^ 2 * ‖∇ φ x‖ ^ 2)
      = (c ^ 2 * (c * TauCeti.PDE.infinityLaplacian φ x)) / (c ^ 2 * ‖∇ φ x‖ ^ 2) := by ring
    _ = (c * TauCeti.PDE.infinityLaplacian φ x) / ‖∇ φ x‖ ^ 2 := mul_div_mul_left _ _ hc2
    _ = c * (TauCeti.PDE.infinityLaplacian φ x / ‖∇ φ x‖ ^ 2) := mul_div_assoc _ _ _

private lemma gradient_norm_sq (x : E) :
    ∇ (fun y : E ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
  simpa only [sub_zero] using (TauCeti.hasGradientAt_norm_sq_sub (0 : E) x).gradient

private lemma hessianOperator_norm_sq (x : E) :
    TauCeti.hessianOperator (fun y : E ↦ ‖y‖ ^ 2) x = (2 : ℝ) • ContinuousLinearMap.id ℝ E := by
  have hgrad : ∇ (fun y : E ↦ ‖y‖ ^ 2) = fun y : E ↦ ((2 : ℝ) • ContinuousLinearMap.id ℝ E) y := by
    funext y
    exact gradient_norm_sq y
  rw [← TauCeti.fderiv_gradient, hgrad, ContinuousLinearMap.fderiv]

/-- Away from the origin, the radial quadratic function $y \mapsto \|y\|^2$ satisfies
$\Delta_\infty^{\mathrm{norm}}(\|\cdot\|^2)(x) = 2$. -/
theorem normalizedInfinityLaplacian_norm_sq {x : E} (hx : x ≠ 0) :
    normalizedInfinityLaplacian (fun y : E ↦ ‖y‖ ^ 2) x = 2 := by
  rw [normalizedInfinityLaplacian_def, TauCeti.PDE.infinityLaplacian_def,
    hessianOperator_norm_sq, gradient_norm_sq]
  simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  field_simp [hx2]

end NormalizedOperator

section PLaplacianDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Decomposition of the classical $p$-Laplacian in terms of the ordinary Laplacian and the
normalized infinity Laplacian whenever $\nabla\varphi(x) \neq 0$:
$\Delta_p\varphi(x) = \|\nabla\varphi(x)\|^{p-2}\Delta\varphi(x) +
(p - 2)\|\nabla\varphi(x)\|^{p-2}\Delta_\infty^{\mathrm{norm}}\varphi(x)$. -/
theorem classicalPLaplacian_eq_norm_rpow_mul_add_normalized (p : ℝ) {φ : E → ℝ} {x : E}
    (hgrad : ∇ φ x ≠ 0) :
    TauCeti.PDE.classicalPLaplacian p φ x =
      ‖∇ φ x‖ ^ (p - 2) * Δ φ x +
        (p - 2) * ‖∇ φ x‖ ^ (p - 2) * normalizedInfinityLaplacian φ x := by
  have hnorm_pos : 0 < ‖∇ φ x‖ := norm_pos_iff.mpr hgrad
  have hrpow : ‖∇ φ x‖ ^ (p - 4) * ‖∇ φ x‖ ^ 2 = ‖∇ φ x‖ ^ (p - 2) := by
    rw [← Real.rpow_natCast ‖∇ φ x‖ 2, ← Real.rpow_add hnorm_pos]
    congr 1
    ring
  rw [TauCeti.PDE.classicalPLaplacian_def, ← normalizedInfinityLaplacian_mul_norm_sq hgrad]
  calc ‖∇ φ x‖ ^ (p - 2) * Δ φ x +
        (p - 2) * ‖∇ φ x‖ ^ (p - 4) * (normalizedInfinityLaplacian φ x * ‖∇ φ x‖ ^ 2)
      = ‖∇ φ x‖ ^ (p - 2) * Δ φ x +
          (p - 2) * (‖∇ φ x‖ ^ (p - 4) * ‖∇ φ x‖ ^ 2) * normalizedInfinityLaplacian φ x := by
          ring
    _ = ‖∇ φ x‖ ^ (p - 2) * Δ φ x +
          (p - 2) * ‖∇ φ x‖ ^ (p - 2) * normalizedInfinityLaplacian φ x := by
          rw [hrpow]

/-- Asymptotic $p \to \infty$ limit of the normalized classical $p$-Laplacian away from critical
points: when $\nabla\varphi(x) \neq 0$,
$\Delta_p\varphi(x) / ((p - 2)\|\nabla\varphi(x)\|^{p-2}) \to
\Delta_\infty^{\mathrm{norm}}\varphi(x)$ as $p \to \infty$. -/
theorem tendsto_classicalPLaplacian_div {φ : E → ℝ} {x : E} (hgrad : ∇ φ x ≠ 0) :
    Tendsto
      (fun p : ℝ ↦ TauCeti.PDE.classicalPLaplacian p φ x / ((p - 2) * ‖∇ φ x‖ ^ (p - 2)))
      atTop (nhds (normalizedInfinityLaplacian φ x)) := by
  have hnorm_pos : 0 < ‖∇ φ x‖ := norm_pos_iff.mpr hgrad
  have hev :
      (fun p : ℝ ↦ TauCeti.PDE.classicalPLaplacian p φ x / ((p - 2) * ‖∇ φ x‖ ^ (p - 2))) =ᶠ[atTop]
        fun p : ℝ ↦ Δ φ x / (p - 2) + normalizedInfinityLaplacian φ x := by
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with p hp
    have hp2 : p - 2 ≠ 0 := sub_ne_zero.mpr hp.ne'
    have hrpow : ‖∇ φ x‖ ^ (p - 2) ≠ 0 := (Real.rpow_pos_of_pos hnorm_pos _).ne'
    rw [classicalPLaplacian_eq_norm_rpow_mul_add_normalized p hgrad]
    field_simp [hp2, hrpow]
  have hlim_sub : Tendsto (fun p : ℝ ↦ p - 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-2) tendsto_id
  have hlim_zero : Tendsto (fun p : ℝ ↦ Δ φ x / (p - 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlim_sub
  have hlim :
      Tendsto (fun p : ℝ ↦ Δ φ x / (p - 2) + normalizedInfinityLaplacian φ x)
        atTop (nhds (normalizedInfinityLaplacian φ x)) := by
    simpa only [zero_add] using hlim_zero.add tendsto_const_nhds
  exact hlim.congr' hev.symm

end PLaplacianDecomposition

end EllipticPDE
