module

public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicMetric
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Infinity Laplacian, Domain Inradius, Boundary Distance in `W^{1,p}_0`, and `(p, q)`-Eigenvalues

This module develops the classical $\infty$-Laplace and $p$-Laplace differential operators on real
inner product spaces, the geometric inradius and Lipschitz Rayleigh quotient characterization of
the first $\infty$-eigenvalue $\lambda_{1,\infty}(\Omega) = R(\Omega)^{-1}$, the embedding of the
boundary distance function $\delta_\Omega$ into the zero-trace Sobolev space $W^{1,p}_0(\Omega, m)$,
and the variational $(p, q)$-eigenvalue $\Lambda_{p,q}(\Omega)$ together with its asymptotic upper
bound $\limsup_{p,q \to \infty} \Lambda_{p,q}(\Omega)^{1/p} \le \lambda_{1,\infty}(\Omega)$.

## Main declarations

* `TauCeti.PDE.infinityLaplacian`, `TauCeti.PDE.infinityLaplacian_eq_fderiv_fderiv`,
  `TauCeti.PDE.infinityLaplacian_add_const`, `TauCeti.PDE.infinityLaplacian_const_smul`,
  `TauCeti.PDE.infinityLaplacian_neg`, `TauCeti.PDE.classicalPLaplacian`,
  `TauCeti.PDE.classicalPLaplacian_eq_trace_add`, `TauCeti.PDE.classicalPLaplacian_add_const`,
  `TauCeti.PDE.classicalPLaplacian_neg`, `TauCeti.PDE.classicalPLaplacian_const_smul_of_pos`,
  `TauCeti.PDE.gradient_one_sub_norm`, `TauCeti.PDE.norm_gradient_one_sub_norm`,
  `TauCeti.PDE.infinityLaplacian_one_sub_norm`.
* `TauCeti.PDE.domainInradius`, `TauCeti.PDE.domainInradius_pos`,
  `TauCeti.PDE.boundaryDist_le_domainInradius`,
  `TauCeti.PDE.exists_boundaryDist_eq_domainInradius`, `TauCeti.PDE.domainInradius_ball`,
  `TauCeti.PDE.infinityFirstEigenvalue`, `TauCeti.PDE.infinityFirstEigenvalue_pos`,
  `TauCeti.PDE.infinityFirstEigenvalue_ball`, `TauCeti.PDE.ridgeSet`, `TauCeti.PDE.maxDistSet`,
  `TauCeti.PDE.maxDistSet_subset_ridgeSet`.
* `TauCeti.PDE.abs_le_mul_boundaryDist_of_lipschitzOn`,
  `TauCeti.PDE.abs_le_mul_domainInradius_of_lipschitzOn`,
  `TauCeti.PDE.infinityFirstEigenvalue_mul_sSup_le_of_lipschitzOn`,
  `TauCeti.PDE.infinityFirstEigenvalue_attained_boundaryDist`,
  `TauCeti.PDE.infinityFirstEigenvalue_eq_sInf_lipschitz`,
  `TauCeti.PDE.domainInradius_unitBall`, `TauCeti.PDE.infinityFirstEigenvalue_unitBall`,
  `TauCeti.PDE.maxDistSet_unitBall`, `TauCeti.PDE.ridgeSet_unitBall`,
  `TauCeti.PDE.ridgeSet_eq_maxDistSet_unitBall`.
* `TauCeti.PDE.boundaryDistW1p0`, `TauCeti.PDE.value_boundaryDistW1p0_ae`,
  `TauCeti.PDE.gradient_boundaryDistW1p0_ae`,
  `TauCeti.PDE.norm_gradient_boundaryDistW1p0_ae_le_one`,
  `TauCeti.PDE.integral_norm_gradient_boundaryDistW1p0_rpow_le`,
  `TauCeti.PDE.norm_gradient_boundaryDistW1p0_le`, `TauCeti.PDE.boundaryDistW1p0_ne_zero`.
* `TauCeti.PDE.pqFirstEigenvalue`, `TauCeti.PDE.firstPEigenvalue`,
  `TauCeti.PDE.pqFirstEigenvalue_nonneg`, `TauCeti.PDE.pqFirstEigenvalue_le_of_eLpNorm_ne_zero`,
  `TauCeti.PDE.pqFirstEigenvalue_rpow_le_boundaryDist`,
  `TauCeti.PDE.eventually_pqFirstEigenvalue_rpow_le`.
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

/-! ### Classical infinity-Laplace and `p`-Laplace operators -/

section ClassicalOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The classical **infinity Laplacian** $\Delta_\infty \varphi(x) =
\langle D^2 \varphi(x) \nabla \varphi(x), \nabla \varphi(x) \rangle$ of a scalar function
$\varphi : E \to \mathbb{R}$ at $x \in E$, defined via `TauCeti.hessianOperator`. -/
def infinityLaplacian (φ : E → ℝ) (x : E) : ℝ :=
  ⟪hessianOperator φ x (∇ φ x), ∇ φ x⟫_ℝ

/-- Definitional unfolding of `infinityLaplacian`. -/
theorem infinityLaplacian_def (φ : E → ℝ) (x : E) :
    infinityLaplacian φ x = ⟪hessianOperator φ x (∇ φ x), ∇ φ x⟫_ℝ := by
  rfl

/-- Bilinear second-derivative form of `infinityLaplacian`:
$\Delta_\infty \varphi(x) = D^2\varphi(x)(\nabla\varphi(x), \nabla\varphi(x))$. -/
theorem infinityLaplacian_eq_fderiv_fderiv (φ : E → ℝ) (x : E) :
    infinityLaplacian φ x = fderiv ℝ (fderiv ℝ φ) x (∇ φ x) (∇ φ x) :=
  inner_hessianOperator_left φ x (∇ φ x) (∇ φ x)

private lemma gradient_add_const (φ : E → ℝ) (c : ℝ) :
    ∇ (fun y ↦ φ y + c) = ∇ φ := by
  funext y
  simp only [gradient, fderiv_add_const]

private lemma iteratedGradientChain_one_eq_hessianOperator (φ : E → ℝ) (x : E) :
    iteratedGradientChain φ 1 x = hessianOperator φ x := by
  rw [iteratedGradientChain_succ, iteratedGradientChain_zero, fderiv_gradient]

/-- Adding a constant does not change the infinity Laplacian. -/
@[simp]
theorem infinityLaplacian_add_const (φ : E → ℝ) (c : ℝ) (x : E) :
    infinityLaplacian (fun y ↦ φ y + c) x = infinityLaplacian φ x := by
  have hH : hessianOperator (fun y ↦ φ y + c) x = hessianOperator φ x := by
    rw [← fderiv_gradient, ← fderiv_gradient, gradient_add_const]
  rw [infinityLaplacian_def, infinityLaplacian_def, hH, gradient_add_const]

/-- The infinity Laplacian of a constant function vanishes identically. -/
@[simp]
theorem infinityLaplacian_const (c : ℝ) (x : E) :
    infinityLaplacian (fun _ : E ↦ c) x = 0 := by
  have hgrad : ∇ (fun _ : E ↦ c) x = 0 := by
    simp only [gradient, fderiv_const_apply, map_zero]
  rw [infinityLaplacian_def, hgrad, inner_zero_right]

private lemma hessianOperator_const_smul (c : ℝ) (φ : E → ℝ) (x : E) :
    hessianOperator (c • φ) x = c • hessianOperator φ x := by
  have hgrad : ∇ (c • φ) = c • ∇ φ := by
    funext y
    simpa only [Pi.smul_apply, starRingEnd_apply, star_trivial] using
      TauCeti.gradient_const_smul (f := φ) (x := y) c
  rw [← fderiv_gradient, ← fderiv_gradient, hgrad]
  exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) (R := ℝ) (f := ∇ φ) c) x

/-- The infinity Laplacian is homogeneous of degree $3$ under scalar multiplication:
$\Delta_\infty (c \varphi)(x) = c^3 \Delta_\infty \varphi(x)$. -/
theorem infinityLaplacian_const_smul (c : ℝ) (φ : E → ℝ) (x : E) :
    infinityLaplacian (c • φ) x = c ^ 3 * infinityLaplacian φ x := by
  have hgrad : ∇ (c • φ) x = c • ∇ φ x := by
    simpa only [starRingEnd_apply, star_trivial] using
      TauCeti.gradient_const_smul (f := φ) (x := x) c
  rw [infinityLaplacian_def, infinityLaplacian_def, hessianOperator_const_smul, hgrad,
    smul_apply, map_smul, smul_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Negation oddness of the infinity Laplacian: $\Delta_\infty (-\varphi)(x) =
-\Delta_\infty \varphi(x)$. -/
@[simp, grind =]
theorem infinityLaplacian_neg (φ : E → ℝ) (x : E) :
    infinityLaplacian (-φ) x = -infinityLaplacian φ x := by
  have h := infinityLaplacian_const_smul (-1 : ℝ) φ x
  simpa only [neg_one_smul, show (-1 : ℝ) ^ 3 = -1 by norm_num, neg_one_mul] using h

/-- Away from the origin, the radial cone function $y \mapsto 1 - \|y\|$ has gradient
$-\|x\|^{-1} x$. -/
theorem hasGradientAt_one_sub_norm {x : E} (hx : x ≠ 0) :
    HasGradientAt (fun y : E ↦ 1 - ‖y‖) (-(‖x‖⁻¹ • x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hd : HasFDerivAt (fun y : E ↦ 1 - ‖y‖) (-(‖x‖⁻¹ • innerSL ℝ x)) x := by
    simpa only [zero_sub] using (hasFDerivAt_const (1 : ℝ) x).fun_sub (hasFDerivAt_norm_of_ne hx)
  convert hd using 1
  ext v
  simp only [neg_apply, smul_apply, toDual_apply_apply, innerSL_apply_apply, inner_neg_left,
    real_inner_smul_left, smul_eq_mul]

/-- Away from the origin, $\nabla (1 - \|\cdot\|)(x) = -\|x\|^{-1} x$. -/
theorem gradient_one_sub_norm {x : E} (hx : x ≠ 0) :
    ∇ (fun y : E ↦ 1 - ‖y‖) x = -(‖x‖⁻¹ • x) :=
  (hasGradientAt_one_sub_norm hx).gradient

/-- Away from the origin, the gradient of $y \mapsto 1 - \|y\|$ has unit norm. -/
theorem norm_gradient_one_sub_norm {x : E} (hx : x ≠ 0) :
    ‖∇ (fun y : E ↦ 1 - ‖y‖) x‖ = 1 := by
  rw [gradient_one_sub_norm hx, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Away from the origin, the radial cone function $y \mapsto 1 - \|y\|$ is $\infty$-harmonic:
$\Delta_\infty(1 - \|\cdot\|)(x) = 0$. -/
theorem infinityLaplacian_one_sub_norm {x : E} (hx : x ≠ 0) :
    infinityLaplacian (fun y : E ↦ 1 - ‖y‖) x = 0 := by
  rw [infinityLaplacian_eq_fderiv_fderiv, gradient_one_sub_norm hx]
  set v : E := -(‖x‖⁻¹ • x)
  have hfun : (fun y : E ↦ 1 - ‖y‖) = fun y ↦ -(‖y‖ ^ (1 : ℝ)) + 1 := by
    funext y
    simp only [Real.rpow_one]
    ring
  have h2 : fderiv ℝ (fderiv ℝ (fun y : E ↦ 1 - ‖y‖)) x v v =
      -(iteratedFDeriv ℝ 2 (fun y : E ↦ ‖y‖ ^ (1 : ℝ)) x ![v, v]) := by
    rw [hfun]
    have h1 : fderiv ℝ (fun y : E ↦ -(‖y‖ ^ (1 : ℝ)) + 1) =
        -fderiv ℝ (fun y : E ↦ ‖y‖ ^ (1 : ℝ)) := by
      funext y
      rw [fderiv_add_const, Pi.neg_apply, fderiv_fun_neg]
    rw [h1, fderiv_neg, iteratedFDeriv_two_apply]
    simp only [neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [h2, iteratedFDeriv_two_norm_rpow_apply 1 hx v v]
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hxv : ⟪x, v⟫_ℝ = -‖x‖ := by
    simp only [v, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
      inv_mul_cancel_left₀ hxpos.ne']
  have hvv : ⟪v, v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖v‖ = 1 by
      simpa only [v] using (gradient_one_sub_norm hx ▸ norm_gradient_one_sub_norm hx), one_pow]
  rw [hxv, hvv]
  have hpow : ‖x‖ ^ ((1 : ℝ) - 4) * (-‖x‖) * (-‖x‖) = ‖x‖ ^ ((1 : ℝ) - 2) := by
    have hmul : (-‖x‖) * (-‖x‖) = ‖x‖ ^ (2 : ℝ) := by rw [neg_mul_neg, Real.rpow_two, sq]
    rw [mul_assoc, hmul, ← Real.rpow_add hxpos]
    congr 1; norm_num
  have hlin : 1 * ((1 : ℝ) - 2) * ‖x‖ ^ ((1 : ℝ) - 4) * (-‖x‖) * (-‖x‖) +
      1 * ‖x‖ ^ ((1 : ℝ) - 2) * 1 =
      -(‖x‖ ^ ((1 : ℝ) - 4) * (-‖x‖) * (-‖x‖)) + ‖x‖ ^ ((1 : ℝ) - 2) := by ring
  rw [hlin, hpow, neg_add_cancel, neg_zero]

end ClassicalOperators

section ClassicalPLaplacian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The classical expanded **$p$-Laplace operator**
$\Delta_p \varphi(x) = \|\nabla \varphi(x)\|^{p - 2} \Delta \varphi(x) +
(p - 2) \|\nabla \varphi(x)\|^{p - 4} \Delta_\infty \varphi(x)$
on a finite-dimensional real inner product space, built directly on Mathlib's `Laplacian.laplacian`
(`Δ φ`, which equals `LinearMap.trace ℝ E (hessianOperator φ x)` by
`TauCeti.laplacian_eq_trace_iteratedGradientChain_one`) and `infinityLaplacian`. -/
def classicalPLaplacian (p : ℝ) (φ : E → ℝ) (x : E) : ℝ :=
  ‖∇ φ x‖ ^ (p - 2) * Δ φ x + (p - 2) * ‖∇ φ x‖ ^ (p - 4) * infinityLaplacian φ x

/-- Definitional unfolding of `classicalPLaplacian`. -/
theorem classicalPLaplacian_def (p : ℝ) (φ : E → ℝ) (x : E) :
    classicalPLaplacian p φ x =
      ‖∇ φ x‖ ^ (p - 2) * Δ φ x + (p - 2) * ‖∇ φ x‖ ^ (p - 4) * infinityLaplacian φ x := by
  rfl

/-- Trace-of-Hessian form of `classicalPLaplacian`, identifying `Δ φ x` with
`LinearMap.trace ℝ E (hessianOperator φ x)`. -/
theorem classicalPLaplacian_eq_trace_add (p : ℝ) (φ : E → ℝ) (x : E) :
    classicalPLaplacian p φ x =
      ‖∇ φ x‖ ^ (p - 2) * LinearMap.trace ℝ E (hessianOperator φ x) +
        (p - 2) * ‖∇ φ x‖ ^ (p - 4) * infinityLaplacian φ x := by
  rw [classicalPLaplacian_def, laplacian_eq_trace_iteratedGradientChain_one,
    iteratedGradientChain_one_eq_hessianOperator]

/-- At $p = 2$, the classical $p$-Laplacian reduces to the standard Laplacian $\Delta \varphi$. -/
@[simp, grind =]
theorem classicalPLaplacian_two (φ : E → ℝ) (x : E) :
    classicalPLaplacian 2 φ x = Δ φ x := by
  simp [classicalPLaplacian_def]

/-- The classical $p$-Laplacian of a constant function vanishes identically. -/
@[simp]
theorem classicalPLaplacian_const (p c : ℝ) (x : E) :
    classicalPLaplacian p (fun _ : E ↦ c) x = 0 := by
  simp [classicalPLaplacian_def]

/-- Adding a constant does not change the classical $p$-Laplacian. -/
@[simp]
theorem classicalPLaplacian_add_const (p : ℝ) (φ : E → ℝ) (c : ℝ) (x : E) :
    classicalPLaplacian p (fun y ↦ φ y + c) x = classicalPLaplacian p φ x := by
  have hΔ : Δ (fun y ↦ φ y + c) x = Δ φ x := by
    rw [laplacian_eq_trace_iteratedGradientChain_one, laplacian_eq_trace_iteratedGradientChain_one,
      iteratedGradientChain_one_eq_hessianOperator, iteratedGradientChain_one_eq_hessianOperator,
      ← fderiv_gradient, ← fderiv_gradient, gradient_add_const]
  rw [classicalPLaplacian_def, classicalPLaplacian_def, gradient_add_const, hΔ,
    infinityLaplacian_add_const]

/-- Oddness of the classical $p$-Laplacian under negation:
$\Delta_p(-\varphi)(x) = -\Delta_p \varphi(x)$. -/
@[simp, grind =]
theorem classicalPLaplacian_neg (p : ℝ) (φ : E → ℝ) (x : E) :
    classicalPLaplacian p (-φ) x = -classicalPLaplacian p φ x := by
  rw [classicalPLaplacian_def, classicalPLaplacian_def, TauCeti.gradient_neg, norm_neg,
    laplacian_neg, Pi.neg_apply, infinityLaplacian_neg]
  ring

/-- Positive homogeneity of degree $p - 1$ of `classicalPLaplacian` under multiplication by a
strictly positive scalar $c > 0$. -/
theorem classicalPLaplacian_const_smul_of_pos (p : ℝ) {c : ℝ} (hc : 0 < c) (φ : E → ℝ) (x : E) :
    classicalPLaplacian p (c • φ) x = c ^ (p - 1) * classicalPLaplacian p φ x := by
  have hgrad : ∇ (c • φ) x = c • ∇ φ x := by
    simpa only [starRingEnd_apply, star_trivial] using
      TauCeti.gradient_const_smul (f := φ) (x := x) c
  have hΔ : Δ (c • φ) x = c * Δ φ x := by
    rw [laplacian_eq_trace_iteratedGradientChain_one, laplacian_eq_trace_iteratedGradientChain_one,
      iteratedGradientChain_one_eq_hessianOperator, iteratedGradientChain_one_eq_hessianOperator,
      hessianOperator_const_smul]
    exact map_smul (LinearMap.trace ℝ E) c (hessianOperator φ x).toLinearMap
  have hnorm : ‖∇ (c • φ) x‖ = c * ‖∇ φ x‖ := by
    rw [hgrad, norm_smul, Real.norm_of_nonneg hc.le]
  rw [classicalPLaplacian_def, classicalPLaplacian_def, hnorm, hΔ, infinityLaplacian_const_smul,
    Real.mul_rpow hc.le (norm_nonneg _), Real.mul_rpow hc.le (norm_nonneg _)]
  have hc1 : c ^ (p - 2) * c = c ^ (p - 1) := by
    rw [← Real.rpow_add_one hc.ne' (p - 2)]; congr 1; ring
  have hc3 : c ^ (p - 4) * c ^ (3 : ℕ) = c ^ (p - 1) := by
    rw [← Real.rpow_natCast c 3, ← Real.rpow_add hc]; congr 1; norm_num; ring
  calc c ^ (p - 2) * ‖∇ φ x‖ ^ (p - 2) * (c * Δ φ x) +
        (p - 2) * (c ^ (p - 4) * ‖∇ φ x‖ ^ (p - 4)) * (c ^ 3 * infinityLaplacian φ x)
      = (c ^ (p - 2) * c) * (‖∇ φ x‖ ^ (p - 2) * Δ φ x) +
        (c ^ (p - 4) * c ^ (3 : ℕ)) * ((p - 2) * ‖∇ φ x‖ ^ (p - 4) * infinityLaplacian φ x) := by
          ring
    _ = c ^ (p - 1) * (‖∇ φ x‖ ^ (p - 2) * Δ φ x +
        (p - 2) * ‖∇ φ x‖ ^ (p - 4) * infinityLaplacian φ x) := by rw [hc1, hc3]; ring

end ClassicalPLaplacian

/-! ### Domain inradius, ridge set, max-distance set, and Lipschitz Rayleigh quotient -/

section DomainInradiusPseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- The **inradius** $R(\Omega) = \sup_{x \in \Omega} \delta_\Omega(x)$ of a subset
$\Omega \subseteq X$, defined using `Metric.boundaryDist`. -/
def domainInradius (Ω : Set X) : ℝ :=
  sSup (Metric.boundaryDist Ω '' Ω)

/-- Definitional unfolding of `domainInradius`. -/
theorem domainInradius_def (Ω : Set X) :
    domainInradius Ω = sSup (Metric.boundaryDist Ω '' Ω) := by
  rfl

/-- The inradius of the empty set is $0$. -/
@[simp, grind =]
theorem domainInradius_empty : domainInradius (∅ : Set X) = 0 := by
  simp [domainInradius_def]

/-- The inradius of any subset is nonnegative. -/
theorem domainInradius_nonneg (Ω : Set X) : 0 ≤ domainInradius Ω := by
  rw [domainInradius_def]
  exact Real.sSup_nonneg fun r ⟨x, _, hx⟩ ↦ hx ▸ Metric.boundaryDist_nonneg Ω x

/-- The boundary distance image of a bounded subset is bounded above. -/
theorem bddAbove_image_boundaryDist_of_isBounded {Ω : Set X} (hΩ : IsBounded Ω) :
    BddAbove (Metric.boundaryDist Ω '' Ω) := by
  by_cases hcompl : Ωᶜ.Nonempty
  · obtain ⟨y, hy⟩ := hcompl
    obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall y).mp hΩ
    refine ⟨R, fun r ⟨x, hx, hrx⟩ ↦ hrx ▸ ?_⟩
    exact (Metric.boundaryDist_le_dist_of_notMem hy).trans (mem_closedBall.mp (hR hx))
  · have huniv : Ω = univ := compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp hcompl)
    refine ⟨0, fun r ⟨x, _, hrx⟩ ↦ hrx ▸ ?_⟩
    rw [huniv, Metric.boundaryDist_univ]

/-- At every point $x \in \Omega$ of a bounded set $\Omega$, $\delta_\Omega(x) \le R(\Omega)$. -/
theorem boundaryDist_le_domainInradius {Ω : Set X} (hΩ : IsBounded Ω) {x : X} (hx : x ∈ Ω) :
    Metric.boundaryDist Ω x ≤ domainInradius Ω :=
  le_csSup (bddAbove_image_boundaryDist_of_isBounded hΩ) ⟨x, hx, rfl⟩

/-- The **first $\infty$-eigenvalue** $\lambda_{1,\infty}(\Omega) = R(\Omega)^{-1}$ of a subset
$\Omega \subseteq X$. -/
def infinityFirstEigenvalue (Ω : Set X) : ℝ :=
  (domainInradius Ω)⁻¹

/-- Definitional unfolding of `infinityFirstEigenvalue`. -/
theorem infinityFirstEigenvalue_def (Ω : Set X) :
    infinityFirstEigenvalue Ω = (domainInradius Ω)⁻¹ := by
  rfl

/-- The first $\infty$-eigenvalue is always nonnegative. -/
theorem infinityFirstEigenvalue_nonneg (Ω : Set X) : 0 ≤ infinityFirstEigenvalue Ω :=
  inv_nonneg.mpr (domainInradius_nonneg Ω)

/-- The boundary distance function $\delta_\Omega$ with Lipschitz constant $L = 1$ attains the
Lipschitz Rayleigh quotient $\lambda_{1,\infty}(\Omega)$. -/
theorem infinityFirstEigenvalue_attained_boundaryDist (Ω : Set X) :
    ((1 : ℝ≥0) : ℝ) / sSup ((fun x ↦ |Metric.boundaryDist Ω x|) '' Ω) =
      infinityFirstEigenvalue Ω := by
  have himg : (fun x ↦ |Metric.boundaryDist Ω x|) '' Ω = Metric.boundaryDist Ω '' Ω := by
    ext r
    simp only [mem_image, abs_of_nonneg (Metric.boundaryDist_nonneg Ω _)]
  rw [himg, ← domainInradius_def, NNReal.coe_one, one_div, infinityFirstEigenvalue_def]

/-- The **maximum-distance set** $\{x \in \Omega \mid \delta_\Omega(x) = R(\Omega)\}$ where the
boundary distance attains the domain inradius. -/
def maxDistSet (Ω : Set X) : Set X :=
  {x ∈ Ω | Metric.boundaryDist Ω x = domainInradius Ω}

/-- Definitional unfolding of `maxDistSet`. -/
theorem maxDistSet_def (Ω : Set X) :
    maxDistSet Ω = {x ∈ Ω | Metric.boundaryDist Ω x = domainInradius Ω} := by
  rfl

/-- Membership characterization for `maxDistSet`. -/
@[simp, grind =]
theorem mem_maxDistSet_iff {Ω : Set X} {x : X} :
    x ∈ maxDistSet Ω ↔ x ∈ Ω ∧ Metric.boundaryDist Ω x = domainInradius Ω :=
  Iff.rfl

end DomainInradiusPseudoMetric

section DomainInradiusNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every bounded subset of a nontrivial real normed space has nonempty complement. -/
private lemma compl_nonempty_of_isBounded [Nontrivial E] {Ω : Set E} (hΩ : IsBounded Ω) :
    Ωᶜ.Nonempty := by
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : E)).mp hΩ
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨((max R 0 + 1) / ‖v‖) • v, fun hx ↦ ?_⟩
  have hmem := mem_closedBall_zero_iff.mp (hR hx)
  have hnorm : ‖((max R 0 + 1) / ‖v‖) • v‖ = max R 0 + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) hv_pos.le),
      div_mul_cancel₀ _ hv_pos.ne']
  rw [hnorm] at hmem
  linarith [le_max_left R 0]

/-- The inradius of a bounded nonempty open subset of a nontrivial real normed space is strictly
positive. -/
theorem domainInradius_pos [Nontrivial E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : IsBounded Ω) :
    0 < domainInradius Ω := by
  obtain ⟨x, hx⟩ := hΩ_ne
  exact (Metric.boundaryDist_pos_of_isOpen hΩ_open (compl_nonempty_of_isBounded hΩ_bdd) hx).trans_le
    (boundaryDist_le_domainInradius hΩ_bdd hx)

/-- The first $\infty$-eigenvalue of a bounded nonempty open subset of a nontrivial real normed
space is strictly positive. -/
theorem infinityFirstEigenvalue_pos [Nontrivial E] {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : IsBounded Ω) :
    0 < infinityFirstEigenvalue Ω :=
  inv_pos.mpr (domainInradius_pos hΩ_open hΩ_ne hΩ_bdd)

/-- On a proper nontrivial real normed space, the boundary distance of a bounded nonempty open set
$\Omega$ attains its maximum $R(\Omega)$ at an interior point $x_0 \in \Omega$. -/
theorem exists_boundaryDist_eq_domainInradius [ProperSpace E] [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : IsBounded Ω) :
    ∃ x₀ ∈ Ω, Metric.boundaryDist Ω x₀ = domainInradius Ω := by
  obtain ⟨x₀, hx₀_cl, hx₀_max⟩ :=
    hΩ_bdd.isCompact_closure.exists_isMaxOn hΩ_ne.closure
      (Metric.continuous_boundaryDist Ω).continuousOn
  have hR_pos : 0 < domainInradius Ω := domainInradius_pos hΩ_open hΩ_ne hΩ_bdd
  have hx₀_ge : domainInradius Ω ≤ Metric.boundaryDist Ω x₀ := by
    rw [domainInradius_def]
    exact csSup_le (hΩ_ne.image _) fun r ⟨x, hx, hrx⟩ ↦ hrx ▸ hx₀_max (subset_closure hx)
  have hx₀_mem : x₀ ∈ Ω := by
    by_contra hnot
    have hzero : Metric.boundaryDist Ω x₀ = 0 := Metric.boundaryDist_eq_zero_of_notMem hnot
    linarith
  exact ⟨x₀, hx₀_mem, le_antisymm (boundaryDist_le_domainInradius hΩ_bdd hx₀_mem) hx₀_ge⟩

/-- The inradius of an open ball $B(c, R)$ ($R > 0$) in a nontrivial real normed space equals
$R$. -/
theorem domainInradius_ball [Nontrivial E] (c : E) {R : ℝ} (hR : 0 < R) :
    domainInradius (ball c R) = R := by
  refine le_antisymm ?_ ?_
  · rw [domainInradius_def]
    refine csSup_le ((nonempty_ball.mpr hR).image _) fun r ⟨x, hx, hrx⟩ ↦ hrx ▸ ?_
    rw [Metric.boundaryDist_ball c hx]
    linarith [dist_nonneg (x := x) (y := c)]
  · have hc : c ∈ ball c R := mem_ball_self hR
    have hval : Metric.boundaryDist (ball c R) c = R := by
      rw [Metric.boundaryDist_ball c hc, dist_self, sub_zero]
    exact (le_of_eq hval.symm).trans (boundaryDist_le_domainInradius isBounded_ball hc)

/-- The first $\infty$-eigenvalue of an open ball $B(c, R)$ ($R > 0$) equals $R^{-1}$. -/
theorem infinityFirstEigenvalue_ball [Nontrivial E] (c : E) {R : ℝ} (hR : 0 < R) :
    infinityFirstEigenvalue (ball c R) = R⁻¹ := by
  rw [infinityFirstEigenvalue_def, domainInradius_ball c hR]

/-- The **ridge set** (cut locus) of $\Omega \subseteq E$: the points in $\Omega$ where
$\delta_\Omega$ fails to be Fréchet differentiable. -/
def ridgeSet (Ω : Set E) : Set E :=
  {x ∈ Ω | ¬ DifferentiableAt ℝ (Metric.boundaryDist Ω) x}

/-- Definitional unfolding of `ridgeSet`. -/
theorem ridgeSet_def (Ω : Set E) :
    ridgeSet Ω = {x ∈ Ω | ¬ DifferentiableAt ℝ (Metric.boundaryDist Ω) x} := by
  rfl

/-- Membership characterization for `ridgeSet`. -/
@[simp, grind =]
theorem mem_ridgeSet_iff {Ω : Set E} {x : E} :
    x ∈ ridgeSet Ω ↔ x ∈ Ω ∧ ¬ DifferentiableAt ℝ (Metric.boundaryDist Ω) x :=
  Iff.rfl

/-- On a proper nontrivial real normed space, every point of the maximum-distance set of a bounded
open set $\Omega$ belongs to the ridge set: $\delta_\Omega$ cannot be differentiable at an interior
maximizer. -/
theorem maxDistSet_subset_ridgeSet [ProperSpace E] [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω) :
    maxDistSet Ω ⊆ ridgeSet Ω := by
  intro x ⟨hxΩ, hxR⟩
  refine ⟨hxΩ, fun hdiff ↦ ?_⟩
  have hcompl : Ωᶜ.Nonempty := compl_nonempty_of_isBounded hΩ_bdd
  have hR_pos : 0 < Metric.boundaryDist Ω x :=
    Metric.boundaryDist_pos_of_isOpen hΩ_open hcompl hxΩ
  have hmax : IsLocalMax (Metric.boundaryDist Ω) x := by
    refine Filter.eventually_of_mem (hΩ_open.mem_nhds hxΩ) fun y hy ↦ ?_
    rw [hxR]
    exact boundaryDist_le_domainInradius hΩ_bdd hy
  have hfderiv0 : fderiv ℝ (Metric.boundaryDist Ω) x = 0 := hmax.fderiv_eq_zero
  obtain ⟨y, hy, hxy⟩ := hΩ_open.isClosed_compl.exists_infDist_eq_dist hcompl x
  have hdist_eq : dist x y = Metric.boundaryDist Ω x := hxy.symm
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ_deriv : HasDerivAt γ (y - x) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x
  have hcomp_deriv : HasDerivAt (Metric.boundaryDist Ω ∘ γ) 0 0 := by
    have hfd : HasFDerivAt (Metric.boundaryDist Ω) (fderiv ℝ (Metric.boundaryDist Ω) x) (γ 0) := by
      simpa only [γ, zero_smul, add_zero] using hdiff.hasFDerivAt
    have hc := hfd.comp_hasDerivAt (0 : ℝ) hγ_deriv
    simpa only [hfderiv0, zero_apply] using hc
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (Metric.boundaryDist Ω (γ t) -
      Metric.boundaryDist Ω x)) (𝓝[>] 0) (𝓝 0) := by
    have hs := hcomp_deriv.tendsto_slope_zero_right
    simpa only [Function.comp_apply, γ, zero_add, zero_smul, add_zero, smul_eq_mul] using hs
  have hle_neg : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * (Metric.boundaryDist Ω (γ t) - Metric.boundaryDist Ω x) ≤ -Metric.boundaryDist Ω x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hdist_ty : dist (γ t) y = (1 - t) * dist x y := by
      have hsub : γ t - y = (1 - t) • (x - y) := by simp only [γ]; module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1.le),
        ← dist_eq_norm]
    have hbd : Metric.boundaryDist Ω (γ t) ≤ (1 - t) * Metric.boundaryDist Ω x := by
      rw [← hdist_eq, ← hdist_ty]
      exact Metric.boundaryDist_le_dist_of_notMem hy
    have hmul := mul_le_mul_of_nonneg_left (show Metric.boundaryDist Ω (γ t) -
      Metric.boundaryDist Ω x ≤ -t * Metric.boundaryDist Ω x by linarith) (inv_nonneg.mpr ht0.le)
    refine hmul.trans_eq ?_
    field_simp [ht0.ne']
  have hlim_le : (0 : ℝ) ≤ -Metric.boundaryDist Ω x := le_of_tendsto hslope hle_neg
  linarith

/-- For any open set $\Omega$ in a real normed space, a line segment from $x \in \Omega$ to
$z \notin \Omega$ hits `frontier Ω` at a point $y$ with
$\mathrm{dist}(x, y) \le \mathrm{dist}(x, z)$. -/
private lemma exists_frontier_dist_le {Ω : Set E} (hΩ_open : IsOpen Ω) {x z : E}
    (hx : x ∈ Ω) (hz : z ∉ Ω) :
    ∃ y ∈ frontier Ω, dist x y ≤ dist x z := by
  let γ : ℝ → E := fun t ↦ x + t • (z - x)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∉ Ω}
  have hS_ne : S.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [γ] using hz⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (hΩ_open.isClosed_compl.preimage hγ_cont)
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀_mem.1.1 with h0 | hpos
    · exfalso
      have hmem0 : γ 0 ∉ Ω := by simpa only [← h0] using ht₀_mem.2
      exact hmem0 (by simpa [γ] using hx)
    · exact hpos
  have hcl : γ t₀ ∈ closure Ω := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp (hγ_cont.continuousAt (x := t₀)) ε hε
    let t₁ : ℝ := max 0 (t₀ - min (t₀ / 2) (δ / 2))
    have ht₁_lt : t₁ < t₀ := by
      simp only [t₁, max_lt_iff]
      exact ⟨ht₀_pos, by linarith [lt_min (half_pos ht₀_pos) (half_pos hδ)]⟩
    have ht₁_mem : γ t₁ ∈ Ω := by
      by_contra hnot
      exact (not_le_of_gt ht₁_lt) (csInf_le hS_bdd
        ⟨⟨le_max_left _ _, ht₁_lt.le.trans ht₀_mem.1.2⟩, hnot⟩)
    have hdist_t : dist t₁ t₀ < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt), neg_sub]
      linarith [le_max_right (0 : ℝ) (t₀ - min (t₀ / 2) (δ / 2)),
        min_le_right (t₀ / 2) (δ / 2)]
    exact ⟨γ t₁, ht₁_mem, by simpa only [dist_comm] using hδ_ball hdist_t⟩
  refine ⟨γ t₀, ⟨hcl, by rw [hΩ_open.interior_eq]; exact ht₀_mem.2⟩, ?_⟩
  have hdist_γ : dist x (γ t₀) = t₀ * dist x z := by
    rw [dist_comm, dist_eq_norm, show γ t₀ - x = t₀ • (z - x) by simp [γ], norm_smul,
      Real.norm_of_nonneg ht₀_mem.1.1, dist_comm, dist_eq_norm]
  rw [hdist_γ]
  exact mul_le_of_le_one_left dist_nonneg ht₀_mem.1.2

/-- **Pointwise boundary-distance bound for Lipschitz functions vanishing on the boundary**:
if $u$ is $L$-Lipschitz on $\overline{\Omega}$ and vanishes on $\partial\Omega$, then
$|u(x)| \le L\,\delta_\Omega(x)$ for every $x \in \Omega$. -/
theorem abs_le_mul_boundaryDist_of_lipschitzOn {Ω : Set E} (hΩ_open : IsOpen Ω)
    (hΩ_compl : Ωᶜ.Nonempty) {L : ℝ≥0} {u : E → ℝ} (hu_lip : LipschitzOnWith L u (closure Ω))
    (hu_zero : ∀ y ∈ frontier Ω, u y = 0) {x : E} (hx : x ∈ Ω) :
    |u x| ≤ (L : ℝ) * Metric.boundaryDist Ω x := by
  have hbound : ∀ z ∈ Ωᶜ, |u x| ≤ (L : ℝ) * dist x z := by
    intro z hz
    obtain ⟨y, hy_front, hxy_le⟩ := exists_frontier_dist_le hΩ_open hx hz
    have hlip := hu_lip.dist_le_mul x (subset_closure hx) y hy_front.1
    rw [Real.dist_eq, hu_zero y hy_front, sub_zero] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left hxy_le L.coe_nonneg)
  rcases eq_or_lt_of_le L.coe_nonneg with hL0 | hLpos
  · obtain ⟨z, hz⟩ := hΩ_compl
    have := hbound z hz
    rw [← hL0, zero_mul] at this ⊢
    exact this
  · rw [mul_comm, ← div_le_iff₀ hLpos, Metric.boundaryDist_def, Metric.le_infDist hΩ_compl]
    intro z hz
    exact (div_le_iff₀ hLpos).mpr (by simpa only [mul_comm] using hbound z hz)

/-- **Uniform inradius bound for Lipschitz functions vanishing on the boundary**:
$|u(x)| \le L\,R(\Omega)$ for all $x \in \Omega$. -/
theorem abs_le_mul_domainInradius_of_lipschitzOn [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω) {L : ℝ≥0} {u : E → ℝ}
    (hu_lip : LipschitzOnWith L u (closure Ω)) (hu_zero : ∀ y ∈ frontier Ω, u y = 0)
    {x : E} (hx : x ∈ Ω) :
    |u x| ≤ (L : ℝ) * domainInradius Ω :=
  (abs_le_mul_boundaryDist_of_lipschitzOn hΩ_open (compl_nonempty_of_isBounded hΩ_bdd) hu_lip
    hu_zero hx).trans (mul_le_mul_of_nonneg_left (boundaryDist_le_domainInradius hΩ_bdd hx)
      L.coe_nonneg)

/-- **Lipschitz Rayleigh inequality**: for any $L$-Lipschitz function $u$ on $\overline{\Omega}$
vanishing on $\partial\Omega$, $\lambda_{1,\infty}(\Omega)\,\sup_\Omega |u| \le L$. -/
theorem infinityFirstEigenvalue_mul_sSup_le_of_lipschitzOn [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : IsBounded Ω) {L : ℝ≥0} {u : E → ℝ}
    (hu_lip : LipschitzOnWith L u (closure Ω)) (hu_zero : ∀ y ∈ frontier Ω, u y = 0) :
    infinityFirstEigenvalue Ω * sSup ((fun x ↦ |u x|) '' Ω) ≤ (L : ℝ) := by
  have hR_pos : 0 < domainInradius Ω := domainInradius_pos hΩ_open hΩ_ne hΩ_bdd
  have hsup_le : sSup ((fun x ↦ |u x|) '' Ω) ≤ (L : ℝ) * domainInradius Ω :=
    csSup_le (hΩ_ne.image _) fun r ⟨x, hx, hrx⟩ ↦
      hrx ▸ abs_le_mul_domainInradius_of_lipschitzOn hΩ_open hΩ_bdd hu_lip hu_zero hx
  rw [infinityFirstEigenvalue_def, inv_mul_le_iff₀ hR_pos, mul_comm]
  exact hsup_le

/-- **Lipschitz Rayleigh quotient characterization of $\lambda_{1,\infty}(\Omega)$**:
for any bounded nonempty open set $\Omega$ in a nontrivial real normed space,
$\lambda_{1,\infty}(\Omega) = \inf \{ L / \sup_\Omega |u| \}$ over all $L$-Lipschitz functions
$u$ on $\overline{\Omega}$ vanishing on $\partial\Omega$ and not identically zero on $\Omega$,
with the infimum attained by $u = \delta_\Omega$ and $L = 1$. -/
theorem infinityFirstEigenvalue_eq_sInf_lipschitz [Nontrivial E] {Ω : Set E}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : IsBounded Ω) :
    infinityFirstEigenvalue Ω =
      sInf { r : ℝ | ∃ (L : ℝ≥0) (u : E → ℝ),
        LipschitzOnWith L u (closure Ω) ∧ (∀ y ∈ frontier Ω, u y = 0) ∧
        (∃ x ∈ Ω, u x ≠ 0) ∧ r = (L : ℝ) / sSup ((fun x ↦ |u x|) '' Ω) } := by
  set S : Set ℝ := { r : ℝ | ∃ (L : ℝ≥0) (u : E → ℝ),
    LipschitzOnWith L u (closure Ω) ∧ (∀ y ∈ frontier Ω, u y = 0) ∧
    (∃ x ∈ Ω, u x ≠ 0) ∧ r = (L : ℝ) / sSup ((fun x ↦ |u x|) '' Ω) }
  have hmem_self : infinityFirstEigenvalue Ω ∈ S := by
    refine ⟨1, Metric.boundaryDist Ω, (Metric.lipschitzWith_one_boundaryDist Ω).lipschitzOnWith,
      fun y hy ↦ Metric.boundaryDist_eq_zero_of_notMem
        (by simpa only [hΩ_open.interior_eq] using hy.2),
      ?_, (infinityFirstEigenvalue_attained_boundaryDist Ω).symm⟩
    obtain ⟨x, hx⟩ := hΩ_ne
    exact ⟨x, hx, (Metric.boundaryDist_pos_of_isOpen hΩ_open
      (compl_nonempty_of_isBounded hΩ_bdd) hx).ne'⟩
  have hlower : ∀ r ∈ S, infinityFirstEigenvalue Ω ≤ r := by
    rintro r ⟨L, u, hu_lip, hu_zero, ⟨x₀, hx₀, hux₀⟩, rfl⟩
    have hbdd : BddAbove ((fun x ↦ |u x|) '' Ω) :=
      ⟨(L : ℝ) * domainInradius Ω, fun y ⟨x, hx, hxy⟩ ↦
        hxy ▸ abs_le_mul_domainInradius_of_lipschitzOn hΩ_open hΩ_bdd hu_lip hu_zero hx⟩
    have hsup_pos : 0 < sSup ((fun x ↦ |u x|) '' Ω) :=
      (abs_pos.mpr hux₀).trans_le (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
    rw [le_div_iff₀ hsup_pos]
    exact infinityFirstEigenvalue_mul_sSup_le_of_lipschitzOn hΩ_open hΩ_ne hΩ_bdd hu_lip hu_zero
  exact le_antisymm (le_csInf ⟨_, hmem_self⟩ hlower) (csInf_le ⟨_, hlower⟩ hmem_self)

/-- The inradius of the open unit ball $B(0, 1)$ in a nontrivial real normed space is $1$. -/
theorem domainInradius_unitBall [Nontrivial E] :
    domainInradius (ball (0 : E) 1) = 1 :=
  domainInradius_ball (0 : E) zero_lt_one

/-- The first $\infty$-eigenvalue of the open unit ball $B(0, 1)$ is $1$. -/
theorem infinityFirstEigenvalue_unitBall [Nontrivial E] :
    infinityFirstEigenvalue (ball (0 : E) 1) = 1 := by
  rw [infinityFirstEigenvalue_ball (0 : E) zero_lt_one, inv_one]

/-- The maximum-distance set of the open unit ball $B(0, 1)$ is $\{0\}$. -/
theorem maxDistSet_unitBall [Nontrivial E] :
    maxDistSet (ball (0 : E) 1) = {0} := by
  ext x
  simp only [mem_maxDistSet_iff, mem_ball_zero_iff, domainInradius_unitBall, mem_singleton_iff]
  constructor
  · rintro ⟨hx, hdist⟩
    rw [Metric.boundaryDist_unitBall hx] at hdist
    exact norm_eq_zero.mp (by linarith)
  · rintro rfl
    refine ⟨by simp, ?_⟩
    rw [Metric.boundaryDist_unitBall (x := (0 : E)) (by simp)]
    simp

end DomainInradiusNormed

section UnitBallRidge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

/-- On an open unit ball $B(0, 1)$ in a nontrivial real inner product space, the ridge set
consists solely of the origin $\{0\}$. -/
theorem ridgeSet_unitBall : ridgeSet (ball (0 : E) 1) = {0} := by
  ext x
  simp only [mem_ridgeSet_iff, mem_ball_zero_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hx, hndiff⟩
    by_contra hx0
    apply hndiff
    have hev : Metric.boundaryDist (ball (0 : E) 1) =ᶠ[𝓝 x] fun y ↦ 1 - ‖y‖ := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
      exact Metric.boundaryDist_unitBall (mem_ball_zero_iff.mp hy)
    exact ((differentiableAt_const (1 : ℝ)).sub
      (hasFDerivAt_norm_of_ne hx0).differentiableAt).congr_of_eventuallyEq hev
  · rintro rfl
    refine ⟨by simp, fun hdiff ↦ ?_⟩
    have hmax : IsLocalMax (Metric.boundaryDist (ball (0 : E) 1)) 0 := by
      refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
        fun y hy ↦ ?_
      rw [Metric.boundaryDist_unitBall (mem_ball_zero_iff.mp hy),
        Metric.boundaryDist_unitBall (x := (0 : E)) (by simp), norm_zero]
      linarith [norm_nonneg y]
    have hfderiv0 : fderiv ℝ (Metric.boundaryDist (ball (0 : E) 1)) 0 = 0 := hmax.fderiv_eq_zero
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    set v : E := ‖w‖⁻¹ • w
    have hv : ‖v‖ = 1 := by simp [v, norm_smul, norm_ne_zero_iff.mpr hw]
    have hline : HasDerivAt (Metric.boundaryDist (ball (0 : E) 1) ∘ fun t : ℝ ↦ t • v) 0 0 := by
      have hγ : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
        simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
      have hfd : HasFDerivAt (Metric.boundaryDist (ball (0 : E) 1))
          (fderiv ℝ (Metric.boundaryDist (ball (0 : E) 1)) 0) ((0 : ℝ) • v) := by
        simpa only [zero_smul] using hdiff.hasFDerivAt
      simpa only [hfderiv0, zero_apply] using hfd.comp_hasDerivAt (0 : ℝ) hγ
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (Metric.boundaryDist (ball (0 : E) 1) (t • v) -
        Metric.boundaryDist (ball (0 : E) 1) ((0 : ℝ) • v))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_apply, zero_add] using hline.tendsto_slope_zero_right
    have hev_neg : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t⁻¹ • (Metric.boundaryDist (ball (0 : E) 1) (t • v) -
          Metric.boundaryDist (ball (0 : E) 1) ((0 : ℝ) • v)) = -1 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      have hnt : ‖t • v‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le, hv, mul_one]
      rw [Metric.boundaryDist_unitBall (hnt.trans_lt ht1), zero_smul,
        Metric.boundaryDist_unitBall (x := (0 : E)) (by simp), norm_zero, sub_zero, hnt,
        smul_eq_mul]
      field_simp [ht0.ne']
      ring
    have hlim : (-1 : ℝ) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr' (hev_neg.mono fun _ h ↦ h.symm)) hslope
    norm_num at hlim

/-- For the open unit ball $B(0, 1)$ in a nontrivial real inner product space, the ridge set and
the maximum-distance set coincide (both equal $\{0\}$). -/
theorem ridgeSet_eq_maxDistSet_unitBall :
    ridgeSet (ball (0 : E) 1) = maxDistSet (ball (0 : E) 1) := by
  rw [ridgeSet_unitBall, maxDistSet_unitBall]

end UnitBallRidge

/-! ### Boundary distance as a canonical element of `W^{1,p}_0(Ω, m)` -/

section BoundaryDistSobolev

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
  {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma memLp_boundaryDist (hΩ : IsBounded (Ω : Set E)) (q : ℝ≥0∞) :
    MemLp (Metric.boundaryDist (Ω : Set E)) q (m.restrict Ω) := by
  have : IsFiniteMeasure (m.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  refine MemLp.of_bound (Metric.continuous_boundaryDist _).aestronglyMeasurable
    (domainInradius (Ω : Set E)) ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  rw [Real.norm_of_nonneg (Metric.boundaryDist_nonneg _ x)]
  exact boundaryDist_le_domainInradius hΩ hx

omit [MeasurableSpace E] [BorelSpace E] in
private lemma norm_gradient_boundaryDist_le_one (x : E) :
    ‖∇ (Metric.boundaryDist (Ω : Set E)) x‖ ≤ 1 := by
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  exact norm_fderiv_le_of_lipschitz ℝ (Metric.lipschitzWith_one_boundaryDist (Ω : Set E))

private lemma memLp_gradient_boundaryDist (hΩ : IsBounded (Ω : Set E)) (q : ℝ≥0∞) :
    MemLp (∇ (Metric.boundaryDist (Ω : Set E))) q (m.restrict Ω) := by
  have : IsFiniteMeasure (m.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  exact MemLp.of_bound (TauCeti.measurable_gradient _).aestronglyMeasurable 1
    (Eventually.of_forall norm_gradient_boundaryDist_le_one)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma ae_neBot_restrict_open (hΩ_ne : (Ω : Set E).Nonempty) :
    NeBot (ae (m.restrict (Ω : Set E))) := by
  refine ae_neBot.mpr fun hmr ↦ ?_
  have hmΩ : m (Ω : Set E) = 0 := by
    simpa only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] using
      congrArg (fun μ : Measure E ↦ μ univ) hmr
  exact (Ω.isOpen.measure_pos m hΩ_ne).ne' hmΩ

private def boundaryDistW1p (hΩ : IsBounded (Ω : Set E)) : W1p m Ω p :=
  let hd := memLp_boundaryDist (m := m) (Ω := Ω) hΩ p
  let hg := memLp_gradient_boundaryDist (m := m) (Ω := Ω) hΩ p
  have hweak_fd : HasWeakFDerivOn m Ω (Metric.boundaryDist (Ω : Set E))
      (fderiv ℝ (Metric.boundaryDist (Ω : Set E))) :=
    ((Metric.lipschitzWith_one_boundaryDist (Ω : Set E)).locallyLipschitz.locallyLipschitzOn
      (s := (Ω : Set E))).hasWeakFDerivOn_fderiv
  have hweak_lp : HasWeakFDerivOn m Ω (hd.toLp (Metric.boundaryDist (Ω : Set E)))
      (fun x ↦ innerSL ℝ (hg.toLp (∇ (Metric.boundaryDist (Ω : Set E))) x)) := by
    refine (hweak_fd.congr_ae hd.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    ext v
    rw [hx, innerSL_apply_apply, ← toDual_apply_apply, toDual_gradient]
  W1p.mk (hd.toLp (Metric.boundaryDist (Ω : Set E)))
    (hg.toLp (∇ (Metric.boundaryDist (Ω : Set E)))) hweak_lp

/-- The boundary distance function $\delta_\Omega$ as a canonical element of the zero-trace
Sobolev space $W^{1,p}_0(\Omega, m)$ for any bounded open set $\Omega$ and $1 \le p < \infty$. -/
def boundaryDistW1p0 (hp : p ≠ ∞) (hΩ : IsBounded (Ω : Set E)) : W1p0 m Ω p :=
  ⟨boundaryDistW1p (m := m) (Ω := Ω) (p := p) hΩ,
    W1p.mem_w1p0Submodule_of_continuousOn_closure hp hΩ
      (Metric.continuous_boundaryDist _).continuousOn
      (fun x hx ↦ Metric.boundaryDist_eq_zero_of_notMem (by
        simpa only [Ω.isOpen.interior_eq] using hx.2))
      (by
        rw [boundaryDistW1p, W1p.value_mk]
        exact (memLp_boundaryDist (m := m) (Ω := Ω) hΩ p).coeFn_toLp)⟩

/-- The Sobolev value component of `boundaryDistW1p0` agrees $m$-a.e. on $\Omega$ with
`Metric.boundaryDist Ω`. -/
theorem value_boundaryDistW1p0_ae (hp : p ≠ ∞) (hΩ : IsBounded (Ω : Set E)) :
    W1p.value (boundaryDistW1p0 (m := m) (Ω := Ω) (p := p) hp hΩ : W1p m Ω p)
      =ᵐ[m.restrict Ω] Metric.boundaryDist (Ω : Set E) := by
  change W1p.value (boundaryDistW1p (m := m) (Ω := Ω) (p := p) hΩ) =ᵐ[m.restrict Ω] _
  rw [boundaryDistW1p, W1p.value_mk]
  exact (memLp_boundaryDist (m := m) (Ω := Ω) hΩ p).coeFn_toLp

/-- The weak gradient of `boundaryDistW1p0` agrees $m$-a.e. on $\Omega$ with the classical
gradient $\nabla \delta_\Omega$. -/
theorem gradient_boundaryDistW1p0_ae (hp : p ≠ ∞) (hΩ : IsBounded (Ω : Set E)) :
    W1p.gradient (boundaryDistW1p0 (m := m) (Ω := Ω) (p := p) hp hΩ : W1p m Ω p)
      =ᵐ[m.restrict Ω] ∇ (Metric.boundaryDist (Ω : Set E)) := by
  change W1p.gradient (boundaryDistW1p (m := m) (Ω := Ω) (p := p) hΩ) =ᵐ[m.restrict Ω] _
  rw [boundaryDistW1p, W1p.gradient_mk]
  exact (memLp_gradient_boundaryDist (m := m) (Ω := Ω) hΩ p).coeFn_toLp

/-- Pointwise $m$-a.e. gradient bound $\|\nabla \delta_\Omega(x)\| \le 1$ on $\Omega$. -/
theorem norm_gradient_boundaryDistW1p0_ae_le_one (hp : p ≠ ∞) (hΩ : IsBounded (Ω : Set E)) :
    ∀ᵐ x ∂m.restrict Ω,
      ‖W1p.gradient (boundaryDistW1p0 (m := m) (Ω := Ω) (p := p) hp hΩ : W1p m Ω p) x‖ ≤ 1 := by
  filter_upwards [gradient_boundaryDistW1p0_ae (m := m) (Ω := Ω) (p := p) hp hΩ] with x hx
  rw [hx]
  exact norm_gradient_boundaryDist_le_one x

/-- Integrated $p$-Dirichlet energy bound $\int_\Omega \|\nabla \delta_\Omega\|^p \, dm \le
m(\Omega)$ for $1 \le p < \infty$. -/
theorem integral_norm_gradient_boundaryDistW1p0_rpow_le (hp : p ≠ ∞)
    (hΩ : IsBounded (Ω : Set E)) :
    ∫ x in Ω,
        ‖W1p.gradient (boundaryDistW1p0 (m := m) (Ω := Ω) (p := p) hp hΩ : W1p m Ω p) x‖ ^ p.toReal
        ∂m ≤ m.real (Ω : Set E) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have : IsFiniteMeasure (m.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hint : Integrable
      (fun x ↦ ‖W1p.gradient (boundaryDistW1p0 (m := m) (Ω := Ω) (p := p) hp hΩ : W1p m Ω p) x‖ ^
        p.toReal) (m.restrict Ω) :=
    (Lp.memLp _).integrable_norm_rpow hp0 hp
  calc ∫ x in Ω,
        ‖W1p.gradient (boundaryDistW1p0 (m := m) (Ω := Ω) (p := p) hp hΩ : W1p m Ω p) x‖ ^ p.toReal
        ∂m
      ≤ ∫ _ in Ω, (1 : ℝ) ∂m := by
        refine integral_mono_ae hint (integrable_const (1 : ℝ)) ?_
        filter_upwards [norm_gradient_boundaryDistW1p0_ae_le_one (m := m) (Ω := Ω) (p := p)
          hp hΩ] with x hx
        simpa only [Real.one_rpow] using
          Real.rpow_le_rpow (norm_nonneg _) hx ENNReal.toReal_nonneg
    _ = m.real (Ω : Set E) := by simp [Measure.real_def]

/-- Gradient $L^p$-norm bound $\|\nabla \delta_\Omega\|_{L^p(\Omega)} \le m(\Omega)^{1/p}$ for
$1 \le p < \infty$. -/
theorem norm_gradient_boundaryDistW1p0_le (hp : p ≠ ∞) (hΩ : IsBounded (Ω : Set E)) :
    ‖W1p.gradient (boundaryDistW1p0 (m := m) (Ω := Ω) (p := p) hp hΩ : W1p m Ω p)‖ ≤
      (m.real (Ω : Set E)) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set g := W1p.gradient (boundaryDistW1p0 (m := m) (Ω := Ω) (p := p) hp hΩ : W1p m Ω p)
  have hpow : ‖g‖ ^ p.toReal ≤ m.real (Ω : Set E) := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp g]
    exact integral_norm_gradient_boundaryDistW1p0_rpow_le (m := m) (Ω := Ω) (p := p) hp hΩ
  calc ‖g‖ = (‖g‖ ^ p.toReal) ^ (1 / p.toReal) := by
        rw [one_div, Real.rpow_rpow_inv (norm_nonneg g) hp_pos.ne']
    _ ≤ (m.real (Ω : Set E)) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg g) _) hpow (by positivity)

/-- On any bounded nonempty open set $\Omega$ in a nontrivial finite-dimensional real inner product
space, `boundaryDistW1p0` is a nonzero element of $W^{1,p}_0(\Omega, m)$. -/
theorem boundaryDistW1p0_ne_zero [Nontrivial E] (hp : p ≠ ∞) (hΩ_ne : (Ω : Set E).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set E)) :
    boundaryDistW1p0 (m := m) (Ω := Ω) (p := p) hp hΩ_bdd ≠ 0 := by
  intro hzero
  have hval0 :
      W1p.value (boundaryDistW1p0 (m := m) (Ω := Ω) (p := p) hp hΩ_bdd : W1p m Ω p) = 0 := by
    rw [hzero, ZeroMemClass.coe_zero, map_zero]
  have hae0 : ∀ᵐ x ∂m.restrict Ω, Metric.boundaryDist (Ω : Set E) x = 0 := by
    filter_upwards [value_boundaryDistW1p0_ae (m := m) (Ω := Ω) (p := p) hp hΩ_bdd,
      hval0 ▸ Lp.coeFn_zero ℝ p (m.restrict Ω)] with x h1 h2
    rw [← h1, h2, Pi.zero_apply]
  have hpos : ∀ᵐ x ∂m.restrict Ω, 0 < Metric.boundaryDist (Ω : Set E) x := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact Metric.boundaryDist_pos_of_isOpen Ω.isOpen (compl_nonempty_of_isBounded hΩ_bdd) hx
  have : NeBot (ae (m.restrict (Ω : Set E))) := ae_neBot_restrict_open (m := m) hΩ_ne
  obtain ⟨x, hx0, hxpos⟩ := (hae0.and hpos).exists
  exact hxpos.ne' hx0

end BoundaryDistSobolev

/-! ### Variational `(p, q)`-eigenvalues and upper asymptotic bound -/

section PQEigenvalue

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- The **first variational $(p, q)$-eigenvalue** $\Lambda_{p,q}(\Omega)$ on $W^{1,p}_0(\Omega, m)$,
defined as $\inf \{ \int_\Omega \|\nabla u\|^p \, dm \mid u \in W^{1,p}_0(\Omega, m),\,
\|u\|_{L^q(\Omega)} = 1 \}$. -/
def pqFirstEigenvalue (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] : ℝ :=
  sInf { r : ℝ | ∃ u : W1p0 m Ω p,
    eLpNorm (W1p.value (u : W1p m Ω p)) q (m.restrict Ω) = 1 ∧
    r = ∫ x in Ω, ‖W1p.gradient (u : W1p m Ω p) x‖ ^ p.toReal ∂m }

/-- Definitional unfolding of `pqFirstEigenvalue`. -/
theorem pqFirstEigenvalue_def (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    pqFirstEigenvalue m Ω p q =
      sInf { r : ℝ | ∃ u : W1p0 m Ω p,
        eLpNorm (W1p.value (u : W1p m Ω p)) q (m.restrict Ω) = 1 ∧
        r = ∫ x in Ω, ‖W1p.gradient (u : W1p m Ω p) x‖ ^ p.toReal ∂m } := by
  rfl

/-- The **first Dirichlet $p$-Laplace eigenvalue** $\lambda_{1,p}(\Omega) = \Lambda_{p,p}(\Omega)$
on $W^{1,p}_0(\Omega, m)$. -/
def firstPEigenvalue (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : ℝ :=
  pqFirstEigenvalue m Ω p p

/-- Definitional unfolding of `firstPEigenvalue`. -/
theorem firstPEigenvalue_def (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    firstPEigenvalue m Ω p = pqFirstEigenvalue m Ω p p := by
  rfl

/-- The first $(p, q)$-eigenvalue is nonnegative. -/
theorem pqFirstEigenvalue_nonneg (m : Measure E) [m.IsAddHaarMeasure] (Ω : Opens E) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    0 ≤ pqFirstEigenvalue m Ω p q := by
  rw [pqFirstEigenvalue_def]
  exact Real.sInf_nonneg fun r ⟨u, _, hr⟩ ↦ hr ▸
    integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- **Rayleigh quotient upper bound for $\Lambda_{p,q}(\Omega)$**: for any
$u \in W^{1,p}_0(\Omega, m)$ with $0 < \|u\|_{L^q(\Omega)} < \infty$,
$\Lambda_{p,q}(\Omega) \le (\int_\Omega \|\nabla u\|^p \, dm) / \|u\|_{L^q(\Omega)}^p$. -/
theorem pqFirstEigenvalue_le_of_eLpNorm_ne_zero {m : Measure E} [m.IsAddHaarMeasure]
    {Ω : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p0 m Ω p)
    (hpos : 0 < eLpNorm (W1p.value (u : W1p m Ω p)) q (m.restrict Ω))
    (hfin : eLpNorm (W1p.value (u : W1p m Ω p)) q (m.restrict Ω) < ∞) :
    pqFirstEigenvalue m Ω p q ≤
      (∫ x in Ω, ‖W1p.gradient (u : W1p m Ω p) x‖ ^ p.toReal ∂m) /
        (eLpNorm (W1p.value (u : W1p m Ω p)) q (m.restrict Ω)).toReal ^ p.toReal := by
  set c : ℝ := (eLpNorm (W1p.value (u : W1p m Ω p)) q (m.restrict Ω)).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hpos.ne' hfin.ne
  let v : W1p0 m Ω p := c⁻¹ • u
  have hv_val : W1p.value (v : W1p m Ω p) = c⁻¹ • W1p.value (u : W1p m Ω p) := by
    change W1p.value (c⁻¹ • (u : W1p m Ω p)) = _
    rw [map_smul]
  have hv_grad : W1p.gradient (v : W1p m Ω p) = c⁻¹ • W1p.gradient (u : W1p m Ω p) := by
    change W1p.gradient (c⁻¹ • (u : W1p m Ω p)) = _
    rw [map_smul]
  have hv_norm : eLpNorm (W1p.value (v : W1p m Ω p)) q (m.restrict Ω) = 1 := by
    have hsmul_ae : (W1p.value (v : W1p m Ω p) : E → ℝ) =ᵐ[m.restrict Ω]
        c⁻¹ • (W1p.value (u : W1p m Ω p) : E → ℝ) := by
      rw [hv_val]
      exact Lp.coeFn_smul c⁻¹ (W1p.value (u : W1p m Ω p))
    rw [eLpNorm_congr_ae hsmul_ae, eLpNorm_const_smul,
      Real.eNorm_eq_ofReal (inv_nonneg.mpr hc_pos.le), ← ENNReal.ofReal_toReal hfin.ne,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
      ENNReal.ofReal_one]
  have hv_int :
      ∫ x in Ω, ‖W1p.gradient (v : W1p m Ω p) x‖ ^ p.toReal ∂m =
        (∫ x in Ω, ‖W1p.gradient (u : W1p m Ω p) x‖ ^ p.toReal ∂m) / c ^ p.toReal := by
    have hgrad_ae : ∀ᵐ x ∂m.restrict Ω,
        ‖W1p.gradient (v : W1p m Ω p) x‖ ^ p.toReal =
          (c⁻¹) ^ p.toReal * ‖W1p.gradient (u : W1p m Ω p) x‖ ^ p.toReal := by
      filter_upwards [hv_grad ▸ Lp.coeFn_smul c⁻¹ (W1p.gradient (u : W1p m Ω p))] with x hx
      rw [hx, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
        Real.mul_rpow (inv_nonneg.mpr hc_pos.le) (norm_nonneg _)]
    rw [integral_congr_ae hgrad_ae, integral_const_mul, Real.inv_rpow hc_pos.le, inv_mul_eq_div]
  rw [pqFirstEigenvalue_def]
  refine csInf_le ⟨0, fun r ⟨w, _, hr⟩ ↦ hr ▸ integral_nonneg fun _ ↦
      Real.rpow_nonneg (norm_nonneg _) _⟩ ⟨v, hv_norm, hv_int.symm⟩

/-- **Boundary-distance test upper bound**: for any bounded nonempty open set $\Omega$,
$1 \le p < \infty$, and $q \neq 0$,
$\Lambda_{p,q}(\Omega)^{1/p} \le m(\Omega)^{1/p} / \|\delta_\Omega\|_{L^q(\Omega)}$. -/
theorem pqFirstEigenvalue_rpow_le_boundaryDist [Nontrivial E] {m : Measure E}
    [m.IsAddHaarMeasure] {Ω : Opens E} (hΩ_ne : (Ω : Set E).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set E)) {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hq0 : q ≠ 0) :
    pqFirstEigenvalue m Ω p q ^ (1 / p.toReal) ≤
      (m.real (Ω : Set E)) ^ (1 / p.toReal) /
        (eLpNorm (Metric.boundaryDist (Ω : Set E)) q (m.restrict Ω)).toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set u := boundaryDistW1p0 (m := m) (Ω := Ω) (p := p) hp hΩ_bdd
  have hu_eLp : eLpNorm (W1p.value (u : W1p m Ω p)) q (m.restrict Ω) =
      eLpNorm (Metric.boundaryDist (Ω : Set E)) q (m.restrict Ω) :=
    eLpNorm_congr_ae (value_boundaryDistW1p0_ae (m := m) (Ω := Ω) (p := p) hp hΩ_bdd)
  have hfin : eLpNorm (Metric.boundaryDist (Ω : Set E)) q (m.restrict Ω) < ∞ :=
    (memLp_boundaryDist (m := m) (Ω := Ω) hΩ_bdd q).eLpNorm_lt_top
  have hpos : 0 < eLpNorm (Metric.boundaryDist (Ω : Set E)) q (m.restrict Ω) := by
    rw [pos_iff_ne_zero]
    intro hzero
    have hae0 : Metric.boundaryDist (Ω : Set E) =ᵐ[m.restrict Ω] 0 :=
      (eLpNorm_eq_zero_iff hq0).mp hzero
    have hpos_ae : ∀ᵐ x ∂m.restrict Ω, 0 < Metric.boundaryDist (Ω : Set E) x := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      exact Metric.boundaryDist_pos_of_isOpen Ω.isOpen (compl_nonempty_of_isBounded hΩ_bdd) hx
    have : NeBot (ae (m.restrict (Ω : Set E))) := ae_neBot_restrict_open (m := m) hΩ_ne
    obtain ⟨x, hx0, hxpos⟩ := (hae0.and hpos_ae).exists
    exact hxpos.ne' hx0
  have hd_pos : 0 < (eLpNorm (Metric.boundaryDist (Ω : Set E)) q (m.restrict Ω)).toReal :=
    ENNReal.toReal_pos hpos.ne' hfin.ne
  have hlam : pqFirstEigenvalue m Ω p q ≤
      m.real (Ω : Set E) /
        (eLpNorm (Metric.boundaryDist (Ω : Set E)) q (m.restrict Ω)).toReal ^ p.toReal := by
    have h1 := pqFirstEigenvalue_le_of_eLpNorm_ne_zero u (hu_eLp ▸ hpos) (hu_eLp ▸ hfin)
    rw [hu_eLp] at h1
    exact h1.trans (div_le_div_of_nonneg_right
      (integral_norm_gradient_boundaryDistW1p0_rpow_le (m := m) (Ω := Ω) (p := p) hp hΩ_bdd)
      (Real.rpow_nonneg hd_pos.le _))
  calc pqFirstEigenvalue m Ω p q ^ (1 / p.toReal)
      ≤ (m.real (Ω : Set E) /
          (eLpNorm (Metric.boundaryDist (Ω : Set E)) q (m.restrict Ω)).toReal ^ p.toReal) ^
          (1 / p.toReal) :=
        Real.rpow_le_rpow (pqFirstEigenvalue_nonneg m Ω p q) hlam (by positivity)
    _ = (m.real (Ω : Set E)) ^ (1 / p.toReal) /
          ((eLpNorm (Metric.boundaryDist (Ω : Set E)) q (m.restrict Ω)).toReal ^ p.toReal) ^
            (1 / p.toReal) :=
        Real.div_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg hd_pos.le _) _
    _ = (m.real (Ω : Set E)) ^ (1 / p.toReal) /
          (eLpNorm (Metric.boundaryDist (Ω : Set E)) q (m.restrict Ω)).toReal := by
        rw [one_div, Real.rpow_rpow_inv hd_pos.le hp_pos.ne']

private lemma exists_pos_lt_of_continuousAt_zero {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hf : ContinuousAt f 0) (h0 : f 0 < b) :
    ∃ t : ℝ, 0 < t ∧ t < a ∧ f t < b := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp (hf.eventually (Iio_mem_nhds h0))
  refine ⟨min (r / 2) (a / 2), lt_min (half_pos hr_pos) (half_pos ha),
    (min_le_right _ _).trans_lt (half_lt_self ha), hr ?_⟩
  rw [dist_zero_right, Real.norm_of_nonneg (lt_min (half_pos hr_pos) (half_pos ha)).le]
  exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)

/-- **Asymptotic upper bound for $(p, q)$-eigenvalues**: for any bounded nonempty open set
$\Omega$ in a nontrivial finite-dimensional real inner product space,
$\Lambda_{p,q}(\Omega)^{1/p} \le \lambda_{1,\infty}(\Omega) + \varepsilon$ whenever $p, q$ are
sufficiently large finite exponents. -/
theorem eventually_pqFirstEigenvalue_rpow_le [Nontrivial E] {m : Measure E}
    [m.IsAddHaarMeasure] {Ω : Opens E} (hΩ_ne : (Ω : Set E).Nonempty)
    (hΩ_bdd : IsBounded (Ω : Set E)) :
    ∀ ε > 0, ∃ M : ℝ, ∀ p q : ℝ≥0∞, [Fact (1 ≤ p)] → p ≠ ∞ → q ≠ ∞ →
      M ≤ p.toReal → M ≤ q.toReal →
      pqFirstEigenvalue m Ω p q ^ (1 / p.toReal) ≤
        infinityFirstEigenvalue (Ω : Set E) + ε := by
  intro ε hε
  set R : ℝ := domainInradius (Ω : Set E)
  have hR_pos : 0 < R := domainInradius_pos Ω.isOpen hΩ_ne hΩ_bdd
  obtain ⟨x₀, _, hx₀_eq⟩ := exists_boundaryDist_eq_domainInradius Ω.isOpen hΩ_ne hΩ_bdd
  have hcont_inv : ContinuousAt (fun t : ℝ ↦ (R - t)⁻¹) 0 :=
    (continuousAt_const.sub continuousAt_id).inv₀ (by change R - 0 ≠ 0; simpa using hR_pos.ne')
  obtain ⟨δ, hδ_pos, hδ_lt_R, hδ_inv⟩ := exists_pos_lt_of_continuousAt_zero hR_pos hcont_inv
    (by simpa only [sub_zero] using lt_add_of_pos_right R⁻¹ hε)
  set B : Set E := ball x₀ δ
  have hB_lower : ∀ x ∈ B, R - δ ≤ Metric.boundaryDist (Ω : Set E) x := by
    intro x hx
    have hlip : Metric.boundaryDist (Ω : Set E) x₀ - Metric.boundaryDist (Ω : Set E) x ≤
        dist x₀ x :=
      (le_abs_self _).trans (Metric.abs_boundaryDist_sub_le (Ω : Set E) x₀ x)
    have hdist : dist x₀ x < δ := by simpa only [dist_comm] using mem_ball.mp hx
    linarith
  have hB_sub : B ⊆ (Ω : Set E) := fun x hx ↦
    (Metric.boundaryDist_pos_iff_of_isOpen Ω.isOpen (compl_nonempty_of_isBounded hΩ_bdd)).mp
      ((sub_pos.mpr hδ_lt_R).trans_le (hB_lower x hx))
  have hmΩ_pos : 0 < m.real (Ω : Set E) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos m hΩ_ne).ne' hΩ_bdd.measure_lt_top.ne
  have hmB_pos : 0 < m.real B :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos m (nonempty_ball.mpr hδ_pos)).ne'
      (isBounded_ball.measure_lt_top).ne
  have htend_one : ∀ a : ℝ, 0 < a → Tendsto (fun t : ℝ ↦ a ^ (1 / t)) atTop (𝓝 1) := fun a ha ↦ by
    have hrpow : Tendsto (fun u : ℝ ↦ a ^ u) (𝓝 0) (𝓝 1) := by
      simpa only [Real.rpow_zero] using (Real.continuousAt_const_rpow (b := (0 : ℝ)) ha.ne').tendsto
    exact hrpow.comp (tendsto_const_nhds.div_atTop tendsto_id)
  have hRδ_pos : 0 < R - δ := sub_pos.mpr hδ_lt_R
  have hcont_frac : ContinuousAt (fun η : ℝ ↦ (1 + η) / ((R - δ) * (1 - η))) 0 :=
    (continuousAt_const.add continuousAt_id).div
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
      (by change (R - δ) * (1 - 0) ≠ 0; simpa using hRδ_pos.ne')
  obtain ⟨η, hη_pos, hη_lt1, hη_lt⟩ := exists_pos_lt_of_continuousAt_zero zero_lt_one hcont_frac
    (by simpa using hδ_inv)
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
    ((htend_one (m.real (Ω : Set E)) hmΩ_pos).eventually
      (Iio_mem_nhds (lt_add_of_pos_right 1 hη_pos)))
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp
    ((htend_one (m.real B) hmB_pos).eventually (Ioi_mem_nhds (sub_lt_self 1 hη_pos)))
  refine ⟨max (max M₁ M₂) 1, fun p q _ hp hq hpM hqM ↦ ?_⟩
  have hq0 : q ≠ 0 := by
    intro hq_zero
    have hq_ge1 : 1 ≤ q.toReal := (le_max_right _ _).trans hqM
    rw [hq_zero, ENNReal.toReal_zero] at hq_ge1; linarith
  have hmΩ_upper : (m.real (Ω : Set E)) ^ (1 / p.toReal) ≤ 1 + η :=
    (hM₁ p.toReal (((le_max_left M₁ M₂).trans (le_max_left _ _)).trans hpM)).le
  have hmB_lower : 1 - η ≤ (m.real B) ^ (1 / q.toReal) :=
    (hM₂ q.toReal (((le_max_right M₁ M₂).trans (le_max_left _ _)).trans hqM)).le
  have heLp_lower :
      (R - δ) * (m.real B) ^ (1 / q.toReal) ≤
        (eLpNorm (Metric.boundaryDist (Ω : Set E)) q (m.restrict Ω)).toReal := by
    have hmono1 : eLpNorm (fun _ : E ↦ R - δ) q (m.restrict B) ≤
        eLpNorm (Metric.boundaryDist (Ω : Set E)) q (m.restrict B) := by
      refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      rw [Real.norm_of_nonneg hRδ_pos.le, Real.norm_of_nonneg (Metric.boundaryDist_nonneg _ x)]
      exact hB_lower x hx
    have hmono2 : eLpNorm (Metric.boundaryDist (Ω : Set E)) q (m.restrict B) ≤
        eLpNorm (Metric.boundaryDist (Ω : Set E)) q (m.restrict Ω) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono hB_sub le_rfl)
    have hconst : eLpNorm (fun _ : E ↦ R - δ) q (m.restrict B) =
        ENNReal.ofReal (R - δ) * (m B) ^ (1 / q.toReal) := by
      rw [eLpNorm_const' (R - δ) hq0 hq, Measure.restrict_apply_univ,
        Real.eNorm_eq_ofReal hRδ_pos.le]
    have hfinΩ : eLpNorm (Metric.boundaryDist (Ω : Set E)) q (m.restrict Ω) ≠ ∞ :=
      (memLp_boundaryDist (m := m) (Ω := Ω) hΩ_bdd q).eLpNorm_lt_top.ne
    have htoReal := ENNReal.toReal_mono hfinΩ (hconst ▸ hmono1.trans hmono2)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hRδ_pos.le,
      ← ENNReal.toReal_rpow, ← Measure.real_def] at htoReal
  have hden_pos : 0 < (R - δ) * (1 - η) := mul_pos hRδ_pos (sub_pos.mpr hη_lt1)
  have hden_le : (R - δ) * (1 - η) ≤
      (eLpNorm (Metric.boundaryDist (Ω : Set E)) q (m.restrict Ω)).toReal :=
    (mul_le_mul_of_nonneg_left hmB_lower hRδ_pos.le).trans heLp_lower
  calc pqFirstEigenvalue m Ω p q ^ (1 / p.toReal)
      ≤ (m.real (Ω : Set E)) ^ (1 / p.toReal) /
          (eLpNorm (Metric.boundaryDist (Ω : Set E)) q (m.restrict Ω)).toReal :=
        pqFirstEigenvalue_rpow_le_boundaryDist hΩ_ne hΩ_bdd hp hq0
    _ ≤ (1 + η) / ((R - δ) * (1 - η)) :=
        div_le_div₀ (by positivity) hmΩ_upper hden_pos hden_le
    _ ≤ infinityFirstEigenvalue (Ω : Set E) + ε := by
        rw [infinityFirstEigenvalue_def]; exact hη_lt.le

end PQEigenvalue

end TauCeti.PDE
