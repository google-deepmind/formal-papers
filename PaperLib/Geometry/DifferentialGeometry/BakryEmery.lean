module

public import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Smooth Metric Measure Spaces, Drift Laplacians, and the Bakry–Émery Ricci Tensor

On a smooth Riemannian manifold $(M, g)$ equipped with a potential function $f: M \to \mathbb{R}$
and weighted volume density $e^{-f}\,dV_g$, this module develops the differential and integral
calculus of the weighted divergence
$\mathrm{div}_f X = \mathrm{div}\,X - \langle \nabla f, X\rangle$, the drift (Witten / Bakry–Émery)
Laplacian $\Delta_f u = \Delta u - \langle \nabla f, \nabla u\rangle$, the $\infty$-Bakry–Émery
Ricci tensor $\mathrm{Ric}_f = \mathrm{Ric} + \mathrm{Hess}\,f$, and the synthetic $m$-dimensional
Bakry–Émery tensor $\mathrm{Ric}_f^m = \mathrm{Ric}_f - \frac{1}{m}\,df \otimes df$.

Gradient Ricci solitons, Hamilton's conservation law, and compact steady/expanding rigidity are
developed in `PaperLib.Geometry.DifferentialGeometry.RicciSoliton`.

## Main declarations

- `TauCeti.Manifold.weightedDivergence`, `TauCeti.Manifold.weightedLaplacian`:
  weighted divergence $\mathrm{div}_f X$ and drift Laplacian $\Delta_f u = \mathrm{div}_f(\nabla u)$
  on a Riemannian manifold.
- `TauCeti.Manifold.bakryEmeryRicci`, `TauCeti.Manifold.bakryEmeryRicciDim`:
  the Bakry–Émery Ricci bilinear form $\mathrm{Ric}_f = \mathrm{Ric} + \mathrm{Hess}\,f$ and its
  $m$-dimensional synthetic counterpart $\mathrm{Ric}_f^m = \mathrm{Ric}_f - m^{-1}\,df \otimes df$.
- `TauCeti.Manifold.divergence_exp_neg_smul`, `TauCeti.Manifold.weightedLaplacian_mul`,
  `TauCeti.Manifold.weightedLaplacian_comp`: exponential density identity
  $\mathrm{div}(e^{-f} X) = e^{-f}\,\mathrm{div}_f X$, Leibniz rule, and scalar chain rule for
  $\Delta_f$.
- `TauCeti.Manifold.integral_weightedDivergence_eq_zero`,
  `TauCeti.Manifold.integral_mul_weightedLaplacian`,
  `TauCeti.Manifold.integral_mul_weightedLaplacian_of_hasCompactSupport_left`,
  `TauCeti.Manifold.integral_mul_weightedLaplacian_of_compactSpace`,
  `TauCeti.Manifold.integral_mul_weightedLaplacian_right_eq_left`,
  `TauCeti.Manifold.integral_mul_weightedLaplacian_right_eq_left_of_compactSpace`,
  `TauCeti.Manifold.weightedLaplacian_eq_zero_iff`: weighted divergence theorem, weighted Green's
  first and second identities against $e^{-f}\,dV_g$, and Liouville / harmonic rigidity on closed
  connected manifolds.
- `TauCeti.Manifold.weightedLaplacian_norm_sq_mgradient`,
  `TauCeti.Manifold.weightedLaplacian_sq_div_add_bakryEmeryRicciDim_le`,
  `TauCeti.Manifold.bakryEmeryRicciDim_le_weightedLaplacian_norm_sq_mgradient`: pointwise weighted
  Bochner formula $\frac{1}{2}\Delta_f|\nabla u|^2 = |\mathrm{Hess}\,u|^2 +
  \langle \nabla u, \nabla\Delta_f u\rangle + \mathrm{Ric}_f(\nabla u, \nabla u)$ and the
  $m$-Bakry–Émery curvature-dimension inequality.

## Source correspondence

-
  `TauCeti.Manifold.weightedDivergence`,
  `TauCeti.Manifold.weightedLaplacian`,
  `TauCeti.Manifold.bakryEmeryRicci`,
  `TauCeti.Manifold.bakryEmeryRicciDim`,
  `TauCeti.Manifold.weightedLaplacian_norm_sq_mgradient`
-
  `TauCeti.Manifold.weightedDivergence`,
  `TauCeti.Manifold.weightedDivergence_def`,
  `TauCeti.Manifold.weightedDivergence_eq_sub_mvfderiv`,
  `TauCeti.Manifold.weightedDivergence_zero_right`,
  `TauCeti.Manifold.weightedDivergence_const_left`,
  `TauCeti.Manifold.weightedDivergence_zero_left`,
  `TauCeti.Manifold.weightedLaplacian`,
  `TauCeti.Manifold.weightedLaplacian_def`,
  `TauCeti.Manifold.weightedLaplacian_eq_weightedDivergence_mgradient`,
  `TauCeti.Manifold.weightedLaplacian_const_right`,
  `TauCeti.Manifold.weightedLaplacian_zero_right`,
  `TauCeti.Manifold.weightedLaplacian_const_left`,
  `TauCeti.Manifold.weightedLaplacian_zero_left`,
  `TauCeti.Manifold.bakryEmeryRicci`,
  `TauCeti.Manifold.bakryEmeryRicci_def`,
  `TauCeti.Manifold.bakryEmeryRicci_apply`,
  `TauCeti.Manifold.bakryEmeryRicci_comm`,
  `TauCeti.Manifold.bakryEmeryRicci_const`,
  `TauCeti.Manifold.bakryEmeryRicci_zero`,
  `TauCeti.Manifold.bakryEmeryRicciDim`,
  `TauCeti.Manifold.bakryEmeryRicciDim_def`,
  `TauCeti.Manifold.bakryEmeryRicciDim_apply`,
  `TauCeti.Manifold.bakryEmeryRicciDim_comm`,
  `TauCeti.Manifold.bakryEmeryRicciDim_const`,
  `TauCeti.Manifold.bakryEmeryRicciDim_le_bakryEmeryRicci`
-
  `TauCeti.Manifold.weightedDivergence_add_right`,
  `TauCeti.Manifold.weightedDivergence_smul_right`,
  `TauCeti.Manifold.weightedDivergence_smul_function`,
  `TauCeti.Manifold.divergence_exp_neg_smul`,
  `TauCeti.Manifold.divergence_exp_neg_smul_mgradient`,
  `TauCeti.Manifold.weightedLaplacian_add`,
  `TauCeti.Manifold.weightedLaplacian_smul`,
  `TauCeti.Manifold.weightedLaplacian_neg`,
  `TauCeti.Manifold.weightedLaplacian_sub`,
  `TauCeti.Manifold.weightedLaplacian_mul`,
  `TauCeti.Manifold.weightedLaplacian_comp_of_contDiffOn`,
  `TauCeti.Manifold.weightedLaplacian_comp`,
  `TauCeti.Manifold.contMDiff_weightedLaplacian`,
  `TauCeti.Manifold.continuous_weightedLaplacian`,
  `TauCeti.Manifold.integral_weightedDivergence_eq_zero`,
  `TauCeti.Manifold.integral_weightedDivergence_eq_zero_of_compactSpace`,
  `TauCeti.Manifold.integral_weightedLaplacian_eq_zero`,
  `TauCeti.Manifold.integral_weightedLaplacian_eq_zero_of_compactSpace`,
  `TauCeti.Manifold.integral_mul_weightedLaplacian`,
  `TauCeti.Manifold.integral_mul_weightedLaplacian_right_eq_left`,
  `TauCeti.Manifold.weightedLaplacian_eq_zero_iff`
-
  `TauCeti.Manifold.weightedLaplacian_norm_sq_mgradient`,
  `TauCeti.Manifold.weightedLaplacian_sq_div_add_bakryEmeryRicciDim_le`,
  `TauCeti.Manifold.bakryEmeryRicciDim_le_weightedLaplacian_norm_sq_mgradient`

## References

* Valter Borges, *Rigidity of bach-flat gradient schouten solitons*, arXiv:2103.12796 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle MeasureTheory
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Weighted divergence, drift Laplacian, and Bakry–Émery Ricci tensors -/

section DriftOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- The **weighted divergence** $\mathrm{div}_f X = \mathrm{div}\,X - \langle \nabla f, X\rangle$
of a vector field $X$ on a Riemannian manifold $(M, g)$ with potential $f : M \to \mathbb{R}$. -/
def weightedDivergence (f : M → ℝ) (X : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  divergence I X x - inner ℝ (mgradient I f x) (X x)

/-- Definitional unfolding of `TauCeti.Manifold.weightedDivergence`. -/
theorem weightedDivergence_def (f : M → ℝ) (X : (x : M) → TangentSpace I x) (x : M) :
    weightedDivergence I f X x = divergence I X x - inner ℝ (mgradient I f x) (X x) :=
  rfl

/-- The weighted divergence expressed in terms of the differential $df_x(X_x)$:
$\mathrm{div}_f X(x) = \mathrm{div}\,X(x) - df_x(X_x)$. -/
theorem weightedDivergence_eq_sub_mvfderiv (f : M → ℝ) (X : (x : M) → TangentSpace I x) (x : M) :
    weightedDivergence I f X x = divergence I X x - mvfderiv I f x (X x) := by
  rw [weightedDivergence_def, inner_mgradient]

/-- The weighted divergence of the zero vector field vanishes identically. -/
@[simp, grind =]
theorem weightedDivergence_zero_right (f : M → ℝ) (x : M) :
    weightedDivergence I f 0 x = 0 := by
  simp [weightedDivergence_def]

/-- For a constant potential $f(y) = c$, the weighted divergence reduces to the Riemannian
divergence. -/
@[simp]
theorem weightedDivergence_const_left (c : ℝ) (X : (x : M) → TangentSpace I x) (x : M) :
    weightedDivergence I (fun _ : M ↦ c) X x = divergence I X x := by
  simp [weightedDivergence_def]

/-- For zero potential, the weighted divergence reduces to the Riemannian divergence. -/
@[simp, grind =]
theorem weightedDivergence_zero_left (X : (x : M) → TangentSpace I x) (x : M) :
    weightedDivergence I (0 : M → ℝ) X x = divergence I X x :=
  weightedDivergence_const_left I 0 X x

/-- The **drift Laplacian** (or **weighted / Witten / Bakry–Émery Laplacian**)
$\Delta_f u = \Delta u - \langle \nabla f, \nabla u\rangle$ on a Riemannian manifold $(M, g)$ with
potential $f : M \to \mathbb{R}$, following the sign convention
$\Delta = \mathrm{div} \circ \nabla$. -/
def weightedLaplacian (f u : M → ℝ) (x : M) : ℝ :=
  laplaceBeltrami I u x - inner ℝ (mgradient I f x) (mgradient I u x)

/-- Definitional unfolding of `TauCeti.Manifold.weightedLaplacian`. -/
theorem weightedLaplacian_def (f u : M → ℝ) (x : M) :
    weightedLaplacian I f u x =
      laplaceBeltrami I u x - inner ℝ (mgradient I f x) (mgradient I u x) :=
  rfl

/-- The drift Laplacian is the weighted divergence of the Riemannian gradient:
$\Delta_f u = \mathrm{div}_f(\nabla u)$. -/
theorem weightedLaplacian_eq_weightedDivergence_mgradient (f u : M → ℝ) (x : M) :
    weightedLaplacian I f u x = weightedDivergence I f (mgradient I u) x := by
  rw [weightedLaplacian_def, weightedDivergence_def, laplaceBeltrami_def]

/-- The drift Laplacian vanishes on constant functions. -/
@[simp]
theorem weightedLaplacian_const_right (f : M → ℝ) (c : ℝ) (x : M) :
    weightedLaplacian I f (fun _ : M ↦ c) x = 0 := by
  simp [weightedLaplacian_def]

/-- The drift Laplacian vanishes on the zero function. -/
@[simp, grind =]
theorem weightedLaplacian_zero_right (f : M → ℝ) (x : M) :
    weightedLaplacian I f (0 : M → ℝ) x = 0 :=
  weightedLaplacian_const_right I f 0 x

/-- For a constant potential $f(y) = c$, the drift Laplacian reduces to the Laplace–Beltrami
operator. -/
@[simp]
theorem weightedLaplacian_const_left (c : ℝ) (u : M → ℝ) (x : M) :
    weightedLaplacian I (fun _ : M ↦ c) u x = laplaceBeltrami I u x := by
  simp [weightedLaplacian_def]

/-- For zero potential, the drift Laplacian reduces to the Laplace–Beltrami operator. -/
@[simp, grind =]
theorem weightedLaplacian_zero_left (u : M → ℝ) (x : M) :
    weightedLaplacian I (0 : M → ℝ) u x = laplaceBeltrami I u x :=
  weightedLaplacian_const_left I 0 u x

end DriftOperators

section BakryEmeryTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **$\infty$-Bakry–Émery Ricci tensor** $\mathrm{Ric}_f = \mathrm{Ric} + \mathrm{Hess}\,f$
at $x \in M$ as a real bilinear form on $T_x M$. -/
def bakryEmeryRicci (f : M → ℝ) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  (CovariantDerivative.leviCivitaConnection I M).ricciTensor x +
    LinearMap.mk₂ ℝ (hessian I f x) (hessian_add_left I f x) (hessian_smul_left I f x)
      (hessian_add_right I f x) (hessian_smul_right I f x)

/-- Definitional unfolding of `TauCeti.Manifold.bakryEmeryRicci`. -/
theorem bakryEmeryRicci_def (f : M → ℝ) (x : M) :
    bakryEmeryRicci I f x =
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x +
        LinearMap.mk₂ ℝ (hessian I f x) (hessian_add_left I f x) (hessian_smul_left I f x)
          (hessian_add_right I f x) (hessian_smul_right I f x) :=
  rfl

/-- Pointwise evaluation of the Bakry–Émery Ricci tensor:
$\mathrm{Ric}_f(u, v) = \mathrm{Ric}(u, v) + \mathrm{Hess}\,f(u, v)$. -/
@[simp, grind =]
theorem bakryEmeryRicci_apply (f : M → ℝ) (x : M) (u v : TangentSpace I x) :
    bakryEmeryRicci I f x u v =
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v + hessian I f x u v :=
  rfl

variable {I} in
/-- For a potential $f$ that is $C^2$ at $x$, the Bakry–Émery Ricci tensor at $x$ is symmetric:
$\mathrm{Ric}_f(u, v) = \mathrm{Ric}_f(v, u)$. -/
theorem bakryEmeryRicci_comm {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (u v : TangentSpace I x) :
    bakryEmeryRicci I f x u v = bakryEmeryRicci I f x v u := by
  rw [bakryEmeryRicci_apply, bakryEmeryRicci_apply,
    CovariantDerivative.IsMetricCompatible.ricciTensor_comm
      (CovariantDerivative.leviCivitaConnection I M)
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I)
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I) x u v,
    hessian_symm x hf u v]

/-- For a constant potential $f(y) = c$, the Bakry–Émery Ricci tensor coincides with the
Riemannian Ricci tensor. -/
@[simp]
theorem bakryEmeryRicci_const (c : ℝ) (x : M) :
    bakryEmeryRicci I (fun _ : M ↦ c) x =
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x := by
  ext u v
  simp

/-- For zero potential, the Bakry–Émery Ricci tensor coincides with the Riemannian Ricci tensor. -/
@[simp, grind =]
theorem bakryEmeryRicci_zero (x : M) :
    bakryEmeryRicci I (0 : M → ℝ) x =
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x :=
  bakryEmeryRicci_const I 0 x

/-- The **$m$-Bakry–Émery Ricci tensor**
$\mathrm{Ric}_f^m = \mathrm{Ric}_f - m^{-1}\,df \otimes df$ at $x \in M$ as a real bilinear form
on $T_x M$, encoding synthetic curvature-dimension parameter $m > 0$ above the topological
dimension. -/
def bakryEmeryRicciDim (f : M → ℝ) (m : ℝ) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  bakryEmeryRicci I f x -
    m⁻¹ • LinearMap.mk₂ ℝ (fun u v ↦ mvfderiv I f x u * mvfderiv I f x v)
      (fun u₁ u₂ v ↦ by rw [map_add, add_mul])
      (fun c u v ↦ by rw [map_smul, smul_eq_mul, mul_assoc, ← smul_eq_mul])
      (fun u v₁ v₂ ↦ by rw [map_add, mul_add])
      (fun c u v ↦ by rw [map_smul, smul_eq_mul, mul_left_comm, ← smul_eq_mul])

/-- Definitional unfolding of `TauCeti.Manifold.bakryEmeryRicciDim`. -/
theorem bakryEmeryRicciDim_def (f : M → ℝ) (m : ℝ) (x : M) :
    bakryEmeryRicciDim I f m x =
      bakryEmeryRicci I f x -
        m⁻¹ • LinearMap.mk₂ ℝ (fun u v ↦ mvfderiv I f x u * mvfderiv I f x v)
          (fun u₁ u₂ v ↦ by rw [map_add, add_mul])
          (fun c u v ↦ by rw [map_smul, smul_eq_mul, mul_assoc, ← smul_eq_mul])
          (fun u v₁ v₂ ↦ by rw [map_add, mul_add])
          (fun c u v ↦ by rw [map_smul, smul_eq_mul, mul_left_comm, ← smul_eq_mul]) :=
  rfl

/-- Pointwise evaluation of the $m$-Bakry–Émery Ricci tensor:
$\mathrm{Ric}_f^m(u, v) = \mathrm{Ric}_f(u, v) - m^{-1}\,df_x(u)\,df_x(v)$. -/
@[simp, grind =]
theorem bakryEmeryRicciDim_apply (f : M → ℝ) (m : ℝ) (x : M) (u v : TangentSpace I x) :
    bakryEmeryRicciDim I f m x u v =
      bakryEmeryRicci I f x u v - m⁻¹ * (mvfderiv I f x u * mvfderiv I f x v) :=
  rfl

variable {I} in
/-- For a potential $f$ that is $C^2$ at $x$, the $m$-Bakry–Émery Ricci tensor at $x$ is
symmetric. -/
theorem bakryEmeryRicciDim_comm {f : M → ℝ} {m : ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (u v : TangentSpace I x) :
    bakryEmeryRicciDim I f m x u v = bakryEmeryRicciDim I f m x v u := by
  rw [bakryEmeryRicciDim_apply, bakryEmeryRicciDim_apply, bakryEmeryRicci_comm hf u v,
    mul_comm (mvfderiv I f x u)]

/-- For a constant potential $f(y) = c$, the $m$-Bakry–Émery Ricci tensor coincides with the
Riemannian Ricci tensor. -/
@[simp]
theorem bakryEmeryRicciDim_const (c m : ℝ) (x : M) :
    bakryEmeryRicciDim I (fun _ : M ↦ c) m x =
      (CovariantDerivative.leviCivitaConnection I M).ricciTensor x := by
  ext u v
  rw [bakryEmeryRicciDim_apply, bakryEmeryRicci_const, mvfderiv_const]
  simp

variable {I} in
/-- For $m > 0$, the quadratic form of $\mathrm{Ric}_f^m$ is bounded above by that of
$\mathrm{Ric}_f$: $\mathrm{Ric}_f^m(u, u) \le \mathrm{Ric}_f(u, u)$. -/
theorem bakryEmeryRicciDim_le_bakryEmeryRicci {f : M → ℝ} {m : ℝ} (hm : 0 < m)
    (x : M) (u : TangentSpace I x) :
    bakryEmeryRicciDim I f m x u u ≤ bakryEmeryRicci I f x u u := by
  rw [bakryEmeryRicciDim_apply, sub_le_self_iff]
  exact mul_nonneg (inv_nonneg.mpr hm.le) (mul_self_nonneg _)

end BakryEmeryTensor

/-! ### 2. Pointwise operator calculus and weighted Green's identities -/

section OperatorCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Weighted divergence is additive in the vector field at a common point of differentiability. -/
theorem weightedDivergence_add_right (f : M → ℝ) (X Y : (x : M) → TangentSpace I x) (x : M)
    (hX : MDifferentiableAt I I.tangent (T% X) x)
    (hY : MDifferentiableAt I I.tangent (T% Y) x) :
    weightedDivergence I f (X + Y) x =
      weightedDivergence I f X x + weightedDivergence I f Y x := by
  rw [weightedDivergence_def, weightedDivergence_def, weightedDivergence_def,
    divergence_add I X Y x hX hY, Pi.add_apply, inner_add_right]
  ring

/-- Weighted divergence commutes with real scalar multiplication at a differentiability point of
the vector field. -/
theorem weightedDivergence_smul_right (f : M → ℝ) (c : ℝ) (X : (x : M) → TangentSpace I x) (x : M)
    (hX : MDifferentiableAt I I.tangent (T% X) x) :
    weightedDivergence I f (c • X) x = c * weightedDivergence I f X x := by
  rw [weightedDivergence_def, weightedDivergence_def, divergence_smul I c X x hX,
    Pi.smul_apply, real_inner_smul_right]
  ring

/-- **Product rule for the weighted divergence**: for a function $u$ and vector field $X$ both
differentiable at $x$, $\mathrm{div}_f(u X)(x) = u(x)\,\mathrm{div}_f X(x) + du_x(X_x)$. -/
theorem weightedDivergence_smul_function (f u : M → ℝ) (X : (x : M) → TangentSpace I x) (x : M)
    (hu : MDifferentiableAt I 𝓘(ℝ) u x)
    (hX : MDifferentiableAt I I.tangent (T% X) x) :
    weightedDivergence I f (u • X) x =
      u x * weightedDivergence I f X x + mvfderiv I u x (X x) := by
  rw [weightedDivergence_def, weightedDivergence_def, divergence_smul_function I u X x hu hX]
  change u x * divergence I X x + mvfderiv I u x (X x) - inner ℝ (mgradient I f x) (u x • X x) = _
  rw [real_inner_smul_right]
  ring

/-- **Exponential density formula for the weighted divergence**: if $f$ and $X$ are differentiable
at $x$, then $\mathrm{div}(e^{-f} X)(x) = e^{-f(x)}\,\mathrm{div}_f X(x)$. -/
theorem divergence_exp_neg_smul {f : M → ℝ} {X : (x : M) → TangentSpace I x} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hX : MDifferentiableAt I I.tangent (T% X) x) :
    divergence I (fun y ↦ Real.exp (-f y) • X y) x =
      Real.exp (-f x) * weightedDivergence I f X x := by
  let w : M → ℝ := Real.exp ∘ (-f)
  have hfneg : MDifferentiableAt I 𝓘(ℝ) (-f) x := hf.neg
  have hw : MDifferentiableAt I 𝓘(ℝ) w x :=
    (Real.differentiableAt_exp (x := (-f) x)).comp_mdifferentiableAt hfneg
  have hwgrad : mgradient I w x = (-Real.exp (-f x)) • mgradient I f x := by
    have hcomp := mgradient_comp_hasDerivAt (Real.hasDerivAt_exp ((-f) x)) hfneg
    simpa only [w, Pi.neg_apply, mgradient_neg, smul_neg, neg_smul] using hcomp
  have hsmul : (fun y ↦ Real.exp (-f y) • X y) = w • X := rfl
  rw [hsmul, divergence_smul_function I w X x hw hX, ← inner_mgradient, hwgrad,
    real_inner_smul_left, weightedDivergence_def]
  simp only [w, Function.comp_apply, Pi.neg_apply]
  ring

/-- **Exponential density formula for the drift Laplacian**: if $f$ is differentiable at $x$ and
$u$ is $C^2$, then $\mathrm{div}(e^{-f} \nabla u)(x) = e^{-f(x)}\,\Delta_f u(x)$. -/
theorem divergence_exp_neg_smul_mgradient {f u : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    divergence I (fun y ↦ Real.exp (-f y) • mgradient I u y) x =
      Real.exp (-f x) * weightedLaplacian I f u x := by
  rw [divergence_exp_neg_smul hf (mdifferentiable_mgradient hu x),
    weightedLaplacian_eq_weightedDivergence_mgradient]

/-- The drift Laplacian is additive on $C^2$ functions. -/
theorem weightedLaplacian_add (f : M → ℝ) {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hv : ContMDiff I 𝓘(ℝ) 2 v) (x : M) :
    weightedLaplacian I f (u + v) x = weightedLaplacian I f u x + weightedLaplacian I f v x := by
  rw [weightedLaplacian_def, weightedLaplacian_def, weightedLaplacian_def,
    laplaceBeltrami_add I hu hv x,
    mgradient_add (hu.mdifferentiable (by simp)) (hv.mdifferentiable (by simp)),
    Pi.add_apply, inner_add_right]
  ring

/-- The drift Laplacian commutes with real scalar multiplication on $C^2$ functions. -/
theorem weightedLaplacian_smul (f : M → ℝ) (c : ℝ) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (x : M) :
    weightedLaplacian I f (c • u) x = c * weightedLaplacian I f u x := by
  rw [weightedLaplacian_def, weightedLaplacian_def, laplaceBeltrami_smul I c hu x,
    mgradient_smul, Pi.smul_apply, real_inner_smul_right]
  ring

/-- The drift Laplacian commutes with negation on $C^2$ functions. -/
theorem weightedLaplacian_neg (f : M → ℝ) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (x : M) :
    weightedLaplacian I f (-u) x = -weightedLaplacian I f u x := by
  rw [← neg_one_smul ℝ u, weightedLaplacian_smul f (-1) hu x, neg_one_mul]

/-- The drift Laplacian preserves subtraction on $C^2$ functions. -/
theorem weightedLaplacian_sub (f : M → ℝ) {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hv : ContMDiff I 𝓘(ℝ) 2 v) (x : M) :
    weightedLaplacian I f (u - v) x = weightedLaplacian I f u x - weightedLaplacian I f v x := by
  rw [sub_eq_add_neg, weightedLaplacian_add f hu (v := -v) hv.neg x, weightedLaplacian_neg f hv x,
    sub_eq_add_neg]

/-- **Leibniz rule for the drift Laplacian**: for $C^2$ functions $u, v : M \to \mathbb{R}$ and any
potential $f : M \to \mathbb{R}$,
$\Delta_f(u v)(x) = u(x)\,\Delta_f v(x) + v(x)\,\Delta_f u(x) +
2\langle \nabla u(x), \nabla v(x)\rangle$. -/
theorem weightedLaplacian_mul (f : M → ℝ) {u v : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hv : ContMDiff I 𝓘(ℝ) 2 v) (x : M) :
    weightedLaplacian I f (u * v) x =
      u x * weightedLaplacian I f v x + v x * weightedLaplacian I f u x +
        2 * inner ℝ (mgradient I u x) (mgradient I v x) := by
  rw [weightedLaplacian_def, weightedLaplacian_def, weightedLaplacian_def,
    laplaceBeltrami_mul I hu hv x,
    mgradient_mul (hu.mdifferentiable (by simp)) (hv.mdifferentiable (by simp))]
  simp only [inner_add_right, real_inner_smul_right]
  ring

/-- **Chain rule for the drift Laplacian on an open real subset**: if $\varphi$ is $C^2$ on an
open set $s \subseteq \mathbb{R}$ containing the image of $u \in C^2(M)$, then
$\Delta_f(\varphi \circ u)(x) = \varphi'(u(x))\,\Delta_f u(x) +
\varphi''(u(x))\,|\nabla u(x)|^2$. -/
theorem weightedLaplacian_comp_of_contDiffOn (f : M → ℝ) {φ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hφ : ContDiffOn ℝ 2 φ s) {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hus : ∀ y, u y ∈ s)
    (x : M) :
    weightedLaplacian I f (φ ∘ u) x =
      deriv φ (u x) * weightedLaplacian I f u x +
        deriv (deriv φ) (u x) * ‖mgradient I u x‖ ^ 2 := by
  have hφd : DifferentiableAt ℝ φ (u x) :=
    (hφ.differentiableOn (by norm_num) _ (hus x)).differentiableAt (hs.mem_nhds (hus x))
  have hud : MDifferentiableAt I 𝓘(ℝ) u x := hu.mdifferentiableAt (by simp)
  rw [weightedLaplacian_def, weightedLaplacian_def, laplaceBeltrami_comp I hs hφ hu hus x,
    mgradient_comp_deriv hφd hud, real_inner_smul_right]
  ring

/-- **Chain rule for the drift Laplacian**: for $\varphi \in C^2(\mathbb{R})$, $u \in C^2(M)$, and
any potential $f : M \to \mathbb{R}$,
$\Delta_f(\varphi \circ u)(x) = \varphi'(u(x))\,\Delta_f u(x) +
\varphi''(u(x))\,|\nabla u(x)|^2$. -/
theorem weightedLaplacian_comp (f : M → ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (x : M) :
    weightedLaplacian I f (φ ∘ u) x =
      deriv φ (u x) * weightedLaplacian I f u x +
        deriv (deriv φ) (u x) * ‖mgradient I u x‖ ^ 2 :=
  weightedLaplacian_comp_of_contDiffOn f isOpen_univ hφ.contDiffOn hu (fun _ ↦ Set.mem_univ _) x

/-- On a $C^m$ manifold with a $C^k$ Riemannian metric ($n + 2 \le m$, $n + 1 \le k$), if
$f$ is $C^{n+1}$ and $u$ is $C^{n+2}$, then $\Delta_f u$ is $C^n$. -/
theorem contMDiff_weightedLaplacian {n m k : ℕ∞ω} [IsManifold I m M]
    [IsContMDiffRiemannianBundle I k E (fun x : M ↦ TangentSpace I x)]
    (hm : n + 2 ≤ m) (hk : n + 1 ≤ k) {f u : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) (hu : ContMDiff I 𝓘(ℝ) (n + 2) u) :
    ContMDiff I 𝓘(ℝ) n (weightedLaplacian I f u) := by
  let _ : IsManifold I (n + 1) M :=
    IsManifold.of_le (n := m) ((by gcongr; norm_num : n + 1 ≤ n + 2).trans hm)
  let _ : IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := k) (le_self_add.trans hk)
  have hL : ContMDiff I 𝓘(ℝ) n (laplaceBeltrami I u) :=
    contMDiff_laplaceBeltrami hm hk hu
  have hu1 : ContMDiff I 𝓘(ℝ) (n + 1) u :=
    hu.of_le (by gcongr; norm_num)
  have hinner : ContMDiff I 𝓘(ℝ) n (fun x ↦ inner ℝ (mgradient I f x) (mgradient I u x)) :=
    contMDiff_inner_mgradient hf hu1
  exact hL.sub hinner

/-- For a $C^1$ Riemannian metric, $C^1$ potential $f$, and $C^2$ function $u$, $\Delta_f u$ is
continuous. -/
theorem continuous_weightedLaplacian [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {f u : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    Continuous (weightedLaplacian I f u) :=
  (continuous_laplaceBeltrami hu).sub (continuous_inner_mgradient hf (hu.of_le one_le_two))

end OperatorCalculus

section WeightedGreen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

section WithMeasure

variable [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **The weighted divergence theorem** on a $\sigma$-compact smooth manifold without boundary:
for a $C^1$ potential $f$ and a compactly supported $C^1$ vector field $X$,
$\int_M \mathrm{div}_f X(x)\,e^{-f(x)}\,dV_g(x) = 0$. -/
theorem integral_weightedDivergence_eq_zero [SigmaCompactSpace M] {f : M → ℝ}
    {X : (x : M) → TangentSpace I x} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hX : ContMDiff I I.tangent 1 (T% X)) (hXc : HasCompactSupport (β := E) X) :
    ∫ x, weightedDivergence I f X x * Real.exp (-f x) ∂riemannianVolume I M = 0 := by
  have hexp : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ Real.exp (-f x)) :=
    Real.contDiff_exp.comp_contMDiff hf.neg
  have hY : ContMDiff I I.tangent 1 (T% (fun x ↦ Real.exp (-f x) • X x)) :=
    hexp.smul_section hX
  have hYc : HasCompactSupport (β := E) (fun x ↦ Real.exp (-f x) • X x) :=
    hXc.of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _)
  have hpt (x : M) : weightedDivergence I f X x * Real.exp (-f x) =
      divergence I (fun y ↦ Real.exp (-f y) • X y) x := by
    rw [divergence_exp_neg_smul ((hf x).mdifferentiableAt one_ne_zero)
      ((hX x).mdifferentiableAt one_ne_zero), mul_comm]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  exact integral_divergence_eq_zero hY hYc

/-- **The weighted divergence theorem** on a closed manifold: for a $C^1$ potential $f$ and a $C^1$
vector field $X$ on a compact smooth manifold without boundary,
$\int_M \mathrm{div}_f X(x)\,e^{-f(x)}\,dV_g(x) = 0$. -/
theorem integral_weightedDivergence_eq_zero_of_compactSpace [CompactSpace M] {f : M → ℝ}
    {X : (x : M) → TangentSpace I x} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hX : ContMDiff I I.tangent 1 (T% X)) :
    ∫ x, weightedDivergence I f X x * Real.exp (-f x) ∂riemannianVolume I M = 0 :=
  integral_weightedDivergence_eq_zero hf hX (HasCompactSupport.of_compactSpace X)

/-- On a $\sigma$-compact smooth manifold without boundary, the drift Laplacian of a compactly
supported $C^2$ function integrates to zero against $e^{-f}\,dV_g$. -/
theorem integral_weightedLaplacian_eq_zero [SigmaCompactSpace M] {f u : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hu : ContMDiff I 𝓘(ℝ) 2 u) (huc : HasCompactSupport u) :
    ∫ x, weightedLaplacian I f u x * Real.exp (-f x) ∂riemannianVolume I M = 0 := by
  let _ : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  simp_rw [weightedLaplacian_eq_weightedDivergence_mgradient]
  exact integral_weightedDivergence_eq_zero hf
    (contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])) (huc.mgradient I)

/-- On a compact smooth manifold without boundary, the drift Laplacian of a $C^2$ function
integrates to zero against $e^{-f}\,dV_g$. -/
theorem integral_weightedLaplacian_eq_zero_of_compactSpace [CompactSpace M] {f u : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    ∫ x, weightedLaplacian I f u x * Real.exp (-f x) ∂riemannianVolume I M = 0 :=
  integral_weightedLaplacian_eq_zero hf hu (HasCompactSupport.of_compactSpace u)

/-- **Weighted Green's first identity** on a $\sigma$-compact smooth manifold without boundary:
for $f \in C^1(M)$, $u \in C^2(M)$, and a compactly supported $v \in C^1(M)$,
$\int_M v\,\Delta_f u\,e^{-f}\,dV_g = -\int_M \langle \nabla u, \nabla v\rangle\,e^{-f}\,dV_g$. -/
theorem integral_mul_weightedLaplacian [SigmaCompactSpace M] {f u v : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hu : ContMDiff I 𝓘(ℝ) 2 u) (hv : ContMDiff I 𝓘(ℝ) 1 v)
    (hvc : HasCompactSupport v) :
    ∫ x, v x * weightedLaplacian I f u x * Real.exp (-f x) ∂riemannianVolume I M =
      -∫ x, inner ℝ (mgradient I u x) (mgradient I v x) * Real.exp (-f x)
        ∂riemannianVolume I M := by
  let _ : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have hgu : ContMDiff I I.tangent 1 (T% (mgradient I u)) :=
    contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])
  have hexp : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ Real.exp (-f x)) :=
    Real.contDiff_exp.comp_contMDiff hf.neg
  have hY : ContMDiff I I.tangent 1 (T% (fun x ↦ Real.exp (-f x) • mgradient I u x)) :=
    hexp.smul_section hgu
  have hdiv := integral_mul_divergence hv hvc hY
  have h1 (x : M) : v x * weightedLaplacian I f u x * Real.exp (-f x) =
      v x * divergence I (fun y ↦ Real.exp (-f y) • mgradient I u y) x := by
    rw [divergence_exp_neg_smul_mgradient ((hf x).mdifferentiableAt one_ne_zero) hu]
    ring
  have h2 (x : M) : inner ℝ (mgradient I u x) (mgradient I v x) * Real.exp (-f x) =
      mvfderiv I v x (Real.exp (-f x) • mgradient I u x) := by
    rw [map_smul, smul_eq_mul, ← inner_mgradient, real_inner_comm (mgradient I v x), mul_comm]
  simpa only [h1, h2] using hdiv

/-- **Weighted Green's first identity** when the differentiated function $u$ has compact support:
for $f, v \in C^1(M)$ and a compactly supported $u \in C^2(M)$ on a $\sigma$-compact smooth
manifold without boundary,
$\int_M v\,\Delta_f u\,e^{-f}\,dV_g = -\int_M \langle \nabla u, \nabla v\rangle\,e^{-f}\,dV_g$. -/
theorem integral_mul_weightedLaplacian_of_hasCompactSupport_left [SigmaCompactSpace M]
    {f u v : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (huc : HasCompactSupport u) (hv : ContMDiff I 𝓘(ℝ) 1 v) :
    ∫ x, v x * weightedLaplacian I f u x * Real.exp (-f x) ∂riemannianVolume I M =
      -∫ x, inner ℝ (mgradient I u x) (mgradient I v x) * Real.exp (-f x)
        ∂riemannianVolume I M := by
  let _ : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have hgu : ContMDiff I I.tangent 1 (T% (mgradient I u)) :=
    contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])
  have hexp : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ Real.exp (-f x)) :=
    Real.contDiff_exp.comp_contMDiff hf.neg
  have hY : ContMDiff I I.tangent 1 (T% (fun x ↦ Real.exp (-f x) • mgradient I u x)) :=
    hexp.smul_section hgu
  have hYc : HasCompactSupport (β := E) (fun x ↦ Real.exp (-f x) • mgradient I u x) :=
    (huc.mgradient I).of_isClosed_subset (isClosed_tsupport _) (tsupport_smul_subset_right _ _)
  have hdiv := integral_mul_divergence_of_hasCompactSupport_right hv hY hYc
  have h1 (x : M) : v x * weightedLaplacian I f u x * Real.exp (-f x) =
      v x * divergence I (fun y ↦ Real.exp (-f y) • mgradient I u y) x := by
    rw [divergence_exp_neg_smul_mgradient ((hf x).mdifferentiableAt one_ne_zero) hu]
    ring
  have h2 (x : M) : inner ℝ (mgradient I u x) (mgradient I v x) * Real.exp (-f x) =
      mvfderiv I v x (Real.exp (-f x) • mgradient I u x) := by
    rw [map_smul, smul_eq_mul, ← inner_mgradient, real_inner_comm (mgradient I v x), mul_comm]
  simpa only [h1, h2] using hdiv

/-- **Weighted Green's first identity** on a closed manifold: for $f, v \in C^1(M)$ and
$u \in C^2(M)$ on a compact smooth manifold without boundary,
$\int_M v\,\Delta_f u\,e^{-f}\,dV_g = -\int_M \langle \nabla u, \nabla v\rangle\,e^{-f}\,dV_g$. -/
theorem integral_mul_weightedLaplacian_of_compactSpace [CompactSpace M] {f u v : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hu : ContMDiff I 𝓘(ℝ) 2 u) (hv : ContMDiff I 𝓘(ℝ) 1 v) :
    ∫ x, v x * weightedLaplacian I f u x * Real.exp (-f x) ∂riemannianVolume I M =
      -∫ x, inner ℝ (mgradient I u x) (mgradient I v x) * Real.exp (-f x)
        ∂riemannianVolume I M :=
  integral_mul_weightedLaplacian hf hu hv (HasCompactSupport.of_compactSpace v)

/-- **Weighted Green's second identity** (essential symmetry of $\Delta_f$ on $L^2(e^{-f}\,dV_g)$):
on a $\sigma$-compact smooth manifold without boundary, for $f \in C^1(M)$, $u \in C^2(M)$, and a
compactly supported $v \in C^2(M)$,
$\int_M v\,\Delta_f u\,e^{-f}\,dV_g = \int_M u\,\Delta_f v\,e^{-f}\,dV_g$. -/
theorem integral_mul_weightedLaplacian_right_eq_left [SigmaCompactSpace M] {f u v : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hu : ContMDiff I 𝓘(ℝ) 2 u) (hv : ContMDiff I 𝓘(ℝ) 2 v)
    (hvc : HasCompactSupport v) :
    ∫ x, v x * weightedLaplacian I f u x * Real.exp (-f x) ∂riemannianVolume I M =
      ∫ x, u x * weightedLaplacian I f v x * Real.exp (-f x) ∂riemannianVolume I M := by
  rw [integral_mul_weightedLaplacian hf hu (hv.of_le one_le_two) hvc,
    integral_mul_weightedLaplacian_of_hasCompactSupport_left hf hv hvc (hu.of_le one_le_two)]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_comm]

/-- **Weighted Green's second identity** on a closed manifold: for $f \in C^1(M)$ and
$u, v \in C^2(M)$ on a compact smooth manifold without boundary,
$\int_M v\,\Delta_f u\,e^{-f}\,dV_g = \int_M u\,\Delta_f v\,e^{-f}\,dV_g$. -/
theorem integral_mul_weightedLaplacian_right_eq_left_of_compactSpace [CompactSpace M]
    {f u v : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hv : ContMDiff I 𝓘(ℝ) 2 v) :
    ∫ x, v x * weightedLaplacian I f u x * Real.exp (-f x) ∂riemannianVolume I M =
      ∫ x, u x * weightedLaplacian I f v x * Real.exp (-f x) ∂riemannianVolume I M :=
  integral_mul_weightedLaplacian_right_eq_left hf hu hv (HasCompactSupport.of_compactSpace v)

end WithMeasure

/-- **Weighted harmonic rigidity** on a closed connected manifold: for $f \in C^1(M)$ and
$u \in C^2(M)$ on a compact preconnected smooth manifold without boundary, $\Delta_f u = 0$
everywhere if and only if $u$ is constant. -/
theorem weightedLaplacian_eq_zero_iff [CompactSpace M] [PreconnectedSpace M] {f u : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) 1 f) (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    (∀ x, weightedLaplacian I f u x = 0) ↔ ∀ x y, u x = u y := by
  constructor
  · intro hΔ
    let _ : MeasurableSpace M := borel M
    have : BorelSpace M := ⟨rfl⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
    have hgreen := integral_mul_weightedLaplacian_of_compactSpace hf hu (hu.of_le one_le_two)
    simp only [hΔ, mul_zero, zero_mul, integral_zero, real_inner_self_eq_norm_sq,
      zero_eq_neg] at hgreen
    have hcont : Continuous fun x ↦ ‖mgradient I u x‖ ^ 2 * Real.exp (-f x) :=
      (continuous_norm_sq_mgradient (hu.of_le one_le_two)).mul
        (Real.continuous_exp.comp hf.continuous.neg)
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hgreen
    have hpt := congrFun ((hcont.ae_eq_iff_eq _ continuous_zero).mp hae)
    have hmf (x : M) : mfderiv I 𝓘(ℝ) u x = 0 := by
      have hx : ‖mgradient I u x‖ ^ 2 * Real.exp (-f x) = 0 := hpt x
      have hnorm : ‖mgradient I u x‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hx).resolve_right (Real.exp_pos _).ne'
      have hgrad : mgradient I u x = 0 :=
        norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp hnorm)
      have hmv : mvfderiv I u x = 0 := mgradient_eq_zero_iff.mp hgrad
      ext v
      simpa [mvfderiv] using congrArg (fun L ↦ L v) hmv
    exact ((hu.of_le one_le_two).mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hmf
  · intro hconst x
    have hu_eq : u = fun _ ↦ u x := funext fun y ↦ hconst y x
    rw [hu_eq, weightedLaplacian_const_right]

end WeightedGreen

/-! ### 3. Pointwise weighted Bochner formula and $m$-Bakry–Émery inequality -/

section WeightedBochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **The Bakry–Émery weighted Bochner formula.** For smooth functions $f, u : M \to \mathbb{R}$
and any orthonormal basis $b$ of $T_x M$,
$\frac{1}{2}\Delta_f|\nabla u|^2 = |\mathrm{Hess}\,u|^2 +
\langle \nabla u, \nabla\Delta_f u\rangle + \mathrm{Ric}_f(\nabla u, \nabla u)$. -/
theorem weightedLaplacian_norm_sq_mgradient {f u : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    (1 / 2 : ℝ) * weightedLaplacian I f (fun y ↦ ‖mgradient I u y‖ ^ 2) x =
      (∑ i, ∑ j, hessian I u x (b i) (b j) ^ 2) +
        inner ℝ (mgradient I u x) (mgradient I (weightedLaplacian I f u) x) +
          bakryEmeryRicci I f x (mgradient I u x) (mgradient I u x) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hF : CMDiff ∞ (T% (mgradient I f)) := contMDiff_mgradient hf
  have hU : CMDiff ∞ (T% (mgradient I u)) := contMDiff_mgradient hu
  have hFd : MDiffAt (T% (mgradient I f)) x := hF.mdifferentiableAt (by simp)
  have hUd : MDiffAt (T% (mgradient I u)) x := hU.mdifferentiableAt (by simp)
  -- `d(⟪∇f, ∇u⟫)(∇u) = Hess f(∇u, ∇u) + Hess u(∇u, ∇f)`.
  have hdFU : mvfderiv I (fun y ↦ inner ℝ (mgradient I f y) (mgradient I u y)) x
      (mgradient I u x) =
      hessian I f x (mgradient I u x) (mgradient I u x) +
        hessian I u x (mgradient I u x) (mgradient I f x) := by
    have h := hcov.mvfderiv_inner_eq (mgradient I u) hFd hUd
    simpa only [I.hessian_eq_inner_leviCivitaConnection_mgradient,
      real_inner_comm (mgradient I f x)] using h
  -- `d(‖∇u‖²)(∇f) = 2 Hess u(∇f, ∇u) = 2 Hess u(∇u, ∇f)` by symmetry of `Hess u`.
  have hdUU : mvfderiv I (fun y ↦ ‖mgradient I u y‖ ^ 2) x (mgradient I f x) =
      2 * hessian I u x (mgradient I u x) (mgradient I f x) := by
    have hfun : (fun y ↦ ‖mgradient I u y‖ ^ 2) =
        fun y ↦ inner ℝ (mgradient I u y) (mgradient I u y) :=
      funext fun y ↦ (real_inner_self_eq_norm_sq _).symm
    have h := hcov.mvfderiv_inner_eq (mgradient I f) hUd hUd
    rw [hfun, h]
    dsimp only
    rw [real_inner_comm _ (mgradient I u x), ← two_mul,
      ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
      hessian_symm x (hu.of_le (by simp)).contMDiffAt]
  -- Differentiate `Δ_f u = Δ u - ⟪∇f, ∇u⟫` along `∇u`.
  have hLdiff : MDiffAt (laplaceBeltrami I u) x :=
    (contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hu).mdifferentiableAt
      (by simp)
  have hIdiff : MDiffAt (fun y ↦ inner ℝ (mgradient I f y) (mgradient I u y)) x :=
    (contMDiff_inner_mgradient (n := ∞) hf hu).mdifferentiableAt (by simp)
  have hdW : inner ℝ (mgradient I u x) (mgradient I (weightedLaplacian I f u) x) =
      mvfderiv I (laplaceBeltrami I u) x (mgradient I u x) -
        (hessian I f x (mgradient I u x) (mgradient I u x) +
          hessian I u x (mgradient I u x) (mgradient I f x)) := by
    have hweq : weightedLaplacian I f u =
        laplaceBeltrami I u - fun y ↦ inner ℝ (mgradient I f y) (mgradient I u y) :=
      funext (weightedLaplacian_def I f u)
    rw [inner_mgradient_right, hweq, mvfderiv_sub hLdiff hIdiff, sub_apply, hdFU]
  have hboch := laplaceBeltrami_norm_sq_mgradient hu x b
  rw [weightedLaplacian_def, inner_mgradient_right (mgradient I f x), hdUU, hdW,
    bakryEmeryRicci_apply, hboch]
  ring

/-- **The algebraic $m$-Bakry–Émery curvature-dimension trace inequality.** For $m > 0$, functions
$f, u : M \to \mathbb{R}$, and any orthonormal basis $b$ of $T_x M$,
$\frac{(\Delta_f u(x))^2}{\dim M + m} + \mathrm{Ric}_f^m(\nabla u(x), \nabla u(x)) \le
\sum_{i, j} \mathrm{Hess}\,u_x(b_i, b_j)^2 + \mathrm{Ric}_f(\nabla u(x), \nabla u(x))$. -/
theorem weightedLaplacian_sq_div_add_bakryEmeryRicciDim_le {f u : M → ℝ} {m : ℝ} (hm : 0 < m)
    (x : M) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    weightedLaplacian I f u x ^ 2 / ((Module.finrank ℝ E : ℝ) + m) +
        bakryEmeryRicciDim I f m x (mgradient I u x) (mgradient I u x) ≤
      (∑ i, ∑ j, hessian I u x (b i) (b j) ^ 2) +
        bakryEmeryRicci I f x (mgradient I u x) (mgradient I u x) := by
  set A := laplaceBeltrami I u x
  set B := inner ℝ (mgradient I f x) (mgradient I u x)
  set H2 := ∑ i, ∑ j, hessian I u x (b i) (b j) ^ 2
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hnm : 0 < n + m := by linarith
  have hH2 : 0 ≤ H2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have htrace : A ^ 2 ≤ n * H2 := laplaceBeltrami_sq_le_finrank_mul_sum_hessian_sq u x b
  rw [bakryEmeryRicciDim_apply, weightedLaplacian_def]
  have hmv : mvfderiv I f x (mgradient I u x) = B := (inner_mgradient _).symm
  rw [hmv]
  suffices h : (A - B) ^ 2 / (n + m) ≤ H2 + m⁻¹ * (B * B) by linarith
  rw [div_le_iff₀ hnm]
  rcases eq_or_lt_of_le hn with hn0 | hnpos
  · rw [← hn0, zero_mul] at htrace
    have hA0 : A = 0 :=
      pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm htrace (sq_nonneg A))
    rw [← hn0, hA0, zero_add, zero_sub, neg_sq]
    have hmB : m⁻¹ * (B * B) * m = B ^ 2 := by
      rw [mul_comm (m⁻¹), mul_assoc, inv_mul_cancel₀ hm.ne', mul_one, sq]
    nlinarith
  · have hident : n * m * ((H2 + m⁻¹ * (B * B)) * (n + m) - (A - B) ^ 2) =
        m * (n + m) * (n * H2 - A ^ 2) + (m * A + n * B) ^ 2 +
          n * (n + m) * B ^ 2 * (m * m⁻¹ - 1) := by
      ring
    rw [mul_inv_cancel₀ hm.ne', sub_self, mul_zero, add_zero] at hident
    have hnonneg : 0 ≤ n * m * ((H2 + m⁻¹ * (B * B)) * (n + m) - (A - B) ^ 2) := by
      rw [hident]
      exact add_nonneg (mul_nonneg (mul_pos hm hnm).le (sub_nonneg.mpr htrace)) (sq_nonneg _)
    have hsub : 0 ≤ (H2 + m⁻¹ * (B * B)) * (n + m) - (A - B) ^ 2 :=
      nonneg_of_mul_nonneg_right hnonneg (mul_pos hnpos hm)
    linarith

/-- **The $m$-Bakry–Émery Bochner curvature-dimension inequality.** For $m > 0$ and smooth
functions $f, u : M \to \mathbb{R}$,
$\frac{(\Delta_f u)^2}{\dim M + m} + \langle \nabla u, \nabla\Delta_f u\rangle +
\mathrm{Ric}_f^m(\nabla u, \nabla u) \le \frac{1}{2}\Delta_f|\nabla u|^2$. -/
theorem bakryEmeryRicciDim_le_weightedLaplacian_norm_sq_mgradient {f u : M → ℝ} {m : ℝ}
    (hm : 0 < m) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    weightedLaplacian I f u x ^ 2 / ((Module.finrank ℝ E : ℝ) + m) +
        inner ℝ (mgradient I u x) (mgradient I (weightedLaplacian I f u) x) +
          bakryEmeryRicciDim I f m x (mgradient I u x) (mgradient I u x) ≤
      (1 / 2 : ℝ) * weightedLaplacian I f (fun y ↦ ‖mgradient I u y‖ ^ 2) x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hboch := weightedLaplacian_norm_sq_mgradient hf hu x b
  have hcd := weightedLaplacian_sq_div_add_bakryEmeryRicciDim_le (f := f) (u := u) hm x b
  linarith

end WeightedBochner

end TauCeti.Manifold
