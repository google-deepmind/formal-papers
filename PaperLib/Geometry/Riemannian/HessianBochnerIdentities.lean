/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HessianStructuralInequality

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt

/-!
# Pointwise and Integral Bochner and Hessian Identities on Riemannian Manifolds

This module establishes pointwise calculus identities, regularity and compact-manifold
integrability results, and integral Bochner decompositions for positive smooth functions on
Riemannian manifolds:

1. **Smoothness and regularity of compositions and Riemannian invariants**:
   Smoothness of $\sqrt{u}$, $\log u$, and $u^{-1}$ for positive smooth $u$; smoothness of
   $|\nabla u|^2$, $\Delta_g u$, and $\mathrm{Hess}\,u(\nabla u, \nabla u)$; continuity of
   $|\mathrm{Hess}\,u|_{\mathrm{HS}}^2$ and $\mathrm{Ric}(\nabla u, \nabla u)$ for $C^2$ functions;
   and compact-manifold integrability with respect to the Riemannian volume measure.
2. **Pointwise Riemannian gradient, Laplacian, and Bochner identities**:
   Gradient quotient and power/root rules, the gradient-norm identity
   $\langle \nabla u, \nabla |\nabla u|^2 \rangle = 2\,\mathrm{Hess}\,u(\nabla u, \nabla u)$, the
   Bochner formula for $\frac{1}{2}\Delta_g |\nabla u|^2$, the Laplacian of $\sqrt{u}$, the
   trace-Hessian bound $(\Delta_g f)^2 \le n |\mathrm{Hess}\,f|_{\mathrm{HS}}^2$, and integration
   by parts on compact boundaryless Riemannian manifolds.
3. **Integral Bochner decompositions for $\sqrt{u}$ and $\log u$**:
   Exact integral identities relating $\int_M |\mathrm{Hess}\,\sqrt{u}|_{\mathrm{HS}}^2$,
   $\int_M u |\mathrm{Hess}\,\log u|_{\mathrm{HS}}^2$,
   $\int_M u^{-2}\mathrm{Hess}\,u(\nabla u, \nabla u)$, and
   $\int_M u^{-3}|\nabla u|^4$ on compact boundaryless Riemannian manifolds.

## Main declarations

* `RiemannianGeometry.contMDiff_sqrt_of_pos`, `RiemannianGeometry.contMDiff_log_of_pos`,
  `RiemannianGeometry.contMDiff_inv_of_pos`,
  `RiemannianGeometry.contMDiff_norm_sq_mgradient_smooth`,
  `RiemannianGeometry.contMDiff_laplaceBeltrami_smooth`,
  `RiemannianGeometry.contMDiff_hessian_mgradient_self`,
  `RiemannianGeometry.continuous_hessian_mgradient_self`
* `RiemannianGeometry.continuous_hessianSqNorm`,
  `RiemannianGeometry.continuous_ricciTensor_mgradient`,
  `RiemannianGeometry.integrable_continuous_compact`,
  `RiemannianGeometry.memLp_two_continuous_compact`,
  `RiemannianGeometry.integrable_hessianSqNorm`,
  `RiemannianGeometry.integrable_ricciTensor_mgradient`
* `RiemannianGeometry.inner_mgradient_norm_sq_mgradient`,
  `RiemannianGeometry.bochner_laplaceBeltrami_norm_sq_mgradient`,
  `RiemannianGeometry.laplaceBeltrami_sqrt_eq`,
  `RiemannianGeometry.laplaceBeltrami_sq_le_finrank_mul_hessianSqNorm`,
  `RiemannianGeometry.integral_inner_mgradient_eq_neg_integral_mul_laplaceBeltrami`
* `RiemannianGeometry.mgradient_div_at`, `RiemannianGeometry.mgradient_sqrt_of_pos`,
  `RiemannianGeometry.norm_sq_mgradient_sqrt_of_pos`,
  `RiemannianGeometry.norm_sq_mgradient_log_of_pos`,
  `RiemannianGeometry.mgradient_mul_sqrt_self_of_pos`, `RiemannianGeometry.mgradient_sq_at`
* `RiemannianGeometry.integral_norm_sq_mgradient_div_sq_mul_laplaceBeltrami`,
  `RiemannianGeometry.integral_hessianSqNorm_sqrt`,
  `RiemannianGeometry.integral_hessianSqNorm_sqrt_simplified`,
  `RiemannianGeometry.integral_mul_hessianSqNorm_log`,
  `RiemannianGeometry.integral_hessianSqNorm_sqrt_eq_comparison`,
  `RiemannianGeometry.integral_norm_mgradient_pow_four_div_cube_eq`,
  `RiemannianGeometry.integral_hessian_mgradient_div_sq_eq`

## References

* Tomasz Cieślak, Michał Gaczkowski, Wojciech Kryński, *A functional inequality between Hessians
  in spaces with non-zero curvature*, arXiv:2506.07292 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative Filter MeasureTheory Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace RiemannianGeometry

/-! ### 1. Smoothness of Positive Compositions and Pointwise Gradient Calculus -/

section SmoothnessAndGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The square root of a strictly positive smooth function on a manifold is smooth. -/
theorem contMDiff_sqrt_of_pos {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ √(u y)) := fun x ↦
  (contDiffAt_id.sqrt (hpos x).ne').contMDiffAt.comp x (hu x)

/-- The natural logarithm of a strictly positive smooth function on a manifold is smooth. -/
theorem contMDiff_log_of_pos {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.log (u y)) := fun x ↦
  (Real.contDiffAt_log.mpr (hpos x).ne').contMDiffAt.comp x (hu x)

/-- The reciprocal of a strictly positive smooth function on a manifold is smooth. -/
theorem contMDiff_inv_of_pos {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (u y)⁻¹) := fun x ↦
  (contDiffAt_inv ℝ (hpos x).ne').contMDiffAt.comp x (hu x)

private lemma contMDiff_div_pos {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hpos : ∀ x, 0 < g x) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ f y / g y) := by
  have h : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := funext fun y ↦ div_eq_mul_inv _ _
  rw [h]
  exact hf.mul (contMDiff_inv_of_pos I hg hpos)

section GradientCalculus

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private lemma mgradient_const_mul_at (c : ℝ) (f : M → ℝ) (x : M) :
    mgradient I (fun y ↦ c * f y) x = c • mgradient I f x := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have heq : (fun y ↦ c * f y) = c • f := funext fun _ ↦ (smul_eq_mul _ _).symm
  rw [heq, mgradient_smul]
  rfl

private lemma mgradient_sub_at {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    mgradient I (fun y ↦ f y - g y) x = mgradient I f x - mgradient I g x := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  apply ext_inner_right ℝ
  intro v
  rw [inner_sub_left, inner_mgradient, inner_mgradient, inner_mgradient]
  have h := DFunLike.congr_fun (mvfderiv_fun_sub hf hg) v
  simpa only [sub_apply] using h

private lemma mgradient_mul_at {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    mgradient I (fun y ↦ f y * g y) x = f x • mgradient I g x + g x • mgradient I f x := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  apply ext_inner_right ℝ
  intro v
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_mgradient,
    inner_mgradient, inner_mgradient]
  have h := DFunLike.congr_fun (mvfderiv_fun_mul hf hg) v
  simpa only [add_apply, smul_apply, smul_eq_mul] using h

/-- Quotient rule for the Riemannian gradient at a point where $g(x) \ne 0$:
$\nabla(f/g)(x) = g(x)^{-1}\nabla f(x) - (f(x)/g(x)^2)\nabla g(x)$. -/
theorem mgradient_div_at {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x)
    (hgx : g x ≠ 0) :
    mgradient I (fun y ↦ f y / g y) x =
      (g x)⁻¹ • mgradient I f x - (f x / g x ^ 2) • mgradient I g x := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hinv_diff : DifferentiableAt ℝ Inv.inv (g x) := differentiableAt_inv hgx
  have hginv : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (g y)⁻¹) x :=
    hinv_diff.comp_mdifferentiableAt hg
  have hgrad_inv : mgradient I (fun y ↦ (g y)⁻¹) x = (-(g x ^ 2)⁻¹) • mgradient I g x := by
    change mgradient I (Inv.inv ∘ g) x = _
    rw [mgradient_comp_deriv hinv_diff hg, deriv_inv]
  apply ext_inner_right ℝ
  intro v
  rw [show (fun y ↦ f y / g y) = f * fun y ↦ (g y)⁻¹ from funext fun y ↦ div_eq_mul_inv _ _,
    inner_mgradient, mvfderiv_mul hf hginv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← inner_mgradient, hgrad_inv,
    inner_sub_left, real_inner_smul_left]
  ring

/-- Chain rule for the Riemannian gradient of $\sqrt{u}$ at a point where $u(x) > 0$:
$\nabla\sqrt{u}(x) = (2\sqrt{u(x)})^{-1}\nabla u(x)$. -/
theorem mgradient_sqrt_of_pos {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hux : 0 < u x) :
    mgradient I (fun y ↦ √(u y)) x = (2 * √(u x))⁻¹ • mgradient I u x := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  change mgradient I (Real.sqrt ∘ u) x = _
  rw [mgradient_comp_deriv (Real.hasDerivAt_sqrt hux.ne').differentiableAt hu,
    (Real.hasDerivAt_sqrt hux.ne').deriv, one_div]

/-- Squared gradient norm identity $|\nabla\sqrt{u}(x)|^2 = \frac{|\nabla u(x)|^2}{4u(x)}$ at a
point where $u(x) > 0$. -/
theorem norm_sq_mgradient_sqrt_of_pos {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hux : 0 < u x) :
    ‖mgradient I (fun y ↦ √(u y)) x‖ ^ 2 = ‖mgradient I u x‖ ^ 2 / (4 * u x) := by
  rw [mgradient_sqrt_of_pos I hu hux, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, inv_pow, mul_pow, Real.sq_sqrt hux.le]
  ring

/-- Squared gradient norm identity $|\nabla\log u(x)|^2 = \frac{|\nabla u(x)|^2}{u(x)^2}$ at a
point where $u(x) > 0$. -/
theorem norm_sq_mgradient_log_of_pos {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hux : 0 < u x) :
    ‖mgradient I (fun y ↦ Real.log (u y)) x‖ ^ 2 = ‖mgradient I u x‖ ^ 2 / u x ^ 2 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  change ‖mgradient I (Real.log ∘ u) x‖ ^ 2 = _
  rw [mgradient_comp_deriv (Real.differentiableAt_log hux.ne') hu, Real.deriv_log,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  ring

/-- Riemannian gradient of $y \mapsto u(y)\sqrt{u(y)}$ at a point where $u(x) > 0$:
$\nabla(u\sqrt{u})(x) = \frac{3}{2}\sqrt{u(x)}\,\nabla u(x)$. -/
theorem mgradient_mul_sqrt_self_of_pos {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hux : 0 < u x) :
    mgradient I (fun y ↦ u y * √(u y)) x = ((3 / 2 : ℝ) * √(u x)) • mgradient I u x := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hsq : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ √(u y)) x :=
    (Real.hasDerivAt_sqrt hux.ne').differentiableAt.comp_mdifferentiableAt hu
  apply ext_inner_right ℝ
  intro v
  rw [show (fun y ↦ u y * √(u y)) = u * fun y ↦ √(u y) from rfl,
    inner_mgradient, mvfderiv_mul hu hsq]
  simp only [add_apply, smul_apply, smul_eq_mul, ← inner_mgradient,
    mgradient_sqrt_of_pos I hu hux, real_inner_smul_left]
  field_simp [(Real.sqrt_pos.mpr hux).ne']
  rw [Real.sq_sqrt hux.le]
  ring

/-- Riemannian gradient of $y \mapsto u(y)^2$ at $x$:
$\nabla(u^2)(x) = 2u(x)\nabla u(x)$. -/
theorem mgradient_sq_at {u : M → ℝ} {x : M} (hu : MDifferentiableAt I 𝓘(ℝ) u x) :
    mgradient I (fun y ↦ u y ^ 2) x = (2 * u x) • mgradient I u x := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  apply ext_inner_right ℝ
  intro v
  rw [show (fun y ↦ u y ^ 2) = u * u from funext fun y ↦ sq (u y),
    inner_mgradient, mvfderiv_mul hu hu]
  simp only [add_apply, smul_apply, smul_eq_mul, ← inner_mgradient, real_inner_smul_left]
  ring

end GradientCalculus

end SmoothnessAndGradient

/-! ### 2. Regularity, Compact Integrability, and Pointwise Bochner Identities -/

section RegularityAndBochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma continuousAt_finset_sum_aux {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (x : α) (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousAt_const]
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      (Filter.Eventually.of_forall fun y ↦ (Finset.sum_insert (f := fun i ↦ f i y) ha).symm)

private lemma contMDiff_inner_mgradient_smooth {f g : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (mgradient I f y) (mgradient I g y)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact contMDiff_inner_mgradient (n := ∞) hf hg

/-- Smoothness of $x \mapsto |\nabla u(x)|^2$ for a smooth function $u$. -/
theorem contMDiff_norm_sq_mgradient_smooth {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ‖mgradient I u x‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq] using contMDiff_inner_mgradient_smooth I hu hu

/-- Smoothness of the Laplace–Beltrami operator $\Delta_g u$ for a smooth function $u$. -/
theorem contMDiff_laplaceBeltrami_smooth {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I u) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hu

/-- Continuity of the squared Hilbert–Schmidt norm $x \mapsto |\mathrm{Hess}\,u(x)|_{\mathrm{HS}}^2$
for every $C^2$ function $u$ on a smooth Riemannian manifold. -/
theorem continuous_hessianSqNorm {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    Continuous (hessianSqNorm I u) := by
  classical
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 0 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  rw [continuous_iff_continuousAt]
  intro x
  let e := trivializationAt E (TangentSpace I) x
  let c := Module.finBasis ℝ E
  let hb (i : Fin (Module.finrank ℝ E)) (y : M) : TangentSpace I y :=
    if hy : y ∈ e.baseSet then e.orthonormalBasis c ⟨y, hy⟩ i else 0
  have hb_cd (i : Fin (Module.finrank ℝ E)) : ContMDiffAt I I.tangent 0 (T% (hb i)) x :=
    (e.contMDiffOn_orthonormalBasis (I := I) (n := 0) c i).contMDiffAt
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x))
  have hterm_cd (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffAt I 𝓘(ℝ) 0 (fun y ↦ hessian I u y (hb i y) (hb j y) ^ 2) x :=
    (contMDiffAt_hessian_pair (n := 0) (m := ∞) (k := ∞) (by simp) (by simp) isOpen_univ
      hu.contMDiffOn (mem_univ x) (hb_cd i) (hb_cd j)).pow 2
  have hsum_cont : ContinuousAt
      (fun y ↦ ∑ i, ∑ j, hessian I u y (hb i y) (hb j y) ^ 2) x :=
    continuousAt_finset_sum_aux _ _ x fun i _ ↦
      continuousAt_finset_sum_aux _ _ x fun j _ ↦ (hterm_cd i j).continuousAt
  have hev : (fun y ↦ ∑ i, ∑ j, hessian I u y (hb i y) (hb j y) ^ 2) =ᶠ[𝓝 x]
      hessianSqNorm I u := by
    filter_upwards [e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x)]
      with y hy
    have hby : ∀ i, hb i y = e.orthonormalBasis c ⟨y, hy⟩ i := fun i ↦ dite_eq_left hy
    simp_rw [hby]
    exact (hessianSqNorm_eq_sum_of_orthonormalBasis I u y (e.orthonormalBasis c ⟨y, hy⟩)).symm
  exact hsum_cont.congr_of_eventuallyEq hev.symm

/-- Continuity of the Ricci quadratic form $x \mapsto \mathrm{Ric}_x(\nabla u(x), \nabla u(x))$
for every $C^2$ function $u$ on a smooth Hausdorff Riemannian manifold. -/
theorem continuous_ricciTensor_mgradient [T2Space M] {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    Continuous (fun x ↦ (leviCivitaConnection I M).ricciTensor x
      (mgradient I u x) (mgradient I u x)) := by
  let _ : IsManifold I ((1 : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [continuous_iff_continuousAt]
  intro x
  have hU_cd1 : ContMDiffAt I I.tangent 1 (T% (mgradient I u)) x :=
    contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using hu x)
  have hU_md := hU_cd1.mdifferentiableAt one_ne_zero
  exact ((leviCivitaConnection I M).mdifferentiableAt_ricciTensor_apply hU_md hU_md).continuousAt

/-- Gradient-norm pairing identity at a point where $u$ is $C^2$:
$\langle \nabla u(x), \nabla(|\nabla u|^2)(x) \rangle =
  2\,\mathrm{Hess}\,u(x)(\nabla u(x), \nabla u(x))$. -/
theorem inner_mgradient_norm_sq_mgradient {u : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    inner ℝ (mgradient I u x) (mgradient I (fun y ↦ ‖mgradient I u y‖ ^ 2) x) =
      2 * hessian I u x (mgradient I u x) (mgradient I u x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [mgradient_norm_sq_mgradient_eq_two_smul_hessianGrad hu, two_smul, inner_add_right,
    real_inner_comm, inner_hessianGrad]
  ring

/-- Smoothness of $x \mapsto \mathrm{Hess}\,u(x)(\nabla u(x), \nabla u(x))$ for a smooth
function $u$. -/
theorem contMDiff_hessian_mgradient_self {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ hessian I u x (mgradient I u x) (mgradient I u x)) := by
  have heq : (fun x ↦ hessian I u x (mgradient I u x) (mgradient I u x)) =
      fun x ↦ (1 / 2 : ℝ) * inner ℝ (mgradient I u x)
        (mgradient I (fun y ↦ ‖mgradient I u y‖ ^ 2) x) := by
    ext x
    rw [inner_mgradient_norm_sq_mgradient I ((hu.of_le (by simp)) x)]
    ring
  rw [heq]
  exact contMDiff_const.mul
    (contMDiff_inner_mgradient_smooth I hu (contMDiff_norm_sq_mgradient_smooth I hu))

/-- Continuity of $x \mapsto \mathrm{Hess}\,u(x)(\nabla u(x), \nabla u(x))$ for a smooth
function $u$. -/
theorem continuous_hessian_mgradient_self {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    Continuous (fun x ↦ hessian I u x (mgradient I u x) (mgradient I u x)) :=
  (contMDiff_hessian_mgradient_self I hu).continuous

/-- **Pointwise Bochner identity**: For every smooth function $u$ on a smooth Hausdorff
Riemannian manifold,
$\frac{1}{2}\Delta_g |\nabla u|^2 = \langle \nabla u, \nabla \Delta_g u\rangle +
  |\mathrm{Hess}\,u|_{\mathrm{HS}}^2 + \mathrm{Ric}(\nabla u, \nabla u)$. -/
theorem bochner_laplaceBeltrami_norm_sq_mgradient [T2Space M] {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖mgradient I u y‖ ^ 2) x =
      inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) +
        hessianSqNorm I u x +
        (leviCivitaConnection I M).ricciTensor x (mgradient I u x) (mgradient I u x) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have h := laplaceBeltrami_norm_sq_mgradient hu x (stdOrthonormalBasis ℝ (TangentSpace I x))
  rw [← hessianSqNorm_def, ← inner_mgradient_right] at h
  linarith

/-- **Laplacian of the square root**: For every strictly positive $C^2$ function $u$,
$\Delta_g \sqrt{u} = \frac{1}{2}\frac{\Delta_g u}{\sqrt{u}} - \frac{|\nabla u|^2}{4 u^{3/2}}$. -/
theorem laplaceBeltrami_sqrt_eq {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hpos : ∀ y, 0 < u y) (x : M) :
    laplaceBeltrami I (fun y ↦ √(u y)) x =
      (1 / 2 : ℝ) * (laplaceBeltrami I u x / √(u x)) -
        ‖mgradient I u x‖ ^ 2 / (4 * u x ^ (3 / 2 : ℝ)) := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hsqrt_cd : ContDiffOn ℝ 2 Real.sqrt (Ioi 0) := fun t ht ↦
    (contDiffAt_id.sqrt (ne_of_gt ht)).contDiffWithinAt
  have hd_sqrt : deriv Real.sqrt =ᶠ[𝓝 (u x)] fun t ↦ (2 * √t)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds (hpos x)] with t ht
    rw [(Real.hasDerivAt_sqrt ht.ne').deriv, one_div]
  have hpow : u x ^ (3 / 2 : ℝ) = u x * √(u x) := by
    have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [h32, Real.rpow_add (hpos x), Real.rpow_one, Real.sqrt_eq_rpow]
  have hden : (2 * √(u x)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hpos x)).ne'
  have hinv : HasDerivAt (fun t : ℝ ↦ (2 * √t)⁻¹)
      (-(2 * (1 / (2 * √(u x)))) / (2 * √(u x)) ^ 2) (u x) :=
    ((Real.hasDerivAt_sqrt (hpos x).ne').const_mul 2).inv hden
  have hdd_sqrt : deriv (deriv Real.sqrt) (u x) = -(1 / (4 * u x ^ (3 / 2 : ℝ))) := by
    rw [hd_sqrt.deriv_eq, hinv.deriv, hpow]
    have hsq : √(u x) ^ 2 = u x := Real.sq_sqrt (hpos x).le
    field_simp [(hpos x).ne', (Real.sqrt_pos.mpr (hpos x)).ne']
    rw [hsq]
    ring
  have hcomp := laplaceBeltrami_comp I isOpen_Ioi hsqrt_cd hu hpos x
  change laplaceBeltrami I (fun y ↦ √(u y)) x = _ at hcomp
  rw [hcomp, (Real.hasDerivAt_sqrt (hpos x).ne').deriv, hdd_sqrt]
  ring

/-- **Trace-Hessian Cauchy–Schwarz inequality**: On an $n$-dimensional Riemannian manifold,
$(\Delta_g f(x))^2 \le n\,|\mathrm{Hess}\,f(x)|_{\mathrm{HS}}^2$. -/
theorem laplaceBeltrami_sq_le_finrank_mul_hessianSqNorm (f : M → ℝ) (x : M) :
    laplaceBeltrami I f x ^ 2 ≤ (Module.finrank ℝ E : ℝ) * hessianSqNorm I f x := by
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  rw [hessianSqNorm_def]
  exact laplaceBeltrami_sq_le_finrank_mul_sum_hessian_sq f x
    (stdOrthonormalBasis ℝ (TangentSpace I x))

section CompactVolume

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

local instance instContRiemBochnerVol :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- Any continuous real-valued function on a compact Riemannian manifold is integrable with
respect to `TauCeti.riemannianVolume`. -/
theorem integrable_continuous_compact {f : M → ℝ} (hf : Continuous f) :
    Integrable f (riemannianVolume I M) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Any continuous real-valued function on a compact Riemannian manifold belongs to $L^2$ with
respect to `TauCeti.riemannianVolume`. -/
theorem memLp_two_continuous_compact {f : M → ℝ} (hf : Continuous f) :
    MemLp f 2 (riemannianVolume I M) :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- On a compact smooth Riemannian manifold, $x \mapsto |\mathrm{Hess}\,u(x)|_{\mathrm{HS}}^2$
is integrable for every $C^2$ function $u$. -/
theorem integrable_hessianSqNorm {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    Integrable (hessianSqNorm I u) (riemannianVolume I M) :=
  integrable_continuous_compact I (continuous_hessianSqNorm I hu)

/-- On a compact smooth Hausdorff Riemannian manifold,
$x \mapsto \mathrm{Ric}_x(\nabla u(x), \nabla u(x))$ is integrable for every $C^2$ function $u$. -/
theorem integrable_ricciTensor_mgradient [T2Space M] {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    Integrable (fun x ↦ (leviCivitaConnection I M).ricciTensor x
      (mgradient I u x) (mgradient I u x)) (riemannianVolume I M) :=
  integrable_continuous_compact I (continuous_ricciTensor_mgradient I hu)

/-- **Green's integration-by-parts identity**: On a compact boundaryless Hausdorff Riemannian
manifold, for $f \in C^1$ and $u \in C^2$,
$\int_M \langle \nabla f, \nabla u \rangle\,\mathrm{dVol}_g =
  -\int_M f\,\Delta_g u\,\mathrm{dVol}_g$. -/
theorem integral_inner_mgradient_eq_neg_integral_mul_laplaceBeltrami [I.Boundaryless] [T2Space M]
    {f u : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    ∫ x, inner ℝ (mgradient I f x) (mgradient I u x) ∂riemannianVolume I M =
      -∫ x, f x * laplaceBeltrami I u x ∂riemannianVolume I M := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have h := integral_mul_laplaceBeltrami (I := I) hf (HasCompactSupport.of_compactSpace f) hu
  linarith

end CompactVolume

end RegularityAndBochner

/-! ### 3. Integral Bochner Identities for $\sqrt{u}$ and $\log u$ -/

section IntegralBochnerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma rpow_three_halves_eq_mul_sqrt {r : ℝ} (hr : 0 < r) :
    r ^ (3 / 2 : ℝ) = r * √r := by
  have h32 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [h32, Real.rpow_add hr, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma mgradient_norm_sq_div_sq {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hpos : ∀ y, 0 < u y) (x : M) :
    mgradient I (fun y ↦ ‖mgradient I u y‖ ^ 2 / u y ^ 2) x =
      (u x ^ 2)⁻¹ • mgradient I (fun y ↦ ‖mgradient I u y‖ ^ 2) x -
        (2 * ‖mgradient I u x‖ ^ 2 / u x ^ 3) • mgradient I u x := by
  have hρ_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ ‖mgradient I u y‖ ^ 2) x :=
    (contMDiff_norm_sq_mgradient_smooth I hu).mdifferentiable (by simp) x
  have hu_md : MDifferentiableAt I 𝓘(ℝ) u x := hu.mdifferentiable (by simp) x
  have husq_md : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ u y ^ 2) x :=
    (hu.pow 2).mdifferentiable (by simp) x
  rw [mgradient_div_at I hρ_md husq_md (pow_ne_zero 2 (hpos x).ne'), mgradient_sq_at I hu_md,
    smul_smul]
  congr 2
  field_simp [(hpos x).ne']

private lemma inner_mgradient_norm_sq_div_sq_right {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hpos : ∀ y, 0 < u y) (x : M) :
    inner ℝ (mgradient I u x)
        (mgradient I (fun y ↦ ‖mgradient I u y‖ ^ 2 / u y ^ 2) x) =
      2 * (hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2) -
        2 * (‖mgradient I u x‖ ^ 4 / u x ^ 3) := by
  rw [mgradient_norm_sq_div_sq I hu hpos x, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, inner_mgradient_norm_sq_mgradient I ((hu.of_le (by simp)) x),
    real_inner_self_eq_norm_sq]
  have h4 : ‖mgradient I u x‖ ^ 2 * ‖mgradient I u x‖ ^ 2 = ‖mgradient I u x‖ ^ 4 := by ring
  field_simp [(hpos x).ne']

private lemma inner_mgradient_sqrt_sqrt_step {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hpos : ∀ y, 0 < u y) (x : M) :
    inner ℝ (mgradient I (fun y ↦ √(u y)) x)
        (mgradient I (fun y ↦ laplaceBeltrami I (fun z ↦ √(u z)) y) x) =
      (1 / 4 : ℝ) * (inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x) -
        (1 / 8 : ℝ) * (‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x) -
        (1 / 4 : ℝ) * (hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2) +
        (3 / 16 : ℝ) * (‖mgradient I u x‖ ^ 4 / u x ^ 3) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hu_md : MDifferentiableAt I 𝓘(ℝ) u x := hu.mdifferentiable (by simp) x
  have hsq : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ √(u y)) := contMDiff_sqrt_of_pos I hu hpos
  have hsq_pos : ∀ y, 0 < √(u y) := fun y ↦ Real.sqrt_pos.mpr (hpos y)
  have hΔ : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I u) := contMDiff_laplaceBeltrami_smooth I hu
  have hρ : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖mgradient I u y‖ ^ 2) :=
    contMDiff_norm_sq_mgradient_smooth I hu
  have husq : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ u y * √(u y)) := hu.mul hsq
  have husq_pos : ∀ y, 0 < u y * √(u y) := fun y ↦ mul_pos (hpos y) (hsq_pos y)
  let A₁ : M → ℝ := fun y ↦ (1 / 2 : ℝ) * (laplaceBeltrami I u y / √(u y))
  let A₂ : M → ℝ := fun y ↦ (1 / 4 : ℝ) * (‖mgradient I u y‖ ^ 2 / (u y * √(u y)))
  have hA₁_cd : ContMDiff I 𝓘(ℝ) ∞ A₁ :=
    contMDiff_const.mul (contMDiff_div_pos I hΔ hsq hsq_pos)
  have hA₂_cd : ContMDiff I 𝓘(ℝ) ∞ A₂ :=
    contMDiff_const.mul (contMDiff_div_pos I hρ husq husq_pos)
  have hΔ_eq : laplaceBeltrami I (fun z ↦ √(u z)) = fun y ↦ A₁ y - A₂ y := by
    ext y
    dsimp only [A₁, A₂]
    rw [laplaceBeltrami_sqrt_eq I (hu.of_le (by simp)) hpos y,
      rpow_three_halves_eq_mul_sqrt (hpos y)]
    ring
  have hm₁ : mgradient I A₁ x =
      (1 / 2 : ℝ) • ((√(u x))⁻¹ • mgradient I (laplaceBeltrami I u) x -
        (laplaceBeltrami I u x / (2 * u x * √(u x))) • mgradient I u x) := by
    dsimp only [A₁]
    rw [mgradient_const_mul_at, mgradient_div_at I (hΔ.mdifferentiable (by simp) x)
      (hsq.mdifferentiable (by simp) x) (hsq_pos x).ne', mgradient_sqrt_of_pos I hu_md (hpos x),
      smul_smul]
    congr 3
    have hsq2 : √(u x) ^ 2 = u x := Real.sq_sqrt (hpos x).le
    field_simp [(hpos x).ne', (hsq_pos x).ne']
    rw [hsq2]
  have hm₂ : mgradient I A₂ x =
      (1 / 4 : ℝ) • ((u x * √(u x))⁻¹ • mgradient I (fun y ↦ ‖mgradient I u y‖ ^ 2) x -
        ((3 / 2 : ℝ) * ‖mgradient I u x‖ ^ 2 / (u x ^ 2 * √(u x))) • mgradient I u x) := by
    dsimp only [A₂]
    rw [mgradient_const_mul_at, mgradient_div_at I (hρ.mdifferentiable (by simp) x)
      (husq.mdifferentiable (by simp) x) (husq_pos x).ne',
      mgradient_mul_sqrt_self_of_pos I hu_md (hpos x), smul_smul]
    congr 3
    field_simp [(hpos x).ne', (hsq_pos x).ne']
  rw [hΔ_eq, mgradient_sub_at I (hA₁_cd.mdifferentiable (by simp) x)
      (hA₂_cd.mdifferentiable (by simp) x),
    mgradient_sqrt_of_pos I hu_md (hpos x), real_inner_smul_left, inner_sub_right, hm₁, hm₂,
    real_inner_smul_right, real_inner_smul_right, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    inner_mgradient_norm_sq_mgradient I ((hu.of_le (by simp)) x), real_inner_self_eq_norm_sq]
  have hsq2 : √(u x) ^ 2 = u x := Real.sq_sqrt (hpos x).le
  have h4 : ‖mgradient I u x‖ ^ 2 * ‖mgradient I u x‖ ^ 2 = ‖mgradient I u x‖ ^ 4 := by ring
  field_simp [(hpos x).ne', (hsq_pos x).ne']
  rw [hsq2]
  linarith [h4]

private lemma inner_mgradient_u_laplace_log_step {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hpos : ∀ y, 0 < u y) (x : M) :
    -inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I (fun z ↦ Real.log (u z))) x) =
      -(inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x) +
        ‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x +
        2 * (hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2) -
        2 * (‖mgradient I u x‖ ^ 4 / u x ^ 3) := by
  have hΔ : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I u) := contMDiff_laplaceBeltrami_smooth I hu
  have hρ : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ‖mgradient I u y‖ ^ 2) :=
    contMDiff_norm_sq_mgradient_smooth I hu
  let B₁ : M → ℝ := fun y ↦ laplaceBeltrami I u y / u y
  let B₂ : M → ℝ := fun y ↦ ‖mgradient I u y‖ ^ 2 / u y ^ 2
  have hB₁_cd : ContMDiff I 𝓘(ℝ) ∞ B₁ := contMDiff_div_pos I hΔ hu hpos
  have hB₂_cd : ContMDiff I 𝓘(ℝ) ∞ B₂ :=
    contMDiff_div_pos I hρ (hu.pow 2) fun y ↦ pow_pos (hpos y) 2
  have hΔ_eq : laplaceBeltrami I (fun z ↦ Real.log (u z)) = fun y ↦ B₁ y - B₂ y := by
    ext y
    exact laplaceBeltrami_log I (hu.of_le (by simp)) (fun z ↦ (hpos z).ne') y
  have hm₁ : mgradient I B₁ x =
      (u x)⁻¹ • mgradient I (laplaceBeltrami I u) x -
        (laplaceBeltrami I u x / u x ^ 2) • mgradient I u x :=
    mgradient_div_at I (hΔ.mdifferentiable (by simp) x) (hu.mdifferentiable (by simp) x)
      (hpos x).ne'
  rw [hΔ_eq, mgradient_sub_at I (hB₁_cd.mdifferentiable (by simp) x)
      (hB₂_cd.mdifferentiable (by simp) x),
    inner_sub_right, hm₁, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inner_mgradient_norm_sq_div_sq_right I hu hpos x, real_inner_self_eq_norm_sq]
  field_simp [(hpos x).ne']
  ring

section CompactBoundaryless

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

local instance instContRiemBochnerInt :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

private lemma integrable_grad_laplace_div {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hpos : ∀ y, 0 < u y) :
    Integrable (fun x ↦
        inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x)
      (riemannianVolume I M) :=
  integrable_continuous_compact I
    ((contMDiff_inner_mgradient_smooth I hu (contMDiff_laplaceBeltrami_smooth I hu)).continuous.div
      hu.continuous fun x ↦ (hpos x).ne')

private lemma integrable_hessian_mgradient_div_sq {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hpos : ∀ y, 0 < u y) :
    Integrable (fun x ↦ hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2)
      (riemannianVolume I M) :=
  integrable_continuous_compact I
    ((continuous_hessian_mgradient_self I hu).div (hu.continuous.pow 2)
      fun x ↦ pow_ne_zero 2 (hpos x).ne')

private lemma integrable_norm_mgradient_pow_four_div_cube {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hpos : ∀ y, 0 < u y) :
    Integrable (fun x ↦ ‖mgradient I u x‖ ^ 4 / u x ^ 3) (riemannianVolume I M) := by
  have hρ : Continuous (fun x ↦ ‖mgradient I u x‖ ^ 2) :=
    (contMDiff_norm_sq_mgradient_smooth I hu).continuous
  have heq : (fun x ↦ ‖mgradient I u x‖ ^ 4 / u x ^ 3) =
      fun x ↦ (‖mgradient I u x‖ ^ 2) ^ 2 / u x ^ 3 := by
    ext x
    ring
  rw [heq]
  exact integrable_continuous_compact I
    ((hρ.pow 2).div (hu.continuous.pow 3) fun x ↦ pow_ne_zero 3 (hpos x).ne')

private lemma integrable_norm_sq_mgradient_div_sq_mul_laplace {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ y, 0 < u y) :
    Integrable (fun x ↦ ‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x)
      (riemannianVolume I M) :=
  integrable_continuous_compact I
    (((contMDiff_norm_sq_mgradient_smooth I hu).continuous.div (hu.continuous.pow 2)
      fun x ↦ pow_ne_zero 2 (hpos x).ne').mul (contMDiff_laplaceBeltrami_smooth I hu).continuous)

private lemma integrable_ricciTensor_mgradient_div [T2Space M] {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ y, 0 < u y) :
    Integrable (fun x ↦ (leviCivitaConnection I M).ricciTensor x
        (mgradient I u x) (mgradient I u x) / u x)
      (riemannianVolume I M) :=
  integrable_continuous_compact I
    ((continuous_ricciTensor_mgradient I (hu.of_le (by simp))).div hu.continuous
      fun x ↦ (hpos x).ne')

variable [I.Boundaryless] [T2Space M]

/-- **Gradient-Laplacian integration-by-parts identity**: For a strictly positive smooth function
$u$ on a compact boundaryless Riemannian manifold,
$\int_M \frac{|\nabla u|^2}{u^2}\Delta_g u\,\mathrm{dVol}_g =
  -2\int_M \frac{\mathrm{Hess}\,u(\nabla u,\nabla u)}{u^2}\,\mathrm{dVol}_g
  + 2\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g$. -/
theorem integral_norm_sq_mgradient_div_sq_mul_laplaceBeltrami {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, ‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x ∂riemannianVolume I M =
      -2 * ∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2
          ∂riemannianVolume I M +
        2 * ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M := by
  let φ : M → ℝ := fun y ↦ ‖mgradient I u y‖ ^ 2 / u y ^ 2
  have hφ_cd : ContMDiff I 𝓘(ℝ) ∞ φ :=
    contMDiff_div_pos I (contMDiff_norm_sq_mgradient_smooth I hu) (hu.pow 2)
      fun x ↦ pow_pos (hpos x) 2
  have hibp := integral_inner_mgradient_eq_neg_integral_mul_laplaceBeltrami I
    (hφ_cd.of_le (by simp)) (hu.of_le (by simp))
  have hpt : (fun x ↦ inner ℝ (mgradient I φ x) (mgradient I u x)) =
      fun x ↦ 2 * (hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2) -
        2 * (‖mgradient I u x‖ ^ 4 / u x ^ 3) := by
    ext x
    rw [real_inner_comm]
    exact inner_mgradient_norm_sq_div_sq_right I hu hpos x
  have hi1 : Integrable (fun x ↦ 2 * (hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2))
      (riemannianVolume I M) :=
    (integrable_hessian_mgradient_div_sq I hu hpos).const_mul 2
  have hi2 : Integrable (fun x ↦ 2 * (‖mgradient I u x‖ ^ 4 / u x ^ 3))
      (riemannianVolume I M) :=
    (integrable_norm_mgradient_pow_four_div_cube I hu hpos).const_mul 2
  rw [hpt, integral_sub hi1 hi2, integral_const_mul, integral_const_mul] at hibp
  dsimp only [φ] at hibp
  linarith

/-- **Bochner integral decomposition for $\sqrt{u}$**: On a compact boundaryless Hausdorff
Riemannian manifold, for every strictly positive smooth function $u$,
$\int_M |\mathrm{Hess}\,\sqrt{u}|_{\mathrm{HS}}^2\,\mathrm{dVol}_g =
  -\frac{1}{4}\int_M \frac{\langle \nabla u, \nabla\Delta_g u\rangle}{u}\,\mathrm{dVol}_g
  + \frac{1}{8}\int_M \frac{|\nabla u|^2}{u^2}\Delta_g u\,\mathrm{dVol}_g
  + \frac{1}{4}\int_M \frac{\mathrm{Hess}\,u(\nabla u,\nabla u)}{u^2}\,\mathrm{dVol}_g
  - \frac{3}{16}\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g
  - \frac{1}{4}\int_M \frac{\mathrm{Ric}(\nabla u,\nabla u)}{u}\,\mathrm{dVol}_g$. -/
theorem integral_hessianSqNorm_sqrt {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, hessianSqNorm I (fun y ↦ √(u y)) x ∂riemannianVolume I M =
      -(1 / 4 : ℝ) * ∫ x, inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x
          ∂riemannianVolume I M +
        (1 / 8 : ℝ) * ∫ x, ‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x
          ∂riemannianVolume I M +
        (1 / 4 : ℝ) * ∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2
          ∂riemannianVolume I M -
        (3 / 16 : ℝ) * ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M -
        (1 / 4 : ℝ) * ∫ x, (leviCivitaConnection I M).ricciTensor x
            (mgradient I u x) (mgradient I u x) / u x
          ∂riemannianVolume I M := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hsq : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ √(u y)) := contMDiff_sqrt_of_pos I hu hpos
  have hboch : (fun x ↦ hessianSqNorm I (fun y ↦ √(u y)) x) =
      fun x ↦ (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖mgradient I (fun z ↦ √(u z)) y‖ ^ 2) x -
        inner ℝ (mgradient I (fun y ↦ √(u y)) x)
          (mgradient I (laplaceBeltrami I (fun z ↦ √(u z))) x) -
        (leviCivitaConnection I M).ricciTensor x
          (mgradient I (fun y ↦ √(u y)) x) (mgradient I (fun y ↦ √(u y)) x) := by
    ext x
    linarith [bochner_laplaceBeltrami_norm_sq_mgradient I hsq x]
  have hricci : (fun x ↦ (leviCivitaConnection I M).ricciTensor x
        (mgradient I (fun y ↦ √(u y)) x) (mgradient I (fun y ↦ √(u y)) x)) =
      fun x ↦ (1 / 4 : ℝ) * ((leviCivitaConnection I M).ricciTensor x
          (mgradient I u x) (mgradient I u x) / u x) := by
    ext x
    rw [mgradient_sqrt_of_pos I (hu.mdifferentiable (by simp) x) (hpos x)]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hsq2 : √(u x) ^ 2 = u x := Real.sq_sqrt (hpos x).le
    field_simp [(Real.sqrt_pos.mpr (hpos x)).ne', (hpos x).ne']
    rw [hsq2]
    ring
  have hpt : (fun x ↦ hessianSqNorm I (fun y ↦ √(u y)) x) =
      fun x ↦ (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖mgradient I (fun z ↦ √(u z)) y‖ ^ 2) x +
        (-(1 / 4 : ℝ) * (inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x) +
          (1 / 8 : ℝ) * (‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x) +
          (1 / 4 : ℝ) * (hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2) -
          (3 / 16 : ℝ) * (‖mgradient I u x‖ ^ 4 / u x ^ 3) -
          (1 / 4 : ℝ) * ((leviCivitaConnection I M).ricciTensor x
            (mgradient I u x) (mgradient I u x) / u x)) := by
    ext x
    have h1 := congrFun hboch x
    have h2 := inner_mgradient_sqrt_sqrt_step I hu hpos x
    have h3 := congrFun hricci x
    linarith
  have hΔ_int : Integrable
      (fun x ↦ (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖mgradient I (fun z ↦ √(u z)) y‖ ^ 2) x)
      (riemannianVolume I M) :=
    (integrable_continuous_compact I
      (contMDiff_laplaceBeltrami_smooth I
        (contMDiff_norm_sq_mgradient_smooth I hsq)).continuous).const_mul (1 / 2 : ℝ)
  have hΔ_zero :
      ∫ x, (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖mgradient I (fun z ↦ √(u z)) y‖ ^ 2) x
          ∂riemannianVolume I M = 0 := by
    rw [integral_const_mul, integral_laplaceBeltrami_eq_zero (I := I)
        ((contMDiff_norm_sq_mgradient_smooth I hsq).of_le (by simp))
        (HasCompactSupport.of_compactSpace _),
      mul_zero]
  have hI₁ := (integrable_grad_laplace_div I hu hpos).const_mul (-(1 / 4 : ℝ))
  have hI₂ := (integrable_norm_sq_mgradient_div_sq_mul_laplace I hu hpos).const_mul (1 / 8 : ℝ)
  have hI₃ := (integrable_hessian_mgradient_div_sq I hu hpos).const_mul (1 / 4 : ℝ)
  have hI₄ := (integrable_norm_mgradient_pow_four_div_cube I hu hpos).const_mul (3 / 16 : ℝ)
  have hI₅ := (integrable_ricciTensor_mgradient_div I hu hpos).const_mul (1 / 4 : ℝ)
  have h12 : Integrable (fun x ↦
      -(1 / 4 : ℝ) * (inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x) +
        (1 / 8 : ℝ) * (‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x))
      (riemannianVolume I M) := hI₁.add hI₂
  have h123 : Integrable (fun x ↦
      -(1 / 4 : ℝ) * (inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x) +
        (1 / 8 : ℝ) * (‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x) +
        (1 / 4 : ℝ) * (hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2))
      (riemannianVolume I M) := h12.add hI₃
  have h1234 : Integrable (fun x ↦
      -(1 / 4 : ℝ) * (inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x) +
        (1 / 8 : ℝ) * (‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x) +
        (1 / 4 : ℝ) * (hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2) -
        (3 / 16 : ℝ) * (‖mgradient I u x‖ ^ 4 / u x ^ 3))
      (riemannianVolume I M) := h123.sub hI₄
  have h12345 : Integrable (fun x ↦
      -(1 / 4 : ℝ) * (inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x) +
        (1 / 8 : ℝ) * (‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x) +
        (1 / 4 : ℝ) * (hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2) -
        (3 / 16 : ℝ) * (‖mgradient I u x‖ ^ 4 / u x ^ 3) -
        (1 / 4 : ℝ) * ((leviCivitaConnection I M).ricciTensor x
          (mgradient I u x) (mgradient I u x) / u x))
      (riemannianVolume I M) := h1234.sub hI₅
  rw [hpt, integral_add hΔ_int h12345, hΔ_zero, zero_add,
    integral_sub h1234 hI₅, integral_sub h123 hI₄, integral_add h12 hI₃,
    integral_add hI₁ hI₂]
  simp only [integral_const_mul]

/-- **Simplified Bochner decomposition for $\sqrt{u}$**: Eliminates the
$u^{-2}\mathrm{Hess}\,u(\nabla u, \nabla u)$ term from `integral_hessianSqNorm_sqrt`, giving
$\int_M |\mathrm{Hess}\,\sqrt{u}|_{\mathrm{HS}}^2\,\mathrm{dVol}_g =
  -\frac{1}{4}\int_M \frac{\langle \nabla u, \nabla\Delta_g u\rangle}{u}\,\mathrm{dVol}_g
  + \frac{1}{16}\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g
  - \frac{1}{4}\int_M \frac{\mathrm{Ric}(\nabla u,\nabla u)}{u}\,\mathrm{dVol}_g$. -/
theorem integral_hessianSqNorm_sqrt_simplified {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, hessianSqNorm I (fun y ↦ √(u y)) x ∂riemannianVolume I M =
      -(1 / 4 : ℝ) * ∫ x, inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x
          ∂riemannianVolume I M +
        (1 / 16 : ℝ) * ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M -
        (1 / 4 : ℝ) * ∫ x, (leviCivitaConnection I M).ricciTensor x
            (mgradient I u x) (mgradient I u x) / u x
          ∂riemannianVolume I M := by
  have h1 := integral_hessianSqNorm_sqrt I hu hpos
  have h2 := integral_norm_sq_mgradient_div_sq_mul_laplaceBeltrami I hu hpos
  linarith

/-- **Weighted Bochner identity for $\log u$**: On a compact boundaryless Hausdorff Riemannian
manifold, for every strictly positive smooth function $u$,
$\int_M u |\mathrm{Hess}\,\log u|_{\mathrm{HS}}^2\,\mathrm{dVol}_g =
  -\int_M \frac{\langle \nabla u, \nabla \Delta_g u\rangle}{u}\,\mathrm{dVol}_g
  - \int_M \frac{\mathrm{Hess}\,u(\nabla u, \nabla u)}{u^2}\,\mathrm{dVol}_g
  + \int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g
  - \int_M \frac{\mathrm{Ric}(\nabla u, \nabla u)}{u}\,\mathrm{dVol}_g$. -/
theorem integral_mul_hessianSqNorm_log {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M =
      -∫ x, inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x
          ∂riemannianVolume I M -
        ∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2
          ∂riemannianVolume I M +
        ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M -
        ∫ x, (leviCivitaConnection I M).ricciTensor x
            (mgradient I u x) (mgradient I u x) / u x
          ∂riemannianVolume I M := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let w : M → ℝ := fun y ↦ Real.log (u y)
  have hw : ContMDiff I 𝓘(ℝ) ∞ w := contMDiff_log_of_pos I hu hpos
  have hboch : (fun x ↦ u x * hessianSqNorm I w x) =
      fun x ↦ (1 / 2 : ℝ) * (u x * laplaceBeltrami I (fun y ↦ ‖mgradient I w y‖ ^ 2) x) -
        u x * inner ℝ (mgradient I w x) (mgradient I (laplaceBeltrami I w) x) -
        u x * (leviCivitaConnection I M).ricciTensor x (mgradient I w x) (mgradient I w x) := by
    ext x
    have hb := congrArg (u x * ·) (bochner_laplaceBeltrami_norm_sq_mgradient I hw x)
    linarith
  have hnorm_w : (fun y ↦ ‖mgradient I w y‖ ^ 2) = fun y ↦ ‖mgradient I u y‖ ^ 2 / u y ^ 2 := by
    ext y
    exact norm_sq_mgradient_log_of_pos I (hu.mdifferentiable (by simp) y) (hpos y)
  have hgrad_w (x : M) : u x • mgradient I w x = mgradient I u x := by
    dsimp only [w]
    rw [mgradient_log (hu.mdifferentiable (by simp) x), smul_smul, mul_inv_cancel₀ (hpos x).ne',
      one_smul]
  have hibp_w : ∫ x, u x * laplaceBeltrami I (fun y ↦ ‖mgradient I w y‖ ^ 2) x
        ∂riemannianVolume I M =
      -∫ x, 2 * (hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2) -
          2 * (‖mgradient I u x‖ ^ 4 / u x ^ 3) ∂riemannianVolume I M := by
    have h := integral_inner_mgradient_eq_neg_integral_mul_laplaceBeltrami I
      (hu.of_le (by simp)) ((contMDiff_norm_sq_mgradient_smooth I hw).of_le (by simp))
    have hpt : (fun x ↦ inner ℝ (mgradient I u x) (mgradient I (fun y ↦ ‖mgradient I w y‖ ^ 2) x)) =
        fun x ↦ 2 * (hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2) -
          2 * (‖mgradient I u x‖ ^ 4 / u x ^ 3) := by
      ext x
      rw [hnorm_w]
      exact inner_mgradient_norm_sq_div_sq_right I hu hpos x
    rw [hpt] at h
    linarith
  have hterm1 : (1 / 2 : ℝ) * ∫ x, u x * laplaceBeltrami I (fun y ↦ ‖mgradient I w y‖ ^ 2) x
        ∂riemannianVolume I M =
      -∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2 ∂riemannianVolume I M +
        ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M := by
    rw [hibp_w,
      integral_sub ((integrable_hessian_mgradient_div_sq I hu hpos).const_mul 2)
        ((integrable_norm_mgradient_pow_four_div_cube I hu hpos).const_mul 2),
      integral_const_mul, integral_const_mul]
    ring
  have hterm2_pt : (fun x ↦
        -(u x * inner ℝ (mgradient I w x) (mgradient I (laplaceBeltrami I w) x))) =
      fun x ↦ -(inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x) +
        ‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x +
        2 * (hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2) -
        2 * (‖mgradient I u x‖ ^ 4 / u x ^ 3) := by
    ext x
    calc
      -(u x * inner ℝ (mgradient I w x) (mgradient I (laplaceBeltrami I w) x))
          = -inner ℝ (u x • mgradient I w x) (mgradient I (laplaceBeltrami I w) x) := by
            rw [real_inner_smul_left]
      _ = -inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I w) x) := by rw [hgrad_w x]
      _ = _ := inner_mgradient_u_laplace_log_step I hu hpos x
  have hterm3_pt : (fun x ↦
        -(u x * (leviCivitaConnection I M).ricciTensor x (mgradient I w x) (mgradient I w x))) =
      fun x ↦ -((leviCivitaConnection I M).ricciTensor x
          (mgradient I u x) (mgradient I u x) / u x) := by
    ext x
    dsimp only [w]
    rw [mgradient_log (hu.mdifferentiable (by simp) x)]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp [(hpos x).ne']
  have hint_b1 : Integrable
      (fun x ↦ (1 / 2 : ℝ) * (u x * laplaceBeltrami I (fun y ↦ ‖mgradient I w y‖ ^ 2) x))
      (riemannianVolume I M) :=
    (integrable_continuous_compact I
      (hu.continuous.mul (contMDiff_laplaceBeltrami_smooth I
        (contMDiff_norm_sq_mgradient_smooth I hw)).continuous)).const_mul (1 / 2 : ℝ)
  have hint_b2 : Integrable
      (fun x ↦ -(u x * inner ℝ (mgradient I w x) (mgradient I (laplaceBeltrami I w) x)))
      (riemannianVolume I M) :=
    (integrable_continuous_compact I
      (hu.continuous.mul
        (contMDiff_inner_mgradient_smooth I hw
          (contMDiff_laplaceBeltrami_smooth I hw)).continuous)).neg
  have hint_b3 : Integrable
      (fun x ↦ -(u x * (leviCivitaConnection I M).ricciTensor x
        (mgradient I w x) (mgradient I w x)))
      (riemannianVolume I M) :=
    (integrable_continuous_compact I
      (hu.continuous.mul (continuous_ricciTensor_mgradient I (hw.of_le (by simp))))).neg
  have hsplit : ∫ x, u x * hessianSqNorm I w x ∂riemannianVolume I M =
      (1 / 2 : ℝ) * ∫ x, u x * laplaceBeltrami I (fun y ↦ ‖mgradient I w y‖ ^ 2) x
          ∂riemannianVolume I M +
        (∫ x, -(u x * inner ℝ (mgradient I w x) (mgradient I (laplaceBeltrami I w) x))
          ∂riemannianVolume I M +
        ∫ x, -(u x * (leviCivitaConnection I M).ricciTensor x (mgradient I w x) (mgradient I w x))
          ∂riemannianVolume I M) := by
    have heq : (fun x ↦ u x * hessianSqNorm I w x) =
        fun x ↦ (1 / 2 : ℝ) * (u x * laplaceBeltrami I (fun y ↦ ‖mgradient I w y‖ ^ 2) x) +
          (-(u x * inner ℝ (mgradient I w x) (mgradient I (laplaceBeltrami I w) x)) +
            -(u x * (leviCivitaConnection I M).ricciTensor x
              (mgradient I w x) (mgradient I w x))) := by
      ext x
      have h1 := congrFun hboch x
      linarith
    have hint_b23 : Integrable (fun x ↦
        -(u x * inner ℝ (mgradient I w x) (mgradient I (laplaceBeltrami I w) x)) +
          -(u x * (leviCivitaConnection I M).ricciTensor x (mgradient I w x) (mgradient I w x)))
        (riemannianVolume I M) := hint_b2.add hint_b3
    rw [heq, integral_add hint_b1 hint_b23,
      integral_add hint_b2 hint_b3, integral_const_mul]
  have hterm2_int : ∫ x, -(u x * inner ℝ (mgradient I w x) (mgradient I (laplaceBeltrami I w) x))
        ∂riemannianVolume I M =
      -(∫ x, inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x
          ∂riemannianVolume I M) +
        ∫ x, ‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x ∂riemannianVolume I M +
        2 * ∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2
          ∂riemannianVolume I M -
        2 * ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M := by
    have hI₁ : Integrable
        (fun x ↦ -(inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x))
        (riemannianVolume I M) := (integrable_grad_laplace_div I hu hpos).neg
    have hI₂ := integrable_norm_sq_mgradient_div_sq_mul_laplace I hu hpos
    have hI₃ := (integrable_hessian_mgradient_div_sq I hu hpos).const_mul 2
    have hI₄ := (integrable_norm_mgradient_pow_four_div_cube I hu hpos).const_mul 2
    have h12 : Integrable (fun x ↦
        -(inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x) +
          ‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x)
        (riemannianVolume I M) := hI₁.add hI₂
    have h123 : Integrable (fun x ↦
        -(inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x) +
          ‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x +
          2 * (hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2))
        (riemannianVolume I M) := h12.add hI₃
    rw [hterm2_pt, integral_sub h123 hI₄, integral_add h12 hI₃,
      integral_add hI₁ hI₂, integral_neg, integral_const_mul, integral_const_mul]
  have hterm3_int : ∫ x, -(u x *
        (leviCivitaConnection I M).ricciTensor x (mgradient I w x) (mgradient I w x))
        ∂riemannianVolume I M =
      -∫ x, (leviCivitaConnection I M).ricciTensor x (mgradient I u x) (mgradient I u x) / u x
        ∂riemannianVolume I M := by
    rw [hterm3_pt, integral_neg]
  have h2 := integral_norm_sq_mgradient_div_sq_mul_laplaceBeltrami I hu hpos
  dsimp only [w] at hsplit hterm1 hterm2_int hterm3_int
  linarith

/-- **Ricci-free Hessian comparison identity**: Eliminates both the gradient-Laplacian and Ricci
curvature terms between the $\sqrt{u}$ and $\log u$ Bochner decompositions, yielding
$\int_M |\mathrm{Hess}\,\sqrt{u}|_{\mathrm{HS}}^2\,\mathrm{dVol}_g =
  \frac{1}{4}\int_M u|\mathrm{Hess}\,\log u|_{\mathrm{HS}}^2\,\mathrm{dVol}_g
  + \frac{1}{4}\int_M \frac{\mathrm{Hess}\,u(\nabla u, \nabla u)}{u^2}\,\mathrm{dVol}_g
  - \frac{3}{16}\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g$. -/
theorem integral_hessianSqNorm_sqrt_eq_comparison {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, hessianSqNorm I (fun y ↦ √(u y)) x ∂riemannianVolume I M =
      (1 / 4 : ℝ) * ∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M +
        (1 / 4 : ℝ) * ∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2
          ∂riemannianVolume I M -
        (3 / 16 : ℝ) * ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M := by
  have h3 := integral_hessianSqNorm_sqrt_simplified I hu hpos
  have h4 := integral_mul_hessianSqNorm_log I hu hpos
  linarith

/-- **Fourth-power gradient integral identity in logarithmic variables**: For every strictly
positive smooth function $u$ on a compact boundaryless Riemannian manifold,
$\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g =
  -\int_M u\,\Delta_g(\log u)\,|\nabla \log u|^2\,\mathrm{dVol}_g
  - 2\int_M u\,\mathrm{Hess}(\log u)(\nabla \log u, \nabla \log u)\,\mathrm{dVol}_g$. -/
theorem integral_norm_mgradient_pow_four_div_cube_eq {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M =
      -∫ x, u x * laplaceBeltrami I (fun y ↦ Real.log (u y)) x *
          ‖mgradient I (fun y ↦ Real.log (u y)) x‖ ^ 2 ∂riemannianVolume I M -
        2 * ∫ x, u x * hessian I (fun y ↦ Real.log (u y)) x
            (mgradient I (fun y ↦ Real.log (u y)) x) (mgradient I (fun y ↦ Real.log (u y)) x)
          ∂riemannianVolume I M := by
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let w : M → ℝ := fun y ↦ Real.log (u y)
  have hw : ContMDiff I 𝓘(ℝ) ∞ w := contMDiff_log_of_pos I hu hpos
  let ρw : M → ℝ := fun y ↦ ‖mgradient I w y‖ ^ 2
  have hρw : ContMDiff I 𝓘(ℝ) ∞ ρw := contMDiff_norm_sq_mgradient_smooth I hw
  let f : M → ℝ := fun y ↦ u y * ρw y
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := hu.mul hρw
  have hibp := integral_inner_mgradient_eq_neg_integral_mul_laplaceBeltrami I
    (hf.of_le (by simp)) (hw.of_le (by simp))
  have hpt : (fun x ↦ inner ℝ (mgradient I f x) (mgradient I w x)) =
      fun x ↦ ‖mgradient I u x‖ ^ 4 / u x ^ 3 +
        2 * (u x * hessian I w x (mgradient I w x) (mgradient I w x)) := by
    ext x
    have hgrad_f : mgradient I f x = u x • mgradient I ρw x + ρw x • mgradient I u x :=
      mgradient_mul_at I (hu.mdifferentiable (by simp) x) (hρw.mdifferentiable (by simp) x)
    have hgw : mgradient I w x = (u x)⁻¹ • mgradient I u x :=
      mgradient_log (hu.mdifferentiable (by simp) x)
    have hinner1 : inner ℝ (mgradient I u x) (mgradient I w x) =
        ‖mgradient I u x‖ ^ 2 / u x := by
      rw [hgw, real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_mul_inv, mul_comm]
    have hρw_eq : ρw x = ‖mgradient I u x‖ ^ 2 / u x ^ 2 :=
      norm_sq_mgradient_log_of_pos I (hu.mdifferentiable (by simp) x) (hpos x)
    have hinner2 : inner ℝ (mgradient I ρw x) (mgradient I w x) =
        2 * hessian I w x (mgradient I w x) (mgradient I w x) := by
      rw [real_inner_comm]
      exact inner_mgradient_norm_sq_mgradient I ((hw.of_le (by simp)) x)
    rw [hgrad_f, inner_add_left, real_inner_smul_left, real_inner_smul_left, hinner2, hinner1,
      hρw_eq]
    have h4 : ‖mgradient I u x‖ ^ 2 * ‖mgradient I u x‖ ^ 2 = ‖mgradient I u x‖ ^ 4 := by ring
    field_simp [(hpos x).ne']
    linarith [h4]
  have hint_t1 := integrable_norm_mgradient_pow_four_div_cube I hu hpos
  have hint_t2 : Integrable
      (fun x ↦ 2 * (u x * hessian I w x (mgradient I w x) (mgradient I w x)))
      (riemannianVolume I M) :=
    (integrable_continuous_compact I
      (hu.continuous.mul (continuous_hessian_mgradient_self I hw))).const_mul 2
  have hmul_eq : (fun x ↦ f x * laplaceBeltrami I w x) =
      fun x ↦ u x * laplaceBeltrami I w x * ‖mgradient I w x‖ ^ 2 := by
    ext x
    dsimp only [f, ρw]
    ring
  rw [hpt, integral_add hint_t1 hint_t2, integral_const_mul, hmul_eq] at hibp
  linarith

/-- **Hessian-gradient integral identity via $\Delta_g(\log u)$**: For every strictly positive
smooth function $u$ on a compact boundaryless Riemannian manifold,
$\int_M \frac{\mathrm{Hess}\,u(\nabla u, \nabla u)}{u^2}\,\mathrm{dVol}_g =
  \frac{1}{2}\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g
  - \frac{1}{2}\int_M \Delta_g(\log u)\,\frac{|\nabla u|^2}{u}\,\mathrm{dVol}_g$. -/
theorem integral_hessian_mgradient_div_sq_eq {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2 ∂riemannianVolume I M =
      (1 / 2 : ℝ) * ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M -
        (1 / 2 : ℝ) * ∫ x, laplaceBeltrami I (fun y ↦ Real.log (u y)) x *
            (‖mgradient I u x‖ ^ 2 / u x) ∂riemannianVolume I M := by
  have hpt : (fun x ↦ ‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x) =
      fun x ↦ laplaceBeltrami I (fun y ↦ Real.log (u y)) x * (‖mgradient I u x‖ ^ 2 / u x) +
        ‖mgradient I u x‖ ^ 4 / u x ^ 3 := by
    ext x
    rw [laplaceBeltrami_log I (hu.of_le (by simp)) (fun y ↦ (hpos y).ne') x]
    have h4 : ‖mgradient I u x‖ ^ 2 * ‖mgradient I u x‖ ^ 2 = ‖mgradient I u x‖ ^ 4 := by ring
    field_simp [(hpos x).ne']
    linarith [h4]
  have hint1 : Integrable
      (fun x ↦ laplaceBeltrami I (fun y ↦ Real.log (u y)) x * (‖mgradient I u x‖ ^ 2 / u x))
      (riemannianVolume I M) :=
    integrable_continuous_compact I
      ((contMDiff_laplaceBeltrami_smooth I (contMDiff_log_of_pos I hu hpos)).continuous.mul
        ((contMDiff_norm_sq_mgradient_smooth I hu).continuous.div hu.continuous
          fun x ↦ (hpos x).ne'))
  have hint2 := integrable_norm_mgradient_pow_four_div_cube I hu hpos
  have h2 := integral_norm_sq_mgradient_div_sq_mul_laplaceBeltrami I hu hpos
  rw [hpt, integral_add hint1 hint2] at h2
  linarith

end CompactBoundaryless

end IntegralBochnerIdentities

end RiemannianGeometry
