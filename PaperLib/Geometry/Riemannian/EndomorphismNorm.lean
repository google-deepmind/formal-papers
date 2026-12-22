/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.VectorFieldEnergy
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Intrinsic Endomorphism Norm and Metric Duality on Inner Product Spaces

This module develops the metric musical isomorphism and basis-independent squared norm of linear
endomorphisms on finite-dimensional real inner product spaces, together with their identification
with the Riemannian Hessian on tangent spaces of smooth manifolds (proved under standard Lean
axioms):

1. **Metric duality isomorphism**: `RiemannianGeometry.metricDualEquiv`
   ($g : V \simeq_{\mathbb{R}} V^*$, $v \mapsto \langle v, \cdot \rangle$), with simp-normal-form
   evaluation and inverse pairing identities `metricDualEquiv_apply` and
   `metricDualEquiv_symm_inner`.
2. **Basis-independent endomorphism norm**: `RiemannianGeometry.endomorphismSqNorm`
   ($|A|^2 := \mathrm{tr}(g^{-1} \circ A^* \circ g \circ A)$), proved equal to
   $\mathrm{tr}(A^{\mathrm{adj}} \circ A)$ (`endomorphismSqNorm_eq_trace_adjoint_comp`), the
   Hilbert–Schmidt self-pairing `Riemannian.tensorInner A A` (`endomorphismSqNorm_eq_tensorInner`),
   and the orthonormal-frame sum $\sum_{i, j} \langle A b_i, b_j \rangle^2$
   (`endomorphismSqNorm_eq_sum_of_orthonormalBasis`), along with nonnegativity
   (`endomorphismSqNorm_nonneg`).
3. **Riemannian Hessian bridge**: On each tangent space $T_x M$ of a $C^2$ Riemannian manifold,
   `endomorphismSqNorm_leviCivita_mgradient_eq_hessianSqNorm` identifies
   $|\nabla^{\mathrm{LC}} (\mathrm{grad}\, u)_x|^2$ with `TauCeti.Manifold.hessianSqNorm I u x`,
   and `metricDualEquiv_leviCivita_mgradient_apply` proves
   $g((\nabla^{\mathrm{LC}}_Y \mathrm{grad}\, u)_x, X) = \mathrm{Hess}\, u(X, Y)$ for $C^2$
   functions $u$.

## Main declarations

* `RiemannianGeometry.metricDualEquiv`, `RiemannianGeometry.metricDualEquiv_apply`,
  `RiemannianGeometry.metricDualEquiv_symm_inner`
* `RiemannianGeometry.endomorphismSqNorm`, `RiemannianGeometry.endomorphismSqNorm_def`,
  `RiemannianGeometry.endomorphismSqNorm_eq_trace_adjoint_comp`,
  `RiemannianGeometry.endomorphismSqNorm_eq_tensorInner`,
  `RiemannianGeometry.endomorphismSqNorm_eq_sum_of_orthonormalBasis`,
  `RiemannianGeometry.endomorphismSqNorm_nonneg`
* `RiemannianGeometry.endomorphismSqNorm_leviCivita_mgradient_eq_hessianSqNorm`,
  `RiemannianGeometry.metricDualEquiv_leviCivita_mgradient_apply`

## References

* Tomasz Cieślak, Michał Gaczkowski, Wojciech Kryński, *A functional inequality between Hessians
  in spaces with non-zero curvature*, arXiv:2506.07292 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold MeasureTheory Metric Module
  TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

noncomputable section

namespace RiemannianGeometry

/-! ### 1. Metric duality and intrinsic endomorphism norm -/

section InnerProductEndomorphism

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The metric duality isomorphism $g : V \simeq_{\mathbb{R}} V^*$ on a finite-dimensional real
inner product space, sending $v$ to the covector $w \mapsto \langle v, w \rangle$. -/
def metricDualEquiv : V ≃ₗ[ℝ] Module.Dual ℝ V where
  toFun v := (innerSL ℝ v).toLinearMap
  invFun φ := (InnerProductSpace.toDual ℝ V).symm φ.toContinuousLinearMap
  map_add' _ _ := by ext u; simp
  map_smul' _ _ := by ext u; simp
  left_inv v := by
    apply (InnerProductSpace.toDual ℝ V).injective
    ext u
    simp [InnerProductSpace.toDual_apply_apply]
  right_inv φ := by
    ext u
    have h := (InnerProductSpace.toDual ℝ V).apply_symm_apply φ.toContinuousLinearMap
    exact DFunLike.congr_fun h u

/-- Evaluation of the metric dual covector $g(v)(w) = \langle v, w \rangle$. -/
@[simp, grind =]
theorem metricDualEquiv_apply (v w : V) : metricDualEquiv v w = inner ℝ v w := by
  rfl

/-- Inverse metric duality pairing $\langle g^{-1}(\varphi), u \rangle = \varphi(u)$. -/
@[simp, grind =]
theorem metricDualEquiv_symm_inner (φ : Module.Dual ℝ V) (u : V) :
    inner ℝ (metricDualEquiv.symm φ) u = φ u := by
  have h := metricDualEquiv.apply_symm_apply φ
  exact LinearMap.congr_fun h u

private lemma metricDualEquiv_symm_comp_dualMap_comp (A : V →ₗ[ℝ] V) :
    (metricDualEquiv.symm.toLinearMap ∘ₗ A.dualMap) ∘ₗ metricDualEquiv.toLinearMap =
      LinearMap.adjoint A := by
  ext v
  refine ext_inner_right ℝ fun u ↦ ?_
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [metricDualEquiv_symm_inner, LinearMap.dualMap_apply, metricDualEquiv_apply,
    LinearMap.adjoint_inner_left]

/-- The basis-independent squared endomorphism norm
$|A|^2 := \mathrm{tr}\left(g^{-1} \circ A^* \circ g \circ A\right)$ for a linear endomorphism
$A : V \to_{\mathbb{R}} V$ of a finite-dimensional real inner product space. -/
def endomorphismSqNorm (A : V →ₗ[ℝ] V) : ℝ :=
  LinearMap.trace ℝ V
    (((metricDualEquiv.symm.toLinearMap ∘ₗ A.dualMap) ∘ₗ metricDualEquiv.toLinearMap) ∘ₗ A)

/-- Definitional unfolding of `RiemannianGeometry.endomorphismSqNorm`. -/
theorem endomorphismSqNorm_def (A : V →ₗ[ℝ] V) :
    endomorphismSqNorm A =
      LinearMap.trace ℝ V
        (((metricDualEquiv.symm.toLinearMap ∘ₗ A.dualMap) ∘ₗ
          metricDualEquiv.toLinearMap) ∘ₗ A) := by
  rfl

/-- Intrinsic Hilbert-space trace formula $|A|^2 = \mathrm{tr}(A^{\mathrm{adj}} \circ A)$. -/
theorem endomorphismSqNorm_eq_trace_adjoint_comp (A : V →ₗ[ℝ] V) :
    endomorphismSqNorm A = LinearMap.trace ℝ V (LinearMap.adjoint A ∘ₗ A) := by
  rw [endomorphismSqNorm_def, metricDualEquiv_symm_comp_dualMap_comp]

/-- Orthonormal-basis expansion $|A|^2 = \sum_{i, j} \langle A b_i, b_j \rangle^2$. -/
theorem endomorphismSqNorm_eq_sum_of_orthonormalBasis (A : V →ₗ[ℝ] V)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    endomorphismSqNorm A = ∑ i, ∑ j, inner ℝ (A (b i)) (b j) ^ 2 := by
  rw [endomorphismSqNorm_eq_trace_adjoint_comp, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, ← b.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (b j), sq]

/-- Agreement with the canonical Hilbert–Schmidt self-pairing `Riemannian.tensorInner A A`. -/
theorem endomorphismSqNorm_eq_tensorInner (A : V →ₗ[ℝ] V) :
    endomorphismSqNorm A = Riemannian.tensorInner A A := by
  rw [endomorphismSqNorm_eq_sum_of_orthonormalBasis A (stdOrthonormalBasis ℝ V),
    Riemannian.tensorInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sq]

/-- Nonnegativity $|A|^2 \ge 0$ of the squared endomorphism norm. -/
theorem endomorphismSqNorm_nonneg (A : V →ₗ[ℝ] V) : 0 ≤ endomorphismSqNorm A := by
  rw [endomorphismSqNorm_eq_sum_of_orthonormalBasis A (stdOrthonormalBasis ℝ V)]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end InnerProductEndomorphism

/-! ### 2. Compatibility with the Riemannian Hessian on tangent spaces -/

section RiemannianHessianBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- On the Levi-Civita covariant derivative of $\mathrm{grad}\, u$, `endomorphismSqNorm` agrees
pointwise with `TauCeti.Manifold.hessianSqNorm`. -/
theorem endomorphismSqNorm_leviCivita_mgradient_eq_hessianSqNorm (u : M → ℝ) (x : M) :
    endomorphismSqNorm ((leviCivitaConnection I M (mgradient I u) x).toLinearMap) =
      hessianSqNorm I u x := by
  rw [endomorphismSqNorm_eq_sum_of_orthonormalBasis _ (stdOrthonormalBasis ℝ (TangentSpace I x)),
    hessianSqNorm_def]
  simp_rw [ContinuousLinearMap.coe_coe, I.hessian_eq_inner_leviCivitaConnection_mgradient]

/-- Metric duality identifies the $(1, 1)$-Hessian endomorphism $Y \mapsto \nabla^{\mathrm{LC}}_Y
\mathrm{grad}\, u$ with the symmetric $(0, 2)$-Hessian bilinear form:
$g((\nabla^{\mathrm{LC}}_Y \mathrm{grad}\, u)_x, X) = \mathrm{Hess}\, u(X, Y)$. -/
theorem metricDualEquiv_leviCivita_mgradient_apply {u : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) (X Y : TangentSpace I x) :
    metricDualEquiv ((leviCivitaConnection I M (mgradient I u) x) Y) X =
      hessian I u x X Y := by
  rw [metricDualEquiv_apply, ← I.hessian_eq_inner_leviCivitaConnection_mgradient,
    hessian_symm x hu X Y]

end RiemannianHessianBridge

end RiemannianGeometry
