/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.DifferentialGeometry.ConformalKilling
public import PaperLib.Geometry.PseudoRiemannian.ConformalCalculus
public import PaperLib.Geometry.PseudoRiemannian.ContractedBianchi
public import PaperLib.Geometry.PseudoRiemannian.Soliton

import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Connection
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.SMul
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Second
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.BilinearTensor.Trace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.SecondCovariantDerivative
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Pseudo-Riemannian Collineations, Shear Decomposition, and Yano Calculus

Irreducible `(0, 2)` trace/shear/skew decomposition of `∇V`, generic metric collineations
(conformal Killing, homothetic, special conformal Killing, and gradient Killing fields), Yano's
connection Lie-derivative commutation calculus, affine and projective collineations (including the
Yano tensor characterization and gradient-field constructions), and 4D Minkowski
witnesses on `TauCeti.Manifold.ContMDiffNondegenerateMetric`.

## Main declarations

- `PseudoRiemannian.covDerivForm`, `conformalFactor`, `shearForm`, `skewDerivForm`,
  `covDerivForm_eq_add`, `lieDerivMetric_eq_two_smul_add`.
- `PseudoRiemannian.IsConformalKillingFieldWith`, `IsConformalKillingField`,
  `IsHomotheticFieldWith`, `IsHomotheticField`, `IsSpecialConformalKillingFieldWith`,
  `IsSpecialConformalKillingField`, `IsGradientKillingField`.
- `PseudoRiemannian.lieDerivConnTensor`, `lieDerivConnTensor_comm`,
  `derivBilinearTensor_lieDerivMetric`, `two_mul_apply_lieDerivConnTensor`,
  `trace_lieDerivConnTensor_eq_mvfderiv_divVec`.
- `PseudoRiemannian.IsAffineCollineation`, `IsProjectiveCollineationWith`,
  `IsProjectiveCollineation`, `IsSpecialProjectiveCollineationWith`,
  `IsSpecialProjectiveCollineation`, `isAffineCollineation_smul_lorentzGrad`,
  `isProjectiveCollineationWith_iff_mvfderiv_conformalFactor_and_derivBilinearTensor_shearForm`,
  `isSpecialProjectiveCollineationWith_smul_lorentzGrad_of_isHomotheticField`.
- `PseudoRiemannian.isGradientKillingField_minkowskiMetric4_coord`,
  `isHomotheticFieldWith_minkowskiMetric4_radial`, `isAffineCollineation_minkowskiMetric4_quad`,
  `isSpecialProjectiveCollineationWith_minkowskiMetric4_quad`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open TauCeti.Manifold (ContMDiffNondegenerateMetric divVec lorentzGrad minkowskiBilin4CLM
  minkowskiEulerVec minkowskiMetric4)
open scoped ContDiff Manifold Topology

noncomputable section

namespace PseudoRiemannian

private theorem mvfderiv_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (c : ℝ) (f : M → ℝ) (x : M) :
    mvfderiv I (fun y ↦ c * f y) x = c • mvfderiv I f x :=
  TauCeti.mvfderiv_const_smul_field f x c

/-! ### 1. Covariant Derivative `(0, 2)` Tensor and Trace-Shear-Skew Decomposition -/

section Decomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The **covariant derivative `(0, 2)` tensor** `(u, v) ↦ g_x(∇_v V, u)` of `V`. -/
def covDerivForm (V : Π y : M, TangentSpace I y) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (g x).toBilinForm.compRight (g.leviCivitaConnection V x).toLinearMap
/-- Definitional unfolding of `covDerivForm`. -/
theorem covDerivForm_def (V : Π y : M, TangentSpace I y) (x : M) :
    covDerivForm g V x =
      (g x).toBilinForm.compRight (g.leviCivitaConnection V x).toLinearMap := by rfl
/-- Pointwise evaluation `covDerivForm g V x u v = g_x(∇_v V, u)`. -/
@[simp, grind =] theorem covDerivForm_apply (V : Π y : M, TangentSpace I y) (x : M)
    (u v : TangentSpace I x) :
    covDerivForm g V x u v = g x (g.leviCivitaConnection V x v) u := g.apply_comm x u _
/-- For a smooth function `φ`, `covDerivForm g (lorentzGrad g φ) x = g.hessian φ x`. -/
theorem covDerivForm_lorentzGrad {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (x : M) :
    covDerivForm g (lorentzGrad g φ) x = g.hessian φ x := by
  ext u v; rw [covDerivForm_apply, ← g.hessian_apply, g.hessian_comm hφ x v u]
/-- The metric trace of `covDerivForm g V x` equals `divVec g.leviCivitaConnection V x`. -/
@[simp] theorem metricTrace_covDerivForm (V : Π y : M, TangentSpace I y) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (covDerivForm g V x) =
      divVec g.leviCivitaConnection V x := by
  rw [covDerivForm_def, LinearMap.BilinForm.metricTrace_compRight (g.symm x),
    TauCeti.Manifold.divVec_def]

/-- The **normalized divergence / conformal factor** `ψ(x) = div_g(V)(x) / dim E`. -/
def conformalFactor (V : Π y : M, TangentSpace I y) (x : M) : ℝ :=
  divVec g.leviCivitaConnection V x / (Module.finrank ℝ E : ℝ)
/-- Definitional unfolding of `conformalFactor`. -/
theorem conformalFactor_def (V : Π y : M, TangentSpace I y) (x : M) :
    conformalFactor g V x = divVec g.leviCivitaConnection V x / (Module.finrank ℝ E : ℝ) := by
  rfl
/-- Expression of `conformalFactor` as the normalized metric trace of `covDerivForm`. -/
theorem conformalFactor_eq_metricTrace_covDerivForm_div (V : Π y : M, TangentSpace I y) (x : M) :
    conformalFactor g V x =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (covDerivForm g V x) /
        (Module.finrank ℝ E : ℝ) := by
  rw [conformalFactor_def, metricTrace_covDerivForm]
/-- The conformal factor of the zero vector field vanishes identically. -/
@[simp] theorem conformalFactor_zero (x : M) :
    conformalFactor g (0 : Π y : M, TangentSpace I y) x = 0 := by
  rw [conformalFactor_def, TauCeti.Manifold.divVec_zero, zero_div]
/-- Smoothness of `conformalFactor g V` for any `C^∞` vector field `V`. -/
theorem contMDiff_conformalFactor {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) :
    ContMDiff I 𝓘(ℝ) ∞ (conformalFactor g V) :=
  ((g.contMDiff_divVec le_rfl (by simpa using hV)).mul
    (contMDiff_const (c := (Module.finrank ℝ E : ℝ)⁻¹))).congr fun x ↦ by
      rw [Pi.mul_apply, conformalFactor_def, div_eq_mul_inv]

private theorem mvfderiv_conformalFactor (V : Π y : M, TangentSpace I y) (x : M) :
    mvfderiv I (conformalFactor g V) x =
      (Module.finrank ℝ E : ℝ)⁻¹ • mvfderiv I (divVec g.leviCivitaConnection V) x := by
  rw [show conformalFactor g V =
      fun y ↦ (Module.finrank ℝ E : ℝ)⁻¹ * divVec g.leviCivitaConnection V y from
    funext fun y ↦ by rw [conformalFactor_def, div_eq_inv_mul], mvfderiv_const_mul]

/-- The **traceless symmetric shear bilinear form**
`H_x = (1 / 2) 𝓛_V g - conformalFactor(V)(x) g_x`. -/
def shearForm (V : Π y : M, TangentSpace I y) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (1 / 2 : ℝ) • g.lieDerivMetric g.leviCivitaConnection V x -
    conformalFactor g V x • (g x).toBilinForm
/-- Definitional unfolding of `shearForm`. -/
theorem shearForm_def (V : Π y : M, TangentSpace I y) (x : M) :
    shearForm g V x = (1 / 2 : ℝ) • g.lieDerivMetric g.leviCivitaConnection V x -
      conformalFactor g V x • (g x).toBilinForm := by rfl
/-- Pointwise evaluation of `shearForm`. -/
@[grind =] theorem shearForm_apply (V : Π y : M, TangentSpace I y) (x : M)
    (u v : TangentSpace I x) :
    shearForm g V x u v = (1 / 2 : ℝ) * g.lieDerivMetric g.leviCivitaConnection V x u v -
      conformalFactor g V x * g x u v := by rfl
/-- Symmetry of `shearForm g V x` in its two tangent arguments. -/
theorem shearForm_comm (V : Π y : M, TangentSpace I y) (x : M) (u v : TangentSpace I x) :
    shearForm g V x u v = shearForm g V x v u := by
  simp only [shearForm_apply, g.lieDerivMetric_comm _ V x u v, g.apply_comm x u v]
/-- `shearForm g V x` is a symmetric bilinear form. -/
theorem shearForm_isSymm (V : Π y : M, TangentSpace I y) (x : M) : (shearForm g V x).IsSymm :=
  ⟨shearForm_comm g V x⟩
/-- The shear form is traceless with respect to `g` in every dimension. -/
@[simp] theorem metricTrace_shearForm (V : Π y : M, TangentSpace I y) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (shearForm g V x) = 0 := by
  rw [shearForm_def, LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul, g.metricTrace_lieDerivMetric,
    LinearMap.BilinForm.metricTrace_self, TauCeti.finrank_tangentSpace, conformalFactor_def]
  by_cases hn : (Module.finrank ℝ E : ℝ) = 0
  · have : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.1
      (by rw [TauCeti.finrank_tangentSpace, Nat.cast_eq_zero.1 hn])
    have hl : (g.leviCivitaConnection V x).toLinearMap = 0 := by ext; exact Subsingleton.elim _ _
    rw [hn, TauCeti.Manifold.divVec_def, hl, map_zero]; ring
  · field_simp [hn]; ring
/-- The shear form of the zero vector field vanishes identically. -/
@[simp] theorem shearForm_zero (x : M) :
    shearForm g (0 : Π y : M, TangentSpace I y) x = 0 := by
  ext u v; simp [shearForm_apply]

/-- The **antisymmetric vorticity `(0, 2)` tensor**
`F_x(u, v) = (1 / 2) (g_x(∇_v V, u) - g_x(∇_u V, v))`. -/
def skewDerivForm (V : Π y : M, TangentSpace I y) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (1 / 2 : ℝ) • (covDerivForm g V x - (covDerivForm g V x).flip)
/-- Definitional unfolding of `skewDerivForm`. -/
theorem skewDerivForm_def (V : Π y : M, TangentSpace I y) (x : M) :
    skewDerivForm g V x = (1 / 2 : ℝ) • (covDerivForm g V x - (covDerivForm g V x).flip) := by
  rfl
/-- Pointwise evaluation `skewDerivForm g V x u v = (1 / 2) * (g_x(∇_v V, u) - g_x(∇_u V, v))`.
-/
@[grind =] theorem skewDerivForm_apply (V : Π y : M, TangentSpace I y) (x : M)
    (u v : TangentSpace I x) :
    skewDerivForm g V x u v = (1 / 2 : ℝ) * (g x (g.leviCivitaConnection V x v) u -
      g x (g.leviCivitaConnection V x u) v) := by
  rw [skewDerivForm_def]; simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * (covDerivForm g V x u v - covDerivForm g V x v u) = _
  rw [covDerivForm_apply, covDerivForm_apply]
/-- Antisymmetry of `skewDerivForm g V x`. -/
theorem skewDerivForm_antisymm (V : Π y : M, TangentSpace I y) (x : M)
    (u v : TangentSpace I x) : skewDerivForm g V x u v = -skewDerivForm g V x v u := by
  simp only [skewDerivForm_apply]; ring
/-- `skewDerivForm g V x` vanishes on the diagonal. -/
@[simp] theorem skewDerivForm_self (V : Π y : M, TangentSpace I y) (x : M)
    (u : TangentSpace I x) : skewDerivForm g V x u u = 0 := by
  simp only [skewDerivForm_apply, sub_self, mul_zero]
/-- `skewDerivForm g V x` is an alternating bilinear form. -/
theorem skewDerivForm_isAlt (V : Π y : M, TangentSpace I y) (x : M) :
    (skewDerivForm g V x).IsAlt := skewDerivForm_self g V x
/-- The metric trace of `skewDerivForm g V x` vanishes identically. -/
@[simp] theorem metricTrace_skewDerivForm (V : Π y : M, TangentSpace I y) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (skewDerivForm g V x) = 0 := by
  rw [skewDerivForm_def, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_flip (g.symm x),
    sub_self, mul_zero]
/-- For a smooth function `φ`, the vorticity `skewDerivForm g (lorentzGrad g φ)` vanishes. -/
theorem skewDerivForm_lorentzGrad {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (x : M) :
    skewDerivForm g (lorentzGrad g φ) x = 0 := by
  ext u v; rw [skewDerivForm_apply, ← g.hessian_apply, ← g.hessian_apply,
    g.hessian_comm hφ x v u]; simp
/-- The vorticity form of the zero vector field vanishes identically. -/
@[simp] theorem skewDerivForm_zero (x : M) :
    skewDerivForm g (0 : Π y : M, TangentSpace I y) x = 0 := by
  ext u v; simp [skewDerivForm_apply, g.leviCivitaConnection.zero]

/-- **Irreducible `(0, 2)` decomposition of `∇V`**:
`covDerivForm g V x = conformalFactor g V x • g_x + shearForm g V x + skewDerivForm g V x`. -/
theorem covDerivForm_eq_add (V : Π y : M, TangentSpace I y) (x : M) :
    covDerivForm g V x =
      conformalFactor g V x • (g x).toBilinForm + shearForm g V x + skewDerivForm g V x := by
  ext u v
  simp only [LinearMap.add_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
    smul_eq_mul, covDerivForm_apply, shearForm_apply, skewDerivForm_apply,
    g.lieDerivMetric_apply, g.apply_comm x u (g.leviCivitaConnection V x v)]
  ring

/-- **Symmetric Lie-derivative decomposition**:
`𝓛_V g = 2 • (conformalFactor g V x • g_x + shearForm g V x)`. -/
theorem lieDerivMetric_eq_two_smul_add (V : Π y : M, TangentSpace I y) (x : M) :
    g.lieDerivMetric g.leviCivitaConnection V x =
      (2 : ℝ) • (conformalFactor g V x • (g x).toBilinForm + shearForm g V x) := by
  ext u v
  simp only [LinearMap.smul_apply, LinearMap.add_apply, ContinuousLinearMap.toBilinForm_apply,
    smul_eq_mul, shearForm_apply]
  ring

private theorem mdifferentiableAt_lieDerivMetric_apply {V Y Z : Π y : M, TangentSpace I y}
    {x : M} (hV : CMDiff ∞ (T% V)) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap
      (Y y) (Z y)) x := by
  have hhd : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
      (g.leviCivitaConnection V y)) x :=
    ((g.instContMDiffCovariantDerivativeLeviCivita.contMDiff.contMDiff
      hV.contMDiffOn).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
  have hfun : (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap
        (Y y) (Z y)) =
      (fun y ↦ g y (g.leviCivitaConnection V y (Y y)) (Z y)) +
        fun y ↦ g y (Y y) (g.leviCivitaConnection V y (Z y)) :=
    funext fun y ↦ g.lieDerivMetric_apply g.leviCivitaConnection V y (Y y) (Z y)
  rw [hfun]
  exact (g.mdifferentiableAt_apply (by simp) (hhd.clm_bundle_apply hY) hZ).add
    (g.mdifferentiableAt_apply (by simp) hY (hhd.clm_bundle_apply hZ))

private theorem mdifferentiableAt_shearForm_apply {V Y Z : Π y : M, TangentSpace I y} {x : M}
    (hV : CMDiff ∞ (T% V)) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    MDiffAt (fun y ↦ (shearForm g V y).toContinuousBilinearMap (Y y) (Z y)) x := by
  have hfun : (fun y ↦ (shearForm g V y).toContinuousBilinearMap (Y y) (Z y)) =
      (fun y ↦ (1 / 2 : ℝ) * g.lieDerivMetric g.leviCivitaConnection V y (Y y) (Z y)) -
        fun y ↦ conformalFactor g V y * g y (Y y) (Z y) :=
    funext fun y ↦ shearForm_apply g V y (Y y) (Z y)
  rw [hfun]
  exact ((mdifferentiableAt_lieDerivMetric_apply g hV hY hZ).const_smul (1 / 2 : ℝ)).sub
    ((((contMDiff_conformalFactor g hV) x).mdifferentiableAt (by simp)).mul
      (g.mdifferentiableAt_apply (by simp) hY hZ))

private theorem derivBilinearTensor_lieDerivMetric_eq_add_shearForm
    {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) (x : M) (u v w : TangentSpace I x) :
    g.leviCivitaConnection.derivBilinearTensor
        (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap) x u v w =
      2 * mvfderiv I (conformalFactor g V) x w * g x u v +
        2 * g.leviCivitaConnection.derivBilinearTensor
          (fun y ↦ (shearForm g V y).toContinuousBilinearMap) x u v w := by
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  let U := extend E u; let W := extend E v
  have hUd := mdifferentiableAt_extend I E u; have hWd := mdifferentiableAt_extend I E v
  have hψd : MDiffAt (conformalFactor g V) x :=
    ((contMDiff_conformalFactor g hV) x).mdifferentiableAt (by simp)
  have hgUW := g.mdifferentiableAt_apply (by simp) hUd hWd
  have hHUW := mdifferentiableAt_shearForm_apply g hV hUd hWd
  have hfun : (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap
        (U y) (W y)) =
      ((2 : ℝ) • (conformalFactor g V * fun y ↦ g y (U y) (W y))) +
        ((2 : ℝ) • fun y ↦ (shearForm g V y).toContinuousBilinearMap (U y) (W y)) :=
    funext fun y ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
        LinearMap.toContinuousBilinearMap_apply, lieDerivMetric_eq_two_smul_add g V y,
        LinearMap.smul_apply, LinearMap.add_apply, ContinuousLinearMap.toBilinForm_apply]
      ring
  rw [g.leviCivitaConnection.derivBilinearTensor_apply_eq_extend
      (fun _ _ hσ hτ ↦ mdifferentiableAt_lieDerivMetric_apply g hV hσ hτ), hfun,
    mvfderiv_add ((hψd.mul hgUW).const_smul (2 : ℝ)) (hHUW.const_smul (2 : ℝ)),
    add_apply, TauCeti.mvfderiv_const_smul_field, TauCeti.mvfderiv_const_smul_field,
    smul_apply, smul_apply,
    show conformalFactor g V * (fun y ↦ g y (U y) (W y)) =
      fun y ↦ conformalFactor g V y * g y (U y) (W y) from rfl,
    mvfderiv_fun_mul hψd hgUW, add_apply, smul_apply, smul_apply,
    hcov.mvfderiv_eq hUd hWd w,
    g.leviCivitaConnection.derivBilinearTensor_apply_eq_extend
      (fun _ _ hσ hτ ↦ mdifferentiableAt_shearForm_apply g hV hσ hτ)]
  simp only [LinearMap.toContinuousBilinearMap_apply, extend_apply_self,
    lieDerivMetric_eq_two_smul_add g, LinearMap.smul_apply, LinearMap.add_apply,
    ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
  ring

end Decomposition

/-! ### 2. Conformal Killing, Homothetic, Special Conformal, and Gradient Killing Fields -/

section GenericCollineations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section ExplicitGeneric

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- A vector field `X` is a **conformal Killing vector field** with factor `ψ` if `X` is `C^∞`
and `𝓛_X g = 2 ψ g` everywhere. -/
@[expose] def IsConformalKillingFieldWith (ψ : M → ℝ) (X : Π x : M, TangentSpace I x) :
    Prop :=
  IsConformalKillingWith g g.leviCivitaConnection ψ X
/-- Definitional unfolding of `IsConformalKillingFieldWith`. -/
theorem isConformalKillingFieldWith_def (ψ : M → ℝ) (X : Π x : M, TangentSpace I x) :
    IsConformalKillingFieldWith g ψ X ↔ CMDiff ∞ (T% X) ∧
      ∀ (x : M) (u v : TangentSpace I x),
        g.lieDerivMetric g.leviCivitaConnection X x u v = 2 * ψ x * g x u v :=
  isConformalKillingWith_iff g g.leviCivitaConnection ψ X
/-- Characterization of `IsConformalKillingFieldWith`. -/
@[grind =] theorem isConformalKillingFieldWith_iff (ψ : M → ℝ)
    (X : Π x : M, TangentSpace I x) :
    IsConformalKillingFieldWith g ψ X ↔ CMDiff ∞ (T% X) ∧
      ∀ (x : M) (u v : TangentSpace I x),
        g.lieDerivMetric g.leviCivitaConnection X x u v = 2 * ψ x * g x u v :=
  isConformalKillingWith_iff g g.leviCivitaConnection ψ X

/-- A vector field `X` is a **conformal Killing vector field** for some factor `ψ`. -/
@[expose] def IsConformalKillingField (X : Π x : M, TangentSpace I x) : Prop :=
  ∃ ψ : M → ℝ, IsConformalKillingFieldWith g ψ X
/-- Definitional unfolding of `IsConformalKillingField`. -/
theorem isConformalKillingField_def (X : Π x : M, TangentSpace I x) :
    IsConformalKillingField g X ↔ ∃ ψ : M → ℝ, IsConformalKillingFieldWith g ψ X := by rfl
/-- Existential characterization of `IsConformalKillingField`. -/
@[simp, grind =] theorem isConformalKillingField_iff (X : Π x : M, TangentSpace I x) :
    IsConformalKillingField g X ↔ ∃ ψ : M → ℝ, IsConformalKillingFieldWith g ψ X := by rfl

/-- A vector field `X` is a **homothetic vector field** with constant `c` if `𝓛_X g = 2 c g`. -/
@[expose] def IsHomotheticFieldWith (c : ℝ) (X : Π x : M, TangentSpace I x) : Prop :=
  IsConformalKillingFieldWith g (fun _ ↦ c) X
/-- Definitional unfolding of `IsHomotheticFieldWith`. -/
theorem isHomotheticFieldWith_def (c : ℝ) (X : Π x : M, TangentSpace I x) :
    IsHomotheticFieldWith g c X ↔ IsConformalKillingFieldWith g (fun _ ↦ c) X := by rfl
/-- Characterization of `IsHomotheticFieldWith`. -/
@[grind =] theorem isHomotheticFieldWith_iff (c : ℝ) (X : Π x : M, TangentSpace I x) :
    IsHomotheticFieldWith g c X ↔ IsConformalKillingFieldWith g (fun _ ↦ c) X := by rfl

/-- A vector field `X` is a **homothetic vector field** for some constant `c : ℝ`. -/
@[expose] def IsHomotheticField (X : Π x : M, TangentSpace I x) : Prop :=
  ∃ c : ℝ, IsHomotheticFieldWith g c X
/-- Definitional unfolding of `IsHomotheticField`. -/
theorem isHomotheticField_def (X : Π x : M, TangentSpace I x) :
    IsHomotheticField g X ↔ ∃ c : ℝ, IsHomotheticFieldWith g c X := by rfl
/-- Existential characterization of `IsHomotheticField`. -/
@[simp, grind =] theorem isHomotheticField_iff (X : Π x : M, TangentSpace I x) :
    IsHomotheticField g X ↔ ∃ c : ℝ, IsHomotheticFieldWith g c X := by rfl

/-- A vector field `X` is a **special conformal Killing vector field** with factor `ψ` if
`X` is conformal Killing with factor `ψ`, `ψ` is `C^∞`, and `Hess_g ψ = 0`. -/
def IsSpecialConformalKillingFieldWith (ψ : M → ℝ) (X : Π x : M, TangentSpace I x) : Prop :=
  IsConformalKillingFieldWith g ψ X ∧ ContMDiff I 𝓘(ℝ) ∞ ψ ∧ ∀ x : M, g.hessian ψ x = 0
/-- Definitional unfolding of `IsSpecialConformalKillingFieldWith`. -/
theorem isSpecialConformalKillingFieldWith_def (ψ : M → ℝ) (X : Π x : M, TangentSpace I x) :
    IsSpecialConformalKillingFieldWith g ψ X ↔ IsConformalKillingFieldWith g ψ X ∧
      ContMDiff I 𝓘(ℝ) ∞ ψ ∧ ∀ x : M, g.hessian ψ x = 0 := by rfl
/-- Characterization of `IsSpecialConformalKillingFieldWith`. -/
@[grind =] theorem isSpecialConformalKillingFieldWith_iff (ψ : M → ℝ)
    (X : Π x : M, TangentSpace I x) :
    IsSpecialConformalKillingFieldWith g ψ X ↔ IsConformalKillingFieldWith g ψ X ∧
      ContMDiff I 𝓘(ℝ) ∞ ψ ∧ ∀ x : M, g.hessian ψ x = 0 := by rfl

/-- A vector field `X` is a **special conformal Killing vector field** for some factor `ψ`. -/
def IsSpecialConformalKillingField (X : Π x : M, TangentSpace I x) : Prop :=
  ∃ ψ : M → ℝ, IsSpecialConformalKillingFieldWith g ψ X
/-- Definitional unfolding of `IsSpecialConformalKillingField`. -/
theorem isSpecialConformalKillingField_def (X : Π x : M, TangentSpace I x) :
    IsSpecialConformalKillingField g X ↔
      ∃ ψ : M → ℝ, IsSpecialConformalKillingFieldWith g ψ X := by rfl
/-- Existential characterization of `IsSpecialConformalKillingField`. -/
@[simp, grind =] theorem isSpecialConformalKillingField_iff (X : Π x : M, TangentSpace I x) :
    IsSpecialConformalKillingField g X ↔
      ∃ ψ : M → ℝ, IsSpecialConformalKillingFieldWith g ψ X := by rfl

/-- A smooth function `φ : M → ℝ` generates a **gradient Killing field** if `lorentzGrad g φ`
is a Killing field of `g`. -/
def IsGradientKillingField (φ : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ φ ∧ g.IsKillingField g.leviCivitaConnection (lorentzGrad g φ)
/-- Definitional unfolding of `IsGradientKillingField`. -/
theorem isGradientKillingField_def (φ : M → ℝ) : IsGradientKillingField g φ ↔
    ContMDiff I 𝓘(ℝ) ∞ φ ∧ g.IsKillingField g.leviCivitaConnection (lorentzGrad g φ) := by rfl
/-- Characterization of `IsGradientKillingField`. -/
@[grind =] theorem isGradientKillingField_iff (φ : M → ℝ) : IsGradientKillingField g φ ↔
    ContMDiff I 𝓘(ℝ) ∞ φ ∧ g.IsKillingField g.leviCivitaConnection (lorentzGrad g φ) := by rfl

end ExplicitGeneric

section GenericProps

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {ψ ψ' φ : M → ℝ} {c : ℝ} {X : Π x : M, TangentSpace I x}

/-- Smoothness of a conformal Killing vector field. -/
theorem IsConformalKillingFieldWith.contMDiff (h : IsConformalKillingFieldWith g ψ X) :
    CMDiff ∞ (T% X) := IsConformalKillingWith.contMDiff h
/-- Pointwise conformal Killing equation `𝓛_X g(u, v) = 2 ψ(x) g_x(u, v)`. -/
theorem IsConformalKillingFieldWith.lieDerivMetric_apply (h : IsConformalKillingFieldWith g ψ X)
    (x : M) (u v : TangentSpace I x) :
    g.lieDerivMetric g.leviCivitaConnection X x u v = 2 * ψ x * g x u v :=
  IsConformalKillingWith.lieDerivMetric_eq h x u v
/-- Bilinear-form conformal Killing equation `𝓛_X g(x) = (2 ψ(x)) • g_x`. -/
theorem IsConformalKillingFieldWith.lieDerivMetric_eq (h : IsConformalKillingFieldWith g ψ X)
    (x : M) : g.lieDerivMetric g.leviCivitaConnection X x = (2 * ψ x) • (g x).toBilinForm := by
  ext u v; simpa only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
    smul_eq_mul] using h.lieDerivMetric_apply x u v
/-- Pointwise equality of conformal factors preserves `IsConformalKillingFieldWith`. -/
theorem IsConformalKillingFieldWith.congr (h : IsConformalKillingFieldWith g ψ X)
    (hψ : ∀ x, ψ x = ψ' x) : IsConformalKillingFieldWith g ψ' X :=
  IsConformalKillingWith.congr h hψ

/-- Bridge between general-connection `IsConformalKillingWith` (at any Levi-Civita connection)
and `IsConformalKillingFieldWith`. -/
theorem isConformalKillingWith_iff_isConformalKillingFieldWith
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) :
    IsConformalKillingWith g cov ψ X ↔ IsConformalKillingFieldWith g ψ X := by
  rw [isConformalKillingWith_iff, isConformalKillingFieldWith_iff]
  refine and_congr_right fun hX ↦ ?_
  have huniq (x : M) : cov X x = g.leviCivitaConnection X x := by
    ext w
    exact hcov.uniqueness g.isLeviCivitaConnection_leviCivitaConnection
      ((hX x).mdifferentiableAt (by simp)) w
  simp only [ContMDiffNondegenerateMetric.lieDerivMetric_apply, huniq]

/-- A smooth vector field has conformal factor `0` iff it is a Killing vector field. -/
@[grind =] theorem isConformalKillingFieldWith_zero_iff :
    IsConformalKillingFieldWith g 0 X ↔
      CMDiff ∞ (T% X) ∧ g.IsKillingField g.leviCivitaConnection X :=
  isConformalKillingWith_zero_iff g g.leviCivitaConnection X

/-- Uniqueness of the conformal factor in positive dimension: `ψ(x) = conformalFactor g X x`. -/
theorem IsConformalKillingFieldWith.conformalFactor_eq
    (h : IsConformalKillingFieldWith g ψ X) (hdim : 0 < Module.finrank ℝ E) (x : M) :
    ψ x = conformalFactor g X x :=
  (IsConformalKillingWith.conformalFactor_eq_div h hdim x).trans (conformalFactor_def g X x).symm

/-- In positive dimension, `X` is conformal Killing with factor `ψ` iff `X` is smooth,
`ψ = conformalFactor g X`, and `shearForm g X = 0`. -/
theorem isConformalKillingFieldWith_iff_shearForm_eq_zero (hdim : 0 < Module.finrank ℝ E) :
    IsConformalKillingFieldWith g ψ X ↔ CMDiff ∞ (T% X) ∧
      (∀ x, ψ x = conformalFactor g X x) ∧ ∀ x, shearForm g X x = 0 := by
  refine ⟨fun h ↦ ⟨h.contMDiff, h.conformalFactor_eq hdim, fun x ↦ ?_⟩, ?_⟩
  · ext u v; simp only [shearForm_apply, LinearMap.zero_apply]
    rw [h.lieDerivMetric_apply x u v, h.conformalFactor_eq hdim x]; ring
  · rintro ⟨hX, hψ, hH⟩; refine ⟨hX, fun x u v ↦ ?_⟩
    have h0 := congr($(hH x) u v)
    simp only [shearForm_apply, LinearMap.zero_apply] at h0; rw [hψ x]; linarith

/-- Shear-free characterization of `IsConformalKillingField` in positive dimension. -/
theorem isConformalKillingField_iff_shearForm_eq_zero (hdim : 0 < Module.finrank ℝ E) :
    IsConformalKillingField g X ↔ CMDiff ∞ (T% X) ∧ ∀ x, shearForm g X x = 0 :=
  ⟨fun ⟨_, hψ⟩ ↦ let h := (isConformalKillingFieldWith_iff_shearForm_eq_zero hdim).1 hψ
    ⟨h.1, h.2.2⟩,
   fun ⟨hX, hH⟩ ↦ ⟨conformalFactor g X,
    (isConformalKillingFieldWith_iff_shearForm_eq_zero hdim).2 ⟨hX, fun _ ↦ rfl, hH⟩⟩⟩

/-- Automatic `C^∞` smoothness of the conformal factor in positive dimension. -/
theorem IsConformalKillingFieldWith.contMDiff_conformalFactor
    (h : IsConformalKillingFieldWith g ψ X) (hdim : 0 < Module.finrank ℝ E) :
    ContMDiff I 𝓘(ℝ) ∞ ψ :=
  IsConformalKillingWith.contMDiff_conformalFactor h hdim

/-- Riemannian bridge for conformal Killing fields via `ofRiemannianBundle`. -/
theorem isConformalKillingFieldWith_ofRiemannianBundle_iff
    [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsConformalKillingFieldWith (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) ψ X ↔
      TauCeti.Manifold.IsConformalKillingFieldWith I ψ X := by
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (M := M) I
  have ht := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (M := M) I
  rw [isConformalKillingFieldWith_iff, hcov.isConformalKillingFieldWith_iff ht]
  refine and_congr_right fun hX ↦ ?_
  have huniq (x : M) :
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).leviCivitaConnection X x =
        CovariantDerivative.leviCivitaConnection I M X x := by
    ext w
    exact (ContMDiffNondegenerateMetric.ofRiemannianBundle I M)
      |>.isLeviCivitaConnection_leviCivitaConnection.uniqueness
        (ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
          I M)
        ((hX x).mdifferentiableAt (by simp)) w
  simp only [ContMDiffNondegenerateMetric.lieDerivMetric_apply,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, huniq]

/-- A smooth vector field is homothetic with constant `0` iff it is Killing. -/
@[grind =] theorem isHomotheticFieldWith_zero_iff :
    IsHomotheticFieldWith g 0 X ↔ CMDiff ∞ (T% X) ∧ g.IsKillingField g.leviCivitaConnection X :=
  isHomotheticWith_zero_iff g g.leviCivitaConnection X

/-- Riemannian bridge for homothetic vector fields via `ofRiemannianBundle`. -/
theorem isHomotheticFieldWith_ofRiemannianBundle_iff
    [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsHomotheticFieldWith (ContMDiffNondegenerateMetric.ofRiemannianBundle I M) c X ↔
      TauCeti.Manifold.IsHomotheticFieldWith I c X := by
  rw [isHomotheticFieldWith_iff, TauCeti.Manifold.isHomotheticFieldWith_iff]
  exact isConformalKillingFieldWith_ofRiemannianBundle_iff

/-- For a smooth potential `H` with `grad_g H` homothetic (`c`), `∇_u (grad_g H) = c • u`. -/
theorem IsHomotheticFieldWith.leviCivitaConnection_lorentzGrad_eq {H : M → ℝ}
    (hH : ContMDiff I 𝓘(ℝ) ∞ H) (hHom : IsHomotheticFieldWith g c (lorentzGrad g H))
    (x : M) (u : TangentSpace I x) :
    g.leviCivitaConnection (lorentzGrad g H) x u = c • u := by
  rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun v ↦ ?_
  change g x (g.leviCivitaConnection (lorentzGrad g H) x u - c • u) v = 0
  rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, ← g.hessian_apply]
  have h2 := hHom.lieDerivMetric_apply x u v
  rw [g.lieDerivMetric_lorentzGrad_apply hH x u v] at h2; linarith

/-- Every smooth Killing field is homothetic with constant `0`. -/
theorem isHomotheticField_of_isKillingField (hX : CMDiff ∞ (T% X))
    (hK : g.IsKillingField g.leviCivitaConnection X) : IsHomotheticField g X :=
  ⟨0, isHomotheticFieldWith_zero_iff.2 ⟨hX, hK⟩⟩
/-- Every homothetic vector field is special conformal Killing with the same constant. -/
theorem IsHomotheticFieldWith.isSpecialConformalKillingFieldWith
    (h : IsHomotheticFieldWith g c X) : IsSpecialConformalKillingFieldWith g (fun _ ↦ c) X :=
  ⟨h, contMDiff_const, g.hessian_const c⟩
/-- Every homothetic vector field is special conformal Killing. -/
theorem IsHomotheticField.isSpecialConformalKillingField (h : IsHomotheticField g X) :
    IsSpecialConformalKillingField g X :=
  let ⟨_, hc⟩ := h; ⟨_, hc.isSpecialConformalKillingFieldWith⟩
/-- Every special conformal Killing field is conformal Killing. -/
theorem IsSpecialConformalKillingField.isConformalKillingField
    (h : IsSpecialConformalKillingField g X) : IsConformalKillingField g X :=
  let ⟨_, hψ⟩ := h; ⟨_, hψ.1⟩
/-- Every homothetic vector field is conformal Killing. -/
theorem IsHomotheticField.isConformalKillingField (h : IsHomotheticField g X) :
    IsConformalKillingField g X := h.isSpecialConformalKillingField.isConformalKillingField

/-- Smoothness of the potential of a gradient Killing field. -/
theorem IsGradientKillingField.contMDiff (h : IsGradientKillingField g φ) :
    ContMDiff I 𝓘(ℝ) ∞ φ := h.1
/-- Killing property of the gradient of a gradient Killing potential. -/
theorem IsGradientKillingField.isKillingField (h : IsGradientKillingField g φ) :
    g.IsKillingField g.leviCivitaConnection (lorentzGrad g φ) := h.2

/-- For a smooth function `φ`, `grad_g φ` is Killing iff `Hess_g φ = 0` everywhere. -/
theorem isGradientKillingField_iff_hessian_eq_zero (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    IsGradientKillingField g φ ↔ ∀ x : M, g.hessian φ x = 0 := by
  rw [isGradientKillingField_iff, g.isKillingField_iff]
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨hφ, fun x ↦ ?_⟩⟩
  · have h0 := h x; rw [g.lieDerivMetric_lorentzGrad_eq_two_smul_hessian hφ x, smul_eq_zero] at h0
    exact h0.resolve_left (by norm_num)
  · rw [g.lieDerivMetric_lorentzGrad_eq_two_smul_hessian hφ x, h x, smul_zero]

/-- For a smooth function `φ`, `grad_g φ` is Killing iff `∇ (grad_g φ) = 0`. -/
theorem isGradientKillingField_iff_leviCivitaConnection_lorentzGrad_eq_zero
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    IsGradientKillingField g φ ↔ ∀ x : M, g.leviCivitaConnection (lorentzGrad g φ) x = 0 := by
  rw [isGradientKillingField_iff_hessian_eq_zero hφ]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · ext u; rw [zero_apply, ← sub_eq_zero, sub_zero]
    refine (g.nondegenerate x).1 _ fun v ↦ ?_
    change g x (g.leviCivitaConnection (lorentzGrad g φ) x u) v = 0
    rw [← g.hessian_apply, h x]; rfl
  · ext u v; simp [g.hessian_apply, h x]

/-- Vanishing of `Hess_g φ` for a gradient Killing potential. -/
theorem IsGradientKillingField.hessian_eq_zero (h : IsGradientKillingField g φ) (x : M) :
    g.hessian φ x = 0 := (isGradientKillingField_iff_hessian_eq_zero h.contMDiff).1 h x
/-- Parallelism `∇ (grad_g φ) = 0` for a gradient Killing potential `φ`. -/
theorem IsGradientKillingField.leviCivitaConnection_lorentzGrad_eq_zero
    (h : IsGradientKillingField g φ) (x : M) :
    g.leviCivitaConnection (lorentzGrad g φ) x = 0 :=
  (isGradientKillingField_iff_leviCivitaConnection_lorentzGrad_eq_zero h.contMDiff).1 h x
/-- Vanishing of `□_g φ` for a gradient Killing potential `φ`. -/
theorem IsGradientKillingField.dalembertian_eq_zero (h : IsGradientKillingField g φ) (x : M) :
    g.dalembertian φ x = 0 := by
  rw [g.dalembertian_eq_trace_hessianOp, g.hessianOp_def,
    h.leviCivitaConnection_lorentzGrad_eq_zero x]; simp

private theorem hessian_const_mul (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (c : ℝ) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (x : M) :
    g.hessian (fun y ↦ c * φ y) x = c • g.hessian φ x := by
  have hgrad : lorentzGrad g (fun y ↦ c * φ y) = c • lorentzGrad g φ := by
    funext y
    refine ((TauCeti.Manifold.eq_lorentzGrad_iff g (fun z ↦ c * φ z) y _).2 fun v ↦ ?_).symm
    rw [mvfderiv_const_mul, smul_apply, smul_eq_mul, Pi.smul_apply, map_smul, smul_apply,
      smul_eq_mul, TauCeti.Manifold.apply_lorentzGrad_apply]
  have hmd := ((TauCeti.Manifold.contMDiff_lorentzGrad g hφ) x).mdifferentiableAt (by simp)
  ext u v
  rw [g.hessian_apply, hgrad, g.leviCivitaConnection.isCovariantDerivativeOnUniv.smul_const c hmd]
  simp only [smul_apply, map_smul, smul_eq_mul, ← g.hessian_apply, LinearMap.smul_apply]

/-- Scaling a gradient Killing potential by a constant preserves `IsGradientKillingField`. -/
theorem IsGradientKillingField.const_mul (c : ℝ) (h : IsGradientKillingField g φ) :
    IsGradientKillingField g (fun y ↦ c * φ y) := by
  rw [isGradientKillingField_iff_hessian_eq_zero
    (show ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ c * φ y) from contMDiff_const.mul h.contMDiff)]
  intro x; rw [hessian_const_mul g c h.contMDiff x, h.hessian_eq_zero x, smul_zero]

/-- Curvature operator annihilation `R(X, Y)(grad_g φ) = 0` for a gradient Killing potential. -/
theorem IsGradientKillingField.curvatureOperator_lorentzGrad_eq_zero
    (h : IsGradientKillingField g φ) (X Y : Π y : M, TangentSpace I y) (x : M) :
    g.leviCivitaConnection.curvatureOperator X Y (lorentzGrad g φ) x = 0 := by
  rw [g.curvatureOperator_lorentzGrad_apply]
  have hfun (Z : Π y : M, TangentSpace I y) :
      (fun y ↦ g.leviCivitaConnection (lorentzGrad g φ) y (Z y)) = 0 :=
    funext fun y ↦ by rw [h.leviCivitaConnection_lorentzGrad_eq_zero y]; simp
  rw [hfun Y, hfun X, h.leviCivitaConnection_lorentzGrad_eq_zero x,
    g.leviCivitaConnection.zero]; simp

/-- Curvature tensor annihilation `R(u, v)(grad_g φ) = 0` for a gradient Killing potential. -/
theorem IsGradientKillingField.curvatureTensor_lorentzGrad_eq_zero [T2Space M]
    (h : IsGradientKillingField g φ) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x u v (lorentzGrad g φ x) = 0 := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  rw [g.leviCivitaConnection.curvatureTensor_apply x hX hY
      (TauCeti.Manifold.contMDiff_lorentzGrad g h.contMDiff),
    h.curvatureOperator_lorentzGrad_eq_zero X Y x]

/-- Curvature tensor annihilation `R(grad_g φ, u) v = 0` for a gradient Killing potential. -/
theorem IsGradientKillingField.curvatureTensor_lorentzGrad_left_eq_zero [T2Space M]
    (h : IsGradientKillingField g φ) (x : M) (u v : TangentSpace I x) :
    g.leviCivitaConnection.curvatureTensor x (lorentzGrad g φ x) u v = 0 := by
  refine (g.nondegenerate x).1 _ fun z ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply,
    g.isLeviCivitaConnection_leviCivitaConnection.apply_curvatureTensor_swap_pairs
      x (lorentzGrad g φ x) u v z]
  simp [h.curvatureTensor_lorentzGrad_eq_zero x v z]

/-- Constancy of `g(grad_g φ, grad_g φ)` for a gradient Killing potential `φ`. -/
theorem IsGradientKillingField.mvfderiv_apply_lorentzGrad_self_eq_zero
    (h : IsGradientKillingField g φ) (x : M) :
    mvfderiv I (fun y ↦ g y (lorentzGrad g φ y) (lorentzGrad g φ y)) x = 0 := by
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hmd := ((TauCeti.Manifold.contMDiff_lorentzGrad g h.contMDiff) x).mdifferentiableAt (by simp)
  ext v; rw [hcov.mvfderiv_eq hmd hmd v, h.leviCivitaConnection_lorentzGrad_eq_zero x]
  simp only [zero_apply, map_zero, add_zero]

/-- For a gradient Killing potential `φ`, `dφ ⊗ dφ` is parallel (`IsParallelBilin`). -/
theorem IsGradientKillingField.isParallelBilin_smulRight (h : IsGradientKillingField g φ) :
    TauCeti.Manifold.IsParallelBilin g.leviCivitaConnection
      (fun x ↦ (mvfderiv I φ x).smulRight (mvfderiv I φ x)) := by
  rw [TauCeti.Manifold.isParallelBilin_iff]; intro x u σ₀ τ₀
  let σ := extend E σ₀; let τ := extend E τ₀
  have hσ := mdifferentiableAt_extend I E σ₀; have hτ := mdifferentiableAt_extend I E τ₀
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hgrad :=
    ((TauCeti.Manifold.contMDiff_lorentzGrad g h.contMDiff) x).mdifferentiableAt (by simp)
  have hfun (ρ : Π y : M, TangentSpace I y) :
      (fun y ↦ mvfderiv I φ y (ρ y)) = fun y ↦ g y (lorentzGrad g φ y) (ρ y) :=
    funext fun y ↦ (TauCeti.Manifold.apply_lorentzGrad_apply g φ y (ρ y)).symm
  have hdφ (ρ : Π y : M, TangentSpace I y) (hρ : MDiffAt (T% ρ) x) :
      MDiffAt (fun y ↦ mvfderiv I φ y (ρ y)) x :=
    hfun ρ ▸ g.mdifferentiableAt_apply (by simp) hgrad hρ
  have hpair (α β : Π y : M, TangentSpace I y) :
      (fun y ↦ (mvfderiv I φ y).smulRight (mvfderiv I φ y) (α y) (β y)) =
        fun y ↦ mvfderiv I φ y (α y) * mvfderiv I φ y (β y) :=
    funext fun y ↦ by simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  have hderiv (ρ : Π y : M, TangentSpace I y) (hρ : MDiffAt (T% ρ) x) :
      mvfderiv I (fun y ↦ mvfderiv I φ y (ρ y)) x u =
        mvfderiv I φ x (g.leviCivitaConnection ρ x u) := by
    rw [hfun, hcov.mvfderiv_eq hgrad hρ u, h.leviCivitaConnection_lorentzGrad_eq_zero x]
    simp only [zero_apply, map_zero, zero_add, TauCeti.Manifold.apply_lorentzGrad_apply]
  rw [g.leviCivitaConnection.derivBilinearTensor_apply_eq_extend
      (fun α β hα hβ ↦ hpair α β ▸ (hdφ α hα).mul (hdφ β hβ)), hpair]
  have hm := congr($(mvfderiv_fun_mul (hdφ σ hσ) (hdφ τ hτ)) u)
  simp only [add_apply, smul_apply, smul_eq_mul] at hm
  rw [hm, hderiv σ hσ, hderiv τ hτ]
  simp only [σ, τ, extend_apply_self, ContinuousLinearMap.smulRight_apply, smul_apply,
    smul_eq_mul]; ring

end GenericProps

end GenericCollineations

/-! ### 3. Lie Derivative of the Levi-Civita Connection and Yano Commutation Calculus -/

section YanoCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- **Yano's connection Lie-derivative tensor**
`(𝓛_V ∇)_x(u, v) = ∇²V(u, v) + R_x(V_x, u) v` for the Levi-Civita connection `∇` of `g`. -/
def lieDerivConnTensor (V : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    TangentSpace I x :=
  g.leviCivitaConnection.secondCovariantDerivative g.leviCivitaConnection V x u v +
    g.leviCivitaConnection.curvatureTensor x (V x) u v
/-- Definitional unfolding of `lieDerivConnTensor`. -/
theorem lieDerivConnTensor_def (V : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    lieDerivConnTensor g V x u v =
      g.leviCivitaConnection.secondCovariantDerivative g.leviCivitaConnection V x u v +
        g.leviCivitaConnection.curvatureTensor x (V x) u v := by rfl

/-- Additivity of `lieDerivConnTensor` in its first tangent argument. -/
@[simp] theorem lieDerivConnTensor_add_left (V : Π x : M, TangentSpace I x) (x : M)
    (u₁ u₂ v : TangentSpace I x) :
    lieDerivConnTensor g V x (u₁ + u₂) v =
      lieDerivConnTensor g V x u₁ v + lieDerivConnTensor g V x u₂ v := by
  simp only [lieDerivConnTensor_def, map_add, LinearMap.add_apply]; abel
/-- Scalar linearity of `lieDerivConnTensor` in its first tangent argument. -/
@[simp] theorem lieDerivConnTensor_smul_left (V : Π x : M, TangentSpace I x) (x : M) (c : ℝ)
    (u v : TangentSpace I x) :
    lieDerivConnTensor g V x (c • u) v = c • lieDerivConnTensor g V x u v := by
  simp only [lieDerivConnTensor_def, map_smul, LinearMap.smul_apply, smul_add]
/-- Additivity of `lieDerivConnTensor` in its second tangent argument. -/
@[simp] theorem lieDerivConnTensor_add_right (V : Π x : M, TangentSpace I x) (x : M)
    (u v₁ v₂ : TangentSpace I x) :
    lieDerivConnTensor g V x u (v₁ + v₂) =
      lieDerivConnTensor g V x u v₁ + lieDerivConnTensor g V x u v₂ := by
  simp only [lieDerivConnTensor_def, map_add]; abel
/-- Scalar linearity of `lieDerivConnTensor` in its second tangent argument. -/
@[simp] theorem lieDerivConnTensor_smul_right (V : Π x : M, TangentSpace I x) (x : M) (c : ℝ)
    (u v : TangentSpace I x) :
    lieDerivConnTensor g V x u (c • v) = c • lieDerivConnTensor g V x u v := by
  simp only [lieDerivConnTensor_def, map_smul, smul_add]
/-- Connection Lie derivative of the zero vector field vanishes identically. -/
@[simp] theorem lieDerivConnTensor_zero (x : M) (u v : TangentSpace I x) :
    lieDerivConnTensor g (0 : Π y : M, TangentSpace I y) x u v = 0 := by
  simp [lieDerivConnTensor_def]
/-- Constant scalar scaling of the vector field in `lieDerivConnTensor`. -/
@[simp] theorem lieDerivConnTensor_const_smul (c : ℝ) (V : Π x : M, TangentSpace I x)
    (x : M) (u v : TangentSpace I x) :
    lieDerivConnTensor g (c • V) x u v = c • lieDerivConnTensor g V x u v := by
  simp only [lieDerivConnTensor_def, secondCovariantDerivative_const_smul,
    LinearMap.smul_apply, Pi.smul_apply, map_smul, smul_add]
/-- Additivity of `lieDerivConnTensor` in smooth vector fields `V` and `W`. -/
theorem lieDerivConnTensor_add {V W : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (hW : CMDiff ∞ (T% W)) (x : M) (u v : TangentSpace I x) :
    lieDerivConnTensor g (V + W) x u v =
      lieDerivConnTensor g V x u v + lieDerivConnTensor g W x u v := by
  simp only [lieDerivConnTensor_def, secondCovariantDerivative_add _ _ hV hW,
    LinearMap.add_apply, Pi.add_apply, map_add]; abel

/-- **Leibniz rule for `lieDerivConnTensor` under scalar multiplication**:
`(𝓛_{f V} ∇)(u, v) = f (𝓛_V ∇)(u, v) + df(u) ∇_v V + df(v) ∇_u V + (Hess_g f)(u, v) V`. -/
theorem lieDerivConnTensor_smul {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V)) (x : M) (u v : TangentSpace I x) :
    lieDerivConnTensor g (f • V) x u v = f x • lieDerivConnTensor g V x u v +
      mvfderiv I f x u • g.leviCivitaConnection V x v +
      mvfderiv I f x v • g.leviCivitaConnection V x u + g.hessian f x u v • V x := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have h2 := g.leviCivitaConnection.secondCovariantDerivative_smul_apply
    g.leviCivitaConnection hf hV x hY u
  have hhess := g.hessian_apply_eq_mvfderiv_sub hf (extend E u) ((hY x).mdifferentiableAt (by simp))
  simp only [extend_apply_self] at hhess
  have hcurv : g.leviCivitaConnection.curvatureTensor x ((f • V) x) u (Y x) =
      f x • g.leviCivitaConnection.curvatureTensor x (V x) u (Y x) := by
    change g.leviCivitaConnection.curvatureTensor x (f x • V x) u (Y x) = _
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
  rw [lieDerivConnTensor_def, lieDerivConnTensor_def, h2, hcurv, ← hhess]; module

/-- **Intrinsic Lie-bracket formula for `𝓛_V ∇`**:
`(𝓛_V ∇)(X, Y) = [V, ∇_X Y] - ∇_X [V, Y] - ∇_{[V, X]} Y`. -/
theorem lieDerivConnTensor_eq_mlieBracket {V X Y : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    lieDerivConnTensor g V x (X x) (Y x) =
      mlieBracket I V (fun y ↦ g.leviCivitaConnection Y y (X y)) x -
        g.leviCivitaConnection (mlieBracket I V Y) x (X x) -
        g.leviCivitaConnection Y x (mlieBracket I V X x) := by
  have ht : g.leviCivitaConnection.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero g.leviCivitaConnection).2
      g.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hbr1 : mlieBracket I V (fun y ↦ g.leviCivitaConnection Y y (X y)) x =
      g.leviCivitaConnection (fun y ↦ g.leviCivitaConnection Y y (X y)) x (V x) -
        g.leviCivitaConnection V x (g.leviCivitaConnection Y x (X x)) :=
    ((isTorsionFree_iff g.leviCivitaConnection).1 ht (hV.mdifferentiableAt (by simp))
      ((g.leviCivitaConnection.contMDiff_apply hX hY).mdifferentiableAt (by simp))).symm
  have hbr2 := g.leviCivitaConnection.covariantDerivative_mlieBracket_apply_eq_sub_of_torsion_free
    ht hV hY x (X x)
  rw [lieDerivConnTensor_def, g.leviCivitaConnection.secondCovariantDerivative_apply
      g.leviCivitaConnection hV x hY (X x),
    g.leviCivitaConnection.curvatureTensor_apply x hV hX hY, curvatureOperator_apply, hbr1, hbr2]
  abel

/-- **Symmetry of `𝓛_V ∇`**: `(𝓛_V ∇)(u, v) = (𝓛_V ∇)(v, u)` for smooth `V`. -/
theorem lieDerivConnTensor_comm {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (x : M) (u v : TangentSpace I x) :
    lieDerivConnTensor g V x u v = lieDerivConnTensor g V x v u := by
  have ht0 := g.isLeviCivitaConnection_leviCivitaConnection.torsion
  have ht : g.leviCivitaConnection.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero g.leviCivitaConnection).2 ht0
  have hricci := g.leviCivitaConnection.secondCovariantDerivative_sub_swap_of_isTorsionFree
    g.leviCivitaConnection ht hV x u v
  have hbianchi := g.leviCivitaConnection.curvatureTensor_cyclic_eq_zero ht0 x u v (V x)
  have hanti : g.leviCivitaConnection.curvatureTensor x v (V x) u =
      -g.leviCivitaConnection.curvatureTensor x (V x) v u := by
    rw [g.leviCivitaConnection.curvatureTensor_antisymm x v (V x), LinearMap.neg_apply]
  apply sub_eq_zero.mp
  calc lieDerivConnTensor g V x u v - lieDerivConnTensor g V x v u
      = (g.leviCivitaConnection.secondCovariantDerivative g.leviCivitaConnection V x u v -
          g.leviCivitaConnection.secondCovariantDerivative g.leviCivitaConnection V x v u) +
          g.leviCivitaConnection.curvatureTensor x (V x) u v -
          g.leviCivitaConnection.curvatureTensor x (V x) v u := by
        simp only [lieDerivConnTensor_def]; abel
    _ = g.leviCivitaConnection.curvatureTensor x u v (V x) +
          g.leviCivitaConnection.curvatureTensor x v (V x) u +
          g.leviCivitaConnection.curvatureTensor x (V x) u v := by rw [hricci, hanti]; abel
    _ = 0 := hbianchi

/-- Smoothness of `(𝓛_V ∇)(X, Y)` for smooth vector fields `V`, `X`, `Y`. -/
theorem contMDiff_lieDerivConnTensor_apply {V X Y : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% (fun y ↦ lieDerivConnTensor g V y (X y) (Y y))) :=
  (((contMDiff_mlieBracket hV (g.leviCivitaConnection.contMDiff_apply hX hY)).sub_section
    (g.leviCivitaConnection.contMDiff_apply hX (contMDiff_mlieBracket hV hY))).sub_section
    (g.leviCivitaConnection.contMDiff_apply (contMDiff_mlieBracket hV hX) hY)).congr
    fun y ↦ TotalSpace.ext rfl (heq_of_eq (lieDerivConnTensor_eq_mlieBracket g hV hX hY y))

/-- **Yano metric commutation identity**:
`(∇_w (𝓛_V g))(u, v) = g_x((𝓛_V ∇)(w, u), v) + g_x(u, (𝓛_V ∇)(w, v))`. -/
theorem derivBilinearTensor_lieDerivMetric {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (x : M) (u v w : TangentSpace I x) :
    g.leviCivitaConnection.derivBilinearTensor
        (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap) x u v w =
      g x (lieDerivConnTensor g V x w u) v + g x u (lieDerivConnTensor g V x w v) := by
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hUd := (hU x).mdifferentiableAt (by simp); have hWd := (hW x).mdifferentiableAt (by simp)
  have hVUd := ((g.leviCivitaConnection.contMDiff_apply hU hV) x).mdifferentiableAt (by simp)
  have hVWd := ((g.leviCivitaConnection.contMDiff_apply hW hV) x).mdifferentiableAt (by simp)
  have hsum : (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap
        (U y) (W y)) =
      (fun y ↦ g y (g.leviCivitaConnection V y (U y)) (W y)) +
        fun y ↦ g y (U y) (g.leviCivitaConnection V y (W y)) :=
    funext fun y ↦ g.lieDerivMetric_apply g.leviCivitaConnection V y (U y) (W y)
  rw [g.leviCivitaConnection.derivBilinearTensor_apply
      (fun _ _ hσ hτ ↦ mdifferentiableAt_lieDerivMetric_apply g hV hσ hτ) hUd hWd w,
    hsum, mvfderiv_add (g.mdifferentiableAt_apply (by simp) hVUd hWd)
      (g.mdifferentiableAt_apply (by simp) hUd hVWd),
    add_apply, hcov.mvfderiv_eq hVUd hWd w, hcov.mvfderiv_eq hUd hVWd w]
  simp only [LinearMap.toContinuousBilinearMap_apply, g.lieDerivMetric_apply]
  rw [lieDerivConnTensor_def, lieDerivConnTensor_def,
    g.leviCivitaConnection.secondCovariantDerivative_apply g.leviCivitaConnection hV x hU w,
    g.leviCivitaConnection.secondCovariantDerivative_apply g.leviCivitaConnection hV x hW w]
  simp only [map_add, map_sub, add_apply, sub_apply]
  have hskew := hcov.apply_curvatureTensor_eq_neg x (V x) w (U x) (W x); linarith

/-- **Yano Koszul inversion formula**:
`2 g_x((𝓛_V ∇)(u, v), w) = (∇_u (𝓛_V g))(v, w) + (∇_v (𝓛_V g))(w, u) - (∇_w (𝓛_V g))(u, v)`.
-/
theorem two_mul_apply_lieDerivConnTensor {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (x : M) (u v w : TangentSpace I x) :
    2 * g x (lieDerivConnTensor g V x u v) w =
      g.leviCivitaConnection.derivBilinearTensor
          (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap) x v w u +
        g.leviCivitaConnection.derivBilinearTensor
          (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap) x w u v -
        g.leviCivitaConnection.derivBilinearTensor
          (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap)
          x u v w := by
  rw [derivBilinearTensor_lieDerivMetric g hV x v w u,
    derivBilinearTensor_lieDerivMetric g hV x w u v,
    derivBilinearTensor_lieDerivMetric g hV x u v w,
    lieDerivConnTensor_comm g hV x v u, lieDerivConnTensor_comm g hV x w u,
    lieDerivConnTensor_comm g hV x w v, g.apply_comm x v, g.apply_comm x w, g.apply_comm x u]
  ring

/-- **Trace of `𝓛_V ∇` equals the differential of the divergence**:
`tr(w ↦ (𝓛_V ∇)(u, w)) = d(div_g V)_x(u)`. -/
theorem trace_lieDerivConnTensor_eq_mvfderiv_divVec {V : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (x : M) (u : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x)
        { toFun := fun w ↦ lieDerivConnTensor g V x u w
          map_add' := fun a b ↦ lieDerivConnTensor_add_right g V x u a b
          map_smul' := fun r a ↦ lieDerivConnTensor_smul_right g V x r u a } =
      mvfderiv I (divVec g.leviCivitaConnection V) x u := by
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hA : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (g.leviCivitaConnection V y)) :=
    contMDiffOn_univ.1 (g.instContMDiffCovariantDerivativeLeviCivita.contMDiff.contMDiff
      hV.contMDiffOn)
  have hhom_eq : (g.leviCivitaConnection.hom g.leviCivitaConnection
      (g.leviCivitaConnection V) x u).toLinearMap =
      g.leviCivitaConnection.secondCovariantDerivative g.leviCivitaConnection V x u := by
    ext w; obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
    rw [ContinuousLinearMap.coe_coe,
      g.leviCivitaConnection.hom_apply g.leviCivitaConnection
        ((hA x).mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp)) u,
      g.leviCivitaConnection.secondCovariantDerivative_apply g.leviCivitaConnection hV x hW u]
  have htr_R : LinearMap.trace ℝ (TangentSpace I x)
      (g.leviCivitaConnection.curvatureTensor x (V x) u) = 0 := by
    let B := (g x).toBilinForm.compLeft (g.leviCivitaConnection.curvatureTensor x (V x) u)
    have hskew : B.flip = -B := by
      ext a b; change g x (g.leviCivitaConnection.curvatureTensor x (V x) u b) a =
        -g x (g.leviCivitaConnection.curvatureTensor x (V x) u a) b
      rw [hcov.apply_curvatureTensor_eq_neg x (V x) u b a, g.apply_comm x b]
    have htrB := LinearMap.BilinForm.metricTrace_flip (g.symm x) (g.nondegenerate x) B
    rw [hskew, LinearMap.BilinForm.metricTrace_neg] at htrB
    simpa [B] using (by linarith : (g x).toBilinForm.metricTrace (g.nondegenerate x) B = 0)
  have hmap : { toFun := fun w ↦ lieDerivConnTensor g V x u w
                map_add' := fun a b ↦ lieDerivConnTensor_add_right g V x u a b
                map_smul' := fun r a ↦ lieDerivConnTensor_smul_right g V x r u a } =
      g.leviCivitaConnection.secondCovariantDerivative g.leviCivitaConnection V x u +
        g.leviCivitaConnection.curvatureTensor x (V x) u := by ext w; rfl
  have hdiv : (fun y ↦ LinearMap.trace ℝ (TangentSpace I y)
      (g.leviCivitaConnection V y).toLinearMap) = divVec g.leviCivitaConnection V :=
    funext fun y ↦ (TauCeti.Manifold.divVec_def _ V y).symm
  rw [hmap, map_add, htr_R, add_zero, ← hhom_eq,
    CovariantDerivative.trace_hom_eq_mvfderiv_trace g.leviCivitaConnection hA x u, hdiv]

end YanoCalculus

/-! ### 4. Affine and Projective Collineations, Yano Theorem, and Constructions -/

section AffineAndProjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section ExplicitACPC

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- A vector field `V` is an **affine collineation** if `V` is `C^∞` and `𝓛_V ∇ = 0`. -/
def IsAffineCollineation (V : Π x : M, TangentSpace I x) : Prop :=
  CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x), lieDerivConnTensor g V x u v = 0
/-- Definitional unfolding of `IsAffineCollineation`. -/
theorem isAffineCollineation_def (V : Π x : M, TangentSpace I x) :
    IsAffineCollineation g V ↔ CMDiff ∞ (T% V) ∧
      ∀ (x : M) (u v : TangentSpace I x), lieDerivConnTensor g V x u v = 0 := by rfl
/-- Characterization of `IsAffineCollineation`. -/
@[grind =] theorem isAffineCollineation_iff (V : Π x : M, TangentSpace I x) :
    IsAffineCollineation g V ↔ CMDiff ∞ (T% V) ∧
      ∀ (x : M) (u v : TangentSpace I x), lieDerivConnTensor g V x u v = 0 := by rfl

/-- A vector field `V` is a **projective collineation** with potential `φ` if `V` and `φ` are
`C^∞` and `(𝓛_V ∇)(u, v) = dφ(v) • u + dφ(u) • v`. -/
def IsProjectiveCollineationWith (φ : M → ℝ) (V : Π x : M, TangentSpace I x) : Prop :=
  CMDiff ∞ (T% V) ∧ ContMDiff I 𝓘(ℝ) ∞ φ ∧ ∀ (x : M) (u v : TangentSpace I x),
    lieDerivConnTensor g V x u v = mvfderiv I φ x v • u + mvfderiv I φ x u • v
/-- Definitional unfolding of `IsProjectiveCollineationWith`. -/
theorem isProjectiveCollineationWith_def (φ : M → ℝ) (V : Π x : M, TangentSpace I x) :
    IsProjectiveCollineationWith g φ V ↔ CMDiff ∞ (T% V) ∧ ContMDiff I 𝓘(ℝ) ∞ φ ∧
      ∀ (x : M) (u v : TangentSpace I x),
        lieDerivConnTensor g V x u v = mvfderiv I φ x v • u + mvfderiv I φ x u • v := by rfl
/-- Characterization of `IsProjectiveCollineationWith`. -/
@[grind =] theorem isProjectiveCollineationWith_iff (φ : M → ℝ) (V : Π x : M, TangentSpace I x) :
    IsProjectiveCollineationWith g φ V ↔ CMDiff ∞ (T% V) ∧ ContMDiff I 𝓘(ℝ) ∞ φ ∧
      ∀ (x : M) (u v : TangentSpace I x),
        lieDerivConnTensor g V x u v = mvfderiv I φ x v • u + mvfderiv I φ x u • v := by rfl

/-- A vector field `V` is a **projective collineation** for some potential `φ`. -/
def IsProjectiveCollineation (V : Π x : M, TangentSpace I x) : Prop :=
  ∃ φ : M → ℝ, IsProjectiveCollineationWith g φ V
/-- Definitional unfolding of `IsProjectiveCollineation`. -/
theorem isProjectiveCollineation_def (V : Π x : M, TangentSpace I x) :
    IsProjectiveCollineation g V ↔ ∃ φ : M → ℝ, IsProjectiveCollineationWith g φ V := by rfl
/-- Existential characterization of `IsProjectiveCollineation`. -/
@[simp, grind =] theorem isProjectiveCollineation_iff (V : Π x : M, TangentSpace I x) :
    IsProjectiveCollineation g V ↔ ∃ φ : M → ℝ, IsProjectiveCollineationWith g φ V := by rfl

/-- A vector field `V` is a **special projective collineation** with potential `φ` if `V` is a
projective collineation with potential `φ` and `Hess_g φ = 0` everywhere. -/
def IsSpecialProjectiveCollineationWith (φ : M → ℝ) (V : Π x : M, TangentSpace I x) : Prop :=
  IsProjectiveCollineationWith g φ V ∧ ∀ x : M, g.hessian φ x = 0
/-- Definitional unfolding of `IsSpecialProjectiveCollineationWith`. -/
theorem isSpecialProjectiveCollineationWith_def (φ : M → ℝ) (V : Π x : M, TangentSpace I x) :
    IsSpecialProjectiveCollineationWith g φ V ↔
      IsProjectiveCollineationWith g φ V ∧ ∀ x : M, g.hessian φ x = 0 := by rfl
/-- Characterization of `IsSpecialProjectiveCollineationWith`. -/
@[grind =] theorem isSpecialProjectiveCollineationWith_iff (φ : M → ℝ)
    (V : Π x : M, TangentSpace I x) :
    IsSpecialProjectiveCollineationWith g φ V ↔
      IsProjectiveCollineationWith g φ V ∧ ∀ x : M, g.hessian φ x = 0 := by rfl

/-- A vector field `V` is a **special projective collineation** for some potential `φ`. -/
def IsSpecialProjectiveCollineation (V : Π x : M, TangentSpace I x) : Prop :=
  ∃ φ : M → ℝ, IsSpecialProjectiveCollineationWith g φ V
/-- Definitional unfolding of `IsSpecialProjectiveCollineation`. -/
theorem isSpecialProjectiveCollineation_def (V : Π x : M, TangentSpace I x) :
    IsSpecialProjectiveCollineation g V ↔
      ∃ φ : M → ℝ, IsSpecialProjectiveCollineationWith g φ V := by rfl
/-- Existential characterization of `IsSpecialProjectiveCollineation`. -/
@[simp, grind =] theorem isSpecialProjectiveCollineation_iff (V : Π x : M, TangentSpace I x) :
    IsSpecialProjectiveCollineation g V ↔
      ∃ φ : M → ℝ, IsSpecialProjectiveCollineationWith g φ V := by rfl

end ExplicitACPC

section ACPCProps

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {φ φ₁ φ₂ : M → ℝ} {c : ℝ} {V W V₁ V₂ : Π x : M, TangentSpace I x}

/-- Smoothness of an affine collineation. -/
theorem IsAffineCollineation.contMDiff (h : IsAffineCollineation g V) : CMDiff ∞ (T% V) := h.1
/-- Vanishing of `lieDerivConnTensor` for an affine collineation. -/
theorem IsAffineCollineation.lieDerivConnTensor_eq_zero (h : IsAffineCollineation g V)
    (x : M) (u v : TangentSpace I x) : lieDerivConnTensor g V x u v = 0 := h.2 x u v
/-- The zero vector field is an affine collineation. -/
theorem isAffineCollineation_zero : IsAffineCollineation g (0 : Π x : M, TangentSpace I x) :=
  ⟨contMDiff_zeroSection ℝ (TangentSpace I), fun x u v ↦ lieDerivConnTensor_zero g x u v⟩
/-- Sum of two affine collineations is an affine collineation. -/
theorem IsAffineCollineation.add (hV : IsAffineCollineation g V) (hW : IsAffineCollineation g W) :
    IsAffineCollineation g (V + W) :=
  ⟨hV.contMDiff.add_section hW.contMDiff, fun x u v ↦ by
    rw [lieDerivConnTensor_add g hV.contMDiff hW.contMDiff x u v,
      hV.lieDerivConnTensor_eq_zero x u v, hW.lieDerivConnTensor_eq_zero x u v, add_zero]⟩
/-- Constant scalar multiple of an affine collineation is an affine collineation. -/
theorem IsAffineCollineation.const_smul (hV : IsAffineCollineation g V) (c : ℝ) :
    IsAffineCollineation g (c • V) :=
  ⟨hV.contMDiff.const_smul_section, fun x u v ↦ by
    rw [lieDerivConnTensor_const_smul, hV.lieDerivConnTensor_eq_zero x u v, smul_zero]⟩
/-- Negating an affine collineation preserves `IsAffineCollineation`. -/
theorem IsAffineCollineation.neg (hV : IsAffineCollineation g V) :
    IsAffineCollineation g (-V) := by simpa only [neg_one_smul] using hV.const_smul (-1)
/-- Subtracting two affine collineations gives an affine collineation. -/
theorem IsAffineCollineation.sub (hV : IsAffineCollineation g V) (hW : IsAffineCollineation g W) :
    IsAffineCollineation g (V - W) := by simpa only [sub_eq_add_neg] using hV.add hW.neg

/-- **Parallel-Lie-derivative characterization of affine collineations**: `V` is an affine
collineation iff `V` is `C^∞` and `∇ (𝓛_V g) = 0`. -/
theorem isAffineCollineation_iff_derivBilinearTensor_lieDerivMetric_eq_zero :
    IsAffineCollineation g V ↔ CMDiff ∞ (T% V) ∧ ∀ x : M,
      g.leviCivitaConnection.derivBilinearTensor
        (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap) x = 0 := by
  rw [isAffineCollineation_iff]; refine and_congr_right fun hV ↦ ⟨fun h x ↦ ?_, fun h x u v ↦ ?_⟩
  · ext u v w; simp [derivBilinearTensor_lieDerivMetric g hV x u v w, h x w u, h x w v]
  · rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun w ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, sub_zero]
    have h2 := two_mul_apply_lieDerivConnTensor g hV x u v w
    rw [h x] at h2; simp only [zero_apply] at h2; linarith

/-- **Shear-and-conformal-factor characterization of affine collineations**: `V` is an affine
collineation iff `V` is `C^∞`, `d(conformalFactor g V) = 0`, and `∇(shearForm g V) = 0`. -/
theorem isAffineCollineation_iff_conformalFactor_shearForm :
    IsAffineCollineation g V ↔ CMDiff ∞ (T% V) ∧
      (∀ x : M, mvfderiv I (conformalFactor g V) x = 0) ∧
      ∀ x : M, g.leviCivitaConnection.derivBilinearTensor
        (fun y ↦ (shearForm g V y).toContinuousBilinearMap) x = 0 := by
  rw [isAffineCollineation_iff_derivBilinearTensor_lieDerivMetric_eq_zero]
  refine and_congr_right fun hV ↦ ⟨fun h ↦ ?_, fun ⟨hψ, hH⟩ x ↦ ?_⟩
  · have haff := isAffineCollineation_iff_derivBilinearTensor_lieDerivMetric_eq_zero.2 ⟨hV, h⟩
    have hψ : ∀ x : M, mvfderiv I (conformalFactor g V) x = 0 := fun x ↦ by
      ext u; have htr := trace_lieDerivConnTensor_eq_mvfderiv_divVec g hV x u
      have hL0 : ({ toFun := fun w ↦ lieDerivConnTensor g V x u w
                    map_add' := fun a b ↦ lieDerivConnTensor_add_right g V x u a b
                    map_smul' := fun r a ↦ lieDerivConnTensor_smul_right g V x r u a } :
          TangentSpace I x →ₗ[ℝ] TangentSpace I x) = 0 := by
        ext w; exact haff.lieDerivConnTensor_eq_zero x u w
      rw [hL0, map_zero] at htr
      rw [mvfderiv_conformalFactor, smul_apply, smul_eq_mul, ← htr, mul_zero]; rfl
    refine ⟨hψ, fun x ↦ ?_⟩; ext u v w
    have heq := derivBilinearTensor_lieDerivMetric_eq_add_shearForm g hV x u v w
    rw [h x, hψ x] at heq
    simp only [zero_apply, mul_zero, zero_mul, zero_add] at heq ⊢; linarith
  · ext u v w; rw [derivBilinearTensor_lieDerivMetric_eq_add_shearForm g hV x u v w, hψ x, hH x]
    simp

/-- Every homothetic vector field with constant `c` is an affine collineation. -/
theorem IsHomotheticFieldWith.isAffineCollineation (h : IsHomotheticFieldWith g c V) :
    IsAffineCollineation g V := by
  rw [isAffineCollineation_iff_derivBilinearTensor_lieDerivMetric_eq_zero]
  refine ⟨h.contMDiff, fun x ↦ ?_⟩
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hpair (σ τ : Π y : M, TangentSpace I y) :
      (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap
        (σ y) (τ y)) = fun y ↦ (2 * c) * g y (σ y) (τ y) :=
    funext fun y ↦ h.lieDerivMetric_apply y (σ y) (τ y)
  ext u v w
  rw [g.leviCivitaConnection.derivBilinearTensor_apply_eq_extend (fun σ τ hσ hτ ↦ hpair σ τ ▸
        (g.mdifferentiableAt_apply (by simp) hσ hτ).const_smul (2 * c)),
    hpair, mvfderiv_const_mul, smul_apply, smul_eq_mul,
    hcov.mvfderiv_eq (mdifferentiableAt_extend I E u) (mdifferentiableAt_extend I E v) w]
  simp only [extend_apply_self, LinearMap.toContinuousBilinearMap_apply, h.lieDerivMetric_apply,
    zero_apply]
  ring

/-- Every homothetic vector field is an affine collineation. -/
theorem IsHomotheticField.isAffineCollineation (h : IsHomotheticField g V) :
    IsAffineCollineation g V := let ⟨_, hc⟩ := h; hc.isAffineCollineation

/-- On a connected positive-dimensional manifold, any conformal Killing affine collineation is
homothetic. -/
theorem IsConformalKillingField.isHomotheticField_of_isAffineCollineation
    [PreconnectedSpace M] (hVc : IsConformalKillingField g V)
    (hVa : IsAffineCollineation g V) (hdim : 0 < Module.finrank ℝ E) :
    IsHomotheticField g V := by
  obtain ⟨ψ, hψ⟩ := hVc
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
  · exact ⟨0, hψ.congr fun x ↦ False.elim (IsEmpty.false x)⟩
  · have hmd : MDifferentiable I 𝓘(ℝ) ψ :=
      (hψ.contMDiff_conformalFactor hdim).mdifferentiable (by simp)
    have hzero : ∀ x, mfderiv I 𝓘(ℝ) ψ x = 0 := fun x ↦ TauCeti.mvfderiv_eq_zero_iff.1 (by
      rw [funext (hψ.conformalFactor_eq hdim)]
      exact (isAffineCollineation_iff_conformalFactor_shearForm.1 hVa).2.1 x)
    exact ⟨ψ x₀, hψ.congr fun x ↦ hmd.apply_eq_of_mfderiv_eq_zero hzero x x₀⟩

/-- Smoothness of a projective collineation vector field. -/
theorem IsProjectiveCollineationWith.contMDiff (h : IsProjectiveCollineationWith g φ V) :
    CMDiff ∞ (T% V) := h.1
/-- Smoothness of the projective potential `φ`. -/
theorem IsProjectiveCollineationWith.contMDiff_potential (h : IsProjectiveCollineationWith g φ V) :
    ContMDiff I 𝓘(ℝ) ∞ φ := h.2.1
/-- Pointwise projective collineation equation. -/
theorem IsProjectiveCollineationWith.lieDerivConnTensor_eq (h : IsProjectiveCollineationWith g φ V)
    (x : M) (u v : TangentSpace I x) :
    lieDerivConnTensor g V x u v = mvfderiv I φ x v • u + mvfderiv I φ x u • v := h.2.2 x u v
/-- A projective collineation with potential `0` is precisely an affine collineation. -/
@[simp, grind =] theorem isProjectiveCollineationWith_zero_iff :
    IsProjectiveCollineationWith g 0 V ↔ IsAffineCollineation g V := by
  rw [isProjectiveCollineationWith_iff, isAffineCollineation_iff]
  refine ⟨fun ⟨hV, _, h⟩ ↦ ⟨hV, fun x u v ↦ ?_⟩,
    fun ⟨hV, h⟩ ↦ ⟨hV, contMDiff_const, fun x u v ↦ ?_⟩⟩
  · simpa only [show (0 : M → ℝ) = fun _ ↦ (0 : ℝ) from rfl, mvfderiv_const, zero_apply,
      zero_smul, add_zero] using h x u v
  · simp only [show (0 : M → ℝ) = fun _ ↦ (0 : ℝ) from rfl, mvfderiv_const, zero_apply,
      zero_smul, add_zero, h x u v]
/-- Adding two projective collineations adds their projective potentials. -/
theorem IsProjectiveCollineationWith.add (h₁ : IsProjectiveCollineationWith g φ₁ V₁)
    (h₂ : IsProjectiveCollineationWith g φ₂ V₂) :
    IsProjectiveCollineationWith g (φ₁ + φ₂) (V₁ + V₂) := by
  refine ⟨h₁.contMDiff.add_section h₂.contMDiff,
    h₁.contMDiff_potential.add h₂.contMDiff_potential, fun x u v ↦ ?_⟩
  rw [lieDerivConnTensor_add g h₁.contMDiff h₂.contMDiff x u v,
    h₁.lieDerivConnTensor_eq x u v, h₂.lieDerivConnTensor_eq x u v,
    mvfderiv_add ((h₁.contMDiff_potential x).mdifferentiableAt (by simp))
      ((h₂.contMDiff_potential x).mdifferentiableAt (by simp)), add_apply, add_apply]
  module
/-- Scaling a projective collineation scales its projective potential. -/
theorem IsProjectiveCollineationWith.const_smul (h : IsProjectiveCollineationWith g φ V) (c : ℝ) :
    IsProjectiveCollineationWith g (c • φ) (c • V) := by
  refine ⟨h.contMDiff.const_smul_section, contMDiff_const.mul h.contMDiff_potential, fun x u v ↦ ?_⟩
  rw [lieDerivConnTensor_const_smul, h.lieDerivConnTensor_eq x u v,
    TauCeti.mvfderiv_const_smul_field, smul_apply, smul_apply]
  module
/-- Every affine collineation is a projective collineation. -/
theorem IsAffineCollineation.isProjectiveCollineation (h : IsAffineCollineation g V) :
    IsProjectiveCollineation g V := ⟨0, isProjectiveCollineationWith_zero_iff.2 h⟩
/-- The potential of a special projective collineation generates a gradient Killing field. -/
theorem IsSpecialProjectiveCollineationWith.isGradientKillingField
    (h : IsSpecialProjectiveCollineationWith g φ V) : IsGradientKillingField g φ :=
  (isGradientKillingField_iff_hessian_eq_zero h.1.contMDiff_potential).2 h.2
/-- Every special projective collineation is a projective collineation. -/
theorem IsSpecialProjectiveCollineation.isProjectiveCollineation
    (h : IsSpecialProjectiveCollineation g V) : IsProjectiveCollineation g V :=
  let ⟨_, hφ⟩ := h; ⟨_, hφ.1⟩
/-- Every affine collineation is a special projective collineation. -/
theorem IsAffineCollineation.isSpecialProjectiveCollineation (h : IsAffineCollineation g V) :
    IsSpecialProjectiveCollineation g V :=
  ⟨0, isProjectiveCollineationWith_zero_iff.2 h, g.hessian_const 0⟩

/-- **Yano characterization of projective collineations**: in positive dimension
`n = Module.finrank ℝ E > 0`, `IsProjectiveCollineationWith g φ V` holds iff `V` and `φ` are
`C^∞`, `d(conformalFactor g V) = ((n + 1) / n) dφ`, and
`∇_w(shearForm g V)(u, v) = (n / (2 (n + 1))) *`
`(g(u, w) dψ(v) + g(v, w) dψ(u) - (2 / n) g(u, v) dψ(w))`
where `ψ = conformalFactor g V`. -/
theorem isProjectiveCollineationWith_iff_mvfderiv_conformalFactor_and_derivBilinearTensor_shearForm
    (hdim : 0 < Module.finrank ℝ E) :
    IsProjectiveCollineationWith g φ V ↔ CMDiff ∞ (T% V) ∧ ContMDiff I 𝓘(ℝ) ∞ φ ∧
      (∀ x : M, mvfderiv I (conformalFactor g V) x =
        (((Module.finrank ℝ E : ℝ) + 1) / (Module.finrank ℝ E : ℝ)) • mvfderiv I φ x) ∧
      (∀ (x : M) (u v w : TangentSpace I x),
        g.leviCivitaConnection.derivBilinearTensor
            (fun y ↦ (shearForm g V y).toContinuousBilinearMap) x u v w =
          (Module.finrank ℝ E : ℝ) / (2 * ((Module.finrank ℝ E : ℝ) + 1)) *
            (g x u w * mvfderiv I (conformalFactor g V) x v +
              g x v w * mvfderiv I (conformalFactor g V) x u -
              (2 / (Module.finrank ℝ E : ℝ)) * g x u v *
                mvfderiv I (conformalFactor g V) x w)) := by
  have hn0 : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hdim.ne'
  have hn1 : (Module.finrank ℝ E : ℝ) + 1 ≠ 0 := by positivity
  rw [isProjectiveCollineationWith_iff]
  refine and_congr_right fun hV ↦ and_congr_right fun hφ ↦ ⟨fun h ↦ ?_, ?_⟩
  · have hdψ : ∀ x : M, mvfderiv I (conformalFactor g V) x =
        (((Module.finrank ℝ E : ℝ) + 1) / (Module.finrank ℝ E : ℝ)) • mvfderiv I φ x := by
      intro x; ext u
      have htr := trace_lieDerivConnTensor_eq_mvfderiv_divVec g hV x u
      let Rmap : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
        (mvfderiv I φ x).toLinearMap.smulRight u +
          mvfderiv I φ x u • (LinearMap.id : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
      have hLmap : { toFun := fun w ↦ lieDerivConnTensor g V x u w
                     map_add' := fun a b ↦ lieDerivConnTensor_add_right g V x u a b
                     map_smul' := fun r a ↦ lieDerivConnTensor_smul_right g V x r u a } = Rmap := by
        ext w; exact h x u w
      have htrR : LinearMap.trace ℝ (TangentSpace I x) Rmap =
          ((Module.finrank ℝ E : ℝ) + 1) * mvfderiv I φ x u := by
        simp only [Rmap, map_add, LinearMap.trace_smulRight, map_smul, LinearMap.trace_id,
          ContinuousLinearMap.coe_coe, smul_eq_mul, TauCeti.finrank_tangentSpace]; ring
      rw [hLmap, htrR] at htr
      rw [mvfderiv_conformalFactor, smul_apply, smul_eq_mul, ← htr, smul_apply, smul_eq_mul]
      field_simp [hn0]
    refine ⟨hdψ, fun x u v w ↦ ?_⟩
    have hcomm := derivBilinearTensor_lieDerivMetric g hV x u v w
    rw [h x w u, h x w v] at hcomm
    have hdφ (z : TangentSpace I x) : mvfderiv I φ x z =
        ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) *
          mvfderiv I (conformalFactor g V) x z := by
      have hz := congr($(hdψ x) z); rw [smul_apply, smul_eq_mul] at hz
      field_simp [hn0, hn1] at hz ⊢; linarith
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hdφ] at hcomm
    rw [g.apply_comm x w v,
      derivBilinearTensor_lieDerivMetric_eq_add_shearForm g hV x u v w] at hcomm
    field_simp [hn0, hn1] at hcomm ⊢; linarith
  · rintro ⟨hdψ, hH⟩ x u v
    have hdφ (z : TangentSpace I x) : mvfderiv I φ x z =
        ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) *
          mvfderiv I (conformalFactor g V) x z := by
      have hz := congr($(hdψ x) z); rw [smul_apply, smul_eq_mul] at hz
      field_simp [hn0, hn1] at hz ⊢; linarith
    have hL (a b c : TangentSpace I x) :
        g.leviCivitaConnection.derivBilinearTensor
            (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap)
            x a b c =
          2 * mvfderiv I φ x c * g x a b + mvfderiv I φ x a * g x b c +
            mvfderiv I φ x b * g x a c := by
      rw [derivBilinearTensor_lieDerivMetric_eq_add_shearForm g hV x a b c, hH x a b c,
        hdφ a, hdφ b, hdφ c]; field_simp [hn0, hn1]; ring
    rw [← sub_eq_zero]; refine (g.nondegenerate x).1 _ fun w ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, map_sub, sub_apply, map_add, add_apply,
      map_smul, smul_apply, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    have h2 := two_mul_apply_lieDerivConnTensor g hV x u v w
    rw [hL v w u, hL w u v, hL u v w, g.apply_comm x w u, g.apply_comm x v u,
      g.apply_comm x w v] at h2
    linarith

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- On a preconnected manifold, `dψ = a • dφ` integrates to `ψ = a * φ + c` globally. -/
theorem exists_const_eq_mul_add_of_mvfderiv_eq [PreconnectedSpace M]
    {ψ φ : M → ℝ} (hψ : MDifferentiable I 𝓘(ℝ) ψ) (hφ : MDifferentiable I 𝓘(ℝ) φ)
    (a : ℝ) (hderiv : ∀ x : M, mvfderiv I ψ x = a • mvfderiv I φ x) :
    ∃ c : ℝ, ∀ x : M, ψ x = a * φ x + c := by
  rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
  · exact ⟨0, fun x ↦ False.elim (IsEmpty.false x)⟩
  · let f : M → ℝ := fun x ↦ ψ x - a * φ x
    have hf : MDifferentiable I 𝓘(ℝ) f := hψ.sub (mdifferentiable_const.mul hφ)
    have hzero : ∀ x : M, mfderiv I 𝓘(ℝ) f x = 0 := fun x ↦ TauCeti.mvfderiv_eq_zero_iff.1 (by
      change mvfderiv I (fun y ↦ ψ y - a * φ y) x = 0
      rw [show (fun y ↦ ψ y - a * φ y) = ψ - a • φ from rfl,
        mvfderiv_sub (hψ x) ((hφ x).const_smul a), TauCeti.mvfderiv_const_smul_field,
        hderiv x, sub_self])
    refine ⟨ψ x₀ - a * φ x₀, fun x ↦ ?_⟩
    have heq : f x = f x₀ := hf.apply_eq_of_mfderiv_eq_zero hzero x x₀
    dsimp only [f] at heq; linarith

/-- On a preconnected positive-dimensional manifold, the normalized divergence of a projective
collineation satisfies `conformalFactor g V x = ((n + 1) / n) * φ x + c`. -/
theorem IsProjectiveCollineationWith.exists_const_conformalFactor_eq
    [PreconnectedSpace M] (hdim : 0 < Module.finrank ℝ E)
    (h : IsProjectiveCollineationWith g φ V) :
    ∃ c : ℝ, ∀ x : M, conformalFactor g V x =
      (((Module.finrank ℝ E : ℝ) + 1) / (Module.finrank ℝ E : ℝ)) * φ x + c :=
  exists_const_eq_mul_add_of_mvfderiv_eq
    ((contMDiff_conformalFactor g h.contMDiff).mdifferentiable (by simp))
    (h.contMDiff_potential.mdifferentiable (by simp)) _ fun x ↦
      ((isProjectiveCollineationWith_iff_mvfderiv_conformalFactor_and_derivBilinearTensor_shearForm
        hdim).1 h).2.2.1 x

/-- **Gradient-Killing product construction of affine collineations**: if `S₁` and `S₂` are
gradient Killing potentials, then `S₁ • grad_g S₂` is an affine collineation. -/
theorem isAffineCollineation_smul_lorentzGrad {S₁ S₂ : M → ℝ}
    (hS₁ : IsGradientKillingField g S₁) (hS₂ : IsGradientKillingField g S₂) :
    IsAffineCollineation g (S₁ • lorentzGrad g S₂) := by
  have hgrad₂ := TauCeti.Manifold.contMDiff_lorentzGrad g hS₂.contMDiff
  have haff₂ := (isHomotheticFieldWith_zero_iff.2 ⟨hgrad₂, hS₂.isKillingField⟩).isAffineCollineation
  refine ⟨hS₁.contMDiff.smul_section hgrad₂, fun x u v ↦ ?_⟩
  rw [lieDerivConnTensor_smul g hS₁.contMDiff hgrad₂ x u v,
    haff₂.lieDerivConnTensor_eq_zero x u v,
    hS₂.leviCivitaConnection_lorentzGrad_eq_zero x, hS₁.hessian_eq_zero x]
  simp only [LinearMap.zero_apply, zero_apply, smul_zero, zero_smul, add_zero]

/-- **Gradient-Killing times gradient-homothetic construction of special projective
collineations**: if `S` is a gradient Killing potential and `grad_g H` is homothetic with
constant `c`, then `S • grad_g H` is a special projective collineation with potential `c * S`. -/
theorem isSpecialProjectiveCollineationWith_smul_lorentzGrad_of_isHomotheticField
    {S H : M → ℝ} (hS : IsGradientKillingField g S) (hH : ContMDiff I 𝓘(ℝ) ∞ H)
    (hHom : IsHomotheticFieldWith g c (lorentzGrad g H)) :
    IsSpecialProjectiveCollineationWith g (fun x ↦ c * S x) (S • lorentzGrad g H) := by
  have hgradH := TauCeti.Manifold.contMDiff_lorentzGrad g hH
  refine ⟨⟨hS.contMDiff.smul_section hgradH, contMDiff_const.mul hS.contMDiff,
      fun x u v ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [lieDerivConnTensor_smul g hS.contMDiff hgradH x u v,
      hHom.isAffineCollineation.lieDerivConnTensor_eq_zero x u v,
      hHom.leviCivitaConnection_lorentzGrad_eq hH x v,
      hHom.leviCivitaConnection_lorentzGrad_eq hH x u,
      hS.hessian_eq_zero x, mvfderiv_const_mul]
    simp only [LinearMap.zero_apply, zero_smul, smul_zero, zero_add, add_zero, smul_smul,
      smul_apply, smul_eq_mul]
    rw [add_comm, mul_comm (mvfderiv I S x v) c, mul_comm (mvfderiv I S x u) c]
  · rw [hessian_const_mul g c hS.contMDiff x, hS.hessian_eq_zero x, smul_zero]

end ACPCProps

end AffineAndProjective

/-! ### 5. Four-Dimensional Minkowski Witnesses and Strict Separations -/

section MinkowskiWitnesses

private theorem leviCivitaConnection_minkowskiMetric4_eq_fderiv
    {W : Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hW : DifferentiableAt ℝ (W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) x)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    minkowskiMetric4.leviCivitaConnection W x u = fderiv ℝ W x u := by
  have hmd := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hW
  rw [TauCeti.Manifold.minkowskiMetric4_def,
    TauCeti.Manifold.leviCivitaConnection_constNondegenerateMetric_apply _ _ _ hmd u]
  let φ := tangentSpaceCastModel (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) x
  refine φ.injective ?_
  have hf := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (x := x) hW (φ u)
  rwa [ContinuousLinearEquiv.symm_apply_apply] at hf

/-- Metric gradient of the coordinate function `y ↦ y i` on 4D Minkowski space. -/
theorem lorentzGrad_minkowskiMetric4_coord (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    lorentzGrad minkowskiMetric4 (fun y ↦ y i) x =
      (if i = 0 then (-1 : ℝ) else 1) • EuclideanSpace.basisFun (Fin 4) ℝ i := by
  let v0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
    (if i = 0 then (-1 : ℝ) else 1) • EuclideanSpace.basisFun (Fin 4) ℝ i
  refine ((TauCeti.Manifold.eq_lorentzGrad_iff minkowskiMetric4 (fun y ↦ y i) x v0).2
    fun v ↦ ?_).symm
  rw [TauCeti.Manifold.minkowskiMetric4_apply, mvfderiv_eq_fderiv,
    show (fun y : EuclideanSpace ℝ (Fin 4) ↦ y i) = EuclideanSpace.proj (𝕜 := ℝ) i from rfl,
    ContinuousLinearMap.fderiv]
  change minkowskiBilin4CLM ((if i = 0 then (-1 : ℝ) else 1) • EuclideanSpace.basisFun (Fin 4) ℝ i)
    (NormedSpace.fromTangentSpace x v) = _
  rw [map_smul, smul_apply, smul_eq_mul]
  fin_cases i <;> simp [TauCeti.Manifold.minkowskiBilin4CLM_apply, EuclideanSpace.proj]

/-- Every coordinate function `y ↦ y i` defines a gradient Killing field on 4D Minkowski space.
-/
theorem isGradientKillingField_minkowskiMetric4_coord (i : Fin 4) :
    IsGradientKillingField minkowskiMetric4 (fun y : EuclideanSpace ℝ (Fin 4) ↦ y i) := by
  have hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff
  refine (isGradientKillingField_iff_leviCivitaConnection_lorentzGrad_eq_zero hφ).2 fun x ↦ ?_
  have hW : (lorentzGrad minkowskiMetric4 (fun y ↦ y i) :
      EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      fun _ ↦ (if i = 0 then (-1 : ℝ) else 1) • EuclideanSpace.basisFun (Fin 4) ℝ i :=
    funext (lorentzGrad_minkowskiMetric4_coord i)
  ext u
  rw [leviCivitaConnection_minkowskiMetric4_eq_fderiv (hW ▸ differentiableAt_const _) u,
    hW, fderiv_const_apply]; rfl

/-- The radial Euler vector field is the Minkowski metric gradient of `(1 / 2) g_M(y, y)`. -/
theorem lorentzGrad_minkowskiMetric4_half_sq :
    lorentzGrad minkowskiMetric4 (fun y ↦ (1 / 2 : ℝ) * minkowskiBilin4CLM y y) =
      minkowskiEulerVec := by
  funext x
  refine ((TauCeti.Manifold.eq_lorentzGrad_iff minkowskiMetric4
    (fun y ↦ (1 / 2 : ℝ) * minkowskiBilin4CLM y y) x (minkowskiEulerVec x)).2 fun v ↦ ?_).symm
  have hb := (minkowskiBilin4CLM.hasFDerivAt_of_bilinear
    (hasFDerivAt_id x) (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
  rw [TauCeti.Manifold.minkowskiMetric4_apply, TauCeti.Manifold.minkowskiEulerVec_apply,
    mvfderiv_eq_fderiv, show (fun y : EuclideanSpace ℝ (Fin 4) ↦
      (1 / 2 : ℝ) * minkowskiBilin4CLM y y) =
      fun y ↦ (1 / 2 : ℝ) * minkowskiBilin4CLM (id y) (id y) from rfl, hb.fderiv]
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp, ContinuousLinearMap.compL_apply,
    Pi.smul_apply, Function.comp_apply, add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.id_apply, smul_eq_mul, id_eq,
    ContinuousLinearEquiv.coe_coe, TauCeti.Manifold.minkowskiBilin4CLM_apply]
  ring

/-- The radial Euler vector field `minkowskiEulerVec` is homothetic with constant `1` on 4D
Minkowski space. -/
theorem isHomotheticFieldWith_minkowskiMetric4_radial :
    IsHomotheticFieldWith minkowskiMetric4 1 minkowskiEulerVec := by
  refine ⟨TauCeti.Manifold.contMDiff_minkowskiEulerVec, fun x u v ↦ ?_⟩
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.lieDerivMetric_apply,
    TauCeti.Manifold.leviCivitaConnection_minkowskiEulerVec]
  simp only [ContinuousLinearMap.id_apply]; ring

/-- **Minkowski affine collineation witness**: `(y ↦ y i) • grad_{g_M}(y ↦ y j)` is an
affine collineation on 4D Minkowski space. -/
theorem isAffineCollineation_minkowskiMetric4_quad (i j : Fin 4) :
    IsAffineCollineation minkowskiMetric4
      ((fun y : EuclideanSpace ℝ (Fin 4) ↦ y i) •
        lorentzGrad minkowskiMetric4 (fun y : EuclideanSpace ℝ (Fin 4) ↦ y j)) :=
  isAffineCollineation_smul_lorentzGrad
    (isGradientKillingField_minkowskiMetric4_coord i)
    (isGradientKillingField_minkowskiMetric4_coord j)

/-- **Strict separation (`AC \ CK`)**: `(y ↦ y 0) • grad_{g_M}(y ↦ y 1)` is an affine
collineation on 4D Minkowski space that is **not** conformal Killing. -/
theorem not_isConformalKillingField_minkowskiMetric4_quad :
    ¬ IsConformalKillingField minkowskiMetric4
      ((fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) •
        lorentzGrad minkowskiMetric4 (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1)) := by
  rintro ⟨ψ, hψ⟩
  let e0 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
  let e1 : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 1
  let W : Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y :=
    (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) •
      lorentzGrad minkowskiMetric4 (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1)
  have hW : (W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) =
      fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) y) • e1 :=
    funext fun y ↦ by simp [W, lorentzGrad_minkowskiMetric4_coord, e1, EuclideanSpace.proj]; rfl
  have hdiff : DifferentiableAt ℝ (W : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)) 0 :=
    hW ▸ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).differentiableAt.smul_const e1)
  have hcov (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (0 : EuclideanSpace ℝ (Fin 4))) :
      minkowskiMetric4.leviCivitaConnection W 0 u =
        (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 4)) u 0) • e1 := by
    rw [leviCivitaConnection_minkowskiMetric4_eq_fderiv hdiff u, hW,
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.smul_const e1).fderiv]
    rfl
  let t0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (0 : EuclideanSpace ℝ (Fin 4)) :=
    (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 4))).symm e0
  let t1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (0 : EuclideanSpace ℝ (Fin 4)) :=
    (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 4))).symm e1
  have hcov_t (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (0 : EuclideanSpace ℝ (Fin 4))) :
      minkowskiMetric4.leviCivitaConnection W 0 u =
        (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 4)) u 0) • t1 := hcov u
  have h01 := hψ.lieDerivMetric_apply 0 t0 t1
  change (minkowskiMetric4.lieDerivMetric
    minkowskiMetric4.leviCivitaConnection W 0) t0 t1 = _ at h01
  rw [minkowskiMetric4.lieDerivMetric_apply, hcov_t t0, hcov_t t1] at h01
  change minkowskiMetric4 0 ((NormedSpace.fromTangentSpace 0 t0 0) • t1) t1 +
    minkowskiMetric4 0 t0 ((NormedSpace.fromTangentSpace 0 t1 0) • t1) =
    2 * ψ 0 * minkowskiMetric4 0 t0 t1 at h01
  rw [TauCeti.Manifold.minkowskiMetric4_apply, TauCeti.Manifold.minkowskiMetric4_apply,
    TauCeti.Manifold.minkowskiMetric4_apply] at h01
  simp only [map_smul, t0, t1, ContinuousLinearEquiv.apply_symm_apply,
    TauCeti.Manifold.minkowskiBilin4CLM_apply, smul_eq_mul, e0, e1,
    EuclideanSpace.basisFun_apply] at h01
  norm_num at h01

/-- **Minkowski special projective collineation witness**: `(y ↦ y 0) • minkowskiEulerVec` is a
special projective collineation on 4D Minkowski space with potential `y ↦ y 0`. -/
theorem isSpecialProjectiveCollineationWith_minkowskiMetric4_quad :
    IsSpecialProjectiveCollineationWith minkowskiMetric4
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0)
      ((fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) • minkowskiEulerVec) := by
  have hH : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ (1 / 2 : ℝ) * minkowskiBilin4CLM y y) :=
    (contDiff_const.mul ((contDiff_const (c := minkowskiBilin4CLM).clm_apply
      contDiff_id).clm_apply contDiff_id)).contMDiff
  have hHom : IsHomotheticFieldWith minkowskiMetric4 1
      (lorentzGrad minkowskiMetric4 fun y ↦ (1 / 2 : ℝ) * minkowskiBilin4CLM y y) :=
    lorentzGrad_minkowskiMetric4_half_sq ▸ isHomotheticFieldWith_minkowskiMetric4_radial
  have hres := isSpecialProjectiveCollineationWith_smul_lorentzGrad_of_isHomotheticField
    (isGradientKillingField_minkowskiMetric4_coord 0) hH hHom
  rw [lorentzGrad_minkowskiMetric4_half_sq] at hres
  simpa only [one_mul] using hres

/-- **Strict separation (`SPC \ AC`)**: `(y ↦ y 0) • minkowskiEulerVec` is **not** an affine
collineation on 4D Minkowski space. -/
theorem not_isAffineCollineation_minkowskiMetric4_quad :
    ¬ IsAffineCollineation minkowskiMetric4
      ((fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) • minkowskiEulerVec) := by
  intro hAff
  let e0_vec : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.basisFun (Fin 4) ℝ 0
  let e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (0 : EuclideanSpace ℝ (Fin 4)) :=
    (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 4))).symm e0_vec
  have hP := isSpecialProjectiveCollineationWith_minkowskiMetric4_quad.1.lieDerivConnTensor_eq
    (0 : EuclideanSpace ℝ (Fin 4)) e0 e0
  have hd : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) (0 : EuclideanSpace ℝ (Fin 4)) e0 = 1 := by
    rw [mvfderiv_eq_fderiv, show (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) from rfl, ContinuousLinearMap.fderiv]
    change (EuclideanSpace.basisFun (Fin 4) ℝ 0 : EuclideanSpace ℝ (Fin 4)) 0 = 1
    simp [EuclideanSpace.basisFun_apply]
  rw [hAff.lieDerivConnTensor_eq_zero (0 : EuclideanSpace ℝ (Fin 4)) e0 e0, hd] at hP
  have hc := congrArg (fun v ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
    (NormedSpace.fromTangentSpace (0 : EuclideanSpace ℝ (Fin 4)) v)) hP
  simp only [map_zero, map_add, one_smul, e0, ContinuousLinearEquiv.apply_symm_apply] at hc
  have he0 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) e0_vec = 1 := by
    simp [e0_vec, EuclideanSpace.proj, EuclideanSpace.basisFun_apply]
  rw [he0] at hc
  norm_num at hc

end MinkowskiWitnesses

end PseudoRiemannian

end
