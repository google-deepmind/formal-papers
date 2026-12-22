module

public import PaperLib.Geometry.Riemannian.ParallelTransport
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Riemannian Retractions, Local Inverse Retractions, and Vector Transports

First-order retraction, local inverse retraction, and vector-transport infrastructure on smooth
and Riemannian manifolds for Riemannian optimization algorithms:

1. **Retractions (`Optimization.Retraction`)**: smooth maps `R : TM → M` satisfying centering
   `R x 0 = x` and local rigidity `DR_x(0) = id_{T_x M}`, together with fiberwise `C^1`
   regularity, differentiability, `HasMFDerivAt` at zero, and radial curve velocity
   `curveVelocity I (fun t ↦ R x (t • v)) 0 = v`.
2. **Local inverse retractions (`Optimization.InverseRetraction`)**: local inverses `R_x⁻¹`
   defined on open neighborhoods `nbhd x` of `x` satisfying `left_inv`, `right_inv`, `C^1`
   regularity, `R_x⁻¹ x = 0`, and `D(R_x⁻¹)_x = id_{T_x M}`.
3. **Vector transports (`Optimization.VectorTransport`, `Optimization.IsLinearVectorTransport`,
   `Optimization.IsIsometricVectorTransport`)**: tangent-vector transports `T x v w : T_{R x v} M`
   with zero-step identity and directional scalar homogeneity, optional fiberwise additivity
   (`IsLinearVectorTransport`), and inner-product/norm preservation
   (`IsIsometricVectorTransport`).
4. **Differentiated retraction transport (`Optimization.Retraction.diffTransport`) and
   line-search slope chain rule**: `R.diffTransport x v w = D R_x(v)[w]`, linearity, and
   `HasDerivAt` / `deriv` chain rules for `(f ∘ R x)(t • d)` along search rays.
5. **Canonical instances and sharpness witnesses**:
   - Euclidean space (`Retraction.euclidean`, `InverseRetraction.euclidean`,
     `VectorTransport.euclidean`), matching `diffTransport` and isometric transport;
   - Geodesically complete Riemannian manifolds (`Retraction.riemannianExp`,
     `InverseRetraction.riemannianLog`, `VectorTransport.parallelTransport`) via
     `TauCeti.Manifold.riemannianExp`, `TauCeti.Manifold.riemannianLog`, and
     `TauCeti.Manifold.geodesicParallelTransport`;
   - Sharpness witnesses: the quadratic retraction `x + v + v ^ 2` on `ℝ` whose
     `diffTransport` fails isometry, and a scalar-homogeneous transport on `ℝ^2` failing
     additivity.

## Main declarations

- **Retractions**: `Optimization.Retraction`, `Optimization.Retraction.contMDiff_fiber_model`,
  `Optimization.Retraction.contMDiff_fiber`, `Optimization.Retraction.mdifferentiable_fiber`,
  `Optimization.Retraction.mdifferentiableAt_fiber`, `Optimization.Retraction.mfderiv_zero_apply`,
  `Optimization.Retraction.hasMFDerivAt_zero`, `Optimization.Retraction.curveVelocity_smul_zero`.
- **Inverse retractions**: `Optimization.InverseRetraction`,
  `Optimization.InverseRetraction.apply_self`, `Optimization.InverseRetraction.contMDiffOn_fiber`,
  `Optimization.InverseRetraction.mdifferentiableAt_self`,
  `Optimization.InverseRetraction.mfderiv_self_apply`.
- **Vector transports**: `Optimization.VectorTransport`, `Optimization.IsLinearVectorTransport`,
  `Optimization.isLinearVectorTransport_iff`, `Optimization.VectorTransport.linearMap`,
  `Optimization.IsIsometricVectorTransport`, `Optimization.isIsometricVectorTransport_def`,
  `Optimization.IsIsometricVectorTransport.inner_eq`,
  `Optimization.IsIsometricVectorTransport.norm_eq`,
  `Optimization.isIsometricVectorTransport_iff_norm_eq`.
- **Differentiated retraction transport & line-search chain rule**:
  `Optimization.Retraction.diffTransport`, `Optimization.Retraction.diffTransport_apply`,
  `Optimization.Retraction.diffTransport_zero`, `Optimization.Retraction.diffTransport_smul`,
  `Optimization.isLinearVectorTransport_diffTransport`,
  `Optimization.hasDerivAt_comp_retraction_line`, `Optimization.deriv_comp_retraction_line`.
- **Canonical instances & witnesses**: `Optimization.Retraction.euclidean`,
  `Optimization.InverseRetraction.euclidean`, `Optimization.VectorTransport.euclidean`,
  `Optimization.diffTransport_euclidean_apply`, `Optimization.isLinearVectorTransport_euclidean`,
  `Optimization.isIsometricVectorTransport_euclidean`, `Optimization.Retraction.riemannianExp`,
  `Optimization.InverseRetraction.riemannianLog`,
  `Optimization.VectorTransport.parallelTransport`,
  `Optimization.isLinearVectorTransport_parallelTransport`,
  `Optimization.isIsometricVectorTransport_parallelTransport`,
  `Optimization.quadraticScalarRetraction`,
  `Optimization.not_isIsometricVectorTransport_quadraticScalarRetraction`,
  `Optimization.exists_vectorTransport_not_isLinearVectorTransport`.

## References

* Jonas Püschel, *Metric-Free Riemannian Optimization*, arXiv:2606.09465 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function Manifold Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Optimization

/-! ### 1. Retractions on Smooth and Riemannian Manifolds -/

section Retraction

/-- A **$C^1$ retraction** on a manifold `M` modelled on `I`: a `C^1` map `R : TM → M` sending
each zero vector `0_x` to `x` and satisfying `DR_x(0_x) = id_{T_x M}`,
expressed without requiring an ambient Riemannian bundle metric via radial curve velocities. -/
structure Retraction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] where
  /-- Underlying retraction map sending `(x, v)` to `R_x(v) ∈ M`. -/
  toFun : (x : M) → TangentSpace I x → M
  /-- Joint `C^1` smoothness of `(x, v) ↦ R_x(v)` on the tangent bundle `TM`. -/
  contMDiff : ContMDiff I.tangent I 1 (fun p : TangentBundle I M ↦ toFun p.proj p.snd)
  /-- Centering property: `R_x(0) = x` for every `x : M`. -/
  apply_zero : ∀ x : M, toFun x 0 = x
  /-- Local rigidity along rays: `d/dt|_{t=0} R_x(t v) = v` for every `x : M` and `v ∈ T_x M`. -/
  curveVelocity_zero : ∀ (x : M) (v : TangentSpace I x),
    curveVelocity I (fun t : ℝ ↦ toFun x (t • v)) 0 = v

attribute [ext] Retraction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Coercion of a `Retraction` to its underlying family of fiberwise maps. -/
instance instCoeFunRetraction :
    CoeFun (Retraction I M) (fun _ ↦ (x : M) → TangentSpace I x → M) where
  coe R := R.toFun

@[simp, grind =]
theorem Retraction.apply_zero_eq (R : Retraction I M) (x : M) : R x 0 = x :=
  R.apply_zero x

/-- Radial curve velocity at zero for a retraction: `d/dt|_{t=0} R_x(t v) = v`. -/
@[simp]
theorem Retraction.curveVelocity_smul_zero (R : Retraction I M) (x : M) (v : TangentSpace I x) :
    curveVelocity I (fun t : ℝ ↦ R x (t • v)) 0 = v :=
  R.curveVelocity_zero x v

/-- Model-space fiber map `u ↦ R x ((tangentSpaceCastModel I x).symm u)` is `C^1` on `E`. -/
theorem Retraction.contMDiff_fiber_model (R : Retraction I M) (x : M) :
    ContMDiff 𝓘(ℝ, E) I 1 (fun u : E ↦ R x ((tangentSpaceCastModel I x).symm u)) := by
  have hsec : ContMDiff 𝓘(ℝ, E) I.tangent 1
      (fun u : E ↦ TotalSpace.mk' E x ((tangentSpaceCastModel I x).symm u)) :=
    contMDiff_tangentBundle_mk_constBase (contMDiff_id (I := 𝓘(ℝ, E)) (n := 1)) x
  exact R.contMDiff.comp hsec

/-- Model-space fiber map `u ↦ R x ((tangentSpaceCastModel I x).symm u)` is differentiable. -/
theorem Retraction.mdifferentiable_fiber_model (R : Retraction I M) (x : M) :
    MDifferentiable 𝓘(ℝ, E) I (fun u : E ↦ R x ((tangentSpaceCastModel I x).symm u)) :=
  (R.contMDiff_fiber_model x).mdifferentiable one_ne_zero

/-- Model-space fiber map is differentiable at any `u : E`. -/
theorem Retraction.mdifferentiableAt_fiber_model (R : Retraction I M) (x : M) (u : E) :
    MDifferentiableAt 𝓘(ℝ, E) I (fun z : E ↦ R x ((tangentSpaceCastModel I x).symm z)) u :=
  (R.mdifferentiable_fiber_model x) u

/-- Model-space local rigidity of a retraction at `0`. -/
theorem Retraction.mfderiv_model_zero_apply (R : Retraction I M) (x : M) (v : TangentSpace I x) :
    mfderiv 𝓘(ℝ, E) I (fun u : E ↦ R x ((tangentSpaceCastModel I x).symm u)) 0
      ((NormedSpace.fromTangentSpace (0 : E)).symm (tangentSpaceCastModel I x v)) = v := by
  let g : E → M := fun u ↦ R x ((tangentSpaceCastModel I x).symm u)
  let u₀ : E := tangentSpaceCastModel I x v
  let c : ℝ → E := fun t ↦ t • u₀
  have hc : HasDerivAt c u₀ 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const u₀
  have hcomp : curveVelocity I (g ∘ c) 0 = mfderiv 𝓘(ℝ, E) I g (c 0) u₀ :=
    (R.mdifferentiableAt_fiber_model x (c 0)).curveVelocity_comp_mfderiv hc
  have hgc : (g ∘ c) = fun t : ℝ ↦ R x (t • v) := by
    funext t
    rfl
  have hc0 : c 0 = 0 := zero_smul ℝ u₀
  have hfrom : ((NormedSpace.fromTangentSpace (0 : E)).symm (tangentSpaceCastModel I x v) :
      TangentSpace 𝓘(ℝ, E) (0 : E)) = u₀ :=
    rfl
  rw [hgc, hc0, R.curveVelocity_smul_zero x v] at hcomp
  rw [hfrom]
  exact hcomp.symm

section RiemannianFiber

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Construct a `Retraction` from the standard Riemannian-bundle `mfderiv_zero_apply` axiom. -/
def Retraction.ofMfderivZero
    (toFun : (x : M) → TangentSpace I x → M)
    (contMDiff : ContMDiff I.tangent I 1 (fun p : TangentBundle I M ↦ toFun p.proj p.snd))
    (apply_zero : ∀ x : M, toFun x 0 = x)
    (mfderiv_zero_apply : ∀ (x : M) (v : TangentSpace I x),
      mfderiv 𝓘(ℝ, TangentSpace I x) I (toFun x) 0 v = v) :
    Retraction I M where
  toFun := toFun
  contMDiff := contMDiff
  apply_zero := apply_zero
  curveVelocity_zero x v := by
    have hfib : ContMDiff 𝓘(ℝ, TangentSpace I x) I 1 (toFun x) := by
      have hcast : ContMDiff 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, E) 1
          (tangentSpaceCastModel I x : TangentSpace I x → E) :=
        (tangentSpaceCastModel I x).toContinuousLinearMap.contMDiff (n := 1)
      have hsec : ContMDiff 𝓘(ℝ, TangentSpace I x) I.tangent 1
          (fun w : TangentSpace I x ↦ TotalSpace.mk' E x w) :=
        contMDiff_tangentBundle_mk_constBase hcast x
      exact contMDiff.comp hsec
    have hsymm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I x) 1
        ((tangentSpaceCastModel I x).symm : E → TangentSpace I x) :=
      (tangentSpaceCastModel I x).symm.toContinuousLinearMap.contMDiff (n := 1)
    let g : E → M := fun u ↦ toFun x ((tangentSpaceCastModel I x).symm u)
    let u₀ : E := tangentSpaceCastModel I x v
    let c : ℝ → E := fun t ↦ t • u₀
    have hc : HasDerivAt c u₀ 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const u₀
    have hc0 : c 0 = 0 := zero_smul ℝ u₀
    have hg_diff : MDifferentiableAt 𝓘(ℝ, E) I g (c 0) := by
      rw [hc0]
      exact ((hfib.comp hsymm).mdifferentiable one_ne_zero) 0
    have hvel := hg_diff.curveVelocity_comp_mfderiv hc
    have hvel0 : ∀ z : E, c 0 = z →
        curveVelocity I (fun t : ℝ ↦ toFun x (t • v)) 0 =
          mfderiv 𝓘(ℝ, E) I g z ((NormedSpace.fromTangentSpace z).symm u₀) := by
      rintro z rfl
      exact hvel
    have hcomp_deriv := mfderiv_comp_apply (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, TangentSpace I x))
      (I'' := I) (0 : E) ((hfib.mdifferentiable one_ne_zero) 0)
      ((hsymm.mdifferentiable one_ne_zero) 0) ((NormedSpace.fromTangentSpace (0 : E)).symm u₀)
    have hsymm_mf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I x)
        ((tangentSpaceCastModel I x).symm : E → TangentSpace I x) 0
        ((NormedSpace.fromTangentSpace (0 : E)).symm u₀) =
        ((NormedSpace.fromTangentSpace (0 : TangentSpace I x)).symm v) := by
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I x)
        ⇑(tangentSpaceCastModel I x).symm.toContinuousLinearMap 0
        ((NormedSpace.fromTangentSpace (0 : E)).symm u₀) = _
      rw [ContinuousLinearMap.mfderiv_eq]
      rfl
    rw [hsymm_mf] at hcomp_deriv
    have hfg : toFun x ∘ (tangentSpaceCastModel I x).symm = g := rfl
    rw [hfg, map_zero] at hcomp_deriv
    have hzero : mfderiv 𝓘(ℝ, TangentSpace I x) I (toFun x) 0
        ((NormedSpace.fromTangentSpace (0 : TangentSpace I x)).symm v) = v :=
      mfderiv_zero_apply x v
    exact (hvel0 0 hc0).trans (hcomp_deriv.trans hzero)

/-- For a Riemannian manifold, each fiber map `R x : T_x M → M` of a retraction is `C^1`. -/
theorem Retraction.contMDiff_fiber (R : Retraction I M) (x : M) :
    ContMDiff 𝓘(ℝ, TangentSpace I x) I 1 (R x) := by
  have hcast : ContMDiff 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, E) 1
      (tangentSpaceCastModel I x : TangentSpace I x → E) :=
    (tangentSpaceCastModel I x).toContinuousLinearMap.contMDiff (n := 1)
  exact (R.contMDiff_fiber_model x).comp hcast

/-- Each fiber map `R x : T_x M → M` of a retraction is manifold differentiable everywhere. -/
theorem Retraction.mdifferentiable_fiber (R : Retraction I M) (x : M) :
    MDifferentiable 𝓘(ℝ, TangentSpace I x) I (R x) :=
  (R.contMDiff_fiber x).mdifferentiable one_ne_zero

/-- Each fiber map `R x : T_x M → M` is differentiable at every `v ∈ T_x M`. -/
theorem Retraction.mdifferentiableAt_fiber (R : Retraction I M) (x : M)
    (v : TangentSpace I x) :
    MDifferentiableAt 𝓘(ℝ, TangentSpace I x) I (R x) v :=
  (R.mdifferentiable_fiber x) v

/-- Local rigidity in `mfderiv` form: `mfderiv 𝓘(ℝ, T_x M) I (R x) 0 v = v`. -/
@[simp, grind =]
theorem Retraction.mfderiv_zero_apply (R : Retraction I M) (x : M) (v : TangentSpace I x) :
    mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0 v = v := by
  let f : E → M := fun u ↦ R x ((tangentSpaceCastModel I x).symm u)
  let g : TangentSpace I x → E := tangentSpaceCastModel I x
  have hf : MDifferentiableAt 𝓘(ℝ, E) I f (g 0) := R.mdifferentiableAt_fiber_model x (g 0)
  have hg : MDifferentiableAt 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, E) g 0 :=
    ((tangentSpaceCastModel I x).toContinuousLinearMap.contMDiff (n := 1)).mdifferentiable
      one_ne_zero 0
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, TangentSpace I x)) (I' := 𝓘(ℝ, E)) (I'' := I)
    (0 : TangentSpace I x) hf hg ((NormedSpace.fromTangentSpace (0 : TangentSpace I x)).symm v)
  have hfg : f ∘ g = R x := by
    funext u
    rfl
  rw [hfg] at hcomp
  have hzero : ∀ z : E, z = 0 →
      mfderiv 𝓘(ℝ, E) I f z ((NormedSpace.fromTangentSpace z).symm (g v)) = v := by
    rintro z rfl
    exact R.mfderiv_model_zero_apply x v
  have hgv : mfderiv 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, E) g 0
      ((NormedSpace.fromTangentSpace (0 : TangentSpace I x)).symm v) =
      (NormedSpace.fromTangentSpace (g 0)).symm (g v) := by
    change mfderiv 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, E)
      ⇑(tangentSpaceCastModel I x).toContinuousLinearMap 0
      ((NormedSpace.fromTangentSpace (0 : TangentSpace I x)).symm v) = _
    rw [ContinuousLinearMap.mfderiv_eq]
    rfl
  rw [hgv] at hcomp
  exact hcomp.trans (hzero (g 0) (map_zero _))

/-- The manifold derivative of `R x` at `0` equals the canonical identity `fromTangentSpace`. -/
theorem Retraction.hasMFDerivAt_zero (R : Retraction I M) (x : M) :
    HasMFDerivAt 𝓘(ℝ, TangentSpace I x) I (R x) 0
      (NormedSpace.fromTangentSpace (0 : TangentSpace I x)).toContinuousLinearMap := by
  have hmf : mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0 =
      (NormedSpace.fromTangentSpace (0 : TangentSpace I x)).toContinuousLinearMap := by
    ext v
    exact R.mfderiv_zero_apply x v
  rw [← hmf]
  exact (R.mdifferentiableAt_fiber x 0).hasMFDerivAt

end RiemannianFiber

end Retraction

/-! ### 2. Local Inverse Retractions -/

section InverseRetraction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A **local inverse retraction** associated with a retraction `R : Retraction I M`: at each
base point `x : M`, a `C^1` map `R_x⁻¹` defined on an open neighborhood `nbhd x` of `x` that
is a right inverse of `R_x` on `nbhd x` and a left inverse of `R_x` near `0 ∈ T_x M`. -/
structure InverseRetraction (R : Retraction I M) where
  /-- Open domain neighborhood `nbhd x ⊆ M` around each base point `x : M`. -/
  nbhd : M → Set M
  /-- Inverse retraction map `y ↦ R_x⁻¹(y) ∈ T_x M`. -/
  toFun : (x : M) → M → TangentSpace I x
  /-- `nbhd x` is open in `M`. -/
  isOpen_nbhd : ∀ x : M, IsOpen (nbhd x)
  /-- The base point `x` belongs to `nbhd x`. -/
  mem_nbhd : ∀ x : M, x ∈ nbhd x
  /-- Local left inverse near `0`: `R_x⁻¹(R_x(v)) = v` on a neighborhood of `0 ∈ T_x M`. -/
  left_inv : ∀ x : M, ∀ᶠ v in 𝓝 (0 : TangentSpace I x), toFun x (R x v) = v
  /-- Right inverse on `nbhd x`: `R_x(R_x⁻¹(y)) = y` for every `y ∈ nbhd x`. -/
  right_inv : ∀ x : M, ∀ y ∈ nbhd x, R x (toFun x y) = y
  /-- `C^1` regularity on `nbhd x` measured into the model space `E`. -/
  contMDiffOn : ∀ x : M,
    ContMDiffOn I 𝓘(ℝ, E) 1 (fun y : M ↦ tangentSpaceCastModel I x (toFun x y)) (nbhd x)

attribute [ext] InverseRetraction

/-- Coercion of an `InverseRetraction` to its underlying family of fiberwise maps. -/
instance instCoeFunInverseRetraction (R : Retraction I M) :
    CoeFun (InverseRetraction R) (fun _ ↦ (x : M) → M → TangentSpace I x) where
  coe Rinv := Rinv.toFun

/-- An inverse retraction vanishes at the base point: `R_x⁻¹(x) = 0`. -/
@[simp, grind =]
theorem InverseRetraction.apply_self {R : Retraction I M} (Rinv : InverseRetraction R) (x : M) :
    Rinv x x = 0 := by
  have h0 := (Rinv.left_inv x).self_of_nhds
  simpa only [R.apply_zero_eq x] using h0

/-- Model-space local differential of an inverse retraction at the base point `x` is the
identity. -/
theorem InverseRetraction.mfderiv_model_self_apply {R : Retraction I M}
    (Rinv : InverseRetraction R) (x : M) (w : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, E) (fun y : M ↦ tangentSpaceCastModel I x (Rinv x y)) x w =
      (NormedSpace.fromTangentSpace
        (tangentSpaceCastModel I x (Rinv x x))).symm (tangentSpaceCastModel I x w) := by
  let g : M → E := fun y ↦ tangentSpaceCastModel I x (Rinv x y)
  let h : E → M := fun u ↦ R x ((tangentSpaceCastModel I x).symm u)
  have hg_at : MDifferentiableAt I 𝓘(ℝ, E) g x :=
    ((Rinv.contMDiffOn x).contMDiffAt
      ((Rinv.isOpen_nbhd x).mem_nhds (Rinv.mem_nbhd x))).mdifferentiableAt one_ne_zero
  have hh_at : MDifferentiableAt 𝓘(ℝ, E) I h 0 := R.mdifferentiableAt_fiber_model x 0
  have hleft_nhds : ∀ᶠ u : E in 𝓝 0, (g ∘ h) u = id u := by
    have hcont : ContinuousAt ((tangentSpaceCastModel I x).symm : E → TangentSpace I x) 0 :=
      (tangentSpaceCastModel I x).symm.continuous.continuousAt
    have hpre : ((tangentSpaceCastModel I x).symm ⁻¹'
        {v : TangentSpace I x | Rinv x (R x v) = v}) ∈ 𝓝 (0 : E) :=
      hcont.preimage_mem_nhds
        (Filter.eventually_iff.mp (by simpa only [map_zero] using Rinv.left_inv x))
    filter_upwards [hpre] with u hu
    change tangentSpaceCastModel I x (Rinv x (R x ((tangentSpaceCastModel I x).symm u))) = u
    rw [Set.mem_preimage, Set.mem_ofPred_eq] at hu
    rw [hu]
    exact (tangentSpaceCastModel I x).apply_symm_apply u
  let u₀ : TangentSpace 𝓘(ℝ, E) (0 : E) :=
    (NormedSpace.fromTangentSpace (0 : E)).symm (tangentSpaceCastModel I x w)
  have hcomp_deriv := mfderiv_comp_apply (I := 𝓘(ℝ, E)) (I' := I) (I'' := 𝓘(ℝ, E))
    (g := g) (f := h) (0 : E) (by simpa [h, R.apply_zero_eq x] using hg_at) hh_at u₀
  have hev : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g ∘ h) 0 = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id 0 :=
    Filter.EventuallyEq.mfderiv_eq hleft_nhds
  have hval := (DFunLike.congr_fun hev u₀).symm.trans hcomp_deriv
  have h0_eq : h 0 = x := by
    simp only [h, map_zero, R.apply_zero_eq x]
  have hrig : mfderiv 𝓘(ℝ, E) I h 0 u₀ = w :=
    R.mfderiv_model_zero_apply x w
  rw [hrig, h0_eq] at hval
  have hid : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id 0 u₀ =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (tangentSpaceCastModel I x (Rinv x x))).symm (tangentSpaceCastModel I x w) := by
    rw [mfderiv_id]
    rfl
  exact hval.symm.trans hid

section RiemannianInverse

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Construct an `InverseRetraction` from `ContMDiffOn I 𝓘(ℝ, T_x M) 1`. -/
def InverseRetraction.ofContMDiffOn {R : Retraction I M}
    (nbhd : M → Set M)
    (toFun : (x : M) → M → TangentSpace I x)
    (isOpen_nbhd : ∀ x : M, IsOpen (nbhd x))
    (mem_nbhd : ∀ x : M, x ∈ nbhd x)
    (left_inv : ∀ x : M, ∀ᶠ v in 𝓝 (0 : TangentSpace I x), toFun x (R x v) = v)
    (right_inv : ∀ x : M, ∀ y ∈ nbhd x, R x (toFun x y) = y)
    (contMDiffOn_fiber : ∀ x : M, ContMDiffOn I 𝓘(ℝ, TangentSpace I x) 1 (toFun x) (nbhd x)) :
    InverseRetraction R where
  nbhd := nbhd
  toFun := toFun
  isOpen_nbhd := isOpen_nbhd
  mem_nbhd := mem_nbhd
  left_inv := left_inv
  right_inv := right_inv
  contMDiffOn x :=
    ((tangentSpaceCastModel I x).toContinuousLinearMap.contMDiff (n := 1)).comp_contMDiffOn
      (contMDiffOn_fiber x)

/-- On a Riemannian manifold, an inverse retraction `R_x⁻¹` is `C^1` on `nbhd x` into `T_x M`. -/
theorem InverseRetraction.contMDiffOn_fiber {R : Retraction I M}
    (Rinv : InverseRetraction R) (x : M) :
    ContMDiffOn I 𝓘(ℝ, TangentSpace I x) 1 (Rinv x) (Rinv.nbhd x) := by
  have hsymm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, TangentSpace I x) 1
      ((tangentSpaceCastModel I x).symm : E → TangentSpace I x) :=
    (tangentSpaceCastModel I x).symm.toContinuousLinearMap.contMDiff (n := 1)
  have hcomp := hsymm.comp_contMDiffOn (Rinv.contMDiffOn x)
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using hcomp

/-- An inverse retraction is differentiable at `x`. -/
theorem InverseRetraction.mdifferentiableAt_self {R : Retraction I M}
    (Rinv : InverseRetraction R) (x : M) :
    MDifferentiableAt I 𝓘(ℝ, TangentSpace I x) (Rinv x) x :=
  ((Rinv.contMDiffOn_fiber x).contMDiffAt
    ((Rinv.isOpen_nbhd x).mem_nhds (Rinv.mem_nbhd x))).mdifferentiableAt one_ne_zero

/-- The manifold differential of `R_x⁻¹` at `x` is the identity on `T_x M`. -/
@[simp, grind =]
theorem InverseRetraction.mfderiv_self_apply {R : Retraction I M}
    (Rinv : InverseRetraction R) (x : M) (w : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, TangentSpace I x) (Rinv x) x w = w := by
  have hg : MDifferentiableAt I 𝓘(ℝ, TangentSpace I x) (Rinv x) x :=
    Rinv.mdifferentiableAt_self x
  have hh : MDifferentiableAt 𝓘(ℝ, TangentSpace I x) I (R x) 0 :=
    R.mdifferentiableAt_fiber x 0
  let w₀ : TangentSpace 𝓘(ℝ, TangentSpace I x) (0 : TangentSpace I x) :=
    (NormedSpace.fromTangentSpace (0 : TangentSpace I x)).symm w
  have hcomp_deriv := mfderiv_comp_apply (I := 𝓘(ℝ, TangentSpace I x)) (I' := I)
    (I'' := 𝓘(ℝ, TangentSpace I x)) (g := Rinv x) (f := R x) 0
    (by simpa only [R.apply_zero_eq x] using hg) hh w₀
  have hid := (hasMFDerivAt_id (I := 𝓘(ℝ, TangentSpace I x))
    (0 : TangentSpace I x)).congr_of_eventuallyEq (Rinv.left_inv x)
  have hcast : ∀ {a b : TangentSpace I x} (hab : a = b) (u : TangentSpace I x),
      tangentSpaceCast 𝓘(ℝ, TangentSpace I x) a b ((NormedSpace.fromTangentSpace a).symm u) =
        (NormedSpace.fromTangentSpace b).symm u := by
    rintro a _ rfl u
    rfl
  have hleft_val : mfderiv 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, TangentSpace I x) (Rinv x ∘ R x) 0 w₀ =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((Rinv x ∘ R x) 0)).symm w := by
    change mfderiv 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, TangentSpace I x)
      (fun v ↦ Rinv x (R x v)) 0 w₀ =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) ((fun v ↦ Rinv x (R x v)) 0)).symm w
    rw [hid.mfderiv]
    exact hcast (by simp only [R.apply_zero_eq, Rinv.apply_self]) w
  have hrig : mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0 w₀ = w :=
    R.mfderiv_zero_apply x w
  rw [hrig, R.apply_zero_eq x] at hcomp_deriv
  exact hcomp_deriv.symm.trans hleft_val

end RiemannianInverse

end InverseRetraction

/-! ### 3. Vector Transports, Linearity, and Isometric Transports -/

section VectorTransport

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A **vector transport** associated with a retraction `R : Retraction I M`: a family of maps
`T x v : T_x M → T_{R_x(v)} M` with explicit base point `x : M`, agreeing with the identity at
`v = 0` and preserving scalar multiplication in the transported direction. -/
structure VectorTransport (R : Retraction I M) where
  /-- Transport map `T x v w ∈ T_{R_x(v)} M` for base point `x`, step `v`, and direction `w`. -/
  toFun : (x : M) → (v : TangentSpace I x) → TangentSpace I x → TangentSpace I (R x v)
  /-- Zero-step identity: transporting along `v = 0` acts as the identity on `T_x M`. -/
  map_zero_step : ∀ (x : M) (w : TangentSpace I x), toFun x 0 w = w
  /-- Scalar homogeneity in the transported vector `w`. -/
  map_smul_dir : ∀ (x : M) (v : TangentSpace I x) (c : ℝ) (w : TangentSpace I x),
    toFun x v (c • w) = c • toFun x v w

attribute [ext] VectorTransport

/-- Coercion of a `VectorTransport` to its underlying family of fiberwise maps. -/
instance instCoeFunVectorTransport (R : Retraction I M) :
    CoeFun (VectorTransport R)
      (fun _ ↦ (x : M) → (v : TangentSpace I x) → TangentSpace I x → TangentSpace I (R x v)) where
  coe T := T.toFun

@[simp, grind =]
theorem VectorTransport.map_zero_step_eq {R : Retraction I M} (T : VectorTransport R)
    (x : M) (w : TangentSpace I x) : T x 0 w = w :=
  T.map_zero_step x w

@[simp, grind =]
theorem VectorTransport.map_smul_dir_eq {R : Retraction I M} (T : VectorTransport R)
    (x : M) (v : TangentSpace I x) (c : ℝ) (w : TangentSpace I x) :
    T x v (c • w) = c • T x v w :=
  T.map_smul_dir x v c w

/-- A vector transport `T` maps `0` to `0`. -/
@[simp, grind =]
theorem VectorTransport.map_zero_dir {R : Retraction I M} (T : VectorTransport R)
    (x : M) (v : TangentSpace I x) : T x v 0 = 0 := by
  simpa only [zero_smul] using T.map_smul_dir x v 0 0

/-- Typeclass asserting additivity (hence `ℝ`-linearity) of a vector transport in the transported
tangent vector. -/
class IsLinearVectorTransport {R : Retraction I M} (T : VectorTransport R) : Prop where
  /-- Additivity in the transported tangent vector `w`. -/
  map_add : ∀ (x : M) (v w₁ w₂ : TangentSpace I x), T x v (w₁ + w₂) = T x v w₁ + T x v w₂

/-- Characterization of `IsLinearVectorTransport`. -/
theorem isLinearVectorTransport_iff {R : Retraction I M} (T : VectorTransport R) :
    IsLinearVectorTransport T ↔
      ∀ (x : M) (v w₁ w₂ : TangentSpace I x), T x v (w₁ + w₂) = T x v w₁ + T x v w₂ :=
  ⟨fun h ↦ h.map_add, fun h ↦ ⟨h⟩⟩

/-- Bundle a linear vector transport `T x v` as a `ℝ`-linear map `T_x M →ₗ[ℝ] T_{R_x(v)} M`. -/
def VectorTransport.linearMap {R : Retraction I M} (T : VectorTransport R)
    [IsLinearVectorTransport T] (x : M) (v : TangentSpace I x) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I (R x v) where
  toFun := T x v
  map_add' := IsLinearVectorTransport.map_add x v
  map_smul' c w := T.map_smul_dir x v c w

/-- Defining equality between `T.linearMap x v` and `T x v`. -/
theorem VectorTransport.linearMap_def {R : Retraction I M} (T : VectorTransport R)
    [IsLinearVectorTransport T] (x : M) (v : TangentSpace I x) :
    (T.linearMap x v : TangentSpace I x → TangentSpace I (R x v)) = T x v := by
  rfl

@[simp, grind =]
theorem VectorTransport.linearMap_apply {R : Retraction I M} (T : VectorTransport R)
    [IsLinearVectorTransport T] (x : M) (v w : TangentSpace I x) :
    T.linearMap x v w = T x v w := by
  rfl

/-- Additivity lemma for a linear vector transport. -/
@[simp, grind =]
theorem VectorTransport.map_add_dir {R : Retraction I M} (T : VectorTransport R)
    [IsLinearVectorTransport T] (x : M) (v w₁ w₂ : TangentSpace I x) :
    T x v (w₁ + w₂) = T x v w₁ + T x v w₂ :=
  IsLinearVectorTransport.map_add x v w₁ w₂

section Isometric

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Predicate stating that a vector transport `T` preserves Riemannian inner products between
`T_x M` and `T_{R_x(v)} M`. -/
def IsIsometricVectorTransport {R : Retraction I M} (T : VectorTransport R) : Prop :=
  ∀ (x : M) (v w₁ w₂ : TangentSpace I x),
    inner ℝ (T x v w₁) (T x v w₂) = inner ℝ w₁ w₂

/-- Unfolding identity for `IsIsometricVectorTransport`. -/
theorem isIsometricVectorTransport_def {R : Retraction I M} (T : VectorTransport R) :
    IsIsometricVectorTransport T ↔
      ∀ (x : M) (v w₁ w₂ : TangentSpace I x),
        inner ℝ (T x v w₁) (T x v w₂) = inner ℝ w₁ w₂ :=
  Iff.rfl

/-- An isometric vector transport preserves pairwise inner products. -/
theorem IsIsometricVectorTransport.inner_eq {R : Retraction I M} {T : VectorTransport R}
    (hT : IsIsometricVectorTransport T) (x : M) (v w₁ w₂ : TangentSpace I x) :
    inner ℝ (T x v w₁) (T x v w₂) = inner ℝ w₁ w₂ :=
  hT x v w₁ w₂

/-- An isometric vector transport preserves Riemannian tangent norms. -/
theorem IsIsometricVectorTransport.norm_eq {R : Retraction I M} {T : VectorTransport R}
    (hT : IsIsometricVectorTransport T) (x : M) (v w : TangentSpace I x) :
    ‖T x v w‖ = ‖w‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [real_inner_self_eq_norm_sq] using hT x v w w

/-- Polarization: a linear vector transport is isometric if and only if it preserves tangent
norms. -/
theorem isIsometricVectorTransport_iff_norm_eq {R : Retraction I M} (T : VectorTransport R)
    [IsLinearVectorTransport T] :
    IsIsometricVectorTransport T ↔
      ∀ (x : M) (v w : TangentSpace I x), ‖T x v w‖ = ‖w‖ := by
  refine ⟨fun h x v w ↦ h.norm_eq x v w, fun h x v w₁ w₂ ↦ ?_⟩
  have h1 : ‖T x v (w₁ + w₂)‖ ^ 2 = ‖w₁ + w₂‖ ^ 2 := by rw [h x v (w₁ + w₂)]
  have h2 : ‖T x v w₁‖ ^ 2 = ‖w₁‖ ^ 2 := by rw [h x v w₁]
  have h3 : ‖T x v w₂‖ ^ 2 = ‖w₂‖ ^ 2 := by rw [h x v w₂]
  rw [T.map_add_dir, norm_add_sq_real, norm_add_sq_real, h2, h3] at h1
  linarith

end Isometric

end VectorTransport

/-! ### 4. Differentiated Retraction Transport and Line-Search Chain Rule -/

section DiffTransport

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The **differentiated retraction vector transport** `T_{R_x}(v) w := D R_x(v)[w]`, defined on
any smooth manifold via the canonical model identification `tangentSpaceCastModel I x`. -/
def Retraction.diffTransport (R : Retraction I M) : VectorTransport R where
  toFun x v w :=
    mfderiv 𝓘(ℝ, E) I (fun u : E ↦ R x ((tangentSpaceCastModel I x).symm u))
      (tangentSpaceCastModel I x v)
      ((NormedSpace.fromTangentSpace (tangentSpaceCastModel I x v)).symm
        (tangentSpaceCastModel I x w))
  map_zero_step x w := R.mfderiv_model_zero_apply x w
  map_smul_dir x v c w := by
    simp only [map_smul]
    rfl

/-- Model-space formula for `Retraction.diffTransport`. -/
theorem Retraction.diffTransport_model_apply (R : Retraction I M) (x : M)
    (v w : TangentSpace I x) :
    R.diffTransport x v w =
      mfderiv 𝓘(ℝ, E) I (fun u : E ↦ R x ((tangentSpaceCastModel I x).symm u))
        (tangentSpaceCastModel I x v)
        ((NormedSpace.fromTangentSpace (tangentSpaceCastModel I x v)).symm
          (tangentSpaceCastModel I x w)) := by
  rfl

/-- Zero-step evaluation of `diffTransport`. -/
theorem Retraction.diffTransport_zero (R : Retraction I M) (x : M) (w : TangentSpace I x) :
    R.diffTransport x 0 w = w :=
  R.diffTransport.map_zero_step x w

/-- Scalar homogeneity of `diffTransport` in the transported direction. -/
theorem Retraction.diffTransport_smul (R : Retraction I M) (x : M)
    (v : TangentSpace I x) (c : ℝ) (w : TangentSpace I x) :
    R.diffTransport x v (c • w) = c • R.diffTransport x v w :=
  R.diffTransport.map_smul_dir x v c w

/-- Differentiated retraction transport is always linear in the transported vector. -/
instance isLinearVectorTransport_diffTransport (R : Retraction I M) :
    IsLinearVectorTransport R.diffTransport where
  map_add x v w₁ w₂ := by
    rw [Retraction.diffTransport_model_apply, Retraction.diffTransport_model_apply,
      Retraction.diffTransport_model_apply, map_add, map_add, map_add]
    rfl

/-- On a Riemannian manifold, `R.diffTransport x v w` equals `mfderiv 𝓘(ℝ, T_x M) I (R x) v w`. -/
theorem Retraction.diffTransport_apply [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (R : Retraction I M) (x : M) (v w : TangentSpace I x) :
    R.diffTransport x v w = mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) v w := by
  let f : E → M := fun u ↦ R x ((tangentSpaceCastModel I x).symm u)
  let g : TangentSpace I x → E := tangentSpaceCastModel I x
  have hf : MDifferentiableAt 𝓘(ℝ, E) I f (g v) := R.mdifferentiableAt_fiber_model x (g v)
  have hg : MDifferentiableAt 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, E) g v :=
    ((tangentSpaceCastModel I x).toContinuousLinearMap.contMDiff (n := 1)).mdifferentiable
      one_ne_zero v
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, TangentSpace I x)) (I' := 𝓘(ℝ, E)) (I'' := I)
    v hf hg ((NormedSpace.fromTangentSpace v).symm w)
  have hfg : f ∘ g = R x := by
    funext u
    rfl
  rw [hfg] at hcomp
  have hg_deriv : mfderiv 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, E) g v
      ((NormedSpace.fromTangentSpace v).symm w) =
      ((NormedSpace.fromTangentSpace (g v)).symm (g w) : TangentSpace 𝓘(ℝ, E) (g v)) := by
    change mfderiv 𝓘(ℝ, TangentSpace I x) 𝓘(ℝ, E)
      ⇑(tangentSpaceCastModel I x).toContinuousLinearMap v
      ((NormedSpace.fromTangentSpace v).symm w) = _
    rw [ContinuousLinearMap.mfderiv_eq]
    rfl
  rw [hg_deriv] at hcomp
  exact hcomp.symm

/-- **Line-search slope chain rule (`HasDerivAt`)**: along a retraction search ray
`s ↦ R x (s • d)`, the derivative of `s ↦ f (R x (s • d))` at `t` is
`df(R x (t • d))[R.diffTransport x (t • d) d]`. -/
theorem hasDerivAt_comp_retraction_line (R : Retraction I M)
    {f : M → ℝ} {x : M} {d : TangentSpace I x} {t : ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ) f (R x (t • d))) :
    HasDerivAt (fun s : ℝ ↦ f (R x (s • d)))
      (mvfderiv I f (R x (t • d)) (R.diffTransport x (t • d) d)) t := by
  let g : E → M := fun u ↦ R x ((tangentSpaceCastModel I x).symm u)
  let u₀ : E := tangentSpaceCastModel I x d
  let c : ℝ → E := fun s ↦ s • u₀
  have hc : HasDerivAt c u₀ t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const u₀
  have hdiff_g : MDifferentiableAt 𝓘(ℝ, E) I g (c t) :=
    R.mdifferentiableAt_fiber_model x (c t)
  have hct_eq : c t = tangentSpaceCastModel I x (t • d) := by
    simp only [c, u₀, map_smul]
  have hdt_eq : R.diffTransport x (t • d) d = mfderiv 𝓘(ℝ, E) I g (c t) u₀ := by
    rw [R.diffTransport_model_apply, hct_eq]
    rfl
  have hcurve_eq : (fun s : ℝ ↦ R x (s • d)) = g ∘ c := by
    funext s
    rfl
  have hmf : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ R x (s • d)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (R.diffTransport x (t • d) d)) := by
    have hcomp := hdiff_g.hasMFDerivAt.comp t hc.hasFDerivAt.hasMFDerivAt
    rw [← hcurve_eq] at hcomp
    refine hcomp.congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro z
    rw [hdt_eq]
    change mfderiv 𝓘(ℝ, E) I g (c t) ((show ℝ from z) • u₀) =
      (show ℝ from z) • mfderiv 𝓘(ℝ, E) I g (c t) u₀
    exact map_smul _ _ _
  exact TauCeti.Manifold.hasDerivAt_comp_curve hf hmf

/-- **Line-search slope chain rule (`deriv`)**: explicit `deriv` version of
`hasDerivAt_comp_retraction_line`. -/
theorem deriv_comp_retraction_line (R : Retraction I M)
    {f : M → ℝ} {x : M} {d : TangentSpace I x} {t : ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ) f (R x (t • d))) :
    deriv (fun s : ℝ ↦ f (R x (s • d))) t =
      mvfderiv I f (R x (t • d)) (R.diffTransport x (t • d) d) :=
  (hasDerivAt_comp_retraction_line R hf).deriv

/-- At `t = 0`, the derivative of `s ↦ f (R x (s • d))` equals the directional derivative
`mvfderiv I f x d`. -/
theorem hasDerivAt_comp_retraction_line_zero (R : Retraction I M)
    {f : M → ℝ} {x : M} {d : TangentSpace I x} (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    HasDerivAt (fun s : ℝ ↦ f (R x (s • d))) (mvfderiv I f x d) 0 := by
  let g : E → M := fun u ↦ R x ((tangentSpaceCastModel I x).symm u)
  let u₀ : E := tangentSpaceCastModel I x d
  let c : ℝ → E := fun s ↦ s • u₀
  have hc : HasDerivAt c u₀ 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const u₀
  have hdiff_g : MDifferentiableAt 𝓘(ℝ, E) I g 0 :=
    R.mdifferentiableAt_fiber_model x 0
  have hcurve_eq : (fun s : ℝ ↦ R x (s • d)) = g ∘ c := by
    funext s
    rfl
  have hc0 : c 0 = 0 := zero_smul ℝ u₀
  have hrig : mfderiv 𝓘(ℝ, E) I g 0 u₀ = d :=
    R.mfderiv_model_zero_apply x d
  have hmf : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ ↦ R x (s • d)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight d) := by
    have hcomp := (hc0 ▸ hdiff_g.hasMFDerivAt).comp 0 hc.hasFDerivAt.hasMFDerivAt
    rw [← hcurve_eq] at hcomp
    refine hcomp.congr_mfderiv ?_
    apply ContinuousLinearMap.ext
    intro z
    rw [hc0, ← hrig]
    change mfderiv 𝓘(ℝ, E) I g 0 ((show ℝ from z) • u₀) =
      (show ℝ from z) • mfderiv 𝓘(ℝ, E) I g 0 u₀
    exact map_smul _ _ _
  have hfx : MDifferentiableAt I 𝓘(ℝ) f (R x ((0 : ℝ) • d)) := by
    simpa only [zero_smul, R.apply_zero_eq x] using hf
  have hres := TauCeti.Manifold.hasDerivAt_comp_curve hfx hmf
  have h0x : R x ((0 : ℝ) • d) = x := by rw [zero_smul, R.apply_zero_eq x]
  have hmvf : ∀ (y : M) (hy : y = x) (w : TangentSpace I y) (hw : w = tangentSpaceCast I x y d),
      mvfderiv I f y w = mvfderiv I f x d := by
    intro y hy w hw
    subst hy
    rw [hw]
    rfl
  rwa [hmvf _ h0x d rfl] at hres

end DiffTransport

/-! ### 5. Canonical Instances: Euclidean Space, Exponential Map, and Parallel Transport -/

section EuclideanInstances

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical retraction `R_x(v) = x + v` on a real normed space `E`. -/
def Retraction.euclidean : Retraction 𝓘(ℝ, E) E where
  toFun x v := x + NormedSpace.fromTangentSpace x v
  contMDiff := by
    have hmap : (fun p : TangentBundle 𝓘(ℝ, E) E ↦
        p.proj + NormedSpace.fromTangentSpace p.proj p.snd) =
        (fun z : ModelProd E E ↦ z.1 + z.2) ∘
          (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)) := by
      funext p
      rw [tangentBundleModelSpaceHomeomorph_coe]
      rfl
    rw [hmap]
    have hadd : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 1
        (fun z : ModelProd E E ↦ z.1 + z.2) := by
      rw [← modelWithCornersSelf_prod, contMDiff_iff_contDiff]
      exact contDiff_fst.add contDiff_snd
    exact hadd.comp contMDiff_tangentBundleModelSpaceHomeomorph
  apply_zero x := by simp only [map_zero, add_zero]
  curveVelocity_zero x v := by
    have hc : HasDerivAt (fun t : ℝ ↦ x + NormedSpace.fromTangentSpace x (t • v))
        (NormedSpace.fromTangentSpace x v) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ t • NormedSpace.fromTangentSpace x v)
          (NormedSpace.fromTangentSpace x v) 0 := by
        simpa only [id_eq, one_smul] using
          (hasDerivAt_id (0 : ℝ)).smul_const (NormedSpace.fromTangentSpace x v)
      simpa only [map_smul] using hlin.const_add x
    rw [TauCeti.Manifold.curveVelocity_eq_deriv, hc.deriv]
    rfl

@[simp, grind =]
theorem Retraction.euclidean_apply (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    Retraction.euclidean E x v = x + NormedSpace.fromTangentSpace x v := by
  rfl

/-- Canonical global inverse retraction `R_x⁻¹(y) = y - x` on a real normed space `E`. -/
def InverseRetraction.euclidean : InverseRetraction (Retraction.euclidean E) where
  nbhd _ := Set.univ
  toFun x y := (NormedSpace.fromTangentSpace x).symm (y - x)
  isOpen_nbhd _ := isOpen_univ
  mem_nbhd _ := mem_univ _
  left_inv x := Filter.Eventually.of_forall fun v ↦ by
    simp only [Retraction.euclidean_apply, add_sub_cancel_left,
      ContinuousLinearEquiv.symm_apply_apply]
  right_inv x y _ := by
    simp only [Retraction.euclidean_apply, ContinuousLinearEquiv.apply_symm_apply,
      add_sub_cancel]
  contMDiffOn x := by
    have hsub : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (fun y : E ↦ y - x) Set.univ := by
      rw [contMDiffOn_univ, contMDiff_iff_contDiff]
      exact contDiff_id.sub contDiff_const
    exact hsub.congr fun y _ ↦ rfl

@[simp, grind =]
theorem InverseRetraction.euclidean_nbhd (x : E) :
    (InverseRetraction.euclidean E).nbhd x = Set.univ := by
  rfl

@[simp, grind =]
theorem InverseRetraction.euclidean_apply (x y : E) :
    InverseRetraction.euclidean E x y = (NormedSpace.fromTangentSpace x).symm (y - x) := by
  rfl

/-- Canonical identity vector transport on a real normed space `E`. -/
def VectorTransport.euclidean : VectorTransport (Retraction.euclidean E) where
  toFun x v w := (NormedSpace.fromTangentSpace (Retraction.euclidean E x v)).symm
    (NormedSpace.fromTangentSpace x w)
  map_zero_step x w := rfl
  map_smul_dir x v c w := by simp only [map_smul]

@[simp, grind =]
theorem VectorTransport.euclidean_apply (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    VectorTransport.euclidean E x v w =
      (NormedSpace.fromTangentSpace (Retraction.euclidean E x v)).symm
        (NormedSpace.fromTangentSpace x w) := by
  rfl

/-- The differentiated retraction transport of `Retraction.euclidean E` coincides with
`VectorTransport.euclidean E`. -/
@[simp, grind =]
theorem diffTransport_euclidean_apply (x : E) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (Retraction.euclidean E).diffTransport x v w = VectorTransport.euclidean E x v w := by
  let g : E → E := fun u ↦
    Retraction.euclidean E x ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm u)
  have hg : g = fun u : E ↦ x + u := by
    funext u
    rfl
  have hderiv : HasFDerivAt g (ContinuousLinearMap.id ℝ E)
      (tangentSpaceCastModel 𝓘(ℝ, E) x v) := by
    rw [hg]
    exact (hasFDerivAt_id _).const_add x
  rw [Retraction.diffTransport_model_apply]
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g (tangentSpaceCastModel 𝓘(ℝ, E) x v) =
      (NormedSpace.fromTangentSpace
          (g (tangentSpaceCastModel 𝓘(ℝ, E) x v))).symm.toContinuousLinearMap ∘L
        (ContinuousLinearMap.id ℝ E) ∘L
        (NormedSpace.fromTangentSpace
          (tangentSpaceCastModel 𝓘(ℝ, E) x v)).toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv, hderiv.fderiv]
  have hval := DFunLike.congr_fun hmf
    ((NormedSpace.fromTangentSpace (tangentSpaceCastModel 𝓘(ℝ, E) x v)).symm
      (tangentSpaceCastModel 𝓘(ℝ, E) x w))
  exact hval

/-- Euclidean vector transport is linear. -/
instance isLinearVectorTransport_euclidean :
    IsLinearVectorTransport (VectorTransport.euclidean E) where
  map_add x v w₁ w₂ := by simp only [VectorTransport.euclidean_apply, map_add]

/-- Euclidean vector transport on an inner-product space is isometric. -/
theorem isIsometricVectorTransport_euclidean {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] :
    IsIsometricVectorTransport (VectorTransport.euclidean F) := by
  intro x v w₁ w₂
  rfl

end EuclideanInstances

section RiemannianInstances

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Along a geodesically complete manifold, the radial exponential curve `t ↦ exp_x(t v)` is a
geodesic on `[0, 1]`. -/
theorem isGeodesicCurveOn_radialExp_Icc
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (x : M) (v : TangentSpace I x) :
    IsGeodesicCurveOn I (fun t : ℝ ↦ riemannianExp I M x (t • v)) (Icc 0 1) := by
  have hmax : IsGeodesicCurveOn I (maximalGeodesic I M x v) (Icc 0 1) := by
    have hfrom := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) x v
    have hv : geodesicInterval I M x v = Set.univ := by
      have hexp := expDomain_eq_univ_iff.mpr (hcomp x)
      ext t
      simp only [mem_univ, mem_geodesicInterval_iff_smul_mem_expDomain, hexp]
    rw [hv] at hfrom
    exact hfrom.isGeodesicCurveOn.mono (uniqueDiffOn_Icc zero_lt_one) (subset_univ _)
  exact hmax.congr fun t _ ↦ riemannianExp_smul x v t

private lemma geodesicParallelTransport_const
    (x : M) (hγ : IsGeodesicCurveOn I (fun _ : ℝ ↦ x) (Icc 0 1)) (w : TangentSpace I x) :
    geodesicParallelTransport hγ zero_le_one w = w := by
  rw [geodesicParallelTransport_apply]
  have hconst : EqOn (fun _ : ℝ ↦ w) (geodesicParallelSection hγ zero_le_one w) (Icc 0 1) := by
    intro t ht
    refine eq_geodesicParallelSection_of_alongCurveWithin_eq_zero (W := fun _ ↦ w)
      hγ zero_le_one ?_ ?_ rfl ht
    · intro r hr
      have htriv : (sectionCoord ℝ (F := E) (fun _ : ℝ ↦ x) (fun _ : ℝ ↦ w) x) =
          fun _ : ℝ ↦
            (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x w :=
        funext fun _ ↦ sectionCoord_apply (F := E) (fun _ : ℝ ↦ x) (fun _ : ℝ ↦ w) x _
      rw [htriv]
      exact (differentiableWithinAt_const _).congr (fun _ _ ↦ rfl) rfl
    · intro r hr
      exact CovariantDerivative.alongCurveWithin_const_of_hasDerivWithinAt
        (CovariantDerivative.leviCivitaConnection I M) x (hasDerivWithinAt_const r (Icc 0 1) w)
        (uniqueDiffOn_Icc zero_lt_one r hr)
  exact (hconst ⟨zero_le_one, le_rfl⟩).symm

variable (I M) in
/-- The **Riemannian exponential retraction** on a geodesically complete smooth Riemannian
manifold `M`. -/
def Retraction.riemannianExp
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) :
    Retraction I M where
  toFun := TauCeti.Manifold.riemannianExp I M
  contMDiff := by
    have huniv : {z : TangentBundle I M | z.snd ∈ expDomain I M z.proj} = Set.univ := by
      ext z
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      rw [expDomain_eq_univ_iff.mpr (hcomp z.proj)]
      exact mem_univ _
    have hsm := contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M)
    rw [huniv, contMDiffOn_univ] at hsm
    exact hsm.of_le (by simp)
  apply_zero := TauCeti.Manifold.riemannianExp_zero
  curveVelocity_zero := TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero

@[simp, grind =]
theorem Retraction.riemannianExp_apply
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (x : M) (v : TangentSpace I x) :
    Retraction.riemannianExp I M hcomp x v = TauCeti.Manifold.riemannianExp I M x v := by
  rfl

/-- Local inverse retraction induced by a chosen family of normal domains `U` around each
point `x : M`. -/
def InverseRetraction.ofNormalDomain
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (U : ∀ p : M, Set (TangentSpace I p))
    (hU : ∀ p : M, IsNormalDomain I M p (U p)) :
    InverseRetraction (Retraction.riemannianExp I M hcomp) :=
  InverseRetraction.ofContMDiffOn
    (fun p ↦ TauCeti.Manifold.riemannianExp I M p '' U p)
    (fun p ↦ TauCeti.Manifold.riemannianLog I M p (U p))
    (fun p ↦ (hU p).isOpen_image)
    (fun p ↦ (hU p).self_mem_image)
    (fun p ↦ by
      filter_upwards [(hU p).isOpen.mem_nhds (hU p).zero_mem] with v hv
      exact (hU p).riemannianLog_riemannianExp hv)
    (fun p q hq ↦ TauCeti.Manifold.riemannianExp_riemannianLog hq)
    (fun p ↦ (hU p).contMDiffOn_riemannianLog.of_le (by simp))

variable (I M) in
/-- Canonical local inverse retraction given by the Riemannian logarithm on chosen normal
balls around each point. -/
def InverseRetraction.riemannianLog
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) :
    InverseRetraction (Retraction.riemannianExp I M hcomp) :=
  InverseRetraction.ofNormalDomain hcomp
    (fun p ↦ Metric.ball 0
      (TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) p).choose)
    (fun p ↦ (TauCeti.Manifold.exists_isNormalDomain_ball (I := I) (M := M) p).choose_spec.2)

variable (I M) in
/-- **Parallel transport** along the radial geodesic curve `t ↦ exp_x(t v)` on `[0, 1]`
as a vector transport for `Retraction.riemannianExp`. -/
def VectorTransport.parallelTransport
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) :
    VectorTransport (Retraction.riemannianExp I M hcomp) where
  toFun x v w :=
    tangentSpaceCast I (TauCeti.Manifold.riemannianExp I M x ((1 : ℝ) • v))
      (Retraction.riemannianExp I M hcomp x v)
      (geodesicParallelTransport (isGeodesicCurveOn_radialExp_Icc hcomp x v) zero_le_one
        (tangentSpaceCast I x (TauCeti.Manifold.riemannianExp I M x ((0 : ℝ) • v)) w))
  map_zero_step x w := by
    have hγ_eq : (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp I M x (t • (0 : TangentSpace I x))) =
        fun _ : ℝ ↦ x := by
      funext t
      rw [smul_zero, riemannianExp_zero]
    have h0 : x = Retraction.riemannianExp I M hcomp x 0 := (riemannianExp_zero x).symm
    have htr : ∀ (γ : ℝ → M) (hγ : IsGeodesicCurveOn I γ (Icc 0 1)) (h : γ = fun _ ↦ x)
        (y : M) (hy : x = y),
        tangentSpaceCast I (γ 1) y
          (geodesicParallelTransport hγ zero_le_one (tangentSpaceCast I x (γ 0) w)) = w := by
      rintro γ hγ rfl y rfl
      change geodesicParallelTransport hγ zero_le_one w = w
      exact geodesicParallelTransport_const x hγ w
    exact htr _ (isGeodesicCurveOn_radialExp_Icc hcomp x 0) hγ_eq _ h0
  map_smul_dir x v c w := by
    simp only [map_smul]

/-- Defining equation for `VectorTransport.parallelTransport`. -/
theorem VectorTransport.parallelTransport_def
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p)
    (x : M) (v w : TangentSpace I x) :
    VectorTransport.parallelTransport I M hcomp x v w =
      tangentSpaceCast I (TauCeti.Manifold.riemannianExp I M x ((1 : ℝ) • v))
        (Retraction.riemannianExp I M hcomp x v)
        (geodesicParallelTransport (isGeodesicCurveOn_radialExp_Icc hcomp x v) zero_le_one
          (tangentSpaceCast I x (TauCeti.Manifold.riemannianExp I M x ((0 : ℝ) • v)) w)) := by
  rfl

/-- Parallel transport along radial geodesics is linear. -/
instance isLinearVectorTransport_parallelTransport
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) :
    IsLinearVectorTransport (VectorTransport.parallelTransport I M hcomp) where
  map_add x v w₁ w₂ := by
    simp only [VectorTransport.parallelTransport_def, map_add]

/-- Parallel transport along radial geodesics is an isometric vector transport. -/
theorem isIsometricVectorTransport_parallelTransport
    (hcomp : ∀ p : M, IsGeodesicallyCompleteAt I M p) :
    IsIsometricVectorTransport (VectorTransport.parallelTransport I M hcomp) := by
  intro x v w₁ w₂
  have hcast_inner : ∀ {p q : M} (h : p = q) (u₁ u₂ : TangentSpace I p),
      inner ℝ (tangentSpaceCast I p q u₁) (tangentSpaceCast I p q u₂) = inner ℝ u₁ u₂ := by
    rintro p _ rfl u₁ u₂
    rfl
  rw [VectorTransport.parallelTransport_def, VectorTransport.parallelTransport_def]
  have h1 : TauCeti.Manifold.riemannianExp I M x ((1 : ℝ) • v) =
      Retraction.riemannianExp I M hcomp x v := by
    rw [one_smul, Retraction.riemannianExp_apply]
  have h0 : x = TauCeti.Manifold.riemannianExp I M x ((0 : ℝ) • v) := by
    rw [zero_smul, riemannianExp_zero]
  rw [hcast_inner h1]
  rw [(geodesicParallelTransport (isGeodesicCurveOn_radialExp_Icc hcomp x v)
    zero_le_one).inner_map_map]
  exact hcast_inner h0 w₁ w₂

end RiemannianInstances

/-! ### 6. Sharpness Witnesses -/

section SharpnessWitnesses

/-- A smooth non-linear retraction `R_x(v) = x + v + v ^ 2` on `ℝ` whose differentiated
retraction transport scales by `1 + 2 v` and hence is not isometric. -/
def quadraticScalarRetraction : Retraction 𝓘(ℝ, ℝ) ℝ where
  toFun x v :=
    x + NormedSpace.fromTangentSpace x v + (NormedSpace.fromTangentSpace x v) ^ 2
  contMDiff := by
    have hmap : (fun p : TangentBundle 𝓘(ℝ, ℝ) ℝ ↦
        p.proj + NormedSpace.fromTangentSpace p.proj p.snd +
          (NormedSpace.fromTangentSpace p.proj p.snd) ^ 2) =
        (fun z : ModelProd ℝ ℝ ↦ z.1 + z.2 + z.2 ^ 2) ∘
          (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)) := by
      funext p
      rw [tangentBundleModelSpaceHomeomorph_coe]
      rfl
    rw [hmap]
    have hpoly : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 1
        (fun z : ModelProd ℝ ℝ ↦ z.1 + z.2 + z.2 ^ 2) := by
      rw [← modelWithCornersSelf_prod, contMDiff_iff_contDiff]
      exact (contDiff_fst.add contDiff_snd).add (contDiff_snd.pow 2)
    exact hpoly.comp contMDiff_tangentBundleModelSpaceHomeomorph
  apply_zero x := by simp only [map_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]
  curveVelocity_zero x v := by
    let u : ℝ := NormedSpace.fromTangentSpace x v
    have hfn : (fun t : ℝ ↦ x + NormedSpace.fromTangentSpace x (t • v) +
        (NormedSpace.fromTangentSpace x (t • v)) ^ 2) =
        fun t : ℝ ↦ x + t * u + (t * u) ^ 2 := by
      funext t
      simp only [map_smul, smul_eq_mul, u]
    have hderiv : HasDerivAt (fun t : ℝ ↦ x + t * u + (t * u) ^ 2) u 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * u) u 0 := by
        simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const u
      have h2 : HasDerivAt (fun t : ℝ ↦ (t * u) ^ 2) (2 * (0 * u) ^ (2 - 1) * u) 0 :=
        h1.pow 2
      have hsum := (h1.const_add x).fun_add h2
      simpa only [zero_mul, Nat.add_one_sub_one, pow_one, mul_zero, add_zero] using hsum
    rw [TauCeti.Manifold.curveVelocity_eq_deriv, hfn, hderiv.deriv]
    rfl

@[simp, grind =]
theorem quadraticScalarRetraction_apply (x : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) x) :
    quadraticScalarRetraction x v =
      x + NormedSpace.fromTangentSpace x v + (NormedSpace.fromTangentSpace x v) ^ 2 := by
  rfl

/-- Evaluation of `quadraticScalarRetraction.diffTransport` at `(x, v, w)`: scaling by
`1 + 2 * v`. -/
theorem quadraticScalarRetraction_diffTransport_apply (x : ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ) x) :
    NormedSpace.fromTangentSpace (quadraticScalarRetraction x v)
        (quadraticScalarRetraction.diffTransport x v w) =
      (1 + 2 * NormedSpace.fromTangentSpace x v) * NormedSpace.fromTangentSpace x w := by
  let g : ℝ → ℝ := fun z ↦
    quadraticScalarRetraction x ((tangentSpaceCastModel 𝓘(ℝ, ℝ) x).symm z)
  have hg : g = fun z : ℝ ↦ x + z + z ^ 2 := by
    funext z
    rfl
  let v₀ : ℝ := tangentSpaceCastModel 𝓘(ℝ, ℝ) x v
  have hderiv : HasDerivAt g (1 + 2 * v₀) v₀ := by
    rw [hg]
    have h1 : HasDerivAt (fun z : ℝ ↦ x + z) 1 v₀ := (hasDerivAt_id' v₀).const_add x
    have h2 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * v₀ ^ (2 - 1) * 1) v₀ :=
      (hasDerivAt_id' v₀).pow 2
    simpa only [Nat.add_one_sub_one, pow_one, mul_one] using h1.fun_add h2
  have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g v₀ =
      (NormedSpace.fromTangentSpace (g v₀)).symm.toContinuousLinearMap ∘L
        (fderiv ℝ g v₀) ∘L
        (NormedSpace.fromTangentSpace v₀).toContinuousLinearMap :=
    mfderiv_eq_fderiv
  have hval := DFunLike.congr_fun hmf
    ((NormedSpace.fromTangentSpace v₀).symm (tangentSpaceCastModel 𝓘(ℝ, ℝ) x w))
  rw [Retraction.diffTransport_model_apply]
  change (NormedSpace.fromTangentSpace (quadraticScalarRetraction x v))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g v₀
        ((NormedSpace.fromTangentSpace v₀).symm (tangentSpaceCastModel 𝓘(ℝ, ℝ) x w))) = _
  rw [hval, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp, Function.comp_apply,
    Function.comp_apply]
  have hgv : g v₀ = quadraticScalarRetraction x v := rfl
  rw [hgv]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    hderiv.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [mul_comm]
  rfl

/-- `quadraticScalarRetraction.diffTransport` is NOT an isometric vector transport (`v = 1`
stretches tangent vectors by `3`). -/
theorem not_isIsometricVectorTransport_quadraticScalarRetraction :
    ¬ IsIsometricVectorTransport quadraticScalarRetraction.diffTransport := by
  intro hiso
  have hnorm := hiso.norm_eq (0 : ℝ) (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
    (1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
  have hval := quadraticScalarRetraction_diffTransport_apply (0 : ℝ) 1 1
  have hnorm_lhs : ‖quadraticScalarRetraction.diffTransport (0 : ℝ) 1 1‖ =
      ‖NormedSpace.fromTangentSpace (quadraticScalarRetraction (0 : ℝ) 1)
        (quadraticScalarRetraction.diffTransport (0 : ℝ) 1 1)‖ :=
    norm_tangentSpace_vectorSpace
  have hnorm_rhs : ‖(1 : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))‖ = (1 : ℝ) := by
    rw [norm_tangentSpace_vectorSpace]
    change ‖(1 : ℝ)‖ = 1
    norm_num
  rw [hnorm_lhs, hval, NormedSpace.fromTangentSpace_apply] at hnorm
  rw [hnorm_rhs] at hnorm
  change |(1 + 2 * (1 : ℝ)) * 1| = 1 at hnorm
  norm_num at hnorm

/-- A vector transport satisfying zero-step identity and scalar homogeneity can fail additivity,
showing `IsLinearVectorTransport` is strictly stronger than `VectorTransport`. -/
theorem exists_vectorTransport_not_isLinearVectorTransport :
    ∃ T : VectorTransport (Retraction.euclidean (ℝ × ℝ)),
      ¬ IsLinearVectorTransport T := by
  classical
  let T : VectorTransport (Retraction.euclidean (ℝ × ℝ)) :=
    { toFun := fun x v w ↦
        (NormedSpace.fromTangentSpace (Retraction.euclidean (ℝ × ℝ) x v)).symm
          (if NormedSpace.fromTangentSpace x v = 0 then
            NormedSpace.fromTangentSpace x w
          else if (NormedSpace.fromTangentSpace x w).1 = 0 ∨
              (NormedSpace.fromTangentSpace x w).2 = 0 then
            NormedSpace.fromTangentSpace x w
          else
            (2 : ℝ) • NormedSpace.fromTangentSpace x w)
      map_zero_step := fun x w ↦ by
        simp only [map_zero, ↓reduceIte]
        rfl
      map_smul_dir := fun x v c w ↦ by
        rcases eq_or_ne c 0 with rfl | hc
        · simp only [map_zero, zero_smul, Prod.fst_zero, true_or, ↓reduceIte, ite_self]
        · simp only [map_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_eq_zero,
            hc, false_or]
          split_ifs with h1 h2
          · simp only [map_smul]
          · simp only [map_smul]
          · simp only [map_smul]
            rw [smul_comm (2 : ℝ) c] }
  refine ⟨T, fun hlin ↦ ?_⟩
  let e₀ : ℝ × ℝ := (1, 0)
  let e₁ : ℝ × ℝ := (0, 1)
  have hadd := hlin.map_add (0 : ℝ × ℝ) ((NormedSpace.fromTangentSpace (0 : ℝ × ℝ)).symm e₀)
    ((NormedSpace.fromTangentSpace (0 : ℝ × ℝ)).symm e₀)
    ((NormedSpace.fromTangentSpace (0 : ℝ × ℝ)).symm e₁)
  have hcongr := congrArg (fun z ↦ (NormedSpace.fromTangentSpace _ z).1) hadd
  change (NormedSpace.fromTangentSpace _
      (T 0 ((NormedSpace.fromTangentSpace (0 : ℝ × ℝ)).symm e₀)
        ((NormedSpace.fromTangentSpace (0 : ℝ × ℝ)).symm (e₀ + e₁)))).1 =
    (NormedSpace.fromTangentSpace _
      (T 0 ((NormedSpace.fromTangentSpace (0 : ℝ × ℝ)).symm e₀)
        ((NormedSpace.fromTangentSpace (0 : ℝ × ℝ)).symm e₀))).1 +
    (NormedSpace.fromTangentSpace _
      (T 0 ((NormedSpace.fromTangentSpace (0 : ℝ × ℝ)).symm e₀)
        ((NormedSpace.fromTangentSpace (0 : ℝ × ℝ)).symm e₁))).1 at hcongr
  simp only [T, ContinuousLinearEquiv.apply_symm_apply, e₀, e₁] at hcongr
  norm_num at hcongr

end SharpnessWitnesses

end Optimization

end
