module

public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import PaperLib.Geometry.Riemannian.Pseudosymmetry

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Tensorial Lie Derivatives, Curvature Inheritance, and Collineations

Covariant and Lie-bracket formulas for Lie derivatives of `(0, 2)` bilinear-form fields, the
`(1, 3)` curvature tensor, and the metric-lowered `(0, 4)` Riemann curvature tensor on smooth
manifolds and pseudo-Riemannian manifolds of arbitrary signature, together with trace commutation,
Katzin–Levine–Davis curvature/Ricci collineations, and Duggal's curvature/Ricci inheritance
hierarchy.

## Main declarations

- `CovariantDerivative.lieDeriv02`, `CovariantDerivative.lieDeriv02_apply`,
  `CovariantDerivative.lieDeriv02_eq_mvfderiv`: covariant Lie derivative of a `(0, 2)` tensor field,
  linearity in the generating vector field, and torsion-free Lie-bracket formula.
- `CovariantDerivative.lieDeriv13Curvature`, `CovariantDerivative.lieDeriv13Curvature_apply`,
  `CovariantDerivative.lieDeriv13Curvature_eq_mlieBracket`,
  `CovariantDerivative.trace_lieDeriv13Curvature`: Lie derivative of the `(1, 3)` curvature tensor,
  linearity, torsion-free Lie-bracket formula, and commutation with the Ricci trace.
- `CovariantDerivative.IsCurvatureInheritance13`, `CovariantDerivative.IsCurvatureCollineation13`,
  `CovariantDerivative.IsRicciInheritance`, `CovariantDerivative.IsRicciCollineation`,
  `CovariantDerivative.IsCurvatureInheritance13.isRicciInheritance`,
  `CovariantDerivative.IsCurvatureCollineation13.isRicciCollineation`: Katzin–Levine–Davis
  collineation and Duggal inheritance classes, closure properties, and Duggal's contraction theorem.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.lieDeriv02_metric_eq_lieDerivMetric`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsKillingField.add`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsKillingField.smul_const`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsKillingField.linear_comb`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.lieDerivRiemann04`, and
  `IsLeviCivitaConnection.lieDerivRiemann04_eq_mvfderiv`: metric Lie-derivative agreement, Killing
  closure, `(0, 4)` Riemann Lie derivative, and concrete Lorentzian / proper-inheritance witnesses.

## References

- K. Yano, *The Theory of Lie Derivatives and Its Applications*, North-Holland, Amsterdam, 1957.
- G. H. Katzin, J. Levine, and W. R. Davis, *Curvature collineations: A fundamental symmetry
  property of the space-times of general relativity defined by the vanishing Lie derivative of the
  Riemann curvature tensor*, J. Math. Phys. 10 (1969), 617–648.
- K. L. Duggal, *Curvature inheritance symmetry in Riemannian spaces with applications to fluid
  space times*, J. Math. Phys. 33 (1992), 2989–2997.
* Absos Ali Shaikh, Faizuddin Ahmed, Biswa Ranjan Datta, *Geometrical Properties of a Point-like
  Global Monopole Spacetime*, arXiv:2301.04897 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle LinearMap.BilinForm Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Lie Derivatives of `(0, 2)` and `(1, 3)` Tensors and Curvature Inheritance -/

namespace CovariantDerivative

section LieDeriv02

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma apply_smul_const (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) {V : Π x : M, TangentSpace I x} {x : M} (hV : MDiffAt (T% V) x) :
    cov (c • V) x = c • cov V x := by
  have hfun : c • V = (fun _ : M ↦ c) • V := rfl
  rw [hfun, cov.isCovariantDerivativeOnUniv.leibniz hV mdifferentiableAt_const]; ext u
  simp [mvfderiv_const]

variable [FiniteDimensional ℝ E]

/-- The **covariant Lie derivative of a `(0, 2)` tensor field** `B` along a vector field `V` at
`x`, defined by `(𝓛_V B)_x(u, v) = (∇_{V_x} B)_x(u, v) + B_x(∇_u V, v) + B_x(u, ∇_v V)`. -/
def lieDeriv02 (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (V : Π x : M, TangentSpace I x)
    (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun u v ↦ cov.derivBilinearTensor B x u v (V x))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) -
    LinearMap.endoDeriv02 (cov V x).toLinearMap (B x).toBilinForm

/-- Unfolding identity for `CovariantDerivative.lieDeriv02`. -/
theorem lieDeriv02_def (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (V : Π x : M, TangentSpace I x)
    (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    cov.lieDeriv02 V B x =
      LinearMap.mk₂ ℝ (fun u v ↦ cov.derivBilinearTensor B x u v (V x))
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) -
        LinearMap.endoDeriv02 (cov V x).toLinearMap (B x).toBilinForm := by rfl

/-- Pointwise evaluation of `CovariantDerivative.lieDeriv02`. -/
@[simp, grind =] theorem lieDeriv02_apply
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (V : Π x : M, TangentSpace I x)
    (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (u v : TangentSpace I x) :
    cov.lieDeriv02 V B x u v =
      cov.derivBilinearTensor B x u v (V x) + B x (cov V x u) v + B x u (cov V x v) := by
  simp only [lieDeriv02_def, LinearMap.sub_apply, LinearMap.mk₂_apply, LinearMap.endoDeriv02_apply,
    ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.coe_coe]; ring

/-- Expression of `lieDeriv02` via `derivBilinearTensor` and `LinearMap.endoDeriv02`. -/
theorem lieDeriv02_apply_eq_sub_endoDeriv02
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) (V : Π x : M, TangentSpace I x)
    (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (x : M) (u v : TangentSpace I x) :
    cov.lieDeriv02 V B x u v = cov.derivBilinearTensor B x u v (V x) -
      LinearMap.endoDeriv02 (cov V x).toLinearMap (B x).toBilinForm u v := by rfl

/-- Symmetry of a `(0, 2)` tensor field is preserved by `lieDeriv02`. -/
theorem lieDeriv02_comm (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (V : Π x : M, TangentSpace I x)
    {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hB : ∀ y u v, B y u v = B y v u) (x : M) (u v : TangentSpace I x) :
    cov.lieDeriv02 V B x u v = cov.lieDeriv02 V B x v u := by
  rw [lieDeriv02_apply, lieDeriv02_apply, cov.derivBilinearTensor_apply_comm hB u v,
    hB x (cov V x u) v, hB x u (cov V x v)]; ring

/-- The Lie derivative of the zero vector field annihilates every `(0, 2)` tensor field. -/
@[simp] theorem lieDeriv02_zero (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (x : M) :
    cov.lieDeriv02 (0 : Π y : M, TangentSpace I y) B x = 0 := by ext u v; simp [cov.zero]

/-- Additivity of `lieDeriv02` in the generating vector field at `x`. -/
theorem lieDeriv02_add (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {V₁ V₂ : Π x : M, TangentSpace I x} {x : M}
    (hV₁ : MDiffAt (T% V₁) x) (hV₂ : MDiffAt (T% V₂) x)
    (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    cov.lieDeriv02 (V₁ + V₂) B x = cov.lieDeriv02 V₁ B x + cov.lieDeriv02 V₂ B x := by
  ext u v; simp only [lieDeriv02_apply, LinearMap.add_apply, Pi.add_apply, map_add,
    cov.isCovariantDerivativeOnUniv.add hV₁ hV₂, _root_.add_apply]; ring

/-- Constant scalar-multiple linearity of `lieDeriv02` in the generating vector field at `x`. -/
theorem lieDeriv02_smul_const (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) {V : Π x : M, TangentSpace I x} {x : M} (hV : MDiffAt (T% V) x)
    (B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    cov.lieDeriv02 (c • V) B x = c • cov.lieDeriv02 V B x := by
  ext u v; simp only [lieDeriv02_apply, LinearMap.smul_apply, Pi.smul_apply, map_smul,
    cov.apply_smul_const c hV, smul_apply, smul_eq_mul]; ring

/-- **Intrinsic Lie-bracket formula for `lieDeriv02`**: when `cov` is torsion-free,
`(𝓛_V B)(X, Y) = V(B(X, Y)) - B([V, X], Y) - B(X, [V, Y])`. -/
theorem lieDeriv02_eq_mvfderiv (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ht : cov.torsion = 0) {B : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {V X Y : Π x : M, TangentSpace I x} {x : M}
    (hB : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ B y (σ y) (τ y)) x)
    (hV : MDiffAt (T% V) x) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov.lieDeriv02 V B x (X x) (Y x) =
      mvfderiv I (fun y ↦ B y (X y) (Y y)) x (V x) -
        B x (VectorField.mlieBracket I V X x) (Y x) -
        B x (X x) (VectorField.mlieBracket I V Y x) := by
  have hd := cov.derivBilinearTensor_apply hB hX hY (V x)
  have ht₁ := (torsion_eq_zero_iff cov).1 ht hV hX
  have ht₂ := (torsion_eq_zero_iff cov).1 ht hV hY
  rw [lieDeriv02_apply, hd, ← ht₁, ← ht₂]; simp only [map_sub, _root_.sub_apply]; ring

end LieDeriv02

section LieDeriv13Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section ExplicitCov

variable (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- The **covariant Lie derivative of the `(1, 3)` curvature tensor** of `cov` along `V` at `x`,
defined by `𝓛_V R = ∇_{V_x} R - (∇ V)_x · R_x`. -/
def lieDeriv13Curvature (V : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  cov.derivCurvatureTensor cov x (V x) -
    LinearMap.endoDeriv13 (cov V x).toLinearMap (cov.curvatureTensor x)

/-- Unfolding identity for `CovariantDerivative.lieDeriv13Curvature`. -/
theorem lieDeriv13Curvature_def (V : Π x : M, TangentSpace I x) (x : M) :
    cov.lieDeriv13Curvature V x = cov.derivCurvatureTensor cov x (V x) -
      LinearMap.endoDeriv13 (cov V x).toLinearMap (cov.curvatureTensor x) := by rfl

/-- Pointwise evaluation of `CovariantDerivative.lieDeriv13Curvature`. -/
@[simp, grind =] theorem lieDeriv13Curvature_apply
    (V : Π x : M, TangentSpace I x) (x : M) (u v w : TangentSpace I x) :
    cov.lieDeriv13Curvature V x u v w =
      cov.derivCurvatureTensor cov x (V x) u v w - cov V x (cov.curvatureTensor x u v w) +
        cov.curvatureTensor x (cov V x u) v w + cov.curvatureTensor x u (cov V x v) w +
        cov.curvatureTensor x u v (cov V x w) := by
  simp only [lieDeriv13Curvature_def, LinearMap.sub_apply, LinearMap.endoDeriv13_apply,
    ContinuousLinearMap.coe_coe]; abel

/-- First-pair antisymmetry of `lieDeriv13Curvature`:
`(𝓛_V R)(u, v) w = -(𝓛_V R)(v, u) w`. -/
theorem lieDeriv13Curvature_antisymm (V : Π x : M, TangentSpace I x) (x : M)
    (u v w : TangentSpace I x) :
    cov.lieDeriv13Curvature V x u v w = -cov.lieDeriv13Curvature V x v u w := by
  simp only [lieDeriv13Curvature_apply, cov.derivCurvatureTensor_antisymm cov x (V x) u v,
    cov.curvatureTensor_antisymm x u v, cov.curvatureTensor_antisymm x (cov V x u) v,
    cov.curvatureTensor_antisymm x u (cov V x v), LinearMap.neg_apply, map_neg]; abel

/-- The Lie derivative of the curvature tensor along the zero vector field vanishes. -/
@[simp] theorem lieDeriv13Curvature_zero (x : M) :
    cov.lieDeriv13Curvature (0 : Π y : M, TangentSpace I y) x = 0 := by ext u v w; simp [cov.zero]

/-- Additivity of `lieDeriv13Curvature` in the generating vector field at `x`. -/
theorem lieDeriv13Curvature_add {V₁ V₂ : Π x : M, TangentSpace I x} {x : M}
    (hV₁ : MDiffAt (T% V₁) x) (hV₂ : MDiffAt (T% V₂) x) :
    cov.lieDeriv13Curvature (V₁ + V₂) x =
      cov.lieDeriv13Curvature V₁ x + cov.lieDeriv13Curvature V₂ x := by
  ext u v w; simp only [lieDeriv13Curvature_apply, LinearMap.add_apply, Pi.add_apply, map_add,
    cov.isCovariantDerivativeOnUniv.add hV₁ hV₂, _root_.add_apply]; abel

/-- Constant scalar-multiple linearity of `lieDeriv13Curvature` in `V` at `x`. -/
theorem lieDeriv13Curvature_smul_const (c : ℝ) {V : Π x : M, TangentSpace I x} {x : M}
    (hV : MDiffAt (T% V) x) :
    cov.lieDeriv13Curvature (c • V) x = c • cov.lieDeriv13Curvature V x := by
  ext u v w; simp only [lieDeriv13Curvature_apply, LinearMap.smul_apply, Pi.smul_apply, map_smul,
    cov.apply_smul_const c hV, smul_apply, smul_sub, smul_add]

/-- **Intrinsic Lie-bracket formula for `lieDeriv13Curvature`**: for a smooth torsion-free
connection `cov` and smooth vector fields `V, X, Y, Z`,
`(𝓛_V R)(X, Y) Z = [V, R(X, Y) Z] - R([V, X], Y) Z - R(X, [V, Y]) Z - R(X, Y) [V, Z]`. -/
theorem lieDeriv13Curvature_eq_mlieBracket (ht : cov.torsion = 0)
    {V X Y Z : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X))
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    cov.lieDeriv13Curvature V x (X x) (Y x) (Z x) =
      VectorField.mlieBracket I V (cov.curvatureOperator X Y Z) x -
        cov.curvatureTensor x (VectorField.mlieBracket I V X x) (Y x) (Z x) -
        cov.curvatureTensor x (X x) (VectorField.mlieBracket I V Y x) (Z x) -
        cov.curvatureTensor x (X x) (Y x) (VectorField.mlieBracket I V Z x) := by
  have hR := cov.contMDiff_curvatureOperator hX hY hZ
  have hd := cov.derivCurvatureTensor_apply cov x (V x) hX hY hZ
  have htR := (torsion_eq_zero_iff cov).1 ht ((hV x).mdifferentiableAt (by simp))
    ((hR x).mdifferentiableAt (by simp))
  have htX := (torsion_eq_zero_iff cov).1 ht ((hV x).mdifferentiableAt (by simp))
    ((hX x).mdifferentiableAt (by simp))
  have htY := (torsion_eq_zero_iff cov).1 ht ((hV x).mdifferentiableAt (by simp))
    ((hY x).mdifferentiableAt (by simp))
  have htZ := (torsion_eq_zero_iff cov).1 ht ((hV x).mdifferentiableAt (by simp))
    ((hZ x).mdifferentiableAt (by simp))
  rw [lieDeriv13Curvature_apply, hd, cov.curvatureTensor_apply x hX hY hZ, ← htR, ← htX, ← htY,
    ← htZ]
  simp only [map_sub, LinearMap.sub_apply]; abel

/-- **Commutation of Lie differentiation with the Ricci trace** (Yano, 1957):
`tr(w ↦ (𝓛_V R)_x(w, u) v) = (𝓛_V Ric)_x(u, v)`. -/
theorem trace_lieDeriv13Curvature (V : Π x : M, TangentSpace I x) (x : M)
    (u v : TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) (((cov.lieDeriv13Curvature V x).flip u).flip v) =
      cov.lieDeriv02 V (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x u v := by
  let E13 := LinearMap.endoDeriv13 (cov V x).toLinearMap (cov.curvatureTensor x)
  have hflip : ((cov.lieDeriv13Curvature V x).flip u).flip v =
      ((cov.derivCurvatureTensor cov x (V x)).flip u).flip v - (E13.flip u).flip v := by ext w; rfl
  have hB : ((cov.ricciTensor x).toContinuousBilinearMap).toBilinForm = cov.ricciTensor x := by
    ext a b; rfl
  rw [hflip, map_sub, ← cov.derivRicciTensor_eq_trace x u v (V x), cov.derivRicciTensor_def,
    LinearMap.trace_endoDeriv13 (cov V x).toLinearMap (cov.curvatureTensor x)
      (cov.ricciTensor x) (cov.ricciTensor_apply x) u v, cov.lieDeriv02_apply_eq_sub_endoDeriv02,
    hB]

/-! ### 2. Katzin–Levine–Davis Collineations and Duggal Curvature Inheritance -/

/-- A vector field `V` generates a **`(1, 3)` curvature inheritance** of `cov` with inheritance
factor `f : M → ℝ` (Duggal, 1992) if `𝓛_V R = f • R` everywhere on `M`. -/
def IsCurvatureInheritance13 (V : Π x : M, TangentSpace I x) (f : M → ℝ) : Prop :=
  ∀ x : M, cov.lieDeriv13Curvature V x = f x • cov.curvatureTensor x

/-- Unfolding identity for `CovariantDerivative.IsCurvatureInheritance13`. -/
theorem isCurvatureInheritance13_def (V : Π x : M, TangentSpace I x) (f : M → ℝ) :
    cov.IsCurvatureInheritance13 V f ↔
      ∀ x : M, cov.lieDeriv13Curvature V x = f x • cov.curvatureTensor x := by rfl

/-- Simp characterization of `CovariantDerivative.IsCurvatureInheritance13`. -/
@[simp, grind =] theorem isCurvatureInheritance13_iff (V : Π x : M, TangentSpace I x) (f : M → ℝ) :
    cov.IsCurvatureInheritance13 V f ↔
      ∀ x : M, cov.lieDeriv13Curvature V x = f x • cov.curvatureTensor x := by rfl

/-- A vector field `V` is a **`(1, 3)` curvature collineation** of `cov` (Katzin–Levine–Davis,
1969) if `𝓛_V R = 0` everywhere on `M`. -/
def IsCurvatureCollineation13 (V : Π x : M, TangentSpace I x) : Prop :=
  ∀ x : M, cov.lieDeriv13Curvature V x = 0

/-- Unfolding identity for `CovariantDerivative.IsCurvatureCollineation13`. -/
theorem isCurvatureCollineation13_def (V : Π x : M, TangentSpace I x) :
    cov.IsCurvatureCollineation13 V ↔ ∀ x : M, cov.lieDeriv13Curvature V x = 0 := by rfl

/-- Simp characterization of `CovariantDerivative.IsCurvatureCollineation13`. -/
@[simp, grind =] theorem isCurvatureCollineation13_iff (V : Π x : M, TangentSpace I x) :
    cov.IsCurvatureCollineation13 V ↔ ∀ x : M, cov.lieDeriv13Curvature V x = 0 := by rfl

/-- A vector field `V` generates a **Ricci inheritance** of `cov` with inheritance factor
`f : M → ℝ` (Duggal, 1992) if `𝓛_V Ric = f • Ric` everywhere on `M`. -/
def IsRicciInheritance (V : Π x : M, TangentSpace I x) (f : M → ℝ) : Prop :=
  ∀ x : M, cov.lieDeriv02 V (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x =
    f x • cov.ricciTensor x

/-- Unfolding identity for `CovariantDerivative.IsRicciInheritance`. -/
theorem isRicciInheritance_def (V : Π x : M, TangentSpace I x) (f : M → ℝ) :
    cov.IsRicciInheritance V f ↔
      ∀ x : M, cov.lieDeriv02 V (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x =
        f x • cov.ricciTensor x := by rfl

/-- Simp characterization of `CovariantDerivative.IsRicciInheritance`. -/
@[simp, grind =] theorem isRicciInheritance_iff (V : Π x : M, TangentSpace I x) (f : M → ℝ) :
    cov.IsRicciInheritance V f ↔
      ∀ x : M, cov.lieDeriv02 V (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x =
        f x • cov.ricciTensor x := by rfl

/-- A vector field `V` is a **Ricci collineation** of `cov` (Katzin–Levine–Davis, 1969) if
`𝓛_V Ric = 0` everywhere on `M`. -/
def IsRicciCollineation (V : Π x : M, TangentSpace I x) : Prop :=
  ∀ x : M, cov.lieDeriv02 V (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x = 0

/-- Unfolding identity for `CovariantDerivative.IsRicciCollineation`. -/
theorem isRicciCollineation_def (V : Π x : M, TangentSpace I x) :
    cov.IsRicciCollineation V ↔
      ∀ x : M, cov.lieDeriv02 V (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x = 0 := by
  rfl

/-- Simp characterization of `CovariantDerivative.IsRicciCollineation`. -/
@[simp, grind =] theorem isRicciCollineation_iff (V : Π x : M, TangentSpace I x) :
    cov.IsRicciCollineation V ↔
      ∀ x : M, cov.lieDeriv02 V (fun y ↦ (cov.ricciTensor y).toContinuousBilinearMap) x = 0 := by
  rfl

/-- Curvature collineations are precisely curvature inheritances with zero inheritance factor. -/
theorem isCurvatureCollineation13_iff_isCurvatureInheritance13_zero
    (V : Π x : M, TangentSpace I x) :
    cov.IsCurvatureCollineation13 V ↔ cov.IsCurvatureInheritance13 V 0 := by
  simp [isCurvatureCollineation13_iff, isCurvatureInheritance13_iff]

/-- Ricci collineations are precisely Ricci inheritances with zero inheritance factor. -/
theorem isRicciCollineation_iff_isRicciInheritance_zero (V : Π x : M, TangentSpace I x) :
    cov.IsRicciCollineation V ↔ cov.IsRicciInheritance V 0 := by
  simp [isRicciCollineation_iff, isRicciInheritance_iff]

end ExplicitCov

section InheritanceBridges

variable {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- **Duggal's Contraction Theorem** (Duggal, 1992): every `(1, 3)` curvature inheritance of
`cov` with factor `f` is a Ricci inheritance of `cov` with the same factor `f`. -/
theorem IsCurvatureInheritance13.isRicciInheritance {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (h : cov.IsCurvatureInheritance13 V f) : cov.IsRicciInheritance V f := by
  rw [cov.isRicciInheritance_iff]; intro x; ext u v
  have hflip : ((f x • cov.curvatureTensor x).flip u).flip v =
      f x • ((cov.curvatureTensor x).flip u).flip v := by ext w; rfl
  rw [← cov.trace_lieDeriv13Curvature V x u v, (cov.isCurvatureInheritance13_iff V f).mp h x,
    hflip, map_smul, ← cov.ricciTensor_apply]; rfl

/-- **Katzin–Levine–Davis Contraction Theorem (1969)**: every `(1, 3)` curvature collineation of
`cov` is a Ricci collineation of `cov`. -/
theorem IsCurvatureCollineation13.isRicciCollineation {V : Π x : M, TangentSpace I x}
    (h : cov.IsCurvatureCollineation13 V) : cov.IsRicciCollineation V := by
  rw [cov.isRicciCollineation_iff_isRicciInheritance_zero]
  exact ((cov.isCurvatureCollineation13_iff_isCurvatureInheritance13_zero V).1 h).isRicciInheritance

/-- Differentiable curvature inheritance vector fields are closed under addition, adding their
inheritance factors. -/
theorem IsCurvatureInheritance13.add {V₁ V₂ : Π x : M, TangentSpace I x} {f₁ f₂ : M → ℝ}
    (h₁ : cov.IsCurvatureInheritance13 V₁ f₁) (h₂ : cov.IsCurvatureInheritance13 V₂ f₂)
    (hd₁ : MDiff (T% V₁)) (hd₂ : MDiff (T% V₂)) :
    cov.IsCurvatureInheritance13 (V₁ + V₂) (f₁ + f₂) := by
  rw [cov.isCurvatureInheritance13_iff]; intro x
  rw [cov.lieDeriv13Curvature_add (hd₁ x) (hd₂ x), (cov.isCurvatureInheritance13_iff V₁ f₁).mp h₁ x,
    (cov.isCurvatureInheritance13_iff V₂ f₂).mp h₂ x, Pi.add_apply, add_smul]

/-- Differentiable curvature inheritance vector fields scale their inheritance factor under
constant scalar multiplication. -/
theorem IsCurvatureInheritance13.smul_const {V : Π x : M, TangentSpace I x} {f : M → ℝ}
    (h : cov.IsCurvatureInheritance13 V f) (hd : MDiff (T% V)) (c : ℝ) :
    cov.IsCurvatureInheritance13 (c • V) (c • f) := by
  rw [cov.isCurvatureInheritance13_iff]; intro x
  rw [cov.lieDeriv13Curvature_smul_const c (hd x), (cov.isCurvatureInheritance13_iff V f).mp h x,
    Pi.smul_apply, smul_smul, smul_eq_mul]

end InheritanceBridges

end LieDeriv13Curvature

section ModelSpaceInheritanceWitness

open TauCeti.Manifold

private def symPertForm3 :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj 0).smulRight
      ((EuclideanSpace.proj 1).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 0)) +
    (EuclideanSpace.proj 1).smulRight
      ((EuclideanSpace.proj 0).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ 0))

private lemma symPertForm3_apply (z u : EuclideanSpace ℝ (Fin 3)) :
    symPertForm3 z u = (z 0 * u 1 + z 1 * u 0) • EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
  simp only [symPertForm3, _root_.add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    EuclideanSpace.proj, add_smul, smul_smul]; rfl

private def symPertField3 (x : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
  let ofT : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (trivializationAt (EuclideanSpace ℝ (Fin 3))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x).continuousLinearMapAt ℝ x
  let toT : EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x :=
    (trivializationAt (EuclideanSpace ℝ (Fin 3))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x).symmL ℝ x
  ((EuclideanSpace.proj 0).comp ofT).smulRight
      (((EuclideanSpace.proj 1).comp ofT).smulRight
        (toT (EuclideanSpace.basisFun (Fin 3) ℝ 0))) +
    ((EuclideanSpace.proj 1).comp ofT).smulRight
      (((EuclideanSpace.proj 0).comp ofT).smulRight
        (toT (EuclideanSpace.basisFun (Fin 3) ℝ 0)))

private lemma symPertField3_comm (x : EuclideanSpace ℝ (Fin 3))
    (z u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    symPertField3 x z u = symPertField3 x u z := by
  simp only [symPertField3, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_smul]
  rw [mul_comm (((EuclideanSpace.proj 0).comp _) z),
    mul_comm (((EuclideanSpace.proj 1).comp _) z), add_comm]

private def constField3 (c : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
  c

private lemma constField3_add (a b x : EuclideanSpace ℝ (Fin 3)) :
    constField3 a x + constField3 b x = constField3 (a + b) x := rfl

private lemma constField3_sub (a b x : EuclideanSpace ℝ (Fin 3)) :
    constField3 a x - constField3 b x = constField3 (a - b) x := rfl

private lemma symPertField3_constField3 (x z u : EuclideanSpace ℝ (Fin 3)) :
    symPertField3 x (constField3 z x) (constField3 u x) = constField3 (symPertForm3 z u) x := by
  simp only [symPertField3, symPertForm3, constField3,
    TangentBundle.continuousLinearMapAt_model_space, TangentBundle.symmL_model_space]
  rfl

private lemma contMDiff_symPertField3 :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
          EuclideanSpace ℝ (Fin 3))) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
          EuclideanSpace ℝ (Fin 3))
        (E := fun y ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y →L[ℝ]
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) x (symPertField3 x)) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (F₁ := EuclideanSpace ℝ (Fin 3)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (F₂ := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (W := fun x ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)
    (c := fun _ ↦ symPertForm3) fun a x _ hx₂ ↦ ?_
  ext z u
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space]
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
  dsimp only; rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space,
    TangentBundle.continuousLinearMapAt_model_space, symPertField3, symPertForm3]
  rfl

private def symPertCov3 :
    CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
  (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))).addOneForm symPertField3

private instance contMDiffCovariantDerivative_symPertCov3 :
    ContMDiffCovariantDerivative symPertCov3 ∞ :=
  ⟨{ contMDiff := fun {σ} hσ ↦
      ((ContMDiffCovariantDerivative.contMDiff
        (cov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3))) (k := ∞)).contMDiff hσ).add_section
        (contMDiff_symPertField3.contMDiffOn.clm_bundle_apply (hσ.of_le (by simp))) }⟩

private lemma torsion_symPertCov3 : symPertCov3.torsion = 0 := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  refine symPertCov3.torsion_eq_zero_iff.2 fun {X Y x} hX hY ↦ ?_
  have ht0 := (cov0.torsion_eq_zero_iff.1 (torsion_leviCivitaConnection_eq_zero _)) hX hY
  have hadd (σ : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y)
      (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
      symPertCov3 σ x v = cov0 σ x v + symPertField3 x (σ x) v := rfl
  rw [hadd Y (X x), hadd X (Y x), symPertField3_comm x (Y x) (X x), add_sub_add_right_eq_sub, ht0]

private def eulerField3 (y : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
  y

private lemma curvatureTensor_symPertCov3 (x u v w : EuclideanSpace ℝ (Fin 3)) :
    symPertCov3.curvatureTensor x (constField3 u x) (constField3 v x) (constField3 w x) =
      constField3 ((w 1 * (v 0 * u 1 - u 0 * v 1)) • EuclideanSpace.basisFun (Fin 3) ℝ 0) x := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  have hcst (z) : CMDiff ∞ (T% (constField3 z)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hpar (z y) : cov0 (constField3 z) y = 0 := leviCivitaConnection_const_model_space z y
  have hbr : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (constField3 u) (constField3 v) x = 0 := by
    have ht0 := (cov0.torsion_eq_zero_iff.1 (torsion_leviCivitaConnection_eq_zero _))
      ((hcst u x).mdifferentiableAt (by simp)) ((hcst v x).mdifferentiableAt (by simp))
    simpa [hpar] using ht0.symm
  rw [symPertCov3.curvatureTensor_apply x (hcst u) (hcst v) (hcst w)]
  dsimp only [symPertCov3]
  rw [CovariantDerivative.curvatureOperator_addOneForm cov0 symPertField3
      ((cov0.contMDiff_apply (hcst u) (hcst w) x).mdifferentiableAt (by simp))
      ((cov0.contMDiff_apply (hcst v) (hcst w) x).mdifferentiableAt (by simp))
      (((contMDiff_symPertField3.clm_bundle_apply (hcst w)).clm_bundle_apply (hcst u)
        x).mdifferentiableAt (by simp))
      (((contMDiff_symPertField3.clm_bundle_apply (hcst w)).clm_bundle_apply (hcst v)
        x).mdifferentiableAt (by simp)),
    ← cov0.curvatureTensor_apply x (hcst u) (hcst v) (hcst w),
    curvatureTensor_leviCivitaConnection_model_space x]
  have hcU : cov0 (fun y ↦ symPertField3 y (constField3 w y) (constField3 u y)) x = 0 := by
    simp_rw [symPertField3_constField3]
    exact leviCivitaConnection_const_model_space (symPertForm3 w u) x
  have hcV : cov0 (fun y ↦ symPertField3 y (constField3 w y) (constField3 v y)) x = 0 := by
    simp_rw [symPertField3_constField3]
    exact leviCivitaConnection_const_model_space (symPertForm3 w v) x
  rw [hcU, hcV]
  have hzero_c (z : EuclideanSpace ℝ (Fin 3)) :
      (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) (constField3 z x) = constField3 0 x := rfl
  simp only [hpar, hbr, hzero_c, symPertField3_constField3, LinearMap.zero_apply, map_zero,
    sub_self, zero_add]
  rw [constField3_sub, constField3_sub, constField3_add]
  congr 1
  simp only [_root_.zero_apply, sub_self, zero_add, symPertForm3_apply]
  ext i; fin_cases i
  · simp only [Fin.isValue, EuclideanSpace.basisFun_apply, PiLp.smul_apply, PiLp.single_eq_same,
      smul_eq_mul, mul_one, ne_eq, one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne,
      mul_zero, zero_mul, add_zero, Fin.zero_eta, PiLp.sub_apply]; ring
  · simp
  · simp

private lemma mlieBracket_euler3 (c x : EuclideanSpace ℝ (Fin 3)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) eulerField3 (constField3 c) x =
      constField3 (-c) x := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  have hVe : MDiffAt (T% eulerField3) x :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 differentiableAt_id
  have hC : MDiffAt (T% (constField3 c)) x :=
    (((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const) x).mdifferentiableAt
      (by simp)
  have ht0 := (cov0.torsion_eq_zero_iff.1 (torsion_leviCivitaConnection_eq_zero _)) hVe hC
  have hc0 : cov0 (constField3 c) x (eulerField3 x) = 0 :=
    congrArg (fun L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ] _ ↦ L (eulerField3 x))
      (leviCivitaConnection_const_model_space c x)
  have hid : cov0 eulerField3 x (constField3 c x) = constField3 c x :=
    (leviCivitaConnection_eq_fderiv_model_space (x := x) (V := eulerField3)
      differentiableAt_id c).trans
      (by simp : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y) x c = c)
  rw [← ht0, hc0, hid, zero_sub]; rfl

private lemma isCurvatureInheritance13_symPertCov3 :
    symPertCov3.IsCurvatureInheritance13 eulerField3 (fun _ ↦ 2) := by
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [symPertCov3.isCurvatureInheritance13_iff]; intro x; ext u v w
  let u' : EuclideanSpace ℝ (Fin 3) := u
  let v' : EuclideanSpace ℝ (Fin 3) := v
  let w' : EuclideanSpace ℝ (Fin 3) := w
  have hVe : CMDiff ∞ (T% eulerField3) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_id
  have hcst (z) : CMDiff ∞ (T% (constField3 z)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hRop : symPertCov3.curvatureOperator (constField3 u') (constField3 v') (constField3 w') =
      constField3 ((w' 1 * (v' 0 * u' 1 - u' 0 * v' 1)) • e 0) :=
    funext fun y ↦ (symPertCov3.curvatureTensor_apply y (hcst u') (hcst v') (hcst w')).symm.trans
      (curvatureTensor_symPertCov3 y u' v' w')
  change symPertCov3.lieDeriv13Curvature eulerField3 x
      (constField3 u' x) (constField3 v' x) (constField3 w' x) =
    (2 : ℝ) • symPertCov3.curvatureTensor x u v w
  rw [symPertCov3.lieDeriv13Curvature_eq_mlieBracket torsion_symPertCov3 hVe
      (hcst u') (hcst v') (hcst w') x, hRop,
    mlieBracket_euler3 _ x, mlieBracket_euler3 u' x,
    mlieBracket_euler3 v' x, mlieBracket_euler3 w' x]
  have hneg_r : constField3 (-((w' 1 * (v' 0 * u' 1 - u' 0 * v' 1)) • e 0)) x =
      -symPertCov3.curvatureTensor x u v w := by
    have h1 : symPertCov3.curvatureTensor x u v w =
        symPertCov3.curvatureTensor x (constField3 u' x) (constField3 v' x)
          (constField3 w' x) := rfl
    rw [h1, curvatureTensor_symPertCov3 x u' v' w']; rfl
  have hneg_u : constField3 (-u') x = -u := rfl
  have hneg_v : constField3 (-v') x = -v := rfl
  have hneg_w : constField3 (-w') x = -w := rfl
  rw [hneg_r, hneg_u, hneg_v, hneg_w]
  dsimp only [constField3, u', v', w']
  simp only [map_neg, LinearMap.neg_apply]; module

private lemma ricciTensor_symPertCov3_e1 :
    symPertCov3.ricciTensor (0 : EuclideanSpace ℝ (Fin 3))
      (constField3 (EuclideanSpace.basisFun (Fin 3) ℝ 1) 0)
      (constField3 (EuclideanSpace.basisFun (Fin 3) ℝ 1) 0) = -1 := by
  let x0 : EuclideanSpace ℝ (Fin 3) := 0
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ
  let b : Module.Basis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [symPertCov3.ricciTensor_apply, LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, LinearMap.toMatrix_apply,
    LinearMap.flip_apply]
  have hb (i : Fin 3) : b i = constField3 (e i) x0 := rfl
  change b.repr (symPertCov3.curvatureTensor x0 (b 0) (constField3 (e 1) x0)
        (constField3 (e 1) x0)) 0 +
      b.repr (symPertCov3.curvatureTensor x0 (b 1) (constField3 (e 1) x0)
        (constField3 (e 1) x0)) 1 +
      b.repr (symPertCov3.curvatureTensor x0 (b 2) (constField3 (e 1) x0)
        (constField3 (e 1) x0)) 2 = -1
  rw [hb 0, hb 1, hb 2, curvatureTensor_symPertCov3 x0 (e 0) (e 1) (e 1),
    curvatureTensor_symPertCov3 x0 (e 1) (e 1) (e 1),
    curvatureTensor_symPertCov3 x0 (e 2) (e 1) (e 1)]
  have he0 : constField3 ((e 1 1 * (e 1 0 * e 0 1 - e 0 0 * e 1 1)) • e 0) x0 = -b 0 := by
    rw [hb 0]
    change ((e 1 1 * (e 1 0 * e 0 1 - e 0 0 * e 1 1)) • e 0 : EuclideanSpace ℝ (Fin 3)) = -e 0
    simp [e]
  have he1 : constField3 ((e 1 1 * (e 1 0 * e 1 1 - e 1 0 * e 1 1)) • e 0) x0 = 0 := by
    change ((e 1 1 * (e 1 0 * e 1 1 - e 1 0 * e 1 1)) • e 0 : EuclideanSpace ℝ (Fin 3)) = 0
    simp [e]
  have he2 : constField3 ((e 1 1 * (e 1 0 * e 2 1 - e 2 0 * e 1 1)) • e 0) x0 = 0 := by
    change ((e 1 1 * (e 1 0 * e 2 1 - e 2 0 * e 1 1)) • e 0 : EuclideanSpace ℝ (Fin 3)) = 0
    simp [e]
  rw [he0, he1, he2]
  simp

/-- **Non-vacuity witness for proper curvature and Ricci inheritance**: on
`EuclideanSpace ℝ (Fin 3)` there exists a smooth torsion-free connection `cov` with non-vanishing
curvature and Ricci tensors such that the radial Euler vector field `y ↦ y` generates a proper
`(1, 3)` curvature inheritance and Ricci inheritance with factor `2`, and is neither a curvature
collineation nor a Ricci collineation. -/
theorem exists_proper_isCurvatureInheritance13_model_space3 :
    let x0 : EuclideanSpace ℝ (Fin 3) := 0
    let Veuler : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
      fun y ↦ y
    ∃ (cov : CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)),
      ∃ (_ : ContMDiffCovariantDerivative cov ∞),
        cov.torsion = 0 ∧ cov.curvatureTensor x0 ≠ 0 ∧ cov.ricciTensor x0 ≠ 0 ∧
        cov.IsCurvatureInheritance13 Veuler (fun _ ↦ 2) ∧
        cov.IsRicciInheritance Veuler (fun _ ↦ 2) ∧
        ¬ cov.IsCurvatureCollineation13 Veuler ∧ ¬ cov.IsRicciCollineation Veuler := by
  intro x0 Veuler
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ
  have hCI : symPertCov3.IsCurvatureInheritance13 Veuler (fun _ ↦ 2) :=
    isCurvatureInheritance13_symPertCov3
  have hRI : symPertCov3.IsRicciInheritance Veuler (fun _ ↦ 2) := hCI.isRicciInheritance
  let v0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0 := constField3 (e 0) x0
  let v1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0 := constField3 (e 1) x0
  have hR_val : symPertCov3.curvatureTensor x0 v1 v0 v1 = v0 := by
    dsimp only [v0, v1, x0]
    rw [curvatureTensor_symPertCov3 0 (e 1) (e 0) (e 1)]
    change ((e 1 1 * (e 0 0 * e 1 1 - e 1 0 * e 0 1)) • e 0 : EuclideanSpace ℝ (Fin 3)) = e 0
    simp [e]
  have hR_ne : symPertCov3.curvatureTensor x0 ≠ 0 := fun h0 ↦ by
    have h1 : symPertCov3.curvatureTensor x0 v1 v0 v1 = 0 := by rw [h0]; rfl
    rw [hR_val] at h1
    have h2 : (e 0) 0 = 0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h1
    simp [e] at h2
  have hRic_ne : symPertCov3.ricciTensor x0 ≠ 0 := fun h0 ↦ by
    have h1 : symPertCov3.ricciTensor x0 v1 v1 = 0 := by rw [h0]; rfl
    dsimp only [v1, x0] at h1
    rw [ricciTensor_symPertCov3_e1] at h1; norm_num at h1
  have hnCC : ¬ symPertCov3.IsCurvatureCollineation13 Veuler := fun hCC ↦ by
    have h0 := (symPertCov3.isCurvatureCollineation13_iff Veuler).mp hCC x0
    rw [(symPertCov3.isCurvatureInheritance13_iff Veuler _).mp hCI x0, smul_eq_zero] at h0
    exact h0.elim (by norm_num) hR_ne
  have hnRC : ¬ symPertCov3.IsRicciCollineation Veuler := fun hRC ↦ by
    have h0 := (symPertCov3.isRicciCollineation_iff Veuler).mp hRC x0
    rw [(symPertCov3.isRicciInheritance_iff Veuler _).mp hRI x0, smul_eq_zero] at h0
    exact h0.elim (by norm_num) hRic_ne
  exact ⟨symPertCov3, inferInstance, torsion_symPertCov3, hR_ne, hRic_ne, hCI, hRI, hnCC, hnRC⟩

end ModelSpaceInheritanceWitness

end CovariantDerivative

/-! ### 3. Metric Lie-Derivative Agreement, Killing Closure, and `(0, 4)` Riemann Lie Derivative -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section KillingAndMetricLieDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- For any `g`-compatible connection `cov`, the `(0, 2)` Lie derivative `cov.lieDeriv02 V g`
agrees with `g.lieDerivMetric cov V`. -/
theorem lieDeriv02_metric_eq_lieDerivMetric [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsMetricCompatible cov) (V : Π x : M, TangentSpace I x) (x : M) :
    cov.lieDeriv02 V g x = g.lieDerivMetric cov V x := by
  have hpar := isMetricCompatible_iff_derivBilinearTensor_eq_zero.mp hcov x
  ext u v; simp [CovariantDerivative.lieDeriv02_apply, lieDerivMetric_apply, hpar]

/-- Additivity of `lieDerivMetric` in the vector field at `x`. -/
theorem lieDerivMetric_add (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {V₁ V₂ : Π x : M, TangentSpace I x} {x : M}
    (hV₁ : MDiffAt (T% V₁) x) (hV₂ : MDiffAt (T% V₂) x) :
    g.lieDerivMetric cov (V₁ + V₂) x =
      g.lieDerivMetric cov V₁ x + g.lieDerivMetric cov V₂ x := by
  ext u v; simp only [lieDerivMetric_apply, LinearMap.add_apply,
    cov.isCovariantDerivativeOnUniv.add hV₁ hV₂, _root_.add_apply, map_add]; ring

/-- Constant scalar-multiple linearity of `lieDerivMetric` in the vector field at `x`. -/
theorem lieDerivMetric_smul_const (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) {V : Π x : M, TangentSpace I x} {x : M} (hV : MDiffAt (T% V) x) :
    g.lieDerivMetric cov (c • V) x = c • g.lieDerivMetric cov V x := by
  ext u v; simp only [lieDerivMetric_apply, LinearMap.smul_apply, cov.apply_smul_const c hV,
    smul_apply, map_smul, smul_eq_mul]; ring

/-- Differentiable Killing vector fields of `(g, cov)` are closed under addition. -/
theorem IsKillingField.add {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {V₁ V₂ : Π x : M, TangentSpace I x}
    (h₁ : g.IsKillingField cov V₁) (h₂ : g.IsKillingField cov V₂)
    (hd₁ : MDiff (T% V₁)) (hd₂ : MDiff (T% V₂)) :
    g.IsKillingField cov (V₁ + V₂) := by
  rw [g.isKillingField_iff]; intro x
  rw [g.lieDerivMetric_add cov (hd₁ x) (hd₂ x), (g.isKillingField_iff cov V₁).mp h₁ x,
    (g.isKillingField_iff cov V₂).mp h₂ x, add_zero]

/-- Differentiable Killing vector fields of `(g, cov)` are closed under constant scalar
multiplication. -/
theorem IsKillingField.smul_const {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {V : Π x : M, TangentSpace I x}
    (hV : g.IsKillingField cov V) (hd : MDiff (T% V)) (c : ℝ) :
    g.IsKillingField cov (c • V) := by
  rw [g.isKillingField_iff]; intro x
  rw [g.lieDerivMetric_smul_const cov c (hd x), (g.isKillingField_iff cov V).mp hV x, smul_zero]

/-- Differentiable Killing vector fields of `(g, cov)` are closed under real linear combinations. -/
theorem IsKillingField.linear_comb {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {V₁ V₂ : Π x : M, TangentSpace I x}
    (h₁ : g.IsKillingField cov V₁) (h₂ : g.IsKillingField cov V₂)
    (hd₁ : MDiff (T% V₁)) (hd₂ : MDiff (T% V₂)) (c₁ c₂ : ℝ) :
    g.IsKillingField cov (c₁ • V₁ + c₂ • V₂) :=
  (h₁.smul_const hd₁ c₁).add (h₂.smul_const hd₂ c₂)
    (fun x ↦ (mdifferentiableAt_const (I := I) (c := c₁)).smul_section (hd₁ x))
    (fun x ↦ (mdifferentiableAt_const (I := I) (c := c₂)).smul_section (hd₂ x))

end KillingAndMetricLieDeriv

section LieDerivRiemann04

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section ExplicitMetricCov

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/-- The **Lie derivative of the lowered `(0, 4)` Riemann curvature tensor** `Rm(u, v, w, z) =
g(R(u, v) w, z)` along `V`, defined via the Leibniz coupling
`(𝓛_V Rm)(u, v, w, z) = g((𝓛_V R)(u, v) w, z) + (𝓛_V g)(R(u, v) w, z)`. -/
def lieDerivRiemann04 (V : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (g x).toBilinForm.compLeft (cov.lieDeriv13Curvature V x u v) +
      (g.lieDerivMetric cov V x).compLeft (cov.curvatureTensor x u v))
    (fun _ _ _ ↦ by ext; simp; ring) (fun _ _ _ ↦ by ext; simp; ring)
    (fun _ _ _ ↦ by ext; simp; ring) (fun _ _ _ ↦ by ext; simp; ring)

/-- Unfolding identity for `lieDerivRiemann04`. -/
theorem lieDerivRiemann04_def (V : Π x : M, TangentSpace I x) (x : M) :
    g.lieDerivRiemann04 cov V x =
      LinearMap.mk₂ ℝ
        (fun u v ↦ (g x).toBilinForm.compLeft (cov.lieDeriv13Curvature V x u v) +
          (g.lieDerivMetric cov V x).compLeft (cov.curvatureTensor x u v))
        (fun _ _ _ ↦ by ext; simp; ring) (fun _ _ _ ↦ by ext; simp; ring)
        (fun _ _ _ ↦ by ext; simp; ring) (fun _ _ _ ↦ by ext; simp; ring) := by rfl

/-- Pointwise evaluation of `lieDerivRiemann04`. -/
@[simp, grind =] theorem lieDerivRiemann04_apply (V : Π x : M, TangentSpace I x) (x : M)
    (u v w z : TangentSpace I x) :
    g.lieDerivRiemann04 cov V x u v w z =
      g x (cov.lieDeriv13Curvature V x u v w) z +
        g.lieDerivMetric cov V x (cov.curvatureTensor x u v w) z := by rfl

/-- First-pair antisymmetry of `lieDerivRiemann04`. -/
theorem lieDerivRiemann04_antisymm_first (V : Π x : M, TangentSpace I x) (x : M)
    (u v w z : TangentSpace I x) :
    g.lieDerivRiemann04 cov V x u v w z = -g.lieDerivRiemann04 cov V x v u w z := by
  simp only [lieDerivRiemann04_apply, cov.lieDeriv13Curvature_antisymm V x u v w,
    cov.curvatureTensor_antisymm x u v, LinearMap.neg_apply, map_neg, _root_.neg_apply]; ring

/-- The `(0, 4)` Riemann Lie derivative along the zero vector field vanishes. -/
@[simp] theorem lieDerivRiemann04_zero (x : M) :
    g.lieDerivRiemann04 cov (0 : Π y : M, TangentSpace I y) x = 0 := by ext u v w z; simp

/-- Additivity of `lieDerivRiemann04` in `V` at `x`. -/
theorem lieDerivRiemann04_add {V₁ V₂ : Π x : M, TangentSpace I x} {x : M}
    (hV₁ : MDiffAt (T% V₁) x) (hV₂ : MDiffAt (T% V₂) x) :
    g.lieDerivRiemann04 cov (V₁ + V₂) x =
      g.lieDerivRiemann04 cov V₁ x + g.lieDerivRiemann04 cov V₂ x := by
  ext u v w z; simp only [lieDerivRiemann04_apply, LinearMap.add_apply,
    cov.lieDeriv13Curvature_add hV₁ hV₂, g.lieDerivMetric_add cov hV₁ hV₂, map_add,
    _root_.add_apply]; ring

/-- Constant scalar-multiple linearity of `lieDerivRiemann04` in `V` at `x`. -/
theorem lieDerivRiemann04_smul_const (c : ℝ) {V : Π x : M, TangentSpace I x} {x : M}
    (hV : MDiffAt (T% V) x) :
    g.lieDerivRiemann04 cov (c • V) x = c • g.lieDerivRiemann04 cov V x := by
  ext u v w z; simp only [lieDerivRiemann04_apply, LinearMap.smul_apply,
    cov.lieDeriv13Curvature_smul_const c hV, g.lieDerivMetric_smul_const cov c hV,
    map_smul, _root_.smul_apply, smul_eq_mul]; ring

/-- Under `(1, 3)` curvature inheritance `𝓛_V R = f • R` and conformal Killing scaling
`𝓛_V g = 2 ψ • g`, the `(0, 4)` Riemann Lie derivative satisfies `𝓛_V Rm = (f + 2 ψ) • Rm`. -/
theorem lieDerivRiemann04_of_isCurvatureInheritance13
    {V : Π x : M, TangentSpace I x} {f ψ : M → ℝ}
    (hR : cov.IsCurvatureInheritance13 V f)
    (hg : ∀ x : M, g.lieDerivMetric cov V x = (2 * ψ x) • (g x).toBilinForm) (x : M) :
    g.lieDerivRiemann04 cov V x = (f x + 2 * ψ x) • g.riemannTensor cov x := by
  ext u v w z; rw [lieDerivRiemann04_apply, (cov.isCurvatureInheritance13_iff V f).mp hR x, hg x]
  simp only [LinearMap.smul_apply, map_smul, _root_.smul_apply,
    ContinuousLinearMap.toBilinForm_apply, riemannTensor_apply, smul_eq_mul]; ring

end ExplicitMetricCov

/-- **Intrinsic Lie-bracket characterization of `lieDerivRiemann04`** for a Levi-Civita connection
of `g`:
`(𝓛_V Rm)(X, Y, Z, W) = V(Rm(X, Y, Z, W)) - Rm([V, X], Y, Z, W) - Rm(X, [V, Y], Z, W)`
`- Rm(X, Y, [V, Z], W) - Rm(X, Y, Z, [V, W])`. -/
theorem IsLeviCivitaConnection.lieDerivRiemann04_eq_mvfderiv
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {V X Y Z W : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (hW : CMDiff ∞ (T% W)) (x : M) :
    g.lieDerivRiemann04 cov V x (X x) (Y x) (Z x) (W x) =
      mvfderiv I (fun y ↦ g.riemannTensor cov y (X y) (Y y) (Z y) (W y)) x (V x) -
        g.riemannTensor cov x (VectorField.mlieBracket I V X x) (Y x) (Z x) (W x) -
        g.riemannTensor cov x (X x) (VectorField.mlieBracket I V Y x) (Z x) (W x) -
        g.riemannTensor cov x (X x) (Y x) (VectorField.mlieBracket I V Z x) (W x) -
        g.riemannTensor cov x (X x) (Y x) (Z x) (VectorField.mlieBracket I V W x) := by
  have hR := cov.contMDiff_curvatureOperator hX hY hZ
  have hfun : (fun y ↦ g y (cov.curvatureOperator X Y Z y) (W y)) =
      fun y ↦ g.riemannTensor cov y (X y) (Y y) (Z y) (W y) :=
    funext fun y ↦ by rw [← cov.curvatureTensor_apply y hX hY hZ, riemannTensor_apply]
  have hm := hcov.lieDerivMetric_eq_mvfderiv ((hV x).mdifferentiableAt (by simp))
    ((hR x).mdifferentiableAt (by simp)) ((hW x).mdifferentiableAt (by simp))
  rw [lieDerivRiemann04_apply, cov.lieDeriv13Curvature_eq_mlieBracket hcov.torsion hV hX hY hZ x,
    cov.curvatureTensor_apply x hX hY hZ, hm, hfun, ← cov.curvatureTensor_apply x hX hY hZ]
  simp only [map_sub, _root_.sub_apply, riemannTensor_apply]; ring

end LieDerivRiemann04

/-! ### 4. Concrete Witnesses on 3D Minkowski Space -/

section MinkowskiWitnesses

open TauCeti.Manifold

private lemma leviCivitaConnection_minkowskiMetric3_eq_fderiv
    {V : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hV : DifferentiableAt ℝ V x) (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    minkowskiMetric3.leviCivitaConnection V x u =
      (fderiv ℝ V x u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  have hflat : minkowskiMetric3.IsLeviCivitaConnection cov0 :=
    ⟨isMetricCompatible_iff_derivBilinearTensor_eq_zero.2
      ((isParallelBilin_iff_derivBilinearTensor_eq_zero _ _).1
        minkowskiMetric3_parallelBilin_witnesses.1), torsion_leviCivitaConnection_eq_zero _⟩
  have hmd : MDiffAt (T% V) x := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hV
  rw [minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection.uniqueness hflat hmd u]
  exact leviCivitaConnection_eq_fderiv_model_space (x := x) hV u

/-- **Euler homothetic witness on 3D Minkowski space**: along the radial Euler vector field
`y ↦ y`, both `lieDeriv02` and `lieDerivMetric` equal `2 • minkowskiMetric3`, so `y ↦ y` is
homothetic and not Killing. -/
theorem lieDeriv02_minkowskiMetric3_euler (x : EuclideanSpace ℝ (Fin 3)) :
    let Veuler : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
      fun y ↦ y
    minkowskiMetric3.leviCivitaConnection.lieDeriv02 Veuler minkowskiMetric3 x =
        (2 : ℝ) • (minkowskiMetric3 x).toBilinForm ∧
      minkowskiMetric3.lieDerivMetric minkowskiMetric3.leviCivitaConnection Veuler x =
        (2 : ℝ) • (minkowskiMetric3 x).toBilinForm ∧
      ¬ minkowskiMetric3.IsKillingField minkowskiMetric3.leviCivitaConnection Veuler := by
  intro Veuler
  have hL : minkowskiMetric3.lieDerivMetric minkowskiMetric3.leviCivitaConnection Veuler x =
      (2 : ℝ) • (minkowskiMetric3 x).toBilinForm := by
    ext u v
    rw [lieDerivMetric_apply,
      leviCivitaConnection_minkowskiMetric3_eq_fderiv (V := Veuler) differentiableAt_id u,
      leviCivitaConnection_minkowskiMetric3_eq_fderiv (V := Veuler) differentiableAt_id v]
    have hid (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
        (fderiv ℝ Veuler x w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) = w := by
      change (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y) x
        (w : EuclideanSpace ℝ (Fin 3)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) = w
      rw [fderiv_fun_id]; rfl
    rw [hid u, hid v]
    simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]; ring
  have h02 : minkowskiMetric3.leviCivitaConnection.lieDeriv02 Veuler minkowskiMetric3 x =
      (2 : ℝ) • (minkowskiMetric3 x).toBilinForm := by
    rw [lieDeriv02_metric_eq_lieDerivMetric
      minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible, hL]
  refine ⟨h02, hL, fun hK ↦ ?_⟩
  let e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have heq : (minkowskiMetric3.lieDerivMetric minkowskiMetric3.leviCivitaConnection Veuler x) e0
      e0 = 0 := by rw [(minkowskiMetric3.isKillingField_iff _ Veuler).mp hK x]; rfl
  rw [hL, LinearMap.smul_apply, LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply,
    minkowskiMetric3_apply, smul_eq_mul] at heq
  have hval : minkowskiBilin3CLM (EuclideanSpace.basisFun (Fin 3) ℝ 0)
      (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 1 := by simp
  change 2 * minkowskiBilin3CLM (EuclideanSpace.basisFun (Fin 3) ℝ 0)
    (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 0 at heq
  rw [hval] at heq; norm_num at heq

/-- **Lorentz boost and spatial rotation Killing witnesses on 3D Minkowski space**: the spatial
rotation `(-y₁) e₀ + y₀ e₁` and Lorentz boost `y₂ e₀ + y₀ e₂` are non-constant Killing vector
fields of `minkowskiMetric3`, and every linear combination `c₁ • Vrot + c₂ • Vboost` is Killing. -/
theorem isKillingField_minkowskiMetric3_boost_rot (c₁ c₂ : ℝ) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    let Vrot : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
      fun y ↦ (-y 1) • e 0 + y 0 • e 1
    let Vboost : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
      fun y ↦ y 2 • e 0 + y 0 • e 2
    minkowskiMetric3.IsKillingField minkowskiMetric3.leviCivitaConnection Vrot ∧
      minkowskiMetric3.IsKillingField minkowskiMetric3.leviCivitaConnection Vboost ∧
      minkowskiMetric3.IsKillingField minkowskiMetric3.leviCivitaConnection
        (c₁ • Vrot + c₂ • Vboost) := by
  intro e Vrot Vboost
  let Lrot : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    -(EuclideanSpace.proj 1).smulRight (e 0) + (EuclideanSpace.proj 0).smulRight (e 1)
  let Lboost : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj 2).smulRight (e 0) + (EuclideanSpace.proj 0).smulRight (e 2)
  have hrot_eq : (Vrot : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = ⇑Lrot := by
    funext y; simp only [Vrot, Lrot, _root_.add_apply, _root_.neg_apply,
      ContinuousLinearMap.smulRight_apply, EuclideanSpace.proj, neg_smul]; rfl
  have hboost_eq : (Vboost : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = ⇑Lboost := by
    funext y; simp only [Vboost, Lboost, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.proj]; rfl
  have hlin {V : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y}
      {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
      (hVL : (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = ⇑L)
      (hskew : ∀ u v : EuclideanSpace ℝ (Fin 3),
        minkowskiBilin3CLM (L u) v + minkowskiBilin3CLM u (L v) = 0) :
      minkowskiMetric3.IsKillingField minkowskiMetric3.leviCivitaConnection V ∧ MDiff (T% V) := by
    have hdiff (x : EuclideanSpace ℝ (Fin 3)) : DifferentiableAt ℝ V x := by
      rw [hVL]; exact L.differentiableAt
    refine ⟨(minkowskiMetric3.isKillingField_iff_apply _ V).2 fun x u v ↦ ?_,
      fun x ↦ TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (hdiff x)⟩
    have hcov (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
        minkowskiMetric3.leviCivitaConnection V x w =
          (L (w : EuclideanSpace ℝ (Fin 3)) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) := by
      rw [leviCivitaConnection_minkowskiMetric3_eq_fderiv (hdiff x) w]
      change fderiv ℝ V x w = L w; rw [hVL, L.fderiv]
    rw [minkowskiMetric3_apply, minkowskiMetric3_apply, hcov u, hcov v]
    exact hskew u v
  obtain ⟨hKrot, hdrot⟩ := hlin hrot_eq fun u v ↦ by
    simp only [Lrot, _root_.add_apply, _root_.neg_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.proj, minkowskiBilin3CLM_apply, PiLp.add_apply, PiLp.neg_apply,
      PiLp.smul_apply, smul_eq_mul, e, EuclideanSpace.basisFun_apply]; simp
  obtain ⟨hKboost, hdboost⟩ := hlin hboost_eq fun u v ↦ by
    simp only [Lboost, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.proj, minkowskiBilin3CLM_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, e, EuclideanSpace.basisFun_apply]; simp
  exact ⟨hKrot, hKboost, hKrot.linear_comb hKboost hdrot hdboost c₁ c₂⟩

end MinkowskiWitnesses

end TauCeti.Manifold.ContMDiffNondegenerateMetric
