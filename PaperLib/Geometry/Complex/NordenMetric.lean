module

public import PaperLib.Geometry.Complex.Norden.Basic
public import PaperLib.Geometry.Complex.Norden.LeftInvariant
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Almost Complex Manifolds with Norden Metric and Ganchev–Borisov Classes

Compatibility and consolidated interface for almost complex manifolds with Norden metric
`(M, J, g)` (Ganchev–Borisov 1986), factored onto the canonical carriers
`TauCeti.AlmostComplexStructure.IsNordenMetric` and `Manifold.NordenStructure` from
`PaperLib.Geometry.Complex.Norden.Basic` and `PaperLib.Geometry.Complex.Norden.LeftInvariant`.

## Main declarations

- **Pointwise Norden metric algebra (`Norden`)**:
  `IsNordenMetric`, `associatedNordenMetric`, `IsNordenMetric.apply_left`,
  `IsNordenMetric.isNordenMetric_associatedNordenMetric`,
  `IsNordenMetric.metricSharp_associatedNordenMetric`,
  `IsNordenMetric.metricOp_associatedNordenMetric`,
  `IsNordenMetric.metricOp_associatedNordenMetric_self`,
  `IsNordenMetric.metricTrace_comp_J`, `IsNordenMetric.metricTrace_associatedNordenMetric`,
  `IsNordenMetric.eq_zero_of_linear_comb`, `IsNordenMetric.linearIndependent_pair`,
  `IsNordenMetric.sigPos_eq_sigNeg`, `IsNordenMetric.sigPos_eq`, `IsNordenMetric.sigNeg_eq`.
- **Smooth Norden manifolds and bridge (`Norden.AlmostComplexNordenStructure`)**:
  `AlmostComplexNordenStructure`, `toNordenStructure`, `ofNordenStructure`,
  `halfDim`, `two_mul_halfDim`, `associatedMetric`, `associatedStructure`, `signature_metric`,
  `signature_associatedMetric`, `cov`, `covDerivJ`, `covDerivJ_apply_J`, `tensorF`,
  `tensorF_comm_right`, `tensorF_apply_J_J`.
- **Basis-free Lee forms and vector (`Norden.AlmostComplexNordenStructure`)**:
  `leeFormTheta`, `leeFormThetaStar`, `leeFormTheta_eq_trace`, `leeFormThetaCLM`,
  `leeFormThetaStarCLM`, `leeFormThetaForm`, `leeFormThetaStarForm`, `leeVector`.
- **Covariant derivative of 1-forms and Ganchev–Borisov classes**:
  `covDerivForm`, `isClosed_smoothOneForm_iff_covDerivForm`, `covDerivTheta`,
  `covDerivThetaStar_eq`, `IsKahlerNorden`, `IsW1`, `IsW2`, `IsW3`, `IsConformalKahlerNorden`,
  `IsW1.nijenhuis_eq_zero`, `isW2_iff_nijenhuis_eq_zero_and_leeFormTheta_eq_zero`,
  `isConformalKahlerNorden_iff_covDeriv`.
- **Left-invariant Lie group constructor**:
  `leftInvariantSmoothAlmostComplexStructure`, `leftInvariantAlmostComplexNorden` with evaluation
  theorems on left-invariant vector fields.

## References

* Marta Teofilova, *Complex connections on conformal Kähler manifolds with Norden metric*,
  arXiv:1104.5337 (2011) (source licensed under CC-PDDC).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module Set
  TauCeti TauCeti.Manifold VectorField
open scoped Bundle ContDiff Manifold Topology

namespace Norden

/-! ### 1. Pointwise Norden Metric Algebra -/

section Pointwise
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A bilinear form `g` on `(V, J)` is a **Norden metric** (or **B-metric**) if it is
symmetric, nondegenerate, and satisfies the anti-isometry `g(J u, J v) = -g(u, v)`. -/
@[expose] def IsNordenMetric (J : AlmostComplexStructure V)
    (g : LinearMap.BilinForm ℝ V) : Prop :=
  J.IsNordenMetric g

theorem isNordenMetric_def (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    IsNordenMetric J g = (g.IsSymm ∧ g.Nondegenerate ∧ ∀ u v : V, g (J u) (J v) = -g u v) :=
  propext (TauCeti.AlmostComplexStructure.isNordenMetric_def J g)

@[simp, grind =] theorem isNordenMetric_iff (J : AlmostComplexStructure V)
    (g : LinearMap.BilinForm ℝ V) :
    IsNordenMetric J g ↔ g.IsSymm ∧ g.Nondegenerate ∧ ∀ u v : V, g (J u) (J v) = -g u v :=
  TauCeti.AlmostComplexStructure.isNordenMetric_iff J g

/-- The **associated (twin) Norden metric** `g̃(u, v) = g(u, J v)`. -/
@[expose] def associatedNordenMetric (J : AlmostComplexStructure V)
    (g : LinearMap.BilinForm ℝ V) : LinearMap.BilinForm ℝ V :=
  J.associatedNordenMetric g

theorem associatedNordenMetric_def (J : AlmostComplexStructure V) (g : LinearMap.BilinForm ℝ V) :
    associatedNordenMetric J g = g.compRight J.toLinearMap :=
  TauCeti.AlmostComplexStructure.associatedNordenMetric_def J g

@[simp, grind =] theorem associatedNordenMetric_apply (J : AlmostComplexStructure V)
    (g : LinearMap.BilinForm ℝ V) (u v : V) :
    associatedNordenMetric J g u v = g u (J v) :=
  TauCeti.AlmostComplexStructure.associatedNordenMetric_apply J g u v

namespace IsNordenMetric
variable {J : AlmostComplexStructure V} {g : LinearMap.BilinForm ℝ V}

theorem isSymm (hg : IsNordenMetric J g) : g.IsSymm :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.isSymm hg

theorem nondegenerate (hg : IsNordenMetric J g) : g.Nondegenerate :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.nondegenerate hg

theorem apply_comm (hg : IsNordenMetric J g) (u v : V) : g u v = g v u :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.apply_comm hg u v

@[grind =] theorem apply_J_J (hg : IsNordenMetric J g) (u v : V) :
    g (J u) (J v) = -g u v :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.apply_J_J hg u v

/-- Self-adjointness of `J` with respect to a Norden metric `g`: `g(J u, v) = g(u, J v)`. -/
theorem apply_left (hg : IsNordenMetric J g) (u v : V) : g (J u) v = g u (J v) :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.apply_J_left hg u v

theorem apply_left_apply (hg : IsNordenMetric J g) (u v : V) : g (J u) v = g (J v) u :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.apply_left_apply hg u v

theorem associatedNordenMetric_eq_compLeft (hg : IsNordenMetric J g) :
    associatedNordenMetric J g = g.compLeft J.toLinearMap :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.associatedNordenMetric_eq_compLeft hg

theorem isSymm_associatedNordenMetric (hg : IsNordenMetric J g) :
    (associatedNordenMetric J g).IsSymm :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.isSymm_associatedNordenMetric hg

theorem nondegenerate_associatedNordenMetric (hg : IsNordenMetric J g) :
    (associatedNordenMetric J g).Nondegenerate :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.nondegenerate_associatedNordenMetric hg

/-- The twin metric `g̃(u, v) = g(u, J v)` is itself a Norden metric. -/
theorem isNordenMetric_associatedNordenMetric (hg : IsNordenMetric J g) :
    IsNordenMetric J (associatedNordenMetric J g) :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.isNordenMetric_associatedNordenMetric hg

/-- Linear independence of `g` and `g̃`: `a • g + b • g̃ = 0` implies `a = 0 ∧ b = 0`. -/
theorem eq_zero_of_linear_comb [Nontrivial V] (hg : IsNordenMetric J g) {a b : ℝ}
    (h : a • g + b • associatedNordenMetric J g = 0) : a = 0 ∧ b = 0 :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.eq_zero_of_linear_comb hg h

/-- On any nontrivial real vector space, `{g, g̃}` is linearly independent. -/
theorem linearIndependent_pair [Nontrivial V] (hg : IsNordenMetric J g) :
    LinearIndependent ℝ ![g, associatedNordenMetric J g] :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.linearIndependent_pair hg

/-- Every Norden metric has neutral signature `(n, n)`. -/
theorem sigPos_eq_sigNeg (hg : IsNordenMetric J g) :
    _root_.sigPos g.toQuadraticMap = _root_.sigNeg g.toQuadraticMap :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.sigPos_eq_sigNeg hg

theorem two_mul_sigPos (hg : IsNordenMetric J g) :
    2 * _root_.sigPos g.toQuadraticMap = Module.finrank ℝ V :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.two_mul_sigPos hg

theorem sigPos_eq (hg : IsNordenMetric J g) :
    _root_.sigPos g.toQuadraticMap = Module.finrank ℝ V / 2 := by
  rw [TauCeti.AlmostComplexStructure.IsNordenMetric.sigPos_eq hg,
    J.finrank_real_eq_two_mul_complexFinrank]
  omega

theorem sigNeg_eq (hg : IsNordenMetric J g) :
    _root_.sigNeg g.toQuadraticMap = Module.finrank ℝ V / 2 := by
  rw [← hg.sigPos_eq_sigNeg, hg.sigPos_eq]

section FiniteDim
variable [FiniteDimensional ℝ V]

/-- Raising an index with `g̃` negates and applies `J` relative to raising with `g`. -/
theorem metricSharp_associatedNordenMetric (hg : IsNordenMetric J g) (α : Module.Dual ℝ V) :
    (associatedNordenMetric J g).metricSharp hg.nondegenerate_associatedNordenMetric α =
      -J (g.metricSharp hg.nondegenerate α) :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.metricSharp_associatedNordenMetric hg α

/-- Raising an index of `B` via `g̃` yields `-J ∘ g.metricOp B`. -/
theorem metricOp_associatedNordenMetric (hg : IsNordenMetric J g) (B : LinearMap.BilinForm ℝ V) :
    (associatedNordenMetric J g).metricOp hg.nondegenerate_associatedNordenMetric B =
      -J.toLinearMap.comp (g.metricOp hg.nondegenerate B) :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.metricOp_associatedNordenMetric hg B

/-- Raising an index of `g̃` via `g` equals `J`. -/
theorem metricOp_associatedNordenMetric_self (hg : IsNordenMetric J g) :
    g.metricOp hg.nondegenerate (associatedNordenMetric J g) = J.toLinearMap :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.metricOp_associatedNordenMetric_self hg

/-- Conjugating a bilinear form by `J` negates its `g`-trace: `tr_g(B(J·, J·)) = -tr_g(B)`. -/
theorem metricTrace_comp_J (hg : IsNordenMetric J g) (B : LinearMap.BilinForm ℝ V) :
    g.metricTrace hg.nondegenerate (LinearMap.BilinForm.comp B J.toLinearMap J.toLinearMap) =
      -g.metricTrace hg.nondegenerate B :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.metricTrace_comp_J_J hg B

/-- Trace with respect to `g̃` equals `-tr_g(B(·, J·))`. -/
theorem metricTrace_associatedNordenMetric (hg : IsNordenMetric J g)
    (B : LinearMap.BilinForm ℝ V) :
    (associatedNordenMetric J g).metricTrace hg.nondegenerate_associatedNordenMetric B =
      -g.metricTrace hg.nondegenerate (B.compRight J.toLinearMap) :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.metricTrace_associatedNordenMetric hg B

theorem metricTrace_associatedNordenMetric_g (hg : IsNordenMetric J g) :
    g.metricTrace hg.nondegenerate (associatedNordenMetric J g) = 0 :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.metricTrace_associatedNordenMetric_g hg

theorem metricTrace_associatedNordenMetric_self (hg : IsNordenMetric J g) :
    (associatedNordenMetric J g).metricTrace hg.nondegenerate_associatedNordenMetric
      (associatedNordenMetric J g) = (Module.finrank ℝ V : ℝ) :=
  TauCeti.AlmostComplexStructure.IsNordenMetric.metricTrace_associatedNordenMetric_self hg

end FiniteDim
end IsNordenMetric
end Pointwise

/-! ### 2. Smooth Almost Complex Manifolds with Norden Metric -/

/-- A smooth **almost complex manifold with Norden metric** `(M, J, g)` consists of a smooth
almost complex structure `J` and a smooth nondegenerate symmetric metric `g` satisfying
`g(J u, J v) = -g(u, v)` at every point. -/
structure AlmostComplexNordenStructure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The underlying smooth almost complex structure `J`. -/
  toAlmostComplex : SmoothAlmostComplexStructure I M
  /-- The smooth symmetric nondegenerate Norden metric `g`. -/
  metric : ContMDiffNondegenerateMetric (I := I) (M := M)
  /-- Anti-isometry `g(J u, J v) = -g(u, v)` at every point. -/
  norden : ∀ (x : M) (u v : TangentSpace I x),
    metric x (toAlmostComplex x u) (toAlmostComplex x v) = -metric x u v

section SmoothStructure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace AlmostComplexNordenStructure

/-- View an `AlmostComplexNordenStructure` as the canonical `Manifold.NordenStructure`. -/
@[expose] def toNordenStructure (S : AlmostComplexNordenStructure I M) :
    Manifold.NordenStructure I M where
  toAlmostComplex := S.toAlmostComplex
  metric := S.metric
  metric_apply_J_J := S.norden

/-- Lift a canonical `Manifold.NordenStructure` on a finite-dimensional manifold to an
`AlmostComplexNordenStructure`. -/
@[expose] def ofNordenStructure (S : Manifold.NordenStructure I M) :
    AlmostComplexNordenStructure I M where
  toAlmostComplex := S.toAlmostComplex
  metric := S.metric
  norden := S.metric_apply_J_J

@[simp] theorem toNordenStructure_ofNordenStructure (S : Manifold.NordenStructure I M) :
    (ofNordenStructure S).toNordenStructure = S := by rfl

@[simp] theorem ofNordenStructure_toNordenStructure (S : AlmostComplexNordenStructure I M) :
    ofNordenStructure S.toNordenStructure = S := by rfl

/-- The complex dimension `n = dim(M) / 2`. -/
@[expose] def halfDim : AlmostComplexNordenStructure I M → ℕ :=
  fun S ↦ S.toNordenStructure.halfDim

variable (S : AlmostComplexNordenStructure I M)

theorem halfDim_def : S.halfDim = Module.finrank ℝ E / 2 := S.toNordenStructure.halfDim_def

/-- On any nonempty almost complex Norden manifold, `dim M = 2 * halfDim`. -/
theorem two_mul_halfDim [Nonempty M] : 2 * S.halfDim = Module.finrank ℝ E :=
  S.toNordenStructure.finrank_eq_two_mul_halfDim.symm

/-- The smooth endomorphism `J` as a continuous linear map on `T_x M`. -/
@[expose] def JCLM (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  S.toNordenStructure.J x

/-- The linear map `J` on `T_x M`. -/
@[expose] def J (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (S.JCLM x).toLinearMap

theorem JCLM_def (x : M) : S.JCLM x = S.toAlmostComplex.toEndomorphism x := by rfl

theorem J_def (x : M) : S.J x = (S.toAlmostComplex.toEndomorphism x).toLinearMap := by rfl

@[simp, grind =] theorem JCLM_apply (x : M) (u : TangentSpace I x) :
    S.JCLM x u = S.toAlmostComplex x u := by rfl

@[simp, grind =] theorem J_apply (x : M) (u : TangentSpace I x) :
    S.J x u = S.toAlmostComplex x u := by rfl

@[grind =] theorem J_apply_J (x : M) (u : TangentSpace I x) :
    S.J x (S.J x u) = -u :=
  S.toNordenStructure.J_apply_J x u

/-- Two almost complex Norden structures with the same `J` and `g` are equal. -/
@[ext] theorem ext {S₁ S₂ : AlmostComplexNordenStructure I M}
    (hJ : ∀ x u, S₁.toAlmostComplex x u = S₂.toAlmostComplex x u)
    (hg : ∀ x u v, S₁.metric x u v = S₂.metric x u v) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  exact ⟨SmoothAlmostComplexStructure.ext hJ, ContMDiffNondegenerateMetric.ext hg⟩

theorem isNordenMetric (x : M) :
    IsNordenMetric (S.toAlmostComplex.almostComplexStructureAt x) (S.metric x).toBilinForm :=
  S.toNordenStructure.isNordenMetric x

theorem metric_J_J (x : M) (u v : TangentSpace I x) :
    S.metric x (S.J x u) (S.J x v) = -S.metric x u v := S.norden x u v

theorem metric_J_apply (x : M) (u v : TangentSpace I x) :
    S.metric x (S.J x u) v = S.metric x u (S.J x v) :=
  S.toNordenStructure.metric_J_apply x u v

theorem metric_J_comm (x : M) (u v : TangentSpace I x) :
    S.metric x u (S.J x v) = S.metric x v (S.J x u) :=
  S.toNordenStructure.metric_J_comm x u v

/-- At every point `x : M`, `S.metric` has neutral signature `(halfDim, halfDim)`. -/
theorem signature_metric (x : M) : S.metric.signature x = (S.halfDim, S.halfDim) :=
  S.toNordenStructure.signature_metric x

/-- The **associated (twin) Norden metric** `g̃(u, v) = g(u, J v)`. -/
@[expose] def associatedMetric : ContMDiffNondegenerateMetric (I := I) (M := M) :=
  S.toNordenStructure.associatedMetric

theorem associatedMetric_def (x : M) : S.associatedMetric x = (S.metric x).comp (S.JCLM x) :=
  S.toNordenStructure.associatedMetric_def x

@[simp, grind =] theorem associatedMetric_apply (x : M) (u v : TangentSpace I x) :
    S.associatedMetric x u v = S.metric x u (S.J x v) :=
  S.toNordenStructure.associatedMetric_apply x u v

theorem associatedMetric_toBilinForm (x : M) :
    (S.associatedMetric x).toBilinForm =
      associatedNordenMetric (S.toAlmostComplex.almostComplexStructureAt x)
        (S.metric x).toBilinForm :=
  S.toNordenStructure.associatedMetric_toBilinForm x

theorem associatedMetric_isNordenMetric (x : M) :
    IsNordenMetric (S.toAlmostComplex.almostComplexStructureAt x)
      (S.associatedMetric x).toBilinForm :=
  S.toNordenStructure.associatedMetric_isNordenMetric x

/-- Replacing `g` with `g̃` yields a smooth almost complex Norden structure `(M, J, g̃)`. -/
@[expose] def associatedStructure : AlmostComplexNordenStructure I M :=
  ofNordenStructure S.toNordenStructure.toAssociatedStructure

/-- At every point `x : M`, the twin metric `g̃` also has signature `(halfDim, halfDim)`. -/
theorem signature_associatedMetric (x : M) :
    S.associatedMetric.signature x = (S.halfDim, S.halfDim) :=
  S.toNordenStructure.signature_associatedMetric x

theorem contMDiff_J :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (S.JCLM x)) :=
  S.toNordenStructure.contMDiff_J

theorem contMDiff_J_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.J x (X x)) :=
  S.toNordenStructure.contMDiff_J_apply hX

theorem mdifferentiableAt_J (x : M) :
    MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (S.JCLM y)) x :=
  S.toNordenStructure.mdifferentiableAt_J x

theorem mdifferentiableAt_J_apply {Y : Π x : M, TangentSpace I x} {x : M}
    (hY : MDiffAt (T% Y) x) : MDiffAt (T% fun y ↦ S.J y (Y y)) x :=
  S.toNordenStructure.mdifferentiableAt_J_apply hY

/-! ### 3. Levi-Civita Connection and Fundamental `(0, 3)`-Tensor `F` -/

/-- The Levi-Civita connection `∇` of the Norden metric `S.metric`. -/
@[expose] def cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x) :=
  S.toNordenStructure.cov

theorem cov_def : S.cov = S.metric.leviCivitaConnection := S.toNordenStructure.cov_def

theorem isLeviCivitaConnection : S.metric.IsLeviCivitaConnection S.cov :=
  S.toNordenStructure.isLeviCivitaConnection

theorem isMetricCompatible : S.metric.IsMetricCompatible S.cov :=
  S.toNordenStructure.isMetricCompatible

theorem isTorsionFree : S.cov.IsTorsionFree :=
  S.toNordenStructure.isTorsionFree

instance instContMDiffCovariantDerivative : ContMDiffCovariantDerivative S.cov ∞ :=
  S.toNordenStructure.instContMDiffCovariantDerivative

/-- The covariant derivative `∇J` as a continuous bilinear map at `x : M`. -/
@[expose] def covDerivJCLM (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  S.toNordenStructure.covDerivJCLM x

/-- The covariant derivative `∇J` at `x : M`, viewed as `u ↦ v ↦ (∇_u J)(v)`. -/
@[expose] def covDerivJ (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  S.toNordenStructure.covDerivJ x

theorem covDerivJCLM_def (x : M) :
    S.covDerivJCLM x = S.cov.hom S.cov S.toAlmostComplex.toEndomorphism x :=
  S.toNordenStructure.covDerivJCLM_def x

theorem covDerivJ_def (x : M) : S.covDerivJ x = (S.covDerivJCLM x).toLinearMap₁₂ := by
  rw [covDerivJ, S.toNordenStructure.covDerivJ_def x, ← S.toNordenStructure.covDerivJCLM_def x]
  rfl

@[simp, grind =] theorem covDerivJCLM_apply (x : M) (u v : TangentSpace I x) :
    S.covDerivJCLM x u v = S.covDerivJ x u v :=
  S.toNordenStructure.covDerivJCLM_apply x u v

theorem covDerivJ_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    S.covDerivJ x u (Y x) = S.cov (fun y ↦ S.J y (Y y)) x u - S.J x (S.cov Y x u) :=
  S.toNordenStructure.covDerivJ_apply hY u

theorem covDerivJ_apply_extend (x : M) (u v : TangentSpace I x) :
    S.covDerivJ x u v =
      S.cov (fun y ↦ S.J y (extend E v y)) x u - S.J x (S.cov (extend E v) x u) :=
  S.toNordenStructure.covDerivJ_apply_extend x u v

/-- Smoothness of `∇J` as a section of `Hom(TM, End(TM))`. -/
theorem contMDiff_covDerivJCLM :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y)
        x (S.covDerivJCLM x)) :=
  S.toNordenStructure.contMDiff_covDerivJCLM

/-- Differentiating `J² = -id` along `u`: `(∇_u J)(J v) = -J ((∇_u J) v)`. -/
theorem covDerivJ_apply_J (x : M) (u v : TangentSpace I x) :
    S.covDerivJ x u (S.J x v) = -S.J x (S.covDerivJ x u v) :=
  S.toNordenStructure.covDerivJ_apply_J x u v

/-- The fundamental `(0, 3)`-tensor `F(x, y, z) = g((∇_x J) y, z)`. -/
@[expose] def tensorF (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  S.toNordenStructure.tensorF x

theorem tensorF_def (x : M) :
    S.tensorF x = (S.covDerivJ x).compr₂ (S.metric x).toBilinForm :=
  S.toNordenStructure.tensorF_def x

theorem tensorF_apply_eq (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v w = S.metric x (S.covDerivJ x u v) w :=
  S.toNordenStructure.tensorF_apply_eq x u v w

theorem tensorF_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u w : TangentSpace I x) :
    S.tensorF x u (Y x) w =
      S.metric x (S.cov (fun y ↦ S.J y (Y y)) x u - S.J x (S.cov Y x u)) w :=
  S.toNordenStructure.tensorF_apply hY u w

/-- Symmetry of `F` in its last two arguments: `F(x, y, z) = F(x, z, y)`. -/
theorem tensorF_comm_right (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v w = S.tensorF x u w v :=
  S.toNordenStructure.tensorF_comm_right x u v w

/-- Anti-symmetry with `J`: `F(x, J y, z) = -F(x, y, J z)`. -/
theorem tensorF_apply_J_left (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u (S.J x v) w = -S.tensorF x u v (S.J x w) :=
  S.toNordenStructure.tensorF_apply_J_left x u v w

/-- `F(x, y, J z) = -F(x, J y, z)`. -/
theorem tensorF_apply_J_right (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u v (S.J x w) = -S.tensorF x u (S.J x v) w :=
  S.toNordenStructure.tensorF_apply_J_right x u v w

/-- Purity in the last two slots: `F(x, J y, J z) = F(x, y, z)`. -/
theorem tensorF_apply_J_J (x : M) (u v w : TangentSpace I x) :
    S.tensorF x u (S.J x v) (S.J x w) = S.tensorF x u v w :=
  S.toNordenStructure.tensorF_apply_J_J x u v w

/-! ### 4. Basis-Free Lee Forms and Lee Vector -/

/-- The **Lee `1`-form** `θ(z) = tr_g((u, v) ↦ F(u, v, z))`. -/
@[expose] def leeFormTheta (x : M) : TangentSpace I x →ₗ[ℝ] ℝ :=
  S.toNordenStructure.leeFormTheta x

theorem leeFormTheta_def (x : M) (z : TangentSpace I x) :
    S.leeFormTheta x z = (S.metric x).toBilinForm.metricTrace (S.metric.nondegenerate x)
      (LinearMap.mk₂ ℝ (fun u v ↦ S.tensorF x u v z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)) :=
  S.toNordenStructure.leeFormTheta_def x z

/-- The **associated Lee `1`-form** `θ*(z) = θ(J z)`. -/
@[expose] def leeFormThetaStar (x : M) : TangentSpace I x →ₗ[ℝ] ℝ :=
  S.toNordenStructure.leeFormThetaStar x

theorem leeFormThetaStar_def (x : M) :
    S.leeFormThetaStar x = S.leeFormTheta x ∘ₗ S.J x :=
  S.toNordenStructure.leeFormThetaStar_def x

@[simp, grind =] theorem leeFormThetaStar_apply (x : M) (z : TangentSpace I x) :
    S.leeFormThetaStar x z = S.leeFormTheta x (S.J x z) :=
  S.toNordenStructure.leeFormThetaStar_apply x z

/-- **Endomorphism-trace formula for `θ`**: `θ(z) = tr(u ↦ (∇_u J) z)`. -/
theorem leeFormTheta_eq_trace (x : M) (z : TangentSpace I x) :
    S.leeFormTheta x z = LinearMap.trace ℝ (TangentSpace I x) ((S.covDerivJ x).flip z) :=
  S.toNordenStructure.leeFormTheta_eq_trace x z

/-- Pseudo-orthonormal basis formula for `θ`: `θ(z) = ∑ i, ε i * F(b i, b i, z)`. -/
theorem leeFormTheta_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0) (z : TangentSpace I x) :
    S.leeFormTheta x z = ∑ i, ε i * S.tensorF x (b i) (b i) z :=
  S.toNordenStructure.leeFormTheta_eq_sum_pseudoOrthonormal x b ε hε hb z

/-- Pseudo-orthonormal basis formula for `θ*`: `θ*(z) = ∑ i, ε i * F(b i, b i, J z)`. -/
theorem leeFormThetaStar_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (ε : ι → ℝ) (hε : ∀ i, ε i ^ 2 = 1)
    (hb : ∀ i j, S.metric x (b i) (b j) = if i = j then ε i else 0) (z : TangentSpace I x) :
    S.leeFormThetaStar x z = ∑ i, ε i * S.tensorF x (b i) (b i) (S.J x z) :=
  S.toNordenStructure.leeFormThetaStar_eq_sum_pseudoOrthonormal x b ε hε hb z

/-- Continuous-linear-map view of `θ` at `x : M`. -/
@[expose] def leeFormThetaCLM (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  S.toNordenStructure.leeFormThetaCLM x

/-- Continuous-linear-map view of `θ*` at `x : M`. -/
@[expose] def leeFormThetaStarCLM (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  S.toNordenStructure.leeFormThetaStarCLM x

@[simp, grind =] theorem leeFormThetaCLM_apply (x : M) (z : TangentSpace I x) :
    S.leeFormThetaCLM x z = S.leeFormTheta x z :=
  S.toNordenStructure.leeFormThetaCLM_apply x z

@[simp, grind =] theorem leeFormThetaStarCLM_apply (x : M) (z : TangentSpace I x) :
    S.leeFormThetaStarCLM x z = S.leeFormThetaStar x z :=
  S.toNordenStructure.leeFormThetaStarCLM_apply x z

/-- Smoothness of the Lee `1`-form `θ` as a section of the cotangent bundle. -/
theorem contMDiff_leeFormThetaCLM :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (S.leeFormThetaCLM x)) :=
  S.toNordenStructure.contMDiff_leeFormThetaCLM

/-- Smoothness of the associated Lee `1`-form `θ*` as a section of the cotangent bundle. -/
theorem contMDiff_leeFormThetaStarCLM :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (S.leeFormThetaStarCLM x)) :=
  S.toNordenStructure.contMDiff_leeFormThetaStarCLM

/-- The smooth differential `1`-form `θ`. -/
@[expose] def leeFormThetaForm : SmoothForm I M ℝ 1 :=
  S.toNordenStructure.leeFormThetaForm

/-- The smooth differential `1`-form `θ*`. -/
@[expose] def leeFormThetaStarForm : SmoothForm I M ℝ 1 :=
  S.toNordenStructure.leeFormThetaStarForm

@[simp, grind =] theorem leeFormThetaForm_apply (x : M) (v : Fin 1 → TangentSpace I x) :
    S.leeFormThetaForm.val x v = S.leeFormTheta x (v 0) :=
  S.toNordenStructure.leeFormThetaForm_apply x v

@[simp, grind =] theorem leeFormThetaStarForm_apply (x : M) (v : Fin 1 → TangentSpace I x) :
    S.leeFormThetaStarForm.val x v = S.leeFormThetaStar x (v 0) :=
  S.toNordenStructure.leeFormThetaStarForm_apply x v

/-- The **Lee vector field** `Ω` metrically dual to `θ`, characterized by `g(z, Ω) = θ(z)`. -/
@[expose] def leeVector (x : M) : TangentSpace I x :=
  S.toNordenStructure.leeVector x

theorem leeVector_def (x : M) : S.leeVector x = S.metric.sharp x (S.leeFormThetaCLM x) :=
  S.toNordenStructure.leeVector_def x

@[simp, grind =] theorem metric_leeVector_apply (x : M) (z : TangentSpace I x) :
    S.metric x (S.leeVector x) z = S.leeFormTheta x z :=
  S.toNordenStructure.metric_leeVector_apply x z

@[simp, grind =] theorem metric_apply_leeVector (x : M) (z : TangentSpace I x) :
    S.metric x z (S.leeVector x) = S.leeFormTheta x z :=
  S.toNordenStructure.metric_apply_leeVector x z

theorem contMDiff_leeVector : CMDiff ∞ (T% S.leeVector) :=
  S.toNordenStructure.contMDiff_leeVector

/-! ### 5. Covariant Derivative of `1`-Forms and Ganchev–Borisov Classes -/

end AlmostComplexNordenStructure

section CovDerivOneForm

/-- The covariant derivative `(∇_u φ)(v)` of a smooth `1`-form `φ` with respect to a covariant
derivative `cov` on `TM`, taking the differentiation direction `u` first and vector `v` second. -/
@[expose] def covDerivForm (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (φ : SmoothForm I M ℝ 1) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  Manifold.covDerivForm cov φ x

theorem covDerivForm_apply (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (φ : SmoothForm I M ℝ 1) {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    covDerivForm cov φ x u (Y x) =
      mvfderiv I (fun y ↦ SmoothForm.degreeOneEquiv φ y (Y y)) x u -
        SmoothForm.degreeOneEquiv φ x (cov Y x u) :=
  Manifold.covDerivForm_apply cov φ hY u

theorem covDerivForm_apply_extend (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (φ : SmoothForm I M ℝ 1) (x : M) (u v : TangentSpace I x) :
    covDerivForm cov φ x u v =
      mvfderiv I (fun y ↦ SmoothForm.degreeOneEquiv φ y (extend E v y)) x u -
        SmoothForm.degreeOneEquiv φ x (cov (extend E v) x u) :=
  Manifold.covDerivForm_apply_extend cov φ x u v

/-- For any torsion-free connection `∇`, the exterior derivative of a smooth `1`-form `φ` is the
skew-symmetrization of `∇φ`: `dφ(u, v) = (∇_u φ)(v) - (∇_v φ)(u)`. -/
theorem mextDeriv_one_apply_eq_covDerivForm
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} (ht : cov.IsTorsionFree)
    (φ : SmoothForm I M ℝ 1) (x : M) (u v : TangentSpace I x) :
    mextDeriv φ.val x ![u, v] = covDerivForm cov φ x u v - covDerivForm cov φ x v u :=
  Manifold.mextDeriv_one_apply_eq_covDerivForm ht φ x u v

/-- A smooth `1`-form `φ` is closed (`dφ = 0`) if and only if its covariant derivative with respect
to any torsion-free connection `∇` is symmetric: `(∇_u φ)(v) = (∇_v φ)(u)`. -/
theorem isClosed_smoothOneForm_iff_covDerivForm
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} (ht : cov.IsTorsionFree)
    (φ : SmoothForm I M ℝ 1) :
    φ.IsClosed ↔ ∀ (x : M) (u v : TangentSpace I x),
      covDerivForm cov φ x u v = covDerivForm cov φ x v u :=
  Manifold.isClosed_smoothOneForm_iff_covDerivForm ht φ

end CovDerivOneForm

namespace AlmostComplexNordenStructure
variable (S : AlmostComplexNordenStructure I M)

/-- Covariant derivative `∇θ` of the Lee `1`-form `θ`. -/
@[expose] def covDerivTheta (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  S.toNordenStructure.covDerivTheta x

/-- Covariant derivative `∇θ*` of the associated Lee `1`-form `θ*`. -/
@[expose] def covDerivThetaStar (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  S.toNordenStructure.covDerivThetaStar x

theorem covDerivTheta_def (x : M) :
    S.covDerivTheta x = covDerivForm S.cov S.leeFormThetaForm x :=
  S.toNordenStructure.covDerivTheta_def x

theorem covDerivThetaStar_def (x : M) :
    S.covDerivThetaStar x = covDerivForm S.cov S.leeFormThetaStarForm x :=
  S.toNordenStructure.covDerivThetaStar_def x

theorem covDerivTheta_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    S.covDerivTheta x u (Y x) =
      mvfderiv I (fun y ↦ S.leeFormTheta y (Y y)) x u - S.leeFormTheta x (S.cov Y x u) :=
  S.toNordenStructure.covDerivTheta_apply hY u

theorem covDerivThetaStar_apply {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x)
    (u : TangentSpace I x) :
    S.covDerivThetaStar x u (Y x) =
      mvfderiv I (fun y ↦ S.leeFormTheta y (S.J y (Y y))) x u -
        S.leeFormTheta x (S.J x (S.cov Y x u)) :=
  S.toNordenStructure.covDerivThetaStar_apply hY u

/-- Unconditional identity relating `∇θ*` and `∇θ`:
`(∇_x θ*)(y) = (∇_x θ)(J y) + F(x, y, Ω)`. -/
theorem covDerivThetaStar_eq (x : M) (u v : TangentSpace I x) :
    S.covDerivThetaStar x u v =
      S.covDerivTheta x u (S.J x v) + S.tensorF x u v (S.leeVector x) :=
  S.toNordenStructure.covDerivThetaStar_eq x u v

/-- Class `𝒲₀` (**Kähler Norden**): `F = 0` everywhere (`∇J = 0`). -/
@[expose] def IsKahlerNorden : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = 0

/-- Class `𝒲₁`:
`2n F(x, y, z) = g(x, y) θ(z) + g(x, J y) θ(J z) + g(x, z) θ(y) + g(x, J z) θ(J y)`. -/
@[expose] def IsW1 : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    (2 * (S.halfDim : ℝ)) * S.tensorF x u v w =
      S.metric x u v * S.leeFormTheta x w + S.metric x u (S.J x v) * S.leeFormTheta x (S.J x w) +
        S.metric x u w * S.leeFormTheta x v + S.metric x u (S.J x w) * S.leeFormTheta x (S.J x v)

/-- Class `𝒲₂` (**special complex Norden**): `F(x, y, J z) + F(y, z, J x) + F(z, x, J y) = 0` and
`θ = 0`. -/
@[expose] def IsW2 : Prop :=
  (∀ (x : M) (u v w : TangentSpace I x),
    S.tensorF x u v (S.J x w) + S.tensorF x v w (S.J x u) + S.tensorF x w u (S.J x v) = 0) ∧
    (∀ (x : M) (z : TangentSpace I x), S.leeFormTheta x z = 0)

/-- Class `𝒲₃` (**quasi-Kähler Norden**): `F(x, y, z) + F(y, z, x) + F(z, x, y) = 0`. -/
@[expose] def IsW3 : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x),
    S.tensorF x u v w + S.tensorF x v w u + S.tensorF x w u v = 0

/-- Class `𝒲₁⁰` (**conformal Kähler Norden**): `(M, J, g) ∈ 𝒲₁` with closed Lee forms
`dθ = 0` and `dθ* = 0`. -/
@[expose] def IsConformalKahlerNorden : Prop :=
  S.IsW1 ∧ S.leeFormThetaForm.IsClosed ∧ S.leeFormThetaStarForm.IsClosed

theorem isKahlerNorden_def :
    S.IsKahlerNorden = ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = 0 := by rfl

@[simp, grind =] theorem isKahlerNorden_iff :
    S.IsKahlerNorden ↔ ∀ (x : M) (u v w : TangentSpace I x), S.tensorF x u v w = 0 := Iff.rfl

theorem isW1_def : S.IsW1 = ∀ (x : M) (u v w : TangentSpace I x),
    (2 * (S.halfDim : ℝ)) * S.tensorF x u v w =
      S.metric x u v * S.leeFormTheta x w + S.metric x u (S.J x v) * S.leeFormTheta x (S.J x w) +
        S.metric x u w * S.leeFormTheta x v + S.metric x u (S.J x w) * S.leeFormTheta x (S.J x v) :=
  by rfl

@[simp, grind =] theorem isW1_iff : S.IsW1 ↔ ∀ (x : M) (u v w : TangentSpace I x),
    (2 * (S.halfDim : ℝ)) * S.tensorF x u v w =
      S.metric x u v * S.leeFormTheta x w + S.metric x u (S.J x v) * S.leeFormTheta x (S.J x w) +
        S.metric x u w * S.leeFormTheta x v + S.metric x u (S.J x w) * S.leeFormTheta x (S.J x v) :=
  Iff.rfl

theorem isW2_def : S.IsW2 = ((∀ (x : M) (u v w : TangentSpace I x),
      S.tensorF x u v (S.J x w) + S.tensorF x v w (S.J x u) + S.tensorF x w u (S.J x v) = 0) ∧
    (∀ (x : M) (z : TangentSpace I x), S.leeFormTheta x z = 0)) := by rfl

@[simp, grind =] theorem isW2_iff : S.IsW2 ↔ (∀ (x : M) (u v w : TangentSpace I x),
      S.tensorF x u v (S.J x w) + S.tensorF x v w (S.J x u) + S.tensorF x w u (S.J x v) = 0) ∧
    (∀ (x : M) (z : TangentSpace I x), S.leeFormTheta x z = 0) := Iff.rfl

theorem isW3_def : S.IsW3 = ∀ (x : M) (u v w : TangentSpace I x),
    S.tensorF x u v w + S.tensorF x v w u + S.tensorF x w u v = 0 := by rfl

@[simp, grind =] theorem isW3_iff : S.IsW3 ↔ ∀ (x : M) (u v w : TangentSpace I x),
    S.tensorF x u v w + S.tensorF x v w u + S.tensorF x w u v = 0 := Iff.rfl

theorem isConformalKahlerNorden_def :
    S.IsConformalKahlerNorden =
      (S.IsW1 ∧ S.leeFormThetaForm.IsClosed ∧ S.leeFormThetaStarForm.IsClosed) := by rfl

@[simp, grind =] theorem isConformalKahlerNorden_iff :
    S.IsConformalKahlerNorden ↔
      S.IsW1 ∧ S.leeFormThetaForm.IsClosed ∧ S.leeFormThetaStarForm.IsClosed := Iff.rfl

theorem isW1_iff_toNordenStructure : S.IsW1 ↔ S.toNordenStructure.IsW1 := by
  rw [isW1_iff, Manifold.NordenStructure.isW1_iff]
  refine ⟨fun h x u v w ↦ ?_, fun h x u v w ↦ ?_⟩
  · by_cases hn : S.halfDim = 0
    · have : Nonempty M := ⟨x⟩
      have hmul := S.two_mul_halfDim
      have hfr : Module.finrank ℝ E = 0 := by omega
      have : Subsingleton (TangentSpace I x) :=
        show Subsingleton E from Module.finrank_zero_iff.mp hfr
      simp [Subsingleton.elim u 0]
    · have h' := h x u v w
      have hF : S.tensorF x u v w = S.toNordenStructure.tensorF x u v w := rfl
      have hg (a b : TangentSpace I x) : S.metric x a b = S.toNordenStructure.metric x a b := rfl
      have hθ (z : TangentSpace I x) :
          S.leeFormTheta x z = S.toNordenStructure.leeFormTheta x z := rfl
      have hJ (z : TangentSpace I x) : S.J x z = S.toNordenStructure.J x z := rfl
      have hh : S.halfDim = S.toNordenStructure.halfDim := rfl
      rw [hF, hg, hg, hg, hg, hθ, hθ, hθ, hθ, hJ, hJ, hh] at h'
      have hn0 : (2 * (S.toNordenStructure.halfDim : ℝ)) ≠ 0 := by rw [← hh]; positivity
      rw [one_div, eq_inv_mul_iff_mul_eq₀ hn0]
      linarith
  · by_cases hn : S.halfDim = 0
    · have : Nonempty M := ⟨x⟩
      have hmul := S.two_mul_halfDim
      have hfr : Module.finrank ℝ E = 0 := by omega
      have : Subsingleton (TangentSpace I x) :=
        show Subsingleton E from Module.finrank_zero_iff.mp hfr
      simp [Subsingleton.elim u 0]
    · have h' := h x u v w
      have hF : S.tensorF x u v w = S.toNordenStructure.tensorF x u v w := rfl
      have hg (a b : TangentSpace I x) : S.metric x a b = S.toNordenStructure.metric x a b := rfl
      have hθ (z : TangentSpace I x) :
          S.leeFormTheta x z = S.toNordenStructure.leeFormTheta x z := rfl
      have hJ (z : TangentSpace I x) : S.J x z = S.toNordenStructure.J x z := rfl
      have hh : S.halfDim = S.toNordenStructure.halfDim := rfl
      rw [hF, hg, hg, hg, hg, hθ, hθ, hθ, hθ, hJ, hJ, hh]
      have hn0 : (2 * (S.toNordenStructure.halfDim : ℝ)) ≠ 0 := by rw [← hh]; positivity
      rw [one_div, eq_inv_mul_iff_mul_eq₀ hn0] at h'
      linarith

theorem isW2_iff_toNordenStructure : S.IsW2 ↔ S.toNordenStructure.IsW2 := by
  rw [isW2_iff, Manifold.NordenStructure.isW2_iff]
  simp only [Manifold.NordenStructure.w2CyclicSum_def]
  exact ⟨fun ⟨hC, hθ⟩ ↦ ⟨hC, fun x ↦ LinearMap.ext (hθ x)⟩,
    fun ⟨hC, hθ⟩ ↦ ⟨hC, fun x z ↦ by
      have hz := congrArg (fun f ↦ f z) (hθ x)
      rw [LinearMap.zero_apply] at hz
      exact hz⟩⟩

theorem isConformalKahlerNorden_iff_toNordenStructure :
    S.IsConformalKahlerNorden ↔ S.toNordenStructure.IsConformalKahlerNorden := by
  rw [isConformalKahlerNorden_iff, Manifold.NordenStructure.isConformalKahlerNorden_iff,
    S.isW1_iff_toNordenStructure]
  rfl

private theorem isKahlerNorden_iff_toNordenStructure :
    S.IsKahlerNorden ↔ S.toNordenStructure.IsW0 := by
  rw [isKahlerNorden_iff, Manifold.NordenStructure.isW0_iff]
  rfl

private theorem isW3_iff_toNordenStructure :
    S.IsW3 ↔ S.toNordenStructure.IsW3 := by
  rw [isW3_iff, Manifold.NordenStructure.isW3_iff]
  rfl

theorem isKahlerNorden_iff_covDerivJ_eq_zero :
    S.IsKahlerNorden ↔ ∀ (x : M) (u v : TangentSpace I x), S.covDerivJ x u v = 0 :=
  S.isKahlerNorden_iff_toNordenStructure.trans S.toNordenStructure.isW0_iff_covDerivJ_eq_zero

theorem IsKahlerNorden.leeFormTheta_eq_zero {S : AlmostComplexNordenStructure I M}
    (h : S.IsKahlerNorden) (x : M) : S.leeFormTheta x = 0 :=
  Manifold.NordenStructure.IsW0.leeFormTheta_eq_zero (S.isKahlerNorden_iff_toNordenStructure.mp h) x

theorem IsKahlerNorden.leeFormThetaStar_eq_zero {S : AlmostComplexNordenStructure I M}
    (h : S.IsKahlerNorden) (x : M) : S.leeFormThetaStar x = 0 :=
  Manifold.NordenStructure.IsW0.leeFormThetaStar_eq_zero
    (S.isKahlerNorden_iff_toNordenStructure.mp h) x

theorem IsKahlerNorden.isW1 {S : AlmostComplexNordenStructure I M}
    (h : S.IsKahlerNorden) : S.IsW1 :=
  S.isW1_iff_toNordenStructure.mpr
    (Manifold.NordenStructure.IsW0.isW1 (S.isKahlerNorden_iff_toNordenStructure.mp h))

theorem IsKahlerNorden.isW2 {S : AlmostComplexNordenStructure I M}
    (h : S.IsKahlerNorden) : S.IsW2 :=
  S.isW2_iff_toNordenStructure.mpr
    (Manifold.NordenStructure.IsW0.isW2 (S.isKahlerNorden_iff_toNordenStructure.mp h))

theorem IsKahlerNorden.isW3 {S : AlmostComplexNordenStructure I M}
    (h : S.IsKahlerNorden) : S.IsW3 :=
  S.isW3_iff_toNordenStructure.mpr
    (Manifold.NordenStructure.IsW0.isW3 (S.isKahlerNorden_iff_toNordenStructure.mp h))

theorem IsKahlerNorden.isConformalKahlerNorden {S : AlmostComplexNordenStructure I M}
    (h : S.IsKahlerNorden) : S.IsConformalKahlerNorden :=
  S.isConformalKahlerNorden_iff_toNordenStructure.mpr
    (Manifold.NordenStructure.IsW0.isConformalKahlerNorden
      (S.isKahlerNorden_iff_toNordenStructure.mp h))

theorem IsConformalKahlerNorden.isW1 {S : AlmostComplexNordenStructure I M}
    (h : S.IsConformalKahlerNorden) : S.IsW1 := h.1

theorem IsConformalKahlerNorden.isClosed_theta {S : AlmostComplexNordenStructure I M}
    (h : S.IsConformalKahlerNorden) : S.leeFormThetaForm.IsClosed := h.2.1

theorem IsConformalKahlerNorden.isClosed_thetaStar {S : AlmostComplexNordenStructure I M}
    (h : S.IsConformalKahlerNorden) : S.leeFormThetaStarForm.IsClosed := h.2.2

/-- Expressing the Nijenhuis tensor `N_J` via `∇J` using torsion-freeness of `∇`. -/
theorem nijenhuis_eq_via_covDerivJ (x : M) (u v : TangentSpace I x) :
    S.toAlmostComplex.nijenhuis x u v =
      S.covDerivJ x (S.J x u) v - S.covDerivJ x (S.J x v) u -
        S.J x (S.covDerivJ x u v) + S.J x (S.covDerivJ x v u) :=
  S.toNordenStructure.nijenhuis_eq_via_covDerivJ x u v

/-- Pairing `g(N(x, y), z)` in terms of `F`. -/
theorem metric_nijenhuis_apply (x : M) (u v w : TangentSpace I x) :
    S.metric x (S.toAlmostComplex.nijenhuis x u v) w =
      S.tensorF x (S.J x u) v w - S.tensorF x (S.J x v) u w -
        S.tensorF x u v (S.J x w) + S.tensorF x v u (S.J x w) := by
  have h := S.toNordenStructure.metric_nijenhuis_eq_tensorF x u v w
  have hF (a b c : TangentSpace I x) :
      S.tensorF x a b c = S.toNordenStructure.tensorF x a b c := rfl
  have hJ (z : TangentSpace I x) : S.J x z = S.toNordenStructure.J x z := rfl
  have hg (a b : TangentSpace I x) : S.metric x a b = S.toNordenStructure.metric x a b := rfl
  simp only [hF, hJ, hg]
  have hAC : S.toNordenStructure.toAlmostComplex = S.toAlmostComplex := rfl
  change S.toNordenStructure.metric x (S.toNordenStructure.toAlmostComplex.nijenhuis x u v) w = _
    at h
  rw [hAC] at h
  rw [h]; ring

/-- Characterization of `𝒲₂`: a Norden manifold lies in `𝒲₂` iff its Nijenhuis tensor and Lee
`1`-form both vanish. -/
theorem isW2_iff_nijenhuis_eq_zero_and_leeFormTheta_eq_zero :
    S.IsW2 ↔ S.toAlmostComplex.nijenhuis = 0 ∧ ∀ (x : M), S.leeFormTheta x = 0 := by
  rw [S.isW2_iff_toNordenStructure,
    S.toNordenStructure.isW2_iff_nijenhuis_eq_zero_and_leeFormTheta_eq_zero]
  rfl

/-- Every `𝒲₁`-manifold has vanishing Nijenhuis tensor (hence `J` is integrable). -/
theorem IsW1.nijenhuis_eq_zero {S : AlmostComplexNordenStructure I M} (h : S.IsW1) :
    S.toAlmostComplex.nijenhuis = 0 :=
  Manifold.NordenStructure.IsW1.nijenhuis_eq_zero (S.isW1_iff_toNordenStructure.mp h)

/-- On any `𝒲₁`-manifold, `F(x, y, Ω) = F(y, x, Ω)`. -/
theorem IsW1.tensorF_symm_leeVector {S : AlmostComplexNordenStructure I M} (h : S.IsW1) (x : M)
    (u v : TangentSpace I x) :
    S.tensorF x u v (S.leeVector x) = S.tensorF x v u (S.leeVector x) :=
  Manifold.NordenStructure.IsW1.tensorF_symm_leeVector
    (S.isW1_iff_toNordenStructure.mp h) x u v

/-- **Conformal Kähler characterization**: a Norden manifold belongs to `𝒲₁⁰` iff it lies in
`𝒲₁` and both `(∇_x θ)(y)` and `(∇_x θ)(J y)` are symmetric in `(x, y)`. -/
theorem isConformalKahlerNorden_iff_covDeriv :
    S.IsConformalKahlerNorden ↔
      S.IsW1 ∧
        (∀ (x : M) (u v : TangentSpace I x), S.covDerivTheta x u v = S.covDerivTheta x v u) ∧
        (∀ (x : M) (u v : TangentSpace I x),
          S.covDerivTheta x u (S.J x v) = S.covDerivTheta x v (S.J x u)) := by
  rw [S.isConformalKahlerNorden_iff_toNordenStructure,
    S.toNordenStructure.isConformalKahlerNorden_iff_covDeriv, S.isW1_iff_toNordenStructure]
  rfl

end AlmostComplexNordenStructure
end SmoothStructure

/-! ### 6. Left-Invariant Almost Complex and Norden Structures on Lie Groups -/

section LeftInvariant
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]

/-- Left-invariant smooth almost complex structure on a finite-dimensional Lie group `G`
induced by a pointwise almost complex structure `J₀` on `GroupLieAlgebra I G`. -/
@[expose] def leftInvariantSmoothAlmostComplexStructure
    (J₀ : AlmostComplexStructure (GroupLieAlgebra I G)) : SmoothAlmostComplexStructure I G :=
  Manifold.leftInvariantSmoothAlmostComplexStructure J₀

/-- Left-invariant smooth almost complex Norden structure on a finite-dimensional Lie group `G`
determined by `(J₀, b)` on the Lie algebra `GroupLieAlgebra I G`. -/
@[expose] def leftInvariantAlmostComplexNorden
    (J₀ : AlmostComplexStructure (GroupLieAlgebra I G))
    (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
    (hbm : IsNordenMetric J₀ b.toBilinForm) : AlmostComplexNordenStructure I G :=
  AlmostComplexNordenStructure.ofNordenStructure (Manifold.leftInvariantNordenStructure J₀ b hbm)

section LeftInvariantEval
variable (J₀ : AlmostComplexStructure (GroupLieAlgebra I G))
  (b : TangentSpace I (1 : G) →L[ℝ] TangentSpace I (1 : G) →L[ℝ] ℝ)
  (hbm : IsNordenMetric J₀ b.toBilinForm)

@[simp] theorem leftInvariantSmoothAlmostComplexStructure_apply_mulInvariant
    (a : GroupLieAlgebra I G) (x : G) :
    leftInvariantSmoothAlmostComplexStructure (I := I) J₀ x (mulInvariantVectorField a x) =
      mulInvariantVectorField (J₀ a) x :=
  Manifold.leftInvariantSmoothAlmostComplexStructure_apply_mulInvariant J₀ a x

@[simp] theorem leftInvariantAlmostComplexNorden_toAlmostComplex :
    (leftInvariantAlmostComplexNorden J₀ b hbm).toAlmostComplex =
      leftInvariantSmoothAlmostComplexStructure (I := I) J₀ := by
  exact Manifold.leftInvariantNordenStructure_toAlmostComplex J₀ b hbm

theorem leftInvariantAlmostComplexNorden_J_mulInvariant
    (a : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostComplexNorden J₀ b hbm).J x (mulInvariantVectorField a x) =
      mulInvariantVectorField (J₀ a) x :=
  Manifold.leftInvariantNordenStructure_J_mulInvariant J₀ b hbm a x

@[simp] theorem leftInvariantAlmostComplexNorden_metric_mulInvariant
    (a c : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostComplexNorden J₀ b hbm).metric x
      (mulInvariantVectorField a x) (mulInvariantVectorField c x) = b a c :=
  Manifold.leftInvariantNordenStructure_metric_mulInvariant J₀ b hbm a c x

theorem leftInvariantAlmostComplexNorden_associatedMetric_mulInvariant
    (a c : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostComplexNorden J₀ b hbm).associatedMetric x
      (mulInvariantVectorField a x) (mulInvariantVectorField c x) =
      associatedNordenMetric J₀ b.toBilinForm a c :=
  Manifold.leftInvariantNordenStructure_associatedMetric_mulInvariant J₀ b hbm a c x

section NablaAlg
variable (nablaAlg : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G)
  (hnabla : ∀ (a c : GroupLieAlgebra I G) (y : G),
    (leftInvariantAlmostComplexNorden J₀ b hbm).cov (mulInvariantVectorField c) y
      (mulInvariantVectorField a y) = mulInvariantVectorField (nablaAlg a c) y)
include nablaAlg hnabla

theorem leftInvariantAlmostComplexNorden_covDerivJ_mulInvariant
    (a c : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostComplexNorden J₀ b hbm).covDerivJ x
        (mulInvariantVectorField a x) (mulInvariantVectorField c x) =
      mulInvariantVectorField (nablaAlg a (J₀ c) - J₀ (nablaAlg a c)) x :=
  Manifold.leftInvariantNordenStructure_covDerivJ_mulInvariant J₀ b hbm nablaAlg hnabla a c x

theorem leftInvariantAlmostComplexNorden_tensorF_mulInvariant
    (a c d : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostComplexNorden J₀ b hbm).tensorF x (mulInvariantVectorField a x)
        (mulInvariantVectorField c x) (mulInvariantVectorField d x) =
      b (nablaAlg a (J₀ c) - J₀ (nablaAlg a c)) d :=
  Manifold.leftInvariantNordenStructure_tensorF_mulInvariant J₀ b hbm nablaAlg hnabla a c d x

theorem leftInvariantAlmostComplexNorden_leeFormTheta (a : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostComplexNorden J₀ b hbm).leeFormTheta x (mulInvariantVectorField a x) =
      (leftInvariantAlmostComplexNorden J₀ b hbm).leeFormTheta 1 a :=
  Manifold.leftInvariantNordenStructure_leeFormTheta_mulInvariant J₀ b hbm nablaAlg hnabla a x

theorem leftInvariantAlmostComplexNorden_leeFormThetaStar (a : GroupLieAlgebra I G) (x : G) :
    (leftInvariantAlmostComplexNorden J₀ b hbm).leeFormThetaStar x
        (mulInvariantVectorField a x) =
      (leftInvariantAlmostComplexNorden J₀ b hbm).leeFormThetaStar 1 a :=
  Manifold.leftInvariantNordenStructure_leeFormThetaStar_mulInvariant J₀ b hbm nablaAlg hnabla a x

end NablaAlg
end LeftInvariantEval
end LeftInvariant

end Norden
