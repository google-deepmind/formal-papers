module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.PiecewisePath
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Riemannian.Circle.Basic
import TauCeti.Geometry.Manifold.Riemannian.Circle.Length
import TauCeti.Geometry.Manifold.Riemannian.Circle.Quotient
import TauCeti.Geometry.Manifold.Riemannian.Circle.Spectrum
import TauCeti.Geometry.Manifold.Riemannian.Circle.Volume
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Lorentzian Metrics, Causality, Cauchy Surfaces, and Smooth Splittings

This module develops the intrinsic differential-geometric foundations of Lorentzian causality
on smooth manifolds modelled on real normed spaces:

* Lorentzian metrics of signature `(n, 1)` (`TauCeti.Manifold.IsLorentzianMetric`) and pointwise
  causal classification of tangent vectors (`IsTimelikeVector`, `IsCausalVector`,
  `IsLightlikeVector`, `IsSpacelikeVector`).
* Time orientations (`TauCeti.Manifold.TimeOrientation`) and future-pointing causal and timelike
  vectors (`IsFutureCausalVector`, `IsFutureTimelikeVector`), together with positive definiteness
  on the orthogonal complement of a timelike vector, hemichotomy of causal vectors, reverse
  Cauchy--Schwarz inequalities, and convexity of the future causal cone.
* Future-pointing piecewise-smooth causal curves (`IsFutureCausalCurveOn`), globally smooth
  future-pointing timelike curves (`IsFutureTimelikeCurve`), the causal preorder (`CausalLe`),
  causal spacetimes (`IsCausalSpacetime`, characterized by the absence of closed future-pointing
  causal curves), causal segments (`causalSegment`), and globally hyperbolic spacetimes
  (`IsGloballyHyperbolic`).
* Inextendible future-pointing causal curves (`IsInextendibleFutureCausalCurve`), Cauchy
  surfaces (`IsCauchySurface`), smooth spacelike embeddings (`IsSpacelikeEmbedding`), smooth
  spacetime splittings (`IsSmoothSpacetimeSplitting`, `HasSmoothSpacetimeSplitting`,
  `GloballyHyperbolicSplitting`), and the smooth uniqueness theorem for spacelike Cauchy
  surfaces (`diffeomorph_of_isCauchySurface_of_splitting`).
* Nontrivial positive and negative witnesses on Minkowski space `ℝ × ℝ` and on the timelike
  circle `Circle`.

## Main declarations

* `TauCeti.Manifold.IsLorentzianMetric`, `TauCeti.Manifold.isLorentzianMetric_of_signature_eq`
* `TauCeti.Manifold.IsTimelikeVector`, `TauCeti.Manifold.IsCausalVector`,
  `TauCeti.Manifold.IsLightlikeVector`, `TauCeti.Manifold.IsSpacelikeVector`
* `TauCeti.Manifold.TimeOrientation`, `TauCeti.Manifold.IsFutureCausalVector`,
  `TauCeti.Manifold.IsFutureTimelikeVector`
* `TauCeti.Manifold.IsLorentzianMetric.pos_of_ortho_timelike`,
  `TauCeti.Manifold.IsLorentzianMetric.isFutureCausalVector_or_neg`,
  `TauCeti.Manifold.IsLorentzianMetric.apply_nonpos_of_isFutureCausalVector`,
  `TauCeti.Manifold.IsLorentzianMetric.isFutureCausalVector_add`
* `TauCeti.Manifold.IsFutureCausalCurveOn`, `TauCeti.Manifold.IsFutureTimelikeCurve`
* `TauCeti.Manifold.CausalLe`, `TauCeti.Manifold.CausalLe.refl`,
  `TauCeti.Manifold.CausalLe.trans`, `TauCeti.Manifold.IsCausalSpacetime`,
  `TauCeti.Manifold.isCausalSpacetime_iff_no_closed_futureCausalCurve`,
  `TauCeti.Manifold.causalSegment`, `TauCeti.Manifold.IsGloballyHyperbolic`
* `TauCeti.Manifold.IsInextendibleFutureCausalCurve`, `TauCeti.Manifold.IsCauchySurface`,
  `TauCeti.Manifold.IsSpacelikeEmbedding`, `TauCeti.Manifold.IsSmoothSpacetimeSplitting`,
  `TauCeti.Manifold.HasSmoothSpacetimeSplitting`, `TauCeti.Manifold.GloballyHyperbolicSplitting`,
  `TauCeti.Manifold.diffeomorph_of_isCauchySurface_of_splitting`
* `TauCeti.Manifold.exists_lorentzian_causal_witness`,
  `TauCeti.Manifold.exists_lorentzian_not_causal_witness`
-/

public section

noncomputable section

open Bundle Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti.Manifold

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-! ### 1. Lorentzian Metrics and Causal Character of Tangent Vectors -/

/-- A smooth symmetric nondegenerate metric `g` on `X` is a **Lorentzian metric** of spatial
dimension `n` (signature `(n, 1)`) if its pointwise signature is `(n, 1)` at every point of `X`. -/
def IsLorentzianMetric (n : ℕ) (g : ContMDiffNondegenerateMetric (I := I) (M := X)) : Prop :=
  ∀ x : X, g.signature x = (n, 1)

theorem isLorentzianMetric_def (n : ℕ) (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    IsLorentzianMetric n g ↔ ∀ x : X, g.signature x = (n, 1) := Iff.rfl

@[simp, grind =]
theorem isLorentzianMetric_iff (n : ℕ) (g : ContMDiffNondegenerateMetric (I := I) (M := X)) :
    IsLorentzianMetric n g ↔ ∀ x : X, g.signature x = (n, 1) := Iff.rfl

/-- On a preconnected smooth manifold modelled on a finite-dimensional space, signature `(n, 1)` at
a single point propagates to a Lorentzian metric on the whole manifold. -/
theorem isLorentzianMetric_of_signature_eq [FiniteDimensional ℝ E] [PreconnectedSpace X]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {x₀ : X}
    (hx₀ : g.signature x₀ = (n, 1)) : IsLorentzianMetric n g := fun x ↦
  (g.signature_eq x x₀).trans hx₀

/-- A tangent vector `v` at `x` is **timelike** for `g` if `g x v v < 0`. -/
def IsTimelikeVector (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v : TangentSpace I x) : Prop := g x v v < 0

/-- A tangent vector `v` at `x` is **causal** for `g` if `g x v v ≤ 0` and `v ≠ 0`. -/
def IsCausalVector (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v : TangentSpace I x) : Prop := g x v v ≤ 0 ∧ v ≠ 0

/-- A tangent vector `v` at `x` is **lightlike** (null) for `g` if `g x v v = 0` and `v ≠ 0`. -/
def IsLightlikeVector (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v : TangentSpace I x) : Prop := g x v v = 0 ∧ v ≠ 0

/-- A tangent vector `v` at `x` is **spacelike** for `g` if `0 < g x v v`. -/
def IsSpacelikeVector (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v : TangentSpace I x) : Prop := 0 < g x v v

theorem isTimelikeVector_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v : TangentSpace I x) : IsTimelikeVector g x v ↔ g x v v < 0 := Iff.rfl

theorem isCausalVector_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v : TangentSpace I x) : IsCausalVector g x v ↔ g x v v ≤ 0 ∧ v ≠ 0 := Iff.rfl

theorem isLightlikeVector_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v : TangentSpace I x) : IsLightlikeVector g x v ↔ g x v v = 0 ∧ v ≠ 0 := Iff.rfl

theorem isSpacelikeVector_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v : TangentSpace I x) : IsSpacelikeVector g x v ↔ 0 < g x v v := Iff.rfl

@[simp, grind =]
theorem isTimelikeVector_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v : TangentSpace I x) : IsTimelikeVector g x v ↔ g x v v < 0 := Iff.rfl

@[simp, grind =]
theorem isCausalVector_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v : TangentSpace I x) : IsCausalVector g x v ↔ g x v v ≤ 0 ∧ v ≠ 0 := Iff.rfl

@[simp, grind =]
theorem isLightlikeVector_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v : TangentSpace I x) : IsLightlikeVector g x v ↔ g x v v = 0 ∧ v ≠ 0 := Iff.rfl

@[simp, grind =]
theorem isSpacelikeVector_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v : TangentSpace I x) : IsSpacelikeVector g x v ↔ 0 < g x v v := Iff.rfl

theorem IsTimelikeVector.ne_zero {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {x : X} {v : TangentSpace I x} (hv : IsTimelikeVector g x v) : v ≠ 0 := by
  rintro rfl; simp only [isTimelikeVector_iff, map_zero, lt_self_iff_false] at hv

theorem IsTimelikeVector.isCausalVector {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {x : X} {v : TangentSpace I x} (hv : IsTimelikeVector g x v) : IsCausalVector g x v :=
  ⟨hv.le, hv.ne_zero⟩

theorem IsLightlikeVector.isCausalVector {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {x : X} {v : TangentSpace I x} (hv : IsLightlikeVector g x v) : IsCausalVector g x v :=
  ⟨hv.1.le, hv.2⟩

theorem IsSpacelikeVector.ne_zero {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {x : X} {v : TangentSpace I x} (hv : IsSpacelikeVector g x v) : v ≠ 0 := by
  rintro rfl; simp only [isSpacelikeVector_iff, map_zero, lt_self_iff_false] at hv

theorem isTimelikeVector_smul_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {x : X} {c : ℝ} (hc : c ≠ 0) (v : TangentSpace I x) :
    IsTimelikeVector g x (c • v) ↔ IsTimelikeVector g x v := by
  have hc2 : 0 < c * c := mul_self_pos.mpr hc
  simp only [isTimelikeVector_iff, map_smul, smul_apply, smul_eq_mul, ← mul_assoc]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc2 h⟩

theorem isSpacelikeVector_smul_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {x : X} {c : ℝ} (hc : c ≠ 0) (v : TangentSpace I x) :
    IsSpacelikeVector g x (c • v) ↔ IsSpacelikeVector g x v := by
  have hc2 : 0 < c * c := mul_self_pos.mpr hc
  simp only [isSpacelikeVector_iff, map_smul, smul_apply, smul_eq_mul, ← mul_assoc]
  exact mul_pos_iff_of_pos_left hc2

theorem isCausalVector_smul_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {x : X} {c : ℝ} (hc : c ≠ 0) (v : TangentSpace I x) :
    IsCausalVector g x (c • v) ↔ IsCausalVector g x v := by
  have hc2 : 0 < c * c := mul_self_pos.mpr hc
  simp only [isCausalVector_iff, map_smul, smul_apply, smul_eq_mul, ← mul_assoc, ne_eq,
    smul_eq_zero, hc, false_or]
  exact and_congr_left' ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hc2.le h⟩

theorem isLightlikeVector_smul_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {x : X} {c : ℝ} (hc : c ≠ 0) (v : TangentSpace I x) :
    IsLightlikeVector g x (c • v) ↔ IsLightlikeVector g x v := by
  have hc2 : c * c ≠ 0 := mul_ne_zero hc hc
  simp only [isLightlikeVector_iff, map_smul, smul_apply, smul_eq_mul, ← mul_assoc,
    mul_eq_zero, hc2, false_or, ne_eq, smul_eq_zero, hc]

theorem isTimelikeVector_neg_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v : TangentSpace I x) : IsTimelikeVector g x (-v) ↔ IsTimelikeVector g x v := by
  simp

theorem isCausalVector_neg_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v : TangentSpace I x) : IsCausalVector g x (-v) ↔ IsCausalVector g x v := by
  simp

theorem isLightlikeVector_neg_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v : TangentSpace I x) : IsLightlikeVector g x (-v) ↔ IsLightlikeVector g x v := by
  simp

theorem isSpacelikeVector_neg_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (x : X) (v : TangentSpace I x) : IsSpacelikeVector g x (-v) ↔ IsSpacelikeVector g x v := by
  simp

/-! ### 2. Time Orientations and Future Cones -/

/-- A **time orientation** for a smooth symmetric nondegenerate metric `g` on `X` is a globally
smooth tangent vector field that is everywhere timelike. -/
@[ext]
structure TimeOrientation (g : ContMDiffNondegenerateMetric (I := I) (M := X)) where
  /-- The underlying smooth tangent vector field. -/
  timeField : Cₛ^∞⟮I; E, fun x : X ↦ TangentSpace I x⟯
  /-- The vector field is everywhere timelike for `g`. -/
  timelike (x : X) : g x (timeField x) (timeField x) < 0

namespace TimeOrientation

instance {g : ContMDiffNondegenerateMetric (I := I) (M := X)} :
    CoeFun (TimeOrientation g) (fun _ ↦ (x : X) → TangentSpace I x) where
  coe τ := τ.timeField

theorem contMDiff {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g) :
    ContMDiff I I.tangent ∞ (fun x : X ↦ TotalSpace.mk' E x (τ x)) :=
  τ.timeField.contMDiff

theorem isTimelikeVector {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x : X) : IsTimelikeVector g x (τ x) := τ.timelike x

theorem apply_ne_zero {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x : X) : τ x ≠ 0 := (τ.isTimelikeVector x).ne_zero

end TimeOrientation

/-- A tangent vector `v` at `x` is **future-pointing causal** with respect to a time orientation
`τ` if `g x v v ≤ 0` and `g x (τ x) v < 0`. -/
def IsFutureCausalVector {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x : X) (v : TangentSpace I x) : Prop :=
  g x v v ≤ 0 ∧ g x (τ x) v < 0

/-- A tangent vector `v` at `x` is **future-pointing timelike** with respect to a time orientation
`τ` if `g x v v < 0` and `g x (τ x) v < 0`. -/
def IsFutureTimelikeVector {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x : X) (v : TangentSpace I x) : Prop :=
  g x v v < 0 ∧ g x (τ x) v < 0

theorem isFutureCausalVector_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x : X) (v : TangentSpace I x) :
    IsFutureCausalVector τ x v ↔ g x v v ≤ 0 ∧ g x (τ x) v < 0 := Iff.rfl

theorem isFutureTimelikeVector_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x : X) (v : TangentSpace I x) :
    IsFutureTimelikeVector τ x v ↔ g x v v < 0 ∧ g x (τ x) v < 0 := Iff.rfl

@[simp, grind =]
theorem isFutureCausalVector_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x : X) (v : TangentSpace I x) :
    IsFutureCausalVector τ x v ↔ g x v v ≤ 0 ∧ g x (τ x) v < 0 := Iff.rfl

@[simp, grind =]
theorem isFutureTimelikeVector_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x : X) (v : TangentSpace I x) :
    IsFutureTimelikeVector τ x v ↔ g x v v < 0 ∧ g x (τ x) v < 0 := Iff.rfl

theorem IsFutureCausalVector.ne_zero {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {x : X} {v : TangentSpace I x}
    (hv : IsFutureCausalVector τ x v) : v ≠ 0 := by
  rintro rfl; have h := hv.2; simp only [map_zero, lt_self_iff_false] at h

theorem IsFutureCausalVector.isCausalVector {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {x : X} {v : TangentSpace I x}
    (hv : IsFutureCausalVector τ x v) : IsCausalVector g x v := ⟨hv.1, hv.ne_zero⟩

theorem IsFutureTimelikeVector.isFutureCausalVector
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g} {x : X}
    {v : TangentSpace I x} (hv : IsFutureTimelikeVector τ x v) :
    IsFutureCausalVector τ x v := ⟨hv.1.le, hv.2⟩

theorem IsFutureTimelikeVector.isTimelikeVector
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g} {x : X}
    {v : TangentSpace I x} (hv : IsFutureTimelikeVector τ x v) :
    IsTimelikeVector g x v := hv.1

theorem IsFutureCausalVector.smul {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {x : X} {v : TangentSpace I x} {c : ℝ}
    (hv : IsFutureCausalVector τ x v) (hc : 0 < c) :
    IsFutureCausalVector τ x (c • v) := by
  refine ⟨?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg c) hv.1
  · simp only [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc hv.2

theorem IsFutureTimelikeVector.smul {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {x : X} {v : TangentSpace I x} {c : ℝ}
    (hv : IsFutureTimelikeVector τ x v) (hc : 0 < c) :
    IsFutureTimelikeVector τ x (c • v) := by
  refine ⟨?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul, ← mul_assoc]
    exact mul_neg_of_pos_of_neg (mul_self_pos.mpr hc.ne') hv.1
  · simp only [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc hv.2

theorem TimeOrientation.isFutureTimelikeVector_self
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g) (x : X) :
    IsFutureTimelikeVector τ x (τ x) := ⟨τ.timelike x, τ.timelike x⟩

theorem IsFutureCausalVector.not_neg {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {x : X} {v : TangentSpace I x}
    (hv : IsFutureCausalVector τ x v) : ¬ IsFutureCausalVector τ x (-v) := by
  intro hneg
  have h1 := hv.2
  have h2 := hneg.2
  simp only [map_neg] at h2
  linarith

section LorentzCone

variable [FiniteDimensional ℝ E]

/-- In a Lorentzian metric of signature `(n, 1)`, any vector `u` orthogonal to a timelike vector
`T` satisfies `0 ≤ g x u u`. -/
theorem IsLorentzianMetric.nonneg_of_ortho_timelike
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g) {x : X} {T u : TangentSpace I x}
    (hT : g x T T < 0) (hu : g x T u = 0) : 0 ≤ g x u u := by
  by_contra hlt
  push Not at hlt
  have hortho : (g x).toBilinForm.iIsOrtho (![T, u] : Fin 2 → TangentSpace I x) := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hu
    · rw [ContinuousLinearMap.toBilinForm_apply, g.apply_comm]; exact hu
    · exact (hij rfl).elim
  have hneg : ∀ i : Fin 2, (g x).toBilinForm (![T, u] i) (![T, u] i) < 0 := by
    intro i; fin_cases i
    · exact hT
    · exact hlt
  have hcard := LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho
    (g x).toBilinForm hortho hneg
  have hsig : sigNeg (g x).toBilinForm.toQuadraticMap = 1 := by
    rw [← ContMDiffNondegenerateMetric.signature_snd g x, hg x]
  rw [Fintype.card_fin, hsig] at hcard
  omega

/-- **Positive definiteness on `T^\perp`.** In a Lorentzian metric of signature `(n, 1)`, the
metric is strictly positive definite on the orthogonal complement of any timelike vector `T`. -/
theorem IsLorentzianMetric.pos_of_ortho_timelike
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g) {x : X} {T u : TangentSpace I x}
    (hT : g x T T < 0) (hu : g x T u = 0) (hu0 : u ≠ 0) : 0 < g x u u := by
  refine lt_of_le_of_ne (hg.nonneg_of_ortho_timelike hT hu) fun hzero ↦ ?_
  have huu : g x u u = 0 := hzero.symm
  have hortho_perp : ∀ w : TangentSpace I x, g x T w = 0 → g x u w = 0 := by
    intro w hw; by_contra huw
    set t : ℝ := -(g x w w + 1) / (2 * g x u w)
    have hperp : g x T (t • u + w) = 0 := by
      simp only [map_add, map_smul, smul_eq_mul, hu, hw, mul_zero, add_zero]
    have hval := hg.nonneg_of_ortho_timelike hT hperp
    have hexpand : g x (t • u + w) (t • u + w) = 2 * t * g x u w + g x w w := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, huu, g.apply_comm x w u]
      ring
    rw [hexpand] at hval
    have hcalc : 2 * t * g x u w + g x w w = -1 := by dsimp only [t]; field_simp [huw]; ring
    linarith
  have hall : ∀ v : TangentSpace I x, (g x).toBilinForm u v = 0 := by
    intro v
    set α : ℝ := g x T v / g x T T
    set w : TangentSpace I x := v - α • T
    have hw : g x T w = 0 := by
      simp only [w, map_sub, map_smul, smul_eq_mul, α]; field_simp [hT.ne]; ring
    have hv : v = α • T + w := by simp [w]
    rw [ContinuousLinearMap.toBilinForm_apply, hv, map_add, map_smul, smul_eq_mul,
      g.apply_comm x u T, hu, hortho_perp w hw, mul_zero, add_zero]
  exact hu0 ((g.nondegenerate x).1 u hall)

/-- Cauchy--Schwarz on `T^\perp` for Lorentzian signature `(n, 1)`. -/
private theorem IsLorentzianMetric.sq_apply_le_mul_of_ortho_timelike
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g) {x : X} {T u z : TangentSpace I x}
    (hT : g x T T < 0) (hu : g x T u = 0) (hz : g x T z = 0) :
    g x u z ^ 2 ≤ g x u u * g x z z := by
  by_cases hu0 : u = 0
  · subst hu0; simp
  have huu : 0 < g x u u := hg.pos_of_ortho_timelike hT hu hu0
  set t : ℝ := -g x u z / g x u u
  have hperp : g x T (t • u + z) = 0 := by
    simp only [map_add, map_smul, smul_eq_mul, hu, hz, mul_zero, add_zero]
  have hnn := hg.nonneg_of_ortho_timelike hT hperp
  have hexpand : g x (t • u + z) (t • u + z) = t ^ 2 * g x u u + 2 * t * g x u z + g x z z := by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, g.apply_comm x z u]; ring
  rw [hexpand] at hnn
  have hcalc : (t ^ 2 * g x u u + 2 * t * g x u z + g x z z) * g x u u =
      g x u u * g x z z - g x u z ^ 2 := by dsimp only [t]; field_simp [huu.ne']; ring
  nlinarith

/-- **Hemichotomy of causal vectors.** Every causal vector is either future-pointing or has
future-pointing negation, exclusively. -/
theorem IsLorentzianMetric.isFutureCausalVector_or_neg
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g) (τ : TimeOrientation g) {x : X} {v : TangentSpace I x}
    (hv : IsCausalVector g x v) :
    (IsFutureCausalVector τ x v ∧ ¬ IsFutureCausalVector τ x (-v)) ∨
      (IsFutureCausalVector τ x (-v) ∧ ¬ IsFutureCausalVector τ x v) := by
  rcases lt_trichotomy (g x (τ x) v) 0 with hlt | heq | hgt
  · have hf : IsFutureCausalVector τ x v := ⟨hv.1, hlt⟩
    exact Or.inl ⟨hf, hf.not_neg⟩
  · exfalso
    have hpos := hg.pos_of_ortho_timelike (τ.timelike x) heq hv.2
    linarith [hv.1]
  · have hf : IsFutureCausalVector τ x (-v) :=
      ⟨by simpa using hv.1, by simp only [map_neg]; linarith⟩
    exact Or.inr ⟨hf, by simpa using hf.not_neg⟩

/-- Orthogonal splitting decomposition of two future-pointing vectors along `τ x`. -/
private theorem IsLorentzianMetric.reverse_cs_decomp
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g) {τ : TimeOrientation g} {x : X}
    {v w : TangentSpace I x} (hv2 : g x (τ x) v < 0) (hw2 : g x (τ x) w < 0) :
    ∃ (a α β p q r : ℝ), 0 < a ∧ 0 < α ∧ 0 < β ∧ 0 ≤ p ∧ 0 ≤ q ∧ r ^ 2 ≤ p * q ∧
      g x v v = -a * α ^ 2 + p ∧ g x w w = -a * β ^ 2 + q ∧ g x v w = -a * α * β + r := by
  set T := τ x
  have hT : g x T T < 0 := τ.timelike x
  set a : ℝ := -g x T T
  set α : ℝ := g x T v / g x T T
  set β : ℝ := g x T w / g x T T
  set u : TangentSpace I x := v - α • T
  set z : TangentSpace I x := w - β • T
  have hu : g x T u = 0 := by
    simp only [u, map_sub, map_smul, smul_eq_mul, α]; field_simp [hT.ne]; ring
  have hz : g x T z = 0 := by
    simp only [z, map_sub, map_smul, smul_eq_mul, β]; field_simp [hT.ne]; ring
  have hv_eq : v = α • T + u := by simp [u]
  have hw_eq : w = β • T + z := by simp [z]
  refine ⟨a, α, β, g x u u, g x z z, g x u z, neg_pos.mpr hT, div_pos_of_neg_of_neg hv2 hT,
    div_pos_of_neg_of_neg hw2 hT, hg.nonneg_of_ortho_timelike hT hu,
    hg.nonneg_of_ortho_timelike hT hz, hg.sq_apply_le_mul_of_ortho_timelike hT hu hz, ?_, ?_, ?_⟩
  · conv_lhs => rw [hv_eq]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu, g.apply_comm x u T, a]
    ring
  · conv_lhs => rw [hw_eq]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hz, g.apply_comm x z T, a]
    ring
  · conv_lhs => rw [hv_eq, hw_eq]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hu, hz, g.apply_comm x u T, a]
    ring

/-- **Reverse Cauchy--Schwarz inequality (non-strict).** In a Lorentzian metric of signature
`(n, 1)`, the metric pairing of any two future-pointing causal vectors is nonpositive. -/
theorem IsLorentzianMetric.apply_nonpos_of_isFutureCausalVector
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g) {τ : TimeOrientation g} {x : X}
    {v w : TangentSpace I x}
    (hv : IsFutureCausalVector τ x v) (hw : IsFutureCausalVector τ x w) :
    g x v w ≤ 0 := by
  obtain ⟨a, α, β, p, q, r, ha, hα, hβ, hp, hq, hcs, hvv, hww, hvw⟩ :=
    hg.reverse_cs_decomp hv.2 hw.2
  have h1 : p ≤ a * α ^ 2 := by linarith [hv.1]
  have h2 : q ≤ a * β ^ 2 := by linarith [hw.1]
  have hprod : r ^ 2 ≤ (a * α * β) ^ 2 := by
    calc r ^ 2 ≤ p * q := hcs
      _ ≤ (a * α ^ 2) * (a * β ^ 2) := mul_le_mul h1 h2 hq (by positivity)
      _ = (a * α * β) ^ 2 := by ring
  have hr : r ≤ a * α * β := by nlinarith [mul_pos (mul_pos ha hα) hβ]
  linarith

/-- **Strict reverse Cauchy--Schwarz inequality.** The metric pairing of a future-pointing
timelike vector with any future-pointing causal vector is strictly negative. -/
theorem IsLorentzianMetric.apply_neg_of_isFutureTimelikeVector
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g) {τ : TimeOrientation g} {x : X}
    {v w : TangentSpace I x}
    (hv : IsFutureTimelikeVector τ x v) (hw : IsFutureCausalVector τ x w) :
    g x v w < 0 := by
  obtain ⟨a, α, β, p, q, r, ha, hα, hβ, hp, -, hcs, hvv, hww, hvw⟩ :=
    hg.reverse_cs_decomp hv.2 hw.2
  have h1 : p < a * α ^ 2 := by linarith [hv.1]
  have h2 : q ≤ a * β ^ 2 := by linarith [hw.1]
  have hprod : r ^ 2 < (a * α * β) ^ 2 := by
    calc r ^ 2 ≤ p * q := hcs
      _ ≤ p * (a * β ^ 2) := mul_le_mul_of_nonneg_left h2 hp
      _ < (a * α ^ 2) * (a * β ^ 2) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = (a * α * β) ^ 2 := by ring
  have hr : r < a * α * β := by nlinarith [mul_pos (mul_pos ha hα) hβ]
  linarith

/-- **Convexity of the future causal cone.** In a Lorentzian metric of signature `(n, 1)`, the sum
of two future-pointing causal vectors is future-pointing causal. -/
theorem IsLorentzianMetric.isFutureCausalVector_add
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g) {τ : TimeOrientation g} {x : X}
    {v w : TangentSpace I x}
    (hv : IsFutureCausalVector τ x v) (hw : IsFutureCausalVector τ x w) :
    IsFutureCausalVector τ x (v + w) := by
  have hvw := hg.apply_nonpos_of_isFutureCausalVector hv hw
  refine ⟨?_, ?_⟩
  · simp only [map_add, add_apply, g.apply_comm x w v]; linarith [hv.1, hw.1]
  · simp only [map_add]; linarith [hv.2, hw.2]

/-- The sum of a future-pointing timelike vector and a future-pointing causal vector is
future-pointing timelike. -/
theorem IsLorentzianMetric.isFutureTimelikeVector_add_left
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (hg : IsLorentzianMetric n g) {τ : TimeOrientation g} {x : X}
    {v w : TangentSpace I x}
    (hv : IsFutureTimelikeVector τ x v) (hw : IsFutureCausalVector τ x w) :
    IsFutureTimelikeVector τ x (v + w) := by
  have hvw := hg.apply_neg_of_isFutureTimelikeVector hv hw
  refine ⟨?_, ?_⟩
  · simp only [map_add, add_apply, g.apply_comm x w v]; linarith [hv.1, hw.1]
  · simp only [map_add]; linarith [hv.2, hw.2]

end LorentzCone

/-! ### 3. Future-Pointing Curves, Causal Preorder, and Global Hyperbolicity -/

/-- A curve `γ : ℝ → X` is **future-pointing causal on `[a, b]`** if there is a finite strict
partition `a = t₀ < t₁ < ... < t_{k+1} = b` such that on every closed subinterval `[tᵢ, tᵢ₊₁]`,
`γ` is smooth and its within-interval velocity is future-pointing causal everywhere there. -/
def IsFutureCausalCurveOn {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (γ : ℝ → X) (a b : ℝ) : Prop :=
  ∃ (k : ℕ) (p : Fin (k + 2) → ℝ),
    p 0 = a ∧ p (Fin.last (k + 1)) = b ∧ (∀ i : Fin (k + 1), p i.castSucc < p i.succ) ∧
      (∀ i : Fin (k + 1), ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc (p i.castSucc) (p i.succ))) ∧
      ∀ i : Fin (k + 1), ∀ t ∈ Icc (p i.castSucc) (p i.succ),
        IsFutureCausalVector τ (γ t) (curveVelocityWithin I γ (Icc (p i.castSucc) (p i.succ)) t)

/-- A curve `γ : ℝ → X` is **future-pointing timelike** if it is globally smooth on `ℝ` and its
velocity at every time `t : ℝ` is future-pointing timelike. -/
def IsFutureTimelikeCurve {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (γ : ℝ → X) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ ∀ t : ℝ, IsFutureTimelikeVector τ (γ t) (curveVelocity I γ t)

theorem isFutureTimelikeCurve_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (γ : ℝ → X) :
    IsFutureTimelikeCurve τ γ ↔
      ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ ∀ t : ℝ, IsFutureTimelikeVector τ (γ t) (curveVelocity I γ t) :=
  Iff.rfl

@[simp, grind =]
theorem isFutureTimelikeCurve_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (γ : ℝ → X) :
    IsFutureTimelikeCurve τ γ ↔
      ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ ∀ t : ℝ, IsFutureTimelikeVector τ (γ t) (curveVelocity I γ t) :=
  Iff.rfl

/-- A smooth curve on `[a, b]` (`a < b`) whose within-interval velocity is everywhere
future-pointing causal is a one-piece future-pointing causal curve on `[a, b]`. -/
theorem IsFutureCausalCurveOn.of_contMDiffOn
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (hab : a < b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc a b))
    (hvel : ∀ t ∈ Icc a b, IsFutureCausalVector τ (γ t) (curveVelocityWithin I γ (Icc a b) t)) :
    IsFutureCausalCurveOn τ γ a b :=
  ⟨0, ![a, b], rfl, rfl, Fin.forall_fin_one.2 (by simpa), Fin.forall_fin_one.2 (by simpa),
    Fin.forall_fin_one.2 fun t ht ↦ hvel t ht⟩

/-- A globally smooth future-pointing timelike curve is future-pointing causal on every
nondegenerate compact interval `[a, b]`. -/
theorem IsFutureTimelikeCurve.isFutureCausalCurveOn
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} (hγ : IsFutureTimelikeCurve τ γ) {a b : ℝ} (hab : a < b) :
    IsFutureCausalCurveOn τ γ a b := by
  refine .of_contMDiffOn hab hγ.1.contMDiffOn fun t ht ↦ ?_
  have hvel : curveVelocityWithin I γ (Icc a b) t = curveVelocity I γ t := by
    rw [← curveVelocityWithin_univ]
    exact curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hab t ht)
      (hγ.1.mdifferentiable (by simp) t).mdifferentiableWithinAt
  rw [hvel]
  exact (hγ.2 t).isFutureCausalVector

theorem IsFutureCausalCurveOn.isPiecewiseContMDiffOn
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} (h : IsFutureCausalCurveOn τ γ a b) :
    IsPiecewiseContMDiffOn I ∞ γ a b := by
  obtain ⟨k, p, hpa, hpb, hp, hsm, -⟩ := h
  exact IsPiecewiseContMDiffOn.of_partition p hpa hpb hp hsm

/-- Induction over the smooth future-pointing pieces of a future-pointing causal curve. -/
@[elab_as_elim]
theorem IsFutureCausalCurveOn.induction_on
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b : ℝ} {P : ℝ → ℝ → Prop}
    (h : IsFutureCausalCurveOn τ γ a b)
    (single : ∀ u v, u < v → ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc u v) →
      (∀ t ∈ Icc u v, IsFutureCausalVector τ (γ t) (curveVelocityWithin I γ (Icc u v) t)) →
      P u v)
    (join : ∀ u v w, u < v → v < w → P u v → P v w → P u w) : P a b := by
  obtain ⟨k, p, rfl, rfl, hp, hsm, hvel⟩ := h
  induction k with
  | zero => exact single _ _ (hp 0) (hsm 0) (hvel 0)
  | succ k ih =>
    rw [← Fin.succ_last]
    refine join _ (p (Fin.last (k + 1)).castSucc) _
      (Fin.strictMono_iff_lt_succ.mpr hp (Fin.castSucc_pos Fin.last_pos'))
      (hp (Fin.last (k + 1))) ?_
      (single _ _ (hp (Fin.last (k + 1))) (hsm (Fin.last (k + 1))) (hvel (Fin.last (k + 1))))
    exact ih (fun i ↦ p i.castSucc)
      (fun i ↦ by simpa only [Fin.succ_castSucc] using hp i.castSucc)
      (fun i ↦ by simpa only [Fin.succ_castSucc] using hsm i.castSucc)
      (fun i ↦ by simpa only [Fin.succ_castSucc] using hvel i.castSucc)

theorem IsFutureCausalCurveOn.lt {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (h : IsFutureCausalCurveOn τ γ a b) : a < b := h.isPiecewiseContMDiffOn.lt

theorem IsFutureCausalCurveOn.continuousOn {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {γ : ℝ → X} {a b : ℝ}
    (h : IsFutureCausalCurveOn τ γ a b) : ContinuousOn γ (Icc a b) :=
  h.isPiecewiseContMDiffOn.continuousOn

theorem IsFutureCausalCurveOn.trans_contMDiffOn
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b c : ℝ} (h : IsFutureCausalCurveOn τ γ a b) (hbc : b < c)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc b c))
    (hvel : ∀ t ∈ Icc b c, IsFutureCausalVector τ (γ t) (curveVelocityWithin I γ (Icc b c) t)) :
    IsFutureCausalCurveOn τ γ a c := by
  obtain ⟨k, p, hpa, hpb, hp, hpieces, hvels⟩ := h
  refine ⟨k + 1, Fin.snoc p c, ?_, Fin.snoc_last _ _, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using hpa
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hpb] using hbc
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hp j
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hpb] using hsm
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hpieces j
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa only [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hpb] using hvel
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc] using hvels j

theorem IsFutureCausalCurveOn.trans {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {γ : ℝ → X} {a b c : ℝ}
    (h : IsFutureCausalCurveOn τ γ a b) (h' : IsFutureCausalCurveOn τ γ b c) :
    IsFutureCausalCurveOn τ γ a c :=
  h'.induction_on
    (P := fun u v ↦ IsFutureCausalCurveOn τ γ a u → IsFutureCausalCurveOn τ γ a v)
    (fun _ _ huv hsm hvel h ↦ h.trans_contMDiffOn huv hsm hvel)
    (fun _ _ _ _ _ ih₁ ih₂ h ↦ ih₂ (ih₁ h)) h

theorem IsFutureCausalCurveOn.mono {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {γ : ℝ → X} {a b s t : ℝ}
    (h : IsFutureCausalCurveOn τ γ a b) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) :
    IsFutureCausalCurveOn τ γ s t :=
  h.induction_on
    (P := fun u v ↦ ∀ s t, u ≤ s → s < t → t ≤ v → IsFutureCausalCurveOn τ γ s t)
    (fun u v _ hsm hvel s t hus hst htv ↦
      .of_contMDiffOn hst (hsm.mono (Icc_subset_Icc hus htv)) fun r hr ↦ by
        rw [curveVelocityWithin_subset (Icc_subset_Icc hus htv) (uniqueDiffOn_Icc hst r hr)
          (hsm.mdifferentiableOn (by simp) r (Icc_subset_Icc hus htv hr))]
        exact hvel r (Icc_subset_Icc hus htv hr))
    (fun _ v _ _ _ ih₁ ih₂ s t hus hst htw ↦ by
      rcases le_or_gt t v with htv | hvt
      · exact ih₁ s t hus hst htv
      rcases le_or_gt v s with hvs | hsv
      · exact ih₂ s t hvs hst htw
      · exact (ih₁ s v hus hsv le_rfl).trans (ih₂ v t le_rfl hvt htw))
    s t has hst htb

theorem IsFutureCausalCurveOn.congr {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {γ δ : ℝ → X} {a b : ℝ}
    (h : IsFutureCausalCurveOn τ γ a b) (he : EqOn δ γ (Icc a b)) :
    IsFutureCausalCurveOn τ δ a b :=
  h.induction_on
    (P := fun u v ↦ EqOn δ γ (Icc u v) → IsFutureCausalCurveOn τ δ u v)
    (fun u v huv hsm hvel he ↦
      .of_contMDiffOn huv (hsm.congr fun _ ht ↦ he ht) fun r hr ↦ by
        have hlift : curveVelocityLiftWithin I δ (Icc u v) r =
            curveVelocityLiftWithin I γ (Icc u v) r :=
          Filter.EventuallyEq.curveVelocityLiftWithin_eq
            (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ he ht) (he hr)
        have h2 : HEq (curveVelocityWithin I δ (Icc u v) r)
            (curveVelocityWithin I γ (Icc u v) r) := by
          rw [← curveVelocityLiftWithin_snd, ← curveVelocityLiftWithin_snd, hlift]; rfl
        have hval : δ r = γ r := he hr
        have hv' : ∀ (y : X) (hy : δ r = y) (w : TangentSpace I y),
            HEq (curveVelocityWithin I δ (Icc u v) r) w →
            IsFutureCausalVector τ y w →
            IsFutureCausalVector τ (δ r) (curveVelocityWithin I δ (Icc u v) r) := by
          rintro _ rfl w hw hfc; rwa [eq_of_heq hw]
        exact hv' (γ r) hval (curveVelocityWithin I γ (Icc u v) r) h2 (hvel r hr))
    (fun _ _ _ huv hvw ih₁ ih₂ he ↦
      (ih₁ (he.mono (Icc_subset_Icc le_rfl hvw.le))).trans
        (ih₂ (he.mono (Icc_subset_Icc huv.le le_rfl)))) he

theorem IsFutureCausalCurveOn.comp_add_const
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ : ℝ → X} {a b c : ℝ} (h : IsFutureCausalCurveOn τ γ a b) :
    IsFutureCausalCurveOn τ (fun t ↦ γ (t + c)) (a - c) (b - c) :=
  h.induction_on
    (P := fun u v ↦ IsFutureCausalCurveOn τ (fun t ↦ γ (t + c)) (u - c) (v - c))
    (fun u v huv hsm hvel ↦ by
      have huv' : u - c < v - c := sub_lt_sub_right huv c
      have hmaps : MapsTo (fun t : ℝ ↦ t + c) (Icc (u - c) (v - c)) (Icc u v) := fun t ht ↦
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine .of_contMDiffOn huv'
        (hsm.comp (contDiff_id.add contDiff_const).contMDiff.contMDiffOn hmaps) fun t ht ↦ ?_
      have hvc := curveVelocityWithin_comp (I := I) (γ := γ) (φ := fun t : ℝ ↦ t + c)
        (s := Icc u v) (u := Icc (u - c) (v - c)) (t := t) (c := (1 : ℝ))
        ((hasDerivAt_id t).add_const c).hasDerivWithinAt hmaps
        (hsm.mdifferentiableOn (by simp) _ (hmaps ht)) (uniqueDiffOn_Icc huv' t ht)
      rw [one_smul] at hvc
      change IsFutureCausalVector τ (γ (t + c))
        (curveVelocityWithin I (γ ∘ fun t : ℝ ↦ t + c) (Icc (u - c) (v - c)) t)
      rw [hvc]
      exact hvel (t + c) (hmaps ht))
    (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₁.trans ih₂)

/-- The **causal relation** `CausalLe τ x y` holds if either `x = y` or there exists a
future-pointing causal curve on some `[a, b]` from `x` to `y`. -/
def CausalLe {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x y : X) : Prop :=
  x = y ∨ ∃ (γ : ℝ → X) (a b : ℝ), IsFutureCausalCurveOn τ γ a b ∧ γ a = x ∧ γ b = y

theorem causalLe_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x y : X) :
    CausalLe τ x y ↔
      x = y ∨ ∃ (γ : ℝ → X) (a b : ℝ), IsFutureCausalCurveOn τ γ a b ∧ γ a = x ∧ γ b = y :=
  Iff.rfl

@[simp, grind =]
theorem causalLe_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x y : X) :
    CausalLe τ x y ↔
      x = y ∨ ∃ (γ : ℝ → X) (a b : ℝ), IsFutureCausalCurveOn τ γ a b ∧ γ a = x ∧ γ b = y :=
  Iff.rfl

theorem CausalLe.refl {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x : X) : CausalLe τ x x := Or.inl rfl

/-- Concatenating two future-pointing causal curves meeting at a common endpoint produces a
future-pointing causal curve between their outer endpoints. -/
theorem exists_isFutureCausalCurveOn_concat
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {γ₁ γ₂ : ℝ → X} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : IsFutureCausalCurveOn τ γ₁ a₁ b₁) (h₂ : IsFutureCausalCurveOn τ γ₂ a₂ b₂)
    (hjoin : γ₁ b₁ = γ₂ a₂) :
    ∃ (γ : ℝ → X) (a b : ℝ), IsFutureCausalCurveOn τ γ a b ∧ γ a = γ₁ a₁ ∧ γ b = γ₂ b₂ := by
  classical
  set shift : ℝ := a₂ - b₁
  set γ₂' : ℝ → X := fun t ↦ γ₂ (t + shift)
  have h₂' : IsFutureCausalCurveOn τ γ₂' b₁ (b₂ - shift) := by
    have htmp := h₂.comp_add_const (c := shift)
    have hleft : a₂ - shift = b₁ := by dsimp only [shift]; ring
    rwa [hleft] at htmp
  set γ : ℝ → X := fun t ↦ if t ≤ b₁ then γ₁ t else γ₂' t
  have hγ₁ : EqOn γ γ₁ (Icc a₁ b₁) := fun t ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim
  have hγ₂ : EqOn γ γ₂' (Icc b₁ (b₂ - shift)) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp only [γ, le_rfl, ↓reduceIte, γ₂', shift, add_sub_cancel]; exact hjoin
    · exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hlt h).elim
  refine ⟨γ, a₁, b₂ - shift, (h₁.congr hγ₁).trans (h₂'.congr hγ₂), ?_, ?_⟩
  · exact hγ₁ (left_mem_Icc.mpr h₁.lt.le)
  · simpa only [γ₂', shift, sub_add_cancel] using hγ₂ (right_mem_Icc.mpr h₂'.lt.le)

theorem CausalLe.trans {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ : TimeOrientation g} {x y z : X}
    (hxy : CausalLe τ x y) (hyz : CausalLe τ y z) : CausalLe τ x z := by
  rcases hxy with rfl | ⟨γ₁, a₁, b₁, h₁, rfl, h₁b⟩
  · exact hyz
  rcases hyz with rfl | ⟨γ₂, a₂, b₂, h₂, h₂a, rfl⟩
  · exact Or.inr ⟨γ₁, a₁, b₁, h₁, rfl, h₁b⟩
  obtain ⟨γ, a, b, hγ, ha, hb⟩ := exists_isFutureCausalCurveOn_concat h₁ h₂ (h₁b.trans h₂a.symm)
  exact Or.inr ⟨γ, a, b, hγ, ha, hb⟩

/-- A spacetime `(X, g, τ)` is **causal** if the causal preorder `CausalLe τ` is antisymmetric. -/
def IsCausalSpacetime {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) : Prop :=
  ∀ x y : X, CausalLe τ x y → CausalLe τ y x → x = y

theorem isCausalSpacetime_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) :
    IsCausalSpacetime τ ↔ ∀ x y : X, CausalLe τ x y → CausalLe τ y x → x = y := Iff.rfl

@[simp, grind =]
theorem isCausalSpacetime_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) :
    IsCausalSpacetime τ ↔ ∀ x y : X, CausalLe τ x y → CausalLe τ y x → x = y := Iff.rfl

/-- **Causality criterion.** A spacetime is causal if and only if it admits no closed
future-pointing causal curve. -/
theorem isCausalSpacetime_iff_no_closed_futureCausalCurve
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ : TimeOrientation g) :
    IsCausalSpacetime τ ↔
      ∀ (γ : ℝ → X) (a b : ℝ), IsFutureCausalCurveOn τ γ a b → γ a ≠ γ b := by
  constructor
  · intro hc γ a b hγ hab
    obtain ⟨k, p, hpa, hpb, hp, hsm, hvel⟩ := hγ
    have hp01 : p 0 < p (0 : Fin (k + 1)).succ := hp 0
    have hp1b : p (0 : Fin (k + 1)).succ ≤ b := by
      rw [← hpb]; exact (Fin.strictMono_iff_lt_succ.mpr hp).monotone (Fin.le_last _)
    have hγfull : IsFutureCausalCurveOn τ γ a b := ⟨k, p, hpa, hpb, hp, hsm, hvel⟩
    have hconst : EqOn γ (fun _ ↦ γ a) (Icc (p 0) (p (0 : Fin (k + 1)).succ)) := by
      intro t ht
      have h1 : CausalLe τ (γ a) (γ t) := by
        rcases ht.1.eq_or_lt with rfl | hlt
        · rw [hpa]; exact .refl τ _
        · exact Or.inr ⟨γ, a, t, hγfull.mono le_rfl (hpa ▸ hlt) (ht.2.trans hp1b), rfl, rfl⟩
      have h2 : CausalLe τ (γ t) (γ a) := by
        rcases (ht.2.trans hp1b).eq_or_lt with htb | hlt
        · rw [htb, hab]; exact .refl τ _
        · exact Or.inr ⟨γ, t, b, hγfull.mono (hpa ▸ ht.1) hlt le_rfl, rfl, hab.symm⟩
      exact (hc (γ a) (γ t) h1 h2).symm
    have hlift : curveVelocityLiftWithin I γ (Icc (p 0) (p (0 : Fin (k + 1)).succ)) (p 0) =
        curveVelocityLiftWithin I (fun _ ↦ γ (p 0)) (Icc (p 0) (p (0 : Fin (k + 1)).succ)) (p 0) :=
      Filter.EventuallyEq.curveVelocityLiftWithin_eq
        (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ by rw [hconst ht, hpa]) rfl
    have hzero : curveVelocityWithin I γ (Icc (p 0) (p (0 : Fin (k + 1)).succ)) (p 0) = 0 := by
      have hheq : HEq (curveVelocityWithin I γ (Icc (p 0) (p (0 : Fin (k + 1)).succ)) (p 0))
          (0 : TangentSpace I (γ (p 0))) := by
        rw [← curveVelocityWithin_const (I := I) (s := Icc (p 0) (p (0 : Fin (k + 1)).succ))
          (t := p 0) (γ (p 0)), ← curveVelocityLiftWithin_snd, ← curveVelocityLiftWithin_snd, hlift]
        rfl
      exact eq_of_heq hheq
    exact (hvel 0 (p 0) (left_mem_Icc.mpr hp01.le)).ne_zero hzero
  · intro hno x y hxy hyx
    rcases hxy with rfl | ⟨γ₁, a₁, b₁, h₁, rfl, h₁b⟩
    · rfl
    rcases hyx with rfl | ⟨γ₂, a₂, b₂, h₂, h₂a, h₂b⟩
    · rfl
    obtain ⟨γ, a, b, hγ, ha, hb⟩ :=
      exists_isFutureCausalCurveOn_concat h₁ h₂ (h₁b.trans h₂a.symm)
    exact (hno γ a b hγ (ha.trans (hb.trans h₂b).symm)).elim

/-- The **causal segment** `I_{x, y} = {z | x ≤_τ z ∧ z ≤_τ y}`. -/
def causalSegment {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x y : X) : Set X := {z : X | CausalLe τ x z ∧ CausalLe τ z y}

theorem causalSegment_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x y : X) :
    causalSegment τ x y = {z : X | CausalLe τ x z ∧ CausalLe τ z y} := by
  rfl

@[simp, grind =]
theorem mem_causalSegment_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (x y z : X) :
    z ∈ causalSegment τ x y ↔ CausalLe τ x z ∧ CausalLe τ z y := Iff.rfl

/-- A spacetime `(X, g, τ)` is **globally hyperbolic** (of spatial dimension `n`) if `g` is a
Lorentzian metric of signature `(n, 1)`, `(X, g, τ)` is causal, and every causal segment
`causalSegment τ x y` is compact. -/
def IsGloballyHyperbolic (n : ℕ) (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : TimeOrientation g) : Prop :=
  IsLorentzianMetric n g ∧ IsCausalSpacetime τ ∧ ∀ x y : X, IsCompact (causalSegment τ x y)

theorem isGloballyHyperbolic_def (n : ℕ) (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : TimeOrientation g) :
    IsGloballyHyperbolic n g τ ↔
      IsLorentzianMetric n g ∧ IsCausalSpacetime τ ∧ ∀ x y : X, IsCompact (causalSegment τ x y) :=
  Iff.rfl

@[simp, grind =]
theorem isGloballyHyperbolic_iff (n : ℕ) (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : TimeOrientation g) :
    IsGloballyHyperbolic n g τ ↔
      IsLorentzianMetric n g ∧ IsCausalSpacetime τ ∧ ∀ x y : X, IsCompact (causalSegment τ x y) :=
  Iff.rfl

/-! ### 4. Inextendible Curves, Cauchy Surfaces, Spacelike Embeddings, and Splittings -/

/-- An **inextendible (endless) future-pointing causal curve** is a curve `γ : ℝ → X` that is
future-pointing causal on every compact interval `[a, b]` (`a < b`) and has no limit in `X` as
`t → +∞` or as `t → -∞`. -/
def IsInextendibleFutureCausalCurve {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (γ : ℝ → X) : Prop :=
  (∀ a b : ℝ, a < b → IsFutureCausalCurveOn τ γ a b) ∧
    (¬ ∃ p : X, Tendsto γ atTop (𝓝 p)) ∧ (¬ ∃ q : X, Tendsto γ atBot (𝓝 q))

theorem isInextendibleFutureCausalCurve_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (γ : ℝ → X) :
    IsInextendibleFutureCausalCurve τ γ ↔
      (∀ a b : ℝ, a < b → IsFutureCausalCurveOn τ γ a b) ∧
        (¬ ∃ p : X, Tendsto γ atTop (𝓝 p)) ∧ (¬ ∃ q : X, Tendsto γ atBot (𝓝 q)) := Iff.rfl

@[simp, grind =]
theorem isInextendibleFutureCausalCurve_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (γ : ℝ → X) :
    IsInextendibleFutureCausalCurve τ γ ↔
      (∀ a b : ℝ, a < b → IsFutureCausalCurveOn τ γ a b) ∧
        (¬ ∃ p : X, Tendsto γ atTop (𝓝 p)) ∧ (¬ ∃ q : X, Tendsto γ atBot (𝓝 q)) := Iff.rfl

/-- In a causal spacetime, every inextendible future-pointing causal curve is injective. -/
theorem IsInextendibleFutureCausalCurve.injective
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (hc : IsCausalSpacetime τ) {γ : ℝ → X} (hγ : IsInextendibleFutureCausalCurve τ γ) :
    Function.Injective γ := by
  intro s t hst
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · exact ((isCausalSpacetime_iff_no_closed_futureCausalCurve τ).mp hc γ s t (hγ.1 s t hlt)
      hst).elim
  · rfl
  · exact ((isCausalSpacetime_iff_no_closed_futureCausalCurve τ).mp hc γ t s (hγ.1 t s hgt)
      hst.symm).elim

/-- A subset `S ⊆ X` is a **Cauchy surface** if every inextendible future-pointing causal curve
meets `S` at a unique parameter value. -/
def IsCauchySurface {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (S : Set X) : Prop :=
  ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ → ∃! t : ℝ, γ t ∈ S

theorem isCauchySurface_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (S : Set X) :
    IsCauchySurface τ S ↔
      ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ → ∃! t : ℝ, γ t ∈ S := Iff.rfl

@[simp, grind =]
theorem isCauchySurface_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ : TimeOrientation g) (S : Set X) :
    IsCauchySurface τ S ↔
      ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ → ∃! t : ℝ, γ t ∈ S := Iff.rfl

/-- In a causal spacetime, a subset `S` is a Cauchy surface if and only if every inextendible
future-pointing causal curve meets `S` in a unique point of `X`. -/
theorem isCauchySurface_iff_existsUnique_mem_range
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    (hc : IsCausalSpacetime τ) (S : Set X) :
    IsCauchySurface τ S ↔
      ∀ γ : ℝ → X, IsInextendibleFutureCausalCurve τ γ → ∃! p : X, p ∈ S ∧ p ∈ range γ := by
  constructor
  · intro hS γ hγ
    obtain ⟨t, ht, huniq⟩ := hS γ hγ
    refine ⟨γ t, ⟨ht, ⟨t, rfl⟩⟩, ?_⟩
    rintro p ⟨hpS, s, rfl⟩; rw [huniq s hpS]
  · intro hS γ hγ
    have hinj := hγ.injective hc
    obtain ⟨p, ⟨hpS, t, rfl⟩, huniq⟩ := hS γ hγ
    exact ⟨t, hpS, fun s hs ↦ hinj (huniq (γ s) ⟨hs, ⟨s, rfl⟩⟩)⟩

/-- A map `f : M → X` from a smooth manifold `M` is a **smooth spacelike embedding** if `f` is
smooth, is a topological embedding, and maps every nonzero tangent vector to a spacelike vector
for `g`. -/
def IsSpacelikeEmbedding (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
    (f : M → X) : Prop :=
  ContMDiff J I ∞ f ∧ Topology.IsEmbedding f ∧
    ∀ (x : M) (v : TangentSpace J x), v ≠ 0 → 0 < g (f x) (mfderiv J I f x v) (mfderiv J I f x v)

theorem isSpacelikeEmbedding_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {M : Type*} [TopologicalSpace M] [ChartedSpace G M] (f : M → X) :
    IsSpacelikeEmbedding g (J := J) f ↔
      ContMDiff J I ∞ f ∧ Topology.IsEmbedding f ∧
        ∀ (x : M) (v : TangentSpace J x), v ≠ 0 →
          0 < g (f x) (mfderiv J I f x v) (mfderiv J I f x v) := Iff.rfl

@[simp, grind =]
theorem isSpacelikeEmbedding_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {M : Type*} [TopologicalSpace M] [ChartedSpace G M] (f : M → X) :
    IsSpacelikeEmbedding g (J := J) f ↔
      ContMDiff J I ∞ f ∧ Topology.IsEmbedding f ∧
        ∀ (x : M) (v : TangentSpace J x), v ≠ 0 →
          0 < g (f x) (mfderiv J I f x v) (mfderiv J I f x v) := Iff.rfl

/-- A smooth diffeomorphism `h : (M × ℝ) ≃ₘ^∞ X` is a **smooth spacetime splitting** of
`(X, g, τ)` if every horizontal slice `M × {t}` is a smooth spacelike Cauchy surface and every
vertical curve `t ↦ h (x, t)` is a future-pointing timelike curve. -/
def IsSmoothSpacetimeSplitting (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : TimeOrientation g)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
    (h : (M × ℝ) ≃ₘ^∞⟮J.prod 𝓘(ℝ, ℝ), I⟯ X) : Prop :=
  (∀ t : ℝ, IsSpacelikeEmbedding g (J := J) (fun x : M ↦ h (x, t)) ∧
    IsCauchySurface τ (range fun x : M ↦ h (x, t))) ∧
    ∀ x : M, IsFutureTimelikeCurve τ (fun t : ℝ ↦ h (x, t))

theorem isSmoothSpacetimeSplitting_def (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : TimeOrientation g)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
    (h : (M × ℝ) ≃ₘ^∞⟮J.prod 𝓘(ℝ, ℝ), I⟯ X) :
    IsSmoothSpacetimeSplitting g τ h ↔
      (∀ t : ℝ, IsSpacelikeEmbedding g (J := J) (fun x : M ↦ h (x, t)) ∧
        IsCauchySurface τ (range fun x : M ↦ h (x, t))) ∧
        ∀ x : M, IsFutureTimelikeCurve τ (fun t : ℝ ↦ h (x, t)) := Iff.rfl

@[simp, grind =]
theorem isSmoothSpacetimeSplitting_iff (g : ContMDiffNondegenerateMetric (I := I) (M := X))
    (τ : TimeOrientation g) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {M : Type*} [TopologicalSpace M] [ChartedSpace G M]
    (h : (M × ℝ) ≃ₘ^∞⟮J.prod 𝓘(ℝ, ℝ), I⟯ X) :
    IsSmoothSpacetimeSplitting g τ h ↔
      (∀ t : ℝ, IsSpacelikeEmbedding g (J := J) (fun x : M ↦ h (x, t)) ∧
        IsCauchySurface τ (range fun x : M ↦ h (x, t))) ∧
        ∀ x : M, IsFutureTimelikeCurve τ (fun t : ℝ ↦ h (x, t)) := Iff.rfl

/-- An `(n + 1)`-dimensional spacetime `(X, g, τ)` **has a smooth spacetime splitting** if there
exist a Hausdorff second-countable smooth `n`-manifold `M` and a smooth diffeomorphism
`h : (M × ℝ) ≃ₘ^∞ X` satisfying `IsSmoothSpacetimeSplitting g τ h`. -/
def HasSmoothSpacetimeSplitting (n : ℕ) {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Y] [IsManifold (𝓡 (n + 1)) ∞ Y]
    (g : ContMDiffNondegenerateMetric (I := 𝓡 (n + 1)) (M := Y)) (τ : TimeOrientation g) : Prop :=
  ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M)
    (h : (M × ℝ) ≃ₘ^∞⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ Y), IsSmoothSpacetimeSplitting g τ h

/-- Characterization of `HasSmoothSpacetimeSplitting`. -/
theorem hasSmoothSpacetimeSplitting_iff (n : ℕ) {Y : Type u} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Y] [IsManifold (𝓡 (n + 1)) ∞ Y]
    (g : ContMDiffNondegenerateMetric (I := 𝓡 (n + 1)) (M := Y)) (τ : TimeOrientation g) :
    HasSmoothSpacetimeSplitting n g τ ↔
      ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
        (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M)
        (h : (M × ℝ) ≃ₘ^∞⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ Y),
        IsSmoothSpacetimeSplitting g τ h := Iff.rfl

/-- The Bernal--Sánchez smooth splitting statement in spatial dimension `n`: every connected
Hausdorff second-countable smooth `(n + 1)`-manifold equipped with a globally hyperbolic
Lorentzian metric and time orientation admits a smooth spacetime splitting. -/
def GloballyHyperbolicSplitting (n : ℕ) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Y] [IsManifold (𝓡 (n + 1)) ∞ Y]
    (g : ContMDiffNondegenerateMetric (I := 𝓡 (n + 1)) (M := Y)) (τ : TimeOrientation g),
    IsGloballyHyperbolic n g τ → HasSmoothSpacetimeSplitting n g τ

/-- Characterization of `GloballyHyperbolicSplitting`. -/
theorem globallyHyperbolicSplitting_iff (n : ℕ) :
    GloballyHyperbolicSplitting.{u} n ↔
      ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
        [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Y]
        [IsManifold (𝓡 (n + 1)) ∞ Y]
        (g : ContMDiffNondegenerateMetric (I := 𝓡 (n + 1)) (M := Y)) (τ : TimeOrientation g),
        IsGloballyHyperbolic n g τ → HasSmoothSpacetimeSplitting n g τ := Iff.rfl

/-- Eliminator for `GloballyHyperbolicSplitting`. -/
theorem GloballyHyperbolicSplitting.hasSmoothSpacetimeSplitting {n : ℕ}
    (hSplit : GloballyHyperbolicSplitting.{u} n)
    {Y : Type u} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) Y] [IsManifold (𝓡 (n + 1)) ∞ Y]
    {g : ContMDiffNondegenerateMetric (I := 𝓡 (n + 1)) (M := Y)} {τ : TimeOrientation g}
    (hgh : IsGloballyHyperbolic n g τ) : HasSmoothSpacetimeSplitting n g τ := hSplit Y g τ hgh

/-- **Uniqueness of smooth spacelike Cauchy surfaces.** Given a smooth spacetime splitting
`h : (M × ℝ) ≃ₘ^∞ X` and any smooth spacelike embedding `ι : S → X` from a smooth boundaryless
manifold `S` of the same finite dimension whose image is a Cauchy surface, the projection
`Prod.fst ∘ h.symm ∘ ι` is a smooth diffeomorphism `S ≃ₘ^∞ M`. -/
theorem diffeomorph_of_isCauchySurface_of_splitting
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ : TimeOrientation g}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M]
    {h : (M × ℝ) ≃ₘ^∞⟮J.prod 𝓘(ℝ, ℝ), I⟯ X} (hh : IsSmoothSpacetimeSplitting g τ h)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'} [J'.Boundaryless]
    {S : Type*} [TopologicalSpace S] [ChartedSpace G' S] [IsManifold J' ∞ S]
    (hdim : Module.finrank ℝ F' = Module.finrank ℝ F)
    {ι : S → X} (hι : IsSpacelikeEmbedding g (J := J') ι)
    (hCauchy : IsCauchySurface τ (range ι)) :
    Nonempty (S ≃ₘ^∞⟮J', J⟯ M) := by
  let proj : S → M := fun s ↦ (h.symm (ι s)).1
  have hproj_smooth : ContMDiff J' J ∞ proj :=
    contMDiff_fst.comp (h.symm.contMDiff.comp hι.1)
  have hvert_inext (x : M) : IsInextendibleFutureCausalCurve τ (fun t : ℝ ↦ h (x, t)) := by
    refine ⟨fun a b hab ↦ (hh.2 x).isFutureCausalCurveOn hab, ?_, ?_⟩
    · rintro ⟨p, hp⟩
      have htend : Tendsto (fun t : ℝ ↦ (h.symm (h (x, t))).2) atTop (𝓝 (h.symm p).2) :=
        ((continuous_snd.comp h.symm.continuous).tendsto p).comp hp
      simp only [Diffeomorph.symm_apply_apply] at htend
      exact not_tendsto_nhds_of_tendsto_atTop tendsto_id (h.symm p).2 htend
    · rintro ⟨q, hq⟩
      have htend : Tendsto (fun t : ℝ ↦ (h.symm (h (x, t))).2) atBot (𝓝 (h.symm q).2) :=
        ((continuous_snd.comp h.symm.continuous).tendsto q).comp hq
      simp only [Diffeomorph.symm_apply_apply] at htend
      exact not_tendsto_nhds_of_tendsto_atBot tendsto_id (h.symm q).2 htend
  have hproj_bij : Function.Bijective proj := by
    refine ⟨?_, ?_⟩
    · intro s₁ s₂ h12
      set x := proj s₁
      set t₁ := (h.symm (ι s₁)).2
      set t₂ := (h.symm (ι s₂)).2
      have hmem₁ : h (x, t₁) ∈ range ι := ⟨s₁, by
        change ι s₁ = h ((h.symm (ι s₁)).1, (h.symm (ι s₁)).2)
        rw [Prod.mk.eta, h.apply_symm_apply]⟩
      have hmem₂ : h (x, t₂) ∈ range ι := ⟨s₂, by
        change ι s₂ = h (x, (h.symm (ι s₂)).2)
        have hx : x = (h.symm (ι s₂)).1 := h12
        rw [hx, Prod.mk.eta, h.apply_symm_apply]⟩
      obtain ⟨t₀, -, huniq⟩ := hCauchy (fun t : ℝ ↦ h (x, t)) (hvert_inext x)
      have ht12 : t₁ = t₂ := (huniq t₁ hmem₁).trans (huniq t₂ hmem₂).symm
      exact hι.2.1.injective (h.symm.injective (Prod.ext h12 ht12))
    · intro x
      obtain ⟨t, ⟨s, hs⟩, -⟩ := hCauchy (fun t : ℝ ↦ h (x, t)) (hvert_inext x)
      exact ⟨s, by change (h.symm (ι s)).1 = x; rw [hs, h.symm_apply_apply]⟩
  have hproj_local : IsLocalDiffeomorph J' J ∞ proj := by
    intro s
    refine TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv
      (s := univ) hproj_smooth.contMDiffOn isOpen_univ (mem_univ s)
      BoundarylessManifold.isInteriorPoint (by simp) ?_ hdim
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    set p : M × ℝ := h.symm (ι s)
    have hψ : MDifferentiableAt J' (J.prod 𝓘(ℝ, ℝ)) (h.symm ∘ ι) s :=
      (h.symm.contMDiff.comp hι.1).mdifferentiable (by simp) s
    set w : TangentSpace (J.prod 𝓘(ℝ, ℝ)) p := mfderiv J' (J.prod 𝓘(ℝ, ℝ)) (h.symm ∘ ι) s v
    have hw1 : (tangentSpaceProdEquiv p w).1 = 0 := by
      have hfst : mfderiv J' J proj s v = (tangentSpaceProdEquiv p w).1 := by
        have hcomp := mfderiv_comp_apply (I := J') (I' := J.prod 𝓘(ℝ, ℝ)) (I'' := J) s
          (hasMFDerivAt_fst p).mdifferentiableAt hψ v
        change mfderiv J' J (Prod.fst ∘ (h.symm ∘ ι)) s v = _
        rw [hcomp]
        change mfderiv (J.prod 𝓘(ℝ, ℝ)) J Prod.fst p w = _
        rw [(hasMFDerivAt_fst p).mfderiv, tangentSpaceProdEquiv_apply]
        rfl
      rw [← hfst]; exact hv
    set c : ℝ := (tangentSpaceProdEquiv p w).2
    have hιv : HEq (mfderiv J' I ι s v)
        (c • curveVelocity I (fun t : ℝ ↦ h (p.1, t)) p.2) := by
      have hcomp_id : h ∘ (h.symm ∘ ι) = ι := funext fun y ↦ h.apply_symm_apply (ι y)
      have h1 : HEq (mfderiv J' I ι s v) (mfderiv (J.prod 𝓘(ℝ, ℝ)) I h p w) := by
        have h2 := mfderiv_comp_apply (I := J') (I' := J.prod 𝓘(ℝ, ℝ)) (I'' := I) s
          (h.contMDiff.mdifferentiable (by simp) p) hψ v
        have h3 : mfderiv J' I ι s v = mfderiv J' I (h ∘ (h.symm ∘ ι)) s v := by
          rw [hcomp_id]
        exact heq_of_eq (h3.trans h2)
      have hvert_vel : HEq (curveVelocity I (fun t : ℝ ↦ h (p.1, t)) p.2)
          (mfderiv (J.prod 𝓘(ℝ, ℝ)) I h p ((tangentSpaceProdEquiv (I := J) (J := 𝓘(ℝ, ℝ)) p).symm
            ((0 : TangentSpace J p.1), ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) p.2)))) := by
        have hpair : HasMFDerivAt 𝓘(ℝ, ℝ) (J.prod 𝓘(ℝ, ℝ)) (fun t : ℝ ↦ (p.1, t)) p.2
            ((0 : TangentSpace 𝓘(ℝ, ℝ) p.2 →L[ℝ] TangentSpace J p.1).prod
              (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) p.2))) :=
          (hasMFDerivAt_const p.1 p.2).prodMk (hasMFDerivAt_id p.2)
        have hcomp := (h.contMDiff.mdifferentiable (by simp) p).hasMFDerivAt.comp p.2 hpair
        have hvel_eq : curveVelocity I (fun t : ℝ ↦ h (p.1, t)) p.2 =
            (mfderiv (J.prod 𝓘(ℝ, ℝ)) I h p ∘L
              ((0 : TangentSpace 𝓘(ℝ, ℝ) p.2 →L[ℝ] TangentSpace J p.1).prod
                (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) p.2))))
              ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) p.2) := by
          rw [curveVelocity_apply]
          change mfderiv 𝓘(ℝ, ℝ) I (h ∘ fun t : ℝ ↦ (p.1, t)) p.2 (1 : ℝ) = _
          rw [hcomp.mfderiv]
        have hvel_eq' : curveVelocity I (fun t : ℝ ↦ h (p.1, t)) p.2 =
            mfderiv (J.prod 𝓘(ℝ, ℝ)) I h p ((tangentSpaceProdEquiv (I := J) (J := 𝓘(ℝ, ℝ)) p).symm
              ((0 : TangentSpace J p.1), ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) p.2))) := by
          rw [hvel_eq]
          have harg : (((0 : TangentSpace 𝓘(ℝ, ℝ) p.2 →L[ℝ] TangentSpace J p.1).prod
              (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) p.2)))
              ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) p.2) : TangentSpace (J.prod 𝓘(ℝ, ℝ)) p) =
            (tangentSpaceProdEquiv (I := J) (J := 𝓘(ℝ, ℝ)) p).symm
              ((0 : TangentSpace J p.1), ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) p.2)) := by
            rw [tangentSpaceProdEquiv_symm_apply]; rfl
          exact congrArg (mfderiv (J.prod 𝓘(ℝ, ℝ)) I h p) harg
        exact heq_of_eq hvel_eq'
      have hw_eq : w = c • (tangentSpaceProdEquiv (I := J) (J := 𝓘(ℝ, ℝ)) p).symm
          ((0 : TangentSpace J p.1), ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) p.2)) := by
        apply (tangentSpaceProdEquiv (I := J) (J := 𝓘(ℝ, ℝ)) p).injective
        rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
        exact Prod.ext
          (by change ((tangentSpaceProdEquiv p) w).1 = c • (0 : F); rw [smul_zero]; exact hw1)
          (by change ((tangentSpaceProdEquiv p) w).2 = c • (1 : ℝ); rw [smul_eq_mul, mul_one])
      have hp_eta : h (p.1, p.2) = h p := congrArg h (Prod.mk.eta)
      have hvert_eq : ∀ (y : X) (hy : y = h p) (u : TangentSpace I y) (u' : TangentSpace I (h p)),
          HEq u u' → HEq (c • u) (c • u') := by
        rintro _ rfl u u' hu; rw [eq_of_heq hu]
      exact h1.trans ((by rw [hw_eq, map_smul] :
        HEq (mfderiv (J.prod 𝓘(ℝ, ℝ)) I h p w)
          (c • mfderiv (J.prod 𝓘(ℝ, ℝ)) I h p
            ((tangentSpaceProdEquiv (I := J) (J := 𝓘(ℝ, ℝ)) p).symm
              ((0 : TangentSpace J p.1), ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) p.2))))).trans
        (hvert_eq (h (p.1, p.2)) hp_eta _ _ hvert_vel).symm)
    have hpos : 0 < g (ι s) (mfderiv J' I ι s v) (mfderiv J' I ι s v) := hι.2.2 s v hv0
    have htimelike : g (h (p.1, p.2)) (curveVelocity I (fun t : ℝ ↦ h (p.1, t)) p.2)
        (curveVelocity I (fun t : ℝ ↦ h (p.1, t)) p.2) < 0 := ((hh.2 p.1).2 p.2).1
    have hp_eq : h (p.1, p.2) = ι s := by rw [Prod.mk.eta]; exact h.apply_symm_apply (ι s)
    have hcast : ∀ (x y : X) (hxy : x = y) (u : TangentSpace I x) (u' : TangentSpace I y),
        HEq u u' → g x u u = g y u' u' := by
      rintro _ _ rfl u u' hu; rw [eq_of_heq hu]
    have hpos' : 0 < g (h (p.1, p.2)) (c • curveVelocity I (fun t : ℝ ↦ h (p.1, t)) p.2)
        (c • curveVelocity I (fun t : ℝ ↦ h (p.1, t)) p.2) := by
      rwa [← hcast (ι s) (h (p.1, p.2)) hp_eq.symm _ _ hιv]
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc] at hpos'
    have hle : c * c * g (h (p.1, p.2)) (curveVelocity I (fun t : ℝ ↦ h (p.1, t)) p.2)
        (curveVelocity I (fun t : ℝ ↦ h (p.1, t)) p.2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg c) htimelike.le
    linarith
  exact ⟨hproj_local.diffeomorphOfBijective hproj_bij⟩

/-! ### 5. Positive and Negative Non-Vacuity Witnesses -/

/-- The constant Minkowski bilinear form `v, w ↦ v.1 * w.1 - v.2 * w.2` on `ℝ × ℝ`. -/
private def minkowskiBilin2 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem minkowskiBilin2_apply (v w : ℝ × ℝ) :
    minkowskiBilin2 v w = v.1 * w.1 - v.2 * w.2 := by
  simp [minkowskiBilin2]

/-- The standard `2`-dimensional Minkowski metric `dx² - dt²` on `ℝ × ℝ`, as a smooth symmetric
nondegenerate metric. -/
def minkowskiMetric2 : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) where
  toContMDiffSection :=
    { toFun := fun x : ℝ × ℝ ↦
        (minkowskiBilin2 : TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] ℝ)
      contMDiff_toFun := fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <|
        (contMDiffAt_const (c := minkowskiBilin2)).congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun x ↦ by
            refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
            let b : TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) x →L[ℝ] ℝ :=
              minkowskiBilin2
            change ((trivializationAt (ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ)
              (fun y ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ) y →L[ℝ] ℝ) x₀)
              ⟨x, b⟩).2 v w = minkowskiBilin2 v w
            simp only [hom_trivializationAt_apply]
            rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
            simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
              LinearMap.id_apply]
            have hsymm (u : ℝ × ℝ) :
                (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀).symm x u = u := by
              have h := (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀).symm_apply_apply_mk
                (by simp : x ∈ (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀).baseSet)
                (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x)
              rwa [trivializationAt_model_space_apply] at h
            rw [hsymm v, hsymm w]; rfl }
  symm _ := ⟨fun v w ↦ by
    have hv : ∀ a b : ℝ × ℝ, minkowskiBilin2 a b = minkowskiBilin2 b a := fun a b ↦ by
      simp only [minkowskiBilin2_apply]; ring
    exact hv v w⟩
  nondegenerate _ := by
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · let v' : ℝ × ℝ := v
      have h1 : v'.1 = 0 := by
        have h : minkowskiBilin2 v' (1, 0) = 0 := hv (1, 0)
        rw [minkowskiBilin2_apply] at h; linarith
      have h2 : v'.2 = 0 := by
        have h : minkowskiBilin2 v' (0, 1) = 0 := hv (0, 1)
        rw [minkowskiBilin2_apply] at h; linarith
      exact Prod.ext h1 h2
    · let v' : ℝ × ℝ := v
      have h1 : v'.1 = 0 := by
        have h : minkowskiBilin2 (1, 0) v' = 0 := hv (1, 0)
        rw [minkowskiBilin2_apply] at h; linarith
      have h2 : v'.2 = 0 := by
        have h : minkowskiBilin2 (0, 1) v' = 0 := hv (0, 1)
        rw [minkowskiBilin2_apply] at h; linarith
      exact Prod.ext h1 h2

/-- Evaluation of `minkowskiMetric2` on tangent vectors. -/
@[simp]
theorem minkowskiMetric2_apply (x : ℝ × ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    minkowskiMetric2 x v w = (v : ℝ × ℝ).1 * (w : ℝ × ℝ).1 - (v : ℝ × ℝ).2 * (w : ℝ × ℝ).2 :=
  minkowskiBilin2_apply v w

/-- The standard future time orientation `∂_t = (0, 1)` on `2`-dimensional Minkowski space. -/
def minkowskiTimeOrientation2 : TimeOrientation minkowskiMetric2 where
  timeField :=
    { toFun := fun x : ℝ × ℝ ↦ (((0 : ℝ), (1 : ℝ)) : TangentSpace 𝓘(ℝ, ℝ × ℝ) x)
      contMDiff_toFun := fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <|
        (contMDiffAt_const (c := ((0 : ℝ), (1 : ℝ)))).congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun x ↦ by
            change ((trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x₀)
              ⟨x, (((0 : ℝ), (1 : ℝ)) : TangentSpace 𝓘(ℝ, ℝ × ℝ) x)⟩).2 = ((0 : ℝ), (1 : ℝ))
            rw [trivializationAt_model_space_apply] }
  timelike x := by
    rw [minkowskiMetric2_apply]
    change (0 : ℝ) * 0 - 1 * 1 < 0
    norm_num

/-- Evaluation of `minkowskiTimeOrientation2`. -/
@[simp]
theorem minkowskiTimeOrientation2_apply (x : ℝ × ℝ) :
    (minkowskiTimeOrientation2 x : ℝ × ℝ) = (0, 1) := by
  rfl

/-- **Positive witness**: `2`-dimensional Minkowski space `(ℝ × ℝ, dx² - dt², ∂_t)` is a
Lorentzian causal spacetime of signature `(1, 1)`. -/
theorem exists_lorentzian_causal_witness :
    ∃ (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ))
      (τ : TimeOrientation g),
      IsLorentzianMetric 1 g ∧ IsCausalSpacetime τ := by
  refine ⟨minkowskiMetric2, minkowskiTimeOrientation2, ?_, ?_⟩
  · intro x
    let Q₀ : QuadraticForm ℝ (ℝ × ℝ) :=
      (QuadraticMap.sq (R := ℝ)).prod (-(QuadraticMap.sq (R := ℝ)))
    let e : (minkowskiMetric2 x).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
      { toLinearEquiv := LinearEquiv.refl ℝ (ℝ × ℝ)
        map_app' := fun v ↦ by
          let v' : ℝ × ℝ := v
          change minkowskiBilin2 v' v' = v'.1 * v'.1 + -(v'.2 * v'.2)
          rw [minkowskiBilin2_apply]; ring }
    let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
    have hpd : Qsq.PosDef := fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
    have hneg1 : sigNeg Qsq = 0 :=
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).1
    have hpos1 : sigPos Qsq = 1 := by
      have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
        ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).2
      have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
      rw [hneg1, Module.finrank_self] at hsum; omega
    refine Prod.ext ?_ ?_
    · rw [ContMDiffNondegenerateMetric.signature_fst,
        QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, QuadraticForm.sigPos_prod,
        sigPos_neg, hpos1, hneg1]
    · rw [ContMDiffNondegenerateMetric.signature_snd,
        QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, QuadraticForm.sigNeg_prod,
        sigNeg_neg, hpos1, hneg1]
  · rw [isCausalSpacetime_iff_no_closed_futureCausalCurve]
    intro γ a b hγ hab
    have hstrict : (γ a).2 < (γ b).2 := by
      refine hγ.induction_on (P := fun u v ↦ (γ u).2 < (γ v).2) ?_
        (fun _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂)
      intro u v huv hsm hvel
      have hderiv : ∀ t ∈ Icc u v, 0 < derivWithin (fun s ↦ (γ s).2) (Icc u v) t := by
        intro t ht
        have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ (Icc u v) t :=
          hsm.mdifferentiableOn (by simp) t ht
        have h := (hvel t ht).2
        rw [minkowskiMetric2_apply, minkowskiTimeOrientation2_apply,
          curveVelocityWithin_eq_derivWithin] at h
        have hhd2 : HasDerivWithinAt (fun s ↦ (γ s).2)
            (derivWithin γ (Icc u v) t).2 (Icc u v) t :=
          hmd.differentiableWithinAt.hasDerivWithinAt.snd
        rw [hhd2.derivWithin (uniqueDiffOn_Icc huv t ht)]
        linarith
      have hdiff : DifferentiableOn ℝ (fun s ↦ (γ s).2) (Icc u v) :=
        (contMDiffOn_iff_contDiffOn.mp hsm).snd.differentiableOn (by simp)
      have hmono := strictMonoOn_of_deriv_pos (convex_Icc u v) hdiff.continuousOn fun t ht ↦ by
        rw [interior_Icc] at ht
        rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
        exact hderiv t (Ioo_subset_Icc_self ht)
      exact hmono (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
    exact hstrict.ne (congrArg Prod.snd hab)

/-- **Negative witness**: the unit circle `Circle` equipped with the negated round metric `-g_{S¹}`
admits a closed future-pointing timelike curve (`Circle.exp` on `[0, 2π]`), hence is a Lorentzian
`(0, 1)` spacetime that is neither causal nor globally hyperbolic. -/
theorem exists_lorentzian_not_causal_witness :
    ∃ (g : ContMDiffNondegenerateMetric (I := 𝓡 1) (M := Circle))
      (τ : TimeOrientation g),
      IsLorentzianMetric 0 g ∧ ¬ IsCausalSpacetime τ ∧ ¬ IsGloballyHyperbolic 0 g τ := by
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by norm_num [Complex.finrank_real_complex]⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
    instChartedSpaceEuclideanSpaceRealFinOfNatNatCircle
  let gPos : Bundle.ContMDiffRiemannianMetric (𝓡 1) ∞ (EuclideanSpace ℝ (Fin 1))
      (fun x : Circle ↦ TangentSpace (𝓡 1) x) :=
    (TauCeti.sphereRoundMetric (E := ℂ) (n := 1)).ofLE le_top
  let gPosND : ContMDiffNondegenerateMetric (I := 𝓡 1) (M := Circle) := gPos.toNondegenerateMetric
  let g : ContMDiffNondegenerateMetric (I := 𝓡 1) (M := Circle) :=
    { toContMDiffSection := -gPosND.toContMDiffSection
      symm := fun x ↦ ⟨fun v w ↦ by
        simp only [ContinuousLinearMap.toBilinForm_apply, ContMDiffSection.coe_neg, Pi.neg_apply,
          neg_apply, neg_inj]
        exact gPosND.apply_comm x v w⟩
      nondegenerate := fun x ↦ by
        constructor <;>
        · intro v hv
          by_contra hv0
          have h := hv v
          simp only [ContinuousLinearMap.toBilinForm_apply, ContMDiffSection.coe_neg, Pi.neg_apply,
            neg_apply, neg_eq_zero] at h
          have hpos : 0 < gPosND x v v := by
            simpa only [gPosND, Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using
              gPos.pos x v hv0
          exact hpos.ne' h }
  have hg_apply (x : Circle) (v w : TangentSpace (𝓡 1) x) : g x v w = -gPos.inner x v w := by
    change (-gPosND.toContMDiffSection) x v w = -gPos.inner x v w
    simp [gPosND]
  have hexp_cont : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := contMDiff_circleExp
  let V : Π z : Circle, TangentSpace (𝓡 1) z := fun z ↦
    curveVelocity (𝓡 1) (fun t : ℝ ↦ z * Circle.exp t) 0
  have hV_eq (t : ℝ) : V (Circle.exp t) = curveVelocity (𝓡 1) Circle.exp t := by
    have hfun : (fun s : ℝ ↦ Circle.exp t * Circle.exp s) =
        Circle.exp ∘ (fun s : ℝ ↦ s + t) := by
      ext s; simp only [Function.comp_apply, Circle.exp_add, mul_comm]
    dsimp only [V]; rw [hfun]
    have hcomp := curveVelocity_comp (I := 𝓡 1) (γ := Circle.exp) (φ := fun s : ℝ ↦ s + t)
      (c := (1 : ℝ)) (t := (0 : ℝ)) ((hasDerivAt_id (0 : ℝ)).add_const t)
      (hexp_cont.mdifferentiable (by simp) (0 + t))
    rw [zero_add, one_smul] at hcomp
    exact hcomp
  have hV_ne (z : Circle) : V z ≠ 0 := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hV_eq t]
    intro h0
    rw [curveVelocity_apply] at h0
    have h1 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) 1 =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) 0 := by
      rw [map_zero]; exact h0
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (TauCeti.injective_mfderiv_circleExp t h1)
  have hV_smooth :
      ContMDiff (𝓡 1) (𝓡 1).tangent ∞
        (fun z : Circle ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) z (V z)) := by
    intro z₀
    obtain ⟨t₀, rfl⟩ := Circle.exp_surjective z₀
    have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp t₀ :=
      TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv (s := univ) hexp_cont.contMDiffOn
        isOpen_univ (mem_univ t₀) BoundarylessManifold.isInteriorPoint (by simp)
        (TauCeti.injective_mfderiv_circleExp t₀)
        (by simp [Module.finrank_self])
    have hlift : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1).tangent ∞ (curveVelocityLift (𝓡 1) Circle.exp) := by
      rw [← contMDiffOn_univ, ← curveVelocityLiftWithin_univ]
      exact hexp_cont.contMDiffOn.contMDiffOn_curveVelocityLiftWithin
        (m := (∞ : ℕ∞ω)) (by simp) uniqueMDiffOn_univ
    have hcomp : ContMDiffAt (𝓡 1) (𝓡 1).tangent ∞
        (curveVelocityLift (𝓡 1) Circle.exp ∘ hloc.localInverse) (Circle.exp t₀) :=
      (hlift (hloc.localInverse (Circle.exp t₀))).comp (Circle.exp t₀)
        hloc.contMDiffAt_localInverse
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source] with z hz
    have hzeq : Circle.exp (hloc.localInverse z) = z := hloc.localInverse_right_inv hz
    set t := hloc.localInverse z
    refine TotalSpace.ext ?_ ?_
    · change z = (curveVelocityLift (𝓡 1) Circle.exp t).proj
      rw [curveVelocityLift_proj, hzeq]
    · change HEq (V z) (curveVelocityLift (𝓡 1) Circle.exp t).snd
      rw [curveVelocityLift_snd]
      have hcast : ∀ (w : Circle) (hw : Circle.exp t = w),
          HEq (V w) (curveVelocity (𝓡 1) Circle.exp t) := by
        rintro _ rfl; rw [hV_eq t]
      exact hcast z hzeq
  let τ : TimeOrientation g :=
    { timeField := ⟨V, hV_smooth⟩
      timelike := fun z ↦ by rw [hg_apply]; exact neg_neg_of_pos (gPos.pos z (V z) (hV_ne z)) }
  have hlor : IsLorentzianMetric 0 g := by
    intro z
    have hQ : (g z).toBilinForm.toQuadraticMap = -(gPosND z).toBilinForm.toQuadraticMap := by
      ext v
      simp only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
        neg_apply, hg_apply, gPosND,
        Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    have hpd : (gPosND z).toBilinForm.toQuadraticMap.PosDef := fun v hv ↦ by
      simpa only [LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
        gPosND, Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using gPos.pos z v hv
    have hneg0 : sigNeg (gPosND z).toBilinForm.toQuadraticMap = 0 :=
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpd).1
    have hrad0 : (gPosND z).toBilinForm.toQuadraticMap.radical = ⊥ :=
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp hpd).2
    have hnd0 : (gPosND z).toBilinForm.toQuadraticMap.Nondegenerate :=
      QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hrad0
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hnd0
    have hrank : Module.finrank ℝ (TangentSpace (𝓡 1) z) = 1 := finrank_euclideanSpace_fin
    rw [hneg0, hrank] at hsum
    have hpos1 : sigPos (gPosND z).toBilinForm.toQuadraticMap = 1 := by omega
    refine Prod.ext ?_ ?_
    · rw [ContMDiffNondegenerateMetric.signature_fst, hQ, sigPos_neg, hneg0]
    · rw [ContMDiffNondegenerateMetric.signature_snd, hQ, sigNeg_neg, hpos1]
  have hnot_causal : ¬ IsCausalSpacetime τ := by
    rw [isCausalSpacetime_iff_no_closed_futureCausalCurve]
    push Not
    refine ⟨Circle.exp, 0, 2 * Real.pi, ?_, ?_⟩
    · refine IsFutureTimelikeCurve.isFutureCausalCurveOn ⟨hexp_cont, fun t ↦ ?_⟩ (by positivity)
      rw [← hV_eq t]; exact τ.isFutureTimelikeVector_self (Circle.exp t)
    · simp [Circle.exp_zero, Circle.exp_two_pi]
  exact ⟨g, τ, hlor, hnot_causal, fun hgh ↦ hnot_causal hgh.2.1⟩

end TauCeti.Manifold

end
