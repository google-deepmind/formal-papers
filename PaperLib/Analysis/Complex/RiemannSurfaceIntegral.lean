/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Basic
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Manifold.PiecewisePath

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Contour.Residue.Theorem
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars

/-!
# Contour Integration of `1`-Forms on Riemann Surfaces

Contour integration of `TauCeti.RiemannSurface.OneForm X` along piecewise-`C¹` closed contours
and formal complex `1`-cycles on an arbitrary Riemann surface `X : Type u`:

1. **Piecewise-`C¹` closed contours and complex `1`-cycles** (`RiemannSurface.ClosedCurve`,
   `RiemannSurface.ClosedCurve.trace`, `RiemannSurface.ClosedCurve.ofChartCircle`,
   `RiemannSurface.ComplexCycle`, `RiemannSurface.ComplexCycle.trace`): compact trace properties
   and local chart circles around a point.
2. **Pullbacks and contour integrals** (`RiemannSurface.ClosedCurve.pullbackForm`,
   `RiemannSurface.ClosedCurve.integral`, `RiemannSurface.ComplexCycle.integral`): local chart
   coefficient formula, exact differential pullback, interval integrability for forms holomorphic on
   the trace, and linearity/congruence APIs.
3. **Core theorems under standard Lean axioms**:
   * Exact `1`-form vanishing (`RiemannSurface.ClosedCurve.integral_mvfderiv_eq_zero`,
     `RiemannSurface.ComplexCycle.integral_mvfderiv_eq_zero`).
   * Small chart-circle residue theorem
     (`RiemannSurface.ClosedCurve.integral_ofChartCircle_eq_two_pi_I_mul_residue`).
   * Differentiation under the contour integral: both general dominated/locally-bounded Leibniz
     rules (`RiemannSurface.ClosedCurve.hasDerivAt_integral_of_dominated`,
     `RiemannSurface.ComplexCycle.hasDerivAt_integral`) and the Cauchy-kernel corollary
     (`RiemannSurface.ClosedCurve.hasDerivAt_integral_smul_inv_sub`,
     `RiemannSurface.ComplexCycle.hasDerivAt_integral_smul_inv_sub`).
   * Nontriviality witness on the unit circle
     (`RiemannSurface.ClosedCurve.integral_unitCircle_inv_dz`).

## Main declarations

* `RiemannSurface.ClosedCurve`, `RiemannSurface.ClosedCurve.trace`,
  `RiemannSurface.ClosedCurve.ofChartCircle`
* `RiemannSurface.ComplexCycle`, `RiemannSurface.ComplexCycle.trace`
* `RiemannSurface.ClosedCurve.pullbackForm`,
  `RiemannSurface.ClosedCurve.pullbackForm_eq_coeff_mul_deriv`,
  `RiemannSurface.ClosedCurve.pullbackForm_mvfderiv`,
  `RiemannSurface.ClosedCurve.intervalIntegrable_pullbackForm`,
  `RiemannSurface.ClosedCurve.integral`, `RiemannSurface.ComplexCycle.integral`
* `RiemannSurface.ClosedCurve.integral_mvfderiv_eq_zero`,
  `RiemannSurface.ComplexCycle.integral_mvfderiv_eq_zero`
* `RiemannSurface.ClosedCurve.integral_ofChartCircle_eq_two_pi_I_mul_residue`
* `RiemannSurface.ClosedCurve.hasDerivAt_integral_of_dominated`,
  `RiemannSurface.ClosedCurve.hasDerivAt_integral`,
  `RiemannSurface.ClosedCurve.hasDerivAt_integral_smul_inv_sub`,
  `RiemannSurface.ComplexCycle.hasDerivAt_integral_of_dominated`,
  `RiemannSurface.ComplexCycle.hasDerivAt_integral`,
  `RiemannSurface.ComplexCycle.hasDerivAt_integral_smul_inv_sub`
* `RiemannSurface.ClosedCurve.integral_unitCircle_inv_dz`,
  `RiemannSurface.ClosedCurve.integral_unitCircle_inv_dz_ne_zero`

## References

* Anwar Al Ghabra, Benjamin Piché, Vasilisa Shramchenko, *Triangular isomonodromic solutions to
  a Fuchsian system from superelliptic curves*, arXiv:2507.10692 (2026) (source licensed under
  CC BY 4.0).
-/

public section

noncomputable section

open Filter IsManifold MeasureTheory Metric Set Topology
open scoped BigOperators Interval Manifold

universe u

namespace RiemannSurface

/-! ### 1. Piecewise-`C¹` closed contours and complex `1`-cycles -/

/-- A piecewise-`C¹` closed contour on a complex manifold `X` parametrized on `[a, b]`. -/
structure ClosedCurve (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X] where
  /-- The underlying map `ℝ → X`. -/
  toFun : ℝ → X
  /-- Initial parameter endpoint. -/
  a : ℝ
  /-- Terminal parameter endpoint. -/
  b : ℝ
  /-- Piecewise-`C¹` regularity on `[a, b]` with respect to the underlying real structure. -/
  piecewiseC1 : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, ℂ) 1 toFun a b
  /-- Closedness condition at the endpoints. -/
  closed : toFun a = toFun b

namespace ClosedCurve

section Basic

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Coercion of a `ClosedCurve` to its underlying map `ℝ → X`. -/
instance : CoeFun (ClosedCurve X) (fun _ ↦ ℝ → X) where
  coe := ClosedCurve.toFun

/-- Simplification of a constructed `ClosedCurve` applied as a function. -/
@[simp]
theorem coe_mk (f : ℝ → X) (a b : ℝ)
    (hp : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, ℂ) 1 f a b) (hc : f a = f b) :
    ⇑(⟨f, a, b, hp, hc⟩ : ClosedCurve X) = f := rfl

/-- Extensionality for `ClosedCurve`: equality of underlying functions and endpoints. -/
@[ext]
theorem ext {γ₁ γ₂ : ClosedCurve X} (hfun : ∀ t, γ₁ t = γ₂ t)
    (ha : γ₁.a = γ₂.a) (hb : γ₁.b = γ₂.b) : γ₁ = γ₂ := by
  cases γ₁
  cases γ₂
  congr 1
  exact funext hfun

/-- The parameter endpoints satisfy `γ.a < γ.b`. -/
theorem lt (γ : ClosedCurve X) : γ.a < γ.b :=
  γ.piecewiseC1.lt

/-- A closed contour is continuous on its parameter interval `[γ.a, γ.b]`. -/
theorem continuousOn (γ : ClosedCurve X) : ContinuousOn γ (Set.Icc γ.a γ.b) :=
  γ.piecewiseC1.continuousOn

/-- Endpoint equality stated via function coercion. -/
theorem closed_apply (γ : ClosedCurve X) : γ γ.a = γ γ.b :=
  γ.closed

/-- The geometric trace `γ '' [γ.a, γ.b]` of a closed contour. -/
def trace (γ : ClosedCurve X) : Set X :=
  γ '' Set.Icc γ.a γ.b

/-- Definitional formula for `ClosedCurve.trace`. -/
theorem trace_def (γ : ClosedCurve X) : γ.trace = γ '' Set.Icc γ.a γ.b := by rfl

/-- The trace of a closed contour is compact. -/
theorem isCompact_trace (γ : ClosedCurve X) : IsCompact γ.trace :=
  isCompact_Icc.image_of_continuousOn γ.continuousOn

/-- Membership characterization for `ClosedCurve.trace`. -/
@[simp]
theorem mem_trace_iff {γ : ClosedCurve X} {x : X} :
    x ∈ γ.trace ↔ ∃ t ∈ Set.Icc γ.a γ.b, γ t = x :=
  Iff.rfl

/-- Every point on the parameter interval `[γ.a, γ.b]` maps into `γ.trace`. -/
theorem apply_mem_trace (γ : ClosedCurve X) {t : ℝ} (ht : t ∈ Set.Icc γ.a γ.b) :
    γ t ∈ γ.trace :=
  ⟨t, ht, rfl⟩

/-- Small circle in a holomorphic chart `e`, parametrized on `[0, 2π]` around `e x₀`. -/
def ofChartCircle (e : OpenPartialHomeomorph X ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (e x₀) r ⊆ e.target) : ClosedCurve X where
  toFun t := e.symm (e x₀ + r * Complex.exp (Complex.I * t))
  a := 0
  b := 2 * Real.pi
  piecewiseC1 := by
    have heR : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) 1 X :=
      IsManifold.maximalAtlas_subset_restrictScalars ℝ he
    have he_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 e.symm e.target :=
      contMDiffOn_symm_of_mem_maximalAtlas heR
    have hcirc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1
        (fun t : ℝ ↦ e x₀ + r * Complex.exp (Complex.I * t)) (Set.Icc 0 (2 * Real.pi)) := by
      have hfun : (fun t : ℝ ↦ e x₀ + r * Complex.exp (Complex.I * t)) = circleMap (e x₀) r := by
        ext t
        simp [circleMap, mul_comm Complex.I (t : ℂ)]
      rw [hfun]
      exact (contDiff_circleMap (e x₀) r).contMDiff.contMDiffOn
    have hmaps : Set.MapsTo (fun t : ℝ ↦ e x₀ + r * Complex.exp (Complex.I * t))
        (Set.Icc 0 (2 * Real.pi)) e.target := fun t _ ↦ by
      refine hball ?_
      have hmem := circleMap_mem_closedBall (e x₀) hr.le t
      simpa [circleMap, mul_comm Complex.I (t : ℂ)] using hmem
    exact TauCeti.Manifold.IsPiecewiseContMDiffOn.of_contMDiffOn Real.two_pi_pos
      (he_symm.comp hcirc hmaps)
  closed := by
    have hexp : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) := by
      simp [mul_comm Complex.I]
    change e.symm (e x₀ + r * Complex.exp (Complex.I * ((0 : ℝ) : ℂ))) =
      e.symm (e x₀ + r * Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)))
    rw [hexp]

/-- Initial endpoint of `ClosedCurve.ofChartCircle`. -/
@[simp]
theorem ofChartCircle_a (e : OpenPartialHomeomorph X ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (e x₀) r ⊆ e.target) :
    (ofChartCircle e he hr hball).a = 0 := by rfl

/-- Terminal endpoint of `ClosedCurve.ofChartCircle`. -/
@[simp]
theorem ofChartCircle_b (e : OpenPartialHomeomorph X ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (e x₀) r ⊆ e.target) :
    (ofChartCircle e he hr hball).b = 2 * Real.pi := by rfl

/-- Pointwise evaluation of `ClosedCurve.ofChartCircle`. -/
@[simp]
theorem ofChartCircle_apply (e : OpenPartialHomeomorph X ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (e x₀) r ⊆ e.target) (t : ℝ) :
    ofChartCircle e he hr hball t = e.symm (e x₀ + r * Complex.exp (Complex.I * t)) := by rfl

/-- Evaluation of `ClosedCurve.ofChartCircle` in terms of `circleMap`. -/
theorem ofChartCircle_apply_eq_circleMap (e : OpenPartialHomeomorph X ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (e x₀) r ⊆ e.target) (t : ℝ) :
    ofChartCircle e he hr hball t = e.symm (circleMap (e x₀) r t) := by
  simp [circleMap, mul_comm Complex.I (t : ℂ)]

/-- The trace of `ClosedCurve.ofChartCircle` is the inverse-chart image of the coordinate
sphere of radius `r` around `e x₀`. -/
@[simp]
theorem ofChartCircle_trace (e : OpenPartialHomeomorph X ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (e x₀) r ⊆ e.target) :
    (ofChartCircle e he hr hball).trace = e.symm '' Metric.sphere (e x₀) r := by
  have himg : circleMap (e x₀) r '' Set.Icc 0 (2 * Real.pi) = Metric.sphere (e x₀) r := by
    apply Set.Subset.antisymm
    · rintro _ ⟨t, _, rfl⟩
      exact circleMap_mem_sphere (e x₀) hr.le t
    · have himg' := image_circleMap_Ioc (e x₀) r
      rw [abs_of_pos hr] at himg'
      rw [← himg']
      exact Set.image_mono (Set.Ioc_subset_Icc_self (a := (0 : ℝ)) (b := 2 * Real.pi))
  have hcm : (fun t : ℝ ↦ ofChartCircle e he hr hball t) = e.symm ∘ circleMap (e x₀) r := by
    ext t
    exact ofChartCircle_apply_eq_circleMap e he hr hball t
  rw [trace_def, ofChartCircle_a, ofChartCircle_b]
  change (fun t : ℝ ↦ ofChartCircle e he hr hball t) '' Set.Icc 0 (2 * Real.pi) =
    e.symm '' Metric.sphere (e x₀) r
  rw [hcm, Set.image_comp, himg]

/-- The trace of `ClosedCurve.ofChartCircle` lies in the chart source `e.source`. -/
theorem ofChartCircle_trace_subset_source (e : OpenPartialHomeomorph X ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (e x₀) r ⊆ e.target) :
    (ofChartCircle e he hr hball).trace ⊆ e.source := by
  rw [ofChartCircle_trace]
  rintro _ ⟨w, hw, rfl⟩
  exact e.map_target (hball (Metric.sphere_subset_closedBall hw))

/-- A chart circle of positive radius avoids its center `x₀`. -/
theorem ofChartCircle_avoids_center (e : OpenPartialHomeomorph X ℂ)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {x₀ : X} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (e x₀) r ⊆ e.target) :
    x₀ ∉ (ofChartCircle e he hr hball).trace := by
  rw [ofChartCircle_trace]
  rintro ⟨w, hw, hwx⟩
  have hwt : w ∈ e.target := hball (Metric.sphere_subset_closedBall hw)
  have hwe : w = e x₀ := by
    rw [← hwx]
    exact (e.right_inv hwt).symm
  rw [hwe, mem_sphere_iff_norm, sub_self, norm_zero] at hw
  linarith

end Basic

end ClosedCurve

/-- A complex `1`-cycle on `X`: a finite `ℂ`-linear combination of piecewise-`C¹` closed
contours. -/
abbrev ComplexCycle (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X] :=
  ClosedCurve X →₀ ℂ

namespace ComplexCycle

section Trace

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The geometric trace of a complex `1`-cycle: the union of the traces of contours in its
support. -/
def trace (Γ : ComplexCycle X) : Set X :=
  ⋃ γ ∈ Γ.support, γ.trace

/-- Definitional formula for `ComplexCycle.trace`. -/
theorem trace_def (Γ : ComplexCycle X) : Γ.trace = ⋃ γ ∈ Γ.support, γ.trace := by rfl

/-- Membership characterization for `ComplexCycle.trace`. -/
@[simp]
theorem mem_trace_iff {Γ : ComplexCycle X} {x : X} :
    x ∈ Γ.trace ↔ ∃ γ ∈ Γ.support, x ∈ γ.trace := by
  simp only [trace, Set.mem_iUnion, exists_prop]

/-- The trace of a complex `1`-cycle is compact. -/
theorem isCompact_trace (Γ : ComplexCycle X) : IsCompact Γ.trace := by
  rw [trace_def]
  exact Γ.support.isCompact_biUnion fun γ _ ↦ γ.isCompact_trace

/-- The zero `1`-cycle has empty trace. -/
@[simp]
theorem trace_zero : (0 : ComplexCycle X).trace = ∅ := by
  simp [trace_def]

/-- The trace of a nonzero scalar multiple of a single contour equals the contour's trace. -/
@[simp]
theorem trace_single (γ : ClosedCurve X) {c : ℂ} (hc : c ≠ 0) :
    trace (Finsupp.single γ c) = γ.trace := by
  have hsupp : (Finsupp.single γ c).support = {γ} := Finsupp.support_single γ hc
  rw [trace_def, hsupp]
  simp

/-- The trace of any single-contour cycle is contained in that contour's trace. -/
theorem trace_single_subset (γ : ClosedCurve X) (c : ℂ) :
    trace (Finsupp.single γ c) ⊆ γ.trace := by
  by_cases hc : c = 0
  · subst hc
    simp
  · rw [trace_single γ hc]

/-- Negation preserves the trace of a complex `1`-cycle. -/
@[simp]
theorem trace_neg (Γ : ComplexCycle X) : (-Γ).trace = Γ.trace := by
  simp [trace_def]

/-- The trace of a sum of cycles is contained in the union of their traces. -/
theorem trace_add_subset (Γ₁ Γ₂ : ComplexCycle X) :
    (Γ₁ + Γ₂).trace ⊆ Γ₁.trace ∪ Γ₂.trace := by
  classical
  intro x hx
  rw [mem_trace_iff] at hx
  obtain ⟨γ, hγ, hxγ⟩ := hx
  rcases Finset.mem_union.mp (Finsupp.support_add hγ) with h₁ | h₂
  · exact Set.mem_union_left _ (mem_trace_iff.mpr ⟨γ, h₁, hxγ⟩)
  · exact Set.mem_union_right _ (mem_trace_iff.mpr ⟨γ, h₂, hxγ⟩)

/-- The trace of a difference of cycles is contained in the union of their traces. -/
theorem trace_sub_subset (Γ₁ Γ₂ : ComplexCycle X) :
    (Γ₁ - Γ₂).trace ⊆ Γ₁.trace ∪ Γ₂.trace := by
  rw [sub_eq_add_neg]
  simpa [trace_neg] using trace_add_subset Γ₁ (-Γ₂)

/-- Scaling a cycle keeps its trace inside the original trace. -/
theorem trace_smul_subset (c : ℂ) (Γ : ComplexCycle X) :
    (c • Γ).trace ⊆ Γ.trace := by
  intro x hx
  rw [mem_trace_iff] at hx ⊢
  obtain ⟨γ, hγ, hxγ⟩ := hx
  exact ⟨γ, Finsupp.support_smul hγ, hxγ⟩

/-- The trace of a finite sum of cycles is contained in the union of their traces. -/
theorem trace_sum_subset {ι : Type*} (s : Finset ι) (Γ : ι → ComplexCycle X) :
    (∑ i ∈ s, Γ i).trace ⊆ ⋃ i ∈ s, (Γ i).trace := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.set_biUnion_insert]
    exact (trace_add_subset _ _).trans (Set.union_subset_union_right _ ih)

end Trace

end ComplexCycle

/-! ### 2. Pullbacks of `1`-forms and contour integrals -/

section PullbackHelpers

private lemma mdifferentiableAt_restrictScalars_real {X : Type u} [TopologicalSpace X]
    [ChartedSpace ℂ X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {φ : X → F} {x : X} (hφ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, F) φ x) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) φ x := by
  have hfℂ := (mdifferentiableAt_iff φ x).mp hφ
  have hdℂ : DifferentiableAt ℂ (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ, F) x φ)
      ((extChartAt 𝓘(ℂ) x) x) := differentiableWithinAt_univ.mp (by simpa using hfℂ.2)
  exact (mdifferentiableAt_iff φ x).mpr
    ⟨hfℂ.1, by simpa using (hdℂ.restrictScalars ℝ).differentiableWithinAt⟩

private lemma mfderiv_restrictScalars_real {X : Type u} [TopologicalSpace X]
    [ChartedSpace ℂ X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {φ : X → F} {x : X} (hφ : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, F) φ x)
    (v : TangentSpace 𝓘(ℝ, ℂ) x) :
    (tangentSpaceCastModel 𝓘(ℂ, F) (φ x)).symm
        (tangentSpaceCastModel 𝓘(ℝ, F) (φ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, F) φ x v)) =
      mfderiv 𝓘(ℂ) 𝓘(ℂ, F) φ x
        ((tangentSpaceCastModel 𝓘(ℂ) x).symm (tangentSpaceCastModel 𝓘(ℝ, ℂ) x v)) := by
  have hdℂ : DifferentiableAt ℂ (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ, F) x φ)
      ((extChartAt 𝓘(ℂ) x) x) :=
    differentiableWithinAt_univ.mp (by simpa using ((mdifferentiableAt_iff φ x).mp hφ).2)
  rw [(mdifferentiableAt_restrictScalars_real hφ).mfderiv, hφ.mfderiv]
  simp only [ContinuousLinearMap.comp_apply, modelWithCornersSelf_coe, Set.range_id,
    fderivWithin_univ]
  change (tangentSpaceCastModel 𝓘(ℂ, F) (φ x)).symm
      (fderiv ℝ (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ, F) x φ) ((extChartAt 𝓘(ℂ) x) x)
        (tangentSpaceCastModel 𝓘(ℝ, ℂ) x v)) = _
  rw [hdℂ.fderiv_restrictScalars (𝕜 := ℝ)]
  rfl

end PullbackHelpers

namespace ClosedCurve

section Pullback

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Pullback of a `1`-form `ω` along a closed contour `γ` at parameter `t : ℝ`. -/
def pullbackForm (γ : ClosedCurve X) (ω : TauCeti.RiemannSurface.OneForm X) (t : ℝ) : ℂ :=
  ω (γ t) ((tangentSpaceCastModel 𝓘(ℂ) (γ t)).symm
    (tangentSpaceCastModel 𝓘(ℝ, ℂ) (γ t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t)))

/-- Definitional formula for `ClosedCurve.pullbackForm`. -/
theorem pullbackForm_def (γ : ClosedCurve X) (ω : TauCeti.RiemannSurface.OneForm X) (t : ℝ) :
    γ.pullbackForm ω t = ω (γ t) ((tangentSpaceCastModel 𝓘(ℂ) (γ t)).symm
      (tangentSpaceCastModel 𝓘(ℝ, ℂ) (γ t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t))) := by
  rfl

/-- Pullback of the zero `1`-form vanishes identically. -/
@[simp]
theorem pullbackForm_zero (γ : ClosedCurve X) (t : ℝ) :
    γ.pullbackForm 0 t = 0 := by
  simp [pullbackForm]

/-- Pullback of a sum of `1`-forms is the sum of pullbacks. -/
@[simp]
theorem pullbackForm_add (γ : ClosedCurve X) (ω₁ ω₂ : TauCeti.RiemannSurface.OneForm X)
    (t : ℝ) :
    γ.pullbackForm (ω₁ + ω₂) t = γ.pullbackForm ω₁ t + γ.pullbackForm ω₂ t := by
  simp [pullbackForm]

/-- Pullback of a difference of `1`-forms is the difference of pullbacks. -/
@[simp]
theorem pullbackForm_sub (γ : ClosedCurve X) (ω₁ ω₂ : TauCeti.RiemannSurface.OneForm X)
    (t : ℝ) :
    γ.pullbackForm (ω₁ - ω₂) t = γ.pullbackForm ω₁ t - γ.pullbackForm ω₂ t := by
  simp [pullbackForm]

/-- Pullback of a negated `1`-form negates the pullback. -/
@[simp]
theorem pullbackForm_neg (γ : ClosedCurve X) (ω : TauCeti.RiemannSurface.OneForm X) (t : ℝ) :
    γ.pullbackForm (-ω) t = -γ.pullbackForm ω t := by
  simp [pullbackForm]

/-- Pullback commutes with constant complex scalar multiplication. -/
@[simp]
theorem pullbackForm_const_smul (γ : ClosedCurve X) (c : ℂ)
    (ω : TauCeti.RiemannSurface.OneForm X) (t : ℝ) :
    γ.pullbackForm (c • ω) t = c * γ.pullbackForm ω t := by
  simp [pullbackForm, smul_eq_mul]

/-- Pullback commutes with multiplication by a scalar function `f : X → ℂ`. -/
@[simp]
theorem pullbackForm_smul (γ : ClosedCurve X) (f : X → ℂ)
    (ω : TauCeti.RiemannSurface.OneForm X) (t : ℝ) :
    γ.pullbackForm (f • ω) t = f (γ t) * γ.pullbackForm ω t := by
  simp [pullbackForm, smul_eq_mul]

/-- Pullback commutes with finite sums of `1`-forms. -/
theorem pullbackForm_sum {ι : Type*} (γ : ClosedCurve X) (s : Finset ι)
    (ω : ι → TauCeti.RiemannSurface.OneForm X) (t : ℝ) :
    γ.pullbackForm (∑ i ∈ s, ω i) t = ∑ i ∈ s, γ.pullbackForm (ω i) t := by
  simp [pullbackForm]

/-- Local chart formula for `pullbackForm` in terms of `ω.coeff e` and `deriv (e ∘ γ)`. -/
theorem pullbackForm_eq_coeff_mul_deriv (γ : ClosedCurve X) (ω : TauCeti.RiemannSurface.OneForm X)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t) (hsrc : γ t ∈ e.source) :
    γ.pullbackForm ω t = ω.coeff e (e (γ t)) * deriv (e ∘ γ) t := by
  have hcoeff := (ω.coeff_eq_iff he hsrc).mp rfl
  have heC : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (γ t) := mdifferentiableAt_of_mem_maximalAtlas he hsrc
  have heR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (γ t) :=
    mdifferentiableAt_restrictScalars_real heC
  have hvel := TauCeti.Manifold.curveVelocityWithin_map heR uniqueDiffWithinAt_univ
    hγ.mdifferentiableWithinAt
  simp only [TauCeti.Manifold.curveVelocityWithin_univ,
    TauCeti.Manifold.curveVelocity_eq_deriv] at hvel
  have hcast := mfderiv_restrictScalars_real heC (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t)
  rw [pullbackForm, ← hcoeff, smul_apply, smul_eq_mul]
  congr 1
  change NormedSpace.fromTangentSpace (e (γ t))
      (mfderiv 𝓘(ℂ) 𝓘(ℂ) e (γ t) ((tangentSpaceCastModel 𝓘(ℂ) (γ t)).symm
        (tangentSpaceCastModel 𝓘(ℝ, ℂ) (γ t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t)))) =
    deriv (e ∘ γ) t
  rw [← hcast, ← hvel]
  rfl

/-- Along a differentiable point of `γ`, `f ∘ γ` has derivative
`γ.pullbackForm (mvfderiv 𝓘(ℂ) f) t`. -/
theorem hasDerivAt_comp_mvfderiv (γ : ClosedCurve X) {f : X → ℂ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t)
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (γ t)) :
    HasDerivAt (f ∘ γ) (γ.pullbackForm (mvfderiv 𝓘(ℂ) f) t) t := by
  have hfR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ t) :=
    mdifferentiableAt_restrictScalars_real hf
  have hc := TauCeti.Manifold.hasDerivAt_comp_curve hfR
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ)
  have hcast := mfderiv_restrictScalars_real hf (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t)
  have hmv : mvfderiv 𝓘(ℝ, ℂ) f (γ t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t) =
      γ.pullbackForm (mvfderiv 𝓘(ℂ) f) t := by
    change NormedSpace.fromTangentSpace (f (γ t))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t)) =
      NormedSpace.fromTangentSpace (f (γ t))
        (mfderiv 𝓘(ℂ) 𝓘(ℂ) f (γ t) ((tangentSpaceCastModel 𝓘(ℂ) (γ t)).symm
          (tangentSpaceCastModel 𝓘(ℝ, ℂ) (γ t) (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℂ) γ t))))
    rw [← hcast]
    rfl
  rwa [hmv] at hc

/-- Pullback of `df = mvfderiv 𝓘(ℂ) f` equals `deriv (f ∘ γ)`. -/
theorem pullbackForm_mvfderiv (γ : ClosedCurve X) {f : X → ℂ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t)
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (γ t)) :
    γ.pullbackForm (mvfderiv 𝓘(ℂ) f) t = deriv (f ∘ γ) t :=
  (γ.hasDerivAt_comp_mvfderiv hγ hf).deriv.symm

private lemma intervalIntegrable_pullbackForm_piece [IsManifold 𝓘(ℂ) 1 X]
    (γ : ClosedCurve X) {ω : TauCeti.RiemannSurface.OneForm X}
    (hω : ∀ x ∈ γ.trace, ω.HolomorphicAt x) {u v : ℝ} (huv : u < v)
    (hsub : Set.Icc u v ⊆ Set.Icc γ.a γ.b)
    (hpiece : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ (Set.Icc u v)) :
    IntervalIntegrable (γ.pullbackForm ω) MeasureTheory.volume u v := by
  have hmanR : IsManifold 𝓘(ℝ, ℂ) 1 X :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ) 1 X)
  let f : ℝ → ℂ := fun t ↦ ω (γ t) ((tangentSpaceCastModel 𝓘(ℂ) (γ t)).symm
    (tangentSpaceCastModel 𝓘(ℝ, ℂ) (γ t)
      (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, ℂ) γ (Set.Icc u v) t)))
  have hf_cont : ContinuousOn f (Set.Icc u v) := by
    intro t₀ ht₀
    let e := chartAt ℂ (γ t₀)
    let s := Set.Icc u v ∩ γ ⁻¹' e.source
    have he_max : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X :=
      IsManifold.chart_mem_maximalAtlas (γ t₀)
    have heR_max : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) 1 X :=
      IsManifold.maximalAtlas_subset_restrictScalars ℝ he_max
    have hpre : ∀ t ∈ s, γ ⁻¹' e.source ∈ 𝓝[Set.Icc u v] t := fun t ht ↦
      (hpiece.continuousOn t ht.1).preimage_mem_nhdsWithin (e.open_source.mem_nhds ht.2)
    have hd_within : ContDiffOn ℝ 1 (e ∘ γ) s := by
      have hm := (contMDiffOn_of_mem_maximalAtlas heR_max).comp
        (hpiece.mono Set.inter_subset_left) fun _ hx ↦ hx.2
      simpa [contMDiffOn_iff_contDiffOn] using hm
    have huniq : UniqueDiffOn ℝ s := fun t ht ↦
      (uniqueDiffOn_Icc huv t ht.1).mono_nhds (le_of_eq (nhdsWithin_inter_of_mem' (hpre t ht)).symm)
    have hfeq : Set.EqOn f (fun t ↦ ω.coeff e (e (γ t)) * derivWithin (e ∘ γ) s t) s := by
      intro t ht
      have hcoeff := (ω.coeff_eq_iff he_max ht.2).mp rfl
      have heC : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e (γ t) :=
        mdifferentiableAt_of_mem_maximalAtlas he_max ht.2
      have heR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (γ t) :=
        mdifferentiableAt_restrictScalars_real heC
      have hsub_vel : TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, ℂ) γ s t =
          TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, ℂ) γ (Set.Icc u v) t :=
        TauCeti.Manifold.curveVelocityWithin_subset Set.inter_subset_left (huniq t ht)
          (hpiece.mdifferentiableOn one_ne_zero t ht.1)
      have hvel := TauCeti.Manifold.curveVelocityWithin_map heR (huniq t ht)
        ((hpiece.mdifferentiableOn one_ne_zero t ht.1).mono Set.inter_subset_left)
      rw [hsub_vel, TauCeti.Manifold.curveVelocityWithin_eq_derivWithin] at hvel
      have hcast := mfderiv_restrictScalars_real heC
        (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, ℂ) γ (Set.Icc u v) t)
      dsimp only [f]
      rw [← hcoeff, smul_apply, smul_eq_mul]
      congr 1
      change NormedSpace.fromTangentSpace (e (γ t))
          (mfderiv 𝓘(ℂ) 𝓘(ℂ) e (γ t) ((tangentSpaceCastModel 𝓘(ℂ) (γ t)).symm
            (tangentSpaceCastModel 𝓘(ℝ, ℂ) (γ t)
              (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, ℂ) γ (Set.Icc u v) t)))) =
        derivWithin (e ∘ γ) s t
      rw [← hcast, ← hvel]
      rfl
    have ht₀s : t₀ ∈ s := ⟨ht₀, mem_chart_source ℂ (γ t₀)⟩
    have hhol₀ : ω.HolomorphicAt (γ t₀) := hω (γ t₀) (γ.apply_mem_trace (hsub ht₀))
    have hcont_coeff : ContinuousWithinAt (fun t ↦ ω.coeff e (e (γ t))) s t₀ := by
      have ha : ContinuousAt (ω.coeff e) (e (γ t₀)) :=
        ((ω.holomorphicAt_def (γ t₀)).mp hhol₀).continuousAt
      have hec : ContinuousAt e (γ t₀) := e.continuousAt (mem_chart_source ℂ (γ t₀))
      exact (ha.comp hec).continuousWithinAt.comp
        ((hpiece.continuousOn t₀ ht₀).mono Set.inter_subset_left) (Set.mapsTo_univ _ _)
    have hcont_deriv : ContinuousWithinAt (derivWithin (e ∘ γ) s) s t₀ :=
      (hd_within.derivWithin (m := 0) huniq le_rfl).continuousOn t₀ ht₀s
    have hprod : ContinuousWithinAt (fun t ↦ ω.coeff e (e (γ t)) * derivWithin (e ∘ γ) s t) s t₀ :=
      hcont_coeff.mul hcont_deriv
    exact (hprod.congr (fun _ ht ↦ hfeq ht)
      (hfeq ht₀s)).mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin (hpre t₀ ht₀s))
  refine (hf_cont.intervalIntegrable_of_Icc huv.le).congr_ae ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc,
    Set.uIoc_of_le huv.le]
  filter_upwards [compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton v)] with t htv ht_ioc
  simp only [f, pullbackForm, TauCeti.Manifold.curveVelocityWithin_of_mem_nhds
    (Icc_mem_nhds ht_ioc.1 (lt_of_le_of_ne ht_ioc.2 htv))]

/-- If a `1`-form `ω` is holomorphic at every point of `γ.trace`, its pullback along `γ` is
interval-integrable on `[γ.a, γ.b]`. -/
theorem intervalIntegrable_pullbackForm [IsManifold 𝓘(ℂ) 1 X] (γ : ClosedCurve X)
    {ω : TauCeti.RiemannSurface.OneForm X} (hω : ∀ x ∈ γ.trace, ω.HolomorphicAt x) :
    IntervalIntegrable (γ.pullbackForm ω) MeasureTheory.volume γ.a γ.b := by
  have hind := γ.piecewiseC1.induction_on
    (P := fun u v ↦ Set.Icc u v ⊆ Set.Icc γ.a γ.b →
      IntervalIntegrable (γ.pullbackForm ω) MeasureTheory.volume u v)
    (fun u v huv hpiece hsub ↦ intervalIntegrable_pullbackForm_piece γ hω huv hsub hpiece)
    (fun u v w huv hvw ih₁ ih₂ hsub ↦
      (ih₁ (Set.Subset.trans (Set.Icc_subset_Icc_right hvw.le) hsub)).trans
        (ih₂ (Set.Subset.trans (Set.Icc_subset_Icc_left huv.le) hsub)))
  exact hind Set.Subset.rfl

/-- Multiplying a `1`-form holomorphic on `γ.trace` by a function continuous on `γ.trace` preserves
interval integrability of the pullback. -/
theorem intervalIntegrable_pullbackForm_smul [IsManifold 𝓘(ℂ) 1 X] (γ : ClosedCurve X)
    {g : X → ℂ} {ω : TauCeti.RiemannSurface.OneForm X}
    (hg : ContinuousOn g γ.trace) (hω : ∀ x ∈ γ.trace, ω.HolomorphicAt x) :
    IntervalIntegrable (γ.pullbackForm (g • ω)) MeasureTheory.volume γ.a γ.b := by
  have hfun : γ.pullbackForm (g • ω) = fun t ↦ g (γ t) * γ.pullbackForm ω t := by
    ext t
    simp
  rw [hfun]
  have hcont : ContinuousOn (fun t ↦ g (γ t)) (Set.uIcc γ.a γ.b) := by
    rw [Set.uIcc_of_le γ.lt.le]
    exact hg.comp γ.continuousOn (fun t ht ↦ γ.apply_mem_trace ht)
  exact (γ.intervalIntegrable_pullbackForm hω).continuousOn_mul hcont

end Pullback

section Integral

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The contour integral `∫_γ ω` of a `1`-form `ω` along a closed contour `γ`. -/
def integral (ω : TauCeti.RiemannSurface.OneForm X) (γ : ClosedCurve X) : ℂ :=
  ∫ t in γ.a..γ.b, γ.pullbackForm ω t

/-- Definitional formula for `ClosedCurve.integral`. -/
theorem integral_def (ω : TauCeti.RiemannSurface.OneForm X) (γ : ClosedCurve X) :
    γ.integral ω = ∫ t in γ.a..γ.b, γ.pullbackForm ω t := by rfl

/-- Contour integrals depend only on the values of the `1`-form on `γ.trace`. -/
theorem integral_congr {γ : ClosedCurve X} {ω₁ ω₂ : TauCeti.RiemannSurface.OneForm X}
    (h : ∀ x ∈ γ.trace, ω₁ x = ω₂ x) :
    γ.integral ω₁ = γ.integral ω₂ := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le γ.lt.le] at ht
  simp only [pullbackForm, h (γ t) (γ.apply_mem_trace ht)]

/-- The contour integral of the zero `1`-form vanishes. -/
@[simp]
theorem integral_zero (γ : ClosedCurve X) :
    γ.integral 0 = 0 := by
  simp [integral_def]

/-- The contour integral is additive on `1`-forms holomorphic along `γ.trace`. -/
theorem integral_add [IsManifold 𝓘(ℂ) 1 X] {γ : ClosedCurve X}
    {ω₁ ω₂ : TauCeti.RiemannSurface.OneForm X}
    (h₁ : ∀ x ∈ γ.trace, ω₁.HolomorphicAt x) (h₂ : ∀ x ∈ γ.trace, ω₂.HolomorphicAt x) :
    γ.integral (ω₁ + ω₂) = γ.integral ω₁ + γ.integral ω₂ := by
  simp only [integral_def, pullbackForm_add]
  exact intervalIntegral.integral_add (γ.intervalIntegrable_pullbackForm h₁)
    (γ.intervalIntegrable_pullbackForm h₂)

/-- The contour integral commutes with differences of `1`-forms holomorphic along `γ.trace`. -/
theorem integral_sub [IsManifold 𝓘(ℂ) 1 X] {γ : ClosedCurve X}
    {ω₁ ω₂ : TauCeti.RiemannSurface.OneForm X}
    (h₁ : ∀ x ∈ γ.trace, ω₁.HolomorphicAt x) (h₂ : ∀ x ∈ γ.trace, ω₂.HolomorphicAt x) :
    γ.integral (ω₁ - ω₂) = γ.integral ω₁ - γ.integral ω₂ := by
  simp only [integral_def, pullbackForm_sub]
  exact intervalIntegral.integral_sub (γ.intervalIntegrable_pullbackForm h₁)
    (γ.intervalIntegrable_pullbackForm h₂)

/-- Negating a `1`-form negates its contour integral. -/
@[simp]
theorem integral_neg (ω : TauCeti.RiemannSurface.OneForm X) (γ : ClosedCurve X) :
    γ.integral (-ω) = -γ.integral ω := by
  simp [integral_def]

/-- Scaling a `1`-form by a complex constant scales its contour integral. -/
@[simp]
theorem integral_const_smul (c : ℂ) (ω : TauCeti.RiemannSurface.OneForm X) (γ : ClosedCurve X) :
    γ.integral (c • ω) = c * γ.integral ω := by
  simp [integral_def, intervalIntegral.integral_const_mul]

/-- The contour integral commutes with finite sums of `1`-forms holomorphic along `γ.trace`. -/
theorem integral_sum [IsManifold 𝓘(ℂ) 1 X] {ι : Type*} (s : Finset ι)
    (ω : ι → TauCeti.RiemannSurface.OneForm X) (γ : ClosedCurve X)
    (hω : ∀ i ∈ s, ∀ x ∈ γ.trace, (ω i).HolomorphicAt x) :
    γ.integral (∑ i ∈ s, ω i) = ∑ i ∈ s, γ.integral (ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, integral_add, ih]
    · intro j hj x hx
      exact hω j (Finset.mem_insert_of_mem hj) x hx
    · exact hω i (Finset.mem_insert_self i s)
    · intro x hx
      refine Finset.sum_induction (fun j ↦ ω j) (fun η ↦ η.HolomorphicAt x)
        (fun _ _ h₁ h₂ ↦ TauCeti.RiemannSurface.OneForm.HolomorphicAt.add h₁ h₂)
        (TauCeti.RiemannSurface.OneForm.holomorphicAt_zero x) ?_
      intro j hj
      exact hω j (Finset.mem_insert_of_mem hj) x hx

end Integral

end ClosedCurve

namespace ComplexCycle

section Integral

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The contour integral `∫_Γ ω` of a `1`-form `ω` over a complex `1`-cycle `Γ`, as a
`ℂ`-linear functional in `Γ`. -/
def integral (ω : TauCeti.RiemannSurface.OneForm X) : ComplexCycle X →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (ClosedCurve.integral ω)

/-- Definitional formula for `ComplexCycle.integral`. -/
theorem integral_def (ω : TauCeti.RiemannSurface.OneForm X) :
    integral ω = Finsupp.linearCombination ℂ (ClosedCurve.integral ω) := by rfl

/-- Expansion of a cycle integral as a weighted sum over `Γ.support`. -/
theorem integral_eq_sum_support (ω : TauCeti.RiemannSurface.OneForm X) (Γ : ComplexCycle X) :
    integral ω Γ = ∑ γ ∈ Γ.support, Γ γ * γ.integral ω := by
  simp only [integral_def, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]

/-- The integral over a single-contour cycle `c • γ` equals `c * γ.integral ω`. -/
@[simp]
theorem integral_single (ω : TauCeti.RiemannSurface.OneForm X) (γ : ClosedCurve X) (c : ℂ) :
    integral ω (Finsupp.single γ c) = c * γ.integral ω := by
  simp [integral_def]

/-- The cycle integral of the zero `1`-form vanishes. -/
@[simp]
theorem integral_zero (Γ : ComplexCycle X) :
    integral (0 : TauCeti.RiemannSurface.OneForm X) Γ = 0 := by
  simp [integral_eq_sum_support]

/-- The cycle integral is additive in `1`-forms holomorphic on `Γ.trace`. -/
theorem integral_add [IsManifold 𝓘(ℂ) 1 X] {Γ : ComplexCycle X}
    {ω₁ ω₂ : TauCeti.RiemannSurface.OneForm X}
    (h₁ : ∀ x ∈ Γ.trace, ω₁.HolomorphicAt x) (h₂ : ∀ x ∈ Γ.trace, ω₂.HolomorphicAt x) :
    integral (ω₁ + ω₂) Γ = integral ω₁ Γ + integral ω₂ Γ := by
  simp only [integral_eq_sum_support, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hsub : γ.trace ⊆ Γ.trace := fun _ hx ↦ mem_trace_iff.mpr ⟨γ, hγ, hx⟩
  rw [ClosedCurve.integral_add (fun x hx ↦ h₁ x (hsub hx)) (fun x hx ↦ h₂ x (hsub hx)), mul_add]

/-- The cycle integral commutes with differences of `1`-forms holomorphic on `Γ.trace`. -/
theorem integral_sub [IsManifold 𝓘(ℂ) 1 X] {Γ : ComplexCycle X}
    {ω₁ ω₂ : TauCeti.RiemannSurface.OneForm X}
    (h₁ : ∀ x ∈ Γ.trace, ω₁.HolomorphicAt x) (h₂ : ∀ x ∈ Γ.trace, ω₂.HolomorphicAt x) :
    integral (ω₁ - ω₂) Γ = integral ω₁ Γ - integral ω₂ Γ := by
  simp only [integral_eq_sum_support, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hsub : γ.trace ⊆ Γ.trace := fun _ hx ↦ mem_trace_iff.mpr ⟨γ, hγ, hx⟩
  rw [ClosedCurve.integral_sub (fun x hx ↦ h₁ x (hsub hx)) (fun x hx ↦ h₂ x (hsub hx)), mul_sub]

/-- Negating a `1`-form negates its cycle integral. -/
@[simp]
theorem integral_neg (ω : TauCeti.RiemannSurface.OneForm X) (Γ : ComplexCycle X) :
    integral (-ω) Γ = -integral ω Γ := by
  simp [integral_eq_sum_support, Finset.sum_neg_distrib]

/-- Scaling a `1`-form by a complex constant scales its cycle integral. -/
@[simp]
theorem integral_const_smul (c : ℂ) (ω : TauCeti.RiemannSurface.OneForm X)
    (Γ : ComplexCycle X) :
    integral (c • ω) Γ = c * integral ω Γ := by
  simp only [integral_eq_sum_support, ClosedCurve.integral_const_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The cycle integral commutes with finite sums of `1`-forms holomorphic on `Γ.trace`. -/
theorem integral_sum [IsManifold 𝓘(ℂ) 1 X] {ι : Type*} (s : Finset ι)
    (ω : ι → TauCeti.RiemannSurface.OneForm X) (Γ : ComplexCycle X)
    (hω : ∀ i ∈ s, ∀ x ∈ Γ.trace, (ω i).HolomorphicAt x) :
    integral (∑ i ∈ s, ω i) Γ = ∑ i ∈ s, integral (ω i) Γ := by
  simp only [integral_eq_sum_support]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hsub : γ.trace ⊆ Γ.trace := fun _ hx ↦ mem_trace_iff.mpr ⟨γ, hγ, hx⟩
  rw [ClosedCurve.integral_sum s ω γ (fun i hi x hx ↦ hω i hi x (hsub hx)), Finset.mul_sum]

/-- Cycle integrals depend only on the values of the `1`-form on `Γ.trace`. -/
theorem integral_congr {Γ : ComplexCycle X} {ω₁ ω₂ : TauCeti.RiemannSurface.OneForm X}
    (h : ∀ x ∈ Γ.trace, ω₁ x = ω₂ x) :
    integral ω₁ Γ = integral ω₂ Γ := by
  simp only [integral_eq_sum_support]
  refine Finset.sum_congr rfl fun γ hγ ↦ ?_
  have hsub : γ.trace ⊆ Γ.trace := fun _ hx ↦ mem_trace_iff.mpr ⟨γ, hγ, hx⟩
  rw [ClosedCurve.integral_congr (fun x hx ↦ h x (hsub hx))]

end Integral

end ComplexCycle

/-! ### 3. Exact `1`-form vanishing -/

namespace ClosedCurve

section ExactVanishing

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- **Exact `1`-form vanishing on closed contours**: if `f : X → ℂ` is holomorphic near every
point of `γ.trace`, then `∫_γ df = 0`. -/
theorem integral_mvfderiv_eq_zero (γ : ClosedCurve X) {f : X → ℂ}
    (hf : ∀ x ∈ γ.trace, ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    γ.integral (mvfderiv 𝓘(ℂ) f) = 0 := by
  have hint_all : IntervalIntegrable (γ.pullbackForm (mvfderiv 𝓘(ℂ) f)) MeasureTheory.volume
      γ.a γ.b :=
    γ.intervalIntegrable_pullbackForm fun x hx ↦
      TauCeti.RiemannSurface.OneForm.holomorphicAt_mvfderiv (hf x hx)
  have hind := γ.piecewiseC1.induction_on
    (P := fun u v ↦ Set.Icc u v ⊆ Set.Icc γ.a γ.b →
      ∫ t in u..v, γ.pullbackForm (mvfderiv 𝓘(ℂ) f) t = f (γ v) - f (γ u))
    (fun u v huv hpiece hsub ↦ by
      have hcont : ContinuousOn (f ∘ γ) (Set.Icc u v) := by
        have hf_cont : ∀ t ∈ Set.Icc u v, ContinuousAt f (γ t) := fun t ht ↦
          (hf (γ t) (γ.apply_mem_trace (hsub ht))).self_of_nhds.continuousAt
        exact fun t ht ↦ (hf_cont t ht).continuousWithinAt.comp (hpiece.continuousOn t ht)
          (Set.mapsTo_univ _ _)
      have hderiv : ∀ t ∈ Set.Ioo u v,
          HasDerivAt (f ∘ γ) (γ.pullbackForm (mvfderiv 𝓘(ℂ) f) t) t := fun t ht ↦ by
        have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t :=
          (hpiece.mdifferentiableOn one_ne_zero t (Set.Ioo_subset_Icc_self ht)).mdifferentiableAt
            (Icc_mem_nhds ht.1 ht.2)
        have hft : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (γ t) :=
          (hf (γ t) (γ.apply_mem_trace (hsub (Set.Ioo_subset_Icc_self ht)))).self_of_nhds
        exact γ.hasDerivAt_comp_mvfderiv hγt hft
      have hint : IntervalIntegrable (γ.pullbackForm (mvfderiv 𝓘(ℂ) f)) MeasureTheory.volume
          u v :=
        hint_all.mono_set (Set.uIcc_subset_uIcc
          (by simpa [Set.uIcc_of_le γ.lt.le] using hsub ⟨le_rfl, huv.le⟩)
          (by simpa [Set.uIcc_of_le γ.lt.le] using hsub ⟨huv.le, le_rfl⟩))
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv.le hcont hderiv hint)
    (fun u v w huv hvw ih₁ ih₂ hsub ↦ by
      have hsub₁ : Set.Icc u v ⊆ Set.Icc γ.a γ.b :=
        (Set.Icc_subset_Icc_right hvw.le).trans hsub
      have hsub₂ : Set.Icc v w ⊆ Set.Icc γ.a γ.b :=
        (Set.Icc_subset_Icc_left huv.le).trans hsub
      have hi₁ : IntervalIntegrable (γ.pullbackForm (mvfderiv 𝓘(ℂ) f)) MeasureTheory.volume
          u v :=
        hint_all.mono_set (Set.uIcc_subset_uIcc
          (by simpa [Set.uIcc_of_le γ.lt.le] using hsub₁ ⟨le_rfl, huv.le⟩)
          (by simpa [Set.uIcc_of_le γ.lt.le] using hsub₁ ⟨huv.le, le_rfl⟩))
      have hi₂ : IntervalIntegrable (γ.pullbackForm (mvfderiv 𝓘(ℂ) f)) MeasureTheory.volume
          v w :=
        hint_all.mono_set (Set.uIcc_subset_uIcc
          (by simpa [Set.uIcc_of_le γ.lt.le] using hsub₂ ⟨le_rfl, hvw.le⟩)
          (by simpa [Set.uIcc_of_le γ.lt.le] using hsub₂ ⟨hvw.le, le_rfl⟩))
      rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, ih₁ hsub₁, ih₂ hsub₂]
      ring)
  rw [integral_def, hind Set.Subset.rfl, γ.closed_apply, sub_self]

/-- Open-set formulation of exact `1`-form vanishing on closed contours. -/
theorem integral_mvfderiv_eq_zero_of_mdifferentiableOn (γ : ClosedCurve X) {U : Set X}
    (hU : IsOpen U) (hγU : γ.trace ⊆ U) {f : X → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) :
    γ.integral (mvfderiv 𝓘(ℂ) f) = 0 := by
  refine γ.integral_mvfderiv_eq_zero fun x hx ↦ ?_
  filter_upwards [hU.mem_nhds (hγU hx)] with y hy
  exact (hf y hy).mdifferentiableAt (hU.mem_nhds hy)

end ExactVanishing

end ClosedCurve

namespace ComplexCycle

section ExactVanishing

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- **Exact `1`-form vanishing on complex `1`-cycles**: if `f : X → ℂ` is holomorphic near every
point of `Γ.trace`, then `∫_Γ df = 0`. -/
theorem integral_mvfderiv_eq_zero (Γ : ComplexCycle X) {f : X → ℂ}
    (hf : ∀ x ∈ Γ.trace, ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    integral (mvfderiv 𝓘(ℂ) f) Γ = 0 := by
  rw [integral_eq_sum_support]
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  have hsub : γ.trace ⊆ Γ.trace := fun _ hx ↦ mem_trace_iff.mpr ⟨γ, hγ, hx⟩
  rw [γ.integral_mvfderiv_eq_zero (fun x hx ↦ hf x (hsub hx)), mul_zero]

/-- Open-set formulation of exact `1`-form vanishing on complex `1`-cycles. -/
theorem integral_mvfderiv_eq_zero_of_mdifferentiableOn (Γ : ComplexCycle X) {U : Set X}
    (hU : IsOpen U) (hΓU : Γ.trace ⊆ U) {f : X → ℂ}
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) :
    integral (mvfderiv 𝓘(ℂ) f) Γ = 0 := by
  refine Γ.integral_mvfderiv_eq_zero fun x hx ↦ ?_
  filter_upwards [hU.mem_nhds (hΓU hx)] with y hy
  exact (hf y hy).mdifferentiableAt (hU.mem_nhds hy)

end ExactVanishing

end ComplexCycle

/-! ### 4. Small chart-circle residue theorem -/

namespace ClosedCurve

section Residue

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- **Small chart-circle residue theorem**: if `ω` is meromorphic at `x₀` and holomorphic on
the punctured coordinate disc around `e x₀`, then the contour integral of `ω` over the chart
circle `ClosedCurve.ofChartCircle e he hr hball` equals `2πi · ω.residue x₀`. -/
theorem integral_ofChartCircle_eq_two_pi_I_mul_residue
    (e : OpenPartialHomeomorph X ℂ) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    {x₀ : X} (hx₀ : x₀ ∈ e.source) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (e x₀) r ⊆ e.target)
    {ω : TauCeti.RiemannSurface.OneForm X} (hmero : ω.MeromorphicAt x₀)
    (hhol : ∀ y ∈ e.symm '' (Metric.closedBall (e x₀) r \ {e x₀}), ω.HolomorphicAt y) :
    (ofChartCircle e he hr hball).integral ω = 2 * Real.pi * Complex.I * ω.residue x₀ := by
  let γ := ofChartCircle e he hr hball
  have heR : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) 1 X :=
    IsManifold.maximalAtlas_subset_restrictScalars ℝ he
  have hcomp_eq : e ∘ γ = circleMap (e x₀) r := by
    ext t
    have htgt : circleMap (e x₀) r t ∈ e.target :=
      hball (circleMap_mem_closedBall (e x₀) hr.le t)
    change e (γ t) = circleMap (e x₀) r t
    rw [ofChartCircle_apply_eq_circleMap]
    exact e.right_inv htgt
  have hint_eq : γ.integral ω = ∮ z in C(e x₀, r), ω.coeff e z := by
    rw [integral_def, ofChartCircle_a, ofChartCircle_b, circleIntegral]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have htgt : circleMap (e x₀) r t ∈ e.target :=
      hball (circleMap_mem_closedBall (e x₀) hr.le t)
    have hsrc : γ t ∈ e.source := by
      rw [ofChartCircle_apply_eq_circleMap]
      exact e.map_target htgt
    have hγt : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ t := by
      have hcirc_diff : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (circleMap (e x₀) r) t :=
        ((contDiff_circleMap (e x₀) r).contMDiff.mdifferentiable one_ne_zero t)
      have he_symm_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm (circleMap (e x₀) r t) :=
        mdifferentiableAt_symm_of_mem_maximalAtlas heR htgt
      have heq_fun : ⇑γ = e.symm ∘ circleMap (e x₀) r := by
        ext s
        exact ofChartCircle_apply_eq_circleMap e he hr hball s
      rw [heq_fun]
      exact he_symm_diff.comp t hcirc_diff
    have hzt : e (γ t) = circleMap (e x₀) r t := congr_fun hcomp_eq t
    rw [γ.pullbackForm_eq_coeff_mul_deriv ω he hγt hsrc, hcomp_eq, hzt, smul_eq_mul, mul_comm]
  have hf_mero : MeromorphicOn (ω.coeff e) (Metric.closedBall (e x₀) r) := by
    intro z hz
    by_cases hzx : z = e x₀
    · subst hzx
      exact (ω.meromorphicAt_iff_of_mem_maximalAtlas he hx₀).mp hmero
    · have hz_diff : z ∈ Metric.closedBall (e x₀) r \ {e x₀} := ⟨hz, hzx⟩
      have hysrc : e.symm z ∈ e.source := e.map_target (hball hz)
      have hana := (ω.holomorphicAt_iff_of_mem_maximalAtlas he hysrc).mp
        (hhol (e.symm z) ⟨z, hz_diff, rfl⟩)
      rw [e.right_inv (hball hz)] at hana
      exact hana.meromorphicAt
  have hS : (({e x₀} : Finset ℂ) : Set ℂ) ⊆ Metric.ball (e x₀) r := by
    intro z hz
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz
    subst hz
    exact Metric.mem_ball_self hr
  have hsupp : ∀ z ∈ Metric.closedBall (e x₀) r,
      _root_.meromorphicOrderAt (ω.coeff e) z < 0 → z ∈ ({e x₀} : Finset ℂ) := by
    intro z hz hord
    by_contra hzx
    have hne : z ≠ e x₀ := by simpa using hzx
    have hysrc : e.symm z ∈ e.source := e.map_target (hball hz)
    have hana := (ω.holomorphicAt_iff_of_mem_maximalAtlas he hysrc).mp
      (hhol (e.symm z) ⟨z, ⟨hz, hne⟩, rfl⟩)
    rw [e.right_inv (hball hz)] at hana
    exact not_le_of_gt hord hana.meromorphicOrderAt_nonneg
  rw [hint_eq, TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
    hr {e x₀} hf_mero hS hsupp, Finset.sum_singleton,
    ω.residue_eq_of_mem_maximalAtlas he hx₀]

end Residue

end ClosedCurve

/-! ### 5. Differentiation under the contour integral -/

namespace ClosedCurve

section Differentiation

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **Dominated Leibniz rule for closed contour integrals**: differentiates `z ↦ γ.integral (ω z)`
at `z₀` under interval integrability of `γ.pullbackForm (ω z)` and domination of the derivative
`γ.pullbackForm (ω' z)` by an interval-integrable bound. -/
theorem hasDerivAt_integral_of_dominated (γ : ClosedCurve X)
    {ω ω' : ℂ → TauCeti.RiemannSurface.OneForm X} {z₀ : ℂ} {s : Set ℂ} {bound : ℝ → ℝ}
    (hs : s ∈ 𝓝 z₀)
    (h_int : ∀ z ∈ s, IntervalIntegrable (γ.pullbackForm (ω z)) MeasureTheory.volume γ.a γ.b)
    (h_bound_int : IntervalIntegrable bound MeasureTheory.volume γ.a γ.b)
    (h_bound : ∀ t ∈ Set.Icc γ.a γ.b, ∀ z ∈ s, ‖γ.pullbackForm (ω' z) t‖ ≤ bound t)
    (h_diff : ∀ t ∈ Set.Icc γ.a γ.b, ∀ z ∈ s,
      HasDerivAt (fun w ↦ γ.pullbackForm (ω w) t) (γ.pullbackForm (ω' z) t) z) :
    HasDerivAt (fun z ↦ γ.integral (ω z)) (γ.integral (ω' z₀)) z₀ := by
  have hF_meas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun t ↦ γ.pullbackForm (ω z) t)
        (MeasureTheory.volume.restrict (Ι γ.a γ.b)) := by
    filter_upwards [hs] with z hz
    rw [Set.uIoc_of_le γ.lt.le]
    exact (h_int z hz).1.aestronglyMeasurable
  have hF_int : IntervalIntegrable (fun t ↦ γ.pullbackForm (ω z₀) t)
      MeasureTheory.volume γ.a γ.b :=
    h_int z₀ (mem_of_mem_nhds hs)
  have hF'_meas : AEStronglyMeasurable (fun t ↦ γ.pullbackForm (ω' z₀) t)
      (MeasureTheory.volume.restrict (Ι γ.a γ.b)) := by
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    let hseq : ℕ → ℂ := fun n ↦ ((N + n + 1 : ℕ) : ℂ)⁻¹
    let gseq : ℕ → ℝ → ℂ := fun n t ↦
      (hseq n)⁻¹ * (γ.pullbackForm (ω (z₀ + hseq n)) t - γ.pullbackForm (ω z₀) t)
    have hseq_ne : ∀ n, hseq n ≠ 0 := fun n ↦
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    have hseq_mem : ∀ n, z₀ + hseq n ∈ s := fun n ↦ by
      refine hδs ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      dsimp only [hseq]
      rw [norm_inv, Complex.norm_natCast]
      have hle : (N : ℝ) + 1 ≤ (N + n + 1 : ℕ) := by
        push_cast
        linarith
      exact lt_of_le_of_lt
        ((one_div _).symm.trans_le (one_div_le_one_div_of_le (by positivity) hle)) hN
    have hg_meas : ∀ n, AEStronglyMeasurable (gseq n)
        (MeasureTheory.volume.restrict (Ι γ.a γ.b)) := fun n ↦ by
      rw [Set.uIoc_of_le γ.lt.le]
      exact (((h_int _ (hseq_mem n)).1.aestronglyMeasurable.sub
        hF_int.1.aestronglyMeasurable).const_mul _)
    have htend_z : Tendsto (fun n ↦ z₀ + hseq n) atTop (𝓝[≠] z₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ by simp [hseq_ne n]⟩
      have h0 : Tendsto hseq atTop (𝓝 (0 : ℂ)) := by
        have hreal : Tendsto (fun n : ℕ ↦ ((N + n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
            ((tendsto_add_atTop_nat (N + 1)).congr fun n ↦ by ring))
        refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr fun n ↦ ?_
        simp [hseq]
      simpa using tendsto_const_nhds.add h0
    have hlim : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ι γ.a γ.b)),
        Tendsto (fun n ↦ gseq n t) atTop (𝓝 (γ.pullbackForm (ω' z₀) t)) := by
      refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_
      have htIcc : t ∈ Set.Icc γ.a γ.b :=
        Set.Ioc_subset_Icc_self (Set.uIoc_of_le γ.lt.le ▸ ht)
      have hslope := (hasDerivAt_iff_tendsto_slope.mp
        (h_diff t htIcc z₀ (mem_of_mem_nhds hs))).comp htend_z
      refine hslope.congr fun n ↦ ?_
      simp [gseq, slope_def_field, add_sub_cancel_left, div_eq_inv_mul]
    exact aestronglyMeasurable_of_tendsto_ae atTop hg_meas hlim
  have hb : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Ι γ.a γ.b → ∀ z ∈ s, ‖γ.pullbackForm (ω' z) t‖ ≤ bound t :=
    Eventually.of_forall fun t ht z hz ↦
      h_bound t (Set.Ioc_subset_Icc_self (Set.uIoc_of_le γ.lt.le ▸ ht)) z hz
  have hd : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Ι γ.a γ.b → ∀ z ∈ s,
        HasDerivAt (fun w ↦ γ.pullbackForm (ω w) t) (γ.pullbackForm (ω' z) t) z :=
    Eventually.of_forall fun t ht z hz ↦
      h_diff t (Set.Ioc_subset_Icc_self (Set.uIoc_of_le γ.lt.le ▸ ht)) z hz
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas hb h_bound_int hd).2

/-- **Locally-bounded Leibniz rule for closed contour integrals**: differentiates
`z ↦ γ.integral (ω z)` at `z₀` when the derivative `γ.pullbackForm (ω' z)` is uniformly bounded
on `Set.Icc γ.a γ.b` for `z` in a neighborhood of `z₀`. -/
theorem hasDerivAt_integral (γ : ClosedCurve X)
    {ω ω' : ℂ → TauCeti.RiemannSurface.OneForm X} {z₀ : ℂ} {s : Set ℂ} {C : ℝ}
    (hs : s ∈ 𝓝 z₀)
    (h_int : ∀ z ∈ s, IntervalIntegrable (γ.pullbackForm (ω z)) MeasureTheory.volume γ.a γ.b)
    (h_bound : ∀ t ∈ Set.Icc γ.a γ.b, ∀ z ∈ s, ‖γ.pullbackForm (ω' z) t‖ ≤ C)
    (h_diff : ∀ t ∈ Set.Icc γ.a γ.b, ∀ z ∈ s,
      HasDerivAt (fun w ↦ γ.pullbackForm (ω w) t) (γ.pullbackForm (ω' z) t) z) :
    HasDerivAt (fun z ↦ γ.integral (ω z)) (γ.integral (ω' z₀)) z₀ :=
  γ.hasDerivAt_integral_of_dominated hs h_int intervalIntegrable_const h_bound h_diff

/-- **Cauchy-kernel differentiation on a closed contour**: if `f` and `ζ` are continuous on
`γ.trace`, `ω₀` is holomorphic on `γ.trace`, and `z₀ ∉ ζ '' γ.trace`, then
`z ↦ γ.integral (fun x ↦ (f x / (ζ x - z)) • ω₀ x)` has derivative
`γ.integral (fun x ↦ (f x / (ζ x - z₀) ^ 2) • ω₀ x)` at `z₀`. -/
theorem hasDerivAt_integral_smul_inv_sub [IsManifold 𝓘(ℂ) 1 X] (γ : ClosedCurve X)
    {f ζ : X → ℂ} {ω₀ : TauCeti.RiemannSurface.OneForm X} {z₀ : ℂ}
    (hf : ContinuousOn f γ.trace) (hω₀ : ∀ x ∈ γ.trace, ω₀.HolomorphicAt x)
    (hζ : ContinuousOn ζ γ.trace) (hz₀ : z₀ ∉ ζ '' γ.trace) :
    HasDerivAt (fun z ↦ γ.integral (fun x ↦ (f x / (ζ x - z)) • ω₀ x))
      (γ.integral (fun x ↦ (f x / (ζ x - z₀) ^ 2) • ω₀ x)) z₀ := by
  have himg_closed : IsClosed (ζ '' γ.trace) :=
    (γ.isCompact_trace.image_of_continuousOn hζ).isClosed
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp himg_closed.isOpen_compl z₀ hz₀
  let s : Set ℂ := Metric.ball z₀ (r / 2)
  have hs : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ (half_pos hr)
  have hdist : ∀ z ∈ s, ∀ x ∈ γ.trace, r / 2 ≤ ‖ζ x - z‖ := by
    intro z hz x hx
    have hzx : r ≤ dist (ζ x) z₀ := by
      by_contra hlt
      exact hball (Metric.mem_ball.mpr (not_le.mp hlt)) ⟨x, hx, rfl⟩
    have htri := dist_triangle (ζ x) z z₀
    rw [Metric.mem_ball] at hz
    rw [← dist_eq_norm]
    linarith
  have hne : ∀ z ∈ s, ∀ x ∈ γ.trace, ζ x - z ≠ 0 := fun z hz x hx ↦
    norm_pos_iff.mp (lt_of_lt_of_le (half_pos hr) (hdist z hz x hx))
  obtain ⟨M, hM⟩ := γ.isCompact_trace.exists_bound_of_continuousOn hf
  have h_int : ∀ z ∈ s, IntervalIntegrable
      (γ.pullbackForm (fun x ↦ (f x / (ζ x - z)) • ω₀ x)) MeasureTheory.volume γ.a γ.b := by
    intro z hz
    have hcont : ContinuousOn (fun x ↦ f x / (ζ x - z)) γ.trace :=
      hf.div (hζ.sub continuousOn_const) (fun x hx ↦ hne z hz x hx)
    exact γ.intervalIntegrable_pullbackForm_smul hcont hω₀
  have h_bound_int : IntervalIntegrable
      (fun t ↦ (max M 0 / (r / 2) ^ 2) * ‖γ.pullbackForm ω₀ t‖)
      MeasureTheory.volume γ.a γ.b :=
    (γ.intervalIntegrable_pullbackForm hω₀).norm.const_mul _
  have h_bound : ∀ t ∈ Set.Icc γ.a γ.b, ∀ z ∈ s,
      ‖γ.pullbackForm (fun x ↦ (f x / (ζ x - z) ^ 2) • ω₀ x) t‖ ≤
        (max M 0 / (r / 2) ^ 2) * ‖γ.pullbackForm ω₀ t‖ := by
    intro t ht z hz
    have hxt : γ t ∈ γ.trace := γ.apply_mem_trace ht
    have hpb : γ.pullbackForm (fun x ↦ (f x / (ζ x - z) ^ 2) • ω₀ x) t =
        (f (γ t) / (ζ (γ t) - z) ^ 2) * γ.pullbackForm ω₀ t :=
      γ.pullbackForm_smul (fun x ↦ f x / (ζ x - z) ^ 2) ω₀ t
    rw [hpb, norm_mul, norm_div, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hnum : ‖f (γ t)‖ ≤ max M 0 := (hM (γ t) hxt).trans (le_max_left M 0)
    have hden : (r / 2) ^ 2 ≤ ‖ζ (γ t) - z‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hdist z hz (γ t) hxt) 2
    exact div_le_div₀ (le_max_right M 0) hnum (by positivity) hden
  have h_diff : ∀ t ∈ Set.Icc γ.a γ.b, ∀ z ∈ s,
      HasDerivAt (fun w ↦ γ.pullbackForm (fun x ↦ (f x / (ζ x - w)) • ω₀ x) t)
        (γ.pullbackForm (fun x ↦ (f x / (ζ x - z) ^ 2) • ω₀ x) t) z := by
    intro t ht z hz
    have hxt : γ t ∈ γ.trace := γ.apply_mem_trace ht
    have hsub : HasDerivAt (fun w : ℂ ↦ ζ (γ t) - w) (-1) z :=
      (hasDerivAt_id z).const_sub (ζ (γ t))
    have hinv : HasDerivAt (fun w : ℂ ↦ (ζ (γ t) - w)⁻¹) (1 / (ζ (γ t) - z) ^ 2) z := by
      have hinv' := hsub.inv (hne z hz (γ t) hxt)
      rw [neg_neg] at hinv'
      exact hinv'
    have hker : HasDerivAt (fun w : ℂ ↦ f (γ t) / (ζ (γ t) - w))
        (f (γ t) / (ζ (γ t) - z) ^ 2) z := by
      simpa [div_eq_mul_inv] using hinv.const_mul (f (γ t))
    have htot := hker.mul_const (γ.pullbackForm ω₀ t)
    convert htot using 1
    · ext w
      exact γ.pullbackForm_smul (fun x ↦ f x / (ζ x - w)) ω₀ t
    · exact γ.pullbackForm_smul (fun x ↦ f x / (ζ x - z) ^ 2) ω₀ t
  exact γ.hasDerivAt_integral_of_dominated hs h_int h_bound_int h_bound h_diff

end Differentiation

end ClosedCurve

namespace ComplexCycle

section Differentiation

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **Dominated Leibniz rule for complex `1`-cycle integrals**: differentiates
`z ↦ ComplexCycle.integral (ω z) Γ` at `z₀` when each contour in `Γ.support` satisfies the
dominated pullback differentiation hypotheses. -/
theorem hasDerivAt_integral_of_dominated (Γ : ComplexCycle X)
    {ω ω' : ℂ → TauCeti.RiemannSurface.OneForm X} {z₀ : ℂ} {s : Set ℂ}
    {bound : ClosedCurve X → ℝ → ℝ} (hs : s ∈ 𝓝 z₀)
    (h_int : ∀ γ ∈ Γ.support, ∀ z ∈ s,
      IntervalIntegrable (γ.pullbackForm (ω z)) MeasureTheory.volume γ.a γ.b)
    (h_bound_int : ∀ γ ∈ Γ.support,
      IntervalIntegrable (bound γ) MeasureTheory.volume γ.a γ.b)
    (h_bound : ∀ γ ∈ Γ.support, ∀ t ∈ Set.Icc γ.a γ.b, ∀ z ∈ s,
      ‖γ.pullbackForm (ω' z) t‖ ≤ bound γ t)
    (h_diff : ∀ γ ∈ Γ.support, ∀ t ∈ Set.Icc γ.a γ.b, ∀ z ∈ s,
      HasDerivAt (fun w ↦ γ.pullbackForm (ω w) t) (γ.pullbackForm (ω' z) t) z) :
    HasDerivAt (fun z ↦ integral (ω z) Γ) (integral (ω' z₀) Γ) z₀ := by
  have hfun : (fun z ↦ integral (ω z) Γ) =
      fun z ↦ ∑ γ ∈ Γ.support, Γ γ * γ.integral (ω z) := by
    ext z
    exact integral_eq_sum_support (ω z) Γ
  rw [hfun, integral_eq_sum_support (ω' z₀) Γ]
  refine HasDerivAt.fun_sum fun γ hγ ↦ ?_
  exact (γ.hasDerivAt_integral_of_dominated hs (h_int γ hγ) (h_bound_int γ hγ)
    (h_bound γ hγ) (h_diff γ hγ)).const_mul (Γ γ)

/-- **Locally-bounded Leibniz rule for complex `1`-cycle integrals**: differentiates
`z ↦ ComplexCycle.integral (ω z) Γ` at `z₀` when the derivative `γ.pullbackForm (ω' z)` is
uniformly bounded across `Γ.support` on a neighborhood of `z₀`. -/
theorem hasDerivAt_integral (Γ : ComplexCycle X)
    {ω ω' : ℂ → TauCeti.RiemannSurface.OneForm X} {z₀ : ℂ} {s : Set ℂ} {C : ℝ}
    (hs : s ∈ 𝓝 z₀)
    (h_int : ∀ γ ∈ Γ.support, ∀ z ∈ s,
      IntervalIntegrable (γ.pullbackForm (ω z)) MeasureTheory.volume γ.a γ.b)
    (h_bound : ∀ γ ∈ Γ.support, ∀ t ∈ Set.Icc γ.a γ.b, ∀ z ∈ s,
      ‖γ.pullbackForm (ω' z) t‖ ≤ C)
    (h_diff : ∀ γ ∈ Γ.support, ∀ t ∈ Set.Icc γ.a γ.b, ∀ z ∈ s,
      HasDerivAt (fun w ↦ γ.pullbackForm (ω w) t) (γ.pullbackForm (ω' z) t) z) :
    HasDerivAt (fun z ↦ integral (ω z) Γ) (integral (ω' z₀) Γ) z₀ :=
  Γ.hasDerivAt_integral_of_dominated hs h_int (fun _ _ ↦ intervalIntegrable_const) h_bound h_diff

/-- **Cauchy-kernel differentiation on a complex `1`-cycle**: if `f` and `ζ` are continuous on
`Γ.trace`, `ω₀` is holomorphic on `Γ.trace`, and `z₀ ∉ ζ '' Γ.trace`, then
`z ↦ ComplexCycle.integral (fun x ↦ (f x / (ζ x - z)) • ω₀ x) Γ` has derivative
`ComplexCycle.integral (fun x ↦ (f x / (ζ x - z₀) ^ 2) • ω₀ x) Γ` at `z₀`. -/
theorem hasDerivAt_integral_smul_inv_sub [IsManifold 𝓘(ℂ) 1 X] (Γ : ComplexCycle X)
    {f ζ : X → ℂ} {ω₀ : TauCeti.RiemannSurface.OneForm X} {z₀ : ℂ}
    (hf : ContinuousOn f Γ.trace) (hω₀ : ∀ x ∈ Γ.trace, ω₀.HolomorphicAt x)
    (hζ : ContinuousOn ζ Γ.trace) (hz₀ : z₀ ∉ ζ '' Γ.trace) :
    HasDerivAt (fun z ↦ integral (fun x ↦ (f x / (ζ x - z)) • ω₀ x) Γ)
      (integral (fun x ↦ (f x / (ζ x - z₀) ^ 2) • ω₀ x) Γ) z₀ := by
  have hfun : (fun z ↦ integral (fun x ↦ (f x / (ζ x - z)) • ω₀ x) Γ) =
      fun z ↦ ∑ γ ∈ Γ.support, Γ γ * γ.integral (fun x ↦ (f x / (ζ x - z)) • ω₀ x) := by
    ext z
    exact integral_eq_sum_support _ Γ
  rw [hfun, integral_eq_sum_support _ Γ]
  refine HasDerivAt.fun_sum fun γ hγ ↦ ?_
  have hsub : γ.trace ⊆ Γ.trace := fun _ hx ↦ mem_trace_iff.mpr ⟨γ, hγ, hx⟩
  have hzγ : z₀ ∉ ζ '' γ.trace := fun ⟨x, hx, hxz⟩ ↦ hz₀ ⟨x, hsub hx, hxz⟩
  exact (γ.hasDerivAt_integral_smul_inv_sub (hf.mono hsub) (fun x hx ↦ hω₀ x (hsub hx))
    (hζ.mono hsub) hzγ).const_mul (Γ γ)

end Differentiation

end ComplexCycle

/-! ### 6. Nontriviality witness on `ℂ` -/

namespace ClosedCurve

section Witness

/-- Nontriviality witness: integrating `z⁻¹ dz` over the unit circle in `ℂ` yields `2πi`. -/
theorem integral_unitCircle_inv_dz :
    (ofChartCircle (OpenPartialHomeomorph.refl ℂ)
        (StructureGroupoid.id_mem_maximalAtlas (contDiffGroupoid 1 𝓘(ℂ))) (x₀ := (0 : ℂ))
        one_pos (Set.subset_univ _)).integral
      ((fun z : ℂ ↦ z⁻¹) • mvfderiv 𝓘(ℂ) (id : ℂ → ℂ)) =
      2 * Real.pi * Complex.I := by
  let ω : TauCeti.RiemannSurface.OneForm ℂ := (fun z : ℂ ↦ z⁻¹) • mvfderiv 𝓘(ℂ) (id : ℂ → ℂ)
  have hmero : ω.MeromorphicAt (0 : ℂ) := by
    have hm_inv : TauCeti.RiemannSurface.MeromorphicAt (fun z : ℂ ↦ z⁻¹) (0 : ℂ) := by
      rw [TauCeti.RiemannSurface.meromorphicAt_def, chartAt_self_eq]
      exact (analyticAt_id (𝕜 := ℂ) (z := 0)).meromorphicAt.inv
    have hm_dz : TauCeti.RiemannSurface.OneForm.HolomorphicAt
        (mvfderiv 𝓘(ℂ) (id : ℂ → ℂ)) (0 : ℂ) :=
      TauCeti.RiemannSurface.OneForm.holomorphicAt_mvfderiv
        (Eventually.of_forall fun _ ↦ mdifferentiableAt_id)
    exact TauCeti.RiemannSurface.OneForm.MeromorphicAt.smul hm_inv hm_dz.meromorphicAt
  have hhol : ∀ y ∈ (OpenPartialHomeomorph.refl ℂ).symm ''
      (Metric.closedBall (OpenPartialHomeomorph.refl ℂ (0 : ℂ)) 1 \
        {OpenPartialHomeomorph.refl ℂ (0 : ℂ)}), ω.HolomorphicAt y := by
    rintro y ⟨w, ⟨_, hne⟩, rfl⟩
    have hy0 : (w : ℂ) ≠ 0 := by simpa using hne
    rw [TauCeti.RiemannSurface.OneForm.holomorphicAt_def, chartAt_self_eq,
      TauCeti.RiemannSurface.OneForm.coeff_smul]
    have hcoeff : TauCeti.RiemannSurface.OneForm.coeff (mvfderiv 𝓘(ℂ) (id : ℂ → ℂ))
        (OpenPartialHomeomorph.refl ℂ) = fun _ : ℂ ↦ (1 : ℂ) := by
      ext z
      rw [TauCeti.RiemannSurface.OneForm.coeff_mvfderiv
        (StructureGroupoid.id_mem_maximalAtlas (contDiffGroupoid 1 𝓘(ℂ))) (Set.mem_univ z)]
      simp
    have hprod : ((fun z : ℂ ↦ z⁻¹) ∘ (OpenPartialHomeomorph.refl ℂ).symm) *
        (fun _ : ℂ ↦ (1 : ℂ)) = fun z : ℂ ↦ z⁻¹ := by
      ext z
      simp
    rw [hcoeff, hprod]
    exact (analyticAt_id (𝕜 := ℂ) (z := w)).inv hy0
  have hres : ω.residue (0 : ℂ) = 1 := by
    have hm_id : TauCeti.RiemannSurface.MeromorphicAt (id : ℂ → ℂ) (0 : ℂ) := by
      rw [TauCeti.RiemannSurface.meromorphicAt_def, chartAt_self_eq]
      exact (analyticAt_id (𝕜 := ℂ) (z := 0)).meromorphicAt
    have hord_id : TauCeti.RiemannSurface.meromorphicOrderAt (id : ℂ → ℂ) (0 : ℂ) = (1 : ℤ) := by
      rw [TauCeti.RiemannSurface.meromorphicOrderAt_def, chartAt_self_eq]
      simp
    simpa [ω, Pi.inv_def] using
      TauCeti.RiemannSurface.OneForm.residue_inv_smul_mvfderiv hm_id hord_id
  rw [integral_ofChartCircle_eq_two_pi_I_mul_residue (OpenPartialHomeomorph.refl ℂ)
    (StructureGroupoid.id_mem_maximalAtlas (contDiffGroupoid 1 𝓘(ℂ))) (Set.mem_univ (0 : ℂ))
    one_pos (Set.subset_univ _) hmero hhol, hres, mul_one]

/-- The integral of `z⁻¹ dz` over the unit circle in `ℂ` is nonzero. -/
theorem integral_unitCircle_inv_dz_ne_zero :
    (ofChartCircle (OpenPartialHomeomorph.refl ℂ)
        (StructureGroupoid.id_mem_maximalAtlas (contDiffGroupoid 1 𝓘(ℂ))) (x₀ := (0 : ℂ))
        one_pos (Set.subset_univ _)).integral
      ((fun z : ℂ ↦ z⁻¹) • mvfderiv 𝓘(ℂ) (id : ℂ → ℂ)) ≠ 0 := by
  rw [integral_unitCircle_inv_dz]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero

end Witness

end ClosedCurve

end RiemannSurface

end
