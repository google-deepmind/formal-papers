/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
public import TauCeti.MeasureTheory.Integral.CurveIntegral.Rectifiable
public import TauCeti.Topology.JordanCurve.Length
public import TauCeti.Topology.MetricSpace.Arclength.SimpleClosed

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.DerivComp
import TauCeti.MeasureTheory.Function.AreaFormula.Curve
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousSubstitution.Basic

/-!
# Rectifiable Paths and Cantor-Safe Contour Integration

This module develops the foundational theory (under standard Lean axioms) of general
bounded-variation rectifiable paths, Cantor-safe arc-length measures, and Banach-space-valued
contour integrals on planar curves. Jordan curves, Lavrentiev (chord-arc) Ahlfors–David
regularity, Carathéodory's theorem, and Cauchy–Goursat live in
`PaperLib.Analysis.Complex.SmirnovDomains.Jordan`; bounded analytic functions $H^\infty(\Omega)$,
Stolz cones, outer functions, the Smirnov class $E^1(\Omega)$, and Smirnov domains live in
`PaperLib.Analysis.Complex.SmirnovDomains.Class`.

## Design note: Cantor-safe arc-length measure and contour integration

A continuous closed curve of bounded variation $\gamma : [a, b] \to \mathbb{C}$ can satisfy
$\gamma'(t) = 0$ Lebesgue-almost everywhere while tracing a genuine Jordan curve (for instance,
$\gamma(t) = e^{2\pi i \psi(t)}$ where $\psi : [0, 1] \to [0, 1]$ is Minkowski's strictly
increasing singular $?$-function). Defining arc-length measure or contour integrals directly via the
raw parameter derivative $\gamma'(t)\,dt$ on $[a, b]$ would collapse both to zero on such a curve.
Instead, following `TauCeti.rectifiableCurveIntegral`,
`PaperLib.SmirnovDomains.paramArcLengthMeasure`,
`PaperLib.SmirnovDomains.arcLengthMeasure`, `PaperLib.SmirnovDomains.contourIntegral`, and
`PaperLib.SmirnovDomains.ContourIntegrable` are defined
via Mathlib's unit-speed `naturalParameterization γ (Icc a b) a` on `[0, pathLength γ a b]`.

For absolutely continuous (in particular Lipschitz) parametrizations, we prove exact compatibility
theorems (`arcLengthMeasure_eq_of_absolutelyContinuousOnInterval`,
`contourIntegrable_iff_of_absolutelyContinuousOnInterval`,
`contourIntegral_eq_intervalIntegral_of_absolutelyContinuousOnInterval`, and their
`LipschitzOnWith` specializations) recovering the classical parameter-derivative formulas.

## Main declarations

* `PaperLib.SmirnovDomains.IsRectifiablePath`, `PaperLib.SmirnovDomains.pathLength`,
  `PaperLib.SmirnovDomains.paramArcLengthMeasure`,
  `PaperLib.SmirnovDomains.arcLengthMeasure`: bounded-variation rectifiable paths, total-variation
  length, and
  Cantor-safe arc-length measures with finiteness and trace support.
* `PaperLib.SmirnovDomains.contourIntegral`, `PaperLib.SmirnovDomains.ContourIntegrable`,
  `PaperLib.SmirnovDomains.reversePath`:
  Banach-space-valued contour integration, linearity, continuous linear map commutation,
  essential-supremum bounds (`norm_contourIntegral_le_essSup`), monotone/antitone reparametrization
  invariance, orientation reversal, adjacent-interval additivity, fundamental theorem of calculus
  along BV curves, and absolutely-continuous / Lipschitz parameter formulas.

## References

* Maria F. Gamal', *On existence of hyperinvariant subspaces for quasinilpotent operators with a
  nonsymmetry in the growth of the resolvent*, arXiv:2404.04348 (2024) (source licensed under CC
  BY 4.0).
-/

public section

namespace PaperLib.SmirnovDomains

open _root_.Complex

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. General BV Rectifiable Paths and Cantor-Safe Contour Integration -/

section RectifiablePaths

/-- A curve $\gamma : \mathbb{R} \to \mathbb{C}$ is a *rectifiable path* on $[a, b]$ if $a < b$,
$\gamma$ is continuous on $[a, b]$, and $\gamma$ has bounded variation on $[a, b]$. -/
@[expose] def IsRectifiablePath (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn γ (Icc a b) ∧ BoundedVariationOn γ (Icc a b)

/-- Explicit propositional formula for `PaperLib.SmirnovDomains.IsRectifiablePath`. -/
theorem isRectifiablePath_def (γ : ℝ → ℂ) (a b : ℝ) :
    IsRectifiablePath γ a b = (a < b ∧ ContinuousOn γ (Icc a b) ∧ BoundedVariationOn γ (Icc a b)) :=
  rfl

/-- Definitional characterization of `PaperLib.SmirnovDomains.IsRectifiablePath`. -/
@[grind =]
theorem isRectifiablePath_iff {γ : ℝ → ℂ} {a b : ℝ} :
    IsRectifiablePath γ a b ↔ a < b ∧ ContinuousOn γ (Icc a b) ∧ BoundedVariationOn γ (Icc a b) :=
  Iff.rfl

theorem IsRectifiablePath.lt {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsRectifiablePath γ a b) : a < b := hγ.1

theorem IsRectifiablePath.le {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsRectifiablePath γ a b) : a ≤ b := hγ.1.le

theorem IsRectifiablePath.continuousOn {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsRectifiablePath γ a b) :
    ContinuousOn γ (Icc a b) := hγ.2.1

theorem IsRectifiablePath.boundedVariationOn {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsRectifiablePath γ a b) :
    BoundedVariationOn γ (Icc a b) := hγ.2.2

/-- Every Lipschitz curve on $[a, b]$ ($a < b$) is a rectifiable path. -/
theorem isRectifiablePath_of_lipschitzOnWith {γ : ℝ → ℂ} {a b : ℝ} {C : ℝ≥0} (hab : a < b)
    (hC : LipschitzOnWith C γ (Icc a b)) : IsRectifiablePath γ a b :=
  ⟨hab, hC.continuousOn, by
    simpa only [inter_self] using
      hC.locallyBoundedVariationOn a b (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)⟩

/-- Every $C^1$ curve on $[a, b]$ ($a < b$) is a rectifiable path. -/
theorem isRectifiablePath_of_hasDerivAt_continuousOn {γ γ' : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt γ (γ' t) t) (hcont : ContinuousOn γ' (Icc a b)) :
    IsRectifiablePath γ a b := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine isRectifiablePath_of_lipschitzOnWith hab (C := Real.toNNReal M)
    (Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc a b)
      (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) fun t ht ↦ ?_)
  exact_mod_cast (hM t ht).trans (Real.le_coe_toNNReal M)

/-- Total-variation length $\mathrm{length}(\gamma; [a, b])$ of $\gamma$ on $[a, b]$. -/
@[expose] noncomputable def pathLength (γ : ℝ → ℂ) (a b : ℝ) : ℝ :=
  (eVariationOn γ (Icc a b)).toReal

theorem pathLength_def (γ : ℝ → ℂ) (a b : ℝ) :
    pathLength γ a b = (eVariationOn γ (Icc a b)).toReal := rfl

theorem pathLength_nonneg (γ : ℝ → ℂ) (a b : ℝ) : 0 ≤ pathLength γ a b :=
  ENNReal.toReal_nonneg

@[simp]
theorem pathLength_self (γ : ℝ → ℂ) (a : ℝ) : pathLength γ a a = 0 := by
  rw [pathLength_def, Icc_self, eVariationOn.subsingleton γ subsingleton_singleton,
    ENNReal.toReal_zero]

theorem pathLength_of_lt {γ : ℝ → ℂ} {a b : ℝ} (hba : b < a) : pathLength γ a b = 0 := by
  rw [pathLength_def, eVariationOn.subsingleton γ ((Icc_eq_empty hba.not_ge).symm ▸
    subsingleton_empty), ENNReal.toReal_zero]

theorem pathLength_of_not_boundedVariationOn {γ : ℝ → ℂ} {a b : ℝ}
    (h : ¬ BoundedVariationOn γ (Icc a b)) : pathLength γ a b = 0 := by
  rw [BoundedVariationOn, not_ne_iff] at h
  rw [pathLength_def, h, ENNReal.toReal_top]

/-- Unit-speed natural parameterization `naturalParameterization γ (Icc a b) a` is $1$-Lipschitz on
`[0, pathLength γ a b]` for any continuous BV curve on `[a, b]` (`a ≤ b`). -/
theorem lipschitzOnWith_naturalParameterization_Icc {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Icc a b)) (hbv : BoundedVariationOn γ (Icc a b)) :
    LipschitzOnWith 1 (naturalParameterization γ (Icc a b) a) (Icc 0 (pathLength γ a b)) :=
  (hbv.hasUnitSpeedOn_naturalParameterization hcont hab).lipschitzOnWith

/-- The unit-speed natural parameterization `naturalParameterization γ (Icc a b) a` is
differentiable with unit-norm derivative almost everywhere on `[0, pathLength γ a b]`. -/
theorem ae_hasDerivAt_naturalParameterization_norm_eq_one {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Icc a b)) (hbv : BoundedVariationOn γ (Icc a b)) :
    ∀ᵐ u ∂(volume.restrict (Icc 0 (pathLength γ a b))),
      DifferentiableAt ℝ (naturalParameterization γ (Icc a b) a) u ∧
        ‖deriv (naturalParameterization γ (Icc a b) a) u‖ = 1 := by
  have hunit : HasConstantSpeedOnWith (naturalParameterization γ (Icc a b) a)
      (uIcc 0 (pathLength γ a b)) 1 := by
    rw [uIcc_of_le (pathLength_nonneg γ a b)]
    exact hbv.hasUnitSpeedOn_naturalParameterization hcont hab
  have hae := hunit.ae_norm_deriv_eq
  rw [uIcc_of_le (pathLength_nonneg γ a b)] at hae
  filter_upwards [hae] with u hu
  exact ⟨hu.1, by simpa using hu.2⟩

/-- Cantor-safe parameter-space arc-length measure on $[0, \mathrm{pathLength}(\gamma; a, b)]$,
weighted by `‖deriv (naturalParameterization γ (Icc a b) a) u‖`. -/
@[expose] noncomputable def paramArcLengthMeasure (γ : ℝ → ℂ) (a b : ℝ) : Measure ℝ :=
  Measure.withDensity (volume.restrict (Icc 0 (pathLength γ a b)))
    (fun u ↦ ENNReal.ofReal ‖deriv (naturalParameterization γ (Icc a b) a) u‖)

theorem paramArcLengthMeasure_def (γ : ℝ → ℂ) (a b : ℝ) :
    paramArcLengthMeasure γ a b =
      Measure.withDensity (volume.restrict (Icc 0 (pathLength γ a b)))
        (fun u ↦ ENNReal.ofReal ‖deriv (naturalParameterization γ (Icc a b) a) u‖) := rfl

/-- Cantor-safe arc-length Borel measure on $\mathbb{C}$ along $\gamma$ on $[a, b]$, defined as the
pushforward of `paramArcLengthMeasure γ a b` along `naturalParameterization γ (Icc a b) a`. -/
@[expose] noncomputable def arcLengthMeasure (γ : ℝ → ℂ) (a b : ℝ) : Measure ℂ :=
  Measure.map (naturalParameterization γ (Icc a b) a) (paramArcLengthMeasure γ a b)

theorem arcLengthMeasure_def (γ : ℝ → ℂ) (a b : ℝ) :
    arcLengthMeasure γ a b =
      Measure.map (naturalParameterization γ (Icc a b) a) (paramArcLengthMeasure γ a b) := rfl

/-- Along a continuous BV curve on `[a, b]` (`a ≤ b`), `paramArcLengthMeasure γ a b` coincides with
restricted Lebesgue measure on `[0, pathLength γ a b]` because the natural parameterization has unit
speed almost everywhere. -/
theorem paramArcLengthMeasure_eq_restrict_of_boundedVariationOn {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) (hbv : BoundedVariationOn γ (Icc a b)) :
    paramArcLengthMeasure γ a b = volume.restrict (Icc 0 (pathLength γ a b)) := by
  have hunit : HasConstantSpeedOnWith (naturalParameterization γ (Icc a b) a)
      (uIcc 0 (pathLength γ a b)) 1 := by
    rw [uIcc_of_le (pathLength_nonneg γ a b)]
    exact hbv.hasUnitSpeedOn_naturalParameterization hcont hab
  have hae := hunit.ae_norm_deriv_eq
  rw [uIcc_of_le (pathLength_nonneg γ a b)] at hae
  rw [paramArcLengthMeasure_def]
  calc Measure.withDensity (volume.restrict (Icc 0 (pathLength γ a b)))
        (fun u ↦ ENNReal.ofReal ‖deriv (naturalParameterization γ (Icc a b) a) u‖)
      = Measure.withDensity (volume.restrict (Icc 0 (pathLength γ a b))) 1 :=
        withDensity_congr_ae (hae.mono fun u hu ↦ by simp [hu.2])
    _ = volume.restrict (Icc 0 (pathLength γ a b)) := withDensity_one

/-- For every rectifiable path $\gamma$ on $[a, b]$, `arcLengthMeasure γ a b` is a finite measure
with total mass equal to `ENNReal.ofReal (pathLength γ a b)`. -/
theorem arcLengthMeasure_univ_eq_pathLength {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Icc a b)) (hbv : BoundedVariationOn γ (Icc a b)) :
    arcLengthMeasure γ a b univ = ENNReal.ofReal (pathLength γ a b) := by
  have hlip := lipschitzOnWith_naturalParameterization_Icc hab hcont hbv
  have haem : AEMeasurable (naturalParameterization γ (Icc a b) a) (paramArcLengthMeasure γ a b) :=
    (hlip.continuousOn.aestronglyMeasurable measurableSet_Icc).aemeasurable.mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [arcLengthMeasure_def, Measure.map_apply_of_aemeasurable haem MeasurableSet.univ,
    preimage_univ, paramArcLengthMeasure_eq_restrict_of_boundedVariationOn hab hcont hbv,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]

theorem isFiniteMeasure_arcLengthMeasure {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsRectifiablePath γ a b) :
    IsFiniteMeasure (arcLengthMeasure γ a b) :=
  ⟨by rw [arcLengthMeasure_univ_eq_pathLength hγ.le hγ.continuousOn hγ.boundedVariationOn]
      exact ENNReal.ofReal_lt_top⟩

/-- `arcLengthMeasure γ a b` is supported on the trace `γ '' Icc a b`. -/
theorem ae_mem_image_arcLengthMeasure {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsRectifiablePath γ a b) :
    ∀ᵐ z ∂(arcLengthMeasure γ a b), z ∈ γ '' Icc a b := by
  have hclosed : IsClosed (γ '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hγ.continuousOn).isClosed
  have hlip := lipschitzOnWith_naturalParameterization_Icc hγ.le hγ.continuousOn
    hγ.boundedVariationOn
  have haem : AEMeasurable (naturalParameterization γ (Icc a b) a) (paramArcLengthMeasure γ a b) :=
    (hlip.continuousOn.aestronglyMeasurable measurableSet_Icc).aemeasurable.mono_ac
      (withDensity_absolutelyContinuous _ _)
  have htrace := hγ.boundedVariationOn.image_naturalParameterization_Icc hγ.continuousOn hγ.le
  rw [arcLengthMeasure_def]
  refine (ae_map_iff haem hclosed.measurableSet).mpr ?_
  rw [paramArcLengthMeasure_eq_restrict_of_boundedVariationOn hγ.le hγ.continuousOn
    hγ.boundedVariationOn]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  change naturalParameterization γ (Icc a b) a u ∈ γ '' Icc a b
  rw [← htrace]
  exact ⟨u, hu, rfl⟩

section ContourIntegral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Real continuous $1$-form associated to complex scalar multiplication by $f(z)$:
$v \mapsto v \cdot f(z)$. -/
@[expose] noncomputable def scalarMulOneForm (f : ℂ → E) (z : ℂ) : ℂ →L[ℝ] E :=
  (ContinuousLinearMap.toSpanSingleton ℂ (f z)).restrictScalars ℝ

@[simp]
theorem scalarMulOneForm_apply (f : ℂ → E) (z v : ℂ) :
    scalarMulOneForm f z v = v • f z := rfl

/-- Cantor-safe Banach-space-valued contour integral $\int_\gamma f(z)\,dz$, computed along the
unit-speed natural parameterization on $[0, \mathrm{pathLength}(\gamma; a, b)]$. -/
@[expose] noncomputable def contourIntegral (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → E) : E :=
  ∫ u in 0..(pathLength γ a b),
    (deriv (naturalParameterization γ (Icc a b) a) u) •
      f (naturalParameterization γ (Icc a b) a u)

theorem contourIntegral_def (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → E) :
    contourIntegral γ a b f =
      ∫ u in 0..(pathLength γ a b),
        (deriv (naturalParameterization γ (Icc a b) a) u) •
          f (naturalParameterization γ (Icc a b) a u) := rfl

/-- Cantor-safe contour integrability of $f : \mathbb{C} \to E$ along $\gamma$ on $[a, b]$. -/
@[expose] def ContourIntegrable (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → E) : Prop :=
  IntervalIntegrable
    (fun u ↦ (deriv (naturalParameterization γ (Icc a b) a) u) •
      f (naturalParameterization γ (Icc a b) a u))
    volume 0 (pathLength γ a b)

theorem contourIntegrable_def (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → E) :
    ContourIntegrable γ a b f =
      IntervalIntegrable
        (fun u ↦ (deriv (naturalParameterization γ (Icc a b) a) u) •
          f (naturalParameterization γ (Icc a b) a u))
        volume 0 (pathLength γ a b) := rfl

@[simp, grind =]
theorem contourIntegrable_iff {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → E} :
    ContourIntegrable γ a b f ↔
      IntervalIntegrable
        (fun u ↦ (deriv (naturalParameterization γ (Icc a b) a) u) •
          f (naturalParameterization γ (Icc a b) a u))
        volume 0 (pathLength γ a b) := Iff.rfl

/-- Bridge to `TauCeti.rectifiableCurveIntegral`. -/
theorem contourIntegral_eq_rectifiableCurveIntegral (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → E) :
    contourIntegral γ a b f =
      TauCeti.rectifiableCurveIntegral (scalarMulOneForm f) γ a b := by
  simp only [contourIntegral_def, TauCeti.rectifiableCurveIntegral_def,
    scalarMulOneForm_apply, pathLength_def]

@[simp]
theorem contourIntegral_zero (γ : ℝ → ℂ) (a b : ℝ) :
    contourIntegral γ a b (0 : ℂ → E) = 0 := by
  simp [contourIntegral_def]

@[simp]
theorem contourIntegral_fun_zero (γ : ℝ → ℂ) (a b : ℝ) :
    contourIntegral γ a b (fun _ ↦ (0 : E)) = 0 := by
  simp [contourIntegral_def]

@[simp]
theorem contourIntegral_self (γ : ℝ → ℂ) (a : ℝ) (f : ℂ → E) :
    contourIntegral γ a a f = 0 := by
  simp [contourIntegral_def]

theorem contourIntegral_of_lt {γ : ℝ → ℂ} {a b : ℝ} (hba : b < a) (f : ℂ → E) :
    contourIntegral γ a b f = 0 := by
  simp [contourIntegral_def, pathLength_of_lt hba]

theorem contourIntegral_add {γ : ℝ → ℂ} {a b : ℝ} {f g : ℂ → E}
    (hf : ContourIntegrable γ a b f) (hg : ContourIntegrable γ a b g) :
    contourIntegral γ a b (fun z ↦ f z + g z) =
      contourIntegral γ a b f + contourIntegral γ a b g := by
  simp only [contourIntegral_def, smul_add]
  exact intervalIntegral.integral_add hf hg

theorem contourIntegral_sub {γ : ℝ → ℂ} {a b : ℝ} {f g : ℂ → E}
    (hf : ContourIntegrable γ a b f) (hg : ContourIntegrable γ a b g) :
    contourIntegral γ a b (fun z ↦ f z - g z) =
      contourIntegral γ a b f - contourIntegral γ a b g := by
  simp only [contourIntegral_def, smul_sub]
  exact intervalIntegral.integral_sub hf hg

theorem contourIntegral_smul (c : ℂ) (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → E) :
    contourIntegral γ a b (fun z ↦ c • f z) = c • contourIntegral γ a b f := by
  simp only [contourIntegral_def, smul_comm _ c, intervalIntegral.integral_smul]

theorem contourIntegral_const_smul (c : ℂ) (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → E) :
    contourIntegral γ a b (c • f) = c • contourIntegral γ a b f :=
  contourIntegral_smul c γ a b f

theorem contourIntegral_neg (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → E) :
    contourIntegral γ a b (fun z ↦ -f z) = -contourIntegral γ a b f := by
  simp only [contourIntegral_def, smul_neg, intervalIntegral.integral_neg]

theorem contourIntegral_congr {γ : ℝ → ℂ} {a b : ℝ} {f g : ℂ → E} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Icc a b)) (hbv : BoundedVariationOn γ (Icc a b))
    (hfg : EqOn f g (γ '' Icc a b)) :
    contourIntegral γ a b f = contourIntegral γ a b g := by
  rw [contourIntegral_def, contourIntegral_def]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [uIcc_of_le (pathLength_nonneg γ a b)] at hu
  have hmem : naturalParameterization γ (Icc a b) a u ∈ γ '' Icc a b := by
    rw [← hbv.image_naturalParameterization_Icc hcont hab]
    exact ⟨u, hu, rfl⟩
  rw [hfg hmem]

/-- Every continuous $\mathbb{C}$-linear operator commutes with `contourIntegral`. -/
theorem contourIntegral_continuousLinearMap_apply [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℂ] F) {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → E}
    (hf : ContourIntegrable γ a b f) :
    L (contourIntegral γ a b f) = contourIntegral γ a b (fun z ↦ L (f z)) := by
  simp only [contourIntegral_def]
  rw [← L.intervalIntegral_comp_comm hf]
  congr 1 with u
  exact L.map_smul _ _

/-- Every continuous map $f : \mathbb{C} \to E$ on $\gamma([a, b])$ is contour integrable along a
continuous BV curve on $[a, b]$ ($a \le b$). -/
theorem contourIntegrable_of_continuousOn {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → E}
    (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) (hbv : BoundedVariationOn γ (Icc a b))
    (hf : ContinuousOn f (γ '' Icc a b)) :
    ContourIntegrable γ a b f := by
  let η := naturalParameterization γ (Icc a b) a
  have hunit : HasConstantSpeedOnWith η (uIcc 0 (pathLength γ a b)) 1 := by
    rw [uIcc_of_le (pathLength_nonneg γ a b)]
    exact hbv.hasUnitSpeedOn_naturalParameterization hcont hab
  have hlip : LipschitzOnWith 1 η (Icc 0 (pathLength γ a b)) :=
    lipschitzOnWith_naturalParameterization_Icc hab hcont hbv
  have hfη : ContinuousOn (fun u ↦ f (η u)) (Icc 0 (pathLength γ a b)) := by
    refine hf.comp hlip.continuousOn fun u hu ↦ ?_
    rw [← hbv.image_naturalParameterization_Icc hcont hab]
    exact ⟨u, hu, rfl⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfη
  have hmeas_d : AEStronglyMeasurable (deriv η) (volume.restrict (Icc 0 (pathLength γ a b))) :=
    (measurable_deriv η).aestronglyMeasurable
  have hmeas_f : AEStronglyMeasurable (fun u ↦ f (η u))
      (volume.restrict (Icc 0 (pathLength γ a b))) :=
    hfη.aestronglyMeasurable measurableSet_Icc
  rw [contourIntegrable_iff,
    intervalIntegrable_iff_integrableOn_Icc_of_le (pathLength_nonneg γ a b)]
  refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := max M 0)).mono'
    (hmeas_d.smul hmeas_f) ?_
  have hae := hunit.ae_norm_deriv_eq
  rw [uIcc_of_le (pathLength_nonneg γ a b)] at hae
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with u hu hmem
  rw [norm_smul, hu.2, NNReal.coe_one, one_mul]
  exact (hM u hmem).trans (le_max_left M 0)

/-- Characterization of `ContourIntegrable` in terms of `Integrable` against `arcLengthMeasure`:
for any continuous BV curve on `[a, b]` (`a ≤ b`), `Integrable f (arcLengthMeasure γ a b)` implies
`ContourIntegrable γ a b f`. -/
theorem contourIntegrable_of_integrable_arcLengthMeasure {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → E}
    (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) (hbv : BoundedVariationOn γ (Icc a b))
    (hf : Integrable f (arcLengthMeasure γ a b)) :
    ContourIntegrable γ a b f := by
  let η := naturalParameterization γ (Icc a b) a
  have hlip := lipschitzOnWith_naturalParameterization_Icc hab hcont hbv
  have hparam := paramArcLengthMeasure_eq_restrict_of_boundedVariationOn hab hcont hbv
  have haem : AEMeasurable η (volume.restrict (Icc 0 (pathLength γ a b))) :=
    (hlip.continuousOn.aestronglyMeasurable measurableSet_Icc).aemeasurable
  rw [arcLengthMeasure_def, hparam] at hf
  have hf_pull : Integrable (f ∘ η) (volume.restrict (Icc 0 (pathLength γ a b))) :=
    (integrable_map_measure hf.aestronglyMeasurable haem).mp hf
  have hunit : HasConstantSpeedOnWith η (uIcc 0 (pathLength γ a b)) 1 := by
    rw [uIcc_of_le (pathLength_nonneg γ a b)]
    exact hbv.hasUnitSpeedOn_naturalParameterization hcont hab
  have hae := hunit.ae_norm_deriv_eq
  rw [uIcc_of_le (pathLength_nonneg γ a b)] at hae
  rw [contourIntegrable_iff,
    intervalIntegrable_iff_integrableOn_Icc_of_le (pathLength_nonneg γ a b)]
  refine hf_pull.norm.mono' ((measurable_deriv η).aestronglyMeasurable.smul
    hf_pull.aestronglyMeasurable) ?_
  filter_upwards [hae] with u hu
  change ‖deriv η u • f (η u)‖ ≤ ‖f (η u)‖
  rw [norm_smul, hu.2, NNReal.coe_one, one_mul]

/-- Norm bound for `contourIntegral` by the `arcLengthMeasure` Bochner integral of `‖f ·‖`. -/
theorem norm_contourIntegral_le_integral_arcLengthMeasure {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → E}
    (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b)) (hbv : BoundedVariationOn γ (Icc a b))
    (hf : Integrable f (arcLengthMeasure γ a b)) :
    ‖contourIntegral γ a b f‖ ≤ ∫ z, ‖f z‖ ∂(arcLengthMeasure γ a b) := by
  let η := naturalParameterization γ (Icc a b) a
  have hlip := lipschitzOnWith_naturalParameterization_Icc hab hcont hbv
  have hparam := paramArcLengthMeasure_eq_restrict_of_boundedVariationOn hab hcont hbv
  have haem : AEMeasurable η (volume.restrict (Icc 0 (pathLength γ a b))) :=
    (hlip.continuousOn.aestronglyMeasurable measurableSet_Icc).aemeasurable
  have hunit : HasConstantSpeedOnWith η (uIcc 0 (pathLength γ a b)) 1 := by
    rw [uIcc_of_le (pathLength_nonneg γ a b)]
    exact hbv.hasUnitSpeedOn_naturalParameterization hcont hab
  have hae := hunit.ae_norm_deriv_eq
  rw [uIcc_of_le (pathLength_nonneg γ a b)] at hae
  have hmap_int : ∫ z, ‖f z‖ ∂(arcLengthMeasure γ a b) =
      ∫ u in Icc 0 (pathLength γ a b), ‖f (η u)‖ := by
    rw [arcLengthMeasure_def, hparam]
    exact integral_map haem (by
      rw [← hparam, ← arcLengthMeasure_def]
      exact hf.norm.aestronglyMeasurable)
  rw [contourIntegral_def, hmap_int, intervalIntegral.integral_of_le (pathLength_nonneg γ a b),
    ← integral_Icc_eq_integral_Ioc]
  calc ‖∫ u in Icc 0 (pathLength γ a b), deriv η u • f (η u)‖
      ≤ ∫ u in Icc 0 (pathLength γ a b), ‖deriv η u • f (η u)‖ := norm_integral_le_integral_norm _
    _ = ∫ u in Icc 0 (pathLength γ a b), ‖f (η u)‖ := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with u hu
        rw [norm_smul, hu.2, NNReal.coe_one, one_mul]

/-- Essential-supremum bound for a contour integral along a rectifiable path:
$\|\int_\gamma f(z)\,dz\| \le \|f\|_{L^\infty(\gamma, ds)} \cdot \mathrm{length}(\gamma)$. -/
theorem norm_contourIntegral_le_essSup {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → E}
    (hγ : IsRectifiablePath γ a b)
    (hf : eLpNorm f ⊤ (arcLengthMeasure γ a b) ≠ ⊤) :
    ‖contourIntegral γ a b f‖ ≤
      (eLpNorm f ⊤ (arcLengthMeasure γ a b)).toReal * pathLength γ a b := by
  have hfin : IsFiniteMeasure (arcLengthMeasure γ a b) := isFiniteMeasure_arcLengthMeasure hγ
  have hmeas : AEStronglyMeasurable f (arcLengthMeasure γ a b) :=
    by_contra fun hnot ↦ hf (eLpNorm_of_not_aestronglyMeasurable hnot)
  have hLp : MemLp f ⊤ (arcLengthMeasure γ a b) :=
    (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).mpr (lt_top_iff_ne_top.mpr hf)
  have hint : Integrable f (arcLengthMeasure γ a b) := hLp.integrable le_top
  set M : ℝ := (eLpNorm f ⊤ (arcLengthMeasure γ a b)).toReal
  have hae_top : ∀ᵐ z ∂(arcLengthMeasure γ a b), ‖f z‖ ≤ M := by
    filter_upwards [ae_le_essSup (f := fun z ↦ ‖f z‖ₑ) (μ := arcLengthMeasure γ a b)] with z hz
    rw [← eLpNormEssSup_eq_essSup_eNorm, ← eLpNorm_exponent_top hmeas] at hz
    simpa [M] using ENNReal.toReal_mono hf hz
  calc ‖contourIntegral γ a b f‖
      ≤ ∫ z, ‖f z‖ ∂(arcLengthMeasure γ a b) :=
        norm_contourIntegral_le_integral_arcLengthMeasure hγ.le hγ.continuousOn
          hγ.boundedVariationOn hint
    _ ≤ ∫ _, M ∂(arcLengthMeasure γ a b) :=
        integral_mono_ae hint.norm (integrable_const M) hae_top
    _ = M * pathLength γ a b := by
        rw [integral_const, Measure.real,
          arcLengthMeasure_univ_eq_pathLength hγ.le hγ.continuousOn hγ.boundedVariationOn,
          ENNReal.toReal_ofReal (pathLength_nonneg γ a b), smul_eq_mul, mul_comm]

/-- Monotone continuous reparametrization invariance of `contourIntegral`. -/
theorem contourIntegral_comp_of_monotoneOn {γ : ℝ → ℂ} {a b c d : ℝ} {φ : ℝ → ℝ}
    (hcont : ContinuousOn γ (Icc a b)) (hcd : c ≤ d) (hφ : ContinuousOn φ (Icc c d))
    (hφm : MonotoneOn φ (Icc c d)) (hφc : φ c = a) (hφd : φ d = b) (f : ℂ → E) :
    contourIntegral (γ ∘ φ) c d f = contourIntegral γ a b f := by
  rw [contourIntegral_eq_rectifiableCurveIntegral, contourIntegral_eq_rectifiableCurveIntegral]
  exact TauCeti.rectifiableCurveIntegral_comp_of_monotoneOn hcont hcd hφ hφm hφc hφd

/-- Antitone continuous reparametrization negates `contourIntegral`. -/
theorem contourIntegral_comp_of_antitoneOn {γ : ℝ → ℂ} {a b c d : ℝ} {φ : ℝ → ℝ}
    (hcont : ContinuousOn γ (Icc a b)) (hcd : c ≤ d) (hφ : ContinuousOn φ (Icc c d))
    (hφm : AntitoneOn φ (Icc c d)) (hφc : φ c = b) (hφd : φ d = a) (f : ℂ → E) :
    contourIntegral (γ ∘ φ) c d f = -contourIntegral γ a b f := by
  rw [contourIntegral_eq_rectifiableCurveIntegral, contourIntegral_eq_rectifiableCurveIntegral]
  exact TauCeti.rectifiableCurveIntegral_comp_of_antitoneOn hcont hcd hφ hφm hφc hφd

/-- Orientation reversal of a curve $\gamma$ on $[a, b]$, defined by $t \mapsto \gamma(a + b - t)$.
-/
@[expose] def reversePath (γ : ℝ → ℂ) (a b : ℝ) (t : ℝ) : ℂ :=
  γ (a + b - t)

@[simp, grind =]
theorem reversePath_apply (γ : ℝ → ℂ) (a b t : ℝ) :
    reversePath γ a b t = γ (a + b - t) := rfl

theorem image_reversePath (γ : ℝ → ℂ) (a b : ℝ) :
    reversePath γ a b '' Icc a b = γ '' Icc a b := by
  ext z
  simp only [mem_image, reversePath_apply, mem_Icc]
  exact ⟨by rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩; exact ⟨a + b - t, ⟨by linarith, by linarith⟩, rfl⟩,
    by rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩; exact ⟨a + b - s, ⟨by linarith, by linarith⟩, by ring_nf⟩⟩

theorem pathLength_reversePath (γ : ℝ → ℂ) (a b : ℝ) :
    pathLength (reversePath γ a b) a b = pathLength γ a b := by
  by_cases hab : a ≤ b
  · let φ : ℝ → ℝ := fun t ↦ a + b - t
    have hφ_cont : ContinuousOn φ (Icc a b) :=
      (continuous_const.sub continuous_id : Continuous φ).continuousOn
    have hanti : AntitoneOn φ (Icc a b) := fun _ _ _ _ hst ↦ by dsimp [φ]; linarith
    have himg : φ '' Icc a b = Icc a b := by
      rw [hφ_cont.image_Icc_of_antitoneOn hab hanti]
      simp [φ]
    rw [pathLength_def, pathLength_def, show reversePath γ a b = γ ∘ φ from rfl,
      eVariationOn.comp_eq_of_antitoneOn γ φ hanti, himg]
  · push Not at hab
    rw [pathLength_of_lt hab, pathLength_of_lt hab]

theorem isRectifiablePath_reversePath {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsRectifiablePath γ a b) :
    IsRectifiablePath (reversePath γ a b) a b := by
  let φ : ℝ → ℝ := fun t ↦ a + b - t
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    (continuous_const.sub continuous_id : Continuous φ).continuousOn
  have hmaps : MapsTo φ (Icc a b) (Icc a b) := fun _ ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hanti : AntitoneOn φ (Icc a b) := fun _ _ _ _ hst ↦ by dsimp [φ]; linarith
  have himg : φ '' Icc a b = Icc a b := by
    rw [hφ_cont.image_Icc_of_antitoneOn hγ.le hanti]
    simp [φ]
  refine ⟨hγ.lt, hγ.continuousOn.comp hφ_cont hmaps, ?_⟩
  rw [BoundedVariationOn, show reversePath γ a b = γ ∘ φ from rfl,
    eVariationOn.comp_eq_of_antitoneOn γ φ hanti, himg]
  exact hγ.boundedVariationOn

/-- Reversing orientation on $[a, b]$ negates `contourIntegral` for every continuous curve on
$[a, b]$ ($a \le b$). -/
theorem contourIntegral_reversePath {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn γ (Icc a b)) (f : ℂ → E) :
    contourIntegral (reversePath γ a b) a b f = -contourIntegral γ a b f := by
  let φ : ℝ → ℝ := fun t ↦ a + b - t
  have hφ_cont : ContinuousOn φ (Icc a b) :=
    (continuous_const.sub continuous_id : Continuous φ).continuousOn
  exact contourIntegral_comp_of_antitoneOn hcont hab hφ_cont
    (fun _ _ _ _ hst ↦ by dsimp [φ]; linarith) (by simp [φ]) (by simp [φ]) f

/-- Adjacent-interval additivity of `contourIntegral` along a continuous BV curve on $[a, c]$
($a \le b \le c$). -/
theorem contourIntegral_add_adjacent_intervals {γ : ℝ → ℂ} {a b c : ℝ} {f : ℂ → E}
    (hab : a ≤ b) (hbc : b ≤ c) (hcont : ContinuousOn γ (Icc a c))
    (hbv : BoundedVariationOn γ (Icc a c)) (hf : ContourIntegrable γ a c f) :
    contourIntegral γ a b f + contourIntegral γ b c f = contourIntegral γ a c f := by
  have hac : a ≤ c := hab.trans hbc
  set s := variationOnFromTo γ (Icc a c) a
  set L := pathLength γ a c
  set L₁ := pathLength γ a b
  set η := naturalParameterization γ (Icc a c) a
  have hb_mem : b ∈ Icc a c := ⟨hab, hbc⟩
  have hs_b : s b = L₁ := by
    simp only [s, L₁, pathLength_def, variationOnFromTo.eq_of_le _ _ hab,
      inter_eq_right.mpr (Icc_subset_Icc_right hbc)]
  have hsplit_evar : eVariationOn γ (Icc a c) =
      eVariationOn γ (Icc a b) + eVariationOn γ (Icc b c) := by
    rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact eVariationOn.union γ (isGreatest_Icc hab) (isLeast_Icc hbc)
  have hbv_ab : BoundedVariationOn γ (Icc a b) := hbv.mono (Icc_subset_Icc_right hbc)
  have hbv_bc : BoundedVariationOn γ (Icc b c) := hbv.mono (Icc_subset_Icc_left hab)
  have hL_split : L = L₁ + pathLength γ b c := by
    simp only [L, L₁, pathLength_def, hsplit_evar, ENNReal.toReal_add hbv_ab hbv_bc]
  have hL₁_le : L₁ ≤ L := by
    rw [hL_split]; linarith [pathLength_nonneg γ b c]
  -- Left piece `[a, b]`: `η` is an arclength factor of `γ` on `[a, b]`.
  have hfac_ab : EqOn (η ∘ variationOnFromTo γ (Icc a b) a) γ (Icc a b) := fun t ht ↦ by
    have heq_v : variationOnFromTo γ (Icc a b) a t = s t := by
      simp only [s, variationOnFromTo.eq_of_le _ _ ht.1,
        inter_eq_right.mpr (Icc_subset_Icc le_rfl ht.2),
        inter_eq_right.mpr (Icc_subset_Icc le_rfl (ht.2.trans hbc))]
    rw [Function.comp_apply, heq_v]
    exact hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
      (left_mem_Icc.mpr hac) ⟨ht.1, ht.2.trans hbc⟩
  have heq_ab : contourIntegral γ a b f =
      ∫ u in 0..L₁, deriv η u • f (η u) := by
    rw [contourIntegral_eq_rectifiableCurveIntegral]
    simpa only [scalarMulOneForm_apply, L₁, pathLength_def] using
      TauCeti.rectifiableCurveIntegral_eq_of_eqOn_comp_variationOnFromTo
        (ω := scalarMulOneForm f) (hcont.mono (Icc_subset_Icc_right hbc)) hfac_ab
  -- Right piece `[b, c]`: `u ↦ η (L₁ + u)` is an arclength factor of `γ` on `[b, c]`.
  have hfac_bc : EqOn ((fun u ↦ η (L₁ + u)) ∘ variationOnFromTo γ (Icc b c) b) γ (Icc b c) :=
    fun t ht ↦ by
      have heq_v : L₁ + variationOnFromTo γ (Icc b c) b t = s t := by
        rw [← hs_b]
        have hsub := variationOnFromTo.sub_right hbv.locallyBoundedVariationOn
          (left_mem_Icc.mpr hac) ⟨hab.trans ht.1, ht.2⟩ hb_mem
        have hbt : variationOnFromTo γ (Icc a c) b t = variationOnFromTo γ (Icc b c) b t := by
          simp only [variationOnFromTo.eq_of_le _ _ ht.1,
            inter_eq_right.mpr (Icc_subset_Icc (hab.trans le_rfl) ht.2),
            inter_eq_right.mpr (Icc_subset_Icc le_rfl ht.2)]
        linarith
      rw [Function.comp_apply, heq_v]
      exact hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
        (left_mem_Icc.mpr hac) ⟨hab.trans ht.1, ht.2⟩
  have heq_bc : contourIntegral γ b c f =
      ∫ u in L₁..L, deriv η u • f (η u) := by
    have h1 := TauCeti.rectifiableCurveIntegral_eq_of_eqOn_comp_variationOnFromTo
      (ω := scalarMulOneForm f) (hcont.mono (Icc_subset_Icc_left hab)) hfac_bc
    rw [contourIntegral_eq_rectifiableCurveIntegral, h1]
    simp only [scalarMulOneForm_apply, ← pathLength_def]
    have hderiv_shift : ∀ u : ℝ, deriv (fun v ↦ η (L₁ + v)) u = deriv η (L₁ + u) := fun u ↦ by
      simpa using deriv_comp_const_add η L₁ u
    simp_rw [hderiv_shift]
    have hcomp := intervalIntegral.integral_comp_add_left (fun v ↦ deriv η v • f (η v)) L₁
      (a := 0) (b := pathLength γ b c)
    simpa only [add_zero, hL_split] using hcomp
  have hf_ab : IntervalIntegrable (fun u ↦ deriv η u • f (η u)) volume 0 L₁ :=
    hf.mono_set (uIcc_subset_uIcc left_mem_uIcc (by
      rw [uIcc_of_le (pathLength_nonneg γ a c)]
      exact ⟨pathLength_nonneg γ a b, hL₁_le⟩))
  have hf_bc : IntervalIntegrable (fun u ↦ deriv η u • f (η u)) volume L₁ L :=
    hf.mono_set (uIcc_subset_uIcc (by
      rw [uIcc_of_le (pathLength_nonneg γ a c)]
      exact ⟨pathLength_nonneg γ a b, hL₁_le⟩) right_mem_uIcc)
  rw [heq_ab, heq_bc, contourIntegral_def]
  exact intervalIntegral.integral_add_adjacent_intervals hf_ab hf_bc

/-- **Fundamental Theorem of Calculus along bounded-variation curves**: if $U \subseteq \mathbb{C}$
is an open neighborhood of $\gamma([a, b])$ ($a \le b$), $F : \mathbb{C} \to E$ has complex
derivative $f(z)$ at every point of $U$, and $\gamma$ is continuous of bounded variation on
$[a, b]$, then $\int_\gamma f(z)\,dz = F(\gamma(b)) - F(\gamma(a))$. -/
theorem contourIntegral_eq_sub_of_hasDerivAt [CompleteSpace E] {γ : ℝ → ℂ} {a b : ℝ}
    {U : Set ℂ} {F f : ℂ → E} (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b))
    (hbv : BoundedVariationOn γ (Icc a b)) (hU_open : IsOpen U) (hU : γ '' Icc a b ⊆ U)
    (hF : ∀ z ∈ U, HasDerivAt F (f z) z) :
    contourIntegral γ a b f = F (γ b) - F (γ a) := by
  let η := naturalParameterization γ (Icc a b) a
  set L := pathLength γ a b
  have hAC : AbsolutelyContinuousOnInterval η 0 L :=
    hbv.absolutelyContinuousOnInterval_naturalParameterization hcont hab
  have htrace : η '' Icc 0 L = γ '' Icc a b :=
    hbv.image_naturalParameterization_Icc hcont hab
  have hF_diff : DifferentiableOn ℂ F U :=
    fun z hz ↦ (hF z hz).differentiableAt.differentiableWithinAt
  have hF_smooth : ContDiffOn ℂ 1 F U := hF_diff.contDiffOn hU_open
  have hf_eq : EqOn f (deriv F) U := fun z hz ↦ (hF z hz).deriv.symm
  have hf_cont : ContinuousOn f (γ '' Icc a b) :=
    ((hF_diff.deriv hU_open).continuousOn.mono hU).congr fun z hz ↦ hf_eq (hU hz)
  have hη0 : η 0 = γ a := hbv.locallyBoundedVariationOn.naturalParameterization_zero
    (left_mem_Icc.mpr hab)
  have hηL : η L = γ b := hbv.naturalParameterization_toReal_eVariationOn hab
  have hint := contourIntegrable_of_continuousOn hab hcont hbv hf_cont
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun g ↦ ?_
  have hg_comm : g (contourIntegral γ a b f) =
      ∫ u in 0..L, g (deriv η u • f (η u)) := by
    rw [contourIntegral_def, ← g.intervalIntegral_comp_comm hint]
  rw [hg_comm, map_sub, ← hη0, ← hηL]
  have hcomp_c1 : ∀ z ∈ η '' uIcc 0 L, ContDiffAt ℝ 1 (g ∘ F) z := by
    intro z hz
    rw [uIcc_of_le (pathLength_nonneg γ a b), htrace] at hz
    exact g.contDiff.contDiffAt.comp z
      ((hF_smooth.contDiffAt (hU_open.mem_nhds (hU hz))).restrict_scalars ℝ)
  have hgF_AC : AbsolutelyContinuousOnInterval (g ∘ F ∘ η) 0 L :=
    hAC.comp_of_contDiffAt hcomp_c1
  refine Eq.trans (intervalIntegral.integral_congr_ae ?_) hgF_AC.integral_deriv_eq_sub
  filter_upwards [hAC.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with u hu hmem
  have hu_uIcc : u ∈ uIcc 0 L := uIoc_subset_uIcc hmem
  have hu_Icc : u ∈ Icc 0 L := by rwa [uIcc_of_le (pathLength_nonneg γ a b)] at hu_uIcc
  have hηu_U : η u ∈ U := hU (htrace ▸ ⟨u, hu_Icc, rfl⟩)
  have hdη : HasDerivAt η (deriv η u) u := (hu hu_uIcc).hasDerivAt
  have hdFη : HasDerivAt (F ∘ η) (deriv η u • f (η u)) u :=
    (hF (η u) hηu_U).scomp u hdη
  exact (g.hasFDerivAt.comp_hasDerivAt u hdFη).deriv.symm

/-- Holomorphic specialization of `contourIntegral_eq_sub_of_hasDerivAt`: along any closed BV curve
in an open set $U$ on which $F$ is holomorphic, $\int_\gamma F'(z)\,dz = 0$. -/
theorem contourIntegral_deriv_eq_zero_of_differentiableOn [CompleteSpace E] {γ : ℝ → ℂ} {a b : ℝ}
    {U : Set ℂ} {F : ℂ → E} (hab : a ≤ b) (hcont : ContinuousOn γ (Icc a b))
    (hbv : BoundedVariationOn γ (Icc a b)) (hclosed : γ a = γ b)
    (hU_open : IsOpen U) (hU : γ '' Icc a b ⊆ U) (hF : DifferentiableOn ℂ F U) :
    contourIntegral γ a b (deriv F) = 0 := by
  rw [contourIntegral_eq_sub_of_hasDerivAt hab hcont hbv hU_open hU
    (fun z hz ↦ (hF.differentiableAt (hU_open.mem_nhds hz)).hasDerivAt), hclosed, sub_self]

/-! ### 2. Absolutely-Continuous and Lipschitz Parameter Compatibility -/

/-- For an absolutely continuous curve $\gamma$ on $[a, b]$ ($a \le b$), `arcLengthMeasure γ a b`
equals the classical parameter pushforward weighted by `‖deriv γ t‖`. -/
theorem arcLengthMeasure_eq_of_absolutelyContinuousOnInterval {γ : ℝ → ℂ} {a b : ℝ}
    (hab : a ≤ b) (hAC : AbsolutelyContinuousOnInterval γ a b) :
    arcLengthMeasure γ a b =
      Measure.map γ (Measure.withDensity (volume.restrict (Icc a b))
        (fun t ↦ ENNReal.ofReal ‖deriv γ t‖)) := by
  have hcont : ContinuousOn γ (Icc a b) := uIcc_of_le hab ▸ hAC.continuousOn
  have hbv : BoundedVariationOn γ (Icc a b) := uIcc_of_le hab ▸ hAC.boundedVariationOn
  set θ := variationOnFromTo γ (Icc a b) a
  set η := naturalParameterization γ (Icc a b) a
  have hθ_a : θ a = 0 := variationOnFromTo.self _ _ _
  have hθ_b : θ b = pathLength γ a b := by
    simp only [θ, pathLength_def, variationOnFromTo.eq_of_le _ _ hab, inter_self]
  have hθ_AC : AbsolutelyContinuousOnInterval θ a b := by
    simpa only [θ, uIcc_of_le hab] using hAC.absolutelyContinuousOnInterval_variationOnFromTo
  have hθ_mono : MonotoneOn θ (Icc a b) :=
    variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn (left_mem_Icc.mpr hab)
  have hfac : EqOn (η ∘ θ) γ (Icc a b) := fun t ht ↦
    hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
      (left_mem_Icc.mpr hab) ht
  have hη_AC : AbsolutelyContinuousOnInterval η (θ a) (θ b) := by
    rw [hθ_a, hθ_b]
    exact hbv.absolutelyContinuousOnInterval_naturalParameterization hcont hab
  have hmap_θ := hθ_AC.map_withDensity_deriv_of_monotoneOn hab hθ_mono
  rw [hθ_a, hθ_b] at hmap_θ
  have hunit : HasConstantSpeedOnWith η (uIcc 0 (pathLength γ a b)) 1 := by
    rw [uIcc_of_le (pathLength_nonneg γ a b)]
    exact hbv.hasUnitSpeedOn_naturalParameterization hcont hab
  have hae_unit := hunit.ae_norm_deriv_eq
  rw [uIcc_of_le (pathLength_nonneg γ a b)] at hae_unit
  have himg_θ : θ '' Icc a b = Icc 0 (pathLength γ a b) :=
    hbv.image_variationOnFromTo_Icc hcont hab
  have hae_speed : (fun t ↦ ENNReal.ofReal ‖deriv γ t‖) =ᵐ[volume.restrict (Icc a b)]
      fun t ↦ ENNReal.ofReal (deriv θ t) := by
    have hmap_uIcc : MapsTo θ (Icc a b) (uIcc (θ a) (θ b)) := by
      rw [hθ_a, hθ_b, uIcc_of_le (pathLength_nonneg γ a b), ← himg_θ]
      exact mapsTo_image θ (Icc a b)
    have hchain := hη_AC.ae_deriv_comp_of_monotoneOn hθ_AC hab hθ_mono hmap_uIcc
    have hθ_aem : AEMeasurable θ ((volume.restrict (Icc a b)).withDensity
        (fun t ↦ ENNReal.ofReal (deriv θ t))) :=
      ((uIcc_of_le hab ▸ hθ_AC.continuousOn).aemeasurable measurableSet_Icc).mono_ac
        (withDensity_absolutelyContinuous _ _)
    have hpulled : ∀ᵐ t ∂((volume.restrict (Icc a b)).withDensity
        (fun t ↦ ENNReal.ofReal (deriv θ t))), ‖deriv η (θ t)‖ = 1 := by
      have hae_m : ∀ᵐ u ∂Measure.map θ ((volume.restrict (Icc a b)).withDensity
          (fun t ↦ ENNReal.ofReal (deriv θ t))), ‖deriv η u‖ = 1 := by
        rw [hmap_θ]
        exact hae_unit.mono fun _ h ↦ by simp [h.2]
      exact ae_of_ae_map hθ_aem hae_m
    rw [ae_withDensity_iff (measurable_deriv θ).ennreal_ofReal] at hpulled
    have hnonneg : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ deriv θ t := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
      exact hθ_mono.derivWithin_nonneg
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc] at hpulled hnonneg ⊢
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hpulled, hnonneg,
      (ae_restrict_iff' measurableSet_Ioo).mpr
        (hchain.mono fun t ht hto ↦ ht (uIcc_of_le hab ▸ Ioo_subset_Icc_self hto))]
      with t ht hp hnn hch
    have heq_loc : η ∘ θ =ᶠ[𝓝 t] γ := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with x hx
      exact hfac hx
    rw [← heq_loc.deriv_eq, hch, norm_smul, Real.norm_of_nonneg hnn]
    rcases eq_or_lt_of_le hnn with hd0 | hd_pos
    · simp [← hd0]
    · rw [hp (ENNReal.ofReal_pos.mpr hd_pos).ne', mul_one]
  have hη_aem : AEMeasurable η
      (Measure.map θ ((volume.restrict (Icc a b)).withDensity
        (fun t ↦ ENNReal.ofReal (deriv θ t)))) := by
    rw [hmap_θ]
    exact ((lipschitzOnWith_naturalParameterization_Icc hab hcont
      hbv).continuousOn.aestronglyMeasurable measurableSet_Icc).aemeasurable
  have hθ_aem : AEMeasurable θ ((volume.restrict (Icc a b)).withDensity
      (fun t ↦ ENNReal.ofReal (deriv θ t))) :=
    ((uIcc_of_le hab ▸ hθ_AC.continuousOn).aemeasurable measurableSet_Icc).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [arcLengthMeasure_def, paramArcLengthMeasure_eq_restrict_of_boundedVariationOn hab hcont hbv,
    ← hmap_θ, hη_aem.map_map_of_aemeasurable hθ_aem, withDensity_congr_ae hae_speed]
  exact Measure.map_congr ((withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hfac ht))

/-- For any Lipschitz curve on $[a, b]$ ($a \le b$), `arcLengthMeasure γ a b` equals the classical
parameter pushforward weighted by `‖deriv γ t‖`. -/
theorem arcLengthMeasure_eq_of_lipschitzOnWith {γ : ℝ → ℂ} {a b : ℝ} {C : ℝ≥0}
    (hab : a ≤ b) (hC : LipschitzOnWith C γ (Icc a b)) :
    arcLengthMeasure γ a b =
      Measure.map γ (Measure.withDensity (volume.restrict (Icc a b))
        (fun t ↦ ENNReal.ofReal ‖deriv γ t‖)) :=
  arcLengthMeasure_eq_of_absolutelyContinuousOnInterval hab
    ((uIcc_of_le hab).symm ▸ hC).absolutelyContinuousOnInterval

omit [NormedSpace ℂ E] in
private theorem aestronglyMeasurable_of_monotoneOn_map
    {θ : ℝ → ℝ} {g : ℝ → E} {a b c d : ℝ} {ν : Measure ℝ}
    (hab : a ≤ b) (hθ_mono : MonotoneOn θ (Icc a b))
    (hmaps : MapsTo θ (Icc a b) (Icc c d))
    (hsurj : SurjOn θ (Icc a b) (Icc c d))
    (hν_Icc : ∀ᵐ t ∂ν, t ∈ Icc a b)
    (hθ_aem : AEMeasurable θ ν)
    (hmap : Measure.map θ ν = volume.restrict (Icc c d))
    (hg : AEStronglyMeasurable (g ∘ θ) ν) :
    AEStronglyMeasurable g (volume.restrict (Icc c d)) := by
  let C : Set ℝ := {u | ∃ t₁ ∈ Icc a b, ∃ t₂ ∈ Icc a b, t₁ < t₂ ∧ θ t₁ = u ∧ θ t₂ = u}
  have hC_count : C.Countable := by
    let pick : C → ℚ := fun u ↦
      Classical.choose (exists_rat_btwn u.property.choose_spec.2.choose_spec.2.1)
    have hpick_inj : Function.Injective pick := by
      rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hq
      have h1 := Classical.choose_spec (exists_rat_btwn hu₁.choose_spec.2.choose_spec.2.1)
      have h2 := Classical.choose_spec (exists_rat_btwn hu₂.choose_spec.2.choose_spec.2.1)
      have hq_eq : (pick ⟨u₁, hu₁⟩ : ℝ) = (pick ⟨u₂, hu₂⟩ : ℝ) := congrArg Rat.cast hq
      have hle1 : u₁ ≤ u₂ := by
        rw [← hu₁.choose_spec.2.choose_spec.2.2.1, ← hu₂.choose_spec.2.choose_spec.2.2.2]
        exact hθ_mono hu₁.choose_spec.1 hu₂.choose_spec.2.choose_spec.1
          (h1.1.trans (hq_eq ▸ h2.2)).le
      have hle2 : u₂ ≤ u₁ := by
        rw [← hu₂.choose_spec.2.choose_spec.2.2.1, ← hu₁.choose_spec.2.choose_spec.2.2.2]
        exact hθ_mono hu₂.choose_spec.1 hu₁.choose_spec.2.choose_spec.1
          (h2.1.trans (hq_eq.symm ▸ h1.2)).le
      exact Subtype.ext (le_antisymm hle1 hle2)
    exact hpick_inj.countable
  let ψ : ℝ → ℝ := θ.invFunOn (Icc a b)
  have hψ_maps : MapsTo ψ (Icc c d) (Icc a b) := hsurj.mapsTo_invFunOn
  have hψ_right : RightInvOn ψ θ (Icc c d) := hsurj.rightInvOn_invFunOn
  have hψ_mono : MonotoneOn ψ (Icc c d) :=
    Function.monotoneOn_of_rightInvOn_of_mapsTo hθ_mono hψ_right hψ_maps
  have hcd : c ≤ d := nonempty_Icc.mp ⟨θ a, hmaps (left_mem_Icc.mpr hab)⟩
  let ψ' : ℝ → ℝ := fun u ↦ ψ (max c (min d u))
  have hψ'_mono : Monotone ψ' := fun u₁ u₂ hu ↦ by
    apply hψ_mono
    · exact ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
    · exact ⟨le_max_left _ _, max_le hcd (min_le_left _ _)⟩
    · exact max_le_max_left _ (min_le_min_left _ hu)
  have hψ'_meas : Measurable ψ' := hψ'_mono.measurable
  have hψ'_eq : ∀ u ∈ Icc c d, ψ' u = ψ u := fun u hu ↦ by
    simp [ψ', min_eq_right hu.2, max_eq_right hu.1]
  have hC_null : (volume.restrict (Icc c d)) C = 0 :=
    le_antisymm ((Measure.restrict_le_self C).trans (hC_count.measure_zero volume).le) bot_le
  have hae_notC_map : ∀ᵐ u ∂(Measure.map θ ν), u ∉ C := by
    rw [hmap, ae_iff]
    simpa using hC_null
  have hae_notC_ν : ∀ᵐ t ∂ν, θ t ∉ C := ae_of_ae_map hθ_aem hae_notC_map
  have hae_left_ν : (ψ' ∘ θ) =ᵐ[ν] id := by
    filter_upwards [hν_Icc, hae_notC_ν] with t ht hnotC
    have hθt_mem : θ t ∈ Icc c d := hmaps ht
    simp only [Function.comp_apply, id_eq, hψ'_eq (θ t) hθt_mem]
    have hψ_mem : ψ (θ t) ∈ Icc a b := hψ_maps hθt_mem
    have hθ_eq : θ (ψ (θ t)) = θ t := hψ_right hθt_mem
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hnotC ⟨ψ (θ t), hψ_mem, t, ht, hlt, hθ_eq, rfl⟩
    · exact hnotC ⟨t, ht, ψ (θ t), hψ_mem, hgt, rfl, hθ_eq⟩
  have hmap_ψ' : Measure.map ψ' (volume.restrict (Icc c d)) = ν := by
    rw [← hmap, hψ'_meas.aemeasurable.map_map_of_aemeasurable hθ_aem,
      Measure.map_congr hae_left_ν, Measure.map_id]
  have h1 : AEStronglyMeasurable ((g ∘ θ) ∘ ψ') (volume.restrict (Icc c d)) :=
    (hmap_ψ' ▸ hg).comp_measurable hψ'_meas
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  simp only [Function.comp_apply, hψ'_eq u hu, hψ_right hu]

/-- For an absolutely continuous curve $\gamma$ on $[a, b]$ ($a \le b$), `ContourIntegrable γ a b f`
is equivalent to `IntervalIntegrable (fun t ↦ (deriv γ t) • f (γ t)) volume a b`, and
`contourIntegral γ a b f` equals `∫ t in a..b, (deriv γ t) • f (γ t)`. -/
theorem contourIntegrable_iff_and_contourIntegral_eq_of_absolutelyContinuousOnInterval
    {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → E} (hab : a ≤ b)
    (hAC : AbsolutelyContinuousOnInterval γ a b) :
    (ContourIntegrable γ a b f ↔
      IntervalIntegrable (fun t ↦ (deriv γ t) • f (γ t)) volume a b) ∧
    contourIntegral γ a b f = ∫ t in a..b, (deriv γ t) • f (γ t) := by
  have hcont : ContinuousOn γ (Icc a b) := uIcc_of_le hab ▸ hAC.continuousOn
  have hbv : BoundedVariationOn γ (Icc a b) := uIcc_of_le hab ▸ hAC.boundedVariationOn
  set θ := variationOnFromTo γ (Icc a b) a
  set η := naturalParameterization γ (Icc a b) a
  have hθ_a : θ a = 0 := variationOnFromTo.self _ _ _
  have hθ_b : θ b = pathLength γ a b := by
    simp only [θ, pathLength_def, variationOnFromTo.eq_of_le _ _ hab, inter_self]
  have hθ_AC : AbsolutelyContinuousOnInterval θ a b := by
    simpa only [θ, uIcc_of_le hab] using hAC.absolutelyContinuousOnInterval_variationOnFromTo
  have hθ_mono : MonotoneOn θ (Icc a b) :=
    variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn (left_mem_Icc.mpr hab)
  have hfac : EqOn (η ∘ θ) γ (Icc a b) := fun t ht ↦
    hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
      (left_mem_Icc.mpr hab) ht
  have hη_AC : AbsolutelyContinuousOnInterval η (θ a) (θ b) := by
    rw [hθ_a, hθ_b]
    exact hbv.absolutelyContinuousOnInterval_naturalParameterization hcont hab
  let g : ℝ → E := fun u ↦ deriv η u • f (η u)
  have himg_θ : θ '' Icc a b = Icc 0 (pathLength γ a b) :=
    hbv.image_variationOnFromTo_Icc hcont hab
  have hmap_uIcc : MapsTo θ (Icc a b) (uIcc (θ a) (θ b)) := by
    rw [hθ_a, hθ_b, uIcc_of_le (pathLength_nonneg γ a b), ← himg_θ]
    exact mapsTo_image θ (Icc a b)
  have hae_integrand : ∀ᵐ t ∂volume, t ∈ uIoc a b →
      deriv θ t • g (θ t) = (deriv γ t) • f (γ t) := by
    filter_upwards [hη_AC.ae_deriv_comp_of_monotoneOn hθ_AC hab hθ_mono hmap_uIcc,
      volume.ae_ne a, volume.ae_ne b] with t hch hta htb hmem
    rw [uIoc_of_le hab] at hmem
    have hto : t ∈ Ioo a b := ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩
    have heq_loc : η ∘ θ =ᶠ[𝓝 t] γ := by
      filter_upwards [Icc_mem_nhds hto.1 hto.2] with x hx
      exact hfac hx
    have hderiv_eq : deriv γ t = deriv θ t • deriv η (θ t) := by
      rw [← heq_loc.deriv_eq]
      exact hch (uIcc_of_le hab ▸ Ioo_subset_Icc_self hto)
    have hfac_t : η (θ t) = γ t := hfac (Ioo_subset_Icc_self hto)
    dsimp [g]
    rw [hfac_t, hderiv_eq, smul_assoc]
  have hae_integrand_restrict :
      (fun t ↦ deriv θ t • g (θ t)) =ᵐ[volume.restrict (uIoc a b)]
        fun t ↦ (deriv γ t) • f (γ t) :=
    (ae_restrict_iff' measurableSet_uIoc).mpr hae_integrand
  have hmap_θ := hθ_AC.map_withDensity_deriv_of_monotoneOn hab hθ_mono
  have hnonneg : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ deriv θ t := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact hθ_mono.derivWithin_nonneg
  -- Step 1: Forward implication (`ContourIntegrable → IntervalIntegrable`) and integral equality.
  have hfwd : ContourIntegrable γ a b f →
      IntervalIntegrable (fun t ↦ (deriv γ t) • f (γ t)) volume a b ∧
      contourIntegral γ a b f = ∫ t in a..b, (deriv γ t) • f (γ t) := by
    intro hg_int
    have hg_int' : IntervalIntegrable g volume (θ a) (θ b) := by
      rw [hθ_a, hθ_b]
      exact contourIntegrable_iff.mp hg_int
    have hcomp_int : IntervalIntegrable (fun t ↦ deriv θ t • g (θ t)) volume a b :=
      hθ_AC.intervalIntegrable_deriv_smul_comp_of_monotoneOn hab hθ_mono hg_int'
    have heq_int : ∫ t in a..b, deriv θ t • g (θ t) = ∫ u in θ a..θ b, g u :=
      hθ_AC.integral_deriv_smul_comp_of_monotoneOn hab hθ_mono hg_int'
    refine ⟨hcomp_int.congr_ae hae_integrand_restrict, ?_⟩
    rw [contourIntegral_def, ← hθ_a, ← hθ_b, ← heq_int]
    exact intervalIntegral.integral_congr_ae hae_integrand
  -- Step 2: Reverse implication (`IntervalIntegrable → ContourIntegrable`).
  have hbwd : IntervalIntegrable (fun t ↦ (deriv γ t) • f (γ t)) volume a b →
      ContourIntegrable γ a b f := by
    intro hγ_int
    have hcomp_int : IntervalIntegrable (fun t ↦ deriv θ t • g (θ t)) volume a b :=
      hγ_int.congr_ae hae_integrand_restrict.symm
    have hcomp_on : IntegrableOn (fun t ↦ deriv θ t • g (θ t)) (Icc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hcomp_int
    set μ0 : Measure ℝ := volume.restrict (Icc a b)
    set ν : Measure ℝ := μ0.withDensity (fun t ↦ ENNReal.ofReal (deriv θ t))
    have hθ_aem_μ0 : AEMeasurable θ μ0 :=
      (uIcc_of_le hab ▸ hθ_AC.continuousOn).aemeasurable measurableSet_Icc
    have hθ_aem_ν : AEMeasurable θ ν :=
      hθ_aem_μ0.mono_ac (withDensity_absolutelyContinuous _ _)
    have hg_comp_aem_ν : AEStronglyMeasurable (g ∘ θ) ν := by
      have hsm_μ0 : AEStronglyMeasurable (fun t ↦ (deriv θ t)⁻¹ • (deriv θ t • g (θ t))) μ0 :=
        ((measurable_deriv θ).inv.aestronglyMeasurable).smul hcomp_on.aestronglyMeasurable
      have hsm_ν : AEStronglyMeasurable (fun t ↦ (deriv θ t)⁻¹ • (deriv θ t • g (θ t))) ν :=
        hsm_μ0.mono_ac (withDensity_absolutelyContinuous _ _)
      refine hsm_ν.congr ?_
      change ∀ᵐ t ∂(μ0.withDensity (fun t ↦ ENNReal.ofReal (deriv θ t))),
        (deriv θ t)⁻¹ • (deriv θ t • g (θ t)) = (g ∘ θ) t
      rw [ae_withDensity_iff (measurable_deriv θ).ennreal_ofReal]
      filter_upwards [hnonneg] with t ht hpos
      have hd_ne : deriv θ t ≠ 0 := fun h0 ↦ by simp [h0] at hpos
      simp [Function.comp_apply, inv_smul_smul₀ hd_ne]
    have hmaps_Icc : MapsTo θ (Icc a b) (Icc (θ a) (θ b)) := by
      rw [hθ_a, hθ_b, ← himg_θ]
      exact mapsTo_image θ (Icc a b)
    have hsurj : SurjOn θ (Icc a b) (Icc (θ a) (θ b)) := by
      rw [SurjOn, hθ_a, hθ_b, himg_θ]
    have hν_Icc : ∀ᵐ t ∂ν, t ∈ Icc a b :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)
    have hg_aem_μL : AEStronglyMeasurable g (volume.restrict (Icc (θ a) (θ b))) :=
      aestronglyMeasurable_of_monotoneOn_map hab hθ_mono hmaps_Icc hsurj hν_Icc hθ_aem_ν hmap_θ
        hg_comp_aem_ν
    have hg_on : IntegrableOn g (Icc (θ a) (θ b)) volume :=
      (hθ_AC.integrableOn_deriv_smul_comp_iff_of_monotoneOn hab hθ_mono hg_aem_μL).mp hcomp_on
    have hθab : θ a ≤ θ b := hθ_mono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    have hg_int' : IntervalIntegrable g volume (θ a) (θ b) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hθab).mpr hg_on
    rw [contourIntegrable_iff, ← hθ_a, ← hθ_b]
    exact hg_int'
  refine ⟨⟨fun h ↦ (hfwd h).1, hbwd⟩, ?_⟩
  by_cases hci : ContourIntegrable γ a b f
  · exact (hfwd hci).2
  · have hni : ¬ IntervalIntegrable (fun t ↦ (deriv γ t) • f (γ t)) volume a b :=
      fun h ↦ hci (hbwd h)
    rw [contourIntegral_def,
      intervalIntegral.integral_undef (mt contourIntegrable_iff.mpr hci),
      intervalIntegral.integral_undef hni]

/-- For an absolutely continuous curve $\gamma$ on $[a, b]$ ($a \le b$), `ContourIntegrable γ a b f`
is equivalent to `IntervalIntegrable (fun t ↦ (deriv γ t) • f (γ t)) volume a b`. -/
theorem contourIntegrable_iff_of_absolutelyContinuousOnInterval
    {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → E} (hab : a ≤ b)
    (hAC : AbsolutelyContinuousOnInterval γ a b) :
    ContourIntegrable γ a b f ↔
      IntervalIntegrable (fun t ↦ (deriv γ t) • f (γ t)) volume a b :=
  (contourIntegrable_iff_and_contourIntegral_eq_of_absolutelyContinuousOnInterval hab hAC).1

/-- For an absolutely continuous curve $\gamma$ on $[a, b]$ ($a \le b$),
`contourIntegral γ a b f = ∫ t in a..b, (deriv γ t) • f (γ t)`. -/
theorem contourIntegral_eq_intervalIntegral_of_absolutelyContinuousOnInterval
    {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → E} (hab : a ≤ b)
    (hAC : AbsolutelyContinuousOnInterval γ a b) :
    contourIntegral γ a b f = ∫ t in a..b, (deriv γ t) • f (γ t) :=
  (contourIntegrable_iff_and_contourIntegral_eq_of_absolutelyContinuousOnInterval hab hAC).2

/-- For a Lipschitz curve $\gamma$ on $[a, b]$ ($a \le b$), `ContourIntegrable γ a b f` is
equivalent to `IntervalIntegrable (fun t ↦ (deriv γ t) • f (γ t)) volume a b`. -/
theorem contourIntegrable_iff_of_lipschitzOnWith {γ : ℝ → ℂ} {a b : ℝ} {C : ℝ≥0} {f : ℂ → E}
    (hab : a ≤ b) (hC : LipschitzOnWith C γ (Icc a b)) :
    ContourIntegrable γ a b f ↔
      IntervalIntegrable (fun t ↦ (deriv γ t) • f (γ t)) volume a b :=
  contourIntegrable_iff_of_absolutelyContinuousOnInterval hab
    ((uIcc_of_le hab).symm ▸ hC).absolutelyContinuousOnInterval

/-- For a Lipschitz curve $\gamma$ on $[a, b]$ ($a \le b$),
`contourIntegral γ a b f = ∫ t in a..b, (deriv γ t) • f (γ t)`. -/
theorem contourIntegral_eq_intervalIntegral_of_lipschitzOnWith {γ : ℝ → ℂ} {a b : ℝ} {C : ℝ≥0}
    {f : ℂ → E} (hab : a ≤ b) (hC : LipschitzOnWith C γ (Icc a b)) :
    contourIntegral γ a b f = ∫ t in a..b, (deriv γ t) • f (γ t) :=
  contourIntegral_eq_intervalIntegral_of_absolutelyContinuousOnInterval hab
    ((uIcc_of_le hab).symm ▸ hC).absolutelyContinuousOnInterval

end ContourIntegral

end RectifiablePaths

end PaperLib.SmirnovDomains
