/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Young Measures, Carathéodory Integrands, Barycenter Relaxation, and Rademacher Oscillation

This module develops parameterized probability Young measures, Carathéodory integrands, barycentric
Jensen relaxation inequalities, and oscillating Rademacher square-wave Young-measure generation in
the calculus of variations:

1. **Young measures and Markov kernels**: defines `MeasureTheory.IsYoungMeasure`, packages Markov
   kernels (`IsYoungMeasure.toKernel`, `IsYoungMeasure.isMarkovKernel_toKernel`), and proves
   closure under constants, Dirac families, and convex combinations
   (`IsYoungMeasure.smul_add_smul`, `isYoungMeasure_convexComb` via
   `TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul` and
   `MeasureTheory.ProbabilityMeasure.convexComb`), plus `not_isYoungMeasure_zero`.
2. **Duality pairing and Carathéodory integrands**: defines `MeasureTheory.youngPairing`
   (bilinearity, `youngPairing_convexComb`, bounds on `E →ᵇ ℝ` and `C₀(E, ℝ)`,
   `IsYoungMeasure.stronglyMeasurable_youngPairing`) and `MeasureTheory.IsCaratheodoryIntegrand`
   (algebraic closure, general Nemytskii measurability
   `IsCaratheodoryIntegrand.aestronglyMeasurable_comp_of_forall` via
   `MeasureTheory.AEStronglyMeasurable.apply_of_forall_of_continuousAt`, and metrizable uncurrying
   and pairing measurability `IsYoungMeasure.stronglyMeasurable_youngPairing_caratheodory`).
3. **Barycenters and Jensen relaxation**: defines `MeasureTheory.measureBarycenter`, proves
   `measureBarycenter_convexComb`, `eq_dirac_iff_youngPairing_norm_sub_eq_zero`,
   `ConvexOn.apply_measureBarycenter_le_youngPairing`, and
   `integral_apply_measureBarycenter_le_integral_youngPairing`.
4. **Rademacher oscillation and two-point Young measure**: constructs
   `MeasureTheory.symTwoPointMeasure` and `MeasureTheory.rademacherWave`, proving strict Jensen
   gap, `rademacherWave_add_half_period`, `tendsto_integral_mul_rademacherWave_zero` (via
   `MeasureTheory.Integrable.tendsto_integral_norm_translate_sub`), and
   `tendsto_integral_mul_comp_rademacherWave`.

## Main declarations

- `MeasureTheory.IsYoungMeasure`, `MeasureTheory.IsYoungMeasure.toKernel`,
  `MeasureTheory.IsYoungMeasure.isMarkovKernel_toKernel`, `MeasureTheory.isYoungMeasure_const`,
  `MeasureTheory.isYoungMeasure_dirac`, `MeasureTheory.IsYoungMeasure.smul_add_smul`,
  `MeasureTheory.isYoungMeasure_convexComb`, `MeasureTheory.not_isYoungMeasure_zero`
- `MeasureTheory.youngPairing`, `MeasureTheory.youngPairing_convexComb`,
  `MeasureTheory.IsYoungMeasure.stronglyMeasurable_youngPairing`
- `MeasureTheory.IsCaratheodoryIntegrand`,
  `MeasureTheory.IsCaratheodoryIntegrand.aestronglyMeasurable_comp_of_forall`,
  `MeasureTheory.IsCaratheodoryIntegrand.stronglyMeasurable_uncurry`,
  `MeasureTheory.IsCaratheodoryIntegrand.stronglyMeasurable_comp`,
  `MeasureTheory.IsCaratheodoryIntegrand.aestronglyMeasurable_comp`,
  `MeasureTheory.IsYoungMeasure.stronglyMeasurable_youngPairing_caratheodory`
- `MeasureTheory.measureBarycenter`, `MeasureTheory.measureBarycenter_convexComb`,
  `MeasureTheory.eq_dirac_iff_youngPairing_norm_sub_eq_zero`,
  `ConvexOn.apply_measureBarycenter_le_youngPairing`,
  `MeasureTheory.integral_apply_measureBarycenter_le_integral_youngPairing`
- `MeasureTheory.symTwoPointMeasure`, `MeasureTheory.rademacherWave`,
  `MeasureTheory.rademacherWave_add_half_period`,
  `MeasureTheory.tendsto_integral_mul_rademacherWave_zero`,
  `MeasureTheory.tendsto_integral_mul_comp_rademacherWave`

## References

* Athanasios E. Tzavaras, *Sustained Oscillations in Hyperbolic–Parabolic Systems*,
  arXiv:2404.18457 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology ZeroAtInfty

namespace MeasureTheory

/-! ### 1. Parameterized Probability Young Measures and Markov Kernels -/

section YoungMeasure

variable {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]

/-- A parameterized family of measures `ν : α → Measure E` is a **Young measure** if every fiber
`ν x` is a probability measure on `E` and every measurable-set evaluation `x ↦ ν x s` is measurable
on `α`. -/
@[expose] def IsYoungMeasure (ν : α → Measure E) : Prop :=
  (∀ x : α, IsProbabilityMeasure (ν x)) ∧
    ∀ s : Set E, MeasurableSet s → Measurable (fun x ↦ ν x s)

/-- Characterization of `IsYoungMeasure` by fiberwise probability measures and measurable set
evaluations. -/
@[simp, grind =] theorem isYoungMeasure_iff {ν : α → Measure E} :
    IsYoungMeasure ν ↔
      (∀ x : α, IsProbabilityMeasure (ν x)) ∧
        ∀ s : Set E, MeasurableSet s → Measurable (fun x ↦ ν x s) := Iff.rfl

/-- Every fiber of a Young measure is a probability measure. -/
theorem IsYoungMeasure.isProbabilityMeasure {ν : α → Measure E} (hν : IsYoungMeasure ν) (x : α) :
    IsProbabilityMeasure (ν x) := hν.1 x

/-- Evaluating a Young measure on any measurable set yields a measurable `[0, ∞]`-valued map. -/
theorem IsYoungMeasure.measurable_apply {ν : α → Measure E} (hν : IsYoungMeasure ν) {s : Set E}
    (hs : MeasurableSet s) : Measurable (fun x ↦ ν x s) := hν.2 s hs

/-- Every Young measure is measurable into `Measure E` equipped with the Giry `σ`-algebra. -/
theorem IsYoungMeasure.measurable {ν : α → Measure E} (hν : IsYoungMeasure ν) : Measurable ν :=
  Measure.measurable_of_measurable_coe ν fun _ hs ↦ hν.measurable_apply hs

/-- Every fiber of a Young measure assigns unit mass to `Set.univ`. -/
theorem IsYoungMeasure.measure_univ {ν : α → Measure E} (hν : IsYoungMeasure ν) (x : α) :
    ν x Set.univ = 1 := (hν.isProbabilityMeasure x).measure_univ

/-- Every fiber of a Young measure is nonzero. -/
theorem IsYoungMeasure.ne_zero {ν : α → Measure E} (hν : IsYoungMeasure ν) (x : α) : ν x ≠ 0 := by
  have := hν.isProbabilityMeasure x
  exact IsProbabilityMeasure.ne_zero (ν x)

/-- Packages a Young measure `ν : α → Measure E` as a measurable transition kernel
`ProbabilityTheory.Kernel α E`. -/
@[expose] noncomputable def IsYoungMeasure.toKernel {ν : α → Measure E} (hν : IsYoungMeasure ν) :
    ProbabilityTheory.Kernel α E := ⟨ν, hν.measurable⟩

/-- Definitional equality for `IsYoungMeasure.toKernel`. -/
theorem IsYoungMeasure.toKernel_def {ν : α → Measure E} (hν : IsYoungMeasure ν) :
    hν.toKernel = ⟨ν, hν.measurable⟩ := rfl

/-- Pointwise evaluation of `IsYoungMeasure.toKernel` recovers the fiber `ν x`. -/
@[simp, grind =] theorem IsYoungMeasure.toKernel_apply {ν : α → Measure E} (hν : IsYoungMeasure ν)
    (x : α) : hν.toKernel x = ν x := rfl

/-- The transition kernel packaged from a Young measure is a Markov kernel. -/
theorem IsYoungMeasure.isMarkovKernel_toKernel {ν : α → Measure E} (hν : IsYoungMeasure ν) :
    ProbabilityTheory.IsMarkovKernel hν.toKernel := ⟨fun x ↦ hν.isProbabilityMeasure x⟩

/-- Markov-kernel typeclass instance for `IsYoungMeasure.toKernel`. -/
instance IsYoungMeasure.instIsMarkovKernelToKernel {ν : α → Measure E} (hν : IsYoungMeasure ν) :
    ProbabilityTheory.IsMarkovKernel hν.toKernel := hν.isMarkovKernel_toKernel

/-- Conversely, the underlying map of any Markov kernel is a Young measure. -/
theorem isYoungMeasure_of_isMarkovKernel (κ : ProbabilityTheory.Kernel α E)
    [ProbabilityTheory.IsMarkovKernel κ] : IsYoungMeasure (fun x ↦ κ x) :=
  ⟨fun _ ↦ inferInstance, fun _ hs ↦ κ.measurable_coe hs⟩

/-- A spatially constant family equal to a fixed probability measure `μ₀` is a Young measure. -/
theorem isYoungMeasure_const (μ₀ : Measure E) [IsProbabilityMeasure μ₀] :
    IsYoungMeasure (fun _ : α ↦ μ₀) := ⟨fun _ ↦ inferInstance, fun _ _ ↦ measurable_const⟩

/-- For any measurable state map `u : α → E`, the elementary Dirac family
`x ↦ Measure.dirac (u x)` is a Young measure. -/
theorem isYoungMeasure_dirac {u : α → E} (hu : Measurable u) :
    IsYoungMeasure (fun x ↦ Measure.dirac (u x)) := by
  refine ⟨fun _ ↦ inferInstance, fun s hs ↦ ?_⟩
  simp_rw [Measure.dirac_apply' _ hs]
  exact measurable_one.indicator (hu hs)

/-- Pointwise convex combinations of two Young measures with extended-real weights `a + b = 1`
form a Young measure. -/
theorem IsYoungMeasure.smul_add_smul {ν₁ ν₂ : α → Measure E} (hν₁ : IsYoungMeasure ν₁)
    (hν₂ : IsYoungMeasure ν₂) {a b : ℝ≥0∞} (hab : a + b = 1) :
    IsYoungMeasure (fun x ↦ a • ν₁ x + b • ν₂ x) := by
  refine ⟨fun x ↦ ?_, fun s hs ↦ ?_⟩
  · have := hν₁.isProbabilityMeasure x
    have := hν₂.isProbabilityMeasure x
    exact TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hab (ν₁ x) (ν₂ x)
  · simp only [add_apply, smul_apply, smul_eq_mul]
    exact ((hν₁.measurable_apply hs).const_mul a).add ((hν₂.measurable_apply hs).const_mul b)

/-- Pointwise `ProbabilityMeasure.convexComb` mixtures of two Young-measure families of probability
measures form a Young measure. -/
theorem isYoungMeasure_convexComb {P Q : α → ProbabilityMeasure E}
    (hP : IsYoungMeasure (fun x ↦ (P x : Measure E)))
    (hQ : IsYoungMeasure (fun x ↦ (Q x : Measure E))) {a b : ℝ≥0∞} (hab : a + b = 1) :
    IsYoungMeasure (fun x ↦ (ProbabilityMeasure.convexComb hab (P x) (Q x) : Measure E)) := by
  simpa only [ProbabilityMeasure.toMeasure_convexComb] using hP.smul_add_smul hQ hab

/-- On a nonempty spatial domain `α`, the identically zero measure family is not a Young measure. -/
theorem not_isYoungMeasure_zero [Nonempty α] : ¬ IsYoungMeasure (0 : α → Measure E) :=
  fun h ↦ Nonempty.elim ‹Nonempty α› fun x₀ ↦
    zero_ne_one (α := ℝ≥0∞) (by simpa using h.measure_univ x₀)

/-- Non-vacuity witness: on `ℝ` with target `ℝ`, `x ↦ δ_x` is a Young measure. -/
theorem exists_isYoungMeasure_real : ∃ ν : ℝ → Measure ℝ, IsYoungMeasure ν :=
  ⟨fun x ↦ Measure.dirac x, isYoungMeasure_dirac measurable_id⟩

/-- Non-tautology witness: on `ℝ` with target `ℝ`, there is a family that is not a Young measure. -/
theorem exists_not_isYoungMeasure_real : ∃ ν : ℝ → Measure ℝ, ¬ IsYoungMeasure ν :=
  ⟨0, not_isYoungMeasure_zero⟩

end YoungMeasure

/-! ### 2. Young Duality Pairing and Carathéodory Integrands -/

section YoungPairing

variable {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]

/-- The **Young duality pairing** `⟨μ, φ⟩ = ∫ z, φ z ∂μ` of a measure `μ` on `E` with a scalar test
function `φ : E → ℝ`. -/
@[expose] noncomputable def youngPairing (μ : Measure E) (φ : E → ℝ) : ℝ := ∫ z, φ z ∂μ

/-- Definitional integral formula for `youngPairing`. -/
@[grind =] theorem youngPairing_apply (μ : Measure E) (φ : E → ℝ) :
    youngPairing μ φ = ∫ z, φ z ∂μ := rfl

/-- Pairing the zero measure against any test function yields `0`. -/
@[simp, grind =] theorem youngPairing_zero_left (φ : E → ℝ) : youngPairing (0 : Measure E) φ = 0 :=
  integral_zero_measure φ

/-- Pairing any measure against the zero test function yields `0`. -/
@[simp, grind =] theorem youngPairing_zero_right (μ : Measure E) : youngPairing μ 0 = 0 :=
  integral_zero E ℝ

/-- Pairing a Dirac measure `Measure.dirac y` against `φ` evaluates `φ` at `y`. -/
@[simp, grind =] theorem youngPairing_dirac [MeasurableSingletonClass E] (y : E) (φ : E → ℝ) :
    youngPairing (Measure.dirac y) φ = φ y := by simp [youngPairing_apply]

/-- Pairing a probability measure `μ` against a constant `c : ℝ` equals `c`. -/
theorem youngPairing_const (μ : Measure E) [IsProbabilityMeasure μ] (c : ℝ) :
    youngPairing μ (fun _ ↦ c) = c := by simp [youngPairing_apply]

/-- Additivity of `youngPairing` in the test-function argument for `μ`-integrable functions. -/
theorem youngPairing_add {μ : Measure E} {φ₁ φ₂ : E → ℝ} (hφ₁ : Integrable φ₁ μ)
    (hφ₂ : Integrable φ₂ μ) :
    youngPairing μ (fun z ↦ φ₁ z + φ₂ z) = youngPairing μ φ₁ + youngPairing μ φ₂ :=
  integral_add hφ₁ hφ₂

/-- Subtraction linearity of `youngPairing` in the test-function argument. -/
theorem youngPairing_sub {μ : Measure E} {φ₁ φ₂ : E → ℝ} (hφ₁ : Integrable φ₁ μ)
    (hφ₂ : Integrable φ₂ μ) :
    youngPairing μ (fun z ↦ φ₁ z - φ₂ z) = youngPairing μ φ₁ - youngPairing μ φ₂ :=
  integral_sub hφ₁ hφ₂

/-- Negation homogeneity of `youngPairing` in the test-function argument. -/
theorem youngPairing_neg (μ : Measure E) (φ : E → ℝ) :
    youngPairing μ (fun z ↦ -φ z) = -youngPairing μ φ := integral_neg φ

/-- Left real-scalar homogeneity of `youngPairing` in the test-function argument. -/
theorem youngPairing_const_mul (μ : Measure E) (c : ℝ) (φ : E → ℝ) :
    youngPairing μ (fun z ↦ c * φ z) = c * youngPairing μ φ := integral_const_mul c φ

/-- Right real-scalar homogeneity of `youngPairing` in the test-function argument. -/
theorem youngPairing_mul_const (μ : Measure E) (φ : E → ℝ) (c : ℝ) :
    youngPairing μ (fun z ↦ φ z * c) = youngPairing μ φ * c := integral_mul_const c φ

/-- Almost-everywhere monotonicity of `youngPairing` for `μ`-integrable scalar functions. -/
theorem youngPairing_mono_ae {μ : Measure E} {φ₁ φ₂ : E → ℝ} (hφ₁ : Integrable φ₁ μ)
    (hφ₂ : Integrable φ₂ μ) (hle : φ₁ ≤ᵐ[μ] φ₂) : youngPairing μ φ₁ ≤ youngPairing μ φ₂ :=
  integral_mono_ae hφ₁ hφ₂ hle

/-- Additivity of `youngPairing` in the measure argument. -/
theorem youngPairing_add_measure {μ₁ μ₂ : Measure E} {φ : E → ℝ} (h₁ : Integrable φ μ₁)
    (h₂ : Integrable φ μ₂) :
    youngPairing (μ₁ + μ₂) φ = youngPairing μ₁ φ + youngPairing μ₂ φ :=
  integral_add_measure h₁ h₂

/-- Extended-nonnegative scalar homogeneity of `youngPairing` in the measure argument. -/
theorem youngPairing_smul_measure (a : ℝ≥0∞) (μ : Measure E) (φ : E → ℝ) :
    youngPairing (a • μ) φ = a.toReal * youngPairing μ φ := by
  simp [youngPairing_apply, integral_smul_measure]

/-- Linearity of `youngPairing` with respect to finite `ℝ≥0∞`-weighted measure combinations. -/
theorem youngPairing_smul_add_smul {μ₁ μ₂ : Measure E} {φ : E → ℝ} {a b : ℝ≥0∞} (ha : a ≠ ∞)
    (hb : b ≠ ∞) (h₁ : Integrable φ μ₁) (h₂ : Integrable φ μ₂) :
    youngPairing (a • μ₁ + b • μ₂) φ =
      a.toReal * youngPairing μ₁ φ + b.toReal * youngPairing μ₂ φ := by
  rw [youngPairing_add_measure (h₁.smul_measure ha) (h₂.smul_measure hb),
    youngPairing_smul_measure, youngPairing_smul_measure]

/-- Affinity of `youngPairing` across `ProbabilityMeasure.convexComb` mixtures. -/
theorem youngPairing_convexComb {a b : ℝ≥0∞} (hab : a + b = 1) (P Q : ProbabilityMeasure E)
    {φ : E → ℝ} (hP : Integrable φ (P : Measure E)) (hQ : Integrable φ (Q : Measure E)) :
    youngPairing (ProbabilityMeasure.convexComb hab P Q : Measure E) φ =
      a.toReal * youngPairing (P : Measure E) φ + b.toReal * youngPairing (Q : Measure E) φ := by
  obtain ⟨ha, hb⟩ := ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)
  rw [ProbabilityMeasure.toMeasure_convexComb]
  exact youngPairing_smul_add_smul ha hb hP hQ

/-- Fiberwise strong measurability of `x ↦ youngPairing (ν x) φ` for any Young measure `ν` and
strongly measurable test function `φ : E → ℝ`. -/
theorem IsYoungMeasure.stronglyMeasurable_youngPairing {ν : α → Measure E}
    (hν : IsYoungMeasure ν) {φ : E → ℝ} (hφ : StronglyMeasurable φ) :
    StronglyMeasurable (fun x ↦ youngPairing (ν x) φ) := by
  simpa only [youngPairing_apply, hν.toKernel_apply] using hφ.integral_kernel (κ := hν.toKernel)

/-- Fiberwise measurability of `x ↦ youngPairing (ν x) φ` for any Young measure `ν` and strongly
measurable test function `φ : E → ℝ`. -/
theorem IsYoungMeasure.measurable_youngPairing {ν : α → Measure E} (hν : IsYoungMeasure ν)
    {φ : E → ℝ} (hφ : StronglyMeasurable φ) :
    Measurable (fun x ↦ youngPairing (ν x) φ) :=
  (hν.stronglyMeasurable_youngPairing hφ).measurable

end YoungPairing

section YoungPairingTopological

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Supremum-norm bound `|⟨μ, φ⟩| ≤ ‖φ‖` for any probability measure `μ` on `E` and bounded
continuous test function `φ : E →ᵇ ℝ`. -/
theorem abs_youngPairing_boundedContinuousFunction_le (μ : Measure E) [IsProbabilityMeasure μ]
    (φ : E →ᵇ ℝ) : |youngPairing μ φ| ≤ ‖φ‖ := by
  simpa only [youngPairing_apply, Real.norm_eq_abs] using φ.norm_integral_le_norm μ

/-- Supremum-norm bound `|⟨μ, φ⟩| ≤ ‖φ‖` for any probability measure `μ` on `E` and continuous test
function vanishing at infinity `φ : C₀(E, ℝ)`. -/
theorem abs_youngPairing_zeroAtInfty_le (μ : Measure E) [IsProbabilityMeasure μ]
    (φ : C₀(E, ℝ)) : |youngPairing μ φ| ≤ ‖φ‖ :=
  abs_youngPairing_boundedContinuousFunction_le μ φ.toBCF

/-- Unconditional affinity of `youngPairing` on `ProbabilityMeasure.convexComb` on `E →ᵇ ℝ`. -/
theorem youngPairing_convexComb_boundedContinuousFunction {a b : ℝ≥0∞} (hab : a + b = 1)
    (P Q : ProbabilityMeasure E) (φ : E →ᵇ ℝ) :
    youngPairing (ProbabilityMeasure.convexComb hab P Q : Measure E) φ =
      a.toReal * youngPairing (P : Measure E) φ + b.toReal * youngPairing (Q : Measure E) φ :=
  youngPairing_convexComb hab P Q (φ.integrable _) (φ.integrable _)

/-- Unconditional affinity of `youngPairing` on `ProbabilityMeasure.convexComb` on `C₀(E, ℝ)`. -/
theorem youngPairing_convexComb_zeroAtInfty {a b : ℝ≥0∞} (hab : a + b = 1)
    (P Q : ProbabilityMeasure E) (φ : C₀(E, ℝ)) :
    youngPairing (ProbabilityMeasure.convexComb hab P Q : Measure E) φ =
      a.toReal * youngPairing (P : Measure E) φ + b.toReal * youngPairing (Q : Measure E) φ :=
  youngPairing_convexComb hab P Q (φ.toBCF.integrable _) (φ.toBCF.integrable _)

end YoungPairingTopological

section CaratheodoryIntegrand

variable {α E : Type*} [MeasurableSpace α] [TopologicalSpace E]

/-- A two-variable function `f : α → E → ℝ` is a **Carathéodory integrand** if every spatial
section `x ↦ f x z` is measurable on `α` and every state fiber `z ↦ f x z` is continuous on `E`. -/
@[expose] def IsCaratheodoryIntegrand (f : α → E → ℝ) : Prop :=
  (∀ z : E, Measurable (fun x ↦ f x z)) ∧ ∀ x : α, Continuous (f x)

/-- Characterization of `IsCaratheodoryIntegrand` by spatial measurability and state-fiber
continuity. -/
@[simp, grind =] theorem isCaratheodoryIntegrand_iff {f : α → E → ℝ} :
    IsCaratheodoryIntegrand f ↔
      (∀ z : E, Measurable (fun x ↦ f x z)) ∧ ∀ x : α, Continuous (f x) := Iff.rfl

/-- Spatial measurability of `x ↦ f x z` at fixed `z : E` for a Carathéodory integrand `f`. -/
theorem IsCaratheodoryIntegrand.measurable_fst {f : α → E → ℝ} (hf : IsCaratheodoryIntegrand f)
    (z : E) : Measurable (fun x ↦ f x z) := hf.1 z

/-- Spatial strong measurability of `x ↦ f x z` at fixed `z : E` for a Carathéodory integrand. -/
theorem IsCaratheodoryIntegrand.stronglyMeasurable_fst {f : α → E → ℝ}
    (hf : IsCaratheodoryIntegrand f) (z : E) : StronglyMeasurable (fun x ↦ f x z) :=
  (hf.measurable_fst z).stronglyMeasurable

/-- Spatial almost-everywhere strong measurability of `x ↦ f x z` at fixed `z : E`. -/
theorem IsCaratheodoryIntegrand.aestronglyMeasurable_fst {f : α → E → ℝ}
    (hf : IsCaratheodoryIntegrand f) (μ : Measure α) (z : E) :
    AEStronglyMeasurable (fun x ↦ f x z) μ := (hf.measurable_fst z).aestronglyMeasurable

/-- Fiberwise continuity of `z ↦ f x z` at fixed `x : α` for a Carathéodory integrand `f`. -/
theorem IsCaratheodoryIntegrand.continuous_snd {f : α → E → ℝ} (hf : IsCaratheodoryIntegrand f)
    (x : α) : Continuous (f x) := hf.2 x

/-- The identically zero integrand is a Carathéodory integrand. -/
theorem isCaratheodoryIntegrand_zero : IsCaratheodoryIntegrand (0 : α → E → ℝ) :=
  ⟨fun _ ↦ measurable_const, fun _ ↦ continuous_const⟩

/-- Any constant integrand `(x, z) ↦ c` is a Carathéodory integrand. -/
theorem isCaratheodoryIntegrand_const (c : ℝ) :
    IsCaratheodoryIntegrand (fun (_ : α) (_ : E) ↦ c) :=
  ⟨fun _ ↦ measurable_const, fun _ ↦ continuous_const⟩

/-- Any state-independent measurable function `(x, z) ↦ ψ x` is a Carathéodory integrand. -/
theorem isCaratheodoryIntegrand_fst {ψ : α → ℝ} (hψ : Measurable ψ) :
    IsCaratheodoryIntegrand (fun x (_ : E) ↦ ψ x) := ⟨fun _ ↦ hψ, fun _ ↦ continuous_const⟩

/-- Any spatially autonomous continuous function `(x, z) ↦ φ z` is a Carathéodory integrand. -/
theorem isCaratheodoryIntegrand_snd {φ : E → ℝ} (hφ : Continuous φ) :
    IsCaratheodoryIntegrand (fun (_ : α) z ↦ φ z) := ⟨fun _ ↦ measurable_const, fun _ ↦ hφ⟩

/-- Every separable tensor-product integrand `(x, z) ↦ ψ x * φ z` with `ψ` measurable and `φ`
continuous is a Carathéodory integrand. -/
theorem isCaratheodoryIntegrand_mul_of_measurable_of_continuous {ψ : α → ℝ} {φ : E → ℝ}
    (hψ : Measurable ψ) (hφ : Continuous φ) :
    IsCaratheodoryIntegrand (fun x z ↦ ψ x * φ z) :=
  ⟨fun z ↦ hψ.mul_const (φ z), fun _ ↦ continuous_const.mul hφ⟩

/-- Pointwise sum of two Carathéodory integrands. -/
theorem IsCaratheodoryIntegrand.add {f g : α → E → ℝ} (hf : IsCaratheodoryIntegrand f)
    (hg : IsCaratheodoryIntegrand g) : IsCaratheodoryIntegrand (fun x z ↦ f x z + g x z) :=
  ⟨fun z ↦ (hf.measurable_fst z).add (hg.measurable_fst z),
    fun x ↦ (hf.continuous_snd x).add (hg.continuous_snd x)⟩

/-- Pointwise difference of two Carathéodory integrands. -/
theorem IsCaratheodoryIntegrand.sub {f g : α → E → ℝ} (hf : IsCaratheodoryIntegrand f)
    (hg : IsCaratheodoryIntegrand g) : IsCaratheodoryIntegrand (fun x z ↦ f x z - g x z) :=
  ⟨fun z ↦ (hf.measurable_fst z).sub (hg.measurable_fst z),
    fun x ↦ (hf.continuous_snd x).sub (hg.continuous_snd x)⟩

/-- Pointwise negation of a Carathéodory integrand. -/
theorem IsCaratheodoryIntegrand.neg {f : α → E → ℝ} (hf : IsCaratheodoryIntegrand f) :
    IsCaratheodoryIntegrand (fun x z ↦ -f x z) :=
  ⟨fun z ↦ (hf.measurable_fst z).neg, fun x ↦ (hf.continuous_snd x).neg⟩

/-- Left real-scalar multiple of a Carathéodory integrand. -/
theorem IsCaratheodoryIntegrand.const_mul {f : α → E → ℝ} (hf : IsCaratheodoryIntegrand f)
    (c : ℝ) : IsCaratheodoryIntegrand (fun x z ↦ c * f x z) :=
  ⟨fun z ↦ (hf.measurable_fst z).const_mul c, fun x ↦ continuous_const.mul (hf.continuous_snd x)⟩

/-- Right real-scalar multiple of a Carathéodory integrand. -/
theorem IsCaratheodoryIntegrand.mul_const {f : α → E → ℝ} (hf : IsCaratheodoryIntegrand f)
    (c : ℝ) : IsCaratheodoryIntegrand (fun x z ↦ f x z * c) :=
  ⟨fun z ↦ (hf.measurable_fst z).mul_const c, fun x ↦ (hf.continuous_snd x).mul continuous_const⟩

/-- Pointwise product of two Carathéodory integrands. -/
theorem IsCaratheodoryIntegrand.mul {f g : α → E → ℝ} (hf : IsCaratheodoryIntegrand f)
    (hg : IsCaratheodoryIntegrand g) : IsCaratheodoryIntegrand (fun x z ↦ f x z * g x z) :=
  ⟨fun z ↦ (hf.measurable_fst z).mul (hg.measurable_fst z),
    fun x ↦ (hf.continuous_snd x).mul (hg.continuous_snd x)⟩

/-- Natural-number power of a Carathéodory integrand. -/
theorem IsCaratheodoryIntegrand.pow {f : α → E → ℝ} (hf : IsCaratheodoryIntegrand f) (n : ℕ) :
    IsCaratheodoryIntegrand (fun x z ↦ f x z ^ n) :=
  ⟨fun z ↦ (hf.measurable_fst z).pow_const n, fun x ↦ (hf.continuous_snd x).pow n⟩

/-- Pointwise absolute value of a Carathéodory integrand. -/
theorem IsCaratheodoryIntegrand.abs {f : α → E → ℝ} (hf : IsCaratheodoryIntegrand f) :
    IsCaratheodoryIntegrand (fun x z ↦ |f x z|) :=
  ⟨fun z ↦ continuous_abs.measurable.comp (hf.measurable_fst z),
    fun x ↦ (hf.continuous_snd x).abs⟩

/-- Precomposing a Carathéodory integrand in the state variable with a continuous map preserves the
Carathéodory property. -/
theorem IsCaratheodoryIntegrand.comp_continuous_right {E' : Type*} [TopologicalSpace E']
    {f : α → E → ℝ} (hf : IsCaratheodoryIntegrand f) {h : E' → E} (hh : Continuous h) :
    IsCaratheodoryIntegrand (fun x z ↦ f x (h z)) :=
  ⟨fun z ↦ hf.measurable_fst (h z), fun x ↦ (hf.continuous_snd x).comp hh⟩

/-- Postcomposing a Carathéodory integrand with a continuous scalar function `g : ℝ → ℝ` preserves
the Carathéodory property. -/
theorem _root_.Continuous.comp_isCaratheodoryIntegrand {g : ℝ → ℝ} (hg : Continuous g)
    {f : α → E → ℝ} (hf : IsCaratheodoryIntegrand f) :
    IsCaratheodoryIntegrand (fun x z ↦ g (f x z)) :=
  ⟨fun z ↦ hg.measurable.comp (hf.measurable_fst z), fun x ↦ hg.comp (hf.continuous_snd x)⟩

/-- **Nemytskii superposition measurability on arbitrary topological spaces** (bridging
`MeasureTheory.AEStronglyMeasurable.apply_of_forall_of_continuousAt`): for any topological space `E`
(without metrizability or second-countability), any Carathéodory integrand `f : α → E → ℝ`, and any
`μ`-almost everywhere strongly measurable state map `u : α → E`, the composite `x ↦ f x (u x)` is
`μ`-almost everywhere strongly measurable. -/
theorem IsCaratheodoryIntegrand.aestronglyMeasurable_comp_of_forall {f : α → E → ℝ}
    (hf : IsCaratheodoryIntegrand f) {μ : Measure α} {u : α → E}
    (hu : AEStronglyMeasurable u μ) : AEStronglyMeasurable (fun x ↦ f x (u x)) μ :=
  hu.apply_of_forall_of_continuousAt (fun z ↦ hf.aestronglyMeasurable_fst μ z)
    (.of_forall fun x ↦ (hf.continuous_snd x).continuousAt)

/-- **Nemytskii integrability under a dominating `L¹` bound**: if `f : α → E → ℝ` is a Carathéodory
integrand on an arbitrary topological space `E`, `u : α → E` is `μ`-almost everywhere strongly
measurable, `g : α → ℝ` is `μ`-integrable, and `|f x (u x)| ≤ g x` `μ`-almost everywhere, then
`x ↦ f x (u x)` is `μ`-integrable. -/
theorem IsCaratheodoryIntegrand.integrable_comp_of_bound {f : α → E → ℝ}
    (hf : IsCaratheodoryIntegrand f) {μ : Measure α} {u : α → E} (hu : AEStronglyMeasurable u μ)
    {g : α → ℝ} (hg : Integrable g μ) (hbound : ∀ᵐ x ∂μ, |f x (u x)| ≤ g x) :
    Integrable (fun x ↦ f x (u x)) μ := by
  refine hg.mono' (hf.aestronglyMeasurable_comp_of_forall hu) ?_
  filter_upwards [hbound] with x hx
  simpa only [Real.norm_eq_abs] using hx

/-- Non-vacuity witness: `(x, z) ↦ x * z ^ 2` on `ℝ × ℝ` is a Carathéodory integrand. -/
theorem exists_isCaratheodoryIntegrand_real :
    ∃ f : ℝ → ℝ → ℝ, IsCaratheodoryIntegrand f ∧ f 1 2 ≠ f 0 2 ∧ f 1 2 ≠ f 1 0 :=
  ⟨fun x z ↦ x * z ^ 2,
    isCaratheodoryIntegrand_mul_of_measurable_of_continuous measurable_id (continuous_id.pow 2),
    by norm_num, by norm_num⟩

/-- On any nonempty domain `α`, the Heaviside step integrand `(x, z) ↦ (Set.Ici 0).indicator 1 z` on
`α × ℝ` fails fiberwise continuity at `0` and hence is not a Carathéodory integrand. -/
theorem not_isCaratheodoryIntegrand_indicator_Ici [Nonempty α] :
    ¬ IsCaratheodoryIntegrand
      (fun (_ : α) (z : ℝ) ↦ (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) z) := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  intro hf
  have hcont := (hf.continuous_snd x₀).continuousAt (x := (0 : ℝ))
  have htend : Tendsto (fun n : ℕ ↦ -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hval := hcont.tendsto.comp htend
  have hzero : (fun n : ℕ ↦ (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
      (-((1 : ℝ) / ((n : ℝ) + 1)))) = fun _ ↦ (0 : ℝ) :=
    funext fun _ ↦ indicator_of_notMem (notMem_Ici.mpr (neg_neg_of_pos (by positivity))) _
  have hone : (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (0 : ℝ) = 1 :=
    indicator_of_mem (Set.mem_Ici.mpr le_rfl) _
  rw [Function.comp_def, hzero, hone] at hval
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hval)

/-- Non-tautology witness: there is a function `f : ℝ → ℝ → ℝ` that is not Carathéodory. -/
theorem exists_not_isCaratheodoryIntegrand_real :
    ∃ f : ℝ → ℝ → ℝ, ¬ IsCaratheodoryIntegrand f :=
  ⟨fun _ z ↦ (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) z,
    not_isCaratheodoryIntegrand_indicator_Ici⟩

end CaratheodoryIntegrand

section CaratheodoryMetrizable

variable {α E : Type*} [MeasurableSpace α] [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- On a second-countable metrizable space `E` with measurable open sets, every Carathéodory
integrand `f : α → E → ℝ` is jointly strongly measurable on `α × E`. -/
theorem IsCaratheodoryIntegrand.stronglyMeasurable_uncurry {f : α → E → ℝ}
    (hf : IsCaratheodoryIntegrand f) : StronglyMeasurable (uncurry f) :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (fun x ↦ hf.continuous_snd x) (fun z ↦ hf.stronglyMeasurable_fst z)).comp_measurable
      measurable_swap

/-- Joint product measurability `(x, z) ↦ f x z` of a Carathéodory integrand on `α × E`. -/
theorem IsCaratheodoryIntegrand.measurable_uncurry {f : α → E → ℝ}
    (hf : IsCaratheodoryIntegrand f) : Measurable (uncurry f) :=
  hf.stronglyMeasurable_uncurry.measurable

/-- **Nemytskii strong measurability**: for any Carathéodory integrand `f : α → E → ℝ` on a
second-countable metrizable space `E` with measurable open sets and any measurable map `u : α → E`,
the composite `x ↦ f x (u x)` is strongly measurable on `α`. -/
theorem IsCaratheodoryIntegrand.stronglyMeasurable_comp {f : α → E → ℝ}
    (hf : IsCaratheodoryIntegrand f) {u : α → E} (hu : Measurable u) :
    StronglyMeasurable (fun x ↦ f x (u x)) :=
  hf.stronglyMeasurable_uncurry.comp_measurable (measurable_id.prodMk hu)

/-- Measurability of the Nemytskii superposition `x ↦ f x (u x)` for measurable `u : α → E`. -/
theorem IsCaratheodoryIntegrand.measurable_comp {f : α → E → ℝ} (hf : IsCaratheodoryIntegrand f)
    {u : α → E} (hu : Measurable u) : Measurable (fun x ↦ f x (u x)) :=
  (hf.stronglyMeasurable_comp hu).measurable

/-- Almost-everywhere strong measurability of `x ↦ f x (u x)` for any `μ`-almost everywhere
measurable map `u : α → E` into a second-countable metrizable space with measurable open sets. -/
theorem IsCaratheodoryIntegrand.aestronglyMeasurable_comp {f : α → E → ℝ}
    (hf : IsCaratheodoryIntegrand f) {μ : Measure α} {u : α → E} (hu : AEMeasurable u μ) :
    AEStronglyMeasurable (fun x ↦ f x (u x)) μ :=
  hf.aestronglyMeasurable_comp_of_forall hu.aestronglyMeasurable

/-- **Young-pairing measurability for Carathéodory integrands**: for any Young measure
`ν : α → Measure E` on a second-countable metrizable space `E` with measurable open sets and any
Carathéodory integrand `f : α → E → ℝ`, the fiberwise pairing `x ↦ youngPairing (ν x) (f x)` is
strongly measurable on `α`. -/
theorem IsYoungMeasure.stronglyMeasurable_youngPairing_caratheodory {ν : α → Measure E}
    (hν : IsYoungMeasure ν) {f : α → E → ℝ} (hf : IsCaratheodoryIntegrand f) :
    StronglyMeasurable (fun x ↦ youngPairing (ν x) (f x)) := by
  simpa only [youngPairing_apply, hν.toKernel_apply] using
    hf.stronglyMeasurable_uncurry.integral_kernel_prod_right (κ := hν.toKernel)

/-- Measurability of the fiberwise pairing `x ↦ youngPairing (ν x) (f x)` for a Young measure `ν`
and a Carathéodory integrand `f`. -/
theorem IsYoungMeasure.measurable_youngPairing_caratheodory {ν : α → Measure E}
    (hν : IsYoungMeasure ν) {f : α → E → ℝ} (hf : IsCaratheodoryIntegrand f) :
    Measurable (fun x ↦ youngPairing (ν x) (f x)) :=
  (hν.stronglyMeasurable_youngPairing_caratheodory hf).measurable

end CaratheodoryMetrizable

/-! ### 3. Barycenters, Jensen's Inequality, and Variational Relaxation -/

section Barycenter

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **barycenter** (center of mass) `∫ z, z ∂μ` of a measure `μ` on a real normed space `E`. -/
@[expose] noncomputable def measureBarycenter (μ : Measure E) : E := ∫ z, z ∂μ

/-- Definitional Bochner-integral formula for `measureBarycenter`. -/
theorem measureBarycenter_def (μ : Measure E) : measureBarycenter μ = ∫ z, z ∂μ := rfl

/-- On `ℝ`, the barycenter of a measure coincides with its Young duality pairing against `id`. -/
theorem measureBarycenter_real_eq_youngPairing (μ : Measure ℝ) :
    measureBarycenter μ = youngPairing μ id := rfl

/-- The barycenter of the zero measure is `0`. -/
@[simp, grind =] theorem measureBarycenter_zero : measureBarycenter (0 : Measure E) = 0 :=
  integral_zero_measure id

/-- On a real Banach space with measurable singletons, the barycenter of `Measure.dirac y` is
`y`. -/
@[simp, grind =]
theorem measureBarycenter_dirac [CompleteSpace E] [MeasurableSingletonClass E] (y : E) :
    measureBarycenter (Measure.dirac y) = y := by simp [measureBarycenter_def]

/-- Scaling a measure by `a : ℝ≥0∞` scales its barycenter by `a.toReal`. -/
theorem measureBarycenter_smul (a : ℝ≥0∞) (μ : Measure E) :
    measureBarycenter (a • μ) = a.toReal • measureBarycenter μ := by
  simp [measureBarycenter_def, integral_smul_measure]

/-- Additivity of `measureBarycenter` for measures with integrable identity map. -/
theorem measureBarycenter_add {μ₁ μ₂ : Measure E} (h₁ : Integrable (id : E → E) μ₁)
    (h₂ : Integrable (id : E → E) μ₂) :
    measureBarycenter (μ₁ + μ₂) = measureBarycenter μ₁ + measureBarycenter μ₂ :=
  integral_add_measure h₁ h₂

/-- Linearity of `measureBarycenter` across finite `ℝ≥0∞`-weighted measure combinations. -/
theorem measureBarycenter_smul_add_smul {μ₁ μ₂ : Measure E} {a b : ℝ≥0∞} (ha : a ≠ ∞)
    (hb : b ≠ ∞) (h₁ : Integrable (id : E → E) μ₁) (h₂ : Integrable (id : E → E) μ₂) :
    measureBarycenter (a • μ₁ + b • μ₂) =
      a.toReal • measureBarycenter μ₁ + b.toReal • measureBarycenter μ₂ := by
  rw [measureBarycenter_add (h₁.smul_measure ha) (h₂.smul_measure hb),
    measureBarycenter_smul, measureBarycenter_smul]

/-- Affinity of `measureBarycenter` across `ProbabilityMeasure.convexComb` mixtures. -/
theorem measureBarycenter_convexComb {a b : ℝ≥0∞} (hab : a + b = 1) (P Q : ProbabilityMeasure E)
    (hP : Integrable (id : E → E) (P : Measure E))
    (hQ : Integrable (id : E → E) (Q : Measure E)) :
    measureBarycenter (ProbabilityMeasure.convexComb hab P Q : Measure E) =
      a.toReal • measureBarycenter (P : Measure E) +
        b.toReal • measureBarycenter (Q : Measure E) := by
  obtain ⟨ha, hb⟩ := ENNReal.add_ne_top.mp (hab ▸ ENNReal.one_ne_top)
  rw [ProbabilityMeasure.toMeasure_convexComb]
  exact measureBarycenter_smul_add_smul ha hb hP hQ

/-- Fiberwise strong measurability of `x ↦ measureBarycenter (ν x)` for any Young measure `ν` into
a second-countable real normed space with measurable open sets. -/
theorem IsYoungMeasure.stronglyMeasurable_measureBarycenter {α : Type*} [MeasurableSpace α]
    [SecondCountableTopology E] [OpensMeasurableSpace E] {ν : α → Measure E}
    (hν : IsYoungMeasure ν) : StronglyMeasurable (fun x ↦ measureBarycenter (ν x)) := by
  simpa only [measureBarycenter_def, hν.toKernel_apply, id_eq] using
    (measurable_id.stronglyMeasurable (α := E)).integral_kernel (κ := hν.toKernel)

end Barycenter

section DiracCharacterization

private lemma eq_dirac_iff_ae_eq {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {μ : Measure E} [IsProbabilityMeasure μ] {y : E} :
    μ = Measure.dirac y ↔ ∀ᵐ z ∂μ, z = y := by
  have h : (∀ᵐ z ∂μ, z = y) ↔ μ = μ {y} • Measure.dirac y := by
    simpa only [Finset.mem_singleton, Finset.sum_singleton] using
      Measure.ae_mem_finset_iff (μ := μ) (s := {y})
  rw [h]
  refine ⟨fun hμ ↦ by rw [hμ, Measure.dirac_apply_of_mem (mem_singleton y), one_smul], fun hμ ↦ ?_⟩
  have h1 : μ {y} = 1 := by
    simpa only [measure_univ, smul_apply, smul_eq_mul, mul_one] using
      (congrArg (· Set.univ) hμ).symm
  rw [hμ, h1, one_smul]

/-- **Metric Dirac characterization**: for a probability measure `μ` on a normed additive group `E`
with measurable singletons such that `z ↦ ‖z - y‖` is `μ`-integrable, `μ = Measure.dirac y` if and
only if `youngPairing μ (fun z ↦ ‖z - y‖) = 0`. -/
theorem eq_dirac_iff_youngPairing_norm_sub_eq_zero {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [NormedAddCommGroup E] {μ : Measure E} [IsProbabilityMeasure μ]
    {y : E} (hint : Integrable (fun z ↦ ‖z - y‖) μ) :
    μ = Measure.dirac y ↔ youngPairing μ (fun z ↦ ‖z - y‖) = 0 := by
  rw [eq_dirac_iff_ae_eq, youngPairing_apply,
    integral_eq_zero_iff_of_nonneg (fun z ↦ norm_nonneg (z - y)) hint]
  exact ⟨fun h ↦ by filter_upwards [h] with z hz; simp [hz],
    fun h ↦ by filter_upwards [h] with z hz; exact sub_eq_zero.mp (norm_eq_zero.mp hz)⟩

end DiracCharacterization

section JensenAndRelaxation

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E]

/-- If `s ⊆ E` is closed and convex and `z ∈ s` `μ`-almost everywhere under a probability measure
`μ` on a real Banach space `E` with integrable identity map, then `measureBarycenter μ ∈ s`. -/
theorem _root_.Convex.measureBarycenter_mem {μ : Measure E} [IsProbabilityMeasure μ] {s : Set E}
    (hs : Convex ℝ s) (hsc : IsClosed s) (hmem : ∀ᵐ z ∂μ, z ∈ s)
    (hid : Integrable (id : E → E) μ) : measureBarycenter μ ∈ s :=
  hs.integral_mem hsc hmem hid

/-- **Jensen's inequality for Young measure barycenters on closed convex sets**: if `μ` is a
probability measure on a real Banach space `E` with integrable identity map, `s ⊆ E` is closed and
convex with `z ∈ s` `μ`-almost everywhere, and `W : E → ℝ` is convex and continuous on `s` and
`μ`-integrable, then `W (measureBarycenter μ) ≤ youngPairing μ W`. -/
theorem _root_.ConvexOn.apply_measureBarycenter_le_youngPairing {μ : Measure E}
    [IsProbabilityMeasure μ] {s : Set E} {W : E → ℝ} (hW : ConvexOn ℝ s W)
    (hWc : ContinuousOn W s) (hs : IsClosed s) (hmem : ∀ᵐ z ∂μ, z ∈ s)
    (hid : Integrable (id : E → E) μ) (hWi : Integrable W μ) :
    W (measureBarycenter μ) ≤ youngPairing μ W := by
  simpa only [measureBarycenter_def, youngPairing_apply, Function.comp_id] using
    hW.map_integral_le hWc hs hmem hid hWi

/-- **Global Jensen's inequality for Young measure barycenters**: if `μ` is a probability measure on
a real Banach space `E` with integrable identity map and `W : E → ℝ` is convex on `Set.univ`,
continuous, and `μ`-integrable, then `W (measureBarycenter μ) ≤ youngPairing μ W`. -/
theorem _root_.ConvexOn.apply_measureBarycenter_le_youngPairing_univ {μ : Measure E}
    [IsProbabilityMeasure μ] {W : E → ℝ} (hW : ConvexOn ℝ Set.univ W) (hWc : Continuous W)
    (hid : Integrable (id : E → E) μ) (hWi : Integrable W μ) :
    W (measureBarycenter μ) ≤ youngPairing μ W :=
  hW.apply_measureBarycenter_le_youngPairing hWc.continuousOn isClosed_univ
    (.of_forall fun _ ↦ Set.mem_univ _) hid hWi

/-- **Integral variational relaxation lower bound**: if `ν : α → Measure E` is `μ`-almost everywhere
a probability measure on a real Banach space `E` with `μ`-almost everywhere integrable identity and
energy `W`, where `W : E → ℝ` is convex on `Set.univ` and continuous, and both
`x ↦ W (measureBarycenter (ν x))` and `x ↦ youngPairing (ν x) W` are `μ`-integrable, then
`∫ x, W (measureBarycenter (ν x)) ∂μ ≤ ∫ x, youngPairing (ν x) W ∂μ`. -/
theorem integral_apply_measureBarycenter_le_integral_youngPairing {μ : Measure α}
    {ν : α → Measure E} {W : E → ℝ} (hprob : ∀ᵐ x ∂μ, IsProbabilityMeasure (ν x))
    (hid : ∀ᵐ x ∂μ, Integrable (id : E → E) (ν x)) (hWν : ∀ᵐ x ∂μ, Integrable W (ν x))
    (hWconv : ConvexOn ℝ Set.univ W) (hWcont : Continuous W)
    (hWbar : Integrable (fun x ↦ W (measureBarycenter (ν x))) μ)
    (hWpair : Integrable (fun x ↦ youngPairing (ν x) W) μ) :
    ∫ x, W (measureBarycenter (ν x)) ∂μ ≤ ∫ x, youngPairing (ν x) W ∂μ := by
  refine integral_mono_ae hWbar hWpair ?_
  filter_upwards [hprob, hid, hWν] with x hxprob hxid hxW
  exact @ConvexOn.apply_measureBarycenter_le_youngPairing_univ E _ _ _ _ (ν x) hxprob W
    hWconv hWcont hxid hxW

/-- Specialization of the integral variational relaxation lower bound to `hν : IsYoungMeasure ν`. -/
theorem IsYoungMeasure.integral_apply_measureBarycenter_le_integral_youngPairing {μ : Measure α}
    {ν : α → Measure E} (hν : IsYoungMeasure ν) {W : E → ℝ}
    (hid : ∀ᵐ x ∂μ, Integrable (id : E → E) (ν x)) (hWν : ∀ᵐ x ∂μ, Integrable W (ν x))
    (hWconv : ConvexOn ℝ Set.univ W) (hWcont : Continuous W)
    (hWbar : Integrable (fun x ↦ W (measureBarycenter (ν x))) μ)
    (hWpair : Integrable (fun x ↦ youngPairing (ν x) W) μ) :
    ∫ x, W (measureBarycenter (ν x)) ∂μ ≤ ∫ x, youngPairing (ν x) W ∂μ :=
  MeasureTheory.integral_apply_measureBarycenter_le_integral_youngPairing
    (.of_forall hν.isProbabilityMeasure) hid hWν hWconv hWcont hWbar hWpair

end JensenAndRelaxation

/-! ### 4. Rademacher Square Waves, Riemann–Lebesgue Lemma, and Two-Point Young Measure -/

section RademacherYoungMeasure

/-- The **symmetric two-point probability measure** `(1 / 2) • δ_{-1} + (1 / 2) • δ_1` on `ℝ`. -/
@[expose] noncomputable def symTwoPointMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)

/-- Definitional formula for `symTwoPointMeasure`. -/
theorem symTwoPointMeasure_def :
    symTwoPointMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) := rfl

/-- `symTwoPointMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_symTwoPointMeasure : IsProbabilityMeasure symTwoPointMeasure :=
  TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul (ENNReal.add_halves 1)
    (Measure.dirac (-1 : ℝ)) (Measure.dirac (1 : ℝ))

/-- Typeclass instance registering `IsProbabilityMeasure symTwoPointMeasure`. -/
instance instIsProbabilityMeasureSymTwoPointMeasure : IsProbabilityMeasure symTwoPointMeasure :=
  isProbabilityMeasure_symTwoPointMeasure

/-- Every normed-group-valued function on `ℝ` is integrable against `symTwoPointMeasure`. -/
theorem integrable_symTwoPointMeasure {F : Type*} [NormedAddCommGroup F] (f : ℝ → F) :
    Integrable f symTwoPointMeasure := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [symTwoPointMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure hhalf).add_measure
    ((integrable_dirac (by simp)).smul_measure hhalf)

/-- Pairing `symTwoPointMeasure` against any function `φ : ℝ → ℝ` averages `φ (-1)` and `φ 1`. -/
@[simp, grind =] theorem youngPairing_symTwoPointMeasure (φ : ℝ → ℝ) :
    youngPairing symTwoPointMeasure φ = (φ (-1) + φ 1) / 2 := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have htoReal : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [symTwoPointMeasure_def, youngPairing_smul_add_smul hhalf hhalf
    (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    youngPairing_dirac, youngPairing_dirac, htoReal]
  ring

/-- The barycenter of `symTwoPointMeasure` is `0`. -/
@[simp, grind =] theorem measureBarycenter_symTwoPointMeasure :
    measureBarycenter symTwoPointMeasure = 0 := by
  simp [measureBarycenter_real_eq_youngPairing]

/-- The second moment `⟨symTwoPointMeasure, z ↦ z ^ 2⟩` equals `1`. -/
@[grind =] theorem youngPairing_symTwoPointMeasure_sq :
    youngPairing symTwoPointMeasure (fun z : ℝ ↦ z ^ 2) = 1 := by
  simp [youngPairing_symTwoPointMeasure]

/-- Strict positivity `0 < ⟨symTwoPointMeasure, z ↦ z ^ 2⟩` (strict Jensen relaxation gap). -/
theorem youngPairing_symTwoPointMeasure_sq_pos :
    0 < youngPairing symTwoPointMeasure (fun z : ℝ ↦ z ^ 2) :=
  youngPairing_symTwoPointMeasure_sq.symm ▸ zero_lt_one

/-- Explicit strict Jensen gap for the strictly convex quadratic energy `z ↦ z ^ 2`. -/
theorem measureBarycenter_symTwoPointMeasure_sq_lt_youngPairing_sq :
    measureBarycenter symTwoPointMeasure ^ 2 <
      youngPairing symTwoPointMeasure (fun z : ℝ ↦ z ^ 2) := by
  simp

/-- `symTwoPointMeasure` is distinct from every Dirac measure `Measure.dirac y` on `ℝ`. -/
theorem symTwoPointMeasure_ne_dirac (y : ℝ) : symTwoPointMeasure ≠ Measure.dirac y := by
  intro h
  have hy : (0 : ℝ) = y := by
    have hb := congrArg measureBarycenter h
    rwa [measureBarycenter_symTwoPointMeasure, measureBarycenter_dirac] at hb
  have hsq := congrArg (fun μ ↦ youngPairing μ (fun z : ℝ ↦ z ^ 2)) h
  rw [youngPairing_symTwoPointMeasure_sq, youngPairing_dirac, ← hy] at hsq
  norm_num at hsq

/-- For any measurable domain `α`, `x ↦ symTwoPointMeasure` is a Young measure. -/
theorem isYoungMeasure_const_symTwoPointMeasure (α : Type*) [MeasurableSpace α] :
    IsYoungMeasure (fun _ : α ↦ symTwoPointMeasure) := isYoungMeasure_const symTwoPointMeasure

/-- The oscillating **Rademacher square-wave sequence** of frequency `n + 1` on `ℝ`, equal to `-1`
when `Int.fract (((n : ℝ) + 1) * x) < 1 / 2` and `1` otherwise. -/
@[expose] noncomputable def rademacherWave (n : ℕ) (x : ℝ) : ℝ :=
  if Int.fract (((n : ℝ) + 1) * x) < 1 / 2 then -1 else 1

/-- Pointwise evaluation formula for `rademacherWave`. -/
@[grind =] theorem rademacherWave_apply (n : ℕ) (x : ℝ) :
    rademacherWave n x = if Int.fract (((n : ℝ) + 1) * x) < 1 / 2 then -1 else 1 := rfl

/-- Each Rademacher square wave `rademacherWave n` is Borel measurable on `ℝ`. -/
theorem measurable_rademacherWave (n : ℕ) : Measurable (rademacherWave n) :=
  Measurable.ite ((measurable_const.mul measurable_id).fract measurableSet_Iio)
    measurable_const measurable_const

/-- Each Rademacher square wave `rademacherWave n` is strongly measurable on `ℝ`. -/
theorem stronglyMeasurable_rademacherWave (n : ℕ) : StronglyMeasurable (rademacherWave n) :=
  (measurable_rademacherWave n).stronglyMeasurable

/-- At every point, `rademacherWave n x` takes one of the two values `-1` or `1`. -/
theorem rademacherWave_eq_neg_one_or_one (n : ℕ) (x : ℝ) :
    rademacherWave n x = -1 ∨ rademacherWave n x = 1 := by
  rw [rademacherWave_apply]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Every Rademacher square wave has constant pointwise absolute value `1`. -/
@[simp, grind =] theorem abs_rademacherWave (n : ℕ) (x : ℝ) : |rademacherWave n x| = 1 := by
  rcases rademacherWave_eq_neg_one_or_one n x with h | h <;> simp [h]

/-- Every Rademacher square wave has constant pointwise norm `1`. -/
@[grind =] theorem norm_rademacherWave (n : ℕ) (x : ℝ) : ‖rademacherWave n x‖ = 1 := by
  rw [Real.norm_eq_abs, abs_rademacherWave]

/-- Every Rademacher square wave satisfies `(rademacherWave n x) ^ 2 = 1` pointwise. -/
@[simp, grind =] theorem rademacherWave_sq (n : ℕ) (x : ℝ) : rademacherWave n x ^ 2 = 1 := by
  rcases rademacherWave_eq_neg_one_or_one n x with h | h <;> simp [h]

private lemma fract_add_one_half_lt_iff (t : ℝ) :
    Int.fract (t + 1 / 2) < 1 / 2 ↔ ¬ Int.fract t < 1 / 2 := by
  have hhalf : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  grind [Int.fract_add_eq_add_iff, Int.fract_add_eq_add_sub_one_iff]

/-- **Half-period anti-periodicity**: shifting `x` by `1 / (2 * (n + 1))` negates
`rademacherWave n x`. -/
theorem rademacherWave_add_half_period (n : ℕ) (x : ℝ) :
    rademacherWave n (x + 1 / (2 * ((n : ℝ) + 1))) = -rademacherWave n x := by
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hmul : ((n : ℝ) + 1) * (x + 1 / (2 * ((n : ℝ) + 1))) = ((n : ℝ) + 1) * x + 1 / 2 := by
    field_simp
  rw [rademacherWave_apply, rademacherWave_apply, hmul]
  simp only [fract_add_one_half_lt_iff]
  split_ifs <;> norm_num

/-- Periodicity of `rademacherWave n` under a full spatial period `1 / (n + 1)`. -/
theorem rademacherWave_add_period (n : ℕ) (x : ℝ) :
    rademacherWave n (x + 1 / ((n : ℝ) + 1)) = rademacherWave n x := by
  have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hsplit : x + 1 / ((n : ℝ) + 1) =
      (x + 1 / (2 * ((n : ℝ) + 1))) + 1 / (2 * ((n : ℝ) + 1)) := by field_simp; ring
  rw [hsplit, rademacherWave_add_half_period, rademacherWave_add_half_period, neg_neg]

/-- Exact affine two-point decomposition of `φ (rademacherWave n x)` for any `φ : ℝ → ℝ`. -/
theorem apply_rademacherWave_eq (φ : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    φ (rademacherWave n x) =
      youngPairing symTwoPointMeasure φ + ((φ 1 - φ (-1)) / 2) * rademacherWave n x := by
  rw [youngPairing_symTwoPointMeasure]
  rcases rademacherWave_eq_neg_one_or_one n x with h | h <;> rw [h] <;> ring

/-- Multiplying `ψ ∈ L¹(ℝ)` by `rademacherWave n` preserves Lebesgue integrability. -/
theorem Integrable.mul_rademacherWave {ψ : ℝ → ℝ} (hψ : Integrable ψ volume) (n : ℕ) :
    Integrable (fun x ↦ ψ x * rademacherWave n x) volume :=
  hψ.norm.mono'
    (hψ.aestronglyMeasurable.mul (stronglyMeasurable_rademacherWave n).aestronglyMeasurable)
    (.of_forall fun x ↦ by simp [norm_mul])

/-- **Riemann–Lebesgue cancellation for Rademacher square waves**: for every Lebesgue-integrable
test function `ψ : ℝ → ℝ`, `∫ x, ψ x * rademacherWave n x → 0` as `n → ∞`. -/
theorem tendsto_integral_mul_rademacherWave_zero {ψ : ℝ → ℝ} (hψ : Integrable ψ volume) :
    Tendsto (fun n ↦ ∫ x, ψ x * rademacherWave n x) atTop (𝓝 0) := by
  let h : ℕ → ℝ := fun n ↦ 1 / (2 * ((n : ℝ) + 1))
  have hh_zero : Tendsto (fun n ↦ -h n) atTop (𝓝 0) := by
    have hhalf : (fun n : ℕ ↦ -h n) = fun n : ℕ ↦ -(1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) := by
      ext n
      have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
      dsimp only [h]; field_simp
    rw [hhalf]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-(1 / 2 : ℝ))
  have htrans : Tendsto (fun n ↦ ∫ x, ‖ψ (x + h n) - ψ x‖) atTop (𝓝 0) := by
    simpa only [sub_neg_eq_add, sub_zero] using hψ.tendsto_integral_norm_translate_sub hh_zero
  refine squeeze_zero_norm (fun n ↦ ?_) (by simpa only [mul_zero] using htrans.const_mul (1 / 2))
  have hshift_eq : ∫ x, ψ x * rademacherWave n x = -∫ x, ψ (x + h n) * rademacherWave n x := by
    calc ∫ x, ψ x * rademacherWave n x
        = ∫ x, ψ (x + h n) * rademacherWave n (x + h n) :=
          (integral_add_right_eq_self (fun x ↦ ψ x * rademacherWave n x) (h n)).symm
      _ = ∫ x, -(ψ (x + h n) * rademacherWave n x) := integral_congr_ae (.of_forall fun x ↦ by
          dsimp only [h]; rw [rademacherWave_add_half_period, mul_neg])
      _ = -∫ x, ψ (x + h n) * rademacherWave n x := integral_neg _
  have htwo : 2 * ∫ x, ψ x * rademacherWave n x =
      ∫ x, (ψ x - ψ (x + h n)) * rademacherWave n x := by
    calc 2 * ∫ x, ψ x * rademacherWave n x
        = (∫ x, ψ x * rademacherWave n x) - ∫ x, ψ (x + h n) * rademacherWave n x := by
          linarith [hshift_eq]
      _ = ∫ x, (ψ x * rademacherWave n x - ψ (x + h n) * rademacherWave n x) :=
          (integral_sub (hψ.mul_rademacherWave n)
            ((hψ.comp_add_right (h n)).mul_rademacherWave n)).symm
      _ = ∫ x, (ψ x - ψ (x + h n)) * rademacherWave n x :=
          integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
  have hnorm_two : 2 * ‖∫ x, ψ x * rademacherWave n x‖ ≤ ∫ x, ‖ψ (x + h n) - ψ x‖ := by
    calc 2 * ‖∫ x, ψ x * rademacherWave n x‖
        = ‖2 * ∫ x, ψ x * rademacherWave n x‖ := by rw [norm_mul, Real.norm_ofNat]
      _ = ‖∫ x, (ψ x - ψ (x + h n)) * rademacherWave n x‖ := by rw [htwo]
      _ ≤ ∫ x, ‖(ψ x - ψ (x + h n)) * rademacherWave n x‖ := norm_integral_le_integral_norm _
      _ = ∫ x, ‖ψ (x + h n) - ψ x‖ := integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [norm_mul, norm_rademacherWave, mul_one, norm_sub_rev])
  linarith

/-- Set-integral Riemann–Lebesgue cancellation over any measurable subset `s ⊆ ℝ` for `ψ`
Lebesgue-integrable on `s`. -/
theorem tendsto_setIntegral_mul_rademacherWave_zero {ψ : ℝ → ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hψ : IntegrableOn ψ s volume) :
    Tendsto (fun n ↦ ∫ x in s, ψ x * rademacherWave n x) atTop (𝓝 0) := by
  refine (tendsto_integral_mul_rademacherWave_zero (hψ.integrable_indicator hs)).congr fun n ↦ ?_
  rw [← integral_indicator hs]
  exact integral_congr_ae (.of_forall fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])

/-- **Narrow Young-measure generation by Rademacher square waves**: for every Lebesgue-integrable
test function `ψ : ℝ → ℝ` and every function `φ : ℝ → ℝ`,
`∫ x, ψ x * φ (rademacherWave n x) → ∫ x, ψ x * youngPairing symTwoPointMeasure φ` as `n → ∞`. -/
theorem tendsto_integral_mul_comp_rademacherWave {ψ : ℝ → ℝ} (hψ : Integrable ψ volume)
    (φ : ℝ → ℝ) :
    Tendsto (fun n ↦ ∫ x, ψ x * φ (rademacherWave n x)) atTop
      (𝓝 (∫ x, ψ x * youngPairing symTwoPointMeasure φ)) := by
  have hrl := (tendsto_integral_mul_rademacherWave_zero hψ).const_mul ((φ 1 - φ (-1)) / 2)
  have hlim : Tendsto (fun n ↦ (∫ x, ψ x * youngPairing symTwoPointMeasure φ) +
      ((φ 1 - φ (-1)) / 2) * ∫ x, ψ x * rademacherWave n x) atTop
      (𝓝 ((∫ x, ψ x * youngPairing symTwoPointMeasure φ) + ((φ 1 - φ (-1)) / 2) * 0)) :=
    tendsto_const_nhds.add hrl
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [← integral_const_mul,
    ← integral_add (hψ.mul_const _) ((hψ.mul_rademacherWave n).const_mul _)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [apply_rademacherWave_eq φ n x]; ring

end RademacherYoungMeasure

end MeasureTheory
