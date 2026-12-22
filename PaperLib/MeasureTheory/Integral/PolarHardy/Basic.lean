module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.MeasureTheory.Integral.TwoWeightHardy.Bradley

/-!
# Radial Polar Decompositions, Slice Reductions, and Radial Hardy Operators

Core definitions and foundational properties for radial polar decompositions `(X, μ, ρ)` and
metric polar decompositions `(X, μ, dist · a)`:

- `IsRadialPolarDecomposition`, `RadialPolarDecomposition` (`Subtype` over
  `(ℝ → Measure X) × (ℝ → X → ℝ≥0∞)`), `mk`, `sphereMeasure`, `jacobian`, `ofParam`, `radialWeight`,
  `HasRadialPolarDecomposition`, `PolarDecomposition`, `HasPolarDecomposition`.
- Null-sphere and ball finiteness properties (`measure_radius_eq`, `ae_radius_pos`, `ae_radius_ne`,
  `measure_radius_le_eq_measure_radius_lt`, `setLIntegral_radius_le_eq_lt`,
  `measure_radius_le_lt_top`, `sigmaFinite`) and radial slice / `essSup` reductions.
- Minimal polar core `PolarCore` (`IsPolarCore`) and reciprocal-radius involution `invRadius` /
  `invPolarCore`, plus radial Hardy / Bochner operators and endpoint / Bradley constants.

## Main declarations

- `MeasureTheory.IsRadialPolarDecomposition`, `MeasureTheory.RadialPolarDecomposition`,
  `MeasureTheory.HasRadialPolarDecomposition`, `MeasureTheory.PolarDecomposition`,
  `MeasureTheory.HasPolarDecomposition`, `MeasureTheory.RadialPolarDecomposition.ofParam`,
  `MeasureTheory.RadialPolarDecomposition.radialWeight`,
  `MeasureTheory.RadialPolarDecomposition.measure_radius_eq`,
  `MeasureTheory.RadialPolarDecomposition.ae_radius_pos`,
  `MeasureTheory.RadialPolarDecomposition.measure_radius_le_eq_measure_radius_lt`,
  `MeasureTheory.RadialPolarDecomposition.setLIntegral_radius_le_eq_lt`,
  `MeasureTheory.RadialPolarDecomposition.measure_radius_le_lt_top`,
  `MeasureTheory.RadialPolarDecomposition.sigmaFinite`,
  `MeasureTheory.RadialPolarDecomposition.lintegral_radial_mul_eq`,
  `MeasureTheory.RadialPolarDecomposition.lintegral_radial_eq`,
  `MeasureTheory.RadialPolarDecomposition.lintegral_radial_le_eq`,
  `MeasureTheory.RadialPolarDecomposition.lintegral_radial_gt_eq`,
  `MeasureTheory.RadialPolarDecomposition.lintegral_radial_rpow_eq`,
  `MeasureTheory.RadialPolarDecomposition.ae_radius_eq_zero_of_ae`,
  `MeasureTheory.RadialPolarDecomposition.essSup_radial_eq_ball`,
  `MeasureTheory.RadialPolarDecomposition.essSup_radial_eq_exterior`,
  `MeasureTheory.RadialPolarDecomposition.essSup_radial_eq`, `MeasureTheory.IsPolarCore`,
  `MeasureTheory.PolarCore`, `MeasureTheory.RadialPolarDecomposition.toPolarCore`,
  `MeasureTheory.invRadius`, `MeasureTheory.RadialPolarDecomposition.invPolarCore`,
  `MeasureTheory.radialHardyOp`, `MeasureTheory.radialConjHardyOp`,
  `MeasureTheory.radialBochnerHardyOp`, `MeasureTheory.radialBochnerConjHardyOp`,
  `MeasureTheory.radialHardyEndpointConst`, `MeasureTheory.radialConjHardyEndpointConst`,
  `MeasureTheory.radialHardyBradleyConst`, `MeasureTheory.radialConjHardyBradleyConst`.

## References

* Michael Ruzhansky, Anjali Shriwastawa, Bankteshwar Tiwari, *Hardy inequalities on metric
  measure spaces, IV: The case $p=1$*, arXiv:2212.07236 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section
namespace MeasureTheory
open Filter Metric Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Radial Polar Decompositions -/

/-- Predicate asserting that `(sphereMeasure, jacobian)` is a radial polar decomposition of
`(X, μ)` with respect to the nonnegative measurable radius `ρ : X → ℝ`. -/
def IsRadialPolarDecomposition {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ρ : X → ℝ) (sphereMeasure : ℝ → Measure X) (jacobian : ℝ → X → ℝ≥0∞) :
    Prop :=
  Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
  (∀ {r : ℝ}, 0 < r → sphereMeasure r {x : X | ρ x ≠ r} = 0) ∧
  (∀ {r : ℝ}, 0 < r → AEMeasurable (jacobian r) (sphereMeasure r)) ∧
  μ {x : X | ρ x = 0} = 0 ∧
  (∀ {φ : X → ℝ≥0∞}, Measurable φ →
    AEMeasurable (fun r ↦ ∫⁻ x, φ x * jacobian r x ∂sphereMeasure r) (volume.restrict (Ioi 0))) ∧
  (∀ {φ : X → ℝ≥0∞}, Measurable φ →
    ∫⁻ x, φ x ∂μ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x, φ x * jacobian r x ∂sphereMeasure r) ∧
  (∀ {R : ℝ}, 0 < R → (∫⁻ r in Ioo 0 R, ∫⁻ x, jacobian r x ∂sphereMeasure r) < ⊤)

/-- Unfolding equivalence for `IsRadialPolarDecomposition`. -/
theorem isRadialPolarDecomposition_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}
    {sphereMeasure : ℝ → Measure X} {jacobian : ℝ → X → ℝ≥0∞} :
    IsRadialPolarDecomposition μ ρ sphereMeasure jacobian ↔
      Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      (∀ {r : ℝ}, 0 < r → sphereMeasure r {x : X | ρ x ≠ r} = 0) ∧
      (∀ {r : ℝ}, 0 < r → AEMeasurable (jacobian r) (sphereMeasure r)) ∧
      μ {x : X | ρ x = 0} = 0 ∧ (∀ {φ : X → ℝ≥0∞}, Measurable φ →
        AEMeasurable (fun r ↦ ∫⁻ x, φ x * jacobian r x ∂sphereMeasure r)
          (volume.restrict (Ioi 0))) ∧ (∀ {φ : X → ℝ≥0∞}, Measurable φ →
        ∫⁻ x, φ x ∂μ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x, φ x * jacobian r x ∂sphereMeasure r) ∧
      (∀ {R : ℝ}, 0 < R → (∫⁻ r in Ioo 0 R, ∫⁻ x, jacobian r x ∂sphereMeasure r) < ⊤) := Iff.rfl

/-- A radial polar decomposition of `(X, μ)` with respect to a measurable nonnegative radius `ρ`. -/
def RadialPolarDecomposition {X : Type*} [MeasurableSpace X] (μ : Measure X) (ρ : X → ℝ) : Type _ :=
  { p : (ℝ → Measure X) × (ℝ → X → ℝ≥0∞) // IsRadialPolarDecomposition μ ρ p.1 p.2 }

namespace RadialPolarDecomposition
section API
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}

/-- Family of spherical measures `(ν_r)_{r > 0}` in a radial polar decomposition. -/
def sphereMeasure (P : RadialPolarDecomposition μ ρ) (r : ℝ) : Measure X := P.val.1 r

/-- Radial Jacobian density `λ(r, x)` in a radial polar decomposition. -/
def jacobian (P : RadialPolarDecomposition μ ρ) (r : ℝ) (x : X) : ℝ≥0∞ := P.val.2 r x

@[ext] theorem ext {P Q : RadialPolarDecomposition μ ρ}
    (hs : ∀ r, P.sphereMeasure r = Q.sphereMeasure r)
    (hj : ∀ r x, P.jacobian r x = Q.jacobian r x) : P = Q :=
  Subtype.ext (Prod.ext (funext hs) (funext fun r ↦ funext (hj r)))

/-- The radius function `ρ` is measurable. -/
theorem measurable_radius (P : RadialPolarDecomposition μ ρ) : Measurable ρ := P.property.1

/-- The radius function `ρ` is everywhere nonnegative. -/
theorem radius_nonneg (P : RadialPolarDecomposition μ ρ) (x : X) : 0 ≤ ρ x := P.property.2.1 x

/-- For `r > 0`, `P.sphereMeasure r` is concentrated on `{x | ρ x = r}`. -/
theorem sphereMeasure_compl_eq_zero (P : RadialPolarDecomposition μ ρ) {r : ℝ} (hr : 0 < r) :
    P.sphereMeasure r {x : X | ρ x ≠ r} = 0 := P.property.2.2.1 hr

/-- For `r > 0`, `P.jacobian r` is a.e. measurable with respect to `P.sphereMeasure r`. -/
theorem aemeasurable_jacobian (P : RadialPolarDecomposition μ ρ) {r : ℝ} (hr : 0 < r) :
    AEMeasurable (P.jacobian r) (P.sphereMeasure r) := P.property.2.2.2.1 hr

/-- The zero-radius locus `{x | ρ x = 0}` has `μ`-measure zero. -/
theorem measure_radius_eq_zero (P : RadialPolarDecomposition μ ρ) : μ {x : X | ρ x = 0} = 0 :=
  P.property.2.2.2.2.1

/-- For measurable `φ : X → ℝ≥0∞`, the spherical slice integral is a.e. measurable on `(0, ∞)`. -/
theorem aemeasurable_slice (P : RadialPolarDecomposition μ ρ) {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    AEMeasurable (fun r ↦ ∫⁻ x, φ x * P.jacobian r x ∂P.sphereMeasure r)
      (volume.restrict (Ioi 0)) := P.property.2.2.2.2.2.1 hφ

/-- Polar disintegration identity for measurable `φ : X → ℝ≥0∞`. -/
theorem lintegral_eq_polar (P : RadialPolarDecomposition μ ρ) {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂μ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x, φ x * P.jacobian r x ∂P.sphereMeasure r :=
  P.property.2.2.2.2.2.2.1 hφ

/-- The spherical Jacobian integral is locally integrable on `(0, R)` for every `R > 0`. -/
theorem lintegral_jacobian_lt_top (P : RadialPolarDecomposition μ ρ) {R : ℝ} (hR : 0 < R) :
    (∫⁻ r in Ioo 0 R, ∫⁻ x, P.jacobian r x ∂P.sphereMeasure r) < ⊤ := P.property.2.2.2.2.2.2.2 hR

/-- Radial Jacobian weight `W(r) = ∫⁻ x, P.jacobian r x ∂P.sphereMeasure r`. -/
noncomputable def radialWeight (P : RadialPolarDecomposition μ ρ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, P.jacobian r x ∂P.sphereMeasure r

/-- Unfolding lemma for `RadialPolarDecomposition.radialWeight`. -/
theorem radialWeight_def (P : RadialPolarDecomposition μ ρ) (r : ℝ) :
    P.radialWeight r = ∫⁻ x, P.jacobian r x ∂P.sphereMeasure r := rfl
end API
section Mk
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}
  (measurable_radius : Measurable ρ) (radius_nonneg : ∀ x, 0 ≤ ρ x)
  (sphereMeasure : ℝ → Measure X)
  (sphereMeasure_compl_eq_zero : ∀ {r : ℝ}, 0 < r → sphereMeasure r {x : X | ρ x ≠ r} = 0)
  (jacobian : ℝ → X → ℝ≥0∞)
  (aemeasurable_jacobian : ∀ {r : ℝ}, 0 < r → AEMeasurable (jacobian r) (sphereMeasure r))
  (measure_radius_eq_zero : μ {x : X | ρ x = 0} = 0)
  (aemeasurable_slice : ∀ {φ : X → ℝ≥0∞}, Measurable φ →
    AEMeasurable (fun r ↦ ∫⁻ x, φ x * jacobian r x ∂sphereMeasure r) (volume.restrict (Ioi 0)))
  (lintegral_eq_polar : ∀ {φ : X → ℝ≥0∞}, Measurable φ →
    ∫⁻ x, φ x ∂μ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x, φ x * jacobian r x ∂sphereMeasure r)
  (lintegral_jacobian_lt_top : ∀ {R : ℝ}, 0 < R →
    (∫⁻ r in Ioo 0 R, ∫⁻ x, jacobian r x ∂sphereMeasure r) < ⊤)
/-- Construct a `RadialPolarDecomposition` from spherical measures, radial Jacobian, and
verification of the polar decomposition axioms. -/
def mk : RadialPolarDecomposition μ ρ :=
  ⟨(sphereMeasure, jacobian), measurable_radius, radius_nonneg, sphereMeasure_compl_eq_zero,
    aemeasurable_jacobian, measure_radius_eq_zero, aemeasurable_slice, lintegral_eq_polar,
    lintegral_jacobian_lt_top⟩

@[simp] theorem sphereMeasure_mk (r : ℝ) :
    (mk measurable_radius radius_nonneg sphereMeasure sphereMeasure_compl_eq_zero jacobian
      aemeasurable_jacobian measure_radius_eq_zero aemeasurable_slice lintegral_eq_polar
      lintegral_jacobian_lt_top).sphereMeasure r = sphereMeasure r := rfl

@[simp] theorem jacobian_mk (r : ℝ) (x : X) :
    (mk measurable_radius radius_nonneg sphereMeasure sphereMeasure_compl_eq_zero jacobian
      aemeasurable_jacobian measure_radius_eq_zero aemeasurable_slice lintegral_eq_polar
      lintegral_jacobian_lt_top).jacobian r x = jacobian r x := rfl
end Mk
end RadialPolarDecomposition

/-- Existence predicate for a radial polar decomposition of `(X, μ, ρ)`. -/
def HasRadialPolarDecomposition {X : Type*} [MeasurableSpace X] (μ : Measure X) (ρ : X → ℝ) :
    Prop := Nonempty (RadialPolarDecomposition μ ρ)

/-- Unfolding lemma for `HasRadialPolarDecomposition`. -/
theorem hasRadialPolarDecomposition_def {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ρ : X → ℝ) :
    HasRadialPolarDecomposition μ ρ ↔ Nonempty (RadialPolarDecomposition μ ρ) := Iff.rfl

@[simp, grind =] theorem hasRadialPolarDecomposition_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ρ : X → ℝ) :
    HasRadialPolarDecomposition μ ρ ↔ Nonempty (RadialPolarDecomposition μ ρ) := Iff.rfl

/-- Polar decomposition of `(X, μ)` centered at `a : X` (`x ↦ dist x a`). -/
abbrev PolarDecomposition {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) := RadialPolarDecomposition μ (fun x ↦ dist x a)

/-- Existence predicate for a polar decomposition of `(X, μ)` centered at `a : X`. -/
def HasPolarDecomposition {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) : Prop := Nonempty (PolarDecomposition μ a)

/-- Unfolding lemma for `HasPolarDecomposition`. -/
theorem hasPolarDecomposition_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (a : X) :
    HasPolarDecomposition μ a ↔ Nonempty (PolarDecomposition μ a) := Iff.rfl

@[simp, grind =] theorem hasPolarDecomposition_iff {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) (a : X) :
    HasPolarDecomposition μ a ↔ Nonempty (PolarDecomposition μ a) := Iff.rfl

section OfParam
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ρ : X → ℝ) (σ : Measure Y) (F : ℝ → Y → X) (jacobian : ℝ → X → ℝ≥0∞)
  (measurable_radius : Measurable ρ) (radius_nonneg : ∀ x, 0 ≤ ρ x)
  (measurable_F : ∀ {r : ℝ}, 0 < r → Measurable (F r))
  (radius_F : ∀ {r : ℝ}, 0 < r → ∀ y : Y, ρ (F r y) = r)
  (measurable_jacobian : ∀ {r : ℝ}, 0 < r → Measurable (jacobian r))
  (measure_radius_eq_zero : μ {x : X | ρ x = 0} = 0)
  (aemeasurable_slice : ∀ {φ : X → ℝ≥0∞}, Measurable φ →
    AEMeasurable (fun r ↦ ∫⁻ y, φ (F r y) * jacobian r (F r y) ∂σ) (volume.restrict (Ioi 0)))
  (lintegral_eq_polar : ∀ {φ : X → ℝ≥0∞}, Measurable φ →
    ∫⁻ x, φ x ∂μ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y, φ (F r y) * jacobian r (F r y) ∂σ)
  (lintegral_jacobian_lt_top : ∀ {R : ℝ}, 0 < R →
    (∫⁻ r in Ioo 0 R, ∫⁻ y, jacobian r (F r y) ∂σ) < ⊤)

/-- Construct a `RadialPolarDecomposition` from a parametric sphere map `F : ℝ → Y → X`. -/
noncomputable def RadialPolarDecomposition.ofParam : RadialPolarDecomposition μ ρ :=
  RadialPolarDecomposition.mk measurable_radius radius_nonneg (fun r ↦ σ.map (F r))
    (fun {r} hr ↦ by
      have hm : MeasurableSet {x : X | ρ x ≠ r} :=
        (measurable_radius (measurableSet_singleton r)).compl
      rw [Measure.map_apply (measurable_F hr) hm,
        show F r ⁻¹' {x : X | ρ x ≠ r} = ∅ by ext y; simp [radius_F hr y], measure_empty])
    jacobian (fun hr ↦ (measurable_jacobian hr).aemeasurable) measure_radius_eq_zero
    (fun hφ ↦ (aemeasurable_slice hφ).congr <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact (lintegral_map (hφ.mul (measurable_jacobian hr)) (measurable_F hr)).symm)
    (fun hφ ↦ (lintegral_eq_polar hφ).trans <|
      setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦
        (lintegral_map (hφ.mul (measurable_jacobian hr)) (measurable_F hr)).symm)
    (fun {R} hR ↦
      (setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦
        lintegral_map (measurable_jacobian hr.1) (measurable_F hr.1)).symm ▸
        lintegral_jacobian_lt_top hR)

@[simp] theorem RadialPolarDecomposition.sphereMeasure_ofParam (r : ℝ) :
    (RadialPolarDecomposition.ofParam μ ρ σ F jacobian measurable_radius radius_nonneg
      measurable_F radius_F measurable_jacobian measure_radius_eq_zero aemeasurable_slice
      lintegral_eq_polar lintegral_jacobian_lt_top).sphereMeasure r = σ.map (F r) := rfl

@[simp] theorem RadialPolarDecomposition.jacobian_ofParam (r : ℝ) (x : X) :
    (RadialPolarDecomposition.ofParam μ ρ σ F jacobian measurable_radius radius_nonneg
      measurable_F radius_F measurable_jacobian measure_radius_eq_zero aemeasurable_slice
      lintegral_eq_polar lintegral_jacobian_lt_top).jacobian r x = jacobian r x := rfl

/-- Radial Jacobian weight of a parametric polar decomposition for `r > 0`. -/
theorem RadialPolarDecomposition.radialWeight_ofParam {r : ℝ} (hr : 0 < r) :
    (RadialPolarDecomposition.ofParam μ ρ σ F jacobian measurable_radius radius_nonneg
      measurable_F radius_F measurable_jacobian measure_radius_eq_zero aemeasurable_slice
      lintegral_eq_polar lintegral_jacobian_lt_top).radialWeight r =
      ∫⁻ y, jacobian r (F r y) ∂σ := by
  rw [radialWeight_def, sphereMeasure_ofParam]
  simpa only [jacobian_ofParam] using lintegral_map (measurable_jacobian hr) (measurable_F hr)
end OfParam

/-! ### Section 2: Null Spheres, Sigma-Finiteness, Polar Cores, and Radial Reduction -/

/-- Predicate asserting minimal radial polar disintegration data `(sphereMeasure, jacobian)` on a
`σ`-finite measure space `(X, μ)` with null level spheres. -/
def IsPolarCore {X : Type*} [MeasurableSpace X] (μ : Measure X) (ρ : X → ℝ)
    (sphereMeasure : ℝ → Measure X) (jacobian : ℝ → X → ℝ≥0∞) : Prop :=
  SigmaFinite μ ∧ Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ r : ℝ, μ {x : X | ρ x = r} = 0) ∧
  (∀ {r : ℝ}, 0 < r → sphereMeasure r {x : X | ρ x ≠ r} = 0) ∧
  (∀ {r : ℝ}, 0 < r → AEMeasurable (jacobian r) (sphereMeasure r)) ∧
  (∀ {φ : X → ℝ≥0∞}, Measurable φ →
    AEMeasurable (fun r ↦ ∫⁻ x, φ x * jacobian r x ∂sphereMeasure r) (volume.restrict (Ioi 0))) ∧
  (∀ {φ : X → ℝ≥0∞}, Measurable φ →
    ∫⁻ x, φ x ∂μ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x, φ x * jacobian r x ∂sphereMeasure r)

/-- Unfolding equivalence for `IsPolarCore`. -/
theorem isPolarCore_iff {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}
    {sphereMeasure : ℝ → Measure X} {jacobian : ℝ → X → ℝ≥0∞} :
    IsPolarCore μ ρ sphereMeasure jacobian ↔
      SigmaFinite μ ∧ Measurable ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ r : ℝ, μ {x : X | ρ x = r} = 0) ∧
      (∀ {r : ℝ}, 0 < r → sphereMeasure r {x : X | ρ x ≠ r} = 0) ∧
      (∀ {r : ℝ}, 0 < r → AEMeasurable (jacobian r) (sphereMeasure r)) ∧
      (∀ {φ : X → ℝ≥0∞}, Measurable φ →
        AEMeasurable (fun r ↦ ∫⁻ x, φ x * jacobian r x ∂sphereMeasure r)
          (volume.restrict (Ioi 0))) ∧
      (∀ {φ : X → ℝ≥0∞}, Measurable φ →
        ∫⁻ x, φ x ∂μ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x, φ x * jacobian r x ∂sphereMeasure r) :=
  Iff.rfl

/-- Minimal radial polar core data sufficient for radial reduction and Hardy inequalities,
including under the reciprocal radius involution `invRadius ρ`. -/
def PolarCore {X : Type*} [MeasurableSpace X] (μ : Measure X) (ρ : X → ℝ) : Type _ :=
  { p : (ℝ → Measure X) × (ℝ → X → ℝ≥0∞) // IsPolarCore μ ρ p.1 p.2 }

namespace PolarCore
section API
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}
/-- Family of spherical measures of a `PolarCore`. -/
def sphereMeasure (C : PolarCore μ ρ) (r : ℝ) : Measure X := C.val.1 r

/-- Radial Jacobian density of a `PolarCore`. -/
def jacobian (C : PolarCore μ ρ) (r : ℝ) (x : X) : ℝ≥0∞ := C.val.2 r x

@[ext] theorem ext {C D : PolarCore μ ρ}
    (hs : ∀ r, C.sphereMeasure r = D.sphereMeasure r)
    (hj : ∀ r x, C.jacobian r x = D.jacobian r x) : C = D :=
  Subtype.ext (Prod.ext (funext hs) (funext fun r ↦ funext (hj r)))

/-- The underlying measure `μ` is `σ`-finite. -/
theorem sigmaFinite (C : PolarCore μ ρ) : SigmaFinite μ := C.property.1

/-- The radius function `ρ` is measurable. -/
theorem measurable_radius (C : PolarCore μ ρ) : Measurable ρ := C.property.2.1

/-- The radius function `ρ` is everywhere nonnegative. -/
theorem radius_nonneg (C : PolarCore μ ρ) (x : X) : 0 ≤ ρ x := C.property.2.2.1 x

/-- Every level sphere `{x | ρ x = r}` has `μ`-measure zero. -/
theorem measure_radius_eq (C : PolarCore μ ρ) (r : ℝ) : μ {x : X | ρ x = r} = 0 :=
    C.property.2.2.2.1 r

/-- For `r > 0`, `C.sphereMeasure r` is concentrated on `{x | ρ x = r}`. -/
theorem sphereMeasure_compl_eq_zero (C : PolarCore μ ρ) {r : ℝ} (hr : 0 < r) :
    C.sphereMeasure r {x : X | ρ x ≠ r} = 0 := C.property.2.2.2.2.1 hr

/-- For `r > 0`, `C.jacobian r` is a.e. measurable with respect to `C.sphereMeasure r`. -/
theorem aemeasurable_jacobian (C : PolarCore μ ρ) {r : ℝ} (hr : 0 < r) :
    AEMeasurable (C.jacobian r) (C.sphereMeasure r) := C.property.2.2.2.2.2.1 hr

/-- For measurable `φ : X → ℝ≥0∞`, the spherical slice integral is a.e. measurable on `(0, ∞)`. -/
theorem aemeasurable_slice (C : PolarCore μ ρ) {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    AEMeasurable (fun r ↦ ∫⁻ x, φ x * C.jacobian r x ∂C.sphereMeasure r)
      (volume.restrict (Ioi 0)) := C.property.2.2.2.2.2.2.1 hφ

/-- Polar disintegration identity for measurable `φ : X → ℝ≥0∞`. -/
theorem lintegral_eq_polar (C : PolarCore μ ρ) {φ : X → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x, φ x ∂μ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x, φ x * C.jacobian r x ∂C.sphereMeasure r :=
  C.property.2.2.2.2.2.2.2 hφ
end API
section CoreMk
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}
  (sigmaFinite : SigmaFinite μ) (measurable_radius : Measurable ρ)
  (radius_nonneg : ∀ x, 0 ≤ ρ x) (measure_radius_eq : ∀ r : ℝ, μ {x : X | ρ x = r} = 0)
  (sphereMeasure : ℝ → Measure X)
  (sphereMeasure_compl_eq_zero : ∀ {r : ℝ}, 0 < r → sphereMeasure r {x : X | ρ x ≠ r} = 0)
  (jacobian : ℝ → X → ℝ≥0∞)
  (aemeasurable_jacobian : ∀ {r : ℝ}, 0 < r → AEMeasurable (jacobian r) (sphereMeasure r))
  (aemeasurable_slice : ∀ {φ : X → ℝ≥0∞}, Measurable φ →
    AEMeasurable (fun r ↦ ∫⁻ x, φ x * jacobian r x ∂sphereMeasure r) (volume.restrict (Ioi 0)))
  (lintegral_eq_polar : ∀ {φ : X → ℝ≥0∞}, Measurable φ →
    ∫⁻ x, φ x ∂μ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x, φ x * jacobian r x ∂sphereMeasure r)
/-- Construct a `PolarCore` from spherical measures, radial Jacobian, and core axioms. -/
def mk : PolarCore μ ρ :=
  ⟨(sphereMeasure, jacobian), sigmaFinite, measurable_radius, radius_nonneg,
    measure_radius_eq, sphereMeasure_compl_eq_zero, aemeasurable_jacobian,
    aemeasurable_slice, lintegral_eq_polar⟩

@[simp] theorem sphereMeasure_mk (r : ℝ) :
    (mk sigmaFinite measurable_radius radius_nonneg measure_radius_eq sphereMeasure
      sphereMeasure_compl_eq_zero jacobian aemeasurable_jacobian aemeasurable_slice
      lintegral_eq_polar).sphereMeasure r = sphereMeasure r := rfl

@[simp] theorem jacobian_mk (r : ℝ) (x : X) :
    (mk sigmaFinite measurable_radius radius_nonneg measure_radius_eq sphereMeasure
      sphereMeasure_compl_eq_zero jacobian aemeasurable_jacobian aemeasurable_slice
      lintegral_eq_polar).jacobian r x = jacobian r x := rfl
end CoreMk

section API
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}

/-- Almost every point with respect to `μ` has `0 < ρ x`. -/
theorem ae_radius_pos (C : PolarCore μ ρ) : ∀ᵐ x ∂μ, 0 < ρ x := ae_iff.mpr <|
  measure_mono_null (fun x hx ↦ le_antisymm (not_lt.mp hx) (C.radius_nonneg x))
    (C.measure_radius_eq 0)

/-- The closed ball `{x | ρ x ≤ r}` is measurable. -/
theorem measurableSet_radius_le (C : PolarCore μ ρ) (r : ℝ) : MeasurableSet {x : X | ρ x ≤ r} :=
  measurableSet_le C.measurable_radius measurable_const

/-- The open ball `{x | ρ x < r}` is measurable. -/
theorem measurableSet_radius_lt (C : PolarCore μ ρ) (r : ℝ) : MeasurableSet {x : X | ρ x < r} :=
  measurableSet_lt C.measurable_radius measurable_const

/-- The exterior region `{x | r < ρ x}` is measurable. -/
theorem measurableSet_radius_gt (C : PolarCore μ ρ) (r : ℝ) : MeasurableSet {x : X | r < ρ x} :=
  measurableSet_lt measurable_const C.measurable_radius

/-- Integrating any `f : X → ℝ≥0∞` over `{ρ ≤ r}` equals integrating over `{ρ < r}`. -/
theorem setLIntegral_radius_le_eq_lt (C : PolarCore μ ρ) (f : X → ℝ≥0∞) (r : ℝ) :
    ∫⁻ x in {x : X | ρ x ≤ r}, f x ∂μ = ∫⁻ x in {x : X | ρ x < r}, f x ∂μ := by
  refine setLIntegral_congr (ae_eq_set.mpr ⟨?_, ?_⟩)
  · exact measure_mono_null (fun x hx ↦ le_antisymm hx.1 (not_lt.mp hx.2)) (C.measure_radius_eq r)
  · rw [show {x : X | ρ x < r} \ {x : X | ρ x ≤ r} = ∅ from
        Set.ext fun x ↦ ⟨fun hx ↦ hx.2 (show ρ x ≤ r from le_of_lt hx.1), False.elim⟩,
      measure_empty]

/-- Polar slice formula for `x ↦ g (ρ x) * ψ x` against a `PolarCore`. -/
theorem lintegral_radial_mul_eq (C : PolarCore μ ρ) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {ψ : X → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ x, g (ρ x) * ψ x ∂μ =
      ∫⁻ r in Ioi (0 : ℝ), g r * ∫⁻ x, ψ x * C.jacobian r x ∂C.sphereMeasure r := by
  let g_n : ℕ → ℝ → ℝ≥0∞ := fun n r ↦ min (g r) (n : ℝ≥0∞)
  have hg_m (n : ℕ) : Measurable (g_n n) := hg.min measurable_const
  have hg_mono : Monotone g_n := fun _ _ hab _ ↦ min_le_min le_rfl (Nat.cast_le.mpr hab)
  have hg_sup (r : ℝ) : ⨆ n : ℕ, g_n n r = g r := by
    refine le_antisymm (iSup_le fun _ ↦ min_le_left _ _) ?_
    rcases eq_or_ne (g r) ⊤ with htop | htop
    · rw [htop]
      refine le_of_not_gt fun hlt ↦ ?_
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
      exact hn.not_ge (le_iSup_of_le n (le_min (htop ▸ le_top) le_rfl))
    · obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt htop
      exact le_iSup_of_le n (le_min le_rfl hn.le)
  have hcon (n : ℕ) {r : ℝ} (hr : 0 < r) :
      ∫⁻ x, (g_n n (ρ x) * ψ x) * C.jacobian r x ∂C.sphereMeasure r =
        g_n n r * ∫⁻ x, ψ x * C.jacobian r x ∂C.sphereMeasure r := by
    have hae : ∀ᵐ x ∂C.sphereMeasure r, ρ x = r :=
      ae_iff.mpr (by simpa using C.sphereMeasure_compl_eq_zero hr)
    have hae_eq : (fun x ↦ (g_n n (ρ x) * ψ x) * C.jacobian r x) =ᵐ[C.sphereMeasure r]
        fun x ↦ g_n n r * (ψ x * C.jacobian r x) :=
      hae.mono fun x hx ↦ by dsimp only; rw [hx, mul_assoc]
    rw [lintegral_congr_ae hae_eq,
      lintegral_const_mul' _ _ (lt_of_le_of_lt (min_le_right _ _) (ENNReal.natCast_lt_top n)).ne]
  have hmeas_n (n : ℕ) : AEMeasurable
      (fun r ↦ g_n n r * ∫⁻ x, ψ x * C.jacobian r x ∂C.sphereMeasure r)
      (volume.restrict (Ioi 0)) :=
    (C.aemeasurable_slice (((hg_m n).comp C.measurable_radius).mul hψ)).congr
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr; exact hcon n hr)
  have hfun (n : ℕ) : Measurable (fun x ↦ g_n n (ρ x) * ψ x) :=
    ((hg_m n).comp C.measurable_radius).mul hψ
  calc ∫⁻ x, g (ρ x) * ψ x ∂μ
      = ∫⁻ x, ⨆ n : ℕ, g_n n (ρ x) * ψ x ∂μ :=
        lintegral_congr fun x ↦ by simp [← ENNReal.iSup_mul, hg_sup]
    _ = ⨆ n : ℕ, ∫⁻ x, g_n n (ρ x) * ψ x ∂μ :=
        lintegral_iSup hfun (fun _ _ h _ ↦ mul_le_mul_left (hg_mono h _) _)
    _ = ⨆ n : ℕ, ∫⁻ r in Ioi (0 : ℝ),
          g_n n r * ∫⁻ x, ψ x * C.jacobian r x ∂C.sphereMeasure r := by
        congr 1; ext n
        rw [C.lintegral_eq_polar (hfun n)]
        exact setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ hcon n hr
    _ = ∫⁻ r in Ioi (0 : ℝ), g r * ∫⁻ x, ψ x * C.jacobian r x ∂C.sphereMeasure r := by
        rw [← lintegral_iSup' hmeas_n
          (ae_of_all _ fun r _ _ hab ↦ mul_le_mul_left (hg_mono hab r) _)]
        exact lintegral_congr fun r ↦ by simp [← ENNReal.iSup_mul, hg_sup]

/-- Open-ball polar slice formula for `x ↦ g (ρ x) * ψ x` over `{ρ < t}`. -/
theorem setLIntegral_lt_mul_eq (C : PolarCore μ ρ) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {ψ : X → ℝ≥0∞} (hψ : Measurable ψ) (t : ℝ) :
    ∫⁻ x in {x : X | ρ x < t}, g (ρ x) * ψ x ∂μ =
      ∫⁻ r in Ioo 0 t, g r * ∫⁻ x, ψ x * C.jacobian r x ∂C.sphereMeasure r := by
  have h1 : ({x : X | ρ x < t}.indicator fun x ↦ g (ρ x) * ψ x) =
      fun x ↦ ((Iio t).indicator g) (ρ x) * ψ x := by
    ext x; by_cases hx : ρ x < t <;> simp [hx]
  have h2 : (fun r ↦ (Iio t).indicator g r * ∫⁻ x, ψ x * C.jacobian r x ∂C.sphereMeasure r) =
      fun r ↦ (Iio t).indicator
        (fun r ↦ g r * ∫⁻ x, ψ x * C.jacobian r x ∂C.sphereMeasure r) r := by
    ext r; by_cases hr : r < t <;> simp [hr]
  rw [← lintegral_indicator (C.measurableSet_radius_lt t), h1,
    C.lintegral_radial_mul_eq (hg.indicator measurableSet_Iio) hψ, h2,
    lintegral_indicator (μ := volume.restrict (Ioi 0)) measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio,
    show Iio t ∩ Ioi (0 : ℝ) = Ioo 0 t by ext r; simp [and_comm]]

/-- Exterior polar slice formula for `x ↦ g (ρ x) * ψ x` over `{t < ρ}` (`0 ≤ t`). -/
theorem setLIntegral_gt_mul_eq (C : PolarCore μ ρ) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {ψ : X → ℝ≥0∞} (hψ : Measurable ψ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ x in {x : X | t < ρ x}, g (ρ x) * ψ x ∂μ =
      ∫⁻ r in Ioi t, g r * ∫⁻ x, ψ x * C.jacobian r x ∂C.sphereMeasure r := by
  have h1 : ({x : X | t < ρ x}.indicator fun x ↦ g (ρ x) * ψ x) =
      fun x ↦ ((Ioi t).indicator g) (ρ x) * ψ x := by
    ext x; by_cases hx : t < ρ x <;> simp [hx]
  have h2 : (fun r ↦ (Ioi t).indicator g r * ∫⁻ x, ψ x * C.jacobian r x ∂C.sphereMeasure r) =
      fun r ↦ (Ioi t).indicator
        (fun r ↦ g r * ∫⁻ x, ψ x * C.jacobian r x ∂C.sphereMeasure r) r := by
    ext r; by_cases hr : t < r <;> simp [hr]
  rw [← lintegral_indicator (C.measurableSet_radius_gt t), h1,
    C.lintegral_radial_mul_eq (hg.indicator measurableSet_Ioi) hψ, h2,
    lintegral_indicator (μ := volume.restrict (Ioi 0)) measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi ht)]

/-- Monotone outer approximation of `∫⁻ y in {s < ρ y}, u y ∂μ` from above by `r n ↓ s`. -/
theorem iSup_setLIntegral_gt_rat_eq (C : PolarCore μ ρ) {u : X → ℝ≥0∞}
    (hu : AEMeasurable u μ) {s : ℝ} {r : ℕ → ℝ} (hr_gt : ∀ n, s < r n)
    (hr_anti : Antitone r) (hr_lt : ∀ n, r n < s + (n + 1 : ℝ)⁻¹) :
    ⨆ n : ℕ, ∫⁻ y in {y : X | r n < ρ y}, u y ∂μ = ∫⁻ y in {y : X | s < ρ y}, u y ∂μ := by
  let u' := hu.mk u
  have hu_eq (a : ℝ) :
      ∫⁻ y in {y : X | a < ρ y}, u y ∂μ = ∫⁻ y in {y : X | a < ρ y}, u' y ∂μ :=
    lintegral_congr_ae (ae_restrict_of_ae hu.ae_eq_mk)
  have hU_eq : (⋃ n : ℕ, {y : X | r n < ρ y}) = {y : X | s < ρ y} := by
    ext y; simp only [mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ (hr_gt n).trans hn, fun hy ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
    refine ⟨n, (hr_lt n).trans ?_⟩; simp only [one_div] at hn; linarith
  have hmono : Monotone fun n ↦ {y : X | r n < ρ y}.indicator u' := fun _ _ hab _ ↦
    indicator_le_indicator_of_subset (fun _ hy ↦ (hr_anti hab).trans_lt hy) (fun _ ↦ bot_le) _
  calc ⨆ n : ℕ, ∫⁻ y in {y : X | r n < ρ y}, u y ∂μ
      = ⨆ n : ℕ, ∫⁻ y, {y : X | r n < ρ y}.indicator u' y ∂μ := by
        congr 1; ext n; rw [hu_eq, lintegral_indicator (C.measurableSet_radius_gt _)]
    _ = ∫⁻ y, ⨆ n : ℕ, {y : X | r n < ρ y}.indicator u' y ∂μ :=
        (lintegral_iSup (fun n ↦ hu.measurable_mk.indicator (C.measurableSet_radius_gt _))
          hmono).symm
    _ = ∫⁻ y, {y : X | s < ρ y}.indicator u' y ∂μ := lintegral_congr fun y ↦ by
        by_cases hy : y ∈ {y : X | s < ρ y}
        · obtain ⟨n, hn⟩ := mem_iUnion.mp (hU_eq.symm ▸ hy)
          refine le_antisymm (iSup_le fun _ ↦ indicator_le_indicator_of_subset
            (fun _ hz ↦ (hr_gt _).trans hz) (fun _ ↦ bot_le) y) (le_iSup_of_le n ?_)
          rw [indicator_of_mem hn, indicator_of_mem hy]
        · simp [indicator_of_notMem hy,
            indicator_of_notMem (fun hn ↦ hy ((hr_gt _).trans hn) : y ∉ {y : X | r _ < ρ y})]
    _ = ∫⁻ y in {y : X | s < ρ y}, u y ∂μ := by
        rw [lintegral_indicator (C.measurableSet_radius_gt _), ← hu_eq]

end API
end PolarCore

/-- Reciprocal radius `x ↦ (ρ x)⁻¹` on `{ρ > 0}` and `0` on `{ρ ≤ 0}`. -/
noncomputable def invRadius {X : Type*} (ρ : X → ℝ) (x : X) : ℝ := if 0 < ρ x then (ρ x)⁻¹ else 0

/-- Unfolding lemma for `invRadius`. -/
theorem invRadius_def {X : Type*} (ρ : X → ℝ) (x : X) :
    invRadius ρ x = if 0 < ρ x then (ρ x)⁻¹ else 0 := rfl

@[simp] theorem invRadius_of_pos {X : Type*} {ρ : X → ℝ} {x : X} (hx : 0 < ρ x) :
    invRadius ρ x = (ρ x)⁻¹ := by simp [invRadius, hx]

@[simp] theorem invRadius_of_nonpos {X : Type*} {ρ : X → ℝ} {x : X} (hx : ρ x ≤ 0) :
    invRadius ρ x = 0 := by simp [invRadius, hx.not_gt]

namespace RadialPolarDecomposition
section NullSpheres
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}
  (P : RadialPolarDecomposition μ ρ)
include P

/-- The level sphere `{x | ρ x = r}` is measurable. -/
lemma measurableSet_radius_eq (r : ℝ) : MeasurableSet {x : X | ρ x = r} :=
  P.measurable_radius (measurableSet_singleton r)

/-- The closed radial ball `{x | ρ x ≤ r}` is measurable. -/
lemma measurableSet_radius_le (r : ℝ) : MeasurableSet {x : X | ρ x ≤ r} :=
  measurableSet_le P.measurable_radius measurable_const

/-- The open radial ball `{x | ρ x < r}` is measurable. -/
lemma measurableSet_radius_lt (r : ℝ) : MeasurableSet {x : X | ρ x < r} :=
  measurableSet_lt P.measurable_radius measurable_const

/-- The radial exterior `{x | r < ρ x}` is measurable. -/
lemma measurableSet_radius_gt (r : ℝ) : MeasurableSet {x : X | r < ρ x} :=
  measurableSet_lt measurable_const P.measurable_radius

/-- Every level sphere `{x | ρ x = r}` (`r : ℝ`) has `μ`-measure zero. -/
theorem measure_radius_eq (r : ℝ) : μ {x : X | ρ x = r} = 0 := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · exact measure_mono_null (fun _ hx ↦ hr.not_ge (hx ▸ P.radius_nonneg _)) (by simp : μ ∅ = 0)
  · exact P.measure_radius_eq_zero
  · rw [← lintegral_indicator_one (P.measurableSet_radius_eq r),
      P.lintegral_eq_polar (measurable_one.indicator (P.measurableSet_radius_eq r))]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hne : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), s ≠ r :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with s hs hsr
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    have hnull : P.sphereMeasure s {x : X | ρ x = r} = 0 :=
      measure_mono_null (fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢; exact hx.symm ▸ hsr.symm)
        (P.sphereMeasure_compl_eq_zero hs)
    have hx_ae : ∀ᵐ x ∂P.sphereMeasure s, x ∉ {x : X | ρ x = r} :=
      ae_iff.mpr (by simpa using hnull)
    filter_upwards [hx_ae] with x hx
    change {x : X | ρ x = r}.indicator (1 : X → ℝ≥0∞) x * P.jacobian s x = 0
    rw [indicator_of_notMem hx, zero_mul]

/-- Almost every point with respect to `μ` avoids any prescribed radius `r`. -/
theorem ae_radius_ne (r : ℝ) : ∀ᵐ x ∂μ, ρ x ≠ r := by
  have h0 : μ {x : X | ¬ ρ x ≠ r} = 0 := by simpa only [not_ne_iff] using P.measure_radius_eq r
  exact ae_iff.mpr h0

/-- Closed and open radial balls have the same `μ`-measure. -/
theorem measure_radius_le_eq_measure_radius_lt (r : ℝ) :
    μ {x : X | ρ x ≤ r} = μ {x : X | ρ x < r} := by
  rw [show {x : X | ρ x ≤ r} = {x : X | ρ x < r} ∪ {x : X | ρ x = r} by
    ext x; simp [le_iff_lt_or_eq]]
  refine le_antisymm ?_ (measure_mono subset_union_left)
  simpa [P.measure_radius_eq r] using
    measure_union_le (μ := μ) {x : X | ρ x < r} {x : X | ρ x = r}

/-- Every closed radial ball `{x | ρ x ≤ R}` has finite `μ`-measure. -/
theorem measure_radius_le_lt_top (R : ℝ) : μ {x : X | ρ x ≤ R} < ⊤ := by
  rcases le_or_gt R 0 with hR | hR
  · have hsub : {x : X | ρ x ≤ R} ⊆ {x : X | ρ x = 0} :=
      fun x hx ↦ le_antisymm (hx.trans hR) (P.radius_nonneg x)
    exact (measure_mono hsub).trans_lt (by rw [P.measure_radius_eq_zero]; exact ENNReal.zero_lt_top)
  · rw [← lintegral_indicator_one (P.measurableSet_radius_le R),
      P.lintegral_eq_polar (measurable_one.indicator (P.measurableSet_radius_le R)),
      show Ioi (0 : ℝ) = Ioo 0 R ∪ Ici R by
        ext r; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
        exact ⟨fun hr ↦ (lt_or_ge r R).imp (fun h ↦ ⟨hr, h⟩) id,
          fun h ↦ h.elim And.left hR.trans_le⟩,
      lintegral_union measurableSet_Ici
        (Set.disjoint_left.mpr fun (r : ℝ) (h1 : r ∈ Ioo 0 R) (h2 : r ∈ Ici R) ↦
          not_le_of_gt h1.2 h2)]
    have h1 : ∫⁻ r in Ioo (0 : ℝ) R,
          ∫⁻ x, {x : X | ρ x ≤ R}.indicator 1 x * P.jacobian r x ∂P.sphereMeasure r ≤
        ∫⁻ r in Ioo (0 : ℝ) R, ∫⁻ x, P.jacobian r x ∂P.sphereMeasure r :=
      setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun _ _ ↦ lintegral_mono fun x ↦ by
        by_cases hx : x ∈ {x : X | ρ x ≤ R} <;> simp [hx])
    have h2 : ∫⁻ r in Ici R,
          ∫⁻ x, {x : X | ρ x ≤ R}.indicator 1 x * P.jacobian r x ∂P.sphereMeasure r = 0 := by
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      have hgt : ∀ᵐ r ∂volume.restrict (Ici R), R < r := by
        rw [ae_restrict_iff' measurableSet_Ici, ae_iff]
        refine measure_mono_null (fun (r : ℝ) hr ↦ ?_) (by simp : volume ({R} : Set ℝ) = 0)
        simp only [mem_Ici, not_forall, not_lt, Set.mem_ofPred_eq] at hr
        exact le_antisymm hr.2 hr.1
      filter_upwards [hgt] with r hr
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [ae_iff.mpr (by simpa using P.sphereMeasure_compl_eq_zero (hR.trans hr))]
        with x hx
      change {x : X | ρ x ≤ R}.indicator (1 : X → ℝ≥0∞) x * P.jacobian r x = 0
      rw [indicator_of_notMem (fun hle ↦ hr.not_ge (hx ▸ hle)), zero_mul]
    rw [h2, add_zero]
    exact h1.trans_lt (P.lintegral_jacobian_lt_top hR)

/-- A space admitting a radial polar decomposition is `σ`-finite, exhausted by `{ρ ≤ k + 1}`. -/
theorem sigmaFinite : SigmaFinite μ :=
  ⟨⟨{ set := fun k : ℕ ↦ {x : X | ρ x ≤ (k + 1 : ℝ)}, set_mem := fun _ ↦ mem_univ _,
      finite := fun _ ↦ P.measure_radius_le_lt_top _,
      spanning := iUnion_eq_univ_iff.mpr fun x ↦
        let ⟨k, hk⟩ := exists_nat_gt (ρ x); ⟨k, hk.le.trans (by norm_num)⟩ }⟩⟩

/-- Canonical `PolarCore` extracted from a `RadialPolarDecomposition`. -/
def toPolarCore : PolarCore μ ρ :=
  PolarCore.mk P.sigmaFinite P.measurable_radius P.radius_nonneg P.measure_radius_eq
    P.sphereMeasure P.sphereMeasure_compl_eq_zero P.jacobian P.aemeasurable_jacobian
    P.aemeasurable_slice P.lintegral_eq_polar

/-- Reciprocal `PolarCore` associated with `invRadius ρ` (`s ↦ s⁻¹`). -/
noncomputable def invPolarCore : PolarCore μ (invRadius ρ) :=
  PolarCore.mk P.sigmaFinite
    (Measurable.ite (measurableSet_lt measurable_const P.measurable_radius)
      P.measurable_radius.inv measurable_const)
    (fun x ↦ by
      rcases le_or_gt (ρ x) 0 with h | h
      · rw [invRadius_of_nonpos h]
      · rw [invRadius_of_pos h]; exact inv_nonneg.mpr h.le)
    (fun r ↦ by
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · exact measure_mono_null (fun x (hx : invRadius ρ x = r) ↦ by
          rcases le_or_gt (ρ x) 0 with h | h
          · rw [invRadius_of_nonpos h] at hx; exact hr.ne hx.symm
          · rw [invRadius_of_pos h] at hx; exact hr.not_ge (hx ▸ inv_nonneg.mpr h.le))
          (by simp : μ ∅ = 0)
      · rw [show {x : X | invRadius ρ x = 0} = {x : X | ρ x = 0} by
          ext x; simp only [Set.mem_ofPred_eq]
          rcases le_or_gt (ρ x) 0 with h | h
          · rw [invRadius_of_nonpos h]
            exact ⟨fun _ ↦ le_antisymm h (P.radius_nonneg x), fun _ ↦ rfl⟩
          · rw [invRadius_of_pos h]
            exact ⟨fun h1 ↦ False.elim ((inv_pos.mpr h).ne' h1), fun h0 ↦ absurd h0 h.ne'⟩]
        exact P.measure_radius_eq_zero
      · rw [show {x : X | invRadius ρ x = r} = {x : X | ρ x = r⁻¹} by
          ext x; simp only [Set.mem_ofPred_eq]
          rcases le_or_gt (ρ x) 0 with h | h
          · rw [invRadius_of_nonpos h]
            exact ⟨fun h1 ↦ absurd h1.symm hr.ne', fun h1 ↦ absurd (h1 ▸ inv_pos.mpr hr) h.not_gt⟩
          · rw [invRadius_of_pos h]
            exact ⟨fun h1 ↦ by rw [← h1, inv_inv], fun h1 ↦ by rw [h1, inv_inv]⟩]
        exact P.measure_radius_eq r⁻¹)
    (fun s ↦ P.sphereMeasure s⁻¹)
    (fun {s} hs ↦ by
      refine measure_mono_null (fun x hx ↦ ?_) (P.sphereMeasure_compl_eq_zero (inv_pos.mpr hs))
      simp only [Set.mem_ofPred_eq] at hx ⊢; intro hEq; apply hx
      rw [invRadius_of_pos (hEq ▸ inv_pos.mpr hs), hEq, inv_inv])
    (fun s x ↦ P.jacobian s⁻¹ x * ENNReal.ofReal (s⁻¹ ^ 2))
    (fun hs ↦ (P.aemeasurable_jacobian (inv_pos.mpr hs)).mul_const _)
    (fun {φ} hφ ↦ by
      have hcon : (fun r ↦ ∫⁻ x, φ x * (P.jacobian r⁻¹ x * ENNReal.ofReal (r⁻¹ ^ 2))
          ∂P.sphereMeasure r⁻¹) =
          fun r ↦ (∫⁻ x, φ x * P.jacobian r⁻¹ x ∂P.sphereMeasure r⁻¹) *
            ENNReal.ofReal (r⁻¹ ^ 2) := by
        ext r; simp_rw [← mul_assoc, lintegral_mul_const' _ _ ENNReal.ofReal_lt_top.ne]
      rw [hcon]
      exact (aemeasurable_comp_inv_Ioi (P.aemeasurable_slice hφ)).mul
        (ENNReal.measurable_ofReal.comp (measurable_inv.pow_const 2)).aemeasurable)
    (fun {φ} hφ ↦ by
      rw [P.lintegral_eq_polar hφ, ← lintegral_Ioi_zero_inv_comp
        (fun u ↦ ∫⁻ x, φ x * P.jacobian u x ∂P.sphereMeasure u)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
      simp_rw [← mul_assoc, lintegral_mul_const' _ _ ENNReal.ofReal_lt_top.ne])

@[simp] theorem sphereMeasure_toPolarCore (r : ℝ) :
    P.toPolarCore.sphereMeasure r = P.sphereMeasure r := rfl

@[simp] theorem jacobian_toPolarCore (r : ℝ) (x : X) :
    P.toPolarCore.jacobian r x = P.jacobian r x := rfl

/-- Almost every point with respect to `μ` has `0 < ρ x`. -/
theorem ae_radius_pos : ∀ᵐ x ∂μ, 0 < ρ x := P.toPolarCore.ae_radius_pos

/-- Integrating any `f : X → ℝ≥0∞` over `{ρ ≤ r}` equals integrating over `{ρ < r}`. -/
theorem setLIntegral_radius_le_eq_lt (f : X → ℝ≥0∞) (r : ℝ) :
    ∫⁻ x in {x : X | ρ x ≤ r}, f x ∂μ = ∫⁻ x in {x : X | ρ x < r}, f x ∂μ :=
  P.toPolarCore.setLIntegral_radius_le_eq_lt f r

/-- Polar slice formula for `x ↦ g (ρ x) * ψ x`. -/
theorem lintegral_radial_mul_eq {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {ψ : X → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ x, g (ρ x) * ψ x ∂μ =
      ∫⁻ r in Ioi (0 : ℝ), g r * ∫⁻ x, ψ x * P.jacobian r x ∂P.sphereMeasure r :=
  P.toPolarCore.lintegral_radial_mul_eq hg hψ

/-- Radial reduction formula `∫⁻ x, g (ρ x) ∂μ = ∫⁻ r in Ioi 0, g r * P.radialWeight r`. -/
theorem lintegral_radial_eq {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g (ρ x) ∂μ = ∫⁻ r in Ioi (0 : ℝ), g r * P.radialWeight r := by
  simpa only [Pi.one_apply, one_mul, mul_one, ← P.radialWeight_def] using
    P.lintegral_radial_mul_eq hg measurable_one

/-- Ball radial reduction formula over `{ρ ≤ R}`. -/
theorem lintegral_radial_le_eq {g : ℝ → ℝ≥0∞} (hg : Measurable g) (R : ℝ) :
    ∫⁻ x in {x : X | ρ x ≤ R}, g (ρ x) ∂μ = ∫⁻ r in Ioo 0 R, g r * P.radialWeight r := by
  rw [P.setLIntegral_radius_le_eq_lt]
  simpa only [Pi.one_apply, one_mul, mul_one, sphereMeasure_toPolarCore, jacobian_toPolarCore,
    ← P.radialWeight_def] using P.toPolarCore.setLIntegral_lt_mul_eq hg measurable_one R

/-- Exterior radial reduction formula over `{R < ρ}` (`0 ≤ R`). -/
theorem lintegral_radial_gt_eq {g : ℝ → ℝ≥0∞} (hg : Measurable g) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ x in {x : X | R < ρ x}, g (ρ x) ∂μ = ∫⁻ r in Ioi R, g r * P.radialWeight r := by
  simpa only [Pi.one_apply, one_mul, mul_one, sphereMeasure_toPolarCore, jacobian_toPolarCore,
    ← P.radialWeight_def] using P.toPolarCore.setLIntegral_gt_mul_eq hg measurable_one hR

/-- Radial reduction formula for `g (ρ x) ^ q`. -/
theorem lintegral_radial_rpow_eq {g : ℝ → ℝ≥0∞} (hg : Measurable g) (q : ℝ) :
    ∫⁻ x, g (ρ x) ^ q ∂μ = ∫⁻ r in Ioi (0 : ℝ), g r ^ q * P.radialWeight r :=
  P.lintegral_radial_eq (hg.pow_const q)

/-- A `μ`-null measurable set has null spherical slice for Lebesgue-a.e. `r > 0`. -/
theorem ae_radius_eq_zero_of_ae {A : Set X} (hAm : MeasurableSet A) (hA : μ A = 0) :
    ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      ∫⁻ x, A.indicator 1 x * P.jacobian r x ∂P.sphereMeasure r = 0 := by
  have hm : Measurable (A.indicator (1 : X → ℝ≥0∞)) := measurable_one.indicator hAm
  rw [← lintegral_indicator_one hAm, P.lintegral_eq_polar hm] at hA
  exact (lintegral_eq_zero_iff' (P.aemeasurable_slice hm)).mp hA

private lemma essSup_radial_eq_of {S : Set X} {T : Set ℝ} (hSm : MeasurableSet S)
    (hTsub : T ⊆ Ioi 0) {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hInt : ∀ a : ℝ≥0∞, ∫⁻ x in S, ({r | a < g r}.indicator 1) (ρ x) ∂μ =
        ∫⁻ r in T, ({r | a < g r}.indicator 1) r * P.radialWeight r)
    (hW : ∀ᵐ r ∂volume.restrict T, 0 < P.radialWeight r) :
    essSup (fun x ↦ g (ρ x)) (μ.restrict S) = essSup g (volume.restrict T) := by
  rw [essSup_eq_sInf, essSup_eq_sInf]; congr 1; ext a; simp only [Set.mem_ofPred_eq]
  have hm : MeasurableSet {x : X | a < g (ρ x)} :=
    measurableSet_lt measurable_const (hg.comp P.measurable_radius)
  have h1 : (μ.restrict S) {x | a < g (ρ x)} = 0 ↔
      ∫⁻ x in S, ({r | a < g r}.indicator 1) (ρ x) ∂μ = 0 := by
    rw [Measure.restrict_apply hm, ← lintegral_indicator hSm,
      ← lintegral_indicator_one (hm.inter hSm)]
    refine ⟨fun h ↦ by convert h using 2; ext x; by_cases h1 : a < g (ρ x) <;>
        by_cases h2 : x ∈ S <;> simp [h1, h2],
      fun h ↦ by convert h using 2; ext x; by_cases h1 : a < g (ρ x) <;>
        by_cases h2 : x ∈ S <;> simp [h1, h2]⟩
  have hmeas : AEMeasurable (fun r ↦ ({r | a < g r}.indicator 1) r * P.radialWeight r)
      (volume.restrict T) :=
    (measurable_one.indicator (measurableSet_lt measurable_const hg)).aemeasurable.mul <| by
      simpa only [Pi.one_apply, one_mul, ← P.radialWeight_def] using
        (P.aemeasurable_slice measurable_one).mono_measure (Measure.restrict_mono hTsub le_rfl)
  rw [h1, hInt a, lintegral_eq_zero_iff' hmeas]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hae : ∀ᵐ r ∂volume.restrict T, ¬ a < g r := by
      filter_upwards [h, hW] with r hr hWr hgt
      rw [indicator_of_mem hgt, Pi.one_apply, one_mul] at hr
      exact hWr.ne' hr
    simpa [ae_iff] using hae
  · have hae : ∀ᵐ r ∂volume.restrict T, ¬ (a < g r) := ae_iff.mpr (by simpa using h)
    filter_upwards [hae] with r hr
    rw [indicator_of_notMem hr, zero_mul, Pi.zero_apply]

/-- Essential supremum of a radial function over `{ρ ≤ R}` equals its essential supremum over
`(0, R)` when `P.radialWeight > 0` a.e. on `(0, R)`. -/
theorem essSup_radial_eq_ball {g : ℝ → ℝ≥0∞} (hg : Measurable g) (R : ℝ)
    (hW : ∀ᵐ r ∂volume.restrict (Ioo 0 R), 0 < P.radialWeight r) :
    essSup (fun x ↦ g (ρ x)) (μ.restrict {x : X | ρ x ≤ R}) =
      essSup g (volume.restrict (Ioo 0 R)) :=
  P.essSup_radial_eq_of (P.measurableSet_radius_le R) Ioo_subset_Ioi_self hg
    (fun _ ↦ P.lintegral_radial_le_eq
      (measurable_one.indicator (measurableSet_lt measurable_const hg)) R) hW

/-- Essential supremum of a radial function over `{R < ρ}` equals its essential supremum over
`(R, ∞)` when `P.radialWeight > 0` a.e. on `(R, ∞)`. -/
theorem essSup_radial_eq_exterior {g : ℝ → ℝ≥0∞} (hg : Measurable g) {R : ℝ} (hR : 0 ≤ R)
    (hW : ∀ᵐ r ∂volume.restrict (Ioi R), 0 < P.radialWeight r) :
    essSup (fun x ↦ g (ρ x)) (μ.restrict {x : X | R < ρ x}) =
      essSup g (volume.restrict (Ioi R)) :=
  P.essSup_radial_eq_of (P.measurableSet_radius_gt R) (Ioi_subset_Ioi hR) hg
    (fun _ ↦ P.lintegral_radial_gt_eq
      (measurable_one.indicator (measurableSet_lt measurable_const hg)) hR) hW

/-- Global essential supremum of a radial function equals its essential supremum over `(0, ∞)`
when `P.radialWeight > 0` a.e. on `(0, ∞)`. -/
theorem essSup_radial_eq {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hW : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), 0 < P.radialWeight r) :
    essSup (fun x ↦ g (ρ x)) μ = essSup g (volume.restrict (Ioi 0)) := by
  have hμ : μ = μ.restrict {x : X | (0 : ℝ) < ρ x} := by
    conv_lhs => rw [← Measure.restrict_univ (μ := μ)]
    refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
    · convert ae_iff.mp P.ae_radius_pos using 2; ext x; simp
    · simp
  conv_lhs => rw [hμ]
  exact P.essSup_radial_eq_exterior hg le_rfl hW
end NullSpheres
end RadialPolarDecomposition

/-! ### Section 3: Metric/Radial Hardy Operators, Constants, and Involution -/

/-- Extended-nonnegative radial Hardy averaging operator `(H_ρ f)(x) = ∫⁻_{ρ(z) ≤ ρ(x)} f(z) dμ`. -/
noncomputable def radialHardyOp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ρ : X → ℝ) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∫⁻ z in {z : X | ρ z ≤ ρ x}, f z ∂μ

/-- Extended-nonnegative conjugate radial Hardy operator
`(H^*_ρ f)(x) = ∫⁻_{ρ(x) < ρ(z)} f(z) dμ`. -/
noncomputable def radialConjHardyOp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ρ : X → ℝ) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ∫⁻ z in {z : X | ρ x < ρ z}, f z ∂μ

/-- Real-valued Bochner radial Hardy operator `x ↦ ∫_{ρ(z) ≤ ρ(x)} f(z) dμ`. -/
noncomputable def radialBochnerHardyOp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ρ : X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∫ z in {z : X | ρ z ≤ ρ x}, f z ∂μ

/-- Real-valued Bochner conjugate radial Hardy operator `x ↦ ∫_{ρ(x) < ρ(z)} f(z) dμ`. -/
noncomputable def radialBochnerConjHardyOp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ρ : X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∫ z in {z : X | ρ x < ρ z}, f z ∂μ

/-- Radial endpoint (`p = 1`) two-weight Hardy constant `A_rad(q, u, v)` for `radialHardyOp`. -/
noncomputable def radialHardyEndpointConst {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ρ : X → ℝ) (q : ℝ) (u v : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ R : Ioi (0 : ℝ), (∫⁻ y in {y : X | (R : ℝ) < ρ y}, u y ∂μ) ^ (1 / q) *
    essSup (fun y ↦ (v y)⁻¹) (μ.restrict {y : X | ρ y ≤ (R : ℝ)})

/-- Conjugate radial endpoint (`p = 1`) two-weight Hardy constant `A^*_rad(q, u, v)`. -/
noncomputable def radialConjHardyEndpointConst {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ρ : X → ℝ) (q : ℝ) (u v : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ R : Ioi (0 : ℝ), (∫⁻ y in {y : X | ρ y ≤ (R : ℝ)}, u y ∂μ) ^ (1 / q) *
    essSup (fun y ↦ (v y)⁻¹) (μ.restrict {y : X | (R : ℝ) < ρ y})

/-- Radial Bradley (`1 < p ≤ q < ∞`) two-weight Hardy constant `B_rad(p, q, u, v)`. -/
noncomputable def radialHardyBradleyConst {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ρ : X → ℝ) (p q : ℝ) (u v : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ R : Ioi (0 : ℝ), (∫⁻ y in {y : X | (R : ℝ) < ρ y}, u y ∂μ) ^ (1 / q) *
    (∫⁻ y in {y : X | ρ y ≤ (R : ℝ)}, (v y) ^ (-(1 / (p - 1))) ∂μ) ^ (1 - 1 / p)

/-- Conjugate radial Bradley (`1 < p ≤ q < ∞`) two-weight Hardy constant `B^*_rad(p, q, u, v)`. -/
noncomputable def radialConjHardyBradleyConst {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ρ : X → ℝ) (p q : ℝ) (u v : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ R : Ioi (0 : ℝ), (∫⁻ y in {y : X | ρ y ≤ (R : ℝ)}, u y ∂μ) ^ (1 / q) *
    (∫⁻ y in {y : X | (R : ℝ) < ρ y}, (v y) ^ (-(1 / (p - 1))) ∂μ) ^ (1 - 1 / p)

section OperatorAPI
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (ρ : X → ℝ)

/-- Unfolding lemma for `radialHardyOp`. -/
theorem radialHardyOp_def (f : X → ℝ≥0∞) (x : X) :
    radialHardyOp μ ρ f x = ∫⁻ z in {z : X | ρ z ≤ ρ x}, f z ∂μ := rfl

/-- Unfolding lemma for `radialConjHardyOp`. -/
theorem radialConjHardyOp_def (f : X → ℝ≥0∞) (x : X) :
    radialConjHardyOp μ ρ f x = ∫⁻ z in {z : X | ρ x < ρ z}, f z ∂μ := rfl

/-- Unfolding lemma for `radialBochnerHardyOp`. -/
theorem radialBochnerHardyOp_def (f : X → ℝ) (x : X) :
    radialBochnerHardyOp μ ρ f x = ∫ z in {z : X | ρ z ≤ ρ x}, f z ∂μ := rfl

/-- Unfolding lemma for `radialBochnerConjHardyOp`. -/
theorem radialBochnerConjHardyOp_def (f : X → ℝ) (x : X) :
    radialBochnerConjHardyOp μ ρ f x = ∫ z in {z : X | ρ x < ρ z}, f z ∂μ := rfl

/-- Unfolding lemma for `radialHardyEndpointConst`. -/
theorem radialHardyEndpointConst_def (q : ℝ) (u v : X → ℝ≥0∞) :
    radialHardyEndpointConst μ ρ q u v =
      ⨆ R : Ioi (0 : ℝ), (∫⁻ y in {y : X | (R : ℝ) < ρ y}, u y ∂μ) ^ (1 / q) *
        essSup (fun y ↦ (v y)⁻¹) (μ.restrict {y : X | ρ y ≤ (R : ℝ)}) := rfl

/-- Unfolding lemma for `radialConjHardyEndpointConst`. -/
theorem radialConjHardyEndpointConst_def (q : ℝ) (u v : X → ℝ≥0∞) :
    radialConjHardyEndpointConst μ ρ q u v =
      ⨆ R : Ioi (0 : ℝ), (∫⁻ y in {y : X | ρ y ≤ (R : ℝ)}, u y ∂μ) ^ (1 / q) *
        essSup (fun y ↦ (v y)⁻¹) (μ.restrict {y : X | (R : ℝ) < ρ y}) := rfl

/-- Unfolding lemma for `radialHardyBradleyConst`. -/
theorem radialHardyBradleyConst_def (p q : ℝ) (u v : X → ℝ≥0∞) :
    radialHardyBradleyConst μ ρ p q u v =
      ⨆ R : Ioi (0 : ℝ), (∫⁻ y in {y : X | (R : ℝ) < ρ y}, u y ∂μ) ^ (1 / q) *
        (∫⁻ y in {y : X | ρ y ≤ (R : ℝ)}, (v y) ^ (-(1 / (p - 1))) ∂μ) ^ (1 - 1 / p) := rfl

/-- Unfolding lemma for `radialConjHardyBradleyConst`. -/
theorem radialConjHardyBradleyConst_def (p q : ℝ) (u v : X → ℝ≥0∞) :
    radialConjHardyBradleyConst μ ρ p q u v =
      ⨆ R : Ioi (0 : ℝ), (∫⁻ y in {y : X | ρ y ≤ (R : ℝ)}, u y ∂μ) ^ (1 / q) *
        (∫⁻ y in {y : X | (R : ℝ) < ρ y}, (v y) ^ (-(1 / (p - 1))) ∂μ) ^ (1 - 1 / p) := rfl

/-- Each `R > 0` slice product is bounded by `radialHardyEndpointConst`. -/
theorem mul_le_radialHardyEndpointConst {q : ℝ} {u v : X → ℝ≥0∞} {R : ℝ} (hR : 0 < R) :
    (∫⁻ y in {y : X | R < ρ y}, u y ∂μ) ^ (1 / q) *
        essSup (fun y ↦ (v y)⁻¹) (μ.restrict {y : X | ρ y ≤ R}) ≤
      radialHardyEndpointConst μ ρ q u v := by
  rw [radialHardyEndpointConst_def]; exact le_iSup_of_le ⟨R, hR⟩ le_rfl

/-- Characterization of upper bounds on `radialHardyEndpointConst`. -/
theorem radialHardyEndpointConst_le_iff {q : ℝ} {u v : X → ℝ≥0∞} {C : ℝ≥0∞} :
    radialHardyEndpointConst μ ρ q u v ≤ C ↔ ∀ R : ℝ, 0 < R →
      (∫⁻ y in {y : X | R < ρ y}, u y ∂μ) ^ (1 / q) *
        essSup (fun y ↦ (v y)⁻¹) (μ.restrict {y : X | ρ y ≤ R}) ≤ C := by
  rw [radialHardyEndpointConst_def, iSup_le_iff]; exact Subtype.forall

/-- Each `R > 0` slice product is bounded by `radialConjHardyEndpointConst`. -/
theorem mul_le_radialConjHardyEndpointConst {q : ℝ} {u v : X → ℝ≥0∞} {R : ℝ} (hR : 0 < R) :
    (∫⁻ y in {y : X | ρ y ≤ R}, u y ∂μ) ^ (1 / q) *
        essSup (fun y ↦ (v y)⁻¹) (μ.restrict {y : X | R < ρ y}) ≤
      radialConjHardyEndpointConst μ ρ q u v := by
  rw [radialConjHardyEndpointConst_def]; exact le_iSup_of_le ⟨R, hR⟩ le_rfl

/-- Characterization of upper bounds on `radialConjHardyEndpointConst`. -/
theorem radialConjHardyEndpointConst_le_iff {q : ℝ} {u v : X → ℝ≥0∞} {C : ℝ≥0∞} :
    radialConjHardyEndpointConst μ ρ q u v ≤ C ↔ ∀ R : ℝ, 0 < R →
      (∫⁻ y in {y : X | ρ y ≤ R}, u y ∂μ) ^ (1 / q) *
        essSup (fun y ↦ (v y)⁻¹) (μ.restrict {y : X | R < ρ y}) ≤ C := by
  rw [radialConjHardyEndpointConst_def, iSup_le_iff]; exact Subtype.forall

/-- Each `R > 0` slice product is bounded by `radialHardyBradleyConst`. -/
theorem mul_le_radialHardyBradleyConst {p q : ℝ} {u v : X → ℝ≥0∞} {R : ℝ} (hR : 0 < R) :
    (∫⁻ y in {y : X | R < ρ y}, u y ∂μ) ^ (1 / q) *
        (∫⁻ y in {y : X | ρ y ≤ R}, (v y) ^ (-(1 / (p - 1))) ∂μ) ^ (1 - 1 / p) ≤
      radialHardyBradleyConst μ ρ p q u v := by
  rw [radialHardyBradleyConst_def]; exact le_iSup_of_le ⟨R, hR⟩ le_rfl

/-- Characterization of upper bounds on `radialHardyBradleyConst`. -/
theorem radialHardyBradleyConst_le_iff {p q : ℝ} {u v : X → ℝ≥0∞} {C : ℝ≥0∞} :
    radialHardyBradleyConst μ ρ p q u v ≤ C ↔ ∀ R : ℝ, 0 < R →
      (∫⁻ y in {y : X | R < ρ y}, u y ∂μ) ^ (1 / q) *
        (∫⁻ y in {y : X | ρ y ≤ R}, (v y) ^ (-(1 / (p - 1))) ∂μ) ^ (1 - 1 / p) ≤ C := by
  rw [radialHardyBradleyConst_def, iSup_le_iff]; exact Subtype.forall

/-- Each `R > 0` slice product is bounded by `radialConjHardyBradleyConst`. -/
theorem mul_le_radialConjHardyBradleyConst {p q : ℝ} {u v : X → ℝ≥0∞} {R : ℝ} (hR : 0 < R) :
    (∫⁻ y in {y : X | ρ y ≤ R}, u y ∂μ) ^ (1 / q) *
        (∫⁻ y in {y : X | R < ρ y}, (v y) ^ (-(1 / (p - 1))) ∂μ) ^ (1 - 1 / p) ≤
      radialConjHardyBradleyConst μ ρ p q u v := by
  rw [radialConjHardyBradleyConst_def]; exact le_iSup_of_le ⟨R, hR⟩ le_rfl

/-- Characterization of upper bounds on `radialConjHardyBradleyConst`. -/
theorem radialConjHardyBradleyConst_le_iff {p q : ℝ} {u v : X → ℝ≥0∞} {C : ℝ≥0∞} :
    radialConjHardyBradleyConst μ ρ p q u v ≤ C ↔ ∀ R : ℝ, 0 < R →
      (∫⁻ y in {y : X | ρ y ≤ R}, u y ∂μ) ^ (1 / q) *
        (∫⁻ y in {y : X | R < ρ y}, (v y) ^ (-(1 / (p - 1))) ∂μ) ^ (1 - 1 / p) ≤ C := by
  rw [radialConjHardyBradleyConst_def, iSup_le_iff]; exact Subtype.forall

@[simp] theorem radialHardyEndpointConst_top_right (q : ℝ) (u : X → ℝ≥0∞) :
    radialHardyEndpointConst μ ρ q u (fun _ ↦ ⊤) = 0 := by
  have h0 (ν : Measure X) : essSup (fun _ : X ↦ (0 : ℝ≥0∞)) ν = 0 :=
    ENNReal.essSup_eq_zero_iff.mpr (ae_of_all _ fun _ ↦ rfl)
  simp [radialHardyEndpointConst, h0]

/-- Pointwise extended-norm bound comparing `radialBochnerHardyOp` to `radialHardyOp`. -/
theorem enorm_radialBochnerHardyOp_le {f : X → ℝ} {x : X} :
    ‖radialBochnerHardyOp μ ρ f x‖ₑ ≤ radialHardyOp μ ρ (fun z ↦ ‖f z‖ₑ) x := by
  rw [radialBochnerHardyOp_def, radialHardyOp_def]; exact eNorm_integral_le_lintegral_eNorm _

/-- Pointwise extended-norm bound comparing `radialBochnerConjHardyOp` to `radialConjHardyOp`. -/
theorem enorm_radialBochnerConjHardyOp_le {f : X → ℝ} {x : X} :
    ‖radialBochnerConjHardyOp μ ρ f x‖ₑ ≤ radialConjHardyOp μ ρ (fun z ↦ ‖f z‖ₑ) x := by
  rw [radialBochnerConjHardyOp_def, radialConjHardyOp_def]
  exact eNorm_integral_le_lintegral_eNorm _

end OperatorAPI

section InvolutionReduction
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}

/-- Measure-theoretic equality `{R < ρ} =ᵐ[μ] {invRadius ρ ≤ R⁻¹}` for `R > 0`. -/
theorem ae_eq_set_gt_inv (P : RadialPolarDecomposition μ ρ) {R : ℝ} (hR : 0 < R) :
    ({y : X | R < ρ y} : Set X) =ᵐ[μ] {y : X | invRadius ρ y ≤ R⁻¹} := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun y hy ↦ ?_) (P.measure_radius_eq 0),
      measure_mono_null (fun y hy ↦ ?_)
        (measure_union_null (P.measure_radius_eq 0) (P.measure_radius_eq R))⟩
  · simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at hy ⊢
    exfalso; apply hy.2; rw [invRadius_of_pos (hR.trans hy.1)]
    exact (inv_lt_inv₀ (hR.trans hy.1) hR).mpr hy.1 |>.le
  · simp only [Set.mem_sdiff, Set.mem_ofPred_eq] at hy
    by_cases hy0 : 0 < ρ y
    · right; rw [invRadius_of_pos hy0] at hy
      exact le_antisymm (not_lt.mp hy.2) ((inv_le_inv₀ hy0 hR).mp hy.1)
    · left; exact le_antisymm (not_lt.mp hy0) (P.radius_nonneg y)

/-- Measure-theoretic equality `{ρ ≤ R} =ᵐ[μ] {R⁻¹ < invRadius ρ}` for `R > 0`. -/
theorem ae_eq_set_le_inv (P : RadialPolarDecomposition μ ρ) {R : ℝ} (hR : 0 < R) :
    ({y : X | ρ y ≤ R} : Set X) =ᵐ[μ] {y : X | R⁻¹ < invRadius ρ y} := by
  have hc := ae_eq_set.mp (ae_eq_set_gt_inv P hR)
  have hs1 : {y : X | ρ y ≤ R} \ {y : X | R⁻¹ < invRadius ρ y} =
      {y : X | invRadius ρ y ≤ R⁻¹} \ {y : X | R < ρ y} := by ext; simp [and_comm]
  have hs2 : {y : X | R⁻¹ < invRadius ρ y} \ {y : X | ρ y ≤ R} =
      {y : X | R < ρ y} \ {y : X | invRadius ρ y ≤ R⁻¹} := by ext; simp [and_comm]
  rw [ae_eq_set, hs1, hs2]
  exact ⟨hc.2, hc.1⟩

/-- Reciprocal identity identifying `radialConjHardyOp μ ρ` with `radialHardyOp μ (invRadius ρ)`
on `{0 < ρ x}`. -/
theorem radialConjHardyOp_eq_inv (P : RadialPolarDecomposition μ ρ) (f : X → ℝ≥0∞)
    {x : X} (hx : 0 < ρ x) :
    radialConjHardyOp μ ρ f x = radialHardyOp μ (invRadius ρ) f x := by
  rw [radialConjHardyOp_def, radialHardyOp_def, invRadius_of_pos hx]
  exact setLIntegral_congr (ae_eq_set_gt_inv P hx)

/-- Reciprocal identity for weighted `L^q` integrals of `radialConjHardyOp`. -/
theorem lintegral_radialConjHardyOp_eq_inv (P : RadialPolarDecomposition μ ρ)
    (q : ℝ) (u f : X → ℝ≥0∞) :
    ∫⁻ x, radialConjHardyOp μ ρ f x ^ q * u x ∂μ =
      ∫⁻ x, radialHardyOp μ (invRadius ρ) f x ^ q * u x ∂μ :=
  lintegral_congr_ae (P.ae_radius_pos.mono fun _ hx ↦ by
    dsimp only; rw [radialConjHardyOp_eq_inv P f hx])

/-- Reciprocal identity identifying `radialConjHardyEndpointConst` with `radialHardyEndpointConst`
under `invRadius ρ`. -/
theorem radialConjHardyEndpointConst_eq_inv (P : RadialPolarDecomposition μ ρ)
    (q : ℝ) (u v : X → ℝ≥0∞) :
    radialConjHardyEndpointConst μ ρ q u v = radialHardyEndpointConst μ (invRadius ρ) q u v := by
  refine le_antisymm (iSup_le fun ⟨R, hR⟩ ↦ ?_) (iSup_le fun ⟨R, hR⟩ ↦ ?_)
  · refine le_trans ?_ (mul_le_radialHardyEndpointConst μ (invRadius ρ) (inv_pos.mpr hR))
    rw [setLIntegral_congr (ae_eq_set_le_inv P hR),
      Measure.restrict_congr_set (ae_eq_set_gt_inv P hR)]
  · refine le_trans ?_ (mul_le_radialConjHardyEndpointConst μ ρ (inv_pos.mpr hR))
    have h1 := (ae_eq_set_le_inv P (inv_pos.mpr hR)).symm
    have h2 := (ae_eq_set_gt_inv P (inv_pos.mpr hR)).symm
    simp only [inv_inv] at h1 h2
    rw [setLIntegral_congr h1, Measure.restrict_congr_set h2]

/-- Reciprocal identity identifying `radialConjHardyBradleyConst` with `radialHardyBradleyConst`
under `invRadius ρ`. -/
theorem radialConjHardyBradleyConst_eq_inv (P : RadialPolarDecomposition μ ρ)
    (p q : ℝ) (u v : X → ℝ≥0∞) :
    radialConjHardyBradleyConst μ ρ p q u v = radialHardyBradleyConst μ (invRadius ρ) p q u v := by
  refine le_antisymm (iSup_le fun ⟨R, hR⟩ ↦ ?_) (iSup_le fun ⟨R, hR⟩ ↦ ?_)
  · refine le_trans ?_ (mul_le_radialHardyBradleyConst μ (invRadius ρ) (inv_pos.mpr hR))
    rw [setLIntegral_congr (ae_eq_set_le_inv P hR), setLIntegral_congr (ae_eq_set_gt_inv P hR)]
  · refine le_trans ?_ (mul_le_radialConjHardyBradleyConst μ ρ (inv_pos.mpr hR))
    have h1 := (ae_eq_set_le_inv P (inv_pos.mpr hR)).symm
    have h2 := (ae_eq_set_gt_inv P (inv_pos.mpr hR)).symm
    simp only [inv_inv] at h1 h2
    rw [setLIntegral_congr h1, setLIntegral_congr h2]
end InvolutionReduction
end MeasureTheory
