module

public import PaperLib.Analysis.MetricMeasure.MaximalFunction

import Mathlib.MeasureTheory.Covering.Vitali
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Carleson Measures, Nontangential Maximal Cones, and Carleson's Embedding Theorem

This module formalizes Carleson tents, Carleson measures, Carleson constants, nontangential cones,
the nontangential maximal operator, Vitali aperture comparability, level-set tent balayage, and
Carleson's $L^p$ embedding theorem on globally doubling pseudometric measure spaces
(`MeasureTheory.IsDoublingMeasureWith` and `MeasureTheory.IsDoublingMeasure`).

## Main declarations

* `MeasureTheory.carlesonTent`, `MeasureTheory.carlesonTent_def`,
  `MeasureTheory.mem_carlesonTent_iff`, `MeasureTheory.isOpen_carlesonTent`,
  `MeasureTheory.measurableSet_carlesonTent`, `MeasureTheory.carlesonTent_eq_empty_of_nonpos`,
  `MeasureTheory.carlesonTent_mono`: open Carleson tent `ball c r ×ˢ Ioo 0 r` over `B(c, r)` in
  `X × ℝ` and its topological, measurability, and monotonicity properties.
* `MeasureTheory.IsCarlesonMeasureWith`, `MeasureTheory.isCarlesonMeasureWith_def`,
  `MeasureTheory.isCarlesonMeasureWith_iff`, `MeasureTheory.IsCarlesonMeasureWith.mono`,
  `MeasureTheory.isCarlesonMeasureWith_zero`, `MeasureTheory.IsCarlesonMeasureWith.smul`,
  `MeasureTheory.IsCarlesonMeasureWith.add`, `MeasureTheory.IsCarlesonMeasure`,
  `MeasureTheory.isCarlesonMeasure_def`, `MeasureTheory.isCarlesonMeasure_iff`,
  `MeasureTheory.IsCarlesonMeasureWith.isCarlesonMeasure`: Carleson measure predicates with
  explicit constant `C : ℝ≥0` and existential wrapper, together with cone stability rules.
* `MeasureTheory.carlesonConst`, `MeasureTheory.carlesonConst_def`,
  `MeasureTheory.IsCarlesonMeasureWith.carlesonConst_le`,
  `MeasureTheory.measure_carlesonTent_le_carlesonConst_mul`,
  `MeasureTheory.carlesonConst_le_iff`,
  `MeasureTheory.isCarlesonMeasureWith_toNNReal_carlesonConst`,
  `MeasureTheory.isCarlesonMeasure_iff_carlesonConst_lt_top`: infimal Carleson constant in `ℝ≥0∞`,
  sharp attainment on finite-measure balls, universal lower-bound characterization, and finiteness
  equivalence.
* `MeasureTheory.nontangentialCone`, `MeasureTheory.nontangentialCone_def`,
  `MeasureTheory.mem_nontangentialCone_iff`, `MeasureTheory.nontangentialCone_mono`,
  `MeasureTheory.nontangentialMaximalFunction`, `MeasureTheory.nontangentialMaximalFunction_def`,
  `MeasureTheory.le_nontangentialMaximalFunction`,
  `MeasureTheory.nontangentialMaximalFunction_le`,
  `MeasureTheory.lt_nontangentialMaximalFunction_iff`,
  `MeasureTheory.nontangentialMaximalFunction_zero`,
  `MeasureTheory.nontangentialMaximalFunction_enorm`,
  `MeasureTheory.nontangentialMaximalFunction_const_smul`,
  `MeasureTheory.nontangentialMaximalFunction_add_le`,
  `MeasureTheory.nontangentialMaximalFunction_mono_aperture`: nontangential cone `Γ_β(x)` and
  nontangential maximal operator `N_β u(x)` with supremum interface, positive homogeneity,
  subadditivity, and aperture monotonicity.
* `MeasureTheory.setOf_lt_nontangentialMaximalFunction_eq`,
  `MeasureTheory.isOpen_setOf_lt_nontangentialMaximalFunction`,
  `MeasureTheory.lowerSemicontinuous_nontangentialMaximalFunction`,
  `MeasureTheory.measurable_nontangentialMaximalFunction`,
  `MeasureTheory.apertureConst`, `MeasureTheory.apertureConst_def`,
  `MeasureTheory.IsDoublingMeasureWith.measure_lt_nontangentialMaximalFunction_le`,
  `MeasureTheory.exists_measure_lt_nontangentialMaximalFunction_le`,
  `MeasureTheory.IsDoublingMeasureWith.lintegral_rpow_nontangentialMaximalFunction_le`,
  `MeasureTheory.exists_lintegral_rpow_nontangentialMaximalFunction_le`,
  `MeasureTheory.IsDoublingMeasureWith.eLpNorm_nontangentialMaximalFunction_le`,
  `MeasureTheory.exists_eLpNorm_nontangentialMaximalFunction_le`: open superlevel sets, lower
  semicontinuity, Borel measurability, and quantitative Vitali aperture comparability in measure,
  lower Lebesgue integral, and `eLpNorm` on separable opens-measurable doubling spaces.
* `MeasureTheory.measure_lt_le_mul_measure_lt_nontangentialMaximalFunction_one`,
  `MeasureTheory.lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction_one`,
  `MeasureTheory.carlesonApertureFactor`, `MeasureTheory.carlesonApertureFactor_def`,
  `MeasureTheory.carlesonApertureFactor_one`,
  `MeasureTheory.lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction`,
  `MeasureTheory.exists_lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction`,
  `MeasureTheory.nontangentialMaximalFunction_one_le_mul_uncenteredMaximalFunction`,
  `MeasureTheory.lintegral_rpow_le_carleson_mul_lintegral_rpow`: level-set
  tent balayage inequality (`C * D ^ 6`), Carleson's $L^p$ embedding inequality at unit and
  general apertures (`0 < p < ∞`), and the ball-average / Poisson-majorized $L^p$ embedding
  corollary (`1 < p < ∞`, constant `C * A ^ p * (p * 2 ^ p / (p - 1)) * D ^ 12`).
* `MeasureTheory.horizontalSliceMeasure`, `MeasureTheory.horizontalSliceMeasure_def`,
  `MeasureTheory.isCarlesonMeasureWith_horizontalSliceMeasure`,
  `MeasureTheory.isCarlesonMeasure_horizontalSliceMeasure`,
  `MeasureTheory.carlesonConst_horizontalSliceMeasure`,
  `MeasureTheory.horizontalSliceMeasure_ne_zero`,
  `MeasureTheory.exists_isCarlesonMeasure_real`,
  `MeasureTheory.not_isCarlesonMeasureWith_upperHalfPlane`,
  `MeasureTheory.not_isCarlesonMeasure_upperHalfPlane`,
  `MeasureTheory.exists_not_isCarlesonMeasure_real`: nontrivial positive and negative witnesses on
  `(ℝ, volume)`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Carleson Tents, Carleson Measures, and Carleson Constants (`def:ha-carleson`) -/

section CarlesonTent

variable {X : Type*} [PseudoMetricSpace X]

/-- The open Carleson tent `T(c, r) = B(c, r) × (0, r)` in the upper half-space `X × ℝ` over the
open ball `ball c r`. -/
def carlesonTent (c : X) (r : ℝ) : Set (X × ℝ) :=
  ball c r ×ˢ Ioo 0 r

/-- Definitional unfolding of `MeasureTheory.carlesonTent`. -/
theorem carlesonTent_def (c : X) (r : ℝ) :
    carlesonTent c r = ball c r ×ˢ Ioo 0 r :=
  rfl

@[simp, grind =]
theorem mem_carlesonTent_iff {c : X} {r : ℝ} {p : X × ℝ} :
    p ∈ carlesonTent c r ↔ dist p.1 c < r ∧ 0 < p.2 ∧ p.2 < r := by
  simp [carlesonTent_def]

/-- Every Carleson tent `carlesonTent c r` is open in the product topology on `X × ℝ`. -/
theorem isOpen_carlesonTent (c : X) (r : ℝ) :
    IsOpen (carlesonTent c r) :=
  isOpen_ball.prod isOpen_Ioo

/-- Every Carleson tent `carlesonTent c r` is measurable whenever open sets in `X` are measurable.
-/
theorem measurableSet_carlesonTent [MeasurableSpace X] [OpensMeasurableSpace X] (c : X) (r : ℝ) :
    MeasurableSet (carlesonTent c r) :=
  isOpen_ball.measurableSet.prod measurableSet_Ioo

/-- For `r ≤ 0`, the Carleson tent `carlesonTent c r` is empty. -/
theorem carlesonTent_eq_empty_of_nonpos (c : X) {r : ℝ} (hr : r ≤ 0) :
    carlesonTent c r = ∅ := by
  rw [carlesonTent_def, Ioo_eq_empty (not_lt_of_ge hr), prod_empty]

/-- Monotonicity of Carleson tents in the radius (`r₁ ≤ r₂`). -/
theorem carlesonTent_mono (c : X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    carlesonTent c r₁ ⊆ carlesonTent c r₂ :=
  prod_mono (ball_subset_ball hr) (Ioo_subset_Ioo_right hr)

end CarlesonTent

section CarlesonMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  {C C₁ C₂ : ℝ≥0} {μ : Measure X} {ν ν₁ ν₂ : Measure (X × ℝ)}

/-- A measure `ν` on `X × ℝ` is a *Carleson measure with constant `C`* (`C : ℝ≥0`) relative to `μ`
if `ν` vanishes on the lower closed half-space `Set.univ ×ˢ Iic 0` and satisfies
`ν (carlesonTent c r) ≤ C * μ (ball c r)` for every center `c : X` and radius `0 < r`. -/
def IsCarlesonMeasureWith (C : ℝ≥0) (μ : Measure X) (ν : Measure (X × ℝ)) : Prop :=
  ν (Set.univ ×ˢ Iic 0) = 0 ∧
    ∀ (c : X) {r : ℝ}, 0 < r → ν (carlesonTent c r) ≤ C * μ (ball c r)

/-- Definitional unfolding of `MeasureTheory.IsCarlesonMeasureWith`. -/
theorem isCarlesonMeasureWith_def (C : ℝ≥0) (μ : Measure X) (ν : Measure (X × ℝ)) :
    IsCarlesonMeasureWith C μ ν =
      (ν (Set.univ ×ˢ Iic 0) = 0 ∧
        ∀ (c : X) {r : ℝ}, 0 < r → ν (carlesonTent c r) ≤ C * μ (ball c r)) :=
  rfl

@[simp, grind =]
theorem isCarlesonMeasureWith_iff :
    IsCarlesonMeasureWith C μ ν ↔
      ν (Set.univ ×ˢ Iic 0) = 0 ∧
        ∀ (c : X) {r : ℝ}, 0 < r → ν (carlesonTent c r) ≤ C * μ (ball c r) :=
  Iff.rfl

/-- Monotonicity of `IsCarlesonMeasureWith` in the constant (`C₁ ≤ C₂`). -/
theorem IsCarlesonMeasureWith.mono (h : IsCarlesonMeasureWith C₁ μ ν) (hC : C₁ ≤ C₂) :
    IsCarlesonMeasureWith C₂ μ ν :=
  ⟨h.1, fun c _ hr ↦ (h.2 c hr).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr hC) _)⟩

/-- The zero measure on `X × ℝ` is a Carleson measure with any constant `C : ℝ≥0` relative to `μ`.
-/
theorem isCarlesonMeasureWith_zero (C : ℝ≥0) (μ : Measure X) :
    IsCarlesonMeasureWith C μ (0 : Measure (X × ℝ)) :=
  ⟨by simp, fun _ _ _ ↦ by simp⟩

/-- Scaling `ν` by `a : ℝ≥0` scales the Carleson constant by `a`. -/
theorem IsCarlesonMeasureWith.smul (h : IsCarlesonMeasureWith C μ ν) (a : ℝ≥0) :
    IsCarlesonMeasureWith (a * C) μ (a • ν) := by
  refine ⟨by simp [h.1], fun c r hr ↦ ?_⟩
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right (h.2 c hr) (a : ℝ≥0∞)

/-- The sum of two Carleson measures with constants `C₁` and `C₂` is a Carleson measure with
constant `C₁ + C₂`. -/
theorem IsCarlesonMeasureWith.add (h₁ : IsCarlesonMeasureWith C₁ μ ν₁)
    (h₂ : IsCarlesonMeasureWith C₂ μ ν₂) :
    IsCarlesonMeasureWith (C₁ + C₂) μ (ν₁ + ν₂) := by
  refine ⟨by simp [h₁.1, h₂.1], fun c r hr ↦ ?_⟩
  simp only [FunLike.coe_add, Pi.add_apply, ENNReal.coe_add, add_mul]
  exact add_le_add (h₁.2 c hr) (h₂.2 c hr)

/-- A measure `ν` on `X × ℝ` is a *Carleson measure* relative to `μ` if it satisfies
`IsCarlesonMeasureWith C μ ν` for some finite constant `C : ℝ≥0`. -/
def IsCarlesonMeasure (μ : Measure X) (ν : Measure (X × ℝ)) : Prop :=
  ∃ C : ℝ≥0, IsCarlesonMeasureWith C μ ν

/-- Definitional unfolding of `MeasureTheory.IsCarlesonMeasure`. -/
theorem isCarlesonMeasure_def (μ : Measure X) (ν : Measure (X × ℝ)) :
    IsCarlesonMeasure μ ν = ∃ C : ℝ≥0, IsCarlesonMeasureWith C μ ν :=
  rfl

@[simp, grind =]
theorem isCarlesonMeasure_iff :
    IsCarlesonMeasure μ ν ↔ ∃ C : ℝ≥0, IsCarlesonMeasureWith C μ ν :=
  Iff.rfl

/-- Every measure satisfying `IsCarlesonMeasureWith C μ ν` satisfies `IsCarlesonMeasure μ ν`. -/
theorem IsCarlesonMeasureWith.isCarlesonMeasure (h : IsCarlesonMeasureWith C μ ν) :
    IsCarlesonMeasure μ ν :=
  ⟨C, h⟩

/-- The *Carleson constant* `‖ν‖_{C(μ)}` in `ℝ≥0∞`, defined as the infimum of all `K : ℝ≥0∞` such
that `ν (carlesonTent c r) ≤ K * μ (ball c r)` for every `c : X` and `0 < r`. -/
noncomputable def carlesonConst (μ : Measure X) (ν : Measure (X × ℝ)) : ℝ≥0∞ :=
  sInf {K : ℝ≥0∞ | ∀ (c : X) {r : ℝ}, 0 < r → ν (carlesonTent c r) ≤ K * μ (ball c r)}

/-- Definitional unfolding of `MeasureTheory.carlesonConst`. -/
theorem carlesonConst_def (μ : Measure X) (ν : Measure (X × ℝ)) :
    carlesonConst μ ν =
      sInf {K : ℝ≥0∞ | ∀ (c : X) {r : ℝ}, 0 < r → ν (carlesonTent c r) ≤ K * μ (ball c r)} :=
  rfl

/-- If `IsCarlesonMeasureWith C μ ν`, then `carlesonConst μ ν ≤ C`. -/
theorem IsCarlesonMeasureWith.carlesonConst_le (h : IsCarlesonMeasureWith C μ ν) :
    carlesonConst μ ν ≤ C :=
  sInf_le h.2

/-- Sharp attainment of `carlesonConst`: for a Carleson measure `ν` relative to `μ`, every center
`c : X` and radius `0 < r` with `μ (ball c r) ≠ ∞` satisfy
`ν (carlesonTent c r) ≤ carlesonConst μ ν * μ (ball c r)`. -/
theorem measure_carlesonTent_le_carlesonConst_mul (hν : IsCarlesonMeasure μ ν)
    (c : X) {r : ℝ} (hr : 0 < r) (hμ : μ (ball c r) ≠ ∞) :
    ν (carlesonTent c r) ≤ carlesonConst μ ν * μ (ball c r) := by
  let S : Set ℝ≥0∞ :=
    {K : ℝ≥0∞ | ∀ (x : X) {s : ℝ}, 0 < s → ν (carlesonTent x s) ≤ K * μ (ball x s)}
  obtain ⟨C, _, hC⟩ := hν
  have hCS : (C : ℝ≥0∞) ∈ S := hC
  rcases eq_or_ne (μ (ball c r)) 0 with h0 | hpos
  · simpa [h0] using hCS c hr
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / μ (ball c r) :=
      ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' hμ
    obtain ⟨K, hKS, hK_lt⟩ := exists_lt_of_csInf_lt ⟨(C : ℝ≥0∞), hCS⟩
      (ENNReal.lt_add_right ((sInf_le hCS).trans_lt ENNReal.coe_lt_top).ne hε_pos.ne')
    calc ν (carlesonTent c r)
      _ ≤ K * μ (ball c r) := hKS c hr
      _ ≤ (carlesonConst μ ν + (ε : ℝ≥0∞) / μ (ball c r)) * μ (ball c r) :=
        mul_le_mul_left hK_lt.le _
      _ = carlesonConst μ ν * μ (ball c r) + (ε : ℝ≥0∞) / μ (ball c r) * μ (ball c r) :=
        add_mul _ _ _
      _ = carlesonConst μ ν * μ (ball c r) + ε := by
        rw [ENNReal.div_mul_cancel hpos hμ]

/-- Universal lower-bound characterization of `carlesonConst` when open balls have finite
`μ`-measure and `ν` is Carleson: `carlesonConst μ ν ≤ K` if and only if
`ν (carlesonTent c r) ≤ K * μ (ball c r)` for all `c : X` and `0 < r`. -/
theorem carlesonConst_le_iff (hν : IsCarlesonMeasure μ ν)
    (hfin : ∀ (c : X) {r : ℝ}, 0 < r → μ (ball c r) ≠ ∞) {K : ℝ≥0∞} :
    carlesonConst μ ν ≤ K ↔
      ∀ (c : X) {r : ℝ}, 0 < r → ν (carlesonTent c r) ≤ K * μ (ball c r) :=
  ⟨fun hle c _ hr ↦ (measure_carlesonTent_le_carlesonConst_mul hν c hr (hfin c hr)).trans
    (mul_le_mul_left hle _), fun hK ↦ sInf_le hK⟩

/-- When open balls have finite `μ`-measure, any Carleson measure `ν` attains its optimal constant
`(carlesonConst μ ν).toNNReal`. -/
theorem isCarlesonMeasureWith_toNNReal_carlesonConst (hν : IsCarlesonMeasure μ ν)
    (hfin : ∀ (c : X) {r : ℝ}, 0 < r → μ (ball c r) ≠ ∞) :
    IsCarlesonMeasureWith (carlesonConst μ ν).toNNReal μ ν := by
  obtain ⟨C, hsupp, hC⟩ := hν
  have hlt : carlesonConst μ ν < ∞ :=
    (sInf_le (s := {K : ℝ≥0∞ | ∀ (c : X) {r : ℝ}, 0 < r →
      ν (carlesonTent c r) ≤ K * μ (ball c r)}) hC).trans_lt ENNReal.coe_lt_top
  refine ⟨hsupp, fun c r hr ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hlt.ne]
  exact measure_carlesonTent_le_carlesonConst_mul ⟨C, hsupp, hC⟩ c hr (hfin c hr)

/-- Under the upper half-space support condition `ν (Set.univ ×ˢ Iic 0) = 0`, `ν` is a Carleson
measure relative to `μ` if and only if `carlesonConst μ ν < ∞`. -/
theorem isCarlesonMeasure_iff_carlesonConst_lt_top (hsupp : ν (Set.univ ×ˢ Iic 0) = 0) :
    IsCarlesonMeasure μ ν ↔ carlesonConst μ ν < ∞ := by
  refine ⟨fun ⟨C, hC⟩ ↦ hC.carlesonConst_le.trans_lt ENNReal.coe_lt_top, fun hlt ↦ ?_⟩
  obtain ⟨K, hKS, hK_top⟩ := sInf_lt_iff.mp hlt
  lift K to ℝ≥0 using hK_top.ne
  exact ⟨K, hsupp, hKS⟩

end CarlesonMeasure

/-! ### 2. Nontangential Cones and the Nontangential Maximal Operator (`def:ha-carleson`) -/

section NontangentialMaximal

variable {X F : Type*} [PseudoMetricSpace X]

/-- The nontangential cone `Γ_β(x) = {(y, t) ∈ X × ℝ | 0 < t ∧ dist y x < β * t}` of aperture `β`
with vertex `x : X`. -/
def nontangentialCone (β : ℝ) (x : X) : Set (X × ℝ) :=
  {p : X × ℝ | 0 < p.2 ∧ dist p.1 x < β * p.2}

/-- Definitional unfolding of `MeasureTheory.nontangentialCone`. -/
theorem nontangentialCone_def (β : ℝ) (x : X) :
    nontangentialCone β x = {p : X × ℝ | 0 < p.2 ∧ dist p.1 x < β * p.2} :=
  rfl

@[simp, grind =]
theorem mem_nontangentialCone_iff {β : ℝ} {x : X} {p : X × ℝ} :
    p ∈ nontangentialCone β x ↔ 0 < p.2 ∧ dist p.1 x < β * p.2 :=
  Iff.rfl

/-- Monotonicity of nontangential cones in the aperture (`β₁ ≤ β₂`). -/
theorem nontangentialCone_mono {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (x : X) :
    nontangentialCone β₁ x ⊆ nontangentialCone β₂ x :=
  fun _ ⟨hp, hdist⟩ ↦ ⟨hp, hdist.trans_le (mul_le_mul_of_nonneg_right hβ hp.le)⟩

section ENorm

variable [ENorm F] {β β₁ β₂ : ℝ} {u : X × ℝ → F} {x : X}

/-- The *nontangential maximal function* `N_β u(x) = ⨆_{(y, t) ∈ Γ_β(x)} ‖u(y, t)‖ₑ` of aperture `β`
at `x : X`. -/
noncomputable def nontangentialMaximalFunction (β : ℝ) (u : X × ℝ → F) (x : X) : ℝ≥0∞ :=
  sSup ((fun p : X × ℝ ↦ ‖u p‖ₑ) '' nontangentialCone β x)

/-- Definitional unfolding of `MeasureTheory.nontangentialMaximalFunction`. -/
theorem nontangentialMaximalFunction_def (β : ℝ) (u : X × ℝ → F) (x : X) :
    nontangentialMaximalFunction β u x =
      sSup ((fun p : X × ℝ ↦ ‖u p‖ₑ) '' nontangentialCone β x) :=
  rfl

/-- Pointwise bound `‖u p‖ₑ ≤ nontangentialMaximalFunction β u x` for `p ∈ nontangentialCone β x`.
-/
theorem le_nontangentialMaximalFunction {p : X × ℝ} (hp : p ∈ nontangentialCone β x) :
    ‖u p‖ₑ ≤ nontangentialMaximalFunction β u x :=
  le_sSup ⟨p, hp, rfl⟩

/-- Universal upper-bound elimination for `nontangentialMaximalFunction`. -/
theorem nontangentialMaximalFunction_le {a : ℝ≥0∞}
    (h : ∀ p ∈ nontangentialCone β x, ‖u p‖ₑ ≤ a) :
    nontangentialMaximalFunction β u x ≤ a :=
  sSup_le <| forall_mem_image.mpr h

/-- Strict threshold characterization of `nontangentialMaximalFunction`. -/
theorem lt_nontangentialMaximalFunction_iff {lam : ℝ≥0∞} :
    lam < nontangentialMaximalFunction β u x ↔
      ∃ p ∈ nontangentialCone β x, lam < ‖u p‖ₑ := by
  simp only [nontangentialMaximalFunction_def, lt_sSup_iff, mem_image, exists_exists_and_eq_and]

@[simp]
theorem nontangentialMaximalFunction_enorm (β : ℝ) (u : X × ℝ → F) :
    nontangentialMaximalFunction β (fun p ↦ ‖u p‖ₑ) = nontangentialMaximalFunction β u := by
  ext x
  simp [nontangentialMaximalFunction_def]

@[simp]
theorem nontangentialMaximalFunction_const_smul {𝕜 : Type*} [NNNorm 𝕜] [SMul 𝕜 F]
    [ENormSMulClass 𝕜 F] (β : ℝ) (c : 𝕜) (u : X × ℝ → F) (x : X) :
    nontangentialMaximalFunction β (c • u) x =
      ‖c‖ₑ * nontangentialMaximalFunction β u x := by
  simp only [nontangentialMaximalFunction_def, sSup_image, Pi.smul_apply, eNorm_smul,
    ENNReal.mul_iSup]

/-- Monotonicity of `nontangentialMaximalFunction` in the aperture (`β₁ ≤ β₂`). -/
theorem nontangentialMaximalFunction_mono_aperture (hβ : β₁ ≤ β₂) (u : X × ℝ → F) (x : X) :
    nontangentialMaximalFunction β₁ u x ≤ nontangentialMaximalFunction β₂ u x :=
  nontangentialMaximalFunction_le fun _ hp ↦
    le_nontangentialMaximalFunction (nontangentialCone_mono hβ x hp)

end ENorm

section AddMonoid

variable {G : Type*} [TopologicalSpace G] [ESeminormedAddMonoid G]

@[simp]
theorem nontangentialMaximalFunction_zero (β : ℝ) (x : X) :
    nontangentialMaximalFunction β (0 : X × ℝ → G) x = 0 :=
  le_antisymm (nontangentialMaximalFunction_le fun _ _ ↦ by simp) zero_le

/-- Pointwise subadditivity of `nontangentialMaximalFunction`. -/
theorem nontangentialMaximalFunction_add_le (β : ℝ) (u₁ u₂ : X × ℝ → G) (x : X) :
    nontangentialMaximalFunction β (u₁ + u₂) x ≤
      nontangentialMaximalFunction β u₁ x + nontangentialMaximalFunction β u₂ x :=
  nontangentialMaximalFunction_le fun _ hp ↦ (eNorm_add_le _ _).trans
    (add_le_add (le_nontangentialMaximalFunction hp) (le_nontangentialMaximalFunction hp))

end AddMonoid

end NontangentialMaximal

/-! ### 3. Semicontinuity and Vitali Aperture Comparability (`prop:ha-nontangential-balayage`) -/

section BalayageHelpers

/-- Open-ball dyadic volume iteration for globally doubling measures:
`μ (ball x (2 ^ k * r)) ≤ D ^ (2 * k) * μ (ball x r)` for `0 < r`. -/
private lemma measure_ball_two_pow_mul_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {D : ℝ≥0} {μ : Measure X} (hD : IsDoublingMeasureWith D μ)
    (k : ℕ) (x : X) {r : ℝ} (hr : 0 < r) :
    μ (ball x ((2 : ℝ) ^ k * r)) ≤ (D : ℝ≥0∞) ^ (2 * k) * μ (ball x r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc μ (ball x ((2 : ℝ) ^ (k + 1) * r))
      _ = μ (ball x (2 * ((2 : ℝ) ^ k * r))) := by rw [pow_succ', mul_assoc]
      _ ≤ (D : ℝ≥0∞) ^ 2 * μ (ball x ((2 : ℝ) ^ k * r)) :=
        hD.measure_ball_two_mul_le x (by positivity)
      _ ≤ (D : ℝ≥0∞) ^ 2 * ((D : ℝ≥0∞) ^ (2 * k) * μ (ball x r)) := mul_le_mul_right ih _
      _ = (D : ℝ≥0∞) ^ (2 * (k + 1)) * μ (ball x r) := by
        rw [← mul_assoc, ← pow_add, show 2 + 2 * k = 2 * (k + 1) by ring]

/-- Layer-cake conversion of a uniform strict superlevel-set bound into an $L^p$ (`0 < p < ∞`)
lower Lebesgue integral inequality, valid without finiteness assumptions. -/
private lemma lintegral_rpow_le_of_measure_lt_le {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ν : Measure α} {μ : Measure β} {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} {K : ℝ≥0}
    (hf : AEMeasurable f ν) (hg : AEMeasurable g μ)
    (hlev : ∀ lam : ℝ≥0∞, ν {a | lam < f a} ≤ K * μ {b | lam < g b}) {p : ℝ} (hp : 0 < p) :
    ∫⁻ a, f a ^ p ∂ν ≤ K * ∫⁻ b, g b ^ p ∂μ := by
  rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul ν hf hp,
    TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hg hp,
    ← mul_assoc, mul_comm (K : ℝ≥0∞) (ENNReal.ofReal p), mul_assoc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine mul_le_mul_right (lintegral_mono fun t ↦ ?_) _
  calc ν {a | ENNReal.ofReal t < f a} * ENNReal.ofReal (t ^ (p - 1))
    _ ≤ (K : ℝ≥0∞) * μ {b | ENNReal.ofReal t < g b} * ENNReal.ofReal (t ^ (p - 1)) :=
      mul_le_mul_left (hlev _) _
    _ = (K : ℝ≥0∞) * (μ {b | ENNReal.ofReal t < g b} * ENNReal.ofReal (t ^ (p - 1))) :=
      mul_assoc _ _ _

end BalayageHelpers

section Semicontinuity

variable {X F : Type*} [PseudoMetricSpace X] [ENorm F]

/-- Representation of strict superlevel sets of `nontangentialMaximalFunction β u` as unions of
open balls `ball p.1 (β * p.2)` over upper half-space points with `lam < ‖u p‖ₑ`. -/
theorem setOf_lt_nontangentialMaximalFunction_eq (β : ℝ) (u : X × ℝ → F) (lam : ℝ≥0∞) :
    {x : X | lam < nontangentialMaximalFunction β u x} =
      ⋃ p ∈ {q : X × ℝ | 0 < q.2 ∧ lam < ‖u q‖ₑ}, ball p.1 (β * p.2) := by
  ext x
  simp only [mem_ofPred_eq, lt_nontangentialMaximalFunction_iff, mem_nontangentialCone_iff,
    mem_iUnion, mem_ball, exists_prop]
  refine ⟨fun ⟨p, ⟨hp, hdist⟩, hlam⟩ ↦ ⟨p, ⟨hp, hlam⟩, by simpa [dist_comm] using hdist⟩,
    fun ⟨p, ⟨hp, hlam⟩, hdist⟩ ↦ ⟨p, ⟨hp, by simpa [dist_comm] using hdist⟩, hlam⟩⟩

/-- Every strict superlevel set `{x | lam < nontangentialMaximalFunction β u x}` is open in `X`. -/
theorem isOpen_setOf_lt_nontangentialMaximalFunction (β : ℝ) (u : X × ℝ → F) (lam : ℝ≥0∞) :
    IsOpen {x : X | lam < nontangentialMaximalFunction β u x} := by
  rw [setOf_lt_nontangentialMaximalFunction_eq]
  exact isOpen_biUnion fun _ _ ↦ isOpen_ball

/-- Lower semicontinuity of `nontangentialMaximalFunction β u` on any pseudometric space `X`
(requiring no measurability or continuity assumptions on `u`). -/
theorem lowerSemicontinuous_nontangentialMaximalFunction (β : ℝ) (u : X × ℝ → F) :
    LowerSemicontinuous (nontangentialMaximalFunction β u) :=
  lowerSemicontinuous_iff_isOpen_preimage.mpr fun lam ↦
    isOpen_setOf_lt_nontangentialMaximalFunction β u lam

/-- Borel measurability of `nontangentialMaximalFunction β u` whenever open sets in `X` are
measurable. -/
@[fun_prop]
theorem measurable_nontangentialMaximalFunction [MeasurableSpace X] [OpensMeasurableSpace X]
    (β : ℝ) (u : X × ℝ → F) :
    Measurable (nontangentialMaximalFunction β u) :=
  (lowerSemicontinuous_nontangentialMaximalFunction β u).measurable

end Semicontinuity

section ApertureComparability

variable {X F : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm F] {D : ℝ≥0} {μ : Measure X}

/-- Explicit doubling constant `D ^ (2 * (⌊log₂ ⌊(2 * β + 3 * α) / α⌋₊⌋ + 1))` controlling the
measure of superlevel sets of `N_β u` in terms of `N_α u` on a doubling space with constant `D`. -/
noncomputable def apertureConst (D : ℝ≥0) (α β : ℝ) : ℝ≥0 :=
  D ^ (2 * (Nat.log 2 ⌊(2 * β + 3 * α) / α⌋₊ + 1))

/-- Definitional unfolding of `MeasureTheory.apertureConst`. -/
theorem apertureConst_def (D : ℝ≥0) (α β : ℝ) :
    apertureConst D α β = D ^ (2 * (Nat.log 2 ⌊(2 * β + 3 * α) / α⌋₊ + 1)) :=
  rfl

/-- Quantitative Vitali aperture comparability in measure: on a separable opens-measurable space
with `IsDoublingMeasureWith D μ`, for all `0 < α` and `β : ℝ`,
`μ {x | lam < N_β u x} ≤ apertureConst D α β * μ {x | lam < N_α u x}`. -/
theorem IsDoublingMeasureWith.measure_lt_nontangentialMaximalFunction_le
    (hD : IsDoublingMeasureWith D μ) {α β : ℝ} (hα : 0 < α)
    (u : X × ℝ → F) (lam : ℝ≥0∞) :
    μ {x : X | lam < nontangentialMaximalFunction β u x} ≤
      apertureConst D α β * μ {x : X | lam < nontangentialMaximalFunction α u x} := by
  rcases le_or_gt β 0 with hβ0 | hβ
  · have hempty : {x : X | lam < nontangentialMaximalFunction β u x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, lt_nontangentialMaximalFunction_iff, mem_nontangentialCone_iff,
        mem_empty_iff_false, iff_false, not_exists, not_and]
      intro p ⟨hp, hdist⟩ _
      exact absurd (dist_nonneg.trans_lt hdist)
        (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hβ0 hp.le))
    simp [hempty]
  · let k : ℕ := Nat.log 2 ⌊(2 * β + 3 * α) / α⌋₊ + 1
    have h2k : 2 * β + 3 * α ≤ (2 : ℝ) ^ k * α := by
      have hq_lt : (2 * β + 3 * α) / α < (2 : ℝ) ^ k :=
        (Nat.lt_floor_add_one _).trans_le
          (by exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two ⌊(2 * β + 3 * α) / α⌋₊)
      exact ((div_lt_iff₀ hα).mp hq_lt).le
    let I : ℕ → Set (X × ℝ) := fun N ↦ {p : X × ℝ | p.2 ∈ Ioc 0 (N : ℝ) ∧ lam < ‖u p‖ₑ}
    let S : ℕ → Set X := fun N ↦ ⋃ p ∈ I N, ball p.1 (β * p.2)
    have hcov : {x : X | lam < nontangentialMaximalFunction β u x} = ⋃ N : ℕ, S N := by
      ext x
      simp only [mem_ofPred_eq, lt_nontangentialMaximalFunction_iff, mem_nontangentialCone_iff,
        S, mem_iUnion, I, mem_Ioc, mem_ball]
      refine ⟨fun ⟨p, ⟨hp2, hdist⟩, hlam⟩ ↦ ?_, fun ⟨N, p, ⟨⟨hp2, _⟩, hlam⟩, hdist⟩ ↦
        ⟨p, ⟨hp2, by simpa [dist_comm] using hdist⟩, hlam⟩⟩
      obtain ⟨N, hN⟩ := exists_nat_ge p.2
      exact ⟨N, p, ⟨⟨hp2, hN⟩, hlam⟩, by simpa [dist_comm] using hdist⟩
    have hmono : Monotone S := fun _ _ hle _ hx ↦ by
      rcases mem_iUnion₂.mp hx with ⟨p, ⟨⟨hp0, hpN⟩, hlam⟩, hball⟩
      exact mem_iUnion₂.mpr ⟨p, ⟨⟨hp0, hpN.trans (by exact_mod_cast hle)⟩, hlam⟩, hball⟩
    rw [hcov, hmono.measure_iUnion]
    refine iSup_le fun N ↦ ?_
    obtain ⟨U, hUI, hdisj, hvit⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
      (fun p : X × ℝ ↦ ball p.1 (α * p.2)) (I N) Prod.snd 2 one_lt_two
      (fun p hp ↦ hp.1.1.le) (N : ℝ) (fun p hp ↦ hp.1.2)
      (fun p hp ↦ nonempty_ball.mpr (mul_pos hα hp.1.1))
    have hcnt : U.Countable := hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
      (fun p hp ↦ nonempty_ball.mpr (mul_pos hα (hUI hp).1.1))
    have : Countable U := hcnt.to_subtype
    have hSN_sub : S N ⊆ ⋃ b ∈ U, ball b.1 ((2 : ℝ) ^ k * (α * b.2)) := fun x hx ↦ by
      rcases mem_iUnion₂.mp hx with ⟨a, haI, hxa⟩
      obtain ⟨b, hbU, ⟨z, hza, hzb⟩, ha2⟩ := hvit a haI
      have hb2_pos : 0 < b.2 := (hUI hbU).1.1
      refine mem_iUnion₂.mpr ⟨b, hbU, mem_ball.mpr ?_⟩
      have h1 : dist x a.1 < β * a.2 := mem_ball.mp hxa
      have h2 : dist z a.1 < α * a.2 := mem_ball.mp hza
      have h3 : dist z b.1 < α * b.2 := mem_ball.mp hzb
      have hba : (β + α) * a.2 ≤ (β + α) * (2 * b.2) :=
        mul_le_mul_of_nonneg_left ha2 (by positivity)
      calc dist x b.1
        _ ≤ dist x a.1 + dist a.1 z + dist z b.1 := dist_triangle4 x a.1 z b.1
        _ < β * a.2 + α * a.2 + α * b.2 := by rw [dist_comm a.1 z]; linarith
        _ ≤ (2 * β + 3 * α) * b.2 := by linarith
        _ ≤ ((2 : ℝ) ^ k * α) * b.2 := mul_le_mul_of_nonneg_right h2k hb2_pos.le
        _ = (2 : ℝ) ^ k * (α * b.2) := mul_assoc _ _ _
    have hU_sub : (⋃ b ∈ U, ball b.1 (α * b.2)) ⊆
        {x : X | lam < nontangentialMaximalFunction α u x} := fun x hx ↦ by
      rcases mem_iUnion₂.mp hx with ⟨b, hbU, hxb⟩
      have hbI := hUI hbU
      exact lt_nontangentialMaximalFunction_iff.mpr
        ⟨b, ⟨hbI.1.1, by simpa [dist_comm] using mem_ball.mp hxb⟩, hbI.2⟩
    calc μ (S N)
      _ ≤ ∑' b : U, μ (ball (b : X × ℝ).1 ((2 : ℝ) ^ k * (α * (b : X × ℝ).2))) :=
        (measure_mono hSN_sub).trans (measure_biUnion_le μ hcnt _)
      _ ≤ ∑' b : U, ((apertureConst D α β : ℝ≥0) : ℝ≥0∞) *
            μ (ball (b : X × ℝ).1 (α * (b : X × ℝ).2)) :=
        _root_.tsum_le_tsum fun b ↦ by
          simpa [apertureConst_def, k, ENNReal.coe_pow] using
            measure_ball_two_pow_mul_le hD k (b : X × ℝ).1 (mul_pos hα (hUI b.property).1.1)
      _ = (apertureConst D α β : ℝ≥0∞) * ∑' b : U, μ (ball (b : X × ℝ).1 (α * (b : X × ℝ).2)) :=
        ENNReal.tsum_mul_left
      _ = (apertureConst D α β : ℝ≥0∞) * μ (⋃ b ∈ U, ball b.1 (α * b.2)) := by
        rw [measure_biUnion hcnt hdisj (fun _ _ ↦ measurableSet_ball)]
      _ ≤ (apertureConst D α β : ℝ≥0∞) * μ {x : X | lam < nontangentialMaximalFunction α u x} :=
        mul_le_mul_right (measure_mono hU_sub) _

/-- Existential formulation of superlevel-set aperture comparability on doubling spaces (`0 < α`),
with a strictly positive constant `K : ℝ≥0` independent of `u` and `lam` (valid for all `β : ℝ`, in
particular `0 < α ≤ β`). -/
theorem exists_measure_lt_nontangentialMaximalFunction_le
    (hD : IsDoublingMeasureWith D μ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ (u : X × ℝ → F) (lam : ℝ≥0∞),
      μ {x : X | lam < nontangentialMaximalFunction β u x} ≤
        K * μ {x : X | lam < nontangentialMaximalFunction α u x} :=
  ⟨max (apertureConst D α β) 1, lt_max_of_lt_right zero_lt_one, fun u lam ↦
    (hD.measure_lt_nontangentialMaximalFunction_le hα u lam).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_left _ _)) _)⟩

/-- Quantitative aperture comparability in $L^p$ (`0 < p < ∞`) lower Lebesgue integral form on a
separable opens-measurable doubling space. -/
theorem IsDoublingMeasureWith.lintegral_rpow_nontangentialMaximalFunction_le
    (hD : IsDoublingMeasureWith D μ) {α β p : ℝ} (hα : 0 < α) (hp : 0 < p) (u : X × ℝ → F) :
    ∫⁻ x, nontangentialMaximalFunction β u x ^ p ∂μ ≤
      apertureConst D α β * ∫⁻ x, nontangentialMaximalFunction α u x ^ p ∂μ :=
  lintegral_rpow_le_of_measure_lt_le
    (measurable_nontangentialMaximalFunction β u).aemeasurable
    (measurable_nontangentialMaximalFunction α u).aemeasurable
    (hD.measure_lt_nontangentialMaximalFunction_le hα u) hp

/-- Existential $L^p$ (`0 < p < ∞`) lower Lebesgue integral aperture comparability on doubling
spaces (`0 < α`, valid for all `β : ℝ`). -/
theorem exists_lintegral_rpow_nontangentialMaximalFunction_le
    (hD : IsDoublingMeasureWith D μ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ {p : ℝ}, 0 < p → ∀ (u : X × ℝ → F),
      ∫⁻ x, nontangentialMaximalFunction β u x ^ p ∂μ ≤
        K * ∫⁻ x, nontangentialMaximalFunction α u x ^ p ∂μ :=
  ⟨max (apertureConst D α β) 1, lt_max_of_lt_right zero_lt_one, fun hp u ↦
    (hD.lintegral_rpow_nontangentialMaximalFunction_le hα hp u).trans
      (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_left _ _)) _)⟩

/-- Quantitative `eLpNorm` aperture comparability (`0 < p < ∞`) on a separable opens-measurable
doubling space:
`eLpNorm (N_β u) p μ ≤ (apertureConst D α β) ^ (1 / p.toReal) * eLpNorm (N_α u) p μ`.
-/
theorem IsDoublingMeasureWith.eLpNorm_nontangentialMaximalFunction_le
    (hD : IsDoublingMeasureWith D μ) {α β : ℝ} (hα : 0 < α) {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) (u : X × ℝ → F) :
    eLpNorm (nontangentialMaximalFunction β u) p μ ≤
      (apertureConst D α β : ℝ≥0∞) ^ (1 / p.toReal) *
        eLpNorm (nontangentialMaximalFunction α u) p μ := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top
      (measurable_nontangentialMaximalFunction β u).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top
      (measurable_nontangentialMaximalFunction α u).aestronglyMeasurable]
  simp only [eNorm_eq_self]
  calc (∫⁻ x, nontangentialMaximalFunction β u x ^ p.toReal ∂μ) ^ (1 / p.toReal)
    _ ≤ ((apertureConst D α β : ℝ≥0∞) *
          ∫⁻ x, nontangentialMaximalFunction α u x ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
      ENNReal.rpow_le_rpow
        (hD.lintegral_rpow_nontangentialMaximalFunction_le hα hpr u) (by positivity)
    _ = (apertureConst D α β : ℝ≥0∞) ^ (1 / p.toReal) *
          (∫⁻ x, nontangentialMaximalFunction α u x ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)

/-- Existential `eLpNorm` aperture comparability (`0 < p < ∞`, `0 < α`, valid for all `β : ℝ`) with
constant `K ^ (1 / p.toReal)` where `0 < K`. -/
theorem exists_eLpNorm_nontangentialMaximalFunction_le
    (hD : IsDoublingMeasureWith D μ) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ K : ℝ≥0, 0 < K ∧ ∀ {p : ℝ≥0∞}, p ≠ 0 → p ≠ ∞ → ∀ (u : X × ℝ → F),
      eLpNorm (nontangentialMaximalFunction β u) p μ ≤
        (K : ℝ≥0∞) ^ (1 / p.toReal) * eLpNorm (nontangentialMaximalFunction α u) p μ := by
  refine ⟨max (apertureConst D α β) 1, lt_max_of_lt_right zero_lt_one,
    fun {p} hp₀ hp_top u ↦ ?_⟩
  have hpr : 0 < 1 / p.toReal := div_pos zero_lt_one (ENNReal.toReal_pos hp₀ hp_top)
  exact (hD.eLpNorm_nontangentialMaximalFunction_le hα hp₀ hp_top u).trans
    (mul_le_mul_left (ENNReal.rpow_le_rpow
      (ENNReal.coe_le_coe.mpr (le_max_left _ _)) hpr.le) _)

end ApertureComparability

/-! ### 4. Level-Set Balayage and Carleson's $L^p$ Embedding (`thm:ha-carleson-embedding`) -/

section CarlesonEmbedding

variable {X F : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [ENorm F]
  {D C : ℝ≥0} {μ : Measure X} {ν : Measure (X × ℝ)}

/-- **Level-set tent balayage inequality**: if `IsDoublingMeasureWith D μ` and
`IsCarlesonMeasureWith C μ ν`, then for every map `u : X × ℝ → F` and threshold `lam : ℝ≥0∞`,
`ν {p | lam < ‖u p‖ₑ} ≤ C * D ^ 6 * μ {x | lam < nontangentialMaximalFunction 1 u x}`. -/
theorem measure_lt_le_mul_measure_lt_nontangentialMaximalFunction_one
    (hD : IsDoublingMeasureWith D μ) (hν : IsCarlesonMeasureWith C μ ν)
    (u : X × ℝ → F) (lam : ℝ≥0∞) :
    ν {p : X × ℝ | lam < ‖u p‖ₑ} ≤
      C * (D : ℝ≥0∞) ^ 6 * μ {x : X | lam < nontangentialMaximalFunction 1 u x} := by
  let I : ℕ → Set (X × ℝ) := fun N ↦ {p : X × ℝ | p.2 ∈ Ioc 0 (N : ℝ) ∧ lam < ‖u p‖ₑ}
  have hsub_tot : {p : X × ℝ | lam < ‖u p‖ₑ} ⊆ (Set.univ ×ˢ Iic (0 : ℝ)) ∪ ⋃ N : ℕ, I N := by
    intro p hp
    simp only [mem_ofPred_eq] at hp
    rcases le_or_gt p.2 0 with hp0 | hp0
    · exact Or.inl ⟨mem_univ _, hp0⟩
    · obtain ⟨N, hN⟩ := exists_nat_ge p.2
      exact Or.inr (mem_iUnion.mpr ⟨N, ⟨hp0, hN⟩, hp⟩)
  have hmono : Monotone I := fun _ _ hle _ ⟨⟨hp0, hpN⟩, hlam⟩ ↦
    ⟨⟨hp0, hpN.trans (by exact_mod_cast hle)⟩, hlam⟩
  have hred : ν {p : X × ℝ | lam < ‖u p‖ₑ} ≤ ⨆ N : ℕ, ν (I N) := by
    calc ν {p : X × ℝ | lam < ‖u p‖ₑ}
      _ ≤ ν ((Set.univ ×ˢ Iic (0 : ℝ)) ∪ ⋃ N : ℕ, I N) := measure_mono hsub_tot
      _ ≤ ν (Set.univ ×ˢ Iic (0 : ℝ)) + ν (⋃ N : ℕ, I N) := measure_union_le _ _
      _ = ⨆ N : ℕ, ν (I N) := by rw [hν.1, zero_add, hmono.measure_iUnion]
  refine hred.trans (iSup_le fun N ↦ ?_)
  obtain ⟨U, hUI, hdisj, hvit⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun p : X × ℝ ↦ ball p.1 p.2) (I N) Prod.snd 2 one_lt_two
    (fun p hp ↦ hp.1.1.le) (N : ℝ) (fun p hp ↦ hp.1.2)
    (fun p hp ↦ nonempty_ball.mpr hp.1.1)
  have hcnt : U.Countable := hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
    (fun p hp ↦ nonempty_ball.mpr (hUI hp).1.1)
  have : Countable U := hcnt.to_subtype
  have hIN_sub : I N ⊆ ⋃ b ∈ U, carlesonTent b.1 (8 * b.2) := fun a haI ↦ by
    obtain ⟨b, hbU, ⟨z, hza, hzb⟩, ha2⟩ := hvit a haI
    have ha0 : 0 < a.2 := haI.1.1
    have hb0 : 0 < b.2 := (hUI hbU).1.1
    refine mem_iUnion₂.mpr ⟨b, hbU, mem_carlesonTent_iff.mpr ⟨?_, ha0, by linarith⟩⟩
    have h1 : dist z a.1 < a.2 := mem_ball.mp hza
    have h2 : dist z b.1 < b.2 := mem_ball.mp hzb
    calc dist a.1 b.1
      _ ≤ dist a.1 z + dist z b.1 := dist_triangle a.1 z b.1
      _ < a.2 + b.2 := by rw [dist_comm a.1 z]; linarith
      _ ≤ 8 * b.2 := by linarith
  have hU_sub : (⋃ b ∈ U, ball b.1 b.2) ⊆
      {x : X | lam < nontangentialMaximalFunction 1 u x} := fun x hx ↦ by
    rcases mem_iUnion₂.mp hx with ⟨b, hbU, hxb⟩
    have hbI := hUI hbU
    exact lt_nontangentialMaximalFunction_iff.mpr
      ⟨b, ⟨hbI.1.1, by simpa [dist_comm] using mem_ball.mp hxb⟩, hbI.2⟩
  calc ν (I N)
    _ ≤ ∑' b : U, ν (carlesonTent (b : X × ℝ).1 (8 * (b : X × ℝ).2)) :=
      (measure_mono hIN_sub).trans (measure_biUnion_le ν hcnt _)
    _ ≤ ∑' b : U, (C * (D : ℝ≥0∞) ^ 6) * μ (ball (b : X × ℝ).1 (b : X × ℝ).2) :=
      _root_.tsum_le_tsum fun b ↦ by
        have hb0 : 0 < (b : X × ℝ).2 := (hUI b.property).1.1
        calc ν (carlesonTent (b : X × ℝ).1 (8 * (b : X × ℝ).2))
          _ ≤ C * μ (ball (b : X × ℝ).1 (8 * (b : X × ℝ).2)) := hν.2 (b : X × ℝ).1 (by positivity)
          _ = C * μ (ball (b : X × ℝ).1 ((2 : ℝ) ^ 3 * (b : X × ℝ).2)) := by norm_num
          _ ≤ C * ((D : ℝ≥0∞) ^ (2 * 3) * μ (ball (b : X × ℝ).1 (b : X × ℝ).2)) :=
            mul_le_mul_right (measure_ball_two_pow_mul_le hD 3 (b : X × ℝ).1 hb0) _
          _ = (C * (D : ℝ≥0∞) ^ 6) * μ (ball (b : X × ℝ).1 (b : X × ℝ).2) := by rw [← mul_assoc]
    _ = (C * (D : ℝ≥0∞) ^ 6) * ∑' b : U, μ (ball (b : X × ℝ).1 (b : X × ℝ).2) :=
      ENNReal.tsum_mul_left
    _ = (C * (D : ℝ≥0∞) ^ 6) * μ (⋃ b ∈ U, ball b.1 b.2) := by
      rw [measure_biUnion hcnt hdisj (fun _ _ ↦ measurableSet_ball)]
    _ ≤ C * (D : ℝ≥0∞) ^ 6 * μ {x : X | lam < nontangentialMaximalFunction 1 u x} :=
      mul_le_mul_right (measure_mono hU_sub) _

/-- **Carleson's $L^p$ embedding inequality at unit aperture** (`β = 1`, `0 < p < ∞`):
`∫⁻ p, ‖u p‖ₑ ^ p ∂ν ≤ C * D ^ 6 * ∫⁻ x, nontangentialMaximalFunction 1 u x ^ p ∂μ`. -/
theorem lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction_one
    (hD : IsDoublingMeasureWith D μ) (hν : IsCarlesonMeasureWith C μ ν)
    {u : X × ℝ → F} (hu : AEMeasurable (fun p ↦ ‖u p‖ₑ) ν) {p : ℝ} (hp : 0 < p) :
    ∫⁻ q, ‖u q‖ₑ ^ p ∂ν ≤
      C * (D : ℝ≥0∞) ^ 6 * ∫⁻ x, nontangentialMaximalFunction 1 u x ^ p ∂μ := by
  have hlev : ∀ lam : ℝ≥0∞,
      ν {q | lam < ‖u q‖ₑ} ≤ ((C * D ^ 6 : ℝ≥0) : ℝ≥0∞) *
        μ {x | lam < nontangentialMaximalFunction 1 u x} := fun lam ↦ by
    simpa [ENNReal.coe_mul, ENNReal.coe_pow] using
      measure_lt_le_mul_measure_lt_nontangentialMaximalFunction_one hD hν u lam
  simpa [ENNReal.coe_mul, ENNReal.coe_pow] using
    lintegral_rpow_le_of_measure_lt_le hu
      (measurable_nontangentialMaximalFunction 1 u).aemeasurable hlev hp

/-- Explicit aperture factor `M_{D, β} : ℝ≥0` in Carleson's $L^p$ embedding theorem: equals `D ^ 6`
for `1 ≤ β` and `D ^ 6 * apertureConst D β 1` for `β < 1`. -/
noncomputable def carlesonApertureFactor (D : ℝ≥0) (β : ℝ) : ℝ≥0 :=
  if 1 ≤ β then D ^ 6 else D ^ 6 * apertureConst D β 1

/-- Definitional unfolding of `MeasureTheory.carlesonApertureFactor`. -/
theorem carlesonApertureFactor_def (D : ℝ≥0) (β : ℝ) :
    carlesonApertureFactor D β = if 1 ≤ β then D ^ 6 else D ^ 6 * apertureConst D β 1 :=
  rfl

@[simp]
theorem carlesonApertureFactor_one (D : ℝ≥0) :
    carlesonApertureFactor D 1 = D ^ 6 := by
  simp [carlesonApertureFactor_def]

/-- **Carleson's $L^p$ embedding inequality at general aperture** (`0 < β`, `0 < p < ∞`) with
explicit constant `C * carlesonApertureFactor D β`. -/
theorem lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction
    (hD : IsDoublingMeasureWith D μ) (hν : IsCarlesonMeasureWith C μ ν)
    {β : ℝ} (hβ : 0 < β) {u : X × ℝ → F} (hu : AEMeasurable (fun q ↦ ‖u q‖ₑ) ν)
    {p : ℝ} (hp : 0 < p) :
    ∫⁻ q, ‖u q‖ₑ ^ p ∂ν ≤
      C * (carlesonApertureFactor D β : ℝ≥0∞) *
        ∫⁻ x, nontangentialMaximalFunction β u x ^ p ∂μ := by
  rw [carlesonApertureFactor_def]
  split_ifs with h1β
  · rw [ENNReal.coe_pow]
    refine (lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction_one hD hν hu hp).trans ?_
    exact mul_le_mul_right (lintegral_mono fun x ↦
      ENNReal.rpow_le_rpow (nontangentialMaximalFunction_mono_aperture h1β u x) hp.le) _
  · rw [ENNReal.coe_mul, ENNReal.coe_pow]
    calc ∫⁻ q, ‖u q‖ₑ ^ p ∂ν
      _ ≤ C * (D : ℝ≥0∞) ^ 6 * ∫⁻ x, nontangentialMaximalFunction 1 u x ^ p ∂μ :=
        lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction_one hD hν hu hp
      _ ≤ C * (D : ℝ≥0∞) ^ 6 *
            ((apertureConst D β 1 : ℝ≥0∞) * ∫⁻ x, nontangentialMaximalFunction β u x ^ p ∂μ) :=
        mul_le_mul_right (hD.lintegral_rpow_nontangentialMaximalFunction_le hβ hp u) _
      _ = C * ((D : ℝ≥0∞) ^ 6 * (apertureConst D β 1 : ℝ≥0∞)) *
            ∫⁻ x, nontangentialMaximalFunction β u x ^ p ∂μ := by ring

/-- Existential statement of Carleson's $L^p$ embedding inequality (`0 < β`, `0 < p < ∞`) with a
strictly positive constant `M : ℝ≥0` depending only on `D` and `β`. -/
theorem exists_lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction
    (hD : IsDoublingMeasureWith D μ) (hν : IsCarlesonMeasureWith C μ ν)
    {β : ℝ} (hβ : 0 < β) :
    ∃ M : ℝ≥0, 0 < M ∧ ∀ {p : ℝ}, 0 < p → ∀ {u : X × ℝ → F},
      AEMeasurable (fun q ↦ ‖u q‖ₑ) ν →
        ∫⁻ q, ‖u q‖ₑ ^ p ∂ν ≤
          C * (M : ℝ≥0∞) * ∫⁻ x, nontangentialMaximalFunction β u x ^ p ∂μ := by
  refine ⟨max (carlesonApertureFactor D β) 1, lt_max_of_lt_right zero_lt_one,
    fun {p} hp {u} hu ↦ ?_⟩
  exact (lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction hD hν hβ hu hp).trans
    (mul_le_mul_left (mul_le_mul_right (ENNReal.coe_le_coe.mpr (le_max_left _ _)) _) _)

end CarlesonEmbedding

section BallAverageCorollary

variable {X F F' : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [ENorm F] [ENorm F']

/-- Pointwise control of `nontangentialMaximalFunction 1 u` by the uncentered Hardy–Littlewood
maximal function `TauCeti.uncenteredMaximalFunction μ f` whenever `u` is majorized on the open upper
half-space by ball averages `‖u (y, t)‖ₑ ≤ A * ⨍⁻ z in ball y t, ‖f z‖ₑ ∂μ`. -/
theorem nontangentialMaximalFunction_one_le_mul_uncenteredMaximalFunction
    {μ : Measure X} {u : X × ℝ → F} {f : X → F'} {A : ℝ≥0∞}
    (hmaj : ∀ (y : X) {t : ℝ}, 0 < t → ‖u (y, t)‖ₑ ≤ A * ⨍⁻ z in ball y t, ‖f z‖ₑ ∂μ) (x : X) :
    nontangentialMaximalFunction 1 u x ≤ A * TauCeti.uncenteredMaximalFunction μ f x := by
  refine nontangentialMaximalFunction_le fun p hp ↦ ?_
  rw [mem_nontangentialCone_iff, one_mul, dist_comm] at hp
  exact (hmaj p.1 hp.1).trans
    (mul_le_mul_right (TauCeti.setLAverage_le_uncenteredMaximalFunction μ f hp.2) A)

/-- **Ball-average / Poisson-majorized Carleson $L^p$ embedding inequality** (`1 < p < ∞`): if
`IsDoublingMeasureWith D μ`, `IsCarlesonMeasureWith C μ ν`, and `‖u (y, t)‖ₑ ≤ A * ⨍_{B(y, t)} ‖f‖ₑ`
for all `y : X` and `0 < t`, then
`∫⁻ q, ‖u q‖ₑ ^ p ∂ν ≤ C * A ^ p * (p * 2 ^ p / (p - 1)) * D ^ 12 * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ`. -/
theorem lintegral_rpow_le_carleson_mul_lintegral_rpow
    [TopologicalSpace.SeparableSpace X] [OpensMeasurableSpace X]
    {D C : ℝ≥0} {μ : Measure X} {ν : Measure (X × ℝ)}
    (hD : IsDoublingMeasureWith D μ) (hν : IsCarlesonMeasureWith C μ ν)
    {u : X × ℝ → F} (hu : AEMeasurable (fun q ↦ ‖u q‖ₑ) ν)
    {f : X → F'} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) μ) {A : ℝ≥0∞}
    (hmaj : ∀ (y : X) {t : ℝ}, 0 < t → ‖u (y, t)‖ₑ ≤ A * ⨍⁻ z in ball y t, ‖f z‖ₑ ∂μ)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ q, ‖u q‖ₑ ^ p ∂ν ≤
      C * A ^ p * ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (D : ℝ≥0∞) ^ 12 *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hM : ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂μ ≤
      ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (D : ℝ≥0∞) ^ 6 * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    rw [← TauCeti.uncenteredMaximalFunction_enorm μ f]
    exact hD.lintegral_rpow_uncenteredMaximalFunction_ennreal_le hf hp
  calc ∫⁻ q, ‖u q‖ₑ ^ p ∂ν
    _ ≤ C * (D : ℝ≥0∞) ^ 6 * ∫⁻ x, nontangentialMaximalFunction 1 u x ^ p ∂μ :=
      lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction_one hD hν hu hp0
    _ ≤ C * (D : ℝ≥0∞) ^ 6 *
          ∫⁻ x, (A * TauCeti.uncenteredMaximalFunction μ f x) ^ p ∂μ :=
      mul_le_mul_right (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
        (nontangentialMaximalFunction_one_le_mul_uncenteredMaximalFunction hmaj x) hp0.le) _
    _ = C * (D : ℝ≥0∞) ^ 6 *
          (A ^ p * ∫⁻ x, TauCeti.uncenteredMaximalFunction μ f x ^ p ∂μ) := by
      have hrpow : (fun x ↦ (A * TauCeti.uncenteredMaximalFunction μ f x) ^ p) =
          fun x ↦ A ^ p * TauCeti.uncenteredMaximalFunction μ f x ^ p := by
        ext x
        exact ENNReal.mul_rpow_of_nonneg A _ hp0.le
      rw [hrpow, lintegral_const_mul _
        ((TauCeti.measurable_uncenteredMaximalFunction μ f).pow_const p)]
    _ ≤ C * (D : ℝ≥0∞) ^ 6 *
          (A ^ p * (ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (D : ℝ≥0∞) ^ 6 *
            ∫⁻ x, ‖f x‖ₑ ^ p ∂μ)) :=
      mul_le_mul_right (mul_le_mul_right hM _) _
    _ = C * A ^ p * ENNReal.ofReal (p * 2 ^ p / (p - 1)) * (D : ℝ≥0∞) ^ 12 *
          ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by ring

end BallAverageCorollary

/-! ### 5. Nontrivial Positive and Negative Witnesses on `(ℝ, volume)` -/

section Witnesses

/-- One-dimensional Lebesgue measure pushed forward onto the horizontal line `ℝ × {h}` in `ℝ × ℝ`.
-/
noncomputable def horizontalSliceMeasure (h : ℝ) : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).map (fun x : ℝ ↦ (x, h))

/-- Definitional unfolding of `MeasureTheory.horizontalSliceMeasure`. -/
theorem horizontalSliceMeasure_def (h : ℝ) :
    horizontalSliceMeasure h = (volume : Measure ℝ).map (fun x : ℝ ↦ (x, h)) :=
  rfl

/-- For every height `0 < h`, `horizontalSliceMeasure h` is a Carleson measure on `ℝ × ℝ` with
constant `1` relative to `volume : Measure ℝ`. -/
theorem isCarlesonMeasureWith_horizontalSliceMeasure {h : ℝ} (hh : 0 < h) :
    IsCarlesonMeasureWith 1 (volume : Measure ℝ) (horizontalSliceMeasure h) := by
  have hm : Measurable (fun x : ℝ ↦ (x, h)) := measurable_id.prodMk measurable_const
  refine ⟨?_, fun c r _ ↦ ?_⟩
  · rw [horizontalSliceMeasure_def, Measure.map_apply hm
      (MeasurableSet.univ.prod measurableSet_Iic)]
    have hpre : (fun x : ℝ ↦ (x, h)) ⁻¹' (Set.univ ×ˢ Iic 0) = ∅ := by
      ext x; simp [hh.not_ge]
    simp [hpre]
  · rw [horizontalSliceMeasure_def, carlesonTent_def, Measure.map_apply hm
      (isOpen_ball.measurableSet.prod measurableSet_Ioo), ENNReal.coe_one, one_mul]
    exact measure_mono fun _ hx ↦ hx.1

/-- For every height `0 < h`, `horizontalSliceMeasure h` is a Carleson measure relative to
`volume : Measure ℝ`. -/
theorem isCarlesonMeasure_horizontalSliceMeasure {h : ℝ} (hh : 0 < h) :
    IsCarlesonMeasure (volume : Measure ℝ) (horizontalSliceMeasure h) :=
  (isCarlesonMeasureWith_horizontalSliceMeasure hh).isCarlesonMeasure

/-- Exact Carleson constant computation: `carlesonConst volume (horizontalSliceMeasure h) = 1` for
every `0 < h`. -/
theorem carlesonConst_horizontalSliceMeasure {h : ℝ} (hh : 0 < h) :
    carlesonConst (volume : Measure ℝ) (horizontalSliceMeasure h) = 1 := by
  have hm : Measurable (fun x : ℝ ↦ (x, h)) := measurable_id.prodMk measurable_const
  refine le_antisymm ?_ (le_sInf fun K hK ↦ ?_)
  · exact (isCarlesonMeasureWith_horizontalSliceMeasure hh).carlesonConst_le
  · have hstep := hK 0 (add_pos hh zero_lt_one)
    have hpre : (fun x : ℝ ↦ (x, h)) ⁻¹' carlesonTent 0 (h + 1) = ball (0 : ℝ) (h + 1) := by
      ext x; simp [carlesonTent_def, hh]
    rw [horizontalSliceMeasure_def, Measure.map_apply hm (measurableSet_carlesonTent 0 (h + 1)),
      hpre] at hstep
    have hball_pos : (volume : Measure ℝ) (ball 0 (h + 1)) ≠ 0 := by
      rw [Real.volume_ball]; positivity
    have hball_top : (volume : Measure ℝ) (ball 0 (h + 1)) ≠ ∞ := by
      rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
    exact (ENNReal.mul_le_mul_iff_left hball_pos hball_top).mp (by simpa using hstep)

/-- For every `h : ℝ`, `horizontalSliceMeasure h` is a nonzero measure on `ℝ × ℝ`. -/
theorem horizontalSliceMeasure_ne_zero (h : ℝ) :
    horizontalSliceMeasure h ≠ 0 := by
  intro hzero
  have hm : Measurable (fun x : ℝ ↦ (x, h)) := measurable_id.prodMk measurable_const
  have happ := congrArg (fun ν : Measure (ℝ × ℝ) ↦ ν (Ioo 0 1 ×ˢ Set.univ)) hzero
  rw [horizontalSliceMeasure_def, Measure.map_apply hm
    (measurableSet_Ioo.prod MeasurableSet.univ)] at happ
  have hpre : (fun x : ℝ ↦ (x, h)) ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Set.univ) = Ioo 0 1 := by
    ext x; simp
  rw [hpre, Real.volume_Ioo] at happ
  norm_num at happ

/-- Nontrivial positive witness: there exists a nonzero Borel measure `ν` on `ℝ × ℝ` that is a
Carleson measure relative to `volume : Measure ℝ`. -/
theorem exists_isCarlesonMeasure_real :
    ∃ ν : Measure (ℝ × ℝ), ν ≠ 0 ∧ IsCarlesonMeasure (volume : Measure ℝ) ν :=
  ⟨horizontalSliceMeasure 1, horizontalSliceMeasure_ne_zero 1,
    isCarlesonMeasure_horizontalSliceMeasure zero_lt_one⟩

/-- Two-dimensional Lebesgue measure restricted to the upper half-plane `ℝ × (0, ∞)` fails
`IsCarlesonMeasureWith C volume` for every constant `C : ℝ≥0`, since `ν (T(0, r)) = 2 r ^ 2` grows
quadratically in `r` whereas `volume (B(0, r)) = 2 r` grows linearly. -/
theorem not_isCarlesonMeasureWith_upperHalfPlane (C : ℝ≥0) :
    ¬ IsCarlesonMeasureWith C (volume : Measure ℝ)
      ((volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ Ioi (0 : ℝ))) := by
  rintro ⟨_, hC⟩
  let r : ℝ := (C : ℝ) + 1
  have hr : 0 < r := by positivity
  have hstep := hC 0 hr
  have hsub : carlesonTent (0 : ℝ) r ⊆ Set.univ ×ˢ Ioi (0 : ℝ) :=
    fun _ hp ↦ ⟨mem_univ _, (mem_carlesonTent_iff.mp hp).2.1⟩
  have hmeas_tent : MeasurableSet (carlesonTent (0 : ℝ) r) := measurableSet_carlesonTent 0 r
  rw [Measure.restrict_apply hmeas_tent, inter_eq_left.mpr hsub, carlesonTent_def,
    show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) from rfl,
    Measure.prod_prod, Real.volume_ball, Real.volume_Ioo, sub_zero] at hstep
  have hball_pos : ENNReal.ofReal (2 * r) ≠ 0 := by positivity
  have hball_top : ENNReal.ofReal (2 * r) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [mul_comm (ENNReal.ofReal (2 * r)) (ENNReal.ofReal r)] at hstep
  have hr_le : ENNReal.ofReal r ≤ (C : ℝ≥0∞) :=
    (ENNReal.mul_le_mul_iff_left hball_pos hball_top).mp hstep
  rw [← ENNReal.ofReal_coe_nnreal] at hr_le
  have hr_le' : r ≤ (C : ℝ) := (ENNReal.ofReal_le_ofReal_iff C.coe_nonneg).mp hr_le
  linarith [show r = (C : ℝ) + 1 from rfl]

/-- Two-dimensional Lebesgue measure restricted to the upper half-plane `ℝ × (0, ∞)` is not a
Carleson measure relative to `volume : Measure ℝ`. -/
theorem not_isCarlesonMeasure_upperHalfPlane :
    ¬ IsCarlesonMeasure (volume : Measure ℝ)
      ((volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ Ioi (0 : ℝ))) := by
  rintro ⟨C, hC⟩
  exact not_isCarlesonMeasureWith_upperHalfPlane C hC

/-- Nontrivial negative witness: there exists a nonzero Borel measure `ν` on `ℝ × ℝ` supported in
the open upper half-plane `ℝ × (0, ∞)` that is not a Carleson measure relative to `volume`. -/
theorem exists_not_isCarlesonMeasure_real :
    ∃ ν : Measure (ℝ × ℝ), ν ≠ 0 ∧ ν (Set.univ ×ˢ Iic 0) = 0 ∧
      ¬ IsCarlesonMeasure (volume : Measure ℝ) ν := by
  let ν : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ Ioi (0 : ℝ))
  refine ⟨ν, ?_, ?_, not_isCarlesonMeasure_upperHalfPlane⟩
  · intro hzero
    have happ := congrArg (fun m : Measure (ℝ × ℝ) ↦ m (carlesonTent 0 1)) hzero
    have hsub : carlesonTent (0 : ℝ) 1 ⊆ Set.univ ×ˢ Ioi (0 : ℝ) :=
      fun _ hp ↦ ⟨mem_univ _, (mem_carlesonTent_iff.mp hp).2.1⟩
    rw [Measure.restrict_apply (measurableSet_carlesonTent 0 1), inter_eq_left.mpr hsub,
      carlesonTent_def,
      show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) from rfl,
      Measure.prod_prod, Real.volume_ball, Real.volume_Ioo] at happ
    norm_num at happ
  · rw [Measure.restrict_apply (MeasurableSet.univ.prod measurableSet_Iic)]
    have hempty : ((Set.univ : Set ℝ) ×ˢ Iic (0 : ℝ)) ∩
        ((Set.univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) = ∅ := by
      ext p; simp
    simp [hempty]

end Witnesses

end MeasureTheory

end
