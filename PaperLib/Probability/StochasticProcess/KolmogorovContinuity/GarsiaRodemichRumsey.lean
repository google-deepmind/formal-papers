module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Garsia–Rodemich–Rumsey Continuity Inequality

This module formalizes admissible Garsia–Rodemich–Rumsey gauge/modulus pairs `(Ψ, p)` on `[0, ∞)`
without any convexity assumption on `Ψ`, the extended gauge inverse `garsiaInv Ψ`, the induced
Borel–Stieltjes measure `(garsiaStieltjes p hp).measure`, and the Garsia–Rodemich–Rumsey
continuity inequality for continuous paths `φ : ℝ → E` into arbitrary seminormed additive groups
(Stroock–Varadhan 1979, Theorem 2.1.3, p. 60; Friz–Victoir 2010, Theorem A.1), together with
real Stieltjes, derivative, and power/Hölder specializations and positive/sharpness benchmarks.

## Main declarations

* `MeasureTheory.IsGarsiaGauge`, `MeasureTheory.isGarsiaGauge_def`,
  `MeasureTheory.isGarsiaGauge_iff`: admissible gauge predicate on `[0, ∞)` without convexity.
* `MeasureTheory.IsGarsiaModulus`, `MeasureTheory.isGarsiaModulus_def`,
  `MeasureTheory.isGarsiaModulus_iff`: admissible modulus predicate on `[0, ∞)`.
* `MeasureTheory.garsiaInv`, `MeasureTheory.garsiaInv_def`, `MeasureTheory.garsiaInv_of_nonpos`,
  `MeasureTheory.garsiaInv_zero`, `MeasureTheory.garsiaInv_nonneg`,
  `MeasureTheory.apply_garsiaInv`, `MeasureTheory.garsiaInv_apply`,
  `MeasureTheory.strictMonoOn_garsiaInv`, `MeasureTheory.monotone_garsiaInv`,
  `MeasureTheory.continuousOn_garsiaInv`, `MeasureTheory.continuous_garsiaInv`,
  `MeasureTheory.measurable_garsiaInv`, `MeasureTheory.le_garsiaInv_iff`,
  `MeasureTheory.garsiaInv_le_iff`: extended gauge inverse on `ℝ` and order/continuity API.
* `MeasureTheory.garsiaStieltjes`, `MeasureTheory.garsiaStieltjes_measure_Ioc`,
  `MeasureTheory.garsiaStieltjes_measure_eq_withDensity`: clamped Stieltjes function on `ℝ`,
  interval mass `p v - p u` on `[0, ∞)`, and Lebesgue density `1_{(0, ∞)} p'` when differentiable.
* `MeasureTheory.garsia_rodemich_rumsey_lintegral`,
  `MeasureTheory.garsia_rodemich_rumsey_stieltjes`,
  `MeasureTheory.garsia_rodemich_rumsey_deriv_of_lintegral`,
  `MeasureTheory.garsia_rodemich_rumsey_deriv`: Garsia–Rodemich–Rumsey continuity inequality in
  unconditional `ℝ≥0∞` Stieltjes, real Stieltjes, and derivative forms.
* `MeasureTheory.isGarsiaGauge_rpow`, `MeasureTheory.isGarsiaModulus_rpow`,
  `MeasureTheory.garsiaInv_rpow`, `MeasureTheory.garsia_rodemich_rumsey_rpow_of_lintegral`,
  `MeasureTheory.garsia_rodemich_rumsey_rpow`: power specialization `Ψ x = x ^ q`, `p u = u ^ γ`
  (`0 < γ`, `2 / γ < q`) yielding the `(γ - 2 / q)`-Hölder bound.
* `MeasureTheory.exists_continuousOn_garsia_rodemich_rumsey_rpow_witness`,
  `MeasureTheory.isGarsiaModulus_div_one_add`, `MeasureTheory.not_isGarsiaGauge_div_one_add`,
  `MeasureTheory.lintegral_garsiaInv_rpow_eq_top_of_le`,
  `MeasureTheory.exists_continuousOn_integral_sub_div_le_and_sub_eq_one`: positive vector-valued
  realization, modulus-vs-gauge separation, critical divergence (`q ≤ 2 / γ`), and subcritical
  polynomial ramp counterexample (`γ = 1`, `q = 1`).

## References

* Zhongmin Qian, Xingcheng Xu, *Lévy Area Analysis and Parameter Estimation for fOU Processes
  via Non-Geometric Rough Path Theory*, arXiv:1803.11039 (2018) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Admissible Garsia–Rodemich–Rumsey gauges and moduli -/

section GaugeAndModulus

/-- `Ψ : ℝ → ℝ` is an admissible Garsia–Rodemich–Rumsey gauge on `[0, ∞)` if `Ψ` is continuous and
strictly increasing on `[0, ∞)`, vanishes at `0`, and tends to `+∞` at `+∞` (no convexity of `Ψ`
is assumed). -/
def IsGarsiaGauge (Ψ : ℝ → ℝ) : Prop :=
  ContinuousOn Ψ (Ici 0) ∧ StrictMonoOn Ψ (Ici 0) ∧ Ψ 0 = 0 ∧ Tendsto Ψ atTop atTop

/-- Unfolded characterization of `IsGarsiaGauge`. -/
theorem isGarsiaGauge_def (Ψ : ℝ → ℝ) :
    IsGarsiaGauge Ψ =
      (ContinuousOn Ψ (Ici 0) ∧ StrictMonoOn Ψ (Ici 0) ∧ Ψ 0 = 0 ∧ Tendsto Ψ atTop atTop) := rfl

/-- Equivalence characterization of `IsGarsiaGauge`. -/
theorem isGarsiaGauge_iff {Ψ : ℝ → ℝ} :
    IsGarsiaGauge Ψ ↔
      ContinuousOn Ψ (Ici 0) ∧ StrictMonoOn Ψ (Ici 0) ∧ Ψ 0 = 0 ∧ Tendsto Ψ atTop atTop :=
  Iff.rfl

/-- `p : ℝ → ℝ` is an admissible Garsia–Rodemich–Rumsey modulus on `[0, ∞)` if `p` is continuous
and strictly increasing on `[0, ∞)` and vanishes at `0`. -/
def IsGarsiaModulus (p : ℝ → ℝ) : Prop :=
  ContinuousOn p (Ici 0) ∧ StrictMonoOn p (Ici 0) ∧ p 0 = 0

/-- Unfolded characterization of `IsGarsiaModulus`. -/
theorem isGarsiaModulus_def (p : ℝ → ℝ) :
    IsGarsiaModulus p = (ContinuousOn p (Ici 0) ∧ StrictMonoOn p (Ici 0) ∧ p 0 = 0) := rfl

/-- Equivalence characterization of `IsGarsiaModulus`. -/
theorem isGarsiaModulus_iff {p : ℝ → ℝ} :
    IsGarsiaModulus p ↔ ContinuousOn p (Ici 0) ∧ StrictMonoOn p (Ici 0) ∧ p 0 = 0 := Iff.rfl

namespace IsGarsiaModulus
variable {p : ℝ → ℝ}

/-- Continuity of an admissible modulus on `[0, ∞)`. -/
theorem continuousOn (hp : IsGarsiaModulus p) : ContinuousOn p (Ici 0) := hp.1

/-- Strict monotonicity of an admissible modulus on `[0, ∞)`. -/
theorem strictMonoOn (hp : IsGarsiaModulus p) : StrictMonoOn p (Ici 0) := hp.2.1

/-- Vanishing at `0` of an admissible modulus. -/
theorem map_zero (hp : IsGarsiaModulus p) : p 0 = 0 := hp.2.2

/-- Monotonicity of an admissible modulus on `[0, ∞)`. -/
theorem monotoneOn (hp : IsGarsiaModulus p) : MonotoneOn p (Ici 0) := hp.strictMonoOn.monotoneOn

/-- Nonnegativity of `p x` for `0 ≤ x`. -/
theorem apply_nonneg (hp : IsGarsiaModulus p) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ p x :=
  hp.map_zero ▸ hp.monotoneOn le_rfl hx hx

/-- Strict positivity of `p x` for `0 < x`. -/
theorem apply_pos (hp : IsGarsiaModulus p) {x : ℝ} (hx : 0 < x) : 0 < p x :=
  hp.map_zero ▸ hp.strictMonoOn le_rfl hx.le hx

end IsGarsiaModulus

namespace IsGarsiaGauge
variable {Ψ : ℝ → ℝ}

/-- Continuity of an admissible gauge on `[0, ∞)`. -/
theorem continuousOn (hΨ : IsGarsiaGauge Ψ) : ContinuousOn Ψ (Ici 0) := hΨ.1

/-- Strict monotonicity of an admissible gauge on `[0, ∞)`. -/
theorem strictMonoOn (hΨ : IsGarsiaGauge Ψ) : StrictMonoOn Ψ (Ici 0) := hΨ.2.1

/-- Vanishing at `0` of an admissible gauge. -/
theorem map_zero (hΨ : IsGarsiaGauge Ψ) : Ψ 0 = 0 := hΨ.2.2.1

/-- Divergence at `+∞` of an admissible gauge. -/
theorem tendsto_atTop (hΨ : IsGarsiaGauge Ψ) : Tendsto Ψ atTop atTop := hΨ.2.2.2

/-- Every admissible Garsia–Rodemich–Rumsey gauge is also an admissible modulus. -/
theorem isGarsiaModulus (hΨ : IsGarsiaGauge Ψ) : IsGarsiaModulus Ψ :=
  ⟨hΨ.continuousOn, hΨ.strictMonoOn, hΨ.map_zero⟩

/-- Monotonicity of an admissible gauge on `[0, ∞)`. -/
theorem monotoneOn (hΨ : IsGarsiaGauge Ψ) : MonotoneOn Ψ (Ici 0) := hΨ.strictMonoOn.monotoneOn

/-- Nonnegativity of `Ψ x` for `0 ≤ x`. -/
theorem apply_nonneg (hΨ : IsGarsiaGauge Ψ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Ψ x :=
  hΨ.isGarsiaModulus.apply_nonneg hx

/-- Strict positivity of `Ψ x` for `0 < x`. -/
theorem apply_pos (hΨ : IsGarsiaGauge Ψ) {x : ℝ} (hx : 0 < x) : 0 < Ψ x :=
  hΨ.isGarsiaModulus.apply_pos hx

/-- An admissible gauge maps `[0, ∞)` surjectively onto `[0, ∞)`. -/
theorem surjOn_Ici (hΨ : IsGarsiaGauge Ψ) : SurjOn Ψ (Ici 0) (Ici 0) := by
  intro y hy
  obtain ⟨M, hyM, hM0⟩ :=
    ((Filter.tendsto_atTop.mp hΨ.tendsto_atTop y).and (Ici_mem_atTop 0)).exists
  have hy0 : Ψ 0 ≤ y := by rwa [hΨ.map_zero]
  obtain ⟨x, hxIcc, hΨx⟩ := intermediate_value_Icc hM0 (hΨ.continuousOn.mono Icc_subset_Ici_self)
    ⟨hy0, hyM⟩
  exact ⟨x, hxIcc.1, hΨx⟩

end IsGarsiaGauge
end GaugeAndModulus

/-! ### 2. Extended gauge inverse `garsiaInv` -/

section GarsiaInv

/-- Extended inverse `Ψ⁻¹ : ℝ → ℝ` of a Garsia–Rodemich–Rumsey gauge `Ψ`: equal to `0` for `y ≤ 0`,
and to `Function.invFunOn Ψ (Ici 0) y` for `0 < y`. -/
noncomputable def garsiaInv (Ψ : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ≤ 0 then 0 else Function.invFunOn Ψ (Ici 0) y

/-- Definitional expansion of `garsiaInv`. -/
theorem garsiaInv_def (Ψ : ℝ → ℝ) (y : ℝ) :
    garsiaInv Ψ y = if y ≤ 0 then 0 else Function.invFunOn Ψ (Ici 0) y := rfl

/-- `garsiaInv Ψ y` vanishes for `y ≤ 0`. -/
theorem garsiaInv_of_nonpos {Ψ : ℝ → ℝ} {y : ℝ} (hy : y ≤ 0) : garsiaInv Ψ y = 0 :=
  ite_eq_left hy

@[simp, grind =]
theorem garsiaInv_zero (Ψ : ℝ → ℝ) : garsiaInv Ψ 0 = 0 := garsiaInv_of_nonpos le_rfl

/-- `garsiaInv Ψ y` is nonnegative for every `y : ℝ`. -/
theorem garsiaInv_nonneg {Ψ : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ) (y : ℝ) : 0 ≤ garsiaInv Ψ y := by
  by_cases hy : y ≤ 0
  · simp [garsiaInv_of_nonpos hy]
  · rw [garsiaInv_def, ite_eq_right hy]
    exact Function.invFunOn_mem (hΨ.surjOn_Ici (le_of_not_ge hy))

/-- Right-inverse identity `Ψ (garsiaInv Ψ y) = y` for `0 ≤ y`. -/
theorem apply_garsiaInv {Ψ : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ) {y : ℝ} (hy : 0 ≤ y) :
    Ψ (garsiaInv Ψ y) = y := by
  rcases hy.eq_or_lt with rfl | hypos
  · simp [hΨ.map_zero]
  · rw [garsiaInv_def, ite_eq_right (not_le_of_gt hypos)]
    exact Function.invFunOn_eq (hΨ.surjOn_Ici hypos.le)

/-- Left-inverse identity `garsiaInv Ψ (Ψ x) = x` for `0 ≤ x`. -/
theorem garsiaInv_apply {Ψ : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ) {x : ℝ} (hx : 0 ≤ x) :
    garsiaInv Ψ (Ψ x) = x := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp [hΨ.map_zero]
  · rw [garsiaInv_def, ite_eq_right (not_le_of_gt (hΨ.apply_pos hxpos))]
    exact hΨ.strictMonoOn.injOn.leftInvOn_invFunOn hx

/-- `garsiaInv Ψ` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_garsiaInv {Ψ : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ) :
    StrictMonoOn (garsiaInv Ψ) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  by_contra! hle
  have hleΨ := hΨ.monotoneOn (garsiaInv_nonneg hΨ y₂) (garsiaInv_nonneg hΨ y₁) hle
  rw [apply_garsiaInv hΨ hy₁, apply_garsiaInv hΨ hy₂] at hleΨ
  exact not_le_of_gt hy hleΨ

/-- `garsiaInv Ψ` is globally monotone on `ℝ`. -/
theorem monotone_garsiaInv {Ψ : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ) : Monotone (garsiaInv Ψ) := by
  intro y₁ y₂ hy
  by_cases hy₁ : y₁ ≤ 0
  · exact (garsiaInv_of_nonpos hy₁).trans_le (garsiaInv_nonneg hΨ y₂)
  · exact (strictMonoOn_garsiaInv hΨ).monotoneOn (le_of_not_ge hy₁)
      ((le_of_not_ge hy₁).trans hy) hy

/-- Lower Galois characterization `x ≤ garsiaInv Ψ y ↔ Ψ x ≤ y` on `[0, ∞)`. -/
theorem le_garsiaInv_iff {Ψ : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ≤ garsiaInv Ψ y ↔ Ψ x ≤ y :=
  ⟨fun h ↦ by simpa only [apply_garsiaInv hΨ hy] using hΨ.monotoneOn hx (garsiaInv_nonneg hΨ y) h,
    fun h ↦ by simpa only [garsiaInv_apply hΨ hx] using monotone_garsiaInv hΨ h⟩

/-- Upper Galois characterization `garsiaInv Ψ y ≤ x ↔ y ≤ Ψ x` for `0 ≤ x` and all `y : ℝ`. -/
theorem garsiaInv_le_iff {Ψ : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ) {x y : ℝ} (hx : 0 ≤ x) :
    garsiaInv Ψ y ≤ x ↔ y ≤ Ψ x := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa only [garsiaInv_apply hΨ hx] using monotone_garsiaInv hΨ h⟩
  by_cases hy : y ≤ 0
  · exact hy.trans (hΨ.apply_nonneg hx)
  · simpa only [apply_garsiaInv hΨ (le_of_not_ge hy)] using
      hΨ.monotoneOn (garsiaInv_nonneg hΨ y) hx h

private lemma image_garsiaInv_Ici {Ψ : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ) :
    garsiaInv Ψ '' Ici 0 = Ici 0 := by
  ext x
  exact ⟨by rintro ⟨y, -, rfl⟩; exact garsiaInv_nonneg hΨ y,
    fun hx ↦ ⟨Ψ x, hΨ.apply_nonneg hx, garsiaInv_apply hΨ hx⟩⟩

/-- `garsiaInv Ψ` is continuous on `[0, ∞)`. -/
theorem continuousOn_garsiaInv {Ψ : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ) :
    ContinuousOn (garsiaInv Ψ) (Ici 0) := by
  intro y hy
  rcases hy.out.eq_or_lt with rfl | hypos
  · refine (strictMonoOn_garsiaInv hΨ).continuousWithinAt_right_of_surjOn self_mem_nhdsWithin ?_
    rw [garsiaInv_zero]
    exact fun x hx ↦ ⟨Ψ x, hΨ.apply_nonneg hx.out.le, garsiaInv_apply hΨ hx.out.le⟩
  · refine ((strictMonoOn_garsiaInv hΨ).continuousAt_of_image_mem_nhds (Ici_mem_nhds hypos)
      ?_).continuousWithinAt
    rw [image_garsiaInv_Ici hΨ]
    exact Ici_mem_nhds (by simpa using strictMonoOn_garsiaInv hΨ le_rfl hypos.le hypos)

/-- `garsiaInv Ψ` is continuous on all of `ℝ`. -/
theorem continuous_garsiaInv {Ψ : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ) : Continuous (garsiaInv Ψ) := by
  rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  exact ContinuousOn.union_of_isClosed (continuousOn_const.congr fun y hy ↦ garsiaInv_of_nonpos hy)
    (continuousOn_garsiaInv hΨ) isClosed_Iic isClosed_Ici

/-- `garsiaInv Ψ` is Borel measurable on `ℝ`. -/
theorem measurable_garsiaInv {Ψ : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ) : Measurable (garsiaInv Ψ) :=
  (continuous_garsiaInv hΨ).measurable

end GarsiaInv

/-! ### 3. Clamped Stieltjes function `garsiaStieltjes` and derivative density -/

section GarsiaStieltjes

/-- Clamped `StieltjesFunction ℝ` associated to an admissible modulus `p`: equal to `p x` for
`0 ≤ x` and `0` for `x < 0`. -/
noncomputable def garsiaStieltjes (p : ℝ → ℝ) (hp : IsGarsiaModulus p) : StieltjesFunction ℝ where
  toFun x := if 0 ≤ x then p x else 0
  mono' x y hxy := by
    by_cases hx : 0 ≤ x
    · simp only [hx, hx.trans hxy, ↓reduceIte]; exact hp.monotoneOn hx (hx.trans hxy) hxy
    · by_cases hy : 0 ≤ y
      · simp only [hx, hy, ↓reduceIte]; exact hp.apply_nonneg hy
      · simp [hx, hy]
  right_continuous' x := by
    by_cases hx : 0 ≤ x
    · exact ((hp.continuousOn x hx).mono (Ici_subset_Ici.mpr hx)).congr
        (fun y hy ↦ ite_eq_left (hx.trans hy)) (ite_eq_left hx)
    · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (ite_eq_right hx)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge hx))] with y hy
      exact ite_eq_right (not_le_of_gt hy.out)

/-- Pointwise definition of `garsiaStieltjes p hp`. -/
theorem garsiaStieltjes_apply (p : ℝ → ℝ) (hp : IsGarsiaModulus p) (x : ℝ) :
    garsiaStieltjes p hp x = if 0 ≤ x then p x else 0 := rfl

@[simp, grind =]
theorem garsiaStieltjes_of_nonneg {p : ℝ → ℝ} (hp : IsGarsiaModulus p) {x : ℝ} (hx : 0 ≤ x) :
    garsiaStieltjes p hp x = p x := ite_eq_left hx

@[simp, grind =]
theorem garsiaStieltjes_of_nonpos {p : ℝ → ℝ} (hp : IsGarsiaModulus p) {x : ℝ} (hx : x ≤ 0) :
    garsiaStieltjes p hp x = 0 := by
  rcases hx.eq_or_lt with rfl | hlt
  · rw [garsiaStieltjes_apply, ite_eq_left le_rfl, hp.map_zero]
  · exact ite_eq_right (not_le_of_gt hlt)

/-- `garsiaStieltjes p hp` is continuous on all of `ℝ`. -/
theorem continuous_garsiaStieltjes {p : ℝ → ℝ} (hp : IsGarsiaModulus p) :
    Continuous (garsiaStieltjes p hp) := by
  rw [← continuousOn_univ, ← Iic_union_Ici (a := (0 : ℝ))]
  exact ContinuousOn.union_of_isClosed
    (continuousOn_const.congr fun x hx ↦ garsiaStieltjes_of_nonpos hp hx)
    (hp.continuousOn.congr fun x hx ↦ garsiaStieltjes_of_nonneg hp hx) isClosed_Iic isClosed_Ici

/-- `(garsiaStieltjes p hp).measure` is nonatomic (`{x}` has measure `0` for every `x : ℝ`). -/
@[grind =]
theorem garsiaStieltjes_measure_singleton {p : ℝ → ℝ} (hp : IsGarsiaModulus p) (x : ℝ) :
    (garsiaStieltjes p hp).measure {x} = 0 := by
  rw [StieltjesFunction.measure_singleton,
    (continuous_garsiaStieltjes hp).continuousAt.continuousWithinAt.leftLim_eq, sub_self,
    ENNReal.ofReal_zero]

/-- On `[0, ∞)`, `(garsiaStieltjes p hp).measure (Ioc u v) = ENNReal.ofReal (p v - p u)`. -/
@[grind =]
theorem garsiaStieltjes_measure_Ioc {p : ℝ → ℝ} (hp : IsGarsiaModulus p) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (garsiaStieltjes p hp).measure (Ioc u v) = ENNReal.ofReal (p v - p u) := by
  rw [StieltjesFunction.measure_Ioc, garsiaStieltjes_of_nonneg hp hv,
    garsiaStieltjes_of_nonneg hp hu]

/-- `(garsiaStieltjes p hp).measure` vanishes on `(-∞, 0]`. -/
theorem garsiaStieltjes_measure_Iic_zero {p : ℝ → ℝ} (hp : IsGarsiaModulus p) :
    (garsiaStieltjes p hp).measure (Iic 0) = 0 := by
  have hbot : Tendsto (garsiaStieltjes p hp) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Iic_mem_atBot 0] with x hx
      exact (garsiaStieltjes_of_nonpos hp hx).symm)
  rw [(garsiaStieltjes p hp).measure_Iic hbot, garsiaStieltjes_of_nonpos hp le_rfl, sub_self,
    ENNReal.ofReal_zero]

private lemma disjoint_Ioc_same (a b c : ℝ) : Disjoint (Ioc a b) (Ioc b c) :=
  disjoint_iff_forall_ne.mpr fun _ hx _ hy hxy ↦ not_lt_of_ge (hxy ▸ hx.2) hy.1

private lemma deriv_nonneg_of_isGarsiaModulus {p p' : ℝ → ℝ} (hp : IsGarsiaModulus p)
    {u : ℝ} (hu : u ∈ Ioi (0 : ℝ)) (hd : HasDerivAt p (p' u) u) : 0 ≤ p' u := by
  refine ge_of_tendsto (hd.tendsto_slope.mono_left
    (nhdsWithin_mono u fun y (hy : y ∈ Ioi u) ↦ hy.out.ne')) ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : u < y)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hp.monotoneOn hu.out.le (hu.out.le.trans hy.le) hy.le))
    (sub_nonneg.mpr hy.le)

/-- When `p` is differentiable on `(0, ∞)` with derivative `p'`, `(garsiaStieltjes p hp).measure`
equals `volume.withDensity (Set.indicator (Ioi 0) fun u ↦ ENNReal.ofReal (p' u))` on `ℝ`. -/
theorem garsiaStieltjes_measure_eq_withDensity {p p' : ℝ → ℝ} (hp : IsGarsiaModulus p)
    (hp' : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt p (p' u) u) :
    (garsiaStieltjes p hp).measure =
      volume.withDensity ((Ioi 0).indicator fun u ↦ ENNReal.ofReal (p' u)) := by
  set g : ℝ → ℝ≥0∞ := (Ioi 0).indicator fun u ↦ ENNReal.ofReal (p' u)
  have hnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ p' u := fun u hu ↦
    deriv_nonneg_of_isGarsiaModulus hp hu (hp' u hu)
  have hIoc_nonneg : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      ∫⁻ u in Ioc a b, g u = ENNReal.ofReal (p b - p a) := by
    intro a b ha hab
    have hIcc : Icc a b ⊆ Ici 0 := fun x hx ↦ ha.trans hx.1
    have hint : IntegrableOn p' (Ioc a b) :=
      intervalIntegral.integrableOn_deriv_of_nonneg (hp.continuousOn.mono hIcc)
        (fun x hx ↦ hp' x (lt_of_le_of_lt ha hx.1))
        (fun x hx ↦ hnn x (lt_of_le_of_lt ha hx.1))
    have hftc : ∫ u in Ioc a b, p' u = p b - p a := by
      rw [← intervalIntegral.integral_of_le hab]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hp.continuousOn.mono hIcc)
        (fun x hx ↦ hp' x (lt_of_le_of_lt ha hx.1))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hint)
    have hcongr : ∫⁻ u in Ioc a b, g u = ∫⁻ u in Ioc a b, ENNReal.ofReal (p' u) :=
      setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦
        indicator_of_mem (lt_of_le_of_lt ha hu.1) _
    have hae : 0 ≤ᵐ[volume.restrict (Ioc a b)] p' :=
      (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hnn u (lt_of_le_of_lt ha hu.1)
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint hae, hftc]
  have hIoc_nonpos : ∀ {a b : ℝ}, b ≤ 0 → ∫⁻ u in Ioc a b, g u = 0 := by
    intro a b hb
    have h0 : ∫⁻ u in Ioc a b, g u = ∫⁻ _ in Ioc a b, 0 :=
      setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦
        indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from not_lt.mpr (hu.2.trans hb)) _
    rw [h0, lintegral_zero]
  refine (garsiaStieltjes p hp).measure.ext_of_Ioc (volume.withDensity g) fun a b hab ↦ ?_
  rw [withDensity_apply _ measurableSet_Ioc]
  by_cases hb : b ≤ 0
  · rw [hIoc_nonpos hb, StieltjesFunction.measure_Ioc, garsiaStieltjes_of_nonpos hp hb,
      garsiaStieltjes_of_nonpos hp (hab.le.trans hb), sub_self, ENNReal.ofReal_zero]
  · have hb0 : 0 < b := lt_of_not_ge hb
    by_cases ha : 0 ≤ a
    · rw [hIoc_nonneg ha hab.le, garsiaStieltjes_measure_Ioc hp ha hb0.le]
    · have ha0 : a < 0 := lt_of_not_ge ha
      rw [StieltjesFunction.measure_Ioc, garsiaStieltjes_of_nonneg hp hb0.le,
        garsiaStieltjes_of_nonpos hp ha0.le, sub_zero,
        ← Ioc_union_Ioc_eq_Ioc ha0.le hb0.le,
        lintegral_union measurableSet_Ioc (disjoint_Ioc_same a 0 b),
        hIoc_nonpos le_rfl, zero_add, hIoc_nonneg le_rfl hb0.le, hp.map_zero, sub_zero]

end GarsiaStieltjes

/-! ### 4. Non-convex Garsia–Rodemich–Rumsey continuity inequality -/

section GarsiaRodemichRumsey

variable {E : Type*} [SeminormedAddCommGroup E]

private noncomputable def garsiaKernel (Ψ p : ℝ → ℝ) (φ : ℝ → E) (u v : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Ψ (‖φ v - φ u‖ / p |v - u|))

private lemma garsiaKernel_symm (Ψ p : ℝ → ℝ) (φ : ℝ → E) (u v : ℝ) :
    garsiaKernel Ψ p φ u v = garsiaKernel Ψ p φ v u := by
  simp only [garsiaKernel, norm_sub_rev (φ v) (φ u), abs_sub_comm v u]

private noncomputable def garsiaKernelMeas (Ψ p : ℝ → ℝ) (hp : IsGarsiaModulus p) (φ : ℝ → E)
    (x₀ y₀ : ℝ) : ℝ × ℝ → ℝ≥0∞ :=
  (Icc x₀ y₀ ×ˢ Icc x₀ y₀).indicator fun z ↦
    ENNReal.ofReal (((Ici 0).piecewise Ψ 0)
      (((Icc x₀ y₀ ×ˢ Icc x₀ y₀).piecewise (fun w ↦ ‖φ w.2 - φ w.1‖) 0 z) /
        garsiaStieltjes p hp |z.2 - z.1|))

private lemma measurable_garsiaKernelMeas {Ψ p : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ)
    (hp : IsGarsiaModulus p) {φ : ℝ → E} {x₀ y₀ : ℝ} (hφ : ContinuousOn φ (Icc x₀ y₀)) :
    Measurable (garsiaKernelMeas Ψ p hp φ x₀ y₀) := by
  classical
  have hS : MeasurableSet (Icc x₀ y₀ ×ˢ Icc x₀ y₀) :=
    (isClosed_Icc.prod isClosed_Icc).measurableSet
  have hcont_d : ContinuousOn (fun z : ℝ × ℝ ↦ ‖φ z.2 - φ z.1‖) (Icc x₀ y₀ ×ˢ Icc x₀ y₀) :=
    ((hφ.comp continuousOn_snd mapsTo_snd_prod).sub
      (hφ.comp continuousOn_fst mapsTo_fst_prod)).norm
  have hd := hcont_d.measurable_piecewise continuous_zero.continuousOn hS
  have hq : Measurable fun z : ℝ × ℝ ↦ garsiaStieltjes p hp |z.2 - z.1| :=
    (continuous_garsiaStieltjes hp).measurable.comp
      (continuous_abs.measurable.comp (measurable_snd.sub measurable_fst))
  have hΨ₀ := hΨ.continuousOn.measurable_piecewise continuous_zero.continuousOn measurableSet_Ici
  exact (hΨ₀.comp (hd.div hq)).ennreal_ofReal.indicator hS

private lemma garsiaKernelMeas_eq_of_mem {Ψ p : ℝ → ℝ} (hp : IsGarsiaModulus p)
    (φ : ℝ → E) {x₀ y₀ u v : ℝ} (hu : u ∈ Icc x₀ y₀) (hv : v ∈ Icc x₀ y₀) :
    garsiaKernelMeas Ψ p hp φ x₀ y₀ (u, v) = garsiaKernel Ψ p φ u v := by
  have huv : (u, v) ∈ Icc x₀ y₀ ×ˢ Icc x₀ y₀ := ⟨hu, hv⟩
  have hq : garsiaStieltjes p hp |v - u| = p |v - u| :=
    garsiaStieltjes_of_nonneg hp (abs_nonneg _)
  have hdiv : ‖φ v - φ u‖ / p |v - u| ∈ Ici (0 : ℝ) :=
    div_nonneg (norm_nonneg _) (hp.apply_nonneg (abs_nonneg _))
  dsimp only [garsiaKernelMeas, garsiaKernel]
  rw [indicator_of_mem huv, piecewise_eq_of_mem _ _ _ huv, hq, piecewise_eq_of_mem _ _ _ hdiv]

private lemma setLIntegral_prod_garsiaKernel {Ψ p : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ)
    (hp : IsGarsiaModulus p) {φ : ℝ → E} {x₀ y₀ : ℝ} (hφ : ContinuousOn φ (Icc x₀ y₀)) :
    ∫⁻ z in Icc x₀ y₀ ×ˢ Icc x₀ y₀, garsiaKernel Ψ p φ z.1 z.2 =
      ∫⁻ u in Icc x₀ y₀, ∫⁻ v in Icc x₀ y₀, garsiaKernel Ψ p φ u v := by
  have hm := measurable_garsiaKernelMeas hΨ hp hφ
  have h1 : ∫⁻ z in Icc x₀ y₀ ×ˢ Icc x₀ y₀, garsiaKernel Ψ p φ z.1 z.2 =
      ∫⁻ z in Icc x₀ y₀ ×ˢ Icc x₀ y₀, garsiaKernelMeas Ψ p hp φ x₀ y₀ z :=
    setLIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun z hz ↦
      (garsiaKernelMeas_eq_of_mem hp φ hz.1 hz.2).symm
  rw [h1, Measure.volume_eq_prod, setLIntegral_prod _ hm.aemeasurable]
  exact setLIntegral_congr_fun measurableSet_Icc fun u hu ↦
    setLIntegral_congr_fun measurableSet_Icc fun v hv ↦ garsiaKernelMeas_eq_of_mem hp φ hu hv

/-- Degenerate `B = 0` case: if the double Garsia integral on `[s, t]²` (`s < t`) vanishes, then
`‖φ t - φ s‖ = 0`. -/
private lemma norm_sub_eq_zero_of_lintegral_eq_zero {Ψ p : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ)
    (hp : IsGarsiaModulus p) {φ : ℝ → E} {s t : ℝ} (hst : s < t) (hφ : ContinuousOn φ (Icc s t))
    (hzero : ∫⁻ u in Icc s t, ∫⁻ v in Icc s t, garsiaKernel Ψ p φ u v = 0) :
    ‖φ t - φ s‖ = 0 := by
  by_contra hne
  set δ := ‖φ t - φ s‖
  have hδ : 0 < δ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  obtain ⟨η₁, hη₁, hcont₁⟩ :=
    Metric.continuousWithinAt_iff.mp (hφ s ⟨le_rfl, hst.le⟩) (δ / 4) (by positivity)
  obtain ⟨η₂, hη₂, hcont₂⟩ :=
    Metric.continuousWithinAt_iff.mp (hφ t ⟨hst.le, le_rfl⟩) (δ / 4) (by positivity)
  set r₁ := min (η₁ / 2) ((t - s) / 3)
  set r₂ := min (η₂ / 2) ((t - s) / 3)
  have hr₁ : 0 < r₁ := lt_min (by positivity) (by linarith)
  have hr₂ : 0 < r₂ := lt_min (by positivity) (by linarith)
  have hr₁_le : r₁ ≤ (t - s) / 3 := min_le_right _ _
  have hr₂_le : r₂ ≤ (t - s) / 3 := min_le_right _ _
  have hpts : 0 < p (t - s) := hp.apply_pos (sub_pos.mpr hst)
  set c₀ : ℝ≥0∞ := ENNReal.ofReal (Ψ ((δ / 2) / p (t - s)))
  have hc₀_pos : 0 < c₀ := ENNReal.ofReal_pos.mpr (hΨ.apply_pos (div_pos (by positivity) hpts))
  have hlow : ∀ u ∈ Icc s (s + r₁), ∀ v ∈ Icc (t - r₂) t, c₀ ≤ garsiaKernel Ψ p φ u v := by
    intro u hu v hv
    have hus : ‖φ u - φ s‖ < δ / 4 := by
      rw [← dist_eq_norm]
      refine hcont₁ ⟨hu.1, by linarith [hu.2, hr₁_le, hst]⟩ ?_
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
      exact lt_of_le_of_lt (sub_le_iff_le_add'.mpr hu.2)
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη₁))
    have hvt : ‖φ v - φ t‖ < δ / 4 := by
      rw [← dist_eq_norm]
      refine hcont₂ ⟨by linarith [hv.1, hr₂_le, hst], hv.2⟩ ?_
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv.2), neg_sub]
      exact lt_of_le_of_lt (sub_le_comm.mp hv.1)
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη₂))
    have htri : δ ≤ ‖φ v - φ t‖ + ‖φ v - φ u‖ + ‖φ u - φ s‖ := by
      calc δ = ‖((φ t - φ v) + (φ v - φ u)) + (φ u - φ s)‖ := by
              dsimp only [δ]
              rw [show φ t - φ s = ((φ t - φ v) + (φ v - φ u)) + (φ u - φ s) by abel]
        _ ≤ ‖φ t - φ v‖ + ‖φ v - φ u‖ + ‖φ u - φ s‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = ‖φ v - φ t‖ + ‖φ v - φ u‖ + ‖φ u - φ s‖ := by rw [norm_sub_rev (φ t)]
    have hvu_pos : 0 < v - u := by linarith [hu.2, hv.1, hr₁_le, hr₂_le, hst]
    have hp_pos : 0 < p |v - u| := hp.apply_pos (abs_pos.mpr hvu_pos.ne')
    have hp_le : p |v - u| ≤ p (t - s) :=
      hp.monotoneOn (abs_nonneg _) (sub_pos.mpr hst).le
        (by rw [abs_of_pos hvu_pos]; linarith [hu.1, hv.2])
    have hquot : (δ / 2) / p (t - s) ≤ ‖φ v - φ u‖ / p |v - u| :=
      div_le_div₀ (norm_nonneg _) (by linarith) hp_pos hp_le
    exact ENNReal.ofReal_le_ofReal (hΨ.monotoneOn
      (show 0 ≤ (δ / 2) / p (t - s) by positivity)
      (div_nonneg (norm_nonneg _) hp_pos.le) hquot)
  have hsub₁ : Icc s (s + r₁) ⊆ Icc s t := fun x hx ↦ ⟨hx.1, by linarith [hx.2, hr₁_le, hst]⟩
  have hsub₂ : Icc (t - r₂) t ⊆ Icc s t := fun x hx ↦ ⟨by linarith [hx.1, hr₂_le, hst], hx.2⟩
  have hpos_int : 0 < ∫⁻ u in Icc s t, ∫⁻ v in Icc s t, garsiaKernel Ψ p φ u v :=
    calc 0 < c₀ * ENNReal.ofReal r₂ * ENNReal.ofReal r₁ :=
          ENNReal.mul_pos (ENNReal.mul_pos hc₀_pos.ne' (ENNReal.ofReal_pos.mpr hr₂).ne').ne'
            (ENNReal.ofReal_pos.mpr hr₁).ne'
      _ = ∫⁻ _ in Icc s (s + r₁), (c₀ * ENNReal.ofReal r₂) := by
          simp [Real.volume_Icc, add_sub_cancel_left]
      _ ≤ ∫⁻ u in Icc s (s + r₁), ∫⁻ v in Icc (t - r₂) t, garsiaKernel Ψ p φ u v :=
          setLIntegral_mono' measurableSet_Icc fun u hu ↦
            (by simp [Real.volume_Icc] :
              c₀ * ENNReal.ofReal r₂ = ∫⁻ _ in Icc (t - r₂) t, c₀).trans_le
              (setLIntegral_mono' measurableSet_Icc fun v hv ↦ hlow u hu v hv)
      _ ≤ ∫⁻ u in Icc s t, ∫⁻ v in Icc s t, garsiaKernel Ψ p φ u v :=
          (setLIntegral_mono' measurableSet_Icc fun _ _ ↦ lintegral_mono_set hsub₂).trans
            (lintegral_mono_set hsub₁)
  exact hpos_int.ne' hzero

/-- Dyadic `p`-halving sequence `d_n ∈ (0, d₀]` satisfying `p (d_n) = (1 / 2) ^ n * p d₀`. -/
private noncomputable def dyadicModulusSeq (p : ℝ → ℝ) (d₀ : ℝ) (n : ℕ) : ℝ :=
  Function.invFunOn p (Icc 0 d₀) ((1 / 2 : ℝ) ^ n * p d₀)

private lemma exists_dyadicModulusSeq {p : ℝ → ℝ} (hp : IsGarsiaModulus p) {d₀ : ℝ}
    (hd₀ : 0 < d₀) (n : ℕ) : ∃ x ∈ Icc 0 d₀, p x = (1 / 2 : ℝ) ^ n * p d₀ := by
  have hpd₀ : 0 < p d₀ := hp.apply_pos hd₀
  have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  refine intermediate_value_Icc hd₀.le (hp.continuousOn.mono Icc_subset_Ici_self)
    ⟨by rw [hp.map_zero]; positivity, by nlinarith⟩

private lemma dyadicModulusSeq_mem_Icc {p : ℝ → ℝ} (hp : IsGarsiaModulus p) {d₀ : ℝ}
    (hd₀ : 0 < d₀) (n : ℕ) : dyadicModulusSeq p d₀ n ∈ Icc 0 d₀ :=
  Function.invFunOn_mem (exists_dyadicModulusSeq hp hd₀ n)

private lemma apply_dyadicModulusSeq {p : ℝ → ℝ} (hp : IsGarsiaModulus p) {d₀ : ℝ}
    (hd₀ : 0 < d₀) (n : ℕ) : p (dyadicModulusSeq p d₀ n) = (1 / 2 : ℝ) ^ n * p d₀ :=
  Function.invFunOn_eq (exists_dyadicModulusSeq hp hd₀ n)

private lemma dyadicModulusSeq_zero {p : ℝ → ℝ} (hp : IsGarsiaModulus p) {d₀ : ℝ}
    (hd₀ : 0 < d₀) : dyadicModulusSeq p d₀ 0 = d₀ :=
  hp.strictMonoOn.injOn (dyadicModulusSeq_mem_Icc hp hd₀ 0).1 hd₀.le
    (by simpa using apply_dyadicModulusSeq hp hd₀ 0)

private lemma dyadicModulusSeq_pos {p : ℝ → ℝ} (hp : IsGarsiaModulus p) {d₀ : ℝ}
    (hd₀ : 0 < d₀) (n : ℕ) : 0 < dyadicModulusSeq p d₀ n := by
  rcases (dyadicModulusSeq_mem_Icc hp hd₀ n).1.eq_or_lt with heq | hpos
  · exfalso
    have hpval := apply_dyadicModulusSeq hp hd₀ n
    rw [← heq, hp.map_zero] at hpval
    linarith [mul_pos (by positivity : (0 : ℝ) < (1 / 2) ^ n) (hp.apply_pos hd₀)]
  · exact hpos

private lemma strictAnti_dyadicModulusSeq {p : ℝ → ℝ} (hp : IsGarsiaModulus p) {d₀ : ℝ}
    (hd₀ : 0 < d₀) : StrictAnti (dyadicModulusSeq p d₀) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  by_contra! hle
  have hp_le := hp.monotoneOn (dyadicModulusSeq_pos hp hd₀ n).le
    (dyadicModulusSeq_pos hp hd₀ (n + 1)).le hle
  rw [apply_dyadicModulusSeq hp hd₀ n, apply_dyadicModulusSeq hp hd₀ (n + 1), pow_succ'] at hp_le
  linarith [mul_pos (by positivity : (0 : ℝ) < (1 / 2) ^ n) (hp.apply_pos hd₀)]

private lemma tendsto_dyadicModulusSeq_zero {p : ℝ → ℝ} (hp : IsGarsiaModulus p) {d₀ : ℝ}
    (hd₀ : 0 < d₀) : Tendsto (dyadicModulusSeq p d₀) atTop (𝓝 0) := by
  set d := dyadicModulusSeq p d₀
  have hbdd : BddBelow (range d) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (dyadicModulusSeq_pos hp hd₀ n).le⟩
  have htend := tendsto_atTop_ciInf (strictAnti_dyadicModulusSeq hp hd₀).antitone hbdd
  have hinf_nn : 0 ≤ ⨅ n, d n := le_ciInf fun n ↦ (dyadicModulusSeq_pos hp hd₀ n).le
  have hp_lim1 : Tendsto (p ∘ d) atTop (𝓝 (p (⨅ n, d n))) :=
    (hp.continuousOn _ hinf_nn).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within d htend
        (Eventually.of_forall fun n ↦ (dyadicModulusSeq_pos hp hd₀ n).le))
  have hp_lim2 : Tendsto (p ∘ d) atTop (𝓝 0) := by
    rw [show p ∘ d = fun n ↦ (1 / 2 : ℝ) ^ n * p d₀ from
      funext fun n ↦ apply_dyadicModulusSeq hp hd₀ n, ← zero_mul (p d₀)]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).mul_const _
  have hp0 : p (⨅ n, d n) = p 0 := (tendsto_nhds_unique hp_lim1 hp_lim2).trans hp.map_zero.symm
  have hinf_eq : ⨅ n, d n = 0 := hp.strictMonoOn.injOn hinf_nn le_rfl hp0
  rwa [hinf_eq] at htend

private lemma ofReal_apply_dyadicModulusSeq_eq_four_mul_measure {p : ℝ → ℝ}
    (hp : IsGarsiaModulus p) {d₀ : ℝ} (hd₀ : 0 < d₀) (n : ℕ) :
    ENNReal.ofReal (p (dyadicModulusSeq p d₀ n)) =
      4 * (garsiaStieltjes p hp).measure
        (Ioc (dyadicModulusSeq p d₀ (n + 2)) (dyadicModulusSeq p d₀ (n + 1))) := by
  rw [garsiaStieltjes_measure_Ioc hp (dyadicModulusSeq_pos hp hd₀ (n + 2)).le
    (dyadicModulusSeq_pos hp hd₀ (n + 1)).le, apply_dyadicModulusSeq hp hd₀ n,
    apply_dyadicModulusSeq hp hd₀ (n + 1), apply_dyadicModulusSeq hp hd₀ (n + 2),
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

private lemma one_lt_ofReal_inv_mul {r : ℝ} {x : ℝ≥0∞} (hr : 0 < r) (hx : ENNReal.ofReal r < x) :
    1 < ENNReal.ofReal r⁻¹ * x := by
  have h1 : ENNReal.ofReal r⁻¹ * ENNReal.ofReal r = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one]
  rw [← h1, mul_comm (ENNReal.ofReal r⁻¹), mul_comm (ENNReal.ofReal r⁻¹) x]
  exact ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr (inv_pos.mpr hr)).ne'
    ENNReal.ofReal_ne_top hx

/-- Markov normalized-sum selection step on `(x₀, x₀ + d_next)`. -/
private lemma exists_next_garsiaChainPt {Ψ p : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ)
    (hp : IsGarsiaModulus p) {φ : ℝ → E} {x₀ y₀ B d_curr d_next z_curr : ℝ}
    (hB : 0 < B) (hd_curr : 0 < d_curr) (hd_next : 0 < d_next) (hd_le : x₀ + d_next ≤ y₀)
    (hφ : ContinuousOn φ (Icc x₀ y₀)) (hz_curr : z_curr ∈ Icc x₀ y₀)
    (hJ_int : ∫⁻ u in Icc x₀ y₀, ∫⁻ v in Icc x₀ y₀, garsiaKernel Ψ p φ u v ≤ ENNReal.ofReal B)
    (hJ_curr : ∫⁻ v in Icc x₀ y₀, garsiaKernel Ψ p φ z_curr v ≤
      ENNReal.ofReal (2 * B / d_curr)) :
    ∃ z_next ∈ Ioo x₀ (x₀ + d_next),
      (∫⁻ v in Icc x₀ y₀, garsiaKernel Ψ p φ z_next v ≤ ENNReal.ofReal (2 * B / d_next)) ∧
      garsiaKernel Ψ p φ z_curr z_next ≤ ENNReal.ofReal (4 * B / (d_curr * d_next)) := by
  by_contra! hbad
  set U := Ioo x₀ (x₀ + d_next)
  have hU_sub : U ⊆ Icc x₀ y₀ := fun z hz ↦ ⟨hz.1.le, hz.2.le.trans hd_le⟩
  have hm := measurable_garsiaKernelMeas hΨ hp hφ
  set J_meas : ℝ → ℝ≥0∞ := fun z ↦ ∫⁻ v in Icc x₀ y₀, garsiaKernelMeas Ψ p hp φ x₀ y₀ (z, v)
  set F_meas : ℝ → ℝ≥0∞ := fun z ↦ garsiaKernelMeas Ψ p hp φ x₀ y₀ (z_curr, z)
  have hJ_meas : Measurable J_meas := hm.lintegral_prod_right'
  have hF_meas : Measurable F_meas := hm.comp (measurable_const.prodMk measurable_id)
  have hJ_eq : ∀ z ∈ Icc x₀ y₀, J_meas z = ∫⁻ v in Icc x₀ y₀, garsiaKernel Ψ p φ z v :=
    fun z hz ↦ setLIntegral_congr_fun measurableSet_Icc fun v hv ↦
      garsiaKernelMeas_eq_of_mem hp φ hz hv
  have hF_eq : ∀ z ∈ Icc x₀ y₀, F_meas z = garsiaKernel Ψ p φ z_curr z :=
    fun z hz ↦ garsiaKernelMeas_eq_of_mem hp φ hz_curr hz
  set c₁ : ℝ≥0∞ := ENNReal.ofReal (2 * B / d_next)⁻¹
  set c₂ : ℝ≥0∞ := ENNReal.ofReal (4 * B / (d_curr * d_next))⁻¹
  set G : ℝ → ℝ≥0∞ := fun z ↦ c₁ * J_meas z + c₂ * F_meas z
  have hG_meas : Measurable G := (hJ_meas.const_mul c₁).add (hF_meas.const_mul c₂)
  have h1_lt_G : ∀ z ∈ U, 1 < G z := by
    intro z hz
    by_cases hJz : ∫⁻ v in Icc x₀ y₀, garsiaKernel Ψ p φ z v ≤ ENNReal.ofReal (2 * B / d_next)
    · have hlt2 := one_lt_ofReal_inv_mul (by positivity) (hbad z hz hJz)
      rw [← hF_eq z (hU_sub hz)] at hlt2
      exact hlt2.trans_le le_add_self
    · push Not at hJz
      have hlt1 := one_lt_ofReal_inv_mul (by positivity) hJz
      rw [← hJ_eq z (hU_sub hz)] at hlt1
      exact hlt1.trans_le le_self_add
  have hint1 : ∫⁻ z in U, J_meas z ≤ ENNReal.ofReal B :=
    (lintegral_mono_set hU_sub).trans
      ((setLIntegral_congr_fun measurableSet_Icc hJ_eq).trans_le hJ_int)
  have hint2 : ∫⁻ z in U, F_meas z ≤ ENNReal.ofReal (2 * B / d_curr) :=
    (lintegral_mono_set hU_sub).trans
      ((setLIntegral_congr_fun measurableSet_Icc hF_eq).trans_le hJ_curr)
  have hG_int : ∫⁻ z in U, G z ≤ volume U := by
    rw [lintegral_add_left (hJ_meas.const_mul c₁), lintegral_const_mul c₁ hJ_meas,
      lintegral_const_mul c₂ hF_meas]
    refine (add_le_add (mul_le_mul_right hint1 c₁) (mul_le_mul_right hint2 c₂)).trans_eq ?_
    have hc1B : c₁ * ENNReal.ofReal B = ENNReal.ofReal (d_next / 2) := by
      dsimp only [c₁]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    have hc2B : c₂ * ENNReal.ofReal (2 * B / d_curr) = ENNReal.ofReal (d_next / 2) := by
      dsimp only [c₂]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp; ring
    rw [hc1B, hc2B, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    simp [U, Real.volume_Ioo]
  have hdecomp : ∫⁻ z in U, G z = volume U + ∫⁻ z in U, (G z - 1) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo fun z hz ↦
      (add_tsub_cancel_of_le (h1_lt_G z hz).le).symm,
      lintegral_add_left measurable_const, setLIntegral_one]
  rw [hdecomp] at hG_int
  have hU_fin : volume U ≠ ∞ := by simp [U, Real.volume_Ioo]
  have hsub_zero : ∫⁻ z in U, (G z - 1) = 0 :=
    le_bot_iff.mp ((ENNReal.add_le_add_iff_left hU_fin).mp (hG_int.trans_eq (add_zero _).symm))
  have hae_zero : ∀ᵐ z ∂volume.restrict U, G z - 1 = 0 :=
    (lintegral_eq_zero_iff (hG_meas.sub measurable_const)).mp hsub_zero
  have hU_ne : volume.restrict U univ ≠ 0 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, add_sub_cancel_left]
    exact (ENNReal.ofReal_pos.mpr hd_next).ne'
  have : NeBot (ae (volume.restrict U)) := ae_neBot.mpr fun h0 ↦ hU_ne (by simp [h0])
  obtain ⟨z, hzU, hz0⟩ := ((ae_restrict_mem measurableSet_Ioo).and hae_zero).exists
  exact (tsub_pos_iff_lt.mpr (h1_lt_G z hzU)).ne' hz0

/-- Single-step oscillation bound along the dyadic `p`-halving chain. -/
private lemma step_oscillation_le_measure_Ioc {Ψ p : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ)
    (hp : IsGarsiaModulus p) {φ : ℝ → E} {x₀ d₀ B : ℝ} (hB : 0 < B) (hd₀ : 0 < d₀)
    {n : ℕ} {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Icc x₀ (x₀ + dyadicModulusSeq p d₀ n))
    (hz₂ : z₂ ∈ Icc x₀ (x₀ + dyadicModulusSeq p d₀ (n + 1)))
    (hF : garsiaKernel Ψ p φ z₁ z₂ ≤
      ENNReal.ofReal (4 * B / (dyadicModulusSeq p d₀ n * dyadicModulusSeq p d₀ (n + 1)))) :
    ENNReal.ofReal ‖φ z₁ - φ z₂‖ ≤
      4 * ∫⁻ u in Ioc (dyadicModulusSeq p d₀ (n + 2)) (dyadicModulusSeq p d₀ (n + 1)),
        ENNReal.ofReal (garsiaInv Ψ (4 * B / u ^ 2)) ∂(garsiaStieltjes p hp).measure := by
  set d := dyadicModulusSeq p d₀
  have hdn_pos := dyadicModulusSeq_pos hp hd₀ n
  have hdn1_pos := dyadicModulusSeq_pos hp hd₀ (n + 1)
  have hdn2_pos := dyadicModulusSeq_pos hp hd₀ (n + 2)
  have hdn1_lt : d (n + 1) < d n := strictAnti_dyadicModulusSeq hp hd₀ (lt_add_one n)
  have habs_le : |z₂ - z₁| ≤ d n :=
    abs_le.mpr ⟨by linarith [hz₁.2, hz₂.1], by linarith [hz₁.1, hz₂.2, hdn1_lt]⟩
  have hreal_bound : ‖φ z₁ - φ z₂‖ ≤ garsiaInv Ψ (4 * B / (d n * d (n + 1))) * p (d n) := by
    by_cases hzeq : z₂ = z₁
    · subst hzeq; simp only [sub_self, norm_zero]
      exact mul_nonneg (garsiaInv_nonneg hΨ _) (hp.apply_pos hdn_pos).le
    · have habs_pos : 0 < |z₂ - z₁| := abs_pos.mpr (sub_ne_zero.mpr hzeq)
      have hp_pos : 0 < p |z₂ - z₁| := hp.apply_pos habs_pos
      have hΨ_le := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hF
      have hquot_le :=
        (le_garsiaInv_iff hΨ (div_nonneg (norm_nonneg _) hp_pos.le) (by positivity)).mpr hΨ_le
      rw [norm_sub_rev (φ z₁)]
      exact ((div_le_iff₀ hp_pos).mp hquot_le).trans (mul_le_mul_of_nonneg_left
        (hp.monotoneOn habs_pos.le hdn_pos.le habs_le) (garsiaInv_nonneg hΨ _))
  calc ENNReal.ofReal ‖φ z₁ - φ z₂‖
      ≤ ENNReal.ofReal (garsiaInv Ψ (4 * B / (d n * d (n + 1)))) * ENNReal.ofReal (p (d n)) :=
        (ENNReal.ofReal_le_ofReal hreal_bound).trans_eq (ENNReal.ofReal_mul (garsiaInv_nonneg hΨ _))
    _ = 4 * ∫⁻ _ in Ioc (d (n + 2)) (d (n + 1)),
          ENNReal.ofReal (garsiaInv Ψ (4 * B / (d n * d (n + 1))))
          ∂(garsiaStieltjes p hp).measure := by
        rw [ofReal_apply_dyadicModulusSeq_eq_four_mul_measure hp hd₀ n]; simp; ring
    _ ≤ 4 * ∫⁻ u in Ioc (d (n + 2)) (d (n + 1)),
          ENNReal.ofReal (garsiaInv Ψ (4 * B / u ^ 2)) ∂(garsiaStieltjes p hp).measure := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun u hu ↦
          ENNReal.ofReal_le_ofReal (monotone_garsiaInv hΨ (div_le_div_of_nonneg_left
            (by positivity) (sq_pos_of_pos (hdn2_pos.trans hu.1)) ?_))) 4
        calc u ^ 2 = u * u := sq u
          _ ≤ d (n + 1) * d n :=
            mul_le_mul hu.2 (hu.2.trans hdn1_lt.le) (hdn2_pos.trans hu.1).le hdn1_pos.le
          _ = d n * d (n + 1) := mul_comm _ _

/-- Left-endpoint Garsia–Rodemich–Rumsey estimate on `[x₀, y₀]` (`x₀ < y₀`, `0 < B`) via dyadic
`p`-halving. -/
private lemma bound_to_left_endpoint {Ψ p : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ) (hp : IsGarsiaModulus p)
    {ψ : ℝ → E} {x₀ y₀ B : ℝ} (hxy : x₀ < y₀) (hB : 0 < B) (hψ : ContinuousOn ψ (Icc x₀ y₀))
    (hInt : ∫⁻ u in Icc x₀ y₀, ∫⁻ v in Icc x₀ y₀, garsiaKernel Ψ p ψ u v ≤ ENNReal.ofReal B)
    (hRight : ∫⁻ v in Icc x₀ y₀, garsiaKernel Ψ p ψ y₀ v ≤ ENNReal.ofReal (2 * B / (y₀ - x₀))) :
    ENNReal.ofReal ‖ψ y₀ - ψ x₀‖ ≤
      4 * ∫⁻ u in Ioc 0 (y₀ - x₀), ENNReal.ofReal (garsiaInv Ψ (4 * B / u ^ 2))
        ∂(garsiaStieltjes p hp).measure := by
  classical
  set d₀ := y₀ - x₀
  have hd₀ : 0 < d₀ := sub_pos.mpr hxy
  set d := dyadicModulusSeq p d₀
  have hd_le_d₀ : ∀ n, d n ≤ d₀ := fun n ↦ (dyadicModulusSeq_mem_Icc hp hd₀ n).2
  have hd0_eq : d 0 = d₀ := dyadicModulusSeq_zero hp hd₀
  let stepChain : ∀ (n : ℕ) (z : ℝ),
      z ∈ Icc x₀ (x₀ + d n) ∧
        (∫⁻ v in Icc x₀ y₀, garsiaKernel Ψ p ψ z v ≤ ENNReal.ofReal (2 * B / d n)) →
      {z' : ℝ // (z' ∈ Icc x₀ (x₀ + d (n + 1)) ∧
          ∫⁻ v in Icc x₀ y₀, garsiaKernel Ψ p ψ z' v ≤ ENNReal.ofReal (2 * B / d (n + 1))) ∧
        garsiaKernel Ψ p ψ z z' ≤ ENNReal.ofReal (4 * B / (d n * d (n + 1)))} :=
    fun n z hz ↦
      have hex := exists_next_garsiaChainPt hΨ hp hB (dyadicModulusSeq_pos hp hd₀ n)
        (dyadicModulusSeq_pos hp hd₀ (n + 1)) (by linarith [hd_le_d₀ (n + 1)]) hψ
        ⟨hz.1.1, by linarith [hz.1.2, hd_le_d₀ n]⟩ hInt hz.2
      ⟨hex.choose, ⟨Ioo_subset_Icc_self hex.choose_spec.1, hex.choose_spec.2.1⟩,
        hex.choose_spec.2.2⟩
  let chainState : ∀ n : ℕ, {z : ℝ // z ∈ Icc x₀ (x₀ + d n) ∧
      ∫⁻ v in Icc x₀ y₀, garsiaKernel Ψ p ψ z v ≤ ENNReal.ofReal (2 * B / d n)} :=
    Nat.rec ⟨y₀, ⟨hxy.le, by change y₀ ≤ x₀ + d 0; rw [hd0_eq]; linarith⟩,
      by change _ ≤ ENNReal.ofReal (2 * B / d 0); rwa [hd0_eq]⟩
      fun n st ↦ ⟨(stepChain n st.val st.property).val, (stepChain n st.val st.property).property.1⟩
  let z : ℕ → ℝ := fun n ↦ (chainState n).val
  have hz_mem : ∀ n, z n ∈ Icc x₀ (x₀ + d n) := fun n ↦ (chainState n).property.1
  have hz_step : ∀ n, garsiaKernel Ψ p ψ (z n) (z (n + 1)) ≤
      ENNReal.ofReal (4 * B / (d n * d (n + 1))) :=
        fun n ↦ (stepChain n (z n) (chainState n).property).property.2
  set g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (garsiaInv Ψ (4 * B / u ^ 2))
  set μ := (garsiaStieltjes p hp).measure
  have hsum_Ioc : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ∫⁻ u in Ioc (d (n + 2)) (d (n + 1)), g u ∂μ =
        ∫⁻ u in Ioc (d (N + 1)) (d 1), g u ∂μ := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      have hd_anti := strictAnti_dyadicModulusSeq hp hd₀
      have h12 : d (N + 2) ≤ d (N + 1) := (hd_anti (lt_add_one (N + 1))).le
      have h11 : d (N + 1) ≤ d 1 := hd_anti.antitone (Nat.succ_le_succ (Nat.zero_le N))
      rw [Finset.sum_range_succ, ih, add_comm,
        ← lintegral_union measurableSet_Ioc (disjoint_Ioc_same _ _ _),
        Ioc_union_Ioc_eq_Ioc h12 h11]
  have hfin_bound : ∀ N : ℕ, ENNReal.ofReal ‖ψ y₀ - ψ (z N)‖ ≤ 4 * ∫⁻ u in Ioc 0 d₀, g u ∂μ := by
    intro N
    have htri : ‖ψ (z 0) - ψ (z N)‖ ≤ ∑ n ∈ Finset.range N, ‖ψ (z n) - ψ (z (n + 1))‖ := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        calc ‖ψ (z 0) - ψ (z (N + 1))‖
            = ‖(ψ (z 0) - ψ (z N)) + (ψ (z N) - ψ (z (N + 1)))‖ := by
                rw [show ψ (z 0) - ψ (z (N + 1)) =
                  (ψ (z 0) - ψ (z N)) + (ψ (z N) - ψ (z (N + 1))) by abel]
          _ ≤ (∑ n ∈ Finset.range N, ‖ψ (z n) - ψ (z (n + 1))‖) + ‖ψ (z N) - ψ (z (N + 1))‖ :=
              (norm_add_le _ _).trans (add_le_add ih le_rfl)
    calc ENNReal.ofReal ‖ψ y₀ - ψ (z N)‖
        ≤ ∑ n ∈ Finset.range N, ENNReal.ofReal ‖ψ (z n) - ψ (z (n + 1))‖ :=
          (ENNReal.ofReal_le_ofReal htri).trans_eq
            (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _)
      _ ≤ ∑ n ∈ Finset.range N, 4 * ∫⁻ u in Ioc (d (n + 2)) (d (n + 1)), g u ∂μ :=
          Finset.sum_le_sum fun n _ ↦
            step_oscillation_le_measure_Ioc hΨ hp hB hd₀ (hz_mem n) (hz_mem (n + 1)) (hz_step n)
      _ = 4 * ∫⁻ u in Ioc (d (N + 1)) (d 1), g u ∂μ := by rw [← Finset.mul_sum, hsum_Ioc N]
      _ ≤ 4 * ∫⁻ u in Ioc 0 d₀, g u ∂μ :=
          mul_le_mul_right (lintegral_mono_set
            (Ioc_subset_Ioc (dyadicModulusSeq_pos hp hd₀ (N + 1)).le (hd_le_d₀ 1))) 4
  have hz_lim : Tendsto z atTop (𝓝 x₀) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using tendsto_const_nhds.add (tendsto_dyadicModulusSeq_zero hp hd₀))
      (fun n ↦ (hz_mem n).1) (fun n ↦ (hz_mem n).2)
  have hψ_lim : Tendsto (ψ ∘ z) atTop (𝓝 (ψ x₀)) :=
    (hψ x₀ ⟨le_rfl, hxy.le⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hz_lim
        (Eventually.of_forall fun n ↦ ⟨(hz_mem n).1, by linarith [(hz_mem n).2, hd_le_d₀ n]⟩))
  exact le_of_tendsto
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds.sub hψ_lim).norm))
    (Eventually.of_forall hfin_bound)

private lemma setLIntegral_Icc_sub_left (x y : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ r in Icc x y, f ((x + y) - r) = ∫⁻ u in Icc x y, f u := by
  have : (volume : Measure ℝ).IsNegInvariant :=
    ⟨by rw [Measure.neg]; simpa using Real.map_volume_mul_left (neg_ne_zero.mpr one_ne_zero)⟩
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_sub_left_eq_self _ (x + y)]
  congr 1; ext r
  by_cases hr : r ∈ Icc x y
  · have hr' : (x + y) - r ∈ Icc x y := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    simp [hr, hr']
  · have hr' : (x + y) - r ∉ Icc x y := fun h ↦ hr ⟨by linarith [h.2], by linarith [h.1]⟩
    simp [hr, hr']

/-- **Garsia–Rodemich–Rumsey continuity inequality (`ℝ≥0∞` Lebesgue–Stieltjes form)**:
for any admissible pair `(Ψ, p)` on `[0, ∞)` (without convexity of `Ψ`), `0 ≤ B`, and continuous
`φ : ℝ → E` on `[a, b]` with double Garsia `lintegral` `≤ ENNReal.ofReal B`, one has
unconditionally for all `s, t ∈ Icc a b`:
`ENNReal.ofReal ‖φ t - φ s‖ ≤ 8 * ∫⁻ u in Ioc 0 |t - s|,`
`ENNReal.ofReal (garsiaInv Ψ (4 * B / u ^ 2)) ∂(garsiaStieltjes p hp).measure`. -/
theorem garsia_rodemich_rumsey_lintegral {Ψ p : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ)
    (hp : IsGarsiaModulus p) {φ : ℝ → E} {a b B : ℝ} (hB : 0 ≤ B)
    (hφ : ContinuousOn φ (Icc a b))
    (hInt : ∫⁻ t in Icc a b, ∫⁻ s in Icc a b,
      ENNReal.ofReal (Ψ (‖φ t - φ s‖ / p |t - s|)) ≤ ENNReal.ofReal B)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ENNReal.ofReal ‖φ t - φ s‖ ≤
      8 * ∫⁻ u in Ioc 0 |t - s|, ENNReal.ofReal (garsiaInv Ψ (4 * B / u ^ 2))
        ∂(garsiaStieltjes p hp).measure := by
  have hordered : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → x < y →
      ENNReal.ofReal ‖φ y - φ x‖ ≤
        8 * ∫⁻ u in Ioc 0 (y - x), ENNReal.ofReal (garsiaInv Ψ (4 * B / u ^ 2))
          ∂(garsiaStieltjes p hp).measure := by
    intro x y hx hy hxy
    have hsub_ab : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
    have hφ_xy : ContinuousOn φ (Icc x y) := hφ.mono hsub_ab
    have hInt_xy : ∫⁻ u in Icc x y, ∫⁻ v in Icc x y, garsiaKernel Ψ p φ u v ≤ ENNReal.ofReal B := by
      refine ((setLIntegral_mono' measurableSet_Icc fun u _ ↦ lintegral_mono_set hsub_ab).trans
        (lintegral_mono_set hsub_ab)).trans ?_
      have hker : ∀ u v, garsiaKernel Ψ p φ u v = ENNReal.ofReal (Ψ (‖φ u - φ v‖ / p |u - v|)) :=
        fun u v ↦ garsiaKernel_symm Ψ p φ u v
      simp_rw [hker]
      exact hInt
    rcases hB.eq_or_lt with rfl | hBpos
    · simp only [ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hInt_xy
      rw [norm_sub_eq_zero_of_lintegral_eq_zero hΨ hp hxy hφ_xy hInt_xy, ENNReal.ofReal_zero]
      exact bot_le
    · have hex_pivot : ∃ u₀ ∈ Ioo x y,
          ∫⁻ v in Icc x y, garsiaKernel Ψ p φ u₀ v ≤ ENNReal.ofReal (2 * B / (y - x)) := by
        by_contra! hall
        have hlow : ENNReal.ofReal (2 * B) ≤
            ∫⁻ u in Icc x y, ∫⁻ v in Icc x y, garsiaKernel Ψ p φ u v :=
          calc ENNReal.ofReal (2 * B)
              = ∫⁻ _ in Ioo x y, ENNReal.ofReal (2 * B / (y - x)) := by
                simp [Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * B / (y - x)),
                  div_mul_cancel₀ _ (sub_pos.mpr hxy).ne']
            _ ≤ ∫⁻ u in Icc x y, ∫⁻ v in Icc x y, garsiaKernel Ψ p φ u v :=
                (setLIntegral_mono' measurableSet_Ioo fun u hu ↦ (hall u hu).le).trans
                  (lintegral_mono_set Ioo_subset_Icc_self)
        linarith [(ENNReal.ofReal_le_ofReal_iff hBpos.le).mp (hlow.trans hInt_xy)]
      obtain ⟨u₀, hu₀, hIu₀⟩ := hex_pivot
      set g : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (garsiaInv Ψ (4 * B / u ^ 2))
      set μ := (garsiaStieltjes p hp).measure
      have hleft : ENNReal.ofReal ‖φ u₀ - φ x‖ ≤ 4 * ∫⁻ u in Ioc 0 (y - x), g u ∂μ := by
        have hsub1 : Icc x u₀ ⊆ Icc x y := Icc_subset_Icc le_rfl hu₀.2.le
        have h1 := bound_to_left_endpoint hΨ hp hu₀.1 hBpos (hφ_xy.mono hsub1)
          (((setLIntegral_mono' measurableSet_Icc fun _ _ ↦ lintegral_mono_set hsub1).trans
            (lintegral_mono_set hsub1)).trans hInt_xy)
          ((lintegral_mono_set hsub1).trans (hIu₀.trans (ENNReal.ofReal_le_ofReal
            (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hu₀.1)
              (by linarith [hu₀.2])))))
        exact h1.trans (mul_le_mul_right (lintegral_mono_set
          (Ioc_subset_Ioc le_rfl (by linarith [hu₀.2]))) 4)
      have hright : ENNReal.ofReal ‖φ y - φ u₀‖ ≤ 4 * ∫⁻ u in Ioc 0 (y - x), g u ∂μ := by
        set r₀ := x + y - u₀
        have hxr₀ : x < r₀ := by linarith [hu₀.2]
        set ψ : ℝ → E := fun r ↦ φ ((x + y) - r)
        have hsub2 : Icc x r₀ ⊆ Icc x y := Icc_subset_Icc le_rfl (by linarith [hu₀.1])
        have hψ_cont : ContinuousOn ψ (Icc x r₀) :=
          hφ_xy.comp (continuousOn_const.sub continuousOn_id) fun r hr ↦
            ⟨by linarith [(hsub2 hr).2], by linarith [(hsub2 hr).1]⟩
        have hslice_eq : ∀ r, ∫⁻ q in Icc x y, garsiaKernel Ψ p ψ r q =
            ∫⁻ v in Icc x y, garsiaKernel Ψ p φ ((x + y) - r) v := by
          intro r
          have hker : ∀ q, garsiaKernel Ψ p ψ r q =
              garsiaKernel Ψ p φ ((x + y) - r) ((x + y) - q) := fun q ↦ by
            simp only [garsiaKernel, ψ, show ((x + y) - q) - ((x + y) - r) = -(q - r) by ring,
              abs_neg]
          simp_rw [hker]
          exact setLIntegral_Icc_sub_left x y _
        have hInt_refl : ∫⁻ r in Icc x y, ∫⁻ q in Icc x y, garsiaKernel Ψ p ψ r q ≤
            ENNReal.ofReal B := by
          simp_rw [hslice_eq]
          rw [setLIntegral_Icc_sub_left x y (fun u ↦ ∫⁻ v in Icc x y, garsiaKernel Ψ p φ u v)]
          exact hInt_xy
        have hRight_refl : ∫⁻ q in Icc x r₀, garsiaKernel Ψ p ψ r₀ q ≤
            ENNReal.ofReal (2 * B / (r₀ - x)) := by
          refine (lintegral_mono_set hsub2).trans ?_
          rw [hslice_eq r₀, show (x + y) - r₀ = u₀ by ring]
          exact hIu₀.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity)
            (sub_pos.mpr hxr₀) (by linarith [hu₀.1])))
        have h2 := bound_to_left_endpoint hΨ hp hxr₀ hBpos hψ_cont
          (((setLIntegral_mono' measurableSet_Icc fun _ _ ↦ lintegral_mono_set hsub2).trans
            (lintegral_mono_set hsub2)).trans hInt_refl) hRight_refl
        have hend : ‖ψ r₀ - ψ x‖ = ‖φ y - φ u₀‖ := by
          simp only [ψ, show (x + y) - r₀ = u₀ by ring, show (x + y) - x = y by ring,
            norm_sub_rev (φ u₀)]
        rw [hend] at h2
        exact h2.trans (mul_le_mul_right (lintegral_mono_set
          (Ioc_subset_Ioc le_rfl (by linarith [hu₀.1]))) 4)
      have htri : ‖φ y - φ x‖ ≤ ‖φ u₀ - φ x‖ + ‖φ y - φ u₀‖ := by
        calc ‖φ y - φ x‖ = ‖(φ u₀ - φ x) + (φ y - φ u₀)‖ := by abel_nf
          _ ≤ ‖φ u₀ - φ x‖ + ‖φ y - φ u₀‖ := norm_add_le _ _
      calc ENNReal.ofReal ‖φ y - φ x‖
          ≤ ENNReal.ofReal ‖φ u₀ - φ x‖ + ENNReal.ofReal ‖φ y - φ u₀‖ :=
            (ENNReal.ofReal_le_ofReal htri).trans_eq
              (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _))
        _ ≤ 4 * ∫⁻ u in Ioc 0 (y - x), g u ∂μ + 4 * ∫⁻ u in Ioc 0 (y - x), g u ∂μ :=
            add_le_add hleft hright
        _ = 8 * ∫⁻ u in Ioc 0 (y - x), g u ∂μ := by rw [← add_mul]; norm_num
  rcases lt_trichotomy s t with hst | rfl | hts
  · rw [abs_of_pos (sub_pos.mpr hst)]; exact hordered hs ht hst
  · simp
  · rw [norm_sub_rev (φ t), abs_sub_comm t s, abs_of_pos (sub_pos.mpr hts)]
    exact hordered ht hs hts

private lemma lintegral_garsia_le_of_integrableOn {Ψ p : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ)
    (hp : IsGarsiaModulus p) {φ : ℝ → E} {a b B : ℝ} (hφ : ContinuousOn φ (Icc a b))
    (hIntLHS : IntegrableOn (fun z : ℝ × ℝ ↦ Ψ (‖φ z.1 - φ z.2‖ / p |z.1 - z.2|))
      (Icc a b ×ˢ Icc a b))
    (hBound : ∫ t in Icc a b, ∫ s in Icc a b, Ψ (‖φ t - φ s‖ / p |t - s|) ≤ B) :
    ∫⁻ t in Icc a b, ∫⁻ s in Icc a b,
      ENNReal.ofReal (Ψ (‖φ t - φ s‖ / p |t - s|)) ≤ ENNReal.ofReal B := by
  have hae_nn : 0 ≤ᵐ[volume.restrict (Icc a b ×ˢ Icc a b)]
      fun z : ℝ × ℝ ↦ Ψ (‖φ z.1 - φ z.2‖ / p |z.1 - z.2|) :=
    Eventually.of_forall fun _ ↦
      hΨ.apply_nonneg (div_nonneg (norm_nonneg _) (hp.apply_nonneg (abs_nonneg _)))
  have hprod_eq := setLIntegral_prod_garsiaKernel hΨ hp hφ
  have hker : ∀ u v, garsiaKernel Ψ p φ u v = ENNReal.ofReal (Ψ (‖φ u - φ v‖ / p |u - v|)) :=
    fun u v ↦ garsiaKernel_symm Ψ p φ u v
  simp_rw [hker] at hprod_eq
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  rw [← hprod_eq, ← ofReal_integral_eq_lintegral_ofReal hIntLHS hae_nn,
    hvol, setIntegral_prod _ (hvol ▸ hIntLHS)]
  exact ENNReal.ofReal_le_ofReal hBound

/-- **Garsia–Rodemich–Rumsey continuity inequality (real Bochner–Stieltjes form)**:
when `(t, s) ↦ Ψ (‖φ t - φ s‖ / p |t - s|)` is Lebesgue integrable on `[a, b] × [a, b]` with
double integral `≤ B` (`0 ≤ B`), and `u ↦ garsiaInv Ψ (4 * B / u ^ 2)` is integrable on
`(0, |t - s|]` against `(garsiaStieltjes p hp).measure`, one has
`‖φ t - φ s‖ ≤`
`8 * ∫ u in Ioc 0 |t - s|, garsiaInv Ψ (4 * B / u ^ 2) ∂(garsiaStieltjes p hp).measure`. -/
theorem garsia_rodemich_rumsey_stieltjes {Ψ p : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ)
    (hp : IsGarsiaModulus p) {φ : ℝ → E} {a b B : ℝ} (hB : 0 ≤ B)
    (hφ : ContinuousOn φ (Icc a b))
    (hIntLHS : IntegrableOn (fun z : ℝ × ℝ ↦ Ψ (‖φ z.1 - φ z.2‖ / p |z.1 - z.2|))
      (Icc a b ×ˢ Icc a b))
    (hBound : ∫ t in Icc a b, ∫ s in Icc a b, Ψ (‖φ t - φ s‖ / p |t - s|) ≤ B)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hIntRHS : IntegrableOn (fun u ↦ garsiaInv Ψ (4 * B / u ^ 2)) (Ioc 0 |t - s|)
      (garsiaStieltjes p hp).measure) :
    ‖φ t - φ s‖ ≤
      8 * ∫ u in Ioc 0 |t - s|, garsiaInv Ψ (4 * B / u ^ 2)
        ∂(garsiaStieltjes p hp).measure := by
  have hlin := garsia_rodemich_rumsey_lintegral hΨ hp hB hφ
    (lintegral_garsia_le_of_integrableOn hΨ hp hφ hIntLHS hBound) hs ht
  have hae_rhs : 0 ≤ᵐ[(garsiaStieltjes p hp).measure.restrict (Ioc 0 |t - s|)]
      fun u ↦ garsiaInv Ψ (4 * B / u ^ 2) := Eventually.of_forall fun _ ↦ garsiaInv_nonneg hΨ _
  have hrhs_nn : 0 ≤ ∫ u in Ioc 0 |t - s|, garsiaInv Ψ (4 * B / u ^ 2)
      ∂(garsiaStieltjes p hp).measure :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ garsiaInv_nonneg hΨ _
  rw [← ofReal_integral_eq_lintegral_ofReal hIntRHS hae_rhs,
    show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hrhs_nn)).mp hlin

/-- **Garsia–Rodemich–Rumsey continuity inequality (derivative form from `lintegral` bound)**:
when `p` has derivative `p'` on `(0, ∞)` and `u ↦ garsiaInv Ψ (4 * B / u ^ 2) * p' u` is Lebesgue
integrable on `(0, |t - s|]`, the oscillation `‖φ t - φ s‖` is bounded by
`8 * ∫ u in (0 : ℝ)..|t - s|, garsiaInv Ψ (4 * B / u ^ 2) * p' u`. -/
theorem garsia_rodemich_rumsey_deriv_of_lintegral {Ψ p p' : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ)
    (hp : IsGarsiaModulus p) (hp' : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt p (p' u) u)
    {φ : ℝ → E} {a b B : ℝ} (hB : 0 ≤ B) (hφ : ContinuousOn φ (Icc a b))
    (hInt : ∫⁻ t in Icc a b, ∫⁻ s in Icc a b,
      ENNReal.ofReal (Ψ (‖φ t - φ s‖ / p |t - s|)) ≤ ENNReal.ofReal B)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hIntRHS : IntegrableOn (fun u ↦ garsiaInv Ψ (4 * B / u ^ 2) * p' u) (Ioc 0 |t - s|)) :
    ‖φ t - φ s‖ ≤ 8 * ∫ u in (0 : ℝ)..|t - s|, garsiaInv Ψ (4 * B / u ^ 2) * p' u := by
  have hlin := garsia_rodemich_rumsey_lintegral hΨ hp hB hφ hInt hs ht
  have hp'_eq : ∀ u ∈ Ioi (0 : ℝ), p' u = deriv p u := fun u hu ↦ (hp' u hu).deriv.symm
  have hdens_meas : Measurable ((Ioi (0 : ℝ)).indicator fun u ↦ ENNReal.ofReal (p' u)) := by
    have hge : ((Ioi (0 : ℝ)).indicator fun u ↦ ENNReal.ofReal (p' u)) =
        (Ioi 0).indicator fun u ↦ ENNReal.ofReal (deriv p u) := by
      ext u; by_cases hu : u ∈ Ioi (0 : ℝ) <;> simp [hu, hp'_eq]
    exact hge ▸ (measurable_deriv p).ennreal_ofReal.indicator measurableSet_Ioi
  have hg_meas : Measurable fun u : ℝ ↦ ENNReal.ofReal (garsiaInv Ψ (4 * B / u ^ 2)) :=
    ((measurable_garsiaInv hΨ).comp
      (measurable_const.div (measurable_id.pow_const 2))).ennreal_ofReal
  have hnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ p' u := fun u hu ↦
    deriv_nonneg_of_isGarsiaModulus hp hu (hp' u hu)
  have hwith : ∫⁻ u in Ioc 0 |t - s|, ENNReal.ofReal (garsiaInv Ψ (4 * B / u ^ 2))
      ∂(garsiaStieltjes p hp).measure =
      ∫⁻ u in Ioc 0 |t - s|, ENNReal.ofReal (garsiaInv Ψ (4 * B / u ^ 2) * p' u) := by
    rw [garsiaStieltjes_measure_eq_withDensity hp hp',
      setLIntegral_withDensity_eq_setLIntegral_mul volume hdens_meas hg_meas measurableSet_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    simp only [Pi.mul_apply, indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu.1)]
    rw [mul_comm, ENNReal.ofReal_mul (garsiaInv_nonneg hΨ _)]
  have hae_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 |t - s|)]
      fun u ↦ garsiaInv Ψ (4 * B / u ^ 2) * p' u :=
    (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦
      mul_nonneg (garsiaInv_nonneg hΨ _) (hnn u hu.1)
  have hrhs_nn : 0 ≤ ∫ u in Ioc 0 |t - s|, garsiaInv Ψ (4 * B / u ^ 2) * p' u :=
    setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      mul_nonneg (garsiaInv_nonneg hΨ _) (hnn u hu.1)
  rw [hwith, ← ofReal_integral_eq_lintegral_ofReal hIntRHS hae_nn,
    show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num, ← ENNReal.ofReal_mul (by norm_num)] at hlin
  rw [intervalIntegral.integral_of_le (abs_nonneg _)]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) hrhs_nn)).mp hlin

/-- **Garsia–Rodemich–Rumsey continuity inequality (derivative form from Bochner integral bound)**:
when `p` has derivative `p'` on `(0, ∞)`, `(t, s) ↦ Ψ (‖φ t - φ s‖ / p |t - s|)` is integrable on
`[a, b] × [a, b]` with double integral `≤ B` (`0 ≤ B`), and
`u ↦ garsiaInv Ψ (4 * B / u ^ 2) * p' u` is integrable on `(0, |t - s|]`, one has
`‖φ t - φ s‖ ≤ 8 * ∫ u in (0 : ℝ)..|t - s|, garsiaInv Ψ (4 * B / u ^ 2) * p' u`. -/
theorem garsia_rodemich_rumsey_deriv {Ψ p p' : ℝ → ℝ} (hΨ : IsGarsiaGauge Ψ)
    (hp : IsGarsiaModulus p) (hp' : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt p (p' u) u)
    {φ : ℝ → E} {a b B : ℝ} (hB : 0 ≤ B) (hφ : ContinuousOn φ (Icc a b))
    (hIntLHS : IntegrableOn (fun z : ℝ × ℝ ↦ Ψ (‖φ z.1 - φ z.2‖ / p |z.1 - z.2|))
      (Icc a b ×ˢ Icc a b))
    (hBound : ∫ t in Icc a b, ∫ s in Icc a b, Ψ (‖φ t - φ s‖ / p |t - s|) ≤ B)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hIntRHS : IntegrableOn (fun u ↦ garsiaInv Ψ (4 * B / u ^ 2) * p' u) (Ioc 0 |t - s|)) :
    ‖φ t - φ s‖ ≤ 8 * ∫ u in (0 : ℝ)..|t - s|, garsiaInv Ψ (4 * B / u ^ 2) * p' u :=
  garsia_rodemich_rumsey_deriv_of_lintegral hΨ hp hp' hB hφ
    (lintegral_garsia_le_of_integrableOn hΨ hp hφ hIntLHS hBound) hs ht hIntRHS

end GarsiaRodemichRumsey

/-! ### 5. Power / Hölder specialization (`Ψ x = x ^ q`, `p u = u ^ γ`) -/

section PowerSpecialization

/-- For any `0 < q`, `fun x ↦ x ^ q` is an admissible Garsia–Rodemich–Rumsey gauge on `[0, ∞)`
(including non-convex exponents `0 < q < 1`). -/
theorem isGarsiaGauge_rpow {q : ℝ} (hq : 0 < q) : IsGarsiaGauge (fun x : ℝ ↦ x ^ q) :=
  ⟨continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le,
    Real.strictMonoOn_rpow_Ici_of_exponent_pos hq, Real.zero_rpow hq.ne', tendsto_rpow_atTop hq⟩

/-- For any `0 < γ`, `fun u ↦ u ^ γ` is an admissible Garsia–Rodemich–Rumsey modulus on `[0, ∞)`. -/
theorem isGarsiaModulus_rpow {γ : ℝ} (hγ : 0 < γ) : IsGarsiaModulus (fun u : ℝ ↦ u ^ γ) :=
  (isGarsiaGauge_rpow hγ).isGarsiaModulus

/-- For `0 < q` and `0 ≤ y`, `garsiaInv (fun x ↦ x ^ q) y = y ^ (1 / q)`. -/
theorem garsiaInv_rpow {q : ℝ} (hq : 0 < q) {y : ℝ} (hy : 0 ≤ y) :
    garsiaInv (fun x : ℝ ↦ x ^ q) y = y ^ (1 / q) := by
  have hx : 0 ≤ y ^ (1 / q) := Real.rpow_nonneg hy _
  have hpow : (y ^ (1 / q)) ^ q = y := by
    rw [← Real.rpow_mul hy, one_div_mul_cancel hq.ne', Real.rpow_one]
  have h := garsiaInv_apply (isGarsiaGauge_rpow hq) hx
  rwa [hpow] at h

private lemma rpow_div_rpow_mul_eq {q γ : ℝ} (hq : 0 < q) (hγ : 0 < γ) (a d : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) : (a / d ^ γ) ^ q = a ^ q / d ^ (q * γ) := by
  rcases hd.eq_or_lt with rfl | hd_pos
  · rw [Real.zero_rpow hγ.ne', div_zero, Real.zero_rpow hq.ne',
      Real.zero_rpow (mul_pos hq hγ).ne', div_zero]
  · rw [Real.div_rpow ha (Real.rpow_nonneg hd_pos.le _), ← Real.rpow_mul hd_pos.le, mul_comm γ q]

variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Power specialization of Garsia–Rodemich–Rumsey (`lintegral` hypothesis)**:
for `0 < γ`, `2 / γ < q`, `0 ≤ B`, and continuous `φ : ℝ → E` on `[a, b]`, if
`∫⁻ t in Icc a b, ∫⁻ s in Icc a b, ENNReal.ofReal (‖φ t - φ s‖ ^ q / |t - s| ^ (q * γ)) ≤`
`ENNReal.ofReal B`, then for all `s, t ∈ Icc a b`:
`‖φ t - φ s‖ ≤ (8 * γ / (γ - 2 / q)) * (4 * B) ^ (1 / q) * |t - s| ^ (γ - 2 / q)`. -/
theorem garsia_rodemich_rumsey_rpow_of_lintegral {γ q : ℝ} (hγ : 0 < γ) (hqγ : 2 / γ < q)
    {φ : ℝ → E} {a b B : ℝ} (hB : 0 ≤ B) (hφ : ContinuousOn φ (Icc a b))
    (hInt : ∫⁻ t in Icc a b, ∫⁻ s in Icc a b,
      ENNReal.ofReal (‖φ t - φ s‖ ^ q / |t - s| ^ (q * γ)) ≤ ENNReal.ofReal B)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖φ t - φ s‖ ≤ (8 * γ / (γ - 2 / q)) * (4 * B) ^ (1 / q) * |t - s| ^ (γ - 2 / q) := by
  have hq : 0 < q := lt_trans (div_pos zero_lt_two hγ) hqγ
  have hα : 0 < γ - 2 / q := by
    have h2 : 2 < q * γ := (div_lt_iff₀ hγ).mp hqγ
    linarith [(div_lt_iff₀ hq).mpr (by linarith : 2 < γ * q)]
  have hp' : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ x ^ γ) (γ * u ^ (γ - 1)) u :=
    fun u hu ↦ Real.hasDerivAt_rpow_const (Or.inl hu.out.ne')
  have hInt' : ∫⁻ t in Icc a b, ∫⁻ s in Icc a b,
      ENNReal.ofReal ((‖φ t - φ s‖ / |t - s| ^ γ) ^ q) ≤ ENNReal.ofReal B := by
    simpa only [rpow_div_rpow_mul_eq hq hγ _ _ (norm_nonneg _) (abs_nonneg _)] using hInt
  set d := |t - s|
  have hd_nn : 0 ≤ d := abs_nonneg _
  have hrhs_eq : ∀ u ∈ Ioc (0 : ℝ) d,
      garsiaInv (fun x : ℝ ↦ x ^ q) (4 * B / u ^ 2) * (γ * u ^ (γ - 1)) =
        (γ * (4 * B) ^ (1 / q)) * u ^ (γ - 2 / q - 1) := by
    intro u hu
    have hu_pos : 0 < u := hu.1
    rw [garsiaInv_rpow hq (by positivity), Real.div_rpow (by positivity) (sq_nonneg u),
      show (u ^ 2) ^ (1 / q) = u ^ (2 / q) by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]; congr 1; ring,
      div_eq_mul_inv, ← Real.rpow_neg hu_pos.le]
    calc (4 * B) ^ (1 / q) * u ^ (-(2 / q)) * (γ * u ^ (γ - 1))
        = (γ * (4 * B) ^ (1 / q)) * (u ^ (-(2 / q)) * u ^ (γ - 1)) := by ring
      _ = (γ * (4 * B) ^ (1 / q)) * u ^ (γ - 2 / q - 1) := by
          rw [← Real.rpow_add hu_pos]; congr 2; ring
  have hrpow_int : IntegrableOn (fun u : ℝ ↦ u ^ (γ - 2 / q - 1)) (Ioc 0 d) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hd_nn).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hIntRHS : IntegrableOn
      (fun u ↦ garsiaInv (fun x : ℝ ↦ x ^ q) (4 * B / u ^ 2) * (γ * u ^ (γ - 1))) (Ioc 0 d) :=
    IntegrableOn.congr_fun (hrpow_int.const_mul (γ * (4 * B) ^ (1 / q)))
      (fun u hu ↦ (hrhs_eq u hu).symm) measurableSet_Ioc
  have hmain := garsia_rodemich_rumsey_deriv_of_lintegral (isGarsiaGauge_rpow hq)
    (isGarsiaModulus_rpow hγ) hp' hB hφ hInt' hs ht hIntRHS
  have hint_val : ∫ u in (0 : ℝ)..d,
      garsiaInv (fun x : ℝ ↦ x ^ q) (4 * B / u ^ 2) * (γ * u ^ (γ - 1)) =
      (γ * (4 * B) ^ (1 / q)) * (d ^ (γ - 2 / q) / (γ - 2 / q)) := by
    rw [intervalIntegral.integral_of_le hd_nn, setIntegral_congr_fun measurableSet_Ioc hrhs_eq,
      ← intervalIntegral.integral_of_le hd_nn, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < γ - 2 / q - 1)),
      show γ - 2 / q - 1 + 1 = γ - 2 / q by ring, Real.zero_rpow hα.ne', sub_zero]
  exact (hmain.trans_eq (by rw [hint_val]; ring))

/-- **Power specialization of Garsia–Rodemich–Rumsey (real `IntegrableOn` hypothesis)**:
for `0 < γ`, `2 / γ < q`, `0 ≤ B`, and continuous `φ : ℝ → E` on `[a, b]`, if
`(t, s) ↦ ‖φ t - φ s‖ ^ q / |t - s| ^ (q * γ)` is integrable on `[a, b] × [a, b]` with double
integral `≤ B`, then for all `s, t ∈ Icc a b`:
`‖φ t - φ s‖ ≤ (8 * γ / (γ - 2 / q)) * (4 * B) ^ (1 / q) * |t - s| ^ (γ - 2 / q)`. -/
theorem garsia_rodemich_rumsey_rpow {γ q : ℝ} (hγ : 0 < γ) (hqγ : 2 / γ < q)
    {φ : ℝ → E} {a b B : ℝ} (hB : 0 ≤ B) (hφ : ContinuousOn φ (Icc a b))
    (hIntLHS : IntegrableOn (fun z : ℝ × ℝ ↦ ‖φ z.1 - φ z.2‖ ^ q / |z.1 - z.2| ^ (q * γ))
      (Icc a b ×ˢ Icc a b))
    (hBound : ∫ t in Icc a b, ∫ s in Icc a b, ‖φ t - φ s‖ ^ q / |t - s| ^ (q * γ) ≤ B)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖φ t - φ s‖ ≤ (8 * γ / (γ - 2 / q)) * (4 * B) ^ (1 / q) * |t - s| ^ (γ - 2 / q) := by
  have hq : 0 < q := lt_trans (div_pos zero_lt_two hγ) hqγ
  have hfun_eq : (fun z : ℝ × ℝ ↦ (‖φ z.1 - φ z.2‖ / |z.1 - z.2| ^ γ) ^ q) =
      fun z : ℝ × ℝ ↦ ‖φ z.1 - φ z.2‖ ^ q / |z.1 - z.2| ^ (q * γ) :=
    funext fun z ↦ rpow_div_rpow_mul_eq hq hγ _ _ (norm_nonneg _) (abs_nonneg _)
  have hlin := lintegral_garsia_le_of_integrableOn (isGarsiaGauge_rpow hq)
    (isGarsiaModulus_rpow hγ) hφ (hfun_eq ▸ hIntLHS) (by
      simpa only [rpow_div_rpow_mul_eq hq hγ _ _ (norm_nonneg _) (abs_nonneg _)] using hBound)
  exact garsia_rodemich_rumsey_rpow_of_lintegral hγ hqγ hB hφ (by
    simpa only [rpow_div_rpow_mul_eq hq hγ _ _ (norm_nonneg _) (abs_nonneg _)] using hlin) hs ht

end PowerSpecialization

/-! ### 6. Positive vector-valued realization and sharpness benchmarks -/

section Benchmarks

/-- **Positive vector-valued realization on any nontrivial real normed space**: there exist a
continuous non-constant path `φ : ℝ → E` on `[0, 1]` and `B > 0` satisfying all hypotheses of
`garsia_rodemich_rumsey_rpow` with `γ = 1`, `q = 4` (`2 / γ < q`), `‖φ 1 - φ 0‖ > 0`, and the
explicit `(1 / 2)`-Hölder bound on `[0, 1]`. -/
theorem exists_continuousOn_garsia_rodemich_rumsey_rpow_witness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (φ : ℝ → E) (B : ℝ),
      0 < B ∧ ContinuousOn φ (Icc 0 1) ∧ 0 < ‖φ 1 - φ 0‖ ∧
      IntegrableOn (fun z : ℝ × ℝ ↦ ‖φ z.1 - φ z.2‖ ^ (4 : ℝ) / |z.1 - z.2| ^ ((4 : ℝ) * 1))
        (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∫ t in Icc 0 1, ∫ s in Icc 0 1,
        ‖φ t - φ s‖ ^ (4 : ℝ) / |t - s| ^ ((4 : ℝ) * 1)) ≤ B ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖φ t - φ s‖ ≤ 16 * (4 * B) ^ ((1 : ℝ) / 4) * |t - s| ^ ((1 : ℝ) / 2) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set φ : ℝ → E := fun t ↦ t • v
  set B : ℝ := ‖v‖ ^ (4 : ℝ)
  have hB : 0 < B := Real.rpow_pos_of_pos hv_pos 4
  have hφ_cont : ContinuousOn φ (Icc 0 1) := (continuous_id.smul continuous_const).continuousOn
  have hle_const : ∀ z : ℝ × ℝ,
      ‖φ z.1 - φ z.2‖ ^ (4 : ℝ) / |z.1 - z.2| ^ ((4 : ℝ) * 1) ≤ B := by
    intro z
    by_cases hz : z.1 = z.2
    · rw [hz, sub_self, norm_zero, Real.zero_rpow (by norm_num), zero_div]; exact hB.le
    · have habs : 0 < |z.1 - z.2| := abs_pos.mpr (sub_ne_zero.mpr hz)
      have hnorm : ‖φ z.1 - φ z.2‖ = |z.1 - z.2| * ‖v‖ := by simp [φ, ← sub_smul, norm_smul]
      rw [hnorm, mul_one, Real.mul_rpow habs.le hv_pos.le,
        mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos habs 4).ne']
  have hmeas_box : volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; simp
  have hB_int : IntegrableOn (fun _ : ℝ × ℝ ↦ B) (Icc 0 1 ×ˢ Icc 0 1) :=
    integrableOn_const (by rw [hmeas_box]; exact ENNReal.one_ne_top)
  have hm := measurable_garsiaKernelMeas (isGarsiaGauge_rpow (by norm_num : (0 : ℝ) < 4))
    (isGarsiaModulus_rpow zero_lt_one) hφ_cont
  have hInt : IntegrableOn
      (fun z : ℝ × ℝ ↦ ‖φ z.1 - φ z.2‖ ^ (4 : ℝ) / |z.1 - z.2| ^ ((4 : ℝ) * 1))
      (Icc 0 1 ×ˢ Icc 0 1) := by
    refine hB_int.mono' ?_ (Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _))]
      exact hle_const z)
    refine hm.ennreal_toReal.aestronglyMeasurable.congr
      ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun z hz ↦ ?_)
    dsimp only
    rw [garsiaKernelMeas_eq_of_mem _ φ hz.1 hz.2]
    simp only [garsiaKernel, norm_sub_rev (φ z.2), abs_sub_comm z.2]
    rw [rpow_div_rpow_mul_eq (by norm_num) zero_lt_one _ _ (norm_nonneg _) (abs_nonneg _),
      ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (abs_nonneg _) _))]
  have hBound : (∫ t in Icc 0 1, ∫ s in Icc 0 1,
      ‖φ t - φ s‖ ^ (4 : ℝ) / |t - s| ^ ((4 : ℝ) * 1)) ≤ B := by
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
    have hprod := setIntegral_prod
      (fun z : ℝ × ℝ ↦ ‖φ z.1 - φ z.2‖ ^ (4 : ℝ) / |z.1 - z.2| ^ ((4 : ℝ) * 1)) (hvol ▸ hInt)
    rw [← hvol] at hprod
    rw [← hprod]
    exact (setIntegral_mono_on hInt hB_int (measurableSet_Icc.prod measurableSet_Icc)
      fun z _ ↦ hle_const z).trans_eq
        (by rw [setIntegral_const, Measure.real, hmeas_box, ENNReal.toReal_one, one_smul])
  refine ⟨φ, B, hB, hφ_cont, by simpa [φ] using hv_pos, hInt, hBound, fun s hs t ht ↦ ?_⟩
  exact (garsia_rodemich_rumsey_rpow zero_lt_one (by norm_num : 2 / (1 : ℝ) < 4)
    hB.le hφ_cont hInt hBound hs ht).trans_eq (by norm_num)

/-- `x ↦ x / (1 + x)` is an admissible Garsia–Rodemich–Rumsey modulus on `[0, ∞)`. -/
theorem isGarsiaModulus_div_one_add : IsGarsiaModulus (fun x : ℝ ↦ x / (1 + x)) := by
  refine ⟨continuousOn_id.div (continuousOn_const.add continuousOn_id)
      fun x hx ↦ by linarith [hx.out], fun x hx y hy hxy ↦ ?_, by simp⟩
  rw [div_lt_div_iff₀ (by linarith [hx.out]) (by linarith [hy.out])]; linarith

/-- `x ↦ x / (1 + x)` is **not** an admissible Garsia–Rodemich–Rumsey gauge because it is bounded
above by `1` on `[0, ∞)`. -/
theorem not_isGarsiaGauge_div_one_add : ¬ IsGarsiaGauge (fun x : ℝ ↦ x / (1 + x)) := by
  intro hΨ
  obtain ⟨x, hx1, hx0⟩ :=
    ((Filter.tendsto_atTop.mp hΨ.tendsto_atTop 1).and (Ici_mem_atTop (0 : ℝ))).exists
  have hlt : x / (1 + x) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

/-- **Critical divergence of the Garsia–Rodemich–Rumsey Stieltjes integral (`q ≤ 2 / γ`)**:
for any `0 < γ`, `0 < q ≤ 2 / γ`, `0 < B`, and `0 < d`, the Stieltjes integral in
`garsia_rodemich_rumsey_lintegral` for `Ψ x = x ^ q` and `p u = u ^ γ` equals `∞`. -/
theorem lintegral_garsiaInv_rpow_eq_top_of_le {γ q B d : ℝ} (hγ : 0 < γ) (hq : 0 < q)
    (hqγ : q ≤ 2 / γ) (hB : 0 < B) (hd : 0 < d) :
    ∫⁻ u in Ioc 0 d, ENNReal.ofReal (garsiaInv (fun x : ℝ ↦ x ^ q) (4 * B / u ^ 2))
      ∂(garsiaStieltjes (fun u : ℝ ↦ u ^ γ) (isGarsiaModulus_rpow hγ)).measure = ∞ := by
  classical
  have hp := isGarsiaModulus_rpow hγ
  have hp' : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ x ^ γ) (γ * u ^ (γ - 1)) u :=
    fun u hu ↦ Real.hasDerivAt_rpow_const (Or.inl hu.out.ne')
  have mrpow : ∀ β : ℝ, Measurable ((Ioi (0 : ℝ)).piecewise (fun u : ℝ ↦ u ^ β) 0) :=
    fun β ↦ (continuousOn_id.rpow_const fun u hu ↦ Or.inl hu.out.ne').measurable_piecewise
      continuous_zero.continuousOn measurableSet_Ioi
  have hdens_meas :
      Measurable ((Ioi (0 : ℝ)).indicator fun u ↦ ENNReal.ofReal (γ * u ^ (γ - 1))) := by
    have hge : ((Ioi (0 : ℝ)).indicator fun u ↦ ENNReal.ofReal (γ * u ^ (γ - 1))) =
        (Ioi 0).indicator fun u ↦
          ENNReal.ofReal (γ * (Ioi 0).piecewise (fun x ↦ x ^ (γ - 1)) 0 u) :=
      by ext u; by_cases hu : u ∈ Ioi (0 : ℝ) <;> simp [hu]
    exact hge ▸ ((mrpow (γ - 1)).const_mul γ).ennreal_ofReal.indicator measurableSet_Ioi
  have hg_meas :
      Measurable fun u : ℝ ↦ ENNReal.ofReal (garsiaInv (fun x : ℝ ↦ x ^ q) (4 * B / u ^ 2)) :=
    ((measurable_garsiaInv (isGarsiaGauge_rpow hq)).comp
      (measurable_const.div (measurable_id.pow_const 2))).ennreal_ofReal
  rw [garsiaStieltjes_measure_eq_withDensity hp hp',
    setLIntegral_withDensity_eq_setLIntegral_mul volume hdens_meas hg_meas measurableSet_Ioc]
  set α := γ - 2 / q - 1
  have hα_le : α ≤ -1 := by
    have hqγ' : q * γ ≤ 2 := (le_div_iff₀ hγ).mp hqγ
    linarith [(le_div_iff₀ hq).mpr (by linarith : γ * q ≤ 2)]
  set c : ℝ := γ * (4 * B) ^ (1 / q)
  have hc_pos : 0 < c := mul_pos hγ (Real.rpow_pos_of_pos (by positivity) _)
  have hα_meas_restrict : AEMeasurable (fun u : ℝ ↦ u ^ α) (volume.restrict (Ioo 0 d)) :=
    (mrpow α).aemeasurable.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
        piecewise_eq_of_mem _ _ _ (show u ∈ Ioi (0 : ℝ) from hu.1))
  have hcongr : ∫⁻ u in Ioc 0 d,
      (((Ioi (0 : ℝ)).indicator fun u ↦ ENNReal.ofReal (γ * u ^ (γ - 1))) *
        fun u ↦ ENNReal.ofReal (garsiaInv (fun x : ℝ ↦ x ^ q) (4 * B / u ^ 2))) u =
      ENNReal.ofReal c * ∫⁻ u in Ioo 0 d, ENNReal.ofReal (u ^ α) := by
    rw [← setLIntegral_congr Ioo_ae_eq_Ioc,
      ← lintegral_const_mul'' _ hα_meas_restrict.ennreal_ofReal]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hu_pos : 0 < u := hu.1
    simp only [Pi.mul_apply, indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu_pos)]
    rw [garsiaInv_rpow hq (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg hγ.le (Real.rpow_nonneg hu_pos.le _)),
      ← ENNReal.ofReal_mul hc_pos.le, Real.div_rpow (by positivity) (sq_nonneg u),
      show (u ^ 2) ^ (1 / q) = u ^ (2 / q) by
        rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]; congr 1; ring,
      div_eq_mul_inv, ← Real.rpow_neg hu_pos.le]
    congr 1
    calc γ * u ^ (γ - 1) * ((4 * B) ^ (1 / q) * u ^ (-(2 / q)))
        = c * (u ^ (γ - 1) * u ^ (-(2 / q))) := by ring
      _ = c * u ^ α := by rw [← Real.rpow_add hu_pos]; dsimp only [α]; ring_nf
  rw [hcongr]
  have hnot_int : ¬ IntegrableOn (fun u : ℝ ↦ u ^ α) (Ioo 0 d) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff hd]; linarith
  have htop : ∫⁻ u in Ioo 0 d, ENNReal.ofReal (u ^ α) = ∞ := by
    by_contra hlt
    exact hnot_int ⟨hα_meas_restrict.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm,
        setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦
          Real.eNorm_eq_ofReal (Real.rpow_nonneg hu.1.le _)]
      exact lt_top_iff_ne_top.mpr hlt⟩
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']

private lemma setIntegral_Icc_zero_one_pow (k : ℕ) :
    ∫ x in Icc (0 : ℝ) 1, x ^ k = 1 / ((k : ℝ) + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  simp [zero_pow (Nat.succ_ne_zero _)]

private lemma sum_inv_succ_le_two_mul_sqrt (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1) ≤ 2 * Real.sqrt n := by
  calc ∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1)
      ≤ ∑ k ∈ Finset.range n, 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hsq : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt k) *
            (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k) = 1 := by
          rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (Nat.cast_nonneg k)]; ring
        have h1 : Real.sqrt ((k : ℝ) + 1) ≤ (k : ℝ) + 1 := by
          nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k + 1),
            Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ k + 1)]
        have h2 : Real.sqrt k ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
        rw [div_le_iff₀ (by positivity)]; nlinarith
    _ = 2 * Real.sqrt n := by
        rw [← Finset.mul_sum]
        have htel := Finset.sum_range_sub (fun k : ℕ ↦ Real.sqrt (k : ℝ)) n
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, Real.sqrt_zero, sub_zero] at htel
        rw [htel]

/-- **Subcritical breakdown of uniform oscillation control (`γ = 1`, `q = 1 < 2 / γ`)**:
for every `ε > 0`, there exists a smooth path `φ : ℝ → ℝ` on `[0, 1]` (`φ t = t ^ n`) whose
`(γ = 1, q = 1)` Garsia energy on `[0, 1]²` is `≤ ε` while `|φ 1 - φ 0| = 1`. -/
theorem exists_continuousOn_integral_sub_div_le_and_sub_eq_one {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧
      IntegrableOn (fun z : ℝ × ℝ ↦ |φ z.1 - φ z.2| / |z.1 - z.2|) (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∫ t in Icc 0 1, ∫ s in Icc 0 1, |φ t - φ s| / |t - s|) ≤ ε ∧
      |φ 1 - φ 0| = 1 := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (16 / ε ^ 2)
  set n : ℕ := N₀ + 1
  have hn_pos : 0 < n := Nat.succ_pos N₀
  set φ : ℝ → ℝ := fun t ↦ t ^ n
  have hφ_cont : ContinuousOn φ (Icc 0 1) := (continuous_pow n).continuousOn
  set P : ℝ × ℝ → ℝ := fun z ↦ ∑ k ∈ Finset.range n, z.1 ^ k * z.2 ^ (n - 1 - k)
  have hP_int : IntegrableOn P (Icc 0 1 ×ˢ Icc 0 1) :=
    (by fun_prop : Continuous P).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hle_P : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      |φ z.1 - φ z.2| / |z.1 - z.2| ≤ P z := by
    intro z hz
    have hnn : 0 ≤ P z :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hz.1.1 _) (pow_nonneg hz.2.1 _)
    by_cases heq : z.1 = z.2
    · simp only [φ, heq, sub_self, abs_zero, div_zero]; exact hnn
    · have hsum := geom_sum₂_mul z.1 z.2 n
      dsimp only [φ, P] at hnn ⊢
      rw [← hsum, abs_mul, abs_of_nonneg hnn,
        mul_div_cancel_right₀ _ (abs_pos.mpr (sub_ne_zero.mpr heq)).ne']
  have hm := measurable_garsiaKernelMeas (isGarsiaGauge_rpow zero_lt_one)
    (isGarsiaModulus_rpow zero_lt_one) hφ_cont
  have hInt : IntegrableOn (fun z : ℝ × ℝ ↦ |φ z.1 - φ z.2| / |z.1 - z.2|)
      (Icc 0 1 ×ˢ Icc 0 1) := by
    refine hP_int.mono' ?_ ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono
      fun z hz ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact hle_P z hz)
    refine hm.ennreal_toReal.aestronglyMeasurable.congr
      ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun z hz ↦ ?_)
    dsimp only; rw [garsiaKernelMeas_eq_of_mem _ φ hz.1 hz.2]
    simp only [garsiaKernel, Real.norm_eq_abs, abs_sub_comm (φ z.2), abs_sub_comm z.2,
      Real.rpow_one]
    exact ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) (abs_nonneg _))
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  have hP_val : ∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, P z =
      (2 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1) := by
    rw [hvol, setIntegral_prod _ (hvol ▸ hP_int)]
    have hinner : ∀ t ∈ Icc (0 : ℝ) 1, ∫ s in Icc (0 : ℝ) 1, P (t, s) =
        ∑ k ∈ Finset.range n, t ^ k * (1 / ((n - 1 - k : ℕ) + 1 : ℝ)) := fun t _ ↦ by
      simp only [P]
      rw [integral_finsetSum _ fun k _ ↦
        (by fun_prop : Continuous fun s : ℝ ↦
          t ^ k * s ^ (n - 1 - k)).continuousOn.integrableOn_compact isCompact_Icc]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [integral_const_mul, setIntegral_Icc_zero_one_pow]
    rw [setIntegral_congr_fun measurableSet_Icc hinner,
      integral_finsetSum _ fun k _ ↦
        (by fun_prop : Continuous fun t : ℝ ↦
          t ^ k * (1 / ((n - 1 - k : ℕ) + 1 : ℝ))).continuousOn.integrableOn_compact isCompact_Icc,
      show (∑ k ∈ Finset.range n,
          ∫ t in Icc (0 : ℝ) 1, t ^ k * (1 / ((n - 1 - k : ℕ) + 1 : ℝ))) =
        ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1)) * (1 / ((n - 1 - k : ℕ) + 1 : ℝ)) from
          Finset.sum_congr rfl fun k _ ↦ by rw [integral_mul_const, setIntegral_Icc_zero_one_pow]]
    have hpfrac : ∑ k ∈ Finset.range n,
        (1 / ((k : ℝ) + 1)) * (1 / ((n - 1 - k : ℕ) + 1 : ℝ)) =
        (1 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range n,
          ((1 : ℝ) / (k + 1) + 1 / ((n - 1 - k : ℕ) + 1 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hcast : ((n - 1 - k : ℕ) : ℝ) + 1 = (n : ℝ) - k := by
        have hnat : (n - 1 - k) + 1 = n - k := by omega
        exact_mod_cast (hnat ▸ rfl : (((n - 1 - k) + 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ)).trans
          (Nat.cast_sub hk_lt.le)
      have hnk : (n : ℝ) - k ≠ 0 := by
        have : (k : ℝ) < n := by exact_mod_cast hk_lt
        linarith
      rw [hcast]; have : (k : ℝ) + 1 ≠ 0 := by positivity
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    have hreflect : ∑ k ∈ Finset.range n, (1 : ℝ) / ((n - 1 - k : ℕ) + 1 : ℝ) =
        ∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1) :=
      Finset.sum_bij (fun k _ ↦ n - 1 - k)
        (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
        (fun j hj ↦ ⟨n - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
          by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hpfrac, Finset.sum_add_distrib, hreflect]; ring
  have hBound : (∫ t in Icc 0 1, ∫ s in Icc 0 1, |φ t - φ s| / |t - s|) ≤ ε := by
    have hprod := setIntegral_prod (fun z : ℝ × ℝ ↦ |φ z.1 - φ z.2| / |z.1 - z.2|) (hvol ▸ hInt)
    rw [← hvol] at hprod; rw [← hprod]
    have hn_cast : (0 : ℝ) < n := by exact_mod_cast hn_pos
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_cast
    calc (∫ z in Icc 0 1 ×ˢ Icc 0 1, |φ z.1 - φ z.2| / |z.1 - z.2|)
        ≤ ∫ z in Icc 0 1 ×ˢ Icc 0 1, P z :=
          setIntegral_mono_on hInt hP_int (measurableSet_Icc.prod measurableSet_Icc) hle_P
      _ ≤ (2 / ((n : ℝ) + 1)) * (2 * Real.sqrt n) :=
          hP_val ▸ mul_le_mul_of_nonneg_left (sum_inv_succ_le_two_mul_sqrt n) (by positivity)
      _ ≤ 4 / Real.sqrt n := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hsqrt_pos]
          nlinarith [Real.mul_self_sqrt hn_cast.le]
      _ ≤ ε := by
          have hn_gt : 16 / ε ^ 2 < n := by
            have : (N₀ : ℝ) < (n : ℝ) := by dsimp [n]; norm_cast; omega
            linarith
          have h16 : 16 < (n : ℝ) * ε ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hn_gt
          have hsq : (4 : ℝ) ^ 2 < (ε * Real.sqrt n) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hn_cast.le]; linarith
          exact ((div_lt_iff₀ hsqrt_pos).mpr
            (lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq)).le
  exact ⟨φ, hφ_cont, hInt, hBound, by simp [φ, zero_pow hn_pos.ne']⟩

end Benchmarks

end MeasureTheory
