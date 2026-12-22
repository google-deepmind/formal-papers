/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Height.FunctionField
public import Mathlib.NumberTheory.Height.NumberField

import PaperLib.Analysis.Normed.AbsoluteValue.Nonarchimedean
import PaperLib.FieldTheory.IsAlgClosed.Complex
import TauCeti.NumberTheory.Height.NumberField

/-!
# Adelic Curves, Ostrowski Splitting, and the Integral Liouville Inequality

This module introduces the Chen–Moriwaki axiomatization of an **adelic curve** `AdelicCurve K Ω`
over a field `K` (`def:ac-adelic-curve`), develops the canonical splitting into archimedean and
nonarchimedean places together with the Ostrowski exponent and power triangle inequality
(`thm:ac-ostrowski-splitting`), defines logarithmic and multiplicative heights, properness,
normalization, and Northcott's finiteness property, proves the **integral Liouville inequality**
(`thm:ac-integral-liouville`), and constructs the two canonical examples: algebraic number fields
`NumberField.adelicCurve` and rational function fields `RatFunc.adelicCurve`
(`prop:ac-canonical-examples`).

## Main declarations

* `AdelicCurve`: measure space `Ω` equipped with a measurable, log-integrable family of
  real-valued absolute values `Ω → AbsoluteValue K ℝ`.
* `AdelicCurve.archSet`, `AdelicCurve.nonarchSet`, `AdelicCurve.archExponent`: archimedean and
  nonarchimedean place decomposition and normalized archimedean exponent
  `ω ↦ Real.posLog (X.absVal ω 2) / Real.log 2`.
* `AbsoluteValue.exists_ringHom_complex_apply_eq_norm_rpow`,
  `AbsoluteValue.rpow_add_le_of_one_lt_apply_two`, `AdelicCurve.apply_sub_le_two_rpow_mul_max`:
  Ostrowski embedding into `ℂ`, concave-power triangle inequality, and unified difference bound
  `X.absVal ω (x - y) ≤ (2 : ℝ) ^ X.archExponent ω * max (X.absVal ω x) (X.absVal ω y)`.
* `AdelicCurve.IsProper`, `AdelicCurve.logHeight`, `AdelicCurve.mulHeight`,
  `AdelicCurve.IsNormalized`, `AdelicCurve.HasNorthcott`: properness (product formula),
  logarithmic and multiplicative heights, normalization at `2`, and Northcott property.
* `AdelicCurve.integral_log_sub_ge_of_isProper`, `AdelicCurve.integral_log_sub_ge`,
  `AdelicCurve.setIntegral_neg_log_sub_le`: integral Liouville inequalities on arbitrary
  measurable subsets `U : Set Ω`.
* `NumberField.adelicCurve`, `NumberField.isProper_adelicCurve`,
  `NumberField.logHeight_adelicCurve_eq`, `NumberField.isNormalized_adelicCurve`,
  `NumberField.hasNorthcott_adelicCurve`, `NumberField.adelicCurve_rat_measure_apply`:
  canonical normalized adelic curve of a number field `K` (and unit-weight counting measure on `ℚ`).
* `RatFunc.adelicCurve`, `RatFunc.isProper_adelicCurve`, `RatFunc.archSet_adelicCurve_eq_empty`,
  `RatFunc.logHeight_adelicCurve_eq`, `RatFunc.isNormalized_adelicCurve`,
  `RatFunc.not_hasNorthcott_adelicCurve_rat`: canonical function-field adelic curve on `RatFunc k`.

## References

* Paolo Dolce, *A note on some Diophantine inequalities over adelic curves*, arXiv:2308.02998
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

/-! ### Core structure of an adelic curve -/

/-- An **adelic curve** over a field `K`, consisting of a measurable space `Ω` equipped with a
measure `measure` and a family of real-valued absolute values `absVal : Ω → AbsoluteValue K ℝ`
such that `ω ↦ Real.log (absVal ω a)` is measurable and `measure`-integrable for every `a ≠ 0`. -/
@[ext]
structure AdelicCurve (K Ω : Type*) [Field K] [MeasurableSpace Ω] where
  /-- The underlying measure on the space of places `Ω`. -/
  measure : Measure Ω
  /-- The family of real-valued absolute values on `K` indexed by `Ω`. -/
  absVal : Ω → AbsoluteValue K ℝ
  /-- Measurability of `ω ↦ Real.log (absVal ω a)` for every nonzero `a : K`. -/
  measurable_log : ∀ {a : K}, a ≠ 0 → Measurable fun ω ↦ Real.log (absVal ω a)
  /-- Integrability of `ω ↦ Real.log (absVal ω a)` with respect to `measure` for every
  nonzero `a : K`. -/
  integrable_log : ∀ {a : K}, a ≠ 0 → Integrable (fun ω ↦ Real.log (absVal ω a)) measure

namespace AdelicCurve

section ArchimedeanSplitting

variable {K Ω : Type*} [Field K] [MeasurableSpace Ω]

/-- The archimedean locus `{ω : Ω | ¬ IsNonarchimedean (X.absVal ω)}` of an adelic curve `X`. -/
def archSet (X : AdelicCurve K Ω) : Set Ω := {ω : Ω | ¬ IsNonarchimedean (X.absVal ω)}

/-- The nonarchimedean locus `{ω : Ω | IsNonarchimedean (X.absVal ω)}` of an adelic curve `X`. -/
def nonarchSet (X : AdelicCurve K Ω) : Set Ω := {ω : Ω | IsNonarchimedean (X.absVal ω)}

/-- Set-comprehension definition of `AdelicCurve.archSet`. -/
theorem archSet_def (X : AdelicCurve K Ω) :
    X.archSet = {ω : Ω | ¬ IsNonarchimedean (X.absVal ω)} := rfl

/-- Set-comprehension definition of `AdelicCurve.nonarchSet`. -/
theorem nonarchSet_def (X : AdelicCurve K Ω) :
    X.nonarchSet = {ω : Ω | IsNonarchimedean (X.absVal ω)} := rfl

/-- Membership characterization for `AdelicCurve.archSet`. -/
@[simp, grind =]
theorem mem_archSet_iff (X : AdelicCurve K Ω) {ω : Ω} :
    ω ∈ X.archSet ↔ ¬ IsNonarchimedean (X.absVal ω) := Iff.rfl

/-- Membership characterization for `AdelicCurve.nonarchSet`. -/
@[simp, grind =]
theorem mem_nonarchSet_iff (X : AdelicCurve K Ω) {ω : Ω} :
    ω ∈ X.nonarchSet ↔ IsNonarchimedean (X.absVal ω) := Iff.rfl

/-- The archimedean and nonarchimedean loci of an adelic curve are disjoint. -/
theorem disjoint_archSet_nonarchSet (X : AdelicCurve K Ω) : Disjoint X.archSet X.nonarchSet :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2

/-- The archimedean and nonarchimedean loci partition `Ω`. -/
theorem archSet_union_nonarchSet (X : AdelicCurve K Ω) : X.archSet ∪ X.nonarchSet = Set.univ := by
  ext ω; simp [em']

/-- Any place `ω ∈ X.nonarchSet` yields a nonarchimedean absolute value on `K`. -/
theorem isNonarchimedean_of_mem_nonarchSet {X : AdelicCurve K Ω} {ω : Ω}
    (hω : ω ∈ X.nonarchSet) : IsNonarchimedean (X.absVal ω) := hω

/-- Artin's criterion on an adelic curve: `ω ∈ X.archSet` if and only if `1 < X.absVal ω 2`. -/
theorem mem_archSet_iff_one_lt_two (X : AdelicCurve K Ω) {ω : Ω} :
    ω ∈ X.archSet ↔ 1 < X.absVal ω (2 : K) := by
  rw [mem_archSet_iff, PaperLib.AbsoluteValue.isNonarchimedean_iff_apply_two_le_one, not_le]

/-- Measurability of the archimedean locus `X.archSet`. -/
theorem measurableSet_archSet (X : AdelicCurve K Ω) : MeasurableSet X.archSet := by
  by_cases h2 : (2 : K) = 0
  · have hemp : X.archSet = ∅ := by ext ω; rw [mem_archSet_iff_one_lt_two, h2, map_zero]; simp
    rw [hemp]; exact MeasurableSet.empty
  · have heq : X.archSet = (fun ω ↦ Real.log (X.absVal ω (2 : K))) ⁻¹' Set.Ioi 0 := by
      ext ω
      rw [Set.mem_preimage, Set.mem_Ioi, mem_archSet_iff_one_lt_two,
        Real.log_pos_iff ((X.absVal ω).nonneg (2 : K))]
    rw [heq]; exact measurableSet_Ioi.preimage (X.measurable_log h2)

/-- Measurability of the nonarchimedean locus `X.nonarchSet`. -/
theorem measurableSet_nonarchSet (X : AdelicCurve K Ω) : MeasurableSet X.nonarchSet := by
  have hcompl : X.nonarchSet = X.archSetᶜ := by ext ω; simp
  rw [hcompl]; exact X.measurableSet_archSet.compl

/-- The normalized archimedean exponent `ω ↦ Real.posLog (X.absVal ω 2) / Real.log 2` of an
adelic curve `X`. It vanishes on `X.nonarchSet` and lies in `(0, 1]` on `X.archSet`. -/
noncomputable def archExponent (X : AdelicCurve K Ω) (ω : Ω) : ℝ :=
  Real.posLog (X.absVal ω (2 : K)) / Real.log 2

/-- Defining equation of `AdelicCurve.archExponent`. -/
theorem archExponent_def (X : AdelicCurve K Ω) (ω : Ω) :
    X.archExponent ω = Real.posLog (X.absVal ω (2 : K)) / Real.log 2 := rfl

/-- The archimedean exponent is everywhere nonnegative. -/
theorem archExponent_nonneg (X : AdelicCurve K Ω) (ω : Ω) : 0 ≤ X.archExponent ω :=
  div_nonneg Real.posLog_nonneg (Real.log_pos one_lt_two).le

/-- The archimedean exponent is bounded above by `1`. -/
theorem archExponent_le_one (X : AdelicCurve K Ω) (ω : Ω) : X.archExponent ω ≤ 1 := by
  rw [archExponent_def, div_le_one (Real.log_pos one_lt_two)]
  have h2 : X.absVal ω (2 : K) ≤ 2 := by
    have hadd := (X.absVal ω).add_le (1 : K) 1
    simpa only [one_add_one_eq_two, map_one] using hadd
  calc
    Real.posLog (X.absVal ω (2 : K)) ≤ Real.posLog 2 :=
      Real.posLog_le_posLog (by linarith [(X.absVal ω).nonneg (2 : K)]) h2
    _ = Real.log 2 := Real.posLog_eq_log (by norm_num)

/-- On the nonarchimedean locus, `X.archExponent` vanishes identically. -/
theorem archExponent_eq_zero_of_mem_nonarchSet {X : AdelicCurve K Ω} {ω : Ω}
    (hω : ω ∈ X.nonarchSet) : X.archExponent ω = 0 := by
  have hle : X.absVal ω (2 : K) ≤ 1 :=
    PaperLib.AbsoluteValue.isNonarchimedean_iff_apply_two_le_one.mp
      (X.isNonarchimedean_of_mem_nonarchSet hω)
  have hposLog : Real.posLog (X.absVal ω (2 : K)) = 0 :=
    (Real.posLog_eq_zero_iff _).mpr (abs_le.mpr ⟨by linarith [(X.absVal ω).nonneg (2 : K)], hle⟩)
  simp [archExponent_def, hposLog]

/-- On the archimedean locus, `X.archExponent` is strictly positive. -/
theorem archExponent_pos_of_mem_archSet {X : AdelicCurve K Ω} {ω : Ω}
    (hω : ω ∈ X.archSet) : 0 < X.archExponent ω := by
  rw [mem_archSet_iff_one_lt_two] at hω
  rw [archExponent_def]
  have hposLog : 0 < Real.posLog (X.absVal ω (2 : K)) := by
    rw [Real.posLog_eq_log (by rw [abs_of_pos (zero_lt_one.trans hω)]; exact hω.le)]
    exact Real.log_pos hω
  exact div_pos hposLog (Real.log_pos one_lt_two)

/-- On the archimedean locus, `X.archExponent ω = Real.log (X.absVal ω 2) / Real.log 2`. -/
theorem archExponent_eq_log_div_of_mem_archSet {X : AdelicCurve K Ω} {ω : Ω}
    (hω : ω ∈ X.archSet) :
    X.archExponent ω = Real.log (X.absVal ω (2 : K)) / Real.log 2 := by
  rw [mem_archSet_iff_one_lt_two] at hω
  rw [archExponent_def, Real.posLog_eq_log (by rw [abs_of_pos (zero_lt_one.trans hω)]; exact hω.le)]

private lemma archExponent_eq_zero_of_two_eq_zero {X : AdelicCurve K Ω}
    (h2 : (2 : K) = 0) : X.archExponent = 0 := by
  ext ω
  rw [archExponent_def, h2, map_zero, Real.posLog_zero, zero_div, Pi.zero_apply]

/-- Measurability of `X.archExponent`. -/
theorem measurable_archExponent (X : AdelicCurve K Ω) : Measurable X.archExponent := by
  by_cases h2 : (2 : K) = 0
  · rw [archExponent_eq_zero_of_two_eq_zero h2]
    exact measurable_const
  · rw [show X.archExponent = fun ω ↦ Real.posLog (X.absVal ω (2 : K)) / Real.log 2 from rfl]
    simp_rw [Real.posLog_apply]
    exact (measurable_const.max (X.measurable_log h2)).div_const (Real.log 2)

/-- Integrability of `X.archExponent` with respect to `X.measure`. -/
theorem integrable_archExponent (X : AdelicCurve K Ω) : Integrable X.archExponent X.measure := by
  by_cases h2 : (2 : K) = 0
  · rw [archExponent_eq_zero_of_two_eq_zero h2]
    exact integrable_zero Ω ℝ X.measure
  · rw [show X.archExponent = fun ω ↦ Real.posLog (X.absVal ω (2 : K)) / Real.log 2 from rfl]
    simp_rw [Real.posLog_apply]
    exact ((X.integrable_log h2).pos_part.congr (ae_of_all _ fun _ ↦ max_comm _ _)).div_const _

end ArchimedeanSplitting

end AdelicCurve

/-! ### Ostrowski embedding and power triangle inequality -/

namespace AbsoluteValue

private noncomputable def toCompletionHom {K : Type*} [Field K] (v : AbsoluteValue K ℝ) :
    K →+* v.Completion where
  toFun x := (WithAbs.toAbs v x : v.Completion)
  map_one' := by simp
  map_mul' x y := by simp
  map_zero' := by simp
  map_add' x y := by simp

private lemma norm_toCompletionHom {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x : K) :
    ‖toCompletionHom v x‖ = v x :=
  AbsoluteValue.Completion.norm_coe (WithAbs.toAbs v x)

/-- **Ostrowski embedding for archimedean absolute values**: if `v : AbsoluteValue K ℝ` satisfies
`1 < v 2`, then there exists a field embedding `ι : K →+* ℂ` and exponent
`c = Real.log (v 2) / Real.log 2 ∈ (0, 1]` such that `v x = ‖ι x‖ ^ c` for all `x : K`. -/
theorem exists_ringHom_complex_apply_eq_norm_rpow {K : Type*} [Field K]
    (v : AbsoluteValue K ℝ) (hv : 1 < v (2 : K)) :
    ∃ ι : K →+* ℂ, ∀ x : K, v x = ‖ι x‖ ^ (Real.log (v (2 : K)) / Real.log 2) := by
  have h2_norm : 1 < ‖(2 : v.Completion)‖ := by
    have h2_eq : (2 : v.Completion) = toCompletionHom v (2 : K) := by
      simpa using (map_ofNat (toCompletionHom v) 2).symm
    rw [h2_eq, norm_toCompletionHom]
    exact hv
  have harch : NormedField.IsArchimedean v.Completion := ⟨2, h2_norm⟩
  have hexp_eq : ∀ (c : ℝ) (ι : K →+* ℂ), (∀ x : K, v x = ‖ι x‖ ^ c) →
      c = Real.log (v (2 : K)) / Real.log 2 := by
    intro c ι hι
    have hv2 : v (2 : K) = (2 : ℝ) ^ c := by
      simpa [map_ofNat] using hι (2 : K)
    rw [hv2, Real.log_rpow zero_lt_two, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  rcases NormedField.ostrowski_archimedean v.Completion with
    ⟨c, _, e, _, hnorm, _⟩ | ⟨c, _, e, _, hnorm, _⟩
  · let ι : K →+* ℂ := Complex.ofRealHom.comp (e.toRingHom.comp (toCompletionHom v))
    have hι : ∀ x : K, v x = ‖ι x‖ ^ c := fun x ↦ by
      rw [← norm_toCompletionHom v x, hnorm (toCompletionHom v x)]
      simp [ι]
    exact ⟨ι, by rw [← hexp_eq c ι hι]; exact hι⟩
  · let ι : K →+* ℂ := e.toRingHom.comp (toCompletionHom v)
    have hι : ∀ x : K, v x = ‖ι x‖ ^ c := fun x ↦ by
      rw [← norm_toCompletionHom v x, hnorm (toCompletionHom v x)]
      rfl
    exact ⟨ι, by rw [← hexp_eq c ι hι]; exact hι⟩

/-- **Power triangle inequality**: if `v : AbsoluteValue K ℝ` satisfies `1 < v 2`, then for
`c = Real.log (v 2) / Real.log 2`, `x ↦ v x ^ c⁻¹` satisfies the usual triangle inequality
`v (x + y) ^ c⁻¹ ≤ v x ^ c⁻¹ + v y ^ c⁻¹`. -/
theorem rpow_add_le_of_one_lt_apply_two {K : Type*} [Field K] (v : AbsoluteValue K ℝ)
    (hv : 1 < v (2 : K)) (x y : K) :
    v (x + y) ^ (Real.log (v (2 : K)) / Real.log 2)⁻¹ ≤
      v x ^ (Real.log (v (2 : K)) / Real.log 2)⁻¹ +
        v y ^ (Real.log (v (2 : K)) / Real.log 2)⁻¹ := by
  obtain ⟨ι, hι⟩ := exists_ringHom_complex_apply_eq_norm_rpow v hv
  set c : ℝ := Real.log (v (2 : K)) / Real.log 2
  have hc_pos : 0 < c := div_pos (Real.log_pos hv) (Real.log_pos one_lt_two)
  have hrpow : ∀ z : K, v z ^ c⁻¹ = ‖ι z‖ := fun z ↦ by
    rw [hι z, Real.rpow_rpow_inv (norm_nonneg _) hc_pos.ne']
  rw [hrpow (x + y), hrpow x, hrpow y, map_add]
  exact norm_add_le (ι x) (ι y)

end AbsoluteValue

namespace AdelicCurve

section DifferenceBound

variable {K Ω : Type*} [Field K] [MeasurableSpace Ω]

/-- **Unified difference bound**: on any adelic curve `X`, every `ω : Ω` and `x, y : K` satisfy
`X.absVal ω (x - y) ≤ (2 : ℝ) ^ X.archExponent ω * max (X.absVal ω x) (X.absVal ω y)`. -/
theorem apply_sub_le_two_rpow_mul_max (X : AdelicCurve K Ω) (x y : K) (ω : Ω) :
    X.absVal ω (x - y) ≤ (2 : ℝ) ^ X.archExponent ω * max (X.absVal ω x) (X.absVal ω y) := by
  by_cases hω : ω ∈ X.nonarchSet
  · have hna : IsNonarchimedean (X.absVal ω) := X.isNonarchimedean_of_mem_nonarchSet hω
    rw [X.archExponent_eq_zero_of_mem_nonarchSet hω, Real.rpow_zero, one_mul, sub_eq_add_neg]
    simpa only [(X.absVal ω).map_neg y] using hna x (-y)
  · have harch : ω ∈ X.archSet := by simpa [mem_archSet_iff, mem_nonarchSet_iff] using hω
    have hv2 : 1 < X.absVal ω (2 : K) := (X.mem_archSet_iff_one_lt_two).mp harch
    set c : ℝ := X.archExponent ω
    have hc_eq : c = Real.log (X.absVal ω (2 : K)) / Real.log 2 :=
      X.archExponent_eq_log_div_of_mem_archSet harch
    have hc_pos : 0 < c := X.archExponent_pos_of_mem_archSet harch
    have htri := AbsoluteValue.rpow_add_le_of_one_lt_apply_two (X.absVal ω) hv2 x (-y)
    rw [← hc_eq, ← sub_eq_add_neg, (X.absVal ω).map_neg y] at htri
    set M : ℝ := max (X.absVal ω x) (X.absVal ω y)
    have hM_nn : 0 ≤ M := le_max_of_le_left ((X.absVal ω).nonneg x)
    have hx_le : X.absVal ω x ^ c⁻¹ ≤ M ^ c⁻¹ :=
      Real.rpow_le_rpow ((X.absVal ω).nonneg x) (le_max_left _ _) (inv_nonneg.mpr hc_pos.le)
    have hy_le : X.absVal ω y ^ c⁻¹ ≤ M ^ c⁻¹ :=
      Real.rpow_le_rpow ((X.absVal ω).nonneg y) (le_max_right _ _) (inv_nonneg.mpr hc_pos.le)
    have hpow_le : X.absVal ω (x - y) ^ c⁻¹ ≤ 2 * M ^ c⁻¹ := by linarith
    have hrhs := Real.rpow_le_rpow (Real.rpow_nonneg ((X.absVal ω).nonneg _) _) hpow_le hc_pos.le
    rw [Real.rpow_inv_rpow ((X.absVal ω).nonneg _) hc_pos.ne',
      Real.mul_rpow zero_le_two (Real.rpow_nonneg hM_nn _),
      Real.rpow_inv_rpow hM_nn hc_pos.ne'] at hrhs
    exact hrhs

end DifferenceBound

/-! ### Properness, heights, normalization, and Northcott property -/

section ProperAndHeights

variable {K Ω : Type*} [Field K] [MeasurableSpace Ω]

/-- An adelic curve `X` is **proper** if the product formula holds in logarithmic integral form:
`∫ ω, Real.log (X.absVal ω a) ∂X.measure = 0` for all `a ≠ 0`. -/
@[mk_iff]
class IsProper (X : AdelicCurve K Ω) : Prop where
  /-- The logarithmic product formula holds for every nonzero element `a : K`. -/
  integral_log_eq_zero : ∀ a : K, a ≠ 0 → ∫ ω, Real.log (X.absVal ω a) ∂X.measure = 0

attribute [simp, grind =] isProper_iff

/-- Propositional unfolding equation for `AdelicCurve.IsProper`. -/
theorem isProper_def (X : AdelicCurve K Ω) :
    X.IsProper = (∀ a : K, a ≠ 0 → ∫ ω, Real.log (X.absVal ω a) ∂X.measure = 0) :=
  propext (isProper_iff X)

/-- The **logarithmic height** of `x : K` on an adelic curve `X`:
`h_X(x) = ∫ ω, Real.posLog (X.absVal ω x) ∂X.measure`. -/
noncomputable def logHeight (X : AdelicCurve K Ω) (x : K) : ℝ :=
  ∫ ω, Real.posLog (X.absVal ω x) ∂X.measure

/-- Defining equation of `AdelicCurve.logHeight`. -/
theorem logHeight_def (X : AdelicCurve K Ω) (x : K) :
    X.logHeight x = ∫ ω, Real.posLog (X.absVal ω x) ∂X.measure := rfl

/-- Integrability of `ω ↦ Real.posLog (X.absVal ω x)` with respect to `X.measure` for all
`x : K`. -/
theorem integrable_posLog_absVal (X : AdelicCurve K Ω) (x : K) :
    Integrable (fun ω ↦ Real.posLog (X.absVal ω x)) X.measure := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [map_zero, Real.posLog_zero]
    exact integrable_zero Ω ℝ X.measure
  · simp_rw [Real.posLog_apply]
    exact (X.integrable_log hx).pos_part.congr (ae_of_all _ fun ω ↦ max_comm _ _)

/-- The logarithmic height is everywhere nonnegative. -/
theorem logHeight_nonneg (X : AdelicCurve K Ω) (x : K) : 0 ≤ X.logHeight x :=
  integral_nonneg fun _ ↦ Real.posLog_nonneg

/-- The logarithmic height of `0` is `0`. -/
@[simp]
theorem logHeight_zero (X : AdelicCurve K Ω) : X.logHeight 0 = 0 := by
  simp [logHeight_def]

/-- The logarithmic height of `1` is `0`. -/
@[simp]
theorem logHeight_one (X : AdelicCurve K Ω) : X.logHeight 1 = 0 := by
  simp [logHeight_def]

/-- Negation preserves the logarithmic height. -/
@[simp]
theorem logHeight_neg (X : AdelicCurve K Ω) (x : K) : X.logHeight (-x) = X.logHeight x := by
  simp [logHeight_def]

/-- On a proper adelic curve, inversion preserves the logarithmic height. -/
theorem logHeight_inv (X : AdelicCurve K Ω) [hX : X.IsProper] (x : K) :
    X.logHeight x⁻¹ = X.logHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hsub : X.logHeight x - X.logHeight x⁻¹ = ∫ ω, Real.log (X.absVal ω x) ∂X.measure := by
      rw [logHeight_def, logHeight_def, ← integral_sub (X.integrable_posLog_absVal x)
        (X.integrable_posLog_absVal x⁻¹)]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [map_inv₀, Real.posLog_sub_posLog_inv]
    rw [hX.integral_log_eq_zero x hx] at hsub
    linarith

/-- Subadditivity of the logarithmic height under multiplication. -/
theorem logHeight_mul_le (X : AdelicCurve K Ω) (x y : K) :
    X.logHeight (x * y) ≤ X.logHeight x + X.logHeight y := by
  rw [logHeight_def, logHeight_def, logHeight_def, ← integral_add (X.integrable_posLog_absVal x)
    (X.integrable_posLog_absVal y)]
  refine integral_mono (X.integrable_posLog_absVal (x * y))
    ((X.integrable_posLog_absVal x).add (X.integrable_posLog_absVal y)) fun ω ↦ ?_
  dsimp only
  rw [map_mul]
  exact Real.posLog_mul

/-- Homogeneity of the logarithmic height under natural-number powers. -/
theorem logHeight_pow (X : AdelicCurve K Ω) (x : K) (n : ℕ) :
    X.logHeight (x ^ n) = n * X.logHeight x := by
  simp_rw [logHeight_def, map_pow, Real.posLog_pow, integral_const_mul]

/-- The logarithmic height of `2 : K` equals `Real.log 2 * ∫ ω, X.archExponent ω ∂X.measure`. -/
theorem logHeight_two_eq (X : AdelicCurve K Ω) :
    X.logHeight (2 : K) = Real.log 2 * ∫ ω, X.archExponent ω ∂X.measure := by
  rw [logHeight_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [archExponent_def, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']

/-- The **multiplicative height** of `x : K` on an adelic curve `X`:
`H_X(x) = Real.exp (X.logHeight x)`. -/
noncomputable def mulHeight (X : AdelicCurve K Ω) (x : K) : ℝ :=
  Real.exp (X.logHeight x)

/-- Defining equation of `AdelicCurve.mulHeight`. -/
theorem mulHeight_def (X : AdelicCurve K Ω) (x : K) :
    X.mulHeight x = Real.exp (X.logHeight x) := rfl

/-- The multiplicative height is always at least `1`. -/
theorem one_le_mulHeight (X : AdelicCurve K Ω) (x : K) : 1 ≤ X.mulHeight x :=
  Real.one_le_exp (X.logHeight_nonneg x)

/-- The multiplicative height is everywhere strictly positive. -/
theorem mulHeight_pos (X : AdelicCurve K Ω) (x : K) : 0 < X.mulHeight x :=
  Real.exp_pos (X.logHeight x)

/-- The multiplicative height of `0` is `1`. -/
@[simp] theorem mulHeight_zero (X : AdelicCurve K Ω) : X.mulHeight 0 = 1 := by simp [mulHeight_def]

/-- The multiplicative height of `1` is `1`. -/
@[simp] theorem mulHeight_one (X : AdelicCurve K Ω) : X.mulHeight 1 = 1 := by simp [mulHeight_def]

/-- Negation preserves the multiplicative height. -/
@[simp] theorem mulHeight_neg (X : AdelicCurve K Ω) (x : K) : X.mulHeight (-x) = X.mulHeight x := by
  simp [mulHeight_def]

/-- On a proper adelic curve, inversion preserves the multiplicative height. -/
theorem mulHeight_inv (X : AdelicCurve K Ω) [X.IsProper] (x : K) :
    X.mulHeight x⁻¹ = X.mulHeight x := by simp [mulHeight_def, X.logHeight_inv x]

/-- Submultiplicativity of the multiplicative height. -/
theorem mulHeight_mul_le (X : AdelicCurve K Ω) (x y : K) :
    X.mulHeight (x * y) ≤ X.mulHeight x * X.mulHeight y := by
  rw [mulHeight_def, mulHeight_def, mulHeight_def, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (X.logHeight_mul_le x y)

/-- Power homogeneity of the multiplicative height. -/
theorem mulHeight_pow (X : AdelicCurve K Ω) (x : K) (n : ℕ) :
    X.mulHeight (x ^ n) = X.mulHeight x ^ n := by
  rw [mulHeight_def, mulHeight_def, logHeight_pow, ← Real.exp_natCast_mul]

/-- Taking the logarithm of `X.mulHeight x` recovers `X.logHeight x`. -/
@[simp]
theorem log_mulHeight (X : AdelicCurve K Ω) (x : K) : Real.log (X.mulHeight x) = X.logHeight x :=
  Real.log_exp (X.logHeight x)

/-- An adelic curve `X` is **normalized** if `X.logHeight 2 ≤ Real.log 2`. -/
@[mk_iff]
class IsNormalized (X : AdelicCurve K Ω) : Prop where
  /-- The logarithmic height of `2 : K` is at most `Real.log 2`. -/
  logHeight_two_le : X.logHeight (2 : K) ≤ Real.log 2

attribute [simp, grind =] isNormalized_iff

/-- Propositional unfolding equation for `AdelicCurve.IsNormalized`. -/
theorem isNormalized_def (X : AdelicCurve K Ω) :
    X.IsNormalized = (X.logHeight (2 : K) ≤ Real.log 2) :=
  propext (isNormalized_iff X)

/-- An adelic curve `X` is normalized if and only if its total archimedean mass
`∫ ω, X.archExponent ω ∂X.measure` is at most `1`. -/
theorem isNormalized_iff_integral_archExponent_le_one (X : AdelicCurve K Ω) :
    X.IsNormalized ↔ ∫ ω, X.archExponent ω ∂X.measure ≤ 1 := by
  rw [isNormalized_iff, logHeight_two_eq]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact ⟨fun h ↦ (mul_le_iff_le_one_right hlog2).mp h,
    fun h ↦ (mul_le_iff_le_one_right hlog2).mpr h⟩

/-- An adelic curve `X` satisfies **Northcott's property** if every logarithmic height sublevel set
`{α : K | X.logHeight α ≤ C}` is finite. -/
@[mk_iff]
class HasNorthcott (X : AdelicCurve K Ω) : Prop where
  /-- Every logarithmic height sublevel set is finite. -/
  finite_logHeight_le : ∀ C : ℝ, {α : K | X.logHeight α ≤ C}.Finite

/-- Propositional unfolding equation for `AdelicCurve.HasNorthcott`. -/
theorem hasNorthcott_def (X : AdelicCurve K Ω) :
    X.HasNorthcott = ∀ C : ℝ, {α : K | X.logHeight α ≤ C}.Finite :=
  propext (hasNorthcott_iff X)

end ProperAndHeights

/-! ### Integral Liouville inequality -/

section Liouville

variable {K Ω : Type*} [Field K] [MeasurableSpace Ω]

private lemma integrable_posLog_sum (X : AdelicCurve K Ω) (α β : K) :
    Integrable (fun ω ↦
      Real.posLog (X.absVal ω (2 : K)) + Real.posLog (X.absVal ω α) +
        Real.posLog (X.absVal ω β)) X.measure :=
  ((X.integrable_posLog_absVal 2).add (X.integrable_posLog_absVal α)).add
    (X.integrable_posLog_absVal β)

private lemma log_absVal_sub_le_posLog_sum (X : AdelicCurve K Ω) {α β : K} (hαβ : α ≠ β)
    (ω : Ω) :
    Real.log (X.absVal ω (α - β)) ≤
      Real.posLog (X.absVal ω (2 : K)) + Real.posLog (X.absVal ω α) +
        Real.posLog (X.absVal ω β) := by
  have hsub_pos : 0 < X.absVal ω (α - β) := (X.absVal ω).pos (sub_ne_zero.mpr hαβ)
  have hmax_pos : 0 < max (X.absVal ω α) (X.absVal ω β) := by
    by_cases hα : α = 0
    · have hβ : β ≠ 0 := by rintro rfl; exact hαβ hα
      exact lt_max_of_lt_right ((X.absVal ω).pos hβ)
    · exact lt_max_of_lt_left ((X.absVal ω).pos hα)
  have h2_pos : 0 < (2 : ℝ) ^ X.archExponent ω := Real.rpow_pos_of_pos zero_lt_two _
  have hbound := X.apply_sub_le_two_rpow_mul_max α β ω
  have hlog : Real.log (X.absVal ω (α - β)) ≤
      X.archExponent ω * Real.log 2 + Real.log (max (X.absVal ω α) (X.absVal ω β)) := by
    calc
      Real.log (X.absVal ω (α - β))
        ≤ Real.log ((2 : ℝ) ^ X.archExponent ω * max (X.absVal ω α) (X.absVal ω β)) :=
          Real.log_le_log hsub_pos hbound
      _ = X.archExponent ω * Real.log 2 + Real.log (max (X.absVal ω α) (X.absVal ω β)) := by
          rw [Real.log_mul h2_pos.ne' hmax_pos.ne', Real.log_rpow zero_lt_two]
  have harch_eq : X.archExponent ω * Real.log 2 = Real.posLog (X.absVal ω (2 : K)) := by
    rw [archExponent_def, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  have hposMax : Real.log (max (X.absVal ω α) (X.absVal ω β)) ≤
      Real.posLog (X.absVal ω α) + Real.posLog (X.absVal ω β) := by
    have hlog_le : Real.log (max (X.absVal ω α) (X.absVal ω β)) ≤
        Real.posLog (max (X.absVal ω α) (X.absVal ω β)) := le_max_right _ _
    have hmax_le : Real.posLog (max (X.absVal ω α) (X.absVal ω β)) ≤
        Real.posLog (X.absVal ω α) + Real.posLog (X.absVal ω β) := by
      rcases le_total (X.absVal ω α) (X.absVal ω β) with hle | hle
      · rw [max_eq_right hle]
        linarith [Real.posLog_nonneg (x := X.absVal ω α)]
      · rw [max_eq_left hle]
        linarith [Real.posLog_nonneg (x := X.absVal ω β)]
    exact hlog_le.trans hmax_le
  linarith

/-- **Integral Liouville inequality (proper adelic curve)**: if `X` is proper, `α ≠ β`, and
`U : Set Ω` is measurable, then
`-(X.logHeight 2) - X.logHeight α - X.logHeight β` is at most
`∫ ω in U, Real.log (X.absVal ω (α - β)) ∂X.measure`. -/
theorem integral_log_sub_ge_of_isProper (X : AdelicCurve K Ω) [hX : X.IsProper]
    {α β : K} (hαβ : α ≠ β) {U : Set Ω} (hU : MeasurableSet U) :
    -(X.logHeight (2 : K)) - X.logHeight α - X.logHeight β ≤
      ∫ ω in U, Real.log (X.absVal ω (α - β)) ∂X.measure := by
  have hsub0 : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hint_log := X.integrable_log hsub0
  have hadd := integral_add_compl hU hint_log
  rw [hX.integral_log_eq_zero (α - β) hsub0] at hadd
  have hint_rhs := integrable_posLog_sum X α β
  have hmono_compl := setIntegral_mono_on hint_log.integrableOn hint_rhs.integrableOn hU.compl
    fun ω _ ↦ log_absVal_sub_le_posLog_sum X hαβ ω
  have hle_univ := setIntegral_le_integral (s := Uᶜ) hint_rhs (ae_of_all _ fun _ ↦
    add_nonneg (add_nonneg Real.posLog_nonneg Real.posLog_nonneg) Real.posLog_nonneg)
  have hsum_eq :
      ∫ ω, (Real.posLog (X.absVal ω (2 : K)) + Real.posLog (X.absVal ω α) +
          Real.posLog (X.absVal ω β)) ∂X.measure =
        X.logHeight (2 : K) + X.logHeight α + X.logHeight β := by
    rw [integral_add (f := fun ω ↦ Real.posLog (X.absVal ω 2) + Real.posLog (X.absVal ω α))
        (g := fun ω ↦ Real.posLog (X.absVal ω β))
        ((X.integrable_posLog_absVal 2).add (X.integrable_posLog_absVal α))
        (X.integrable_posLog_absVal β),
      integral_add (f := fun ω ↦ Real.posLog (X.absVal ω 2))
        (g := fun ω ↦ Real.posLog (X.absVal ω α))
        (X.integrable_posLog_absVal 2) (X.integrable_posLog_absVal α)]
    rfl
  linarith

/-- **Integral Liouville inequality (proper and normalized adelic curve)**: if `X` is proper and
normalized, `α ≠ β`, and `U : Set Ω` is measurable, then
`-Real.log 2 - X.logHeight α - X.logHeight β` is at most
`∫ ω in U, Real.log (X.absVal ω (α - β)) ∂X.measure`. -/
theorem integral_log_sub_ge (X : AdelicCurve K Ω) [X.IsProper] [hN : X.IsNormalized]
    {α β : K} (hαβ : α ≠ β) {U : Set Ω} (hU : MeasurableSet U) :
    -Real.log 2 - X.logHeight α - X.logHeight β ≤
      ∫ ω in U, Real.log (X.absVal ω (α - β)) ∂X.measure := by
  have h := X.integral_log_sub_ge_of_isProper hαβ hU
  linarith [hN.logHeight_two_le]

/-- Upper-bound formulation of the integral Liouville inequality on a proper normalized adelic
curve: `∫ ω in U, -Real.log (X.absVal ω (α - β)) ∂X.measure` is at most
`Real.log 2 + X.logHeight α + X.logHeight β`. -/
theorem setIntegral_neg_log_sub_le (X : AdelicCurve K Ω) [X.IsProper] [X.IsNormalized]
    {α β : K} (hαβ : α ≠ β) {U : Set Ω} (hU : MeasurableSet U) :
    ∫ ω in U, -Real.log (X.absVal ω (α - β)) ∂X.measure ≤
      Real.log 2 + X.logHeight α + X.logHeight β := by
  rw [integral_neg]
  linarith [X.integral_log_sub_ge hαβ hU]

end Liouville

end AdelicCurve

/-! ### Helper lemmas for finitely supported Dirac-sum measures -/

section DiscreteDiracSum

private lemma integrable_sum_dirac_of_support_subset {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {c : Ω → ℝ≥0∞} (hc : ∀ ω, c ω ≠ ⊤) {f : Ω → ℝ}
    {s : Finset Ω} (hs : f.support ⊆ (s : Set Ω)) :
    Integrable f (Measure.sum fun ω ↦ c ω • .dirac ω) := by
  refine ⟨Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac]
  rw [tsum_eq_sum (s := s)]
  · exact ENNReal.sum_lt_top.mpr fun ω _ ↦ ENNReal.mul_lt_top (hc ω).lt_top eNorm_lt_top
  · intro ω hω
    have hf0 : f ω = 0 := by by_contra hne; exact hω (hs hne)
    simp [hf0]

private lemma integral_sum_dirac_of_support_subset {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {c : Ω → ℝ≥0∞} (hc : ∀ ω, c ω ≠ ⊤) {f : Ω → ℝ}
    {s : Finset Ω} (hs : f.support ⊆ (s : Set Ω)) :
    ∫ ω, f ω ∂(Measure.sum fun ω ↦ c ω • .dirac ω) = ∑ ω ∈ s, (c ω).toReal * f ω := by
  rw [integral_sum_measure (integrable_sum_dirac_of_support_subset hc hs)]
  simp_rw [integral_smul_measure, integral_dirac, smul_eq_mul]
  exact tsum_eq_sum fun ω hω ↦ by
    have hf0 : f ω = 0 := by by_contra hne; exact hω (hs hne)
    simp [hf0]

end DiscreteDiracSum

/-! ### Canonical example 1: Number fields -/

namespace NumberField

/-- Discrete `⊤` measurable space on `InfinitePlace K ⊕ FinitePlace K`. -/
instance instMeasurableSpacePlaceSum (K : Type*) [Field K] [NumberField K] :
    MeasurableSpace (InfinitePlace K ⊕ FinitePlace K) := ⊤

/-- Every subset of `InfinitePlace K ⊕ FinitePlace K` is measurable. -/
instance instDiscreteMeasurableSpacePlaceSum (K : Type*) [Field K] [NumberField K] :
    DiscreteMeasurableSpace (InfinitePlace K ⊕ FinitePlace K) := ⟨fun _ ↦ trivial⟩

variable {K : Type*} [Field K] [NumberField K]

variable (K) in
private noncomputable def placeWeight : InfinitePlace K ⊕ FinitePlace K → ℝ≥0∞
  | Sum.inl v => (v.mult : ℝ≥0∞) / (Module.finrank ℚ K : ℝ≥0∞)
  | Sum.inr _ => (1 : ℝ≥0∞) / (Module.finrank ℚ K : ℝ≥0∞)

variable (K) in
private lemma placeWeight_ne_top (ω : InfinitePlace K ⊕ FinitePlace K) : placeWeight K ω ≠ ⊤ := by
  have hfin : (0 : ℝ≥0∞) < (Module.finrank ℚ K : ℝ≥0∞) := Nat.cast_pos.mpr Module.finrank_pos
  cases ω with
  | inl v => exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hfin.ne'
  | inr _ => exact ENNReal.div_ne_top ENNReal.one_ne_top hfin.ne'

variable (K) in
/-- The canonical **adelic curve of a number field** `K`, on `Ω = InfinitePlace K ⊕ FinitePlace K`
equipped with the discrete `⊤` σ-algebra, weights `v.mult / [K : ℚ]` at infinite places `v` and
`1 / [K : ℚ]` at finite places, and the canonical normalized absolute values. -/
noncomputable def adelicCurve : AdelicCurve K (InfinitePlace K ⊕ FinitePlace K) where
  measure := Measure.sum fun ω ↦
    (match ω with
    | Sum.inl v => (v.mult : ℝ≥0∞) / (Module.finrank ℚ K : ℝ≥0∞)
    | Sum.inr _ => (1 : ℝ≥0∞) / (Module.finrank ℚ K : ℝ≥0∞)) • .dirac ω
  absVal ω := match ω with | Sum.inl v => v.val | Sum.inr v => v.val
  measurable_log _ := Measurable.of_discrete
  integrable_log {a} ha := by
    classical
    refine ⟨Measurable.of_discrete.stronglyMeasurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_sum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac]
    let sInf : Finset (InfinitePlace K ⊕ FinitePlace K) :=
      (Finset.univ : Finset (InfinitePlace K)).map ⟨Sum.inl, Sum.inl_injective⟩
    let sFin : Finset (InfinitePlace K ⊕ FinitePlace K) :=
      (FinitePlace.hasFiniteMulSupport ha).toFinset.map ⟨Sum.inr, Sum.inr_injective⟩
    rw [tsum_eq_sum (s := sInf ∪ sFin)]
    · refine ENNReal.sum_lt_top.mpr fun ω _ ↦ ENNReal.mul_lt_top ?_ eNorm_lt_top
      have hfin : (Module.finrank ℚ K : ℝ≥0∞) ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
      cases ω with
      | inl v => exact ENNReal.div_lt_top (ENNReal.natCast_ne_top _) hfin
      | inr _ => exact ENNReal.div_lt_top ENNReal.one_ne_top hfin
    · intro ω hω
      cases ω with
      | inl v =>
        exact absurd (Finset.mem_union_left sFin
          (Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩)) hω
      | inr v =>
        have hv1 : v.val a = 1 := by
          rw [← FinitePlace.coe_apply]
          by_contra hne
          exact hω (Finset.mem_union_right sInf (Finset.mem_map.mpr
            ⟨v, (FinitePlace.hasFiniteMulSupport ha).mem_toFinset.mpr hne, rfl⟩))
        dsimp only
        rw [hv1, Real.log_one, eNorm_zero, smul_zero]

/-- Evaluation of `(NumberField.adelicCurve K).absVal` at an infinite place. -/
@[simp]
theorem adelicCurve_absVal_inl (v : InfinitePlace K) :
    (adelicCurve K).absVal (Sum.inl v) = v.val := rfl

/-- Evaluation of `(NumberField.adelicCurve K).absVal` at a finite place. -/
@[simp]
theorem adelicCurve_absVal_inr (v : FinitePlace K) :
    (adelicCurve K).absVal (Sum.inr v) = v.val := rfl

variable (K) in
private lemma adelicCurve_measure_eq_sum :
    (adelicCurve K).measure = Measure.sum fun ω ↦ placeWeight K ω • .dirac ω := rfl

private lemma support_fun_log_place_subset {a : K} (ha : a ≠ 0) (g : ℝ → ℝ) (hg0 : g 0 = 0) :
    (fun ω : InfinitePlace K ⊕ FinitePlace K ↦
      g (Real.log ((adelicCurve K).absVal ω a))).support ⊆
      (↑((Finset.univ : Finset (InfinitePlace K)).map
          ⟨(Sum.inl : InfinitePlace K → InfinitePlace K ⊕ FinitePlace K), Sum.inl_injective⟩) :
          Set (InfinitePlace K ⊕ FinitePlace K)) ∪
        ↑((FinitePlace.hasFiniteMulSupport ha).toFinset.map
          ⟨(Sum.inr : FinitePlace K → InfinitePlace K ⊕ FinitePlace K), Sum.inr_injective⟩) := by
  intro ω hω
  rw [Function.mem_support] at hω
  rw [Set.mem_union, Finset.mem_coe, Finset.mem_coe, Finset.mem_map, Finset.mem_map]
  cases ω with
  | inl v => exact Or.inl ⟨v, Finset.mem_univ v, rfl⟩
  | inr v =>
    refine Or.inr ⟨v, (FinitePlace.hasFiniteMulSupport ha).mem_toFinset.mpr ?_, rfl⟩
    intro hv1
    apply hω
    dsimp only at hv1
    rw [adelicCurve_absVal_inr, ← FinitePlace.coe_apply, hv1, Real.log_one, hg0]

variable (K) in
private lemma integral_adelicCurve_eq {a : K} (ha : a ≠ 0) (g : ℝ → ℝ) (hg0 : g 0 = 0) :
    ∫ ω, g (Real.log ((adelicCurve K).absVal ω a)) ∂(adelicCurve K).measure =
      ((∑ v : InfinitePlace K, (v.mult : ℝ) * g (Real.log (v a))) +
        ∑ᶠ v : FinitePlace K, g (Real.log (v a))) / (Module.finrank ℚ K : ℝ) := by
  classical
  let sInf : Finset (InfinitePlace K ⊕ FinitePlace K) :=
    (Finset.univ : Finset (InfinitePlace K)).map ⟨Sum.inl, Sum.inl_injective⟩
  let sFin0 : Finset (FinitePlace K) := (FinitePlace.hasFiniteMulSupport ha).toFinset
  let sFin : Finset (InfinitePlace K ⊕ FinitePlace K) := sFin0.map ⟨Sum.inr, Sum.inr_injective⟩
  have hsub : (fun ω : InfinitePlace K ⊕ FinitePlace K ↦
      g (Real.log ((adelicCurve K).absVal ω a))).support ⊆ ↑(sInf ∪ sFin) := by
    simpa only [Finset.coe_union] using support_fun_log_place_subset ha g hg0
  rw [adelicCurve_measure_eq_sum, integral_sum_dirac_of_support_subset (placeWeight_ne_top K) hsub]
  have hdisj : Disjoint sInf sFin := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rw [Finset.mem_map] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have h1 : ∑ v : InfinitePlace K, (placeWeight K (Sum.inl v)).toReal *
      g (Real.log ((adelicCurve K).absVal (Sum.inl v) a)) =
      (∑ v : InfinitePlace K, (v.mult : ℝ) * g (Real.log (v a))) /
        (Module.finrank ℚ K : ℝ) := by
    simp only [placeWeight, ENNReal.toReal_div, ENNReal.toReal_natCast, adelicCurve_absVal_inl,
      InfinitePlace.coe_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  have h2 : ∑ v ∈ sFin0, (placeWeight K (Sum.inr v)).toReal *
      g (Real.log ((adelicCurve K).absVal (Sum.inr v) a)) =
      (∑ᶠ v : FinitePlace K, g (Real.log (v a))) / (Module.finrank ℚ K : ℝ) := by
    simp only [placeWeight, one_div, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      adelicCurve_absVal_inr, FinitePlace.coe_apply, inv_mul_eq_div, ← Finset.sum_div]
    congr 1
    refine (finsum_eq_sum_of_support_subset _ fun v hv ↦ ?_).symm
    rw [Function.mem_support] at hv
    rw [Finset.mem_coe]
    refine (FinitePlace.hasFiniteMulSupport ha).mem_toFinset.mpr fun hv1 ↦ hv ?_
    dsimp only at hv1
    rw [← FinitePlace.coe_apply, hv1, Real.log_one, hg0]
  rw [h1, h2, add_div]

variable (K) in
/-- The canonical adelic curve of a number field `K` is proper (product formula). -/
theorem isProper_adelicCurve : (adelicCurve K).IsProper := by
  refine ⟨fun a ha ↦ ?_⟩
  have heq := integral_adelicCurve_eq K ha id rfl
  dsimp only [id_eq] at heq
  rw [heq]
  have hprod := prod_abs_eq_one ha
  have hlog := congrArg Real.log hprod
  have hinf_pos : ∀ v : InfinitePlace K, v a ^ v.mult ≠ 0 := fun v ↦
    pow_ne_zero v.mult (InfinitePlace.pos_iff.mpr ha).ne'
  have hfin_pos : ∀ v : FinitePlace K, 0 < v a := fun v ↦ FinitePlace.pos_iff.mpr ha
  have hfin_ne : (∏ᶠ v : FinitePlace K, v a) ≠ 0 :=
    right_ne_zero_of_mul (hprod.trans_ne one_ne_zero)
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hinf_pos v) hfin_ne,
    Real.log_prod fun v _ ↦ hinf_pos v, Real.log_finprod hfin_pos, Real.log_one] at hlog
  have hinf_sum : ∑ v : InfinitePlace K, Real.log (v a ^ v.mult) =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.log (v a) :=
    Finset.sum_congr rfl fun v _ ↦ Real.log_pow _ _
  rw [hinf_sum] at hlog
  simp [hlog]

/-- Instance registering properness of `NumberField.adelicCurve K`. -/
instance instIsProperAdelicCurve : (adelicCurve K).IsProper := isProper_adelicCurve K

variable (K) in
/-- On `NumberField.adelicCurve K`, the adelic logarithmic height equals
`NumberField.absLogHeight₁`. -/
theorem logHeight_adelicCurve_eq (x : K) :
    (adelicCurve K).logHeight x = NumberField.absLogHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [AdelicCurve.logHeight_def]
    simp_rw [Real.posLog_apply]
    rw [integral_adelicCurve_eq K hx (fun y ↦ max 0 y) (max_self 0)]
    simp_rw [← Real.posLog_apply]
    rw [NumberField.absLogHeight₁_eq_div, NumberField.logHeight₁_eq]

variable (K) in
/-- The canonical adelic curve of a number field `K` is normalized (`h(2) ≤ log 2`). -/
theorem isNormalized_adelicCurve : (adelicCurve K).IsNormalized := by
  rw [AdelicCurve.isNormalized_iff, logHeight_adelicCurve_eq,
    show (2 : K) = ((2 : ℕ) : K) from (Nat.cast_two).symm, NumberField.absLogHeight₁_natCast]
  simp

/-- Instance registering normalization of `NumberField.adelicCurve K`. -/
instance instIsNormalizedAdelicCurve : (adelicCurve K).IsNormalized := isNormalized_adelicCurve K

variable (K) in
/-- The canonical adelic curve of a number field `K` satisfies Northcott's property. -/
theorem hasNorthcott_adelicCurve : (adelicCurve K).HasNorthcott := by
  rw [AdelicCurve.hasNorthcott_iff]
  intro C
  have hfin_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have heq : {α : K | (adelicCurve K).logHeight α ≤ C} =
      {α : K | Height.logHeight₁ α ≤ C * (Module.finrank ℚ K : ℝ)} := by
    ext α
    simp only [Set.mem_ofPred_eq, logHeight_adelicCurve_eq, NumberField.absLogHeight₁_eq_div,
      div_le_iff₀ hfin_pos]
  rw [heq]
  exact NumberField.finite_setOfPred_logHeight₁_le K (C * (Module.finrank ℚ K : ℝ))

/-- Instance registering Northcott's property for `NumberField.adelicCurve K`. -/
instance instHasNorthcottAdelicCurve : (adelicCurve K).HasNorthcott := hasNorthcott_adelicCurve K

/-- Over `ℚ`, `[ℚ : ℚ] = 1` and the unique infinite place is real of multiplicity `1`, so
`(NumberField.adelicCurve ℚ).measure` is the counting measure on
`InfinitePlace ℚ ⊕ FinitePlace ℚ`. -/
theorem adelicCurve_rat_measure_apply (s : Set (InfinitePlace ℚ ⊕ FinitePlace ℚ)) :
    (adelicCurve ℚ).measure s = Measure.count s := by
  have hwt : ∀ ω : InfinitePlace ℚ ⊕ FinitePlace ℚ, placeWeight ℚ ω = 1 := by
    rintro (v | v)
    · rw [placeWeight, Subsingleton.elim v Rat.infinitePlace,
        Rat.isReal_infinitePlace.mult_eq_one, Module.finrank_self]
      simp
    · rw [placeWeight, Module.finrank_self]
      simp
  have hmeas : (adelicCurve ℚ).measure = Measure.count := by
    rw [adelicCurve_measure_eq_sum]
    simp_rw [hwt, one_smul]
    rfl
  rw [hmeas]

end NumberField

/-! ### Canonical example 2: Rational function fields -/

namespace RatFunc

open TauCeti

/-- Discrete `⊤` measurable space on `TauCeti.Place k (RatFunc k)`. -/
instance instMeasurableSpacePlace (k : Type*) [Field k] :
    MeasurableSpace (Place k (RatFunc k)) := ⊤

/-- Every subset of `TauCeti.Place k (RatFunc k)` is measurable. -/
instance instDiscreteMeasurableSpacePlace (k : Type*) [Field k] :
    DiscreteMeasurableSpace (Place k (RatFunc k)) := ⟨fun _ ↦ trivial⟩

private lemma count_eq_sum_one_dirac (Ω : Type*) [MeasurableSpace Ω] :
    (Measure.count : Measure Ω) = Measure.sum fun ω ↦ (1 : ℝ≥0∞) • .dirac ω := by
  simp_rw [one_smul]; rfl

private lemma support_fun_log_ratFunc_subset {k : Type*} [Field k] {f : RatFunc k}
    (hf : f ≠ 0) (g : ℝ → ℝ) (hg0 : g 0 = 0) :
    (fun P : Place k (RatFunc k) ↦ g (Real.log (P.absVal f))).support ⊆
      ↑((IsFunctionField.ratFunc k).finite_setOf_absVal_ne_one hf).toFinset := by
  intro P hP
  rw [Function.mem_support] at hP
  rw [Finset.mem_coe, Set.Finite.mem_toFinset]
  intro hP1
  exact hP (by simp [hP1, hg0])

section GeneralField

variable (k : Type*) [Field k]

/-- The canonical **adelic curve of the rational function field** `RatFunc k`, on
`Ω = TauCeti.Place k (RatFunc k)` equipped with the discrete `⊤` σ-algebra, counting measure
`Measure.count`, and normalized place absolute values `TauCeti.Place.absVal`. -/
noncomputable def adelicCurve : AdelicCurve (RatFunc k) (Place k (RatFunc k)) where
  measure := Measure.count
  absVal := Place.absVal
  measurable_log _ := Measurable.of_discrete
  integrable_log {f} hf := by
    classical
    rw [integrable_count_iff]
    refine summable_of_ne_finset_zero
      (s := ((IsFunctionField.ratFunc k).finite_setOf_absVal_ne_one hf).toFinset) fun P hP ↦ ?_
    have h1 : P.absVal f = 1 := by
      by_contra hne
      exact hP ((Set.Finite.mem_toFinset _).mpr hne)
    simp [h1]

/-- Evaluation of `(RatFunc.adelicCurve k).absVal`. -/
@[simp]
theorem adelicCurve_absVal (P : Place k (RatFunc k)) :
    (adelicCurve k).absVal P = P.absVal := rfl

/-- The measure of `RatFunc.adelicCurve k` is `Measure.count`. -/
@[simp]
theorem adelicCurve_measure : (adelicCurve k).measure = Measure.count := rfl

/-- The canonical adelic curve of `RatFunc k` is proper (product formula). -/
theorem isProper_adelicCurve : (adelicCurve k).IsProper := by
  refine ⟨fun f hf ↦ ?_⟩
  rw [adelicCurve_measure, count_eq_sum_one_dirac]
  simp_rw [adelicCurve_absVal]
  have hsupp := support_fun_log_ratFunc_subset hf id rfl
  dsimp only [id_eq] at hsupp
  rw [integral_sum_dirac_of_support_subset (fun _ ↦ ENNReal.one_ne_top) hsupp]
  simp_rw [ENNReal.toReal_one, one_mul]
  rw [← finsum_eq_sum_of_support_subset _ hsupp,
    ← Real.log_finprod (fun P : Place k (RatFunc k) ↦ P.absVal.pos hf),
    (IsFunctionField.ratFunc k).finprod_absVal_eq_one hf, Real.log_one]

/-- Instance registering properness of `RatFunc.adelicCurve k`. -/
instance instIsProperAdelicCurve : (adelicCurve k).IsProper := isProper_adelicCurve k

/-- The archimedean locus of `RatFunc.adelicCurve k` is empty: every place is nonarchimedean. -/
theorem archSet_adelicCurve_eq_empty : (adelicCurve k).archSet = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun P hP ↦
    ((adelicCurve k).mem_archSet_iff.mp hP) P.isNonarchimedean_absVal

/-- On `RatFunc.adelicCurve k`, the adelic logarithmic height equals `Height.logHeight₁`. -/
theorem logHeight_adelicCurve_eq (f : RatFunc k) :
    (adelicCurve k).logHeight f = Height.logHeight₁ f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [AdelicCurve.logHeight_def, adelicCurve_measure, count_eq_sum_one_dirac]
    simp_rw [adelicCurve_absVal, Real.posLog_apply]
    have hsupp := support_fun_log_ratFunc_subset hf (fun y ↦ max 0 y) (max_self 0)
    rw [integral_sum_dirac_of_support_subset (fun _ ↦ ENNReal.one_ne_top) hsupp]
    simp_rw [ENNReal.toReal_one, one_mul]
    rw [← finsum_eq_sum_of_support_subset _ hsupp]
    simp_rw [← Real.posLog_apply]
    rw [(IsFunctionField.ratFunc k).logHeight₁_eq_finsum]
    exact finsum_congr fun P ↦ P.posLog_absVal f

/-- The canonical adelic curve of `RatFunc k` is normalized (`h(2) = 0 ≤ log 2`). -/
theorem isNormalized_adelicCurve : (adelicCurve k).IsNormalized := by
  have h2 : (2 : RatFunc k) = RatFunc.C (2 : k) := (map_ofNat (RatFunc.C : k →+* RatFunc k) 2).symm
  rw [AdelicCurve.isNormalized_iff, logHeight_adelicCurve_eq, h2, RatFunc.logHeight₁_C]
  exact (Real.log_pos one_lt_two).le

/-- Instance registering normalization of `RatFunc.adelicCurve k`. -/
instance instIsNormalizedAdelicCurve : (adelicCurve k).IsNormalized := isNormalized_adelicCurve k

end GeneralField

/-- Over `ℚ`, `RatFunc.adelicCurve ℚ` fails Northcott's property because the constant subfield
`ℚ` is infinite and all constants have height `0`. -/
theorem not_hasNorthcott_adelicCurve_rat : ¬ (adelicCurve ℚ).HasNorthcott := by
  intro hN
  have hfin : {f : RatFunc ℚ | (adelicCurve ℚ).logHeight f ≤ 0}.Finite :=
    hN.finite_logHeight_le 0
  have hsub : Set.range (RatFunc.C : ℚ → RatFunc ℚ) ⊆
      {f : RatFunc ℚ | (adelicCurve ℚ).logHeight f ≤ 0} := by
    rintro _ ⟨q, rfl⟩
    rw [Set.mem_ofPred_eq, logHeight_adelicCurve_eq, RatFunc.logHeight₁_C]
  exact (Set.infinite_range_of_injective RatFunc.C_injective) (hfin.subset hsub)

end RatFunc
