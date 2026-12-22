module

public import PaperLib.Probability.Decision.RiskMeasure

import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Atom-Free Random Variables, Tail Conditional Expectation, and Convexity Transfer

This module develops measure-theoretic and convex-analytic properties of atom-free real random
variables and Rockafellar–Uryasev / Expected Shortfall ($\mathrm{CVaR}$) functionals:

1. **Atom-free random variables (`ProbabilityTheory.IsAtomFreeRV`)**: pushforward singleton-nullness
   `NullSingletonClass (P.map Y)`, pointwise fiber characterization `{ω | Y ω = c}`, invariance
   under deterministic constant shifts, and congruence under almost-everywhere equality.
2. **Atom-free quantile level-crossing and tail conditional expectation**: exact quantile
   level-crossing probabilities and the tail integral / conditional tail expectation formulas for
   Expected Shortfall (`ProbabilityTheory.rvExpectedShortfall_eq_tail_integral_atomFree`,
   `ProbabilityTheory.rvExpectedShortfall_eq_measureReal_inv_mul_tail_integral`,
   `ProbabilityTheory.rvExpectedShortfall_eq_setAverage`) under `NullSingletonClass (P.map Q)`.
3. **Convexity transfer**: transferring almost-everywhere convexity of a parameterized loss family
   `z ↦ Q z ω` on a convex set `s` jointly to `ProbabilityTheory.rockafellarUryasevObj` on
   `Set.univ ×ˢ s` and to `ProbabilityTheory.rvExpectedShortfall` on `s`.
4. **Continuous and atomic examples**: on `[0, 1]` with restricted Lebesgue measure,
   `id` is atom-free with `VaR_τ(id) = τ` and `ES_τ(id) = (1 + τ) / 2`; on `Fin 2` with uniform
   measure, constant and two-point losses have atoms and violate the tail-integral identities.

## Main declarations

* `ProbabilityTheory.IsAtomFreeRV`, `ProbabilityTheory.isAtomFreeRV_def`,
  `ProbabilityTheory.isAtomFreeRV_iff`, `ProbabilityTheory.IsAtomFreeRV.nullSingletonClass_map`,
  `ProbabilityTheory.nullSingletonClass_map_iff_measure_eq_zero`,
  `ProbabilityTheory.isAtomFreeRV_iff_measure_eq_zero`,
  `ProbabilityTheory.isAtomFreeRV_add_const`, `ProbabilityTheory.isAtomFreeRV_sub_const`,
  `ProbabilityTheory.isAtomFreeRV_congr_ae`, `ProbabilityTheory.IsAtomFreeRV.congr_ae`.
* `ProbabilityTheory.measureReal_Ici_eq_one_sub_cdf_map`,
  `ProbabilityTheory.cdf_map_rvValueAtRisk_eq`,
  `ProbabilityTheory.measureReal_Iic_rvValueAtRisk_eq`,
  `ProbabilityTheory.measureReal_Ici_rvValueAtRisk_eq`,
  `ProbabilityTheory.rvExpectedShortfall_eq_tail_integral_atomFree`,
  `ProbabilityTheory.rvExpectedShortfall_eq_measureReal_inv_mul_tail_integral`,
  `ProbabilityTheory.rvExpectedShortfall_eq_setAverage`.
* `ProbabilityTheory.convexOn_rockafellarUryasevObj_joint`,
  `ProbabilityTheory.convexOn_rvExpectedShortfall_of_ae_convexOn`.
* `ProbabilityTheory.isAtomFreeRV_id_unitInterval`,
  `ProbabilityTheory.rvValueAtRisk_id_unitInterval`,
  `ProbabilityTheory.rvExpectedShortfall_id_unitInterval`,
  `ProbabilityTheory.not_isAtomFreeRV_const`,
  `ProbabilityTheory.rvExpectedShortfall_ne_tail_integral_uniformOn_fin2`.

## References

* Sundar Ganesh, Fabio Nobile, *Gradient-based optimisation of the conditional-value-at-risk
  using the multi-level Monte Carlo method*, arXiv:2210.03485 (2022) (source licensed under CC
  BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Atom-free real random variables -/

section AtomFreeRV

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real random variable `Y : Ω → ℝ` is **atom-free** under `P` if its pushforward law
`P.map Y` assigns measure zero to every singleton (`MeasureTheory.NullSingletonClass`). -/
def IsAtomFreeRV (P : Measure Ω) (Y : Ω → ℝ) : Prop := NullSingletonClass (P.map Y)

/-- Definitional equality for `ProbabilityTheory.IsAtomFreeRV`. -/
lemma isAtomFreeRV_def (P : Measure Ω) (Y : Ω → ℝ) :
    IsAtomFreeRV P Y = NullSingletonClass (P.map Y) := by rfl

/-- Equivalence characterization of `ProbabilityTheory.IsAtomFreeRV`. -/
@[simp, grind =] lemma isAtomFreeRV_iff {P : Measure Ω} {Y : Ω → ℝ} :
    IsAtomFreeRV P Y ↔ NullSingletonClass (P.map Y) := by rfl

/-- Extract the pushforward `MeasureTheory.NullSingletonClass` instance from `IsAtomFreeRV`. -/
lemma IsAtomFreeRV.nullSingletonClass_map {P : Measure Ω} {Y : Ω → ℝ} (hY : IsAtomFreeRV P Y) :
    NullSingletonClass (P.map Y) := hY

/-- For a `P`-almost-everywhere measurable real function `Y`, `NullSingletonClass (P.map Y)` holds
if and only if every fiber `{ω | Y ω = c}` has `P`-measure zero. -/
theorem nullSingletonClass_map_iff_measure_eq_zero {P : Measure Ω} {Y : Ω → ℝ}
    (hY : AEMeasurable Y P) : NullSingletonClass (P.map Y) ↔ ∀ c : ℝ, P {ω | Y ω = c} = 0 := by
  refine ⟨fun h c ↦ ?_, fun h ↦ ⟨fun c ↦ ?_⟩⟩
  · have hsingle : (P.map Y) {c} = 0 := h.measure_singleton c
    rwa [Measure.map_apply_of_aemeasurable hY (measurableSet_singleton c)] at hsingle
  · rw [Measure.map_apply_of_aemeasurable hY (measurableSet_singleton c)]
    exact h c

/-- For a `P`-almost-everywhere measurable real function `Y`, `IsAtomFreeRV P Y` holds if and only
if every fiber `{ω | Y ω = c}` has `P`-measure zero. -/
theorem isAtomFreeRV_iff_measure_eq_zero {P : Measure Ω} {Y : Ω → ℝ} (hY : AEMeasurable Y P) :
    IsAtomFreeRV P Y ↔ ∀ c : ℝ, P {ω | Y ω = c} = 0 :=
  isAtomFreeRV_iff.trans (nullSingletonClass_map_iff_measure_eq_zero hY)

/-- Adding a deterministic constant to an atom-free random variable preserves `IsAtomFreeRV`. -/
theorem isAtomFreeRV_add_const {P : Measure Ω} {Y : Ω → ℝ} (hY : IsAtomFreeRV P Y) (θ : ℝ) :
    IsAtomFreeRV P (fun ω ↦ Y ω + θ) := by
  rw [isAtomFreeRV_iff]
  by_cases hm : AEMeasurable Y P
  · have hadd : AEMeasurable (fun ω ↦ Y ω + θ) P := hm.add aemeasurable_const
    refine (nullSingletonClass_map_iff_measure_eq_zero hadd).mpr fun c ↦ ?_
    have hpre : {ω | Y ω + θ = c} = {ω | Y ω = c - θ} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact eq_sub_iff_add_eq.symm
    rw [hpre]
    exact (nullSingletonClass_map_iff_measure_eq_zero hm).mp hY.nullSingletonClass_map (c - θ)
  · by_cases hP : P = 0
    · subst hP
      rw [Measure.map_zero]
      exact ⟨fun _ ↦ rfl⟩
    · exfalso
      have hdir := Measure.map_of_not_aemeasurable_of_ne_zero hm hP
      have hsing := hY.nullSingletonClass_map.measure_singleton Classical.ofNonempty
      rw [hdir, Measure.dirac_apply_of_mem (Set.mem_singleton _)] at hsing
      exact one_ne_zero hsing

/-- Subtracting a deterministic constant from an atom-free random variable preserves
`IsAtomFreeRV`. -/
theorem isAtomFreeRV_sub_const {P : Measure Ω} {Y : Ω → ℝ} (hY : IsAtomFreeRV P Y) (θ : ℝ) :
    IsAtomFreeRV P (fun ω ↦ Y ω - θ) := by
  simpa only [sub_eq_add_neg] using isAtomFreeRV_add_const hY (-θ)

/-- `IsAtomFreeRV` is invariant under `P`-almost-everywhere equality. -/
theorem isAtomFreeRV_congr_ae {P : Measure Ω} {X Y : Ω → ℝ} (hXY : X =ᵐ[P] Y) :
    IsAtomFreeRV P X ↔ IsAtomFreeRV P Y := by
  rw [isAtomFreeRV_iff, isAtomFreeRV_iff, Measure.map_congr hXY]

/-- Dot-notation transfer of `IsAtomFreeRV` along `P`-almost-everywhere equality. -/
theorem IsAtomFreeRV.congr_ae {P : Measure Ω} {X Y : Ω → ℝ} (hX : IsAtomFreeRV P X)
    (hXY : X =ᵐ[P] Y) : IsAtomFreeRV P Y :=
  (isAtomFreeRV_congr_ae hXY).mp hX

end AtomFreeRV

/-! ### Atom-free quantile level-crossing and conditional tail expectation for Expected Shortfall -/

section AtomFreeCVaR

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For an `AEMeasurable` atom-free random variable `Q` on a probability space, the upper-tail
probability `P.real {ω | θ ≤ Q ω}` equals `1 - cdf (P.map Q) θ` for every threshold `θ : ℝ`. -/
theorem measureReal_Ici_eq_one_sub_cdf_map {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → ℝ} (hQ_meas : AEMeasurable Q P) (hQ_atom : NullSingletonClass (P.map Q)) (θ : ℝ) :
    P.real {ω | θ ≤ Q ω} = 1 - cdf (P.map Q) θ := by
  have hprob : IsProbabilityMeasure (P.map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ_meas).mpr ‹_›
  have hpre : {ω | θ ≤ Q ω} = Q ⁻¹' Set.Ici θ := rfl
  rw [hpre, ← map_measureReal_apply_of_aemeasurable hQ_meas measurableSet_Ici,
    ← measureReal_congr (Ioi_ae_eq_Ici (μ := P.map Q) (a := θ)),
    Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- For an atom-free random variable `Q` on a probability space and `τ ∈ Set.Ioo 0 1`, the
cumulative distribution function of `P.map Q` at `rvValueAtRisk P τ Q` equals `τ`. -/
theorem cdf_map_rvValueAtRisk_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → ℝ} (hQ_meas : AEMeasurable Q P) (hQ_atom : NullSingletonClass (P.map Q))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) : cdf (P.map Q) (rvValueAtRisk P τ Q) = τ := by
  have hprob : IsProbabilityMeasure (P.map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ_meas).mpr ‹_›
  rw [rvValueAtRisk_apply, valueAtRisk_apply, Measure.cdf_quantile_of_noAtoms (P.map Q) hτ.1 hτ.2]

/-- For an atom-free random variable `Q` on a probability space and `τ ∈ Set.Ioo 0 1`, the lower
level-crossing probability `P.real {ω | Q ω ≤ rvValueAtRisk P τ Q}` equals `τ`. -/
theorem measureReal_Iic_rvValueAtRisk_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → ℝ} (hQ_meas : AEMeasurable Q P) (hQ_atom : NullSingletonClass (P.map Q))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) : P.real {ω | Q ω ≤ rvValueAtRisk P τ Q} = τ := by
  have hpre : {ω | Q ω ≤ rvValueAtRisk P τ Q} = Q ⁻¹' Set.Iic (rvValueAtRisk P τ Q) := rfl
  rw [hpre, ← Measure.cdf_map P Q hQ_meas (rvValueAtRisk P τ Q)]
  exact cdf_map_rvValueAtRisk_eq hQ_meas hQ_atom hτ

/-- For an atom-free random variable `Q` on a probability space and `τ ∈ Set.Ioo 0 1`, the upper
tail probability `P.real {ω | rvValueAtRisk P τ Q ≤ Q ω}` equals `1 - τ`. -/
theorem measureReal_Ici_rvValueAtRisk_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → ℝ} (hQ_meas : AEMeasurable Q P) (hQ_atom : NullSingletonClass (P.map Q))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) : P.real {ω | rvValueAtRisk P τ Q ≤ Q ω} = 1 - τ := by
  rw [measureReal_Ici_eq_one_sub_cdf_map hQ_meas hQ_atom,
    cdf_map_rvValueAtRisk_eq hQ_meas hQ_atom hτ]

/-- **Tail integral representation of Expected Shortfall ($\mathrm{CVaR}$)**: for an integrable,
atom-free random variable `Q` on a probability space and `τ ∈ Set.Ioo 0 1`,
`rvExpectedShortfall P τ Q = (1 - τ)⁻¹ * ∫ ω in {ω | rvValueAtRisk P τ Q ≤ Q ω}, Q ω ∂P`. -/
theorem rvExpectedShortfall_eq_tail_integral_atomFree {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → ℝ} (hQ_int : Integrable Q P) (hQ_atom : NullSingletonClass (P.map Q))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    rvExpectedShortfall P τ Q =
      (1 - τ)⁻¹ * ∫ ω in {ω | rvValueAtRisk P τ Q ≤ Q ω}, Q ω ∂P := by
  set θ := rvValueAtRisk P τ Q
  set A : Set Ω := {ω | θ ≤ Q ω}
  have hQ_meas : AEMeasurable Q P := hQ_int.aemeasurable
  have hprob : IsProbabilityMeasure (P.map Q) :=
    (Measure.isProbabilityMeasure_map_iff hQ_meas).mpr ‹_›
  have hid_int : Integrable id (P.map Q) :=
    (integrable_map_measure aestronglyMeasurable_id hQ_meas).mpr hQ_int
  have hru := rockafellarUryasevObj_valueAtRisk hid_int hτ
  rw [rockafellarUryasevObj_apply, ← rvValueAtRisk_apply, ← rvExpectedShortfall_apply,
    integral_map hQ_meas (Continuous.aestronglyMeasurable (by fun_prop))] at hru
  have hind_eq : (fun ω ↦ max (Q ω - θ) 0) = A.indicator (fun ω ↦ Q ω - θ) := by
    ext ω
    simp only [A, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with h
    · exact max_eq_left (sub_nonneg.mpr h)
    · exact max_eq_right (sub_nonpos.mpr (not_le.mp h).le)
  have hA_null : NullMeasurableSet A P := nullMeasurableSet_le aemeasurable_const hQ_meas
  have hA_tail : P.real A = 1 - τ := measureReal_Ici_rvValueAtRisk_eq hQ_meas hQ_atom hτ
  have hint_sub : ∫ ω, max (Q ω - θ) 0 ∂P = (∫ ω in A, Q ω ∂P) - (1 - τ) * θ := by
    rw [hind_eq, integral_indicator₀ hA_null,
      integral_sub hQ_int.integrableOn (integrableOn_const (hs := measure_ne_top P A)),
      setIntegral_const, smul_eq_mul, hA_tail]
  have h1τ : 1 - τ ≠ 0 := (sub_pos.mpr hτ.2).ne'
  rw [← hru, hint_sub, mul_sub, inv_mul_cancel_left₀ h1τ]
  ring

/-- **Conditional expectation representation of Expected Shortfall ($\mathrm{CVaR}$)**:
`rvExpectedShortfall P τ Q` equals `(P.real A)⁻¹ * ∫ ω in A, Q ω ∂P` for the upper-tail event
`A = {ω | rvValueAtRisk P τ Q ≤ Q ω}`. -/
theorem rvExpectedShortfall_eq_measureReal_inv_mul_tail_integral {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : Ω → ℝ} (hQ_int : Integrable Q P)
    (hQ_atom : NullSingletonClass (P.map Q)) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    rvExpectedShortfall P τ Q =
      (P.real {ω | rvValueAtRisk P τ Q ≤ Q ω})⁻¹ *
        ∫ ω in {ω | rvValueAtRisk P τ Q ≤ Q ω}, Q ω ∂P := by
  rw [measureReal_Ici_rvValueAtRisk_eq hQ_int.aemeasurable hQ_atom hτ]
  exact rvExpectedShortfall_eq_tail_integral_atomFree hQ_int hQ_atom hτ

/-- Set-average conditional tail expectation form of
`rvExpectedShortfall_eq_tail_integral_atomFree`. -/
theorem rvExpectedShortfall_eq_setAverage {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Ω → ℝ} (hQ_int : Integrable Q P) (hQ_atom : NullSingletonClass (P.map Q))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    rvExpectedShortfall P τ Q = ⨍ ω in {ω | rvValueAtRisk P τ Q ≤ Q ω}, Q ω ∂P := by
  rw [setAverage_eq, smul_eq_mul]
  exact rvExpectedShortfall_eq_measureReal_inv_mul_tail_integral hQ_int hQ_atom hτ

end AtomFreeCVaR

/-! ### Convexity transfer from parameterized losses to Rockafellar–Uryasev and CVaR -/

section ConvexityTransfer

variable {Ω E : Type*} [MeasurableSpace Ω] [AddCommMonoid E] [Module ℝ E]

private lemma integrable_max_sub {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) (θ : ℝ) : Integrable (fun ω ↦ max (X ω - θ) 0) P :=
  (hX.sub (integrable_const θ)).sup (integrable_zero Ω ℝ P)

/-- **Joint convexity transfer to the Rockafellar–Uryasev objective**: if `Q : E → Ω → ℝ` is
`P`-integrable on a convex set `s : Set E` and `P`-almost surely convex in `z ∈ s`, then
`(θ, z) ↦ rockafellarUryasevObj (P.map (Q z)) τ θ` is jointly convex on `Set.univ ×ˢ s`. -/
theorem convexOn_rockafellarUryasevObj_joint {s : Set E} (hs : Convex ℝ s)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : E → Ω → ℝ} (hQ_int : ∀ z ∈ s, Integrable (Q z) P)
    (hQ_conv : ∀ᵐ ω ∂P, ConvexOn ℝ s (fun z ↦ Q z ω)) :
    ConvexOn ℝ (Set.univ ×ˢ s)
      (fun w : ℝ × E ↦ rockafellarUryasevObj (P.map (Q w.2)) τ w.1) := by
  refine ⟨convex_univ.prod hs, ?_⟩
  rintro ⟨θ₁, z₁⟩ ⟨_, hz₁⟩ ⟨θ₂, z₂⟩ ⟨_, hz₂⟩ a b ha hb hab
  have hz : a • z₁ + b • z₂ ∈ s := hs hz₁ hz₂ ha hb hab
  have h1τ : 0 ≤ (1 - τ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hτ.2).le
  have hmap : ∀ (θ : ℝ) {z : E}, z ∈ s →
      rockafellarUryasevObj (P.map (Q z)) τ θ = θ + (1 - τ)⁻¹ * ∫ ω, max (Q z ω - θ) 0 ∂P :=
    fun θ z hz' ↦ by
      rw [rockafellarUryasevObj_apply, integral_map (hQ_int z hz').aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))]
  have hae : (fun ω ↦ max (Q (a • z₁ + b • z₂) ω - (a * θ₁ + b * θ₂)) 0) ≤ᵐ[P]
      fun ω ↦ a * max (Q z₁ ω - θ₁) 0 + b * max (Q z₂ ω - θ₂) 0 := by
    filter_upwards [hQ_conv] with ω hω
    have hq := hω.2 hz₁ hz₂ ha hb hab
    simp only [smul_eq_mul] at hq
    have hsub : Q (a • z₁ + b • z₂) ω - (a * θ₁ + b * θ₂) ≤
        a * (Q z₁ ω - θ₁) + b * (Q z₂ ω - θ₂) := by linarith
    calc max (Q (a • z₁ + b • z₂) ω - (a * θ₁ + b * θ₂)) 0
        ≤ max (a * (Q z₁ ω - θ₁) + b * (Q z₂ ω - θ₂)) 0 := max_le_max_right 0 hsub
      _ ≤ max (a * (Q z₁ ω - θ₁)) 0 + max (b * (Q z₂ ω - θ₂)) 0 :=
          max_le ((add_le_add (le_max_left _ _) (le_max_left _ _)))
            (add_nonneg (le_max_right _ _) (le_max_right _ _))
      _ = a * max (Q z₁ ω - θ₁) 0 + b * max (Q z₂ ω - θ₂) 0 := by
          rw [mul_max_of_nonneg _ _ ha, mul_max_of_nonneg _ _ hb, mul_zero, mul_zero]
  have hint_le : ∫ ω, max (Q (a • z₁ + b • z₂) ω - (a * θ₁ + b * θ₂)) 0 ∂P ≤
      a * (∫ ω, max (Q z₁ ω - θ₁) 0 ∂P) + b * (∫ ω, max (Q z₂ ω - θ₂) 0 ∂P) := by
    have hint1 := integrable_max_sub (hQ_int z₁ hz₁) θ₁
    have hint2 := integrable_max_sub (hQ_int z₂ hz₂) θ₂
    have hintz := integrable_max_sub (hQ_int _ hz) (a * θ₁ + b * θ₂)
    calc ∫ ω, max (Q (a • z₁ + b • z₂) ω - (a * θ₁ + b * θ₂)) 0 ∂P
        ≤ ∫ ω, (a * max (Q z₁ ω - θ₁) 0 + b * max (Q z₂ ω - θ₂) 0) ∂P :=
          integral_mono_ae hintz ((hint1.const_mul a).add (hint2.const_mul b)) hae
      _ = a * (∫ ω, max (Q z₁ ω - θ₁) 0 ∂P) + b * (∫ ω, max (Q z₂ ω - θ₂) 0 ∂P) := by
          rw [integral_add (hint1.const_mul a) (hint2.const_mul b),
            integral_const_mul, integral_const_mul]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rw [hmap (a * θ₁ + b * θ₂) hz, hmap θ₁ hz₁, hmap θ₂ hz₂]
  have hmul := mul_le_mul_of_nonneg_left hint_le h1τ
  linarith

/-- **Convexity transfer to Expected Shortfall ($\mathrm{CVaR}$)**: if `Q : E → Ω → ℝ` is
`P`-integrable on a convex set `s : Set E` and `P`-almost surely convex in `z ∈ s`, then
`z ↦ rvExpectedShortfall P τ (Q z)` is convex on `s` for every `τ ∈ Set.Ioo 0 1`. -/
theorem convexOn_rvExpectedShortfall_of_ae_convexOn {s : Set E} (hs : Convex ℝ s)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : E → Ω → ℝ} (hQ_int : ∀ z ∈ s, Integrable (Q z) P)
    (hQ_conv : ∀ᵐ ω ∂P, ConvexOn ℝ s (fun z ↦ Q z ω)) :
    ConvexOn ℝ s (fun z ↦ rvExpectedShortfall P τ (Q z)) := by
  have hjoint := convexOn_rockafellarUryasevObj_joint hs hτ hQ_int hQ_conv
  refine ⟨hs, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  have hz : a • z₁ + b • z₂ ∈ s := hs hz₁ hz₂ ha hb hab
  have hprob : ∀ z ∈ s, IsProbabilityMeasure (P.map (Q z)) := fun z hz' ↦
    (Measure.isProbabilityMeasure_map_iff (hQ_int z hz').aemeasurable).mpr ‹_›
  have hid : ∀ z ∈ s, Integrable id (P.map (Q z)) := fun z hz' ↦
    (integrable_map_measure aestronglyMeasurable_id (hQ_int z hz').aemeasurable).mpr
      (hQ_int z hz')
  set θ₁ := rvValueAtRisk P τ (Q z₁)
  set θ₂ := rvValueAtRisk P τ (Q z₂)
  have hprob_z := hprob _ hz
  have hprob_1 := hprob z₁ hz₁
  have hprob_2 := hprob z₂ hz₂
  have hlow : rvExpectedShortfall P τ (Q (a • z₁ + b • z₂)) ≤
      rockafellarUryasevObj (P.map (Q (a • z₁ + b • z₂))) τ (a * θ₁ + b * θ₂) := by
    rw [rvExpectedShortfall_apply]
    exact expectedShortfall_le_rockafellarUryasevObj (hid _ hz) hτ (a * θ₁ + b * θ₂)
  have hconv_step := hjoint.2 (x := (θ₁, z₁)) ⟨mem_univ _, hz₁⟩ (y := (θ₂, z₂)) ⟨mem_univ _, hz₂⟩
    ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hconv_step
  have hatt₁ : rockafellarUryasevObj (P.map (Q z₁)) τ θ₁ = rvExpectedShortfall P τ (Q z₁) := by
    rw [rvExpectedShortfall_apply]
    dsimp only [θ₁]
    rw [rvValueAtRisk_apply]
    exact rockafellarUryasevObj_valueAtRisk (hid z₁ hz₁) hτ
  have hatt₂ : rockafellarUryasevObj (P.map (Q z₂)) τ θ₂ = rvExpectedShortfall P τ (Q z₂) := by
    rw [rvExpectedShortfall_apply]
    dsimp only [θ₂]
    rw [rvValueAtRisk_apply]
    exact rockafellarUryasevObj_valueAtRisk (hid z₂ hz₂) hτ
  exact hlow.trans (hconv_step.trans_eq (by rw [hatt₁, hatt₂]; simp [smul_eq_mul]))

end ConvexityTransfer

/-! ### Continuous and atomic examples -/

section Examples

private lemma volume_restrict_unitInterval_eq_uniformMeasure :
    volume.restrict (Set.Icc (0 : ℝ) 1) = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- The identity random variable `id` under Lebesgue measure restricted to `[0, 1]` is
atom-free. -/
theorem isAtomFreeRV_id_unitInterval :
    IsAtomFreeRV (volume.restrict (Set.Icc (0 : ℝ) 1)) id := by
  rw [isAtomFreeRV_iff, Measure.map_id]
  infer_instance

/-- For `τ ∈ Set.Ioo 0 1`, the identity random variable under Lebesgue measure restricted to
`[0, 1]` has Value-at-Risk equal to `τ`. -/
theorem rvValueAtRisk_id_unitInterval {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    rvValueAtRisk (volume.restrict (Set.Icc (0 : ℝ) 1)) τ id = τ := by
  rw [rvValueAtRisk_apply, Measure.map_id, valueAtRisk_apply,
    volume_restrict_unitInterval_eq_uniformMeasure,
    TauCeti.Probability.quantile_uniformMeasure zero_lt_one hτ]
  ring

/-- For `τ ∈ Set.Ioo 0 1`, the identity random variable under Lebesgue measure restricted to
`[0, 1]` has Expected Shortfall equal to `(1 + τ) / 2` via the atom-free tail integral formula. -/
theorem rvExpectedShortfall_id_unitInterval {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    rvExpectedShortfall (volume.restrict (Set.Icc (0 : ℝ) 1)) τ id = (1 + τ) / 2 := by
  set P := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP : IsProbabilityMeasure P := by
    rw [show P = _ from volume_restrict_unitInterval_eq_uniformMeasure]
    infer_instance
  have hint : Integrable (id : ℝ → ℝ) P := continuousOn_id.integrableOn_Icc.integrable
  rw [rvExpectedShortfall_eq_tail_integral_atomFree hint
      isAtomFreeRV_id_unitInterval.nullSingletonClass_map hτ,
    rvValueAtRisk_id_unitInterval hτ]
  have hset : {x : ℝ | τ ≤ id x} = Set.Ici τ := rfl
  have hinter : Set.Ici τ ∩ Set.Icc (0 : ℝ) 1 = Set.Icc τ 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hτ.1.le.trans h.1, h.2⟩⟩
  have hint_eq : ∫ x in {x : ℝ | τ ≤ id x}, id x ∂P = (1 - τ ^ 2) / 2 := by
    change ∫ x in Set.Ici τ, x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = (1 - τ ^ 2) / 2
    rw [Measure.restrict_restrict measurableSet_Ici, hinter, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hτ.2.le, integral_id]
    ring
  have h1τ : 1 - τ ≠ 0 := (sub_pos.mpr hτ.2).ne'
  rw [hint_eq]
  field_simp [h1τ]
  ring

/-- The constant `0` random variable under `uniformOn (Set.univ : Set (Fin 2))` is not
atom-free. -/
theorem not_isAtomFreeRV_const :
    ¬ IsAtomFreeRV (uniformOn (Set.univ : Set (Fin 2))) (fun _ ↦ (0 : ℝ)) := by
  intro h
  have h0 := (isAtomFreeRV_iff_measure_eq_zero measurable_const.aemeasurable).mp h 0
  have hprob : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin 2))) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  simp at h0

/-- On `Fin 2` with uniform measure, without atom-freeness, the non-constant two-point loss `Q`
taking values `1` and `2` with equal probability `1 / 2` satisfies
`rvExpectedShortfall P (1 / 2) Q = 2`, whereas the normalized upper-tail integral equals `3` and
the conditional tail expectation (`setAverage`) equals `3 / 2`. -/
theorem rvExpectedShortfall_ne_tail_integral_uniformOn_fin2 :
    let P := uniformOn (Set.univ : Set (Fin 2))
    let Q : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    ¬ IsAtomFreeRV P Q ∧
      rvValueAtRisk P (1 / 2) Q = 1 ∧
      rvExpectedShortfall P (1 / 2) Q = 2 ∧
      (1 - (1 / 2 : ℝ))⁻¹ * ∫ ω in {ω | rvValueAtRisk P (1 / 2) Q ≤ Q ω}, Q ω ∂P = 3 ∧
      (⨍ ω in {ω | rvValueAtRisk P (1 / 2) Q ≤ Q ω}, Q ω ∂P) = 3 / 2 := by
  set P := uniformOn (Set.univ : Set (Fin 2))
  set Q : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  have hprob : IsProbabilityMeasure P :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hnot_atom : ¬ IsAtomFreeRV P Q := by
    intro h
    have h1 := (isAtomFreeRV_iff_measure_eq_zero (Measurable.of_discrete).aemeasurable).mp h 1
    have hset : {ω : Fin 2 | Q ω = 1} = {0} := by ext i; fin_cases i <;> simp [Q]
    rw [hset, uniformOn_univ] at h1
    simp at h1
  have hvar : rvValueAtRisk P (1 / 2) Q = 1 := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply,
      TauCeti.Probability.quantile_map_uniformOn_univ_eq_iff Q (by constructor <;> norm_num),
      Fintype.card_fin]
    have hf1 : (Finset.univ.filter fun i : Fin 2 ↦ Q i < 1) = ∅ := by
      ext i; fin_cases i <;> simp [Q]
    have hf2 : (Finset.univ.filter fun i : Fin 2 ↦ Q i ≤ 1) = {0} := by
      ext i; fin_cases i <;> simp [Q]
    rw [hf1, hf2]
    norm_num
  have hint_fin : ∀ f : Fin 2 → ℝ, ∫ ω, f ω ∂P = (f 0 + f 1) / 2 := fun f ↦ by
    dsimp only [P]
    rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, Fin.sum_univ_two]
    simp only [Nat.cast_ofNat, smul_eq_mul]
    ring
  have hes : rvExpectedShortfall P (1 / 2) Q = 2 := by
    have hQ_meas : AEMeasurable Q P := (Measurable.of_discrete).aemeasurable
    have hprobQ : IsProbabilityMeasure (P.map Q) :=
      (Measure.isProbabilityMeasure_map_iff hQ_meas).mpr hprob
    have hidQ : Integrable id (P.map Q) :=
      (integrable_map_measure aestronglyMeasurable_id hQ_meas).mpr (Integrable.of_finite)
    have hru := rockafellarUryasevObj_valueAtRisk hidQ (β := 1 / 2) (by constructor <;> norm_num)
    rw [← rvExpectedShortfall_apply] at hru
    rw [← hru, rockafellarUryasevObj_apply, ← rvValueAtRisk_apply, hvar,
      integral_map hQ_meas (Continuous.aestronglyMeasurable (by fun_prop)), hint_fin]
    norm_num [Q]
  have htail_univ : {ω : Fin 2 | rvValueAtRisk P (1 / 2) Q ≤ Q ω} = Set.univ := by
    rw [hvar]
    ext i
    fin_cases i <;> simp [Q]
  have htail_int : ∫ ω in {ω | rvValueAtRisk P (1 / 2) Q ≤ Q ω}, Q ω ∂P = 3 / 2 := by
    rw [htail_univ, Measure.restrict_univ, hint_fin]
    norm_num [Q]
  refine ⟨hnot_atom, hvar, hes, ?_, ?_⟩
  · rw [htail_int]; norm_num
  · rw [setAverage_eq, htail_int, htail_univ, probReal_univ, inv_one, one_smul]

end Examples

end ProbabilityTheory
