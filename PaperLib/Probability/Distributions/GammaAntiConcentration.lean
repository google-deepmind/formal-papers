/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Polynomial Tails and Hölder Interval Anti-Concentration for Gamma Distributions

This module defines polynomial upper-tail decay (`MeasureTheory.HasPolyTail`) on normed spaces
and Hölder interval anti-concentration (`ProbabilityTheory.HasIntervalHolder`) on `ℝ`, proves their
equivalences to `BddAbove` supremum formulations on finite measures, and establishes both properties
for `ProbabilityTheory.gammaMeasure a r` (`a > 0`, `r > 0`) at optimal exponent `min 1 a` and every
polynomial tail exponent `c > 0`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `MeasureTheory.HasPolyTail`: polynomial upper-tail decay
  `μ {x | R < ‖x‖} ≤ ENNReal.ofReal (C * R ^ (-c))` (`R ≥ 1`, `c > 0`) on any measurable normed
  additive group.
* `ProbabilityTheory.HasIntervalHolder`: `α`-Hölder interval anti-concentration
  `μ [a, b] ≤ ENNReal.ofReal (C * (b - a) ^ α)` (`0 ≤ a ≤ b`, `0 < α ≤ 1`) on `[0, ∞)`.

## Main results

* `MeasureTheory.hasPolyTail_iff_bddAbove`, `MeasureTheory.HasPolyTail.mono`,
  `MeasureTheory.HasPolyTail.measure_gt_le`, `MeasureTheory.HasPolyTail.measureReal_gt_le`,
  `MeasureTheory.HasPolyTail.measureReal_real_gt_le`: supremum characterization, exponent
  monotonicity, and explicit tail bounds for `HasPolyTail`.
* `ProbabilityTheory.hasIntervalHolder_iff_bddAbove`,
  `ProbabilityTheory.HasIntervalHolder.measure_Icc_le`,
  `ProbabilityTheory.HasIntervalHolder.measureReal_Icc_le`,
  `ProbabilityTheory.HasIntervalHolder.measureReal_abs_sub_le`: supremum characterization and
  full-line interval / centered-ball anti-concentration bounds for measures supported on `[0, ∞)`.
* `ProbabilityTheory.measureReal_Ici_gammaMeasure_le_of_lt`,
  `ProbabilityTheory.measureReal_Ici_gammaMeasure_le`,
  `ProbabilityTheory.hasPolyTail_gammaMeasure`: exponential Chernoff bounds and polynomial
  upper-tail decay of arbitrary order `c > 0` for `gammaMeasure a r`.
* `ProbabilityTheory.measureReal_Icc_gammaMeasure_le`,
  `ProbabilityTheory.hasIntervalHolder_gammaMeasure`: sharp `min 1 a`-Hölder interval
  anti-concentration for `gammaMeasure a r`.
* `ProbabilityTheory.not_hasIntervalHolder_dirac`: Dirac point masses on `[0, ∞)` fail
  `HasIntervalHolder` for every `α > 0`.

## References

* N. L. Johnson, S. Kotz, and N. Balakrishnan, *Continuous Univariate Distributions*, Vol. 1,
  2nd ed., John Wiley & Sons, Inc., New York, 1994, Ch. 17, ISBN 0-471-58495-9.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed.,
  Probability Theory and Stochastic Modelling 99, Springer Nature Switzerland, Ch. 1 & Ch. 3,
  doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin,
  Vol. I, Ch. 2 & Ch. 3, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* André Galligo, Joseph Najnudel, Truong Vu, *Anti-concentration applied to roots of randomized
  derivatives of polynomials*, arXiv:2404.12472 (2024) (source licensed under CC BY 4.0).

## Tags

gamma distribution, anti-concentration, Hölder continuity, polynomial tail, Chernoff bound
-/

public section

open Filter MeasureTheory Real Set

namespace MeasureTheory

/-! ### 1. Polynomial Tail Decay on Normed Spaces -/

section PolyTail

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A measure `μ` on a normed additive group `E` has polynomial upper tail decay of order
`c > 0` if `∃ C > 0, ∀ R ≥ 1, μ {x | R < ‖x‖} ≤ ENNReal.ofReal (C * R ^ (-c))` (avoiding any
`Measure.real ⊤ = 0` totalization issue on infinite measures). -/
@[expose] def HasPolyTail (μ : Measure E) (c : ℝ) : Prop :=
  0 < c ∧ ∃ C : ℝ, 0 < C ∧
    ∀ R : ℝ, 1 ≤ R → μ {x : E | R < ‖x‖} ≤ ENNReal.ofReal (C * R ^ (-c))

/-- Definitional unfolding of `MeasureTheory.HasPolyTail`. -/
theorem hasPolyTail_def (μ : Measure E) (c : ℝ) :
    HasPolyTail μ c ↔
      0 < c ∧ ∃ C : ℝ, 0 < C ∧
        ∀ R : ℝ, 1 ≤ R → μ {x : E | R < ‖x‖} ≤ ENNReal.ofReal (C * R ^ (-c)) :=
  Iff.rfl

/-- Characterization of `HasPolyTail` for finite measures via `BddAbove` of
`R ^ c * μ.real {x | R < ‖x‖}` over `R ≥ 1`. -/
theorem hasPolyTail_iff_bddAbove (μ : Measure E) [IsFiniteMeasure μ] (c : ℝ) :
    HasPolyTail μ c ↔
      0 < c ∧ BddAbove ((fun R : ℝ ↦ R ^ c * μ.real {x : E | R < ‖x‖}) '' Set.Ici 1) := by
  constructor
  · rintro ⟨hc, C, hC, hbound⟩
    refine ⟨hc, C, ?_⟩
    rintro _ ⟨R, hR, rfl⟩
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have hreal : μ.real {x : E | R < ‖x‖} ≤ C * R ^ (-c) :=
      (ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound R hR))
    have hmul := mul_le_mul_of_nonneg_left hreal (Real.rpow_pos_of_pos hR0 c).le
    rwa [← mul_assoc, mul_comm (R ^ c) C, mul_assoc, ← Real.rpow_add hR0, add_neg_cancel,
      Real.rpow_zero, mul_one] at hmul
  · rintro ⟨hc, M, hM⟩
    refine ⟨hc, max M 1, by positivity, fun R hR ↦ ?_⟩
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have hMR : R ^ c * μ.real {x : E | R < ‖x‖} ≤ max M 1 :=
      (hM ⟨R, hR, rfl⟩).trans (le_max_left M 1)
    have hmul := mul_le_mul_of_nonneg_left hMR (Real.rpow_pos_of_pos hR0 (-c)).le
    rw [← mul_assoc, ← Real.rpow_add hR0, neg_add_cancel, Real.rpow_zero, one_mul, mul_comm] at hmul
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).2 hmul

/-- Positivity of the polynomial decay exponent `c` in `HasPolyTail μ c`. -/
lemma HasPolyTail.c_pos {μ : Measure E} {c : ℝ} (h : HasPolyTail μ c) : 0 < c := h.1

/-- Extract the uniform `ENNReal` tail bound `μ {x | R < ‖x‖} ≤ ENNReal.ofReal (C * R ^ (-c))`
for `R ≥ 1`. -/
theorem HasPolyTail.measure_gt_le {μ : Measure E} {c : ℝ} (h : HasPolyTail μ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → μ {x : E | R < ‖x‖} ≤ ENNReal.ofReal (C * R ^ (-c)) :=
  h.2

/-- Extract the uniform real tail bound `μ.real {x | R < ‖x‖} ≤ C * R ^ (-c)` for `R ≥ 1`. -/
theorem HasPolyTail.measureReal_gt_le {μ : Measure E} {c : ℝ} (h : HasPolyTail μ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → μ.real {x : E | R < ‖x‖} ≤ C * R ^ (-c) := by
  obtain ⟨C, hC, hbound⟩ := h.2
  refine ⟨C, hC, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound R hR)

/-- Polynomial tail decay with exponent `c > 0` weakens to any smaller positive exponent
`c' ≤ c`. -/
theorem HasPolyTail.mono {μ : Measure E} {c c' : ℝ} (h : HasPolyTail μ c) (hc' : 0 < c')
    (hle : c' ≤ c) : HasPolyTail μ c' := by
  obtain ⟨C, hC, hbound⟩ := h.2
  refine ⟨hc', C, hC, fun R hR ↦ (hbound R hR).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg hle)) hC.le

/-- For a measure on `ℝ` with `HasPolyTail μ c`, the one-sided upper tail `{x | R < x}` obeys
the same bound for `R ≥ 1`. -/
theorem HasPolyTail.measureReal_real_gt_le {μ : Measure ℝ} {c : ℝ} (h : HasPolyTail μ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → μ.real {x : ℝ | R < x} ≤ C * R ^ (-c) := by
  obtain ⟨C, hC, hbound⟩ := h.2
  refine ⟨C, hC, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hlt : μ {x : ℝ | R < x} ≤ ENNReal.ofReal (C * R ^ (-c)) := by
    refine (measure_mono fun x hx ↦ ?_).trans (hbound R hR)
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hx ⊢
    exact hx.trans_le (le_abs_self x)
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlt

end PolyTail

end MeasureTheory

namespace ProbabilityTheory

/-! ### 2. Hölder Interval Anti-Concentration on `ℝ` -/

section IntervalHolder

/-- A Borel measure `μ` on `ℝ` has `α`-Hölder interval anti-concentration on `[0, ∞)`
(`0 < α ≤ 1`) if `∃ C > 0, ∀ 0 ≤ a ≤ b, μ [a, b] ≤ ENNReal.ofReal (C * (b - a) ^ α)` (guarding
against `Measure.real ⊤ = 0` on infinite measures). -/
@[expose] def HasIntervalHolder (μ : Measure ℝ) (α : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧ ∃ C : ℝ, 0 < C ∧
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → μ (Set.Icc a b) ≤ ENNReal.ofReal (C * (b - a) ^ α)

/-- Definitional unfolding of `ProbabilityTheory.HasIntervalHolder`. -/
theorem hasIntervalHolder_def (μ : Measure ℝ) (α : ℝ) :
    HasIntervalHolder μ α ↔
      0 < α ∧ α ≤ 1 ∧ ∃ C : ℝ, 0 < C ∧
        ∀ a b : ℝ, 0 ≤ a → a ≤ b → μ (Set.Icc a b) ≤ ENNReal.ofReal (C * (b - a) ^ α) :=
  Iff.rfl

/-- Equivalence between `HasIntervalHolder μ α` on finite measures and uniform boundedness of
`h ^ (-α) * μ.real [a, b]` over `0 ≤ a ≤ b`, `b - a ≤ h`, `0 < h`. -/
theorem hasIntervalHolder_iff_bddAbove (μ : Measure ℝ) [IsFiniteMeasure μ] (α : ℝ) :
    HasIntervalHolder μ α ↔
      0 < α ∧ α ≤ 1 ∧
        BddAbove {y : ℝ | ∃ a b h : ℝ,
          0 ≤ a ∧ a ≤ b ∧ b - a ≤ h ∧ 0 < h ∧ y = h ^ (-α) * μ.real (Set.Icc a b)} := by
  constructor
  · rintro ⟨hα0, hα1, C, hC, hbound⟩
    refine ⟨hα0, hα1, C, ?_⟩
    rintro _ ⟨a, b, h, ha, hab, hlen, hh, rfl⟩
    have hreal : μ.real (Set.Icc a b) ≤ C * (b - a) ^ α :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hbound a b ha hab)
    have hsub_le : (b - a) ^ α ≤ h ^ α :=
      Real.rpow_le_rpow (sub_nonneg.mpr hab) hlen hα0.le
    have hmul := mul_le_mul_of_nonneg_left
      (hreal.trans (mul_le_mul_of_nonneg_left hsub_le hC.le))
      (Real.rpow_pos_of_pos hh (-α)).le
    rwa [← mul_assoc, mul_comm (h ^ (-α)) C, mul_assoc, ← Real.rpow_add hh, neg_add_cancel,
      Real.rpow_zero, mul_one] at hmul
  · rintro ⟨hα0, hα1, M, hM⟩
    refine ⟨hα0, hα1, max M 1, by positivity, fun a b ha hab ↦ ?_⟩
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [sub_self, Real.zero_rpow hα0.ne', mul_zero, ENNReal.ofReal_zero]
      by_contra hne
      have hpos' : 0 < μ.real (Set.Icc a a) :=
        ENNReal.toReal_pos (fun h0 ↦ hne (le_of_eq h0)) (measure_ne_top μ _)
      let h : ℝ := (μ.real (Set.Icc a a) / (2 * max M 1 + 2)) ^ (1 / α)
      have hh : 0 < h := Real.rpow_pos_of_pos (by positivity) _
      have hbd : h ^ (-α) * μ.real (Set.Icc a a) ≤ M :=
        hM ⟨a, a, h, ha, le_rfl, by linarith, hh, rfl⟩
      have hpow : h ^ (-α) = (2 * max M 1 + 2) / μ.real (Set.Icc a a) := by
        dsimp only [h]
        rw [← Real.rpow_mul (by positivity), one_div, mul_neg, inv_mul_cancel₀ hα0.ne',
          Real.rpow_neg_one, inv_div]
      rw [hpow, div_mul_cancel₀ _ hpos'.ne'] at hbd
      linarith [le_max_left M 1, le_max_right M 1]
    · have hh : 0 < b - a := sub_pos.mpr hlt
      have hbd : (b - a) ^ (-α) * μ.real (Set.Icc a b) ≤ max M 1 :=
        (hM ⟨a, b, b - a, ha, hab, le_rfl, hh, rfl⟩).trans (le_max_left M 1)
      have hmul := mul_le_mul_of_nonneg_left hbd (Real.rpow_pos_of_pos hh α).le
      rw [← mul_assoc, ← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero, one_mul, mul_comm]
        at hmul
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)).2 hmul

/-- Every nonnegative-half-line measure satisfying `HasIntervalHolder μ α` satisfies the `ENNReal`
interval bound on ALL intervals `[a, b]` (`a ≤ b`) in `ℝ`. -/
theorem HasIntervalHolder.measure_Icc_le {μ : Measure ℝ} {α : ℝ}
    (h : HasIntervalHolder μ α) (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a ≤ b → μ (Set.Icc a b) ≤ ENNReal.ofReal (C * (b - a) ^ α) := by
  obtain ⟨hα0, _, C, hC, hbound⟩ := h
  refine ⟨C, hC, fun a b hab ↦ ?_⟩
  by_cases hb : b < 0
  · have hzero : μ (Set.Icc a b) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hμ)
      simp only [Set.mem_Icc, Set.mem_ofPred_eq, not_le] at hx ⊢
      exact hx.2.trans_lt hb
    rw [hzero]
    exact bot_le
  push Not at hb
  have heq : μ (Set.Icc a b) = μ (Set.Icc (max a 0) b) := by
    refine measure_congr ?_
    filter_upwards [hμ] with x hx
    simp only [Set.mem_Icc, max_le_iff]
    exact ⟨fun ⟨hax, hxb⟩ ↦ ⟨⟨hax, hx⟩, hxb⟩, fun ⟨⟨hax, _⟩, hxb⟩ ↦ ⟨hax, hxb⟩⟩
  rw [heq]
  have h1 := hbound (max a 0) b (le_max_right a 0) (max_le hab hb)
  have hlen : b - max a 0 ≤ b - a := by linarith [le_max_left a 0]
  have hrpow : (b - max a 0) ^ α ≤ (b - a) ^ α :=
    Real.rpow_le_rpow (sub_nonneg.mpr (max_le hab hb)) hlen hα0.le
  exact h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrpow hC.le))

/-- Real-valued interval bound for every nonnegative-half-line measure satisfying
`HasIntervalHolder μ α`. -/
theorem HasIntervalHolder.measureReal_Icc_le {μ : Measure ℝ} {α : ℝ}
    (h : HasIntervalHolder μ α) (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a ≤ b → μ.real (Set.Icc a b) ≤ C * (b - a) ^ α := by
  obtain ⟨C, hC, hbound⟩ := h.measure_Icc_le hμ
  refine ⟨C, hC, fun a b hab ↦ ?_⟩
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC.le (Real.rpow_nonneg (sub_nonneg.mpr hab) _))
    (hbound a b hab)

/-- Ball / centered-interval anti-concentration bound: for a measure supported on `[0, ∞)` with
`HasIntervalHolder μ α`, `μ.real {x | |x - c| ≤ r} ≤ C * (2 * r) ^ α` for all `c : ℝ` and
`0 ≤ r`. -/
theorem HasIntervalHolder.measureReal_abs_sub_le {μ : Measure ℝ} {α : ℝ}
    (h : HasIntervalHolder μ α) (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c r : ℝ), 0 ≤ r →
      μ.real {x : ℝ | |x - c| ≤ r} ≤ C * (2 * r) ^ α := by
  obtain ⟨C, hC, hbound⟩ := h.measureReal_Icc_le hμ
  refine ⟨C, hC, fun c r hr ↦ ?_⟩
  have hset : {x : ℝ | |x - c| ≤ r} = Set.Icc (c - r) (c + r) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_sub_le_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [hset]
  have hle := hbound (c - r) (c + r) (by linarith)
  simpa [show (c + r) - (c - r) = 2 * r by ring] using hle

end IntervalHolder

/-! ### 3. Exponential Tail, Polynomial Tail, and Hölder Anti-Concentration for Gamma -/

section GammaBounds

/-- General Chernoff exponential upper tail bound for `gammaMeasure a r` (`a > 0`, `r > 0`):
for any `0 < t < r` and `u : ℝ`,
`(gammaMeasure a r).real {x | u ≤ x} ≤ (1 - t / r) ^ (-a) * exp (-(t * u))`. -/
theorem measureReal_Ici_gammaMeasure_le_of_lt {a r t : ℝ} (ha : 0 < a) (hr : 0 < r)
    (ht0 : 0 < t) (htr : t < r) {u : ℝ} :
    (gammaMeasure a r).real {x : ℝ | u ≤ x} ≤ (1 - t / r) ^ (-a) * Real.exp (-(t * u)) := by
  have hint := TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha hr htr
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure ha hr htr
  have hexp_eq : ∫ x, Real.exp (t * x) ∂gammaMeasure a r = (1 - t / r) ^ (-a) := by
    change mgf id (gammaMeasure a r) t = (1 - t / r) ^ (-a)
    exact hmgf
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x ↦ (Real.exp_pos _).le) hint (Real.exp (t * u))
  have hset : {x : ℝ | Real.exp (t * u) ≤ Real.exp (t * x)} = {x : ℝ | u ≤ x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
    exact mul_le_mul_iff_right₀ ht0
  rw [hset, hexp_eq] at hmarkov
  have hpos : 0 < Real.exp (t * u) := Real.exp_pos _
  calc (gammaMeasure a r).real {x : ℝ | u ≤ x}
      = (Real.exp (t * u))⁻¹ * (Real.exp (t * u) *
          (gammaMeasure a r).real {x : ℝ | u ≤ x}) := by
        rw [inv_mul_cancel_left₀ hpos.ne']
    _ ≤ (Real.exp (t * u))⁻¹ * (1 - t / r) ^ (-a) :=
        mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.mpr hpos.le)
    _ = (1 - t / r) ^ (-a) * Real.exp (-(t * u)) := by
        rw [← Real.exp_neg, mul_comm]

/-- Chernoff exponential upper tail bound for `gammaMeasure a r` (`a > 0`, `r > 0`):
`(gammaMeasure a r).real {x | u ≤ x} ≤ 2 ^ a * exp (-(r * u / 2))` for all `u : ℝ`. -/
theorem measureReal_Ici_gammaMeasure_le {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {u : ℝ} :
    (gammaMeasure a r).real {x : ℝ | u ≤ x} ≤ 2 ^ a * Real.exp (-(r * u / 2)) := by
  have hr2 : r / 2 < r := by linarith
  have h := measureReal_Ici_gammaMeasure_le_of_lt ha hr (half_pos hr) hr2 (u := u)
  rw [show (1 : ℝ) - (r / 2) / r = 2⁻¹ by field_simp; ring,
    Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv,
    show r / 2 * u = r * u / 2 by ring] at h
  exact h

private lemma exp_neg_mul_le_factorial_mul_rpow {s c R : ℝ} (hs : 0 < s) (hR : 1 ≤ R) :
    Real.exp (-(s * R)) ≤ ((Nat.ceil c).factorial : ℝ) / s ^ Nat.ceil c * R ^ (-c) := by
  let m : ℕ := Nat.ceil c
  have hcm : c ≤ (m : ℝ) := Nat.le_ceil c
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hfact := Real.pow_div_factorial_le_exp (x := s * R) (by positivity) m
  have hinv : Real.exp (-(s * R)) ≤ ((m.factorial : ℝ) / s ^ m) * R ^ (-(m : ℝ)) := by
    rw [Real.exp_neg, Real.rpow_neg hR0, Real.rpow_natCast]
    have hrewrite : (s * R) ^ m / (m.factorial : ℝ) = (s ^ m / (m.factorial : ℝ)) * R ^ m := by
      rw [mul_pow]; ring
    rw [hrewrite] at hfact
    have hpos_lhs : 0 < (s ^ m / (m.factorial : ℝ)) * R ^ m := by
      have hRm : 0 < R ^ m := pow_pos (zero_lt_one.trans_le hR) m
      have hmpos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
      positivity
    calc (Real.exp (s * R))⁻¹
        ≤ ((s ^ m / (m.factorial : ℝ)) * R ^ m)⁻¹ := inv_anti₀ hpos_lhs hfact
      _ = ((m.factorial : ℝ) / s ^ m) * (R ^ m)⁻¹ := by field_simp
  exact hinv.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg hcm)) (by positivity))

private lemma measureReal_Icc_gammaMeasure_eq_setIntegral {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (u v : ℝ) :
    (gammaMeasure a r).real (Set.Icc u v) = ∫ x in Set.Icc u v, gammaPDFReal a r x := by
  rw [measureReal_def, TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    withDensity_apply _ measurableSet_Icc,
    ← integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_ae (ae_of_all _ fun x ↦ gammaPDFReal_nonneg ha hr x))
      (measurable_gammaPDFReal a r).aestronglyMeasurable.restrict]

private lemma gammaPDFReal_le_const_of_one_le {a r : ℝ} (ha : 1 ≤ a) (hr : 0 < r) (x : ℝ) :
    gammaPDFReal a r x ≤
      r ^ a / Real.Gamma a * max 1 (((Nat.ceil a).factorial : ℝ) / r ^ Nat.ceil a) := by
  let n : ℕ := Nat.ceil a
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hC : 0 ≤ r ^ a / Real.Gamma a * max 1 ((n.factorial : ℝ) / r ^ n) := by positivity
  by_cases hx : 0 ≤ x
  · rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx, mul_assoc]
    have hexp_le : Real.exp (-(r * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hbound : x ^ (a - 1) * Real.exp (-(r * x)) ≤ max 1 ((n.factorial : ℝ) / r ^ n) := by
      by_cases hx1 : x ≤ 1
      · have hxpow : x ^ (a - 1) ≤ 1 := Real.rpow_le_one hx hx1 (sub_nonneg.mpr ha)
        have h1 : x ^ (a - 1) * Real.exp (-(r * x)) ≤ 1 := by
          calc x ^ (a - 1) * Real.exp (-(r * x))
              ≤ 1 * 1 := mul_le_mul hxpow hexp_le (Real.exp_pos _).le zero_le_one
            _ = 1 := one_mul 1
        exact h1.trans (le_max_left _ _)
      · push Not at hx1
        have han : a - 1 ≤ (n : ℝ) := by linarith [Nat.le_ceil a]
        have hxpow : x ^ (a - 1) ≤ x ^ n := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hx1.le han
        have hfact := Real.pow_div_factorial_le_exp (x := r * x) (by positivity) n
        have hinv : (Real.exp (r * x))⁻¹ ≤ (n.factorial : ℝ) / (r * x) ^ n := by
          calc (Real.exp (r * x))⁻¹
              ≤ ((r * x) ^ n / (n.factorial : ℝ))⁻¹ := inv_anti₀ (by positivity) hfact
            _ = (n.factorial : ℝ) / (r * x) ^ n := by field_simp
        have hrx : x ^ n * Real.exp (-(r * x)) ≤ (n.factorial : ℝ) / r ^ n := by
          rw [Real.exp_neg]
          calc x ^ n * (Real.exp (r * x))⁻¹
              ≤ x ^ n * ((n.factorial : ℝ) / (r * x) ^ n) :=
                mul_le_mul_of_nonneg_left hinv (pow_nonneg hx n)
            _ = (n.factorial : ℝ) / r ^ n := by
                rw [mul_pow]
                have hx0 : x ≠ 0 := (zero_lt_one.trans hx1).ne'
                field_simp [hx0, hr.ne']
        exact (mul_le_mul_of_nonneg_right hxpow (Real.exp_pos _).le |>.trans hrx).trans
          (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left hbound (by positivity)
  · rw [gammaPDFReal, ite_eq_right hx]
    exact hC

private lemma integral_Ioo_rpow_sub_one_le {a u v : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hu : 0 ≤ u) (hlt : u < v) :
    ∫ x in Set.Ioo u v, x ^ (a - 1) ≤ (v - u) ^ a / a := by
  have hint_pow : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1)) (Set.Ioo 0 (v - u)) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hlt)]
    linarith
  have hsub_int : ∫ x in u..v, x ^ (a - 1) = ∫ t in (0 : ℝ)..(v - u), (t + u) ^ (a - 1) := by
    simpa only [zero_add, sub_add_cancel] using
      (intervalIntegral.integral_comp_add_right (fun x ↦ x ^ (a - 1)) u
        (a := 0) (b := v - u)).symm
  have hdom : ∫ t in (0 : ℝ)..(v - u), (t + u) ^ (a - 1) ≤
      ∫ t in (0 : ℝ)..(v - u), t ^ (a - 1) := by
    rw [intervalIntegral.integral_of_le (sub_pos.mpr hlt).le,
      intervalIntegral.integral_of_le (sub_pos.mpr hlt).le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have haesm : AEStronglyMeasurable (fun t : ℝ ↦ (t + u) ^ (a - 1))
        (volume.restrict (Set.Ioo 0 (v - u))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      intro t ht
      exact ((continuousAt_id.add continuousAt_const).rpow_const
        (Or.inl (by dsimp; linarith [ht.1, hu]))).continuousWithinAt
    have hint_lhs : IntegrableOn (fun t : ℝ ↦ (t + u) ^ (a - 1)) (Set.Ioo 0 (v - u)) := by
      refine hint_pow.mono' haesm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [ht.1, hu]) (a - 1))]
      exact Real.rpow_le_rpow_of_nonpos ht.1 (by linarith) (by linarith)
    refine setIntegral_mono_on hint_lhs hint_pow measurableSet_Ioo fun t ht ↦
      Real.rpow_le_rpow_of_nonpos ht.1 (by linarith) (by linarith)
  have hcalc : ∫ t in (0 : ℝ)..(v - u), t ^ (a - 1) = (v - u) ^ a / a := by
    rw [integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow ha.ne']
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlt.le]
  exact (hsub_int ▸ hdom).trans_eq hcalc

/-- Every Gamma measure `gammaMeasure a r` (`a > 0`, `r > 0`) has polynomial upper-tail decay of
arbitrary positive order `c > 0`. -/
theorem hasPolyTail_gammaMeasure {a r c : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : 0 < c) :
    HasPolyTail (gammaMeasure a r) c := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  let m : ℕ := Nat.ceil c
  refine ⟨hc, 2 ^ a * (m.factorial : ℝ) / (r / 2) ^ m, by positivity, fun R hR ↦ ?_⟩
  -- Step 1: reduce two-sided norm tail to the one-sided upper tail using positivity of Gamma.
  have hsub : {x : ℝ | R < ‖x‖} ∩ {x : ℝ | 0 < x} ⊆ {x : ℝ | R ≤ x} := by
    rintro x ⟨hxR, hx0⟩
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hxR hx0 ⊢
    rw [abs_of_pos hx0] at hxR
    exact hxR.le
  have htail_eq : (gammaMeasure a r).real {x : ℝ | R < ‖x‖} ≤
      (gammaMeasure a r).real {x : ℝ | R ≤ x} := by
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    calc gammaMeasure a r {x : ℝ | R < ‖x‖}
        = gammaMeasure a r ({x : ℝ | R < ‖x‖} ∩ {x : ℝ | 0 < x}) := by
          refine measure_congr (Filter.EventuallyEqSet.symm ?_)
          filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a r] with x hx
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩
      _ ≤ gammaMeasure a r {x : ℝ | R ≤ x} := measure_mono hsub
  -- Step 2: combine Chernoff exponential decay with polynomial domination of `exp (-(r * R / 2))`.
  have hbound_exp : Real.exp (-(r * R / 2)) ≤ (m.factorial : ℝ) / (r / 2) ^ m * R ^ (-c) := by
    simpa only [show (r / 2) * R = r * R / 2 by ring] using
      exp_neg_mul_le_factorial_mul_rpow (c := c) (half_pos hr) hR
  have hreal_bd : (gammaMeasure a r).real {x : ℝ | R < ‖x‖} ≤
      (2 ^ a * (m.factorial : ℝ) / (r / 2) ^ m) * R ^ (-c) := by
    calc (gammaMeasure a r).real {x : ℝ | R < ‖x‖}
        ≤ 2 ^ a * Real.exp (-(r * R / 2)) :=
          htail_eq.trans (measureReal_Ici_gammaMeasure_le ha hr (u := R))
      _ ≤ 2 ^ a * ((m.factorial : ℝ) / (r / 2) ^ m * R ^ (-c)) :=
          mul_le_mul_of_nonneg_left hbound_exp (by positivity)
      _ = (2 ^ a * (m.factorial : ℝ) / (r / 2) ^ m) * R ^ (-c) := by ring
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 hreal_bd

/-- Interval anti-concentration bound for `gammaMeasure a r` (`a > 0`, `r > 0`) on `[u, v]` for
`0 ≤ u ≤ v`, with sharp Hölder exponent `min 1 a`. -/
theorem measureReal_Icc_gammaMeasure_le {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℝ, 0 ≤ u → u ≤ v →
      (gammaMeasure a r).real (Set.Icc u v) ≤ C * (v - u) ^ (min 1 a) := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  by_cases ha1 : 1 ≤ a
  · -- Case 1 (`a ≥ 1`): `gammaPDFReal a r` is uniformly bounded, giving Lipschitz (exponent `1`).
    let n : ℕ := Nat.ceil a
    let C : ℝ := r ^ a / Real.Gamma a * max 1 ((n.factorial : ℝ) / r ^ n)
    refine ⟨C, by positivity, fun u v _ huv ↦ ?_⟩
    rw [min_eq_left ha1, Real.rpow_one, measureReal_Icc_gammaMeasure_eq_setIntegral ha hr u v]
    have hint_pdf : IntegrableOn (gammaPDFReal a r) (Set.Icc u v) :=
      (TauCeti.Probability.integrable_gammaPDFReal ha hr).integrableOn
    have hint_const : IntegrableOn (fun _ : ℝ ↦ C) (Set.Icc u v) :=
      integrableOn_const (measure_Icc_lt_top.ne)
    calc ∫ x in Set.Icc u v, gammaPDFReal a r x
        ≤ ∫ _ in Set.Icc u v, C := setIntegral_mono_on hint_pdf hint_const measurableSet_Icc
            fun x _ ↦ gammaPDFReal_le_const_of_one_le ha1 hr x
      _ = C * (v - u) := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le huv, mul_comm]
  · -- Case 2 (`0 < a < 1`): dominate by `(r ^ a / Γ(a)) * x ^ (a - 1)` and shift to `[0, v - u]`.
    push Not at ha1
    let C : ℝ := r ^ a / (a * Real.Gamma a)
    refine ⟨C, by positivity, fun u v hu huv ↦ ?_⟩
    rw [min_eq_right ha1.le]
    rcases eq_or_lt_of_le huv with rfl | hlt
    · rw [Set.Icc_self, measureReal_def, measure_singleton, ENNReal.toReal_zero, sub_self,
        Real.zero_rpow ha.ne', mul_zero]
    have hmeas_eq : (gammaMeasure a r).real (Set.Icc u v) =
        ∫ x in Set.Ioo u v, gammaPDFReal a r x := by
      rw [measureReal_Icc_gammaMeasure_eq_setIntegral ha hr u v,
        integral_Icc_eq_integral_Ioc, integral_Ioc_eq_integral_Ioo]
    have hint_pdf : IntegrableOn (gammaPDFReal a r) (Set.Ioo u v) :=
      (TauCeti.Probability.integrable_gammaPDFReal ha hr).integrableOn
    have hint_shift : IntegrableOn (fun x : ℝ ↦ (r ^ a / Real.Gamma a) * x ^ (a - 1))
        (Set.Ioo u v) := by
      rcases eq_or_lt_of_le hu with rfl | hu0
      · exact ((intervalIntegral.integrableOn_Ioo_rpow_iff hlt).mpr (by linarith)).const_mul _
      · have hc : ContinuousOn (fun x : ℝ ↦ (r ^ a / Real.Gamma a) * x ^ (a - 1))
            (Set.Icc u v) :=
          continuousOn_const.mul
            (continuousOn_id.rpow_const fun x hx ↦ Or.inl (hu0.trans_le hx.1).ne')
        exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hmono : ∫ x in Set.Ioo u v, gammaPDFReal a r x ≤
        ∫ x in Set.Ioo u v, (r ^ a / Real.Gamma a) * x ^ (a - 1) := by
      refine setIntegral_mono_on hint_pdf hint_shift measurableSet_Ioo fun x hx ↦ ?_
      have hx0 : 0 ≤ x := hu.trans hx.1.le
      rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx0, mul_assoc]
      have hexp_le : Real.exp (-(r * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (Real.rpow_nonneg hx0 _) hexp_le) (by positivity)
    rw [hmeas_eq]
    calc ∫ x in Set.Ioo u v, gammaPDFReal a r x
        ≤ ∫ x in Set.Ioo u v, (r ^ a / Real.Gamma a) * x ^ (a - 1) := hmono
      _ = (r ^ a / Real.Gamma a) * ∫ x in Set.Ioo u v, x ^ (a - 1) := integral_const_mul _ _
      _ ≤ (r ^ a / Real.Gamma a) * ((v - u) ^ a / a) :=
          mul_le_mul_of_nonneg_left (integral_Ioo_rpow_sub_one_le ha ha1 hu hlt) (by positivity)
      _ = C * (v - u) ^ a := by dsimp only [C]; ring

/-- Every Gamma measure `gammaMeasure a r` (`a > 0`, `r > 0`) satisfies `HasIntervalHolder` with
exponent `min 1 a`. -/
theorem hasIntervalHolder_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    HasIntervalHolder (gammaMeasure a r) (min 1 a) := by
  have : IsProbabilityMeasure (gammaMeasure a r) := isProbabilityMeasure_gammaMeasure ha hr
  obtain ⟨C, hC, hbd⟩ := measureReal_Icc_gammaMeasure_le ha hr
  refine ⟨lt_min zero_lt_one ha, min_le_left 1 a, C, hC, fun u v hu huv ↦ ?_⟩
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (hbd u v hu huv)

end GammaBounds

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` negative witness for `HasIntervalHolder`: `Measure.dirac 0` fails
`HasIntervalHolder (Measure.dirac 0) α` for every `α > 0`. -/
theorem witness_hasIntervalHolder_dirac_false {α : ℝ} (hα : 0 < α) :
    ¬ HasIntervalHolder (Measure.dirac (0 : ℝ)) α := by
  rintro ⟨_, _, C, _, hbound⟩
  have h0 := hbound 0 0 le_rfl le_rfl
  rw [sub_self, Real.zero_rpow hα.ne', mul_zero, ENNReal.ofReal_zero] at h0
  have h1 : Measure.dirac (0 : ℝ) (Set.Icc 0 0) = 1 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc]
    simp
  rw [h1] at h0
  exact one_ne_zero (le_antisymm h0 bot_le)

/-- Concrete `[Nontrivial]` negative witness for `HasPolyTail`: the `x ^ (-2)` density on
`[1, ∞)` has `HasPolyTail _ 1` (`μ {x > R} = R⁻¹`) yet fails `HasPolyTail _ 2`. -/
theorem witness_hasPolyTail_inverseSq_false :
    let ν : Measure ℝ :=
      volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (if 1 ≤ x then x ^ (-2 : ℝ) else 0)
    HasPolyTail ν 1 ∧ ¬ HasPolyTail ν 2 := by
  intro ν
  have htail : ∀ R : ℝ, 1 ≤ R → ν {x : ℝ | R < x} = ENNReal.ofReal R⁻¹ := fun R hR ↦ by
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have hset : {x : ℝ | R < x} = Set.Ioi R := rfl
    change (volume.withDensity _) {x : ℝ | R < x} = ENNReal.ofReal R⁻¹
    rw [hset, withDensity_apply _ measurableSet_Ioi]
    have hcongr : ∫⁻ x in Set.Ioi R, ENNReal.ofReal (if 1 ≤ x then x ^ (-2 : ℝ) else 0) =
        ∫⁻ x in Set.Ioi R, ENNReal.ofReal (x ^ (-2 : ℝ)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
        rw [ite_eq_left (hR.trans (Set.mem_Ioi.mp hx).le)]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal]
    · have heval := integral_Ioi_rpow_of_lt (a := -2) (c := R) (by norm_num) hR0
      simpa [show (-2 : ℝ) + 1 = -1 by ring, Real.rpow_neg_one] using congrArg ENNReal.ofReal heval
    · exact (integrableOn_Ioi_rpow_iff hR0).mpr (by norm_num)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact Real.rpow_nonneg (hR0.trans hx).le _
  refine ⟨⟨one_pos, 1, one_pos, fun R hR ↦ ?_⟩, fun ⟨_, C, _, hC⟩ ↦ ?_⟩
  · have hsub : {x : ℝ | R < ‖x‖} = Set.Ioi R ∪ Set.Iio (-R) := by
      ext x; simp [Real.norm_eq_abs, lt_abs, lt_neg]
    have hneg : ν (Set.Iio (-R)) = 0 := by
      change (volume.withDensity _) (Set.Iio (-R)) = 0
      rw [withDensity_apply _ measurableSet_Iio]
      refine setLIntegral_eq_zero measurableSet_Iio fun x hx ↦ ?_
      have hlt : x < 1 := by linarith [Set.mem_Iio.mp hx]
      simp [ite_eq_right (not_le.mpr hlt)]
    have heq : ν {x : ℝ | R < ‖x‖} = ν {x : ℝ | R < x} := by
      rw [hsub, measure_union₀ measurableSet_Iio.nullMeasurableSet
        (Disjoint.aedisjoint (disjoint_left.mpr fun x h1 h2 ↦ by
          simp only [Set.mem_Ioi, Set.mem_Iio] at h1 h2; linarith)), hneg, add_zero]
      rfl
    rw [heq, htail R hR, one_mul, Real.rpow_neg_one]
  · let R : ℝ := max (C + 1) 1
    have hR : 1 ≤ R := le_max_right _ _
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have h1 := hC R hR
    have hle : ENNReal.ofReal R⁻¹ ≤ ν {x : ℝ | R < ‖x‖} := by
      rw [← htail R hR]
      exact measure_mono fun x hx ↦ by
        simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hx ⊢
        exact hx.trans_le (le_abs_self x)
    have h2 : R⁻¹ ≤ C * R ^ (-2 : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hle.trans h1)
    rw [Real.rpow_neg hR0.le, Real.rpow_two, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ hR0 (sq_pos_of_pos hR0)] at h2
    have hRC : R ≤ C := le_of_mul_le_mul_right (by linarith : R * R ≤ C * R) hR0
    linarith [le_max_left (C + 1) 1]

end Witnesses

end ProbabilityTheory
