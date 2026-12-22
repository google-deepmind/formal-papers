/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.Complex.CanonicalProduct.ElementaryFactor
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Field
import TauCeti.Analysis.Complex.DivisorFactorization
import TauCeti.Analysis.Complex.GrowthOrder
import TauCeti.Analysis.Complex.GrowthOrder.Exponential
import TauCeti.Analysis.Complex.GrowthOrder.Zero.Summability
import TauCeti.Analysis.Meromorphic.Conj
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth

/-!
# Hadamard Factorization and Partial Fraction Expansion of `ξ`

This module establishes the foundational analytic estimates for `riemannZeta`, the zero-indexing of
`TauCeti.LFunctions.zetaEntireCompletion`, its genus-one Hadamard factorization in
multiplicity-expanded form, and the symmetric partial-fraction expansion of `ξ'/ξ`.

## Main results

* `Complex.riemannZeta_eq_sub_integral_fract`: first-order Euler--Maclaurin representation
  `ζ(s) = s / (s - 1) - s ∫_1^∞ {t} t^{-(s + 1)} dt` for `0 < s.re` and `s ≠ 1`.
* `Complex.norm_riemannZeta_le_of_re_pos`, `Complex.norm_riemannZeta_le_twelve_mul`,
  `Complex.re_riemannZeta_ge_one_third`: explicit upper and lower bounds for `ζ(s)`.
* `Complex.ZetaZeroIdx` and `Complex.zetaZeroVal`: multiplicity-expanded index type of
  nontrivial zeros of `ζ`, with symmetries `zetaZeroOneSub`, `zetaZeroConj`,
  `zetaZeroOneSubConj` and summability `summable_zetaZeroVal_norm_rpow`.
* `Complex.hadamard_factorization_zetaEntireCompletion`: genus-one Hadamard factorization of `ξ`.
* `Complex.logDeriv_zetaEntireCompletion_eq_half_tsum`: symmetric Hadamard partial fraction
  `(ξ'/ξ)(s) = (1 / 2) ∑'_i ((s - ρ_i)⁻¹ + (s - (1 - ρ_i))⁻¹)` with no undetermined constant.
-/

public section

open Complex ComplexConjugate Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators ComplexOrder

namespace Complex

/-! ### 1. First-order Euler--Maclaurin representation and explicit bounds for `ζ(s)` -/

private lemma integrableOn_fract_mul_cpow {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi (1 : ℝ)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine hint.mono' ?_ ?_
  · exact ((continuous_ofReal.measurable.comp measurable_fract).mul
      (measurable_ofReal.pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
      norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [neg_re, add_re, one_re]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Int.fract_lt_one t).le

private lemma hasDerivAt_integral_fract_mul_cpow {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt
      (fun z : ℂ ↦ ∫ t : ℝ in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
      (∫ t : ℝ in Ioi (1 : ℝ),
        ((Int.fract t : ℝ) : ℂ) * ((t : ℂ) ^ (-(s + 1)) * (-Complex.log t)))
      s := by
  set ε : ℝ := s.re / 2 with hε_def
  have hε : 0 < ε := half_pos hs
  set bound : ℝ → ℝ := fun t ↦ (2 / ε) * t ^ (-(ε / 2 + 1))
  have hbound_int : IntegrableOn bound (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (2 / ε)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun z t ↦
    ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
    (F' := fun z t ↦ ((Int.fract t : ℝ) : ℂ) * ((t : ℂ) ^ (-(z + 1)) * (-Complex.log t)))
    (bound := bound) (s := ball s ε) (x₀ := s) (μ := volume.restrict (Ioi (1 : ℝ)))
    (ball_mem_nhds s hε) ?_ (integrableOn_fract_mul_cpow hs) ?_ ?_ hbound_int ?_).2
  · refine Eventually.of_forall fun z ↦ ?_
    exact ((continuous_ofReal.measurable.comp measurable_fract).mul
      (measurable_ofReal.pow_const _)).aestronglyMeasurable
  · exact ((continuous_ofReal.measurable.comp measurable_fract).mul
      ((measurable_ofReal.pow_const _).mul
        (Complex.measurable_log.comp measurable_ofReal).neg)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hre : ε ≤ z.re := by
      have hdist : ‖z - s‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have hre_diff : |z.re - s.re| ≤ ‖z - s‖ := by
        simpa [sub_re] using Complex.abs_re_le_norm (z - s)
      linarith [(abs_le.mp (hre_diff.trans hdist.le)).1, hε_def]
    have hlog_eq : ‖-Complex.log (t : ℂ)‖ = Real.log t := by
      rw [norm_neg, ← ofReal_log ht0.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht1.le)]
    have hlog_le : Real.log t ≤ (2 / ε) * t ^ (ε / 2) := by
      have hpos : 0 < ε / 2 := half_pos hε
      have h1 : (ε / 2) * Real.log t ≤ Real.exp (Real.log t * (ε / 2)) := by
        rw [mul_comm (Real.log t)]
        exact (Real.add_one_le_exp _).trans' (by linarith)
      rw [← Real.rpow_def_of_pos ht0] at h1
      have h2 : Real.log t ≤ t ^ (ε / 2) / (ε / 2) := (le_div_iff₀ hpos).mpr (by linarith)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h2
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Int.fract_nonneg t), norm_cpow_eq_rpow_re_of_pos ht0, hlog_eq]
    simp only [neg_re, add_re, one_re, bound]
    calc Int.fract t * (t ^ (-(z.re + 1)) * Real.log t)
        ≤ 1 * (t ^ (-(ε + 1)) * ((2 / ε) * t ^ (ε / 2))) := by
          refine mul_le_mul (Int.fract_lt_one t).le
            (mul_le_mul (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)) hlog_le
              (Real.log_nonneg ht1.le) (Real.rpow_nonneg ht0.le _))
            (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.log_nonneg ht1.le)) zero_le_one
      _ = (2 / ε) * (t ^ (-(ε + 1)) * t ^ (ε / 2)) := by ring
      _ = (2 / ε) * t ^ (-(ε / 2 + 1)) := by
          rw [← Real.rpow_add ht0]; congr 2; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z _
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    have h1 : HasDerivAt (fun w : ℂ ↦ -(w + 1)) (-1) z :=
      ((hasDerivAt_id z).add_const (1 : ℂ)).neg
    have h2 : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (-(w + 1)))
        ((t : ℂ) ^ (-(z + 1)) * Complex.log (t : ℂ) * (-1)) z :=
      h1.const_cpow (Or.inl ht0)
    convert h2.const_mul ((Int.fract t : ℝ) : ℂ) using 1
    ring

private lemma integral_Ioi_one_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    ∫ t : ℝ in Ioi (1 : ℝ), (t : ℂ) ^ (-s) = (s - 1)⁻¹ := by
  have h1 : (-(s : ℂ)).re < -1 := by simpa using hs
  have h := integral_Ioi_cpow_of_lt h1 zero_lt_one
  rw [Complex.ofReal_one, one_cpow] at h
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun heq ↦ by simp [heq] at hs
  have hns : -s + 1 ≠ 0 := by intro h0; exact hs1 (by linear_combination -h0)
  rw [h]
  field_simp [hs1, hns]
  ring

/-- **First-order Euler--Maclaurin representation of `ζ(s)`.** For every `s` with `0 < s.re` and
`s ≠ 1`, `ζ(s) = s / (s - 1) - s ∫_1^∞ {t} t^{-(s + 1)} dt`. -/
theorem riemannZeta_eq_sub_integral_fract {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) -
      s * ∫ t : ℝ in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  set I : ℂ → ℂ := fun z ↦
    ∫ t : ℝ in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hI_diff : DifferentiableOn ℂ I {z : ℂ | 0 < z.re} := fun z hz ↦
    (hasDerivAt_integral_fract_mul_cpow hz).differentiableAt.differentiableWithinAt
  have hG : AnalyticOnNhd ℂ (fun z ↦ z - z * (z - 1) * I z) {z : ℂ | 0 < z.re} :=
    (differentiableOn_id.sub
      ((differentiableOn_id.mul (differentiableOn_id.sub_const 1)).mul hI_diff)).analyticOnNhd
      hopen
  have hZ : AnalyticOnNhd ℂ riemannZeta₁ {z : ℂ | 0 < z.re} :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hopen
  have heq : (fun z ↦ z - z * (z - 1) * I z) =ᶠ[𝓝 (2 : ℂ)] riemannZeta₁ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (1 : ℂ)) =O[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ ?_⟩
      simp
    have hL := LSeries_eq_mul_integral (f := (1 : ℕ → ℂ)) (r := 1) zero_le_one hz
      (LSeriesSummable_one_iff.mpr hz) hO
    rw [LSeries_one_eq_riemannZeta hz] at hL
    simp only [Pi.one_apply] at hL
    have hsplit : ∫ t : ℝ in Ioi (1 : ℝ),
        (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) * (t : ℂ) ^ (-(z + 1)) =
        (∫ t : ℝ in Ioi (1 : ℝ), (t : ℂ) ^ (-z)) - I z := by
      have hint1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-z)) (Ioi (1 : ℝ)) := by
        have hr : IntegrableOn (fun t : ℝ ↦ t ^ (-z.re)) (Ioi (1 : ℝ)) :=
          integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
        refine hr.mono' (measurable_ofReal.pow_const _).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), neg_re]
      have hint2 : IntegrableOn (fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
          (Ioi (1 : ℝ)) := integrableOn_fract_mul_cpow (zero_lt_one.trans hz)
      rw [← integral_sub hint1 hint2]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hfloor : (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℂ)) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        have hfl : (⌊t⌋₊ : ℝ) = t - Int.fract t := by
          have hint_eq : (⌊t⌋ : ℤ) = (⌊t⌋₊ : ℤ) :=
            Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le ht0.le,
              by exact_mod_cast Nat.lt_floor_add_one t⟩
          rw [Int.fract, hint_eq]
          push_cast
          ring
        exact_mod_cast hfl
      rw [hfloor, sub_mul]
      congr 1
      conv_lhs => arg 1; rw [← cpow_one (t : ℂ)]
      rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht0.ne')]
      congr 1
      ring
    rw [hsplit, integral_Ioi_one_cpow_neg hz] at hL
    rw [riemannZeta_eq_inv_sub_mul hz1] at hL
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    field_simp [hz1'] at hL ⊢
    linear_combination -hL
  have h := hG.eqOn_of_preconnected_of_eventuallyEq hZ (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) heq hs
  rw [riemannZeta_eq_inv_sub_mul hs1]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hs1']
  linear_combination -h

/-- Explicit upper bound `‖ζ(s)‖ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re` for `0 < s.re` and `s ≠ 1`. -/
theorem norm_riemannZeta_le_of_re_pos {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re := by
  rw [riemannZeta_eq_sub_integral_fract hs hs1]
  have hint_real : ∫ t : ℝ in Ioi (1 : ℝ), t ^ (-(s.re + 1)) = (s.re)⁻¹ := by
    have h := integral_Ioi_rpow_of_lt (a := -(s.re + 1)) (c := 1) (by linarith) zero_lt_one
    rw [Real.one_rpow] at h
    rw [h]
    have hne : -(s.re + 1) + 1 ≠ 0 := by linarith
    field_simp [hs.ne', hne]
    ring
  have hint_bound : ‖∫ t : ℝ in Ioi (1 : ℝ),
      ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ (s.re)⁻¹ := by
    calc ‖∫ t : ℝ in Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
        ≤ ∫ t : ℝ in Ioi (1 : ℝ), ‖((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ in Ioi (1 : ℝ), t ^ (-(s.re + 1)) := by
          refine setIntegral_mono_on (integrableOn_fract_mul_cpow hs).norm
            (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
            measurableSet_Ioi fun t ht ↦ ?_
          have ht0 : 0 < t := zero_lt_one.trans ht
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t),
            norm_cpow_eq_rpow_re_of_pos ht0]
          simp only [neg_re, add_re, one_re]
          exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Int.fract_lt_one t).le
      _ = (s.re)⁻¹ := hint_real
  calc ‖s / (s - 1) - s * ∫ t : ℝ in Ioi (1 : ℝ),
          ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s / (s - 1)‖ + ‖s * ∫ t : ℝ in Ioi (1 : ℝ),
          ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ := norm_sub_le _ _
    _ = ‖s‖ / ‖s - 1‖ + ‖s‖ * ‖∫ t : ℝ in Ioi (1 : ℝ),
          ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖ := by rw [norm_div, norm_mul]
    _ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ * (s.re)⁻¹ := by gcongr
    _ = ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re := by rw [div_eq_mul_inv (‖s‖) s.re]

/-- Explicit upper bound `‖ζ(s)‖ ≤ 12 ‖s‖` on `s.re ≥ 1 / 10` away from `1` (`‖s - 1‖ ≥ 1 / 2`). -/
theorem norm_riemannZeta_le_twelve_mul {s : ℂ} (hre : (1 : ℝ) / 10 ≤ s.re)
    (hd : (1 : ℝ) / 2 ≤ ‖s - 1‖) : ‖riemannZeta s‖ ≤ 12 * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hd; linarith
  have h1 : ‖s‖ / ‖s - 1‖ ≤ 2 * ‖s‖ := by
    rw [div_le_iff₀ (by linarith : 0 < ‖s - 1‖)]
    nlinarith [norm_nonneg s]
  have h2 : ‖s‖ / s.re ≤ 10 * ‖s‖ := by
    rw [div_le_iff₀ hs0]
    nlinarith [norm_nonneg s]
  linarith [norm_riemannZeta_le_of_re_pos hs0 hs1]

/-- Explicit upper bound `‖ζ(s)‖ ≤ 4 ‖s‖` on `s.re ≥ 1 / 2` away from `1` (`‖s - 1‖ ≥ 1 / 2`). -/
theorem norm_riemannZeta_le_four_mul {s : ℂ} (hre : (1 : ℝ) / 2 ≤ s.re)
    (hd : (1 : ℝ) / 2 ≤ ‖s - 1‖) : ‖riemannZeta s‖ ≤ 4 * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hd; linarith
  have h1 : ‖s‖ / ‖s - 1‖ ≤ 2 * ‖s‖ := by
    rw [div_le_iff₀ (by linarith : 0 < ‖s - 1‖)]
    nlinarith [norm_nonneg s]
  have h2 : ‖s‖ / s.re ≤ 2 * ‖s‖ := by
    rw [div_le_iff₀ hs0]
    nlinarith [norm_nonneg s]
  linarith [norm_riemannZeta_le_of_re_pos hs0 hs1]

/-- Uniform real-part lower bound `1 / 3 ≤ (ζ(s)).re` on the half-plane `2 ≤ s.re`. -/
theorem re_riemannZeta_ge_one_third {s : ℂ} (hs : 2 ≤ s.re) :
    (1 : ℝ) / 3 ≤ (riemannZeta s).re := by
  have hs1 : 1 < s.re := by linarith
  have hsum_s : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) := by
    have h := (Real.summable_nat_rpow_inv.mpr hs1).comp_injective Nat.succ_injective
    refine Summable.of_norm (h.congr fun n ↦ ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [one_div, norm_inv, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos hn, Function.comp_apply, Nat.cast_succ]
  have hpeel_s : riemannZeta s = 1 + ∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1, hsum_s.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, one_cpow, div_one, Nat.cast_add, Nat.cast_one]
    congr 1
    exact tsum_congr fun n ↦ by ring_nf
  have hzeta2 : HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) (π ^ 2 / 6) := hasSum_zeta_two
  have hzeta2_shift : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2) (π ^ 2 / 6 - 1) := by
    have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 2).mpr hzeta2
    have hfin : ∑ i ∈ Finset.range 2, (1 / (i : ℝ) ^ 2) = 1 := by
      simp [Finset.sum_range_succ]
    rw [hfin] at h1
    exact h1.congr_fun fun n ↦ by push_cast; rfl
  have hsum_tail : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ 2) := hzeta2_shift.summable
  have hterm_le (n : ℕ) : ‖1 / ((n : ℂ) + 2) ^ s‖ ≤ 1 / ((n : ℝ) + 2) ^ 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    rw [one_div, one_div, norm_inv,
      show ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos hn0, ← Real.rpow_two]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn0 _) (Real.rpow_le_rpow_of_exponent_le hn1 hs)
  have hsum_norm : Summable (fun n : ℕ ↦ ‖1 / ((n : ℂ) + 2) ^ s‖) :=
    hsum_tail.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  have htail : ‖∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ s‖ ≤ π ^ 2 / 6 - 1 := by
    calc ‖∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ s‖
        ≤ ∑' n : ℕ, ‖1 / ((n : ℂ) + 2) ^ s‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 2) ^ 2 := hsum_norm.tsum_le_tsum hterm_le hsum_tail
      _ = π ^ 2 / 6 - 1 := hzeta2_shift.tsum_eq
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hpi0 : 0 < π := Real.pi_pos
  have hre_ge : 1 - ‖∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ s‖ ≤ (riemannZeta s).re := by
    rw [hpeel_s, add_re, one_re]
    linarith [neg_le_of_abs_le (Complex.abs_re_le_norm (∑' n : ℕ, 1 / ((n : ℂ) + 2) ^ s))]
  nlinarith

/-! ### 2. Symmetries and zero indexing of `ξ` -/

/-- Distinct zeros of `ξ` as the support subtype of its divisor on `ℂ`. -/
abbrev ZetaZeroSupport : Type :=
  ↥(MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ).support

/-- The multiplicity of a nontrivial zero of `ζ` (as a positive natural number). -/
noncomputable def zetaZeroMult (ρ : ZetaZeroSupport) : ℕ :=
  (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ (ρ : ℂ)).toNat

/-- Definitional unfolding of `zetaZeroMult`. -/
theorem zetaZeroMult_def (ρ : ZetaZeroSupport) :
    zetaZeroMult ρ =
      (MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ (ρ : ℂ)).toNat := by
  rfl

/-- Multiplicity-expanded index type for all nontrivial zeros of `ζ`. -/
abbrev ZetaZeroIdx : Type := Σ ρ : ZetaZeroSupport, Fin (zetaZeroMult ρ)

/-- The complex location `ρ_i` of the `i`-th nontrivial zero (counted with multiplicity). -/
noncomputable def zetaZeroVal (i : ZetaZeroIdx) : ℂ := (i.1 : ℂ)

/-- Definitional unfolding of `zetaZeroVal`. -/
theorem zetaZeroVal_def (i : ZetaZeroIdx) : zetaZeroVal i = (i.1 : ℂ) := by rfl

private lemma analyticOnNhd_zetaEntireCompletion :
    AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion Set.univ :=
  fun z _ ↦ TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z

private lemma divisor_zetaEntireCompletion_nonneg (s : ℂ) :
    0 ≤ MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ s :=
  MeromorphicOn.AnalyticOnNhd.divisor_nonneg analyticOnNhd_zetaEntireCompletion s

private lemma meromorphicOrderAt_zetaEntireCompletion_ne_top (s : ℂ) :
    meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion s ≠ ⊤ :=
  analyticOnNhd_zetaEntireCompletion.meromorphicOrderAt_ne_top_of_exists_ne_zero
    isConnected_univ ⟨0, mem_univ 0, by simp⟩ (mem_univ s)

/-- The divisor of `ξ` is nonzero at `s` if and only if `ξ s = 0`. -/
theorem divisor_zetaEntireCompletion_ne_zero_iff (s : ℂ) :
    MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ s ≠ 0 ↔
      TauCeti.LFunctions.zetaEntireCompletion s = 0 := by
  have han := TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt s
  have hne := meromorphicOrderAt_zetaEntireCompletion_ne_top s
  rw [analyticOnNhd_zetaEntireCompletion.meromorphicOn.divisor_apply (mem_univ s)]
  constructor
  · intro h
    by_contra hnz
    have h0 : meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion s = 0 := by
      rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hnz]; rfl
    exact h (by simp [h0])
  · intro hz
    have hpos : (0 : WithTop ℤ) < meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion s := by
      rw [han.meromorphicOrderAt_eq]
      have hne0 : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 :=
        mt han.analyticOrderAt_eq_zero.mp (not_not.mpr hz)
      cases ho : analyticOrderAt TauCeti.LFunctions.zetaEntireCompletion s with
      | top =>
        exfalso
        apply hne
        rw [han.meromorphicOrderAt_eq, ho]; rfl
      | coe n =>
        have hn : 0 < n := Nat.pos_of_ne_zero (fun h ↦ hne0 (by simp [ho, h]))
        exact WithTop.coe_lt_coe.mpr (by exact_mod_cast hn)
    cases ho : meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion s with
    | top => exact (hne ho).elim
    | coe n =>
      rw [ho] at hpos
      have hn : 0 < n := WithTop.coe_lt_coe.mp hpos
      simpa using hn.ne'

/-- Every zero in the divisor support satisfies `ξ ρ = 0`. -/
theorem zetaEntireCompletion_zetaZeroVal (i : ZetaZeroIdx) :
    TauCeti.LFunctions.zetaEntireCompletion (zetaZeroVal i) = 0 :=
  (divisor_zetaEntireCompletion_ne_zero_iff _).mp i.1.property

/-- Every nontrivial zero has strictly positive multiplicity. -/
theorem zetaZeroMult_pos (ρ : ZetaZeroSupport) : 0 < zetaZeroMult ρ := by
  have hne : MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ (ρ : ℂ) ≠ 0 :=
    ρ.property
  have hge := divisor_zetaEntireCompletion_nonneg (ρ : ℂ)
  rw [zetaZeroMult_def]
  omega

/-- Cast identity for `zetaZeroMult`. -/
theorem intCast_zetaZeroMult (ρ : ZetaZeroSupport) :
    (zetaZeroMult ρ : ℤ) =
      MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ (ρ : ℂ) :=
  Int.toNat_of_nonneg (divisor_zetaEntireCompletion_nonneg _)

/-- Every nontrivial zero lies in the open critical strip `0 < Re ρ < 1` with `Im ρ ≠ 0`. -/
theorem zetaZeroVal_mem_criticalStrip (i : ZetaZeroIdx) :
    0 < (zetaZeroVal i).re ∧ (zetaZeroVal i).re < 1 ∧ (zetaZeroVal i).im ≠ 0 := by
  have hz := zetaEntireCompletion_zetaZeroVal i
  have hre := TauCeti.LFunctions.re_mem_Ioo_of_zetaEntireCompletion_eq_zero hz
  exact ⟨hre.1, hre.2,
    fun him ↦ TauCeti.LFunctions.zetaEntireCompletion_ne_zero_of_im_eq_zero him hz⟩

/-- Every nontrivial zero is nonzero. -/
theorem zetaZeroVal_ne_zero (i : ZetaZeroIdx) : zetaZeroVal i ≠ 0 := by
  intro h
  have := (zetaZeroVal_mem_criticalStrip i).1
  simp [h] at this

private lemma divisor_zetaEntireCompletion_one_sub (s : ℂ) :
    MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ (1 - s) =
      MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ s := by
  have hm := analyticOnNhd_zetaEntireCompletion.meromorphicOn
  rw [hm.divisor_apply (mem_univ _), hm.divisor_apply (mem_univ _)]
  have hcomp := meromorphicOrderAt_comp_of_deriv_ne_zero
    (f := TauCeti.LFunctions.zetaEntireCompletion) (g := fun z : ℂ ↦ 1 - z) (x := s)
    (by fun_prop) (by simp)
  have hfun : TauCeti.LFunctions.zetaEntireCompletion ∘ (fun z : ℂ ↦ 1 - z) =
      TauCeti.LFunctions.zetaEntireCompletion :=
    funext TauCeti.LFunctions.zetaEntireCompletion_one_sub
  rw [hfun] at hcomp
  rw [hcomp]

private lemma divisor_zetaEntireCompletion_conj (s : ℂ) :
    MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ (conj s) =
      MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ s := by
  have hm := analyticOnNhd_zetaEntireCompletion.meromorphicOn
  rw [hm.divisor_apply (mem_univ _), hm.divisor_apply (mem_univ _)]
  have hfun : conj ∘ TauCeti.LFunctions.zetaEntireCompletion ∘ conj =
      TauCeti.LFunctions.zetaEntireCompletion := by
    ext z
    simp [TauCeti.LFunctions.zetaEntireCompletion_conj]
  have hord := TauCeti.meromorphicOrderAt_conj_conj
    (f := TauCeti.LFunctions.zetaEntireCompletion) (x := s)
  rw [hfun] at hord
  rw [← hord]

private noncomputable def zetaZeroOneSubSupport : ZetaZeroSupport ≃ ZetaZeroSupport where
  toFun ρ := ⟨1 - (ρ : ℂ), by
    have h : MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ (1 - (ρ : ℂ)) ≠
        0 := by
      rw [divisor_zetaEntireCompletion_one_sub]; exact ρ.property
    exact h⟩
  invFun ρ := ⟨1 - (ρ : ℂ), by
    have h : MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ (1 - (ρ : ℂ)) ≠
        0 := by
      rw [divisor_zetaEntireCompletion_one_sub]; exact ρ.property
    exact h⟩
  left_inv ρ := Subtype.ext (by simp)
  right_inv ρ := Subtype.ext (by simp)

private lemma zetaZeroMult_oneSubSupport (ρ : ZetaZeroSupport) :
    zetaZeroMult (zetaZeroOneSubSupport ρ) = zetaZeroMult ρ := by
  simp [zetaZeroMult_def, zetaZeroOneSubSupport, divisor_zetaEntireCompletion_one_sub]

/-- Reflection involution `ρ ↦ 1 - ρ` on the multiplicity-indexed nontrivial zeros. -/
noncomputable def zetaZeroOneSub : ZetaZeroIdx ≃ ZetaZeroIdx :=
  Equiv.sigmaCongr zetaZeroOneSubSupport fun ρ ↦
    (Fin.castOrderIso (zetaZeroMult_oneSubSupport ρ).symm).toEquiv

/-- Evaluating `zetaZeroVal` after the reflection `ρ ↦ 1 - ρ` yields `1 - zetaZeroVal i`. -/
@[simp]
theorem zetaZeroVal_zetaZeroOneSub (i : ZetaZeroIdx) :
    zetaZeroVal (zetaZeroOneSub i) = 1 - zetaZeroVal i := by rcases i with ⟨ρ, j⟩; rfl

private noncomputable def zetaZeroConjSupport : ZetaZeroSupport ≃ ZetaZeroSupport where
  toFun ρ := ⟨conj (ρ : ℂ), by
    change MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ (conj (ρ : ℂ)) ≠ 0
    rw [divisor_zetaEntireCompletion_conj]; exact ρ.property⟩
  invFun ρ := ⟨conj (ρ : ℂ), by
    change MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ (conj (ρ : ℂ)) ≠ 0
    rw [divisor_zetaEntireCompletion_conj]; exact ρ.property⟩
  left_inv ρ := Subtype.ext (by simp)
  right_inv ρ := Subtype.ext (by simp)

private lemma zetaZeroMult_conjSupport (ρ : ZetaZeroSupport) :
    zetaZeroMult (zetaZeroConjSupport ρ) = zetaZeroMult ρ := by
  simp [zetaZeroMult_def, zetaZeroConjSupport, divisor_zetaEntireCompletion_conj]

/-- Conjugation involution `ρ ↦ conj ρ` on the multiplicity-indexed nontrivial zeros. -/
noncomputable def zetaZeroConj : ZetaZeroIdx ≃ ZetaZeroIdx :=
  Equiv.sigmaCongr zetaZeroConjSupport fun ρ ↦
    (Fin.castOrderIso (zetaZeroMult_conjSupport ρ).symm).toEquiv

/-- Evaluating `zetaZeroVal` after conjugation `ρ ↦ conj ρ` yields `conj (zetaZeroVal i)`. -/
@[simp]
theorem zetaZeroVal_zetaZeroConj (i : ZetaZeroIdx) :
    zetaZeroVal (zetaZeroConj i) = conj (zetaZeroVal i) := by rcases i with ⟨ρ, j⟩; rfl

/-- Reflection across the critical line `ρ ↦ 1 - conj ρ` on the nontrivial zeros. -/
noncomputable def zetaZeroOneSubConj : ZetaZeroIdx ≃ ZetaZeroIdx :=
  zetaZeroConj.trans zetaZeroOneSub

/-- Evaluating `zetaZeroVal` after critical-line reflection yields `1 - conj (zetaZeroVal i)`. -/
@[simp]
theorem zetaZeroVal_zetaZeroOneSubConj (i : ZetaZeroIdx) :
    zetaZeroVal (zetaZeroOneSubConj i) = 1 - conj (zetaZeroVal i) := by
  simp [zetaZeroOneSubConj]

/-- Only finitely many nontrivial zeros (counted with multiplicity) have norm at most `R`. -/
theorem finite_zetaZeroIdx_norm_le (R : ℝ) :
    {i : ZetaZeroIdx | ‖zetaZeroVal i‖ ≤ R}.Finite := by
  have hfin : {ρ : ZetaZeroSupport | ‖(ρ : ℂ)‖ ≤ R}.Finite :=
    MeromorphicOn.divisor_norm_sublevel_finite TauCeti.LFunctions.zetaEntireCompletion R
  have hsub : {i : ZetaZeroIdx | ‖zetaZeroVal i‖ ≤ R} ⊆
      ⋃ ρ ∈ {ρ : ZetaZeroSupport | ‖(ρ : ℂ)‖ ≤ R},
        (fun j : Fin (zetaZeroMult ρ) ↦ (⟨ρ, j⟩ : ZetaZeroIdx)) '' Set.univ := by
    rintro ⟨ρ, j⟩ hρ
    exact Set.mem_biUnion hρ ⟨j, trivial, rfl⟩
  exact (hfin.biUnion fun ρ _ ↦ Set.toFinite _).subset hsub

/-- Summability of `‖ρ_i‖ ^ (-p)` over all nontrivial zeros (with multiplicity) for `p > 1`. -/
theorem summable_zetaZeroVal_norm_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun i : ZetaZeroIdx ↦ ‖zetaZeroVal i‖ ^ (-p)) := by
  have hsupp := TauCeti.LFunctions.orderLE_zetaEntireCompletion.summable_divisor_mul_norm_rpow
    TauCeti.LFunctions.differentiable_zetaEntireCompletion hp
  refine (summable_sigma_of_nonneg (fun i : ZetaZeroIdx ↦
    Real.rpow_nonneg (norm_nonneg (zetaZeroVal i)) (-p))).mpr ⟨fun ρ ↦
      (hasSum_fintype _).summable, hsupp.congr fun ρ ↦ ?_⟩
  rw [tsum_fintype]
  simp only [zetaZeroVal_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Int.cast_natCast, intCast_zetaZeroMult]

/-- Summability of `(‖ρ_i‖ ^ 2)⁻¹` over all nontrivial zeros (with multiplicity). -/
theorem summable_zetaZeroVal_inv_norm_sq :
    Summable (fun i : ZetaZeroIdx ↦ (‖zetaZeroVal i‖ ^ 2)⁻¹) :=
  (summable_zetaZeroVal_norm_rpow (by norm_num : (1 : ℝ) < 2)).congr fun _ ↦ by
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_two]

/-! ### 3. Genus-one canonical product and Hadamard factorization of `ξ` -/

/-- The genus-one canonical product over all nontrivial zeros of `ζ`. -/
noncomputable def zetaCanonicalProd (s : ℂ) : ℂ :=
  ∏' i : ZetaZeroIdx, weierstrassFactor 1 (s / zetaZeroVal i)

/-- Definitional unfolding of `zetaCanonicalProd`. -/
theorem zetaCanonicalProd_def (s : ℂ) :
    zetaCanonicalProd s = ∏' i : ZetaZeroIdx, weierstrassFactor 1 (s / zetaZeroVal i) := by rfl

private lemma differentiable_finset_prod {ι : Type*} (F : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ F, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun s ↦ ∏ i ∈ F, f i s) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.prod_insert ha] using h1.fun_mul h2

private lemma eventually_norm_weierstrass_sub_one_le {K : Set ℂ} (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i : ZetaZeroIdx in cofinite, ∀ s ∈ K,
      ‖weierstrassFactor 1 (s / zetaZeroVal i) - 1‖ ≤ (3 * M ^ 2) * (‖zetaZeroVal i‖ ^ 2)⁻¹ := by
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  filter_upwards [(finite_zetaZeroIdx_norm_le (max M 0)).eventually_cofinite_notMem] with i hi s hs
  have hsM : ‖s‖ ≤ max M 0 := (mem_closedBall_zero_iff.mp (hM hs)).trans (le_max_left _ _)
  have hiM : max M 0 < ‖zetaZeroVal i‖ := not_le.mp hi
  have hi0 : 0 < ‖zetaZeroVal i‖ := (le_max_right M 0).trans_lt hiM
  have hdiv : ‖s / zetaZeroVal i‖ ≤ 1 := (norm_div s _).trans_le ((div_le_one hi0).mpr
    (hsM.trans hiM.le))
  calc ‖weierstrassFactor 1 (s / zetaZeroVal i) - 1‖
      ≤ 3 * ‖s / zetaZeroVal i‖ ^ 2 :=
        (norm_weierstrassFactor_sub_one_le 1 hdiv).trans
          (by nlinarith [sq_nonneg ‖s / zetaZeroVal i‖])
    _ = 3 * ‖s‖ ^ 2 * (‖zetaZeroVal i‖ ^ 2)⁻¹ := by rw [norm_div, div_pow, div_eq_mul_inv]; ring
    _ ≤ (3 * (max M 0) ^ 2) * (‖zetaZeroVal i‖ ^ 2)⁻¹ := by gcongr

private lemma summable_norm_weierstrass_sub_one (s : ℂ) :
    Summable (fun i : ZetaZeroIdx ↦ ‖weierstrassFactor 1 (s / zetaZeroVal i) - 1‖) := by
  obtain ⟨M, _, hbd⟩ := eventually_norm_weierstrass_sub_one_le (isCompact_singleton (x := s))
  refine (summable_zetaZeroVal_inv_norm_sq.mul_left (3 * M ^ 2)).of_norm_bounded_eventually ?_
  filter_upwards [hbd] with i hi; simpa using hi s rfl

/-- The canonical product converges locally uniformly on `ℂ`. -/
private lemma hasProdLocallyUniformlyOn_zetaCanonicalProd :
    HasProdLocallyUniformlyOn (fun i : ZetaZeroIdx ↦ fun s : ℂ ↦
      weierstrassFactor 1 (s / zetaZeroVal i)) zetaCanonicalProd Set.univ := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
  obtain ⟨M, _, hbd⟩ := eventually_norm_weierstrass_sub_one_le hK
  have hprod := Summable.hasProdUniformlyOn_one_add
    (f := fun i : ZetaZeroIdx ↦ fun s : ℂ ↦ weierstrassFactor 1 (s / zetaZeroVal i) - 1)
    hK (summable_zetaZeroVal_inv_norm_sq.mul_left (3 * M ^ 2)) hbd
    (fun i ↦ (((differentiable_weierstrassFactor 1).comp
      (differentiable_id.div_const (zetaZeroVal i))).sub_const 1).continuous.continuousOn)
  refine (hprod.congr (Eventually.of_forall fun F s _ ↦
    Finset.prod_congr rfl fun i _ ↦ by ring)).congr_right fun s _ ↦ ?_
  simp [zetaCanonicalProd_def]

/-- The canonical product is an entire function. -/
theorem differentiable_zetaCanonicalProd : Differentiable ℂ zetaCanonicalProd := by
  rw [← differentiableOn_univ]
  have htend : TendstoLocallyUniformlyOn
      (fun F s ↦ ∏ i ∈ F, weierstrassFactor 1 (s / zetaZeroVal i))
      zetaCanonicalProd atTop Set.univ := hasProdLocallyUniformlyOn_zetaCanonicalProd
  refine htend.differentiableOn (Eventually.of_forall fun F ↦ ?_) isOpen_univ
  exact (differentiable_finset_prod F fun i _ ↦ (differentiable_weierstrassFactor 1).comp
    (differentiable_id.div_const (zetaZeroVal i))).differentiableOn

private lemma zetaCanonicalProd_zero : zetaCanonicalProd 0 = 1 := by simp [zetaCanonicalProd_def]

private lemma zetaCanonicalProd_split (F : Finset ZetaZeroIdx) (s : ℂ) :
    zetaCanonicalProd s =
      (∏ i ∈ F, weierstrassFactor 1 (s / zetaZeroVal i)) *
        ∏' i : ↑(F : Set ZetaZeroIdx)ᶜ, weierstrassFactor 1 (s / zetaZeroVal i.val) := by
  have htail_m : Multipliable (fun i : ↑(F : Set ZetaZeroIdx)ᶜ ↦
      weierstrassFactor 1 (s / zetaZeroVal i.val)) := by
    simpa [add_sub_cancel] using
      multipliable_one_add_of_summable ((summable_norm_weierstrass_sub_one s).subtype _)
  have hfin_m : Multipliable (fun i : ↑(F : Set ZetaZeroIdx) ↦
      weierstrassFactor 1 (s / zetaZeroVal i.val)) := (hasProd_fintype _).multipliable
  rw [zetaCanonicalProd_def, ← Multipliable.tprod_mul_tprod_compl hfin_m htail_m, tprod_fintype]
  congr 1
  exact Finset.prod_bij (fun (b : ↑(F : Set ZetaZeroIdx)) _ ↦ b.val) (fun b _ ↦ b.property)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma differentiableOn_tailProd (F : Finset ZetaZeroIdx) :
    Differentiable ℂ (fun s : ℂ ↦
      ∏' i : ↑(F : Set ZetaZeroIdx)ᶜ, weierstrassFactor 1 (s / zetaZeroVal i.val)) := by
  rw [← differentiableOn_univ]
  have hloc : TendstoLocallyUniformlyOn
      (fun G : Finset ↑(F : Set ZetaZeroIdx)ᶜ ↦ fun s : ℂ ↦
        ∏ i ∈ G, weierstrassFactor 1 (s / zetaZeroVal i.val))
      (fun s : ℂ ↦ ∏' i : ↑(F : Set ZetaZeroIdx)ᶜ,
        weierstrassFactor 1 (s / zetaZeroVal i.val)) atTop Set.univ := by
    refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
    obtain ⟨M, _, hbd⟩ := eventually_norm_weierstrass_sub_one_le hK
    have hbd' : ∀ᶠ i : ↑(F : Set ZetaZeroIdx)ᶜ in cofinite, ∀ s ∈ K,
        ‖weierstrassFactor 1 (s / zetaZeroVal i.val) - 1‖ ≤
          (3 * M ^ 2) * (‖zetaZeroVal i.val‖ ^ 2)⁻¹ :=
      Subtype.coe_injective.tendsto_cofinite.eventually hbd
    have hprod := Summable.hasProdUniformlyOn_one_add
      (f := fun i : ↑(F : Set ZetaZeroIdx)ᶜ ↦ fun s : ℂ ↦
        weierstrassFactor 1 (s / zetaZeroVal i.val) - 1)
      hK ((summable_zetaZeroVal_inv_norm_sq.mul_left (3 * M ^ 2)).subtype _) hbd'
      (fun i ↦ (((differentiable_weierstrassFactor 1).comp
        (differentiable_id.div_const (zetaZeroVal i.val))).sub_const 1).continuous.continuousOn)
    exact (hprod.congr (Eventually.of_forall fun G s _ ↦
      Finset.prod_congr rfl fun i _ ↦ by ring)).congr_right fun _ _ ↦ by simp
  exact hloc.differentiableOn
    (Eventually.of_forall fun G ↦ (differentiable_finset_prod G fun i _ ↦
      (differentiable_weierstrassFactor 1).comp
        (differentiable_id.div_const (zetaZeroVal i.val))).differentiableOn) isOpen_univ

private lemma tailProd_ne_zero {F : Finset ZetaZeroIdx} {s : ℂ}
    (hs : ∀ i : ZetaZeroIdx, i ∉ F → s ≠ zetaZeroVal i) :
    (∏' i : ↑(F : Set ZetaZeroIdx)ᶜ, weierstrassFactor 1 (s / zetaZeroVal i.val)) ≠ 0 := by
  have hne : ∀ i : ↑(F : Set ZetaZeroIdx)ᶜ,
      1 + (weierstrassFactor 1 (s / zetaZeroVal i.val) - 1) ≠ 0 := fun i ↦ by
    rw [add_sub_cancel, ne_eq, weierstrassFactor_eq_zero_iff 1]
    exact fun hdiv ↦ hs i.val i.property ((div_eq_one_iff_eq (zetaZeroVal_ne_zero i.val)).mp hdiv)
  simpa [add_sub_cancel] using
    tprod_one_add_ne_zero_of_summable hne ((summable_norm_weierstrass_sub_one s).subtype _)

private lemma divisor_zetaCanonicalProd :
    MeromorphicOn.divisor zetaCanonicalProd Set.univ =
      MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ := by
  have hmP : MeromorphicOn zetaCanonicalProd Set.univ :=
    fun z _ ↦ (differentiable_zetaCanonicalProd.analyticAt z).meromorphicAt
  have hmξ : MeromorphicOn TauCeti.LFunctions.zetaEntireCompletion Set.univ :=
    analyticOnNhd_zetaEntireCompletion.meromorphicOn
  ext z
  rw [hmP.divisor_apply (mem_univ z), hmξ.divisor_apply (mem_univ z)]
  set F : Finset ZetaZeroIdx := (finite_zetaZeroIdx_norm_le (‖z‖ + 1)).toFinset
  have hsplit : zetaCanonicalProd = fun s : ℂ ↦
      (∏ i ∈ F, weierstrassFactor 1 (s / zetaZeroVal i)) *
        ∏' i : ↑(F : Set ZetaZeroIdx)ᶜ, weierstrassFactor 1 (s / zetaZeroVal i.val) :=
    funext (zetaCanonicalProd_split F)
  have hQ_ne : (∏' i : ↑(F : Set ZetaZeroIdx)ᶜ,
      weierstrassFactor 1 (z / zetaZeroVal i.val)) ≠ 0 :=
    tailProd_ne_zero fun i hi hiz ↦ hi (by rw [Set.Finite.mem_toFinset]; simp [← hiz])
  have hQ_ord : meromorphicOrderAt
      (fun s : ℂ ↦ ∏' i : ↑(F : Set ZetaZeroIdx)ᶜ,
        weierstrassFactor 1 (s / zetaZeroVal i.val)) z = 0 := by
    have han := (differentiableOn_tailProd F).analyticAt z
    rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr hQ_ne]; rfl
  have hfac_ord (i : ZetaZeroIdx) :
      meromorphicOrderAt (fun s : ℂ ↦ weierstrassFactor 1 (s / zetaZeroVal i)) z =
        if zetaZeroVal i = z then (1 : ℤ) else (0 : ℤ) := by
    have han : AnalyticAt ℂ (fun s : ℂ ↦ weierstrassFactor 1 (s / zetaZeroVal i)) z :=
      ((differentiable_weierstrassFactor 1).comp
        (differentiable_id.div_const (zetaZeroVal i))).analyticAt z
    split_ifs with hiz
    · have hcomp := meromorphicOrderAt_comp_of_deriv_ne_zero (f := weierstrassFactor 1)
        (g := fun s : ℂ ↦ s / zetaZeroVal i) (x := z)
        ((differentiable_id.div_const (zetaZeroVal i)).analyticAt z)
        (by
          have hd : deriv (fun s : ℂ ↦ s / zetaZeroVal i) z = (zetaZeroVal i)⁻¹ := by
            simp [div_eq_mul_inv]
          rw [hd]; exact inv_ne_zero (zetaZeroVal_ne_zero i))
      have hdiv : z / zetaZeroVal i = 1 := div_eq_one_iff_eq (zetaZeroVal_ne_zero i) |>.mpr hiz.symm
      rw [hdiv, (analyticAt_weierstrassFactor 1 1).meromorphicOrderAt_eq,
        analyticOrderAt_weierstrassFactor_one 1] at hcomp
      exact hcomp
    · rw [han.meromorphicOrderAt_eq, han.analyticOrderAt_eq_zero.mpr]
      · rfl
      · rw [ne_eq, weierstrassFactor_eq_zero_iff 1]
        exact fun hdiv ↦ hiz ((div_eq_one_iff_eq (zetaZeroVal_ne_zero i)).mp hdiv).symm
  have hprod_ord : meromorphicOrderAt zetaCanonicalProd z =
      ((F.filter fun i ↦ zetaZeroVal i = z).card : ℤ) := by
    have hdiff_F : Differentiable ℂ (fun s : ℂ ↦
        ∏ i ∈ F, weierstrassFactor 1 (s / zetaZeroVal i)) :=
      differentiable_finset_prod F fun i _ ↦ (differentiable_weierstrassFactor 1).comp
        (differentiable_id.div_const (zetaZeroVal i))
    have hm_fac : ∀ i ∈ F, MeromorphicAt (fun s : ℂ ↦ weierstrassFactor 1 (s / zetaZeroVal i)) z :=
      fun i _ ↦ (((differentiable_weierstrassFactor 1).comp
        (differentiable_id.div_const (zetaZeroVal i))).analyticAt z).meromorphicAt
    rw [hsplit, fun_meromorphicOrderAt_mul (hdiff_F.analyticAt z).meromorphicAt
      ((differentiableOn_tailProd F).analyticAt z).meromorphicAt, hQ_ord, add_zero,
      meromorphicOrderAt_fun_prod hm_fac]
    simp_rw [hfac_ord]
    rw [← WithTop.coe_sum]
    congr 1
    simp [Finset.sum_boole]
  rw [hprod_ord, WithTop.untop₀_coe]
  by_cases hz : MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ z = 0
  · have hfilt : F.filter (fun i ↦ zetaZeroVal i = z) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ hiz
      have hne := i.1.property
      rw [← zetaZeroVal_def i, hiz] at hne
      exact hne hz
    rw [hfilt, Finset.card_empty, Nat.cast_zero, ← hmξ.divisor_apply (mem_univ z), hz]
  · set ρ : ZetaZeroSupport := ⟨z, hz⟩
    have hcard : (F.filter fun i ↦ zetaZeroVal i = z).card = zetaZeroMult ρ := by
      have heq : F.filter (fun i ↦ zetaZeroVal i = z) =
          Finset.univ.map ⟨fun j : Fin (zetaZeroMult ρ) ↦ (⟨ρ, j⟩ : ZetaZeroIdx),
            fun _ _ h ↦ by simpa using h⟩ := by
        ext ⟨ρ', j'⟩
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          Finset.mem_map, Finset.mem_univ, true_and, F]
        constructor
        · rintro ⟨_, hiz⟩
          have hρeq : ρ' = ρ := Subtype.ext hiz
          subst hρeq
          exact ⟨j', rfl⟩
        · rintro ⟨j, hj⟩
          cases hj
          exact ⟨by simp [zetaZeroVal_def, ρ], rfl⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [hcard, intCast_zetaZeroMult ρ, hmξ.divisor_apply (mem_univ z)]

/-- Finite pigeonhole lemma: in any nonempty interval `[a, b]`, there is a point `r` separated
from every value `f i` (`i ∈ F`) by at least `(b - a) / (2 * (F.card + 1))`. -/
theorem exists_mem_Icc_abs_sub_ge {ι : Type*} (F : Finset ι) (f : ι → ℝ)
    {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Icc a b, ∀ i ∈ F, (b - a) / (2 * ((F.card : ℝ) + 1)) ≤ |r - f i| := by
  classical
  set N : ℕ := F.card + 1
  have hN : (0 : ℝ) < N := by positivity
  set h : ℝ := (b - a) / N
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hN
  set hit : Finset ℕ := (F.filter fun i ↦ a ≤ f i).image fun i ↦ ⌊(f i - a) / h⌋₊
  have hcard : hit.card < (Finset.range N).card := by
    calc hit.card ≤ (F.filter fun i ↦ a ≤ f i).card := Finset.card_image_le
      _ ≤ F.card := Finset.card_filter_le _ _
      _ < N := Nat.lt_succ_self _
      _ = (Finset.range N).card := (Finset.card_range N).symm
  obtain ⟨k, hk_range, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hk_lt : k < N := Finset.mem_range.mp hk_range
  set r : ℝ := a + ((k : ℝ) + 1 / 2) * h
  have hr_mem : r ∈ Icc a b := by
    refine ⟨by dsimp [r]; nlinarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
    have hk1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk_lt
    have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ _ hN.ne'
    dsimp [r]
    nlinarith
  refine ⟨r, hr_mem, fun i hi ↦ ?_⟩
  have hhalf : (b - a) / (2 * ((F.card : ℝ) + 1)) = h / 2 := by
    dsimp [h, N]; push_cast; field_simp
  rw [hhalf]
  by_cases hfa : a ≤ f i
  · have hne : ⌊(f i - a) / h⌋₊ ≠ k := fun heq ↦
      hk_not (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hfa⟩, heq⟩)
    have hnn : 0 ≤ (f i - a) / h := div_nonneg (sub_nonneg.mpr hfa) hh.le
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfl : (f i - a) / h < (k : ℝ) := by
        have h1 : ⌊(f i - a) / h⌋₊ + 1 ≤ k := hlt
        have h2 : (f i - a) / h < (⌊(f i - a) / h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
        have h3 : ((⌊(f i - a) / h⌋₊ : ℝ) + 1) ≤ k := by exact_mod_cast h1
        linarith
      have hfi : f i < a + (k : ℝ) * h := by
        have := (div_lt_iff₀ hh).mp hfl
        linarith
      have : h / 2 ≤ r - f i := by dsimp [r]; linarith
      exact this.trans (le_abs_self _)
    · have hfl : ((k : ℝ) + 1) ≤ (f i - a) / h := by
        have h1 : k + 1 ≤ ⌊(f i - a) / h⌋₊ := hgt
        have h2 : (⌊(f i - a) / h⌋₊ : ℝ) ≤ (f i - a) / h := Nat.floor_le hnn
        have h3 : ((k : ℝ) + 1) ≤ ⌊(f i - a) / h⌋₊ := by exact_mod_cast h1
        linarith
      have hfi : a + ((k : ℝ) + 1) * h ≤ f i := by
        have := (le_div_iff₀ hh).mp hfl
        linarith
      have : h / 2 ≤ f i - r := by dsimp [r]; linarith
      exact this.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · have : h / 2 ≤ r - f i := by dsimp [r]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact this.trans (le_abs_self _)

private lemma norm_zetaCanonicalProd_ge_on_good_circle {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ∃ C > 0, ∀ R : ℝ, 1 ≤ R →
      ∃ r ∈ Icc R (2 * R), ∀ z ∈ sphere (0 : ℂ) r,
        Real.exp (-(C * R ^ q +
          ((finite_zetaZeroIdx_norm_le (6 * R)).toFinset.card : ℝ) *
            Real.log (24 * (((finite_zetaZeroIdx_norm_le (6 * R)).toFinset.card : ℝ) + 1)))) ≤
          ‖zetaCanonicalProd z‖ := by
  set S : ℝ := ∑' i : ZetaZeroIdx, ‖zetaZeroVal i‖ ^ (-q)
  have hS_sum : Summable (fun i : ZetaZeroIdx ↦ ‖zetaZeroVal i‖ ^ (-q)) :=
    summable_zetaZeroVal_norm_rpow hq1
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  set C : ℝ := (6 + 6 ^ (q - 1)) * 2 ^ q * S + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun R hR1 ↦ ?_⟩
  set F : Finset ZetaZeroIdx := (finite_zetaZeroIdx_norm_le (6 * R)).toFinset
  obtain ⟨r, hr_mem, hr_sep⟩ :=
    exists_mem_Icc_abs_sub_ge F (fun i ↦ ‖zetaZeroVal i‖) (by linarith : R < 2 * R)
  have hr_pos : 0 < r := by linarith [hr_mem.1]
  refine ⟨r, hr_mem, fun z hz ↦ ?_⟩
  have hz_norm : ‖z‖ = r := by simpa [mem_sphere_iff_norm] using hz
  rw [zetaCanonicalProd_split F z, norm_mul]
  -- 1. Lower bound on the infinite tail (where ‖ρ_i‖ > 6R ≥ 3r, so ‖z/ρ_i‖ ≤ 1/3).
  have htail_ge : Real.exp (-(6 * r ^ q * S)) ≤
      ‖∏' i : ↑(F : Set ZetaZeroIdx)ᶜ, weierstrassFactor 1 (z / zetaZeroVal i.val)‖ := by
    have htail_m : Multipliable (fun i : ↑(F : Set ZetaZeroIdx)ᶜ ↦
        weierstrassFactor 1 (z / zetaZeroVal i.val)) := by
      simpa [add_sub_cancel] using
        multipliable_one_add_of_summable ((summable_norm_weierstrass_sub_one z).subtype _)
    rw [Multipliable.norm_tprod htail_m]
    have hterm_log (i : ↑(F : Set ZetaZeroIdx)ᶜ) :
        -(6 * r ^ q * ‖zetaZeroVal i.val‖ ^ (-q)) ≤
          Real.log ‖weierstrassFactor 1 (z / zetaZeroVal i.val)‖ := by
      have hgt : 6 * R < ‖zetaZeroVal i.val‖ := by
        have hnot := i.property
        simp only [Set.mem_compl_iff, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          not_le, F] at hnot
        exact hnot
      have hρ0 : 0 < ‖zetaZeroVal i.val‖ := by linarith
      have hrat : ‖z / zetaZeroVal i.val‖ ≤ 1 / 3 := by
        rw [norm_div, hz_norm, div_le_iff₀ hρ0]; linarith [hr_mem.2]
      have hdev : ‖weierstrassFactor 1 (z / zetaZeroVal i.val) - 1‖ ≤
          3 * ‖z / zetaZeroVal i.val‖ ^ 2 :=
        (norm_weierstrassFactor_sub_one_le 1 (hrat.trans (by norm_num))).trans
          (by nlinarith [sq_nonneg ‖z / zetaZeroVal i.val‖])
      have hdev_half : ‖weierstrassFactor 1 (z / zetaZeroVal i.val) - 1‖ ≤ 1 / 2 := by
        have : 3 * ‖z / zetaZeroVal i.val‖ ^ 2 ≤ 3 * (1 / 3 : ℝ) ^ 2 := by gcongr
        linarith
      have hnorm_ge : 1 - ‖weierstrassFactor 1 (z / zetaZeroVal i.val) - 1‖ ≤
          ‖weierstrassFactor 1 (z / zetaZeroVal i.val)‖ := by
        have := norm_sub_norm_le (1 : ℂ) (1 - weierstrassFactor 1 (z / zetaZeroVal i.val))
        rw [sub_sub_cancel, norm_one, norm_sub_rev] at this; linarith
      -- For t ∈ [0, 1/2], -2t ≤ log(1 - t).
      have hlog_ineq : -(2 * ‖weierstrassFactor 1 (z / zetaZeroVal i.val) - 1‖) ≤
          Real.log ‖weierstrassFactor 1 (z / zetaZeroVal i.val)‖ := by
        set t := ‖weierstrassFactor 1 (z / zetaZeroVal i.val) - 1‖
        have ht0 : 0 ≤ t := norm_nonneg _
        have h1t : 0 < 1 - t := by linarith
        have hstep1 : Real.log (1 - t) ≤ Real.log ‖weierstrassFactor 1 (z / zetaZeroVal i.val)‖ :=
          Real.log_le_log h1t hnorm_ge
        -- exp(-2t) ≤ 1 - t since (1 - t) exp(2t) ≥ (1 - t)(1 + 2t) = 1 + t(1 - 2t) ≥ 1.
        have hstep2 : -(2 * t) ≤ Real.log (1 - t) := by
          rw [Real.le_log_iff_exp_le h1t, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
          nlinarith [Real.add_one_le_exp (2 * t)]
        linarith
      have hpow : ‖z / zetaZeroVal i.val‖ ^ 2 ≤ ‖z / zetaZeroVal i.val‖ ^ q := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _)
          (hrat.trans (by norm_num)) (by linarith) hq2.le
      have hpow_eq : ‖z / zetaZeroVal i.val‖ ^ q = r ^ q * ‖zetaZeroVal i.val‖ ^ (-q) := by
        rw [norm_div, hz_norm, Real.div_rpow hr_pos.le hρ0.le, Real.rpow_neg hρ0.le,
          div_eq_mul_inv]
      linarith
    have hlog_sum : Summable (fun i : ↑(F : Set ZetaZeroIdx)ᶜ ↦
        Real.log ‖weierstrassFactor 1 (z / zetaZeroVal i.val)‖) := by
      have hls := ((summable_norm_weierstrass_sub_one z).subtype
        (· ∈ (F : Set ZetaZeroIdx)ᶜ)).summable_log_norm_one_add
      simpa [add_sub_cancel] using hls
    have hpos_i : ∀ i : ↑(F : Set ZetaZeroIdx)ᶜ,
        0 < ‖weierstrassFactor 1 (z / zetaZeroVal i.val)‖ := fun i ↦ by
      have hgt : 6 * R < ‖zetaZeroVal i.val‖ := by
        have hnot := i.property
        simp only [Set.mem_compl_iff, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
          not_le, F] at hnot
        exact hnot
      have hne : z / zetaZeroVal i.val ≠ 1 := fun h1 ↦ by
        have := (div_eq_one_iff_eq (zetaZeroVal_ne_zero i.val)).mp h1
        linarith [hr_mem.2, congrArg norm this]
      exact norm_pos_iff.mpr ((weierstrassFactor_eq_zero_iff 1).not.mpr hne)
    rw [← Real.rexp_tsum_eq_tprod hpos_i hlog_sum]
    apply Real.exp_le_exp.mpr
    have hlow_sum : Summable (fun i : ↑(F : Set ZetaZeroIdx)ᶜ ↦
        -(6 * r ^ q * ‖zetaZeroVal i.val‖ ^ (-q))) :=
      ((hS_sum.subtype _).mul_left (6 * r ^ q)).neg
    calc -(6 * r ^ q * S)
        ≤ -(6 * r ^ q * ∑' i : ↑(F : Set ZetaZeroIdx)ᶜ, ‖zetaZeroVal i.val‖ ^ (-q)) := by
          have hle : ∑' i : ↑(F : Set ZetaZeroIdx)ᶜ, ‖zetaZeroVal i.val‖ ^ (-q) ≤ S := by
            rw [tsum_subtype (F : Set ZetaZeroIdx)ᶜ (fun i ↦ ‖zetaZeroVal i‖ ^ (-q))]
            exact (hS_sum.indicator _).tsum_le_tsum
              (fun i ↦ Set.indicator_le_self' (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) i)
              hS_sum
          nlinarith [Real.rpow_nonneg hr_pos.le q]
      _ = ∑' i : ↑(F : Set ZetaZeroIdx)ᶜ, -(6 * r ^ q * ‖zetaZeroVal i.val‖ ^ (-q)) := by
          rw [tsum_neg, tsum_mul_left]
      _ ≤ ∑' i : ↑(F : Set ZetaZeroIdx)ᶜ,
            Real.log ‖weierstrassFactor 1 (z / zetaZeroVal i.val)‖ :=
          hlow_sum.tsum_le_tsum hterm_log hlog_sum
  -- 2. Lower bound on the finite product over F (‖ρ_i‖ ≤ 6R).
  have hfin_ge : Real.exp (-(6 ^ (q - 1) * r ^ q * S +
      (F.card : ℝ) * Real.log (24 * ((F.card : ℝ) + 1)))) ≤
      ‖∏ i ∈ F, weierstrassFactor 1 (z / zetaZeroVal i)‖ := by
    rw [norm_prod]
    have hfac (i : ZetaZeroIdx) (hi : i ∈ F) :
        Real.exp (-(6 ^ (q - 1) * r ^ q * ‖zetaZeroVal i‖ ^ (-q) +
          Real.log (24 * ((F.card : ℝ) + 1)))) ≤
          ‖weierstrassFactor 1 (z / zetaZeroVal i)‖ := by
      have hρ_le : ‖zetaZeroVal i‖ ≤ 6 * R := by simpa [F, Set.Finite.mem_toFinset] using hi
      have hρ_pos : 0 < ‖zetaZeroVal i‖ := norm_pos_iff.mpr (zetaZeroVal_ne_zero i)
      have hsep : R / (2 * ((F.card : ℝ) + 1)) ≤ |r - ‖zetaZeroVal i‖| := by
        simpa [show 2 * R - R = R by ring] using hr_sep i hi
      have h1_ge : (24 * ((F.card : ℝ) + 1))⁻¹ ≤ ‖1 - z / zetaZeroVal i‖ := by
        have hdiff : |r - ‖zetaZeroVal i‖| ≤ ‖z - zetaZeroVal i‖ := by
          rw [← hz_norm]; exact abs_norm_sub_norm_le z (zetaZeroVal i)
        have hrew : ‖1 - z / zetaZeroVal i‖ = ‖z - zetaZeroVal i‖ / ‖zetaZeroVal i‖ := by
          rw [show (1 : ℂ) - z / zetaZeroVal i = -(z - zetaZeroVal i) / zetaZeroVal i
            by field_simp [zetaZeroVal_ne_zero i]; ring, norm_div, norm_neg]
        rw [hrew]
        have h1 : R / (2 * ((F.card : ℝ) + 1)) ≤ ‖z - zetaZeroVal i‖ := hsep.trans hdiff
        have h2 : R / (2 * ((F.card : ℝ) + 1)) / (6 * R) ≤
            ‖z - zetaZeroVal i‖ / ‖zetaZeroVal i‖ :=
          div_le_div₀ (by positivity) h1 hρ_pos hρ_le
        have hRne : R ≠ 0 := by linarith
        have h3 : R / (2 * ((F.card : ℝ) + 1)) / (6 * R) = (12 * ((F.card : ℝ) + 1))⁻¹ := by
          field_simp [hRne]; ring
        rw [h3] at h2
        have h4 : (24 * ((F.card : ℝ) + 1))⁻¹ ≤ (12 * ((F.card : ℝ) + 1))⁻¹ := by
          apply inv_anti₀ (by positivity); nlinarith
        exact h4.trans h2
      have hexp_ge : Real.exp (-(6 ^ (q - 1) * r ^ q * ‖zetaZeroVal i‖ ^ (-q))) ≤
          ‖Complex.exp (z / zetaZeroVal i)‖ := by
        rw [norm_exp]
        apply Real.exp_le_exp.mpr
        have hre : -(r / ‖zetaZeroVal i‖) ≤ (z / zetaZeroVal i).re := by
          have := neg_le_of_abs_le (Complex.abs_re_le_norm (z / zetaZeroVal i))
          rwa [norm_div, hz_norm] at this
        have hcomp : r / ‖zetaZeroVal i‖ ≤ 6 ^ (q - 1) * r ^ q * ‖zetaZeroVal i‖ ^ (-q) := by
          have hle6 : ‖zetaZeroVal i‖ ≤ 6 * r := by linarith [hr_mem.1]
          have hge1 : 1 ≤ (6 * r / ‖zetaZeroVal i‖) ^ (q - 1) :=
            Real.one_le_rpow ((one_le_div hρ_pos).mpr hle6) (by linarith)
          have hmul : r / ‖zetaZeroVal i‖ ≤
              (r / ‖zetaZeroVal i‖) * (6 * r / ‖zetaZeroVal i‖) ^ (q - 1) :=
            le_mul_of_one_le_right (div_nonneg hr_pos.le hρ_pos.le) hge1
          have heq : (r / ‖zetaZeroVal i‖) * (6 * r / ‖zetaZeroVal i‖) ^ (q - 1) =
              6 ^ (q - 1) * r ^ q * ‖zetaZeroVal i‖ ^ (-q) := by
            rw [Real.div_rpow (by positivity) hρ_pos.le,
              Real.mul_rpow (by norm_num) hr_pos.le, Real.rpow_neg hρ_pos.le]
            have hrq' : r * r ^ (q - 1) = r ^ q := by
              conv_lhs => arg 1; rw [← Real.rpow_one r]
              rw [← Real.rpow_add hr_pos, add_sub_cancel]
            have hρq' : ‖zetaZeroVal i‖ * ‖zetaZeroVal i‖ ^ (q - 1) = ‖zetaZeroVal i‖ ^ q := by
              conv_lhs => arg 1; rw [← Real.rpow_one ‖zetaZeroVal i‖]
              rw [← Real.rpow_add hρ_pos, add_sub_cancel]
            rw [div_mul_div_comm, mul_left_comm r, hrq', hρq', div_eq_mul_inv]
          linarith
        linarith
      rw [weierstrassFactor_one_left, norm_mul, neg_add, Real.exp_add,
        mul_comm (Real.exp (-(6 ^ (q - 1) * r ^ q * ‖zetaZeroVal i‖ ^ (-q)))),
        Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < 24 * ((F.card : ℝ) + 1))]
      exact mul_le_mul h1_ge hexp_ge (Real.exp_pos _).le (norm_nonneg _)
    calc Real.exp (-(6 ^ (q - 1) * r ^ q * S + (F.card : ℝ) * Real.log (24 * ((F.card : ℝ) + 1))))
        ≤ Real.exp (-(∑ i ∈ F, (6 ^ (q - 1) * r ^ q * ‖zetaZeroVal i‖ ^ (-q) +
            Real.log (24 * ((F.card : ℝ) + 1))))) := by
          apply Real.exp_le_exp.mpr
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          have hsum_le : ∑ i ∈ F, ‖zetaZeroVal i‖ ^ (-q) ≤ S :=
            hS_sum.sum_le_tsum F (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          have hcoeff_nn : 0 ≤ 6 ^ (q - 1) * r ^ q := by positivity
          nlinarith
      _ = ∏ i ∈ F, Real.exp (-(6 ^ (q - 1) * r ^ q * ‖zetaZeroVal i‖ ^ (-q) +
            Real.log (24 * ((F.card : ℝ) + 1)))) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum]
      _ ≤ ∏ i ∈ F, ‖weierstrassFactor 1 (z / zetaZeroVal i)‖ := by
          gcongr with i hi; exact hfac i hi
  have hrq : r ^ q ≤ 2 ^ q * R ^ q := by
    rw [← Real.mul_rpow zero_le_two (by linarith : 0 ≤ R)]
    exact Real.rpow_le_rpow hr_pos.le hr_mem.2 (by linarith)
  calc Real.exp (-(C * R ^ q +
          (F.card : ℝ) * Real.log (24 * ((F.card : ℝ) + 1))))
      ≤ Real.exp (-(6 ^ (q - 1) * r ^ q * S +
          (F.card : ℝ) * Real.log (24 * ((F.card : ℝ) + 1)))) * Real.exp (-(6 * r ^ q * S)) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
        have hcoef : 0 ≤ (6 + 6 ^ (q - 1)) * S := by positivity
        have hRq : 0 ≤ R ^ q := Real.rpow_nonneg (by linarith : 0 ≤ R) q
        dsimp [C]; nlinarith
    _ ≤ ‖∏ i ∈ F, weierstrassFactor 1 (z / zetaZeroVal i)‖ *
          ‖∏' i : ↑(F : Set ZetaZeroIdx)ᶜ, weierstrassFactor 1 (z / zetaZeroVal i.val)‖ :=
        mul_le_mul hfin_ge htail_ge (Real.exp_pos _).le (norm_nonneg _)

/-- **Hadamard factorization of `ξ`:** there exist `a, b : ℂ` such that
`ξ(s) = exp (a + b s) * ∏' i, (1 - s / ρ_i) exp (s / ρ_i)` for every `s : ℂ`. -/
theorem hadamard_factorization_zetaEntireCompletion :
    ∃ a b : ℂ, ∀ s : ℂ,
      TauCeti.LFunctions.zetaEntireCompletion s =
        Complex.exp (a + b * s) * zetaCanonicalProd s := by
  obtain ⟨L, hL_on, hEq⟩ := TauCeti.exists_differentiableOn_eqOn_mul_exp_of_divisor_eq
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ
    analyticOnNhd_zetaEntireCompletion
    (fun z _ ↦ differentiable_zetaCanonicalProd.analyticAt z)
    ⟨0, mem_univ 0, by simp⟩ ⟨0, mem_univ 0, by simp [zetaCanonicalProd_zero]⟩
    divisor_zetaCanonicalProd.symm
  have hL : Differentiable ℂ L := differentiableOn_univ.mp hL_on
  have hξ_eq : ∀ z : ℂ,
      TauCeti.LFunctions.zetaEntireCompletion z = zetaCanonicalProd z * Complex.exp (L z) :=
    fun z ↦ hEq (mem_univ z)
  have hord : TauCeti.OrderLE (fun z ↦ Complex.exp (L z)) 1 := by
    rw [TauCeti.orderLE_def]
    intro B hB
    set q : ℝ := min ((1 + B) / 2) (3 / 2)
    have hq1 : 1 < q := lt_min (by linarith) (by norm_num)
    have hq2 : q < 2 := (min_le_right _ _).trans_lt (by norm_num)
    have hqB : q < B := (min_le_left _ _).trans_lt (by linarith)
    set q₁ : ℝ := (1 + q) / 2
    have hq₁_1 : 1 < q₁ := by dsimp [q₁]; linarith
    have hq₁_q : q₁ < q := by dsimp [q₁]; linarith
    set ε : ℝ := (q - q₁) / q₁
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    have hq₁ε : q₁ * (1 + ε) = q := by dsimp [ε]; field_simp [show q₁ ≠ 0 by linarith]; ring
    obtain ⟨C_P, hCP_pos, hCP⟩ := norm_zetaCanonicalProd_ge_on_good_circle hq1 hq2
    obtain ⟨c_ξ, hcξ_pos, hξ_bd⟩ :=
      (TauCeti.LFunctions.orderLE_zetaEntireCompletion.isBigO hq1).exists_pos
    obtain ⟨R_ξ, _, hRξ⟩ := Filter.hasBasis_cobounded_norm.mem_iff.mp hξ_bd.bound
    set S₁ : ℝ := ∑' i : ZetaZeroIdx, ‖zetaZeroVal i‖ ^ (-q₁)
    have hS₁_sum : Summable (fun i : ZetaZeroIdx ↦ ‖zetaZeroVal i‖ ^ (-q₁)) :=
      summable_zetaZeroVal_norm_rpow hq₁_1
    have hS₁_nn : 0 ≤ S₁ := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    set C₁ : ℝ := (24 ^ ε / ε) * (S₁ + 1) ^ (1 + ε) * 6 ^ q
    have hC₁_nn : 0 ≤ C₁ := by positivity
    set C_tot : ℝ := 2 ^ q + C_P + C₁
    have hCtot_pos : 0 < C_tot := by positivity
    set R₀ : ℝ := max (max R_ξ 1) (C_tot ^ (1 / (B - q)))
    rw [Asymptotics.isBigO_iff]
    refine ⟨c_ξ, Filter.hasBasis_cobounded_norm.eventually_iff.mpr ⟨R₀, trivial, fun z hz ↦ ?_⟩⟩
    set R : ℝ := ‖z‖
    have hR_ge_ξ : R_ξ ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hz
    have hR1 : 1 ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hz
    have hR_ge_C : C_tot ^ (1 / (B - q)) ≤ R := (le_max_right _ _).trans hz
    obtain ⟨r, hr_mem, hr_bd⟩ := hCP R hR1
    have hr_pos : 0 < r := by linarith [hr_mem.1]
    set F : Finset ZetaZeroIdx := (finite_zetaZeroIdx_norm_le (6 * R)).toFinset
    have hF_le : (F.card : ℝ) ≤ S₁ * (6 * R) ^ q₁ := by
      have h6R_pos : 0 < 6 * R := by linarith
      have hsum_ge : (F.card : ℝ) * (6 * R) ^ (-q₁) ≤ ∑ i ∈ F, ‖zetaZeroVal i‖ ^ (-q₁) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hρ_le : ‖zetaZeroVal i‖ ≤ 6 * R := by simpa [F, Set.Finite.mem_toFinset] using hi
        have hρ_pos : 0 < ‖zetaZeroVal i‖ := norm_pos_iff.mpr (zetaZeroVal_ne_zero i)
        exact Real.rpow_le_rpow_of_nonpos hρ_pos hρ_le (by linarith)
      have hsum_le : ∑ i ∈ F, ‖zetaZeroVal i‖ ^ (-q₁) ≤ S₁ :=
        hS₁_sum.sum_le_tsum F fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      have hmul := mul_le_mul_of_nonneg_right (hsum_ge.trans hsum_le)
        (Real.rpow_pos_of_pos h6R_pos q₁).le
      rw [mul_assoc, ← Real.rpow_add h6R_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
      exact hmul
    have hFlog_le : (F.card : ℝ) * Real.log (24 * ((F.card : ℝ) + 1)) ≤ C₁ * R ^ q := by
      set y : ℝ := 24 * ((F.card : ℝ) + 1)
      have hy_pos : 0 < y := by positivity
      have hlog_le : Real.log y ≤ y ^ ε / ε := by
        have h1 : ε * Real.log y = Real.log (y ^ ε) := (Real.log_rpow hy_pos ε).symm
        have h2 : Real.log (y ^ ε) ≤ y ^ ε - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos ε)
        exact (le_div_iff₀ hε_pos).mpr (by linarith)
      have hcard1 : (F.card : ℝ) + 1 ≤ (S₁ + 1) * (6 * R) ^ q₁ := by
        have hge1 : 1 ≤ (6 * R) ^ q₁ := Real.one_le_rpow (by linarith) (by linarith)
        nlinarith
      have hy_pow : y ^ ε = 24 ^ ε * ((F.card : ℝ) + 1) ^ ε :=
        Real.mul_rpow (by norm_num) (by positivity)
      have h1ε : ((F.card : ℝ) + 1) * ((F.card : ℝ) + 1) ^ ε = ((F.card : ℝ) + 1) ^ (1 + ε) := by
        conv_lhs => arg 1; rw [← Real.rpow_one ((F.card : ℝ) + 1)]
        rw [← Real.rpow_add (by positivity)]
      have hpow_le : ((F.card : ℝ) + 1) ^ (1 + ε) ≤ (S₁ + 1) ^ (1 + ε) * 6 ^ q * R ^ q := by
        calc ((F.card : ℝ) + 1) ^ (1 + ε)
            ≤ ((S₁ + 1) * (6 * R) ^ q₁) ^ (1 + ε) :=
              Real.rpow_le_rpow (by positivity) hcard1 (by linarith)
          _ = (S₁ + 1) ^ (1 + ε) * ((6 * R) ^ q₁) ^ (1 + ε) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = (S₁ + 1) ^ (1 + ε) * (6 * R) ^ q := by
              rw [← Real.rpow_mul (by linarith), hq₁ε]
          _ = (S₁ + 1) ^ (1 + ε) * 6 ^ q * R ^ q := by
              rw [Real.mul_rpow (by norm_num) (by linarith), mul_assoc]
      calc (F.card : ℝ) * Real.log y
          ≤ ((F.card : ℝ) + 1) * (y ^ ε / ε) :=
            mul_le_mul (by linarith) hlog_le
              (Real.log_nonneg (by dsimp [y]; linarith)) (by positivity)
        _ = (24 ^ ε / ε) * (((F.card : ℝ) + 1) * ((F.card : ℝ) + 1) ^ ε) := by rw [hy_pow]; ring
        _ = (24 ^ ε / ε) * ((F.card : ℝ) + 1) ^ (1 + ε) := by rw [h1ε]
        _ ≤ (24 ^ ε / ε) * ((S₁ + 1) ^ (1 + ε) * 6 ^ q * R ^ q) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = C₁ * R ^ q := by dsimp [C₁]; ring
    have hfront : ∀ w ∈ frontier (ball (0 : ℂ) r),
        ‖Complex.exp (L w)‖ ≤ c_ξ * Real.exp (C_tot * R ^ q) := by
      intro w hw
      have hws : w ∈ sphere (0 : ℂ) r := frontier_ball_subset_sphere hw
      have hw_norm : ‖w‖ = r := by simpa [mem_sphere_iff_norm] using hws
      have hξw : ‖TauCeti.LFunctions.zetaEntireCompletion w‖ ≤
          c_ξ * Real.exp (2 ^ q * R ^ q) := by
        have h1 : ‖TauCeti.LFunctions.zetaEntireCompletion w‖ ≤ c_ξ * Real.exp (‖w‖ ^ q) := by
          simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, Real.abs_exp] using
            hRξ (hR_ge_ξ.trans (by rw [hw_norm]; exact hr_mem.1))
        have hrq : ‖w‖ ^ q ≤ 2 ^ q * R ^ q := by
          rw [hw_norm, ← Real.mul_rpow zero_le_two (by linarith : 0 ≤ R)]
          exact Real.rpow_le_rpow hr_pos.le hr_mem.2 (by linarith)
        exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrq) hcξ_pos.le)
      have hPw : Real.exp (-(C_P * R ^ q + C₁ * R ^ q)) ≤ ‖zetaCanonicalProd w‖ :=
        (Real.exp_le_exp.mpr (by linarith)).trans (hr_bd w hws)
      have hPw_pos : 0 < ‖zetaCanonicalProd w‖ := (Real.exp_pos _).trans_le hPw
      have hmul_eq : ‖zetaCanonicalProd w‖ * ‖Complex.exp (L w)‖ =
          ‖TauCeti.LFunctions.zetaEntireCompletion w‖ := by
        rw [← norm_mul, ← hξ_eq w]
      have hdiv : ‖Complex.exp (L w)‖ ≤
          (c_ξ * Real.exp (2 ^ q * R ^ q)) / Real.exp (-(C_P * R ^ q + C₁ * R ^ q)) := by
        rw [le_div_iff₀ (Real.exp_pos _)]
        calc ‖Complex.exp (L w)‖ * Real.exp (-(C_P * R ^ q + C₁ * R ^ q))
            ≤ ‖Complex.exp (L w)‖ * ‖zetaCanonicalProd w‖ :=
              mul_le_mul_of_nonneg_left hPw (norm_nonneg _)
          _ = ‖TauCeti.LFunctions.zetaEntireCompletion w‖ := by rw [mul_comm, hmul_eq]
          _ ≤ c_ξ * Real.exp (2 ^ q * R ^ q) := hξw
      refine hdiv.trans (le_of_eq ?_)
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2; dsimp [C_tot]; ring
    have hz_cl : z ∈ closure (ball (0 : ℂ) r) := by
      rw [closure_ball 0 hr_pos.ne', mem_closedBall_zero_iff]
      exact hr_mem.1
    have hmax : ‖Complex.exp (L z)‖ ≤ c_ξ * Real.exp (C_tot * R ^ q) :=
      Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
        (Complex.differentiable_exp.comp hL).diffContOnCl hfront hz_cl
    have hCtot_le : C_tot * R ^ q ≤ R ^ B := by
      have h1 : C_tot ≤ R ^ (B - q) := by
        have := Real.rpow_le_rpow (Real.rpow_nonneg hCtot_pos.le _) hR_ge_C
          (by linarith : 0 ≤ B - q)
        rwa [← Real.rpow_mul hCtot_pos.le, one_div_mul_cancel (by linarith : B - q ≠ 0),
          Real.rpow_one] at this
      calc C_tot * R ^ q ≤ R ^ (B - q) * R ^ q :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) q)
        _ = R ^ B := by rw [← Real.rpow_add (by linarith : 0 < R), sub_add_cancel]
    simpa only [Real.norm_eq_abs, Real.abs_exp] using
      hmax.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hCtot_le) hcξ_pos.le)
  have haff := hord.eq_affine_of_cexp hL
  refine ⟨L 0, deriv L 0, fun s ↦ ?_⟩
  rw [hξ_eq s, haff s, mul_comm]

private lemma logDeriv_finset_prod {ι : Type*} (F : Finset ι) {f : ι → ℂ → ℂ} {s : ℂ}
    (hd : ∀ i ∈ F, Differentiable ℂ (f i)) (hne : ∀ i ∈ F, f i s ≠ 0) :
    logDeriv (fun z ↦ ∏ i ∈ F, f i z) s = ∑ i ∈ F, logDeriv (f i) s := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [logDeriv_apply]
  | insert a t ha ih =>
    have hda := hd a (Finset.mem_insert_self a t)
    have hdt : Differentiable ℂ (fun z ↦ ∏ i ∈ t, f i z) :=
      differentiable_finset_prod t fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
    have hnea := hne a (Finset.mem_insert_self a t)
    have hnet : (∏ i ∈ t, f i s) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)
    have hfun : (fun z ↦ ∏ i ∈ insert a t, f i z) = fun z ↦ f a z * ∏ i ∈ t, f i z :=
      funext fun z ↦ Finset.prod_insert ha
    rw [hfun, logDeriv_fun_mul (f := f a) (g := fun z ↦ ∏ i ∈ t, f i z) s hnea hnet
      hda.differentiableAt hdt.differentiableAt,
      ih (fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hne i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

/-- Termwise logarithmic derivative of the canonical product away from its zeros. -/
theorem hasSum_logDeriv_zetaCanonicalProd {s : ℂ} (hs : zetaCanonicalProd s ≠ 0) :
    HasSum (fun i : ZetaZeroIdx ↦ (s - zetaZeroVal i)⁻¹ + (zetaZeroVal i)⁻¹)
      (logDeriv zetaCanonicalProd s) := by
  have hne_i (i : ZetaZeroIdx) : weierstrassFactor 1 (s / zetaZeroVal i) ≠ 0 := fun h0 ↦
    hs (by rw [zetaCanonicalProd_split {i} s, Finset.prod_singleton, h0, zero_mul])
  have hterm (i : ZetaZeroIdx) :
      logDeriv (fun z : ℂ ↦ weierstrassFactor 1 (z / zetaZeroVal i)) s =
        (s - zetaZeroVal i)⁻¹ + (zetaZeroVal i)⁻¹ := by
    have hρ : zetaZeroVal i ≠ 0 := zetaZeroVal_ne_zero i
    have hsρ : s - zetaZeroVal i ≠ 0 := fun h0 ↦ hne_i i (by
      rw [sub_eq_zero.mp h0, div_self hρ, weierstrassFactor_one 1])
    rw [logDeriv_fun_comp (f := weierstrassFactor 1) (g := fun z : ℂ ↦ z / zetaZeroVal i)
      (differentiable_weierstrassFactor 1 _) ((differentiable_id.div_const _) _),
      logDeriv_weierstrassFactor 1, pow_one,
      show deriv (fun z : ℂ ↦ z / zetaZeroVal i) s = (zetaZeroVal i)⁻¹ by simp [div_eq_mul_inv]]
    have hρs : zetaZeroVal i - s ≠ 0 := fun h0 ↦ hsρ (by linear_combination -h0)
    have h1 : (1 : ℂ) - s / zetaZeroVal i = (zetaZeroVal i - s) / zetaZeroVal i := by
      field_simp [hρ]
    rw [h1]; field_simp [hρ, hsρ, hρs]; ring
  have htend := Complex.logDeriv_tendsto isOpen_univ (mem_univ s)
    hasProdLocallyUniformlyOn_zetaCanonicalProd
    (Eventually.of_forall fun F ↦ (differentiable_finset_prod F fun i _ ↦
      (differentiable_weierstrassFactor 1).comp
        (differentiable_id.div_const (zetaZeroVal i))).differentiableOn) hs
  refine htend.congr fun F ↦ ?_
  rw [logDeriv_finset_prod F (f := fun i z ↦ weierstrassFactor 1 (z / zetaZeroVal i))
    (fun i _ ↦ (differentiable_weierstrassFactor 1).comp
      (differentiable_id.div_const (zetaZeroVal i))) (fun i _ ↦ hne_i i)]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- Symmetric Hadamard partial-fraction expansion of `ξ'/ξ`, eliminating both the linear
exponential constant `b` and the convergence terms `ρ_i⁻¹`. -/
theorem hasSum_logDeriv_zetaEntireCompletion {s : ℂ}
    (hs : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0) :
    HasSum (fun i : ZetaZeroIdx ↦
        (1 / 2 : ℂ) * ((s - zetaZeroVal i)⁻¹ + (s - (1 - zetaZeroVal i))⁻¹))
      (logDeriv TauCeti.LFunctions.zetaEntireCompletion s) := by
  obtain ⟨a, b, hfac⟩ := hadamard_factorization_zetaEntireCompletion
  have hlog_at (z : ℂ) (hz : TauCeti.LFunctions.zetaEntireCompletion z ≠ 0) :
      zetaCanonicalProd z ≠ 0 ∧
        logDeriv TauCeti.LFunctions.zetaEntireCompletion z = b + logDeriv zetaCanonicalProd z := by
    have hzP : zetaCanonicalProd z ≠ 0 := fun h0 ↦ hz (by rw [hfac z, h0, mul_zero])
    refine ⟨hzP, ?_⟩
    have hexp : logDeriv (fun w : ℂ ↦ Complex.exp (a + b * w)) z = b := by
      have hlin : HasDerivAt (fun w : ℂ ↦ a + b * w) b z := by
        simpa using ((hasDerivAt_id z).const_mul b).const_add a
      rw [logDeriv_apply, hlin.cexp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    have hfun : TauCeti.LFunctions.zetaEntireCompletion =
        fun w : ℂ ↦ Complex.exp (a + b * w) * zetaCanonicalProd w := funext hfac
    rw [hfun, logDeriv_fun_mul (f := fun w ↦ Complex.exp (a + b * w)) (g := zetaCanonicalProd)
      z (Complex.exp_ne_zero _) hzP (by fun_prop) (differentiable_zetaCanonicalProd z), hexp]
  have hs1 : TauCeti.LFunctions.zetaEntireCompletion (1 - s) ≠ 0 := by
    rwa [TauCeti.LFunctions.zetaEntireCompletion_one_sub]
  obtain ⟨hPs, hls⟩ := hlog_at s hs
  obtain ⟨hPs1, hls1⟩ := hlog_at (1 - s) hs1
  have h1 := hasSum_logDeriv_zetaCanonicalProd hPs
  have h2 := hasSum_logDeriv_zetaCanonicalProd hPs1
  have hsub := (h1.sub h2).mul_left (1 / 2 : ℂ)
  have hsum_val : (1 / 2 : ℂ) * (logDeriv zetaCanonicalProd s -
      logDeriv zetaCanonicalProd (1 - s)) =
      logDeriv TauCeti.LFunctions.zetaEntireCompletion s := by
    have href := TauCeti.LFunctions.logDeriv_zetaEntireCompletion_one_sub s
    linear_combination (1 / 2 : ℂ) * (-hls + hls1 - href)
  rw [hsum_val] at hsub
  refine hsub.congr_fun fun i ↦ ?_
  have hneg : ((1 - s) - zetaZeroVal i)⁻¹ = -((s - (1 - zetaZeroVal i))⁻¹) := by
    rw [← inv_neg]
    congr 1; ring
  rw [hneg]
  ring

/-- Summability of the symmetrically paired zero sum `(s - ρ_i)⁻¹ + (s - (1 - ρ_i))⁻¹`. -/
theorem summable_zetaZero_pair {s : ℂ} (hs : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0) :
    Summable (fun i : ZetaZeroIdx ↦ (s - zetaZeroVal i)⁻¹ + (s - (1 - zetaZeroVal i))⁻¹) := by
  have h := (hasSum_logDeriv_zetaEntireCompletion hs).summable.mul_left (2 : ℂ)
  exact h.congr fun i ↦ by ring

/-- Symmetric partial-fraction formula for `ξ'/ξ(s)` away from the nontrivial zeros. -/
theorem logDeriv_zetaEntireCompletion_eq_half_tsum {s : ℂ}
    (hs : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0) :
    logDeriv TauCeti.LFunctions.zetaEntireCompletion s =
      (1 / 2 : ℂ) * ∑' i : ZetaZeroIdx,
        ((s - zetaZeroVal i)⁻¹ + (s - (1 - zetaZeroVal i))⁻¹) := by
  rw [← (hasSum_logDeriv_zetaEntireCompletion hs).tsum_eq, tsum_mul_left]

end Complex
