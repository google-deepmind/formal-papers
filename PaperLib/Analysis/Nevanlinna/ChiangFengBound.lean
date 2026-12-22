module

public import PaperLib.Analysis.Nevanlinna.Defs

import PaperLib.Analysis.Complex.NevanlinnaLogDeriv
import PaperLib.Analysis.Nevanlinna.DyadicMarkov
import PaperLib.Analysis.Nevanlinna.PoissonJensen
import PaperLib.Analysis.Nevanlinna.SubnormalShift
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.PSeries

/-!
# Chiang–Feng Pointwise and Proximity Difference Estimates for Finite-Order Meromorphic Functions

This module establishes the Chiang–Feng pointwise radial sandwich and unconditional proximity
estimate `m(r, f(· + c₁) / f(· + c₂)) = O(r ^ (ρ - 1 + ε))` for meromorphic functions of finite
Nevanlinna order on `ℂ`, using fractional-power smoothing `p ∈ (0, 1)` of the Blaschke ratio and
dyadic `L^1` Markov exclusion.

## Main declarations

* `ValueDistribution.circleIntegrable_norm_sub_neg_rpow`,
  `ValueDistribution.circleAverage_norm_sub_neg_rpow_le` (and arbitrary-center versions
  `ValueDistribution.circleIntegrable_norm_sub_neg_rpow_center`,
  `ValueDistribution.circleAverage_norm_sub_neg_rpow_le_center`): circle-integrability and
  homogeneous bound `circleAverage (fun w ↦ ‖w - u‖ ^ (-p)) c r ≤ 2 ^ p / (1 - p) * r ^ (-p)`
  for `p ∈ (0, 1)` and `r > 0`.
* `ValueDistribution.isBigO_proximity_shift_div_rpow`,
  `ValueDistribution.isBigO_proximity_shift_div_shift_rpow`: unconditional Chiang–Feng proximity
  estimates `proximity (fun z ↦ f (z + c) / f z) ⊤ =O[atTop] fun r ↦ r ^ (ρ - 1 + ε)` and
  `proximity (fun z ↦ f (z + c₁) / f (z + c₂)) ⊤ =O[atTop] fun r ↦ r ^ (ρ - 1 + ε)`.
* `ValueDistribution.exists_hasFiniteLogMeasure_norm_shift_div_le`,
  `ValueDistribution.exists_hasFiniteLogMeasure_norm_shift_div_shift_le`: Chiang–Feng pointwise
  difference-quotient sandwiches outside a measurable subset `E ⊆ Set.Ioi 1` of finite logarithmic
  measure.

## References

* Rachid Bellaama, Benharrat Belaïdi, *Lower Bound Estimates of the Order of Meromorphic
  Solutions to Non-Homogeneous Linear Differential-Difference Equations*, arXiv:2106.00101
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped ENNReal

namespace ValueDistribution

/-! ### Private Fractional-Power, Circle-Average, and Blaschke Helpers -/

private lemma rpow_add_le_rpow_add_rpow {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hq0 : 0 < q) (hq1 : q ≤ 1) : (u + v) ^ q ≤ u ^ q + v ^ q := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [Real.zero_rpow hq0.ne']
  have hpos : 0 < u + v := by linarith
  have htu1 : u / (u + v) ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have htv1 : v / (u + v) ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have htu : u / (u + v) ≤ (u / (u + v)) ^ q := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' (by positivity) htu1 hq0.le hq1
  have htv : v / (u + v) ≤ (v / (u + v)) ^ q := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' (by positivity) htv1 hq0.le hq1
  have hsum : (1 : ℝ) ≤ (u / (u + v)) ^ q + (v / (u + v)) ^ q := by
    have h1 : u / (u + v) + v / (u + v) = 1 := by field_simp [hpos.ne']
    linarith
  have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hpos.le q)
  rw [one_mul, add_mul, Real.div_rpow hu hpos.le, Real.div_rpow hv hpos.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos q).ne',
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hpos q).ne'] at hmul
  exact hmul

private lemma log_one_add_le_rpow_div {x p : ℝ} (hx : 0 ≤ x) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Real.log (1 + x) ≤ x ^ p / p := by
  have h1 : (1 + x) ^ p ≤ 1 + x ^ p := by
    simpa only [Real.one_rpow] using rpow_add_le_rpow_add_rpow zero_le_one hx hp0 hp1
  have hlog : Real.log ((1 + x) ^ p) ≤ x ^ p := by
    refine (Real.log_le_log (Real.rpow_pos_of_pos (by linarith) p) h1).trans ?_
    simpa using Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x ^ p)
  rw [Real.log_rpow (by linarith)] at hlog
  exact (le_div_iff₀' hp0).mpr hlog

private lemma half_mul_abs_sin_le_norm_circleMap_sub_nonneg {r a : ℝ} (hr : 0 < r)
    (ha : 0 ≤ a) (θ : ℝ) : r / 2 * |Real.sin (θ / 2)| ≤ ‖circleMap 0 r θ - (a : ℂ)‖ := by
  have hsq : (r / 2 * |Real.sin (θ / 2)|) ^ 2 ≤ ‖circleMap 0 r θ - (a : ℂ)‖ ^ 2 := by
    have hc2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul_eq_one_sub (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at h
    have hnormSq : ‖circleMap 0 r θ - (a : ℂ)‖ ^ 2 =
        (r - a) ^ 2 + 4 * r * a * Real.sin (θ / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply,
        show (circleMap 0 r θ - (a : ℂ)).re = r * Real.cos θ - a by simp [circleMap],
        show (circleMap 0 r θ - (a : ℂ)).im = r * Real.sin θ by simp [circleMap]]
      linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ - 2 * r * a * hc2
    rw [hnormSq, mul_pow, sq_abs]
    have hs_le : Real.sin (θ / 2) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (θ / 2), sq_nonneg (Real.cos (θ / 2))]
    rcases le_or_gt (r / 2) a with har | har
    · nlinarith [sq_nonneg (r - a), sq_nonneg (Real.sin (θ / 2))]
    · nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * r) ha)
        (sq_nonneg (Real.sin (θ / 2)))]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)

private lemma intervalIntegrable_and_integral_norm_circleMap_sub_nonneg_le {p r a : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < r) (ha : 0 ≤ a) :
    IntervalIntegrable (fun θ ↦ ‖circleMap 0 r θ - (a : ℂ)‖ ^ (-p)) volume 0 (2 * Real.pi) ∧
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖circleMap 0 r θ - (a : ℂ)‖ ^ (-p) ≤
        2 * Real.pi * ((2 : ℝ) ^ p / (1 - p) * r ^ (-p)) := by
  let f : ℝ → ℝ := fun θ ↦ ‖circleMap 0 r θ - (a : ℂ)‖ ^ (-p)
  let g₁ : ℝ → ℝ := fun θ ↦ (r / (2 * Real.pi)) ^ (-p) * θ ^ (-p)
  have hg₁_int : IntervalIntegrable g₁ volume 0 Real.pi :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < -p)).const_mul _
  have hf_meas : Measurable f :=
    (show Continuous fun θ : ℝ ↦ ‖circleMap 0 r θ - (a : ℂ)‖ by fun_prop).measurable.pow_const _
  have hle₁ : ∀ θ ∈ Set.Ioc (0 : ℝ) Real.pi, f θ ≤ g₁ θ := fun θ hθ ↦ by
    have hsin : θ / Real.pi ≤ Real.sin (θ / 2) := by
      simpa [show 2 / Real.pi * (θ / 2) = θ / Real.pi by ring] using
        Real.mul_le_sin (x := θ / 2) (by linarith [hθ.1]) (by linarith [hθ.2])
    have hbound : r / (2 * Real.pi) * θ ≤ ‖circleMap 0 r θ - (a : ℂ)‖ :=
      (show r / (2 * Real.pi) * θ = r / 2 * (θ / Real.pi) by ring).le.trans <|
        (mul_le_mul_of_nonneg_left (hsin.trans (le_abs_self _)) (by positivity)).trans
          (half_mul_abs_sin_le_norm_circleMap_sub_nonneg hr ha θ)
    exact (Real.rpow_le_rpow_of_nonpos (mul_pos (div_pos hr Real.two_pi_pos) hθ.1)
      hbound (by linarith)).trans_eq (Real.mul_rpow (by positivity) hθ.1.le)
  have hf_int₁ : IntervalIntegrable f volume 0 Real.pi := by
    refine hg₁_int.mono_fun' hf_meas.aestronglyMeasurable ?_
    rw [uIoc_of_le Real.pi_pos.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hle₁ θ hθ
  have hsymm : ∀ θ : ℝ, f (2 * Real.pi - θ) = f θ := fun θ ↦ by
    change ‖circleMap 0 r (2 * Real.pi - θ) - (a : ℂ)‖ ^ (-p) =
      ‖circleMap 0 r θ - (a : ℂ)‖ ^ (-p)
    have hconj : starRingEnd ℂ (circleMap 0 r θ - (a : ℂ)) =
        circleMap 0 r (2 * Real.pi - θ) - (a : ℂ) := by
      rw [map_sub, Complex.conj_ofReal, conj_circleMap_zero]
      have hper := periodic_circleMap 0 r (-θ)
      rw [neg_add_eq_sub] at hper
      rw [← hper]
    rw [← hconj, RCLike.norm_conj]
  have hf_int₂ : IntervalIntegrable f volume Real.pi (2 * Real.pi) := by
    have hcomp := hf_int₁.comp_sub_left (2 * Real.pi)
    rw [show (2 * Real.pi - 0 : ℝ) = 2 * Real.pi by ring,
      show (2 * Real.pi - Real.pi : ℝ) = Real.pi by ring] at hcomp
    simpa only [hsymm] using hcomp.symm
  refine ⟨hf_int₁.trans hf_int₂, ?_⟩
  have hint_eq : ∫ θ in Real.pi..(2 * Real.pi), f θ = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    have h := intervalIntegral.integral_comp_sub_left f (2 * Real.pi)
      (a := Real.pi) (b := 2 * Real.pi)
    rw [show (2 * Real.pi - 2 * Real.pi : ℝ) = 0 by ring,
      show (2 * Real.pi - Real.pi : ℝ) = Real.pi by ring] at h
    simpa only [hsymm] using h
  have hint₁_le : ∫ θ in (0 : ℝ)..Real.pi, f θ ≤ Real.pi * ((2 : ℝ) ^ p / (1 - p) * r ^ (-p)) := by
    have hg₁_eval : ∫ θ in (0 : ℝ)..Real.pi, g₁ θ =
        Real.pi * ((2 : ℝ) ^ p / (1 - p) * r ^ (-p)) := by
      change ∫ θ in (0 : ℝ)..Real.pi, (r / (2 * Real.pi)) ^ (-p) * θ ^ (-p) = _
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), sub_zero, Real.div_rpow hr.le Real.two_pi_pos.le,
        Real.rpow_neg hr.le, Real.rpow_neg Real.two_pi_pos.le, div_inv_eq_mul,
        Real.mul_rpow zero_le_two Real.pi_pos.le]
      have hpi_id : Real.pi ^ p * Real.pi ^ (-p + 1) = Real.pi := by
        rw [← Real.rpow_add Real.pi_pos, show p + (-p + 1) = 1 by ring, Real.rpow_one]
      have hp1_eq : -p + 1 = 1 - p := by ring
      rw [hp1_eq] at hpi_id ⊢
      calc ((r ^ p)⁻¹ * ((2 : ℝ) ^ p * Real.pi ^ p)) * (Real.pi ^ (1 - p) / (1 - p))
          = (Real.pi ^ p * Real.pi ^ (1 - p)) * ((2 : ℝ) ^ p / (1 - p) * (r ^ p)⁻¹) := by ring
        _ = Real.pi * ((2 : ℝ) ^ p / (1 - p) * (r ^ p)⁻¹) := by rw [hpi_id]
    exact (intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le hf_int₁ hg₁_int fun θ hθ ↦
      hle₁ θ ⟨hθ.1, hθ.2.le⟩).trans_eq hg₁_eval
  change ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ ≤ 2 * Real.pi * ((2 : ℝ) ^ p / (1 - p) * r ^ (-p))
  rw [← intervalIntegral.integral_add_adjacent_intervals hf_int₁ hf_int₂, hint_eq]
  linarith

private lemma circleIntegrable_and_circleAverage_norm_sub_rpow_neg_le {p r : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < r) (u : ℂ) :
    CircleIntegrable (fun w ↦ ‖w - u‖ ^ (-p)) 0 r ∧
      circleAverage (fun w ↦ ‖w - u‖ ^ (-p)) 0 r ≤ (2 : ℝ) ^ p / (1 - p) * r ^ (-p) := by
  let h : ℂ → ℝ := fun w ↦ ‖w - u‖ ^ (-p)
  let h₀ : ℂ → ℝ := fun w ↦ ‖w - (‖u‖ : ℂ)‖ ^ (-p)
  obtain ⟨hh₀_int, hh₀_le⟩ := intervalIntegrable_and_integral_norm_circleMap_sub_nonneg_le
    hp0 hp1 hr (norm_nonneg u)
  have hrot : ∀ θ : ℝ, h (circleMap 0 r (θ + Complex.arg u)) = h₀ (circleMap 0 r θ) := fun θ ↦ by
    change ‖circleMap 0 r (θ + Complex.arg u) - u‖ ^ (-p) =
      ‖circleMap 0 r θ - (‖u‖ : ℂ)‖ ^ (-p)
    have hmul : circleMap 0 1 (Complex.arg u) * (circleMap 0 r θ - (‖u‖ : ℂ)) =
        circleMap 0 r (θ + Complex.arg u) - u := by
      have hc1 : circleMap 0 1 (Complex.arg u) * circleMap 0 r θ =
          circleMap 0 r (θ + Complex.arg u) := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_add]
        rw [add_mul, Complex.exp_add]; ring
      have hc2 : circleMap 0 1 (Complex.arg u) * (‖u‖ : ℂ) = u := by
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
        rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I u
      rw [mul_sub, hc1, hc2]
    rw [← hmul, norm_mul, norm_circleMap_zero, abs_one, one_mul]
  have hh_int : CircleIntegrable h 0 r := by
    rw [circleIntegrable_def]
    have hper : Function.Periodic (fun θ ↦ h (circleMap 0 r θ)) (2 * Real.pi) :=
      (periodic_circleMap 0 r).comp h
    have hper_int := hper.intervalIntegrable_iff (t₁ := Complex.arg u) (t₂ := 0)
    rw [zero_add] at hper_int
    refine hper_int.mp ?_
    have hh_rot : IntervalIntegrable (fun θ ↦ h (circleMap 0 r (θ + Complex.arg u)))
        volume 0 (2 * Real.pi) := by simpa only [hrot] using hh₀_int
    simpa only [neg_add_cancel_right, zero_sub, neg_neg, sub_neg_eq_add, zero_add,
      add_comm (2 * Real.pi) (Complex.arg u)] using hh_rot.comp_add_right (-Complex.arg u)
  refine ⟨hh_int, ?_⟩
  change circleAverage h 0 r ≤ (2 : ℝ) ^ p / (1 - p) * r ^ (-p)
  rw [circleAverage_eq_integral_add (Complex.arg u), smul_eq_mul,
    intervalIntegral.integral_congr fun θ _ ↦ hrot θ]
  exact (mul_le_mul_of_nonneg_left hh₀_le (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq
    (by field_simp [Real.pi_ne_zero])

/-- Circle-integrability of `fun w ↦ ‖w - u‖ ^ (-p)` on `Metric.sphere 0 r` for `0 < p < 1`
and `0 < r`. -/
theorem circleIntegrable_norm_sub_neg_rpow {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < r)
    (u : ℂ) : CircleIntegrable (fun w ↦ ‖w - u‖ ^ (-p)) 0 r :=
  (circleIntegrable_and_circleAverage_norm_sub_rpow_neg_le hp0 hp1 hr u).1

/-- Scale-homogeneous fractional circle-average bound:
`circleAverage (fun w ↦ ‖w - u‖ ^ (-p)) 0 r ≤ 2 ^ p / (1 - p) * r ^ (-p)` for `0 < p < 1`
and `0 < r`. -/
theorem circleAverage_norm_sub_neg_rpow_le {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr : 0 < r)
    (u : ℂ) :
    circleAverage (fun w ↦ ‖w - u‖ ^ (-p)) 0 r ≤ (2 : ℝ) ^ p / (1 - p) * r ^ (-p) :=
  (circleIntegrable_and_circleAverage_norm_sub_rpow_neg_le hp0 hp1 hr u).2

private lemma abs_log_norm_blaschkeFactor_shift_div_le {R r p : ℝ} {a c z : ℂ}
    (hp0 : 0 < p) (hp1 : p < 1) (hR : 0 < R) (ha : ‖a‖ < R) (hz : ‖z‖ ≤ r)
    (hcR : r + ‖c‖ < R) (hza : z ≠ a) (hzca : z + c ≠ a) :
    |Real.log ‖blaschkeFactor R a (z + c) / blaschkeFactor R a z‖| ≤
      (‖c‖ ^ p / p) * (‖z - a‖ ^ (-p) + ‖z + c - a‖ ^ (-p)) +
        ‖c‖ / (R - r - ‖c‖) + ‖c‖ / (R - r) := by
  have hr_nn : 0 ≤ r := (norm_nonneg z).trans hz
  have hzc_le : ‖z + c‖ ≤ r + ‖c‖ := (norm_add_le z c).trans (by linarith)
  have hzc_ltR : ‖z + c‖ < R := hzc_le.trans_lt hcR
  have hz_ltR : ‖z‖ < R := hz.trans_lt (by linarith [norm_nonneg c])
  have hden_z : (R : ℂ) ^ 2 - starRingEnd ℂ a * z ≠ 0 :=
    denom_blaschkeFactor_ne_zero hR ha hz_ltR.le
  have hden_zc : (R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c) ≠ 0 :=
    denom_blaschkeFactor_ne_zero hR ha hzc_ltR.le
  have hRc_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hza_ne : z - a ≠ 0 := sub_ne_zero.mpr hza
  have hzca_ne : z + c - a ≠ 0 := sub_ne_zero.mpr hzca
  have hbf_pos : 0 < ‖blaschkeFactor R a (z + c) / blaschkeFactor R a z‖ :=
    norm_pos_iff.mpr (div_ne_zero (blaschkeFactor_ne_zero hR ha hzc_ltR.le hzca)
      (blaschkeFactor_ne_zero hR ha hz_ltR.le hza))
  have hfac1 : blaschkeFactor R a (z + c) / blaschkeFactor R a z =
      (1 + c / (z - a)) *
        (1 + starRingEnd ℂ a * c / ((R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c))) := by
    have hl : 1 + c / (z - a) = (z + c - a) / (z - a) := by field_simp [hza_ne]; ring
    have hr : 1 + starRingEnd ℂ a * c / ((R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c)) =
        ((R : ℂ) ^ 2 - starRingEnd ℂ a * z) / ((R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c)) := by
      field_simp [hden_zc]; ring
    rw [hl, hr, blaschkeFactor_def, blaschkeFactor_def, div_eq_mul_inv, inv_div,
      div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hden_zc (mul_ne_zero hRc_ne hza_ne))
        (mul_ne_zero hza_ne hden_zc)]
    ring
  have hfac2 : blaschkeFactor R a z / blaschkeFactor R a (z + c) =
      (1 - c / (z + c - a)) *
        (1 - starRingEnd ℂ a * c / ((R : ℂ) ^ 2 - starRingEnd ℂ a * z)) := by
    have hl : 1 - c / (z + c - a) = (z - a) / (z + c - a) := by field_simp [hzca_ne]; ring
    have hr : 1 - starRingEnd ℂ a * c / ((R : ℂ) ^ 2 - starRingEnd ℂ a * z) =
        ((R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c)) / ((R : ℂ) ^ 2 - starRingEnd ℂ a * z) := by
      field_simp [hden_z]; ring
    rw [hl, hr, blaschkeFactor_def, blaschkeFactor_def, div_eq_mul_inv, inv_div,
      div_mul_div_comm, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero hden_z (mul_ne_zero hRc_ne hzca_ne))
        (mul_ne_zero hzca_ne hden_z)]
    ring
  have hden_zc_ge : R * (R - r - ‖c‖) ≤ ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c)‖ := by
    calc R * (R - r - ‖c‖) = R ^ 2 - R * (r + ‖c‖) := by ring
      _ ≤ R ^ 2 - ‖a‖ * ‖z + c‖ := sub_le_sub_left (mul_le_mul ha.le hzc_le (norm_nonneg _) hR.le) _
      _ = ‖(R : ℂ) ^ 2‖ - ‖starRingEnd ℂ a * (z + c)‖ := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj]
      _ ≤ ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c)‖ := norm_sub_norm_le _ _
  have hden_z_ge : R * (R - r) ≤ ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ := by
    calc R * (R - r) = R ^ 2 - R * r := by ring
      _ ≤ R ^ 2 - ‖a‖ * ‖z‖ := sub_le_sub_left (mul_le_mul ha.le hz (norm_nonneg _) hR.le) _
      _ = ‖(R : ℂ) ^ 2‖ - ‖starRingEnd ℂ a * z‖ := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul, Complex.norm_conj]
      _ ≤ ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ := norm_sub_norm_le _ _
  have hposLog_rpow : ∀ (w : ℂ) (y : ℝ), 0 ≤ y → ‖w‖ ≤ 1 + y → Real.posLog ‖w‖ ≤ y ^ p / p :=
    fun w y hy hw ↦ by
      have hge1 : 1 ≤ |1 + y| := by rw [abs_of_nonneg (by linarith)]; linarith
      refine (Real.posLog_le_posLog (by linarith [norm_nonneg w]) hw).trans ?_
      rw [Real.posLog_eq_log hge1]; exact log_one_add_le_rpow_div hy hp0 hp1.le
  have hposLog_lin : ∀ (w : ℂ) (y : ℝ), 0 ≤ y → ‖w‖ ≤ 1 + y → Real.posLog ‖w‖ ≤ y :=
    fun w y hy hw ↦ by
      have hge1 : 1 ≤ |1 + y| := by rw [abs_of_nonneg (by linarith)]; linarith
      refine (Real.posLog_le_posLog (by linarith [norm_nonneg w]) hw).trans ?_
      rw [Real.posLog_eq_log hge1]
      simpa using Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + y)
  have hpos1 : Real.posLog ‖1 + c / (z - a)‖ ≤ ‖c‖ ^ p / p * ‖z - a‖ ^ (-p) := by
    refine (hposLog_rpow _ (‖c‖ / ‖z - a‖) (div_nonneg (norm_nonneg c) (norm_nonneg _))
      ((norm_add_le _ _).trans_eq (by rw [norm_one, norm_div]))).trans_eq ?_
    rw [Real.div_rpow (norm_nonneg c) (norm_nonneg (z - a)), Real.rpow_neg (norm_nonneg (z - a))]
    ring
  have hpos2 : Real.posLog ‖1 + starRingEnd ℂ a * c / ((R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c))‖ ≤
      ‖c‖ / (R - r - ‖c‖) := by
    have hnorm : ‖starRingEnd ℂ a * c / ((R : ℂ) ^ 2 - starRingEnd ℂ a * (z + c))‖ ≤
        ‖c‖ / (R - r - ‖c‖) := by
      rw [norm_div, norm_mul, Complex.norm_conj]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ha.le (norm_nonneg c))
        (mul_pos hR (by linarith)) hden_zc_ge).trans_eq (by field_simp [hR.ne'])
    exact hposLog_lin _ _ (div_nonneg (norm_nonneg c) (by linarith))
      ((norm_add_le _ _).trans (by rw [norm_one]; linarith))
  have hneg1 : Real.posLog ‖1 - c / (z + c - a)‖ ≤ ‖c‖ ^ p / p * ‖z + c - a‖ ^ (-p) := by
    refine (hposLog_rpow _ (‖c‖ / ‖z + c - a‖) (div_nonneg (norm_nonneg c) (norm_nonneg _))
      ((norm_sub_le _ _).trans_eq (by rw [norm_one, norm_div]))).trans_eq ?_
    rw [Real.div_rpow (norm_nonneg c) (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]; ring
  have hneg2 : Real.posLog ‖1 - starRingEnd ℂ a * c / ((R : ℂ) ^ 2 - starRingEnd ℂ a * z)‖ ≤
      ‖c‖ / (R - r) := by
    have hnorm : ‖starRingEnd ℂ a * c / ((R : ℂ) ^ 2 - starRingEnd ℂ a * z)‖ ≤
        ‖c‖ / (R - r) := by
      rw [norm_div, norm_mul, Complex.norm_conj]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right ha.le (norm_nonneg c))
        (mul_pos hR (by linarith [norm_nonneg c])) hden_z_ge).trans_eq (by field_simp [hR.ne'])
    exact hposLog_lin _ _ (div_nonneg (norm_nonneg c) (by linarith [norm_nonneg c]))
      ((norm_sub_le _ _).trans (by rw [norm_one]; linarith))
  have hplus : Real.posLog ‖blaschkeFactor R a (z + c) / blaschkeFactor R a z‖ ≤
      ‖c‖ ^ p / p * ‖z - a‖ ^ (-p) + ‖c‖ / (R - r - ‖c‖) := by
    rw [hfac1, norm_mul]; exact Real.posLog_mul.trans (add_le_add hpos1 hpos2)
  have hminus : Real.posLog ‖blaschkeFactor R a (z + c) / blaschkeFactor R a z‖⁻¹ ≤
      ‖c‖ ^ p / p * ‖z + c - a‖ ^ (-p) + ‖c‖ / (R - r) := by
    rw [← norm_inv, inv_div, hfac2, norm_mul]; exact Real.posLog_mul.trans (add_le_add hneg1 hneg2)
  have habs_eq : |Real.log ‖blaschkeFactor R a (z + c) / blaschkeFactor R a z‖| =
      Real.posLog ‖blaschkeFactor R a (z + c) / blaschkeFactor R a z‖ +
        Real.posLog ‖blaschkeFactor R a (z + c) / blaschkeFactor R a z‖⁻¹ := by
    rcases le_or_gt 1 ‖blaschkeFactor R a (z + c) / blaschkeFactor R a z‖ with hge1 | hlt1
    · have hinv : |‖blaschkeFactor R a (z + c) / blaschkeFactor R a z‖⁻¹| ≤ 1 := by
        rw [abs_of_nonneg (inv_nonneg.mpr hbf_pos.le)]
        exact inv_le_one_of_one_le₀ hge1
      rw [abs_of_nonneg (Real.log_nonneg hge1),
        Real.posLog_eq_log (by rw [abs_of_nonneg hbf_pos.le]; exact hge1),
        (Real.posLog_eq_zero_iff _).mpr hinv, add_zero]
    · have hle1 : |‖blaschkeFactor R a (z + c) / blaschkeFactor R a z‖| ≤ 1 := by
        rw [abs_of_nonneg hbf_pos.le]; exact hlt1.le
      have hge1' : 1 ≤ |‖blaschkeFactor R a (z + c) / blaschkeFactor R a z‖⁻¹| := by
        rw [abs_of_nonneg (inv_nonneg.mpr hbf_pos.le)]
        exact (one_le_inv₀ hbf_pos).mpr hlt1.le
      rw [abs_of_nonpos (Real.log_nonpos hbf_pos.le hlt1.le),
        (Real.posLog_eq_zero_iff _).mpr hle1, zero_add, Real.posLog_eq_log hge1', Real.log_inv]
  linarith

private lemma abs_planarPoissonIntegral_log_norm_sub_le {f : ℂ → ℂ} (hf : Meromorphic f)
    {R r : ℝ} {c z : ℂ} (hR1 : 1 ≤ R) (hz : ‖z‖ ≤ r) (hcR : r + ‖c‖ < R) :
    |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R (z + c) -
        TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z| ≤
      (2 * R * ‖c‖ / ((R - r - ‖c‖) * (R - r))) *
        (2 * characteristic f ⊤ R +
          max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) := by
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hzc_le : ‖z + c‖ ≤ r + ‖c‖ := (norm_add_le z c).trans (by linarith)
  have hzc_not : z + c ∉ Metric.sphere (0 : ℂ) |R| := by
    rw [mem_sphere_zero_iff_norm, abs_of_pos hR_pos]; exact (hzc_le.trans_lt hcR).ne
  have hz_not : z ∉ Metric.sphere (0 : ℂ) |R| := by
    rw [mem_sphere_zero_iff_norm, abs_of_pos hR_pos]
    exact (hz.trans_lt (by linarith [norm_nonneg c])).ne
  have hf_log : CircleIntegrable (fun ζ ↦ Real.log ‖f ζ‖) 0 R :=
    hf.meromorphicOn.circleIntegrable_log_norm
  have hi₁ := hf_log.continuousOn_smul (TauCeti.continuousOn_poissonKernel (c := 0) hzc_not)
  have hi₂ := hf_log.continuousOn_smul (TauCeti.continuousOn_poissonKernel (c := 0) hz_not)
  rw [TauCeti.planarPoissonIntegral_def, TauCeti.planarPoissonIntegral_def,
    ← circleAverage_sub hi₁ hi₂]
  have hker_le : ∀ ζ ∈ Metric.sphere (0 : ℂ) |R|,
      |(poissonKernel 0 (z + c) • (fun ζ ↦ Real.log ‖f ζ‖) -
          poissonKernel 0 z • (fun ζ ↦ Real.log ‖f ζ‖)) ζ| ≤
        (2 * R * ‖c‖ / ((R - r - ‖c‖) * (R - r))) * |Real.log ‖f ζ‖| := fun ζ hζ ↦ by
    have hζ_norm : ‖ζ‖ = R := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hR_pos] using hζ
    have hζzc_pos : R - r - ‖c‖ ≤ ‖ζ - (z + c)‖ := by
      have h := norm_sub_norm_le ζ (z + c); rw [hζ_norm] at h; linarith
    have hζz_pos : R - r ≤ ‖ζ - z‖ := by
      have h := norm_sub_norm_le ζ z; rw [hζ_norm] at h; linarith
    have hζzc_ne : ζ ≠ z + c := fun heq ↦ by
      rw [heq, sub_self, norm_zero] at hζzc_pos; linarith
    have hζz_ne : ζ ≠ z := fun heq ↦ by
      rw [heq, sub_self, norm_zero] at hζz_pos; linarith [norm_nonneg c]
    have hK_diff : poissonKernel 0 (z + c) ζ - poissonKernel 0 z ζ =
        (2 * ζ * c / ((ζ - (z + c)) * (ζ - z))).re := by
      have hk₁ : poissonKernel 0 (z + c) ζ = ((ζ + (z + c)) / (ζ - (z + c))).re := by
        simpa [herglotzRieszKernel_def] using
          congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := z + c)) ζ
      have hk₂ : poissonKernel 0 z ζ = ((ζ + z) / (ζ - z)).re := by
        simpa [herglotzRieszKernel_def] using
          congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := z)) ζ
      rw [hk₁, hk₂, ← Complex.sub_re]
      congr 1; field_simp [sub_ne_zero.mpr hζzc_ne, sub_ne_zero.mpr hζz_ne]; ring
    have hK_abs : |poissonKernel 0 (z + c) ζ - poissonKernel 0 z ζ| ≤
        2 * R * ‖c‖ / ((R - r - ‖c‖) * (R - r)) := by
      rw [hK_diff]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, hζ_norm, norm_mul]
      exact div_le_div_of_nonneg_left (by positivity)
        (mul_pos (by linarith) (by linarith [norm_nonneg c]))
        (mul_le_mul hζzc_pos hζz_pos (by linarith [norm_nonneg c]) (norm_nonneg _))
    rw [Pi.sub_apply, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, ← sub_mul,
      abs_mul]
    exact mul_le_mul_of_nonneg_right hK_abs (abs_nonneg _)
  have havg_mono : circleAverage
      (fun ζ ↦ |(poissonKernel 0 (z + c) • (fun ζ ↦ Real.log ‖f ζ‖) -
          poissonKernel 0 z • (fun ζ ↦ Real.log ‖f ζ‖)) ζ|) 0 R ≤
      (2 * R * ‖c‖ / ((R - r - ‖c‖) * (R - r))) *
        circleAverage (fun ζ ↦ |Real.log ‖f ζ‖|) 0 R := by
    have hbound_int : CircleIntegrable
        (fun ζ ↦ (2 * R * ‖c‖ / ((R - r - ‖c‖) * (R - r))) * |Real.log ‖f ζ‖|) 0 R :=
      (circleIntegrable_congr (fun ζ _ ↦ by simp [Pi.smul_apply, Pi.abs_apply, smul_eq_mul] :
        EqOn _ _ _)).mp
          (hf_log.abs.const_smul (a := 2 * R * ‖c‖ / ((R - r - ‖c‖) * (R - r))))
    refine (circleAverage_mono (hi₁.sub hi₂).abs hbound_int hker_le).trans_eq ?_
    simpa [smul_eq_mul] using
      circleAverage_fun_smul (a := 2 * R * ‖c‖ / ((R - r - ‖c‖) * (R - r)))
        (f := fun ζ ↦ |Real.log ‖f ζ‖|) (c := (0 : ℂ)) (R := R)
  have hprox_le : proximity f ⊤ R + proximity f 0 R ≤
      2 * characteristic f ⊤ R +
        max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖| := by
    rw [← proximity_inv]
    have hm1 : proximity f ⊤ R ≤ characteristic f ⊤ R :=
      le_add_of_nonneg_right (logCounting_nonneg hR1)
    have hm2 : proximity f⁻¹ ⊤ R ≤ characteristic f⁻¹ ⊤ R :=
      le_add_of_nonneg_right (logCounting_nonneg hR1)
    have hfmt := (abs_le.mp (characteristic_sub_characteristic_inv_le hf (R := R))).1
    linarith
  calc |circleAverage (poissonKernel 0 (z + c) • (fun ζ ↦ Real.log ‖f ζ‖) -
          poissonKernel 0 z • (fun ζ ↦ Real.log ‖f ζ‖)) 0 R|
      ≤ circleAverage (fun ζ ↦ |(poissonKernel 0 (z + c) • (fun ζ ↦ Real.log ‖f ζ‖) -
          poissonKernel 0 z • (fun ζ ↦ Real.log ‖f ζ‖)) ζ|) 0 R :=
        abs_circleAverage_le_circleAverage_abs
    _ ≤ (2 * R * ‖c‖ / ((R - r - ‖c‖) * (R - r))) *
          circleAverage (fun ζ ↦ |Real.log ‖f ζ‖|) 0 R := havg_mono
    _ = (2 * R * ‖c‖ / ((R - r - ‖c‖) * (R - r))) * (proximity f ⊤ R + proximity f 0 R) := by
          rw [circleAverage_abs_log_norm_eq hf]
    _ ≤ (2 * R * ‖c‖ / ((R - r - ‖c‖) * (R - r))) *
          (2 * characteristic f ⊤ R +
            max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) :=
        mul_le_mul_of_nonneg_left hprox_le
          (div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith [norm_nonneg c])))

private lemma abs_log_norm_shift_div_le {g : ℂ → ℂ} (hg : Meromorphic g)
    (hntop : ∀ u : ℂ, meromorphicOrderAt g u ≠ ⊤) {R r p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hR : 0 < R) (hsph : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, divisor g Set.univ ζ = 0)
    (hD_fin : (divisor g (Metric.closedBall (0 : ℂ) R)).support.Finite)
    {c z : ℂ} (hz : ‖z‖ ≤ r) (hcR : r + ‖c‖ < R)
    (hfz : AnalyticAt ℂ g z) (hfz0 : g z ≠ 0)
    (hfzc : AnalyticAt ℂ g (z + c)) (hfzc0 : g (z + c) ≠ 0) :
    let S := hD_fin.toFinset
    let W : ℝ := ∑ a ∈ S, |(divisor g (Metric.closedBall (0 : ℂ) R) a : ℝ)|
    |Real.log ‖g (z + c) / g z‖| ≤
      |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖g ζ‖) 0 R (z + c) -
          TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖g ζ‖) 0 R z| +
        W * (‖c‖ / (R - r - ‖c‖) + ‖c‖ / (R - r)) +
        (‖c‖ ^ p / p) * ∑ a ∈ S, |(divisor g (Metric.closedBall (0 : ℂ) R) a : ℝ)| *
          (‖z - a‖ ^ (-p) + ‖z + c - a‖ ^ (-p)) := by
  intro S W
  let D := divisor g (Metric.closedBall (0 : ℂ) R)
  have hsph_cb : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, D ζ = 0 := fun ζ hζ ↦ by
    rw [divisor_apply hg.meromorphicOn (Metric.sphere_subset_closedBall hζ),
      ← divisor_apply hg.meromorphicOn (Set.mem_univ ζ)]
    exact hsph ζ hζ
  have hS_ball : ∀ a ∈ S, ‖a‖ < R := fun a ha ↦ by
    have ha_supp : a ∈ D.support := hD_fin.mem_toFinset.mp ha
    have ha_le : ‖a‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using D.supportWithinDomain ha_supp
    refine lt_of_le_of_ne ha_le fun heq ↦ ha_supp (hsph_cb a ?_)
    simpa [Metric.mem_sphere, dist_zero_right] using heq
  have hz_ball : z ∈ Metric.ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr (hz.trans_lt (by linarith [norm_nonneg c]))
  have hzc_ball : z + c ∈ Metric.ball (0 : ℂ) R :=
    mem_ball_zero_iff.mpr ((norm_add_le z c).trans_lt (by linarith))
  have hpj_z := poisson_jensen_formula hR hg.meromorphicOn (fun u _ ↦ hntop u) hsph_cb
    hz_ball hfz hfz0
  have hpj_zc := poisson_jensen_formula hR hg.meromorphicOn (fun u _ ↦ hntop u) hsph_cb
    hzc_ball hfzc hfzc0
  have hfinsum_eq : ∀ w : ℂ,
      (∑ᶠ a ∈ Metric.ball (0 : ℂ) R, (D a : ℝ) * Real.log ‖blaschkeFactor R a w‖) =
        ∑ a ∈ S, (D a : ℝ) * Real.log ‖blaschkeFactor R a w‖ := fun w ↦ by
    refine finsum_mem_eq_sum_of_subset _ (fun a ha ↦ ?_)
      (fun a ha ↦ mem_ball_zero_iff.mpr (hS_ball a ha))
    simp only [Set.mem_inter_iff, Function.mem_support, mul_ne_zero_iff, Int.cast_ne_zero] at ha
    exact hD_fin.mem_toFinset.mpr ha.2.1
  rw [hfinsum_eq z] at hpj_z; rw [hfinsum_eq (z + c)] at hpj_zc
  have hlog_div : Real.log ‖g (z + c) / g z‖ = Real.log ‖g (z + c)‖ - Real.log ‖g z‖ := by
    rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr hfzc0) (norm_ne_zero_iff.mpr hfz0)]
  have ha_ne_z : ∀ a ∈ S, z ≠ a := fun a ha hza ↦ hD_fin.mem_toFinset.mp ha <| by
    subst hza
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) R :=
      mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hz_ball).le
    rw [divisor_apply hg.meromorphicOn hz_cb,
      hfz.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hfz0, WithTop.untop₀_zero]
  have ha_ne_zc : ∀ a ∈ S, z + c ≠ a := fun a ha hzca ↦ hD_fin.mem_toFinset.mp ha <| by
    subst hzca
    have hzc_cb : z + c ∈ Metric.closedBall (0 : ℂ) R :=
      mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hzc_ball).le
    rw [divisor_apply hg.meromorphicOn hzc_cb,
      hfzc.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hfzc0, WithTop.untop₀_zero]
  have hdiff : Real.log ‖g (z + c) / g z‖ =
      (TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖g ζ‖) 0 R (z + c) -
        TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖g ζ‖) 0 R z) +
      ∑ a ∈ S, (D a : ℝ) *
        Real.log ‖blaschkeFactor R a (z + c) / blaschkeFactor R a z‖ := by
    have hsum : ∑ a ∈ S, (D a : ℝ) * Real.log ‖blaschkeFactor R a (z + c)‖ -
        ∑ a ∈ S, (D a : ℝ) * Real.log ‖blaschkeFactor R a z‖ =
        ∑ a ∈ S, (D a : ℝ) *
          Real.log ‖blaschkeFactor R a (z + c) / blaschkeFactor R a z‖ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hbf_z : 0 < ‖blaschkeFactor R a z‖ := norm_pos_iff.mpr
        (blaschkeFactor_ne_zero hR (hS_ball a ha)
          (mem_ball_zero_iff.mp hz_ball).le (ha_ne_z a ha))
      have hbf_zc : 0 < ‖blaschkeFactor R a (z + c)‖ := norm_pos_iff.mpr
        (blaschkeFactor_ne_zero hR (hS_ball a ha)
          (mem_ball_zero_iff.mp hzc_ball).le (ha_ne_zc a ha))
      rw [norm_div, Real.log_div hbf_zc.ne' hbf_z.ne', mul_sub]
    linarith
  have hsum_bd : |∑ a ∈ S, (D a : ℝ) *
        Real.log ‖blaschkeFactor R a (z + c) / blaschkeFactor R a z‖| ≤
      W * (‖c‖ / (R - r - ‖c‖) + ‖c‖ / (R - r)) +
        (‖c‖ ^ p / p) * ∑ a ∈ S, |(D a : ℝ)| * (‖z - a‖ ^ (-p) + ‖z + c - a‖ ^ (-p)) := by
    have htri : |∑ a ∈ S, (D a : ℝ) *
          Real.log ‖blaschkeFactor R a (z + c) / blaschkeFactor R a z‖| ≤
        ∑ a ∈ S, |(D a : ℝ)| *
          |Real.log ‖blaschkeFactor R a (z + c) / blaschkeFactor R a z‖| :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    have hterm : ∑ a ∈ S, |(D a : ℝ)| *
          |Real.log ‖blaschkeFactor R a (z + c) / blaschkeFactor R a z‖| ≤
        ∑ a ∈ S, (|(D a : ℝ)| * (‖c‖ / (R - r - ‖c‖) + ‖c‖ / (R - r)) +
          (‖c‖ ^ p / p) * (|(D a : ℝ)| * (‖z - a‖ ^ (-p) + ‖z + c - a‖ ^ (-p)))) := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      have hbf := abs_log_norm_blaschkeFactor_shift_div_le hp0 hp1 hR (hS_ball a ha) hz hcR
        (ha_ne_z a ha) (ha_ne_zc a ha)
      have hmul := mul_le_mul_of_nonneg_left hbf (abs_nonneg (D a : ℝ))
      exact hmul.trans_eq (by ring)
    refine htri.trans (hterm.trans_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hdiff]
  exact (abs_add_le _ _).trans (by linarith)

private lemma circleAverage_mono_codiscreteWithin {f₁ f₂ : ℂ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hf₁ : CircleIntegrable f₁ 0 r) (hf₂ : CircleIntegrable f₂ 0 r)
    (h : ∀ᶠ z in codiscreteWithin (Metric.sphere (0 : ℂ) |r|), f₁ z ≤ f₂ z) :
    circleAverage f₁ 0 r ≤ circleAverage f₂ 0 r := by
  have hcongr : f₁ =ᶠ[codiscreteWithin (Metric.sphere (0 : ℂ) |r|)] fun z ↦ min (f₁ z) (f₂ z) :=
    h.mono fun _ hz ↦ (min_eq_left hz).symm
  have hmin_int : CircleIntegrable (fun z ↦ min (f₁ z) (f₂ z)) 0 r := by
    have hinf : (fun z ↦ min (f₁ z) (f₂ z)) =
        fun z ↦ (2 : ℝ)⁻¹ • (f₁ z + f₂ z - |f₁ z - f₂ z|) := by
      ext z; rw [smul_eq_mul]
      rcases le_total (f₁ z) (f₂ z) with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    rw [hinf]
    exact ((hf₁.add hf₂).sub (hf₁.sub hf₂).abs).const_smul (a := (2 : ℝ)⁻¹)
  rw [circleAverage_congr_codiscreteWithin hcongr hr]
  exact circleAverage_mono hmin_int hf₂ fun _ _ ↦ min_le_right _ _

private lemma eventually_codiscrete_comp_add {P : ℂ → Prop} (c : ℂ)
    (h : ∀ᶠ w in codiscrete ℂ, P w) : ∀ᶠ z in codiscrete ℂ, P (z + c) := by
  rw [Filter.Eventually, mem_codiscrete_iff_forall_mem_nhdsNE] at h ⊢
  intro z
  have hmem : ∀ᶠ w in 𝓝[≠] (z + c), P w := h (z + c)
  change ∀ᶠ w in 𝓝[≠] z, P (w + c)
  rw [eventually_nhdsWithin_iff] at hmem ⊢
  have hcont : ContinuousAt (fun w : ℂ ↦ w + c) z := continuousAt_id.add continuousAt_const
  filter_upwards [hcont.preimage_mem_nhds hmem] with w hw hne
  exact hw (by simpa using hne)

/-! ### Chiang–Feng Proximity Estimate -/

/-- **Chiang–Feng proximity estimate**: for any meromorphic function `f : ℂ → ℂ` of finite
Nevanlinna order `nevanlinnaOrder f < ⊤`, any shift `c : ℂ`, and any `ε > 0`,
`proximity (fun z ↦ f (z + c) / f z) ⊤ =O[atTop]`
`fun r ↦ r ^ ((nevanlinnaOrder f).toReal - 1 + ε)`. -/
theorem isBigO_proximity_shift_div_rpow {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfin : nevanlinnaOrder f < ⊤) (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    proximity (fun z ↦ f (z + c) / f z) ⊤ =O[atTop]
      fun r : ℝ ↦ r ^ ((nevanlinnaOrder f).toReal - 1 + ε) := by
  by_cases hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤
  · by_cases hc0 : c = 0
    · subst hc0
      have h1 : (fun z ↦ f (z + 0) / f z) =ᶠ[codiscrete ℂ] fun _ : ℂ ↦ (1 : ℂ) := by
        filter_upwards [hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero
          fun u _ ↦ hntop u] with z hz
        simp [div_self hz]
      refine IsBigO.of_bound 1 ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [proximity_congr_codiscrete h1 hr.ne', proximity_const, norm_one, Real.posLog_one,
        norm_zero]
      positivity
    let ρ : ℝ := (nevanlinnaOrder f).toReal
    let ε' : ℝ := min ε 1
    let p : ℝ := 1 - ε' / 2
    let η : ℝ := ε' / 2
    have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
    have hp0 : 0 < p := by dsimp only [p, ε']; linarith [min_le_right ε (1 : ℝ)]
    have hp1 : p < 1 := by dsimp only [p]; linarith
    have hη_pos : 0 < η := half_pos hε'_pos
    have hρ_nn : 0 ≤ ρ := ENNReal.toReal_nonneg
    have hρη_pos : 0 < ρ + η := add_pos_of_nonneg_of_pos hρ_nn hη_pos
    obtain ⟨Rstar, hRstar⟩ := eventually_atTop.mp (eventually_characteristic_le_rpow hfin hη_pos)
    let K_f : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    have hKf_nn : 0 ≤ K_f := (abs_nonneg _).trans (le_max_left _ _)
    let C₁ : ℝ := 4 * (5 : ℝ) ^ (ρ + η) + 2 * K_f + 1
    let C₂ : ℝ := 40 * ‖c‖ * (2 * (5 : ℝ) ^ (ρ + η) + K_f) + 3 * ‖c‖ * C₁ +
      2 * (‖c‖ ^ p / p) * ((2 : ℝ) ^ p / (1 - p)) * C₁
    refine IsBigO.of_bound C₂ ?_
    filter_upwards [eventually_ge_atTop (max (max (4 * ‖c‖ + 4) 2) Rstar)] with r hr
    have hr_c : 4 * ‖c‖ + 4 ≤ r := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hr
    have hr2 : 2 ≤ r := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hr
    have hr_Rstar : Rstar ≤ r := (le_max_right _ _).trans hr
    have hr1 : 1 ≤ r := by linarith
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    obtain ⟨R, hR_Ioo, hR_sph⟩ := exists_radius_no_divisor_on_sphere hf
      (by linarith : 0 < 2 * r) (by linarith : 2 * r < 5 / 2 * r)
    have hR_lo : 2 * r < R := hR_Ioo.1
    have hR_hi : R < 5 / 2 * r := hR_Ioo.2
    have hR1 : 1 ≤ R := by linarith
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    have hcR : r + ‖c‖ < R := by linarith [norm_nonneg c]
    have hRr_ge : r ≤ R - r := by linarith
    have hRrc_ge : 3 / 4 * r ≤ R - r - ‖c‖ := by linarith [norm_nonneg c]
    have hD_fin : (divisor f (Metric.closedBall (0 : ℂ) R)).support.Finite :=
      (divisor f (Metric.closedBall (0 : ℂ) R)).finiteSupport (isCompact_closedBall 0 R)
    let S := hD_fin.toFinset
    let W : ℝ := ∑ a ∈ S, |(divisor f (Metric.closedBall (0 : ℂ) R) a : ℝ)|
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hTR_le : characteristic f ⊤ R ≤ (5 / 2 : ℝ) ^ (ρ + η) * r ^ (ρ + η) := by
      have h1 := hRstar R (hr_Rstar.trans (by linarith))
      have h2 : R ^ (ρ + η) ≤ (5 / 2 * r) ^ (ρ + η) :=
        Real.rpow_le_rpow hR_pos.le hR_hi.le hρη_pos.le
      exact h1.trans (h2.trans_eq (Real.mul_rpow (by norm_num) hr0.le))
    have hT2R_le : characteristic f ⊤ (2 * R) ≤ (5 : ℝ) ^ (ρ + η) * r ^ (ρ + η) := by
      have h1 := hRstar (2 * R) (hr_Rstar.trans (by linarith))
      have h2 : (2 * R) ^ (ρ + η) ≤ (5 * r) ^ (ρ + η) :=
        Real.rpow_le_rpow (by positivity) (by linarith) hρη_pos.le
      exact h1.trans (h2.trans_eq (Real.mul_rpow (by norm_num) hr0.le))
    have hr_pow_ge1 : 1 ≤ r ^ (ρ + η) := Real.one_le_rpow hr1 hρη_pos.le
    have hW_le : W ≤ C₁ * r ^ (ρ + η) := by
      have hsum := (sum_abs_divisor_closedBall_le_characteristic hf hR1
        (by linarith : R < 2 * R) hD_fin).2
      have hratio : 2 * R / (2 * R - R) = 2 := by field_simp [hR_pos.ne']; ring
      rw [hratio] at hsum
      have hK_le : K_f ≤ K_f * r ^ (ρ + η) := le_mul_of_one_le_right hKf_nn hr_pow_ge1
      dsimp only [C₁]
      linarith
    have hcod_an : ∀ᶠ w in codiscrete ℂ, AnalyticAt ℂ f w :=
      hf.meromorphicOn.analyticAt_mem_codiscreteWithin
    have hcod_f : ∀ᶠ w in codiscrete ℂ, AnalyticAt ℂ f w ∧ f w ≠ 0 :=
      hcod_an.and (hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦ hntop u)
    have hcod_sph : ∀ᶠ z in codiscreteWithin (Metric.sphere (0 : ℂ) |r|),
        z ∈ Metric.sphere (0 : ℂ) |r| ∧ (AnalyticAt ℂ f z ∧ f z ≠ 0) ∧
          (AnalyticAt ℂ f (z + c) ∧ f (z + c) ≠ 0) :=
      Filter.Eventually.and (self_mem_codiscreteWithin _)
        ((hcod_f.and (eventually_codiscrete_comp_add c hcod_f)).filter_mono
          (codiscreteWithin_mono (Set.subset_univ _)))
    let P_const : ℝ := (40 * ‖c‖ / (3 * r)) * (2 * (5 : ℝ) ^ (ρ + η) + K_f) * r ^ (ρ + η) +
      W * (3 * ‖c‖ / r)
    let w_sum : ℂ → ℝ := fun z ↦
      ∑ a ∈ S, |(divisor f (Metric.closedBall (0 : ℂ) R) a : ℝ)| *
        (‖z - a‖ ^ (-p) + ‖z + c - a‖ ^ (-p))
    have hpoint : ∀ᶠ z in codiscreteWithin (Metric.sphere (0 : ℂ) |r|),
        Real.posLog ‖f (z + c) / f z‖ ≤ P_const + (‖c‖ ^ p / p) * w_sum z := by
      filter_upwards [hcod_sph] with z ⟨hz_sph, ⟨hfz_an, hfz0⟩, ⟨hfzc_an, hfzc0⟩⟩
      have hz_norm : ‖z‖ = r := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr0] using hz_sph
      have hmast := abs_log_norm_shift_div_le hf hntop hp0 hp1 hR_pos hR_sph hD_fin
        hz_norm.le hcR hfz_an hfz0 hfzc_an hfzc0
      have hpoisson := abs_planarPoissonIntegral_log_norm_sub_le hf hR1 hz_norm.le hcR
      have hcoef_p : 2 * R * ‖c‖ / ((R - r - ‖c‖) * (R - r)) ≤ 40 * ‖c‖ / (3 * r) := by
        have hnum : 2 * R * ‖c‖ ≤ 5 * r * ‖c‖ := by
          have : 2 * R ≤ 5 * r := by linarith
          exact mul_le_mul_of_nonneg_right this (norm_nonneg c)
        have hden : (3 / 4 * r) * r ≤ (R - r - ‖c‖) * (R - r) :=
          mul_le_mul hRrc_ge hRr_ge hr0.le (by linarith)
        have h20 : 2 * R * ‖c‖ / ((R - r - ‖c‖) * (R - r)) ≤ 20 * ‖c‖ / (3 * r) :=
          (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
            (by field_simp [hr0.ne']; ring)
        refine h20.trans (div_le_div_of_nonneg_right ?_ (by positivity))
        linarith [norm_nonneg c]
      have hchar_bd :
          2 * characteristic f ⊤ R + K_f ≤ (2 * (5 : ℝ) ^ (ρ + η) + K_f) * r ^ (ρ + η) := by
        have hK_le : K_f ≤ K_f * r ^ (ρ + η) := le_mul_of_one_le_right hKf_nn hr_pow_ge1
        have h5_le : (5 / 2 : ℝ) ^ (ρ + η) ≤ (5 : ℝ) ^ (ρ + η) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) hρη_pos.le
        have h5_rpow : (5 / 2 : ℝ) ^ (ρ + η) * r ^ (ρ + η) ≤ (5 : ℝ) ^ (ρ + η) * r ^ (ρ + η) :=
          mul_le_mul_of_nonneg_right h5_le (Real.rpow_nonneg hr0.le _)
        linarith
      have hpoisson_bd : |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R (z + c) -
          TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 R z| ≤
          (40 * ‖c‖ / (3 * r)) * (2 * (5 : ℝ) ^ (ρ + η) + K_f) * r ^ (ρ + η) := by
        have hden_pos : 0 < (R - r - ‖c‖) * (R - r) :=
          mul_pos (by linarith) (by linarith [norm_nonneg c])
        have hlhs_nn : 0 ≤ 2 * R * ‖c‖ / ((R - r - ‖c‖) * (R - r)) :=
          div_nonneg (by positivity) hden_pos.le
        have hchar_nn : 0 ≤ 2 * characteristic f ⊤ R + K_f :=
          add_nonneg (mul_nonneg zero_le_two (characteristic_nonneg hR1)) hKf_nn
        exact hpoisson.trans
          ((mul_le_mul hcoef_p hchar_bd hchar_nn (by positivity)).trans_eq (by ring))
      have hc_bd : ‖c‖ / (R - r - ‖c‖) + ‖c‖ / (R - r) ≤ 3 * ‖c‖ / r := by
        have h1 : ‖c‖ / (R - r - ‖c‖) ≤ 4 / 3 * (‖c‖ / r) :=
          (div_le_div_of_nonneg_left (norm_nonneg c) (by positivity) hRrc_ge).trans_eq
            (by field_simp [hr0.ne'])
        have h2 : ‖c‖ / (R - r) ≤ ‖c‖ / r :=
          div_le_div_of_nonneg_left (norm_nonneg c) hr0 hRr_ge
        have hcn : 0 ≤ ‖c‖ / r := div_nonneg (norm_nonneg c) hr0.le
        rw [mul_div_assoc]; linarith
      have hpl_le_abs : Real.posLog ‖f (z + c) / f z‖ ≤ |Real.log ‖f (z + c) / f z‖| := by
        rcases le_or_gt 1 ‖f (z + c) / f z‖ with h1 | h1
        · rw [Real.posLog_eq_log (by rw [abs_of_nonneg (norm_nonneg _)]; exact h1)]
          exact le_abs_self _
        · rw [(Real.posLog_eq_zero_iff _).mpr
            (by rw [abs_of_nonneg (norm_nonneg _)]; exact h1.le)]
          exact abs_nonneg _
      exact hpl_le_abs.trans (hmast.trans (add_le_add
        (add_le_add hpoisson_bd (mul_le_mul_of_nonneg_left hc_bd hW_nn)) le_rfl))
    have hint_lhs : CircleIntegrable (fun z ↦ Real.posLog ‖f (z + c) / f z‖) 0 r :=
      ((Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf).div
        hf).meromorphicOn.circleIntegrable_posLog_norm
    have hint_a : ∀ a ∈ S,
        CircleIntegrable (fun z ↦ |(divisor f (Metric.closedBall (0 : ℂ) R) a : ℝ)| *
          (‖z - a‖ ^ (-p) + ‖z + c - a‖ ^ (-p))) 0 r := fun a _ ↦ by
      have h1 := circleIntegrable_norm_sub_neg_rpow hp0 hp1 hr0 a
      have h2 := circleIntegrable_norm_sub_neg_rpow hp0 hp1 hr0 (a - c)
      have h2' : CircleIntegrable (fun z ↦ ‖z + c - a‖ ^ (-p)) 0 r := by
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h2
      exact (h1.add h2').const_smul (a := |(divisor f (Metric.closedBall (0 : ℂ) R) a : ℝ)|)
    have hint_sum : CircleIntegrable (fun z ↦ P_const + (‖c‖ ^ p / p) * w_sum z) 0 r := by
      have hw_int : CircleIntegrable w_sum 0 r := by
        have heq : w_sum = ∑ a ∈ S, fun z ↦ |(divisor f (Metric.closedBall (0 : ℂ) R) a : ℝ)| *
            (‖z - a‖ ^ (-p) + ‖z + c - a‖ ^ (-p)) := by
          ext z; simp [w_sum, Finset.sum_apply]
        rw [heq]; exact CircleIntegrable.sum S hint_a
      exact (circleIntegrable_const _ 0 r).add (hw_int.const_smul (a := ‖c‖ ^ p / p))
    have havg_w : circleAverage w_sum 0 r ≤ W * (2 * ((2 : ℝ) ^ p / (1 - p) * r ^ (-p))) := by
      have heq : w_sum = ∑ a ∈ S, fun z ↦ |(divisor f (Metric.closedBall (0 : ℂ) R) a : ℝ)| *
          (‖z - a‖ ^ (-p) + ‖z + c - a‖ ^ (-p)) := by
        ext z; simp [w_sum, Finset.sum_apply]
      rw [heq, circleAverage_sum hint_a]
      calc ∑ a ∈ S, circleAverage (fun z ↦ |(divisor f (Metric.closedBall (0 : ℂ) R) a : ℝ)| *
              (‖z - a‖ ^ (-p) + ‖z + c - a‖ ^ (-p))) 0 r
          ≤ ∑ a ∈ S, |(divisor f (Metric.closedBall (0 : ℂ) R) a : ℝ)| *
              (2 * ((2 : ℝ) ^ p / (1 - p) * r ^ (-p))) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            have h1 := circleIntegrable_norm_sub_neg_rpow hp0 hp1 hr0 a
            have h2 : CircleIntegrable (fun z ↦ ‖z + c - a‖ ^ (-p)) 0 r := by
              simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
                circleIntegrable_norm_sub_neg_rpow hp0 hp1 hr0 (a - c)
            rw [show (fun z ↦ |(divisor f (Metric.closedBall (0 : ℂ) R) a : ℝ)| *
                  (‖z - a‖ ^ (-p) + ‖z + c - a‖ ^ (-p))) =
                |(divisor f (Metric.closedBall (0 : ℂ) R) a : ℝ)| •
                  ((fun z ↦ ‖z - a‖ ^ (-p)) + fun z ↦ ‖z + c - a‖ ^ (-p)) from rfl,
              circleAverage_smul, smul_eq_mul, circleAverage_add h1 h2]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hb1 := circleAverage_norm_sub_neg_rpow_le hp0 hp1 hr0 a
            have hb2 : circleAverage (fun z ↦ ‖z + c - a‖ ^ (-p)) 0 r ≤
                (2 : ℝ) ^ p / (1 - p) * r ^ (-p) := by
              simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
                circleAverage_norm_sub_neg_rpow_le hp0 hp1 hr0 (a - c)
            linarith
        _ = W * (2 * ((2 : ℝ) ^ p / (1 - p) * r ^ (-p))) := (Finset.sum_mul _ _ _).symm
    have hprox_bd : proximity (fun z ↦ f (z + c) / f z) ⊤ r ≤
        P_const + (‖c‖ ^ p / p) * (W * (2 * ((2 : ℝ) ^ p / (1 - p) * r ^ (-p)))) := by
      rw [proximity_top]
      refine (circleAverage_mono_codiscreteWithin hr0.ne' hint_lhs hint_sum hpoint).trans ?_
      have hw_int : CircleIntegrable w_sum 0 r := by
        have heq : w_sum = ∑ a ∈ S, fun z ↦ |(divisor f (Metric.closedBall (0 : ℂ) R) a : ℝ)| *
            (‖z - a‖ ^ (-p) + ‖z + c - a‖ ^ (-p)) := by
          ext z; simp [w_sum, Finset.sum_apply]
        rw [heq]; exact CircleIntegrable.sum S hint_a
      rw [show (fun z ↦ P_const + (‖c‖ ^ p / p) * w_sum z) =
            (fun _ ↦ P_const) + ((‖c‖ ^ p / p) • w_sum) from rfl,
        circleAverage_add (circleIntegrable_const _ 0 r) (hw_int.const_smul),
        circleAverage_const, circleAverage_smul, smul_eq_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left havg_w (by positivity))
    have hinv_le_rp : r ^ (-1 : ℝ) ≤ r ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
    have hrpow_id : r ^ (ρ + η) * r ^ (-p) = r ^ (ρ - 1 + ε') := by
      rw [← Real.rpow_add hr0]
      congr 1; dsimp only [p, η]; ring
    have hrpow_le_eps : r ^ (ρ - 1 + ε') ≤ r ^ (ρ - 1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith [min_le_left ε (1 : ℝ)])
    have hr1_eq : r⁻¹ = r ^ (-1 : ℝ) := (Real.rpow_neg_one r).symm
    have hP_bd_rpow : P_const ≤
        (40 * ‖c‖ * (2 * (5 : ℝ) ^ (ρ + η) + K_f) + 3 * ‖c‖ * C₁) * r ^ (ρ - 1 + ε) := by
      have hterm1 : (40 * ‖c‖ / (3 * r)) * (2 * (5 : ℝ) ^ (ρ + η) + K_f) * r ^ (ρ + η) ≤
          40 * ‖c‖ * (2 * (5 : ℝ) ^ (ρ + η) + K_f) * r ^ (ρ - 1 + ε) := by
        have h40_le : 40 / (3 : ℝ) ≤ 40 := by norm_num
        calc (40 * ‖c‖ / (3 * r)) * (2 * (5 : ℝ) ^ (ρ + η) + K_f) * r ^ (ρ + η)
            = (40 / 3) * ‖c‖ * (2 * (5 : ℝ) ^ (ρ + η) + K_f) * (r ^ (ρ + η) * r ^ (-1 : ℝ)) := by
              rw [← hr1_eq]; ring
          _ ≤ 40 * ‖c‖ * (2 * (5 : ℝ) ^ (ρ + η) + K_f) * (r ^ (ρ + η) * r ^ (-p)) := by
              gcongr
          _ = 40 * ‖c‖ * (2 * (5 : ℝ) ^ (ρ + η) + K_f) * r ^ (ρ - 1 + ε') := by rw [hrpow_id]
          _ ≤ 40 * ‖c‖ * (2 * (5 : ℝ) ^ (ρ + η) + K_f) * r ^ (ρ - 1 + ε) := by gcongr
      have hterm2 : W * (3 * ‖c‖ / r) ≤ 3 * ‖c‖ * C₁ * r ^ (ρ - 1 + ε) := by
        calc W * (3 * ‖c‖ / r) ≤ (C₁ * r ^ (ρ + η)) * (3 * ‖c‖ * r ^ (-1 : ℝ)) := by
              rw [← hr1_eq]; exact mul_le_mul_of_nonneg_right hW_le (by positivity)
          _ = 3 * ‖c‖ * C₁ * (r ^ (ρ + η) * r ^ (-1 : ℝ)) := by ring
          _ ≤ 3 * ‖c‖ * C₁ * (r ^ (ρ + η) * r ^ (-p)) := by gcongr
          _ = 3 * ‖c‖ * C₁ * r ^ (ρ - 1 + ε') := by rw [hrpow_id]
          _ ≤ 3 * ‖c‖ * C₁ * r ^ (ρ - 1 + ε) := by gcongr
      linarith [show (40 * ‖c‖ * (2 * (5 : ℝ) ^ (ρ + η) + K_f) + 3 * ‖c‖ * C₁) * r ^ (ρ - 1 + ε) =
        40 * ‖c‖ * (2 * (5 : ℝ) ^ (ρ + η) + K_f) * r ^ (ρ - 1 + ε) +
          3 * ‖c‖ * C₁ * r ^ (ρ - 1 + ε) by ring]
    have hW_bd_rpow : (‖c‖ ^ p / p) * (W * (2 * ((2 : ℝ) ^ p / (1 - p) * r ^ (-p)))) ≤
        2 * (‖c‖ ^ p / p) * ((2 : ℝ) ^ p / (1 - p)) * C₁ * r ^ (ρ - 1 + ε) := by
      calc (‖c‖ ^ p / p) * (W * (2 * ((2 : ℝ) ^ p / (1 - p) * r ^ (-p))))
          ≤ (‖c‖ ^ p / p) * ((C₁ * r ^ (ρ + η)) * (2 * ((2 : ℝ) ^ p / (1 - p) * r ^ (-p)))) := by
            gcongr
        _ = 2 * (‖c‖ ^ p / p) * ((2 : ℝ) ^ p / (1 - p)) * C₁ * (r ^ (ρ + η) * r ^ (-p)) := by ring
        _ = 2 * (‖c‖ ^ p / p) * ((2 : ℝ) ^ p / (1 - p)) * C₁ * r ^ (ρ - 1 + ε') := by rw [hrpow_id]
        _ ≤ 2 * (‖c‖ ^ p / p) * ((2 : ℝ) ^ p / (1 - p)) * C₁ * r ^ (ρ - 1 + ε) := by gcongr
    rw [Real.norm_of_nonneg (proximity_nonneg r), Real.norm_of_nonneg (Real.rpow_nonneg hr0.le _)]
    dsimp only [C₂]
    linarith [hprox_bd, hP_bd_rpow, hW_bd_rpow]
  · push Not at hntop
    have hzero := (Meromorphic.exists_meromorphicOrderAt_eq_top_iff_eventually_zero hf).mp hntop
    have hdiv_zero : (fun z ↦ f (z + c) / f z) =ᶠ[codiscrete ℂ] (0 : ℂ → ℂ) := by
      filter_upwards [eventually_codiscrete_comp_add c hzero] with z hz
      simp [hz]
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have h0 : (0 : ℂ → ℂ) = fun _ ↦ (0 : ℂ) := rfl
    rw [proximity_congr_codiscrete hdiv_zero hr.ne', h0, proximity_const, norm_zero,
      Real.posLog_zero, norm_zero]
    positivity

/-- **Chiang–Feng proximity estimate (two shifts)**: for any meromorphic function `f : ℂ → ℂ`
of finite Nevanlinna order `nevanlinnaOrder f < ⊤`, any shifts `c₁, c₂ : ℂ`, and any `ε > 0`,
`proximity (fun z ↦ f (z + c₁) / f (z + c₂)) ⊤ =O[atTop]`
`fun r ↦ r ^ ((nevanlinnaOrder f).toReal - 1 + ε)`. -/
theorem isBigO_proximity_shift_div_shift_rpow {f : ℂ → ℂ} (hf : Meromorphic f)
    (hfin : nevanlinnaOrder f < ⊤) (c₁ c₂ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    proximity (fun z ↦ f (z + c₁) / f (z + c₂)) ⊤ =O[atTop]
      fun r : ℝ ↦ r ^ ((nevanlinnaOrder f).toReal - 1 + ε) := by
  let g : ℂ → ℂ := fun z ↦ f (z + c₂)
  have hg : Meromorphic g := Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hord : nevanlinnaOrder g = nevanlinnaOrder f := nevanlinnaOrder_shift hf c₂
  have hfin_g : nevanlinnaOrder g < ⊤ := hord ▸ hfin
  have hmain := isBigO_proximity_shift_div_rpow hg hfin_g (c₁ - c₂) hε
  have heq : (fun z ↦ g (z + (c₁ - c₂)) / g z) = fun z ↦ f (z + c₁) / f (z + c₂) := by
    ext z; simp only [g]; rw [add_assoc, sub_add_cancel]
  simpa [heq, hord] using hmain

/-! ### Dyadic Fractional-Power Markov Exclusion and Chiang–Feng Pointwise Sandwich -/

private lemma intervalIntegral_abs_sub_rpow_neg_le_of_le_left {p a b x₀ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hab : a ≤ b) (hx : x₀ ≤ a) :
    IntervalIntegrable (fun r : ℝ ↦ |r - x₀| ^ (-p)) volume a b ∧
      ∫ r in a..b, |r - x₀| ^ (-p) ≤ (b - a) ^ (1 - p) / (1 - p) := by
  have hcongr : Set.EqOn (fun r : ℝ ↦ |r - x₀| ^ (-p)) (fun r : ℝ ↦ (r - x₀) ^ (-p))
      (Set.uIcc a b) := by
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    dsimp only
    rw [abs_of_nonneg (by linarith [hr.1])]
  have hint_sub : IntervalIntegrable (fun r : ℝ ↦ (r - x₀) ^ (-p)) volume a b := by
    have h1 := intervalIntegral.intervalIntegrable_rpow' (a := a - x₀) (b := b - x₀)
      (by linarith : (-1 : ℝ) < -p)
    simpa [sub_eq_add_neg] using h1.comp_add_right (-x₀)
  refine ⟨hint_sub.congr (fun r hr ↦ (hcongr (Set.uIoc_subset_uIcc hr)).symm), ?_⟩
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_comp_sub_right
    (fun u : ℝ ↦ u ^ (-p)) x₀, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -p))]
  have hq0 : 0 < 1 - p := by linarith
  have hsub_add : (b - x₀) ^ (1 - p) ≤ (a - x₀) ^ (1 - p) + (b - a) ^ (1 - p) := by
    have h1 := rpow_add_le_rpow_add_rpow (by linarith : 0 ≤ a - x₀) (by linarith : 0 ≤ b - a)
      hq0 (by linarith : 1 - p ≤ 1)
    simpa [show a - x₀ + (b - a) = b - x₀ by ring] using h1
  have hnum : (b - x₀) ^ (1 - p) - (a - x₀) ^ (1 - p) ≤ (b - a) ^ (1 - p) := by linarith
  rw [show (-p + 1 : ℝ) = 1 - p by ring]
  exact div_le_div_of_nonneg_right hnum hq0.le

private lemma intervalIntegral_abs_sub_rpow_neg_le_of_right_le {p a b x₀ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hab : a ≤ b) (hx : b ≤ x₀) :
    IntervalIntegrable (fun r : ℝ ↦ |r - x₀| ^ (-p)) volume a b ∧
      ∫ r in a..b, |r - x₀| ^ (-p) ≤ (b - a) ^ (1 - p) / (1 - p) := by
  have hcongr : Set.EqOn (fun r : ℝ ↦ |r - x₀| ^ (-p)) (fun r : ℝ ↦ (x₀ - r) ^ (-p))
      (Set.uIcc a b) := by
    intro r hr
    rw [Set.uIcc_of_le hab] at hr
    dsimp only
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hr.2])]
  have hint_sub : IntervalIntegrable (fun r : ℝ ↦ (x₀ - r) ^ (-p)) volume a b := by
    have h1 := intervalIntegral.intervalIntegrable_rpow' (a := x₀ - b) (b := x₀ - a)
      (by linarith : (-1 : ℝ) < -p)
    simpa [sub_sub_cancel] using (h1.comp_sub_left x₀).symm
  refine ⟨hint_sub.congr (fun r hr ↦ (hcongr (Set.uIoc_subset_uIcc hr)).symm), ?_⟩
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ u ^ (-p)) x₀, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < -p))]
  have hq0 : 0 < 1 - p := by linarith
  have hsub_add : (x₀ - a) ^ (1 - p) ≤ (x₀ - b) ^ (1 - p) + (b - a) ^ (1 - p) := by
    have h1 := rpow_add_le_rpow_add_rpow (by linarith : 0 ≤ x₀ - b) (by linarith : 0 ≤ b - a)
      hq0 (by linarith : 1 - p ≤ 1)
    simpa [show x₀ - b + (b - a) = x₀ - a by ring] using h1
  have hnum : (x₀ - a) ^ (1 - p) - (x₀ - b) ^ (1 - p) ≤ (b - a) ^ (1 - p) := by linarith
  rw [show (-p + 1 : ℝ) = 1 - p by ring]
  exact div_le_div_of_nonneg_right hnum hq0.le

private lemma intervalIntegral_abs_sub_rpow_neg_le {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hab : a ≤ b) (x₀ : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ |r - x₀| ^ (-p)) volume a b ∧
      ∫ r in a..b, |r - x₀| ^ (-p) ≤ 2 / (1 - p) * (b - a) ^ (1 - p) := by
  rcases le_or_gt x₀ a with hx_lo | ha_x
  · obtain ⟨hi, hbd⟩ := intervalIntegral_abs_sub_rpow_neg_le_of_le_left hp0 hp1 hab hx_lo
    refine ⟨hi, hbd.trans ?_⟩
    have hnn : 0 ≤ (b - a) ^ (1 - p) / (1 - p) :=
      div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _) (by linarith)
    linarith [show 2 / (1 - p) * (b - a) ^ (1 - p) = 2 * ((b - a) ^ (1 - p) / (1 - p)) by ring]
  · rcases le_or_gt b x₀ with hx_hi | hx_b
    · obtain ⟨hi, hbd⟩ := intervalIntegral_abs_sub_rpow_neg_le_of_right_le hp0 hp1 hab hx_hi
      refine ⟨hi, hbd.trans ?_⟩
      have hnn : 0 ≤ (b - a) ^ (1 - p) / (1 - p) :=
        div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _) (by linarith)
      linarith [show 2 / (1 - p) * (b - a) ^ (1 - p) = 2 * ((b - a) ^ (1 - p) / (1 - p)) by ring]
    · obtain ⟨hi1, hb1⟩ :=
        intervalIntegral_abs_sub_rpow_neg_le_of_right_le hp0 hp1 ha_x.le le_rfl
      obtain ⟨hi2, hb2⟩ :=
        intervalIntegral_abs_sub_rpow_neg_le_of_le_left hp0 hp1 hx_b.le le_rfl
      refine ⟨hi1.trans hi2, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hq0 : 0 ≤ 1 - p := by linarith
      have hm1 : (x₀ - a) ^ (1 - p) ≤ (b - a) ^ (1 - p) :=
        Real.rpow_le_rpow (by linarith) (by linarith) hq0
      have hm2 : (b - x₀) ^ (1 - p) ≤ (b - a) ^ (1 - p) :=
        Real.rpow_le_rpow (by linarith) (by linarith) hq0
      have h1 : (x₀ - a) ^ (1 - p) / (1 - p) ≤ (b - a) ^ (1 - p) / (1 - p) :=
        div_le_div_of_nonneg_right hm1 (by linarith)
      have h2 : (b - x₀) ^ (1 - p) / (1 - p) ≤ (b - a) ^ (1 - p) / (1 - p) :=
        div_le_div_of_nonneg_right hm2 (by linarith)
      linarith [show 2 / (1 - p) * (b - a) ^ (1 - p) =
        (b - a) ^ (1 - p) / (1 - p) + (b - a) ^ (1 - p) / (1 - p) by ring]

private lemma exists_measurableSet_dyadic_rpow_markov (m : ℕ) (S : Finset ℂ) (c : ℂ)
    {w : ℂ → ℝ} (hw : ∀ a ∈ S, 0 ≤ w a) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)) ∧
      logMeasure E ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1) ^ 2) ∧
      ∀ r ∈ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), r ∉ E →
        (∀ a ∈ S, r ≠ ‖a‖ ∧ r ≠ ‖a - c‖) ∧
        (∑ a ∈ S, w a * (|r - ‖a‖| ^ (-p) + |r - ‖a - c‖| ^ (-p))) ≤
          4 * ((m : ℝ) + 1) ^ 2 / (1 - p) * (∑ a ∈ S, w a) * ((2 : ℝ) ^ m) ^ (-p) := by
  let I : Set ℝ := Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))
  let Ψ : ℝ → ℝ := fun r ↦ ∑ a ∈ S, w a * (|r - ‖a‖| ^ (-p) + |r - ‖a - c‖| ^ (-p))
  let W : ℝ := ∑ a ∈ S, w a
  let M : ℝ := 4 * ((m : ℝ) + 1) ^ 2 / (1 - p) * W * ((2 : ℝ) ^ m) ^ (-p)
  let B₀ : Set ℝ := I ∩ ((S.image fun a ↦ ‖a‖ : Finset ℝ) ∪ (S.image fun a ↦ ‖a - c‖ : Finset ℝ))
  let F : Set ℝ := {r ∈ I | M < Ψ r}
  have hB₀_fin : B₀.Finite :=
    ((Finset.finite_toSet _).union (Finset.finite_toSet _)).inter_of_right I
  have hB₀_meas : MeasurableSet B₀ := hB₀_fin.measurableSet
  have hB₀_vol : volume B₀ = 0 := hB₀_fin.countable.measure_zero volume
  have hΨ_meas : Measurable Ψ := Finset.measurable_sum S fun a _ ↦
    measurable_const.mul
      (((continuous_id.sub continuous_const).abs.measurable.pow_const (-p)).add
        ((continuous_id.sub continuous_const).abs.measurable.pow_const (-p)))
  have hF_meas : MeasurableSet F :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const hΨ_meas)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hpow_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by rw [pow_succ]; linarith
  have hF_vol : volume F ≤ ENNReal.ofReal ((2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2) := by
    rcases (Finset.sum_nonneg hw).eq_or_lt with hW0 | hW_pos
    · have hw0 : ∀ a ∈ S, w a = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0.symm
      have hM0 : M = 0 := by dsimp only [M, W]; rw [← hW0]; ring
      have hF_emp : F = ∅ := by
        ext r; simp only [F, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro _
        rw [hM0]
        exact le_of_eq (Finset.sum_eq_zero fun a ha ↦ by simp [hw0 a ha])
      rw [hF_emp, measure_empty]
      exact bot_le
    · have hm1_pos : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
      have hM_pos : 0 < M := by
        dsimp only [M]; exact mul_pos (mul_pos (div_pos (by positivity) (by linarith)) hW_pos)
          (Real.rpow_pos_of_pos h2m_pos _)
      let μ : Measure ℝ := volume.restrict I
      let G : Set ℝ := {r : ℝ | M ≤ Ψ r}
      have hF_sub : F ⊆ I ∩ G := fun r ⟨hrI, hrM⟩ ↦ ⟨hrI, hrM.le⟩
      have hvol_le : volume F ≤ μ G := by
        calc volume F ≤ volume (I ∩ G) := measure_mono hF_sub
          _ = μ G := by rw [Measure.restrict_apply' measurableSet_Icc, Set.inter_comm]
      have hμ_fin : μ G ≠ ∞ := ne_top_of_le_ne_top
        (b := volume I) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        ((measure_mono (Set.subset_univ G)).trans_eq (Measure.restrict_apply_univ I))
      have hint_a : ∀ a ∈ S, IntervalIntegrable
          (fun r : ℝ ↦ w a * (|r - ‖a‖| ^ (-p) + |r - ‖a - c‖| ^ (-p))) volume
            ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)) := fun a _ ↦
        ((intervalIntegral_abs_sub_rpow_neg_le hp0 hp1 hpow_le ‖a‖).1.add
          (intervalIntegral_abs_sub_rpow_neg_le hp0 hp1 hpow_le ‖a - c‖).1).const_mul (w a)
      have hint_int : IntervalIntegrable Ψ volume ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)) := by
        have heq : Ψ = ∑ a ∈ S, fun r : ℝ ↦ w a * (|r - ‖a‖| ^ (-p) + |r - ‖a - c‖| ^ (-p)) := by
          ext r; simp [Ψ, Finset.sum_apply]
        rw [heq]; exact IntervalIntegrable.sum S hint_a
      have hint_I : Integrable Ψ μ := by
        rwa [← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Icc_of_le hpow_le]
      have hΨ_nn : ∀ r : ℝ, 0 ≤ Ψ r := fun r ↦
        Finset.sum_nonneg fun a ha ↦ mul_nonneg (hw a ha) (by positivity)
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hΨ_nn) hint_I M
      have hint_eq : ∫ r, Ψ r ∂μ = ∫ r in (2 : ℝ) ^ m..(2 : ℝ) ^ (m + 1), Ψ r := by
        rw [intervalIntegral.integral_of_le hpow_le, ← integral_Icc_eq_integral_Ioc]
      have hlen : (2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m = (2 : ℝ) ^ m := by rw [pow_succ]; ring
      have hint_le : ∫ r, Ψ r ∂μ ≤ M * ((2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2) := by
        rw [hint_eq]
        have hfun_eq : (∫ r in (2 : ℝ) ^ m..(2 : ℝ) ^ (m + 1), Ψ r) =
            ∫ r in (2 : ℝ) ^ m..(2 : ℝ) ^ (m + 1),
              ∑ a ∈ S, w a * (|r - ‖a‖| ^ (-p) + |r - ‖a - c‖| ^ (-p)) := rfl
        rw [hfun_eq, intervalIntegral.integral_finsetSum fun a ha ↦ hint_a a ha]
        calc ∑ a ∈ S, ∫ r in (2 : ℝ) ^ m..(2 : ℝ) ^ (m + 1),
                w a * (|r - ‖a‖| ^ (-p) + |r - ‖a - c‖| ^ (-p))
            ≤ ∑ a ∈ S, w a * (4 / (1 - p) * ((2 : ℝ) ^ m) ^ (1 - p)) := by
              refine Finset.sum_le_sum fun a ha ↦ ?_
              rw [intervalIntegral.integral_const_mul]
              refine mul_le_mul_of_nonneg_left ?_ (hw a ha)
              have hi1 := intervalIntegral_abs_sub_rpow_neg_le hp0 hp1 hpow_le ‖a‖
              have hi2 := intervalIntegral_abs_sub_rpow_neg_le hp0 hp1 hpow_le ‖a - c‖
              rw [intervalIntegral.integral_add hi1.1 hi2.1]; rw [hlen] at hi1 hi2
              exact (add_le_add hi1.2 hi2.2).trans_eq (by ring)
          _ = W * (4 / (1 - p) * ((2 : ℝ) ^ m) ^ (1 - p)) := (Finset.sum_mul _ _ _).symm
          _ = M * ((2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2) := by
              have hrpow : ((2 : ℝ) ^ m) ^ (1 - p) = ((2 : ℝ) ^ m) ^ (-p) * (2 : ℝ) ^ m := by
                rw [show (1 - p : ℝ) = -p + 1 by ring, Real.rpow_add h2m_pos, Real.rpow_one]
              rw [hrpow]; dsimp only [M]; field_simp [hm1_pos.ne']
      calc volume F ≤ μ G := hvol_le
        _ = ENNReal.ofReal (μ.real G) := by rw [measureReal_def, ENNReal.ofReal_toReal hμ_fin]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2) :=
            ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left (hmarkov.trans hint_le) hM_pos)
  have hvolE : volume (B₀ ∪ F) ≤ ENNReal.ofReal ((2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2) :=
    (measure_union_le B₀ F).trans (by rw [hB₀_vol, zero_add]; exact hF_vol)
  have hE_meas : MeasurableSet (B₀ ∪ F) := hB₀_meas.union hF_meas
  have hE_sub : B₀ ∪ F ⊆ I := Set.union_subset Set.inter_subset_left fun _ hr ↦ hr.1
  refine ⟨B₀ ∪ F, hE_meas, hE_sub, ?_, ?_⟩
  · rw [logMeasure_def, withDensity_apply _ hE_meas, Measure.restrict_restrict hE_meas]
    have hmono1 : ∫⁻ r in (B₀ ∪ F) ∩ Set.Ici (2 : ℝ), ENNReal.ofReal r⁻¹ ≤
        ∫⁻ _ in (B₀ ∪ F) ∩ Set.Ici (2 : ℝ), ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) :=
      setLIntegral_mono' (hE_meas.inter measurableSet_Ici) fun r hr ↦
        ENNReal.ofReal_le_ofReal (inv_anti₀ h2m_pos (hE_sub hr.1).1)
    have hconst : ∫⁻ _ in (B₀ ∪ F) ∩ Set.Ici (2 : ℝ), ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) =
        ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) * volume ((B₀ ∪ F) ∩ Set.Ici (2 : ℝ)) := by
      rw [setLIntegral_const]
    have hmul_le : ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) * volume ((B₀ ∪ F) ∩ Set.Ici (2 : ℝ)) ≤
        ENNReal.ofReal (((2 : ℝ) ^ m)⁻¹) * ENNReal.ofReal ((2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2) :=
      mul_le_mul' le_rfl ((measure_mono Set.inter_subset_left).trans hvolE)
    refine (hmono1.trans (hconst.trans_le hmul_le)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [h2m_pos.ne']
  · intro r hrI hrE
    have hrB : r ∉ B₀ := fun h ↦ hrE (Or.inl h)
    have hrF : r ∉ F := fun h ↦ hrE (Or.inr h)
    refine ⟨fun a ha ↦ ⟨?_, ?_⟩, ?_⟩
    · intro heq; exact hrB ⟨hrI, Or.inl (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨a, ha, heq.symm⟩))⟩
    · intro heq; exact hrB ⟨hrI, Or.inr (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨a, ha, heq.symm⟩))⟩
    · by_contra! hlt; exact hrF ⟨hrI, hlt⟩

private lemma summable_one_div_add_sq (m₀ : ℕ) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / (((m₀ + k : ℕ) : ℝ) + 1) ^ 2) :=
  (summable_nat_add_iff (m₀ + 1)).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    |>.congr fun k ↦ by push_cast; ring

private lemma tendsto_log_sq_div_rpow {η : ℝ} (hη : 0 < η) (C : ℝ) :
    Tendsto (fun r : ℝ ↦ C * (Real.log r) ^ 2 / r ^ η) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ ↦ (Real.log r / r ^ (η / 2)) ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
    ((isLittleO_log_rpow_atTop (half_pos hη)).tendsto_div_nhds_zero).pow 2
  rw [zero_pow (by norm_num)] at h1
  have h2 : Tendsto (fun r : ℝ ↦ C * (Real.log r / r ^ (η / 2)) ^ 2) atTop (𝓝 0) := by
    simpa using h1.const_mul C
  refine h2.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
  have hrpow : (r ^ (η / 2)) ^ 2 = r ^ η := by
    rw [← Real.rpow_natCast (r ^ (η / 2)) 2, ← Real.rpow_mul hr.le]
    norm_num
  dsimp only
  rw [div_pow, hrpow, mul_div_assoc]

/-- **Chiang–Feng pointwise difference-quotient sandwich**: for every meromorphic function
`f : ℂ → ℂ` not codiscretely zero of finite Nevanlinna order `nevanlinnaOrder f < ⊤`, every
shift `c : ℂ`, and every `ε > 0`, there exists a measurable subset `E ⊆ Set.Ioi 1` of finite
logarithmic measure such that for every `z : ℂ` with `1 < ‖z‖` and `‖z‖ ∉ E`, both `f (z + c)`
and `f z` are analytic and nonzero and satisfy
`Real.exp (-‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε)) ≤ ‖f (z + c) / f z‖` and
`‖f (z + c) / f z‖ ≤ Real.exp (‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε))`. -/
theorem exists_hasFiniteLogMeasure_norm_shift_div_le
    {f : ℂ → ℂ} (hf : Meromorphic f) (hne : ¬ (f =ᶠ[codiscrete ℂ] 0))
    (hfin : nevanlinnaOrder f < ⊤) (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi 1 ∧ MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ∉ E →
        AnalyticAt ℂ f (z + c) ∧ f (z + c) ≠ 0 ∧ AnalyticAt ℂ f z ∧ f z ≠ 0 ∧
          Real.exp (-‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε)) ≤ ‖f (z + c) / f z‖ ∧
          ‖f (z + c) / f z‖ ≤ Real.exp (‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε)) := by
  have hntop : ∀ u : ℂ, meromorphicOrderAt f u ≠ ⊤ := fun u htop ↦
    hne (hf.exists_meromorphicOrderAt_eq_top_iff_eventually_zero.mp ⟨u, htop⟩)
  have hcod_an : ∀ᶠ w in codiscrete ℂ, AnalyticAt ℂ f w :=
    hf.meromorphicOn.analyticAt_mem_codiscreteWithin
  have hcod_ne0 : ∀ᶠ w in codiscrete ℂ, f w ≠ 0 :=
    hf.meromorphicOn.eventually_codiscreteWithin_apply_ne_zero fun u _ ↦ hntop u
  have hgood : ∀ᶠ z in codiscrete ℂ,
      AnalyticAt ℂ f (z + c) ∧ f (z + c) ≠ 0 ∧ AnalyticAt ℂ f z ∧ f z ≠ 0 :=
    (eventually_codiscrete_comp_add c (hcod_an.and hcod_ne0)).and (hcod_an.and hcod_ne0)
      |>.mono fun _ ⟨⟨ha1, hne1⟩, ⟨ha2, hne2⟩⟩ ↦ ⟨ha1, hne1, ha2, hne2⟩
  let E₀ : Set ℝ :=
    ((fun z : ℂ ↦ ‖z‖) '' {z : ℂ | ¬ (AnalyticAt ℂ f (z + c) ∧ f (z + c) ≠ 0 ∧
      AnalyticAt ℂ f z ∧ f z ≠ 0)}) ∩ Set.Ioi 1
  have hE₀_cnt : E₀.Countable :=
    ((MeasureTheory.countable_setOf_not_of_eventually_codiscrete hgood).image _).mono
      Set.inter_subset_left
  have hE₀_meas : MeasurableSet E₀ := hE₀_cnt.measurableSet
  have hE₀_log : MeasureTheory.HasFiniteLogMeasure E₀ :=
    MeasureTheory.hasFiniteLogMeasure_of_volume_lt_top
      ((hE₀_cnt.measure_zero volume).symm ▸ ENNReal.zero_lt_top)
  let ρ : ℝ := (nevanlinnaOrder f).toReal
  by_cases hc0 : c = 0
  · subst hc0
    refine ⟨E₀, Set.inter_subset_right, hE₀_meas, hE₀_log, fun z hz1 hz_not ↦ ?_⟩
    have hz_good : AnalyticAt ℂ f (z + 0) ∧ f (z + 0) ≠ 0 ∧ AnalyticAt ℂ f z ∧ f z ≠ 0 := by
      by_contra hbad; exact hz_not ⟨⟨z, hbad, rfl⟩, hz1⟩
    have hz0 : 0 < ‖z‖ := zero_lt_one.trans hz1
    have hrpow_nn : 0 ≤ ‖z‖ ^ (ρ - 1 + ε) := Real.rpow_nonneg hz0.le _
    rw [add_zero] at hz_good ⊢
    rw [div_self hz_good.2.1, norm_one]
    exact ⟨hz_good.1, hz_good.2.1, hz_good.2.2.1, hz_good.2.2.2,
      Real.exp_le_one_iff.mpr (by linarith), Real.one_le_exp hrpow_nn⟩
  let ε' : ℝ := min ε 1
  let p : ℝ := 1 - ε' / 3
  let η : ℝ := ε' / 3
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hp0 : 0 < p := by dsimp only [p, ε']; linarith [min_le_right ε (1 : ℝ)]
  have hp1 : p < 1 := by dsimp only [p]; linarith
  have hη_pos : 0 < η := by positivity
  have hρ_nn : 0 ≤ ρ := ENNReal.toReal_nonneg
  have hρη_pos : 0 < ρ + η := add_pos_of_nonneg_of_pos hρ_nn hη_pos
  obtain ⟨Rstar, hRstar⟩ := eventually_atTop.mp (eventually_characteristic_le_rpow hfin hη_pos)
  let m₁ : ℕ := ⌈max (max (4 * ‖c‖ + 4) 2) Rstar⌉₊ + 1
  have hm₁_ge1 : 1 ≤ m₁ := by dsimp only [m₁]; omega
  have hm₁_pow : max (max (4 * ‖c‖ + 4) 2) Rstar ≤ (2 : ℝ) ^ m₁ := by
    have h1 : (⌈max (max (4 * ‖c‖ + 4) 2) Rstar⌉₊ : ℝ) ≤ (m₁ : ℝ) := by
      exact_mod_cast Nat.le_succ ⌈max (max (4 * ‖c‖ + 4) 2) Rstar⌉₊
    have h2 : (m₁ : ℝ) ≤ (2 : ℝ) ^ m₁ := by
      simpa using (show ((m₁ : ℕ) : ℝ) ≤ ((2 ^ m₁ : ℕ) : ℝ) from
        Nat.cast_le.mpr Nat.lt_two_pow_self.le)
    exact (Nat.le_ceil _).trans (h1.trans h2)
  have hR_ex : ∀ m : ℕ, ∃ R ∈ Set.Ioo (4 * (2 : ℝ) ^ m) (5 * (2 : ℝ) ^ m),
      ∀ ζ ∈ Metric.sphere (0 : ℂ) R, divisor f Set.univ ζ = 0 := fun m ↦
    exists_radius_no_divisor_on_sphere hf (by positivity)
      (mul_lt_mul_of_pos_right (by norm_num) (by positivity))
  choose R hR_mem hR_sph using hR_ex
  have hD_fin : ∀ m : ℕ, (divisor f (Metric.closedBall (0 : ℂ) (R m))).support.Finite :=
    fun m ↦ (divisor f (Metric.closedBall (0 : ℂ) (R m))).finiteSupport
      (isCompact_closedBall 0 (R m))
  let S : ℕ → Finset ℂ := fun m ↦ (hD_fin m).toFinset
  let w : ℕ → ℂ → ℝ := fun m a ↦ |(divisor f (Metric.closedBall (0 : ℂ) (R m)) a : ℝ)|
  have hw : ∀ m a, a ∈ S m → 0 ≤ w m a := fun _ _ _ ↦ abs_nonneg _
  have hmarkov_ex : ∀ m : ℕ, ∃ E : Set ℝ, MeasurableSet E ∧
      E ⊆ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)) ∧
      MeasureTheory.logMeasure E ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1) ^ 2) ∧
      ∀ r ∈ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), r ∉ E →
        (∀ a ∈ S m, r ≠ ‖a‖ ∧ r ≠ ‖a - c‖) ∧
        (∑ a ∈ S m, w m a * (|r - ‖a‖| ^ (-p) + |r - ‖a - c‖| ^ (-p))) ≤
          4 * ((m : ℝ) + 1) ^ 2 / (1 - p) * (∑ a ∈ S m, w m a) * ((2 : ℝ) ^ m) ^ (-p) :=
    fun m ↦ exists_measurableSet_dyadic_rpow_markov m (S m) c (hw m) hp0 hp1
  choose Fm hFm_meas hFm_sub hFm_log hFm_prop using hmarkov_ex
  let K_f : ℝ := max |Real.log ‖f 0‖| |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
  have hKf_nn : 0 ≤ K_f := (abs_nonneg _).trans (le_max_left _ _)
  let C₁ : ℝ := 4 * (10 : ℝ) ^ (ρ + η) + 2 * K_f + 1
  let A_const : ℝ := (10 * ‖c‖ / (3 * (Real.log 2) ^ 2)) * (2 * (5 : ℝ) ^ (ρ + η) + K_f) +
    (2 * ‖c‖ * C₁) / (Real.log 2) ^ 2 +
    (16 / ((1 - p) * (Real.log 2) ^ 2)) * (‖c‖ ^ p / p) * C₁
  let C₂ : ℝ := A_const * (2 : ℝ) ^ (ρ + η + 1)
  have hbound_m : ∀ (m : ℕ), m₁ ≤ m → ∀ z : ℂ, (2 : ℝ) ^ m ≤ ‖z‖ → ‖z‖ ≤ (2 : ℝ) ^ (m + 1) →
      ‖z‖ ∉ Fm m → AnalyticAt ℂ f (z + c) → f (z + c) ≠ 0 → AnalyticAt ℂ f z → f z ≠ 0 →
      |Real.log ‖f (z + c) / f z‖| ≤ C₂ * (Real.log ‖z‖) ^ 2 * ‖z‖ ^ (ρ - p + η) := by
    intro m hm z hzm_lo hzm_hi hz_notFm hfzc hfzc0 hfz hfz0
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h2m_ge_max : max (max (4 * ‖c‖ + 4) 2) Rstar ≤ (2 : ℝ) ^ m :=
      hm₁_pow.trans (pow_le_pow_right₀ (by norm_num) hm)
    have h2m_ge_c : 4 * ‖c‖ + 4 ≤ (2 : ℝ) ^ m :=
      (le_max_left _ _ |>.trans (le_max_left _ _)).trans h2m_ge_max
    have h2m_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ m :=
      (le_max_right _ _ |>.trans (le_max_left _ _)).trans h2m_ge_max
    have h2m_geR : Rstar ≤ (2 : ℝ) ^ m := (le_max_right _ _).trans h2m_ge_max
    have hz_ge2 : (2 : ℝ) ≤ ‖z‖ := h2m_ge2.trans hzm_lo
    have hz_pos : 0 < ‖z‖ := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_le : Real.log 2 ≤ Real.log ‖z‖ := Real.log_le_log zero_lt_two hz_ge2
    have hone_le_div : 1 ≤ Real.log ‖z‖ / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2_le
    have hm1_le_log : (m : ℝ) + 1 ≤ (2 / Real.log 2) * Real.log ‖z‖ := by
      have hm_log : (m : ℝ) * Real.log 2 ≤ Real.log ‖z‖ := by
        have h1 := Real.log_le_log h2m_pos hzm_lo; rwa [Real.log_pow] at h1
      have hm_div : (m : ℝ) ≤ Real.log ‖z‖ / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hm_log
      linarith [hone_le_div, show (2 / Real.log 2) * Real.log ‖z‖ =
        Real.log ‖z‖ / Real.log 2 + Real.log ‖z‖ / Real.log 2 by ring]
    have hm_sq_log : ((m : ℝ) + 1) ^ 2 ≤ (4 / (Real.log 2) ^ 2) * (Real.log ‖z‖) ^ 2 := by
      calc ((m : ℝ) + 1) ^ 2 ≤ ((2 / Real.log 2) * Real.log ‖z‖) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hm1_le_log 2
        _ = (4 / (Real.log 2) ^ 2) * (Real.log ‖z‖) ^ 2 := by ring
    have hone_le_sq : (1 : ℝ) ≤ (Real.log ‖z‖) ^ 2 / (Real.log 2) ^ 2 := by
      rw [← div_pow]; exact one_le_pow₀ hone_le_div
    have hRm_lo : 4 * (2 : ℝ) ^ m < R m := (hR_mem m).1
    have hRm_hi : R m < 5 * (2 : ℝ) ^ m := (hR_mem m).2
    have hRm_pos : 0 < R m := by linarith
    have hRm_ge1 : 1 ≤ R m := by linarith
    have h2pow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
    have hcR : ‖z‖ + ‖c‖ < R m := by linarith
    have hR_sub_ge : 2 * (2 : ℝ) ^ m ≤ R m - ‖z‖ := by linarith
    have hRc_sub_ge : 3 / 2 * (2 : ℝ) ^ m ≤ R m - ‖z‖ - ‖c‖ := by linarith [norm_nonneg c]
    have hmast := abs_log_norm_shift_div_le hf hntop hp0 hp1 hRm_pos (hR_sph m) (hD_fin m)
      le_rfl hcR hfz hfz0 hfzc hfzc0
    have hpoisson := abs_planarPoissonIntegral_log_norm_sub_le hf hRm_ge1 le_rfl hcR
    have hTRm_le : characteristic f ⊤ (R m) ≤ (5 : ℝ) ^ (ρ + η) * ((2 : ℝ) ^ m) ^ (ρ + η) := by
      have h1 := hRstar (R m) (h2m_geR.trans (by linarith))
      have h2 : (R m) ^ (ρ + η) ≤ (5 * (2 : ℝ) ^ m) ^ (ρ + η) :=
        Real.rpow_le_rpow hRm_pos.le hRm_hi.le hρη_pos.le
      exact h1.trans (h2.trans_eq (Real.mul_rpow (by norm_num) h2m_pos.le))
    have hT2Rm_le : characteristic f ⊤ (2 * R m) ≤
        (10 : ℝ) ^ (ρ + η) * ((2 : ℝ) ^ m) ^ (ρ + η) := by
      have h1 := hRstar (2 * R m) (h2m_geR.trans (by linarith))
      have h2 : (2 * R m) ^ (ρ + η) ≤ (10 * (2 : ℝ) ^ m) ^ (ρ + η) :=
        Real.rpow_le_rpow (by positivity) (by linarith) hρη_pos.le
      exact h1.trans (h2.trans_eq (Real.mul_rpow (by norm_num) h2m_pos.le))
    have h2m_pow_ge1 : 1 ≤ ((2 : ℝ) ^ m) ^ (ρ + η) := Real.one_le_rpow (by linarith) hρη_pos.le
    let W : ℝ := ∑ a ∈ S m, w m a
    have hW_nn : 0 ≤ W := Finset.sum_nonneg (hw m)
    have hW_le : W ≤ C₁ * ((2 : ℝ) ^ m) ^ (ρ + η) := by
      have hsum := (sum_abs_divisor_closedBall_le_characteristic hf hRm_ge1
        (by linarith : R m < 2 * R m) (hD_fin m)).2
      have hratio : 2 * R m / (2 * R m - R m) = 2 := by field_simp [hRm_pos.ne']; ring
      rw [hratio] at hsum
      have hK_le : K_f ≤ K_f * ((2 : ℝ) ^ m) ^ (ρ + η) := le_mul_of_one_le_right hKf_nn h2m_pow_ge1
      dsimp only [C₁, W, w]; linarith
    have h2m_inv_le : ((2 : ℝ) ^ m)⁻¹ ≤ ((2 : ℝ) ^ m) ^ (-p) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2m_rpow_comp : ∀ α : ℝ, ((2 : ℝ) ^ m) ^ α ≤ (2 : ℝ) ^ |α| * ‖z‖ ^ α := fun α ↦ by
      rcases le_or_gt 0 α with hα | hα
      · rw [abs_of_nonneg hα]
        exact (Real.rpow_le_rpow h2m_pos.le hzm_lo hα).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg hz_pos.le α) (Real.one_le_rpow one_le_two hα))
      · have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith : ‖z‖ / 2 ≤ (2 : ℝ) ^ m)
          hα.le
        have h2 : (‖z‖ / 2) ^ α = (2 : ℝ) ^ (-α) * ‖z‖ ^ α := by
          rw [div_eq_mul_inv, Real.mul_rpow hz_pos.le (by positivity),
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; ring
        rw [abs_of_neg hα]; exact h1.trans_eq h2
    have hrpow_id :
        ((2 : ℝ) ^ m) ^ (ρ + η) * ((2 : ℝ) ^ m) ^ (-p) = ((2 : ℝ) ^ m) ^ (ρ - p + η) := by
      rw [← Real.rpow_add h2m_pos]; congr 1; ring
    have h2m_rp_le :
        ((2 : ℝ) ^ m) ^ (ρ - p + η) ≤ (2 : ℝ) ^ (ρ + η + 1) * ‖z‖ ^ (ρ - p + η) := by
      have habs : |ρ - p + η| ≤ ρ + η + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact (h2m_rpow_comp (ρ - p + η)).trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le one_le_two habs) (Real.rpow_nonneg hz_pos.le _))
    have hterm1 :
        |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 (R m) (z + c) -
          TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 (R m) z| ≤
          ((10 * ‖c‖ / (3 * (Real.log 2) ^ 2)) * (2 * (5 : ℝ) ^ (ρ + η) + K_f)) *
            (Real.log ‖z‖) ^ 2 * ((2 : ℝ) ^ m) ^ (ρ - p + η) := by
      have hcoef :
          2 * R m * ‖c‖ / ((R m - ‖z‖ - ‖c‖) * (R m - ‖z‖)) ≤
            (10 * ‖c‖ / 3) * ((2 : ℝ) ^ m)⁻¹ := by
        have hnum : 2 * R m * ‖c‖ ≤ 10 * (2 : ℝ) ^ m * ‖c‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c)
        have hden : (3 / 2 * (2 : ℝ) ^ m) * (2 * (2 : ℝ) ^ m) ≤
            (R m - ‖z‖ - ‖c‖) * (R m - ‖z‖) :=
          mul_le_mul hRc_sub_ge hR_sub_ge (by positivity) (by linarith)
        exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
          (by field_simp [h2m_pos.ne'])
      have hchar : 2 * characteristic f ⊤ (R m) + K_f ≤
          (2 * (5 : ℝ) ^ (ρ + η) + K_f) * ((2 : ℝ) ^ m) ^ (ρ + η) := by
        have hK_le : K_f ≤ K_f * ((2 : ℝ) ^ m) ^ (ρ + η) :=
          le_mul_of_one_le_right hKf_nn h2m_pow_ge1
        linarith
      have hchar_nn : 0 ≤ 2 * characteristic f ⊤ (R m) + K_f :=
        add_nonneg (mul_nonneg zero_le_two (characteristic_nonneg hRm_ge1)) hKf_nn
      have hcoeff_nn : 0 ≤ (10 * ‖c‖ / 3) * (2 * (5 : ℝ) ^ (ρ + η) + K_f) := by positivity
      calc |TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 (R m) (z + c) -
              TauCeti.planarPoissonIntegral (fun ζ ↦ Real.log ‖f ζ‖) 0 (R m) z|
          ≤ ((10 * ‖c‖ / 3) * ((2 : ℝ) ^ m)⁻¹) *
              ((2 * (5 : ℝ) ^ (ρ + η) + K_f) * ((2 : ℝ) ^ m) ^ (ρ + η)) :=
            hpoisson.trans (mul_le_mul hcoef hchar hchar_nn (by positivity))
        _ ≤ ((10 * ‖c‖ / 3) * ((2 : ℝ) ^ m) ^ (-p)) *
              ((2 * (5 : ℝ) ^ (ρ + η) + K_f) * ((2 : ℝ) ^ m) ^ (ρ + η)) := by gcongr
        _ = (10 * ‖c‖ / 3) * (2 * (5 : ℝ) ^ (ρ + η) + K_f) * ((2 : ℝ) ^ m) ^ (ρ - p + η) := by
            linear_combination (10 * ‖c‖ / 3) * (2 * (5 : ℝ) ^ (ρ + η) + K_f) * hrpow_id
        _ ≤ (10 * ‖c‖ / 3) * (2 * (5 : ℝ) ^ (ρ + η) + K_f) *
              ((Real.log ‖z‖) ^ 2 / (Real.log 2) ^ 2) * ((2 : ℝ) ^ m) ^ (ρ - p + η) := by
            have h1 := mul_le_mul_of_nonneg_left hone_le_sq hcoeff_nn
            rw [mul_one] at h1
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h2m_pos.le _)
        _ = ((10 * ‖c‖ / (3 * (Real.log 2) ^ 2)) * (2 * (5 : ℝ) ^ (ρ + η) + K_f)) *
              (Real.log ‖z‖) ^ 2 * ((2 : ℝ) ^ m) ^ (ρ - p + η) := by ring
    have hterm2 :
        W * (‖c‖ / (R m - ‖z‖ - ‖c‖) + ‖c‖ / (R m - ‖z‖)) ≤
          ((2 * ‖c‖ * C₁) / (Real.log 2) ^ 2) * (Real.log ‖z‖) ^ 2 *
            ((2 : ℝ) ^ m) ^ (ρ - p + η) := by
      have hc1 : ‖c‖ / (R m - ‖z‖ - ‖c‖) ≤ 2 / 3 * (‖c‖ * ((2 : ℝ) ^ m)⁻¹) :=
        (div_le_div_of_nonneg_left (norm_nonneg c) (by positivity) hRc_sub_ge).trans_eq
          (by field_simp [h2m_pos.ne'])
      have hc2 : ‖c‖ / (R m - ‖z‖) ≤ 1 / 2 * (‖c‖ * ((2 : ℝ) ^ m)⁻¹) :=
        (div_le_div_of_nonneg_left (norm_nonneg c) (by positivity) hR_sub_ge).trans_eq
          (by field_simp [h2m_pos.ne'])
      have hcsum_nn : 0 ≤ ‖c‖ / (R m - ‖z‖ - ‖c‖) + ‖c‖ / (R m - ‖z‖) :=
        add_nonneg (div_nonneg (norm_nonneg c) (by linarith))
          (div_nonneg (norm_nonneg c) (by linarith))
      have hcsum : ‖c‖ / (R m - ‖z‖ - ‖c‖) + ‖c‖ / (R m - ‖z‖) ≤
          2 * ‖c‖ * ((2 : ℝ) ^ m) ^ (-p) := by
        have h1 : ‖c‖ / (R m - ‖z‖ - ‖c‖) + ‖c‖ / (R m - ‖z‖) ≤
            2 * (‖c‖ * ((2 : ℝ) ^ m)⁻¹) := by
          linarith [show 0 ≤ ‖c‖ * ((2 : ℝ) ^ m)⁻¹ from by positivity]
        have h2 : 2 * (‖c‖ * ((2 : ℝ) ^ m)⁻¹) ≤ 2 * ‖c‖ * ((2 : ℝ) ^ m) ^ (-p) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2m_inv_le (norm_nonneg c)) zero_le_two
        exact h1.trans h2
      have hC1_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
      have h2cC_nn : 0 ≤ 2 * ‖c‖ * C₁ := by positivity
      calc W * (‖c‖ / (R m - ‖z‖ - ‖c‖) + ‖c‖ / (R m - ‖z‖))
          ≤ (C₁ * ((2 : ℝ) ^ m) ^ (ρ + η)) * (2 * ‖c‖ * ((2 : ℝ) ^ m) ^ (-p)) :=
            mul_le_mul hW_le hcsum hcsum_nn (mul_nonneg hC1_nn (Real.rpow_nonneg h2m_pos.le _))
        _ = (2 * ‖c‖ * C₁) * ((2 : ℝ) ^ m) ^ (ρ - p + η) := by
            linear_combination 2 * ‖c‖ * C₁ * hrpow_id
        _ ≤ (2 * ‖c‖ * C₁) * ((Real.log ‖z‖) ^ 2 / (Real.log 2) ^ 2) *
              ((2 : ℝ) ^ m) ^ (ρ - p + η) := by
            have h1 := mul_le_mul_of_nonneg_left hone_le_sq h2cC_nn
            rw [mul_one] at h1
            exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h2m_pos.le _)
        _ = ((2 * ‖c‖ * C₁) / (Real.log 2) ^ 2) * (Real.log ‖z‖) ^ 2 *
              ((2 : ℝ) ^ m) ^ (ρ - p + η) := by ring
    have hterm3 :
        (‖c‖ ^ p / p) * ∑ a ∈ S m, w m a * (‖z - a‖ ^ (-p) + ‖z + c - a‖ ^ (-p)) ≤
          ((16 / ((1 - p) * (Real.log 2) ^ 2)) * (‖c‖ ^ p / p) * C₁) *
            (Real.log ‖z‖) ^ 2 * ((2 : ℝ) ^ m) ^ (ρ - p + η) := by
      obtain ⟨hza_ne, hPsi_le⟩ := hFm_prop m ‖z‖ ⟨hzm_lo, hzm_hi⟩ hz_notFm
      have hsum_le :
          ∑ a ∈ S m, w m a * (‖z - a‖ ^ (-p) + ‖z + c - a‖ ^ (-p)) ≤
            ∑ a ∈ S m, w m a * (|‖z‖ - ‖a‖| ^ (-p) + |‖z‖ - ‖a - c‖| ^ (-p)) := by
        refine Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ (hw m a ha)
        have h1 : ‖z - a‖ ^ (-p) ≤ |‖z‖ - ‖a‖| ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr (hza_ne a ha).1))
            (abs_norm_sub_norm_le z a) (by linarith)
        have h2 : ‖z + c - a‖ ^ (-p) ≤ |‖z‖ - ‖a - c‖| ^ (-p) := by
          rw [show z + c - a = z - (a - c) by ring]
          exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr (hza_ne a ha).2))
            (abs_norm_sub_norm_le z (a - c)) (by linarith)
        exact add_le_add h1 h2
      have hW_bd : ∑ a ∈ S m, w m a * (‖z - a‖ ^ (-p) + ‖z + c - a‖ ^ (-p)) ≤
          ((16 / ((1 - p) * (Real.log 2) ^ 2)) * C₁) * (Real.log ‖z‖) ^ 2 *
            ((2 : ℝ) ^ m) ^ (ρ - p + η) := by
        calc ∑ a ∈ S m, w m a * (‖z - a‖ ^ (-p) + ‖z + c - a‖ ^ (-p))
            ≤ 4 * ((m : ℝ) + 1) ^ 2 / (1 - p) * W * ((2 : ℝ) ^ m) ^ (-p) :=
              hsum_le.trans hPsi_le
          _ ≤ 4 * ((4 / (Real.log 2) ^ 2) * (Real.log ‖z‖) ^ 2) / (1 - p) *
                (C₁ * ((2 : ℝ) ^ m) ^ (ρ + η)) * ((2 : ℝ) ^ m) ^ (-p) := by
              gcongr
          _ = (16 / ((1 - p) * (Real.log 2) ^ 2)) * C₁ * (Real.log ‖z‖) ^ 2 *
                ((2 : ℝ) ^ m) ^ (ρ - p + η) := by
              rw [← hrpow_id]; ring
      exact (mul_le_mul_of_nonneg_left hW_bd (by positivity)).trans_eq (by ring)
    have hA_nn : 0 ≤ A_const := by dsimp only [A_const]; positivity
    calc |Real.log ‖f (z + c) / f z‖|
        ≤ A_const * (Real.log ‖z‖) ^ 2 * ((2 : ℝ) ^ m) ^ (ρ - p + η) := by
          refine hmast.trans ((add_le_add (add_le_add hterm1 hterm2) hterm3).trans_eq ?_)
          dsimp only [A_const]; ring
      _ ≤ A_const * (Real.log ‖z‖) ^ 2 * ((2 : ℝ) ^ (ρ + η + 1) * ‖z‖ ^ (ρ - p + η)) :=
          mul_le_mul_of_nonneg_left h2m_rp_le (mul_nonneg hA_nn (sq_nonneg _))
      _ = C₂ * (Real.log ‖z‖) ^ 2 * ‖z‖ ^ (ρ - p + η) := by dsimp only [C₂]; ring
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
    ((tendsto_log_sq_div_rpow hη_pos C₂).eventually (Iic_mem_nhds zero_lt_one))
  let m₀ : ℕ := max m₁ (⌈R₀⌉₊ + 1)
  have hm₁_m₀ : m₁ ≤ m₀ := le_max_left _ _
  have hR₀_pow : R₀ ≤ (2 : ℝ) ^ m₀ := by
    have h1 : R₀ ≤ (m₀ : ℝ) :=
      (Nat.le_ceil R₀).trans (by exact_mod_cast (Nat.le_succ _).trans (le_max_right m₁ _))
    exact h1.trans (by exact_mod_cast Nat.lt_two_pow_self.le)
  let E : Set ℝ := E₀ ∪ Set.Ioc (1 : ℝ) ((2 : ℝ) ^ m₀) ∪ ⋃ k : ℕ, Fm (m₀ + k)
  have hE_sub : E ⊆ Set.Ioi 1 := by
    intro r hr
    rcases hr with (hr0 | hr1) | hr2
    · exact hr0.2
    · exact hr1.1
    · obtain ⟨k, hkr⟩ := Set.mem_iUnion.mp hr2
      have hpow : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (m₀ + k) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact Set.mem_Ioi.mpr (by linarith [(hFm_sub (m₀ + k) hkr).1])
  have hE_meas : MeasurableSet E :=
    (hE₀_meas.union measurableSet_Ioc).union (MeasurableSet.iUnion fun k ↦ hFm_meas (m₀ + k))
  have hE₂_log : MeasureTheory.HasFiniteLogMeasure (⋃ k : ℕ, Fm (m₀ + k)) :=
    MeasureTheory.HasFiniteLogMeasure.iUnion_of_summable (summable_one_div_add_sq m₀)
      fun k ↦ hFm_log (m₀ + k)
  have hE_log : MeasureTheory.HasFiniteLogMeasure E :=
    (hE₀_log.union (MeasureTheory.hasFiniteLogMeasure_Ioc 1 ((2 : ℝ) ^ m₀))).union hE₂_log
  refine ⟨E, hE_sub, hE_meas, hE_log, fun z hz1 hz_notE ↦ ?_⟩
  have hz_notE₀ : ‖z‖ ∉ E₀ := fun h ↦ hz_notE (Or.inl (Or.inl h))
  have hz_notE₁ : ‖z‖ ∉ Set.Ioc (1 : ℝ) ((2 : ℝ) ^ m₀) := fun h ↦ hz_notE (Or.inl (Or.inr h))
  have hz_notE₂ : ‖z‖ ∉ ⋃ k : ℕ, Fm (m₀ + k) := fun h ↦ hz_notE (Or.inr h)
  have hz_good : AnalyticAt ℂ f (z + c) ∧ f (z + c) ≠ 0 ∧ AnalyticAt ℂ f z ∧ f z ≠ 0 := by
    by_contra hbad
    exact hz_notE₀ ⟨⟨z, hbad, rfl⟩, hz1⟩
  refine ⟨hz_good.1, hz_good.2.1, hz_good.2.2.1, hz_good.2.2.2, ?_⟩
  have hz_gt_m₀ : (2 : ℝ) ^ m₀ < ‖z‖ := by
    by_contra! hle
    exact hz_notE₁ ⟨hz1, hle⟩
  have hex_pow : ∃ n : ℕ, ‖z‖ < (2 : ℝ) ^ n :=
    let ⟨n, hn⟩ := exists_nat_gt ‖z‖; ⟨n, hn.trans_le (by exact_mod_cast Nat.lt_two_pow_self.le)⟩
  let n : ℕ := Nat.find hex_pow
  have hn_gt : ‖z‖ < (2 : ℝ) ^ n := Nat.find_spec hex_pow
  have hm₀_lt_n : m₀ < n := by
    by_contra! hle
    have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ m₀ := pow_le_pow_right₀ (by norm_num) hle
    linarith
  let m : ℕ := n - 1
  have hm₀_m : m₀ ≤ m := by omega
  have hm_succ : m + 1 = n := by omega
  have hzm_lo : (2 : ℝ) ^ m ≤ ‖z‖ := by
    by_contra! hlt
    exact Nat.find_min hex_pow (by omega : m < n) hlt
  have hzm_hi : ‖z‖ ≤ (2 : ℝ) ^ (m + 1) := (hm_succ ▸ hn_gt).le
  have hz_notFm : ‖z‖ ∉ Fm m := fun hmem ↦ by
    apply hz_notE₂
    refine Set.mem_iUnion.mpr ⟨m - m₀, ?_⟩
    simpa [Nat.add_sub_cancel' hm₀_m] using hmem
  have hlog_bd := hbound_m m (hm₁_m₀.trans hm₀_m) z hzm_lo hzm_hi hz_notFm
    hz_good.1 hz_good.2.1 hz_good.2.2.1 hz_good.2.2.2
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz1
  have hzη_pos : 0 < ‖z‖ ^ η := Real.rpow_pos_of_pos hz_pos η
  have hC₂_log_le : C₂ * (Real.log ‖z‖) ^ 2 ≤ ‖z‖ ^ η :=
    (div_le_one hzη_pos).mp (hR₀ ‖z‖ (hR₀_pow.trans hz_gt_m₀.le))
  have hpow_le_eps : ‖z‖ ^ η * ‖z‖ ^ (ρ - p + η) ≤ ‖z‖ ^ (ρ - 1 + ε) := by
    rw [← Real.rpow_add hz_pos]
    refine Real.rpow_le_rpow_of_exponent_le hz1.le ?_
    dsimp only [p, η, ε']
    linarith [min_le_left ε (1 : ℝ)]
  have habs_le : |Real.log ‖f (z + c) / f z‖| ≤ ‖z‖ ^ (ρ - 1 + ε) :=
    hlog_bd.trans ((mul_le_mul_of_nonneg_right hC₂_log_le
      (Real.rpow_nonneg hz_pos.le _)).trans hpow_le_eps)
  have hnorm_pos : 0 < ‖f (z + c) / f z‖ :=
    norm_pos_iff.mpr (div_ne_zero hz_good.2.1 hz_good.2.2.2)
  obtain ⟨hlog_lo, hlog_hi⟩ := abs_le.mp habs_le
  refine ⟨?_, ?_⟩
  · simpa only [Real.exp_log hnorm_pos] using Real.exp_le_exp.mpr hlog_lo
  · simpa only [Real.exp_log hnorm_pos] using Real.exp_le_exp.mpr hlog_hi

/-- **Chiang–Feng pointwise difference-quotient sandwich (two shifts)**: for every meromorphic
function `f : ℂ → ℂ` not codiscretely zero of finite Nevanlinna order `nevanlinnaOrder f < ⊤`,
any shifts `c₁, c₂ : ℂ`, and every `ε > 0`, there exists a measurable subset `E ⊆ Set.Ioi 1` of
finite logarithmic measure such that for every `z : ℂ` with `1 < ‖z‖` and `‖z‖ ∉ E`, both
`f (z + c₁)` and `f (z + c₂)` are analytic and nonzero and satisfy
`Real.exp (-‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε)) ≤ ‖f (z + c₁) / f (z + c₂)‖` and
`‖f (z + c₁) / f (z + c₂)‖ ≤ Real.exp (‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε))`. -/
theorem exists_hasFiniteLogMeasure_norm_shift_div_shift_le
    {f : ℂ → ℂ} (hf : Meromorphic f) (hne : ¬ (f =ᶠ[codiscrete ℂ] 0))
    (hfin : nevanlinnaOrder f < ⊤) (c₁ c₂ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi 1 ∧ MeasurableSet E ∧ MeasureTheory.HasFiniteLogMeasure E ∧
      ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ∉ E →
        AnalyticAt ℂ f (z + c₁) ∧ f (z + c₁) ≠ 0 ∧
          AnalyticAt ℂ f (z + c₂) ∧ f (z + c₂) ≠ 0 ∧
          Real.exp (-‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε)) ≤
            ‖f (z + c₁) / f (z + c₂)‖ ∧
          ‖f (z + c₁) / f (z + c₂)‖ ≤
            Real.exp (‖z‖ ^ ((nevanlinnaOrder f).toReal - 1 + ε)) := by
  let g : ℂ → ℂ := fun z ↦ f (z + c₂)
  have hg : Meromorphic g := Meromorphic.meromorphic_fun_comp_add_const_iff_meromorphic.mpr hf
  have hgne : ¬ (g =ᶠ[codiscrete ℂ] 0) := fun hg0 ↦ by
    have hf0 : f =ᶠ[codiscrete ℂ] 0 :=
      (eventually_codiscrete_comp_add (-c₂) hg0).mono fun z hz ↦ by
        simpa [g, sub_add_cancel] using hz
    exact hne hf0
  have hord : nevanlinnaOrder g = nevanlinnaOrder f := nevanlinnaOrder_shift hf c₂
  have hfin_g : nevanlinnaOrder g < ⊤ := hord ▸ hfin
  obtain ⟨E, hE_sub, hE_meas, hE_log, hE_bd⟩ :=
    exists_hasFiniteLogMeasure_norm_shift_div_le hg hgne hfin_g (c₁ - c₂) hε
  refine ⟨E, hE_sub, hE_meas, hE_log, fun z hz1 hz_not ↦ ?_⟩
  obtain ⟨ha1, hne1, ha2, hne2, hlo, hhi⟩ := hE_bd z hz1 hz_not
  have hf_eq : (fun u : ℂ ↦ g (u - c₂)) = f := funext fun u ↦ by simp [g]
  have ha1' : AnalyticAt ℂ f (z + c₁) := hf_eq ▸
    (ha1.comp_of_eq (analyticAt_id.sub analyticAt_const) (by ring))
  have hne1' : f (z + c₁) ≠ 0 := by
    simpa [g, add_assoc] using hne1
  have ha2' : AnalyticAt ℂ f (z + c₂) := hf_eq ▸
    (ha2.comp_of_eq (analyticAt_id.sub analyticAt_const) (by ring))
  have hdiv : g (z + (c₁ - c₂)) / g z = f (z + c₁) / f (z + c₂) := by
    simp [g, add_assoc]
  rw [hord, hdiv] at hlo hhi
  exact ⟨ha1', hne1', ha2', hne2, hlo, hhi⟩

end ValueDistribution
