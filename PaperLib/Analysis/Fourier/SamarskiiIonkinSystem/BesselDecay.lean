/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.SamarskiiIonkinSystem.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Samarskii--Ionkin System: Sobolev-Regularity Bessel Decay Bounds and Frequency Sum

For a real parameter `β ≠ -1`, this module establishes Bessel-type `ℓ²` decay bounds for the
Samarskii--Ionkin expansion coefficients `c_n(v) = ∫_0^1 v(x) Y_n(x) dx` under sharp one-dimensional
Sobolev / absolute-continuity regularity (`v ∈ C^{m-1}([0, 1])` with `v^{(m-1)}` absolutely
continuous on `[0, 1]` and `v^{(m)} ∈ L²(0, 1)`) and compatible non-local boundary conditions,
together with smooth `ContDiff ℝ` corollaries and the exact inverse-square frequency sum
`∑' k, (λ_{k+1})⁻² = 1 / 24`.

## Main declarations

* `Fourier.bessel_cos_freq_succ_le_of_memLp`, `Fourier.bessel_sin_freq_succ_le_of_memLp`
  (together with `summable_*` and `tsum_*_le_*` projections):
  Bessel's inequality on `L²(0, 1)` for `{cos(λ_{k+1} x)}` and `{sin(λ_{k+1} x)}`.
* `Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq_le_of_ac_Icc`,
  `Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_le_of_ac_Icc`,
  `Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_le_of_ac_Icc`,
  `Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq_le_of_ac_Icc`
  (and `*_of_sobolev` corollaries):
  even- and odd-order `ℓ²` decay bounds on `[0, 1]` via `iteratedDerivWithin ... (Set.Icc 0 1)`
  under absolute continuity of lower derivatives and `L²(0, 1)` top derivative.
* `Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq_le_of_ac`,
  `Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_le_of_ac`,
  `Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_le_of_ac`,
  `Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq_le_of_ac`,
  and smooth `ContDiff ℝ` corollaries:
  global `iteratedDeriv` versions.
* `Fourier.tsum_inv_sq_samarskiiIonkinFreq`,
  `Fourier.tsum_one_div_samarskiiIonkinFreq_succ_sq`:
  exact evaluation `∑' k, (λ_{k+1})⁻² = 1 / 24`.

## References

* G. Yu. Mehdiyeva, Y. T. Mehraliyev, E. I. Azizbayov, *Nonlinear inverse problem for
  identifying a coefficient of the lowest term in hyperbolic equation with nonlocal conditions*,
  arXiv:2110.15578 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set intervalIntegral
open scoped ENNReal Interval Real Topology

namespace Fourier

/-! ### 1. Bessel's Inequality on `L²(0, 1)` for Harmonic Cosine and Sine Modes -/

private lemma integral_sq_eq_eLpNorm_two_toReal_sq {w : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict (Set.Icc 0 1))) :
    ∫ x in (0 : ℝ)..1, w x ^ 2 =
      (eLpNorm w 2 (volume.restrict (Set.Icc 0 1))).toReal ^ 2 := by
  have h1 : ∫ x in (0 : ℝ)..1, w x ^ 2 = ∫ x in Set.Icc 0 1, w x ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_set Ioc_ae_eq_Icc
  have hnonneg : 0 ≤ ∫ x in Set.Icc 0 1, w x ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have henorm : eLpNorm w 2 (volume.restrict (Set.Icc 0 1)) ^ (2 : ℝ) =
      ‖∫ x in Set.Icc 0 1, w x ^ 2‖ₑ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      RCLike.ofReal_real_eq_id, id_eq] using
      hw.eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ) two_ne_zero ENNReal.ofNat_ne_top
  have htoReal := congrArg ENNReal.toReal henorm
  rw [← ENNReal.toReal_rpow, Real.rpow_two, Real.eNorm_eq_ofReal hnonneg,
    ENNReal.toReal_ofReal hnonneg] at htoReal
  linarith

private lemma bessel_orthonormal_sum_sq_le_of_memLp {w : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict (Set.Icc 0 1)))
    (e : ℕ → ℝ → ℝ) (he : ∀ k, Continuous (e k))
    (horth : ∀ j k : ℕ, ∫ x in (0 : ℝ)..1, e j x * e k x = if j = k then 1 else 0) (N : ℕ) :
    ∑ k ∈ Finset.range N, (∫ x in (0 : ℝ)..1, w x * e k x) ^ 2 ≤ ∫ x in (0 : ℝ)..1, w x ^ 2 := by
  have hw_ioc : MemLp w 2 (volume.restrict (Set.Ioc 0 1)) := by
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hint_w1 : IntervalIntegrable w volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hw_ioc.integrable one_le_two)
  have hint_w2 : IntervalIntegrable (fun x ↦ w x ^ 2) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hw_ioc.integrable_sq
  let c : ℕ → ℝ := fun k ↦ ∫ x in (0 : ℝ)..1, w x * e k x
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..1, (w x - ∑ k ∈ Finset.range N, c k * e k x) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  have hexp : ∀ x : ℝ, (w x - ∑ k ∈ Finset.range N, c k * e k x) ^ 2 =
      w x ^ 2 - 2 * ∑ k ∈ Finset.range N, c k * (w x * e k x) +
        ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (c j * c k) * (e j x * e k x) := by
    intro x
    rw [sub_sq, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hexp] at hnonneg
  have hint_cwe : ∀ k : ℕ, IntervalIntegrable (fun x ↦ c k * (w x * e k x)) volume 0 1 :=
    fun k ↦ (hint_w1.mul_continuousOn (he k).continuousOn).const_mul (c k)
  have hint_we : IntervalIntegrable
      (fun x ↦ 2 * ∑ k ∈ Finset.range N, c k * (w x * e k x)) volume 0 1 := by
    have hsum_int := (IntervalIntegrable.sum (Finset.range N) fun k _ ↦ hint_cwe k).const_mul 2
    simpa only [Finset.sum_apply] using hsum_int
  have hint_ee : IntervalIntegrable
      (fun x ↦ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, (c j * c k) * (e j x * e k x))
      volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_add (hint_w2.sub hint_we) hint_ee,
    intervalIntegral.integral_sub hint_w2 hint_we,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun k _ ↦ hint_cwe k),
    intervalIntegral.integral_finsetSum
      (f := fun j x ↦ ∑ k ∈ Finset.range N, (c j * c k) * (e j x * e k x))
      (fun j _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1)] at hnonneg
  have hdiag : (∑ j ∈ Finset.range N, ∫ x in (0 : ℝ)..1,
      ∑ k ∈ Finset.range N, (c j * c k) * (e j x * e k x)) =
      ∑ k ∈ Finset.range N, c k ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [intervalIntegral.integral_finsetSum (f := fun k x ↦ (c j * c k) * (e j x * e k x))
      (fun k _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp_rw [intervalIntegral.integral_const_mul, horth]
    simp [Finset.mem_range.mp hj, sq]
  have hcross : (∑ k ∈ Finset.range N, ∫ x in (0 : ℝ)..1, c k * (w x * e k x)) =
      ∑ k ∈ Finset.range N, c k ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    dsimp only [c]
    ring
  rw [hdiag, hcross] at hnonneg
  linarith

private lemma bessel_half_norm_le_of_memLp {w : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict (Set.Icc 0 1)))
    (φ : ℕ → ℝ → ℝ) (hφ : ∀ k, Continuous (φ k))
    (horth : ∀ j k : ℕ, ∫ x in (0 : ℝ)..1, φ j x * φ k x = if j = k then 1 / 2 else 0) :
    Summable (fun k : ℕ ↦ (∫ x in (0 : ℝ)..1, w x * φ k x) ^ 2) ∧
    (∑' k : ℕ, (∫ x in (0 : ℝ)..1, w x * φ k x) ^ 2) ≤
      (1 / 2) * (eLpNorm w 2 (volume.restrict (Set.Icc 0 1))).toReal ^ 2 ∧
    (∑' k : ℕ, (∫ x in (0 : ℝ)..1, w x * φ k x) ^ 2) ≤
      (1 / 2) * ∫ x in (0 : ℝ)..1, w x ^ 2 := by
  let e : ℕ → ℝ → ℝ := fun k x ↦ Real.sqrt 2 * φ k x
  have he_orth : ∀ j k : ℕ, ∫ x in (0 : ℝ)..1, e j x * e k x = if j = k then 1 else 0 := by
    intro j k
    have hrew : (fun x : ℝ ↦ e j x * e k x) = fun x ↦ 2 * (φ j x * φ k x) := by
      ext x
      dsimp only [e]
      calc Real.sqrt 2 * φ j x * (Real.sqrt 2 * φ k x)
          = (Real.sqrt 2 * Real.sqrt 2) * (φ j x * φ k x) := by ring
        _ = 2 * (φ j x * φ k x) := by rw [Real.mul_self_sqrt (by norm_num)]
    rw [hrew, intervalIntegral.integral_const_mul, horth]
    split_ifs <;> ring
  have hpart := bessel_orthonormal_sum_sq_le_of_memLp hw e (fun k ↦ by dsimp only [e]; fun_prop)
    he_orth
  have hsq : ∀ k : ℕ, (∫ x in (0 : ℝ)..1, w x * e k x) ^ 2 =
      2 * (∫ x in (0 : ℝ)..1, w x * φ k x) ^ 2 := by
    intro k
    have hck : ∫ x in (0 : ℝ)..1, w x * e k x =
        Real.sqrt 2 * ∫ x in (0 : ℝ)..1, w x * φ k x := by
      dsimp only [e]
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hck, mul_pow, Real.sq_sqrt (by norm_num)]
  have hpart' : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (∫ x in (0 : ℝ)..1, w x * φ k x) ^ 2 ≤
        (1 / 2) * ∫ x in (0 : ℝ)..1, w x ^ 2 := by
    intro N
    have hN := hpart N
    simp_rw [hsq, ← Finset.mul_sum] at hN
    linarith
  have hsum : Summable (fun k : ℕ ↦ (∫ x in (0 : ℝ)..1, w x * φ k x) ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hpart'
  have hle_int : (∑' k : ℕ, (∫ x in (0 : ℝ)..1, w x * φ k x) ^ 2) ≤
      (1 / 2) * ∫ x in (0 : ℝ)..1, w x ^ 2 :=
    hsum.tsum_le_of_sum_range_le hpart'
  have hle_lp : (∑' k : ℕ, (∫ x in (0 : ℝ)..1, w x * φ k x) ^ 2) ≤
      (1 / 2) * (eLpNorm w 2 (volume.restrict (Set.Icc 0 1))).toReal ^ 2 := by
    rwa [← integral_sq_eq_eLpNorm_two_toReal_sq hw]
  exact ⟨hsum, hle_lp, hle_int⟩

/-- **Bessel's inequality for `{cos(λ_{k+1} x)}` on `L²(0, 1)`.** For every
`w ∈ L²([0, 1])`, the squared cosine projections are summable with sum at most
`(1 / 2) ‖w‖_{L²([0, 1])}² = (1 / 2) ∫_0^1 w(x)² dx`. -/
theorem bessel_cos_freq_succ_le_of_memLp {w : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict (Set.Icc 0 1))) :
    Summable (fun k : ℕ ↦
      (∫ x in (0 : ℝ)..1, w x * Real.cos (samarskiiIonkinFreq (k + 1) * x)) ^ 2) ∧
    (∑' k : ℕ,
      (∫ x in (0 : ℝ)..1, w x * Real.cos (samarskiiIonkinFreq (k + 1) * x)) ^ 2) ≤
      (1 / 2) * (eLpNorm w 2 (volume.restrict (Set.Icc 0 1))).toReal ^ 2 ∧
    (∑' k : ℕ,
      (∫ x in (0 : ℝ)..1, w x * Real.cos (samarskiiIonkinFreq (k + 1) * x)) ^ 2) ≤
      (1 / 2) * ∫ x in (0 : ℝ)..1, w x ^ 2 :=
  bessel_half_norm_le_of_memLp hw
    (fun k x ↦ Real.cos (samarskiiIonkinFreq (k + 1) * x))
    (fun _ ↦ by fun_prop)
    integral_cos_samarskiiIonkinFreq_succ_mul_cos

/-- **Bessel's inequality for `{sin(λ_{k+1} x)}` on `L²(0, 1)`.** For every
`w ∈ L²([0, 1])`, the squared sine projections are summable with sum at most
`(1 / 2) ‖w‖_{L²([0, 1])}² = (1 / 2) ∫_0^1 w(x)² dx`. -/
theorem bessel_sin_freq_succ_le_of_memLp {w : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict (Set.Icc 0 1))) :
    Summable (fun k : ℕ ↦
      (∫ x in (0 : ℝ)..1, w x * Real.sin (samarskiiIonkinFreq (k + 1) * x)) ^ 2) ∧
    (∑' k : ℕ,
      (∫ x in (0 : ℝ)..1, w x * Real.sin (samarskiiIonkinFreq (k + 1) * x)) ^ 2) ≤
      (1 / 2) * (eLpNorm w 2 (volume.restrict (Set.Icc 0 1))).toReal ^ 2 ∧
    (∑' k : ℕ,
      (∫ x in (0 : ℝ)..1, w x * Real.sin (samarskiiIonkinFreq (k + 1) * x)) ^ 2) ≤
      (1 / 2) * ∫ x in (0 : ℝ)..1, w x ^ 2 :=
  bessel_half_norm_le_of_memLp hw
    (fun k x ↦ Real.sin (samarskiiIonkinFreq (k + 1) * x))
    (fun _ ↦ by fun_prop)
    integral_sin_samarskiiIonkinFreq_succ_mul_sin

/-- Summability of the squared cosine projections onto `{cos(λ_{k+1} x)}` for `w ∈ L²([0, 1])`. -/
theorem summable_cos_freq_succ_sq_of_memLp {w : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict (Set.Icc 0 1))) :
    Summable (fun k : ℕ ↦
      (∫ x in (0 : ℝ)..1, w x * Real.cos (samarskiiIonkinFreq (k + 1) * x)) ^ 2) :=
  (bessel_cos_freq_succ_le_of_memLp hw).1

/-- **Bessel's inequality (`L²`-norm form) for `{cos(λ_{k+1} x)}`.** -/
theorem tsum_cos_freq_succ_sq_le_eLpNorm_of_memLp {w : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict (Set.Icc 0 1))) :
    (∑' k : ℕ,
      (∫ x in (0 : ℝ)..1, w x * Real.cos (samarskiiIonkinFreq (k + 1) * x)) ^ 2) ≤
      (1 / 2) * (eLpNorm w 2 (volume.restrict (Set.Icc 0 1))).toReal ^ 2 :=
  (bessel_cos_freq_succ_le_of_memLp hw).2.1

/-- **Bessel's inequality (integral form) for `{cos(λ_{k+1} x)}`.** -/
theorem tsum_cos_freq_succ_sq_le_of_memLp {w : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict (Set.Icc 0 1))) :
    (∑' k : ℕ,
      (∫ x in (0 : ℝ)..1, w x * Real.cos (samarskiiIonkinFreq (k + 1) * x)) ^ 2) ≤
      (1 / 2) * ∫ x in (0 : ℝ)..1, w x ^ 2 :=
  (bessel_cos_freq_succ_le_of_memLp hw).2.2

/-- Summability of the squared sine projections onto `{sin(λ_{k+1} x)}` for `w ∈ L²([0, 1])`. -/
theorem summable_sin_freq_succ_sq_of_memLp {w : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict (Set.Icc 0 1))) :
    Summable (fun k : ℕ ↦
      (∫ x in (0 : ℝ)..1, w x * Real.sin (samarskiiIonkinFreq (k + 1) * x)) ^ 2) :=
  (bessel_sin_freq_succ_le_of_memLp hw).1

/-- **Bessel's inequality (`L²`-norm form) for `{sin(λ_{k+1} x)}`.** -/
theorem tsum_sin_freq_succ_sq_le_eLpNorm_of_memLp {w : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict (Set.Icc 0 1))) :
    (∑' k : ℕ,
      (∫ x in (0 : ℝ)..1, w x * Real.sin (samarskiiIonkinFreq (k + 1) * x)) ^ 2) ≤
      (1 / 2) * (eLpNorm w 2 (volume.restrict (Set.Icc 0 1))).toReal ^ 2 :=
  (bessel_sin_freq_succ_le_of_memLp hw).2.1

/-- **Bessel's inequality (integral form) for `{sin(λ_{k+1} x)}`.** -/
theorem tsum_sin_freq_succ_sq_le_of_memLp {w : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict (Set.Icc 0 1))) :
    (∑' k : ℕ,
      (∫ x in (0 : ℝ)..1, w x * Real.sin (samarskiiIonkinFreq (k + 1) * x)) ^ 2) ≤
      (1 / 2) * ∫ x in (0 : ℝ)..1, w x ^ 2 :=
  (bessel_sin_freq_succ_le_of_memLp hw).2.2

/-! ### 2. Abstract Absolutely Continuous Chain Integration by Parts -/

private lemma hasDerivAt_cos_mul (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (a * t)) (-a * Real.sin (a * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  convert hlin.cos using 1
  ring

private lemma hasDerivAt_sin_mul (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (a * Real.cos (a * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  convert hlin.sin using 1
  ring

private lemma ae_ne_one : ∀ᵐ x : ℝ, x ≠ 1 := by
  rw [ae_iff]
  simp

private lemma ae_deriv_on_uIoc_of_Ioo {u u' : ℝ → ℝ}
    (h : ∀ x ∈ Set.Ioo 0 1, deriv u x = u' x) :
    ∀ᵐ x : ℝ, x ∈ uIoc 0 1 → deriv u x = u' x := by
  filter_upwards [ae_ne_one] with x hne hx
  rw [uIoc_of_le zero_le_one] at hx
  exact h x ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩

private lemma ibp_cos_ac {u u' : ℝ → ℝ} (hu : AbsolutelyContinuousOnInterval u 0 1)
    (hu' : ∀ᵐ x : ℝ, x ∈ uIoc 0 1 → deriv u x = u' x) (k : ℕ) :
    ∫ x in (0 : ℝ)..1, u x * Real.cos (samarskiiIonkinFreq (k + 1) * x) =
      -(1 / samarskiiIonkinFreq (k + 1)) *
        ∫ x in (0 : ℝ)..1, u' x * Real.sin (samarskiiIonkinFreq (k + 1) * x) := by
  set lam := samarskiiIonkinFreq (k + 1)
  have hlam : lam ≠ 0 := samarskiiIonkinFreq_succ_ne_zero k
  let G : ℝ → ℝ := fun t ↦ Real.sin (lam * t) / lam
  have hG_ac : AbsolutelyContinuousOnInterval G 0 1 :=
    ((by fun_prop : ContDiff ℝ 1 G).contDiffOn).absolutelyContinuousOnInterval
  have hG_deriv : deriv G = fun x ↦ Real.cos (lam * x) := by
    ext x
    refine HasDerivAt.deriv ?_
    dsimp only [G]
    convert (hasDerivAt_sin_mul lam x).div_const lam using 1
    field_simp [hlam]
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hu hG_ac
  rw [hG_deriv] at hibp
  have hG1 : G 1 = 0 := by
    dsimp only [G, lam]
    rw [mul_one, sin_samarskiiIonkinFreq, zero_div]
  have hG0 : G 0 = 0 := by
    dsimp only [G]
    rw [mul_zero, Real.sin_zero, zero_div]
  have hcongr : ∫ x in (0 : ℝ)..1, deriv u x * G x =
      (1 / lam) * ∫ x in (0 : ℝ)..1, u' x * Real.sin (lam * x) := by
    calc ∫ x in (0 : ℝ)..1, deriv u x * G x
        = ∫ x in (0 : ℝ)..1, u' x * G x := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [hu'] with x hx hmem
          rw [hx hmem]
      _ = (1 / lam) * ∫ x in (0 : ℝ)..1, u' x * Real.sin (lam * x) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          dsimp only [G]
          ring
  rw [hG1, hG0, mul_zero, mul_zero, sub_zero, hcongr] at hibp
  linarith

private lemma ibp_sin_ac {u u' : ℝ → ℝ} (hu : AbsolutelyContinuousOnInterval u 0 1)
    (hu' : ∀ᵐ x : ℝ, x ∈ uIoc 0 1 → deriv u x = u' x) (hbd : u 0 = u 1) (k : ℕ) :
    ∫ x in (0 : ℝ)..1, u x * Real.sin (samarskiiIonkinFreq (k + 1) * x) =
      (1 / samarskiiIonkinFreq (k + 1)) *
        ∫ x in (0 : ℝ)..1, u' x * Real.cos (samarskiiIonkinFreq (k + 1) * x) := by
  set lam := samarskiiIonkinFreq (k + 1)
  have hlam : lam ≠ 0 := samarskiiIonkinFreq_succ_ne_zero k
  let G : ℝ → ℝ := fun t ↦ -Real.cos (lam * t) / lam
  have hG_ac : AbsolutelyContinuousOnInterval G 0 1 :=
    ((by fun_prop : ContDiff ℝ 1 G).contDiffOn).absolutelyContinuousOnInterval
  have hG_deriv : deriv G = fun x ↦ Real.sin (lam * x) := by
    ext x
    refine HasDerivAt.deriv ?_
    dsimp only [G]
    convert ((hasDerivAt_cos_mul lam x).neg).div_const lam using 1
    field_simp [hlam]
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hu hG_ac
  rw [hG_deriv] at hibp
  have hbd' : u 1 * G 1 - u 0 * G 0 = 0 := by
    dsimp only [G, lam]
    rw [mul_one, cos_samarskiiIonkinFreq, mul_zero, Real.cos_zero, hbd, sub_self]
  have hcongr : ∫ x in (0 : ℝ)..1, deriv u x * G x =
      -(1 / lam) * ∫ x in (0 : ℝ)..1, u' x * Real.cos (lam * x) := by
    calc ∫ x in (0 : ℝ)..1, deriv u x * G x
        = ∫ x in (0 : ℝ)..1, u' x * G x := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [hu'] with x hx hmem
          rw [hx hmem]
      _ = -(1 / lam) * ∫ x in (0 : ℝ)..1, u' x * Real.cos (lam * x) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          dsimp only [G]
          ring
  rw [hbd', hcongr] at hibp
  linarith

private lemma chain_cos_two_mul {f : ℕ → ℝ → ℝ} (i : ℕ)
    (hac : ∀ m < 2 * i, AbsolutelyContinuousOnInterval (f m) 0 1)
    (hderiv : ∀ m < 2 * i, ∀ x ∈ Set.Ioo 0 1, deriv (f m) x = f (m + 1) x)
    (hodd : ∀ s < i, f (2 * s + 1) 0 = f (2 * s + 1) 1) (k : ℕ) :
    samarskiiIonkinFreq (k + 1) ^ (2 * i) *
        (∫ x in (0 : ℝ)..1, f 0 x * Real.cos (samarskiiIonkinFreq (k + 1) * x)) =
      (-1 : ℝ) ^ i *
        ∫ x in (0 : ℝ)..1, f (2 * i) x * Real.cos (samarskiiIonkinFreq (k + 1) * x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h0 := ih (fun m hm ↦ hac m (by omega)) (fun m hm ↦ hderiv m (by omega))
      (fun s hs ↦ hodd s (Nat.lt_succ_of_lt hs))
    have hibp1 := ibp_cos_ac (hac (2 * i) (by omega))
      (ae_deriv_on_uIoc_of_Ioo (hderiv (2 * i) (by omega))) k
    have hibp2 := ibp_sin_ac (hac (2 * i + 1) (by omega))
      (ae_deriv_on_uIoc_of_Ioo (hderiv (2 * i + 1) (by omega)))
      (hodd i (Nat.lt_succ_self i)) k
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega] at hibp2
    have hlam : samarskiiIonkinFreq (k + 1) ≠ 0 := samarskiiIonkinFreq_succ_ne_zero k
    have hpow : samarskiiIonkinFreq (k + 1) ^ (2 * (i + 1)) =
        samarskiiIonkinFreq (k + 1) ^ 2 * samarskiiIonkinFreq (k + 1) ^ (2 * i) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, mul_assoc, h0, hibp1, hibp2, pow_succ]
    field_simp [hlam]
    ring

private def chainDualWeighted (β : ℝ) (f : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => f 0 x * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x)
  | m + 1, x =>
    f (m + 1) x * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) -
      ((m + 1 : ℕ) : ℝ) * samarskiiIonkinP β * f m x

private lemma ac_dualWeight (β : ℝ) :
    AbsolutelyContinuousOnInterval
      (fun x : ℝ ↦ 1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) 0 1 :=
  ((by fun_prop : ContDiff ℝ 1
    (fun x : ℝ ↦ 1 - samarskiiIonkinQ β - samarskiiIonkinP β * x)).contDiffOn
    ).absolutelyContinuousOnInterval

private lemma hasDerivAt_dualWeight (β x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 - samarskiiIonkinQ β - samarskiiIonkinP β * t)
      (-samarskiiIonkinP β) x := by
  simpa using ((hasDerivAt_id x).const_mul (samarskiiIonkinP β)).const_sub
    (1 - samarskiiIonkinQ β)

private lemma ac_chainDualWeighted (β : ℝ) {f : ℕ → ℝ → ℝ} {N : ℕ}
    (hac : ∀ m < N, AbsolutelyContinuousOnInterval (f m) 0 1) {m : ℕ} (hm : m < N) :
    AbsolutelyContinuousOnInterval (chainDualWeighted β f m) 0 1 := by
  cases m with
  | zero =>
    exact (hac 0 hm).fun_mul (ac_dualWeight β)
  | succ r =>
    have h1 := (hac (r + 1) hm).fun_mul (ac_dualWeight β)
    have h2 := (hac r (by omega)).const_mul (((r + 1 : ℕ) : ℝ) * samarskiiIonkinP β)
    exact h1.fun_sub h2

private lemma ae_deriv_chainDualWeighted (β : ℝ) {f : ℕ → ℝ → ℝ} {N : ℕ}
    (hac : ∀ m < N, AbsolutelyContinuousOnInterval (f m) 0 1)
    (hderiv : ∀ m < N, ∀ x ∈ Set.Ioo 0 1, deriv (f m) x = f (m + 1) x)
    {m : ℕ} (hm : m < N) :
    ∀ᵐ x : ℝ, x ∈ uIoc 0 1 →
      deriv (chainDualWeighted β f m) x = chainDualWeighted β f (m + 1) x := by
  cases m with
  | zero =>
    filter_upwards [(hac 0 hm).ae_differentiableAt, ae_ne_one] with x hdiff hne hx
    have hx_icc : x ∈ uIcc 0 1 := uIoc_subset_uIcc hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx_ioo : x ∈ Set.Ioo 0 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
    have hf0 : HasDerivAt (f 0) (f 1 x) x :=
      hderiv 0 hm x hx_ioo ▸ (hdiff hx_icc).hasDerivAt
    refine HasDerivAt.deriv ?_
    have h0 : chainDualWeighted β f 0 =
        fun t ↦ f 0 t * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * t) := rfl
    rw [h0]
    convert hf0.mul (hasDerivAt_dualWeight β x) using 1
    dsimp only [chainDualWeighted]
    push_cast
    ring
  | succ r =>
    filter_upwards [(hac (r + 1) hm).ae_differentiableAt,
      (hac r (by omega)).ae_differentiableAt, ae_ne_one] with x hdiff1 hdiff0 hne hx
    have hx_icc : x ∈ uIcc 0 1 := uIoc_subset_uIcc hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx_ioo : x ∈ Set.Ioo 0 1 := ⟨hx.1, lt_of_le_of_ne hx.2 hne⟩
    have hf1 : HasDerivAt (f (r + 1)) (f (r + 2) x) x :=
      hderiv (r + 1) hm x hx_ioo ▸ (hdiff1 hx_icc).hasDerivAt
    have hf0 : HasDerivAt (f r) (f (r + 1) x) x :=
      hderiv r (by omega) x hx_ioo ▸ (hdiff0 hx_icc).hasDerivAt
    refine HasDerivAt.deriv ?_
    have hr1 : chainDualWeighted β f (r + 1) = fun t ↦
        f (r + 1) t * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * t) -
          (((r + 1 : ℕ) : ℝ) * samarskiiIonkinP β) * f r t := rfl
    rw [hr1]
    convert (hf1.mul (hasDerivAt_dualWeight β x)).sub
      (hf0.const_mul (((r + 1 : ℕ) : ℝ) * samarskiiIonkinP β)) using 1
    dsimp only [chainDualWeighted]
    push_cast
    ring

private lemma chainDualWeighted_even_endpoint_eq {β : ℝ} (hβ : β ≠ -1) {f : ℕ → ℝ → ℝ}
    (s : ℕ) (heven : f (2 * s) 0 = β * f (2 * s) 1)
    (hodd : ∀ r < s, f (2 * r + 1) 0 = f (2 * r + 1) 1) :
    chainDualWeighted β f (2 * s) 0 = chainDualWeighted β f (2 * s) 1 := by
  have hw0 : 1 - samarskiiIonkinQ β - samarskiiIonkinP β * 0 =
      samarskiiIonkinP β + samarskiiIonkinQ β := by
    linarith [one_sub_samarskiiIonkinQ_eq_add hβ]
  have hw1 : 1 - samarskiiIonkinQ β - samarskiiIonkinP β * 1 = samarskiiIonkinQ β := by
    linarith [samarskiiIonkinP_add_two_mul_samarskiiIonkinQ hβ]
  have hwb : f (2 * s) 0 * (samarskiiIonkinP β + samarskiiIonkinQ β) =
      f (2 * s) 1 * samarskiiIonkinQ β := by
    calc f (2 * s) 0 * (samarskiiIonkinP β + samarskiiIonkinQ β)
        = (β * f (2 * s) 1) * (samarskiiIonkinP β + samarskiiIonkinQ β) := by rw [heven]
      _ = f (2 * s) 1 * (β * (samarskiiIonkinP β + samarskiiIonkinQ β)) := by ring
      _ = f (2 * s) 1 * samarskiiIonkinQ β := by rw [← samarskiiIonkinQ_eq_beta_mul_add hβ]
  cases s with
  | zero =>
    dsimp only [chainDualWeighted]
    simpa only [Nat.mul_zero, hw0, hw1] using hwb
  | succ r =>
    have hidx : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    rw [hidx]
    dsimp only [chainDualWeighted]
    rw [← hidx, hw0, hw1, hwb, hodd r (Nat.lt_succ_self r)]

private lemma chain_sin_dualWeighted_two_mul {β : ℝ} (hβ : β ≠ -1) {f : ℕ → ℝ → ℝ} (i : ℕ)
    (hac : ∀ m < 2 * i, AbsolutelyContinuousOnInterval (f m) 0 1)
    (hderiv : ∀ m < 2 * i, ∀ x ∈ Set.Ioo 0 1, deriv (f m) x = f (m + 1) x)
    (heven : ∀ s < i, f (2 * s) 0 = β * f (2 * s) 1)
    (hodd : ∀ s < i - 1, f (2 * s + 1) 0 = f (2 * s + 1) 1) (k : ℕ) :
    samarskiiIonkinFreq (k + 1) ^ (2 * i) *
        (∫ x in (0 : ℝ)..1,
          chainDualWeighted β f 0 x * Real.sin (samarskiiIonkinFreq (k + 1) * x)) =
      (-1 : ℝ) ^ i *
        ∫ x in (0 : ℝ)..1,
          chainDualWeighted β f (2 * i) x * Real.sin (samarskiiIonkinFreq (k + 1) * x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h0 := ih (fun m hm ↦ hac m (by omega)) (fun m hm ↦ hderiv m (by omega))
      (fun s hs ↦ heven s (Nat.lt_succ_of_lt hs)) (fun s hs ↦ hodd s (by omega))
    have hibp1 := ibp_sin_ac (ac_chainDualWeighted β hac (m := 2 * i) (by omega))
      (ae_deriv_chainDualWeighted β hac hderiv (m := 2 * i) (by omega))
      (chainDualWeighted_even_endpoint_eq hβ i (heven i (Nat.lt_succ_self i))
        (fun r hr ↦ hodd r (by omega))) k
    have hibp2 := ibp_cos_ac (ac_chainDualWeighted β hac (m := 2 * i + 1) (by omega))
      (ae_deriv_chainDualWeighted β hac hderiv (m := 2 * i + 1) (by omega)) k
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega] at hibp2
    have hlam : samarskiiIonkinFreq (k + 1) ≠ 0 := samarskiiIonkinFreq_succ_ne_zero k
    have hpow : samarskiiIonkinFreq (k + 1) ^ (2 * (i + 1)) =
        samarskiiIonkinFreq (k + 1) ^ 2 * samarskiiIonkinFreq (k + 1) ^ (2 * i) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, mul_assoc, h0, hibp1, hibp2, pow_succ]
    field_simp [hlam]
    ring

private lemma memLp_mul_continuous_Icc {g φ : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Icc 0 1))) (hφ : Continuous φ) :
    MemLp (fun x ↦ g x * φ x) 2 (volume.restrict (Set.Icc 0 1)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.continuousOn : ContinuousOn φ (Set.Icc 0 1))
  refine hg.of_le_mul (c := C) (hg.aestronglyMeasurable.mul hφ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

private lemma memLp_chainDualWeighted_succ (β : ℝ) {g₁ g₀ : ℝ → ℝ} (c : ℝ)
    (hg₁ : MemLp g₁ 2 (volume.restrict (Set.Icc 0 1)))
    (hg₀ : AbsolutelyContinuousOnInterval g₀ 0 1) :
    MemLp (fun x ↦ g₁ x * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) -
      c * samarskiiIonkinP β * g₀ x) 2 (volume.restrict (Set.Icc 0 1)) := by
  have h1 : MemLp (fun x ↦ g₁ x * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x))
      2 (volume.restrict (Set.Icc 0 1)) :=
    memLp_mul_continuous_Icc hg₁ (by fun_prop)
  have hg₀_cont : ContinuousOn g₀ (Set.Icc (0 : ℝ) 1) :=
    uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hg₀.continuousOn
  have hg₀_lp : MemLp g₀ 2 (volume.restrict (Set.Icc 0 1)) :=
    hg₀_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl 2
  have h2 : MemLp (fun x ↦ (c * samarskiiIonkinP β) * g₀ x) 2 (volume.restrict (Set.Icc 0 1)) :=
    hg₀_lp.const_mul (c * samarskiiIonkinP β)
  exact h1.sub h2

private lemma four_mul_sign_pow_mul_sq (n : ℕ) (a : ℝ) :
    (4 * ((-1 : ℝ) ^ n * a)) ^ 2 = 16 * a ^ 2 := by
  have hs : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
  calc (4 * ((-1 : ℝ) ^ n * a)) ^ 2 = 16 * ((-1 : ℝ) ^ n) ^ 2 * a ^ 2 := by ring
    _ = 16 * a ^ 2 := by rw [hs, mul_one]

private lemma odd_coeff_eq_four_mul (β : ℝ) {v : ℝ → ℝ} {f : ℕ → ℝ → ℝ} (hf0 : f 0 = v)
    (k : ℕ) :
    samarskiiIonkinCoeff β v (2 * k + 1) =
      4 * ∫ x in (0 : ℝ)..1, f 0 x * Real.cos (samarskiiIonkinFreq (k + 1) * x) := by
  rw [hf0, samarskiiIonkinCoeff_two_mul_add_one, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

private lemma even_coeff_eq_four_mul (β : ℝ) {v : ℝ → ℝ} {f : ℕ → ℝ → ℝ} (hf0 : f 0 = v)
    (k : ℕ) :
    samarskiiIonkinCoeff β v (2 * (k + 1)) =
      4 * ∫ x in (0 : ℝ)..1,
        chainDualWeighted β f 0 x * Real.sin (samarskiiIonkinFreq (k + 1) * x) := by
  rw [samarskiiIonkinCoeff_two_mul_succ, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  dsimp only [chainDualWeighted]; rw [hf0]; ring

private lemma chain_odd_coeff_even_order_bessel {β : ℝ} {v : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hf0 : f 0 = v) (i : ℕ)
    (hac : ∀ m < 2 * i, AbsolutelyContinuousOnInterval (f m) 0 1)
    (hderiv : ∀ m < 2 * i, ∀ x ∈ Set.Ioo 0 1, deriv (f m) x = f (m + 1) x)
    (hL2 : MemLp (f (2 * i)) 2 (volume.restrict (Set.Icc 0 1)))
    (hodd : ∀ s < i, f (2 * s + 1) 0 = f (2 * s + 1) 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) ∧
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1, (f (2 * i) x) ^ 2 := by
  have hterm : ∀ k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2 =
        16 * (∫ x in (0 : ℝ)..1,
          f (2 * i) x * Real.cos (samarskiiIonkinFreq (k + 1) * x)) ^ 2 := fun k ↦ by
    rw [odd_coeff_eq_four_mul β hf0 k, ← mul_assoc, mul_comm _ 4, mul_assoc,
      chain_cos_two_mul i hac hderiv hodd k, four_mul_sign_pow_mul_sq]
  simp_rw [hterm]
  obtain ⟨hsum, _, hle⟩ := bessel_cos_freq_succ_le_of_memLp hL2
  refine ⟨hsum.mul_left 16, ?_⟩
  rw [tsum_mul_left]; linarith

private lemma chain_even_coeff_even_order_bessel {β : ℝ} (hβ : β ≠ -1) {v : ℝ → ℝ}
    {f : ℕ → ℝ → ℝ} (hf0 : f 0 = v) {i : ℕ} (hi : 1 ≤ i)
    (hac : ∀ m < 2 * i, AbsolutelyContinuousOnInterval (f m) 0 1)
    (hderiv : ∀ m < 2 * i, ∀ x ∈ Set.Ioo 0 1, deriv (f m) x = f (m + 1) x)
    (hL2 : MemLp (f (2 * i)) 2 (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s < i, f (2 * s) 0 = β * f (2 * s) 1)
    (hodd : ∀ s < i - 1, f (2 * s + 1) 0 = f (2 * s + 1) 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) ∧
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1,
        (f (2 * i) x * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) -
          2 * (i : ℝ) * samarskiiIonkinP β * f (2 * i - 1) x) ^ 2 := by
  let W2i : ℝ → ℝ := fun x ↦
    f (2 * i) x * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) -
      2 * (i : ℝ) * samarskiiIonkinP β * f (2 * i - 1) x
  have h2i : chainDualWeighted β f (2 * i) = W2i := by
    ext x
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * i ≠ 0)
    rw [hm]; dsimp only [chainDualWeighted, W2i]
    rw [show m + 1 = 2 * i by omega, show m = 2 * i - 1 by omega]; push_cast; ring
  have hterm : ∀ k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2 =
        16 * (∫ x in (0 : ℝ)..1, W2i x * Real.sin (samarskiiIonkinFreq (k + 1) * x)) ^ 2 :=
    fun k ↦ by
      rw [even_coeff_eq_four_mul β hf0 k, ← mul_assoc, mul_comm _ 4, mul_assoc,
        chain_sin_dualWeighted_two_mul hβ i hac hderiv heven hodd k, h2i,
        four_mul_sign_pow_mul_sq]
  have hW_lp : MemLp W2i 2 (volume.restrict (Set.Icc 0 1)) :=
    memLp_chainDualWeighted_succ β (2 * (i : ℝ)) hL2 (hac (2 * i - 1) (by omega))
  simp_rw [hterm]
  obtain ⟨hsum, _, hle⟩ := bessel_sin_freq_succ_le_of_memLp hW_lp
  refine ⟨hsum.mul_left 16, ?_⟩
  rw [tsum_mul_left]; linarith

private lemma chain_odd_coeff_odd_order_bessel {β : ℝ} {v : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hf0 : f 0 = v) (i : ℕ)
    (hac : ∀ m < 2 * i + 1, AbsolutelyContinuousOnInterval (f m) 0 1)
    (hderiv : ∀ m < 2 * i + 1, ∀ x ∈ Set.Ioo 0 1, deriv (f m) x = f (m + 1) x)
    (hL2 : MemLp (f (2 * i + 1)) 2 (volume.restrict (Set.Icc 0 1)))
    (hodd : ∀ s < i, f (2 * s + 1) 0 = f (2 * s + 1) 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) ∧
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1, (f (2 * i + 1) x) ^ 2 := by
  have hterm : ∀ k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2 =
        16 * (∫ x in (0 : ℝ)..1,
          f (2 * i + 1) x * Real.sin (samarskiiIonkinFreq (k + 1) * x)) ^ 2 := by
    intro k
    have h1 := chain_cos_two_mul i (fun m hm ↦ hac m (by omega))
      (fun m hm ↦ hderiv m (by omega)) hodd k
    have hibp := ibp_cos_ac (hac (2 * i) (by omega))
      (ae_deriv_on_uIoc_of_Ioo (hderiv (2 * i) (by omega))) k
    have hlam : samarskiiIonkinFreq (k + 1) ≠ 0 := samarskiiIonkinFreq_succ_ne_zero k
    have hprod : samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) *
        samarskiiIonkinCoeff β v (2 * k + 1) =
        4 * ((-1 : ℝ) ^ (i + 1) * ∫ x in (0 : ℝ)..1,
          f (2 * i + 1) x * Real.sin (samarskiiIonkinFreq (k + 1) * x)) := by
      calc samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * k + 1)
          = 4 * samarskiiIonkinFreq (k + 1) *
              (samarskiiIonkinFreq (k + 1) ^ (2 * i) *
                ∫ x in (0 : ℝ)..1, f 0 x * Real.cos (samarskiiIonkinFreq (k + 1) * x)) := by
            rw [odd_coeff_eq_four_mul β hf0 k, pow_succ]; ring
        _ = 4 * samarskiiIonkinFreq (k + 1) *
              ((-1 : ℝ) ^ i * (-(1 / samarskiiIonkinFreq (k + 1)) *
                ∫ x in (0 : ℝ)..1,
                  f (2 * i + 1) x * Real.sin (samarskiiIonkinFreq (k + 1) * x))) := by
            rw [h1, hibp]
        _ = 4 * ((-1 : ℝ) ^ (i + 1) * ∫ x in (0 : ℝ)..1,
              f (2 * i + 1) x * Real.sin (samarskiiIonkinFreq (k + 1) * x)) := by
            rw [pow_succ]; field_simp [hlam]
    rw [hprod, four_mul_sign_pow_mul_sq]
  simp_rw [hterm]
  obtain ⟨hsum, _, hle⟩ := bessel_sin_freq_succ_le_of_memLp hL2
  refine ⟨hsum.mul_left 16, ?_⟩
  rw [tsum_mul_left]; linarith

private lemma chain_even_coeff_odd_order_bessel {β : ℝ} (hβ : β ≠ -1) {v : ℝ → ℝ}
    {f : ℕ → ℝ → ℝ} (hf0 : f 0 = v) (i : ℕ)
    (hac : ∀ m < 2 * i + 1, AbsolutelyContinuousOnInterval (f m) 0 1)
    (hderiv : ∀ m < 2 * i + 1, ∀ x ∈ Set.Ioo 0 1, deriv (f m) x = f (m + 1) x)
    (hL2 : MemLp (f (2 * i + 1)) 2 (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s ≤ i, f (2 * s) 0 = β * f (2 * s) 1)
    (hodd : ∀ s < i, f (2 * s + 1) 0 = f (2 * s + 1) 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) ∧
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1,
        (f (2 * i + 1) x * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) -
          (2 * (i : ℝ) + 1) * samarskiiIonkinP β * f (2 * i) x) ^ 2 := by
  let W2i1 : ℝ → ℝ := fun x ↦
    f (2 * i + 1) x * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) -
      (2 * (i : ℝ) + 1) * samarskiiIonkinP β * f (2 * i) x
  have h2i1 : chainDualWeighted β f (2 * i + 1) = W2i1 := by
    ext x; dsimp only [chainDualWeighted, W2i1]; push_cast; ring
  have hterm : ∀ k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2 =
        16 * (∫ x in (0 : ℝ)..1, W2i1 x * Real.cos (samarskiiIonkinFreq (k + 1) * x)) ^ 2 := by
    intro k
    have hibp0 := chain_sin_dualWeighted_two_mul hβ i (fun m hm ↦ hac m (by omega))
      (fun m hm ↦ hderiv m (by omega)) (fun s hs ↦ heven s (Nat.le_of_lt hs))
      (fun s hs ↦ hodd s (by omega)) k
    have hibp1 := ibp_sin_ac (ac_chainDualWeighted β hac (m := 2 * i) (by omega))
      (ae_deriv_chainDualWeighted β hac hderiv (m := 2 * i) (by omega))
      (chainDualWeighted_even_endpoint_eq hβ i (heven i le_rfl) hodd) k
    have hlam : samarskiiIonkinFreq (k + 1) ≠ 0 := samarskiiIonkinFreq_succ_ne_zero k
    have hprod : samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) *
        samarskiiIonkinCoeff β v (2 * (k + 1)) =
        4 * ((-1 : ℝ) ^ i * ∫ x in (0 : ℝ)..1,
          W2i1 x * Real.cos (samarskiiIonkinFreq (k + 1) * x)) := by
      calc samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * (k + 1))
          = 4 * samarskiiIonkinFreq (k + 1) *
              (samarskiiIonkinFreq (k + 1) ^ (2 * i) *
                ∫ x in (0 : ℝ)..1,
                  chainDualWeighted β f 0 x * Real.sin (samarskiiIonkinFreq (k + 1) * x)) := by
            rw [even_coeff_eq_four_mul β hf0 k, pow_succ]; ring
        _ = 4 * samarskiiIonkinFreq (k + 1) *
              ((-1 : ℝ) ^ i * ((1 / samarskiiIonkinFreq (k + 1)) *
                ∫ x in (0 : ℝ)..1,
                  chainDualWeighted β f (2 * i + 1) x *
                    Real.cos (samarskiiIonkinFreq (k + 1) * x))) := by
            rw [hibp0, hibp1]
        _ = 4 * ((-1 : ℝ) ^ i * ∫ x in (0 : ℝ)..1,
              W2i1 x * Real.cos (samarskiiIonkinFreq (k + 1) * x)) := by
            rw [h2i1]; field_simp [hlam]
    rw [hprod, four_mul_sign_pow_mul_sq]
  have hW_lp : MemLp W2i1 2 (volume.restrict (Set.Icc 0 1)) :=
    memLp_chainDualWeighted_succ β (2 * (i : ℝ) + 1) hL2 (hac (2 * i) (by omega))
  simp_rw [hterm]
  obtain ⟨hsum, _, hle⟩ := bessel_cos_freq_succ_le_of_memLp hW_lp
  refine ⟨hsum.mul_left 16, ?_⟩
  rw [tsum_mul_left]; linarith

/-! ### 3. Intrinsic `[0, 1]` Sobolev / AC Regularity Decay Bounds (`iteratedDerivWithin`) -/

private lemma deriv_iteratedDerivWithin_Icc_eq {v : ℝ → ℝ} (m : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 1) :
    deriv (iteratedDerivWithin m v (Set.Icc 0 1)) x =
      iteratedDerivWithin (m + 1) v (Set.Icc 0 1) x := by
  rw [iteratedDerivWithin_succ, derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]

private lemma ac_iteratedDerivWithin_of_sobolev {v : ℝ → ℝ} {M : ℕ}
    (hC : ContDiffOn ℝ (M : WithTop ℕ∞) v (Set.Icc 0 1))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin M v (Set.Icc 0 1)) 0 1) :
    ∀ m < M + 1, AbsolutelyContinuousOnInterval (iteratedDerivWithin m v (Set.Icc 0 1)) 0 1 := by
  intro m hm
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hlt
  · exact hac
  · have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
    have hC1 : ContDiffOn ℝ (1 : ℕ) (iteratedDerivWithin m v (Set.Icc 0 1))
        (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1),
        contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs]
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
        · rw [iteratedDerivWithin_zero]
          exact hC.continuousOn_iteratedDerivWithin (by exact_mod_cast (le_of_lt hlt)) hs
        · rw [iteratedDerivWithin_one, ← iteratedDerivWithin_succ]
          exact hC.continuousOn_iteratedDerivWithin
            (by exact_mod_cast (Nat.succ_le_of_lt hlt)) hs
      · have hr0 : r = 0 := by omega
        rw [hr0, iteratedDerivWithin_zero]
        exact hC.differentiableOn_iteratedDerivWithin (by exact_mod_cast hlt) hs
    exact hC1.absolutelyContinuousOnInterval

private lemma ac_iteratedDerivWithin_two_mul_of_sobolev {v : ℝ → ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hC : ContDiffOn ℝ ((2 * i - 1 : ℕ) : WithTop ℕ∞) v (Set.Icc 0 1))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (2 * i - 1) v (Set.Icc 0 1)) 0 1) :
    ∀ m < 2 * i, AbsolutelyContinuousOnInterval (iteratedDerivWithin m v (Set.Icc 0 1)) 0 1 := by
  have h2i : 2 * i - 1 + 1 = 2 * i := by omega
  simpa only [h2i] using ac_iteratedDerivWithin_of_sobolev hC hac

/-- Summability of `((λ_{k+1})^{2i} c_{2k+1}(v))^2` under absolute continuity of
`iteratedDerivWithin m v [0, 1]` (`m < 2i`) and `iteratedDerivWithin (2i) v [0, 1] ∈ L²([0, 1])`. -/
theorem summable_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq_of_ac_Icc (β : ℝ) {v : ℝ → ℝ}
    (i : ℕ) (hac : ∀ m < 2 * i,
      AbsolutelyContinuousOnInterval (iteratedDerivWithin m v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i) v (Set.Icc 0 1)) 2 (volume.restrict (Set.Icc 0 1)))
    (hodd : ∀ s < i, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) :=
  (chain_odd_coeff_even_order_bessel iteratedDerivWithin_zero i hac
    (fun m _ _ hx ↦ deriv_iteratedDerivWithin_Icc_eq m hx) hL2 hodd).1

/-- Even-order `ℓ²` decay bound on `[0, 1]` for odd-index Samarskii--Ionkin coefficients under
absolute continuity of `iteratedDerivWithin m v [0, 1]` (`m < 2i`). -/
theorem tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq_le_of_ac_Icc (β : ℝ) {v : ℝ → ℝ}
    (i : ℕ) (hac : ∀ m < 2 * i,
      AbsolutelyContinuousOnInterval (iteratedDerivWithin m v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i) v (Set.Icc 0 1)) 2 (volume.restrict (Set.Icc 0 1)))
    (hodd : ∀ s < i, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1, (iteratedDerivWithin (2 * i) v (Set.Icc 0 1) x) ^ 2 :=
  (chain_odd_coeff_even_order_bessel iteratedDerivWithin_zero i hac
    (fun m _ _ hx ↦ deriv_iteratedDerivWithin_Icc_eq m hx) hL2 hodd).2

/-- Summability of `((λ_{k+1})^{2i} c_{2(k+1)}(v))^2` (`i ≥ 1`) under absolute continuity of
`iteratedDerivWithin m v [0, 1]` (`m < 2i`) and `iteratedDerivWithin (2i) v [0, 1] ∈ L²([0, 1])`. -/
theorem summable_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_of_ac_Icc {β : ℝ} (hβ : β ≠ -1)
    {v : ℝ → ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hac : ∀ m < 2 * i,
      AbsolutelyContinuousOnInterval (iteratedDerivWithin m v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i) v (Set.Icc 0 1)) 2 (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s < i, iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 0 =
      β * iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 1)
    (hodd : ∀ s < i - 1, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) :=
  (chain_even_coeff_even_order_bessel hβ iteratedDerivWithin_zero hi hac
    (fun m _ _ hx ↦ deriv_iteratedDerivWithin_Icc_eq m hx) hL2 heven hodd).1

/-- Even-order `ℓ²` decay bound on `[0, 1]` for even-index Samarskii--Ionkin coefficients (`i ≥ 1`)
under absolute continuity of `iteratedDerivWithin m v [0, 1]` (`m < 2i`). -/
theorem tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_le_of_ac_Icc {β : ℝ} (hβ : β ≠ -1)
    {v : ℝ → ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hac : ∀ m < 2 * i,
      AbsolutelyContinuousOnInterval (iteratedDerivWithin m v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i) v (Set.Icc 0 1)) 2 (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s < i, iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 0 =
      β * iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 1)
    (hodd : ∀ s < i - 1, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1,
        (iteratedDerivWithin (2 * i) v (Set.Icc 0 1) x *
            (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) -
          2 * (i : ℝ) * samarskiiIonkinP β *
            iteratedDerivWithin (2 * i - 1) v (Set.Icc 0 1) x) ^ 2 :=
  (chain_even_coeff_even_order_bessel hβ iteratedDerivWithin_zero hi hac
    (fun m _ _ hx ↦ deriv_iteratedDerivWithin_Icc_eq m hx) hL2 heven hodd).2

/-- Summability of `((λ_{k+1})^{2i+1} c_{2k+1}(v))^2` under absolute continuity of
`iteratedDerivWithin m v [0, 1]` (`m < 2i + 1`) and
`iteratedDerivWithin (2i + 1) v [0, 1] ∈ L²([0, 1])`. -/
theorem summable_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_of_ac_Icc (β : ℝ)
    {v : ℝ → ℝ} (i : ℕ) (hac : ∀ m < 2 * i + 1,
      AbsolutelyContinuousOnInterval (iteratedDerivWithin m v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i + 1) v (Set.Icc 0 1)) 2
      (volume.restrict (Set.Icc 0 1)))
    (hodd : ∀ s < i, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) :=
  (chain_odd_coeff_odd_order_bessel iteratedDerivWithin_zero i hac
    (fun m _ _ hx ↦ deriv_iteratedDerivWithin_Icc_eq m hx) hL2 hodd).1

/-- Odd-order `ℓ²` decay bound on `[0, 1]` for odd-index Samarskii--Ionkin coefficients under
absolute continuity of `iteratedDerivWithin m v [0, 1]` (`m < 2i + 1`). -/
theorem tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_le_of_ac_Icc (β : ℝ)
    {v : ℝ → ℝ} (i : ℕ) (hac : ∀ m < 2 * i + 1,
      AbsolutelyContinuousOnInterval (iteratedDerivWithin m v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i + 1) v (Set.Icc 0 1)) 2
      (volume.restrict (Set.Icc 0 1)))
    (hodd : ∀ s < i, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1, (iteratedDerivWithin (2 * i + 1) v (Set.Icc 0 1) x) ^ 2 :=
  (chain_odd_coeff_odd_order_bessel iteratedDerivWithin_zero i hac
    (fun m _ _ hx ↦ deriv_iteratedDerivWithin_Icc_eq m hx) hL2 hodd).2

/-- Summability of `((λ_{k+1})^{2i+1} c_{2(k+1)}(v))^2` under absolute continuity of
`iteratedDerivWithin m v [0, 1]` (`m < 2i + 1`) and
`iteratedDerivWithin (2i + 1) v [0, 1] ∈ L²([0, 1])`. -/
theorem summable_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq_of_ac_Icc {β : ℝ}
    (hβ : β ≠ -1) {v : ℝ → ℝ} (i : ℕ) (hac : ∀ m < 2 * i + 1,
      AbsolutelyContinuousOnInterval (iteratedDerivWithin m v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i + 1) v (Set.Icc 0 1)) 2
      (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s ≤ i, iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 0 =
      β * iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 1)
    (hodd : ∀ s < i, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) :=
  (chain_even_coeff_odd_order_bessel hβ iteratedDerivWithin_zero i hac
    (fun m _ _ hx ↦ deriv_iteratedDerivWithin_Icc_eq m hx) hL2 heven hodd).1

/-- Odd-order `ℓ²` decay bound on `[0, 1]` for even-index Samarskii--Ionkin coefficients under
absolute continuity of `iteratedDerivWithin m v [0, 1]` (`m < 2i + 1`). -/
theorem tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq_le_of_ac_Icc {β : ℝ}
    (hβ : β ≠ -1) {v : ℝ → ℝ} (i : ℕ) (hac : ∀ m < 2 * i + 1,
      AbsolutelyContinuousOnInterval (iteratedDerivWithin m v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i + 1) v (Set.Icc 0 1)) 2
      (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s ≤ i, iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 0 =
      β * iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 1)
    (hodd : ∀ s < i, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1,
        (iteratedDerivWithin (2 * i + 1) v (Set.Icc 0 1) x *
            (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) -
          (2 * (i : ℝ) + 1) * samarskiiIonkinP β *
            iteratedDerivWithin (2 * i) v (Set.Icc 0 1) x) ^ 2 :=
  (chain_even_coeff_odd_order_bessel hβ iteratedDerivWithin_zero i hac
    (fun m _ _ hx ↦ deriv_iteratedDerivWithin_Icc_eq m hx) hL2 heven hodd).2

/-- Summability of `((λ_{k+1})^{2i} c_{2k+1}(v))^2` (`i ≥ 1`) for `v ∈ C^{2i-1}([0, 1])` with
`v^{(2i-1)}` absolutely continuous on `[0, 1]` and `v^{(2i)} ∈ L²([0, 1])`. -/
theorem summable_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq_of_sobolev (β : ℝ) {v : ℝ → ℝ}
    {i : ℕ} (hi : 1 ≤ i) (hC : ContDiffOn ℝ ((2 * i - 1 : ℕ) : WithTop ℕ∞) v (Set.Icc 0 1))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (2 * i - 1) v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i) v (Set.Icc 0 1)) 2 (volume.restrict (Set.Icc 0 1)))
    (hodd : ∀ s < i, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) :=
  summable_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq_of_ac_Icc β i
    (ac_iteratedDerivWithin_two_mul_of_sobolev hi hC hac) hL2 hodd

/-- Even-order Sobolev `ℓ²` decay bound (`i ≥ 1`) for odd-index Samarskii--Ionkin coefficients of
`v ∈ C^{2i-1}([0, 1])` with `v^{(2i-1)}` absolutely continuous and `v^{(2i)} ∈ L²([0, 1])`. -/
theorem tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq_le_of_sobolev (β : ℝ) {v : ℝ → ℝ}
    {i : ℕ} (hi : 1 ≤ i) (hC : ContDiffOn ℝ ((2 * i - 1 : ℕ) : WithTop ℕ∞) v (Set.Icc 0 1))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (2 * i - 1) v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i) v (Set.Icc 0 1)) 2 (volume.restrict (Set.Icc 0 1)))
    (hodd : ∀ s < i, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1, (iteratedDerivWithin (2 * i) v (Set.Icc 0 1) x) ^ 2 :=
  tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq_le_of_ac_Icc β i
    (ac_iteratedDerivWithin_two_mul_of_sobolev hi hC hac) hL2 hodd

/-- Summability of `((λ_{k+1})^{2i} c_{2(k+1)}(v))^2` (`i ≥ 1`) for `v ∈ C^{2i-1}([0, 1])` with
`v^{(2i-1)}` absolutely continuous on `[0, 1]` and `v^{(2i)} ∈ L²([0, 1])`. -/
theorem summable_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_of_sobolev {β : ℝ} (hβ : β ≠ -1)
    {v : ℝ → ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hC : ContDiffOn ℝ ((2 * i - 1 : ℕ) : WithTop ℕ∞) v (Set.Icc 0 1))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (2 * i - 1) v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i) v (Set.Icc 0 1)) 2 (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s < i, iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 0 =
      β * iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 1)
    (hodd : ∀ s < i - 1, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) :=
  summable_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_of_ac_Icc hβ hi
    (ac_iteratedDerivWithin_two_mul_of_sobolev hi hC hac) hL2 heven hodd

/-- Even-order Sobolev `ℓ²` decay bound (`i ≥ 1`) for even-index Samarskii--Ionkin coefficients of
`v ∈ C^{2i-1}([0, 1])` with `v^{(2i-1)}` absolutely continuous and `v^{(2i)} ∈ L²([0, 1])`. -/
theorem tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_le_of_sobolev {β : ℝ} (hβ : β ≠ -1)
    {v : ℝ → ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hC : ContDiffOn ℝ ((2 * i - 1 : ℕ) : WithTop ℕ∞) v (Set.Icc 0 1))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (2 * i - 1) v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i) v (Set.Icc 0 1)) 2 (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s < i, iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 0 =
      β * iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 1)
    (hodd : ∀ s < i - 1, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1,
        (iteratedDerivWithin (2 * i) v (Set.Icc 0 1) x *
            (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) -
          2 * (i : ℝ) * samarskiiIonkinP β *
            iteratedDerivWithin (2 * i - 1) v (Set.Icc 0 1) x) ^ 2 :=
  tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_le_of_ac_Icc hβ hi
    (ac_iteratedDerivWithin_two_mul_of_sobolev hi hC hac) hL2 heven hodd

/-- Summability of `((λ_{k+1})^{2i+1} c_{2k+1}(v))^2` for `v ∈ C^{2i}([0, 1])` with `v^{(2i)}`
absolutely continuous on `[0, 1]` and `v^{(2i+1)} ∈ L²([0, 1])`. -/
theorem summable_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_of_sobolev (β : ℝ)
    {v : ℝ → ℝ} (i : ℕ) (hC : ContDiffOn ℝ ((2 * i : ℕ) : WithTop ℕ∞) v (Set.Icc 0 1))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (2 * i) v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i + 1) v (Set.Icc 0 1)) 2
      (volume.restrict (Set.Icc 0 1)))
    (hodd : ∀ s < i, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) :=
  summable_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_of_ac_Icc β i
    (ac_iteratedDerivWithin_of_sobolev hC hac) hL2 hodd

/-- Odd-order Sobolev `ℓ²` decay bound for odd-index Samarskii--Ionkin coefficients of
`v ∈ C^{2i}([0, 1])` with `v^{(2i)}` absolutely continuous and `v^{(2i+1)} ∈ L²([0, 1])`. -/
theorem tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_le_of_sobolev (β : ℝ)
    {v : ℝ → ℝ} (i : ℕ) (hC : ContDiffOn ℝ ((2 * i : ℕ) : WithTop ℕ∞) v (Set.Icc 0 1))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (2 * i) v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i + 1) v (Set.Icc 0 1)) 2
      (volume.restrict (Set.Icc 0 1)))
    (hodd : ∀ s < i, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1, (iteratedDerivWithin (2 * i + 1) v (Set.Icc 0 1) x) ^ 2 :=
  tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_le_of_ac_Icc β i
    (ac_iteratedDerivWithin_of_sobolev hC hac) hL2 hodd

/-- Summability of `((λ_{k+1})^{2i+1} c_{2(k+1)}(v))^2` for `v ∈ C^{2i}([0, 1])` with `v^{(2i)}`
absolutely continuous on `[0, 1]` and `v^{(2i+1)} ∈ L²([0, 1])`. -/
theorem summable_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq_of_sobolev {β : ℝ}
    (hβ : β ≠ -1) {v : ℝ → ℝ} (i : ℕ)
    (hC : ContDiffOn ℝ ((2 * i : ℕ) : WithTop ℕ∞) v (Set.Icc 0 1))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (2 * i) v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i + 1) v (Set.Icc 0 1)) 2
      (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s ≤ i, iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 0 =
      β * iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 1)
    (hodd : ∀ s < i, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) :=
  summable_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq_of_ac_Icc hβ i
    (ac_iteratedDerivWithin_of_sobolev hC hac) hL2 heven hodd

/-- Odd-order Sobolev `ℓ²` decay bound for even-index Samarskii--Ionkin coefficients of
`v ∈ C^{2i}([0, 1])` with `v^{(2i)}` absolutely continuous and `v^{(2i+1)} ∈ L²([0, 1])`. -/
theorem tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq_le_of_sobolev {β : ℝ}
    (hβ : β ≠ -1) {v : ℝ → ℝ} (i : ℕ)
    (hC : ContDiffOn ℝ ((2 * i : ℕ) : WithTop ℕ∞) v (Set.Icc 0 1))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (2 * i) v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i + 1) v (Set.Icc 0 1)) 2
      (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s ≤ i, iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 0 =
      β * iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 1)
    (hodd : ∀ s < i, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1,
        (iteratedDerivWithin (2 * i + 1) v (Set.Icc 0 1) x *
            (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) -
          (2 * (i : ℝ) + 1) * samarskiiIonkinP β *
            iteratedDerivWithin (2 * i) v (Set.Icc 0 1) x) ^ 2 :=
  tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq_le_of_ac_Icc hβ i
    (ac_iteratedDerivWithin_of_sobolev hC hac) hL2 heven hodd

/-! ### 4. Global `iteratedDeriv` AC Decay Bounds and Smooth `ContDiff ℝ` Corollaries -/

private lemma ac_iteratedDeriv_of_contDiff {v : ℝ → ℝ} {N : ℕ}
    (hv : ContDiff ℝ (N : WithTop ℕ∞) v) :
    ∀ m < N, AbsolutelyContinuousOnInterval (iteratedDeriv m v) 0 1 := by
  intro m hm
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hdiff : Differentiable ℝ (iteratedDeriv m v) :=
    hv.differentiable_iteratedDeriv m (by exact_mod_cast hm)
  have hC1 : ContDiffOn ℝ (1 : ℕ) (iteratedDeriv m v) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs]
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
      · rw [iteratedDerivWithin_zero]
        exact (hv.continuous_iteratedDeriv m (by exact_mod_cast (by omega : m ≤ N))).continuousOn
      · rw [iteratedDerivWithin_one]
        refine ((hv.continuous_iteratedDeriv (m + 1)
          (by exact_mod_cast (Nat.succ_le_of_lt hm))).continuousOn).congr fun x hx ↦ ?_
        rw [iteratedDeriv_succ]
        exact (hdiff x).derivWithin (hs x hx)
    · have hr0 : r = 0 := by omega
      rw [hr0, iteratedDerivWithin_zero]
      exact hdiff.differentiableOn
  exact hC1.absolutelyContinuousOnInterval

private lemma memLp_iteratedDeriv_of_contDiff {v : ℝ → ℝ} (N : ℕ)
    (hv : ContDiff ℝ (N : WithTop ℕ∞) v) :
    MemLp (iteratedDeriv N v) 2 (volume.restrict (Set.Icc 0 1)) :=
  ((hv.continuous_iteratedDeriv N le_rfl).continuousOn).memLp_restrict_of_subset_isCompact
    isCompact_Icc measurableSet_Icc Subset.rfl 2

/-- Summability of `((λ_{k+1})^{2i} c_{2k+1}(v))^2` under absolute continuity of
`iteratedDeriv m v` (`m < 2i`) on `[0, 1]` and `iteratedDeriv (2i) v ∈ L²([0, 1])`. -/
theorem summable_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq_of_ac (β : ℝ) {v : ℝ → ℝ}
    (i : ℕ) (hac : ∀ m < 2 * i, AbsolutelyContinuousOnInterval (iteratedDeriv m v) 0 1)
    (hL2 : MemLp (iteratedDeriv (2 * i) v) 2 (volume.restrict (Set.Icc 0 1)))
    (hodd : ∀ s < i, iteratedDeriv (2 * s + 1) v 0 = iteratedDeriv (2 * s + 1) v 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) :=
  (chain_odd_coeff_even_order_bessel iteratedDeriv_zero i hac
    (fun m _ x _ ↦ (congrFun (iteratedDeriv_succ (n := m) (f := v)) x).symm) hL2 hodd).1

/-- Even-order `ℓ²` decay bound for odd-index Samarskii--Ionkin coefficients under absolute
continuity of `iteratedDeriv m v` (`m < 2i`) and `iteratedDeriv (2i) v ∈ L²([0, 1])`. -/
theorem tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq_le_of_ac (β : ℝ) {v : ℝ → ℝ}
    (i : ℕ) (hac : ∀ m < 2 * i, AbsolutelyContinuousOnInterval (iteratedDeriv m v) 0 1)
    (hL2 : MemLp (iteratedDeriv (2 * i) v) 2 (volume.restrict (Set.Icc 0 1)))
    (hodd : ∀ s < i, iteratedDeriv (2 * s + 1) v 0 = iteratedDeriv (2 * s + 1) v 1) :
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1, (iteratedDeriv (2 * i) v x) ^ 2 :=
  (chain_odd_coeff_even_order_bessel iteratedDeriv_zero i hac
    (fun m _ x _ ↦ (congrFun (iteratedDeriv_succ (n := m) (f := v)) x).symm) hL2 hodd).2

/-- Summability of `((λ_{k+1})^{2i} c_{2(k+1)}(v))^2` (`i ≥ 1`) under absolute continuity of
`iteratedDeriv m v` (`m < 2i`) on `[0, 1]` and `iteratedDeriv (2i) v ∈ L²([0, 1])`. -/
theorem summable_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_of_ac {β : ℝ} (hβ : β ≠ -1)
    {v : ℝ → ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hac : ∀ m < 2 * i, AbsolutelyContinuousOnInterval (iteratedDeriv m v) 0 1)
    (hL2 : MemLp (iteratedDeriv (2 * i) v) 2 (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s < i, iteratedDeriv (2 * s) v 0 = β * iteratedDeriv (2 * s) v 1)
    (hodd : ∀ s < i - 1, iteratedDeriv (2 * s + 1) v 0 = iteratedDeriv (2 * s + 1) v 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) :=
  (chain_even_coeff_even_order_bessel hβ iteratedDeriv_zero hi hac
    (fun m _ x _ ↦ (congrFun (iteratedDeriv_succ (n := m) (f := v)) x).symm) hL2 heven hodd).1

/-- Even-order `ℓ²` decay bound (`i ≥ 1`) for even-index Samarskii--Ionkin coefficients under
absolute continuity of `iteratedDeriv m v` (`m < 2i`) and `iteratedDeriv (2i) v ∈ L²([0, 1])`. -/
theorem tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_le_of_ac {β : ℝ} (hβ : β ≠ -1)
    {v : ℝ → ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hac : ∀ m < 2 * i, AbsolutelyContinuousOnInterval (iteratedDeriv m v) 0 1)
    (hL2 : MemLp (iteratedDeriv (2 * i) v) 2 (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s < i, iteratedDeriv (2 * s) v 0 = β * iteratedDeriv (2 * s) v 1)
    (hodd : ∀ s < i - 1, iteratedDeriv (2 * s + 1) v 0 = iteratedDeriv (2 * s + 1) v 1) :
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1,
        (iteratedDeriv (2 * i) v x * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) -
          2 * (i : ℝ) * samarskiiIonkinP β * iteratedDeriv (2 * i - 1) v x) ^ 2 :=
  (chain_even_coeff_even_order_bessel hβ iteratedDeriv_zero hi hac
    (fun m _ x _ ↦ (congrFun (iteratedDeriv_succ (n := m) (f := v)) x).symm) hL2 heven hodd).2

/-- Summability of `((λ_{k+1})^{2i+1} c_{2k+1}(v))^2` under absolute continuity of
`iteratedDeriv m v` (`m < 2i + 1`) on `[0, 1]` and `iteratedDeriv (2i + 1) v ∈ L²([0, 1])`. -/
theorem summable_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_of_ac (β : ℝ) {v : ℝ → ℝ}
    (i : ℕ) (hac : ∀ m < 2 * i + 1, AbsolutelyContinuousOnInterval (iteratedDeriv m v) 0 1)
    (hL2 : MemLp (iteratedDeriv (2 * i + 1) v) 2 (volume.restrict (Set.Icc 0 1)))
    (hodd : ∀ s < i, iteratedDeriv (2 * s + 1) v 0 = iteratedDeriv (2 * s + 1) v 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) :=
  (chain_odd_coeff_odd_order_bessel iteratedDeriv_zero i hac
    (fun m _ x _ ↦ (congrFun (iteratedDeriv_succ (n := m) (f := v)) x).symm) hL2 hodd).1

/-- Odd-order `ℓ²` decay bound for odd-index Samarskii--Ionkin coefficients under absolute
continuity of `iteratedDeriv m v` (`m < 2i + 1`) and `iteratedDeriv (2i + 1) v ∈ L²([0, 1])`. -/
theorem tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_le_of_ac (β : ℝ) {v : ℝ → ℝ}
    (i : ℕ) (hac : ∀ m < 2 * i + 1, AbsolutelyContinuousOnInterval (iteratedDeriv m v) 0 1)
    (hL2 : MemLp (iteratedDeriv (2 * i + 1) v) 2 (volume.restrict (Set.Icc 0 1)))
    (hodd : ∀ s < i, iteratedDeriv (2 * s + 1) v 0 = iteratedDeriv (2 * s + 1) v 1) :
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1, (iteratedDeriv (2 * i + 1) v x) ^ 2 :=
  (chain_odd_coeff_odd_order_bessel iteratedDeriv_zero i hac
    (fun m _ x _ ↦ (congrFun (iteratedDeriv_succ (n := m) (f := v)) x).symm) hL2 hodd).2

/-- Summability of `((λ_{k+1})^{2i+1} c_{2(k+1)}(v))^2` under absolute continuity of
`iteratedDeriv m v` (`m < 2i + 1`) on `[0, 1]` and `iteratedDeriv (2i + 1) v ∈ L²([0, 1])`. -/
theorem summable_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq_of_ac {β : ℝ}
    (hβ : β ≠ -1) {v : ℝ → ℝ} (i : ℕ)
    (hac : ∀ m < 2 * i + 1, AbsolutelyContinuousOnInterval (iteratedDeriv m v) 0 1)
    (hL2 : MemLp (iteratedDeriv (2 * i + 1) v) 2 (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s ≤ i, iteratedDeriv (2 * s) v 0 = β * iteratedDeriv (2 * s) v 1)
    (hodd : ∀ s < i, iteratedDeriv (2 * s + 1) v 0 = iteratedDeriv (2 * s + 1) v 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) :=
  (chain_even_coeff_odd_order_bessel hβ iteratedDeriv_zero i hac
    (fun m _ x _ ↦ (congrFun (iteratedDeriv_succ (n := m) (f := v)) x).symm) hL2 heven hodd).1

/-- Odd-order `ℓ²` decay bound for even-index Samarskii--Ionkin coefficients under absolute
continuity of `iteratedDeriv m v` (`m < 2i + 1`) and `iteratedDeriv (2i + 1) v ∈ L²([0, 1])`. -/
theorem tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq_le_of_ac {β : ℝ}
    (hβ : β ≠ -1) {v : ℝ → ℝ} (i : ℕ)
    (hac : ∀ m < 2 * i + 1, AbsolutelyContinuousOnInterval (iteratedDeriv m v) 0 1)
    (hL2 : MemLp (iteratedDeriv (2 * i + 1) v) 2 (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s ≤ i, iteratedDeriv (2 * s) v 0 = β * iteratedDeriv (2 * s) v 1)
    (hodd : ∀ s < i, iteratedDeriv (2 * s + 1) v 0 = iteratedDeriv (2 * s + 1) v 1) :
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1,
        (iteratedDeriv (2 * i + 1) v x * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) -
          (2 * (i : ℝ) + 1) * samarskiiIonkinP β * iteratedDeriv (2 * i) v x) ^ 2 :=
  (chain_even_coeff_odd_order_bessel hβ iteratedDeriv_zero i hac
    (fun m _ x _ ↦ (congrFun (iteratedDeriv_succ (n := m) (f := v)) x).symm) hL2 heven hodd).2

/-- Summability of `((λ_{k+1})^{2i} c_{2k+1}(v))^2` for `v ∈ C^{2i}(ℝ)` satisfying the odd-order
periodic boundary conditions. -/
theorem summable_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq (β : ℝ) {v : ℝ → ℝ} (i : ℕ)
    (hv : ContDiff ℝ ((2 * i : ℕ) : WithTop ℕ∞) v)
    (hodd : ∀ s < i, iteratedDeriv (2 * s + 1) v 0 = iteratedDeriv (2 * s + 1) v 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) :=
  summable_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq_of_ac β i
    (ac_iteratedDeriv_of_contDiff hv) (memLp_iteratedDeriv_of_contDiff (2 * i) hv) hodd

/-- Even-order `ℓ²` decay bound for odd-index Samarskii--Ionkin coefficients of `v ∈ C^{2i}(ℝ)`:
`∑' k, ((λ_{k+1})^{2i} c_{2k+1}(v))^2 ≤ 8 ∫_0^1 (v^{(2i)}(x))^2 dx`. -/
theorem tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq_le (β : ℝ) {v : ℝ → ℝ} (i : ℕ)
    (hv : ContDiff ℝ ((2 * i : ℕ) : WithTop ℕ∞) v)
    (hodd : ∀ s < i, iteratedDeriv (2 * s + 1) v 0 = iteratedDeriv (2 * s + 1) v 1) :
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1, (iteratedDeriv (2 * i) v x) ^ 2 :=
  tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq_le_of_ac β i
    (ac_iteratedDeriv_of_contDiff hv) (memLp_iteratedDeriv_of_contDiff (2 * i) hv) hodd

/-- Summability of `((λ_{k+1})^{2i} c_{2(k+1)}(v))^2` for `v ∈ C^{2i}(ℝ)` (`i ≥ 1`) satisfying the
non-local boundary conditions. -/
theorem summable_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq {β : ℝ} (hβ : β ≠ -1) {v : ℝ → ℝ}
    {i : ℕ} (hi : 1 ≤ i) (hv : ContDiff ℝ ((2 * i : ℕ) : WithTop ℕ∞) v)
    (heven : ∀ s < i, iteratedDeriv (2 * s) v 0 = β * iteratedDeriv (2 * s) v 1)
    (hodd : ∀ s < i - 1, iteratedDeriv (2 * s + 1) v 0 = iteratedDeriv (2 * s + 1) v 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) :=
  summable_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_of_ac hβ hi
    (ac_iteratedDeriv_of_contDiff hv) (memLp_iteratedDeriv_of_contDiff (2 * i) hv) heven hodd

/-- Even-order `ℓ²` decay bound (`i ≥ 1`) for even-index Samarskii--Ionkin coefficients of
`v ∈ C^{2i}(ℝ)`. -/
theorem tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_le {β : ℝ} (hβ : β ≠ -1) {v : ℝ → ℝ}
    {i : ℕ} (hi : 1 ≤ i) (hv : ContDiff ℝ ((2 * i : ℕ) : WithTop ℕ∞) v)
    (heven : ∀ s < i, iteratedDeriv (2 * s) v 0 = β * iteratedDeriv (2 * s) v 1)
    (hodd : ∀ s < i - 1, iteratedDeriv (2 * s + 1) v 0 = iteratedDeriv (2 * s + 1) v 1) :
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1,
        (iteratedDeriv (2 * i) v x * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) -
          2 * (i : ℝ) * samarskiiIonkinP β * iteratedDeriv (2 * i - 1) v x) ^ 2 :=
  tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_le_of_ac hβ hi
    (ac_iteratedDeriv_of_contDiff hv) (memLp_iteratedDeriv_of_contDiff (2 * i) hv) heven hodd

/-- Summability of `((λ_{k+1})^{2i+1} c_{2k+1}(v))^2` for `v ∈ C^{2i+1}(ℝ)` satisfying the
odd-order periodic boundary conditions. -/
theorem summable_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq (β : ℝ) {v : ℝ → ℝ}
    (i : ℕ) (hv : ContDiff ℝ ((2 * i + 1 : ℕ) : WithTop ℕ∞) v)
    (hodd : ∀ s < i, iteratedDeriv (2 * s + 1) v 0 = iteratedDeriv (2 * s + 1) v 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) :=
  summable_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_of_ac β i
    (ac_iteratedDeriv_of_contDiff hv) (memLp_iteratedDeriv_of_contDiff (2 * i + 1) hv) hodd

/-- Odd-order `ℓ²` decay bound for odd-index Samarskii--Ionkin coefficients of `v ∈ C^{2i+1}(ℝ)`:
`∑' k, ((λ_{k+1})^{2i+1} c_{2k+1}(v))^2 ≤ 8 ∫_0^1 (v^{(2i+1)}(x))^2 dx`. -/
theorem tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_le (β : ℝ) {v : ℝ → ℝ}
    (i : ℕ) (hv : ContDiff ℝ ((2 * i + 1 : ℕ) : WithTop ℕ∞) v)
    (hodd : ∀ s < i, iteratedDeriv (2 * s + 1) v 0 = iteratedDeriv (2 * s + 1) v 1) :
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1, (iteratedDeriv (2 * i + 1) v x) ^ 2 :=
  tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_le_of_ac β i
    (ac_iteratedDeriv_of_contDiff hv) (memLp_iteratedDeriv_of_contDiff (2 * i + 1) hv) hodd

/-- Summability of `((λ_{k+1})^{2i+1} c_{2(k+1)}(v))^2` for `v ∈ C^{2i+1}(ℝ)` satisfying the
non-local boundary conditions. -/
theorem summable_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq {β : ℝ} (hβ : β ≠ -1)
    {v : ℝ → ℝ} (i : ℕ) (hv : ContDiff ℝ ((2 * i + 1 : ℕ) : WithTop ℕ∞) v)
    (heven : ∀ s ≤ i, iteratedDeriv (2 * s) v 0 = β * iteratedDeriv (2 * s) v 1)
    (hodd : ∀ s < i, iteratedDeriv (2 * s + 1) v 0 = iteratedDeriv (2 * s + 1) v 1) :
    Summable (fun k : ℕ ↦
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) :=
  summable_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq_of_ac hβ i
    (ac_iteratedDeriv_of_contDiff hv) (memLp_iteratedDeriv_of_contDiff (2 * i + 1) hv) heven hodd

/-- Odd-order `ℓ²` decay bound for even-index Samarskii--Ionkin coefficients of
`v ∈ C^{2i+1}(ℝ)`. -/
theorem tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq_le {β : ℝ} (hβ : β ≠ -1)
    {v : ℝ → ℝ} (i : ℕ) (hv : ContDiff ℝ ((2 * i + 1 : ℕ) : WithTop ℕ∞) v)
    (heven : ∀ s ≤ i, iteratedDeriv (2 * s) v 0 = β * iteratedDeriv (2 * s) v 1)
    (hodd : ∀ s < i, iteratedDeriv (2 * s + 1) v 0 = iteratedDeriv (2 * s + 1) v 1) :
    (∑' k : ℕ,
      (samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) * samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) ≤
      8 * ∫ x in (0 : ℝ)..1,
        (iteratedDeriv (2 * i + 1) v x * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) -
          (2 * (i : ℝ) + 1) * samarskiiIonkinP β * iteratedDeriv (2 * i) v x) ^ 2 :=
  tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq_le_of_ac hβ i
    (ac_iteratedDeriv_of_contDiff hv) (memLp_iteratedDeriv_of_contDiff (2 * i + 1) hv) heven hodd

/-! ### 5. Exact Inverse-Square Frequency Sum -/

private lemma hasSum_inv_sq_samarskiiIonkinFreq :
    HasSum (fun k : ℕ ↦ (samarskiiIonkinFreq (k + 1)) ^ (-2 : ℤ)) (1 / 24) := by
  have hz : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have hmul := hz.mul_left (1 / (4 * Real.pi ^ 2))
  have hfun : (fun k : ℕ ↦ (1 / (4 * Real.pi ^ 2)) * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)) =
      fun k : ℕ ↦ (samarskiiIonkinFreq (k + 1)) ^ (-2 : ℤ) := by
    ext k
    rw [zpow_neg, zpow_ofNat, samarskiiIonkinFreq_def]
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  rw [hfun] at hmul
  have hval : (1 / (4 * Real.pi ^ 2)) * (Real.pi ^ 2 / 6) = 1 / 24 := by
    field_simp [Real.pi_ne_zero]
    ring
  rwa [hval] at hmul

/-- Summability of the inverse squared positive Samarskii--Ionkin frequencies `(λ_{k+1})⁻²`. -/
theorem summable_inv_sq_samarskiiIonkinFreq :
    Summable (fun k : ℕ ↦ (samarskiiIonkinFreq (k + 1)) ^ (-2 : ℤ)) :=
  hasSum_inv_sq_samarskiiIonkinFreq.summable

/-- Exact sum of inverse squared positive Samarskii--Ionkin frequencies:
`∑' k, (λ_{k+1})⁻² = 1 / 24`. -/
theorem tsum_inv_sq_samarskiiIonkinFreq :
    (∑' k : ℕ, (samarskiiIonkinFreq (k + 1)) ^ (-2 : ℤ)) = 1 / 24 :=
  hasSum_inv_sq_samarskiiIonkinFreq.tsum_eq

/-- Summability of `1 / (λ_{k+1})²` over `k : ℕ`. -/
theorem summable_one_div_samarskiiIonkinFreq_succ_sq :
    Summable (fun k : ℕ ↦ 1 / (samarskiiIonkinFreq (k + 1)) ^ 2) := by
  refine summable_inv_sq_samarskiiIonkinFreq.congr fun k ↦ ?_
  rw [zpow_neg, zpow_ofNat, one_div]

/-- Exact sum `∑' k, 1 / (λ_{k+1})² = 1 / 24`. -/
theorem tsum_one_div_samarskiiIonkinFreq_succ_sq :
    (∑' k : ℕ, 1 / (samarskiiIonkinFreq (k + 1)) ^ 2) = 1 / 24 := by
  rw [← tsum_inv_sq_samarskiiIonkinFreq]
  refine tsum_congr fun k ↦ ?_
  rw [zpow_neg, zpow_ofNat, one_div]

end Fourier
