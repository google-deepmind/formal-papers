module

public import PaperLib.Analysis.Sobolev.CircleHilbert.Profiles
public import TauCeti.Analysis.Sobolev.Circle.Lp

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Unnormalized Interval Parseval Identities on Circle Sobolev Spaces

For the circle `AddCircle (2 * π)` of period `2 * π`, this module connects the spectral inner
product and `H^0` norm of `TauCeti.CircleSobolev s ℂ` (`s > 1 / 2`) to unnormalized Lebesgue
integration on `(-π, π]` and `[-π, π]`, and derives the `4π` and `π` odd sine-series Parseval
identities for odd and real odd profiles.

## Main declarations

* `TauCeti.CircleSobolev.integral_Ioc_norm_sq_toContinuousMap_two_pi`,
  `TauCeti.CircleSobolev.eLpNorm_two_Ioc_toContinuousMap_two_pi`,
  `TauCeti.CircleSobolev.intervalIntegral_norm_sq_toContinuousMap_two_pi`,
  `TauCeti.CircleSobolev.intervalIntegral_norm_sq_toContinuousMap_two_pi_eq_tsum`:
  unnormalized `L^2(-π, π]` Parseval identities (`1 / 2 < s`).
* `TauCeti.CircleSobolev.norm_sq_inclusion_zero_of_isOddProfile`,
  `TauCeti.CircleSobolev.norm_sq_inclusion_zero_eq_two_mul_tsum_nat_of_isOddProfile`,
  `TauCeti.CircleSobolev.intervalIntegral_norm_sq_toContinuousMap_two_pi_of_isOddProfile`,
  `TauCeti.CircleSobolev.intervalIntegral_norm_sq_toContinuousMap_two_pi_eq_pi_mul_of_isOddProfile`,
  `TauCeti.CircleSobolev.intervalIntegral_norm_sq_toContinuousMap_two_pi_of_isReal_of_isOdd`,
  `TauCeti.CircleSobolev.intervalIntegral_norm_sq_eq_pi_mul_of_isRealProfile_of_isOddProfile`:
  odd and real odd sine-series Parseval identities on `[-π, π]`.

## References

* Yong Zhang, Fei Xu, Fengquan Li, *The singularities for a periodic transport equation*,
  arXiv:2108.11741 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped TauCeti.CircleSobolev

namespace TauCeti.CircleSobolev

section IntervalParseval

local instance instFactTwoPiPosIntervalParseval : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

private lemma integral_haarAddCircle_norm_sq_toContinuousMap_two_pi {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleSobolev s ℂ) :
    ∫ z : AddCircle (2 * Real.pi), ‖toContinuousMap (2 * Real.pi) hs u z‖ ^ 2
        ∂AddCircle.haarAddCircle =
      ∑' n : ℤ, ‖u.coeff n‖ ^ 2 := by
  let fLp : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (toContinuousMap (2 * Real.pi) hs u)
  have hae : fLp =ᵐ[AddCircle.haarAddCircle] toContinuousMap (2 * Real.pi) hs u :=
    ContinuousMap.coeFn_toLp AddCircle.haarAddCircle (toContinuousMap (2 * Real.pi) hs u)
  have hint : ∫ z : AddCircle (2 * Real.pi), ‖toContinuousMap (2 * Real.pi) hs u z‖ ^ 2
        ∂AddCircle.haarAddCircle =
      ∫ z : AddCircle (2 * Real.pi), ‖fLp z‖ ^ 2 ∂AddCircle.haarAddCircle :=
    integral_congr_ae (hae.symm.mono fun z hz ↦ by simp [hz])
  rw [hint, ← AddCircle.tsum_sq_fourierCoeff fLp]
  refine tsum_congr fun n ↦ ?_
  rw [AddCircle.fourierCoeff_toLp, fourierCoeff_toContinuousMap]

private lemma norm_sq_inclusion_zero_eq_tsum {s : ℝ} (hs : 0 ≤ s) (u : CircleSobolev s ℂ) :
    ‖inclusion hs u‖ ^ 2 = ∑' n : ℤ, ‖u.coeff n‖ ^ 2 := by
  rw [norm_sq_eq_tsum (inclusion hs u)]
  refine tsum_congr fun n ↦ ?_
  simp

/-- Unnormalized Lebesgue `L^2` Parseval identity on `Set.Ioc (-π) π` for the continuous
representative of `u : CircleSobolev s ℂ` (`1 / 2 < s`). -/
theorem integral_Ioc_norm_sq_toContinuousMap_two_pi {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleSobolev s ℂ) :
    ∫ x in Set.Ioc (-Real.pi) Real.pi,
        ‖toContinuousMap (2 * Real.pi) hs u (x : AddCircle (2 * Real.pi))‖ ^ 2 =
      2 * Real.pi * ∑' n : ℤ, ‖u.coeff n‖ ^ 2 := by
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hpre := AddCircle.integral_preimage (2 * Real.pi) (-Real.pi)
    (fun z : AddCircle (2 * Real.pi) ↦ ‖toContinuousMap (2 * Real.pi) hs u z‖ ^ 2)
  rw [hpi] at hpre
  have hhaar := AddCircle.integral_haarAddCircle (T := 2 * Real.pi)
    (f := fun z : AddCircle (2 * Real.pi) ↦ ‖toContinuousMap (2 * Real.pi) hs u z‖ ^ 2)
  rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ Real.two_pi_pos.ne'] at hhaar
  rw [hpre, ← hhaar, integral_haarAddCircle_norm_sq_toContinuousMap_two_pi hs u]

/-- Unnormalized `eLpNorm` (`L^2(-π, π]`) identity for the continuous representative of
`u : CircleSobolev s ℂ` (`1 / 2 < s`). -/
theorem eLpNorm_two_Ioc_toContinuousMap_two_pi {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleSobolev s ℂ) :
    eLpNorm (fun x : ℝ ↦ toContinuousMap (2 * Real.pi) hs u (x : AddCircle (2 * Real.pi)))
        2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) =
      ENNReal.ofReal
        (Real.sqrt (2 * Real.pi) * ‖inclusion (by linarith : (0 : ℝ) ≤ s) u‖) := by
  let f : ℝ → ℂ := fun x ↦ toContinuousMap (2 * Real.pi) hs u (x : AddCircle (2 * Real.pi))
  have hfcont : Continuous f :=
    (toContinuousMap (2 * Real.pi) hs u).continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hmem : MemLp f 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
    MemLp.of_bound hfcont.aestronglyMeasurable ‖toContinuousMap (2 * Real.pi) hs u‖
      (Eventually.of_forall fun _ ↦
        ContinuousMap.norm_coe_le_norm (toContinuousMap (2 * Real.pi) hs u) _)
  rw [← ofReal_lpNorm hmem, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hmem.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hrw (a : ℝ) : a ^ (2 : ℝ)⁻¹ = √a := by rw [Real.sqrt_eq_rpow, one_div]
  rw [integral_Ioc_norm_sq_toContinuousMap_two_pi hs u,
    ← norm_sq_inclusion_zero_eq_tsum (by linarith : (0 : ℝ) ≤ s) u,
    hrw, Real.sqrt_mul Real.two_pi_pos.le, Real.sqrt_sq (norm_nonneg _)]

/-- Unnormalized interval Parseval identity on `[-π, π]`: the Lebesgue integral of `|u(x)|^2`
equals `2π ‖ι_{0, s} u‖^2`. -/
theorem intervalIntegral_norm_sq_toContinuousMap_two_pi {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleSobolev s ℂ) :
    ∫ x in -Real.pi..Real.pi, ‖toContinuousMap (2 * Real.pi) hs u x‖ ^ 2 =
      2 * Real.pi * ‖inclusion (by linarith : (0 : ℝ) ≤ s) u‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_norm_sq_toContinuousMap_two_pi hs u,
    norm_sq_inclusion_zero_eq_tsum (by linarith : (0 : ℝ) ≤ s) u]

/-- Unnormalized interval Parseval identity on `[-π, π]` in `tsum` form:
`∫_{-π}^π |u(x)|^2 dx = 2π ∑_{n ∈ ℤ} |u_n|^2`. -/
theorem intervalIntegral_norm_sq_toContinuousMap_two_pi_eq_tsum {s : ℝ} (hs : 1 / 2 < s)
    (u : CircleSobolev s ℂ) :
    ∫ x in -Real.pi..Real.pi, ‖toContinuousMap (2 * Real.pi) hs u x‖ ^ 2 =
      2 * Real.pi * ∑' n : ℤ, ‖u.coeff n‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_Ioc_norm_sq_toContinuousMap_two_pi hs u]

private lemma hasSum_two_mul_norm_sq_nat_of_isOddProfile {s : ℝ} (hs : 0 ≤ s)
    {u : CircleSobolev s ℂ} (hu : IsOddProfile u) :
    HasSum (fun n : ℕ ↦ 2 * ‖u.coeff n‖ ^ 2) (‖inclusion hs u‖ ^ 2) := by
  have hZ : HasSum (fun n : ℤ ↦ ‖u.coeff n‖ ^ 2) (‖inclusion hs u‖ ^ 2) := by
    convert hasSum_norm_sq (inclusion hs u) using 1
    ext n
    simp
  have hpair := hZ.nat_add_neg
  rw [hu.coeff_zero, norm_zero, zero_pow two_ne_zero, add_zero] at hpair
  refine hpair.congr_fun fun n ↦ ?_
  rw [(isOddProfile_iff u).1 hu n, norm_neg, two_mul]

/-- Squared `H^0` norm of an odd profile expressed over positive modes `n + 1` (`n : ℕ`). -/
theorem norm_sq_inclusion_zero_of_isOddProfile {s : ℝ} (hs : 0 ≤ s) {u : CircleSobolev s ℂ}
    (hu : IsOddProfile u) :
    ‖inclusion hs u‖ ^ 2 = 2 * ∑' n : ℕ, ‖u.coeff (n + 1)‖ ^ 2 := by
  have h0 := hasSum_two_mul_norm_sq_nat_of_isOddProfile hs hu
  have h1 := (hasSum_nat_add_iff' 1).2 h0
  rw [Finset.sum_range_one, Nat.cast_zero, hu.coeff_zero, norm_zero, zero_pow two_ne_zero,
    mul_zero, sub_zero] at h1
  have hs' : Summable fun n : ℕ ↦ ‖u.coeff (n + 1)‖ ^ 2 := by
    have hdiv := h1.summable.mul_left (1 / 2 : ℝ)
    simpa [one_div, ← mul_assoc] using hdiv
  simpa only [hs'.tsum_mul_left, Nat.cast_add, Nat.cast_one] using h1.tsum_eq.symm

/-- Squared `H^0` norm of an odd profile expressed over all `n : ℕ` (since `u.coeff 0 = 0`). -/
theorem norm_sq_inclusion_zero_eq_two_mul_tsum_nat_of_isOddProfile {s : ℝ} (hs : 0 ≤ s)
    {u : CircleSobolev s ℂ} (hu : IsOddProfile u) :
    ‖inclusion hs u‖ ^ 2 = 2 * ∑' n : ℕ, ‖u.coeff n‖ ^ 2 := by
  have h0 := hasSum_two_mul_norm_sq_nat_of_isOddProfile hs hu
  have hs' : Summable fun n : ℕ ↦ ‖u.coeff n‖ ^ 2 := by
    have hdiv := h0.summable.mul_left (1 / 2 : ℝ)
    simpa [one_div, ← mul_assoc] using hdiv
  simpa only [hs'.tsum_mul_left] using h0.tsum_eq.symm

/-- Odd sine-series Parseval identity on `[-π, π]`:
`∫_{-π}^π |u(x)|^2 dx = 4π ∑_{n=1}^∞ |u_n|^2`. -/
theorem intervalIntegral_norm_sq_toContinuousMap_two_pi_of_isOddProfile {s : ℝ} (hs : 1 / 2 < s)
    {u : CircleSobolev s ℂ} (hu : IsOddProfile u) :
    ∫ x in -Real.pi..Real.pi, ‖toContinuousMap (2 * Real.pi) hs u x‖ ^ 2 =
      4 * Real.pi * ∑' n : ℕ, ‖u.coeff (n + 1)‖ ^ 2 := by
  rw [intervalIntegral_norm_sq_toContinuousMap_two_pi hs u,
    norm_sq_inclusion_zero_of_isOddProfile (by linarith) hu]
  ring

/-- Odd sine-series Parseval identity on `[-π, π]` in terms of the sine coefficients `2 i u_n`:
`∫_{-π}^π |u(x)|^2 dx = π ∑_{n=1}^∞ |2 i u_n|^2`. -/
theorem intervalIntegral_norm_sq_toContinuousMap_two_pi_eq_pi_mul_of_isOddProfile {s : ℝ}
    (hs : 1 / 2 < s) {u : CircleSobolev s ℂ} (hu : IsOddProfile u) :
    ∫ x in -Real.pi..Real.pi, ‖toContinuousMap (2 * Real.pi) hs u x‖ ^ 2 =
      Real.pi * ∑' n : ℕ, ‖2 * Complex.I * u.coeff (n + 1)‖ ^ 2 := by
  rw [intervalIntegral_norm_sq_toContinuousMap_two_pi_of_isOddProfile hs hu,
    ← tsum_mul_left]
  have hterm (n : ℕ) : ‖2 * Complex.I * u.coeff (n + 1)‖ ^ 2 = 4 * ‖u.coeff (n + 1)‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, mul_pow]
    norm_num
  simp_rw [hterm, tsum_mul_left]
  ring

/-- Real odd sine-series Parseval identity on `[-π, π]`: for `u` both real and odd with
`w_n = Re(i u_n)`, `∫_{-π}^π |u(x)|^2 dx = 4π ∑_{n=1}^∞ w_n^2`. -/
theorem intervalIntegral_norm_sq_toContinuousMap_two_pi_of_isReal_of_isOdd
    {s : ℝ} (hs : 1 / 2 < s) {u : CircleSobolev s ℂ} (hr : IsRealProfile u)
    (ho : IsOddProfile u) :
    ∫ x in -Real.pi..Real.pi, ‖toContinuousMap (2 * Real.pi) hs u x‖ ^ 2 =
      4 * Real.pi * ∑' n : ℕ, ((Complex.I * u.coeff (n + 1)).re) ^ 2 := by
  rw [intervalIntegral_norm_sq_toContinuousMap_two_pi_of_isOddProfile hs ho]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hre : ‖u.coeff (n + 1)‖ = ‖Complex.I * u.coeff (n + 1)‖ := by simp
  conv_lhs =>
    rw [hre, I_mul_coeff_eq_re_of_isRealProfile_of_isOddProfile hr ho, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]

/-- Real odd sine-series Parseval identity on `[-π, π]` in `π ∑_{n=1}^∞ (2 w_n)^2` form. -/
theorem intervalIntegral_norm_sq_eq_pi_mul_of_isRealProfile_of_isOddProfile
    {s : ℝ} (hs : 1 / 2 < s) {u : CircleSobolev s ℂ} (hr : IsRealProfile u)
    (ho : IsOddProfile u) :
    ∫ x in -Real.pi..Real.pi, ‖toContinuousMap (2 * Real.pi) hs u x‖ ^ 2 =
      Real.pi * ∑' n : ℕ, (2 * (Complex.I * u.coeff (n + 1)).re) ^ 2 := by
  rw [intervalIntegral_norm_sq_toContinuousMap_two_pi_of_isReal_of_isOdd hs hr ho]
  have hterm (n : ℕ) : (2 * (Complex.I * u.coeff (n + 1)).re) ^ 2 =
      4 * ((Complex.I * u.coeff (n + 1)).re) ^ 2 := by ring
  simp_rw [hterm, tsum_mul_left]
  ring

end IntervalParseval

end TauCeti.CircleSobolev
