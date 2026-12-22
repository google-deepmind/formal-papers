module

public import Mathlib.Analysis.Analytic.Basic
public import PaperLib.Analysis.HarmonicMapping.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Disk-Area and Circle-Mean Parseval Identities for Analytic and Harmonic Mappings

This module proves circle-mean and disk-area Parseval identities for complex-analytic functions on
the open unit ball `Metric.ball (0 : ℂ) 1`, together with their area-Jacobian consequences for
harmonic mappings `f = h + conj g` and radial derivatives `z * h' - conj (z * g')`.

## Main declarations

* `Complex.hasSum_circleMean_sq_of_analyticOnNhd_ball`: circle-mean Parseval identity on
  `0 < ρ < 1` relating `(2 * π)⁻¹ ∫_0^{2π} ‖F (circleMap 0 ρ θ)‖^2` to `∑' k, ‖a_k‖^2 * ρ^(2k)`.
* `Complex.integrableOn_norm_sq_ball_of_analyticOnNhd`,
  `Complex.hasSum_diskArea_norm_sq_of_analyticOnNhd_ball`,
  `Complex.setIntegral_ball_norm_sq_eq_tsum`: integrability and disk-area Parseval identity
  `π⁻¹ ∫_{B(0,r)} ‖F z‖^2 = ∑' k, ‖a_k‖^2 / (k + 1) * r^(2*(k+1))` for `0 ≤ r < 1`.
* `Complex.hasSum_diskArea_complexJacobian_add_conj`,
  `Complex.setIntegral_ball_complexJacobian_add_conj`: disk-area integral of `complexJacobian` for
  canonical harmonic decompositions `h + conj g`.
* `Complex.hasSum_diskArea_complexJacobian_radialDeriv`,
  `Complex.setIntegral_ball_complexJacobian_radialDeriv`: disk-area integral of `complexJacobian`
  for `z * deriv h z - conj (z * deriv g z)`, yielding the `(n + 1)^3` weight.

## References

* Sujoy Majumder, Nabadwip Sarkar, Molla Basir Ahamed, *Differential Operators, Multiple Schwarz
  Functions, and the Bohr Radius of Stable Harmonic Maps*, arXiv:2511.11064 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace Complex

open Filter MeasureTheory Metric Real Set
open scoped ComplexConjugate

private lemma diffContOnCl_ball_of_analyticOnNhd {F : ℂ → ℂ} {ρ : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1)) (hρ_lt : ρ < 1) :
    DiffContOnCl ℂ F (ball (0 : ℂ) ρ) := by
  have hdiff : DifferentiableOn ℂ F (closedBall (0 : ℂ) ρ) :=
    hF.differentiableOn.mono (closedBall_subset_ball hρ_lt)
  exact ⟨hdiff.mono ball_subset_closedBall,
    hdiff.continuousOn.mono (closure_ball_subset_closedBall)⟩

private lemma cauchyPowerSeries_coeff_eq_iteratedDeriv_div_factorial {F : ℂ → ℂ} {ρ : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1)) (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (k : ℕ) :
    (cauchyPowerSeries F 0 ρ).coeff k = iteratedDeriv k F 0 / (k.factorial : ℂ) := by
  have hcl := diffContOnCl_ball_of_analyticOnNhd hF hρ_lt
  have hci := hcl.circleIntegral_one_div_sub_center_pow_smul hρ_pos k
  have hpow : (∮ z in C(0, ρ), (1 / (z - 0)) ^ k • (z - 0)⁻¹ • F z) =
      ∮ z in C(0, ρ), (1 / (z - 0) ^ (k + 1)) • F z := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hz : circleMap 0 ρ θ - 0 ≠ 0 := by
      simpa using circleMap_ne_center hρ_pos.ne' (c := 0) (θ := θ)
    simp only [deriv_circleMap, smul_eq_mul, one_div, inv_pow]
    field_simp [hz]
    ring
  have hcoeff : (cauchyPowerSeries F 0 ρ).coeff k =
      cauchyPowerSeries F 0 ρ k (fun _ ↦ 1) := rfl
  rw [hcoeff, cauchyPowerSeries_apply, hpow, hci, smul_eq_mul, smul_eq_mul]
  have hpi : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  field_simp [hpi]

private lemma fourier_neg_nat_eq_circleMap {ρ : ℝ} (hρ : ρ ≠ 0) (k : ℕ) (θ : ℝ) :
    AddCircle.fourier (-(k : ℤ)) (θ : AddCircle (2 * π)) =
      (ρ : ℂ) ^ k * circleMap 0 ρ θ ^ (-(k : ℤ)) := by
  rw [AddCircle.fourier_coe_apply, circleMap_zero_zpow, circleMap_zero]
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ
  have h2pi : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hexp :
      2 * (π : ℂ) * I * (-(k : ℂ)) * (θ : ℂ) / (2 * (π : ℂ)) =
        -(k : ℂ) * (θ : ℂ) * I := by
    field_simp [h2pi]
  push_cast
  rw [hexp, zpow_neg, zpow_natCast, mul_left_comm, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero k hρc), one_mul]

private lemma fourierCoeffOn_circleMap_nat {F : ℂ → ℂ} {ρ : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1)) (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) (k : ℕ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ F (circleMap 0 ρ θ)) (k : ℤ) =
      (ρ : ℂ) ^ k * (iteratedDeriv k F 0 / (k.factorial : ℂ)) := by
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero]
  have hcongr :
      (∫ θ in 0..2 * π,
        AddCircle.fourier (-(k : ℤ)) (θ : AddCircle (2 * π)) • F (circleMap 0 ρ θ)) =
      (ρ : ℂ) ^ k *
        ∫ θ in 0..2 * π, circleMap 0 ρ θ ^ (-(k : ℤ)) • F (circleMap 0 ρ θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [fourier_neg_nat_eq_circleMap hρ_pos.ne' k θ, smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [hcongr, real_smul, ofReal_div, ofReal_one, ofReal_mul, ofReal_ofNat]
  rw [← cauchyPowerSeries_coeff_eq_iteratedDeriv_div_factorial hF hρ_pos hρ_lt k,
    TauCeti.coeff_cauchyPowerSeries F 0 hρ_pos.ne' k, smul_eq_mul]
  ring

private lemma fourierCoeffOn_circleMap_neg {F : ℂ → ℂ} {ρ : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1)) (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    {i : ℤ} (hi : i < 0) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ F (circleMap 0 ρ θ)) i = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -((m + 1 : ℕ) : ℤ) := ⟨(-i - 1).toNat, by omega⟩
  have hcl := diffContOnCl_ball_of_analyticOnNhd hF hρ_lt
  have hzero := hcl.intervalIntegral_circleMap_zpow_smul_eq_zero hρ_pos.le
    (m := ((m + 1 : ℕ) : ℤ)) (by positivity)
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero]
  have hcongr :
      (∫ θ in 0..2 * π,
        AddCircle.fourier (-(-((m + 1 : ℕ) : ℤ))) (θ : AddCircle (2 * π)) • F (circleMap 0 ρ θ)) =
      ((ρ : ℂ) ^ ((m + 1 : ℕ) : ℤ))⁻¹ *
        ∫ θ in 0..2 * π,
          circleMap 0 ρ θ ^ ((m + 1 : ℕ) : ℤ) • F (circleMap 0 ρ θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [neg_neg, AddCircle.fourier_coe_apply, circleMap_zero_zpow]
    simp only [circleMap_zero, smul_eq_mul]
    have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ_pos.ne'
    have h2pi : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hexp :
        2 * (π : ℂ) * I * ((m : ℂ) + 1) * (θ : ℂ) / (2 * (π : ℂ)) =
          ((m : ℂ) + 1) * (θ : ℂ) * I := by
      field_simp [h2pi]
    push_cast
    rw [hexp]
    field_simp [hρc]
  rw [hcongr, hzero, mul_zero, smul_zero]

/-- **Circle-mean Parseval identity.** If `F : ℂ → ℂ` is analytic on `Metric.ball (0 : ℂ) 1` and
`0 < ρ < 1`, then the `L²` circle mean `(2 * π)⁻¹ ∫_0^{2π} ‖F (circleMap 0 ρ θ)‖ ^ 2` equals the
sum of `‖iteratedDeriv k F 0 / k!‖ ^ 2 * ρ ^ (2 * k)` over `k : ℕ`. -/
theorem hasSum_circleMean_sq_of_analyticOnNhd_ball {F : ℂ → ℂ} {ρ : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1)) (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) :
    HasSum (fun k : ℕ ↦ ‖iteratedDeriv k F 0 / (k.factorial : ℂ)‖ ^ 2 * ρ ^ (2 * k))
      ((2 * π)⁻¹ * ∫ θ in 0..2 * π, ‖F (circleMap 0 ρ θ)‖ ^ 2) := by
  let φ : ℝ → ℂ := fun θ ↦ F (circleMap 0 ρ θ)
  have hcont : Continuous φ :=
    (hF.differentiableOn.mono (closedBall_subset_ball hρ_lt)).continuousOn.comp_continuous
      (continuous_circleMap 0 ρ) fun θ ↦ circleMap_mem_closedBall 0 hρ_pos.le θ
  have hL2 : MemLp φ 2 (volume.restrict (Ioc 0 (2 * π))) :=
    hcont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self 2
  have hparseval := AddCircle.hasSum_sq_fourierCoeffOn Real.two_pi_pos hL2
  simp only [sub_zero, smul_eq_mul] at hparseval
  have hnat : HasSum (fun k : ℕ ↦ ‖AddCircle.fourierCoeffOn Real.two_pi_pos φ (k : ℤ)‖ ^ 2)
      ((2 * π)⁻¹ * ∫ θ in 0..2 * π, ‖φ θ‖ ^ 2) := by
    refine (Nat.cast_injective.hasSum_iff ?_).mpr hparseval
    intro i hi
    have hi_neg : i < 0 := by
      by_contra hge
      exact hi ⟨i.toNat, Int.toNat_of_nonneg (not_lt.mp hge)⟩
    rw [fourierCoeffOn_circleMap_neg hF hρ_pos hρ_lt hi_neg, norm_zero, sq, mul_zero]
  refine hnat.congr_fun fun k ↦ ?_
  rw [fourierCoeffOn_circleMap_nat hF hρ_pos hρ_lt k, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hρ_pos.le, mul_pow, ← pow_mul, mul_comm k 2, mul_comm]

/-- If `F : ℂ → ℂ` is analytic on `Metric.ball (0 : ℂ) 1` and `r < 1`, then `z ↦ ‖F z‖ ^ 2` is
integrable on `Metric.ball (0 : ℂ) r`. -/
theorem integrableOn_norm_sq_ball_of_analyticOnNhd {F : ℂ → ℂ} {r : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1)) (hr : r < 1) :
    IntegrableOn (fun z : ℂ ↦ ‖F z‖ ^ 2) (ball (0 : ℂ) r) := by
  rcases le_or_gt r 0 with hr0 | hr0
  · rw [ball_eq_empty.mpr hr0]
    exact integrableOn_empty
  · have hcont : ContinuousOn (fun z : ℂ ↦ ‖F z‖ ^ 2) (closedBall (0 : ℂ) r) :=
      ((hF.continuousOn.mono (closedBall_subset_ball hr)).norm).pow 2
    exact (hcont.integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set
      ball_subset_closedBall

private lemma integral_ball_eq_radial_circleMap {F : ℂ → ℂ} {r : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1)) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∫ z in ball (0 : ℂ) r, ‖F z‖ ^ 2) =
      ∫ ρ in 0..r, ρ * ∫ θ in 0..2 * π, ‖F (circleMap 0 ρ θ)‖ ^ 2 := by
  have hae : ball (0 : ℂ) r =ᵐ[volume] closedBall (0 : ℂ) r := by
    have hdiff : closedBall (0 : ℂ) r \ ball (0 : ℂ) r = sphere (0 : ℂ) r := by
      ext z
      simp only [Set.mem_sdiff, mem_closedBall, mem_ball, mem_sphere, not_lt]
      exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩
    exact ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr ball_subset_closedBall],
      by rw [hdiff]; exact Measure.addHaar_sphere volume (0 : ℂ) r⟩
  have hann : {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ r} = closedBall (0 : ℂ) r := by
    ext z
    simp [mem_closedBall, dist_zero_right]
  have hint : IntegrableOn (fun z : ℂ ↦ ‖F z‖ ^ 2) {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ r} := by
    rw [hann]
    exact (((hF.continuousOn.mono (closedBall_subset_ball hr1)).norm).pow 2).integrableOn_compact
      (isCompact_closedBall (0 : ℂ) r)
  rw [setIntegral_congr_set hae, ← hann,
    TauCeti.integral_annulus_eq_integral_circleMap le_rfl hr0 hint]
  refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
  rw [smul_eq_mul]
  congr 1
  have hper : Function.Periodic (fun θ ↦ ‖F (circleMap 0 ρ θ)‖ ^ 2) (2 * π) := fun θ ↦ by
    simp only [periodic_circleMap 0 ρ θ]
  have hshift := hper.intervalIntegral_add_eq (-π) 0
  have hneg : -π + 2 * π = π := by ring
  have hzero : 0 + 2 * π = 2 * π := zero_add _
  rw [hneg, hzero] at hshift
  exact hshift

/-- **Disk-area Parseval identity.** If `F : ℂ → ℂ` is analytic on `Metric.ball (0 : ℂ) 1` and
`0 ≤ r < 1`, then `π⁻¹ ∫_{B(0,r)} ‖F z‖ ^ 2` is the sum over `k : ℕ` of
`‖iteratedDeriv k F 0 / k!‖ ^ 2 / (k + 1) * r ^ (2 * (k + 1))`. -/
theorem hasSum_diskArea_norm_sq_of_analyticOnNhd_ball {F : ℂ → ℂ} {r : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1)) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum
      (fun k : ℕ ↦
        ‖iteratedDeriv k F 0 / (k.factorial : ℂ)‖ ^ 2 / (k + 1 : ℝ) * r ^ (2 * (k + 1)))
      (π⁻¹ * ∫ z in ball (0 : ℂ) r, ‖F z‖ ^ 2) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp [ball_zero]
  · let a : ℕ → ℝ := fun k ↦ ‖iteratedDeriv k F 0 / (k.factorial : ℂ)‖ ^ 2
    let Φ : ℕ → ℝ → ℝ := fun k ρ ↦ 2 * π * a k * ρ ^ (2 * k + 1)
    let μ : Measure ℝ := volume.restrict (Ioc 0 r)
    have hΦ_int : ∀ k : ℕ, Integrable (Φ k) μ := fun k ↦ by
      have hcont : Continuous (Φ k) := by fun_prop
      exact hcont.integrableOn_Ioc
    have hΦ_val (k : ℕ) :
        ∫ ρ, Φ k ρ ∂μ = π * (a k / (k + 1 : ℝ) * r ^ (2 * (k + 1))) := by
      rw [← intervalIntegral.integral_of_le hr0, intervalIntegral.integral_const_mul,
        integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hexp : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
      rw [hexp]
      push_cast
      field_simp [hk1]
      ring
    have hΦ_norm (k : ℕ) :
        ∫ ρ, ‖Φ k ρ‖ ∂μ = π * (a k / (k + 1 : ℝ) * r ^ (2 * (k + 1))) := by
      have hnonneg : (fun ρ ↦ ‖Φ k ρ‖) =ᵐ[μ] Φ k := by
        refine (ae_restrict_mem measurableSet_Ioc).mono fun ρ hρ ↦ ?_
        have hpos : 0 ≤ Φ k ρ := by
          have ha : 0 ≤ a k := sq_nonneg _
          have hρ0 : 0 ≤ ρ := hρ.1.le
          positivity
        exact Real.norm_of_nonneg hpos
      rw [integral_congr_ae hnonneg, hΦ_val k]
    have hsum_r : Summable (fun k : ℕ ↦ a k * r ^ (2 * k)) :=
      (hasSum_circleMean_sq_of_analyticOnNhd_ball hF hr_pos hr1).summable
    have hΦ_sum : Summable (fun k ↦ ∫ ρ, ‖Φ k ρ‖ ∂μ) := by
      simp_rw [hΦ_norm]
      refine Summable.of_nonneg_of_le
        (fun k ↦ by positivity)
        (fun k ↦ ?_)
        (hsum_r.mul_left (π * r ^ 2))
      have hdiv : a k / (k + 1 : ℝ) ≤ a k := div_le_self (sq_nonneg _) (by linarith)
      have hpow : r ^ (2 * (k + 1)) = r ^ 2 * r ^ (2 * k) := by
        rw [← pow_add, show 2 + 2 * k = 2 * (k + 1) by ring]
      rw [hpow]
      calc
        π * (a k / (k + 1 : ℝ) * (r ^ 2 * r ^ (2 * k)))
            ≤ π * (a k * (r ^ 2 * r ^ (2 * k))) := by
              gcongr
        _ = π * r ^ 2 * (a k * r ^ (2 * k)) := by ring
    have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm hΦ_int hΦ_sum
    simp_rw [hΦ_val] at hswap
    have htsum_ae :
        (fun ρ ↦ ∑' k, Φ k ρ) =ᵐ[μ]
          (fun ρ ↦ ρ * ∫ θ in 0..2 * π, ‖F (circleMap 0 ρ θ)‖ ^ 2) := by
      refine (ae_restrict_mem measurableSet_Ioc).mono fun ρ hρ ↦ ?_
      have hρ_pos : 0 < ρ := hρ.1
      have hρ_lt : ρ < 1 := hρ.2.trans_lt hr1
      have hring := hasSum_circleMean_sq_of_analyticOnNhd_ball hF hρ_pos hρ_lt
      have hmul := (hring.mul_left (2 * π * ρ)).tsum_eq
      have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
      calc
        ∑' k, Φ k ρ = ∑' k, (2 * π * ρ) * (a k * ρ ^ (2 * k)) := by
              congr 1
              ext k
              simp only [Φ]
              rw [show 2 * k + 1 = 2 * k + 1 from rfl, pow_succ]
              ring
        _ = (2 * π * ρ) * ((2 * π)⁻¹ * ∫ θ in 0..2 * π, ‖F (circleMap 0 ρ θ)‖ ^ 2) := hmul
        _ = ρ * ∫ θ in 0..2 * π, ‖F (circleMap 0 ρ θ)‖ ^ 2 := by
              field_simp [h2pi]
    rw [integral_congr_ae htsum_ae, ← intervalIntegral.integral_of_le hr0,
      ← integral_ball_eq_radial_circleMap hF hr0 hr1] at hswap
    have hfinal := hswap.mul_left π⁻¹
    refine hfinal.congr_fun fun k ↦ ?_
    have hpi : π ≠ 0 := Real.pi_ne_zero
    dsimp [a]
    field_simp [hpi]

/-- Disk-area Parseval identity in `∑'` form for `F : ℂ → ℂ` analytic on `Metric.ball (0 : ℂ) 1`
and `0 ≤ r < 1`. -/
theorem setIntegral_ball_norm_sq_eq_tsum {F : ℂ → ℂ} {r : ℝ}
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1)) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    π⁻¹ * ∫ z in ball (0 : ℂ) r, ‖F z‖ ^ 2 =
      ∑' k : ℕ, ‖iteratedDeriv k F 0 / (k.factorial : ℂ)‖ ^ 2 / (k + 1 : ℝ) * r ^ (2 * (k + 1)) :=
  (hasSum_diskArea_norm_sq_of_analyticOnNhd_ball hF hr0 hr1).tsum_eq.symm

private lemma norm_iteratedDeriv_deriv_div_factorial_sq_div (F : ℂ → ℂ) (k : ℕ) :
    ‖iteratedDeriv k (deriv F) 0 / (k.factorial : ℂ)‖ ^ 2 / (k + 1 : ℝ) =
      (k + 1 : ℝ) * ‖iteratedDeriv (k + 1) F 0 / ((k + 1).factorial : ℂ)‖ ^ 2 := by
  have hk1 : (k + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero k
  have hfac : ((k + 1).factorial : ℂ) = (k + 1 : ℂ) * (k.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hcoef : iteratedDeriv k (deriv F) 0 / (k.factorial : ℂ) =
      (k + 1 : ℂ) * (iteratedDeriv (k + 1) F 0 / ((k + 1).factorial : ℂ)) := by
    rw [← iteratedDeriv_succ', hfac]
    field_simp [hk1]
  rw [hcoef, norm_mul]
  have hnorm_k1 : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by
    rw [show (k + 1 : ℂ) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hnorm_k1, mul_pow]
  have hk1r : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hk1r]

/-- **Disk-area Jacobian Parseval identity for canonical harmonic decompositions.** For
`h, g : ℂ → ℂ` analytic on `Metric.ball (0 : ℂ) 1` and `0 ≤ r < 1`, the normalized area integral
`π⁻¹ ∫_{B(0,r)} complexJacobian (h + conj g)` equals the convergent series of
`(n + 1) * (‖a_{n+1}‖^2 - ‖b_{n+1}‖^2) * r^(2*(n+1))`. -/
theorem hasSum_diskArea_complexJacobian_add_conj {h g : ℂ → ℂ} {r : ℝ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum
      (fun n : ℕ ↦
        (n + 1 : ℝ) *
          (‖iteratedDeriv (n + 1) h 0 / ((n + 1).factorial : ℂ)‖ ^ 2 -
            ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2) *
          r ^ (2 * (n + 1)))
      (π⁻¹ * ∫ z in ball (0 : ℂ) r, complexJacobian (fun w ↦ h w + conj (g w)) z) := by
  have hdh : AnalyticOnNhd ℂ (deriv h) (ball (0 : ℂ) 1) := hh.deriv
  have hdg : AnalyticOnNhd ℂ (deriv g) (ball (0 : ℂ) 1) := hg.deriv
  have hint_h := integrableOn_norm_sq_ball_of_analyticOnNhd hdh hr1
  have hint_g := integrableOn_norm_sq_ball_of_analyticOnNhd hdg hr1
  have hcongr :
      (∫ z in ball (0 : ℂ) r, complexJacobian (fun w ↦ h w + conj (g w)) z) =
      (∫ z in ball (0 : ℂ) r, ‖deriv h z‖ ^ 2) - ∫ z in ball (0 : ℂ) r, ‖deriv g z‖ ^ 2 := by
    have hEq : EqOn (fun z ↦ complexJacobian (fun w ↦ h w + conj (g w)) z)
        (fun z ↦ ‖deriv h z‖ ^ 2 - ‖deriv g z‖ ^ 2) (ball (0 : ℂ) r) := by
      intro z hz
      have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz
      exact complexJacobian_add_conj (hh z hz1).differentiableAt (hg z hz1).differentiableAt
    rw [setIntegral_congr_fun measurableSet_ball hEq, integral_sub hint_h hint_g]
  have hsum :=
    (hasSum_diskArea_norm_sq_of_analyticOnNhd_ball hdh hr0 hr1).sub
      (hasSum_diskArea_norm_sq_of_analyticOnNhd_ball hdg hr0 hr1)
  rw [← mul_sub, ← hcongr] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [norm_iteratedDeriv_deriv_div_factorial_sq_div h n,
    norm_iteratedDeriv_deriv_div_factorial_sq_div g n]
  ring

/-- `∑'` form of `Complex.hasSum_diskArea_complexJacobian_add_conj`. -/
theorem setIntegral_ball_complexJacobian_add_conj {h g : ℂ → ℂ} {r : ℝ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    π⁻¹ * ∫ z in ball (0 : ℂ) r, complexJacobian (fun w ↦ h w + conj (g w)) z =
      ∑' n : ℕ,
        (n + 1 : ℝ) *
          (‖iteratedDeriv (n + 1) h 0 / ((n + 1).factorial : ℂ)‖ ^ 2 -
            ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2) *
          r ^ (2 * (n + 1)) :=
  (hasSum_diskArea_complexJacobian_add_conj hh hg hr0 hr1).tsum_eq.symm

private lemma iteratedDeriv_id_mul_deriv_div_factorial {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1)) (n : ℕ) :
    iteratedDeriv (n + 1) (fun z ↦ z * deriv F z) 0 / ((n + 1).factorial : ℂ) =
      (n + 1 : ℂ) * (iteratedDeriv (n + 1) F 0 / ((n + 1).factorial : ℂ)) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hd : ContDiffAt ℂ (1 + n) (deriv F) 0 := (hF.deriv 0 h0).contDiffAt
  have hshift := TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul 1 n hd
  have hfun : (fun z : ℂ ↦ (z - 0) ^ 1 • deriv F z) = fun z ↦ z * deriv F z := by
    ext z
    simp [sub_zero, pow_one, smul_eq_mul]
  rw [hfun, Nat.add_comm 1 n] at hshift
  simp only [smul_eq_mul, ← div_eq_inv_mul] at hshift
  rw [hshift, ← iteratedDeriv_succ']
  have hk1 : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hfac : ((n + 1).factorial : ℂ) = (n + 1 : ℂ) * (n.factorial : ℂ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  rw [hfac]
  field_simp [hk1]

/-- **Radial-derivative disk-area Jacobian Parseval identity.** For `h, g : ℂ → ℂ` analytic on
`Metric.ball (0 : ℂ) 1` and `0 ≤ r < 1`, applying the harmonic area Jacobian formula to the radial
derivative `w ↦ w * deriv h w - conj (w * deriv g w)` yields the `(n + 1)^3`-weighted series
`HasSum`. -/
theorem hasSum_diskArea_complexJacobian_radialDeriv {h g : ℂ → ℂ} {r : ℝ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum
      (fun n : ℕ ↦
        (n + 1 : ℝ) ^ 3 *
          (‖iteratedDeriv (n + 1) h 0 / ((n + 1).factorial : ℂ)‖ ^ 2 -
            ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2) *
          r ^ (2 * (n + 1)))
      (π⁻¹ *
        ∫ z in ball (0 : ℂ) r,
          complexJacobian (fun w ↦ w * deriv h w - conj (w * deriv g w)) z) := by
  let hd : ℂ → ℂ := fun w ↦ w * deriv h w
  let gd : ℂ → ℂ := fun w ↦ -(w * deriv g w)
  have hhd : AnalyticOnNhd ℂ hd (ball (0 : ℂ) 1) := analyticOnNhd_id.mul hh.deriv
  have hgd : AnalyticOnNhd ℂ gd (ball (0 : ℂ) 1) := (analyticOnNhd_id.mul hg.deriv).neg
  have hfun : (fun w ↦ hd w + conj (gd w)) = fun w ↦ w * deriv h w - conj (w * deriv g w) := by
    ext w
    simp [hd, gd, map_neg, sub_eq_add_neg]
  have hsum := hasSum_diskArea_complexJacobian_add_conj hhd hgd hr0 hr1
  rw [hfun] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have h1 : ‖iteratedDeriv (n + 1) hd 0 / ((n + 1).factorial : ℂ)‖ =
      (n + 1 : ℝ) * ‖iteratedDeriv (n + 1) h 0 / ((n + 1).factorial : ℂ)‖ := by
    simp only [hd, iteratedDeriv_id_mul_deriv_div_factorial hh n, norm_mul]
    rw [show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have h2 : ‖iteratedDeriv (n + 1) gd 0 / ((n + 1).factorial : ℂ)‖ =
      (n + 1 : ℝ) * ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ := by
    have hneg : gd = -(fun w ↦ w * deriv g w) := rfl
    rw [hneg, iteratedDeriv_neg, neg_div, norm_neg,
      iteratedDeriv_id_mul_deriv_div_factorial hg n, norm_mul,
      show (n + 1 : ℂ) = ((n + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [h1, h2]
  ring

/-- `∑'` form of `Complex.hasSum_diskArea_complexJacobian_radialDeriv`. -/
theorem setIntegral_ball_complexJacobian_radialDeriv {h g : ℂ → ℂ} {r : ℝ}
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    π⁻¹ *
        ∫ z in ball (0 : ℂ) r,
          complexJacobian (fun w ↦ w * deriv h w - conj (w * deriv g w)) z =
      ∑' n : ℕ,
        (n + 1 : ℝ) ^ 3 *
          (‖iteratedDeriv (n + 1) h 0 / ((n + 1).factorial : ℂ)‖ ^ 2 -
            ‖iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ)‖ ^ 2) *
          r ^ (2 * (n + 1)) :=
  (hasSum_diskArea_complexJacobian_radialDeriv hh hg hr0 hr1).tsum_eq.symm

end Complex
