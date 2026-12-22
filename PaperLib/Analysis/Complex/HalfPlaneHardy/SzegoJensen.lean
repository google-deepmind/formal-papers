module

public import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
public import PaperLib.Analysis.Complex.HalfPlaneHardy.HardySpace
public import TauCeti.Analysis.Fourier.Hardy.DiskFunction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.Complex.JensenFormula
import TauCeti.Analysis.Fourier.Hardy.BoundaryUniqueness
import TauCeti.Analysis.Fourier.Hardy.ReproducingKernel

/-!
# Cayley Pullback, Boundary Uniqueness, and Szegő--Jensen Inequality

This module transfers right-half-plane Hardy functions (`Complex.IsRightHalfPlaneHardy`) to the
unit-disk Hardy space `TauCeti.HardySpace` via the generalized Cayley transform
`Complex.rightHalfPlaneCayley`, and deduces half-plane boundary uniqueness, almost-everywhere
nonvanishing, and the Szegő--Jensen logarithmic integral inequality:

1. **Cayley pullback (`Complex.IsRightHalfPlaneHardy.exists_hardySpace_pullback`)**:
   for `(F, f)` in `IsRightHalfPlaneHardy` at abscissa `σ₀` and any `D > 0`, constructs
   `h : TauCeti.HardySpace` whose disk function satisfies
   `h.diskFunction z = F (rightHalfPlaneCayley σ₀ D z)` on `Metric.ball 0 1` and whose boundary
   trace equals `θ ↦ f (-D * Real.tan (θ / 2))` almost everywhere on `(-π, π)`.
2. **Boundary uniqueness and almost-everywhere nonvanishing**:
   `Complex.IsRightHalfPlaneHardy.ae_ne_zero`,
   `Complex.IsRightHalfPlaneHardy.eqOn_zero_of_ae_eq_zero_on_pos_measure`, and
   `Complex.IsRightHalfPlaneHardy.eqOn_zero_of_eq_zero_on_Ioo`.
3. **Szegő--Jensen inequality (`Complex.IsRightHalfPlaneHardy.szego_jensen_inequality`)**:
   for `D > 0` and `y₀ : ℝ` with `F ((σ₀ + D : ℝ) + y₀ * I) ≠ 0`, the Poisson-weighted functions
   `log ‖f t‖`, `posLog ‖f t‖`, and `negLog ‖f t‖` are integrable against
   `Real.poissonKernelRight D (t - y₀)` and satisfy
   `Real.log ‖F ((σ₀ + D : ℝ) + y₀ * I)‖ ≤
     ∫ t, Real.log ‖f t‖ * Real.poissonKernelRight D (t - y₀)`.

## Main declarations

* `Complex.IsRightHalfPlaneHardy.exists_hardySpace_pullback`: Cayley pullback from
  `IsRightHalfPlaneHardy` to `TauCeti.HardySpace`.
* `Complex.IsRightHalfPlaneHardy.ae_ne_zero`: almost-everywhere boundary nonvanishing.
* `Complex.IsRightHalfPlaneHardy.eqOn_zero_of_ae_eq_zero_on_pos_measure`,
  `Complex.IsRightHalfPlaneHardy.eqOn_zero_of_eq_zero_on_Ioo`: half-plane boundary uniqueness on
  sets of positive measure and nonempty open intervals.
* `Complex.IsRightHalfPlaneHardy.szego_jensen_inequality`: Poisson-weighted Szegő--Jensen
  logarithmic integral inequality on open right half-planes.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Complex

section SzegoJensen

/-! #### Bounded Analytic Radial Limits in `TauCeti.HardySpace` -/

/-- Any bounded holomorphic function `G` on `Metric.ball 0 1` that has a.e. radial limits `g` on
`UnitAddCircle` defines an element `h : TauCeti.HardySpace` with `h.diskFunction = G` on
`Metric.ball 0 1` and `h =ᵐ g`. -/
private lemma exists_hardySpace_of_bounded_analytic_radial_limit
    {G : ℂ → ℂ} (hG_anal : AnalyticOnNhd ℂ G (Metric.ball 0 1))
    {M : ℝ} (hG_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖G z‖ ≤ M)
    {g : UnitAddCircle → ℂ} (hg_meas : AEStronglyMeasurable g AddCircle.haarAddCircle)
    (hg_lim : ∀ᵐ t ∂AddCircle.haarAddCircle,
      Tendsto (fun r : ℝ ↦ G ((r : ℂ) * (AddCircle.toCircle t : ℂ))) (𝓝[<] 1) (𝓝 (g t))) :
    ∃ h : TauCeti.HardySpace,
      (∀ z ∈ Metric.ball (0 : ℂ) 1, h.diskFunction z = G z) ∧
      (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle] g := by
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) := hG_anal.differentiableOn
  have hg_bound : ∀ᵐ t ∂AddCircle.haarAddCircle, ‖g t‖ ≤ M := by
    filter_upwards [hg_lim] with t ht
    refine le_of_tendsto ht.norm ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    refine hG_le _ ?_
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1, Circle.norm_coe, mul_one]
    exact hr.2
  have hg_memLp : MemLp g 2 (AddCircle.haarAddCircle (T := 1)) :=
    MemLp.of_bound hg_meas M hg_bound
  let fLp : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) := hg_memLp.toLp g
  have hcoeff_lim : ∀ n : ℤ,
      Tendsto (fun r : ℝ ↦ ∫ t : UnitAddCircle,
        @AddCircle.fourier 1 (-n) t • G ((r : ℂ) *
            (AddCircle.toCircle t : ℂ)) ∂AddCircle.haarAddCircle)
        (𝓝[<] 1) (𝓝 (AddCircle.fourierCoeff fLp n)) := by
    intro n
    have hfn : AddCircle.fourierCoeff fLp n =
        ∫ t : UnitAddCircle, @AddCircle.fourier 1 (-n) t • g t ∂AddCircle.haarAddCircle := by
      rw [AddCircle.fourierCoeff_congr_ae hg_memLp.coeFn_toLp]; rfl
    rw [hfn]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M) ?_ ?_
      (integrable_const M) ?_
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hcont : Continuous (fun t : UnitAddCircle ↦
          @AddCircle.fourier 1 (-n) t • G ((r : ℂ) * (AddCircle.toCircle t : ℂ))) := by
        refine (AddCircle.fourier (-n)).continuous.smul (hG_anal.continuousOn.comp_continuous
          (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle))
          fun t ↦ ?_)
        rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hr.1, Circle.norm_coe, mul_one]
        exact hr.2
      exact hcont.aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      refine .of_forall fun t ↦ ?_
      rw [smul_eq_mul, norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
      refine hG_le _ ?_
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr.1, Circle.norm_coe, mul_one]
      exact hr.2
    · filter_upwards [hg_lim] with t ht
      exact tendsto_const_nhds.smul ht
  have hrad_circle : ∀ (r : ℝ), 0 < r → r < 1 → ∀ n : ℤ,
      (∫ t : UnitAddCircle,
        @AddCircle.fourier 1 (-n) t • G ((r : ℂ) *
            (AddCircle.toCircle t : ℂ)) ∂AddCircle.haarAddCircle) =
        (r : ℂ) ^ n * ((2 * π * I : ℂ)⁻¹ * ∮ z in C(0, r), z ^ (-n - 1) * G z) := by
    intro r hr0 _ n
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
      ← AddCircle.intervalIntegral_preimage 1 0, zero_add]
    have hchg := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ Complex.exp (-(n : ℂ) * (θ : ℂ) * I) *
        G ((r : ℂ) * Complex.exp ((θ : ℂ) * I)))
      (c := 2 * π) Real.two_pi_pos.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one] at hchg
    have hlhs : (∫ a in (0 : ℝ)..1,
        @AddCircle.fourier 1 (-n) (a : UnitAddCircle) •
          G ((r : ℂ) * (AddCircle.toCircle (a : UnitAddCircle) : ℂ))) =
        (2 * (π : ℂ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
          Complex.exp (-(n : ℂ) * (θ : ℂ) * I) *
            G ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
      have hlhs1 : (∫ a in (0 : ℝ)..1,
          @AddCircle.fourier 1 (-n) (a : UnitAddCircle) •
            G ((r : ℂ) * (AddCircle.toCircle (a : UnitAddCircle) : ℂ))) =
          ∫ a in (0 : ℝ)..1,
            Complex.exp (-(n : ℂ) * ((2 * π * a : ℝ) : ℂ) * I) *
              G ((r : ℂ) * Complex.exp (((2 * π * a : ℝ) : ℂ) * I)) := by
        refine intervalIntegral.integral_congr fun a _ ↦ ?_
        rw [smul_eq_mul, AddCircle.fourier_coe_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
        congr 1
        · congr 1; push_cast; ring
        · congr 3; push_cast; ring
      rw [hlhs1, hchg, Complex.real_smul]
      push_cast; rfl
    rw [hlhs, circleIntegral]
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    have hcirc : (∫ θ in (0 : ℝ)..(2 * π),
        deriv (circleMap 0 r) θ • ((circleMap 0 r θ) ^ (-n - 1) * G (circleMap 0 r θ))) =
        I * (r : ℂ) ^ (-n) * ∫ θ in (0 : ℝ)..(2 * π),
          Complex.exp (-(n : ℂ) * (θ : ℂ) * I) *
            G ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [deriv_circleMap, circleMap_zero, smul_eq_mul]
      have hexp_ne : Complex.exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
      have hzpow : ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ (-n - 1) =
          (r : ℂ) ^ (-n - 1) * (Complex.exp ((θ : ℂ) * I)) ^ (-n - 1) := by
        rw [mul_zpow]
      have hrpow : (r : ℂ) * I * ((r : ℂ) ^ (-n - 1)) = I * (r : ℂ) ^ (-n) := by
        have h1 : (r : ℂ) * (r : ℂ) ^ (-n - 1) = (r : ℂ) ^ (1 + (-n - 1)) := by
          rw [zpow_add₀ hr_ne, zpow_one]
        rw [(by ring : (r : ℂ) * I * (r : ℂ) ^ (-n - 1) = I * ((r : ℂ) * (r : ℂ) ^ (-n - 1))),
          h1, (by omega : 1 + (-n - 1) = -n)]
      have hexppow : Complex.exp ((θ : ℂ) * I) * (Complex.exp ((θ : ℂ) * I)) ^ (-n - 1) =
          Complex.exp (-(n : ℂ) * (θ : ℂ) * I) := by
        have h1 : Complex.exp ((θ : ℂ) * I) * (Complex.exp ((θ : ℂ) * I)) ^ (-n - 1) =
            (Complex.exp ((θ : ℂ) * I)) ^ (1 + (-n - 1)) := by
          rw [zpow_add₀ hexp_ne, zpow_one]
        rw [h1, (by omega : 1 + (-n - 1) = -n), ← exp_intCast_mul]
        congr 1; push_cast; ring
      calc (r : ℂ) * Complex.exp ((θ : ℂ) * I) * I *
            (((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ (-n - 1) *
              G ((r : ℂ) * Complex.exp ((θ : ℂ) * I)))
          = ((r : ℂ) * I * (r : ℂ) ^ (-n - 1)) *
              (Complex.exp ((θ : ℂ) * I) * (Complex.exp ((θ : ℂ) * I)) ^ (-n - 1)) *
              G ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) := by rw [hzpow]; ring
        _ = I * (r : ℂ) ^ (-n) *
              (Complex.exp (-(n : ℂ) * (θ : ℂ) * I) *
                G ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) := by rw [hrpow, hexppow]; ring
    rw [hcirc]
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI_ne : (I : ℂ) ≠ 0 := I_ne_zero
    have hrn : (r : ℂ) ^ n * (r : ℂ) ^ (-n) = 1 := by
      rw [← zpow_add₀ hr_ne, add_neg_cancel, zpow_zero]
    set J := ∫ θ in (0 : ℝ)..(2 * π),
      Complex.exp (-(n : ℂ) * (θ : ℂ) * I) * G ((r : ℂ) * Complex.exp ((θ : ℂ) * I))
    calc (2 * (π : ℂ))⁻¹ * J
        = ((r : ℂ) ^ n * (r : ℂ) ^ (-n)) * ((2 * (π : ℂ))⁻¹ * J) := by rw [hrn, one_mul]
      _ = (r : ℂ) ^ n * ((2 * (π : ℂ) * I)⁻¹ * (I * (r : ℂ) ^ (-n) * J)) := by
          field_simp [hpi_ne, hI_ne]
  have hfLp_mem : fLp ∈ TauCeti.hardySubmodule := by
    rw [TauCeti.mem_hardySubmodule_iff]
    intro n hn
    apply tendsto_nhds_unique (hcoeff_lim n)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [hrad_circle r hr.1 hr.2 n]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n - 1)
    have hzero : (∮ z in C(0, r), z ^ (-n - 1) * G z) = 0 := by
      have hdiff_cl : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ m * G z) (Metric.closedBall 0 r) :=
        (differentiableOn_id.pow m).mul (hG_diff.mono (Metric.closedBall_subset_ball hr.2))
      have hcauchy :=
        (hdiff_cl.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.1.le
      refine (circleIntegral.integral_congr hr.1.le fun z _ ↦ ?_).trans hcauchy
      rw [hm, zpow_natCast]
    rw [hzero, mul_zero, mul_zero]
  let h : TauCeti.HardySpace := ⟨fLp, hfLp_mem⟩
  refine ⟨h, ?_, hg_memLp.coeFn_toLp⟩
  have hps_half : HasFPowerSeriesOnBall G (cauchyPowerSeries G 0 (1 / 2 : NNReal)) 0
      (1 / 2 : NNReal) :=
    (hG_diff.mono (Metric.closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)))
      |>.hasFPowerSeriesOnBall (by norm_num : (0 : NNReal) < 1 / 2)
  have hcoeff_pos : ∀ k : ℕ,
      AddCircle.fourierCoeff fLp (k : ℤ) = cauchyPowerSeries G 0 (1 / 2 : ℝ) k (fun _ ↦ 1) := by
    intro k
    have hcauchy_const : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        (2 * π * I : ℂ)⁻¹ * (∮ z in C(0, r), z ^ (-(k : ℤ) - 1) * G z) =
          (2 * π * I : ℂ)⁻¹ * ((2 * π * I / k.factorial) • iteratedDeriv k G 0) := by
      intro r hr
      congr 1
      have hdiff_cl : DifferentiableOn ℂ G (Metric.closedBall 0 r) :=
        hG_diff.mono (Metric.closedBall_subset_ball hr.2)
      have hderiv := hdiff_cl.circleIntegral_one_div_sub_center_pow_smul hr.1 k
      refine (circleIntegral.integral_congr hr.1.le fun z hz ↦ ?_).trans hderiv
      have hz_ne : z ≠ 0 := by
        intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; linarith [hr.1]
      rw [sub_zero, smul_eq_mul, one_div, ← zpow_natCast, ← zpow_neg,
        (by omega : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1)]
    have hlim1 : Tendsto (fun r : ℝ ↦ (r : ℂ) ^ (k : ℤ) *
        ((2 * π * I : ℂ)⁻¹ * ((2 * π * I / k.factorial) • iteratedDeriv k G 0)))
        (𝓝[<] 1) (𝓝 ((2 * π * I : ℂ)⁻¹ * ((2 * π * I / k.factorial) • iteratedDeriv k G 0))) := by
      have hc : Continuous (fun r : ℝ ↦ (r : ℂ) ^ k *
          ((2 * π * I : ℂ)⁻¹ * ((2 * π * I / k.factorial) • iteratedDeriv k G 0))) := by
        fun_prop
      simpa [zpow_natCast] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hlim2 : Tendsto (fun r : ℝ ↦
        ∫ t : UnitAddCircle, @AddCircle.fourier 1 (-(k : ℤ)) t • G ((r : ℂ) *
            (AddCircle.toCircle t : ℂ))
          ∂AddCircle.haarAddCircle) (𝓝[<] 1)
        (𝓝 ((2 * π * I : ℂ)⁻¹ * ((2 * π * I / k.factorial) • iteratedDeriv k G 0))) := by
      refine hlim1.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      rw [hrad_circle r hr.1 hr.2 (k : ℤ), hcauchy_const r hr]
    have heq1 := tendsto_nhds_unique (hcoeff_lim (k : ℤ)) hlim2
    rw [heq1, ← hcauchy_const (1 / 2) ⟨by norm_num, by norm_num⟩, cauchyPowerSeries_apply]
    simp only [sub_zero, one_div, smul_eq_mul]
    congr 1
    refine circleIntegral.integral_congr (by norm_num) fun z hz ↦ ?_
    have hz_ne : z ≠ 0 := by
      intro h0; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz; norm_num at hz
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, zpow_sub_one₀ hz_ne, mul_assoc]
  have heq_small : Set.EqOn h.diskFunction G (Metric.ball 0 (1 / 2)) := by
    intro w hw
    have hw_emem : w ∈ Metric.eball (0 : ℂ) ((1 / 2 : NNReal) : ℝ≥0∞) := by
      rw [Metric.eball_coe]; simpa using hw
    have hw1 : ‖w‖ < 1 := by
      have hw_half : ‖w‖ < 1 / 2 := by simpa [Metric.mem_ball] using hw
      linarith
    have hsumG := hps_half.hasSum hw_emem
    rw [zero_add] at hsumG
    refine (h.hasSum_diskFunction hw1).unique ?_
    refine hsumG.congr_fun fun k ↦ ?_
    have hcoe_eq : (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) = fLp := rfl
    rw [hcoe_eq, hcoeff_pos k]
    have h12 : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
    rw [h12, cauchyPowerSeries_apply, cauchyPowerSeries_apply]
    have hhom : (∮ z in C(0, 1 / 2), (w / (z - 0)) ^ k • (z - 0)⁻¹ • G z) =
        w ^ k * ∮ z in C(0, 1 / 2), (1 / (z - 0)) ^ k • (z - 0)⁻¹ • G z := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr (by norm_num) fun z _ ↦ ?_
      simp only [smul_eq_mul, div_eq_mul_inv, one_mul, mul_pow]; ring
    rw [hhom, smul_eq_mul, smul_eq_mul]; ring
  intro z hz
  exact h.analyticOnNhd_diskFunction.eqOn_of_preconnected_of_eventuallyEq hG_anal
    (convex_ball 0 1).isPreconnected (Metric.mem_ball_self zero_lt_one)
    (heq_small.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 (by norm_num))) hz

/-! #### Circle-Chart and Cayley-Boundary Measure Transport -/

/-- Canonical angle chart `UnitAddCircle → [-π, π)` induced by `AddCircle.equivIco 1 (-1/2)`. -/
private def cayleyAngle (u : UnitAddCircle) : ℝ :=
  2 * π * (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) u : ℝ)

private lemma measurableEmbedding_cayleyAngle : MeasurableEmbedding cayleyAngle := by
  have hemb1 : MeasurableEmbedding (fun u : UnitAddCircle ↦
      (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) u : ℝ)) :=
    (MeasurableEmbedding.subtypeVal measurableSet_Ico).comp
      (AddCircle.measurableEquivIco (1 : ℝ) (-(1 / 2))).measurableEmbedding
  have hemb2 : MeasurableEmbedding (fun x : ℝ ↦ 2 * π * x) :=
    (Homeomorph.mulLeft₀ (2 * π) Real.two_pi_pos.ne').measurableEmbedding
  exact hemb2.comp hemb1

private lemma map_cayleyAngle_haarAddCircle :
    (AddCircle.haarAddCircle (T := 1)).map cayleyAngle =
      (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Set.Ioo (-π) π) := by
  have hhaar : (AddCircle.haarAddCircle (T := 1) : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hmap1 : (AddCircle.haarAddCircle (T := 1)).map
      (fun u : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) u : ℝ)) =
      volume.restrict (Set.Ico (-(1 / 2 : ℝ)) (1 / 2)) := by
    rw [hhaar]
    convert AddCircle.map_coe_equivIco_volume (T := 1) (-(1 / 2 : ℝ)) using 2
    norm_num
  have hm1 : Measurable (fun u : UnitAddCircle ↦
      (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) u : ℝ)) :=
    measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) (-(1 / 2))).measurable
  have hcomp : cayleyAngle = (fun x : ℝ ↦ 2 * π * x) ∘
      (fun u : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) u : ℝ)) := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_mul (2 * π)) hm1, hmap1,
    Measure.restrict_congr_set Ioo_ae_eq_Ico.symm]
  ext s hs
  rw [Measure.map_apply (measurable_const_mul (2 * π)) hs, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Measure.restrict_apply ((measurable_const_mul (2 * π)) hs),
    Measure.restrict_apply hs]
  have hpre : (fun x : ℝ ↦ 2 * π * x) ⁻¹' s ∩ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) =
      (fun x : ℝ ↦ 2 * π * x) ⁻¹' (s ∩ Set.Ioo (-π) π) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    constructor
    · rintro ⟨hx1, hx2, hx3⟩
      exact ⟨hx1, by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    · rintro ⟨hx1, hx2, hx3⟩
      exact ⟨hx1, by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  rw [hpre, Real.volume_preimage_mul_left Real.two_pi_pos.ne',
    abs_of_pos (inv_pos.mpr Real.two_pi_pos), ENNReal.ofReal_inv_of_pos Real.two_pi_pos]

private lemma integrable_comp_cayleyAngle_iff {E : Type*} [NormedAddCommGroup E]
    (φ : ℝ → E) :
    Integrable (fun u : UnitAddCircle ↦ φ (cayleyAngle u)) (AddCircle.haarAddCircle (T := 1)) ↔
      IntegrableOn φ (Set.Ioo (-π) π) volume := by
  have h1 := measurableEmbedding_cayleyAngle.integrable_map_iff (μ := AddCircle.haarAddCircle)
    (g := φ)
  rw [map_cayleyAngle_haarAddCircle] at h1
  have hc0 : (ENNReal.ofReal (2 * π))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hct : (ENNReal.ofReal (2 * π))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  exact h1.symm.trans (integrable_smul_measure hc0 hct)

private lemma integral_comp_cayleyAngle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) :
    ∫ u : UnitAddCircle, φ (cayleyAngle u) ∂AddCircle.haarAddCircle =
      (2 * π)⁻¹ • ∫ θ in Set.Ioo (-π) π, φ θ := by
  rw [← measurableEmbedding_cayleyAngle.integral_map, map_cayleyAngle_haarAddCircle,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le]

private lemma ae_comp_cayleyAngle_iff {P : ℝ → Prop} :
    (∀ᵐ u ∂AddCircle.haarAddCircle (T := 1), P (cayleyAngle u)) ↔
      ∀ᵐ θ ∂volume.restrict (Set.Ioo (-π) π), P θ := by
  have h1 := measurableEmbedding_cayleyAngle.ae_map_iff (μ := AddCircle.haarAddCircle) (p := P)
  rw [map_cayleyAngle_haarAddCircle] at h1
  have hc0 : (ENNReal.ofReal (2 * π))⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  rw [← h1]
  simp only [ae_iff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc0, false_or]

private lemma cayleyAngle_ae_mem_Ioo :
    ∀ᵐ u ∂AddCircle.haarAddCircle (T := 1), cayleyAngle u ∈ Set.Ioo (-π) π :=
  ae_comp_cayleyAngle_iff.mpr (ae_restrict_mem measurableSet_Ioo)

private lemma coe_cayleyAngle_div_two_pi (u : UnitAddCircle) :
    ((cayleyAngle u / (2 * π) : ℝ) : UnitAddCircle) = u := by
  have hdiv : cayleyAngle u / (2 * π) = (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) u : ℝ) := by
    simp only [cayleyAngle]
    field_simp [Real.two_pi_pos.ne']
  rw [hdiv]
  exact AddCircle.coe_equivIco (p := 1) (a := -(1 / 2))

private lemma measurable_neg_mul_tan_div_two (D : ℝ) :
    Measurable (fun θ : ℝ ↦ -D * Real.tan (θ / 2)) := by
  have htan : Measurable Real.tan := by
    have : Real.tan = fun x ↦ Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
    rw [this]
    exact Real.measurable_sin.div Real.measurable_cos
  exact (htan.comp (measurable_id.div_const 2)).const_mul (-D)

/-- The boundary Cayley map `θ ↦ -D * tan (θ / 2)` is a measure-class isomorphism between
`(-π, π)` and `ℝ`: a property holds a.e. on `(-π, π)` under `θ ↦ -D * tan (θ / 2)` iff it holds
a.e. on `ℝ`. -/
private lemma ae_comp_neg_mul_tan_iff {D : ℝ} (hD : 0 < D) {P : ℝ → Prop} :
    (∀ᵐ θ ∂volume.restrict (Set.Ioo (-π) π), P (-D * Real.tan (θ / 2))) ↔
      ∀ᵐ t : ℝ ∂volume, P t := by
  have hmeas_iff : ∀ S : Set ℝ, MeasurableSet S →
      (volume.restrict (Set.Ioo (-π) π) ((fun θ : ℝ ↦ -D * Real.tan (θ / 2)) ⁻¹' S) = 0 ↔
        volume S = 0) := by
    intro S hS
    let g : ℝ → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
    have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t ↦
      Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
    have hg_le_one : ∀ t : ℝ, g t ≤ 1 := fun t ↦ by
      dsimp only [g]
      by_cases ht : t ∈ S <;> simp [ht]
    have hint_R : Integrable (fun t : ℝ ↦ Real.poissonKernelRight D t * g t) volume := by
      refine (Real.integrable_poissonKernelRight hD).mono' ?_ (.of_forall fun t ↦ ?_)
      · exact (Real.continuous_poissonKernelRight hD.ne').aestronglyMeasurable.mul
          (aestronglyMeasurable_const.indicator hS)
      · rw [Real.norm_of_nonneg (mul_nonneg (Real.poissonKernelRight_nonneg hD.le t) (hg_nonneg t))]
        exact mul_le_of_le_one_right (Real.poissonKernelRight_nonneg hD.le t) (hg_le_one t)
    have hint_Ioo : IntegrableOn (fun θ : ℝ ↦ g (-D * Real.tan (θ / 2)))
        (Set.Ioo (-π) π) volume :=
      (Real.integrable_poissonKernelRight_iff hD g).mp hint_R
    have hcov : (2 * π)⁻¹ * ∫ θ in Set.Ioo (-π) π, g (-D * Real.tan (θ / 2)) =
        ∫ t : ℝ, Real.poissonKernelRight D t * g t := by
      simpa only [smul_eq_mul] using Real.integral_Ioo_neg_pi_pi_comp_tan hD g
    have hlhs_iff : ∫ θ in Set.Ioo (-π) π, g (-D * Real.tan (θ / 2)) = 0 ↔
        volume.restrict (Set.Ioo (-π) π) ((fun θ : ℝ ↦ -D * Real.tan (θ / 2)) ⁻¹' S) = 0 := by
      rw [integral_eq_zero_iff_of_nonneg (fun θ ↦ hg_nonneg _) hint_Ioo,
        Filter.EventuallyEq, ae_iff]
      refine iff_of_eq (congrArg (fun E ↦ volume.restrict (Set.Ioo (-π) π) E = 0) ?_)
      ext θ
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Pi.zero_apply, g]
      simp
    have hrhs_iff : ∫ t : ℝ, Real.poissonKernelRight D t * g t = 0 ↔ volume S = 0 := by
      rw [integral_eq_zero_iff_of_nonneg
        (fun t ↦ mul_nonneg (Real.poissonKernelRight_nonneg hD.le t) (hg_nonneg t)) hint_R,
        Filter.EventuallyEq, ae_iff]
      refine iff_of_eq (congrArg (fun E ↦ volume E = 0) ?_)
      ext t
      have hpos : Real.poissonKernelRight D t ≠ 0 := (Real.poissonKernelRight_pos hD t).ne'
      simp only [Set.mem_ofPred_eq, Pi.zero_apply, mul_eq_zero, hpos, false_or, g]
      by_cases ht : t ∈ S <;> simp [ht]
    rw [← hlhs_iff, ← hrhs_iff, ← hcov, mul_eq_zero]
    simp
  constructor
  · intro h
    let T : Set ℝ := toMeasurable (volume.restrict (Set.Ioo (-π) π))
      {θ | ¬ P (-D * Real.tan (θ / 2))}
    have hT_meas : MeasurableSet T := measurableSet_toMeasurable _ _
    have hT_zero : volume.restrict (Set.Ioo (-π) π) T = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp h
    let φ : ℝ → ℝ := fun t ↦ -2 * Real.arctan (t / D)
    let S : Set ℝ := φ ⁻¹' T
    have hS_meas : MeasurableSet S :=
      ((Real.continuous_arctan.comp (continuous_id.div_const D)).const_mul (-2)).measurable hT_meas
    have hpre_sub : (fun θ : ℝ ↦ -D * Real.tan (θ / 2)) ⁻¹' S ∩ Set.Ioo (-π) π ⊆ T := by
      intro θ ⟨hθS, hθIoo⟩
      have hinv : φ (-D * Real.tan (θ / 2)) = θ := by
        dsimp only [φ]
        have hdiv : -D * Real.tan (θ / 2) / D = Real.tan (-(θ / 2)) := by
          rw [Real.tan_neg]
          field_simp [hD.ne']
        rw [hdiv, Real.arctan_tan (by linarith [hθIoo.2]) (by linarith [hθIoo.1])]
        ring
      change φ (-D * Real.tan (θ / 2)) ∈ T at hθS
      rwa [hinv] at hθS
    have hpre_zero : volume.restrict (Set.Ioo (-π) π)
        ((fun θ : ℝ ↦ -D * Real.tan (θ / 2)) ⁻¹' S) = 0 := by
      rw [Measure.restrict_apply (measurable_neg_mul_tan_div_two D hS_meas)]
      have hsub2 : (fun θ : ℝ ↦ -D * Real.tan (θ / 2)) ⁻¹' S ∩ Set.Ioo (-π) π ⊆
          T ∩ Set.Ioo (-π) π :=
        fun θ hθ ↦ ⟨hpre_sub hθ, hθ.2⟩
      rw [Measure.restrict_apply hT_meas] at hT_zero
      exact measure_mono_null hsub2 hT_zero
    have hS_zero : volume S = 0 := (hmeas_iff S hS_meas).mp hpre_zero
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hS_zero
    change φ t ∈ T
    refine subset_toMeasurable _ _ ?_
    change ¬ P (-D * Real.tan (φ t / 2))
    have hinv : -D * Real.tan (φ t / 2) = t := by
      dsimp only [φ]
      rw [show -2 * Real.arctan (t / D) / 2 = -Real.arctan (t / D) by ring,
        Real.tan_neg, Real.tan_arctan]
      field_simp [hD.ne']
    rwa [hinv]
  · intro h
    let S : Set ℝ := toMeasurable volume {t | ¬ P t}
    have hS_meas : MeasurableSet S := measurableSet_toMeasurable _ _
    have hS_zero : volume S = 0 := by
      rw [measure_toMeasurable]
      exact ae_iff.mp h
    have hpre_zero := (hmeas_iff S hS_meas).mpr hS_zero
    rw [ae_iff]
    exact measure_mono_null
      (fun θ (hθ : ¬ P (-D * Real.tan (θ / 2))) ↦
        subset_toMeasurable volume {t | ¬ P t} (a := -D * Real.tan (θ / 2)) hθ)
      hpre_zero

private lemma quasiMeasurePreserving_neg_mul_tan {D : ℝ} (hD : 0 < D) :
    QuasiMeasurePreserving (fun θ : ℝ ↦ -D * Real.tan (θ / 2))
      (volume.restrict (Set.Ioo (-π) π)) volume := by
  refine ⟨(measurable_neg_mul_tan_div_two D).aemeasurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
  rw [Measure.map_apply (measurable_neg_mul_tan_div_two D) hs]
  have hae : ∀ᵐ t : ℝ ∂volume, t ∉ s := by simpa [ae_iff] using hvol
  have hae' := (ae_comp_neg_mul_tan_iff hD (P := fun t ↦ t ∉ s)).mpr hae
  rw [ae_iff] at hae'
  convert hae' using 2
  ext θ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_not]

private lemma quasiMeasurePreserving_cayleyAngle :
    QuasiMeasurePreserving cayleyAngle
      (AddCircle.haarAddCircle (T := 1)) (volume.restrict (Set.Ioo (-π) π)) := by
  refine ⟨measurableEmbedding_cayleyAngle.measurable.aemeasurable, ?_⟩
  rw [map_cayleyAngle_haarAddCircle]
  exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _

private lemma integrable_comp_cayley_boundary_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : ℝ} (hD : 0 < D) (g : ℝ → E) :
    Integrable (fun u : UnitAddCircle ↦ g (-D * Real.tan (cayleyAngle u / 2)))
        (AddCircle.haarAddCircle (T := 1)) ↔
      Integrable (fun t : ℝ ↦ Real.poissonKernelRight D t • g t) volume :=
  (integrable_comp_cayleyAngle_iff (fun θ ↦ g (-D * Real.tan (θ / 2)))).trans
    (Real.integrable_poissonKernelRight_iff hD g).symm

private lemma integral_comp_cayley_boundary {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D : ℝ} (hD : 0 < D) (g : ℝ → E) :
    ∫ u : UnitAddCircle, g (-D * Real.tan (cayleyAngle u / 2)) ∂AddCircle.haarAddCircle =
      ∫ t : ℝ, Real.poissonKernelRight D t • g t := by
  rw [integral_comp_cayleyAngle (fun θ ↦ g (-D * Real.tan (θ / 2))),
    Real.integral_Ioo_neg_pi_pi_comp_tan hD g]

/-! #### Poisson-Weighted `L²` Tail Estimate and Convergence -/

/-- Explicit telescoping tail bound for the Poisson-weighted `L²` integral of a function with
uniform unit-interval `L²` bound `K`. -/
private lemma integral_norm_sq_mul_poissonKernelRight_tail_le
    {D K : ℝ} (hD : 0 < D) (hK : 0 ≤ K) {g : ℝ → ℂ}
    (hg_step : ∀ a : ℝ, IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Set.Icc a (a + 1)) volume ∧
      ∫ t in a..(a + 1), ‖g t‖ ^ 2 ≤ K)
    {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in (Set.Icc (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ))ᶜ,
      ‖g t‖ ^ 2 * Real.poissonKernelRight D t ≤ 2 * K * D / (π * m) := by
  let N : ℕ := m + 1
  have hstep1 : ∀ a : ℝ, IntegrableOn (fun t ↦ ‖g t‖ ^ 2) (Set.Icc a (a + (1 / D) * D)) volume ∧
      ∫ t in a..(a + (1 / D) * D), ‖g t‖ ^ 2 ≤ ((1 / D) * D + 0) * K := by
    intro a
    rw [one_div_mul_cancel hD.ne', add_zero, one_mul]
    exact hg_step a
  have hint_all : Integrable (fun t : ℝ ↦ ‖g t‖ ^ 2 * Real.poissonKernelRight D t) volume :=
    (integrable_norm_sq_mul_poissonKernelRight_and_integral_le hD (by positivity) hstep1).1
  have hnonneg : ∀ t : ℝ, 0 ≤ ‖g t‖ ^ 2 * Real.poissonKernelRight D t := fun t ↦
    mul_nonneg (sq_nonneg _) (Real.poissonKernelRight_nonneg hD.le t)
  -- Cover `[-N, N]ᶜ` by unit intervals `[N + k, N + k + 1]` and `[-(N + k + 1), -(N + k)]`
  let Ip : ℕ → Set ℝ := fun k ↦ Set.Icc ((N + k : ℕ) : ℝ) (((N + k : ℕ) : ℝ) + 1)
  let Im : ℕ → Set ℝ := fun k ↦ Set.Icc (-(((N + k : ℕ) : ℝ) + 1)) (-((N + k : ℕ) : ℝ))
  have hcov : (Set.Icc (-(N : ℝ)) (N : ℝ))ᶜ ⊆ ⋃ k : ℕ, (Ip k ∪ Im k) := by
    intro t ht
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rw [Set.mem_iUnion]
    rcases ht with ht_neg | ht_pos
    · have hpos : 0 ≤ -t - (N : ℝ) := by linarith
      refine ⟨Nat.floor (-t - (N : ℝ)), Or.inr ⟨?_, ?_⟩⟩
      · have hlt := Nat.lt_floor_add_one (-t - (N : ℝ))
        push_cast; linarith
      · have hle := Nat.floor_le hpos
        push_cast; linarith
    · have hpos : 0 ≤ t - (N : ℝ) := by linarith
      refine ⟨Nat.floor (t - (N : ℝ)), Or.inl ⟨?_, ?_⟩⟩
      · have hle := Nat.floor_le hpos
        push_cast; linarith
      · have hlt := Nat.lt_floor_add_one (t - (N : ℝ))
        push_cast; linarith
  -- Bound each piece `Ip k` and `Im k`
  have hpiece : ∀ k : ℕ,
      ∫⁻ t in Ip k ∪ Im k, ENNReal.ofReal (‖g t‖ ^ 2 * Real.poissonKernelRight D t) ≤
        ENNReal.ofReal (2 * K * D / (π * ((N + k : ℕ) : ℝ) ^ 2)) := by
    intro k
    have hNk_pos : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
    have hP_le : ∀ t : ℝ, ((N + k : ℕ) : ℝ) ≤ |t| →
        Real.poissonKernelRight D t ≤ D / (π * ((N + k : ℕ) : ℝ) ^ 2) := by
      intro t ht
      rw [Real.poissonKernelRight_apply]
      have hsq : ((N + k : ℕ) : ℝ) ^ 2 ≤ t ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ hNk_pos.le ht 2
      exact div_le_div_of_nonneg_left hD.le (by positivity)
        (mul_le_mul_of_nonneg_left (by nlinarith) Real.pi_pos.le)
    have hbound_Icc : ∀ a : ℝ, (∀ t ∈ Set.Icc a (a + 1), ((N + k : ℕ) : ℝ) ≤ |t|) →
        ∫⁻ t in Set.Icc a (a + 1), ENNReal.ofReal (‖g t‖ ^ 2 * Real.poissonKernelRight D t) ≤
          ENNReal.ofReal (K * (D / (π * ((N + k : ℕ) : ℝ) ^ 2))) := by
      intro a ha
      rw [← ofReal_integral_eq_lintegral_ofReal hint_all.integrableOn (.of_forall hnonneg)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hint_a : IntegrableOn (fun t ↦ ‖g t‖ ^ 2 * (D / (π * ((N + k : ℕ) : ℝ) ^ 2)))
          (Set.Icc a (a + 1)) volume :=
        (hg_step a).1.mul_const _
      calc ∫ t in Set.Icc a (a + 1), ‖g t‖ ^ 2 * Real.poissonKernelRight D t
          ≤ ∫ t in Set.Icc a (a + 1), ‖g t‖ ^ 2 * (D / (π * ((N + k : ℕ) : ℝ) ^ 2)) :=
            setIntegral_mono_on hint_all.integrableOn hint_a measurableSet_Icc fun t ht ↦
              mul_le_mul_of_nonneg_left (hP_le t (ha t ht)) (sq_nonneg _)
        _ = (∫ t in a..(a + 1), ‖g t‖ ^ 2) * (D / (π * ((N + k : ℕ) : ℝ) ^ 2)) := by
            rw [integral_mul_const, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
              ← intervalIntegral.integral_of_le (by linarith)]
        _ ≤ K * (D / (π * ((N + k : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right (hg_step a).2 (by positivity)
    have hp := hbound_Icc ((N + k : ℕ) : ℝ) fun t ht ↦ by
      rw [abs_of_nonneg (hNk_pos.le.trans ht.1)]; exact ht.1
    have hm' := hbound_Icc (-(((N + k : ℕ) : ℝ) + 1)) fun t ht ↦ by
      have hneg : t ≤ -((N + k : ℕ) : ℝ) := by linarith [ht.2]
      rw [abs_of_nonpos (by linarith)]; linarith
    have hm_eq : Set.Icc (-(((N + k : ℕ) : ℝ) + 1)) (-(((N + k : ℕ) : ℝ) + 1) + 1) = Im k := by
      simp [Im]
    rw [hm_eq] at hm'
    calc ∫⁻ t in Ip k ∪ Im k, ENNReal.ofReal (‖g t‖ ^ 2 * Real.poissonKernelRight D t)
        ≤ (∫⁻ t in Ip k, ENNReal.ofReal (‖g t‖ ^ 2 * Real.poissonKernelRight D t)) +
            ∫⁻ t in Im k, ENNReal.ofReal (‖g t‖ ^ 2 * Real.poissonKernelRight D t) :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (K * (D / (π * ((N + k : ℕ) : ℝ) ^ 2))) +
            ENNReal.ofReal (K * (D / (π * ((N + k : ℕ) : ℝ) ^ 2))) := add_le_add hp hm'
      _ = ENNReal.ofReal (2 * K * D / (π * ((N + k : ℕ) : ℝ) ^ 2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  -- Bound the telescoping sum over `k : ℕ`
  have htsum : ∑' k : ℕ, ENNReal.ofReal (2 * K * D / (π * ((N + k : ℕ) : ℝ) ^ 2)) ≤
      ENNReal.ofReal (2 * K * D / (π * m)) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n ↦ ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have htele : ∀ k : ℕ, 2 * K * D / (π * ((N + k : ℕ) : ℝ) ^ 2) ≤
        (2 * K * D / π) * (1 / ((m + k : ℕ) : ℝ) - 1 / ((m + (k + 1) : ℕ) : ℝ)) := by
      intro k
      have hm_pos : (0 : ℝ) < ((m + k : ℕ) : ℝ) := by positivity
      have hNk_eq : ((N + k : ℕ) : ℝ) = ((m + (k + 1) : ℕ) : ℝ) := by
        simp only [N]; push_cast; ring
      have h1 : ((m + (k + 1) : ℕ) : ℝ) = ((m + k : ℕ) : ℝ) + 1 := by push_cast; ring
      have hdiff : (2 * K * D / π) * (1 / ((m + k : ℕ) : ℝ) - 1 / ((m + (k + 1) : ℕ) : ℝ)) =
          2 * K * D / (π * (((m + k : ℕ) : ℝ) * ((m + (k + 1) : ℕ) : ℝ))) := by
        rw [h1]
        field_simp [Real.pi_ne_zero, hm_pos.ne', (by linarith : ((m + k : ℕ) : ℝ) + 1 ≠ 0)]
        ring
      rw [hdiff, hNk_eq]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      have hle : ((m + k : ℕ) : ℝ) ≤ ((m + (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ (m + k)
      nlinarith
    calc ∑ k ∈ Finset.range n, 2 * K * D / (π * ((N + k : ℕ) : ℝ) ^ 2)
        ≤ ∑ k ∈ Finset.range n,
            (2 * K * D / π) * (1 / ((m + k : ℕ) : ℝ) - 1 / ((m + (k + 1) : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun k _ ↦ htele k
      _ = (2 * K * D / π) *
            ∑ k ∈ Finset.range n, (1 / ((m + k : ℕ) : ℝ) - 1 / ((m + (k + 1) : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = (2 * K * D / π) * (1 / (m : ℝ) - 1 / ((m + n : ℕ) : ℝ)) := by
          congr 1
          simpa using Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((m + k : ℕ) : ℝ)) n
      _ ≤ (2 * K * D / π) * (1 / (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith [show (0 : ℝ) ≤ 1 / ((m + n : ℕ) : ℝ) by positivity]
      _ = 2 * K * D / (π * m) := by ring
  have hle_enn : ENNReal.ofReal (∫ t in (Set.Icc (-(N : ℝ)) (N : ℝ))ᶜ,
        ‖g t‖ ^ 2 * Real.poissonKernelRight D t) ≤ ENNReal.ofReal (2 * K * D / (π * m)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_all.integrableOn (.of_forall hnonneg)]
    calc ∫⁻ t in (Set.Icc (-(N : ℝ)) (N : ℝ))ᶜ,
          ENNReal.ofReal (‖g t‖ ^ 2 * Real.poissonKernelRight D t)
        ≤ ∫⁻ t in ⋃ k : ℕ, (Ip k ∪ Im k),
            ENNReal.ofReal (‖g t‖ ^ 2 * Real.poissonKernelRight D t) := lintegral_mono_set hcov
      _ ≤ ∑' k : ℕ, ∫⁻ t in Ip k ∪ Im k,
            ENNReal.ofReal (‖g t‖ ^ 2 * Real.poissonKernelRight D t) := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * K * D / (π * ((N + k : ℕ) : ℝ) ^ 2)) :=
          tsum_le_tsum hpiece
      _ ≤ ENNReal.ofReal (2 * K * D / (π * m)) := htsum
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn

/-- Poisson-weighted `L²` convergence of shifted vertical slices `t ↦ F (σ₀ + ε + t * I)` to `f`
as `ε → 0⁺`. -/
private lemma tendsto_integral_norm_sub_sq_mul_poissonKernelRight
    {F : ℂ → ℂ} {f : ℝ → ℂ} {σ₀ D : ℝ}
    (hF : IsRightHalfPlaneHardy F f σ₀) (hD : 0 < D) :
    Tendsto (fun ε : ℝ ↦ ∫ t : ℝ,
        ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2 * Real.poissonKernelRight D t)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C₀, hC₀, hf_step, hF_step⟩ := hF.exists_unit_interval_bound
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  -- Choose `m ≥ 1` so the Poisson tail is strictly smaller than `δ / 2`
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (4 * C₀) * D / (π * (δ / 2)) + 1)
  have hm1 : 1 ≤ m := by
    have hnonneg : (0 : ℝ) ≤ 2 * (4 * C₀) * D / (π * (δ / 2)) := by positivity
    have hgt : (1 : ℝ) < (m : ℝ) := by linarith
    exact_mod_cast hgt.le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have htail_lt : 2 * (4 * C₀) * D / (π * m) < δ / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have hm' : 2 * (4 * C₀) * D / (π * (δ / 2)) < m := by linarith
    rw [div_lt_iff₀ (by positivity)] at hm'
    nlinarith [Real.pi_pos]
  let N : ℕ := m + 1
  have hN_le : -(N : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) N]
  -- On `[-N, N]`, use local `L²` convergence
  have hloc := hF.tendsto_intervalIntegral_norm_sub_sq (a := -(N : ℝ)) (b := (N : ℝ)) hN_le
  rw [Metric.tendsto_nhdsWithin_nhds] at hloc
  obtain ⟨η, hη_pos, hη⟩ := hloc (π * D * (δ / 2)) (by positivity)
  refine ⟨η, hη_pos, fun ε hε_pos hε_lt ↦ ?_⟩
  have hε : 0 < ε := hε_pos
  -- Uniform unit-interval `L²` bound `4 * C₀` for `t ↦ F (σ₀ + ε + t * I) - f t`
  have hcont_slice : Continuous (fun t : ℝ ↦ F ((σ₀ + ε : ℝ) + (t : ℂ) * I)) := by
    refine hF.analyticOnNhd.continuousOn.comp_continuous (by fun_prop) fun t ↦ ?_
    change σ₀ < (((σ₀ + ε : ℝ) : ℂ) + (t : ℂ) * I).re
    simp [hε]
  have hdiff_step : ∀ a : ℝ,
      IntegrableOn (fun t : ℝ ↦ ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2)
          (Set.Icc a (a + 1)) volume ∧
        ∫ t in a..(a + 1), ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2 ≤ 4 * C₀ := by
    intro a
    have hle_pt : ∀ t : ℝ, ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2 ≤
        2 * ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I)‖ ^ 2 + 2 * ‖f t‖ ^ 2 := fun t ↦ by
      have htri : ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ≤
          ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I)‖ + ‖f t‖ := norm_sub_le _ _
      nlinarith [sq_nonneg (‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I)‖ - ‖f t‖),
        norm_nonneg (F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t)]
    have hint_F : IntegrableOn (fun t : ℝ ↦ ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I)‖ ^ 2)
        (Set.Icc a (a + 1)) volume := (hcont_slice.norm.pow 2).continuousOn.integrableOn_Icc
    have hint_dom : IntegrableOn
        (fun t : ℝ ↦ 2 * ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I)‖ ^ 2 + 2 * ‖f t‖ ^ 2)
        (Set.Icc a (a + 1)) volume :=
      (hint_F.const_mul 2).add ((hf_step a).1.const_mul 2)
    have hint_diff : IntegrableOn (fun t : ℝ ↦ ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2)
        (Set.Icc a (a + 1)) volume := by
      refine hint_dom.mono' ?_ (.of_forall fun t ↦ ?_)
      · exact ((hcont_slice.aestronglyMeasurable.sub hF.aestronglyMeasurable).norm.pow 2).restrict
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hle_pt t
    refine ⟨hint_diff, ?_⟩
    have h1 : IntervalIntegrable (fun t : ℝ ↦ ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I)‖ ^ 2)
        volume a (a + 1) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hint_F
    have h2 : IntervalIntegrable (fun t : ℝ ↦ ‖f t‖ ^ 2) volume a (a + 1) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr (hf_step a).1
    have h3 : IntervalIntegrable (fun t : ℝ ↦ ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2)
        volume a (a + 1) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hint_diff
    calc ∫ t in a..(a + 1), ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2
        ≤ ∫ t in a..(a + 1),
            (2 * ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I)‖ ^ 2 + 2 * ‖f t‖ ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith) h3
            ((h1.const_mul 2).add (h2.const_mul 2)) fun t _ ↦ hle_pt t
      _ = 2 * (∫ t in a..(a + 1), ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I)‖ ^ 2) +
            2 * (∫ t in a..(a + 1), ‖f t‖ ^ 2) := by
          rw [intervalIntegral.integral_add (h1.const_mul 2) (h2.const_mul 2),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ ≤ 4 * C₀ := by linarith [hF_step ε hε a, (hf_step a).2]
  have hint_all : Integrable (fun t : ℝ ↦
      ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2 * Real.poissonKernelRight D t) volume := by
    have hstep1 : ∀ a : ℝ,
        IntegrableOn (fun t : ℝ ↦ ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2)
            (Set.Icc a (a + (1 / D) * D)) volume ∧
          ∫ t in a..(a + (1 / D) * D), ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2 ≤
            ((1 / D) * D + 0) * (4 * C₀) := by
      intro a
      rw [one_div_mul_cancel hD.ne', add_zero, one_mul]
      exact hdiff_step a
    exact (integrable_norm_sq_mul_poissonKernelRight_and_integral_le hD (by positivity) hstep1).1
  -- Split `ℝ = [-N, N] ∪ [-N, N]ᶜ`
  have hsplit := integral_add_compl measurableSet_Icc hint_all (s := Set.Icc (-(N : ℝ)) (N : ℝ))
  have hnonneg_tot : 0 ≤ ∫ t : ℝ,
      ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2 * Real.poissonKernelRight D t :=
    integral_nonneg fun t ↦ mul_nonneg (sq_nonneg _) (Real.poissonKernelRight_nonneg hD.le t)
  rw [Real.dist_0_eq_abs, abs_of_nonneg hnonneg_tot, ← hsplit]
  -- Bound the tail part
  have htail := integral_norm_sq_mul_poissonKernelRight_tail_le hD (by positivity) hdiff_step hm1
  -- Bound the central part `[-N, N]`
  have hcenter : ∫ t in Set.Icc (-(N : ℝ)) (N : ℝ),
      ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2 * Real.poissonKernelRight D t < δ / 2 := by
    have hint_N : IntegrableOn (fun t : ℝ ↦ ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2)
        (Set.Icc (-(N : ℝ)) (N : ℝ)) volume := by
      have hcov : ∀ k : ℕ, IntegrableOn (fun t : ℝ ↦ ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2)
          (Set.Icc (-(N : ℝ)) (-(N : ℝ) + k)) volume := by
        intro k
        induction k with
        | zero =>
          simp only [Nat.cast_zero, add_zero]
          exact (hdiff_step (-(N : ℝ))).1.mono_set (Set.Icc_subset_Icc_right (by linarith))
        | succ k ih =>
          have hu : Set.Icc (-(N : ℝ)) (-(N : ℝ) + ((k + 1 : ℕ) : ℝ)) =
              Set.Icc (-(N : ℝ)) (-(N : ℝ) + k) ∪
                Set.Icc (-(N : ℝ) + k) (-(N : ℝ) + k + 1) := by
            push_cast; rw [← add_assoc]
            exact (Set.Icc_union_Icc_eq_Icc (by linarith [Nat.cast_nonneg (α := ℝ) k])
              (by linarith)).symm
          rw [hu]
          exact ih.union (hdiff_step (-(N : ℝ) + k)).1
      have h2N := hcov (2 * N)
      rwa [show -(N : ℝ) + ((2 * N : ℕ) : ℝ) = (N : ℝ) by push_cast; ring] at h2N
    have hle1 : ∫ t in Set.Icc (-(N : ℝ)) (N : ℝ),
        ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2 * Real.poissonKernelRight D t ≤
        (π * D)⁻¹ * ∫ t in (-(N : ℝ))..(N : ℝ), ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2 := by
      calc ∫ t in Set.Icc (-(N : ℝ)) (N : ℝ),
            ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2 * Real.poissonKernelRight D t
          ≤ ∫ t in Set.Icc (-(N : ℝ)) (N : ℝ),
              ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2 * (π * D)⁻¹ :=
            setIntegral_mono_on hint_all.integrableOn (hint_N.mul_const _) measurableSet_Icc
              fun t _ ↦ mul_le_mul_of_nonneg_left (Real.poissonKernelRight_le_inv_pi_mul hD t)
                (sq_nonneg _)
        _ = (π * D)⁻¹ * ∫ t in (-(N : ℝ))..(N : ℝ),
              ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2 := by
            rw [integral_mul_const, mul_comm, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
              ← intervalIntegral.integral_of_le hN_le]
    have hloc_ε := hη hε_pos hε_lt
    rw [Real.dist_0_eq_abs, abs_of_nonneg
      (intervalIntegral.integral_nonneg hN_le fun _ _ ↦ sq_nonneg _)] at hloc_ε
    calc ∫ t in Set.Icc (-(N : ℝ)) (N : ℝ),
          ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2 * Real.poissonKernelRight D t
        ≤ (π * D)⁻¹ * ∫ t in (-(N : ℝ))..(N : ℝ),
            ‖F ((σ₀ + ε : ℝ) + (t : ℂ) * I) - f t‖ ^ 2 := hle1
      _ < (π * D)⁻¹ * (π * D * (δ / 2)) :=
          mul_lt_mul_of_pos_left hloc_ε (by positivity)
      _ = δ / 2 := by field_simp [Real.pi_ne_zero, hD.ne']
  linarith

/-! #### Cayley Pullback, Uniqueness, and Szegő--Jensen Inequality -/

namespace IsRightHalfPlaneHardy

/-- **Cayley pullback to the unit-disk Hardy space.**
For any right-half-plane Hardy pair `(F, f)` at abscissa `σ₀` and any `D > 0`, there exists
`h: TauCeti.HardySpace` such that:
1. `h.diskFunction z = F (rightHalfPlaneCayley σ₀ D z)` for every `z ∈ Metric.ball 0 1`; and
2. for almost every `θ ∈ Set.Ioo (-π) π`,
   `(h: Lp ℂ 2 (AddCircle.haarAddCircle (T:= 1))) ((θ / (2 * π): ℝ): UnitAddCircle) =
     f (-D * Real.tan (θ / 2))`. -/
theorem exists_hardySpace_pullback {F : ℂ → ℂ} {f : ℝ → ℂ} {σ₀ D : ℝ}
    (hF : IsRightHalfPlaneHardy F f σ₀) (hD : 0 < D) :
    ∃ h : TauCeti.HardySpace,
      (∀ z ∈ Metric.ball (0 : ℂ) 1, h.diskFunction z = F (rightHalfPlaneCayley σ₀ D z)) ∧
      ∀ᵐ θ ∂volume.restrict (Set.Ioo (-π) π),
        (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
          ((θ / (2 * π) : ℝ) : UnitAddCircle) = f (-D * Real.tan (θ / 2)) := by
  obtain ⟨C₀, hC₀, hf_step, -⟩ := hF.exists_unit_interval_bound
  -- Shifted Cayley pullbacks at abscissas `σ₀ + ε` (`ε > 0`)
  have hshift_pull : ∀ ε : ℝ, 0 < ε →
      ∃ hε : TauCeti.HardySpace,
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          hε.diskFunction z = F (rightHalfPlaneCayley (σ₀ + ε) D z)) ∧
        (hε : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
          fun u : UnitAddCircle ↦
            F (((σ₀ + ε : ℝ) : ℂ) + ((-D * Real.tan (cayleyAngle u / 2) : ℝ) : ℂ) * I) := by
    intro ε hε
    obtain ⟨M, -, hM⟩ := hF.exists_norm_le_on_re_ge hε
    let Gε : ℂ → ℂ := fun z ↦ F (rightHalfPlaneCayley (σ₀ + ε) D z)
    let gε : UnitAddCircle → ℂ := fun u ↦
      F (((σ₀ + ε : ℝ) : ℂ) + ((-D * Real.tan (cayleyAngle u / 2) : ℝ) : ℂ) * I)
    have hGε_anal : AnalyticOnNhd ℂ Gε (Metric.ball 0 1) := by
      intro z hz
      have hre : σ₀ < (rightHalfPlaneCayley (σ₀ + ε) D z).re :=
        lt_trans (by linarith) (re_rightHalfPlaneCayley_gt hD hz)
      exact (hF.analyticOnNhd _ hre).comp (analyticOnNhd_rightHalfPlaneCayley (σ₀ + ε) D z hz)
    have hGε_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖Gε z‖ ≤ M := fun z hz ↦
      hM _ (re_rightHalfPlaneCayley_gt hD hz).le
    have hgε_meas : AEStronglyMeasurable gε AddCircle.haarAddCircle := by
      have hcont_line : Continuous (fun t : ℝ ↦ F (((σ₀ + ε : ℝ) : ℂ) + (t : ℂ) * I)) := by
        refine hF.analyticOnNhd.continuousOn.comp_continuous (by fun_prop) fun t ↦ ?_
        change σ₀ < (((σ₀ + ε : ℝ) : ℂ) + (t : ℂ) * I).re
        simp [hε]
      exact (hcont_line.measurable.comp
        ((measurable_neg_mul_tan_div_two D).comp
          measurableEmbedding_cayleyAngle.measurable)).aestronglyMeasurable
    have hgε_lim : ∀ᵐ u ∂AddCircle.haarAddCircle,
        Tendsto (fun r : ℝ ↦ Gε ((r : ℂ) * (AddCircle.toCircle u : ℂ))) (𝓝[<] 1) (𝓝 (gε u)) := by
      filter_upwards [cayleyAngle_ae_mem_Ioo] with u hu
      have htoC : (AddCircle.toCircle u : ℂ) = Complex.exp ((cayleyAngle u : ℂ) * I) := by
        conv_lhs => rw [← coe_cayleyAngle_div_two_pi u]
        rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
        congr 1
        push_cast
        have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [hpi]
      have hbd := rightHalfPlaneCayley_exp_mul_I (σ₀ + ε) D hu.1 hu.2
      have hcont_C : ContinuousAt (rightHalfPlaneCayley (σ₀ + ε) D)
          (Complex.exp ((cayleyAngle u : ℂ) * I)) := by
        rw [rightHalfPlaneCayley_def]
        refine ContinuousAt.add continuousAt_const
          (ContinuousAt.div (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
            (continuousAt_const.add continuousAt_id) hbd.1)
      have hcont_F : ContinuousAt F (rightHalfPlaneCayley (σ₀ + ε) D
          (Complex.exp ((cayleyAngle u : ℂ) * I))) := by
        refine hF.analyticOnNhd.continuousOn.continuousAt ?_
        refine (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_
        change σ₀ < (rightHalfPlaneCayley (σ₀ + ε) D (Complex.exp ((cayleyAngle u : ℂ) * I))).re
        rw [hbd.2]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero]
        linarith
      have hrad : Tendsto (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((cayleyAngle u : ℂ) * I))
          (𝓝[<] 1) (𝓝 (Complex.exp ((cayleyAngle u : ℂ) * I))) := by
        have hc : Continuous (fun r : ℝ ↦ (r : ℂ) * Complex.exp ((cayleyAngle u : ℂ) * I)) := by
          fun_prop
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      have hlim := (hcont_F.comp hcont_C).tendsto.comp hrad
      simpa only [Gε, gε, Function.comp_def, htoC, hbd.2] using hlim
    exact exists_hardySpace_of_bounded_analytic_radial_limit hGε_anal hGε_le hgε_meas hgε_lim
  -- Target boundary function `g` in `Lp ℂ 2 haarAddCircle`
  let g : UnitAddCircle → ℂ := fun u ↦ f (-D * Real.tan (cayleyAngle u / 2))
  have hg_meas : AEStronglyMeasurable g (AddCircle.haarAddCircle (T := 1)) :=
    (hF.aestronglyMeasurable.comp_quasiMeasurePreserving (quasiMeasurePreserving_neg_mul_tan hD))
      |>.comp_quasiMeasurePreserving quasiMeasurePreserving_cayleyAngle
  have hg_sq_int : Integrable (fun u : UnitAddCircle ↦ ‖g u‖ ^ 2)
      (AddCircle.haarAddCircle (T := 1)) := by
    rw [integrable_comp_cayley_boundary_iff hD (fun t ↦ ‖f t‖ ^ 2)]
    have hstep1 : ∀ a : ℝ, IntegrableOn (fun t ↦ ‖f t‖ ^ 2) (Set.Icc a (a + (1 / D) * D)) volume ∧
        ∫ t in a..(a + (1 / D) * D), ‖f t‖ ^ 2 ≤ ((1 / D) * D + 0) * C₀ := by
      intro a
      rw [one_div_mul_cancel hD.ne', add_zero, one_mul]
      exact hf_step a
    have h1 := (integrable_norm_sq_mul_poissonKernelRight_and_integral_le hD (by positivity)
      hstep1).1
    simpa only [smul_eq_mul, mul_comm] using h1
  have hg_memLp : MemLp g 2 (AddCircle.haarAddCircle (T := 1)) :=
    (memLp_two_iff_integrable_sq_norm hg_meas).mpr hg_sq_int
  let gLp : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) := hg_memLp.toLp g
  -- Approximate `gLp` by the sequence `h_n` at `ε_n = 1 / (n + 1)`
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  have hε_lim : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (.of_forall hε_pos)
  choose hn hdisk hbd using fun n : ℕ ↦ hshift_pull (ε n) (hε_pos n)
  have hL2_lim : Tendsto (fun n : ℕ ↦ (hn n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))))
      atTop (𝓝 gLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_lim : Tendsto (fun n : ℕ ↦
        ‖(hn n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) - gLp‖ ^ 2) atTop (𝓝 0) := by
      have hpois := (tendsto_integral_norm_sub_sq_mul_poissonKernelRight hF hD).comp hε_lim
      refine hpois.congr fun n ↦ ?_
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      have hae_sub : (fun u : UnitAddCircle ↦
          ‖((hn n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) - gLp) u‖ ^ 2) =ᵐ[
          AddCircle.haarAddCircle]
          fun u : UnitAddCircle ↦
            ‖F (((σ₀ + ε n : ℝ) : ℂ) + ((-D * Real.tan (cayleyAngle u / 2) : ℝ) : ℂ) * I) -
              f (-D * Real.tan (cayleyAngle u / 2))‖ ^ 2 := by
        filter_upwards [Lp.coeFn_sub (hn n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) gLp,
          hbd n, hg_memLp.coeFn_toLp] with u hsub h1 h2
        rw [hsub, Pi.sub_apply, h1, h2]
      rw [integral_congr_ae hae_sub,
        integral_comp_cayley_boundary hD
          (fun t : ℝ ↦ ‖F (((σ₀ + ε n : ℝ) : ℂ) + (t : ℂ) * I) - f t‖ ^ 2)]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [smul_eq_mul, mul_comm]
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq_lim.sqrt
  have hgLp_mem : gLp ∈ TauCeti.hardySubmodule :=
    TauCeti.isClosed_hardySubmodule.mem_of_tendsto hL2_lim (.of_forall fun n ↦ (hn n).property)
  let h : TauCeti.HardySpace := ⟨gLp, hgLp_mem⟩
  have hh_lim : Tendsto hn atTop (𝓝 h) := tendsto_subtype_rng.mpr hL2_lim
  refine ⟨h, fun z hz ↦ ?_, ?_⟩
  · -- Pointwise convergence of disk functions via `TauCeti.HardySpace.diskEvaluation`
    have heval : Tendsto (fun n : ℕ ↦ (hn n).diskFunction z) atTop (𝓝 (h.diskFunction z)) := by
      have hc := (TauCeti.HardySpace.diskEvaluation ⟨z, hz⟩).continuous.tendsto h
      simpa only [Function.comp_def, TauCeti.HardySpace.diskEvaluation_apply] using hc.comp hh_lim
    have hF_lim : Tendsto (fun n : ℕ ↦ F (rightHalfPlaneCayley (σ₀ + ε n) D z))
        atTop (𝓝 (F (rightHalfPlaneCayley σ₀ D z))) := by
      have hre : σ₀ < (rightHalfPlaneCayley σ₀ D z).re := re_rightHalfPlaneCayley_gt hD hz
      have hcont_F : ContinuousAt F (rightHalfPlaneCayley σ₀ D z) :=
        hF.analyticOnNhd.continuousOn.continuousAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)
      have harg : Tendsto (fun n : ℕ ↦ rightHalfPlaneCayley (σ₀ + ε n) D z)
          atTop (𝓝 (rightHalfPlaneCayley σ₀ D z)) := by
        have heq : ∀ n : ℕ, rightHalfPlaneCayley (σ₀ + ε n) D z =
            rightHalfPlaneCayley σ₀ D z + (ε n : ℂ) := fun n ↦ by
          rw [rightHalfPlaneCayley_apply, rightHalfPlaneCayley_apply]
          push_cast; ring
        simp_rw [heq]
        simpa only [Function.comp_def, Complex.ofReal_zero, add_zero] using
          tendsto_const_nhds.add
            (Complex.continuous_ofReal.continuousAt.tendsto.comp
              (hε_lim.mono_right nhdsWithin_le_nhds))
      exact hcont_F.tendsto.comp harg
    have hF_lim' : Tendsto (fun n : ℕ ↦ (hn n).diskFunction z)
        atTop (𝓝 (F (rightHalfPlaneCayley σ₀ D z))) :=
      hF_lim.congr fun n ↦ (hdisk n z hz).symm
    exact tendsto_nhds_unique heval hF_lim'
  · -- Boundary values on `Ioo (-π) π`
    have hae_u : ∀ᵐ u ∂AddCircle.haarAddCircle (T := 1),
        (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
            ((cayleyAngle u / (2 * π) : ℝ) : UnitAddCircle) =
          f (-D * Real.tan (cayleyAngle u / 2)) := by
      filter_upwards [hg_memLp.coeFn_toLp] with u hu
      rw [coe_cayleyAngle_div_two_pi u]
      exact hu
    exact (ae_comp_cayleyAngle_iff (P := fun θ : ℝ ↦
      (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
        ((θ / (2 * π) : ℝ) : UnitAddCircle) =
          f (-D * Real.tan (θ / 2)))).mp hae_u

/-- **Almost-everywhere boundary nonvanishing
( (ii)).**
If `(F, f)` belongs to `IsRightHalfPlaneHardy` at abscissa `σ₀` and `F` does not vanish identically
on `{s: ℂ | σ₀ < s.re}`, then `f t ≠ 0` for Lebesgue-almost every `t: ℝ`. -/
theorem ae_ne_zero {F : ℂ → ℂ} {f : ℝ → ℂ} {σ₀ : ℝ}
    (hF : IsRightHalfPlaneHardy F f σ₀) (hne : ∃ s₀ : ℂ, σ₀ < s₀.re ∧ F s₀ ≠ 0) :
    ∀ᵐ t : ℝ ∂volume, f t ≠ 0 := by
  obtain ⟨s₀, hs₀, hFs₀⟩ := hne
  obtain ⟨h, hdisk, hbd⟩ := hF.exists_hardySpace_pullback zero_lt_one
  have hh_ne : h ≠ 0 := by
    intro h0
    let z₀ : ℂ := rightHalfPlaneCayleyInv σ₀ 1 s₀
    have hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      exact norm_rightHalfPlaneCayleyInv_lt_one zero_lt_one hs₀
    have hval := hdisk z₀ hz₀
    rw [h0, TauCeti.HardySpace.diskFunction_zero,
      rightHalfPlaneCayley_rightHalfPlaneCayleyInv one_ne_zero
        (add_sub_ne_zero_of_re_gt zero_lt_one hs₀)] at hval
    exact hFs₀ hval.symm
  have hae_u : ∀ᵐ u ∂AddCircle.haarAddCircle (T := 1),
      (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
        ((cayleyAngle u / (2 * π) : ℝ) : UnitAddCircle) ≠ 0 := by
    filter_upwards [TauCeti.HardySpace.ae_ne_zero hh_ne] with u hu
    rwa [coe_cayleyAngle_div_two_pi u]
  have hae_θ := (ae_comp_cayleyAngle_iff (P := fun θ : ℝ ↦
    (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
      ((θ / (2 * π) : ℝ) : UnitAddCircle) ≠ 0)).mp hae_u
  have hae_f : ∀ᵐ θ ∂volume.restrict (Set.Ioo (-π) π), f (-1 * Real.tan (θ / 2)) ≠ 0 := by
    filter_upwards [hae_θ, hbd] with θ h1 h2
    rwa [← h2]
  exact (ae_comp_neg_mul_tan_iff zero_lt_one (P := fun t : ℝ ↦ f t ≠ 0)).mp hae_f

/-- **Half-plane boundary uniqueness ( (i)).**
If `(F, f)` belongs to `IsRightHalfPlaneHardy` at abscissa `σ₀` and `f` vanishes almost everywhere
on a set `E ⊆ ℝ` of positive Lebesgue measure, then `F` vanishes identically on
`{s: ℂ | σ₀ < s.re}` and `f = 0` almost everywhere on `ℝ`. -/
theorem eqOn_zero_of_ae_eq_zero_on_pos_measure {F : ℂ → ℂ} {f : ℝ → ℂ} {σ₀ : ℝ}
    (hF : IsRightHalfPlaneHardy F f σ₀) {E : Set ℝ} (hE : volume E ≠ 0)
    (hfE : ∀ᵐ t ∂volume.restrict E, f t = 0) :
    Set.EqOn F 0 {s : ℂ | σ₀ < s.re} ∧ f =ᵐ[volume] 0 := by
  have hF_zero : Set.EqOn F 0 {s : ℂ | σ₀ < s.re} := by
    intro s hs
    by_contra hne
    have hae := hF.ae_ne_zero ⟨s, hs, hne⟩
    have hae_E : ∀ᵐ t ∂volume.restrict E, f t ≠ 0 := ae_restrict_of_ae hae
    have hbot : ∀ᵐ t ∂volume.restrict E, False := by
      filter_upwards [hfE, hae_E] with t h1 h2 using h2 h1
    rw [ae_iff] at hbot
    have hE0 : volume.restrict E Set.univ = 0 := by simpa using hbot
    rw [Measure.restrict_apply_univ] at hE0
    exact hE hE0
  refine ⟨hF_zero, ?_⟩
  obtain ⟨h, hdisk, hbd⟩ := hF.exists_hardySpace_pullback zero_lt_one
  have hh0 : h = 0 := by
    rw [← TauCeti.HardySpace.eqOn_diskFunction_zero_iff]
    intro z hz
    rw [hdisk z hz]
    exact hF_zero (re_rightHalfPlaneCayley_gt zero_lt_one hz)
  have hae_u : ∀ᵐ u ∂AddCircle.haarAddCircle (T := 1),
      (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
        ((cayleyAngle u / (2 * π) : ℝ) : UnitAddCircle) = 0 := by
    have hzero : (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle] 0 := by
      rw [hh0]; exact Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle
    filter_upwards [hzero] with u hu
    rwa [coe_cayleyAngle_div_two_pi u]
  have hae_θ := (ae_comp_cayleyAngle_iff (P := fun θ : ℝ ↦
    (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
      ((θ / (2 * π) : ℝ) : UnitAddCircle) = 0)).mp hae_u
  have hae_f : ∀ᵐ θ ∂volume.restrict (Set.Ioo (-π) π), f (-1 * Real.tan (θ / 2)) = 0 := by
    filter_upwards [hae_θ, hbd] with θ h1 h2
    rw [← h2, h1]
  exact (ae_comp_neg_mul_tan_iff zero_lt_one (P := fun t : ℝ ↦ f t = 0)).mp hae_f

/-- **Interval boundary uniqueness ( (i)).**
If `(F, f)` belongs to `IsRightHalfPlaneHardy` at abscissa `σ₀` and `f` vanishes on a nonempty open
interval `(a, b)`, then `F` vanishes identically on `{s: ℂ | σ₀ < s.re}` and `f = 0` almost
everywhere on `ℝ`. -/
theorem eqOn_zero_of_eq_zero_on_Ioo {F : ℂ → ℂ} {f : ℝ → ℂ} {σ₀ a b : ℝ}
    (hF : IsRightHalfPlaneHardy F f σ₀) (hab : a < b)
    (hfIoo : ∀ t ∈ Set.Ioo a b, f t = 0) :
    Set.EqOn F 0 {s : ℂ | σ₀ < s.re} ∧ f =ᵐ[volume] 0 := by
  have hE : volume (Set.Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  exact hF.eqOn_zero_of_ae_eq_zero_on_pos_measure hE
    (ae_restrict_of_forall_mem measurableSet_Ioo hfIoo)

end IsRightHalfPlaneHardy

/-! #### Unit-Disk and Right-Half-Plane Szegő--Jensen Inequality -/

/-- Auxiliary elementary bound: `0 ≤ ‖z‖ ^ 2 - Real.log ‖z‖` for every `z : ℂ`. -/
private lemma sub_log_norm_nonneg (z : ℂ) : 0 ≤ ‖z‖ ^ 2 - Real.log ‖z‖ := by
  rcases eq_or_lt_of_le (norm_nonneg z) with h0 | hpos
  · rw [← h0, Real.log_zero]; norm_num
  · have hlog : Real.log ‖z‖ ≤ ‖z‖ - 1 := Real.log_le_sub_one_of_pos hpos
    nlinarith [sq_nonneg (‖z‖ - 1)]

/-- `CircleIntegrable` lifts to `Integrable` on `(UnitAddCircle, haarAddCircle)`. -/
private lemma integrable_comp_toCircle_of_circleIntegrable {g : ℂ → ℝ} {r : ℝ}
    (hg : CircleIntegrable g 0 r) :
    Integrable (fun u : UnitAddCircle ↦ g ((r : ℂ) * (AddCircle.toCircle u : ℂ)))
      (AddCircle.haarAddCircle (T := 1)) := by
  have hhaar : (AddCircle.haarAddCircle (T := 1) : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hemb : MeasurableEmbedding (fun u : UnitAddCircle ↦
      (AddCircle.equivIco (1 : ℝ) 0 u : ℝ)) :=
    (MeasurableEmbedding.subtypeVal measurableSet_Ico).comp
      (AddCircle.measurableEquivIco (1 : ℝ) 0).measurableEmbedding
  have hmap : (AddCircle.haarAddCircle (T := 1)).map
      (fun u : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 u : ℝ)) =
      volume.restrict (Set.Ico (0 : ℝ) 1) := by
    rw [hhaar]
    simpa using AddCircle.map_coe_equivIco_volume (T := 1) 0
  have hint_02pi : IntegrableOn (fun θ : ℝ ↦ g (circleMap 0 r θ)) (Set.Ioc 0 (2 * π)) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hg
  have hint_01 : IntegrableOn (fun x : ℝ ↦ g (circleMap 0 r (2 * π * x)))
      (Set.Ico (0 : ℝ) 1) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ico_ae_eq_Ioc]
    change IntegrableOn (fun x : ℝ ↦ g (circleMap 0 r (2 * π * x))) (Set.Ioc (0 : ℝ) 1) volume
    rw [← integrable_indicator_iff measurableSet_Ioc]
    have hind : Integrable
        ((Set.Ioc (0 : ℝ) (2 * π)).indicator (fun θ : ℝ ↦ g (circleMap 0 r θ))) volume :=
      (integrable_indicator_iff measurableSet_Ioc).mpr hint_02pi
    have hcomp := (integrable_comp_mul_left_iff
      ((Set.Ioc (0 : ℝ) (2 * π)).indicator (fun θ : ℝ ↦ g (circleMap 0 r θ)))
      Real.two_pi_pos.ne').mpr hind
    refine hcomp.congr (.of_forall fun x ↦ ?_)
    have hiff : 2 * π * x ∈ Set.Ioc (0 : ℝ) (2 * π) ↔ x ∈ Set.Ioc (0 : ℝ) 1 := by
      simp only [Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      · rintro ⟨h1, h2⟩; exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
    dsimp only
    by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
  have h1 := (hemb.integrable_map_iff (μ := AddCircle.haarAddCircle)
    (g := fun x : ℝ ↦ g (circleMap 0 r (2 * π * x)))).mp (by rwa [hmap])
  refine h1.congr (.of_forall fun u ↦ ?_)
  have hcoe : ((AddCircle.equivIco (1 : ℝ) 0 u : ℝ) : UnitAddCircle) = u :=
    AddCircle.coe_equivIco (p := 1) (a := 0)
  dsimp only [Function.comp_def]
  congr 1
  conv_rhs => rw [← hcoe]
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap_zero]
  congr 2
  push_cast
  ring

/-- Sequence of radii `ρ n ∈ (1/2, 1)` converging to `1⁻` along which `h.diskFunction (ρ n * ·)`
converges to the boundary trace of `h` almost everywhere on `UnitAddCircle`. -/
private lemma exists_seq_tendsto_ae_diskFunction (h : TauCeti.HardySpace) :
    ∃ ρ : ℕ → ℝ, (∀ n : ℕ, ρ n ∈ Set.Ioo (1 / 2 : ℝ) 1) ∧
      Tendsto ρ atTop (𝓝[<] 1) ∧
      ∀ᵐ u ∂AddCircle.haarAddCircle (T := 1),
        Tendsto (fun n : ℕ ↦ h.diskFunction ((ρ n : ℂ) * (AddCircle.toCircle u : ℂ))) atTop
          (𝓝 ((h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) u)) := by
  let r : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 3)⁻¹
  have hr_mem : ∀ n : ℕ, r n ∈ Set.Ioo (1 / 2 : ℝ) 1 := fun n ↦ by
    dsimp only [r]
    have hpos : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hlt : ((n : ℝ) + 3)⁻¹ < 1 / 2 := by
      rw [inv_lt_iff_one_lt_mul₀ hpos]; linarith
    exact ⟨by linarith, by linarith [inv_pos.mpr hpos]⟩
  have hr_lim : Tendsto r atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (.of_forall fun n ↦ (hr_mem n).2)
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hmeas_lim : TendstoInMeasure (AddCircle.haarAddCircle (T := 1))
      (fun n u ↦ h.diskFunction ((r n : ℂ) * (AddCircle.toCircle u : ℂ))) atTop
      (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) two_ne_zero
      (h.tendsto_eLpNorm_diskFunction_sub.comp hr_lim)
  obtain ⟨ns, hns_mono, hae_lim⟩ := hmeas_lim.exists_seq_tendsto_ae
  exact ⟨r ∘ ns, fun n ↦ hr_mem (ns n), hr_lim.comp hns_mono.tendsto_atTop, hae_lim⟩

/-- Jensen's inequality at the origin when `f 0 ≠ 0`. -/
private lemma analyticOnNhd_log_norm_le_circleAverage {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1)) (h0 : f 0 ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.log ‖f 0‖ ≤ Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 r := by
  have hsub_cb : Metric.closedBall (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 := by
    rw [abs_of_pos hr0]
    exact Metric.closedBall_subset_ball hr1
  have han0 : AnalyticAt ℂ f 0 := hf 0 (Metric.mem_ball_self zero_lt_one)
  have hord : analyticOrderNatAt f 0 = 0 := by
    rw [analyticOrderNatAt, (analyticOrderAt_eq_zero (𝕜 := ℂ)).mpr (Or.inr h0), ENat.toNat_zero]
  have htc : meromorphicTrailingCoeffAt f 0 = f 0 :=
    han0.meromorphicTrailingCoeffAt_of_ne_zero h0
  have hj := (hf.mono hsub_cb).le_circleAverage_log_norm hr0.ne'
  rwa [hord, Nat.cast_zero, zero_mul, zero_add, htc] at hj

/-- Haar integral of `g (r * toCircle u)` equals the circle average of `g` on the circle of
radius `r` around `0`. -/
private lemma integral_haarAddCircle_comp_mul_toCircle (g : ℂ → ℝ) (r : ℝ) :
    ∫ u : UnitAddCircle, g ((r : ℂ) * (AddCircle.toCircle u : ℂ)) ∂AddCircle.haarAddCircle =
      Real.circleAverage g 0 r := by
  simpa only [add_zero] using AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) g 0 r

/-- Integrability of `‖f (r * toCircle ·)‖ ^ 2` and `log ‖f (r * toCircle ·)‖` on `UnitAddCircle`
for `f` analytic on the open unit ball and `0 < r < 1`. -/
private lemma analyticOnNhd_integrable_sq_and_log {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Integrable (fun u : UnitAddCircle ↦ ‖f ((r : ℂ) * (AddCircle.toCircle u : ℂ))‖ ^ 2)
        (AddCircle.haarAddCircle (T := 1)) ∧
      Integrable (fun u : UnitAddCircle ↦ Real.log ‖f ((r : ℂ) * (AddCircle.toCircle u : ℂ))‖)
        (AddCircle.haarAddCircle (T := 1)) := by
  have hsub_sph : Metric.sphere (0 : ℂ) |r| ⊆ Metric.ball (0 : ℂ) 1 := by
    rw [abs_of_pos hr0]
    exact Metric.sphere_subset_ball hr1
  exact ⟨integrable_comp_toCircle_of_circleIntegrable (g := fun z ↦ ‖f z‖ ^ 2)
      (((hf.mono hsub_sph).continuousOn.norm.pow 2).circleIntegrable'),
    integrable_comp_toCircle_of_circleIntegrable (g := fun z ↦ Real.log ‖f z‖)
      ((hf.mono hsub_sph).meromorphicOn.circleIntegrable_log_norm)⟩

/-- On any circle of radius `r ∈ (0, 1)`, Jensen's inequality bounds the Haar integral of
`‖f (r * ·)‖ ^ 2 - Real.log ‖f (r * ·)‖` above by
`circleAverage ‖f‖² 0 r - Real.log ‖f 0‖`. -/
private lemma analyticOnNhd_circle_sub_log_le {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1)) (h0 : f 0 ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Integrable (fun u : UnitAddCircle ↦
        ‖f ((r : ℂ) * (AddCircle.toCircle u : ℂ))‖ ^ 2 -
          Real.log ‖f ((r : ℂ) * (AddCircle.toCircle u : ℂ))‖)
        (AddCircle.haarAddCircle (T := 1)) ∧
      ∫ u : UnitAddCircle,
          (‖f ((r : ℂ) * (AddCircle.toCircle u : ℂ))‖ ^ 2 -
            Real.log ‖f ((r : ℂ) * (AddCircle.toCircle u : ℂ))‖)
          ∂AddCircle.haarAddCircle ≤
        Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r - Real.log ‖f 0‖ := by
  obtain ⟨hF_sq, hF_log⟩ := analyticOnNhd_integrable_sq_and_log hf hr0 hr1
  refine ⟨hF_sq.sub hF_log, ?_⟩
  have hjensen := analyticOnNhd_log_norm_le_circleAverage hf h0 hr0 hr1
  have hsq_eq := integral_haarAddCircle_comp_mul_toCircle (fun z ↦ ‖f z‖ ^ 2) r
  have hlog_eq := integral_haarAddCircle_comp_mul_toCircle (fun z ↦ Real.log ‖f z‖) r
  rw [integral_sub hF_sq hF_log, hsq_eq, hlog_eq]
  linarith

/-- **Szegő--Jensen inequality on the unit-disk Hardy space `TauCeti.HardySpace`.**
For `h : TauCeti.HardySpace` with `h.diskFunction 0 ≠ 0`, `log ‖h‖`, `posLog ‖h‖`, and `negLog ‖h‖`
are integrable on `(UnitAddCircle, haarAddCircle)`, and
`Real.log ‖h.diskFunction 0‖ ≤ ∫ u, Real.log ‖h u‖ ∂haarAddCircle`. -/
private lemma hardySpace_szego_jensen (h : TauCeti.HardySpace) (h0 : h.diskFunction 0 ≠ 0) :
    Integrable (fun u : UnitAddCircle ↦
        Real.log ‖(h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) u‖)
        (AddCircle.haarAddCircle (T := 1)) ∧
      Integrable (fun u : UnitAddCircle ↦
        Real.posLog ‖(h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) u‖)
        (AddCircle.haarAddCircle (T := 1)) ∧
      Integrable (fun u : UnitAddCircle ↦
        Real.negLog ‖(h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) u‖)
        (AddCircle.haarAddCircle (T := 1)) ∧
      Real.log ‖h.diskFunction 0‖ ≤
        ∫ u : UnitAddCircle,
          Real.log ‖(h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) u‖
            ∂AddCircle.haarAddCircle := by
  let φ : UnitAddCircle → ℂ := (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
  have hh_ne : h ≠ 0 := by
    intro heq; rw [heq, TauCeti.HardySpace.diskFunction_zero] at h0; exact h0 rfl
  have hφ_ne : ∀ᵐ u ∂AddCircle.haarAddCircle (T := 1), φ u ≠ 0 :=
    TauCeti.HardySpace.ae_ne_zero hh_ne
  have hφ_meas : AEStronglyMeasurable φ (AddCircle.haarAddCircle (T := 1)) :=
    Lp.aestronglyMeasurable _
  have hφ_sq : Integrable (fun u : UnitAddCircle ↦ ‖φ u‖ ^ 2)
      (AddCircle.haarAddCircle (T := 1)) :=
    (memLp_two_iff_integrable_sq_norm hφ_meas).mp (Lp.memLp _)
  have hφ_sq_eq : ∫ u : UnitAddCircle, ‖φ u‖ ^ 2 ∂AddCircle.haarAddCircle = ‖h‖ ^ 2 := by
    rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq]
  obtain ⟨ρ, hρ_mem, hρ_lim, hae_lim⟩ := exists_seq_tendsto_ae_diskFunction h
  let Q : ℂ → ℝ := fun z ↦ ‖z‖ ^ 2 - Real.log ‖z‖
  let Fn : ℕ → UnitAddCircle → ℂ := fun n u ↦
    h.diskFunction ((ρ n : ℂ) * (AddCircle.toCircle u : ℂ))
  have hFn_cont : ∀ n : ℕ, Continuous (Fn n) := fun n ↦ by
    refine h.analyticOnNhd_diskFunction.continuousOn.comp_continuous
      (continuous_const.mul (continuous_subtypeVal.comp AddCircle.continuous_toCircle)) fun u ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [(hρ_mem n).1]), Circle.norm_coe, mul_one]
    exact (hρ_mem n).2
  have hFn_Q : ∀ n : ℕ, Integrable (fun u : UnitAddCircle ↦ Q (Fn n u))
      (AddCircle.haarAddCircle (T := 1)) ∧
      ∫ u : UnitAddCircle, Q (Fn n u) ∂AddCircle.haarAddCircle ≤
        Real.circleAverage (fun z ↦ ‖h.diskFunction z‖ ^ 2) 0 (ρ n) -
          Real.log ‖h.diskFunction 0‖ := fun n ↦
    analyticOnNhd_circle_sub_log_le h.analyticOnNhd_diskFunction h0
      (by linarith [(hρ_mem n).1]) (hρ_mem n).2
  have hrhs_lim : Tendsto (fun n : ℕ ↦
      Real.circleAverage (fun z ↦ ‖h.diskFunction z‖ ^ 2) 0 (ρ n) - Real.log ‖h.diskFunction 0‖)
      atTop (𝓝 (‖h‖ ^ 2 - Real.log ‖h.diskFunction 0‖)) :=
    (h.tendsto_circleAverage_norm_sq_diskFunction.comp hρ_lim).sub_const _
  have hrhs_nonneg : 0 ≤ ‖h‖ ^ 2 - Real.log ‖h.diskFunction 0‖ :=
    ge_of_tendsto hrhs_lim (.of_forall fun n ↦
      (integral_nonneg fun u ↦ sub_log_norm_nonneg (Fn n u)).trans (hFn_Q n).2)
  have hQ_meas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (Q z)) :=
    ENNReal.measurable_ofReal.comp ((continuous_norm.pow 2).measurable.sub
      (Real.measurable_log.comp continuous_norm.measurable))
  have hae_Q_lim : ∀ᵐ u ∂AddCircle.haarAddCircle (T := 1),
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Q (Fn n u))) atTop (𝓝 (ENNReal.ofReal (Q (φ u)))) := by
    filter_upwards [hae_lim, hφ_ne] with u hlim hne
    have hcont_Q : ContinuousAt Q (φ u) :=
      (continuous_norm.pow 2).continuousAt.sub
        ((Real.continuousAt_log (norm_ne_zero_iff.mpr hne)).comp continuous_norm.continuousAt)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hcont_Q.tendsto.comp hlim)
  have hfatou : ∫⁻ u : UnitAddCircle, ENNReal.ofReal (Q (φ u)) ∂AddCircle.haarAddCircle ≤
      ENNReal.ofReal (‖h‖ ^ 2 - Real.log ‖h.diskFunction 0‖) := by
    have h1 : ∫⁻ u : UnitAddCircle, ENNReal.ofReal (Q (φ u)) ∂AddCircle.haarAddCircle =
        ∫⁻ u : UnitAddCircle, liminf (fun n ↦ ENNReal.ofReal (Q (Fn n u))) atTop
          ∂AddCircle.haarAddCircle :=
      lintegral_congr_ae (hae_Q_lim.mono fun u hu ↦ hu.liminf_eq.symm)
    rw [h1]
    calc ∫⁻ u : UnitAddCircle, liminf (fun n ↦ ENNReal.ofReal (Q (Fn n u))) atTop
          ∂AddCircle.haarAddCircle
        ≤ liminf (fun n ↦ ∫⁻ u : UnitAddCircle, ENNReal.ofReal (Q (Fn n u))
            ∂AddCircle.haarAddCircle) atTop :=
          lintegral_liminf_le' fun n ↦ (hQ_meas.comp (hFn_cont n).measurable).aemeasurable
      _ ≤ liminf (fun n ↦ ENNReal.ofReal
            (Real.circleAverage (fun z ↦ ‖h.diskFunction z‖ ^ 2) 0 (ρ n) -
              Real.log ‖h.diskFunction 0‖)) atTop := by
          refine liminf_le_liminf (.of_forall fun n ↦ ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hFn_Q n).1
            (.of_forall fun u ↦ sub_log_norm_nonneg (Fn n u))]
          exact ENNReal.ofReal_le_ofReal (hFn_Q n).2
      _ = ENNReal.ofReal (‖h‖ ^ 2 - Real.log ‖h.diskFunction 0‖) :=
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrhs_lim).liminf_eq
  have hQ_φ_meas : AEStronglyMeasurable (fun u : UnitAddCircle ↦ Q (φ u))
      (AddCircle.haarAddCircle (T := 1)) :=
    (hφ_meas.norm.pow 2).sub (Real.measurable_log.comp_aemeasurable
      hφ_meas.norm.aemeasurable).aestronglyMeasurable
  have hQ_φ_int : Integrable (fun u : UnitAddCircle ↦ Q (φ u))
      (AddCircle.haarAddCircle (T := 1)) := by
    refine ⟨hQ_φ_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun u ↦ sub_log_norm_nonneg (φ u))]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  have hlog_int : Integrable (fun u : UnitAddCircle ↦ Real.log ‖φ u‖)
      (AddCircle.haarAddCircle (T := 1)) := by
    have heq : (fun u : UnitAddCircle ↦ Real.log ‖φ u‖) =
        fun u ↦ ‖φ u‖ ^ 2 - Q (φ u) := by
      funext u; simp [Q]
    rw [heq]
    exact hφ_sq.sub hQ_φ_int
  have hposLog_int : Integrable (fun u : UnitAddCircle ↦ Real.posLog ‖φ u‖)
      (AddCircle.haarAddCircle (T := 1)) := by
    refine hφ_sq.mono' (Real.continuous_posLog.comp_aestronglyMeasurable hφ_meas.norm)
      (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg Real.posLog_nonneg]
    rcases le_or_gt ‖φ u‖ 1 with hle | hgt
    · rw [(Real.posLog_eq_zero_iff _).2 (by rwa [abs_norm])]
      positivity
    · nlinarith [Real.posLog_le_abs ‖φ u‖, abs_norm (φ u)]
  have hnegLog_int : Integrable (fun u : UnitAddCircle ↦ Real.negLog ‖φ u‖)
      (AddCircle.haarAddCircle (T := 1)) := by
    have heq : (fun u : UnitAddCircle ↦ Real.negLog ‖φ u‖) =
        fun u ↦ Real.posLog ‖φ u‖ - Real.log ‖φ u‖ := by
      funext u
      have := Real.log_abs_eq_posLog_sub_negLog ‖φ u‖
      rw [abs_norm] at this
      linarith
    rw [heq]
    exact hposLog_int.sub hlog_int
  have hQ_le : ∫ u : UnitAddCircle, Q (φ u) ∂AddCircle.haarAddCircle ≤
      ‖h‖ ^ 2 - Real.log ‖h.diskFunction 0‖ := by
    rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nonneg,
      ofReal_integral_eq_lintegral_ofReal hQ_φ_int (.of_forall fun u ↦ sub_log_norm_nonneg (φ u))]
    exact hfatou
  have hQ_eq : ∫ u : UnitAddCircle, Q (φ u) ∂AddCircle.haarAddCircle =
      ‖h‖ ^ 2 - ∫ u : UnitAddCircle, Real.log ‖φ u‖ ∂AddCircle.haarAddCircle := by
    rw [integral_sub hφ_sq hlog_int, hφ_sq_eq]
  exact ⟨hlog_int, hposLog_int, hnegLog_int, by linarith⟩

namespace IsRightHalfPlaneHardy

/-- **Szegő--Jensen logarithmic integral inequality on open right half-planes
( (iii)).**
For any right-half-plane Hardy pair `(F, f)` at abscissa `σ₀`, any `D > 0`, and any `y₀: ℝ` with
`F ((σ₀ + D: ℝ) + y₀ * I) ≠ 0`, the functions
`t ↦ Real.log ‖f t‖ * Real.poissonKernelRight D (t - y₀)`,
`t ↦ Real.posLog ‖f t‖ * Real.poissonKernelRight D (t - y₀)`, and
`t ↦ Real.negLog ‖f t‖ * Real.poissonKernelRight D (t - y₀)` are integrable on `ℝ`, and
`Real.log ‖F ((σ₀ + D: ℝ) + y₀ * I)‖ ≤
  ∫ t: ℝ, Real.log ‖f t‖ * Real.poissonKernelRight D (t - y₀)`. -/
theorem szego_jensen_inequality {F : ℂ → ℂ} {f : ℝ → ℂ} {σ₀ D : ℝ}
    (hF : IsRightHalfPlaneHardy F f σ₀) (hD : 0 < D) (y₀ : ℝ)
    (hval : F ((σ₀ + D : ℝ) + (y₀ : ℂ) * I) ≠ 0) :
    Integrable (fun t : ℝ ↦ Real.log ‖f t‖ * Real.poissonKernelRight D (t - y₀)) volume ∧
      Integrable (fun t : ℝ ↦ Real.posLog ‖f t‖ * Real.poissonKernelRight D (t - y₀)) volume ∧
      Integrable (fun t : ℝ ↦ Real.negLog ‖f t‖ * Real.poissonKernelRight D (t - y₀)) volume ∧
      Real.log ‖F ((σ₀ + D : ℝ) + (y₀ : ℂ) * I)‖ ≤
        ∫ t : ℝ, Real.log ‖f t‖ * Real.poissonKernelRight D (t - y₀) := by
  -- Reduce to `y₀ = 0` via vertical translation `hF.comp_add_mul_I y₀`
  let hFy := hF.comp_add_mul_I y₀
  obtain ⟨h, hdisk, hbd⟩ := hFy.exists_hardySpace_pullback hD
  have hdisk0 : h.diskFunction 0 = F (((σ₀ + D : ℝ) : ℂ) + (y₀ : ℂ) * I) := by
    rw [hdisk 0 (Metric.mem_ball_self zero_lt_one), rightHalfPlaneCayley_zero]
    push_cast; rfl
  have h0 : h.diskFunction 0 ≠ 0 := by rwa [hdisk0]
  obtain ⟨hlog_u, hpos_u, hneg_u, hineq_u⟩ := hardySpace_szego_jensen h h0
  rw [hdisk0] at hineq_u
  have hae_u : (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
      fun u : UnitAddCircle ↦ f (-D * Real.tan (cayleyAngle u / 2) + y₀) := by
    have hae1 : ∀ᵐ u ∂AddCircle.haarAddCircle (T := 1),
        (h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))
            ((cayleyAngle u / (2 * π) : ℝ) : UnitAddCircle) =
          f (-D * Real.tan (cayleyAngle u / 2) + y₀) :=
      ae_comp_cayleyAngle_iff.mpr hbd
    filter_upwards [hae1] with u hu
    rwa [coe_cayleyAngle_div_two_pi u] at hu
  have hlog_u' : Integrable (fun u : UnitAddCircle ↦
      Real.log ‖f (-D * Real.tan (cayleyAngle u / 2) + y₀)‖) (AddCircle.haarAddCircle (T := 1)) :=
    hlog_u.congr (hae_u.mono fun u hu ↦ by dsimp only; rw [hu])
  have hpos_u' : Integrable (fun u : UnitAddCircle ↦
      Real.posLog ‖f (-D * Real.tan (cayleyAngle u / 2) + y₀)‖)
      (AddCircle.haarAddCircle (T := 1)) :=
    hpos_u.congr (hae_u.mono fun u hu ↦ by dsimp only; rw [hu])
  have hneg_u' : Integrable (fun u : UnitAddCircle ↦
      Real.negLog ‖f (-D * Real.tan (cayleyAngle u / 2) + y₀)‖)
      (AddCircle.haarAddCircle (T := 1)) :=
    hneg_u.congr (hae_u.mono fun u hu ↦ by dsimp only; rw [hu])
  -- Transport integrability from `UnitAddCircle` to `ℝ` and undo the `y₀`-shift
  have hshift_int : ∀ ψ : ℝ → ℝ,
      Integrable (fun t : ℝ ↦ Real.poissonKernelRight D t * ψ (t + y₀)) volume →
        Integrable (fun t : ℝ ↦ ψ t * Real.poissonKernelRight D (t - y₀)) volume := by
    intro ψ hψ
    have hcomp := hψ.comp_sub_right y₀
    simpa only [sub_add_cancel, mul_comm] using hcomp
  have hlog_R : Integrable (fun t : ℝ ↦
      Real.log ‖f t‖ * Real.poissonKernelRight D (t - y₀)) volume :=
    hshift_int (fun t ↦ Real.log ‖f t‖)
      (by simpa only [smul_eq_mul] using
        (integrable_comp_cayley_boundary_iff hD (fun t ↦ Real.log ‖f (t + y₀)‖)).mp hlog_u')
  have hpos_R : Integrable (fun t : ℝ ↦
      Real.posLog ‖f t‖ * Real.poissonKernelRight D (t - y₀)) volume :=
    hshift_int (fun t ↦ Real.posLog ‖f t‖)
      (by simpa only [smul_eq_mul] using
        (integrable_comp_cayley_boundary_iff hD (fun t ↦ Real.posLog ‖f (t + y₀)‖)).mp hpos_u')
  have hneg_R : Integrable (fun t : ℝ ↦
      Real.negLog ‖f t‖ * Real.poissonKernelRight D (t - y₀)) volume :=
    hshift_int (fun t ↦ Real.negLog ‖f t‖)
      (by simpa only [smul_eq_mul] using
        (integrable_comp_cayley_boundary_iff hD (fun t ↦ Real.negLog ‖f (t + y₀)‖)).mp hneg_u')
  refine ⟨hlog_R, hpos_R, hneg_R, ?_⟩
  have hint_eq : ∫ u : UnitAddCircle,
        Real.log ‖(h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) u‖ ∂AddCircle.haarAddCircle =
      ∫ t : ℝ, Real.log ‖f t‖ * Real.poissonKernelRight D (t - y₀) := by
    calc ∫ u : UnitAddCircle,
          Real.log ‖(h : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) u‖ ∂AddCircle.haarAddCircle
        = ∫ u : UnitAddCircle,
            Real.log ‖f (-D * Real.tan (cayleyAngle u / 2) + y₀)‖ ∂AddCircle.haarAddCircle :=
          integral_congr_ae (hae_u.mono fun u hu ↦ by dsimp only; rw [hu])
      _ = ∫ t : ℝ, Real.poissonKernelRight D t * Real.log ‖f (t + y₀)‖ := by
          simpa only [smul_eq_mul] using
            integral_comp_cayley_boundary hD (fun t ↦ Real.log ‖f (t + y₀)‖)
      _ = ∫ t : ℝ, Real.log ‖f t‖ * Real.poissonKernelRight D (t - y₀) := by
          rw [← integral_sub_right_eq_self
            (fun t : ℝ ↦ Real.poissonKernelRight D t * Real.log ‖f (t + y₀)‖) y₀]
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          simp only [sub_add_cancel, mul_comm]
  rwa [hint_eq] at hineq_u

end IsRightHalfPlaneHardy

end SzegoJensen

end Complex
