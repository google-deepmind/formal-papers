module

public import PaperLib.NumberTheory.LSeries.ShintaniCone.Basic
public import PaperLib.NumberTheory.LSeries.ShintaniCone.Continuation
public import PaperLib.NumberTheory.LSeries.ShintaniCone.Mellin

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.NumberTheory.ZetaValues

/-!
# Special Values and Pole Behavior for Shintani Zeta Functions

This module establishes the limiting evaluations as $s \to 0^+$ of the split Mellin continuations
`Shintani.rayMellin` and `Shintani.coneMellin`:
$$\lim_{s \to 0^+} M_{\mathrm{ray}}(r, s) = -B_1(r),$$
$$\lim_{s \to 0^+} M_{\mathrm{cone}}(r_1, r_2, \varepsilon, s) =
  \frac{B_2(r_1) + B_2(r_2)}{4}\,(\varepsilon + \varepsilon^{-1}) + B_1(r_1) B_1(r_2),$$
together with an explicit positive special value (`Shintani.rayMellin_two`) and the pole behavior
at $s = 1/2$ (`Shintani.tendsto_norm_rayMellin_half`).

## Main declarations

- `Shintani.tendsto_rayMellin_zero`
- `Shintani.tendsto_coneMellin_zero`
- `Shintani.rayMellin_two`
- `Shintani.tendsto_norm_rayMellin_half`

## References

* Elizabeth Athaide, Emma Cardwell, Christina Thompson, *Class Number Formulas for Certain
  Biquadratic Fields*, arXiv:2309.04066 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Shintani

open Complex MeasureTheory Topology Filter

/-! ### 1. Ray Mellin Limit as `s → 0⁺` -/

section RayZeroLimit

/-- Real right-hand limit `lim_{s → 0⁺} rayMellin r s = -B₁(r)` for `r ∈ Set.Ioc 0 1`. -/
theorem tendsto_rayMellin_zero {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun s : ℝ ↦ rayMellin r (s : ℂ)) (𝓝[>] 0) (𝓝 (-(bernoulliFun 1 r : ℂ))) := by
  have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr
  have hrew : ∀ᶠ s : ℝ in 𝓝[>] 0, rayMellin r (s : ℂ) =
      (Complex.Gamma (2 * (s : ℂ) + 1))⁻¹ *
        ((2 * (s : ℂ)) / (2 * (s : ℂ) - 1) - (bernoulliFun 1 r : ℂ) +
          2 * (s : ℂ) * (∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayRem r u) +
          2 * (s : ℂ) * (∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u)) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.1.ne'
    have h2s_ne : 2 * (s : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hs_ne
    have hgam : (Complex.Gamma (2 * (s : ℂ)))⁻¹ =
        (2 * (s : ℂ)) * (Complex.Gamma (2 * (s : ℂ) + 1))⁻¹ := by
      simpa [one_div] using Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (2 * (s : ℂ))
    rw [rayMellin_def, hgam]
    have hdiv : (2 * (s : ℂ)) * ((bernoulliFun 1 r : ℂ) / (2 * (s : ℂ))) =
        (bernoulliFun 1 r : ℂ) := mul_div_cancel₀ _ h2s_ne
    linear_combination -(Complex.Gamma (2 * (s : ℂ) + 1))⁻¹ * hdiv
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have ht_gam : Tendsto (fun s : ℝ ↦ (Complex.Gamma (2 * (s : ℂ) + 1))⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun z : ℂ ↦ (Complex.Gamma (2 * z + 1))⁻¹) 0 := by
      have hg : DifferentiableAt ℂ Complex.Gamma (2 * (0 : ℂ) + 1) := by
        rw [mul_zero, zero_add]; exact Complex.differentiableAt_Gamma_one
      refine (hg.comp (0 : ℂ) ((differentiableAt_id.const_mul 2).add_const 1)).continuousAt.inv₀ ?_
      change Complex.Gamma (2 * (0 : ℂ) + 1) ≠ 0; simp
    have ht0 : Tendsto ((fun z : ℂ ↦ (Complex.Gamma (2 * z + 1))⁻¹) ∘ Complex.ofReal)
        (𝓝[>] 0) (𝓝 (Complex.Gamma (2 * (0 : ℂ) + 1))⁻¹) :=
      (hc.tendsto.comp (Complex.continuous_ofReal.tendsto 0)).mono_left nhdsWithin_le_nhds
    simpa [Function.comp_def] using ht0
  have ht_pol : Tendsto (fun s : ℝ ↦
      (2 * (s : ℂ)) / (2 * (s : ℂ) - 1) - (bernoulliFun 1 r : ℂ))
      (𝓝[>] 0) (𝓝 (-(bernoulliFun 1 r : ℂ))) := by
    have hc : ContinuousAt (fun s : ℝ ↦
        (2 * (s : ℂ)) / (2 * (s : ℂ) - 1) - (bernoulliFun 1 r : ℂ)) 0 :=
      (((continuous_const.mul Complex.continuous_ofReal).continuousAt.div
        ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const).continuousAt
        (by norm_num)).sub continuousAt_const)
    have hval : (2 * ((0 : ℝ) : ℂ)) / (2 * ((0 : ℝ) : ℂ) - 1) - (bernoulliFun 1 r : ℂ) =
        -(bernoulliFun 1 r : ℂ) := by norm_num
    rw [← hval]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have ht_ioc : Tendsto (fun s : ℝ ↦
      2 * (s : ℂ) * (∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayRem r u))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun s : ℝ ↦ 2 * s * 1) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with _ _ using norm_nonneg _
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
      have hconst1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc 0 1) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hnorm_int : ‖∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayRem r u‖ ≤
          ∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ) := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ hconst1 ?_)
        · have hcont : ContinuousOn
              (fun u : ℝ ↦ ‖(u : ℂ) ^ (2 * (s : ℂ) - 2) * rayRem r u‖) (Set.Ioc 0 1) :=
            continuous_norm.comp_continuousOn
              ((continuous_ofReal.continuousOn.cpow continuousOn_const
                fun (_ : ℝ) hu ↦ Complex.ofReal_mem_slitPlane.2 (Set.mem_Ioc.mp hu).1).mul
                (((continuousOn_rayKernel_Ici r).mono fun (_ : ℝ) h ↦ (Set.mem_Ioc.mp h).1.le).sub
                  (continuousOn_const.sub (continuousOn_const.mul continuous_ofReal.continuousOn))))
          refine hconst1.mono' (hcont.aestronglyMeasurable measurableSet_Ioc)
            ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos hu.1, show (2 * (s : ℂ) - 2).re = 2 * s - 2 by simp]
          calc u ^ (2 * s - 2) * ‖rayRem r u‖
            _ ≤ u ^ (2 * s - 2) * u ^ 2 :=
                mul_le_mul_of_nonneg_left (norm_rayRem_le hr_icc hu.1.le hu.2)
                  (Real.rpow_nonneg hu.1.le _)
            _ = u ^ (2 * s) := by
                rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu.1]; congr 1; ring
            _ ≤ 1 := Real.rpow_le_one hu.1.le hu.2 (by linarith [hs.1])
        · refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
          dsimp only
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1,
            show (2 * (s : ℂ) - 2).re = 2 * s - 2 by simp]
          calc u ^ (2 * s - 2) * ‖rayRem r u‖
            _ ≤ u ^ (2 * s - 2) * u ^ 2 :=
                mul_le_mul_of_nonneg_left (norm_rayRem_le hr_icc hu.1.le hu.2)
                  (Real.rpow_nonneg hu.1.le _)
            _ = u ^ (2 * s) := by
                rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu.1]; congr 1; ring
            _ ≤ 1 := Real.rpow_le_one hu.1.le hu.2 (by linarith [hs.1])
      have hioc1 : ∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ) = 1 := by simp
      rw [hioc1] at hnorm_int
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs.1]
      exact mul_le_mul_of_nonneg_left hnorm_int (by linarith [hs.1])
    · have h0 : Tendsto (fun s : ℝ ↦ 2 * s * 1) (𝓝 0) (𝓝 (2 * 0 * 1)) :=
        ((continuous_const.mul continuous_id).mul continuous_const).continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
  have ht_ioi : Tendsto (fun s : ℝ ↦
      2 * (s : ℂ) * (∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u))
      (𝓝[>] 0) (𝓝 0) := by
    let B : ℝ → ℝ := fun u ↦ Real.exp (-r * u) / (1 - Real.exp (-1))
    have hden_pos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hB_int : IntegrableOn B (Set.Ioi 1) := by
      have hi0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-r * u)) (Set.Ioi 1) :=
        ((integrableOn_Ioi_rpow_exp hr.1 (k := 0) le_rfl).mono_set
          (Set.Ioi_subset_Ioi zero_le_one)).congr
          ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ by simp)
      exact hi0.div_const _
    let M : ℝ := ∫ u in Set.Ioi (1 : ℝ), B u
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun s : ℝ ↦ 2 * s * M) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with _ _ using norm_nonneg _
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
      have hpw : ∀ u ∈ Set.Ioi (1 : ℝ),
          ‖(u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u‖ ≤ B u := fun u hu ↦ by
        have hu0 : 0 < u := zero_lt_one.trans hu
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0,
          show (2 * (s : ℂ) - 2).re = 2 * s - 2 by simp]
        have hker := norm_rayKernel_le_of_one_le (r := r) (le_of_lt hu)
        have hpow : u ^ (2 * s - 2) * u ≤ 1 := by
          have hp1 : u ^ (2 * s - 2) * u ^ (1 : ℝ) = u ^ (2 * s - 1) := by
            rw [← Real.rpow_add hu0]; congr 1; ring
          rw [Real.rpow_one] at hp1; rw [hp1]
          exact (Real.rpow_le_rpow_of_exponent_le (le_of_lt hu)
            (by linarith [hs.2] : 2 * s - 1 ≤ 0)).trans_eq (Real.rpow_zero u)
        calc u ^ (2 * s - 2) * ‖rayKernel r u‖
          _ ≤ u ^ (2 * s - 2) * (u * Real.exp (-r * u) / (1 - Real.exp (-1))) :=
              mul_le_mul_of_nonneg_left hker (Real.rpow_nonneg hu0.le _)
          _ = (u ^ (2 * s - 2) * u) * (Real.exp (-r * u) / (1 - Real.exp (-1))) := by ring
          _ ≤ 1 * B u := mul_le_mul_of_nonneg_right hpow
              (div_nonneg (Real.exp_pos _).le hden_pos.le)
          _ = B u := one_mul _
      have hnorm_int :
          ‖∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u‖ ≤ M := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ hB_int
          ((ae_restrict_mem measurableSet_Ioi).mono hpw))
        have hcont : ContinuousOn
            (fun u : ℝ ↦ ‖(u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u‖) (Set.Ioi 1) :=
          continuous_norm.comp_continuousOn
            ((continuous_ofReal.continuousOn.cpow continuousOn_const
              fun (_ : ℝ) hu ↦ Complex.ofReal_mem_slitPlane.2 (zero_lt_one.trans hu)).mul
              ((continuousOn_rayKernel_Ici r).mono fun _ h ↦ (zero_lt_one.trans h).le))
        exact hB_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
          ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpw u hu)
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs.1]
      exact mul_le_mul_of_nonneg_left hnorm_int (by linarith [hs.1])
    · have h0 : Tendsto (fun s : ℝ ↦ 2 * s * M) (𝓝 0) (𝓝 (2 * 0 * M)) :=
        ((continuous_const.mul continuous_id).mul continuous_const).continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
  simpa using ht_gam.mul ((ht_pol.add ht_ioc).add ht_ioi)

end RayZeroLimit

/-! ### 2. Singular Beta Limit and Cone Mellin Limit as `s → 0⁺` -/

section ConeZeroLimit

private lemma beta_singular_limit {P : ℝ → ℂ} (hP : ContinuousOn P (Set.Icc 0 1)) :
    Tendsto (fun s : ℝ ↦ (s : ℂ) * ∫ v in Set.Ioo (0 : ℝ) 1,
        (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * P v)
      (𝓝[>] 0) (𝓝 (P 0 + P 1)) := by
  let L : ℝ → ℂ := fun v ↦ (1 - (v : ℂ)) * P 0 + (v : ℂ) * P 1
  let Q : ℝ → ℂ := fun v ↦ P v - L v
  have hL_cont : ContinuousOn L (Set.Icc 0 1) := by dsimp [L]; fun_prop
  have hQ_cont : ContinuousOn Q (Set.Icc 0 1) := hP.sub hL_cont
  have hQ0 : Q 0 = 0 := by simp [Q, L]
  have hQ1 : Q 1 = 0 := by simp [Q, L]
  have hbeta_L : ∀ᶠ s : ℝ in 𝓝[>] 0,
      (s : ℂ) * (∫ v in Set.Ioo (0 : ℝ) 1,
        (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * L v) =
      (Complex.Gamma ((s : ℂ) + 1) * Complex.Gamma ((s : ℂ) + 1) /
        Complex.Gamma (2 * (s : ℂ) + 1)) * (P 0 + P 1) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hs_re : 0 < (s : ℂ).re := by simpa using hs
    have hs1_re : 0 < ((s : ℂ) + 1).re := by simp; linarith
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hb1 : ∫ v in Set.Ioo (0 : ℝ) 1,
        (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ (((s : ℂ) + 1) - 1) =
        Complex.Gamma (s : ℂ) * Complex.Gamma ((s : ℂ) + 1) /
          Complex.Gamma ((s : ℂ) + ((s : ℂ) + 1)) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      exact Complex.betaIntegral_eq_Gamma_mul_div (s : ℂ) ((s : ℂ) + 1) hs_re hs1_re
    have hb2 : ∫ v in Set.Ioo (0 : ℝ) 1,
        (v : ℂ) ^ (((s : ℂ) + 1) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) =
        Complex.Gamma ((s : ℂ) + 1) * Complex.Gamma (s : ℂ) /
          Complex.Gamma (((s : ℂ) + 1) + (s : ℂ)) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      exact Complex.betaIntegral_eq_Gamma_mul_div ((s : ℂ) + 1) (s : ℂ) hs1_re hs_re
    have hi1 : IntegrableOn
        (fun v : ℝ ↦ (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ (((s : ℂ) + 1) - 1) * P 0)
        (Set.Ioo 0 1) := by
      have hc := Complex.betaIntegral_convergent (u := (s : ℂ)) (v := (s : ℂ) + 1) hs_re hs1_re
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
        integrableOn_Ioc_iff_integrableOn_Ioo] at hc
      exact hc.mul_const (P 0)
    have hi2 : IntegrableOn
        (fun v : ℝ ↦ (v : ℂ) ^ (((s : ℂ) + 1) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * P 1)
        (Set.Ioo 0 1) := by
      have hc := Complex.betaIntegral_convergent (u := (s : ℂ) + 1) (v := (s : ℂ)) hs1_re hs_re
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
        integrableOn_Ioc_iff_integrableOn_Ioo] at hc
      exact hc.mul_const (P 1)
    have hL_eq : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * L v =
          (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ (((s : ℂ) + 1) - 1) * P 0 +
            (v : ℂ) ^ (((s : ℂ) + 1) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * P 1 := fun v hv ↦ by
      have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.1.ne'
      have h1v_ne : (1 - (v : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hv.2).ne'
      have hpv : (v : ℂ) ^ ((s : ℂ) - 1) * v = (v : ℂ) ^ (((s : ℂ) + 1) - 1) := by
        have hp1 : (v : ℂ) ^ ((s : ℂ) - 1) * (v : ℂ) ^ (1 : ℂ) =
            (v : ℂ) ^ (((s : ℂ) + 1) - 1) := by
          rw [← cpow_add _ _ hv_ne]; congr 1; ring
        simpa using hp1
      have hp1v : (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) =
          (1 - (v : ℂ)) ^ (((s : ℂ) + 1) - 1) := by
        have hp1 : (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ (1 : ℂ) =
            (1 - (v : ℂ)) ^ (((s : ℂ) + 1) - 1) := by
          rw [← cpow_add _ _ h1v_ne]; congr 1; ring
        simpa using hp1
      dsimp [L]
      linear_combination (v : ℂ) ^ ((s : ℂ) - 1) * P 0 * hp1v +
        (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * P 1 * hpv
    rw [setIntegral_congr_fun measurableSet_Ioo hL_eq, integral_add hi1 hi2,
      integral_mul_const, integral_mul_const, hb1, hb2,
      show (s : ℂ) + ((s : ℂ) + 1) = 2 * (s : ℂ) + 1 by ring,
      show ((s : ℂ) + 1) + (s : ℂ) = 2 * (s : ℂ) + 1 by ring]
    have hg1 : (s : ℂ) * Complex.Gamma (s : ℂ) = Complex.Gamma ((s : ℂ) + 1) :=
      (Complex.Gamma_add_one (s : ℂ) hs_ne).symm
    linear_combination
      (Complex.Gamma ((s : ℂ) + 1) / Complex.Gamma (2 * (s : ℂ) + 1)) * (P 0 + P 1) * hg1
  have ht_Q : Tendsto (fun s : ℝ ↦ (s : ℂ) * ∫ v in Set.Ioo (0 : ℝ) 1,
        (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * Q v)
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hη8 : 0 < η / 8 := by linarith
    have hc0 : ContinuousWithinAt Q (Set.Icc 0 1) 0 := hQ_cont 0 ⟨le_rfl, zero_le_one⟩
    have hc1 : ContinuousWithinAt Q (Set.Icc 0 1) 1 := hQ_cont 1 ⟨zero_le_one, le_rfl⟩
    rw [Metric.continuousWithinAt_iff] at hc0 hc1
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hc0 (η / 8) hη8
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hc1 (η / 8) hη8
    let δ : ℝ := min (min δ₀ δ₁) (1 / 3)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₀_pos hδ₁_pos) (by norm_num)
    have hδ_lt : δ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    have hQ_left : ∀ v ∈ Set.Ioo (0 : ℝ) δ, ‖Q v‖ ≤ η / 8 := fun v hv ↦ by
      have hlt := hδ₀ (x := v) ⟨hv.1.le, hv.2.le.trans (hδ_lt.le.trans (by norm_num))⟩
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hv.1]
            exact hv.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      rw [dist_eq_norm, hQ0, sub_zero] at hlt; exact hlt.le
    have hQ_right : ∀ v ∈ Set.Ioo (1 - δ) 1, ‖Q v‖ ≤ η / 8 := fun v hv ↦ by
      have hlt := hδ₁ (x := v) ⟨by linarith [hv.1, hδ_lt], hv.2.le⟩
        (by rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hv.2)]
            exact (sub_lt_iff_lt_add'.mpr (by linarith [hv.1])).trans_le
              ((min_le_left _ _).trans (min_le_right _ _)))
      rw [dist_eq_norm, hQ1, sub_zero] at hlt; exact hlt.le
    obtain ⟨MQ, hMQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ_cont
    let MQ₀ : ℝ := max MQ 1
    have hMQ₀_pos : 0 < MQ₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let s_cap : ℝ := min (1 / 2) (η * δ ^ 2 / (4 * MQ₀))
    have hs_cap_pos : 0 < s_cap := lt_min (by norm_num) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hs_cap_pos] with s hs
    rw [dist_zero_right]
    have hs_pos : 0 < s := hs.1
    have hs_half : s < 1 / 2 := hs.2.trans_le (min_le_left _ _)
    have hs_mid : s < η * δ ^ 2 / (4 * MQ₀) := hs.2.trans_le (min_le_right _ _)
    have hcont_norm : ContinuousOn
        (fun v : ℝ ↦ ‖(v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * Q v‖)
        (Set.Ioo 0 1) :=
      continuous_norm.comp_continuousOn
        (((continuous_ofReal.continuousOn.cpow continuousOn_const fun _ hv ↦
          Complex.ofReal_mem_slitPlane.2 (Set.mem_Ioo.mp hv).1).mul
          ((continuousOn_const.sub continuous_ofReal.continuousOn).cpow continuousOn_const
            fun v hv ↦ by
              change (1 : ℂ) - (v : ℂ) ∈ slitPlane
              rw [show (1 : ℂ) - (v : ℂ) = ((1 - v : ℝ) : ℂ) by push_cast; rfl]
              exact Complex.ofReal_mem_slitPlane.2 (sub_pos.mpr (Set.mem_Ioo.mp hv).2))).mul
          (hQ_cont.mono Set.Ioo_subset_Icc_self))
    let maj : ℝ → ℝ := fun v ↦
      (η / 4) * v ^ (s - 1) + (MQ₀ / δ ^ 2) + (η / 4) * (1 - v) ^ (s - 1)
    have hi_v_base : IntegrableOn (fun v : ℝ ↦ v ^ (s - 1)) (Set.Ioo 0 1) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hi_1v_base : IntegrableOn (fun v : ℝ ↦ (1 - v) ^ (s - 1)) (Set.Ioo 0 1) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hcomp := (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (r := s - 1) (by linarith)).comp_sub_left 1
      simpa [sub_zero, sub_self] using hcomp.symm
    have hi_c_base : IntegrableOn (fun _ : ℝ ↦ MQ₀ / δ ^ 2) (Set.Ioo 0 1) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne) (hC := ENNReal.coe_ne_top)
    have hmaj_int : IntegrableOn maj (Set.Ioo 0 1) :=
      ((hi_v_base.const_mul _).add hi_c_base).add (hi_1v_base.const_mul _)
    have hpw_maj : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        ‖(v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * Q v‖ ≤ maj v := fun v hv ↦ by
      have hv0 : 0 < v := hv.1
      have h1v0 : 0 < 1 - v := sub_pos.mpr hv.2
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv0,
        show (1 : ℂ) - (v : ℂ) = ((1 - v : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos h1v0]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
      have ht1_nn : 0 ≤ (η / 4) * v ^ (s - 1) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hv0.le _)
      have ht2_nn : 0 ≤ MQ₀ / δ ^ 2 := by positivity
      have ht3_nn : 0 ≤ (η / 4) * (1 - v) ^ (s - 1) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg h1v0.le _)
      dsimp [maj]
      rcases lt_or_ge v δ with hvδ | hvδ
      · have h1v_ge : (1 / 2 : ℝ) ≤ 1 - v := by linarith [hvδ, hδ_lt]
        have h1v_pow : (1 - v) ^ (s - 1) ≤ 2 := by
          calc (1 - v) ^ (s - 1) ≤ (1 / 2 : ℝ) ^ (s - 1) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) h1v_ge (by linarith)
            _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
            _ = 2 := by norm_num
        have hQv := hQ_left v ⟨hv0, hvδ⟩
        have hle : v ^ (s - 1) * (1 - v) ^ (s - 1) * ‖Q v‖ ≤ (η / 4) * v ^ (s - 1) := by
          calc v ^ (s - 1) * (1 - v) ^ (s - 1) * ‖Q v‖
            _ = v ^ (s - 1) * ((1 - v) ^ (s - 1) * ‖Q v‖) := by ring
            _ ≤ v ^ (s - 1) * (2 * (η / 8)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul h1v_pow hQv (norm_nonneg _) (by norm_num))
                  (Real.rpow_nonneg hv0.le _)
            _ = (η / 4) * v ^ (s - 1) := by ring
        linarith
      · rcases lt_or_ge (1 - δ) v with hv1δ | hv1δ
        · have hv_ge : (1 / 2 : ℝ) ≤ v := by linarith [hv1δ, hδ_lt]
          have hv_pow : v ^ (s - 1) ≤ 2 := by
            calc v ^ (s - 1) ≤ (1 / 2 : ℝ) ^ (s - 1) :=
                  Real.rpow_le_rpow_of_nonpos (by norm_num) hv_ge (by linarith)
              _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
              _ = 2 := by norm_num
          have hQv := hQ_right v ⟨hv1δ, hv.2⟩
          have hle : v ^ (s - 1) * (1 - v) ^ (s - 1) * ‖Q v‖ ≤ (η / 4) * (1 - v) ^ (s - 1) := by
            calc v ^ (s - 1) * (1 - v) ^ (s - 1) * ‖Q v‖
              _ = (1 - v) ^ (s - 1) * (v ^ (s - 1) * ‖Q v‖) := by ring
              _ ≤ (1 - v) ^ (s - 1) * (2 * (η / 8)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hv_pow hQv (norm_nonneg _) (by norm_num))
                    (Real.rpow_nonneg h1v0.le _)
              _ = (η / 4) * (1 - v) ^ (s - 1) := by ring
          linarith
        · have hv_pow : v ^ (s - 1) ≤ δ ^ (-1 : ℝ) :=
            (Real.rpow_le_rpow_of_nonpos hδ_pos hvδ (by linarith)).trans
              (Real.rpow_le_rpow_of_exponent_ge hδ_pos (hδ_lt.le.trans (by norm_num)) (by linarith))
          have h1v_pow : (1 - v) ^ (s - 1) ≤ δ ^ (-1 : ℝ) :=
            (Real.rpow_le_rpow_of_nonpos hδ_pos (by linarith [hv1δ]) (by linarith)).trans
              (Real.rpow_le_rpow_of_exponent_ge hδ_pos (hδ_lt.le.trans (by norm_num)) (by linarith))
          have hQv : ‖Q v‖ ≤ MQ₀ := (hMQ v (Set.Ioo_subset_Icc_self hv)).trans (le_max_left _ _)
          have hd_sq : δ ^ (-1 : ℝ) * δ ^ (-1 : ℝ) = 1 / δ ^ 2 := by
            rw [Real.rpow_neg_one]; field_simp [hδ_pos.ne']
          have hle : v ^ (s - 1) * (1 - v) ^ (s - 1) * ‖Q v‖ ≤ MQ₀ / δ ^ 2 := by
            calc v ^ (s - 1) * (1 - v) ^ (s - 1) * ‖Q v‖
              _ ≤ (δ ^ (-1 : ℝ) * δ ^ (-1 : ℝ)) * MQ₀ :=
                  mul_le_mul (mul_le_mul hv_pow h1v_pow (Real.rpow_nonneg h1v0.le _)
                    (by positivity)) hQv (norm_nonneg _) (by positivity)
              _ = MQ₀ / δ ^ 2 := by rw [hd_sq]; ring
          linarith
    have hint_maj_val : ∫ v in Set.Ioo (0 : ℝ) 1, maj v =
        (η / 2) / s + MQ₀ / δ ^ 2 := by
      have hv_eq : ∫ v in Set.Ioo (0 : ℝ) 1, v ^ (s - 1) = 1 / s := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow,
          Real.zero_rpow hs_pos.ne', sub_zero]
      have h1v_eq : ∫ v in Set.Ioo (0 : ℝ) 1, (1 - v) ^ (s - 1) = 1 / s := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ (s - 1)) 1, sub_self, sub_zero,
          integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow,
          Real.zero_rpow hs_pos.ne', sub_zero]
      have h12 : IntegrableOn (fun v : ℝ ↦ (η / 4) * v ^ (s - 1) + MQ₀ / δ ^ 2) (Set.Ioo 0 1) :=
        (hi_v_base.const_mul _).add hi_c_base
      have h3 : IntegrableOn (fun v : ℝ ↦ (η / 4) * (1 - v) ^ (s - 1)) (Set.Ioo 0 1) :=
        hi_1v_base.const_mul _
      dsimp [maj]
      rw [integral_add h12 h3, integral_add (hi_v_base.const_mul _) hi_c_base,
        integral_const_mul, integral_const_mul, hv_eq, h1v_eq]
      have hc_eq : ∫ _ in Set.Ioo (0 : ℝ) 1, (MQ₀ / δ ^ 2) = MQ₀ / δ ^ 2 := by simp
      rw [hc_eq]; ring
    have hnorm_Q : ‖(s : ℂ) * ∫ v in Set.Ioo (0 : ℝ) 1,
          (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * Q v‖ ≤
        s * ((η / 2) / s + MQ₀ / δ ^ 2) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
      refine mul_le_mul_of_nonneg_left ?_ hs_pos.le
      rw [← hint_maj_val]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ hmaj_int
        ((ae_restrict_mem measurableSet_Ioo).mono hpw_maj))
      exact hmaj_int.mono' (hcont_norm.aestronglyMeasurable measurableSet_Ioo)
        ((ae_restrict_mem measurableSet_Ioo).mono fun v hv ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpw_maj v hv)
    have hmul_s : s * ((η / 2) / s + MQ₀ / δ ^ 2) = η / 2 + s * (MQ₀ / δ ^ 2) := by
      field_simp [hs_pos.ne']
    have hsmid' : s * (MQ₀ / δ ^ 2) < η / 4 := by
      have hpos_d : 0 < 4 * MQ₀ := by positivity
      have hd2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
      have h1 : s * (4 * MQ₀) < η * δ ^ 2 := (lt_div_iff₀ hpos_d).mp hs_mid
      have h2 : s * (4 * MQ₀) / δ ^ 2 < η := (div_lt_iff₀ hd2_pos).mpr h1
      linarith [show s * (4 * MQ₀) / δ ^ 2 = 4 * (s * (MQ₀ / δ ^ 2)) by ring]
    linarith
  have hdecomp : ∀ᶠ s : ℝ in 𝓝[>] 0,
      (s : ℂ) * (∫ v in Set.Ioo (0 : ℝ) 1,
        (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * P v) =
      (Complex.Gamma ((s : ℂ) + 1) * Complex.Gamma ((s : ℂ) + 1) /
        Complex.Gamma (2 * (s : ℂ) + 1)) * (P 0 + P 1) +
      (s : ℂ) * (∫ v in Set.Ioo (0 : ℝ) 1,
        (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * Q v) := by
    filter_upwards [self_mem_nhdsWithin, hbeta_L] with s (hs0 : 0 < s) hbL
    have hInt : ∀ {R : ℝ → ℂ}, ContinuousOn R (Set.Icc 0 1) →
        IntegrableOn (fun v : ℝ ↦ (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * R v)
          (Set.Ioo 0 1) := fun {R} hR ↦ by
      obtain ⟨MR, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn hR
      let MR₀ : ℝ := max MR 0
      have hmaj : IntegrableOn (fun v : ℝ ↦ MR₀ * (v ^ (s - 1) * (1 - v) ^ (s - 1)))
          (Set.Ioo 0 1) := (integrableOn_Ioo_beta hs0).const_mul MR₀
      have hcont : ContinuousOn
          (fun v : ℝ ↦ (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * R v)
          (Set.Ioo 0 1) :=
        ((continuous_ofReal.continuousOn.cpow continuousOn_const fun _ hv ↦
          Complex.ofReal_mem_slitPlane.2 (Set.mem_Ioo.mp hv).1).mul
          ((continuousOn_const.sub continuous_ofReal.continuousOn).cpow continuousOn_const
            fun v hv ↦ by
              change (1 : ℂ) - (v : ℂ) ∈ slitPlane
              rw [show (1 : ℂ) - (v : ℂ) = ((1 - v : ℝ) : ℂ) by push_cast; rfl]
              exact Complex.ofReal_mem_slitPlane.2 (sub_pos.mpr (Set.mem_Ioo.mp hv).2))).mul
          (hR.mono Set.Ioo_subset_Icc_self)
      refine hmaj.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
        ((ae_restrict_mem measurableSet_Ioo).mono fun v hv ↦ ?_)
      have h1v0 : 0 < 1 - v := sub_pos.mpr hv.2
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv.1,
        show (1 : ℂ) - (v : ℂ) = ((1 - v : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos h1v0]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
      calc v ^ (s - 1) * (1 - v) ^ (s - 1) * ‖R v‖
        _ ≤ v ^ (s - 1) * (1 - v) ^ (s - 1) * MR₀ :=
            mul_le_mul_of_nonneg_left
              ((hMR v (Set.Ioo_subset_Icc_self hv)).trans (le_max_left _ _))
              (mul_nonneg (Real.rpow_nonneg hv.1.le _) (Real.rpow_nonneg h1v0.le _))
        _ = MR₀ * (v ^ (s - 1) * (1 - v) ^ (s - 1)) := by ring
    have hsplit : ∫ v in Set.Ioo (0 : ℝ) 1,
        (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * P v =
        (∫ v in Set.Ioo (0 : ℝ) 1,
          (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * L v) +
        (∫ v in Set.Ioo (0 : ℝ) 1,
          (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * Q v) := by
      rw [← integral_add (hInt hL_cont) (hInt hQ_cont)]
      refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
      dsimp [Q]; ring
    rw [hsplit, mul_add, hbL]
  refine Tendsto.congr' (EventuallyEq.symm hdecomp) ?_
  have ht_gam : Tendsto (fun s : ℝ ↦
      (Complex.Gamma ((s : ℂ) + 1) * Complex.Gamma ((s : ℂ) + 1) /
        Complex.Gamma (2 * (s : ℂ) + 1)) * (P 0 + P 1))
      (𝓝[>] 0) (𝓝 (P 0 + P 1)) := by
    have hc : ContinuousAt (fun z : ℂ ↦
        (Complex.Gamma (z + 1) * Complex.Gamma (z + 1) /
          Complex.Gamma (2 * z + 1)) * (P 0 + P 1)) 0 := by
      have hg1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z + 1)) 0 := by
        have h : DifferentiableAt ℂ Complex.Gamma ((0 : ℂ) + 1) := by
          rw [zero_add]; exact Complex.differentiableAt_Gamma_one
        exact h.comp 0 (differentiableAt_id.add_const 1)
      have hg2 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (2 * z + 1)) 0 := by
        have h : DifferentiableAt ℂ Complex.Gamma (2 * (0 : ℂ) + 1) := by
          rw [mul_zero, zero_add]; exact Complex.differentiableAt_Gamma_one
        exact h.comp 0 ((differentiableAt_id.const_mul 2).add_const 1)
      refine (((hg1.mul hg1).continuousAt.div hg2.continuousAt ?_).mul continuousAt_const)
      simp
    have ht0 : Tendsto
        ((fun z : ℂ ↦ (Complex.Gamma (z + 1) * Complex.Gamma (z + 1) /
          Complex.Gamma (2 * z + 1)) * (P 0 + P 1)) ∘ Complex.ofReal)
        (𝓝[>] 0) (𝓝 ((Complex.Gamma ((0 : ℂ) + 1) * Complex.Gamma ((0 : ℂ) + 1) /
          Complex.Gamma (2 * (0 : ℂ) + 1)) * (P 0 + P 1))) :=
      (hc.tendsto.comp (Complex.continuous_ofReal.tendsto 0)).mono_left nhdsWithin_le_nhds
    simpa [Function.comp_def] using ht0
  simpa using ht_gam.add ht_Q

/-- Real right-hand limit of `Shintani.coneMellin r₁ r₂ ε s` as `s → 0⁺` for
`r₁, r₂ ∈ Set.Ioc 0 1` and `1 < ε`:
`lim_{s → 0⁺} coneMellin r₁ r₂ ε s = (B₂(r₁) + B₂(r₂))/4 * (ε + ε⁻¹) + B₁(r₁) * B₁(r₂)`. -/
theorem tendsto_coneMellin_zero {r₁ r₂ ε : ℝ} (hr₁ : r₁ ∈ Set.Ioc (0 : ℝ) 1)
    (hr₂ : r₂ ∈ Set.Ioc (0 : ℝ) 1) (hε : 1 < ε) :
    Tendsto (fun s : ℝ ↦ coneMellin r₁ r₂ ε (s : ℂ)) (𝓝[>] 0)
      (𝓝 (((bernoulliFun 2 r₁ : ℂ) + bernoulliFun 2 r₂) / 4 * ((ε : ℂ) + (ε⁻¹ : ℝ)) +
        (bernoulliFun 1 r₁ : ℂ) * bernoulliFun 1 r₂)) := by
  have hε0 : 0 < ε := zero_lt_one.trans hε
  have hδ0 : 0 < ε⁻¹ := inv_pos.mpr hε0
  have hδ1 : ε⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hε).le
  have hr₁_icc : r₁ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr₁
  have hr₂_icc : r₂ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr₂
  have hr12_pos : 0 < r₁ + r₂ * ε⁻¹ := add_pos hr₁.1 (mul_pos hr₂.1 hδ0)
  have hcw_cont : ContinuousOn (fun v : ℝ ↦ (coneWeight ε v : ℂ)) (Set.Icc 0 1) := by
    have : (fun v : ℝ ↦ (coneWeight ε v : ℂ)) = fun v : ℝ ↦ ((ε * v + ε⁻¹ * (1 - v) : ℝ) : ℂ) := by
      ext v; rw [coneWeight_def]
    rw [this]; fun_prop
  have hcw_ne : ∀ v ∈ Set.Icc (0 : ℝ) 1, (coneWeight ε v : ℂ) ≠ 0 := fun v hv ↦
    Complex.ofReal_ne_zero.mpr (hδ0.trans_le (coneWeight_mem_Icc hε hv).1).ne'
  have hP0_cont : ContinuousOn (conePoly0 ε) (Set.Icc 0 1) := fun v hv ↦ by
    have : conePoly0 ε = fun w ↦ ((coneWeight ε w : ℂ))⁻¹ := funext (conePoly0_def ε)
    rw [this]; exact (hcw_cont v hv).inv₀ (hcw_ne v hv)
  have hP1_cont : ContinuousOn (conePoly1 r₁ r₂ ε) (Set.Icc 0 1) := by
    have : conePoly1 r₁ r₂ ε = fun w ↦
        -((bernoulliFun 1 r₁ : ℂ) / (coneWeight ε w : ℂ)) - (bernoulliFun 1 r₂ : ℂ) :=
      funext (conePoly1_def r₁ r₂ ε)
    rw [this]; exact ((continuousOn_const.div hcw_cont hcw_ne).neg).sub continuousOn_const
  have hP2_cont : ContinuousOn (conePoly2 r₁ r₂ ε) (Set.Icc 0 1) := by
    have : conePoly2 r₁ r₂ ε = fun w ↦
        (bernoulliFun 2 r₁ : ℂ) / (2 * (coneWeight ε w : ℂ)) +
          (bernoulliFun 1 r₁ : ℂ) * (bernoulliFun 1 r₂ : ℂ) +
          (bernoulliFun 2 r₂ : ℂ) / 2 * (coneWeight ε w : ℂ) :=
      funext (conePoly2_def r₁ r₂ ε)
    rw [this]
    exact ((continuousOn_const.div (continuousOn_const.mul hcw_cont) fun v hv ↦
      mul_ne_zero two_ne_zero (hcw_ne v hv)).add continuousOn_const).add
      (continuousOn_const.mul hcw_cont)
  let J : (ℝ → ℂ) → ℝ → ℂ := fun P s ↦ (s : ℂ) * ∫ v in Set.Ioo (0 : ℝ) 1,
    (v : ℂ) ^ ((s : ℂ) - 1) * (1 - (v : ℂ)) ^ ((s : ℂ) - 1) * P v
  let I_rem : ℝ → ℂ := fun s ↦ ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) ε⁻¹,
    (p.1 : ℂ) ^ ((s : ℂ) - 1) * (1 - (p.1 : ℂ)) ^ ((s : ℂ) - 1) *
      (p.2 : ℂ) ^ (2 * (s : ℂ) - 3) * coneRem r₁ r₂ ε p.1 p.2
  let I_tail : ℝ → ℂ := fun s ↦ ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi ε⁻¹,
    (p.1 : ℂ) ^ ((s : ℂ) - 1) * (1 - (p.1 : ℂ)) ^ ((s : ℂ) - 1) *
      (p.2 : ℂ) ^ (2 * (s : ℂ) - 3) * coneKernel r₁ r₂ ε p.1 p.2
  have hrew : ∀ᶠ s : ℝ in 𝓝[>] 0, coneMellin r₁ r₂ ε (s : ℂ) =
      (Complex.Gamma ((s : ℂ) + 1) ^ 2)⁻¹ *
        (((s : ℂ) * ((ε⁻¹ : ℝ) : ℂ) ^ (2 * (s : ℂ) - 2) / (2 * (s : ℂ) - 2)) * J (conePoly0 ε) s +
          ((s : ℂ) * ((ε⁻¹ : ℝ) : ℂ) ^ (2 * (s : ℂ) - 1) / (2 * (s : ℂ) - 1)) *
            J (conePoly1 r₁ r₂ ε) s +
          (((ε⁻¹ : ℝ) : ℂ) ^ (2 * (s : ℂ)) / 2) * J (conePoly2 r₁ r₂ ε) s +
          (s : ℂ) ^ 2 * I_rem s + (s : ℂ) ^ 2 * I_tail s) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.1.ne'
    have hgam1 : (Complex.Gamma (s : ℂ))⁻¹ = (s : ℂ) * (Complex.Gamma ((s : ℂ) + 1))⁻¹ := by
      simpa [one_div] using Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s : ℂ)
    have hgam : (Complex.Gamma (s : ℂ) ^ 2)⁻¹ =
        (s : ℂ) ^ 2 * (Complex.Gamma ((s : ℂ) + 1) ^ 2)⁻¹ := by
      rw [← inv_pow, hgam1, mul_pow, inv_pow]
    rw [coneMellin_def, hgam]
    dsimp [J, I_rem, I_tail]
    have h2 : (s : ℂ) * (((ε⁻¹ : ℝ) : ℂ) ^ (2 * (s : ℂ)) / (2 * (s : ℂ))) =
        ((ε⁻¹ : ℝ) : ℂ) ^ (2 * (s : ℂ)) / 2 := by field_simp [hs_ne]
    linear_combination (Complex.Gamma ((s : ℂ) + 1) ^ 2)⁻¹ * J (conePoly2 r₁ r₂ ε) s * h2
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  have ht_gam : Tendsto (fun s : ℝ ↦ (Complex.Gamma ((s : ℂ) + 1) ^ 2)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun z : ℂ ↦ (Complex.Gamma (z + 1) ^ 2)⁻¹) 0 := by
      have hg : DifferentiableAt ℂ Complex.Gamma ((0 : ℂ) + 1) := by
        rw [zero_add]; exact Complex.differentiableAt_Gamma_one
      exact ((hg.comp 0 (differentiableAt_id.add_const 1)).pow 2).continuousAt.inv₀ (by simp)
    have ht0 : Tendsto ((fun z : ℂ ↦ (Complex.Gamma (z + 1) ^ 2)⁻¹) ∘ Complex.ofReal)
        (𝓝[>] 0) (𝓝 (Complex.Gamma ((0 : ℂ) + 1) ^ 2)⁻¹) :=
      (hc.tendsto.comp (Complex.continuous_ofReal.tendsto 0)).mono_left nhdsWithin_le_nhds
    simpa [Function.comp_def] using ht0
  have hδC_ne : ((ε⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ0.ne'
  have ht_p0 : Tendsto (fun s : ℝ ↦
      ((s : ℂ) * ((ε⁻¹ : ℝ) : ℂ) ^ (2 * (s : ℂ) - 2) / (2 * (s : ℂ) - 2)) * J (conePoly0 ε) s)
      (𝓝[>] 0) (𝓝 0) := by
    have hc1 : ContinuousAt (fun z : ℂ ↦ z * ((ε⁻¹ : ℝ) : ℂ) ^ (2 * z - 2) / (2 * z - 2)) 0 :=
      ((differentiableAt_id.mul (DifferentiableAt.const_cpow
        ((differentiableAt_id.const_mul 2).sub_const 2) (Or.inl hδC_ne))).div
        ((differentiableAt_id.const_mul 2).sub_const 2) (by norm_num)).continuousAt
    have ht1 : Tendsto
        ((fun z : ℂ ↦ z * ((ε⁻¹ : ℝ) : ℂ) ^ (2 * z - 2) / (2 * z - 2)) ∘ Complex.ofReal)
        (𝓝[>] 0) (𝓝 (0 * ((ε⁻¹ : ℝ) : ℂ) ^ (2 * (0 : ℂ) - 2) / (2 * (0 : ℂ) - 2))) :=
      (hc1.tendsto.comp (Complex.continuous_ofReal.tendsto 0)).mono_left nhdsWithin_le_nhds
    have ht1' : Tendsto
        (fun s : ℝ ↦ (s : ℂ) * ((ε⁻¹ : ℝ) : ℂ) ^ (2 * (s : ℂ) - 2) / (2 * (s : ℂ) - 2))
        (𝓝[>] 0) (𝓝 0) := by simpa [Function.comp_def] using ht1
    simpa using ht1'.mul (beta_singular_limit hP0_cont)
  have ht_p1 : Tendsto (fun s : ℝ ↦
      ((s : ℂ) * ((ε⁻¹ : ℝ) : ℂ) ^ (2 * (s : ℂ) - 1) / (2 * (s : ℂ) - 1)) *
        J (conePoly1 r₁ r₂ ε) s)
      (𝓝[>] 0) (𝓝 0) := by
    have hc1 : ContinuousAt (fun z : ℂ ↦ z * ((ε⁻¹ : ℝ) : ℂ) ^ (2 * z - 1) / (2 * z - 1)) 0 :=
      ((differentiableAt_id.mul (DifferentiableAt.const_cpow
        ((differentiableAt_id.const_mul 2).sub_const 1) (Or.inl hδC_ne))).div
        ((differentiableAt_id.const_mul 2).sub_const 1) (by norm_num)).continuousAt
    have ht1 : Tendsto
        ((fun z : ℂ ↦ z * ((ε⁻¹ : ℝ) : ℂ) ^ (2 * z - 1) / (2 * z - 1)) ∘ Complex.ofReal)
        (𝓝[>] 0) (𝓝 (0 * ((ε⁻¹ : ℝ) : ℂ) ^ (2 * (0 : ℂ) - 1) / (2 * (0 : ℂ) - 1))) :=
      (hc1.tendsto.comp (Complex.continuous_ofReal.tendsto 0)).mono_left nhdsWithin_le_nhds
    have ht1' : Tendsto
        (fun s : ℝ ↦ (s : ℂ) * ((ε⁻¹ : ℝ) : ℂ) ^ (2 * (s : ℂ) - 1) / (2 * (s : ℂ) - 1))
        (𝓝[>] 0) (𝓝 0) := by simpa [Function.comp_def] using ht1
    simpa using ht1'.mul (beta_singular_limit hP1_cont)
  have ht_p2 : Tendsto (fun s : ℝ ↦
      (((ε⁻¹ : ℝ) : ℂ) ^ (2 * (s : ℂ)) / 2) * J (conePoly2 r₁ r₂ ε) s)
      (𝓝[>] 0) (𝓝 ((conePoly2 r₁ r₂ ε 0 + conePoly2 r₁ r₂ ε 1) / 2)) := by
    have hc1 : ContinuousAt (fun z : ℂ ↦ ((ε⁻¹ : ℝ) : ℂ) ^ (2 * z) / 2) 0 :=
      ((DifferentiableAt.const_cpow (differentiableAt_id.const_mul 2)
        (Or.inl hδC_ne)).div_const 2).continuousAt
    have ht1 : Tendsto
        ((fun z : ℂ ↦ ((ε⁻¹ : ℝ) : ℂ) ^ (2 * z) / 2) ∘ Complex.ofReal)
        (𝓝[>] 0) (𝓝 (((ε⁻¹ : ℝ) : ℂ) ^ (2 * (0 : ℂ)) / 2)) :=
      (hc1.tendsto.comp (Complex.continuous_ofReal.tendsto 0)).mono_left nhdsWithin_le_nhds
    have ht1' : Tendsto (fun s : ℝ ↦ ((ε⁻¹ : ℝ) : ℂ) ^ (2 * (s : ℂ)) / 2)
        (𝓝[>] 0) (𝓝 (1 / 2 : ℂ)) := by simpa [Function.comp_def] using ht1
    have hm := ht1'.mul (beta_singular_limit hP2_cont)
    simpa [div_eq_inv_mul, mul_comm] using hm
  have hbeta_real_le : ∀ {s : ℝ}, 0 < s → s < 1 / 4 →
      s * (∫ v in Set.Ioo (0 : ℝ) 1, v ^ (s - 1) * (1 - v) ^ (s - 1)) ≤ 4 := fun {s} hs0 hs4 ↦ by
    have hi_vb : IntegrableOn (fun v : ℝ ↦ v ^ (s - 1)) (Set.Ioo 0 1) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hi_1vb : IntegrableOn (fun v : ℝ ↦ (1 - v) ^ (s - 1)) (Set.Ioo 0 1) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
        ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      simpa [sub_zero, sub_self] using (intervalIntegral.intervalIntegrable_rpow'
        (a := (0 : ℝ)) (b := 1) (r := s - 1) (by linarith)).comp_sub_left 1 |>.symm
    have hle_sum : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        v ^ (s - 1) * (1 - v) ^ (s - 1) ≤ 2 * v ^ (s - 1) + 2 * (1 - v) ^ (s - 1) :=
      fun v hv ↦ by
        rcases le_or_gt v (1 / 2) with hv2 | hv2
        · have h1v : (1 - v) ^ (s - 1) ≤ 2 := by
            calc (1 - v) ^ (s - 1) ≤ (1 / 2 : ℝ) ^ (s - 1) :=
                  Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
              _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
              _ = 2 := by norm_num
          have hnn : 0 ≤ 2 * (1 - v) ^ (s - 1) :=
            mul_nonneg (by norm_num) (Real.rpow_nonneg (sub_pos.mpr hv.2).le _)
          nlinarith [mul_le_mul_of_nonneg_left h1v (Real.rpow_nonneg hv.1.le (s - 1))]
        · have hv_p : v ^ (s - 1) ≤ 2 := by
            calc v ^ (s - 1) ≤ (1 / 2 : ℝ) ^ (s - 1) :=
                  Real.rpow_le_rpow_of_nonpos (by norm_num) hv2.le (by linarith)
              _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
              _ = 2 := by norm_num
          have hnn : 0 ≤ 2 * v ^ (s - 1) :=
            mul_nonneg (by norm_num) (Real.rpow_nonneg hv.1.le _)
          have h1v_nn : 0 ≤ (1 - v) ^ (s - 1) := Real.rpow_nonneg (sub_pos.mpr hv.2).le _
          nlinarith [mul_le_mul_of_nonneg_right hv_p h1v_nn]
    have hint_le : ∫ v in Set.Ioo (0 : ℝ) 1, v ^ (s - 1) * (1 - v) ^ (s - 1) ≤ 4 / s := by
      calc ∫ v in Set.Ioo (0 : ℝ) 1, v ^ (s - 1) * (1 - v) ^ (s - 1)
        _ ≤ ∫ v in Set.Ioo (0 : ℝ) 1, (2 * v ^ (s - 1) + 2 * (1 - v) ^ (s - 1)) :=
            integral_mono_ae (integrableOn_Ioo_beta hs0)
              ((hi_vb.const_mul 2).add (hi_1vb.const_mul 2))
              ((ae_restrict_mem measurableSet_Ioo).mono hle_sum)
        _ = 2 * (∫ v in Set.Ioo (0 : ℝ) 1, v ^ (s - 1)) +
              2 * (∫ v in Set.Ioo (0 : ℝ) 1, (1 - v) ^ (s - 1)) := by
            rw [integral_add (hi_vb.const_mul 2) (hi_1vb.const_mul 2),
              integral_const_mul, integral_const_mul]
        _ = 4 / s := by
            have hv_eq : ∫ v in Set.Ioo (0 : ℝ) 1, v ^ (s - 1) = 1 / s := by
              rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
                integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow,
                Real.zero_rpow hs0.ne', sub_zero]
            have h1v_eq : ∫ v in Set.Ioo (0 : ℝ) 1, (1 - v) ^ (s - 1) = 1 / s := by
              rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
                intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ (s - 1)) 1, sub_self,
                sub_zero, integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow,
                Real.zero_rpow hs0.ne', sub_zero]
            rw [hv_eq, h1v_eq]; ring
    calc s * (∫ v in Set.Ioo (0 : ℝ) 1, v ^ (s - 1) * (1 - v) ^ (s - 1))
      _ ≤ s * (4 / s) := mul_le_mul_of_nonneg_left hint_le hs0.le
      _ = 4 := mul_div_cancel₀ 4 hs0.ne'
  have ht_rem : Tendsto (fun s : ℝ ↦ (s : ℂ) ^ 2 * I_rem s) (𝓝[>] 0) (𝓝 0) := by
    let C_rem : ℝ := ε * (2 * ε ^ 3 + ε ^ 2 + ε + 3)
    have hCrem_nn : 0 ≤ C_rem := by dsimp [C_rem]; positivity
    have hrem_cont : ContinuousOn (fun p : ℝ × ℝ ↦ coneRem r₁ r₂ ε p.1 p.2)
        (Set.Ioo 0 1 ×ˢ Set.Ioc 0 ε⁻¹) := by
      have hk1 : ContinuousOn (fun p : ℝ × ℝ ↦ Bernoulli.bernoulliGenKernel (r₁ : ℂ) (-p.2 : ℂ))
          (Set.Ioo 0 1 ×ˢ Set.Ioc 0 ε⁻¹) :=
        Bernoulli.continuousOn_uncurry_bernoulliGenKernel.comp
          (continuousOn_const.prodMk (continuous_ofReal.neg.comp continuous_snd).continuousOn)
          fun p hp ↦ ⟨Set.mem_univ _, by
            change ‖(-p.2 : ℂ)‖ < 2 * Real.pi
            rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp.2.1]
            linarith [hp.2.2, hδ1, Real.pi_gt_three]⟩
      have hk2 : ContinuousOn (fun p : ℝ × ℝ ↦
          Bernoulli.bernoulliGenKernel (r₂ : ℂ) (-(coneWeight ε p.1 * p.2 : ℝ) : ℂ))
          (Set.Ioo 0 1 ×ˢ Set.Ioc 0 ε⁻¹) :=
        Bernoulli.continuousOn_uncurry_bernoulliGenKernel.comp
          (continuousOn_const.prodMk (continuous_ofReal.neg.comp
            ((show Continuous (fun p : ℝ × ℝ ↦ coneWeight ε p.1 * p.2) by
              have : (fun p : ℝ × ℝ ↦ coneWeight ε p.1 * p.2) =
                  fun p ↦ (ε * p.1 + ε⁻¹ * (1 - p.1)) * p.2 := by ext p; rw [coneWeight_def]
              rw [this]; fun_prop))).continuousOn)
          fun p hp ↦ ⟨Set.mem_univ _, by
            have ha := coneWeight_mem_Icc hε (Set.Ioo_subset_Icc_self hp.1)
            change ‖(-(coneWeight ε p.1 * p.2 : ℝ) : ℂ)‖ < 2 * Real.pi
            rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (mul_pos (hδ0.trans_le ha.1) hp.2.1)]
            have h1 := (mul_le_mul ha.2 hp.2.2 hp.2.1.le hε0.le).trans_eq (mul_inv_cancel₀ hε0.ne')
            linarith [Real.pi_gt_three]⟩
      have hcw_prod : ContinuousOn (fun p : ℝ × ℝ ↦ (coneWeight ε p.1 : ℂ))
          (Set.Ioo 0 1 ×ˢ Set.Ioc 0 ε⁻¹) :=
        hcw_cont.comp continuousOn_fst fun _ h ↦ Set.Ioo_subset_Icc_self h.1
      have hker_cont : ContinuousOn (fun p : ℝ × ℝ ↦ coneKernel r₁ r₂ ε p.1 p.2)
          (Set.Ioo 0 1 ×ˢ Set.Ioc 0 ε⁻¹) := by
        have : (fun p : ℝ × ℝ ↦ coneKernel r₁ r₂ ε p.1 p.2) = fun p ↦
            Bernoulli.bernoulliGenKernel (r₁ : ℂ) (-p.2 : ℂ) *
              Bernoulli.bernoulliGenKernel (r₂ : ℂ) (-(coneWeight ε p.1 * p.2 : ℝ) : ℂ) /
              (coneWeight ε p.1 : ℂ) := funext fun p ↦ coneKernel_def r₁ r₂ ε p.1 p.2
        rw [this]
        exact (hk1.mul hk2).div hcw_prod fun _ h ↦ hcw_ne _ (Set.Ioo_subset_Icc_self h.1)
      have hrem_eq : (fun p : ℝ × ℝ ↦ coneRem r₁ r₂ ε p.1 p.2) = fun p ↦
          coneKernel r₁ r₂ ε p.1 p.2 - (conePoly0 ε p.1 + conePoly1 r₁ r₂ ε p.1 * (p.2 : ℂ) +
            conePoly2 r₁ r₂ ε p.1 * (p.2 : ℂ) ^ 2) :=
        funext fun p ↦ coneRem_def r₁ r₂ ε p.1 p.2
      rw [hrem_eq]
      exact hker_cont.sub (((hP0_cont.comp continuousOn_fst fun (_ : ℝ × ℝ) h ↦
          Set.Ioo_subset_Icc_self (Set.mem_prod.mp h).1).add
        ((hP1_cont.comp continuousOn_fst fun (_ : ℝ × ℝ) h ↦
          Set.Ioo_subset_Icc_self (Set.mem_prod.mp h).1).mul
          (continuous_ofReal.comp continuous_snd).continuousOn)).add
        ((hP2_cont.comp continuousOn_fst fun (_ : ℝ × ℝ) h ↦
          Set.Ioo_subset_Icc_self (Set.mem_prod.mp h).1).mul
          ((continuous_ofReal.comp continuous_snd).pow 2).continuousOn))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun s : ℝ ↦ s * (4 * C_rem * ε⁻¹)) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with _ _ using norm_nonneg _
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
      let f_s : ℝ → ℝ := fun v ↦ v ^ (s - 1) * (1 - v) ^ (s - 1)
      let maj_s : ℝ × ℝ → ℝ := fun p ↦ f_s p.1 * C_rem
      have hmaj_int : IntegrableOn maj_s (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) ε⁻¹) := by
        change Integrable maj_s (volume.restrict _)
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact (integrableOn_Ioo_beta hs.1).mul_prod
          (integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := ENNReal.coe_ne_top))
      have hpw : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) ε⁻¹,
          ‖(p.1 : ℂ) ^ ((s : ℂ) - 1) * (1 - (p.1 : ℂ)) ^ ((s : ℂ) - 1) *
            (p.2 : ℂ) ^ (2 * (s : ℂ) - 3) * coneRem r₁ r₂ ε p.1 p.2‖ ≤ maj_s p := fun p hp ↦ by
        have hp10 : 0 < p.1 := hp.1.1
        have h1p : 0 < 1 - p.1 := sub_pos.mpr hp.1.2
        have hp20 : 0 < p.2 := hp.2.1
        have hfs_nn : 0 ≤ f_s p.1 :=
          mul_nonneg (Real.rpow_nonneg hp10.le _) (Real.rpow_nonneg h1p.le _)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp10,
          show (1 : ℂ) - (p.1 : ℂ) = ((1 - p.1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos h1p, Complex.norm_cpow_eq_rpow_re_of_pos hp20]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.mul_re,
          Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero]
        have hrm := norm_coneRem_le hr₁_icc hr₂_icc hε (Set.Ioo_subset_Icc_self hp.1)
          hp20.le hp.2.2
        have h2s : p.2 ^ (2 * s - 3) * p.2 ^ 3 = p.2 ^ (2 * s) := by
          rw [← Real.rpow_natCast p.2 3, ← Real.rpow_add hp20]; congr 1; push_cast; ring
        have hp2_le1 : p.2 ^ (2 * s) ≤ 1 :=
          Real.rpow_le_one hp20.le (hp.2.2.trans hδ1) (by linarith [hs.1])
        calc p.1 ^ (s - 1) * (1 - p.1) ^ (s - 1) * p.2 ^ (2 * s - 3) *
              ‖coneRem r₁ r₂ ε p.1 p.2‖
          _ ≤ f_s p.1 * p.2 ^ (2 * s - 3) * (C_rem * p.2 ^ 3) :=
              mul_le_mul_of_nonneg_left hrm (mul_nonneg hfs_nn (Real.rpow_nonneg hp20.le _))
          _ = f_s p.1 * C_rem * (p.2 ^ (2 * s - 3) * p.2 ^ 3) := by ring
          _ ≤ f_s p.1 * C_rem * 1 := by
              rw [h2s]; exact mul_le_mul_of_nonneg_left hp2_le1 (mul_nonneg hfs_nn hCrem_nn)
          _ = maj_s p := mul_one _
      have hcont_n : ContinuousOn (fun p : ℝ × ℝ ↦
          ‖(p.1 : ℂ) ^ ((s : ℂ) - 1) * (1 - (p.1 : ℂ)) ^ ((s : ℂ) - 1) *
            (p.2 : ℂ) ^ (2 * (s : ℂ) - 3) * coneRem r₁ r₂ ε p.1 p.2‖)
          (Set.Ioo 0 1 ×ˢ Set.Ioc 0 ε⁻¹) :=
        continuous_norm.comp_continuousOn
          ((((((continuous_ofReal.comp continuous_fst).continuousOn.cpow continuousOn_const
            fun _ hp ↦ Complex.ofReal_mem_slitPlane.2 (Set.mem_Ioo.mp (Set.mem_prod.mp hp).1).1).mul
            ((continuousOn_const.sub (continuous_ofReal.comp continuous_fst).continuousOn).cpow
              continuousOn_const fun p hp ↦ by
                change (1 : ℂ) - (p.1 : ℂ) ∈ slitPlane
                rw [show (1 : ℂ) - (p.1 : ℂ) = ((1 - p.1 : ℝ) : ℂ) by push_cast; rfl]
                exact Complex.ofReal_mem_slitPlane.2
                  (sub_pos.mpr (Set.mem_Ioo.mp (Set.mem_prod.mp hp).1).2))).mul
            ((continuous_ofReal.comp continuous_snd).continuousOn.cpow continuousOn_const
              fun _ hp ↦ Complex.ofReal_mem_slitPlane.2
                (Set.mem_Ioc.mp (Set.mem_prod.mp hp).2).1)).mul hrem_cont))
      have hnorm_I : ‖I_rem s‖ ≤ (∫ v in Set.Ioo (0 : ℝ) 1, f_s v) * (C_rem * ε⁻¹) := by
        have hmaj_val : ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) ε⁻¹, maj_s p =
            (∫ v in Set.Ioo (0 : ℝ) 1, f_s v) * (C_rem * ε⁻¹) := by
          change ∫ p : ℝ × ℝ, f_s p.1 * ((fun _ : ℝ ↦ C_rem) p.2)
            ∂volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) ε⁻¹) = _
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
            integral_prod_mul f_s (fun _ : ℝ ↦ C_rem)]
          have hc : ∫ _ in Set.Ioc (0 : ℝ) ε⁻¹, C_rem = ε⁻¹ * C_rem := by simp [hδ0.le]
          rw [hc]; ring
        rw [← hmaj_val]
        refine (norm_integral_le_integral_norm _).trans
          (integral_mono_ae ?_ hmaj_int
            ((ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioc)).mono hpw))
        exact hmaj_int.mono'
          (hcont_n.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioc))
          ((ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioc)).mono fun p hp ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpw p hp)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
      have hbeta4 := hbeta_real_le hs.1 hs.2
      calc s ^ 2 * ‖I_rem s‖
        _ ≤ s ^ 2 * ((∫ v in Set.Ioo (0 : ℝ) 1, f_s v) * (C_rem * ε⁻¹)) :=
            mul_le_mul_of_nonneg_left hnorm_I (sq_nonneg s)
        _ = s * (s * ∫ v in Set.Ioo (0 : ℝ) 1, f_s v) * (C_rem * ε⁻¹) := by ring
        _ ≤ s * 4 * (C_rem * ε⁻¹) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbeta4 hs.1.le)
              (mul_nonneg hCrem_nn hδ0.le)
        _ = s * (4 * C_rem * ε⁻¹) := by ring
    · have h0 : Tendsto (fun s : ℝ ↦ s * (4 * C_rem * ε⁻¹)) (𝓝 0) (𝓝 (0 * (4 * C_rem * ε⁻¹))) :=
        (continuous_id.mul continuous_const).continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
  have ht_tail : Tendsto (fun s : ℝ ↦ (s : ℂ) ^ 2 * I_tail s) (𝓝[>] 0) (𝓝 0) := by
    have hd_den_pos : 0 < (1 - Real.exp (-ε⁻¹)) * (1 - Real.exp (-(ε⁻¹ ^ 2))) :=
      mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ0)))
        (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sq_pos_of_pos hδ0))))
    let C_tail : ℝ := ((1 - Real.exp (-ε⁻¹)) * (1 - Real.exp (-(ε⁻¹ ^ 2))))⁻¹
    let g_u : ℝ → ℝ := fun u ↦ C_tail * ε * Real.exp (-(r₁ + r₂ * ε⁻¹) * u)
    have hgu_int : IntegrableOn g_u (Set.Ioi ε⁻¹) := by
      have hi0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(r₁ + r₂ * ε⁻¹) * u)) (Set.Ioi ε⁻¹) :=
        ((integrableOn_Ioi_rpow_exp hr12_pos (k := 0) le_rfl).mono_set
          (Set.Ioi_subset_Ioi hδ0.le)).congr
          ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ by simp)
      exact (hi0.const_mul (C_tail * ε)).congr
        ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ rfl)
    let M_tail : ℝ := ∫ u in Set.Ioi ε⁻¹, g_u u
    have htail_cont : ContinuousOn (fun p : ℝ × ℝ ↦ coneKernel r₁ r₂ ε p.1 p.2)
        (Set.Ioo 0 1 ×ˢ Set.Ioi ε⁻¹) := by
      have hden1 : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi ε⁻¹, 1 - Complex.exp (-p.2 : ℂ) ≠ 0 :=
        fun p hp ↦ by
          rw [sub_ne_zero, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, Ne,
            Complex.ofReal_inj]
          exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hδ0.trans hp.2))).ne.symm
      have hden2 : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi ε⁻¹,
          1 - Complex.exp (-(coneWeight ε p.1 * p.2 : ℝ) : ℂ) ≠ 0 := fun p hp ↦ by
        have ha0 := hδ0.trans_le (coneWeight_mem_Icc hε (Set.Ioo_subset_Icc_self hp.1)).1
        rw [sub_ne_zero, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, Ne,
          Complex.ofReal_inj]
        exact (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha0 (hδ0.trans hp.2)))).ne.symm
      have hcw_r : ContinuousOn (fun p : ℝ × ℝ ↦ coneWeight ε p.1 * p.2)
          (Set.Ioo 0 1 ×ˢ Set.Ioi ε⁻¹) := by
        have : (fun p : ℝ × ℝ ↦ coneWeight ε p.1 * p.2) =
            fun p ↦ (ε * p.1 + ε⁻¹ * (1 - p.1)) * p.2 := by ext p; rw [coneWeight_def]
        rw [this]; exact (by fun_prop : Continuous _).continuousOn
      refine ContinuousOn.congr (((((continuous_ofReal.comp continuous_snd).pow 2).continuousOn.mul
          (continuousOn_const.mul (continuous_ofReal.comp continuous_snd).continuousOn).cexp).div
          (continuousOn_const.sub (continuous_ofReal.comp continuous_snd).continuousOn.neg.cexp)
          hden1).mul
          (((continuousOn_const.mul (continuous_ofReal.comp_continuousOn hcw_r)).cexp).div
          (continuousOn_const.sub (continuous_ofReal.comp_continuousOn hcw_r).neg.cexp) hden2))
        fun p hp ↦ coneKernel_eq_of_pos hε r₁ r₂ (Set.Ioo_subset_Icc_self hp.1) (hδ0.trans hp.2)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun s : ℝ ↦ s * (4 * M_tail)) ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with _ _ using norm_nonneg _
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
      let f_s : ℝ → ℝ := fun v ↦ v ^ (s - 1) * (1 - v) ^ (s - 1)
      let maj_s : ℝ × ℝ → ℝ := fun p ↦ f_s p.1 * g_u p.2
      have hmaj_int : IntegrableOn maj_s (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi ε⁻¹) := by
        change Integrable maj_s (volume.restrict _)
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact (integrableOn_Ioo_beta hs.1).mul_prod hgu_int
      have hpw : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi ε⁻¹,
          ‖(p.1 : ℂ) ^ ((s : ℂ) - 1) * (1 - (p.1 : ℂ)) ^ ((s : ℂ) - 1) *
            (p.2 : ℂ) ^ (2 * (s : ℂ) - 3) * coneKernel r₁ r₂ ε p.1 p.2‖ ≤ maj_s p :=
        fun p hp ↦ by
          have hp10 : 0 < p.1 := hp.1.1
          have h1p : 0 < 1 - p.1 := sub_pos.mpr hp.1.2
          have hp20 : 0 < p.2 := hδ0.trans hp.2
          have hfs_nn : 0 ≤ f_s p.1 :=
            mul_nonneg (Real.rpow_nonneg hp10.le _) (Real.rpow_nonneg h1p.le _)
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hp10,
            show (1 : ℂ) - (p.1 : ℂ) = ((1 - p.1 : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_cpow_eq_rpow_re_of_pos h1p, Complex.norm_cpow_eq_rpow_re_of_pos hp20]
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.mul_re,
            Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero]
          have hker := norm_coneKernel_le_of_inv_le (r₁ := r₁) hr₂.1 hε
            (Set.Ioo_subset_Icc_self hp.1) (le_of_lt hp.2)
          have hpow_u : p.2 ^ (2 * s - 3) * p.2 ^ 2 ≤ ε := by
            rw [← Real.rpow_natCast p.2 2, ← Real.rpow_add hp20, Nat.cast_ofNat]
            rcases le_or_gt 1 p.2 with h1 | h1
            · exact (Real.rpow_le_rpow_of_exponent_le h1
                (by linarith [hs.2] : 2 * s - 3 + 2 ≤ 0)).trans
                (by rw [Real.rpow_zero]; linarith)
            · calc p.2 ^ (2 * s - 3 + 2) ≤ (ε⁻¹) ^ (2 * s - 3 + 2) :=
                    Real.rpow_le_rpow_of_nonpos hδ0 (le_of_lt hp.2) (by linarith [hs.2])
                _ ≤ (ε⁻¹) ^ (-1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by linarith [hs.1])
                _ = ε := by rw [Real.rpow_neg_one, inv_inv]
          calc p.1 ^ (s - 1) * (1 - p.1) ^ (s - 1) * p.2 ^ (2 * s - 3) *
                ‖coneKernel r₁ r₂ ε p.1 p.2‖
            _ ≤ f_s p.1 * p.2 ^ (2 * s - 3) *
                  (C_tail * (p.2 ^ 2 * Real.exp (-(r₁ + r₂ * ε⁻¹) * p.2))) :=
                mul_le_mul_of_nonneg_left (by simpa [C_tail, div_eq_inv_mul, mul_assoc] using hker)
                  (mul_nonneg hfs_nn (Real.rpow_nonneg hp20.le _))
            _ = f_s p.1 * (C_tail * (p.2 ^ (2 * s - 3) * p.2 ^ 2) *
                  Real.exp (-(r₁ + r₂ * ε⁻¹) * p.2)) := by ring
            _ ≤ f_s p.1 * g_u p.2 := by
                dsimp [g_u]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow_u (inv_nonneg.mpr hd_den_pos.le))
                    (Real.exp_pos _).le) hfs_nn
      have hcont_n : ContinuousOn (fun p : ℝ × ℝ ↦
          ‖(p.1 : ℂ) ^ ((s : ℂ) - 1) * (1 - (p.1 : ℂ)) ^ ((s : ℂ) - 1) *
            (p.2 : ℂ) ^ (2 * (s : ℂ) - 3) * coneKernel r₁ r₂ ε p.1 p.2‖)
          (Set.Ioo 0 1 ×ˢ Set.Ioi ε⁻¹) :=
        continuous_norm.comp_continuousOn
          ((((((continuous_ofReal.comp continuous_fst).continuousOn.cpow continuousOn_const
            fun _ hp ↦ Complex.ofReal_mem_slitPlane.2 (Set.mem_Ioo.mp (Set.mem_prod.mp hp).1).1).mul
            ((continuousOn_const.sub (continuous_ofReal.comp continuous_fst).continuousOn).cpow
              continuousOn_const fun p hp ↦ by
                change (1 : ℂ) - (p.1 : ℂ) ∈ slitPlane
                rw [show (1 : ℂ) - (p.1 : ℂ) = ((1 - p.1 : ℝ) : ℂ) by push_cast; rfl]
                exact Complex.ofReal_mem_slitPlane.2
                  (sub_pos.mpr (Set.mem_Ioo.mp (Set.mem_prod.mp hp).1).2))).mul
            ((continuous_ofReal.comp continuous_snd).continuousOn.cpow continuousOn_const
              fun _ hp ↦ Complex.ofReal_mem_slitPlane.2
                (hδ0.trans (Set.mem_Ioi.mp (Set.mem_prod.mp hp).2)))).mul htail_cont))
      have hnorm_I : ‖I_tail s‖ ≤ (∫ v in Set.Ioo (0 : ℝ) 1, f_s v) * M_tail := by
        have hmaj_val : ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi ε⁻¹, maj_s p =
            (∫ v in Set.Ioo (0 : ℝ) 1, f_s v) * M_tail := by
          change ∫ p : ℝ × ℝ, f_s p.1 * g_u p.2
            ∂volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioi ε⁻¹) = _
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_mul f_s g_u]
        rw [← hmaj_val]
        refine (norm_integral_le_integral_norm _).trans
          (integral_mono_ae ?_ hmaj_int
            ((ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)).mono hpw))
        exact hmaj_int.mono'
          (hcont_n.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioi))
          ((ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)).mono fun p hp ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpw p hp)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
      have hM_nn : 0 ≤ M_tail :=
        integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ by
          dsimp [g_u]; exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hd_den_pos.le) hε0.le)
            (Real.exp_pos _).le)
      have hbeta4 := hbeta_real_le hs.1 hs.2
      calc s ^ 2 * ‖I_tail s‖
        _ ≤ s ^ 2 * ((∫ v in Set.Ioo (0 : ℝ) 1, f_s v) * M_tail) :=
            mul_le_mul_of_nonneg_left hnorm_I (sq_nonneg s)
        _ = s * (s * ∫ v in Set.Ioo (0 : ℝ) 1, f_s v) * M_tail := by ring
        _ ≤ s * 4 * M_tail :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbeta4 hs.1.le) hM_nn
        _ = s * (4 * M_tail) := by ring
    · have h0 : Tendsto (fun s : ℝ ↦ s * (4 * M_tail)) (𝓝 0) (𝓝 (0 * (4 * M_tail))) :=
        (continuous_id.mul continuous_const).continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
  have hsum_lim := ht_gam.mul ((((ht_p0.add ht_p1).add ht_p2).add ht_rem).add ht_tail)
  have hval_eq : (1 : ℂ) * ((((0 + 0) + (conePoly2 r₁ r₂ ε 0 + conePoly2 r₁ r₂ ε 1) / 2) + 0) + 0) =
      ((bernoulliFun 2 r₁ : ℂ) + bernoulliFun 2 r₂) / 4 * ((ε : ℂ) + (ε⁻¹ : ℝ)) +
        (bernoulliFun 1 r₁ : ℂ) * bernoulliFun 1 r₂ := by
    have heC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε0.ne'
    rw [conePoly2_def, conePoly2_def, coneWeight_zero, coneWeight_one, Complex.ofReal_inv]
    field_simp [heC]; ring
  rwa [hval_eq] at hsum_lim

end ConeZeroLimit

/-! ### 3. Positive Special-Value and Pole-Sharpness Witnesses -/

section Witnesses

/-- Special value `rayMellin 1 2 = π ^ 4 / 90`, confirming `rayMellin` agrees with `ζ(4)` at
`r = 1`, `s = 2`. -/
theorem rayMellin_two : rayMellin 1 2 = (Real.pi : ℂ) ^ 4 / 90 := by
  have hmem : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  rw [← rayZeta_eq_rayMellin hmem (by norm_num : (1 / 2 : ℝ) < (2 : ℂ).re), rayZeta_def]
  have hshift := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by norm_num : 4 ≠ 0), div_zero,
    sub_zero] at hshift
  have hreal_tsum : (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 4) = Real.pi ^ 4 / 90 := by
    convert hshift.tsum_eq using 2 with n
    push_cast; rfl
  have hC := congrArg Complex.ofReal hreal_tsum
  rw [Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat] at hC
  refine Eq.trans ?_ hC
  refine tsum_congr fun n ↦ ?_
  rw [show (-2 : ℂ) * 2 = ((-4 : ℤ) : ℂ) by norm_num, cpow_intCast, zpow_neg]
  change (((n : ℝ) + 1 : ℂ) ^ 4)⁻¹ = _
  push_cast; rw [one_div]; rfl

/-- Pole sharpness of `Shintani.rayMellin` at `s = 1 / 2`: for every `r ∈ Set.Ioc 0 1`,
`‖rayMellin r s‖ → ∞` as `s → (1 / 2)⁺` along the real axis. -/
theorem tendsto_norm_rayMellin_half {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    Tendsto (fun s : ℝ ↦ ‖rayMellin r (s : ℂ)‖) (𝓝[>] (1 / 2)) atTop := by
  have hr_icc : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hr
  let rest : ℝ → ℂ := fun s ↦ (Complex.Gamma (2 * (s : ℂ)))⁻¹ *
    (-(bernoulliFun 1 r : ℂ) / (2 * (s : ℂ)) +
      (∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayRem r u) +
      (∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u))
  have hdecomp : ∀ s : ℝ, rayMellin r (s : ℂ) =
      (Complex.Gamma (2 * (s : ℂ)))⁻¹ / (2 * (s : ℂ) - 1) + rest s := fun s ↦ by
    rw [rayMellin_def]; dsimp [rest]; ring
  let B_ker : ℝ → ℝ := fun u ↦ u ^ 2 * Real.exp (-r * u) / (1 - Real.exp (-1))
  have hB_int : IntegrableOn B_ker (Set.Ioi 1) := by
    have hi : IntegrableOn (fun u : ℝ ↦ u ^ 2 * Real.exp (-r * u)) (Set.Ioi 1) :=
      ((integrableOn_Ioi_rpow_exp hr.1 (k := 2) (by norm_num)).mono_set
        (Set.Ioi_subset_Ioi zero_le_one)).congr
        ((ae_restrict_mem measurableSet_Ioi).mono fun u _ ↦ by
          dsimp only; rw [← Real.rpow_natCast u 2, Nat.cast_ofNat])
    exact hi.div_const _
  let M_ker : ℝ := ∫ u in Set.Ioi (1 : ℝ), B_ker u
  have hgam_cont : ContinuousAt (fun s : ℝ ↦ ‖(Complex.Gamma (2 * (s : ℂ)))⁻¹‖) (1 / 2) := by
    have hg : DifferentiableAt ℂ Complex.Gamma (2 * ((1 / 2 : ℝ) : ℂ)) := by
      rw [show 2 * ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; norm_num]
      exact Complex.differentiableAt_Gamma_one
    have hc1 : ContinuousAt (fun z : ℂ ↦ (Complex.Gamma (2 * z))⁻¹) ((1 / 2 : ℝ) : ℂ) :=
      (hg.comp _ (differentiableAt_id.const_mul 2)).continuousAt.inv₀
        (by change Complex.Gamma (2 * ((1 / 2 : ℝ) : ℂ)) ≠ 0
            rw [show 2 * ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; norm_num, Complex.Gamma_one]
            exact one_ne_zero)
    have hc : ContinuousAt (fun s : ℝ ↦ (Complex.Gamma (2 * (s : ℂ)))⁻¹) (1 / 2) :=
      hc1.comp (g := fun z : ℂ ↦ (Complex.Gamma (2 * z))⁻¹)
        (Complex.continuous_ofReal.continuousAt (x := (1 / 2 : ℝ)))
    exact continuous_norm.continuousAt.comp hc
  have hgam_val : ‖(Complex.Gamma (2 * ((1 / 2 : ℝ) : ℂ)))⁻¹‖ = 1 := by
    rw [show 2 * ((1 / 2 : ℝ) : ℂ) = 1 by push_cast; norm_num, Complex.Gamma_one, inv_one, norm_one]
  have hgam_ev : ∀ᶠ s : ℝ in 𝓝[>] (1 / 2),
      1 / 2 ≤ ‖(Complex.Gamma (2 * (s : ℂ)))⁻¹‖ ∧ ‖(Complex.Gamma (2 * (s : ℂ)))⁻¹‖ ≤ 2 := by
    have hball := hgam_cont.tendsto.eventually
      (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hball.filter_mono nhdsWithin_le_nhds] with s hs
    change dist _ _ < (1 / 2 : ℝ) at hs
    rw [Real.dist_eq, hgam_val] at hs
    have habs := abs_lt.mp hs
    exact ⟨by linarith, by linarith⟩
  let C_rest : ℝ := 2 * (|bernoulliFun 1 r| + 1 + |M_ker|)
  have hrest_ev : ∀ᶠ s : ℝ in 𝓝[>] (1 / 2), ‖rest s‖ ≤ C_rest := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 3 / 4), hgam_ev] with s hs hgam
    have hs_pos : 0 < 2 * s := by linarith [hs.1]
    have ht1 : ‖-(bernoulliFun 1 r : ℂ) / (2 * (s : ℂ))‖ ≤ |bernoulliFun 1 r| := by
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1] : 0 < s)]
      exact div_le_self (abs_nonneg _) (by linarith [hs.1])
    have ht2 : ‖∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayRem r u‖ ≤ 1 := by
      have hconst1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc 0 1) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hle_int : ‖∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayRem r u‖ ≤
          ∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ) := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ hconst1 ?_)
        · have hcont : ContinuousOn
              (fun u : ℝ ↦ ‖(u : ℂ) ^ (2 * (s : ℂ) - 2) * rayRem r u‖) (Set.Ioc 0 1) :=
            continuous_norm.comp_continuousOn
              ((continuous_ofReal.continuousOn.cpow continuousOn_const
                fun (_ : ℝ) hu ↦ Complex.ofReal_mem_slitPlane.2 (Set.mem_Ioc.mp hu).1).mul
                (((continuousOn_rayKernel_Ici r).mono fun (_ : ℝ) h ↦ (Set.mem_Ioc.mp h).1.le).sub
                  (continuousOn_const.sub (continuousOn_const.mul continuous_ofReal.continuousOn))))
          refine hconst1.mono' (hcont.aestronglyMeasurable measurableSet_Ioc)
            ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_)
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul,
            Complex.norm_cpow_eq_rpow_re_of_pos hu.1,
            show (2 * (s : ℂ) - 2).re = 2 * s - 2 by simp]
          calc u ^ (2 * s - 2) * ‖rayRem r u‖
            _ ≤ u ^ (2 * s - 2) * u ^ 2 :=
                mul_le_mul_of_nonneg_left (norm_rayRem_le hr_icc hu.1.le hu.2)
                  (Real.rpow_nonneg hu.1.le _)
            _ = u ^ (2 * s) := by rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu.1]; congr 1; ring
            _ ≤ 1 := Real.rpow_le_one hu.1.le hu.2 hs_pos.le
        · refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ ?_
          dsimp only
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1,
            show (2 * (s : ℂ) - 2).re = 2 * s - 2 by simp]
          calc u ^ (2 * s - 2) * ‖rayRem r u‖
            _ ≤ u ^ (2 * s - 2) * u ^ 2 :=
                mul_le_mul_of_nonneg_left (norm_rayRem_le hr_icc hu.1.le hu.2)
                  (Real.rpow_nonneg hu.1.le _)
            _ = u ^ (2 * s) := by rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu.1]; congr 1; ring
            _ ≤ 1 := Real.rpow_le_one hu.1.le hu.2 hs_pos.le
      simpa using hle_int
    have ht3 : ‖∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u‖ ≤ |M_ker| := by
      have hpw : ∀ u ∈ Set.Ioi (1 : ℝ),
          ‖(u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u‖ ≤ B_ker u := fun u hu ↦ by
        have hu0 : 0 < u := zero_lt_one.trans hu
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0,
          show (2 * (s : ℂ) - 2).re = 2 * s - 2 by simp]
        have hpow : u ^ (2 * s - 2) * u ≤ u ^ 2 := by
          have hp1 : u ^ (2 * s - 2) * u ^ (1 : ℝ) = u ^ (2 * s - 1) := by
            rw [← Real.rpow_add hu0]; congr 1; ring
          rw [Real.rpow_one] at hp1; rw [hp1, ← Real.rpow_natCast u 2]
          exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hu) (by push_cast; linarith [hs.2])
        have hden : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
        calc u ^ (2 * s - 2) * ‖rayKernel r u‖
          _ ≤ u ^ (2 * s - 2) * (u * Real.exp (-r * u) / (1 - Real.exp (-1))) :=
              mul_le_mul_of_nonneg_left (norm_rayKernel_le_of_one_le (le_of_lt hu))
                (Real.rpow_nonneg hu0.le _)
          _ = (u ^ (2 * s - 2) * u) * (Real.exp (-r * u) / (1 - Real.exp (-1))) := by ring
          _ ≤ u ^ 2 * (Real.exp (-r * u) / (1 - Real.exp (-1))) :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = B_ker u := by dsimp [B_ker]; ring
      have hcont : ContinuousOn
          (fun u : ℝ ↦ ‖(u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u‖) (Set.Ioi 1) :=
        continuous_norm.comp_continuousOn
          ((continuous_ofReal.continuousOn.cpow continuousOn_const
            fun (_ : ℝ) hu ↦ Complex.ofReal_mem_slitPlane.2 (zero_lt_one.trans hu)).mul
            ((continuousOn_rayKernel_Ici r).mono fun _ h ↦ (zero_lt_one.trans h).le))
      refine ((norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ hB_int
        ((ae_restrict_mem measurableSet_Ioi).mono hpw))).trans (le_abs_self M_ker)
      exact hB_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpw u hu)
    dsimp [rest, C_rest]
    rw [norm_mul]
    have h12 : ‖-(bernoulliFun 1 r : ℂ) / (2 * (s : ℂ)) +
          ∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayRem r u‖ ≤
        |bernoulliFun 1 r| + 1 :=
      (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have hsum_le : ‖-(bernoulliFun 1 r : ℂ) / (2 * (s : ℂ)) +
          (∫ u in Set.Ioc (0 : ℝ) 1, (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayRem r u) +
          (∫ u in Set.Ioi (1 : ℝ), (u : ℂ) ^ (2 * (s : ℂ) - 2) * rayKernel r u)‖ ≤
        |bernoulliFun 1 r| + 1 + |M_ker| :=
      (norm_add_le _ _).trans (add_le_add h12 ht3)
    exact mul_le_mul hgam.2 hsum_le (norm_nonneg _) (by norm_num)
  have hinv_atTop : Tendsto (fun s : ℝ ↦ (1 / 2 : ℝ) / (2 * s - 1) - C_rest)
      (𝓝[>] (1 / 2)) atTop := by
    have hsub : Tendsto (fun s : ℝ ↦ 2 * s - 1) (𝓝[>] (1 / 2)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun s : ℝ ↦ 2 * s - 1) (1 / 2) := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 1 / 2 < s)
        change 0 < 2 * s - 1; linarith
    have hpole_top : Tendsto (fun s : ℝ ↦ (1 / 2 : ℝ) / (2 * s - 1)) (𝓝[>] (1 / 2)) atTop := by
      have hdiv : (fun s : ℝ ↦ (1 / 2 : ℝ) / (2 * s - 1)) =
          fun s : ℝ ↦ (1 / 2 : ℝ) * (2 * s - 1)⁻¹ := by ext s; rw [div_eq_mul_inv]
      rw [hdiv]
      exact Tendsto.const_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp hsub)
    simpa [sub_eq_add_neg] using hpole_top.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hinv_atTop
  filter_upwards [self_mem_nhdsWithin, hgam_ev, hrest_ev] with s (hs : 1 / 2 < s) hgam hrest
  rw [hdecomp s]
  have htri : ‖(Complex.Gamma (2 * (s : ℂ)))⁻¹ / (2 * (s : ℂ) - 1)‖ ≤
      ‖(Complex.Gamma (2 * (s : ℂ)))⁻¹ / (2 * (s : ℂ) - 1) + rest s‖ + ‖rest s‖ := by
    have := norm_add_le
      ((Complex.Gamma (2 * (s : ℂ)))⁻¹ / (2 * (s : ℂ) - 1) + rest s) (-rest s)
    rwa [add_neg_cancel_right, norm_neg] at this
  have h2s1_pos : 0 < 2 * s - 1 := by linarith
  have hpole : (1 / 2 : ℝ) / (2 * s - 1) ≤
      ‖(Complex.Gamma (2 * (s : ℂ)))⁻¹ / (2 * (s : ℂ) - 1)‖ := by
    rw [norm_div, show 2 * (s : ℂ) - 1 = ((2 * s - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2s1_pos]
    exact div_le_div_of_nonneg_right hgam.1 h2s1_pos.le
  linarith

end Witnesses

end Shintani
