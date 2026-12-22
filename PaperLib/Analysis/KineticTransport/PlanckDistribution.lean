module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.MellinTransform.Asymptotics
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Planck Blackbody Distribution and Stefan--Boltzmann Integral Identities

This module defines the dimensionless Bose--Einstein spectral kernel
`x ↦ x ^ 3 / (Real.exp x - 1)`, the dimensional Planck blackbody radiance
`B(ν, T) = (2 h ν^3 / c^2) / (exp(h ν / (k T)) - 1)`, the radiation constant
`a_r = 8 π^5 k^4 / (15 h^3 c^3)`, and the dimensionless Planck function
`B̂(ν, T) = (15 / (4 π^5)) ν^3 / (exp(ν / T) - 1)`, together with their temperature
derivatives and exact Stefan--Boltzmann integral identities over `(0, ∞)`.

## Main declarations

- `KineticTransport.planckKernel`: `x ↦ x ^ 3 / (Real.exp x - 1)`.
- `KineticTransport.integral_planckKernel`:
  `∫ x in Set.Ioi (0 : ℝ), planckKernel x = Real.pi ^ 4 / 15`.
- `KineticTransport.planckDerivKernel`: `x ↦ x ^ 4 * exp x / (exp x - 1) ^ 2`.
- `KineticTransport.integral_planckDerivKernel`:
  `∫ x in Set.Ioi (0 : ℝ), planckDerivKernel x = 4 * Real.pi ^ 4 / 15`.
- `KineticTransport.radiationConstant`: `8 * π ^ 5 * k ^ 4 / (15 * h ^ 3 * c ^ 3)`.
- `KineticTransport.planckDistribution`, `KineticTransport.planckDistributionDerivT`:
  dimensional Planck radiance and its temperature derivative `∂_T B(ν, T)`.
- `KineticTransport.integral_four_pi_mul_planckDistribution`:
  `∫ ν in Ioi 0, 4 * π * planckDistribution h k c ν T = radiationConstant h k c * c * T ^ 4`.
- `KineticTransport.integral_four_pi_mul_planckDistributionDerivT`:
  `∫ ν in Ioi 0, 4 * π * planckDistributionDerivT h k c ν T = 4 * a_r * c * T ^ 3`.
- `KineticTransport.dimensionlessPlanck`, `KineticTransport.dimensionlessPlanckDerivT`:
  dimensionless Planck function and its temperature derivative satisfying
  `∫ ν in Ioi 0, 4 * π * dimensionlessPlanck ν T = T ^ 4` and
  `∫ ν in Ioi 0, 4 * π * dimensionlessPlanckDerivT ν T = 4 * T ^ 3`.

## References

* Xiaojiang Zhang, Peng Song, Yi Shi, Min Tang, *A fully asymptotic preserving decomposed
  multi-group method for the frequency-dependent radiative transfer equations*, arXiv:2211.16695
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace KineticTransport

open MeasureTheory Set Filter

/-! ### 1. Dimensionless Bose--Einstein kernel `x^3 / (e^x - 1)` -/

/-- The dimensionless Planck spectral kernel `x ↦ x ^ 3 / (Real.exp x - 1)`. -/
noncomputable def planckKernel (x : ℝ) : ℝ :=
  x ^ 3 / (Real.exp x - 1)

/-- Unfolding lemma for `planckKernel`. -/
theorem planckKernel_def (x : ℝ) : planckKernel x = x ^ 3 / (Real.exp x - 1) := by
  rw [planckKernel]

/-- `planckKernel 0 = 0`. -/
@[simp] theorem planckKernel_zero : planckKernel 0 = 0 := by
  simp [planckKernel_def]

/-- The Planck kernel is strictly positive for `x > 0`. -/
theorem planckKernel_pos {x : ℝ} (hx : 0 < x) : 0 < planckKernel x := by
  rw [planckKernel_def]
  exact div_pos (pow_pos hx 3) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx))

/-- The Planck kernel is nonnegative for `x ≥ 0`. -/
theorem planckKernel_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ planckKernel x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [planckKernel_def]
  · exact (planckKernel_pos hpos).le

/-- The Planck kernel is integrable on `(0, ∞)`. -/
theorem integrableOn_planckKernel : IntegrableOn planckKernel (Ioi (0 : ℝ)) := by
  have hm := MeasureTheory.hasMellin_exp_sub_one_inv (s := (4 : ℂ)) (by norm_num)
  have hconv : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ ((4 : ℂ) - 1) • ((Real.exp t : ℂ) - 1)⁻¹)
      (Ioi (0 : ℝ)) := hm.1
  have hre : IntegrableOn (fun t : ℝ ↦ ((t : ℂ) ^ ((4 : ℂ) - 1) • ((Real.exp t : ℂ) - 1)⁻¹).re)
      (Ioi (0 : ℝ)) := Complex.reCLM.integrable_comp hconv
  refine hre.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  have hcpow : (t : ℂ) ^ ((4 : ℂ) - 1) = ((t ^ 3 : ℝ) : ℂ) := by
    have h3 : (4 : ℂ) - 1 = ((3 : ℕ) : ℂ) := by norm_num
    rw [h3, Complex.cpow_natCast, Complex.ofReal_pow]
  rw [smul_eq_mul, hcpow, planckKernel_def]
  have hcast : ((t ^ 3 : ℝ) : ℂ) * ((Real.exp t : ℂ) - 1)⁻¹ =
      ((t ^ 3 / (Real.exp t - 1) : ℝ) : ℂ) := by
    push_cast; rw [div_eq_mul_inv]
  rw [hcast, Complex.ofReal_re]

/-- **Bose--Einstein fourth-moment integral**: `∫_0^∞ x^3 / (e^x - 1) dx = π^4 / 15`. -/
theorem integral_planckKernel :
    ∫ x in Ioi (0 : ℝ), planckKernel x = Real.pi ^ 4 / 15 := by
  have hm := MeasureTheory.hasMellin_exp_sub_one_inv (s := (4 : ℂ)) (by norm_num)
  have hval : mellin (fun t : ℝ ↦ ((Real.exp t : ℂ) - 1)⁻¹) 4 =
      Complex.Gamma 4 * riemannZeta 4 := hm.2
  have hG4 : Complex.Gamma (4 : ℂ) = (6 : ℂ) := by
    have : (4 : ℂ) = ((3 : ℕ) : ℂ) + 1 := by norm_num
    rw [this, Complex.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [hG4, riemannZeta_four] at hval
  have hcomplex : ∫ x in Ioi (0 : ℝ), ((planckKernel x : ℝ) : ℂ) =
      ((Real.pi ^ 4 / 15 : ℝ) : ℂ) := by
    have h1 : ∫ x in Ioi (0 : ℝ), ((planckKernel x : ℝ) : ℂ) =
        mellin (fun t : ℝ ↦ ((Real.exp t : ℂ) - 1)⁻¹) 4 := by
      rw [mellin]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have h3 : (4 : ℂ) - 1 = ((3 : ℕ) : ℂ) := by norm_num
      rw [smul_eq_mul, h3, Complex.cpow_natCast, planckKernel_def]
      push_cast
      rw [div_eq_mul_inv]
    rw [h1, hval]
    push_cast
    ring
  have hre := congr_arg Complex.re hcomplex
  rw [Complex.ofReal_re] at hre
  have hpull : (∫ x in Ioi (0 : ℝ), ((planckKernel x : ℝ) : ℂ)).re =
      ∫ x in Ioi (0 : ℝ), planckKernel x := by
    rw [← Complex.reCLM_apply]
    have hint : IntegrableOn (fun x : ℝ ↦ ((planckKernel x : ℝ) : ℂ)) (Ioi (0 : ℝ)) :=
      Complex.ofRealCLM.integrable_comp integrableOn_planckKernel
    simpa using (Complex.reCLM.integral_comp_comm hint).symm
  linarith

/-! ### 2. Derivative kernel `x^4 e^x / (e^x - 1)^2` and differentiation under the integral -/

/-- The temperature-derivative Planck kernel `x ↦ x ^ 4 * exp x / (exp x - 1) ^ 2`. -/
noncomputable def planckDerivKernel (x : ℝ) : ℝ :=
  x ^ 4 * Real.exp x / (Real.exp x - 1) ^ 2

/-- Unfolding lemma for `planckDerivKernel`. -/
theorem planckDerivKernel_def (x : ℝ) :
    planckDerivKernel x = x ^ 4 * Real.exp x / (Real.exp x - 1) ^ 2 := by
  rw [planckDerivKernel]

/-- `planckDerivKernel 0 = 0`. -/
@[simp] theorem planckDerivKernel_zero : planckDerivKernel 0 = 0 := by
  simp [planckDerivKernel_def]

/-- `planckDerivKernel x > 0` for `x > 0`. -/
theorem planckDerivKernel_pos {x : ℝ} (hx : 0 < x) : 0 < planckDerivKernel x := by
  rw [planckDerivKernel_def]
  exact div_pos (mul_pos (pow_pos hx 4) (Real.exp_pos x))
    (pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)) 2)

private lemma planckDerivKernel_le_exp {x : ℝ} (hx : 0 < x) :
    planckDerivKernel x ≤ 16384 * Real.exp (-(x / 2)) := by
  rw [planckDerivKernel_def]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hsub_pos : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  by_cases hx2 : x ≤ 2
  · have hhalf : x / 2 ≤ Real.exp (x / 2) - 1 := by linarith [Real.add_one_le_exp (x / 2)]
    have hfac : Real.exp x - 1 = (Real.exp (x / 2) - 1) * (Real.exp (x / 2) + 1) := by
      have hsq : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
        rw [← Real.exp_add]; ring_nf
      nlinarith
    have hlow : x / 2 * Real.exp (x / 2) ≤ Real.exp x - 1 := by
      rw [hfac]
      have h1 : 0 < Real.exp (x / 2) := Real.exp_pos _
      nlinarith
    have hlow_sq : x ^ 2 / 4 * Real.exp x ≤ (Real.exp x - 1) ^ 2 := by
      have hsq : Real.exp (x / 2) ^ 2 = Real.exp x := by
        rw [sq, ← Real.exp_add]; ring_nf
      have hnonneg : 0 ≤ x / 2 * Real.exp (x / 2) := by positivity
      have hmul := mul_self_le_mul_self hnonneg hlow
      nlinarith
    have hbound1 : x ^ 4 * Real.exp x / (Real.exp x - 1) ^ 2 ≤ 4 * x ^ 2 := by
      rw [div_le_iff₀ (pow_pos hsub_pos 2)]
      nlinarith [pow_nonneg hx.le 2]
    have hexp_ge : (1 : ℝ) / 3 ≤ Real.exp (-(x / 2)) := by
      have hle : Real.exp (x / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) (hle.trans he1)
    nlinarith
  · push Not at hx2
    have he2 : (2 : ℝ) ≤ Real.exp x := by
      have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
      linarith
    have hlow : Real.exp x / 2 ≤ Real.exp x - 1 := by linarith
    have hlow_sq : Real.exp x ^ 2 / 4 ≤ (Real.exp x - 1) ^ 2 := by
      have hmul := mul_self_le_mul_self (by positivity) hlow
      nlinarith
    have hbound1 : x ^ 4 * Real.exp x / (Real.exp x - 1) ^ 2 ≤ 4 * x ^ 4 * Real.exp (-x) := by
      rw [div_le_iff₀ (pow_pos hsub_pos 2)]
      have hprod : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
      have h4 : 4 * x ^ 4 * Real.exp (-x) * (Real.exp x ^ 2 / 4) = x ^ 4 * Real.exp x := by
        calc 4 * x ^ 4 * Real.exp (-x) * (Real.exp x ^ 2 / 4)
            = x ^ 4 * (Real.exp (-x) * Real.exp x) * Real.exp x := by ring
          _ = x ^ 4 * Real.exp x := by rw [hprod, mul_one]
      have hpos4 : 0 ≤ 4 * x ^ 4 * Real.exp (-x) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hlow_sq hpos4]
    have h8 : x / 8 ≤ Real.exp (x / 8) := by linarith [Real.add_one_le_exp (x / 8)]
    have hpow4 : (x / 8) ^ 4 ≤ Real.exp (x / 8) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h8 4
    have hexp_half : Real.exp (x / 8) ^ 4 = Real.exp (x / 2) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [hexp_half] at hpow4
    have hx4 : x ^ 4 ≤ 4096 * Real.exp (x / 2) := by nlinarith
    have hsplit : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-(x / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcancel : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have hbound2 : 4 * x ^ 4 * Real.exp (-x) ≤ 16384 * Real.exp (-(x / 2)) := by
      have h1 : 4 * x ^ 4 * Real.exp (-x) ≤
          4 * (4096 * Real.exp (x / 2)) * Real.exp (-x) := by
        have : 0 ≤ 4 * Real.exp (-x) := by positivity
        nlinarith
      calc 4 * x ^ 4 * Real.exp (-x)
          ≤ 4 * (4096 * Real.exp (x / 2)) * Real.exp (-x) := h1
        _ = 16384 * (Real.exp (x / 2) * Real.exp (-(x / 2))) * Real.exp (-(x / 2)) := by
            rw [hsplit]; ring
        _ = 16384 * Real.exp (-(x / 2)) := by rw [hcancel, mul_one]
    exact hbound1.trans hbound2

/-- `planckDerivKernel` is integrable on `(0, ∞)`. -/
theorem integrableOn_planckDerivKernel : IntegrableOn planckDerivKernel (Ioi (0 : ℝ)) := by
  have hdom : IntegrableOn (fun x : ℝ ↦ 16384 * Real.exp (-(1 / 2 : ℝ) * x)) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul 16384
  have hmeas : AEStronglyMeasurable planckDerivKernel (volume.restrict (Ioi (0 : ℝ))) := by
    have heq : planckDerivKernel = fun x ↦ x ^ 4 * Real.exp x / (Real.exp x - 1) ^ 2 :=
      funext planckDerivKernel_def
    rw [heq]
    exact (((continuous_pow 4).mul Real.continuous_exp).measurable.div
      (((Real.continuous_exp.sub continuous_const).pow 2).measurable)).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (planckDerivKernel_pos hx).le]
  have h1 := planckDerivKernel_le_exp hx
  have harg : -(x / 2) = -(1 / 2 : ℝ) * x := by ring
  rwa [harg] at h1

private lemma integral_planckKernel_rescaled {T : ℝ} (hT : 0 < T) :
    ∫ ν in Ioi (0 : ℝ), ν ^ 3 / (Real.exp (ν / T) - 1) = T ^ 4 * (Real.pi ^ 4 / 15) := by
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun ν : ℝ ↦ ν ^ 3 / (Real.exp (ν / T) - 1)) 0 hT
  rw [mul_zero, smul_eq_mul] at hcomp
  have hsub : ∫ ν in Ioi (0 : ℝ), ν ^ 3 / (Real.exp (ν / T) - 1) =
      T * ∫ x in Ioi (0 : ℝ), (T * x) ^ 3 / (Real.exp ((T * x) / T) - 1) := by
    rw [hcomp, mul_inv_cancel_left₀ hT.ne']
  rw [hsub]
  have heq : ∀ x : ℝ, (T * x) ^ 3 / (Real.exp ((T * x) / T) - 1) =
      T ^ 3 * planckKernel x := fun x ↦ by
    rw [planckKernel_def, mul_div_cancel_left₀ x hT.ne']
    ring
  simp_rw [heq, integral_const_mul, integral_planckKernel]
  ring

private lemma hasDerivAt_rescaled_planck {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    HasDerivAt (fun s : ℝ ↦ ν ^ 3 / (Real.exp (ν / s) - 1))
      (ν ^ 4 * Real.exp (ν / T) / (T ^ 2 * (Real.exp (ν / T) - 1) ^ 2)) T := by
  have hT0 : T ≠ 0 := hT.ne'
  have hexp : Real.exp (ν / T) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hν hT))).ne'
  have hu : HasDerivAt (fun s : ℝ ↦ ν / s) (-(ν / T ^ 2)) T := by
    simpa [div_eq_mul_inv, neg_mul] using (hasDerivAt_inv hT0).const_mul ν
  have hden : HasDerivAt (fun s : ℝ ↦ Real.exp (ν / s) - 1)
      (Real.exp (ν / T) * -(ν / T ^ 2)) T :=
    ((Real.hasDerivAt_exp (ν / T)).comp T hu).sub_const 1
  have hq := (hasDerivAt_const T (ν ^ 3)).div hden hexp
  convert hq using 1
  field_simp [hT0, hexp]
  ring

private lemma integral_rescaled_planckDeriv {T : ℝ} (hT : 0 < T) :
    ∫ ν in Ioi (0 : ℝ), ν ^ 4 * Real.exp (ν / T) / (T ^ 2 * (Real.exp (ν / T) - 1) ^ 2) =
      4 * T ^ 3 * (Real.pi ^ 4 / 15) := by
  let F : ℝ → ℝ → ℝ := fun s ν ↦ ν ^ 3 / (Real.exp (ν / s) - 1)
  let F' : ℝ → ℝ → ℝ := fun s ν ↦ ν ^ 4 * Real.exp (ν / s) / (s ^ 2 * (Real.exp (ν / s) - 1) ^ 2)
  let bound : ℝ → ℝ := fun ν ↦ 65536 * T ^ 2 * Real.exp (-(1 / (4 * T)) * ν)
  have hball : Metric.ball T (T / 2) ∈ nhds T := Metric.ball_mem_nhds T (half_pos hT)
  have h_s_pos : ∀ s ∈ Metric.ball T (T / 2), T / 2 < s ∧ s < 3 * T / 2 := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    constructor <;> linarith
  have hF_meas : ∀ᶠ s in nhds T,
      AEStronglyMeasurable (F s) (volume.restrict (Ioi (0 : ℝ))) := by
    filter_upwards [hball] with s _
    exact (((continuous_pow 3).measurable).div
      (((Real.continuous_exp.comp (continuous_id.div_const s)).sub continuous_const).measurable)
      ).aestronglyMeasurable
  have hF_int : Integrable (F T) (volume.restrict (Ioi (0 : ℝ))) := by
    have hcomp : IntegrableOn (fun x : ℝ ↦ planckKernel (T⁻¹ * x)) (Ioi (0 : ℝ)) := by
      have h := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        planckKernel 0 (inv_pos.mpr hT)).mpr (by simpa using integrableOn_planckKernel)
      exact h
    have h1 : IntegrableOn (fun ν : ℝ ↦ T ^ 3 * planckKernel (T⁻¹ * ν)) (Ioi (0 : ℝ)) :=
      hcomp.const_mul (T ^ 3)
    refine IntegrableOn.congr_fun h1 (fun ν _ ↦ ?_) measurableSet_Ioi
    dsimp only [F]
    rw [planckKernel_def, ← div_eq_inv_mul]
    field_simp [hT.ne']
  have hF'_meas : AEStronglyMeasurable (F' T) (volume.restrict (Ioi (0 : ℝ))) :=
    ((((continuous_pow 4).mul (Real.continuous_exp.comp (continuous_id.div_const T))).measurable
      ).div ((continuous_const.mul
        (((Real.continuous_exp.comp (continuous_id.div_const T)).sub continuous_const).pow 2)
        ).measurable)).aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
    (integrableOn_exp_mul_Ioi (by
      have : 0 < 1 / (4 * T) := by positivity
      linarith) 0).const_mul (65536 * T ^ 2)
  have hbound : ∀ᵐ ν ∂(volume.restrict (Ioi (0 : ℝ))), ∀ s ∈ Metric.ball T (T / 2),
      ‖F' s ν‖ ≤ bound ν := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν s hs
    have ⟨hs_lo, hs_hi⟩ := h_s_pos s hs
    have hs_pos : 0 < s := by linarith
    have hu_pos : 0 < ν / s := div_pos hν hs_pos
    have hF'_eq : F' s ν = s ^ 2 * planckDerivKernel (ν / s) := by
      dsimp only [F']
      rw [planckDerivKernel_def]
      field_simp [hs_pos.ne']
    rw [hF'_eq, Real.norm_of_nonneg (mul_nonneg (sq_nonneg s) (planckDerivKernel_pos hu_pos).le)]
    have h1 := planckDerivKernel_le_exp hu_pos
    have h2 : s ^ 2 ≤ 4 * T ^ 2 := by nlinarith
    have h3 : Real.exp (-(ν / s / 2)) ≤ Real.exp (-(1 / (4 * T)) * ν) := by
      apply Real.exp_le_exp.mpr
      have hdiv : ν / (2 * T) ≤ ν / s :=
        div_le_div_of_nonneg_left hν.le hs_pos (by linarith)
      have h4 : 1 / (4 * T) * ν = ν / (2 * T) / 2 := by ring
      linarith
    calc s ^ 2 * planckDerivKernel (ν / s)
        ≤ (4 * T ^ 2) * (16384 * Real.exp (-(ν / s / 2))) :=
          mul_le_mul h2 h1 (planckDerivKernel_pos hu_pos).le (by positivity)
      _ ≤ (4 * T ^ 2) * (16384 * Real.exp (-(1 / (4 * T)) * ν)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by positivity)
      _ = bound ν := by dsimp only [bound]; ring
  have hderiv : ∀ᵐ ν ∂(volume.restrict (Ioi (0 : ℝ))), ∀ s ∈ Metric.ball T (T / 2),
      HasDerivAt (fun s' ↦ F s' ν) (F' s ν) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν s hs
    have hs_pos : 0 < s := by linarith [(h_s_pos s hs).1]
    exact hasDerivAt_rescaled_planck hν hs_pos
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas hF_int
    hF'_meas hbound hbound_int hderiv).2
  have hev : (fun s ↦ s ^ 4 * (Real.pi ^ 4 / 15)) =ᶠ[nhds T]
      fun s ↦ ∫ ν in Ioi (0 : ℝ), F s ν := by
    filter_upwards [hball] with s hs
    have hs_pos : 0 < s := by linarith [(h_s_pos s hs).1]
    exact (integral_planckKernel_rescaled hs_pos).symm
  have hderiv_rhs : HasDerivAt (fun s : ℝ ↦ s ^ 4 * (Real.pi ^ 4 / 15))
      (4 * T ^ 3 * (Real.pi ^ 4 / 15)) T := by
    simpa [mul_comm] using (hasDerivAt_pow 4 T).mul_const (Real.pi ^ 4 / 15)
  exact (hmain.congr_of_eventuallyEq hev).unique hderiv_rhs

/-- **Bose--Einstein derivative moment integral**:
`∫_0^∞ x^4 e^x / (e^x - 1)^2 dx = 4 π^4 / 15`. -/
theorem integral_planckDerivKernel :
    ∫ x in Ioi (0 : ℝ), planckDerivKernel x = 4 * Real.pi ^ 4 / 15 := by
  have h := integral_rescaled_planckDeriv one_pos
  have heq : (fun x : ℝ ↦ x ^ 4 * Real.exp (x / 1) / (1 ^ 2 * (Real.exp (x / 1) - 1) ^ 2)) =
      planckDerivKernel := by
    funext x; rw [planckDerivKernel_def]; simp
  rw [heq] at h
  linarith

/-! ### 3. Dimensional Planck blackbody radiance and Stefan--Boltzmann law -/

/-- The radiation constant `a_r = 8 π^5 k^4 / (15 h^3 c^3)`. -/
noncomputable def radiationConstant (h k c : ℝ) : ℝ :=
  8 * Real.pi ^ 5 * k ^ 4 / (15 * h ^ 3 * c ^ 3)

/-- Unfolding lemma for `radiationConstant`. -/
theorem radiationConstant_def (h k c : ℝ) :
    radiationConstant h k c = 8 * Real.pi ^ 5 * k ^ 4 / (15 * h ^ 3 * c ^ 3) := by
  rw [radiationConstant]

/-- `radiationConstant h k c > 0` for positive physical constants `h, k, c > 0`. -/
theorem radiationConstant_pos {h k c : ℝ} (hh : 0 < h) (hk : 0 < k) (hc : 0 < c) :
    0 < radiationConstant h k c := by
  rw [radiationConstant_def]; positivity

/-- Dimensional Planck blackbody distribution
`B(ν, T) = (2 h ν^3 / c^2) / (exp(h ν / (k T)) - 1)`. -/
noncomputable def planckDistribution (h k c ν T : ℝ) : ℝ :=
  2 * h * ν ^ 3 / c ^ 2 / (Real.exp (h * ν / (k * T)) - 1)

/-- Unfolding lemma for `planckDistribution`. -/
theorem planckDistribution_def (h k c ν T : ℝ) :
    planckDistribution h k c ν T =
      2 * h * ν ^ 3 / c ^ 2 / (Real.exp (h * ν / (k * T)) - 1) := by
  rw [planckDistribution]

/-- Temperature partial derivative of the dimensional Planck distribution:
`∂_T B(ν, T) = 2 h^2 ν^4 exp(h ν / (k T)) / (c^2 k T^2 (exp(h ν / (k T)) - 1)^2)`. -/
noncomputable def planckDistributionDerivT (h k c ν T : ℝ) : ℝ :=
  2 * h ^ 2 * ν ^ 4 * Real.exp (h * ν / (k * T)) /
    (c ^ 2 * k * T ^ 2 * (Real.exp (h * ν / (k * T)) - 1) ^ 2)

/-- Unfolding lemma for `planckDistributionDerivT`. -/
theorem planckDistributionDerivT_def (h k c ν T : ℝ) :
    planckDistributionDerivT h k c ν T =
      2 * h ^ 2 * ν ^ 4 * Real.exp (h * ν / (k * T)) /
        (c ^ 2 * k * T ^ 2 * (Real.exp (h * ν / (k * T)) - 1) ^ 2) := by
  rw [planckDistributionDerivT]

/-- `planckDistribution h k c ν T > 0` for `h, k, c, ν, T > 0`. -/
theorem planckDistribution_pos {h k c ν T : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hc : 0 < c) (hν : 0 < ν) (hT : 0 < T) :
    0 < planckDistribution h k c ν T := by
  rw [planckDistribution_def]
  exact div_pos (by positivity) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))

/-- `planckDistributionDerivT h k c ν T > 0` for `h, k, c, ν, T > 0`. -/
theorem planckDistributionDerivT_pos {h k c ν T : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hc : 0 < c) (hν : 0 < ν) (hT : 0 < T) :
    0 < planckDistributionDerivT h k c ν T := by
  rw [planckDistributionDerivT_def]
  have hsub : 0 < Real.exp (h * ν / (k * T)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  positivity

/-- Exact temperature derivative of `T ↦ planckDistribution h k c ν T`. -/
theorem hasDerivAt_planckDistribution_temp {h k c ν T : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hc : 0 < c) (hν : 0 < ν) (hT : 0 < T) :
    HasDerivAt (fun s : ℝ ↦ planckDistribution h k c ν s)
      (planckDistributionDerivT h k c ν T) T := by
  have heq : (fun s : ℝ ↦ planckDistribution h k c ν s) =
      fun s ↦ (2 * h / c ^ 2) * (ν ^ 3 / (Real.exp ((h * ν / k) / s) - 1)) := by
    funext s; rw [planckDistribution_def]
    have harg : h * ν / (k * s) = h * ν / k / s := by rw [div_div]
    rw [harg]; ring
  rw [heq]
  have hu : HasDerivAt (fun s : ℝ ↦ (h * ν / k) / s) (-(h * ν / k / T ^ 2)) T := by
    simpa [div_eq_mul_inv, neg_mul] using (hasDerivAt_inv hT.ne').const_mul (h * ν / k)
  have hden : HasDerivAt (fun s : ℝ ↦ Real.exp ((h * ν / k) / s) - 1)
      (Real.exp ((h * ν / k) / T) * -(h * ν / k / T ^ 2)) T :=
    ((Real.hasDerivAt_exp _).comp T hu).sub_const 1
  have hexp : Real.exp ((h * ν / k) / T) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))).ne'
  have hq := ((hasDerivAt_const T (ν ^ 3)).div hden hexp).const_mul (2 * h / c ^ 2)
  convert hq using 1
  rw [planckDistributionDerivT_def]
  have harg : h * ν / (k * T) = h * ν / k / T := by rw [div_div]
  rw [harg]
  field_simp [hh.ne', hk.ne', hc.ne', hT.ne', hexp]
  ring

/-- `T ↦ planckDistribution h k c ν T` is strictly increasing on `(0, ∞)`. -/
theorem planckDistribution_strictMono_temp {h k c ν : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hc : 0 < c) (hν : 0 < ν) :
    StrictMonoOn (fun T : ℝ ↦ planckDistribution h k c ν T) (Ioi (0 : ℝ)) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  dsimp only
  rw [planckDistribution_def, planckDistribution_def]
  have hnum : 0 < 2 * h * ν ^ 3 / c ^ 2 := by positivity
  have hexp_lt : Real.exp (h * ν / (k * T₂)) < Real.exp (h * ν / (k * T₁)) := by
    apply Real.exp_lt_exp.mpr
    exact div_lt_div_of_pos_left (mul_pos hh hν) (mul_pos hk hT₁) (mul_lt_mul_of_pos_left hlt hk)
  have hd2 : 0 < Real.exp (h * ν / (k * T₂)) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (mul_pos hh hν) (mul_pos hk hT₂)))
  exact div_lt_div_of_pos_left hnum hd2 (by linarith)

/-- **Stefan--Boltzmann law (dimensional Planck integral)**:
`∫_0^∞ 4 π B(ν, T) dν = a_r c T^4` for all `h, k, c, T > 0`. -/
theorem integral_four_pi_mul_planckDistribution {h k c T : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hc : 0 < c) (hT : 0 < T) :
    ∫ ν in Ioi (0 : ℝ), 4 * Real.pi * planckDistribution h k c ν T =
      radiationConstant h k c * c * T ^ 4 := by
  let s : ℝ := k * T / h
  have hs : 0 < s := by positivity
  have heq : ∀ ν : ℝ, 4 * Real.pi * planckDistribution h k c ν T =
      (8 * Real.pi * h / c ^ 2) * (ν ^ 3 / (Real.exp (ν / s) - 1)) := fun ν ↦ by
    rw [planckDistribution_def]
    have harg : h * ν / (k * T) = ν / s := by
      dsimp only [s]; field_simp [hh.ne', hk.ne', hT.ne']
    rw [harg]; ring
  simp_rw [heq, integral_const_mul, integral_planckKernel_rescaled hs]
  rw [radiationConstant_def]
  dsimp only [s]
  field_simp [hh.ne', hk.ne', hc.ne', hT.ne']

/-- **Stefan--Boltzmann temperature-derivative integral**:
`∫_0^∞ 4 π ∂_T B(ν, T) dν = 4 a_r c T^3` for all `h, k, c, T > 0`. -/
theorem integral_four_pi_mul_planckDistributionDerivT {h k c T : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hc : 0 < c) (hT : 0 < T) :
    ∫ ν in Ioi (0 : ℝ), 4 * Real.pi * planckDistributionDerivT h k c ν T =
      4 * radiationConstant h k c * c * T ^ 3 := by
  let s : ℝ := k * T / h
  have hs : 0 < s := by positivity
  have heq : ∀ ν : ℝ, 4 * Real.pi * planckDistributionDerivT h k c ν T =
      (8 * Real.pi * k / c ^ 2) *
        (ν ^ 4 * Real.exp (ν / s) / (s ^ 2 * (Real.exp (ν / s) - 1) ^ 2)) := fun ν ↦ by
    rw [planckDistributionDerivT_def]
    have harg : h * ν / (k * T) = ν / s := by
      dsimp only [s]; field_simp [hh.ne', hk.ne', hT.ne']
    rw [harg]
    dsimp only [s]
    field_simp [hh.ne', hk.ne', hc.ne', hT.ne']
    ring
  simp_rw [heq, integral_const_mul, integral_rescaled_planckDeriv hs]
  rw [radiationConstant_def]
  dsimp only [s]
  field_simp [hh.ne', hk.ne', hc.ne', hT.ne']

/-! ### 4. Dimensionless Planck function `B̂(ν, T)` -/

/-- The dimensionless Planck distribution `B̂(ν, T) = (15 / (4 π^5)) ν^3 / (exp(ν / T) - 1)`,
normalized so that `∫_0^∞ 4 π B̂(ν, T) dν = T^4`. -/
noncomputable def dimensionlessPlanck (ν T : ℝ) : ℝ :=
  15 / (4 * Real.pi ^ 5) * (ν ^ 3 / (Real.exp (ν / T) - 1))

/-- Unfolding lemma for `dimensionlessPlanck`. -/
theorem dimensionlessPlanck_def (ν T : ℝ) :
    dimensionlessPlanck ν T = 15 / (4 * Real.pi ^ 5) * (ν ^ 3 / (Real.exp (ν / T) - 1)) := by
  rw [dimensionlessPlanck]

/-- `dimensionlessPlanck 0 T = 0`. -/
@[simp] theorem dimensionlessPlanck_zero_freq (T : ℝ) : dimensionlessPlanck 0 T = 0 := by
  simp [dimensionlessPlanck_def]

/-- Temperature derivative of the dimensionless Planck distribution:
`∂_T B̂(ν, T) = (15 / (4 π^5)) ν^4 exp(ν / T) / (T^2 (exp(ν / T) - 1)^2)`. -/
noncomputable def dimensionlessPlanckDerivT (ν T : ℝ) : ℝ :=
  15 / (4 * Real.pi ^ 5) * (ν ^ 4 * Real.exp (ν / T) / (T ^ 2 * (Real.exp (ν / T) - 1) ^ 2))

/-- Unfolding lemma for `dimensionlessPlanckDerivT`. -/
theorem dimensionlessPlanckDerivT_def (ν T : ℝ) :
    dimensionlessPlanckDerivT ν T =
      15 / (4 * Real.pi ^ 5) *
        (ν ^ 4 * Real.exp (ν / T) / (T ^ 2 * (Real.exp (ν / T) - 1) ^ 2)) := by
  rw [dimensionlessPlanckDerivT]

/-- `dimensionlessPlanckDerivT 0 T = 0`. -/
@[simp] theorem dimensionlessPlanckDerivT_zero_freq (T : ℝ) :
    dimensionlessPlanckDerivT 0 T = 0 := by
  simp [dimensionlessPlanckDerivT_def]

/-- `dimensionlessPlanck ν T > 0` for `ν, T > 0`. -/
theorem dimensionlessPlanck_pos {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    0 < dimensionlessPlanck ν T := by
  rw [dimensionlessPlanck_def]
  have hsub : 0 < Real.exp (ν / T) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hν hT))
  positivity

/-- `dimensionlessPlanckDerivT ν T > 0` for `ν, T > 0`. -/
theorem dimensionlessPlanckDerivT_pos {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    0 < dimensionlessPlanckDerivT ν T := by
  rw [dimensionlessPlanckDerivT_def]
  have hsub : 0 < Real.exp (ν / T) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hν hT))
  positivity

/-- Exact temperature derivative of `T ↦ dimensionlessPlanck ν T`. -/
theorem hasDerivAt_dimensionlessPlanck_temp {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) :
    HasDerivAt (fun s : ℝ ↦ dimensionlessPlanck ν s) (dimensionlessPlanckDerivT ν T) T := by
  have heq : (fun s : ℝ ↦ dimensionlessPlanck ν s) =
      fun s ↦ 15 / (4 * Real.pi ^ 5) * (ν ^ 3 / (Real.exp (ν / s) - 1)) :=
    funext fun s ↦ dimensionlessPlanck_def ν s
  rw [heq, dimensionlessPlanckDerivT_def]
  exact (hasDerivAt_rescaled_planck hν hT).const_mul (15 / (4 * Real.pi ^ 5))

/-- `T ↦ dimensionlessPlanck ν T` is strictly increasing on `(0, ∞)`. -/
theorem dimensionlessPlanck_strictMono_temp {ν : ℝ} (hν : 0 < ν) :
    StrictMonoOn (fun T : ℝ ↦ dimensionlessPlanck ν T) (Ioi (0 : ℝ)) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  dsimp only
  rw [dimensionlessPlanck_def, dimensionlessPlanck_def]
  have hexp_lt : Real.exp (ν / T₂) < Real.exp (ν / T₁) :=
    Real.exp_lt_exp.mpr (div_lt_div_of_pos_left hν hT₁ hlt)
  have hd2 : 0 < Real.exp (ν / T₂) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hν hT₂))
  exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left (pow_pos hν 3) hd2 (by linarith))
    (by positivity)

/-- `ν ↦ dimensionlessPlanck ν T` is integrable on `(0, ∞)` for `T > 0`. -/
theorem integrableOn_dimensionlessPlanck {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun ν : ℝ ↦ dimensionlessPlanck ν T) (Ioi (0 : ℝ)) := by
  have hcomp : IntegrableOn (fun x : ℝ ↦ planckKernel (T⁻¹ * x)) (Ioi (0 : ℝ)) :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      planckKernel 0 (inv_pos.mpr hT)).mpr (by simpa using integrableOn_planckKernel)
  have h1 : IntegrableOn (fun ν : ℝ ↦ (15 / (4 * Real.pi ^ 5) * T ^ 3) * planckKernel (T⁻¹ * ν))
      (Ioi (0 : ℝ)) := hcomp.const_mul (15 / (4 * Real.pi ^ 5) * T ^ 3)
  refine IntegrableOn.congr_fun h1 (fun ν _ ↦ ?_) measurableSet_Ioi
  rw [dimensionlessPlanck_def, planckKernel_def, ← div_eq_inv_mul]
  field_simp [hT.ne']

/-- `ν ↦ dimensionlessPlanckDerivT ν T` is integrable on `(0, ∞)` for `T > 0`. -/
theorem integrableOn_dimensionlessPlanckDerivT {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun ν : ℝ ↦ dimensionlessPlanckDerivT ν T) (Ioi (0 : ℝ)) := by
  have hcomp : IntegrableOn (fun x : ℝ ↦ planckDerivKernel (T⁻¹ * x)) (Ioi (0 : ℝ)) :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      planckDerivKernel 0 (inv_pos.mpr hT)).mpr (by simpa using integrableOn_planckDerivKernel)
  have h1 : IntegrableOn (fun ν : ℝ ↦
      (15 / (4 * Real.pi ^ 5) * T ^ 2) * planckDerivKernel (T⁻¹ * ν)) (Ioi (0 : ℝ)) :=
    hcomp.const_mul (15 / (4 * Real.pi ^ 5) * T ^ 2)
  refine IntegrableOn.congr_fun h1 (fun ν _ ↦ ?_) measurableSet_Ioi
  rw [dimensionlessPlanckDerivT_def, planckDerivKernel_def, ← div_eq_inv_mul]
  field_simp [hT.ne']

/-- **Dimensionless Stefan--Boltzmann identity**: `∫_0^∞ 4 π B̂(ν, T) dν = T^4` for `T > 0`. -/
theorem integral_four_pi_mul_dimensionlessPlanck {T : ℝ} (hT : 0 < T) :
    ∫ ν in Ioi (0 : ℝ), 4 * Real.pi * dimensionlessPlanck ν T = T ^ 4 := by
  have heq : ∀ ν : ℝ, 4 * Real.pi * dimensionlessPlanck ν T =
      (15 / Real.pi ^ 4) * (ν ^ 3 / (Real.exp (ν / T) - 1)) := fun ν ↦ by
    rw [dimensionlessPlanck_def]
    field_simp [Real.pi_ne_zero]
  simp_rw [heq, integral_const_mul, integral_planckKernel_rescaled hT]
  field_simp [Real.pi_ne_zero]

/-- **Dimensionless Stefan--Boltzmann derivative identity**:
`∫_0^∞ 4 π ∂_T B̂(ν, T) dν = 4 T^3` for `T > 0`. -/
theorem integral_four_pi_mul_dimensionlessPlanckDerivT {T : ℝ} (hT : 0 < T) :
    ∫ ν in Ioi (0 : ℝ), 4 * Real.pi * dimensionlessPlanckDerivT ν T = 4 * T ^ 3 := by
  have heq : ∀ ν : ℝ, 4 * Real.pi * dimensionlessPlanckDerivT ν T =
      (15 / Real.pi ^ 4) *
        (ν ^ 4 * Real.exp (ν / T) / (T ^ 2 * (Real.exp (ν / T) - 1) ^ 2)) := fun ν ↦ by
    rw [dimensionlessPlanckDerivT_def]
    field_simp [Real.pi_ne_zero]
  simp_rw [heq, integral_const_mul, integral_rescaled_planckDeriv hT]
  field_simp [Real.pi_ne_zero]

/-- Exact nondimensionalization relation connecting dimensional `planckDistribution` and
`dimensionlessPlanck`. -/
theorem planckDistribution_eq_scale_mul_dimensionlessPlanck {h k c T_inf ν_hat T_hat : ℝ}
    (hh : 0 < h) (hk : 0 < k) (hc : 0 < c) (hT : 0 < T_inf) :
    planckDistribution h k c (ν_hat * (k * T_inf / h)) (T_hat * T_inf) =
      dimensionlessPlanck ν_hat T_hat * (radiationConstant h k c * c * h * T_inf ^ 3 / k) := by
  rw [planckDistribution_def, dimensionlessPlanck_def, radiationConstant_def]
  have harg : h * (ν_hat * (k * T_inf / h)) / (k * (T_hat * T_inf)) = ν_hat / T_hat := by
    field_simp [hh.ne', hk.ne', hT.ne']
  rw [harg]
  field_simp [hh.ne', hk.ne', hc.ne', Real.pi_ne_zero]
  ring

end KineticTransport

end
