module

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
import PaperLib.Analysis.LaplaceTransform.DampedTrigonometric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kapteyn and Bailey Convolution Integrals and Bessel Laplace Transforms

Classical identities for Bessel functions of the first kind:
1. Kapteyn's integral `∫ τ in 0..t, J₁(τ) sin(t - τ) dτ = sin t - t J₀(t)` and Bailey's integrals
   `∫ τ in 0..t, J₃(τ) sin(t - τ) dτ` in terms of `J₀`, `J₁`, and `J₂`.
2. Real Laplace transforms of `J₀`, `J₁`, and `t ↦ ∫ τ in 0..t, J₁(τ) sin(t - τ)`.

## References

* Alex V. Plyukhin, *Nonergodic Brownian oscillator: High-frequency response*, arXiv:2304.07371
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace Real

private lemma continuous_besselJ0 : Continuous (besselJ 0) := by
  simpa using continuous_besselJ_int 0

private lemma abs_besselJ0_le (x : ℝ) : |besselJ 0 x| ≤ 1 := by
  simpa using abs_besselJ_int_le_one 0 x

private lemma continuous_exp_neg_mul (u : ℝ) : Continuous (fun t : ℝ ↦ exp (-u * t)) :=
  continuous_exp.comp ((continuous_const (y := -u)).mul continuous_id)

private lemma hasDerivAt_besselJ0 (x : ℝ) : HasDerivAt (besselJ 0) (-besselJ 1 x) x := by
  have h := Real.hasDerivAt_besselJ_int 0 x; have hneg := Real.besselJ_neg_int 1 x
  simp only [Int.cast_zero, zero_sub, zero_add, Int.cast_one, Int.cast_neg] at h hneg
  convert h using 1; rw [hneg]; ring

private lemma hasDerivAt_besselJ1 (x : ℝ) :
    HasDerivAt (besselJ 1) ((besselJ 0 x - besselJ 2 x) / 2) x := by
  have h := Real.hasDerivAt_besselJ_int 1 x; norm_num at h; exact h

private lemma hasDerivAt_besselJ2 (x : ℝ) :
    HasDerivAt (besselJ 2) ((besselJ 1 x - besselJ 3 x) / 2) x := by
  have h := Real.hasDerivAt_besselJ_int 2 x; norm_num at h; exact h

private lemma hasDerivAt_id_mul_besselJ1 (x : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ τ * besselJ 1 τ) (x * besselJ 0 x) x := by
  have hrec := Real.two_mul_self_mul_besselJ 1 x; norm_num at hrec
  have hd : HasDerivAt (fun τ : ℝ ↦ τ * besselJ 1 τ)
      (1 * besselJ 1 x + x * ((besselJ 0 x - besselJ 2 x) / 2)) x :=
    (hasDerivAt_id x).mul (hasDerivAt_besselJ1 x)
  convert hd using 1; linarith

private lemma hasDerivAt_sin_sub (t τ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ sin (t - x)) (-cos (t - τ)) τ := by
  simpa [Function.comp_def] using
    (hasDerivAt_sin (t - τ)).comp τ ((hasDerivAt_const τ t).sub (hasDerivAt_id τ))

private lemma hasDerivAt_cos_sub (t τ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ cos (t - x)) (sin (t - τ)) τ := by
  simpa [Function.comp_def] using
    (hasDerivAt_cos (t - τ)).comp τ ((hasDerivAt_const τ t).sub (hasDerivAt_id τ))

private lemma intervalIntegrable_besselJ_nat_mul_sin (n : ℕ) (t : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ besselJ n τ * sin (t - τ)) volume 0 t := by
  have hc : Continuous (fun τ : ℝ ↦ besselJ (n : ℤ) τ * sin (t - τ)) :=
    (continuous_besselJ_int n).mul
      (continuous_sin.comp ((continuous_const (y := t)).sub continuous_id))
  simpa using hc.intervalIntegrable 0 t

/-- Kapteyn's convolution integral for `besselJ 1` and `sin`. -/
theorem integral_besselJ_one_mul_sin (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, besselJ 1 τ * sin (t - τ) = sin t - t * besselJ 0 t := by
  let F : ℝ → ℝ := fun τ ↦
    (-besselJ 0 τ + τ * besselJ 1 τ) * sin (t - τ) - τ * besselJ 0 τ * cos (t - τ)
  have hF : ∀ τ : ℝ, HasDerivAt F (besselJ 1 τ * sin (t - τ)) τ := by
    intro τ
    have hA : HasDerivAt (fun x : ℝ ↦ -besselJ 0 x + x * besselJ 1 x)
        (besselJ 1 τ + τ * besselJ 0 τ) τ := by
      convert (hasDerivAt_besselJ0 τ).neg.add (hasDerivAt_id_mul_besselJ1 τ) using 1; ring
    have hB : HasDerivAt (fun x : ℝ ↦ x * besselJ 0 x) (besselJ 0 τ - τ * besselJ 1 τ) τ := by
      have h0 : HasDerivAt (fun x : ℝ ↦ x * besselJ 0 x)
          (1 * besselJ 0 τ + τ * -besselJ 1 τ) τ := (hasDerivAt_id τ).mul (hasDerivAt_besselJ0 τ)
      convert h0 using 1; ring
    convert (hA.mul (hasDerivAt_sin_sub t τ)).sub (hB.mul (hasDerivAt_cos_sub t τ)) using 1; ring
  have hint : IntervalIntegrable (fun τ : ℝ ↦ besselJ 1 τ * sin (t - τ)) volume 0 t := by
    simpa using intervalIntegrable_besselJ_nat_mul_sin 1 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hF τ) hint]
  dsimp only [F]; simp; ring

/-- Bailey's convolution integral for `besselJ 3` and `sin`, expressed in terms of `besselJ 0`
and `besselJ 1`. -/
theorem integral_besselJ_three_mul_sin (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, besselJ 3 τ * sin (t - τ) =
      t * besselJ 0 t + 4 * besselJ 1 t - 3 * sin t := by
  let H : ℝ → ℝ := fun τ ↦
    (-2 * besselJ 2 τ) * sin (t - τ) + (2 * besselJ 0 τ) * sin (t - τ) +
      (4 * besselJ 1 τ) * cos (t - τ)
  have hH : ∀ τ : ℝ, HasDerivAt H ((besselJ 3 τ + besselJ 1 τ) * sin (t - τ)) τ := by
    intro τ
    have h1 := ((hasDerivAt_besselJ2 τ).const_mul (-2)).mul (hasDerivAt_sin_sub t τ)
    have h2 := ((hasDerivAt_besselJ0 τ).const_mul 2).mul (hasDerivAt_sin_sub t τ)
    have h3 := ((hasDerivAt_besselJ1 τ).const_mul 4).mul (hasDerivAt_cos_sub t τ)
    convert (h1.add h2).add h3 using 1; ring
  have hint3 : IntervalIntegrable (fun τ : ℝ ↦ besselJ 3 τ * sin (t - τ)) volume 0 t := by
    simpa using intervalIntegrable_besselJ_nat_mul_sin 3 t
  have hint1 : IntervalIntegrable (fun τ : ℝ ↦ besselJ 1 τ * sin (t - τ)) volume 0 t := by
    simpa using intervalIntegrable_besselJ_nat_mul_sin 1 t
  have hintSum :
      IntervalIntegrable (fun τ ↦ (besselJ 3 τ + besselJ 1 τ) * sin (t - τ)) volume 0 t := by
    simpa [add_mul] using hint3.add hint1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hH τ) hintSum
  have hval : H t - H 0 = 4 * besselJ 1 t - 2 * sin t := by dsimp only [H]; simp
  have hadd :
      ∫ τ in (0 : ℝ)..t, (besselJ 3 τ + besselJ 1 τ) * sin (t - τ) =
        (∫ τ in (0 : ℝ)..t, besselJ 3 τ * sin (t - τ)) +
          ∫ τ in (0 : ℝ)..t, besselJ 1 τ * sin (t - τ) := by
    simp_rw [add_mul]; exact intervalIntegral.integral_add hint3 hint1
  rw [hFTC, hval] at hadd; linarith [integral_besselJ_one_mul_sin t]

/-- Bailey's convolution integral for `besselJ 3` and `sin`, expressed in terms of `besselJ 2`
and `besselJ 1`. -/
theorem integral_besselJ_three_mul_sin_eq_besselJ_two (t : ℝ) :
    ∫ τ in (0 : ℝ)..t, besselJ 3 τ * sin (t - τ) =
      -t * besselJ 2 t + 6 * besselJ 1 t - 3 * sin t := by
  have hrec := Real.two_mul_self_mul_besselJ 1 t; norm_num at hrec
  linarith [integral_besselJ_three_mul_sin t]

private lemma hasDerivAt_arctan_bessel_kernel {s x : ℝ} (hs : 0 < s) (hx1 : -1 < x) (hx2 : x < 1) :
    HasDerivAt (fun y : ℝ ↦ (1 / (s * sqrt (s ^ 2 + 1))) *
        arctan ((sqrt (s ^ 2 + 1) / s) * (y / sqrt (1 - y ^ 2))))
      (1 / ((s ^ 2 + x ^ 2) * sqrt (1 - x ^ 2))) x := by
  have h1x : 0 < 1 - x ^ 2 := by nlinarith
  have hs1 : 0 < s ^ 2 + 1 := by positivity
  have hsx : 0 < s ^ 2 + x ^ 2 := by positivity
  have hsq : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (0 - 2 * x ^ (2 - 1)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
  have hdiv := (hasDerivAt_id x).div (hsq.sqrt h1x.ne') (sqrt_ne_zero'.mpr h1x)
  have hfull := ((hasDerivAt_arctan _).comp x
    (hdiv.const_mul (sqrt (s ^ 2 + 1) / s))).const_mul (1 / (s * sqrt (s ^ 2 + 1)))
  convert hfull using 1
  · ext y; simp
  · simp only [id_eq, Nat.add_one_sub_one, pow_one, zero_sub, Pi.div_apply]
    have hrt_ne : sqrt (1 - x ^ 2) ≠ 0 := sqrt_ne_zero'.mpr h1x
    have hrt1_ne : sqrt (s ^ 2 + 1) ≠ 0 := sqrt_ne_zero'.mpr hs1
    field_simp; rw [sq_sqrt h1x.le, sq_sqrt hs1.le]; ring

private lemma intervalIntegrable_inv_add_sq_mul_sqrt {s : ℝ} (hs : 0 < s) :
    IntervalIntegrable (fun x : ℝ ↦ 1 / ((s ^ 2 + x ^ 2) * sqrt (1 - x ^ 2))) volume (-1) 1 := by
  have hp := intervalIntegrable_poissonBesselJ (ν := 0) (by norm_num) 0
  have hpos : ∀ x : ℝ, s ^ 2 + x ^ 2 ≠ 0 := fun x ↦ by positivity
  have hcont : ContinuousOn (fun x : ℝ ↦ 1 / (s ^ 2 + x ^ 2)) (uIcc (-1 : ℝ) 1) :=
    (continuous_const.div (continuous_const.add (continuous_pow 2)) hpos).continuousOn
  refine (hp.continuousOn_mul hcont).congr fun x hx ↦ ?_
  have hx' : x ∈ uIcc (-1 : ℝ) 1 := uIoc_subset_uIcc hx
  rw [uIcc_of_le (by norm_num)] at hx'
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx'.1, hx'.2]
  simp only [zero_sub, zero_mul, cos_zero, mul_one]
  rw [rpow_neg h1x, ← sqrt_eq_rpow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

private lemma integral_zero_one_inv_add_sq_mul_sqrt {s : ℝ} (hs : 0 < s) :
    ∫ x in (0 : ℝ)..1, 1 / ((s ^ 2 + x ^ 2) * sqrt (1 - x ^ 2)) =
      π / (2 * s * sqrt (s ^ 2 + 1)) := by
  let f : ℝ → ℝ := fun x ↦ 1 / ((s ^ 2 + x ^ 2) * sqrt (1 - x ^ 2))
  let g : ℝ → ℝ := fun x ↦
    (1 / (s * sqrt (s ^ 2 + 1))) * arctan ((sqrt (s ^ 2 + 1) / s) * (x / sqrt (1 - x ^ 2)))
  have hsub_01 : uIcc (0 : ℝ) 1 ⊆ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
    exact fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hint : IntervalIntegrable f volume 0 1 :=
    (intervalIntegrable_inv_add_sq_mul_sqrt hs).mono_set hsub_01
  have hintOn : IntegrableOn f (Icc 0 1) :=
    (integrableOn_Icc_iff_integrableOn_Ioc' (by simp) eNorm_ne_top).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint)
  have hcont : ContinuousOn (fun R : ℝ ↦ ∫ x in Icc 0 R, f x) (Icc 0 1) :=
    intervalIntegral.continuousOn_primitive_Icc hintOn
  have htend1 : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, f x) (𝓝[<] 1)
      (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
    have hct : ContinuousWithinAt (fun R : ℝ ↦ ∫ x in Icc 0 R, f x) (Ioo 0 1) 1 :=
      (hcont 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_mono 1 Ioo_subset_Icc_self)
    have hev : ∀ᶠ R : ℝ in 𝓝[<] 1, (∫ x in Icc 0 R, f x) = ∫ x in (0 : ℝ)..R, f x := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R hR
      rw [intervalIntegral.integral_of_le hR.1.le, integral_Icc_eq_integral_Ioc]
    have hlim : Tendsto (fun R : ℝ ↦ ∫ x in Icc 0 R, f x) (𝓝[<] 1)
        (𝓝 (∫ x in Icc 0 1, f x)) :=
      hct.tendsto.mono_left (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT zero_lt_one))
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact hlim.congr' hev
  have htend2 : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, f x) (𝓝[<] 1)
      (𝓝 (π / (2 * s * sqrt (s ^ 2 + 1)))) := by
    have hev : ∀ᶠ R : ℝ in 𝓝[<] 1, (∫ x in (0 : ℝ)..R, f x) = g R := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R hR
      have hsub : IntervalIntegrable f volume 0 R := by
        refine hint.mono_set ?_; rw [uIcc_of_le hR.1.le, uIcc_of_le zero_le_one]
        exact fun x hx ↦ ⟨hx.1, hx.2.trans hR.2.le⟩
      have hderiv : ∀ x ∈ uIcc 0 R, HasDerivAt g (f x) x := by
        intro x hx; rw [uIcc_of_le hR.1.le] at hx
        exact hasDerivAt_arctan_bessel_kernel hs (by linarith [hx.1]) (by linarith [hx.2, hR.2])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hsub]; simp [g]
    have hsqrtGT : Tendsto (fun R : ℝ ↦ sqrt (1 - R ^ 2)) (𝓝[<] 1) (𝓝[>] 0) := by
      have h0 : Tendsto (fun R : ℝ ↦ 1 - R ^ 2) (𝓝[<] 1) (𝓝 0) := by
        have hct : ContinuousWithinAt (fun R : ℝ ↦ 1 - R ^ 2) (Iio 1) 1 :=
          (continuous_const.sub (continuous_pow 2)).continuousWithinAt
        simpa using hct.tendsto
      have h1 := continuous_sqrt.continuousAt.tendsto.comp h0; rw [sqrt_zero] at h1
      refine tendsto_nhdsWithin_iff.mpr ⟨h1, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with R hR
      exact sqrt_pos.mpr (by nlinarith [hR.1, hR.2])
    have hnum : Tendsto (fun R : ℝ ↦ (sqrt (s ^ 2 + 1) / s) * R) (𝓝[<] 1)
        (𝓝 (sqrt (s ^ 2 + 1) / s)) := by
      have hct : ContinuousWithinAt (fun R : ℝ ↦ (sqrt (s ^ 2 + 1) / s) * R) (Iio 1) 1 :=
        (continuous_const.mul continuous_id).continuousWithinAt
      simpa using hct.tendsto
    have harg : Tendsto (fun R : ℝ ↦ (sqrt (s ^ 2 + 1) / s) * (R / sqrt (1 - R ^ 2)))
        (𝓝[<] 1) atTop := by
      have hmul := hnum.pos_mul_atTop (by positivity : 0 < sqrt (s ^ 2 + 1) / s)
        (tendsto_inv_nhdsGT_zero.comp hsqrtGT)
      refine hmul.congr (fun R ↦ ?_)
      dsimp [Function.comp_def]; ring
    have harc := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
    have hg : Tendsto g (𝓝[<] 1) (𝓝 (π / (2 * s * sqrt (s ^ 2 + 1)))) := by
      have h1 := harc.const_mul (1 / (s * sqrt (s ^ 2 + 1)))
      rw [show (1 / (s * sqrt (s ^ 2 + 1)) * (π / 2)) = π / (2 * s * sqrt (s ^ 2 + 1)) by ring]
        at h1
      exact h1.congr (fun R ↦ by dsimp [g, Function.comp_def])
    exact hg.congr' (hev.mono fun R hR ↦ hR.symm)
  exact tendsto_nhds_unique htend1 htend2

private lemma integrableOn_exp_neg_mul_besselJ_nat {s : ℝ} (hs : 0 < s) (n : ℕ) :
    IntegrableOn (fun t : ℝ ↦ exp (-s * t) * besselJ n t) (Ioi 0) := by
  have hexp : IntegrableOn (fun t : ℝ ↦ exp (-s * t)) (Ioi 0) := by
    simpa [neg_mul] using integrableOn_Ioi_exp_neg_mul_cos hs 0
  have hc : Continuous (fun t : ℝ ↦ exp (-s * t) * besselJ (n : ℤ) t) :=
    (continuous_exp_neg_mul s).mul (continuous_besselJ_int n)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ exp (-s * t) * besselJ n t)
      (volume.restrict (Ioi 0)) := by simpa using hc.aestronglyMeasurable
  refine hexp.mono' hmeas (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (by simpa using abs_besselJ_int_le_one n t)

/-- The real Laplace transform of `besselJ 0` at `s > 0` equals `1 / sqrt (s ^ 2 + 1)`. -/
theorem realLaplaceTransform_besselJ_zero {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (besselJ 0) s = 1 / sqrt (s ^ 2 + 1) := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  let F : ℝ × ℝ → ℝ := fun z ↦ exp (-s * z.1) * (1 - z.2 ^ 2) ^ (-1 / 2 : ℝ) * cos (z.1 * z.2)
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let ν : Measure ℝ := volume.restrict (Ioc (-1) 1)
  have h_eq : ∀ t ∈ Ioi (0 : ℝ),
      exp (-s * t) * besselJ 0 t = π⁻¹ * ∫ x in Ioc (-1) 1, F (t, x) := by
    intro t ht
    rw [besselJ_eq_poisson_integral (ν := 0) (by norm_num) ht]
    have hcoeff : (t / 2) ^ (0 : ℝ) / (sqrt π * Gamma (0 + 1 / 2)) = π⁻¹ := by
      rw [rpow_zero, zero_add, Gamma_one_half_eq, mul_self_sqrt pi_nonneg]; ring
    rw [hcoeff, ← intervalIntegral.integral_of_le (by norm_num)]
    have hpull : (∫ x in (-1 : ℝ)..1,
        exp (-s * t) * ((1 - x ^ 2) ^ ((0 : ℝ) - 1 / 2) * cos (t * x))) =
        exp (-s * t) * ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ ((0 : ℝ) - 1 / 2) * cos (t * x) :=
      intervalIntegral.integral_const_mul _ _
    rw [← mul_assoc, mul_comm (exp (-s * t)) π⁻¹, mul_assoc, ← hpull]
    congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_; simp only [F, zero_sub]; ring_nf
  have h_int1 : ∫ t in Ioi (0 : ℝ), exp (-s * t) * besselJ 0 t =
      π⁻¹ * ∫ t in Ioi (0 : ℝ), ∫ x in Ioc (-1) 1, F (t, x) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_; rw [h_eq t ht, mul_comm]
  have hg1 : Integrable (fun t : ℝ ↦ exp (-s * t)) μ := by
    simpa [μ, neg_mul] using (integrableOn_Ioi_exp_neg_mul_cos hs 0).integrable
  have hg2 : Integrable (fun x : ℝ ↦ (1 - x ^ 2) ^ (-1 / 2 : ℝ)) ν := by
    have hp := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      (intervalIntegrable_poissonBesselJ (ν := 0) (by norm_num) 0)).integrable
    have hfn : (fun t : ℝ ↦ (1 - t ^ 2) ^ ((0 : ℝ) - 1 / 2) * cos (0 * t)) =
        fun x : ℝ ↦ (1 - x ^ 2) ^ (-1 / 2 : ℝ) := by
      ext x; simp only [zero_sub, zero_mul, cos_zero, mul_one]; norm_num
    rwa [hfn] at hp
  have hF_int : Integrable F (μ.prod ν) := by
    have hF_meas : AEStronglyMeasurable F (μ.prod ν) :=
      (((measurable_exp.comp (measurable_const.mul measurable_fst)).mul
        ((measurable_const.sub (measurable_snd.pow_const 2)).pow_const (-1 / 2 : ℝ))).mul
        (measurable_cos.comp (measurable_fst.mul measurable_snd))).aestronglyMeasurable
    refine (hg1.mul_prod hg2).mono' hF_meas ?_; rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioc) fun z hz ↦ ?_
    have h1z : 0 ≤ 1 - z.2 ^ 2 := by nlinarith [hz.2.1, hz.2.2]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _),
      abs_of_nonneg (rpow_nonneg h1z _)]
    exact mul_le_of_le_one_right (mul_nonneg (exp_pos _).le (rpow_nonneg h1z _))
      (abs_cos_le_one _)
  have hfub : (∫ t, ∫ x, F (t, x) ∂ν ∂μ) = ∫ x, ∫ t, F (t, x) ∂μ ∂ν := by
    rw [← integral_prod F hF_int, integral_prod_symm F hF_int]
  have hinner : ∀ x : ℝ, (∫ t in Ioi (0 : ℝ), F (t, x)) =
      (1 - x ^ 2) ^ (-1 / 2 : ℝ) * (s / (s ^ 2 + x ^ 2)) := by
    intro x
    have hrew : (fun t : ℝ ↦ F (t, x)) =
        fun t : ℝ ↦ (1 - x ^ 2) ^ (-1 / 2 : ℝ) * (exp (-s * t) * cos (x * t)) := by
      ext t; simp only [F]; ring_nf
    rw [hrew, integral_const_mul, integral_Ioi_exp_neg_mul_cos hs x]
  have houter : (∫ x in Ioc (-1) 1, ∫ t in Ioi (0 : ℝ), F (t, x)) =
      s * ∫ x in (-1 : ℝ)..1, 1 / ((s ^ 2 + x ^ 2) * sqrt (1 - x ^ 2)) := by
    simp_rw [hinner]
    rw [← intervalIntegral.integral_of_le (by norm_num), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by norm_num)] at hx
    have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, rpow_neg h1x, ← sqrt_eq_rpow,
      one_div, div_eq_mul_inv, mul_inv]; ring
  have heven : ∫ x in (-1 : ℝ)..1, 1 / ((s ^ 2 + x ^ 2) * sqrt (1 - x ^ 2)) =
      2 * ∫ x in (0 : ℝ)..1, 1 / ((s ^ 2 + x ^ 2) * sqrt (1 - x ^ 2)) := by
    have hint := intervalIntegrable_inv_add_sq_mul_sqrt hs
    have hsub1 : uIcc (-1 : ℝ) 0 ⊆ uIcc (-1 : ℝ) 1 := by
      rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
      exact fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
    have hsub2 : uIcc (0 : ℝ) 1 ⊆ uIcc (-1 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one, uIcc_of_le (by norm_num)]
      exact fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set hsub1) (hint.mono_set hsub2)
    have hc := intervalIntegral.integral_comp_neg
      (fun x : ℝ ↦ 1 / ((s ^ 2 + x ^ 2) * sqrt (1 - x ^ 2))) (a := 0) (b := 1)
    have hneg : ∫ x in (-1 : ℝ)..0, 1 / ((s ^ 2 + x ^ 2) * sqrt (1 - x ^ 2)) =
        ∫ x in (0 : ℝ)..1, 1 / ((s ^ 2 + x ^ 2) * sqrt (1 - x ^ 2)) := by simpa using hc.symm
    linarith
  rw [h_int1]; change π⁻¹ * ∫ t, ∫ x, F (t, x) ∂ν ∂μ = 1 / sqrt (s ^ 2 + 1)
  rw [hfub]; change π⁻¹ * ∫ x in Ioc (-1) 1, ∫ t in Ioi (0 : ℝ), F (t, x) = 1 / sqrt (s ^ 2 + 1)
  rw [houter, heven, integral_zero_one_inv_add_sq_mul_sqrt hs]
  have hpi : π ≠ 0 := pi_ne_zero; have hrt0 : sqrt (s ^ 2 + 1) ≠ 0 := by positivity
  field_simp [hs.ne']

/-- The real Laplace transform of `besselJ 1` at `s > 0` equals
`1 / (s ^ 2 + s * sqrt (s ^ 2 + 1) + 1)`. -/
theorem realLaplaceTransform_besselJ_one {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (besselJ 1) s =
      1 / (s ^ 2 + s * sqrt (s ^ 2 + 1) + 1) := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  let f : ℝ → ℝ := fun t ↦ exp (-s * t) * besselJ 0 t
  let f' : ℝ → ℝ := fun t ↦ -s * exp (-s * t) * besselJ 0 t - exp (-s * t) * besselJ 1 t
  have hi0 : IntegrableOn (fun t : ℝ ↦ exp (-s * t) * besselJ 0 t) (Ioi 0) := by
    simpa using integrableOn_exp_neg_mul_besselJ_nat hs 0
  have hi1 : IntegrableOn (fun t : ℝ ↦ exp (-s * t) * besselJ 1 t) (Ioi 0) := by
    simpa using integrableOn_exp_neg_mul_besselJ_nat hs 1
  have hf'eq : f' = fun t : ℝ ↦ -s * (exp (-s * t) * besselJ 0 t) - exp (-s * t) * besselJ 1 t :=
    by ext t; simp [f', mul_assoc]
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t _
    have hexp : HasDerivAt (fun τ : ℝ ↦ exp (-s * τ)) (exp (-s * t) * (-s * 1)) t :=
      ((hasDerivAt_id t).const_mul (-s)).exp
    convert hexp.mul (hasDerivAt_besselJ0 t) using 1; ring
  have hf'int : IntegrableOn f' (Ioi 0) := by rw [hf'eq]; exact (hi0.const_mul (-s)).sub hi1
  have htend : Tendsto f atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ exp (-s * t)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hs)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ ?_) h0)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_besselJ0_le t)
  have hIBP := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'int htend
  rw [show f 0 = 1 by simp [f]] at hIBP
  have hsplit : ∫ t in Ioi (0 : ℝ), f' t =
      -s * (∫ t in Ioi (0 : ℝ), exp (-s * t) * besselJ 0 t) -
        ∫ t in Ioi (0 : ℝ), exp (-s * t) * besselJ 1 t := by
    rw [hf'eq, integral_sub (hi0.const_mul (-s)) hi1, integral_const_mul]
  have hlap0 : ∫ t in Ioi (0 : ℝ), exp (-s * t) * besselJ 0 t = 1 / sqrt (s ^ 2 + 1) := by
    simpa [LaplaceTransform.realLaplaceTransform_def] using realLaplaceTransform_besselJ_zero hs
  have hlap1 : ∫ t in Ioi (0 : ℝ), exp (-s * t) * besselJ 1 t =
      1 - s * (1 / sqrt (s ^ 2 + 1)) := by
    have h := hIBP.symm.trans hsplit; rw [hlap0] at h; linarith
  rw [hlap1]
  have hrt : 0 < sqrt (s ^ 2 + 1) := by positivity
  have hden : 0 < s ^ 2 + s * sqrt (s ^ 2 + 1) + 1 := by positivity
  field_simp; nlinarith [sq_sqrt (by positivity : 0 ≤ s ^ 2 + 1)]

private lemma integral_Ioi_exp_neg_mul_self_mul_besselJ_zero {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), exp (-s * t) * (t * besselJ 0 t) = s / (s ^ 2 + 1) ^ (3 / 2 : ℝ) := by
  let F : ℝ → ℝ → ℝ := fun u t ↦ exp (-u * t) * besselJ 0 t
  let F' : ℝ → ℝ → ℝ := fun u t ↦ -t * exp (-u * t) * besselJ 0 t
  let bound : ℝ → ℝ := fun t ↦ exp (-(s / 2) * t) * t
  have hF_meas : ∀ᶠ u in 𝓝 s, AEStronglyMeasurable (F u) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun u ↦
      ((continuous_exp_neg_mul u).mul continuous_besselJ0).aestronglyMeasurable
  have hF_int : Integrable (F s) (volume.restrict (Ioi 0)) := by
    simpa [F] using (integrableOn_exp_neg_mul_besselJ_nat hs 0).integrable
  have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (Ioi 0)) :=
    ((continuous_neg.mul (continuous_exp_neg_mul s)).mul continuous_besselJ0).aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ u ∈ Metric.ball s (s / 2),
      ‖F' u t‖ ≤ bound t := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht u hu ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
    have hu_gt : s / 2 < u := by linarith [hu.1]
    have ht_pos : 0 < t := ht
    have hexp_le : exp (-u * t) ≤ exp (-(s / 2) * t) := exp_le_exp.mpr (by nlinarith)
    rw [Real.norm_eq_abs]
    calc |(-t * exp (-u * t) * besselJ 0 t)|
        = t * exp (-u * t) * |besselJ 0 t| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos ht_pos, abs_of_pos (exp_pos _)]
      _ ≤ t * exp (-u * t) * 1 := mul_le_mul_of_nonneg_left (abs_besselJ0_le t) (by positivity)
      _ ≤ exp (-(s / 2) * t) * t := by nlinarith
  have h_int_bound : Integrable bound (volume.restrict (Ioi 0)) := by
    simpa [bound, neg_mul] using
      (integrableOn_Ioi_exp_neg_mul_self_mul_cos (half_pos hs) 0).integrable
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ u ∈ Metric.ball s (s / 2),
      HasDerivAt (fun v ↦ F v t) (F' u t) u := by
    refine ae_of_all _ fun t u _ ↦ ?_
    have hexp : HasDerivAt (fun v : ℝ ↦ exp (-v * t)) (exp (-u * t) * (-1 * t)) u :=
      ((hasDerivAt_id u).neg.mul_const t).exp
    convert hexp.mul_const (besselJ 0 t) using 1; ring
  have hpara := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s (half_pos hs)) hF_meas hF_int hF'_meas h_bound h_int_bound h_diff).2
  have hev : ∀ᶠ u in 𝓝 s, (u ^ 2 + 1) ^ (-1 / 2 : ℝ) = ∫ t in Ioi (0 : ℝ), F u t := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    have hlap := realLaplaceTransform_besselJ_zero hu
    rw [LaplaceTransform.realLaplaceTransform_def] at hlap
    rw [hlap, one_div, sqrt_eq_rpow, ← rpow_neg (by positivity)]; norm_num
  have hpow : HasDerivAt (fun u : ℝ ↦ (u ^ 2 + 1) ^ (-1 / 2 : ℝ))
      ((2 * s ^ (2 - 1)) * (-1 / 2 : ℝ) * (s ^ 2 + 1) ^ (-1 / 2 - 1 : ℝ)) s :=
    ((hasDerivAt_pow 2 s).add_const 1).rpow_const (Or.inl (by positivity))
  have huniq := (hpara.congr_of_eventuallyEq hev).unique hpow
  have hneg : ∫ t in Ioi (0 : ℝ), exp (-s * t) * (t * besselJ 0 t) =
      -∫ t in Ioi (0 : ℝ), F' s t := by
    rw [← integral_neg]; congr 1; ext t; simp [F']; ring
  rw [hneg, huniq, show (-1 / 2 - 1 : ℝ) = -(3 / 2 : ℝ) by norm_num, rpow_neg (by positivity)]; ring

/-- The real Laplace transform of the Kapteyn convolution
`t ↦ ∫ τ in 0..t, besselJ 1 τ * sin (t - τ)` at `s > 0`. -/
theorem realLaplaceTransform_integral_besselJ_one_mul_sin {s : ℝ} (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform
        (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, besselJ 1 τ * sin (t - τ)) s =
      1 / ((s ^ 2 + 1) * (s ^ 2 + s * sqrt (s ^ 2 + 1) + 1)) := by
  rw [LaplaceTransform.realLaplaceTransform_def]
  simp_rw [integral_besselJ_one_mul_sin, mul_sub]
  have hint1 : IntegrableOn (fun t : ℝ ↦ exp (-s * t) * sin t) (Ioi 0) := by
    simpa using integrableOn_Ioi_exp_neg_mul_sin hs 1
  have hint2 : IntegrableOn (fun t : ℝ ↦ exp (-s * t) * (t * besselJ 0 t)) (Ioi 0) := by
    have hb : IntegrableOn (fun t : ℝ ↦ exp (-(s / 2) * t) * t) (Ioi 0) := by
      simpa [neg_mul] using integrableOn_Ioi_exp_neg_mul_self_mul_cos (half_pos hs) 0
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ exp (-s * t) * (t * besselJ 0 t))
        (volume.restrict (Ioi 0)) :=
      ((continuous_exp_neg_mul s).mul (continuous_id.mul continuous_besselJ0)).aestronglyMeasurable
    refine hb.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    have ht_pos : 0 < t := ht
    have hexp_le : exp (-s * t) ≤ exp (-(s / 2) * t) := exp_le_exp.mpr (by nlinarith)
    rw [Real.norm_eq_abs]
    calc |exp (-s * t) * (t * besselJ 0 t)|
        = exp (-s * t) * t * |besselJ 0 t| := by
          rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos ht_pos, mul_assoc]
      _ ≤ exp (-s * t) * t * 1 := mul_le_mul_of_nonneg_left (abs_besselJ0_le t) (by positivity)
      _ ≤ exp (-(s / 2) * t) * t := by nlinarith
  rw [integral_sub hint1 hint2,
    show ∫ t in Ioi (0 : ℝ), exp (-s * t) * sin t = 1 / (s ^ 2 + 1) by
      simpa using integral_Ioi_exp_neg_mul_sin hs 1,
    integral_Ioi_exp_neg_mul_self_mul_besselJ_zero hs]
  have hs1 : 0 < s ^ 2 + 1 := by positivity
  rw [show (s ^ 2 + 1) ^ (3 / 2 : ℝ) = (s ^ 2 + 1) * sqrt (s ^ 2 + 1) by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add hs1, rpow_one, ← sqrt_eq_rpow]]
  have hrt : 0 < sqrt (s ^ 2 + 1) := by positivity
  have hden : 0 < s ^ 2 + s * sqrt (s ^ 2 + 1) + 1 := by positivity
  field_simp; nlinarith [sq_sqrt hs1.le]

end Real
