module

public import PaperLib.Analysis.BanachLocalTheory.Khintchine
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.BanachLocalTheory.RademacherSmallBall
import PaperLib.Probability.Moments.FourierTailMoments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Fourier Integral and Tail Bounds for König--Schütt--Tomczak-Jaegermann

This module develops the Fourier--cosine absolute-value and Gaussian integral identities,
small-frequency comparison estimates, trigonometric integration-by-parts bounds, and multi-factor
Hölder tail bounds supporting the sharp $L^1$ Khintchine inequality of König, Schütt, and
Tomczak-Jaegermann (1999), proved in
`PaperLib.Analysis.BanachLocalTheory.KoenigSchuettTomczak`.

## Main declarations

- `TauCeti.integrableOn_Ioi_one_sub_cos_mul_div_sq`,
  `TauCeti.integral_Ioi_one_sub_cos_div_sq`: Lebesgue integrability and Fourier--cosine
  absolute-value identity `∫ t in Ioi 0, (1 - cos (x * t)) / t ^ 2 = (π / 2) * |x|`.
- `TauCeti.integrableOn_Ioi_one_sub_exp_div_sq`,
  `TauCeti.integral_Ioi_one_sub_exp_neg_sq_div_two_div_sq`: Lebesgue integrability and Gaussian
  difference integral `∫ t in Ioi 0, (1 - exp (-(t ^ 2 / 2))) / t ^ 2 = √(π / 2)`.
- `TauCeti.integrableOn_Ioi_exp_sub_prod_cos_div_sq`,
  `TauCeti.rademacherMoment_one_sub_sqrt_two_div_pi_eq_integral`: Lebesgue integrability and
  Fourier integral representation
  `R_1(a) - √(2 / π) = (2 / π) * ∫ t in Ioi 0, (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2`.
- `TauCeti.kst_small_m_lower_bound`, `TauCeti.kst_small_m_upper_bound`: Fourier-analytic lower
  (`max |a_i| ≤ 2 / 3`) and upper (`max |a_i| ≤ 23 / 50`) bounds for the König--Schütt--
  Tomczak-Jaegermann inequality.

## References

* Ehud Friedgut, GIl Kalai, Assaf Naor, *FKN, first proof, rewritten*, arXiv:2105.03246 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open Finset hiding Ioc Ioi Icc Ioo mem_Ioi mem_Ioc mem_Icc mem_Ioo
open scoped BigOperators ENNReal NNReal

namespace TauCeti

/-! ### Section 1: Fourier--cosine and Gaussian integral representations -/

private lemma rademacherMoment_one_eq_expect_abs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) : rademacherMomentKhintchine 1 a = 𝔼 ε : ι → ℤˣ, |∑ i, (ε i : ℝ) * a i| := by
  rw [rademacherMoment_def_khintchine, inv_one, rpow_one]
  refine expect_congr rfl fun ε _ ↦ ?_
  simp only [rpow_one, Real.norm_eq_abs]; congr 1
  exact sum_congr rfl fun i _ ↦ by simp [Units.smul_def, zsmul_eq_mul]

private lemma integral_Ioi_comp_mul_left (g : ℝ → ℝ) (c : ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi c, g (b * t) = b⁻¹ * ∫ s in Ioi (b * c), g s := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have heq : (Ioi c).indicator (fun t ↦ g (b * t)) =
      fun t ↦ (Ioi (b * c)).indicator g (b * t) := by
    ext t; simp [Set.indicator, Set.mem_Ioi, mul_lt_mul_iff_right₀ hb]
  rw [heq]
  change ∫ t, (Ioi (b * c)).indicator g (b * t) = b⁻¹ * ∫ s, (Ioi (b * c)).indicator g s
  rw [Measure.integral_comp_mul_left ((Ioi (b * c)).indicator g) b,
    abs_of_pos (inv_pos.2 hb), smul_eq_mul]

private lemma one_sub_cos_div_sq_eq_half_sinc_sq {t : ℝ} (ht : t ≠ 0) :
    (1 - cos t) / t ^ 2 = (1 / 2) * sinc (t / 2) ^ 2 := by
  have hcos : 1 - cos t = 2 * sin (t / 2) ^ 2 := by
    have h := cos_two_mul' (t / 2); rw [show 2 * (t / 2) = t by ring, cos_sq'] at h; linarith
  rw [hcos, sinc_of_ne_zero (div_ne_zero ht two_ne_zero)]; field_simp [ht]

private lemma integrableOn_Ioi_inv_pow {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ (1 : ℝ) / t ^ n) (Ioi a) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  refine (integrableOn_Ioi_rpow_of_lt (by linarith : -(n : ℝ) < -1) ha).congr_fun
    (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only; rw [Real.rpow_neg (ha.trans ht).le, Real.rpow_natCast, one_div]

private lemma integral_Ioi_inv_pow {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi a, (1 : ℝ) / t ^ n = 1 / ((n - 1 : ℕ) * a ^ (n - 1)) := by
  have hcongr : ∫ t in Ioi a, (1 : ℝ) / t ^ n = ∫ t in Ioi a, t ^ (-(n : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [Real.rpow_neg (ha.trans ht).le, Real.rpow_natCast, one_div]
  have hn1' : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  rw [hcongr, integral_Ioi_rpow_of_lt (by linarith : -(n : ℝ) < -1) ha]
  have hcast : -(n : ℝ) + 1 = -((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  rw [hcast, Real.rpow_neg ha.le, Real.rpow_natCast]
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp [ha.ne', hn1]

private lemma integrableOn_Ioi_abs_bdd_div_pow {f : ℝ → ℝ} (hf : Continuous f)
    (hfb : ∀ s, |f s| ≤ 1) {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ f s / s ^ n) (Ioi a) := by
  refine (integrableOn_Ioi_inv_pow hn ha).mono' ?_ ?_
  · exact (hf.continuousOn.div (continuous_pow n).continuousOn fun s hs ↦
      pow_ne_zero n (ha.trans hs).ne').aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (ha.trans hs) n)]
    exact div_le_div_of_nonneg_right (hfb s) (pow_nonneg (ha.trans hs).le n)

private lemma tendsto_intervalIntegral_left_zero {f : ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    Tendsto (fun ε : ℝ ↦ ∫ t in ε..R, f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..R, f t)) := by
  have hprim := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b ↦ hf.intervalIntegrable a b) (0 : ℝ)
  have hcont : Continuous (fun ε : ℝ ↦ ∫ t in ε..R, f t) :=
    ((continuous_const (y := ∫ t in (0 : ℝ)..R, f t)).sub hprim).congr fun ε ↦
      intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 R)
        (hf.intervalIntegrable 0 ε)
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma integrableOn_Ioi_one_sub_cos_div_sq_unit :
    IntegrableOn (fun t : ℝ ↦ (1 - cos t) / t ^ 2) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hcont : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * sinc (t / 2) ^ 2) :=
      continuous_const.mul ((continuous_sinc.comp (continuous_id.div_const 2)).pow 2)
    refine (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
      (fun t ht ↦ (one_sub_cos_div_sq_eq_half_sinc_sq ht.1.ne').symm) measurableSet_Ioc
  · refine ((integrableOn_Ioi_inv_pow le_rfl zero_lt_one).const_mul 2).mono' ?_ ?_
    · exact ((continuous_const.sub continuous_cos).continuousOn.div (continuous_pow 2).continuousOn
        fun t ht ↦ pow_ne_zero 2 (zero_lt_one.trans ht).ne').aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (zero_lt_one.trans ht))]
      have h1 : |1 - cos t| ≤ 2 := by
        have := abs_cos_le_one t; rw [abs_le] at this ⊢; exact ⟨by linarith, by linarith⟩
      calc |1 - cos t| / t ^ 2 ≤ 2 / t ^ 2 := by gcongr
        _ = 2 * (1 / t ^ 2) := by ring

private lemma integral_Ioi_one_sub_cos_div_sq_unit :
    ∫ t in Ioi (0 : ℝ), (1 - cos t) / t ^ 2 = π / 2 := by
  let g : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * sinc (t / 2) ^ 2
  have hg_cont : Continuous g :=
    continuous_const.mul ((continuous_sinc.comp (continuous_id.div_const 2)).pow 2)
  have hzero : ∀ {R : ℝ}, 0 < R →
      ∫ t in (0 : ℝ)..R, (1 - cos t) / t ^ 2 = (cos R - 1) / R + ∫ t in (0 : ℝ)..R, sinc t := by
    intro R hR
    have hinterval : ∀ {ε : ℝ}, 0 < ε → ε ≤ R → ∫ t in ε..R, (1 - cos t) / t ^ 2 =
        (cos R - 1) / R - (cos ε - 1) / ε + ∫ t in ε..R, sinc t := fun {ε} hε hεR ↦ by
      have hpos : ∀ t ∈ uIcc ε R, t ≠ 0 := fun t ht ↦
        (hε.trans_le ((uIcc_of_le hεR ▸ ht).1)).ne'
      have hderiv : ∀ t ∈ uIcc ε R,
          HasDerivAt (fun u : ℝ ↦ (cos u - 1) / u) (-(sin t / t) + (1 - cos t) / t ^ 2) t :=
        fun t ht ↦ (((hasDerivAt_cos t).sub_const 1).div (hasDerivAt_id' t)
          (hpos t ht)).congr_deriv (by field_simp [hpos t ht]; ring)
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - cos t) / t ^ 2) volume ε R :=
        (hg_cont.intervalIntegrable ε R).congr_ae (by
          filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
          exact (one_sub_cos_div_sq_eq_half_sinc_sq (by simpa using ht)).symm)
      have hsinc_int : IntervalIntegrable (fun t : ℝ ↦ -(sin t / t)) volume ε R :=
        continuous_sinc.neg.intervalIntegrable ε R |>.congr_ae (by
          filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht
          simp [sinc_of_ne_zero (by simpa using ht)])
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hsinc_int.add hint1)
      have hsinc_eq : ∫ t in ε..R, (-(sin t / t)) = -(∫ t in ε..R, sinc t) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun t ht ↦ by simp only [sinc_of_ne_zero (hpos t ht)]
      rw [intervalIntegral.integral_add hsinc_int hint1, hsinc_eq] at hftc; linarith
    have heq_g : ∀ a b : ℝ, ∫ t in a..b, (1 - cos t) / t ^ 2 = ∫ t in a..b, g t := fun a b ↦
      intervalIntegral.integral_congr_ae (by
        filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t ht _
        exact one_sub_cos_div_sq_eq_half_sinc_sq (by simpa using ht))
    have hL : Tendsto (fun ε : ℝ ↦ ∫ t in ε..R, (1 - cos t) / t ^ 2) (𝓝[>] 0)
        (𝓝 (∫ t in (0 : ℝ)..R, (1 - cos t) / t ^ 2)) := by
      simp_rw [heq_g]; exact tendsto_intervalIntegral_left_zero hg_cont R
    have htend : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.div_const (2 : ℝ)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hR1 : Tendsto (fun ε : ℝ ↦ (cos ε - 1) / ε) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (eventually_nhdsWithin_iff.2 <| by
        filter_upwards [Iio_mem_nhds one_pos] with ε _ hε0
        have hε_pos : 0 < ε := hε0
        have hs : 1 - cos ε = 2 * sin (ε / 2) ^ 2 := by
          have hd := cos_two_mul' (ε / 2)
          rw [show 2 * (ε / 2) = ε by ring, cos_sq'] at hd; linarith
        have hsq : sin (ε / 2) ^ 2 ≤ (ε / 2) ^ 2 :=
          sq_le_sq.2 (by simpa using abs_sin_le_abs (x := ε / 2))
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hε_pos, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 (cos_le_one ε)), div_le_iff₀ hε_pos]; linarith) htend
    have hev : (fun ε : ℝ ↦ ∫ t in ε..R, (1 - cos t) / t ^ 2) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦ (cos R - 1) / R - (cos ε - 1) / ε + ∫ t in ε..R, sinc t :=
      eventually_nhdsWithin_iff.2 <|
        eventually_of_mem (Iio_mem_nhds hR) fun ε hε hε0 ↦ hinterval hε0 hε.le
    simpa only [sub_zero] using tendsto_nhds_unique (hL.congr' hev)
      (((tendsto_const_nhds (x := (cos R - 1) / R)).sub hR1).add
        (tendsto_intervalIntegral_left_zero continuous_sinc R))
  have hcosR : Tendsto (fun R : ℝ ↦ (cos R - 1) / R) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun R : ℝ ↦ (2 : ℝ) / R) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have h1 : |cos R - 1| ≤ 2 := by
      have := abs_cos_le_one R; rw [abs_le] at this ⊢; exact ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hR]; exact div_le_div_of_nonneg_right h1 hR.le
  have hevR : (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, (1 - cos t) / t ^ 2) =ᶠ[atTop]
      fun R : ℝ ↦ (cos R - 1) / R + ∫ t in (0 : ℝ)..R, sinc t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; exact hzero hR
  simpa only [zero_add] using tendsto_nhds_unique
    ((intervalIntegral_tendsto_integral_Ioi 0
      integrableOn_Ioi_one_sub_cos_div_sq_unit tendsto_id).congr' hevR)
    (hcosR.add tendsto_intervalIntegral_sinc_atTop)

/-- **Fourier--cosine absolute-value identity.** For every `x : ℝ`,
`∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos (x * t)) / t ^ 2 = (Real.pi / 2) * |x|`. -/
theorem integral_Ioi_one_sub_cos_div_sq (x : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), (1 - Real.cos (x * t)) / t ^ 2 = (Real.pi / 2) * |x| := by
  by_cases hx : x = 0
  · subst hx; simp
  have hx_pos : 0 < |x| := abs_pos.2 hx
  have heq : (fun t : ℝ ↦ (1 - cos (x * t)) / t ^ 2) =
      fun t : ℝ ↦ |x| ^ 2 * ((1 - cos (|x| * t)) / (|x| * t) ^ 2) := by
    ext t
    have hcos : cos (x * t) = cos (|x| * t) := by rcases abs_choice x with h | h <;> simp [h]
    rw [hcos, mul_pow]
    by_cases ht : t = 0
    · subst ht; simp
    · field_simp [hx_pos.ne', ht]
  rw [heq, integral_const_mul,
    integral_Ioi_comp_mul_left (fun s : ℝ ↦ (1 - cos s) / s ^ 2) 0 hx_pos,
    mul_zero, integral_Ioi_one_sub_cos_div_sq_unit]
  field_simp [hx_pos.ne']

private lemma integral_Ioi_exp_neg_sq_div_two :
    ∫ t in Ioi (0 : ℝ), exp (-(t ^ 2 / 2)) = √(π / 2) := by
  have hg := integral_gaussian_Ioi (1 / 2 : ℝ)
  have hgeq : ∫ t in Ioi (0 : ℝ), exp (-(1 / 2 : ℝ) * t ^ 2) =
      ∫ t in Ioi (0 : ℝ), exp (-(t ^ 2 / 2)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf
  rw [hgeq, show π / (1 / 2 : ℝ) = 2 * π by ring] at hg; rw [hg]
  calc √(2 * π) / 2 = √(2 * π) / √(2 ^ 2) := by rw [sqrt_sq (by norm_num)]
    _ = √((2 * π) / 2 ^ 2) := (sqrt_div (by positivity) _).symm
    _ = √(π / 2) := by congr 1; ring

/-- Lebesgue integrability of `(1 - exp (-(t ^ 2 / 2))) / t ^ 2` on `(0, ∞)`. -/
theorem integrableOn_Ioi_one_sub_exp_div_sq :
    IntegrableOn (fun t : ℝ ↦ (1 - Real.exp (-(t ^ 2 / 2))) / t ^ 2) (Set.Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (1 - exp (-(t ^ 2 / 2))) / t ^ 2)
        (volume.restrict (Ioc 0 1)) :=
      ((continuous_const.sub (by fun_prop)).continuousOn.div (continuous_pow 2).continuousOn
        fun t ht ↦ pow_ne_zero 2 (Set.mem_Ioc.1 ht).1.ne').aestronglyMeasurable measurableSet_Ioc
    refine (integrableOn_const (C := (1 / 2 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnn : 0 ≤ 1 - exp (-(t ^ 2 / 2)) :=
      sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
    rw [Real.norm_of_nonneg (div_nonneg hnn (sq_nonneg t)), div_le_iff₀ (sq_pos_of_pos ht.1)]
    linarith [Real.add_one_le_exp (-(t ^ 2 / 2))]
  · refine (integrableOn_Ioi_inv_pow le_rfl zero_lt_one).mono' ?_ ?_
    · exact ((continuous_const.sub (by fun_prop)).continuousOn.div (continuous_pow 2).continuousOn
        fun t ht ↦ pow_ne_zero 2 (zero_lt_one.trans ht).ne').aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hnn : 0 ≤ 1 - exp (-(t ^ 2 / 2)) :=
        sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
      rw [Real.norm_of_nonneg (div_nonneg hnn (sq_nonneg t))]
      exact div_le_div_of_nonneg_right (by linarith [exp_pos (-(t ^ 2 / 2))]) (sq_nonneg t)

/-- **Gaussian difference integral.**
`∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-(t ^ 2 / 2))) / t ^ 2 = Real.sqrt (Real.pi / 2)`. -/
theorem integral_Ioi_one_sub_exp_neg_sq_div_two_div_sq :
    ∫ t in Set.Ioi (0 : ℝ), (1 - Real.exp (-(t ^ 2 / 2))) / t ^ 2 = Real.sqrt (Real.pi / 2) := by
  let F : ℝ → ℝ := fun t ↦ (exp (-(t ^ 2 / 2)) - 1) / t
  have hF0 : F 0 = 0 := by simp [F]
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    rw [ContinuousWithinAt, hF0]
    refine squeeze_zero_norm' ?_
      (by simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [eventually_nhdsWithin_iff.2 <| Eventually.of_forall fun t ht ↦ ht] with t ht
    rcases eq_or_lt_of_le ht with rfl | ht0
    · simp [F]
    · have hnn : 0 ≤ 1 - exp (-(t ^ 2 / 2)) :=
        sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ht0, abs_sub_comm, abs_of_nonneg hnn,
        div_le_div_iff₀ ht0 two_pos]
      linarith [Real.add_one_le_exp (-(t ^ 2 / 2))]
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt F ((1 - exp (-(t ^ 2 / 2))) / t ^ 2 - exp (-(t ^ 2 / 2))) t := fun t ht ↦ by
    have hd_arg : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-t) t := by
      convert ((hasDerivAt_pow 2 t).div_const 2).neg using 1; ring
    have hd1 : HasDerivAt (fun u : ℝ ↦ exp (-(u ^ 2 / 2)) - 1)
        (-t * exp (-(t ^ 2 / 2))) t := by simpa [mul_comm] using hd_arg.exp.sub_const 1
    exact (hd1.div (hasDerivAt_id' t) ht.ne').congr_deriv (by field_simp [ht.ne']; ring)
  have hexp_int : IntegrableOn (fun t : ℝ ↦ exp (-(t ^ 2 / 2))) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).integrableOn
      (s := Ioi 0)).congr_fun (fun t _ ↦ by ring_nf) measurableSet_Ioi
  have htop : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ ↦ (1 : ℝ) / t) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hnn : 0 ≤ 1 - exp (-(t ^ 2 / 2)) :=
      sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos ht, abs_sub_comm, abs_of_nonneg hnn]
    exact div_le_div_of_nonneg_right (by linarith [exp_pos (-(t ^ 2 / 2))]) ht.le
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_Ioi_one_sub_exp_div_sq.sub hexp_int) htop
  rw [hF0, sub_zero, integral_sub integrableOn_Ioi_one_sub_exp_div_sq hexp_int, sub_eq_zero]
    at hftc
  rw [hftc, integral_Ioi_exp_neg_sq_div_two]

/-- Lebesgue integrability of `(1 - cos (x * t)) / t ^ 2` on `(0, ∞)` for every `x : ℝ`. -/
theorem integrableOn_Ioi_one_sub_cos_mul_div_sq (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (1 - Real.cos (x * t)) / t ^ 2) (Set.Ioi 0) := by
  by_cases hx : x = 0
  · subst hx; simp
  have hx_pos : 0 < |x| := abs_pos.2 hx
  have heq : (fun t : ℝ ↦ (1 - cos (x * t)) / t ^ 2) =
      fun t : ℝ ↦ |x| ^ 2 * ((1 - cos (|x| * t)) / (|x| * t) ^ 2) := by
    ext t
    have hcos : cos (x * t) = cos (|x| * t) := by rcases abs_choice x with h | h <;> simp [h]
    rw [hcos, mul_pow]
    by_cases ht : t = 0
    · subst ht; simp
    · field_simp [hx_pos.ne', ht]
  rw [heq]
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff (fun s : ℝ ↦ (1 - cos s) / s ^ 2) 0 hx_pos).2
  rw [mul_zero] at hcomp
  exact (hcomp integrableOn_Ioi_one_sub_cos_div_sq_unit).const_mul (|x| ^ 2)

private lemma one_sub_prod_cos_div_sq_eq_avg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (t : ℝ) :
    (1 - ∏ i, cos (a i * t)) / t ^ 2 = (Fintype.card (ι → ℤˣ) : ℝ)⁻¹ *
      ∑ ε : ι → ℤˣ, (1 - cos ((∑ i, (ε i : ℝ) * a i) * t)) / t ^ 2 := by
  have hcos := expect_cos_rademacher_add a 0 t
  rw [mul_zero, cos_zero, one_mul, Fintype.expect_eq_sum_div_card, div_eq_inv_mul] at hcos
  have hcard : (Fintype.card (ι → ℤˣ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  calc (1 - ∏ i, cos (a i * t)) / t ^ 2
      = (1 - ∏ i, cos (t * a i)) / t ^ 2 := by
          congr 2; exact prod_congr rfl fun i _ ↦ by rw [mul_comm]
    _ = (1 - (Fintype.card (ι → ℤˣ) : ℝ)⁻¹ *
          ∑ ε : ι → ℤˣ, cos (t * (∑ i, (ε i : ℝ) * a i + 0))) / t ^ 2 := by rw [← hcos]
    _ = (Fintype.card (ι → ℤˣ) : ℝ)⁻¹ *
          ∑ ε : ι → ℤˣ, (1 - cos ((∑ i, (ε i : ℝ) * a i) * t)) / t ^ 2 := by
          rw [← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
            mul_div_assoc', mul_sub, inv_mul_cancel₀ hcard]
          congr 3; exact sum_congr rfl fun ε _ ↦ by rw [add_zero, mul_comm]

/-- Lebesgue integrability of `(exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2` on `(0, ∞)` for
every finite real family `a : ι → ℝ`. -/
theorem integrableOn_Ioi_exp_sub_prod_cos_div_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ (Real.exp (-(t ^ 2 / 2)) - ∏ i, Real.cos (a i * t)) / t ^ 2) (Set.Ioi 0) := by
  classical
  have hprod : IntegrableOn (fun t : ℝ ↦ (1 - ∏ i, cos (a i * t)) / t ^ 2) (Ioi 0) := by
    rw [funext (one_sub_prod_cos_div_sq_eq_avg a)]
    exact (integrable_finsetSum univ fun ε _ ↦
      integrableOn_Ioi_one_sub_cos_mul_div_sq _).const_mul _
  exact (hprod.sub integrableOn_Ioi_one_sub_exp_div_sq).congr_fun
    (fun t _ ↦ by dsimp; ring) measurableSet_Ioi

/-- **Fourier integral representation for `R_1(a) - √(2 / π)`.** For every finite real family
`a : ι → ℝ`,
`rademacherMomentKhintchine 1 a - √(2 / π) =`
`(2 / π) * ∫ t in Ioi 0, (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2`. -/
theorem rademacherMoment_one_sub_sqrt_two_div_pi_eq_integral
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    rademacherMomentKhintchine 1 a - Real.sqrt (2 / Real.pi) =
      (2 / Real.pi) *
        ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(t ^ 2 / 2)) - ∏ i, Real.cos (a i * t)) / t ^ 2 := by
  have hint_eps (ε : ι → ℤˣ) :
      IntegrableOn (fun t : ℝ ↦ (1 - cos ((∑ i, (ε i : ℝ) * a i) * t)) / t ^ 2) (Ioi 0) :=
    integrableOn_Ioi_one_sub_cos_mul_div_sq _
  have hint_prod : IntegrableOn (fun t : ℝ ↦ (1 - ∏ i, cos (a i * t)) / t ^ 2) (Ioi 0) := by
    rw [funext (one_sub_prod_cos_div_sq_eq_avg a)]
    exact (integrable_finsetSum univ fun ε _ ↦ hint_eps ε).const_mul _
  have h1 : (π / 2) * rademacherMomentKhintchine 1 a =
      ∫ t in Ioi (0 : ℝ), (1 - ∏ i, cos (a i * t)) / t ^ 2 := by
    rw [rademacherMoment_one_eq_expect_abs, mul_expect]
    have hcongr : (𝔼 ε : ι → ℤˣ, (π / 2) * |∑ i, (ε i : ℝ) * a i|) =
        𝔼 ε : ι → ℤˣ, ∫ t in Ioi (0 : ℝ), (1 - cos ((∑ i, (ε i : ℝ) * a i) * t)) / t ^ 2 :=
      expect_congr rfl fun ε _ ↦ (integral_Ioi_one_sub_cos_div_sq _).symm
    rw [hcongr, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
      ← integral_finsetSum univ (fun ε _ ↦ hint_eps ε), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
      (one_sub_prod_cos_div_sq_eq_avg a t).symm
  have h2 : (π / 2) * √(2 / π) = ∫ t in Ioi (0 : ℝ), (1 - exp (-(t ^ 2 / 2))) / t ^ 2 := by
    rw [integral_Ioi_one_sub_exp_neg_sq_div_two_div_sq]
    calc (π / 2) * √(2 / π) = √((π / 2) ^ 2) * √(2 / π) := by rw [sqrt_sq pi_div_two_pos.le]
      _ = √((π / 2) ^ 2 * (2 / π)) := (sqrt_mul (by positivity) _).symm
      _ = √(π / 2) := by congr 1; field_simp
  have hsub := congrArg₂ (· - ·) h1 h2
  rw [← integral_sub hint_prod integrableOn_Ioi_one_sub_exp_div_sq] at hsub
  have heq_sub : (fun t : ℝ ↦ (1 - ∏ i, cos (a i * t)) / t ^ 2 -
      (1 - exp (-(t ^ 2 / 2))) / t ^ 2) =
      fun t : ℝ ↦ (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2 := by ext t; ring
  rw [heq_sub] at hsub
  have hmul := congrArg (fun z : ℝ ↦ (2 / π) * z) hsub
  rw [mul_sub, ← mul_assoc, ← mul_assoc, show (2 / π) * (π / 2) = 1 by field_simp [pi_ne_zero],
    one_mul, one_mul] at hmul
  exact hmul

/-! ### Section 2: Small-frequency comparison and Gaussian tail bounds -/

private lemma exp_le_one_add_nine_div_four_mul {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 5 / 4) :
    exp v ≤ 1 + (9 / 4 : ℝ) * v := by
  have hexp54 : exp (5 / 4 : ℝ) ≤ 61 / 16 := by
    refine (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by norm_num : 4 ≠ 0)).1 ?_
    have hexp_mul : exp (5 / 4 : ℝ) ^ 4 = exp 1 ^ 5 := by
      rw [← exp_natCast_mul, ← exp_natCast_mul]; congr 1; norm_num
    rw [hexp_mul]
    exact (pow_lt_pow_left₀ (by linarith [exp_one_lt_d9] : exp 1 < 2.72)
      (exp_pos 1).le (by norm_num)).le.trans (by norm_num)
  set t : ℝ := (4 / 5 : ℝ) * v
  have ht0 : 0 ≤ t := by positivity
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 (by dsimp [t]; linarith)
  have hv_eq : (1 - t) * 0 + t * (5 / 4 : ℝ) = v := by dsimp [t]; ring
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (5 / 4 : ℝ)) h1t ht0
    (by ring)
  simp only [smul_eq_mul] at hconv
  rw [hv_eq, exp_zero, mul_one] at hconv
  calc exp v ≤ (1 - t) + t * exp (5 / 4 : ℝ) := hconv
    _ ≤ (1 - t) + t * (61 / 16 : ℝ) := by gcongr
    _ = 1 + (9 / 4 : ℝ) * v := by dsimp [t]; ring

private lemma sin_sub_mul_cos_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ π / 2) :
    0 ≤ sin u - u * cos u ∧ sin u - u * cos u ≤ u ^ 3 / 3 := by
  have hderiv1 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ sin t - t * cos t) (x * sin x) x := fun x ↦
    ((hasDerivAt_sin x).sub ((hasDerivAt_id' x).mul (hasDerivAt_cos x))).congr_deriv (by ring)
  have hmono1 : MonotoneOn (fun t : ℝ ↦ sin t - t * cos t) (Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop : Continuous _).continuousOn
      (fun x _ ↦ (hderiv1 x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    have hx' := interior_subset hx; rw [(hderiv1 x).deriv]
    exact mul_nonneg hx'.1
      (sin_nonneg_of_nonneg_of_le_pi hx'.1 (hx'.2.trans (hu.trans (by linarith [pi_pos]))))
  have hderiv2 : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3 - (sin t - t * cos t))
      (x * (x - sin x)) x := fun x ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).div_const 3 using 1; ring
    exact (hp.sub (hderiv1 x)).congr_deriv (by ring)
  have hmono2 : MonotoneOn (fun t : ℝ ↦ t ^ 3 / 3 - (sin t - t * cos t)) (Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop : Continuous _).continuousOn
      (fun x _ ↦ (hderiv2 x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    have hx' := interior_subset hx; rw [(hderiv2 x).deriv]
    exact mul_nonneg hx'.1 (sub_nonneg.2 (sin_le hx'.1))
  have h1 := hmono1 ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have h2 := hmono2 ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  simp only [sin_zero, zero_mul, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div] at h1 h2
  exact ⟨h1, by linarith⟩

private lemma one_sub_cos_mul_exp_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ π / 2) :
    0 ≤ 1 - cos u * exp (u ^ 2 / 2) ∧ 1 - cos u * exp (u ^ 2 / 2) ≤ u ^ 4 / 12 + u ^ 6 / 16 := by
  have hd_prod : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ 1 - cos t * exp (t ^ 2 / 2))
      (exp (x ^ 2 / 2) * (sin x - x * cos x)) x := fun x ↦ by
    have hd_e : HasDerivAt (fun t : ℝ ↦ exp (t ^ 2 / 2)) (x * exp (x ^ 2 / 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
        convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
      exact h1.exp.congr_deriv (by ring)
    exact ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_cos x).mul hd_e)).congr_deriv (by ring)
  have hmono1 : MonotoneOn (fun t : ℝ ↦ 1 - cos t * exp (t ^ 2 / 2)) (Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop : Continuous _).continuousOn
      (fun x _ ↦ (hd_prod x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    have hx' := interior_subset hx; rw [(hd_prod x).deriv]
    exact mul_nonneg (exp_pos _).le (sin_sub_mul_cos_bounds hx'.1 (hx'.2.trans hu)).1
  have hd_poly : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ ↦ t ^ 4 / 12 + t ^ 6 / 16 - (1 - cos t * exp (t ^ 2 / 2)))
      (x ^ 3 / 3 + (3 / 8 : ℝ) * x ^ 5 - exp (x ^ 2 / 2) * (sin x - x * cos x)) x := fun x ↦ by
    have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 12) (x ^ 3 / 3) x := by
      convert (hasDerivAt_pow 4 x).div_const 12 using 1; ring
    have h6 : HasDerivAt (fun t : ℝ ↦ t ^ 6 / 16) ((3 / 8 : ℝ) * x ^ 5) x := by
      convert (hasDerivAt_pow 6 x).div_const 16 using 1; ring
    exact (h4.add h6).sub (hd_prod x)
  have hmono2 : MonotoneOn
      (fun t : ℝ ↦ t ^ 4 / 12 + t ^ 6 / 16 - (1 - cos t * exp (t ^ 2 / 2))) (Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (by fun_prop : Continuous _).continuousOn
      (fun x _ ↦ (hd_poly x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    have hx' := interior_subset hx; rw [(hd_poly x).deriv]
    have hv : x ^ 2 / 2 ≤ 5 / 4 := by
      have hpi : π / 2 < 1.58 := by linarith [pi_lt_d4]
      have hxpi : x ≤ 1.58 := (hx'.2.trans hu).trans hpi.le
      nlinarith [hx'.1]
    have hexp := exp_le_one_add_nine_div_four_mul (by positivity : 0 ≤ x ^ 2 / 2) hv
    obtain ⟨hsin0, hsin⟩ := sin_sub_mul_cos_bounds hx'.1 (hx'.2.trans hu)
    have hmul : exp (x ^ 2 / 2) * (sin x - x * cos x) ≤
        (1 + (9 / 4 : ℝ) * (x ^ 2 / 2)) * (x ^ 3 / 3) :=
      mul_le_mul hexp hsin hsin0 (by positivity)
    linarith [show (1 + (9 / 4 : ℝ) * (x ^ 2 / 2)) * (x ^ 3 / 3) =
        x ^ 3 / 3 + (3 / 8 : ℝ) * x ^ 5 by ring]
  have h1 := hmono1 ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have h2 := hmono2 ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  simp only [cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, exp_zero, mul_one, sub_self,
    zero_pow (by norm_num : 4 ≠ 0), zero_pow (by norm_num : 6 ≠ 0), add_zero] at h1 h2
  exact ⟨h1, by linarith⟩

private lemma one_sub_prod_le_sum_one_sub {ι : Type*} (s : Finset ι) {p : ι → ℝ}
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1) :
    1 - ∏ i ∈ s, p i ≤ ∑ i ∈ s, (1 - p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    have hP_le : ∏ j ∈ s, p j ≤ 1 :=
      prod_le_one₀ (fun j hj ↦ hp0 j (mem_insert_of_mem hj))
        (fun j hj ↦ hp1 j (mem_insert_of_mem hj))
    have hih := ih (fun j hj ↦ hp0 j (mem_insert_of_mem hj))
      (fun j hj ↦ hp1 j (mem_insert_of_mem hj))
    nlinarith [hp0 i (mem_insert_self i s), hp1 i (mem_insert_self i s)]

private lemma integrableOn_Ioi_pow_mul_exp_neg_sq_div_two (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * exp (-(t ^ 2 / 2))) (Ioi 0) :=
  ((integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) (s := (k : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) k])).integrableOn (s := Ioi 0)).congr_fun
    (fun t _ ↦ by dsimp only; rw [Real.rpow_natCast]; ring_nf) measurableSet_Ioi

private lemma integral_Ioi_pow_add_two_mul_exp_neg_sq_div_two (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ (k + 2) * exp (-(t ^ 2 / 2)) =
      ((k : ℝ) + 1) * ∫ t in Ioi (0 : ℝ), t ^ k * exp (-(t ^ 2 / 2)) := by
  have hintk := integrableOn_Ioi_pow_mul_exp_neg_sq_div_two k
  have hintk2 := integrableOn_Ioi_pow_mul_exp_neg_sq_div_two (k + 2)
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -(u ^ (k + 1)) * exp (-(u ^ 2 / 2)))
        ((t ^ (k + 2) - ((k : ℝ) + 1) * t ^ k) * exp (-(t ^ 2 / 2))) t := fun t _ ↦ by
    have hd_e : HasDerivAt (fun u : ℝ ↦ exp (-(u ^ 2 / 2))) (-t * exp (-(t ^ 2 / 2))) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-t) t := by
        convert ((hasDerivAt_pow 2 t).div_const 2).neg using 1; ring
      exact h1.exp.congr_deriv (by ring)
    have hd_p : HasDerivAt (fun u : ℝ ↦ -(u ^ (k + 1))) (-(((k : ℝ) + 1) * t ^ k)) t := by
      convert (hasDerivAt_pow (k + 1) t).neg using 1; push_cast; ring
    exact (hd_p.mul hd_e).congr_deriv (by rw [pow_add, pow_one]; ring)
  have htop : Tendsto (fun t : ℝ ↦ -(t ^ (k + 1)) * exp (-(t ^ 2 / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -(t ^ ((k + 1 : ℕ) : ℝ) * exp (-(1 / 2 : ℝ) * t ^ 2)))
        atTop (𝓝 0) := by
      have := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := (1 / 2 : ℝ)) (by norm_num)
        ((k + 1 : ℕ) : ℝ)).tendsto_zero_of_tendsto (tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)))
      simpa using this.neg
    refine h1.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t _ ↦ ?_)
    rw [Real.rpow_natCast]; ring_nf
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((hintk2.sub (hintk.const_mul ((k : ℝ) + 1))).congr_fun
      (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi) htop
  simp only [zero_pow (Nat.succ_ne_zero k), neg_zero, zero_mul, sub_zero] at hftc
  have heq : (fun t : ℝ ↦ (t ^ (k + 2) - ((k : ℝ) + 1) * t ^ k) * exp (-(t ^ 2 / 2))) =
      fun t : ℝ ↦ t ^ (k + 2) * exp (-(t ^ 2 / 2)) -
        ((k : ℝ) + 1) * (t ^ k * exp (-(t ^ 2 / 2))) := by ext t; ring
  rw [heq, integral_sub hintk2 (hintk.const_mul _), integral_const_mul, sub_eq_zero] at hftc
  exact hftc

private lemma sub_prod_cos_div_sq_pt_bounds {ι : Type*} [Fintype ι]
    {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) {m : ℝ} (hm : 0 < m) (hk : ∀ i, |a i| ≤ m)
    {t : ℝ} (ht0 : 0 < t) (htT : t ≤ π / (2 * m)) :
    0 ≤ (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2 ∧
    (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2 ≤
      m ^ 2 / 12 * (t ^ 2 * exp (-(t ^ 2 / 2))) + m ^ 4 / 16 * (t ^ 4 * exp (-(t ^ 2 / 2))) := by
  have harg (i : ι) : |a i * t| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos ht0]
    calc |a i| * t ≤ m * (π / (2 * m)) := mul_le_mul (hk i) htT ht0.le hm.le
      _ = π / 2 := by field_simp [hm.ne']
  have hp_bounds (i : ι) : 0 ≤ cos (a i * t) * exp ((a i * t) ^ 2 / 2) ∧
      cos (a i * t) * exp ((a i * t) ^ 2 / 2) ≤ 1 := by
    rw [← cos_abs, ← sq_abs (a i * t)]
    obtain ⟨h0, h1⟩ := one_sub_cos_mul_exp_bounds (abs_nonneg _) (harg i)
    exact ⟨mul_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg (a i * t), pi_pos],
      harg i⟩) (exp_pos _).le, by linarith⟩
  have hexp_prod : exp (-(t ^ 2 / 2)) = ∏ i, exp (-((a i * t) ^ 2 / 2)) := by
    rw [← exp_sum]; congr 1
    have : ∑ i, -((a i * t) ^ 2 / 2) = -(t ^ 2 / 2) * ∑ i, a i ^ 2 := by
      rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
    rw [this, ha, mul_one]
  have hprod_factor : ∏ i, cos (a i * t) =
      exp (-(t ^ 2 / 2)) * ∏ i, (cos (a i * t) * exp ((a i * t) ^ 2 / 2)) := by
    rw [hexp_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ by
      rw [mul_left_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have hprod_le1 : ∏ i, (cos (a i * t) * exp ((a i * t) ^ 2 / 2)) ≤ 1 :=
    prod_le_one₀ (fun i _ ↦ (hp_bounds i).1) (fun i _ ↦ (hp_bounds i).2)
  have htel := one_sub_prod_le_sum_one_sub univ
    (fun i _ ↦ (hp_bounds i).1) (fun i _ ↦ (hp_bounds i).2)
  have hsum_bd : ∑ i : ι, (1 - cos (a i * t) * exp ((a i * t) ^ 2 / 2)) ≤
      ∑ i : ι, ((a i * t) ^ 4 / 12 + (a i * t) ^ 6 / 16) := by
    refine sum_le_sum fun i _ ↦ ?_
    have h := (one_sub_cos_mul_exp_bounds (abs_nonneg (a i * t)) (harg i)).2
    rwa [cos_abs, sq_abs, show |a i * t| ^ 4 = (a i * t) ^ 4 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs],
      show |a i * t| ^ 6 = (a i * t) ^ 6 by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]] at h
  have hs4 : ∑ i : ι, a i ^ 4 ≤ m ^ 2 := by
    calc ∑ i : ι, a i ^ 4 = ∑ i, a i ^ 2 * a i ^ 2 := sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i, m ^ 2 * a i ^ 2 := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (sq_le_sq.2 (by simpa [abs_of_pos hm] using hk i)) (sq_nonneg _)
      _ = m ^ 2 := by rw [← mul_sum, ha, mul_one]
  have hs6 : ∑ i : ι, a i ^ 6 ≤ m ^ 4 := by
    calc ∑ i : ι, a i ^ 6 = ∑ i, a i ^ 4 * a i ^ 2 := sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i, m ^ 4 * a i ^ 2 := sum_le_sum fun i _ ↦ by
          have h4 : a i ^ 4 ≤ m ^ 4 := by
            rw [show a i ^ 4 = |a i| ^ 4 by
              rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
            exact pow_le_pow_left₀ (abs_nonneg _) (hk i) 4
          exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
      _ = m ^ 4 := by rw [← mul_sum, ha, mul_one]
  have hpoly : ∑ i : ι, ((a i * t) ^ 4 / 12 + (a i * t) ^ 6 / 16) ≤
      m ^ 2 * t ^ 4 / 12 + m ^ 4 * t ^ 6 / 16 := by
    rw [sum_add_distrib, ← sum_div, ← sum_div,
      show ∑ i, (a i * t) ^ 4 = t ^ 4 * ∑ i, a i ^ 4 by
        rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring,
      show ∑ i, (a i * t) ^ 6 = t ^ 6 * ∑ i, a i ^ 6 by
        rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring]
    have := mul_le_mul_of_nonneg_left hs4 (by positivity : 0 ≤ t ^ 4)
    have := mul_le_mul_of_nonneg_left hs6 (by positivity : 0 ≤ t ^ 6)
    linarith
  rw [hprod_factor, ← mul_one_sub]
  refine ⟨div_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.2 hprod_le1)) (sq_nonneg t), ?_⟩
  calc exp (-(t ^ 2 / 2)) * (1 - ∏ i, (cos (a i * t) * exp ((a i * t) ^ 2 / 2))) / t ^ 2
      ≤ exp (-(t ^ 2 / 2)) * (m ^ 2 * t ^ 4 / 12 + m ^ 4 * t ^ 6 / 16) / t ^ 2 := by
        gcongr; exact htel.trans (hsum_bd.trans hpoly)
    _ = m ^ 2 / 12 * (t ^ 2 * exp (-(t ^ 2 / 2))) +
          m ^ 4 / 16 * (t ^ 4 * exp (-(t ^ 2 / 2))) := by field_simp [ht0.ne']

private lemma integral_Ioc_sub_prod_cos_bounds {ι : Type*} [Fintype ι]
    {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) {m : ℝ} (hm : 0 < m) (hk : ∀ i, |a i| ≤ m) :
    let T := π / (2 * m)
    0 ≤ ∫ t in Ioc 0 T, (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2 ∧
    (2 / π) * ∫ t in Ioc 0 T, (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2 ≤
      √(2 / π) * (m ^ 2 / 12 + 3 * m ^ 4 / 16) := by
  intro T
  have hpt : ∀ t ∈ Ioc 0 T, _ := fun t ht ↦ sub_prod_cos_div_sq_pt_bounds ha hm hk ht.1 ht.2
  refine ⟨setIntegral_nonneg measurableSet_Ioc fun t ht ↦ (hpt t ht).1, ?_⟩
  have hint2 := integrableOn_Ioi_pow_mul_exp_neg_sq_div_two 2
  have hint4 := integrableOn_Ioi_pow_mul_exp_neg_sq_div_two 4
  have hrhs_int : IntegrableOn (fun t : ℝ ↦ m ^ 2 / 12 * (t ^ 2 * exp (-(t ^ 2 / 2))) +
      m ^ 4 / 16 * (t ^ 4 * exp (-(t ^ 2 / 2)))) (Ioi 0) :=
    (hint2.const_mul _).add (hint4.const_mul _)
  have hlhs_int : IntegrableOn (fun t : ℝ ↦ (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2)
      (Ioc 0 T) := by
    refine (hrhs_int.mono_set Ioc_subset_Ioi_self).mono' ?_ ?_
    · exact ((Continuous.sub (by fun_prop) (by fun_prop)).continuousOn.div
        (continuous_pow 2).continuousOn fun t ht ↦
          pow_ne_zero 2 (Set.mem_Ioc.1 ht).1.ne').aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (hpt t ht).1]; exact (hpt t ht).2
  have h1 := setIntegral_mono_on hlhs_int (hrhs_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
    fun t ht ↦ (hpt t ht).2
  have h2 := setIntegral_mono_set (s := Ioc 0 T) hrhs_int (ae_of_all _ fun t ↦ by positivity)
    (Eventually.of_forall Ioc_subset_Ioi_self)
  have heval2 : ∫ t in Ioi (0 : ℝ), t ^ 2 * exp (-(t ^ 2 / 2)) = √(π / 2) := by
    have h := integral_Ioi_pow_add_two_mul_exp_neg_sq_div_two 0
    rw [show (0 : ℕ) + 2 = 2 by rfl, Nat.cast_zero, zero_add, one_mul] at h
    simpa [integral_Ioi_exp_neg_sq_div_two] using h
  have heval4 : ∫ t in Ioi (0 : ℝ), t ^ 4 * exp (-(t ^ 2 / 2)) = 3 * √(π / 2) := by
    have h := integral_Ioi_pow_add_two_mul_exp_neg_sq_div_two 2
    rw [heval2] at h; rw [h]; norm_num
  have heval : ∫ t in Ioi (0 : ℝ), (m ^ 2 / 12 * (t ^ 2 * exp (-(t ^ 2 / 2))) +
      m ^ 4 / 16 * (t ^ 4 * exp (-(t ^ 2 / 2)))) = √(π / 2) * (m ^ 2 / 12 + 3 * m ^ 4 / 16) := by
    rw [integral_add (hint2.const_mul _) (hint4.const_mul _), integral_const_mul,
      integral_const_mul, heval2, heval4]; ring
  have h12 : ∫ t in Ioc 0 T, (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2 ≤
      √(π / 2) * (m ^ 2 / 12 + 3 * m ^ 4 / 16) := (h1.trans h2).trans_eq heval
  calc (2 / π) * ∫ t in Ioc 0 T, (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2
      ≤ (2 / π) * (√(π / 2) * (m ^ 2 / 12 + 3 * m ^ 4 / 16)) :=
        mul_le_mul_of_nonneg_left h12 (by positivity)
    _ = √(2 / π) * (m ^ 2 / 12 + 3 * m ^ 4 / 16) := by
        rw [← mul_assoc]; congr 1
        calc (2 / π) * √(π / 2) = √((2 / π) ^ 2) * √(π / 2) := by rw [sqrt_sq (by positivity)]
          _ = √((2 / π) ^ 2 * (π / 2)) := (sqrt_mul (by positivity) _).symm
          _ = √(2 / π) := by congr 1; field_simp

private lemma integrableOn_Ioi_exp_neg_sq_div_two_div_sq {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ ↦ exp (-(t ^ 2 / 2)) / t ^ 2) (Ioi T) :=
  integrableOn_Ioi_abs_bdd_div_pow (by fun_prop) (fun t ↦ by
    rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) le_rfl hT

private lemma integrableOn_Ioi_prod_abs_cos_div_sq {ι : Type*} [Fintype ι] (a : ι → ℝ)
    {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t : ℝ ↦ (∏ i, |cos (a i * t)|) / t ^ 2) (Ioi T) :=
  integrableOn_Ioi_abs_bdd_div_pow (by fun_prop) (fun _ ↦ by
    rw [abs_of_nonneg (prod_nonneg fun _ _ ↦ abs_nonneg _)]
    exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ abs_cos_le_one _) le_rfl hT

private lemma integral_Ioi_exp_neg_sq_div_two_div_sq_le {T : ℝ} (hT : 0 < T) :
    ∫ t in Ioi T, exp (-(t ^ 2 / 2)) / t ^ 2 ≤ exp (-(T ^ 2 / 2)) / T ^ 3 := by
  have hint1 := integrableOn_Ioi_exp_neg_sq_div_two_div_sq hT
  have hint2 : IntegrableOn (fun t : ℝ ↦ (t / T ^ 3) * exp (-(t ^ 2 / 2))) (Ioi T) :=
    ((integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).integrableOn
      (s := Ioi T)).const_mul (T ^ 3)⁻¹ |>.congr (Eventually.of_forall fun t ↦ by dsimp; ring_nf)
  have hle : ∫ t in Ioi T, exp (-(t ^ 2 / 2)) / t ^ 2 ≤
      ∫ t in Ioi T, (t / T ^ 3) * exp (-(t ^ 2 / 2)) := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun t ht ↦ ?_
    have hT3 : T ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hT.le ht.le 3
    rw [div_eq_mul_inv, mul_comm (exp _)]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    rw [← one_div, div_le_div_iff₀ (sq_pos_of_pos (hT.trans ht)) (pow_pos hT 3)]
    nlinarith [sq_nonneg t]
  have hderiv : ∀ t ∈ Ici T,
      HasDerivAt (fun u : ℝ ↦ -(exp (-(u ^ 2 / 2)) / T ^ 3)) ((t / T ^ 3) * exp (-(t ^ 2 / 2))) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-t) t := by
        convert ((hasDerivAt_pow 2 t).div_const 2).neg using 1; ring
      exact ((h1.exp.div_const (T ^ 3)).neg).congr_deriv (by ring)
  have htop : Tendsto (fun t : ℝ ↦ -(exp (-(t ^ 2 / 2)) / T ^ 3)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ exp (-(1 / 2 : ℝ) * t ^ 2)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
        (by norm_num : -(1 / 2 : ℝ) < 0))
    simpa using ((h1.div_const (T ^ 3)).neg).congr fun t ↦ by ring_nf
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint2 htop
  rw [zero_sub, neg_neg] at hftc; linarith

/-! ### Section 3: Trigonometric tail bounds and multi-factor Hölder estimates -/

private lemma integral_Ioi_cos_mul_div_sq_eq {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hsin : sin (c * a) = 0) :
    ∫ s in Ioi a, cos (c * s) / s ^ 2 = (2 / c) * ∫ s in Ioi a, sin (c * s) / s ^ 3 := by
  have hint2 := integrableOn_Ioi_abs_bdd_div_pow (f := fun s ↦ cos (c * s)) (by fun_prop)
    (fun _ ↦ abs_cos_le_one _) (n := 2) le_rfl ha
  have hint3 := integrableOn_Ioi_abs_bdd_div_pow (f := fun s ↦ sin (c * s)) (by fun_prop)
    (fun _ ↦ abs_sin_le_one _) (n := 3) (by omega) ha
  have hderiv : ∀ s ∈ Ici a,
      HasDerivAt (fun u : ℝ ↦ sin (c * u) / (c * u ^ 2))
        (cos (c * s) / s ^ 2 - (2 / c) * (sin (c * s) / s ^ 3)) s := fun s hs ↦ by
    have hs0 : s ≠ 0 := (ha.trans_le hs).ne'
    have hnum : HasDerivAt (fun u : ℝ ↦ sin (c * u)) (c * cos (c * s)) s :=
      (((hasDerivAt_id' s).const_mul c).sin).congr_deriv (by ring)
    have hden : HasDerivAt (fun u : ℝ ↦ c * u ^ 2) (2 * c * s) s := by
      convert (hasDerivAt_pow 2 s).const_mul c using 1; ring
    exact (hnum.div hden (by positivity)).congr_deriv (by field_simp [hc.ne', hs0])
  have htop : Tendsto (fun s : ℝ ↦ sin (c * s) / (c * s ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using ((tendsto_const_nhds (x := c⁻¹)).div_atTop
        (tendsto_pow_atTop two_ne_zero)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < c * s ^ 2)]
    calc |sin (c * s)| / (c * s ^ 2) ≤ 1 / (c * s ^ 2) :=
          div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)
      _ = c⁻¹ / s ^ 2 := by rw [← div_div, one_div]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((hint2.sub (hint3.const_mul (2 / c))).congr_fun (fun _ _ ↦ rfl) measurableSet_Ioi) htop
  rw [hsin, zero_div, sub_zero, integral_sub hint2 (hint3.const_mul (2 / c)),
    integral_const_mul, sub_eq_zero] at hftc
  exact hftc

private lemma integral_Ioi_sin_mul_div_cube_le {c a : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hcos : cos (c * a) = 1) :
    ∫ s in Ioi a, sin (c * s) / s ^ 3 ≤ 2 / (c * a ^ 3) := by
  have hint3 := integrableOn_Ioi_abs_bdd_div_pow (f := fun s ↦ sin (c * s)) (by fun_prop)
    (fun _ ↦ abs_sin_le_one _) (n := 3) (by omega) ha
  have hint4 := integrableOn_Ioi_abs_bdd_div_pow (f := fun s ↦ cos (c * s)) (by fun_prop)
    (fun _ ↦ abs_cos_le_one _) (n := 4) (by omega) ha
  have hderiv : ∀ s ∈ Ici a,
      HasDerivAt (fun u : ℝ ↦ -(cos (c * u) / (c * u ^ 3)))
        (sin (c * s) / s ^ 3 + (3 / c) * (cos (c * s) / s ^ 4)) s := fun s hs ↦ by
    have hs0 : s ≠ 0 := (ha.trans_le hs).ne'
    have hnum : HasDerivAt (fun u : ℝ ↦ cos (c * u)) (-c * sin (c * s)) s :=
      (((hasDerivAt_id' s).const_mul c).cos).congr_deriv (by ring)
    have hden : HasDerivAt (fun u : ℝ ↦ c * u ^ 3) (3 * c * s ^ 2) s := by
      convert (hasDerivAt_pow 3 s).const_mul c using 1; ring
    exact ((hnum.div hden (by positivity)).neg).congr_deriv (by field_simp [hc.ne', hs0]; ring)
  have htop : Tendsto (fun s : ℝ ↦ -(cos (c * s) / (c * s ^ 3))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using ((tendsto_const_nhds (x := c⁻¹)).div_atTop
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0))))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s _
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos (by positivity : 0 < c * s ^ 3)]
    calc |cos (c * s)| / (c * s ^ 3) ≤ 1 / (c * s ^ 3) :=
          div_le_div_of_nonneg_right (abs_cos_le_one _) (by positivity)
      _ = c⁻¹ / s ^ 3 := by rw [← div_div, one_div]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    ((hint3.add (hint4.const_mul (3 / c))).congr_fun (fun _ _ ↦ rfl) measurableSet_Ioi) htop
  rw [hcos, zero_sub, neg_neg, integral_add hint3 (hint4.const_mul (3 / c)),
    integral_const_mul] at hftc
  have h4_bd : -(∫ s in Ioi a, cos (c * s) / s ^ 4) ≤ 1 / (3 * a ^ 3) := by
    have hnorm_le : |∫ s in Ioi a, cos (c * s) / s ^ 4| ≤
        ∫ s in Ioi a, |cos (c * s) / s ^ 4| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f := fun s : ℝ ↦ cos (c * s) / s ^ 4) (μ := volume.restrict (Ioi a))
    have hint4_abs : IntegrableOn (fun s : ℝ ↦ |cos (c * s) / s ^ 4|) (Ioi a) := hint4.norm
    calc -(∫ s in Ioi a, cos (c * s) / s ^ 4) ≤ |∫ s in Ioi a, cos (c * s) / s ^ 4| := neg_le_abs _
      _ ≤ ∫ s in Ioi a, |cos (c * s) / s ^ 4| := hnorm_le
      _ ≤ ∫ s in Ioi a, (1 : ℝ) / s ^ 4 := by
          refine setIntegral_mono_on hint4_abs
            (integrableOn_Ioi_inv_pow (by omega) ha) measurableSet_Ioi fun s hs ↦ ?_
          rw [abs_div, abs_of_pos (pow_pos (ha.trans hs) 4)]
          exact div_le_div_of_nonneg_right (abs_cos_le_one _) (pow_nonneg (ha.trans hs).le 4)
      _ = 1 / (3 * a ^ 3) := by simpa using integral_Ioi_inv_pow (n := 4) (by omega) ha
  have hmul := mul_le_mul_of_nonneg_left h4_bd (by positivity : 0 ≤ 3 / c)
  rw [mul_neg, show (3 / c) * (1 / (3 * a ^ 3)) = 1 / (c * a ^ 3) by field_simp [hc.ne']] at hmul
  linarith [show 1 / (c * a ^ 3) + 1 / (c * a ^ 3) = 2 / (c * a ^ 3) by ring]

private lemma integral_Ioi_pi_div_two_cos_two_mul_div_sq_le :
    (1 / 2 : ℝ) * ∫ s in Ioi (π / 2), cos (2 * s) / s ^ 2 ≤ -(37 / (108 * π ^ 3)) := by
  have hint3 := integrableOn_Ioi_abs_bdd_div_pow (f := fun s ↦ sin (2 * s)) (by fun_prop)
    (fun _ ↦ abs_sin_le_one _) (n := 3) (by omega) pi_div_two_pos
  rw [integral_Ioi_cos_mul_div_sq_eq two_pos pi_div_two_pos
    (by rw [show 2 * (π / 2) = π by ring, sin_pi]), show (2 : ℝ) / 2 = 1 by norm_num, one_mul]
  have hsplit : ∫ s in Ioi (π / 2), sin (2 * s) / s ^ 3 =
      ((∫ s in (π / 2)..(3 * π / 4), sin (2 * s) / s ^ 3) +
        (∫ s in (3 * π / 4)..π, sin (2 * s) / s ^ 3)) + ∫ s in Ioi π, sin (2 * s) / s ^ 3 := by
    have h1 : (π / 2 : ℝ) ≤ π := by linarith [pi_pos]
    have h2 : (π / 2 : ℝ) ≤ 3 * π / 4 := by linarith [pi_pos]
    have h3 : (3 * π / 4 : ℝ) ≤ π := by linarith [pi_pos]
    rw [← Ioc_union_Ioi_eq_Ioi h1,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint3.mono_set Ioc_subset_Ioi_self) (hint3.mono_set (Ioi_subset_Ioi h1)),
      ← intervalIntegral.integral_of_le h1,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2).2
          (hint3.mono_set Ioc_subset_Ioi_self))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le h3).2
          (hint3.mono_set ((Ioc_subset_Ioc_left h2).trans Ioc_subset_Ioi_self)))]
  have hpiece : ∀ a b : ℝ, π / 2 ≤ a → a ≤ b → b ≤ π →
      ∫ s in a..b, sin (2 * s) / s ^ 3 ≤ (-cos (2 * b) + cos (2 * a)) / (2 * b ^ 3) := by
    intro a b ha hab hb
    have hb0 : 0 < b := lt_of_lt_of_le pi_div_two_pos (ha.trans hab)
    have hint_l : IntervalIntegrable (fun s : ℝ ↦ sin (2 * s) / s ^ 3) volume a b :=
      ((by fun_prop : Continuous fun s : ℝ ↦ sin (2 * s)).continuousOn.div
        (continuous_pow 3).continuousOn fun s hs ↦ pow_ne_zero 3 (lt_of_lt_of_le pi_div_two_pos
          (ha.trans (uIcc_of_le hab ▸ hs).1)).ne').intervalIntegrable
    have hmono : ∫ s in a..b, sin (2 * s) / s ^ 3 ≤
        ∫ s in a..b, (1 / b ^ 3) * sin (2 * s) := by
      refine intervalIntegral.integral_mono_on hab hint_l
        ((by fun_prop : Continuous _).intervalIntegrable a b) fun s hs ↦ ?_
      have hsin_np : sin (2 * s) ≤ 0 := by
        have := sin_nonneg_of_nonneg_of_le_pi (by linarith [ha, hs.1] : 0 ≤ 2 * s - π)
          (by linarith [hb, hs.2] : 2 * s - π ≤ π)
        rwa [sin_sub_pi, neg_nonneg] at this
      have hs0 : 0 < s := lt_of_lt_of_le pi_div_two_pos (ha.trans hs.1)
      rw [div_eq_mul_inv, mul_comm (sin _), ← one_div]
      exact mul_le_mul_of_nonpos_right
        (one_div_le_one_div_of_le (pow_pos hs0 3) (pow_le_pow_left₀ hs0.le hs.2 3)) hsin_np
    have hderiv : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ -(cos (2 * u) / 2)) (sin (2 * s)) s := fun s ↦
      ((((hasDerivAt_id' s).const_mul 2).cos).div_const 2).neg.congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      ((by fun_prop : Continuous fun s : ℝ ↦ sin (2 * s)).intervalIntegrable a b)
    rw [intervalIntegral.integral_const_mul, hftc] at hmono
    exact hmono.trans_eq (by ring)
  have h1 := hpiece (π / 2) (3 * π / 4) le_rfl (by linarith [pi_pos]) (by linarith [pi_pos])
  have h2 := hpiece (3 * π / 4) π (by linarith [pi_pos]) (by linarith [pi_pos]) le_rfl
  rw [show 2 * (π / 2) = π by ring, show 2 * (3 * π / 4) = π / 2 + π by ring,
    cos_pi, cos_add_pi, cos_pi_div_two] at h1
  rw [show 2 * (3 * π / 4) = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, cos_two_pi] at h2
  have h3 := integral_Ioi_sin_mul_div_cube_le two_pos pi_pos (by simp [cos_two_pi])
  rw [hsplit]
  have h1' : ∫ s in (π / 2)..(3 * π / 4), sin (2 * s) / s ^ 3 ≤ -(32 / (27 * π ^ 3)) :=
    h1.trans_eq (by ring)
  have h2' : ∫ s in (3 * π / 4)..π, sin (2 * s) / s ^ 3 ≤ -(1 / (2 * π ^ 3)) :=
    h2.trans_eq (by ring)
  have h3' : ∫ s in Ioi π, sin (2 * s) / s ^ 3 ≤ 1 / π ^ 3 := h3.trans_eq (by ring)
  have htot := add_le_add (add_le_add h1' h2') h3'
  have hmul := mul_le_mul_of_nonneg_left htot (by norm_num : (0 : ℝ) ≤ 1 / 2)
  exact hmul.trans_eq (by ring)

private lemma integral_Ioi_pi_div_two_cos_sq_div_sq_le :
    (2 / π) * ∫ s in Ioi (π / 2), cos s ^ 2 / s ^ 2 ≤ 196 / 1000 := by
  have heq : (fun s : ℝ ↦ cos s ^ 2 / s ^ 2) =
      fun s : ℝ ↦ (1 / 2 : ℝ) * (1 / s ^ 2) + (1 / 2 : ℝ) * (cos (2 * s) / s ^ 2) := by
    ext s; rw [cos_two_mul]; ring
  have hi1 : IntegrableOn (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 / s ^ 2)) (Ioi (π / 2)) :=
    (integrableOn_Ioi_inv_pow le_rfl pi_div_two_pos).const_mul (1 / 2 : ℝ)
  have hi2 : IntegrableOn (fun s : ℝ ↦ (1 / 2 : ℝ) * (cos (2 * s) / s ^ 2)) (Ioi (π / 2)) :=
    (integrableOn_Ioi_abs_bdd_div_pow (f := fun s ↦ cos (2 * s)) (by fun_prop)
      (fun _ ↦ abs_cos_le_one _) le_rfl pi_div_two_pos).const_mul (1 / 2 : ℝ)
  rw [heq, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_Ioi_inv_pow le_rfl pi_div_two_pos]
  have hterm1 : (1 / 2 : ℝ) * (1 / (((2 - 1 : ℕ) : ℝ) * (π / 2) ^ (2 - 1))) = 1 / π := by
    norm_num; ring
  have hsum : (1 / 2 : ℝ) * (1 / (((2 - 1 : ℕ) : ℝ) * (π / 2) ^ (2 - 1))) +
      (1 / 2 : ℝ) * ∫ s in Ioi (π / 2), cos (2 * s) / s ^ 2 ≤ 1 / π - 37 / (108 * π ^ 3) := by
    rw [hterm1]; linarith [integral_Ioi_pi_div_two_cos_two_mul_div_sq_le]
  have hmul : (2 / π) * ((1 / 2 : ℝ) * (1 / (((2 - 1 : ℕ) : ℝ) * (π / 2) ^ (2 - 1))) +
      (1 / 2 : ℝ) * ∫ s in Ioi (π / 2), cos (2 * s) / s ^ 2) ≤
      (2 * π ^ 2 - 37 / 54) / π ^ 4 :=
    (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 / π)).trans_eq
      (by field_simp [pi_ne_zero]; ring)
  refine hmul.trans ?_
  rw [div_le_iff₀ (pow_pos pi_pos 4)]
  have hpi_lo := pi_gt_d4; have hpi_hi := pi_lt_d4
  have hpi2 : π ^ 2 ≤ 3.1416 ^ 2 := pow_le_pow_left₀ pi_pos.le hpi_hi.le 2
  have hpi4 : 3.1415 ^ 4 ≤ π ^ 4 := pow_le_pow_left₀ (by norm_num) hpi_lo.le 4
  nlinarith

private lemma integral_Ioi_pi_div_two_cos_pow_four_div_sq_le :
    (2 / π) * ∫ s in Ioi (π / 2), cos s ^ 4 / s ^ 2 ≤ 1502 / 10000 := by
  have hcos4_id (s : ℝ) : cos s ^ 4 = 3 / 8 + cos (2 * s) / 2 + cos (4 * s) / 8 := by
    have h2 : cos (2 * s) = 2 * cos s ^ 2 - 1 := cos_two_mul s
    have h4 : cos (4 * s) = 2 * cos (2 * s) ^ 2 - 1 := by
      rw [show 4 * s = 2 * (2 * s) by ring]; exact cos_two_mul (2 * s)
    rw [h4, h2]; ring
  have heq : (fun s : ℝ ↦ cos s ^ 4 / s ^ 2) = fun s : ℝ ↦
      (3 / 8 : ℝ) * (1 / s ^ 2) +
        ((1 / 2 : ℝ) * (cos (2 * s) / s ^ 2) + (1 / 8 : ℝ) * (cos (4 * s) / s ^ 2)) := by
    ext s; rw [hcos4_id]; ring
  have hi1 : IntegrableOn (fun s : ℝ ↦ (3 / 8 : ℝ) * (1 / s ^ 2)) (Ioi (π / 2)) :=
    (integrableOn_Ioi_inv_pow le_rfl pi_div_two_pos).const_mul (3 / 8 : ℝ)
  have hi2 : IntegrableOn (fun s : ℝ ↦ (1 / 2 : ℝ) * (cos (2 * s) / s ^ 2)) (Ioi (π / 2)) :=
    (integrableOn_Ioi_abs_bdd_div_pow (f := fun s ↦ cos (2 * s)) (by fun_prop)
      (fun _ ↦ abs_cos_le_one _) le_rfl pi_div_two_pos).const_mul (1 / 2 : ℝ)
  have hi4 : IntegrableOn (fun s : ℝ ↦ (1 / 8 : ℝ) * (cos (4 * s) / s ^ 2)) (Ioi (π / 2)) :=
    (integrableOn_Ioi_abs_bdd_div_pow (f := fun s ↦ cos (4 * s)) (by fun_prop)
      (fun _ ↦ abs_cos_le_one _) le_rfl pi_div_two_pos).const_mul (1 / 8 : ℝ)
  have hi24 : IntegrableOn (fun s : ℝ ↦
      (1 / 2 : ℝ) * (cos (2 * s) / s ^ 2) + (1 / 8 : ℝ) * (cos (4 * s) / s ^ 2))
      (Ioi (π / 2)) := hi2.add hi4
  rw [heq, integral_add hi1 hi24, integral_add hi2 hi4, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_Ioi_inv_pow le_rfl pi_div_two_pos]
  have hc2 := integral_Ioi_pi_div_two_cos_two_mul_div_sq_le
  have hc4 : (1 / 8 : ℝ) * ∫ s in Ioi (π / 2), cos (4 * s) / s ^ 2 ≤ 1 / (4 * π ^ 3) := by
    rw [integral_Ioi_cos_mul_div_sq_eq (by norm_num : (0 : ℝ) < 4) pi_div_two_pos
      (by rw [show 4 * (π / 2) = 2 * π by ring, sin_two_pi])]
    have h4 := integral_Ioi_sin_mul_div_cube_le (by norm_num : (0 : ℝ) < 4) pi_div_two_pos
      (by rw [show 4 * (π / 2) = 2 * π by ring, cos_two_pi])
    calc (1 / 8 : ℝ) * ((2 / 4 : ℝ) * ∫ s in Ioi (π / 2), sin (4 * s) / s ^ 3)
        ≤ (1 / 8 : ℝ) * ((2 / 4 : ℝ) * (2 / (4 * (π / 2) ^ 3))) := by gcongr
      _ = 1 / (4 * π ^ 3) := by ring
  have hterm1 : (3 / 8 : ℝ) * (1 / (((2 - 1 : ℕ) : ℝ) * (π / 2) ^ (2 - 1))) = 3 / (4 * π) := by
    norm_num; ring
  have hsum : (3 / 8 : ℝ) * (1 / (((2 - 1 : ℕ) : ℝ) * (π / 2) ^ (2 - 1))) +
      (((1 / 2 : ℝ) * ∫ s in Ioi (π / 2), cos (2 * s) / s ^ 2) +
        (1 / 8 : ℝ) * ∫ s in Ioi (π / 2), cos (4 * s) / s ^ 2) ≤
      3 / (4 * π) - 5 / (54 * π ^ 3) := by
    rw [hterm1]
    have h24 : ((1 / 2 : ℝ) * ∫ s in Ioi (π / 2), cos (2 * s) / s ^ 2) +
        (1 / 8 : ℝ) * ∫ s in Ioi (π / 2), cos (4 * s) / s ^ 2 ≤
        -(37 / (108 * π ^ 3)) + 1 / (4 * π ^ 3) := add_le_add hc2 hc4
    have hsimp : -(37 / (108 * π ^ 3)) + 1 / (4 * π ^ 3) = -(5 / (54 * π ^ 3)) := by ring
    linarith
  have hmul : (2 / π) * ((3 / 8 : ℝ) * (1 / (((2 - 1 : ℕ) : ℝ) * (π / 2) ^ (2 - 1))) +
      (((1 / 2 : ℝ) * ∫ s in Ioi (π / 2), cos (2 * s) / s ^ 2) +
        (1 / 8 : ℝ) * ∫ s in Ioi (π / 2), cos (4 * s) / s ^ 2)) ≤
      (3 / 2 * π ^ 2 - 5 / 27) / π ^ 4 :=
    (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 / π)).trans_eq
      (by field_simp [pi_ne_zero]; ring)
  refine hmul.trans ?_
  rw [div_le_iff₀ (pow_pos pi_pos 4)]
  have hpi_lo := pi_gt_d4; have hpi_hi := pi_lt_d4
  have hpi2 : π ^ 2 ≤ 3.1416 ^ 2 := pow_le_pow_left₀ pi_pos.le hpi_hi.le 2
  have hpi4 : 3.1415 ^ 4 ≤ π ^ 4 := pow_le_pow_left₀ (by norm_num) hpi_lo.le 4
  nlinarith

private lemma integrableOn_Ioi_abs_cos_rpow_div_sq {b c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ ↦ |cos s| ^ (1 / b ^ 2) / s ^ 2) (Ioi c) :=
  integrableOn_Ioi_abs_bdd_div_pow
    ((continuous_abs.comp continuous_cos).rpow_const fun _ ↦ Or.inr (by positivity))
    (fun s ↦ by
      rw [Function.comp_apply, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_one (abs_nonneg _) (abs_cos_le_one s) (by positivity)) le_rfl hc

private lemma single_factor_tail_pi_div_two_le {m b : ℝ} (hb0 : 0 < b) (hbm : b ≤ m)
    (k : ℕ) (hk_exp : ((2 * k : ℕ) : ℝ) ≤ 1 / m ^ 2) :
    (2 / π) * (b * ∫ s in Ioi (π / 2), |cos s| ^ (1 / b ^ 2) / s ^ 2) ≤
      b * ((2 / π) * ∫ s in Ioi (π / 2), cos s ^ (2 * k) / s ^ 2) := by
  have hpb : ((2 * k : ℕ) : ℝ) ≤ 1 / b ^ 2 :=
    hk_exp.trans (one_div_le_one_div_of_le (sq_pos_of_pos hb0) (pow_le_pow_left₀ hb0.le hbm 2))
  have hint_b := integrableOn_Ioi_abs_cos_rpow_div_sq (b := b) pi_div_two_pos
  have hint_p := integrableOn_Ioi_abs_bdd_div_pow (f := fun s ↦ cos s ^ (2 * k)) (by fun_prop)
    (fun s ↦ by
      rw [abs_of_nonneg (by rw [pow_mul]; positivity), pow_mul]
      exact pow_le_one₀ (sq_nonneg _) (cos_sq_le_one s)) le_rfl pi_div_two_pos
  have hmono : ∫ s in Ioi (π / 2), |cos s| ^ (1 / b ^ 2) / s ^ 2 ≤
      ∫ s in Ioi (π / 2), cos s ^ (2 * k) / s ^ 2 := by
    refine setIntegral_mono_on hint_b hint_p measurableSet_Ioi fun s _ ↦ ?_
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg s)
    calc |cos s| ^ (1 / b ^ 2) ≤ |cos s| ^ ((2 * k : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (abs_cos_le_one s) (by positivity) hpb
      _ = |cos s| ^ (2 * k) := Real.rpow_natCast _ _
      _ = (|cos s| ^ 2) ^ k := pow_mul _ 2 k
      _ = (cos s ^ 2) ^ k := by rw [sq_abs]
      _ = cos s ^ (2 * k) := (pow_mul _ 2 k).symm
  calc (2 / π) * (b * ∫ s in Ioi (π / 2), |cos s| ^ (1 / b ^ 2) / s ^ 2)
      = b * ((2 / π) * ∫ s in Ioi (π / 2), |cos s| ^ (1 / b ^ 2) / s ^ 2) := by ring
    _ ≤ b * ((2 / π) * ∫ s in Ioi (π / 2), cos s ^ (2 * k) / s ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by positivity)) hb0.le

private lemma single_factor_tail_Ioc_small_b {m b : ℝ} (hm0 : 0 < m) (hb0 : 0 < b) :
    let T := π / (2 * m)
    (2 / π) * (b * ∫ s in Ioc (b * T) (π / 2), |cos s| ^ (1 / b ^ 2) / s ^ 2) ≤
      (2 / π) * (exp (-(T ^ 2 / 2)) / T ^ 3) := by
  intro T
  have hT_pos : 0 < T := by positivity
  have hbT_pos : 0 < b * T := mul_pos hb0 hT_pos
  have hint_all := integrableOn_Ioi_abs_cos_rpow_div_sq (b := b) hbT_pos
  have hexp_int : IntegrableOn (fun s : ℝ ↦ exp (-((s / b) ^ 2 / 2)) / s ^ 2) (Ioi (b * T)) :=
    integrableOn_Ioi_abs_bdd_div_pow (by fun_prop) (fun s ↦ by
      rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
      le_rfl hbT_pos
  have h1 : ∫ s in Ioc (b * T) (π / 2), |cos s| ^ (1 / b ^ 2) / s ^ 2 ≤
      ∫ s in Ioc (b * T) (π / 2), exp (-((s / b) ^ 2 / 2)) / s ^ 2 := by
    refine setIntegral_mono_on (hint_all.mono_set Ioc_subset_Ioi_self)
      (hexp_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun s hs ↦ ?_
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg s)
    have hcos_nn : 0 ≤ cos s :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hbT_pos.trans hs.1, pi_pos], hs.2⟩
    have hcos_le : cos s ≤ exp (-(s ^ 2 / 2)) := by
      have := (one_sub_cos_mul_exp_bounds (hbT_pos.trans hs.1).le hs.2).1
      calc cos s = (cos s * exp (s ^ 2 / 2)) * exp (-(s ^ 2 / 2)) := by
            rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
        _ ≤ 1 * exp (-(s ^ 2 / 2)) := mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
        _ = exp (-(s ^ 2 / 2)) := one_mul _
    rw [abs_of_nonneg hcos_nn]
    calc cos s ^ (1 / b ^ 2) ≤ (exp (-(s ^ 2 / 2))) ^ (1 / b ^ 2) :=
          Real.rpow_le_rpow hcos_nn hcos_le (by positivity)
      _ = exp (-((s / b) ^ 2 / 2)) := by rw [← exp_mul]; congr 1; field_simp [hb0.ne']
  have h2 := setIntegral_mono_set (s := Ioc (b * T) (π / 2)) hexp_int
    (ae_of_all _ fun s ↦ by positivity) (Eventually.of_forall Ioc_subset_Ioi_self)
  have h3 : b * ∫ s in Ioi (b * T), exp (-((s / b) ^ 2 / 2)) / s ^ 2 =
      ∫ t in Ioi T, exp (-(t ^ 2 / 2)) / t ^ 2 := by
    have hchg := integral_Ioi_comp_mul_left (fun s : ℝ ↦ exp (-((s / b) ^ 2 / 2)) / s ^ 2) T hb0
    have heq : (fun t : ℝ ↦ exp (-((b * t / b) ^ 2 / 2)) / (b * t) ^ 2) =
        fun t : ℝ ↦ (b ^ 2)⁻¹ * (exp (-(t ^ 2 / 2)) / t ^ 2) := by
      ext t; rw [mul_div_cancel_left₀ _ hb0.ne']; ring
    rw [heq, integral_const_mul] at hchg
    have hmul := congrArg (fun z : ℝ ↦ b ^ 2 * z) hchg
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hb0.ne'), one_mul,
      ← mul_assoc, show b ^ 2 * b⁻¹ = b by field_simp [hb0.ne']] at hmul
    exact hmul.symm
  have h4 : b * ∫ s in Ioc (b * T) (π / 2), |cos s| ^ (1 / b ^ 2) / s ^ 2 ≤
      exp (-(T ^ 2 / 2)) / T ^ 3 :=
    (mul_le_mul_of_nonneg_left (h1.trans h2) hb0.le).trans_eq h3 |>.trans
      (integral_Ioi_exp_neg_sq_div_two_div_sq_le hT_pos)
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

private lemma single_factor_tail_Ioc_large_b {m b : ℝ} (hm0 : 0 < m) (hb0 : 0 < b) (hbm : b ≤ m)
    (hb_gt : (5 / 6 : ℝ) * m < b) (k : ℕ) (hk_exp : ((2 * k : ℕ) : ℝ) ≤ 1 / m ^ 2) :
    let T := π / (2 * m)
    (2 / π) * (b * ∫ s in Ioc (b * T) (π / 2), |cos s| ^ (1 / b ^ 2) / s ^ 2) ≤
      m * ((2 / π) * (((π / 12) ^ (2 * k + 1) / ((2 * k : ℝ) + 1)) / (5 * π / 12) ^ 2)) := by
  intro T
  have hT_pos : 0 < T := by positivity
  have hbT_pos : 0 < b * T := mul_pos hb0 hT_pos
  have hbT_gt : (5 * π / 12 : ℝ) < b * T :=
    (show (5 * π / 12 : ℝ) = ((5 / 6 : ℝ) * m) * T by dsimp [T]; field_simp [hm0.ne']; ring
      ).symm ▸ mul_lt_mul_of_pos_right hb_gt hT_pos
  have hpb : ((2 * k : ℕ) : ℝ) ≤ 1 / b ^ 2 :=
    hk_exp.trans (one_div_le_one_div_of_le (sq_pos_of_pos hb0) (pow_le_pow_left₀ hb0.le hbm 2))
  have hint_all := integrableOn_Ioi_abs_cos_rpow_div_sq (b := b) hbT_pos
  have hint_diff : IntervalIntegrable (fun s : ℝ ↦ (π / 2 - s) ^ (2 * k))
      volume (5 * π / 12) (π / 2) :=
    (by fun_prop : Continuous fun s : ℝ ↦ (π / 2 - s) ^ (2 * k)).intervalIntegrable _ _
  have hleft_int : IntegrableOn (fun s : ℝ ↦ (π / 2 - s) ^ (2 * k) / (5 * π / 12) ^ 2)
      (Ioc (5 * π / 12) (π / 2)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])).1 (hint_diff.div_const _)
  have ha_sub : Ioc (b * T) (π / 2) ⊆ Ioc (5 * π / 12) (π / 2) := Ioc_subset_Ioc_left hbT_gt.le
  have h_mono : ∫ s in Ioc (b * T) (π / 2), |cos s| ^ (1 / b ^ 2) / s ^ 2 ≤
      ∫ s in Ioc (b * T) (π / 2), (π / 2 - s) ^ (2 * k) / (5 * π / 12) ^ 2 := by
    refine setIntegral_mono_on (hint_all.mono_set Ioc_subset_Ioi_self)
      (hleft_int.mono_set ha_sub) measurableSet_Ioc fun s hs ↦ ?_
    have hcos_nn : 0 ≤ cos s :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hbT_pos.trans hs.1, pi_pos], hs.2⟩
    have hcos_bd : cos s ≤ π / 2 - s := by
      rw [← sin_pi_div_two_sub]; exact sin_le (sub_nonneg.2 hs.2)
    have hpow_bd : |cos s| ^ (1 / b ^ 2) ≤ (π / 2 - s) ^ (2 * k) := by
      rw [abs_of_nonneg hcos_nn]
      calc cos s ^ (1 / b ^ 2) ≤ cos s ^ ((2 * k : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' hcos_nn (cos_le_one s) (by positivity) hpb
        _ = cos s ^ (2 * k) := Real.rpow_natCast _ _
        _ ≤ (π / 2 - s) ^ (2 * k) := pow_le_pow_left₀ hcos_nn hcos_bd (2 * k)
    exact div_le_div₀ (pow_nonneg (sub_nonneg.2 hs.2) _) hpow_bd (by positivity)
      (pow_le_pow_left₀ (by positivity) (hbT_gt.trans hs.1).le 2)
  have h_set := setIntegral_mono_set hleft_int
    (ae_of_all _ fun s ↦ by
      have hsq : 0 ≤ ((π / 2 - s) ^ 2) ^ k := by positivity
      rw [← pow_mul] at hsq; exact div_nonneg hsq (by positivity)) ha_sub.eventuallySubset
  have h_eval : ∫ s in Ioc (5 * π / 12) (π / 2), (π / 2 - s) ^ (2 * k) / (5 * π / 12) ^ 2 =
      ((π / 12) ^ (2 * k + 1) / ((2 * k : ℝ) + 1)) / (5 * π / 12) ^ 2 := by
    rw [← intervalIntegral.integral_of_le (by linarith [pi_pos] : 5 * π / 12 ≤ π / 2),
      intervalIntegral.integral_div]
    congr 1
    have hF : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ -((π / 2 - u) ^ (2 * k + 1)) / ((2 * k : ℝ) + 1))
        ((π / 2 - s) ^ (2 * k)) s := fun s ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ π / 2 - u) (-1) s :=
        ((hasDerivAt_const s (π / 2)).sub (hasDerivAt_id' s)).congr_deriv (by ring)
      refine (((hlin.pow (2 * k + 1)).neg).div_const ((2 * k : ℝ) + 1)).congr_deriv ?_
      have hk0 : (2 * k : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.add_sub_cancel]; push_cast; field_simp [hk0]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s) hint_diff]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero (2 * k)), neg_zero, zero_div, zero_sub]
    rw [show π / 2 - 5 * π / 12 = π / 12 by ring, neg_div, neg_neg]
  have h1 := (h_mono.trans h_set).trans_eq h_eval
  calc (2 / π) * (b * ∫ s in Ioc (b * T) (π / 2), |cos s| ^ (1 / b ^ 2) / s ^ 2)
      = b * ((2 / π) * ∫ s in Ioc (b * T) (π / 2), |cos s| ^ (1 / b ^ 2) / s ^ 2) := by ring
    _ ≤ m * ((2 / π) * (((π / 12) ^ (2 * k + 1) / ((2 * k : ℝ) + 1)) / (5 * π / 12) ^ 2)) :=
        mul_le_mul hbm (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_nonneg (by positivity)
            (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ by positivity)) hm0.le

private lemma lintegral_prod_abs_cos_div_sq_le {ι : Type*} [Fintype ι]
    {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) {T B : ℝ} (hT : 0 < T) (hB : 0 ≤ B)
    (hfactor : ∀ i : ι, a i ≠ 0 →
      (2 / π) * (|a i| * ∫ s in Ioi (|a i| * T), |cos s| ^ (1 / a i ^ 2) / s ^ 2) ≤ B) :
    (2 / π) * ∫ t in Ioi T, (∏ i, |cos (a i * t)|) / t ^ 2 ≤ B := by
  classical
  let S : Finset ι := univ.filter fun i ↦ a i ≠ 0
  have hp_sum : ∑ i ∈ S, a i ^ 2 = 1 := by
    rw [← ha, ← sum_filter_add_sum_filter_not univ (fun i ↦ a i ≠ 0)]
    have h0 : ∑ i ∈ univ.filter (fun i ↦ ¬ a i ≠ 0), a i ^ 2 = 0 :=
      sum_eq_zero fun i hi ↦ by simp [not_not.1 (mem_filter.1 hi).2]
    rw [h0, add_zero]
  have hprod_eq (t : ℝ) : ∏ i : ι, |cos (a i * t)| = ∏ i ∈ S, |cos (a i * t)| := by
    rw [← prod_filter_mul_prod_filter_not univ (fun i ↦ a i ≠ 0)]
    have h1 : ∏ i ∈ univ.filter (fun i ↦ ¬ a i ≠ 0), |cos (a i * t)| = 1 :=
      prod_eq_one fun i hi ↦ by simp [not_not.1 (mem_filter.1 hi).2]
    rw [h1, mul_one]
  let ρ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (1 / t ^ 2)
  let μ : Measure ℝ := (volume.restrict (Ioi T)).withDensity ρ
  let f : ι → ℝ → ℝ≥0∞ := fun i t ↦ ENNReal.ofReal (|cos (a i * t)| ^ (1 / a i ^ 2))
  have hf_meas' : ∀ i : ι, Measurable (f i) := fun i ↦
    ENNReal.continuous_ofReal.measurable.comp ((continuous_abs.comp (continuous_cos.comp
      (continuous_const.mul continuous_id))).rpow_const fun _ ↦
        Or.inr (by positivity)).measurable
  have hholder := ENNReal.lintegral_prod_norm_pow_le S (μ := μ)
    (fun i _ ↦ (hf_meas' i).aemeasurable) hp_sum (fun _ _ ↦ sq_nonneg _)
  have hmeas_ρ : Measurable ρ := ENNReal.continuous_ofReal.measurable.comp (by fun_prop)
  have h_lhs_eq : (∫⁻ t, ∏ i ∈ S, f i t ^ (a i ^ 2) ∂μ) =
      ENNReal.ofReal (∫ t in Ioi T, (∏ i, |cos (a i * t)|) / t ^ 2) := by
    have hcongr : ∀ t : ℝ, (∏ i ∈ S, f i t ^ (a i ^ 2)) = ENNReal.ofReal (∏ i, |cos (a i * t)|) :=
      fun t ↦ by
        rw [hprod_eq t, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ abs_nonneg _]
        refine prod_congr rfl fun i hi ↦ ?_
        have hai : a i ^ 2 ≠ 0 := pow_ne_zero 2 (mem_filter.1 hi).2
        dsimp only [f]
        have hrpow := ENNReal.ofReal_rpow_of_nonneg (x := |cos (a i * t)| ^ (1 / a i ^ 2))
          (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg (a i))
        rw [hrpow, ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hai, Real.rpow_one]
    simp_rw [hcongr]
    have hm_prod : Measurable (fun t : ℝ ↦ ENNReal.ofReal (∏ i, |cos (a i * t)|)) :=
      ENNReal.continuous_ofReal.measurable.comp (by fun_prop)
    rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_ρ hm_prod]
    have hmul_eq : ∀ t : ℝ, (ρ * fun s ↦ ENNReal.ofReal (∏ i, |cos (a i * s)|)) t =
        ENNReal.ofReal ((∏ i, |cos (a i * t)|) / t ^ 2) := fun t ↦ by
      simp only [Pi.mul_apply, ρ]
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm, mul_one_div]
    simp_rw [hmul_eq]
    exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_prod_abs_cos_div_sq a hT)
      (ae_of_all _ fun t ↦ div_nonneg (prod_nonneg fun _ _ ↦ abs_nonneg _) (sq_nonneg t))).symm
  have h_rhs_bd : ∀ i ∈ S,
      (∫⁻ t, f i t ∂μ) ^ (a i ^ 2) ≤ ENNReal.ofReal ((π / 2) * B) ^ (a i ^ 2) :=
    fun i hi ↦ by
      have hai : a i ≠ 0 := (mem_filter.1 hi).2
      rw [lintegral_withDensity_eq_lintegral_mul _ hmeas_ρ (hf_meas' i)]
      have hmul_eq : ∀ t : ℝ, (ρ * f i) t =
          ENNReal.ofReal (|cos (|a i| * t)| ^ (1 / a i ^ 2) / t ^ 2) := fun t ↦ by
        simp only [Pi.mul_apply, ρ, f]
        have hcos : cos (a i * t) = cos (|a i| * t) := by
          rcases abs_choice (a i) with h | h <;> simp [h]
        rw [hcos, ← ENNReal.ofReal_mul (by positivity), mul_comm, mul_one_div]
      simp_rw [hmul_eq]
      have hint_fi : IntegrableOn
          (fun t : ℝ ↦ |cos (|a i| * t)| ^ (1 / a i ^ 2) / t ^ 2) (Ioi T) :=
        integrableOn_Ioi_abs_bdd_div_pow
          (f := fun t : ℝ ↦ |cos (|a i| * t)| ^ (1 / a i ^ 2))
          ((continuous_abs.comp (continuous_cos.comp
            (continuous_const.mul continuous_id))).rpow_const fun _ ↦ Or.inr (by positivity))
          (fun t ↦ by
            rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
            exact Real.rpow_le_one (abs_nonneg _) (abs_cos_le_one _) (by positivity)) le_rfl hT
      rw [← ofReal_integral_eq_lintegral_ofReal hint_fi (ae_of_all _ fun _ ↦ by positivity)]
      have hchg : ∫ t in Ioi T, |cos (|a i| * t)| ^ (1 / a i ^ 2) / t ^ 2 =
          |a i| * ∫ s in Ioi (|a i| * T), |cos s| ^ (1 / a i ^ 2) / s ^ 2 := by
        have hsub := integral_Ioi_comp_mul_left
          (fun s : ℝ ↦ |cos s| ^ (1 / a i ^ 2) / s ^ 2) T (abs_pos.2 hai)
        have heq : (fun t : ℝ ↦ |cos (|a i| * t)| ^ (1 / a i ^ 2) / (|a i| * t) ^ 2) =
            fun t ↦ (a i ^ 2)⁻¹ * (|cos (|a i| * t)| ^ (1 / a i ^ 2) / t ^ 2) := by
          ext t; rw [mul_pow, sq_abs]; ring
        rw [heq, integral_const_mul] at hsub
        have hmul := congrArg (fun z : ℝ ↦ a i ^ 2 * z) hsub
        rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hai), one_mul,
          ← mul_assoc, show a i ^ 2 * |a i|⁻¹ = |a i| by
            rw [← sq_abs (a i)]; field_simp [(abs_pos.2 hai).ne']] at hmul
        exact hmul
      have hle_B :
          |a i| * ∫ s in Ioi (|a i| * T), |cos s| ^ (1 / a i ^ 2) / s ^ 2 ≤ (π / 2) * B := by
        have := mul_le_mul_of_nonneg_left (hfactor i hai) (by positivity : 0 ≤ π / 2)
        rwa [← mul_assoc, show (π / 2) * (2 / π) = 1 by field_simp [pi_ne_zero], one_mul] at this
      rw [hchg]; exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle_B) (sq_nonneg _)
  have hprod_const : ∀ (t : Finset ι) (q : ι → ℝ), (∀ i ∈ t, 0 ≤ q i) →
      ∏ i ∈ t, ENNReal.ofReal ((π / 2) * B) ^ q i =
        ENNReal.ofReal ((π / 2) * B) ^ (∑ i ∈ t, q i) := by
    intro t q hq
    induction t using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [prod_insert hj, sum_insert hj, ih (fun i hi ↦ hq i (mem_insert_of_mem hi)),
        ENNReal.rpow_add_of_nonneg _ _ (hq j (mem_insert_self j s))
          (sum_nonneg fun i hi ↦ hq i (mem_insert_of_mem hi))]
  have h_enn : ENNReal.ofReal (∫ t in Ioi T, (∏ i, |cos (a i * t)|) / t ^ 2) ≤
      ENNReal.ofReal ((π / 2) * B) := by
    calc ENNReal.ofReal (∫ t in Ioi T, (∏ i, |cos (a i * t)|) / t ^ 2)
        = ∫⁻ t, ∏ i ∈ S, f i t ^ (a i ^ 2) ∂μ := h_lhs_eq.symm
      _ ≤ ∏ i ∈ S, (∫⁻ t, f i t ∂μ) ^ (a i ^ 2) := hholder
      _ ≤ ∏ i ∈ S, ENNReal.ofReal ((π / 2) * B) ^ (a i ^ 2) := prod_le_prod h_rhs_bd
      _ = ENNReal.ofReal ((π / 2) * B) := by
          rw [hprod_const S (fun i ↦ a i ^ 2) (fun _ _ ↦ sq_nonneg _), hp_sum, ENNReal.rpow_one]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg pi_div_two_pos.le hB)).1 h_enn
  calc (2 / π) * ∫ t in Ioi T, (∏ i, |cos (a i * t)|) / t ^ 2
      ≤ (2 / π) * ((π / 2) * B) := mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = B := by field_simp [pi_ne_zero]

private lemma prod_abs_cos_tail_bound_of_pow {ι : Type*} [Fintype ι]
    {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) {m : ℝ} (hm0 : 0 < m) (hk : ∀ i, |a i| ≤ m)
    (k : ℕ) (hk_exp : ((2 * k : ℕ) : ℝ) ≤ 1 / m ^ 2) {Ipi2 Jlarge Cexp B : ℝ}
    (hI : (2 / π) * ∫ s in Ioi (π / 2), cos s ^ (2 * k) / s ^ 2 ≤ Ipi2)
    (hJ : (2 / π) * (((π / 12) ^ (2 * k + 1) / ((2 * k : ℝ) + 1)) / (5 * π / 12) ^ 2) ≤ Jlarge)
    (hexp : (2 / π) * (exp (-((π / (2 * m)) ^ 2 / 2)) / (π / (2 * m)) ^ 3) ≤ Cexp * m)
    (hB1 : Cexp * m + (5 / 6 : ℝ) * m * Ipi2 ≤ B)
    (hB2 : m * Jlarge + m * Ipi2 ≤ B) (hB0 : 0 ≤ B) :
    (2 / π) * ∫ t in Ioi (π / (2 * m)), (∏ i, |cos (a i * t)|) / t ^ 2 ≤ B := by
  set T := π / (2 * m)
  have hT_pos : 0 < T := by positivity
  refine lintegral_prod_abs_cos_div_sq_le ha hT_pos hB0 fun i hai ↦ ?_
  have hb0 : 0 < |a i| := abs_pos.2 hai
  have hbT_le : |a i| * T ≤ π / 2 :=
    (mul_le_mul_of_nonneg_right (hk i) hT_pos.le).trans_eq (by dsimp [T]; field_simp [hm0.ne'])
  have hint_all := integrableOn_Ioi_abs_cos_rpow_div_sq (b := |a i|) (mul_pos hb0 hT_pos)
  have hsplit : ∫ s in Ioi (|a i| * T), |cos s| ^ (1 / |a i| ^ 2) / s ^ 2 =
      (∫ s in Ioc (|a i| * T) (π / 2), |cos s| ^ (1 / |a i| ^ 2) / s ^ 2) +
        ∫ s in Ioi (π / 2), |cos s| ^ (1 / |a i| ^ 2) / s ^ 2 := by
    rw [← Ioc_union_Ioi_eq_Ioi hbT_le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi hbT_le))]
  have hpi2 := (single_factor_tail_pi_div_two_le hb0 (hk i) k hk_exp).trans
    (mul_le_mul_of_nonneg_left hI hb0.le)
  have hIpi2_nn : 0 ≤ Ipi2 := le_trans (mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioi fun s _ ↦ by
      have : 0 ≤ (cos s ^ 2) ^ k := by positivity
      rw [← pow_mul] at this; exact div_nonneg this (sq_nonneg s))) hI
  rw [← sq_abs (a i), hsplit, mul_add, mul_add]
  by_cases hbs : |a i| ≤ (5 / 6 : ℝ) * m
  · have hIoc := single_factor_tail_Ioc_small_b hm0 hb0
    have hpi2' : (2 / π) * (|a i| * ∫ s in Ioi (π / 2), |cos s| ^ (1 / |a i| ^ 2) / s ^ 2) ≤
        (5 / 6 : ℝ) * m * Ipi2 := hpi2.trans (mul_le_mul_of_nonneg_right hbs hIpi2_nn)
    linarith
  · have hIoc := (single_factor_tail_Ioc_large_b hm0 hb0 (hk i) (lt_of_not_ge hbs) k hk_exp).trans
      (mul_le_mul_of_nonneg_left hJ hm0.le)
    have hpi2' : (2 / π) * (|a i| * ∫ s in Ioi (π / 2), |cos s| ^ (1 / |a i| ^ 2) / s ^ 2) ≤
        m * Ipi2 := hpi2.trans (mul_le_mul_of_nonneg_right (hk i) hIpi2_nn)
    linarith

private lemma exp_tail_le_of_bounds {m m₀ x₀ C : ℝ} (hm_pos : 0 < m) (hm_le : m ≤ m₀)
    (hx₀ : 0 ≤ x₀) (hx_lb : x₀ ≤ (π / (2 * m)) ^ 2 / 2)
    (hC : (2 / 3.1415 : ℝ) * (1 / (1 + x₀ + x₀ ^ 2 / 2)) * (8 * m₀ ^ 2 / 3.1415 ^ 3) ≤ C) :
    let T := π / (2 * m)
    (2 / π) * (exp (-(T ^ 2 / 2)) / T ^ 3) ≤ C * m := by
  intro T
  have hpi_lo := pi_gt_d4
  have hexp_ge : 1 + x₀ + x₀ ^ 2 / 2 ≤ exp (T ^ 2 / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ T ^ 2 / 2) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.cast_ofNat,
      Nat.factorial_two] at hsum
    have hx2 : x₀ ^ 2 / 2 ≤ (T ^ 2 / 2) ^ 2 / 2 := by
      have := pow_le_pow_left₀ hx₀ hx_lb 2; linarith
    linarith
  have hexp_inv : exp (-(T ^ 2 / 2)) ≤ 1 / (1 + x₀ + x₀ ^ 2 / 2) := by
    rw [exp_neg, one_div]; exact inv_anti₀ (by positivity) hexp_ge
  have hT3_inv : 1 / T ^ 3 = 8 * m ^ 3 / π ^ 3 := by dsimp [T]; field_simp [hm_pos.ne']; ring
  have h1 : (2 / π : ℝ) ≤ 2 / 3.1415 :=
    div_le_div_of_nonneg_left zero_le_two (by norm_num) hpi_lo.le
  have h2 : 8 * m ^ 3 / π ^ 3 ≤ (8 * m₀ ^ 2 / 3.1415 ^ 3) * m := by
    have hm3 : m ^ 3 ≤ m₀ ^ 2 * m := by
      have := pow_le_pow_left₀ hm_pos.le hm_le 2; nlinarith
    calc 8 * m ^ 3 / π ^ 3 ≤ 8 * (m₀ ^ 2 * m) / 3.1415 ^ 3 :=
          div_le_div₀ (by positivity) (by linarith) (by positivity)
            (pow_le_pow_left₀ (by norm_num) hpi_lo.le 3)
      _ = (8 * m₀ ^ 2 / 3.1415 ^ 3) * m := by ring
  calc (2 / π) * (exp (-(T ^ 2 / 2)) / T ^ 3)
      = (2 / π) * exp (-(T ^ 2 / 2)) * (8 * m ^ 3 / π ^ 3) := by
        rw [div_eq_mul_one_div (exp _), hT3_inv]; ring
    _ ≤ (2 / 3.1415) * (1 / (1 + x₀ + x₀ ^ 2 / 2)) * ((8 * m₀ ^ 2 / 3.1415 ^ 3) * m) := by gcongr
    _ = ((2 / 3.1415) * (1 / (1 + x₀ + x₀ ^ 2 / 2)) * (8 * m₀ ^ 2 / 3.1415 ^ 3)) * m := by ring
    _ ≤ C * m := mul_le_mul_of_nonneg_right hC hm_pos.le

private lemma kst_small_m_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    rademacherMomentKhintchine 1 a - √(2 / π) =
      (2 / π) * (∫ t in Ioc 0 T, (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2) +
      (2 / π) * (∫ t in Ioi T, (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2) := by
  rw [rademacherMoment_one_sub_sqrt_two_div_pi_eq_integral a, ← mul_add]
  congr 1
  have hint := integrableOn_Ioi_exp_sub_prod_cos_div_sq a
  rw [← Ioc_union_Ioi_eq_Ioi hT.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hT.le))]

private lemma sqrt_two_div_pi_lt_helper : √(2 / π) < (7979 / 10000 : ℝ) := by
  rw [sqrt_lt' (by norm_num)]; have := pi_gt_d4; rw [div_lt_iff₀ pi_pos]; nlinarith

/-- Fourier-analytic lower bound in the König--Schütt--Tomczak-Jaegermann inequality for
`max_i |a i| ≤ 2 / 3`. -/
theorem kst_small_m_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) {k : ι} (hk : ∀ i, |a i| ≤ |a k|)
    (hm_pos : 0 < |a k|) (hm_le : |a k| ≤ 2 / 3) :
    √(2 / π) - rademacherMomentKhintchine 1 a ≤ (1 - √(2 / π)) * |a k| := by
  set m := |a k|
  set T := π / (2 * m)
  have hT_pos : 0 < T := by positivity
  have hpi_lo := pi_gt_d4
  have hexp_bd : (2 / π) * (exp (-(T ^ 2 / 2)) / T ^ 3) ≤ (1 / 100 : ℝ) * m := by
    refine exp_tail_le_of_bounds hm_pos hm_le (x₀ := 2.7756) (by norm_num) ?_ (by norm_num)
    have hT_lb : 2.3561 ≤ T := by dsimp [T]; rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hk_exp : ((2 * 1 : ℕ) : ℝ) ≤ 1 / m ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hm_pos)]; norm_num; nlinarith
  have hJ1 : (2 / π) * (((π / 12) ^ (2 * 1 + 1) / ((2 * (1 : ℕ) : ℝ) + 1)) /
      (5 * π / 12) ^ 2) ≤ 1 / 450 := by
    have heq : (2 / π) * (((π / 12) ^ (2 * 1 + 1) / ((2 * (1 : ℕ) : ℝ) + 1)) /
        (5 * π / 12) ^ 2) = 1 / 450 := by field_simp [pi_ne_zero]; ring
    linarith
  have hprod_tail : (2 / π) * ∫ t in Ioi T, (∏ i, |cos (a i * t)|) / t ^ 2 ≤
      (199 / 1000 : ℝ) * m :=
    prod_abs_cos_tail_bound_of_pow ha hm_pos hk 1 hk_exp
      (by simpa using integral_Ioi_pi_div_two_cos_sq_div_sq_le) hJ1 hexp_bd
      (by linarith) (by linarith) (by positivity)
  have hIoc_nn := (integral_Ioc_sub_prod_cos_bounds ha hm_pos hk).1
  have hIoi_ge : -(∫ t in Ioi T, (∏ i, |cos (a i * t)|) / t ^ 2) ≤
      ∫ t in Ioi T, (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2 := by
    rw [← integral_neg]
    refine setIntegral_mono_on (integrableOn_Ioi_prod_abs_cos_div_sq a hT_pos).neg
      ((integrableOn_Ioi_exp_sub_prod_cos_div_sq a).mono_set (Ioi_subset_Ioi hT_pos.le))
      measurableSet_Ioi fun t _ ↦ ?_
    rw [← neg_div]; refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
    have hprod_abs : -∏ i, |cos (a i * t)| ≤ -∏ i, cos (a i * t) := by
      rw [neg_le_neg_iff, ← Finset.abs_prod]; exact le_abs_self _
    linarith [exp_pos (-(t ^ 2 / 2))]
  have hsplit := kst_small_m_split a hT_pos
  have hcm : √(2 / π) * m ≤ (7979 / 10000 : ℝ) * m :=
    mul_le_mul_of_nonneg_right sqrt_two_div_pi_lt_helper.le hm_pos.le
  have h1 : -((199 / 1000 : ℝ) * m) ≤
      (2 / π) * ∫ t in Ioi T, (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2 := by
    have := mul_le_mul_of_nonneg_left hIoi_ge (by positivity : 0 ≤ 2 / π)
    rw [mul_neg] at this; linarith
  have h2 : (0 : ℝ) ≤
      (2 / π) * ∫ t in Ioc 0 T, (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2 :=
    mul_nonneg (by positivity) hIoc_nn
  have hrhs : (199 / 1000 : ℝ) * m ≤ (1 - √(2 / π)) * m := by
    rw [sub_mul, one_mul]; linarith
  linarith

/-- Fourier-analytic upper bound in the König--Schütt--Tomczak-Jaegermann inequality for
`max_i |a i| ≤ 23 / 50`. -/
theorem kst_small_m_upper_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) {k : ι} (hk : ∀ i, |a i| ≤ |a k|)
    (hm_pos : 0 < |a k|) (hm_le : |a k| ≤ 23 / 50) :
    rademacherMomentKhintchine 1 a - √(2 / π) ≤ (1 - √(2 / π)) * |a k| := by
  set m := |a k|
  set T := π / (2 * m)
  have hT_pos : 0 < T := by positivity
  have hpi_lo := pi_gt_d4; have hpi_hi := pi_lt_d4
  have hexp_bd : (2 / π) * (exp (-(T ^ 2 / 2)) / T ^ 3) ≤ (15 / 10000 : ℝ) * m := by
    refine exp_tail_le_of_bounds hm_pos hm_le (x₀ := 5.8297) (by norm_num) ?_ (by norm_num)
    have hT_lb : 3.4146 ≤ T := by dsimp [T]; rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hk_exp : ((2 * 2 : ℕ) : ℝ) ≤ 1 / m ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hm_pos)]; norm_num; nlinarith
  have hJ2 : (2 / π) * (((π / 12) ^ (2 * 2 + 1) / ((2 * (2 : ℕ) : ℝ) + 1)) /
      (5 * π / 12) ^ 2) ≤ 1 / 10000 := by
    rw [show (2 / π) * (((π / 12) ^ (2 * 2 + 1) / ((2 * (2 : ℕ) : ℝ) + 1)) /
        (5 * π / 12) ^ 2) = π ^ 2 / 108000 by field_simp [pi_ne_zero]; ring]
    nlinarith [pow_le_pow_left₀ pi_pos.le hpi_hi.le 2]
  have hprod_tail : (2 / π) * ∫ t in Ioi T, (∏ i, |cos (a i * t)|) / t ^ 2 ≤
      (1505 / 10000 : ℝ) * m :=
    prod_abs_cos_tail_bound_of_pow ha hm_pos hk 2 hk_exp
      (by simpa using integral_Ioi_pi_div_two_cos_pow_four_div_sq_le) hJ2 hexp_bd
      (by linarith) (by linarith) (by positivity)
  have hIoc_ub := (integral_Ioc_sub_prod_cos_bounds ha hm_pos hk).2
  have hIoi_ub : ∫ t in Ioi T, (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2 ≤
      exp (-(T ^ 2 / 2)) / T ^ 3 + ∫ t in Ioi T, (∏ i, |cos (a i * t)|) / t ^ 2 := by
    have he1 := integrableOn_Ioi_exp_neg_sq_div_two_div_sq hT_pos
    have he2 := integrableOn_Ioi_prod_abs_cos_div_sq a hT_pos
    have hpt_le : ∫ t in Ioi T, (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2 ≤
        ∫ t in Ioi T, (exp (-(t ^ 2 / 2)) / t ^ 2 + (∏ i, |cos (a i * t)|) / t ^ 2) := by
      refine setIntegral_mono_on
        ((integrableOn_Ioi_exp_sub_prod_cos_div_sq a).mono_set (Ioi_subset_Ioi hT_pos.le))
        (he1.add he2) measurableSet_Ioi fun t _ ↦ ?_
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
      have : -(∏ i, cos (a i * t)) ≤ ∏ i, |cos (a i * t)| := by
        rw [← Finset.abs_prod]; exact neg_le_abs _
      linarith
    rw [integral_add he1 he2] at hpt_le
    linarith [integral_Ioi_exp_neg_sq_div_two_div_sq_le hT_pos]
  have hsplit := kst_small_m_split a hT_pos
  have hcm : √(2 / π) * m ≤ (7979 / 10000 : ℝ) * m :=
    mul_le_mul_of_nonneg_right sqrt_two_div_pi_lt_helper.le hm_pos.le
  have hpoly_m : m ^ 2 / 12 + 3 * m ^ 4 / 16 ≤
      ((23 / 50 : ℝ) / 12 + 3 * (23 / 50) ^ 3 / 16) * m := by
    have hm1 : m ^ 2 ≤ (23 / 50 : ℝ) * m := by nlinarith
    have hm3 : m ^ 4 ≤ (23 / 50 : ℝ) ^ 3 * m := by nlinarith [pow_le_pow_left₀ hm_pos.le hm_le 3]
    linarith
  have hmain : √(2 / π) * (m ^ 2 / 12 + 3 * m ^ 4 / 16) ≤ (452 / 10000 : ℝ) * m := by
    have h1 := mul_le_mul_of_nonneg_left hpoly_m (sqrt_nonneg (2 / π))
    have h2 : √(2 / π) * (((23 / 50 : ℝ) / 12 + 3 * (23 / 50) ^ 3 / 16) * m) ≤
        (452 / 10000 : ℝ) * m := by
      have : √(2 / π) * ((23 / 50 : ℝ) / 12 + 3 * (23 / 50) ^ 3 / 16) ≤ 452 / 10000 := by
        linarith [sqrt_two_div_pi_lt_helper]
      nlinarith
    exact h1.trans h2
  have htail_tot : (2 / π) * ∫ t in Ioi T, (exp (-(t ^ 2 / 2)) - ∏ i, cos (a i * t)) / t ^ 2 ≤
      (15 / 10000 : ℝ) * m + (1505 / 10000 : ℝ) * m := by
    have := mul_le_mul_of_nonneg_left hIoi_ub (by positivity : 0 ≤ 2 / π)
    rw [mul_add] at this; linarith
  have hrhs : (452 / 10000 : ℝ) * m + ((15 / 10000 : ℝ) * m + (1505 / 10000 : ℝ) * m) ≤
      (1 - √(2 / π)) * m := by
    rw [sub_mul, one_mul]; linarith
  linarith

end TauCeti

end
