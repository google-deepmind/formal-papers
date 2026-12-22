module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Probability.CentralLimitTheorem.PrawitzSmoothing

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

public section

/-!
# Beurling–Vaaler–Prawitz Extremal Majorant and Minorant Kernel

This module develops the frequency-domain weights, kernel properties, and extremal
majorant/minorant inequalities for the Beurling–Vaaler–Prawitz characteristic-function
smoothing method.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace PaperLib.Probability.CentralLimitTheorem.BerryEsseen.PrawitzSmoothing

/-! ### Part I: Prawitz frequency-domain weights and kernel properties -/

/-- The imaginary (sine) weight in Prawitz's frequency-domain kernel:
`(1 - u) * cot (π * u) + 1 / π`, written via `cos / sin`. -/
@[expose] noncomputable def prawitzSinWeight (u : ℝ) : ℝ :=
  (1 - u) * (Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) + 1 / Real.pi

/-- The complex frequency-domain weight `(1 - u) + I * prawitzSinWeight u` in Prawitz's
smoothing inequality. -/
@[expose] noncomputable def prawitzComplexWeight (u : ℝ) : ℂ :=
  ((1 - u : ℝ) : ℂ) + Complex.I * (prawitzSinWeight u : ℂ)

/-- The Beurling–Vaaler–Prawitz bandlimited majorant of `1_{[0, ∞)}` at bandwidth `T`:
`prawitzMajorant T x = 1 / 2 + ∫ u in 0..1, prawitzKernel u x T`. -/
@[expose] noncomputable def prawitzMajorant (T x : ℝ) : ℝ :=
  1 / 2 + ∫ u in (0 : ℝ)..1, prawitzKernel u x T

/-- The Beurling–Vaaler–Prawitz bandlimited minorant of `1_{(0, ∞)}` at bandwidth `T`:
`prawitzMinorant T x = 1 - prawitzMajorant T (-x)`. -/
@[expose] noncomputable def prawitzMinorant (T x : ℝ) : ℝ :=
  1 - prawitzMajorant T (-x)

lemma prawitzKernel_eq_cos_add_sin {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (x T : ℝ) :
    prawitzKernel u x T =
      (1 - u) * Real.cos (T * u * x) + prawitzSinWeight u * Real.sin (T * u * x) := by
  rw [prawitzKernel_of_mem_Ioo hu, prawitzSinWeight, Real.sin_add, mul_add, add_div]
  have hsin : Real.sin (Real.pi * u) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu.1)
      (mul_lt_of_lt_one_right Real.pi_pos hu.2)).ne'
  have h1 : (1 - u) * (Real.sin (Real.pi * u) * Real.cos (T * u * x)) / Real.sin (Real.pi * u) =
      (1 - u) * Real.cos (T * u * x) := by
    rw [div_eq_iff hsin]
    ring
  rw [h1]
  ring

lemma prawitzKernel_eq_re_complexWeight {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (x T : ℝ) :
    prawitzKernel u x T =
      (prawitzComplexWeight u * Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ)))).re := by
  rw [prawitzKernel_eq_cos_add_sin hu x T, prawitzComplexWeight]
  simp [Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im]

lemma prawitzKernel_neg_eq_re_star_complexWeight {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (x T : ℝ) :
    prawitzKernel u (-x) T =
      (star (prawitzComplexWeight u) *
        Complex.exp (-(Complex.I * ((T * u * x : ℝ) : ℂ)))).re := by
  rw [prawitzKernel_eq_cos_add_sin hu (-x) T]
  simp [prawitzComplexWeight, Complex.mul_re, Complex.exp_re, Complex.exp_im, mul_neg, Real.cos_neg,
    mul_neg, Real.cos_neg, Real.sin_neg]
  ring

lemma prawitzSinWeight_pos {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < prawitzSinWeight u := by
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := hu.2
  set θ : ℝ := Real.pi * (1 - u) with hθ_def
  have hθ_pos : 0 < θ := mul_pos Real.pi_pos (sub_pos.mpr hu1)
  have hθ_lt : θ < Real.pi := by
    rw [hθ_def]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  let f : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x
  have hf_deriv : ∀ x, HasDerivAt f (x * Real.sin x) x := fun x => by
    have h : HasDerivAt f (Real.cos x - (1 * Real.cos x + x * -Real.sin x)) x :=
      (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
    convert h using 1
    ring
  have hf_mono : StrictMonoOn f (Set.Icc 0 θ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 θ)
    · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hf_deriv x).deriv]
      exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans hθ_lt))
  have h_num : 0 < Real.sin θ - θ * Real.cos θ := by
    have h0 : f 0 < f θ :=
      hf_mono (Set.left_mem_Icc.mpr hθ_pos.le) (Set.right_mem_Icc.mpr hθ_pos.le) hθ_pos
    simpa [f] using h0
  have h_eq : prawitzSinWeight u = (Real.sin θ - θ * Real.cos θ) / (Real.pi * Real.sin θ) := by
    unfold prawitzSinWeight
    have hpi_u : Real.pi * u = Real.pi - θ := by
      rw [hθ_def]
      ring
    rw [hpi_u, Real.cos_pi_sub, Real.sin_pi_sub]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hsin_ne : Real.sin θ ≠ 0 := hsin_pos.ne'
    field_simp
    rw [hθ_def]
    ring
  rw [h_eq]
  exact div_pos h_num (mul_pos Real.pi_pos hsin_pos)

lemma mul_prawitzSinWeight_le {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    u * prawitzSinWeight u ≤ 1 / Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpu_pos : 0 < Real.pi * u := mul_pos hpi hu.1
  have hpu_lt : Real.pi * u < Real.pi := by nlinarith [hu.2]
  have hsin : 0 < Real.sin (Real.pi * u) := Real.sin_pos_of_pos_of_lt_pi hpu_pos hpu_lt
  let f : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x
  have hf : ∀ x, HasDerivAt f (x * Real.sin x) x := fun x =>
    ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))).congr_deriv
      (by simp only [id_eq]; ring)
  have hmono : MonotoneOn f (Set.Icc 0 Real.pi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi)
      (by fun_prop) (by fun_prop) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hf x).deriv]
    exact mul_nonneg hx.1.le (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).le
  have hle0 : f 0 ≤ f (Real.pi * u) :=
    hmono ⟨le_rfl, hpi.le⟩ ⟨hpu_pos.le, hpu_lt.le⟩ hpu_pos.le
  simp only [f, Real.sin_zero, zero_mul, sub_zero, sub_nonneg] at hle0
  have hle : u * (Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) ≤ 1 / Real.pi := by
    rw [← mul_div_assoc, div_le_div_iff₀ hsin hpi]
    linarith [show u * Real.cos (Real.pi * u) * Real.pi =
      Real.pi * u * Real.cos (Real.pi * u) by ring]
  have h1u : 0 ≤ 1 - u := by linarith [hu.2]
  unfold prawitzSinWeight
  calc u * ((1 - u) * (Real.cos (Real.pi * u) / Real.sin (Real.pi * u)) + 1 / Real.pi)
      = (1 - u) * (u * (Real.cos (Real.pi * u) / Real.sin (Real.pi * u))) + u * (1 / Real.pi) := by
          ring
    _ ≤ (1 - u) * (1 / Real.pi) + u * (1 / Real.pi) := by gcongr
    _ = 1 / Real.pi := by ring

lemma mul_norm_prawitzComplexWeight_le {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    u * ‖prawitzComplexWeight u‖ ≤ 1 + 1 / Real.pi := by
  have hnorm : ‖prawitzComplexWeight u‖ ≤ (1 - u) + prawitzSinWeight u := by
    calc ‖prawitzComplexWeight u‖
        ≤ ‖((1 - u : ℝ) : ℂ)‖ + ‖Complex.I * (prawitzSinWeight u : ℂ)‖ := norm_add_le _ _
      _ = |1 - u| + |prawitzSinWeight u| := by
          simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = (1 - u) + prawitzSinWeight u := by
          rw [abs_of_pos (by linarith [hu.2]), abs_of_pos (prawitzSinWeight_pos hu)]
  have hmul : u * ‖prawitzComplexWeight u‖ ≤ u * ((1 - u) + prawitzSinWeight u) :=
    mul_le_mul_of_nonneg_left hnorm hu.1.le
  have hsin := mul_prawitzSinWeight_le hu
  nlinarith [hu.1, hu.2]

lemma abs_prawitzKernel_le {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (x T : ℝ) :
    |prawitzKernel u x T| ≤ 1 + |T| * |x| / Real.pi := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [prawitzKernel_zero_left]
    calc |1 + T * x / Real.pi|
      _ ≤ |1| + |T * x / Real.pi| := abs_add_le _ _
      _ = 1 + |T| * |x| / Real.pi := by
        rw [abs_one, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  rcases eq_or_lt_of_le hu.2 with rfl | hu1
  · rw [prawitzKernel_one_left, abs_zero]
    positivity
  have hu' : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu0, hu1⟩
  rw [prawitzKernel_eq_cos_add_sin hu' x T]
  have hsin_pos : 0 < prawitzSinWeight u := prawitzSinWeight_pos hu'
  have hmul_le : u * prawitzSinWeight u ≤ 1 / Real.pi := mul_prawitzSinWeight_le hu'
  have h1 : |(1 - u) * Real.cos (T * u * x)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    calc (1 - u) * |Real.cos (T * u * x)|
      _ ≤ (1 - u) * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by linarith)
      _ ≤ 1 := by linarith
  have h2 : |prawitzSinWeight u * Real.sin (T * u * x)| ≤ |T| * |x| / Real.pi := by
    rw [abs_mul, abs_of_pos hsin_pos]
    calc prawitzSinWeight u * |Real.sin (T * u * x)|
      _ ≤ prawitzSinWeight u * |T * u * x| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hsin_pos.le
      _ = (u * prawitzSinWeight u) * (|T| * |x|) := by
        rw [abs_mul, abs_mul, abs_of_pos hu0]
        ring
      _ ≤ (1 / Real.pi) * (|T| * |x|) :=
        mul_le_mul_of_nonneg_right hmul_le (by positivity)
      _ = |T| * |x| / Real.pi := by ring
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

lemma prawitzMajorant_scale (T x : ℝ) :
    prawitzMajorant T x = prawitzMajorant 1 (T * x) := by
  simp only [prawitzMajorant]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [prawitzKernel_def, one_mul]
  have h : u * (T * x) = T * u * x := by ring
  rw [h]

lemma continuous_prawitzMajorant (T : ℝ) : Continuous (prawitzMajorant T) := by
  have h_eq : prawitzMajorant T = fun x ↦ 1 / 2 + ∫ u in Set.Ioc (0 : ℝ) 1, prawitzKernel u x T
      := by
    funext x
    simp only [prawitzMajorant, intervalIntegral.integral_of_le zero_le_one]
  rw [h_eq]
  refine continuous_const.add (continuous_iff_continuousAt.mpr fun x₀ ↦ ?_)
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun _ ↦ 1 + |T| * (|x₀| + 1) / Real.pi) ?_ ?_ (integrable_const _) ?_
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    exact ((continuousOn_prawitzKernel x T).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_
    rw [Real.norm_eq_abs]
    have hx_le : |x| ≤ |x₀| + 1 := by
      have hdist : |x - x₀| < 1 := by simpa [Real.dist_eq] using hx
      have htri := abs_add_le (x - x₀) x₀
      rw [sub_add_cancel] at htri
      linarith
    calc |prawitzKernel u x T|
        ≤ 1 + |T| * |x| / Real.pi := abs_prawitzKernel_le (Set.Ioc_subset_Icc_self hu) x T
      _ ≤ 1 + |T| * (|x₀| + 1) / Real.pi := by gcongr
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_
    have hcont : Continuous (fun x ↦ prawitzKernel u x T) :=
      continuousOn_prawitzKernel_uncurry.comp_continuous
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
        fun x ↦ ⟨Set.Ioc_subset_Icc_self hu, Set.mem_univ _⟩
    exact hcont.continuousAt

lemma prawitzMajorant_add_neg (T x : ℝ) :
    prawitzMajorant T x + prawitzMajorant T (-x) =
      1 + 2 * ∫ u in (0 : ℝ)..1, (1 - u) * Real.cos (T * u * x) := by
  have hInt : ∀ y : ℝ, IntervalIntegrable (fun u => prawitzKernel u y T) volume 0 1 := by
    intro y
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcont : ContinuousOn (fun u => (1 - u) * Real.cos (T * u * y) +
        prawitzSinWeight u * Real.sin (T * u * y)) (Set.Ioo 0 1) := by
      unfold prawitzSinWeight
      refine ContinuousOn.add (by fun_prop)
        (ContinuousOn.mul (ContinuousOn.add ?_ (by fun_prop)) (by fun_prop))
      refine ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
      intro u hu
      exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hu.1])
        (by nlinarith [Real.pi_pos, hu.2]))
    have haesm : AEStronglyMeasurable (fun u => prawitzKernel u y T)
        (volume.restrict (Set.Ioo 0 1)) := by
      refine (hcont.aestronglyMeasurable measurableSet_Ioo).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact (prawitzKernel_eq_cos_add_sin hu y T).symm
    refine Integrable.mono'
      (continuousOn_const.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self :
        IntegrableOn (fun _ : ℝ => 1 + |T| * |y| / Real.pi) (Set.Ioo 0 1) volume)
      haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    simpa [Real.norm_eq_abs] using abs_prawitzKernel_le (Set.Ioo_subset_Icc_self hu) y T
  have hadd : (∫ u in (0 : ℝ)..1, prawitzKernel u x T) +
      ∫ u in (0 : ℝ)..1, prawitzKernel u (-x) T =
      ∫ u in (0 : ℝ)..1, (prawitzKernel u x T + prawitzKernel u (-x) T) :=
    (intervalIntegral.integral_add (hInt x) (hInt (-x))).symm
  have hcongr : ∫ u in (0 : ℝ)..1, (prawitzKernel u x T + prawitzKernel u (-x) T) =
      ∫ u in (0 : ℝ)..1, 2 * ((1 - u) * Real.cos (T * u * x)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    rw [prawitzKernel_eq_cos_add_sin hu x T, prawitzKernel_eq_cos_add_sin hu (-x) T]
    have h1 : T * u * (-x) = -(T * u * x) := by ring
    rw [h1, Real.cos_neg, Real.sin_neg]
    ring
  have hmul : ∫ u in (0 : ℝ)..1, 2 * ((1 - u) * Real.cos (T * u * x)) =
      2 * ∫ u in (0 : ℝ)..1, (1 - u) * Real.cos (T * u * x) :=
    intervalIntegral.integral_const_mul (2 : ℝ) (fun u => (1 - u) * Real.cos (T * u * x))
  unfold prawitzMajorant
  linarith

lemma prawitzMinorant_le_prawitzMajorant (T x : ℝ) :
    prawitzMinorant T x ≤ prawitzMajorant T x := by
  unfold prawitzMinorant
  have hadd := prawitzMajorant_add_neg T x
  suffices h : 0 ≤ ∫ u in (0 : ℝ)..1, (1 - u) * Real.cos (T * u * x) by linarith
  by_cases ha : T * x = 0
  · apply intervalIntegral.integral_nonneg (by norm_num)
    intro u hu
    have h0 : T * u * x = 0 := by
      calc T * u * x = (T * x) * u := by ring
      _ = 0 := by rw [ha, zero_mul]
    rw [h0, Real.cos_zero, mul_one]
    linarith [hu.2]
  · set a : ℝ := T * x
    let F : ℝ → ℝ := fun u => (1 - u) * Real.sin (a * u) / a - Real.cos (a * u) / a ^ 2
    have hF : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - u) * Real.cos (T * u * x)) u := by
      intro u _
      have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub 1
      have h2 : HasDerivAt (fun u : ℝ => a * u) a u := by
        simpa using (hasDerivAt_id u).const_mul a
      have h3 : HasDerivAt (fun u : ℝ => Real.sin (a * u)) (Real.cos (a * u) * a) u :=
        (Real.hasDerivAt_sin (a * u)).comp u h2
      have h4 : HasDerivAt (fun u : ℝ => Real.cos (a * u)) (-Real.sin (a * u) * a) u :=
        (Real.hasDerivAt_cos (a * u)).comp u h2
      have h5 : HasDerivAt F
          ((-1 * Real.sin (a * u) + (1 - u) * (Real.cos (a * u) * a)) / a -
            (-Real.sin (a * u) * a) / a ^ 2) u :=
        ((h1.mul h3).div_const a).sub (h4.div_const (a ^ 2))
      refine h5.congr_deriv ?_
      have htu : T * u * x = a * u := by simp only [a]; ring
      rw [htu]
      field_simp [ha]
      ring
    have hint : IntervalIntegrable (fun u => (1 - u) * Real.cos (T * u * x)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    have hval : F 1 - F 0 = (1 - Real.cos a) / a ^ 2 := by
      simp only [F, sub_self, zero_mul, zero_div, zero_sub, mul_one, mul_zero,
        Real.sin_zero, Real.cos_zero]
      ring
    rw [hval]
    exact div_nonneg (sub_nonneg.mpr (Real.cos_le_one a)) (sq_nonneg a)

/-! ### Part II: The Beurling–Vaaler–Prawitz extremal majorant theorem -/

lemma intervalIntegral_one_sub_mul_cos {a : ℝ} (ha : a ≠ 0) :
    ∫ u in (0 : ℝ)..1, (1 - u) * Real.cos (2 * Real.pi * a * u) =
      (Real.sin (Real.pi * a) / (Real.pi * a)) ^ 2 / 2 := by
  set c : ℝ := 2 * Real.pi * a
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ha
  let F : ℝ → ℝ := fun u => (1 - u) * Real.sin (c * u) / c - Real.cos (c * u) / c ^ 2
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - u) * Real.cos (c * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (0 - 1) u :=
      (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
    have hcu : HasDerivAt (fun u : ℝ => c * u) (c * 1) u :=
      (hasDerivAt_id u).const_mul c
    have h2 : HasDerivAt (fun u : ℝ => Real.sin (c * u)) (Real.cos (c * u) * (c * 1)) u :=
      (Real.hasDerivAt_sin (c * u)).comp u hcu
    have h3 : HasDerivAt (fun u : ℝ => Real.cos (c * u)) (-Real.sin (c * u) * (c * 1)) u :=
      (Real.hasDerivAt_cos (c * u)).comp u hcu
    convert ((h1.mul h2).div_const c).sub (h3.div_const (c ^ 2)) using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun u => (1 - u) * Real.cos (c * u)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hcos : Real.cos (2 * Real.pi * a) = 1 - 2 * Real.sin (Real.pi * a) ^ 2 := by
    rw [mul_assoc, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * a)]
  have hpa : Real.pi * a ≠ 0 := mul_ne_zero Real.pi_ne_zero ha
  simp only [F, c, sub_self, zero_mul, zero_div, zero_sub, mul_one, mul_zero,
    Real.sin_zero, Real.cos_zero, sub_neg_eq_add, hcos]
  field_simp
  ring

lemma intervalIntegral_sin_div_pi {t : ℝ} (ht : t ≠ 0) :
    ∫ u in (0 : ℝ)..1, Real.sin (2 * Real.pi * t * u) / Real.pi =
      (Real.sin (Real.pi * t) / Real.pi) ^ 2 / t := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let F : ℝ → ℝ := fun u => -Real.cos (2 * Real.pi * t * u) / (2 * Real.pi ^ 2 * t)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.sin (2 * Real.pi * t * u) / Real.pi) u := by
    intro u _
    have h1 : HasDerivAt (fun u => 2 * Real.pi * t * u) (2 * Real.pi * t) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * Real.pi * t)
    have h2 := ((Real.hasDerivAt_cos (2 * Real.pi * t * u)).comp u h1).neg.div_const
      (2 * Real.pi ^ 2 * t)
    convert h2 using 1
    · rfl
    · field_simp [hpi, ht]
  have hint : IntervalIntegrable (fun u => Real.sin (2 * Real.pi * t * u) / Real.pi) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_one, mul_zero, Real.cos_zero]
  have hcos : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
    rw [mul_assoc, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
  rw [hcos]
  field_simp [hpi, ht]
  ring

lemma sum_two_mul_cos_eq_div_sin {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), 2 * Real.cos (2 * Real.pi * t * u - 2 * Real.pi * (n : ℝ) * u) =
      (Real.sin (Real.pi * u + 2 * Real.pi * t * u) -
        Real.sin (2 * Real.pi * t * u - (2 * (N : ℝ) + 1) * Real.pi * u)) /
        Real.sin (Real.pi * u) := by
  have hsin : Real.sin (Real.pi * u) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu.1)
      (by nlinarith [Real.pi_pos, hu.2]))
  rw [eq_div_iff hsin, Finset.sum_mul]
  let f : ℕ → ℝ := fun n => Real.sin (2 * Real.pi * t * u - (2 * (n : ℝ) - 1) * Real.pi * u)
  have hterm : ∀ n : ℕ,
      2 * Real.cos (2 * Real.pi * t * u - 2 * Real.pi * (n : ℝ) * u) * Real.sin (Real.pi * u) =
        f n - f (n + 1) := by
    intro n
    simp only [f, Nat.cast_add, Nat.cast_one]
    let A : ℝ := 2 * Real.pi * t * u - 2 * Real.pi * (n : ℝ) * u
    let B : ℝ := Real.pi * u
    have h1 : 2 * Real.pi * t * u - (2 * (n : ℝ) - 1) * Real.pi * u = A + B := by
      simp only [A, B]; ring
    have h2 : 2 * Real.pi * t * u - (2 * ((n : ℝ) + 1) - 1) * Real.pi * u = A - B := by
      simp only [A, B]; ring
    rw [h1, h2, Real.sin_add A B, Real.sin_sub A B]
    simp only [A, B]
    ring
  simp_rw [hterm]
  rw [Finset.sum_range_sub' f (N + 1)]
  simp only [f, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
  congr 1 <;> apply congrArg Real.sin <;> ring

lemma tendsto_intervalIntegral_sin_div_atTop :
    Tendsto (fun ω : ℝ ↦ ∫ u in (0 : ℝ)..1, Real.sin (ω * u) / u) atTop (𝓝 (Real.pi / 2)) := by
  -- Helper 1: ∫ t in Ioi 0, 1 / (1 + t ^ 2) = π / 2 and integrability
  have harctan_tendsto : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have harctan_int : IntegrableOn (fun t : ℝ ↦ 1 / (1 + t ^ 2)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ Real.hasDerivAt_arctan t)
      (fun t _ ↦ by positivity) harctan_tendsto
  have harctan_val : ∫ t in Set.Ioi (0 : ℝ), 1 / (1 + t ^ 2) = Real.pi / 2 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ ↦ Real.hasDerivAt_arctan t)
      (fun t _ ↦ by positivity) harctan_tendsto, Real.arctan_zero, sub_zero]
  -- Helper 2: For ω > 0, |(∫ u in 0..1, sin (ω * u) / u) - π / 2| ≤ 2 / ω
  have hbound : ∀ ω : ℝ, 0 < ω →
      ‖(∫ u in (0 : ℝ)..1, Real.sin (ω * u) / u) - Real.pi / 2‖ ≤ 2 / ω := by
    intro ω hω
    -- Step 1: Change of variables v = ω * u
    have hsub : ∫ u in (0 : ℝ)..1, Real.sin (ω * u) / u =
        ∫ v in Set.Ioc (0 : ℝ) ω, Real.sin v / v := by
      have h1 := intervalIntegral.integral_comp_mul_left (fun v : ℝ ↦ Real.sin v / v)
        hω.ne' (a := 0) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at h1
      have h2 : (fun u : ℝ ↦ Real.sin (ω * u) / u) =
          fun u : ℝ ↦ ω * (Real.sin (ω * u) / (ω * u)) := by
        ext u
        by_cases hu : u = 0
        · simp [hu]
        · field_simp [hω.ne', hu]
      rw [h2, intervalIntegral.integral_const_mul, h1, mul_inv_cancel_left₀ hω.ne',
        intervalIntegral.integral_of_le hω.le]
    -- Step 2: Rewrite sin v / v as ∫ t in Ioi 0, exp (-v * t) * sin v for v > 0
    let f : ℝ → ℝ → ℝ := fun v t ↦ Real.exp (-v * t) * Real.sin v
    have hinner_t : ∀ v : ℝ, v ∈ Set.Ioc (0 : ℝ) ω →
        ∫ t in Set.Ioi (0 : ℝ), f v t = Real.sin v / v := by
      intro v hv
      have hv_pos : 0 < v := hv.1
      change ∫ t in Set.Ioi (0 : ℝ), Real.exp (-v * t) * Real.sin v = Real.sin v / v
      rw [MeasureTheory.integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hv_pos) 0]
      simp [div_eq_mul_inv, mul_comm]
    -- Step 3: Verify integrability on (Ioc 0 ω) × (Ioi 0) for Fubini
    have hf_prod : Integrable (Function.uncurry f)
        ((volume.restrict (Set.Ioc (0 : ℝ) ω)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hmeas : AEStronglyMeasurable (Function.uncurry f)
          ((volume.restrict (Set.Ioc (0 : ℝ) ω)).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
        have hcont : Continuous (Function.uncurry f) :=
          (Real.continuous_exp.comp (continuous_fst.neg.mul continuous_snd)).mul
            (Real.continuous_sin.comp continuous_fst)
        exact hcont.aestronglyMeasurable
      rw [MeasureTheory.integrable_prod_iff hmeas]
      refine ⟨?_, ?_⟩
      · refine (ae_restrict_mem measurableSet_Ioc).mono fun v hv ↦ ?_
        exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hv.1) 0).mul_const (Real.sin v)
      · have hnorm_le : ∀ v ∈ Set.Ioc (0 : ℝ) ω,
            ‖∫ t in Set.Ioi (0 : ℝ), ‖f v t‖‖ ≤ 1 := by
          intro v hv
          have hv_pos : 0 < v := hv.1
          have hcalc : ∫ t in Set.Ioi (0 : ℝ), ‖f v t‖ = |Real.sin v| / v := by
            have hpoint : (fun t ↦ ‖f v t‖) = fun t ↦ Real.exp (-v * t) * |Real.sin v| := by
              ext t
              simp [f, abs_of_pos (Real.exp_pos _)]
            rw [hpoint, MeasureTheory.integral_mul_const,
              integral_exp_mul_Ioi (neg_lt_zero.mpr hv_pos) 0]
            simp [div_eq_mul_inv, mul_comm]
          rw [hcalc, Real.norm_of_nonneg (div_nonneg (abs_nonneg _) hv_pos.le)]
          rw [div_le_one hv_pos]
          simpa [abs_of_pos hv_pos] using Real.abs_sin_le_abs (x := v)
        have hmeas_int : AEStronglyMeasurable
            (fun v ↦ ∫ t in Set.Ioi (0 : ℝ), ‖f v t‖) (volume.restrict (Set.Ioc (0 : ℝ) ω)) :=
          hmeas.norm.integral_prod_right'
        refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ)))
          hmeas_int ((ae_restrict_mem measurableSet_Ioc).mono hnorm_le)
    -- Step 4: Apply Fubini
    have hfubini : ∫ v in Set.Ioc (0 : ℝ) ω, Real.sin v / v =
        ∫ t in Set.Ioi (0 : ℝ), ∫ v in Set.Ioc (0 : ℝ) ω, f v t := by
      rw [← setIntegral_congr_fun measurableSet_Ioc hinner_t]
      exact MeasureTheory.integral_integral_swap hf_prod
    -- Step 5: Compute inner v-integral via FTC for each t ∈ Ioi 0
    let R : ℝ → ℝ := fun t ↦
      Real.exp (-t * ω) * (t * Real.sin ω + Real.cos ω) / (1 + t ^ 2)
    have hinner_v : ∀ t : ℝ, t ∈ Set.Ioi (0 : ℝ) →
        ∫ v in Set.Ioc (0 : ℝ) ω, f v t = 1 / (1 + t ^ 2) - R t := by
      intro t _
      rw [← intervalIntegral.integral_of_le hω.le]
      let F : ℝ → ℝ := fun v ↦
        -Real.exp (-t * v) * (t * Real.sin v + Real.cos v) / (1 + t ^ 2)
      have hden : 1 + t ^ 2 ≠ 0 := by positivity
      have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) ω, HasDerivAt F (f v t) v := by
        intro v _
        have h1 : HasDerivAt (fun v : ℝ ↦ -t * v) (-t) v := by
          simpa using (hasDerivAt_id v).const_mul (-t)
        have h2 : HasDerivAt (fun v : ℝ ↦ -Real.exp (-t * v)) (t * Real.exp (-t * v)) v := by
          have h2' := h1.exp.neg
          convert h2' using 1
          ring
        have h3 : HasDerivAt (fun v : ℝ ↦ t * Real.sin v + Real.cos v)
            (t * Real.cos v - Real.sin v) v := by
          have h3' := ((Real.hasDerivAt_sin v).const_mul t).add (Real.hasDerivAt_cos v)
          convert h3' using 1
        have h4 := (h2.mul h3).div_const (1 + t ^ 2)
        convert h4 using 1
        simp only [f]
        have hexp : Real.exp (-v * t) = Real.exp (-t * v) := by ring_nf
        rw [hexp]
        field_simp [hden]
        ring
      have hcont_f : Continuous (fun v ↦ f v t) :=
        (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul Real.continuous_sin
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_f.intervalIntegrable 0 ω)]
      simp only [F, R, mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero, zero_add, mul_one,
        neg_div, sub_neg_eq_add]
      ring
    -- Step 6: Bound R(t) by 2 * exp (-ω * t) on Ioi 0
    have hR_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖R t‖ ≤ 2 * Real.exp (-ω * t) := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hden_pos : 0 < 1 + t ^ 2 := by positivity
      simp only [R, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos hden_pos]
      have h1 : |t * Real.sin ω + Real.cos ω| ≤ t + 1 := by
        calc |t * Real.sin ω + Real.cos ω|
            ≤ |t * Real.sin ω| + |Real.cos ω| := abs_add_le _ _
          _ = t * |Real.sin ω| + |Real.cos ω| := by rw [abs_mul, abs_of_pos ht_pos]
          _ ≤ t * 1 + 1 := by
            gcongr
            · exact Real.abs_sin_le_one ω
            · exact Real.abs_cos_le_one ω
          _ = t + 1 := by ring
      have h2 : t + 1 ≤ 2 * (1 + t ^ 2) := by nlinarith
      have h3 : |t * Real.sin ω + Real.cos ω| / (1 + t ^ 2) ≤ 2 := by
        rw [div_le_iff₀ hden_pos]
        linarith
      have hexp : Real.exp (-t * ω) = Real.exp (-ω * t) := by ring_nf
      rw [hexp, mul_div_assoc]
      calc Real.exp (-ω * t) * (|t * Real.sin ω + Real.cos ω| / (1 + t ^ 2))
          ≤ Real.exp (-ω * t) * 2 := by gcongr
        _ = 2 * Real.exp (-ω * t) := by ring
    have hR_int : IntegrableOn R (Set.Ioi 0) := by
      have hcont_R : Continuous R := by
        refine ((Real.continuous_exp.comp (continuous_id.neg.mul continuous_const)).mul
          ((continuous_id.mul continuous_const).add continuous_const)).div
          (continuous_const.add (continuous_id.pow 2)) (fun t ↦ by positivity)
      exact ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hω) 0).const_mul 2).mono'
        hcont_R.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioi).mono hR_bound)
    -- Step 7: Combine everything
    rw [hsub, hfubini, setIntegral_congr_fun measurableSet_Ioi hinner_v,
      integral_sub harctan_int hR_int, harctan_val, sub_sub_cancel_left, norm_neg]
    calc ‖∫ t in Set.Ioi (0 : ℝ), R t‖
        ≤ ∫ t in Set.Ioi (0 : ℝ), 2 * Real.exp (-ω * t) :=
          norm_integral_le_of_norm_le
            ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hω) 0).const_mul 2)
            ((ae_restrict_mem measurableSet_Ioi).mono hR_bound)
      _ = 2 / ω := by
          rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hω) 0]
          simp [div_eq_mul_inv]
  -- Step 8: Conclude Tendsto from the 2 / ω bound
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨2 / ε + 1, fun ω hω ↦ ?_⟩
  have hω_pos : 0 < ω := by
    have : 0 < 2 / ε := div_pos two_pos hε
    linarith
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  calc ‖(∫ u in (0 : ℝ)..1, Real.sin (ω * u) / u) - Real.pi / 2‖
      ≤ 2 / ω := hbound ω hω_pos
    _ < ε := by
        rw [div_lt_iff₀ hω_pos]
        have h1 : 2 / ε < ω := by linarith
        have := (div_lt_iff₀ hε).mp h1
        linarith

lemma tendsto_intervalIntegral_continuousOn_mul_sin_atTop {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (0 : ℝ) 1)) :
    Tendsto (fun ω : ℝ ↦ ∫ u in (0 : ℝ)..1, h u * Real.sin (ω * u)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn h (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hh
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
  set n : ℕ := N + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hn_lt : 1 / (n : ℝ) < δ := by simpa [n] using hN
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) / (n : ℝ)
  have hf_le : ∀ k, f k ≤ f (k + 1) := fun k ↦ by
    dsimp [f]
    gcongr
    exact Nat.le_succ k
  have hf_sub : ∀ k, f (k + 1) - f k = 1 / (n : ℝ) := fun k ↦ by
    dsimp [f]
    push_cast
    ring
  have hf_mem : ∀ k ≤ n, f k ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦ by
    refine ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, ?_⟩
    rw [div_le_one hn_pos]
    exact Nat.cast_le.mpr hk
  let C : ℝ := ∑ k ∈ Finset.range n, |h (f k)|
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  refine ⟨max 1 ((4 * C + 1) / ε), fun ω hω ↦ ?_⟩
  have hω_pos : 0 < ω := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hω)
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  have hω_gt : (4 * C + 1) / ε ≤ ω := le_trans (le_max_right _ _) hω
  rw [Real.dist_eq, sub_zero]
  have hsin_cont : Continuous (fun u : ℝ ↦ Real.sin (ω * u)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcont_mul : ContinuousOn (fun u ↦ h u * Real.sin (ω * u)) (Set.Icc (0 : ℝ) 1) :=
    hh.mul hsin_cont.continuousOn
  have hsum_eq :
      ∑ k ∈ Finset.range n, ∫ u in f k..f (k + 1), h u * Real.sin (ω * u) =
        ∫ u in (0 : ℝ)..1, h u * Real.sin (ω * u) := by
    have h1 := intervalIntegral.sum_integral_adjacent_intervals (a := f) (n := n)
      (f := fun u ↦ h u * Real.sin (ω * u)) (μ := volume) fun k hk ↦ by
        apply ContinuousOn.intervalIntegrable
        apply hcont_mul.mono
        rw [Set.uIcc_of_le (hf_le k)]
        exact Set.Icc_subset_Icc (hf_mem k hk.le).1 (hf_mem (k + 1) hk).2
    simpa [f, div_self hn_ne] using h1
  rw [← hsum_eq]
  have hsin_bound : ∀ k, |∫ u in f k..f (k + 1), Real.sin (ω * u)| ≤ 2 / ω := by
    intro k
    have hderiv : ∀ u ∈ Set.uIcc (f k) (f (k + 1)),
        HasDerivAt (fun t ↦ -Real.cos (ω * t) / ω) (Real.sin (ω * u)) u := by
      intro u _
      have h1 : HasDerivAt (fun t ↦ ω * t) ω u := by simpa using (hasDerivAt_id u).const_mul ω
      have h2 : HasDerivAt (fun t ↦ -Real.cos (ω * t) / ω) (-(-Real.sin (ω * u) * ω) / ω) u :=
        h1.cos.neg.div_const ω
      convert h2 using 1
      field_simp [hω_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hsin_cont.intervalIntegrable _ _)]
    have hsub : -Real.cos (ω * f (k + 1)) / ω - -Real.cos (ω * f k) / ω =
        (Real.cos (ω * f k) - Real.cos (ω * f (k + 1))) / ω := by ring
    rw [hsub, abs_div, abs_of_pos hω_pos]
    gcongr
    calc |Real.cos (ω * f k) - Real.cos (ω * f (k + 1))|
        ≤ |Real.cos (ω * f k)| + |Real.cos (ω * f (k + 1))| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  have hterm : ∀ k ∈ Finset.range n,
      |∫ u in f k..f (k + 1), h u * Real.sin (ω * u)| ≤
        (ε / 2) * (1 / (n : ℝ)) + |h (f k)| * (2 / ω) := by
    intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    have hsub_icc : Set.uIcc (f k) (f (k + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (hf_le k)]
      exact Set.Icc_subset_Icc (hf_mem k hk'.le).1 (hf_mem (k + 1) hk').2
    have hsplit : ∫ u in f k..f (k + 1), h u * Real.sin (ω * u) =
        (∫ u in f k..f (k + 1), (h u - h (f k)) * Real.sin (ω * u)) +
        h (f k) * ∫ u in f k..f (k + 1), Real.sin (ω * u) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
      · congr 1; ext u; ring
      · exact (((hh.mono hsub_icc).sub continuousOn_const).mul
          hsin_cont.continuousOn).intervalIntegrable
      · exact (continuous_const.mul hsin_cont).intervalIntegrable _ _
    rw [hsplit]
    calc |(∫ u in f k..f (k + 1), (h u - h (f k)) * Real.sin (ω * u)) +
            h (f k) * ∫ u in f k..f (k + 1), Real.sin (ω * u)|
        ≤ |∫ u in f k..f (k + 1), (h u - h (f k)) * Real.sin (ω * u)| +
            |h (f k) * ∫ u in f k..f (k + 1), Real.sin (ω * u)| := abs_add_le _ _
      _ ≤ (ε / 2) * (1 / (n : ℝ)) + |h (f k)| * (2 / ω) := by
        apply add_le_add
        · have hbound : ∀ u ∈ Set.uIoc (f k) (f (k + 1)),
              ‖(h u - h (f k)) * Real.sin (ω * u)‖ ≤ ε / 2 := by
            intro u hu
            rw [Set.uIoc_of_le (hf_le k)] at hu
            have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
              hsub_icc (by rw [Set.uIcc_of_le (hf_le k)]; exact ⟨hu.1.le, hu.2⟩)
            have hdist : dist u (f k) < δ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
              calc u - f k ≤ f (k + 1) - f k := by linarith [hu.2]
                _ = 1 / (n : ℝ) := hf_sub k
                _ < δ := hn_lt
            have hdiff := hδ u hu_mem (f k) (hf_mem k hk'.le) hdist
            rw [Real.dist_eq] at hdiff
            rw [Real.norm_eq_abs, abs_mul]
            calc |h u - h (f k)| * |Real.sin (ω * u)|
                ≤ |h u - h (f k)| * 1 := by gcongr; exact Real.abs_sin_le_one _
              _ ≤ ε / 2 := by linarith
          have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound
          rw [Real.norm_eq_abs, hf_sub k, abs_of_pos (one_div_pos.mpr hn_pos)] at hle
          exact hle
        · rw [abs_mul]
          gcongr
          exact hsin_bound k
  calc |∑ k ∈ Finset.range n, ∫ u in f k..f (k + 1), h u * Real.sin (ω * u)|
      ≤ ∑ k ∈ Finset.range n, |∫ u in f k..f (k + 1), h u * Real.sin (ω * u)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, ((ε / 2) * (1 / (n : ℝ)) + |h (f k)| * (2 / ω)) :=
        Finset.sum_le_sum hterm
    _ = ε / 2 + C * (2 / ω) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_mul]
        have : (n : ℝ) * ((ε / 2) * (1 / (n : ℝ))) = ε / 2 := by field_simp [hn_ne]
        rw [this]
    _ < ε := by
        have hC_lt : C * (2 / ω) < ε / 2 := by
          rw [mul_div_assoc', div_lt_iff₀ hω_pos]
          have h1 : 4 * C + 1 ≤ ε * ω := (div_le_iff₀ hε).mp hω_gt |>.trans_eq (mul_comm ω ε)
          linarith
        linarith

lemma prawitzMajorant_eq_tsum {t : ℝ} (ht : ∀ k : ℤ, t ≠ k) :
    prawitzMajorant 1 (2 * Real.pi * t) =
      (Real.sin (Real.pi * t) / Real.pi) ^ 2 *
        ((∑' n : ℕ, 1 / (t - (n : ℝ)) ^ 2) + 1 / t) := by
  -- Helper: sin y / y → 1 as y → 0 (y ≠ 0)
  have h_sin_div : Tendsto (fun y : ℝ ↦ Real.sin y / y) (𝓝[≠] 0) (𝓝 1) := by
    have h0 := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using h0
  -- Helper: u ↦ sin (ω * u) / u is interval integrable on 0..1
  have h_sinc_int : ∀ ω : ℝ, IntervalIntegrable (fun u : ℝ ↦ Real.sin (ω * u) / u) volume 0 1 := by
    intro ω
    let f : ℝ → ℝ := fun u ↦ if u = 0 then ω else Real.sin (ω * u) / u
    have hf_cont : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro u
      by_cases hu : u = 0
      · subst hu
        rw [ContinuousAt, ← nhdsWithin_univ,
          show (Set.univ : Set ℝ) = insert (0 : ℝ) ({0}ᶜ) by ext x; simp [em],
          nhdsWithin_insert, tendsto_sup]
        refine ⟨tendsto_pure_nhds _ _, ?_⟩
        have h_eq : ∀ᶠ v in 𝓝[≠] (0 : ℝ), f v = Real.sin (ω * v) / v := by
          filter_upwards [self_mem_nhdsWithin] with v hv
          have hv' : v ≠ 0 := hv
          simp [f, hv']
        rw [tendsto_congr' h_eq]
        simp only [f, ↓reduceIte]
        by_cases hω : ω = 0
        · subst hω
          simp
        · have h_mul : Tendsto (fun v : ℝ ↦ ω * v) (𝓝[≠] 0) (𝓝[≠] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨?_, ?_⟩
            · have h0 : Tendsto (fun v : ℝ ↦ ω * v) (𝓝 0) (𝓝 (ω * 0)) :=
                (continuous_const.mul continuous_id).continuousAt.tendsto
              simpa using h0.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with v hv
              have hv' : v ≠ 0 := hv
              exact mul_ne_zero hω hv'
          have h1 := (h_sin_div.comp h_mul).const_mul ω
          simp only [mul_one] at h1
          refine h1.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with v hv
          have hv' : v ≠ 0 := hv
          simp only [Function.comp_apply]
          field_simp [hω, hv']
      · have h_eq : ∀ᶠ v in 𝓝 u, f v = Real.sin (ω * v) / v := by
          filter_upwards [isOpen_ne.mem_nhds hu] with v hv
          have hv' : v ≠ 0 := hv
          simp [f, hv']
        rw [continuousAt_congr h_eq]
        exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt).div
          continuousAt_id hu
    refine (hf_cont.intervalIntegrable 0 1).congr_ae ?_
    have h_ne0 : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae h_ne0] with u hu
    simp [f, hu]
  -- Step 1: Helper function h(u) = (1 - u) / sin(π u) - 1 / (π u) extended continuously to [0, 1]
  let h : ℝ → ℝ := fun u ↦
    if u = 0 then -(1 / Real.pi)
    else if u = 1 then 0
    else (1 - u) / Real.sin (Real.pi * u) - 1 / (Real.pi * u)
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1) := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      rw [ContinuousWithinAt, ← Set.insert_eq_of_mem hu, ← Set.insert_sdiff_singleton,
        nhdsWithin_insert, tendsto_sup]
      refine ⟨tendsto_pure_nhds _ _, ?_⟩
      simp only [h, ↓reduceIte]
      have h_mul : Tendsto (fun v : ℝ ↦ Real.pi * v) (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0) (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h0 : Tendsto (fun v : ℝ ↦ Real.pi * v) (𝓝 0) (𝓝 (Real.pi * 0)) :=
            (continuous_const.mul continuous_id).continuousAt.tendsto
          simpa using h0.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with v hv
          exact mul_ne_zero Real.pi_ne_zero hv.2
      have h_sin_ratio : Tendsto (fun v : ℝ ↦ Real.sin (Real.pi * v) / (Real.pi * v))
          (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 1) := h_sin_div.comp h_mul
      have h_term2 : Tendsto (fun v : ℝ ↦ v / Real.sin (Real.pi * v))
          (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 (1 / Real.pi)) := by
        have h_inv : Tendsto
            (fun v : ℝ ↦ (1 / Real.pi) * (Real.sin (Real.pi * v) / (Real.pi * v))⁻¹)
            (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 ((1 / Real.pi) * 1⁻¹)) :=
          (h_sin_ratio.inv₀ one_ne_zero).const_mul (1 / Real.pi)
        simp only [inv_one, mul_one] at h_inv
        refine h_inv.congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with v hv hv1
        have hv1' : v < 1 := hv1
        have hv_pos : 0 < v := lt_of_le_of_ne hv.1.1 (Ne.symm hv.2)
        have hsin_pos : 0 < Real.sin (Real.pi * v) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hv_pos) (by nlinarith [Real.pi_pos,
              hv1'])
        field_simp [Real.pi_ne_zero, hv_pos.ne', hsin_pos.ne']
      have h_term1 : Tendsto (fun v : ℝ ↦ (Real.pi * v - Real.sin (Real.pi * v)) /
            (Real.pi * v * Real.sin (Real.pi * v)))
          (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 0) := by
        have h_upper : Tendsto
            (fun v : ℝ ↦ (Real.pi * v / 6) * (Real.sin (Real.pi * v) / (Real.pi * v))⁻¹)
            (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 ((Real.pi * 0 / 6) * 1⁻¹)) := by
          refine Tendsto.mul ?_ (h_sin_ratio.inv₀ one_ne_zero)
          have h0 : Tendsto (fun v : ℝ ↦ Real.pi * v / 6) (𝓝 0) (𝓝 (Real.pi * 0 / 6)) :=
            ((continuous_const.mul continuous_id).div_const 6).continuousAt.tendsto
          exact h0.mono_left nhdsWithin_le_nhds
        simp only [mul_zero, zero_div, inv_one, mul_one] at h_upper
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
        · filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with v hv hv1
          have hv1' : v < 1 := hv1
          have hv_pos : 0 < v := lt_of_le_of_ne hv.1.1 (Ne.symm hv.2)
          have hπv_pos : 0 < Real.pi * v := mul_pos Real.pi_pos hv_pos
          have hsin_pos : 0 < Real.sin (Real.pi * v) :=
            Real.sin_pos_of_pos_of_lt_pi hπv_pos (by nlinarith [Real.pi_pos, hv1'])
          have hsin_le : Real.sin (Real.pi * v) ≤ Real.pi * v := Real.sin_le hπv_pos.le
          exact div_nonneg (by linarith) (by positivity)
        · filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with v hv hv1
          have hv1' : v < 1 := hv1
          have hv_pos : 0 < v := lt_of_le_of_ne hv.1.1 (Ne.symm hv.2)
          have hπv_pos : 0 < Real.pi * v := mul_pos Real.pi_pos hv_pos
          have hsin_pos : 0 < Real.sin (Real.pi * v) :=
            Real.sin_pos_of_pos_of_lt_pi hπv_pos (by nlinarith [Real.pi_pos, hv1'])
          have hsin_gt : Real.pi * v - (Real.pi * v) ^ 3 / 6 < Real.sin (Real.pi * v) :=
            Real.sin_gt_sub_cube hπv_pos
          have h_num : Real.pi * v - Real.sin (Real.pi * v) ≤ (Real.pi * v) ^ 3 / 6 := by linarith
          calc (Real.pi * v - Real.sin (Real.pi * v)) / (Real.pi * v * Real.sin (Real.pi * v))
              ≤ ((Real.pi * v) ^ 3 / 6) / (Real.pi * v * Real.sin (Real.pi * v)) :=
                div_le_div_of_nonneg_right h_num (by positivity)
            _ = (Real.pi * v / 6) * (Real.sin (Real.pi * v) / (Real.pi * v))⁻¹ := by
                field_simp [hπv_pos.ne', hsin_pos.ne']
      have h_sub := h_term1.sub h_term2
      simp only [zero_sub] at h_sub
      refine h_sub.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with v hv hv1
      have hv1' : v < 1 := hv1
      have hv_pos : 0 < v := lt_of_le_of_ne hv.1.1 (Ne.symm hv.2)
      have hv_ne0 : v ≠ 0 := hv.2
      have hv_ne1 : v ≠ 1 := ne_of_lt hv1'
      have hsin_pos : 0 < Real.sin (Real.pi * v) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hv_pos) (by nlinarith [Real.pi_pos, hv1'])
      simp only [hv_ne0, hv_ne1, ↓reduceIte]
      field_simp [Real.pi_ne_zero, hv_pos.ne', hsin_pos.ne']
      ring
    · by_cases hu1 : u = 1
      · subst hu1
        rw [ContinuousWithinAt, ← Set.insert_eq_of_mem hu, ← Set.insert_sdiff_singleton,
          nhdsWithin_insert, tendsto_sup]
        refine ⟨tendsto_pure_nhds _ _, ?_⟩
        simp only [h, one_ne_zero, ↓reduceIte]
        have h_mul : Tendsto (fun v : ℝ ↦ Real.pi * (1 - v))
            (𝓝[Set.Icc (0 : ℝ) 1 \ {1}] 1) (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have h0 : Tendsto (fun v : ℝ ↦ Real.pi * (1 - v)) (𝓝 1) (𝓝 (Real.pi * (1 - 1))) :=
              (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.tendsto
            simpa using h0.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with v hv
            exact mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr (Ne.symm hv.2))
        have h_sin_ratio : Tendsto (fun v : ℝ ↦ Real.sin (Real.pi * (1 - v)) / (Real.pi * (1 - v)))
            (𝓝[Set.Icc (0 : ℝ) 1 \ {1}] 1) (𝓝 1) := h_sin_div.comp h_mul
        have h_t1 : Tendsto
            (fun v : ℝ ↦ (1 / Real.pi) * (Real.sin (Real.pi * (1 - v)) / (Real.pi * (1 - v)))⁻¹)
            (𝓝[Set.Icc (0 : ℝ) 1 \ {1}] 1) (𝓝 ((1 / Real.pi) * 1⁻¹)) :=
          (h_sin_ratio.inv₀ one_ne_zero).const_mul (1 / Real.pi)
        simp only [inv_one, mul_one] at h_t1
        have h_t2 : Tendsto (fun v : ℝ ↦ 1 / (Real.pi * v))
            (𝓝[Set.Icc (0 : ℝ) 1 \ {1}] 1) (𝓝 (1 / (Real.pi * 1))) := by
          have h0 : Tendsto (fun v : ℝ ↦ 1 / (Real.pi * v)) (𝓝 1) (𝓝 (1 / (Real.pi * 1))) :=
            (continuousAt_const.div (continuous_const.mul continuous_id).continuousAt
              (by simp [Real.pi_ne_zero])).tendsto
          exact h0.mono_left nhdsWithin_le_nhds
        simp only [mul_one] at h_t2
        have h_sub := h_t1.sub h_t2
        simp only [sub_self] at h_sub
        refine h_sub.congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with v hv hv0
        have hv0' : 0 < v := hv0
        have hv_lt1 : v < 1 := lt_of_le_of_ne hv.1.2 hv.2
        have hv_ne1 : v ≠ 1 := hv.2
        have hsin_eq : Real.sin (Real.pi * v) = Real.sin (Real.pi * (1 - v)) := by
          rw [show Real.pi * (1 - v) = Real.pi - Real.pi * v by ring, Real.sin_pi_sub]
        have hsin_pos : 0 < Real.sin (Real.pi * (1 - v)) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith))
            (by nlinarith [Real.pi_pos, hv0'])
        simp only [ne_of_gt hv0', hv_ne1, ↓reduceIte, hsin_eq]
        field_simp [Real.pi_ne_zero, (sub_pos.mpr hv_lt1).ne', hsin_pos.ne']
      · have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩
        have h_eq : ∀ᶠ v in 𝓝 u, h v = (1 - v) / Real.sin (Real.pi * v) - 1 / (Real.pi * v) := by
          filter_upwards [isOpen_Ioo.mem_nhds hu_Ioo] with v hv
          simp [h, ne_of_gt hv.1, ne_of_lt hv.2]
        refine ContinuousAt.continuousWithinAt ?_
        rw [continuousAt_congr h_eq]
        have hsin_ne : Real.sin (Real.pi * u) ≠ 0 :=
          (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu_Ioo.1)
            (by nlinarith [Real.pi_pos, hu_Ioo.2])).ne'
        refine ContinuousAt.sub ?_ ?_
        · exact (continuous_const.sub continuous_id).continuousAt.div
            (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt hsin_ne
        · exact continuousAt_const.div (continuous_const.mul continuous_id).continuousAt
            (mul_ne_zero Real.pi_ne_zero hu0)
  -- Step 2: Integrability of g and partial sum identity
  let g : ℝ → ℝ := fun u ↦
    (1 - u) * Real.sin (Real.pi * u + 2 * Real.pi * t * u) / Real.sin (Real.pi * u)
  have h_ae_Ioo : ∀ᵐ u ∂(volume.restrict (Set.uIoc (0 : ℝ) 1)), u ∈ Set.Ioo (0 : ℝ) 1 := by
    have h_ne1 : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae h_ne1] with u hu hu1
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    exact ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
  have hg_int : IntervalIntegrable g volume 0 1 := by
    have h1 : IntervalIntegrable (fun u : ℝ ↦ h u * Real.sin ((Real.pi + 2 * Real.pi * t) * u))
        volume 0 1 :=
      (hh_cont.mul ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousOn)).intervalIntegrable_of_Icc (by norm_num)
    have h2 : IntervalIntegrable (fun u : ℝ ↦ (1 / Real.pi) * (Real.sin ((Real.pi
        + 2 * Real.pi * t) * u) / u))
        volume 0 1 :=
      (h_sinc_int (Real.pi + 2 * Real.pi * t)).const_mul (1 / Real.pi)
    refine (h1.add h2).congr_ae ?_
    filter_upwards [h_ae_Ioo] with u hu
    have hsin_ne : Real.sin (Real.pi * u) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu.1)
        (by nlinarith [Real.pi_pos, hu.2])).ne'
    simp only [h, g, ne_of_gt hu.1, ne_of_lt hu.2, ↓reduceIte]
    rw [show Real.pi * u + 2 * Real.pi * t * u = (Real.pi + 2 * Real.pi * t) * u by ring]
    field_simp [Real.pi_ne_zero, hu.1.ne', hsin_ne]
    ring
  have h_partial : ∀ N : ℕ,
      (Real.sin (Real.pi * t) / Real.pi) ^ 2 *
          (∑ n ∈ Finset.range (N + 1), 1 / (t - (n : ℝ)) ^ 2) =
        (∫ u in (0 : ℝ)..1, g u) +
          (1 / Real.pi) *
            (∫ u in (0 : ℝ)..1,
              Real.sin (((2 * (N : ℝ) + 1) * Real.pi - 2 * Real.pi * t) * u) / u) +
          (∫ u in (0 : ℝ)..1,
            h u * Real.sin (((2 * (N : ℝ) + 1) * Real.pi - 2 * Real.pi * t) * u)) := by
    intro N
    set ω : ℝ := (2 * (N : ℝ) + 1) * Real.pi - 2 * Real.pi * t
    have h_term : ∀ n : ℕ,
        (Real.sin (Real.pi * t) / Real.pi) ^ 2 * (1 / (t - (n : ℝ)) ^ 2) =
          ∫ u in (0 : ℝ)..1,
              (1 - u) * (2 * Real.cos (2 * Real.pi * t * u - 2 * Real.pi * (n : ℝ) * u)) := by
      intro n
      have ha : t - (n : ℝ) ≠ 0 := sub_ne_zero.mpr (by simpa using ht (n : ℤ))
      have h_int := intervalIntegral_one_sub_mul_cos ha
      have h_sin_sq : (Real.sin (Real.pi * (t - (n : ℝ)))) ^ 2 = (Real.sin (Real.pi * t)) ^ 2 := by
        rw [show Real.pi * (t - (n : ℝ)) = Real.pi * t - (n : ℝ) * Real.pi by ring,
          Real.sin_sub_nat_mul_pi, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      have h_mul2 : ∫ u in (0 : ℝ)..1,
          (1 - u) * (2 * Real.cos (2 * Real.pi * t * u - 2 * Real.pi * (n : ℝ) * u)) =
          2 * ∫ u in (0 : ℝ)..1, (1 - u) * Real.cos (2 * Real.pi * (t - (n : ℝ)) * u) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext u
        rw [show 2 * Real.pi * t * u - 2 * Real.pi * (n : ℝ) * u =
          2 * Real.pi * (t - (n : ℝ)) * u by ring]
        ring
      rw [h_mul2, h_int]
      have h_eq1 : 2 * ((Real.sin (Real.pi * (t - (n : ℝ))) / (Real.pi * (t - (n : ℝ)))) ^ 2 / 2) =
          (Real.sin (Real.pi * (t - (n : ℝ)))) ^ 2 / (Real.pi ^ 2 * (t - (n : ℝ)) ^ 2) := by
        field_simp [Real.pi_ne_zero, ha]
      rw [h_eq1, h_sin_sq]
      field_simp [Real.pi_ne_zero, ha]
    rw [Finset.mul_sum]
    simp_rw [h_term]
    have h_cont_term : ∀ n : ℕ, Continuous (fun u : ℝ ↦
        (1 - u) * (2 * Real.cos (2 * Real.pi * t * u - 2 * Real.pi * (n : ℝ) * u))) := by
      intro n
      exact (continuous_const.sub continuous_id).mul
        (continuous_const.mul (Real.continuous_cos.comp
          ((continuous_const.mul continuous_id).sub (continuous_const.mul continuous_id))))
    have h_cont_sum : ∀ M : ℕ, Continuous (fun u : ℝ ↦ ∑ n ∈ Finset.range M,
        (1 - u) * (2 * Real.cos (2 * Real.pi * t * u - 2 * Real.pi * (n : ℝ) * u))) := by
      intro M
      induction M with
      | zero => simpa using continuous_const
      | succ k ih =>
        have : (fun u : ℝ ↦ ∑ n ∈ Finset.range (k + 1),
            (1 - u) * (2 * Real.cos (2 * Real.pi * t * u - 2 * Real.pi * (n : ℝ) * u))) =
          (fun u : ℝ ↦ (∑ n ∈ Finset.range k,
            (1 - u) * (2 * Real.cos (2 * Real.pi * t * u - 2 * Real.pi * (n : ℝ) * u))) +
            (1 - u) * (2 * Real.cos (2 * Real.pi * t * u - 2 * Real.pi * (k : ℝ) * u))) := by
          ext u; exact Finset.sum_range_succ _ k
        rw [this]
        exact ih.add (h_cont_term k)
    have h_sum_int : ∀ M : ℕ,
        ∑ n ∈ Finset.range M,
          ∫ u in (0 : ℝ)..1,
              (1 - u) * (2 * Real.cos (2 * Real.pi * t * u - 2 * Real.pi * (n : ℝ) * u)) =
        ∫ u in (0 : ℝ)..1, ∑ n ∈ Finset.range M,
          (1 - u) * (2 * Real.cos (2 * Real.pi * t * u - 2 * Real.pi * (n : ℝ) * u)) := by
      intro M
      induction M with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, ← intervalIntegral.integral_add
          ((h_cont_sum k).intervalIntegrable 0 1) ((h_cont_term k).intervalIntegrable 0 1)]
        congr 1; ext u; rw [Finset.sum_range_succ]
    rw [h_sum_int]
    have h_int_h : IntervalIntegrable (fun u : ℝ ↦ h u * Real.sin (ω * u)) volume 0 1 :=
      (hh_cont.mul ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousOn)).intervalIntegrable_of_Icc (by norm_num)
    have h_int_sinc : IntervalIntegrable (fun u : ℝ ↦ (1 / Real.pi) * (Real.sin (ω * u) / u))
        volume 0 1 := (h_sinc_int ω).const_mul (1 / Real.pi)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hg_int h_int_sinc,
      ← intervalIntegral.integral_add (hg_int.add h_int_sinc) h_int_h]
    refine intervalIntegral.integral_congr_ae ?_
    have h_ae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 → u ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have h_ne1 : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [h_ne1] with u hu1 hu
      exact ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
    filter_upwards [h_ae] with u hu_imp hu_mem
    have hu := hu_imp hu_mem
    rw [← Finset.mul_sum, sum_two_mul_cos_eq_div_sin hu t N]
    have hsin_ne : Real.sin (Real.pi * u) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu.1)
        (by nlinarith [Real.pi_pos, hu.2])).ne'
    have hsin_neg : Real.sin (2 * Real.pi * t * u - (2 * (N : ℝ) + 1) * Real.pi * u) =
        -Real.sin (ω * u) := by
      rw [← Real.sin_neg]
      congr 1; simp only [ω]; ring
    simp only [g, h, ne_of_gt hu.1, ne_of_lt hu.2, ↓reduceIte, hsin_neg]
    field_simp [Real.pi_ne_zero, hu.1.ne', hsin_ne]
    ring
  -- Step 3: Take limit as N → ∞ and deduce HasSum / tsum
  have h_ω_atTop : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) + 1) * Real.pi - 2 * Real.pi * t)
      atTop atTop := by
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun x : ℝ ↦ (2 * x + 1) * Real.pi - 2 * Real.pi * t) atTop atTop := by
      refine Tendsto.atTop_add ?_ tendsto_const_nhds
      exact ((tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ)
          < 2)).atTop_add tendsto_const_nhds).atTop_mul_const Real.pi_pos
    exact h2.comp h1
  have h_lim_rhs : Tendsto
      (fun N : ℕ ↦
        (∫ u in (0 : ℝ)..1, g u) +
          (1 / Real.pi) *
            (∫ u in (0 : ℝ)..1,
              Real.sin (((2 * (N : ℝ) + 1) * Real.pi - 2 * Real.pi * t) * u) / u) +
          (∫ u in (0 : ℝ)..1,
            h u * Real.sin (((2 * (N : ℝ) + 1) * Real.pi - 2 * Real.pi * t) * u)))
      atTop (𝓝 ((∫ u in (0 : ℝ)..1, g u) + 1 / 2)) := by
    have h1 : Tendsto
        (fun N : ℕ ↦ (1 / Real.pi) *
          (∫ u in (0 : ℝ)..1,
            Real.sin (((2 * (N : ℝ) + 1) * Real.pi - 2 * Real.pi * t) * u) / u))
        atTop (𝓝 (1 / 2)) := by
      have := (tendsto_intervalIntegral_sin_div_atTop.comp h_ω_atTop).const_mul (1 / Real.pi)
      rwa [show (1 / Real.pi) * (Real.pi / 2) = 1 / 2 by field_simp [Real.pi_ne_zero]] at this
    have h2 : Tendsto
        (fun N : ℕ ↦ ∫ u in (0 : ℝ)..1,
          h u * Real.sin (((2 * (N : ℝ) + 1) * Real.pi - 2 * Real.pi * t) * u))
        atTop (𝓝 0) :=
      (tendsto_intervalIntegral_continuousOn_mul_sin_atTop hh_cont).comp h_ω_atTop
    simpa only [add_zero] using ((tendsto_const_nhds.add h1).add h2)
  have hc_ne : (Real.sin (Real.pi * t) / Real.pi) ^ 2 ≠ 0 := by
    have hsin_ne : Real.sin (Real.pi * t) ≠ 0 := by
      intro h0
      rcases Real.sin_eq_zero_iff.mp h0 with ⟨k, hk⟩
      have : t = (k : ℝ) := by
        have := mul_right_cancel₀ Real.pi_ne_zero (show t * Real.pi = (k : ℝ) * Real.pi by linarith)
        exact this
      exact ht k this
    exact pow_ne_zero 2 (div_ne_zero hsin_ne Real.pi_ne_zero)
  have h_lim_sum : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, 1 / (t - (n : ℝ)) ^ 2)
      atTop (𝓝 (((∫ u in (0 : ℝ)..1, g u) + 1 / 2) / (Real.sin (Real.pi * t) / Real.pi) ^ 2)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have h_div := (h_lim_rhs.congr (fun N ↦ (h_partial N).symm)).div_const
      ((Real.sin (Real.pi * t) / Real.pi) ^ 2)
    refine h_div.congr (fun N ↦ ?_)
    exact mul_div_cancel_left₀ _ hc_ne
  have h_hasSum : HasSum (fun n : ℕ ↦ 1 / (t - (n : ℝ)) ^ 2)
      (((∫ u in (0 : ℝ)..1, g u) + 1 / 2) / (Real.sin (Real.pi * t) / Real.pi) ^ 2) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity) _).mpr h_lim_sum
  have h_eq : (Real.sin (Real.pi * t) / Real.pi) ^ 2 * (∑' n : ℕ, 1 / (t - (n : ℝ)) ^ 2) =
      (∫ u in (0 : ℝ)..1, g u) + 1 / 2 := by
    rw [h_hasSum.tsum_eq, mul_div_cancel₀ _ hc_ne]
  -- Step 4: Combine with prawitzMajorant definition and intervalIntegral_sin_div_pi
  have ht0 : t ≠ 0 := by simpa using ht 0
  have h_sin_int :
      IntervalIntegrable (fun u ↦ Real.sin (2 * Real.pi * t * u) / Real.pi) volume 0 1 :=
    ((Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).div_const Real.pi).intervalIntegrable 0 1
  have h_maj : prawitzMajorant 1 (2 * Real.pi * t) =
      1 / 2 + (∫ u in (0 : ℝ)..1, g u) +
        ∫ u in (0 : ℝ)..1, Real.sin (2 * Real.pi * t * u) / Real.pi := by
    rw [prawitzMajorant, add_assoc, ← intervalIntegral.integral_add hg_int h_sin_int]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have h_ae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 → u ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have h_ne1 : ∀ᵐ u : ℝ ∂volume, u ≠ 1 := by rw [ae_iff]; simp
      filter_upwards [h_ne1] with u hu1 hu
      exact ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
    filter_upwards [h_ae] with u hu_imp hu_mem
    have hu := hu_imp hu_mem
    rw [prawitzKernel_def]
    simp only [ne_of_gt hu.1, hu, ↓reduceIte, one_mul, g]
    ring_nf
  rw [h_maj, intervalIntegral_sin_div_pi ht0, mul_add, h_eq]
  ring

lemma summable_inv_sq_add_nat {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℕ ↦ 1 / (s + (n : ℝ)) ^ 2) := by
  rw [← summable_nat_add_iff 1]
  refine summable_of_sum_range_le (c := 1 / s) (fun n ↦ by positivity) (fun N ↦ ?_)
  calc ∑ i ∈ Finset.range N, 1 / (s + ↑(i + 1)) ^ 2
      ≤ ∑ i ∈ Finset.range N, (1 / (s + ↑i) - 1 / (s + ↑(i + 1))) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : (0 : ℝ) < s + ↑i := by positivity
        have h2 : (0 : ℝ) < s + ↑(i + 1) := by positivity
        have hsub : 1 / (s + ↑i) - 1 / (s + ↑(i + 1)) = 1 / ((s + ↑i) * (s + ↑(i + 1))) := by
          field_simp
          push_cast
          ring
        rw [hsub]
        refine one_div_le_one_div_of_le (by positivity) ?_
        rw [sq]
        gcongr
        linarith
    _ = 1 / (s + ↑(0 : ℕ)) - 1 / (s + ↑N) := Finset.sum_range_sub' (fun i ↦ 1 / (s + ↑i)) N
    _ ≤ 1 / s := by
        simp only [Nat.cast_zero, add_zero, sub_le_self_iff]
        positivity

lemma inv_le_tsum_inv_sq_add_nat {s : ℝ} (hs : 0 < s) :
    1 / s ≤ ∑' n : ℕ, 1 / (s + (n : ℝ)) ^ 2 := by
  have hle : ∀ N : ℕ, 1 / s - 1 / (s + (N : ℝ)) ≤ ∑' n : ℕ, 1 / (s + (n : ℝ)) ^ 2 := by
    intro N
    have htel : 1 / s - 1 / (s + (N : ℝ)) =
        ∑ n ∈ Finset.range N, (1 / (s + (n : ℝ)) - 1 / (s + ((n + 1 : ℕ) : ℝ))) := by
      rw [Finset.sum_range_sub' (fun n : ℕ ↦ 1 / (s + (n : ℝ))) N]
      simp
    rw [htel]
    calc
      ∑ n ∈ Finset.range N, (1 / (s + (n : ℝ)) - 1 / (s + ((n + 1 : ℕ) : ℝ)))
          ≤ ∑ n ∈ Finset.range N, 1 / (s + (n : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            have hpos : 0 < s + (n : ℝ) := by positivity
            have hpos1 : 0 < s + ((n + 1 : ℕ) : ℝ) := by positivity
            rw [div_sub_div _ _ hpos.ne' hpos1.ne']
            have hnum : 1 * (s + ((n + 1 : ℕ) : ℝ)) - (s + (n : ℝ)) * 1 = 1 := by
              push_cast
              ring
            rw [hnum]
            refine one_div_le_one_div_of_le (sq_pos_of_pos hpos) ?_
            rw [sq]
            have hle' : s + (n : ℝ) ≤ s + ((n + 1 : ℕ) : ℝ) := by
              push_cast
              linarith
            nlinarith
      _ ≤ ∑' n : ℕ, 1 / (s + (n : ℝ)) ^ 2 :=
            (summable_inv_sq_add_nat hs).sum_le_tsum (Finset.range N) (fun n _ ↦ by positivity)
  have htend : Tendsto (fun N : ℕ ↦ 1 / s - 1 / (s + (N : ℝ))) atTop (𝓝 (1 / s)) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_left atTop s tendsto_natCast_atTop_atTop))
  exact le_of_tendsto htend (Eventually.of_forall hle)

lemma tsum_inv_sq_add_nat_succ_le_inv {t : ℝ} (ht : 0 < t) :
    ∑' m : ℕ, 1 / (t + ((m + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / t := by
  have hs : Summable (fun m : ℕ ↦ 1 / (t + ((m + 1 : ℕ) : ℝ)) ^ 2) := by
    have h := summable_inv_sq_add_nat (s := t + 1) (by linarith)
    convert h using 1
    ext m
    push_cast
    ring
  have hle : ∀ m : ℕ, 1 / (t + ((m + 1 : ℕ) : ℝ)) ^ 2 ≤
      1 / (t + (m : ℝ)) - 1 / (t + ((m + 1 : ℕ) : ℝ)) := by
    intro m
    have ha : 0 < t + (m : ℝ) := by positivity
    have hb : 0 < t + ((m + 1 : ℕ) : ℝ) := by positivity
    have hsub : 1 / (t + (m : ℝ)) - 1 / (t + ((m + 1 : ℕ) : ℝ)) =
        1 / ((t + (m : ℝ)) * (t + ((m + 1 : ℕ) : ℝ))) := by
      field_simp
      push_cast
      ring
    rw [hsub]
    gcongr
    push_cast
    nlinarith
  have hsum : ∀ N : ℕ, ∑ m ∈ Finset.range N, 1 / (t + ((m + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / t := by
    intro N
    calc ∑ m ∈ Finset.range N, 1 / (t + ((m + 1 : ℕ) : ℝ)) ^ 2
        ≤ ∑ m ∈ Finset.range N, (1 / (t + (m : ℝ)) - 1 / (t + ((m + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun m _ ↦ hle m
      _ = 1 / (t + ((0 : ℕ) : ℝ)) - 1 / (t + (N : ℝ)) :=
          Finset.sum_range_sub' (fun m : ℕ ↦ 1 / (t + (m : ℝ))) N
      _ ≤ 1 / t := by
          have : 0 < 1 / (t + (N : ℝ)) := by positivity
          simp only [Nat.cast_zero, add_zero]
          linarith
  exact le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall hsum)

lemma prawitzMajorant_nonneg (T x : ℝ) : 0 ≤ prawitzMajorant T x := by
  rw [prawitzMajorant_scale]
  have hnonint : ∀ t : ℝ, (∀ k : ℤ, t ≠ k) → 0 ≤ prawitzMajorant 1 (2 * Real.pi * t) := by
    intro t ht
    rw [prawitzMajorant_eq_tsum ht]
    apply mul_nonneg (sq_nonneg _)
    rcases lt_or_gt_of_ne (by simpa using ht 0) with hneg | hpos
    · have hs : 0 < -t := neg_pos.mpr hneg
      have hle := inv_le_tsum_inv_sq_add_nat hs
      have htsum : (∑' n : ℕ, 1 / (t - (n : ℝ)) ^ 2) = ∑' n : ℕ, 1 / (-t + (n : ℝ)) ^ 2 := by
        congr 1; ext n; congr 1; ring
      rw [htsum]
      have hdiv : 1 / (-t) = -(1 / t) := by ring
      linarith
    · exact add_nonneg (tsum_nonneg fun n => by positivity) (by positivity)
  set t := T * x / (2 * Real.pi)
  have htx : T * x = 2 * Real.pi * t := by
    dsimp [t]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp
  by_cases ht : ∀ k : ℤ, t ≠ k
  · rw [htx]
    exact hnonint t ht
  · push Not at ht
    rcases ht with ⟨k, hk⟩
    have hseq : ∀ n : ℕ, 0 ≤ prawitzMajorant 1 (2 * Real.pi * ((k : ℝ) + 1 / ((n : ℝ) + 2))) := by
      intro n
      apply hnonint
      intro m hm
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hlt : 1 / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have h1 : (k : ℝ) < (m : ℝ) := by linarith
      have h2 : (m : ℝ) < (k : ℝ) + 1 := by linarith
      have h1' : k < m := by exact_mod_cast h1
      have h2' : m < k + 1 := by exact_mod_cast h2
      omega
    have htend :
        Tendsto (fun n : ℕ => 2 * Real.pi * ((k : ℝ) + 1 / ((n : ℝ) + 2))) atTop (𝓝 (T * x)) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ => 2 * Real.pi * ((k : ℝ) + 1 / ((n : ℝ) + 2))) atTop
          (𝓝 (2 * Real.pi * ((k : ℝ) + 0))) :=
        (tendsto_const_nhds.add h0).const_mul (2 * Real.pi)
      simpa [htx, hk] using h1
    exact ge_of_tendsto ((continuous_prawitzMajorant 1).continuousAt.tendsto.comp htend)
      (Eventually.of_forall hseq)

lemma one_le_prawitzMajorant_of_nonneg {T x : ℝ} (hT : 0 < T) (hx : 0 ≤ x) :
    1 ≤ prawitzMajorant T x := by
  have hmain : ∀ t : ℝ, 0 < t → (∀ k : ℤ, t ≠ k) → 1 ≤ prawitzMajorant 1 (2 * Real.pi * t) := by
    intro t ht hne
    have hne_neg : ∀ k : ℤ, -t ≠ k := fun k hk => hne (-k) (by push_cast; linarith)
    have hadd := prawitzMajorant_add_neg 1 (2 * Real.pi * t)
    have hint : ∫ u in (0 : ℝ)..1, (1 - u) * Real.cos (1 * u * (2 * Real.pi * t)) =
        (Real.sin (Real.pi * t) / (Real.pi * t)) ^ 2 / 2 := by
      have heq : (fun u : ℝ => (1 - u) * Real.cos (1 * u * (2 * Real.pi * t))) =
          fun u : ℝ => (1 - u) * Real.cos (2 * Real.pi * t * u) := by
        ext u; ring_nf
      rw [heq, intervalIntegral_one_sub_mul_cos ht.ne']
    rw [hint] at hadd
    have hneg : prawitzMajorant 1 (-(2 * Real.pi * t)) =
        (Real.sin (Real.pi * t) / Real.pi) ^ 2 *
          ((∑' n : ℕ, 1 / (t + (n : ℝ)) ^ 2) - 1 / t) := by
      have h1 : -(2 * Real.pi * t) = 2 * Real.pi * (-t) := by ring
      rw [h1, prawitzMajorant_eq_tsum hne_neg]
      have hsin : (Real.sin (Real.pi * (-t)) / Real.pi) ^ 2 =
          (Real.sin (Real.pi * t) / Real.pi) ^ 2 := by
        rw [mul_neg, Real.sin_neg, neg_div, neg_sq]
      have hsum : (∑' n : ℕ, 1 / (-t - (n : ℝ)) ^ 2) =
          ∑' n : ℕ, 1 / (t + (n : ℝ)) ^ 2 := by
        congr 1; ext n; congr 1; ring
      rw [hsin, hsum]
      ring
    have hsplit : ∑' n : ℕ, 1 / (t + (n : ℝ)) ^ 2 =
        1 / t ^ 2 + ∑' m : ℕ, 1 / (t + ((m + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [(summable_inv_sq_add_nat ht).tsum_eq_zero_add]
      simp
    have hle_neg : prawitzMajorant 1 (-(2 * Real.pi * t)) ≤
        (Real.sin (Real.pi * t) / (Real.pi * t)) ^ 2 := by
      rw [hneg, hsplit]
      have h1 : (∑' m : ℕ, 1 / (t + ((m + 1 : ℕ) : ℝ)) ^ 2) ≤ 1 / t :=
        tsum_inv_sq_add_nat_succ_le_inv ht
      have h2 : (Real.sin (Real.pi * t) / Real.pi) ^ 2 *
          (1 / t ^ 2 + ∑' m : ℕ, 1 / (t + ((m + 1 : ℕ) : ℝ)) ^ 2 - 1 / t) ≤
          (Real.sin (Real.pi * t) / Real.pi) ^ 2 * (1 / t ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        linarith
      have h3 : (Real.sin (Real.pi * t) / Real.pi) ^ 2 * (1 / t ^ 2) =
          (Real.sin (Real.pi * t) / (Real.pi * t)) ^ 2 := by ring
      linarith
    linarith
  rw [prawitzMajorant_scale]
  set y := T * x
  have hy : 0 ≤ y := mul_nonneg hT.le hx
  set t := y / (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have ht : 0 ≤ t := div_nonneg hy h2pi.le
  have hy_eq : y = 2 * Real.pi * t := by
    dsimp [t]; field_simp
  by_cases hne : ∀ k : ℤ, t ≠ k
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (fun h => hne 0 (by simpa using h.symm))
    rw [hy_eq]
    exact hmain t ht_pos hne
  · push Not at hne
    rcases hne with ⟨k, hk⟩
    have hf : Tendsto (fun n : ℕ => 2 * Real.pi * ((k : ℝ) + 1 / ((n : ℝ) + 2)))
        atTop (𝓝 y) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun n : ℕ => 2 * Real.pi * ((k : ℝ) + 1 / ((n : ℝ) + 2)))
          atTop (𝓝 (2 * Real.pi * ((k : ℝ) + 0))) :=
        tendsto_const_nhds.mul (tendsto_const_nhds.add h1)
      simpa [hy_eq, hk] using h2
    have hcomp : Tendsto (fun n : ℕ =>
        prawitzMajorant 1 (2 * Real.pi * ((k : ℝ) + 1 / ((n : ℝ) + 2))))
        atTop (𝓝 (prawitzMajorant 1 y)) :=
      (continuous_prawitzMajorant 1).continuousAt.tendsto.comp hf
    refine ge_of_tendsto hcomp (Eventually.of_forall fun n => ?_)
    refine hmain ((k : ℝ) + 1 / ((n : ℝ) + 2)) ?_ ?_
    · have hk0 : (0 : ℝ) ≤ (k : ℝ) := hk ▸ ht
      positivity
    · intro m hm
      have h0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have h1 : 1 / ((n : ℝ) + 2) < (1 : ℝ) := by
        rw [div_lt_one (by positivity)]
        linarith
      have hlt1 : (k : ℝ) < (m : ℝ) := by linarith
      have hlt2 : (m : ℝ) < (k : ℝ) + 1 := by linarith
      have hlt1' : k < m := by exact_mod_cast hlt1
      have hlt2' : m < k + 1 := by exact_mod_cast hlt2
      omega

/-- The Beurling–Vaaler–Prawitz majorant dominates the indicator of `[0, ∞)`. -/
theorem indicator_Ici_le_prawitzMajorant {T : ℝ} (hT : 0 < T) (x : ℝ) :
    (Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ) x ≤ prawitzMajorant T x := by
  by_cases hx : 0 ≤ x
  · simp only [Set.indicator_apply, Set.mem_Ici, hx, ↓reduceIte, Pi.one_apply]
    exact one_le_prawitzMajorant_of_nonneg hT hx
  · simp only [Set.indicator_apply, Set.mem_Ici, hx, ↓reduceIte]
    exact prawitzMajorant_nonneg T x

/-- The Beurling–Vaaler–Prawitz minorant is dominated by the indicator of `(0, ∞)`. -/
theorem prawitzMinorant_le_indicator_Ioi {T : ℝ} (hT : 0 < T) (x : ℝ) :
    prawitzMinorant T x ≤ (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) x := by
  have h := indicator_Ici_le_prawitzMajorant hT (-x)
  rw [prawitzMinorant]
  simp only [Set.indicator, Set.mem_Ici, Set.mem_Ioi, Pi.one_apply] at h ⊢
  split_ifs at h ⊢ <;> linarith

end PaperLib.Probability.CentralLimitTheorem.BerryEsseen.PrawitzSmoothing
