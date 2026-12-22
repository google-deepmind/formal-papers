module

public import TauCeti.Analysis.SpecialFunctions.Gamma.Log
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Sector
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Second-Order Stirling–Binet Asymptotics for `logGamma`

This module develops the second-order Stirling–Binet remainder for the normalized holomorphic
logarithm of the Gamma function `TauCeti.logGamma` on the open right half-plane `0 < s.re`,
together with its fourth-order periodic Bernoulli integral representation, uniform norm bounds,
explicit vertical-line bounds, and elementary complex logarithm shift identities.

## Main declarations

* `Complex.stirlingRemainder₂`: the second-order Stirling–Binet remainder
  `TauCeti.logGamma s - ((s - 1/2) * log s - s + log (2π) / 2 + (12 * s)⁻¹)`.
* `Complex.stirlingRemainder₂_def`: definitional unfolding of `Complex.stirlingRemainder₂`.
* `Complex.stirlingRemainder₂_eq_integral`: exact fourth-order periodic Bernoulli integral
  representation on `0 < s.re`.
* `Complex.norm_stirlingRemainder₂_le`: uniform norm bound
  `‖stirlingRemainder₂ s‖ ≤ π / (256 * ‖s‖ ^ 3)` on `0 < s.re`.
* `Complex.norm_stirlingRemainder₂_one_add_mul_I_le`: vertical-line bound `≤ 1 / (180 * T)` at
  `s = 1 + T * I` for `1 ≤ T`.
* `Complex.norm_stirlingRemainder₂_half_add_mul_I_le`: vertical-line bound `≤ 2 / (225 * T)` at
  `s = 1/2 + T * I` for `1 ≤ T`.
* `Complex.re_log_one_add_div_mul_I`, `Complex.im_log_one_add_div_mul_I`,
  `Complex.im_log_add_mul_I`, `Complex.log_add_mul_I_eq`,
  `Complex.abs_im_log_one_add_div_mul_I_le`, `Complex.abs_re_log_one_add_div_mul_I_le`:
  elementary real/imaginary parts and bounds for complex logarithms on vertical lines.
-/

public section

open Complex Real Filter Set Topology MeasureTheory intervalIntegral

namespace Complex

/-- The second-order Stirling–Binet remainder of the normalized holomorphic logarithm of Gamma:
`logGamma s - ((s - 1 / 2) * log s - s + log (2 * π) / 2 + (12 * s)⁻¹)`. -/
noncomputable def stirlingRemainder₂ (s : ℂ) : ℂ :=
  TauCeti.logGamma s -
    ((s - 1 / 2) * Complex.log s - s + (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * s)⁻¹)

/-- Definitional formula for `Complex.stirlingRemainder₂`. -/
theorem stirlingRemainder₂_def (s : ℂ) :
    stirlingRemainder₂ s =
      TauCeti.logGamma s -
        ((s - 1 / 2) * Complex.log s - s + (Real.log (2 * Real.pi) / 2 : ℝ) + (12 * s)⁻¹) := by
  rfl

private theorem mem_slitPlane_of_re_pos {s : ℂ} (hs : 0 < s.re) : s ∈ slitPlane :=
  mem_slitPlane_iff.mpr (Or.inl hs)

private theorem add_ofReal_re_pos {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 ≤ t) :
    0 < (s + (t : ℂ)).re := by
  simp only [add_re, ofReal_re]
  linarith

private theorem add_ofReal_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 ≤ t) :
    s + (t : ℂ) ≠ 0 := by
  intro h
  have := add_ofReal_re_pos hs ht
  rw [h, zero_re] at this
  exact lt_irrefl 0 this

private theorem sq_norm_add_sq_le_sq_norm_add_ofReal {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖s‖ ^ 2 + t ^ 2 ≤ ‖s + (t : ℂ)‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
  nlinarith

private theorem fract_mul_one_sub_fract_sq_bounds (t : ℝ) :
    0 ≤ (Int.fract t * (1 - Int.fract t)) ^ 2 ∧
      (Int.fract t * (1 - Int.fract t)) ^ 2 ≤ 1 / 16 := by
  have h0 : 0 ≤ Int.fract t := Int.fract_nonneg t
  have h1 : Int.fract t < 1 := Int.fract_lt_one t
  have hprod0 : 0 ≤ Int.fract t * (1 - Int.fract t) := mul_nonneg h0 (by linarith)
  have hprod1 : Int.fract t * (1 - Int.fract t) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (Int.fract t - 1 / 2)]
  exact ⟨sq_nonneg _, by nlinarith⟩

/-- The elementary step difference of `stirlingRemainder₂` over a unit shift `s ↦ s + 1`. -/
private theorem stirlingRemainder₂_sub_add_one {s : ℂ} (hs : 0 < s.re) :
    stirlingRemainder₂ s - stirlingRemainder₂ (s + 1) =
      -(1 / 4 : ℂ) * ∫ t in (0 : ℝ)..1, (((t * (1 - t)) ^ 2 : ℝ) : ℂ) / (s + (t : ℂ)) ^ 4 := by
  have hs0 : s ≠ 0 := by simpa using add_ofReal_ne_zero_of_re_pos hs le_rfl
  have hs1 : s + 1 ≠ 0 := by simpa using add_ofReal_ne_zero_of_re_pos hs zero_le_one
  let G : ℝ → ℂ := fun t ↦
    (t : ℂ) - 2 * (2 * s + 1) * Complex.log (s + (t : ℂ)) -
      (6 * s ^ 2 + 6 * s + 1) / (s + (t : ℂ)) +
      s * (s + 1) * (2 * s + 1) / (s + (t : ℂ)) ^ 2 -
      s ^ 2 * (s + 1) ^ 2 / (3 * (s + (t : ℂ)) ^ 3)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt G ((((t * (1 - t)) ^ 2 : ℝ) : ℂ) / (s + (t : ℂ)) ^ 4) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hst_re : 0 < (s + (t : ℂ)).re := add_ofReal_re_pos hs ht.1
    have hst_slit : s + (t : ℂ) ∈ slitPlane := mem_slitPlane_of_re_pos hst_re
    have hst_ne : s + (t : ℂ) ≠ 0 := add_ofReal_ne_zero_of_re_pos hs ht.1
    have h_ofR : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := (hasDerivAt_id (t : ℂ)).comp_ofReal
    have h_addC : HasDerivAt (fun z : ℂ ↦ s + z) 1 (t : ℂ) := (hasDerivAt_id (t : ℂ)).const_add s
    have h_log : HasDerivAt (fun u : ℝ ↦ Complex.log (s + (u : ℂ))) ((s + (t : ℂ))⁻¹) t := by
      simpa using ((Complex.hasDerivAt_log hst_slit).comp (t : ℂ) h_addC).comp_ofReal
    have h_inv1 : HasDerivAt (fun u : ℝ ↦ (s + (u : ℂ))⁻¹) (-1 / (s + (t : ℂ)) ^ 2) t := by
      have h := (h_addC.inv hst_ne).comp_ofReal
      refine h.congr_deriv ?_
      simp [neg_div]
    have h_inv2 : HasDerivAt (fun u : ℝ ↦ ((s + (u : ℂ)) ^ 2)⁻¹) (-2 / (s + (t : ℂ)) ^ 3) t := by
      have hpow : HasDerivAt (fun z : ℂ ↦ (s + z) ^ 2) (2 * (s + (t : ℂ))) (t : ℂ) := by
        simpa [Pi.pow_def] using h_addC.pow 2
      have h := (hpow.inv (pow_ne_zero 2 hst_ne)).comp_ofReal
      refine h.congr_deriv ?_
      field_simp [hst_ne]
    have h_inv3 : HasDerivAt (fun u : ℝ ↦ ((s + (u : ℂ)) ^ 3)⁻¹) (-3 / (s + (t : ℂ)) ^ 4) t := by
      have hpow : HasDerivAt (fun z : ℂ ↦ (s + z) ^ 3) (3 * (s + (t : ℂ)) ^ 2) (t : ℂ) := by
        simpa [Pi.pow_def] using h_addC.pow 3
      have h := (hpow.inv (pow_ne_zero 3 hst_ne)).comp_ofReal
      refine h.congr_deriv ?_
      field_simp [hst_ne]
    have hG : HasDerivAt G
        (1 - 2 * (2 * s + 1) * (s + (t : ℂ))⁻¹ -
          (6 * s ^ 2 + 6 * s + 1) * (-1 / (s + (t : ℂ)) ^ 2) +
          s * (s + 1) * (2 * s + 1) * (-2 / (s + (t : ℂ)) ^ 3) -
          s ^ 2 * (s + 1) ^ 2 / 3 * (-3 / (s + (t : ℂ)) ^ 4)) t := by
      have hGeq : G = fun u : ℝ ↦
          (u : ℂ) - 2 * (2 * s + 1) * Complex.log (s + (u : ℂ)) -
            (6 * s ^ 2 + 6 * s + 1) * (s + (u : ℂ))⁻¹ +
            s * (s + 1) * (2 * s + 1) * ((s + (u : ℂ)) ^ 2)⁻¹ -
            (s ^ 2 * (s + 1) ^ 2 / 3) * ((s + (u : ℂ)) ^ 3)⁻¹ := by
        ext u
        simp only [G, div_eq_mul_inv, mul_inv_rev]
        ring
      rw [hGeq]
      exact (((h_ofR.sub (h_log.const_mul _)).sub (h_inv1.const_mul _)).add
        (h_inv2.const_mul _)).sub (h_inv3.const_mul _)
    refine hG.congr_deriv ?_
    push_cast
    field_simp [hst_ne]
    ring
  have hcont : ContinuousOn (fun t : ℝ ↦ (((t * (1 - t)) ^ 2 : ℝ) : ℂ) / (s + (t : ℂ)) ^ 4)
      (Icc 0 1) := by
    refine (continuous_ofReal.comp (by fun_prop)).continuousOn.div
      ((continuousOn_const.add continuous_ofReal.continuousOn).pow 4) ?_
    intro t ht
    exact pow_ne_zero 4 (add_ofReal_ne_zero_of_re_pos hs ht.1)
  have hint := integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable_of_Icc zero_le_one)
  rw [hint, stirlingRemainder₂_def, stirlingRemainder₂_def,
    TauCeti.logGamma_add_one (mem_slitPlane_of_re_pos hs)]
  simp only [G, ofReal_one, ofReal_zero, add_zero]
  field_simp [hs0, hs1]
  ring

/-- The half-line integral `∫_{t > 0} ((a ^ 2 + t ^ 2) ^ 2)⁻¹ dt = π / (4 * a ^ 3)` for `0 < a`,
together with integrability. -/
private theorem integrableOn_and_integral_Ioi_inv_sq_add_sq_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ ((a ^ 2 + t ^ 2) ^ 2)⁻¹) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), ((a ^ 2 + t ^ 2) ^ 2)⁻¹ = Real.pi / (4 * a ^ 3) := by
  let H : ℝ → ℝ := fun t ↦
    Real.arctan (t / a) / (2 * a ^ 3) + t / (2 * a ^ 2 * (a ^ 2 + t ^ 2))
  have hcont : ContinuousWithinAt H (Ici 0) 0 := by
    refine Continuous.continuousWithinAt ?_
    refine ((Real.continuous_arctan.comp (continuous_id.div_const a)).div_const _).add ?_
    exact continuous_id.div (by fun_prop) fun t ↦ by positivity
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt H (((a ^ 2 + t ^ 2) ^ 2)⁻¹) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.arctan (u / a) / (2 * a ^ 3))
        ((1 + (t / a) ^ 2)⁻¹ * a⁻¹ / (2 * a ^ 3)) t := by
      have hd := ((hasDerivAt_id t).div_const a).arctan.div_const (2 * a ^ 3)
      simpa [div_eq_mul_inv] using hd
    have hden : HasDerivAt (fun u : ℝ ↦ 2 * a ^ 2 * (a ^ 2 + u ^ 2))
        (2 * a ^ 2 * (2 * t)) t := by
      simpa using (((hasDerivAt_id t).pow 2).const_add (a ^ 2)).const_mul (2 * a ^ 2)
    have h2 := (hasDerivAt_id t).div hden (by positivity)
    refine (h1.add h2).congr_deriv ?_
    have hpos : a ^ 2 + t ^ 2 ≠ 0 := by positivity
    simp only [id]
    field_simp [ha.ne', hpos]
    ring
  have hlim : Tendsto H atTop (𝓝 (Real.pi / (4 * a ^ 3))) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.arctan (t / a) / (2 * a ^ 3)) atTop
        (𝓝 ((Real.pi / 2) / (2 * a ^ 3))) :=
      ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
        (tendsto_id.atTop_div_const ha)).div_const (2 * a ^ 3)
    have h2 : Tendsto (fun t : ℝ ↦ t / (2 * a ^ 2 * (a ^ 2 + t ^ 2))) atTop (𝓝 0) := by
      have hhi : Tendsto (fun t : ℝ ↦ (2 * a ^ 2)⁻¹ * t⁻¹) atTop (𝓝 ((2 * a ^ 2)⁻¹ * 0)) :=
        tendsto_inv_atTop_zero.const_mul (2 * a ^ 2)⁻¹
      rw [mul_zero] at hhi
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with t ht
        positivity
      · filter_upwards [eventually_gt_atTop 0] with t ht
        rw [div_le_iff₀ (by positivity)]
        have : (2 * a ^ 2)⁻¹ * t⁻¹ * (2 * a ^ 2 * (a ^ 2 + t ^ 2)) = (a ^ 2 + t ^ 2) * t⁻¹ := by
          field_simp [ha.ne', ht.ne']
        rw [this, le_mul_inv_iff₀ ht]
        nlinarith
    have hsum := h1.add h2
    simpa [div_div, show (2 : ℝ) * (2 * a ^ 3) = 4 * a ^ 3 by ring] using hsum
  have hnonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ ((a ^ 2 + t ^ 2) ^ 2)⁻¹ := fun _ _ ↦ by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnonneg hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv hnonneg hlim]
  simp [H]

private theorem integrableOn_fract_kernel {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (((Int.fract t * (1 - Int.fract t)) ^ 2 : ℝ) : ℂ) / (s + (t : ℂ)) ^ 4)
      (Ioi 0) := by
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr (by simpa using add_ofReal_ne_zero_of_re_pos hs le_rfl)
  have hmaj := (integrableOn_and_integral_Ioi_inv_sq_add_sq_sq hs0).1.const_mul (1 / 16 : ℝ)
  refine hmaj.mono' ?_ ?_
  · have hnum : Measurable (fun t : ℝ ↦ (((Int.fract t * (1 - Int.fract t)) ^ 2 : ℝ) : ℂ)) :=
      continuous_ofReal.measurable.comp
        ((measurable_fract.mul (measurable_const.sub measurable_fract)).pow_const 2)
    have hden : Measurable (fun t : ℝ ↦ (s + (t : ℂ)) ^ 4) :=
      ((continuous_const.add continuous_ofReal).pow 4).measurable
    exact (hnum.div hden).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hq := fract_mul_one_sub_fract_sq_bounds t
    rw [abs_of_nonneg hq.1]
    have hsq := sq_norm_add_sq_le_sq_norm_add_ofReal hs ht.le
    have h4 : (‖s‖ ^ 2 + t ^ 2) ^ 2 ≤ ‖s + (t : ℂ)‖ ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hsq 2
    rw [div_eq_mul_inv]
    exact mul_le_mul hq.2 (inv_anti₀ (by positivity) h4) (by positivity) (by norm_num)

private theorem tendsto_stirlingRemainder₂_add_natCast {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun N : ℕ ↦ stirlingRemainder₂ (s + (N : ℂ))) atTop (𝓝 0) := by
  have hnorm_atTop : Tendsto (fun N : ℕ ↦ ‖s + (N : ℂ)‖) atTop atTop := by
    refine tendsto_atTop_mono (fun N : ℕ ↦ ?_)
      (tendsto_atTop_add_const_left atTop s.re tendsto_natCast_atTop_atTop)
    have hre : (s + (N : ℂ)).re = s.re + (N : ℝ) := by simp
    rw [← hre]
    exact Complex.re_le_norm _
  have h1 : Tendsto (fun N : ℕ ↦ (2 + (12 : ℝ)⁻¹) / ‖s + (N : ℂ)‖) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnorm_atTop
  refine squeeze_zero_norm (fun N ↦ ?_) h1
  have hreN : 0 < (s + (N : ℂ)).re := by
    simpa only [ofReal_natCast] using add_ofReal_re_pos hs (Nat.cast_nonneg N)
  have hneN : s + (N : ℂ) ≠ 0 := by
    simpa only [ofReal_natCast] using add_ofReal_ne_zero_of_re_pos hs (Nat.cast_nonneg N)
  have harg : |(s + (N : ℂ)).arg / 2| ≤ Real.pi / 4 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Complex.abs_arg_le_pi_div_two_iff.mpr hreN.le]
  have hcos : Real.sqrt 2 / 2 ≤ Real.cos ((s + (N : ℂ)).arg / 2) := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) harg
  have hcos_sq : (1 / 2 : ℝ) ≤ Real.cos ((s + (N : ℂ)).arg / 2) ^ 2 := by
    have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ Real.cos ((s + (N : ℂ)).arg / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcos 2
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    linarith
  have hnorm_pos : 0 < ‖s + (N : ℂ)‖ := norm_pos_iff.mpr hneN
  have hst : ‖TauCeti.logGamma (s + (N : ℂ)) -
      ((s + (N : ℂ) - 1 / 2) * Complex.log (s + (N : ℂ)) - (s + (N : ℂ)) +
        (Real.log (2 * Real.pi) / 2 : ℝ))‖ ≤ 2 / ‖s + (N : ℂ)‖ := by
    rw [← TauCeti.stirlingRemainder_def]
    have hlt := TauCeti.norm_stirlingRemainder_lt (mem_slitPlane_of_re_pos hreN)
    have hden : 6 * ‖s + (N : ℂ)‖ ≤
        12 * Real.cos ((s + (N : ℂ)).arg / 2) ^ 2 * ‖s + (N : ℂ)‖ := by nlinarith
    have hle1 : 1 / (12 * Real.cos ((s + (N : ℂ)).arg / 2) ^ 2 * ‖s + (N : ℂ)‖) ≤
        1 / (6 * ‖s + (N : ℂ)‖) := one_div_le_one_div_of_le (by positivity) hden
    have hle2 : 1 / (6 * ‖s + (N : ℂ)‖) ≤ 2 / ‖s + (N : ℂ)‖ := by
      rw [div_le_div_iff₀ (by positivity) hnorm_pos]
      nlinarith
    exact hlt.le.trans (hle1.trans hle2)
  have hsplit : stirlingRemainder₂ (s + (N : ℂ)) =
      (TauCeti.logGamma (s + (N : ℂ)) -
        ((s + (N : ℂ) - 1 / 2) * Complex.log (s + (N : ℂ)) - (s + (N : ℂ)) +
          (Real.log (2 * Real.pi) / 2 : ℝ))) - (12 * (s + (N : ℂ)))⁻¹ := by
    rw [stirlingRemainder₂_def]
    ring
  rw [hsplit]
  calc
    ‖(TauCeti.logGamma (s + (N : ℂ)) -
          ((s + (N : ℂ) - 1 / 2) * Complex.log (s + (N : ℂ)) - (s + (N : ℂ)) +
            (Real.log (2 * Real.pi) / 2 : ℝ))) - (12 * (s + (N : ℂ)))⁻¹‖
        ≤ ‖TauCeti.logGamma (s + (N : ℂ)) -
          ((s + (N : ℂ) - 1 / 2) * Complex.log (s + (N : ℂ)) - (s + (N : ℂ)) +
            (Real.log (2 * Real.pi) / 2 : ℝ))‖ + ‖(12 * (s + (N : ℂ)))⁻¹‖ := norm_sub_le _ _
    _ ≤ 2 / ‖s + (N : ℂ)‖ + (12 * ‖s + (N : ℂ)‖)⁻¹ := by
        gcongr
        rw [norm_inv, norm_mul, Complex.norm_ofNat]
    _ = (2 + (12 : ℝ)⁻¹) / ‖s + (N : ℂ)‖ := by
        rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

/-- Exact fourth-order periodic Bernoulli integral representation of the second-order
Stirling–Binet remainder on the open right half-plane `0 < s.re`:
`stirlingRemainder₂ s = -(1 / 4) * ∫_{t > 0} (fract t * (1 - fract t)) ^ 2 / (s + t) ^ 4 dt`. -/
theorem stirlingRemainder₂_eq_integral {s : ℂ} (hs : 0 < s.re) :
    stirlingRemainder₂ s =
      -(1 / 4 : ℂ) *
        ∫ t in Ioi (0 : ℝ),
          (((Int.fract t * (1 - Int.fract t)) ^ 2 : ℝ) : ℂ) / (s + (t : ℂ)) ^ 4 := by
  let f : ℝ → ℂ := fun t ↦
    (((Int.fract t * (1 - Int.fract t)) ^ 2 : ℝ) : ℂ) / (s + (t : ℂ)) ^ 4
  have hint : IntegrableOn f (Ioi 0) := integrableOn_fract_kernel hs
  have hstep (k : ℕ) :
      stirlingRemainder₂ (s + (k : ℂ)) - stirlingRemainder₂ (s + ((k + 1 : ℕ) : ℂ)) =
        -(1 / 4 : ℂ) * ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), f t := by
    have hk_re : 0 < (s + (k : ℂ)).re := by
      simpa only [ofReal_natCast] using add_ofReal_re_pos hs (Nat.cast_nonneg k)
    have hdiff := stirlingRemainder₂_sub_add_one hk_re
    rw [show s + (k : ℂ) + 1 = s + ((k + 1 : ℕ) : ℂ) by push_cast; ring] at hdiff
    rw [hdiff]
    congr 1
    have hcomp := intervalIntegral.integral_comp_add_right (f := f) (a := (0 : ℝ)) (b := 1) (k : ℝ)
    rw [zero_add, show (1 : ℝ) + (k : ℝ) = ((k + 1 : ℕ) : ℝ) by push_cast; ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hne1] with t ht hmem
    rw [uIoc_of_le zero_le_one] at hmem
    have ht0 : 0 ≤ t := hmem.1.le
    have ht1 : t < 1 := lt_of_le_of_ne hmem.2 ht
    have hfr : Int.fract (t + (k : ℝ)) = t := by
      rw [show (k : ℝ) = ((k : ℤ) : ℝ) by norm_cast, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨ht0, ht1⟩]
    simp only [f, hfr, ofReal_add, ofReal_natCast]
    ring_nf
  have htele (N : ℕ) :
      stirlingRemainder₂ s - stirlingRemainder₂ (s + (N : ℂ)) =
        -(1 / 4 : ℂ) * ∫ t in (0 : ℝ)..(N : ℝ), f t := by
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 := hstep N
      have hInt1 : IntervalIntegrable f volume (0 : ℝ) (N : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg N)).2
          (hint.mono_set Ioc_subset_Ioi_self)
      have hInt2 : IntervalIntegrable f volume (N : ℝ) ((N + 1 : ℕ) : ℝ) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)).2
          (hint.mono_set fun t ht ↦ lt_of_le_of_lt (Nat.cast_nonneg N) ht.1)
      calc
        stirlingRemainder₂ s - stirlingRemainder₂ (s + ((N + 1 : ℕ) : ℂ))
            = (stirlingRemainder₂ s - stirlingRemainder₂ (s + (N : ℂ))) +
              (stirlingRemainder₂ (s + (N : ℂ)) - stirlingRemainder₂ (s + ((N + 1 : ℕ) : ℂ))) := by
              ring
        _ = -(1 / 4 : ℂ) * (∫ t in (0 : ℝ)..(N : ℝ), f t) +
              -(1 / 4 : ℂ) * (∫ t in (N : ℝ)..((N + 1 : ℕ) : ℝ), f t) := by rw [ih, h1]
        _ = -(1 / 4 : ℂ) * ((∫ t in (0 : ℝ)..(N : ℝ), f t) +
              (∫ t in (N : ℝ)..((N + 1 : ℕ) : ℝ), f t)) := by ring
        _ = -(1 / 4 : ℂ) * ∫ t in (0 : ℝ)..((N + 1 : ℕ) : ℝ), f t := by
              rw [intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
  have hlim_lhs : Tendsto (fun N : ℕ ↦ stirlingRemainder₂ s - stirlingRemainder₂ (s + (N : ℂ)))
      atTop (𝓝 (stirlingRemainder₂ s)) := by
    simpa using tendsto_const_nhds.sub (tendsto_stirlingRemainder₂_add_natCast hs)
  have hlim_rhs : Tendsto (fun N : ℕ ↦ -(1 / 4 : ℂ) * ∫ t in (0 : ℝ)..(N : ℝ), f t)
      atTop (𝓝 (-(1 / 4 : ℂ) * ∫ t in Ioi (0 : ℝ), f t)) :=
    ((intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).comp
      tendsto_natCast_atTop_atTop).const_mul (-(1 / 4 : ℂ))
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun N ↦ (htele N).symm)

/-- Uniform norm bound on the second-order Stirling–Binet remainder on the open right half-plane
`0 < s.re`: `‖stirlingRemainder₂ s‖ ≤ π / (256 * ‖s‖ ^ 3)`. -/
theorem norm_stirlingRemainder₂_le {s : ℂ} (hs : 0 < s.re) :
    ‖stirlingRemainder₂ s‖ ≤ Real.pi / (256 * ‖s‖ ^ 3) := by
  have hs0 : 0 < ‖s‖ := norm_pos_iff.mpr (by simpa using add_ofReal_ne_zero_of_re_pos hs le_rfl)
  rw [stirlingRemainder₂_eq_integral hs, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
  have hpair := integrableOn_and_integral_Ioi_inv_sq_add_sq_sq hs0
  have hint_bound : ‖∫ t in Ioi (0 : ℝ),
      (((Int.fract t * (1 - Int.fract t)) ^ 2 : ℝ) : ℂ) / (s + (t : ℂ)) ^ 4‖ ≤
      ∫ t in Ioi (0 : ℝ), (1 / 16 : ℝ) * ((‖s‖ ^ 2 + t ^ 2) ^ 2)⁻¹ := by
    refine norm_integral_le_of_norm_le (hpair.1.const_mul (1 / 16 : ℝ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hq := fract_mul_one_sub_fract_sq_bounds t
    rw [abs_of_nonneg hq.1]
    have h4 : (‖s‖ ^ 2 + t ^ 2) ^ 2 ≤ ‖s + (t : ℂ)‖ ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (sq_norm_add_sq_le_sq_norm_add_ofReal hs ht.le) 2
    rw [div_eq_mul_inv]
    exact mul_le_mul hq.2 (inv_anti₀ (by positivity) h4) (by positivity) (by norm_num)
  calc
    1 / 4 * ‖∫ t in Ioi (0 : ℝ),
        (((Int.fract t * (1 - Int.fract t)) ^ 2 : ℝ) : ℂ) / (s + (t : ℂ)) ^ 4‖
        ≤ 1 / 4 * ∫ t in Ioi (0 : ℝ), (1 / 16 : ℝ) * ((‖s‖ ^ 2 + t ^ 2) ^ 2)⁻¹ := by
          gcongr
    _ = 1 / 4 * ((1 / 16 : ℝ) * (Real.pi / (4 * ‖s‖ ^ 3))) := by
          rw [MeasureTheory.integral_const_mul, hpair.2]
    _ = Real.pi / (256 * ‖s‖ ^ 3) := by ring

/-- Explicit vertical-line bound `‖stirlingRemainder₂ (1 + T * I)‖ ≤ 1 / (180 * T)` for
`1 ≤ T`. -/
theorem norm_stirlingRemainder₂_one_add_mul_I_le {T : ℝ} (hT : 1 ≤ T) :
    ‖stirlingRemainder₂ (1 + (T : ℂ) * I)‖ ≤ 1 / (180 * T) := by
  have hre : 0 < (1 + (T : ℂ) * I).re := by simp
  have hTpos : 0 < T := by linarith
  have hnorm_sq : ‖(1 : ℂ) + (T : ℂ) * I‖ ^ 2 = 1 + T ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp only [add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, one_im, mul_im, zero_add]
    ring
  have hnorm_pos : 0 < ‖(1 : ℂ) + (T : ℂ) * I‖ := by
    rw [norm_pos_iff]
    intro h
    have := congrArg Complex.re h
    simp at this
  refine (norm_stirlingRemainder₂_le hre).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsq : (180 * Real.pi * T) ^ 2 ≤ (256 * ‖(1 : ℂ) + (T : ℂ) * I‖ ^ 3) ^ 2 := by
    have hpow : (‖(1 : ℂ) + (T : ℂ) * I‖ ^ 3) ^ 2 = (1 + T ^ 2) ^ 3 := by
      rw [← pow_mul, mul_comm 3 2, pow_mul, hnorm_sq]
    have hpoly : 8 * T ^ 2 ≤ (1 + T ^ 2) ^ 3 := by
      have hT2 : 1 ≤ T ^ 2 := by nlinarith
      nlinarith [sq_nonneg (T ^ 2 - 1), mul_nonneg (sub_nonneg.mpr hT2) (sq_nonneg T)]
    have hpi_sq : (180 * Real.pi) ^ 2 ≤ (180 * 3.15) ^ 2 := by
      nlinarith [Real.pi_pos]
    calc
      (180 * Real.pi * T) ^ 2 = (180 * Real.pi) ^ 2 * T ^ 2 := by ring
      _ ≤ (180 * 3.15) ^ 2 * T ^ 2 := by gcongr
      _ ≤ 256 ^ 2 * (8 * T ^ 2) := by nlinarith [sq_nonneg T]
      _ ≤ 256 ^ 2 * (1 + T ^ 2) ^ 3 := by gcongr
      _ = (256 * ‖(1 : ℂ) + (T : ℂ) * I‖ ^ 3) ^ 2 := by rw [mul_pow, hpow]
  have hle := le_of_sq_le_sq hsq (by positivity)
  linarith

/-- Explicit vertical-line bound `‖stirlingRemainder₂ (1 / 2 + T * I)‖ ≤ 2 / (225 * T)` for
`1 ≤ T`. -/
theorem norm_stirlingRemainder₂_half_add_mul_I_le {T : ℝ} (hT : 1 ≤ T) :
    ‖stirlingRemainder₂ (1 / 2 + (T : ℂ) * I)‖ ≤ 2 / (225 * T) := by
  have hre : 0 < (1 / 2 + (T : ℂ) * I).re := by simp
  have hTpos : 0 < T := by linarith
  have hnorm_sq : ‖(1 / 2 : ℂ) + (T : ℂ) * I‖ ^ 2 = 1 / 4 + T ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat, mul_re, ofReal_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, add_im, inv_im, im_ofNat, neg_zero, zero_div,
      mul_im, zero_add]
    ring
  have hnorm_pos : 0 < ‖(1 / 2 : ℂ) + (T : ℂ) * I‖ := by
    rw [norm_pos_iff]
    intro h
    have := congrArg Complex.re h
    norm_num at this
  refine (norm_stirlingRemainder₂_le hre).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsq : (225 * Real.pi * T) ^ 2 ≤ (512 * ‖(1 / 2 : ℂ) + (T : ℂ) * I‖ ^ 3) ^ 2 := by
    have hpow : (‖(1 / 2 : ℂ) + (T : ℂ) * I‖ ^ 3) ^ 2 = (1 / 4 + T ^ 2) ^ 3 := by
      rw [← pow_mul, mul_comm 3 2, pow_mul, hnorm_sq]
    have hpoly : (125 / 64 : ℝ) * T ^ 2 ≤ (1 / 4 + T ^ 2) ^ 3 := by
      have hT2 : 1 ≤ T ^ 2 := by nlinarith
      have hfact : 64 * (1 / 4 + T ^ 2) ^ 3 - 125 * T ^ 2 =
          (T ^ 2 - 1) * (64 * T ^ 4 + 112 * T ^ 2 - 1) := by ring
      have hpos2 : 0 ≤ 64 * T ^ 4 + 112 * T ^ 2 - 1 := by nlinarith
      linarith [mul_nonneg (sub_nonneg.mpr hT2) hpos2]
    have hpi_sq : (225 * Real.pi) ^ 2 ≤ (225 * 3.15) ^ 2 := by
      nlinarith [Real.pi_pos]
    calc
      (225 * Real.pi * T) ^ 2 = (225 * Real.pi) ^ 2 * T ^ 2 := by ring
      _ ≤ (225 * 3.15) ^ 2 * T ^ 2 := by gcongr
      _ ≤ 512 ^ 2 * ((125 / 64 : ℝ) * T ^ 2) := by nlinarith [sq_nonneg T]
      _ ≤ 512 ^ 2 * (1 / 4 + T ^ 2) ^ 3 := by gcongr
      _ = (512 * ‖(1 / 2 : ℂ) + (T : ℂ) * I‖ ^ 3) ^ 2 := by rw [mul_pow, hpow]
  have hle := le_of_sq_le_sq hsq (by positivity)
  linarith

/-! ### Elementary complex logarithm shift identities -/

private theorem arg_eq_arctan_div {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  have hlt := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  rw [← Complex.tan_arg, Real.arctan_tan hlt.1 hlt.2]

/-- Real part of `log (1 + a / (T * I))` for real `a` and positive `T`. -/
theorem re_log_one_add_div_mul_I (a : ℝ) {T : ℝ} (hT : 0 < T) :
    (Complex.log (1 + (a : ℂ) / ((T : ℂ) * I))).re = Real.log (1 + (a / T) ^ 2) / 2 := by
  have hT0 : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
  have hz : (1 : ℂ) + (a : ℂ) / ((T : ℂ) * I) = (1 : ℂ) + ((-(a / T) : ℝ) : ℂ) * I := by
    push_cast
    field_simp [hT0, I_ne_zero]
    ring_nf
    simp [I_sq]
  rw [hz, Complex.log_re]
  have hnorm : ‖(1 : ℂ) + ((-(a / T) : ℝ) : ℂ) * I‖ = Real.sqrt (1 + (a / T) ^ 2) := by
    rw [Complex.norm_def, normSq_apply]
    simp only [add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, one_im, mul_im, zero_add]
    ring_nf
  rw [hnorm, Real.log_sqrt (by positivity)]

/-- Imaginary part of `log (1 + a / (T * I))` for real `a` and positive `T`. -/
theorem im_log_one_add_div_mul_I (a : ℝ) {T : ℝ} (hT : 0 < T) :
    (Complex.log (1 + (a : ℂ) / ((T : ℂ) * I))).im = -Real.arctan (a / T) := by
  have hT0 : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
  have hz : (1 : ℂ) + (a : ℂ) / ((T : ℂ) * I) = (1 : ℂ) + ((-(a / T) : ℝ) : ℂ) * I := by
    push_cast
    field_simp [hT0, I_ne_zero]
    ring_nf
    simp [I_sq]
  rw [hz, Complex.log_im]
  have hre : 0 < ((1 : ℂ) + ((-(a / T) : ℝ) : ℂ) * I).re := by simp
  rw [arg_eq_arctan_div hre]
  simp [Real.arctan_neg]

/-- Imaginary part of `log (a + T * I)` for positive real `a` and `T`:
`(log (a + T * I)).im = π / 2 - arctan (a / T)`. -/
theorem im_log_add_mul_I {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    (Complex.log ((a : ℂ) + (T : ℂ) * I)).im = Real.pi / 2 - Real.arctan (a / T) := by
  rw [Complex.log_im]
  have hre : 0 < ((a : ℂ) + (T : ℂ) * I).re := by simpa using ha
  rw [arg_eq_arctan_div hre]
  have him : ((a : ℂ) + (T : ℂ) * I).im = T := by simp
  have hre' : ((a : ℂ) + (T : ℂ) * I).re = a := by simp
  rw [him, hre']
  have hinv := Real.arctan_inv_of_pos (div_pos ha hT)
  rw [inv_div] at hinv
  exact hinv

/-- Logarithmic shift identity `log (a + T * I) = log (T * I) + log (1 + a / (T * I))` for
positive real `a` and `T`. -/
theorem log_add_mul_I_eq {a T : ℝ} (ha : 0 < a) (hT : 0 < T) :
    Complex.log ((a : ℂ) + (T : ℂ) * I) =
      Complex.log ((T : ℂ) * I) + Complex.log (1 + (a : ℂ) / ((T : ℂ) * I)) := by
  have hTI_arg : ((T : ℂ) * I).arg = Real.pi / 2 := by
    rw [Complex.arg_ofReal_mul hT I, Complex.arg_I]
  have hTI_norm : ‖(T : ℂ) * I‖ = T := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.le, norm_I, mul_one]
  apply Complex.ext
  · rw [add_re, Complex.log_re, Complex.log_re, re_log_one_add_div_mul_I a hT, hTI_norm]
    have hnorm_sq : ‖(a : ℂ) + (T : ℂ) * I‖ ^ 2 = (T * Real.sqrt (1 + (a / T) ^ 2)) ^ 2 := by
      rw [Complex.sq_norm, normSq_apply, mul_pow, Real.sq_sqrt (by positivity)]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      field_simp [hT.ne']
      ring
    have hnorm : ‖(a : ℂ) + (T : ℂ) * I‖ = T * Real.sqrt (1 + (a / T) ^ 2) :=
      (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hnorm_sq
    rw [hnorm, Real.log_mul hT.ne' (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.log_sqrt (by positivity)]
  · rw [add_im, im_log_add_mul_I ha hT, Complex.log_im, hTI_arg, im_log_one_add_div_mul_I a hT]
    ring

/-- Upper bound `|(log (1 + a / (T * I))).im| ≤ |a| / T` for real `a` and positive `T`. -/
theorem abs_im_log_one_add_div_mul_I_le (a : ℝ) {T : ℝ} (hT : 0 < T) :
    |(Complex.log (1 + (a : ℂ) / ((T : ℂ) * I))).im| ≤ |a| / T := by
  rw [im_log_one_add_div_mul_I a hT, abs_neg]
  have h : |Real.arctan (a / T)| ≤ |a / T| := Real.abs_arctan_le_abs
  simpa [abs_div, abs_of_pos hT] using h

/-- Upper bound `|(log (1 + a / (T * I))).re| ≤ (a / T) ^ 2 / 2` for real `a` and positive `T`. -/
theorem abs_re_log_one_add_div_mul_I_le (a : ℝ) {T : ℝ} (hT : 0 < T) :
    |(Complex.log (1 + (a : ℂ) / ((T : ℂ) * I))).re| ≤ (a / T) ^ 2 / 2 := by
  rw [re_log_one_add_div_mul_I a hT]
  have h0 : 0 ≤ Real.log (1 + (a / T) ^ 2) :=
    Real.log_nonneg (by linarith [sq_nonneg (a / T)])
  rw [abs_of_nonneg (div_nonneg h0 zero_le_two)]
  have hle : Real.log (1 + (a / T) ^ 2) ≤ (a / T) ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + (a / T) ^ 2 by positivity)
    linarith
  linarith

end Complex
