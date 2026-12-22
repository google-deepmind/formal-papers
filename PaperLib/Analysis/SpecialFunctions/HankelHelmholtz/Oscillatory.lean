module

public import PaperLib.Analysis.SpecialFunctions.Bessel

import PaperLib.Analysis.SpecialFunctions.BesselAsymptotics

/-!
# Oscillatory Radial Bessel and Cosine Integration-by-Parts Estimates

Integrability, integration-by-parts decompositions, and uniform decay bounds for oscillatory radial
Bessel (`J_0`, `J_1`) and trigonometric (`cos`, `sin`) Helmholtz and logarithmic tail integrals in
dimensions `1` and `2`, together with distributional vanishing of the `N / log N * J_1(N r)`
boundary functional.

## Main declarations

* **2D Helmholtz radial tail**: `Real.integrableOn_mul_besselJ_zero_div_sq_sub_one`,
  `Real.exists_abs_integral_mul_besselJ_zero_div_sq_sub_one_le_of_pos`,
  `Real.exists_abs_integral_mul_besselJ_zero_div_sq_sub_one_le`.
* **2D logarithmic radial Bessel IBP & boundary vanishing**:
  `Real.hasDerivAt_mul_besselJ_one_mul`, `Real.hasDerivAt_besselJ_zero_mul`,
  `Real.integral_mul_besselJ_zero_div_log`, `Real.integrableOn_besselJ_zero_div_mul_log_cube`,
  `Real.abs_integral_besselJ_zero_div_mul_log_cube_le`,
  `Complex.tendsto_mul_div_log_integral_besselJ_one`.
* **1D logarithmic cosine IBP & decay**: `Real.integral_cos_div_log`,
  `Real.integrableOn_sin_div_mul_log_sq`, `Real.abs_integral_sin_div_mul_log_sq_le`,
  `Real.exists_abs_integral_cos_div_log_le`.

## References

* David Lee, *Fundamental Solutions of the Logarithmic Laplacian: An Approach via the Division
  Problem*, arXiv:2506.20121 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Real

private lemma continuous_besselJ_int_mul (n : ℤ) (a : ℝ) :
    Continuous (fun r : ℝ ↦ besselJ (n : ℝ) (r * a)) :=
  (continuous_besselJ_int n).comp (continuous_id.mul (continuous_const (y := a)))

/-! ### Section 1: 2D Helmholtz Tail Integral `E_Helm^2` -/

private lemma abs_besselJ_zero_le_max_rpow_neg_half :
    ∃ C > 0, ∀ t : ℝ, 0 < t → |besselJ 0 t| ≤ C * t ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₀, _, hbd⟩ := PaperLib.Real.exists_abs_besselJ_le_rpow_neg_half_all 0
  refine ⟨max C₀ 1, lt_max_of_lt_right zero_lt_one, fun t ht ↦ ?_⟩
  by_cases ht1 : 1 ≤ t
  · exact (hbd t ht1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg ht.le _))
  · push Not at ht1
    have h1 : 1 ≤ t ^ (-(1 / 2 : ℝ)) := by
      rw [rpow_neg ht.le, one_le_inv₀ (rpow_pos_of_pos ht _)]
      exact rpow_le_one ht.le ht1.le (by norm_num)
    exact (by simpa using abs_besselJ_int_le_one 0 t : |besselJ 0 t| ≤ 1).trans
      (h1.trans (le_mul_of_one_le_left (rpow_nonneg ht.le _) (le_max_right _ _)))

private lemma abs_mul_besselJ_zero_div_sq_sub_one_le {C a r : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ t : ℝ, 0 < t → |besselJ 0 t| ≤ C * t ^ (-(1 / 2 : ℝ))) (ha : 0 < a) (hr : 2 < r) :
    |r * besselJ 0 (r * a) / (r ^ 2 - 1)| ≤
      (4 / 3 * C * a ^ (-(1 / 2 : ℝ))) * r ^ (-(3 / 2 : ℝ)) := by
  have hr_pos : 0 < r := zero_lt_two.trans hr
  have hJ := hbd (r * a) (mul_pos hr_pos ha)
  rw [mul_rpow hr_pos.le ha.le] at hJ
  rw [abs_div, abs_mul, abs_of_pos hr_pos, abs_of_pos (by nlinarith : 0 < r ^ 2 - 1)]
  have hpow : r * r ^ (-(1 / 2 : ℝ)) * r⁻¹ ^ 2 = r ^ (-(3 / 2 : ℝ)) := by
    rw [show r⁻¹ ^ 2 = r ^ (-2 : ℝ) by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, rpow_neg hr_pos.le, rpow_natCast, inv_pow]]
    nth_rw 1 [← rpow_one r]; rw [← rpow_add hr_pos, ← rpow_add hr_pos]; congr 1; ring
  calc r * |besselJ 0 (r * a)| / (r ^ 2 - 1)
      ≤ r * (C * (r ^ (-(1 / 2 : ℝ)) * a ^ (-(1 / 2 : ℝ)))) / (3 / 4 * r ^ 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hJ hr_pos.le)
          (by positivity) (by nlinarith)
    _ = (4 / 3 * C * a ^ (-(1 / 2 : ℝ))) * (r * r ^ (-(1 / 2 : ℝ)) * r⁻¹ ^ 2) := by ring
    _ = (4 / 3 * C * a ^ (-(1 / 2 : ℝ))) * r ^ (-(3 / 2 : ℝ)) := by rw [hpow]

/-- Integrability of the 2D Helmholtz tail integrand `r ↦ r * J_0(r * a) / (r ^ 2 - 1)` on
`(2, ∞)` for `0 < a`. -/
theorem integrableOn_mul_besselJ_zero_div_sq_sub_one {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ ↦ r * besselJ 0 (r * a) / (r ^ 2 - 1)) (Ioi (2 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := abs_besselJ_zero_le_max_rpow_neg_half
  have hc0 : Continuous (fun r : ℝ ↦ r * besselJ 0 (r * a)) :=
    continuous_id.mul (by simpa using continuous_besselJ_int_mul 0 a)
  have hcont : ContinuousOn (fun r : ℝ ↦ r * besselJ 0 (r * a) / (r ^ 2 - 1)) (Ioi (2 : ℝ)) :=
    hc0.continuousOn.div ((continuousOn_pow 2).sub continuousOn_const) fun r hr ↦ by
      nlinarith [mem_Ioi.mp hr]
  have hint : IntegrableOn (fun r : ℝ ↦ (4 / 3 * C * a ^ (-(1 / 2 : ℝ))) * r ^ (-(3 / 2 : ℝ)))
      (Ioi (2 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (show -(3 / 2 : ℝ) < -1 by norm_num) zero_lt_two).const_mul _
  refine hint.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  simpa only [Real.norm_eq_abs] using abs_mul_besselJ_zero_div_sq_sub_one_le hC.le hbd ha hr

/-- Uniform `O(a ^ (-1 / 2))` decay of the 2D Helmholtz tail integral for `0 < a`. -/
theorem exists_abs_integral_mul_besselJ_zero_div_sq_sub_one_le_of_pos :
    ∃ C > 0, ∀ a : ℝ, 0 < a →
      |∫ r in Ioi (2 : ℝ), r * besselJ 0 (r * a) / (r ^ 2 - 1)| ≤ C * a ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := abs_besselJ_zero_le_max_rpow_neg_half
  let I : ℝ := ∫ r in Ioi (2 : ℝ), r ^ (-(3 / 2 : ℝ))
  have hI_int : IntegrableOn (fun r : ℝ ↦ r ^ (-(3 / 2 : ℝ))) (Ioi (2 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (show -(3 / 2 : ℝ) < -1 by norm_num) zero_lt_two
  have hI_pos : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun r hr ↦
    rpow_nonneg (zero_lt_two.trans (mem_Ioi.mp hr)).le _
  refine ⟨4 / 3 * C₀ * (I + 1), mul_pos (by positivity) (by linarith), fun a ha ↦ ?_⟩
  calc |∫ r in Ioi (2 : ℝ), r * besselJ 0 (r * a) / (r ^ 2 - 1)|
      ≤ ∫ r in Ioi (2 : ℝ), |r * besselJ 0 (r * a) / (r ^ 2 - 1)| := by
        simp_rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ r in Ioi (2 : ℝ), (4 / 3 * C₀ * a ^ (-(1 / 2 : ℝ))) * r ^ (-(3 / 2 : ℝ)) :=
        setIntegral_mono_on (integrableOn_mul_besselJ_zero_div_sq_sub_one ha).norm
          (hI_int.const_mul _) measurableSet_Ioi fun r hr ↦
            abs_mul_besselJ_zero_div_sq_sub_one_le hC₀.le hbd ha hr
    _ = (4 / 3 * C₀ * I) * a ^ (-(1 / 2 : ℝ)) := by rw [integral_const_mul]; dsimp [I]; ring
    _ ≤ (4 / 3 * C₀ * (I + 1)) * a ^ (-(1 / 2 : ℝ)) := by gcongr; linarith

/-- Uniform `O(a ^ (-1 / 2))` decay of the 2D Helmholtz tail integral for `1 ≤ a`. -/
theorem exists_abs_integral_mul_besselJ_zero_div_sq_sub_one_le :
    ∃ C > 0, ∀ a : ℝ, 1 ≤ a →
      |∫ r in Ioi (2 : ℝ), r * besselJ 0 (r * a) / (r ^ 2 - 1)| ≤ C * a ^ (-(1 / 2 : ℝ)) :=
  let ⟨C, hC, hbd⟩ := exists_abs_integral_mul_besselJ_zero_div_sq_sub_one_le_of_pos
  ⟨C, hC, fun a ha ↦ hbd a (zero_lt_one.trans_le ha)⟩

/-! ### Section 2: 2D Logarithmic Tail Integration by Parts `E_log^2` -/

/-- Radial derivative identity `d/dr (r * J_1(r * a)) = a * r * J_0(r * a)`. -/
theorem hasDerivAt_mul_besselJ_one_mul (a r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * besselJ 1 (t * a)) (a * r * besselJ 0 (r * a)) r := by
  have hdJ : HasDerivAt (fun t : ℝ ↦ besselJ 1 (t * a))
      (a * ((besselJ 0 (r * a) - besselJ 2 (r * a)) / 2)) r := by
    have h := (hasDerivAt_besselJ_int 1 (r * a)).comp r ((hasDerivAt_id' r).mul_const a)
    simp only [Int.cast_one] at h
    refine h.congr_deriv ?_; norm_num; ring
  refine ((hasDerivAt_id' r).mul hdJ).congr_deriv ?_
  have hrec := two_mul_self_mul_besselJ 1 (r * a)
  norm_num at hrec ⊢; linear_combination (1 / 2 : ℝ) * hrec

/-- Radial derivative identity `d/dr (J_0(r * a)) = -a * J_1(r * a)`. -/
theorem hasDerivAt_besselJ_zero_mul (a r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ besselJ 0 (t * a)) (-a * besselJ 1 (r * a)) r := by
  have h := (hasDerivAt_besselJ_int 0 (r * a)).comp r ((hasDerivAt_id' r).mul_const a)
  simp only [Int.cast_zero] at h
  refine h.congr_deriv ?_
  have hb : besselJ (-1 : ℝ) (r * a) = -besselJ 1 (r * a) := by
    simpa using besselJ_neg_int 1 (r * a)
  norm_num at hb ⊢; rw [hb]; ring

private lemma intervalIntegral_ibp_inv_log_pow {u u' : ℝ → ℝ} {N : ℝ} (hN : 2 ≤ N)
    (k : ℕ) (hk : 1 ≤ k) (hu : ∀ r ∈ uIcc (2 : ℝ) N, HasDerivAt u (u' r) r)
    (hu'_int : IntervalIntegrable u' volume 2 N) :
    ∫ r in (2 : ℝ)..N, u' r / Real.log r ^ k =
      u N / Real.log N ^ k - u 2 / Real.log 2 ^ k +
        (k : ℝ) * ∫ r in (2 : ℝ)..N, u r / (r * Real.log r ^ (k + 1)) := by
  let v : ℝ → ℝ := fun r ↦ (Real.log r ^ k)⁻¹
  let v' : ℝ → ℝ := fun r ↦ -(k : ℝ) / (r * Real.log r ^ (k + 1))
  have hv : ∀ r ∈ uIcc (2 : ℝ) N, HasDerivAt v (v' r) r := fun r hr ↦ by
    rw [uIcc_of_le hN] at hr
    have hr0 : r ≠ 0 := by linarith [hr.1]
    have hlog0 : Real.log r ≠ 0 := (Real.log_pos (by linarith [hr.1])).ne'
    refine (((Real.hasDerivAt_log hr0).pow k).inv (pow_ne_zero k hlog0)).congr_deriv ?_
    have hp : Real.log r ^ (k - 1) * Real.log r = Real.log r ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    change -(↑k * Real.log r ^ (k - 1) * r⁻¹) / (Real.log r ^ k) ^ 2 = v' r
    dsimp [v']; rw [pow_succ]; field_simp [hr0, hlog0]
    exact congrArg Neg.neg (calc Real.log r ^ (k - 1) * (Real.log r ^ k * Real.log r)
        = (Real.log r ^ (k - 1) * Real.log r) * Real.log r ^ k := by ring
      _ = (Real.log r ^ k) ^ 2 := by rw [hp, pow_two])
  have hv'_cont : ContinuousOn v' (Icc 2 N) :=
    continuousOn_const.div ((continuousOn_id (s := Icc (2 : ℝ) N)).mul
      ((Real.continuousOn_log.mono fun r (hr : r ∈ Icc 2 N) ↦
        (by linarith [hr.1] : r ≠ 0)).pow (k + 1))) fun r hr ↦
      mul_ne_zero (by linarith [hr.1] : r ≠ 0)
        (pow_ne_zero _ (Real.log_pos (by linarith [hr.1])).ne')
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (fun r hr ↦ (hu r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hv r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ hu r (Ioo_subset_Icc_self hr))
    (fun r hr ↦ hv r (Ioo_subset_Icc_self hr)) hu'_int
    (ContinuousOn.intervalIntegrable (uIcc_of_le hN ▸ hv'_cont))
  rw [intervalIntegral.integral_congr
    fun r _ ↦ (div_eq_mul_inv (u' r) (Real.log r ^ k)).symm] at hibp
  have hrhs : ∫ r in (2 : ℝ)..N, u r * v' r =
      -(k : ℝ) * ∫ r in (2 : ℝ)..N, u r / (r * Real.log r ^ (k + 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by dsimp [v']; ring
  have hsub : ∫ r in (2 : ℝ)..N, u' r / Real.log r ^ k =
      u N * v N - u 2 * v 2 - ∫ r in (2 : ℝ)..N, u r * v' r := by linarith
  rw [hsub, hrhs]; dsimp [v]; simp only [div_eq_mul_inv]; ring

/-- Two-step integration-by-parts identity for the 2D logarithmic radial Bessel tail:
for `a ≠ 0` and `2 ≤ N`, `∫ r in 2..N, r * J_0(r * a) / log r` decomposes into explicit
`J_1`/`J_0` boundary terms and a `(2 / a ^ 2) * ∫ r in 2..N, J_0(r * a) / (r * log r ^ 3)` tail. -/
theorem integral_mul_besselJ_zero_div_log {a N : ℝ} (ha : a ≠ 0) (hN : 2 ≤ N) :
    ∫ r in (2 : ℝ)..N, r * besselJ 0 (r * a) / Real.log r =
      (N / Real.log N * besselJ 1 (N * a) / a - 2 / Real.log 2 * besselJ 1 (2 * a) / a) +
        (besselJ 0 (2 * a) / (Real.log 2 ^ 2 * a ^ 2) -
          besselJ 0 (N * a) / (Real.log N ^ 2 * a ^ 2) -
          (2 / a ^ 2) * ∫ r in (2 : ℝ)..N, besselJ 0 (r * a) / (r * Real.log r ^ 3)) := by
  have hc0 : Continuous (fun r : ℝ ↦ r * besselJ 0 (r * a)) :=
    continuous_id.mul (by simpa using continuous_besselJ_int_mul 0 a)
  have hc1 : Continuous (fun r : ℝ ↦ besselJ 1 (r * a)) := by
    simpa using continuous_besselJ_int_mul 1 a
  have hibp1 := intervalIntegral_ibp_inv_log_pow hN 1 le_rfl
    (u := fun r ↦ r * besselJ 1 (r * a) / a) (u' := fun r ↦ r * besselJ 0 (r * a))
    (fun r _ ↦ ((hasDerivAt_mul_besselJ_one_mul a r).div_const a).congr_deriv (by field_simp [ha]))
    (hc0.intervalIntegrable (μ := volume) 2 N)
  have hibp2 := intervalIntegral_ibp_inv_log_pow hN 2 (by norm_num)
    (u := fun r ↦ -besselJ 0 (r * a) / a) (u' := fun r ↦ besselJ 1 (r * a))
    (fun r _ ↦ ((hasDerivAt_besselJ_zero_mul a r).neg.div_const a).congr_deriv (by field_simp [ha]))
    (hc1.intervalIntegrable (μ := volume) 2 N)
  simp only [pow_one, Nat.cast_one, one_mul, Nat.cast_ofNat] at hibp1 hibp2
  have hmid : ∫ r in (2 : ℝ)..N, (r * besselJ 1 (r * a) / a) / (r * Real.log r ^ 2) =
      (1 / a) * ∫ r in (2 : ℝ)..N, besselJ 1 (r * a) / Real.log r ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hr0 : r ≠ 0 := by rw [uIcc_of_le hN] at hr; linarith [hr.1]
    field_simp [ha, hr0]
  have hmid2 : ∫ r in (2 : ℝ)..N, (-besselJ 0 (r * a) / a) / (r * Real.log r ^ 3) =
      -(1 / a) * ∫ r in (2 : ℝ)..N, besselJ 0 (r * a) / (r * Real.log r ^ 3) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by ring
  rw [hibp1, hmid, hibp2, hmid2]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlogN : Real.log N ≠ 0 := (Real.log_pos (by linarith)).ne'
  field_simp [ha, hlog2, hlogN]; ring

private lemma integrableOn_one_div_mul_log_pow_Ioi (k : ℕ) (hk : 1 ≤ k) :
    IntegrableOn (fun r : ℝ ↦ 1 / (r * Real.log r ^ (k + 1))) (Ioi (2 : ℝ)) ∧
      ∫ r in Ioi (2 : ℝ), 1 / (r * Real.log r ^ (k + 1)) = 1 / (k * Real.log 2 ^ k) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : ℝ → ℝ := fun r ↦ -((k : ℝ) * Real.log r ^ k)⁻¹
  have hbot : ContinuousWithinAt F (Ici (2 : ℝ)) 2 :=
    ((((Real.continuousOn_log.mono fun r hr ↦
      (by linarith [mem_Ici.mp hr] : r ≠ 0)).pow k).const_mul (k : ℝ)).inv₀
        fun r hr ↦ mul_ne_zero hk0 (pow_ne_zero k
          (Real.log_pos (by linarith [mem_Ici.mp hr])).ne')).neg.continuousWithinAt (by simp)
  have hderiv : ∀ r ∈ Ioi (2 : ℝ), HasDerivAt F (1 / (r * Real.log r ^ (k + 1))) r := fun r hr ↦ by
    have hr0 : 0 < r := zero_lt_two.trans hr
    have hlog0 : 0 < Real.log r := Real.log_pos (by linarith [mem_Ioi.mp hr])
    refine (((((Real.hasDerivAt_log hr0.ne').pow k).const_mul (k : ℝ)).inv
      (mul_ne_zero hk0 (pow_ne_zero k hlog0.ne'))).neg).congr_deriv ?_
    have hp : Real.log r ^ (k - 1) * Real.log r = Real.log r ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    change -(-(↑k * (↑k * Real.log r ^ (k - 1) * r⁻¹)) / (↑k * Real.log r ^ k) ^ 2) = _
    rw [pow_succ]; field_simp [hr0.ne', hlog0.ne', hk0]
    calc Real.log r ^ (k - 1) * (Real.log r ^ k * Real.log r)
        = (Real.log r ^ (k - 1) * Real.log r) * Real.log r ^ k := by ring
      _ = (Real.log r ^ k) ^ 2 := by rw [hp, pow_two]
  have hpos : ∀ r ∈ Ioi (2 : ℝ), 0 ≤ 1 / (r * Real.log r ^ (k + 1)) := fun r hr ↦ by
    have hr0 : 0 < r := zero_lt_two.trans hr
    have hlog0 : 0 < Real.log r := Real.log_pos (by linarith [mem_Ioi.mp hr])
    positivity
  have htop : Tendsto F atTop (𝓝 0) := by
    have hsq : Tendsto (fun r : ℝ ↦ (k : ℝ) * Real.log r ^ k) atTop atTop :=
      ((tendsto_pow_atTop (by omega : k ≠ 0)).comp Real.tendsto_log_atTop).const_mul_atTop
        (by positivity)
    simpa [F] using (tendsto_inv_atTop_zero.comp hsq).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg hbot hderiv hpos htop,
    by rw [integral_Ioi_of_hasDerivAt_of_nonneg hbot hderiv hpos htop]; dsimp [F]; ring⟩

private lemma integrableOn_and_abs_integral_div_mul_log_pow {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bd : ∀ r : ℝ, |f r| ≤ 1) (k : ℕ) (hk : 1 ≤ k) :
    IntegrableOn (fun r : ℝ ↦ f r / (r * Real.log r ^ (k + 1))) (Ioi (2 : ℝ)) ∧
      |∫ r in Ioi (2 : ℝ), f r / (r * Real.log r ^ (k + 1))| ≤ 1 / (k * Real.log 2 ^ k) := by
  have hpow := integrableOn_one_div_mul_log_pow_Ioi k hk
  have hcont : ContinuousOn (fun r : ℝ ↦ f r / (r * Real.log r ^ (k + 1))) (Ioi (2 : ℝ)) :=
    hf_cont.continuousOn.div ((continuousOn_id (s := Ioi (2 : ℝ))).mul
      ((Real.continuousOn_log.mono fun r hr ↦ (zero_lt_two.trans (mem_Ioi.mp hr)).ne').pow
        (k + 1))) fun r hr ↦ mul_ne_zero (zero_lt_two.trans hr).ne'
      (pow_ne_zero _ (Real.log_pos (by linarith [mem_Ioi.mp hr])).ne')
  have hpt : ∀ r ∈ Ioi (2 : ℝ),
      |f r / (r * Real.log r ^ (k + 1))| ≤ 1 / (r * Real.log r ^ (k + 1)) := fun r hr ↦ by
    have hr0 : 0 < r := zero_lt_two.trans hr
    have hlog0 : 0 < Real.log r := Real.log_pos (by linarith [mem_Ioi.mp hr])
    rw [abs_div, abs_of_pos (mul_pos hr0 (pow_pos hlog0 _))]
    exact div_le_div_of_nonneg_right (hf_bd r) (by positivity)
  have hint : IntegrableOn (fun r : ℝ ↦ f r / (r * Real.log r ^ (k + 1))) (Ioi (2 : ℝ)) :=
    hpow.1.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ by
        simpa only [Real.norm_eq_abs] using hpt r hr)
  refine ⟨hint, ?_⟩
  calc |∫ r in Ioi (2 : ℝ), f r / (r * Real.log r ^ (k + 1))|
      ≤ ∫ r in Ioi (2 : ℝ), |f r / (r * Real.log r ^ (k + 1))| := by
        simp_rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ r in Ioi (2 : ℝ), 1 / (r * Real.log r ^ (k + 1)) :=
        setIntegral_mono_on hint.norm hpow.1 measurableSet_Ioi hpt
    _ = 1 / (k * Real.log 2 ^ k) := hpow.2

/-- Integrability of `r ↦ J_0(r * a) / (r * log r ^ 3)` on `(2, ∞)`. -/
theorem integrableOn_besselJ_zero_div_mul_log_cube (a : ℝ) :
    IntegrableOn (fun r : ℝ ↦ besselJ 0 (r * a) / (r * Real.log r ^ 3)) (Ioi (2 : ℝ)) :=
  (integrableOn_and_abs_integral_div_mul_log_pow
    (by simpa using continuous_besselJ_int_mul 0 a)
    (fun r ↦ by simpa using abs_besselJ_int_le_one 0 (r * a)) 2 (by norm_num)).1

/-- Uniform bound `|∫ r in Ioi 2, J_0(r * a) / (r * log r ^ 3)| ≤ 1 / (2 * log 2 ^ 2)`. -/
theorem abs_integral_besselJ_zero_div_mul_log_cube_le (a : ℝ) :
    |∫ r in Ioi (2 : ℝ), besselJ 0 (r * a) / (r * Real.log r ^ 3)| ≤ 1 / (2 * Real.log 2 ^ 2) := by
  simpa using (integrableOn_and_abs_integral_div_mul_log_pow
    (by simpa using continuous_besselJ_int_mul 0 a)
    (fun r ↦ by simpa using abs_besselJ_int_le_one 0 (r * a)) 2 (by norm_num)).2

end Real

namespace Complex

/-- **Distributional vanishing of the `N / log N * J_1(N r)` boundary term**: for every
`g : ℝ → ℂ` that is `C¹` on `[0, ∞)` with `g, deriv g ∈ L¹(0, ∞)` and `g(r) → 0` as `r → ∞`,
`(N / log N) * ∫ r in Ioi 0, g r * J_1(N * r) → 0` as `N → ∞`. -/
theorem tendsto_mul_div_log_integral_besselJ_one {g : ℝ → ℂ} (hg : ContDiffOn ℝ 1 g (Ici (0 : ℝ)))
    (hg_int : IntegrableOn g (Ioi (0 : ℝ))) (hdg_int : IntegrableOn (deriv g) (Ioi (0 : ℝ)))
    (hg_top : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun N : ℝ ↦ (N / Real.log N : ℂ) *
      ∫ r in Ioi (0 : ℝ), g r * (Real.besselJ 1 (N * r) : ℂ)) atTop (𝓝 0) := by
  have hJc (n : ℤ) (N : ℝ) : Continuous (fun r : ℝ ↦ (Real.besselJ (n : ℝ) (N * r) : ℂ)) :=
    ofRealCLM.continuous.comp ((Real.continuous_besselJ_int n).comp (continuous_const_mul N))
  have hibp (N : ℝ) :
      (N : ℂ) * ∫ r in Ioi (0 : ℝ), g r * (Real.besselJ 1 (N * r) : ℂ) =
        g 0 + ∫ r in Ioi (0 : ℝ), deriv g r * (Real.besselJ 0 (N * r) : ℂ) := by
    let F : ℝ → ℂ := fun r ↦ g r * (Real.besselJ 0 (N * r) : ℂ)
    let F' : ℝ → ℂ := fun r ↦
      deriv g r * (Real.besselJ 0 (N * r) : ℂ) - (N : ℂ) * g r * (Real.besselJ 1 (N * r) : ℂ)
    have hbot : ContinuousWithinAt F (Ici (0 : ℝ)) 0 :=
      (hg.continuousOn.continuousWithinAt (mem_Ici.mpr le_rfl)).mul
        (by simpa using (hJc 0 N).continuousAt.continuousWithinAt)
    have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt F (F' r) r := fun r (hr : 0 < r) ↦ by
      have hg_d := ((hg.contDiffAt (Ici_mem_nhds hr)).differentiableAt one_ne_zero).hasDerivAt
      have hJ_d : HasDerivAt (fun t : ℝ ↦ (Real.besselJ 0 (N * t) : ℂ))
          (-(N : ℂ) * (Real.besselJ 1 (N * r) : ℂ)) r := by
        simpa [mul_comm] using (Real.hasDerivAt_besselJ_zero_mul N r).ofReal_comp
      refine (hg_d.mul hJ_d).congr_deriv ?_; dsimp [F']; ring
    have hint_bd : ∀ (k : ℤ) {h : ℝ → ℂ}, IntegrableOn h (Ioi 0) →
        IntegrableOn (fun r ↦ h r * (Real.besselJ (k : ℝ) (N * r) : ℂ)) (Ioi 0) := fun k {h} hh ↦
      hh.norm.mono' (hh.aestronglyMeasurable.mul (hJc k N).aestronglyMeasurable) <|
        (ae_restrict_mem measurableSet_Ioi).mono fun r _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (by simpa using Real.abs_besselJ_int_le_one k (N * r))
    have hint1 : IntegrableOn (fun r ↦ deriv g r * (Real.besselJ 0 (N * r) : ℂ)) (Ioi 0) := by
      simpa using hint_bd 0 hdg_int
    have hint2' :
        IntegrableOn (fun r : ℝ ↦ (N : ℂ) * g r * (Real.besselJ 1 (N * r) : ℂ)) (Ioi 0) := by
      have h1 : IntegrableOn (fun r ↦ g r * (Real.besselJ 1 (N * r) : ℂ)) (Ioi 0) := by
        simpa using hint_bd 1 hg_int
      exact (h1.const_mul (N : ℂ)).congr (.of_forall fun r ↦ by dsimp only; ring)
    have htop : Tendsto F atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun r ↦ ‖g r‖) (fun r ↦ by
        dsimp [F]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (by simpa using Real.abs_besselJ_int_le_one 0 (N * r)))
        (by simpa using hg_top.norm)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hbot hderiv (hint1.sub hint2') htop
    have hF0 : F 0 = g 0 := by simp [F]
    rw [hF0, zero_sub] at hftc
    dsimp only [F'] at hftc
    rw [integral_sub hint1 hint2',
      show ∫ r in Ioi (0 : ℝ), (N : ℂ) * g r * (Real.besselJ 1 (N * r) : ℂ) =
        (N : ℂ) * ∫ r in Ioi (0 : ℝ), g r * (Real.besselJ 1 (N * r) : ℂ) by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by ring]
      at hftc
    linear_combination -hftc
  let M : ℝ := ‖g 0‖ + ∫ r in Ioi (0 : ℝ), ‖deriv g r‖
  refine squeeze_zero_norm' (a := fun N : ℝ ↦ M * (Real.log N)⁻¹) ?_
    (by simpa using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul M)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with N (hN : 1 < N)
  have hlog0 : 0 < Real.log N := Real.log_pos hN
  rw [show (N / Real.log N : ℂ) * ∫ r in Ioi (0 : ℝ), g r * (Real.besselJ 1 (N * r) : ℂ) =
      ((Real.log N : ℝ)⁻¹ : ℂ) *
        ((N : ℂ) * ∫ r in Ioi (0 : ℝ), g r * (Real.besselJ 1 (N * r) : ℂ)) by ring,
    hibp N, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hlog0.le, mul_comm (Real.log N)⁻¹]
  refine mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
    (inv_nonneg.mpr hlog0.le)
  have hint0 : IntegrableOn (fun r ↦ deriv g r * (Real.besselJ 0 (N * r) : ℂ)) (Ioi 0) :=
    hdg_int.norm.mono' (hdg_int.aestronglyMeasurable.mul
      (by simpa using (hJc 0 N).aestronglyMeasurable)) <|
      (ae_restrict_mem measurableSet_Ioi).mono fun r _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (by simpa using Real.abs_besselJ_int_le_one 0 (N * r))
  calc ‖∫ r in Ioi (0 : ℝ), deriv g r * (Real.besselJ 0 (N * r) : ℂ)‖
      ≤ ∫ r in Ioi (0 : ℝ), ‖deriv g r * (Real.besselJ 0 (N * r) : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ r in Ioi (0 : ℝ), ‖deriv g r‖ :=
        setIntegral_mono_on hint0.norm hdg_int.norm measurableSet_Ioi fun r _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (by simpa using Real.abs_besselJ_int_le_one 0 (N * r))

end Complex

namespace Real

/-! ### Section 3: 1D Logarithmic Tail Integration by Parts -/

/-- One-step integration-by-parts identity for the 1D logarithmic cosine tail: for `a ≠ 0` and
`2 ≤ N`,
`∫ r in 2..N, cos(r * a) / log r = (sin(N * a) / (a * log N) - sin(2 * a) / (a * log 2)) +`
`(1 / a) * ∫ r in 2..N, sin(r * a) / (r * log r ^ 2)`. -/
theorem integral_cos_div_log {a N : ℝ} (ha : a ≠ 0) (hN : 2 ≤ N) :
    ∫ r in (2 : ℝ)..N, cos (r * a) / Real.log r =
      (sin (N * a) / (a * Real.log N) - sin (2 * a) / (a * Real.log 2)) +
        (1 / a) * ∫ r in (2 : ℝ)..N, sin (r * a) / (r * Real.log r ^ 2) := by
  have hu : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ sin (t * a) / a) (cos (r * a)) r := fun r ↦ by
    have h := ((hasDerivAt_sin (r * a)).comp_of_eq r
      ((hasDerivAt_id' r).mul_const a) rfl).div_const a
    refine h.congr_deriv ?_; field_simp [ha]
  have hc : Continuous (fun r : ℝ ↦ cos (r * a)) :=
    continuous_cos.comp (continuous_id.mul (continuous_const (y := a)))
  have hibp := intervalIntegral_ibp_inv_log_pow hN 1 le_rfl (fun r _ ↦ hu r)
    (hc.intervalIntegrable (μ := volume) 2 N)
  simp only [pow_one, Nat.cast_one, one_mul] at hibp
  have hrhs : ∫ r in (2 : ℝ)..N, (sin (r * a) / a) / (r * Real.log r ^ 2) =
      (1 / a) * ∫ r in (2 : ℝ)..N, sin (r * a) / (r * Real.log r ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun r _ ↦ by ring
  rw [hibp, hrhs]; ring

/-- Integrability of `r ↦ sin(r * a) / (r * log r ^ 2)` on `(2, ∞)`. -/
theorem integrableOn_sin_div_mul_log_sq (a : ℝ) :
    IntegrableOn (fun r : ℝ ↦ sin (r * a) / (r * Real.log r ^ 2)) (Ioi (2 : ℝ)) :=
  (integrableOn_and_abs_integral_div_mul_log_pow
    (continuous_sin.comp (continuous_id.mul (continuous_const (y := a))))
    (fun r ↦ abs_sin_le_one (r * a)) 1 le_rfl).1

/-- Uniform bound `|∫ r in Ioi 2, sin(r * a) / (r * log r ^ 2)| ≤ 1 / log 2`. -/
theorem abs_integral_sin_div_mul_log_sq_le (a : ℝ) :
    |∫ r in Ioi (2 : ℝ), sin (r * a) / (r * Real.log r ^ 2)| ≤ 1 / Real.log 2 := by
  simpa using (integrableOn_and_abs_integral_div_mul_log_pow
    (continuous_sin.comp (continuous_id.mul (continuous_const (y := a))))
    (fun r ↦ abs_sin_le_one (r * a)) 1 le_rfl).2

/-- Uniform `O(1 / |a|)` bound for the truncated 1D logarithmic cosine tail for all `a ≠ 0` and
`2 ≤ N`. -/
theorem exists_abs_integral_cos_div_log_le :
    ∃ C > 0, ∀ a : ℝ, a ≠ 0 → ∀ N : ℝ, 2 ≤ N →
      |∫ r in (2 : ℝ)..N, cos (r * a) / Real.log r| ≤ C / |a| := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow := integrableOn_one_div_mul_log_pow_Ioi 1 le_rfl
  refine ⟨3 / Real.log 2, by positivity, fun a ha N hN ↦ ?_⟩
  rw [integral_cos_div_log ha hN]
  have hlogN : Real.log 2 ≤ Real.log N := Real.log_le_log zero_lt_two hN
  have h1 : |sin (N * a) / (a * Real.log N)| ≤ 1 / (|a| * Real.log 2) := by
    rw [abs_div, abs_mul, abs_of_pos (hlog2.trans_le hlogN)]
    exact div_le_div₀ zero_le_one (abs_sin_le_one _) (by positivity)
      (mul_le_mul_of_nonneg_left hlogN (abs_nonneg _))
  have h2 : |sin (2 * a) / (a * Real.log 2)| ≤ 1 / (|a| * Real.log 2) := by
    rw [abs_div, abs_mul, abs_of_pos hlog2]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)
  have h3 : |(1 / a) * ∫ r in (2 : ℝ)..N, sin (r * a) / (r * Real.log r ^ 2)| ≤
      1 / (|a| * Real.log 2) := by
    have hi := intervalIntegrable_iff_integrableOn_Ioc_of_le hN |>.mpr
      ((integrableOn_sin_div_mul_log_sq a).mono_set Ioc_subset_Ioi_self)
    have hi1 := intervalIntegrable_iff_integrableOn_Ioc_of_le hN |>.mpr
      (hpow.1.mono_set Ioc_subset_Ioi_self)
    have hint : |∫ r in (2 : ℝ)..N, sin (r * a) / (r * Real.log r ^ 2)| ≤ 1 / Real.log 2 :=
      calc |∫ r in (2 : ℝ)..N, sin (r * a) / (r * Real.log r ^ 2)|
          ≤ ∫ r in (2 : ℝ)..N, |sin (r * a) / (r * Real.log r ^ 2)| := by
            simp_rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hN
        _ ≤ ∫ r in (2 : ℝ)..N, 1 / (r * Real.log r ^ 2) := by
            refine intervalIntegral.integral_mono_on hN hi.norm hi1 fun r hr ↦ ?_
            have hr0 : 0 < r := by linarith [hr.1]
            have hlog0 : 0 < Real.log r := Real.log_pos (by linarith [hr.1])
            rw [abs_div, abs_of_pos (mul_pos hr0 (pow_pos hlog0 2))]
            exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)
        _ = ∫ r in Ioc (2 : ℝ) N, 1 / (r * Real.log r ^ 2) := intervalIntegral.integral_of_le hN
        _ ≤ ∫ r in Ioi (2 : ℝ), 1 / (r * Real.log r ^ 2) :=
            setIntegral_mono_set (by simpa using hpow.1)
              ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ by
                have hr0 : 0 < r := zero_lt_two.trans hr
                have hlog0 : 0 < Real.log r := Real.log_pos (by linarith [mem_Ioi.mp hr])
                positivity)
              Ioc_subset_Ioi_self.eventuallySubset
        _ = 1 / Real.log 2 := by simpa using hpow.2
    rw [abs_mul, abs_div, abs_one, ← one_div_mul_one_div]
    exact mul_le_mul_of_nonneg_left hint (by positivity)
  have htri := (abs_add_le (sin (N * a) / (a * Real.log N) - sin (2 * a) / (a * Real.log 2))
    (1 / a * ∫ r in (2 : ℝ)..N, sin (r * a) / (r * Real.log r ^ 2))).trans
    (add_le_add (abs_sub _ _) le_rfl)
  linarith [show (3 / Real.log 2) / |a| =
    1 / (|a| * Real.log 2) + 1 / (|a| * Real.log 2) + 1 / (|a| * Real.log 2) by ring]

end Real

end
