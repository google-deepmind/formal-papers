module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import PaperLib.Analysis.Fourier.Uncertainty.Heisenberg
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries

/-!
# Beckner's Sharp 1D Logarithmic Uncertainty Principle

This module proves Beckner's (1995) sharp 1D logarithmic uncertainty principle for
complex-valued Schwartz functions on `ℝ` under standard Lean axioms, via even/odd parity log-lift
decomposition, 1D Mellin–Plancherel identities, Gaussian subordination, and Gauss' monotonicity.

## Main declarations

* `Complex.digamma_one_fourth`, `Complex.re_digamma_one_fourth`,
  `Real.deriv_Gamma_div_Gamma`, `Real.deriv_Gamma_div_Gamma_one_fourth`,
  `Real.deriv_Gamma_div_Gamma_one_fourth_eq`, `Complex.re_digamma_ge_of_le`,
  `Complex.re_digamma_ge_re_digamma_one_fourth`: `ψ(1 / 4)` and right half-plane monotonicity.
* `SchwartzMap.integrable_rpow_neg_half_abs_mul_real`,
  `SchwartzMap.integrable_log_abs_mul_norm_sq_real`, `SchwartzMap.logLift1D`,
  `SchwartzMap.mellinMode1D`, `SchwartzMap.integral_norm_sq_eq_sum_logLift1D`,
  `SchwartzMap.integral_log_abs_mul_norm_sq_eq_sum_logLift1D`,
  `SchwartzMap.hasDerivAt_mellinMode1D`, `SchwartzMap.plancherel_mellinMode1D_norm_sq`,
  `SchwartzMap.plancherel_mellinMode1D_log`: 1D parity log-lift and Mellin–Plancherel.
* `SchwartzMap.becknerPhase1D`, `SchwartzMap.becknerPhase1D_zero`,
  `SchwartzMap.becknerPhase1D_one`, `SchwartzMap.mellinMode1D_fourier_neg`,
  `SchwartzMap.beckner_logarithmic_uncertainty_real_digamma`,
  `SchwartzMap.beckner_logarithmic_uncertainty_real`,
  `SchwartzMap.beckner_logarithmic_uncertainty_angular_real`,
  `SchwartzMap.beckner_logarithmic_uncertainty_angular_real_le_pi`,
  `SchwartzMap.integral_log_abs_mul_norm_gaussian_pi_sq_real`,
  `SchwartzMap.beckner_log_real_gaussian_eval`,
  `SchwartzMap.beckner_log_real_gaussian_gt_sharp_const`,
  `SchwartzMap.beckner_log_real_gaussian_neg`,
  `SchwartzMap.beckner_log_real_gaussian_lt_at_one_half`,
  `SchwartzMap.beckner_log_real_gaussian_lt_at_one`: Beckner's 1D inequality and sharpness.

## References

* Mohd Younus Bhat, Aamir Hamid Dar, Didar Urynbassarova, Altyn Urynbassarova, *Quadratic phase
  wave packet transform*, arXiv:2202.12942 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real ENNReal FourierTransform SchwartzMap RealInnerProductSpace LineDeriv Pointwise

/-! ### Section 1: Digamma evaluation at `1 / 4` and half-plane monotonicity -/

namespace Complex

private lemma nonpole_of_re_pos {s : ℂ} (hs : 0 < s.re) : ∀ m : ℕ, s ≠ -(m : ℂ) := by
  intro m hm; have h := congrArg Complex.re hm; simp only [neg_re, natCast_re] at h
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Explicit value of the complex digamma function at `1 / 4`:
`Complex.digamma (1 / 4) = -3 * Complex.log 2 - (π : ℂ) / 2 - Real.eulerMascheroniConstant`. -/
theorem digamma_one_fourth :
    digamma (1 / 4) = -3 * Complex.log 2 - (π : ℂ) / 2 - Real.eulerMascheroniConstant := by
  have hs2 : ∀ m : ℕ, 2 * (1 / 4 : ℂ) ≠ -(m : ℂ) := by
    intro m hm; have h := congrArg Complex.re hm; norm_num at h
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs1 : ∀ n : ℤ, (1 / 4 : ℂ) ≠ n := by
    intro n hn; have h := congrArg (fun z : ℂ ↦ 4 * z.re) hn
    simp only [intCast_re] at h; norm_num at h
    exact absurd h (by exact_mod_cast (by omega : (1 : ℤ) ≠ 4 * n))
  have hdup := digamma_two_mul hs2
  have href := digamma_one_sub hs1
  have hcot : Complex.cot ((π : ℂ) * (1 / 4)) = 1 := by
    rw [show (π : ℂ) * (1 / 4) = ((π / 4 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cot,
      Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity), Complex.ofReal_one]
  rw [hcot, mul_one] at href
  rw [show 2 * (1 / 4 : ℂ) = 1 / 2 by ring,
    show (1 / 4 : ℂ) + 1 / 2 = 1 - 1 / 4 by ring, href, digamma_one_half] at hdup
  linear_combination -hdup

/-- Explicit real part of the complex digamma function at `1 / 4`:
`(Complex.digamma (1 / 4)).re = -3 * Real.log 2 - Real.pi / 2 - Real.eulerMascheroniConstant`. -/
theorem re_digamma_one_fourth :
    (digamma (1 / 4)).re = -3 * Real.log 2 - Real.pi / 2 - Real.eulerMascheroniConstant := by
  rw [digamma_one_fourth]; simp [Complex.log_re]

/-- Vertical-line monotonicity of the real part of complex digamma in the right half-plane:
for all `c, a, b : ℝ` with `0 < c` and `c ≤ a`,
`(digamma c).re ≤ (digamma ((a : ℂ) + (b : ℂ) * I)).re`. -/
theorem re_digamma_ge_of_le {c a b : ℝ} (hc : 0 < c) (hca : c ≤ a) :
    (digamma c).re ≤ (digamma ((a : ℂ) + (b : ℂ) * I)).re := by
  set s : ℂ := (a : ℂ) + (b : ℂ) * I
  have hs_pos : 0 < s.re := by simp [s]; linarith
  have hc_pos : (0 : ℝ) < (c : ℂ).re := by simpa using hc
  rw [digamma_eq_gaussSeries (nonpole_of_re_pos hs_pos),
    digamma_eq_gaussSeries (nonpole_of_re_pos hc_pos), add_re, neg_re, ofReal_re, add_re, neg_re,
    ofReal_re, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
    Complex.reCLM.map_tsum (summable_gaussSeries s),
    Complex.reCLM.map_tsum (summable_gaussSeries (c : ℂ))]
  refine add_le_add_right ((Complex.reCLM.summable (summable_gaussSeries (c : ℂ))).tsum_le_tsum
    (fun n ↦ ?_) (Complex.reCLM.summable (summable_gaussSeries s))) _
  simp only [Complex.reCLM_apply]; rw [sub_re, sub_re]; refine sub_le_sub_left ?_ _
  rw [show (1 / ((c : ℂ) + (n : ℂ))).re = (c + (n : ℝ))⁻¹ by
      rw [show (c : ℂ) + (n : ℂ) = ((c + (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
        one_div, ← ofReal_inv, ofReal_re],
    one_div, inv_re, normSq_apply, add_re, add_im, natCast_re, natCast_im, add_zero]
  simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, I_im, mul_one, sub_self, add_zero,
    add_im, ofReal_im, mul_im, zero_add]
  have hn_a : 0 < a + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn_c : 0 < c + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  calc (a + (n : ℝ)) / ((a + (n : ℝ)) * (a + (n : ℝ)) + b * b)
      ≤ (a + (n : ℝ)) / ((a + (n : ℝ)) * (a + (n : ℝ))) := by gcongr; nlinarith
    _ = (a + (n : ℝ))⁻¹ := by field_simp
    _ ≤ (c + (n : ℝ))⁻¹ := inv_anti₀ hn_c (by linarith)

/-- Monotonicity of the real part of complex digamma in the half-plane `Re s ≥ 1 / 4`:
for all `a, b : ℝ` with `1 / 4 ≤ a`, `(digamma (1 / 4)).re ≤ (digamma (a + b * I)).re`. -/
theorem re_digamma_ge_re_digamma_one_fourth {a b : ℝ} (ha : 1 / 4 ≤ a) :
    (digamma (1 / 4)).re ≤ (digamma ((a : ℂ) + (b : ℂ) * I)).re := by
  simpa using re_digamma_ge_of_le (by norm_num : (0 : ℝ) < 1 / 4) ha

private lemma digamma_conj_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    digamma (star s) = star (digamma s) := by
  have hsc : 0 < (star s).re := by simpa using hs
  rw [digamma_eq_gaussSeries (nonpole_of_re_pos hsc),
    digamma_eq_gaussSeries (nonpole_of_re_pos hs)]
  have hmap : star (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (s + n))) =
      ∑' n : ℕ, star (1 / ((n : ℂ) + 1) - 1 / (s + n)) :=
    Complex.conjCLE.toContinuousLinearMap.map_tsum (summable_gaussSeries s)
  rw [star_add, star_neg, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, hmap]
  exact congrArg _ (tsum_congr fun n ↦ by simp)

end Complex

namespace Real

/-- Compatibility between the real Gamma logarithmic derivative and `(Complex.digamma x).re`. -/
theorem deriv_Gamma_div_Gamma (x : ℝ) :
    deriv Real.Gamma x / Real.Gamma x = (Complex.digamma x).re := by
  have h := congrArg Complex.re (Complex.digamma_ofReal (x := x))
  rw [Complex.ofReal_re, Real.digamma_def, logDeriv_apply] at h; exact h.symm

/-- Compatibility between the real Gamma logarithmic derivative at `1 / 4` and
`(Complex.digamma (1 / 4)).re`. -/
theorem deriv_Gamma_div_Gamma_one_fourth :
    deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) = (Complex.digamma (1 / 4)).re := by
  simpa using deriv_Gamma_div_Gamma (1 / 4)

/-- Explicit value
`deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) = -3 * log 2 - π / 2 - γ`. -/
theorem deriv_Gamma_div_Gamma_one_fourth_eq :
    deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) =
      -3 * Real.log 2 - Real.pi / 2 - Real.eulerMascheroniConstant := by
  rw [deriv_Gamma_div_Gamma_one_fourth, Complex.re_digamma_one_fourth]

end Real

/-! ### Section 2: 1D logarithmic integrability and even/odd Mellin–Plancherel identities -/

namespace SchwartzMap

private lemma exists_bound_schwartz_real (f : 𝓢(ℝ, ℂ)) :
    ∃ C ≥ 0, ∀ x : ℝ, ‖f x‖ ≤ C ∧ |x| * ‖f x‖ ≤ C ∧ |x| ^ 2 * ‖f x‖ ≤ C := by
  refine ⟨max (SchwartzMap.seminorm ℝ 0 0 f)
    (max (SchwartzMap.seminorm ℝ 1 0 f) (SchwartzMap.seminorm ℝ 2 0 f)),
    le_max_of_le_left (apply_nonneg _ _), fun x ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (by simpa [norm_iteratedFDeriv_zero] using le_seminorm ℝ 0 0 f x :
      ‖f x‖ ≤ SchwartzMap.seminorm ℝ 0 0 f).trans (le_max_left _ _)
  · exact (by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using le_seminorm ℝ 1 0 f x :
      |x| * ‖f x‖ ≤ SchwartzMap.seminorm ℝ 1 0 f).trans (le_max_of_le_right (le_max_left _ _))
  · exact (by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using le_seminorm ℝ 2 0 f x :
      |x| ^ 2 * ‖f x‖ ≤ SchwartzMap.seminorm ℝ 2 0 f).trans (le_max_of_le_right (le_max_right _ _))

private lemma rpow_neg_two_eq_inv_sq {y : ℝ} (hy : 0 < y) : y ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy.le, Real.rpow_natCast]

private lemma integrable_inv_one_add_abs_sq :
    Integrable (fun x : ℝ ↦ (1 + |x|) ^ (-2 : ℝ)) volume := by
  refine integrable_inv_one_add_sq.mono'
    ((continuous_const.add continuous_abs).measurable.pow_const _).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hpos : 0 < 1 + |x| := by linarith [abs_nonneg x]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), rpow_neg_two_eq_inv_sq hpos]
  exact inv_anti₀ (by positivity) (by nlinarith [abs_nonneg x, sq_abs x])

private lemma integrableOn_rpow_neg_half_abs_Icc :
    IntegrableOn (fun x : ℝ ↦ |x| ^ (-1 / 2 : ℝ)) (Icc (-1 : ℝ) 1) volume := by
  have h01 : IntegrableOn (fun x : ℝ ↦ |x| ^ (-1 / 2 : ℝ)) (Ioc (0 : ℝ) 1) volume :=
    (by simpa [uIoc_of_le zero_le_one] using (intervalIntegral.intervalIntegrable_rpow'
      (a := 0) (b := 1) (by norm_num : (-1 : ℝ) < -1 / 2)).1 :
      IntegrableOn (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) (Ioc (0 : ℝ) 1) volume).congr_fun
      (fun x hx ↦ by rw [abs_of_pos hx.1]) measurableSet_Ioc
  have hneg : IntegrableOn (fun x : ℝ ↦ |x| ^ (-1 / 2 : ℝ)) (Ioc (-1 : ℝ) 0) volume := by
    have hcomp := (h01.mono_set Ioo_subset_Ioc_self).comp_neg
    rw [show -Ioo (0 : ℝ) 1 = Ioo (-1 : ℝ) 0 by ext x; simp [and_comm]] at hcomp
    exact (hcomp.congr_fun (fun x _ ↦ by simp [abs_neg]) measurableSet_Ioo).congr_set_ae
      Ioo_ae_eq_Ioc.symm
  exact ((by rw [← Ioc_union_Ioc_eq_Ioc (by norm_num) zero_le_one]; exact hneg.union h01 :
    IntegrableOn (fun x : ℝ ↦ |x| ^ (-1 / 2 : ℝ)) (Ioc (-1 : ℝ) 1) volume)).congr_set_ae
    Ioc_ae_eq_Icc.symm

private lemma integrable_of_Icc_and_compl {g : ℝ → ℝ}
    (h1 : IntegrableOn g (Icc (-1 : ℝ) 1) volume)
    (h2 : IntegrableOn g (Icc (-1 : ℝ) 1)ᶜ volume) : Integrable g volume := by
  rw [← integrableOn_univ, ← union_compl_self (Icc (-1 : ℝ) 1)]; exact h1.union h2

private lemma schwartz_compl_Icc_props (f : 𝓢(ℝ, ℂ)) :
    ∃ C ≥ 0, (∀ x : ℝ, ‖f x‖ ≤ C ∧ |x| * ‖f x‖ ≤ C ∧ |x| ^ 2 * ‖f x‖ ≤ C) ∧
      ∀ x ∈ (Icc (-1 : ℝ) 1)ᶜ, 1 < |x| ∧ 0 < 1 + |x| ∧ (1 + |x|) ^ 2 * ‖f x‖ ≤ 4 * C := by
  obtain ⟨C, hC, hbd⟩ := exists_bound_schwartz_real f
  refine ⟨C, hC, hbd, fun x hx ↦ ?_⟩
  rw [mem_compl_iff, mem_Icc, not_and_or, not_le, not_le] at hx
  refine ⟨by rcases hx with h | h; exacts [lt_abs.mpr (Or.inr (by linarith)),
      lt_abs.mpr (Or.inl h)],
    by linarith [abs_nonneg x], ?_⟩
  have hle : (1 + |x|) ^ 2 ≤ 2 * (1 + |x| ^ 2) := by nlinarith [sq_nonneg (|x| - 1)]
  calc (1 + |x|) ^ 2 * ‖f x‖ ≤ 2 * (1 + |x| ^ 2) * ‖f x‖ := by gcongr
    _ = 2 * ‖f x‖ + 2 * (|x| ^ 2 * ‖f x‖) := by ring
    _ ≤ 4 * C := by linarith [(hbd x).1, (hbd x).2.2]

/-- For every 1D complex-valued Schwartz function `f`, `x ↦ |x| ^ (-1 / 2 : ℝ) * ‖f x‖` is
integrable with respect to Lebesgue measure on `ℝ`. -/
theorem integrable_rpow_neg_half_abs_mul_real (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ |x| ^ (-1 / 2 : ℝ) * ‖f x‖) volume := by
  obtain ⟨C, _, hbd, hcompl⟩ := schwartz_compl_Icc_props f
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ (-1 / 2 : ℝ) * ‖f x‖) volume :=
    ((continuous_abs.measurable.pow_const _).mul
      (f.continuous.norm.measurable)).aestronglyMeasurable
  refine integrable_of_Icc_and_compl ?_ ?_
  · refine (integrableOn_rpow_neg_half_abs_Icc.const_mul C).mono' hm.restrict ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (norm_nonneg _)),
      mul_comm C]
    exact mul_le_mul_of_nonneg_left (hbd x).1 (Real.rpow_nonneg (abs_nonneg x) _)
  · refine (integrable_inv_one_add_abs_sq.integrableOn.const_mul (4 * C)).mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    obtain ⟨hx1, hpos, hsq⟩ := hcompl x hx
    have hpow1 : |x| ^ (-1 / 2 : ℝ) ≤ 1 :=
      (Real.rpow_le_rpow_of_nonpos zero_lt_one hx1.le (by norm_num)).trans_eq (Real.one_rpow _)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (norm_nonneg _))]
    calc |x| ^ (-1 / 2 : ℝ) * ‖f x‖ ≤ ‖f x‖ := by
          simpa using mul_le_mul_of_nonneg_right hpow1 (norm_nonneg _)
      _ ≤ 4 * C * (1 + |x|) ^ (-2 : ℝ) := by
          rw [rpow_neg_two_eq_inv_sq hpos, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 2),
            mul_comm]; exact hsq

/-- For every 1D complex-valued Schwartz function `f`, `x ↦ Real.log |x| * ‖f x‖ ^ 2` is
integrable with respect to Lebesgue measure on `ℝ`. -/
theorem integrable_log_abs_mul_norm_sq_real (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun x : ℝ ↦ Real.log |x| * ‖f x‖ ^ 2) volume := by
  obtain ⟨C, _, hbd, hcompl⟩ := schwartz_compl_Icc_props f
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.log |x| * ‖f x‖ ^ 2) volume :=
    ((Real.measurable_log.comp continuous_abs.measurable).mul
      ((f.continuous.norm.pow 2).measurable)).aestronglyMeasurable
  refine integrable_of_Icc_and_compl ?_ ?_
  · refine (integrableOn_rpow_neg_half_abs_Icc.const_mul (2 * C ^ 2)).mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖)]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have habs_pos : 0 < |x| := abs_pos.mpr hx0
      have hlog : |Real.log (|x|)| ≤ 2 * |x| ^ (-1 / 2 : ℝ) := by
        rw [abs_of_nonpos (Real.log_nonpos habs_pos.le (abs_le.mpr hx)), ← Real.log_inv]
        have hle := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos habs_pos (-1 / 2))).trans
          (sub_le_self _ zero_le_one)
        rw [Real.log_rpow habs_pos] at hle; rw [Real.log_inv]; linarith
      calc |Real.log (|x|)| * ‖f x‖ ^ 2 ≤ (2 * |x| ^ (-1 / 2 : ℝ)) * C ^ 2 :=
            mul_le_mul hlog (pow_le_pow_left₀ (norm_nonneg _) (hbd x).1 2) (sq_nonneg _)
              (by positivity)
        _ = 2 * C ^ 2 * |x| ^ (-1 / 2 : ℝ) := by ring
  · refine (integrable_inv_one_add_abs_sq.integrableOn.const_mul (8 * C ^ 2)).mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    obtain ⟨hx1, hpos, hsq⟩ := hcompl x hx
    have hlog : |Real.log (|x|)| ≤ 1 + |x| := by
      rw [abs_of_nonneg (Real.log_nonneg hx1.le)]
      exact (Real.log_le_sub_one_of_pos (zero_lt_one.trans hx1)).trans (by linarith)
    have h1' : (1 + |x|) * ‖f x‖ ≤ 2 * C := by
      rw [add_mul, one_mul]; linarith [(hbd x).1, (hbd x).2.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖)]
    calc |Real.log (|x|)| * ‖f x‖ ^ 2 ≤ (1 + |x|) * ‖f x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hlog (sq_nonneg _)
      _ ≤ 8 * C ^ 2 * (1 + |x|) ^ (-2 : ℝ) := by
          rw [rpow_neg_two_eq_inv_sq hpos, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos 2)]
          calc (1 + |x|) * ‖f x‖ ^ 2 * (1 + |x|) ^ 2 =
                ((1 + |x|) * ‖f x‖) * ((1 + |x|) ^ 2 * ‖f x‖) := by ring
            _ ≤ (2 * C) * (4 * C) := by gcongr
            _ = 8 * C ^ 2 := by ring

/-- One-dimensional parity log-lift `u ↦ e^{u/2} (f(e^u) + (-1)^σ f(-e^u)) / 2` for `σ : Fin 2`
(`0` = even, `1` = odd) and `f : 𝓢(ℝ, ℂ)`. -/
def logLift1D (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) (u : ℝ) : ℂ :=
  ((Real.exp (u / 2) : ℝ) : ℂ) * ((f (Real.exp u) + (-1 : ℂ) ^ (σ : ℕ) * f (-Real.exp u)) / 2)

theorem logLift1D_def (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) :
    logLift1D f σ = fun u : ℝ ↦
      ((Real.exp (u / 2) : ℝ) : ℂ) *
        ((f (Real.exp u) + (-1 : ℂ) ^ (σ : ℕ) * f (-Real.exp u)) / 2) := by
  funext u; rw [logLift1D]

@[simp, grind =] theorem logLift1D_apply (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) (u : ℝ) :
    logLift1D f σ u =
      ((Real.exp (u / 2) : ℝ) : ℂ) *
        ((f (Real.exp u) + (-1 : ℂ) ^ (σ : ℕ) * f (-Real.exp u)) / 2) := by rw [logLift1D]

/-- One-dimensional Mellin–Fourier mode
`τ ↦ ∫ u : ℝ, Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) * logLift1D f σ u`. -/
def mellinMode1D (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) (τ : ℝ) : ℂ :=
  ∫ u : ℝ, Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) * logLift1D f σ u

theorem mellinMode1D_def (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) :
    mellinMode1D f σ = fun τ : ℝ ↦
      ∫ u : ℝ, Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) * logLift1D f σ u := by
  funext τ; rw [mellinMode1D]

@[simp, grind =] theorem mellinMode1D_apply (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) (τ : ℝ) :
    mellinMode1D f σ τ =
      ∫ u : ℝ, Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) * logLift1D f σ u := by
  rw [mellinMode1D]

private lemma continuous_logLift1D (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) : Continuous (logLift1D f σ) := by
  rw [logLift1D_def]; fun_prop

private lemma norm_logLift1D_le (f : 𝓢(ℝ, ℂ)) :
    ∃ C ≥ 0, ∀ (σ : Fin 2) (u : ℝ), ‖logLift1D f σ u‖ ≤ C * Real.exp (-|u| / 2) := by
  obtain ⟨C, hC, hbd⟩ := exists_bound_schwartz_real f
  refine ⟨C, hC, fun σ u ↦ ?_⟩
  rw [logLift1D_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_div, Complex.norm_ofNat]
  have htri : ‖f (Real.exp u) + (-1 : ℂ) ^ (σ : ℕ) * f (-Real.exp u)‖ ≤
      ‖f (Real.exp u)‖ + ‖f (-Real.exp u)‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]
    have h2p := (hbd (Real.exp u)).2.2; have h2n := (hbd (-Real.exp u)).2.2
    rw [abs_of_pos (Real.exp_pos u)] at h2p; rw [abs_neg, abs_of_pos (Real.exp_pos u)] at h2n
    have hexp_sq : Real.exp (2 * u) = Real.exp u ^ 2 := by
      rw [show (2 : ℝ) * u = (2 : ℕ) * u by norm_num, Real.exp_natCast_mul]
    have hsum_le : ‖f (Real.exp u)‖ + ‖f (-Real.exp u)‖ ≤ 2 * C * Real.exp (-2 * u) := by
      rw [show (-2 : ℝ) * u = -(2 * u) by ring, Real.exp_neg, hexp_sq, ← div_eq_mul_inv,
        le_div_iff₀ (pow_pos (Real.exp_pos u) 2)]; linarith
    refine (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (htri.trans hsum_le) zero_le_two) (Real.exp_pos _).le).trans ?_
    rw [show Real.exp (u / 2) * (2 * C * Real.exp (-2 * u) / 2) = C * Real.exp (-(3 / 2) * u) by
      rw [show 2 * C * Real.exp (-2 * u) / 2 = C * Real.exp (-2 * u) by ring,
        mul_left_comm, ← Real.exp_add]; congr 2; ring]; gcongr; linarith
  · push Not at hu; rw [abs_of_neg hu, neg_neg]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (htri.trans (add_le_add (hbd (Real.exp u)).1 (hbd (-Real.exp u)).1)) zero_le_two)
      (Real.exp_pos _).le).trans_eq (by ring)

private lemma integrable_abs_pow_mul_exp_neg_half_abs (p : ℕ) :
    Integrable (fun u : ℝ ↦ |u| ^ p * Real.exp (-|u| / 2)) volume := by
  have hpos : IntegrableOn (fun u : ℝ ↦ |u| ^ p * Real.exp (-|u| / 2)) (Ioi (0 : ℝ)) volume := by
    have hcomp := (integrableOn_Ioi_comp_mul_left_iff
      (f := fun v : ℝ ↦ Real.exp (-v) * v ^ ((p : ℝ) + 1 - 1)) 0
      (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      (by simpa using Real.GammaIntegral_convergent (show (0 : ℝ) < (p : ℝ) + 1 by positivity))
    refine IntegrableOn.congr_fun (hcomp.const_mul ((2 : ℝ) ^ p)) (fun u hu ↦ ?_) measurableSet_Ioi
    rw [abs_of_pos hu, show (p : ℝ) + 1 - 1 = (p : ℝ) by ring, Real.rpow_natCast,
      mul_pow (1 / 2 : ℝ) u p, show -(1 / 2 * u) = -u / 2 by ring,
      ← mul_left_comm (Real.exp _), ← mul_assoc ((2 : ℝ) ^ p), ← mul_pow,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul, mul_comm]
  have hneg : IntegrableOn (fun u : ℝ ↦ |u| ^ p * Real.exp (-|u| / 2)) (Iic (0 : ℝ)) volume := by
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have hcomp := hpos.comp_neg
    rw [show -Ioi (0 : ℝ) = Iio (0 : ℝ) by ext u; simp] at hcomp
    exact hcomp.congr_fun (fun u _ ↦ by simp [abs_neg]) measurableSet_Iio
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hneg.union hpos

private lemma integrable_pow_mul_logLift1D (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) (p : ℕ) :
    Integrable (fun u : ℝ ↦ (u : ℂ) ^ p * logLift1D f σ u) volume := by
  obtain ⟨C, _, hbd⟩ := norm_logLift1D_le f
  refine ((integrable_abs_pow_mul_exp_neg_half_abs p).const_mul C).mono'
    ((Complex.continuous_ofReal.pow p).mul (continuous_logLift1D f σ)).aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hbd σ u) (pow_nonneg (abs_nonneg u) p)

private lemma memLp_pow_mul_logLift1D (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) (p : ℕ) :
    MemLp (fun u : ℝ ↦ (u : ℂ) ^ p * logLift1D f σ u) 2 volume := by
  obtain ⟨C, _, hbd⟩ := norm_logLift1D_le f
  have hc : Continuous fun u : ℝ ↦ (u : ℂ) ^ p * logLift1D f σ u :=
    (Complex.continuous_ofReal.pow p).mul (continuous_logLift1D f σ)
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    (((integrable_abs_pow_mul_exp_neg_half_abs (2 * p)).const_mul (C ^ 2)).mono'
      (hc.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, ← pow_mul, mul_comm p 2]
  calc |u| ^ (2 * p) * ‖logLift1D f σ u‖ ^ 2
      ≤ |u| ^ (2 * p) * (C * Real.exp (-|u| / 2)) ^ 2 := by gcongr; exact hbd σ u
    _ = C ^ 2 * (|u| ^ (2 * p) * Real.exp (-|u| / 2) * Real.exp (-|u| / 2)) := by ring
    _ ≤ C ^ 2 * (|u| ^ (2 * p) * Real.exp (-|u| / 2)) := by
        simpa using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg u])) (by positivity)) (sq_nonneg C)

private lemma integrable_logLift1D (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) :
    Integrable (logLift1D f σ) volume :=
  (integrable_pow_mul_logLift1D f σ 0).congr (ae_of_all _ fun u ↦ by simp)

private lemma memLp_logLift1D (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) : MemLp (logLift1D f σ) 2 volume :=
  (memLp_pow_mul_logLift1D f σ 0).ae_eq (ae_of_all _ fun u ↦ by simp)

private lemma integrable_mul_logLift1D (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) :
    Integrable (fun u : ℝ ↦ (u : ℂ) * logLift1D f σ u) volume :=
  (integrable_pow_mul_logLift1D f σ 1).congr (ae_of_all _ fun u ↦ by simp)

private lemma memLp_mul_logLift1D (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) :
    MemLp (fun u : ℝ ↦ (u : ℂ) * logLift1D f σ u) 2 volume :=
  (memLp_pow_mul_logLift1D f σ 1).ae_eq (ae_of_all _ fun u ↦ by simp)

private lemma integrable_weight_norm_logLift1D_sq (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) {w : ℝ → ℝ}
    (hw_c : Continuous w) (hw_bd : ∀ u : ℝ, |w u| ≤ 1 + |u|) :
    Integrable (fun u : ℝ ↦ w u * ‖logLift1D f σ u‖ ^ 2) volume := by
  refine (((memLp_logLift1D f σ).integrable_norm_pow two_ne_zero |>.add
    ((memLp_mul_logLift1D f σ).integrable_norm_pow two_ne_zero)).const_mul 2).mono'
    (hw_c.mul ((continuous_logLift1D f σ).norm.pow 2)).aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖logLift1D f σ u‖),
    norm_mul, Complex.norm_real, mul_pow]
  have h1 : |w u| ≤ 2 * (1 + |u| ^ 2) := by have := hw_bd u; nlinarith [sq_nonneg (|u| - 1)]
  calc |w u| * ‖logLift1D f σ u‖ ^ 2 ≤ (2 * (1 + |u| ^ 2)) * ‖logLift1D f σ u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = 2 * (‖logLift1D f σ u‖ ^ 2 + |u| ^ 2 * ‖logLift1D f σ u‖ ^ 2) := by ring

private lemma integral_real_eq_Ioi_add_neg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → E} (hF : Integrable F volume) :
    ∫ x : ℝ, F x = ∫ r in Ioi (0 : ℝ), (F r + F (-r)) := by
  have h1 := (integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ))) hF).symm
  have h2 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun r : ℝ ↦ F (-r)) (Ioi (0 : ℝ))
  have h3 : IntegrableOn (fun r : ℝ ↦ F (-r)) (Ioi (0 : ℝ)) volume := by
    have h := (hF.integrableOn (s := Iio (0 : ℝ))).comp_neg
    rwa [show -Iio (0 : ℝ) = Ioi (0 : ℝ) by ext x; simp] at h
  rw [compl_Ioi, ← setIntegral_congr_set Iio_ae_eq_Iic] at h1
  rw [show (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) by ext x; simp] at h2
  simp only [neg_neg] at h2
  rw [h1, h2, ← integral_add hF.integrableOn h3]

private lemma sum_norm_logLift1D_sq (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    2 * ∑ σ : Fin 2, ‖logLift1D f σ u‖ ^ 2 =
      Real.exp u * (‖f (Real.exp u)‖ ^ 2 + ‖f (-Real.exp u)‖ ^ 2) := by
  rw [Fin.sum_univ_two]
  simp only [logLift1D_apply, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    one_mul, ← sub_eq_add_neg, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, norm_div, Complex.norm_ofNat, mul_pow]
  have hpar (z w : ℂ) : ‖z + w‖ ^ 2 + ‖z - w‖ ^ 2 = 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im]; ring
  rw [show Real.exp (u / 2) ^ 2 = Real.exp u by rw [← Real.exp_natCast_mul]; congr 1; ring,
    ← mul_add, div_pow, div_pow, ← add_div, hpar]; ring

private lemma integral_weight_real_eq_sum_logLift1D (f : 𝓢(ℝ, ℂ)) {w : ℝ → ℝ}
    (hw_int : Integrable (fun x : ℝ ↦ w (Real.log |x|) * ‖f x‖ ^ 2) volume)
    (hw_lift : ∀ σ : Fin 2, Integrable (fun u : ℝ ↦ w u * ‖logLift1D f σ u‖ ^ 2) volume) :
    2 * ∑ σ : Fin 2, ∫ u : ℝ, w u * ‖logLift1D f σ u‖ ^ 2 =
      ∫ x : ℝ, w (Real.log |x|) * ‖f x‖ ^ 2 := by
  rw [integral_real_eq_Ioi_add_neg hw_int, ← integral_comp_exp, Fin.sum_univ_two,
    ← integral_add (hw_lift 0) (hw_lift 1), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [smul_eq_mul, abs_of_pos (Real.exp_pos u), abs_neg, abs_of_pos (Real.exp_pos u),
    Real.log_exp, ← mul_add (w u), ← Fin.sum_univ_two (fun σ : Fin 2 ↦ ‖logLift1D f σ u‖ ^ 2),
    mul_left_comm (2 : ℝ) (w u), sum_norm_logLift1D_sq]; ring

/-- Parity Parseval decomposition of `∫ ‖f‖²` on `ℝ` in terms of `logLift1D f σ`. -/
theorem integral_norm_sq_eq_sum_logLift1D (f : 𝓢(ℝ, ℂ)) :
    2 * ∑ σ : Fin 2, ∫ u : ℝ, ‖logLift1D f σ u‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  simpa only [one_mul] using integral_weight_real_eq_sum_logLift1D f (w := fun _ ↦ (1 : ℝ))
    (by simpa only [one_mul] using (f.memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero)
    (fun σ ↦ integrable_weight_norm_logLift1D_sq f σ continuous_const
      (fun u ↦ by rw [abs_one]; linarith [abs_nonneg u]))

/-- Parity Parseval decomposition of `∫ log |x| * ‖f x‖²` on `ℝ` in terms of `logLift1D f σ`. -/
theorem integral_log_abs_mul_norm_sq_eq_sum_logLift1D (f : 𝓢(ℝ, ℂ)) :
    2 * ∑ σ : Fin 2, ∫ u : ℝ, u * ‖logLift1D f σ u‖ ^ 2 = ∫ x : ℝ, Real.log |x| * ‖f x‖ ^ 2 := by
  simpa only [id_eq] using integral_weight_real_eq_sum_logLift1D f (w := id)
    (integrable_log_abs_mul_norm_sq_real f)
    (fun σ ↦ integrable_weight_norm_logLift1D_sq f σ continuous_id
      (fun u ↦ by simp only [id_eq]; linarith [abs_nonneg u]))

private lemma mellinMode1D_eq_fourier (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) (ξ : ℝ) :
    mellinMode1D f σ (2 * π * ξ) = 𝓕 (logLift1D f σ) ξ := by
  rw [mellinMode1D_apply, Real.fourier_eq']; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [smul_eq_mul]; congr 2; simp only [RCLike.inner_apply, conj_trivial]
  push_cast; ring

/-- The 1D Mellin–Fourier mode `mellinMode1D f σ` is differentiable everywhere on `ℝ`, with
derivative `-i ∫ u, u * exp (-i τ u) * logLift1D f σ u`. -/
theorem hasDerivAt_mellinMode1D (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) (τ : ℝ) :
    HasDerivAt (mellinMode1D f σ)
      (-Complex.I * ∫ u : ℝ, (u : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) *
        logLift1D f σ u) τ := by
  obtain ⟨C, _, hbd⟩ := norm_logLift1D_le f
  have hdiff : HasDerivAt
      (fun t : ℝ ↦ ∫ u : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) * logLift1D f σ u)
      (∫ u : ℝ, (-Complex.I * (u : ℂ)) * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) *
        logLift1D f σ u) τ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (t u : ℝ) ↦ Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) * logLift1D f σ u)
      (F' := fun (t u : ℝ) ↦ (-Complex.I * (u : ℂ)) *
        Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ)) * logLift1D f σ u)
      (Metric.ball_mem_nhds τ zero_lt_one)
      (bound := fun u : ℝ ↦ C * (|u| ^ 1 * Real.exp (-|u| / 2)))
      (Eventually.of_forall fun t ↦ ((by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))).mul
        (continuous_logLift1D f σ)).aestronglyMeasurable) ?_
      (((continuous_const.mul Complex.continuous_ofReal).mul
        (by fun_prop)).mul (continuous_logLift1D f σ)).aestronglyMeasurable ?_
      ((integrable_abs_pow_mul_exp_neg_half_abs 1).const_mul C) ?_).2
    · refine (integrable_logLift1D f σ).norm.mono' ((by fun_prop : Continuous fun u : ℝ ↦
        Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ))).mul
        (continuous_logLift1D f σ)).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      rw [norm_mul, show -Complex.I * (τ : ℂ) * (u : ℂ) =
          (((-(τ * u)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    · refine ae_of_all _ fun u t _ ↦ ?_
      rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, show -Complex.I * (t : ℂ) * (u : ℂ) =
          (((-(t * u)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, pow_one, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hbd σ u) (abs_nonneg u)
    · refine ae_of_all _ fun u t _ ↦ ?_
      exact ((by simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
        (-Complex.I)).mul_const (u : ℂ) :
        HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ) * (u : ℂ)) (-Complex.I * (u : ℂ))
          t).cexp.mul_const (logLift1D f σ u)).congr_deriv (by ring)
  rw [mellinMode1D_def]; refine hdiff.congr_deriv ?_
  rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun u ↦ by ring)

private lemma deriv_mellinMode1D_eq_fourier (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) (ξ : ℝ) :
    deriv (mellinMode1D f σ) (2 * π * ξ) =
      -Complex.I * 𝓕 (fun u : ℝ ↦ (u : ℂ) * logLift1D f σ u) ξ := by
  rw [(hasDerivAt_mellinMode1D f σ (2 * π * ξ)).deriv, Real.fourier_eq']
  congr 1; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hexp : Complex.exp (-Complex.I * ((2 * π * ξ : ℝ) : ℂ) * (u : ℂ)) =
      Complex.exp (((-2 * π * ⟪u, ξ⟫ : ℝ) : ℂ) * Complex.I) := by
    congr 1; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
  rw [smul_eq_mul, hexp]; ring

private lemma memLp_star_of_memLp {h : ℝ → ℂ} (hh : MemLp h 2 volume) :
    MemLp (fun x : ℝ ↦ star (h x)) 2 volume :=
  (memLp_two_iff_integrable_sq_norm
    (Complex.conjCLE.continuous.comp_aestronglyMeasurable hh.aestronglyMeasurable)).mpr
    (by simpa using hh.integrable_norm_pow two_ne_zero)

private lemma plancherel_L1_L2_inner {h₁ h₂ : ℝ → ℂ} (h₁₁ : Integrable h₁ volume)
    (h₁₂ : MemLp h₁ 2 volume) (h₂₁ : Integrable h₂ volume) (h₂₂ : MemLp h₂ 2 volume) :
    Integrable (fun ξ : ℝ ↦ star (𝓕 h₁ ξ) * 𝓕 h₂ ξ) volume ∧
      ∫ ξ : ℝ, star (𝓕 h₁ ξ) * 𝓕 h₂ ξ = ∫ u : ℝ, star (h₁ u) * h₂ u := by
  refine ⟨(memLp_star_of_memLp (h₁₁.memLp_fourier_two h₁₂)).integrable_mul
    (h₂₁.memLp_fourier_two h₂₂), ?_⟩
  have hinner := MeasureTheory.Lp.inner_fourier_eq (h₁₂.toLp h₁) (h₂₂.toLp h₂)
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def] at hinner
  rw [← show (∫ ξ : ℝ, inner ℂ ((𝓕 (h₁₂.toLp h₁) : Lp ℂ 2 volume) ξ)
        ((𝓕 (h₂₂.toLp h₂) : Lp ℂ 2 volume) ξ)) = ∫ ξ : ℝ, star (𝓕 h₁ ξ) * 𝓕 h₂ ξ by
      refine integral_congr_ae ?_
      filter_upwards [h₁₁.coeFn_fourier_toLp h₁₂, h₂₁.coeFn_fourier_toLp h₂₂] with ξ hξ₁ hξ₂
      rw [hξ₁, hξ₂, RCLike.inner_apply', ← RCLike.star_def],
    ← show (∫ u : ℝ, inner ℂ ((h₁₂.toLp h₁) u) ((h₂₂.toLp h₂) u)) = ∫ u : ℝ, star (h₁ u) * h₂ u by
      refine integral_congr_ae ?_
      filter_upwards [h₁₂.coeFn_toLp, h₂₂.coeFn_toLp] with u hu₁ hu₂
      rw [hu₁, hu₂, RCLike.inner_apply', ← RCLike.star_def], hinner]

private lemma plancherel_mellinMode1D_aux (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) {h₂ : ℝ → ℂ}
    (hh₂_int : Integrable h₂ volume) (hh₂_lp : MemLp h₂ 2 volume)
    {g : ℝ → ℝ} (hg : ∀ ξ : ℝ, (star (𝓕 (logLift1D f σ) ξ) * 𝓕 h₂ ξ).re = g (2 * π * ξ)) :
    Integrable g volume ∧
      2 * π * ∫ u : ℝ, (star (logLift1D f σ u) * h₂ u).re = ∫ τ : ℝ, g τ := by
  have hp := plancherel_L1_L2_inner (integrable_logLift1D f σ) (memLp_logLift1D f σ)
    hh₂_int hh₂_lp
  refine ⟨(integrable_comp_mul_left_iff (g := g) Real.two_pi_pos.ne').mp
    (hp.1.re.congr (ae_of_all _ fun ξ ↦ by dsimp only; rw [RCLike.re_to_complex, hg ξ])), ?_⟩
  have hint_u : Integrable (fun u : ℝ ↦ star (logLift1D f σ u) * h₂ u) volume :=
    (memLp_star_of_memLp (memLp_logLift1D f σ)).integrable_mul hh₂_lp
  have hre := congrArg Complex.reCLM hp.2
  rw [← Complex.reCLM.integral_comp_comm hp.1, ← Complex.reCLM.integral_comp_comm hint_u] at hre
  simp only [Complex.reCLM_apply] at hre
  rw [show (∫ ξ : ℝ, (star (𝓕 (logLift1D f σ) ξ) * 𝓕 h₂ ξ).re) = ∫ ξ : ℝ, g (2 * π * ξ) from
    integral_congr_ae (ae_of_all _ fun ξ ↦ by dsimp only; exact hg ξ)] at hre
  have hscale := Measure.integral_comp_mul_left g (2 * π)
  rw [abs_of_pos (inv_pos.mpr Real.two_pi_pos), smul_eq_mul] at hscale
  rw [← hre, hscale, mul_inv_cancel_left₀ Real.two_pi_pos.ne']

/-- One-dimensional Mellin–Plancherel `L²` norm identity for the parity mode `σ`:
`2π ∫ u, ‖logLift1D f σ u‖² = ∫ τ, ‖mellinMode1D f σ τ‖²`. -/
theorem plancherel_mellinMode1D_norm_sq (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) :
    Integrable (fun τ : ℝ ↦ ‖mellinMode1D f σ τ‖ ^ 2) volume ∧
      2 * π * ∫ u : ℝ, ‖logLift1D f σ u‖ ^ 2 = ∫ τ : ℝ, ‖mellinMode1D f σ τ‖ ^ 2 := by
  have h := plancherel_mellinMode1D_aux f σ (integrable_logLift1D f σ) (memLp_logLift1D f σ)
    (g := fun τ : ℝ ↦ ‖mellinMode1D f σ τ‖ ^ 2) (fun ξ ↦ by
      rw [← mellinMode1D_eq_fourier, RCLike.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re])
  exact ⟨h.1, h.2.symm.trans (congrArg (2 * π * ·) (integral_congr_ae (ae_of_all _ fun u ↦ by
    dsimp only; rw [RCLike.star_def, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]))) |>.symm⟩

/-- One-dimensional Mellin–Plancherel logarithmic-weight identity for the parity mode `σ`:
`2π ∫ u, u * ‖logLift1D f σ u‖² =
  ∫ τ, Re (i * star (mellinMode1D f σ τ) * deriv (mellinMode1D f σ) τ)`. -/
theorem plancherel_mellinMode1D_log (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) :
    Integrable (fun τ : ℝ ↦
        (Complex.I * star (mellinMode1D f σ τ) * deriv (mellinMode1D f σ) τ).re) volume ∧
      2 * π * ∫ u : ℝ, u * ‖logLift1D f σ u‖ ^ 2 =
        ∫ τ : ℝ, (Complex.I * star (mellinMode1D f σ τ) * deriv (mellinMode1D f σ) τ).re := by
  have h := plancherel_mellinMode1D_aux f σ (integrable_mul_logLift1D f σ)
    (memLp_mul_logLift1D f σ)
    (g := fun τ : ℝ ↦ (Complex.I * star (mellinMode1D f σ τ) * deriv (mellinMode1D f σ) τ).re)
    (fun ξ ↦ by
      congr 1; rw [← mellinMode1D_eq_fourier, deriv_mellinMode1D_eq_fourier]
      linear_combination star (mellinMode1D f σ (2 * π * ξ)) *
        𝓕 (fun u : ℝ ↦ (u : ℂ) * logLift1D f σ u) ξ * Complex.I_sq)
  exact ⟨h.1, h.2.symm.trans (congrArg (2 * π * ·) (integral_congr_ae (ae_of_all _ fun u ↦ by
    dsimp only; rw [mul_left_comm, RCLike.star_def, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]))) |>.symm⟩

/-! ### Section 3: 1D Mellin–Fourier intertwining and Beckner's inequality -/

private def polyGaussian1D (m : ℕ) {t : ℝ} (ht : 0 < t) : 𝓢(ℝ, ℂ) :=
  smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ m)
    (gaussian (V := ℝ) (b := ((π * t : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity))

private lemma polyGaussian1D_apply (m : ℕ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    polyGaussian1D m ht x = (x : ℂ) ^ m * Complex.exp (-((π * t : ℝ) : ℂ) * (x ^ 2 : ℝ)) := by
  have htemp : (fun x : ℝ ↦ (x : ℂ) ^ m).HasTemperateGrowth :=
    (Complex.ofRealCLM.hasTemperateGrowth).pow m
  rw [polyGaussian1D, smulLeftCLM_apply_apply htemp, gaussian_apply, smul_eq_mul,
    Real.norm_eq_abs, ← Complex.ofReal_pow |x| 2, sq_abs, Complex.ofReal_pow]

private lemma polyGaussian1D_zero_eq {t : ℝ} (ht : 0 < t) :
    polyGaussian1D 0 ht =
      gaussian (V := ℝ) (b := ((π * t : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) := by
  ext x; rw [polyGaussian1D_apply, pow_zero, one_mul, gaussian_apply, Real.norm_eq_abs,
    ← Complex.ofReal_pow |x| 2, sq_abs, Complex.ofReal_pow]

private lemma fourier_polyGaussian1D_zero {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    𝓕 (polyGaussian1D 0 ht) ξ =
      (t : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.exp (-((π / t : ℝ) : ℂ) * (ξ ^ 2 : ℝ)) := by
  rw [polyGaussian1D_zero_eq ht, fourier_gaussian_real_apply (mul_pos Real.pi_pos ht) ξ,
    gaussian_apply]
  have hrpow : (((t⁻¹ : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) = (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_mul ht.le, Complex.ofReal_cpow ht.le]
    congr 1; push_cast; ring
  rw [Module.finrank_self ℝ, Nat.cast_one,
    show π / (π * t) = t⁻¹ by field_simp [Real.pi_ne_zero, ht.ne'],
    show π ^ 2 / (π * t) = π / t by field_simp [Real.pi_ne_zero, ht.ne'], hrpow, Real.norm_eq_abs,
    ← Complex.ofReal_pow |ξ| 2, sq_abs, Complex.ofReal_pow]

private lemma fourier_polyGaussian1D_one {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    𝓕 (polyGaussian1D 1 ht) ξ =
      (-Complex.I) * (t : ℂ) ^ (-(3 / 2 : ℂ)) * (ξ : ℂ) *
        Complex.exp (-((π / t : ℝ) : ℂ) * (ξ ^ 2 : ℝ)) := by
  have hderiv : ∂_{(1 : ℝ)} (polyGaussian1D 0 ht) =
      (-(2 * (π : ℂ) * (t : ℂ))) • polyGaussian1D 1 ht := by
    ext x
    rw [polyGaussian1D_zero_eq ht, lineDerivOp_gaussian_real_apply (mul_pos Real.pi_pos ht) 1 x,
      smul_apply, polyGaussian1D_apply, smul_eq_mul, ← polyGaussian1D_zero_eq ht,
      polyGaussian1D_apply, show ⟪x, (1 : ℝ)⟫ = x by simp, pow_zero, one_mul, pow_one]
    push_cast; ring
  have hF := congrArg (fun u : 𝓢(ℝ, ℂ) ↦ 𝓕 u ξ) hderiv
  rw [FourierSMul.fourier_smul, smul_apply, fourier_lineDerivOp_apply,
    fourier_polyGaussian1D_zero ht ξ, show ⟪ξ, (1 : ℝ)⟫ = ξ by simp, smul_eq_mul, smul_eq_mul] at hF
  apply mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) (Complex.ofReal_ne_zero.mpr ht.ne')))
  have hpow : (t : ℂ) * (t : ℂ) ^ (-(3 / 2 : ℂ)) = (t : ℂ) ^ (-(1 / 2 : ℂ)) := by
    conv_lhs => arg 1; rw [← Complex.cpow_one (t : ℂ)]
    rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]; congr 1; ring
  rw [← hF, show (-(2 * (π : ℂ) * (t : ℂ))) *
      ((-Complex.I) * (t : ℂ) ^ (-(3 / 2 : ℂ)) * (ξ : ℂ) *
        Complex.exp (-((π / t : ℝ) : ℂ) * (ξ ^ 2 : ℝ))) =
    (2 * (π : ℂ) * Complex.I * (ξ : ℂ)) * ((t : ℂ) * (t : ℂ) ^ (-(3 / 2 : ℂ))) *
      Complex.exp (-((π / t : ℝ) : ℂ) * (ξ ^ 2 : ℝ)) by ring, hpow]; ring

private lemma fourier_polyGaussian1D_parity (σ : Fin 2) {t : ℝ} (ht : 0 < t) (ξ : ℝ) :
    𝓕 (polyGaussian1D σ ht) ξ =
      (-Complex.I) ^ (σ : ℕ) * (t : ℂ) ^ (-(((σ : ℕ) : ℂ) + 1 / 2)) * (ξ : ℂ) ^ (σ : ℕ) *
        Complex.exp (-((π / t : ℝ) : ℂ) * (ξ ^ 2 : ℝ)) := by
  fin_cases σ
  · simp [fourier_polyGaussian1D_zero ht ξ]
  · simp only [pow_one, Nat.cast_one]
    rw [fourier_polyGaussian1D_one ht ξ, show (1 : ℂ) + 1 / 2 = 3 / 2 by norm_num]

private lemma integrable_gamma_real_scaled {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (r - 1) * Real.exp (-(c * t))) (Ioi (0 : ℝ)) volume ∧
      ∫ t in Ioi (0 : ℝ), t ^ (r - 1) * Real.exp (-(c * t)) = c ^ (-r) * Real.Gamma r := by
  have hcomp := (integrableOn_Ioi_comp_mul_left_iff
    (f := fun v : ℝ ↦ Real.exp (-v) * v ^ (r - 1)) 0 hc).mpr
    (by simpa using Real.GammaIntegral_convergent hr)
  have hcongr (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      c ^ (-(r - 1)) * (Real.exp (-(c * t)) * (c * t) ^ (r - 1)) =
        t ^ (r - 1) * Real.exp (-(c * t)) := by
    have ht0 : 0 < t := ht; rw [Real.mul_rpow hc.le ht0.le]
    have hcan : c ^ (-(r - 1)) * c ^ (r - 1) = 1 := by
      rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
    calc c ^ (-(r - 1)) * (Real.exp (-(c * t)) * (c ^ (r - 1) * t ^ (r - 1)))
        = (c ^ (-(r - 1)) * c ^ (r - 1)) * (t ^ (r - 1) * Real.exp (-(c * t))) := by ring
      _ = _ := by rw [hcan, one_mul]
  refine ⟨IntegrableOn.congr_fun (hcomp.const_mul (c ^ (-(r - 1)))) hcongr measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi (fun v : ℝ ↦ Real.exp (-v) * v ^ (r - 1)) 0 hc,
    mul_zero, smul_eq_mul, ← Real.Gamma_eq_integral hr, ← mul_assoc, ← Real.rpow_neg_one,
    ← Real.rpow_add hc, show -(r - 1) + -1 = -r by ring]

private lemma integrable_gamma_real_inv_scaled {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-r - 1) * Real.exp (-(c / t))) (Ioi (0 : ℝ)) volume ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-r - 1) * Real.exp (-(c / t)) = c ^ (-r) * Real.Gamma r := by
  have hsub_eq (w : ℝ) (hw : w ∈ Ioi (0 : ℝ)) :
      (|(-1 : ℝ) * w ^ (-1 - 1 : ℝ)|) •
        ((w ^ (-1 : ℝ)) ^ (-r - 1) * Real.exp (-(c / w ^ (-1 : ℝ)))) =
        w ^ (r - 1) * Real.exp (-(c * w)) := by
    have hw0 : 0 < w := hw
    rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_pos (Real.rpow_pos_of_pos hw0 _), smul_eq_mul,
      ← Real.rpow_mul hw0.le, show (-1 : ℝ) * (-r - 1) = r + 1 by ring, ← mul_assoc,
      ← Real.rpow_add hw0, show (-1 - 1 : ℝ) + (r + 1) = r - 1 by ring, Real.rpow_neg_one,
      div_inv_eq_mul]
  have hbase := integrable_gamma_real_scaled hr hc
  refine ⟨?_, ?_⟩
  · rw [← show (fun w : ℝ ↦ w ^ (-1 : ℝ)) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) by
      ext t; simp only [mem_image, mem_Ioi]; exact ⟨fun ⟨w, hw, e⟩ ↦ e ▸ Real.rpow_pos_of_pos hw _,
        fun ht ↦ ⟨t⁻¹, inv_pos.mpr ht, by rw [Real.rpow_neg_one, inv_inv]⟩⟩]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun w hw ↦ (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hw).ne')).hasDerivWithinAt)
      ((Real.rpow_left_injOn (by norm_num : (-1 : ℝ) ≠ 0)).mono
        (fun w hw ↦ le_of_lt (mem_Ioi.mp hw))) _).mpr
      (hbase.1.congr_fun (fun w hw ↦ (hsub_eq w hw).symm) measurableSet_Ioi)
  · rw [← integral_comp_rpow_Ioi
      (fun t : ℝ ↦ t ^ (-r - 1) * Real.exp (-(c / t))) (p := (-1 : ℝ)) (by norm_num), ← hbase.2]
    exact setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
      have hw0 : 0 < w := hw; have h1 := hsub_eq w hw
      rwa [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hw0 _)] at h1

private lemma gamma_integral_scaled {a : ℂ} (ha : 0 < a.re) {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-((c * t : ℝ) : ℂ)) =
      (c : ℂ) ^ (-a) * Complex.Gamma a := by
  have hscale := integral_comp_mul_left_Ioi
    (fun v : ℝ ↦ (Real.exp (-v) : ℂ) * (v : ℂ) ^ (a - 1)) 0 hc
  rw [mul_zero, ← Complex.GammaIntegral, ← Complex.Gamma_eq_integral ha,
    Complex.real_smul] at hscale
  have hpull : (∫ t in Ioi (0 : ℝ), (Real.exp (-(c * t)) : ℂ) * ((c * t : ℝ) : ℂ) ^ (a - 1)) =
      (c : ℂ) ^ (a - 1) *
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-((c * t : ℝ) : ℂ)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hc.le,
      Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]; ring
  rw [hpull] at hscale
  have hcne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  apply mul_left_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hcne) : (c : ℂ) ^ (a - 1) ≠ 0)
  rw [hscale, ← mul_assoc]; congr 1
  rw [← Complex.cpow_add _ _ hcne, show a - 1 + -a = (-1 : ℂ) by ring,
    Complex.cpow_neg_one, Complex.ofReal_inv]

private lemma gamma_integral_inv_scaled {b : ℂ} (hb : 0 < b.re) {c : ℝ} (hc : 0 < c) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-b - 1) * Complex.exp (-((c / t : ℝ) : ℂ)) =
      (c : ℂ) ^ (-b) * Complex.Gamma b := by
  rw [(integral_comp_rpow_Ioi
    (fun t : ℝ ↦ (t : ℂ) ^ (-b - 1) * Complex.exp (-((c / t : ℝ) : ℂ)))
    (p := (-1 : ℝ)) (by norm_num)).symm, ← gamma_integral_scaled hb hc]
  refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
  have hw0 : 0 < w := hw; have hw_ne : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw0.ne'
  rw [abs_neg, abs_one, one_mul, Complex.real_smul, Real.rpow_neg_one, div_inv_eq_mul,
    show ((w ^ (-1 - 1 : ℝ) : ℝ) : ℂ) = (w : ℂ) ^ (-2 : ℂ) by
      rw [show (-1 - 1 : ℝ) = (-2 : ℝ) by norm_num, Complex.ofReal_cpow hw0.le]; norm_num,
    show ((w⁻¹ : ℝ) : ℂ) ^ (-b - 1) = (w : ℂ) ^ (b + 1) by
      rw [Complex.ofReal_inv, Complex.cpow_def_of_ne_zero (inv_ne_zero hw_ne),
        Complex.cpow_def_of_ne_zero hw_ne, ← Complex.ofReal_inv,
        ← Complex.ofReal_log (inv_nonneg.mpr hw0.le), Real.log_inv, Complex.ofReal_neg,
        Complex.ofReal_log hw0.le]; congr 1; ring,
    ← mul_assoc, ← Complex.cpow_add _ _ hw_ne, show (-2 : ℂ) + (b + 1) = b - 1 by ring]

private lemma integral_mellin_weighted1D (g : 𝓢(ℝ, ℂ)) (σ : Fin 2) (τ : ℝ) :
    let m : ℕ := σ
    Integrable (fun x : ℝ ↦
        g x * (x : ℂ) ^ m * ((|x| : ℝ) : ℂ) ^ (-(((m : ℂ) + 1 / 2) + Complex.I * (τ : ℂ))))
        volume ∧
      ∫ x : ℝ, g x * (x : ℂ) ^ m *
          ((|x| : ℝ) : ℂ) ^ (-(((m : ℂ) + 1 / 2) + Complex.I * (τ : ℂ))) =
        2 * mellinMode1D g σ τ := by
  intro m
  have hint : Integrable (fun x : ℝ ↦
      g x * (x : ℂ) ^ m * ((|x| : ℝ) : ℂ) ^ (-(((m : ℂ) + 1 / 2) + Complex.I * (τ : ℂ))))
      volume := by
    refine (integrable_rpow_neg_half_abs_mul_real g).mono'
      (((g.continuous.measurable.mul (Complex.continuous_ofReal.measurable.pow_const m)).mul
        ((Complex.continuous_ofReal.comp continuous_abs).measurable.pow_const
          _))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x = 0
    · subst hx
      have hne : -(((m : ℂ) + 1 / 2) + Complex.I * (τ : ℂ)) ≠ 0 := by
        intro h0; have hre := congrArg Complex.re h0; simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [abs_zero, Complex.ofReal_zero, Complex.zero_cpow hne]; simp
    · have habs : 0 < |x| := abs_pos.mpr hx
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos habs,
        show (-(((m : ℂ) + 1 / 2) + Complex.I * (τ : ℂ))).re = -((m : ℝ) + 1 / 2) by simp,
        show -((m : ℝ) + 1 / 2) = (-(m : ℝ)) + (-1 / 2 : ℝ) by ring,
        Real.rpow_add habs, Real.rpow_neg habs.le, Real.rpow_natCast]
      have hcancel : |x| ^ m * (|x| ^ m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero m habs.ne')
      calc ‖g x‖ * |x| ^ m * ((|x| ^ m)⁻¹ * |x| ^ (-1 / 2 : ℝ))
          = (|x| ^ m * (|x| ^ m)⁻¹) * (|x| ^ (-1 / 2 : ℝ) * ‖g x‖) := by ring
        _ ≤ |x| ^ (-1 / 2 : ℝ) * ‖g x‖ := by rw [hcancel, one_mul]
  refine ⟨hint, ?_⟩
  rw [integral_real_eq_Ioi_add_neg hint, ← integral_comp_exp, mellinMode1D_apply,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hexp : 0 < Real.exp u := Real.exp_pos u
  have hexp_ne : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hexp.ne'
  rw [Complex.real_smul, abs_of_pos hexp, abs_neg, abs_of_pos hexp, Complex.ofReal_neg,
    neg_pow (Real.exp u : ℂ) m, logLift1D_apply]
  have hpow1 : (Real.exp u : ℂ) * ((Real.exp u : ℂ) ^ m *
      (Real.exp u : ℂ) ^ (-(((m : ℂ) + 1 / 2) + Complex.I * (τ : ℂ)))) =
      (Real.exp (u / 2) : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) := by
    conv_lhs => arg 1; rw [← Complex.cpow_one (Real.exp u : ℂ)]
    rw [← Complex.cpow_natCast (Real.exp u : ℂ) m, ← Complex.cpow_add _ _ hexp_ne,
      ← Complex.cpow_add _ _ hexp_ne,
      show (1 : ℂ) + ((m : ℂ) + -(((m : ℂ) + 1 / 2) + Complex.I * (τ : ℂ))) =
        (1 / 2 : ℂ) - Complex.I * (τ : ℂ) by ring,
      Complex.cpow_def_of_ne_zero hexp_ne, ← Complex.ofReal_log hexp.le, Real.log_exp,
      sub_eq_add_neg, mul_add, Complex.exp_add]
    congr 1
    · rw [show (u : ℂ) * (1 / 2) = ((u / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    · congr 1; ring
  have hm_eq : (m : ℕ) = (σ : ℕ) := rfl; rw [hm_eq]
  calc (Real.exp u : ℂ) * (g (Real.exp u) * (Real.exp u : ℂ) ^ (σ : ℕ) *
          (Real.exp u : ℂ) ^ (-((((σ : ℕ) : ℂ) + 1 / 2) + Complex.I * (τ : ℂ))) +
        g (-Real.exp u) * ((-1 : ℂ) ^ (σ : ℕ) * (Real.exp u : ℂ) ^ (σ : ℕ)) *
          (Real.exp u : ℂ) ^ (-((((σ : ℕ) : ℂ) + 1 / 2) + Complex.I * (τ : ℂ))))
      = ((Real.exp u : ℂ) * ((Real.exp u : ℂ) ^ (σ : ℕ) *
          (Real.exp u : ℂ) ^ (-((((σ : ℕ) : ℂ) + 1 / 2) + Complex.I * (τ : ℂ))))) *
          (g (Real.exp u) + (-1 : ℂ) ^ (σ : ℕ) * g (-Real.exp u)) := by ring
    _ = ((Real.exp (u / 2) : ℂ) * Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ))) *
          (g (Real.exp u) + (-1 : ℂ) ^ (σ : ℕ) * g (-Real.exp u)) := by rw [hpow1]
    _ = 2 * (Complex.exp (-Complex.I * (τ : ℂ) * (u : ℂ)) * ((Real.exp (u / 2) : ℂ) *
          ((g (Real.exp u) + (-1 : ℂ) ^ (σ : ℕ) * g (-Real.exp u)) / 2))) := by ring

private lemma rpow_pi_sq_cancel1D {m : ℕ} {r : ℝ} (hr : r = (2 * (m : ℝ) + 1) / 4)
    {x : ℝ} (hx : x ≠ 0) :
    |x| ^ m * (π * x ^ 2) ^ (-r) = π ^ (-r) * |x| ^ (-1 / 2 : ℝ) := by
  have habs : 0 < |x| := abs_pos.mpr hx
  rw [← sq_abs x, Real.mul_rpow Real.pi_pos.le (sq_nonneg |x|),
    show (|x| ^ 2) ^ (-r) = |x| ^ (2 * (-r)) by
      rw [← Real.rpow_natCast |x| 2, ← Real.rpow_mul habs.le]; norm_num,
    show 2 * (-r) = -(m : ℝ) + (-1 / 2 : ℝ) by rw [hr]; ring,
    Real.rpow_add habs, Real.rpow_neg habs.le, Real.rpow_natCast]
  have hcan : |x| ^ m * (|x| ^ m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero m habs.ne')
  calc |x| ^ m * (π ^ (-r) * ((|x| ^ m)⁻¹ * |x| ^ (-1 / 2 : ℝ)))
      = (|x| ^ m * (|x| ^ m)⁻¹) * (π ^ (-r) * |x| ^ (-1 / 2 : ℝ)) := by ring
    _ = π ^ (-r) * |x| ^ (-1 / 2 : ℝ) := by rw [hcan, one_mul]

private lemma integrable_subord1D_prod (g : 𝓢(ℝ, ℂ)) (m : ℕ) {r : ℝ}
    (hr : r = (2 * (m : ℝ) + 1) / 4) (K : ℝ → ℝ → ℂ) (R : ℝ → ℝ → ℝ)
    (hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2 * K p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume))
    (hmeas_t : ∀ x : ℝ, x ≠ 0 →
      AEStronglyMeasurable (fun t : ℝ ↦ g x * K t x) (volume.restrict (Ioi (0 : ℝ))))
    (hR : ∀ c : ℝ, 0 < c → IntegrableOn (R c) (Ioi (0 : ℝ)) volume ∧
      ∫ t in Ioi (0 : ℝ), R c t = c ^ (-r) * Real.Gamma r)
    (hnorm : ∀ x : ℝ, x ≠ 0 → ∀ t : ℝ, 0 < t →
      ‖g x * K t x‖ = (‖g x‖ * |x| ^ m) * R (π * x ^ 2) t) :
    Integrable (fun p : ℝ × ℝ ↦ g p.2 * K p.1 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  rw [integrable_prod_iff' hmeas]
  have hzero : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  refine ⟨?_, ?_⟩
  · filter_upwards [hzero] with x hx
    refine ((hR _ (mul_pos Real.pi_pos (sq_pos_of_ne_zero hx))).1.const_mul
      (‖g x‖ * |x| ^ m)).mono' (hmeas_t x hx) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; rw [hnorm x hx t ht]
  · refine ((integrable_rpow_neg_half_abs_mul_real g).const_mul (π ^ (-r) * Real.Gamma r)).congr ?_
    filter_upwards [hzero] with x hx
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ hnorm x hx t ht),
      integral_const_mul, (hR _ (mul_pos Real.pi_pos (sq_pos_of_ne_zero hx))).2,
      show ‖g x‖ * |x| ^ m * ((π * x ^ 2) ^ (-r) * Real.Gamma r) =
        ‖g x‖ * (|x| ^ m * (π * x ^ 2) ^ (-r)) * Real.Gamma r by ring,
      rpow_pi_sq_cancel1D hr hx]; ring

private lemma integrable_subord1D_lhs (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) {a : ℂ}
    (ha_re : a.re = (2 * ((σ : ℕ) : ℝ) + 1) / 4) :
    Integrable (fun p : ℝ × ℝ ↦
      f p.2 * ((p.1 : ℂ) ^ (a - 1) * (p.2 : ℂ) ^ (σ : ℕ) *
        Complex.exp (-((π * p.1 * p.2 ^ 2 : ℝ) : ℂ))))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  refine integrable_subord1D_prod f (σ : ℕ) ha_re
    (fun t x ↦ (t : ℂ) ^ (a - 1) * (x : ℂ) ^ (σ : ℕ) * Complex.exp (-((π * t * x ^ 2 : ℝ) : ℂ)))
    (fun c t ↦ t ^ (a.re - 1) * Real.exp (-(c * t)))
    (((f.continuous.comp continuous_snd).measurable.mul
      ((((Complex.continuous_ofReal.comp continuous_fst).measurable.pow_const _).mul
        ((Complex.continuous_ofReal.comp continuous_snd).measurable.pow_const (σ : ℕ))).mul
        (by fun_prop))).aestronglyMeasurable)
    (fun x _ ↦ (measurable_const.mul (((Complex.continuous_ofReal.measurable.pow_const _).mul
      measurable_const).mul (by fun_prop))).aestronglyMeasurable)
    (fun c hc ↦ integrable_gamma_real_scaled (by rw [ha_re]; positivity) hc)
    (fun x _ t ht ↦ ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re,
    Complex.norm_exp, Complex.neg_re, Complex.ofReal_re,
    show π * t * x ^ 2 = π * x ^ 2 * t by ring]; ring

private lemma integrable_subord1D_rhs (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) {b : ℂ}
    (hb_re : b.re = (2 * ((σ : ℕ) : ℝ) + 1) / 4) :
    Integrable (fun p : ℝ × ℝ ↦
      𝓕 f p.2 * (Complex.I ^ (σ : ℕ) * (p.1 : ℂ) ^ (-b - 1) * (p.2 : ℂ) ^ (σ : ℕ) *
        Complex.exp (-((π * p.2 ^ 2 / p.1 : ℝ) : ℂ))))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  refine integrable_subord1D_prod (𝓕 f) (σ : ℕ) hb_re
    (fun t ξ ↦ Complex.I ^ (σ : ℕ) * (t : ℂ) ^ (-b - 1) * (ξ : ℂ) ^ (σ : ℕ) *
      Complex.exp (-((π * ξ ^ 2 / t : ℝ) : ℂ)))
    (fun c t ↦ t ^ (-b.re - 1) * Real.exp (-(c / t)))
    ((((𝓕 f).continuous.comp continuous_snd).measurable.mul
      (((measurable_const.mul
        ((Complex.continuous_ofReal.comp continuous_fst).measurable.pow_const _)).mul
        ((Complex.continuous_ofReal.comp continuous_snd).measurable.pow_const (σ : ℕ))).mul
        (Complex.continuous_exp.measurable.comp (Complex.continuous_ofReal.measurable.comp
          ((measurable_const.mul (continuous_snd.pow 2).measurable).div
            measurable_fst)).neg))).aestronglyMeasurable)
    (fun ξ _ ↦ (measurable_const.mul (((measurable_const.mul
      (Complex.continuous_ofReal.measurable.pow_const _)).mul measurable_const).mul
      (Complex.continuous_exp.measurable.comp (Complex.continuous_ofReal.measurable.comp
        (measurable_const.div measurable_id)).neg))).aestronglyMeasurable)
    (fun c hc ↦ integrable_gamma_real_inv_scaled (by rw [hb_re]; positivity) hc)
    (fun ξ _ t ht ↦ ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
    norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht,
    Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.norm_exp, Complex.neg_re,
    Complex.ofReal_re]; ring

/-- Unitary Mellin–Fourier intertwining phase `Θ_σ(τ)` for 1D parity `σ : Fin 2` and `τ : ℝ`:
`Θ_σ(τ) = (-i)^σ π^{-i τ} Γ((2σ + 1) / 4 + i τ / 2) / Γ((2σ + 1) / 4 - i τ / 2)`. -/
def becknerPhase1D (σ : Fin 2) (τ : ℝ) : ℂ :=
  (-Complex.I) ^ (σ : ℕ) * (π : ℂ) ^ (-Complex.I * (τ : ℂ)) *
    Complex.Gamma (((2 * ((σ : ℕ) : ℂ) + 1) / 4) + Complex.I * (τ : ℂ) / 2) /
    Complex.Gamma (((2 * ((σ : ℕ) : ℂ) + 1) / 4) - Complex.I * (τ : ℂ) / 2)

theorem becknerPhase1D_def (σ : Fin 2) :
    becknerPhase1D σ = fun τ : ℝ ↦
      (-Complex.I) ^ (σ : ℕ) * (π : ℂ) ^ (-Complex.I * (τ : ℂ)) *
        Complex.Gamma (((2 * ((σ : ℕ) : ℂ) + 1) / 4) + Complex.I * (τ : ℂ) / 2) /
        Complex.Gamma (((2 * ((σ : ℕ) : ℂ) + 1) / 4) - Complex.I * (τ : ℂ) / 2) := by
  funext τ; rw [becknerPhase1D]

@[simp, grind =] theorem becknerPhase1D_apply (σ : Fin 2) (τ : ℝ) :
    becknerPhase1D σ τ =
      (-Complex.I) ^ (σ : ℕ) * (π : ℂ) ^ (-Complex.I * (τ : ℂ)) *
        Complex.Gamma (((2 * ((σ : ℕ) : ℂ) + 1) / 4) + Complex.I * (τ : ℂ) / 2) /
        Complex.Gamma (((2 * ((σ : ℕ) : ℂ) + 1) / 4) - Complex.I * (τ : ℂ) / 2) := by
  rw [becknerPhase1D]

/-- Closed-form even (`σ = 0`) Mellin–Fourier phase factor. -/
theorem becknerPhase1D_zero (τ : ℝ) :
    becknerPhase1D 0 τ = (π : ℂ) ^ (-Complex.I * (τ : ℂ)) *
      Complex.Gamma ((1 / 4 : ℂ) + Complex.I * (τ : ℂ) / 2) /
      Complex.Gamma ((1 / 4 : ℂ) - Complex.I * (τ : ℂ) / 2) := by simp [becknerPhase1D]

/-- Closed-form odd (`σ = 1`) Mellin–Fourier phase factor. -/
theorem becknerPhase1D_one (τ : ℝ) :
    becknerPhase1D 1 τ = -Complex.I * (π : ℂ) ^ (-Complex.I * (τ : ℂ)) *
      Complex.Gamma ((3 / 4 : ℂ) + Complex.I * (τ : ℂ) / 2) /
      Complex.Gamma ((3 / 4 : ℂ) - Complex.I * (τ : ℂ) / 2) := by
  simp only [becknerPhase1D, Fin.val_one, pow_one, Nat.cast_one]; norm_num

/-- One-dimensional Mellin–Fourier intertwining identity:
`mellinMode1D (𝓕 f) σ (-τ) = becknerPhase1D σ τ * mellinMode1D f σ τ`. -/
theorem mellinMode1D_fourier_neg (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) (τ : ℝ) :
    mellinMode1D (𝓕 f) σ (-τ) = becknerPhase1D σ τ * mellinMode1D f σ τ := by
  let m : ℕ := σ
  let a : ℂ := ((2 * (m : ℂ) + 1) / 4) + Complex.I * (τ : ℂ) / 2
  let b : ℂ := ((2 * (m : ℂ) + 1) / 4) - Complex.I * (τ : ℂ) / 2
  have ha_re : a.re = (2 * (m : ℝ) + 1) / 4 := by simp [a]
  have hb_re : b.re = (2 * (m : ℝ) + 1) / 4 := by simp [b]
  have ha_pos : 0 < a.re := by rw [ha_re]; positivity
  have hb_pos : 0 < b.re := by rw [hb_re]; positivity
  let HL : ℝ → ℝ → ℂ := fun t x ↦
    f x * ((t : ℂ) ^ (a - 1) * (x : ℂ) ^ m * Complex.exp (-((π * t * x ^ 2 : ℝ) : ℂ)))
  let HR : ℝ → ℝ → ℂ := fun t ξ ↦
    𝓕 f ξ * (Complex.I ^ m * (t : ℂ) ^ (-b - 1) * (ξ : ℂ) ^ m *
      Complex.exp (-((π * ξ ^ 2 / t : ℝ) : ℂ)))
  have hparseval_t {t : ℝ} (ht : 0 < t) : (∫ x : ℝ, HL t x) = ∫ ξ : ℝ, HR t ξ := by
    have hL : (∫ x : ℝ, HL t x) =
        (t : ℂ) ^ (a - 1) * ∫ x : ℝ, inner ℂ (polyGaussian1D m ht x) (f x) := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [HL]
      rw [RCLike.inner_apply', polyGaussian1D_apply, map_mul, map_pow, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal,
        show Complex.exp (-((π * t * x ^ 2 : ℝ) : ℂ)) =
          Complex.exp (-((π * t : ℝ) : ℂ) * (x ^ 2 : ℝ)) by congr 1; push_cast; ring]; ring
    have hR : (∫ ξ : ℝ, HR t ξ) =
        (t : ℂ) ^ (a - 1) * ∫ ξ : ℝ, inner ℂ (𝓕 (polyGaussian1D m ht) ξ) (𝓕 f ξ) := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only [HR]
      rw [RCLike.inner_apply', fourier_polyGaussian1D_parity σ ht ξ, map_mul, map_mul, map_mul,
        map_pow, map_neg, Complex.conj_I, neg_neg, map_pow, Complex.conj_ofReal,
        ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal]
      have hconj_t : starRingEnd ℂ ((t : ℂ) ^ (-(((σ : ℕ) : ℂ) + 1 / 2))) =
          (t : ℂ) ^ (-(((σ : ℕ) : ℂ) + 1 / 2)) := by
        rw [show -(((σ : ℕ) : ℂ) + 1 / 2) = ((-(((σ : ℕ) : ℝ) + 1 / 2) : ℝ) : ℂ) by
          push_cast; ring, ← Complex.ofReal_cpow ht.le, Complex.conj_ofReal]
      have hpow_t : (t : ℂ) ^ (a - 1) * (t : ℂ) ^ (-(((σ : ℕ) : ℂ) + 1 / 2)) =
          (t : ℂ) ^ (-b - 1) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne')]
        congr 1; dsimp [a, b, m]; ring
      rw [hconj_t, show Complex.exp (-((π * ξ ^ 2 / t : ℝ) : ℂ)) =
        Complex.exp (-((π / t : ℝ) : ℂ) * (ξ ^ 2 : ℝ)) by congr 1; push_cast; ring, ← hpow_t]
      have hm_eq : m = (σ : ℕ) := rfl; rw [hm_eq]; ring
    rw [hL, hR, SchwartzMap.integral_inner_fourier_fourier (polyGaussian1D m ht) f]
  have hEq : (∫ x : ℝ, ∫ t in Ioi (0 : ℝ), HL t x) = ∫ ξ : ℝ, ∫ t in Ioi (0 : ℝ), HR t ξ := by
    rw [← integral_integral_swap (f := HL) (integrable_subord1D_lhs f σ ha_re),
      ← integral_integral_swap (f := HR) (integrable_subord1D_rhs f σ hb_re)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hparseval_t ht
  have hzero : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  have hsq_cpow (r : ℝ) (hr : 0 < r) (z : ℂ) : ((r ^ 2 : ℝ) : ℂ) ^ z = (r : ℂ) ^ (2 * z) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos hr 2).ne'),
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
      ← Complex.ofReal_log (sq_nonneg r), Real.log_pow, ← Complex.ofReal_log hr.le]
    congr 1; push_cast; ring
  have hLHS_eval : (∫ x : ℝ, ∫ t in Ioi (0 : ℝ), HL t x) =
      ((π : ℂ) ^ (-a) * Complex.Gamma a) * (2 * mellinMode1D f σ τ) := by
    rw [← (integral_mellin_weighted1D f σ τ).2, ← integral_const_mul]
    refine integral_congr_ae ?_; filter_upwards [hzero] with x hx
    rw [show (∫ t in Ioi (0 : ℝ), HL t x) = (f x * (x : ℂ) ^ m) *
          ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1) * Complex.exp (-((π * x ^ 2 * t : ℝ) : ℂ)) by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        dsimp only [HL]; rw [show π * t * x ^ 2 = π * x ^ 2 * t by ring]; ring,
      gamma_integral_scaled ha_pos (mul_pos Real.pi_pos (sq_pos_of_ne_zero hx)),
      ← sq_abs x, Complex.ofReal_mul, Complex.ofReal_mul_cpow Real.pi_pos.le,
      hsq_cpow |x| (abs_pos.mpr hx) (-a),
      show (2 : ℂ) * (-a) = -(((m : ℂ) + 1 / 2) + Complex.I * (τ : ℂ)) by dsimp [a]; ring]; ring
  have hRHS_eval : (∫ ξ : ℝ, ∫ t in Ioi (0 : ℝ), HR t ξ) =
      (Complex.I ^ m * (π : ℂ) ^ (-b) * Complex.Gamma b) * (2 * mellinMode1D (𝓕 f) σ (-τ)) := by
    rw [← (integral_mellin_weighted1D (𝓕 f) σ (-τ)).2, ← integral_const_mul]
    refine integral_congr_ae ?_; filter_upwards [hzero] with ξ hξ
    rw [show (∫ t in Ioi (0 : ℝ), HR t ξ) = (Complex.I ^ m * 𝓕 f ξ * (ξ : ℂ) ^ m) *
          ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-b - 1) * Complex.exp (-((π * ξ ^ 2 / t : ℝ) : ℂ)) by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp only [HR]; ring,
      gamma_integral_inv_scaled hb_pos (mul_pos Real.pi_pos (sq_pos_of_ne_zero hξ)),
      ← sq_abs ξ, Complex.ofReal_mul, Complex.ofReal_mul_cpow Real.pi_pos.le,
      hsq_cpow |ξ| (abs_pos.mpr hξ) (-b),
      show (2 : ℂ) * (-b) = -(((m : ℂ) + 1 / 2) + Complex.I * ((-τ : ℝ) : ℂ)) by
        dsimp [b]; push_cast; ring]; ring
  rw [hLHS_eval, hRHS_eval] at hEq
  have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hGb : Complex.Gamma b ≠ 0 := Complex.Gamma_ne_zero (Complex.nonpole_of_re_pos hb_pos)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero m Complex.I_ne_zero)
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hpiC))) hGb) two_ne_zero)
  rw [show (Complex.I ^ m * (π : ℂ) ^ (-b) * Complex.Gamma b * 2) *
      mellinMode1D (𝓕 f) σ (-τ) = (Complex.I ^ m * (π : ℂ) ^ (-b) * Complex.Gamma b) *
        (2 * mellinMode1D (𝓕 f) σ (-τ)) by ring, ← hEq]
  calc ((π : ℂ) ^ (-a) * Complex.Gamma a) * (2 * mellinMode1D f σ τ)
      = ((Complex.I ^ m * (-Complex.I) ^ m) *
          ((π : ℂ) ^ (-b) * (π : ℂ) ^ (-Complex.I * (τ : ℂ))) *
          (Complex.Gamma a / Complex.Gamma b * Complex.Gamma b)) *
          (2 * mellinMode1D f σ τ) := by
        rw [← mul_pow, show Complex.I * (-Complex.I) = 1 by simp [mul_neg, Complex.I_mul_I],
          one_pow, one_mul, ← Complex.cpow_add _ _ hpiC, show -b + -Complex.I * (τ : ℂ) = -a by
            dsimp [a, b]; ring, div_mul_cancel₀ _ hGb]
    _ = (Complex.I ^ m * (π : ℂ) ^ (-b) * Complex.Gamma b * 2) *
          (((-Complex.I) ^ m * (π : ℂ) ^ (-Complex.I * (τ : ℂ)) *
            Complex.Gamma a / Complex.Gamma b) * mellinMode1D f σ τ) := by ring
    _ = _ := rfl

private lemma norm_becknerPhase1D (σ : Fin 2) (τ : ℝ) : ‖becknerPhase1D σ τ‖ = 1 := by
  let a : ℂ := ((2 * ((σ : ℕ) : ℂ) + 1) / 4) + Complex.I * (τ : ℂ) / 2
  have ha_pos : 0 < a.re := by
    have h : a.re = (2 * ((σ : ℕ) : ℝ) + 1) / 4 := by simp [a]
    rw [h]; positivity
  have hconj : ((2 * ((σ : ℕ) : ℂ) + 1) / 4) - Complex.I * (τ : ℂ) / 2 = star a := by
    simp only [a, RCLike.star_def, map_add, map_div₀, map_mul, map_one, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]; ring
  rw [becknerPhase1D, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow,
    one_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    show (-Complex.I * (τ : ℂ)).re = 0 by simp, Real.rpow_zero, one_mul, hconj,
    RCLike.star_def, Complex.Gamma_conj, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero (Complex.nonpole_of_re_pos ha_pos)))]

private lemma hasDerivAt_becknerPhase1D (σ : Fin 2) (τ : ℝ) :
    HasDerivAt (becknerPhase1D σ)
      (Complex.I * (((Complex.digamma (((2 * ((σ : ℕ) : ℂ) + 1) / 4) +
          Complex.I * (τ : ℂ) / 2)).re - Real.log π : ℝ) : ℂ) * becknerPhase1D σ τ) τ := by
  let a : ℝ → ℂ := fun t ↦ ((2 * ((σ : ℕ) : ℂ) + 1) / 4) + Complex.I * (t : ℂ) / 2
  let b : ℝ → ℂ := fun t ↦ ((2 * ((σ : ℕ) : ℂ) + 1) / 4) - Complex.I * (t : ℂ) / 2
  have ha_pos : 0 < (a τ).re := by
    have h : (a τ).re = (2 * ((σ : ℕ) : ℝ) + 1) / 4 := by simp [a]
    rw [h]; positivity
  have hb_pos : 0 < (b τ).re := by
    have h : (b τ).re = (2 * ((σ : ℕ) : ℝ) + 1) / 4 := by simp [b]
    rw [h]; positivity
  have hGa : HasDerivAt (fun t ↦ Complex.Gamma (a t))
      (Complex.digamma (a τ) * Complex.Gamma (a τ) * (Complex.I / 2)) τ := by
    refine ((Complex.differentiableAt_Gamma (a τ)
      (Complex.nonpole_of_re_pos ha_pos)).hasDerivAt.comp τ
      (by simpa [a] using (((Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul
        Complex.I).div_const (2 : ℂ)).const_add ((2 * ((σ : ℕ) : ℂ) + 1) / 4))).congr_deriv ?_
    rw [Complex.digamma_def, logDeriv_apply,
      div_mul_cancel₀ _ (Complex.Gamma_ne_zero (Complex.nonpole_of_re_pos ha_pos))]
  have hGb : HasDerivAt (fun t ↦ Complex.Gamma (b t))
      (Complex.digamma (b τ) * Complex.Gamma (b τ) * (-Complex.I / 2)) τ := by
    refine ((Complex.differentiableAt_Gamma (b τ)
      (Complex.nonpole_of_re_pos hb_pos)).hasDerivAt.comp τ
      (by simpa [b, neg_div] using (((Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul
        Complex.I).div_const (2 : ℂ)).const_sub ((2 * ((σ : ℕ) : ℂ) + 1) / 4))).congr_deriv ?_
    rw [Complex.digamma_def, logDeriv_apply,
      div_mul_cancel₀ _ (Complex.Gamma_ne_zero (Complex.nonpole_of_re_pos hb_pos))]; ring
  have hpi_d : HasDerivAt (fun t : ℝ ↦ (π : ℂ) ^ (-Complex.I * (t : ℂ)))
      ((-Complex.I * (Real.log π : ℂ)) * (π : ℂ) ^ (-Complex.I * (τ : ℂ))) τ := by
    have hfun : (fun t : ℝ ↦ (π : ℂ) ^ (-Complex.I * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp ((Real.log π : ℂ) * (-Complex.I * (t : ℂ))) := by
      ext t; rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
        ← Complex.ofReal_log Real.pi_pos.le]
    rw [hfun]
    exact (by simpa using ((Complex.ofRealCLM.hasDerivAt (x := τ)).const_mul
      (-Complex.I)).const_mul (Real.log π : ℂ) :
      HasDerivAt (fun t : ℝ ↦ (Real.log π : ℂ) * (-Complex.I * (t : ℂ)))
        ((Real.log π : ℂ) * (-Complex.I)) τ).cexp.congr_deriv (by rw [← congrFun hfun τ]; ring)
  have hGb_ne : Complex.Gamma (b τ) ≠ 0 := Complex.Gamma_ne_zero (Complex.nonpole_of_re_pos hb_pos)
  refine (((hpi_d.const_mul ((-Complex.I) ^ (σ : ℕ))).mul hGa).div hGb hGb_ne).congr_deriv ?_
  have hb_star : b τ = star (a τ) := by
    simp only [a, b, RCLike.star_def, map_add, map_div₀, map_mul, map_one, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]; ring
  have hpsi_sum : Complex.digamma (a τ) + Complex.digamma (b τ) =
      2 * ((Complex.digamma (a τ)).re : ℂ) := by
    rw [hb_star, Complex.digamma_conj_of_re_pos ha_pos, RCLike.star_def, Complex.add_conj]
    push_cast; ring
  have hpsi_eq : Complex.digamma (((2 * ((σ : ℕ) : ℂ) + 1) / 4) - Complex.I * (τ : ℂ) / 2) =
      2 * ((Complex.digamma (((2 * ((σ : ℕ) : ℂ) + 1) / 4) +
          Complex.I * (τ : ℂ) / 2)).re : ℂ) -
        Complex.digamma (((2 * ((σ : ℕ) : ℂ) + 1) / 4) + Complex.I * (τ : ℂ) / 2) := by
    linear_combination hpsi_sum
  simp only [Pi.mul_apply, becknerPhase1D, a, b]; rw [hpsi_eq]; push_cast; field_simp [hGb_ne]; ring

private lemma beckner_mode1D_le (f : 𝓢(ℝ, ℂ)) (σ : Fin 2) :
    ((Complex.digamma (1 / 4)).re - Real.log π) * (2 * π * ∫ u : ℝ, ‖logLift1D f σ u‖ ^ 2) ≤
      (2 * π * ∫ u : ℝ, u * ‖logLift1D f σ u‖ ^ 2) +
        (2 * π * ∫ u : ℝ, u * ‖logLift1D (𝓕 f) σ u‖ ^ 2) := by
  let H : ℝ → ℂ := mellinMode1D f σ
  let G : ℝ → ℂ := mellinMode1D (𝓕 f) σ
  let φ : ℝ → ℝ := fun τ ↦
    (Complex.digamma (((2 * ((σ : ℕ) : ℂ) + 1) / 4) + Complex.I * (τ : ℂ) / 2)).re - Real.log π
  have hpt (τ : ℝ) :
      (Complex.I * star (H τ) * deriv H τ).re + (Complex.I * star (G (-τ)) * deriv G (-τ)).re =
        φ τ * ‖H τ‖ ^ 2 := by
    have hH_d : HasDerivAt H (deriv H τ) τ :=
      (hasDerivAt_mellinMode1D f σ τ).differentiableAt.hasDerivAt
    have hG_d : HasDerivAt G (deriv G (-τ)) (-τ) :=
      (hasDerivAt_mellinMode1D (𝓕 f) σ (-τ)).differentiableAt.hasDerivAt
    have hG_neg : HasDerivAt (fun t : ℝ ↦ G (-t)) (-deriv G (-τ)) τ :=
      (hG_d.scomp τ (hasDerivAt_neg τ)).congr_deriv (by simp)
    rw [show (fun t : ℝ ↦ G (-t)) = fun t : ℝ ↦ becknerPhase1D σ t * H t from
      funext (mellinMode1D_fourier_neg f σ)] at hG_neg
    have huniq := hG_neg.unique ((hasDerivAt_becknerPhase1D σ τ).mul hH_d)
    have hΘ_sq : star (becknerPhase1D σ τ) * becknerPhase1D σ τ = 1 := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        norm_becknerPhase1D, one_pow, Complex.ofReal_one]
    have hH_sq : star (H τ) * H τ = ((‖H τ‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hC : Complex.I * star (H τ) * deriv H τ + Complex.I * star (G (-τ)) * deriv G (-τ) =
        ((φ τ * ‖H τ‖ ^ 2 : ℝ) : ℂ) := by
      rw [show G (-τ) = becknerPhase1D σ τ * H τ from mellinMode1D_fourier_neg f σ τ,
        star_mul', Complex.ofReal_mul]
      calc Complex.I * star (H τ) * deriv H τ +
            Complex.I * (star (becknerPhase1D σ τ) * star (H τ)) * deriv G (-τ)
          = Complex.I * star (H τ) * deriv H τ -
              Complex.I * (star (becknerPhase1D σ τ) * star (H τ)) * (-deriv G (-τ)) := by ring
        _ = Complex.I * star (H τ) * deriv H τ -
              Complex.I * (star (becknerPhase1D σ τ) * star (H τ)) *
                (Complex.I * (φ τ : ℂ) * becknerPhase1D σ τ * H τ +
                  becknerPhase1D σ τ * deriv H τ) := by rw [huniq]
        _ = (-(Complex.I * Complex.I)) * (φ τ : ℂ) *
              (star (becknerPhase1D σ τ) * becknerPhase1D σ τ) * (star (H τ) * H τ) +
              Complex.I * star (H τ) * deriv H τ *
                (1 - star (becknerPhase1D σ τ) * becknerPhase1D σ τ) := by ring
        _ = (φ τ : ℂ) * ((‖H τ‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.I_mul_I, neg_neg, one_mul, hΘ_sq, hH_sq]; ring
    have hre := congrArg Complex.re hC; rwa [Complex.add_re, Complex.ofReal_re] at hre
  have hH_log := plancherel_mellinMode1D_log f σ
  have hG_log := plancherel_mellinMode1D_log (𝓕 f) σ
  have hG_neg_int : Integrable
      (fun τ : ℝ ↦ (Complex.I * star (G (-τ)) * deriv G (-τ)).re) volume := hG_log.1.comp_neg
  have hH_sq := plancherel_mellinMode1D_norm_sq f σ
  have hint_le := integral_mono (hH_sq.1.const_mul ((Complex.digamma (1 / 4)).re - Real.log π))
    ((hH_log.1.add hG_neg_int).congr (ae_of_all _ hpt)) fun τ ↦ by
      refine mul_le_mul_of_nonneg_right (sub_le_sub_right ?_ _) (sq_nonneg _)
      rw [show ((2 * ((σ : ℕ) : ℂ) + 1) / 4) + Complex.I * (τ : ℂ) / 2 =
          ((((2 * ((σ : ℕ) : ℝ) + 1) / 4 : ℝ) : ℂ) + ((τ / 2 : ℝ) : ℂ) * Complex.I) by
        push_cast; ring]
      exact Complex.re_digamma_ge_re_digamma_one_fourth
        (by linarith [Nat.cast_nonneg (α := ℝ) (σ : ℕ)])
  rw [integral_const_mul, ← hH_sq.2] at hint_le
  rwa [show (∫ τ : ℝ, φ τ * ‖H τ‖ ^ 2) =
      (2 * π * ∫ u : ℝ, u * ‖logLift1D f σ u‖ ^ 2) +
        (2 * π * ∫ u : ℝ, u * ‖logLift1D (𝓕 f) σ u‖ ^ 2) by
    rw [← integral_congr_ae (ae_of_all _ hpt), integral_add hH_log.1 hG_neg_int,
      integral_neg_eq_self (fun τ : ℝ ↦ (Complex.I * star (G τ) * deriv G τ).re),
      ← hH_log.2, ← hG_log.2]] at hint_le

/-- Beckner's (1995) sharp one-dimensional logarithmic uncertainty principle (digamma form):
for every complex-valued Schwartz function `f` on `ℝ`,
`((Complex.digamma (1 / 4)).re - Real.log π) * ∫ ‖f‖² ≤ ∫ log |x| * ‖f x‖² + ∫ log |ξ| * ‖𝓕 f ξ‖²`.
-/
theorem beckner_logarithmic_uncertainty_real_digamma (f : 𝓢(ℝ, ℂ)) :
    ((Complex.digamma (1 / 4)).re - Real.log π) * (∫ x : ℝ, ‖f x‖ ^ 2) ≤
      (∫ x : ℝ, Real.log |x| * ‖f x‖ ^ 2) + (∫ ξ : ℝ, Real.log |ξ| * ‖𝓕 f ξ‖ ^ 2) := by
  have hsum := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun σ _ ↦ beckner_mode1D_le f σ) zero_le_two
  have hL : 2 * ∑ σ : Fin 2, (((Complex.digamma (1 / 4)).re - Real.log π) *
      (2 * π * ∫ u : ℝ, ‖logLift1D f σ u‖ ^ 2)) =
      2 * π * (((Complex.digamma (1 / 4)).re - Real.log π) * ∫ x : ℝ, ‖f x‖ ^ 2) := by
    rw [← integral_norm_sq_eq_sum_logLift1D f]; simp only [Fin.sum_univ_two]; ring
  have hR : 2 * ∑ σ : Fin 2, ((2 * π * ∫ u : ℝ, u * ‖logLift1D f σ u‖ ^ 2) +
      (2 * π * ∫ u : ℝ, u * ‖logLift1D (𝓕 f) σ u‖ ^ 2)) =
      2 * π * ((∫ x : ℝ, Real.log |x| * ‖f x‖ ^ 2) + (∫ ξ : ℝ, Real.log |ξ| * ‖𝓕 f ξ‖ ^ 2)) := by
    rw [← integral_log_abs_mul_norm_sq_eq_sum_logLift1D f,
      ← integral_log_abs_mul_norm_sq_eq_sum_logLift1D (𝓕 f)]
    simp only [Fin.sum_univ_two]; ring
  rw [hL, hR] at hsum; exact le_of_mul_le_mul_left hsum Real.two_pi_pos

/-- Beckner's (1995) sharp one-dimensional logarithmic uncertainty principle:
for every complex-valued Schwartz function `f` on `ℝ`,
`(deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) - Real.log π) * ∫ ‖f‖² ≤
  ∫ log |x| * ‖f x‖² + ∫ log |ξ| * ‖𝓕 f ξ‖²`. -/
theorem beckner_logarithmic_uncertainty_real (f : 𝓢(ℝ, ℂ)) :
    (deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) - Real.log π) * (∫ x : ℝ, ‖f x‖ ^ 2) ≤
      (∫ x : ℝ, Real.log |x| * ‖f x‖ ^ 2) + (∫ ξ : ℝ, Real.log |ξ| * ‖𝓕 f ξ‖ ^ 2) := by
  rw [Real.deriv_Gamma_div_Gamma_one_fourth]; exact beckner_logarithmic_uncertainty_real_digamma f

private lemma integral_norm_fourier_sq_real (f : 𝓢(ℝ, ℂ)) :
    ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  have hF (g : 𝓢(ℝ, ℂ)) : ‖g.toLp 2‖ ^ 2 = ∫ ξ : ℝ, ‖g ξ‖ ^ 2 := by
    rw [norm_toLp' two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat, ← Real.rpow_two,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]; norm_num
  rw [← hF (𝓕 f), ← hF f, norm_fourier_toL2_eq]

/-- Beckner's sharp one-dimensional logarithmic uncertainty principle in the unitary
angular-frequency normalization `F_ang(ξ) = (2π)^(-1/2) ∫ f(t) e^{-i t ξ} dt`. -/
theorem beckner_logarithmic_uncertainty_angular_real (f : 𝓢(ℝ, ℂ)) :
    let F_ang : ℝ → ℂ := fun ξ ↦ ((Real.sqrt (2 * π))⁻¹ : ℂ) * 𝓕 f (ξ / (2 * π))
    (deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) + Real.log 2) * (∫ t : ℝ, ‖f t‖ ^ 2) ≤
      (∫ t : ℝ, Real.log |t| * ‖f t‖ ^ 2) + (∫ ξ : ℝ, Real.log |ξ| * ‖F_ang ξ‖ ^ 2) := by
  intro F_ang
  have h2pi_ne : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hscale := Measure.integral_comp_mul_left (fun ξ : ℝ ↦ Real.log |ξ| * ‖F_ang ξ‖ ^ 2) (2 * π)
  rw [abs_of_pos (inv_pos.mpr Real.two_pi_pos), smul_eq_mul] at hscale
  have hzero : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := by
    rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
  have hae : (fun η : ℝ ↦ Real.log |2 * π * η| * ‖F_ang (2 * π * η)‖ ^ 2) =ᵐ[volume]
      fun η : ℝ ↦ (2 * π)⁻¹ *
        (Real.log (2 * π) * ‖𝓕 f η‖ ^ 2 + Real.log |η| * ‖𝓕 f η‖ ^ 2) := by
    filter_upwards [hzero] with η hη
    have hnorm : ‖F_ang (2 * π * η)‖ ^ 2 = (2 * π)⁻¹ * ‖𝓕 f η‖ ^ 2 := by
      dsimp only [F_ang]
      rw [mul_div_cancel_left₀ η h2pi_ne, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
        Real.sq_sqrt Real.two_pi_pos.le]
    rw [hnorm, abs_mul, abs_of_pos Real.two_pi_pos, Real.log_mul h2pi_ne (abs_ne_zero.mpr hη)]; ring
  rw [show (∫ ξ : ℝ, Real.log |ξ| * ‖F_ang ξ‖ ^ 2) =
        Real.log (2 * π) * (∫ t : ℝ, ‖f t‖ ^ 2) + (∫ η : ℝ, Real.log |η| * ‖𝓕 f η‖ ^ 2) by
      rw [show (∫ ξ : ℝ, Real.log |ξ| * ‖F_ang ξ‖ ^ 2) =
            2 * π * ∫ η : ℝ, Real.log |2 * π * η| * ‖F_ang (2 * π * η)‖ ^ 2 by
          rw [hscale, mul_inv_cancel_left₀ h2pi_ne],
        integral_congr_ae hae, integral_const_mul,
        integral_add (((𝓕 f).memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero |>.const_mul _)
          (integrable_log_abs_mul_norm_sq_real (𝓕 f)),
        integral_const_mul, integral_norm_fourier_sq_real f, mul_inv_cancel_left₀ h2pi_ne],
    Real.log_mul two_ne_zero Real.pi_ne_zero]
  calc (deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) + Real.log 2) * ∫ t : ℝ, ‖f t‖ ^ 2
      = ((deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) - Real.log π) * ∫ t : ℝ, ‖f t‖ ^ 2) +
          (Real.log 2 + Real.log π) * ∫ t : ℝ, ‖f t‖ ^ 2 := by ring
    _ ≤ ((∫ t : ℝ, Real.log |t| * ‖f t‖ ^ 2) + ∫ η : ℝ, Real.log |η| * ‖𝓕 f η‖ ^ 2) +
          (Real.log 2 + Real.log π) * ∫ t : ℝ, ‖f t‖ ^ 2 :=
        add_le_add_left (beckner_logarithmic_uncertainty_real f) _
    _ = _ := by ring

/-- Lower bound of the angular-frequency logarithmic uncertainty sum by the cycle-frequency
constant `deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) - Real.log π`. -/
theorem beckner_logarithmic_uncertainty_angular_real_le_pi (f : 𝓢(ℝ, ℂ)) :
    let F_ang : ℝ → ℂ := fun ξ ↦ ((Real.sqrt (2 * π))⁻¹ : ℂ) * 𝓕 f (ξ / (2 * π))
    (deriv Real.Gamma (1 / 4) / Real.Gamma (1 / 4) - Real.log π) * (∫ t : ℝ, ‖f t‖ ^ 2) ≤
      (∫ t : ℝ, Real.log |t| * ‖f t‖ ^ 2) + (∫ ξ : ℝ, Real.log |ξ| * ‖F_ang ξ‖ ^ 2) := by
  intro F_ang; have := Real.log_pos (by linarith [Real.two_le_pi] : 1 < 2 * π)
  rw [Real.log_mul two_ne_zero Real.pi_ne_zero] at this
  exact (mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ ↦ sq_nonneg _)).trans
    (beckner_logarithmic_uncertainty_angular_real f)

/-! ### Section 4: Gaussian exact evaluation and sharpness witnesses -/

private lemma integrableOn_rpow_neg_half_log_mul_exp_neg_Ioi :
    IntegrableOn (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * (Real.log t * Real.exp (-t)))
      (Ioi (0 : ℝ)) volume := by
  have hdom : IntegrableOn (fun t : ℝ ↦ 4 * (Real.exp (-t) * t ^ ((1 / 4 : ℝ) - 1)) +
      Real.exp (-t) * t ^ ((3 / 2 : ℝ) - 1)) (Ioi (0 : ℝ)) volume :=
    ((Real.GammaIntegral_convergent (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul 4).add
      (Real.GammaIntegral_convergent (show (0 : ℝ) < 3 / 2 by norm_num))
  refine hdom.mono'
    (((continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne').aestronglyMeasurable
      measurableSet_Ioi).mul (Real.measurable_log.mul (by fun_prop)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
    abs_of_pos (Real.exp_pos (-t))]
  by_cases h1 : 1 ≤ t
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    have hpow : t ^ ((1 / 2 : ℝ) - 1) * t = t ^ ((3 / 2 : ℝ) - 1) := by
      conv_lhs => arg 2; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht0]; congr 1; norm_num
    calc t ^ ((1 / 2 : ℝ) - 1) * (Real.log t * Real.exp (-t))
        ≤ t ^ ((1 / 2 : ℝ) - 1) * (t * Real.exp (-t)) := by
          gcongr; exact (Real.log_le_sub_one_of_pos ht0).trans (sub_le_self _ zero_le_one)
      _ = Real.exp (-t) * t ^ ((3 / 2 : ℝ) - 1) := by rw [← mul_assoc, hpow, mul_comm]
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at h1
    rw [abs_of_nonpos (Real.log_nonpos ht0.le h1.le), ← Real.log_inv]
    have hlog_bd : Real.log t⁻¹ ≤ 4 * t ^ (-(1 / 4 : ℝ)) := by
      have h := (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 (-(1 / 4 : ℝ)))).trans
        (sub_le_self _ zero_le_one)
      rw [Real.log_rpow ht0] at h; rw [Real.log_inv]; linarith
    have hpow : t ^ ((1 / 2 : ℝ) - 1) * t ^ (-(1 / 4 : ℝ)) = t ^ ((1 / 4 : ℝ) - 1) := by
      rw [← Real.rpow_add ht0]; congr 1; norm_num
    calc t ^ ((1 / 2 : ℝ) - 1) * (Real.log t⁻¹ * Real.exp (-t))
        ≤ t ^ ((1 / 2 : ℝ) - 1) * (4 * t ^ (-(1 / 4 : ℝ)) * Real.exp (-t)) := by gcongr
      _ = 4 * (Real.exp (-t) * t ^ ((1 / 4 : ℝ) - 1)) := by
          rw [← mul_assoc, mul_left_comm (t ^ _), hpow]; ring
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- Exact logarithmic moment of `g(x) = exp (-π x²)`:
`∫ x, Real.log |x| * ‖g x‖ ^ 2 = (1 / 2) * (-γ - 2 * log 2 - log (2 π)) * ∫ x, ‖g x‖ ^ 2`. -/
theorem integral_log_abs_mul_norm_gaussian_pi_sq_real :
    let g : 𝓢(ℝ, ℂ) := gaussian (V := ℝ) (b := (π : ℂ)) (by simpa using Real.pi_pos)
    ∫ x : ℝ, Real.log |x| * ‖g x‖ ^ 2 =
      (1 / 2) * (-Real.eulerMascheroniConstant - 2 * Real.log 2 - Real.log (2 * π)) *
        ∫ x : ℝ, ‖g x‖ ^ 2 := by
  intro g
  have hg_norm (x : ℝ) : ‖g x‖ ^ 2 = Real.exp (-(2 * π * x ^ 2)) := by
    rw [gaussian_apply, Complex.norm_exp, ← Real.exp_natCast_mul,
      show (-(π : ℂ) * (‖x‖ : ℂ) ^ 2).re = -(π * x ^ 2) by
        rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs, neg_mul, ← Complex.ofReal_mul,
          ← Complex.ofReal_neg, Complex.ofReal_re]]
    congr 1; push_cast; ring
  rw [show ∫ x : ℝ, ‖g x‖ ^ 2 = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) by
      have h := integral_norm_gaussian_sq (E := ℝ) Real.pi_pos
      rw [Module.finrank_self ℝ, show π / (2 * π) = 1 / 2 by field_simp [Real.pi_ne_zero]] at h
      simpa [g] using h,
    integral_real_eq_Ioi_add_neg (integrable_log_abs_mul_norm_sq_real g),
    show (∫ x in Ioi (0 : ℝ), (Real.log |x| * ‖g x‖ ^ 2 + Real.log |-x| * ‖g (-x)‖ ^ 2)) =
        (1 / 2) * ∫ x in Ioi (0 : ℝ), ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) •
          ((x ^ (2 : ℝ)) ^ ((1 / 2 : ℝ) - 1) *
            (Real.log (x ^ (2 : ℝ)) * Real.exp (-(2 * π * x ^ (2 : ℝ))))) by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hx
      rw [abs_of_pos hx0, abs_neg, abs_of_pos hx0, hg_norm x, hg_norm (-x), neg_sq, smul_eq_mul,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ← Real.rpow_mul hx0.le,
        show (2 : ℝ) * ((1 / 2 : ℝ) - 1) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_two,
        Real.log_pow]
      push_cast; have hxne : x ≠ 0 := hx0.ne'; field_simp [hxne]; ring,
    integral_comp_rpow_Ioi_of_pos
      (g := fun u : ℝ ↦ u ^ ((1 / 2 : ℝ) - 1) * (Real.log u * Real.exp (-(2 * π * u))))
      (p := (2 : ℝ)) (by norm_num),
    show (∫ u in Ioi (0 : ℝ), u ^ ((1 / 2 : ℝ) - 1) * (Real.log u * Real.exp (-(2 * π * u)))) =
        (2 * π) ^ (-(1 / 2 : ℝ)) * ∫ t in Ioi (0 : ℝ),
          t ^ ((1 / 2 : ℝ) - 1) * ((Real.log t - Real.log (2 * π)) * Real.exp (-t)) by
      have hcomp := integral_comp_mul_left_Ioi
        (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * ((Real.log t - Real.log (2 * π)) * Real.exp (-t)))
        0 Real.two_pi_pos
      rw [mul_zero, smul_eq_mul, show (∫ u in Ioi (0 : ℝ), (2 * π * u) ^ ((1 / 2 : ℝ) - 1) *
            ((Real.log (2 * π * u) - Real.log (2 * π)) * Real.exp (-(2 * π * u)))) =
          (2 * π) ^ ((1 / 2 : ℝ) - 1) * ∫ u in Ioi (0 : ℝ),
            u ^ ((1 / 2 : ℝ) - 1) * (Real.log u * Real.exp (-(2 * π * u))) by
        rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        have hu0 : 0 < u := hu
        rw [Real.mul_rpow Real.two_pi_pos.le hu0.le,
          Real.log_mul Real.two_pi_pos.ne' hu0.ne', add_sub_cancel_left]; ring] at hcomp
      apply mul_left_cancel₀ (Real.rpow_pos_of_pos Real.two_pi_pos _).ne'
      rw [hcomp, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add Real.two_pi_pos]
      congr 2; norm_num,
    show (∫ t in Ioi (0 : ℝ),
          t ^ ((1 / 2 : ℝ) - 1) * ((Real.log t - Real.log (2 * π)) * Real.exp (-t))) =
        (∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * (Real.log t * Real.exp (-t))) -
          Real.log (2 * π) * ∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t) by
      rw [show (fun t : ℝ ↦
            t ^ ((1 / 2 : ℝ) - 1) * ((Real.log t - Real.log (2 * π)) * Real.exp (-t))) =
          fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * (Real.log t * Real.exp (-t)) -
            Real.log (2 * π) * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)) by ext t; ring,
        integral_sub integrableOn_rpow_neg_half_log_mul_exp_neg_Ioi
          ((by simpa [mul_comm] using Real.GammaIntegral_convergent one_half_pos :
            IntegrableOn (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t))
              (Ioi (0 : ℝ)) volume).const_mul _), integral_const_mul],
    (Real.hasDerivAt_Gamma_of_pos one_half_pos).unique Real.hasDerivAt_Gamma_one_half,
    show ∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t) = Real.sqrt π by
      rw [← Real.Gamma_one_half_eq, Real.Gamma_eq_integral one_half_pos]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring]
  rw [show (1 / 2 : ℝ) * ((2 * π) ^ (-(1 / 2 : ℝ)) *
        (-Real.sqrt π * (Real.eulerMascheroniConstant + 2 * Real.log 2) -
          Real.log (2 * π) * Real.sqrt π)) =
      (1 / 2) * (-Real.eulerMascheroniConstant - 2 * Real.log 2 - Real.log (2 * π)) *
        ((2 * π) ^ (-(1 / 2 : ℝ)) * Real.sqrt π) by ring,
    Real.sqrt_eq_rpow, Real.rpow_neg Real.two_pi_pos.le, ← div_eq_inv_mul,
    ← Real.div_rpow Real.pi_pos.le Real.two_pi_pos.le,
    show π / (2 * π) = (1 / 2 : ℝ) by field_simp [Real.pi_ne_zero]]

/-- Exact Beckner logarithmic uncertainty sum for `g(x) = exp (-π x²)`. -/
theorem beckner_log_real_gaussian_eval :
    let g : 𝓢(ℝ, ℂ) := gaussian (V := ℝ) (b := (π : ℂ)) (by simpa using Real.pi_pos)
    (∫ x : ℝ, Real.log |x| * ‖g x‖ ^ 2) + (∫ ξ : ℝ, Real.log |ξ| * ‖𝓕 g ξ‖ ^ 2) =
      (-Real.eulerMascheroniConstant - 2 * Real.log 2 - Real.log (2 * π)) *
        ∫ x : ℝ, ‖g x‖ ^ 2 := by
  intro g; rw [show 𝓕 g = g by
    ext ξ; have h := fourier_gaussian_real_apply (E := ℝ) Real.pi_pos ξ
    simp only [g, gaussian_apply, Module.finrank_self, div_self Real.pi_ne_zero,
      show π ^ 2 / π = π by field_simp [Real.pi_ne_zero]] at h ⊢; simp,
    integral_log_abs_mul_norm_gaussian_pi_sq_real]; ring

private lemma beckner_log_real_gaussian_lt_mul {C : ℝ}
    (hC : -Real.eulerMascheroniConstant - 2 * Real.log 2 - Real.log (2 * π) < C) :
    let g : 𝓢(ℝ, ℂ) := gaussian (V := ℝ) (b := (π : ℂ)) (by simpa using Real.pi_pos)
    (∫ x : ℝ, Real.log |x| * ‖g x‖ ^ 2) + (∫ ξ : ℝ, Real.log |ξ| * ‖𝓕 g ξ‖ ^ 2) <
      C * ∫ x : ℝ, ‖g x‖ ^ 2 := by
  intro g; rw [beckner_log_real_gaussian_eval]
  exact mul_lt_mul_of_pos_right hC (integral_norm_gaussian_sq_pos (E := ℝ) Real.pi_pos)

/-- Strict gap witness on `g(x) = exp (-π x²)` above `((ψ(1 / 4)).re - log π) * ∫ ‖g‖²`. -/
theorem beckner_log_real_gaussian_gt_sharp_const :
    let g : 𝓢(ℝ, ℂ) := gaussian (V := ℝ) (b := (π : ℂ)) (by simpa using Real.pi_pos)
    ((Complex.digamma (1 / 4)).re - Real.log π) * (∫ x : ℝ, ‖g x‖ ^ 2) <
      (∫ x : ℝ, Real.log |x| * ‖g x‖ ^ 2) + (∫ ξ : ℝ, Real.log |ξ| * ‖𝓕 g ξ‖ ^ 2) := by
  intro g; rw [beckner_log_real_gaussian_eval, Complex.re_digamma_one_fourth,
    Real.log_mul two_ne_zero Real.pi_ne_zero]
  nlinarith [integral_norm_gaussian_sq_pos (E := ℝ) Real.pi_pos, Real.pi_pos]

/-- Negativity witness: on `g(x) = exp (-π x²)`, the logarithmic uncertainty sum is `< 0`. -/
theorem beckner_log_real_gaussian_neg :
    let g : 𝓢(ℝ, ℂ) := gaussian (V := ℝ) (b := (π : ℂ)) (by simpa using Real.pi_pos)
    (∫ x : ℝ, Real.log |x| * ‖g x‖ ^ 2) + (∫ ξ : ℝ, Real.log |ξ| * ‖𝓕 g ξ‖ ^ 2) < 0 := by
  have := Real.one_half_lt_eulerMascheroniConstant
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have := Real.log_pos (by linarith [Real.two_le_pi] : 1 < 2 * π)
  exact (beckner_log_real_gaussian_lt_mul (C := 0) (by linarith)).trans_eq (zero_mul _)

/-- Sharpness witness against `(deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - log π) * ∫ ‖g‖²`. -/
theorem beckner_log_real_gaussian_lt_at_one_half :
    let g : 𝓢(ℝ, ℂ) := gaussian (V := ℝ) (b := (π : ℂ)) (by simpa using Real.pi_pos)
    (∫ x : ℝ, Real.log |x| * ‖g x‖ ^ 2) + (∫ ξ : ℝ, Real.log |ξ| * ‖𝓕 g ξ‖ ^ 2) <
      (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) - Real.log π) * ∫ x : ℝ, ‖g x‖ ^ 2 := by
  refine beckner_log_real_gaussian_lt_mul ?_
  have h := congrArg Complex.re (Complex.digamma_ofReal (x := (1 / 2 : ℝ)))
  rw [Complex.ofReal_re, Real.digamma_def, logDeriv_apply] at h; norm_num at h
  rw [Complex.digamma_one_half,
    show (-2 * Complex.log 2 - (Real.eulerMascheroniConstant : ℂ)).re =
      -2 * Real.log 2 - Real.eulerMascheroniConstant by simp [Complex.log_re]] at h
  rw [← h, Real.log_mul two_ne_zero Real.pi_ne_zero]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- Sharpness witness against `(deriv Real.Gamma 1 / Real.Gamma 1 - log π) * ∫ ‖g‖²`. -/
theorem beckner_log_real_gaussian_lt_at_one :
    let g : 𝓢(ℝ, ℂ) := gaussian (V := ℝ) (b := (π : ℂ)) (by simpa using Real.pi_pos)
    (∫ x : ℝ, Real.log |x| * ‖g x‖ ^ 2) + (∫ ξ : ℝ, Real.log |ξ| * ‖𝓕 g ξ‖ ^ 2) <
      (deriv Real.Gamma 1 / Real.Gamma 1 - Real.log π) * ∫ x : ℝ, ‖g x‖ ^ 2 := by
  refine beckner_log_real_gaussian_lt_mul ?_
  rw [Real.hasDerivAt_Gamma_one.deriv, Real.Gamma_one, div_one,
    Real.log_mul two_ne_zero Real.pi_ne_zero]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end SchwartzMap
