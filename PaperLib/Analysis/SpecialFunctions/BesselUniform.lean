module

public import PaperLib.Analysis.SpecialFunctions.SchlaefliIntegral

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Uniform and Turning-Point Bounds for Bessel Functions `J_ν`

Extended Gamma upper bound at `μ ≥ -1 / 2`, uniform order-dependent decay `|J_ν(x)| ≤ C ν ^ (-1/3)`
across all `ν ≥ 1` and `x > 0`, and uniform turning-point decay
`|J_ν(x)| ≤ C (x ^ 2 - ν ^ 2) ^ (-1 / 4)` for `ν ≥ 1` and `x > ν`, together with their
natural-order specializations `r : ℕ`, `r ≥ 1`.

All results are proved under standard Lean axioms without auxiliary axioms.

## Main declarations

* `Real.abs_besselJ_le_div_Gamma_of_ge_neg_half`: Gamma upper bound for `μ ≥ -1 / 2` and `x > 0`.
* `Real.abs_besselJ_le_rpow_neg_third`: uniform bound `|J_ν(x)| ≤ C ν ^ (-1 / 3)` for `ν ≥ 1`,
  `x > 0`.
* `Real.abs_besselJ_natCast_le_rpow_neg_third`: natural-order specialization
  `|J_r(x)| ≤ C r ^ (-1 / 3)` for `r ≥ 1`, `x > 0`.
* `Real.abs_besselJ_le_turning`: turning-point bound `|J_ν(x)| ≤ C (x ^ 2 - ν ^ 2) ^ (-1 / 4)` for
  `1 ≤ ν < x`.
* `Real.abs_besselJ_natCast_le_turning`: natural-order specialization
  `|J_r(x)| ≤ C (x ^ 2 - r ^ 2) ^ (-1 / 4)` for `1 ≤ r < x`.

## References

* Mohamed Jebalia, Abderrazek Karoui, *A Stable Jacobi polynomials based least squares
  regression estimator associated with an ANOVA decomposition model*, arXiv:2208.02891 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology Real

namespace Real

/-! ### Extended Gamma upper bound (`μ ≥ -1 / 2`) -/

/-- Extended Gamma upper bound `|J_μ(x)| ≤ (x / 2)^μ / Γ(μ + 1)` for `μ ≥ -1 / 2` and
`0 < x`. -/
theorem abs_besselJ_le_div_Gamma_of_ge_neg_half {μ x : ℝ} (hμ : -(1 / 2 : ℝ) ≤ μ) (hx : 0 < x) :
    |besselJ μ x| ≤ (x / 2) ^ μ / Gamma (μ + 1) := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_gt
  · rw [show -(1 / 2 : ℝ) = -1 / 2 by ring, besselJ_neg_one_half hx, abs_mul,
      abs_of_nonneg (sqrt_nonneg _), show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring, Gamma_one_half_eq]
    have hpow : (x / 2) ^ (-1 / 2 : ℝ) = √(2 / x) := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, rpow_neg (half_pos hx).le, ← sqrt_eq_rpow,
        ← sqrt_inv, inv_div]
    rw [hpow, show √(2 / x) / √π = √(2 / (π * x)) by
      rw [← sqrt_div (by positivity), div_div, mul_comm x π]]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one x)
  · exact abs_besselJ_le_div_Gamma (by linarith) hx

/-! ### Common integral splitting and trigonometric helpers -/

private lemma abs_integral_cos_le_len {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hφ : Continuous φ) :
    |∫ θ in a..b, cos (φ θ)| ≤ b - a := by
  have hi : IntervalIntegrable (fun θ ↦ cos (φ θ)) MeasureTheory.volume a b :=
    (continuous_cos.comp hφ).intervalIntegrable a b
  have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume)
    (f := fun θ ↦ cos (φ θ)) hab
  have h2 := intervalIntegral.integral_mono_on hab hi.abs
    (intervalIntegrable_const (μ := MeasureTheory.volume)) fun θ _ ↦ abs_cos_le_one (φ θ)
  simpa [intervalIntegral.integral_const, smul_eq_mul, hab] using h1.trans h2

private lemma integral_cos_split_symm {φ : ℝ → ℝ} (hφ : Continuous φ) (δ : ℝ) :
    ∫ θ in (0 : ℝ)..π, cos (φ θ) =
      (∫ θ in (0 : ℝ)..δ, cos (φ θ)) +
        ((∫ θ in δ..(π - δ), cos (φ θ)) + ∫ θ in (π - δ)..π, cos (φ θ)) := by
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun θ ↦ cos (φ θ)) MeasureTheory.volume u v :=
    fun u v ↦ (continuous_cos.comp hφ).intervalIntegrable u v
  rw [intervalIntegral.integral_add_adjacent_intervals (hint δ (π - δ)) (hint (π - δ) π),
    intervalIntegral.integral_add_adjacent_intervals (hint 0 δ) (hint δ π)]

private lemma sin_le_sin_on_symm_Icc {δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδpi : δ ≤ π / 2)
    (hθ : θ ∈ Icc δ (π - δ)) : sin δ ≤ sin θ := by
  rcases le_total θ (π / 2) with hθ1 | hθ2
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ1 hθ.1
  · have hsub : π - θ ∈ Icc δ (π / 2) := ⟨by linarith [hθ.2], by linarith⟩
    rw [← sin_pi_sub θ]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) hsub.2 hsub.1

/-! ### Uniform `ν ^ (-1 / 3)` bound -/

private lemma abs_besselJ_le_rpow_neg_third_of_le {ν x : ℝ} (hν : 1 ≤ ν) (hνx : ν ≤ x) :
    |besselJ ν x| ≤ ((10 * √(π / 2) + 3) / π) * ν ^ (-(1 / 3 : ℝ)) := by
  have hν0 : 0 < ν := by linarith
  have hx0 : 0 < x := by linarith
  let δ : ℝ := ν ^ (-(1 / 3 : ℝ))
  have hδ0 : 0 < δ := rpow_pos_of_pos hν0 _
  have hδ1 : δ ≤ 1 := rpow_le_one_of_one_le_of_nonpos hν (by norm_num)
  have hδpi2 : δ ≤ π / 2 := hδ1.trans (by linarith [pi_gt_three])
  have hδ_le : δ ≤ π - δ := by linarith [pi_gt_three]
  have hpiδ_le : π - δ ≤ π := by linarith
  let φ : ℝ → ℝ := fun θ ↦ x * sin θ - ν * θ
  let φ' : ℝ → ℝ := fun θ ↦ x * cos θ - ν
  let φ'' : ℝ → ℝ := fun θ ↦ -x * sin θ
  have hφ : ∀ θ ∈ Icc δ (π - δ), HasDerivAt φ (φ' θ) θ := fun θ _ ↦
    (((hasDerivAt_sin θ).const_mul x).sub ((hasDerivAt_id' θ).const_mul ν)).congr_deriv (by ring)
  have hφ' : ∀ θ ∈ Icc δ (π - δ), HasDerivAt φ' (φ'' θ) θ := fun θ _ ↦
    (((hasDerivAt_cos θ).const_mul x).sub_const ν).congr_deriv (by ring)
  have hsin_lb : (2 / π) * δ ≤ sin δ := by
    have h := TauCeti.le_pi_div_two_mul_sin hδ0.le hδpi2
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos]; linarith
  let c : ℝ := (2 / π) * ν ^ (2 / 3 : ℝ)
  have hc : 0 < c := by positivity
  have hc_eq : c = (2 / π) * ν * δ := by
    dsimp only [c, δ]
    calc (2 / π) * ν ^ (2 / 3 : ℝ)
        = (2 / π) * (ν ^ (1 : ℝ) * ν ^ (-(1 / 3 : ℝ))) := by
            rw [← rpow_add hν0]; congr 2; norm_num
      _ = (2 / π) * ν * ν ^ (-(1 / 3 : ℝ)) := by rw [rpow_one]; ring
  have hmid : |∫ θ in δ..(π - δ), cos (φ θ)| ≤ 10 * √(π / 2) * δ := by
    have hbd : ∀ θ ∈ Icc δ (π - δ), c ≤ |φ'' θ| := fun θ hθ ↦ by
      have hsinθ : (2 / π) * δ ≤ sin θ := hsin_lb.trans (sin_le_sin_on_symm_Icc hδ0.le hδpi2 hθ)
      have hxs : c ≤ x * sin θ := by
        rw [hc_eq]
        calc (2 / π) * ν * δ = ν * ((2 / π) * δ) := by ring
          _ ≤ x * ((2 / π) * δ) := mul_le_mul_of_nonneg_right hνx (by positivity)
          _ ≤ x * sin θ := mul_le_mul_of_nonneg_left hsinθ hx0.le
      exact hxs.trans (by simpa only [φ'', neg_mul, neg_neg] using neg_le_abs (-(x * sin θ)))
    have hvdc := abs_integral_cos_le_of_deriv2 hδ_le hc hφ hφ'
      (by fun_prop : Continuous φ'').continuousOn hbd
    have hsqrt_c : 10 / √c = 10 * √(π / 2) * δ := by
      have hpow_sqrt : √(ν ^ (2 / 3 : ℝ)) = ν ^ (1 / 3 : ℝ) := by
        rw [sqrt_eq_rpow, ← rpow_mul hν0.le]; congr 1; norm_num
      have hsqrt_eq : √c = √(2 / π) * ν ^ (1 / 3 : ℝ) := by
        dsimp only [c]; rw [sqrt_mul (by positivity), hpow_sqrt]
      rw [hsqrt_eq, show 10 / (√(2 / π) * ν ^ (1 / 3 : ℝ)) =
        10 * (√(2 / π))⁻¹ * (ν ^ (1 / 3 : ℝ))⁻¹ by ring, ← sqrt_inv, inv_div,
        ← rpow_neg hν0.le]
    exact hvdc.trans_eq hsqrt_c
  have hleft : |∫ θ in (0 : ℝ)..δ, cos (φ θ)| ≤ δ :=
    (abs_integral_cos_le_len hδ0.le (by fun_prop)).trans_eq (sub_zero δ)
  have hright : |∫ θ in (π - δ)..π, cos (φ θ)| ≤ δ :=
    (abs_integral_cos_le_len hpiδ_le (by fun_prop)).trans_eq (by ring)
  have hosc_bd : |(1 / π) * ∫ θ in (0 : ℝ)..π, cos (φ θ)| ≤
      ((10 * √(π / 2) + 2) / π) * δ := by
    rw [integral_cos_split_symm (by fun_prop : Continuous φ) δ, abs_mul,
      abs_of_pos (one_div_pos.mpr pi_pos)]
    have htri : |((∫ θ in (0 : ℝ)..δ, cos (φ θ)) +
        ((∫ θ in δ..(π - δ), cos (φ θ)) + ∫ θ in (π - δ)..π, cos (φ θ)))| ≤
        δ + (10 * √(π / 2) * δ + δ) :=
      (abs_add_le _ _).trans (add_le_add hleft ((abs_add_le _ _).trans (add_le_add hmid hright)))
    calc (1 / π) * |((∫ θ in (0 : ℝ)..δ, cos (φ θ)) +
          ((∫ θ in δ..(π - δ), cos (φ θ)) + ∫ θ in (π - δ)..π, cos (φ θ)))|
        ≤ (1 / π) * (δ + (10 * √(π / 2) * δ + δ)) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = ((10 * √(π / 2) + 2) / π) * δ := by ring
  have htail_bd : |besselJ ν x - (1 / π) * ∫ θ in (0 : ℝ)..π, cos (φ θ)| ≤ (1 / π) * δ := by
    have hsub := abs_besselJ_sub_integral_cos_le hν0 hx0
    have hpow_le : ν ^ (1 / 3 : ℝ) ≤ ν := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hν (by norm_num : (1 / 3 : ℝ) ≤ 1)
    have hle_sum : ν ^ (1 / 3 : ℝ) ≤ x + ν := by linarith
    have hinv : (x + ν)⁻¹ ≤ δ := by
      rw [show δ = (ν ^ (1 / 3 : ℝ))⁻¹ by dsimp only [δ]; rw [rpow_neg hν0.le]]
      exact inv_anti₀ (rpow_pos_of_pos hν0 _) hle_sum
    calc |besselJ ν x - (1 / π) * ∫ θ in (0 : ℝ)..π, cos (φ θ)|
        ≤ 1 / (π * (x + ν)) := hsub
      _ = (1 / π) * (x + ν)⁻¹ := by rw [one_div, mul_inv, one_div]
      _ ≤ (1 / π) * δ := mul_le_mul_of_nonneg_left hinv (by positivity)
  calc |besselJ ν x|
      = |(besselJ ν x - (1 / π) * ∫ θ in (0 : ℝ)..π, cos (φ θ)) +
          (1 / π) * ∫ θ in (0 : ℝ)..π, cos (φ θ)| := by ring_nf
    _ ≤ |besselJ ν x - (1 / π) * ∫ θ in (0 : ℝ)..π, cos (φ θ)| +
          |(1 / π) * ∫ θ in (0 : ℝ)..π, cos (φ θ)| := abs_add_le _ _
    _ ≤ (1 / π) * δ + ((10 * √(π / 2) + 2) / π) * δ := add_le_add htail_bd hosc_bd
    _ = ((10 * √(π / 2) + 3) / π) * δ := by ring

/-- Uniform order bound: there exists an absolute constant `C > 0` such that
`|J_ν(x)| ≤ C * ν ^ (-1 / 3)` for all real `ν ≥ 1` and `x > 0`. -/
theorem abs_besselJ_le_rpow_neg_third :
    ∃ C > 0, ∀ (ν x : ℝ), 1 ≤ ν → 0 < x → |besselJ ν x| ≤ C * ν ^ (-(1 / 3 : ℝ)) := by
  refine ⟨(10 * √(π / 2) + 3) / π, by positivity, fun ν x hν hx ↦ ?_⟩
  rcases le_or_gt ν x with hle | hlt
  · exact abs_besselJ_le_rpow_neg_third_of_le hν hle
  · have hν0 : 0 < ν := by linarith
    have hpos : 0 < besselJ ν x := besselJ_pos_on_Ioc hν0 ⟨hx, hlt.le⟩
    have hpos_ν : 0 < besselJ ν ν := besselJ_pos_on_Ioc hν0 ⟨hν0, le_rfl⟩
    have hexp_le : exp (-(2 / 3 : ℝ) * (ν - x) ^ (3 / 2 : ℝ) / √ν) ≤ 1 := by
      rw [exp_le_one_iff]
      have hp : 0 ≤ (ν - x) ^ (3 / 2 : ℝ) := rpow_nonneg (sub_nonneg.mpr hlt.le) _
      have hs : 0 ≤ √ν := sqrt_nonneg ν
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hp) hs
    have hJ_le : besselJ ν x ≤ besselJ ν ν :=
      (besselJ_le_besselJ_self hν ⟨hx, hlt.le⟩).trans
        (mul_le_of_le_one_right hpos_ν.le hexp_le)
    rw [abs_of_pos hpos]
    exact hJ_le.trans (by
      rw [← abs_of_pos hpos_ν]
      exact abs_besselJ_le_rpow_neg_third_of_le hν le_rfl)

/-- Natural-order uniform bound: there exists an absolute constant `C > 0` such that
`|J_r(x)| ≤ C * r ^ (-1 / 3)` for all integers `r ≥ 1` and all `x > 0`. -/
private theorem abs_besselJ_natCast_le_rpow_neg_third :
    ∃ C > 0, ∀ (r : ℕ) (x : ℝ), 1 ≤ r → 0 < x →
      |besselJ r x| ≤ C * (r : ℝ) ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := abs_besselJ_le_rpow_neg_third
  exact ⟨C, hC, fun r x hr hx ↦ hbd (r : ℝ) x (Nat.one_le_cast.mpr hr) hx⟩

/-! ### Uniform turning-point `(x ^ 2 - ν ^ 2) ^ (-1 / 4)` bound -/

private lemma rpow_neg_third_le_of_le_add_rpow {ν x : ℝ} (hν : 1 ≤ ν) (hνx : ν < x)
    (hx : x ≤ ν + ν ^ (1 / 3 : ℝ)) :
    ν ^ (-(1 / 3 : ℝ)) ≤ 3 ^ (1 / 4 : ℝ) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) := by
  have hν0 : 0 < ν := by linarith
  have hd : 0 < x ^ 2 - ν ^ 2 := by nlinarith
  have hpow_le : ν ^ (1 / 3 : ℝ) ≤ ν := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hν (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have hdiff : x - ν ≤ ν ^ (1 / 3 : ℝ) := by linarith
  have hsum : x + ν ≤ 3 * ν := by linarith
  have hsq_le : x ^ 2 - ν ^ 2 ≤ 3 * ν ^ (4 / 3 : ℝ) := by
    calc x ^ 2 - ν ^ 2 = (x - ν) * (x + ν) := by ring
      _ ≤ ν ^ (1 / 3 : ℝ) * (3 * ν) := mul_le_mul hdiff hsum (by linarith) (by positivity)
      _ = 3 * (ν ^ (1 / 3 : ℝ) * ν ^ (1 : ℝ)) := by rw [rpow_one]; ring
      _ = 3 * ν ^ (4 / 3 : ℝ) := by rw [← rpow_add hν0]; congr 2; norm_num
  have hanti := rpow_le_rpow_of_nonpos hd hsq_le (by norm_num : -(1 / 4 : ℝ) ≤ 0)
  have hprod : (3 * ν ^ (4 / 3 : ℝ)) ^ (-(1 / 4 : ℝ)) =
      3 ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 3 : ℝ)) := by
    rw [mul_rpow (by norm_num) (rpow_nonneg hν0.le _), ← rpow_mul hν0.le]
    congr 2; norm_num
  rw [hprod] at hanti
  calc ν ^ (-(1 / 3 : ℝ))
      = 3 ^ (1 / 4 : ℝ) * (3 ^ (-(1 / 4 : ℝ)) * ν ^ (-(1 / 3 : ℝ))) := by
          rw [← mul_assoc, ← rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel, rpow_zero,
            one_mul]
    _ ≤ 3 ^ (1 / 4 : ℝ) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hanti (by positivity)

private lemma inv_sub_le_of_add_rpow_lt {ν x : ℝ} (hν : 1 ≤ ν)
    (hx : ν + ν ^ (1 / 3 : ℝ) < x) :
    (x - ν)⁻¹ ≤ 3 ^ (1 / 4 : ℝ) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) := by
  have hν0 : 0 < ν := by linarith
  have hν_third_ge1 : 1 ≤ ν ^ (1 / 3 : ℝ) := one_le_rpow hν (by norm_num)
  have hsub_gt1 : 1 < x - ν := by linarith
  have hsub_pos : 0 < x - ν := by linarith
  have hd : 0 < x ^ 2 - ν ^ 2 := by nlinarith
  have hcub_le : x + ν ≤ 3 * (x - ν) ^ 3 := by
    rcases le_or_gt x (2 * ν) with hle | hgt
    · have hpow3 : (ν ^ (1 / 3 : ℝ)) ^ 3 = ν := by
        rw [← rpow_natCast, ← rpow_mul hν0.le]; norm_num
      have hpow_lt : ν < (x - ν) ^ 3 := by
        rw [← hpow3]
        exact pow_lt_pow_left₀ (by linarith) (rpow_nonneg hν0.le _) (by norm_num)
      linarith
    · have h2 : 1 < x / 2 := by linarith
      have hhalf_lt : x / 2 < x - ν := by linarith
      have hpow_lt : (x / 2) ^ 3 < (x - ν) ^ 3 :=
        pow_lt_pow_left₀ hhalf_lt (by positivity) (by norm_num)
      have hpow_ge : x / 2 ≤ (x / 2) ^ 3 := by nlinarith
      linarith
  have hsq_le : x ^ 2 - ν ^ 2 ≤ 3 * (x - ν) ^ 4 := by
    calc x ^ 2 - ν ^ 2 = (x + ν) * (x - ν) := by ring
      _ ≤ 3 * (x - ν) ^ 3 * (x - ν) := mul_le_mul_of_nonneg_right hcub_le hsub_pos.le
      _ = 3 * (x - ν) ^ 4 := by ring
  have hanti := rpow_le_rpow_of_nonpos hd hsq_le (by norm_num : -(1 / 4 : ℝ) ≤ 0)
  have hprod : (3 * (x - ν) ^ 4) ^ (-(1 / 4 : ℝ)) =
      3 ^ (-(1 / 4 : ℝ)) * (x - ν)⁻¹ := by
    rw [mul_rpow (by norm_num) (pow_nonneg hsub_pos.le 4), ← rpow_natCast, ← rpow_mul hsub_pos.le,
      show ((4 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -1 by norm_num, rpow_neg_one]
  rw [hprod] at hanti
  calc (x - ν)⁻¹
      = 3 ^ (1 / 4 : ℝ) * (3 ^ (-(1 / 4 : ℝ)) * (x - ν)⁻¹) := by
          rw [← mul_assoc, ← rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel, rpow_zero,
            one_mul]
    _ ≤ 3 ^ (1 / 4 : ℝ) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hanti (by positivity)

private lemma abs_besselJ_le_turning_far {ν x : ℝ} (hν : 1 ≤ ν) (hx : ν + ν ^ (1 / 3 : ℝ) < x) :
    |besselJ ν x| ≤ ((16 * 3 ^ (1 / 4 : ℝ) + 14 * √2 + 1) / π) *
      (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) := by
  have hν0 : 0 < ν := by linarith
  have hν_third_ge1 : 1 ≤ ν ^ (1 / 3 : ℝ) := one_le_rpow hν (by norm_num)
  have hνx : ν < x := by linarith
  have hx0 : 0 < x := by linarith
  have hd_gt1 : 1 < x ^ 2 - ν ^ 2 := by nlinarith
  have hd : 0 < x ^ 2 - ν ^ 2 := by linarith
  let θ₀ : ℝ := arccos (ν / x)
  have hdiv_pos : 0 < ν / x := div_pos hν0 hx0
  have hdiv_lt : ν / x < 1 := (div_lt_one hx0).mpr hνx
  have hcos0 : cos θ₀ = ν / x := cos_arccos (by linarith) (by linarith)
  have hθ0_pos : 0 < θ₀ := arccos_pos.mpr hdiv_lt
  have hθ0_lt : θ₀ < π / 2 := by
    rw [← arccos_zero]
    exact strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hdiv_pos
  have hsin0 : sin θ₀ = √(x ^ 2 - ν ^ 2) / x := by
    dsimp only [θ₀]
    rw [sin_arccos, show 1 - (ν / x) ^ 2 = (x ^ 2 - ν ^ 2) / x ^ 2 by field_simp [hx0.ne'],
      sqrt_div hd.le, sqrt_sq hx0.le]
  let α : ℝ := θ₀ / 2
  have hα0 : 0 < α := half_pos hθ0_pos
  have hα_lt : α < π / 4 := by dsimp only [α]; linarith
  have hα_pi2 : α ≤ π / 2 := by linarith [pi_pos]
  have hα_le : α ≤ π - α := by linarith [pi_pos]
  have hpiα_le : π - α ≤ π := by linarith
  let φ : ℝ → ℝ := fun θ ↦ x * sin θ - ν * θ
  let φ' : ℝ → ℝ := fun θ ↦ x * cos θ - ν
  let φ'' : ℝ → ℝ := fun θ ↦ -x * sin θ
  have hφ : ∀ θ : ℝ, HasDerivAt φ (φ' θ) θ := fun θ ↦
    (((hasDerivAt_sin θ).const_mul x).sub ((hasDerivAt_id' θ).const_mul ν)).congr_deriv (by ring)
  have hφ' : ∀ θ : ℝ, HasDerivAt φ' (φ'' θ) θ := fun θ ↦
    (((hasDerivAt_cos θ).const_mul x).sub_const ν).congr_deriv (by ring)
  have hφ''_cont : Continuous φ'' := by fun_prop
  have hφ''_nonpos : ∀ θ ∈ Icc 0 π, φ'' θ ≤ 0 := fun θ hθ ↦ by
    dsimp only [φ'']
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have hpiece1 : |∫ θ in (0 : ℝ)..α, cos (φ θ)| ≤
      16 * 3 ^ (1 / 4 : ℝ) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) := by
    have hcos_α_pos : 0 < cos α :=
      cos_pos_of_mem_Ioo ⟨by linarith, by linarith [pi_pos]⟩
    have hcos_α_le1 : cos α ≤ 1 := cos_le_one α
    have hcos_sq : cos α ^ 2 - cos θ₀ ^ 2 ≥ (1 - cos θ₀) / 2 := by
      have h2a : cos θ₀ = 2 * cos α ^ 2 - 1 := by
        simpa only [show 2 * α = θ₀ by dsimp only [α]; ring] using cos_two_mul α
      have hident : cos α ^ 2 - cos θ₀ ^ 2 = (1 - cos θ₀) * (1 + 2 * cos θ₀) / 2 := by
        linarith [h2a]
      rw [hident]
      have h12 : (1 - cos θ₀) * 1 ≤ (1 - cos θ₀) * (1 + 2 * cos θ₀) :=
        mul_le_mul_of_nonneg_left (by linarith [hcos0]) (by linarith [hcos0])
      linarith
    have hcos_diff : (1 - cos θ₀) / 4 ≤ cos α - cos θ₀ := by
      have hsum_pos : 0 < cos α + cos θ₀ := by linarith [hcos0]
      have hsum_le : cos α + cos θ₀ ≤ 2 := by linarith [hcos0]
      have hdiff_pos : 0 < cos α - cos θ₀ := by
        have hmul_pos : 0 < (cos α - cos θ₀) * (cos α + cos θ₀) := by
          calc (cos α - cos θ₀) * (cos α + cos θ₀) = cos α ^ 2 - cos θ₀ ^ 2 := by ring
            _ ≥ (1 - cos θ₀) / 2 := hcos_sq
            _ > 0 := by linarith [hcos0]
        exact pos_of_mul_pos_left hmul_pos hsum_pos.le
      have h2diff : (1 - cos θ₀) / 2 ≤ 2 * (cos α - cos θ₀) :=
        calc (1 - cos θ₀) / 2 ≤ cos α ^ 2 - cos θ₀ ^ 2 := hcos_sq
          _ = (cos α - cos θ₀) * (cos α + cos θ₀) := by ring
          _ ≤ (cos α - cos θ₀) * 2 := mul_le_mul_of_nonneg_left hsum_le hdiff_pos.le
          _ = 2 * (cos α - cos θ₀) := by ring
      linarith
    have hc1 : 0 < (x - ν) / 4 := by linarith
    have hbd1 : ∀ θ ∈ Icc 0 α, (x - ν) / 4 ≤ |φ' θ| := fun θ hθ ↦ by
      have hcos_le : cos α ≤ cos θ :=
        cos_le_cos_of_nonneg_of_le_pi hθ.1 (by linarith [hα_lt, pi_pos]) hθ.2
      have hphi_lb : (x - ν) / 4 ≤ φ' θ := by
        calc (x - ν) / 4 = x * ((1 - cos θ₀) / 4) := by rw [hcos0]; field_simp [hx0.ne']
          _ ≤ x * (cos α - cos θ₀) := mul_le_mul_of_nonneg_left hcos_diff hx0.le
          _ ≤ x * (cos θ - cos θ₀) := mul_le_mul_of_nonneg_left (by linarith) hx0.le
          _ = φ' θ := by dsimp only [φ']; rw [hcos0]; field_simp [hx0.ne']
      exact hphi_lb.trans (le_abs_self _)
    have hvdc := abs_integral_cos_le_of_deriv hα0.le hc1
      (fun θ _ ↦ hφ θ) (fun θ _ ↦ hφ' θ) hφ''_cont.continuousOn hbd1
      (Or.inl fun θ hθ ↦ hφ''_nonpos θ ⟨hθ.1, hθ.2.trans (by linarith [hα_lt, pi_pos])⟩)
    calc |∫ θ in (0 : ℝ)..α, cos (φ θ)| ≤ 4 / ((x - ν) / 4) := hvdc
      _ = 16 * (x - ν)⁻¹ := by field_simp [(by linarith : x - ν ≠ 0)]; ring
      _ ≤ 16 * (3 ^ (1 / 4 : ℝ) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (inv_sub_le_of_add_rpow_lt hν hx) (by norm_num)
      _ = 16 * 3 ^ (1 / 4 : ℝ) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) := by ring
  have hpiece2 : |∫ θ in α..(π - α), cos (φ θ)| ≤
      10 * √2 * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) := by
    have hsin_α_nn : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi hα0.le (by linarith [pi_pos])
    have hsin_α_lb : sin θ₀ / 2 ≤ sin α := by
      have h2a : sin θ₀ = 2 * sin α * cos α := by
        simpa only [show 2 * α = θ₀ by dsimp only [α]; ring] using sin_two_mul α
      have hle : 2 * sin α * cos α ≤ 2 * sin α :=
        mul_le_of_le_one_right (by positivity) (cos_le_one α)
      linarith
    let c₂ : ℝ := √(x ^ 2 - ν ^ 2) / 2
    have hc₂ : 0 < c₂ := by positivity
    have hbd2 : ∀ θ ∈ Icc α (π - α), c₂ ≤ |φ'' θ| := fun θ hθ ↦ by
      have hsin_θ : sin α ≤ sin θ := sin_le_sin_on_symm_Icc hα0.le hα_pi2 hθ
      have hxs : c₂ ≤ x * sin θ := by
        calc c₂ = x * (sin θ₀ / 2) := by dsimp only [c₂]; rw [hsin0]; field_simp [hx0.ne']
          _ ≤ x * sin α := mul_le_mul_of_nonneg_left hsin_α_lb hx0.le
          _ ≤ x * sin θ := mul_le_mul_of_nonneg_left hsin_θ hx0.le
      exact hxs.trans (by simpa only [φ'', neg_mul, neg_neg] using neg_le_abs (-(x * sin θ)))
    have hvdc := abs_integral_cos_le_of_deriv2 hα_le hc₂
      (fun θ _ ↦ hφ θ) (fun θ _ ↦ hφ' θ) hφ''_cont.continuousOn hbd2
    have hsqrt_c2 : 10 / √c₂ = 10 * √2 * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) := by
      have h1 : √c₂ = (x ^ 2 - ν ^ 2) ^ (1 / 4 : ℝ) / √2 := by
        dsimp only [c₂]
        rw [sqrt_div (by positivity), sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hd.le]
        congr 2; norm_num
      rw [h1, div_div_eq_mul_div, div_eq_mul_inv, ← rpow_neg hd.le]
    exact hvdc.trans_eq hsqrt_c2
  have hpiece3 : |∫ θ in (π - α)..π, cos (φ θ)| ≤
      4 * √2 * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) := by
    let c₃ : ℝ := (x ^ 2 - ν ^ 2) ^ (1 / 4 : ℝ) / √2
    have hc₃ : 0 < c₃ := by positivity
    have hbd3 : ∀ θ ∈ Icc (π - α) π, c₃ ≤ |φ' θ| := fun θ hθ ↦ by
      have hsub_mem : π - θ ∈ Icc 0 (π / 4) := ⟨by linarith [hθ.2], by linarith [hθ.1, hα_lt]⟩
      have hcos_sub : cos (π / 4) ≤ cos (π - θ) :=
        cos_le_cos_of_nonneg_of_le_pi hsub_mem.1 (by linarith [pi_pos]) hsub_mem.2
      rw [cos_pi_sub, cos_pi_div_four] at hcos_sub
      have hcos_θ : cos θ ≤ -(√2 / 2) := by linarith
      have hrpow_le : (x ^ 2 - ν ^ 2) ^ (1 / 4 : ℝ) ≤ x := by
        calc (x ^ 2 - ν ^ 2) ^ (1 / 4 : ℝ)
            ≤ (x ^ 2 - ν ^ 2) ^ (1 / 2 : ℝ) :=
              rpow_le_rpow_of_exponent_le hd_gt1.le (by norm_num)
          _ = √(x ^ 2 - ν ^ 2) := (sqrt_eq_rpow _).symm
          _ ≤ √(x ^ 2) := sqrt_le_sqrt (by nlinarith)
          _ = x := sqrt_sq hx0.le
      have hneg_lb : c₃ ≤ -φ' θ := by
        dsimp only [c₃, φ']
        have hx_div : x / √2 ≤ ν - x * cos θ := by
          have h1 : x * (√2 / 2) ≤ -(x * cos θ) := by nlinarith
          have h2 : x / √2 = x * (√2 / 2) := by
            field_simp [(sqrt_pos.mpr zero_lt_two).ne']; rw [sq_sqrt zero_le_two]
          linarith
        have hc3_le : (x ^ 2 - ν ^ 2) ^ (1 / 4 : ℝ) / √2 ≤ x / √2 :=
          div_le_div_of_nonneg_right hrpow_le (by positivity)
        linarith
      exact hneg_lb.trans (neg_le_abs _)
    have hvdc := abs_integral_cos_le_of_deriv hpiα_le hc₃
      (fun θ _ ↦ hφ θ) (fun θ _ ↦ hφ' θ) hφ''_cont.continuousOn hbd3
      (Or.inl fun θ hθ ↦ hφ''_nonpos θ ⟨by linarith [hθ.1, hα_lt, pi_pos], hθ.2⟩)
    calc |∫ θ in (π - α)..π, cos (φ θ)| ≤ 4 / c₃ := hvdc
      _ = 4 * √2 * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) := by
          dsimp only [c₃]; rw [div_div_eq_mul_div, div_eq_mul_inv, ← rpow_neg hd.le]
  have hosc_bd : |(1 / π) * ∫ θ in (0 : ℝ)..π, cos (φ θ)| ≤
      ((16 * 3 ^ (1 / 4 : ℝ) + 14 * √2) / π) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) := by
    rw [integral_cos_split_symm (by fun_prop : Continuous φ) α, abs_mul,
      abs_of_pos (one_div_pos.mpr pi_pos)]
    have htri : |((∫ θ in (0 : ℝ)..α, cos (φ θ)) +
        ((∫ θ in α..(π - α), cos (φ θ)) + ∫ θ in (π - α)..π, cos (φ θ)))| ≤
        16 * 3 ^ (1 / 4 : ℝ) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) +
          (10 * √2 * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) +
            4 * √2 * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ))) :=
      (abs_add_le _ _).trans (add_le_add hpiece1 ((abs_add_le _ _).trans
        (add_le_add hpiece2 hpiece3)))
    calc (1 / π) * |((∫ θ in (0 : ℝ)..α, cos (φ θ)) +
          ((∫ θ in α..(π - α), cos (φ θ)) + ∫ θ in (π - α)..π, cos (φ θ)))|
        ≤ (1 / π) * (16 * 3 ^ (1 / 4 : ℝ) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) +
            (10 * √2 * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) +
              4 * √2 * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)))) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = ((16 * 3 ^ (1 / 4 : ℝ) + 14 * √2) / π) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) := by ring
  have htail_bd : |besselJ ν x - (1 / π) * ∫ θ in (0 : ℝ)..π, cos (φ θ)| ≤
      (1 / π) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) := by
    have hsub := abs_besselJ_sub_integral_cos_le hν0 hx0
    have hsum_ge1 : 1 ≤ x + ν := by linarith
    have hd_le_sq : x ^ 2 - ν ^ 2 ≤ (x + ν) ^ 2 := by nlinarith
    have hrpow_le : (x ^ 2 - ν ^ 2) ^ (1 / 4 : ℝ) ≤ x + ν := by
      calc (x ^ 2 - ν ^ 2) ^ (1 / 4 : ℝ)
          ≤ ((x + ν) ^ 2) ^ (1 / 4 : ℝ) :=
            rpow_le_rpow hd.le hd_le_sq (by norm_num)
        _ = (x + ν) ^ (1 / 2 : ℝ) := by
            rw [← rpow_natCast, ← rpow_mul (by linarith)]; congr 1; norm_num
        _ ≤ (x + ν) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hsum_ge1 (by norm_num)
        _ = x + ν := rpow_one _
    have hinv : (x + ν)⁻¹ ≤ (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) := by
      rw [rpow_neg hd.le]
      exact inv_anti₀ (rpow_pos_of_pos hd _) hrpow_le
    calc |besselJ ν x - (1 / π) * ∫ θ in (0 : ℝ)..π, cos (φ θ)|
        ≤ 1 / (π * (x + ν)) := hsub
      _ = (1 / π) * (x + ν)⁻¹ := by rw [one_div, mul_inv, one_div]
      _ ≤ (1 / π) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
  calc |besselJ ν x|
      = |(besselJ ν x - (1 / π) * ∫ θ in (0 : ℝ)..π, cos (φ θ)) +
          (1 / π) * ∫ θ in (0 : ℝ)..π, cos (φ θ)| := by ring_nf
    _ ≤ |besselJ ν x - (1 / π) * ∫ θ in (0 : ℝ)..π, cos (φ θ)| +
          |(1 / π) * ∫ θ in (0 : ℝ)..π, cos (φ θ)| := abs_add_le _ _
    _ ≤ (1 / π) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) +
          ((16 * 3 ^ (1 / 4 : ℝ) + 14 * √2) / π) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) :=
        add_le_add htail_bd hosc_bd
    _ = ((16 * 3 ^ (1 / 4 : ℝ) + 14 * √2 + 1) / π) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) := by ring

/-- Uniform turning-point bound: there exists an absolute constant `C > 0` such that
`|J_ν(x)| ≤ C * (x ^ 2 - ν ^ 2) ^ (-1 / 4)` for all real `1 ≤ ν < x`. -/
theorem abs_besselJ_le_turning :
    ∃ C > 0, ∀ (ν x : ℝ), 1 ≤ ν → ν < x →
      |besselJ ν x| ≤ C * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := abs_besselJ_le_rpow_neg_third
  let C₂ : ℝ := (16 * 3 ^ (1 / 4 : ℝ) + 14 * √2 + 1) / π
  have hC₂ : 0 < C₂ := by positivity
  refine ⟨max (C₁ * 3 ^ (1 / 4 : ℝ)) C₂, lt_max_of_lt_right hC₂, fun ν x hν hνx ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hd_nn : 0 ≤ (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) := rpow_nonneg (by nlinarith) _
  rcases le_or_gt x (ν + ν ^ (1 / 3 : ℝ)) with hnear | hfar
  · calc |besselJ ν x| ≤ C₁ * ν ^ (-(1 / 3 : ℝ)) := hbd₁ ν x hν hx0
      _ ≤ C₁ * (3 ^ (1 / 4 : ℝ) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (rpow_neg_third_le_of_le_add_rpow hν hνx hnear) hC₁.le
      _ = (C₁ * 3 ^ (1 / 4 : ℝ)) * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) := by ring
      _ ≤ max (C₁ * 3 ^ (1 / 4 : ℝ)) C₂ * (x ^ 2 - ν ^ 2) ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hd_nn
  · exact (abs_besselJ_le_turning_far hν hfar).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hd_nn)

/-- Natural-order turning-point bound: there exists an absolute constant `C > 0` such that
`|J_r(x)| ≤ C * (x ^ 2 - r ^ 2) ^ (-1 / 4)` for all integers `r ≥ 1` and all `x > r`. -/
theorem abs_besselJ_natCast_le_turning :
    ∃ C > 0, ∀ (r : ℕ) (x : ℝ), 1 ≤ r → (r : ℝ) < x →
      |besselJ r x| ≤ C * (x ^ 2 - (r : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨C, hC, hbd⟩ := abs_besselJ_le_turning
  exact ⟨C, hC, fun r x hr hx ↦ hbd (r : ℝ) x (Nat.one_le_cast.mpr hr) hx⟩

end Real

end
