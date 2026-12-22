/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.NumberTheory.Bernoulli

import PaperLib.Analysis.SpecialFunctions.LogCosine
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.ZetaValues

/-!
# Bernoulli Trigonometric Series, Even Bernoulli Ratios, and Cusa–Huygens–Kober Bounds

This module establishes three foundational analytic results connecting trigonometric functions and
even-index Bernoulli numbers:

1. Convergent Laurent and Maclaurin expansions on `(0, π)` for `cot x`, `1 / sin x`, `x / sin x`,
   `(x / sin x) ^ 2`, and `cos x / sin x ^ 2` with explicit positive Bernoulli coefficients.
2. Qi's sharp double inequality bounding adjacent even Bernoulli number ratios
   `|B_{2 k + 2}| / |B_{2 k}|` for every `k ≥ 1`.
3. The global Cusa–Huygens inequality `sin x / x < (2 + cos x) / 3` on `ℝ \ {0}`, Kober's
   convex-combination lower bound `2 / π + (1 - 2 / π) * cos x < sin x / x` on `(0, π / 2)`, the
   Bernoulli power series and strict monotonicity of `(x - sin x) / (x ^ 2 * sin x)` on `(0, π)`,
   and the full Jordan–Kober–Cusa–Huygens chain on `(0, π / 2)`.

## Main declarations

* `PaperLib.Real.hasSum_inv_sub_cot`, `PaperLib.Real.cot_eq_inv_sub_tsum_bernoulli`: Bernoulli
  power series for `1 / x - cot x` and Laurent expansion of `cot x` on `(0, π)`.
* `PaperLib.Real.hasSum_inv_sin_sub_inv`, `PaperLib.Real.inv_sin_eq_inv_add_tsum_bernoulli`,
  `PaperLib.Real.hasSum_div_sin_sub_one`, `PaperLib.Real.div_sin_eq_one_add_tsum_bernoulli`:
  Bernoulli power series for `1 / sin x - 1 / x` and `x / sin x` on `(0, π)`.
* `PaperLib.Real.div_sin_sq_eq_neg_sq_mul_deriv_cot`, `PaperLib.Real.hasSum_div_sin_sq_sub_one`,
  `PaperLib.Real.div_sin_sq_eq_one_add_tsum_bernoulli`: derivative identity and Bernoulli
  Maclaurin series for `(x / sin x) ^ 2` on `(0, π)`.
* `PaperLib.Real.cos_div_sin_sq_eq_neg_deriv_inv_sin`,
  `PaperLib.Real.hasSum_inv_sq_sub_cos_div_sin_sq`,
  `PaperLib.Real.cos_div_sin_sq_eq_inv_sq_sub_tsum_bernoulli`: derivative identity and Bernoulli
  Laurent series for `cos x / sin x ^ 2` on `(0, π)`.
* `PaperLib.Real.abs_bernoulli_two_mul_pos`, `PaperLib.Real.abs_bernoulli_even_ratio_bounds`:
  strict positivity of `|B_{2 k}|` and Qi's two-sided ratio bounds for
  `|B_{2 k + 2}| / |B_{2 k}|` (`k ≥ 1`).
* `PaperLib.Real.sin_div_lt_two_add_cos_div_three`, `PaperLib.Real.sinc_lt_two_add_cos_div_three`,
  `PaperLib.Real.two_div_pi_add_cos_lt_sin_div`: global Cusa–Huygens inequality away from `0` and
  Kober's inequality on `(0, π / 2)`.
* `PaperLib.Real.sin_pos_and_lt_self_of_mem_Ioo`, `PaperLib.Real.hasSum_sub_sin_div_sq_mul_sin`,
  `PaperLib.Real.sub_sin_div_sq_mul_sin_eq_tsum_bernoulli`,
  `PaperLib.Real.sub_sin_div_sq_mul_sin_pos`, `PaperLib.Real.strictMonoOn_sub_sin_div_sq_mul_sin`,
  `PaperLib.Real.sq_mul_sin_div_sub_sin_pos`, `PaperLib.Real.strictAntiOn_sq_mul_sin_div_sub_sin`:
  Bernoulli series, positivity, and strict monotonicity of `(x - sin x) / (x ^ 2 * sin x)` and
  its reciprocal on `(0, π)`.
* `PaperLib.Real.jordan_kober_cusa_huygens_chain`: two-sided hierarchy
  `2 / π < 2 / π + (1 - 2 / π) * cos x < sin x / x < (2 + cos x) / 3 < 1` on `(0, π / 2)`.

## References

* Christophe Chesneau, Marko Kostic, Branko Malesevic, Bojan Banjac, Yogesh J. Bagul, *New
  Refinements of Cusa-Huygens inequality*, arXiv:2009.01688 (2020) (source licensed under CC BY
  4.0).
-/

public section

open Filter Finset Real Set
open scoped Nat Topology

namespace PaperLib.Real

/-! ### Five classical Bernoulli trigonometric series on `(0, π)` -/

private noncomputable abbrev cotSeriesCoeff (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * (k + 1)) * |(bernoulli (2 * (k + 1)) : ℝ)| / ((2 * (k + 1)).factorial : ℝ)

private lemma cotSeriesCoeff_nonneg (k : ℕ) : 0 ≤ cotSeriesCoeff k := by
  positivity

private lemma hasSum_cot_mittagLeffler_real {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    HasSum (fun n : ℕ ↦ 2 * u / (((n : ℝ) + 1) ^ 2 - u ^ 2))
      (1 / u - π * cot (π * u)) := by
  have hz : (u : ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have hnu : (n : ℝ) = u := by exact_mod_cast hn
    have hn_pos : (0 : ℤ) < n := by exact_mod_cast (hnu ▸ hu.1 : (0 : ℝ) < (n : ℝ))
    have hn_ge : (1 : ℝ) ≤ u := hnu ▸ by exact_mod_cast (by omega : 1 ≤ n)
    linarith [hu.2]
  have hc : HasSum (fun n : ℕ ↦ 1 / ((u : ℂ) - (n + 1)) + 1 / ((u : ℂ) + (n + 1)))
      ((π : ℂ) * Complex.cot ((π : ℂ) * (u : ℂ)) - 1 / (u : ℂ)) := by
    rw [cot_series_rep' hz]
    exact (summable_cotTerm hz).hasSum
  have hc' : HasSum
      (fun n : ℕ ↦ ((-(2 * u / (((n : ℝ) + 1) ^ 2 - u ^ 2)) : ℝ) : ℂ))
      ((-(1 / u - π * cot (π * u)) : ℝ) : ℂ) := by
    convert hc using 1
    · ext n
      have hsub : u - ((n : ℝ) + 1) ≠ 0 := by linarith [hu.2, Nat.cast_nonneg (α := ℝ) n]
      have hadd : u + ((n : ℝ) + 1) ≠ 0 := by linarith [hu.1, Nat.cast_nonneg (α := ℝ) n]
      have hsq : ((n : ℝ) + 1) ^ 2 - u ^ 2 ≠ 0 := by
        nlinarith [hu.1, hu.2, Nat.cast_nonneg (α := ℝ) n]
      have hreal : -(2 * u / (((n : ℝ) + 1) ^ 2 - u ^ 2)) =
          1 / (u - ((n : ℝ) + 1)) + 1 / (u + ((n : ℝ) + 1)) := by
        field_simp [hsub, hadd, hsq]; ring
      rw [hreal]; push_cast; rfl
    · rw [cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin]
      push_cast; ring
  have hre := (Complex.reCLM.hasSum hc').neg
  simpa only [Complex.reCLM_apply, Complex.ofReal_re, neg_neg] using hre

private lemma hasSum_inv_nat_add_one_even_pow (k : ℕ) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (2 * (k + 1)))
      ((2 : ℝ) ^ (2 * k + 1) * π ^ (2 * (k + 1)) *
        |(bernoulli (2 * (k + 1)) : ℝ)| / ((2 * (k + 1)).factorial : ℝ)) := by
  have hz := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat (by omega : k + 1 ≠ 0))
  rw [Finset.sum_range_one, Nat.cast_zero, zero_pow (by positivity), div_zero, sub_zero] at hz
  convert hz using 1
  · ext n; push_cast; rfl
  · rw [abs_bernoulli_two_mul (k + 1) (Nat.succ_pos k),
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
    ring

private lemma hasSum_cot_geom_term {u : ℝ} (hu : u ∈ Set.Ioo 0 1) (n : ℕ) :
    HasSum (fun k : ℕ ↦ 2 * u ^ (2 * k + 1) / ((n : ℝ) + 1) ^ (2 * (k + 1)))
      (2 * u / (((n : ℝ) + 1) ^ 2 - u ^ 2)) := by
  set a : ℝ := (n : ℝ) + 1
  have ha_pos : 0 < a := by positivity
  have ha_ne : a ≠ 0 := ha_pos.ne'
  have hq_lt : (u / a) ^ 2 < 1 := by
    have h1 : u / a < 1 := (div_lt_one ha_pos).mpr (hu.2.trans_le (by simp [a]))
    have h0 : 0 ≤ u / a := div_nonneg hu.1.le ha_pos.le
    nlinarith
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg (u / a)) hq_lt).mul_left (2 * u / a ^ 2)
  convert hg using 1
  · ext k
    rw [← pow_mul, div_pow, show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_add, pow_one]
    field_simp [ha_ne]
  · have hsq : a ^ 2 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2, Nat.cast_nonneg (α := ℝ) n]
    field_simp [ha_ne, hsq]

/-- Convergent Maclaurin series for `1 / x - cot x` on `(0, π)` in terms of even Bernoulli numbers:
`∑_{k=0}^∞ 2^{2(k+1)} |B_{2(k+1)}| / (2(k+1))! * x^{2k+1} = 1 / x - cot x`. -/
theorem hasSum_inv_sub_cot {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    HasSum
      (fun k : ℕ ↦
        (2 : ℝ) ^ (2 * (k + 1)) * |(bernoulli (2 * (k + 1)) : ℝ)| /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k + 1))
      (1 / x - cot x) := by
  set u : ℝ := x / π with hu_def
  have hu : u ∈ Set.Ioo 0 1 := ⟨div_pos hx.1 pi_pos, (div_lt_one pi_pos).mpr hx.2⟩
  have hpi_u : π * u = x := by rw [hu_def]; exact mul_div_cancel₀ x pi_ne_zero
  have hml : HasSum (fun n : ℕ ↦ 2 * u / (((n : ℝ) + 1) ^ 2 - u ^ 2))
      (π * (1 / x - cot x)) := by
    convert hasSum_cot_mittagLeffler_real hu using 1
    rw [hpi_u, hu_def, one_div_div]
    ring
  have hml_term_nonneg : ∀ n : ℕ, 0 ≤ 2 * u / (((n : ℝ) + 1) ^ 2 - u ^ 2) := fun n ↦
    div_nonneg (by linarith [hu.1]) (by nlinarith [hu.1, hu.2, Nat.cast_nonneg (α := ℝ) n])
  have hinner : ∀ n : ℕ,
      HasSum (fun k : ℕ ↦ 2 * u ^ (2 * k + 1) / ((n : ℝ) + 1) ^ (2 * (k + 1)))
        (2 * u / (((n : ℝ) + 1) ^ 2 - u ^ 2)) := hasSum_cot_geom_term hu
  have houter : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ 2 * u ^ (2 * k + 1) / ((n : ℝ) + 1) ^ (2 * (k + 1)))
        (π * (cotSeriesCoeff k * x ^ (2 * k + 1))) := by
    intro k
    have hz := (hasSum_inv_nat_add_one_even_pow k).mul_left (2 * u ^ (2 * k + 1))
    convert hz using 1
    · ext n; ring
    · simp only [cotSeriesCoeff]
      rw [hu_def, div_pow, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        pow_succ (2 : ℝ) (2 * k + 1), pow_succ π (2 * k + 1)]
      have hpi_pow : π ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ pi_ne_zero
      have hfac_ne : ((2 * k + 1 + 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hpi_pow, hfac_ne]
  have hdbl_nonneg : ∀ n k : ℕ, 0 ≤ 2 * u ^ (2 * k + 1) / ((n : ℝ) + 1) ^ (2 * (k + 1)) :=
    fun n k ↦ by positivity [hu.1]
  have henn :
      ENNReal.ofReal (π * (1 / x - cot x)) =
        ∑' k : ℕ, ENNReal.ofReal (π * (cotSeriesCoeff k * x ^ (2 * k + 1))) := by
    calc
      ENNReal.ofReal (π * (1 / x - cot x))
          = ∑' n : ℕ, ENNReal.ofReal (2 * u / (((n : ℝ) + 1) ^ 2 - u ^ 2)) := by
            rw [← hml.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hml_term_nonneg hml.summable]
      _ = ∑' n : ℕ, ∑' k : ℕ,
            ENNReal.ofReal (2 * u ^ (2 * k + 1) / ((n : ℝ) + 1) ^ (2 * (k + 1))) :=
            tsum_congr fun n ↦ by
              rw [← (hinner n).tsum_eq,
                ENNReal.ofReal_tsum_of_nonneg (hdbl_nonneg n) (hinner n).summable]
      _ = ∑' k : ℕ, ∑' n : ℕ,
            ENNReal.ofReal (2 * u ^ (2 * k + 1) / ((n : ℝ) + 1) ^ (2 * (k + 1))) := tsum_comm
      _ = ∑' k : ℕ, ENNReal.ofReal (π * (cotSeriesCoeff k * x ^ (2 * k + 1))) :=
            tsum_congr fun k ↦ by
              rw [← (houter k).tsum_eq,
                ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hdbl_nonneg n k) (houter k).summable]
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ π * (cotSeriesCoeff k * x ^ (2 * k + 1)) := fun k ↦
    mul_nonneg pi_pos.le (mul_nonneg (cotSeriesCoeff_nonneg k) (by positivity [hx.1]))
  have hsummable : Summable (fun k : ℕ ↦ π * (cotSeriesCoeff k * x ^ (2 * k + 1))) := by
    have hnn : Summable (fun k : ℕ ↦ (π * (cotSeriesCoeff k * x ^ (2 * k + 1))).toNNReal) := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      simpa only [ENNReal.ofReal] using (henn ▸ ENNReal.ofReal_ne_top : _ ≠ ⊤)
    exact (NNReal.summable_coe.mpr hnn).congr fun k ↦ Real.coe_toNNReal _ (hterm_nonneg k)
  have h_lhs_nonneg : 0 ≤ π * (1 / x - cot x) := by
    rw [← hml.tsum_eq]
    exact tsum_nonneg hml_term_nonneg
  have htsum_eq : ∑' k : ℕ, π * (cotSeriesCoeff k * x ^ (2 * k + 1)) =
      π * (1 / x - cot x) := by
    have h1 := ENNReal.ofReal_tsum_of_nonneg hterm_nonneg hsummable
    rw [← henn] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hterm_nonneg) h_lhs_nonneg).mp h1
  have hpi_sum : HasSum (fun k : ℕ ↦ π * (cotSeriesCoeff k * x ^ (2 * k + 1)))
      (π * (1 / x - cot x)) := htsum_eq ▸ hsummable.hasSum
  simpa only [inv_mul_cancel_left₀ pi_ne_zero] using hpi_sum.mul_left π⁻¹

/-- Laurent series expansion of `cot x` on `(0, π)` in terms of even Bernoulli numbers. -/
theorem cot_eq_inv_sub_tsum_bernoulli {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    cot x =
      1 / x -
        ∑' k : ℕ,
          (2 : ℝ) ^ (2 * (k + 1)) * |(bernoulli (2 * (k + 1)) : ℝ)| /
            ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k + 1) := by
  linarith [(hasSum_inv_sub_cot hx).tsum_eq]

private lemma cot_half_sub_cot {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    cot (x / 2) - cot x = 1 / sin x := by
  have hx2 : x / 2 ∈ Set.Ioo 0 (π / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsin2 : sin (x / 2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi hx2.1 (by linarith [hx2.2, pi_pos])).ne'
  have hcos2 : cos (x / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hx2.1, pi_pos], hx2.2⟩).ne'
  have hsx : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    conv_lhs => rw [show x = 2 * (x / 2) by ring, sin_two_mul]
  have hcx : cos x = cos (x / 2) ^ 2 - sin (x / 2) ^ 2 := by
    conv_lhs => rw [show x = 2 * (x / 2) by ring, cos_two_mul']
  have hcs := sin_sq_add_cos_sq (x / 2)
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, hsx, hcx]
  field_simp [hsin2, hcos2]
  linear_combination hcs

/-- Convergent Maclaurin series for `1 / sin x - 1 / x` on `(0, π)` in terms of even Bernoulli
numbers: `∑_{k=0}^∞ 2 (2^{2k+1} - 1) |B_{2(k+1)}| / (2(k+1))! * x^{2k+1} = 1 / sin x - 1 / x`. -/
theorem hasSum_inv_sin_sub_inv {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    HasSum
      (fun k : ℕ ↦
        2 * ((2 : ℝ) ^ (2 * k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k + 1))
      (1 / sin x - 1 / x) := by
  have hx_half : x / 2 ∈ Set.Ioo 0 π := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  have hsub := (hasSum_inv_sub_cot hx).sub (hasSum_inv_sub_cot hx_half)
  convert hsub using 1
  · ext k
    rw [div_pow]
    have h2 : (2 : ℝ) ^ (2 * k + 1) ≠ 0 := by positivity
    have hfac : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := by positivity
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, pow_succ (2 : ℝ) (2 * k + 1)]
    field_simp [h2, hfac]
  · have hcot := cot_half_sub_cot hx
    have hx_ne : x ≠ 0 := hx.1.ne'
    have h2x : 1 / (x / 2) = 2 * (1 / x) := by field_simp [hx_ne]
    rw [h2x]; linarith

/-- Laurent series expansion of `1 / sin x` on `(0, π)` in terms of even Bernoulli numbers. -/
theorem inv_sin_eq_inv_add_tsum_bernoulli {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    1 / sin x =
      1 / x +
        ∑' k : ℕ,
          2 * ((2 : ℝ) ^ (2 * k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
            ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k + 1) := by
  linarith [(hasSum_inv_sin_sub_inv hx).tsum_eq]

/-- Convergent Maclaurin series for `x / sin x - 1` on `(0, π)` in terms of even Bernoulli numbers:
`∑_{k=0}^∞ 2 (2^{2k+1} - 1) |B_{2(k+1)}| / (2(k+1))! * x^{2(k+1)} = x / sin x - 1`. -/
theorem hasSum_div_sin_sub_one {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    HasSum
      (fun k : ℕ ↦
        2 * ((2 : ℝ) ^ (2 * k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)))
      (x / sin x - 1) := by
  convert (hasSum_inv_sin_sub_inv hx).mul_right x using 1
  · ext k
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, pow_succ]; ring
  · have hx_ne : x ≠ 0 := hx.1.ne'
    field_simp [hx_ne]

/-- Maclaurin series expansion of `x / sin x` on `(0, π)` in terms of even Bernoulli numbers. -/
theorem div_sin_eq_one_add_tsum_bernoulli {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    x / sin x =
      1 +
        ∑' k : ℕ,
          2 * ((2 : ℝ) ^ (2 * k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
            ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)) := by
  linarith [(hasSum_div_sin_sub_one hx).tsum_eq]

private lemma hasDerivAt_cot_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    HasDerivAt cot (-1 / sin x ^ 2) x := by
  have hsin : sin x ≠ 0 := (sin_pos_of_mem_Ioo hx).ne'
  have heq : cot = fun t : ℝ ↦ cos t / sin t := funext cot_eq_cos_div_sin
  rw [heq]
  refine ((hasDerivAt_cos x).div (hasDerivAt_sin x) hsin).congr_deriv ?_
  have hcs := sin_sq_add_cos_sq x
  field_simp [hsin]
  linear_combination -hcs

/-- On `(0, π)`, `(x / sin x) ^ 2` equals `-x ^ 2 * deriv cot x`. -/
theorem div_sin_sq_eq_neg_sq_mul_deriv_cot {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    (x / sin x) ^ 2 = -x ^ 2 * deriv cot x := by
  rw [(hasDerivAt_cot_of_mem_Ioo hx).deriv, div_pow]
  ring

private lemma one_add_nat_mul_le_pow {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn_nn : 0 ≤ (n : ℝ) * δ ^ 2 := by positivity
    push_cast
    rw [pow_succ]
    nlinarith

private lemma hasSum_inv_sin_sq_sub_inv_sq {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    HasSum
      (fun k : ℕ ↦
        (2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k))
      (1 / sin x ^ 2 - 1 / x ^ 2) := by
  set r : ℝ := (x + π) / 2 with hr_def
  set r' : ℝ := (r + π) / 2 with hr'_def
  have hxr : x < r := by linarith [hx.2, hr_def]
  have hrr' : r < r' := by linarith [hx.2, hr_def, hr'_def]
  have hr'pi : r' < π := by linarith [hx.2, hr_def, hr'_def]
  have hr_pos : 0 < r := by linarith [hx.1, hx.2, hr_def]
  have hr'_pos : 0 < r' := by linarith [hx.1, hx.2, hr_def, hr'_def]
  let g : ℕ → ℝ → ℝ := fun k z ↦ cotSeriesCoeff k * z ^ (2 * k + 1)
  let g' : ℕ → ℝ → ℝ := fun k z ↦ cotSeriesCoeff k * (2 * (k : ℝ) + 1) * z ^ (2 * k)
  have hg_deriv : ∀ k : ℕ, ∀ y ∈ Set.Ioo 0 r, HasDerivAt (g k) (g' k y) y := by
    intro k y _
    refine ((hasDerivAt_pow (2 * k + 1) y).const_mul (cotSeriesCoeff k)).congr_deriv ?_
    push_cast; ring
  let δ : ℝ := r' / r - 1
  have hδ_pos : 0 < δ := sub_pos.mpr ((one_lt_div hr_pos).mpr hrr')
  let M : ℝ := max 1 (1 / δ)
  have hM_ge_one : 1 ≤ M := le_max_left 1 (1 / δ)
  have hM_mul : 1 ≤ M * δ := by
    have h1 : 1 / δ ≤ M := le_max_right 1 (1 / δ)
    have h2 := mul_le_mul_of_nonneg_right h1 hδ_pos.le
    rwa [one_div_mul_cancel hδ_pos.ne'] at h2
  have hg'_bound : ∀ k : ℕ, ∀ y ∈ Set.Ioo 0 r,
      ‖g' k y‖ ≤ (M / r') * (cotSeriesCoeff k * r' ^ (2 * k + 1)) := by
    intro k y hy
    have h_nonneg : 0 ≤ g' k y := by
      have := cotSeriesCoeff_nonneg k
      positivity [hy.1]
    rw [Real.norm_eq_abs, abs_of_nonneg h_nonneg]
    have hy_pow : y ^ (2 * k) ≤ r ^ (2 * k) := pow_le_pow_left₀ hy.1.le hy.2.le (2 * k)
    have hbern : 1 + (2 * (k : ℝ)) * δ ≤ (r' / r) ^ (2 * k) := by
      have hb := one_add_nat_mul_le_pow hδ_pos.le (2 * k)
      rw [Nat.cast_mul, Nat.cast_ofNat, show 1 + δ = r' / r by simp [δ]] at hb
      exact hb
    have hlin : 2 * (k : ℝ) + 1 ≤ M * (1 + 2 * (k : ℝ) * δ) := by
      have : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
      nlinarith
    have hdeg_r : (2 * (k : ℝ) + 1) * r ^ (2 * k) ≤ M * r' ^ (2 * k) := by
      calc
        (2 * (k : ℝ) + 1) * r ^ (2 * k)
            ≤ M * (1 + 2 * (k : ℝ) * δ) * r ^ (2 * k) :=
              mul_le_mul_of_nonneg_right hlin (by positivity)
        _ = M * ((1 + 2 * (k : ℝ) * δ) * r ^ (2 * k)) := by ring
        _ ≤ M * ((r' / r) ^ (2 * k) * r ^ (2 * k)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hbern (by positivity)) (by linarith)
        _ = M * r' ^ (2 * k) := by
              rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hr_pos.ne')]
    have hdeg_y : (2 * (k : ℝ) + 1) * y ^ (2 * k) ≤ (M / r') * r' ^ (2 * k + 1) := by
      calc
        (2 * (k : ℝ) + 1) * y ^ (2 * k)
            ≤ (2 * (k : ℝ) + 1) * r ^ (2 * k) :=
              mul_le_mul_of_nonneg_left hy_pow (by positivity)
        _ ≤ M * r' ^ (2 * k) := hdeg_r
        _ = (M / r') * r' ^ (2 * k + 1) := by
              rw [pow_succ]; field_simp [hr'_pos.ne']
    calc
      g' k y = cotSeriesCoeff k * ((2 * (k : ℝ) + 1) * y ^ (2 * k)) := by simp only [g']; ring
      _ ≤ cotSeriesCoeff k * ((M / r') * r' ^ (2 * k + 1)) :=
            mul_le_mul_of_nonneg_left hdeg_y (cotSeriesCoeff_nonneg k)
      _ = (M / r') * (cotSeriesCoeff k * r' ^ (2 * k + 1)) := by ring
  have hu_sum : Summable (fun k : ℕ ↦ (M / r') * (cotSeriesCoeff k * r' ^ (2 * k + 1))) :=
    (hasSum_inv_sub_cot ⟨hr'_pos, hr'pi⟩).summable.mul_left (M / r')
  have hx_mem : x ∈ Set.Ioo 0 r := ⟨hx.1, hxr⟩
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg'_bound hx_mem (hasSum_inv_sub_cot hx).summable hx_mem
  have heq_nhds : (fun z : ℝ ↦ 1 / z - cot z) =ᶠ[𝓝 x] fun z : ℝ ↦ ∑' k : ℕ, g k z := by
    filter_upwards [Ioo_mem_nhds hx.1 hxr] with z hz
    exact (hasSum_inv_sub_cot ⟨hz.1, hz.2.trans (hrr'.trans hr'pi)⟩).tsum_eq.symm
  have hd_rhs : HasDerivAt (fun z : ℝ ↦ 1 / z - cot z) (1 / sin x ^ 2 - 1 / x ^ 2) x := by
    have hd_inv : HasDerivAt (fun z : ℝ ↦ 1 / z) (-1 / x ^ 2) x :=
      ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id' x) hx.1.ne').congr_deriv (by ring)
    exact (hd_inv.sub (hasDerivAt_cot_of_mem_Ioo hx)).congr_deriv (by ring)
  have htsum_val : ∑' k : ℕ, g' k x = 1 / sin x ^ 2 - 1 / x ^ 2 :=
    (hd_tsum.congr_of_eventuallyEq heq_nhds).unique hd_rhs
  have hg'_sum : Summable (fun k : ℕ ↦ g' k x) :=
    Summable.of_nonneg_of_le
      (fun k ↦ by have := cotSeriesCoeff_nonneg k; positivity [hx.1])
      (fun k ↦ by
        have hb := hg'_bound k x hx_mem
        rwa [Real.norm_eq_abs, abs_of_nonneg
          (by have := cotSeriesCoeff_nonneg k; positivity [hx.1])] at hb)
      hu_sum
  refine (htsum_val ▸ hg'_sum.hasSum).congr_fun fun k ↦ ?_
  simp only [g', cotSeriesCoeff]; ring

/-- Convergent Maclaurin series for `(x / sin x) ^ 2 - 1` on `(0, π)` in terms of even Bernoulli
numbers:
`∑_{k=0}^∞ 2^{2(k+1)} (2k + 1) |B_{2(k+1)}| / (2(k+1))! * x^{2(k+1)} = (x / sin x)^2 - 1`. -/
theorem hasSum_div_sin_sq_sub_one {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    HasSum
      (fun k : ℕ ↦
        (2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)))
      ((x / sin x) ^ 2 - 1) := by
  convert (hasSum_inv_sin_sq_sub_inv_sq hx).mul_right (x ^ 2) using 1
  · ext k
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
  · have hx_ne : x ≠ 0 := hx.1.ne'
    rw [div_pow]; field_simp [hx_ne]

/-- Maclaurin series expansion of `(x / sin x) ^ 2` on `(0, π)` in terms of even Bernoulli
numbers. -/
theorem div_sin_sq_eq_one_add_tsum_bernoulli {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    (x / sin x) ^ 2 =
      1 +
        ∑' k : ℕ,
          (2 : ℝ) ^ (2 * (k + 1)) * (2 * (k : ℝ) + 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
            ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * (k + 1)) := by
  linarith [(hasSum_div_sin_sq_sub_one hx).tsum_eq]

private lemma hasDerivAt_inv_sin_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    HasDerivAt (fun t : ℝ ↦ 1 / sin t) (-cos x / sin x ^ 2) x := by
  have hsin : sin x ≠ 0 := (sin_pos_of_mem_Ioo hx).ne'
  exact ((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_sin x) hsin).congr_deriv (by ring)

/-- On `(0, π)`, `cos x / sin x ^ 2` equals `-deriv (fun t ↦ 1 / sin t) x`. -/
theorem cos_div_sin_sq_eq_neg_deriv_inv_sin {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    cos x / sin x ^ 2 = -deriv (fun t : ℝ ↦ 1 / sin t) x := by
  rw [(hasDerivAt_inv_sin_of_mem_Ioo hx).deriv]
  ring

private lemma cos_div_sin_sq_eq_half_sub {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    cos x / sin x ^ 2 = 1 / (2 * sin (x / 2) ^ 2) - 1 / sin x ^ 2 := by
  have hx2 : x / 2 ∈ Set.Ioo 0 (π / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsin2 : sin (x / 2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi hx2.1 (by linarith [hx2.2, pi_pos])).ne'
  have hcos2 : cos (x / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hx2.1, pi_pos], hx2.2⟩).ne'
  have hsx : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    conv_lhs => rw [show x = 2 * (x / 2) by ring, sin_two_mul]
  have hcx : cos x = 2 * cos (x / 2) ^ 2 - 1 := by
    conv_lhs => rw [show x = 2 * (x / 2) by ring, cos_two_mul]
  rw [hsx, hcx]
  field_simp [hsin2, hcos2]

/-- Convergent Maclaurin series for `1 / x ^ 2 - cos x / sin x ^ 2` on `(0, π)` in terms of even
Bernoulli numbers:
`∑_{k=0}^∞ (2k + 1) (2^{2(k+1)} - 2) |B_{2(k+1)}| / (2(k+1))! * x^{2k} = 1/x^2 - cos x / sin^2 x`.
-/
theorem hasSum_inv_sq_sub_cos_div_sin_sq {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    HasSum
      (fun k : ℕ ↦
        (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 2) * |(bernoulli (2 * (k + 1)) : ℝ)| /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k))
      (1 / x ^ 2 - cos x / sin x ^ 2) := by
  have hx_half : x / 2 ∈ Set.Ioo 0 π := ⟨by linarith [hx.1], by linarith [hx.1, hx.2]⟩
  have hdiff := (hasSum_inv_sin_sq_sub_inv_sq hx).sub
    ((hasSum_inv_sin_sq_sub_inv_sq hx_half).mul_left (1 / 2))
  convert hdiff using 1
  · ext k
    rw [div_pow]
    have h2 : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
    have hfac : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := by positivity
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add (2 : ℝ) (2 * k) 2]
    field_simp [h2, hfac]
  · rw [cos_div_sin_sq_eq_half_sub hx]
    have hx_ne : x ≠ 0 := hx.1.ne'
    have hhalf_sq : (1 / 2 : ℝ) * (1 / (x / 2) ^ 2) = 2 * (1 / x ^ 2) := by field_simp [hx_ne]
    have hhalf_sin : (1 / 2 : ℝ) * (1 / sin (x / 2) ^ 2) = 1 / (2 * sin (x / 2) ^ 2) := by ring
    rw [mul_sub, hhalf_sin, hhalf_sq]; linarith

/-- Laurent series expansion of `cos x / sin x ^ 2` on `(0, π)` in terms of even Bernoulli
numbers. -/
theorem cos_div_sin_sq_eq_inv_sq_sub_tsum_bernoulli {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    cos x / sin x ^ 2 =
      1 / x ^ 2 -
        ∑' k : ℕ,
          (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ (2 * (k + 1)) - 2) * |(bernoulli (2 * (k + 1)) : ℝ)| /
            ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k) := by
  linarith [(hasSum_inv_sq_sub_cos_div_sin_sq hx).tsum_eq]

/-! ### Qi's double inequality for neighbouring even Bernoulli numbers -/

/-- Every even-index Bernoulli number `B_{2 k}` with `k ≥ 1` is nonzero: `0 < |B_{2 k}|`. -/
theorem abs_bernoulli_two_mul_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < |(bernoulli (2 * k) : ℝ)| := by
  have h := hasSum_inv_odd_pow k hk
  have h0 : ((2 * ((0 : ℕ) : ℝ) + 1) ^ (2 * k))⁻¹ ≤
      ((4 : ℝ) ^ k - 1) * |(bernoulli (2 * k) : ℝ)| * π ^ (2 * k) /
        (2 * ((2 * k).factorial : ℝ)) := by
    rw [← h.tsum_eq]
    exact h.summable.le_tsum 0 fun j _ ↦ by positivity
  have hpos_rhs : 0 < ((4 : ℝ) ^ k - 1) * |(bernoulli (2 * k) : ℝ)| * π ^ (2 * k) /
      (2 * ((2 * k).factorial : ℝ)) := lt_of_lt_of_le (by norm_num) h0
  have h4 : 0 < (4 : ℝ) ^ k - 1 := by
    have : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  have hfac : 0 < ((4 : ℝ) ^ k - 1) * π ^ (2 * k) / (2 * ((2 * k).factorial : ℝ)) := by
    positivity [pi_pos]
  rw [show ((4 : ℝ) ^ k - 1) * |(bernoulli (2 * k) : ℝ)| * π ^ (2 * k) /
        (2 * ((2 * k).factorial : ℝ)) =
      |(bernoulli (2 * k) : ℝ)| *
        (((4 : ℝ) ^ k - 1) * π ^ (2 * k) / (2 * ((2 * k).factorial : ℝ))) by ring] at hpos_rhs
  exact pos_of_mul_pos_left hpos_rhs hfac.le

private lemma hasSum_even_sub_odd_tail {m : ℕ} (hm : 1 ≤ m) :
    HasSum
      (fun r : ℕ ↦ 1 / (2 * (r : ℝ) + 2) ^ (2 * m) - 1 / (2 * (r : ℝ) + 3) ^ (2 * m))
      (1 - ((2 : ℝ) ^ (2 * m - 1) - 1) * π ^ (2 * m) *
        |(bernoulli (2 * m) : ℝ)| / ((2 * m).factorial : ℝ)) := by
  have hz := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat (by omega : m ≠ 0))
  rw [Finset.sum_range_one, Nat.cast_zero, zero_pow (by omega), div_zero, sub_zero] at hz
  have heven : HasSum (fun r : ℕ ↦ 1 / (2 * (r : ℝ) + 2) ^ (2 * m))
      (π ^ (2 * m) * |(bernoulli (2 * m) : ℝ)| / (2 * ((2 * m).factorial : ℝ))) := by
    convert hz.mul_left (((2 : ℝ) ^ (2 * m))⁻¹) using 1
    · ext r
      push_cast
      rw [show 2 * (r : ℝ) + 2 = 2 * ((r : ℝ) + 1) by ring, mul_pow]
      field_simp
    · rw [abs_bernoulli_two_mul m hm]
      have h2pow : (2 : ℝ) ^ (2 * m - 1) = (2 : ℝ) ^ (2 * m) / 2 := by
        rw [eq_div_iff (two_ne_zero' ℝ), ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
      have h2ne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
      have hfacne : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
      rw [h2pow]
      field_simp [h2ne, hfacne]
  have hodd := (hasSum_nat_add_iff' 1).mpr (hasSum_inv_odd_pow m hm)
  rw [Finset.sum_range_one, Nat.cast_zero] at hodd
  have hodd' : HasSum (fun r : ℕ ↦ 1 / (2 * (r : ℝ) + 3) ^ (2 * m))
      (((4 : ℝ) ^ m - 1) * |(bernoulli (2 * m) : ℝ)| * π ^ (2 * m) /
        (2 * ((2 * m).factorial : ℝ)) - 1) := by
    convert hodd using 1
    · ext r
      push_cast; rw [one_div]; ring_nf
    · norm_num
  convert heven.sub hodd' using 1
  have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
  have h2split : (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * m), pow_succ']
  have hfacne : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
  rw [h4, h2split]
  field_simp [hfacne]; ring

private lemma inv_pow_pair_diff_strictAnti {a : ℝ} (ha : 2 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    1 / a ^ (2 * (k + 1)) - 1 / (a + 1) ^ (2 * (k + 1)) <
      1 / a ^ (2 * k) - 1 / (a + 1) ^ (2 * k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hb : 0 ≤ a - 2 := by linarith
  set b : ℝ := a - 2
  have ha_eq : a = b + 2 := by simp [b]
  have hbase : ((a + 1) ^ 2 - 1) * a ^ 4 < (a ^ 2 - 1) * (a + 1) ^ 4 := by
    suffices 0 < (a ^ 2 - 1) * (a + 1) ^ 4 - ((a + 1) ^ 2 - 1) * a ^ 4 by linarith
    rw [ha_eq, show ((b + 2) ^ 2 - 1) * (b + 2 + 1) ^ 4 -
          (((b + 2 + 1) ^ 2 - 1) * (b + 2) ^ 4) =
        2 * b ^ 5 + 25 * b ^ 4 + 120 * b ^ 3 + 275 * b ^ 2 + 296 * b + 115 by ring]
    positivity
  have hstep : ((a + 1) ^ 2 - 1) * a ^ (2 * (1 + m + 1)) <
      (a ^ 2 - 1) * (a + 1) ^ (2 * (1 + m + 1)) := by
    rw [show 2 * (1 + m + 1) = 4 + 2 * m by omega, pow_add, pow_add]
    calc
      ((a + 1) ^ 2 - 1) * (a ^ 4 * a ^ (2 * m))
          = (((a + 1) ^ 2 - 1) * a ^ 4) * a ^ (2 * m) := by ring
      _ < ((a ^ 2 - 1) * (a + 1) ^ 4) * a ^ (2 * m) :=
            mul_lt_mul_of_pos_right hbase (by positivity)
      _ ≤ ((a ^ 2 - 1) * (a + 1) ^ 4) * (a + 1) ^ (2 * m) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith) (by linarith) (2 * m))
              (by nlinarith)
      _ = (a ^ 2 - 1) * ((a + 1) ^ 4 * (a + 1) ^ (2 * m)) := by ring
  have ha_pos : 0 < a ^ (2 * (1 + m + 1)) := by positivity
  have ha1_pos : 0 < (a + 1) ^ (2 * (1 + m + 1)) := by positivity
  have hdiv : ((a + 1) ^ 2 - 1) / (a + 1) ^ (2 * (1 + m + 1)) <
      (a ^ 2 - 1) / a ^ (2 * (1 + m + 1)) := by
    rwa [div_lt_div_iff₀ ha1_pos ha_pos]
  have hrew : ∀ t : ℝ, t ≠ 0 →
      (t ^ 2 - 1) / t ^ (2 * (1 + m + 1)) =
        1 / t ^ (2 * (1 + m)) - 1 / t ^ (2 * (1 + m + 1)) := by
    intro t ht
    rw [show 2 * (1 + m + 1) = 2 * (1 + m) + 2 by omega, pow_add]
    field_simp [ht]
  rw [hrew (a + 1) (by linarith), hrew a (by linarith)] at hdiv
  linarith

/-- Qi's sharp double inequality for the ratio of adjacent even Bernoulli numbers: for every
`k ≥ 1`,
`(2^{2k-1} - 1) / (2^{2k+1} - 1) * (2k + 1)(2k + 2) / π^2 < |B_{2k+2}| / |B_{2k}|` and
`|B_{2k+2}| / |B_{2k}| < (2^{2k} - 1) / (2^{2k+2} - 1) * (2k + 1)(2k + 2) / π^2`. -/
theorem abs_bernoulli_even_ratio_bounds {k : ℕ} (hk : 1 ≤ k) :
    ((2 : ℝ) ^ (2 * k - 1) - 1) / ((2 : ℝ) ^ (2 * k + 1) - 1) *
        ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) / π ^ 2) <
      |(bernoulli (2 * k + 2) : ℝ)| / |(bernoulli (2 * k) : ℝ)| ∧
    |(bernoulli (2 * k + 2) : ℝ)| / |(bernoulli (2 * k) : ℝ)| <
      ((2 : ℝ) ^ (2 * k) - 1) / ((2 : ℝ) ^ (2 * k + 2) - 1) *
        ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) / π ^ 2) := by
  have hBk_pos : 0 < |(bernoulli (2 * k) : ℝ)| := abs_bernoulli_two_mul_pos hk
  have hfac_step : ((2 * k + 2).factorial : ℝ) =
      (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
    rw [Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k)]
    push_cast; ring
  have hfac_pos : 0 < ((2 * k).factorial : ℝ) := by positivity
  have hpi_pow_pos : 0 < π ^ (2 * k) := by positivity [pi_pos]
  have hpi_sq_pos : 0 < π ^ 2 := by positivity [pi_pos]
  constructor
  · have htail_k1 := hasSum_even_sub_odd_tail (by omega : 1 ≤ k + 1)
    have htail_k := hasSum_even_sub_odd_tail hk
    have hterm_lt : ∀ r : ℕ,
        1 / (2 * (r : ℝ) + 2) ^ (2 * (k + 1)) - 1 / (2 * (r : ℝ) + 3) ^ (2 * (k + 1)) <
          1 / (2 * (r : ℝ) + 2) ^ (2 * k) - 1 / (2 * (r : ℝ) + 3) ^ (2 * k) := by
      intro r
      have ha : 2 ≤ 2 * (r : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) r]
      simpa only [show 2 * (r : ℝ) + 2 + 1 = 2 * (r : ℝ) + 3 by ring] using
        inv_pow_pair_diff_strictAnti ha hk
    have hsum_lt := hasSum_lt (fun r ↦ (hterm_lt r).le) (hterm_lt 0) htail_k1 htail_k
    have heta_lt :
        ((2 : ℝ) ^ (2 * k - 1) - 1) * π ^ (2 * k) *
          |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) <
        ((2 : ℝ) ^ (2 * k + 1) - 1) * π ^ (2 * k + 2) *
          |(bernoulli (2 * k + 2) : ℝ)| / ((2 * k + 2).factorial : ℝ) := by
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
        show 2 * (k + 1) = 2 * k + 2 by omega] at hsum_lt
      linarith
    have h2k1_pos : 0 < (2 : ℝ) ^ (2 * k + 1) - 1 := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 * k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [hfac_step, pow_add π (2 * k) 2] at heta_lt
    rw [div_mul_div_comm, lt_div_iff₀ hBk_pos, div_mul_eq_mul_div,
      div_lt_iff₀ (mul_pos h2k1_pos hpi_sq_pos)]
    have h_clear :
        ((2 : ℝ) ^ (2 * k - 1) - 1) * ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) *
          |(bernoulli (2 * k) : ℝ)| * (π ^ (2 * k) / ((2 * k).factorial : ℝ)) <
        |(bernoulli (2 * k + 2) : ℝ)| * (((2 : ℝ) ^ (2 * k + 1) - 1) * π ^ 2) *
          (π ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
      have hmul := mul_lt_mul_of_pos_right heta_lt
        (show 0 < (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) by positivity)
      have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 := hfac_pos.ne'
      have hstep1 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      have hstep2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      convert hmul using 1 <;> field_simp [hfac_ne, hstep1, hstep2]
    exact lt_of_mul_lt_mul_right h_clear (div_pos hpi_pow_pos hfac_pos).le
  · have hodd_k1 := hasSum_inv_odd_pow (k + 1) (by omega)
    have hodd_k := hasSum_inv_odd_pow k hk
    have hle : ∀ j : ℕ, ((2 * (j : ℝ) + 1) ^ (2 * (k + 1)))⁻¹ ≤
        ((2 * (j : ℝ) + 1) ^ (2 * k))⁻¹ := fun j ↦
      inv_anti₀ (by positivity)
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (by omega))
    have hlt1 : ((2 * ((1 : ℕ) : ℝ) + 1) ^ (2 * (k + 1)))⁻¹ <
        ((2 * ((1 : ℕ) : ℝ) + 1) ^ (2 * k))⁻¹ :=
      inv_strictAnti₀ (by positivity)
        (pow_lt_pow_right₀ (by norm_num) (by omega : 2 * k < 2 * (k + 1)))
    have hO_lt := hasSum_lt hle hlt1 hodd_k1 hodd_k
    have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by rw [pow_mul]; norm_num
    have h4k1 : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (2 * k + 2) := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, pow_mul]; norm_num
    rw [h4k, h4k1, show 2 * (k + 1) = 2 * k + 2 by omega,
      hfac_step, pow_add π (2 * k) 2] at hO_lt
    have h2k2_pos : 0 < (2 : ℝ) ^ (2 * k + 2) - 1 := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 * k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [div_mul_div_comm, div_lt_iff₀ hBk_pos, div_mul_eq_mul_div,
      lt_div_iff₀ (mul_pos h2k2_pos hpi_sq_pos)]
    have h_clear :
        |(bernoulli (2 * k + 2) : ℝ)| * (((2 : ℝ) ^ (2 * k + 2) - 1) * π ^ 2) *
          (π ^ (2 * k) / (2 * ((2 * k).factorial : ℝ))) <
        ((2 : ℝ) ^ (2 * k) - 1) * ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) *
          |(bernoulli (2 * k) : ℝ)| * (π ^ (2 * k) / (2 * ((2 * k).factorial : ℝ))) := by
      have hmul := mul_lt_mul_of_pos_right hO_lt
        (show 0 < (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) by positivity)
      have hfac_ne : ((2 * k).factorial : ℝ) ≠ 0 := hfac_pos.ne'
      have hstep1 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
      have hstep2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      convert hmul using 1 <;> field_simp [hfac_ne, hstep1, hstep2]
    exact lt_of_mul_lt_mul_right h_clear (by positivity [pi_pos])

/-! ### Global Cusa–Huygens and Kober trigonometric inequalities -/

/-- Global Cusa–Huygens inequality: for every nonzero real number `x`,
`sin x / x < (2 + cos x) / 3`. -/
theorem sin_div_lt_two_add_cos_div_three {x : ℝ} (hx : x ≠ 0) :
    sin x / x < (2 + cos x) / 3 := by
  wlog hx_pos : 0 < x generalizing x
  · have hnx_pos : 0 < -x := by
      rcases lt_trichotomy x 0 with hneg | rfl | hpos
      · linarith
      · exact absurd rfl hx
      · exact absurd hpos hx_pos
    simpa only [sin_neg, cos_neg, neg_div_neg_eq] using this (neg_ne_zero.mpr hx) hnx_pos
  rcases le_or_gt x π with hx_le_pi | hx_gt_pi
  · let h2 : ℝ → ℝ := fun t ↦ sin t - t * cos t
    have hh2_mono : StrictMonoOn h2 (Set.Icc 0 π) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 π) (by fun_prop) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt h2 (t * sin t) t :=
        ((hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t))).congr_deriv (by ring)
      rw [hd.deriv]
      exact mul_pos ht.1 (sin_pos_of_mem_Ioo ht)
    let h1 : ℝ → ℝ := fun t ↦ 2 - 2 * cos t - t * sin t
    have hh1_mono : StrictMonoOn h1 (Set.Icc 0 π) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 π) (by fun_prop) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt h1 (h2 t) t :=
        (((hasDerivAt_const t (2 : ℝ)).sub ((hasDerivAt_cos t).const_mul 2)).sub
          ((hasDerivAt_id' t).mul (hasDerivAt_sin t))).congr_deriv (by simp only [h2]; ring)
      rw [hd.deriv]
      have h0 : h2 0 < h2 t :=
        hh2_mono (left_mem_Icc.mpr pi_pos.le) ⟨ht.1.le, ht.2.le⟩ ht.1
      simpa [h2] using h0
    let h0 : ℝ → ℝ := fun t ↦ t * (2 + cos t) - 3 * sin t
    have hh0_mono : StrictMonoOn h0 (Set.Icc 0 π) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 π) (by fun_prop) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt h0 (h1 t) t :=
        (((hasDerivAt_id' t).mul ((hasDerivAt_cos t).const_add 2)).sub
          ((hasDerivAt_sin t).const_mul 3)).congr_deriv (by simp only [h1]; ring)
      rw [hd.deriv]
      have hpos : h1 0 < h1 t :=
        hh1_mono (left_mem_Icc.mpr pi_pos.le) ⟨ht.1.le, ht.2.le⟩ ht.1
      simpa [h1] using hpos
    have hx_pos_h0 : h0 0 < h0 x :=
      hh0_mono (left_mem_Icc.mpr pi_pos.le) ⟨hx_pos.le, hx_le_pi⟩ hx_pos
    simp only [h0, zero_mul, sin_zero, mul_zero, sub_zero] at hx_pos_h0
    rw [div_lt_div_iff₀ hx_pos (by norm_num)]
    linarith
  · calc
      sin x / x ≤ 1 / x := div_le_div_of_nonneg_right (sin_le_one x) hx_pos.le
      _ < 1 / π := one_div_lt_one_div_of_lt pi_pos hx_gt_pi
      _ < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) pi_gt_three
      _ ≤ (2 + cos x) / 3 := by linarith [neg_one_le_cos x]

/-- Global Cusa–Huygens inequality in `Real.sinc` form: for every `x ≠ 0`,
`sinc x < (2 + cos x) / 3`. -/
theorem sinc_lt_two_add_cos_div_three {x : ℝ} (hx : x ≠ 0) :
    sinc x < (2 + cos x) / 3 := by
  rw [sinc_of_ne_zero hx]
  exact sin_div_lt_two_add_cos_div_three hx

/-- Kober's sharp convex-combination lower bound on `(0, π / 2)`:
`2 / π + (1 - 2 / π) * cos x < sin x / x`. -/
theorem two_div_pi_add_cos_lt_sin_div {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    2 / π + (1 - 2 / π) * cos x < sin x / x := by
  let k : ℝ → ℝ := fun t ↦ π * sin t - 2 * t - (π - 2) * t * cos t
  let g : ℝ → ℝ := fun t ↦ (π - 2) * t - 2 * tan (t / 2)
  let g' : ℝ → ℝ := fun t ↦ (π - 2) - 1 / cos (t / 2) ^ 2
  have hcos_half_pos : ∀ t ∈ Set.Icc 0 (π / 2), 0 < cos (t / 2) := fun t ht ↦
    cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], by linarith [ht.2, pi_pos]⟩
  have hk_deriv : ∀ t ∈ Set.Icc 0 (π / 2), HasDerivAt k (sin t * g t) t := by
    intro t ht
    have hc_ne : cos (t / 2) ≠ 0 := (hcos_half_pos t ht).ne'
    have hd_prod : HasDerivAt (fun s : ℝ ↦ (π - 2) * s * cos s)
        ((π - 2) * (cos t - t * sin t)) t := by
      have heq : (fun s : ℝ ↦ (π - 2) * s * cos s) = fun s : ℝ ↦ (π - 2) * (s * cos s) :=
        funext fun s ↦ mul_assoc _ _ _
      rw [heq]
      exact (((hasDerivAt_id' t).mul (hasDerivAt_cos t)).const_mul (π - 2)).congr_deriv (by ring)
    have hd : HasDerivAt k (π * cos t - 2 - (π - 2) * (cos t - t * sin t)) t :=
      ((((hasDerivAt_sin t).const_mul π).sub ((hasDerivAt_id' t).const_mul 2)).sub
        hd_prod).congr_deriv (by ring)
    refine hd.congr_deriv ?_
    have hs : sin t = 2 * sin (t / 2) * cos (t / 2) := by
      conv_lhs => rw [show t = 2 * (t / 2) by ring, sin_two_mul]
    have hc : cos t = 1 - 2 * sin (t / 2) ^ 2 := by
      have hc' : cos t = cos (t / 2) ^ 2 - sin (t / 2) ^ 2 := by
        conv_lhs => rw [show t = 2 * (t / 2) by ring, cos_two_mul']
      linear_combination hc' + sin_sq_add_cos_sq (t / 2)
    simp only [g, tan_eq_sin_div_cos]
    rw [hs, hc]
    field_simp [hc_ne]; ring
  have hg_deriv : ∀ t ∈ Set.Icc 0 (π / 2), HasDerivAt g (g' t) t := by
    intro t ht
    have hc_ne : cos (t / 2) ≠ 0 := (hcos_half_pos t ht).ne'
    have htan : HasDerivAt (fun s : ℝ ↦ tan (s / 2))
        ((1 / cos (t / 2) ^ 2) * (1 / 2)) t := by
      have heq : (fun s : ℝ ↦ tan (s / 2)) = fun s : ℝ ↦ sin (s / 2) / cos (s / 2) :=
        funext fun s ↦ tan_eq_sin_div_cos (s / 2)
      rw [heq]
      have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id' t).div_const 2
      refine (hhalf.sin.div hhalf.cos hc_ne).congr_deriv ?_
      have hcs := sin_sq_add_cos_sq (t / 2)
      field_simp [hc_ne]
      linear_combination hcs
    exact (((hasDerivAt_id' t).const_mul (π - 2)).sub (htan.const_mul 2)).congr_deriv
      (by simp only [g']; ring)
  have hg'_anti : StrictAntiOn g' (Set.Icc 0 (π / 2)) := by
    intro u hu v hv huv
    simp only [g']
    have hcv := hcos_half_pos v hv
    have hcos_lt : cos (v / 2) < cos (u / 2) :=
      strictAntiOn_cos ⟨by linarith [hu.1], by linarith [hu.2, pi_pos]⟩
        ⟨by linarith [hv.1], by linarith [hv.2, pi_pos]⟩ (by linarith)
    have hsq_lt : cos (v / 2) ^ 2 < cos (u / 2) ^ 2 :=
      pow_lt_pow_left₀ hcos_lt hcv.le (by decide)
    have hinv_lt : 1 / cos (u / 2) ^ 2 < 1 / cos (v / 2) ^ 2 :=
      one_div_lt_one_div_of_lt (sq_pos_of_pos hcv) hsq_lt
    linarith
  have hk0 : k 0 = 0 := by simp [k]
  have hk_pi2 : k (π / 2) = 0 := by simp only [k, sin_pi_div_two, cos_pi_div_two]; ring
  have hk_pos : 0 < k x := by
    by_contra hle
    push Not at hle
    have hk_cont : ContinuousOn k (Set.Icc 0 (π / 2)) := by fun_prop
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr pi_div_two_pos.le) hk_cont
    have hm_exists : ∃ m ∈ Set.Ioo 0 (π / 2), k m ≤ 0 ∧ IsMinOn k (Set.Icc 0 (π / 2)) m := by
      by_cases hneg : k x₀ < 0
      · have hx₀_ne0 : x₀ ≠ 0 := fun h ↦ by rw [h, hk0] at hneg; exact lt_irrefl 0 hneg
        have hx₀_ne_pi2 : x₀ ≠ π / 2 := fun h ↦ by
          rw [h, hk_pi2] at hneg; exact lt_irrefl 0 hneg
        exact ⟨x₀, ⟨lt_of_le_of_ne hx₀_mem.1 hx₀_ne0.symm,
          lt_of_le_of_ne hx₀_mem.2 hx₀_ne_pi2⟩, hneg.le, hx₀_min⟩
      · push Not at hneg
        refine ⟨x, hx, hle, fun y hy ↦ ?_⟩
        exact hle.trans (hneg.trans (hx₀_min hy))
    obtain ⟨m, hm, hkm_le, hm_min⟩ := hm_exists
    have hm_icc : m ∈ Set.Icc 0 (π / 2) := ⟨hm.1.le, hm.2.le⟩
    have hm_loc : IsLocalMin k m := hm_min.isLocalMin (Icc_mem_nhds hm.1 hm.2)
    have hkm_deriv_zero : sin m * g m = 0 := hm_loc.hasDerivAt_eq_zero (hk_deriv m hm_icc)
    have hsin_m_pos : 0 < sin m :=
      sin_pos_of_pos_of_lt_pi hm.1 (by linarith [hm.2, pi_pos])
    have hgm_zero : g m = 0 := (mul_eq_zero.mp hkm_deriv_zero).resolve_left hsin_m_pos.ne'
    have hg0_zero : g 0 = 0 := by simp [g]
    have hg_cont_m : ContinuousOn g (Set.Icc 0 m) := fun t ht ↦
      (hg_deriv t ⟨ht.1, ht.2.trans hm.2.le⟩).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ_mem, hξ_zero⟩ := exists_hasDerivAt_eq_zero hm.1 hg_cont_m
      (hg0_zero.trans hgm_zero.symm) fun t ht ↦ hg_deriv t ⟨ht.1.le, ht.2.le.trans hm.2.le⟩
    have hg_anti : StrictAntiOn g (Set.Icc m (π / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc m (π / 2))
        (fun t ht ↦ (hg_deriv t ⟨hm.1.le.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hg_deriv t ⟨hm.1.le.trans ht.1.le, ht.2.le⟩).deriv]
      have hlt := hg'_anti ⟨hξ_mem.1.le, hξ_mem.2.le.trans hm.2.le⟩
        ⟨hm.1.le.trans ht.1.le, ht.2.le⟩ (hξ_mem.2.trans ht.1)
      linarith
    have hk_anti : StrictAntiOn k (Set.Icc m (π / 2)) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc m (π / 2))
        (hk_cont.mono (Icc_subset_Icc_left hm.1.le)) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hk_deriv t ⟨hm.1.le.trans ht.1.le, ht.2.le⟩).deriv]
      have hsin_t : 0 < sin t :=
        sin_pos_of_pos_of_lt_pi (hm.1.trans ht.1) (by linarith [ht.2, pi_pos])
      have hgt_neg : g t < 0 := by
        have hlt := hg_anti (left_mem_Icc.mpr hm.2.le) ⟨ht.1.le, ht.2.le⟩ ht.1
        rwa [hgm_zero] at hlt
      exact mul_neg_of_pos_of_neg hsin_t hgt_neg
    have hlt_end : k (π / 2) < k m :=
      hk_anti (left_mem_Icc.mpr hm.2.le) (right_mem_Icc.mpr hm.2.le) hm.2
    linarith
  have hrew : 2 / π + (1 - 2 / π) * cos x = (2 + (π - 2) * cos x) / π := by
    field_simp [pi_ne_zero]
  rw [hrew, div_lt_div_iff₀ pi_pos hx.1]
  simp only [k] at hk_pos
  linarith

/-! ### Normalized cosecant excess and the Jordan–Kober–Cusa–Huygens hierarchy -/

private lemma cscExcessCoeff_pos (k : ℕ) :
    0 < 2 * ((2 : ℝ) ^ (2 * k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
      ((2 * (k + 1)).factorial : ℝ) := by
  have hB : 0 < |(bernoulli (2 * (k + 1)) : ℝ)| := abs_bernoulli_two_mul_pos (by omega)
  have h2 : 0 < (2 : ℝ) ^ (2 * k + 1) - 1 := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 * k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  positivity

/-- For every `x ∈ (0, π)`, `0 < sin x` and `sin x < x`. -/
theorem sin_pos_and_lt_self_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    0 < sin x ∧ sin x < x := by
  have hsin : 0 < sin x := sin_pos_of_mem_Ioo hx
  refine ⟨hsin, ?_⟩
  have hs := hasSum_div_sin_sub_one hx
  have h0_pos : 0 < 2 * ((2 : ℝ) ^ (2 * 0 + 1) - 1) * |(bernoulli (2 * (0 + 1)) : ℝ)| /
      ((2 * (0 + 1)).factorial : ℝ) * x ^ (2 * (0 + 1)) :=
    mul_pos (cscExcessCoeff_pos 0) (by positivity [hx.1])
  have h0_le : 2 * ((2 : ℝ) ^ (2 * 0 + 1) - 1) * |(bernoulli (2 * (0 + 1)) : ℝ)| /
      ((2 * (0 + 1)).factorial : ℝ) * x ^ (2 * (0 + 1)) ≤ x / sin x - 1 := by
    rw [← hs.tsum_eq]
    exact hs.summable.le_tsum 0 fun k _ ↦
      mul_nonneg (cscExcessCoeff_pos k).le (by positivity [hx.1])
  have hdiv : 1 < x / sin x := by linarith
  rwa [one_lt_div hsin] at hdiv

/-- Convergent Maclaurin series for the normalized cosecant excess `(x - sin x) / (x ^ 2 * sin x)`
on `(0, π)` in terms of even Bernoulli numbers:
`∑_{k=0}^∞ 2 (2^{2k+1} - 1) |B_{2(k+1)}| / (2(k+1))! * x^{2k} = (x - sin x) / (x^2 sin x)`. -/
theorem hasSum_sub_sin_div_sq_mul_sin {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    HasSum
      (fun k : ℕ ↦
        2 * ((2 : ℝ) ^ (2 * k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k))
      ((x - sin x) / (x ^ 2 * sin x)) := by
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hsin_ne : sin x ≠ 0 := (sin_pos_of_mem_Ioo hx).ne'
  convert (hasSum_div_sin_sub_one hx).div_const (x ^ 2) using 1
  · ext k
    rw [show x ^ (2 * (k + 1)) = x ^ (2 * k) * x ^ 2 by rw [Nat.mul_add, pow_add]]
    field_simp [hx_ne]
  · field_simp [hx_ne, hsin_ne]

/-- Maclaurin series expansion of `(x - sin x) / (x ^ 2 * sin x)` on `(0, π)` in terms of even
Bernoulli numbers. -/
theorem sub_sin_div_sq_mul_sin_eq_tsum_bernoulli {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    (x - sin x) / (x ^ 2 * sin x) =
      ∑' k : ℕ,
        2 * ((2 : ℝ) ^ (2 * k + 1) - 1) * |(bernoulli (2 * (k + 1)) : ℝ)| /
          ((2 * (k + 1)).factorial : ℝ) * x ^ (2 * k) :=
  (hasSum_sub_sin_div_sq_mul_sin hx).tsum_eq.symm

/-- For every `x ∈ (0, π)`, the normalized cosecant excess `(x - sin x) / (x ^ 2 * sin x)` is
strictly positive. -/
theorem sub_sin_div_sq_mul_sin_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    0 < (x - sin x) / (x ^ 2 * sin x) := by
  obtain ⟨hsin_pos, hsin_lt⟩ := sin_pos_and_lt_self_of_mem_Ioo hx
  exact div_pos (sub_pos.mpr hsin_lt) (by positivity [hx.1])

/-- The normalized cosecant excess `x ↦ (x - sin x) / (x ^ 2 * sin x)` is strictly increasing on
`(0, π)`. -/
theorem strictMonoOn_sub_sin_div_sq_mul_sin :
    StrictMonoOn (fun x : ℝ ↦ (x - sin x) / (x ^ 2 * sin x)) (Set.Ioo 0 π) := by
  intro x hx y hy hxy
  refine hasSum_lt
    (fun k ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx.1.le hxy.le (2 * k)) (cscExcessCoeff_pos k).le)
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1.le (by decide)) (cscExcessCoeff_pos 1))
    (hasSum_sub_sin_div_sq_mul_sin hx)
    (hasSum_sub_sin_div_sq_mul_sin hy)

/-- For every `x ∈ (0, π)`, the reciprocal cosecant-excess quotient `x ^ 2 * sin x / (x - sin x)`
is strictly positive. -/
theorem sq_mul_sin_div_sub_sin_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 π) :
    0 < x ^ 2 * sin x / (x - sin x) := by
  rw [← inv_div]
  exact inv_pos.mpr (sub_sin_div_sq_mul_sin_pos hx)

/-- The reciprocal cosecant-excess quotient `x ↦ x ^ 2 * sin x / (x - sin x)` is strictly
decreasing on `(0, π)`. -/
theorem strictAntiOn_sq_mul_sin_div_sub_sin :
    StrictAntiOn (fun x : ℝ ↦ x ^ 2 * sin x / (x - sin x)) (Set.Ioo 0 π) := by
  intro x hx y hy hxy
  simpa only [inv_div] using inv_strictAnti₀ (sub_sin_div_sq_mul_sin_pos hx)
    (strictMonoOn_sub_sin_div_sq_mul_sin hx hy hxy)

/-- The Jordan–Kober–Cusa–Huygens inequality chain on `(0, π / 2)`:
`2 / π < 2 / π + (1 - 2 / π) * cos x < sin x / x < (2 + cos x) / 3 < 1`. -/
theorem jordan_kober_cusa_huygens_chain {x : ℝ} (hx : x ∈ Set.Ioo 0 (π / 2)) :
    2 / π < 2 / π + (1 - 2 / π) * cos x ∧
      2 / π + (1 - 2 / π) * cos x < sin x / x ∧
      sin x / x < (2 + cos x) / 3 ∧
      (2 + cos x) / 3 < 1 := by
  have hcos_pos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], hx.2⟩
  have hcos_lt_one : cos x < 1 := by
    simpa only [cos_zero] using
      strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) ⟨hx.1.le, by linarith [hx.2, pi_pos]⟩ hx.1
  have hcoef_pos : 0 < 1 - 2 / π :=
    sub_pos.mpr ((div_lt_one pi_pos).mpr (by linarith [pi_gt_three]))
  exact ⟨lt_add_of_pos_right _ (mul_pos hcoef_pos hcos_pos),
    two_div_pi_add_cos_lt_sin_div hx,
    sin_div_lt_two_add_cos_div_three hx.1.ne',
    by linarith⟩

end PaperLib.Real
