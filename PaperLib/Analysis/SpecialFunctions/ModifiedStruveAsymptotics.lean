module

public import PaperLib.Analysis.SpecialFunctions.ModifiedStruve
public import TauCeti.Analysis.SpecialFunctions.Bessel.I

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Large-Argument Asymptotics and Neumann Series of `Real.modStruveL 0`

Real-variable large-argument asymptotics, Bessel–Struve difference bounds, and the Neumann–Bessel
series representation for Nicholson's modified Struve function `Real.modStruveL 0` (NIST DLMF
§11.4.29 and §11.6.1):
1. **Bessel–Struve difference**: `I_0(x) - L_0(x) = (2 / π) ∫_0^{π/2} exp (-x * cos θ) dθ` on `ℝ`,
   yielding strict positivity `L_0(x) < I_0(x)` for all `x : ℝ` and the sharp decay bound
   `I_0(x) - L_0(x) ≤ x⁻¹` for `0 < x`.
2. **Large-argument asymptotic**:
   `|L_0(x) - (2 * π * x) ^ (-1 / 2) * exp x| ≤ C * x ^ (-3 / 2) * exp x` for `1 ≤ x` and
   `lim_{x → ∞} √(2 * π * x) * exp (-x) * L_0(x) = 1`.
3. **Neumann–Bessel series**: `L_0(x) = (4 / π) ∑_{k=0}^∞ ((-1)^k / (2 k + 1)) I_{2 k + 1}(x)` for
   all `x : ℝ`.

## Main declarations

* `Real.besselI_sub_modStruveL_zero_eq_intervalIntegral`, `Real.modStruveL_zero_lt_besselI_zero`,
  `Real.besselI_zero_sub_modStruveL_zero_le_inv`: integral representation and decay bound for
  `I_0(x) - L_0(x)`.
* `Real.exists_abs_modStruveL_zero_sub_leading_le_large`,
  `Real.tendsto_sqrt_mul_exp_neg_mul_modStruveL_zero`: large-argument asymptotic error bound and
  limit for `Real.modStruveL 0`.
* `Real.hasSum_besselI_odd_modStruveL_zero`: Neumann–Bessel expansion of `Real.modStruveL 0` in
  terms of odd-order modified Bessel functions `Real.besselI (2 * k + 1)`.

## References

* Alexander D. Kolesnik, *Marginals of the planar symmetric Markov random flight on long time
  intervals behave like the Goldstein-Kac telegraph process*, arXiv:2507.07525 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Real

/-! ### Bessel–Struve difference `I_0 - L_0` and large-argument asymptotics -/

private lemma besselI_zero_eq_two_div_pi_integral_cosh (x : ℝ) :
    besselI 0 x = (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), cosh (x * cos θ) := by
  have h0 := besselI_zero_eq_integral_cosh x
  have hcont : Continuous (fun θ : ℝ ↦ cosh (x * cos θ)) := by fun_prop
  have hsplit : ∫ θ in (0 : ℝ)..π, cosh (x * cos θ) =
      (∫ θ in (0 : ℝ)..(π / 2), cosh (x * cos θ)) +
        ∫ θ in (π / 2)..π, cosh (x * cos θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (π / 2)) (hcont.intervalIntegrable (π / 2) π)).symm
  have hrefl : ∫ θ in (π / 2)..π, cosh (x * cos θ) =
      ∫ θ in (0 : ℝ)..(π / 2), cosh (x * cos θ) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ cosh (x * cos θ)) π (a := (0 : ℝ)) (b := π / 2)
    have hpi : π - π / 2 = π / 2 := by ring
    have h0' : π - 0 = π := sub_zero π
    rw [hpi, h0'] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [cos_pi_sub, mul_neg, cosh_neg]
  rw [h0, hsplit, hrefl, ← two_mul]
  ring

/-- Global integral identity `I_0(x) - L_0(x) = (2 / π) ∫_0^{π/2} exp (-x * cos θ) dθ` for all
`x : ℝ`. -/
theorem besselI_sub_modStruveL_zero_eq_intervalIntegral (x : ℝ) :
    besselI 0 x - modStruveL 0 x =
      (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), exp (-x * cos θ) := by
  rw [besselI_zero_eq_two_div_pi_integral_cosh, modStruveL_zero_eq_intervalIntegral, ← mul_sub]
  congr 1
  have hc1 : Continuous (fun θ : ℝ ↦ cosh (x * cos θ)) := by fun_prop
  have hc2 : Continuous (fun θ : ℝ ↦ sinh (x * cos θ)) := by fun_prop
  rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 (π / 2))
    (hc2.intervalIntegrable 0 (π / 2))]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [cosh_eq, sinh_eq, neg_mul]
  ring

/-- Strict inequality `L_0(x) < I_0(x)` for every real `x : ℝ`. -/
theorem modStruveL_zero_lt_besselI_zero (x : ℝ) :
    modStruveL 0 x < besselI 0 x := by
  rw [← sub_pos, besselI_sub_modStruveL_zero_eq_intervalIntegral]
  refine mul_pos (by positivity) ?_
  refine intervalIntegral.integral_pos (by positivity) (by fun_prop : Continuous _).continuousOn
    (fun θ _ ↦ (exp_pos _).le) ⟨0, left_mem_Icc.mpr (by positivity), exp_pos _⟩

/-- Quantitative upper bound `I_0(x) - L_0(x) ≤ x⁻¹` for every `x > 0`. -/
theorem besselI_zero_sub_modStruveL_zero_le_inv {x : ℝ} (hx : 0 < x) :
    besselI 0 x - modStruveL 0 x ≤ x⁻¹ := by
  rw [besselI_sub_modStruveL_zero_eq_intervalIntegral]
  have hrefl : ∫ θ in (0 : ℝ)..(π / 2), exp (-x * cos θ) =
      ∫ φ in (0 : ℝ)..(π / 2), exp (-x * sin φ) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ exp (-x * cos θ)) (π / 2) (a := (0 : ℝ)) (b := π / 2)
    rw [sub_self, sub_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [cos_pi_div_two_sub]
  rw [hrefl]
  have hmono : ∫ φ in (0 : ℝ)..(π / 2), exp (-x * sin φ) ≤
      ∫ φ in (0 : ℝ)..(π / 2), exp (-(2 * x / π) * φ) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      ((by fun_prop : Continuous _).intervalIntegrable 0 (π / 2))
      ((by fun_prop : Continuous _).intervalIntegrable 0 (π / 2)) fun φ hφ ↦ ?_
    refine exp_le_exp.mpr ?_
    have hsin : 2 / π * φ ≤ sin φ := mul_le_sin hφ.1 hφ.2
    have hmul : -x * sin φ ≤ -x * (2 / π * φ) :=
      mul_le_mul_of_nonpos_left hsin (by linarith)
    linarith [show -x * (2 / π * φ) = -(2 * x / π) * φ by ring]
  have hc_ne : -(2 * x / π) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have heval : ∫ φ in (0 : ℝ)..(π / 2), exp (-(2 * x / π) * φ) =
      (1 - exp (-x)) / (2 * x / π) := by
    have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ exp u) hc_ne
      (a := (0 : ℝ)) (b := π / 2)
    rw [mul_zero, show -(2 * x / π) * (π / 2) = -x by field_simp [pi_ne_zero],
      integral_exp, exp_zero, smul_eq_mul] at hcomp
    rw [hcomp]
    field_simp [hc_ne]
    ring
  calc (2 / π) * ∫ φ in (0 : ℝ)..(π / 2), exp (-x * sin φ)
      ≤ (2 / π) * ∫ φ in (0 : ℝ)..(π / 2), exp (-(2 * x / π) * φ) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (1 - exp (-x)) / x := by
        rw [heval]; field_simp [pi_ne_zero, hx.ne']
    _ ≤ 1 / x := div_le_div_of_nonneg_right (by linarith [exp_pos (-x)]) hx.le
    _ = x⁻¹ := one_div x

/-- Large-argument asymptotic error bound for `Real.modStruveL 0`: there exists `C > 0` such that
`|L_0(x) - (2 * π * x) ^ (-1 / 2) * exp x| ≤ C * x ^ (-3 / 2) * exp x` for all `1 ≤ x`. -/
theorem exists_abs_modStruveL_zero_sub_leading_le_large :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |modStruveL 0 x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x| ≤
        C * x ^ (-(3 / 2 : ℝ)) * exp x := by
  obtain ⟨C₀, hC₀, hI₀⟩ := exists_abs_besselI_sub_leading_le_large 0
  refine ⟨C₀ + 1, by positivity, fun x hx1 ↦ ?_⟩
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hdiff_nn : 0 ≤ besselI 0 x - modStruveL 0 x :=
    sub_nonneg.mpr (modStruveL_zero_lt_besselI_zero x).le
  have hdiff_le : besselI 0 x - modStruveL 0 x ≤ x ^ (-(3 / 2 : ℝ)) * exp x := by
    have hx_le : x⁻¹ ≤ x ^ (-(3 / 2 : ℝ)) * exp x := by
      have hsqrt_le_exp : x ^ (1 / 2 : ℝ) ≤ exp x := by
        have hsq : x ≤ (exp x) ^ 2 := by
          have hexp : x + 1 ≤ exp x := add_one_le_exp x
          nlinarith [exp_pos x]
        calc x ^ (1 / 2 : ℝ) = sqrt x := (sqrt_eq_rpow x).symm
          _ ≤ sqrt ((exp x) ^ 2) := sqrt_le_sqrt hsq
          _ = exp x := sqrt_sq (exp_pos x).le
      have hmul2 := mul_le_mul_of_nonneg_left hsqrt_le_exp
        (rpow_nonneg hx.le (-(3 / 2 : ℝ)))
      rw [← rpow_add hx, show -(3 / 2 : ℝ) + 1 / 2 = -1 by norm_num, rpow_neg_one] at hmul2
      exact hmul2
    exact (besselI_zero_sub_modStruveL_zero_le_inv hx).trans hx_le
  have htri : |modStruveL 0 x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x| ≤
      |besselI 0 x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x| +
        |besselI 0 x - modStruveL 0 x| := by
    have heq : modStruveL 0 x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x =
        (besselI 0 x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x) -
          (besselI 0 x - modStruveL 0 x) := by ring
    rw [heq]
    exact abs_sub _ _
  rw [abs_of_nonneg hdiff_nn] at htri
  calc |modStruveL 0 x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x|
      ≤ C₀ * x ^ (-(3 / 2 : ℝ)) * exp x + x ^ (-(3 / 2 : ℝ)) * exp x := by
        linarith [hI₀ x hx1]
    _ = (C₀ + 1) * x ^ (-(3 / 2 : ℝ)) * exp x := by ring

/-- Leading-order large-argument limit `√(2 * π * x) * exp (-x) * L_0(x) → 1` as `x → ∞`. -/
theorem tendsto_sqrt_mul_exp_neg_mul_modStruveL_zero :
    Tendsto (fun x : ℝ ↦ sqrt (2 * π * x) * exp (-x) * modStruveL 0 x) atTop (𝓝 1) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_modStruveL_zero_sub_leading_le_large
  have hlim0 : Tendsto (fun x : ℝ ↦ C * sqrt (2 * π) * x ^ (-1 : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)
    simpa using h.const_mul (C * sqrt (2 * π))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hlead : sqrt (2 * π * x) * exp (-x) * ((2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x) = 1 := by
    have hsq : sqrt (2 * π * x) = (2 * π * x) ^ (1 / 2 : ℝ) := sqrt_eq_rpow _
    rw [hsq, show (2 * π * x) ^ (1 / 2 : ℝ) * exp (-x) * ((2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x) =
      ((2 * π * x) ^ (1 / 2 : ℝ) * (2 * π * x) ^ (-(1 / 2 : ℝ))) * (exp (-x) * exp x) by ring,
      ← rpow_add (by positivity), ← exp_add]
    norm_num
  have hdiff : sqrt (2 * π * x) * exp (-x) * modStruveL 0 x - 1 =
      sqrt (2 * π * x) * exp (-x) * (modStruveL 0 x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x) := by
    rw [mul_sub, hlead]
  rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_nonneg (by positivity)]
  calc sqrt (2 * π * x) * exp (-x) * |modStruveL 0 x - (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp x|
      ≤ sqrt (2 * π * x) * exp (-x) * (C * x ^ (-(3 / 2 : ℝ)) * exp x) := by
        gcongr; exact hbd x hx1
    _ = C * sqrt (2 * π) * (sqrt x * x ^ (-(3 / 2 : ℝ))) * (exp (-x) * exp x) := by
        rw [sqrt_mul (by positivity : 0 ≤ 2 * π) x]; ring
    _ = C * sqrt (2 * π) * x ^ (-1 : ℝ) := by
        rw [sqrt_eq_rpow x, ← rpow_add hx, ← exp_add, neg_add_cancel, exp_zero, mul_one]
        congr 2; norm_num

/-! ### Neumann–Bessel expansion of `Real.modStruveL 0` -/

private lemma besselI_odd_eq_two_div_pi_integral (k : ℕ) (x : ℝ) :
    besselI (2 * k + 1) x =
      (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), sinh (x * cos θ) * cos ((2 * k + 1 : ℕ) * θ) := by
  have h0 := besselI_int_eq_integral (2 * (k : ℤ) + 1) x
  have hcast_i : ((2 * (k : ℤ) + 1 : ℤ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
  have hcast_n : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
  rw [hcast_i] at h0
  simp_rw [hcast_n]
  have hcont : Continuous (fun θ : ℝ ↦ exp (x * cos θ) * cos ((2 * (k : ℝ) + 1) * θ)) := by
    fun_prop
  have hsplit : ∫ θ in (0 : ℝ)..π, exp (x * cos θ) * cos ((2 * (k : ℝ) + 1) * θ) =
      (∫ θ in (0 : ℝ)..(π / 2), exp (x * cos θ) * cos ((2 * (k : ℝ) + 1) * θ)) +
        ∫ θ in (π / 2)..π, exp (x * cos θ) * cos ((2 * (k : ℝ) + 1) * θ) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (π / 2)) (hcont.intervalIntegrable (π / 2) π)).symm
  have hrefl : ∫ θ in (π / 2)..π, exp (x * cos θ) * cos ((2 * (k : ℝ) + 1) * θ) =
      ∫ θ in (0 : ℝ)..(π / 2), (-exp (-x * cos θ)) * cos ((2 * (k : ℝ) + 1) * θ) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ exp (x * cos θ) * cos ((2 * (k : ℝ) + 1) * θ)) π (a := (0 : ℝ)) (b := π / 2)
    have hpi : π - π / 2 = π / 2 := by ring
    have h0' : π - 0 = π := sub_zero π
    rw [hpi, h0'] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hcos_odd : cos ((2 * (k : ℝ) + 1) * (π - θ)) =
        -cos ((2 * (k : ℝ) + 1) * θ) := by
      have harg : (2 * (k : ℝ) + 1) * (π - θ) =
          (2 * k + 1 : ℕ) * π - (2 * (k : ℝ) + 1) * θ := by push_cast; ring
      rw [harg, cos_nat_mul_pi_sub, Odd.neg_one_pow ⟨k, rfl⟩]
      ring
    rw [cos_pi_sub, hcos_odd]
    ring_nf
  rw [h0, hsplit, hrefl, ← intervalIntegral.integral_add
    (hcont.intervalIntegrable 0 (π / 2))
    ((by fun_prop : Continuous _).intervalIntegrable 0 (π / 2))]
  have hcomb : ∫ θ in (0 : ℝ)..(π / 2),
        (exp (x * cos θ) * cos ((2 * (k : ℝ) + 1) * θ) +
          -exp (-x * cos θ) * cos ((2 * (k : ℝ) + 1) * θ)) =
      2 * ∫ θ in (0 : ℝ)..(π / 2), sinh (x * cos θ) * cos ((2 * (k : ℝ) + 1) * θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [sinh_eq, neg_mul]
    ring_nf
  rw [hcomb]
  ring

private noncomputable def neumannCosPartial (N : ℕ) (θ : ℝ) : ℝ :=
  (4 / π) * ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) * cos ((2 * k + 1 : ℕ) * θ)

private lemma neumannCosPartial_zero (N : ℕ) :
    neumannCosPartial N 0 = (4 / π) * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) := by
  simp [neumannCosPartial]

private lemma neumannCosPartial_pi_div_two (N : ℕ) :
    neumannCosPartial N (π / 2) = 0 := by
  simp only [neumannCosPartial, mul_eq_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, pi_ne_zero,
    or_self, false_or]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hcos : cos (((2 * k + 1 : ℕ) : ℝ) * (π / 2)) = 0 :=
    cos_eq_zero_iff.mpr ⟨k, by push_cast; ring⟩
  rw [hcos, mul_zero]

private lemma sum_alt_sin_odd (N : ℕ) (θ : ℝ) :
    2 * cos θ * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * sin (((2 * k + 1 : ℕ) : ℝ) * θ) =
      -((-1 : ℝ) ^ N * sin (((2 * N : ℕ) : ℝ) * θ)) := by
  rw [Finset.mul_sum]
  have hterm (k : ℕ) :
      2 * cos θ * ((-1 : ℝ) ^ k * sin (((2 * k + 1 : ℕ) : ℝ) * θ)) =
        (-1 : ℝ) ^ k * sin (((2 * (k + 1) : ℕ) : ℝ) * θ) -
          (-1 : ℝ) ^ (k + 1) * sin (((2 * k : ℕ) : ℝ) * θ) := by
    have hs1 : sin (((2 * (k + 1) : ℕ) : ℝ) * θ) =
        sin (((2 * k + 1 : ℕ) : ℝ) * θ + θ) := by congr 1; push_cast; ring
    have hs2 : sin (((2 * k : ℕ) : ℝ) * θ) =
        sin (((2 * k + 1 : ℕ) : ℝ) * θ - θ) := by congr 1; push_cast; ring
    rw [hs1, hs2, sin_add, sin_sub, pow_succ]
    ring
  have hsum : ∑ k ∈ Finset.range N,
      ((-1 : ℝ) ^ k * sin (((2 * (k + 1) : ℕ) : ℝ) * θ) -
        (-1 : ℝ) ^ (k + 1) * sin (((2 * k : ℕ) : ℝ) * θ)) =
      ∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k * sin (((2 * (k + 1) : ℕ) : ℝ) * θ) -
          (if k = 0 then 0 else (-1 : ℝ) ^ (k - 1) * sin (((2 * k : ℕ) : ℝ) * θ))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases k with _ | k
    · simp
    · simp [pow_succ]
  simp_rw [hterm]
  rw [hsum]
  have htel := Finset.sum_range_sub
    (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else (-1 : ℝ) ^ (k - 1) * sin (((2 * k : ℕ) : ℝ) * θ)) N
  have htel' : ∑ k ∈ Finset.range N,
      ((if k + 1 = 0 then (0 : ℝ) else (-1 : ℝ) ^ (k + 1 - 1) * sin (((2 * (k + 1) : ℕ) : ℝ) * θ)) -
        (if k = 0 then 0 else (-1 : ℝ) ^ (k - 1) * sin (((2 * k : ℕ) : ℝ) * θ))) =
      (if N = 0 then 0 else (-1 : ℝ) ^ (N - 1) * sin (((2 * N : ℕ) : ℝ) * θ)) := by
    simpa using htel
  have hcongr : ∑ k ∈ Finset.range N,
      ((-1 : ℝ) ^ k * sin (((2 * (k + 1) : ℕ) : ℝ) * θ) -
        (if k = 0 then 0 else (-1 : ℝ) ^ (k - 1) * sin (((2 * k : ℕ) : ℝ) * θ))) =
      ∑ k ∈ Finset.range N,
        ((if k + 1 = 0 then (0 : ℝ) else
            (-1 : ℝ) ^ (k + 1 - 1) * sin (((2 * (k + 1) : ℕ) : ℝ) * θ)) -
          (if k = 0 then 0 else (-1 : ℝ) ^ (k - 1) * sin (((2 * k : ℕ) : ℝ) * θ))) :=
    Finset.sum_congr rfl fun k _ ↦ by simp
  rw [hcongr, htel']
  rcases N with _ | N
  · simp
  · simp [pow_succ]

private lemma hasDerivAt_neumannCosPartial (N : ℕ) {θ : ℝ} (hcos : cos θ ≠ 0) :
    HasDerivAt (neumannCosPartial N)
      ((2 / π) * (-1 : ℝ) ^ N * sin (((2 * N : ℕ) : ℝ) * θ) / cos θ) θ := by
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) * cos (((2 * k + 1 : ℕ) : ℝ) * t))
      (∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
          (-sin (((2 * k + 1 : ℕ) : ℝ) * θ) * ((2 * k + 1 : ℕ) : ℝ))) θ := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hmul : HasDerivAt (fun t : ℝ ↦ ((2 * k + 1 : ℕ) : ℝ) * t) ((2 * k + 1 : ℕ) : ℝ) θ := by
      simpa using (hasDerivAt_id' θ).const_mul ((2 * k + 1 : ℕ) : ℝ)
    exact ((hasDerivAt_cos _).comp θ hmul).const_mul ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1))
  have h1 : ∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
          (-sin (((2 * k + 1 : ℕ) : ℝ) * θ) * ((2 * k + 1 : ℕ) : ℝ)) =
      -∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * sin (((2 * k + 1 : ℕ) : ℝ) * θ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  have h2 := sum_alt_sin_odd N θ
  have hsimpl : (4 / π) * (-∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * sin (((2 * k + 1 : ℕ) : ℝ) * θ)) =
      (2 / π) * (-1 : ℝ) ^ N * sin (((2 * N : ℕ) : ℝ) * θ) / cos θ := by
    field_simp [pi_ne_zero, hcos]
    simp only [mul_comm θ]
    linear_combination -2 * h2
  exact ((hsum.const_mul (4 / π)).congr_deriv (by rw [h1])).congr_deriv hsimpl

private lemma hasDerivAt_neumannCosPartial_sum (N : ℕ) (u : ℝ) :
    HasDerivAt (neumannCosPartial N)
      (-(4 / π) * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * sin (((2 * k + 1 : ℕ) : ℝ) * u)) u := by
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) * cos (((2 * k + 1 : ℕ) : ℝ) * t))
      (∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
          (-sin (((2 * k + 1 : ℕ) : ℝ) * u) * ((2 * k + 1 : ℕ) : ℝ))) u := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hmul : HasDerivAt (fun t : ℝ ↦ ((2 * k + 1 : ℕ) : ℝ) * t) ((2 * k + 1 : ℕ) : ℝ) u := by
      simpa using (hasDerivAt_id' u).const_mul ((2 * k + 1 : ℕ) : ℝ)
    exact ((hasDerivAt_cos _).comp u hmul).const_mul ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1))
  refine (hsum.const_mul (4 / π)).congr_deriv ?_
  have h1 : ∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
          (-sin (((2 * k + 1 : ℕ) : ℝ) * u) * ((2 * k + 1 : ℕ) : ℝ)) =
      -∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * sin (((2 * k + 1 : ℕ) : ℝ) * u) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  rw [h1]
  ring

private lemma abs_neumannCosPartial_le_two_of_near_pi_div_two {N : ℕ} (hN : 1 ≤ N)
    {θ : ℝ} (hlo : π / 2 - 1 / (N : ℝ) ≤ θ) (hhi : θ ≤ π / 2) :
    |neumannCosPartial N θ| ≤ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := neumannCosPartial N)
    (f' := fun u ↦ -(4 / π) * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * sin (((2 * k + 1 : ℕ) : ℝ) * u))
    (s := Icc θ (π / 2)) (C := 2 * (N : ℝ))
    (fun u _ ↦ (hasDerivAt_neumannCosPartial_sum N u).hasDerivWithinAt)
    (fun u _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 4 / π)]
      have hsum_le : |∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * sin (((2 * k + 1 : ℕ) : ℝ) * u)| ≤
          (N : ℝ) := by
        calc |∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * sin (((2 * k + 1 : ℕ) : ℝ) * u)|
            ≤ ∑ k ∈ Finset.range N, |(-1 : ℝ) ^ k * sin (((2 * k + 1 : ℕ) : ℝ) * u)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
              exact abs_sin_le_one _
          _ = (N : ℝ) := by simp
      have h4pi : 4 / π ≤ 2 := by
        rw [div_le_iff₀ pi_pos]
        linarith [two_le_pi]
      calc (4 / π) * |∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * sin (((2 * k + 1 : ℕ) : ℝ) * u)|
          ≤ 2 * (N : ℝ) := mul_le_mul h4pi hsum_le (abs_nonneg _) zero_le_two)
    (convex_Icc θ (π / 2)) (right_mem_Icc.mpr hhi) (left_mem_Icc.mpr hhi)
  rw [neumannCosPartial_pi_div_two, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hhi), neg_sub] at hmvt
  calc |neumannCosPartial N θ|
      ≤ 2 * (N : ℝ) * (π / 2 - θ) := hmvt
    _ ≤ 2 * (N : ℝ) * (1 / (N : ℝ)) := by gcongr; linarith
    _ = 2 := by field_simp [hNpos.ne']

private lemma abs_neumannCosPartial_sub_zero_le {N : ℕ} (hN : 1 ≤ N)
    {θ : ℝ} (h0 : 0 ≤ θ) (hhi : θ < π / 2) :
    |neumannCosPartial N θ - neumannCosPartial N 0| ≤ 2 / (π * (N : ℝ) * cos θ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h2N : (2 * (N : ℝ)) ≠ 0 := by positivity
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hcos_pos : ∀ u ∈ uIcc (0 : ℝ) θ, 0 < cos u := fun u hu ↦ by
    rw [uIcc_of_le h0] at hu
    exact cos_pos_of_mem_Ioo ⟨by linarith [hu.1], hu.2.trans_lt hhi⟩
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) θ,
      HasDerivAt (neumannCosPartial N)
        ((2 / π) * (-1 : ℝ) ^ N * sin (((2 * N : ℕ) : ℝ) * u) / cos u) u := fun u hu ↦
    hasDerivAt_neumannCosPartial N (hcos_pos u hu).ne'
  have hint_g : IntervalIntegrable
      (fun u : ℝ ↦ (2 / π) * (-1 : ℝ) ^ N * sin (((2 * N : ℕ) : ℝ) * u) / cos u)
      volume 0 θ :=
    ContinuousOn.intervalIntegrable
      (((by fun_prop : Continuous fun u : ℝ ↦
        (2 / π) * (-1 : ℝ) ^ N * sin (((2 * N : ℕ) : ℝ) * u)).continuousOn).div
        Real.continuous_cos.continuousOn fun v hv ↦ (hcos_pos v hv).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g
  let uFn : ℝ → ℝ := fun u ↦ (cos u)⁻¹
  let uDeriv : ℝ → ℝ := fun u ↦ sin u / cos u ^ 2
  let vFn : ℝ → ℝ := fun u ↦ -cos (((2 * N : ℕ) : ℝ) * u) / (2 * (N : ℝ))
  let vDeriv : ℝ → ℝ := fun u ↦ sin (((2 * N : ℕ) : ℝ) * u)
  have hu_deriv : ∀ u ∈ uIcc (0 : ℝ) θ, HasDerivAt uFn (uDeriv u) u := fun u hu ↦ by
    have hcos_ne : cos u ≠ 0 := (hcos_pos u hu).ne'
    have hinv := (hasDerivAt_cos u).inv hcos_ne
    refine hinv.congr_deriv ?_
    dsimp [uDeriv]
    ring
  have hv_deriv : ∀ u ∈ uIcc (0 : ℝ) θ, HasDerivAt vFn (vDeriv u) u := fun u _ ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ ((2 * N : ℕ) : ℝ) * t) ((2 * N : ℕ) : ℝ) u := by
      simpa using (hasDerivAt_id' u).const_mul ((2 * N : ℕ) : ℝ)
    have hc := ((hasDerivAt_cos _).comp u hmul).neg.div_const (2 * (N : ℝ))
    refine hc.congr_deriv ?_
    dsimp [vDeriv]
    push_cast
    field_simp [h2N]
  have hu_int : IntervalIntegrable uDeriv volume 0 θ :=
    ContinuousOn.intervalIntegrable
      (Real.continuous_sin.continuousOn.div (Real.continuous_cos.pow 2).continuousOn
        fun v hv ↦ pow_ne_zero 2 (hcos_pos v hv).ne')
  have hv_int : IntervalIntegrable vDeriv volume 0 θ :=
    (by fun_prop : Continuous vDeriv).intervalIntegrable 0 θ
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv hu_int hv_int
  have hrewrite : ∫ u in (0 : ℝ)..θ,
      (2 / π) * (-1 : ℝ) ^ N * sin (((2 * N : ℕ) : ℝ) * u) / cos u =
      ((2 / π) * (-1 : ℝ) ^ N) * ∫ u in (0 : ℝ)..θ, uFn u * vDeriv u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [uFn, vDeriv]
    ring
  rw [← hftc, hrewrite, hibp, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / π),
    abs_pow, abs_neg, abs_one, one_pow, mul_one]
  have hcosθ_pos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩
  have hbd_boundary : |uFn θ * vFn θ - uFn 0 * vFn 0| ≤
      (1 / cos θ + 1) / (2 * (N : ℝ)) := by
    dsimp [uFn, vFn]
    rw [cos_zero, inv_one, Nat.cast_mul, Nat.cast_ofNat, mul_zero, cos_zero]
    calc |(cos θ)⁻¹ * (-cos (2 * (N : ℝ) * θ) / (2 * (N : ℝ))) - 1 * (-1 / (2 * (N : ℝ)))|
        ≤ |(cos θ)⁻¹ * (-cos (2 * (N : ℝ) * θ) / (2 * (N : ℝ)))| +
            |1 * (-1 / (2 * (N : ℝ)))| := abs_sub _ _
      _ = (cos θ)⁻¹ * (|cos (2 * (N : ℝ) * θ)| / (2 * (N : ℝ))) + 1 / (2 * (N : ℝ)) := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hcosθ_pos), abs_div, abs_neg,
            abs_of_pos h2N_pos, one_mul, abs_div, abs_neg, abs_one, abs_of_pos h2N_pos]
      _ ≤ (cos θ)⁻¹ * (1 / (2 * (N : ℝ))) + 1 / (2 * (N : ℝ)) := by
          gcongr; exact abs_cos_le_one _
      _ = (1 / cos θ + 1) / (2 * (N : ℝ)) := by ring
  have hint_sin_cos : ∫ u in (0 : ℝ)..θ, uDeriv u = 1 / cos θ - 1 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hu_deriv hu_int
    dsimp [uFn] at h
    rw [cos_zero, inv_one, ← one_div] at h
    exact h
  have hbd_int : |∫ u in (0 : ℝ)..θ, uDeriv u * vFn u| ≤ (1 / cos θ - 1) / (2 * (N : ℝ)) := by
    have hub : IntervalIntegrable (fun u : ℝ ↦ uDeriv u / (2 * (N : ℝ))) volume 0 θ :=
      hu_int.div_const _
    have hdom : IntervalIntegrable (fun u : ℝ ↦ |uDeriv u * vFn u|) volume 0 θ :=
      ContinuousOn.intervalIntegrable
        ((Real.continuous_sin.continuousOn.div (Real.continuous_cos.pow 2).continuousOn
          fun v hv ↦ pow_ne_zero 2 (hcos_pos v hv).ne').mul
          (by fun_prop : Continuous vFn).continuousOn).abs
    calc |∫ u in (0 : ℝ)..θ, uDeriv u * vFn u|
        ≤ ∫ u in (0 : ℝ)..θ, |uDeriv u * vFn u| :=
          intervalIntegral.abs_integral_le_integral_abs h0
      _ ≤ ∫ u in (0 : ℝ)..θ, uDeriv u / (2 * (N : ℝ)) := by
          refine intervalIntegral.integral_mono_on h0 hdom hub fun u hu ↦ ?_
          have hsin_nn : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu.1
            (hu.2.trans (hhi.le.trans (half_le_self pi_pos.le)))
          have hu_nn : 0 ≤ uDeriv u := div_nonneg hsin_nn (sq_nonneg _)
          dsimp [vFn]
          rw [abs_mul, abs_of_nonneg hu_nn, abs_div, abs_neg, abs_of_pos h2N_pos,
            ← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (mul_le_of_le_one_right hu_nn (abs_cos_le_one _)) h2N_pos.le
      _ = (∫ u in (0 : ℝ)..θ, uDeriv u) / (2 * (N : ℝ)) :=
          intervalIntegral.integral_div _ _
      _ = (1 / cos θ - 1) / (2 * (N : ℝ)) := by rw [hint_sin_cos]
  calc (2 / π) * |uFn θ * vFn θ - uFn 0 * vFn 0 - ∫ u in (0 : ℝ)..θ, uDeriv u * vFn u|
      ≤ (2 / π) * (|uFn θ * vFn θ - uFn 0 * vFn 0| + |∫ u in (0 : ℝ)..θ, uDeriv u * vFn u|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    _ ≤ (2 / π) * ((1 / cos θ + 1) / (2 * (N : ℝ)) + (1 / cos θ - 1) / (2 * (N : ℝ))) := by
        gcongr
    _ = 2 / (π * (N : ℝ) * cos θ) := by field_simp [pi_ne_zero, hNpos.ne', hcosθ_pos.ne']; ring

private lemma tendsto_neumannCosPartial_zero :
    Tendsto (fun N : ℕ ↦ neumannCosPartial N 0) atTop (𝓝 1) := by
  have h := Real.tendsto_sum_pi_div_four.const_mul (4 / π)
  rw [show (4 / π) * (π / 4) = 1 by field_simp [pi_ne_zero]] at h
  refine h.congr fun N ↦ ?_
  rw [neumannCosPartial_zero]

private lemma exists_bound_neumannCosPartial :
    ∃ M > 0, ∀ N : ℕ, ∀ θ ∈ Icc (0 : ℝ) (π / 2), |neumannCosPartial N θ| ≤ M := by
  have hlim := Metric.tendsto_nhds.mp tendsto_neumannCosPartial_zero 1 zero_lt_one
  rw [eventually_atTop] at hlim
  obtain ⟨N₀, hN₀⟩ := hlim
  let B₀ : ℝ := max 2
    ((Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩
      fun n ↦ |neumannCosPartial n 0|)
  have h0_all : ∀ N : ℕ, |neumannCosPartial N 0| ≤ B₀ := fun N ↦ by
    rcases le_or_gt N₀ N with hge | hlt
    · have hd := hN₀ N hge
      rw [Real.dist_eq] at hd
      have h1 : |neumannCosPartial N 0| ≤ 2 := by
        have htri : |neumannCosPartial N 0| ≤ |neumannCosPartial N 0 - 1| + |1| := by
          simpa using abs_add_le (neumannCosPartial N 0 - 1) 1
        norm_num at htri
        linarith
      exact h1.trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      exact Finset.le_sup' (fun n ↦ |neumannCosPartial n 0|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt))
  refine ⟨max 2 (B₀ + 1), by positivity, fun N θ hθ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [neumannCosPartial]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rcases le_total (π / 2 - 1 / (N : ℝ)) θ with hnear | hfar
    · exact (abs_neumannCosPartial_le_two_of_near_pi_div_two hN hnear hθ.2).trans
        (le_max_left _ _)
    · have hlt : θ < π / 2 := by linarith [show 0 < 1 / (N : ℝ) by positivity]
      have hcos_lb : (2 / π) * (1 / (N : ℝ)) ≤ cos θ := by
        have h1 : (2 / π) * (π / 2 - θ) ≤ cos θ := by
          rw [← sin_pi_div_two_sub]
          exact mul_le_sin (by linarith) (by linarith [hθ.1])
        have h2 : 1 / (N : ℝ) ≤ π / 2 - θ := by linarith
        exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
      have hdiff1 : |neumannCosPartial N θ - neumannCosPartial N 0| ≤ 1 := by
        refine (abs_neumannCosPartial_sub_zero_le hN hθ.1 hlt).trans ?_
        have hden_pos : 0 < π * (N : ℝ) * ((2 / π) * (1 / (N : ℝ))) := by positivity
        calc 2 / (π * (N : ℝ) * cos θ)
            ≤ 2 / (π * (N : ℝ) * ((2 / π) * (1 / (N : ℝ)))) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos (by gcongr)
          _ = 1 := by field_simp [pi_ne_zero, hNpos.ne']
      have htri : |neumannCosPartial N θ| ≤
          |neumannCosPartial N θ - neumannCosPartial N 0| + |neumannCosPartial N 0| := by
        simpa using
          abs_add_le (neumannCosPartial N θ - neumannCosPartial N 0) (neumannCosPartial N 0)
      exact (htri.trans (by linarith [h0_all N])).trans (le_max_right _ _)

private lemma tendsto_neumannCosPartial_of_mem_Ioo {θ : ℝ} (h0 : 0 ≤ θ) (hhi : θ < π / 2) :
    Tendsto (fun N : ℕ ↦ neumannCosPartial N θ) atTop (𝓝 1) := by
  have hcos_pos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith, hhi⟩
  have hlim : Tendsto (fun N : ℕ ↦ (2 / (π * cos θ)) * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (2 / (π * cos θ))
  have hdiff0 : Tendsto (fun N : ℕ ↦ neumannCosPartial N θ - neumannCosPartial N 0)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm ?_ hlim
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [neumannCosPartial]
    · rw [Real.norm_eq_abs]
      exact (abs_neumannCosPartial_sub_zero_le hN h0 hhi).trans_eq (by
        simp [div_eq_mul_inv]; ring)
  simpa using hdiff0.add tendsto_neumannCosPartial_zero

private lemma abs_besselI_natCast_le_div_factorial (n : ℕ) (x : ℝ) :
    |besselI n x| ≤ (|x| / 2) ^ n / (n.factorial : ℝ) * exp ((|x| / 2) ^ 2) := by
  have hsum := hasSum_besselI_natCast n x
  have hexp : HasSum (fun j : ℕ ↦
      ((|x| / 2) ^ n / (n.factorial : ℝ)) * ((((|x| / 2) ^ 2) ^ j) / (j.factorial : ℝ)))
      (((|x| / 2) ^ n / (n.factorial : ℝ)) * exp ((|x| / 2) ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (summable_pow_div_factorial ((|x| / 2) ^ 2)).hasSum.mul_left
      ((|x| / 2) ^ n / (n.factorial : ℝ))
  have hbd : ∀ j : ℕ,
      ‖(x / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial : ℝ))‖ ≤
        ((|x| / 2) ^ n / (n.factorial : ℝ)) * ((((|x| / 2) ^ 2) ^ j) / (j.factorial : ℝ)) := by
    intro j
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < (j.factorial : ℝ) * ((j + n).factorial : ℝ))]
    have hfac : (n.factorial : ℝ) ≤ ((j + n).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_left n j)
    have hpow : (|x| / 2) ^ (2 * j + n) = (|x| / 2) ^ n * ((|x| / 2) ^ 2) ^ j := by
      rw [add_comm (2 * j) n, pow_add, pow_mul]
    have hnum_nn : 0 ≤ (|x| / 2) ^ (2 * j + n) := by positivity
    have hden2_pos : 0 < (n.factorial : ℝ) * (j.factorial : ℝ) := by positivity
    calc (|x| / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial : ℝ))
        ≤ (|x| / 2) ^ (2 * j + n) / ((n.factorial : ℝ) * (j.factorial : ℝ)) := by
          refine div_le_div_of_nonneg_left hnum_nn hden2_pos ?_
          rw [mul_comm (n.factorial : ℝ)]
          exact mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = ((|x| / 2) ^ n / (n.factorial : ℝ)) * ((((|x| / 2) ^ 2) ^ j) / (j.factorial : ℝ)) := by
          rw [hpow]; ring
  have hnorm_sum : Summable (fun j : ℕ ↦
      ‖(x / 2) ^ (2 * j + n) / ((j.factorial : ℝ) * ((j + n).factorial : ℝ))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hexp.summable
  rw [← hsum.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hasSum_le hbd hnorm_sum.hasSum hexp)

private lemma summable_norm_neumannBesselTerm (x : ℝ) :
    Summable (fun k : ℕ ↦
      ‖(4 / π) * ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) * besselI (2 * k + 1) x‖) := by
  have hexp : Summable (fun k : ℕ ↦
      (4 / π) * exp ((|x| / 2) ^ 2) *
        ((|x| / 2) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ))) := by
    have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun a b hab ↦ by
      dsimp at hab; omega
    exact ((summable_pow_div_factorial (|x| / 2)).comp_injective hinj).mul_left
      ((4 / π) * exp ((|x| / 2) ^ 2))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hexp
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 / π),
    abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_pos (by positivity : 0 < 2 * (k : ℝ) + 1)]
  have h1 : 1 / (2 * (k : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [k.cast_nonneg (α := ℝ)]) (by positivity)
  have h2 : |besselI (2 * k + 1) x| ≤
      (|x| / 2) ^ (2 * k + 1) / (((2 * k + 1).factorial : ℝ)) * exp ((|x| / 2) ^ 2) := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      abs_besselI_natCast_le_div_factorial (2 * k + 1) x
  calc (4 / π) * (1 / (2 * (k : ℝ) + 1)) * |besselI (2 * k + 1) x|
      ≤ (4 / π) * 1 *
          ((|x| / 2) ^ (2 * k + 1) / (((2 * k + 1).factorial : ℝ)) * exp ((|x| / 2) ^ 2)) := by
        gcongr
    _ = (4 / π) * exp ((|x| / 2) ^ 2) *
          ((|x| / 2) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := by
        ring

/-- **Neumann–Bessel expansion** (NIST DLMF 11.4.29): for every `x : ℝ`,
`L_0(x) = (4 / π) ∑_{k=0}^∞ ((-1)^k / (2 k + 1)) I_{2 k + 1}(x)`. -/
theorem hasSum_besselI_odd_modStruveL_zero (x : ℝ) :
    HasSum (fun k : ℕ ↦ (4 / π) * ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) * besselI (2 * k + 1) x)
      (modStruveL 0 x) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm (summable_norm_neumannBesselTerm x)]
  obtain ⟨M, hM, hbd⟩ := exists_bound_neumannCosPartial
  let F : ℕ → ℝ → ℝ := fun N θ ↦ (2 / π) * (sinh (x * cos θ) * neumannCosPartial N θ)
  let bound : ℝ → ℝ := fun θ ↦ (2 / π) * (|sinh (x * cos θ)| * M)
  have hF_cont : ∀ N : ℕ, Continuous (F N) := fun N ↦ by
    dsimp [F, neumannCosPartial]
    fun_prop
  have hF_meas : ∀ N : ℕ, AEStronglyMeasurable (F N) (volume.restrict (Ioc (0 : ℝ) (π / 2))) :=
    fun N ↦ (hF_cont N).aestronglyMeasurable
  have hbound_int : Integrable bound (volume.restrict (Ioc (0 : ℝ) (π / 2))) :=
    ((by fun_prop : Continuous bound).integrableOn_Ioc)
  have hF_le : ∀ N : ℕ, ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (π / 2)), ‖F N θ‖ ≤ bound θ := by
    intro N
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rw [Real.norm_eq_abs]
    dsimp [F, bound]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / π)]
    gcongr
    exact hbd N θ ⟨hθ.1.le, hθ.2⟩
  have hlim : ∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (π / 2)),
      Tendsto (fun N ↦ F N θ) atTop (𝓝 ((2 / π) * (sinh (x * cos θ) * 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · simp only [F, cos_pi_div_two, mul_zero, sinh_zero, zero_mul]
      exact tendsto_const_nhds
    · exact ((tendsto_neumannCosPartial_of_mem_Ioo hθ.1.le hlt).const_mul _).const_mul _
  have hdct := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_le hlim
  simp only [mul_one, ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ π / 2),
    intervalIntegral.integral_const_mul, ← modStruveL_zero_eq_intervalIntegral] at hdct
  refine hdct.congr fun N ↦ ?_
  induction N with
  | zero => simp [F, neumannCosPartial]
  | succ N ih =>
      have hstep : (fun θ : ℝ ↦ F (N + 1) θ) = fun θ : ℝ ↦ F N θ +
          ((4 / π) * ((-1 : ℝ) ^ N / (2 * (N : ℝ) + 1)) * (2 / π)) *
            (sinh (x * cos θ) * cos (((2 * N + 1 : ℕ) : ℝ) * θ)) := by
        ext θ
        dsimp [F, neumannCosPartial]
        rw [Finset.sum_range_succ]
        ring
      rw [hstep, intervalIntegral.integral_add ((hF_cont N).intervalIntegrable 0 (π / 2))
        ((by fun_prop : Continuous _).intervalIntegrable 0 (π / 2)),
        ih, intervalIntegral.integral_const_mul, Finset.sum_range_succ,
        besselI_odd_eq_two_div_pi_integral]
      ring

end Real

end
