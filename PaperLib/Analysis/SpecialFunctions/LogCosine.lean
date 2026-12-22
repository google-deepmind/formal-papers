module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Bernoulli

import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Logarithm of Cosine, Odd-Reciprocal Bernoulli Series, and Even Gaussian Moments

This module establishes the Weierstrass infinite product for `Real.cos` on `ℝ`, the odd-reciprocal
Dirichlet/zeta Bernoulli evaluation, the Maclaurin power series and quantitative Taylor remainder
bounds for `-Real.log (Real.cos y)` on `(-π / 2, π / 2)`, and the standard Gaussian power
integrability, even and odd moment evaluations, and exponential tail bounds.

## Main declarations

* `Real.tendsto_weierstrass_cos_prod`: the Weierstrass infinite product for `Real.cos x` on `ℝ`.
* `Real.abs_bernoulli_two_mul`, `Real.hasSum_inv_odd_pow`, `Real.hasSum_inv_odd_sq`: sign and
  odd-reciprocal Dirichlet/zeta Bernoulli summation formulas for `m ≥ 1`.
* `Real.logCosCoeff`, `Real.logCosCoeff_def`, `Real.logCosCoeff_eq_four_pow`,
  `Real.logCosCoeff_zero`, `Real.logCosCoeff_one`, `Real.logCosCoeff_two`,
  `Real.logCosCoeff_three`, `Real.logCosCoeff_pos`, `Real.logCosCoeff_nonneg`,
  `Real.logCosCoeff_le`: Taylor coefficients of `-Real.log (Real.cos y)` and their bounds.
* `Real.hasSum_neg_log_cos`, `Real.log_cos_le_neg_sq_div_two`, `Real.log_cos_lt_neg_sq_div_two`,
  `Real.abs_neg_log_cos_sub_sum_le`, `Real.abs_log_cos_add_sq_div_two_add_sum_le`:
  Maclaurin expansion, quadratic upper bound, and quantitative Taylor remainder estimates.
* `Real.integrable_pow_mul_exp_neg_mul_sq`, `Real.integrable_abs_pow_mul_exp_neg_mul_sq`,
  `Real.integrable_pow_mul_exp_neg_sq_div_two`, `Real.integral_even_pow_mul_exp_neg_sq_div_two`,
  `Real.integral_odd_pow_mul_exp_neg_sq_div_two`,
  `Real.integral_abs_pow_mul_exp_neg_sq_div_two_tail_le`: Gaussian power integrability, even and
  odd moment formulas, and exponential tail bounds.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped Nat Topology

namespace Real

/-! ### Weierstrass infinite product for cosine -/

private lemma euler_sin_prod_two_mul (x : ℝ) (n : ℕ) :
    ∏ j ∈ Finset.range (2 * n), (1 - (2 * (x / π)) ^ 2 / ((j : ℝ) + 1) ^ 2) =
      (∏ k ∈ Finset.range n, (1 - (2 * x / ((2 * k + 1 : ℝ) * π)) ^ 2)) *
        ∏ k ∈ Finset.range n, (1 - (x / π) ^ 2 / ((k : ℝ) + 1) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, Finset.prod_range_succ]
    have h1 : 1 - (2 * (x / π)) ^ 2 / (((2 * n : ℕ) : ℝ) + 1) ^ 2 =
        1 - (2 * x / ((2 * (n : ℝ) + 1) * π)) ^ 2 := by
      push_cast; field_simp [pi_ne_zero]
    have h2 : 1 - (2 * (x / π)) ^ 2 / (((2 * n + 1 : ℕ) : ℝ) + 1) ^ 2 =
        1 - (x / π) ^ 2 / ((n : ℝ) + 1) ^ 2 := by
      push_cast
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [pi_ne_zero, hn]; ring
    rw [h1, h2]; ring

private lemma weierstrass_cos_prod_neg (x : ℝ) (n : ℕ) :
    ∏ k ∈ Finset.range n, (1 - (2 * (-x) / ((2 * k + 1 : ℝ) * π)) ^ 2) =
      ∏ k ∈ Finset.range n, (1 - (2 * x / ((2 * k + 1 : ℝ) * π)) ^ 2) :=
  Finset.prod_congr rfl fun k _ ↦ by
    rw [show 2 * (-x) / ((2 * (k : ℝ) + 1) * π) = -(2 * x / ((2 * (k : ℝ) + 1) * π)) by ring,
      neg_sq]

private lemma weierstrass_cos_prod_nat_mul_pi_step (m n : ℕ) :
    (2 * (n : ℝ) + 1 - 2 * (m : ℝ)) *
        (∏ k ∈ Finset.range (n + 1),
          (1 - (2 * (((m + 1 : ℕ) : ℝ) * π) / ((2 * k + 1 : ℝ) * π)) ^ 2)) =
      -(2 * (n : ℝ) + 3 + 2 * (m : ℝ)) *
        ∏ k ∈ Finset.range (n + 1),
          (1 - (2 * ((m : ℝ) * π) / ((2 * k + 1 : ℝ) * π)) ^ 2) := by
  have hfactor : ∀ r : ℕ,
      ∏ k ∈ Finset.range (n + 1),
        (1 - (2 * ((r : ℝ) * π) / ((2 * k + 1 : ℝ) * π)) ^ 2) =
      ((∏ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1 - 2 * (r : ℝ))) *
        (∏ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1 + 2 * (r : ℝ)))) /
      ∏ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1) ^ 2 := by
    intro r
    rw [← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk, pi_ne_zero]; ring
  rw [hfactor (m + 1), hfactor m]
  have hden : ∏ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1) ^ 2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ by positivity
  have hsub_succ :
      ∏ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1 - 2 * ((m + 1 : ℕ) : ℝ)) =
        -(2 * (m : ℝ) + 1) * ∏ k ∈ Finset.range n, (2 * (k : ℝ) + 1 - 2 * (m : ℝ)) := by
    rw [Finset.prod_range_succ', mul_comm,
      show 2 * ((0 : ℕ) : ℝ) + 1 - 2 * ((m + 1 : ℕ) : ℝ) = -(2 * (m : ℝ) + 1) by push_cast; ring]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ by push_cast; ring
  have hadd_succ :
      ∏ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1 + 2 * ((m + 1 : ℕ) : ℝ)) =
        (∏ k ∈ Finset.range n, (2 * (k : ℝ) + 1 + 2 * ((m + 1 : ℕ) : ℝ))) *
          (2 * (n : ℝ) + 3 + 2 * (m : ℝ)) := by
    rw [Finset.prod_range_succ]; congr 1; push_cast; ring
  have hadd :
      ∏ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1 + 2 * (m : ℝ)) =
        (2 * (m : ℝ) + 1) *
          ∏ k ∈ Finset.range n, (2 * (k : ℝ) + 1 + 2 * ((m + 1 : ℕ) : ℝ)) := by
    rw [Finset.prod_range_succ', mul_comm,
      show 2 * ((0 : ℕ) : ℝ) + 1 + 2 * (m : ℝ) = 2 * (m : ℝ) + 1 by push_cast; ring]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ by push_cast; ring
  have hsub :
      ∏ k ∈ Finset.range (n + 1), (2 * (k : ℝ) + 1 - 2 * (m : ℝ)) =
        (∏ k ∈ Finset.range n, (2 * (k : ℝ) + 1 - 2 * (m : ℝ))) *
          (2 * (n : ℝ) + 1 - 2 * (m : ℝ)) :=
    Finset.prod_range_succ _ n
  rw [hsub_succ, hadd_succ, hsub, hadd]
  field_simp [hden]

private lemma tendsto_weierstrass_cos_prod_nat_mul_pi (m : ℕ) :
    Tendsto
      (fun n : ℕ ↦ ∏ k ∈ Finset.range n,
        (1 - (2 * ((m : ℝ) * π) / ((2 * k + 1 : ℝ) * π)) ^ 2))
      atTop (𝓝 (cos ((m : ℝ) * π))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← tendsto_add_atTop_iff_nat 1]
    have hih := (tendsto_add_atTop_iff_nat 1).mpr ih
    have hratio : Tendsto
        (fun n : ℕ ↦ -(2 * (n : ℝ) + 3 + 2 * (m : ℝ)) / (2 * (n : ℝ) + 1 - 2 * (m : ℝ)))
        atTop (𝓝 (-1)) := by
      have hrew : ∀ᶠ n : ℕ in atTop,
          -(2 * (n : ℝ) + 3 + 2 * (m : ℝ)) / (2 * (n : ℝ) + 1 - 2 * (m : ℝ)) =
            -(2 + (3 + 2 * (m : ℝ)) / (n : ℝ)) / (2 + (1 - 2 * (m : ℝ)) / (n : ℝ)) := by
        filter_upwards [eventually_gt_atTop (m + 1)] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        rw [show -(2 + (3 + 2 * (m : ℝ)) / (n : ℝ)) =
              -(2 * (n : ℝ) + 3 + 2 * (m : ℝ)) / (n : ℝ) by field_simp [hn0]; ring,
            show 2 + (1 - 2 * (m : ℝ)) / (n : ℝ) =
              (2 * (n : ℝ) + 1 - 2 * (m : ℝ)) / (n : ℝ) by field_simp [hn0]; ring,
            div_div_div_cancel_right₀ hn0]
      refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
      have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hnum : Tendsto (fun n : ℕ ↦ -(2 + (3 + 2 * (m : ℝ)) / (n : ℝ))) atTop (𝓝 (-2)) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).neg
      have hden : Tendsto (fun n : ℕ ↦ 2 + (1 - 2 * (m : ℝ)) / (n : ℝ)) atTop (𝓝 2) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
      convert hnum.div hden two_ne_zero using 1; norm_num
    have heq : ∀ᶠ n : ℕ in atTop,
        (-(2 * (n : ℝ) + 3 + 2 * (m : ℝ)) / (2 * (n : ℝ) + 1 - 2 * (m : ℝ))) *
          (∏ k ∈ Finset.range (n + 1),
            (1 - (2 * ((m : ℝ) * π) / ((2 * k + 1 : ℝ) * π)) ^ 2)) =
        ∏ k ∈ Finset.range (n + 1),
          (1 - (2 * (((m + 1 : ℕ) : ℝ) * π) / ((2 * k + 1 : ℝ) * π)) ^ 2) := by
      filter_upwards [eventually_ge_atTop m] with n hn
      have hden : 2 * (n : ℝ) + 1 - 2 * (m : ℝ) ≠ 0 := by
        have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hstep := weierstrass_cos_prod_nat_mul_pi_step m n
      rw [div_mul_eq_mul_div, div_eq_iff hden]; linarith
    rw [show cos (((m + 1 : ℕ) : ℝ) * π) = (-1 : ℝ) * cos ((m : ℝ) * π) by
      rw [cos_nat_mul_pi, cos_nat_mul_pi, pow_succ']]
    exact (hratio.mul hih).congr' heq

/-- Weierstrass infinite product formula for the real cosine function: for every `x : ℝ`,
`∏_{k < n} (1 - (2 x / ((2 k + 1) π))^2) → cos x` as `n → ∞`. -/
theorem tendsto_weierstrass_cos_prod (x : ℝ) :
    Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1 - (2 * x / ((2 * k + 1 : ℝ) * π)) ^ 2))
      atTop (𝓝 (cos x)) := by
  by_cases hsin : sin x = 0
  · obtain ⟨m, rfl⟩ := sin_eq_zero_iff.mp hsin
    cases Int.natAbs_eq m with
    | inl hm =>
      rw [hm, Int.cast_natCast]
      exact tendsto_weierstrass_cos_prod_nat_mul_pi m.natAbs
    | inr hm =>
      rw [hm, Int.cast_neg, Int.cast_natCast, neg_mul, cos_neg]
      simpa only [weierstrass_cos_prod_neg] using
        tendsto_weierstrass_cos_prod_nat_mul_pi m.natAbs
  · have hsin_x : Tendsto
        (fun n : ℕ ↦ π * (x / π) * ∏ k ∈ Finset.range n, (1 - (x / π) ^ 2 / ((k : ℝ) + 1) ^ 2))
        atTop (𝓝 (sin x)) := by
      simpa [mul_div_cancel₀ x pi_ne_zero] using tendsto_euler_sin_prod (x / π)
    have hsin_2x : Tendsto
        (fun n : ℕ ↦
          π * (2 * (x / π)) *
            ∏ j ∈ Finset.range (2 * n), (1 - (2 * (x / π)) ^ 2 / ((j : ℝ) + 1) ^ 2))
        atTop (𝓝 (sin (2 * x))) := by
      have harg : π * (2 * (x / π)) = 2 * x := by field_simp [pi_ne_zero]
      simpa [Function.comp_def, harg] using
        (tendsto_euler_sin_prod (2 * (x / π))).comp (tendsto_id.const_mul_atTop' two_pos)
    have hden_lim := hsin_x.const_mul 2
    have hden_ne : 2 * sin x ≠ 0 := mul_ne_zero two_ne_zero hsin
    have hdiv := hsin_2x.div hden_lim hden_ne
    rw [show sin (2 * x) / (2 * sin x) = cos x by rw [sin_two_mul]; field_simp [hsin]] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hden_lim.eventually_ne hden_ne] with n hn
    dsimp only [Pi.div_apply]
    rw [euler_sin_prod_two_mul]
    have hfac :
        π * (2 * (x / π)) *
            ((∏ k ∈ Finset.range n, (1 - (2 * x / ((2 * k + 1 : ℝ) * π)) ^ 2)) *
              ∏ k ∈ Finset.range n, (1 - (x / π) ^ 2 / ((k : ℝ) + 1) ^ 2)) =
          (∏ k ∈ Finset.range n, (1 - (2 * x / ((2 * k + 1 : ℝ) * π)) ^ 2)) *
            (2 * (π * (x / π) *
              ∏ k ∈ Finset.range n, (1 - (x / π) ^ 2 / ((k : ℝ) + 1) ^ 2))) := by
      ring
    rw [hfac, mul_div_cancel_right₀ _ hn]

/-! ### Odd-reciprocal Dirichlet/zeta Bernoulli series -/

/-- For every `m ≥ 1`, `|(bernoulli (2 * m) : ℝ)| = (-1) ^ (m + 1) * bernoulli (2 * m)`. -/
theorem abs_bernoulli_two_mul (m : ℕ) (hm : 1 ≤ m) :
    |(bernoulli (2 * m) : ℝ)| = (-1 : ℝ) ^ (m + 1) * (bernoulli (2 * m) : ℝ) := by
  have hz := hasSum_zeta_nat (by omega : m ≠ 0)
  have hpos_sum : 0 < (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * π ^ (2 * m) *
      (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) := by
    have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ (2 * m) ≤ _ :=
      hz.summable.le_tsum 1 (fun n _ ↦ by positivity)
    rw [hz.tsum_eq] at h1
    simpa using lt_of_lt_of_le zero_lt_one (by simpa using h1)
  have hfac_pos : 0 < (2 : ℝ) ^ (2 * m - 1) * π ^ (2 * m) / ((2 * m).factorial : ℝ) := by
    positivity [pi_pos]
  rw [show (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * π ^ (2 * m) *
      (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ) =
      ((-1 : ℝ) ^ (m + 1) * (bernoulli (2 * m) : ℝ)) *
        ((2 : ℝ) ^ (2 * m - 1) * π ^ (2 * m) / ((2 * m).factorial : ℝ)) by ring] at hpos_sum
  have hsign_pos := pos_of_mul_pos_left hpos_sum hfac_pos.le
  rw [← abs_of_pos hsign_pos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- Odd-reciprocal Bernoulli summation identity: for every `m ≥ 1`,
`∑_{k=0}^∞ (2 k + 1)^{-2 m} = (4^m - 1) |B_{2 m}| π^{2 m} / (2 (2 m)!)`. -/
theorem hasSum_inv_odd_pow (m : ℕ) (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ ((2 * k + 1 : ℝ) ^ (2 * m))⁻¹)
      (((4 : ℝ) ^ m - 1) * |(bernoulli (2 * m) : ℝ)| * π ^ (2 * m) /
        (2 * ((2 * m).factorial : ℝ))) := by
  have hz := hasSum_zeta_nat (by omega : m ≠ 0)
  set S : ℝ := (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * π ^ (2 * m) *
      (bernoulli (2 * m) : ℝ) / ((2 * m).factorial : ℝ)
  have h4 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
  have heven : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((2 * k : ℕ) : ℝ) ^ (2 * m))
      (((4 : ℝ) ^ m)⁻¹ * S) := by
    refine (hz.mul_left ((4 : ℝ) ^ m)⁻¹).congr_fun fun k ↦ ?_
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow, h4]; ring
  have hodd_summable : Summable (fun k : ℕ ↦ (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * m)) :=
    hz.summable.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  have hsum_eq := hz.unique (heven.even_add_odd hodd_summable.hasSum)
  have hodd_val : ∑' k : ℕ, (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * m) =
      (1 - ((4 : ℝ) ^ m)⁻¹) * S := by linarith
  have hfinal : (1 - ((4 : ℝ) ^ m)⁻¹) * S =
      ((4 : ℝ) ^ m - 1) * |(bernoulli (2 * m) : ℝ)| * π ^ (2 * m) /
        (2 * ((2 * m).factorial : ℝ)) := by
    have h2pow : (2 : ℝ) ^ (2 * m - 1) = (4 : ℝ) ^ m / 2 := by
      rw [← h4, eq_div_iff (two_ne_zero' ℝ), ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
    have h4ne : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hfacne : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
    rw [abs_bernoulli_two_mul m hm]; simp only [S]; rw [h2pow]; field_simp [h4ne, hfacne]
  have hodd_hasSum : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ (2 * m))
      (((4 : ℝ) ^ m - 1) * |(bernoulli (2 * m) : ℝ)| * π ^ (2 * m) /
        (2 * ((2 * m).factorial : ℝ))) := by
    rw [← hfinal, ← hodd_val]; exact hodd_summable.hasSum
  exact hodd_hasSum.congr_fun fun k ↦ by push_cast; rw [one_div]

/-- Specialization of `hasSum_inv_odd_pow` at `m = 1`: `∑_{k=0}^∞ (2 k + 1)^{-2} = π^2 / 8`. -/
theorem hasSum_inv_odd_sq :
    HasSum (fun k : ℕ ↦ ((2 * k + 1 : ℝ) ^ 2)⁻¹) (π ^ 2 / 8) := by
  have h := hasSum_inv_odd_pow 1 le_rfl
  rw [show 2 * 1 = 2 by rfl, bernoulli_two] at h
  convert h using 1; norm_num [Nat.factorial]; ring

/-! ### Log-cosine Taylor coefficients and Maclaurin series -/

/-- The `m`-th even Taylor coefficient of `-Real.log (Real.cos y)`:
`logCosCoeff 0 = 0`, and for `m ≥ 1`,
`logCosCoeff m = (4^m - 1) |B_{2 m}| 2^{2 m} / (2 m (2 m)!)`. -/
noncomputable def logCosCoeff : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    ((4 : ℝ) ^ (m + 1) - 1) * |(bernoulli (2 * (m + 1)) : ℝ)| * (2 : ℝ) ^ (2 * (m + 1)) /
      (2 * ((m + 1 : ℕ) : ℝ) * ((2 * (m + 1)).factorial : ℝ))

/-- Zeroth log-cosine coefficient vanishes. -/
@[simp, grind =]
lemma logCosCoeff_zero : logCosCoeff 0 = 0 := rfl

/-- Closed-form Bernoulli expression for `logCosCoeff m` at `m ≥ 1`. -/
theorem logCosCoeff_def {m : ℕ} (hm : 1 ≤ m) :
    logCosCoeff m =
      ((4 : ℝ) ^ m - 1) * |(bernoulli (2 * m) : ℝ)| * (2 : ℝ) ^ (2 * m) /
        (2 * (m : ℝ) * ((2 * m).factorial : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0); rfl

/-- Equivalent `4^m`-factored Bernoulli form
`4^m (4^m - 1) |B_{2 m}| / (2 m (2 m)!)` for `m ≥ 1`. -/
theorem logCosCoeff_eq_four_pow {m : ℕ} (hm : 1 ≤ m) :
    logCosCoeff m =
      (4 : ℝ) ^ m * ((4 : ℝ) ^ m - 1) * |(bernoulli (2 * m) : ℝ)| /
        (2 * (m : ℝ) * ((2 * m).factorial : ℝ)) := by
  rw [logCosCoeff_def hm, show (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m by rw [pow_mul]; norm_num]; ring

/-- Concrete evaluation `logCosCoeff 1 = 1 / 2`. -/
theorem logCosCoeff_one : logCosCoeff 1 = 1 / 2 := by
  rw [logCosCoeff_def le_rfl, show 2 * 1 = 2 by rfl, bernoulli_two]; norm_num [Nat.factorial]

/-- Concrete evaluation `logCosCoeff 2 = 1 / 12`. -/
theorem logCosCoeff_two : logCosCoeff 2 = 1 / 12 := by
  rw [logCosCoeff_def (by decide), show 2 * 2 = 4 by rfl, bernoulli_four]; norm_num [Nat.factorial]

/-- Concrete evaluation `logCosCoeff 3 = 1 / 45`. -/
theorem logCosCoeff_three : logCosCoeff 3 = 1 / 45 := by
  rw [logCosCoeff_def (by decide), show 2 * 3 = 6 by rfl, bernoulli_six]; norm_num [Nat.factorial]

private lemma hasSum_inv_odd_pow_eq_logCosCoeff (m : ℕ) (hm : 1 ≤ m) :
    HasSum (fun k : ℕ ↦ (2 / ((2 * k + 1 : ℝ) * π)) ^ (2 * m) / (m : ℝ)) (logCosCoeff m) := by
  have h := (hasSum_inv_odd_pow m hm).mul_left ((2 / π) ^ (2 * m) / (m : ℝ))
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hfac_ne : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
  convert h using 1
  · ext k
    have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    rw [div_pow, mul_pow, div_pow]; field_simp [pi_ne_zero, hk, hm_ne]
  · rw [logCosCoeff_def hm, div_pow]; field_simp [pi_ne_zero, hm_ne, hfac_ne]

/-- Strict positivity `0 < logCosCoeff m` for every `m ≥ 1`. -/
theorem logCosCoeff_pos {m : ℕ} (hm : 1 ≤ m) : 0 < logCosCoeff m := by
  have h := hasSum_inv_odd_pow_eq_logCosCoeff m hm
  have h0 : (2 / ((2 * (0 : ℕ) + 1 : ℝ) * π)) ^ (2 * m) / (m : ℝ) ≤ logCosCoeff m := by
    rw [← h.tsum_eq]
    exact h.summable.le_tsum 0 (fun k _ ↦ by positivity [pi_pos])
  exact lt_of_lt_of_le (by positivity [pi_pos]) h0

/-- Nonnegativity `0 ≤ logCosCoeff m` for every `m : ℕ`. -/
theorem logCosCoeff_nonneg (m : ℕ) : 0 ≤ logCosCoeff m := by
  cases m with
  | zero => simp
  | succ m => exact (logCosCoeff_pos (Nat.succ_pos m)).le

/-- Geometric upper bound `logCosCoeff m ≤ (2 / π)^(2 m) * (π^2 / 8)` for every `m ≥ 1`. -/
theorem logCosCoeff_le (m : ℕ) (hm : 1 ≤ m) :
    logCosCoeff m ≤ (2 / π) ^ (2 * m) * (π ^ 2 / 8) := by
  refine hasSum_le (fun k ↦ ?_) (hasSum_inv_odd_pow_eq_logCosCoeff m hm)
    (hasSum_inv_odd_sq.mul_left ((2 / π) ^ (2 * m)))
  have hk1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hinv : ((2 * (k : ℝ) + 1) ^ (2 * m))⁻¹ ≤ ((2 * (k : ℝ) + 1) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hk1 (by omega : 2 ≤ 2 * m))
  rw [show (2 / ((2 * (k : ℝ) + 1) * π)) ^ (2 * m) / (m : ℝ) =
      (2 / π) ^ (2 * m) * (((2 * (k : ℝ) + 1) ^ (2 * m))⁻¹ / (m : ℝ)) by
    rw [div_pow, mul_pow, div_pow]; field_simp [pi_ne_zero]]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity [pi_pos])
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact (div_le_self (by positivity) hm1).trans hinv

/-- Convergent Maclaurin power series for `-Real.log (Real.cos y)` on `|y| < π / 2`:
`∑_{m=0}^∞ logCosCoeff (m + 1) * y^{2 (m + 1)} = -Real.log (Real.cos y)`. -/
theorem hasSum_neg_log_cos {y : ℝ} (hy : |y| < π / 2) :
    HasSum (fun m : ℕ ↦ logCosCoeff (m + 1) * y ^ (2 * (m + 1))) (-log (cos y)) := by
  have hcos_pos : 0 < cos y := cos_pos_of_mem_Ioo (abs_lt.mp hy)
  let t : ℕ → ℝ := fun k ↦ (2 * y / ((2 * (k : ℝ) + 1) * π)) ^ 2
  have ht_nonneg : ∀ k, 0 ≤ t k := fun k ↦ sq_nonneg _
  have ht_lt_one : ∀ k, t k < 1 := by
    intro k
    have hden_pos : 0 < (2 * (k : ℝ) + 1) * π := by positivity [pi_pos]
    have hk1 : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have habs : |2 * y / ((2 * (k : ℝ) + 1) * π)| < 1 := by
      rw [abs_div, abs_of_pos hden_pos, div_lt_one hden_pos, abs_mul, abs_of_pos two_pos]
      calc
        2 * |y| < 1 * π := by linarith
        _ ≤ (2 * (k : ℝ) + 1) * π := mul_le_mul_of_nonneg_right hk1 pi_pos.le
    simpa [t, sq_abs] using pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
  have hterm_pos : ∀ k, 0 < 1 - t k := fun k ↦ sub_pos.mpr (ht_lt_one k)
  have hneg_log_nonneg : ∀ k, 0 ≤ -log (1 - t k) := fun k ↦
    neg_nonneg.mpr (log_nonpos (hterm_pos k).le (sub_le_self 1 (ht_nonneg k)))
  have hlog_prod : HasSum (fun k : ℕ ↦ -log (1 - t k)) (-log (cos y)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hneg_log_nonneg]
    refine (((continuousAt_log hcos_pos.ne').neg.tendsto).comp
      (tendsto_weierstrass_cos_prod y)).congr fun n ↦ ?_
    simp only [Function.comp_def, Pi.neg_apply, t]
    rw [log_prod (fun k _ ↦ (hterm_pos k).ne'), ← Finset.sum_neg_distrib]
  have hinner : ∀ k : ℕ, HasSum (fun m : ℕ ↦ (t k) ^ (m + 1) / ((m : ℝ) + 1)) (-log (1 - t k)) :=
    fun k ↦ by
      simpa using hasSum_pow_div_log_of_abs_lt_one
        (by rw [abs_of_nonneg (ht_nonneg k)]; exact ht_lt_one k)
  have houter : ∀ m : ℕ, HasSum (fun k : ℕ ↦ (t k) ^ (m + 1) / ((m : ℝ) + 1))
      (logCosCoeff (m + 1) * y ^ (2 * (m + 1))) := fun m ↦ by
    refine ((hasSum_inv_odd_pow_eq_logCosCoeff (m + 1) (Nat.succ_pos m)).mul_right
      (y ^ (2 * (m + 1)))).congr_fun fun k ↦ ?_
    simp only [t, Nat.cast_add, Nat.cast_one]
    rw [show 2 * y / ((2 * (k : ℝ) + 1) * π) = (2 / ((2 * (k : ℝ) + 1) * π)) * y by ring,
      ← pow_mul, mul_pow, div_mul_eq_mul_div]
  have henn :
      ENNReal.ofReal (-log (cos y)) =
        ∑' m : ℕ, ENNReal.ofReal (logCosCoeff (m + 1) * y ^ (2 * (m + 1))) := by
    calc
      ENNReal.ofReal (-log (cos y))
          = ∑' k : ℕ, ENNReal.ofReal (-log (1 - t k)) := by
            rw [← hlog_prod.tsum_eq,
              ENNReal.ofReal_tsum_of_nonneg hneg_log_nonneg hlog_prod.summable]
      _ = ∑' k : ℕ, ∑' m : ℕ, ENNReal.ofReal ((t k) ^ (m + 1) / ((m : ℝ) + 1)) :=
            tsum_congr fun k ↦ by
              rw [← (hinner k).tsum_eq,
                ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity [ht_nonneg k])
                  (hinner k).summable]
      _ = ∑' m : ℕ, ∑' k : ℕ, ENNReal.ofReal ((t k) ^ (m + 1) / ((m : ℝ) + 1)) := tsum_comm
      _ = ∑' m : ℕ, ENNReal.ofReal (logCosCoeff (m + 1) * y ^ (2 * (m + 1))) :=
            tsum_congr fun m ↦ by
              rw [← (houter m).tsum_eq,
                ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity [ht_nonneg k])
                  (houter m).summable]
  have hterm_nonneg : ∀ m : ℕ, 0 ≤ logCosCoeff (m + 1) * y ^ (2 * (m + 1)) := fun m ↦
    mul_nonneg (logCosCoeff_nonneg (m + 1)) (by rw [pow_mul]; positivity)
  have hsummable : Summable (fun m : ℕ ↦ logCosCoeff (m + 1) * y ^ (2 * (m + 1))) := by
    have hnn : Summable (fun m : ℕ ↦ (logCosCoeff (m + 1) * y ^ (2 * (m + 1))).toNNReal) := by
      rw [← ENNReal.tsum_coe_ne_top_iff_summable]
      simpa only [ENNReal.ofReal] using (henn ▸ ENNReal.ofReal_ne_top : _ ≠ ⊤)
    exact (NNReal.summable_coe.mpr hnn).congr fun m ↦ Real.coe_toNNReal _ (hterm_nonneg m)
  have htsum_eq : ∑' m : ℕ, logCosCoeff (m + 1) * y ^ (2 * (m + 1)) = -log (cos y) := by
    have h1 := ENNReal.ofReal_tsum_of_nonneg hterm_nonneg hsummable
    rw [← henn] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hterm_nonneg)
      (neg_nonneg.mpr (log_nonpos hcos_pos.le (cos_le_one y)))).mp h1
  rw [← htsum_eq]
  exact hsummable.hasSum

/-- Quadratic upper bound `Real.log (Real.cos y) ≤ -(y ^ 2 / 2)` for `|y| < π / 2`. -/
theorem log_cos_le_neg_sq_div_two {y : ℝ} (hy : |y| < π / 2) :
    log (cos y) ≤ -(y ^ 2 / 2) := by
  have h := hasSum_neg_log_cos hy
  have h0 : logCosCoeff 1 * y ^ 2 ≤ -log (cos y) := by
    rw [← h.tsum_eq]
    simpa using h.summable.le_tsum 0 fun m _ ↦
      mul_nonneg (logCosCoeff_nonneg (m + 1)) (by rw [pow_mul]; positivity)
  rw [logCosCoeff_one] at h0; linarith

/-- Strict quadratic upper bound `Real.log (Real.cos y) < -(y ^ 2 / 2)` for `y ≠ 0` with
`|y| < π / 2`. -/
theorem log_cos_lt_neg_sq_div_two {y : ℝ} (hy0 : y ≠ 0) (hy : |y| < π / 2) :
    log (cos y) < -(y ^ 2 / 2) := by
  have h := hasSum_neg_log_cos hy
  have h01 : ∑ m ∈ Finset.range 2, logCosCoeff (m + 1) * y ^ (2 * (m + 1)) ≤ -log (cos y) := by
    rw [← h.tsum_eq]
    exact h.summable.sum_le_tsum (Finset.range 2) fun m _ ↦
      mul_nonneg (logCosCoeff_nonneg (m + 1)) (by rw [pow_mul]; positivity)
  rw [Finset.sum_range_succ, Finset.sum_range_one, logCosCoeff_one, logCosCoeff_two] at h01
  have hy4 : 0 < y ^ 4 := by positivity
  linarith

/-- Quantitative finite Taylor remainder estimate for `-Real.log (Real.cos y)` on `|y| ≤ r < π / 2`:
the tail starting at degree `2 (N + 1)` is bounded by a geometric majorant. -/
theorem abs_neg_log_cos_sub_sum_le (N : ℕ) {r y : ℝ} (hr : r < π / 2) (hy : |y| ≤ r) :
    |(-log (cos y)) - ∑ m ∈ Finset.Icc 1 N, logCosCoeff m * y ^ (2 * m)| ≤
      (π ^ 2 / 8) * (1 - (2 * r / π) ^ 2)⁻¹ * (2 / π) ^ (2 * (N + 1)) *
        |y| ^ (2 * (N + 1)) := by
  have hr_nonneg : 0 ≤ r := (abs_nonneg y).trans hy
  have hsum_eq : ∑ m ∈ Finset.Icc 1 N, logCosCoeff m * y ^ (2 * m) =
      ∑ m ∈ Finset.range N, logCosCoeff (m + 1) * y ^ (2 * (m + 1)) := by
    symm
    refine Finset.sum_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega),
        by have := Finset.mem_Icc.mp hb; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_eq]
  have htail : HasSum (fun j : ℕ ↦ logCosCoeff (j + N + 1) * y ^ (2 * (j + N + 1)))
      ((-log (cos y)) - ∑ m ∈ Finset.range N, logCosCoeff (m + 1) * y ^ (2 * (m + 1))) := by
    simpa [add_assoc] using (hasSum_nat_add_iff' N).mpr (hasSum_neg_log_cos (hy.trans_lt hr))
  rw [abs_of_nonneg (by
    rw [← htail.tsum_eq]
    exact tsum_nonneg fun j ↦ mul_nonneg (logCosCoeff_nonneg _) (by rw [pow_mul]; positivity))]
  have hq_lt_one : (2 * r / π) ^ 2 < 1 := by
    have h1 : 2 * r / π < 1 := (div_lt_one pi_pos).mpr (by linarith)
    have h0 : 0 ≤ 2 * r / π := by positivity [pi_pos]
    nlinarith
  have hgeom := (hasSum_geometric_of_lt_one (sq_nonneg _) hq_lt_one).mul_left
    ((π ^ 2 / 8) * (2 / π) ^ (2 * (N + 1)) * |y| ^ (2 * (N + 1)))
  have hbound := hasSum_le (fun j ↦ ?_) htail hgeom
  · exact hbound.trans_eq (by ring)
  · rw [show y ^ (2 * (j + N + 1)) = |y| ^ (2 * (j + N + 1)) by rw [pow_mul, pow_mul, sq_abs]]
    have h1 : logCosCoeff (j + N + 1) * |y| ^ (2 * (j + N + 1)) ≤
        ((2 / π) ^ (2 * (j + N + 1)) * (π ^ 2 / 8)) * |y| ^ (2 * (j + N + 1)) :=
      mul_le_mul_of_nonneg_right (logCosCoeff_le (j + N + 1) (Nat.succ_pos _)) (by positivity)
    have hsplit : ((2 / π) ^ (2 * (j + N + 1)) * (π ^ 2 / 8)) * |y| ^ (2 * (j + N + 1)) =
        (π ^ 2 / 8) * (2 / π) ^ (2 * (N + 1)) * |y| ^ (2 * (N + 1)) *
          ((2 * |y| / π) ^ 2) ^ j := by
      have hj : ((2 * |y| / π) ^ 2) ^ j = (2 / π) ^ (2 * j) * |y| ^ (2 * j) := by
        rw [pow_mul, pow_mul, ← mul_pow]; congr 1; ring
      rw [show 2 * (j + N + 1) = 2 * (N + 1) + 2 * j by omega, pow_add, pow_add, hj]; ring
    exact h1.trans (hsplit ▸ mul_le_mul_of_nonneg_left (by gcongr) (by positivity [pi_pos]))

/-- Variant of `abs_neg_log_cos_sub_sum_le` isolating the leading quadratic term `y ^ 2 / 2`:
for `|y| ≤ r < π / 2`, `log (cos y) + y^2 / 2 + ∑_{m=2}^{N+1} logCosCoeff m * y^{2 m}`
satisfies the degree-`2 (N + 2)` remainder bound. -/
theorem abs_log_cos_add_sq_div_two_add_sum_le (N : ℕ) {r y : ℝ} (hr : r < π / 2)
    (hy : |y| ≤ r) :
    |log (cos y) + y ^ 2 / 2 + ∑ m ∈ Finset.Icc 2 (N + 1), logCosCoeff m * y ^ (2 * m)| ≤
      (π ^ 2 / 8) * (1 - (2 * r / π) ^ 2)⁻¹ * (2 / π) ^ (2 * (N + 2)) *
        |y| ^ (2 * (N + 2)) := by
  have hsum : ∑ m ∈ Finset.Icc 1 (N + 1), logCosCoeff m * y ^ (2 * m) =
      y ^ 2 / 2 + ∑ m ∈ Finset.Icc 2 (N + 1), logCosCoeff m * y ^ (2 * m) := by
    rw [show Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), logCosCoeff_one]
    ring
  rw [show log (cos y) + y ^ 2 / 2 + ∑ m ∈ Finset.Icc 2 (N + 1), logCosCoeff m * y ^ (2 * m) =
      -((-log (cos y)) - ∑ m ∈ Finset.Icc 1 (N + 1), logCosCoeff m * y ^ (2 * m)) by
      rw [hsum]; ring, abs_neg]
  exact abs_neg_log_cos_sub_sum_le (N + 1) hr hy

/-! ### Even and odd Gaussian moments and exponential tail bounds -/

/-- For every `k : ℕ` and `b > 0`, `y ↦ y ^ k * exp (-b * y ^ 2)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_pow_mul_exp_neg_mul_sq (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : ℝ ↦ y ^ k * exp (-b * y ^ 2)) := by
  refine (integrable_rpow_mul_exp_neg_mul_sq hb
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < (k : ℝ))).congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [rpow_natCast]

/-- For every `k : ℕ` and `b > 0`, `y ↦ |y| ^ k * exp (-b * y ^ 2)` is Lebesgue integrable
on `ℝ`. -/
theorem integrable_abs_pow_mul_exp_neg_mul_sq (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : ℝ ↦ |y| ^ k * exp (-b * y ^ 2)) := by
  refine (integrable_pow_mul_exp_neg_mul_sq k hb).norm.congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (exp_pos _)]

/-- For every `k : ℕ`, `y ↦ y ^ k * exp (-(y ^ 2 / 2))` is Lebesgue integrable on `ℝ`. -/
theorem integrable_pow_mul_exp_neg_sq_div_two (k : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ k * exp (-(y ^ 2 / 2))) := by
  refine (integrable_pow_mul_exp_neg_mul_sq k (by norm_num : (0 : ℝ) < 1 / 2)).congr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  ring_nf

/-- Even standard Gaussian moments: for every `k : ℕ`,
`∫ y, y^{2 k} * exp (-(y^2 / 2)) = √(2 π) * (2 k)! / (2^k * k!)`. -/
theorem integral_even_pow_mul_exp_neg_sq_div_two (k : ℕ) :
    ∫ y : ℝ, y ^ (2 * k) * exp (-(y ^ 2 / 2)) =
      √(2 * π) * ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by
  have hgauss := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 k
  have hpdf : ∫ y : ℝ, (y - 0) ^ (2 * k) ∂ProbabilityTheory.gaussianReal 0 1 =
      (√(2 * π))⁻¹ * ∫ y : ℝ, y ^ (2 * k) * exp (-(y ^ 2 / 2)) := by
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
    congr 1 with y
    simp only [sub_zero, smul_eq_mul, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one]
    rw [show -(y ^ 2) / 2 = -(y ^ 2 / 2) by ring]; ring
  rw [hpdf] at hgauss
  have hsqrt : √(2 * π) ≠ 0 := (sqrt_pos.mpr (by positivity [pi_pos])).ne'
  have hraw : ∫ y : ℝ, y ^ (2 * k) * exp (-(y ^ 2 / 2)) = √(2 * π) * ((2 * k - 1 : ℕ)‼ : ℝ) := by
    have h1 := congr_arg (√(2 * π) * ·) hgauss
    simp only [NNReal.coe_one, one_pow, one_mul] at h1
    rwa [← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul] at h1
  rw [hraw]
  have hdf : ((2 * k - 1 : ℕ)‼ : ℝ) =
      ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by
    cases k with
    | zero => simp
    | succ k =>
      have hnat : (2 * (k + 1)).factorial =
          (2 ^ (k + 1) * (k + 1).factorial) * (2 * (k + 1) - 1)‼ := by
        have h3 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, h3,
          Nat.factorial_eq_mul_doubleFactorial (2 * k + 1), ← h3,
          Nat.doubleFactorial_two_mul (k + 1)]
      have hreal : ((2 * (k + 1)).factorial : ℝ) =
          ((2 : ℝ) ^ (k + 1) * ((k + 1).factorial : ℝ)) * ((2 * (k + 1) - 1 : ℕ)‼ : ℝ) := by
        exact_mod_cast hnat
      rw [hreal, mul_div_cancel_left₀ _ (by positivity)]
  rw [hdf, mul_div_assoc]

/-- Odd standard Gaussian moments vanish: for every `k : ℕ`,
`∫ y, y^{2 k + 1} * exp (-(y^2 / 2)) = 0`. -/
theorem integral_odd_pow_mul_exp_neg_sq_div_two (k : ℕ) :
    ∫ y : ℝ, y ^ (2 * k + 1) * exp (-(y ^ 2 / 2)) = 0 := by
  have hneg : ∫ y : ℝ, y ^ (2 * k + 1) * exp (-(y ^ 2 / 2)) =
      -(∫ y : ℝ, y ^ (2 * k + 1) * exp (-(y ^ 2 / 2))) := by
    calc
      ∫ y : ℝ, y ^ (2 * k + 1) * exp (-(y ^ 2 / 2))
          = ∫ y : ℝ, (-y) ^ (2 * k + 1) * exp (-((-y) ^ 2 / 2)) :=
            (MeasureTheory.integral_neg_eq_self _ _).symm
      _ = ∫ y : ℝ, -(y ^ (2 * k + 1) * exp (-(y ^ 2 / 2))) := by
            congr 1 with y
            rw [(odd_two_mul_add_one k).neg_pow, neg_sq, neg_mul]
      _ = -(∫ y : ℝ, y ^ (2 * k + 1) * exp (-(y ^ 2 / 2))) := integral_neg _
  linarith

/-- Exponential Gaussian tail bound: for every `k : ℕ` and `κ ≥ 0`,
`∫_{|y| ≥ κ} |y|^k * exp (-(y^2 / 2)) ≤ exp (-(κ^2 / 4)) * ∫ |y|^k * exp (-(y^2 / 4))`. -/
theorem integral_abs_pow_mul_exp_neg_sq_div_two_tail_le (k : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∫ y in {y : ℝ | κ ≤ |y|}, |y| ^ k * exp (-(y ^ 2 / 2)) ≤
      exp (-(κ ^ 2 / 4)) * ∫ y : ℝ, |y| ^ k * exp (-(y ^ 2 / 4)) := by
  have hint_half : Integrable (fun y : ℝ ↦ |y| ^ k * exp (-(y ^ 2 / 2))) :=
    (integrable_abs_pow_mul_exp_neg_mul_sq k (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (Filter.Eventually.of_forall fun y ↦ by ring_nf)
  have hint_quarter : Integrable (fun y : ℝ ↦ |y| ^ k * exp (-(y ^ 2 / 4))) :=
    (integrable_abs_pow_mul_exp_neg_mul_sq k (by norm_num : (0 : ℝ) < 1 / 4)).congr
      (Filter.Eventually.of_forall fun y ↦ by ring_nf)
  have hmono_set :
      ∫ y in {y : ℝ | κ ≤ |y|}, |y| ^ k * exp (-(y ^ 2 / 2)) ≤
        ∫ y in {y : ℝ | κ ≤ |y|}, exp (-(κ ^ 2 / 4)) * (|y| ^ k * exp (-(y ^ 2 / 4))) := by
    refine MeasureTheory.setIntegral_mono_on hint_half.integrableOn
      (hint_quarter.const_mul _).integrableOn
      (measurableSet_le measurable_const continuous_abs.measurable) fun y hy ↦ ?_
    have hsq : κ ^ 2 ≤ y ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ hκ hy 2
    have hexp_split : exp (-(y ^ 2 / 2)) = exp (-(y ^ 2 / 4)) * exp (-(y ^ 2 / 4)) := by
      rw [← exp_add]; congr 1; ring
    rw [hexp_split, show |y| ^ k * (exp (-(y ^ 2 / 4)) * exp (-(y ^ 2 / 4))) =
        exp (-(y ^ 2 / 4)) * (|y| ^ k * exp (-(y ^ 2 / 4))) by ring]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by positivity)
  calc
    ∫ y in {y : ℝ | κ ≤ |y|}, |y| ^ k * exp (-(y ^ 2 / 2))
        ≤ ∫ y in {y : ℝ | κ ≤ |y|}, exp (-(κ ^ 2 / 4)) * (|y| ^ k * exp (-(y ^ 2 / 4))) :=
          hmono_set
    _ = exp (-(κ ^ 2 / 4)) * ∫ y in {y : ℝ | κ ≤ |y|}, |y| ^ k * exp (-(y ^ 2 / 4)) :=
          integral_const_mul _ _
    _ ≤ exp (-(κ ^ 2 / 4)) * ∫ y : ℝ, |y| ^ k * exp (-(y ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left
            (MeasureTheory.setIntegral_le_integral hint_quarter
              (Filter.Eventually.of_forall fun y ↦ by positivity))
            (exp_pos _).le

end Real
