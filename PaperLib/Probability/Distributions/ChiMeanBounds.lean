module

public import TauCeti.Probability.Distributions.Chi.Moments

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Sharp Chi-Mean Square Upper Bound and Square-Root Increment Inequalities

Sharp rational upper bound `(𝔼[χ_k])² ≤ k - 1 / 2 + 1 / (7 k)` on the mean of the standard chi
distribution `chiMeasure k 1` for every positive integer `k ≥ 1`, together with the single-step
and telescoping square-root increment inequalities `√d - √m ≤ 𝔼[χ_d] - 𝔼[χ_m]` for `1 ≤ m ≤ d`
and an explicit non-vacuity and `k = 0` boundary sharpness witness.

## Main declarations

* `ProbabilityTheory.integral_id_chiMeasure_sq_le`: sharp rational upper bound
  `(𝔼[χ_k])² ≤ k - 1 / 2 + 1 / (7 k)` for every integer `k ≥ 1`.
* `ProbabilityTheory.sqrt_add_one_sub_sqrt_le_integral_id_chiMeasure_sub`,
  `ProbabilityTheory.sqrt_sub_sqrt_le_integral_id_chiMeasure_sub`: single-step and telescoping
  square-root increment lower bounds `√d - √m ≤ 𝔼[χ_d] - 𝔼[χ_m]`.
* `ProbabilityTheory.chiMeasure_mean_increment_witness`: `m = 1, d = 4` non-vacuity witness and
  `k = 0` boundary sharpness counterexample.

## References

* Rajarshi Saha, Varun Srivastava, Mert Pilanci, *Matrix Compression via Randomized Low Rank and
  Low Precision Factorization*, arXiv:2310.11028 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability

namespace ProbabilityTheory

/-! ### 1. Chi-mean square upper bound and square-root increment inequalities -/

section ChiMeanIncrement

private lemma integral_id_chiMeasure_mul_succ {k : ℕ} (hk : 1 ≤ k) :
    (∫ x, x ∂chiMeasure ((k + 1 : ℕ) : ℝ) 1) * (∫ x, x ∂chiMeasure (k : ℝ) 1) = (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [integral_id_chiMeasure (Nat.cast_nonneg _) zero_lt_one,
    integral_id_chiMeasure hk_pos.le zero_lt_one,
    show (((k + 1 : ℕ) : ℝ) + 1) / 2 = (k : ℝ) / 2 + 1 by push_cast; ring,
    show ((k + 1 : ℕ) : ℝ) / 2 = ((k : ℝ) + 1) / 2 by push_cast; ring,
    Real.Gamma_add_one (by positivity : (k : ℝ) / 2 ≠ 0)]
  field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < (k : ℝ) / 2)).ne',
    (Real.Gamma_pos_of_pos (by positivity : 0 < ((k : ℝ) + 1) / 2)).ne']
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma integral_id_chiMeasure_add_two {k : ℕ} (hk : 1 ≤ k) :
    (∫ x, x ∂chiMeasure ((k + 2 : ℕ) : ℝ) 1) =
      (((k : ℝ) + 1) / (k : ℝ)) * (∫ x, x ∂chiMeasure (k : ℝ) 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := (integral_id_chiMeasure_mul_succ (k := k + 1) (by omega)).trans (Nat.cast_add_one k)
  have h2 := integral_id_chiMeasure_mul_succ hk
  have hμ1_ne := (integral_id_chiMeasure_pos (Nat.cast_pos.mpr (by omega : 0 < k + 1))
    zero_lt_one).ne'
  rw [div_mul_eq_mul_div, eq_div_iff hk_pos.ne']
  exact mul_right_cancel₀ hμ1_ne (by linear_combination (k : ℝ) * h1 - ((k : ℝ) + 1) * h2)

private def chiMeanUpper (k : ℕ) : ℝ := (k : ℝ) - 1 / 2 + 1 / (7 * (k : ℝ))

private lemma chiMeanUpper_pos {k : ℕ} (hk : 1 ≤ k) : 0 < chiMeanUpper k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  dsimp only [chiMeanUpper]; linarith [show (0 : ℝ) < 1 / (7 * (k : ℝ)) by positivity]

private lemma chiMean_ratio_le_add_two_mul {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (∫ x, x ∂chiMeasure (k : ℝ) 1) ^ 2 / chiMeanUpper k ≤
      (∫ x, x ∂chiMeasure ((k + 2 * m : ℕ) : ℝ) 1) ^ 2 / chiMeanUpper (k + 2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine ih.trans ?_; set n : ℕ := k + 2 * m; have hn : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : (n : ℝ) ^ 2 * chiMeanUpper (n + 2) ≤ ((n : ℝ) + 1) ^ 2 * chiMeanUpper n := by
      have hd : ((n : ℝ) + 1) ^ 2 * chiMeanUpper n - (n : ℝ) ^ 2 * chiMeanUpper (n + 2) =
          ((n : ℝ) - 2) ^ 2 / (14 * (n : ℝ) * ((n : ℝ) + 2)) := by
        dsimp only [chiMeanUpper]; push_cast
        field_simp [hn_pos.ne', (by linarith : (n : ℝ) + 2 ≠ 0)]; ring
      linarith [show 0 ≤ ((n : ℝ) - 2) ^ 2 / (14 * (n : ℝ) * ((n : ℝ) + 2)) by positivity]
    rw [show k + 2 * (m + 1) = n + 2 by omega, integral_id_chiMeasure_add_two hn, mul_pow,
      div_pow, div_mul_eq_mul_div, div_div, div_le_div_iff₀ (chiMeanUpper_pos hn)
        (mul_pos (sq_pos_of_pos hn_pos) (chiMeanUpper_pos (by omega)))]
    exact (mul_le_mul_of_nonneg_left hstep (sq_nonneg _)).trans_eq (by ring)

/-- **Sharp chi-mean upper bound.** For every positive integer `k ≥ 1`, the standard `χ_k` mean
satisfies `(𝔼[χ_k])² ≤ k - 1 / 2 + 1 / (7 k)`. -/
theorem integral_id_chiMeasure_sq_le {k : ℕ} (hk : 1 ≤ k) :
    (∫ x, x ∂chiMeasure k 1) ^ 2 ≤ (k : ℝ) - 1 / 2 + 1 / (7 * (k : ℝ)) := by
  change (∫ x, x ∂chiMeasure (k : ℝ) 1) ^ 2 ≤ chiMeanUpper k
  rw [← div_le_one (chiMeanUpper_pos hk)]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  set n : ℕ := k + 2 * m; have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hμ_le : (∫ x, x ∂chiMeasure (n : ℝ) 1) ^ 2 ≤ (n : ℝ) := by
    have h1 := integral_id_chiMeasure_le (k := (n : ℝ)) zero_le_one; rw [one_mul] at h1
    exact (pow_le_pow_left₀ (integral_id_chiMeasure_nonneg (n : ℝ) 1) h1 2).trans_eq
      (Real.sq_sqrt (Nat.cast_nonneg n))
  have hgn_low : (n : ℝ) - 1 / 2 ≤ chiMeanUpper n := by
    dsimp only [chiMeanUpper]; linarith [show (0 : ℝ) ≤ 1 / (7 * (n : ℝ)) by positivity]
  have hden_pos : 0 < (n : ℝ) - 1 / 2 := by linarith
  have h2n_pos : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hstep1 : (n : ℝ) / ((n : ℝ) - 1 / 2) ≤ 1 + 1 / (2 * (n : ℝ) - 1) := by
    rw [one_add_div h2n_pos.ne', div_le_div_iff₀ hden_pos h2n_pos]; nlinarith
  have hstep2 : 1 / (2 * (n : ℝ) - 1) ≤ ε := by
    rw [div_le_iff₀ h2n_pos]; have hm_lt : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hn_ge : 1 + 2 * (m : ℝ) ≤ (n : ℝ) := by dsimp only [n]; push_cast; linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact (chiMean_ratio_le_add_two_mul hk m).trans
    ((div_le_div₀ (Nat.cast_nonneg n) hμ_le hden_pos hgn_low).trans (by linarith))

/-- **Single-step chi-mean increment inequality.** For every `k ≥ 1`,
`√(k + 1) - √k ≤ 𝔼[χ_{k + 1}] - 𝔼[χ_k]`. -/
theorem sqrt_add_one_sub_sqrt_le_integral_id_chiMeasure_sub {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) ≤
      (∫ x, x ∂chiMeasure ((k : ℝ) + 1) 1) - (∫ x, x ∂chiMeasure k 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set μk : ℝ := ∫ x, x ∂chiMeasure (k : ℝ) 1; set μk1 : ℝ := ∫ x, x ∂chiMeasure ((k : ℝ) + 1) 1
  have hμk_pos : 0 < μk := integral_id_chiMeasure_pos hk_pos zero_lt_one
  have hprod : μk1 * μk = (k : ℝ) := by
    simpa only [μk1, μk, Nat.cast_add_one] using integral_id_chiMeasure_mul_succ hk
  have hdiff_μ : μk1 - μk = ((k : ℝ) - μk ^ 2) / μk := by
    rw [show μk1 = (k : ℝ) / μk from (eq_div_iff hμk_pos.ne').mpr hprod]; field_simp [hμk_pos.ne']
  have hs_pos : 0 < Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) := by positivity
  have hdiff_s : Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) =
      1 / (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) := by
    rw [eq_div_iff hs_pos.ne']
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), Real.sq_sqrt hk_pos.le]
  rw [hdiff_s, hdiff_μ, div_le_div_iff₀ hs_pos hμk_pos, one_mul]
  have hsq_le : μk ^ 2 ≤ chiMeanUpper k := integral_id_chiMeasure_sq_le hk
  have hgap : 1 / 2 - 1 / (7 * (k : ℝ)) ≤ (k : ℝ) - μk ^ 2 := by
    dsimp only [chiMeanUpper] at hsq_le; linarith
  have hgap_pos : 0 < 1 / 2 - 1 / (7 * (k : ℝ)) := by
    linarith [show 1 / (7 * (k : ℝ)) ≤ 1 / 7 from (div_le_div_iff₀ (by positivity) (by norm_num)).2
      (by linarith)]
  have hprod_sqrt : (k : ℝ) + 1 / 3 ≤ Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1) :=
    (Real.le_sqrt_of_sq_le (by nlinarith)).trans_eq (Real.sqrt_mul hk_pos.le _)
  have hs_sq : 4 * (k : ℝ) + 5 / 3 ≤ (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) ^ 2 := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), Real.sq_sqrt hk_pos.le]
  have halg : chiMeanUpper k ≤ (1 / 2 - 1 / (7 * (k : ℝ))) ^ 2 * (4 * (k : ℝ) + 5 / 3) := by
    have hident : (1 / 2 - 1 / (7 * (k : ℝ))) ^ 2 * (4 * (k : ℝ) + 5 / 3) - chiMeanUpper k =
        (203 * ((k : ℝ) - 1) ^ 2 + 230 * ((k : ℝ) - 1) + 47) / (588 * (k : ℝ) ^ 2) := by
      dsimp only [chiMeanUpper]; field_simp [hk_pos.ne']; ring
    linarith [show 0 ≤ (203 * ((k : ℝ) - 1) ^ 2 + 230 * ((k : ℝ) - 1) + 47) /
      (588 * (k : ℝ) ^ 2) from div_nonneg (by nlinarith) (by positivity)]
  calc μk ≤ Real.sqrt (chiMeanUpper k) := Real.le_sqrt_of_sq_le hsq_le
    _ ≤ Real.sqrt ((1 / 2 - 1 / (7 * (k : ℝ))) ^ 2 *
          (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt (halg.trans (mul_le_mul_of_nonneg_left hs_sq (sq_nonneg _)))
    _ = (1 / 2 - 1 / (7 * (k : ℝ))) * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) := by
        rw [← mul_pow, Real.sqrt_sq (mul_nonneg hgap_pos.le hs_pos.le)]
    _ ≤ ((k : ℝ) - μk ^ 2) * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) :=
        mul_le_mul_of_nonneg_right hgap hs_pos.le

/-- **Telescoping chi-mean increment inequality.** For all integers `1 ≤ m ≤ d`,
`√d - √m ≤ 𝔼[χ_d] - 𝔼[χ_m]`. -/
theorem sqrt_sub_sqrt_le_integral_id_chiMeasure_sub {m d : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    Real.sqrt d - Real.sqrt m ≤ (∫ x, x ∂chiMeasure d 1) - (∫ x, x ∂chiMeasure m 1) := by
  induction d, hmd using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have hstep := sqrt_add_one_sub_sqrt_le_integral_id_chiMeasure_sub (le_trans hm hmk)
    rw [Nat.cast_add_one]; linarith

end ChiMeanIncrement

/-! ### 2. Non-vacuity and boundary sharpness witness -/

section Witnesses

/-- **Non-vacuity and `k = 0` boundary sharpness witness for chi-mean increments.** At `m = 1` and
`d = 4`, the telescoping increment gives `1 ≤ 𝔼[χ_4] - 𝔼[χ_1]`, whereas at `k = 0` (omitting the
hypothesis `1 ≤ k` in `sqrt_add_one_sub_sqrt_le_integral_id_chiMeasure_sub`) the inequality fails
strictly: `𝔼[χ_1] - 𝔼[χ_0] < √1 - √0`. -/
theorem chiMeasure_mean_increment_witness :
    (1 : ℝ) ≤ (∫ x, x ∂chiMeasure (4 : ℕ) 1) - (∫ x, x ∂chiMeasure (1 : ℕ) 1) ∧
      (∫ x, x ∂chiMeasure ((0 : ℝ) + 1) 1) - (∫ x, x ∂chiMeasure (0 : ℝ) 1) <
        Real.sqrt ((0 : ℝ) + 1) - Real.sqrt (0 : ℝ) := by
  refine ⟨?_, ?_⟩
  · have h := sqrt_sub_sqrt_le_integral_id_chiMeasure_sub (m := 1) (d := 4) le_rfl (by omega)
    have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, show Real.sqrt ((1 : ℕ) : ℝ) = 1 by simp] at h; linarith
  · have h0 : ∫ x, x ∂chiMeasure (0 : ℝ) 1 = 0 := by simp [chiMeasure_zero zero_lt_one]
    have hsq := integral_id_chiMeasure_sq_le (k := 1) le_rfl
    have hnn := integral_id_chiMeasure_nonneg (1 : ℝ) 1
    simp only [Nat.cast_one, zero_add, Real.sqrt_one, Real.sqrt_zero, sub_zero, h0] at hsq ⊢
    nlinarith

end Witnesses

end ProbabilityTheory
end
