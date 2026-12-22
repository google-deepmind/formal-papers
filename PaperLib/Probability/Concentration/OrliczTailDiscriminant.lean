module

public import PaperLib.Probability.Concentration.OrliczTaylorPositivity

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Asymptotic Tail, Initial-Index, and Global Orlicz Discriminant Positivity

This module establishes the global quadratic discriminant inequalities underlying the sharp
$\log 2$ variance proxy bound for sub-Gaussian Orlicz $\psi_2$ norms:

1. **Asymptotic tail discriminant ($m = k + 1 \ge 8$)**: for $u = x^2 / \log 2 \ge 1$ and
   $k \ge 7$, factorial ratio induction from $m = 8$ and $m = 9$ proves the discriminant bound.
2. **Initial index ($k = 0$)**: explicit square-completed quadratics in $u \in [0, 1]$ and
   $y = u - 1 \ge 0$ close $k = 0$ for all $x \in \mathbb{R}$.
3. **All-index quadratic positivity**: combining $k = 0$, $u \le 1$, $1 \le k \le 6$ ($u \ge 1$),
   and $k \ge 7$ ($u \ge 1$) establishes nonnegativity of every split quadratic form.

## Main declarations

- `ProbabilityTheory.orliczDiscriminant_all`: unified quadratic discriminant inequality for all
  `x : ℝ` and `k : ℕ`.
- `ProbabilityTheory.orliczSplitQuad_nonneg`: nonnegativity of each split quadratic term in
  `t : ℝ` across all `x : ℝ` and `k : ℕ`.

Auxiliary case-split lemmas:
- `ProbabilityTheory.orliczDiscriminant_of_ge_eight`: discriminant inequality for
  `1 ≤ x ^ 2 / Real.log 2` and `7 ≤ k` (even-gap index `m = k + 1 ≥ 8`).
- `ProbabilityTheory.orliczDiscriminant_zero`: initial-index (`k = 0`) discriminant inequality
  for all `x : ℝ`.

## References

- Leskelä–Zhukov (2026), *Electronic Communications in Probability*, Theorem 1.1.
* Tianyi Ma, Kabir A. Verchand, Chao Gao, Richard J. Samworth, *Adaptive confidence intervals
  with missing data*, arXiv:2609.28336 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

private lemma log_two_bounds : (693 / 1000 : ℝ) < Real.log 2 ∧ Real.log 2 < 6932 / 10000 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

/-- Quadratic discriminant inequality for `7 ≤ k` (even-gap index `m = k + 1 ≥ 8`) on the
large-argument domain `1 ≤ x ^ 2 / Real.log 2`. -/
theorem orliczDiscriminant_of_ge_eight {x : ℝ} (h1u : 1 ≤ x ^ 2 / Real.log 2)
    {k : ℕ} (hk : 7 ≤ k) :
    0 ≤ orliczEvenGap x (k + 1) ∧ 0 ≤ orliczEvenGap x (k + 2) ∧
      orliczOddGap x (k + 1) ^ 2 ≤
        4 * orliczSplitRem k * orliczSplitWeight (k + 1) *
          orliczEvenGap x (k + 1) * orliczEvenGap x (k + 2) := by
  set m := k + 1
  have hm8 : 8 ≤ m := by omega
  have hLpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set u := x ^ 2 / Real.log 2
  have hu0 : 0 ≤ u := div_nonneg (sq_nonneg x) hLpos.le
  have h_one_term : ∀ n ≥ 6,
      (Real.log 2 ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
        (orliczPolyCoeff n - (orliczCenterCoeff n : ℝ)) * u ^ n ≤ orliczEvenGap x n := by
    intro n hn
    have hpoly := orliczExpWeight_ge_poly x n
    have hn_mem : n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hle : orliczPolyCoeff n * u ^ n ≤
        ∑ j ∈ Finset.range (n + 1), orliczPolyCoeff j * u ^ j :=
      Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (orliczPolyCoeff_nonneg j) (pow_nonneg hu0 j)) hn_mem
    have hdiff : (orliczPolyCoeff n - (orliczCenterCoeff n : ℝ)) * u ^ n ≤
        orliczExpWeight x - (orliczCenterCoeff n : ℝ) * u ^ n := by
      linarith
    rw [orliczEvenGap_eq_scale]
    calc (Real.log 2 ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
          (orliczPolyCoeff n - (orliczCenterCoeff n : ℝ)) * u ^ n
        = (Real.log 2 ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
            ((orliczPolyCoeff n - (orliczCenterCoeff n : ℝ)) * u ^ n) := by ring
      _ ≤ (Real.log 2 ^ n / ((2 : ℝ) ^ n * (n.factorial : ℝ))) *
            (orliczExpWeight x - (orliczCenterCoeff n : ℝ) * u ^ n) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
  have hd_nn : ∀ n ≥ 6, 0 ≤ orliczPolyCoeff n - (orliczCenterCoeff n : ℝ) := fun n hn ↦
    sub_nonneg.mpr (orliczCenterCoeff_le_polyCoeff hn)
  have ha1 := h_one_term m (by omega)
  have ha2 := h_one_term (m + 1) (by omega)
  have ha1_nn : 0 ≤ orliczEvenGap x m :=
    le_trans (mul_nonneg (mul_nonneg (by positivity) (hd_nn m (by omega))) (pow_nonneg hu0 m)) ha1
  have ha2_nn : 0 ≤ orliczEvenGap x (m + 1) :=
    le_trans (mul_nonneg (mul_nonneg (by positivity) (hd_nn (m + 1) (by omega)))
      (pow_nonneg hu0 (m + 1))) ha2
  refine ⟨ha1_nn, ha2_nn, ?_⟩
  have hdisc : 4 * orliczSplitRem k * orliczSplitWeight (k + 1) = 3 / 4 := by
    have hk4 : ∃ j, k = (j + 1) + 4 := ⟨k - 5, by omega⟩
    rcases hk4 with ⟨j, rfl⟩
    rw [show j + 1 + 4 = (j + 4) + 1 by omega, orliczSplitRem_succ,
      show j + 4 + 1 = (j + 1) + 4 by omega, orliczSplitWeight_add_four,
      show (j + 1) + 4 + 1 = (j + 2) + 4 by omega, orliczSplitWeight_add_four]
    norm_num
  rw [hdisc]
  have hb_ub : orliczOddGap x m ^ 2 ≤
      (Real.log 2 ^ (2 * m + 1) / (((2 * m + 1).factorial : ℝ) ^ 2)) * u ^ (2 * m + 1) := by
    have hxpow : x ^ (2 * m) = Real.log 2 ^ m * u ^ m := by
      simp only [u, pow_mul, ← mul_pow, mul_div_cancel₀ _ hLpos.ne']
    have hxsq : x ^ 2 = Real.log 2 * u := (mul_div_cancel₀ _ hLpos.ne').symm
    rw [orliczOddGap_eq, div_pow, mul_pow, hxsq, hxpow]
    have hm1 : 1 ≤ u ^ m := one_le_pow₀ h1u
    have hsq_le : (u ^ m - 1) ^ 2 ≤ u ^ (2 * m) := by
      have : u ^ (2 * m) - (u ^ m - 1) ^ 2 = 2 * u ^ m - 1 := by rw [pow_mul]; ring
      nlinarith [pow_nonneg hu0 m]
    have hnum_le : Real.log 2 * u * (Real.log 2 ^ m * u ^ m - Real.log 2 ^ m) ^ 2 ≤
        Real.log 2 ^ (2 * m + 1) * u ^ (2 * m + 1) := by
      calc Real.log 2 * u * (Real.log 2 ^ m * u ^ m - Real.log 2 ^ m) ^ 2
          = Real.log 2 ^ (2 * m + 1) * (u * (u ^ m - 1) ^ 2) := by
            rw [show 2 * m + 1 = 1 + (m + m) by omega, pow_add, pow_add]; ring
        _ ≤ Real.log 2 ^ (2 * m + 1) * (u * u ^ (2 * m)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le hu0) (by positivity)
        _ = Real.log 2 ^ (2 * m + 1) * u ^ (2 * m + 1) := by rw [pow_succ' u (2 * m)]
    rw [div_le_iff₀ (by positivity)]
    calc Real.log 2 * u * (Real.log 2 ^ m * u ^ m - Real.log 2 ^ m) ^ 2
        ≤ Real.log 2 ^ (2 * m + 1) * u ^ (2 * m + 1) := hnum_le
      _ = Real.log 2 ^ (2 * m + 1) / (((2 * m + 1).factorial : ℝ) ^ 2) *
            u ^ (2 * m + 1) * (((2 * m + 1).factorial : ℝ) ^ 2) := by
          have : (((2 * m + 1).factorial : ℝ) ^ 2) ≠ 0 := by positivity
          field_simp [this]
  have ha_lb : (3 / 4 : ℝ) *
      ((Real.log 2 ^ (2 * m + 1) /
        ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
        (orliczPolyCoeff m - (orliczCenterCoeff m : ℝ)) *
        (orliczPolyCoeff (m + 1) - (orliczCenterCoeff (m + 1) : ℝ))) * u ^ (2 * m + 1) ≤
      (3 / 4 : ℝ) * orliczEvenGap x m * orliczEvenGap x (m + 1) := by
    have hmul := mul_le_mul ha1 ha2
      (mul_nonneg (mul_nonneg (by positivity) (hd_nn (m + 1) (by omega)))
        (pow_nonneg hu0 (m + 1))) ha1_nn
    have heq : (3 / 4 : ℝ) *
        ((Real.log 2 ^ (2 * m + 1) /
          ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
          (orliczPolyCoeff m - (orliczCenterCoeff m : ℝ)) *
          (orliczPolyCoeff (m + 1) - (orliczCenterCoeff (m + 1) : ℝ))) * u ^ (2 * m + 1) =
        (3 / 4 : ℝ) *
          (((Real.log 2 ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ))) *
            (orliczPolyCoeff m - (orliczCenterCoeff m : ℝ)) * u ^ m) *
          ((Real.log 2 ^ (m + 1) / ((2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ))) *
            (orliczPolyCoeff (m + 1) - (orliczCenterCoeff (m + 1) : ℝ)) * u ^ (m + 1))) := by
      rw [show 2 * m + 1 = m + (m + 1) by omega, pow_add, pow_add, pow_add]; ring
    rw [heq, mul_assoc (3 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hmul (by norm_num)
  refine le_trans hb_ub (le_trans ?_ ha_lb)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu0 _)
  by_cases hm8_eq : m = 8
  · rw [hm8_eq]
    have hLlo := log_two_bounds.1.le
    have hL7 : (693 / 1000 : ℝ) ^ 7 ≤ Real.log 2 ^ 7 := pow_le_pow_left₀ (by norm_num) hLlo 7
    have hL8 : (693 / 1000 : ℝ) ^ 8 ≤ Real.log 2 ^ 8 := pow_le_pow_left₀ (by norm_num) hLlo 8
    have hd8_lo : ((693 / 1000 : ℝ) ^ 7 / (2 * ((8 : ℕ).factorial : ℝ)) -
        ((2 : ℝ) ^ 8 * ((8 : ℕ).factorial : ℝ)) / ((16 : ℕ).factorial : ℝ)) ≤
        orliczPolyCoeff 8 - (orliczCenterCoeff 8 : ℝ) := by
      rw [orliczPolyCoeff_succ, orliczCenterCoeff_eq]; push_cast
      have : (693 / 1000 : ℝ) ^ 7 / (2 * ((8 : ℕ).factorial : ℝ)) ≤
          Real.log 2 ^ 7 / (2 * ((8 : ℕ).factorial : ℝ)) := by gcongr
      linarith
    have hd9_lo : ((693 / 1000 : ℝ) ^ 8 / (2 * ((9 : ℕ).factorial : ℝ)) -
        ((2 : ℝ) ^ 9 * ((9 : ℕ).factorial : ℝ)) / ((18 : ℕ).factorial : ℝ)) ≤
        orliczPolyCoeff 9 - (orliczCenterCoeff 9 : ℝ) := by
      rw [orliczPolyCoeff_succ, orliczCenterCoeff_eq]; push_cast
      have : (693 / 1000 : ℝ) ^ 8 / (2 * ((9 : ℕ).factorial : ℝ)) ≤
          Real.log 2 ^ 8 / (2 * ((9 : ℕ).factorial : ℝ)) := by gcongr
      linarith
    have hnat8 : 2 ^ 9 * 1000 ^ 7 * ((8 : ℕ).factorial) ^ 2 ≤ 693 ^ 7 * (16 : ℕ).factorial := by
      decide
    have hnat9 : 2 ^ 10 * 1000 ^ 8 * ((9 : ℕ).factorial) ^ 2 ≤ 693 ^ 8 * (18 : ℕ).factorial := by
      decide
    have hnat_prod : 4 * 2 ^ 17 * (8 : ℕ).factorial * (9 : ℕ).factorial *
        (2 * 1000 ^ 7 * (8 : ℕ).factorial * (16 : ℕ).factorial) *
        (2 * 1000 ^ 8 * (9 : ℕ).factorial * (18 : ℕ).factorial) ≤
        3 * ((17 : ℕ).factorial) ^ 2 *
          (693 ^ 7 * (16 : ℕ).factorial - 2 ^ 9 * 1000 ^ 7 * ((8 : ℕ).factorial) ^ 2) *
          (693 ^ 8 * (18 : ℕ).factorial - 2 ^ 10 * 1000 ^ 8 * ((9 : ℕ).factorial) ^ 2) := by
      decide
    have hr8_nn : 0 ≤ (693 / 1000 : ℝ) ^ 7 / (2 * ((8 : ℕ).factorial : ℝ)) -
        ((2 : ℝ) ^ 8 * ((8 : ℕ).factorial : ℝ)) / ((16 : ℕ).factorial : ℝ) := by
      have h8r : (2 : ℝ) ^ 9 * 1000 ^ 7 * ((8 : ℕ).factorial : ℝ) ^ 2 ≤
          693 ^ 7 * ((16 : ℕ).factorial : ℝ) := by exact_mod_cast hnat8
      rw [sub_nonneg, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hr9_nn : 0 ≤ (693 / 1000 : ℝ) ^ 8 / (2 * ((9 : ℕ).factorial : ℝ)) -
        ((2 : ℝ) ^ 9 * ((9 : ℕ).factorial : ℝ)) / ((18 : ℕ).factorial : ℝ) := by
      have h9r : (2 : ℝ) ^ 10 * 1000 ^ 8 * ((9 : ℕ).factorial : ℝ) ^ 2 ≤
          693 ^ 8 * ((18 : ℕ).factorial : ℝ) := by exact_mod_cast hnat9
      rw [sub_nonneg, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hq89 : (1 : ℝ) / (((17 : ℕ).factorial : ℝ) ^ 2) ≤
        (3 / 4 : ℝ) * (1 / ((2 : ℝ) ^ 17 * ((8 : ℕ).factorial : ℝ) *
          ((9 : ℕ).factorial : ℝ))) *
        ((693 / 1000 : ℝ) ^ 7 / (2 * ((8 : ℕ).factorial : ℝ)) -
          ((2 : ℝ) ^ 8 * ((8 : ℕ).factorial : ℝ)) / ((16 : ℕ).factorial : ℝ)) *
        ((693 / 1000 : ℝ) ^ 8 / (2 * ((9 : ℕ).factorial : ℝ)) -
          ((2 : ℝ) ^ 9 * ((9 : ℕ).factorial : ℝ)) / ((18 : ℕ).factorial : ℝ)) := by
      have hpr : (4 : ℝ) * 2 ^ 17 * ((8 : ℕ).factorial : ℝ) * ((9 : ℕ).factorial : ℝ) *
          (2 * 1000 ^ 7 * ((8 : ℕ).factorial : ℝ) * ((16 : ℕ).factorial : ℝ)) *
          (2 * 1000 ^ 8 * ((9 : ℕ).factorial : ℝ) * ((18 : ℕ).factorial : ℝ)) ≤
          3 * (((17 : ℕ).factorial : ℝ) ^ 2) *
            (693 ^ 7 * ((16 : ℕ).factorial : ℝ) -
              2 ^ 9 * 1000 ^ 7 * ((8 : ℕ).factorial : ℝ) ^ 2) *
            (693 ^ 8 * ((18 : ℕ).factorial : ℝ) -
              2 ^ 10 * 1000 ^ 8 * ((9 : ℕ).factorial : ℝ) ^ 2) := by
        zify [hnat8, hnat9] at hnat_prod
        exact_mod_cast hnat_prod
      have hdiff8 : (693 / 1000 : ℝ) ^ 7 / (2 * ((8 : ℕ).factorial : ℝ)) -
          ((2 : ℝ) ^ 8 * ((8 : ℕ).factorial : ℝ)) / ((16 : ℕ).factorial : ℝ) =
          (693 ^ 7 * ((16 : ℕ).factorial : ℝ) -
            2 ^ 9 * 1000 ^ 7 * ((8 : ℕ).factorial : ℝ) ^ 2) /
          (2 * 1000 ^ 7 * ((8 : ℕ).factorial : ℝ) * ((16 : ℕ).factorial : ℝ)) := by
        field_simp
      have hdiff9 : (693 / 1000 : ℝ) ^ 8 / (2 * ((9 : ℕ).factorial : ℝ)) -
          ((2 : ℝ) ^ 9 * ((9 : ℕ).factorial : ℝ)) / ((18 : ℕ).factorial : ℝ) =
          (693 ^ 8 * ((18 : ℕ).factorial : ℝ) -
            2 ^ 10 * 1000 ^ 8 * ((9 : ℕ).factorial : ℝ) ^ 2) /
          (2 * 1000 ^ 8 * ((9 : ℕ).factorial : ℝ) * ((18 : ℕ).factorial : ℝ)) := by
        field_simp
      rw [hdiff8, hdiff9]
      rw [show (3 / 4 : ℝ) * (1 / ((2 : ℝ) ^ 17 * ((8 : ℕ).factorial : ℝ) *
            ((9 : ℕ).factorial : ℝ))) *
          ((693 ^ 7 * ((16 : ℕ).factorial : ℝ) - 2 ^ 9 * 1000 ^ 7 * ((8 : ℕ).factorial : ℝ) ^ 2) /
            (2 * 1000 ^ 7 * ((8 : ℕ).factorial : ℝ) * ((16 : ℕ).factorial : ℝ))) *
          ((693 ^ 8 * ((18 : ℕ).factorial : ℝ) - 2 ^ 10 * 1000 ^ 8 * ((9 : ℕ).factorial : ℝ) ^ 2) /
            (2 * 1000 ^ 8 * ((9 : ℕ).factorial : ℝ) * ((18 : ℕ).factorial : ℝ))) =
          (3 * (693 ^ 7 * ((16 : ℕ).factorial : ℝ) -
              2 ^ 9 * 1000 ^ 7 * ((8 : ℕ).factorial : ℝ) ^ 2) *
            (693 ^ 8 * ((18 : ℕ).factorial : ℝ) -
              2 ^ 10 * 1000 ^ 8 * ((9 : ℕ).factorial : ℝ) ^ 2)) /
          (4 * 2 ^ 17 * ((8 : ℕ).factorial : ℝ) * ((9 : ℕ).factorial : ℝ) *
            (2 * 1000 ^ 7 * ((8 : ℕ).factorial : ℝ) * ((16 : ℕ).factorial : ℝ)) *
            (2 * 1000 ^ 8 * ((9 : ℕ).factorial : ℝ) * ((18 : ℕ).factorial : ℝ))) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hmul_d := mul_le_mul hd8_lo hd9_lo hr9_nn (le_trans hr8_nn hd8_lo)
    have hscale : Real.log 2 ^ 17 * (1 / (((17 : ℕ).factorial : ℝ) ^ 2)) ≤
        Real.log 2 ^ 17 *
          ((3 / 4 : ℝ) * (1 / ((2 : ℝ) ^ 17 * ((8 : ℕ).factorial : ℝ) *
            ((9 : ℕ).factorial : ℝ))) *
          (orliczPolyCoeff 8 - (orliczCenterCoeff 8 : ℝ)) *
          (orliczPolyCoeff 9 - (orliczCenterCoeff 9 : ℝ))) := by
      refine mul_le_mul_of_nonneg_left (le_trans hq89 ?_) (by positivity)
      have hc_nn : 0 ≤ (3 / 4 : ℝ) * (1 / ((2 : ℝ) ^ 17 * ((8 : ℕ).factorial : ℝ) *
          ((9 : ℕ).factorial : ℝ))) := by positivity
      calc (3 / 4 : ℝ) * (1 / ((2 : ℝ) ^ 17 * ((8 : ℕ).factorial : ℝ) *
              ((9 : ℕ).factorial : ℝ))) *
            ((693 / 1000 : ℝ) ^ 7 / (2 * ((8 : ℕ).factorial : ℝ)) -
              ((2 : ℝ) ^ 8 * ((8 : ℕ).factorial : ℝ)) / ((16 : ℕ).factorial : ℝ)) *
            ((693 / 1000 : ℝ) ^ 8 / (2 * ((9 : ℕ).factorial : ℝ)) -
              ((2 : ℝ) ^ 9 * ((9 : ℕ).factorial : ℝ)) / ((18 : ℕ).factorial : ℝ))
          = ((3 / 4 : ℝ) * (1 / ((2 : ℝ) ^ 17 * ((8 : ℕ).factorial : ℝ) *
              ((9 : ℕ).factorial : ℝ)))) *
            (((693 / 1000 : ℝ) ^ 7 / (2 * ((8 : ℕ).factorial : ℝ)) -
              ((2 : ℝ) ^ 8 * ((8 : ℕ).factorial : ℝ)) / ((16 : ℕ).factorial : ℝ)) *
            ((693 / 1000 : ℝ) ^ 8 / (2 * ((9 : ℕ).factorial : ℝ)) -
              ((2 : ℝ) ^ 9 * ((9 : ℕ).factorial : ℝ)) / ((18 : ℕ).factorial : ℝ))) := by ring
        _ ≤ ((3 / 4 : ℝ) * (1 / ((2 : ℝ) ^ 17 * ((8 : ℕ).factorial : ℝ) *
              ((9 : ℕ).factorial : ℝ)))) *
            ((orliczPolyCoeff 8 - (orliczCenterCoeff 8 : ℝ)) *
              (orliczPolyCoeff 9 - (orliczCenterCoeff 9 : ℝ))) :=
            mul_le_mul_of_nonneg_left hmul_d hc_nn
        _ = _ := by ring
    linarith [show Real.log 2 ^ (2 * 8 + 1) / (((2 * 8 + 1).factorial : ℝ) ^ 2) =
      Real.log 2 ^ 17 * (1 / (((17 : ℕ).factorial : ℝ) ^ 2)) by ring,
      show (3 / 4 : ℝ) * (Real.log 2 ^ (2 * 8 + 1) / ((2 : ℝ) ^ (2 * 8 + 1) *
        ((8 : ℕ).factorial : ℝ) * ((8 + 1).factorial : ℝ)) *
        (orliczPolyCoeff 8 - (orliczCenterCoeff 8 : ℝ)) *
        (orliczPolyCoeff (8 + 1) - (orliczCenterCoeff (8 + 1) : ℝ))) =
        Real.log 2 ^ 17 * ((3 / 4 : ℝ) * (1 / ((2 : ℝ) ^ 17 * ((8 : ℕ).factorial : ℝ) *
          ((9 : ℕ).factorial : ℝ))) * (orliczPolyCoeff 8 - (orliczCenterCoeff 8 : ℝ)) *
          (orliczPolyCoeff 9 - (orliczCenterCoeff 9 : ℝ))) by ring]
  · have hm9 : 9 ≤ m := by omega
    have hthree_fifths : ∀ n ≥ 9, (3 / 5 : ℝ) * orliczPolyCoeff n ≤
        orliczPolyCoeff n - (orliczCenterCoeff n : ℝ) := by
      intro n hn
      suffices hle : (orliczCenterCoeff n : ℝ) ≤ (2 / 5 : ℝ) * orliczPolyCoeff n by linarith
      induction n, hn using Nat.le_induction with
      | base =>
        have hnat : 5 * 2 ^ 10 * 13 ^ 8 * ((9 : ℕ).factorial) ^ 2 ≤
            2 * 9 ^ 8 * (18 : ℕ).factorial := by decide
        have hnat_r : (5 : ℝ) * 2 ^ 10 * 13 ^ 8 * ((9 : ℕ).factorial : ℝ) ^ 2 ≤
            2 * 9 ^ 8 * ((18 : ℕ).factorial : ℝ) := by exact_mod_cast hnat
        have hL8 : (9 / 13 : ℝ) ^ 8 ≤ Real.log 2 ^ 8 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [log_two_bounds.1]) 8
        rw [orliczCenterCoeff_eq, orliczPolyCoeff_succ]; push_cast
        have hbase : ((2 : ℝ) ^ 9 * ((9 : ℕ).factorial : ℝ)) / ((18 : ℕ).factorial : ℝ) ≤
            (2 / 5 : ℝ) * ((9 / 13 : ℝ) ^ 8 / (2 * ((9 : ℕ).factorial : ℝ))) := by
          rw [div_pow, show (2 / 5 : ℝ) * (9 ^ 8 / 13 ^ 8 / (2 * ((9 : ℕ).factorial : ℝ))) =
              (2 * 9 ^ 8 : ℝ) / (5 * 2 * 13 ^ 8 * ((9 : ℕ).factorial : ℝ)) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        exact le_trans hbase (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hL8 (by positivity)) (by norm_num))
      | succ n hn ih =>
        rw [orliczCenterCoeff_ratio, orliczPolyCoeff_ratio (by omega)]
        have hLlo : (693 / 1000 : ℝ) ≤ Real.log 2 := log_two_bounds.1.le
        have hstep : (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) ≤ Real.log 2 / ((n + 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          push_cast
          have hnr : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          nlinarith
        have hc_nn : 0 ≤ (orliczCenterCoeff n : ℝ) := by rw [orliczCenterCoeff_eq]; positivity
        calc (orliczCenterCoeff n : ℝ) / ((2 * n + 1 : ℕ) : ℝ)
            = (orliczCenterCoeff n : ℝ) * (1 / ((2 * n + 1 : ℕ) : ℝ)) := by ring
          _ ≤ (orliczCenterCoeff n : ℝ) * (Real.log 2 / ((n + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep hc_nn
          _ ≤ ((2 / 5 : ℝ) * orliczPolyCoeff n) * (Real.log 2 / ((n + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right ih (by positivity)
          _ = (2 / 5 : ℝ) * (orliczPolyCoeff n * (Real.log 2 / ((n + 1 : ℕ) : ℝ))) := by ring
    have hd1 := hthree_fifths m hm9
    have hd2 := hthree_fifths (m + 1) (by omega)
    have hmul_35 : (9 / 25 : ℝ) * (orliczPolyCoeff m * orliczPolyCoeff (m + 1)) ≤
        (orliczPolyCoeff m - (orliczCenterCoeff m : ℝ)) *
          (orliczPolyCoeff (m + 1) - (orliczCenterCoeff (m + 1) : ℝ)) := by
      have hm1 := mul_le_mul hd1 hd2
        (mul_nonneg (by norm_num) (orliczPolyCoeff_nonneg (m + 1))) (hd_nn m (by omega))
      linarith
    have ho_prod : orliczPolyCoeff m * orliczPolyCoeff (m + 1) =
        Real.log 2 ^ (2 * m - 1) / (4 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, orliczPolyCoeff_succ, orliczPolyCoeff_succ]
      rw [← hm_eq, show 2 * m - 1 = (m - 1) + m by omega, pow_add]
      ring
    have hkey_all : ∀ n ≥ 9,
        (2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 2 * ((n + 1).factorial : ℝ) ^ 2 ≤
          (27 / 400 : ℝ) * Real.log 2 ^ (2 * n - 1) * (((2 * n + 1).factorial : ℝ) ^ 2) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        have hnat : 400 * 13 ^ 17 * 2 ^ 19 * ((9 : ℕ).factorial) ^ 2 * ((10 : ℕ).factorial) ^ 2 ≤
            27 * 9 ^ 17 * ((19 : ℕ).factorial) ^ 2 := by decide
        have hnat_r : (400 : ℝ) * 13 ^ 17 * 2 ^ 19 * ((9 : ℕ).factorial : ℝ) ^ 2 *
            ((10 : ℕ).factorial : ℝ) ^ 2 ≤
            27 * 9 ^ 17 * ((19 : ℕ).factorial : ℝ) ^ 2 := by exact_mod_cast hnat
        have hrat_r : (2 : ℝ) ^ 19 * ((9 : ℕ).factorial : ℝ) ^ 2 *
            ((10 : ℕ).factorial : ℝ) ^ 2 ≤
            (27 / 400 : ℝ) * (9 / 13 : ℝ) ^ 17 * (((19 : ℕ).factorial : ℝ) ^ 2) := by
          rw [div_pow, show (27 / 400 : ℝ) * (9 ^ 17 / 13 ^ 17) * (((19 : ℕ).factorial : ℝ) ^ 2) =
              (27 * 9 ^ 17 * ((19 : ℕ).factorial : ℝ) ^ 2) / (400 * 13 ^ 17) by ring,
            le_div_iff₀ (by positivity)]
          linarith
        have hLpow : (9 / 13 : ℝ) ^ 17 ≤ Real.log 2 ^ 17 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [log_two_bounds.1]) 17
        rw [show 2 * 9 - 1 = 17 from rfl, show 2 * 9 + 1 = 19 from rfl]
        exact le_trans hrat_r (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLpow (by norm_num)) (by positivity))
      | succ n hn ih =>
        have hLlo : (693 / 1000 : ℝ) ≤ Real.log 2 := log_two_bounds.1.le
        have hnr : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hstep_sq : ((n : ℝ) + 2) ^ 2 ≤ (Real.log 2 * (2 * (n : ℝ) + 3)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by nlinarith) 2
        have hlhs_eq : (2 : ℝ) ^ (2 * (n + 1) + 1) * ((n + 1).factorial : ℝ) ^ 2 *
            ((n + 2).factorial : ℝ) ^ 2 =
            ((2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) ^ 2 * ((n + 1).factorial : ℝ) ^ 2) *
              (4 * ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2) ^ 2) := by
          rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add,
            Nat.factorial_succ (n + 1), Nat.factorial_succ n]
          push_cast; ring
        have hrhs_eq : (27 / 400 : ℝ) * Real.log 2 ^ (2 * (n + 1) - 1) *
            (((2 * (n + 1) + 1).factorial : ℝ) ^ 2) =
            ((27 / 400 : ℝ) * Real.log 2 ^ (2 * n - 1) * (((2 * n + 1).factorial : ℝ) ^ 2)) *
              (4 * ((n : ℝ) + 1) ^ 2 * (Real.log 2 * (2 * (n : ℝ) + 3)) ^ 2) := by
          rw [show 2 * (n + 1) - 1 = (2 * n - 1) + 2 by omega, pow_add,
            show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega,
            Nat.factorial_succ (2 * n + 2), Nat.factorial_succ (2 * n + 1)]
          push_cast; ring
        rw [hlhs_eq, hrhs_eq]
        exact mul_le_mul ih (mul_le_mul_of_nonneg_left hstep_sq (by positivity))
          (by positivity) (by positivity)
    have hkey := hkey_all m hm9
    have hdiv : Real.log 2 ^ (2 * m + 1) / (((2 * m + 1).factorial : ℝ) ^ 2) ≤
        (27 / 100 : ℝ) * (Real.log 2 ^ (2 * m + 1) /
          ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
          (Real.log 2 ^ (2 * m - 1) / (4 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) := by
      rw [show (27 / 100 : ℝ) * (Real.log 2 ^ (2 * m + 1) /
            ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
          (Real.log 2 ^ (2 * m - 1) / (4 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) =
          (27 * (Real.log 2 ^ (2 * m + 1) * Real.log 2 ^ (2 * m - 1))) /
          (400 * ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) ^ 2 *
            ((m + 1).factorial : ℝ) ^ 2)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      calc Real.log 2 ^ (2 * m + 1) * (400 * ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) ^ 2 *
              ((m + 1).factorial : ℝ) ^ 2))
          = 400 * Real.log 2 ^ (2 * m + 1) *
              ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) ^ 2 *
                ((m + 1).factorial : ℝ) ^ 2) := by ring
        _ ≤ 400 * Real.log 2 ^ (2 * m + 1) *
              ((27 / 400 : ℝ) * Real.log 2 ^ (2 * m - 1) *
                (((2 * m + 1).factorial : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = 27 * (Real.log 2 ^ (2 * m + 1) * Real.log 2 ^ (2 * m - 1)) *
              (((2 * m + 1).factorial : ℝ) ^ 2) := by ring
    have hcoeff_prod : (27 / 100 : ℝ) * (Real.log 2 ^ (2 * m + 1) /
        ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
        (Real.log 2 ^ (2 * m - 1) / (4 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) ≤
        (3 / 4 : ℝ) * (Real.log 2 ^ (2 * m + 1) /
          ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)) *
          (orliczPolyCoeff m - (orliczCenterCoeff m : ℝ)) *
          (orliczPolyCoeff (m + 1) - (orliczCenterCoeff (m + 1) : ℝ))) := by
      have h9 := mul_le_mul_of_nonneg_left hmul_35 (by positivity :
        0 ≤ (3 / 4 : ℝ) * (Real.log 2 ^ (2 * m + 1) /
          ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))))
      rw [ho_prod] at h9
      calc (27 / 100 : ℝ) * (Real.log 2 ^ (2 * m + 1) /
              ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
            (Real.log 2 ^ (2 * m - 1) / (4 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)))
          = (3 / 4 : ℝ) * (Real.log 2 ^ (2 * m + 1) /
              ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
            ((9 / 25 : ℝ) * (Real.log 2 ^ (2 * m - 1) /
              (4 * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)))) := by ring
        _ ≤ (3 / 4 : ℝ) * (Real.log 2 ^ (2 * m + 1) /
              ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ))) *
            ((orliczPolyCoeff m - (orliczCenterCoeff m : ℝ)) *
              (orliczPolyCoeff (m + 1) - (orliczCenterCoeff (m + 1) : ℝ))) := h9
        _ = (3 / 4 : ℝ) * (Real.log 2 ^ (2 * m + 1) /
              ((2 : ℝ) ^ (2 * m + 1) * (m.factorial : ℝ) * ((m + 1).factorial : ℝ)) *
              (orliczPolyCoeff m - (orliczCenterCoeff m : ℝ)) *
              (orliczPolyCoeff (m + 1) - (orliczCenterCoeff (m + 1) : ℝ))) := by ring
    exact le_trans hdiv hcoeff_prod

/-- Initial-index (`k = 0`) case-split lemma for `orliczDiscriminant_all`, valid for all
`x : ℝ`. -/
theorem orliczDiscriminant_zero (x : ℝ) :
    0 ≤ orliczEvenGap x 1 ∧ 0 ≤ orliczEvenGap x 2 ∧
      orliczOddGap x 1 ^ 2 ≤
        4 * orliczSplitRem 0 * orliczSplitWeight 1 *
          orliczEvenGap x 1 * orliczEvenGap x 2 := by
  have hLpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set u := x ^ 2 / Real.log 2
  set y := u - 1
  have hu0 : 0 ≤ u := div_nonneg (sq_nonneg x) hLpos.le
  have h1y : 0 ≤ 1 + Real.log 2 * y / 3 := by
    have hLhi := log_two_bounds.2.le
    have hy1 : -1 ≤ y := by linarith
    by_cases hy0 : 0 ≤ y
    · positivity
    · have hy_neg : y ≤ 0 := le_of_not_ge hy0
      have hmul : (6932 / 10000 : ℝ) * y ≤ Real.log 2 * y := mul_le_mul_of_nonpos_right hLhi hy_neg
      linarith
  have ha1_lb := orliczEvenGap_one_ge x
  have ha1_nn : 0 ≤ orliczEvenGap x 1 := le_trans (mul_nonneg (by positivity) h1y) ha1_lb
  have hc2 : (orliczCenterCoeff 2 : ℝ) = 1 / 3 := by
    rw [orliczCenterCoeff_eq]; push_cast; norm_num [Nat.factorial]
  have ha2_nn : 0 ≤ orliczEvenGap x 2 := by
    by_cases hu1 : u ≤ 1
    · exact (orliczEvenGap_ge_of_sq_div_log_two_le_one hu1 (by omega)).1
    · have h1u : 1 ≤ u := le_of_not_ge hu1
      have hsub := (orliczExpWeight_sub_center_two_ge h1u).1
      rw [orliczEvenGap_eq_scale, hc2]
      exact mul_nonneg (by positivity) hsub
  refine ⟨ha1_nn, ha2_nn, ?_⟩
  have hsw : 4 * orliczSplitRem 0 * orliczSplitWeight 1 = 21 / 10 := by
    rw [orliczSplitRem_zero, orliczSplitWeight_one]; norm_num
  rw [hsw]
  have hb_eq : orliczOddGap x 1 ^ 2 = Real.log 2 ^ 3 * y ^ 2 * (u / 36) := by
    have hxsq : x ^ 2 = Real.log 2 * u := (mul_div_cancel₀ _ hLpos.ne').symm
    rw [orliczOddGap_eq]
    simp only [mul_one, pow_one, Nat.factorial]
    rw [div_pow, mul_pow, hxsq]
    have hsq : Real.log 2 * u - Real.log 2 = Real.log 2 * y := by simp only [y]; ring
    rw [hsq]
    norm_num [Nat.factorial]; ring
  rw [hb_eq]
  have ha1_scale : (Real.log 2 ^ 2 * y ^ 2 / 4) * (1 + Real.log 2 * y / 3) ≤ orliczEvenGap x 1 := by
    linarith [show (Real.log 2 * (x ^ 2 / Real.log 2 - 1)) ^ 2 / 4 *
        (1 + Real.log 2 * (x ^ 2 / Real.log 2 - 1) / 3) =
      (Real.log 2 ^ 2 * y ^ 2 / 4) * (1 + Real.log 2 * y / 3) by simp only [y, u]; ring]
  have ha2_eq : orliczEvenGap x 2 = (Real.log 2 ^ 2 / 8) *
      (orliczExpWeight x - (1 / 3 : ℝ) * u ^ 2) := by
    rw [orliczEvenGap_eq_scale, hc2]; dsimp only [u]; norm_num
  have ha2_scale_nn : 0 ≤ (Real.log 2 ^ 2 / 8) * (orliczExpWeight x - (1 / 3 : ℝ) * u ^ 2) := by
    rw [← ha2_eq]; exact ha2_nn
  have hprod : (21 / 10 : ℝ) * ((Real.log 2 ^ 2 * y ^ 2 / 4) * (1 + Real.log 2 * y / 3)) *
      ((Real.log 2 ^ 2 / 8) * (orliczExpWeight x - (1 / 3 : ℝ) * u ^ 2)) ≤
      (21 / 10 : ℝ) * orliczEvenGap x 1 * orliczEvenGap x 2 := by
    have h1 := mul_le_mul ha1_scale (le_of_eq ha2_eq.symm) ha2_scale_nn ha1_nn
    have h2 : (21 / 10 : ℝ) *
        (((Real.log 2 ^ 2 * y ^ 2 / 4) * (1 + Real.log 2 * y / 3)) *
          ((Real.log 2 ^ 2 / 8) * (orliczExpWeight x - (1 / 3 : ℝ) * u ^ 2))) ≤
        (21 / 10 : ℝ) * (orliczEvenGap x 1 * orliczEvenGap x 2) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    linarith
  refine le_trans ?_ hprod
  have hfactor : (21 / 10 : ℝ) * ((Real.log 2 ^ 2 * y ^ 2 / 4) * (1 + Real.log 2 * y / 3)) *
      ((Real.log 2 ^ 2 / 8) * (orliczExpWeight x - (1 / 3 : ℝ) * u ^ 2)) -
      Real.log 2 ^ 3 * y ^ 2 * (u / 36) =
      Real.log 2 ^ 3 * y ^ 2 *
        ((21 / 320 : ℝ) * Real.log 2 * (1 + Real.log 2 * y / 3) *
          (orliczExpWeight x - (1 / 3 : ℝ) * u ^ 2) - u / 36) := by ring
  suffices hquad : u / 36 ≤ (21 / 320 : ℝ) * Real.log 2 * (1 + Real.log 2 * y / 3) *
      (orliczExpWeight x - (1 / 3 : ℝ) * u ^ 2) by
    have hnn : 0 ≤ Real.log 2 ^ 3 * y ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hquad) hnn
    linarith
  have hLlo := log_two_bounds.1.le
  have hLhi := log_two_bounds.2.le
  by_cases hu1 : u ≤ 1
  · have hpoly3 := orliczExpWeight_ge_poly x 3
    have hA_lb : (278 / 1000 : ℝ) + (1 / 2 + (693 / 1000 : ℝ) / 4 - 1 / 3) * u ≤
        orliczExpWeight x - (1 / 3 : ℝ) * u ^ 2 := by
      have ho0 : orliczPolyCoeff 0 * u ^ 0 = 1 - 1 / (2 * Real.log 2) := by
        rw [orliczPolyCoeff_zero, pow_zero, mul_one]
      have ho1 : orliczPolyCoeff 1 * u ^ 1 = (1 / 2) * u := by
        rw [orliczPolyCoeff_succ]; norm_num
      have ho2 : orliczPolyCoeff 2 * u ^ 2 = (Real.log 2 / 4) * u ^ 2 := by
        rw [orliczPolyCoeff_succ]; norm_num [Nat.factorial]
      have ho3 : 0 ≤ orliczPolyCoeff 3 * u ^ 3 :=
        mul_nonneg (orliczPolyCoeff_nonneg 3) (pow_nonneg hu0 3)
      have hsum3 : ∑ j ∈ Finset.range 4, orliczPolyCoeff j * u ^ j =
          orliczPolyCoeff 0 * u ^ 0 + orliczPolyCoeff 1 * u ^ 1 +
            orliczPolyCoeff 2 * u ^ 2 + orliczPolyCoeff 3 * u ^ 3 := by
        simp [Finset.sum_range_succ, add_assoc]
      have hu2_le : u ^ 2 ≤ u := by
        rw [sq]; exact mul_le_of_le_one_right hu0 hu1
      have hneg : Real.log 2 / 4 - 1 / 3 ≤ 0 := by linarith
      have hmul_neg : (Real.log 2 / 4 - 1 / 3) * u ≤ (Real.log 2 / 4 - 1 / 3) * u ^ 2 :=
        mul_le_mul_of_nonpos_left hu2_le hneg
      have hmul_lo : (693 / 1000 : ℝ) / 4 * u ≤ (Real.log 2 / 4) * u := by
        gcongr
      have hL_bound : (1 : ℝ) - 1 / (2 * Real.log 2) ≥ 278 / 1000 := by
        have : 1 / (2 * Real.log 2) ≤ 1 / (2 * (693 / 1000 : ℝ)) := by gcongr
        linarith [show (1 : ℝ) - 1 / (2 * (693 / 1000 : ℝ)) ≥ 278 / 1000 by norm_num]
      change _ ≤ orliczExpWeight x - (1 / 3 : ℝ) * (x ^ 2 / Real.log 2) ^ 2
      linarith
    have hB_lb : (1 - (6932 / 10000 : ℝ) / 3) + (6932 / 10000 : ℝ) / 3 * u ≤
        1 + Real.log 2 * y / 3 := by
      have hy0 : y ≤ 0 := sub_nonpos.mpr hu1
      have hmul : (6932 / 10000 : ℝ) * y ≤ Real.log 2 * y := mul_le_mul_of_nonpos_right hLhi hy0
      have hy_eq : u - 1 = y := rfl
      linarith
    have hA_nn : 0 ≤ (278 / 1000 : ℝ) + (1 / 2 + (693 / 1000 : ℝ) / 4 - 1 / 3) * u := by
      have hpos : (0 : ℝ) ≤ 1 / 2 + (693 / 1000 : ℝ) / 4 - 1 / 3 := by norm_num
      have := mul_nonneg hpos hu0
      linarith
    have hB_nn : 0 ≤ (1 - (6932 / 10000 : ℝ) / 3) + (6932 / 10000 : ℝ) / 3 * u := by
      have h1 : (0 : ℝ) ≤ 1 - (6932 / 10000 : ℝ) / 3 := by norm_num
      have h2 : (0 : ℝ) ≤ (6932 / 10000 : ℝ) / 3 * u := mul_nonneg (by norm_num) hu0
      linarith
    have hprod_lo : (21 / 320 : ℝ) * (693 / 1000) *
        ((1 - (6932 / 10000 : ℝ) / 3) + (6932 / 10000 : ℝ) / 3 * u) *
        ((278 / 1000 : ℝ) + (1 / 2 + (693 / 1000 : ℝ) / 4 - 1 / 3) * u) ≤
        (21 / 320 : ℝ) * Real.log 2 * (1 + Real.log 2 * y / 3) *
          (orliczExpWeight x - (1 / 3 : ℝ) * u ^ 2) := by
      have h1 : (21 / 320 : ℝ) * (693 / 1000) *
          ((1 - (6932 / 10000 : ℝ) / 3) + (6932 / 10000 : ℝ) / 3 * u) ≤
          (21 / 320 : ℝ) * Real.log 2 * (1 + Real.log 2 * y / 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hLlo (by norm_num)) hB_lb hB_nn (by positivity)
      exact mul_le_mul h1 hA_lb hA_nn (by positivity)
    set t := 1 - u
    have ht0 : 0 ≤ t := sub_nonneg.mpr hu1
    have hquad_pos : u / 36 ≤ (21 / 320 : ℝ) * (693 / 1000) *
        ((1 - (6932 / 10000 : ℝ) / 3) + (6932 / 10000 : ℝ) / 3 * u) *
        ((278 / 1000 : ℝ) + (1 / 2 + (693 / 1000 : ℝ) / 4 - 1 / 3) * u) := by
      rw [← sub_nonneg]
      have hid : (21 / 320 : ℝ) * (693 / 1000) *
          ((1 - (6932 / 10000 : ℝ) / 3) + (6932 / 10000 : ℝ) / 3 * u) *
          ((278 / 1000 : ℝ) + (1 / 2 + (693 / 1000 : ℝ) / 4 - 1 / 3) * u) - u / 36 =
          ((21 / 320 : ℝ) * (693 / 1000) * (6932 / 30000) * (1 / 2 + 693 / 4000 - 1 / 3)) *
            t ^ 2 +
          (1 / 36 - (21 / 320 : ℝ) * (693 / 1000) *
            ((1 + 6932 / 30000) * (1 / 2 + 693 / 4000 - 1 / 3) +
              (6932 / 30000) * (278 / 1000))) * t +
          ((21 / 320 : ℝ) * (693 / 1000) * (278 / 1000 + (1 / 2 + 693 / 4000 - 1 / 3)) -
            1 / 36) := by
        have ht_u : t = 1 - u := rfl
        rw [ht_u]; ring
      rw [hid]
      have hc2_nn : (0 : ℝ) ≤ (21 / 320 : ℝ) * (693 / 1000) * (6932 / 30000) *
          (1 / 2 + 693 / 4000 - 1 / 3) := by norm_num
      have hc1 : 0 ≤ 1 / 36 - (21 / 320 : ℝ) * (693 / 1000) *
          ((1 + 6932 / 30000) * (1 / 2 + 693 / 4000 - 1 / 3) +
            (6932 / 30000) * (278 / 1000)) := by norm_num
      have hc0 : 0 ≤ (21 / 320 : ℝ) * (693 / 1000) *
          (278 / 1000 + (1 / 2 + 693 / 4000 - 1 / 3)) - 1 / 36 := by norm_num
      positivity
    exact le_trans hquad_pos hprod_lo
  · have h1u : 1 ≤ u := le_of_not_ge hu1
    have hv0 : 0 ≤ y := sub_nonneg.mpr h1u
    have hA_lb2 := (orliczExpWeight_sub_center_two_ge h1u).2
    have hprod_lo : (21 / 320 : ℝ) * (693 / 1000) * (1 + (693 / 1000) * y / 3) *
        ((665 / 1000 : ℝ) + (332 / 1000 : ℝ) * y + (12 / 1000 : ℝ) * y ^ 2) ≤
        (21 / 320 : ℝ) * Real.log 2 * (1 + Real.log 2 * y / 3) *
          (orliczExpWeight x - (1 / 3 : ℝ) * u ^ 2) := by
      have hB : 1 + (693 / 1000 : ℝ) * y / 3 ≤ 1 + Real.log 2 * y / 3 := by
        gcongr
      have h1 : (21 / 320 : ℝ) * (693 / 1000) * (1 + (693 / 1000) * y / 3) ≤
          (21 / 320 : ℝ) * Real.log 2 * (1 + Real.log 2 * y / 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hLlo (by norm_num)) hB (by positivity) (by positivity)
      exact mul_le_mul h1 hA_lb2 (by positivity) (by positivity)
    have hquad_pos : u / 36 ≤ (21 / 320 : ℝ) * (693 / 1000) * (1 + (693 / 1000) * y / 3) *
        ((665 / 1000 : ℝ) + (332 / 1000 : ℝ) * y + (12 / 1000 : ℝ) * y ^ 2) := by
      have huy : u = 1 + y := by dsimp only [y]; ring
      rw [huy, ← sub_nonneg]
      let K : ℝ := (21 / 320 : ℝ) * (693 / 1000)
      let d3 : ℝ := K * (693 / 3000) * (12 / 1000)
      let d2 : ℝ := K * (12 / 1000 + (693 / 3000) * (332 / 1000))
      let d1 : ℝ := K * (332 / 1000 + (693 / 3000) * (665 / 1000)) - 1 / 36
      let d0 : ℝ := K * (665 / 1000) - 1 / 36
      have hd3_nn : 0 ≤ d3 := by dsimp only [d3, K]; norm_num
      have hd2_pos : 0 < d2 := by dsimp only [d2, K]; norm_num
      have hdisc_nn : 0 ≤ d0 - d1 ^ 2 / (4 * d2) := by dsimp only [d2, d1, d0, K]; norm_num
      have hid : K * (1 + (693 / 1000) * y / 3) *
          ((665 / 1000 : ℝ) + (332 / 1000 : ℝ) * y + (12 / 1000 : ℝ) * y ^ 2) - (1 + y) / 36 =
          d3 * y ^ 3 + d2 * (y + d1 / (2 * d2)) ^ 2 + (d0 - d1 ^ 2 / (4 * d2)) := by
        dsimp only [d3, d2, d1, d0, K]
        field_simp
        ring
      rw [hid]
      positivity
    exact le_trans hquad_pos hprod_lo

/-- All-index quadratic discriminant inequality for all `x : ℝ` and `k : ℕ`. -/
theorem orliczDiscriminant_all (x : ℝ) (k : ℕ) :
    0 ≤ orliczEvenGap x (k + 1) ∧ 0 ≤ orliczEvenGap x (k + 2) ∧
      orliczOddGap x (k + 1) ^ 2 ≤
        4 * orliczSplitRem k * orliczSplitWeight (k + 1) *
          orliczEvenGap x (k + 1) * orliczEvenGap x (k + 2) := by
  by_cases hk0 : k = 0
  · subst hk0; exact orliczDiscriminant_zero x
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_cases hu1 : x ^ 2 / Real.log 2 ≤ 1
    · exact orliczDiscriminant_of_sq_div_log_two_le_one hu1 hk1
    · have h1u : 1 ≤ x ^ 2 / Real.log 2 := le_of_not_ge hu1
      by_cases hk7 : 7 ≤ k
      · exact orliczDiscriminant_of_ge_eight h1u hk7
      · exact orliczDiscriminant_one_to_six h1u hk1 (by omega)

/-- Nonnegativity of each split quadratic term in `t : ℝ` for every `x : ℝ` and `k : ℕ`. -/
theorem orliczSplitQuad_nonneg (t x : ℝ) (k : ℕ) :
    0 ≤ orliczSplitRem k * orliczEvenGap x (k + 1) * t ^ (2 * (k + 1)) -
      orliczOddGap x (k + 1) * t ^ (2 * (k + 1) + 1) +
      orliczSplitWeight (k + 1) * orliczEvenGap x (k + 2) * t ^ (2 * (k + 2)) := by
  obtain ⟨ha1_nn, ha2_nn, hdisc⟩ := orliczDiscriminant_all x k
  have hpow_nn : 0 ≤ t ^ (2 * (k + 1)) := Even.pow_nonneg (⟨k + 1, by ring⟩) t
  have hq_nn : 0 ≤ orliczSplitRem k * orliczEvenGap x (k + 1) -
      orliczOddGap x (k + 1) * t +
      orliczSplitWeight (k + 1) * orliczEvenGap x (k + 2) * t ^ 2 := by
    have ha : 0 ≤ orliczSplitRem k * orliczEvenGap x (k + 1) :=
      mul_nonneg (orliczSplitRem_nonneg k) ha1_nn
    have hc : 0 ≤ orliczSplitWeight (k + 1) * orliczEvenGap x (k + 2) :=
      mul_nonneg (orliczSplitWeight_nonneg (k + 1)) ha2_nn
    by_cases hc0 : orliczSplitWeight (k + 1) * orliczEvenGap x (k + 2) = 0
    · have hdisc' : orliczOddGap x (k + 1) ^ 2 ≤
          (4 * orliczSplitRem k * orliczEvenGap x (k + 1)) *
            (orliczSplitWeight (k + 1) * orliczEvenGap x (k + 2)) := by
        linarith
      rw [hc0, mul_zero] at hdisc'
      rw [hc0]
      have hb0 : orliczOddGap x (k + 1) = 0 := by
        nlinarith [sq_nonneg (orliczOddGap x (k + 1))]
      rw [hb0]; nlinarith
    · have hc_pos : 0 < orliczSplitWeight (k + 1) * orliczEvenGap x (k + 2) :=
        lt_of_le_of_ne hc (Ne.symm hc0)
      nlinarith [sq_nonneg (2 * (orliczSplitWeight (k + 1) * orliczEvenGap x (k + 2)) * t -
        orliczOddGap x (k + 1))]
  have hfactor : orliczSplitRem k * orliczEvenGap x (k + 1) * t ^ (2 * (k + 1)) -
      orliczOddGap x (k + 1) * t ^ (2 * (k + 1) + 1) +
      orliczSplitWeight (k + 1) * orliczEvenGap x (k + 2) * t ^ (2 * (k + 2)) =
      t ^ (2 * (k + 1)) * (orliczSplitRem k * orliczEvenGap x (k + 1) -
        orliczOddGap x (k + 1) * t +
        orliczSplitWeight (k + 1) * orliczEvenGap x (k + 2) * t ^ 2) := by
    rw [pow_succ, show 2 * (k + 2) = 2 * (k + 1) + 2 by omega, pow_add]; ring
  rw [hfactor]
  exact mul_nonneg hpow_nn hq_nn

end ProbabilityTheory
