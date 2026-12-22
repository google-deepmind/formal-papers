module

public import PaperLib.NumberTheory.Pretentious.Basic

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.Pretentious.Halasz
import PaperLib.NumberTheory.Pretentious.HalaszLogarithmic
import PaperLib.NumberTheory.Pretentious.LogarithmicMeanSquare
import PaperLib.NumberTheory.Sieve.LinearFormSieve
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Chebyshev

/-!
# Sharp Logarithmic Mean-Value Bound for Multiplicative Functions

Proves the sharp Granville–Soundararajan logarithmic mean-value bound for $1$-bounded
multiplicative arithmetic functions $f : \mathrm{ArithmeticFunction}\,\mathbb{C}$, with exponent
$-1/2$ on the pretentious distance squared $\mathbb{D}^2(f, 1; x)$, under standard Lean axioms:
$$\frac{1}{\log x} \left\|\sum_{1 \le n \le x} \frac{f(n)}{n}\right\|
  \le C \exp\!\left(-\frac{1}{2} \mathbb{D}^2(f, 1; x)\right) \qquad (x \ge 2),$$
together with the vanishing logarithmic mean corollary when $\mathbb{D}^2(f, 1; x) \to \infty$
and a sharpness witness showing that constant $C = 1$ fails for $f = 1$ at every $x > 1$.

## Main declarations

* `Pretentious.exists_norm_sum_Icc_div_le_log_mul_exp_neg_half_distanceSq`
* `Pretentious.tendsto_log_inv_mul_sum_Icc_div_zero`
* `Pretentious.lt_log_inv_mul_norm_sum_Icc_div_one`

## References

* Kübra Benli, Cécile Dartyge, Charlotte Dombrowsky, Paul Pollack, Lola Thompson, *On the digits
  of the sum of proper divisors*, arXiv:2607.18981 (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace Pretentious

/-! ### Section 1: Elementary summation and integral helpers -/

section ElementaryHelpers

private noncomputable def divSum (f : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, f n / (n : ℂ)

private lemma sum_Icc_one_div_le_log_add_one :
    ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (N : ℝ) + 1
  | 0, h => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := sum_Icc_one_div_le_log_add_one (m + 1) (Nat.succ_pos m)
    have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
        Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm2 hm1)
      rw [inv_div, Real.log_div hm2.ne' hm1.ne'] at h1
      linarith [show 1 - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = (1 : ℝ) / ((m + 2 : ℕ) : ℝ) by
        push_cast; field_simp; ring]
    rw [show Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    linarith

private lemma norm_divSum_le_log_add_one {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {u : ℝ} (hu : 1 ≤ u) :
    ‖divSum f u‖ ≤ Real.log u + 1 := by
  calc ‖divSum f u‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ‖f n / (n : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (1 : ℝ) / (n : ℝ) := Finset.sum_le_sum fun n _ ↦ by
        rw [norm_div, Complex.norm_natCast]
        exact div_le_div_of_nonneg_right (hf n) (Nat.cast_nonneg n)
    _ ≤ Real.log (⌊u⌋₊ : ℝ) + 1 := sum_Icc_one_div_le_log_add_one ⌊u⌋₊ (Nat.floor_pos.mpr hu)
    _ ≤ Real.log u + 1 := by
        linarith [Real.log_le_log (Nat.cast_pos.mpr (Nat.floor_pos.mpr hu))
          (Nat.floor_le (by linarith))]

private lemma geom_sum_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  have hne1 : r - 1 ≠ 0 := by linarith
  have hne2 : 1 - r ≠ 0 := by linarith
  rw [geom_sum_eq hr1.ne, show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by field_simp; ring]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) (by linarith)

private lemma integral_inv_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in Set.Ioc a b, (1 : ℝ) / u = Real.log b - Real.log a := by
  rw [← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ ?_) ?_
  · rw [Set.uIcc_of_le hab] at hu
    exact (Real.hasDerivAt_log (ha.trans_le hu.1).ne').congr_deriv (by rw [one_div])
  · exact (continuousOn_const.div continuousOn_id fun u hu ↦ by
      rw [Set.uIcc_of_le hab] at hu; exact (ha.trans_le hu.1).ne').intervalIntegrable

private lemma integral_inv_mul_log_sq_Ioc {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ u in Set.Ioc a b, (1 : ℝ) / (u * (Real.log u) ^ 2) = 1 / Real.log a - 1 / Real.log b := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun r : ℝ ↦ -(Real.log r)⁻¹) (1 / (u * (Real.log u) ^ 2)) u := fun u hu ↦ by
    rw [Set.uIcc_of_le hab] at hu
    have hu1 : 1 < u := ha.trans_le hu.1
    have hu_ne : u ≠ 0 := (zero_lt_one.trans hu1).ne'
    have hlu_ne : Real.log u ≠ 0 := (Real.log_pos hu1).ne'
    exact ((Real.hasDerivAt_log hu_ne).inv hlu_ne).neg.congr_deriv (by field_simp)
  have hcont : ContinuousOn (fun u : ℝ ↦ (1 : ℝ) / (u * (Real.log u) ^ 2)) (Set.uIcc a b) := by
    refine continuousOn_const.div
      (continuousOn_id.mul ((Real.continuousOn_log.mono fun u hu ↦ ?_).pow 2)) fun u hu ↦ ?_
    · rw [Set.uIcc_of_le hab] at hu
      exact Set.mem_compl_singleton_iff.mpr (zero_lt_one.trans (ha.trans_le hu.1)).ne'
    · rw [Set.uIcc_of_le hab] at hu
      have hu1 : 1 < u := ha.trans_le hu.1
      exact mul_ne_zero (zero_lt_one.trans hu1).ne' (pow_ne_zero 2 (Real.log_pos hu1).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    one_div, one_div]; ring

private lemma setIntegral_logDivSum_telescope {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (y : ℕ → ℝ)
    (hy_anti : ∀ j, y (j + 1) ≤ y j) : ∀ {K : ℕ}, (∀ j ≤ K, 2 ≤ y j) →
      ∫ u in Set.Ioc (y K) (y 0), ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) =
        ∑ j ∈ Finset.range K,
          ∫ u in Set.Ioc (y (j + 1)) (y j), ‖logDivSum f u‖ / (u * (Real.log u) ^ 2)
  | 0, _ => by simp
  | m + 1, hy2 => by
    have hle0 : y m ≤ y 0 := by
      clear hy2; induction m with
      | zero => exact le_rfl
      | succ t ih => exact (hy_anti t).trans ih
    rw [Finset.sum_range_succ, ← setIntegral_logDivSum_telescope hf y hy_anti
      (fun j hj ↦ hy2 j (hj.trans (Nat.le_succ m)))]
    have hint := integrableOn_norm_logDivSum_div hf (hy2 (m + 1) le_rfl) (b := y 0)
    rw [← Set.Ioc_union_Ioc_eq_Ioc (hy_anti m) hle0,
      MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint.mono_set (Set.Ioc_subset_Ioc_right hle0))
        (hint.mono_set (Set.Ioc_subset_Ioc_left (hy_anti m))), add_comm]

end ElementaryHelpers

/-! ### Section 2: Dyadic shell summation and completely multiplicative bound -/

section CompletelyMultiplicativeBound

private lemma dyadic_exp_sum_le {J : ℕ} (hJ : 1 ≤ J) {a q S L_seq : ℕ → ℝ}
    (hq : ∀ m < J, 0 ≤ q m) (haS : ∀ m < J, a m ≤ 2 * S m)
    (hcs : ∀ m < J, a m ^ 2 ≤ q m * S m)
    (hSm : ∀ m < J, |S m - Real.log 2| ≤ 45 / L_seq m)
    (hLm : ∀ m < J, 20000 ≤ L_seq m)
    (hsum_err : ∑ m ∈ Finset.range J, 45 / L_seq m ≤ 1 / 100) :
    let E : ℕ → ℝ := fun j ↦
      (∑ m ∈ Finset.range j, ((1 / 2 : ℝ) * a m - Real.log 2)) -
        (1 / 16 : ℝ) * ∑ m ∈ Finset.Ico j J, q m
    ∑ j ∈ Finset.range J, Real.exp (E j) ≤ 30 := by
  intro E
  have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hstep_up : ∀ m < J, (1 / 2 : ℝ) * a m - Real.log 2 ≤ 45 / L_seq m := fun m hm ↦ by
    linarith [(abs_le.mp (hSm m hm)).2, haS m hm]
  have hstep_gap : ∀ m < J, (1 / 2 : ℝ) * a m - Real.log 2 - (1 / 16 : ℝ) * q m ≤ -(4 / 25) :=
    fun m hm ↦ by
      have hL := hLm m hm
      have herr : 45 / L_seq m ≤ 3 / 1000 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hS_lo : (69 / 100 : ℝ) ≤ S m := by linarith [(abs_le.mp (hSm m hm)).1]
      have hq_ge : a m ^ 2 / (16 * S m) ≤ (1 / 16 : ℝ) * q m := by
        rw [div_le_iff₀ (by linarith)]; linarith [hcs m hm]
      have hquad : S m * (1 - a m / (4 * S m)) ^ 2 =
          S m - (1 / 2 : ℝ) * a m + a m ^ 2 / (16 * S m) := by
        have : S m ≠ 0 := by linarith
        field_simp; ring
      have hfrac : a m / (4 * S m) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith [haS m hm]
      have hsq : (1 / 4 : ℝ) ≤ (1 - a m / (4 * S m)) ^ 2 := by nlinarith
      have hsq_ge : (1 / 4 : ℝ) * S m ≤ S m * (1 - a m / (4 * S m)) ^ 2 := by nlinarith
      linarith [(abs_le.mp (hSm m hm)).2]
  have hpair : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ < J →
      E j₁ + E j₂ ≤ 1 / 50 - (4 / 25 : ℝ) * ((j₂ - j₁ : ℕ) : ℝ) := fun j₁ j₂ hle hlt ↦ by
    have hr_split : ∑ m ∈ Finset.range j₂, ((1 / 2 : ℝ) * a m - Real.log 2) =
        (∑ m ∈ Finset.range j₁, ((1 / 2 : ℝ) * a m - Real.log 2)) +
          ∑ m ∈ Finset.Ico j₁ j₂, ((1 / 2 : ℝ) * a m - Real.log 2) := by
      simpa [Nat.Ico_zero_eq_range] using
        (Finset.sum_Ico_consecutive (fun m ↦ (1 / 2 : ℝ) * a m - Real.log 2)
          (Nat.zero_le j₁) hle).symm
    have hE_eq : E j₁ + E j₂ =
        2 * (∑ m ∈ Finset.range j₁, ((1 / 2 : ℝ) * a m - Real.log 2)) +
          (∑ m ∈ Finset.Ico j₁ j₂, ((1 / 2 : ℝ) * a m - Real.log 2 - (1 / 16 : ℝ) * q m)) -
          (1 / 8 : ℝ) * ∑ m ∈ Finset.Ico j₂ J, q m := by
      have hq_split := Finset.sum_Ico_consecutive q hle hlt.le
      have hsub : ∑ m ∈ Finset.Ico j₁ j₂, ((1 / 2 : ℝ) * a m - Real.log 2 - (1 / 16 : ℝ) * q m) =
          (∑ m ∈ Finset.Ico j₁ j₂, ((1 / 2 : ℝ) * a m - Real.log 2)) -
            (1 / 16 : ℝ) * ∑ m ∈ Finset.Ico j₁ j₂, q m := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp only [E]; linarith
    have h1 : ∑ m ∈ Finset.range j₁, ((1 / 2 : ℝ) * a m - Real.log 2) ≤ 1 / 100 :=
      (Finset.sum_le_sum fun m hm ↦
        hstep_up m (lt_of_lt_of_le (Finset.mem_range.mp hm) (hle.trans hlt.le))).trans <|
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hle.trans hlt.le))
          fun m hm _ ↦ by have := hLm m (Finset.mem_range.mp hm); positivity).trans hsum_err
    have h2 : ∑ m ∈ Finset.Ico j₁ j₂, ((1 / 2 : ℝ) * a m - Real.log 2 - (1 / 16 : ℝ) * q m) ≤
        -(4 / 25 : ℝ) * ((j₂ - j₁ : ℕ) : ℝ) :=
      (Finset.sum_le_sum fun m hm ↦ hstep_gap m ((Finset.mem_Ico.mp hm).2.trans hlt)).trans_eq <| by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    have h3 : 0 ≤ ∑ m ∈ Finset.Ico j₂ J, q m :=
      Finset.sum_nonneg fun m hm ↦ hq m (Finset.mem_Ico.mp hm).2
    linarith
  obtain ⟨j_star, hj_star, hmax⟩ :=
    Finset.exists_max_image (Finset.range J) E (Finset.nonempty_range_iff.mpr (by omega))
  have hjs_lt : j_star < J := Finset.mem_range.mp hj_star
  set r : ℝ := Real.exp (-(2 / 25 : ℝ))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr_le : r ≤ 25 / 27 := by
    rw [show r = (Real.exp (2 / 25 : ℝ))⁻¹ by rw [← Real.exp_neg]]
    exact (inv_anti₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (2 / 25 : ℝ)] : (27 / 25 : ℝ) ≤ _)).trans_eq (by norm_num)
  have hr1 : r < 1 := hr_le.trans_lt (by norm_num)
  have hexp01 : Real.exp (1 / 100 : ℝ) ≤ 100 / 99 := by
    rw [show Real.exp (1 / 100 : ℝ) = (Real.exp (-(1 / 100 : ℝ)))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact (inv_anti₀ (by norm_num)
      (by linarith [Real.add_one_le_exp (-(1 / 100 : ℝ))] : (99 / 100 : ℝ) ≤ _)).trans_eq
      (by norm_num)
  have hsplit : ∑ j ∈ Finset.range J, Real.exp (E j) =
      (∑ j ∈ Finset.range (j_star + 1), Real.exp (E j)) +
        ∑ j ∈ Finset.Ico (j_star + 1) J, Real.exp (E j) := by
    simpa [Nat.Ico_zero_eq_range] using
      (Finset.sum_Ico_consecutive (fun j ↦ Real.exp (E j))
        (Nat.zero_le (j_star + 1)) (Nat.succ_le_of_lt hjs_lt)).symm
  have hleft : ∑ j ∈ Finset.range (j_star + 1), Real.exp (E j) ≤
      Real.exp (1 / 100 : ℝ) / (1 - r) := by
    calc ∑ j ∈ Finset.range (j_star + 1), Real.exp (E j)
        ≤ ∑ j ∈ Finset.range (j_star + 1), Real.exp (1 / 100 : ℝ) * r ^ (j_star - j) :=
          Finset.sum_le_sum fun j hj ↦ by
            have hj_le : j ≤ j_star := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hEj : E j ≤ 1 / 100 - (2 / 25 : ℝ) * ((j_star - j : ℕ) : ℝ) := by
              linarith [hmax j (Finset.mem_range.mpr (lt_of_le_of_lt hj_le hjs_lt)),
                hpair j j_star hj_le hjs_lt]
            exact (Real.exp_le_exp.mpr hEj).trans_eq <| by
              rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_natCast_mul]; congr 2; ring
      _ = Real.exp (1 / 100 : ℝ) * ∑ k ∈ Finset.range (j_star + 1), r ^ k := by
          rw [← Finset.mul_sum, ← Finset.sum_range_reflect (fun k ↦ r ^ k) (j_star + 1)]
          simp only [Nat.add_sub_cancel]
      _ ≤ Real.exp (1 / 100 : ℝ) / (1 - r) :=
          (mul_le_mul_of_nonneg_left (geom_sum_range_le hr0 hr1 _) (Real.exp_pos _).le).trans_eq
            (by ring)
  have hright : ∑ j ∈ Finset.Ico (j_star + 1) J, Real.exp (E j) ≤
      Real.exp (1 / 100 : ℝ) / (1 - r) := by
    calc ∑ j ∈ Finset.Ico (j_star + 1) J, Real.exp (E j)
        ≤ ∑ j ∈ Finset.Ico (j_star + 1) J, Real.exp (1 / 100 : ℝ) * r ^ (j - j_star) :=
          Finset.sum_le_sum fun j hj ↦ by
            have hj_gt : j_star < j := Nat.succ_le_iff.mp (Finset.mem_Ico.mp hj).1
            have hj_lt : j < J := (Finset.mem_Ico.mp hj).2
            have hEj : E j ≤ 1 / 100 - (2 / 25 : ℝ) * ((j - j_star : ℕ) : ℝ) := by
              linarith [hmax j (Finset.mem_range.mpr hj_lt), hpair j_star j hj_gt.le hj_lt]
            exact (Real.exp_le_exp.mpr hEj).trans_eq <| by
              rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_natCast_mul]; congr 2; ring
      _ ≤ Real.exp (1 / 100 : ℝ) * ∑ k ∈ Finset.range (J - (j_star + 1)), r ^ k := by
          rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (Real.exp_pos _).le
          rw [show j_star + 1 + k - j_star = k + 1 by omega, pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg hr0 k) hr1.le
      _ ≤ Real.exp (1 / 100 : ℝ) / (1 - r) :=
          (mul_le_mul_of_nonneg_left (geom_sum_range_le hr0 hr1 _) (Real.exp_pos _).le).trans_eq
            (by ring)
  have hdiv : Real.exp (1 / 100 : ℝ) / (1 - r) ≤ 15 :=
    (div_le_div₀ (by norm_num) hexp01 (by norm_num)
      (by linarith : (2 / 27 : ℝ) ≤ 1 - r)).trans (by norm_num)
  linarith

private lemma exists_integral_logDivSum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {x : ℝ}, 2 ≤ x →
        ∫ u in Set.Ioc (2 : ℝ) x, ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) ≤
          C * Real.log x * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) x) := by
  obtain ⟨V₀, K', hV₀, hK', hL1⟩ := exists_dyadic_L1_logDivSum_bound
  obtain ⟨C_fl, hCfl, hfl⟩ := exists_one_le_log_mul_exp_neg_half_distanceSq
  obtain ⟨C_mono, hCmono, hmono⟩ := exists_log_mul_exp_neg_half_distanceSq_mono
  set ρ₁ : ℝ := (2 : ℝ) ^ (-(1 / 64 : ℝ))
  set ρ₂ : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hρ₁ : 0 ≤ ρ₁ ∧ ρ₁ < 1 :=
    ⟨Real.rpow_nonneg zero_le_two _, Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)⟩
  have hρ₂ : 0 ≤ ρ₂ ∧ ρ₂ < 1 :=
    ⟨Real.rpow_nonneg zero_le_two _, Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)⟩
  set C_tot : ℝ := 6 * V₀ * C_fl + 30 * K' +
    K' * C_mono * (1 / (1 - ρ₁)) + K' * C_fl * (1 / (1 - ρ₂))
  have h1ρ₁ : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  have h1ρ₂ : 0 < 1 - ρ₂ := sub_pos.mpr hρ₂.2
  refine ⟨C_tot, by positivity, fun {f} hf_cm hf {x} hx ↦ ?_⟩
  have hV₀_pos : 0 < V₀ := by linarith
  have hx_pos : 0 < x := by linarith
  set L : ℝ := Real.log x
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hfloor : 1 ≤ C_fl * L * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) x) :=
    hfl (fun p _ ↦ hf p) hx
  have hlow_bound : ∀ {z : ℝ}, 2 ≤ z → Real.log z ≤ 2 * V₀ →
      ∫ u in Set.Ioc (2 : ℝ) z, ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) ≤ 6 * V₀ :=
    fun {z} hz hlogz ↦ by
      have h3u_int : IntegrableOn (fun u : ℝ ↦ (3 : ℝ) / u) (Set.Ioc (2 : ℝ) z) volume :=
        (continuousOn_const.div continuousOn_id fun u hu ↦
          show (u : ℝ) ≠ 0 by linarith [(Set.mem_Icc.mp hu).1]).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      calc ∫ u in Set.Ioc (2 : ℝ) z, ‖logDivSum f u‖ / (u * (Real.log u) ^ 2)
          ≤ ∫ u in Set.Ioc (2 : ℝ) z, (3 : ℝ) / u :=
            MeasureTheory.setIntegral_mono_on (integrableOn_norm_logDivSum_div hf le_rfl)
              h3u_int measurableSet_Ioc fun u hu ↦ by
                have hu0 : 0 < u := by linarith [hu.1]
                have hlu : 0 < Real.log u := Real.log_pos (by linarith [hu.1])
                exact (div_le_div_of_nonneg_right (norm_logDivSum_le hf hu.1.le)
                  (by positivity)).trans_eq (by field_simp)
        _ = 3 * (Real.log z - Real.log 2) := by
            simp_rw [show ∀ u : ℝ, (3 : ℝ) / u = 3 * ((1 : ℝ) / u) by intro u; ring]
            rw [MeasureTheory.integral_const_mul, integral_inv_Ioc two_pos hz]
        _ ≤ 6 * V₀ := by linarith [Real.log_pos one_lt_two]
  by_cases hL_small : L < 2 * V₀
  · calc ∫ u in Set.Ioc (2 : ℝ) x, ‖logDivSum f u‖ / (u * (Real.log u) ^ 2)
        ≤ 6 * V₀ := hlow_bound hx hL_small.le
      _ ≤ (6 * V₀ * C_fl) * L * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) x) :=
          (le_mul_of_one_le_right (by positivity) hfloor).trans_eq (by ring)
      _ ≤ C_tot * L * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) x) := by
          gcongr; dsimp only [C_tot]
          linarith [show 0 ≤ 30 * K' + K' * C_mono * (1 / (1 - ρ₁)) +
            K' * C_fl * (1 / (1 - ρ₂)) by positivity]
  push Not at hL_small
  classical
  have hex : ∃ k : ℕ, L < V₀ * (2 : ℝ) ^ k := ⟨⌊L / V₀⌋₊ + 1, by
    have h1 : L / V₀ < ((⌊L / V₀⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
    have h2 : ((⌊L / V₀⌋₊ + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (⌊L / V₀⌋₊ + 1) := by
      exact_mod_cast Nat.lt_two_pow_self
    rw [mul_comm]; exact (div_lt_iff₀ hV₀_pos).mp (h1.trans h2)⟩
  set k₀ : ℕ := Nat.find hex
  have hk₀_spec : L < V₀ * (2 : ℝ) ^ k₀ := Nat.find_spec hex
  have hk₀_ge2 : 2 ≤ k₀ := by
    by_contra hlt; push Not at hlt
    rcases (show k₀ = 0 ∨ k₀ = 1 by omega) with h0 | h1 <;>
      [rw [h0, pow_zero, mul_one] at hk₀_spec; rw [h1, pow_one] at hk₀_spec] <;> linarith
  set J : ℕ := k₀ - 1
  have hJ1 : 1 ≤ J := by omega
  have hVJ_le : V₀ * (2 : ℝ) ^ J ≤ L := not_lt.mp (Nat.find_min hex (show J < k₀ by omega))
  have hL_lt_VJ : L < 2 * V₀ * (2 : ℝ) ^ J := by
    rw [show k₀ = J + 1 by omega, pow_succ] at hk₀_spec; linarith
  let L_seq : ℕ → ℝ := fun j ↦ L / (2 : ℝ) ^ j
  let y_seq : ℕ → ℝ := fun j ↦ Real.exp (L_seq j)
  have hLJ_ge : V₀ ≤ L_seq J := by
    dsimp only [L_seq]; rw [le_div_iff₀ (by positivity)]; exact hVJ_le
  have hLJ_lt : L_seq J < 2 * V₀ := by
    dsimp only [L_seq]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hL_rel : ∀ j ≤ J, L_seq j = (2 : ℝ) ^ (J - j) * L_seq J := fun j hj ↦ by
    dsimp only [L_seq]
    rw [show (2 : ℝ) ^ J = (2 : ℝ) ^ (J - j) * (2 : ℝ) ^ j by rw [← pow_add, Nat.sub_add_cancel hj]]
    field_simp
  have hLm_ge : ∀ m < J, 2 * V₀ ≤ L_seq m := fun m hm ↦ by
    rw [hL_rel m hm.le]
    nlinarith [(pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ one_le_two (by omega) :
      (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (J - m))]
  have hL_step : ∀ j : ℕ, L_seq (j + 1) = L_seq j / 2 := fun j ↦ by
    dsimp only [L_seq]; rw [pow_succ]; ring
  have hy_ge2 : ∀ j ≤ J, 2 ≤ y_seq j := fun j hj ↦
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans <|
      Real.exp_le_exp.mpr (by
        rw [hL_rel j hj]; nlinarith [one_le_pow₀ (a := (2 : ℝ)) one_le_two (n := J - j)])
  have hy_anti : ∀ j : ℕ, y_seq (j + 1) ≤ y_seq j := fun j ↦
    Real.exp_le_exp.mpr (by
      rw [hL_step j]; linarith [show 0 ≤ L_seq j by dsimp only [L_seq]; positivity])
  have hy_anti_le : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → y_seq j₂ ≤ y_seq j₁ := fun h ↦
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hL_pos.le (by positivity)
      (pow_le_pow_right₀ one_le_two h))
  have hy0 : y_seq 0 = x := by dsimp only [y_seq, L_seq]; simp [L, Real.exp_log hx_pos]
  have hInt_split :
      ∫ u in Set.Ioc (2 : ℝ) x, ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) =
        (∫ u in Set.Ioc (2 : ℝ) (y_seq J), ‖logDivSum f u‖ / (u * (Real.log u) ^ 2)) +
          ∑ j ∈ Finset.range J,
            ∫ u in Set.Ioc (y_seq (j + 1)) (y_seq j), ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) := by
    have h2yJ : 2 ≤ y_seq J := hy_ge2 J le_rfl
    have hyJx : y_seq J ≤ x := hy0 ▸ hy_anti_le (Nat.zero_le J)
    have hint_all := integrableOn_norm_logDivSum_div hf le_rfl (b := x)
    rw [← setIntegral_logDivSum_telescope hf y_seq hy_anti hy_ge2, hy0,
      ← Set.Ioc_union_Ioc_eq_Ioc h2yJ hyJx,
      MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_all.mono_set (Set.Ioc_subset_Ioc_right hyJx))
        (hint_all.mono_set (Set.Ioc_subset_Ioc_left h2yJ))]
  let a_seq : ℕ → ℝ := fun m ↦ distanceSqOn f (fun _ ↦ 1) (y_seq (m + 1)) (y_seq m)
  let q_seq : ℕ → ℝ := fun m ↦
    ∑ p ∈ primesInRange (y_seq (m + 1)) (y_seq m), (1 - (f p).re) ^ 2 / (p : ℝ)
  let S_seq : ℕ → ℝ := fun m ↦
    ∑ p ∈ primesInRange (y_seq (m + 1)) (y_seq m), (1 : ℝ) / (p : ℝ)
  let E : ℕ → ℝ := fun j ↦
    (∑ m ∈ Finset.range j, ((1 / 2 : ℝ) * a_seq m - Real.log 2)) -
      (1 / 16 : ℝ) * ∑ m ∈ Finset.Ico j J, q_seq m
  have hD_diff : ∀ j ≤ J,
      distanceSq f (fun _ ↦ 1) x - distanceSq f (fun _ ↦ 1) (y_seq j) =
        ∑ m ∈ Finset.range j, a_seq m := fun j hj ↦ by
    induction j with
    | zero => rw [hy0]; simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hj)]
      have hsp := distanceSqOn_split f (fun _ ↦ 1)
        (show (0 : ℝ) ≤ y_seq (m + 1) by linarith [hy_ge2 (m + 1) hj]) (hy_anti m)
      rw [← distanceSq_def, ← distanceSq_def] at hsp; dsimp only [a_seq]; linarith
  have hQ_ge : ∀ j ≤ J, ∑ m ∈ Finset.Ico j J, q_seq m ≤ quadDefect f (y_seq j) := by
    have hsplit_Q : ∀ k ≤ J,
        quadDefect f (y_seq J) + ∑ m ∈ Finset.Ico (J - k) J, q_seq m =
          quadDefect f (y_seq (J - k)) := by
      intro k hk; induction k with
      | zero => simp
      | succ t ih =>
        have hstep : J - (t + 1) + 1 = J - t := by omega
        have hIco : Finset.Ico (J - (t + 1)) J = insert (J - (t + 1)) (Finset.Ico (J - t) J) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
        have hsum_union : quadDefect f (y_seq (J - t)) + q_seq (J - (t + 1)) =
            quadDefect f (y_seq (J - (t + 1))) := by
          dsimp only [q_seq]
          rw [quadDefect_apply, quadDefect_apply, hstep,
            ← Finset.sum_union (disjoint_primesInRange 0 (y_seq (J - t)) (y_seq (J - (t + 1)))),
            primesInRange_union_primesInRange
              (by linarith [hy_ge2 (J - t) (Nat.sub_le J t)]) (hstep ▸ hy_anti (J - (t + 1)))]
        linarith [ih (Nat.le_of_succ_le hk)]
    intro j hj
    have h1 := hsplit_Q (J - j) (Nat.sub_le J j); rw [Nat.sub_sub_self hj] at h1
    linarith [quadDefect_nonneg f (y_seq J)]
  have hE_sum_le : ∑ j ∈ Finset.range J, Real.exp (E j) ≤ 30 := by
    refine dyadic_exp_sum_le (S := S_seq) (L_seq := L_seq) hJ1
      (fun m _ ↦ Finset.sum_nonneg fun p _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg p))
      (fun m _ ↦ ?_) (fun m _ ↦ ?_) (fun m hm ↦ ?_)
      (fun m hm ↦ by linarith [hLm_ge m hm]) ?_
    · dsimp only [a_seq, S_seq]; rw [distanceSqOn_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hre : -1 ≤ (f p * starRingEnd ℂ (1 : ℂ)).re := by
        simp only [map_one, mul_one]
        exact neg_le_of_abs_le ((Complex.abs_re_le_norm (f p)).trans (hf p))
      linarith [div_le_div_of_nonneg_right (by linarith : 1 - (f p * starRingEnd ℂ 1).re ≤ 2)
        (Nat.cast_nonneg (α := ℝ) p), show (2 : ℝ) * (1 / (p : ℝ)) = 2 / (p : ℝ) by ring]
    · dsimp only [a_seq, q_seq, S_seq]; rw [distanceSqOn_def]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (primesInRange (y_seq (m + 1)) (y_seq m))
        (fun p ↦ (1 - (f p).re) / Real.sqrt (p : ℝ)) (fun p ↦ 1 / Real.sqrt (p : ℝ))
      refine (le_of_eq ?_).trans (hcs.trans_eq ?_)
      · exact congrArg (· ^ 2) (Finset.sum_congr rfl fun p _ ↦ by
          rw [map_one, mul_one, div_mul_div_comm, mul_one,
            Real.mul_self_sqrt (Nat.cast_nonneg p)])
      · congr 1
        · exact Finset.sum_congr rfl fun p _ ↦ by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
        · exact Finset.sum_congr rfl fun p _ ↦ by
            rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg p), one_pow]
    · have hM : ∀ z : ℝ, 0 ≤ z → EulerProduct.mertensSecondSum z =
          ∑ p ∈ primesInRange 0 z, (1 : ℝ) / (p : ℝ) := fun z hz ↦ by
        rw [EulerProduct.mertensSecondSum_eq, primesInRange_zero_eq_filter_Icc hz,
          ← Nat.primesLE_eq_filter_Icc_one]
      have hS_eq : S_seq m = EulerProduct.mertensSecondSum (y_seq m) -
          EulerProduct.mertensSecondSum (y_seq (m + 1)) := by
        rw [hM (y_seq m) (by linarith [hy_ge2 m hm.le]),
          hM (y_seq (m + 1)) (by linarith [hy_ge2 (m + 1) hm])]
        have hunion := Finset.sum_union (f := fun p : ℕ ↦ (1 : ℝ) / (p : ℝ))
          (disjoint_primesInRange 0 (y_seq (m + 1)) (y_seq m))
        rw [primesInRange_union_primesInRange
          (by linarith [hy_ge2 (m + 1) hm]) (hy_anti m)] at hunion
        dsimp only [S_seq]; linarith
      have hm1 := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
        (hy_ge2 m hm.le)
      have hm2 := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le
        (hy_ge2 (m + 1) hm)
      rw [show Real.log (y_seq m) = L_seq m from Real.log_exp _] at hm1
      rw [show Real.log (y_seq (m + 1)) = L_seq m / 2 by
        dsimp only [y_seq]; rw [Real.log_exp, hL_step m]] at hm2
      have hlog_diff : Real.log (L_seq m) - Real.log (L_seq m / 2) = Real.log 2 := by
        rw [Real.log_div (by linarith [hLm_ge m hm]) two_ne_zero]; ring
      rw [hS_eq]
      set A₁ := EulerProduct.mertensSecondSum (y_seq m) - Real.log (L_seq m) -
        EulerProduct.meisselMertensConstant
      set A₂ := EulerProduct.mertensSecondSum (y_seq (m + 1)) - Real.log (L_seq m / 2) -
        EulerProduct.meisselMertensConstant
      rw [show EulerProduct.mertensSecondSum (y_seq m) -
          EulerProduct.mertensSecondSum (y_seq (m + 1)) - Real.log 2 = A₁ - A₂ by
        dsimp only [A₁, A₂]; linarith]
      exact ((abs_sub A₁ A₂).trans (add_le_add hm1 hm2)).trans_eq (by field_simp; ring)
    · calc ∑ m ∈ Finset.range J, 45 / L_seq m
          = (45 / (2 * L_seq J)) * ∑ k ∈ Finset.range J, (1 / 2 : ℝ) ^ k := by
            rw [← Finset.sum_range_reflect (fun k ↦ (1 / 2 : ℝ) ^ k) J, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hm_lt : m < J := Finset.mem_range.mp hm
            rw [hL_rel m hm_lt.le, show J - m = (J - 1 - m) + 1 by omega, pow_succ, one_div,
              inv_pow]; ring
        _ ≤ (45 / (2 * V₀)) * 2 := mul_le_mul
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
            ((geom_sum_range_le (by norm_num) (by norm_num) J).trans_eq (by norm_num))
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ ≤ 1 / 100 := by
            rw [show (45 / (2 * V₀)) * 2 = 45 / V₀ by field_simp, div_le_iff₀ hV₀_pos]; linarith
  set W : ℝ := L * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) x)
  have hW_nn : 0 ≤ W := by positivity
  have hshells_sum :
      ∑ j ∈ Finset.range J,
          ∫ u in Set.Ioc (y_seq (j + 1)) (y_seq j), ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) ≤
        (30 * K' + K' * C_mono * (1 / (1 - ρ₁)) + K' * C_fl * (1 / (1 - ρ₂))) * W := by
    have hpt : ∀ j ∈ Finset.range J,
        ∫ u in Set.Ioc (y_seq (j + 1)) (y_seq j), ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) ≤
          K' * (W * Real.exp (E j)) + K' * (C_mono * W * ρ₁ ^ (J - 1 - j)) +
            K' * ρ₂ ^ (J - 1 - j) := fun j hj ↦ by
      have hj_lt : j < J := Finset.mem_range.mp hj
      have hL1j := hL1 hf_cm hf (show V₀ ≤ L_seq j by linarith [hLm_ge j hj_lt])
      rw [show Real.exp (L_seq j / 2) = y_seq (j + 1) by dsimp only [y_seq]; rw [hL_step j]] at hL1j
      have hT1 : L_seq j * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) (y_seq j) -
            (1 / 16) * quadDefect f (y_seq j)) ≤ W * Real.exp (E j) := by
        have hLj_exp : L_seq j = L * Real.exp (-(j : ℝ) * Real.log 2) := by
          dsimp only [L_seq]
          rw [show -(j : ℝ) * Real.log 2 = -((j : ℝ) * Real.log 2) by ring, Real.exp_neg,
            mul_comm (j : ℝ), ← Real.rpow_def_of_pos two_pos, Real.rpow_natCast, div_eq_mul_inv]
        have hsum_log : ∑ m ∈ Finset.range j, ((1 / 2 : ℝ) * a_seq m - Real.log 2) =
            (1 / 2 : ℝ) * (∑ m ∈ Finset.range j, a_seq m) - (j : ℝ) * Real.log 2 := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
        dsimp only [W]; rw [hLj_exp, mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          dsimp only [E]; linarith [hD_diff j hj_lt.le, hQ_ge j hj_lt.le, hsum_log])) hL_pos.le
      have h2pow_ge : (2 : ℝ) ^ (J - 1 - j) ≤ L_seq j := by
        rw [hL_rel j hj_lt.le]
        have := pow_le_pow_right₀ (a := (2 : ℝ)) one_le_two (show J - 1 - j ≤ J - j by omega)
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (J - j)]
      have hrpow_le : ∀ {α : ℝ}, α ≤ 0 → L_seq j ^ α ≤ ((2 : ℝ) ^ α) ^ (J - 1 - j) := fun hα ↦
        (Real.rpow_le_rpow_of_nonpos (by positivity) h2pow_ge hα).trans_eq <| by
          rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two,
            mul_comm ((J - 1 - j : ℕ) : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
      have hT2 :
          L_seq j ^ (63 / 64 : ℝ) * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) (y_seq j)) ≤
          C_mono * W * ρ₁ ^ (J - 1 - j) := by
        have hpow_sp : L_seq j ^ (63 / 64 : ℝ) = L_seq j ^ (-(1 / 64 : ℝ)) * L_seq j := by
          conv_rhs => arg 2; rw [← Real.rpow_one (L_seq j)]
          rw [← Real.rpow_add (by linarith [hLm_ge j hj_lt] : 0 < L_seq j)]; norm_num
        have hsc := hmono (fun p _ ↦ hf p) (fun _ _ ↦ norm_one.le) (hy_ge2 j hj_lt.le)
          (hy0 ▸ hy_anti_le (Nat.zero_le j))
        rw [show Real.log (y_seq j) = L_seq j from Real.log_exp _] at hsc
        rw [hpow_sp, mul_assoc]
        exact (mul_le_mul (hrpow_le (by norm_num)) hsc (by positivity)
          (pow_nonneg hρ₁.1 _)).trans_eq (by dsimp only [W]; ring)
      exact hL1j.trans <| (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hT1 hT2) (hrpow_le (by norm_num))) hK'.le).trans_eq (by ring)
    have hsum1 : ∑ j ∈ Finset.range J, K' * (W * Real.exp (E j)) ≤ 30 * K' * W := by
      simp_rw [← mul_assoc, ← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hE_sum_le (by positivity)).trans_eq (by ring)
    have hsum2 : ∑ j ∈ Finset.range J, K' * (C_mono * W * ρ₁ ^ (J - 1 - j)) ≤
        K' * C_mono * (1 / (1 - ρ₁)) * W := by
      rw [show ∑ j ∈ Finset.range J, K' * (C_mono * W * ρ₁ ^ (J - 1 - j)) =
          (K' * C_mono * W) * ∑ k ∈ Finset.range J, ρ₁ ^ k by
        rw [← Finset.sum_range_reflect (fun k ↦ ρ₁ ^ k) J, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact (mul_le_mul_of_nonneg_left (geom_sum_range_le hρ₁.1 hρ₁.2 J) (by positivity)).trans_eq
        (by ring)
    have hsum3 : ∑ j ∈ Finset.range J, K' * ρ₂ ^ (J - 1 - j) ≤ K' * C_fl * (1 / (1 - ρ₂)) * W := by
      rw [← Finset.mul_sum, Finset.sum_range_reflect (fun k ↦ ρ₂ ^ k) J]
      exact ((mul_le_mul_of_nonneg_left (geom_sum_range_le hρ₂.1 hρ₂.2 J) hK'.le).trans
        (le_mul_of_one_le_right (by positivity) hfloor)).trans_eq (by dsimp only [W]; ring)
    exact ((Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_add_distrib,
      Finset.sum_add_distrib])).trans
      ((add_le_add (add_le_add hsum1 hsum2) hsum3).trans_eq (by ring))
  have hlow_yJ : ∫ u in Set.Ioc (2 : ℝ) (y_seq J), ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) ≤
      (6 * V₀ * C_fl) * W :=
    ((hlow_bound (hy_ge2 J le_rfl) <| by
        dsimp only [y_seq]; rw [Real.log_exp]; exact hLJ_lt.le).trans
      (le_mul_of_one_le_right (by positivity) hfloor)).trans_eq (by dsimp only [W]; ring)
  rw [hInt_split]
  exact (add_le_add hlow_yJ hshells_sum).trans_eq (by dsimp only [C_tot, W]; ring)

private lemma norm_divSum_le_abel {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {x : ℝ} (hx : 2 ≤ x) :
    ‖divSum f x‖ ≤ 1 + ‖logDivSum f x‖ / Real.log x +
      ∫ u in Set.Ioc (2 : ℝ) x, ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hlogDiv_Icc2 : ∀ u : ℝ, 1 ≤ u →
      logDivSum f u = ∑ n ∈ Finset.Icc 2 ⌊u⌋₊, f n * ((Real.log (n : ℝ) : ℝ) : ℂ) / (n : ℂ) :=
    fun u hu ↦ by
      have hfl : 1 ≤ ⌊u⌋₊ := Nat.floor_pos.mpr hu
      rw [logDivSum_apply, show Finset.Icc 1 ⌊u⌋₊ = insert 1 (Finset.Icc 2 ⌊u⌋₊) by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      simp only [Nat.cast_one, Real.log_one, Complex.ofReal_zero, mul_zero, zero_div, zero_add]
  let term : ℕ → ℝ → ℂ := fun n u ↦
    Set.indicator {u : ℝ | (n : ℝ) ≤ u}
      (fun u ↦ (f n * ((Real.log (n : ℝ) : ℝ) : ℂ) / (n : ℂ)) /
        (((u * (Real.log u) ^ 2 : ℝ) : ℝ) : ℂ)) u
  have hterm_int : ∀ n ∈ Finset.Icc 2 ⌊x⌋₊, IntegrableOn (term n) (Set.Ioc (2 : ℝ) x) volume :=
    fun n hn ↦ by
      have hmeas : Measurable (term n) := Measurable.indicator
        (measurable_const.div (Complex.measurable_ofReal.comp
          (measurable_id.mul (Real.measurable_log.pow_const 2))))
        (measurableSet_le measurable_const measurable_id)
      have hn1 : 1 ≤ (n : ℝ) := by
        exact_mod_cast (show 1 ≤ n by have := (Finset.mem_Icc.mp hn).1; omega)
      refine (integrableOn_const (C := Real.log (n : ℝ) / (2 * (Real.log 2) ^ 2))
        (by simp)).mono' hmeas.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hu0 : 0 < u := by linarith [hu.1]
      have hlu : Real.log 2 ≤ Real.log u := Real.log_le_log two_pos hu.1.le
      by_cases hnu : (n : ℝ) ≤ u
      · simp only [term]
        rw [Set.indicator_of_mem (show u ∈ {u : ℝ | (n : ℝ) ≤ u} from hnu), norm_div, norm_div,
          norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
          Real.norm_of_nonneg (Real.log_nonneg hn1), Real.norm_of_nonneg (by positivity)]
        exact div_le_div₀ (Real.log_nonneg hn1) ((div_le_self (by positivity) hn1).trans
          (mul_le_of_le_one_left (Real.log_nonneg hn1) (hf n))) (by positivity)
          (mul_le_mul hu.1.le (pow_le_pow_left₀ hlog2.le hlu 2) (by positivity) hu0.le)
      · simp only [term, Set.indicator_of_notMem (show u ∉ {u : ℝ | (n : ℝ) ≤ u} from hnu),
          norm_zero]
        have := Real.log_nonneg hn1; positivity
  have hpart_n : ∀ n ∈ Finset.Icc 2 ⌊x⌋₊,
      f n / (n : ℂ) = (f n * ((Real.log (n : ℝ) : ℝ) : ℂ) / (n : ℂ)) / (Real.log x : ℂ) +
        ∫ u in Set.Ioc (2 : ℝ) x, term n u := fun n hn ↦ by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx_pos.le).mp (Finset.mem_Icc.mp hn).2
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    have hint : ∫ u in Set.Ioc (2 : ℝ) x,
        Set.indicator {u : ℝ | (n : ℝ) ≤ u} (fun u ↦ (1 : ℝ) / (u * (Real.log u) ^ 2)) u =
        1 / Real.log (n : ℝ) - 1 / Real.log x := by
      have hae : Set.indicator {u : ℝ | (n : ℝ) ≤ u} (fun u ↦ (1 : ℝ) / (u * (Real.log u) ^ 2))
            =ᵐ[volume.restrict (Set.Ioc (2 : ℝ) x)]
          Set.indicator {u : ℝ | (n : ℝ) < u} (fun u ↦ (1 : ℝ) / (u * (Real.log u) ^ 2)) := by
        filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr
          (by simp : volume ({(n : ℝ)} : Set ℝ) = 0))] with u hu
        by_cases heq : u = (n : ℝ)
        · exact False.elim (hu heq)
        · simp [Set.indicator, lt_iff_le_and_ne, Ne.symm heq]
      rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.setIntegral_indicator
        (measurableSet_lt measurable_const measurable_id : MeasurableSet {u : ℝ | (n : ℝ) < u})]
      have hinter : Set.Ioc (2 : ℝ) x ∩ {u : ℝ | (n : ℝ) < u} = Set.Ioc (n : ℝ) x := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨_, hux⟩, hnu⟩ ↦ ⟨hnu, hux⟩, fun ⟨hnu, hux⟩ ↦ ⟨⟨hn2.trans_lt hnu, hux⟩, hnu⟩⟩
      rw [hinter, integral_inv_mul_log_sq_Ioc (by linarith) hnx]
    have hterm_eq : ∀ u : ℝ, term n u = (f n * ((Real.log (n : ℝ) : ℝ) : ℂ) / (n : ℂ)) *
        ((Set.indicator {u : ℝ | (n : ℝ) ≤ u}
          (fun u ↦ (1 : ℝ) / (u * (Real.log u) ^ 2)) u : ℝ) : ℂ) :=
      fun u ↦ by by_cases hnu : (n : ℝ) ≤ u <;> simp [term, hnu, div_eq_mul_inv]
    simp_rw [hterm_eq]
    rw [MeasureTheory.integral_const_mul, integral_complex_ofReal, hint]
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    have hln_c : ((Real.log (n : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hln_pos.ne'
    have hlx_c : ((Real.log x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlogx_pos.ne'
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]
    field_simp; ring
  have hsum_id : divSum f x = f 1 + logDivSum f x / (Real.log x : ℂ) +
      ∫ u in Set.Ioc (2 : ℝ) x, logDivSum f u / (((u * (Real.log u) ^ 2 : ℝ) : ℝ) : ℂ) := by
    have hsp : Finset.Icc 1 ⌊x⌋₊ = insert 1 (Finset.Icc 2 ⌊x⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    calc divSum f x = f 1 + ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, f n / (n : ℂ) := by
          dsimp only [divSum]; rw [hsp, Finset.sum_insert (by simp)]; simp
      _ = f 1 + logDivSum f x / (Real.log x : ℂ) +
            ∫ u in Set.Ioc (2 : ℝ) x, ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, term n u := by
          rw [Finset.sum_congr rfl hpart_n, Finset.sum_add_distrib, ← Finset.sum_div,
            ← hlogDiv_Icc2 x (by linarith), add_assoc, MeasureTheory.integral_finsetSum _ hterm_int]
      _ = f 1 + logDivSum f x / (Real.log x : ℂ) +
            ∫ u in Set.Ioc (2 : ℝ) x,
              logDivSum f u / (((u * (Real.log u) ^ 2 : ℝ) : ℝ) : ℂ) := by
          congr 1; refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
          have hfilter : ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, term n u =
              ∑ n ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℝ) ≤ u),
                (f n * ((Real.log (n : ℝ) : ℝ) : ℂ) / (n : ℂ)) /
                  (((u * (Real.log u) ^ 2 : ℝ) : ℝ) : ℂ) := by
            rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun n _ ↦ by by_cases hnu : (n : ℝ) ≤ u <;> simp [term, hnu]
          have hsub_eq : (Finset.Icc 2 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℝ) ≤ u) =
              Finset.Icc 2 ⌊u⌋₊ := by
            ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
            have hiff := Nat.le_floor_iff (by linarith [hu.1] : 0 ≤ u) (n := n)
            exact ⟨fun ⟨⟨h2, _⟩, hnu⟩ ↦ ⟨h2, hiff.mpr hnu⟩,
              fun ⟨h2, hnu⟩ ↦ ⟨⟨h2, hnu.trans (Nat.floor_mono hu.2)⟩, hiff.mp hnu⟩⟩
          rw [hfilter, hsub_eq, ← Finset.sum_div, ← hlogDiv_Icc2 u (by linarith [hu.1])]
  have hint_norm :
      ‖∫ u in Set.Ioc (2 : ℝ) x, logDivSum f u / (((u * (Real.log u) ^ 2 : ℝ) : ℝ) : ℂ)‖ ≤
        ∫ u in Set.Ioc (2 : ℝ) x, ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) :=
    (MeasureTheory.norm_integral_le_integral_norm _).trans_eq <|
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        have hu_pos : 0 < u := by linarith [hu.1]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hsum_id]
  have htri := (norm_add_le _ _).trans
    (add_le_add (norm_add_le (f 1) (logDivSum f x / (Real.log x : ℂ))) hint_norm)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlogx_pos.le] at htri
  linarith [hf 1]

private lemma divSum_mul_eq_sum_divSum (h g : ArithmeticFunction ℂ) {x : ℝ} (hx : 0 ≤ x) :
    divSum (fun n ↦ (h * g) n) x =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (h d / (d : ℂ)) * divSum g (x / d) := by
  dsimp only [divSum]
  have h1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (h * g) n / (n : ℂ) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, (h d * g (n / d)) / (n : ℂ) :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e ↦ h d * g e),
        Finset.sum_div]
  rw [h1, Finset.sum_sigma']
  have h2 : ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
        (h d / (d : ℂ)) * ∑ m ∈ Finset.Icc 1 ⌊x / d⌋₊, g m / (m : ℂ) =
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).sigma (fun d ↦ Finset.Icc 1 ⌊x / d⌋₊),
        (h p.1 / (p.1 : ℂ)) * (g p.2 / (p.2 : ℂ)) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma']
  rw [h2]
  refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hn1, hnx⟩, hdvd, hn0⟩
    have hd_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hprod_le : ((p.2 : ℝ) * ((p.1 / p.2 : ℕ) : ℝ)) ≤ x := by
      have hcast : ((p.2 * (p.1 / p.2) : ℕ) : ℝ) = (p.1 : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      rw [Nat.cast_mul] at hcast; linarith [(Nat.le_floor_iff hx).mp hnx]
    exact ⟨⟨hd_pos, (Nat.le_of_dvd (by omega) hdvd).trans hnx⟩,
      Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos,
      (Nat.le_floor_iff (by positivity)).mpr
        ((le_div_iff₀ (Nat.cast_pos.mpr hd_pos)).mpr (by linarith))⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := by have := congrArg Sigma.snd heq; simpa [h2] using this
    exact Sigma.ext (by rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hq, h2])
      (heq_of_eq h2)
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hd1, _⟩, hm1, hmx⟩
    have hprod_le : (q.1 * q.2 : ℕ) ≤ ⌊x⌋₊ := by
      rw [Nat.le_floor_iff hx, Nat.cast_mul]
      have h1 := (le_div_iff₀ (Nat.cast_pos (α := ℝ).mpr hd1)).mp
        ((Nat.le_floor_iff (by positivity)).mp hmx)
      linarith
    exact ⟨⟨q.1 * q.2, q.1⟩, by
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨Nat.mul_pos hd1 hm1, hprod_le⟩, dvd_mul_right q.1 q.2, (Nat.mul_pos hd1 hm1).ne'⟩,
      Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 hd1))⟩
  · intro p hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hp.2.1
    conv_lhs => arg 2; rw [← hmul]
    rw [Nat.cast_mul]; ring

private lemma logDivSum_eq_sum_vonMangoldt_mul_divSum {f : ArithmeticFunction ℂ}
    (hf_cm : f.IsCompletelyMultiplicative) {x : ℝ} (hx : 0 ≤ x) :
    logDivSum f x = ∑ d ∈ Finset.Icc 1 ⌊x⌋₊,
      (f d * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) / (d : ℂ)) * divSum f (x / d) := by
  let hΛ : ArithmeticFunction ℂ :=
    ⟨fun n ↦ f n * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ), by simp⟩
  have hconv : ∀ n : ℕ, (hΛ * f) n = f n * ((Real.log (n : ℝ) : ℝ) : ℂ) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e ↦ hΛ d * f e),
        ← ArithmeticFunction.vonMangoldt_sum, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      change f d * ((ArithmeticFunction.vonMangoldt d : ℝ) : ℂ) * f (n / d) = _
      conv_rhs => rw [← hmul]
      rw [hf_cm.map_mul]; ring
  have hdiv := divSum_mul_eq_sum_divSum hΛ f hx
  simp_rw [hconv] at hdiv
  rw [logDivSum_apply]; exact hdiv

private lemma sum_vonMangoldt_div_block_le (m : ℕ) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ ⌊Real.log (n : ℝ)⌋₊ = m) :
    ∑ n ∈ S, ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤ (Real.log 4 + 4) * Real.exp 1 := by
  have hbounds : ∀ n ∈ S, Real.exp m ≤ (n : ℝ) ∧ (n : ℝ) < Real.exp (m + 1) := fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (hS n hn).1
    have hlo : (m : ℝ) ≤ Real.log (n : ℝ) := (hS n hn).2 ▸ Nat.floor_le (Real.log_nonneg hn1)
    have hhi : Real.log (n : ℝ) < (m : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (Real.log (n : ℝ)); rwa [(hS n hn).2] at this
    exact ⟨(Real.exp_le_exp.mpr hlo).trans_eq (Real.exp_log (by linarith)),
      (Real.exp_log (by linarith)).symm.trans_lt (Real.exp_lt_exp.mpr hhi)⟩
  have hsub : S ⊆ Finset.Icc 0 ⌊Real.exp (m + 1)⌋₊ := fun n hn ↦
    Finset.mem_Icc.mpr ⟨Nat.zero_le n,
      (Nat.le_floor_iff (Real.exp_pos _).le).mpr (hbounds n hn).2.le⟩
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n / (n : ℝ)
      ≤ Real.exp (-(m : ℝ)) * ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [div_eq_mul_inv, Real.exp_neg, mul_comm]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.exp_pos _) (hbounds n hn).1)
          ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ Real.exp (-(m : ℝ)) * Chebyshev.psi (Real.exp (m + 1)) := by
        rw [Chebyshev.psi_eq_sum_Icc]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg) (Real.exp_pos _).le
    _ ≤ Real.exp (-(m : ℝ)) * ((Real.log 4 + 4) * Real.exp (m + 1)) :=
        mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = (Real.log 4 + 4) * Real.exp 1 := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma sum_vonMangoldt_div_le {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / (n : ℝ) ≤
      3 * (Real.log 4 + 4) * Real.exp 1 * Real.log x := by
  have hx_pos : 0 < x := by linarith
  have hlogx : (1 / 2 : ℝ) < Real.log x :=
    (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log two_pos hx)
  have hmaps : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, ⌊Real.log (n : ℝ)⌋₊ ∈ Finset.range (⌊Real.log x⌋₊ + 1) :=
    fun n hn ↦ by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      exact Nat.floor_mono (Real.log_le_log (by linarith)
        ((Nat.le_floor_iff hx_pos.le).mp (Finset.mem_Icc.mp hn).2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ m ∈ Finset.range (⌊Real.log x⌋₊ + 1),
          ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ ⌊Real.log (n : ℝ)⌋₊ = m),
            ArithmeticFunction.vonMangoldt n / (n : ℝ)
      ≤ ∑ _ ∈ Finset.range (⌊Real.log x⌋₊ + 1), ((Real.log 4 + 4) * Real.exp 1) :=
        Finset.sum_le_sum fun m _ ↦ sum_vonMangoldt_div_block_le m _ fun n hn ↦
          ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1, (Finset.mem_filter.mp hn).2⟩
    _ = ((⌊Real.log x⌋₊ + 1 : ℕ) : ℝ) * ((Real.log 4 + 4) * Real.exp 1) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 3 * (Real.log 4 + 4) * Real.exp 1 * Real.log x := by
        have h1 : ((⌊Real.log x⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log x + 1 := by
          push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ Real.log x)]
        nlinarith [show (0 : ℝ) ≤ (Real.log 4 + 4) * Real.exp 1 by positivity]

private lemma norm_logDivSum_sub_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {w u₁ u₂ : ℝ} (hw : 1 ≤ w)
    (hu₁ : Real.exp (w - 1) ≤ u₁) (hu₁' : u₁ ≤ Real.exp w)
    (hu₂ : Real.exp (w - 1) ≤ u₂) (hu₂' : u₂ ≤ Real.exp w) :
    ‖logDivSum f u₁ - logDivSum f u₂‖ ≤ 3 * w := by
  have hmain : ∀ {a b : ℝ}, Real.exp (w - 1) ≤ a → a ≤ b → b ≤ Real.exp w →
      ‖logDivSum f b - logDivSum f a‖ ≤ 3 * w := fun {a b} ha hab hb ↦ by
    have hb_pos : 0 < b := ((Real.exp_pos _).trans_le ha).trans_le hab
    have hfl_le : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
    have hIcc_eq : Finset.Icc 1 ⌊b⌋₊ = Finset.Icc 1 ⌊a⌋₊ ∪ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 ⌊a⌋₊) (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [logDivSum_apply, logDivSum_apply, hIcc_eq, Finset.sum_union hdisj, add_sub_cancel_left]
    calc ‖∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * ((Real.log (k : ℝ) : ℝ) : ℂ) / (k : ℂ)‖
        ≤ ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, ‖f k * ((Real.log (k : ℝ) : ℝ) : ℂ) / (k : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (w / Real.exp (w - 1)) := Finset.sum_le_sum fun k hk ↦ by
          have hka : a < (k : ℝ) :=
            (Nat.lt_floor_add_one a).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp hk).1)
          have hkb : (k : ℝ) ≤ b := (Nat.le_floor_iff hb_pos.le).mp (Finset.mem_Ioc.mp hk).2
          have hk1 : (1 : ℝ) ≤ (k : ℝ) :=
            (Real.one_le_exp (by linarith)).trans (ha.trans hka.le)
          rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast,
            Real.norm_of_nonneg (Real.log_nonneg hk1)]
          exact div_le_div₀ (by linarith)
            ((mul_le_of_le_one_left (Real.log_nonneg hk1) (hf k)).trans
              ((Real.log_le_log (by linarith) (hkb.trans hb)).trans_eq (Real.log_exp w)))
            (Real.exp_pos _) (ha.trans hka.le)
      _ ≤ Real.exp w * (w / Real.exp (w - 1)) := by
          simp only [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (((Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le hb_pos.le)).trans hb)
            (by positivity)
      _ = Real.exp 1 * w := by
          rw [mul_div_assoc', mul_comm (Real.exp w), mul_div_assoc, ← Real.exp_sub,
            show w - (w - 1) = 1 by ring, mul_comm]
      _ ≤ 3 * w := by nlinarith [Real.exp_one_lt_d9]
  rcases le_total u₁ u₂ with hle | hle
  · rw [norm_sub_rev]; exact hmain hu₁ hle hu₂'
  · exact hmain hu₂ hle hu₁'

private lemma norm_logDivSum_div_le_integral_avg {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    {L w t : ℝ} (hw2 : 2 ≤ w) (hwL : w ≤ L)
    (hlo : Real.exp (w - 1) ≤ t) (hhi : t ≤ Real.exp w) :
    ‖logDivSum f t‖ / Real.log t ≤
      6 + 2 * L * ∫ u in Set.Ioc (Real.exp (w - 1)) (Real.exp w),
        ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) := by
  have ha2 : 2 ≤ Real.exp (w - 1) :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hab : Real.exp (w - 1) ≤ Real.exp w := Real.exp_le_exp.mpr (by linarith)
  have hlogt_ge : w / 2 ≤ Real.log t := by
    have h1 := (Real.log_le_log (Real.exp_pos _) hlo).trans_eq' (Real.log_exp (w - 1))
    linarith
  have hinv_int : IntegrableOn (fun u : ℝ ↦ (1 : ℝ) / u)
      (Set.Ioc (Real.exp (w - 1)) (Real.exp w)) volume :=
    (continuousOn_const.div continuousOn_id fun u hu ↦
      show (u : ℝ) ≠ 0 from
        ((Real.exp_pos (w - 1)).trans_le (Set.mem_Icc.mp hu).1).ne').integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hinv_eq : ∫ u in Set.Ioc (Real.exp (w - 1)) (Real.exp w), (1 : ℝ) / u = 1 := by
    rw [integral_inv_Ioc (Real.exp_pos _) hab, Real.log_exp, Real.log_exp]; ring
  set c := ‖logDivSum f t‖ / Real.log t
  have hpt_u : ∀ u ∈ Set.Ioc (Real.exp (w - 1)) (Real.exp w),
      c * ((1 : ℝ) / u) ≤ 6 * ((1 : ℝ) / u) +
        (2 * L) * (‖logDivSum f u‖ / (u * (Real.log u) ^ 2)) := fun u hu ↦ by
    have hu_pos : 0 < u := (Real.exp_pos _).trans hu.1
    have hlu_pos : 0 < Real.log u := Real.log_pos (by linarith [ha2.trans hu.1.le])
    have hlu_le_w : Real.log u ≤ w := (Real.log_le_log hu_pos hu.2).trans_eq (Real.log_exp w)
    have hdiff := norm_logDivSum_sub_le hf (by linarith : 1 ≤ w) hlo hhi hu.1.le hu.2
    have hnorm_le : ‖logDivSum f t‖ ≤ ‖logDivSum f u‖ + 3 * w := by
      linarith [norm_le_insert' (logDivSum f t) (logDivSum f u)]
    have hc_le : c ≤ 6 + 2 * ‖logDivSum f u‖ / w :=
      (div_le_div₀ (by positivity) hnorm_le (by positivity) hlogt_ge).trans_eq (by field_simp; ring)
    have hlu_sq : (Real.log u) ^ 2 ≤ w * L := by nlinarith
    have hsec : 2 * ‖logDivSum f u‖ / w ≤ 2 * L * (‖logDivSum f u‖ / (Real.log u) ^ 2) := by
      rw [show 2 * L * (‖logDivSum f u‖ / (Real.log u) ^ 2) =
          (2 * L * ‖logDivSum f u‖) / (Real.log u) ^ 2 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg (logDivSum f u)]
    exact (mul_le_mul_of_nonneg_right (by linarith :
      c ≤ 6 + 2 * L * (‖logDivSum f u‖ / (Real.log u) ^ 2))
      (div_nonneg zero_le_one hu_pos.le)).trans_eq (by ring)
  have hint_log := (integrableOn_norm_logDivSum_div hf ha2 (b := Real.exp w)).const_mul (2 * L)
  have hle := MeasureTheory.setIntegral_mono_on (hinv_int.const_mul c)
    ((hinv_int.const_mul 6).add hint_log) measurableSet_Ioc hpt_u
  simp only [Pi.add_apply] at hle
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add (hinv_int.const_mul 6) hint_log,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    hinv_eq, mul_one, mul_one] at hle
  exact hle

private lemma exists_norm_divSum_le_of_completelyMultiplicative :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ArithmeticFunction ℂ}, f.IsCompletelyMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {x : ℝ}, 2 ≤ x →
        ‖divSum f x‖ ≤ C * Real.log x * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) x) := by
  obtain ⟨C_int, hCint, hint_le⟩ := exists_integral_logDivSum_le
  obtain ⟨C_fl, hCfl, hfl⟩ := exists_one_le_log_mul_exp_neg_half_distanceSq
  set C_ψe : ℝ := (Real.log 4 + 4) * Real.exp 1
  set C_Λ : ℝ := 3 * C_ψe
  set C_A : ℝ := (4 * C_Λ + 6 * C_ψe) * C_fl + (C_Λ + 2 * C_ψe) * C_int
  set C_cm : ℝ := max (9 * C_fl) (C_fl + C_A + C_int)
  refine ⟨C_cm, by positivity, fun {f} hf_cm hf {x} hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  set L : ℝ := Real.log x
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  set W : ℝ := L * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) x)
  have hW_nn : 0 ≤ W := by positivity
  have hfloor : 1 ≤ C_fl * W := (hfl (fun p _ ↦ hf p) hx).trans_eq (by dsimp only [W]; ring)
  by_cases hL3 : L < 3
  · have htriv : ‖divSum f x‖ ≤ 9 := by
      linarith [norm_divSum_le_log_add_one hf (by linarith : 1 ≤ x)]
    have h1 : ‖divSum f x‖ ≤ (9 * C_fl) * W :=
      (htriv.trans (le_mul_of_one_le_right (by norm_num) hfloor)).trans_eq (by ring)
    exact (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW_nn)).trans_eq
      (by dsimp only [W]; ring)
  push Not at hL3
  have hInt_x : ∫ u in Set.Ioc (2 : ℝ) x, ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) ≤ C_int * W :=
    (hint_le hf_cm hf hx).trans_eq (by dsimp only [W]; ring)
  have hLam_sub : ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 ⌊x⌋₊ →
      ∑ d ∈ T, ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ C_Λ * L := fun T hT ↦
    (Finset.sum_le_sum_of_subset_of_nonneg hT fun d _ _ ↦
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)).trans
      (by simpa only [C_Λ, C_ψe, mul_assoc] using sum_vonMangoldt_div_le hx)
  set S_ge2 := Finset.Icc 2 ⌊x⌋₊
  set S_high := S_ge2.filter (fun d : ℕ ↦ x / Real.exp 2 < (d : ℝ))
  set S_mid := S_ge2.filter (fun d : ℕ ↦ (d : ℝ) ≤ x / Real.exp 2)
  have hnorm_ge2 : ‖logDivSum f x‖ ≤
      ∑ d ∈ S_ge2, (ArithmeticFunction.vonMangoldt d / (d : ℝ)) * ‖divSum f (x / d)‖ := by
    rw [logDivSum_eq_sum_vonMangoldt_mul_divSum hf_cm hx_pos.le]
    have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
    have hsp : Finset.Icc 1 ⌊x⌋₊ = insert 1 S_ge2 := by
      ext d; simp only [S_ge2, Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp [S_ge2])]
    simp only [ArithmeticFunction.vonMangoldt_apply_one, Complex.ofReal_zero, mul_zero, zero_div,
      zero_mul, zero_add]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by have := (Finset.mem_Icc.mp hd).1; positivity
    rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    gcongr; exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hf d)
  have hS_split : S_ge2 = S_mid ∪ S_high := by
    ext d; simp only [S_mid, S_high, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hd ↦ (le_or_gt (d : ℝ) (x / Real.exp 2)).imp (⟨hd, ·⟩) (⟨hd, ·⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hS_disj : Disjoint S_mid S_high := Finset.disjoint_left.mpr fun d h1 h2 ↦ by
    linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hge2_sub : S_ge2 ⊆ Finset.Icc 1 ⌊x⌋₊ := Finset.Icc_subset_Icc_left (by omega)
  have hHigh_le :
      ∑ d ∈ S_high, (ArithmeticFunction.vonMangoldt d / (d : ℝ)) * ‖divSum f (x / d)‖ ≤
        3 * C_Λ * C_fl * L * W := by
    have hpt : ∀ d ∈ S_high, ‖divSum f (x / d)‖ ≤ 3 := fun d hd ↦ by
      have hd_mem := Finset.mem_filter.mp hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by have := (Finset.mem_Icc.mp hd_mem.1).1; positivity
      have hxd_lt : x / (d : ℝ) < Real.exp 2 := by
        rw [div_lt_iff₀ hd_pos]; linarith [(div_lt_iff₀ (Real.exp_pos 2)).mp hd_mem.2]
      by_cases h1 : x / (d : ℝ) < 1
      · dsimp only [divSum]; rw [Nat.floor_eq_zero.mpr h1]; simp
      · push Not at h1
        have := (Real.log_le_log (by linarith) hxd_lt.le).trans_eq (Real.log_exp 2)
        linarith [norm_divSum_le_log_add_one hf h1]
    calc ∑ d ∈ S_high, (ArithmeticFunction.vonMangoldt d / (d : ℝ)) * ‖divSum f (x / d)‖
        ≤ (∑ d ∈ S_high, ArithmeticFunction.vonMangoldt d / (d : ℝ)) * 3 := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left (hpt d hd)
            (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))
      _ ≤ (C_Λ * L) * 3 := mul_le_mul_of_nonneg_right
          (hLam_sub S_high ((Finset.filter_subset _ _).trans hge2_sub)) (by norm_num)
      _ ≤ 3 * C_Λ * C_fl * L * W :=
          (le_mul_of_one_le_right (by positivity) hfloor).trans_eq (by ring)
  have hMid_le :
      ∑ d ∈ S_mid, (ArithmeticFunction.vonMangoldt d / (d : ℝ)) * ‖divSum f (x / d)‖ ≤
        ((C_Λ + 6 * C_ψe) * C_fl + (C_Λ + 2 * C_ψe) * C_int) * L * W := by
    have habel_mid (d : ℕ) (hd : d ∈ S_mid) :
        ‖divSum f (x / d)‖ ≤ (1 + C_int * W) + ‖logDivSum f (x / d)‖ / Real.log (x / d) := by
      have hd_mem := Finset.mem_filter.mp hd
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd_mem.1).1
      have hxd2 : 2 ≤ x / (d : ℝ) :=
        ((by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans
          (Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 2 by norm_num))).trans <| by
            rw [le_div_iff₀ (by linarith)]; linarith [(le_div_iff₀ (Real.exp_pos 2)).mp hd_mem.2]
      have hint_sub : ∫ u in Set.Ioc (2 : ℝ) (x / d), ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) ≤
          ∫ u in Set.Ioc (2 : ℝ) x, ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) :=
        MeasureTheory.setIntegral_mono_set (integrableOn_norm_logDivSum_div hf le_rfl)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
            div_nonneg (norm_nonneg _) (mul_nonneg (by linarith [hu.1]) (sq_nonneg _)))
          (Eventually.of_forall (Set.Ioc_subset_Ioc_right (div_le_self hx_pos.le (by linarith))))
      linarith [norm_divSum_le_abel hf hxd2, hint_sub, hInt_x]
    have hsplit_mid :
        ∑ d ∈ S_mid, (ArithmeticFunction.vonMangoldt d / (d : ℝ)) * ‖divSum f (x / d)‖ ≤
          (∑ d ∈ S_mid, ArithmeticFunction.vonMangoldt d / (d : ℝ)) * (1 + C_int * W) +
          ∑ d ∈ S_mid, (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
            (‖logDivSum f (x / d)‖ / Real.log (x / d)) := by
      refine (Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left (habel_mid d hd)
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))).trans_eq ?_
      rw [Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hpart1 : (∑ d ∈ S_mid, ArithmeticFunction.vonMangoldt d / (d : ℝ)) * (1 + C_int * W) ≤
        (C_Λ * C_fl + C_Λ * C_int) * L * W := by
      have h1 := mul_le_mul_of_nonneg_right
        (hLam_sub S_mid ((Finset.filter_subset _ _).trans hge2_sub))
        (show 0 ≤ 1 + C_int * W by positivity)
      have h2 : C_Λ * L * 1 ≤ C_Λ * L * (C_fl * W) :=
        mul_le_mul_of_nonneg_left hfloor (by positivity)
      nlinarith
    set M_lim : ℕ := ⌊L - 2⌋₊ + 1
    have hM_le : (M_lim : ℝ) ≤ L := by
      dsimp only [M_lim]; push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ L - 2)]
    have hmaps_mid : ∀ d ∈ S_mid, ⌊Real.log (d : ℝ)⌋₊ ∈ Finset.range M_lim := fun d hd ↦ by
      have hd_mem := Finset.mem_filter.mp hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by have := (Finset.mem_Icc.mp hd_mem.1).1; positivity
      have h1 := Real.log_le_log hd_pos hd_mem.2
      rw [Real.log_div hx_pos.ne' (Real.exp_pos 2).ne', Real.log_exp] at h1
      rw [Finset.mem_range, Nat.lt_succ_iff]; exact Nat.floor_mono h1
    have hfiber_le : ∀ m ∈ Finset.range M_lim,
        ∑ d ∈ S_mid.filter (fun d : ℕ ↦ ⌊Real.log (d : ℝ)⌋₊ = m),
            (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
              (‖logDivSum f (x / d)‖ / Real.log (x / d)) ≤
          C_ψe * (6 + 2 * L * ∫ u in Set.Ioc (Real.exp (L - ((m + 1 : ℕ) : ℝ)))
              (Real.exp (L - (m : ℝ))),
            ‖logDivSum f u‖ / (u * (Real.log u) ^ 2)) := fun m hm ↦ by
      have hm_le : (m : ℝ) ≤ L - 2 :=
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).trans
          (Nat.floor_le (by linarith))
      rw [show L - ((m + 1 : ℕ) : ℝ) = (L - (m : ℝ)) - 1 by push_cast; ring]
      have hpt_d : ∀ d ∈ S_mid.filter (fun d : ℕ ↦ ⌊Real.log (d : ℝ)⌋₊ = m),
          ‖logDivSum f (x / d)‖ / Real.log (x / d) ≤
            6 + 2 * L * ∫ u in Set.Ioc (Real.exp ((L - (m : ℝ)) - 1)) (Real.exp (L - (m : ℝ))),
              ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) := fun d hd ↦ by
        have hd_f := Finset.mem_filter.mp hd
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_f.1).1).1
        have hlo_d : (m : ℝ) ≤ Real.log (d : ℝ) :=
          hd_f.2 ▸ Nat.floor_le (Real.log_nonneg (by linarith))
        have hhi_d : Real.log (d : ℝ) < (m : ℝ) + 1 := by
          have := Nat.lt_floor_add_one (Real.log (d : ℝ)); rwa [hd_f.2] at this
        have hlog_xd : Real.log (x / (d : ℝ)) = L - Real.log (d : ℝ) :=
          Real.log_div hx_pos.ne' (by linarith)
        refine norm_logDivSum_div_le_integral_avg hf (by linarith) (by linarith)
          ((Real.exp_le_exp.mpr (by linarith)).trans_eq
            (Real.exp_log (div_pos hx_pos (by linarith))))
          ((Real.exp_log (div_pos hx_pos (by linarith))).symm.trans_le
            (Real.exp_le_exp.mpr (by linarith)))
      have hblock :
          ∑ d ∈ S_mid.filter (fun d : ℕ ↦ ⌊Real.log (d : ℝ)⌋₊ = m),
              ArithmeticFunction.vonMangoldt d / (d : ℝ) ≤ C_ψe :=
        sum_vonMangoldt_div_block_le m _ fun d hd ↦
          ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
              omega, (Finset.mem_filter.mp hd).2⟩
      have hint_nn : 0 ≤ ∫ u in Set.Ioc (Real.exp ((L - (m : ℝ)) - 1)) (Real.exp (L - (m : ℝ))),
          ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) :=
        MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun u hu ↦
          div_nonneg (norm_nonneg _) (mul_nonneg ((Real.exp_pos _).trans hu.1).le (sq_nonneg _))
      exact ((Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left (hpt_d d hd)
        (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))).trans_eq
        (Finset.sum_mul _ _ _).symm).trans
        (mul_le_mul_of_nonneg_right hblock
          (add_nonneg (by norm_num) (mul_nonneg (by linarith) hint_nn)))
    have hshells_le_x :
        ∑ m ∈ Finset.range M_lim,
            ∫ u in Set.Ioc (Real.exp (L - ((m + 1 : ℕ) : ℝ))) (Real.exp (L - (m : ℝ))),
              ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) ≤ C_int * W := by
      have hy_ge2 : ∀ j ≤ M_lim, 2 ≤ Real.exp (L - (j : ℝ)) := fun j hj ↦
        (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans <|
          Real.exp_le_exp.mpr (by
            have : (j : ℝ) ≤ (M_lim : ℝ) := Nat.cast_le.mpr hj
            dsimp only [M_lim] at this; push_cast at this
            linarith [Nat.floor_le (by linarith : 0 ≤ L - 2)])
      rw [← setIntegral_logDivSum_telescope hf (fun m ↦ Real.exp (L - (m : ℝ)))
        (fun j ↦ Real.exp_le_exp.mpr (by push_cast; linarith)) hy_ge2]
      simp only [Nat.cast_zero, sub_zero, L, Real.exp_log hx_pos]
      exact (MeasureTheory.setIntegral_mono_set
        (integrableOn_norm_logDivSum_div hf le_rfl (b := x))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
          div_nonneg (norm_nonneg _) (mul_nonneg (by linarith [hu.1]) (sq_nonneg _)))
        (Eventually.of_forall (Set.Ioc_subset_Ioc_left (hy_ge2 M_lim le_rfl)))).trans hInt_x
    have hpart2 :
        ∑ d ∈ S_mid, (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
            (‖logDivSum f (x / d)‖ / Real.log (x / d)) ≤
          (6 * C_ψe * C_fl + 2 * C_ψe * C_int) * L * W := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_mid]
      calc ∑ m ∈ Finset.range M_lim,
              ∑ d ∈ S_mid.filter (fun d : ℕ ↦ ⌊Real.log (d : ℝ)⌋₊ = m),
                (ArithmeticFunction.vonMangoldt d / (d : ℝ)) *
                  (‖logDivSum f (x / d)‖ / Real.log (x / d))
          ≤ 6 * C_ψe * (M_lim : ℝ) + 2 * C_ψe * L *
              ∑ m ∈ Finset.range M_lim,
                ∫ u in Set.Ioc (Real.exp (L - ((m + 1 : ℕ) : ℝ))) (Real.exp (L - (m : ℝ))),
                  ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) :=
            (Finset.sum_le_sum hfiber_le).trans_eq <| by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
                nsmul_eq_mul, ← mul_assoc, ← Finset.mul_sum]; ring
        _ ≤ 6 * C_ψe * L + 2 * C_ψe * L * (C_int * W) := by gcongr
        _ ≤ (6 * C_ψe * C_fl + 2 * C_ψe * C_int) * L * W :=
            (add_le_add (le_mul_of_one_le_right (show 0 ≤ 6 * C_ψe * L by positivity) hfloor)
              le_rfl).trans_eq (by ring)
    linarith [hsplit_mid, hpart1, hpart2]
  have hlogDiv_div : ‖logDivSum f x‖ / L ≤ C_A * W := by
    rw [div_le_iff₀ hL_pos]
    rw [hS_split, Finset.sum_union hS_disj] at hnorm_ge2
    have : ((C_Λ + 6 * C_ψe) * C_fl + (C_Λ + 2 * C_ψe) * C_int) * L * W +
        3 * C_Λ * C_fl * L * W = C_A * W * L := by dsimp only [C_A]; ring
    linarith
  calc ‖divSum f x‖
      ≤ 1 + ‖logDivSum f x‖ / L +
          ∫ u in Set.Ioc (2 : ℝ) x, ‖logDivSum f u‖ / (u * (Real.log u) ^ 2) :=
        norm_divSum_le_abel hf hx
    _ ≤ (C_fl + C_A + C_int) * W := by linarith
    _ ≤ C_cm * L * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) x) :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hW_nn).trans_eq (by dsimp only [W]; ring)

end CompletelyMultiplicativeBound

/-! ### Section 3: Multiplicative reduction, main bound, vanishing corollary, and sharpness -/

section MainResults

private lemma sum_Icc_two_one_div_mul_sub_one :
    ∀ M : ℕ, 1 ≤ M →
      ∑ n ∈ Finset.Icc 2 M, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / (M : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := sum_Icc_two_one_div_mul_sub_one (m + 1) (Nat.succ_pos m)
    have hsp : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), ih]
    have h1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    push_cast; rw [show (m : ℝ) + 2 - 1 = (m : ℝ) + 1 by ring]; field_simp; ring

private lemma sum_smooth_le_euler_prod {g : ℕ → ℝ} (hg0 : ∀ n, 0 ≤ g n) (hg1 : g 1 = 1)
    (hg_mul : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n) (N : ℕ) :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ ↦ d.primeFactors ⊆ S), g d ≤
        ∏ p ∈ S, ∑ k ∈ Finset.range (N + 1), g (p ^ k) := by
  classical
  intro S; induction S using Finset.induction with
  | empty =>
    intro _
    have hsub : (Finset.Icc 1 N).filter (fun d : ℕ ↦ d.primeFactors ⊆ ∅) ⊆ {1} := fun d hd ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.subset_empty,
        Nat.primeFactors_eq_empty, Finset.mem_singleton] at hd ⊢; omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hg0 n).trans_eq (by simp [hg1])
  | @insert p S hpS ih =>
    intro hpr
    have hp : p.Prime := hpr p (Finset.mem_insert_self p S)
    set T₁ := (Finset.Icc 1 N).filter (fun d : ℕ ↦ d.primeFactors ⊆ insert p S)
    set T₀ := (Finset.Icc 1 N).filter (fun d : ℕ ↦ d.primeFactors ⊆ S)
    have hmaps : ∀ d ∈ T₁, d.factorization p ∈ Finset.range (N + 1) := fun d hd ↦ by
      have hd_m := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt)).trans
        ((Nat.le_of_dvd (by omega) (Nat.ordProj_dvd d p)).trans hd_m.2)
    rw [Finset.prod_insert hpS, ← Finset.sum_fiberwise_of_maps_to hmaps]
    calc ∑ k ∈ Finset.range (N + 1), ∑ d ∈ T₁.filter (fun d : ℕ ↦ d.factorization p = k), g d
        ≤ ∑ k ∈ Finset.range (N + 1), g (p ^ k) * ∑ m ∈ T₀, g m :=
          Finset.sum_le_sum fun k _ ↦ by
            set Fk := T₁.filter (fun d : ℕ ↦ d.factorization p = k)
            have heq_f : ∑ d ∈ Fk, g d = g (p ^ k) * ∑ d ∈ Fk, g (d / p ^ k) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
              have hd_f := Finset.mem_filter.mp hd
              have hd0 : d ≠ 0 := by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd_f.1).1).1; omega
              have hfac : p ^ k * (d / p ^ k) = d := hd_f.2 ▸ Nat.ordProj_mul_ordCompl_eq_self d p
              conv_lhs => rw [← hfac]
              exact hg_mul ((hd_f.2 ▸ Nat.coprime_ordCompl hp hd0).pow_left k)
            rw [heq_f]; refine mul_le_mul_of_nonneg_left ?_ (hg0 _)
            have hsub_img : Fk.image (fun d ↦ d / p ^ k) ⊆ T₀ := fun m hm ↦ by
              rcases Finset.mem_image.mp hm with ⟨d, hd, rfl⟩
              have hd_f := Finset.mem_filter.mp hd; have hd_t := Finset.mem_filter.mp hd_f.1
              have hd_m := Finset.mem_Icc.mp hd_t.1
              have hd0 : d ≠ 0 := by omega
              have hfac : p ^ k * (d / p ^ k) = d := hd_f.2 ▸ Nat.ordProj_mul_ordCompl_eq_self d p
              have hm_pos : 1 ≤ d / p ^ k :=
                Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hfac; omega
              refine Finset.mem_filter.mpr
                ⟨Finset.mem_Icc.mpr ⟨hm_pos, (Nat.div_le_self d _).trans hd_m.2⟩, fun q hq ↦ ?_⟩
              have hdvd_d : d / p ^ k ∣ d := ⟨p ^ k, by rw [mul_comm, hfac]⟩
              have hqd : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr
                ⟨Nat.prime_of_mem_primeFactors hq,
                  (Nat.dvd_of_mem_primeFactors hq).trans hdvd_d, hd0⟩
              have hq_ne : q ≠ p := by
                rintro rfl
                exact hp.not_dvd_one ((hd_f.2 ▸ Nat.coprime_ordCompl hp hd0).gcd_eq_one ▸
                  Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hq))
              exact (Finset.mem_insert.mp (hd_t.2 hqd)).resolve_left hq_ne
            rw [← Finset.sum_image fun d₁ hd₁ d₂ hd₂ heq ↦ by
              have h1 : p ^ k * (d₁ / p ^ k) = d₁ :=
                (Finset.mem_filter.mp hd₁).2 ▸ Nat.ordProj_mul_ordCompl_eq_self d₁ p
              have h2 : p ^ k * (d₂ / p ^ k) = d₂ :=
                (Finset.mem_filter.mp hd₂).2 ▸ Nat.ordProj_mul_ordCompl_eq_self d₂ p
              rw [← h1, ← h2, heq]]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun n _ _ ↦ hg0 n
      _ ≤ (∑ k ∈ Finset.range (N + 1), g (p ^ k)) *
            ∏ q ∈ S, ∑ k ∈ Finset.range (N + 1), g (q ^ k) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_left (ih fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq))
            (Finset.sum_nonneg fun _ _ ↦ hg0 _)

private lemma exists_completelyMultiplicative_factorization {f : ArithmeticFunction ℂ}
    (hf_mult : f.IsMultiplicative) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ∃ (f_cm h : ArithmeticFunction ℂ),
      f_cm.IsCompletelyMultiplicative ∧ (∀ n, ‖f_cm n‖ ≤ 1) ∧
      (∀ p : ℕ, p.Prime → f_cm p = f p) ∧ h * f_cm = f ∧
      ∀ N : ℕ, ∑ d ∈ Finset.Icc 1 N, ‖h d‖ / (d : ℝ) ≤ Real.exp 2 := by
  have hfac_zero : ∀ {n p : ℕ}, p ∉ n.primeFactors → n.factorization p = 0 := fun hp ↦
    Finsupp.notMem_support_iff.mp (Nat.support_factorization _ ▸ hp)
  let f_cm : ArithmeticFunction ℂ :=
    ⟨fun n ↦ if n = 0 then 0 else ∏ p ∈ n.primeFactors, f p ^ (n.factorization p), by simp⟩
  let h : ArithmeticFunction ℂ :=
    ⟨fun n ↦ if n = 0 then 0 else
      ∏ p ∈ n.primeFactors,
        (f (p ^ n.factorization p) - f p * f (p ^ (n.factorization p - 1))), by simp⟩
  have hfcm_cm : f_cm.IsCompletelyMultiplicative := by
    rw [ArithmeticFunction.isCompletelyMultiplicative_iff]
    refine ⟨by simp [f_cm], fun m n ↦ ?_⟩
    rcases eq_or_ne m 0 with rfl | hm0; · simp [f_cm]
    rcases eq_or_ne n 0 with rfl | hn0; · simp [f_cm]
    have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
    simp only [f_cm, ArithmeticFunction.coe_mk, ite_eq_right_iff.mpr (fun heq ↦ (hmn0 heq).elim),
      ite_eq_right_iff.mpr (fun heq ↦ (hm0 heq).elim),
      ite_eq_right_iff.mpr (fun heq ↦ (hn0 heq).elim)]
    rw [Nat.primeFactors_mul hm0 hn0,
      show ∏ p ∈ m.primeFactors ∪ n.primeFactors, f p ^ ((m * n).factorization p) =
          (∏ p ∈ m.primeFactors ∪ n.primeFactors, f p ^ (m.factorization p)) *
            ∏ p ∈ m.primeFactors ∪ n.primeFactors, f p ^ (n.factorization p) by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p _ ↦ by
          rw [Nat.factorization_mul hm0 hn0, add_apply, pow_add]]
    congr 1
    · exact (Finset.prod_subset Finset.subset_union_left fun p _ hp ↦ by
        rw [hfac_zero hp, pow_zero]).symm
    · exact (Finset.prod_subset Finset.subset_union_right fun p _ hp ↦ by
        rw [hfac_zero hp, pow_zero]).symm
  have hfcm_bdd : ∀ n, ‖f_cm n‖ ≤ 1 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [f_cm]
    · simp only [f_cm, ArithmeticFunction.coe_mk,
        ite_eq_right_iff.mpr (fun heq ↦ (hn0 heq).elim), norm_prod, norm_pow]
      exact Finset.prod_le_one₀ (fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
        (fun p _ ↦ pow_le_one₀ (norm_nonneg _) (hf p))
  have hfcm_prime : ∀ p : ℕ, p.Prime → f_cm p = f p := fun p hp ↦ by
    simp [f_cm, hp.ne_zero, Nat.Prime.primeFactors hp, hp.factorization_self]
  have hh_mult : h.IsMultiplicative := by
    refine ⟨by simp [h], fun {m n} hcop ↦ ?_⟩
    rcases eq_or_ne m 0 with rfl | hm0; · simp [h]
    rcases eq_or_ne n 0 with rfl | hn0; · simp [h]
    have hmn0 : m * n ≠ 0 := mul_ne_zero hm0 hn0
    simp only [h, ArithmeticFunction.coe_mk, ite_eq_right_iff.mpr (fun heq ↦ (hmn0 heq).elim),
      ite_eq_right_iff.mpr (fun heq ↦ (hm0 heq).elim),
      ite_eq_right_iff.mpr (fun heq ↦ (hn0 heq).elim)]
    rw [Nat.primeFactors_mul hm0 hn0, Finset.prod_union hcop.disjoint_primeFactors]
    congr 1 <;> refine Finset.prod_congr rfl fun p hp ↦ by
      rw [Nat.factorization_mul hm0 hn0, add_apply]
      first
      | rw [hfac_zero (Finset.disjoint_left.mp hcop.disjoint_primeFactors hp), add_zero]
      | rw [hfac_zero (Finset.disjoint_right.mp hcop.disjoint_primeFactors hp), zero_add]
  have hh_ppow : ∀ {p k : ℕ}, p.Prime → 1 ≤ k →
      h (p ^ k) = f (p ^ k) - f p * f (p ^ (k - 1)) := fun {p k} hp hk ↦ by
    have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
    simp only [h, ArithmeticFunction.coe_mk, ite_eq_right_iff.mpr (fun heq ↦ (hne heq).elim),
      Nat.primeFactors_pow p (by omega : k ≠ 0), hp.primeFactors, Finset.prod_singleton,
      hp.factorization_pow, Finsupp.single_eq_same]
  have hconv : h * f_cm = f := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      (h * f_cm) (hh_mult.mul hfcm_cm.isMultiplicative) f hf_mult]
    intro p k hp; induction k with
    | zero => simp [hh_mult.map_one, hfcm_cm.map_one, hf_mult.map_one]
    | succ k ih =>
      have hsum_ppow : ∀ m : ℕ, (h * f_cm) (p ^ m) =
          ∑ i ∈ Finset.range (m + 1), h (p ^ i) * f p ^ (m - i) := fun m ↦ by
        rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d e ↦ h d * f_cm e),
          Nat.divisors_prime_pow hp, Finset.sum_map]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Function.Embedding.coeFn_mk,
          Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp.pos, hfcm_cm.map_pow,
          hfcm_prime p hp]
      rw [hsum_ppow (k + 1), Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
        hh_ppow hp (show 1 ≤ k + 1 by omega), Nat.add_sub_cancel]
      have hprev : ∑ i ∈ Finset.range (k + 1), h (p ^ i) * f p ^ (k + 1 - i) =
          (∑ i ∈ Finset.range (k + 1), h (p ^ i) * f p ^ (k - i)) * f p := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]; ring
      rw [hprev, ← hsum_ppow k, ih]; ring
  have hsum_h : ∀ N : ℕ, ∑ d ∈ Finset.Icc 1 N, ‖h d‖ / (d : ℝ) ≤ Real.exp 2 := fun N ↦ by
    let P : Finset ℕ := (Finset.Icc 1 N).filter Nat.Prime
    let g : ℕ → ℝ := fun d ↦ ‖h d‖ / (d : ℝ)
    have hg0 : ∀ n, 0 ≤ g n := fun n ↦ div_nonneg (norm_nonneg _) (Nat.cast_nonneg n)
    have hg1 : g 1 = 1 := by simp [g, hh_mult.map_one]
    have hg_mul : ∀ {m n : ℕ}, m.Coprime n → g (m * n) = g m * g n := fun hcop ↦ by
      simp only [g, hh_mult.map_mul_of_coprime hcop.gcd_eq_one, norm_mul, Nat.cast_mul,
        mul_div_mul_comm]
    have hfilt_eq : (Finset.Icc 1 N).filter (fun d : ℕ ↦ d.primeFactors ⊆ P) = Finset.Icc 1 N := by
      refine Finset.filter_true_of_mem fun d hd p hp ↦ ?_
      have hd1 := (Finset.mem_Icc.mp hd).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos,
        (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans
          (Finset.mem_Icc.mp hd).2⟩, Nat.prime_of_mem_primeFactors hp⟩
    have heuler : ∑ d ∈ Finset.Icc 1 N, g d ≤ ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), g (p ^ k) :=
      hfilt_eq ▸ sum_smooth_le_euler_prod hg0 hg1 hg_mul N P fun p hp ↦ (Finset.mem_filter.mp hp).2
    have hfactor_le : ∀ p ∈ P,
        ∑ k ∈ Finset.range (N + 1), g (p ^ k) ≤ Real.exp (2 / ((p : ℝ) * ((p : ℝ) - 1))) :=
      fun p hp ↦ by
        have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have hgp0 : g (p ^ 0) = 1 := by simpa only [pow_zero] using hg1
        have hgp1 : g (p ^ 1) = 0 := by
          change ‖h (p ^ 1)‖ / ((p ^ 1 : ℕ) : ℝ) = 0
          rw [hh_ppow hpr le_rfl, pow_one, Nat.sub_self, pow_zero, hf_mult.map_one, mul_one,
            sub_self, norm_zero, zero_div]
        have hsum_le : ∑ k ∈ Finset.range (N + 1), g (p ^ k) ≤
            1 + 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have hpos_r : (0 : ℝ) ≤ 2 / ((p : ℝ) * ((p : ℝ) - 1)) :=
            div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
          rcases Nat.lt_or_ge N 2 with hN2 | hN2
          · interval_cases N
            · rw [Finset.sum_range_one, hgp0]; linarith
            · rw [Finset.sum_range_succ, Finset.sum_range_one, hgp0, hgp1, add_zero]; linarith
          · have hsp : Finset.range (N + 1) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hgp0, hgp1, zero_add]
            have hle_geom : ∑ k ∈ Finset.Icc 2 N, g (p ^ k) ≤
                (2 / (p : ℝ) ^ 2) * ∑ j ∈ Finset.range (N - 1), ((1 : ℝ) / (p : ℝ)) ^ j := by
              rw [Finset.mul_sum, show Finset.Icc 2 N = Finset.Ico 2 (N + 1) by rfl,
                Finset.sum_Ico_eq_sum_range, show N + 1 - 2 = N - 1 by omega]
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hnorm : ‖h (p ^ (2 + j))‖ ≤ 2 := by
                rw [hh_ppow hpr (by omega)]
                refine (norm_sub_le _ _).trans ?_
                rw [norm_mul]
                have hprod1 : ‖f p‖ * ‖f (p ^ (2 + j - 1))‖ ≤ 1 :=
                  (mul_le_of_le_one_left (norm_nonneg _) (hf p)).trans (hf _)
                linarith [hf (p ^ (2 + j))]
              dsimp only [g]; rw [Nat.cast_pow]
              exact (div_le_div_of_nonneg_right hnorm (by positivity)).trans_eq <| by
                rw [pow_add, one_div, inv_pow]; ring
            have hinv_lt : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            have htail : ∑ k ∈ Finset.Icc 2 N, g (p ^ k) ≤ 2 / ((p : ℝ) * ((p : ℝ) - 1)) :=
              hle_geom.trans <| (mul_le_mul_of_nonneg_left
                (geom_sum_range_le (by positivity) hinv_lt (N - 1)) (by positivity)).trans_eq <| by
                  have hp_ne : (p : ℝ) ≠ 0 := by linarith
                  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
                  field_simp
            linarith
        exact hsum_le.trans (by linarith [Real.add_one_le_exp (2 / ((p : ℝ) * ((p : ℝ) - 1)))])
    have hP_sub : P ⊆ Finset.Icc 2 (max 2 N) := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.two_le,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2.trans (le_max_right 2 N)⟩
    have hsum_exp : ∑ p ∈ P, 2 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 := by
      calc ∑ p ∈ P, 2 / ((p : ℝ) * ((p : ℝ) - 1))
          ≤ ∑ n ∈ Finset.Icc 2 (max 2 N), 2 / ((n : ℝ) * ((n : ℝ) - 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun n hn _ ↦ by
              have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
              exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
        _ = 2 * (1 - 1 / ((max 2 N : ℕ) : ℝ)) := by
            rw [← sum_Icc_two_one_div_mul_sub_one (max 2 N) (by omega), Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 2 := by
            have h0 : (0 : ℝ) ≤ 1 / ((max 2 N : ℕ) : ℝ) := by positivity
            linarith
    exact heuler.trans <| (Finset.prod_le_prod₀
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hg0 _) hfactor_le).trans <|
        (Real.exp_sum _ _).symm.trans_le (Real.exp_le_exp.mpr hsum_exp)
  exact ⟨f_cm, h, hfcm_cm, hfcm_bdd, hfcm_prime, hconv, hsum_h⟩

/-- Sharp Granville–Soundararajan logarithmic mean-value bound for $1$-bounded multiplicative
arithmetic functions, with exponent $-1/2$ on the squared pretentious distance
$\mathbb{D}^2(f, 1; x)$. -/
theorem exists_norm_sum_Icc_div_le_log_mul_exp_neg_half_distanceSq :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ArithmeticFunction ℂ}, f.IsMultiplicative →
      (∀ n, ‖f n‖ ≤ 1) → ∀ {x : ℝ}, 2 ≤ x →
        (Real.log x)⁻¹ * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)‖ ≤
          C * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) x) := by
  obtain ⟨C_cm, hCcm, hcm⟩ := exists_norm_divSum_le_of_completelyMultiplicative
  obtain ⟨C_mono, hCmono, hmono⟩ := exists_log_mul_exp_neg_half_distanceSq_mono
  obtain ⟨C_fl, hCfl, hfl⟩ := exists_one_le_log_mul_exp_neg_half_distanceSq
  set C_tot : ℝ := Real.exp 2 * max (C_cm * C_mono) (2 * C_fl)
  refine ⟨C_tot, by positivity, fun {f} hf_mult hf {x} hx ↦ ?_⟩
  obtain ⟨f_cm, h, hfcm_cm, hfcm_bdd, hfcm_prime, hconv, hsum_h⟩ :=
    exists_completelyMultiplicative_factorization hf_mult hf
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set W : ℝ := Real.log x * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) x)
  have hW_nn : 0 ≤ W := by positivity
  have hD_eq : ∀ y : ℝ, distanceSq f_cm (fun _ ↦ 1) y = distanceSq f (fun _ ↦ 1) y := fun y ↦ by
    rw [distanceSq_def, distanceSq_def, distanceSqOn_def, distanceSqOn_def]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [hfcm_prime p (mem_primesInRange.mp hp).1]
  have hfloor : 1 ≤ C_fl * W := by simpa only [W, mul_assoc] using hfl (fun p _ ↦ hf p) hx
  have hdiv_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ) =
      ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (h d / (d : ℂ)) * divSum f_cm (x / d) := by
    have h1 := divSum_mul_eq_sum_divSum h f_cm hx_pos.le
    rw [hconv] at h1; exact h1
  have hpt : ∀ d ∈ Finset.Icc 1 ⌊x⌋₊,
      ‖divSum f_cm (x / d)‖ ≤ max (C_cm * C_mono) (2 * C_fl) * W := fun d hd ↦ by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    by_cases h2 : 2 ≤ x / (d : ℝ)
    · calc ‖divSum f_cm (x / d)‖
          ≤ C_cm * (Real.log (x / d) *
              Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) (x / d))) :=
            (hcm hfcm_cm hfcm_bdd h2).trans_eq (by rw [hD_eq]; ring)
        _ ≤ C_cm * (C_mono * W) := mul_le_mul_of_nonneg_left
            (by simpa only [W, mul_assoc] using
              hmono (fun p _ ↦ hf p) (fun _ _ ↦ norm_one.le) h2 (div_le_self hx_pos.le hd1)) hCcm.le
        _ ≤ max (C_cm * C_mono) (2 * C_fl) * W := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hW_nn
    · push Not at h2
      have hsmall : ‖divSum f_cm (x / d)‖ ≤ 2 := by
        by_cases h1 : x / (d : ℝ) < 1
        · dsimp only [divSum]; rw [Nat.floor_eq_zero.mpr h1]; simp
        · push Not at h1
          have hlog_le : Real.log (x / (d : ℝ)) ≤ 1 :=
            (Real.log_le_log (by linarith) h2.le).trans (by linarith [Real.log_two_lt_d9])
          linarith [norm_divSum_le_log_add_one hfcm_bdd h1]
      exact (hsmall.trans (le_mul_of_one_le_right (by norm_num) hfloor)).trans <|
        (by rw [mul_assoc] : 2 * (C_fl * W) = (2 * C_fl) * W) ▸
          mul_le_mul_of_nonneg_right (le_max_right _ _) hW_nn
  have hnorm_sum : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ)‖ ≤ C_tot * W := by
    rw [hdiv_eq]
    calc ‖∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (h d / (d : ℂ)) * divSum f_cm (x / d)‖
        ≤ ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, (‖h d‖ / (d : ℝ)) * ‖divSum f_cm (x / d)‖ :=
          (norm_sum_le _ _).trans_eq <|
            Finset.sum_congr rfl fun _ _ ↦ by rw [norm_mul, norm_div, Complex.norm_natCast]
      _ ≤ (∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ‖h d‖ / (d : ℝ)) * (max (C_cm * C_mono) (2 * C_fl) * W) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun d hd ↦
            mul_le_mul_of_nonneg_left (hpt d hd) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg d))
      _ ≤ C_tot * W := (mul_le_mul_of_nonneg_right (hsum_h ⌊x⌋₊) (by positivity)).trans_eq
          (by dsimp only [C_tot]; ring)
  exact (mul_le_mul_of_nonneg_left hnorm_sum (inv_nonneg.mpr hlogx_pos.le)).trans_eq
    (by dsimp only [W]; field_simp)

/-- If a $1$-bounded multiplicative function $f$ satisfies $\mathbb{D}^2(f, 1; x) \to \infty$, then
its logarithmic mean value $(\log x)^{-1} \sum_{1 \le n \le x} f(n)/n$ tends to $0$. -/
theorem tendsto_log_inv_mul_sum_Icc_div_zero {f : ArithmeticFunction ℂ}
    (hf_mult : f.IsMultiplicative) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hdiv : Tendsto (fun x : ℝ ↦ distanceSq f (fun _ ↦ 1) x) atTop atTop) :
    Tendsto (fun x : ℝ ↦ (Real.log x : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := exists_norm_sum_Icc_div_le_log_mul_exp_neg_half_distanceSq
  refine squeeze_zero_norm' (a := fun x : ℝ ↦ C * Real.exp (-(1 / 2) * distanceSq f (fun _ ↦ 1) x))
    (by filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
        rw [norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.log_pos (by linarith)).le]
        exact hbound hf_mult hf hx)
    (by simpa only [mul_zero, Function.comp_def] using (Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (by norm_num) hdiv)).const_mul C)

/-- Sharpness witness for the constant function $f \equiv 1$: for every $x > 1$, the constant
$C = 1$ fails in `exists_norm_sum_Icc_div_le_log_mul_exp_neg_half_distanceSq`. -/
theorem lt_log_inv_mul_norm_sum_Icc_div_one {x : ℝ} (hx : 1 < x) :
    Real.exp (-(1 / 2) * distanceSq (fun _ ↦ (1 : ℂ)) (fun _ ↦ 1) x) <
      (Real.log x)⁻¹ * ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℂ) / (n : ℂ)‖ := by
  rw [distanceSq_def, distanceSqOn_self_of_norm_eq_one fun _ _ ↦ norm_one, mul_zero, Real.exp_zero]
  have hlog_le_harm : ∀ N : ℕ, Real.log ((N + 1 : ℕ) : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := fun N ↦ by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have h1 := (Real.log_le_sub_one_of_pos (div_pos hm2 hm1)).trans_eq
        (by push_cast; field_simp; ring : ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 =
          (1 : ℝ) / ((m + 1 : ℕ) : ℝ))
      rw [Real.log_div hm2.ne' hm1.ne'] at h1; linarith
  have hcast : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℂ) / (n : ℂ) =
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  exact (inv_mul_cancel₀ hlogx_pos.ne').symm.trans_lt (mul_lt_mul_of_pos_left
    ((Real.log_lt_log (by linarith) (by exact_mod_cast Nat.lt_floor_add_one x)).trans_le
      (hlog_le_harm ⌊x⌋₊)) (inv_pos.mpr hlogx_pos))

end MainResults

end Pretentious
