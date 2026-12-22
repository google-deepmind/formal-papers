/-
Copyright (c) 2026 Google LLC. Apache-2.0 license.
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inner-Product Binary Relative Entropy Inequality

This module establishes, under standard Lean axioms, a two-weight convexity inequality for the
binary Kullback–Leibler divergence `InformationTheory.binaryKL`. For unit vectors
`a, b : ι → ℝ` (`∑ i, a i ^ 2 = ∑ i, b i ^ 2 = 1`) and correlation parameters
`μ, ν : ι → (-1, 1)`, the inner-product binary divergence between
`(1 + ∑ i, a i * b i * μ i) / 2` and `(1 + ∑ i, a i * b i * ν i) / 2` is bounded above by both
`∑ i, a i ^ 2 * d_bin((1 + μ i) / 2 ‖ (1 + ν i) / 2)` and
`∑ i, b i ^ 2 * d_bin((1 + μ i) / 2 ‖ (1 + ν i) / 2)`.

The proof uses the exact second-order integral representation of `binaryKL` on `(-1, 1)` together
with two applications of the Cauchy–Schwarz inequality to the integrand.

## Main results

* `InformationTheory.half_one_add_mem_Ioo`: maps `(-1, 1)` into `(0, 1)` via `x ↦ (1 + x) / 2`.
* `InformationTheory.half_one_add_mem_unitInterval`: maps `[-1, 1]` into `unitInterval` via
  `x ↦ (1 + x) / 2`.
* `InformationTheory.abs_sum_mul_mul_lt_one`: for unit vectors `a, b : ι → ℝ` and
  `x : ι → (-1, 1)`, `|∑ i, a i * b i * x i| < 1`.
* `InformationTheory.half_one_add_sum_mul_mul_mem_Ioo`: `(1 + ∑ i, a i * b i * x i) / 2 ∈ (0, 1)`.
* `InformationTheory.toReal_innerProductBinaryKL_le`: real-valued (`ℝ`) minimum-of-weights upper
  bound on the inner-product binary relative entropy.
* `InformationTheory.innerProductBinaryKL_le`: extended nonnegative real (`ℝ≥0∞`) minimum-of-weights
  upper bound on the inner-product binary relative entropy.

## References

* S. Kullback and R. A. Leibler, *On Information and Sufficiency*, The Annals of Mathematical
  Statistics 22(1), 1951, 79–86. DOI: `10.1214/aoms/1177729694`.
* I. Csiszár, *Information-type measures of difference of probability distributions and indirect
  observations*, Studia Scientiarum Mathematicarum Hungarica 2, 1967, 299–318.
* I. Csiszár and P. C. Shields, *Information Theory and Statistics: A Tutorial*, Foundations and
  Trends in Communications and Information Theory, now Publishers, 2004.
  DOI: `10.1561/9781933019543`.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006. DOI: `10.1002/047174882x`, ISBN `978-0-471-24195-9`.
* Jun Chen, Shun Watanabe, Lei Yu, *On The Most Discriminative Boolean Functions for Correlated
  Sources*, arXiv:2607.28162 (2026) (source licensed under CC BY 4.0).

## Tags

binary relative entropy, Kullback-Leibler divergence, information theory, Cauchy-Schwarz
-/

public section

open MeasureTheory
open scoped ENNReal

namespace InformationTheory

section InnerProductBinaryKL

/-- For `x ∈ (-1, 1)`, the rescaled parameter `(1 + x) / 2` lies in `(0, 1)`. -/
theorem half_one_add_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 + x) / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- For `x ∈ [-1, 1]`, the rescaled parameter `(1 + x) / 2` lies in `unitInterval`. -/
theorem half_one_add_mem_unitInterval {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (1 + x) / 2 ∈ unitInterval :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- For unit vectors `a, b : ι → ℝ` and `x : ι → (-1, 1)`, the inner product
`∑ i, a i * b i * x i` has strict absolute value `< 1`. -/
theorem abs_sum_mul_mul_lt_one {ι : Type*} [Fintype ι] {a b x : ι → ℝ}
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1)
    (hx : ∀ i, x i ∈ Set.Ioo (-1 : ℝ) 1) :
    |∑ i, a i * b i * x i| < 1 := by
  have hterm : ∀ i : ι, |a i * b i * x i| ≤ (a i ^ 2 + b i ^ 2) / 2 := fun i ↦ by
    have hxi : |x i| ≤ 1 := abs_le.mpr ⟨(hx i).1.le, (hx i).2.le⟩
    have hab : |a i| * |b i| ≤ (a i ^ 2 + b i ^ 2) / 2 := by
      nlinarith [sq_nonneg (|a i| - |b i|), sq_abs (a i), sq_abs (b i)]
    calc |a i * b i * x i|
        = |a i| * |b i| * |x i| := by rw [abs_mul, abs_mul]
      _ ≤ |a i| * |b i| * 1 :=
          mul_le_mul_of_nonneg_left hxi (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = |a i| * |b i| := mul_one _
      _ ≤ (a i ^ 2 + b i ^ 2) / 2 := hab
  have hex : ∃ i ∈ Finset.univ, |a i * b i * x i| < (a i ^ 2 + b i ^ 2) / 2 := by
    by_contra! hall
    have ha0 : ∀ i : ι, a i = 0 := fun i ↦ by
      have hle : (a i ^ 2 + b i ^ 2) / 2 ≤ |a i| * |b i| * |x i| := by
        simpa only [abs_mul] using hall i (Finset.mem_univ i)
      by_cases hai : a i = 0
      · exact hai
      · by_cases hbi : b i = 0
        · have hpos : 0 < a i ^ 2 := sq_pos_of_ne_zero hai
          simp only [hbi, sq, mul_zero, add_zero, abs_zero, zero_mul] at hle
          nlinarith
        · have hab_pos : 0 < |a i| * |b i| :=
            mul_pos (abs_pos.mpr hai) (abs_pos.mpr hbi)
          have hlt1 : |a i| * |b i| * |x i| < |a i| * |b i| := by
            simpa only [mul_one] using mul_lt_mul_of_pos_left (abs_lt.mpr (hx i)) hab_pos
          have hab : |a i| * |b i| ≤ (a i ^ 2 + b i ^ 2) / 2 := by
            nlinarith [sq_nonneg (|a i| - |b i|), sq_abs (a i), sq_abs (b i)]
          linarith
    have hsum0 : ∑ i : ι, a i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp only [ha0 i, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
    linarith
  have hlt_sum : ∑ i, |a i * b i * x i| < ∑ i, (a i ^ 2 + b i ^ 2) / 2 :=
    Finset.sum_lt_sum (fun i _ ↦ hterm i) hex
  have hrhs : ∑ i, (a i ^ 2 + b i ^ 2) / 2 = 1 := by
    simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, ha, hb]
    norm_num
  exact (Finset.abs_sum_le_sum_abs _ _).trans_lt (hrhs ▸ hlt_sum)

/-- For unit vectors `a, b : ι → ℝ` and `x : ι → (-1, 1)`, the rescaled inner product
`(1 + ∑ i, a i * b i * x i) / 2` lies in `(0, 1)`. -/
theorem half_one_add_sum_mul_mul_mem_Ioo {ι : Type*} [Fintype ι] {a b x : ι → ℝ}
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1)
    (hx : ∀ i, x i ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 + ∑ i, a i * b i * x i) / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
  half_one_add_mem_Ioo (abs_lt.mp (abs_sum_mul_mul_lt_one ha hb hx))

private lemma convex_combo_mem_Ioo {u v s : ℝ}
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) (hv : v ∈ Set.Ioo (-1 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 - s) * v + s * u ∈ Set.Ioo (-1 : ℝ) 1 :=
  convex_Ioo (-1 : ℝ) 1 hv hu (sub_nonneg.mpr hs.2) hs.1 (by ring)

private lemma continuousOn_kl_integrand {u v : ℝ}
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
    ContinuousOn
      (fun s ↦ (1 - s) * (u - v) ^ 2 / (1 - ((1 - s) * v + s * u) ^ 2))
      (Set.uIcc 0 1) := by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  have hws := convex_combo_mem_Ioo hu hv hs
  nlinarith [hws.1, hws.2]

private lemma integral_kl_integrand_eq {u v : ℝ}
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
    ∫ s in (0 : ℝ)..1, (1 - s) * (u - v) ^ 2 / (1 - ((1 - s) * v + s * u) ^ 2) =
      (1 + u) / 2 * Real.log ((1 + u) / (1 + v)) +
        (1 - u) / 2 * Real.log ((1 - u) / (1 - v)) := by
  let w : ℝ → ℝ := fun s ↦ (1 - s) * v + s * u
  let G : ℝ → ℝ := fun s ↦
    -((1 + u) / 2 * Real.log (1 + w s) + (1 - u) / 2 * Real.log (1 - w s))
  have hw_Ioo : ∀ s ∈ Set.uIcc (0 : ℝ) 1, w s ∈ Set.Ioo (-1 : ℝ) 1 := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact convex_combo_mem_Ioo hu hv hs
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt G (-((1 - s) * (u - v) ^ 2 / (1 - w s ^ 2))) s := fun s hs ↦ by
    have hws := hw_Ioo s hs
    have h1p : 0 < 1 + w s := by linarith [hws.1]
    have h1m : 0 < 1 - w s := by linarith [hws.2]
    have hid : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
    have hw_deriv : HasDerivAt w (u - v) s := by
      have h := (((hasDerivAt_const s (1 : ℝ)).fun_sub hid).mul_const v).fun_add (hid.mul_const u)
      refine h.congr_deriv ?_; ring
    have hlog1 : HasDerivAt (fun t ↦ Real.log (1 + w t)) ((u - v) / (1 + w s)) s := by
      simpa only [zero_add] using ((hasDerivAt_const s (1 : ℝ)).fun_add hw_deriv).log h1p.ne'
    have hlog2 : HasDerivAt (fun t ↦ Real.log (1 - w t)) (-(u - v) / (1 - w s)) s := by
      simpa only [zero_sub] using ((hasDerivAt_const s (1 : ℝ)).fun_sub hw_deriv).log h1m.ne'
    have hG_deriv := (((hasDerivAt_const s ((1 + u) / 2)).fun_mul hlog1).fun_add
      ((hasDerivAt_const s ((1 - u) / 2)).fun_mul hlog2)).fun_neg
    simp only [zero_mul, zero_add] at hG_deriv
    refine hG_deriv.congr_deriv ?_
    have h1p_ne : 1 + w s ≠ 0 := h1p.ne'
    have h1m_ne : 1 - w s ≠ 0 := h1m.ne'
    rw [show 1 - w s ^ 2 = (1 + w s) * (1 - w s) by ring]
    field_simp [h1p_ne, h1m_ne]
    ring
  have hcont : ContinuousOn
      (fun s ↦ -((1 - s) * (u - v) ^ 2 / (1 - w s ^ 2))) (Set.uIcc 0 1) :=
    (continuousOn_kl_integrand hu hv).neg
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hneg_int :
      ∫ s in (0 : ℝ)..1, (1 - s) * (u - v) ^ 2 / (1 - w s ^ 2) = G 0 - G 1 := by
    have h := congrArg Neg.neg hint
    rw [← intervalIntegral.integral_neg] at h
    simpa only [neg_neg, neg_sub] using h
  rw [hneg_int]
  have hw0 : w 0 = v := by simp only [w, sub_zero, one_mul, zero_mul, add_zero]
  have hw1 : w 1 = u := by simp only [w, sub_self, zero_mul, one_mul, zero_add]
  have hu1 : 0 < 1 + u := by linarith [hu.1]
  have hu2 : 0 < 1 - u := by linarith [hu.2]
  have hv1 : 0 < 1 + v := by linarith [hv.1]
  have hv2 : 0 < 1 - v := by linarith [hv.2]
  dsimp only [G]
  rw [hw0, hw1, Real.log_div hu1.ne' hv1.ne', Real.log_div hu2.ne' hv2.ne']
  ring

private lemma toReal_binaryKL_half_one_add_eq_integral {u v : ℝ}
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
    (binaryKL
      ⟨(1 + u) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo hu)⟩
      ⟨(1 + v) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo hv)⟩).toReal =
      ∫ s in (0 : ℝ)..1, (1 - s) * (u - v) ^ 2 / (1 - ((1 - s) * v + s * u) ^ 2) := by
  have hint_nonneg :
      0 ≤ ∫ s in (0 : ℝ)..1, (1 - s) * (u - v) ^ 2 / (1 - ((1 - s) * v + s * u) ^ 2) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ ?_
    have hws := convex_combo_mem_Ioo hu hv hs
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg _)) (by nlinarith [hws.1, hws.2])
  have hvIoo := half_one_add_mem_Ioo hv
  have hformula :
      (1 + u) / 2 * Real.log (((1 + u) / 2) / ((1 + v) / 2)) +
        (1 - (1 + u) / 2) * Real.log ((1 - (1 + u) / 2) / (1 - (1 + v) / 2)) =
      (1 + u) / 2 * Real.log ((1 + u) / (1 + v)) +
        (1 - u) / 2 * Real.log ((1 - u) / (1 - v)) := by
    have hv2 : 1 - v ≠ 0 := by linarith [hv.2]
    have h1 : (1 + u) / 2 / ((1 + v) / 2) = (1 + u) / (1 + v) := by field_simp
    have h2 : 1 - (1 + u) / 2 = (1 - u) / 2 := by ring
    have h3 : ((1 - u) / 2) / (1 - (1 + v) / 2) = (1 - u) / (1 - v) := by
      rw [show 1 - (1 + v) / 2 = (1 - v) / 2 by ring]
      field_simp [hv2]
    rw [h1, h2, h3]
  rw [binaryKL_of_pos_of_lt_one _ hvIoo.1 hvIoo.2, hformula, ← integral_kl_integrand_eq hu hv,
    ENNReal.toReal_ofReal hint_nonneg]

private lemma sq_sum_mul_mul_div_le {ι : Type*} [Fintype ι] {a b d z : ι → ℝ}
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1)
    (hz : ∀ i, z i ∈ Set.Ioo (-1 : ℝ) 1) :
    (∑ i, a i * b i * d i) ^ 2 / (1 - (∑ i, a i * b i * z i) ^ 2) ≤
      ∑ i, a i ^ 2 * (d i ^ 2 / (1 - z i ^ 2)) := by
  have hz_pos : ∀ i : ι, 0 < 1 - z i ^ 2 := fun i ↦ by nlinarith [(hz i).1, (hz i).2]
  have hsum_z_Ioo : ∑ i, a i * b i * z i ∈ Set.Ioo (-1 : ℝ) 1 :=
    abs_lt.mp (abs_sum_mul_mul_lt_one ha hb hz)
  have hws_pos : 0 < 1 - (∑ i, a i * b i * z i) ^ 2 := by
    nlinarith [hsum_z_Ioo.1, hsum_z_Ioo.2]
  -- Step 1: bound the denominator from below by `∑ i, b i ^ 2 * (1 - z i ^ 2)`.
  have hcs_z : (∑ i, a i * b i * z i) ^ 2 ≤ ∑ i, b i ^ 2 * z i ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i ↦ b i * z i)
    rw [ha, one_mul] at hcs
    refine (le_of_eq ?_).trans (hcs.trans_eq ?_)
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  have hweight_sum : ∑ i, b i ^ 2 * (1 - z i ^ 2) = 1 - ∑ i, b i ^ 2 * z i ^ 2 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hb]
  have hdenom_le : ∑ i, b i ^ 2 * (1 - z i ^ 2) ≤ 1 - (∑ i, a i * b i * z i) ^ 2 := by
    rw [hweight_sum]
    linarith
  -- Step 2: apply Cauchy–Schwarz with weight `√(1 - z i ^ 2)` to `∑ i, a i * b i * d i`.
  have hcs_d : (∑ i, a i * b i * d i) ^ 2 ≤
      (∑ i, a i ^ 2 * (d i ^ 2 / (1 - z i ^ 2))) * ∑ i, b i ^ 2 * (1 - z i ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ a i * d i / Real.sqrt (1 - z i ^ 2))
      (fun i ↦ b i * Real.sqrt (1 - z i ^ 2))
    refine (le_of_eq ?_).trans (hcs.trans_eq ?_)
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq_ne : Real.sqrt (1 - z i ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hz_pos i)).ne'
      field_simp [hsq_ne]
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [div_pow, mul_pow, Real.sq_sqrt (hz_pos i).le]
        ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (hz_pos i).le]
  have hA_nonneg : 0 ≤ ∑ i, a i ^ 2 * (d i ^ 2 / (1 - z i ^ 2)) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (hz_pos i).le)
  exact (div_le_iff₀ hws_pos).mpr (hcs_d.trans (mul_le_mul_of_nonneg_left hdenom_le hA_nonneg))

private lemma toReal_innerProductBinaryKL_le_left {ι : Type*} [Fintype ι] {a b μ ν : ι → ℝ}
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1)
    (hμ : ∀ i, μ i ∈ Set.Ioo (-1 : ℝ) 1) (hν : ∀ i, ν i ∈ Set.Ioo (-1 : ℝ) 1) :
    (binaryKL
      ⟨(1 + ∑ i, a i * b i * μ i) / 2,
        Set.Ioo_subset_Icc_self (half_one_add_sum_mul_mul_mem_Ioo ha hb hμ)⟩
      ⟨(1 + ∑ i, a i * b i * ν i) / 2,
        Set.Ioo_subset_Icc_self (half_one_add_sum_mul_mul_mem_Ioo ha hb hν)⟩).toReal ≤
      ∑ i, a i ^ 2 *
        (binaryKL
          ⟨(1 + μ i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hμ i))⟩
          ⟨(1 + ν i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hν i))⟩).toReal := by
  set u : ℝ := ∑ i, a i * b i * μ i
  set v : ℝ := ∑ i, a i * b i * ν i
  have hu : u ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (abs_sum_mul_mul_lt_one ha hb hμ)
  have hv : v ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp (abs_sum_mul_mul_lt_one ha hb hν)
  rw [toReal_binaryKL_half_one_add_eq_integral hu hv]
  have hi_eq : ∀ i : ι,
      (binaryKL
        ⟨(1 + μ i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hμ i))⟩
        ⟨(1 + ν i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hν i))⟩).toReal =
      ∫ s in (0 : ℝ)..1,
        (1 - s) * (μ i - ν i) ^ 2 / (1 - ((1 - s) * ν i + s * μ i) ^ 2) :=
    fun i ↦ toReal_binaryKL_half_one_add_eq_integral (hμ i) (hν i)
  simp_rw [hi_eq]
  have hint_lhs : IntervalIntegrable
      (fun s ↦ (1 - s) * (u - v) ^ 2 / (1 - ((1 - s) * v + s * u) ^ 2)) volume 0 1 :=
    (continuousOn_kl_integrand hu hv).intervalIntegrable
  have hint_term : ∀ i ∈ Finset.univ, IntervalIntegrable
      (fun s ↦ a i ^ 2 * ((1 - s) * (μ i - ν i) ^ 2 /
        (1 - ((1 - s) * ν i + s * μ i) ^ 2))) volume 0 1 := fun i _ ↦
    (continuousOn_const.mul (continuousOn_kl_integrand (hμ i) (hν i))).intervalIntegrable
  have hsum_int :
      ∑ i, a i ^ 2 * ∫ s in (0 : ℝ)..1,
          (1 - s) * (μ i - ν i) ^ 2 / (1 - ((1 - s) * ν i + s * μ i) ^ 2) =
        ∫ s in (0 : ℝ)..1, ∑ i, a i ^ 2 *
          ((1 - s) * (μ i - ν i) ^ 2 / (1 - ((1 - s) * ν i + s * μ i) ^ 2)) := by
    simp_rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_finsetSum hint_term).symm
  rw [hsum_int]
  have hint_rhs : IntervalIntegrable
      (fun s ↦ ∑ i, a i ^ 2 * ((1 - s) * (μ i - ν i) ^ 2 /
        (1 - ((1 - s) * ν i + s * μ i) ^ 2))) volume 0 1 := by
    have hfun : (∑ i : ι, fun s ↦ a i ^ 2 * ((1 - s) * (μ i - ν i) ^ 2 /
        (1 - ((1 - s) * ν i + s * μ i) ^ 2))) =
        fun s ↦ ∑ i : ι, a i ^ 2 * ((1 - s) * (μ i - ν i) ^ 2 /
          (1 - ((1 - s) * ν i + s * μ i) ^ 2)) := by
      ext s; rw [Finset.sum_apply]
    exact hfun ▸ IntervalIntegrable.sum Finset.univ hint_term
  refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun s hs ↦ ?_
  let z : ι → ℝ := fun i ↦ (1 - s) * ν i + s * μ i
  let d : ι → ℝ := fun i ↦ μ i - ν i
  have huv_eq : u - v = ∑ i, a i * b i * d i := by
    dsimp only [u, v, d]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hws_eq : (1 - s) * v + s * u = ∑ i, a i * b i * z i := by
    dsimp only [u, v, z]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiv_le : (u - v) ^ 2 / (1 - ((1 - s) * v + s * u) ^ 2) ≤
      ∑ i, a i ^ 2 * (d i ^ 2 / (1 - z i ^ 2)) := by
    rw [huv_eq, hws_eq]
    exact sq_sum_mul_mul_div_le ha hb fun i ↦ convex_combo_mem_Ioo (hμ i) (hν i) hs
  calc (1 - s) * (u - v) ^ 2 / (1 - ((1 - s) * v + s * u) ^ 2)
      = (1 - s) * ((u - v) ^ 2 / (1 - ((1 - s) * v + s * u) ^ 2)) := by ring
    _ ≤ (1 - s) * ∑ i, a i ^ 2 * (d i ^ 2 / (1 - z i ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiv_le (sub_nonneg.mpr hs.2)
    _ = ∑ i, a i ^ 2 * ((1 - s) * d i ^ 2 / (1 - z i ^ 2)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Inner-product binary relative entropy inequality (real-valued)**: for unit vectors
`a, b : ι → ℝ` and correlation parameters `μ, ν : ι → (-1, 1)`, the real binary KL divergence
between `(1 + ∑ i, a i * b i * μ i) / 2` and `(1 + ∑ i, a i * b i * ν i) / 2` is bounded above by
the minimum of the `a^2`-weighted and `b^2`-weighted coordinate binary KL divergences. -/
theorem toReal_innerProductBinaryKL_le {ι : Type*} [Fintype ι] {a b μ ν : ι → ℝ}
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1)
    (hμ : ∀ i, μ i ∈ Set.Ioo (-1 : ℝ) 1) (hν : ∀ i, ν i ∈ Set.Ioo (-1 : ℝ) 1) :
    (binaryKL
      ⟨(1 + ∑ i, a i * b i * μ i) / 2,
        Set.Ioo_subset_Icc_self (half_one_add_sum_mul_mul_mem_Ioo ha hb hμ)⟩
      ⟨(1 + ∑ i, a i * b i * ν i) / 2,
        Set.Ioo_subset_Icc_self (half_one_add_sum_mul_mul_mem_Ioo ha hb hν)⟩).toReal ≤
      min
        (∑ i, a i ^ 2 *
          (binaryKL
            ⟨(1 + μ i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hμ i))⟩
            ⟨(1 + ν i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hν i))⟩).toReal)
        (∑ i, b i ^ 2 *
          (binaryKL
            ⟨(1 + μ i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hμ i))⟩
            ⟨(1 + ν i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hν i))⟩).toReal) := by
  refine le_min (toReal_innerProductBinaryKL_le_left ha hb hμ hν) ?_
  have hcomm : (∑ i, b i * a i * μ i) = ∑ i, a i * b i * μ i :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have hcomm' : (∑ i, b i * a i * ν i) = ∑ i, a i * b i * ν i :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  simpa only [hcomm, hcomm'] using toReal_innerProductBinaryKL_le_left hb ha hμ hν

/-- **Inner-product binary relative entropy inequality**: for unit vectors `a, b : ι → ℝ` and
correlation parameters `μ, ν : ι → (-1, 1)`, the binary KL divergence between
`(1 + ∑ i, a i * b i * μ i) / 2` and `(1 + ∑ i, a i * b i * ν i) / 2` is bounded above by the
minimum of the `ENNReal.ofReal (a i ^ 2)`-weighted and `ENNReal.ofReal (b i ^ 2)`-weighted
coordinate binary KL divergences. -/
theorem innerProductBinaryKL_le {ι : Type*} [Fintype ι] {a b μ ν : ι → ℝ}
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1)
    (hμ : ∀ i, μ i ∈ Set.Ioo (-1 : ℝ) 1) (hν : ∀ i, ν i ∈ Set.Ioo (-1 : ℝ) 1) :
    binaryKL
      ⟨(1 + ∑ i, a i * b i * μ i) / 2,
        Set.Ioo_subset_Icc_self (half_one_add_sum_mul_mul_mem_Ioo ha hb hμ)⟩
      ⟨(1 + ∑ i, a i * b i * ν i) / 2,
        Set.Ioo_subset_Icc_self (half_one_add_sum_mul_mul_mem_Ioo ha hb hν)⟩ ≤
      min
        (∑ i, ENNReal.ofReal (a i ^ 2) *
          binaryKL
            ⟨(1 + μ i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hμ i))⟩
            ⟨(1 + ν i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hν i))⟩)
        (∑ i, ENNReal.ofReal (b i ^ 2) *
          binaryKL
            ⟨(1 + μ i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hμ i))⟩
            ⟨(1 + ν i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hν i))⟩) := by
  have hfin_lhs : binaryKL
      ⟨(1 + ∑ i, a i * b i * μ i) / 2,
        Set.Ioo_subset_Icc_self (half_one_add_sum_mul_mul_mem_Ioo ha hb hμ)⟩
      ⟨(1 + ∑ i, a i * b i * ν i) / 2,
        Set.Ioo_subset_Icc_self (half_one_add_sum_mul_mul_mem_Ioo ha hb hν)⟩ ≠ ∞ := by
    have hIoo := half_one_add_sum_mul_mul_mem_Ioo ha hb hν
    exact binaryKL_ne_top_of_pos_of_lt_one _ hIoo.1 hIoo.2
  have hfin_coord : ∀ i : ι, binaryKL
      ⟨(1 + μ i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hμ i))⟩
      ⟨(1 + ν i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hν i))⟩ ≠ ∞ := fun i ↦ by
    have hIoo := half_one_add_mem_Ioo (hν i)
    exact binaryKL_ne_top_of_pos_of_lt_one _ hIoo.1 hIoo.2
  have hsum_eq : ∀ c : ι → ℝ,
      (∑ i, ENNReal.ofReal (c i ^ 2) *
        binaryKL
          ⟨(1 + μ i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hμ i))⟩
          ⟨(1 + ν i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hν i))⟩) =
      ENNReal.ofReal (∑ i, c i ^ 2 *
        (binaryKL
          ⟨(1 + μ i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hμ i))⟩
          ⟨(1 + ν i) / 2, Set.Ioo_subset_Icc_self (half_one_add_mem_Ioo (hν i))⟩).toReal) := by
    intro c
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal (hfin_coord i)]
  have hreal := toReal_innerProductBinaryKL_le ha hb hμ hν
  rw [← ENNReal.ofReal_toReal hfin_lhs, hsum_eq a, hsum_eq b]
  exact le_min
    (ENNReal.ofReal_le_ofReal (hreal.trans (min_le_left _ _)))
    (ENNReal.ofReal_le_ofReal (hreal.trans (min_le_right _ _)))

end InnerProductBinaryKL

end InformationTheory
