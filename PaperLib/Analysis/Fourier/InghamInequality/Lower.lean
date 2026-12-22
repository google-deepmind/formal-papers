module

public import PaperLib.Analysis.Fourier.InghamInequality.Upper

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Quantitative Ingham Lower Bound and Subcritical Sharpness

This module proves the quantitative supercritical Ingham $L^2$ lower frame bound for
$\delta$-separated exponential sums on unit intervals $[h, h + 1]$, together with subcritical
sharpness:

1. **Lower bound (`Fourier.ingham_lower_bound`, `Fourier.ingham_lower_bound_neg`)**:
   for every $\delta > 1$, every finite $\delta$-separated frequency family $(\lambda_k)_{k \in S}$,
   and every $h \in \mathbb{R}$,
   $$C_{\mathrm{low}}(\delta) \sum_{k \in S} \|c_k\|^2
     \le \int_h^{h+1} \left\|\sum_{k \in S} c_k e^{\pm 2\pi i \lambda_k t}\right\|^2 dt,$$
   proved for $1 < \delta \le 2$ via `Fourier.inghamPsi` and rescaling $t \mapsto t/\delta$, and
   extended to $\delta > 2$ by monotonicity from $\delta' = 2$.
2. **Subcritical sharpness**:
   for every $0 < \delta < 1$ and $C > 0$, explicit binomial-coefficient exponential sums
   violating any uniform lower bound.

## Main declarations

* `Fourier.ingham_lower_bound`, `Fourier.ingham_lower_bound_neg`

## References

* Diana Carbajal, José Luis Romero, *Model agnostic signal encoding by leaky integrate and fire,
  performance and uncertainty*, arXiv:2412.12994 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex MeasureTheory Real Set Filter Finset
open scoped ComplexConjugate Topology

namespace Fourier

/-! ### 1. Quantitative Ingham Lower Bound -/

section LowerBound

private lemma ingham_lower_bound_centered_le_two {ι : Type*} (S : Finset ι) (d : ι → ℂ)
    (ξ : ι → ℝ) {δ : ℝ} (hδ1 : 1 < δ) (hδ2 : δ ≤ 2)
    (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |ξ j - ξ k|) :
    inghamLowerConst δ * ∑ k ∈ S, ‖d k‖ ^ 2 ≤
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), ‖inghamExpSum S d ξ u‖ ^ 2 := by
  classical
  have hδ0 : 0 < δ := by linarith
  let μ : ι → ℝ := fun k ↦ δ⁻¹ * ξ k
  have hsep_μ : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → 1 ≤ |μ j - μ k| := fun j hj k hk hne ↦ by
    have h := hsep j hj k hk hne
    have hdiff : |μ j - μ k| = δ⁻¹ * |ξ j - ξ k| := by
      simp only [μ, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hδ0)]
    rw [hdiff]
    exact le_trans (by rw [inv_mul_cancel₀ hδ0.ne'])
      (mul_le_mul_of_nonneg_left h (inv_pos.mpr hδ0).le)
  let M : ℝ := (∑ k ∈ S, ‖d k‖) ^ 2
  have hbound_exp : ∀ t : ℝ, ‖inghamExpSum S d μ t‖ ^ 2 ≤ M := fun t ↦ by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [inghamExpSum_def]
    refine (norm_sum_le S _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    have hexp : 2 * Real.pi * Complex.I * ((μ k * t : ℝ) : ℂ) =
        ((2 * Real.pi * (μ k * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hint_lhs : Integrable (fun t : ℝ ↦ inghamPsi δ t * ‖inghamExpSum S d μ t‖ ^ 2) := by
    refine ((integrable_inghamPsi δ).abs.const_mul M).mono' ?_ ?_
    · exact (integrable_inghamPsi δ).aestronglyMeasurable.mul
        ((continuous_inghamExpSum S d μ).norm.pow 2).aestronglyMeasurable
    · refine .of_forall fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖inghamExpSum S d μ t‖), mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound_exp t) (abs_nonneg _)
  have hint_rhs : Integrable (fun t : ℝ ↦
      (δ ^ 2 / Real.pi ^ 2) *
        ((Set.Icc (-δ / 2) (δ / 2)).indicator (fun _ ↦ (1 : ℝ)) t) *
        ‖inghamExpSum S d μ t‖ ^ 2) := by
    have heq : (fun t : ℝ ↦ (δ ^ 2 / Real.pi ^ 2) *
        ((Set.Icc (-δ / 2) (δ / 2)).indicator (fun _ ↦ (1 : ℝ)) t) *
        ‖inghamExpSum S d μ t‖ ^ 2) =
        (Set.Icc (-δ / 2) (δ / 2)).indicator
          (fun t : ℝ ↦ (δ ^ 2 / Real.pi ^ 2) * ‖inghamExpSum S d μ t‖ ^ 2) := by
      ext t
      by_cases ht : t ∈ Set.Icc (-δ / 2) (δ / 2)
      · simp [Set.indicator_of_mem ht]
      · simp [Set.indicator_of_notMem ht]
    rw [heq]
    have hcont : Continuous fun t : ℝ ↦ (δ ^ 2 / Real.pi ^ 2) * ‖inghamExpSum S d μ t‖ ^ 2 :=
      continuous_const.mul ((continuous_inghamExpSum S d μ).norm.pow 2)
    exact (hcont.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hmono : ∫ t : ℝ, inghamPsi δ t * ‖inghamExpSum S d μ t‖ ^ 2 ≤
      ∫ t : ℝ, (δ ^ 2 / Real.pi ^ 2) *
        ((Set.Icc (-δ / 2) (δ / 2)).indicator (fun _ ↦ (1 : ℝ)) t) *
        ‖inghamExpSum S d μ t‖ ^ 2 :=
    integral_mono hint_lhs hint_rhs fun t ↦
      mul_le_mul_of_nonneg_right (inghamPsi_le hδ0.le t) (sq_nonneg _)
  have hlhs_eval : ∫ t : ℝ, inghamPsi δ t * ‖inghamExpSum S d μ t‖ ^ 2 =
      ((δ ^ 2 - 1) / 8) * ∑ k ∈ S, ‖d k‖ ^ 2 := by
    have hfun : (fun t : ℝ ↦ inghamPsi δ t * ‖inghamExpSum S d μ t‖ ^ 2) =
        fun t : ℝ ↦ ∑ j ∈ S, ∑ k ∈ S,
          ((d j * starRingEnd ℂ (d k)) *
            ((inghamPsi δ t : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((μ j - μ k) * t : ℝ) : ℂ)))).re := by
      ext t
      rw [norm_inghamExpSum_sq_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmul : ((inghamPsi δ t : ℝ) : ℂ) *
          ((d j * starRingEnd ℂ (d k)) *
            Complex.exp (2 * Real.pi * Complex.I * (((μ j - μ k) * t : ℝ) : ℂ))) =
          (d j * starRingEnd ℂ (d k)) * ((inghamPsi δ t : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((μ j - μ k) * t : ℝ) : ℂ))) := by ring
      rw [← Complex.re_ofReal_mul, hmul]
    have hint_term : ∀ j k : ι, Integrable (fun t : ℝ ↦
        ((d j * starRingEnd ℂ (d k)) * ((inghamPsi δ t : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((μ j - μ k) * t : ℝ) : ℂ)))).re) :=
      fun j k ↦ ((integrable_inghamPsi_mul_cexp δ (μ j - μ k)).const_mul _).re
    have hint_sum_j : ∀ j : ι, Integrable (fun t : ℝ ↦
        ∑ k ∈ S, ((d j * starRingEnd ℂ (d k)) * ((inghamPsi δ t : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((μ j - μ k) * t : ℝ) : ℂ)))).re) :=
      fun j ↦ integrable_finsetSum S fun k _ ↦ hint_term j k
    rw [hfun, integral_finsetSum S fun j _ ↦ hint_sum_j j]
    have hterm_eq : ∀ j ∈ S, ∫ t : ℝ, ∑ k ∈ S,
        ((d j * starRingEnd ℂ (d k)) * ((inghamPsi δ t : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((μ j - μ k) * t : ℝ) : ℂ)))).re =
        ((δ ^ 2 - 1) / 8) * ‖d j‖ ^ 2 := by
      intro j hj
      rw [integral_finsetSum S (fun k _ ↦ hint_term j k), ← Finset.add_sum_erase S _ hj]
      have hdiag : ∫ t : ℝ,
          ((d j * starRingEnd ℂ (d j)) * ((inghamPsi δ t : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((μ j - μ j) * t : ℝ) : ℂ)))).re =
          ((δ ^ 2 - 1) / 8) * ‖d j‖ ^ 2 := by
        have hcon : (fun t : ℝ ↦ ((d j * starRingEnd ℂ (d j)) * ((inghamPsi δ t : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((μ j - μ j) * t : ℝ) : ℂ)))).re) =
            fun t : ℝ ↦ ‖d j‖ ^ 2 * inghamPsi δ t := by
          ext t
          have hdj : d j * starRingEnd ℂ (d j) = ((‖d j‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          rw [sub_self, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hdj,
            ← Complex.ofReal_mul, Complex.ofReal_re]
        rw [hcon, integral_const_mul, integral_inghamPsi, mul_comm]
      have hoff : ∑ k ∈ S.erase j, ∫ t : ℝ,
          ((d j * starRingEnd ℂ (d k)) * ((inghamPsi δ t : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((μ j - μ k) * t : ℝ) : ℂ)))).re = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hne : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        have hre : ∫ t : ℝ,
            ((d j * starRingEnd ℂ (d k)) * ((inghamPsi δ t : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((μ j - μ k) * t : ℝ) : ℂ)))).re =
            ((d j * starRingEnd ℂ (d k)) * ∫ t : ℝ, (inghamPsi δ t : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((μ j - μ k) * t : ℝ) : ℂ))).re := by
          have h0 := integral_re (𝕜 := ℂ) ((integrable_inghamPsi_mul_cexp δ (μ j - μ k)).const_mul
            (d j * starRingEnd ℂ (d k)))
          simpa [integral_const_mul] using h0
        rw [hre, integral_inghamPsi_mul_cexp_eq_zero δ (hsep_μ j hj k (Finset.mem_of_mem_erase hk)
          hne), mul_zero, Complex.zero_re]
      rw [hdiag, hoff, add_zero]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.mul_sum]
  have hrhs_eval : ∫ t : ℝ, (δ ^ 2 / Real.pi ^ 2) *
      ((Set.Icc (-δ / 2) (δ / 2)).indicator (fun _ ↦ (1 : ℝ)) t) *
      ‖inghamExpSum S d μ t‖ ^ 2 =
      (δ ^ 3 / Real.pi ^ 2) * ∫ u in (-1 / 2 : ℝ)..(1 / 2), ‖inghamExpSum S d ξ u‖ ^ 2 := by
    have heq : (fun t : ℝ ↦ (δ ^ 2 / Real.pi ^ 2) *
        ((Set.Icc (-δ / 2) (δ / 2)).indicator (fun _ ↦ (1 : ℝ)) t) *
        ‖inghamExpSum S d μ t‖ ^ 2) =
        (Set.Icc (-δ / 2) (δ / 2)).indicator
          (fun t : ℝ ↦ (δ ^ 2 / Real.pi ^ 2) * ‖inghamExpSum S d μ t‖ ^ 2) := by
      ext t
      by_cases ht : t ∈ Set.Icc (-δ / 2) (δ / 2)
      · simp [Set.indicator_of_mem ht]
      · simp [Set.indicator_of_notMem ht]
    rw [heq, integral_indicator measurableSet_Icc, integral_const_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hcov : ∫ t in (-δ / 2 : ℝ)..(δ / 2), ‖inghamExpSum S d μ t‖ ^ 2 =
        δ * ∫ u in (-1 / 2 : ℝ)..(1 / 2), ‖inghamExpSum S d ξ u‖ ^ 2 := by
      have hc := intervalIntegral.integral_comp_mul_left
        (fun t : ℝ ↦ ‖inghamExpSum S d μ t‖ ^ 2) hδ0.ne' (a := -1 / 2) (b := 1 / 2)
      have hscale : (fun u : ℝ ↦ ‖inghamExpSum S d μ (δ * u)‖ ^ 2) =
          fun u : ℝ ↦ ‖inghamExpSum S d ξ u‖ ^ 2 := by
        ext u; congr 2; simp only [inghamExpSum_def, μ]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 3; push_cast; field_simp [hδ0.ne']
      rw [hscale, show δ * (-1 / 2 : ℝ) = -δ / 2 by ring,
        show δ * (1 / 2 : ℝ) = δ / 2 by ring, smul_eq_mul] at hc
      calc ∫ t in (-δ / 2 : ℝ)..(δ / 2), ‖inghamExpSum S d μ t‖ ^ 2
          = δ * (δ⁻¹ * ∫ t in (-δ / 2 : ℝ)..(δ / 2), ‖inghamExpSum S d μ t‖ ^ 2) := by
            rw [← mul_assoc, mul_inv_cancel₀ hδ0.ne', one_mul]
        _ = δ * ∫ u in (-1 / 2 : ℝ)..(1 / 2), ‖inghamExpSum S d ξ u‖ ^ 2 := by rw [hc]
    rw [hcov]; ring
  rw [hlhs_eval, hrhs_eval] at hmono
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  rw [inghamLowerConst_le_two hδ2,
    show (Real.pi ^ 2 / 8) * ((δ ^ 2 - 1) / δ ^ 3) =
      (Real.pi ^ 2 / δ ^ 3) * ((δ ^ 2 - 1) / 8) by ring, mul_assoc]
  calc (Real.pi ^ 2 / δ ^ 3) * (((δ ^ 2 - 1) / 8) * ∑ k ∈ S, ‖d k‖ ^ 2)
      ≤ (Real.pi ^ 2 / δ ^ 3) *
          ((δ ^ 3 / Real.pi ^ 2) * ∫ u in (-1 / 2 : ℝ)..(1 / 2), ‖inghamExpSum S d ξ u‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = ∫ u in (-1 / 2 : ℝ)..(1 / 2), ‖inghamExpSum S d ξ u‖ ^ 2 := by
        have hδ3 : δ ^ 3 ≠ 0 := pow_ne_zero 3 hδ0.ne'
        field_simp [hpi.ne', hδ3]

/-- **Quantitative Ingham lower bound**: for any `δ > 1`, any finite `δ`-separated frequency family
`(ξ k)_{k ∈ S}`, any complex coefficients `c`, and any `h : ℝ`,
`inghamLowerConst δ * ∑ k ∈ S, ‖c k‖ ^ 2 ≤ ∫ t in Set.Icc h (h + 1), ‖inghamExpSum S c ξ t‖ ^ 2`. -/
theorem ingham_lower_bound {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ)
    {δ : ℝ} (hδ : 1 < δ) (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |ξ j - ξ k|) (h : ℝ) :
    inghamLowerConst δ * ∑ k ∈ S, ‖c k‖ ^ 2 ≤
      ∫ t in Set.Icc h (h + 1), ‖inghamExpSum S c ξ t‖ ^ 2 := by
  let h₀ : ℝ := h + 1 / 2
  let d : ι → ℂ := fun k ↦
    c k * Complex.exp (2 * Real.pi * Complex.I * ((ξ k * h₀ : ℝ) : ℂ))
  have hd_norm : ∀ k : ι, ‖d k‖ = ‖c k‖ := fun k ↦ by
    have hexp : 2 * Real.pi * Complex.I * ((ξ k * h₀ : ℝ) : ℂ) =
        ((2 * Real.pi * (ξ k * h₀) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show d k = c k * Complex.exp (2 * Real.pi * Complex.I * ((ξ k * h₀ : ℝ) : ℂ)) from rfl,
      norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [integral_Icc_unit_norm_inghamExpSum_sq, ← show ∑ k ∈ S, ‖d k‖ ^ 2 = ∑ k ∈ S, ‖c k‖ ^ 2 from
    Finset.sum_congr rfl fun k _ ↦ by rw [hd_norm]]
  by_cases hδ2 : δ ≤ 2
  · exact ingham_lower_bound_centered_le_two S d ξ hδ hδ2 hsep
  · have hgt : 2 < δ := lt_of_not_ge hδ2
    have hsep2 : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → (2 : ℝ) ≤ |ξ j - ξ k| := fun j hj k hk hne ↦
      le_trans hgt.le (hsep j hj k hk hne)
    have hbase := ingham_lower_bound_centered_le_two S d ξ (by norm_num) le_rfl hsep2
    have hconst : inghamLowerConst δ ≤ inghamLowerConst 2 := by
      rw [inghamLowerConst_gt_two hgt]
      exact inghamLowerConst_two_le le_rfl
    exact le_trans (mul_le_mul_of_nonneg_right hconst (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      hbase

/-- Negative-sign version of **Ingham's lower bound** for `∑ k ∈ S, c k * exp (-2π i ξ k t)`. -/
theorem ingham_lower_bound_neg {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℝ)
    {δ : ℝ} (hδ : 1 < δ) (hsep : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |ξ j - ξ k|) (h : ℝ) :
    inghamLowerConst δ * ∑ k ∈ S, ‖c k‖ ^ 2 ≤
      ∫ t in Set.Icc h (h + 1),
        ‖∑ k ∈ S, c k * Complex.exp (-2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ))‖ ^ 2 := by
  have hsep_neg : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → δ ≤ |(-ξ) j - (-ξ) k| := fun j hj k hk hne ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hsep j hj k hk hne
  simpa only [inghamExpSum_neg_freq] using ingham_lower_bound S c (-ξ) hδ hsep_neg h

end LowerBound

/-! ### 2. Subcritical Sharpness -/

section SubcriticalSharpness

/-- **Subcritical sharpness of Ingham's lower bound**: for every `0 < δ < 1` and every `C > 0`,
there exist a finite `δ`-separated frequency family `ξ : Fin (n + 1) → ℝ` and nonzero
coefficients `c` violating any uniform lower bound
`C * ∑ k, ‖c k‖ ^ 2 ≤ ∫ t in Set.Icc (0 : ℝ) 1, ‖inghamExpSum Finset.univ c ξ t‖ ^ 2`. -/
private theorem ingham_subcritical_failure_witness {δ C : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hC : 0 < C) :
    ∃ (n : ℕ) (c : Fin (n + 1) → ℂ) (ξ : Fin (n + 1) → ℝ),
      (∀ j k : Fin (n + 1), j ≠ k → δ ≤ |ξ j - ξ k|) ∧
      0 < ∑ k : Fin (n + 1), ‖c k‖ ^ 2 ∧
      ∫ t in Set.Icc (0 : ℝ) 1, ‖inghamExpSum Finset.univ c ξ t‖ ^ 2 <
        C * ∑ k : Fin (n + 1), ‖c k‖ ^ 2 := by
  let θ : ℝ := Real.pi * δ / 2
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt : θ < Real.pi / 2 := by simp only [θ]; nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hsin_lt : Real.sin θ < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl hθ_lt
  set r : ℝ := Real.sin θ ^ 2
  have hr0 : 0 < r := sq_pos_of_pos hsin_pos
  have hr1 : r < 1 := by
    rw [show (1 : ℝ) = 1 ^ 2 by norm_num]; exact sq_lt_sq' (by linarith) hsin_lt
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ n) atTop (𝓝 0) := by
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hr0.le hr1
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
    simpa [pow_one, add_mul, one_mul] using h1.add h2
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hC)).exists
  let ξ : Fin (n + 1) → ℝ := fun k ↦ δ * (k : ℝ)
  let c : Fin (n + 1) → ℂ := fun k ↦
    (-1 : ℂ) ^ (k : ℕ) * ((Nat.choose n k : ℝ) : ℂ) *
      Complex.exp (-Real.pi * Complex.I * ((δ * (k : ℝ) : ℝ) : ℂ))
  refine ⟨n, c, ξ, ?_, ?_, ?_⟩
  · intro j k hne
    have hval : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hne (Fin.ext h)
    have hdiff : 1 ≤ |(j : ℝ) - (k : ℝ)| := by
      rcases lt_or_gt_of_ne hval with hlt | hgt
      · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    have hξ : |ξ j - ξ k| = δ * |(j : ℝ) - (k : ℝ)| := by
      simp only [ξ, ← mul_sub, abs_mul, abs_of_pos hδ0]
    rw [hξ]
    calc δ = δ * 1 := (mul_one δ).symm
      _ ≤ δ * |(j : ℝ) - (k : ℝ)| := mul_le_mul_of_nonneg_left hdiff hδ0.le
  · have h1 : 0 < ‖c 0‖ ^ 2 := by simp [c]
    have hle : ‖c 0‖ ^ 2 ≤ ∑ k : Fin (n + 1), ‖c k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin (n + 1) ↦ ‖c k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
    exact lt_of_lt_of_le h1 hle
  · have hc_norm : ∀ k : Fin (n + 1), ‖c k‖ = (Nat.choose n k : ℝ) := fun k ↦ by
      have hexp : -Real.pi * Complex.I * ((δ * (k : ℝ) : ℝ) : ℂ) =
          ((-Real.pi * (δ * (k : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [show c k = (-1 : ℂ) ^ (k : ℕ) * ((Nat.choose n k : ℝ) : ℂ) *
          Complex.exp (-Real.pi * Complex.I * ((δ * (k : ℝ) : ℝ) : ℂ)) from rfl,
        norm_mul, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one, norm_pow, norm_neg,
        norm_one, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Nat.cast_nonneg _)]
    have hsum_bin : ∑ k : Fin (n + 1), ‖c k‖ = (2 : ℝ) ^ n := by
      simp_rw [hc_norm, Fin.sum_univ_eq_sum_range (fun k ↦ (Nat.choose n k : ℝ))]
      exact_mod_cast Nat.sum_range_choose n
    have hcs : (4 : ℝ) ^ n ≤ ((n : ℝ) + 1) * ∑ k : Fin (n + 1), ‖c k‖ ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (n + 1))))
        (f := fun k ↦ ‖c k‖)
      rw [Finset.card_fin, hsum_bin] at h
      calc (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
        _ ≤ (((n + 1 : ℕ) : ℝ)) * ∑ k : Fin (n + 1), ‖c k‖ ^ 2 := h
        _ = ((n : ℝ) + 1) * ∑ k : Fin (n + 1), ‖c k‖ ^ 2 := by push_cast; ring
    have hsum_lb : (4 : ℝ) ^ n / ((n : ℝ) + 1) ≤ ∑ k : Fin (n + 1), ‖c k‖ ^ 2 := by
      rw [div_le_iff₀ (by positivity), mul_comm]; exact hcs
    have hsum_exp : ∀ t : ℝ, inghamExpSum Finset.univ c ξ t =
        (1 - Complex.exp (2 * Real.pi * Complex.I * ((δ * (t - 1 / 2) : ℝ) : ℂ))) ^ n := fun t ↦ by
      let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((δ * (t - 1 / 2) : ℝ) : ℂ))
      have hterm : ∀ k : Fin (n + 1),
          c k * Complex.exp (2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ)) =
          (-z) ^ (k : ℕ) * (Nat.choose n k : ℂ) := fun k ↦ by
        have hzk : (-z) ^ (k : ℕ) =
            (-1 : ℂ) ^ (k : ℕ) * Complex.exp ((k : ℕ) *
              (2 * Real.pi * Complex.I * ((δ * (t - 1 / 2) : ℝ) : ℂ))) := by
          rw [neg_eq_neg_one_mul, mul_pow, ← Complex.exp_natCast_mul]
        rw [hzk]
        have hexp_eq : Complex.exp (-Real.pi * Complex.I * ((δ * (k : ℝ) : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ)) =
            Complex.exp ((k : ℕ) *
              (2 * Real.pi * Complex.I * ((δ * (t - 1 / 2) : ℝ) : ℂ))) := by
          rw [← Complex.exp_add]; congr 1; simp only [ξ]; push_cast; ring
        calc ((-1 : ℂ) ^ (k : ℕ) * ((Nat.choose n k : ℝ) : ℂ) *
              Complex.exp (-Real.pi * Complex.I * ((δ * (k : ℝ) : ℝ) : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ))
            = (-1 : ℂ) ^ (k : ℕ) * ((Nat.choose n k : ℝ) : ℂ) *
                (Complex.exp (-Real.pi * Complex.I * ((δ * (k : ℝ) : ℝ) : ℂ)) *
                  Complex.exp (2 * Real.pi * Complex.I * ((ξ k * t : ℝ) : ℂ))) := by ring
          _ = (-1 : ℂ) ^ (k : ℕ) * (Nat.choose n k : ℂ) *
                Complex.exp ((k : ℕ) *
                  (2 * Real.pi * Complex.I * ((δ * (t - 1 / 2) : ℝ) : ℂ))) := by
              rw [hexp_eq]; norm_cast
          _ = (-1 : ℂ) ^ (k : ℕ) *
                Complex.exp ((k : ℕ) *
                  (2 * Real.pi * Complex.I * ((δ * (t - 1 / 2) : ℝ) : ℂ))) *
                (Nat.choose n k : ℂ) := by ring
      rw [inghamExpSum_def]
      simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun k ↦ (-z) ^ k * (Nat.choose n k : ℂ))]
      have hbin : (1 + (-z)) ^ n =
          ∑ k ∈ Finset.range (n + 1), (-z) ^ k * (Nat.choose n k : ℂ) := by
        rw [add_comm, add_pow (-z) 1 n]; exact Finset.sum_congr rfl fun k _ ↦ by simp
      rw [← hbin, ← sub_eq_add_neg]
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖inghamExpSum Finset.univ c ξ t‖ ^ 2 ≤ (4 * r) ^ n := fun t ht ↦ by
      rw [hsum_exp t, norm_pow, ← pow_mul, mul_comm n 2, pow_mul]
      refine pow_le_pow_left₀ (sq_nonneg _) ?_ n
      have harg : 2 * Real.pi * Complex.I * ((δ * (t - 1 / 2) : ℝ) : ℂ) =
          Complex.I * ((2 * Real.pi * δ * (t - 1 / 2) : ℝ) : ℂ) := by push_cast; ring
      rw [norm_sub_rev, harg, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul,
        Real.norm_of_nonneg zero_le_two, Real.norm_eq_abs, mul_pow,
        show (2 : ℝ) ^ 2 = 4 by norm_num, sq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hhalf : |Real.pi * δ * (t - 1 / 2)| ≤ θ := by
        have ht_abs : |t - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        calc |Real.pi * δ * (t - 1 / 2)|
            = Real.pi * δ * |t - 1 / 2| := by rw [abs_mul, abs_of_pos (mul_pos Real.pi_pos hδ0)]
          _ ≤ Real.pi * δ * (1 / 2) :=
              mul_le_mul_of_nonneg_left ht_abs (mul_pos Real.pi_pos hδ0).le
          _ = θ := by simp [θ]; ring
      have hsin_le : |Real.sin (Real.pi * δ * (t - 1 / 2))| ≤ Real.sin θ := by
        rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos])]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [abs_nonneg (Real.pi * δ * (t - 1 / 2)), Real.pi_pos]) hθ_lt.le hhalf
      rw [show (2 * Real.pi * δ * (t - 1 / 2)) / 2 = Real.pi * δ * (t - 1 / 2) by ring,
        ← sq_abs (Real.sin (Real.pi * δ * (t - 1 / 2)))]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
    have hint_le : ∫ t in Set.Icc (0 : ℝ) 1, ‖inghamExpSum Finset.univ c ξ t‖ ^ 2 ≤
        (4 * r) ^ n := by
      have hint1 : IntegrableOn (fun t : ℝ ↦ ‖inghamExpSum Finset.univ c ξ t‖ ^ 2)
          (Set.Icc (0 : ℝ) 1) volume :=
        ((continuous_inghamExpSum Finset.univ c ξ).norm.pow 2).continuousOn.integrableOn_Icc
      have hint2 : IntegrableOn (fun _ : ℝ ↦ (4 * r) ^ n) (Set.Icc (0 : ℝ) 1) volume :=
        integrableOn_const (hs := measure_Icc_lt_top.ne)
      simpa using setIntegral_mono_on hint1 hint2 measurableSet_Icc hpt
    have hmain : (4 * r) ^ n < C * ((4 : ℝ) ^ n / ((n : ℝ) + 1)) := by
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
      have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [mul_pow]
      calc (4 : ℝ) ^ n * r ^ n
          = (4 : ℝ) ^ n / ((n : ℝ) + 1) * (((n : ℝ) + 1) * r ^ n) := by field_simp [hn1pos.ne']
        _ < (4 : ℝ) ^ n / ((n : ℝ) + 1) * C := mul_lt_mul_of_pos_left hn (by positivity)
        _ = C * ((4 : ℝ) ^ n / ((n : ℝ) + 1)) := mul_comm _ _
    exact lt_of_le_of_lt hint_le (lt_of_lt_of_le hmain (mul_le_mul_of_nonneg_left hsum_lb hC.le))

end SubcriticalSharpness

end Fourier
